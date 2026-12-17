/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16CloneGraphAndSoundnessCore
import PNP.Kavitha16StarSoundnessCore
import PNP.Kavitha16SurjectivityCore
import PNP.Kavitha16SurjectivityStabilityCore
import PNP.Kavitha16RothblumSweepCore

/-!
# Popular Half-Integral Matchings: Extended Formulation & Min-Cost (`Theorem 9`)

This module derives Kavitha's extended formulation and minimum-cost reduction for the
convex hull `Q_full(G)` of full popular half-integral matchings (`Kavitha 2016`, ICALP 2016,
Section 5, Theorem 9) in pure Lean 4 without Mathlib (`ml = 0`, `Real = 0`).

1. **Star-Polytope Projection (`Section 1`):** `stableMatching_isFracStable` (`SM(H) ⊆
   P_Rothblum(H)`), star-graph degree splitting, projection `starToBaseFrac : P_Rothblum(G*) →
   FracMatching G`, `starToBaseFrac_ofMatching`, and `starToBaseFrac_linear`.
2. **Extended Formulation, `Theorem 9`, & `-1/2` Boundary (`Section 2`):**
   `popularFrac_of_convexCombo`, `IsFullHalfIntConvexCombo` (`Q_full(G)`), exact equivalence
   `qfull_iff_star_rothblum` (`Q_full(G) = π(P_Rothblum(G*))`), **Theorem 9**
   (`thm9_Qfull_EF_and_minCost`), and `nonfull_last_eval_neg_half` showing why non-full
   half-integral matchings hit `value_p(u, ⊥) = -1/2 ∉ ℤ` (scoping out the unproved
   non-full remark of `Kavitha 2016`, p. 22:12).
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single)

/-! ## Section 1: Rothblum Projection `π : P_Rothblum(G*) → FracMatching G` -/

private theorem rat_add_le_right {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_left {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_right c h1) (rat_add_le_left b h2)

private theorem ratListSum_map {γ δ : Type} (l : List γ) (f : γ → δ) (g : δ → Rat) :
    ratListSum (l.map f) g = ratListSum l (fun x => g (f x)) := by
  induction l with
  | nil => simp [ratListSum_nil]
  | cons x xs ih => simp [ratListSum_cons, ih]

private theorem ratListSum_allLStar {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (f : LStar α β → Rat) :
    ratListSum (allLStar G) f =
      ratListSum G.allA (fun a => f (LStar.man0 a)) +
        ratListSum G.allA (fun a => f (LStar.man1 a)) +
        (ratListSum G.allB (fun b => f (LStar.woman0 b)) +
          ratListSum G.allB (fun b => f (LStar.woman1 b))) := by
  simp only [allLStar, ratListSum_append, ratListSum_map]

private theorem ratListSum_allRStar {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (g : RStar α β → Rat) :
    ratListSum (allRStar G) g =
      ratListSum G.allB (fun b => g (RStar.womanB b)) +
        ratListSum G.allA (fun a => g (RStar.dA a)) +
        (ratListSum G.allA (fun a => g (RStar.manA a)) +
          ratListSum G.allB (fun b => g (RStar.dB b))) := by
  simp only [allRStar, ratListSum_append, ratListSum_map]

/-- Every perfect stable matching `S` of `H` induces a point `FracMatching.ofMatching S` in
the Rothblum stable matching polytope `P_Rothblum(H)`. -/
theorem stableMatching_isFracStable {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} {S : Matching H}
    (hS : IsStableMatching H S) (hperf : IsPerfectMatching H S) :
    IsFracStable H (FracMatching.ofMatching S) where
  degA_eq := fun l => by
    cases hp : S.partnerA l with
    | none => have := hperf.1 l; rw [hp] at this; cases this
    | some r₀ =>
        have hr₀ : r₀ ∈ H.allB := H.memB r₀
        simpa [FracMatching.ofMatching, hp] using ratListSum_eq_single H.nodupB hr₀
          (f := fun r => if S.partnerA l = some r then (1 : Rat) else 0)
          (fun r _ hne => by simp [hp, Ne.symm hne])
  degB_eq := fun r => by
    cases hp : S.partnerB r with
    | none => have := hperf.2 r; rw [hp] at this; cases this
    | some l₀ =>
        have hl₀ : l₀ ∈ H.allA := H.memA l₀
        have hc : ratListSum H.allA (fun l => (FracMatching.ofMatching S).x l r) =
            ratListSum H.allA (fun l => if l = l₀ then (1 : Rat) else 0) :=
          ratListSum_congr fun l _ => by
            dsimp only [FracMatching.ofMatching]
            by_cases hl : l = l₀
            · subst hl; simp [(S.symm l r).mpr hp]
            · have hne : S.partnerA l ≠ some r := fun h => by
                have := (S.symm l r).mp h; rw [hp] at this; injection this with e; exact hl e.symm
              simp [hl, hne]
        rw [hc]
        simpa using ratListSum_eq_single H.nodupA hl₀
          (f := fun l => if l = l₀ then (1 : Rat) else 0) (fun l _ hne => by simp [hne])
  rothblum := fun l r hadj => by
    cases hpA : S.partnerA l with
    | none => have := hperf.1 l; rw [hpA] at this; cases this
    | some r₀ =>
        cases hpB : S.partnerB r with
        | none => have := hperf.2 r; rw [hpB] at this; cases this
        | some l₀ =>
            have hr₀_mem : r₀ ∈ H.prefA l := (H.hasEdge_iff l r₀).mp (S.adj l r₀ hpA)
            have hl₀_mem : l₀ ∈ H.prefB r := (H.hasEdge_iff_B l₀ r).mp (S.adjB hpB)
            by_cases hle : listRank r₀ (H.prefA l) ≤ listRank r (H.prefA l)
            · have hpre : prefixPrefA H (FracMatching.ofMatching S) l r = 1 := by
                have hc : prefixPrefA H (FracMatching.ofMatching S) l r =
                    ratListSum (H.prefA l) (fun r' => if r' = r₀ then (1 : Rat) else 0) :=
                  ratListSum_congr fun r' _ => by
                    by_cases he : r' = r₀
                    · subst he; simp [FracMatching.ofMatching, hpA, hle]
                    · by_cases hle' : listRank r' (H.prefA l) ≤ listRank r (H.prefA l)
                      · simp [FracMatching.ofMatching, hpA, hle', he, Ne.symm he]
                      · simp [hle', he]
                rw [hc]
                simpa using ratListSum_eq_single (H.prefA_nodup l) hr₀_mem
                  (f := fun r' => if r' = r₀ then (1 : Rat) else 0)
                  (fun r' _ hne => by simp [hne])
              have hnn : 0 ≤ strictPrefB H (FracMatching.ofMatching S) l r :=
                ratListSum_nonneg fun l' _ => by
                  by_cases hc : listRank l' (H.prefB r) < listRank l (H.prefB r)
                  · simp [hc, (FracMatching.ofMatching S).nonneg l' r]
                  · simp [hc]
              rw [hpre]
              have := rat_add_le_left 1 hnn
              rwa [Rat.add_zero] at this
            · have hr_lt : listRank r (H.prefA l) < listRank r₀ (H.prefA l) :=
                Nat.lt_of_not_le hle
              have hva : H.voteA l (some r) (S.partnerA l) = 1 := by
                rw [hpA]; exact (H.voteA_some_eq_one_iff l r r₀).mpr hr_lt
              have hvb_not : ¬ (H.voteB r (some l) (S.partnerB r) = 1) :=
                fun hvb => hS l r hadj ⟨hva, hvb⟩
              rw [hpB] at hvb_not
              have hnot_lt : ¬ (listRank l (H.prefB r) < listRank l₀ (H.prefB r)) :=
                fun hlt => hvb_not ((H.voteB_some_eq_one_iff r l l₀).mpr hlt)
              have hl₀_le : listRank l₀ (H.prefB r) ≤ listRank l (H.prefB r) :=
                Nat.le_of_not_lt hnot_lt
              have hl_ne : l₀ ≠ l := fun he => by
                subst he
                have ha := (S.symm l₀ r).mpr hpB
                rw [hpA] at ha; injection ha with e; subst e
                exact Nat.lt_irrefl _ hr_lt
              have hl_mem : l ∈ H.prefB r := (H.hasEdge_iff_B l r).mp hadj
              have hrk_ne : listRank l₀ (H.prefB r) ≠ listRank l (H.prefB r) :=
                fun he => hl_ne (eq_of_rank_eq (H.prefB_nodup r) hl₀_mem hl_mem he)
              have hl₀_lt : listRank l₀ (H.prefB r) < listRank l (H.prefB r) :=
                Nat.lt_of_le_of_ne hl₀_le hrk_ne
              have hstB : strictPrefB H (FracMatching.ofMatching S) l r = 1 := by
                have hc : strictPrefB H (FracMatching.ofMatching S) l r =
                    ratListSum (H.prefB r) (fun l' => if l' = l₀ then (1 : Rat) else 0) :=
                  ratListSum_congr fun l' _ => by
                    by_cases he : l' = l₀
                    · subst he
                      have hpAl' : S.partnerA l' = some r := (S.symm l' r).mpr hpB
                      simp [FracMatching.ofMatching, hpAl', hl₀_lt]
                    · have hne' : S.partnerA l' ≠ some r := fun h => by
                        have := (S.symm l' r).mp h; rw [hpB] at this
                        injection this with e; exact he e.symm
                      by_cases hlt' : listRank l' (H.prefB r) < listRank l (H.prefB r)
                      · simp [FracMatching.ofMatching, hne', hlt', he]
                      · simp [hlt', he]
                rw [hc]
                simpa using ratListSum_eq_single (H.prefB_nodup r) hl₀_mem
                  (f := fun l' => if l' = l₀ then (1 : Rat) else 0)
                  (fun l' _ hne => by simp [hne])
              have hnn : 0 ≤ prefixPrefA H (FracMatching.ofMatching S) l r :=
                ratListSum_nonneg fun r' _ => by
                  by_cases hc : listRank r' (H.prefA l) ≤ listRank r (H.prefA l)
                  · simp [hc, (FracMatching.ofMatching S).nonneg l r']
                  · simp [hc]
              rw [hstB]
              have := rat_add_le_right 1 hnn
              rwa [Rat.zero_add] at this

private theorem star_dA_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G)) (a : α) :
    ratListSum (allLStar G) (fun l => y.x l (RStar.dA a)) =
      y.x (LStar.man0 a) (RStar.dA a) + y.x (LStar.man1 a) (RStar.dA a) := by
  rw [ratListSum_allLStar]
  have h0 : ratListSum G.allA (fun a' => y.x (LStar.man0 a') (RStar.dA a)) =
      y.x (LStar.man0 a) (RStar.dA a) := by
    simpa using ratListSum_eq_single G.nodupA (G.memA a)
      (f := fun a' => y.x (LStar.man0 a') (RStar.dA a))
      (fun a' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, Ne.symm hne]))
  have h1 : ratListSum G.allA (fun a' => y.x (LStar.man1 a') (RStar.dA a)) =
      y.x (LStar.man1 a) (RStar.dA a) := by
    simpa using ratListSum_eq_single G.nodupA (G.memA a)
      (f := fun a' => y.x (LStar.man1 a') (RStar.dA a))
      (fun a' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, Ne.symm hne]))
  have hw0 : ratListSum G.allB (fun b => y.x (LStar.woman0 b) (RStar.dA a)) = 0 :=
    ratListSum_eq_zero_of_forall fun b _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have hw1 : ratListSum G.allB (fun b => y.x (LStar.woman1 b) (RStar.dA a)) = 0 :=
    ratListSum_eq_zero_of_forall fun b _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  rw [h0, h1, hw0, hw1, Rat.add_zero, Rat.add_zero]

private theorem star_dB_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G)) (b : β) :
    ratListSum (allLStar G) (fun l => y.x l (RStar.dB b)) =
      y.x (LStar.woman0 b) (RStar.dB b) + y.x (LStar.woman1 b) (RStar.dB b) := by
  rw [ratListSum_allLStar]
  have hm0 : ratListSum G.allA (fun a => y.x (LStar.man0 a) (RStar.dB b)) = 0 :=
    ratListSum_eq_zero_of_forall fun a _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have hm1 : ratListSum G.allA (fun a => y.x (LStar.man1 a) (RStar.dB b)) = 0 :=
    ratListSum_eq_zero_of_forall fun a _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have h0 : ratListSum G.allB (fun b' => y.x (LStar.woman0 b') (RStar.dB b)) =
      y.x (LStar.woman0 b) (RStar.dB b) := by
    simpa using ratListSum_eq_single G.nodupB (G.memB b)
      (f := fun b' => y.x (LStar.woman0 b') (RStar.dB b))
      (fun b' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, Ne.symm hne]))
  have h1 : ratListSum G.allB (fun b' => y.x (LStar.woman1 b') (RStar.dB b)) =
      y.x (LStar.woman1 b) (RStar.dB b) := by
    simpa using ratListSum_eq_single G.nodupB (G.memB b)
      (f := fun b' => y.x (LStar.woman1 b') (RStar.dB b))
      (fun b' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, Ne.symm hne]))
  rw [hm0, hm1, Rat.zero_add, Rat.zero_add, h0, h1]

private theorem star_man0_man1_sum_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G))
    (hyB : ∀ r, ratListSum (allLStar G) (fun l => y.x l r) = 1) (a : α) :
    ratListSum G.allB (fun b => y.x (LStar.man0 a) (RStar.womanB b) +
      y.x (LStar.man1 a) (RStar.womanB b)) ≤ 1 := by
  have hd0 := y.degA_le (LStar.man0 a)
  have hd1 := y.degA_le (LStar.man1 a)
  dsimp only [starGraph] at hd0 hd1
  rw [ratListSum_allRStar] at hd0 hd1
  have h0d : ratListSum G.allA (fun a' => y.x (LStar.man0 a) (RStar.dA a')) =
      y.x (LStar.man0 a) (RStar.dA a) := by
    simpa using ratListSum_eq_single G.nodupA (G.memA a)
      (f := fun a' => y.x (LStar.man0 a) (RStar.dA a'))
      (fun a' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hne]))
  have h0m : ratListSum G.allA (fun a' => y.x (LStar.man0 a) (RStar.manA a')) = 0 :=
    ratListSum_eq_zero_of_forall fun a' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have h0b : ratListSum G.allB (fun b' => y.x (LStar.man0 a) (RStar.dB b')) = 0 :=
    ratListSum_eq_zero_of_forall fun b' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have h1d : ratListSum G.allA (fun a' => y.x (LStar.man1 a) (RStar.dA a')) =
      y.x (LStar.man1 a) (RStar.dA a) := by
    simpa using ratListSum_eq_single G.nodupA (G.memA a)
      (f := fun a' => y.x (LStar.man1 a) (RStar.dA a'))
      (fun a' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hne]))
  have h1m_nn : 0 ≤ ratListSum G.allA (fun a' => y.x (LStar.man1 a) (RStar.manA a')) :=
    ratListSum_nonneg fun a' _ => y.nonneg _ _
  have h1b : ratListSum G.allB (fun b' => y.x (LStar.man1 a) (RStar.dB b')) = 0 :=
    ratListSum_eq_zero_of_forall fun b' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  rw [h0d, h0m, h0b, Rat.add_zero, Rat.add_zero] at hd0
  rw [h1d, h1b, Rat.add_zero] at hd1
  have h1_le : ratListSum G.allB (fun b => y.x (LStar.man1 a) (RStar.womanB b)) +
      y.x (LStar.man1 a) (RStar.dA a) ≤ 1 := by
    have h := rat_add_le_left (ratListSum G.allB (fun b =>
      y.x (LStar.man1 a) (RStar.womanB b)) + y.x (LStar.man1 a) (RStar.dA a)) h1m_nn
    rw [Rat.add_zero] at h
    exact Rat.le_trans h hd1
  have hsum_dA : y.x (LStar.man0 a) (RStar.dA a) + y.x (LStar.man1 a) (RStar.dA a) = 1 := by
    rw [← star_dA_sum y a]; exact hyB (RStar.dA a)
  have h2 := rat_add_le_add hd0 h1_le
  rw [ratListSum_add]
  have hle : (ratListSum G.allB (fun b => y.x (LStar.man0 a) (RStar.womanB b)) +
        ratListSum G.allB (fun b => y.x (LStar.man1 a) (RStar.womanB b))) + 1 ≤ 1 + 1 := by
    have hrew : (ratListSum G.allB (fun b => y.x (LStar.man0 a) (RStar.womanB b)) +
        y.x (LStar.man0 a) (RStar.dA a)) +
        (ratListSum G.allB (fun b => y.x (LStar.man1 a) (RStar.womanB b)) +
        y.x (LStar.man1 a) (RStar.dA a)) =
        (ratListSum G.allB (fun b => y.x (LStar.man0 a) (RStar.womanB b)) +
        ratListSum G.allB (fun b => y.x (LStar.man1 a) (RStar.womanB b))) +
        (y.x (LStar.man0 a) (RStar.dA a) + y.x (LStar.man1 a) (RStar.dA a)) := by
      simp only [Rat.add_assoc]
      congr 1
      rw [Rat.add_comm (y.x (LStar.man0 a) (RStar.dA a)), Rat.add_assoc,
        Rat.add_comm (y.x (LStar.man1 a) (RStar.dA a)) (y.x (LStar.man0 a) (RStar.dA a))]
    rwa [hrew, hsum_dA] at h2
  have this := rat_add_le_right (-1 : Rat) hle
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_assoc, Rat.add_neg_cancel,
    Rat.add_zero] at this
  exact this

private theorem star_manA_sum_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G)) (a : α) :
    ratListSum G.allB (fun b => y.x (LStar.woman0 b) (RStar.manA a) +
      y.x (LStar.woman1 b) (RStar.manA a)) ≤ 1 := by
  have hd := y.degB_le (RStar.manA a)
  dsimp only [starGraph] at hd
  rw [ratListSum_allLStar] at hd
  have hm0 : ratListSum G.allA (fun a' => y.x (LStar.man0 a') (RStar.manA a)) = 0 :=
    ratListSum_eq_zero_of_forall fun a' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have hm1_nn : 0 ≤ ratListSum G.allA (fun a' => y.x (LStar.man1 a') (RStar.manA a)) :=
    ratListSum_nonneg fun a' _ => y.nonneg _ _
  rw [hm0, Rat.zero_add, ← ratListSum_add] at hd
  exact Rat.le_trans (rat_add_le_right _ hm1_nn |> fun h => by
    rwa [Rat.zero_add] at h) hd

private theorem star_woman0_woman1_sum_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G))
    (hyB : ∀ r, ratListSum (allLStar G) (fun l => y.x l r) = 1) (b : β) :
    ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a) +
      y.x (LStar.woman1 b) (RStar.manA a)) ≤ 1 := by
  have hd0 := y.degA_le (LStar.woman0 b)
  have hd1 := y.degA_le (LStar.woman1 b)
  dsimp only [starGraph] at hd0 hd1
  rw [ratListSum_allRStar] at hd0 hd1
  have h0w_nn : 0 ≤ ratListSum G.allB (fun b' => y.x (LStar.woman0 b) (RStar.womanB b')) :=
    ratListSum_nonneg fun b' _ => y.nonneg _ _
  have h0dA : ratListSum G.allA (fun a' => y.x (LStar.woman0 b) (RStar.dA a')) = 0 :=
    ratListSum_eq_zero_of_forall fun a' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have h0dB : ratListSum G.allB (fun b' => y.x (LStar.woman0 b) (RStar.dB b')) =
      y.x (LStar.woman0 b) (RStar.dB b) := by
    simpa using ratListSum_eq_single G.nodupB (G.memB b)
      (f := fun b' => y.x (LStar.woman0 b) (RStar.dB b'))
      (fun b' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hne]))
  have h1w : ratListSum G.allB (fun b' => y.x (LStar.woman1 b) (RStar.womanB b')) = 0 :=
    ratListSum_eq_zero_of_forall fun b' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have h1dA : ratListSum G.allA (fun a' => y.x (LStar.woman1 b) (RStar.dA a')) = 0 :=
    ratListSum_eq_zero_of_forall fun a' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  have h1dB : ratListSum G.allB (fun b' => y.x (LStar.woman1 b) (RStar.dB b')) =
      y.x (LStar.woman1 b) (RStar.dB b) := by
    simpa using ratListSum_eq_single G.nodupB (G.memB b)
      (f := fun b' => y.x (LStar.woman1 b) (RStar.dB b'))
      (fun b' _ hne => y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hne]))
  rw [h0dA, Rat.add_zero, h0dB] at hd0
  rw [h1w, h1dA, Rat.add_zero, Rat.zero_add, h1dB] at hd1
  have h0_le : ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a)) +
      y.x (LStar.woman0 b) (RStar.dB b) ≤ 1 :=
    Rat.le_trans (by
      have h := rat_add_le_right (ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a)) +
        y.x (LStar.woman0 b) (RStar.dB b)) h0w_nn
      rw [Rat.zero_add] at h; exact h) hd0
  have hsum_dB : y.x (LStar.woman0 b) (RStar.dB b) + y.x (LStar.woman1 b) (RStar.dB b) = 1 := by
    rw [← star_dB_sum y b]; exact hyB (RStar.dB b)
  have h2 := rat_add_le_add h0_le hd1
  rw [ratListSum_add]
  have hle : (ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a)) +
        ratListSum G.allA (fun a => y.x (LStar.woman1 b) (RStar.manA a))) + 1 ≤ 1 + 1 := by
    have hrew : (ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a)) +
        y.x (LStar.woman0 b) (RStar.dB b)) +
        (ratListSum G.allA (fun a => y.x (LStar.woman1 b) (RStar.manA a)) +
        y.x (LStar.woman1 b) (RStar.dB b)) =
        (ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a)) +
        ratListSum G.allA (fun a => y.x (LStar.woman1 b) (RStar.manA a))) +
        (y.x (LStar.woman0 b) (RStar.dB b) + y.x (LStar.woman1 b) (RStar.dB b)) := by
      simp only [Rat.add_assoc]
      congr 1
      rw [Rat.add_comm (y.x (LStar.woman0 b) (RStar.dB b)), Rat.add_assoc,
        Rat.add_comm (y.x (LStar.woman1 b) (RStar.dB b)) (y.x (LStar.woman0 b) (RStar.dB b))]
    rwa [hrew, hsum_dB] at h2
  have this := rat_add_le_right (-1 : Rat) hle
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_assoc, Rat.add_neg_cancel,
    Rat.add_zero] at this
  exact this

private theorem star_womanB_sum_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G)) (b : β) :
    ratListSum G.allA (fun a => y.x (LStar.man0 a) (RStar.womanB b) +
      y.x (LStar.man1 a) (RStar.womanB b)) ≤ 1 := by
  have hd := y.degB_le (RStar.womanB b)
  dsimp only [starGraph] at hd
  rw [ratListSum_allLStar] at hd
  have hw0_nn : 0 ≤ ratListSum G.allB (fun b' => y.x (LStar.woman0 b') (RStar.womanB b)) :=
    ratListSum_nonneg fun b' _ => y.nonneg _ _
  have hw1 : ratListSum G.allB (fun b' => y.x (LStar.woman1 b') (RStar.womanB b)) = 0 :=
    ratListSum_eq_zero_of_forall fun b' _ =>
      y_zero_of_noEdge y (by simp [starGraph, MarriageInstance.hasEdge, prefLStar])
  rw [hw1, Rat.add_zero, ← ratListSum_add] at hd
  exact Rat.le_trans (by
    have h := rat_add_le_left (ratListSum G.allA (fun a =>
      y.x (LStar.man0 a) (RStar.womanB b) + y.x (LStar.man1 a) (RStar.womanB b))) hw0_nn
    rw [Rat.add_zero] at h; exact h) hd

private theorem rat_inv_two_nonneg : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
  Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))

private theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl

private theorem rat_div_two_le_one {x : Rat} (hx : x ≤ 2) : x / 2 ≤ 1 := by
  have hmul := Rat.mul_le_mul_of_nonneg_right hx rat_inv_two_nonneg
  have h2nz : (2 : Rat) ≠ 0 := by decide
  have h1 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 h2nz
  rw [Rat.div_def]
  rwa [h1] at hmul

/-- Linear projection `π : P_Rothblum(G*) → FracMatching G` mapping a fractional matching `y`
of `starGraph G` (with saturated right degrees) to `G`. -/
def starToBaseFrac {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (y : FracMatching (starGraph G))
    (hyB : ∀ r, ratListSum (allLStar G) (fun l => y.x l r) = 1) : FracMatching G where
  x a b := (y.x (LStar.man0 a) (RStar.womanB b) + y.x (LStar.man1 a) (RStar.womanB b) +
    y.x (LStar.woman0 b) (RStar.manA a) + y.x (LStar.woman1 b) (RStar.manA a)) / 2
  nonneg := fun a b => by
    rw [Rat.div_def]
    refine Rat.mul_nonneg ?_ rat_inv_two_nonneg
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (y.nonneg _ _) (y.nonneg _ _))
      (y.nonneg _ _)) (y.nonneg _ _)
  support := fun a b hno => by
    have hnoA : b ∉ G.prefA a := fun h => by rw [(G.hasEdge_iff a b).mpr h] at hno; cases hno
    have hnoB : a ∉ G.prefB b := fun h => by rw [(G.hasEdge_iff_B a b).mpr h] at hno; cases hno
    have h01 : y.x (LStar.man0 a) (RStar.womanB b) = 0 := y_zero_of_noEdge y
      (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hnoA])
    have h11 : y.x (LStar.man1 a) (RStar.womanB b) = 0 := y_zero_of_noEdge y
      (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hnoA])
    have h02 : y.x (LStar.woman0 b) (RStar.manA a) = 0 := y_zero_of_noEdge y
      (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hnoB])
    have h12 : y.x (LStar.woman1 b) (RStar.manA a) = 0 := y_zero_of_noEdge y
      (by simp [starGraph, MarriageInstance.hasEdge, prefLStar, hnoB])
    simp [h01, h11, h02, h12, Rat.div_def, Rat.add_zero, Rat.zero_mul]
  degA_le := fun a => by
    have hc : ratListSum G.allB (fun b =>
        (y.x (LStar.man0 a) (RStar.womanB b) + y.x (LStar.man1 a) (RStar.womanB b) +
          y.x (LStar.woman0 b) (RStar.manA a) + y.x (LStar.woman1 b) (RStar.manA a)) / 2) =
        (ratListSum G.allB (fun b => y.x (LStar.man0 a) (RStar.womanB b) +
          y.x (LStar.man1 a) (RStar.womanB b)) +
         ratListSum G.allB (fun b => y.x (LStar.woman0 b) (RStar.manA a) +
          y.x (LStar.woman1 b) (RStar.manA a))) / 2 := by
      simp only [Rat.div_def, ← ratListSum_mul_right]
      congr 1; rw [← ratListSum_add]
      exact ratListSum_congr fun b _ => by simp only [Rat.add_assoc]
    rw [hc]
    have h1 := rat_add_le_add (star_man0_man1_sum_le y hyB a) (star_manA_sum_le y a)
    rw [rat_one_add_one] at h1
    exact rat_div_two_le_one h1
  degB_le := fun b => by
    have hc : ratListSum G.allA (fun a =>
        (y.x (LStar.man0 a) (RStar.womanB b) + y.x (LStar.man1 a) (RStar.womanB b) +
          y.x (LStar.woman0 b) (RStar.manA a) + y.x (LStar.woman1 b) (RStar.manA a)) / 2) =
        (ratListSum G.allA (fun a => y.x (LStar.man0 a) (RStar.womanB b) +
          y.x (LStar.man1 a) (RStar.womanB b)) +
         ratListSum G.allA (fun a => y.x (LStar.woman0 b) (RStar.manA a) +
          y.x (LStar.woman1 b) (RStar.manA a))) / 2 := by
      simp only [Rat.div_def, ← ratListSum_mul_right]
      congr 1; rw [← ratListSum_add]
      exact ratListSum_congr fun a _ => by simp only [Rat.add_assoc]
    rw [hc]
    have h1 := rat_add_le_add (star_womanB_sum_le y b) (star_woman0_woman1_sum_le y hyB b)
    rw [rat_one_add_one] at h1
    exact rat_div_two_le_one h1

/-- For any stable matching `S` of `starGraph G`, `starToBaseFrac (ofMatching S)` equals
the half-integral projection `starProj`. -/
theorem starToBaseFrac_ofMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) :
    starToBaseFrac (FracMatching.ofMatching S)
      (stableMatching_isFracStable hS (star_stable_is_perfect G hS)).degB_eq =
      starProj (star_stable_is_perfect G hS) := by
  let hperf := star_stable_is_perfect G hS
  apply FracMatching.ext
  intro a b
  change ((if S.partnerA (.man0 a) = some (.womanB b) then (1 : Rat) else 0) +
    (if S.partnerA (.man1 a) = some (.womanB b) then 1 else 0) +
    (if S.partnerA (.woman0 b) = some (.manA a) then 1 else 0) +
    (if S.partnerA (.woman1 b) = some (.manA a) then 1 else 0)) / 2 =
    (((if (projS1 hperf).partnerA a = some b then (1 : Rat) else 0) +
      (if (projS2 hperf).partnerA a = some b then 1 else 0)) / 2)
  have h1 : (if S.partnerA (.man0 a) = some (.womanB b) then (1 : Rat) else 0) +
      (if S.partnerA (.man1 a) = some (.womanB b) then 1 else 0) =
      if (projS1 hperf).partnerA a = some b then 1 else 0 := by
    have hs1 : (projS1 hperf).partnerA a = some b ↔
        S.partnerA (.man0 a) = some (.womanB b) ∨ S.partnerA (.man1 a) = some (.womanB b) := by
      dsimp only [projS1]
      cases h0 : S.partnerA (.man0 a) with
      | none =>
          have hp := hperf.1 (.man0 a); rw [h0] at hp; cases hp
      | some r0 =>
          cases r0 with
          | womanB b0 =>
              simp only [Option.some.injEq]
              constructor
              · intro he; subst he; exact Or.inl rfl
              · rintro (he | h1)
                · injection he
                · exfalso
                  have hs0 := (S.symm (.man0 a) (.womanB b0)).mp h0
                  have hs1 := (S.symm (.man1 a) (.womanB b)).mp h1
                  have hb0 := (projS1 hperf).symm a b0
                  cases h0' : S.partnerB (.dA a) with
                  | none => have hp := hperf.2 (.dA a); rw [h0'] at hp; cases hp
                  | some l =>
                      have hadj := ((starGraph G).hasEdge_iff_B l (.dA a)).mp (S.adjB h0')
                      simp only [starGraph, prefRStar, List.mem_cons, List.not_mem_nil, or_false] at hadj
                      rcases hadj with rfl | rfl
                      · have := (S.symm (.man0 a) (.dA a)).mpr h0'; rw [h0] at this; cases this
                      · have := (S.symm (.man1 a) (.dA a)).mpr h0'; rw [h1] at this; cases this
          | dA _ | manA _ | dB _ =>
              cases h1 : S.partnerA (.man1 a) with
              | none => simp
              | some r1 =>
                  cases r1 with
                  | womanB b1 => simp [Option.some.injEq]
                  | dA _ | manA _ | dB _ => simp
    have hdisj : ¬ (S.partnerA (.man0 a) = some (.womanB b) ∧
        S.partnerA (.man1 a) = some (.womanB b)) := fun ⟨ha0, ha1⟩ => by
      have hs0 := (S.symm (.man0 a) (.womanB b)).mp ha0
      have hs1' := (S.symm (.man1 a) (.womanB b)).mp ha1
      rw [hs0] at hs1'; cases hs1'
    by_cases hp0 : S.partnerA (.man0 a) = some (.womanB b) <;>
      by_cases hp1 : S.partnerA (.man1 a) = some (.womanB b)
    · exact absurd ⟨hp0, hp1⟩ hdisj
    · have hp : (projS1 hperf).partnerA a = some b := hs1.mpr (Or.inl hp0)
      simp [hp0, hp1, hp, Rat.add_zero]
    · have hp : (projS1 hperf).partnerA a = some b := hs1.mpr (Or.inr hp1)
      simp [hp0, hp1, hp, Rat.zero_add]
    · have hp : ¬ (projS1 hperf).partnerA a = some b := fun h => by
        rcases hs1.mp h with h0 | h1' <;> contradiction
      simp [hp0, hp1, hp, Rat.add_zero]
  have h2 : (if S.partnerA (.woman0 b) = some (.manA a) then (1 : Rat) else 0) +
      (if S.partnerA (.woman1 b) = some (.manA a) then 1 else 0) =
      if (projS2 hperf).partnerA a = some b then 1 else 0 := by
    have hs2 : (projS2 hperf).partnerA a = some b ↔
        S.partnerA (.woman0 b) = some (.manA a) ∨ S.partnerA (.woman1 b) = some (.manA a) := by
      rw [S.symm (.woman0 b) (.manA a), S.symm (.woman1 b) (.manA a)]
      dsimp only [projS2]
      cases hm : S.partnerB (.manA a) with
      | none => simp
      | some l =>
          cases l with
          | woman0 b0 => simp [Option.some.injEq]
          | woman1 b1 => simp [Option.some.injEq]
          | man0 _ | man1 _ => simp
    have hdisj : ¬ (S.partnerA (.woman0 b) = some (.manA a) ∧
        S.partnerA (.woman1 b) = some (.manA a)) := fun ⟨ha0, ha1⟩ => by
      have hs0 := (S.symm (.woman0 b) (.manA a)).mp ha0
      have hs1' := (S.symm (.woman1 b) (.manA a)).mp ha1
      rw [hs0] at hs1'; cases hs1'
    by_cases hp0 : S.partnerA (.woman0 b) = some (.manA a) <;>
      by_cases hp1 : S.partnerA (.woman1 b) = some (.manA a)
    · exact absurd ⟨hp0, hp1⟩ hdisj
    · have hp : (projS2 hperf).partnerA a = some b := hs2.mpr (Or.inl hp0)
      simp [hp0, hp1, hp, Rat.add_zero]
    · have hp : (projS2 hperf).partnerA a = some b := hs2.mpr (Or.inr hp1)
      simp [hp0, hp1, hp, Rat.zero_add]
    · have hp : ¬ (projS2 hperf).partnerA a = some b := fun h => by
        rcases hs2.mp h with h0 | h1' <;> contradiction
      simp [hp0, hp1, hp, Rat.add_zero]
  rw [Rat.add_assoc _ (if S.partnerA (.woman0 b) = some (.manA a) then (1 : Rat) else 0),
    h1, h2]

/-! ## Section 2: Extended Formulation `Q_full(G)`, `Theorem 9`, & `-1/2` Boundary -/

private theorem manFracDelta_linear {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (comb : List (Rat × FracMatching H))
    (hsum1 : ratListSum comb Prod.fst = 1)
    (x : FracMatching H) (hx : ∀ l r, x.x l r = ratListSum comb (fun e => e.1 * e.2.x l r))
    (M : Matching H) :
    manFracDelta H x M = ratListSum comb (fun e => e.1 * manFracDelta H e.2 M) := by
  dsimp only [manFracDelta]
  have hc : ratListSum H.allA
      (fun a => manEval H x a fun z => (H.voteA a z (M.partnerA a) : Rat)) =
      ratListSum H.allA (fun a => ratListSum comb
        (fun e => e.1 * manEval H e.2 a fun z => (H.voteA a z (M.partnerA a) : Rat))) :=
    ratListSum_congr fun a _ => by
      dsimp only [manEval, FracMatching.lastA]
      have hsum_term : ratListSum H.allB (fun b' => x.x a b' * (H.voteA a (some b') (M.partnerA a) : Rat)) =
          ratListSum comb (fun e => e.1 * ratListSum H.allB
            (fun b' => e.2.x a b' * (H.voteA a (some b') (M.partnerA a) : Rat))) := by
        have h1 : ratListSum H.allB (fun b' => x.x a b' * (H.voteA a (some b') (M.partnerA a) : Rat)) =
            ratListSum H.allB (fun b' => ratListSum comb
              (fun e => e.1 * (e.2.x a b' * (H.voteA a (some b') (M.partnerA a) : Rat)))) :=
          ratListSum_congr fun b' _ => by
            rw [hx a b', ratListSum_mul_right]
            exact ratListSum_congr fun e _ => Rat.mul_assoc _ _ _
        rw [h1, ratListSum_swap]
        exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]
      have hlast_term : (1 - ratListSum H.allB (fun b => x.x a b)) *
            (H.voteA a none (M.partnerA a) : Rat) =
          ratListSum comb (fun e =>
            e.1 * ((1 - ratListSum H.allB (fun b => e.2.x a b)) *
              (H.voteA a none (M.partnerA a) : Rat))) := by
        have hdeg : ratListSum H.allB (fun b => x.x a b) =
            ratListSum comb (fun e => e.1 * ratListSum H.allB (fun b => e.2.x a b)) := by
          have h1 : ratListSum H.allB (fun b => x.x a b) =
              ratListSum H.allB (fun b => ratListSum comb (fun e => e.1 * e.2.x a b)) :=
            ratListSum_congr fun b _ => hx a b
          rw [h1, ratListSum_swap]
          exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]
        have hlhs : 1 - ratListSum H.allB (fun b => x.x a b) =
            ratListSum comb (fun e => e.1 - e.1 * ratListSum H.allB (fun b => e.2.x a b)) := by
          rw [← hsum1, hdeg, ← ratListSum_sub]
        rw [hlhs, ratListSum_mul_right]
        refine ratListSum_congr fun e _ => ?_
        have h1 : (e.1 - e.1 * ratListSum H.allB (fun b => e.2.x a b)) *
            (H.voteA a none (M.partnerA a) : Rat) =
            e.1 * ((1 - ratListSum H.allB (fun b => e.2.x a b)) *
              (H.voteA a none (M.partnerA a) : Rat)) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul,
            Rat.neg_mul, Rat.mul_assoc, ← Rat.mul_neg, ← Rat.neg_mul,
            Rat.add_mul, Rat.one_mul, Rat.mul_add]
        exact h1
      rw [hsum_term, hlast_term, ← ratListSum_add]
      exact ratListSum_congr fun e _ => by rw [Rat.mul_add]
  rw [hc, ratListSum_swap]
  exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]

/-- Any finite convex combination of popular fractional matchings is popular. -/
theorem popularFrac_of_convexCombo {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (comb : List (Rat × FracMatching G))
    (hpos : ∀ e ∈ comb, 0 < e.1) (hsum1 : ratListSum comb Prod.fst = 1)
    (hpop : ∀ e ∈ comb, IsPopularFrac G e.2)
    (x : FracMatching G) (hx : ∀ a b, x.x a b = ratListSum comb (fun e => e.1 * e.2.x a b)) :
    IsPopularFrac G x := fun M => by
  have h1 := manFracDelta_linear G comb hsum1 x hx M
  let combOp : List (Rat × FracMatching G.op) := comb.map fun e => (e.1, e.2.op)
  have hsum1Op : ratListSum combOp Prod.fst = 1 := by
    dsimp only [combOp]; rw [ratListSum_map]; exact hsum1
  have hxOp : ∀ b a, x.op.x b a = ratListSum combOp (fun e => e.1 * e.2.x b a) := fun b a => by
    dsimp only [combOp, FracMatching.op]
    rw [ratListSum_map]
    exact hx a b
  have h2 := manFracDelta_linear G.op combOp hsum1Op x.op hxOp M.op
  dsimp only [combOp] at h2
  rw [ratListSum_map] at h2
  have hfd : fracDelta G x M = ratListSum comb (fun e => e.1 * fracDelta G e.2 M) := by
    dsimp only [fracDelta]
    rw [h1, h2, ← ratListSum_add]
    exact ratListSum_congr fun e _ => by rw [Rat.mul_add]
  rw [hfd]
  exact ratListSum_nonneg fun e he => Rat.mul_nonneg (Rat.le_of_lt (hpos e he)) (hpop e he M)

/-- Membership in `Q_full(G)`: `x` is a finite convex combination of full popular
half-integral matchings (`FullHalfIntMatching G`). -/
def IsFullHalfIntConvexCombo {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (x : FracMatching G) : Prop :=
  ∃ comb : List (Rat × FullHalfIntMatching G),
    (∀ e ∈ comb, 0 < e.1) ∧ ratListSum comb Prod.fst = 1 ∧
    ∀ a b, x.x a b = ratListSum comb (fun e => e.1 * e.2.toFrac.x a b)

private noncomputable def weightedFracSum {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} (comb : List (Rat × FracMatching H))
    (hpos : ∀ e ∈ comb, 0 < e.1) (hsum1 : ratListSum comb Prod.fst = 1) :
    FracMatching H where
  x l r := ratListSum comb (fun e => e.1 * e.2.x l r)
  nonneg := fun l r => ratListSum_nonneg fun e he =>
    Rat.mul_nonneg (Rat.le_of_lt (hpos e he)) (e.2.nonneg l r)
  support := fun l r hno => ratListSum_eq_zero_of_forall fun e _ => by
    rw [y_zero_of_noEdge e.2 hno, Rat.mul_zero]
  degA_le := fun l => by
    have h1 : ratListSum H.allB (fun r => ratListSum comb (fun e => e.1 * e.2.x l r)) =
        ratListSum comb (fun e => e.1 * ratListSum H.allB (fun r => e.2.x l r)) := by
      rw [ratListSum_swap]
      exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]
    rw [h1, ← hsum1]
    exact ratListSum_le_ratListSum fun e he => by
      have hm := Rat.mul_le_mul_of_nonneg_left (e.2.degA_le l) (Rat.le_of_lt (hpos e he))
      rwa [Rat.mul_one] at hm
  degB_le := fun r => by
    have h1 : ratListSum H.allA (fun l => ratListSum comb (fun e => e.1 * e.2.x l r)) =
        ratListSum comb (fun e => e.1 * ratListSum H.allA (fun l => e.2.x l r)) := by
      rw [ratListSum_swap]
      exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]
    rw [h1, ← hsum1]
    exact ratListSum_le_ratListSum fun e he => by
      have hm := Rat.mul_le_mul_of_nonneg_left (e.2.degB_le r) (Rat.le_of_lt (hpos e he))
      rwa [Rat.mul_one] at hm

private theorem weightedFracSum_isFracStable {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {H : MarriageInstance γ δ} (comb : List (Rat × FracMatching H))
    (hpos : ∀ e ∈ comb, 0 < e.1) (hsum1 : ratListSum comb Prod.fst = 1)
    (hst : ∀ e ∈ comb, IsFracStable H e.2) :
    IsFracStable H (weightedFracSum comb hpos hsum1) where
  degA_eq := fun l => by
    dsimp only [weightedFracSum]
    rw [ratListSum_swap]
    have hc : ratListSum comb (fun e => ratListSum H.allB (fun r => e.1 * e.2.x l r)) =
        ratListSum comb Prod.fst :=
      ratListSum_congr fun e he => by
        rw [← ratListSum_mul_left, (hst e he).degA_eq l, Rat.mul_one]
    rw [hc, hsum1]
  degB_eq := fun r => by
    dsimp only [weightedFracSum]
    rw [ratListSum_swap]
    have hc : ratListSum comb (fun e => ratListSum H.allA (fun l => e.1 * e.2.x l r)) =
        ratListSum comb Prod.fst :=
      ratListSum_congr fun e he => by
        rw [← ratListSum_mul_left, (hst e he).degB_eq r, Rat.mul_one]
    rw [hc, hsum1]
  rothblum := fun l r hadj => by
    have hF : prefixPrefA H (weightedFracSum comb hpos hsum1) l r =
        ratListSum comb (fun e => e.1 * prefixPrefA H e.2 l r) := by
      dsimp only [prefixPrefA, weightedFracSum]
      have h1 : ratListSum (H.prefA l) (fun r' => if listRank r' (H.prefA l) ≤ listRank r (H.prefA l)
          then ratListSum comb (fun e => e.1 * e.2.x l r') else 0) =
          ratListSum (H.prefA l) (fun r' => ratListSum comb
            (fun e => e.1 * (if listRank r' (H.prefA l) ≤ listRank r (H.prefA l) then e.2.x l r' else 0))) :=
        ratListSum_congr fun r' _ => by
          by_cases hc : listRank r' (H.prefA l) ≤ listRank r (H.prefA l)
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            exact (ratListSum_eq_zero_of_forall fun _ _ => Rat.mul_zero _).symm
      rw [h1, ratListSum_swap]
      exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]
    have hG : strictPrefB H (weightedFracSum comb hpos hsum1) l r =
        ratListSum comb (fun e => e.1 * strictPrefB H e.2 l r) := by
      dsimp only [strictPrefB, weightedFracSum]
      have h1 : ratListSum (H.prefB r) (fun l' => if listRank l' (H.prefB r) < listRank l (H.prefB r)
          then ratListSum comb (fun e => e.1 * e.2.x l' r) else 0) =
          ratListSum (H.prefB r) (fun l' => ratListSum comb
            (fun e => e.1 * (if listRank l' (H.prefB r) < listRank l (H.prefB r) then e.2.x l' r else 0))) :=
        ratListSum_congr fun l' _ => by
          by_cases hc : listRank l' (H.prefB r) < listRank l (H.prefB r)
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            exact (ratListSum_eq_zero_of_forall fun _ _ => Rat.mul_zero _).symm
      rw [h1, ratListSum_swap]
      exact ratListSum_congr fun e _ => by rw [ratListSum_mul_left]
    rw [hF, hG, ← ratListSum_add, ← hsum1]
    exact ratListSum_le_ratListSum fun e he => by
      have hm := Rat.mul_le_mul_of_nonneg_left ((hst e he).rothblum l r hadj)
        (Rat.le_of_lt (hpos e he))
      rw [Rat.mul_one] at hm
      rwa [Rat.mul_add] at hm

private noncomputable def starCombEntry {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (e : Rat × FullHalfIntMatching G) :
    Rat × FracMatching (starGraph G) :=
  (e.1, FracMatching.ofMatching (surjLift e.2))

private theorem starToBaseFrac_surjLift {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (m : FullHalfIntMatching G) :
    starToBaseFrac (FracMatching.ofMatching (surjLift m))
      (stableMatching_isFracStable (surjLift_stable m) (surjLift_perfect m)).degB_eq =
      m.toFrac := by
  have h1 : starToBaseFrac (FracMatching.ofMatching (surjLift m))
      (stableMatching_isFracStable (surjLift_stable m)
        (star_stable_is_perfect G (surjLift_stable m))).degB_eq =
      starProj (star_stable_is_perfect G (surjLift_stable m)) :=
    starToBaseFrac_ofMatching (surjLift_stable m)
  exact h1.trans (surjLift_proj m)

private theorem starToBaseFrac_surjLift_x {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (m : FullHalfIntMatching G) (a : α) (b : β) :
    ((FracMatching.ofMatching (surjLift m)).x (.man0 a) (.womanB b) +
      (FracMatching.ofMatching (surjLift m)).x (.man1 a) (.womanB b) +
      (FracMatching.ofMatching (surjLift m)).x (.woman0 b) (.manA a) +
      (FracMatching.ofMatching (surjLift m)).x (.woman1 b) (.manA a)) / 2 =
      m.toFrac.x a b :=
  congrArg (fun f : FracMatching G => f.x a b) (starToBaseFrac_surjLift m)

private theorem starProjFull_eq_starToBase_x {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) (a : α) (b : β) :
    (starProjFull hS).toFrac.x a b =
      ((FracMatching.ofMatching S).x (.man0 a) (.womanB b) +
        (FracMatching.ofMatching S).x (.man1 a) (.womanB b) +
        (FracMatching.ofMatching S).x (.woman0 b) (.manA a) +
        (FracMatching.ofMatching S).x (.woman1 b) (.manA a)) / 2 := by
  have h1 := congrArg (fun f : FracMatching G => f.x a b) (starToBaseFrac_ofMatching hS)
  have h2 : (starProjFull hS).toFrac.x a b =
      (starProj (star_stable_is_perfect G hS)).x a b := rfl
  rw [h2, ← h1]; rfl

/-- Exact polytope equivalence on `Q_full(G)`: `x ∈ conv(FullPopHalfInt(G))` iff
`x = starToBaseFrac y` for some `y ∈ P_Rothblum(starGraph G)`. -/
theorem qfull_iff_star_rothblum {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (x : FracMatching G) :
    IsFullHalfIntConvexCombo G x ↔
      ∃ (y : FracMatching (starGraph G)) (hy : IsFracStable (starGraph G) y),
        starToBaseFrac y hy.degB_eq = x := by
  constructor
  · rintro ⟨comb, hpos, hsum1, hx⟩
    let combS : List (Rat × FracMatching (starGraph G)) := comb.map starCombEntry
    have hposS : ∀ e ∈ combS, 0 < e.1 := fun e he => by
      rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
      exact hpos p hp
    have hsum1S : ratListSum combS Prod.fst = 1 := by
      dsimp only [combS]; rw [ratListSum_map]; exact hsum1
    have hstS : ∀ e ∈ combS, IsFracStable (starGraph G) e.2 := fun e he => by
      rcases List.mem_map.mp he with ⟨p, _, rfl⟩
      exact stableMatching_isFracStable (surjLift_stable p.2) (surjLift_perfect p.2)
    let y := weightedFracSum combS hposS hsum1S
    have hy : IsFracStable (starGraph G) y := weightedFracSum_isFracStable combS hposS hsum1S hstS
    have hy_x : ∀ l r, y.x l r =
        ratListSum comb (fun p => p.1 * (FracMatching.ofMatching (surjLift p.2)).x l r) := by
      intro l r
      dsimp only [y, weightedFracSum, combS]
      rw [ratListSum_map]; rfl
    refine ⟨y, hy, FracMatching.ext fun a b => ?_⟩
    change (y.x (.man0 a) (.womanB b) + y.x (.man1 a) (.womanB b) +
      y.x (.woman0 b) (.manA a) + y.x (.woman1 b) (.manA a)) / 2 = x.x a b
    rw [hy_x (.man0 a) (.womanB b), hy_x (.man1 a) (.womanB b),
      hy_x (.woman0 b) (.manA a), hy_x (.woman1 b) (.manA a),
      Rat.div_def, ← ratListSum_add, ← ratListSum_add, ← ratListSum_add,
      ratListSum_mul_right, hx a b]
    refine ratListSum_congr fun p _ => ?_
    rw [← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, Rat.mul_assoc, ← Rat.div_def,
      starToBaseFrac_surjLift_x p.2 a b]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨combM, hpos, hsum1, hst, hy_eq⟩ := rts_convex_decomp hy
    let combF : List (Rat × FullHalfIntMatching G) :=
      combM.pmap (fun e (he : e ∈ combM) => (e.1, starProjFull (hst e he))) (fun _ he => he)
    refine ⟨combF, fun f hf => ?_, ?_, fun a b => ?_⟩
    · rcases List.mem_pmap.mp hf with ⟨e, he, _, rfl⟩
      exact hpos e he
    · dsimp only [combF]
      have hfst : ∀ (l : List (Rat × Matching (starGraph G)))
          (hl : ∀ e ∈ l, e ∈ combM),
          ratListSum (l.pmap (fun e (he : e ∈ combM) => (e.1, starProjFull (hst e he))) hl)
            Prod.fst = ratListSum l Prod.fst := fun l => by
        induction l with
        | nil => intro _; simp [ratListSum_nil]
        | cons hd tl ih =>
            intro hl
            simp only [List.pmap, ratListSum_cons]
            rw [ih (fun e he => hl e (List.mem_cons_of_mem hd he))]
      rw [hfst combM (fun _ he => he), hsum1]
    · have hsum_x : ∀ (l : List (Rat × Matching (starGraph G)))
          (hl : ∀ e ∈ l, e ∈ combM),
          ratListSum (l.pmap (fun e (he : e ∈ combM) => (e.1, starProjFull (hst e he))) hl)
            (fun f => f.1 * f.2.toFrac.x a b) =
          ratListSum l (fun e => e.1 * (((FracMatching.ofMatching e.2).x (.man0 a) (.womanB b) +
            (FracMatching.ofMatching e.2).x (.man1 a) (.womanB b) +
            (FracMatching.ofMatching e.2).x (.woman0 b) (.manA a) +
            (FracMatching.ofMatching e.2).x (.woman1 b) (.manA a)) / 2)) := fun l => by
        induction l with
        | nil => intro _; simp [ratListSum_nil]
        | cons hd tl ih =>
            intro hl
            simp only [List.pmap, ratListSum_cons]
            rw [starProjFull_eq_starToBase_x (hst hd (hl hd List.mem_cons_self)) a b,
              ih (fun e he => hl e (List.mem_cons_of_mem hd he))]
      dsimp only [combF]
      rw [hsum_x combM (fun _ he => he)]
      change (y.x (.man0 a) (.womanB b) + y.x (.man1 a) (.womanB b) +
        y.x (.woman0 b) (.manA a) + y.x (.woman1 b) (.manA a)) / 2 = _
      rw [hy_eq (.man0 a) (.womanB b), hy_eq (.man1 a) (.womanB b),
        hy_eq (.woman0 b) (.manA a), hy_eq (.woman1 b) (.manA a)]
      simp only [Rat.div_def]
      rw [← ratListSum_add, ← ratListSum_add, ← ratListSum_add, ratListSum_mul_right]
      exact ratListSum_congr fun e _ => by
        rw [← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add, Rat.mul_assoc]

/-- Linear edge cost objective `∑_{(a, b)} c(a, b) * x(a, b)` over a matching polytope. -/
def fracCost {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (H : MarriageInstance γ δ) (c : γ → δ → Rat) (x : FracMatching H) : Rat :=
  ratListSum H.allA (fun a => ratListSum H.allB (fun b => c a b * x.x a b))

/-- Lifted edge cost on `starGraph G` whose value equals `fracCost G c (π(y))` (`c / 2` on
each of the four copies of `(a, b)`, `0` on dummies/self-loops). -/
def starCost {α β : Type} (c : α → β → Rat) : LStar α β → RStar α β → Rat
  | LStar.man0 a, RStar.womanB b => c a b / 2
  | LStar.man1 a, RStar.womanB b => c a b / 2
  | LStar.woman0 b, RStar.manA a => c a b / 2
  | LStar.woman1 b, RStar.manA a => c a b / 2
  | _, _ => 0

/-- Exact cost preservation under `π`: `fracCost (starGraph G) (starCost c) y =
fracCost G c (starToBaseFrac y hyB)`. -/
theorem fracCost_starToBaseFrac {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (c : α → β → Rat)
    (y : FracMatching (starGraph G))
    (hyB : ∀ r, ratListSum (allLStar G) (fun l => y.x l r) = 1) :
    fracCost (starGraph G) (starCost c) y = fracCost G c (starToBaseFrac y hyB) := by
  dsimp only [fracCost, starGraph]
  rw [ratListSum_allLStar]
  have hm0 : ratListSum G.allA (fun a => ratListSum (allRStar G)
      (fun r => starCost c (.man0 a) r * y.x (.man0 a) r)) =
      ratListSum G.allA (fun a => ratListSum G.allB
        (fun b => (c a b / 2) * y.x (.man0 a) (.womanB b))) :=
    ratListSum_congr fun a _ => by
      rw [ratListSum_allRStar]
      simp only [starCost, Rat.zero_mul, ratListSum_zero, Rat.add_zero]
  have hm1 : ratListSum G.allA (fun a => ratListSum (allRStar G)
      (fun r => starCost c (.man1 a) r * y.x (.man1 a) r)) =
      ratListSum G.allA (fun a => ratListSum G.allB
        (fun b => (c a b / 2) * y.x (.man1 a) (.womanB b))) :=
    ratListSum_congr fun a _ => by
      rw [ratListSum_allRStar]
      simp only [starCost, Rat.zero_mul, ratListSum_zero, Rat.add_zero]
  have hw0 : ratListSum G.allB (fun b => ratListSum (allRStar G)
      (fun r => starCost c (.woman0 b) r * y.x (.woman0 b) r)) =
      ratListSum G.allB (fun b => ratListSum G.allA
        (fun a => (c a b / 2) * y.x (.woman0 b) (.manA a))) :=
    ratListSum_congr fun b _ => by
      rw [ratListSum_allRStar]
      simp only [starCost, Rat.zero_mul, ratListSum_zero, Rat.zero_add, Rat.add_zero]
  have hw1 : ratListSum G.allB (fun b => ratListSum (allRStar G)
      (fun r => starCost c (.woman1 b) r * y.x (.woman1 b) r)) =
      ratListSum G.allB (fun b => ratListSum G.allA
        (fun a => (c a b / 2) * y.x (.woman1 b) (.manA a))) :=
    ratListSum_congr fun b _ => by
      rw [ratListSum_allRStar]
      simp only [starCost, Rat.zero_mul, ratListSum_zero, Rat.zero_add, Rat.add_zero]
  rw [hm0, hm1, hw0, hw1, ratListSum_swap G.allB G.allA (fun b a => (c a b / 2) * _),
    ratListSum_swap G.allB G.allA (fun b a => (c a b / 2) * _),
    ← ratListSum_add, ← ratListSum_add, ← ratListSum_add]
  refine ratListSum_congr fun a _ => ?_
  rw [← ratListSum_add, ← ratListSum_add, ← ratListSum_add]
  refine ratListSum_congr fun b _ => ?_
  dsimp only [starToBaseFrac]
  simp only [Rat.div_def]
  rw [Rat.mul_comm (c a b) (2 : Rat)⁻¹, Rat.mul_assoc (2 : Rat)⁻¹ (c a b),
    Rat.mul_assoc (2 : Rat)⁻¹ (c a b), Rat.mul_assoc (2 : Rat)⁻¹ (c a b),
    Rat.mul_assoc (2 : Rat)⁻¹ (c a b), ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add,
    ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add,
    Rat.mul_comm (2 : Rat)⁻¹ (c a b * _), Rat.mul_assoc (c a b) _ (2 : Rat)⁻¹]
  simp only [Rat.add_assoc]

/-- **Theorem 9 (`Kavitha 2016`, `Q_full(G)` Extended Formulation & Minimum-Cost):**
Every `y ∈ P_Rothblum(G*)` projects to a popular fractional matching in `Q_full(G)`,
`Q_full(G) = π(P_Rothblum(G*))`, and optimizing any linear cost `c` over `Q_full(G)` is
equivalent to optimizing `starCost c` over `P_Rothblum(G*)`. (Scoped strictly to `Q_full(G)`;
the unproved `p. 22:12` non-full remark is deliberately omitted.) -/
theorem thm9_Qfull_EF_and_minCost {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) :
    (∀ (y : FracMatching (starGraph G)) (hy : IsFracStable (starGraph G) y),
      IsFullHalfIntConvexCombo G (starToBaseFrac y hy.degB_eq) ∧
      IsPopularFrac G (starToBaseFrac y hy.degB_eq)) ∧
    (∀ x, IsFullHalfIntConvexCombo G x ↔
      ∃ (y : FracMatching (starGraph G)) (hy : IsFracStable (starGraph G) y),
        starToBaseFrac y hy.degB_eq = x) ∧
    (∀ (c : α → β → Rat) (k : Rat),
      (∃ x, IsFullHalfIntConvexCombo G x ∧ fracCost G c x ≤ k) ↔
      (∃ (y : FracMatching (starGraph G)) (_hy : IsFracStable (starGraph G) y),
        fracCost (starGraph G) (starCost c) y ≤ k)) := by
  refine ⟨fun y hy => ?_, fun x => qfull_iff_star_rothblum x, fun c k => ?_⟩
  · have hq := (qfull_iff_star_rothblum (starToBaseFrac y hy.degB_eq)).mpr ⟨y, hy, rfl⟩
    obtain ⟨comb, hpos, hsum1, hx⟩ := hq
    let combFrac : List (Rat × FracMatching G) := comb.map fun e => (e.1, e.2.toFrac)
    have hposF : ∀ e ∈ combFrac, 0 < e.1 := fun e he => by
      rcases List.mem_map.mp he with ⟨p, hp, rfl⟩; exact hpos p hp
    have hsum1F : ratListSum combFrac Prod.fst = 1 := by
      dsimp only [combFrac]; rw [ratListSum_map]; exact hsum1
    have hpopF : ∀ e ∈ combFrac, IsPopularFrac G e.2 := fun e he => by
      rcases List.mem_map.mp he with ⟨p, _, rfl⟩; exact p.2.isPopularFrac
    have hxF : ∀ a b, (starToBaseFrac y hy.degB_eq).x a b =
        ratListSum combFrac (fun e => e.1 * e.2.x a b) := fun a b => by
      dsimp only [combFrac]; rw [ratListSum_map]; exact hx a b
    exact ⟨⟨comb, hpos, hsum1, hx⟩, popularFrac_of_convexCombo combFrac hposF hsum1F hpopF _ hxF⟩
  · constructor
    · rintro ⟨x, hx, hcost⟩
      obtain ⟨y, hy, rfl⟩ := (qfull_iff_star_rothblum x).mp hx
      exact ⟨y, hy, by rw [fracCost_starToBaseFrac c y hy.degB_eq]; exact hcost⟩
    · rintro ⟨y, hy, hcost⟩
      exact ⟨starToBaseFrac y hy.degB_eq,
        (qfull_iff_star_rothblum _).mpr ⟨y, hy, rfl⟩,
        by rw [← fracCost_starToBaseFrac c y hy.degB_eq]; exact hcost⟩

/-- Separation boundary motivating the strict `Q_full(G)` scope (`Lemma 3` / `Theorem 9`):
when a half-integral matching `FracMatching.halfInt M₁ M₂` leaves vertex `a` matched in
`M₁` (`partnerA a = some b`) and unmatched in `M₂` (`partnerA a = none`), the self/last
vote term evaluates to `-(1 : Rat) / 2 ∉ ℤ`, unlike full half-integral matchings where
`value_p(u, ⊥) ∈ {-1, 0}`. -/
theorem nonfull_last_eval_neg_half {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M₁ M₂ : Matching G) {a : α} {b : β}
    (h1 : M₁.partnerA a = some b) (h2 : M₂.partnerA a = none) :
    manEval G (FracMatching.halfInt M₁ M₂) a (fun z => (G.voteA a none z : Rat)) =
      -(1 : Rat) / 2 := by
  dsimp only [manEval, FracMatching.lastA, FracMatching.halfInt, FracMatching.ofMatching]
  have hif1 : (if M₁.partnerA a = some b then (1 : Rat) else 0) = 1 := by simp [h1]
  have hif2 : (if M₂.partnerA a = some b then (1 : Rat) else 0) = 0 := by simp [h2]
  have hb : ratListSum G.allB (fun b' =>
      ((if M₁.partnerA a = some b' then (1 : Rat) else 0) +
        (if M₂.partnerA a = some b' then 1 else 0)) / 2 *
        (G.voteA a none (some b') : Rat)) = -(1 : Rat) / 2 := by
    have hs := ratListSum_eq_single G.nodupB (G.memB b)
      (f := fun b' => ((if M₁.partnerA a = some b' then (1 : Rat) else 0) +
        (if M₂.partnerA a = some b' then 1 else 0)) / 2 *
        (G.voteA a none (some b') : Rat))
      (fun b' _ hne => by simp [h1, h2, Ne.symm hne, Rat.div_def, Rat.add_zero, Rat.zero_mul])
    have hv : (G.voteA a none (some b) : Rat) = -1 := rfl
    rw [hs, hif1, hif2, Rat.add_zero, hv]
    simp only [Rat.div_def, Rat.neg_mul, Rat.one_mul, Rat.mul_neg, Rat.mul_one]
  have hdeg : ratListSum G.allB (fun b' =>
      ((if M₁.partnerA a = some b' then (1 : Rat) else 0) +
        (if M₂.partnerA a = some b' then 1 else 0)) / 2) = 1 / 2 := by
    have hs := ratListSum_eq_single G.nodupB (G.memB b)
      (f := fun b' => ((if M₁.partnerA a = some b' then (1 : Rat) else 0) +
        (if M₂.partnerA a = some b' then 1 else 0)) / 2)
      (fun b' _ hne => by simp [h1, h2, Ne.symm hne, Rat.div_def, Rat.add_zero, Rat.zero_mul])
    rw [hs, hif1, hif2, Rat.add_zero]
  rw [hb, hdeg, MarriageInstance.voteA_self]
  simp [Rat.mul_zero, Rat.add_zero]

end PNP.Kavitha16
