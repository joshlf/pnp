/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16BellmanFordWitnessCore
import PNP.Kavitha16CloneGraphAndSoundnessCore
import PNP.Kavitha16StarSoundnessCore
import PNP.Kavitha16SurjectivityCore

/-!
# Popular Half-Integral Matchings: `Lemmas 7–8` & Surjectivity (`Theorem 5`)

This module completes the surjectivity proof `f : SM(G*) → FullPopHalfInt(G)`
(`Kavitha 2016`, ICALP 2016, Section 4, Lemmas 7–8 and Theorem 5) in pure Lean 4
without Mathlib:

1. **`Lemmas 7–8` (`Section 1`):** No edge of `H'` (`man0`/`man1` vs `womanB`) or `H''`
   (`woman0`/`woman1` vs `manA`) blocks `surjLift p`, proved via dual feasibility bounds
   `sAVal + sBVal ≤ 2 * (α_a + β_b)` and Pairing Rules 1 & 2.
2. **`Theorem 5` (`Section 2`):** Non-blocking across all dummy/tail edges gives
   `surjLift_stable`, and combining with `surjLift_proj` proves
   `thm5_fullPopHalfInt_surjective`.
-/

set_option autoImplicit false

namespace PNP.Kavitha16

/-! ## Section 1: Preference-Rank Helpers & `Lemmas 7–8` -/

private theorem listRank_map_inj {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} (hinj : ∀ x y, f x = f y → x = y) (x : γ) :
    ∀ (l : List γ), listRank (f x) (l.map f) = listRank x l
  | [] => rfl
  | y :: ys => by
      simp only [List.map_cons, listRank]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hf : f x ≠ f y := fun h => hxy (hinj _ _ h)
        simp [hxy, hf, listRank_map_inj hinj x ys]

private theorem listRank_append_left {γ : Type} [DecidableEq γ]
    {x : γ} : ∀ {L R : List γ}, x ∈ L → listRank x (L ++ R) = listRank x L
  | [], _, hx => by cases hx
  | y :: ys, R, hx => by
      simp only [List.cons_append, listRank]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, listRank_append_left ((List.mem_cons.mp hx).resolve_left hxy)]

private theorem listRank_append_right {γ : Type} [DecidableEq γ]
    {x : γ} : ∀ {L R : List γ}, x ∉ L → listRank x (L ++ R) = L.length + listRank x R
  | [], _, _ => by simp
  | y :: ys, R, hn => by
      simp only [List.mem_cons, not_or] at hn
      simp only [List.cons_append, listRank, hn.1, ↓reduceIte, List.length_cons]
      rw [listRank_append_right hn.2]; omega

private theorem listRank_mid_append {γ : Type} [DecidableEq γ]
    {A B C : List γ} {x : γ} (hA : x ∉ A) (hB : x ∈ B) :
    listRank x (A ++ B ++ C) = A.length + listRank x B := by
  rw [listRank_append_left (List.mem_append_right _ hB), listRank_append_right hA]

private theorem listRank_tail_not_lt {γ : Type} [DecidableEq γ]
    {pre : List γ} {x y : γ} (hn : x ∉ pre) (hy : y ∈ pre ++ [x]) :
    ¬ (listRank x (pre ++ [x]) < listRank y (pre ++ [x])) := by
  induction pre with
  | nil =>
      simp only [List.nil_append, List.mem_singleton] at hy
      subst hy; simp [listRank]
  | cons z zs ih =>
      simp only [List.mem_cons, not_or] at hn
      simp only [List.cons_append, listRank, hn.1, ↓reduceIte]
      by_cases hyz : y = z
      · simp [hyz]
      · simp only [hyz, ↓reduceIte]
        have := ih hn.2 ((List.mem_cons.mp hy).resolve_left hyz)
        omega

private theorem sAVal_of_vote_betterA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b b₀ : β}
    (hp : betterA p a = some b₀) (hv : G.voteA a (some b) (some b₀) = 1) :
    sAVal p a b = 2 := by
  cases h1 : p.M₁.partnerA a with
  | none => simp [betterA, h1] at hp
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          rcases better_worse_A_cases p h1 h2 with ⟨rfl, hbt, _⟩ |
            ⟨_, bt, _, _, hbt, _, _, _, _, _, hgt, _⟩
          · rw [hbt] at hp; injection hp with e; subst b₀
            simp [sAVal, h1, h2, hv]
          · rw [hbt] at hp; injection hp with e; subst b₀
            exact hgt b hv

private theorem sAVal_of_vote_worseA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a : α} {b b₀ : β}
    (hp : worseA p a = some b₀) (hv : G.voteA a (some b) (some b₀) = 1) :
    0 ≤ sAVal p a b := by
  cases h1 : p.M₁.partnerA a with
  | none => simp [worseA, h1] at hp
  | some b₁ =>
      have h2s : (p.M₂.partnerA a).isSome = true := by rw [← p.fullA a, h1]; rfl
      cases h2 : p.M₂.partnerA a with
      | none => rw [h2] at h2s; cases h2s
      | some b₂ =>
          rcases better_worse_A_cases p h1 h2 with ⟨rfl, _, hws, _⟩ |
            ⟨_, _, ws, _, _, hws, _, _, _, _, _, hgt⟩
          · rw [hws] at hp; injection hp with e; subst b₀
            simp [sAVal, h1, h2, hv]
          · rw [hws] at hp; injection hp with e; subst b₀
            exact hgt b hv

private theorem sBVal_of_vote_betterB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a a₀ : α} {b : β}
    (hp : betterB p b = some a₀) (hv : G.voteB b (some a) (some a₀) = 1) :
    sBVal p a b = 2 := by
  cases h1 : p.M₁.partnerB b with
  | none => simp [betterB, h1] at hp
  | some a₁ =>
      have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1]; rfl
      cases h2 : p.M₂.partnerB b with
      | none => rw [h2] at h2s; cases h2s
      | some a₂ =>
          rcases better_worse_B_cases p h1 h2 with ⟨rfl, hbt, _⟩ |
            ⟨_, bt, _, _, hbt, _, _, _, _, _, hgt, _⟩
          · rw [hbt] at hp; injection hp with e; subst a₀
            simp [sBVal, h1, h2, hv]
          · rw [hbt] at hp; injection hp with e; subst a₀
            exact hgt a hv

private theorem sBVal_of_vote_worseB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) {a a₀ : α} {b : β}
    (hp : worseB p b = some a₀) (hv : G.voteB b (some a) (some a₀) = 1) :
    0 ≤ sBVal p a b := by
  cases h1 : p.M₁.partnerB b with
  | none => simp [worseB, h1] at hp
  | some a₁ =>
      have h2s : (p.M₂.partnerB b).isSome = true := by rw [← p.fullB b, h1]; rfl
      cases h2 : p.M₂.partnerB b with
      | none => rw [h2] at h2s; cases h2s
      | some a₂ =>
          rcases better_worse_B_cases p h1 h2 with ⟨rfl, _, hws, _⟩ |
            ⟨_, _, ws, _, _, hws, _, _, _, _, _, hgt⟩
          · rw [hws] at hp; injection hp with e; subst a₀
            simp [sBVal, h1, h2, hv]
          · rw [hws] at hp; injection hp with e; subst a₀
            exact hgt a hv

/-- **Lemmas 7 & 8 (`H'` side, `Kavitha 2016`):** No edge `(man0 a, womanB b)` or
`(man1 a, womanB b)` in `H'` blocks `surjLift p`. -/
theorem lemma7_8_Hprime_no_block {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β)
    (hadj : G.hasEdge a b = true) :
    ¬ ((starGraph G).voteA (LStar.man0 a) (some (RStar.womanB b))
        ((surjLift p).partnerA (LStar.man0 a)) = 1 ∧
       (starGraph G).voteB (RStar.womanB b) (some (LStar.man0 a))
        ((surjLift p).partnerB (RStar.womanB b)) = 1) ∧
    ¬ ((starGraph G).voteA (LStar.man1 a) (some (RStar.womanB b))
        ((surjLift p).partnerA (LStar.man1 a)) = 1 ∧
       (starGraph G).voteB (RStar.womanB b) (some (LStar.man1 a))
        ((surjLift p).partnerB (RStar.womanB b)) = 1) := by
  have hmemA : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadj
  have hmemB : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp hadj
  have hsum := sA_add_sB_le_two_alpha p hadj
  have hta := (lemma3_witness_ternary p).1 a
  have htb := (lemma3_witness_ternary p).2 b
  have hsA_bnd := sAVal_bounds p a b
  have hsB_bnd := sBVal_bounds p a b
  have injWB : ∀ x y : β, RStar.womanB (α := α) x = RStar.womanB y → x = y :=
    fun _ _ h => by injection h
  have injM0 : ∀ x y : α, LStar.man0 (β := β) x = LStar.man0 y → x = y :=
    fun _ _ h => by injection h
  have injM1 : ∀ x y : α, LStar.man1 (β := β) x = LStar.man1 y → x = y :=
    fun _ _ h => by injection h
  constructor
  · rintro ⟨hva, hvb⟩
    have hA_low : 2 * bfDualA p a - 2 ≤ sAVal p a b := by
      cases hLa : levelPrimeA p a with
      | true =>
          have hne : bfDualA p a ≠ 1 := by simpa [levelPrimeA] using hLa
          omega
      | false =>
          have h1 : bfDualA p a = 1 := by simpa [levelPrimeA] using hLa
          cases hp : pickA' p a with
          | none => exact absurd (levelPrimeA_of_pickA'_none p hp) (by simp [hLa])
          | some b₀ =>
              simp only [surjLift, hLa, Bool.false_eq_true, ↓reduceIte, hp] at hva
              have hlt := ((starGraph G).voteA_some_eq_one_iff
                (.man0 a) (.womanB b) (.womanB b₀)).mp hva
              have hm₀ := (G.hasEdge_iff a b₀).mp (pickA'_hasEdge p hp)
              simp only [starGraph, prefLStar] at hlt
              rw [listRank_append_left (by simp [hmemA]),
                listRank_append_left (by simp [hm₀]),
                listRank_map_inj injWB, listRank_map_inj injWB] at hlt
              have hvG := (G.voteA_some_eq_one_iff a b b₀).mpr hlt
              have hws : worseA p a = some b₀ := by simpa [pickA', h1] using hp
              have h0 := sAVal_of_vote_worseA p hws hvG
              omega
    have hB_high : 2 * bfDualB p b + 4 ≤ sBVal p a b := by
      cases hp : pickB' p b with
      | none =>
          simp only [surjLift, hp] at hvb
          have hlt := ((starGraph G).voteB_some_eq_one_iff
            (.womanB b) (.man0 a) (.woman0 b)).mp hvb
          simp only [starGraph, prefRStar] at hlt
          rw [listRank_append_right (by simp), listRank_append_left (by simp),
            listRank_append_right (by simp)] at hlt
          simp only [List.length_append, List.length_map, List.length_singleton,
            listRank, ↓reduceIte] at hlt
          omega
      | some a₀ =>
          have hm₀ := (G.hasEdge_iff_B a₀ b).mp (pickB'_hasEdge p hp)
          cases hLb : levelPrimeB p b with
          | true =>
              simp only [surjLift, hp, hLb, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.womanB b) (.man0 a) (.man1 a₀)).mp hvb
              simp only [starGraph, prefRStar] at hlt
              rw [listRank_append_right (by simp),
                listRank_append_left (List.mem_append_left _ (by simp [hm₀])),
                listRank_append_left (by simp [hm₀]), listRank_map_inj injM1] at hlt
              have hlt₀ := listRank_lt_length hm₀
              simp only [List.length_append, List.length_map, List.length_singleton] at hlt
              omega
          | false =>
              have hm1 : bfDualB p b = -1 := by simpa [levelPrimeB] using hLb
              simp only [surjLift, hp, hLb, Bool.false_eq_true, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.womanB b) (.man0 a) (.man0 a₀)).mp hvb
              simp only [starGraph, prefRStar] at hlt
              rw [listRank_append_right (by simp), listRank_append_right (by simp),
                listRank_map_inj injM0, listRank_map_inj injM0] at hlt
              have hvG := (G.voteB_some_eq_one_iff b a a₀).mpr (by omega)
              have hbt : betterB p b = some a₀ := by simpa [pickB', hm1] using hp
              have h2 := sBVal_of_vote_betterB p hbt hvG
              omega
    omega
  · rintro ⟨hva, hvb⟩
    have hA_high : 2 * bfDualA p a + 2 ≤ sAVal p a b := by
      cases hLa : levelPrimeA p a with
      | false =>
          simp only [surjLift, hLa, Bool.false_eq_true, ↓reduceIte] at hva
          have hlt := ((starGraph G).voteA_some_eq_one_iff
            (.man1 a) (.womanB b) (.dA a)).mp hva
          simp only [starGraph, prefLStar] at hlt
          rw [listRank_append_left (List.mem_append_left _ (List.mem_singleton.mpr rfl)),
            listRank_append_left (List.mem_singleton.mpr rfl)] at hlt
          simp only [listRank, ↓reduceIte] at hlt
          omega
      | true =>
          have hne : bfDualA p a ≠ 1 := by simpa [levelPrimeA] using hLa
          cases hp : pickA' p a with
          | none =>
              have hn := (pickA'_eq_none_iff p a).mp hp
              have h0 := (claim4_tight_on_support p).2.1 a hn
              have hsu := sAVal_unmatched p b hn
              omega
          | some b₀ =>
              simp only [surjLift, hLa, ↓reduceIte, hp] at hva
              have hlt := ((starGraph G).voteA_some_eq_one_iff
                (.man1 a) (.womanB b) (.womanB b₀)).mp hva
              have hm₀ := (G.hasEdge_iff a b₀).mp (pickA'_hasEdge p hp)
              simp only [starGraph, prefLStar] at hlt
              rw [listRank_mid_append (by simp) (by simp [hmemA]),
                listRank_mid_append (by simp) (by simp [hm₀]),
                listRank_map_inj injWB, listRank_map_inj injWB] at hlt
              have hvG := (G.voteA_some_eq_one_iff a b b₀).mpr (by omega)
              by_cases h0 : bfDualA p a = 0
              · have hbt : betterA p a = some b₀ := by simpa [pickA', h0] using hp
                have h2 := sAVal_of_vote_betterA p hbt hvG
                omega
              · have hws : worseA p a = some b₀ := by simpa [pickA', h0] using hp
                have hge := sAVal_of_vote_worseA p hws hvG
                omega
    have hB_low : 2 * bfDualB p b ≤ sBVal p a b := by
      cases hp : pickB' p b with
      | none =>
          have hn := (pickB'_eq_none_iff p b).mp hp
          have h0 := (claim4_tight_on_support p).2.2 b hn
          have hsu := sBVal_unmatched p a hn
          omega
      | some a₀ =>
          cases hLb : levelPrimeB p b with
          | false =>
              have hm1 : bfDualB p b = -1 := by simpa [levelPrimeB] using hLb
              omega
          | true =>
              have hne : bfDualB p b ≠ -1 := by simpa [levelPrimeB] using hLb
              simp only [surjLift, hp, hLb, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.womanB b) (.man1 a) (.man1 a₀)).mp hvb
              have hm₀ := (G.hasEdge_iff_B a₀ b).mp (pickB'_hasEdge p hp)
              simp only [starGraph, prefRStar] at hlt
              rw [listRank_append_left (List.mem_append_left _ (by simp [hmemB])),
                listRank_append_left (List.mem_append_left _ (by simp [hm₀])),
                listRank_append_left (by simp [hmemB]),
                listRank_append_left (by simp [hm₀]),
                listRank_map_inj injM1, listRank_map_inj injM1] at hlt
              have hvG := (G.voteB_some_eq_one_iff b a a₀).mpr hlt
              by_cases h0 : bfDualB p b = 0
              · have hws : worseB p b = some a₀ := by simpa [pickB', h0] using hp
                have hge := sBVal_of_vote_worseB p hws hvG
                omega
              · have hbt : betterB p b = some a₀ := by simpa [pickB', h0] using hp
                have h2 := sBVal_of_vote_betterB p hbt hvG
                omega
    omega

/-- **Lemmas 7 & 8 (`H''` side, `Kavitha 2016`):** No edge `(woman0 b, manA a)` or
`(woman1 b, manA a)` in `H''` blocks `surjLift p`. -/
theorem lemma7_8_Hdouble_no_block {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) (a : α) (b : β)
    (hadj : G.hasEdge a b = true) :
    ¬ ((starGraph G).voteA (LStar.woman0 b) (some (RStar.manA a))
        ((surjLift p).partnerA (LStar.woman0 b)) = 1 ∧
       (starGraph G).voteB (RStar.manA a) (some (LStar.woman0 b))
        ((surjLift p).partnerB (RStar.manA a)) = 1) ∧
    ¬ ((starGraph G).voteA (LStar.woman1 b) (some (RStar.manA a))
        ((surjLift p).partnerA (LStar.woman1 b)) = 1 ∧
       (starGraph G).voteB (RStar.manA a) (some (LStar.woman1 b))
        ((surjLift p).partnerB (RStar.manA a)) = 1) := by
  have hmemA : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadj
  have hmemB : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp hadj
  have hsum := sA_add_sB_le_two_alpha p hadj
  have hta := (lemma3_witness_ternary p).1 a
  have htb := (lemma3_witness_ternary p).2 b
  have hsA_bnd := sAVal_bounds p a b
  have hsB_bnd := sBVal_bounds p a b
  have injMA : ∀ x y : α, RStar.manA (β := β) x = RStar.manA y → x = y :=
    fun _ _ h => by injection h
  have injW0 : ∀ x y : β, LStar.woman0 (α := α) x = LStar.woman0 y → x = y :=
    fun _ _ h => by injection h
  have injW1 : ∀ x y : β, LStar.woman1 (α := α) x = LStar.woman1 y → x = y :=
    fun _ _ h => by injection h
  constructor
  · rintro ⟨hva, hvb⟩
    have hB_high : 2 * bfDualB p b + 2 ≤ sBVal p a b := by
      cases hLb : levelDoubleB p b with
      | true =>
          simp only [surjLift, hLb, ↓reduceIte] at hva
          have hlt := ((starGraph G).voteA_some_eq_one_iff
            (.woman0 b) (.manA a) (.dB b)).mp hva
          simp only [starGraph, prefLStar] at hlt
          rw [listRank_append_left (List.mem_append_left _ (List.mem_singleton.mpr rfl)),
            listRank_append_left (List.mem_singleton.mpr rfl)] at hlt
          simp only [listRank, ↓reduceIte] at hlt
          omega
      | false =>
          have hne : bfDualB p b ≠ 1 := by simpa [levelDoubleB] using hLb
          cases hp : pickB'' p b with
          | none =>
              have hn := (pickB''_eq_none_iff p b).mp hp
              have h0 := (claim4_tight_on_support p).2.2 b hn
              have hsu := sBVal_unmatched p a hn
              omega
          | some a₀ =>
              simp only [surjLift, hLb, Bool.false_eq_true, ↓reduceIte, hp] at hva
              have hlt := ((starGraph G).voteA_some_eq_one_iff
                (.woman0 b) (.manA a) (.manA a₀)).mp hva
              have hm₀ := (G.hasEdge_iff_B a₀ b).mp (pickB''_hasEdge p hp)
              simp only [starGraph, prefLStar] at hlt
              rw [listRank_mid_append (by simp) (by simp [hmemB]),
                listRank_mid_append (by simp) (by simp [hm₀]),
                listRank_map_inj injMA, listRank_map_inj injMA] at hlt
              have hvG := (G.voteB_some_eq_one_iff b a a₀).mpr (by omega)
              by_cases h0 : bfDualB p b = 0
              · have hbt : betterB p b = some a₀ := by simpa [pickB'', h0] using hp
                have h2 := sBVal_of_vote_betterB p hbt hvG
                omega
              · have hws : worseB p b = some a₀ := by simpa [pickB'', h0] using hp
                have hge := sBVal_of_vote_worseB p hws hvG
                omega
    have hA_low : 2 * bfDualA p a ≤ sAVal p a b := by
      cases hp : pickA'' p a with
      | none =>
          have hn := (pickA''_eq_none_iff p a).mp hp
          have h0 := (claim4_tight_on_support p).2.1 a hn
          have hsu := sAVal_unmatched p b hn
          omega
      | some b₀ =>
          cases hLa : levelDoubleA p a with
          | true =>
              have hm1 : bfDualA p a = -1 := by simpa [levelDoubleA] using hLa
              omega
          | false =>
              have hne : bfDualA p a ≠ -1 := by simpa [levelDoubleA] using hLa
              simp only [surjLift, hp, hLa, Bool.false_eq_true, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.manA a) (.woman0 b) (.woman0 b₀)).mp hvb
              have hm₀ := (G.hasEdge_iff a b₀).mp (pickA''_hasEdge p hp)
              simp only [starGraph, prefRStar] at hlt
              rw [listRank_append_left (List.mem_append_left _ (by simp [hmemA])),
                listRank_append_left (List.mem_append_left _ (by simp [hm₀])),
                listRank_append_left (by simp [hmemA]),
                listRank_append_left (by simp [hm₀]),
                listRank_map_inj injW0, listRank_map_inj injW0] at hlt
              have hvG := (G.voteA_some_eq_one_iff a b b₀).mpr hlt
              by_cases h0 : bfDualA p a = 0
              · have hws : worseA p a = some b₀ := by simpa [pickA'', h0] using hp
                have hge := sAVal_of_vote_worseA p hws hvG
                omega
              · have hbt : betterA p a = some b₀ := by simpa [pickA'', h0] using hp
                have h2 := sAVal_of_vote_betterA p hbt hvG
                omega
    omega
  · rintro ⟨hva, hvb⟩
    have hB_low : 2 * bfDualB p b - 2 ≤ sBVal p a b := by
      cases hLb : levelDoubleB p b with
      | false =>
          have hne : bfDualB p b ≠ 1 := by simpa [levelDoubleB] using hLb
          omega
      | true =>
          have h1 : bfDualB p b = 1 := by simpa [levelDoubleB] using hLb
          cases hp : pickB'' p b with
          | none => exact absurd (levelDoubleB_of_pickB''_none p hp) (by simp [hLb])
          | some a₀ =>
              simp only [surjLift, hLb, ↓reduceIte, hp] at hva
              have hlt := ((starGraph G).voteA_some_eq_one_iff
                (.woman1 b) (.manA a) (.manA a₀)).mp hva
              have hm₀ := (G.hasEdge_iff_B a₀ b).mp (pickB''_hasEdge p hp)
              simp only [starGraph, prefLStar] at hlt
              rw [listRank_append_left (by simp [hmemB]),
                listRank_append_left (by simp [hm₀]),
                listRank_map_inj injMA, listRank_map_inj injMA] at hlt
              have hvG := (G.voteB_some_eq_one_iff b a a₀).mpr hlt
              have hws : worseB p b = some a₀ := by simpa [pickB'', h1] using hp
              have hge := sBVal_of_vote_worseB p hws hvG
              omega
    have hA_high : 2 * bfDualA p a + 4 ≤ sAVal p a b := by
      cases hp : pickA'' p a with
      | none =>
          simp only [surjLift, hp] at hvb
          have hlt := ((starGraph G).voteB_some_eq_one_iff
            (.manA a) (.woman1 b) (.man1 a)).mp hvb
          simp only [starGraph, prefRStar] at hlt
          rw [listRank_append_right (by simp), listRank_append_left (by simp),
            listRank_append_right (by simp)] at hlt
          simp only [List.length_append, List.length_map, List.length_singleton,
            listRank, ↓reduceIte] at hlt
          omega
      | some b₀ =>
          have hm₀ := (G.hasEdge_iff a b₀).mp (pickA''_hasEdge p hp)
          cases hLa : levelDoubleA p a with
          | false =>
              simp only [surjLift, hp, hLa, Bool.false_eq_true, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.manA a) (.woman1 b) (.woman0 b₀)).mp hvb
              simp only [starGraph, prefRStar] at hlt
              rw [listRank_append_right (by simp),
                listRank_append_left (List.mem_append_left _ (by simp [hm₀])),
                listRank_append_left (by simp [hm₀]), listRank_map_inj injW0] at hlt
              have hlt₀ := listRank_lt_length hm₀
              simp only [List.length_append, List.length_map, List.length_singleton] at hlt
              omega
          | true =>
              have hm1 : bfDualA p a = -1 := by simpa [levelDoubleA] using hLa
              simp only [surjLift, hp, hLa, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.manA a) (.woman1 b) (.woman1 b₀)).mp hvb
              simp only [starGraph, prefRStar] at hlt
              rw [listRank_append_right (by simp), listRank_append_right (by simp),
                listRank_map_inj injW1, listRank_map_inj injW1] at hlt
              have hvG := (G.voteA_some_eq_one_iff a b b₀).mpr (by omega)
              have hbt : betterA p a = some b₀ := by simpa [pickA'', hm1] using hp
              have h2 := sAVal_of_vote_betterA p hbt hvG
              omega
    omega

/-! ## Section 2: Stability of `surjLift` & `Theorem 5` -/

/-- `surjLift p` is a stable matching of `starGraph G` (`Theorem 5` stability part). -/
theorem surjLift_stable {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    IsStableMatching (starGraph G) (surjLift p) := by
  intro l r hadj ⟨hva, hvb⟩
  cases l with
  | man0 a =>
      cases r with
      | womanB b =>
          have hG : G.hasEdge a b = true := by
            simpa [starGraph, MarriageInstance.hasEdge, prefLStar, G.hasEdge_iff] using hadj
          exact (lemma7_8_Hprime_no_block p a b hG).1 ⟨hva, hvb⟩
      | dA a' =>
          have haeq : a = a' :=
            Eq.symm (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          subst a'
          cases hL : levelPrimeA p a with
          | true =>
              simp only [surjLift, hL, ↓reduceIte] at hvb
              rw [MarriageInstance.voteB_self] at hvb; cases hvb
          | false =>
              cases hp : pickA' p a with
              | none => exact absurd (levelPrimeA_of_pickA'_none p hp) (by simp [hL])
              | some b₀ =>
                  simp only [surjLift, hL, Bool.false_eq_true, ↓reduceIte, hp] at hva
                  have hlt := ((starGraph G).voteA_some_eq_one_iff
                    (.man0 a) (.dA a) (.womanB b₀)).mp hva
                  have hm₀ := (G.hasEdge_iff a b₀).mp (pickA'_hasEdge p hp)
                  simp only [starGraph, prefLStar] at hlt
                  exact listRank_tail_not_lt (by simp) (by simp [hm₀]) hlt
      | manA _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | dB _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
  | man1 a =>
      cases r with
      | womanB b =>
          have hG : G.hasEdge a b = true := by
            simpa [starGraph, MarriageInstance.hasEdge, prefLStar, G.hasEdge_iff] using hadj
          exact (lemma7_8_Hprime_no_block p a b hG).2 ⟨hva, hvb⟩
      | dA a' =>
          have haeq : a = a' :=
            Eq.symm (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          subst a'
          cases hL : levelPrimeA p a with
          | true =>
              simp only [surjLift, hL, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.dA a) (.man1 a) (.man0 a)).mp hvb
              simp [starGraph, prefRStar, listRank] at hlt
          | false =>
              simp only [surjLift, hL, Bool.false_eq_true, ↓reduceIte] at hva
              rw [MarriageInstance.voteA_self] at hva; cases hva
      | manA a' =>
          have haeq : a = a' :=
            Eq.symm (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          subst a'
          have hperf := (surjLift_perfect p).1 (.man1 a)
          cases hp : (surjLift p).partnerA (.man1 a) with
          | none => simp [hp] at hperf
          | some r₀ =>
              rw [hp] at hva
              have hlt := ((starGraph G).voteA_some_eq_one_iff (.man1 a) (.manA a) r₀).mp hva
              have hm₀ := ((starGraph G).hasEdge_iff (.man1 a) r₀).mp
                ((surjLift p).adj _ _ hp)
              simp only [starGraph, prefLStar] at hlt hm₀
              exact listRank_tail_not_lt (by simp) hm₀ hlt
      | dB _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
  | woman0 b =>
      cases r with
      | womanB b' =>
          have hbeq : b = b' :=
            Eq.symm (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          subst b'
          have hperf := (surjLift_perfect p).1 (.woman0 b)
          cases hp : (surjLift p).partnerA (.woman0 b) with
          | none => simp [hp] at hperf
          | some r₀ =>
              rw [hp] at hva
              have hlt := ((starGraph G).voteA_some_eq_one_iff
                (.woman0 b) (.womanB b) r₀).mp hva
              have hm₀ := ((starGraph G).hasEdge_iff (.woman0 b) r₀).mp
                ((surjLift p).adj _ _ hp)
              simp only [starGraph, prefLStar] at hlt hm₀
              exact listRank_tail_not_lt (by simp) hm₀ hlt
      | dA _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | manA a =>
          have hG : G.hasEdge a b = true :=
            (G.hasEdge_iff_B a b).mpr
              (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          exact (lemma7_8_Hdouble_no_block p a b hG).1 ⟨hva, hvb⟩
      | dB b' =>
          have hbeq : b = b' :=
            Eq.symm (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          subst b'
          cases hL : levelDoubleB p b with
          | true =>
              simp only [surjLift, hL, ↓reduceIte] at hva
              rw [MarriageInstance.voteA_self] at hva; cases hva
          | false =>
              simp only [surjLift, hL, Bool.false_eq_true, ↓reduceIte] at hvb
              have hlt := ((starGraph G).voteB_some_eq_one_iff
                (.dB b) (.woman0 b) (.woman1 b)).mp hvb
              simp [starGraph, prefRStar, listRank] at hlt
  | woman1 b =>
      cases r with
      | womanB _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | dA _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | manA a =>
          have hG : G.hasEdge a b = true :=
            (G.hasEdge_iff_B a b).mpr
              (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          exact (lemma7_8_Hdouble_no_block p a b hG).2 ⟨hva, hvb⟩
      | dB b' =>
          have hbeq : b = b' :=
            Eq.symm (by simpa [starGraph, MarriageInstance.hasEdge, prefLStar] using hadj)
          subst b'
          cases hL : levelDoubleB p b with
          | false =>
              simp only [surjLift, hL, Bool.false_eq_true, ↓reduceIte] at hvb
              rw [MarriageInstance.voteB_self] at hvb; cases hvb
          | true =>
              cases hp : pickB'' p b with
              | none => exact absurd (levelDoubleB_of_pickB''_none p hp) (by simp [hL])
              | some a₀ =>
                  simp only [surjLift, hL, ↓reduceIte, hp] at hva
                  have hlt := ((starGraph G).voteA_some_eq_one_iff
                    (.woman1 b) (.dB b) (.manA a₀)).mp hva
                  have hm₀ := (G.hasEdge_iff_B a₀ b).mp (pickB''_hasEdge p hp)
                  simp only [starGraph, prefLStar] at hlt
                  exact listRank_tail_not_lt (by simp) (by simp [hm₀]) hlt

/-- **Theorem 5 (`Kavitha 2016`):** Surjectivity of `f : SM(G*) → FullPopHalfInt(G)` —
every full popular half-integral matching `p` is the projection `starProj` of a stable
matching of `starGraph G`. -/
theorem thm5_fullPopHalfInt_surjective {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (p : FullHalfIntMatching G) :
    ∃ (S : Matching (starGraph G)) (hS : IsStableMatching (starGraph G) S),
      starProj (star_stable_is_perfect G hS) = p.toFrac :=
  ⟨surjLift p, surjLift_stable p, by simp only [surjLift_proj p]⟩

end PNP.Kavitha16
