/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16PopularMatchingAndDualCore
import PNP.Kavitha16CloneGraphAndSoundnessCore

/-!
# Popular Half-Integral Matchings: Projection `f(S)` & Soundness (`Theorem 2`)

This module proves soundness of the clone graph `starGraph G` (`Kavitha 2016`, ICALP 2016,
Section 3, Theorem 2) in pure Lean 4 without Mathlib:

1. **Projection `f(S) = (S' + S'') / 2` & Fullness (`Section 1`):** `projS1`, `projS2`,
   `starProj`, and proof that every perfect (in particular, every stable) matching `S` of
   `starGraph G` projects to a full half-integral matching (`proj_fullA`, `proj_fullB`).
2. **Dual Witness & `Theorem 2` (`Section 2`):** Level-derived integer dual certificates
   `alphaPrimeA`/`alphaPrimeB` (`H'`), `alphaDoublePrimeA`/`alphaDoublePrimeB` (`H''`),
   combined witness `starAlphaA`/`starAlphaB ∈ {-1, 0, 1}`, `starAlpha_isPopWitness`,
   `thm2_starStable_popular`, and `starProjFull`.
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: Projection `f(S)` & Fullness from Perfection in `starGraph G` -/

private theorem star_dA_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    S.partnerB (RStar.dA a) = some (LStar.man0 a) ∨
    S.partnerB (RStar.dA a) = some (LStar.man1 a) := by
  cases h : S.partnerB (RStar.dA a) with
  | none => have hp := hperf.2 (RStar.dA a); rw [h] at hp; cases hp
  | some l =>
      have hadj := (starGraph G).hasEdge_iff_B l (RStar.dA a) |>.mp (S.adjB h)
      simp only [starGraph, prefRStar, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl
      · left; rfl
      · right; rfl

private theorem star_dB_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    S.partnerB (RStar.dB b) = some (LStar.woman1 b) ∨
    S.partnerB (RStar.dB b) = some (LStar.woman0 b) := by
  cases h : S.partnerB (RStar.dB b) with
  | none => have hp := hperf.2 (RStar.dB b); rw [h] at hp; cases hp
  | some l =>
      have hadj := (starGraph G).hasEdge_iff_B l (RStar.dB b) |>.mp (S.adjB h)
      simp only [starGraph, prefRStar, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl
      · left; rfl
      · right; rfl

private theorem star_man0_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    S.partnerA (LStar.man0 a) = some (RStar.dA a) ∨
    ∃ b, b ∈ G.prefA a ∧ S.partnerA (LStar.man0 a) = some (RStar.womanB b) := by
  cases h : S.partnerA (LStar.man0 a) with
  | none => have hp := hperf.1 (LStar.man0 a); rw [h] at hp; cases hp
  | some r =>
      have hadj := (starGraph G).hasEdge_iff (LStar.man0 a) r |>.mp (S.adj _ _ h)
      simp only [starGraph, prefLStar, List.mem_append, List.mem_map, List.mem_singleton] at hadj
      rcases hadj with ⟨b, hb, rfl⟩ | rfl
      · right; exact ⟨b, hb, rfl⟩
      · left; rfl

private theorem star_man1_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    S.partnerA (LStar.man1 a) = some (RStar.dA a) ∨
    S.partnerA (LStar.man1 a) = some (RStar.manA a) ∨
    ∃ b, b ∈ G.prefA a ∧ S.partnerA (LStar.man1 a) = some (RStar.womanB b) := by
  cases h : S.partnerA (LStar.man1 a) with
  | none => have hp := hperf.1 (LStar.man1 a); rw [h] at hp; cases hp
  | some r =>
      have hadj := (starGraph G).hasEdge_iff (LStar.man1 a) r |>.mp (S.adj _ _ h)
      simp only [starGraph, prefLStar, List.mem_append, List.mem_map,
        List.mem_singleton] at hadj
      rcases hadj with (rfl | ⟨b, hb, rfl⟩) | rfl
      · left; rfl
      · right; right; exact ⟨b, hb, rfl⟩
      · right; left; rfl

private theorem star_woman0_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    S.partnerA (LStar.woman0 b) = some (RStar.dB b) ∨
    S.partnerA (LStar.woman0 b) = some (RStar.womanB b) ∨
    ∃ a, a ∈ G.prefB b ∧ S.partnerA (LStar.woman0 b) = some (RStar.manA a) := by
  cases h : S.partnerA (LStar.woman0 b) with
  | none => have hp := hperf.1 (LStar.woman0 b); rw [h] at hp; cases hp
  | some r =>
      have hadj := (starGraph G).hasEdge_iff (LStar.woman0 b) r |>.mp (S.adj _ _ h)
      simp only [starGraph, prefLStar, List.mem_append, List.mem_map,
        List.mem_singleton] at hadj
      rcases hadj with (rfl | ⟨a, ha, rfl⟩) | rfl
      · left; rfl
      · right; right; exact ⟨a, ha, rfl⟩
      · right; left; rfl

private theorem star_woman1_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    S.partnerA (LStar.woman1 b) = some (RStar.dB b) ∨
    ∃ a, a ∈ G.prefB b ∧ S.partnerA (LStar.woman1 b) = some (RStar.manA a) := by
  cases h : S.partnerA (LStar.woman1 b) with
  | none => have hp := hperf.1 (LStar.woman1 b); rw [h] at hp; cases hp
  | some r =>
      have hadj := (starGraph G).hasEdge_iff (LStar.woman1 b) r |>.mp (S.adj _ _ h)
      simp only [starGraph, prefLStar, List.mem_append, List.mem_map, List.mem_singleton] at hadj
      rcases hadj with ⟨a, ha, rfl⟩ | rfl
      · right; exact ⟨a, ha, rfl⟩
      · left; rfl

private theorem star_womanB_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    S.partnerB (RStar.womanB b) = some (LStar.woman0 b) ∨
    (∃ a, a ∈ G.prefB b ∧ S.partnerB (RStar.womanB b) = some (LStar.man1 a)) ∨
    (∃ a, a ∈ G.prefB b ∧ S.partnerB (RStar.womanB b) = some (LStar.man0 a)) := by
  cases h : S.partnerB (RStar.womanB b) with
  | none => have hp := hperf.2 (RStar.womanB b); rw [h] at hp; cases hp
  | some l =>
      have hadj := (starGraph G).hasEdge_iff_B l (RStar.womanB b) |>.mp (S.adjB h)
      simp only [starGraph, prefRStar, List.mem_append, List.mem_map,
        List.mem_singleton] at hadj
      rcases hadj with (⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩
      · right; left; exact ⟨a, ha, rfl⟩
      · left; rfl
      · right; right; exact ⟨a, ha, rfl⟩

private theorem star_manA_partner {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    S.partnerB (RStar.manA a) = some (LStar.man1 a) ∨
    (∃ b, b ∈ G.prefA a ∧ S.partnerB (RStar.manA a) = some (LStar.woman0 b)) ∨
    (∃ b, b ∈ G.prefA a ∧ S.partnerB (RStar.manA a) = some (LStar.woman1 b)) := by
  cases h : S.partnerB (RStar.manA a) with
  | none => have hp := hperf.2 (RStar.manA a); rw [h] at hp; cases hp
  | some l =>
      have hadj := (starGraph G).hasEdge_iff_B l (RStar.manA a) |>.mp (S.adjB h)
      simp only [starGraph, prefRStar, List.mem_append, List.mem_map,
        List.mem_singleton] at hadj
      rcases hadj with (⟨b, hb, rfl⟩ | rfl) | ⟨b, hb, rfl⟩
      · right; left; exact ⟨b, hb, rfl⟩
      · left; rfl
      · right; right; exact ⟨b, hb, rfl⟩

/-- First projected matching `S'` in `H'` from a perfect matching `S` of `starGraph G`. -/
def projS1 {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) : Matching G where
  partnerA := fun a =>
    match S.partnerA (LStar.man0 a) with
    | some (RStar.womanB b) => some b
    | _ => match S.partnerA (LStar.man1 a) with
      | some (RStar.womanB b) => some b
      | _ => none
  partnerB := fun b =>
    match S.partnerB (RStar.womanB b) with
    | some (LStar.man0 a) => some a
    | some (LStar.man1 a) => some a
    | _ => none
  adj := fun a b h => by
    cases h0 : S.partnerA (LStar.man0 a) with
    | none => have hp := hperf.1 (LStar.man0 a); rw [h0] at hp; cases hp
    | some r0 =>
        simp only [h0] at h
        cases r0 with
        | womanB b0 =>
            injection h with hbeq; subst b0
            have hadj := (starGraph G).hasEdge_iff _ _ |>.mp (S.adj _ _ h0)
            simp only [starGraph, prefLStar, List.mem_append, List.mem_map,
              List.mem_singleton] at hadj
            rcases hadj with ⟨b1, hb1, heq⟩ | heq
            · injection heq with hbb; subst b1; exact (G.hasEdge_iff a b).mpr hb1
            · cases heq
        | dA _ | manA _ | dB _ =>
            cases h1 : S.partnerA (LStar.man1 a) with
            | none => simp only [h1] at h; cases h
            | some r1 =>
                simp only [h1] at h
                cases r1 with
                | womanB b1 =>
                    injection h with hbeq; subst b1
                    have hadj := (starGraph G).hasEdge_iff _ _ |>.mp (S.adj _ _ h1)
                    simp only [starGraph, prefLStar, List.mem_append, List.mem_map,
                      List.mem_singleton] at hadj
                    rcases hadj with (heq | ⟨b2, hb2, heq⟩) | heq
                    · cases heq
                    · injection heq with hbb; subst b2; exact (G.hasEdge_iff a b).mpr hb2
                    · cases heq
                | dA _ | manA _ | dB _ => cases h
  symm := fun a b => by
    constructor
    · intro h
      cases h0 : S.partnerA (LStar.man0 a) with
      | none => have hp := hperf.1 (LStar.man0 a); rw [h0] at hp; cases hp
      | some r0 =>
          simp only [h0] at h
          cases r0 with
          | womanB b0 =>
              injection h with hbeq; subst b0
              have hs := (S.symm (LStar.man0 a) (RStar.womanB b)).mp h0
              rw [hs]
          | dA _ | manA _ | dB _ =>
              cases h1 : S.partnerA (LStar.man1 a) with
              | none => simp only [h1] at h; cases h
              | some r1 =>
                  simp only [h1] at h
                  cases r1 with
                  | womanB b1 =>
                      injection h with hbeq; subst b1
                      have hs := (S.symm (LStar.man1 a) (RStar.womanB b)).mp h1
                      rw [hs]
                  | dA _ | manA _ | dB _ => cases h
    · intro h
      cases hb : S.partnerB (RStar.womanB b) with
      | none => simp only [hb] at h; cases h
      | some l =>
          simp only [hb] at h
          cases l with
          | man0 a0 =>
              injection h with haeq; subst a0
              have hs := (S.symm (LStar.man0 a) (RStar.womanB b)).mpr hb
              rw [hs]
          | man1 a1 =>
              injection h with haeq; subst a1
              have hs := (S.symm (LStar.man1 a) (RStar.womanB b)).mpr hb
              rcases star_man0_partner hperf a with h0 | ⟨b0, _, h0⟩
              · rw [h0, hs]
              · exfalso
                rcases star_dA_partner hperf a with hd | hd
                · have h0' := (S.symm (LStar.man0 a) (RStar.dA a)).mpr hd
                  rw [h0'] at h0; cases h0
                · have h1' := (S.symm (LStar.man1 a) (RStar.dA a)).mpr hd
                  rw [h1'] at hs; cases hs
          | woman0 _ | woman1 _ => cases h

/-- Second projected matching `S''` in `H''` from a perfect matching `S` of `starGraph G`. -/
def projS2 {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) : Matching G where
  partnerA := fun a =>
    match S.partnerB (RStar.manA a) with
    | some (LStar.woman0 b) => some b
    | some (LStar.woman1 b) => some b
    | _ => none
  partnerB := fun b =>
    match S.partnerA (LStar.woman0 b) with
    | some (RStar.manA a) => some a
    | _ => match S.partnerA (LStar.woman1 b) with
      | some (RStar.manA a) => some a
      | _ => none
  adj := fun a b h => by
    cases hm : S.partnerB (RStar.manA a) with
    | none => simp only [hm] at h; cases h
    | some l =>
        simp only [hm] at h
        cases l with
        | woman0 b0 =>
            injection h with hbeq; subst b0
            have hadj := (starGraph G).hasEdge_iff_B (LStar.woman0 b) (RStar.manA a) |>.mp (S.adjB hm)
            simp only [starGraph, prefRStar, List.mem_append, List.mem_map,
              List.mem_singleton] at hadj
            rcases hadj with (⟨b1, hb1, heq⟩ | heq) | ⟨b1, _, heq⟩
            · injection heq with hbb; subst b1; exact (G.hasEdge_iff a b).mpr hb1
            · cases heq
            · cases heq
        | woman1 b1 =>
            injection h with hbeq; subst b1
            have hadj := (starGraph G).hasEdge_iff_B (LStar.woman1 b) (RStar.manA a) |>.mp (S.adjB hm)
            simp only [starGraph, prefRStar, List.mem_append, List.mem_map,
              List.mem_singleton] at hadj
            rcases hadj with (⟨b2, _, heq⟩ | heq) | ⟨b2, hb2, heq⟩
            · cases heq
            · cases heq
            · injection heq with hbb; subst b2; exact (G.hasEdge_iff a b).mpr hb2
        | man0 _ | man1 _ => cases h
  symm := fun a b => by
    constructor
    · intro h
      cases hm : S.partnerB (RStar.manA a) with
      | none => simp only [hm] at h; cases h
      | some l =>
          simp only [hm] at h
          cases l with
          | woman0 b0 =>
              injection h with hbeq; subst b0
              have hs := (S.symm (LStar.woman0 b) (RStar.manA a)).mpr hm
              rw [hs]
          | woman1 b1 =>
              injection h with hbeq; subst b1
              have hs := (S.symm (LStar.woman1 b) (RStar.manA a)).mpr hm
              rcases star_woman0_partner hperf b with h0 | h0 | ⟨a0, _, h0⟩
              · rw [h0, hs]
              · rw [h0, hs]
              · exfalso
                rcases star_dB_partner hperf b with hd | hd
                · have h1' := (S.symm (LStar.woman1 b) (RStar.dB b)).mpr hd
                  rw [h1'] at hs; cases hs
                · have h0' := (S.symm (LStar.woman0 b) (RStar.dB b)).mpr hd
                  rw [h0'] at h0; cases h0
          | man0 _ | man1 _ => cases h
    · intro h
      cases h0 : S.partnerA (LStar.woman0 b) with
      | none => have hp := hperf.1 (LStar.woman0 b); rw [h0] at hp; cases hp
      | some r0 =>
          simp only [h0] at h
          cases r0 with
          | manA a0 =>
              injection h with haeq; subst a0
              have hs := (S.symm (LStar.woman0 b) (RStar.manA a)).mp h0
              rw [hs]
          | womanB _ | dA _ | dB _ =>
              cases h1 : S.partnerA (LStar.woman1 b) with
              | none => simp only [h1] at h; cases h
              | some r1 =>
                  simp only [h1] at h
                  cases r1 with
                  | manA a1 =>
                      injection h with haeq; subst a1
                      have hs := (S.symm (LStar.woman1 b) (RStar.manA a)).mp h1
                      rw [hs]
                  | womanB _ | dA _ | dB _ => cases h

/-- Unmatched men in `projS1` match self-loops `(man1 a, manA a)`, so `projS1` and `projS2`
are matched on the exact same set of men (`fullA`). -/
theorem proj_fullA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    ((projS1 hperf).partnerA a).isSome = ((projS2 hperf).partnerA a).isSome := by
  have h1 : (projS1 hperf).partnerA a = none ↔ S.partnerA (LStar.man1 a) = some (RStar.manA a) := by
    constructor
    · intro hn
      rcases star_man0_partner hperf a with h0 | ⟨b0, _, h0⟩
      · rcases star_man1_partner hperf a with h1 | h1 | ⟨b1, _, h1⟩
        · exfalso
          have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp h0
          have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp h1
          rw [hs0] at hs1; cases hs1
        · exact h1
        · exfalso
          simp only [projS1, h0, h1] at hn
          cases hn
      · exfalso
        simp only [projS1, h0] at hn
        cases hn
    · intro hself
      have h0 : S.partnerA (LStar.man0 a) = some (RStar.dA a) := by
        rcases star_man0_partner hperf a with h0 | ⟨b0, _, h0⟩
        · exact h0
        · exfalso
          rcases star_dA_partner hperf a with hd | hd
          · have hs := (S.symm (LStar.man0 a) (RStar.dA a)).mpr hd; rw [hs] at h0; cases h0
          · have hs := (S.symm (LStar.man1 a) (RStar.dA a)).mpr hd; rw [hs] at hself; cases hself
      simp [projS1, h0, hself]
  have h2 : (projS2 hperf).partnerA a = none ↔ S.partnerA (LStar.man1 a) = some (RStar.manA a) := by
    constructor
    · intro hn
      rcases star_manA_partner hperf a with hm | ⟨b0, _, hm⟩ | ⟨b1, _, hm⟩
      · exact (S.symm (LStar.man1 a) (RStar.manA a)).mpr hm
      · exfalso; simp only [projS2, hm] at hn; cases hn
      · exfalso; simp only [projS2, hm] at hn; cases hn
    · intro hself
      have hm := (S.symm (LStar.man1 a) (RStar.manA a)).mp hself
      simp [projS2, hm]
  cases ha1 : (projS1 hperf).partnerA a <;> cases ha2 : (projS2 hperf).partnerA a
  · rfl
  · exfalso; have h1' := h1.mp ha1; have h2' := h2.mpr h1'; rw [h2'] at ha2; cases ha2
  · exfalso; have h2' := h2.mp ha2; have h1' := h1.mpr h2'; rw [h1'] at ha1; cases ha1
  · rfl

/-- Unmatched women in `projS2` match self-loops `(woman0 b, womanB b)`, so `projS1` and `projS2`
are matched on the exact same set of women (`fullB`). -/
theorem proj_fullB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    ((projS1 hperf).partnerB b).isSome = ((projS2 hperf).partnerB b).isSome := by
  have h1 : (projS1 hperf).partnerB b = none ↔ S.partnerA (LStar.woman0 b) = some (RStar.womanB b) := by
    constructor
    · intro hn
      rcases star_womanB_partner hperf b with hw | ⟨a1, _, hw⟩ | ⟨a0, _, hw⟩
      · exact (S.symm (LStar.woman0 b) (RStar.womanB b)).mpr hw
      · exfalso; simp only [projS1, hw] at hn; cases hn
      · exfalso; simp only [projS1, hw] at hn; cases hn
    · intro hself
      have hw := (S.symm (LStar.woman0 b) (RStar.womanB b)).mp hself
      simp [projS1, hw]
  have h2 : (projS2 hperf).partnerB b = none ↔ S.partnerA (LStar.woman0 b) = some (RStar.womanB b) := by
    constructor
    · intro hn
      rcases star_woman0_partner hperf b with h0 | h0 | ⟨a0, _, h0⟩
      · rcases star_woman1_partner hperf b with h1 | ⟨a1, _, h1⟩
        · exfalso
          have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp h0
          have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp h1
          rw [hs0] at hs1; cases hs1
        · exfalso; simp only [projS2, h0, h1] at hn; cases hn
      · exact h0
      · exfalso; simp only [projS2, h0] at hn; cases hn
    · intro hself
      have h1 : S.partnerA (LStar.woman1 b) = some (RStar.dB b) := by
        rcases star_woman1_partner hperf b with h1 | ⟨a1, _, h1⟩
        · exact h1
        · exfalso
          rcases star_dB_partner hperf b with hd | hd
          · have hs := (S.symm (LStar.woman1 b) (RStar.dB b)).mpr hd; rw [hs] at h1; cases h1
          · have hs := (S.symm (LStar.woman0 b) (RStar.dB b)).mpr hd; rw [hs] at hself; cases hself
      simp [projS2, hself, h1]
  cases hb1 : (projS1 hperf).partnerB b <;> cases hb2 : (projS2 hperf).partnerB b
  · rfl
  · exfalso; have h1' := h1.mp hb1; have h2' := h2.mpr h1'; rw [h2'] at hb2; cases hb2
  · exfalso; have h2' := h2.mp hb2; have h1' := h1.mpr h2'; rw [h1'] at hb1; cases hb1
  · rfl

/-- The half-integral projection `f(S) = (I(S') + I(S'')) / 2` of a perfect matching `S`
of `starGraph G`. -/
def starProj {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) : FracMatching G :=
  FracMatching.halfInt (projS1 hperf) (projS2 hperf)

/-! ## Section 2: Level Dual Witnesses `(α', α'')` & Soundness (`Theorem 2`) -/

private theorem snd_listRank_map {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} (hinj : ∀ x y, f x = f y → x = y) (x : γ) (l : List γ) :
    listRank (f x) (l.map f) = listRank x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, listRank]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hfne : f x ≠ f y := fun h => hxy (hinj x y h)
        simp only [hxy, hfne, ↓reduceIte, ih]

private theorem snd_listRank_append_right {γ : Type} [DecidableEq γ]
    {L R : List γ} {x : γ} (hnot : x ∉ L) :
    listRank x (L ++ R) = L.length + listRank x R := by
  induction L with
  | nil => simp
  | cons y ys ih =>
      simp only [List.mem_cons, not_or] at hnot
      simp only [List.cons_append, listRank, hnot.1, ↓reduceIte, List.length_cons]
      rw [ih hnot.2]; omega

private theorem snd_listRank_append_left {γ : Type} [DecidableEq γ]
    {L R : List γ} {x : γ} (hx : x ∈ L) :
    listRank x (L ++ R) = listRank x L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.cons_append, listRank]
      rcases List.mem_cons.mp hx with rfl | hys
      · simp
      · by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy, ih hys]

private theorem snd_rank_womanB_man0 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {a : α} {b : β} (hb : b ∈ G.prefA a) :
    listRank (RStar.womanB b) (prefLStar G (LStar.man0 a)) = listRank b (G.prefA a) := by
  rw [prefLStar, snd_listRank_append_left (List.mem_map.mpr ⟨b, hb, rfl⟩),
    snd_listRank_map (fun _ _ h => by injection h)]

private theorem snd_rank_dA_man0 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) :
    listRank (RStar.dA a) (prefLStar G (LStar.man0 a)) = (G.prefA a).length := by
  have h1 : (RStar.dA a : RStar α β) ∉ (G.prefA a).map RStar.womanB := by
    intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
  rw [prefLStar, snd_listRank_append_right h1]; simp [listRank]

private theorem snd_rank_womanB_man1 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {a : α} {b : β} (hb : b ∈ G.prefA a) :
    listRank (RStar.womanB b) (prefLStar G (LStar.man1 a)) = 1 + listRank b (G.prefA a) := by
  have h1 : RStar.womanB b ∉ ([RStar.dA a] : List (RStar α β)) := by simp
  have h2 : RStar.womanB b ∈ [RStar.dA a] ++ (G.prefA a).map RStar.womanB :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, hb, rfl⟩))
  rw [prefLStar, snd_listRank_append_left h2, snd_listRank_append_right h1,
    snd_listRank_map (fun _ _ h => by injection h)]; rfl

private theorem snd_rank_manA_man1 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) :
    listRank (RStar.manA a) (prefLStar G (LStar.man1 a)) = 1 + (G.prefA a).length := by
  have h1 : RStar.manA a ∉ [RStar.dA a] ++ (G.prefA a).map RStar.womanB := by
    intro hm; rcases List.mem_append.mp hm with h0 | h1
    · simp at h0
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
  rw [prefLStar, snd_listRank_append_right h1]; simp [listRank]; omega

private theorem snd_rank_man1_womanB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {b : β} {a : α} (ha : a ∈ G.prefB b) :
    listRank (LStar.man1 a) (prefRStar G (RStar.womanB b)) = listRank a (G.prefB b) := by
  have h2 : LStar.man1 a ∈ (G.prefB b).map LStar.man1 ++ [LStar.woman0 b] :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
  rw [prefRStar, snd_listRank_append_left h2,
    snd_listRank_append_left (List.mem_map.mpr ⟨a, ha, rfl⟩),
    snd_listRank_map (fun _ _ h => by injection h)]

private theorem snd_rank_woman0_womanB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) :
    listRank (LStar.woman0 b) (prefRStar G (RStar.womanB b)) = (G.prefB b).length := by
  have h1 : LStar.woman0 b ∉ (G.prefB b).map LStar.man1 := by
    intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
  rw [prefRStar, snd_listRank_append_left (by simp), snd_listRank_append_right h1]; simp [listRank]

private theorem snd_rank_man0_womanB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) (a : α) :
    listRank (LStar.man0 a) (prefRStar G (RStar.womanB b)) =
      (G.prefB b).length + 1 + listRank a (G.prefB b) := by
  have h1 : LStar.man0 a ∉ (G.prefB b).map LStar.man1 ++ [LStar.woman0 b] := by
    intro hm; rcases List.mem_append.mp hm with h0 | h1
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp h0; cases heq
    · simp at h1
  rw [prefRStar, snd_listRank_append_right h1, snd_listRank_map (fun _ _ h => by injection h)]
  simp [Nat.add_assoc]

private theorem snd_rank_manA_woman0 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {b : β} {a : α} (ha : a ∈ G.prefB b) :
    listRank (RStar.manA a) (prefLStar G (LStar.woman0 b)) = 1 + listRank a (G.prefB b) := by
  have h1 : RStar.manA a ∉ ([RStar.dB b] : List (RStar α β)) := by simp
  have h2 : RStar.manA a ∈ [RStar.dB b] ++ (G.prefB b).map RStar.manA :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  rw [prefLStar, snd_listRank_append_left h2, snd_listRank_append_right h1,
    snd_listRank_map (fun _ _ h => by injection h)]; rfl

private theorem snd_rank_womanB_woman0 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) :
    listRank (RStar.womanB b) (prefLStar G (LStar.woman0 b)) = 1 + (G.prefB b).length := by
  have h1 : RStar.womanB b ∉ [RStar.dB b] ++ (G.prefB b).map RStar.manA := by
    intro hm; rcases List.mem_append.mp hm with h0 | h1
    · simp at h0
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
  rw [prefLStar, snd_listRank_append_right h1]; simp [listRank]; omega

private theorem snd_rank_manA_woman1 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {b : β} {a : α} (ha : a ∈ G.prefB b) :
    listRank (RStar.manA a) (prefLStar G (LStar.woman1 b)) = listRank a (G.prefB b) := by
  rw [prefLStar, snd_listRank_append_left (List.mem_map.mpr ⟨a, ha, rfl⟩),
    snd_listRank_map (fun _ _ h => by injection h)]

private theorem snd_rank_dB_woman1 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) :
    listRank (RStar.dB b) (prefLStar G (LStar.woman1 b)) = (G.prefB b).length := by
  have h1 : (RStar.dB b : RStar α β) ∉ (G.prefB b).map RStar.manA := by
    intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
  rw [prefLStar, snd_listRank_append_right h1]; simp [listRank]

private theorem snd_rank_woman0_manA {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {a : α} {b : β} (hb : b ∈ G.prefA a) :
    listRank (LStar.woman0 b) (prefRStar G (RStar.manA a)) = listRank b (G.prefA a) := by
  have h2 : LStar.woman0 b ∈ (G.prefA a).map LStar.woman0 ++ [LStar.man1 a] :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))
  rw [prefRStar, snd_listRank_append_left h2,
    snd_listRank_append_left (List.mem_map.mpr ⟨b, hb, rfl⟩),
    snd_listRank_map (fun _ _ h => by injection h)]

private theorem snd_rank_man1_manA {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) :
    listRank (LStar.man1 a) (prefRStar G (RStar.manA a)) = (G.prefA a).length := by
  have h1 : LStar.man1 a ∉ (G.prefA a).map LStar.woman0 := by
    intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
  rw [prefRStar, snd_listRank_append_left (by simp), snd_listRank_append_right h1]; simp [listRank]

private theorem snd_rank_woman1_manA {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) (b : β) :
    listRank (LStar.woman1 b) (prefRStar G (RStar.manA a)) =
      (G.prefA a).length + 1 + listRank b (G.prefA a) := by
  have h1 : LStar.woman1 b ∉ (G.prefA a).map LStar.woman0 ++ [LStar.man1 a] := by
    intro hm; rcases List.mem_append.mp hm with h0 | h1
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp h0; cases heq
    · simp at h1
  rw [prefRStar, snd_listRank_append_right h1, snd_listRank_map (fun _ _ h => by injection h)]
  simp [Nat.add_assoc]

private theorem neg_voteA_of_not_lt {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {a : α} {b b₁ : β} (hb : b ∈ G.prefA a)
    (hb₁ : b₁ ∈ G.prefA a) (hne : b ≠ b₁)
    (hnot : ¬ listRank b (G.prefA a) < listRank b₁ (G.prefA a)) :
    G.voteA a (some b) (some b₁) = -1 := by
  rcases G.voteA_ne_zero_of_ne a hb hb₁ hne with hv | hv
  · exact absurd ((G.voteA_some_eq_one_iff a b b₁).mp hv) hnot
  · exact hv

private theorem neg_voteB_of_not_lt {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {a a₁ : α} {b : β} (ha : a ∈ G.prefB b)
    (ha₁ : a₁ ∈ G.prefB b) (hne : a ≠ a₁)
    (hnot : ¬ listRank a (G.prefB b) < listRank a₁ (G.prefB b)) :
    G.voteB b (some a) (some a₁) = -1 :=
  neg_voteA_of_not_lt (G := G.op) ha ha₁ hne hnot

private theorem pair_vote_le_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {a a₁ : α} {b b₁ : β}
    (hb : b ∈ G.prefA a) (hb₁ : b₁ ∈ G.prefA a) (hne_b : b ≠ b₁)
    (ha : a ∈ G.prefB b) (ha₁ : a₁ ∈ G.prefB b) (hne_a : a ≠ a₁)
    (hnot : ¬ (G.voteA a (some b) (some b₁) = 1 ∧ G.voteB b (some a) (some a₁) = 1)) :
    G.voteA a (some b) (some b₁) + G.voteB b (some a) (some a₁) ≤ 0 := by
  rcases G.voteA_ne_zero_of_ne a hb hb₁ hne_b with h1 | h1 <;>
    rcases G.voteB_ne_zero_of_ne b ha ha₁ hne_a with h2 | h2
  · exact absurd ⟨h1, h2⟩ hnot
  · rw [h1, h2]; decide
  · rw [h1, h2]; decide
  · rw [h1, h2]; decide

/-- Level-`0` indicator for man `a` in `H'` (`a ∈ Ã'₀` iff `man1 a` is matched to `dA a`). -/
def isLevel0A' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (a : α) : Bool :=
  match S.partnerA (LStar.man1 a) with
  | some (RStar.dA _) => true
  | _ => false

/-- Level-`0` indicator for woman `b` in `H'` (`b ∈ B̃'₀` iff `womanB b` matches a level-`0` man). -/
def isLevel0B' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (b : β) : Bool :=
  match S.partnerB (RStar.womanB b) with
  | some (LStar.man0 _) => true
  | _ => false

/-- `H'`-component dual value `α'_a ∈ {-1, 1}`. -/
def alphaPrimeA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (a : α) : Int :=
  if isLevel0A' S a then 1 else -1

/-- `H'`-component dual value `α'_b ∈ {-1, 1}`. -/
def alphaPrimeB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (b : β) : Int :=
  if isLevel0B' S b then -1 else 1

/-- Level-`1` indicator for woman `b` in `H''` (`b ∈ B̃''₁` iff `woman0 b` is matched to `dB b`). -/
def isLevel1B'' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (b : β) : Bool :=
  match S.partnerA (LStar.woman0 b) with
  | some (RStar.dB _) => true
  | _ => false

/-- Level-`1` indicator for man `a` in `H''` (`a ∈ Ã''₁` iff `manA a` matches a level-`1` woman). -/
def isLevel1A'' {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (a : α) : Bool :=
  match S.partnerB (RStar.manA a) with
  | some (LStar.woman1 _) => true
  | _ => false

/-- `H''`-component dual value `α''_a ∈ {-1, 1}`. -/
def alphaDoublePrimeA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (a : α) : Int :=
  if isLevel1A'' S a then -1 else 1

/-- `H''`-component dual value `α''_b ∈ {-1, 1}`. -/
def alphaDoublePrimeB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (b : β) : Int :=
  if isLevel1B'' S b then 1 else -1

/-- Combined witness value `α_a = (α'_a + α''_a) / 2 ∈ {-1, 0, 1}` for man `a`. -/
def starAlphaA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (a : α) : Int :=
  (alphaPrimeA S a + alphaDoublePrimeA S a) / 2

/-- Combined witness value `α_b = (α'_b + α''_b) / 2 ∈ {-1, 0, 1}` for woman `b`. -/
def starAlphaB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (b : β) : Int :=
  (alphaPrimeB S b + alphaDoublePrimeB S b) / 2

private theorem two_mul_starAlphaA {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (a : α) :
    2 * starAlphaA S a = alphaPrimeA S a + alphaDoublePrimeA S a := by
  unfold starAlphaA alphaPrimeA alphaDoublePrimeA
  cases isLevel0A' S a <;> cases isLevel1A'' S a <;> decide

private theorem two_mul_starAlphaB {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (S : Matching (starGraph G)) (b : β) :
    2 * starAlphaB S b = alphaPrimeB S b + alphaDoublePrimeB S b := by
  unfold starAlphaB alphaPrimeB alphaDoublePrimeB
  cases isLevel0B' S b <;> cases isLevel1B'' S b <;> decide

private theorem isLevel0A'_true_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    isLevel0A' S a = true ↔ S.partnerA (LStar.man1 a) = some (RStar.dA a) := by
  unfold isLevel0A'
  rcases star_man1_partner hperf a with h1 | h1 | ⟨b1, _, h1⟩
  · simp [h1]
  · simp [h1]
  · simp [h1]

private theorem isLevel0A'_false_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (a : α) :
    isLevel0A' S a = false ↔ S.partnerA (LStar.man0 a) = some (RStar.dA a) := by
  constructor
  · intro hf
    rcases star_dA_partner hperf a with hd | hd
    · exact (S.symm (LStar.man0 a) (RStar.dA a)).mpr hd
    · exfalso
      have ht := (isLevel0A'_true_iff hperf a).mpr ((S.symm (LStar.man1 a) (RStar.dA a)).mpr hd)
      rw [hf] at ht; cases ht
  · intro h0
    cases ht : isLevel0A' S a
    · rfl
    · exfalso
      have h1 := (isLevel0A'_true_iff hperf a).mp ht
      have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp h0
      have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp h1
      rw [hs0] at hs1; cases hs1

private theorem isLevel1B''_true_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    isLevel1B'' S b = true ↔ S.partnerA (LStar.woman0 b) = some (RStar.dB b) := by
  unfold isLevel1B''
  rcases star_woman0_partner hperf b with h0 | h0 | ⟨a0, _, h0⟩
  · simp [h0]
  · simp [h0]
  · simp [h0]

private theorem isLevel1B''_false_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) (b : β) :
    isLevel1B'' S b = false ↔ S.partnerA (LStar.woman1 b) = some (RStar.dB b) := by
  constructor
  · intro hf
    rcases star_dB_partner hperf b with hd | hd
    · exact (S.symm (LStar.woman1 b) (RStar.dB b)).mpr hd
    · exfalso
      have ht := (isLevel1B''_true_iff hperf b).mpr ((S.symm (LStar.woman0 b) (RStar.dB b)).mpr hd)
      rw [hf] at ht; cases ht
  · intro h1
    cases ht : isLevel1B'' S b
    · rfl
    · exfalso
      have h0 := (isLevel1B''_true_iff hperf b).mp ht
      have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp h0
      have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp h1
      rw [hs0] at hs1; cases hs1

private theorem alphaPrime_edge_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S)
    (hperf : IsPerfectMatching (starGraph G) S) {a : α} {b : β}
    (hadj : G.hasEdge a b = true) :
    G.voteA a (some b) ((projS1 hperf).partnerA a) +
      G.voteB b (some a) ((projS1 hperf).partnerB b) ≤
      alphaPrimeA S a + alphaPrimeB S b := by
  have hb_prefA : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadj
  have ha_prefB : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp hadj
  have hadj0 : (starGraph G).hasEdge (LStar.man0 a) (RStar.womanB b) = true := by
    simp [starGraph, MarriageInstance.hasEdge, prefLStar, hb_prefA]
  have hadj1 : (starGraph G).hasEdge (LStar.man1 a) (RStar.womanB b) = true := by
    simp [starGraph, MarriageInstance.hasEdge, prefLStar, hb_prefA]
  unfold alphaPrimeA alphaPrimeB
  cases haL : isLevel0A' S a <;> cases hbL : isLevel0B' S b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hman0 := (isLevel0A'_false_iff hperf a).mp haL
    rcases star_womanB_partner hperf b with hwb | ⟨a₁, ha1p, hwb⟩ | ⟨_, _, hwb⟩
    · have hpB : (projS1 hperf).partnerB b = none := by simp [projS1, hwb]
      have hvR : (starGraph G).voteB (RStar.womanB b) (some (LStar.man1 a))
          (S.partnerB (RStar.womanB b)) = 1 := by
        rw [hwb]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_man1_womanB G ha_prefB, snd_rank_woman0_womanB G b]
          exact listRank_lt_length ha_prefB)
      rcases star_man1_partner hperf a with h1 | h1 | ⟨b₁, hb1p, h1⟩
      · have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp hman0
        have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp h1; rw [hs0] at hs1; cases hs1
      · exfalso; apply hS (LStar.man1 a) (RStar.womanB b) hadj1 ⟨?_, hvR⟩
        rw [h1]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_womanB_man1 G hb_prefA, snd_rank_manA_man1 G a]
          have := listRank_lt_length hb_prefA; omega)
      · have hne : b ≠ b₁ := fun h => by
          subst h; have hs := (S.symm (LStar.man1 a) (RStar.womanB b)).mp h1; rw [hwb] at hs; cases hs
        have hnot1 : (starGraph G).voteA (LStar.man1 a) (some (RStar.womanB b))
            (S.partnerA (LStar.man1 a)) ≠ 1 := fun hv => hS (LStar.man1 a) (RStar.womanB b) hadj1 ⟨hv, hvR⟩
        rw [h1] at hnot1
        have hlt_opp : ¬ listRank b (G.prefA a) < listRank b₁ (G.prefA a) := fun hlt =>
          hnot1 (((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
            simp only [starGraph, snd_rank_womanB_man1 G hb_prefA, snd_rank_womanB_man1 G hb1p]; omega))
        have hpA : (projS1 hperf).partnerA a = some b₁ := by simp [projS1, hman0, h1]
        rw [hpA, hpB, neg_voteA_of_not_lt hb_prefA hb1p hne hlt_opp]; simp [MarriageInstance.voteB]
    · have hpB : (projS1 hperf).partnerB b = some a₁ := by simp [projS1, hwb]
      by_cases haa : a = a₁
      · subst a₁; have hpA := ((projS1 hperf).symm a b).mpr hpB
        rw [hpA, hpB, G.voteA_self, G.voteB_self]; decide
      · rcases star_man1_partner hperf a with h1 | h1 | ⟨b₁, hb1p, h1⟩
        · have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp hman0
          have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp h1; rw [hs0] at hs1; cases hs1
        · have hpA : (projS1 hperf).partnerA a = none := by simp [projS1, hman0, h1]
          have hvL : (starGraph G).voteA (LStar.man1 a) (some (RStar.womanB b))
              (S.partnerA (LStar.man1 a)) = 1 := by
            rw [h1]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_womanB_man1 G hb_prefA, snd_rank_manA_man1 G a]
              have := listRank_lt_length hb_prefA; omega)
          have hnotR : (starGraph G).voteB (RStar.womanB b) (some (LStar.man1 a))
              (S.partnerB (RStar.womanB b)) ≠ 1 := fun hvR => hS (LStar.man1 a) (RStar.womanB b) hadj1 ⟨hvL, hvR⟩
          rw [hwb] at hnotR
          have hlt_opp : ¬ listRank a (G.prefB b) < listRank a₁ (G.prefB b) := fun hlt =>
            hnotR (((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_man1_womanB G ha_prefB, snd_rank_man1_womanB G ha1p]; exact hlt))
          rw [hpA, hpB, neg_voteB_of_not_lt ha_prefB ha1p haa hlt_opp]; simp [MarriageInstance.voteA]
        · have hne_b : b ≠ b₁ := fun h => by
            subst h; have hs := (S.symm (LStar.man1 a) (RStar.womanB b)).mp h1
            rw [hwb] at hs; injection hs with hl; cases hl; exact haa rfl
          have hpA : (projS1 hperf).partnerA a = some b₁ := by simp [projS1, hman0, h1]
          rw [hpA, hpB]
          refine pair_vote_le_zero hb_prefA hb1p hne_b ha_prefB ha1p haa ?_
          rintro ⟨hvA, hvB⟩; apply hS (LStar.man1 a) (RStar.womanB b) hadj1
          refine ⟨?_, ?_⟩
          · rw [h1]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_womanB_man1 G hb_prefA, snd_rank_womanB_man1 G hb1p]
              have := (G.voteA_some_eq_one_iff a b b₁).mp hvA; omega)
          · rw [hwb]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_man1_womanB G ha_prefB, snd_rank_man1_womanB G ha1p]
              exact (G.voteB_some_eq_one_iff b a a₁).mp hvB)
    · exfalso; simp [isLevel0B', hwb] at hbL
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hman0 := (isLevel0A'_false_iff hperf a).mp haL
    have ha0Ex : ∃ a₀, a₀ ∈ G.prefB b ∧ S.partnerB (RStar.womanB b) = some (LStar.man0 a₀) := by
      rcases star_womanB_partner hperf b with hw | ⟨_, _, hw⟩ | ⟨a₀, ha0p, hw⟩
      · simp [isLevel0B', hw] at hbL
      · simp [isLevel0B', hw] at hbL
      · exact ⟨a₀, ha0p, hw⟩
    obtain ⟨a₀, ha0p, hwb⟩ := ha0Ex
    have hpB : (projS1 hperf).partnerB b = some a₀ := by simp [projS1, hwb]
    have hne_a : a ≠ a₀ := fun h => by
      subst h; have hs := (S.symm (LStar.man0 a) (RStar.womanB b)).mpr hwb; rw [hs] at hman0; cases hman0
    have hvR0 : (starGraph G).voteB (RStar.womanB b) (some (LStar.man0 a))
        (S.partnerB (RStar.womanB b)) ≠ 1 := fun hvR => hS (LStar.man0 a) (RStar.womanB b) hadj0 ⟨by
      rw [hman0]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_womanB_man0 G hb_prefA, snd_rank_dA_man0 G a]
        exact listRank_lt_length hb_prefA), hvR⟩
    rw [hwb] at hvR0
    have hlt_oppB : ¬ listRank a (G.prefB b) < listRank a₀ (G.prefB b) := fun hlt =>
      hvR0 (((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_man0_womanB G b a, snd_rank_man0_womanB G b a₀]; omega))
    have hvB_neg := neg_voteB_of_not_lt ha_prefB ha0p hne_a hlt_oppB
    have hvR1 : (starGraph G).voteB (RStar.womanB b) (some (LStar.man1 a))
        (S.partnerB (RStar.womanB b)) = 1 := by
      rw [hwb]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_man1_womanB G ha_prefB, snd_rank_man0_womanB G b a₀]
        have := listRank_lt_length ha_prefB; omega)
    rcases star_man1_partner hperf a with h1 | h1 | ⟨b₁, hb1p, h1⟩
    · have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp hman0
      have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp h1; rw [hs0] at hs1; cases hs1
    · exfalso; apply hS (LStar.man1 a) (RStar.womanB b) hadj1 ⟨?_, hvR1⟩
      rw [h1]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_womanB_man1 G hb_prefA, snd_rank_manA_man1 G a]
        have := listRank_lt_length hb_prefA; omega)
    · have hne_b : b ≠ b₁ := fun h => by
        subst h; have hs := (S.symm (LStar.man1 a) (RStar.womanB b)).mp h1; rw [hwb] at hs; cases hs
      have hpA : (projS1 hperf).partnerA a = some b₁ := by simp [projS1, hman0, h1]
      have hvL1 : (starGraph G).voteA (LStar.man1 a) (some (RStar.womanB b))
          (S.partnerA (LStar.man1 a)) ≠ 1 := fun hvL => hS (LStar.man1 a) (RStar.womanB b) hadj1 ⟨hvL, hvR1⟩
      rw [h1] at hvL1
      have hlt_oppA : ¬ listRank b (G.prefA a) < listRank b₁ (G.prefA a) := fun hlt =>
        hvL1 (((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_womanB_man1 G hb_prefA, snd_rank_womanB_man1 G hb1p]; omega))
      rw [hpA, hpB, neg_voteA_of_not_lt hb_prefA hb1p hne_b hlt_oppA, hvB_neg]; decide
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hb1 := G.voteA_bounds a (some b) ((projS1 hperf).partnerA a)
    have hb2 := G.voteB_bounds b (some a) ((projS1 hperf).partnerB b); omega
  · simp only [↓reduceIte]
    have hman1 := (isLevel0A'_true_iff hperf a).mp haL
    have ha0Ex : ∃ a₀, a₀ ∈ G.prefB b ∧ S.partnerB (RStar.womanB b) = some (LStar.man0 a₀) := by
      rcases star_womanB_partner hperf b with hw | ⟨_, _, hw⟩ | ⟨a₀, ha0p, hw⟩
      · simp [isLevel0B', hw] at hbL
      · simp [isLevel0B', hw] at hbL
      · exact ⟨a₀, ha0p, hw⟩
    obtain ⟨a₀, ha0p, hwb⟩ := ha0Ex
    have hpB : (projS1 hperf).partnerB b = some a₀ := by simp [projS1, hwb]
    have hb0Ex : ∃ b₀, b₀ ∈ G.prefA a ∧ S.partnerA (LStar.man0 a) = some (RStar.womanB b₀) := by
      rcases star_man0_partner hperf a with h0 | ⟨b₀, hb0p, h0⟩
      · have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp h0
        have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp hman1; rw [hs0] at hs1; cases hs1
      · exact ⟨b₀, hb0p, h0⟩
    obtain ⟨b₀, hb0p, hman0⟩ := hb0Ex
    have hpA : (projS1 hperf).partnerA a = some b₀ := by simp [projS1, hman0]
    by_cases haa : a = a₀
    · subst a₀; have hpA' := ((projS1 hperf).symm a b).mpr hpB; rw [hpA] at hpA'
      injection hpA' with hbeq; subst b₀; rw [hpA, hpB, G.voteA_self, G.voteB_self]; decide
    · have hne_b : b ≠ b₀ := fun h => by
        subst h; have hs := (S.symm (LStar.man0 a) (RStar.womanB b)).mp hman0
        rw [hwb] at hs; injection hs with hl; cases hl; exact haa rfl
      rw [hpA, hpB]
      refine pair_vote_le_zero hb_prefA hb0p hne_b ha_prefB ha0p haa ?_
      rintro ⟨hvA, hvB⟩; apply hS (LStar.man0 a) (RStar.womanB b) hadj0
      refine ⟨?_, ?_⟩
      · rw [hman0]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_womanB_man0 G hb_prefA, snd_rank_womanB_man0 G hb0p]
          exact (G.voteA_some_eq_one_iff a b b₀).mp hvA)
      · rw [hwb]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_man0_womanB G b a, snd_rank_man0_womanB G b a₀]
          have := (G.voteB_some_eq_one_iff b a a₀).mp hvB; omega)

private theorem alphaDoublePrime_edge_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S)
    (hperf : IsPerfectMatching (starGraph G) S) {a : α} {b : β}
    (hadj : G.hasEdge a b = true) :
    G.voteA a (some b) ((projS2 hperf).partnerA a) +
      G.voteB b (some a) ((projS2 hperf).partnerB b) ≤
      alphaDoublePrimeA S a + alphaDoublePrimeB S b := by
  have hb_prefA : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadj
  have ha_prefB : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp hadj
  have hadj0 : (starGraph G).hasEdge (LStar.woman0 b) (RStar.manA a) = true := by
    simp [starGraph, MarriageInstance.hasEdge, prefLStar, ha_prefB]
  have hadj1 : (starGraph G).hasEdge (LStar.woman1 b) (RStar.manA a) = true := by
    simp [starGraph, MarriageInstance.hasEdge, prefLStar, ha_prefB]
  unfold alphaDoublePrimeA alphaDoublePrimeB
  cases haL : isLevel1A'' S a <;> cases hbL : isLevel1B'' S b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hw1 := (isLevel1B''_false_iff hperf b).mp hbL
    have hl0Ex : S.partnerB (RStar.manA a) = some (LStar.man1 a) ∨
        ∃ b₀, b₀ ∈ G.prefA a ∧ S.partnerB (RStar.manA a) = some (LStar.woman0 b₀) := by
      rcases star_manA_partner hperf a with hm | ⟨b₀, hb0p, hm⟩ | ⟨_, _, hm⟩
      · left; exact hm
      · right; exact ⟨b₀, hb0p, hm⟩
      · exfalso; simp [isLevel1A'', hm] at haL
    rcases hl0Ex with hma | ⟨b₀, hb0p, hma⟩
    · have hpA : (projS2 hperf).partnerA a = none := by simp [projS2, hma]
      have hvR : (starGraph G).voteB (RStar.manA a) (some (LStar.woman0 b))
          (S.partnerB (RStar.manA a)) = 1 := by
        rw [hma]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_woman0_manA G hb_prefA, snd_rank_man1_manA G a]
          exact listRank_lt_length hb_prefA)
      rcases star_woman0_partner hperf b with h0 | h0 | ⟨a₀, ha0p, h0⟩
      · have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp h0
        have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp hw1; rw [hs0] at hs1; cases hs1
      · exfalso; apply hS (LStar.woman0 b) (RStar.manA a) hadj0 ⟨?_, hvR⟩
        rw [h0]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_manA_woman0 G ha_prefB, snd_rank_womanB_woman0 G b]
          have := listRank_lt_length ha_prefB; omega)
      · have hne : a ≠ a₀ := fun h => by
          subst h; have hs := (S.symm (LStar.woman0 b) (RStar.manA a)).mp h0; rw [hma] at hs; cases hs
        have hnot1 : (starGraph G).voteA (LStar.woman0 b) (some (RStar.manA a))
            (S.partnerA (LStar.woman0 b)) ≠ 1 := fun hv => hS (LStar.woman0 b) (RStar.manA a) hadj0 ⟨hv, hvR⟩
        rw [h0] at hnot1
        have hlt_opp : ¬ listRank a (G.prefB b) < listRank a₀ (G.prefB b) := fun hlt =>
          hnot1 (((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
            simp only [starGraph, snd_rank_manA_woman0 G ha_prefB, snd_rank_manA_woman0 G ha0p]; omega))
        have hpB : (projS2 hperf).partnerB b = some a₀ := by simp [projS2, h0]
        rw [hpA, hpB, neg_voteB_of_not_lt ha_prefB ha0p hne hlt_opp]; simp [MarriageInstance.voteA]
    · have hpA : (projS2 hperf).partnerA a = some b₀ := by simp [projS2, hma]
      by_cases hbb : b = b₀
      · subst b₀; have hpB := ((projS2 hperf).symm a b).mp hpA
        rw [hpA, hpB, G.voteA_self, G.voteB_self]; decide
      · rcases star_woman0_partner hperf b with h0 | h0 | ⟨a₀, ha0p, h0⟩
        · have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp h0
          have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp hw1; rw [hs0] at hs1; cases hs1
        · have hpB : (projS2 hperf).partnerB b = none := by simp [projS2, h0, hw1]
          have hvL : (starGraph G).voteA (LStar.woman0 b) (some (RStar.manA a))
              (S.partnerA (LStar.woman0 b)) = 1 := by
            rw [h0]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_manA_woman0 G ha_prefB, snd_rank_womanB_woman0 G b]
              have := listRank_lt_length ha_prefB; omega)
          have hnotR : (starGraph G).voteB (RStar.manA a) (some (LStar.woman0 b))
              (S.partnerB (RStar.manA a)) ≠ 1 := fun hvR => hS (LStar.woman0 b) (RStar.manA a) hadj0 ⟨hvL, hvR⟩
          rw [hma] at hnotR
          have hlt_opp : ¬ listRank b (G.prefA a) < listRank b₀ (G.prefA a) := fun hlt =>
            hnotR (((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_woman0_manA G hb_prefA, snd_rank_woman0_manA G hb0p]; exact hlt))
          rw [hpA, hpB, neg_voteA_of_not_lt hb_prefA hb0p hbb hlt_opp]; simp [MarriageInstance.voteB]
        · have hne_a : a ≠ a₀ := fun h => by
            subst h; have hs := (S.symm (LStar.woman0 b) (RStar.manA a)).mp h0
            rw [hma] at hs; injection hs with hl; cases hl; exact hbb rfl
          have hpB : (projS2 hperf).partnerB b = some a₀ := by simp [projS2, h0]
          rw [hpA, hpB]
          refine pair_vote_le_zero hb_prefA hb0p hbb ha_prefB ha0p hne_a ?_
          rintro ⟨hvA, hvB⟩; apply hS (LStar.woman0 b) (RStar.manA a) hadj0
          refine ⟨?_, ?_⟩
          · rw [h0]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_manA_woman0 G ha_prefB, snd_rank_manA_woman0 G ha0p]
              have := (G.voteB_some_eq_one_iff b a a₀).mp hvB; omega)
          · rw [hma]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
              simp only [starGraph, snd_rank_woman0_manA G hb_prefA, snd_rank_woman0_manA G hb0p]
              exact (G.voteA_some_eq_one_iff a b b₀).mp hvA)
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hb1 := G.voteA_bounds a (some b) ((projS2 hperf).partnerA a)
    have hb2 := G.voteB_bounds b (some a) ((projS2 hperf).partnerB b); omega
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hw1 := (isLevel1B''_false_iff hperf b).mp hbL
    have hb1Ex : ∃ b₁, b₁ ∈ G.prefA a ∧ S.partnerB (RStar.manA a) = some (LStar.woman1 b₁) := by
      rcases star_manA_partner hperf a with hm | ⟨_, _, hm⟩ | ⟨b₁, hb1p, hm⟩
      · simp [isLevel1A'', hm] at haL
      · simp [isLevel1A'', hm] at haL
      · exact ⟨b₁, hb1p, hm⟩
    obtain ⟨b₁, hb1p, hma⟩ := hb1Ex
    have hpA : (projS2 hperf).partnerA a = some b₁ := by simp [projS2, hma]
    have hne_b : b ≠ b₁ := fun h => by
      subst h; have hs := (S.symm (LStar.woman1 b) (RStar.manA a)).mpr hma; rw [hs] at hw1; cases hw1
    have hvR1 : (starGraph G).voteB (RStar.manA a) (some (LStar.woman1 b))
        (S.partnerB (RStar.manA a)) ≠ 1 := fun hvR => hS (LStar.woman1 b) (RStar.manA a) hadj1 ⟨by
      rw [hw1]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_manA_woman1 G ha_prefB, snd_rank_dB_woman1 G b]
        exact listRank_lt_length ha_prefB), hvR⟩
    rw [hma] at hvR1
    have hlt_oppA : ¬ listRank b (G.prefA a) < listRank b₁ (G.prefA a) := fun hlt =>
      hvR1 (((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_woman1_manA G a b, snd_rank_woman1_manA G a b₁]; omega))
    have hvA_neg := neg_voteA_of_not_lt hb_prefA hb1p hne_b hlt_oppA
    have hvR0 : (starGraph G).voteB (RStar.manA a) (some (LStar.woman0 b))
        (S.partnerB (RStar.manA a)) = 1 := by
      rw [hma]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_woman0_manA G hb_prefA, snd_rank_woman1_manA G a b₁]
        have := listRank_lt_length hb_prefA; omega)
    rcases star_woman0_partner hperf b with h0 | h0 | ⟨a₀, ha0p, h0⟩
    · have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp h0
      have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp hw1; rw [hs0] at hs1; cases hs1
    · exfalso; apply hS (LStar.woman0 b) (RStar.manA a) hadj0 ⟨?_, hvR0⟩
      rw [h0]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
        simp only [starGraph, snd_rank_manA_woman0 G ha_prefB, snd_rank_womanB_woman0 G b]
        have := listRank_lt_length ha_prefB; omega)
    · have hne_a : a ≠ a₀ := fun h => by
        subst h; have hs := (S.symm (LStar.woman0 b) (RStar.manA a)).mp h0; rw [hma] at hs; cases hs
      have hpB : (projS2 hperf).partnerB b = some a₀ := by simp [projS2, h0]
      have hvL0 : (starGraph G).voteA (LStar.woman0 b) (some (RStar.manA a))
          (S.partnerA (LStar.woman0 b)) ≠ 1 := fun hvL => hS (LStar.woman0 b) (RStar.manA a) hadj0 ⟨hvL, hvR0⟩
      rw [h0] at hvL0
      have hlt_oppB : ¬ listRank a (G.prefB b) < listRank a₀ (G.prefB b) := fun hlt =>
        hvL0 (((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_manA_woman0 G ha_prefB, snd_rank_manA_woman0 G ha0p]; omega))
      rw [hpA, hpB, hvA_neg, neg_voteB_of_not_lt ha_prefB ha0p hne_a hlt_oppB]; decide
  · simp only [↓reduceIte]
    have hw0 := (isLevel1B''_true_iff hperf b).mp hbL
    have hb1Ex : ∃ b₁, b₁ ∈ G.prefA a ∧ S.partnerB (RStar.manA a) = some (LStar.woman1 b₁) := by
      rcases star_manA_partner hperf a with hm | ⟨_, _, hm⟩ | ⟨b₁, hb1p, hm⟩
      · simp [isLevel1A'', hm] at haL
      · simp [isLevel1A'', hm] at haL
      · exact ⟨b₁, hb1p, hm⟩
    obtain ⟨b₁, hb1p, hma⟩ := hb1Ex
    have hpA : (projS2 hperf).partnerA a = some b₁ := by simp [projS2, hma]
    have ha1Ex : ∃ a₁, a₁ ∈ G.prefB b ∧ S.partnerA (LStar.woman1 b) = some (RStar.manA a₁) := by
      rcases star_woman1_partner hperf b with h1 | ⟨a₁, ha1p, h1⟩
      · have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp hw0
        have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp h1; rw [hs0] at hs1; cases hs1
      · exact ⟨a₁, ha1p, h1⟩
    obtain ⟨a₁, ha1p, hw1⟩ := ha1Ex
    have hpB : (projS2 hperf).partnerB b = some a₁ := by simp [projS2, hw0, hw1]
    by_cases hbb : b = b₁
    · subst b₁; have hpB' := ((projS2 hperf).symm a b).mp hpA; rw [hpB] at hpB'
      injection hpB' with haeq; subst a₁; rw [hpA, hpB, G.voteA_self, G.voteB_self]; decide
    · have hne_a : a ≠ a₁ := fun h => by
        subst h; have hs := (S.symm (LStar.woman1 b) (RStar.manA a)).mp hw1
        rw [hma] at hs; injection hs with hl; cases hl; exact hbb rfl
      rw [hpA, hpB]
      refine pair_vote_le_zero hb_prefA hb1p hbb ha_prefB ha1p hne_a ?_
      rintro ⟨hvA, hvB⟩; apply hS (LStar.woman1 b) (RStar.manA a) hadj1
      refine ⟨?_, ?_⟩
      · rw [hw1]; exact ((starGraph G).voteA_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_manA_woman1 G ha_prefB, snd_rank_manA_woman1 G ha1p]
          exact (G.voteB_some_eq_one_iff b a a₁).mp hvB)
      · rw [hma]; exact ((starGraph G).voteB_some_eq_one_iff _ _ _).mpr (by
          simp only [starGraph, snd_rank_woman1_manA G a b, snd_rank_woman1_manA G a b₁]
          have := (G.voteA_some_eq_one_iff a b b₁).mp hvA; omega)

private theorem snd_swap_partnerB_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M : Matching G) (fB : β → Int) :
    intListSum G.allA (fun a => match M.partnerA a with | none => 0 | some b => fB b) =
      intListSum G.allB (fun b => match M.partnerB b with | none => 0 | some _ => fB b) := by
  have h1 : intListSum G.allA (fun a => match M.partnerA a with | none => 0 | some b => fB b) =
      intListSum G.allA (fun a =>
        intListSum G.allB (fun b => if M.partnerA a = some b then fB b else 0)) := by
    refine intListSum_congr fun a _ => ?_
    cases ha : M.partnerA a with
    | none => exact (intListSum_eq_zero_of_forall fun b _ => by simp).symm
    | some b₀ =>
        symm
        rw [intListSum_eq_single G.nodupB (G.memB b₀)]
        · simp
        · intro b _ hne; simp [Ne.symm hne]
  have h2 : intListSum G.allB (fun b => match M.partnerB b with | none => 0 | some _ => fB b) =
      intListSum G.allB (fun b =>
        intListSum G.allA (fun a => if M.partnerA a = some b then fB b else 0)) := by
    refine intListSum_congr fun b _ => ?_
    cases hb : M.partnerB b with
    | none =>
        symm
        refine intListSum_eq_zero_of_forall fun a _ => ?_
        by_cases hm : M.partnerA a = some b
        · have hs := (M.symm a b).mp hm; rw [hb] at hs; cases hs
        · simp [hm]
    | some a₀ =>
        symm
        have ha₀ := (M.symm a₀ b).mpr hb
        rw [intListSum_eq_single G.nodupA (G.memA a₀)]
        · simp [ha₀]
        · intro a _ hne
          by_cases hm : M.partnerA a = some b
          · have hs := (M.symm a b).mp hm; rw [hb] at hs; cases hs; exact absurd rfl hne
          · simp [hm]
  rw [h1, intListSum_swap, ← h2]

private theorem level0'_partner_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) {a : α} {b : β}
    (hp : (projS1 hperf).partnerA a = some b) : isLevel0A' S a = isLevel0B' S b := by
  cases h0 : S.partnerA (LStar.man0 a) with
  | none => have hx := hperf.1 (LStar.man0 a); rw [h0] at hx; cases hx
  | some r0 =>
      cases r0 with
      | womanB b0 =>
          have hbeq : b0 = b := by simp only [projS1, h0] at hp; injection hp
          subst b0
          have hs := (S.symm (LStar.man0 a) (RStar.womanB b)).mp h0
          have hbL : isLevel0B' S b = true := by simp [isLevel0B', hs]
          have haL : isLevel0A' S a = true := by
            rcases star_dA_partner hperf a with hd | hd
            · have h0' := (S.symm (LStar.man0 a) (RStar.dA a)).mpr hd; rw [h0'] at h0; cases h0
            · exact (isLevel0A'_true_iff hperf a).mpr ((S.symm (LStar.man1 a) (RStar.dA a)).mpr hd)
          rw [haL, hbL]
      | dA _ | manA _ | dB _ =>
          have h1 : S.partnerA (LStar.man1 a) = some (RStar.womanB b) := by
            cases h1' : S.partnerA (LStar.man1 a) with
            | none => simp [projS1, h0, h1'] at hp
            | some r1 =>
                cases r1 with
                | womanB b1 =>
                    have hbeq : b1 = b := by simp only [projS1, h0, h1'] at hp; injection hp
                    subst b1; rfl
                | dA _ | manA _ | dB _ => simp [projS1, h0, h1'] at hp
          have hs := (S.symm (LStar.man1 a) (RStar.womanB b)).mp h1
          have hbL : isLevel0B' S b = false := by simp [isLevel0B', hs]
          have haL : isLevel0A' S a = false := by
            cases ht : isLevel0A' S a
            · rfl
            · have hd := (isLevel0A'_true_iff hperf a).mp ht; rw [hd] at h1; cases h1
          rw [haL, hbL]

private theorem level1''_partner_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) {a : α} {b : β}
    (hp : (projS2 hperf).partnerA a = some b) : isLevel1A'' S a = isLevel1B'' S b := by
  have hpB := ((projS2 hperf).symm a b).mp hp
  cases h0 : S.partnerA (LStar.woman0 b) with
  | none => have hx := hperf.1 (LStar.woman0 b); rw [h0] at hx; cases hx
  | some r0 =>
      cases r0 with
      | manA a0 =>
          have haeq : a0 = a := by simp only [projS2, h0] at hpB; injection hpB
          subst a0
          have hs := (S.symm (LStar.woman0 b) (RStar.manA a)).mp h0
          have haL : isLevel1A'' S a = false := by simp [isLevel1A'', hs]
          have hbL : isLevel1B'' S b = false := by
            rcases star_dB_partner hperf b with hd | hd
            · exact (isLevel1B''_false_iff hperf b).mpr ((S.symm (LStar.woman1 b) (RStar.dB b)).mpr hd)
            · have h0' := (S.symm (LStar.woman0 b) (RStar.dB b)).mpr hd; rw [h0'] at h0; cases h0
          rw [haL, hbL]
      | womanB _ | dA _ | dB _ =>
          have h1 : S.partnerA (LStar.woman1 b) = some (RStar.manA a) := by
            cases h1' : S.partnerA (LStar.woman1 b) with
            | none => simp [projS2, h0, h1'] at hpB
            | some r1 =>
                cases r1 with
                | manA a1 =>
                    have haeq : a1 = a := by simp only [projS2, h0, h1'] at hpB; injection hpB
                    subst a1; rfl
                | womanB _ | dA _ | dB _ => simp [projS2, h0, h1'] at hpB
          have hs := (S.symm (LStar.woman1 b) (RStar.manA a)).mp h1
          have haL : isLevel1A'' S a = true := by simp [isLevel1A'', hs]
          have hbL : isLevel1B'' S b = true := by
            cases hf : isLevel1B'' S b
            · have hd := (isLevel1B''_false_iff hperf b).mp hf; rw [hd] at h1; cases h1
            · rfl
          rw [haL, hbL]

private theorem level0'_none_A {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) {a : α}
    (hn : (projS1 hperf).partnerA a = none) : isLevel0A' S a = false := by
  cases ht : isLevel0A' S a
  · rfl
  · exfalso
    have h1 := (isLevel0A'_true_iff hperf a).mp ht
    rcases star_man0_partner hperf a with h0 | ⟨b, _, h0⟩
    · have hs0 := (S.symm (LStar.man0 a) (RStar.dA a)).mp h0
      have hs1 := (S.symm (LStar.man1 a) (RStar.dA a)).mp h1
      rw [hs0] at hs1; cases hs1
    · simp [projS1, h0] at hn

private theorem level0'_none_B {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) {b : β}
    (hn : (projS1 hperf).partnerB b = none) : isLevel0B' S b = false := by
  rcases star_womanB_partner hperf b with hw | ⟨_, _, hw⟩ | ⟨_, _, hw⟩
  · simp [isLevel0B', hw]
  · simp [projS1, hw] at hn
  · simp [projS1, hw] at hn

private theorem level1''_none_A {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) {a : α}
    (hn : (projS2 hperf).partnerA a = none) : isLevel1A'' S a = false := by
  rcases star_manA_partner hperf a with hm | ⟨_, _, hm⟩ | ⟨_, _, hm⟩
  · simp [isLevel1A'', hm]
  · simp [projS2, hm] at hn
  · simp [projS2, hm] at hn

private theorem level1''_none_B {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) {b : β}
    (hn : (projS2 hperf).partnerB b = none) : isLevel1B'' S b = false := by
  cases ht : isLevel1B'' S b
  · rfl
  · exfalso
    have h0 := (isLevel1B''_true_iff hperf b).mp ht
    rcases star_woman1_partner hperf b with h1 | ⟨a, _, h1⟩
    · have hs0 := (S.symm (LStar.woman0 b) (RStar.dB b)).mp h0
      have hs1 := (S.symm (LStar.woman1 b) (RStar.dB b)).mp h1
      rw [hs0] at hs1; cases hs1
    · simp [projS2, h0, h1] at hn

private theorem starAlpha_sum_zero {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hperf : IsPerfectMatching (starGraph G) S) :
    intListSum G.allA (starAlphaA S) + intListSum G.allB (starAlphaB S) = 0 := by
  let S₁ := projS1 hperf
  let S₂ := projS2 hperf
  have hswap1 := snd_swap_partnerB_sum S₁ (alphaPrimeB S)
  have hsum1 : intListSum G.allA (alphaPrimeA S) + intListSum G.allB (alphaPrimeB S) =
      intListSum G.allB (fun b => if (S₁.partnerB b).isSome then 0 else 1) -
      intListSum G.allA (fun a => if (S₁.partnerA a).isSome then 0 else 1) := by
    have hA1 : intListSum G.allA (alphaPrimeA S) =
        -intListSum G.allA (fun a => match S₁.partnerA a with | none => 0 | some b => alphaPrimeB S b) -
        intListSum G.allA (fun a => if (S₁.partnerA a).isSome then 0 else 1) := by
      rw [← intListSum_neg, Int.sub_eq_add_neg, ← intListSum_neg, ← intListSum_add]
      refine intListSum_congr fun a _ => ?_
      cases ha : S₁.partnerA a with
      | none =>
          have hf := level0'_none_A hperf ha
          simp [alphaPrimeA, hf]
      | some b =>
          have heq := level0'_partner_eq hperf ha
          simp only [alphaPrimeA, alphaPrimeB, heq]
          cases isLevel0B' S b <;> simp
    have hB1 : intListSum G.allB (alphaPrimeB S) =
        intListSum G.allB (fun b => match S₁.partnerB b with | none => 0 | some _ => alphaPrimeB S b) +
        intListSum G.allB (fun b => if (S₁.partnerB b).isSome then 0 else 1) := by
      rw [← intListSum_add]
      refine intListSum_congr fun b _ => ?_
      cases hb : S₁.partnerB b with
      | none =>
          have hf := level0'_none_B hperf hb
          simp [alphaPrimeB, hf]
      | some _ => simp
    rw [hA1, hB1, ← hswap1]; omega
  have hswap2 := snd_swap_partnerB_sum S₂ (alphaDoublePrimeB S)
  have hsum2 : intListSum G.allA (alphaDoublePrimeA S) + intListSum G.allB (alphaDoublePrimeB S) =
      intListSum G.allA (fun a => if (S₂.partnerA a).isSome then 0 else 1) -
      intListSum G.allB (fun b => if (S₂.partnerB b).isSome then 0 else 1) := by
    have hA2 : intListSum G.allA (alphaDoublePrimeA S) =
        -intListSum G.allA (fun a => match S₂.partnerA a with | none => 0 | some b => alphaDoublePrimeB S b) +
        intListSum G.allA (fun a => if (S₂.partnerA a).isSome then 0 else 1) := by
      rw [← intListSum_neg, ← intListSum_add]
      refine intListSum_congr fun a _ => ?_
      cases ha : S₂.partnerA a with
      | none =>
          have hf := level1''_none_A hperf ha
          simp [alphaDoublePrimeA, hf]
      | some b =>
          have heq := level1''_partner_eq hperf ha
          simp only [alphaDoublePrimeA, alphaDoublePrimeB, heq]
          cases isLevel1B'' S b <;> simp
    have hB2 : intListSum G.allB (alphaDoublePrimeB S) =
        intListSum G.allB (fun b => match S₂.partnerB b with | none => 0 | some _ => alphaDoublePrimeB S b) -
        intListSum G.allB (fun b => if (S₂.partnerB b).isSome then 0 else 1) := by
      rw [Int.sub_eq_add_neg, ← intListSum_neg, ← intListSum_add]
      refine intListSum_congr fun b _ => ?_
      cases hb : S₂.partnerB b with
      | none =>
          have hf := level1''_none_B hperf hb
          simp [alphaDoublePrimeB, hf]
      | some _ => simp
    rw [hA2, hB2, ← hswap2]; omega
  have hfullA_eq : intListSum G.allA (fun a => if (S₁.partnerA a).isSome then 0 else 1) =
      intListSum G.allA (fun a => if (S₂.partnerA a).isSome then 0 else 1) :=
    intListSum_congr fun a _ => by simp only [S₁, S₂, proj_fullA hperf a]
  have hfullB_eq : intListSum G.allB (fun b => if (S₁.partnerB b).isSome then 0 else 1) =
      intListSum G.allB (fun b => if (S₂.partnerB b).isSome then 0 else 1) :=
    intListSum_congr fun b _ => by simp only [S₁, S₂, proj_fullB hperf b]
  have h2sum : 2 * (intListSum G.allA (starAlphaA S) + intListSum G.allB (starAlphaB S)) = 0 := by
    rw [Int.mul_add, intListSum_mul_left, intListSum_mul_left]
    rw [intListSum_congr (fun a _ => two_mul_starAlphaA S a),
      intListSum_congr (fun b _ => two_mul_starAlphaB S b),
      intListSum_add, intListSum_add]
    have hadd4 : ∀ x1 x2 y1 y2 : Int, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) :=
      fun _ _ _ _ => by omega
    rw [hadd4, hsum1, hsum2, hfullA_eq, hfullB_eq]
    omega
  omega

/-- Combined witness `(starAlphaA, starAlphaB)` satisfies `IsPopWitness` for `starProj hperf`
whenever `S` is stable in `starGraph G`. -/
theorem starAlpha_isPopWitness {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) :
    let hperf := star_stable_is_perfect G hS
    IsPopWitness G (starProj hperf)
      (fun a => ((starAlphaA S a : Int) : Rat))
      (fun b => ((starAlphaB S b : Int) : Rat)) := by
  intro hperf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ratListSum_intCast, ← ratListSum_intCast, ← Rat.intCast_add, starAlpha_sum_zero hperf]
    rfl
  · intro a b hadj
    unfold starProj
    rw [← intValueP_eq_valueP (proj_fullA hperf) (proj_fullB hperf) hadj,
      ← Rat.intCast_add, rat_intCast_le_iff]
    have h2v := two_mul_intValueP (proj_fullA hperf) (proj_fullB hperf) hadj
    have h1 := alphaPrime_edge_le hS hperf hadj
    have h2 := alphaDoublePrime_edge_le hS hperf hadj
    have ha := two_mul_starAlphaA S a
    have hb := two_mul_starAlphaB S b
    unfold rawVoteSum at h2v
    omega
  · intro a
    unfold starProj
    rw [← lastValA_eq_valuePALast (proj_fullA hperf) a, rat_intCast_le_iff]
    unfold lastValA
    cases ha : (projS1 hperf).partnerA a with
    | none =>
        have ha2 : (projS2 hperf).partnerA a = none := by
          have hf := proj_fullA hperf a
          rw [ha] at hf
          cases h2 : (projS2 hperf).partnerA a
          · rfl
          · rw [h2] at hf; cases hf
        have hf1 := level0'_none_A hperf ha
        have hf2 := level1''_none_A hperf ha2
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have h2a := two_mul_starAlphaA S a
        simp only [alphaPrimeA, alphaDoublePrimeA, hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h2a
        omega
    | some _ =>
        simp only [Option.isSome_some, ↓reduceIte]
        have h2a := two_mul_starAlphaA S a
        cases hl1 : isLevel0A' S a <;> cases hl2 : isLevel1A'' S a <;>
          simp only [alphaPrimeA, alphaDoublePrimeA, hl1, hl2] at h2a <;> omega
  · intro b
    unfold starProj
    rw [← lastValB_eq_valuePBLast (proj_fullB hperf) b, rat_intCast_le_iff]
    unfold lastValB
    cases hb : (projS1 hperf).partnerB b with
    | none =>
        have hb2 : (projS2 hperf).partnerB b = none := by
          have hf := proj_fullB hperf b
          rw [hb] at hf
          cases h2 : (projS2 hperf).partnerB b
          · rfl
          · rw [h2] at hf; cases hf
        have hf1 := level0'_none_B hperf hb
        have hf2 := level1''_none_B hperf hb2
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have h2b := two_mul_starAlphaB S b
        simp only [alphaPrimeB, alphaDoublePrimeB, hf1, hf2, Bool.false_eq_true, ↓reduceIte] at h2b
        omega
    | some _ =>
        simp only [Option.isSome_some, ↓reduceIte]
        have h2b := two_mul_starAlphaB S b
        cases hl1 : isLevel0B' S b <;> cases hl2 : isLevel1B'' S b <;>
          simp only [alphaPrimeB, alphaDoublePrimeB, hl1, hl2] at h2b <;> omega

/-- **Theorem 2 (`Kavitha 2016`):** Every stable matching `S` of `starGraph G` projects via
`starProj` (`f(S)`) to a popular fractional matching in `G`. -/
theorem thm2_starStable_popular {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) :
    IsPopularFrac G (starProj (star_stable_is_perfect G hS)) :=
  popWitness_implies_popular (starAlpha_isPopWitness hS)

/-- Package the projection `f(S)` of any stable matching `S` of `starGraph G` as a
`FullHalfIntMatching G`. -/
def starProjFull {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) : FullHalfIntMatching G :=
  let hperf := star_stable_is_perfect G hS
  { M₁ := projS1 hperf
    M₂ := projS2 hperf
    fullA := proj_fullA hperf
    fullB := proj_fullB hperf
    popular := fun M => by
      have hpop := thm2_starStable_popular hS M
      unfold starProj at hpop
      rw [fracDelta_halfInt, Rat.div_def] at hpop
      have htwo : (0 : Rat) ≤ (2 : Rat) := by decide
      have hmul := Rat.mul_le_mul_of_nonneg_left hpop htwo
      have h2nz : (2 : Rat) ≠ 0 := fun h => by
        have := congrArg Rat.num h; simp [Rat.num_ofNat] at this
      have hcancel : (2 : Rat) * (((matchingDelta G (projS1 hperf) M +
          matchingDelta G (projS2 hperf) M : Int) : Rat) * (2 : Rat)⁻¹) =
          ((matchingDelta G (projS1 hperf) M + matchingDelta G (projS2 hperf) M : Int) : Rat) := by
        rw [Rat.mul_comm (2 : Rat), Rat.mul_assoc, Rat.mul_comm (2⁻¹ : Rat) (2 : Rat),
          Rat.mul_inv_cancel 2 h2nz, Rat.mul_one]
      rw [Rat.mul_zero, hcancel] at hmul
      exact (rat_intCast_nonneg_iff _).mp hmul }

end PNP.Kavitha16
