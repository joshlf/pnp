/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EI25MSS15TowerAndKeyLemmaCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `2`-Stifling Random-Walk Engine for Amortized-Closure DAG `Res(⊕)` (`EI '25` §5.2)

This module formalizes the `2`-stifling random-walk engine (`Theorem 40`) from Section 5.2 of
Klim Efremenko and Dmitry Itsykson, *Amortized Closure and Its Applications in Lifting for
Resolution over Parities* (*CCC 2025*, LIPIcs Vol. 339, Art. 8, pp. 8:1–8:24,
`doi:10.4230/LIPIcs.CCC.2025.8`; full version ECCC `TR25-039`,
https://eccc.weizmann.ac.il/report/2025/039/), incorporating the inline `2`-stifling cycle solver
and step-survival / sand-conservation lemmas of Alekseev–Itsykson (*STOC 2025*,
`doi:10.1145/3717823.3718150`; ECCC `TR24-128`, https://eccc.weizmann.ac.il/report/2024/128/).

## Contents

1. **Minimal Chordless Directed Cycle & `TR24-128` Lemma 4.7:**
   `exists_minimal_directed_cycle` and `tr24_lemma47_twoStifling_cycle_solver`.
2. **Linearly-Described Delayer & Topological Forced-Variable Elimination:**
   `LinearlyDescribedDelayer`, `delayerConsistent`, `tr24_lemma44_step_survival`, and
   `tr24_lemma43_sand_conservation`.
3. **Random Walk on Live `DAGResXorProof` (`EI '25` `Theorem 40`):**
   `dagResXorWalk`, `HasResolvePath`, and `ei25_theorem40_random_walk` using the amortized-closure
   budget `t ≤ w - |Cl~(L(C₀))| + |ρ₀|`.
-/

set_option autoImplicit false

namespace PNP.EI25TwoStiflingRandomWalkCore

open scoped BigOperators
open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ResXorLinearAlgebraCore PNP.ResXorStiflingBoundedDepthLB
open PNP.EI25ClosureAndAmortizedClosureCore
open PNP.EI25OneStiflingResXorLiftingCore
open PNP.EI25MSS15TowerAndKeyLemmaCore

/-! ## Section 1: Inline `TR24-128` `2`-Stifling Engine & Random-Walk Theorem (`Theorem 40`) -/

section TwoStiflingRandomWalk

/-- Any nonempty finite directed graph where every vertex has out-degree `≥ 1` contains a
minimal chordless simple directed cycle `(L, c)` (`1 ≤ L`, injective `c`, `adj (c a) (c b) = true`
iff `b = (a + 1) % L`). -/
theorem exists_minimal_directed_cycle {n : Nat} (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (hout : ∀ i : Fin n, ∃ j : Fin n, adj i j = true) :
    ∃ (L : Nat) (hL : 0 < L) (c : Fin L → Fin n),
      Function.Injective c ∧
      (∀ a : Fin L, adj (c a) (c ⟨(a.val + 1) % L, Nat.mod_lt _ hL⟩) = true) ∧
      (∀ a b : Fin L, adj (c a) (c b) = true → b.val = (a.val + 1) % L) := by
  classical
  -- Predicate for a simple directed cycle of length `L`.
  let HasCycle : Nat → Prop := fun L =>
    ∃ (hL : 0 < L) (c : Fin L → Fin n),
      Function.Injective c ∧
      (∀ a : Fin L, adj (c a) (c ⟨(a.val + 1) % L, Nat.mod_lt _ hL⟩) = true)
  -- First show some simple directed cycle exists via pigeonhole on `next^[k] 0`.
  have hex : ∃ L : Nat, HasCycle L := by
    choose next hnext using hout
    let orb : Fin (n + 1) → Fin n := fun k => next^[k.val] ⟨0, hn⟩
    obtain ⟨k₁, k₂, hne, hEq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt orb (by simp)
    have hperiod : ∃ p : Nat, 0 < p ∧ ∃ x : Fin n, next^[p] x = x := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨k₂.val - k₁.val, by omega, orb k₁, ?_⟩
        dsimp only [orb] at hEq ⊢
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact hEq.symm
      · refine ⟨k₁.val - k₂.val, by omega, orb k₂, ?_⟩
        dsimp only [orb] at hEq ⊢
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]
        exact hEq
    let L := Nat.find hperiod
    obtain ⟨hL, x, hx⟩ := Nat.find_spec hperiod
    refine ⟨L, hL, fun a => next^[a.val] x, ?_, ?_⟩
    · intro a b hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hgt
      · have hper : 0 < b.val - a.val ∧ ∃ y : Fin n, next^[b.val - a.val] y = y := by
          refine ⟨by omega, next^[a.val] x, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
          exact hab.symm
        have := Nat.find_min hperiod (m := b.val - a.val) (by omega)
        exact this hper
      · have hper : 0 < a.val - b.val ∧ ∃ y : Fin n, next^[a.val - b.val] y = y := by
          refine ⟨by omega, next^[b.val] x, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]
          exact hab
        have := Nat.find_min hperiod (m := a.val - b.val) (by omega)
        exact this hper
    · intro a
      by_cases hlast : a.val + 1 = L
      · have hmod : (a.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod, Function.iterate_zero, id_eq]
        have hstep : next (next^[a.val] x) = x := by
          rw [← Function.iterate_succ_apply' next a.val x]
          change next^[a.val + 1] x = x
          rw [hlast]; exact hx
        have hnxt := hnext (next^[a.val] x)
        rwa [hstep] at hnxt
      · have hlt : a.val + 1 < L := by omega
        have hmod : (a.val + 1) % L = a.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod, Function.iterate_succ_apply']
        exact hnext _
  -- Take the shortest simple directed cycle `L := Nat.find hex`; it must be chordless!
  let L := Nat.find hex
  obtain ⟨hL, c, hinj, hedge⟩ := Nat.find_spec hex
  refine ⟨L, hL, c, hinj, hedge, fun a b hab => ?_⟩
  by_contra hne_succ
  by_cases hba : b.val = a.val
  · -- Self-loop gives a cycle of length `1`; if `L = 1` then `b.val = (a.val + 1) % 1`.
    have hLgt1 : 1 < L := by
      by_contra hle
      have hL1 : L = 1 := by omega
      have ha0 : a.val = 0 := by omega
      have hb0 : b.val = 0 := by omega
      apply hne_succ; rw [ha0, hb0, hL1]
    have hc1 : HasCycle 1 := ⟨Nat.zero_lt_one, fun _ => c a, fun x y _ => Subsingleton.elim x y,
      fun _ => by simpa [Fin.ext hba] using hab⟩
    exact Nat.find_min hex hLgt1 hc1
  · -- Shortcut from `b` around the cycle to `a`, then chord `a → b`: length `dist + 1 < L`!
    let dist : Nat := (a.val + L - b.val) % L
    have hdist_pos : 0 < dist := by
      dsimp only [dist]
      by_cases hlt : b.val < a.val
      · have : (a.val + L - b.val) % L = a.val - b.val := by
          have : a.val + L - b.val = (a.val - b.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (a.val + L - b.val) % L = a.val + L - b.val := Nat.mod_eq_of_lt (by omega)
        omega
    have hdist_lt : dist + 1 < L := by
      dsimp only [dist]
      by_cases hlt : b.val < a.val
      · have hmod : (a.val + L - b.val) % L = a.val - b.val := by
          have : a.val + L - b.val = (a.val - b.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        by_contra hge
        have hba' : b.val = 0 ∧ a.val = L - 1 := by omega
        apply hne_succ
        rw [hba'.1, hba'.2, Nat.sub_add_cancel hL, Nat.mod_self]
      · have hmod : (a.val + L - b.val) % L = a.val + L - b.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        by_contra hge
        have hba' : b.val = a.val + 1 := by omega
        apply hne_succ
        rw [hba', Nat.mod_eq_of_lt (by omega)]
    let L' := dist + 1
    let c' : Fin L' → Fin n := fun k => c ⟨(b.val + k.val) % L, Nat.mod_lt _ hL⟩
    have hc'_inj : Function.Injective c' := by
      intro k₁ k₂ hk
      have hidx := congrArg Fin.val (hinj hk)
      dsimp only at hidx
      have h1 : k₁.val < L := by omega
      have h2 : k₂.val < L := by omega
      apply Fin.ext
      by_cases hb1 : b.val + k₁.val < L <;> by_cases hb2 : b.val + k₂.val < L
      · rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hidx; omega
      · have hm2 : (b.val + k₂.val) % L = b.val + k₂.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hb1, hm2] at hidx; omega
      · have hm1 : (b.val + k₁.val) % L = b.val + k₁.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1, Nat.mod_eq_of_lt hb2] at hidx; omega
      · have hm1 : (b.val + k₁.val) % L = b.val + k₁.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hm2 : (b.val + k₂.val) % L = b.val + k₂.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hidx; omega
    have hlast_eq : (b.val + dist) % L = a.val := by
      dsimp only [dist]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b.val + (a.val + L - b.val) = a.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have hc'_edge : ∀ k : Fin L',
        adj (c' k) (c' ⟨(k.val + 1) % L', Nat.mod_lt _ (Nat.succ_pos dist)⟩) = true := by
      intro k
      by_cases hkd : k.val = dist
      · have hmod0 : (k.val + 1) % L' = 0 := by rw [hkd]; exact Nat.mod_self _
        dsimp only [c']
        simp only [hmod0, Nat.add_zero, Nat.mod_eq_of_lt b.isLt]
        have hka : (⟨(b.val + k.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = a :=
          Fin.ext (by rw [hkd]; exact hlast_eq)
        rw [hka]; exact hab
      · have hlt' : k.val + 1 < L' := by omega
        have hmod : (k.val + 1) % L' = k.val + 1 := Nat.mod_eq_of_lt hlt'
        dsimp only [c']
        simp only [hmod]
        have hstep := hedge ⟨(b.val + k.val) % L, Nat.mod_lt _ hL⟩
        change adj (c ⟨(b.val + k.val) % L, Nat.mod_lt _ hL⟩)
          (c ⟨((b.val + k.val) % L + 1) % L, Nat.mod_lt _ hL⟩) = true at hstep
        have hidx : ((b.val + k.val) % L + 1) % L = (b.val + (k.val + 1)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hidx] using hstep
    exact Nat.find_min hex hdist_lt ⟨Nat.succ_pos dist, c', hc'_inj, hc'_edge⟩

/-- Append the final coordinate `bit : Bool` at position `ℓ - 1` of a length-`(ℓ - 1)` tuple. -/
def appendLastBit {ℓ : Nat} (_hℓ : 1 < ℓ) (r : Fin (ℓ - 1) → Bool) (bit : Bool) : Fin ℓ → Bool :=
  fun j => if h : j.val < ℓ - 1 then r ⟨j.val, h⟩ else bit

/-- **Inline `TR24-128` Lemma 4.7 (`tr24_lemma47_twoStifling_cycle_solver`):**
For any `n : Nat`, `ℓ > 1`, `2`-stifling gadgets `g : Fin n → (Fin ℓ → Bool) → Bool`, arbitrary
last-bit functions `α : Fin n → (Fin n → Fin (ℓ - 1) → Bool) → Bool`, and `𝔽₂`-affine right-hand
sides `β_c i + ∑ k, ∑ j, β_w i k j * boolToZMod2 (r k j)`, there exists a tuple
`r : Fin n → Fin (ℓ - 1) → Bool` solving all `n` equations simultaneously. -/
theorem tr24_lemma47_twoStifling_cycle_solver {ℓ : Nat} (hℓ : 1 < ℓ) :
    ∀ (n : Nat)
      (g : Fin n → (Fin ℓ → Bool) → Bool)
      (_hg : ∀ i : Fin n, IsTwoStifling (g i))
      (α : Fin n → (Fin n → Fin (ℓ - 1) → Bool) → Bool)
      (βc : Fin n → ZMod 2)
      (βw : Fin n → Fin n → Fin (ℓ - 1) → ZMod 2),
      ∃ r : Fin n → Fin (ℓ - 1) → Bool,
        ∀ i : Fin n,
          boolToZMod2 (g i (appendLastBit hℓ (r i) (α i r))) =
            βc i + ∑ k : Fin n, ∑ j : Fin (ℓ - 1), βw i k j * boolToZMod2 (r k j) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hg α βc βw
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    -- Case 1: Some equation `i₀` has constant RHS (`∀ k j, βw i₀ k j = 0`).
    by_cases hconst : ∃ i₀ : Fin n, ∀ k : Fin n, ∀ j : Fin (ℓ - 1), βw i₀ k j = 0
    · obtain ⟨i₀, hi₀⟩ := hconst
      -- Stifle `g i₀` on the single last coordinate `⟨ℓ - 1, _⟩` to force output `zmod2ToBool (βc i₀)`.
      obtain ⟨a₀, ha₀⟩ := (hg i₀).2 {⟨ℓ - 1, by omega⟩} (by simp) (zmod2ToBool (βc i₀))
      let r₀ : Fin (ℓ - 1) → Bool := fun j => a₀ ⟨j.val, by omega⟩
      -- Reindex the remaining `n - 1` equations via `eRest : Fin (n - 1) ≃ { i : Fin n // i ≠ i₀ }`.
      let Rest := { i : Fin n // i ≠ i₀ }
      have hcardR : Fintype.card Rest = n - 1 := by
        have : Fintype.card Rest = (Finset.univ.erase i₀).card := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      let eR : Fin (n - 1) ≃ Rest := ((Fintype.equivFin Rest).trans (Equiv.cast (by rw [hcardR]))).symm
      -- Embed a reduced tuple `rR : Fin (n - 1) → Fin (ℓ - 1) → Bool` back into `Fin n`.
      let liftR : (Fin (n - 1) → Fin (ℓ - 1) → Bool) → (Fin n → Fin (ℓ - 1) → Bool) :=
        fun rR i => if hi : i = i₀ then r₀ else rR (eR.symm ⟨i, hi⟩)
      let g' : Fin (n - 1) → (Fin ℓ → Bool) → Bool := fun u => g (eR u).1
      let α' : Fin (n - 1) → (Fin (n - 1) → Fin (ℓ - 1) → Bool) → Bool :=
        fun u rR => α (eR u).1 (liftR rR)
      let βc' : Fin (n - 1) → ZMod 2 := fun u =>
        βc (eR u).1 + ∑ j : Fin (ℓ - 1), βw (eR u).1 i₀ j * boolToZMod2 (r₀ j)
      let βw' : Fin (n - 1) → Fin (n - 1) → Fin (ℓ - 1) → ZMod 2 :=
        fun u v j => βw (eR u).1 (eR v).1 j
      obtain ⟨rR, hrR⟩ := ih (n - 1) (by omega) g' (fun u => hg (eR u).1) α' βc' βw'
      refine ⟨liftR rR, fun i => ?_⟩
      by_cases hii : i = i₀
      · subst hii
        have hzero : ∑ k : Fin n, ∑ j : Fin (ℓ - 1), βw i k j * boolToZMod2 (liftR rR k j) = 0 := by
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
          rw [hi₀ k j, zero_mul]
        rw [hzero, add_zero]
        have hg_val : g i (appendLastBit hℓ (liftR rR i) (α i (liftR rR))) = zmod2ToBool (βc i) := by
          refine ha₀ _ fun j hj => ?_
          have hne_last : j ≠ ⟨ℓ - 1, by omega⟩ := fun h => hj (Finset.mem_singleton.mpr h)
          have hlt : j.val < ℓ - 1 := by
            have := j.isLt
            have hnv : j.val ≠ ℓ - 1 := fun h => hne_last (Fin.ext h)
            omega
          dsimp only [appendLastBit, liftR, r₀]
          simp [hlt]
        rw [hg_val, boolToZMod2_zmod2ToBool]
      · let u : Fin (n - 1) := eR.symm ⟨i, hii⟩
        have hu_eq : (eR u).1 = i := congrArg Subtype.val (eR.apply_symm_apply ⟨i, hii⟩)
        have hstep := hrR u
        have hsum_split : ∑ k : Fin n, ∑ j : Fin (ℓ - 1), βw i k j * boolToZMod2 (liftR rR k j) =
            (∑ j : Fin (ℓ - 1), βw i i₀ j * boolToZMod2 (r₀ j)) +
            ∑ v : Fin (n - 1), ∑ j : Fin (ℓ - 1), βw i (eR v).1 j * boolToZMod2 (rR v j) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by simp [liftR]
          · refine Finset.sum_bij (fun k hk => eR.symm ⟨k, (Finset.mem_erase.mp hk).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb hEq => by
                have := eR.symm.injective hEq
                exact congrArg Subtype.val this)
              (fun v _ => ⟨(eR v).1, Finset.mem_erase.mpr ⟨(eR v).2, Finset.mem_univ _⟩, by simp⟩)
              (fun k hk => by
                have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
                have heq : (eR (eR.symm ⟨k, hne⟩)).1 = k :=
                  congrArg Subtype.val (eR.apply_symm_apply ⟨k, hne⟩)
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [liftR, hne])
        rw [hsum_split, ← add_assoc]
        have hlr : liftR rR i = rR u := by simp [liftR, hii, u]
        have hg_eq : g i (appendLastBit hℓ (liftR rR i) (α i (liftR rR))) =
            g' u (appendLastBit hℓ (rR u) (α' u rR)) := by
          dsimp only [g', α']; rw [hu_eq, hlr]
        rw [hg_eq, hstep]
        dsimp only [βc', βw']; rw [hu_eq]
    · -- Case 2: Every equation depends on at least one variable! Find a minimal chordless cycle.
      push Not at hconst
      let adj : Fin n → Fin n → Bool :=
        fun i k => decide (∃ j : Fin (ℓ - 1), βw i k j ≠ 0)
      have hout : ∀ i : Fin n, ∃ k : Fin n, adj i k = true := fun i => by
        obtain ⟨k, j, hkj⟩ := hconst i
        exact ⟨k, decide_eq_true ⟨j, hkj⟩⟩
      obtain ⟨L, hL, cyc, hcyc_inj, hcyc_edge, hcyc_chord⟩ :=
        exists_minimal_directed_cycle hn adj hout
      let succL : Fin L → Fin L := fun a => ⟨(a.val + 1) % L, Nat.mod_lt _ hL⟩
      let predL : Fin L → Fin L := fun a => ⟨(a.val + L - 1) % L, Nat.mod_lt _ hL⟩
      have hsucc_pred : ∀ a : Fin L, succL (predL a) = a := fun a => by
        apply Fin.ext
        dsimp only [succL, predL]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : a.val + L - 1 + 1 = a.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hpred_succ : ∀ a : Fin L, predL (succL a) = a := fun a => by
        apply Fin.ext
        dsimp only [succL, predL]
        by_cases hlast : a.val + 1 = L
        · have hm : (a.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
          rw [hm, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hm : (a.val + 1) % L = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm]
          have : a.val + 1 + L - 1 = a.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      -- For each cycle step `a`, choose one pivot coordinate `jpiv a` in block `cyc (succL a)`
      -- on which `βw (cyc a)` depends (`= 1` in `ZMod 2`).
      have hpiv_ex : ∀ a : Fin L, ∃ j : Fin (ℓ - 1), βw (cyc a) (cyc (succL a)) j = 1 := fun a => by
        obtain ⟨j, hj⟩ := of_decide_eq_true (hcyc_edge a)
        refine ⟨j, ?_⟩
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (βw (cyc a) (cyc (succL a)) j) with h0 | h1
        · exact absurd h0 hj
        · exact h1
      choose jpiv hjpiv using hpiv_ex
      -- For each cycle block `cyc b`, fix ALL `ℓ - 2` coordinates outside `{jpiv (predL b), last}`
      -- via `2`-stifling of `g (cyc b)` to force `g (cyc b) = false` (`boolToZMod2 = 0`)!
      have hstif_ex : ∀ b : Fin L, ∃ st : Fin ℓ → Bool,
          ∀ v : Fin ℓ → Bool,
            (∀ j : Fin ℓ, j ∉ ({⟨(jpiv (predL b)).val, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin ℓ)) →
              v j = st j) →
            g (cyc b) v = false := fun b => by
        refine (hg (cyc b)).2 {⟨(jpiv (predL b)).val, by omega⟩, ⟨ℓ - 1, by omega⟩} ?_ false
        exact Finset.card_le_two
      choose stif hstif using hstif_ex
      -- Define `Rest := { i : Fin n // ∀ b : Fin L, i ≠ cyc b }` of cardinality `n - L < n`.
      let CycSet : Finset (Fin n) := Finset.univ.image cyc
      have hCycCard : CycSet.card = L := by
        rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
      let Rest := { i : Fin n // i ∉ CycSet }
      have hcardR : Fintype.card Rest = n - L := by
        have h1 : Fintype.card Rest = (Finset.univ \ CycSet).card := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_sdiff.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hCycCard]
      let eR : Fin (n - L) ≃ Rest :=
        ((Fintype.equivFin Rest).trans (Equiv.cast (by rw [hcardR]))).symm
      -- For each cycle step `a`, fixing the `ℓ - 2` non-pivot coordinates of block `cyc (succL a)`
      -- leaves `jpiv a` as the UNIQUE unfixed cycle variable in `β (cyc a)`, yielding an explicit
      -- affine formula `pivVal a rR` for `r (cyc (succL a)) (jpiv a)` in terms of `rR` alone!
      let cycNonPivConst : Fin L → ZMod 2 := fun a =>
        βc (cyc a) +
        ∑ j ∈ Finset.univ.erase (jpiv a),
          βw (cyc a) (cyc (succL a)) j * boolToZMod2 (stif (succL a) ⟨j.val, by omega⟩)
      let pivExpr : Fin L → (Fin (n - L) → Fin (ℓ - 1) → Bool) → ZMod 2 := fun a rR =>
        cycNonPivConst a +
        ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1), βw (cyc a) (eR v).1 j * boolToZMod2 (rR v j)
      -- Full lifting of any `rR : Fin (n - L) → Fin (ℓ - 1) → Bool` to all `n` blocks!
      let liftR : (Fin (n - L) → Fin (ℓ - 1) → Bool) → (Fin n → Fin (ℓ - 1) → Bool) :=
        fun rR i =>
          if hi : i ∈ CycSet then
            let b : Fin L := Classical.choose (Finset.mem_image.mp hi)
            fun j => if j = jpiv (predL b) then zmod2ToBool (pivExpr (predL b) rR)
                     else stif b ⟨j.val, by omega⟩
          else rR (eR.symm ⟨i, hi⟩)
      have hliftR_cyc : ∀ (rR : Fin (n - L) → Fin (ℓ - 1) → Bool) (b : Fin L) (j : Fin (ℓ - 1)),
          liftR rR (cyc b) j =
            if j = jpiv (predL b) then zmod2ToBool (pivExpr (predL b) rR)
            else stif b ⟨j.val, by omega⟩ := by
        intro rR b j
        have hb_mem : cyc b ∈ CycSet := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
        dsimp only [liftR]
        rw [dite_eq_left_of_eq_true (eq_true hb_mem)]
        have hch : Classical.choose (Finset.mem_image.mp hb_mem) = b :=
          hcyc_inj (Classical.choose_spec (Finset.mem_image.mp hb_mem)).2
        rw [hch]
      -- Substitute `liftR rR` into the remaining `n - L` equations (`βc'`, `βw'` stay affine!).
      let g' : Fin (n - L) → (Fin ℓ → Bool) → Bool := fun u => g (eR u).1
      let α' : Fin (n - L) → (Fin (n - L) → Fin (ℓ - 1) → Bool) → Bool :=
        fun u rR => α (eR u).1 (liftR rR)
      let βc' : Fin (n - L) → ZMod 2 := fun u =>
        βc (eR u).1 +
        ∑ b : Fin L,
          (βw (eR u).1 (cyc b) (jpiv (predL b)) * cycNonPivConst (predL b) +
           ∑ j ∈ Finset.univ.erase (jpiv (predL b)),
             βw (eR u).1 (cyc b) j * boolToZMod2 (stif b ⟨j.val, by omega⟩))
      let βw' : Fin (n - L) → Fin (n - L) → Fin (ℓ - 1) → ZMod 2 := fun u v j =>
        βw (eR u).1 (eR v).1 j +
        ∑ b : Fin L, βw (eR u).1 (cyc b) (jpiv (predL b)) * βw (cyc (predL b)) (eR v).1 j
      have hL_le : L ≤ n := by rw [← hCycCard]; simpa using Finset.card_le_univ CycSet
      obtain ⟨rR, hrR⟩ := ih (n - L) (by omega) g' (fun u => hg (eR u).1) α' βc' βw'
      refine ⟨liftR rR, fun i => ?_⟩
      -- Helper splitting `∑ k : Fin n` into `CycSet` (`Fin L`) and `Rest` (`Fin (n - L)`).
      have hsplit_all : ∀ (F : Fin n → ZMod 2),
          ∑ k : Fin n, F k = (∑ b : Fin L, F (cyc b)) + ∑ v : Fin (n - L), F (eR v).1 := by
        intro F
        have hu : Finset.univ = CycSet ∪ (Finset.univ \ CycSet) :=
          (Finset.union_sdiff_of_subset (Finset.subset_univ CycSet)).symm
        have hdj : Disjoint CycSet (Finset.univ \ CycSet) := disjoint_sdiff_self_right
        conv_lhs => rw [hu]
        rw [Finset.sum_union hdj]
        congr 1
        · dsimp only [CycSet]; rw [Finset.sum_image (fun x _ y _ h => hcyc_inj h)]
        · refine Finset.sum_bij (fun k hk => eR.symm ⟨k, (Finset.mem_sdiff.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hEq => congrArg Subtype.val (eR.symm.injective hEq))
            (fun v _ => ⟨(eR v).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (eR v).2⟩, by simp⟩)
            (fun k hk => by
              have hne : k ∉ CycSet := (Finset.mem_sdiff.mp hk).2
              have : (eR (eR.symm ⟨k, hne⟩)).1 = k :=
                congrArg Subtype.val (eR.apply_symm_apply ⟨k, hne⟩)
              rw [this])
      by_cases hi : i ∈ CycSet
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        -- LHS = `0` by `2`-stifling of `g (cyc a)`!
        have hlhs : boolToZMod2 (g (cyc a) (appendLastBit hℓ (liftR rR (cyc a)) (α (cyc a) (liftR rR)))) = 0 := by
          have hg0 : g (cyc a) (appendLastBit hℓ (liftR rR (cyc a)) (α (cyc a) (liftR rR))) = false := by
            refine hstif a _ fun j hj => ?_
            have hne_piv : j ≠ ⟨(jpiv (predL a)).val, by omega⟩ := fun h => by
              rw [h] at hj; exact hj (Finset.mem_insert_self _ _)
            have hne_last : j ≠ ⟨ℓ - 1, by omega⟩ := fun h => by
              rw [h] at hj; exact hj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hlt : j.val < ℓ - 1 := by
              have := j.isLt; have hnv : j.val ≠ ℓ - 1 := fun h => hne_last (Fin.ext h); omega
            dsimp only [appendLastBit]
            rw [dite_eq_left_of_eq_true (eq_true hlt), hliftR_cyc]
            have hne' : (⟨j.val, hlt⟩ : Fin (ℓ - 1)) ≠ jpiv (predL a) := fun h =>
              hne_piv (Fin.ext (show j.val = (jpiv (predL a)).val from congrArg Fin.val h))
            simp only [hne', ↓reduceIte]
          rw [hg0]; rfl
        rw [hlhs]
        -- RHS = `0` because the ONLY cycle block with nonzero weight in `βw (cyc a)` is `cyc (succL a)`!
        rw [hsplit_all]
        have hcyc_only : ∑ b : Fin L, ∑ j : Fin (ℓ - 1),
            βw (cyc a) (cyc b) j * boolToZMod2 (liftR rR (cyc b) j) =
            ∑ j : Fin (ℓ - 1), βw (cyc a) (cyc (succL a)) j * boolToZMod2 (liftR rR (cyc (succL a)) j) := by
          refine Finset.sum_eq_single (succL a) (fun b _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : βw (cyc a) (cyc b) j = 0 := by
            by_contra hnz
            have hadj : adj (cyc a) (cyc b) = true := decide_eq_true ⟨j, hnz⟩
            exact hne (Fin.ext (hcyc_chord a b hadj))
          rw [h0, zero_mul]
        rw [hcyc_only]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (jpiv a))]
        have hpiv_term : βw (cyc a) (cyc (succL a)) (jpiv a) *
            boolToZMod2 (liftR rR (cyc (succL a)) (jpiv a)) = pivExpr a rR := by
          rw [hjpiv a, one_mul, hliftR_cyc, hpred_succ a]
          simp [boolToZMod2_zmod2ToBool]
        have herase_term : ∑ j ∈ Finset.univ.erase (jpiv a),
            βw (cyc a) (cyc (succL a)) j * boolToZMod2 (liftR rR (cyc (succL a)) j) =
            ∑ j ∈ Finset.univ.erase (jpiv a),
              βw (cyc a) (cyc (succL a)) j * boolToZMod2 (stif (succL a) ⟨j.val, by omega⟩) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ jpiv a := (Finset.mem_erase.mp hj).1
          rw [hliftR_cyc, hpred_succ a]
          simp [hne]
        have hrest_term : ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1),
            βw (cyc a) (eR v).1 j * boolToZMod2 (liftR rR (eR v).1 j) =
            ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1),
              βw (cyc a) (eR v).1 j * boolToZMod2 (rR v j) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
          have hnot : (eR v).1 ∉ CycSet := (eR v).2
          have hl : liftR rR (eR v).1 = rR v := by
            dsimp only [liftR]
            simp only [hnot, ↓reduceDIte]
            simp
          rw [hl]
        rw [hpiv_term, herase_term, hrest_term]
        dsimp only [pivExpr, cycNonPivConst]
        have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
        have hrearr :
            βc (cyc a) +
            ((βc (cyc a) + ∑ j ∈ Finset.univ.erase (jpiv a),
                βw (cyc a) (cyc (succL a)) j * boolToZMod2 (stif (succL a) ⟨j.val, by omega⟩) +
              ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1), βw (cyc a) (eR v).1 j * boolToZMod2 (rR v j)) +
              ∑ j ∈ Finset.univ.erase (jpiv a),
                βw (cyc a) (cyc (succL a)) j * boolToZMod2 (stif (succL a) ⟨j.val, by omega⟩) +
              ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1), βw (cyc a) (eR v).1 j * boolToZMod2 (rR v j)) = 0 := by
          let A1 := βc (cyc a)
          let A2 := ∑ j ∈ Finset.univ.erase (jpiv a),
            βw (cyc a) (cyc (succL a)) j * boolToZMod2 (stif (succL a) ⟨j.val, by omega⟩)
          let A3 := ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1),
            βw (cyc a) (eR v).1 j * boolToZMod2 (rR v j)
          change A1 + ((A1 + A2 + A3) + A2 + A3) = 0
          have : A1 + ((A1 + A2 + A3) + A2 + A3) = (A1 + A1) + (A2 + A2) + (A3 + A3) := by ring
          rw [this, hz2 A1, hz2 A2, hz2 A3, add_zero, add_zero]
        exact hrearr.symm
      · -- Non-cycle equation `i ∉ CycSet`: holds directly from `hrR`!
        let u : Fin (n - L) := eR.symm ⟨i, hi⟩
        have hu_eq : (eR u).1 = i := congrArg Subtype.val (eR.apply_symm_apply ⟨i, hi⟩)
        have hlr : liftR rR i = rR u := by
          dsimp only [liftR, u]; simp only [hi, ↓reduceDIte]
        have hg_eq : g i (appendLastBit hℓ (liftR rR i) (α i (liftR rR))) =
            g' u (appendLastBit hℓ (rR u) (α' u rR)) := by
          dsimp only [g', α']; rw [hu_eq, hlr]
        rw [hg_eq, hrR u, hsplit_all]
        dsimp only [βc', βw']; rw [hu_eq]
        -- Expand each cycle block `b` into pivot + non-pivot terms and collect coefficients on `rR v j`.
        have hcyc_exp : ∑ b : Fin L, ∑ j : Fin (ℓ - 1),
            βw i (cyc b) j * boolToZMod2 (liftR rR (cyc b) j) =
            (∑ b : Fin L,
              (βw i (cyc b) (jpiv (predL b)) * cycNonPivConst (predL b) +
               ∑ j ∈ Finset.univ.erase (jpiv (predL b)),
                 βw i (cyc b) j * boolToZMod2 (stif b ⟨j.val, by omega⟩))) +
            ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1),
              (∑ b : Fin L, βw i (cyc b) (jpiv (predL b)) * βw (cyc (predL b)) (eR v).1 j) *
                boolToZMod2 (rR v j) := by
          have hper_b : ∀ b : Fin L, ∑ j : Fin (ℓ - 1),
              βw i (cyc b) j * boolToZMod2 (liftR rR (cyc b) j) =
              (βw i (cyc b) (jpiv (predL b)) * cycNonPivConst (predL b) +
               ∑ j ∈ Finset.univ.erase (jpiv (predL b)),
                 βw i (cyc b) j * boolToZMod2 (stif b ⟨j.val, by omega⟩)) +
              ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1),
                βw i (cyc b) (jpiv (predL b)) * βw (cyc (predL b)) (eR v).1 j *
                  boolToZMod2 (rR v j) := fun b => by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (jpiv (predL b)))]
            have hp : boolToZMod2 (liftR rR (cyc b) (jpiv (predL b))) = pivExpr (predL b) rR := by
              rw [hliftR_cyc]; simp [boolToZMod2_zmod2ToBool]
            have he : ∑ j ∈ Finset.univ.erase (jpiv (predL b)),
                βw i (cyc b) j * boolToZMod2 (liftR rR (cyc b) j) =
                ∑ j ∈ Finset.univ.erase (jpiv (predL b)),
                  βw i (cyc b) j * boolToZMod2 (stif b ⟨j.val, by omega⟩) := by
              refine Finset.sum_congr rfl fun j hj => by
                rw [hliftR_cyc]; simp [(Finset.mem_erase.mp hj).1]
            rw [hp, he]
            dsimp only [pivExpr]
            rw [mul_add, Finset.mul_sum]
            have hmul : ∀ v : Fin (n - L),
                βw i (cyc b) (jpiv (predL b)) *
                  ∑ j : Fin (ℓ - 1), βw (cyc (predL b)) (eR v).1 j * boolToZMod2 (rR v j) =
                ∑ j : Fin (ℓ - 1),
                  βw i (cyc b) (jpiv (predL b)) * βw (cyc (predL b)) (eR v).1 j *
                    boolToZMod2 (rR v j) := fun v => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hmul]; ring
          simp_rw [hper_b, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
        have hrest_exp : ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1),
            βw i (eR v).1 j * boolToZMod2 (liftR rR (eR v).1 j) =
            ∑ v : Fin (n - L), ∑ j : Fin (ℓ - 1), βw i (eR v).1 j * boolToZMod2 (rR v j) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
          have hnot : (eR v).1 ∉ CycSet := (eR v).2
          have hl : liftR rR (eR v).1 = rR v := by
            dsimp only [liftR]
            simp only [hnot, ↓reduceDIte]; simp
          rw [hl]
        rw [hcyc_exp, hrest_exp]
        simp_rw [add_mul, Finset.sum_add_distrib]
        ring

/-- **Linearly-Described Delayer Strategy (*CCC '25* §5.2; `TR24-128` §4):**
From starting partial assignment `ρ₀` (`Dom(ρ₀) = dom₀`), Delayer earns `w` white coins while
paying at most `c` black coins: at each step, whether the next variable `x` is forced (`isForced`)
and its `𝔽₂`-affine target `(ruleConst, ruleCoeffs)` depend ONLY on the ordered set of previously
queried variables `seen` (never on their Boolean values!), and any assignment obeying all forced
affine equations along `θ` stays in the safe family `A`. -/
structure LinearlyDescribedDelayer {m : Nat} (A : PartialAssign m → Prop)
    (ρ₀ : PartialAssign m) (w c : Nat) where
  dom₀ : Finset (Fin m)
  dom₀_spec : ∀ i : Fin m, (ρ₀ i).isSome = true ↔ i ∈ dom₀
  isForced : List (Fin m) → Fin m → Bool
  ruleConst : List (Fin m) → Fin m → ZMod 2
  ruleCoeffs : List (Fin m) → Fin m → Fin m → ZMod 2
  rule_support : ∀ seen x v, ruleCoeffs seen x v ≠ 0 → v ∈ dom₀ ∨ v ∈ seen
  black_bound : ∀ θ : List (Fin m), θ.Nodup → (∀ x ∈ θ, x ∉ dom₀) → θ.length ≤ w →
      ((List.finRange θ.length).filter fun idx =>
        isForced (θ.take idx.val) (θ.get idx)).length ≤ c
  stays_in_A : ∀ (θ : List (Fin m)) (vals : F2Vec m),
      θ.Nodup → (∀ x ∈ θ, x ∉ dom₀) → θ.length ≤ w →
      (∀ i ∈ dom₀, ρ₀ i = some (vals i)) →
      (∀ idx : Fin θ.length,
        isForced (θ.take idx.val) (θ.get idx) = true →
        boolToZMod2 (vals (θ.get idx)) =
          ruleConst (θ.take idx.val) (θ.get idx) +
          ∑ v : Fin m, ruleCoeffs (θ.take idx.val) (θ.get idx) v * boolToZMod2 (vals v)) →
      A (fun i => if i ∈ dom₀ ∨ i ∈ θ then some (vals i) else none)

/-- Consistency of a base Boolean vector `vals : F2Vec m` with Delayer `D` along ordered query
list `θ`. -/
def delayerConsistent {m w c : Nat} {A : PartialAssign m → Prop} {ρ₀ : PartialAssign m}
    (D : LinearlyDescribedDelayer A ρ₀ w c) (θ : List (Fin m)) (vals : F2Vec m) : Prop :=
  (∀ i ∈ D.dom₀, ρ₀ i = some (vals i)) ∧
  ∀ idx : Fin θ.length,
    D.isForced (θ.take idx.val) (θ.get idx) = true →
    boolToZMod2 (vals (θ.get idx)) =
      D.ruleConst (θ.take idx.val) (θ.get idx) +
      ∑ v : Fin m, D.ruleCoeffs (θ.take idx.val) (θ.get idx) v * boolToZMod2 (vals v)

/-- Number of black coins (forced steps) incurred by Delayer `D` along ordered query list `θ`. -/
def delayerBlacks {m w c : Nat} {A : PartialAssign m → Prop} {ρ₀ : PartialAssign m}
    (D : LinearlyDescribedDelayer A ρ₀ w c) (θ : List (Fin m)) : Nat :=
  ((List.finRange θ.length).filter fun idx => D.isForced (θ.take idx.val) (θ.get idx)).length

/-- Number of new forced variables in suffix `Δ` appended after prefix `θ`. -/
def delayerSuffixBlacks {m w c : Nat} {A : PartialAssign m → Prop} {ρ₀ : PartialAssign m}
    (D : LinearlyDescribedDelayer A ρ₀ w c) (θ Δ : List (Fin m)) : Nat :=
  ((List.finRange Δ.length).filter fun idx =>
    D.isForced (θ ++ Δ.take idx.val) (Δ.get idx)).length

/-- Additivity of `delayerBlacks` under list concatenation `θ ++ Δ`. -/
theorem delayerBlacks_append {m w c : Nat} {A : PartialAssign m → Prop} {ρ₀ : PartialAssign m}
    (D : LinearlyDescribedDelayer A ρ₀ w c) (θ Δ : List (Fin m)) :
    delayerBlacks D (θ ++ Δ) = delayerBlacks D θ + delayerSuffixBlacks D θ Δ := by
  classical
  unfold delayerBlacks delayerSuffixBlacks
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  let S := ((List.finRange (θ ++ Δ).length).filter fun idx =>
    D.isForced ((θ ++ Δ).take idx.val) ((θ ++ Δ).get idx)).toFinset
  let S₁ := S.filter fun idx => idx.val < θ.length
  let S₂ := S.filter fun idx => ¬ (idx.val < θ.length)
  have hpart : S.card = S₁.card + S₂.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun idx => idx.val < θ.length)]
  change S.card = _
  rw [hpart]
  congr 1
  · refine Finset.card_bij
      (fun idx hidx => ⟨idx.val, (Finset.mem_filter.mp hidx).2⟩)
      (fun idx hidx => ?_)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun j hj => ?_)
    · have hS := (Finset.mem_filter.mp hidx).1
      have hlt := (Finset.mem_filter.mp hidx).2
      have hf := (List.mem_filter.mp (List.mem_toFinset.mp hS)).2
      have htake : (θ ++ Δ).take idx.val = θ.take idx.val := List.take_append_of_le_length (le_of_lt hlt)
      have hget : (θ ++ Δ).get idx = θ.get ⟨idx.val, hlt⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [htake, hget] at hf
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hf⟩)
    · have hf := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      let idx : Fin (θ ++ Δ).length := ⟨j.val, by simp; omega⟩
      have htake : (θ ++ Δ).take idx.val = θ.take j.val := List.take_append_of_le_length (le_of_lt j.isLt)
      have hget : (θ ++ Δ).get idx = θ.get j := by
        simp [idx, List.get_eq_getElem, List.getElem_append_left j.isLt]
      refine ⟨idx, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_finRange _, by rwa [htake, hget]⟩), j.isLt⟩, Fin.ext rfl⟩
  · refine Finset.card_bij
      (fun idx hidx => ⟨idx.val - θ.length, by
        have h1 := idx.isLt; simp only [List.length_append] at h1
        have h2 := (Finset.mem_filter.mp hidx).2; omega⟩)
      (fun idx hidx => ?_)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
      (fun j hj => ?_)
    · have hS := (Finset.mem_filter.mp hidx).1
      have hge : θ.length ≤ idx.val := not_lt.mp (Finset.mem_filter.mp hidx).2
      have hf := (List.mem_filter.mp (List.mem_toFinset.mp hS)).2
      have htake : (θ ++ Δ).take idx.val = θ ++ Δ.take (idx.val - θ.length) := by
        rw [List.take_append, List.take_of_length_le hge]
      have hget : (θ ++ Δ).get idx = Δ.get ⟨idx.val - θ.length, by
          have := idx.isLt; simp only [List.length_append] at this; omega⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hge]
      rw [htake, hget] at hf
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hf⟩)
    · have hf := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      let idx : Fin (θ ++ Δ).length := ⟨θ.length + j.val, by simp⟩
      have hge : θ.length ≤ idx.val := by dsimp [idx]; omega
      have htake : (θ ++ Δ).take idx.val = θ ++ Δ.take j.val := by
        rw [List.take_append, List.take_of_length_le hge]
        simp [idx]
      have hget : (θ ++ Δ).get idx = Δ.get j := by
        simp [idx, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
      refine ⟨idx, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_finRange _, by rwa [htake, hget]⟩), by dsimp [idx]; omega⟩,
        Fin.ext (by dsimp [idx]; omega)⟩

/-- Topological elimination of forced variables inside suffix `Δ`: transforms sequential forced
affine rules along `θ ++ Δ` into equivalent affine rules supported strictly outside the forced
variables of `Δ` (justifying `TR24-128` §4.4 w.l.o.g. unforced-dependence assumption). -/
private theorem eliminate_forced_in_suffix {m w c : Nat} {A : PartialAssign m → Prop}
    {ρ₀ : PartialAssign m} (D : LinearlyDescribedDelayer A ρ₀ w c)
    (θ Δ : List (Fin m)) (hnd : (θ ++ Δ).Nodup) (hdisj : ∀ x ∈ θ ++ Δ, x ∉ D.dom₀) :
    let ForcedIdx : Finset (Fin Δ.length) :=
      Finset.univ.filter fun idx => D.isForced (θ ++ Δ.take idx.val) (Δ.get idx) = true
    let ForcedVars : Finset (Fin m) := ForcedIdx.image fun idx => Δ.get idx
    ∃ (c' : Fin Δ.length → ZMod 2) (w' : Fin Δ.length → Fin m → ZMod 2),
      (∀ idx ∈ ForcedIdx, ∀ v : Fin m, w' idx v ≠ 0 → v ∉ ForcedVars) ∧
      (∀ idx ∈ ForcedIdx, ∀ v : Fin m, w' idx v ≠ 0 → v ∈ D.dom₀ ∨ v ∈ θ ∨ v ∈ Δ) ∧
      (∀ vals : F2Vec m,
        delayerConsistent D θ vals →
        ((∀ idx ∈ ForcedIdx,
            boolToZMod2 (vals (Δ.get idx)) =
              c' idx + ∑ v : Fin m, w' idx v * boolToZMod2 (vals v)) ↔
          delayerConsistent D (θ ++ Δ) vals)) := by
  classical
  intro ForcedIdx ForcedVars
  have hΔ_nd : Δ.Nodup := (List.nodup_append.mp hnd).2.1
  have hθΔ_disj : ∀ x ∈ θ, x ∉ Δ := fun x hx hΔ => (List.nodup_append.mp hnd).2.2 x hx x hΔ rfl
  -- Construct `(c' k, w' k)` by strong recursion on `k < Δ.length`.
  have hbuild : ∀ (t : Nat) (ht : t ≤ Δ.length),
      ∃ (c' : Fin t → ZMod 2) (w' : Fin t → Fin m → ZMod 2),
        (∀ idx : Fin t, D.isForced (θ ++ Δ.take idx.val) (Δ.get ⟨idx.val, by omega⟩) = true →
          ∀ v : Fin m, w' idx v ≠ 0 → v ∉ ForcedVars) ∧
        (∀ idx : Fin t, D.isForced (θ ++ Δ.take idx.val) (Δ.get ⟨idx.val, by omega⟩) = true →
          ∀ v : Fin m, w' idx v ≠ 0 → v ∈ D.dom₀ ∨ v ∈ θ ∨ v ∈ Δ) ∧
        (∀ (vals : F2Vec m),
          (∀ idx : Fin t,
            D.isForced (θ ++ Δ.take idx.val) (Δ.get ⟨idx.val, by omega⟩) = true →
            boolToZMod2 (vals (Δ.get ⟨idx.val, by omega⟩)) =
              c' idx + ∑ v : Fin m, w' idx v * boolToZMod2 (vals v)) ↔
          (∀ idx : Fin t,
            D.isForced (θ ++ Δ.take idx.val) (Δ.get ⟨idx.val, by omega⟩) = true →
            boolToZMod2 (vals (Δ.get ⟨idx.val, by omega⟩)) =
              D.ruleConst (θ ++ Δ.take idx.val) (Δ.get ⟨idx.val, by omega⟩) +
              ∑ v : Fin m, D.ruleCoeffs (θ ++ Δ.take idx.val) (Δ.get ⟨idx.val, by omega⟩) v *
                boolToZMod2 (vals v))) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun _ => ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩⟩
    | succ t ih =>
        intro ht
        obtain ⟨cP, wP, hP_nf, hP_sup, hP_iff⟩ := ih (by omega)
        let curIdx : Fin Δ.length := ⟨t, ht⟩
        let seenCur := θ ++ Δ.take t
        let xCur := Δ.get curIdx
        let origC := D.ruleConst seenCur xCur
        let origW := D.ruleCoeffs seenCur xCur
        -- Identify earlier forced indices `< t` and substitute their already-eliminated expressions.
        let prevForced : Finset (Fin t) :=
          Finset.univ.filter fun j => D.isForced (θ ++ Δ.take j.val) (Δ.get ⟨j.val, by omega⟩) = true
        let newC : ZMod 2 := origC + ∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) * cP j
        let newW : Fin m → ZMod 2 := fun v =>
          (if v ∈ ForcedVars then 0 else origW v) +
          ∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) * wP j v
        let cNext : Fin (t + 1) → ZMod 2 := fun i =>
          if h : i.val < t then cP ⟨i.val, h⟩ else newC
        let wNext : Fin (t + 1) → Fin m → ZMod 2 := fun i =>
          if h : i.val < t then wP ⟨i.val, h⟩ else newW
        have hnew_nf : ∀ v : Fin m, newW v ≠ 0 → v ∉ ForcedVars := by
          intro v hne hvF
          apply hne
          dsimp only [newW]
          simp only [hvF, ↓reduceIte, zero_add]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjf := (Finset.mem_filter.mp hj).2
          have hw0 : wP j v = 0 := by
            by_contra hnz; exact hP_nf j hjf v hnz hvF
          rw [hw0, mul_zero]
        have hnew_sup : ∀ v : Fin m, newW v ≠ 0 → v ∈ D.dom₀ ∨ v ∈ θ ∨ v ∈ Δ := by
          intro v hne
          by_contra hnot
          apply hne
          dsimp only [newW]
          have h1 : origW v = 0 := by
            by_contra hnz
            rcases D.rule_support seenCur xCur v hnz with hd | hs
            · exact hnot (Or.inl hd)
            · rcases List.mem_append.mp hs with hθ | hΔt
              · exact hnot (Or.inr (Or.inl hθ))
              · exact hnot (Or.inr (Or.inr (List.mem_of_mem_take hΔt)))
          have h2 : ∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) * wP j v = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hw0 : wP j v = 0 := by
              by_contra hnz; exact hnot (hP_sup j (Finset.mem_filter.mp hj).2 v hnz)
            rw [hw0, mul_zero]
          rw [h1, h2]; simp
        -- Key algebraic identity: whenever `vals` satisfies the first `t` eliminated rules,
        -- `newC + ∑ v, newW v * vals v = origC + ∑ v, origW v * vals v`!
        have hnew_eq : ∀ vals : F2Vec m,
            (∀ j : Fin t, D.isForced (θ ++ Δ.take j.val) (Δ.get ⟨j.val, by omega⟩) = true →
              boolToZMod2 (vals (Δ.get ⟨j.val, by omega⟩)) =
                cP j + ∑ v : Fin m, wP j v * boolToZMod2 (vals v)) →
            newC + ∑ v : Fin m, newW v * boolToZMod2 (vals v) =
              origC + ∑ v : Fin m, origW v * boolToZMod2 (vals v) := by
          intro vals hvals
          -- Split `∑ v, origW v * vals v` into `v ∉ ForcedVars` and `v ∈ ForcedVars`.
          have hsplit : ∑ v : Fin m, origW v * boolToZMod2 (vals v) =
              (∑ v : Fin m, (if v ∈ ForcedVars then 0 else origW v) * boolToZMod2 (vals v)) +
              ∑ v ∈ ForcedVars, origW v * boolToZMod2 (vals v) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ ForcedVars)]
            have hA : ∑ v ∈ Finset.univ.filter (fun v => v ∈ ForcedVars),
                origW v * boolToZMod2 (vals v) = ∑ v ∈ ForcedVars, origW v * boolToZMod2 (vals v) := by
              congr 1; ext v; simp
            have hB : ∑ v : Fin m, (if v ∈ ForcedVars then 0 else origW v) * boolToZMod2 (vals v) =
                ∑ v ∈ Finset.univ.filter (fun v => v ∉ ForcedVars), origW v * boolToZMod2 (vals v) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ ForcedVars <;> simp [hv]
            rw [hA, hB, add_comm]
          -- On `ForcedVars`, `origW v = 0` unless `v = Δ.get j` for some `j ∈ prevForced`!
          have hfv_eq : ∑ v ∈ ForcedVars, origW v * boolToZMod2 (vals v) =
              ∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) *
                boolToZMod2 (vals (Δ.get ⟨j.val, by omega⟩)) := by
            let PFImg : Finset (Fin m) := prevForced.image fun j => Δ.get ⟨j.val, by omega⟩
            have hsub_pf : PFImg ⊆ ForcedVars := by
              intro v hv
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
              refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            have hsum_sub : ∑ v ∈ ForcedVars, origW v * boolToZMod2 (vals v) =
                ∑ v ∈ PFImg, origW v * boolToZMod2 (vals v) := by
              symm
              refine Finset.sum_subset hsub_pf fun v hvF hvNot => ?_
              have h0 : origW v = 0 := by
                by_contra hnz
                obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hvF
                have hidx_f := (Finset.mem_filter.mp hidx).2
                rcases D.rule_support seenCur xCur (Δ.get idx) hnz with hd | hs
                · exact hdisj (Δ.get idx) (List.mem_append_right _ (List.get_mem _ _)) hd
                · rcases List.mem_append.mp hs with hθ | hΔt
                  · exact hθΔ_disj (Δ.get idx) hθ (List.get_mem _ _)
                  · -- `Δ.get idx ∈ Δ.take t` forces `idx.val < t` since `Δ.Nodup`!
                    obtain ⟨j', hj'lt, hj'eq⟩ := List.getElem_of_mem hΔt
                    rw [List.length_take] at hj'lt
                    have hj't : j' < t := lt_of_lt_of_le hj'lt (Nat.min_le_left _ _)
                    have hj'Δ : j' < Δ.length := by omega
                    rw [List.getElem_take] at hj'eq
                    have hidx_eq : idx = ⟨j', hj'Δ⟩ :=
                      (List.nodup_iff_injective_get.mp hΔ_nd) (by simpa [List.get_eq_getElem] using hj'eq.symm)
                    have hlt_t : idx.val < t := by rw [hidx_eq]; exact hj't
                    apply hvNot
                    exact Finset.mem_image.mpr ⟨⟨idx.val, hlt_t⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_f⟩, rfl⟩
              rw [h0, zero_mul]
            rw [hsum_sub, Finset.sum_image]
            intro j₁ _ j₂ _ hEq
            have := (List.nodup_iff_injective_get.mp hΔ_nd) hEq
            exact Fin.ext (Fin.mk.inj this)
          rw [hsplit, hfv_eq]
          have hsub_vals : ∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) *
              boolToZMod2 (vals (Δ.get ⟨j.val, by omega⟩)) =
              (∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) * cP j) +
              ∑ v : Fin m, (∑ j ∈ prevForced, origW (Δ.get ⟨j.val, by omega⟩) * wP j v) *
                boolToZMod2 (vals v) := by
            have h1 : ∀ j ∈ prevForced,
                origW (Δ.get ⟨j.val, by omega⟩) * boolToZMod2 (vals (Δ.get ⟨j.val, by omega⟩)) =
                origW (Δ.get ⟨j.val, by omega⟩) * cP j +
                ∑ v : Fin m, origW (Δ.get ⟨j.val, by omega⟩) * wP j v * boolToZMod2 (vals v) := fun j hj => by
              rw [hvals j (Finset.mem_filter.mp hj).2, mul_add, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun v _ => by ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
          rw [hsub_vals]
          dsimp only [newC, newW]
          simp_rw [add_mul, Finset.sum_add_distrib]
          ring
        refine ⟨cNext, wNext, ?_, ?_, ?_⟩
        · intro idx hidx v hv
          dsimp only [wNext] at hv
          by_cases hlt : idx.val < t
          · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hv
            exact hP_nf ⟨idx.val, hlt⟩ hidx v hv
          · rw [dite_eq_right_iff.mpr fun h => absurd h hlt] at hv
            exact hnew_nf v hv
        · intro idx hidx v hv
          dsimp only [wNext] at hv
          by_cases hlt : idx.val < t
          · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hv
            exact hP_sup ⟨idx.val, hlt⟩ hidx v hv
          · rw [dite_eq_right_iff.mpr fun h => absurd h hlt] at hv
            exact hnew_sup v hv
        · intro vals
          constructor
          · intro hL idx hidx
            have hprev_L : ∀ j : Fin t,
                D.isForced (θ ++ Δ.take j.val) (Δ.get ⟨j.val, by omega⟩) = true →
                boolToZMod2 (vals (Δ.get ⟨j.val, by omega⟩)) =
                  cP j + ∑ v : Fin m, wP j v * boolToZMod2 (vals v) := fun j hj => by
              have := hL ⟨j.val, by omega⟩ hj
              dsimp only [cNext, wNext] at this
              rwa [dite_eq_left_of_eq_true (eq_true j.isLt),
                dite_eq_left_of_eq_true (eq_true j.isLt)] at this
            by_cases hlt : idx.val < t
            · exact (hP_iff vals).mp hprev_L ⟨idx.val, hlt⟩ hidx
            · have hit : idx.val = t := by omega
              have hcur := hL idx hidx
              dsimp only [cNext, wNext] at hcur
              rw [dite_eq_right_iff.mpr fun h => absurd h hlt,
                dite_eq_right_iff.mpr fun h => absurd h hlt, hnew_eq vals hprev_L] at hcur
              have hidx_eq : (⟨idx.val, by omega⟩ : Fin Δ.length) = curIdx := Fin.ext hit
              simpa [curIdx, seenCur, xCur, origC, origW, hit] using hcur
          · intro hR idx hidx
            have hprev_R : ∀ j : Fin t,
                D.isForced (θ ++ Δ.take j.val) (Δ.get ⟨j.val, by omega⟩) = true →
                boolToZMod2 (vals (Δ.get ⟨j.val, by omega⟩)) =
                  D.ruleConst (θ ++ Δ.take j.val) (Δ.get ⟨j.val, by omega⟩) +
                  ∑ v : Fin m, D.ruleCoeffs (θ ++ Δ.take j.val) (Δ.get ⟨j.val, by omega⟩) v *
                    boolToZMod2 (vals v) := fun j hj => hR ⟨j.val, by omega⟩ hj
            have hprev_L := (hP_iff vals).mpr hprev_R
            by_cases hlt : idx.val < t
            · dsimp only [cNext, wNext]
              rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
              exact hprev_L ⟨idx.val, hlt⟩ hidx
            · have hit : idx.val = t := by omega
              dsimp only [cNext, wNext]
              rw [dite_eq_right_iff.mpr fun h => absurd h hlt,
                dite_eq_right_iff.mpr fun h => absurd h hlt, hnew_eq vals hprev_L]
              have hcur := hR idx hidx
              simpa [curIdx, seenCur, xCur, origC, origW, hit] using hcur
  obtain ⟨c', w', hnf, hsup, hiff⟩ := hbuild Δ.length (le_refl _)
  refine ⟨c', w', fun idx hidx => hnf idx (Finset.mem_filter.mp hidx).2,
    fun idx hidx => hsup idx (Finset.mem_filter.mp hidx).2, fun vals hθ => ?_⟩
  constructor
  · intro hΔ
    refine ⟨hθ.1, fun idx hidx => ?_⟩
    by_cases hlt : idx.val < θ.length
    · have htake : (θ ++ Δ).take idx.val = θ.take idx.val := List.take_append_of_le_length (le_of_lt hlt)
      have hget : (θ ++ Δ).get idx = θ.get ⟨idx.val, hlt⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [htake, hget] at hidx ⊢
      exact hθ.2 ⟨idx.val, hlt⟩ hidx
    · have hge : θ.length ≤ idx.val := not_lt.mp hlt
      let j : Fin Δ.length := ⟨idx.val - θ.length, by
        have := idx.isLt; simp only [List.length_append] at this; omega⟩
      have htake : (θ ++ Δ).take idx.val = θ ++ Δ.take j.val := by
        rw [List.take_append, List.take_of_length_le hge]
      have hget : (θ ++ Δ).get idx = Δ.get j := by
        simp [j, List.get_eq_getElem, List.getElem_append_right hge]
      rw [htake, hget] at hidx ⊢
      exact (hiff vals).mp (fun k hk => hΔ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)) j hidx
  · intro hcons idx hidx
    have hidx_f := (Finset.mem_filter.mp hidx).2
    refine (hiff vals).mpr (fun j hj => ?_) idx hidx_f
    let k : Fin (θ ++ Δ).length := ⟨θ.length + j.val, by simp⟩
    have htake : (θ ++ Δ).take k.val = θ ++ Δ.take j.val := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
      simp [k]
    have hget : (θ ++ Δ).get k = Δ.get j := by
      simp [k, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
    have := hcons.2 k (by rwa [htake, hget])
    rw [htake, hget] at this; exact this

/-- Any univariate Boolean function `f : Bool → Bool` is `𝔽₂`-affine over `ZMod 2`. -/
theorem bool_fun_is_affine_zmod2 (f : Bool → Bool) (b : Bool) :
    boolToZMod2 (f b) =
      boolToZMod2 (f false) + (boolToZMod2 (f false) + boolToZMod2 (f true)) * boolToZMod2 b := by
  cases b <;> cases h0 : f false <;> cases h1 : f true <;> decide

/-- Permuting coordinate `p : Fin ℓ` of a `2`-stifling gadget to the final slot `ℓ - 1` preserves
`IsTwoStifling`. -/
def swapToLast {ℓ : Nat} (hℓ : 1 < ℓ) (p : Fin ℓ) : Fin ℓ ≃ Fin ℓ :=
  Equiv.swap p ⟨ℓ - 1, by omega⟩

/-- Permuting inputs of a `2`-stifling gadget preserves `IsTwoStifling`. -/
theorem isTwoStifling_comp_equiv {ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}
    (hg : IsTwoStifling g) (e : Fin ℓ ≃ Fin ℓ) :
    IsTwoStifling (fun b => g (b ∘ e)) := by
  refine ⟨hg.1, fun A hA c => ?_⟩
  obtain ⟨a, ha⟩ := hg.2 (A.image e.symm) ((Finset.card_image_le).trans hA) c
  refine ⟨a ∘ e.symm, fun b hb => ha (b ∘ e) fun j hj => ?_⟩
  have hnot : e j ∉ A := fun hm => hj (Finset.mem_image.mpr ⟨e j, hm, e.symm_apply_apply j⟩)
  simpa using hb (e j) hnot

/-- **Inline `TR24-128` Lemma 4.4 (`tr24_lemma44_step_survival`):**
For any `2`-stifling gadget `g`, linearly-described Delayer `D`, linear system `F` whose plain
closure `C = plainClosure (linSysSpan F)` equals `D.dom₀ ∪ θ`, and `Nodup` extension `Δ` disjoint
from `C`, letting `k = delayerSuffixBlacks D θ Δ`, the survival fraction of Delayer-consistent
solutions of `F` when advancing from `θ` to `θ ++ Δ` is at least `2 ^ (- (ℓ - 1) * k)`:
`T.card ≤ 2 ^ ((ℓ - 1) * k) * T'.card`. -/
theorem tr24_lemma44_step_survival {m ℓ w c : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsTwoStifling g)
    {A : PartialAssign m → Prop} {ρ₀ : PartialAssign m}
    (D : LinearlyDescribedDelayer A ρ₀ w c)
    (F : List (LinLit (m * ℓ)))
    (θ Δ : List (Fin m))
    (hnd : (θ ++ Δ).Nodup)
    (hdisj : ∀ x ∈ θ ++ Δ, x ∉ D.dom₀)
    (hC_eq : ∀ i : Fin m, i ∈ plainClosure (linSysSpan F) ↔ i ∈ D.dom₀ ∨ i ∈ θ) :
    let T : Finset (F2Vec (m * ℓ)) := by
      classical
      exact Finset.univ.filter fun τ => linSysSat F τ ∧ delayerConsistent D θ (projGadget g τ)
    let T' : Finset (F2Vec (m * ℓ)) := by
      classical
      exact Finset.univ.filter fun τ => linSysSat F τ ∧ delayerConsistent D (θ ++ Δ) (projGadget g τ)
    T.card ≤ 2 ^ ((ℓ - 1) * delayerSuffixBlacks D θ Δ) * T'.card := by
  classical
  intro T T'
  have hℓ : 1 < ℓ := hg.1
  let C := plainClosure (linSysSpan F)
  -- First prove the fiberwise bound on every `solSet F σ` for `σ ∈ T`.
  have hfiber : ∀ σ ∈ T,
      (solSet F σ).card ≤
        2 ^ ((ℓ - 1) * delayerSuffixBlacks D θ Δ) *
          ((solSet F σ).filter fun τ => delayerConsistent D (θ ++ Δ) (projGadget g τ)).card := by
    intro σ hσT
    have hσ_sat : linSysSat F σ := (Finset.mem_filter.mp hσT).2.1
    have hσ_cons : delayerConsistent D θ (projGadget g σ) := (Finset.mem_filter.mp hσT).2.2
    obtain ⟨Ap, piv, pivotLin, hdisjA, _, hsolve, huniq⟩ :=
      safeSystem_affine_parameterization F hσ_sat C (plainClosure_safe (linSysSpan F))
    let FreeCoord := { x : Fin (m * ℓ) // blockOfVar x ∉ C ∧ ∀ i : Ap, x ≠ blockVar m ℓ i.1 (piv i) }
    -- Cardinality of `solSet F σ` equals `2 ^ Fintype.card FreeCoord`.
    have hsol_card : (solSet F σ).card = 2 ^ Fintype.card FreeCoord := by
      have hcf : Fintype.card (FreeCoord → ZMod 2) = 2 ^ Fintype.card FreeCoord := by
        rw [Fintype.card_fun, ZMod.card]
      rw [← hcf, ← Finset.card_univ]
      refine Finset.card_bij (fun τ _ => fun y : FreeCoord => f2VecToZMod2 τ y.1)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro τ₁ h1 τ₂ h2 hEq
        have h1' := (mem_solSet_iff F σ τ₁).mp h1
        have h2' := (mem_solSet_iff F σ τ₂).mp h2
        funext x
        by_cases hxC : blockOfVar x ∈ C
        · exact (h1'.2 x hxC).trans (h2'.2 x hxC).symm
        · by_cases hxA : ∃ i : Ap, x = blockVar m ℓ i.1 (piv i)
          · obtain ⟨i, rfl⟩ := hxA
            have hp1 := huniq τ₁ h1'.1 h1'.2 i
            have hp2 := huniq τ₂ h2'.1 h2'.2 i
            have hf : (fun y : FreeCoord => f2VecToZMod2 τ₁ y.1 + boolToZMod2 (σ y.1)) =
                (fun y : FreeCoord => f2VecToZMod2 τ₂ y.1 + boolToZMod2 (σ y.1)) :=
              funext fun y => by rw [congrFun hEq y]
            rw [hf] at hp1
            have := congrArg zmod2ToBool (hp1.trans hp2.symm)
            dsimp only [f2VecToZMod2] at this
            rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at this
          · let y : FreeCoord := ⟨x, hxC, fun i hi => hxA ⟨i, hi⟩⟩
            have := congrArg zmod2ToBool (congrFun hEq y)
            dsimp only [f2VecToZMod2] at this
            rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at this
      · intro v _
        obtain ⟨τ, hτ_sat, hτ_C, hτ_free⟩ := hsolve v
        exact ⟨τ, (mem_solSet_iff F σ τ).mpr ⟨hτ_sat, hτ_C⟩, funext hτ_free⟩
    -- Obtain eliminated affine rules for forced indices of `Δ`.
    let ForcedIdx : Finset (Fin Δ.length) :=
      Finset.univ.filter fun idx => D.isForced (θ ++ Δ.take idx.val) (Δ.get idx) = true
    let K : Finset (Fin m) := ForcedIdx.image fun idx => Δ.get idx
    have hΔ_nd : Δ.Nodup := (List.nodup_append.mp hnd).2.1
    have hK_card : K.card = delayerSuffixBlacks D θ Δ := by
      dsimp only [K, ForcedIdx, delayerSuffixBlacks]
      rw [Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hΔ_nd)]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext idx; simp
    have hK_disj_C : Disjoint K C := by
      rw [Finset.disjoint_left]
      intro i hiK hiC
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hiK
      rcases (hC_eq (Δ.get idx)).mp hiC with hd | hθm
      · exact hdisj (Δ.get idx) (List.mem_append_right _ (List.get_mem _ _)) hd
      · exact (List.nodup_append.mp hnd).2.2 (Δ.get idx) hθm (Δ.get idx) (List.get_mem _ _) rfl
    obtain ⟨c', w', hnf, hsup, hiff_elim⟩ := eliminate_forced_in_suffix D θ Δ hnd hdisj
    -- For each `i ∈ K`, pick its eliminated "last" coordinate: its pivot if `i ∈ Ap`, else `0`.
    let lastCoord : Fin m → Fin ℓ := fun i =>
      if hi : i ∈ Ap then piv ⟨i, hi⟩ else ⟨0, by omega⟩
    let isUnfixedK : FreeCoord → Prop := fun y =>
      blockOfVar y.1 ∈ K ∧ coordOfVar y.1 ≠ lastCoord (blockOfVar y.1)
    let UnfixedK := { y : FreeCoord // isUnfixedK y }
    let FixedRest := { y : FreeCoord // ¬ isUnfixedK y }
    -- Count `Fintype.card UnfixedK = (ℓ - 1) * K.card` and `FixedRest + UnfixedK = FreeCoord`.
    let eK : Fin K.card ≃ K := ((Fintype.equivFin K).trans (Equiv.cast (by simp))).symm
    have hcard_unfixed : Fintype.card UnfixedK = (ℓ - 1) * K.card := by
      have hcard_prod : Fintype.card (Fin K.card × Fin (ℓ - 1)) = (ℓ - 1) * K.card := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
      rw [← hcard_prod, ← Finset.card_univ, ← Finset.card_univ]
      symm
      refine Finset.card_bij
        (fun (p : Fin K.card × Fin (ℓ - 1)) _ =>
          let i := (eK p.1).1
          let j : Fin ℓ := swapToLast hℓ (lastCoord i) ⟨p.2.val, by omega⟩
          have hj_ne : j ≠ lastCoord i := by
            intro hEq
            have := (swapToLast hℓ (lastCoord i)).injective
              (hEq.trans (Equiv.swap_apply_right (lastCoord i) ⟨ℓ - 1, by omega⟩).symm)
            have hval := congrArg Fin.val this
            dsimp at hval; omega
          have hiC : i ∉ C := Finset.disjoint_left.mp hK_disj_C (eK p.1).2
          have hnot_piv : ∀ a : Ap, blockVar m ℓ i j ≠ blockVar m ℓ a.1 (piv a) := by
            intro a ha
            obtain ⟨hia, hja⟩ := blockVar_injective ha
            have hiA : i ∈ Ap := hia ▸ a.2
            have ha_eq : a = ⟨i, hiA⟩ := Subtype.ext hia.symm
            have hlc : lastCoord i = piv ⟨i, hiA⟩ := by
              dsimp only [lastCoord]; rw [dite_eq_left_of_eq_true (eq_true hiA)]
            exact hj_ne (hja.trans (by rw [ha_eq, hlc]))
          ⟨⟨blockVar m ℓ i j, by rwa [blockOfVar_blockVar], hnot_piv⟩,
            by dsimp only [isUnfixedK]; rw [blockOfVar_blockVar, coordOfVar_blockVar]; exact ⟨(eK p.1).2, hj_ne⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ _ p₂ _ hEq
        have hbx : blockVar m ℓ (eK p₁.1).1 (swapToLast hℓ (lastCoord (eK p₁.1).1) ⟨p₁.2.val, by omega⟩) =
            blockVar m ℓ (eK p₂.1).1 (swapToLast hℓ (lastCoord (eK p₂.1).1) ⟨p₂.2.val, by omega⟩) :=
          congrArg (fun u : UnfixedK => u.1.1) hEq
        obtain ⟨hi_eq, hj_eq⟩ := blockVar_injective hbx
        have hp1 : p₁.1 = p₂.1 := eK.injective (Subtype.ext hi_eq)
        have hj_eq' : swapToLast hℓ (lastCoord (eK p₁.1).1) ⟨p₁.2.val, by omega⟩ =
            swapToLast hℓ (lastCoord (eK p₁.1).1) ⟨p₂.2.val, by omega⟩ := by
          rw [← hp1] at hj_eq; exact hj_eq
        have hj_fin := (swapToLast hℓ (lastCoord (eK p₁.1).1)).injective hj_eq'
        exact Prod.ext hp1 (Fin.ext (Fin.mk.inj hj_fin))
      · intro u _
        let i := blockOfVar u.1.1
        let j := coordOfVar u.1.1
        have hiK : i ∈ K := u.2.1
        have hj_ne : j ≠ lastCoord i := u.2.2
        let j' : Fin ℓ := (swapToLast hℓ (lastCoord i)).symm j
        have hj'_lt : j'.val < ℓ - 1 := by
          have hne_last : j' ≠ ⟨ℓ - 1, by omega⟩ := fun h => by
            have := congrArg (swapToLast hℓ (lastCoord i)) h
            rw [Equiv.apply_symm_apply] at this
            exact hj_ne (this.trans (Equiv.swap_apply_right _ _))
          have := j'.isLt; have hnv : j'.val ≠ ℓ - 1 := fun h => hne_last (Fin.ext h); omega
        refine ⟨(eK.symm ⟨i, hiK⟩, ⟨j'.val, hj'_lt⟩), Finset.mem_univ _, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hek : (eK (eK.symm ⟨i, hiK⟩)).1 = i := congrArg Subtype.val (eK.apply_symm_apply _)
        have hswap : swapToLast hℓ (lastCoord i) ⟨j'.val, by omega⟩ = j := by
          have : (⟨j'.val, by omega⟩ : Fin ℓ) = j' := Fin.ext rfl
          rw [this]; exact Equiv.apply_symm_apply _ _
        simp only [hek, hswap]
        exact blockVar_blockOfVar_coordOfVar u.1.1
    have hcard_split : Fintype.card FixedRest + Fintype.card UnfixedK = Fintype.card FreeCoord := by
      have h1 : Fintype.card FixedRest = (Finset.univ.filter fun y : FreeCoord => ¬ isUnfixedK y).card := by
        rw [Fintype.card_subtype]
      have h2 : Fintype.card UnfixedK = (Finset.univ.filter fun y : FreeCoord => isUnfixedK y).card := by
        rw [Fintype.card_subtype]
      rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    -- **Main fiber injection:** every `vRest : FixedRest → ZMod 2` extends to a `τ ∈ solSet F σ`
    -- satisfying `delayerConsistent D (θ ++ Δ) (projGadget g τ)` via `tr24_lemma47`!
    have hext : ∀ vRest : FixedRest → ZMod 2,
        ∃ τ ∈ (solSet F σ).filter (fun τ => delayerConsistent D (θ ++ Δ) (projGadget g τ)),
          ∀ y : FixedRest, f2VecToZMod2 τ y.1.1 = vRest y := by
      intro vRest
      -- Map any `r : Fin K.card → Fin (ℓ - 1) → Bool` into `vOf r : FreeCoord → ZMod 2`.
      let vOf : (Fin K.card → Fin (ℓ - 1) → Bool) → (FreeCoord → ZMod 2) := fun r y =>
        if hy : isUnfixedK y then
          let b : Fin K.card := eK.symm ⟨blockOfVar y.1, hy.1⟩
          let j' : Fin ℓ := (swapToLast hℓ (lastCoord (blockOfVar y.1))).symm (coordOfVar y.1)
          have hj'_lt : j'.val < ℓ - 1 := by
            have hne_last : j' ≠ ⟨ℓ - 1, by omega⟩ := fun h => by
              have := congrArg (swapToLast hℓ (lastCoord (blockOfVar y.1))) h
              rw [Equiv.apply_symm_apply] at this
              exact hy.2 (this.trans (Equiv.swap_apply_right _ _))
            have := j'.isLt; have hnv : j'.val ≠ ℓ - 1 := fun h => hne_last (Fin.ext h); omega
          boolToZMod2 (r b ⟨j'.val, hj'_lt⟩)
        else vRest ⟨y, hy⟩
      -- Decompose `pivotLin (fun y => vOf r y + σ y) a` as an explicit affine function of `r`!
      -- First express `vOf r y` as a base part `vBase y` plus a linear combination of `r b j`.
      let coordOfKJ : Fin K.card → Fin (ℓ - 1) → FreeCoord := fun b j =>
        let i := (eK b).1
        let c0 : Fin ℓ := swapToLast hℓ (lastCoord i) ⟨j.val, by omega⟩
        have hc0_ne : c0 ≠ lastCoord i := by
          intro hEq
          have := (swapToLast hℓ (lastCoord i)).injective
            (hEq.trans (Equiv.swap_apply_right (lastCoord i) ⟨ℓ - 1, by omega⟩).symm)
          have := congrArg Fin.val this; dsimp at this; omega
        have hiC : i ∉ C := Finset.disjoint_left.mp hK_disj_C (eK b).2
        have hnot_piv : ∀ a : Ap, blockVar m ℓ i c0 ≠ blockVar m ℓ a.1 (piv a) := by
          intro a ha
          obtain ⟨hia, hja⟩ := blockVar_injective ha
          have hiA : i ∈ Ap := hia ▸ a.2
          have ha_eq : a = ⟨i, hiA⟩ := Subtype.ext hia.symm
          have hlc : lastCoord i = piv ⟨i, hiA⟩ := by
            dsimp only [lastCoord]; rw [dite_eq_left_of_eq_true (eq_true hiA)]
          exact hc0_ne (hja.trans (by rw [ha_eq, hlc]))
        ⟨blockVar m ℓ i c0, by rwa [blockOfVar_blockVar], hnot_piv⟩
      let baseFree : FreeCoord → ZMod 2 := fun y =>
        (if hy : isUnfixedK y then 0 else vRest ⟨y, hy⟩) + boolToZMod2 (σ y.1)
      have hvOf_decomp : ∀ r : Fin K.card → Fin (ℓ - 1) → Bool,
          (fun y : FreeCoord => vOf r y + boolToZMod2 (σ y.1)) =
            baseFree +
            ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1),
              boolToZMod2 (r b j) • (fun y : FreeCoord => if y = coordOfKJ b j then 1 else 0) := by
        intro r; ext y
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        by_cases hy : isUnfixedK y
        · dsimp only [vOf, baseFree]
          rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hy), zero_add]
          let b0 : Fin K.card := eK.symm ⟨blockOfVar y.1, hy.1⟩
          let j'0 : Fin ℓ := (swapToLast hℓ (lastCoord (blockOfVar y.1))).symm (coordOfVar y.1)
          have hj0_lt : j'0.val < ℓ - 1 := by
            have hne_last : j'0 ≠ ⟨ℓ - 1, by omega⟩ := fun h => by
              have := congrArg (swapToLast hℓ (lastCoord (blockOfVar y.1))) h
              rw [Equiv.apply_symm_apply] at this
              exact hy.2 (this.trans (Equiv.swap_apply_right _ _))
            have := j'0.isLt; have hnv : j'0.val ≠ ℓ - 1 := fun h => hne_last (Fin.ext h); omega
          let j0 : Fin (ℓ - 1) := ⟨j'0.val, hj0_lt⟩
          have hy_eq : y = coordOfKJ b0 j0 := by
            apply Subtype.ext
            dsimp only [coordOfKJ, b0, j0]
            have hek : (eK (eK.symm ⟨blockOfVar y.1, hy.1⟩)).1 = blockOfVar y.1 :=
              congrArg Subtype.val (eK.apply_symm_apply _)
            have hsw : swapToLast hℓ (lastCoord (blockOfVar y.1)) ⟨j'0.val, by omega⟩ = coordOfVar y.1 := by
              have : (⟨j'0.val, by omega⟩ : Fin ℓ) = j'0 := Fin.ext rfl
              rw [this]; exact Equiv.apply_symm_apply _ _
            simp only [hek, hsw]
            exact (blockVar_blockOfVar_coordOfVar y.1).symm
          have hsum_eq : ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1),
              (if y = coordOfKJ b j then boolToZMod2 (r b j) else 0) = boolToZMod2 (r b0 j0) := by
            rw [Finset.sum_eq_single b0]
            · rw [Finset.sum_eq_single j0]
              · simp [hy_eq]
              · intro j _ hne
                have hyn : y ≠ coordOfKJ b0 j := by
                  rw [hy_eq]; intro h
                  have h1 := (blockVar_injective (congrArg Subtype.val h)).2
                  have h2 := (swapToLast hℓ (lastCoord (eK b0).1)).injective h1
                  exact hne (Fin.ext (Fin.mk.inj h2)).symm
                simp [hyn]
              · intro h; exact absurd (Finset.mem_univ j0) h
            · intro b _ hne
              refine Finset.sum_eq_zero fun j _ => ?_
              have hyn : y ≠ coordOfKJ b j := by
                rw [hy_eq]; intro h
                have h1 := (blockVar_injective (congrArg Subtype.val h)).1
                exact hne (eK.injective (Subtype.ext h1)).symm
              simp [hyn]
            · intro h; exact absurd (Finset.mem_univ b0) h
          rw [hsum_eq, add_comm]
        · dsimp only [vOf, baseFree]
          simp only [hy, ↓reduceDIte]
          have hsum0 : ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1),
              (if y = coordOfKJ b j then boolToZMod2 (r b j) else 0) = 0 := by
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_
            have hyn : y ≠ coordOfKJ b j := by
              intro h; apply hy; rw [h]
              dsimp only [isUnfixedK, coordOfKJ]
              rw [blockOfVar_blockVar, coordOfVar_blockVar]
              refine ⟨(eK b).2, fun hEq => ?_⟩
              have := (swapToLast hℓ (lastCoord (eK b).1)).injective
                (hEq.trans (Equiv.swap_apply_right _ _).symm)
              have := congrArg Fin.val this; dsimp at this; omega
            simp [hyn]
          rw [hsum0, add_zero]
      -- Affine expression for any pivot coordinate `a : Ap` as a function of `r`.
      let pivBase : Ap → ZMod 2 := fun a =>
        boolToZMod2 (σ (blockVar m ℓ a.1 (piv a))) + pivotLin baseFree a
      let pivCoeff : Ap → Fin K.card → Fin (ℓ - 1) → ZMod 2 := fun a b j =>
        pivotLin (fun y => if y = coordOfKJ b j then 1 else 0) a
      have hpiv_affine : ∀ (r : Fin K.card → Fin (ℓ - 1) → Bool) (a : Ap),
          boolToZMod2 (σ (blockVar m ℓ a.1 (piv a))) +
            pivotLin (fun y => vOf r y + boolToZMod2 (σ y.1)) a =
          pivBase a + ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1),
            pivCoeff a b j * boolToZMod2 (r b j) := by
        intro r a
        rw [hvOf_decomp r, map_add, Pi.add_apply, map_sum, Finset.sum_apply]
        have hinner : ∀ b : Fin K.card,
            (pivotLin (∑ j : Fin (ℓ - 1),
              boolToZMod2 (r b j) • (fun y : FreeCoord => if y = coordOfKJ b j then 1 else 0))) a =
            ∑ j : Fin (ℓ - 1), pivCoeff a b j * boolToZMod2 (r b j) := fun b => by
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        simp_rw [hinner]
        dsimp only [pivBase]; ring
      -- For EVERY block `v ∉ K`, `boolToZMod2 (projGadget g τ v)` is an EXPLICIT `𝔽₂`-affine function of `r`!
      -- Define `(blkConst v, blkCoeff v)` for every `v : Fin m` with `v ∉ K`:
      -- (1) If `v ∈ C`, constant `boolToZMod2 (projGadget g σ v)`.
      -- (2) If `v ∉ C` and `v ∉ Ap`, all `ℓ` coordinates of block `v` are in `FixedRest`, so constant!
      -- (3) If `v ∉ C` and `v ∈ Ap`, `ℓ - 1` coords are in `FixedRest` and `piv v` is affine in `r`,
      --     so univariate `g` applied to `piv v` is affine in `r` (`bool_fun_is_affine_zmod2`)!
      let nonKTuple : ∀ (v : Fin m), v ∉ K → Bool → (Fin ℓ → Bool) := fun v hv bit j =>
        if hvC : blockOfVar (blockVar m ℓ v j) ∈ C then σ (blockVar m ℓ v j)
        else if hA : ∃ a : Ap, blockVar m ℓ v j = blockVar m ℓ a.1 (piv a) then bit
        else
          let y : FreeCoord := ⟨blockVar m ℓ v j, hvC, fun a ha => hA ⟨a, ha⟩⟩
          have hnotK : ¬ isUnfixedK y := fun hy => hv (by simpa [y, blockOfVar_blockVar] using hy.1)
          zmod2ToBool (vRest ⟨y, hnotK⟩)
      let nonKConst : Fin m → ZMod 2 := fun v =>
        if hv : v ∉ K then
          if hvA : v ∈ Ap then
            let f : Bool → Bool := fun bit => g (nonKTuple v hv bit)
            boolToZMod2 (f false) +
              (boolToZMod2 (f false) + boolToZMod2 (f true)) * pivBase ⟨v, hvA⟩
          else boolToZMod2 (g (nonKTuple v hv false))
        else 0
      let nonKCoeff : Fin m → Fin K.card → Fin (ℓ - 1) → ZMod 2 := fun v b j =>
        if hv : v ∉ K then
          if hvA : v ∈ Ap then
            let f : Bool → Bool := fun bit => g (nonKTuple v hv bit)
            (boolToZMod2 (f false) + boolToZMod2 (f true)) * pivCoeff ⟨v, hvA⟩ b j
          else 0
        else 0
      have hnonK_proj : ∀ (r : Fin K.card → Fin (ℓ - 1) → Bool) (τ : F2Vec (m * ℓ)),
          linSysSat F τ → agreesOnBlocks C τ σ → (∀ y : FreeCoord, f2VecToZMod2 τ y.1 = vOf r y) →
          ∀ v : Fin m, v ∉ K →
            boolToZMod2 (projGadget g τ v) =
              nonKConst v + ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1),
                nonKCoeff v b j * boolToZMod2 (r b j) := by
        intro r τ hτ_sat hτ_C hτ_free v hv
        dsimp only [nonKConst, nonKCoeff]
        rw [dite_eq_left_of_eq_true (eq_true hv)]
        simp_rw [dite_eq_left_of_eq_true (eq_true hv)]
        by_cases hvA : v ∈ Ap
        · rw [dite_eq_left_of_eq_true (eq_true hvA)]
          simp_rw [dite_eq_left_of_eq_true (eq_true hvA)]
          let bit : Bool := τ (blockVar m ℓ v (piv ⟨v, hvA⟩))
          have htuple : (fun j : Fin ℓ => τ (blockVar m ℓ v j)) = nonKTuple v hv bit := by
            funext j; dsimp only [nonKTuple]
            by_cases hvC : blockOfVar (blockVar m ℓ v j) ∈ C
            · simp only [hvC, ↓reduceDIte]; exact hτ_C _ hvC
            · simp only [hvC, ↓reduceDIte]
              by_cases hA : ∃ a : Ap, blockVar m ℓ v j = blockVar m ℓ a.1 (piv a)
              · simp only [hA, ↓reduceDIte]
                obtain ⟨a, ha⟩ := hA
                obtain ⟨hva, hja⟩ := blockVar_injective ha
                have ha_eq : a = ⟨v, hvA⟩ := Subtype.ext hva.symm
                rw [ha_eq] at hja; rw [hja]
              · simp only [hA, ↓reduceDIte]
                let y : FreeCoord := ⟨blockVar m ℓ v j, hvC, fun a ha => hA ⟨a, ha⟩⟩
                have hnotK : ¬ isUnfixedK y := fun hy => hv (by simpa [y, blockOfVar_blockVar] using hy.1)
                have h1 := hτ_free y
                dsimp only [f2VecToZMod2, vOf] at h1
                simp only [hnotK, ↓reduceDIte] at h1
                have h2 := congrArg zmod2ToBool h1
                rwa [zmod2ToBool_boolToZMod2] at h2
          unfold projGadget
          rw [htuple, bool_fun_is_affine_zmod2 (fun b => g (nonKTuple v hv b)) bit]
          have hbit_eq : boolToZMod2 bit =
              pivBase ⟨v, hvA⟩ + ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1),
                pivCoeff ⟨v, hvA⟩ b j * boolToZMod2 (r b j) := by
            have hu := huniq τ hτ_sat hτ_C ⟨v, hvA⟩
            have hfree_eq : (fun y : FreeCoord => f2VecToZMod2 τ y.1 + boolToZMod2 (σ y.1)) =
                (fun y : FreeCoord => vOf r y + boolToZMod2 (σ y.1)) :=
              funext fun y => by rw [hτ_free y]
            rw [hfree_eq] at hu
            exact hu.trans (hpiv_affine r ⟨v, hvA⟩)
          rw [hbit_eq, mul_add, Finset.mul_sum]
          have hmul : ∀ b : Fin K.card,
              (boolToZMod2 (g (nonKTuple v hv false)) + boolToZMod2 (g (nonKTuple v hv true))) *
                ∑ j : Fin (ℓ - 1), pivCoeff ⟨v, hvA⟩ b j * boolToZMod2 (r b j) =
              ∑ j : Fin (ℓ - 1),
                ((boolToZMod2 (g (nonKTuple v hv false)) + boolToZMod2 (g (nonKTuple v hv true))) *
                  pivCoeff ⟨v, hvA⟩ b j) * boolToZMod2 (r b j) := fun b => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hmul]; ring
        · simp only [hvA, ↓reduceDIte]
          have hsum0 : ∑ b : Fin K.card, ∑ j : Fin (ℓ - 1), (0 : ZMod 2) * boolToZMod2 (r b j) = 0 := by
            simp
          rw [hsum0, add_zero]
          unfold projGadget
          congr 2; funext j
          dsimp only [nonKTuple]
          by_cases hvC : blockOfVar (blockVar m ℓ v j) ∈ C
          · simp only [hvC, ↓reduceDIte]; exact hτ_C _ hvC
          · simp only [hvC, ↓reduceDIte]
            have hnoA : ¬ ∃ a : Ap, blockVar m ℓ v j = blockVar m ℓ a.1 (piv a) := by
              rintro ⟨a, ha⟩
              exact hvA ((blockVar_injective ha).1.symm ▸ a.2)
            simp only [hnoA, ↓reduceDIte]
            let y : FreeCoord := ⟨blockVar m ℓ v j, hvC, fun a ha => hnoA ⟨a, ha⟩⟩
            have hnotK : ¬ isUnfixedK y := fun hy => hv (by simpa [y, blockOfVar_blockVar] using hy.1)
            have h1 := hτ_free y
            dsimp only [f2VecToZMod2, vOf] at h1
            simp only [hnotK, ↓reduceDIte] at h1
            have h2 := congrArg zmod2ToBool h1
            rwa [zmod2ToBool_boolToZMod2] at h2
      -- Now instantiate `tr24_lemma47_twoStifling_cycle_solver` on the `K.card` forced blocks!
      let idxOfK : Fin K.card → Fin Δ.length := fun b =>
        Classical.choose (Finset.mem_image.mp (eK b).2)
      have hidxOfK_mem : ∀ b : Fin K.card, idxOfK b ∈ ForcedIdx := fun b =>
        (Classical.choose_spec (Finset.mem_image.mp (eK b).2)).1
      have hidxOfK_get : ∀ b : Fin K.card, Δ.get (idxOfK b) = (eK b).1 := fun b =>
        (Classical.choose_spec (Finset.mem_image.mp (eK b).2)).2
      let gK : Fin K.card → (Fin ℓ → Bool) → Bool := fun b tup =>
        g (tup ∘ (swapToLast hℓ (lastCoord (eK b).1)).symm)
      let αK : Fin K.card → (Fin K.card → Fin (ℓ - 1) → Bool) → Bool := fun b r =>
        let i := (eK b).1
        if hiA : i ∈ Ap then
          zmod2ToBool (pivBase ⟨i, hiA⟩ +
            ∑ b' : Fin K.card, ∑ j : Fin (ℓ - 1), pivCoeff ⟨i, hiA⟩ b' j * boolToZMod2 (r b' j))
        else
          have hiC : i ∉ C := Finset.disjoint_left.mp hK_disj_C (eK b).2
          have hnoA : ∀ a : Ap, blockVar m ℓ i (lastCoord i) ≠ blockVar m ℓ a.1 (piv a) := fun a ha =>
            hiA ((blockVar_injective ha).1.symm ▸ a.2)
          let y : FreeCoord := ⟨blockVar m ℓ i (lastCoord i), by rwa [blockOfVar_blockVar], hnoA⟩
          have hnotU : ¬ isUnfixedK y := fun hy => by
            have := hy.2; dsimp only [y] at this
            rw [blockOfVar_blockVar, coordOfVar_blockVar] at this; exact this rfl
          zmod2ToBool (vRest ⟨y, hnotU⟩)
      let βcK : Fin K.card → ZMod 2 := fun b =>
        c' (idxOfK b) + ∑ v : Fin m, w' (idxOfK b) v * nonKConst v
      let βwK : Fin K.card → Fin K.card → Fin (ℓ - 1) → ZMod 2 := fun b b' j =>
        ∑ v : Fin m, w' (idxOfK b) v * nonKCoeff v b' j
      obtain ⟨rSol, hrSol⟩ := tr24_lemma47_twoStifling_cycle_solver hℓ K.card gK
        (fun b => isTwoStifling_comp_equiv hg (swapToLast hℓ (lastCoord (eK b).1)).symm)
        αK βcK βwK
      -- Extend `vOf rSol` to the unique solution `τ ∈ solSet F σ`!
      obtain ⟨τ, hτ_sat, hτ_C, hτ_free⟩ := hsolve (vOf rSol)
      have hτ_sol : τ ∈ solSet F σ := (mem_solSet_iff F σ τ).mpr ⟨hτ_sat, hτ_C⟩
      -- Since `τ` agrees with `σ` on `C = D.dom₀ ∪ θ`, `delayerConsistent D θ (projGadget g τ)` holds!
      have hτ_θ : delayerConsistent D θ (projGadget g τ) := by
        have hprojC : ∀ i : Fin m, i ∈ C → projGadget g τ i = projGadget g σ i := fun i hi => by
          unfold projGadget; congr 1; funext j
          exact hτ_C (blockVar m ℓ i j) (by rwa [blockOfVar_blockVar])
        refine ⟨fun i hi => by rw [hprojC i ((hC_eq i).mpr (Or.inl hi))]; exact hσ_cons.1 i hi,
          fun idx hidx => ?_⟩
        have hθ_in : θ.get idx ∈ C := (hC_eq _).mpr (Or.inr (List.get_mem _ _))
        rw [hprojC _ hθ_in, hσ_cons.2 idx hidx]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hw0 : D.ruleCoeffs (θ.take idx.val) (θ.get idx) v = 0
        · rw [hw0, zero_mul, zero_mul]
        · rcases D.rule_support _ _ _ hw0 with hd | hs
          · rw [hprojC v ((hC_eq v).mpr (Or.inl hd))]
          · rw [hprojC v ((hC_eq v).mpr (Or.inr (List.mem_of_mem_take hs)))]
      -- Now verify the eliminated forced equations on `ForcedIdx`, giving `delayerConsistent D (θ ++ Δ)`!
      have hτ_cons' : delayerConsistent D (θ ++ Δ) (projGadget g τ) := by
        refine (hiff_elim (projGadget g τ) hτ_θ).mp fun idx hidx => ?_
        have hmemK : Δ.get idx ∈ K := Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
        let b : Fin K.card := eK.symm ⟨Δ.get idx, hmemK⟩
        have hb_eq : (eK b).1 = Δ.get idx := congrArg Subtype.val (eK.apply_symm_apply _)
        have hidx_eq : idxOfK b = idx :=
          (List.nodup_iff_injective_get.mp hΔ_nd) ((hidxOfK_get b).trans hb_eq)
        have hstep := hrSol b
        -- Match LHS: `gK b (appendLastBit hℓ (rSol b) (αK b rSol)) = projGadget g τ (Δ.get idx)`.
        have hlhs : gK b (appendLastBit hℓ (rSol b) (αK b rSol)) = projGadget g τ (Δ.get idx) := by
          dsimp only [gK, projGadget]
          rw [← hb_eq]
          congr 1; funext j
          let i := (eK b).1
          have hiC : i ∉ C := Finset.disjoint_left.mp hK_disj_C (eK b).2
          by_cases hj : j = lastCoord i
          · subst hj
            have hsw : (swapToLast hℓ (lastCoord i)).symm (lastCoord i) = ⟨ℓ - 1, by omega⟩ := by
              dsimp only [swapToLast]; simp
            change appendLastBit hℓ (rSol b) (αK b rSol) ((swapToLast hℓ (lastCoord i)).symm (lastCoord i)) = _
            rw [hsw]
            dsimp only [appendLastBit]
            have hnotlt : ¬ (ℓ - 1 < ℓ - 1) := lt_irrefl _
            rw [dite_eq_right_iff.mpr fun h => absurd h hnotlt]
            dsimp only [αK]
            by_cases hiA : (eK b).1 ∈ Ap
            · simp only [hiA, ↓reduceDIte]
              have hlc : lastCoord i = piv ⟨i, hiA⟩ := by
                dsimp only [lastCoord, i]; simp only [hiA, ↓reduceDIte]
              rw [hlc]
              have hu := huniq τ hτ_sat hτ_C ⟨i, hiA⟩
              have hfe : (fun y : FreeCoord => f2VecToZMod2 τ y.1 + boolToZMod2 (σ y.1)) =
                  (fun y : FreeCoord => vOf rSol y + boolToZMod2 (σ y.1)) :=
                funext fun y => by rw [hτ_free y]
              rw [hfe, hpiv_affine rSol ⟨i, hiA⟩] at hu
              have h2 := congrArg zmod2ToBool hu.symm
              dsimp only [f2VecToZMod2] at h2
              rwa [zmod2ToBool_boolToZMod2] at h2
            · simp only [hiA, ↓reduceDIte]
              have hnoA : ∀ a : Ap, blockVar m ℓ i (lastCoord i) ≠ blockVar m ℓ a.1 (piv a) := fun a ha =>
                hiA ((show a.1 = (eK b).1 from (blockVar_injective ha).1.symm) ▸ a.2)
              let y : FreeCoord := ⟨blockVar m ℓ i (lastCoord i), by rwa [blockOfVar_blockVar], hnoA⟩
              have hnotU : ¬ isUnfixedK y := fun hy => by
                have := hy.2; dsimp only [y] at this
                rw [blockOfVar_blockVar, coordOfVar_blockVar] at this; exact this rfl
              have h1 := hτ_free y
              dsimp only [f2VecToZMod2, vOf] at h1
              simp only [hnotU, ↓reduceDIte] at h1
              have h2 := congrArg zmod2ToBool h1.symm
              rwa [zmod2ToBool_boolToZMod2] at h2
          · have hnot_piv : ∀ a : Ap, blockVar m ℓ i j ≠ blockVar m ℓ a.1 (piv a) := fun a ha => by
              obtain ⟨hia, hja⟩ := blockVar_injective ha
              have hiA : i ∈ Ap := hia ▸ a.2
              have ha_eq : a = ⟨i, hiA⟩ := Subtype.ext hia.symm
              have hlc : lastCoord i = piv ⟨i, hiA⟩ := by
                dsimp only [lastCoord]; rw [dite_eq_left_of_eq_true (eq_true hiA)]
              exact hj (hja.trans (by rw [ha_eq, hlc]))
            let y : FreeCoord := ⟨blockVar m ℓ i j, by rwa [blockOfVar_blockVar], hnot_piv⟩
            have hyU : isUnfixedK y := by
              dsimp only [isUnfixedK, y]
              rw [blockOfVar_blockVar, coordOfVar_blockVar]
              exact ⟨(eK b).2, hj⟩
            have h1 := hτ_free y
            dsimp only [f2VecToZMod2, vOf] at h1
            rw [dite_eq_left_of_eq_true (eq_true hyU)] at h1
            let j' := (swapToLast hℓ (lastCoord i)).symm j
            have hj'_lt : j'.val < ℓ - 1 := by
              have hne_last : j' ≠ ⟨ℓ - 1, by omega⟩ := fun h => by
                have := congrArg (swapToLast hℓ (lastCoord i)) h
                rw [Equiv.apply_symm_apply] at this
                exact hj (this.trans (Equiv.swap_apply_right _ _))
              have := j'.isLt; have hnv : j'.val ≠ ℓ - 1 := fun h => hne_last (Fin.ext h); omega
            change appendLastBit hℓ (rSol b) (αK b rSol) j' = τ (blockVar m ℓ i j)
            dsimp only [appendLastBit]
            rw [dite_eq_left_of_eq_true (eq_true hj'_lt)]
            have h2 := congrArg zmod2ToBool h1
            rw [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at h2
            rw [h2]
            have hcy : coordOfVar y.1 = j := coordOfVar_blockVar i j
            have hby_val : blockOfVar y.1 = i := blockOfVar_blockVar i j
            have hby' : eK.symm ⟨i, (eK b).2⟩ = b := eK.symm_apply_apply b
            simp only [hby_val, hcy, hby', j']
        rw [← hlhs, hstep]
        -- Match RHS: expand `∑ v, w' idx v * boolToZMod2 (projGadget g τ v)` using `hnonK_proj`!
        rw [← hidx_eq]
        dsimp only [βcK, βwK]
        have hsum_v : ∑ v : Fin m, w' (idxOfK b) v * boolToZMod2 (projGadget g τ v) =
            (∑ v : Fin m, w' (idxOfK b) v * nonKConst v) +
            ∑ b' : Fin K.card, ∑ j : Fin (ℓ - 1),
              (∑ v : Fin m, w' (idxOfK b) v * nonKCoeff v b' j) * boolToZMod2 (rSol b' j) := by
          have hterm : ∀ v : Fin m,
              w' (idxOfK b) v * boolToZMod2 (projGadget g τ v) =
              w' (idxOfK b) v * nonKConst v +
              ∑ b' : Fin K.card, ∑ j : Fin (ℓ - 1),
                w' (idxOfK b) v * nonKCoeff v b' j * boolToZMod2 (rSol b' j) := fun v => by
            by_cases hw0 : w' (idxOfK b) v = 0
            · simp [hw0]
            · have hv_notK : v ∉ K := hnf (idxOfK b) (hidxOfK_mem b) v hw0
              rw [hnonK_proj rSol τ hτ_sat hτ_C hτ_free v hv_notK, mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun b' _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        rw [hsum_v]; ring
      refine ⟨τ, Finset.mem_filter.mpr ⟨hτ_sol, hτ_cons'⟩, fun y => ?_⟩
      have h1 := hτ_free y.1
      dsimp only [vOf] at h1
      simpa only [y.2, ↓reduceDIte] using h1
    -- Inject `FixedRest → ZMod 2` into the consistent subset of `solSet F σ`.
    choose extFun hext_mem hext_rest using hext
    have hinj_ext : Set.InjOn extFun (Finset.univ : Finset (FixedRest → ZMod 2)) := by
      intro v₁ _ v₂ _ hEq
      funext y
      rw [← hext_rest v₁ y, hEq, hext_rest v₂ y]
    have hle_card : 2 ^ Fintype.card FixedRest ≤
        ((solSet F σ).filter fun τ => delayerConsistent D (θ ++ Δ) (projGadget g τ)).card := by
      have h1 : Fintype.card (FixedRest → ZMod 2) = 2 ^ Fintype.card FixedRest := by
        rw [Fintype.card_fun, ZMod.card]
      rw [← h1, ← Finset.card_univ]
      exact Finset.card_le_card_of_injOn extFun (fun v _ => hext_mem v) hinj_ext
    rw [hsol_card, ← hcard_split, pow_add, hcard_unfixed, hK_card, mul_comm]
    exact Nat.mul_le_mul_left _ hle_card
  -- Now sum `hfiber` over all distinct restrictions `π : { x // blockOfVar x ∈ C } → Bool`!
  let restrictC : F2Vec (m * ℓ) → ({ x : Fin (m * ℓ) // blockOfVar x ∈ C } → Bool) :=
    fun τ x => τ x.1
  let fibers := T.image restrictC
  have hT_part : T.card = ∑ π ∈ fibers, (T.filter fun τ => restrictC τ = π).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext τ
      simp only [Finset.mem_biUnion, Finset.mem_filter, fibers, Finset.mem_image]
      constructor
      · intro hτ; exact ⟨restrictC τ, ⟨τ, hτ, rfl⟩, hτ, rfl⟩
      · rintro ⟨_, _, hτ, _⟩; exact hτ
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hT'_part : ∑ π ∈ fibers, (T'.filter fun τ => restrictC τ = π).card ≤ T'.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun τ hτ => ?_
      obtain ⟨_, _, hτ'⟩ := Finset.mem_biUnion.mp hτ
      exact (Finset.mem_filter.mp hτ').1
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro τ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hT_part]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hT'_part)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ => ?_
  obtain ⟨σ, hσT, rfl⟩ := Finset.mem_image.mp hπ
  have hfibT : T.filter (fun τ => restrictC τ = restrictC σ) = solSet F σ := by
    ext τ
    simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, mem_solSet_iff, agreesOnBlocks]
    constructor
    · rintro ⟨⟨hF, _⟩, hEq⟩
      exact ⟨hF, fun x hx => congrFun hEq ⟨x, hx⟩⟩
    · rintro ⟨hF, hag⟩
      have hEq : restrictC τ = restrictC σ := funext fun x => hag x.1 x.2
      have hσ_cons := (Finset.mem_filter.mp hσT).2.2
      have hprojC : ∀ i : Fin m, i ∈ C → projGadget g τ i = projGadget g σ i := fun i hi => by
        unfold projGadget; congr 1; funext j
        exact hag (blockVar m ℓ i j) (by rwa [blockOfVar_blockVar])
      have hcons : delayerConsistent D θ (projGadget g τ) := by
        refine ⟨fun i hi => by rw [hprojC i ((hC_eq i).mpr (Or.inl hi))]; exact hσ_cons.1 i hi,
          fun idx hidx => ?_⟩
        rw [hprojC _ ((hC_eq _).mpr (Or.inr (List.get_mem _ _))), hσ_cons.2 idx hidx]
        congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hw0 : D.ruleCoeffs (θ.take idx.val) (θ.get idx) v = 0
        · rw [hw0, zero_mul, zero_mul]
        · rcases D.rule_support _ _ _ hw0 with hd | hs
          · rw [hprojC v ((hC_eq v).mpr (Or.inl hd))]
          · rw [hprojC v ((hC_eq v).mpr (Or.inr (List.mem_of_mem_take hs)))]
      exact ⟨⟨hF, hcons⟩, hEq⟩
  have hfibT' : (solSet F σ).filter (fun τ => delayerConsistent D (θ ++ Δ) (projGadget g τ)) =
      T'.filter (fun τ => restrictC τ = restrictC σ) := by
    ext τ
    simp only [Finset.mem_filter, T', Finset.mem_univ, true_and, mem_solSet_iff, agreesOnBlocks]
    constructor
    · rintro ⟨⟨hF, hag⟩, hcons'⟩
      exact ⟨⟨hF, hcons'⟩, funext fun x => hag x.1 x.2⟩
    · rintro ⟨⟨hF, hcons'⟩, hEq⟩
      exact ⟨⟨hF, fun x hx => congrFun hEq ⟨x, hx⟩⟩, hcons'⟩
  rw [hfibT, ← hfibT']
  exact hfiber σ hσT

/-- Binary tree carrier for explicit `TR24-128` Lemma 4.3 sand conservation. -/
inductive SandTree where
  | leaf (amount : Nat) : SandTree
  | node (amount factor : Nat) (left right : SandTree) : SandTree

/-- Total surviving sand at the leaves of a `SandTree`. -/
def SandTree.leafSum : SandTree → Nat
  | .leaf a => a
  | .node _ _ l r => l.leafSum + r.leafSum

/-- Maximum product of attenuation factors along any root-to-leaf path in a `SandTree`. -/
def SandTree.maxPathFactor : SandTree → Nat
  | .leaf _ => 1
  | .node _ f l r => f * max l.maxPathFactor r.maxPathFactor

/-- Root sand amount of a `SandTree`. -/
def SandTree.rootAmount : SandTree → Nat
  | .leaf a => a
  | .node a _ _ _ => a

/-- Sand-conservation invariant: at every internal node, `amount ≤ factor * (left.root + right.root)`. -/
def SandTree.Valid : SandTree → Prop
  | .leaf _ => True
  | .node a f l r => a ≤ f * (l.rootAmount + r.rootAmount) ∧ l.Valid ∧ r.Valid

/-- **Inline `TR24-128` Lemma 4.3 (`tr24_lemma43_sand_conservation`, Pure `Nat`):**
In any valid sand tree, `rootAmount ≤ maxPathFactor * leafSum`. -/
theorem tr24_lemma43_sand_conservation :
    ∀ t : SandTree, t.Valid → t.rootAmount ≤ t.maxPathFactor * t.leafSum
  | .leaf a, _ => by simp [SandTree.rootAmount, SandTree.maxPathFactor, SandTree.leafSum]
  | .node a f l r, ⟨hnode, hl, hr⟩ => by
      have ihL := tr24_lemma43_sand_conservation l hl
      have ihR := tr24_lemma43_sand_conservation r hr
      have hmaxL : l.maxPathFactor ≤ max l.maxPathFactor r.maxPathFactor := Nat.le_max_left _ _
      have hmaxR : r.maxPathFactor ≤ max l.maxPathFactor r.maxPathFactor := Nat.le_max_right _ _
      have h1 : l.rootAmount + r.rootAmount ≤
          max l.maxPathFactor r.maxPathFactor * (l.leafSum + r.leafSum) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (le_trans ihL (Nat.mul_le_mul_right _ hmaxL))
          (le_trans ihR (Nat.mul_le_mul_right _ hmaxR))
      dsimp only [SandTree.rootAmount, SandTree.maxPathFactor, SandTree.leafSum]
      calc a ≤ f * (l.rootAmount + r.rootAmount) := hnode
        _ ≤ f * (max l.maxPathFactor r.maxPathFactor * (l.leafSum + r.leafSum)) :=
          Nat.mul_le_mul_left f h1
        _ = f * max l.maxPathFactor r.maxPathFactor * (l.leafSum + r.leafSum) := (Nat.mul_assoc _ _ _).symm

/-- Extract step-level validity and strict predecessor-index bounds from `dagResXorStepsValid`. -/
theorem dagResXorStepsValid_getElem {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResXorStep n)) (prev : List (LinClause n)),
      dagResXorStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (steps[k]).isValid cnf (prev ++ (steps.take k).map DAGResXorStep.clause) = true
  | [], _, _, _, hk => by cases hk
  | s :: rest, prev, hval, 0, _ => by
      dsimp only [dagResXorStepsValid] at hval
      simpa using (Bool.and_eq_true_iff.mp hval).1
  | s :: rest, prev, hval, k + 1, hk => by
      dsimp only [dagResXorStepsValid] at hval
      have hrest := (Bool.and_eq_true_iff.mp hval).2
      have hrec := dagResXorStepsValid_getElem rest (prev ++ [s.clause]) hrest k (by simp at hk; omega)
      simpa [List.append_assoc] using hrec

/-- Random-walk step evaluator on a `DAGResXorProof` counting ONLY `.resolve` steps (`t` steps
remaining from step index `u` under assignment `τ`). -/
def dagResXorWalk {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) :
    Nat → Nat → F2Vec n → Nat
  | t, u, τ =>
      if t = 0 then u
      else
        match π.steps[u]? with
        | some (.weaken idx _ _) =>
            if idx < u then dagResXorWalk π t idx τ else u
        | some (.resolve l iL iR _) =>
            if iL < u ∧ iR < u then
              if l.eval τ = false then dagResXorWalk π (t - 1) iL τ
              else dagResXorWalk π (t - 1) iR τ
            else u
        | _ => u
termination_by t u => (t, u)

/-- Exact path predicate `HasResolvePath π u v len`: there is a backward path in `π` from step `u`
to step `v` traversing exactly `len` `.resolve` inferences (and any number of `.weaken` steps). -/
inductive HasResolvePath {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) :
    Nat → Nat → Nat → Prop where
  | refl (u : Nat) (hu : u < π.steps.length) : HasResolvePath π u u 0
  | weaken {u idx v len : Nat} (hu : u < π.steps.length) (hlt : idx < u)
      {C W} (hs : π.steps[u] = .weaken idx C W)
      (hrest : HasResolvePath π idx v len) : HasResolvePath π u v len
  | resolveL {u iL iR v len : Nat} (hu : u < π.steps.length) (hltL : iL < u) (hltR : iR < u)
      {l C} (hs : π.steps[u] = .resolve l iL iR C)
      (hrest : HasResolvePath π iL v len) : HasResolvePath π u v (len + 1)
  | resolveR {u iL iR v len : Nat} (hu : u < π.steps.length) (hltL : iL < u) (hltR : iR < u)
      {l C} (hs : π.steps[u] = .resolve l iL iR C)
      (hrest : HasResolvePath π iR v len) : HasResolvePath π u v (len + 1)

/-- Concatenation of `HasResolvePath` segments adds their `.resolve` lengths. -/
theorem HasResolvePath.trans {n : Nat} {cnf : CNF n} {π : DAGResXorProof cnf}
    {u v w len₁ len₂ : Nat}
    (h1 : HasResolvePath π u v len₁) (h2 : HasResolvePath π v w len₂) :
    HasResolvePath π u w (len₁ + len₂) := by
  induction h1 with
  | refl _ _ => simpa using h2
  | weaken hu hlt hs _ ih => exact .weaken hu hlt hs (ih h2)
  | resolveL hu hltL hltR hs _ ih =>
      rw [Nat.add_right_comm]; exact .resolveL hu hltL hltR hs (ih h2)
  | resolveR hu hltL hltR hs _ ih =>
      rw [Nat.add_right_comm]; exact .resolveR hu hltL hltR hs (ih h2)

/-- **Theorem 40 (*CCC '25* §5.2; Amortized-Closure Random-Walk Theorem):**
Let `g : (Fin ℓ → Bool) → Bool` be a `2`-stifling gadget, `φ : CNF m`, `F_lift : CNF (m * ℓ)` be
any lifted CNF satisfying `hlift` (such as `liftCNF g φ` or `maj5LiftCNF`), `A` be a restriction-
closed family of partial assignments falsifying no clause of `φ`, `D : LinearlyDescribedDelayer A ρ₀ w c`,
and `π : DAGResXorProof F_lift`. For any step `u₀ < π.steps.length` with clause `C₀`, assuming
`plainClosure (linSysSpan C₀) = D.dom₀`, `σ₀ ∈ solSet (C₀.map LinLit.neg) π₀` with `projGadget g σ₀`
matching `ρ₀` on `D.dom₀`, and `t + (amortizedClosure (linSysSpan C₀)).card ≤ w + D.dom₀.card`:
walking `t` `.resolve` steps from `u₀` under a random `τ ∈ solSet (C₀.map LinLit.neg) σ₀` reaches a
step `u = dagResXorWalk π t u₀ τ` such that `HasResolvePath π u₀ u t`, `C_u` is falsified by `τ`,
and `restrictProjAssign g τ (plainClosure (linSysSpan C_u)) ∈ A` with probability at least
`2 ^ (- (ℓ - 1) * c)` (stated in exact `Nat` form without division). -/
theorem ei25_theorem40_random_walk {m ℓ w c : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsTwoStifling g)
    {φ : CNF m} {F_lift : CNF (m * ℓ)}
    (hlift : ∀ Dcl ∈ F_lift, ∃ C ∈ φ, ∀ τ : F2Vec (m * ℓ),
      C.eval (projGadget g τ) = true → Dcl.eval τ = true)
    {A : PartialAssign m → Prop}
    (hA_closed : ∀ ρ' ρ, partialSub ρ' ρ → A ρ → A ρ')
    (hA_nofals : ∀ ρ, A ρ → ∀ C ∈ φ, ¬ partialFalsifiesClause ρ C)
    {ρ₀ : PartialAssign m}
    (D : LinearlyDescribedDelayer A ρ₀ w c)
    (π : DAGResXorProof F_lift)
    (u₀ : Nat) (hu₀ : u₀ < π.steps.length)
    (σ₀ : F2Vec (m * ℓ))
    (hdom₀_eq : plainClosure (linSysSpan (π.steps[u₀].clause.map LinLit.neg)) = D.dom₀)
    (_hσ₀_sat : linSysSat (π.steps[u₀].clause.map LinLit.neg) σ₀)
    (hσ₀_ρ₀ : ∀ i ∈ D.dom₀, ρ₀ i = some (projGadget g σ₀ i))
    (t : Nat)
    (ht_budget : t + (amortizedClosure (linSysSpan (π.steps[u₀].clause.map LinLit.neg))).card ≤
      w + D.dom₀.card) :
    let Φ₀ := π.steps[u₀].clause.map LinLit.neg
    let Sol₀ := solSet Φ₀ σ₀
    let Good : Finset (F2Vec (m * ℓ)) := by
      classical
      exact Sol₀.filter fun τ =>
        let u := dagResXorWalk π t u₀ τ
        ∃ hu : u < π.steps.length,
          HasResolvePath π u₀ u t ∧
          (π.steps[u].clause).eval τ = false ∧
          A (restrictProjAssign g τ (plainClosure (linSysSpan (π.steps[u].clause.map LinLit.neg))))
    Sol₀.card ≤ 2 ^ ((ℓ - 1) * c) * Good.card := by
  classical
  intro Φ₀ Sol₀ Good
  have hg1 : IsOneStifling g := ⟨by have := hg.1; omega, fun S hS b => hg.2 S (by omega) b⟩
  -- Strong induction on lexicographic `(rem, u)` generalizing `(F, θ)`!
  have hind : ∀ (rem : Nat) (u : Nat) (hu : u < π.steps.length)
      (F : List (LinLit (m * ℓ))) (θ : List (Fin m)),
      (∀ τ, linSysSat F τ → linSysSat Φ₀ τ) →
      (∀ τ, linSysSat F τ → (π.steps[u].clause).eval τ = false) →
      θ.Nodup →
      (∀ x ∈ θ, x ∉ D.dom₀) →
      (∀ i : Fin m, i ∈ plainClosure (linSysSpan F) ↔ i ∈ D.dom₀ ∨ i ∈ θ) →
      rem + (amortizedClosure (linSysSpan F)).card ≤ w + D.dom₀.card →
      let TF : Finset (F2Vec (m * ℓ)) :=
        Finset.univ.filter fun τ =>
          linSysSat F τ ∧ agreesOnBlocks D.dom₀ τ σ₀ ∧ delayerConsistent D θ (projGadget g τ)
      let GoodF : Finset (F2Vec (m * ℓ)) :=
        TF.filter fun τ =>
          let uEnd := dagResXorWalk π rem u τ
          ∃ huEnd : uEnd < π.steps.length,
            HasResolvePath π u uEnd rem ∧
            (π.steps[uEnd].clause).eval τ = false ∧
            A (restrictProjAssign g τ
                (plainClosure (linSysSpan (π.steps[uEnd].clause.map LinLit.neg))))
      TF.card ≤ 2 ^ ((ℓ - 1) * (c - delayerBlacks D θ)) * GoodF.card := by
    intro rem
    induction rem with
    | zero =>
        intro u hu F θ _ hF_fals hθ_nd hθ_disj hC_eq hbud TF GoodF
        -- At `rem = 0`, `dagResXorWalk π 0 u τ = u` and EVERY `τ ∈ TF` is already in `GoodF`!
        have hsub_good : TF ⊆ GoodF := by
          intro τ hτ
          refine Finset.mem_filter.mpr ⟨hτ, ?_⟩
          have hτ_F : linSysSat F τ := (Finset.mem_filter.mp hτ).2.1
          have hτ_cons : delayerConsistent D θ (projGadget g τ) := (Finset.mem_filter.mp hτ).2.2.2
          have hwalk0 : dagResXorWalk π 0 u τ = u := by unfold dagResXorWalk; simp
          rw [hwalk0]
          refine ⟨hu, .refl u hu, hF_fals τ hτ_F, ?_⟩
          -- `F ⊨ ¬C_u` implies `Cl(L(¬C_u)) ⊆ Cl(L(F)) = D.dom₀ ∪ θ`, and `|θ| ≤ w`!
          have hθ_len : θ.length ≤ w := by
            have h1 : (D.dom₀ ∪ θ.toFinset).card = D.dom₀.card + θ.length := by
              rw [Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hθ_nd]
              rw [Finset.disjoint_left]
              intro x hx1 hx2; exact hθ_disj x (List.mem_toFinset.mp hx2) hx1
            have h2 : plainClosure (linSysSpan F) = D.dom₀ ∪ θ.toFinset := by
              ext i; simp [hC_eq i]
            have h3 := Finset.card_le_card (ei25_lemma26_plain_subset_amortized (linSysSpan F))
            rw [h2, h1] at h3; omega
          have hA_full := D.stays_in_A θ (projGadget g τ) hθ_nd hθ_disj hθ_len hτ_cons.1 hτ_cons.2
          have himp_u : ∀ τ', linSysSat F τ' → linSysSat (π.steps[u].clause.map LinLit.neg) τ' := by
            intro τ' hτ' e he
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
            have hf := hF_fals τ' hτ'
            have hlf : l.eval τ' = false := by
              cases hle : l.eval τ' with
              | false => rfl
              | true =>
                  have : (π.steps[u].clause).eval τ' = true := List.any_eq_true.mpr ⟨l, hl, hle⟩
                  rw [hf] at this; cases this
            rw [LinLit.eval_neg, hlf]; rfl
          have hspan_le := linSysSpan_le_of_semantic_imp ⟨τ, hτ_F⟩ himp_u
          have hcl_sub : plainClosure (linSysSpan (π.steps[u].clause.map LinLit.neg)) ⊆
              plainClosure (linSysSpan F) := ei25_lemma11_plainClosure_mono hspan_le
          refine hA_closed _ _ (fun i b hi => ?_) hA_full
          dsimp only [restrictProjAssign] at hi
          by_cases hic : i ∈ plainClosure (linSysSpan (π.steps[u].clause.map LinLit.neg))
          · simp only [hic, ↓reduceIte] at hi
            have hiF := (hC_eq i).mp (hcl_sub hic)
            simp [hiF, hi]
          · simp only [hic, ↓reduceIte] at hi; cases hi
        have hle := Finset.card_le_card hsub_good
        have hpos : 1 ≤ 2 ^ ((ℓ - 1) * (c - delayerBlacks D θ)) := Nat.one_le_pow _ _ (by decide)
        calc TF.card ≤ GoodF.card := hle
          _ = 1 * GoodF.card := (Nat.one_mul _).symm
          _ ≤ 2 ^ ((ℓ - 1) * (c - delayerBlacks D θ)) * GoodF.card := Nat.mul_le_mul_right _ hpos
    | succ rem ih_rem =>
        intro u
        induction u using Nat.strong_induction_on with
        | h u ih_u =>
          intro hu F θ hF_Φ₀ hF_fals hθ_nd hθ_disj hC_eq hbud TF GoodF
          have hstep_val := dagResXorStepsValid_getElem π.steps [] π.valid u hu
          simp only [List.nil_append] at hstep_val
          have hget_u : π.steps[u]? = some π.steps[u] := List.getElem?_eq_getElem hu
          have hθ_len : θ.length ≤ w := by
            have h1 : (D.dom₀ ∪ θ.toFinset).card = D.dom₀.card + θ.length := by
              rw [Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hθ_nd]
              rw [Finset.disjoint_left]
              intro x hx1 hx2; exact hθ_disj x (List.mem_toFinset.mp hx2) hx1
            have h2 : plainClosure (linSysSpan F) = D.dom₀ ∪ θ.toFinset := by
              ext i; simp [hC_eq i]
            have h3 := Finset.card_le_card (ei25_lemma26_plain_subset_amortized (linSysSpan F))
            rw [h2, h1] at h3; omega
          cases hs : π.steps[u] with
          | axiomClause Dcl =>
              -- `TF` MUST BE EMPTY by Lemma 34 + `hA_nofals` + `hlift`!
              have hTF_empty : TF = ∅ := by
                refine Finset.eq_empty_of_forall_notMem fun τ hτ => ?_
                have hτ_F := (Finset.mem_filter.mp hτ).2.1
                have hτ_cons := (Finset.mem_filter.mp hτ).2.2.2
                dsimp only [DAGResXorStep.isValid] at hstep_val
                rw [hs] at hstep_val
                have hDcl_mem : Dcl ∈ F_lift := of_decide_eq_true hstep_val
                obtain ⟨Cbase, hCbase_mem, hCbase_lift⟩ := hlift Dcl hDcl_mem
                have hA_full := D.stays_in_A θ (projGadget g τ) hθ_nd hθ_disj hθ_len
                  hτ_cons.1 hτ_cons.2
                have hnf := hA_nofals _ hA_full Cbase hCbase_mem
                dsimp only [partialFalsifiesClause] at hnf
                push Not at hnf
                obtain ⟨l₀, hl₀C, hl₀ne⟩ := hnf
                let π_base : F2Vec m := fun i =>
                  if i = l₀.var then l₀.sign else projGadget g τ i
                have hagree : ∀ i ∈ plainClosure (linSysSpan F), π_base i = projGadget g τ i := by
                  intro i hi
                  have hiU := (hC_eq i).mp hi
                  dsimp only [π_base]
                  by_cases hil : i = l₀.var
                  · subst hil
                    simp only [hiU, ↓reduceIte] at hl₀ne
                    cases h1 : projGadget g τ l₀.var <;> cases h2 : l₀.sign
                    · simp
                    · exfalso; apply hl₀ne; simp [h1, h2]
                    · exfalso; apply hl₀ne; simp [h1, h2]
                    · simp
                  · simp [hil]
                have hsat_C : Cbase.eval π_base = true :=
                  List.any_eq_true.mpr ⟨l₀, hl₀C, by dsimp [Lit.eval, π_base]; simp⟩
                obtain ⟨τ', hτ'_F, _, hτ'_proj⟩ :=
                  ei25_lemma33_oneStifling_extension hg1 F hτ_F π_base hagree
                have hD_true : Dcl.eval τ' = true := hCbase_lift τ' (by rwa [hτ'_proj])
                have hD_false := hF_fals τ' hτ'_F
                rw [hs] at hD_false
                dsimp only [DAGResXorStep.clause] at hD_false
                rw [eval_clauseToLinClause, hD_true] at hD_false
                cases hD_false
              rw [hTF_empty, Finset.card_empty]; exact Nat.zero_le _
          | taut C S =>
              -- `TF` MUST BE EMPTY since `C` is a tautology (`C.eval τ = true`)!
              have hTF_empty : TF = ∅ := by
                refine Finset.eq_empty_of_forall_notMem fun τ hτ => ?_
                have hτ_F := (Finset.mem_filter.mp hτ).2.1
                dsimp only [DAGResXorStep.isValid] at hstep_val
                rw [hs] at hstep_val
                have htrue := isLinTautCert_sound hstep_val τ
                have hfalse := hF_fals τ hτ_F
                rw [hs] at hfalse; dsimp only [DAGResXorStep.clause] at hfalse
                rw [htrue] at hfalse; cases hfalse
              rw [hTF_empty, Finset.card_empty]; exact Nat.zero_le _
          | weaken idx C W =>
              -- Follow `.weaken` edge to `idx < u` with SAME `(rem + 1, F, θ)`!
              dsimp only [DAGResXorStep.isValid] at hstep_val
              rw [hs] at hstep_val; dsimp only at hstep_val
              generalize hprev : (π.steps.take u).map DAGResXorStep.clause = prevClauses at hstep_val
              cases hget_idx : prevClauses[idx]? with
              | none => rw [hget_idx] at hstep_val; cases hstep_val
              | some C₀ =>
                  rw [hget_idx] at hstep_val
                  have hlt : idx < u := by
                    have h1 := (List.getElem?_eq_some_iff.mp hget_idx).1
                    rw [← hprev, List.length_map, List.length_take] at h1
                    exact lt_of_lt_of_le h1 (Nat.min_le_left _ _)
                  have hC₀_eq : π.steps[idx].clause = C₀ := by
                    rw [← hprev] at hget_idx
                    have h2 := (List.getElem?_eq_some_iff.mp hget_idx).2
                    simpa [List.getElem_map, List.getElem_take] using h2
                  have hF_fals_idx : ∀ τ, linSysSat F τ → (π.steps[idx].clause).eval τ = false := by
                    intro τ hτ_F
                    cases hc0 : (π.steps[idx].clause).eval τ with
                    | false => rfl
                    | true =>
                        rw [hC₀_eq] at hc0
                        have hc := isLinWeakenCert_sound hstep_val hc0
                        have hbad := hF_fals τ hτ_F
                        rw [hs] at hbad; dsimp only [DAGResXorStep.clause] at hbad
                        rw [hc] at hbad; cases hbad
                  have hrec := ih_u idx hlt (by omega) F θ hF_Φ₀ hF_fals_idx hθ_nd hθ_disj hC_eq hbud
                  refine le_trans hrec (Nat.mul_le_mul_left _ (Finset.card_le_card fun τ hτ => ?_))
                  obtain ⟨hτ_TF, huEnd, hpath, hclF, hAend⟩ := Finset.mem_filter.mp hτ
                  have hwalk_eq : dagResXorWalk π (rem + 1) u τ = dagResXorWalk π (rem + 1) idx τ := by
                    conv_lhs => unfold dagResXorWalk
                    simp [hget_u, hs, hlt]
                  refine Finset.mem_filter.mpr ⟨hτ_TF, ?_⟩
                  rw [hwalk_eq]
                  exact ⟨huEnd, .weaken hu hlt hs hpath, hclF, hAend⟩
          | resolve l iL iR C =>
              -- **Resolution step:** extend `F` by `l.neg` (`iL`) and `l` (`iR`), apply `Lemma 4.4`!
              dsimp only [DAGResXorStep.isValid] at hstep_val
              rw [hs] at hstep_val; dsimp only at hstep_val
              generalize hprev : (π.steps.take u).map DAGResXorStep.clause = prevClauses at hstep_val
              cases hgetL : prevClauses[iL]? with
              | none => rw [hgetL] at hstep_val; cases hstep_val
              | some C₁ =>
                  cases hgetR : prevClauses[iR]? with
                  | none => rw [hgetL, hgetR] at hstep_val; cases hstep_val
                  | some C₂ =>
                      rw [hgetL, hgetR] at hstep_val
                      simp only [Bool.and_eq_true] at hstep_val
                      obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hstep_val
                      have hltL : iL < u := by
                        have h1 := (List.getElem?_eq_some_iff.mp hgetL).1
                        rw [← hprev, List.length_map, List.length_take] at h1
                        exact lt_of_lt_of_le h1 (Nat.min_le_left _ _)
                      have hltR : iR < u := by
                        have h1 := (List.getElem?_eq_some_iff.mp hgetR).1
                        rw [← hprev, List.length_map, List.length_take] at h1
                        exact lt_of_lt_of_le h1 (Nat.min_le_left _ _)
                      have hC₁_eq : π.steps[iL].clause = C₁ := by
                        rw [← hprev] at hgetL
                        have h2 := (List.getElem?_eq_some_iff.mp hgetL).2
                        simpa [List.getElem_map, List.getElem_take] using h2
                      have hC₂_eq : π.steps[iR].clause = C₂ := by
                        rw [← hprev] at hgetR
                        have h2 := (List.getElem?_eq_some_iff.mp hgetR).2
                        simpa [List.getElem_map, List.getElem_take] using h2
                      let FL := l.neg :: F
                      let FR := l :: F
                      have hspanL : linSysSpan FL = linSysSpan F ⊔ Submodule.span (ZMod 2) {f2VecToZMod2 l.vec} := by
                        rw [linSysSpan_cons]; rfl
                      have hspanR : linSysSpan FR = linSysSpan F ⊔ Submodule.span (ZMod 2) {f2VecToZMod2 l.vec} :=
                        linSysSpan_cons l F
                      -- Enumerate newly closed blocks `Δ := (Cl(L(F) ∪ {l.vec}) \ Cl(L(F))).toList`.
                      let newCl := plainClosure (linSysSpan F ⊔ Submodule.span (ZMod 2) {f2VecToZMod2 l.vec})
                      let ΔFin : Finset (Fin m) := newCl \ plainClosure (linSysSpan F)
                      let Δ : List (Fin m) := ΔFin.toList
                      let θ' := θ ++ Δ
                      have hCl_mono : plainClosure (linSysSpan F) ⊆ newCl :=
                        ei25_lemma11_plainClosure_mono le_sup_left
                      have hθ'_nd : θ'.Nodup := by
                        refine List.nodup_append.mpr ⟨hθ_nd, Finset.nodup_toList _, fun x hxθ y hyΔ hxy => ?_⟩
                        subst hxy
                        have hx_sdiff := Finset.mem_toList.mp hyΔ
                        exact (Finset.mem_sdiff.mp hx_sdiff).2 ((hC_eq x).mpr (Or.inr hxθ))
                      have hθ'_disj : ∀ x ∈ θ', x ∉ D.dom₀ := by
                        intro x hx
                        rcases List.mem_append.mp hx with hxθ | hxΔ
                        · exact hθ_disj x hxθ
                        · have hx_sdiff := Finset.mem_toList.mp hxΔ
                          intro hd
                          exact (Finset.mem_sdiff.mp hx_sdiff).2 ((hC_eq x).mpr (Or.inl hd))
                      have hC'_eq : ∀ i : Fin m, i ∈ newCl ↔ i ∈ D.dom₀ ∨ i ∈ θ' := by
                        intro i
                        simp only [θ', List.mem_append, Δ, Finset.mem_toList, ΔFin, Finset.mem_sdiff]
                        constructor
                        · intro hi
                          by_cases hiF : i ∈ plainClosure (linSysSpan F)
                          · rcases (hC_eq i).mp hiF with h1 | h2
                            · exact Or.inl h1
                            · exact Or.inr (Or.inl h2)
                          · exact Or.inr (Or.inr ⟨hi, hiF⟩)
                        · rintro (hd | hθ | ⟨hi, _⟩)
                          · exact hCl_mono ((hC_eq i).mpr (Or.inl hd))
                          · exact hCl_mono ((hC_eq i).mpr (Or.inr hθ))
                          · exact hi
                      -- Amortized-closure Lipschitz budget: `rem + |Cl~(L(F) ∪ {l})| ≤ w + |D.dom₀|`!
                      have hbud' : rem + (amortizedClosure (linSysSpan F ⊔
                          Submodule.span (ZMod 2) {f2VecToZMod2 l.vec})).card ≤ w + D.dom₀.card := by
                        obtain ⟨hsub_am, hsdiff_le⟩ :=
                          ei25_theorem21_amortizedClosure_lipschitz (linSysSpan F) (f2VecToZMod2 l.vec)
                        have hcard_am : (amortizedClosure (linSysSpan F ⊔
                            Submodule.span (ZMod 2) {f2VecToZMod2 l.vec})).card ≤
                            (amortizedClosure (linSysSpan F)).card + 1 := by
                          have h1 := Finset.card_sdiff_add_card_eq_card hsub_am
                          omega
                        omega
                      -- Verify `θ'.length ≤ w`, so `delayerBlacks D θ' ≤ c`!
                      have hθ'_len : θ'.length ≤ w := by
                        have h1 : (D.dom₀ ∪ θ'.toFinset).card = D.dom₀.card + θ'.length := by
                          rw [Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hθ'_nd]
                          rw [Finset.disjoint_left]
                          intro x hx1 hx2; exact hθ'_disj x (List.mem_toFinset.mp hx2) hx1
                        have h2 : newCl = D.dom₀ ∪ θ'.toFinset := by
                          ext i; simp [hC'_eq i]
                        have h3 := Finset.card_le_card (ei25_lemma26_plain_subset_amortized
                          (linSysSpan F ⊔ Submodule.span (ZMod 2) {f2VecToZMod2 l.vec}))
                        change newCl.card ≤ _ at h3
                        rw [h2, h1] at h3; omega
                      have hblacks_le : delayerBlacks D θ' ≤ c :=
                        D.black_bound θ' hθ'_nd hθ'_disj hθ'_len
                      have hblacks_add : delayerBlacks D θ' =
                          delayerBlacks D θ + delayerSuffixBlacks D θ Δ :=
                        delayerBlacks_append D θ Δ
                      -- Verify `FL ⊨ ¬C₁` and `FR ⊨ ¬C₂`.
                      have hFL_fals : ∀ τ, linSysSat FL τ → (π.steps[iL].clause).eval τ = false := by
                        intro τ hτ
                        rw [hC₁_eq]
                        cases hc1 : C₁.eval τ with
                        | false => rfl
                        | true =>
                            obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hc1
                            rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hsubL e he1) with heq | hmem
                            · have hln := hτ l.neg List.mem_cons_self
                              rw [of_decide_eq_true heq] at hea
                              rw [LinLit.eval_neg, hea] at hln; cases hln
                            · have hF_τ : linSysSat F τ := fun e' he' => hτ e' (List.mem_cons_of_mem _ he')
                              have hCf := hF_fals τ hF_τ
                              rw [hs] at hCf; dsimp only [DAGResXorStep.clause] at hCf
                              have hCt : C.eval τ = true :=
                                List.any_eq_true.mpr ⟨e, of_decide_eq_true hmem, hea⟩
                              rw [hCt] at hCf; cases hCf
                      have hFR_fals : ∀ τ, linSysSat FR τ → (π.steps[iR].clause).eval τ = false := by
                        intro τ hτ
                        rw [hC₂_eq]
                        cases hc2 : C₂.eval τ with
                        | false => rfl
                        | true =>
                            obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hc2
                            rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hsubR e he2) with heq | hmem
                            · have hl := hτ l List.mem_cons_self
                              rw [of_decide_eq_true heq, LinLit.eval_neg, hl] at hea; cases hea
                            · have hF_τ : linSysSat F τ := fun e' he' => hτ e' (List.mem_cons_of_mem _ he')
                              have hCf := hF_fals τ hF_τ
                              rw [hs] at hCf; dsimp only [DAGResXorStep.clause] at hCf
                              have hCt : C.eval τ = true :=
                                List.any_eq_true.mpr ⟨e, of_decide_eq_true hmem, hea⟩
                              rw [hCt] at hCf; cases hCf
                      -- Apply `ih_rem` to `iL` (`FL, θ'`) and `iR` (`FR, θ'`).
                      have hrecL := ih_rem iL (by omega) FL θ'
                        (fun τ hτ => hF_Φ₀ τ fun e he => hτ e (List.mem_cons_of_mem _ he))
                        hFL_fals hθ'_nd hθ'_disj (by rw [hspanL]; exact hC'_eq)
                        (by rw [hspanL]; exact hbud')
                      have hrecR := ih_rem iR (by omega) FR θ'
                        (fun τ hτ => hF_Φ₀ τ fun e he => hτ e (List.mem_cons_of_mem _ he))
                        hFR_fals hθ'_nd hθ'_disj (by rw [hspanR]; exact hC'_eq)
                        (by rw [hspanR]; exact hbud')
                      -- Apply `Lemma 4.4` to `F` with `C = plainClosure (linSysSpan F)`!
                      -- Note: fix `agreesOnBlocks D.dom₀ τ σ₀` by adding the unit equations for `D.dom₀`
                      -- into `F_dom := domSys ++ F`, which preserves `plainClosure` and `solSet`!
                      let domCoords : List (Fin (m * ℓ)) :=
                        (List.finRange (m * ℓ)).filter fun x => decide (blockOfVar x ∈ D.dom₀)
                      let domSys : List (LinLit (m * ℓ)) :=
                        domCoords.map fun x => ⟨f2Unit (m * ℓ) x, σ₀ x⟩
                      let F_dom : List (LinLit (m * ℓ)) := domSys ++ F
                      have hFdom_sat : ∀ τ, linSysSat F_dom τ ↔
                          linSysSat F τ ∧ agreesOnBlocks D.dom₀ τ σ₀ := fun τ => by
                        constructor
                        · intro h
                          refine ⟨fun e he => h e (List.mem_append_right _ he), fun x hx => ?_⟩
                          have hx_m : x ∈ domCoords :=
                            List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
                          have he_m : (⟨f2Unit (m * ℓ) x, σ₀ x⟩ : LinLit (m * ℓ)) ∈ F_dom :=
                            List.mem_append_left _ (List.mem_map.mpr ⟨x, hx_m, rfl⟩)
                          have hs' := h _ he_m
                          dsimp only [LinLit.eval] at hs'
                          rw [f2Dot_unit_left] at hs'
                          exact eq_of_beq hs'
                        · rintro ⟨hF, hag⟩ e he
                          rcases List.mem_append.mp he with heD | heF
                          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp heD
                            have hxD : blockOfVar x ∈ D.dom₀ := of_decide_eq_true (List.mem_filter.mp hx).2
                            dsimp only [LinLit.eval]; rw [f2Dot_unit_left, hag x hxD]
                            exact beq_self_eq_true _
                          · exact hF e heF
                      have hFdom_plain : plainClosure (linSysSpan F_dom) = plainClosure (linSysSpan F) := by
                        apply Finset.Subset.antisymm
                        · refine plainClosure_subset_of_safe ?_
                          have hrest_le : restrictSubspace (plainClosure (linSysSpan F)) (linSysSpan F_dom) ≤
                              restrictSubspace (plainClosure (linSysSpan F)) (linSysSpan F) := by
                            rintro _ ⟨f, hf, rfl⟩
                            have hspan_dom : linSysSpan F_dom ≤
                                LinearMap.ker (restrictFormLM (plainClosure (linSysSpan F))) ⊔ linSysSpan F := by
                              rw [linSysSpan, Submodule.span_le]
                              rintro _ ⟨⟨e, he⟩, rfl⟩
                              rcases List.mem_append.mp he with heD | heF
                              · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp heD
                                have hxD : blockOfVar x ∈ D.dom₀ := of_decide_eq_true (List.mem_filter.mp hx).2
                                have hxC : blockOfVar x ∈ plainClosure (linSysSpan F) :=
                                  (hC_eq _).mpr (Or.inl hxD)
                                refine Submodule.mem_sup_left ?_
                                rw [LinearMap.mem_ker]; ext y
                                simp only [restrictFormLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
                                by_cases hyC : blockOfVar y ∈ plainClosure (linSysSpan F)
                                · simp [hyC]
                                · simp only [hyC, ↓reduceIte, f2VecToZMod2, f2Unit, boolToZMod2]
                                  have hne : y ≠ x := fun h => hyC (h ▸ hxC)
                                  simp [hne]
                              · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨e, heF⟩, rfl⟩)
                            rcases Submodule.mem_sup.mp (hspan_dom hf) with ⟨g0, hg0, u0, hu0, rfl⟩
                            rw [map_add, LinearMap.mem_ker.mp hg0, zero_add]
                            exact ⟨u0, hu0, rfl⟩
                          exact fun U' hU' => plainClosure_safe (linSysSpan F) U' (hU'.trans hrest_le)
                        · refine ei25_lemma11_plainClosure_mono ?_
                          rw [linSysSpan, Submodule.span_le]
                          rintro _ ⟨⟨e, he⟩, rfl⟩
                          exact Submodule.subset_span ⟨⟨e, List.mem_append_right _ he⟩, rfl⟩
                      have hlem44 := tr24_lemma44_step_survival hg D F_dom θ Δ hθ'_nd hθ'_disj
                        (by rw [hFdom_plain]; exact hC_eq)
                      -- Match `TF` with `T_Fdom`, and `T'_Fdom` with `TFL ∪ TFR` (disjoint!).
                      let TFL : Finset (F2Vec (m * ℓ)) := Finset.univ.filter fun τ =>
                        linSysSat FL τ ∧ agreesOnBlocks D.dom₀ τ σ₀ ∧ delayerConsistent D θ' (projGadget g τ)
                      let TFR : Finset (F2Vec (m * ℓ)) := Finset.univ.filter fun τ =>
                        linSysSat FR τ ∧ agreesOnBlocks D.dom₀ τ σ₀ ∧ delayerConsistent D θ' (projGadget g τ)
                      have hTF_eq : TF = Finset.univ.filter fun τ =>
                          linSysSat F_dom τ ∧ delayerConsistent D θ (projGadget g τ) := by
                        ext τ; simp [TF, hFdom_sat, and_assoc]
                      have hT'_eq : (Finset.univ.filter fun τ =>
                          linSysSat F_dom τ ∧ delayerConsistent D θ' (projGadget g τ)).card =
                          TFL.card + TFR.card := by
                        rw [← Finset.card_union_of_disjoint]
                        · congr 1; ext τ
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                            TFL, TFR, hFdom_sat, FL, FR]
                          constructor
                          · rintro ⟨⟨hF, hag⟩, hcons⟩
                            cases hl : l.eval τ with
                            | false =>
                                left; refine ⟨fun e he => ?_, hag, hcons⟩
                                rcases List.mem_cons.mp he with rfl | heF
                                · rw [LinLit.eval_neg, hl]; rfl
                                · exact hF e heF
                            | true =>
                                right; refine ⟨fun e he => ?_, hag, hcons⟩
                                rcases List.mem_cons.mp he with rfl | heF
                                · exact hl
                                · exact hF e heF
                          · rintro (⟨hL, hag, hcons⟩ | ⟨hR, hag, hcons⟩)
                            · exact ⟨⟨fun e he => hL e (List.mem_cons_of_mem _ he), hag⟩, hcons⟩
                            · exact ⟨⟨fun e he => hR e (List.mem_cons_of_mem _ he), hag⟩, hcons⟩
                        · rw [Finset.disjoint_left]
                          intro τ h1 h2
                          have hl1 := (Finset.mem_filter.mp h1).2.1 l.neg List.mem_cons_self
                          have hl2 := (Finset.mem_filter.mp h2).2.1 l List.mem_cons_self
                          rw [LinLit.eval_neg, hl2] at hl1; cases hl1
                      -- Connect `GoodFL ∪ GoodFR ⊆ GoodF` (disjoint!).
                      let GoodFL : Finset (F2Vec (m * ℓ)) := TFL.filter fun τ =>
                        let uEnd := dagResXorWalk π rem iL τ
                        ∃ huEnd : uEnd < π.steps.length, HasResolvePath π iL uEnd rem ∧
                          (π.steps[uEnd].clause).eval τ = false ∧
                          A (restrictProjAssign g τ
                            (plainClosure (linSysSpan (π.steps[uEnd].clause.map LinLit.neg))))
                      let GoodFR : Finset (F2Vec (m * ℓ)) := TFR.filter fun τ =>
                        let uEnd := dagResXorWalk π rem iR τ
                        ∃ huEnd : uEnd < π.steps.length, HasResolvePath π iR uEnd rem ∧
                          (π.steps[uEnd].clause).eval τ = false ∧
                          A (restrictProjAssign g τ
                            (plainClosure (linSysSpan (π.steps[uEnd].clause.map LinLit.neg))))
                      have hGood_sum : GoodFL.card + GoodFR.card ≤ GoodF.card := by
                        rw [← Finset.card_union_of_disjoint]
                        · refine Finset.card_le_card fun τ hτ => ?_
                          rcases Finset.mem_union.mp hτ with hL | hR
                          · obtain ⟨hτL, huEnd, hpath, hclF, hAend⟩ := Finset.mem_filter.mp hL
                            obtain ⟨hFL_sat, hag, hcons'⟩ := (Finset.mem_filter.mp hτL).2
                            have hl_neg := hFL_sat l.neg List.mem_cons_self
                            have hl_f : l.eval τ = false := by
                              rw [LinLit.eval_neg] at hl_neg
                              cases h : l.eval τ with
                              | false => rfl
                              | true => rw [h] at hl_neg; cases hl_neg
                            have hτ_TF : τ ∈ TF := by
                              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                                fun e he => hFL_sat e (List.mem_cons_of_mem _ he), hag, hcons'.1,
                                fun idx hidx => ?_⟩
                              have hlt := idx.isLt
                              have htake : θ'.take idx.val = θ.take idx.val :=
                                List.take_append_of_le_length (le_of_lt hlt)
                              have hget : θ'.get ⟨idx.val, by simp [θ']; omega⟩ = θ.get idx := by
                                simp [θ', List.get_eq_getElem, List.getElem_append_left hlt]
                              have := hcons'.2 ⟨idx.val, by simp [θ']; omega⟩ (by rwa [htake, hget])
                              rw [htake, hget] at this; exact this
                            have hwalk_eq : dagResXorWalk π (rem + 1) u τ = dagResXorWalk π rem iL τ := by
                              conv_lhs => unfold dagResXorWalk
                              simp [hget_u, hs, hltL, hltR, hl_f]
                            refine Finset.mem_filter.mpr ⟨hτ_TF, ?_⟩
                            rw [hwalk_eq]
                            exact ⟨huEnd, .resolveL hu hltL hltR hs hpath, hclF, hAend⟩
                          · obtain ⟨hτR, huEnd, hpath, hclF, hAend⟩ := Finset.mem_filter.mp hR
                            obtain ⟨hFR_sat, hag, hcons'⟩ := (Finset.mem_filter.mp hτR).2
                            have hl_t := hFR_sat l List.mem_cons_self
                            have hτ_TF : τ ∈ TF := by
                              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                                fun e he => hFR_sat e (List.mem_cons_of_mem _ he), hag, hcons'.1,
                                fun idx hidx => ?_⟩
                              have hlt := idx.isLt
                              have htake : θ'.take idx.val = θ.take idx.val :=
                                List.take_append_of_le_length (le_of_lt hlt)
                              have hget : θ'.get ⟨idx.val, by simp [θ']; omega⟩ = θ.get idx := by
                                simp [θ', List.get_eq_getElem, List.getElem_append_left hlt]
                              have := hcons'.2 ⟨idx.val, by simp [θ']; omega⟩ (by rwa [htake, hget])
                              rw [htake, hget] at this; exact this
                            have hwalk_eq : dagResXorWalk π (rem + 1) u τ = dagResXorWalk π rem iR τ := by
                              conv_lhs => unfold dagResXorWalk
                              simp [hget_u, hs, hltL, hltR, hl_t]
                            refine Finset.mem_filter.mpr ⟨hτ_TF, ?_⟩
                            rw [hwalk_eq]
                            exact ⟨huEnd, .resolveR hu hltL hltR hs hpath, hclF, hAend⟩
                        · rw [Finset.disjoint_left]
                          intro τ h1 h2
                          have hL := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1 l.neg List.mem_cons_self
                          have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1 l List.mem_cons_self
                          rw [LinLit.eval_neg, hR] at hL; cases hL
                      -- Combine `hlem44` + `hrecL` + `hrecR` + `hGood_sum`!
                      have hrem_eq : c - delayerBlacks D θ =
                          delayerSuffixBlacks D θ Δ + (c - delayerBlacks D θ') := by omega
                      rw [hTF_eq, hrem_eq, Nat.mul_add, pow_add]
                      calc
                        (Finset.univ.filter fun τ =>
                            linSysSat F_dom τ ∧ delayerConsistent D θ (projGadget g τ)).card
                          ≤ 2 ^ ((ℓ - 1) * delayerSuffixBlacks D θ Δ) * (TFL.card + TFR.card) := by
                            rw [← hT'_eq]; exact hlem44
                        _ ≤ 2 ^ ((ℓ - 1) * delayerSuffixBlacks D θ Δ) *
                            (2 ^ ((ℓ - 1) * (c - delayerBlacks D θ')) * GoodFL.card +
                             2 ^ ((ℓ - 1) * (c - delayerBlacks D θ')) * GoodFR.card) :=
                            Nat.mul_le_mul_left _ (Nat.add_le_add hrecL hrecR)
                        _ = 2 ^ ((ℓ - 1) * delayerSuffixBlacks D θ Δ) *
                            2 ^ ((ℓ - 1) * (c - delayerBlacks D θ')) *
                            (GoodFL.card + GoodFR.card) := by ring
                        _ ≤ 2 ^ ((ℓ - 1) * delayerSuffixBlacks D θ Δ) *
                            2 ^ ((ℓ - 1) * (c - delayerBlacks D θ')) * GoodF.card :=
                            Nat.mul_le_mul_left _ hGood_sum
  -- Instantiate `hind` at `(t, u₀, Φ₀, [])`!
  have hΦ₀_fals : ∀ τ, linSysSat Φ₀ τ → (π.steps[u₀].clause).eval τ = false := by
    intro τ hτ
    cases hc : (π.steps[u₀].clause).eval τ with
    | false => rfl
    | true =>
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hc
        have hln := hτ l.neg (List.mem_map.mpr ⟨l, hl, rfl⟩)
        rw [LinLit.eval_neg, hlt] at hln; cases hln
  have h0 := hind t u₀ hu₀ Φ₀ [] (fun _ h => h) hΦ₀_fals List.nodup_nil (fun _ h => by cases h)
    (fun i => by rw [hdom₀_eq]; simp) ht_budget
  have hblacks0 : delayerBlacks D [] = 0 := by simp [delayerBlacks]
  rw [hblacks0, Nat.sub_zero] at h0
  have hSol₀_eq : Sol₀ = Finset.univ.filter fun τ =>
      linSysSat Φ₀ τ ∧ agreesOnBlocks D.dom₀ τ σ₀ ∧ delayerConsistent D [] (projGadget g τ) := by
    have hdom₀_eq' : plainClosure (linSysSpan Φ₀) = D.dom₀ := hdom₀_eq
    ext τ
    simp only [Sol₀, mem_solSet_iff, hdom₀_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hsat, hag⟩
      refine ⟨hsat, hag, fun i hi => ?_, fun idx => Fin.elim0 idx⟩
      have hproj : projGadget g τ i = projGadget g σ₀ i := by
        unfold projGadget; congr 1; funext j
        exact hag (blockVar m ℓ i j) (by rwa [blockOfVar_blockVar])
      rw [hproj]; exact hσ₀_ρ₀ i hi
    · rintro ⟨hsat, hag, _⟩; exact ⟨hsat, hag⟩
  have hGood_eq : Good = (Finset.univ.filter fun τ =>
      linSysSat Φ₀ τ ∧ agreesOnBlocks D.dom₀ τ σ₀ ∧ delayerConsistent D [] (projGadget g τ)).filter
      fun τ =>
        let uEnd := dagResXorWalk π t u₀ τ
        ∃ huEnd : uEnd < π.steps.length, HasResolvePath π u₀ uEnd t ∧
          (π.steps[uEnd].clause).eval τ = false ∧
          A (restrictProjAssign g τ
              (plainClosure (linSysSpan (π.steps[uEnd].clause.map LinLit.neg)))) := by
    dsimp only [Good]; rw [← hSol₀_eq]
  rw [hSol₀_eq, hGood_eq]
  exact h0

end TwoStiflingRandomWalk

end PNP.EI25TwoStiflingRandomWalkCore
