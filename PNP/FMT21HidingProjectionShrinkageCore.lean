/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FMT21FormulaBalanceAndFixingCore
import PNP.FMT21HidingProjectionBase
import PNP.Hastad98FormulaShrinkCore
import PNP.KRWBlockCompositionCore

/-!
# Khrapchenko, Min-Entropy Khrapchenko, and Soft-Adversary Measures (`FMT '21`, §§6–7.1)

This module formalizes the complexity measures and soft-adversary reduction from
Yuval Filmus, Or Meir, and Avishay Tal, *Shrinkage under Random Projections, and Cubic
Formula Lower Bounds for `AC⁰`* (*ITCS 2021*,
https://doi.org/10.4230/LIPIcs.ITCS.2021.89 ; ECCC TR20-180,
https://eccc.weizmann.ac.il/report/2020/180/ ):

1. **Khrapchenko and Auxiliary Min-Degree (`Section 1`, `§6.1`, Appendix B):**
   - Formalizes `khrEdgeSet`, `khrBound`, and `khrMin`, proving `Claim B.1`
     (`fmt21_claimB1_khr_le_four_khrMin`: `Khr(f) / 4 ≤ Khr_min(f)`).
2. **Min-Entropy Khrapchenko & Unweighted Adversary (`Section 2`, `§6.2–6.3`, Appendix B):**
   - Formalizes `IsKhrHInfWitness`, `khrHInf`, `advU`, proving `Proposition 6.4`
     (`fmt21_prop6_4_khr_hinf`: `Khr(f) / 4 ≤ KhrH∞(f) ≤ Khr(f)`) and
     `Proposition 6.9` (`fmt21_prop6_9_khr_advU`: `Khr(f) / 4 ≤ Adv_u(f)`).
3. **Soft-Adversary Bound, Lifting, and Hiding Extraction (`Section 3`, `§6.4`, `Lemma 6.14`):**
   - Formalizes `IsAdvWitness`, `advS`, proving `advS_le_sq` (`Adv_s ≤ n²`),
     `fmt21_lemma6_11_advU_le_advS` (`Adv_u ≤ Adv_s`),
     `fmt21_lemma6_12_khrHInf_le_advS` (`KhrH∞ ≤ Adv_s` over arbitrary binary encodings),
     and `fmt21_lemma6_14_witness` / `fmt21_lemma6_14_approx` (`q₀ * q₁ * Adv_s ≤ 1`).
4. **`KRW` Block-Composition Shrinkage Bridges (`Section 4`, `§7.1`):**
   - Combines `blockProjJoin`, `Remark 4.9`, and `fmt21_cor4_6_combined` to derive
     `fmt21_krw_raw_bound` and `fmt21_krw_sup_bound` cleanly for downstream `AC⁰` proofs.
-/

set_option autoImplicit false

namespace PNP.FMT21HidingProjectionShrinkageCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.Hastad98FormulaShrinkCore
  (DMFormula minLeafSize exists_minimal_dmFormula minLeafSize_le_leafSize)
open PNP.KRWBlockCompositionCore (NonConstant blockIdx blockSlice blockJoin blockSlice_blockJoin blockComp)
open PNP.FMT21FormulaBalanceAndFixingCore (FinDist ProjAtom Projection)
open PNP.FMT21HidingProjectionBase
  (IsHidingProj fmt21_cor4_6_combined blockProjPack blockProjJoin
   blockProjJoin_maxVars_one blockProjJoin_isHiding blockProjPack_blockComp_minLeafSize_ge)

/-! ## Section 1: Fast Distribution Helpers, Khrapchenko, and `Claim B.1` -/

section KhrapchenkoMeasures

private theorem exists_pos_prob {α : Type*} [Fintype α] (D : FinDist α) :
    ∃ a : α, 0 < D.prob a := by
  by_contra hall
  push Not at hall
  have h0 : ∑ a : α, D.prob a = 0 :=
    Finset.sum_eq_zero (fun a _ => le_antisymm (hall a) (D.nonneg a))
  linarith [D.sum_eq_one]

private theorem probOf_ge_prob_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (D : FinDist (α × β)) (a : α) (b : β) :
    D.prob (a, b) ≤ D.probOf (fun ab => ab.1 = a) := by
  unfold FinDist.probOf
  have hmem : (a, b) ∈ (Finset.univ : Finset (α × β)) := Finset.mem_univ _
  have hs := Finset.single_le_sum
    (f := fun ab : α × β => if ab.1 = a then D.prob ab else 0)
    (fun ab _ => by by_cases h : ab.1 = a <;> simp [h, D.nonneg ab]) hmem
  simpa only [↓reduceIte] using hs

private theorem probOf_ge_prob_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FinDist (α × β)) (a : α) (b : β) :
    D.prob (a, b) ≤ D.probOf (fun ab => ab.2 = b) := by
  unfold FinDist.probOf
  have hmem : (a, b) ∈ (Finset.univ : Finset (α × β)) := Finset.mem_univ _
  have hs := Finset.single_le_sum
    (f := fun ab : α × β => if ab.2 = b then D.prob ab else 0)
    (fun ab _ => by by_cases h : ab.2 = b <;> simp [h, D.nonneg ab]) hmem
  simpa only [↓reduceIte] using hs

private theorem probOf_fst_le_sum_diff {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist ((Fin r → α) × (Fin r → α)))
    (hdiff : ∀ ab : (Fin r → α) × (Fin r → α), 0 < D.prob ab → ab.1 ≠ ab.2)
    (a₀ : Fin r → α) :
    D.probOf (fun ab => ab.1 = a₀) ≤
      ∑ i : Fin r, D.probOf (fun ab => ab.1 = a₀ ∧ ab.1 i ≠ ab.2 i) := by
  unfold FinDist.probOf
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ab _
  by_cases hp : 0 < D.prob ab
  · by_cases ha1 : ab.1 = a₀
    · have hex : ∃ i : Fin r, ab.1 i ≠ ab.2 i := by
        by_contra hall
        push Not at hall
        exact hdiff ab hp (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hterm : (if ab.1 = a₀ then D.prob ab else 0) =
          (if ab.1 = a₀ ∧ ab.1 i ≠ ab.2 i then D.prob ab else 0) := by
        by_cases h1 : ab.1 = a₀ <;> by_cases h2 : ab.1 i ≠ ab.2 i <;> simp_all
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun i' : Fin r => if ab.1 = a₀ ∧ ab.1 i' ≠ ab.2 i' then D.prob ab else 0)
        (fun i' _ => by split_ifs <;> [exact D.nonneg ab; exact le_rfl])
        (Finset.mem_univ i)
    · simp only [ha1, ↓reduceIte, false_and, Finset.sum_const_zero, le_rfl]
  · have h0 : D.prob ab = 0 := le_antisymm (le_of_not_gt hp) (D.nonneg ab)
    simp [h0]

private theorem bool_eq_of_ne_both {x y z : Bool} (h1 : x ≠ y) (h2 : x ≠ z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Cut-edge set `E(A, B)` of pairs `(a, b) ∈ A × B` differing on a unique coordinate (`Def 6.1`). -/
def khrEdgeSet {n : Nat} (A B : Finset (Assignment n)) :
    Finset (Assignment n × Assignment n) :=
  (A ×ˢ B).filter (fun p => ∃ i : Fin n, p.1 i ≠ p.2 i ∧ ∀ j : Fin n, p.1 j ≠ p.2 j → j = i)

private theorem khrEdgeSet_mem_iff {n : Nat} {A B : Finset (Assignment n)}
    {p : Assignment n × Assignment n} :
    p ∈ khrEdgeSet A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ ∃! i : Fin n, p.1 i ≠ p.2 i := by
  simp only [khrEdgeSet, Finset.mem_filter, Finset.mem_product, ExistsUnique]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem khrEdgeSet_swap {n : Nat} (A B : Finset (Assignment n)) :
    khrEdgeSet B A = (khrEdgeSet A B).image Prod.swap := by
  ext ⟨b, a⟩
  simp only [khrEdgeSet_mem_iff, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hb, ha, i, hi, huniq⟩
    exact ⟨a, b, ⟨ha, hb, i, hi.symm, fun j hj => huniq j hj.symm⟩, rfl, rfl⟩
  · rintro ⟨a', b', ⟨ha', hb', i, hi, huniq⟩, rfl, rfl⟩
    exact ⟨hb', ha', i, hi.symm, fun j hj => huniq j hj.symm⟩

private theorem khrEdgeSet_swap_card {n : Nat} (A B : Finset (Assignment n)) :
    (khrEdgeSet B A).card = (khrEdgeSet A B).card := by
  rw [khrEdgeSet_swap, Finset.card_image_of_injective _ Prod.swap_injective]

private theorem khrEdgeSet_singleton_left_card {n : Nat}
    (a : Assignment n) (B : Finset (Assignment n)) :
    (khrEdgeSet {a} B).card ≤ n := by
  have hsub : khrEdgeSet {a} B ⊆
      (Finset.univ : Finset (Fin n)).image (fun i => (a, Function.update a i (!(a i)))) := by
    intro ⟨a', b'⟩ hm
    obtain ⟨ha'm, _, i, _, huniq⟩ := khrEdgeSet_mem_iff.mp hm
    have ha' : a' = a := Finset.mem_singleton.mp ha'm
    subst ha'
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    ext1
    · rfl
    · funext k
      by_cases hk : k = i
      · subst hk; cases h : a' k <;> cases h' : b' k <;> simp_all
      · dsimp only
        rw [Function.update_of_ne hk]
        by_contra hne; exact hk (huniq k hne)
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

private theorem khrEdgeSet_singleton_right_card {n : Nat}
    (A : Finset (Assignment n)) (b : Assignment n) :
    (khrEdgeSet A {b}).card ≤ n := by
  rw [← khrEdgeSet_swap_card]
  exact khrEdgeSet_singleton_left_card b A

private theorem khrEdgeSet_sum_left {n : Nat} (A B : Finset (Assignment n)) :
    (khrEdgeSet A B).card = ∑ a ∈ A, (khrEdgeSet {a} B).card := by
  have hpart : khrEdgeSet A B = A.biUnion (fun a => khrEdgeSet {a} B) := by
    ext ⟨a, b⟩
    simp only [khrEdgeSet_mem_iff, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hb, hu⟩; exact ⟨a, ha, rfl, hb, hu⟩
    · rintro ⟨a₁, ha₁, rfl, hb, hu⟩; exact ⟨ha₁, hb, hu⟩
  rw [hpart, Finset.card_biUnion]
  intro a₁ _ a₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  rintro ⟨a, b⟩ hm₁ hm₂
  have h1 : a = a₁ := Finset.mem_singleton.mp (khrEdgeSet_mem_iff.mp hm₁).1
  have h2 : a = a₂ := Finset.mem_singleton.mp (khrEdgeSet_mem_iff.mp hm₂).1
  exact hne (h1.symm.trans h2)

private theorem khrEdgeSet_sum_right {n : Nat} (A B : Finset (Assignment n)) :
    (khrEdgeSet A B).card = ∑ b ∈ B, (khrEdgeSet A {b}).card := by
  rw [← khrEdgeSet_swap_card, khrEdgeSet_sum_left]
  apply Finset.sum_congr rfl
  intro b _
  exact khrEdgeSet_swap_card A {b}

private theorem khrEdgeSet_erase_left {n : Nat} (a : Assignment n) (A B : Finset (Assignment n))
    (ha : a ∈ A) :
    (khrEdgeSet {a} B).card + (khrEdgeSet (A.erase a) B).card = (khrEdgeSet A B).card := by
  rw [khrEdgeSet_sum_left A B, khrEdgeSet_sum_left (A.erase a) B]
  exact Finset.add_sum_erase A (fun x => (khrEdgeSet {x} B).card) ha

private theorem khrEdgeSet_erase_right {n : Nat} (b : Assignment n) (A B : Finset (Assignment n))
    (hb : b ∈ B) :
    (khrEdgeSet A {b}).card + (khrEdgeSet A (B.erase b)).card = (khrEdgeSet A B).card := by
  rw [← khrEdgeSet_swap_card A {b}, ← khrEdgeSet_swap_card A (B.erase b),
    ← khrEdgeSet_swap_card A B]
  exact khrEdgeSet_erase_left b B A hb

/-- Classical Khrapchenko ratio `|E(A, B)|² / (|A| * |B|)` over `ℚ` (`TR20-180 Def 6.1`). -/
def khrBoundRat {n : Nat} (A B : Finset (Assignment n)) : ℚ :=
  if (A.card : ℚ) * (B.card : ℚ) = 0 then 0
  else ((khrEdgeSet A B).card : ℚ) ^ 2 / ((A.card : ℚ) * (B.card : ℚ))

private theorem khrBoundRat_comm {n : Nat} (A B : Finset (Assignment n)) :
    khrBoundRat A B = khrBoundRat B A := by
  simp only [khrBoundRat, mul_comm (A.card : ℚ) (B.card : ℚ), khrEdgeSet_swap_card]

/-- Classical Khrapchenko complexity `Khr(f)` (`TR20-180 Def 6.1`). -/
noncomputable def khrBound {n : Nat} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ (A B : Finset (Assignment n)),
    (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧ r = (khrBoundRat A B : ℝ) }

/-- Auxiliary minimum-degree Khrapchenko measure `Khr_min(f)` (`TR20-180 Appendix B`). -/
noncomputable def khrMin {n : Nat} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ (A B : Finset (Assignment n)) (dA dB : Nat),
    A.Nonempty ∧ B.Nonempty ∧
    (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧
    (∀ a ∈ A, dA ≤ (khrEdgeSet {a} B).card) ∧
    (∀ b ∈ B, dB ≤ (khrEdgeSet A {b}).card) ∧
    r = ((dA * dB : Nat) : ℝ) }

private theorem khrBound_bddAbove {n : Nat} (f : Assignment n → Bool) :
    BddAbove { r : ℝ | ∃ (A B : Finset (Assignment n)),
      (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧ r = (khrBoundRat A B : ℝ) } := by
  refine ⟨(n : ℝ) ^ 2, ?_⟩
  rintro r ⟨A, B, _, _, rfl⟩
  dsimp only [khrBoundRat]
  by_cases h0 : (A.card : ℚ) * (B.card : ℚ) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hA : (khrEdgeSet A B).card ≤ A.card * n := by
      rw [khrEdgeSet_sum_left]
      calc ∑ a ∈ A, (khrEdgeSet {a} B).card ≤ ∑ _a ∈ A, n :=
            Finset.sum_le_sum (fun a _ => khrEdgeSet_singleton_left_card a B)
        _ = A.card * n := by simp
    have hB : (khrEdgeSet A B).card ≤ B.card * n := by
      rw [khrEdgeSet_sum_right]
      calc ∑ b ∈ B, (khrEdgeSet A {b}).card ≤ ∑ _b ∈ B, n :=
            Finset.sum_le_sum (fun b _ => khrEdgeSet_singleton_right_card A b)
        _ = B.card * n := by simp
    have hsq : (khrEdgeSet A B).card ^ 2 ≤ A.card * B.card * n ^ 2 := by
      have hm := Nat.mul_le_mul hA hB
      nlinarith
    have hden_pos : (0 : ℚ) < (A.card : ℚ) * (B.card : ℚ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hrat : ((khrEdgeSet A B).card : ℚ) ^ 2 / ((A.card : ℚ) * (B.card : ℚ)) ≤ (n : ℚ) ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      have hsq_q : ((khrEdgeSet A B).card : ℚ) ^ 2 ≤ (A.card : ℚ) * (B.card : ℚ) * (n : ℚ) ^ 2 := by
        exact_mod_cast hsq
      linarith
    exact_mod_cast hrat

private theorem khrMin_bddAbove {n : Nat} (f : Assignment n → Bool) :
    BddAbove { r : ℝ | ∃ (A B : Finset (Assignment n)) (dA dB : Nat),
      A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧
      (∀ a ∈ A, dA ≤ (khrEdgeSet {a} B).card) ∧
      (∀ b ∈ B, dB ≤ (khrEdgeSet A {b}).card) ∧
      r = ((dA * dB : Nat) : ℝ) } := by
  refine ⟨(n : ℝ) ^ 2, ?_⟩
  rintro r ⟨A, B, dA, dB, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hdA, hdB, rfl⟩
  have h1 : dA ≤ n := le_trans (hdA a ha) (khrEdgeSet_singleton_left_card a B)
  have h2 : dB ≤ n := le_trans (hdB b hb) (khrEdgeSet_singleton_right_card A b)
  have hm : dA * dB ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h2
  exact_mod_cast hm

private theorem khrMin_nonneg {n : Nat} (f : Assignment n → Bool) : 0 ≤ khrMin f := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, dA, dB, _, _, _, _, _, _, rfl⟩
  positivity

private theorem khrBoundRat_erase_le (E d A B : Nat) (hA2 : 2 ≤ A) (hdle : d ≤ E)
    (hlt : 2 * A * d < E) (hB : 0 < B) :
    (E : ℚ) ^ 2 / ((A : ℚ) * (B : ℚ)) ≤
      ((E - d : Nat) : ℚ) ^ 2 / (((A - 1 : Nat) : ℚ) * (B : ℚ)) := by
  have hApos : (0 : ℚ) < A := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℚ) < B := by exact_mod_cast hB
  have hA1pos : (0 : ℚ) < ((A - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < A - 1)
  have hA1q : ((A - 1 : Nat) : ℚ) = (A : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
  have hEdq : ((E - d : Nat) : ℚ) = (E : ℚ) - (d : ℚ) := Nat.cast_sub hdle
  rw [div_le_div_iff₀ (mul_pos hApos hBpos) (mul_pos hA1pos hBpos), hA1q, hEdq]
  have hltq : 2 * (A : ℚ) * (d : ℚ) < (E : ℚ) := by exact_mod_cast hlt
  have hE0 : (0 : ℚ) ≤ (E : ℚ) := Nat.cast_nonneg E
  have hA0 : (0 : ℚ) ≤ (A : ℚ) := Nat.cast_nonneg A
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  have hcore : 0 ≤ (E : ℚ) * ((E : ℚ) - 2 * (A : ℚ) * (d : ℚ)) + (A : ℚ) * (d : ℚ) ^ 2 := by
    nlinarith [sq_nonneg (d : ℚ)]
  have hid : ((E : ℚ) - (d : ℚ)) ^ 2 * ((A : ℚ) * (B : ℚ)) -
      (E : ℚ) ^ 2 * (((A : ℚ) - 1) * (B : ℚ)) =
      (B : ℚ) * ((E : ℚ) * ((E : ℚ) - 2 * (A : ℚ) * (d : ℚ)) + (A : ℚ) * (d : ℚ) ^ 2) := by
    ring
  have hprod : 0 ≤ (B : ℚ) * ((E : ℚ) * ((E : ℚ) - 2 * (A : ℚ) * (d : ℚ)) +
      (A : ℚ) * (d : ℚ) ^ 2) := mul_nonneg (le_of_lt hBpos) hcore
  linarith

private theorem khrBound_le_four_mul_khrMin_aux {n : Nat} (f : Assignment n → Bool) :
    ∀ (N : Nat) (A B : Finset (Assignment n)),
      A.card + B.card ≤ N → A.Nonempty → B.Nonempty →
      (∀ a ∈ A, f a = true) → (∀ b ∈ B, f b = false) →
      (khrBoundRat A B : ℝ) / 4 ≤ khrMin f := by
  intro N
  induction N with
  | zero =>
      intro A _ hN hA _ _ _
      have := hA.card_pos
      omega
  | succ N ih =>
      intro A B hN hA hB hfA hfB
      by_cases hE0 : (khrEdgeSet A B).card = 0
      · have hk0 : khrBoundRat A B = 0 := by simp [khrBoundRat, hE0]
        rw [hk0, Rat.cast_zero, zero_div]
        exact khrMin_nonneg f
      · by_cases hbadA : ∃ a ∈ A, 2 * A.card * (khrEdgeSet {a} B).card < (khrEdgeSet A B).card
        · obtain ⟨a, haA, hlt⟩ := hbadA
          have hA2 : 2 ≤ A.card := by
            by_contra hlt2
            have hA1 : A.card = 1 := by have := hA.card_pos; omega
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
            have hax : a = x := Finset.mem_singleton.mp haA
            subst hax
            simp only [Finset.card_singleton, mul_one] at hlt
            omega
          let A' := A.erase a
          have hA'ne : A'.Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem haA]; omega
          have hcard' : A'.card + B.card ≤ N := by
            rw [Finset.card_erase_of_mem haA]; omega
          have hmon : khrBoundRat A B ≤ khrBoundRat A' B := by
            have hApos : (0 : ℚ) < A.card := by exact_mod_cast hA.card_pos
            have hBpos : (0 : ℚ) < B.card := by exact_mod_cast hB.card_pos
            have hA'pos : (0 : ℚ) < A'.card := by exact_mod_cast hA'ne.card_pos
            have hEsub := khrEdgeSet_erase_left a A B haA
            have hEsub' : (khrEdgeSet {a} B).card + (khrEdgeSet A' B).card = (khrEdgeSet A B).card := hEsub
            have hdle : (khrEdgeSet {a} B).card ≤ (khrEdgeSet A B).card := by omega
            have hA'card : A'.card = A.card - 1 := Finset.card_erase_of_mem haA
            have hEcard : (khrEdgeSet A' B).card =
                (khrEdgeSet A B).card - (khrEdgeSet {a} B).card := by omega
            dsimp only [khrBoundRat]
            have hden1 : (A.card : ℚ) * (B.card : ℚ) ≠ 0 := ne_of_gt (mul_pos hApos hBpos)
            have hden2 : (A'.card : ℚ) * (B.card : ℚ) ≠ 0 := ne_of_gt (mul_pos hA'pos hBpos)
            simp only [hden1, hden2, ↓reduceIte]
            rw [hA'card, hEcard]
            exact khrBoundRat_erase_le (khrEdgeSet A B).card (khrEdgeSet {a} B).card
              A.card B.card hA2 hdle hlt hB.card_pos
          exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hmon) (by norm_num))
            (ih A' B hcard' hA'ne hB (fun x hx => hfA x (Finset.mem_of_mem_erase hx)) hfB)
        · by_cases hbadB : ∃ b ∈ B, 2 * B.card * (khrEdgeSet A {b}).card < (khrEdgeSet A B).card
          · obtain ⟨b, hbB, hlt⟩ := hbadB
            have hB2 : 2 ≤ B.card := by
              by_contra hlt2
              have hB1 : B.card = 1 := by have := hB.card_pos; omega
              obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB1
              have hby : b = y := Finset.mem_singleton.mp hbB
              subst hby
              simp only [Finset.card_singleton, mul_one] at hlt
              omega
            let B' := B.erase b
            have hB'ne : B'.Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hbB]; omega
            have hcard' : A.card + B'.card ≤ N := by
              rw [Finset.card_erase_of_mem hbB]; omega
            have hmon : khrBoundRat A B ≤ khrBoundRat A B' := by
              rw [khrBoundRat_comm A B, khrBoundRat_comm A B']
              have hApos : (0 : ℚ) < A.card := by exact_mod_cast hA.card_pos
              have hBpos : (0 : ℚ) < B.card := by exact_mod_cast hB.card_pos
              have hB'pos : (0 : ℚ) < B'.card := by exact_mod_cast hB'ne.card_pos
              have hEsub := khrEdgeSet_erase_right b A B hbB
              have hEsub' : (khrEdgeSet A {b}).card + (khrEdgeSet A B').card = (khrEdgeSet A B).card := hEsub
              have hdle : (khrEdgeSet A {b}).card ≤ (khrEdgeSet A B).card := by omega
              have hB'card : B'.card = B.card - 1 := Finset.card_erase_of_mem hbB
              have hEcard : (khrEdgeSet B' A).card =
                  (khrEdgeSet A B).card - (khrEdgeSet A {b}).card := by
                rw [khrEdgeSet_swap_card]; omega
              dsimp only [khrBoundRat]
              have hden1 : (B.card : ℚ) * (A.card : ℚ) ≠ 0 := ne_of_gt (mul_pos hBpos hApos)
              have hden2 : (B'.card : ℚ) * (A.card : ℚ) ≠ 0 := ne_of_gt (mul_pos hB'pos hApos)
              simp only [hden1, hden2, ↓reduceIte]
              rw [hB'card, hEcard, khrEdgeSet_swap_card]
              exact khrBoundRat_erase_le (khrEdgeSet A B).card (khrEdgeSet A {b}).card
                B.card A.card hB2 hdle hlt hA.card_pos
            exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hmon) (by norm_num))
              (ih A B' hcard' hA hB'ne hfA (fun y hy => hfB y (Finset.mem_of_mem_erase hy)))
          · push Not at hbadA hbadB
            let dA : Nat := A.inf' hA (fun a => (khrEdgeSet {a} B).card)
            let dB : Nat := B.inf' hB (fun b => (khrEdgeSet A {b}).card)
            obtain ⟨a₀, ha₀, hda₀⟩ := Finset.exists_mem_eq_inf' hA (fun a => (khrEdgeSet {a} B).card)
            obtain ⟨b₀, hb₀, hdb₀⟩ := Finset.exists_mem_eq_inf' hB (fun b => (khrEdgeSet A {b}).card)
            have hEA : (khrEdgeSet A B).card ≤ 2 * A.card * dA := by
              rw [show dA = (khrEdgeSet {a₀} B).card from hda₀]; exact hbadA a₀ ha₀
            have hEB : (khrEdgeSet A B).card ≤ 2 * B.card * dB := by
              rw [show dB = (khrEdgeSet A {b₀}).card from hdb₀]; exact hbadB b₀ hb₀
            have hsq : (khrEdgeSet A B).card ^ 2 ≤ 4 * A.card * B.card * (dA * dB) := by
              have hm := Nat.mul_le_mul hEA hEB
              linarith
            have hk_le : (khrBoundRat A B : ℝ) / 4 ≤ ((dA * dB : Nat) : ℝ) := by
              have hden : (A.card : ℚ) * (B.card : ℚ) ≠ 0 := by
                have hA0 : (A.card : ℚ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
                have hB0 : (B.card : ℚ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
                exact mul_ne_zero hA0 hB0
              dsimp only [khrBoundRat]
              simp only [hden, ↓reduceIte, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul]
              rw [div_div, div_le_iff₀ (by
                have ha0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
                have hb0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
                positivity)]
              have hsq_r : ((khrEdgeSet A B).card : ℝ) ^ 2 ≤
                  4 * (A.card : ℝ) * (B.card : ℝ) * ((dA * dB : Nat) : ℝ) := by exact_mod_cast hsq
              linarith
            refine le_trans hk_le (le_csSup (khrMin_bddAbove f) ?_)
            exact ⟨A, B, dA, dB, hA, hB, hfA, hfB,
              fun a ha => Finset.inf'_le (fun x => (khrEdgeSet {x} B).card) ha,
              fun b hb => Finset.inf'_le (fun y => (khrEdgeSet A {y}).card) hb, rfl⟩

/-- **Claim B.1 (`TR20-180` Appendix B):** `Khr(f) / 4 ≤ Khr_min(f)`. -/
theorem fmt21_claimB1_khr_le_four_khrMin {n : Nat} (f : Assignment n → Bool) :
    khrBound f / 4 ≤ khrMin f := by
  by_cases hne : ∃ r, r ∈ { r : ℝ | ∃ (A B : Finset (Assignment n)),
      (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧ r = (khrBoundRat A B : ℝ) }
  · rw [div_le_iff₀ (by norm_num)]
    apply csSup_le hne
    rintro r ⟨A, B, hfA, hfB, rfl⟩
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · have h1 := khrBound_le_four_mul_khrMin_aux f (A.card + B.card) A B le_rfl hA hB hfA hfB
      linarith
    · simp only [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      simp only [khrBoundRat, Finset.card_empty, CharP.cast_eq_zero, mul_zero, ↓reduceIte,
        Rat.cast_zero]
      linarith [khrMin_nonneg f]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [khrBoundRat, Finset.card_empty, CharP.cast_eq_zero, zero_mul, ↓reduceIte,
        Rat.cast_zero]
      linarith [khrMin_nonneg f]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [khrBoundRat, Finset.card_empty, CharP.cast_eq_zero, zero_mul, ↓reduceIte,
        Rat.cast_zero]
      linarith [khrMin_nonneg f]
  · have hz : khrBound f = 0 := by
      unfold khrBound
      rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
    rw [hz, zero_div]
    exact khrMin_nonneg f

end KhrapchenkoMeasures

/-! ## Section 2: `KhrH∞`, `Adv_u`, and Propositions 6.4 & 6.9 (`§6`) -/

section MinEntropyAndUnweightedAdv

/-- Valid min-entropy Khrapchenko witness (`Def 6.3`) for `f : (Fin r → α) → Bool`:
distribution `D` supported on `(a, b)` with `f a = true`, `f b = false`, unique differing
coordinate `i`, and conditional-probability upper bounds `qA, qB > 0`. -/
def IsKhrHInfWitness {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin r → α) → Bool) (D : FinDist ((Fin r → α) × (Fin r → α))) (qA qB : ℚ) : Prop :=
  0 < qA ∧ 0 < qB ∧
  (∀ ab : (Fin r → α) × (Fin r → α), 0 < D.prob ab →
    f ab.1 = true ∧ f ab.2 = false ∧ ∃! i : Fin r, ab.1 i ≠ ab.2 i) ∧
  (∀ (a : Fin r → α) (i : Fin r),
    D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤ qA * D.probOf (fun ab => ab.1 = a)) ∧
  (∀ (b : Fin r → α) (i : Fin r),
    D.probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) ≤ qB * D.probOf (fun ab => ab.2 = b))

/-- Min-entropy Khrapchenko bound `KhrH∞(f)` (`TR20-180 Def 6.3`). -/
noncomputable def khrHInf {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin r → α) → Bool) : ℝ :=
  sSup { v : ℝ | ∃ (D : FinDist ((Fin r → α) × (Fin r → α))) (qA qB : ℚ),
    IsKhrHInfWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) }

private theorem mapDist_swap_prob {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (D : FinDist (α × β)) (b : β) (a : α) :
    (D.mapDist Prod.swap).prob (b, a) = D.prob (a, b) := by
  dsimp only [FinDist.mapDist]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨a', b'⟩ _ hne
    split_ifs with h
    · exact False.elim (hne (Prod.swap_injective h))
    · rfl
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private theorem IsKhrHInfWitness.negSwap {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (Fin r → α) → Bool} {D : FinDist ((Fin r → α) × (Fin r → α))} {qA qB : ℚ}
    (hw : IsKhrHInfWitness f D qA qB) :
    IsKhrHInfWitness (fun x => !f x) (D.mapDist Prod.swap) qB qA := by
  obtain ⟨hqA, hqB, hsupp, hboundA, hboundB⟩ := hw
  refine ⟨hqB, hqA, ?_, ?_, ?_⟩
  · rintro ⟨b, a⟩ hpos
    rw [mapDist_swap_prob] at hpos
    obtain ⟨hfa, hfb, i, hi, huniq⟩ := hsupp (a, b) hpos
    exact ⟨by simp [hfb], by simp [hfa], i, hi.symm, fun j hj => huniq j hj.symm⟩
  · intro b i
    rw [FinDist.probOf_mapDist, FinDist.probOf_mapDist]
    have hL : D.probOf (fun p => (Prod.swap p).1 = b ∧ (Prod.swap p).1 i ≠ (Prod.swap p).2 i) =
        D.probOf (fun p => p.2 = b ∧ p.1 i ≠ p.2 i) :=
      D.probOf_congr_iff (fun p => by simp [ne_comm])
    have hR : D.probOf (fun p => (Prod.swap p).1 = b) = D.probOf (fun p => p.2 = b) :=
      D.probOf_congr_iff (fun p => by simp)
    rw [hL, hR]
    exact hboundB b i
  · intro a i
    rw [FinDist.probOf_mapDist, FinDist.probOf_mapDist]
    have hL : D.probOf (fun p => (Prod.swap p).2 = a ∧ (Prod.swap p).1 i ≠ (Prod.swap p).2 i) =
        D.probOf (fun p => p.1 = a ∧ p.1 i ≠ p.2 i) :=
      D.probOf_congr_iff (fun p => by simp [ne_comm])
    have hR : D.probOf (fun p => (Prod.swap p).2 = a) = D.probOf (fun p => p.1 = a) :=
      D.probOf_congr_iff (fun p => by simp)
    rw [hL, hR]
    exact hboundA a i

private theorem witness_fst_side_le {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist ((Fin r → α) × (Fin r → α))) (qA : ℚ)
    (hdiff : ∀ ab : (Fin r → α) × (Fin r → α), 0 < D.prob ab → ab.1 ≠ ab.2)
    (hboundA : ∀ (a : Fin r → α) (i : Fin r),
      D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤ qA * D.probOf (fun ab => ab.1 = a)) :
    (1 : ℚ) ≤ (r : ℚ) * qA := by
  obtain ⟨⟨a₀, b₀⟩, hab⟩ := exists_pos_prob D
  have ha_pos : 0 < D.probOf (fun ab => ab.1 = a₀) := lt_of_lt_of_le hab (probOf_ge_prob_fst D a₀ b₀)
  have hsumA := probOf_fst_le_sum_diff D hdiff a₀
  have hle : D.probOf (fun ab => ab.1 = a₀) ≤ (r : ℚ) * qA * D.probOf (fun ab => ab.1 = a₀) := by
    calc D.probOf (fun ab => ab.1 = a₀)
        ≤ ∑ i : Fin r, D.probOf (fun ab => ab.1 = a₀ ∧ ab.1 i ≠ ab.2 i) := hsumA
      _ ≤ ∑ _i : Fin r, qA * D.probOf (fun ab => ab.1 = a₀) :=
            Finset.sum_le_sum (fun i _ => hboundA a₀ i)
      _ = (r : ℚ) * qA * D.probOf (fun ab => ab.1 = a₀) := by simp; ring
  exact (le_mul_iff_one_le_left ha_pos).mp (by linarith)

private theorem khrHInf_bddAbove {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin r → α) → Bool) :
    BddAbove { v : ℝ | ∃ (D : FinDist ((Fin r → α) × (Fin r → α))) (qA qB : ℚ),
      IsKhrHInfWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) } := by
  refine ⟨(r : ℝ) ^ 2, ?_⟩
  rintro v ⟨D, qA, qB, hw, rfl⟩
  have hdiff1 : ∀ ab : (Fin r → α) × (Fin r → α), 0 < D.prob ab → ab.1 ≠ ab.2 := by
    intro ab hp heq
    have h := (hw.2.2.1 ab hp).2.2
    obtain ⟨i, hi, _⟩ := h
    exact hi (congrFun heq i)
  have h1A := witness_fst_side_le D qA hdiff1 hw.2.2.2.1
  have hw' := hw.negSwap
  have hdiff2 : ∀ ab : (Fin r → α) × (Fin r → α),
      0 < (D.mapDist Prod.swap).prob ab → ab.1 ≠ ab.2 := by
    intro ab hp heq
    obtain ⟨i, hi, _⟩ := (hw'.2.2.1 ab hp).2.2
    exact hi (congrFun heq i)
  have h1B := witness_fst_side_le (D.mapDist Prod.swap) qB hdiff2 hw'.2.2.2.1
  have hprod : 1 ≤ (r : ℚ) ^ 2 * (qA * qB) := by
    have hm := mul_le_mul h1A h1B (by norm_num) (by positivity)
    linarith
  have hrat : (1 / (qA * qB) : ℚ) ≤ (r : ℚ) ^ 2 := by
    rw [div_le_iff₀ (mul_pos hw.1 hw.2.1)]
    linarith
  exact_mod_cast hrat

private theorem khrHInf_nonneg {r : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin r → α) → Bool) : 0 ≤ khrHInf f := by
  apply Real.sSup_nonneg
  rintro v ⟨_, qA, qB, ⟨hqA, hqB, _⟩, rfl⟩
  exact_mod_cast (by positivity : (0 : ℚ) ≤ 1 / (qA * qB))

private theorem uniformEdge_fst_bound {n : Nat} {A B : Finset (Assignment n)} {dA : Nat}
    (hdA_pos : 0 < dA) (hdA : ∀ a ∈ A, dA ≤ (khrEdgeSet {a} B).card)
    (hEne : (khrEdgeSet A B).Nonempty) (a : Assignment n) (i : Fin n) :
    (FinDist.uniformOn (khrEdgeSet A B) hEne).probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤
      (1 / (dA : ℚ)) * (FinDist.uniformOn (khrEdgeSet A B) hEne).probOf (fun ab => ab.1 = a) := by
  let E := khrEdgeSet A B
  let D := FinDist.uniformOn E hEne
  have hE_pos : (0 : ℚ) < (E.card : ℚ) := by exact_mod_cast hEne.card_pos
  have hqA_pos : (0 : ℚ) < 1 / (dA : ℚ) := by positivity
  by_cases haA : a ∈ A
  · have hcard_le : (E.filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card ≤ 1 := by
      rw [Finset.card_le_one]
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂
      obtain ⟨hm₁, ha₁, hi₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hm₂, ha₂, hi₂⟩ := Finset.mem_filter.mp h₂
      have ha12 : a₁ = a₂ := ha₁.trans ha₂.symm
      obtain ⟨_, _, j₁, _, huniq₁⟩ := khrEdgeSet_mem_iff.mp hm₁
      obtain ⟨_, _, j₂, _, huniq₂⟩ := khrEdgeSet_mem_iff.mp hm₂
      have hj₁ : i = j₁ := huniq₁ i hi₁
      have hj₂ : i = j₂ := huniq₂ i hi₂
      subst hj₁ hj₂
      refine Prod.ext ha12 (funext fun k => ?_)
      dsimp only at hi₁ hi₂
      by_cases hk : k = i
      · subst hk
        exact bool_eq_of_ne_both (by rw [← congrFun ha12 k]; exact hi₁) hi₂
      · have h1e : a₁ k = b₁ k := by by_contra hne'; exact hk (huniq₁ k hne')
        have h2e : a₂ k = b₂ k := by by_contra hne'; exact hk (huniq₂ k hne')
        dsimp only
        rw [← h1e, ← h2e, congrFun ha12 k]
    have hnum : D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤ 1 / (E.card : ℚ) := by
      rw [FinDist.probOf_uniformOn]
      have h1q : ((E.filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card : ℚ) ≤ 1 := by
        exact_mod_cast hcard_le
      exact div_le_div_of_nonneg_right h1q (le_of_lt hE_pos)
    have hsub : khrEdgeSet {a} B ⊆ E.filter (fun ab => ab.1 = a) := by
      intro ⟨a', b'⟩ hm
      obtain ⟨ha'm, hb'm, huniq⟩ := khrEdgeSet_mem_iff.mp hm
      have ha' : a' = a := Finset.mem_singleton.mp ha'm
      exact Finset.mem_filter.mpr ⟨khrEdgeSet_mem_iff.mpr ⟨ha' ▸ haA, hb'm, huniq⟩, ha'⟩
    have hden : (dA : ℚ) / (E.card : ℚ) ≤ D.probOf (fun ab => ab.1 = a) := by
      rw [FinDist.probOf_uniformOn]
      have hc : (dA : ℚ) ≤ ((E.filter (fun ab => ab.1 = a)).card : ℚ) := by
        exact_mod_cast le_trans (hdA a haA) (Finset.card_le_card hsub)
      exact div_le_div_of_nonneg_right hc (le_of_lt hE_pos)
    have hmul : (1 / (dA : ℚ)) * ((dA : ℚ) / (E.card : ℚ)) = 1 / (E.card : ℚ) := by
      have hdA0 : (dA : ℚ) ≠ 0 := by exact_mod_cast hdA_pos.ne'
      field_simp
    calc D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)
        ≤ 1 / (E.card : ℚ) := hnum
      _ = (1 / (dA : ℚ)) * ((dA : ℚ) / (E.card : ℚ)) := hmul.symm
      _ ≤ (1 / (dA : ℚ)) * D.probOf (fun ab => ab.1 = a) :=
          mul_le_mul_of_nonneg_left hden (le_of_lt hqA_pos)
  · have hzero : D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) = 0 := by
      rw [FinDist.probOf_uniformOn]
      have hflt : E.filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨a', b'⟩ hm ⟨rfl, _⟩
        exact haA (khrEdgeSet_mem_iff.mp hm).1
      rw [hflt, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    exact mul_nonneg (le_of_lt hqA_pos) (D.probOf_nonneg _)

private theorem khrHInf_fst_card_bound {n : Nat} {f : Assignment n → Bool}
    {D : FinDist (Assignment n × Assignment n)} {qA qB : ℚ}
    (hw : IsKhrHInfWitness f D qA qB) :
    let A : Finset (Assignment n) :=
      Finset.univ.filter (fun a => 0 < D.probOf (fun ab => ab.1 = a))
    let B : Finset (Assignment n) :=
      Finset.univ.filter (fun b => 0 < D.probOf (fun ab => ab.2 = b))
    ∀ a ∈ A, (1 : ℚ) ≤ ((khrEdgeSet {a} B).card : ℚ) * qA := by
  intro A B a ha
  obtain ⟨hqA, _, hsupp, hboundA, _⟩ := hw
  have ha_pos : 0 < D.probOf (fun ab => ab.1 = a) := (Finset.mem_filter.mp ha).2
  have hsum_eq : D.probOf (fun ab => ab.1 = a) = ∑ ab ∈ khrEdgeSet {a} B, D.prob ab := by
    unfold FinDist.probOf
    have hflt : (Finset.univ : Finset (Assignment n × Assignment n)).filter
        (fun ab => ab ∈ khrEdgeSet {a} B) = khrEdgeSet {a} B := by ext ab; simp
    rw [← hflt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ⟨a', b'⟩ _
    by_cases hp : 0 < D.prob (a', b')
    · by_cases ha' : a' = a
      · subst ha'
        have hb' : b' ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_lt_of_le hp (probOf_ge_prob_snd D a' b')⟩
        have hm : (a', b') ∈ khrEdgeSet {a'} B :=
          khrEdgeSet_mem_iff.mpr ⟨Finset.mem_singleton_self _, hb', (hsupp (a', b') hp).2.2⟩
        simp [hm]
      · have hnm : (a', b') ∉ khrEdgeSet {a} B := fun hm =>
          ha' (Finset.mem_singleton.mp (khrEdgeSet_mem_iff.mp hm).1)
        simp [ha', hnm]
    · have hz : D.prob (a', b') = 0 := le_antisymm (le_of_not_gt hp) (D.nonneg _)
      simp [hz]
  have hterm : ∀ ab ∈ khrEdgeSet {a} B, D.prob ab ≤ qA * D.probOf (fun p => p.1 = a) := by
    intro ⟨a', b'⟩ hm
    obtain ⟨ha'm, _, i, hi, _⟩ := khrEdgeSet_mem_iff.mp hm
    have ha' : a' = a := Finset.mem_singleton.mp ha'm
    subst ha'
    have hle1 : D.prob (a', b') ≤ D.probOf (fun p => p.1 = a' ∧ p.1 i ≠ p.2 i) := by
      unfold FinDist.probOf
      have hs := Finset.single_le_sum
        (f := fun p : Assignment n × Assignment n =>
          if p.1 = a' ∧ p.1 i ≠ p.2 i then D.prob p else 0)
        (fun p _ => by split_ifs <;> [exact D.nonneg p; exact le_rfl])
        (Finset.mem_univ (a', b'))
      have heq_if : (if (a', b').1 = a' ∧ (a', b').1 i ≠ (a', b').2 i then
          D.prob (a', b') else 0) = D.prob (a', b') := by
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨rfl, hi⟩)
      rwa [heq_if] at hs
    exact le_trans hle1 (hboundA a' i)
  have htot : D.probOf (fun ab => ab.1 = a) ≤
      ((khrEdgeSet {a} B).card : ℚ) * (qA * D.probOf (fun ab => ab.1 = a)) := by
    calc D.probOf (fun ab => ab.1 = a)
        = ∑ ab ∈ khrEdgeSet {a} B, D.prob ab := hsum_eq
      _ ≤ ∑ _ab ∈ khrEdgeSet {a} B, qA * D.probOf (fun ab => ab.1 = a) :=
          Finset.sum_le_sum hterm
      _ = ((khrEdgeSet {a} B).card : ℚ) * (qA * D.probOf (fun ab => ab.1 = a)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact (le_mul_iff_one_le_left ha_pos).mp (by linarith)

/-- **Proposition 6.4 (`TR20-180` Appendix B):** For every Boolean function
`f : Assignment n → Bool`, `Khr(f) / 4 ≤ KhrH∞(f) ≤ Khr(f)`. -/
theorem fmt21_prop6_4_khr_hinf {n : Nat} (f : Assignment n → Bool) :
    khrBound f / 4 ≤ khrHInf f ∧ khrHInf f ≤ khrBound f := by
  constructor
  · refine le_trans (fmt21_claimB1_khr_le_four_khrMin f) ?_
    by_cases hne : ∃ r, r ∈ { r : ℝ | ∃ (A B : Finset (Assignment n)) (dA dB : Nat),
        A.Nonempty ∧ B.Nonempty ∧ (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧
        (∀ a ∈ A, dA ≤ (khrEdgeSet {a} B).card) ∧
        (∀ b ∈ B, dB ≤ (khrEdgeSet A {b}).card) ∧ r = ((dA * dB : Nat) : ℝ) }
    · apply csSup_le hne
      rintro r ⟨A, B, dA, dB, hA, hB, hfA, hfB, hdA, hdB, rfl⟩
      by_cases hpos : dA = 0 ∨ dB = 0
      · rcases hpos with h0 | h0 <;> simp [h0, khrHInf_nonneg f]
      · have hdA_pos : 0 < dA := Nat.pos_of_ne_zero (fun h => hpos (Or.inl h))
        have hdB_pos : 0 < dB := Nat.pos_of_ne_zero (fun h => hpos (Or.inr h))
        obtain ⟨a₀, ha₀⟩ := hA
        have hEne : (khrEdgeSet A B).Nonempty := by
          rw [← Finset.card_pos, khrEdgeSet_sum_left]
          have h1 : dA ≤ (khrEdgeSet {a₀} B).card := hdA a₀ ha₀
          have h2 : (khrEdgeSet {a₀} B).card ≤ ∑ a ∈ A, (khrEdgeSet {a} B).card :=
            Finset.single_le_sum (f := fun a => (khrEdgeSet {a} B).card) (fun _ _ => Nat.zero_le _) ha₀
          omega
        let E := khrEdgeSet A B
        let D := FinDist.uniformOn E hEne
        have hE_swap : (khrEdgeSet B A).Nonempty := by
          rw [khrEdgeSet_swap]; exact hEne.image Prod.swap
        have hwit : IsKhrHInfWitness f D (1 / (dA : ℚ)) (1 / (dB : ℚ)) := by
          refine ⟨by positivity, by positivity, ?_,
            uniformEdge_fst_bound hdA_pos hdA hEne, fun b i => ?_⟩
          · intro ⟨a, b⟩ hab
            have hm : (a, b) ∈ E := by
              by_contra hnm; simp [D, FinDist.uniformOn, hnm] at hab
            obtain ⟨ha, hb, huniq⟩ := khrEdgeSet_mem_iff.mp hm
            exact ⟨hfA a ha, hfB b hb, huniq⟩
          · have hsw := uniformEdge_fst_bound hdB_pos
              (fun x hx => by rw [khrEdgeSet_swap_card]; exact hdB x hx) hE_swap b i
            have heqL : D.probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) =
                (FinDist.uniformOn (khrEdgeSet B A) hE_swap).probOf
                  (fun ab => ab.1 = b ∧ ab.1 i ≠ ab.2 i) := by
              rw [FinDist.probOf_uniformOn, FinDist.probOf_uniformOn, khrEdgeSet_swap_card]
              congr 1
              rw [show (khrEdgeSet B A).filter (fun ab => ab.1 = b ∧ ab.1 i ≠ ab.2 i) =
                  (E.filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)).image Prod.swap by
                dsimp only [E]
                ext ⟨u, v⟩
                simp only [Finset.mem_filter, khrEdgeSet_mem_iff, Finset.mem_image,
                  Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨hu, hv, j, hj, huj⟩, rfl, hne⟩
                  exact ⟨v, u, ⟨⟨hv, hu, j, hj.symm, fun t ht => huj t ht.symm⟩, rfl, hne.symm⟩,
                    rfl, rfl⟩
                · rintro ⟨v', u', ⟨⟨hv, hu, j, hj, huj⟩, rfl, hne⟩, rfl, rfl⟩
                  exact ⟨⟨hu, hv, j, hj.symm, fun t ht => huj t ht.symm⟩, rfl, hne.symm⟩]
              rw [Finset.card_image_of_injective _ Prod.swap_injective]
            have heqR : D.probOf (fun ab => ab.2 = b) =
                (FinDist.uniformOn (khrEdgeSet B A) hE_swap).probOf (fun ab => ab.1 = b) := by
              rw [FinDist.probOf_uniformOn, FinDist.probOf_uniformOn, khrEdgeSet_swap_card]
              congr 1
              rw [show (khrEdgeSet B A).filter (fun ab => ab.1 = b) =
                  (E.filter (fun ab => ab.2 = b)).image Prod.swap by
                dsimp only [E]
                ext ⟨u, v⟩
                simp only [Finset.mem_filter, khrEdgeSet_mem_iff, Finset.mem_image,
                  Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
                constructor
                · rintro ⟨⟨hu, hv, huniq⟩, rfl⟩
                  obtain ⟨j, hj, huj⟩ := huniq
                  exact ⟨v, u, ⟨⟨hv, hu, j, hj.symm, fun t ht => huj t ht.symm⟩, rfl⟩, rfl, rfl⟩
                · rintro ⟨v', u', ⟨⟨hv, hu, j, hj, huj⟩, rfl⟩, rfl, rfl⟩
                  exact ⟨⟨hu, hv, j, hj.symm, fun t ht => huj t ht.symm⟩, rfl⟩]
              rw [Finset.card_image_of_injective _ Prod.swap_injective]
            rw [heqL, heqR]
            exact hsw
        have hval : ((1 / ((1 / (dA : ℚ)) * (1 / (dB : ℚ))) : ℚ) : ℝ) = ((dA * dB : Nat) : ℝ) := by
          have ha0 : (dA : ℚ) ≠ 0 := by exact_mod_cast hdA_pos.ne'
          have hb0 : (dB : ℚ) ≠ 0 := by exact_mod_cast hdB_pos.ne'
          have h1 : (1 / ((1 / (dA : ℚ)) * (1 / (dB : ℚ))) : ℚ) = ((dA * dB : Nat) : ℚ) := by
            push_cast; field_simp
          exact_mod_cast h1
        rw [← hval]
        exact le_csSup (khrHInf_bddAbove f) ⟨D, 1 / (dA : ℚ), 1 / (dB : ℚ), hwit, rfl⟩
    · have hz : khrMin f = 0 := by
        unfold khrMin
        rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
      rw [hz]
      exact khrHInf_nonneg f
  · by_cases hne : ∃ v, v ∈ { v : ℝ | ∃ (D : FinDist (Assignment n × Assignment n)) (qA qB : ℚ),
        IsKhrHInfWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) }
    · apply csSup_le hne
      rintro v ⟨D, qA, qB, hw, rfl⟩
      have ⟨hqA, hqB, hsupp, _, _⟩ := hw
      let A : Finset (Assignment n) := Finset.univ.filter (fun a => 0 < D.probOf (fun ab => ab.1 = a))
      let B : Finset (Assignment n) := Finset.univ.filter (fun b => 0 < D.probOf (fun ab => ab.2 = b))
      have hfA : ∀ a ∈ A, f a = true := by
        intro a ha
        have hpos : 0 < D.probOf (fun ab => ab.1 = a) := (Finset.mem_filter.mp ha).2
        by_contra hnf
        have h0 : D.probOf (fun ab => ab.1 = a) = 0 := by
          unfold FinDist.probOf; apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
          by_cases ha' : a' = a
          · subst ha'
            have hp0 : D.prob (a', b') = 0 := by
              by_contra hne0
              exact hnf (hsupp (a', b') (lt_of_le_of_ne (D.nonneg _) (Ne.symm hne0))).1
            simp [hp0]
          · simp [ha']
        linarith
      have hfB : ∀ b ∈ B, f b = false := by
        intro b hb
        have hpos : 0 < D.probOf (fun ab => ab.2 = b) := (Finset.mem_filter.mp hb).2
        by_contra hnf
        have h0 : D.probOf (fun ab => ab.2 = b) = 0 := by
          unfold FinDist.probOf; apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
          by_cases hb' : b' = b
          · subst hb'
            have hp0 : D.prob (a', b') = 0 := by
              by_contra hne0
              exact hnf (hsupp (a', b') (lt_of_le_of_ne (D.nonneg _) (Ne.symm hne0))).2.1
            simp [hp0]
          · simp [hb']
        linarith
      obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := exists_pos_prob D
      have hAne : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le hab₀ (probOf_ge_prob_fst D a₀ b₀)⟩⟩
      have hBne : B.Nonempty := ⟨b₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le hab₀ (probOf_ge_prob_snd D a₀ b₀)⟩⟩
      have hdegA := khrHInf_fst_card_bound hw
      have hdegB : ∀ b ∈ B, (1 : ℚ) ≤ ((khrEdgeSet A {b}).card : ℚ) * qB := by
        intro b hb
        have hb' : b ∈ Finset.univ.filter
            (fun b => 0 < (D.mapDist Prod.swap).probOf (fun ab => ab.1 = b)) := by
          have hs := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [FinDist.probOf_mapDist]
          rwa [show D.probOf (fun p => (Prod.swap p).1 = b) = D.probOf (fun p => p.2 = b) from
            D.probOf_congr_iff (fun p => by simp)]
        have hA'eq : Finset.univ.filter
            (fun a => 0 < (D.mapDist Prod.swap).probOf (fun ab => ab.2 = a)) = A := by
          ext a
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, FinDist.probOf_mapDist]
          rw [D.probOf_congr_iff (P := fun p => (Prod.swap p).2 = a) (Q := fun p => p.1 = a)
            (fun p => by simp)]
        have h1 := khrHInf_fst_card_bound hw.negSwap b hb'
        rwa [hA'eq, khrEdgeSet_swap_card] at h1
      have hEA : (A.card : ℚ) ≤ ((khrEdgeSet A B).card : ℚ) * qA := by
        calc (A.card : ℚ) = ∑ _a ∈ A, (1 : ℚ) := by simp
          _ ≤ ∑ a ∈ A, ((khrEdgeSet {a} B).card : ℚ) * qA := Finset.sum_le_sum hdegA
          _ = (∑ a ∈ A, ((khrEdgeSet {a} B).card : ℚ)) * qA := (Finset.sum_mul _ _ _).symm
          _ = ((khrEdgeSet A B).card : ℚ) * qA := by
                congr 1; exact_mod_cast (khrEdgeSet_sum_left A B).symm
      have hEB : (B.card : ℚ) ≤ ((khrEdgeSet A B).card : ℚ) * qB := by
        calc (B.card : ℚ) = ∑ _b ∈ B, (1 : ℚ) := by simp
          _ ≤ ∑ b ∈ B, ((khrEdgeSet A {b}).card : ℚ) * qB := Finset.sum_le_sum hdegB
          _ = (∑ b ∈ B, ((khrEdgeSet A {b}).card : ℚ)) * qB := (Finset.sum_mul _ _ _).symm
          _ = ((khrEdgeSet A B).card : ℚ) * qB := by
                congr 1; exact_mod_cast (khrEdgeSet_sum_right A B).symm
      have hAB_pos : (0 : ℚ) < (A.card : ℚ) * (B.card : ℚ) := by
        have ha0 : (0 : ℚ) < A.card := by exact_mod_cast hAne.card_pos
        have hb0 : (0 : ℚ) < B.card := by exact_mod_cast hBne.card_pos
        exact mul_pos ha0 hb0
      have hmul : (A.card : ℚ) * (B.card : ℚ) ≤ ((khrEdgeSet A B).card : ℚ) ^ 2 * (qA * qB) := by
        have hm := mul_le_mul hEA hEB (by exact_mod_cast Nat.zero_le B.card) (by positivity)
        linarith
      have hrat : 1 / (qA * qB) ≤ khrBoundRat A B := by
        dsimp only [khrBoundRat]
        simp only [ne_of_gt hAB_pos, ↓reduceIte]
        rw [div_le_div_iff₀ (mul_pos hqA hqB) hAB_pos, one_mul]
        exact hmul
      exact le_trans (by exact_mod_cast hrat) (le_csSup (khrBound_bddAbove f) ⟨A, B, hfA, hfB, rfl⟩)
    · have hz : khrHInf f = 0 := by
        unfold khrHInf
        rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
      rw [hz]
      apply Real.sSup_nonneg
      rintro r ⟨A, B, _, _, rfl⟩
      dsimp only [khrBoundRat]
      split_ifs <;> positivity

private def advMinDegL {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) : Nat :=
  Finset.inf' (R.image Prod.fst) (Finset.Nonempty.image hR Prod.fst)
    (fun a => (R.filter (fun ab => ab.1 = a)).card)

private def advMinDegR {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) : Nat :=
  Finset.inf' (R.image Prod.snd) (Finset.Nonempty.image hR Prod.snd)
    (fun b => (R.filter (fun ab => ab.2 = b)).card)

private def advMaxVarL {n : Nat} (R : Finset (Assignment n × Assignment n)) : Nat :=
  (R.image Prod.fst ×ˢ Finset.univ).sup
    (fun ai => (R.filter (fun ab => ab.1 = ai.1 ∧ ab.1 ai.2 ≠ ab.2 ai.2)).card)

private def advMaxVarR {n : Nat} (R : Finset (Assignment n × Assignment n)) : Nat :=
  (R.image Prod.snd ×ˢ Finset.univ).sup
    (fun bi => (R.filter (fun ab => ab.2 = bi.1 ∧ ab.1 bi.2 ≠ ab.2 bi.2)).card)

private theorem advMinDegL_le {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) {a : Assignment n} (ha : a ∈ R.image Prod.fst) :
    advMinDegL R hR ≤ (R.filter (fun ab => ab.1 = a)).card := by
  unfold advMinDegL
  exact Finset.inf'_le _ ha

private theorem advMinDegR_le {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) {b : Assignment n} (hb : b ∈ R.image Prod.snd) :
    advMinDegR R hR ≤ (R.filter (fun ab => ab.2 = b)).card := by
  unfold advMinDegR
  exact Finset.inf'_le _ hb

private theorem le_advMinDegL {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) (k : Nat)
    (hk : ∀ a ∈ R.image Prod.fst, k ≤ (R.filter (fun ab => ab.1 = a)).card) :
    k ≤ advMinDegL R hR := by
  unfold advMinDegL
  exact Finset.le_inf' _ _ hk

private theorem le_advMinDegR {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) (k : Nat)
    (hk : ∀ b ∈ R.image Prod.snd, k ≤ (R.filter (fun ab => ab.2 = b)).card) :
    k ≤ advMinDegR R hR := by
  unfold advMinDegR
  exact Finset.le_inf' _ _ hk

private theorem advMinDegL_pos {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) : 0 < advMinDegL R hR := by
  obtain ⟨a, ha, hda⟩ := Finset.exists_mem_eq_inf' (Finset.Nonempty.image hR Prod.fst)
    (fun x => (R.filter (fun ab => ab.1 = x)).card)
  obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp ha
  change advMinDegL R hR = (R.filter (fun p => p.1 = ab.1)).card at hda
  rw [hda]
  exact Finset.card_pos.mpr ⟨ab, Finset.mem_filter.mpr ⟨hab, rfl⟩⟩

private theorem advMinDegR_pos {n : Nat} (R : Finset (Assignment n × Assignment n))
    (hR : R.Nonempty) : 0 < advMinDegR R hR := by
  obtain ⟨b, hb, hdb⟩ := Finset.exists_mem_eq_inf' (Finset.Nonempty.image hR Prod.snd)
    (fun y => (R.filter (fun ab => ab.2 = y)).card)
  obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hb
  change advMinDegR R hR = (R.filter (fun p => p.2 = ab.2)).card at hdb
  rw [hdb]
  exact Finset.card_pos.mpr ⟨ab, Finset.mem_filter.mpr ⟨hab, rfl⟩⟩

private theorem le_advMaxVarL {n : Nat} (R : Finset (Assignment n × Assignment n))
    {a : Assignment n} (ha : a ∈ R.image Prod.fst) (i : Fin n) :
    (R.filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card ≤ advMaxVarL R := by
  unfold advMaxVarL
  have hmem : (a, i) ∈ R.image Prod.fst ×ˢ (Finset.univ : Finset (Fin n)) :=
    Finset.mem_product.mpr ⟨ha, Finset.mem_univ i⟩
  exact Finset.le_sup (f := fun ai : Assignment n × Fin n =>
    (R.filter (fun ab => ab.1 = ai.1 ∧ ab.1 ai.2 ≠ ab.2 ai.2)).card) hmem

private theorem le_advMaxVarR {n : Nat} (R : Finset (Assignment n × Assignment n))
    {b : Assignment n} (hb : b ∈ R.image Prod.snd) (i : Fin n) :
    (R.filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)).card ≤ advMaxVarR R := by
  unfold advMaxVarR
  have hmem : (b, i) ∈ R.image Prod.snd ×ˢ (Finset.univ : Finset (Fin n)) :=
    Finset.mem_product.mpr ⟨hb, Finset.mem_univ i⟩
  exact Finset.le_sup (f := fun bi : Assignment n × Fin n =>
    (R.filter (fun ab => ab.2 = bi.1 ∧ ab.1 bi.2 ≠ ab.2 bi.2)).card) hmem

private theorem advMaxVarL_le {n : Nat} (R : Finset (Assignment n × Assignment n)) (k : Nat)
    (hk : ∀ a ∈ R.image Prod.fst, ∀ i : Fin n,
      (R.filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card ≤ k) :
    advMaxVarL R ≤ k := by
  unfold advMaxVarL
  exact Finset.sup_le (fun ⟨a, i⟩ hai => hk a (Finset.mem_product.mp hai).1 i)

private theorem advMaxVarR_le {n : Nat} (R : Finset (Assignment n × Assignment n)) (k : Nat)
    (hk : ∀ b ∈ R.image Prod.snd, ∀ i : Fin n,
      (R.filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)).card ≤ k) :
    advMaxVarR R ≤ k := by
  unfold advMaxVarR
  exact Finset.sup_le (fun ⟨b, i⟩ hbi => hk b (Finset.mem_product.mp hbi).1 i)

/-- Unweighted quantum adversary ratio of a bipartite relation `R ⊆ f⁻¹(1) × f⁻¹(0)`
(`TR20-180 Def 6.7`). -/
def advURat {n : Nat} (R : Finset (Assignment n × Assignment n)) : ℚ :=
  if hR : R.Nonempty then
    let dA := advMinDegL R hR
    let dB := advMinDegR R hR
    let mA := advMaxVarL R
    let mB := advMaxVarR R
    if mA * mB = 0 then 0 else ((dA * dB : ℚ) / (mA * mB : ℚ))
  else 0

/-- Ambainis unweighted quantum adversary bound `Adv_u(f)` (`TR20-180 Def 6.7`). -/
noncomputable def advU {n : Nat} (f : Assignment n → Bool) : ℝ :=
  sSup { r : ℝ | ∃ R : Finset (Assignment n × Assignment n),
    (∀ ab ∈ R, f ab.1 = true ∧ f ab.2 = false) ∧ r = (advURat R : ℝ) }

private theorem advU_bddAbove {n : Nat} (f : Assignment n → Bool) :
    BddAbove { r : ℝ | ∃ R : Finset (Assignment n × Assignment n),
      (∀ ab ∈ R, f ab.1 = true ∧ f ab.2 = false) ∧ r = (advURat R : ℝ) } := by
  refine ⟨(n : ℝ) ^ 2, ?_⟩
  rintro r ⟨R, hRmem, rfl⟩
  dsimp only [advURat]
  by_cases hR : R.Nonempty
  · simp only [hR, ↓reduceDIte]
    by_cases hm0 : advMaxVarL R * advMaxVarR R = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      have ⟨⟨a₀, b₀⟩, hab₀⟩ := hR
      have ha₀ : a₀ ∈ R.image Prod.fst := Finset.mem_image_of_mem _ hab₀
      have hb₀ : b₀ ∈ R.image Prod.snd := Finset.mem_image_of_mem _ hab₀
      have hdA_le : advMinDegL R hR ≤ n * advMaxVarL R := by
        have hsub : R.filter (fun ab => ab.1 = a₀) ⊆
            (Finset.univ : Finset (Fin n)).biUnion
              (fun i => R.filter (fun ab => ab.1 = a₀ ∧ ab.1 i ≠ ab.2 i)) := by
          intro ⟨a, b⟩ hm
          have hm1 := Finset.mem_filter.mp hm
          have hdiff : a ≠ b := by
            intro heq
            have h12 := hRmem (a, b) hm1.1
            rw [heq, h12.1] at h12
            cases h12.2
          have hex : ∃ i : Fin n, a i ≠ b i := by
            by_contra hall; push Not at hall; exact hdiff (funext hall)
          obtain ⟨i, hi⟩ := hex
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hm1.1, hm1.2, hi⟩⟩
        calc advMinDegL R hR ≤ (R.filter (fun ab => ab.1 = a₀)).card := advMinDegL_le R hR ha₀
          _ ≤ ((Finset.univ : Finset (Fin n)).biUnion
                (fun i => R.filter (fun ab => ab.1 = a₀ ∧ ab.1 i ≠ ab.2 i))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ i : Fin n, (R.filter (fun ab => ab.1 = a₀ ∧ ab.1 i ≠ ab.2 i)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin n, advMaxVarL R :=
              Finset.sum_le_sum (fun i _ => le_advMaxVarL R ha₀ i)
          _ = n * advMaxVarL R := by simp
      have hdB_le : advMinDegR R hR ≤ n * advMaxVarR R := by
        have hsub : R.filter (fun ab => ab.2 = b₀) ⊆
            (Finset.univ : Finset (Fin n)).biUnion
              (fun i => R.filter (fun ab => ab.2 = b₀ ∧ ab.1 i ≠ ab.2 i)) := by
          intro ⟨a, b⟩ hm
          have hm1 := Finset.mem_filter.mp hm
          have hdiff : a ≠ b := by
            intro heq
            have h12 := hRmem (a, b) hm1.1
            rw [heq, h12.1] at h12
            cases h12.2
          have hex : ∃ i : Fin n, a i ≠ b i := by
            by_contra hall; push Not at hall; exact hdiff (funext hall)
          obtain ⟨i, hi⟩ := hex
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hm1.1, hm1.2, hi⟩⟩
        calc advMinDegR R hR ≤ (R.filter (fun ab => ab.2 = b₀)).card := advMinDegR_le R hR hb₀
          _ ≤ ((Finset.univ : Finset (Fin n)).biUnion
                (fun i => R.filter (fun ab => ab.2 = b₀ ∧ ab.1 i ≠ ab.2 i))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ i : Fin n, (R.filter (fun ab => ab.2 = b₀ ∧ ab.1 i ≠ ab.2 i)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin n, advMaxVarR R :=
              Finset.sum_le_sum (fun i _ => le_advMaxVarR R hb₀ i)
          _ = n * advMaxVarR R := by simp
      have hden_pos : (0 : ℚ) < (advMaxVarL R : ℚ) * (advMaxVarR R : ℚ) := by
        have h1 : 0 < advMaxVarL R * advMaxVarR R := Nat.pos_of_ne_zero hm0
        exact_mod_cast h1
      have hrat : (advMinDegL R hR : ℚ) * (advMinDegR R hR : ℚ) /
          ((advMaxVarL R : ℚ) * (advMaxVarR R : ℚ)) ≤ (n : ℚ) ^ 2 := by
        rw [div_le_iff₀ hden_pos]
        have hsq : advMinDegL R hR * advMinDegR R hR ≤ n * n * (advMaxVarL R * advMaxVarR R) := by
          have hm := Nat.mul_le_mul hdA_le hdB_le
          linarith
        have hsq_q : (advMinDegL R hR : ℚ) * (advMinDegR R hR : ℚ) ≤
            (n : ℚ) ^ 2 * ((advMaxVarL R : ℚ) * (advMaxVarR R : ℚ)) := by
          rw [sq]; exact_mod_cast hsq
        exact hsq_q
      exact_mod_cast hrat
  · simp [hR]

private theorem advU_nonneg {n : Nat} (f : Assignment n → Bool) : 0 ≤ advU f := by
  apply Real.sSup_nonneg
  rintro r ⟨R, _, rfl⟩
  dsimp only [advURat]
  split_ifs <;> positivity

/-- **Proposition 6.9 (`TR20-180` Appendix B):** `Khr(f) / 4 ≤ Adv_u(f)`. -/
theorem fmt21_prop6_9_khr_advU {n : Nat} (f : Assignment n → Bool) :
    khrBound f / 4 ≤ advU f := by
  refine le_trans (fmt21_claimB1_khr_le_four_khrMin f) ?_
  by_cases hne : ∃ r, r ∈ { r : ℝ | ∃ (A B : Finset (Assignment n)) (dA dB : Nat),
      A.Nonempty ∧ B.Nonempty ∧ (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧
      (∀ a ∈ A, dA ≤ (khrEdgeSet {a} B).card) ∧
      (∀ b ∈ B, dB ≤ (khrEdgeSet A {b}).card) ∧ r = ((dA * dB : Nat) : ℝ) }
  · apply csSup_le hne
    rintro r ⟨A, B, dA, dB, hA, hB, hfA, hfB, hdA, hdB, rfl⟩
    by_cases hpos : dA = 0 ∨ dB = 0
    · rcases hpos with h0 | h0 <;> simp [h0, advU_nonneg f]
    · have hdA_pos : 0 < dA := Nat.pos_of_ne_zero (fun h => hpos (Or.inl h))
      have hdB_pos : 0 < dB := Nat.pos_of_ne_zero (fun h => hpos (Or.inr h))
      let R := khrEdgeSet A B
      obtain ⟨a₀, ha₀⟩ := hA
      have hRne : R.Nonempty := by
        rw [← Finset.card_pos, show R = khrEdgeSet A B from rfl, khrEdgeSet_sum_left]
        have h1 : dA ≤ (khrEdgeSet {a₀} B).card := hdA a₀ ha₀
        have h2 : (khrEdgeSet {a₀} B).card ≤ ∑ a ∈ A, (khrEdgeSet {a} B).card :=
          Finset.single_le_sum (f := fun a => (khrEdgeSet {a} B).card) (fun _ _ => Nat.zero_le _) ha₀
        omega
      have hRmem : ∀ ab ∈ R, f ab.1 = true ∧ f ab.2 = false := by
        intro ⟨a, b⟩ hm
        have hmp := khrEdgeSet_mem_iff.mp hm
        exact ⟨hfA a hmp.1, hfB b hmp.2.1⟩
      have hdA_le : dA ≤ advMinDegL R hRne := by
        refine le_advMinDegL R hRne dA (fun a ha => ?_)
        obtain ⟨⟨a', b'⟩, hm, ha_eq⟩ := Finset.mem_image.mp ha
        dsimp only at ha_eq; subst ha_eq
        have haA : a' ∈ A := (khrEdgeSet_mem_iff.mp hm).1
        have hsub : khrEdgeSet {a'} B ⊆ R.filter (fun ab => ab.1 = a') := by
          intro ⟨u, v⟩ hmuv
          obtain ⟨hum, hvm, huniq⟩ := khrEdgeSet_mem_iff.mp hmuv
          have hua : u = a' := Finset.mem_singleton.mp hum
          exact Finset.mem_filter.mpr ⟨khrEdgeSet_mem_iff.mpr ⟨hua ▸ haA, hvm, huniq⟩, hua⟩
        exact le_trans (hdA a' haA) (Finset.card_le_card hsub)
      have hdB_le : dB ≤ advMinDegR R hRne := by
        refine le_advMinDegR R hRne dB (fun b hb => ?_)
        obtain ⟨⟨a', b'⟩, hm, hb_eq⟩ := Finset.mem_image.mp hb
        dsimp only at hb_eq; subst hb_eq
        have hbB : b' ∈ B := (khrEdgeSet_mem_iff.mp hm).2.1
        have hsub : khrEdgeSet A {b'} ⊆ R.filter (fun ab => ab.2 = b') := by
          intro ⟨u, v⟩ hmuv
          obtain ⟨hum, hvm, huniq⟩ := khrEdgeSet_mem_iff.mp hmuv
          have hvb : v = b' := Finset.mem_singleton.mp hvm
          exact Finset.mem_filter.mpr ⟨khrEdgeSet_mem_iff.mpr ⟨hum, hvb ▸ hbB, huniq⟩, hvb⟩
        exact le_trans (hdB b' hbB) (Finset.card_le_card hsub)
      have hmA_le : advMaxVarL R ≤ 1 := by
        refine advMaxVarL_le R 1 (fun a _ i => ?_)
        rw [Finset.card_le_one]
        rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂
        obtain ⟨hm₁, hu1, hi₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hm₂, hu2, hi₂⟩ := Finset.mem_filter.mp h₂
        have hu12 : u₁ = u₂ := hu1.trans hu2.symm
        obtain ⟨_, _, j₁, _, huniq₁⟩ := khrEdgeSet_mem_iff.mp hm₁
        obtain ⟨_, _, j₂, _, huniq₂⟩ := khrEdgeSet_mem_iff.mp hm₂
        have hij1 : i = j₁ := huniq₁ i hi₁
        have hij2 : i = j₂ := huniq₂ i hi₂
        subst hij1 hij2
        refine Prod.ext hu12 (funext fun k => ?_)
        dsimp only at hi₁ hi₂
        by_cases hk : k = i
        · subst hk; exact bool_eq_of_ne_both (by rw [← congrFun hu12 k]; exact hi₁) hi₂
        · have h1e : u₁ k = v₁ k := by by_contra hne'; exact hk (huniq₁ k hne')
          have h2e : u₂ k = v₂ k := by by_contra hne'; exact hk (huniq₂ k hne')
          dsimp only
          rw [← h1e, ← h2e, congrFun hu12 k]
      have hmB_le : advMaxVarR R ≤ 1 := by
        refine advMaxVarR_le R 1 (fun b _ i => ?_)
        rw [Finset.card_le_one]
        rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂
        obtain ⟨hm₁, hv1, hi₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hm₂, hv2, hi₂⟩ := Finset.mem_filter.mp h₂
        have hv12 : v₁ = v₂ := hv1.trans hv2.symm
        obtain ⟨_, _, j₁, _, huniq₁⟩ := khrEdgeSet_mem_iff.mp hm₁
        obtain ⟨_, _, j₂, _, huniq₂⟩ := khrEdgeSet_mem_iff.mp hm₂
        have hij1 : i = j₁ := huniq₁ i hi₁
        have hij2 : i = j₂ := huniq₂ i hi₂
        subst hij1 hij2
        refine Prod.ext (funext fun k => ?_) hv12
        dsimp only at hi₁ hi₂
        by_cases hk : k = i
        · subst hk; exact bool_eq_of_ne_both (by rw [← congrFun hv12 k]; exact hi₁.symm) hi₂.symm
        · have h1e : u₁ k = v₁ k := by by_contra hne'; exact hk (huniq₁ k hne')
          have h2e : u₂ k = v₂ k := by by_contra hne'; exact hk (huniq₂ k hne')
          dsimp only
          rw [h1e, h2e, congrFun hv12 k]
      have ⟨⟨u₀, v₀⟩, huv₀⟩ := hRne
      obtain ⟨_, _, i₀, hi₀, _⟩ := khrEdgeSet_mem_iff.mp huv₀
      have hmA_pos : 1 ≤ advMaxVarL R := by
        have hmem1 : (u₀, v₀) ∈ R.filter (fun ab => ab.1 = u₀ ∧ ab.1 i₀ ≠ ab.2 i₀) :=
          Finset.mem_filter.mpr ⟨huv₀, rfl, hi₀⟩
        exact le_trans (Finset.card_pos.mpr ⟨_, hmem1⟩)
          (le_advMaxVarL R (Finset.mem_image_of_mem _ huv₀) i₀)
      have hmB_pos : 1 ≤ advMaxVarR R := by
        have hmem1 : (u₀, v₀) ∈ R.filter (fun ab => ab.2 = v₀ ∧ ab.1 i₀ ≠ ab.2 i₀) :=
          Finset.mem_filter.mpr ⟨huv₀, rfl, hi₀⟩
        exact le_trans (Finset.card_pos.mpr ⟨_, hmem1⟩)
          (le_advMaxVarR R (Finset.mem_image_of_mem _ huv₀) i₀)
      have hmA_eq : advMaxVarL R = 1 := le_antisymm hmA_le hmA_pos
      have hmB_eq : advMaxVarR R = 1 := le_antisymm hmB_le hmB_pos
      have hadv : ((dA * dB : Nat) : ℝ) ≤ (advURat R : ℝ) := by
        have hrat : ((dA * dB : Nat) : ℚ) ≤ advURat R := by
          dsimp only [advURat]
          simp only [hRne, ↓reduceDIte]
          split_ifs with h2
          · exfalso; rw [hmA_eq, hmB_eq] at h2; norm_num at h2
          · rw [hmA_eq, hmB_eq]
            norm_num
            exact_mod_cast Nat.mul_le_mul hdA_le hdB_le
        exact_mod_cast hrat
      exact le_trans hadv (le_csSup (advU_bddAbove f) ⟨R, hRmem, rfl⟩)
  · have hz : khrMin f = 0 := by
      unfold khrMin
      rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
    rw [hz]
    exact advU_nonneg f

end MinEntropyAndUnweightedAdv

/-! ## Section 3: Soft-Adversary Bound, Alphabet Lifting, and `Lemma 6.14` -/

section SoftAdversaryAndHiding

/-- Valid soft-adversary witness (`TR20-180 Def 6.10`): distribution `D` supported on
`f⁻¹(1) × f⁻¹(0)` together with conditional coordinate-difference upper bounds `qA, qB > 0`.
Its associated soft-adversary value is `1 / (qA * qB)`. -/
def IsAdvWitness {n : Nat} (f : Assignment n → Bool)
    (D : FinDist (Assignment n × Assignment n)) (qA qB : ℚ) : Prop :=
  0 < qA ∧ 0 < qB ∧
  (∀ ab : Assignment n × Assignment n, 0 < D.prob ab → f ab.1 = true ∧ f ab.2 = false) ∧
  (∀ (a : Assignment n) (i : Fin n),
    D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤ qA * D.probOf (fun ab => ab.1 = a)) ∧
  (∀ (b : Assignment n) (i : Fin n),
    D.probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) ≤ qB * D.probOf (fun ab => ab.2 = b))

/-- Soft-adversary bound `Adv_s(f)` (`TR20-180 Def 6.10`) defined as the supremum of
`1 / (qA * qB)` over all valid soft-adversary witnesses `(D, qA, qB)`. -/
noncomputable def advS {n : Nat} (f : Assignment n → Bool) : ℝ :=
  sSup { v : ℝ | ∃ (D : FinDist (Assignment n × Assignment n)) (qA qB : ℚ),
    IsAdvWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) }

private theorem IsAdvWitness.negSwap {n : Nat} {f : Assignment n → Bool}
    {D : FinDist (Assignment n × Assignment n)} {qA qB : ℚ}
    (hw : IsAdvWitness f D qA qB) :
    IsAdvWitness (fun x => !f x) (D.mapDist Prod.swap) qB qA := by
  obtain ⟨hqA, hqB, hsupp, hboundA, hboundB⟩ := hw
  refine ⟨hqB, hqA, ?_, ?_, ?_⟩
  · rintro ⟨b, a⟩ hpos
    rw [mapDist_swap_prob] at hpos
    obtain ⟨hfa, hfb⟩ := hsupp (a, b) hpos
    exact ⟨by simp [hfb], by simp [hfa]⟩
  · intro b i
    rw [FinDist.probOf_mapDist, FinDist.probOf_mapDist]
    rw [D.probOf_congr_iff (P := fun p => (Prod.swap p).1 = b ∧ (Prod.swap p).1 i ≠ (Prod.swap p).2 i)
        (Q := fun p => p.2 = b ∧ p.1 i ≠ p.2 i) (fun p => by simp [ne_comm]),
      D.probOf_congr_iff (P := fun p => (Prod.swap p).1 = b) (Q := fun p => p.2 = b)
        (fun p => by simp)]
    exact hboundB b i
  · intro a i
    rw [FinDist.probOf_mapDist, FinDist.probOf_mapDist]
    rw [D.probOf_congr_iff (P := fun p => (Prod.swap p).2 = a ∧ (Prod.swap p).1 i ≠ (Prod.swap p).2 i)
        (Q := fun p => p.1 = a ∧ p.1 i ≠ p.2 i) (fun p => by simp [ne_comm]),
      D.probOf_congr_iff (P := fun p => (Prod.swap p).2 = a) (Q := fun p => p.1 = a)
        (fun p => by simp)]
    exact hboundA a i

private theorem advWitness_le_sq_rat {n : Nat} {f : Assignment n → Bool}
    {D : FinDist (Assignment n × Assignment n)} {qA qB : ℚ}
    (hw : IsAdvWitness f D qA qB) :
    (1 / (qA * qB) : ℚ) ≤ (n : ℚ) ^ 2 := by
  have hdiff1 : ∀ ab : Assignment n × Assignment n, 0 < D.prob ab → ab.1 ≠ ab.2 := by
    intro ab hp heq
    have hs := hw.2.2.1 ab hp
    rw [heq, hs.1] at hs
    cases hs.2
  have h1A := witness_fst_side_le D qA hdiff1 hw.2.2.2.1
  have hw' := hw.negSwap
  have hdiff2 : ∀ ab : Assignment n × Assignment n,
      0 < (D.mapDist Prod.swap).prob ab → ab.1 ≠ ab.2 := by
    intro ab hp heq
    have hs := hw'.2.2.1 ab hp
    rw [heq, hs.1] at hs
    cases hs.2
  have h1B := witness_fst_side_le (D.mapDist Prod.swap) qB hdiff2 hw'.2.2.2.1
  have hprod : 1 ≤ (n : ℚ) ^ 2 * (qA * qB) := by
    have hm := mul_le_mul h1A h1B (by norm_num) (by positivity)
    linarith
  rw [div_le_iff₀ (mul_pos hw.1 hw.2.1)]
  linarith

/-- Witness set for `advS f` is bounded above by `n²` (`TR20-180 Remark 6.15`). -/
theorem advS_bddAbove {n : Nat} (f : Assignment n → Bool) :
    BddAbove { v : ℝ | ∃ (D : FinDist (Assignment n × Assignment n)) (qA qB : ℚ),
      IsAdvWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) } := by
  refine ⟨(n : ℝ) ^ 2, ?_⟩
  rintro v ⟨D, qA, qB, hw, rfl⟩
  exact_mod_cast advWitness_le_sq_rat hw

/-- **Remark 6.15 (`TR20-180`):** `0 ≤ Adv_s(f)` and `Adv_s(f) ≤ n²` for every `f : Assignment n → Bool`. -/
theorem advS_le_sq {n : Nat} (f : Assignment n → Bool) : 0 ≤ advS f ∧ advS f ≤ (n : ℝ) ^ 2 := by
  constructor
  · apply Real.sSup_nonneg
    rintro v ⟨_, qA, qB, ⟨hqA, hqB, _⟩, rfl⟩
    exact_mod_cast (by positivity : (0 : ℚ) ≤ 1 / (qA * qB))
  · by_cases hne : ∃ v, v ∈ { v : ℝ | ∃ (D : FinDist (Assignment n × Assignment n)) (qA qB : ℚ),
        IsAdvWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) }
    · exact csSup_le hne (fun v ⟨_, _, _, hw, hv⟩ => hv ▸ (by exact_mod_cast advWitness_le_sq_rat hw))
    · have hz : advS f = 0 := by
        unfold advS
        rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
      rw [hz]; positivity

/-- Every non-constant Boolean function admits a trivial `1`-value `IsAdvWitness`. -/
theorem exists_advWitness_of_nonConstant {n : Nat} {f : Assignment n → Bool}
    (hnc : NonConstant f) :
    ∃ (D : FinDist (Assignment n × Assignment n)) (qA qB : ℚ),
      IsAdvWitness f D qA qB ∧ 1 ≤ ((1 / (qA * qB) : ℚ) : ℝ) := by
  obtain ⟨u, v, hu, hv⟩ := hnc
  refine ⟨FinDist.dirac (u, v), 1, 1, ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩, by norm_num⟩
  · intro ab hp
    by_cases heq : ab = (u, v)
    · subst heq; exact ⟨hu, hv⟩
    · simp [FinDist.dirac, heq] at hp
  · intro a i
    have hle : (FinDist.dirac (u, v)).probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤
        (FinDist.dirac (u, v)).probOf (fun ab => ab.1 = a) :=
      (FinDist.dirac (u, v)).probOf_mono (fun _ h => h.1)
    linarith
  · intro b i
    have hle : (FinDist.dirac (u, v)).probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) ≤
        (FinDist.dirac (u, v)).probOf (fun ab => ab.2 = b) :=
      (FinDist.dirac (u, v)).probOf_mono (fun _ h => h.1)
    linarith

/-- For every non-constant `f : Assignment n → Bool`, `1 ≤ advS f`. -/
theorem one_le_advS_of_nonConstant {n : Nat} {f : Assignment n → Bool} (hnc : NonConstant f) :
    1 ≤ advS f := by
  obtain ⟨D, qA, qB, hw, h1⟩ := exists_advWitness_of_nonConstant hnc
  exact le_trans h1 (le_csSup (advS_bddAbove f) ⟨D, qA, qB, hw, rfl⟩)

/-- **Lemma 6.11 (`TR20-180`):** For every `f : Assignment n → Bool`, `Adv_u(f) ≤ Adv_s(f)`. -/
theorem fmt21_lemma6_11_advU_le_advS {n : Nat} (f : Assignment n → Bool) :
    advU f ≤ advS f := by
  by_cases hne : ∃ r, r ∈ { r : ℝ | ∃ R : Finset (Assignment n × Assignment n),
      (∀ ab ∈ R, f ab.1 = true ∧ f ab.2 = false) ∧ r = (advURat R : ℝ) }
  · apply csSup_le hne
    rintro r ⟨R, hRmem, rfl⟩
    by_cases hR : R.Nonempty
    · let dA := advMinDegL R hR
      let dB := advMinDegR R hR
      let mA := advMaxVarL R
      let mB := advMaxVarR R
      by_cases hm0 : mA * mB = 0
      · dsimp only [advURat]
        simp only [hR, ↓reduceDIte]
        have hm0' : advMaxVarL R * advMaxVarR R = 0 := hm0
        simp only [hm0', ↓reduceIte, Rat.cast_zero]
        exact (advS_le_sq f).1
      · have hdA_pos : 0 < dA := advMinDegL_pos R hR
        have hdB_pos : 0 < dB := advMinDegR_pos R hR
        have hmA_pos : 0 < mA := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
        have hmB_pos : 0 < mB := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
        let D := FinDist.uniformOn R hR
        let qA : ℚ := (mA : ℚ) / (dA : ℚ)
        let qB : ℚ := (mB : ℚ) / (dB : ℚ)
        have hqA_pos : 0 < qA := by dsimp only [qA]; positivity
        have hqB_pos : 0 < qB := by dsimp only [qB]; positivity
        have hR_card_pos : (0 : ℚ) < (R.card : ℚ) := by exact_mod_cast hR.card_pos
        have hw : IsAdvWitness f D qA qB := by
          refine ⟨hqA_pos, hqB_pos, ?_, ?_, ?_⟩
          · intro ab hab
            by_cases hm : ab ∈ R
            · exact hRmem ab hm
            · simp [D, FinDist.uniformOn, hm] at hab
          · intro a i
            by_cases haA : a ∈ R.image Prod.fst
            · have hnum : D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤
                  (mA : ℚ) / (R.card : ℚ) := by
                rw [FinDist.probOf_uniformOn]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast le_advMaxVarL R haA i) (le_of_lt hR_card_pos)
              have hden : (dA : ℚ) / (R.card : ℚ) ≤ D.probOf (fun ab => ab.1 = a) := by
                rw [FinDist.probOf_uniformOn]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast advMinDegL_le R hR haA) (le_of_lt hR_card_pos)
              have hmul : qA * ((dA : ℚ) / (R.card : ℚ)) = (mA : ℚ) / (R.card : ℚ) := by
                have hd0 : (dA : ℚ) ≠ 0 := by exact_mod_cast hdA_pos.ne'
                dsimp only [qA]; field_simp
              calc D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)
                  ≤ (mA : ℚ) / (R.card : ℚ) := hnum
                _ = qA * ((dA : ℚ) / (R.card : ℚ)) := hmul.symm
                _ ≤ qA * D.probOf (fun ab => ab.1 = a) :=
                    mul_le_mul_of_nonneg_left hden (le_of_lt hqA_pos)
            · have hz : D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) = 0 := by
                rw [FinDist.probOf_uniformOn]
                have hf : R.filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  rintro ab hm ⟨hab1, _⟩
                  exact haA (Finset.mem_image.mpr ⟨ab, hm, hab1⟩)
                rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
              rw [hz]; exact mul_nonneg (le_of_lt hqA_pos) (D.probOf_nonneg _)
          · intro b i
            by_cases hbB : b ∈ R.image Prod.snd
            · have hnum : D.probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) ≤
                  (mB : ℚ) / (R.card : ℚ) := by
                rw [FinDist.probOf_uniformOn]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast le_advMaxVarR R hbB i) (le_of_lt hR_card_pos)
              have hden : (dB : ℚ) / (R.card : ℚ) ≤ D.probOf (fun ab => ab.2 = b) := by
                rw [FinDist.probOf_uniformOn]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast advMinDegR_le R hR hbB) (le_of_lt hR_card_pos)
              have hmul : qB * ((dB : ℚ) / (R.card : ℚ)) = (mB : ℚ) / (R.card : ℚ) := by
                have hd0 : (dB : ℚ) ≠ 0 := by exact_mod_cast hdB_pos.ne'
                dsimp only [qB]; field_simp
              calc D.probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)
                  ≤ (mB : ℚ) / (R.card : ℚ) := hnum
                _ = qB * ((dB : ℚ) / (R.card : ℚ)) := hmul.symm
                _ ≤ qB * D.probOf (fun ab => ab.2 = b) :=
                    mul_le_mul_of_nonneg_left hden (le_of_lt hqB_pos)
            · have hz : D.probOf (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) = 0 := by
                rw [FinDist.probOf_uniformOn]
                have hf : R.filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  rintro ab hm ⟨hab2, _⟩
                  exact hbB (Finset.mem_image.mpr ⟨ab, hm, hab2⟩)
                rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
              rw [hz]; exact mul_nonneg (le_of_lt hqB_pos) (D.probOf_nonneg _)
        have hval : advURat R = 1 / (qA * qB) := by
          dsimp only [advURat]
          have hm0' : advMaxVarL R * advMaxVarR R ≠ 0 := hm0
          simp only [hR, ↓reduceDIte, hm0', ↓reduceIte]
          dsimp only [qA, qB, dA, dB, mA, mB]
          have hdA0 : (advMinDegL R hR : ℚ) ≠ 0 := by exact_mod_cast hdA_pos.ne'
          have hdB0 : (advMinDegR R hR : ℚ) ≠ 0 := by exact_mod_cast hdB_pos.ne'
          have hmA0 : (advMaxVarL R : ℚ) ≠ 0 := by exact_mod_cast hmA_pos.ne'
          have hmB0 : (advMaxVarR R : ℚ) ≠ 0 := by exact_mod_cast hmB_pos.ne'
          field_simp
        rw [hval]
        exact le_csSup (advS_bddAbove f) ⟨D, qA, qB, hw, rfl⟩
    · dsimp only [advURat]
      simp only [hR, ↓reduceDIte, Rat.cast_zero]
      exact (advS_le_sq f).1
  · have hz : advU f = 0 := by
      unfold advU
      rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
    rw [hz]; exact (advS_le_sq f).1

/-- Encode an `r`-tuple over finite alphabet `α` into `Assignment (r * ℓ)` via per-symbol
encoding `enc : α → Assignment ℓ`. -/
def encodeSeq {r ℓ : Nat} (hℓ : 0 < ℓ) {α : Type*} (enc : α → Assignment ℓ)
    (x : Fin r → α) : Assignment (r * ℓ) :=
  blockJoin hℓ (fun i => enc (x i))

/-- `encodeSeq` is injective whenever `enc` is injective. -/
theorem encodeSeq_injective {r ℓ : Nat} (hℓ : 0 < ℓ) {α : Type*} {enc : α → Assignment ℓ}
    (henc : Function.Injective enc) : Function.Injective (encodeSeq (r := r) hℓ enc) := by
  intro x₁ x₂ heq
  funext i
  have hsl := congrFun (congrArg (fun v => blockSlice v i) heq)
  have h1 : blockSlice (encodeSeq hℓ enc x₁) i = enc (x₁ i) :=
    blockSlice_blockJoin hℓ (fun j => enc (x₁ j)) i
  have h2 : blockSlice (encodeSeq hℓ enc x₂) i = enc (x₂ i) :=
    blockSlice_blockJoin hℓ (fun j => enc (x₂ j)) i
  apply henc
  rw [← h1, ← h2]
  exact funext hsl

private theorem finDist_eq {α : Type*} [Fintype α] {D₁ D₂ : FinDist α}
    (h : ∀ a, D₁.prob a = D₂.prob a) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  exact funext h

private theorem encodeSeq_cond_fst {r ℓ : Nat} (hℓ : 0 < ℓ) {α : Type*} [Fintype α] [DecidableEq α]
    (enc : α → Assignment ℓ) (henc : Function.Injective enc)
    (D : FinDist ((Fin r → α) × (Fin r → α))) (qA : ℚ) (hqA : 0 < qA)
    (hboundA : ∀ (a : Fin r → α) (i : Fin r),
      D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) ≤ qA * D.probOf (fun ab => ab.1 = a)) :
    let emb := fun ab : (Fin r → α) × (Fin r → α) => (encodeSeq hℓ enc ab.1, encodeSeq hℓ enc ab.2)
    let Dbin := D.mapDist emb
    ∀ (a_bin : Assignment (r * ℓ)) (e : Fin (r * ℓ)),
      Dbin.probOf (fun u => u.1 = a_bin ∧ u.1 e ≠ u.2 e) ≤ qA * Dbin.probOf (fun u => u.1 = a_bin) := by
  intro emb Dbin a_bin e
  by_cases hex : ∃ a : Fin r → α, encodeSeq hℓ enc a = a_bin
  · obtain ⟨a, rfl⟩ := hex
    let i := blockIdx hℓ e
    have hL : Dbin.probOf (fun u => u.1 = encodeSeq hℓ enc a ∧ u.1 e ≠ u.2 e) ≤
        D.probOf (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) := by
      dsimp only [Dbin]
      rw [FinDist.probOf_mapDist]
      apply D.probOf_mono
      rintro ⟨a', b'⟩ ⟨ha', hbit⟩
      refine ⟨encodeSeq_injective (r := r) hℓ henc ha', fun heq_i => hbit ?_⟩
      dsimp only [emb, encodeSeq, blockJoin]
      exact congrFun (congrArg enc heq_i) (PNP.KRWBlockCompositionCore.blockOff hℓ e)
    have hR : D.probOf (fun ab => ab.1 = a) =
        Dbin.probOf (fun u => u.1 = encodeSeq hℓ enc a) := by
      dsimp only [Dbin]
      rw [FinDist.probOf_mapDist]
      exact D.probOf_congr_iff
        (fun ab => ⟨congrArg (encodeSeq hℓ enc), fun h => encodeSeq_injective (r := r) hℓ henc h⟩)
    rw [← hR]
    exact le_trans hL (hboundA a i)
  · have hz : Dbin.probOf (fun u => u.1 = a_bin ∧ u.1 e ≠ u.2 e) = 0 := by
      dsimp only [Dbin]
      rw [FinDist.probOf_mapDist]
      unfold FinDist.probOf
      apply Finset.sum_eq_zero
      intro ⟨a', _⟩ _
      have hne : encodeSeq hℓ enc a' ≠ a_bin := fun h => hex ⟨a', h⟩
      simp [emb, hne]
    rw [hz]
    exact mul_nonneg (le_of_lt hqA) (Dbin.probOf_nonneg _)

/-- **Lemma 6.12 (`TR20-180`):** For any finite alphabet function `f : (Fin r → α) → Bool`,
injective `ℓ`-bit encoding `enc : α → Assignment ℓ`, and binary totalization
`f_bin : Assignment (r * ℓ) → Bool` agreeing with `f` on all encoded strings,
`KhrH∞(f) ≤ Adv_s(f_bin)`. -/
theorem fmt21_lemma6_12_khrHInf_le_advS {r ℓ : Nat} (hℓ : 0 < ℓ) {α : Type*}
    [Fintype α] [DecidableEq α] (f : (Fin r → α) → Bool)
    (enc : α → Assignment ℓ) (henc : Function.Injective enc)
    (f_bin : Assignment (r * ℓ) → Bool)
    (hagree : ∀ x : Fin r → α, f_bin (encodeSeq hℓ enc x) = f x) :
    khrHInf f ≤ advS f_bin := by
  by_cases hne : ∃ v, v ∈ { v : ℝ | ∃ (D : FinDist ((Fin r → α) × (Fin r → α))) (qA qB : ℚ),
      IsKhrHInfWitness f D qA qB ∧ v = ((1 / (qA * qB) : ℚ) : ℝ) }
  · apply csSup_le hne
    rintro v ⟨D, qA, qB, hw, rfl⟩
    have ⟨hqA, hqB, hsupp, hboundA, _⟩ := hw
    let emb := fun ab : (Fin r → α) × (Fin r → α) => (encodeSeq hℓ enc ab.1, encodeSeq hℓ enc ab.2)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      exact Prod.ext (encodeSeq_injective (r := r) hℓ henc (congrArg Prod.fst heq))
        (encodeSeq_injective (r := r) hℓ henc (congrArg Prod.snd heq))
    let Dbin := D.mapDist emb
    have hsw : (D.mapDist Prod.swap).mapDist emb = Dbin.mapDist Prod.swap := by
      apply finDist_eq
      rintro ⟨u1, u2⟩
      dsimp only [FinDist.mapDist, Dbin]
      have hL : (∑ x : (Fin r → α) × (Fin r → α),
          if emb x = (u1, u2) then ∑ y : (Fin r → α) × (Fin r → α),
            if Prod.swap y = x then D.prob y else 0 else 0) =
          ∑ y : (Fin r → α) × (Fin r → α), if emb (Prod.swap y) = (u1, u2) then D.prob y else 0 := by
        have hrow : ∀ x : (Fin r → α) × (Fin r → α),
            (if emb x = (u1, u2) then ∑ y, if Prod.swap y = x then D.prob y else 0 else 0) =
            if emb x = (u1, u2) then D.prob (Prod.swap x) else 0 := by
          intro x
          by_cases hx : emb x = (u1, u2)
          · simp only [hx, ↓reduceIte]
            rw [Finset.sum_eq_single (Prod.swap x)]
            · simp
            · intro y _ hne
              split_ifs with hy
              · exact False.elim (hne (by rw [← hy]; simp))
              · rfl
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · simp [hx]
        rw [Finset.sum_congr rfl (fun x _ => hrow x)]
        refine Finset.sum_bij (fun x _ => Prod.swap x) (fun _ _ => Finset.mem_univ _)
          (fun x y _ _ h => Prod.swap_injective h)
          (fun y _ => ⟨Prod.swap y, Finset.mem_univ _, by simp⟩)
          (fun x _ => by simp)
      have hR : (∑ x : Assignment (r * ℓ) × Assignment (r * ℓ),
          if Prod.swap x = (u1, u2) then ∑ y : (Fin r → α) × (Fin r → α),
            if emb y = x then D.prob y else 0 else 0) =
          ∑ y : (Fin r → α) × (Fin r → α), if Prod.swap (emb y) = (u1, u2) then D.prob y else 0 := by
        rw [Finset.sum_eq_single (u2, u1)]
        · simp only [Prod.swap_prod_mk, ↓reduceIte]
          apply Finset.sum_congr rfl
          rintro ⟨a, b⟩ _
          split_ifs with h1 h2 h2 <;> try rfl
          · exact False.elim (h2 (by simp [h1]))
          · refine False.elim (h1 ?_)
            rcases he : emb (a, b) with ⟨e1, e2⟩
            simp only [he, Prod.swap_prod_mk, Prod.mk.injEq] at h2
            simp [h2]
        · rintro ⟨x1, x2⟩ _ hne
          split_ifs with hx
          · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hx
            exact False.elim (hne (by simp [hx]))
          · rfl
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hL, hR]
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ _
      have heq : emb (Prod.swap (a, b)) = Prod.swap (emb (a, b)) := rfl
      rw [heq]
    have hw_bin : IsAdvWitness f_bin Dbin qA qB := by
      refine ⟨hqA, hqB, ?_, encodeSeq_cond_fst hℓ enc henc D qA hqA hboundA, fun b_bin e => ?_⟩
      · intro u hu
        by_cases hex : ∃ ab, emb ab = u
        · obtain ⟨⟨a, b⟩, rfl⟩ := hex
          have hprob_eq : Dbin.prob (emb (a, b)) = D.prob (a, b) := by
            dsimp only [Dbin, FinDist.mapDist]
            rw [Finset.sum_eq_single (a, b)]
            · simp
            · intro ab _ hne
              split_ifs with hab
              · exact False.elim (hne (hemb_inj hab))
              · rfl
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [hprob_eq] at hu
          have hs := hsupp (a, b) hu
          exact ⟨(hagree a).trans hs.1, (hagree b).trans hs.2.1⟩
        · have hz : Dbin.prob u = 0 := by
            dsimp only [Dbin, FinDist.mapDist]
            apply Finset.sum_eq_zero; intro ab _
            have hne : emb ab ≠ u := fun h => hex ⟨ab, h⟩
            simp [hne]
          linarith
      · have h2 := encodeSeq_cond_fst hℓ enc henc (D.mapDist Prod.swap) qB hqB hw.negSwap.2.2.2.1 b_bin e
        change ((D.mapDist Prod.swap).mapDist emb).probOf _ ≤
          qB * ((D.mapDist Prod.swap).mapDist emb).probOf _ at h2
        rw [hsw] at h2
        change (Dbin.mapDist Prod.swap).probOf _ ≤ qB * (Dbin.mapDist Prod.swap).probOf _ at h2
        conv_lhs at h2 => rw [FinDist.probOf_mapDist]
        conv_rhs at h2 => rw [FinDist.probOf_mapDist]
        rw [Dbin.probOf_congr_iff (P := fun u => u.2 = b_bin ∧ u.1 e ≠ u.2 e)
            (Q := fun u => (Prod.swap u).1 = b_bin ∧ (Prod.swap u).1 e ≠ (Prod.swap u).2 e)
            (fun u => by simp [Prod.swap, ne_comm]),
          Dbin.probOf_congr_iff (P := fun u => u.2 = b_bin)
            (Q := fun u => (Prod.swap u).1 = b_bin) (fun u => by simp [Prod.swap])]
        exact h2
    exact le_csSup (advS_bddAbove f_bin) ⟨Dbin, qA, qB, hw_bin, rfl⟩
  · have hz : khrHInf f = 0 := by
      unfold khrHInf
      rw [Set.not_nonempty_iff_eq_empty.mp (fun ⟨x, hx⟩ => hne ⟨x, hx⟩), Real.sSup_empty]
    rw [hz]; exact (advS_le_sq f_bin).1

/-- Deterministic single-variable projection determined by pair `(a, b)` of `1`- and `0`-inputs
(`TR20-180 Lemma 6.14`): `π_{y←1} = a` and `π_{y←0} = b`. -/
def projOfAdvPair {k : Nat} (ab : Assignment k × Assignment k) : Projection k 1 :=
  fun i => if ab.1 i = ab.2 i then .const (ab.2 i) else .pvar 0 (ab.1 i)

private theorem projOfAdvPair_substVar_true {k : Nat} (ab : Assignment k × Assignment k) :
    (projOfAdvPair ab).substVar 0 true = fun i => .const (ab.1 i) := by
  funext i
  dsimp only [Projection.substVar, projOfAdvPair]
  split_ifs with h
  · simp [ProjAtom.substVar, h]
  · simp only [ProjAtom.substVar]
    cases ab.1 i <;> simp

private theorem projOfAdvPair_substVar_false {k : Nat} (ab : Assignment k × Assignment k) :
    (projOfAdvPair ab).substVar 0 false = fun i => .const (ab.2 i) := by
  funext i
  dsimp only [Projection.substVar, projOfAdvPair]
  split_ifs with h
  · simp [ProjAtom.substVar]
  · simp only [ProjAtom.substVar]
    cases ha : ab.1 i <;> cases hb : ab.2 i <;> simp_all

/-- **Lemma 6.14 (`TR20-180`, Witness Form):** Every soft-adversary witness `(D, qA, qB)` for
`g : Assignment k → Bool` induces a `(qB, qA)`-hiding projection `π` onto `1` variable such that
every `p` with positive probability satisfies `NonConstant (p.applyFn g)`. -/
theorem fmt21_lemma6_14_witness {k : Nat} {g : Assignment k → Bool}
    {D : FinDist (Assignment k × Assignment k)} {qA qB : ℚ}
    (hw : IsAdvWitness g D qA qB) :
    ∃ π : FinDist (Projection k 1),
      IsHidingProj π qB qA ∧
      (∀ p : Projection k 1, 0 < π.prob p → NonConstant (p.applyFn g)) := by
  let π : FinDist (Projection k 1) := D.mapDist projOfAdvPair
  refine ⟨π, ?_, ?_⟩
  · refine ⟨le_of_lt hw.2.1, le_of_lt hw.1, fun π₀ σ i j => ?_⟩
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    by_cases hconst : ∀ c : Fin k, ∃ bit : Bool, π₀ c = .const bit
    · let vec : Assignment k := fun c => match π₀ c with | .const bit => bit | .pvar _ _ => false
      have hπ₀_eq : π₀ = fun c => .const (vec c) := by
        funext c; obtain ⟨bit, hc⟩ := hconst c; simp [vec, hc]
      have hconst_inj : ∀ x y : Assignment k,
          (fun c : Fin k => (ProjAtom.const (x c) : ProjAtom 1)) =
            (fun c => ProjAtom.const (y c)) ↔ x = y := fun x y =>
        ⟨fun heq => funext (fun c => by simpa using congrFun heq c), fun h => by rw [h]⟩
      have hvar_iff : ∀ ab : Assignment k × Assignment k,
          (projOfAdvPair ab i).var? = some 0 ↔ ab.1 i ≠ ab.2 i := by
        intro ab; dsimp only [projOfAdvPair]; split_ifs with h <;> simp [h, ProjAtom.var?]
      unfold π
      rw [FinDist.probOf_mapDist, FinDist.probOf_mapDist]
      cases σ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [D.probOf_congr_iff
            (P := fun ab => (projOfAdvPair ab i).var? = some 0 ∧ (projOfAdvPair ab).substVar 0 false = π₀)
            (Q := fun ab => ab.2 = vec ∧ ab.1 i ≠ ab.2 i)
            (fun ab => by rw [projOfAdvPair_substVar_false, hπ₀_eq, hvar_iff, hconst_inj]; exact and_comm),
          D.probOf_congr_iff (P := fun ab => (projOfAdvPair ab).substVar 0 false = π₀)
            (Q := fun ab => ab.2 = vec)
            (fun ab => by rw [projOfAdvPair_substVar_false, hπ₀_eq, hconst_inj])]
        exact hw.2.2.2.2 vec i
      · simp only [↓reduceIte]
        rw [D.probOf_congr_iff
            (P := fun ab => (projOfAdvPair ab i).var? = some 0 ∧ (projOfAdvPair ab).substVar 0 true = π₀)
            (Q := fun ab => ab.1 = vec ∧ ab.1 i ≠ ab.2 i)
            (fun ab => by rw [projOfAdvPair_substVar_true, hπ₀_eq, hvar_iff, hconst_inj]; exact and_comm),
          D.probOf_congr_iff (P := fun ab => (projOfAdvPair ab).substVar 0 true = π₀)
            (Q := fun ab => ab.1 = vec)
            (fun ab => by rw [projOfAdvPair_substVar_true, hπ₀_eq, hconst_inj])]
        exact hw.2.2.2.1 vec i
    · push Not at hconst
      obtain ⟨c, hc⟩ := hconst
      have hzero : π.probOf (fun p => (p i).var? = some 0 ∧ p.substVar 0 σ = π₀) = 0 := by
        unfold π
        rw [FinDist.probOf_mapDist]
        unfold FinDist.probOf
        apply Finset.sum_eq_zero
        intro ab _
        have hne : (projOfAdvPair ab).substVar 0 σ ≠ π₀ := by
          intro heq
          have hcc := congrFun heq c
          cases σ
          · rw [projOfAdvPair_substVar_false] at hcc; exact hc (ab.2 c) hcc.symm
          · rw [projOfAdvPair_substVar_true] at hcc; exact hc (ab.1 c) hcc.symm
        simp [hne]
      rw [hzero]
      exact mul_nonneg (by cases σ <;> [exact le_of_lt hw.2.1; exact le_of_lt hw.1])
        (π.probOf_nonneg _)
  · intro p hp
    have hex : ∃ ab : Assignment k × Assignment k, 0 < D.prob ab ∧ projOfAdvPair ab = p := by
      by_contra hnone
      push Not at hnone
      have hp0 : π.prob p = 0 := by
        dsimp only [π, FinDist.mapDist]
        apply Finset.sum_eq_zero
        intro ab _
        by_cases heq : projOfAdvPair ab = p
        · have hle : ¬ 0 < D.prob ab := fun hlt => hnone ab hlt heq
          have hz : D.prob ab = 0 := le_antisymm (le_of_not_gt hle) (D.nonneg ab)
          simp [hz, heq]
        · simp [heq]
      linarith
    obtain ⟨ab, hab, rfl⟩ := hex
    have hsup := hw.2.2.1 ab hab
    refine ⟨fun _ => true, fun _ => false, ?_, ?_⟩
    · have ha : (fun i => (projOfAdvPair ab i).eval (fun _ => true)) = ab.1 := by
        funext i
        dsimp only [projOfAdvPair]
        split_ifs with h
        · exact h.symm
        · dsimp only [ProjAtom.eval]
          cases ab.1 i <;> rfl
      simpa [Projection.applyFn, ha] using hsup.1
    · have hb : (fun i => (projOfAdvPair ab i).eval (fun _ => false)) = ab.2 := by
        funext i
        dsimp only [projOfAdvPair]
        split_ifs with h
        · rfl
        · dsimp only [ProjAtom.eval]
          cases h1 : ab.1 i <;> cases h2 : ab.2 i <;> simp_all
      simpa [Projection.applyFn, hb] using hsup.2

/-- **Lemma 6.14 (`TR20-180`, Supremum Approximation Form):**
For any non-constant `g : Assignment k → Bool` and every `v < Adv_s(g)`, there exists a
`(q₀, q₁)`-hiding projection `π` onto `1` variable such that every `p` in its support
satisfies `NonConstant (p.applyFn g)` and `v ≤ (q₀ * q₁)⁻¹`. -/
theorem fmt21_lemma6_14_approx {k : Nat} {g : Assignment k → Bool}
    (hnc : NonConstant g) {v : ℝ} (hv : v < advS g) :
    ∃ (π : FinDist (Projection k 1)) (q0 q1 : ℚ),
      0 < q0 ∧ 0 < q1 ∧ IsHidingProj π q0 q1 ∧
      v ≤ ((1 / (q0 * q1) : ℚ) : ℝ) ∧
      ∀ p : Projection k 1, 0 < π.prob p → NonConstant (p.applyFn g) := by
  have hne : { w : ℝ | ∃ (D : FinDist (Assignment k × Assignment k)) (qA qB : ℚ),
      IsAdvWitness g D qA qB ∧ w = ((1 / (qA * qB) : ℚ) : ℝ) }.Nonempty := by
    obtain ⟨D, qA, qB, hw, _⟩ := exists_advWitness_of_nonConstant hnc
    exact ⟨_, D, qA, qB, hw, rfl⟩
  obtain ⟨w, ⟨D, qA, qB, hw, rfl⟩, hvw⟩ := exists_lt_of_lt_csSup hne hv
  obtain ⟨π, hhide, hpnc⟩ := fmt21_lemma6_14_witness hw
  refine ⟨π, qB, qA, hw.2.1, hw.1, hhide, ?_, hpnc⟩
  have hcomm : ((1 / (qB * qA) : ℚ) : ℝ) = ((1 / (qA * qB) : ℚ) : ℝ) := by
    rw [mul_comm qB qA]
  rw [hcomm]
  exact le_of_lt hvw

end SoftAdversaryAndHiding

/-! ## Section 4: `KRW` Block-Composition Shrinkage & Analytic Bridges (`§7`) -/

section KRWShrinkageBridges

private def substDMFormula {n m : Nat} (p : Projection n m) : DMFormula n → DMFormula m
  | .const b => .const b
  | .lit i pos =>
      match p i with
      | .const b => .const (if pos then b else !b)
      | .pvar j ppos => .lit j (if pos then ppos else !ppos)
  | .and a b => .and (substDMFormula p a) (substDMFormula p b)
  | .or a b => .or (substDMFormula p a) (substDMFormula p b)

private theorem eval_substDMFormula {n m : Nat} (p : Projection n m) (φ : DMFormula n)
    (y : Assignment m) :
    (substDMFormula p φ).eval y = φ.eval (fun i => (p i).eval y) := by
  induction φ with
  | const b => rfl
  | «lit» i pos =>
      dsimp only [substDMFormula, DMFormula.eval]
      cases hp : p i with
      | const b =>
          dsimp only [ProjAtom.eval]
          cases pos <;> rfl
      | pvar j ppos =>
          dsimp only [DMFormula.eval, ProjAtom.eval]
          cases pos <;> cases ppos <;> simp
  | and a b iha ihb => simp [substDMFormula, DMFormula.eval, iha, ihb]
  | or a b iha ihb => simp [substDMFormula, DMFormula.eval, iha, ihb]

private theorem leafSize_substDMFormula {n m : Nat} (p : Projection n m) (φ : DMFormula n) :
    (substDMFormula p φ).leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => rfl
  | «lit» i pos =>
      dsimp only [substDMFormula, DMFormula.leafSize]
      cases p i <;> simp [DMFormula.leafSize]
  | and a b iha ihb =>
      simp only [substDMFormula, DMFormula.leafSize]
      exact Nat.add_le_add iha ihb
  | or a b iha ihb =>
      simp only [substDMFormula, DMFormula.leafSize]
      exact Nat.add_le_add iha ihb

private def shiftDMFormula {k m : Nat} (i : Fin m) :
    DMFormula k → DMFormula (m * k)
  | .const b => .const b
  | .lit off pos => .lit (PNP.KRWBlockCompositionCore.blockCoord i off) pos
  | .and a b => .and (shiftDMFormula i a) (shiftDMFormula i b)
  | .or a b => .or (shiftDMFormula i a) (shiftDMFormula i b)

private theorem eval_shiftDMFormula {k m : Nat} (i : Fin m)
    (ψ : DMFormula k) (x : Assignment (m * k)) :
    (shiftDMFormula i ψ).eval x = ψ.eval (blockSlice x i) := by
  induction ψ with
  | const b => rfl
  | «lit» off pos =>
      simp only [shiftDMFormula, DMFormula.eval, blockSlice]
  | and a b iha ihb => simp [shiftDMFormula, DMFormula.eval, iha, ihb]
  | or a b iha ihb => simp [shiftDMFormula, DMFormula.eval, iha, ihb]

private theorem leafSize_shiftDMFormula {k m : Nat} (i : Fin m) (ψ : DMFormula k) :
    (shiftDMFormula i ψ).leafSize = ψ.leafSize := by
  induction ψ with
  | const _ => rfl
  | «lit» _ _ => rfl
  | and a b iha ihb => simp [shiftDMFormula, DMFormula.leafSize, iha, ihb]
  | or a b iha ihb => simp [shiftDMFormula, DMFormula.leafSize, iha, ihb]

private def blockCompDMFormula {m k : Nat}
    (φ : DMFormula m) (ψ : DMFormula k) : DMFormula (m * k) :=
  match φ with
  | .const b => .const b
  | .lit i true => shiftDMFormula i ψ
  | .lit i false => shiftDMFormula i ψ.negForm
  | .and a b => .and (blockCompDMFormula a ψ) (blockCompDMFormula b ψ)
  | .or a b => .or (blockCompDMFormula a ψ) (blockCompDMFormula b ψ)

private theorem eval_blockCompDMFormula {m k : Nat}
    (φ : DMFormula m) (ψ : DMFormula k) (x : Assignment (m * k)) :
    (blockCompDMFormula φ ψ).eval x = φ.eval (fun i => ψ.eval (blockSlice x i)) := by
  induction φ with
  | const b => rfl
  | «lit» i pos =>
      cases pos
      · simp [blockCompDMFormula, eval_shiftDMFormula, DMFormula.eval]
      · simp [blockCompDMFormula, eval_shiftDMFormula, DMFormula.eval]
  | and a b iha ihb => simp [blockCompDMFormula, DMFormula.eval, iha, ihb]
  | or a b iha ihb => simp [blockCompDMFormula, DMFormula.eval, iha, ihb]

private theorem leafSize_blockCompDMFormula {m k : Nat}
    (φ : DMFormula m) (ψ : DMFormula k) :
    (blockCompDMFormula φ ψ).leafSize = φ.leafSize * ψ.leafSize := by
  induction φ with
  | const _ => simp [blockCompDMFormula, DMFormula.leafSize]
  | «lit» i pos =>
      cases pos <;> simp [blockCompDMFormula, DMFormula.leafSize, leafSize_shiftDMFormula]
  | and a b iha ihb =>
      simp only [blockCompDMFormula, DMFormula.leafSize, iha, ihb]
      ring
  | or a b iha ihb =>
      simp only [blockCompDMFormula, DMFormula.leafSize, iha, ihb]
      ring

private def liftZeroLitDM {n : Nat} : DMFormula n → DMFormula (n + 1)
  | .const b => .const b
  | .lit i pos => .lit i.succ pos
  | .and a b => .and (liftZeroLitDM a) (liftZeroLitDM b)
  | .or a b => .or (liftZeroLitDM a) (liftZeroLitDM b)

private theorem eval_liftZeroLitDM {n : Nat} (φ : DMFormula n) (x : Assignment (n + 1)) :
    (liftZeroLitDM φ).eval x = φ.eval (fun i => x i.succ) := by
  induction φ with
  | const _ => rfl
  | «lit» _ _ => simp [liftZeroLitDM, DMFormula.eval]
  | and _ _ iha ihb => simp [liftZeroLitDM, DMFormula.eval, iha, ihb]
  | or _ _ iha ihb => simp [liftZeroLitDM, DMFormula.eval, iha, ihb]

private theorem leafSize_liftZeroLitDM {n : Nat} (φ : DMFormula n) :
    (liftZeroLitDM φ).leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | «lit» _ _ => rfl
  | and _ _ iha ihb => simp [liftZeroLitDM, DMFormula.leafSize, iha, ihb]
  | or _ _ iha ihb => simp [liftZeroLitDM, DMFormula.leafSize, iha, ihb]

private def shannonDMFormula : (n : Nat) → (Assignment n → Bool) → DMFormula n
  | 0, f => .const (f (fun i => i.elim0))
  | n + 1, f =>
      let f1 : Assignment n → Bool := fun y => f (Fin.cons true y)
      let f0 : Assignment n → Bool := fun y => f (Fin.cons false y)
      .or (.and (.lit 0 true) (liftZeroLitDM (shannonDMFormula n f1)))
          (.and (.lit 0 false) (liftZeroLitDM (shannonDMFormula n f0)))

private theorem eval_shannonDMFormula :
    ∀ (n : Nat) (f : Assignment n → Bool) (x : Assignment n),
      (shannonDMFormula n f).eval x = f x
  | 0, f, x => by
      have hx : x = fun i => i.elim0 := funext (fun i => i.elim0)
      subst hx; rfl
  | n + 1, f, x => by
      dsimp only [shannonDMFormula, DMFormula.eval]
      rw [eval_liftZeroLitDM, eval_liftZeroLitDM, eval_shannonDMFormula n, eval_shannonDMFormula n]
      cases hx0 : x 0
      · have hcon : Fin.cons false (fun i : Fin n => x i.succ) = x := by
          funext j
          refine Fin.cases ?_ (fun _ => rfl) j
          exact hx0.symm
        simp [hcon]
      · have hcon : Fin.cons true (fun i : Fin n => x i.succ) = x := by
          funext j
          refine Fin.cases ?_ (fun _ => rfl) j
          exact hx0.symm
        simp [hcon]

private theorem leafSize_shannonDMFormula :
    ∀ (n : Nat) (f : Assignment n → Bool),
      (shannonDMFormula n f).leafSize ≤ n * 2 ^ n
  | 0, f => by simp [shannonDMFormula, DMFormula.leafSize]
  | n + 1, f => by
      have ih1 := leafSize_shannonDMFormula n (fun y => f (Fin.cons true y))
      have ih0 := leafSize_shannonDMFormula n (fun y => f (Fin.cons false y))
      dsimp only [shannonDMFormula, DMFormula.leafSize]
      rw [leafSize_liftZeroLitDM, leafSize_liftZeroLitDM]
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have hexp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      rw [hexp]
      nlinarith

/-- Every `n`-variable Boolean function satisfies `minLeafSize f ≤ n * 2^n` via
Shannon expansion. -/
theorem minLeafSize_le_mul_two_pow {n : Nat} (f : Assignment n → Bool) :
    minLeafSize f ≤ n * 2 ^ n := by
  exact le_trans (minLeafSize_le_leafSize (eval_shannonDMFormula n f))
    (leafSize_shannonDMFormula n f)

/-- **Projection Monotonicity of `minLeafSize`:** Applying any projection `p` cannot increase
minimal De Morgan leaf size. -/
theorem minLeafSize_applyFn_le {n m : Nat} (p : Projection n m) (h : Assignment n → Bool) :
    minLeafSize (p.applyFn h) ≤ minLeafSize h := by
  obtain ⟨φ, hev, hsz, _⟩ := exists_minimal_dmFormula h
  have hp : (substDMFormula p φ).leafSize ≤ φ.leafSize := leafSize_substDMFormula p φ
  have hev' : ∀ y, (substDMFormula p φ).eval y = p.applyFn h y := fun y => by
    rw [eval_substDMFormula, Projection.applyFn, hev]
  exact le_trans (minLeafSize_le_leafSize hev') (by rwa [hsz] at hp)

/-- Submultiplicativity of `minLeafSize` under block composition (`hk : 0 < k`):
`minLeafSize (blockComp f g) ≤ minLeafSize f * minLeafSize g`. -/
theorem minLeafSize_blockComp_le_mul {m k : Nat} (_hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    minLeafSize (blockComp f g) ≤ minLeafSize f * minLeafSize g := by
  obtain ⟨φ, hf, hsφ, _⟩ := exists_minimal_dmFormula f
  obtain ⟨ψ, hg, hsψ, _⟩ := exists_minimal_dmFormula g
  have hev : ∀ x, (blockCompDMFormula φ ψ).eval x = blockComp f g x := fun x => by
    rw [eval_blockCompDMFormula]
    simp only [blockComp, hf, hg]
  calc minLeafSize (blockComp f g)
      ≤ (blockCompDMFormula φ ψ).leafSize := minLeafSize_le_leafSize hev
    _ = φ.leafSize * ψ.leafSize := leafSize_blockCompDMFormula φ ψ
    _ = minLeafSize f * minLeafSize g := by rw [hsφ, hsψ]

/-- Whenever `0 < k` and `g : Assignment k → Bool` is `NonConstant`, block composition does not
decrease outer formula complexity: `minLeafSize f ≤ minLeafSize (blockComp f g)`. -/
theorem minLeafSize_le_blockComp {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) (hg : NonConstant g) :
    minLeafSize f ≤ minLeafSize (blockComp f g) := by
  obtain ⟨a, b, ha, hb⟩ := hg
  let ps : Fin m → Projection k 1 := fun _ => projOfAdvPair (a, b)
  have hnc : ∀ i : Fin m, NonConstant ((ps i).applyFn g) := by
    intro _
    refine ⟨fun _ => true, fun _ => false, ?_, ?_⟩
    · have heq : (fun e => (projOfAdvPair (a, b) e).eval (fun _ => true)) = a := by
        funext e
        dsimp only [projOfAdvPair]
        split_ifs with h
        · exact h.symm
        · dsimp only [ProjAtom.eval]; cases a e <;> rfl
      have hsub : g (fun e => (projOfAdvPair (a, b) e).eval (fun _ => true)) = g a :=
        congrArg g heq
      simpa [Projection.applyFn, ps, hsub] using ha
    · have heq : (fun e => (projOfAdvPair (a, b) e).eval (fun _ => false)) = b := by
        funext e
        dsimp only [projOfAdvPair]
        split_ifs with h
        · rfl
        · dsimp only [ProjAtom.eval]; cases h1 : a e <;> cases h2 : b e <;> simp_all
      have hsub : g (fun e => (projOfAdvPair (a, b) e).eval (fun _ => false)) = g b :=
        congrArg g heq
      simpa [Projection.applyFn, ps, hsub] using hb
  exact le_trans (blockProjPack_blockComp_minLeafSize_ge hk f g ps hnc)
    (minLeafSize_applyFn_le (blockProjPack hk ps) (blockComp f g))

private theorem exists_sensitive_coord {m : Nat} (f : Assignment m → Bool)
    (hf : NonConstant f) :
    ∃ (i₀ : Fin m) (c : Assignment m),
      f c = true ∧ f (Function.update c i₀ (!(c i₀))) = false := by
  obtain ⟨a, b, ha, hb⟩ := hf
  let hyb : Nat → Assignment m := fun t i => if i.val < t then b i else a i
  have h0 : f (hyb 0) = true := by simpa [hyb] using ha
  have hm : f (hyb m) = false := by
    have heq : hyb m = b := funext (fun i => by simp [hyb, i.isLt])
    rwa [heq]
  have hex : ∃ t < m, f (hyb t) = true ∧ f (hyb (t + 1)) = false := by
    by_contra hnone
    push Not at hnone
    have hinv : ∀ t ≤ m, f (hyb t) = true := by
      intro t
      induction t with
      | zero => intro _; exact h0
      | succ t ih =>
          intro htm
          have hht := ih (Nat.le_of_succ_le htm)
          have hstep := hnone t htm hht
          cases hfv : f (hyb (t + 1)) with
          | true => rfl
          | false => exact False.elim (hstep hfv)
    have hcontra := hinv m le_rfl
    rw [hm] at hcontra
    cases hcontra
  obtain ⟨t, ht, ht1, ht2⟩ := hex
  let i₀ : Fin m := ⟨t, ht⟩
  refine ⟨i₀, hyb t, ht1, ?_⟩
  have hne : b i₀ ≠ a i₀ := by
    intro heq
    have hsame : hyb (t + 1) = hyb t := by
      funext j
      dsimp only [hyb]
      by_cases hj : j = i₀
      · subst hj; simp [i₀, heq]
      · have hne_val : j.val ≠ t := fun hv => hj (Fin.ext hv)
        split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
    rw [hsame, ht1] at ht2
    cases ht2
  have hupd : hyb (t + 1) = Function.update (hyb t) i₀ (!(hyb t i₀)) := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp only [Function.update_self, hyb, i₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
        lt_self_iff_false]
      dsimp only [i₀] at hne
      cases ha' : a ⟨t, ht⟩ <;> cases hb' : b ⟨t, ht⟩ <;> simp_all
    · have hne_val : j.val ≠ t := fun hv => hj (Fin.ext hv)
      rw [Function.update_of_ne hj]
      dsimp only [hyb]
      split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
  rwa [← hupd]

/-- Whenever `0 < k` and `f : Assignment m → Bool` is `NonConstant`, block composition does not
decrease inner formula complexity: `minLeafSize g ≤ minLeafSize (blockComp f g)`. -/
theorem minLeafSize_right_le_blockComp {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf : NonConstant f) (hg : NonConstant g) :
    minLeafSize g ≤ minLeafSize (blockComp f g) := by
  obtain ⟨i₀, c, hc1, hc0⟩ := exists_sensitive_coord f hf
  obtain ⟨u, v, hu, hv⟩ := hg
  let p : Projection (m * k) k := fun e =>
    if blockIdx hk e = i₀ then .pvar (PNP.KRWBlockCompositionCore.blockOff hk e) true
    else .const
      (if c (blockIdx hk e) then u (PNP.KRWBlockCompositionCore.blockOff hk e)
       else v (PNP.KRWBlockCompositionCore.blockOff hk e))
  have hslice_eq : ∀ (y : Assignment k) (i : Fin m),
      blockSlice (fun e => (p e).eval y) i =
        if i = i₀ then y else if c i then u else v := by
    intro y i
    funext off
    dsimp only [blockSlice, p]
    rw [PNP.KRWBlockCompositionCore.blockIdx_blockCoord,
      PNP.KRWBlockCompositionCore.blockOff_blockCoord]
    split_ifs <;> simp [ProjAtom.eval]
  have happ : p.applyFn (blockComp f g) =
      if c i₀ then g else (fun y => !g y) := by
    funext y
    dsimp only [Projection.applyFn, blockComp]
    have harg : (fun i => g (blockSlice (fun e => (p e).eval y) i)) =
        Function.update c i₀ (g y) := by
      funext i
      rw [hslice_eq y i]
      by_cases hi : i = i₀
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        simp only [hi, ↓reduceIte]
        cases hc : c i <;> simp [hu, hv]
    rw [harg]
    by_cases hci : c i₀ = true
    · simp only [hci, ↓reduceIte]
      have hc_id : Function.update c i₀ true = c :=
        Function.update_eq_self_iff.mpr hci.symm
      rw [hci, Bool.not_true] at hc0
      cases hgy : g y
      · exact hc0
      · rwa [hc_id]
    · have hcf : c i₀ = false := Bool.eq_false_iff.mpr hci
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hc_id : Function.update c i₀ false = c :=
        Function.update_eq_self_iff.mpr hcf.symm
      rw [hcf, Bool.not_false] at hc0
      cases hgy : g y
      · rwa [hc_id]
      · exact hc0
  have hmin : minLeafSize g = minLeafSize (p.applyFn (blockComp f g)) := by
    rw [happ]
    cases c i₀
    · exact (PNP.Hastad98FormulaShrinkCore.minLeafSize_not g).symm
    · rfl
  rw [hmin]
  exact minLeafSize_applyFn_le p (blockComp f g)

/-- **`Remark 4.9` + `Theorem 7.1` Sub-Supremum Shrinkage Step:** For any `v` with `0 < v < Adv_s(g)`,
block composition satisfies `((minLeafSize f : ℝ) - 8) * v ≤ 1448 * m² * s^{1 + 9 / √(log₂ s)}`. -/
theorem fmt21_krw_raw_bound {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g)
    {v : ℝ} (hv0 : 0 < v) (hv : v < advS g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * v ≤ 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by
  intro s r
  have hs2 : 2 ≤ s := le_trans hf2 (minLeafSize_le_blockComp hk f g hg)
  obtain ⟨π, q0, q1, hq0, hq1, hhide, hqv, hpnc⟩ := fmt21_lemma6_14_approx hg hv
  let πs : Fin m → FinDist (Projection k 1) := fun _ => π
  let πJoin := blockProjJoin hk πs
  have hhideJoin : IsHidingProj πJoin q0 q1 :=
    blockProjJoin_isHiding hk πs (le_of_lt hq0) (le_of_lt hq1) (fun _ => hhide)
  have hcor := fmt21_cor4_6_combined hm πJoin hhideJoin (blockProjJoin_maxVars_one hk πs)
    (blockComp f g) hs2
  have hexp_ge : (minLeafSize f : ℚ) ≤
      πJoin.expect (fun p => (minLeafSize (p.applyFn (blockComp f g)) : ℚ)) := by
    dsimp only [πJoin, blockProjJoin]
    rw [FinDist.expect_mapDist]
    unfold FinDist.expect
    calc (minLeafSize f : ℚ)
        = (∑ ps : Fin m → Projection k 1, (FinDist.pi πs).prob ps) * (minLeafSize f : ℚ) := by
          rw [(FinDist.pi πs).sum_eq_one, one_mul]
      _ = ∑ ps : Fin m → Projection k 1, (FinDist.pi πs).prob ps * (minLeafSize f : ℚ) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ ps : Fin m → Projection k 1,
            (FinDist.pi πs).prob ps * (minLeafSize ((blockProjPack hk ps).applyFn (blockComp f g)) : ℚ) := by
          apply Finset.sum_le_sum
          intro ps _
          by_cases hp0 : (FinDist.pi πs).prob ps = 0
          · simp [hp0]
          · have hslice_nc : ∀ i : Fin m, NonConstant ((ps i).applyFn g) := by
              intro i
              apply hpnc
              by_contra hpi0
              have hpi_eq : π.prob (ps i) = 0 := le_antisymm (le_of_not_gt hpi0) (π.nonneg _)
              have hpi_prod : (FinDist.pi πs).prob ps = 0 := by
                unfold FinDist.pi
                exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [πs] using hpi_eq)
              exact hp0 hpi_prod
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast blockProjPack_blockComp_minLeafSize_ge hk f g ps hslice_nc)
              ((FinDist.pi πs).nonneg ps)
  have hchain : (minLeafSize f : ℝ) - 8 ≤
      1448 * (m : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by
    have hexp_real : (minLeafSize f : ℝ) ≤
        (πJoin.expect (fun p => (minLeafSize (p.applyFn (blockComp f g)) : ℚ)) : ℝ) := by
      exact_mod_cast hexp_ge
    simp only [Nat.cast_one, one_pow, mul_one] at hcor
    linarith
  have hqv_prod : ((q0 * q1 : ℚ) : ℝ) * v ≤ 1 := by
    have hq01_pos : (0 : ℝ) < ((q0 * q1 : ℚ) : ℝ) := by exact_mod_cast mul_pos hq0 hq1
    have h1 : (1 / ((q0 * q1 : ℚ) : ℝ)) = ((1 / (q0 * q1) : ℚ) : ℝ) := by push_cast; rfl
    rw [← h1] at hqv
    calc ((q0 * q1 : ℚ) : ℝ) * v ≤ ((q0 * q1 : ℚ) : ℝ) * (1 / ((q0 * q1 : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hqv (le_of_lt hq01_pos)
      _ = 1 := mul_one_div_cancel (ne_of_gt hq01_pos)
  have hmulv := mul_le_mul_of_nonneg_right hchain (le_of_lt hv0)
  have hcoef_nn : 0 ≤ 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by positivity
  calc ((minLeafSize f : ℝ) - 8) * v
      ≤ 1448 * (m : ℝ) ^ 2 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (r : ℝ)) * v := hmulv
    _ = 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) * (((q0 * q1 : ℚ) : ℝ) * v) := by ring
    _ ≤ 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hqv_prod hcoef_nn
    _ = 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := mul_one _

/-- **`Remark 4.9` + `Theorem 7.1` Supremum Bridge:** Passes `v → advS g` cleanly inside `ℝ`. -/
theorem fmt21_krw_sup_bound {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g ≤ 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by
  intro s r
  let C : ℝ := 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ))
  have hC0 : 0 ≤ C := by positivity
  have hadv1 : 1 ≤ advS g := one_le_advS_of_nonConstant hg
  by_cases hA : (minLeafSize f : ℝ) - 8 ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hA (le_trans (by norm_num) hadv1)) hC0
  · have hApos : 0 < (minLeafSize f : ℝ) - 8 := lt_of_not_ge hA
    have hupper : ∀ v ∈ { w : ℝ | ∃ (D : FinDist (Assignment k × Assignment k)) (qA qB : ℚ),
        IsAdvWitness g D qA qB ∧ w = ((1 / (qA * qB) : ℚ) : ℝ) },
        v ≤ C / ((minLeafSize f : ℝ) - 8) := by
      rintro v ⟨D, qA, qB, hw, rfl⟩
      have hv_pos : 0 < ((1 / (qA * qB) : ℚ) : ℝ) := by
        have : (0 : ℚ) < 1 / (qA * qB) := div_pos one_pos (mul_pos hw.1 hw.2.1)
        exact_mod_cast this
      by_cases hlt : ((1 / (qA * qB) : ℚ) : ℝ) < advS g
      · have hraw := fmt21_krw_raw_bound hm hk f g hf2 hg hv_pos hlt
        rw [le_div_iff₀ hApos, mul_comm]
        exact hraw
      · have heq : ((1 / (qA * qB) : ℚ) : ℝ) = advS g :=
          le_antisymm (le_csSup (advS_bddAbove g) ⟨D, qA, qB, hw, rfl⟩) (le_of_not_gt hlt)
        by_contra hbad
        rw [not_le, div_lt_iff₀ hApos] at hbad
        let δ : ℝ := ((1 / (qA * qB) : ℚ) : ℝ) * ((minLeafSize f : ℝ) - 8) - C
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) * ((minLeafSize f : ℝ) - 8) * advS g / δ + 1)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by
          have : 0 < (C + 1) * ((minLeafSize f : ℝ) - 8) * advS g / δ := by positivity
          linarith
        let vN : ℝ := advS g * (1 - 1 / ((N : ℝ) + 1))
        have hvN_pos : 0 < vN := by
          dsimp only [vN]
          apply mul_pos (by linarith)
          rw [sub_pos, div_lt_one (by linarith)]
          linarith
        have hvN_lt : vN < advS g := by
          dsimp only [vN]
          have : 0 < advS g / ((N : ℝ) + 1) := div_pos (by linarith) (by linarith)
          linarith [show advS g * (1 - 1 / ((N : ℝ) + 1)) = advS g - advS g / ((N : ℝ) + 1) by ring]
        have hrawN := fmt21_krw_raw_bound hm hk f g hf2 hg hvN_pos hvN_lt
        have hscale : C < vN * ((minLeafSize f : ℝ) - 8) := by
          dsimp only [vN]
          have hgoal : C * ((N : ℝ) + 1) < advS g * (N : ℝ) * ((minLeafSize f : ℝ) - 8) := by
            have hstep1 : (C + 1) * ((minLeafSize f : ℝ) - 8) * advS g < δ * (N : ℝ) := by
              have hb : (C + 1) * ((minLeafSize f : ℝ) - 8) * advS g / δ < (N : ℝ) := by linarith
              have h1 := mul_lt_mul_of_pos_right hb hδ
              rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at h1
              linarith
            have hpos_rhs : 0 ≤ ((minLeafSize f : ℝ) - 8) * advS g := by positivity
            have hstep2 : (advS g * ((minLeafSize f : ℝ) - 8) - C) * (N : ℝ) = δ * (N : ℝ) := by
              dsimp only [δ]; rw [← heq]
            nlinarith
          have hdiv := (lt_div_iff₀ (show (0 : ℝ) < (N : ℝ) + 1 by linarith)).mpr hgoal
          have heqv : advS g * (1 - 1 / ((N : ℝ) + 1)) * ((minLeafSize f : ℝ) - 8) =
              advS g * (N : ℝ) * ((minLeafSize f : ℝ) - 8) / ((N : ℝ) + 1) := by
            field_simp; ring
          rwa [heqv]
        have hrawN' : vN * ((minLeafSize f : ℝ) - 8) ≤ C := by
          rw [mul_comm]; exact hrawN
        linarith
    have hne_s : { w : ℝ | ∃ (D : FinDist (Assignment k × Assignment k)) (qA qB : ℚ),
        IsAdvWitness g D qA qB ∧ w = ((1 / (qA * qB) : ℚ) : ℝ) }.Nonempty := by
      obtain ⟨D, qA, qB, hw, _⟩ := exists_advWitness_of_nonConstant hg
      exact ⟨_, D, qA, qB, hw, rfl⟩
    have hsup := csSup_le hne_s hupper
    rw [le_div_iff₀ hApos] at hsup
    change advS g * ((minLeafSize f : ℝ) - 8) ≤ C at hsup
    linarith

/-- Real-power weakening helper for `Theorem 7.1` / `7.6`: converts `m²` (`Remark 4.9`) to `m⁴`
(`Theorem 7.1` `[FMT21-E5]`) and splits `s^{1 + 9 / r}` cleanly when `m ≥ 1`. -/
theorem fmt21_rpow_split_le {m s : Nat} (hm : 1 ≤ m) (hs : 2 ≤ s) (r : Nat) :
    (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) ≤
      (m : ℝ) ^ 4 * ((s : ℝ) * (s : ℝ) ^ (9 / (r : ℝ))) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm21 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm24 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
    calc (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * 1 := by ring
      _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hm21 (sq_nonneg _)
      _ = (m : ℝ) ^ 4 := by ring
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hpow : (s : ℝ) ^ (1 + 9 / (r : ℝ)) = (s : ℝ) * (s : ℝ) ^ (9 / (r : ℝ)) := by
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hm24 (by positivity)

/-- **Analytic `Theorem 7.1` (`m⁴`) Lower-Bound Division Form:** Rearranges
`((minLeafSize f : ℝ) - 8) * advS g ≤ 1448 * m⁴ * s * s^{9/r}` into an explicit lower bound on `s`. -/
theorem fmt21_krw_thm7_1_m4 {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g / (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (r : ℝ))) ≤
      (s : ℝ) := by
  intro s r
  have hs2 : 2 ≤ s := le_trans hf2 (minLeafSize_le_blockComp hk f g hg)
  have hsup := fmt21_krw_sup_bound hm hk f g hf2 hg
  have hsplit := fmt21_rpow_split_le hm hs2 r
  have hle : ((minLeafSize f : ℝ) - 8) * advS g ≤
      (s : ℝ) * (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (r : ℝ))) := by
    have hsup' : ((minLeafSize f : ℝ) - 8) * advS g ≤
        1448 * ((m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ))) := by
      dsimp only at hsup
      linarith
    have h1 := le_trans hsup' (mul_le_mul_of_nonneg_left hsplit (by norm_num))
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < 1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (r : ℝ)) := by positivity
  exact (div_le_iff₀ hden_pos).mpr hle

/-- **Analytic `Remark 4.9` (`m²`) Lower-Bound Division Form.** -/
theorem fmt21_krw_thm7_1_m2 {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g / (1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (9 / (r : ℝ))) ≤
      (s : ℝ) := by
  intro s r
  have hs2 : 2 ≤ s := le_trans hf2 (minLeafSize_le_blockComp hk f g hg)
  have hsup := fmt21_krw_sup_bound hm hk f g hf2 hg
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hpow : (s : ℝ) ^ (1 + 9 / (r : ℝ)) = (s : ℝ) * (s : ℝ) ^ (9 / (r : ℝ)) := by
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  dsimp only at hsup
  rw [hpow] at hsup
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (9 / (r : ℝ)) := by positivity
  rw [div_le_iff₀ hden_pos]
  linarith

private theorem nat_sqrt_log2_pos {n : Nat} (hn : 2 ≤ n) : 1 ≤ Nat.sqrt (Nat.log2 n) := by
  have hl : 1 ≤ Nat.log2 n := by
    rw [Nat.le_log2 (by omega)]
    exact hn
  exact Nat.le_sqrt.mpr (by simpa using hl)

private theorem nat_sqrt_log2_mono {a b : Nat} (h : a ≤ b) :
    Nat.sqrt (Nat.log2 a) ≤ Nat.sqrt (Nat.log2 b) := by
  apply Nat.sqrt_le_sqrt
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hb0 : b ≠ 0 := by omega
    rw [Nat.le_log2 hb0]
    exact le_trans ((Nat.le_log2 ha0).mp le_rfl) h

/-- **`Corollary 7.2` Real-Exponent Algebra Bridge:** Combines `s ≤ Lf * Lg`, `Lf, Lg ≤ s`,
and a sublinear-exponent adversary lower bound on `g` to eliminate `log s` overhead. -/
theorem fmt21_rpow_cor7_2_bridge {C : ℝ} (hC : 0 < C) {Lf Lg s : Nat} {advVal cg : ℝ}
    (hf : 2 ≤ Lf) (hg : 2 ≤ Lg) (hfs : Lf ≤ s) (hgs : Lg ≤ s) (hs_mul : s ≤ Lf * Lg)
    (hadv : (Lg : ℝ) ^ (1 - cg / (Nat.sqrt (Nat.log2 Lg) : ℝ)) ≤ advVal)
    (hraw : ((Lf : ℝ) - 8) * advVal ≤
      C * (s : ℝ) ^ (1 + 9 / (Nat.sqrt (Nat.log2 s) : ℝ))) :
    ((Lf : ℝ) - 8) * (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) ≤
      C * (s : ℝ) * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) := by
  set rf := Nat.sqrt (Nat.log2 Lf)
  set rg := Nat.sqrt (Nat.log2 Lg)
  set rs := Nat.sqrt (Nat.log2 s)
  have hrf_pos : 1 ≤ rf := nat_sqrt_log2_pos hf
  have hrg_pos : 1 ≤ rg := nat_sqrt_log2_pos hg
  have hrs_pos : 1 ≤ rs := nat_sqrt_log2_pos (le_trans hf hfs)
  have hrfs : rf ≤ rs := nat_sqrt_log2_mono hfs
  have hrgs : rg ≤ rs := nat_sqrt_log2_mono hgs
  have hf_ge1 : (1 : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast (by omega : 1 ≤ Lf)
  have hg_ge1 : (1 : ℝ) ≤ (Lg : ℝ) := by exact_mod_cast (by omega : 1 ≤ Lg)
  have hf_pos : (0 : ℝ) < (Lf : ℝ) := by linarith
  have hg_pos : (0 : ℝ) < (Lg : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hrf_pos_r : (0 : ℝ) < (rf : ℝ) := by exact_mod_cast hrf_pos
  have hrg_pos_r : (0 : ℝ) < (rg : ℝ) := by exact_mod_cast hrg_pos
  have hrs_pos_r : (0 : ℝ) < (rs : ℝ) := by exact_mod_cast hrs_pos
  have hexp_f : 9 / (rs : ℝ) ≤ 9 / (rf : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hrf_pos_r (by exact_mod_cast hrfs)
  have hexp_g : 9 / (rs : ℝ) ≤ 9 / (rg : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hrg_pos_r (by exact_mod_cast hrgs)
  have hs_mul_r : (s : ℝ) ≤ (Lf : ℝ) * (Lg : ℝ) := by exact_mod_cast hs_mul
  have hs_pow : (s : ℝ) ^ (1 + 9 / (rs : ℝ)) ≤
      (s : ℝ) * ((Lf : ℝ) ^ (9 / (rf : ℝ)) * (Lg : ℝ) ^ (9 / (rg : ℝ))) := by
    rw [Real.rpow_add hs_pos, Real.rpow_one]
    have h9 : (s : ℝ) ^ (9 / (rs : ℝ)) ≤ ((Lf : ℝ) * (Lg : ℝ)) ^ (9 / (rs : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hs_pos) hs_mul_r (by positivity)
    rw [Real.mul_rpow (le_of_lt hf_pos) (le_of_lt hg_pos)] at h9
    have hf_r : (Lf : ℝ) ^ (9 / (rs : ℝ)) ≤ (Lf : ℝ) ^ (9 / (rf : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hf_ge1 hexp_f
    have hg_r : (Lg : ℝ) ^ (9 / (rs : ℝ)) ≤ (Lg : ℝ) ^ (9 / (rg : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hg_ge1 hexp_g
    exact mul_le_mul_of_nonneg_left (le_trans h9 (mul_le_mul hf_r hg_r (by positivity) (by positivity)))
      (le_of_lt hs_pos)
  have hmain : ((Lf : ℝ) - 8) * (Lg : ℝ) ^ (1 - cg / (rg : ℝ)) ≤
      C * (s : ℝ) * (Lf : ℝ) ^ (9 / (rf : ℝ)) * (Lg : ℝ) ^ (9 / (rg : ℝ)) := by
    by_cases hLf8 : (Lf : ℝ) - 8 ≤ 0
    · have hL : ((Lf : ℝ) - 8) * (Lg : ℝ) ^ (1 - cg / (rg : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hLf8 (by positivity)
      exact le_trans hL (by positivity)
    · have hLf8_pos : 0 ≤ (Lf : ℝ) - 8 := le_of_not_ge hLf8
      calc ((Lf : ℝ) - 8) * (Lg : ℝ) ^ (1 - cg / (rg : ℝ))
          ≤ ((Lf : ℝ) - 8) * advVal := mul_le_mul_of_nonneg_left hadv hLf8_pos
        _ ≤ C * (s : ℝ) ^ (1 + 9 / (rs : ℝ)) := hraw
        _ ≤ C * ((s : ℝ) * ((Lf : ℝ) ^ (9 / (rf : ℝ)) * (Lg : ℝ) ^ (9 / (rg : ℝ)))) :=
            mul_le_mul_of_nonneg_left hs_pow (le_of_lt hC)
        _ = C * (s : ℝ) * (Lf : ℝ) ^ (9 / (rf : ℝ)) * (Lg : ℝ) ^ (9 / (rg : ℝ)) := by ring
  have hg_pow_pos : 0 < (Lg : ℝ) ^ (9 / (rg : ℝ)) := Real.rpow_pos_of_pos hg_pos _
  have hsub_id : (Lg : ℝ) ^ (1 - (cg + 9) / (rg : ℝ)) * (Lg : ℝ) ^ (9 / (rg : ℝ)) =
      (Lg : ℝ) ^ (1 - cg / (rg : ℝ)) := by
    rw [← Real.rpow_add hg_pos]
    congr 1
    ring
  have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hg_pow_pos)
  have hrhs : C * (s : ℝ) * (Lf : ℝ) ^ (9 / (rf : ℝ)) * (Lg : ℝ) ^ (9 / (rg : ℝ)) /
      (Lg : ℝ) ^ (9 / (rg : ℝ)) = C * (s : ℝ) * (Lf : ℝ) ^ (9 / (rf : ℝ)) := by
    field_simp
  have hlhs : ((Lf : ℝ) - 8) * (Lg : ℝ) ^ (1 - cg / (rg : ℝ)) / (Lg : ℝ) ^ (9 / (rg : ℝ)) =
      ((Lf : ℝ) - 8) * (Lg : ℝ) ^ (1 - (cg + 9) / (rg : ℝ)) := by
    rw [← hsub_id]; field_simp
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- **`Corollary 7.2` Sharp Division Form (`16 ≤ Lf`):** Directly yields
`(Lf^{1 - 9/√(log Lf)} * Lg^{1 - (cg+9)/√(log Lg)}) / (2 * C) ≤ s`. -/
theorem fmt21_rpow_cor7_2_sharp {C : ℝ} (hC : 0 < C) {Lf Lg s : Nat} {advVal cg : ℝ}
    (hf16 : 16 ≤ Lf) (hg : 2 ≤ Lg) (hfs : Lf ≤ s) (hgs : Lg ≤ s) (hs_mul : s ≤ Lf * Lg)
    (hadv : (Lg : ℝ) ^ (1 - cg / (Nat.sqrt (Nat.log2 Lg) : ℝ)) ≤ advVal)
    (hraw : ((Lf : ℝ) - 8) * advVal ≤
      C * (s : ℝ) ^ (1 + 9 / (Nat.sqrt (Nat.log2 s) : ℝ))) :
    (Lf : ℝ) ^ (1 - 9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) *
      (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) / (2 * C) ≤ (s : ℝ) := by
  have hf2 : 2 ≤ Lf := by omega
  have hbr := fmt21_rpow_cor7_2_bridge hC hf2 hg hfs hgs hs_mul hadv hraw
  have hf_ge16 : (16 : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast hf16
  have hf_half : (Lf : ℝ) / 2 ≤ (Lf : ℝ) - 8 := by linarith
  have hmul_half : ((Lf : ℝ) / 2) *
      (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) ≤
      C * (s : ℝ) * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_right hf_half (by positivity)) hbr
  have hf_pos : (0 : ℝ) < (Lf : ℝ) := by linarith
  have hfp_pos : 0 < (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) :=
    Real.rpow_pos_of_pos hf_pos _
  have hdiv_lf : (Lf : ℝ) / (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) =
      (Lf : ℝ) ^ (1 - 9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) := by
    have h1 : (Lf : ℝ) = (Lf : ℝ) ^ (1 : ℝ) := (Real.rpow_one (Lf : ℝ)).symm
    conv_lhs => lhs; rw [h1]
    rw [← Real.rpow_sub hf_pos]
  have hden_pos : 0 < 2 * C * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) := by positivity
  have hdiv := div_le_div_of_nonneg_right hmul_half (le_of_lt hden_pos)
  have hrhs : C * (s : ℝ) * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) /
      (2 * C * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ))) = (s : ℝ) / 2 := by
    field_simp [ne_of_gt hC, ne_of_gt hfp_pos]
  have hlhs : (Lf : ℝ) / 2 * (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) /
      (2 * C * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ))) =
      ((Lf : ℝ) ^ (1 - 9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) *
        (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) / (2 * C)) / 2 := by
    calc (Lf : ℝ) / 2 * (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) /
          (2 * C * (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)))
        = ((Lf : ℝ) / (Lf : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) *
            (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ))) / (2 * C) / 2 := by ring
      _ = ((Lf : ℝ) ^ (1 - 9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) *
            (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) / (2 * C)) / 2 := by
            rw [hdiv_lf]
  rw [hlhs, hrhs] at hdiv
  linarith

private theorem nat_sixteen_le_div (k : Nat) (hk10 : 10 ≤ k) :
    16 ≤ 2 ^ k / (2 * k + 8) := by
  suffices h : 16 * (2 * k + 8) ≤ 2 ^ k from (Nat.le_div_iff_mul_le (by omega)).mpr h
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk9 : k = 9
      · subst hk9; norm_num
      · have ih' := ih (by omega)
        rw [pow_succ']
        nlinarith

/-- **`Theorem 7.6` Explicit Near-Cubic Lower Bound Bridge:** Derives
`N^{3 - 27 / √(k / 2)} ≤ 1482752 * k^8 * s_comp` from the block-composition shrinkage bound. -/
theorem fmt21_thm7_6_explicit_rpow_lb {k Lf s_comp : Nat} {advVal : ℝ}
    (hk10 : 10 ≤ k) (hLf : 2 ^ k / (2 * k + 8) ≤ Lf)
    (hs2 : 2 ≤ s_comp) (hs_mul : s_comp ≤ ((k + 1) * 2 ^ k) ^ 3)
    (hlog : k / 2 ≤ Nat.log2 s_comp)
    (hadv : ((2 ^ (2 * k) : Nat) : ℝ) / (8 * (k : ℝ) ^ 2) ≤ advVal)
    (hraw : ((Lf : ℝ) - 8) * advVal ≤
      1448 * (k : ℝ) ^ 2 * (s_comp : ℝ) ^ (1 + 9 / (Nat.sqrt (Nat.log2 s_comp) : ℝ))) :
    (((k + 1) * 2 ^ k : Nat) : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ)) ≤
      1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) := by
  let N : Nat := (k + 1) * 2 ^ k
  have hk_pos : 0 < k := by omega
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hLf16 : 16 ≤ Lf := le_trans (nat_sixteen_le_div k hk10) hLf
  have h2k_nat : 2 ^ k ≤ 8 * k * Lf := by
    have hlt := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * k + 8)
    have h1 : 2 ^ k / (2 * k + 8) + 1 ≤ 2 * Lf := by omega
    have h2 : 2 ^ k ≤ (2 * k + 8) * (2 * Lf) := le_trans (le_of_lt hlt) (Nat.mul_le_mul_left _ h1)
    have h3 : (2 * k + 8) * 2 ≤ 8 * k := by omega
    calc 2 ^ k ≤ (2 * k + 8) * (2 * Lf) := h2
      _ = ((2 * k + 8) * 2) * Lf := by ring
      _ ≤ (8 * k) * Lf := Nat.mul_le_mul_right _ h3
  have hLf_lb : ((2 ^ k : Nat) : ℝ) / (16 * (k : ℝ)) ≤ (Lf : ℝ) - 8 := by
    have h16_r : (16 : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast hLf16
    have h2k_r : ((2 ^ k : Nat) : ℝ) ≤ 8 * (k : ℝ) * (Lf : ℝ) := by exact_mod_cast h2k_nat
    have hdiv : ((2 ^ k : Nat) : ℝ) / (8 * (k : ℝ)) ≤ (Lf : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhalf : ((2 ^ k : Nat) : ℝ) / (16 * (k : ℝ)) =
        (((2 ^ k : Nat) : ℝ) / (8 * (k : ℝ))) / 2 := by ring
    linarith
  have h2k2_nn : 0 ≤ ((2 ^ (2 * k) : Nat) : ℝ) / (8 * (k : ℝ) ^ 2) := by positivity
  have hLf_nn : 0 ≤ (Lf : ℝ) - 8 := by
    have : (16 : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast hLf16
    linarith
  have hprod_lb : ((2 ^ (3 * k) : Nat) : ℝ) / (128 * (k : ℝ) ^ 3) ≤
      ((Lf : ℝ) - 8) * advVal := by
    calc ((2 ^ (3 * k) : Nat) : ℝ) / (128 * (k : ℝ) ^ 3)
        = (((2 ^ k : Nat) : ℝ) / (16 * (k : ℝ))) *
            (((2 ^ (2 * k) : Nat) : ℝ) / (8 * (k : ℝ) ^ 2)) := by
          push_cast
          have hpow : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) := by
            rw [← pow_add, show k + 2 * k = 3 * k by omega]
          rw [hpow]; ring
      _ ≤ ((Lf : ℝ) - 8) * (((2 ^ (2 * k) : Nat) : ℝ) / (8 * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hLf_lb h2k2_nn
      _ ≤ ((Lf : ℝ) - 8) * advVal := mul_le_mul_of_nonneg_left hadv hLf_nn
  have hN_le : N ^ 3 ≤ 8 * k ^ 3 * 2 ^ (3 * k) := by
    have hk1 : k + 1 ≤ 2 * k := by omega
    calc N ^ 3 = ((k + 1) * 2 ^ k) ^ 3 := rfl
      _ ≤ (2 * k * 2 ^ k) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk1) 3
      _ = 8 * k ^ 3 * 2 ^ (3 * k) := by rw [mul_pow, ← pow_mul]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) (pow_pos (by norm_num) k)
    exact_mod_cast this
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := Nat.mul_pos (by omega) (pow_pos (by norm_num) k)
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < (s_comp : ℝ) := by exact_mod_cast (by omega : 0 < s_comp)
  have hrk : Nat.sqrt (k / 2) ≤ Nat.sqrt (Nat.log2 s_comp) := Nat.sqrt_le_sqrt hlog
  have hrk_pos : 1 ≤ Nat.sqrt (k / 2) := Nat.le_sqrt.mpr (by omega)
  have hrs_pos : 1 ≤ Nat.sqrt (Nat.log2 s_comp) := le_trans hrk_pos hrk
  have hrk_r : (0 : ℝ) < (Nat.sqrt (k / 2) : ℝ) := by exact_mod_cast hrk_pos
  have hrs_r : (0 : ℝ) < (Nat.sqrt (Nat.log2 s_comp) : ℝ) := by exact_mod_cast hrs_pos
  have hs_rpow : (s_comp : ℝ) ^ (1 + 9 / (Nat.sqrt (Nat.log2 s_comp) : ℝ)) ≤
      (s_comp : ℝ) * (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) := by
    rw [Real.rpow_add hs_pos, Real.rpow_one]
    have hmul_r : (s_comp : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast hs_mul
    have h1 : (s_comp : ℝ) ^ (9 / (Nat.sqrt (Nat.log2 s_comp) : ℝ)) ≤
        ((N : ℝ) ^ 3) ^ (9 / (Nat.sqrt (Nat.log2 s_comp) : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hs_pos) hmul_r (by positivity)
    have h2 : ((N : ℝ) ^ 3) ^ (9 / (Nat.sqrt (Nat.log2 s_comp) : ℝ)) =
        (N : ℝ) ^ (27 / (Nat.sqrt (Nat.log2 s_comp) : ℝ)) := by
      rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul (le_of_lt hN_pos)]
      congr 1; ring
    have hexp : 27 / (Nat.sqrt (Nat.log2 s_comp) : ℝ) ≤ 27 / (Nat.sqrt (k / 2) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hrk_r (by exact_mod_cast hrk)
    have h3 : (N : ℝ) ^ (27 / (Nat.sqrt (Nat.log2 s_comp) : ℝ)) ≤
        (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
    exact mul_le_mul_of_nonneg_left (le_trans h1 (le_trans (le_of_eq h2) h3)) (le_of_lt hs_pos)
  have h2k3_ub : ((2 ^ (3 * k) : Nat) : ℝ) ≤
      185344 * (k : ℝ) ^ 5 * (s_comp : ℝ) * (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) := by
    have hch := le_trans hprod_lb (le_trans hraw
      (mul_le_mul_of_nonneg_left hs_rpow (by positivity)))
    have hmul := mul_le_mul_of_nonneg_right hch (by positivity : 0 ≤ 128 * (k : ℝ) ^ 3)
    have hden_ne : 128 * (k : ℝ) ^ 3 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hden_ne] at hmul
    linarith
  have hN3_ub : (N : ℝ) ^ 3 ≤
      1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) * (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) := by
    have hN3_r : (N : ℝ) ^ 3 ≤ 8 * (k : ℝ) ^ 3 * ((2 ^ (3 * k) : Nat) : ℝ) := by
      exact_mod_cast hN_le
    calc (N : ℝ) ^ 3 ≤ 8 * (k : ℝ) ^ 3 * ((2 ^ (3 * k) : Nat) : ℝ) := hN3_r
      _ ≤ 8 * (k : ℝ) ^ 3 *
            (185344 * (k : ℝ) ^ 5 * (s_comp : ℝ) * (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2k3_ub (by positivity)
      _ = 1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) * (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) := by
          ring
  have hNp_pos : 0 < (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hdiv := div_le_div_of_nonneg_right hN3_ub (le_of_lt hNp_pos)
  have hlhs : (N : ℝ) ^ 3 / (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) =
      (N : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_sub hN_pos]
    norm_num
  have hrhs : 1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) * (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) /
      (N : ℝ) ^ (27 / (Nat.sqrt (k / 2) : ℝ)) =
      1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) := by
    field_simp [ne_of_gt hNp_pos]
  rw [hlhs, hrhs] at hdiv
  simpa only [N] using hdiv

private theorem nat_two_mul_succ_pow10 (m : Nat) (hm : 30 ≤ m) :
    2 * (m + 1) ^ 10 ≤ 3 * m ^ 10 := by
  have hlin : 30 * (m + 1) ≤ 31 * m := by omega
  have hpow : 30 ^ 10 * (m + 1) ^ 10 ≤ 31 ^ 10 * m ^ 10 := by
    calc 30 ^ 10 * (m + 1) ^ 10 = (30 * (m + 1)) ^ 10 := (mul_pow 30 (m + 1) 10).symm
      _ ≤ (31 * m) ^ 10 := Nat.pow_le_pow_left hlin 10
      _ = 31 ^ 10 * m ^ 10 := mul_pow 31 m 10
  have hnum : 2 * 31 ^ 10 ≤ 3 * 30 ^ 10 := by norm_num
  have hcomb : 30 ^ 10 * (2 * (m + 1) ^ 10) ≤ 30 ^ 10 * (3 * m ^ 10) := by
    calc 30 ^ 10 * (2 * (m + 1) ^ 10)
        = 2 * (30 ^ 10 * (m + 1) ^ 10) := by ring
      _ ≤ 2 * (31 ^ 10 * m ^ 10) := Nat.mul_le_mul_left 2 hpow
      _ = (2 * 31 ^ 10) * m ^ 10 := by ring
      _ ≤ (3 * 30 ^ 10) * m ^ 10 := Nat.mul_le_mul_right _ hnum
      _ = 30 ^ 10 * (3 * m ^ 10) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by norm_num)

private theorem nat_pow10_shift (t : Nat) :
    2 ^ t * (30 + t) ^ 10 ≤ 3 ^ t * 30 ^ 10 := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep := nat_two_mul_succ_pow10 (30 + t) (by omega)
      calc 2 ^ (t + 1) * (30 + (t + 1)) ^ 10
          = 2 ^ t * (2 * (30 + t + 1) ^ 10) := by rw [pow_succ]; ring
        _ ≤ 2 ^ t * (3 * (30 + t) ^ 10) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (2 ^ t * (30 + t) ^ 10) := by ring
        _ ≤ 3 * (3 ^ t * 30 ^ 10) := Nat.mul_le_mul_left _ ih
        _ = 3 ^ (t + 1) * 30 ^ 10 := by rw [pow_succ]; ring

private theorem nat_four_beats_three (s : Nat) :
    2 ^ s * 3 ^ (3 * s) ≤ 4 ^ (3 * s) := by
  induction s with
  | zero => simp
  | succ s ih =>
      have h3 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by norm_num
      have hexp3 : 3 * (s + 1) = 3 * s + 3 := by omega
      calc 2 ^ (s + 1) * 3 ^ (3 * (s + 1))
          = (2 ^ s * 2) * (3 ^ (3 * s) * 3 ^ 3) := by
              rw [pow_succ, hexp3, pow_add]
        _ = (2 ^ s * 3 ^ (3 * s)) * (2 * 3 ^ 3) := by ring
        _ ≤ 4 ^ (3 * s) * 4 ^ 3 := Nat.mul_le_mul ih h3
        _ = 4 ^ (3 * (s + 1)) := by rw [← pow_add, ← hexp3]

private theorem nat_exists_two_pow_ge_mul_pow10 (A M0 : Nat) :
    ∃ M : Nat, M0 ≤ M ∧ A * M ^ 10 ≤ 2 ^ M := by
  let s : Nat := M0 + A * 30 ^ 10
  let M : Nat := 30 + 3 * s
  refine ⟨M, by omega, ?_⟩
  have h1 : A * 30 ^ 10 ≤ 2 ^ s := by
    have hlt : s < 2 ^ s := Nat.lt_pow_self (by norm_num : 1 < 2)
    omega
  have h2 : 2 ^ (3 * s) * (A * M ^ 10) ≤ 2 ^ (3 * s) * 2 ^ M := by
    calc 2 ^ (3 * s) * (A * M ^ 10)
        = A * (2 ^ (3 * s) * (30 + 3 * s) ^ 10) := by ring
      _ ≤ A * (3 ^ (3 * s) * 30 ^ 10) := Nat.mul_le_mul_left _ (nat_pow10_shift (3 * s))
      _ = (A * 30 ^ 10) * 3 ^ (3 * s) := by ring
      _ ≤ 2 ^ s * 3 ^ (3 * s) := Nat.mul_le_mul_right _ h1
      _ ≤ 4 ^ (3 * s) := nat_four_beats_three s
      _ = 2 ^ (3 * s) * 2 ^ (3 * s) := by
          rw [show (4 : Nat) = 2 * 2 by norm_num, mul_pow]
      _ ≤ 2 ^ (3 * s) * 2 ^ (30 + 3 * s) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by norm_num) _)

/-- **`Theorem 7.6` Asymptotic Transfer Bridge:** Converts the explicit
`N^{3 - 27 / √(k / 2)} ≤ 1482752 * k^8 * s_comp` bound into `C_lb * N^{3 - ε} ≤ s_comp`
for every `ε > 0` and constant `C_lb : ℝ`. -/
theorem fmt21_thm7_6_beats_subcubic {ε C_lb : ℝ} (hε : 0 < ε) :
    ∃ k : Nat, 10 ≤ k ∧
      ∀ s_comp : Nat,
        (((k + 1) * 2 ^ k : Nat) : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ)) ≤
          1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) →
        C_lb * (((k + 1) * 2 ^ k : Nat) : ℝ) ^ (3 - ε) ≤ (s_comp : ℝ) := by
  obtain ⟨q0, hq0⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
  let q : Nat := q0 + 1
  have hq_pos : 0 < q := by omega
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_lt : (1 : ℝ) / (q : ℝ) < ε / 2 := by
    simpa [q, Nat.cast_add, Nat.cast_one] using hq0
  let M0 : Nat := max 10 (2 * (27 * q) ^ 2 + 2)
  let Cpos : ℝ := max C_lb 0
  let A : Nat := Nat.ceil (Cpos * 1482752 * (q : ℝ) ^ 8) + 1
  obtain ⟨M, hM0, hMA⟩ := nat_exists_two_pow_ge_mul_pow10 A M0
  let k : Nat := q * M
  have hk10 : 10 ≤ k := by
    have hM10 : 10 ≤ M := le_trans (le_max_left _ _) hM0
    exact le_trans hM10 (Nat.le_mul_of_pos_left M hq_pos)
  refine ⟨k, hk10, fun s_comp hlb => ?_⟩
  let N : Nat := (k + 1) * 2 ^ k
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) (pow_pos (by norm_num) k)
    exact_mod_cast this
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := Nat.mul_pos (by omega) (pow_pos (by norm_num) k)
    exact_mod_cast this
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr_ge : 27 * q ≤ Nat.sqrt (k / 2) := by
    rw [Nat.le_sqrt]
    have hM_sq : 2 * (27 * q) ^ 2 + 2 ≤ M := le_trans (le_max_right _ _) hM0
    have hq_le : 2 * (27 * q) ^ 2 + 2 ≤ k := le_trans hM_sq (Nat.le_mul_of_pos_left M hq_pos)
    have hsq_eq : 27 * q * (27 * q) = (27 * q) ^ 2 := (sq (27 * q)).symm
    rw [hsq_eq]
    omega
  have hr_pos : 1 ≤ Nat.sqrt (k / 2) := le_trans (by omega) hr_ge
  have hr_r : (0 : ℝ) < (Nat.sqrt (k / 2) : ℝ) := by exact_mod_cast hr_pos
  have h27_le : 27 / (Nat.sqrt (k / 2) : ℝ) ≤ 1 / (q : ℝ) := by
    rw [div_le_div_iff₀ hr_r hq_r]
    have : ((27 * q : Nat) : ℝ) ≤ (Nat.sqrt (k / 2) : ℝ) := by exact_mod_cast hr_ge
    push_cast at this
    linarith
  have hexp_gap : 1 / (q : ℝ) ≤ ε - 27 / (Nat.sqrt (k / 2) : ℝ) := by linarith
  have hN_pow_gap : (2 : ℝ) ^ M ≤ (N : ℝ) ^ (ε - 27 / (Nat.sqrt (k / 2) : ℝ)) := by
    have h1 : ((2 ^ k : Nat) : ℝ) ≤ (N : ℝ) := by
      have hn : 2 ^ k ≤ N := Nat.le_mul_of_pos_left (2 ^ k) (by omega)
      exact_mod_cast hn
    have h2 : (2 : ℝ) ^ M = ((2 ^ k : Nat) : ℝ) ^ (1 / (q : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) M,
        show ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      congr 1
      have hkq : (k : ℝ) = (q : ℝ) * (M : ℝ) := by exact_mod_cast (rfl : k = q * M)
      rw [hkq]
      field_simp [ne_of_gt hq_r]
    have h3 : ((2 ^ k : Nat) : ℝ) ^ (1 / (q : ℝ)) ≤ (N : ℝ) ^ (1 / (q : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h4 : (N : ℝ) ^ (1 / (q : ℝ)) ≤ (N : ℝ) ^ (ε - 27 / (Nat.sqrt (k / 2) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_gap
    exact le_trans (le_of_eq h2) (le_trans h3 h4)
  have hC_dom : Cpos * 1482752 * (k : ℝ) ^ 8 ≤ (2 : ℝ) ^ M := by
    have hA_r : Cpos * 1482752 * (q : ℝ) ^ 8 ≤ (A : ℝ) := by
      have hceil := Nat.le_ceil (Cpos * 1482752 * (q : ℝ) ^ 8)
      have : (Nat.ceil (Cpos * 1482752 * (q : ℝ) ^ 8) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Cpos * 1482752 * (q : ℝ) ^ 8) ≤ A)
      linarith
    have hMA_r : (A : ℝ) * (M : ℝ) ^ 10 ≤ (2 : ℝ) ^ M := by exact_mod_cast hMA
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (le_trans (by omega : 1 ≤ 10) (le_trans (le_max_left _ _) hM0))
    have hM8 : (M : ℝ) ^ 8 ≤ (M : ℝ) ^ 10 := by
      have h10 : (M : ℝ) ^ 10 = (M : ℝ) ^ 8 * (M : ℝ) ^ 2 := by ring
      rw [h10]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    have hk_eq : (k : ℝ) ^ 8 = (q : ℝ) ^ 8 * (M : ℝ) ^ 8 := by
      have : (k : ℝ) = (q : ℝ) * (M : ℝ) := by exact_mod_cast (rfl : k = q * M)
      rw [this, mul_pow]
    calc Cpos * 1482752 * (k : ℝ) ^ 8
        = (Cpos * 1482752 * (q : ℝ) ^ 8) * (M : ℝ) ^ 8 := by rw [hk_eq]; ring
      _ ≤ (A : ℝ) * (M : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hA_r (by positivity)
      _ ≤ (A : ℝ) * (M : ℝ) ^ 10 := mul_le_mul_of_nonneg_left hM8 (by positivity)
      _ ≤ (2 : ℝ) ^ M := hMA_r
  have hcomb : C_lb * (N : ℝ) ^ (3 - ε) ≤
      (N : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ)) / (1482752 * (k : ℝ) ^ 8) := by
    have hden_pos : 0 < 1482752 * (k : ℝ) ^ 8 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hC_le : C_lb ≤ Cpos := le_max_left _ _
    have hN3e_nn : 0 ≤ (N : ℝ) ^ (3 - ε) := by positivity
    calc C_lb * (N : ℝ) ^ (3 - ε) * (1482752 * (k : ℝ) ^ 8)
        ≤ (Cpos * 1482752 * (k : ℝ) ^ 8) * (N : ℝ) ^ (3 - ε) := by
          have := mul_le_mul_of_nonneg_right hC_le (mul_nonneg hN3e_nn (le_of_lt hden_pos))
          linarith
      _ ≤ (2 : ℝ) ^ M * (N : ℝ) ^ (3 - ε) := mul_le_mul_of_nonneg_right hC_dom hN3e_nn
      _ ≤ (N : ℝ) ^ (ε - 27 / (Nat.sqrt (k / 2) : ℝ)) * (N : ℝ) ^ (3 - ε) :=
          mul_le_mul_of_nonneg_right hN_pow_gap hN3e_nn
      _ = (N : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ)) := by
          rw [← Real.rpow_add hN_pos]
          congr 1; ring
  have hlb' : (N : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ)) / (1482752 * (k : ℝ) ^ 8) ≤
      (s_comp : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact le_trans hcomb hlb'

/-- Any Boolean function with `2 ≤ minLeafSize f` is `NonConstant`. -/
theorem nonConstant_of_two_le_minLeafSize {n : Nat} {f : Assignment n → Bool}
    (hf2 : 2 ≤ minLeafSize f) : NonConstant f := by
  by_contra hnc
  have hconst : ∀ x y : Assignment n, f x = f y := by
    intro x y
    cases hx : f x <;> cases hy : f y
    · rfl
    · exact False.elim (hnc ⟨y, x, hy, hx⟩)
    · exact False.elim (hnc ⟨x, y, hx, hy⟩)
    · rfl
  let x₀ : Assignment n := fun _ => false
  have hle : minLeafSize f ≤ (DMFormula.const (f x₀)).leafSize :=
    minLeafSize_le_leafSize (fun x => hconst x₀ x)
  simp only [DMFormula.leafSize] at hle
  omega

/-- **`Theorem 7.1` Weakened `m⁴` Supremum Form (`[FMT21-E5]`):**
`((minLeafSize f : ℝ) - 8) * advS g ≤ 1448 * m⁴ * s^{1 + 9 / √(log₂ s)}`. -/
theorem fmt21_krw_sup_bound_m4 {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g ≤ 1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by
  intro s r
  have h2 := fmt21_krw_sup_bound hm hk f g hf2 hg
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm21 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm24 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by nlinarith
  have hs_nn : 0 ≤ 1448 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by positivity
  have h3 : 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) ≤
      1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by
    calc 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ))
        = (m : ℝ) ^ 2 * (1448 * (s : ℝ) ^ (1 + 9 / (r : ℝ))) := by ring
      _ ≤ (m : ℝ) ^ 4 * (1448 * (s : ℝ) ^ (1 + 9 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hm24 hs_nn
      _ = 1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) := by ring
  exact le_trans h2 h3

end KRWShrinkageBridges

/-! ## Section 5: Multi-Valued Surjectivity `KhrH∞(Surj)` Witness (`Lemma 7.7`, `§7.2`) -/

section SurjKhrHInfWitness

/-- Multi-valued surjectivity function `Surj_{3s+1} : (Fin (3*s+1) → Fin (2*s+1)) → Bool`
(`TR20-180 §7.2`, `[BM12]`): returns `true` iff every symbol in `Fin (2*s+1)` appears. -/
def surjAlpha (s : Nat) (x : Fin (3 * s + 1) → Fin (2 * s + 1)) : Bool :=
  decide (∀ γ : Fin (2 * s + 1), ∃ j : Fin (3 * s + 1), x j = γ)

private def symCount (s : Nat) (x : Fin (3 * s + 1) → Fin (2 * s + 1))
    (γ : Fin (2 * s + 1)) : Nat :=
  ((Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => x j = γ)).card

private theorem sum_symCount (s : Nat) (x : Fin (3 * s + 1) → Fin (2 * s + 1)) :
    ∑ γ : Fin (2 * s + 1), symCount s x γ = 3 * s + 1 := by
  unfold symCount
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (3 * s + 1))))
    (t := (Finset.univ : Finset (Fin (2 * s + 1))))
    (f := x) (fun _ _ => Finset.mem_univ _)
  simpa using hpart.symm

private theorem symCount_pos_iff (s : Nat) (x : Fin (3 * s + 1) → Fin (2 * s + 1))
    (γ : Fin (2 * s + 1)) : 0 < symCount s x γ ↔ ∃ j : Fin (3 * s + 1), x j = γ := by
  unfold symCount
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem symCount_update_old {s : Nat} (x : Fin (3 * s + 1) → Fin (2 * s + 1))
    (i : Fin (3 * s + 1)) (γ' : Fin (2 * s + 1)) (hne : γ' ≠ x i) :
    symCount s (Function.update x i γ') (x i) + 1 = symCount s x (x i) := by
  unfold symCount
  have hmem : i ∈ (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => x j = x i) := by
    simp
  have hflt : (Finset.univ : Finset (Fin (3 * s + 1))).filter
      (fun j => Function.update x i γ' j = x i) =
      ((Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => x j = x i)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = i
    · subst hj; simp [hne]
    · simp [hj]
  rw [hflt]
  have hcard := Finset.card_erase_add_one hmem
  exact hcard

private theorem symCount_update_new {s : Nat} (x : Fin (3 * s + 1) → Fin (2 * s + 1))
    (i : Fin (3 * s + 1)) (γ' : Fin (2 * s + 1)) (hne : γ' ≠ x i) :
    symCount s (Function.update x i γ') γ' = symCount s x γ' + 1 := by
  unfold symCount
  have hnot : i ∉ (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => x j = γ') := by
    simp [hne.symm]
  have hflt : (Finset.univ : Finset (Fin (3 * s + 1))).filter
      (fun j => Function.update x i γ' j = γ') =
      insert i ((Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => x j = γ')) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hflt, Finset.card_insert_of_notMem hnot]

private theorem symCount_update_other {s : Nat} (x : Fin (3 * s + 1) → Fin (2 * s + 1))
    (i : Fin (3 * s + 1)) (γ' γ : Fin (2 * s + 1)) (h1 : γ ≠ x i) (h2 : γ ≠ γ') :
    symCount s (Function.update x i γ') γ = symCount s x γ := by
  unfold symCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = i
  · subst hj; simp [h1.symm, h2.symm]
  · simp [Function.update_of_ne hj]

private def isGoodPos (s : Nat) (a : Fin (3 * s + 1) → Fin (2 * s + 1)) : Prop :=
  ∀ γ : Fin (2 * s + 1), symCount s a γ = 1 ∨ symCount s a γ = 2

private def isGoodNeg (s : Nat) (b : Fin (3 * s + 1) → Fin (2 * s + 1)) : Prop :=
  (∃! γ₀ : Fin (2 * s + 1), symCount s b γ₀ = 0) ∧
  (∀ γ : Fin (2 * s + 1), symCount s b γ = 0 ∨ symCount s b γ = 1 ∨ symCount s b γ = 2)

private theorem isGoodPos_surj {s : Nat} {a : Fin (3 * s + 1) → Fin (2 * s + 1)}
    (ha : isGoodPos s a) : surjAlpha s a = true := by
  rw [surjAlpha, decide_eq_true_eq]
  intro γ
  rw [← symCount_pos_iff]
  rcases ha γ with h | h <;> omega

private theorem isGoodNeg_not_surj {s : Nat} {b : Fin (3 * s + 1) → Fin (2 * s + 1)}
    (hb : isGoodNeg s b) : surjAlpha s b = false := by
  obtain ⟨γ₀, h0, _⟩ := hb.1
  rw [surjAlpha, decide_eq_false_iff_not]
  intro hall
  have hpos := (symCount_pos_iff s b γ₀).mpr (hall γ₀)
  omega

private theorem isGoodPos_ones_card {s : Nat} {a : Fin (3 * s + 1) → Fin (2 * s + 1)}
    (ha : isGoodPos s a) :
    ((Finset.univ : Finset (Fin (2 * s + 1))).filter (fun γ => symCount s a γ = 1)).card = s + 1 := by
  have hpoint : ∀ γ : Fin (2 * s + 1),
      symCount s a γ + (if symCount s a γ = 1 then 1 else 0) = 2 := by
    intro γ
    rcases ha γ with h | h <;> simp [h]
  have hsum : ∑ γ : Fin (2 * s + 1),
      (symCount s a γ + (if symCount s a γ = 1 then 1 else 0)) = 2 * (2 * s + 1) := by
    calc ∑ γ : Fin (2 * s + 1), (symCount s a γ + (if symCount s a γ = 1 then 1 else 0))
        = ∑ _γ : Fin (2 * s + 1), 2 := Finset.sum_congr rfl (fun γ _ => hpoint γ)
      _ = 2 * (2 * s + 1) := by simp; ring
  rw [Finset.sum_add_distrib, sum_symCount] at hsum
  have hflt : (∑ γ : Fin (2 * s + 1), if symCount s a γ = 1 then 1 else 0) =
      ((Finset.univ : Finset (Fin (2 * s + 1))).filter (fun γ => symCount s a γ = 1)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  omega

private theorem isGoodNeg_twos_card {s : Nat} {b : Fin (3 * s + 1) → Fin (2 * s + 1)}
    (hb : isGoodNeg s b) :
    ((Finset.univ : Finset (Fin (2 * s + 1))).filter (fun γ => symCount s b γ = 2)).card = s + 1 := by
  obtain ⟨γ₀, h0, huniq⟩ := hb.1
  have hzero_set : (Finset.univ : Finset (Fin (2 * s + 1))).filter
      (fun γ => symCount s b γ = 0) = {γ₀} := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => huniq γ h, fun h => h ▸ h0⟩
  have hpoint : ∀ γ : Fin (2 * s + 1),
      symCount s b γ + (if symCount s b γ = 0 then 1 else 0) =
        1 + (if symCount s b γ = 2 then 1 else 0) := by
    intro γ
    rcases hb.2 γ with h | h | h <;> simp [h]
  have hsum : ∑ γ : Fin (2 * s + 1),
      (symCount s b γ + (if symCount s b γ = 0 then 1 else 0)) =
      ∑ γ : Fin (2 * s + 1), (1 + (if symCount s b γ = 2 then 1 else 0)) :=
    Finset.sum_congr rfl (fun γ _ => hpoint γ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_symCount] at hsum
  have hf0 : (∑ γ : Fin (2 * s + 1), if symCount s b γ = 0 then 1 else 0) = 1 := by
    rw [← Finset.sum_filter, hzero_set, Finset.sum_singleton]
  have hf2 : (∑ γ : Fin (2 * s + 1), if symCount s b γ = 2 then 1 else 0) =
      ((Finset.univ : Finset (Fin (2 * s + 1))).filter (fun γ => symCount s b γ = 2)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hconst : (∑ _γ : Fin (2 * s + 1), 1) = 2 * s + 1 := by simp
  omega

private theorem isGoodNeg_two_coords_card {s : Nat} {b : Fin (3 * s + 1) → Fin (2 * s + 1)}
    (hb : isGoodNeg s b) :
    ((Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => symCount s b (b j) = 2)).card =
      2 * s + 2 := by
  let S2 := (Finset.univ : Finset (Fin (2 * s + 1))).filter (fun γ => symCount s b γ = 2)
  have hpart : (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => symCount s b (b j) = 2) =
      S2.biUnion (fun γ => (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => b j = γ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S2]
    constructor
    · intro hj; exact ⟨b j, hj, rfl⟩
    · rintro ⟨γ, hγ, hbj⟩; rwa [hbj]
  rw [hpart, Finset.card_biUnion]
  · calc ∑ γ ∈ S2, ((Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => b j = γ)).card
        = ∑ _γ ∈ S2, 2 := Finset.sum_congr rfl (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      _ = S2.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * s + 2 := by rw [isGoodNeg_twos_card hb]; ring
  · intro γ₁ _ γ₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (hj₁.symm.trans hj₂)

private theorem surj_base_b0_nonempty (s : Nat) (hs : 1 ≤ s) :
    ∃ a₀ b₀ : Fin (3 * s + 1) → Fin (2 * s + 1),
      isGoodPos s a₀ ∧ isGoodNeg s b₀ ∧ ∃! i : Fin (3 * s + 1), a₀ i ≠ b₀ i := by
  let b₀ : Fin (3 * s + 1) → Fin (2 * s + 1) := fun j =>
    if hj : j.val < 2 * s + 2 then ⟨j.val / 2, by omega⟩
    else ⟨s + 1 + (j.val - (2 * s + 2)), by omega⟩
  have hcnt : ∀ γ : Fin (2 * s + 1),
      symCount s b₀ γ = if γ.val < s + 1 then 2 else if γ.val < 2 * s then 1 else 0 := by
    intro γ
    unfold symCount
    split_ifs with h1 h2
    · have hpair : (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => b₀ j = γ) =
          {⟨2 * γ.val, by omega⟩, ⟨2 * γ.val + 1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        dsimp only [b₀]
        split_ifs with hj <;> dsimp only
        · omega
        · have hjlt := j.isLt; omega
      rw [hpair, Finset.card_pair]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · have hsing : (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => b₀ j = γ) =
          {⟨2 * s + 2 + (γ.val - (s + 1)), by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        dsimp only [b₀]
        split_ifs with hj <;> dsimp only
        · omega
        · have hjlt := j.isLt; omega
      rw [hsing, Finset.card_singleton]
    · have hemp : (Finset.univ : Finset (Fin (3 * s + 1))).filter (fun j => b₀ j = γ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        dsimp only [b₀]
        split_ifs with hj
        · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
      rw [hemp, Finset.card_empty]
  let γ₂s : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
  have hb₀_neg : isGoodNeg s b₀ := by
    refine ⟨⟨γ₂s, by dsimp only; rw [hcnt]; dsimp only [γ₂s]; split_ifs <;> omega,
      fun γ hγ => ?_⟩, fun γ => ?_⟩
    · dsimp only at hγ; rw [hcnt] at hγ
      ext; dsimp only [γ₂s]
      by_cases h1 : γ.val < s + 1
      · simp_all
      · by_cases h2 : γ.val < 2 * s
        · simp_all
        · simp only [h1, h2, ↓reduceIte] at hγ; omega
    · rw [hcnt]
      split_ifs <;> simp
  let i₀ : Fin (3 * s + 1) := ⟨0, by omega⟩
  let a₀ : Fin (3 * s + 1) → Fin (2 * s + 1) := Function.update b₀ i₀ γ₂s
  have hb₀_i0 : b₀ i₀ = ⟨0, by omega⟩ := by
    dsimp only [b₀, i₀]; simp
  have hne0 : γ₂s ≠ b₀ i₀ := by
    rw [hb₀_i0]; intro heq; have hval := congrArg Fin.val heq; dsimp only [γ₂s] at hval; omega
  have ha₀_pos : isGoodPos s a₀ := by
    intro γ
    by_cases hA : γ = b₀ i₀
    · subst hA
      have hsub := symCount_update_old b₀ i₀ γ₂s hne0
      have hb2 : symCount s b₀ (b₀ i₀) = 2 := by
        rw [hb₀_i0, hcnt]; dsimp only; split_ifs <;> omega
      dsimp only [a₀]; omega
    · by_cases hB : γ = γ₂s
      · subst hB
        have hadd := symCount_update_new b₀ i₀ γ₂s hne0
        have hb0 : symCount s b₀ γ₂s = 0 := by
          rw [hcnt]; dsimp only [γ₂s]; split_ifs <;> omega
        dsimp only [a₀]; omega
      · dsimp only [a₀]; rw [symCount_update_other b₀ i₀ γ₂s γ hA hB, hcnt]
        split_ifs with h1 h2
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exfalso; apply hB; ext; dsimp only [γ₂s]; omega
  refine ⟨a₀, b₀, ha₀_pos, hb₀_neg, i₀, ?_, ?_⟩
  · simp [a₀, hne0]
  · intro j hj
    by_contra hji
    exact hj (Function.update_of_ne hji γ₂s b₀)

open Classical in
private noncomputable def surjE (s : Nat) :
    Finset ((Fin (3 * s + 1) → Fin (2 * s + 1)) × (Fin (3 * s + 1) → Fin (2 * s + 1))) :=
  Finset.univ.filter (fun ab => isGoodPos s ab.1 ∧ isGoodNeg s ab.2 ∧
    ∃! i : Fin (3 * s + 1), ab.1 i ≠ ab.2 i)

private theorem mem_surjE_iff {s : Nat}
    {a b : Fin (3 * s + 1) → Fin (2 * s + 1)} :
    (a, b) ∈ surjE s ↔ isGoodPos s a ∧ isGoodNeg s b ∧
      ∃! i : Fin (3 * s + 1), a i ≠ b i := by
  simp only [surjE, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Lemma 7.7 (`TR20-180` `§7.2`, Exact Combinatorial `KhrH∞` Bound for `Surj_{3s+1}`):**
For every `s ≥ 1`, `KhrH∞(surjAlpha s) ≥ (s + 1) * (2 * s + 2) = 2 * (s + 1)²`. -/
theorem fmt21_surjAlpha_khrHInf_ge {s : Nat} (hs : 1 ≤ s) :
    (((s + 1) * (2 * s + 2) : Nat) : ℝ) ≤ khrHInf (surjAlpha s) := by
  let r := 3 * s + 1
  let Sym := Fin (2 * s + 1)
  have hEne : (surjE s).Nonempty := by
    obtain ⟨a₀, b₀, ha₀, hb₀, huniq⟩ := surj_base_b0_nonempty s hs
    exact ⟨(a₀, b₀), mem_surjE_iff.mpr ⟨ha₀, hb₀, huniq⟩⟩
  let D := FinDist.uniformOn (surjE s) hEne
  let qA : ℚ := 1 / ((s + 1 : Nat) : ℚ)
  let qB : ℚ := 1 / ((2 * s + 2 : Nat) : ℚ)
  have hqA_pos : 0 < qA := by dsimp only [qA]; positivity
  have hqB_pos : 0 < qB := by dsimp only [qB]; positivity
  have hE_pos : (0 : ℚ) < ((surjE s).card : ℚ) := by exact_mod_cast hEne.card_pos
  have hwit : IsKhrHInfWitness (surjAlpha s) D qA qB := by
    refine ⟨hqA_pos, hqB_pos, ?_, ?_, ?_⟩
    · intro ⟨a, b⟩ hab
      have hm : (a, b) ∈ surjE s := by
        by_contra hnm
        simp only [D, FinDist.uniformOn, hnm, ↓reduceIte] at hab
        exact lt_irrefl 0 hab
      obtain ⟨ha, hb, huniq⟩ := mem_surjE_iff.mp hm
      exact ⟨isGoodPos_surj ha, isGoodNeg_not_surj hb, huniq⟩
    · intro a i
      by_cases ha : isGoodPos s a
      · let S1 := (Finset.univ : Finset Sym).filter (fun γ => symCount s a γ = 1)
        have hS1_card : S1.card = s + 1 := isGoodPos_ones_card ha
        have hnum_card : ((surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card ≤ s := by
          by_cases ha1 : symCount s a (a i) = 1
          · let f_map : ((Fin r → Sym) × (Fin r → Sym)) → Sym := fun ab => ab.2 i
            have hinj : ∀ ab₁ ∈ (surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i),
                ∀ ab₂ ∈ (surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i),
                  f_map ab₁ = f_map ab₂ → ab₁ = ab₂ := by
              intro ab₁ h₁ ab₂ h₂ heqf
              obtain ⟨hm₁, ha₁, hne₁⟩ := Finset.mem_filter.mp h₁
              obtain ⟨hm₂, ha₂, hne₂⟩ := Finset.mem_filter.mp h₂
              obtain ⟨_, _, j₁, _, huj₁⟩ := mem_surjE_iff.mp hm₁
              obtain ⟨_, _, j₂, _, huj₂⟩ := mem_surjE_iff.mp hm₂
              have hj₁ : i = j₁ := huj₁ i hne₁
              have hj₂ : i = j₂ := huj₂ i hne₂
              subst hj₁ hj₂
              refine Prod.ext (ha₁.trans ha₂.symm) (funext fun k => ?_)
              by_cases hk : k = i
              · subst hk; exact heqf
              · have h1k : ab₁.1 k = ab₁.2 k := by by_contra h'; exact hk (huj₁ k h')
                have h2k : ab₂.1 k = ab₂.2 k := by by_contra h'; exact hk (huj₂ k h')
                rw [← h1k, ← h2k, ha₁, ha₂]
            have himg : ((surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).image f_map ⊆
                S1.erase (a i) := by
              intro γ hγ
              obtain ⟨⟨a', b'⟩, hm, rfl⟩ := Finset.mem_image.mp hγ
              obtain ⟨hmE, ha', hne⟩ := Finset.mem_filter.mp hm
              dsimp only at ha' hne
              have ha_a' : isGoodPos s a' := ha'.symm ▸ ha
              obtain ⟨_, hb', j, _, huj⟩ := mem_surjE_iff.mp hmE
              have hij : i = j := huj i hne
              subst hij
              have hb_upd : b' = Function.update a' i (b' i) := by
                funext k
                by_cases hk : k = i
                · subst hk; simp
                · rw [Function.update_of_ne hk]
                  by_contra h'; exact hk (huj k (Ne.symm h'))
              have hne_sym : b' i ≠ a' i := hne.symm
              have hcnt_new := symCount_update_new a' i (b' i) hne_sym
              rw [← hb_upd] at hcnt_new
              have hc_le2 : symCount s b' (b' i) ≤ 2 := by
                rcases hb'.2 (b' i) with h | h | h <;> omega
              have h_a_ge1 : 1 ≤ symCount s a' (b' i) := by
                rcases ha_a' (b' i) with h | h <;> omega
              have h_a_eq1 : symCount s a' (b' i) = 1 := by omega
              dsimp only [f_map]
              exact Finset.mem_erase.mpr ⟨ha' ▸ hne_sym, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ha' ▸ h_a_eq1⟩⟩
            have hle1 : ((surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card ≤
                (S1.erase (a i)).card := by
              rw [← Finset.card_image_of_injOn hinj]
              exact Finset.card_le_card himg
            have ha_mem : a i ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
            have hcard_er : (S1.erase (a i)).card = s := by
              rw [Finset.card_erase_of_mem ha_mem, hS1_card]; omega
            omega
          · have hemp : (surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              rintro ⟨a', b'⟩ hmE ⟨ha', hne⟩
              dsimp only at ha' hne
              have ha_a' : isGoodPos s a' := ha'.symm ▸ ha
              obtain ⟨_, hb', j, _, huj⟩ := mem_surjE_iff.mp hmE
              have hij : i = j := huj i hne
              subst hij
              have ha2 : symCount s a' (a' i) = 2 := by
                have ha1' : symCount s a' (a' i) ≠ 1 := by rw [← ha'] at ha1; exact ha1
                rcases ha_a' (a' i) with h | h
                · exact False.elim (ha1' h)
                · exact h
              have hb_upd : b' = Function.update a' i (b' i) := by
                funext k
                by_cases hk : k = i
                · subst hk; simp
                · rw [Function.update_of_ne hk]
                  by_contra h'; exact hk (huj k (Ne.symm h'))
              have hsurj_b : ∀ γ : Sym, 0 < symCount s b' γ := by
                intro γ
                rw [hb_upd]
                by_cases h1 : γ = a' i
                · subst h1
                  have hold := symCount_update_old a' i (b' i) hne.symm
                  omega
                · by_cases h2 : γ = b' i
                  · subst h2
                    have hnew := symCount_update_new a' i (b' i) hne.symm
                    omega
                  · rw [symCount_update_other a' i (b' i) γ h1 h2]
                    rcases ha_a' γ with h | h <;> omega
              obtain ⟨γ₀, h0, _⟩ := hb'.1
              have hpos0 := hsurj_b γ₀
              omega
            rw [hemp, Finset.card_empty]
            omega
        have hden_card : (s + 1) * s ≤ ((surjE s).filter (fun ab => ab.1 = a)).card := by
          let P := (S1 ×ˢ S1).filter (fun p => p.1 ≠ p.2)
          have hP_card : P.card = (s + 1) * s := by
            have hpart : P = S1.biUnion (fun γ₁ => (S1.erase γ₁).image (fun γ₂ => (γ₁, γ₂))) := by
              ext ⟨γ₁, γ₂⟩
              simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
                Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨γ₁, h1, γ₂, ⟨hne.symm, h2⟩, rfl, rfl⟩
              · rintro ⟨γ₁', h1', γ₂', ⟨hne', h2'⟩, rfl, rfl⟩; exact ⟨⟨h1', h2'⟩, hne'.symm⟩
            rw [hpart, Finset.card_biUnion]
            · calc ∑ γ₁ ∈ S1, ((S1.erase γ₁).image (fun γ₂ => (γ₁, γ₂))).card
                  = ∑ γ₁ ∈ S1, (S1.erase γ₁).card := by
                      apply Finset.sum_congr rfl
                      intro γ₁ _
                      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
                _ = ∑ _γ₁ ∈ S1, s := by
                      apply Finset.sum_congr rfl
                      intro γ₁ hγ₁
                      rw [Finset.card_erase_of_mem hγ₁, hS1_card]; omega
                _ = S1.card * s := Finset.sum_const_nat (fun _ _ => rfl)
                _ = (s + 1) * s := by rw [hS1_card]
            · intro x _ y _ hxy
              simp only [Function.onFun, Finset.disjoint_left]
              rintro ⟨u, v⟩ hx hy
              simp only [Finset.mem_image, Prod.mk.injEq] at hx hy
              obtain ⟨_, _, rfl, _⟩ := hx
              obtain ⟨_, _, hy1, _⟩ := hy
              exact hxy hy1.symm
          have hchoose : ∀ γ₁ ∈ S1, ∃ i₁ : Fin r, a i₁ = γ₁ := fun γ₁ hγ₁ => by
            have h1 : symCount s a γ₁ = 1 := (Finset.mem_filter.mp hγ₁).2
            exact (symCount_pos_iff s a γ₁).mp (by omega)
          let idxOf : Sym → Fin r := fun γ₁ =>
            if h : γ₁ ∈ S1 then (hchoose γ₁ h).choose else ⟨0, by omega⟩
          have hidxOf_spec : ∀ {γ₁}, γ₁ ∈ S1 → a (idxOf γ₁) = γ₁ := by
            intro γ₁ hγ₁
            dsimp only [idxOf]
            simp only [hγ₁, ↓reduceDIte]
            exact (hchoose γ₁ hγ₁).choose_spec
          let g_map : Sym × Sym → (Fin r → Sym) × (Fin r → Sym) :=
            fun p => (a, Function.update a (idxOf p.1) p.2)
          have hginj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, g_map p₁ = g_map p₂ → p₁ = p₂ := by
            rintro ⟨γ₁, γ₂⟩ hp₁ ⟨γ₁', γ₂'⟩ hp₂ heq
            obtain ⟨hp1_m, hne1⟩ := Finset.mem_filter.mp hp₁
            obtain ⟨h1a, _⟩ := Finset.mem_product.mp hp1_m
            obtain ⟨hp2_m, hne2⟩ := Finset.mem_filter.mp hp₂
            obtain ⟨h1b, _⟩ := Finset.mem_product.mp hp2_m
            dsimp only at h1a h1b hne1 hne2
            have hbeq := congrArg Prod.snd heq
            dsimp only [g_map] at hbeq
            have hmiss1 : symCount s (Function.update a (idxOf γ₁) γ₂) γ₁ = 0 := by
              have hne' : γ₂ ≠ a (idxOf γ₁) := by rw [hidxOf_spec h1a]; exact hne1.symm
              have hold := symCount_update_old a (idxOf γ₁) γ₂ hne'
              rw [hidxOf_spec h1a] at hold
              have hc1 : symCount s a γ₁ = 1 := (Finset.mem_filter.mp h1a).2
              omega
            have hmiss2 : symCount s (Function.update a (idxOf γ₁') γ₂') γ₁' = 0 := by
              have hne' : γ₂' ≠ a (idxOf γ₁') := by rw [hidxOf_spec h1b]; exact hne2.symm
              have hold := symCount_update_old a (idxOf γ₁') γ₂' hne'
              rw [hidxOf_spec h1b] at hold
              have hc1 : symCount s a γ₁' = 1 := (Finset.mem_filter.mp h1b).2
              omega
            have hmiss1' : symCount s (Function.update a (idxOf γ₁) γ₂) γ₁' = 0 := by
              rw [hbeq]; exact hmiss2
            have hγ₁_eq : γ₁ = γ₁' := by
              by_contra hne
              have ha_neq : γ₁' ≠ a (idxOf γ₁) := by rw [hidxOf_spec h1a]; exact Ne.symm hne
              by_cases h2 : γ₁' = γ₂
              · subst h2
                have hnew := symCount_update_new a (idxOf γ₁) γ₁' (by rw [hidxOf_spec h1a]; exact hne1.symm)
                omega
              · have hoth := symCount_update_other a (idxOf γ₁) γ₂ γ₁' ha_neq h2
                have hc1 : symCount s a γ₁' = 1 := (Finset.mem_filter.mp h1b).2
                omega
            subst hγ₁_eq
            have heval := congrFun hbeq (idxOf γ₁)
            simp only [Function.update_self] at heval
            exact Prod.ext rfl heval
          have hgmem : ∀ p ∈ P, g_map p ∈ (surjE s).filter (fun ab => ab.1 = a) := by
            rintro ⟨γ₁, γ₂⟩ hp
            obtain ⟨hp_m, hne⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_m
            dsimp only at h1 h2 hne
            have hne' : γ₂ ≠ a (idxOf γ₁) := by rw [hidxOf_spec h1]; exact hne.symm
            have hneg : isGoodNeg s (Function.update a (idxOf γ₁) γ₂) := by
              have hc1 : symCount s a (a (idxOf γ₁)) = 1 := by
                rw [hidxOf_spec h1]; exact (Finset.mem_filter.mp h1).2
              have hc2 : symCount s a γ₂ = 1 := (Finset.mem_filter.mp h2).2
              have h0_1 : symCount s (Function.update a (idxOf γ₁) γ₂) γ₁ = 0 := by
                have hold := symCount_update_old a (idxOf γ₁) γ₂ hne'
                rw [hidxOf_spec h1] at hold
                have : symCount s a γ₁ = 1 := (Finset.mem_filter.mp h1).2
                omega
              have h2_2 : symCount s (Function.update a (idxOf γ₁) γ₂) γ₂ = 2 := by
                have hnew := symCount_update_new a (idxOf γ₁) γ₂ hne'
                omega
              refine ⟨⟨γ₁, h0_1, fun γ hγ => ?_⟩, fun γ => ?_⟩
              · by_contra hneγ
                dsimp only at hγ
                by_cases h2γ : γ = γ₂
                · rw [h2γ] at hγ; omega
                · have ha_neq : γ ≠ a (idxOf γ₁) := by rw [hidxOf_spec h1]; exact hneγ
                  rw [symCount_update_other a (idxOf γ₁) γ₂ γ ha_neq h2γ] at hγ
                  rcases ha γ with h | h <;> omega
              · by_cases hγ1 : γ = γ₁
                · subst hγ1; exact Or.inl h0_1
                · by_cases hγ2 : γ = γ₂
                  · subst hγ2; exact Or.inr (Or.inr h2_2)
                  · have ha_neq : γ ≠ a (idxOf γ₁) := by rw [hidxOf_spec h1]; exact hγ1
                    rw [symCount_update_other a (idxOf γ₁) γ₂ γ ha_neq hγ2]
                    rcases ha γ with h | h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr h)
            refine Finset.mem_filter.mpr ⟨mem_surjE_iff.mpr ⟨ha, hneg,
              idxOf γ₁, ?_, ?_⟩, rfl⟩
            · simp [hne'.symm]
            · intro j hj; by_contra hne_j; exact hj (Function.update_of_ne hne_j γ₂ a).symm
          have hleP : P.card ≤ ((surjE s).filter (fun ab => ab.1 = a)).card := by
            rw [← Finset.card_image_of_injOn hginj]
            exact Finset.card_le_card (Finset.image_subset_iff.mpr hgmem)
          omega
        rw [FinDist.probOf_uniformOn, FinDist.probOf_uniformOn]
        dsimp only [qA]
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul_q : (((surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card : ℚ) *
            ((s + 1 : Nat) : ℚ) ≤ (((surjE s).filter (fun ab => ab.1 = a)).card : ℚ) := by
          have : ((surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i)).card * (s + 1) ≤
              ((surjE s).filter (fun ab => ab.1 = a)).card := by nlinarith
          exact_mod_cast this
        nlinarith [hE_pos]
      · have hemp : (surjE s).filter (fun ab => ab.1 = a ∧ ab.1 i ≠ ab.2 i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨a', b'⟩ hm ⟨rfl, _⟩
          exact ha (mem_surjE_iff.mp hm).1
        rw [FinDist.probOf_uniformOn, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        exact mul_nonneg (le_of_lt hqA_pos) (D.probOf_nonneg _)
    · intro b i
      by_cases hb : isGoodNeg s b
      · obtain ⟨γ₀, hγ₀_0, _⟩ := hb.1
        have hnum_card : ((surjE s).filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)).card ≤ 1 := by
          rw [Finset.card_le_one]
          rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂
          obtain ⟨hm₁, hb₁, hne₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hm₂, hb₂, hne₂⟩ := Finset.mem_filter.mp h₂
          dsimp only at hb₁ hb₂ hne₁ hne₂
          obtain ⟨ha₁, _, j₁, _, huj₁⟩ := mem_surjE_iff.mp hm₁
          obtain ⟨ha₂, _, j₂, _, huj₂⟩ := mem_surjE_iff.mp hm₂
          have hij1 : i = j₁ := huj₁ i hne₁
          have hij2 : i = j₂ := huj₂ i hne₂
          subst hij1 hij2
          have ha₁_eq : a₁ i = γ₀ := by
            obtain ⟨k₁, hk₁⟩ := (symCount_pos_iff s a₁ γ₀).mp (by rcases ha₁ γ₀ with h | h <;> omega)
            by_cases hki : k₁ = i
            · rwa [← hki]
            · have heq : a₁ k₁ = b₁ k₁ := by by_contra h'; exact hki (huj₁ k₁ h')
              have hpos0 := (symCount_pos_iff s b₁ γ₀).mpr ⟨k₁, heq.symm.trans hk₁⟩
              rw [hb₁] at hpos0
              omega
          have ha₂_eq : a₂ i = γ₀ := by
            obtain ⟨k₂, hk₂⟩ := (symCount_pos_iff s a₂ γ₀).mp (by rcases ha₂ γ₀ with h | h <;> omega)
            by_cases hki : k₂ = i
            · rwa [← hki]
            · have heq : a₂ k₂ = b₂ k₂ := by by_contra h'; exact hki (huj₂ k₂ h')
              have hpos0 := (symCount_pos_iff s b₂ γ₀).mpr ⟨k₂, heq.symm.trans hk₂⟩
              rw [hb₂] at hpos0
              omega
          refine Prod.ext (funext fun k => ?_) (hb₁.trans hb₂.symm)
          by_cases hk : k = i
          · subst hk; exact ha₁_eq.trans ha₂_eq.symm
          · have h1k : a₁ k = b₁ k := by by_contra h'; exact hk (huj₁ k h')
            have h2k : a₂ k = b₂ k := by by_contra h'; exact hk (huj₂ k h')
            exact (h1k.trans (congrArg (· k) (hb₁.trans hb₂.symm))).trans h2k.symm
        let J2 := (Finset.univ : Finset (Fin r)).filter (fun j => symCount s b (b j) = 2)
        have hJ2_card : J2.card = 2 * s + 2 := isGoodNeg_two_coords_card hb
        let f_map : Fin r → (Fin r → Sym) × (Fin r → Sym) := fun j => (Function.update b j γ₀, b)
        have hfinj : ∀ j₁ ∈ J2, ∀ j₂ ∈ J2, f_map j₁ = f_map j₂ → j₁ = j₂ := by
          intro j₁ hj₁ j₂ hj₂ heq
          have haeq := congrArg Prod.fst heq
          by_contra hne
          have h1 := congrFun haeq j₁
          dsimp only [f_map] at h1
          rw [Function.update_self, Function.update_of_ne hne] at h1
          have hpos0 := (symCount_pos_iff s b γ₀).mpr ⟨j₁, h1.symm⟩
          omega
        have hfmem : ∀ j ∈ J2, f_map j ∈ (surjE s).filter (fun ab => ab.2 = b) := by
          intro j hj
          have hj2 : symCount s b (b j) = 2 := (Finset.mem_filter.mp hj).2
          have hne0 : γ₀ ≠ b j := by intro heq; rw [← heq] at hj2; omega
          have hpos : isGoodPos s (Function.update b j γ₀) := by
            intro γ
            by_cases h1 : γ = b j
            · rw [h1]; have := symCount_update_old b j γ₀ hne0; omega
            · by_cases h2 : γ = γ₀
              · rw [h2]; have := symCount_update_new b j γ₀ hne0; omega
              · rw [symCount_update_other b j γ₀ γ h1 h2]
                rcases hb.2 γ with h | h | h
                · exfalso
                  have := hb.1
                  obtain ⟨γ', _, hu⟩ := this
                  have e1 := hu γ₀ hγ₀_0
                  have e2 := hu γ h
                  exact h2 (e2.trans e1.symm)
                · exact Or.inl h
                · exact Or.inr h
          refine Finset.mem_filter.mpr ⟨mem_surjE_iff.mpr ⟨hpos, hb,
            j, by dsimp only [f_map]; rw [Function.update_self]; exact hne0,
            fun k hk => by by_contra hkj; exact hk (Function.update_of_ne hkj γ₀ b)⟩,
            rfl⟩
        have hden_card : 2 * s + 2 ≤ ((surjE s).filter (fun ab => ab.2 = b)).card := by
          rw [← hJ2_card, ← Finset.card_image_of_injOn hfinj]
          exact Finset.card_le_card (Finset.image_subset_iff.mpr hfmem)
        rw [FinDist.probOf_uniformOn, FinDist.probOf_uniformOn]
        dsimp only [qB]
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul_q : (((surjE s).filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)).card : ℚ) *
            ((2 * s + 2 : Nat) : ℚ) ≤ (((surjE s).filter (fun ab => ab.2 = b)).card : ℚ) := by
          have : ((surjE s).filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i)).card * (2 * s + 2) ≤
              ((surjE s).filter (fun ab => ab.2 = b)).card := by nlinarith
          exact_mod_cast this
        nlinarith [hE_pos]
      · have hemp : (surjE s).filter (fun ab => ab.2 = b ∧ ab.1 i ≠ ab.2 i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨a', b'⟩ hm ⟨rfl, _⟩
          exact hb (mem_surjE_iff.mp hm).2.1
        rw [FinDist.probOf_uniformOn, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        exact mul_nonneg (le_of_lt hqB_pos) (D.probOf_nonneg _)
  have hval : ((1 / (qA * qB) : ℚ) : ℝ) = (((s + 1) * (2 * s + 2) : Nat) : ℝ) := by
    have hq : (1 / (qA * qB) : ℚ) = (((s + 1) * (2 * s + 2) : Nat) : ℚ) := by
      dsimp only [qA, qB]
      push_cast
      field_simp
    exact_mod_cast hq
  rw [← hval]
  exact le_csSup (khrHInf_bddAbove (surjAlpha s)) ⟨D, qA, qB, hwit, rfl⟩

end SurjKhrHInfWitness

end PNP.FMT21HidingProjectionShrinkageCore
