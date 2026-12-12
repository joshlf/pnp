/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
import PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
import PNP.GR14UnicastAndComposedExtractorCore

/-!
# Ganor–Raz (`2014`) Conservative Unicast Lower Bound and `O(log² N)`-Seed Logspace PRG

This module is the second of three modules formalizing Anat Ganor and Ran Raz,
*"Space Pseudorandom Generators by Communication Complexity Lower Bounds"*
(*APPROX-RANDOM 2014*, LIPIcs 28, pp. 692–703,
`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.692`).

## Main Results

1. **PCSE Hybrid Induction (`GR14 Lemma 16`):**
   - `gr14_lemma16_pcse_hybrid`: for any `(t, ε)` strong extractor `Ext`, projection `S`, and
     conservative one-way unicast protocol `P` wrt `Ext^(k)` with `2 ^ P.msgLen * 2 ^ t ≤ 2 ^ n * γ`,
     `tvDist (P.eval, Ext^(k)_S) (P.eval, U') ≤ (2 ^ k - 1) * (ε + γ) ≤ 2 ^ (k + 1) * (ε + γ)`.
2. **Conservative One-Way Unicast Lower Bound (`GR14 Theorem 17` & `Theorem 3`):**
   - `gr14_theorem17_pcse_unicast_lb_rat`, `gr14_theorem17_pcse_unicast_lb_dyadic`, and
     `gr14_theorem17_pcse_unicast_lb_log`: every conservative unicast protocol computing `Ext^(k)_S`
     with bias `δ > 0` (`ε < δ / 2 ^ (k + 2)`) satisfies
     `L(P) > n - t - k - log₂(1 / δ) - 2`.
3. **Anti-Lexicographic (`colex`) Order & Prefix Monotonicity (`GR14 §4`):**
   - `DecKTuple t k` (`StrictAnti` `k`-tuples in `Fin t`), `colexLt`, exact equivalence with
     `max (A Δ B) ∈ B` (`colexLt_iff_symmDiff_max_mem`), order isomorphism
     `colexTuple t k : Fin (Nat.choose t k) ≃o DecKTuple t k`, upward prefix-invariance
     (`colex_prefix_invariance`), and contiguous prefix cut boundaries (`colexCut`).
4. **BNS92 Simulation & Conservative Unicast PRG Bridge (`GR14 Lemmas 18 & 19`, `Appendix A`):**
   - `gr14_lemma18_bns_subset_prg`: NOF lower bound `C_ε(f) > k * s` implies `bnsSubsetPRG f` is a
     Definition-8 `ε`-next-bit PRG for space `s`.
   - `gr14_lemma19_conservative_unicast_prg`: conservative one-way unicast lower bound `C > s` for
     `f₁` implies `gr14AdjustedPRG hm f` is a Definition-8 `ε`-next-bit PRG for space `s`.
   - Yao hybrid bridge (`nextBitPRG_implies_distAdvFin_le`, `nextBitPRG_implies_robpFools`) linking
     Definition-8 next-bit security directly to `BNS92.distAdvFin` (`MultiPassBitBP`) and
     `NisanZuckerman.robpFools` (`ROBP`).
5. **Explicit `O(log² N)`-Seed Logspace PRG (`GR14 Corollary 20`):**
   - `gr14PRG` and `gr14_cor20_nextbit_space_prg`: explicit `N^{-c}` logspace PRG stretching
     `O_{c, c'}(log² N)` bits to `≥ N ^ c'` bits, with verified strict polynomial stretch from
     `log₂ N ≥ 12` (`gr14_cor20_strict_stretch`) and full Definition-7 `ROBP` / `MultiPassBitBP`
     distinguishing security (`gr14_cor20_robp_distinguisher_prg`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GR14SpacePRGSeedSqTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
open PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
open PNP.GR14UnicastAndComposedExtractorCore

/-! ## Section 1: PCSE Hybrid Induction (`GR14 Lemma 16`) & Unicast Lower Bound (`Theorem 17`) -/

section Lemma16AndTheorem17

/-- Pushing `unifDist (Fin m → Bool)` through an injective coordinate projection `projBits S`
recovers `unifDist (Fin m' → Bool)`. -/
theorem mapDist_projBits_unif_of_injective {m m' : Nat} (S : Fin m' → Fin m)
    (hS : Function.Injective S) :
    mapDist (projBits S) (unifDist (Fin m → Bool)) = unifDist (Fin m' → Bool) := by
  classical
  have hle : m' ≤ m := by
    have h := Fintype.card_le_of_injective S hS
    simpa using h
  let img : Finset (Fin m) := Finset.univ.image S
  have himg_card : img.card = m' := by
    rw [Finset.card_image_of_injective _ hS, Finset.card_univ, Fintype.card_fin]
  let compl : Finset (Fin m) := Finset.univ \ img
  have hcompl_card : compl.card = m - m' := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
  refine mapDist_unif_of_regular (projBits S) (2 ^ (m - m')) fun y => ?_
  have hbij :
      (Finset.univ.filter fun x : Fin m → Bool => projBits S x = y).card =
        Fintype.card ({i : Fin m // i ∈ compl} → Bool) := by
    refine Finset.card_bij
      (fun x _ (i : {i : Fin m // i ∈ compl}) => x i.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      funext i
      by_cases hi : i ∈ img
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact (congrFun h1 j).trans (congrFun h2 j).symm
      · have hic : i ∈ compl := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact congrFun heq ⟨i, hic⟩
    · intro f _
      let x : Fin m → Bool := fun i =>
        if hi : i ∈ img then y (Classical.choose (Finset.mem_image.mp hi))
        else f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext j
        have hj : S j ∈ img := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        dsimp only [projBits, x]
        simp only [hj, ↓reduceDIte]
        have hch := (Classical.choose_spec (Finset.mem_image.mp hj)).2
        rw [hS hch]
      · funext ⟨i, hic⟩
        have hni : i ∉ img := (Finset.mem_sdiff.mp hic).2
        simp [x, hni]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcompl_card]

/-- Single-bit projection `firstBit hm` preserves the uniform distribution. -/
theorem mapDist_firstBit_unif {m : Nat} (hm : 0 < m) :
    mapDist (firstBit hm) (unifDist (Fin m → Bool)) = unifDist Bool := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  have hcomp : firstBit hm = fun x => e (projBits (fun _ : Fin 1 => ⟨0, hm⟩) x) := rfl
  rw [hcomp, ← mapDist_comp]
  have hinj : Function.Injective (fun _ : Fin 1 => (⟨0, hm⟩ : Fin m)) := by
    intro a b _; fin_cases a; fin_cases b; rfl
  rw [mapDist_projBits_unif_of_injective _ hinj]
  exact mapDist_unif_of_bijective e e.bijective

/-- Tail of a suffix vector `suffixInputs xs i` equals `suffixInputs xs (i + 1)`. -/
private def tailSuffix {A : Type} {k i : Nat} (hi : i + 1 ≤ k)
    (suf : Fin (k - i) → A) : Fin (k - (i + 1)) → A :=
  fun j => suf ⟨j.val + 1, by omega⟩

/-- Head of a suffix vector `suffixInputs xs i` equals `xs ⟨i, hi⟩`. -/
private def headSuffix {A : Type} {k i : Nat} (hi : i + 1 ≤ k)
    (suf : Fin (k - i) → A) : A :=
  suf ⟨0, by omega⟩

/-- Bijection splitting `Fin k → A` into `(xs ⟨i, hi⟩, (suffixInputs xs (i + 1), prefixInputs))`
used to establish independence of `xs ⟨i, hi⟩` from `suffixInputs xs (i + 1)`. -/
private theorem mapDist_head_suffix_unif {k n : Nat} (i : Nat) (hi : i + 1 ≤ k) :
    mapDist (fun xs : Fin k → Fin n → Bool => (xs ⟨i, hi⟩, suffixInputs xs (i + 1)))
      (unifDist (Fin k → Fin n → Bool)) =
    prodDist (unifDist (Fin n → Bool)) (unifDist (Fin (k - (i + 1)) → Fin n → Bool)) := by
  rw [prodDist_unif]
  let φ : (Fin k → Fin n → Bool) →
      (Fin n → Bool) × (Fin (k - (i + 1)) → Fin n → Bool) :=
    fun xs => (xs ⟨i, hi⟩, suffixInputs xs (i + 1))
  refine mapDist_unif_of_regular φ ((2 ^ n) ^ i) fun p => ?_
  have hbij :
      (Finset.univ.filter fun xs : Fin k → Fin n → Bool => φ xs = p).card =
        Fintype.card (Fin i → Fin n → Bool) := by
    refine Finset.card_bij
      (fun xs _ (j : Fin i) => xs ⟨j.val, by omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro xs₁ h₁ xs₂ h₂ heq
      have hp1 := (Finset.mem_filter.mp h₁).2
      have hp2 := (Finset.mem_filter.mp h₂).2
      funext j
      by_cases hlt : j.val < i
      · exact congrFun heq ⟨j.val, hlt⟩
      · by_cases heqi : j.val = i
        · have hj : j = ⟨i, hi⟩ := Fin.ext heqi
          subst hj
          exact (congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm
        · have hgt : i + 1 ≤ j.val := by omega
          have hidx : j = ⟨i + 1 + (j.val - (i + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hs1 := congrFun (congrArg Prod.snd hp1) ⟨j.val - (i + 1), by omega⟩
          have hs2 := congrFun (congrArg Prod.snd hp2) ⟨j.val - (i + 1), by omega⟩
          dsimp only [φ, suffixInputs] at hs1 hs2
          rw [hidx]
          exact hs1.trans hs2.symm
    · intro pre _
      let xs : Fin k → Fin n → Bool := fun j =>
        if hlt : j.val < i then pre ⟨j.val, hlt⟩
        else if heqi : j.val = i then p.1
        else p.2 ⟨j.val - (i + 1), by omega⟩
      refine ⟨xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · apply Prod.ext
        · dsimp only [φ, xs]; simp
        · funext j
          dsimp only [φ, suffixInputs, xs]
          have h1 : ¬ (i + 1 + j.val < i) := by omega
          have h2 : ¬ (i + 1 + j.val = i) := by omega
          simp [h1, h2]
      · funext j
        simp [xs, j.isLt]
  rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]

/-- Pushing `unifDist (α × β)` through a map `f : α × β → γ` that ignores `α` agrees with
pushing `unifDist β` through `g`. -/
private theorem mapDist_ignore_fst_unif {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [DecidableEq β] [DecidableEq γ] (g : β → γ) :
    mapDist (fun p : α × β => g p.2) (unifDist (α × β)) = mapDist g (unifDist β) := by
  rw [← prodDist_unif, ← mapDist_comp g Prod.snd, ← marginalSnd, marginalSnd_prodDist]

/-- Pushing `unifDist (α × β)` through `fun p => (g p.2, p.1)` equals
`prodDist (mapDist g (unifDist β)) (unifDist α)`. -/
private theorem mapDist_indep_fst_unif {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [DecidableEq α] [DecidableEq γ] (g : β → γ) :
    mapDist (fun p : α × β => (g p.2, p.1)) (unifDist (α × β)) =
      prodDist (mapDist g (unifDist β)) (unifDist α) := by
  ext ⟨c, a⟩
  rw [← prodDist_unif (α := α) (β := β)]
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Prod.mk.injEq, and_true]
    split_ifs <;> ring
  · intro a' _ hne
    refine Finset.sum_eq_zero fun b _ => by simp [hne]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- Pushing `prodDist D U` through `fun p => (f p.1, p.2)` yields `prodDist (mapDist f D) U`. -/
private theorem mapDist_prod_fst_keep_snd {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (f : α → γ)
    (D : NisanZuckermanExtractorCore.Dist α) (U : NisanZuckermanExtractorCore.Dist β) :
    mapDist (fun p : α × β => (f p.1, p.2)) (prodDist D U) = prodDist (mapDist f D) U := by
  ext ⟨c, b⟩
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [Prod.mk.injEq, and_true]; split_ifs <;> ring
  · intro b' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ b) hm

/-- Pushing `prodDist (mapDist f D) U` through `h : γ × β → δ` collapses directly to `prodDist D U`
without requiring `DecidableEq (γ × β)`. -/
private theorem mapDist_comp_prod_fst {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [DecidableEq γ] [DecidableEq δ] (h : γ × β → δ) (f : α → γ)
    (D : NisanZuckermanExtractorCore.Dist α) (U : NisanZuckermanExtractorCore.Dist β) :
    mapDist h (prodDist (mapDist f D) U) =
      mapDist (fun q : α × β => h (f q.1, q.2)) (prodDist D U) := by
  ext d
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    ∑ c : γ, ∑ b : β,
        (if h (c, b) = d then (∑ a : α, if f a = c then D.p a else 0) * U.p b else 0)
      = ∑ b : β, ∑ c : γ, ∑ a : α,
          if f a = c then (if h (c, b) = d then D.p a * U.p b else 0) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          by_cases hcb : h (c, b) = d
          · simp only [hcb, ↓reduceIte]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          · simp only [hcb, ↓reduceIte]
            symm
            exact Finset.sum_eq_zero fun a _ => by split_ifs <;> rfl
    _ = ∑ b : β, ∑ a : α, if h (f a, b) = d then D.p a * U.p b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by simp
    _ = ∑ a : α, ∑ b : β, if h (f a, b) = d then D.p a * U.p b else 0 := Finset.sum_comm

/-- Pushing `prodDist D U` through `fun p => (f p.1, g p.2)` yields
`prodDist (mapDist f D) (mapDist g U)`. -/
private theorem mapDist_prod_both {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (f : α → γ) (g : β → δ)
    (D : NisanZuckermanExtractorCore.Dist α) (U : NisanZuckermanExtractorCore.Dist β) :
    mapDist (fun p : α × β => (f p.1, g p.2)) (prodDist D U) =
      prodDist (mapDist f D) (mapDist g U) := by
  ext ⟨c, d⟩
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hf : f a = c <;> by_cases hg : g b = d <;> simp [hf, hg]

/-- Reassociating `(A × C) × E → B × (C × E)` across nested `prodDist`s. -/
private theorem mapDist_assoc_prodDist {A B C E : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [DecidableEq B] [DecidableEq C] [DecidableEq E]
    (f : A → B) (D : NisanZuckermanExtractorCore.Dist A)
    (U₁ : NisanZuckermanExtractorCore.Dist C) (U₂ : NisanZuckermanExtractorCore.Dist E) :
    mapDist (fun q : (A × C) × E => (f q.1.1, (q.1.2, q.2))) (prodDist (prodDist D U₁) U₂) =
      prodDist (mapDist f D) (prodDist U₁ U₂) := by
  ext ⟨b, ⟨c, e⟩⟩
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ac : A × C,
      (∑ e' : E, if (f ac.1, (ac.2, e')) = (b, (c, e)) then D.p ac.1 * U₁.p ac.2 * U₂.p e' else 0) =
      if f ac.1 = b ∧ ac.2 = c then D.p ac.1 * (U₁.p c * U₂.p e) else 0 := by
    intro ac
    rw [Finset.sum_eq_single e]
    · by_cases h : f ac.1 = b ∧ ac.2 = c
      · rcases h with ⟨h1, rfl⟩; simp [h1]; ring
      · have hne : ¬ (f ac.1, (ac.2, e)) = (b, (c, e)) := by
          intro heq; apply h; exact ⟨congrArg Prod.fst heq, congrArg (fun z => z.2.1) heq⟩
        simp [h, hne]
    · intro e' _ hne
      have : ¬ (f ac.1, (ac.2, e')) = (b, (c, e)) := by
        intro heq; apply hne; exact congrArg (fun z => z.2.2) heq
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ e) hm
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ a : A,
      (∑ c' : C, if f a = b ∧ c' = c then D.p a * (U₁.p c * U₂.p e) else 0) =
      (if f a = b then D.p a else 0) * (U₁.p c * U₂.p e) := by
    intro a
    rw [Finset.sum_eq_single c]
    · by_cases hf : f a = b <;> simp [hf]
    · intro c' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ c) hm
  simp_rw [h2, ← Finset.sum_mul]

/-- **Core Hybrid Step of GR14 Lemma 16:**
Given a single deterministic transition `outFn (suf_{i+1}, M_i, v)` applied to step `i`
(`i + 1 ≤ k`), the `tvDist` between `(outFn, Ext^(i+1))` and `(outFn, U)` is bounded by
`(ε + γ) + 2 * tvDist (realState i) (idealState i)`. -/
private theorem gr14_lemma16_one_step {m n k : Nat} {OutA OutB : Type}
    [Fintype OutA] [Fintype OutB] [DecidableEq OutA] [DecidableEq OutB]
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    {t : Nat} {ε γ : ℚ} (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext t ε)
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) OutB (composedExt Ext k))
    (hlen : (2 : ℚ) ^ P.msgLen * (2 : ℚ) ^ t ≤ (2 : ℚ) ^ n * γ)
    (i : Nat) (hi : i + 1 ≤ k)
    (combine : (Fin (k - (i + 1)) → Fin n → Bool) → (Fin P.msgLen → Bool) →
      (Fin m → Bool) → OutA) :
    let Ω := (Fin m → Bool) × (Fin k → Fin n → Bool)
    let realPrev := mapDist (fun p : Ω =>
      ((suffixInputs p.2 i, P.msgAt p.1 p.2 i (Nat.le_of_lt hi)),
        composedPrefix Ext p.1 p.2 i (Nat.le_of_lt hi))) (unifDist Ω)
    let idealPrev := prodDist (mapDist (fun p : Ω =>
      (suffixInputs p.2 i, P.msgAt p.1 p.2 i (Nat.le_of_lt hi))) (unifDist Ω))
      (unifDist (Fin m → Bool))
    let realNext := mapDist (fun p : Ω =>
      (combine (suffixInputs p.2 (i + 1)) (P.msgAt p.1 p.2 i (Nat.le_of_lt hi))
          (composedPrefix Ext p.1 p.2 i (Nat.le_of_lt hi)),
        composedPrefix Ext p.1 p.2 (i + 1) hi)) (unifDist Ω)
    let idealNext := prodDist (mapDist (fun p : Ω =>
      combine (suffixInputs p.2 (i + 1)) (P.msgAt p.1 p.2 i (Nat.le_of_lt hi))
        (composedPrefix Ext p.1 p.2 i (Nat.le_of_lt hi))) (unifDist Ω))
      (unifDist (Fin m → Bool))
    tvDist realNext idealNext ≤ (ε + γ) + 2 * tvDist realPrev idealPrev := by
  intro Ω realPrev idealPrev realNext idealNext
  let Suf := Fin (k - (i + 1)) → Fin n → Bool
  let Msg := Fin P.msgLen → Bool
  let Seed := Fin m → Bool
  let T := (Suf × Msg) × (Seed × Seed)
  -- Define the four hybrid distributions `D₁, D₂, D₃, D₄` on `T = (Suf × Msg) × (Seed × Seed)`.
  let Ψ₁ : ((Fin (k - i) → Fin n → Bool) × Msg) × Seed → T :=
    fun q => ((tailSuffix hi q.1.1, q.1.2), (q.2, Ext q.2 (headSuffix hi q.1.1)))
  let D₁ : NisanZuckermanExtractorCore.Dist T := mapDist Ψ₁ realPrev
  let D₂ : NisanZuckermanExtractorCore.Dist T := mapDist Ψ₁ idealPrev
  let J : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × (Msg × Suf)) :=
    mapDist (fun p : Ω =>
      (p.2 ⟨i, hi⟩, (P.msgAt p.1 p.2 i (Nat.le_of_lt hi), suffixInputs p.2 (i + 1))))
      (unifDist Ω)
  let swapMS : (Msg × Suf) × (Seed × Seed) ≃ T :=
    Equiv.prodCongr (Equiv.prodComm Msg Suf) (Equiv.refl (Seed × Seed))
  let D₃ : NisanZuckermanExtractorCore.Dist T :=
    mapDist swapMS (avgExtTargetDist (σ := Seed) (γ := Seed) J)
  let Ψ₃ : (((Fin (k - i) → Fin n → Bool) × Msg) × Seed) × Seed → T :=
    fun q => ((tailSuffix hi q.1.1.1, q.1.1.2), (q.1.2, q.2))
  let D₄ : NisanZuckermanExtractorCore.Dist T := mapDist Ψ₃ (prodDist realPrev (unifDist Seed))
  -- Step 1: Data processing `Φ : T → OutA × Seed` maps `D₁ ↦ realNext` and `D₄ ↦ idealNext`.
  let Φ : T → OutA × Seed := fun q => (combine q.1.1 q.1.2 q.2.1, q.2.2)
  have hPhi1 : mapDist Φ D₁ = realNext := by
    dsimp only [D₁, realPrev, realNext]
    rw [mapDist_comp, mapDist_comp]
    congr 1; funext ⟨a₀, xs⟩
    dsimp only [Φ, Ψ₁]
    have htail : tailSuffix hi (suffixInputs xs i) = suffixInputs xs (i + 1) := by
      funext j; dsimp only [tailSuffix, suffixInputs]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hhead : headSuffix hi (suffixInputs xs i) = xs ⟨i, hi⟩ := by
      dsimp only [headSuffix, suffixInputs]; congr 1
    rw [composedPrefix_succ, htail, hhead]
  have hPhi4 : mapDist Φ D₄ = idealNext := by
    dsimp only [D₄, realPrev, idealNext]
    rw [mapDist_comp]
    let f4 : ((Fin (k - i) → Fin n → Bool) × Msg) × Seed → OutA :=
      fun x => combine (tailSuffix hi x.1.1) x.1.2 x.2
    have hcomp : (fun q : (((Fin (k - i) → Fin n → Bool) × Msg) × Seed) × Seed => Φ (Ψ₃ q)) =
        (fun q => (f4 q.1, q.2)) := rfl
    rw [hcomp, mapDist_prod_fst_keep_snd f4]
    congr 1
    rw [mapDist_comp]
    congr 1; funext ⟨a₀, xs⟩
    dsimp only [f4]
    have htail : tailSuffix hi (suffixInputs xs i) = suffixInputs xs (i + 1) := by
      funext j; dsimp only [tailSuffix, suffixInputs]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [htail]
  -- Step 2: `tvDist D₁ D₂ ≤ tvDist realPrev idealPrev` by data processing (`Ψ₁`).
  have h12 : tvDist D₁ D₂ ≤ tvDist realPrev idealPrev := tvDist_mapDist_le Ψ₁ realPrev idealPrev
  -- Step 3: `D₂ = mapDist swapMS (avgExtJointDist Ext J)` and `tvDist D₂ D₃ ≤ ε + γ` (Lem 12 + 14).
  have hD₂_eq : D₂ = mapDist swapMS (avgExtJointDist Ext J) := by
    dsimp only [D₂, idealPrev, avgExtJointDist, J]
    rw [mapDist_comp, mapDist_comp_prod_fst, mapDist_comp_prod_fst]
    congr 1; funext ⟨⟨a₀, xs⟩, s⟩
    dsimp only [Ψ₁, swapMS, Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply,
      Prod.map_apply, Prod.swap_prod_mk]
    have htail : tailSuffix hi (suffixInputs xs i) = suffixInputs xs (i + 1) := by
      funext j; dsimp only [tailSuffix, suffixInputs]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hhead : headSuffix hi (suffixInputs xs i) = xs ⟨i, hi⟩ := by
      dsimp only [headSuffix, suffixInputs]; congr 1
    rw [htail, hhead]; rfl
  have hAvgJ : HasAvgMinEntropyRat J (γ / (2 : ℚ) ^ t) := by
    have hcard_msg : Fintype.card Msg ≤ 2 ^ P.msgLen := by
      dsimp only [Msg]; rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hL12 := gr14_lemma12_le_two_pow J hcard_msg
    have hdrop : mapDist (fun q : (Fin n → Bool) × (Msg × Suf) => (q.1, q.2.2)) J =
        prodDist (unifDist (Fin n → Bool)) (unifDist Suf) := by
      dsimp only [J]
      rw [mapDist_comp]
      have hign := mapDist_ignore_fst_unif (α := Fin m → Bool)
        (fun xs : Fin k → Fin n → Bool => (xs ⟨i, hi⟩, suffixInputs xs (i + 1)))
      rw [hign]
      exact mapDist_head_suffix_unif i hi
    rw [hdrop] at hL12
    have hunif_avg := avgMaxProb_prodDist_unif (α := Fin n → Bool) (unifDist Suf)
    have hcard_n : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    rw [hcard_n] at hunif_avg
    have h1 : avgMaxProb J ≤ (2 : ℚ) ^ P.msgLen * ((2 : ℚ) ^ n)⁻¹ :=
      le_trans hL12 (mul_le_mul_of_nonneg_left hunif_avg (by positivity))
    have h2 : (2 : ℚ) ^ P.msgLen * ((2 : ℚ) ^ n)⁻¹ ≤ γ / (2 : ℚ) ^ t := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_trans h1 h2
  have h23 : tvDist D₂ D₃ ≤ ε + γ := by
    rw [hD₂_eq]
    dsimp only [D₃]
    rw [tvDist_mapDist_equiv swapMS]
    exact gr14_lemma14_dyadic Ext hε hExt J hAvgJ
  -- Step 4: `tvDist D₃ D₄ ≤ tvDist realPrev idealPrev` by data processing (`Ψ₃`).
  have hD₃_eq : D₃ = mapDist Ψ₃ (prodDist idealPrev (unifDist Seed)) := by
    dsimp only [D₃, avgExtTargetDist, idealPrev, J]
    have hmar : marginalSnd (mapDist (fun p : Ω =>
        (p.2 ⟨i, hi⟩, (P.msgAt p.1 p.2 i (Nat.le_of_lt hi), suffixInputs p.2 (i + 1))))
        (unifDist Ω)) =
      mapDist (fun p : Ω => (P.msgAt p.1 p.2 i (Nat.le_of_lt hi), suffixInputs p.2 (i + 1)))
        (unifDist Ω) := by
      unfold marginalSnd; rw [mapDist_comp]
    rw [hmar, ← prodDist_unif (α := Seed) (β := Seed)]
    have hms : mapDist (Prod.swap : Msg × Suf → Suf × Msg)
        (mapDist (fun p : Ω => (P.msgAt p.1 p.2 i (Nat.le_of_lt hi), suffixInputs p.2 (i + 1)))
          (unifDist Ω)) =
      mapDist (fun p : Ω => (suffixInputs p.2 (i + 1), P.msgAt p.1 p.2 i (Nat.le_of_lt hi)))
        (unifDist Ω) := by
      rw [mapDist_comp]; rfl
    have hlhs : mapDist swapMS (prodDist
        (mapDist (fun p : Ω => (P.msgAt p.1 p.2 i (Nat.le_of_lt hi), suffixInputs p.2 (i + 1)))
          (unifDist Ω)) (prodDist (unifDist Seed) (unifDist Seed))) =
      prodDist (mapDist (fun p : Ω => (suffixInputs p.2 (i + 1),
          P.msgAt p.1 p.2 i (Nat.le_of_lt hi))) (unifDist Ω))
        (prodDist (unifDist Seed) (unifDist Seed)) := by
      have hswap := mapDist_prod_both (Prod.swap : Msg × Suf → Suf × Msg)
        (id : Seed × Seed → Seed × Seed)
        (mapDist (fun p : Ω => (P.msgAt p.1 p.2 i (Nat.le_of_lt hi), suffixInputs p.2 (i + 1)))
          (unifDist Ω))
        (prodDist (unifDist Seed) (unifDist Seed))
      rw [mapDist_id, hms] at hswap
      exact hswap
    rw [hlhs]
    symm
    let stepTail : (Fin (k - i) → Fin n → Bool) × Msg → Suf × Msg :=
      fun sm => (tailSuffix hi sm.1, sm.2)
    have hrhs := mapDist_assoc_prodDist stepTail
      (mapDist (fun p : Ω => (suffixInputs p.2 i, P.msgAt p.1 p.2 i (Nat.le_of_lt hi)))
        (unifDist Ω)) (unifDist Seed) (unifDist Seed)
    rw [show Ψ₃ = fun q => (stepTail q.1.1, (q.1.2, q.2)) from rfl, hrhs]
    congr 1
    rw [mapDist_comp]
    congr 1; funext ⟨a₀, xs⟩
    dsimp only [stepTail]
    have htail : tailSuffix hi (suffixInputs xs i) = suffixInputs xs (i + 1) := by
      funext j; dsimp only [tailSuffix, suffixInputs]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [htail]
  have h34 : tvDist D₃ D₄ ≤ tvDist realPrev idealPrev := by
    rw [hD₃_eq, tvDist_symm]
    dsimp only [D₄]
    refine le_trans (tvDist_mapDist_le Ψ₃ _ _) ?_
    rw [tvDist_prodDist_right]
  -- Combine by triangle inequality and data processing `Φ`.
  rw [← hPhi1, ← hPhi4]
  calc
    tvDist (mapDist Φ D₁) (mapDist Φ D₄) ≤ tvDist D₁ D₄ := tvDist_mapDist_le Φ D₁ D₄
    _ ≤ tvDist D₁ D₂ + tvDist D₂ D₄ := tvDist_triangle D₁ D₂ D₄
    _ ≤ tvDist D₁ D₂ + (tvDist D₂ D₃ + tvDist D₃ D₄) :=
          add_le_add le_rfl (tvDist_triangle D₂ D₃ D₄)
    _ ≤ (ε + γ) + 2 * tvDist realPrev idealPrev := by linarith

/-- **GR14 Lemma 16 Induction Invariant:** for every `0 ≤ i ≤ k`,
`tvDist (A_{i+1..}, M_i, Ext^(i)) (A_{i+1..}, M_i, U) ≤ (2 ^ i - 1) * (ε + γ)`. -/
theorem gr14_lemma16_induction {m n k : Nat} {Out : Type}
    [Fintype Out] [DecidableEq Out]
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    {t : Nat} {ε γ : ℚ} (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext t ε)
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) Out (composedExt Ext k))
    (hlen : (2 : ℚ) ^ P.msgLen * (2 : ℚ) ^ t ≤ (2 : ℚ) ^ n * γ) :
    ∀ (i : Nat) (hi : i ≤ k),
      let Ω := (Fin m → Bool) × (Fin k → Fin n → Bool)
      tvDist
        (mapDist (fun p : Ω =>
          ((suffixInputs p.2 i, P.msgAt p.1 p.2 i hi), composedPrefix Ext p.1 p.2 i hi))
          (unifDist Ω))
        (prodDist
          (mapDist (fun p : Ω => (suffixInputs p.2 i, P.msgAt p.1 p.2 i hi)) (unifDist Ω))
          (unifDist (Fin m → Bool))) ≤
        ((2 ^ i - 1 : Nat) : ℚ) * (ε + γ)
  | 0, _ => by
      dsimp only
      have heq :
          mapDist (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            ((suffixInputs p.2 0, P.msgAt p.1 p.2 0 (Nat.zero_le k)),
              composedPrefix Ext p.1 p.2 0 (Nat.zero_le k)))
            (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool))) =
          prodDist
            (mapDist (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
              (suffixInputs p.2 0, P.msgAt p.1 p.2 0 (Nat.zero_le k)))
              (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool))))
            (unifDist (Fin m → Bool)) := by
        let g : (Fin k → Fin n → Bool) → (Fin (k - 0) → Fin n → Bool) × (Fin P.msgLen → Bool) :=
          fun xs => (suffixInputs xs 0, fun _ => false)
        have hl : (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            ((suffixInputs p.2 0, P.msgAt p.1 p.2 0 (Nat.zero_le k)),
              composedPrefix Ext p.1 p.2 0 (Nat.zero_le k))) =
            fun p => (g p.2, p.1) := rfl
        have hr : (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            (suffixInputs p.2 0, P.msgAt p.1 p.2 0 (Nat.zero_le k))) =
            fun p => g p.2 := rfl
        rw [hl, hr, mapDist_indep_fst_unif g, mapDist_ignore_fst_unif g]
      rw [heq, tvDist_self]
      norm_num
  | i + 1, hi => by
      have ih := gr14_lemma16_induction Ext hε hExt P hlen i (Nat.le_of_lt hi)
      let comb : (Fin (k - (i + 1)) → Fin n → Bool) → (Fin P.msgLen → Bool) → (Fin m → Bool) →
          (Fin (k - (i + 1)) → Fin n → Bool) × (Fin P.msgLen → Bool) :=
        fun suf msg v => (suf, P.send ⟨i, hi⟩ suf msg (fun zs => composedFn Ext (k - i) v zs))
      have hstep := gr14_lemma16_one_step Ext hε hExt P hlen i hi comb
      have hcomb_eq : ∀ (p : (Fin m → Bool) × (Fin k → Fin n → Bool)),
          comb (suffixInputs p.2 (i + 1)) (P.msgAt p.1 p.2 i (Nat.le_of_lt hi))
            (composedPrefix Ext p.1 p.2 i (Nat.le_of_lt hi)) =
          (suffixInputs p.2 (i + 1), P.msgAt p.1 p.2 (i + 1) hi) := by
        intro ⟨a₀, xs⟩
        dsimp only [comb]
        rw [P.msgAt_succ_composed a₀ xs i hi]
      have hl :
          mapDist (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            (comb (suffixInputs p.2 (i + 1)) (P.msgAt p.1 p.2 i (Nat.le_of_lt hi))
              (composedPrefix Ext p.1 p.2 i (Nat.le_of_lt hi)),
              composedPrefix Ext p.1 p.2 (i + 1) hi))
            (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool))) =
          mapDist (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            ((suffixInputs p.2 (i + 1), P.msgAt p.1 p.2 (i + 1) hi),
              composedPrefix Ext p.1 p.2 (i + 1) hi))
            (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool))) := by
        congr 1; funext p; rw [hcomb_eq p]
      have hr :
          mapDist (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            comb (suffixInputs p.2 (i + 1)) (P.msgAt p.1 p.2 i (Nat.le_of_lt hi))
              (composedPrefix Ext p.1 p.2 i (Nat.le_of_lt hi)))
            (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool))) =
          mapDist (fun p : (Fin m → Bool) × (Fin k → Fin n → Bool) =>
            (suffixInputs p.2 (i + 1), P.msgAt p.1 p.2 (i + 1) hi))
            (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool))) := by
        congr 1; funext p; exact hcomb_eq p
      dsimp only at hstep ih ⊢
      rw [hl, hr] at hstep
      have hpow_nat : 1 + 2 * (2 ^ i - 1) = 2 ^ (i + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hpow_q : (1 : ℚ) + 2 * ((2 ^ i - 1 : Nat) : ℚ) = ((2 ^ (i + 1) - 1 : Nat) : ℚ) := by
        exact_mod_cast hpow_nat
      calc
        tvDist _ _ ≤ (ε + γ) + 2 * tvDist _ _ := hstep
        _ ≤ (ε + γ) + 2 * (((2 ^ i - 1 : Nat) : ℚ) * (ε + γ)) := by linarith
        _ = ((1 : ℚ) + 2 * ((2 ^ i - 1 : Nat) : ℚ)) * (ε + γ) := by ring
        _ = ((2 ^ (i + 1) - 1 : Nat) : ℚ) * (ε + γ) := by rw [hpow_q]

/-- **GR14 Lemma 16 (`PCSE` Output Indistinguishability):**
Let `Ext^(k)_S` be a `(t, ε)` projection of a composed strong extractor (`S` injective, `k ≥ 1`),
and let `P` be a conservative one-way unicast protocol wrt `Ext^(k)` with
`2 ^ P.msgLen * 2 ^ t ≤ 2 ^ n * γ`. Then
`tvDist (P.eval hk, Ext^(k)_S) (P.eval hk, U') ≤ (2 ^ k - 1) * (ε + γ) ≤ 2 ^ (k + 1) * (ε + γ)`. -/
theorem gr14_lemma16_pcse_hybrid {m m' n k : Nat} (hk : 0 < k)
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    (S : Fin m' → Fin m) (hS : Function.Injective S)
    {t : Nat} {ε γ : ℚ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hExt : IsStrongExtractor Ext t ε)
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) (Fin m' → Bool)
      (composedExt Ext k))
    (hlen : (2 : ℚ) ^ P.msgLen * (2 : ℚ) ^ t ≤ (2 : ℚ) ^ n * γ) :
    let Ω := (Fin m → Bool) × (Fin k → Fin n → Bool)
    tvDist
      (mapDist (fun p : Ω => (P.eval hk p.1 p.2, projBits S (composedExt Ext k p.1 p.2)))
        (unifDist Ω))
      (prodDist
        (mapDist (fun p : Ω => P.eval hk p.1 p.2) (unifDist Ω))
        (unifDist (Fin m' → Bool))) ≤
      (2 : ℚ) ^ (k + 1) * (ε + γ) := by
  intro Ω
  have hi : (k - 1) + 1 ≤ k := by omega
  have hprev := gr14_lemma16_induction Ext hε hExt P hlen (k - 1) (by omega)
  let comb : (Fin (k - ((k - 1) + 1)) → Fin n → Bool) → (Fin P.msgLen → Bool) → (Fin m → Bool) →
      (Fin m' → Bool) :=
    fun _ msg v => P.output msg (fun zs => composedFn Ext (k - (k - 1)) v zs)
  have hstep := gr14_lemma16_one_step Ext hε hExt P hlen (k - 1) hi comb
  have hcomb_eq : ∀ p : Ω,
      comb (suffixInputs p.2 ((k - 1) + 1)) (P.msgAt p.1 p.2 (k - 1) (by omega))
        (composedPrefix Ext p.1 p.2 (k - 1) (by omega)) = P.eval hk p.1 p.2 := by
    intro ⟨a₀, xs⟩
    dsimp only [comb]
    exact (P.eval_composed hk a₀ xs).symm
  have hpref_eq : ∀ p : Ω,
      composedPrefix Ext p.1 p.2 ((k - 1) + 1) hi = composedExt Ext k p.1 p.2 := by
    intro ⟨a₀, xs⟩
    have hcast : ∀ (a b : Nat) (hab : a = b) (h1 : a ≤ k) (h2 : b ≤ k),
        composedPrefix Ext a₀ xs a h1 = composedPrefix Ext a₀ xs b h2 := by
      intro a b hab _ _; subst hab; rfl
    exact hcast ((k - 1) + 1) k (by omega) hi le_rfl
  -- Push the unprojected `(P.eval, Ext^(k))` bound through `(id, projBits S)`.
  let projPair : (Fin m' → Bool) × (Fin m → Bool) → (Fin m' → Bool) × (Fin m' → Bool) :=
    fun q => (q.1, projBits S q.2)
  have hmap1 :
      mapDist projPair (mapDist (fun p : Ω =>
        (comb (suffixInputs p.2 ((k - 1) + 1)) (P.msgAt p.1 p.2 (k - 1) (by omega))
          (composedPrefix Ext p.1 p.2 (k - 1) (by omega)),
          composedPrefix Ext p.1 p.2 ((k - 1) + 1) hi)) (unifDist Ω)) =
      mapDist (fun p : Ω => (P.eval hk p.1 p.2, projBits S (composedExt Ext k p.1 p.2)))
        (unifDist Ω) := by
    rw [mapDist_comp]
    congr 1; funext p
    dsimp only [projPair]
    rw [hcomb_eq p, hpref_eq p]
  have hmap2 :
      mapDist projPair (prodDist
        (mapDist (fun p : Ω =>
          comb (suffixInputs p.2 ((k - 1) + 1)) (P.msgAt p.1 p.2 (k - 1) (by omega))
            (composedPrefix Ext p.1 p.2 (k - 1) (by omega))) (unifDist Ω))
        (unifDist (Fin m → Bool))) =
      prodDist (mapDist (fun p : Ω => P.eval hk p.1 p.2) (unifDist Ω))
        (unifDist (Fin m' → Bool)) := by
    have hp := mapDist_prod_both (id : (Fin m' → Bool) → (Fin m' → Bool)) (projBits S)
      (mapDist (fun p : Ω =>
        comb (suffixInputs p.2 ((k - 1) + 1)) (P.msgAt p.1 p.2 (k - 1) (by omega))
          (composedPrefix Ext p.1 p.2 (k - 1) (by omega))) (unifDist Ω))
      (unifDist (Fin m → Bool))
    rw [mapDist_id, mapDist_projBits_unif_of_injective S hS] at hp
    rw [show projPair = fun q => (id q.1, projBits S q.2) from rfl, hp]
    congr 2; funext p; exact hcomb_eq p
  have hpow_le : (1 : ℚ) + 2 * ((2 ^ (k - 1) - 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
    have h1 : 1 + 2 * (2 ^ (k - 1) - 1) ≤ 2 ^ (k + 1) := by
      have hge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have h2k : 2 ^ (k - 1) * 2 = 2 ^ k := by
        rw [← Nat.pow_succ]; congr 1; omega
      have h2k1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    exact_mod_cast h1
  dsimp only at hstep hprev
  rw [← hmap1, ← hmap2]
  calc
    tvDist (mapDist projPair _) (mapDist projPair _)
        ≤ tvDist _ _ := tvDist_mapDist_le projPair _ _
    _ ≤ (ε + γ) + 2 * tvDist _ _ := hstep
    _ ≤ (ε + γ) + 2 * (((2 ^ (k - 1) - 1 : Nat) : ℚ) * (ε + γ)) := by linarith
    _ = ((1 : ℚ) + 2 * ((2 ^ (k - 1) - 1 : Nat) : ℚ)) * (ε + γ) := by ring
    _ ≤ (2 : ℚ) ^ (k + 1) * (ε + γ) := mul_le_mul_of_nonneg_right hpow_le (by linarith)

/-- Exact coincidence probability against an independent uniform output `U` on `α`:
`probEvent (prodDist D (unifDist α)) (fun q => decide (q.1 = q.2)) = 1 / |α|`. -/
private theorem probEvent_eq_indep_unif {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (D : NisanZuckermanExtractorCore.Dist α) :
    probEvent (prodDist D (unifDist α)) (fun q : α × α => decide (q.1 = q.2)) =
      (Fintype.card α : ℚ)⁻¹ := by
  unfold probEvent prodDist unifDist
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : α,
      (∑ b : α, if decide (a = b) = true then D.p a * (Fintype.card α : ℚ)⁻¹ else 0) =
      D.p a * (Fintype.card α : ℚ)⁻¹ := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  simp_rw [hrow, ← Finset.sum_mul, D.sum_one, one_mul]

/-- **GR14 Theorem 17 (Pure-`ℚ` Exponential Form):**
Let `Ext^(k)_S` be a `(t₀, ε)` PCSE (`k ≥ 1`, `S` injective, `0 ≤ ε`), and let `P` be a
conservative one-way unicast protocol wrt `Ext^(k)` computing `Ext^(k)_S` with bias `δ > 0`
(`ε < δ / 2 ^ (k + 2)`). Then `(2 : ℚ) ^ n * δ < (2 : ℚ) ^ (P.msgLen + t₀ + k + 2)`. -/
theorem gr14_theorem17_pcse_unicast_lb_rat {m m' n k : Nat} (hk : 0 < k)
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    (S : Fin m' → Fin m) (hS : Function.Injective S)
    {t₀ : Nat} {ε δ : ℚ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hExt : IsStrongExtractor Ext t₀ ε)
    (hε_lt : ε < δ / (2 : ℚ) ^ (k + 2))
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) (Fin m' → Bool)
      (composedExt Ext k))
    (hbias : (1 : ℚ) / (2 : ℚ) ^ m' + δ ≤
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
        (fun p => decide (P.eval hk p.1 p.2 = projBits S (composedExt Ext k p.1 p.2)))) :
    (2 : ℚ) ^ n * δ < (2 : ℚ) ^ (P.msgLen + t₀ + k + 2) := by
  by_contra hnot
  push Not at hnot
  let γ : ℚ := δ / (2 : ℚ) ^ (k + 2)
  have hγ : 0 ≤ γ := by positivity
  have hlen : (2 : ℚ) ^ P.msgLen * (2 : ℚ) ^ t₀ ≤ (2 : ℚ) ^ n * γ := by
    dsimp only [γ]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hpow : (2 : ℚ) ^ P.msgLen * (2 : ℚ) ^ t₀ * (2 : ℚ) ^ (k + 2) =
        (2 : ℚ) ^ (P.msgLen + t₀ + k + 2) := by
      rw [pow_add, pow_add, pow_add]; ring
    rw [hpow]
    exact hnot
  have hL16 := gr14_lemma16_pcse_hybrid hk Ext S hS hε hγ hExt P hlen
  let Ω := (Fin m → Bool) × (Fin k → Fin n → Bool)
  let eqTest : (Fin m' → Bool) × (Fin m' → Bool) → Bool := fun q => decide (q.1 = q.2)
  have hdist := abs_probEvent_sub_le_tvDist
    (mapDist (fun p : Ω => (P.eval hk p.1 p.2, projBits S (composedExt Ext k p.1 p.2)))
      (unifDist Ω))
    (prodDist (mapDist (fun p : Ω => P.eval hk p.1 p.2) (unifDist Ω))
      (unifDist (Fin m' → Bool))) eqTest
  rw [probEvent_mapDist, probEvent_eq_indep_unif] at hdist
  have hcard : (Fintype.card (Fin m' → Bool) : ℚ)⁻¹ = (1 : ℚ) / (2 : ℚ) ^ m' := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_div]; norm_cast
  rw [hcard] at hdist
  have hδ_le_tv : δ ≤ tvDist
      (mapDist (fun p : Ω => (P.eval hk p.1 p.2, projBits S (composedExt Ext k p.1 p.2)))
        (unifDist Ω))
      (prodDist (mapDist (fun p : Ω => P.eval hk p.1 p.2) (unifDist Ω))
        (unifDist (Fin m' → Bool))) := by
    have hsub := (abs_le.mp hdist).2
    dsimp only [eqTest] at hsub
    linarith
  have htv_lt : (2 : ℚ) ^ (k + 1) * (ε + γ) < δ := by
    have hsum_lt : ε + γ < 2 * γ := by linarith
    have h1 : (2 : ℚ) ^ (k + 1) * (ε + γ) < (2 : ℚ) ^ (k + 1) * (2 * γ) :=
      mul_lt_mul_of_pos_left hsum_lt (by positivity)
    have h2 : (2 : ℚ) ^ (k + 1) * (2 * γ) = δ := by
      dsimp only [γ]
      have hp : (2 : ℚ) ^ (k + 2) = (2 : ℚ) ^ (k + 1) * 2 := pow_succ (2 : ℚ) (k + 1)
      rw [hp]
      have hne : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  dsimp only at hL16
  linarith

/-- **GR14 Theorem 17 (Dyadic `ℕ` Form):** for `δ = 1 / 2 ^ d`,
`n < P.msgLen + t₀ + k + d + 2`, i.e., `n - t₀ - k - d - 1 ≤ P.msgLen`. -/
theorem gr14_theorem17_pcse_unicast_lb_dyadic {m m' n k d : Nat} (hk : 0 < k)
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    (S : Fin m' → Fin m) (hS : Function.Injective S)
    {t₀ : Nat} {ε : ℚ} (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext t₀ ε)
    (hε_lt : ε < ((1 : ℚ) / (2 : ℚ) ^ d) / (2 : ℚ) ^ (k + 2))
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) (Fin m' → Bool)
      (composedExt Ext k))
    (hbias : (1 : ℚ) / (2 : ℚ) ^ m' + (1 : ℚ) / (2 : ℚ) ^ d ≤
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
        (fun p => decide (P.eval hk p.1 p.2 = projBits S (composedExt Ext k p.1 p.2)))) :
    n < P.msgLen + t₀ + k + d + 2 := by
  have hrat := gr14_theorem17_pcse_unicast_lb_rat hk Ext S hS hε (by positivity)
    hExt hε_lt P hbias
  have hmul : (2 : ℚ) ^ n < (2 : ℚ) ^ (P.msgLen + t₀ + k + d + 2) := by
    have h1 := mul_lt_mul_of_pos_right hrat (by positivity : (0 : ℚ) < (2 : ℚ) ^ d)
    have hl : (2 : ℚ) ^ n * ((1 : ℚ) / (2 : ℚ) ^ d) * (2 : ℚ) ^ d = (2 : ℚ) ^ n := by
      have hne : (2 : ℚ) ^ d ≠ 0 := by positivity
      field_simp [hne]
    have hr : (2 : ℚ) ^ (P.msgLen + t₀ + k + 2) * (2 : ℚ) ^ d =
        (2 : ℚ) ^ (P.msgLen + t₀ + k + d + 2) := by
      rw [← pow_add]; congr 1; omega
    rwa [hl, hr] at h1
  by_contra hge
  push Not at hge
  have hpow : (2 : ℚ) ^ (P.msgLen + t₀ + k + d + 2) ≤ (2 : ℚ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hge
  linarith

/-- **GR14 Theorem 17 (Literal Real-Logarithmic Form):**
`L(P) > n - t₀ - k - log₂(1 / δ) - 2` over `ℝ`. -/
theorem gr14_theorem17_pcse_unicast_lb_log {m m' n k : Nat} (hk : 0 < k)
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    (S : Fin m' → Fin m) (hS : Function.Injective S)
    {t₀ : Nat} {ε δ : ℚ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hExt : IsStrongExtractor Ext t₀ ε)
    (hε_lt : ε < δ / (2 : ℚ) ^ (k + 2))
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) (Fin m' → Bool)
      (composedExt Ext k))
    (hbias : (1 : ℚ) / (2 : ℚ) ^ m' + δ ≤
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
        (fun p => decide (P.eval hk p.1 p.2 = projBits S (composedExt Ext k p.1 p.2)))) :
    (n : ℝ) - (t₀ : ℝ) - (k : ℝ) - Real.logb 2 (1 / (δ : ℝ)) - 2 < (P.msgLen : ℝ) := by
  have hrat := gr14_theorem17_pcse_unicast_lb_rat hk Ext S hS hε hδ hExt hε_lt P hbias
  have hreal : (2 : ℝ) ^ n * (δ : ℝ) < (2 : ℝ) ^ (P.msgLen + t₀ + k + 2) := by
    exact_mod_cast hrat
  have hδr : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_mul (by positivity) (ne_of_gt hδr), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, mul_one] at hlog
  have hinv : Real.logb 2 (1 / (δ : ℝ)) = -Real.logb 2 (δ : ℝ) := by
    rw [one_div, Real.logb_inv]
  push_cast at hlog
  linarith

/-- **GR14 Theorem 17 Single-Bit (`firstBit`) Specialization:**
Every conservative one-way unicast protocol computing `firstBit hm (composedExt Ext k a₀ xs)` with
bias `δ = 1 / 2 ^ d` satisfies `n < P.msgLen + t₀ + k + d + 2`. -/
theorem gr14_theorem17_firstBit_unicast_lb_dyadic {m n k d : Nat} (hm : 0 < m) (hk : 0 < k)
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool))
    {t₀ : Nat} {ε : ℚ} (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext t₀ ε)
    (hε_lt : ε < ((1 : ℚ) / (2 : ℚ) ^ d) / (2 : ℚ) ^ (k + 2))
    (P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) Bool (composedExt Ext k))
    (hbias : (1 : ℚ) / 2 + (1 : ℚ) / (2 : ℚ) ^ d ≤
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
        (fun p => decide (P.eval hk p.1 p.2 = firstBit hm (composedExt Ext k p.1 p.2)))) :
    n < P.msgLen + t₀ + k + d + 2 := by
  let S : Fin 1 → Fin m := fun _ => ⟨0, hm⟩
  have hS : Function.Injective S := fun a b _ => by fin_cases a; fin_cases b; rfl
  let P1 : ConservativeUnicastProtocol k (Fin m → Bool) (Fin n → Bool) (Fin 1 → Bool)
      (composedExt Ext k) :=
    { msgLen := P.msgLen
      send := P.send
      output := fun msg pf _ => P.output msg pf }
  have hmsg_eq : ∀ b xs i (hi : i ≤ k), P1.msgAt b xs i hi = P.msgAt b xs i hi := by
    intro b xs i hi
    induction i with
    | zero => rfl
    | succ i ih =>
        dsimp only [ConservativeUnicastProtocol.msgAt]
        rw [ih (Nat.le_of_lt hi)]
  have heval_eq : ∀ b xs,
      decide (P1.eval hk b xs = projBits S (composedExt Ext k b xs)) =
      decide (P.eval hk b xs = firstBit hm (composedExt Ext k b xs)) := by
    intro b xs
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have h0 := congrFun h 0
      dsimp only [ConservativeUnicastProtocol.eval, P1, projBits, firstBit, S] at h0 ⊢
      rw [hmsg_eq] at h0
      exact h0
    · intro h
      funext j
      fin_cases j
      dsimp only [ConservativeUnicastProtocol.eval, P1, projBits, firstBit, S] at h ⊢
      rw [hmsg_eq]
      exact h
  have hbias1 : (1 : ℚ) / (2 : ℚ) ^ 1 + (1 : ℚ) / (2 : ℚ) ^ d ≤
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
        (fun p => decide (P1.eval hk p.1 p.2 = projBits S (composedExt Ext k p.1 p.2))) := by
    have hprob :
        probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
          (fun p => decide (P1.eval hk p.1 p.2 = projBits S (composedExt Ext k p.1 p.2))) =
        probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin n → Bool)))
          (fun p => decide (P.eval hk p.1 p.2 = firstBit hm (composedExt Ext k p.1 p.2))) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun p _ => by simp only [heval_eq p.1 p.2]
    rw [hprob, pow_one]
    exact hbias
  exact gr14_theorem17_pcse_unicast_lb_dyadic hk Ext S hS hε hExt hε_lt P1 hbias1

end Lemma16AndTheorem17

/-! ## Section 2: Anti-Lexicographic (`colex`) Order & Prefix Monotonicity (`GR14 §4`) -/

section ColexOrder

/-- Canonical representation of a `k`-element subset of `Fin t` as a strictly decreasing tuple
`s 0 > s 1 > … > s (k - 1)` (GR14 §4, p. 701). -/
abbrev DecKTuple (t k : Nat) : Type :=
  { s : Fin k → Fin t // StrictAnti s }

/-- Underlying `Finset (Fin t)` of a strictly decreasing `k`-tuple. -/
def tupleSet {t k : Nat} (A : DecKTuple t k) : Finset (Fin t) :=
  Finset.univ.image A.1

/-- `tupleSet A` has exact cardinality `k`. -/
theorem card_tupleSet {t k : Nat} (A : DecKTuple t k) : (tupleSet A).card = k := by
  unfold tupleSet
  rw [Finset.card_image_of_injective _ A.2.injective, Finset.card_univ, Fintype.card_fin]

/-- Bijection between `DecKTuple t k` and `k`-element subsets of `Fin t`. -/
def decKTupleEquivPowersetCard (t k : Nat) :
    DecKTuple t k ≃ { S : Finset (Fin t) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin t)) } where
  toFun A := ⟨tupleSet A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_tupleSet A⟩⟩
  invFun S :=
    have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    let emb := S.1.orderEmbOfFin hcard
    ⟨fun i => emb i.rev, fun i j hij => emb.strictMono (Fin.rev_lt_rev.mpr hij)⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    have hcard : (tupleSet A).card = k := card_tupleSet A
    -- `A ∘ Fin.rev` is a strictly increasing embedding `Fin k ↪o Fin t` with range `tupleSet A`.
    let eA : Fin k ↪o Fin t :=
      OrderEmbedding.ofStrictMono (fun j => A.1 j.rev) fun j₁ j₂ hj =>
        A.2 (Fin.rev_lt_rev.mpr hj)
    have hrange : Set.range eA = (tupleSet A : Set (Fin t)) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, tupleSet, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j.rev, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.rev, by change A.1 j.rev.rev = A.1 j; rw [Fin.rev_rev]⟩
    have heq := Finset.orderEmbOfFin_unique' (s := tupleSet A) hcard (f := eA)
      (fun j => by
        rw [← Finset.mem_coe, ← hrange]
        exact Set.mem_range_self j)
    have hval := congrFun (congrArg DFunLike.coe heq) i.rev
    dsimp only
    rw [← hval]
    exact congrArg A.1 (Fin.rev_rev i)
  right_inv S := by
    apply Subtype.ext
    have hcard : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    ext x
    simp only [tupleSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S.1 hcard i.rev
    · intro hx
      have hmem : x ∈ Set.range (S.1.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j.rev, by simp⟩

/-- Exact cardinality `Fintype.card (DecKTuple t k) = Nat.choose t k`. -/
theorem card_decKTuple (t k : Nat) : Fintype.card (DecKTuple t k) = Nat.choose t k := by
  rw [Fintype.card_congr (decKTupleEquivPowersetCard t k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Anti-lexicographic (`colex`) strict order on `DecKTuple t k`: lexicographic comparison of
strictly decreasing tuples `A 0 > A 1 > … > A (k - 1)`. -/
def colexLt {t k : Nat} (A B : DecKTuple t k) : Prop :=
  ∃ r : Fin k, (∀ j : Fin k, j < r → A.1 j = B.1 j) ∧ A.1 r < B.1 r

/-- Non-strict anti-lexicographic order `A ≤_{colex} B`. -/
def colexLe {t k : Nat} (A B : DecKTuple t k) : Prop :=
  A = B ∨ colexLt A B

/-- Decidability of `colexLt`. -/
instance instDecidableColexLt (t k : Nat) : DecidableRel (colexLt (t := t) (k := k)) :=
  fun _ _ => by unfold colexLt; infer_instance

/-- Decidability of `colexLe`. -/
instance instDecidableColexLe (t k : Nat) : DecidableRel (colexLe (t := t) (k := k)) :=
  fun _ _ => by unfold colexLe; infer_instance

/-- `colexLt` is irreflexive. -/
theorem colexLt_irrefl {t k : Nat} (A : DecKTuple t k) : ¬ colexLt A A := by
  rintro ⟨r, _, hlt⟩; exact lt_irrefl _ hlt

/-- `colexLt` is transitive. -/
theorem colexLt_trans {t k : Nat} {A B C : DecKTuple t k}
    (hAB : colexLt A B) (hBC : colexLt B C) : colexLt A C := by
  rcases hAB with ⟨r₁, heq₁, hlt₁⟩
  rcases hBC with ⟨r₂, heq₂, hlt₂⟩
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · refine ⟨r₁, fun j hj => (heq₁ j hj).trans (heq₂ j (lt_trans hj h)), ?_⟩
    rw [← heq₂ r₁ h]; exact hlt₁
  · refine ⟨r₁, fun j hj => (heq₁ j hj).trans (heq₂ j hj), lt_trans hlt₁ hlt₂⟩
  · refine ⟨r₂, fun j hj => (heq₁ j (lt_trans hj h)).trans (heq₂ j hj), ?_⟩
    rw [heq₁ r₂ h]; exact hlt₂

/-- `colexLt` is trichotomous: distinct `DecKTuple`s are strictly comparable. -/
theorem colexLt_trichotomy {t k : Nat} (A B : DecKTuple t k) :
    colexLt A B ∨ A = B ∨ colexLt B A := by
  by_cases hEq : A = B
  · exact Or.inr (Or.inl hEq)
  · have hex : ∃ r : Fin k, A.1 r ≠ B.1 r := by
      by_contra hall; push Not at hall
      exact hEq (Subtype.ext (funext hall))
    let s : Finset (Fin k) := Finset.univ.filter fun r => A.1 r ≠ B.1 r
    have hsne : s.Nonempty := by
      obtain ⟨r, hr⟩ := hex
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r₀ := s.min' hsne
    have hr₀_mem : r₀ ∈ s := Finset.min'_mem s hsne
    have hr₀_ne : A.1 r₀ ≠ B.1 r₀ := (Finset.mem_filter.mp hr₀_mem).2
    have hpre : ∀ j : Fin k, j < r₀ → A.1 j = B.1 j := by
      intro j hj
      by_contra hne
      have hjm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact absurd (Finset.min'_le s j hjm) (not_le.mpr hj)
    rcases lt_or_gt_of_ne hr₀_ne with hlt | hgt
    · exact Or.inl ⟨r₀, hpre, hlt⟩
    · exact Or.inr (Or.inr ⟨r₀, fun j hj => (hpre j hj).symm, hgt⟩)

/-- Canonical `LinearOrder` on `DecKTuple t k` given by anti-lexicographic (`colex`) order. -/
@[instance_reducible]
def colexLinearOrder (t k : Nat) : LinearOrder (DecKTuple t k) where
  le := colexLe
  lt := colexLt
  le_refl A := Or.inl rfl
  le_trans A B C hAB hBC := by
    rcases hAB with rfl | h1
    · exact hBC
    · rcases hBC with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (colexLt_trans h1 h2)
  lt_iff_le_not_ge A B := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (hEq | hBA)
      · subst hEq; exact colexLt_irrefl _ h
      · exact colexLt_irrefl A (colexLt_trans h hBA)
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h
  le_antisymm A B hAB hBA := by
    rcases hAB with rfl | h1
    · rfl
    · rcases hBA with rfl | h2
      · rfl
      · exact False.elim (colexLt_irrefl A (colexLt_trans h1 h2))
  le_total A B := by
    rcases colexLt_trichotomy A B with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  toDecidableLE := instDecidableColexLe t k
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableColexLt t k

/-- **Equivalence with Symmetric-Difference Colex Order (`GR14 §4`, p. 700):**
`colexLt A B` holds iff the largest element of `symmDiff (tupleSet A) (tupleSet B)` lies in
`tupleSet B`. -/
theorem colexLt_iff_symmDiff_max_mem {t k : Nat} (A B : DecKTuple t k) :
    colexLt A B ↔
      ∃ m : Fin t, m ∈ symmDiff (tupleSet A) (tupleSet B) ∧
        (∀ x ∈ symmDiff (tupleSet A) (tupleSet B), x ≤ m) ∧ m ∈ tupleSet B := by
  constructor
  · rintro ⟨r, hpre, hlt⟩
    refine ⟨B.1 r, ?_, ?_, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
    · have hnotA : B.1 r ∉ tupleSet A := by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        rcases lt_trichotomy j r with hjr | rfl | hrj
        · have heq := hpre j hjr
          rw [heq] at hj
          exact ne_of_gt (B.2 hjr) hj
        · exact ne_of_lt hlt hj
        · exact not_lt_of_ge (le_of_lt (A.2 hrj)) (hj.symm ▸ hlt)
      exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, hnotA⟩)
    · intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hxA, hxnotB⟩ | ⟨hxB, hxnotA⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
        by_cases hjr : j < r
        · exfalso; apply hxnotB
          rw [hpre j hjr]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        · have hrj : r ≤ j := not_lt.mp hjr
          rcases eq_or_lt_of_le hrj with rfl | hlt_rj
          · exact le_of_lt hlt
          · exact le_of_lt (lt_trans (A.2 hlt_rj) hlt)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
        by_cases hjr : j < r
        · exfalso; apply hxnotA
          rw [← hpre j hjr]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        · have hrj : r ≤ j := not_lt.mp hjr
          rcases eq_or_lt_of_le hrj with rfl | hlt_rj
          · exact le_rfl
          · exact le_of_lt (B.2 hlt_rj)
  · rintro ⟨m, hm_sd, hm_max, hmB⟩
    rcases colexLt_trichotomy A B with h | rfl | hBA
    · exact h
    · simp at hm_sd
    · rcases hBA with ⟨r, hpre, hlt⟩
      have hA_sd : A.1 r ∈ symmDiff (tupleSet A) (tupleSet B) := by
        have hnotB : A.1 r ∉ tupleSet B := by
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          rcases lt_trichotomy j r with hjr | rfl | hrj
          · rw [hpre j hjr] at hj
            exact ne_of_gt (A.2 hjr) hj
          · exact ne_of_lt hlt hj
          · exact not_lt_of_ge (le_of_lt (B.2 hrj)) (hj.symm ▸ hlt)
        exact Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, hnotB⟩)
      have hle := hm_max (A.1 r) hA_sd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmB
      have hnotA : B.1 j ∉ tupleSet A := by
        rcases Finset.mem_symmDiff.mp hm_sd with ⟨hA, hnotB⟩ | ⟨_, hnotA⟩
        · exact False.elim (hnotB (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
        · exact hnotA
      by_cases hjr : j < r
      · exfalso; apply hnotA
        rw [hpre j hjr]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      · have hrj : r ≤ j := not_lt.mp hjr
        have hBj_le : B.1 j ≤ B.1 r := by
          rcases eq_or_lt_of_le hrj with rfl | hlt_rj
          · exact le_rfl
          · exact le_of_lt (B.2 hlt_rj)
        exact False.elim (not_lt_of_ge (le_trans hle hBj_le) hlt)

/-- **Colex Prefix-Containment Lemma (`GR14 §4` & `Appendix A`):**
If `T ≤_{colex} S` and `T` contains `S.1 u` for all `u < j`, then `T.1 u = S.1 u` for all `u < j`. -/
theorem colex_prefix_eq_of_mem {t k : Nat} {T S : DecKTuple t k}
    (hTS : colexLe T S) (j : Nat)
    (hmem : ∀ u : Fin k, u.val < j → S.1 u ∈ tupleSet T) :
    ∀ u : Fin k, u.val < j → T.1 u = S.1 u := by
  intro u hu
  induction hv : u.val using Nat.strong_induction_on generalizing u with
  | _ n ih =>
      have hpre : ∀ w : Fin k, w < u → T.1 w = S.1 w := by
        intro w hw
        exact ih w.val (hv ▸ hw) w (by omega) rfl
      have hTu_le : T.1 u ≤ S.1 u := by
        rcases hTS with rfl | ⟨r, hreq, hrlt⟩
        · exact le_rfl
        · rcases lt_trichotomy r u with hru | rfl | hur
          · exfalso
            have := hpre r hru
            exact ne_of_lt hrlt this
          · exact le_of_lt hrlt
          · exact le_of_eq (hreq u hur)
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hmem u hu)
      have hup : u ≤ p := by
        by_contra hpu
        have hlt : p < u := not_le.mp hpu
        have heq := hpre p hlt
        rw [hp] at heq
        exact ne_of_lt (S.2 hlt) heq
      have hSp_le : T.1 p ≤ T.1 u := by
        rcases eq_or_lt_of_le hup with rfl | hlt_up
        · exact le_rfl
        · exact le_of_lt (T.2 hlt_up)
      rw [hp] at hSp_le
      exact le_antisymm hTu_le hSp_le

/-- **Upward Colex Prefix-Invariance (`GR14 §4` Observation 3 & `Appendix A`):**
For any `T₁ <_{colex} T₂ ≤_{colex} S`, if `T₁` contains the top `j` elements `{S.1 0, …, S.1 (j-1)}`,
then `T₂` also satisfies `T₂.1 u = S.1 u` (and hence contains `{S.1 0, …, S.1 (j-1)}`). -/
theorem colex_prefix_invariance {t k : Nat} {T₁ T₂ S : DecKTuple t k}
    (h12 : colexLt T₁ T₂) (h2S : colexLe T₂ S) (j : Nat)
    (hmem₁ : ∀ u : Fin k, u.val < j → S.1 u ∈ tupleSet T₁) :
    ∀ u : Fin k, u.val < j → T₂.1 u = S.1 u ∧ S.1 u ∈ tupleSet T₂ := by
  have h1S : colexLe T₁ S := by
    rcases h2S with rfl | h
    · exact Or.inr h12
    · exact Or.inr (colexLt_trans h12 h)
  have hT₁_eq := colex_prefix_eq_of_mem h1S j hmem₁
  have hT₂_eq : ∀ u : Fin k, u.val < j → T₂.1 u = S.1 u := by
    intro u hu
    induction hv : u.val using Nat.strong_induction_on generalizing u with
    | _ n ih =>
        have hpre : ∀ w : Fin k, w < u → T₂.1 w = S.1 w :=
          fun w hw => ih w.val (hv ▸ hw) w (by omega) rfl
        have hge : S.1 u ≤ T₂.1 u := by
          rcases h12 with ⟨r, hreq, hrlt⟩
          rcases lt_trichotomy r u with hru | rfl | hur
          · exfalso
            have h1 := hT₁_eq r (by omega)
            have h2 := hpre r hru
            rw [h1, h2] at hrlt
            exact lt_irrefl _ hrlt
          · rw [← hT₁_eq r hu]; exact le_of_lt hrlt
          · rw [← hT₁_eq u hu, hreq u hur]
        have hle : T₂.1 u ≤ S.1 u := by
          rcases h2S with rfl | ⟨r, hreq, hrlt⟩
          · exact le_rfl
          · rcases lt_trichotomy r u with hru | rfl | hur
            · exfalso; have := hpre r hru; exact ne_of_lt hrlt this
            · exact le_of_lt hrlt
            · exact le_of_eq (hreq u hur)
        exact le_antisymm hle hge
  intro u hu
  refine ⟨hT₂_eq u hu, ?_⟩
  rw [← hT₂_eq u hu]
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩

/-- Enumeration bijection `colexTuple t k : Fin (Nat.choose t k) ≃ DecKTuple t k` ordering all
`k`-subsets of `Fin t` in exact anti-lexicographic (`colex`) order. -/
noncomputable def colexTuple (t k : Nat) : Fin (Nat.choose t k) ≃ DecKTuple t k :=
  (@Fintype.orderIsoFinOfCardEq (DecKTuple t k) (colexLinearOrder t k) _ (Nat.choose t k)
    (card_decKTuple t k)).toEquiv

/-- `colexTuple t k` strictly preserves order from `Fin (Nat.choose t k)` into `colexLt`. -/
theorem colexTuple_strictMono {t k : Nat} {a b : Fin (Nat.choose t k)} (hab : a < b) :
    colexLt (colexTuple t k a) (colexTuple t k b) :=
  @OrderIso.strictMono (Fin (Nat.choose t k)) (DecKTuple t k) _
    (colexLinearOrder t k).toPreorder
    (@Fintype.orderIsoFinOfCardEq (DecKTuple t k) (colexLinearOrder t k) _ (Nat.choose t k)
      (card_decKTuple t k)) a b hab

/-- Predicate characterizing indices strictly before `target` that already differ from `target`
within the first `r` coordinates. -/
def colexBeforeCutPred {t k : Nat} (target : Fin (Nat.choose t k)) (r : Nat)
    (i : Fin (Nat.choose t k)) : Prop :=
  i.val < target.val ∧ ∃ u : Fin k, u.val < r ∧
    (colexTuple t k i).1 u ≠ (colexTuple t k target).1 u

/-- Contiguous colex block boundary `colexCut t k target r` partitioning `[0, target)` into `k`
contiguous intervals `[colexCut r, colexCut (r + 1))`. -/
noncomputable def colexCut (t k : Nat) (target : Fin (Nat.choose t k)) (r : Nat) : Nat := by
  classical
  exact (Finset.univ.filter fun i : Fin (Nat.choose t k) => colexBeforeCutPred target r i).card

/-- Every downward-closed subset `s ⊆ Fin M` consists precisely of indices `i` with `i.val < s.card`. -/
private theorem mem_iff_lt_card_of_downwardClosed {M : Nat} (s : Finset (Fin M))
    (hdown : ∀ {a b : Fin M}, a.val < b.val → b ∈ s → a ∈ s) (i : Fin M) :
    i ∈ s ↔ i.val < s.card := by
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun j : Fin M => j.val ≤ i.val) ⊆ s := by
      intro j hj
      have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
      rcases eq_or_lt_of_le hle with h | h
      · exact Fin.ext h ▸ hi
      · exact hdown h hi
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin M => j.val ≤ i.val).card = i.val + 1 := by
      have hbij :
          (Finset.univ.filter fun j : Fin M => j.val ≤ i.val).card =
            Fintype.card (Fin (i.val + 1)) := by
        refine Finset.card_bij
          (fun j hj => (⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (i.val + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext rfl⟩)
      rw [hbij, Fintype.card_fin]
    omega
  · intro hlt
    by_contra hnot
    have hsub : s ⊆ Finset.univ.filter fun j : Fin M => j.val < i.val := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      have hle : i.val ≤ j.val := not_lt.mp hge
      rcases eq_or_lt_of_le hle with h | h
      · exact hnot (Fin.ext h ▸ hj)
      · exact hnot (hdown h hj)
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin M => j.val < i.val).card = i.val := by
      have hbij :
          (Finset.univ.filter fun j : Fin M => j.val < i.val).card =
            Fintype.card (Fin i.val) := by
        refine Finset.card_bij
          (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin i.val))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩,
            Fin.ext rfl⟩)
      rw [hbij, Fintype.card_fin]
    omega

/-- `colexBeforeCutPred target r` is downward-closed in `Fin (Nat.choose t k)`. -/
private theorem colexBeforeCutPred_downward {t k : Nat} (target : Fin (Nat.choose t k)) (r : Nat)
    {a b : Fin (Nat.choose t k)} (hab : a.val < b.val) (hb : colexBeforeCutPred target r b) :
    colexBeforeCutPred target r a := by
  refine ⟨lt_trans hab hb.1, ?_⟩
  have hlt_ab : colexLt (colexTuple t k a) (colexTuple t k b) :=
    colexTuple_strictMono (a := a) (b := b) hab
  have hlt_bt : colexLt (colexTuple t k b) (colexTuple t k target) :=
    colexTuple_strictMono (a := b) (b := target) hb.1
  rcases hlt_ab with ⟨v, hv_eq, hv_lt⟩
  rcases hlt_bt with ⟨w, hw_eq, hw_lt⟩
  have hw_lt_r : w.val < r := by
    obtain ⟨u, hur, hune⟩ := hb.2
    by_contra hge
    have huw : u < w := Fin.lt_def.mpr (by omega)
    exact hune (hw_eq u huw)
  rcases lt_trichotomy v w with hvw | rfl | hwv
  · refine ⟨v, lt_trans hvw hw_lt_r, ?_⟩
    rw [← hw_eq v hvw]
    exact ne_of_lt hv_lt
  · exact ⟨v, hw_lt_r, ne_of_lt (lt_trans hv_lt hw_lt)⟩
  · refine ⟨w, hw_lt_r, ?_⟩
    rw [hv_eq w hwv]
    exact ne_of_lt hw_lt

/-- Exact threshold characterization: `i.val < colexCut t k target r ↔ colexBeforeCutPred target r i`. -/
theorem lt_colexCut_iff {t k : Nat} (target : Fin (Nat.choose t k)) (r : Nat)
    (i : Fin (Nat.choose t k)) :
    i.val < colexCut t k target r ↔ colexBeforeCutPred target r i := by
  classical
  unfold colexCut
  have hmem := mem_iff_lt_card_of_downwardClosed
    (Finset.univ.filter fun j : Fin (Nat.choose t k) => colexBeforeCutPred target r j)
    (fun {a b} hab hb => Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, colexBeforeCutPred_downward target r hab (Finset.mem_filter.mp hb).2⟩) i
  simpa using hmem.symm

/-- `colexCut` starts at `0`. -/
theorem colexCut_zero {t k : Nat} (target : Fin (Nat.choose t k)) :
    colexCut t k target 0 = 0 := by
  classical
  unfold colexCut
  have hempty : (Finset.univ.filter fun i : Fin (Nat.choose t k) =>
      colexBeforeCutPred target 0 i) = ∅ := by
    ext i; simp [colexBeforeCutPred]
  rw [hempty, Finset.card_empty]

/-- `colexCut` is nondecreasing in `r`. -/
theorem colexCut_mono {t k : Nat} (target : Fin (Nat.choose t k)) {r₁ r₂ : Nat} (hr : r₁ ≤ r₂) :
    colexCut t k target r₁ ≤ colexCut t k target r₂ := by
  classical
  unfold colexCut
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨h1, u, hu, hne⟩ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, u, lt_of_lt_of_le hu hr, hne⟩

/-- `colexCut` is always at most `target.val`. -/
theorem colexCut_le_target {t k : Nat} (target : Fin (Nat.choose t k)) (r : Nat) :
    colexCut t k target r ≤ target.val := by
  by_contra hgt
  have hlt : target.val < colexCut t k target r := not_le.mp hgt
  have hpred := (lt_colexCut_iff target r target).mp hlt
  exact lt_irrefl _ hpred.1

/-- `colexCut` reaches `target.val` at `r = k`. -/
theorem colexCut_top {t k : Nat} (target : Fin (Nat.choose t k)) :
    colexCut t k target k = target.val := by
  apply le_antisymm (colexCut_le_target target k)
  by_contra hlt
  have hlt' : colexCut t k target k < target.val := not_le.mp hlt
  let i : Fin (Nat.choose t k) := ⟨colexCut t k target k, lt_trans hlt' target.isLt⟩
  have hnot : ¬ colexBeforeCutPred target k i := by
    intro hp
    have := (lt_colexCut_iff target k i).mpr hp
    exact lt_irrefl _ this
  have hlt_it : colexLt (colexTuple t k i) (colexTuple t k target) :=
    colexTuple_strictMono (a := i) (b := target) hlt'
  rcases hlt_it with ⟨u, _, hult⟩
  exact hnot ⟨hlt', u, u.isLt, ne_of_lt hult⟩

/-- **Exact Block Structure of `[colexCut r, colexCut (r + 1))` (`GR14 §4` Observation 3):**
Every index `i` in the `r`-th contiguous colex block satisfies:
1. `i.val < target.val`,
2. For every `u < r`, `(colexTuple t k i).1 u = (colexTuple t k target).1 u`, and
3. For every `u ≥ r`, `(colexTuple t k i).1 u < (colexTuple t k target).1 ⟨r, hr⟩`
   (in particular `(colexTuple t k i).1 u ≠ (colexTuple t k target).1 v` for all `v ≤ r`). -/
theorem colexTuple_of_mem_block {t k : Nat} (target i : Fin (Nat.choose t k)) {r : Nat}
    (hr : r < k) (hlo : colexCut t k target r ≤ i.val)
    (hhi : i.val < colexCut t k target (r + 1)) :
    i.val < target.val ∧
    (∀ u : Fin k, u.val < r → (colexTuple t k i).1 u = (colexTuple t k target).1 u) ∧
    (∀ u : Fin k, r ≤ u.val → (colexTuple t k i).1 u < (colexTuple t k target).1 ⟨r, hr⟩) := by
  have hpred := (lt_colexCut_iff target (r + 1) i).mp hhi
  have hnot := mt (lt_colexCut_iff target r i).mpr (not_lt.mpr hlo)
  have hpre : ∀ u : Fin k, u.val < r → (colexTuple t k i).1 u = (colexTuple t k target).1 u := by
    intro u hur
    by_contra hne
    exact hnot ⟨hpred.1, u, hur, hne⟩
  have hr_ne : (colexTuple t k i).1 ⟨r, hr⟩ ≠ (colexTuple t k target).1 ⟨r, hr⟩ := by
    obtain ⟨u, hur1, hune⟩ := hpred.2
    have hur_eq : u = ⟨r, hr⟩ := by
      apply Fin.ext
      by_contra hne
      dsimp only at hne
      exact hune (hpre u (by omega))
    exact hur_eq ▸ hune
  have hr_lt : (colexTuple t k i).1 ⟨r, hr⟩ < (colexTuple t k target).1 ⟨r, hr⟩ := by
    have hlt_it : colexLt (colexTuple t k i) (colexTuple t k target) :=
      colexTuple_strictMono (a := i) (b := target) hpred.1
    rcases hlt_it with ⟨v, hveq, hvlt⟩
    have hv_eq : v = ⟨r, hr⟩ := by
      apply Fin.ext
      rcases lt_trichotomy v.val r with h | h | h
      · exact False.elim (ne_of_lt hvlt (hpre v h))
      · exact h
      · exact False.elim (hr_ne (hveq ⟨r, hr⟩ h))
    exact hv_eq ▸ hvlt
  refine ⟨hpred.1, hpre, fun u hru => ?_⟩
  rcases eq_or_lt_of_le hru with heq | hgt
  · have hu : u = ⟨r, hr⟩ := Fin.ext heq.symm
    exact hu ▸ hr_lt
  · exact lt_trans ((colexTuple t k i).2 hgt) hr_lt

end ColexOrder

/-! ## Section 3: `GR14 Lemmas 18 & 19` and Definition-8 to Definition-7 Yao Hybrid Bridge -/

section Lemmas18And19

/-- Merges `k`-party inputs `X : Fin k → A` into the `t`-string seed `w_out : Fin t → A` at the
`k` slots specified by `S : DecKTuple t k`, keeping all outside strings equal to `w_out`. -/
def mergeSubsetStrings {t k : Nat} {A : Type} (S : DecKTuple t k)
    (w_out : Fin t → A) (X : Fin k → A) : Fin t → A :=
  fun u =>
    match (List.finRange k).find? (fun j => decide (S.1 j = u)) with
    | some j => X j
    | none => w_out u

/-- Reading slot `S.1 j` from `mergeSubsetStrings S w_out X` recovers `X j` identically. -/
theorem mergeSubsetStrings_at {t k : Nat} {A : Type} (S : DecKTuple t k)
    (w_out : Fin t → A) (X : Fin k → A) (j : Fin k) :
    mergeSubsetStrings S w_out X (S.1 j) = X j := by
  unfold mergeSubsetStrings
  cases hfind : (List.finRange k).find? (fun j' => decide (S.1 j' = S.1 j)) with
  | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp at hfalse
  | some j' =>
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      rw [S.2.injective hpred]

/-- Reading any slot `u ∉ tupleSet S` from `mergeSubsetStrings S w_out X` recovers `w_out u`. -/
theorem mergeSubsetStrings_outside {t k : Nat} {A : Type} (S : DecKTuple t k)
    (w_out : Fin t → A) (X : Fin k → A) {u : Fin t} (hu : ∀ j : Fin k, S.1 j ≠ u) :
    mergeSubsetStrings S w_out X u = w_out u := by
  unfold mergeSubsetStrings
  have hnone : (List.finRange k).find? (fun j' => decide (S.1 j' = u)) = none := by
    apply List.find?_eq_none.mpr
    intro j' _
    simp [hu j']
  rw [hnone]

/-- Averaging over outside strings for any subset `S : DecKTuple t k`: there exists a fixing
`w_out` preserving the uniform acceptance probability of `Q` over `(Fin t → A)`. -/
theorem exists_fixed_outside_subset_ge {t k : Nat} {A : Type} [Fintype A] [Nonempty A]
    (S : DecKTuple t k) (Q : (Fin t → A) → Bool) :
    ∃ w_out : Fin t → A,
      unifProbFin Q ≤ unifProbFin (fun X : Fin k → A => Q (mergeSubsetStrings S w_out X)) := by
  classical
  let Seed := Fin t → A
  let Inp := Fin k → A
  let inv : Seed × Inp → Seed × Inp :=
    fun p => (mergeSubsetStrings S p.1 p.2, fun j => p.1 (S.1 j))
  have hinv : ∀ p : Seed × Inp, inv (inv p) = p := by
    intro ⟨w, X⟩
    apply Prod.ext
    · funext u
      by_cases hu : ∃ j : Fin k, S.1 j = u
      · obtain ⟨j, rfl⟩ := hu
        simp [inv, mergeSubsetStrings_at]
      · push Not at hu
        simp [inv, mergeSubsetStrings_outside S _ _ hu]
    · funext j
      simp [inv, mergeSubsetStrings_at]
  have hnat :
      ∑ w_out : Seed,
          (Finset.univ.filter fun X : Inp => Q (mergeSubsetStrings S w_out X) = true).card =
        Fintype.card Inp * (Finset.univ.filter fun w : Seed => Q w = true).card := by
    have hlhs :
        ∑ w_out : Seed,
            (Finset.univ.filter fun X : Inp => Q (mergeSubsetStrings S w_out X) = true).card =
          (Finset.univ.filter fun p : Seed × Inp => Q (inv p).1 = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun p : Seed × Inp => Q (inv p).1 = true)
        (t := (Finset.univ : Finset Seed)) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      refine Finset.card_bij (fun X _ => (w, X)) ?_ ?_ ?_
      · intro X hX; simp [inv, (Finset.mem_filter.mp hX).2]
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro ⟨w', X⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨h1, rfl⟩
        exact ⟨X, by simp [inv] at h1; simp [h1], rfl⟩
    have hbij :
        (Finset.univ.filter fun p : Seed × Inp => Q (inv p).1 = true).card =
          (Finset.univ.filter fun p : Seed × Inp => Q p.1 = true).card := by
      refine Finset.card_bij (fun p _ => inv p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro a _ b _ h; have := congrArg inv h; rwa [hinv, hinv] at this
      · intro p hp; exact ⟨inv p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [hinv p]; exact hp, hinv p⟩
    have hprod :
        (Finset.univ.filter fun p : Seed × Inp => Q p.1 = true).card =
          Fintype.card Inp * (Finset.univ.filter fun w : Seed => Q w = true).card := by
      have hset :
          (Finset.univ.filter fun p : Seed × Inp => Q p.1 = true) =
            (Finset.univ.filter fun w : Seed => Q w = true) ×ˢ (Finset.univ : Finset Inp) := by
        ext ⟨w, X⟩; simp
      rw [hset, Finset.card_product, Finset.card_univ, Nat.mul_comm]
    rw [hlhs, hbij, hprod]
  have hsum_q :
      ∑ w_out : Seed, unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w_out X)) =
        (Fintype.card Seed : ℚ) * unifProbFin Q := by
    unfold unifProbFin
    rw [← Finset.sum_div]
    have hnat_q :
        (∑ w_out : Seed,
            ((Finset.univ.filter fun X : Inp => Q (mergeSubsetStrings S w_out X) = true).card : ℚ)) =
          (Fintype.card Inp : ℚ) *
            ((Finset.univ.filter fun w : Seed => Q w = true).card : ℚ) := by
      exact_mod_cast hnat
    rw [hnat_q]
    have hI : (Fintype.card Inp : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Fintype.card_pos (α := Inp))
    have hS : (Fintype.card Seed : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Fintype.card_pos (α := Seed))
    dsimp only [Seed, Inp] at hI hS ⊢
    field_simp [hI, hS]
  have hne : (Finset.univ : Finset Seed).Nonempty := Finset.univ_nonempty
  obtain ⟨w_out, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Seed)
    (fun w => unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w X))) hne
  have hle : ∑ w : Seed, unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w X)) ≤
      (Fintype.card Seed : ℚ) * unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w_out X)) := by
    calc
      ∑ w : Seed, unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w X))
          ≤ ∑ _w : Seed, unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w_out X)) :=
            Finset.sum_le_sum fun w _ => hmax w (Finset.mem_univ w)
      _ = (Fintype.card Seed : ℚ) * unifProbFin (fun X : Inp => Q (mergeSubsetStrings S w_out X)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_q] at hle
  have hSpos : (0 : ℚ) < (Fintype.card Seed : ℚ) := by exact_mod_cast Fintype.card_pos (α := Seed)
  exact ⟨w_out, le_of_mul_le_mul_left hle hSpos⟩

/-- Seeded averaging over outside strings: preserves the uniform probability over
`B × (Fin t → A)` while keeping `b : B` random alongside `X : Fin k → A`. -/
theorem exists_fixed_outside_subset_seeded_ge {t k : Nat} {B A : Type}
    [Fintype B] [Fintype A] [Nonempty B] [Nonempty A]
    (S : DecKTuple t k) (Q : B × (Fin t → A) → Bool) :
    ∃ w_out : Fin t → A,
      unifProbFin Q ≤
        unifProbFin (fun p : B × (Fin k → A) => Q (p.1, mergeSubsetStrings S w_out p.2)) := by
  classical
  -- Identical averaging with `inv` fixing `b : B`.
  let Seed := Fin t → A
  let Inp := B × (Fin k → A)
  let inv : Seed × Inp → Seed × Inp :=
    fun q => (mergeSubsetStrings S q.1 q.2.2, (q.2.1, fun j => q.1 (S.1 j)))
  have hinv : ∀ q : Seed × Inp, inv (inv q) = q := by
    intro ⟨w, ⟨b, X⟩⟩
    apply Prod.ext
    · funext u
      by_cases hu : ∃ j : Fin k, S.1 j = u
      · obtain ⟨j, rfl⟩ := hu; simp [inv, mergeSubsetStrings_at]
      · push Not at hu; simp [inv, mergeSubsetStrings_outside S _ _ hu]
    · apply Prod.ext
      · rfl
      · funext j; simp [inv, mergeSubsetStrings_at]
  have hnat :
      ∑ w_out : Seed,
          (Finset.univ.filter fun p : Inp => Q (p.1, mergeSubsetStrings S w_out p.2) = true).card =
        Fintype.card (Fin k → A) *
          (Finset.univ.filter fun q : B × Seed => Q q = true).card := by
    have hlhs :
        ∑ w_out : Seed,
            (Finset.univ.filter fun p : Inp => Q (p.1, mergeSubsetStrings S w_out p.2) = true).card =
          (Finset.univ.filter fun q : Seed × Inp => Q (q.2.1, (inv q).1) = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun q : Seed × Inp => Q (q.2.1, (inv q).1) = true)
        (t := (Finset.univ : Finset Seed)) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      refine Finset.card_bij (fun p _ => (w, p)) ?_ ?_ ?_
      · intro p hp; simp [inv, (Finset.mem_filter.mp hp).2]
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro ⟨w', p⟩ hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨h1, rfl⟩
        exact ⟨p, by simp [inv] at h1; simp [h1], rfl⟩
    have hbij :
        (Finset.univ.filter fun q : Seed × Inp => Q (q.2.1, (inv q).1) = true).card =
          (Finset.univ.filter fun q : Seed × Inp => Q (q.2.1, q.1) = true).card := by
      refine Finset.card_bij (fun q _ => inv q) ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
      · intro a _ b _ h; have := congrArg inv h; rwa [hinv, hinv] at this
      · intro q hq; exact ⟨inv q, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rw [hinv q]; exact hq, hinv q⟩
    have hprod :
        (Finset.univ.filter fun q : Seed × Inp => Q (q.2.1, q.1) = true).card =
          Fintype.card (Fin k → A) *
            (Finset.univ.filter fun q : B × Seed => Q q = true).card := by
      let e : Seed × Inp ≃ (Fin k → A) × (B × Seed) :=
        { toFun := fun q => (q.2.2, (q.2.1, q.1))
          invFun := fun r => (r.2.2, (r.2.1, r.1))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard_e :
          (Finset.univ.filter fun q : Seed × Inp => Q (q.2.1, q.1) = true).card =
            ((Finset.univ : Finset (Fin k → A)) ×ˢ
              (Finset.univ.filter fun q : B × Seed => Q q = true)).card := by
        refine Finset.card_bij (fun q _ => e q) ?_ ?_ ?_
        · intro q hq
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩
        · intro a _ b _ h; exact e.injective h
        · intro r hr
          refine ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply r⟩
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hr).2).2
      rw [hcard_e, Finset.card_product, Finset.card_univ]
    rw [hlhs, hbij, hprod]
  have hsum_q :
      ∑ w_out : Seed, unifProbFin (fun p : Inp => Q (p.1, mergeSubsetStrings S w_out p.2)) =
        (Fintype.card Seed : ℚ) * unifProbFin Q := by
    unfold unifProbFin
    rw [← Finset.sum_div]
    have hnat_q :
        (∑ w_out : Seed,
            ((Finset.univ.filter fun p : Inp =>
              Q (p.1, mergeSubsetStrings S w_out p.2) = true).card : ℚ)) =
          (Fintype.card (Fin k → A) : ℚ) *
            ((Finset.univ.filter fun q : B × Seed => Q q = true).card : ℚ) := by
      exact_mod_cast hnat
    rw [hnat_q, Fintype.card_prod, Fintype.card_prod]
    have hB : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Fintype.card_pos (α := B))
    have hK : (Fintype.card (Fin k → A) : ℚ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Fintype.card_pos (α := Fin k → A))
    have hS : (Fintype.card Seed : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Fintype.card_pos (α := Seed))
    dsimp only [Seed, Inp] at hS ⊢
    push_cast
    field_simp [hB, hK, hS]
  obtain ⟨w_out, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Seed)
    (fun w => unifProbFin (fun p : Inp => Q (p.1, mergeSubsetStrings S w p.2))) Finset.univ_nonempty
  have hle : ∑ w : Seed, unifProbFin (fun p : Inp => Q (p.1, mergeSubsetStrings S w p.2)) ≤
      (Fintype.card Seed : ℚ) *
        unifProbFin (fun p : Inp => Q (p.1, mergeSubsetStrings S w_out p.2)) := by
    calc
      _ ≤ ∑ _w : Seed, unifProbFin (fun p : Inp => Q (p.1, mergeSubsetStrings S w_out p.2)) :=
            Finset.sum_le_sum fun w _ => hmax w (Finset.mem_univ w)
      _ = (Fintype.card Seed : ℚ) *
            unifProbFin (fun p : Inp => Q (p.1, mergeSubsetStrings S w_out p.2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_q] at hle
  have hSpos : (0 : ℚ) < (Fintype.card Seed : ℚ) := by exact_mod_cast Fintype.card_pos (α := Seed)
  exact ⟨w_out, le_of_mul_le_mul_left hle hSpos⟩

/-- **GR14 Definition 8 (Next-Bit Space-`S` Pseudorandom Generator):**
Generator `G : Seed → Fin M → Bool` is an `ε`-next-bit PRG for space `S` if for every target
bit `target : Fin M` and every `1`-pass space-`S` statistical test `P : MultiPassBitBP 1 S target.val`
reading bits `0, …, target - 1`, `|Pr[P(G(y)_{<target}) = G(y)_{target}] - 1/2| ≤ ε`. -/
def IsNextBitSpacePRG {Seed : Type} [Fintype Seed] [Nonempty Seed] {M : Nat}
    (G : Seed → Fin M → Bool) (S : Nat) (ε : ℚ) : Prop :=
  ∀ (target : Fin M) (P : MultiPassBitBP 1 S target.val),
    |unifProbFin (fun z : Seed =>
      P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
        G z target) - 1 / 2| ≤ ε

/-- Negating the acceptance predicate of a `MultiPassBitBP` flips its output pointwise. -/
private def negAccBP {t S M : Nat} (B : MultiPassBitBP t S M) : MultiPassBitBP t S M where
  start := B.start
  step := B.step
  accept st := !B.accept st

private theorem unifProbFin_compl_eq {α : Type} [Fintype α] [Nonempty α] (Q : α → Bool) :
    unifProbFin (fun x => !Q x) = 1 - unifProbFin Q := by
  classical
  unfold unifProbFin
  have hN : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Fintype.card_pos (α := α))
  have hadd :
      (Finset.univ.filter fun x : α => (!Q x) = true).card +
        (Finset.univ.filter fun x : α => Q x = true).card = Fintype.card α := by
    have hdisj : Disjoint (Finset.univ.filter fun x : α => (!Q x) = true)
        (Finset.univ.filter fun x : α => Q x = true) :=
      Finset.disjoint_filter.mpr fun x _ h1 h2 => by simp [h2] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter fun x : α => (!Q x) = true) ∪
          (Finset.univ.filter fun x : α => Q x = true) = Finset.univ := by
      ext x; cases Q x <;> simp
    rw [hunion, Finset.card_univ]
  have hadd_q :
      ((Finset.univ.filter fun x : α => (!Q x) = true).card : ℚ) +
        ((Finset.univ.filter fun x : α => Q x = true).card : ℚ) = (Fintype.card α : ℚ) := by
    exact_mod_cast hadd
  field_simp [hN]
  linarith

/-- Unifying positive-bias extraction: if `|Pr[P = b] - 1/2| > ε`, then either `P` or `negAccBP P`
achieves one-sided bias `Pr[P' = b] - 1/2 > ε`. -/
private theorem exists_pos_bias_predictor {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {S M : Nat} (target : Fin M) (G : Seed → Fin M → Bool) (P : MultiPassBitBP 1 S target.val)
    {ε : ℚ}
    (hgt : ε < |unifProbFin (fun z : Seed =>
      P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
        G z target) - 1 / 2|) :
    ∃ P' : MultiPassBitBP 1 S target.val,
      1 / 2 + ε < unifProbFin (fun z : Seed =>
        P'.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
          G z target) := by
  let p := unifProbFin (fun z : Seed =>
    P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) == G z target)
  rcases le_or_gt (1 / 2 : ℚ) p with hge | hlt
  · refine ⟨P, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hgt
    linarith
  · refine ⟨negAccBP P, ?_⟩
    rw [abs_of_neg (sub_neg.mpr hlt)] at hgt
    have hflip :
        (fun z : Seed =>
          (negAccBP P).eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
            G z target) =
        fun z : Seed =>
          !(P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
            G z target) := by
      funext z
      dsimp only [MultiPassBitBP.eval, negAccBP]
      cases P.accept _ <;> cases G z target <;> rfl
    rw [hflip, unifProbFin_compl_eq]
    dsimp only [p] at hgt
    linarith

/-- **BNS92 Colex Subset Generator (`GR14 §4`, p. 700):**
On `t` strings of `r` bits each, outputs `f(S_1), …, f(S_{C(t, k)})` in anti-lexicographic order. -/
noncomputable def bnsSubsetPRG {t k r : Nat}
    (f : (Fin k → Fin r → Bool) → Bool) (y : Fin t → Fin r → Bool)
    (idx : Fin (Nat.choose t k)) : Bool :=
  f (fun j : Fin k => y ((colexTuple t k idx).1 j))

/-- **GR14 Lemma 18 (Appendix A — BNS92 NOF Simulation):**
For `1 ≤ k`, `f : (Fin k → Fin r → Bool) → Bool`, `ε : ℚ`, and `C : Nat`, if every `k`-party
NOF protocol `π` achieving prediction probability `> 1 / 2 + ε` on `f` has `C ≤ π.cost`, then for
every space bound `S` with `k * S < C`, `bnsSubsetPRG f` is a Definition-8 `ε`-next-bit PRG for
space `S`. -/
theorem gr14_lemma18_bns_subset_prg {t k r S C : Nat} (hk : 1 ≤ k)
    (f : (Fin k → Fin r → Bool) → Bool) {ε : ℚ}
    (hC : ∀ π : NOFProtocol k (Fin r → Bool),
      1 / 2 + ε < unifProbFin (fun X => π.eval X == f X) → C ≤ π.cost)
    (hS : k * S < C) :
    IsNextBitSpacePRG (bnsSubsetPRG (t := t) (k := k) (r := r) f) S ε := by
  intro target P0
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hP⟩ := exists_pos_bias_predictor target (bnsSubsetPRG f) P0 hgt
  let S_tgt := colexTuple t k target
  obtain ⟨w_out, hw_out⟩ := exists_fixed_outside_subset_ge S_tgt
    (fun y : Fin t → Fin r → Bool =>
      P.eval (fun j : Fin target.val =>
        bnsSubsetPRG f y ⟨j.val, lt_trans j.isLt target.isLt⟩) == bnsSubsetPRG f y target)
  have hbias_X : 1 / 2 + ε <
      unifProbFin (fun X : Fin k → Fin r → Bool =>
        P.eval (fun j : Fin target.val =>
          bnsSubsetPRG f (mergeSubsetStrings S_tgt w_out X)
            ⟨j.val, lt_trans j.isLt target.isLt⟩) == f X) := by
    have hat : ∀ X : Fin k → Fin r → Bool,
        bnsSubsetPRG f (mergeSubsetStrings S_tgt w_out X) target = f X := by
      intro X; unfold bnsSubsetPRG; congr 1; funext j; exact mergeSubsetStrings_at S_tgt w_out X j
    simp_rw [← hat]
    exact lt_of_lt_of_le hP hw_out
  -- Handle `S = 0` (`2 ^ 0 = 1` state -> constant `NOFProtocol.leaf` of cost `0 < C`) separately.
  by_cases hS0 : S = 0
  · subst hS0
    let π : NOFProtocol k (Fin r → Bool) := NOFProtocol.leaf (P.accept ⟨0, by norm_num⟩)
    have heval : ∀ X : Fin k → Fin r → Bool,
        π.eval X = P.eval (fun j : Fin target.val =>
          bnsSubsetPRG f (mergeSubsetStrings S_tgt w_out X)
            ⟨j.val, lt_trans j.isLt target.isLt⟩) := by
      intro X
      dsimp only [π, NOFProtocol.eval, MultiPassBitBP.eval]
      congr 1; apply Fin.ext
      have hlt := ((List.finRange 1).foldl
        (fun st p => runBitSlice (P.step p) st
          (fun j : Fin target.val =>
            bnsSubsetPRG f (mergeSubsetStrings S_tgt w_out X)
              ⟨j.val, lt_trans j.isLt target.isLt⟩) (List.finRange target.val)) P.start).isLt
      omega
    have hbias_π : 1 / 2 + ε < unifProbFin (fun X => π.eval X == f X) := by
      simpa only [heval] using hbias_X
    have hcost := hC π hbias_π
    dsimp only [π, NOFProtocol.cost] at hcost
    omega
  · -- `S ≥ 1`: compile the `k` contiguous colex blocks into `k` `NOFPhase`s (cost `≤ (k - 1)*S + 1 ≤ k*S`).
    let yOf : (Fin k → Fin r → Bool) → Fin target.val → Bool := fun X j =>
      bnsSubsetPRG f (mergeSubsetStrings S_tgt w_out X) ⟨j.val, lt_trans j.isLt target.isLt⟩
    let phases : List (NOFPhase k S (Fin r → Bool)) :=
      (List.finRange k).map fun (j : Fin k) =>
        let sl := finSlice target.val
          (colexCut t k target j.val)
          (colexCut t k target (j.val + 1))
          (colexCut_le_target target (j.val + 1))
        { speaker := j
          trans := fun st X => runBitSlice (P.step 0) st (yOf X) sl
          indep := fun st X Y hXY => by
            unfold runBitSlice
            suffices hagree : ∀ (l : List (Fin target.val)) (s : Fin (2 ^ S)),
                (∀ idx ∈ l, yOf X idx = yOf Y idx) →
                l.foldl (fun s idx => P.step 0 idx s (yOf X idx)) s =
                  l.foldl (fun s idx => P.step 0 idx s (yOf Y idx)) s by
              apply hagree sl st
              intro idx hidx
              obtain ⟨hlo, hhi⟩ := mem_finSlice_bounds (colexCut_le_target target (j.val + 1)) hidx
              let idxFull : Fin (Nat.choose t k) := ⟨idx.val, lt_trans idx.isLt target.isLt⟩
              obtain ⟨_, hpre, htail⟩ := colexTuple_of_mem_block target idxFull j.isLt hlo hhi
              dsimp only [yOf, bnsSubsetPRG]
              congr 1; funext u
              by_cases hu : u.val < j.val
              · rw [hpre u hu]
                rw [mergeSubsetStrings_at, mergeSubsetStrings_at]
                exact hXY u (fun heq => by subst heq; omega)
              · have hne_j : (colexTuple t k idxFull).1 u ≠ S_tgt.1 j :=
                  ne_of_lt (htail u (not_lt.mp hu))
                by_cases hmem : ∃ v : Fin k, S_tgt.1 v = (colexTuple t k idxFull).1 u
                · obtain ⟨v, hv⟩ := hmem
                  have hvj : v ≠ j := fun h => hne_j (h ▸ hv.symm)
                  rw [← hv, mergeSubsetStrings_at, mergeSubsetStrings_at]
                  exact hXY v hvj
                · push Not at hmem
                  rw [mergeSubsetStrings_outside S_tgt w_out X hmem,
                    mergeSubsetStrings_outside S_tgt w_out Y hmem]
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons a xs ih =>
                intro s hall
                simp only [List.foldl_cons, hall a (List.mem_cons_self ..)]
                exact ih _ (fun idx h => hall idx (List.mem_cons_of_mem a h)) }
    let π := compileNOFPhases P.accept P.start phases
    have hrun_eq : ∀ X : Fin k → Fin r → Bool,
        runNOFPhases P.start phases X = runBitSlice (P.step 0) P.start (yOf X) (List.finRange target.val) := by
      intro X
      have hind : ∀ u : Nat, u ≤ k →
          runNOFPhases P.start (phases.take u) X =
            runBitSlice (P.step 0) P.start (yOf X)
              (finSlice target.val 0 (colexCut t k target u) (colexCut_le_target target u)) := by
        intro u hu
        induction u with
        | zero =>
            have h0 : finSlice target.val 0 (colexCut t k target 0) (colexCut_le_target target 0) =
                [] := by
              unfold finSlice
              have hc : colexCut t k target 0 = 0 := colexCut_zero target
              simp [hc]
            rw [h0]; rfl
        | succ u ih =>
            have htake : phases.take (u + 1) = phases.take u ++ [phases[u]'(by simp [phases]; omega)] := by
              rw [List.take_succ_eq_append_getElem (by simp [phases]; omega)]
            rw [htake]
            unfold runNOFPhases
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            change (phases[u]'(by simp [phases]; omega)).trans (runNOFPhases P.start (phases.take u) X) X = _
            rw [ih (Nat.le_of_lt hu)]
            have hget : (phases[u]'(by simp [phases]; omega)).trans =
                fun st Z => runBitSlice (P.step 0) st (yOf Z)
                  (finSlice target.val (colexCut t k target u) (colexCut t k target (u + 1))
                    (colexCut_le_target target (u + 1))) := by
              simp [phases]
            rw [hget]
            dsimp only
            rw [← runBitSlice_append,
              finSlice_append (Nat.zero_le _) (colexCut_mono target (Nat.le_succ u))
                (colexCut_le_target target (u + 1))]
      have hfull := hind k le_rfl
      have htk : phases.take k = phases := List.take_of_length_le (by simp [phases])
      rw [htk] at hfull
      have htop : finSlice target.val 0 (colexCut t k target k) (colexCut_le_target target k) =
          List.finRange target.val := by
        have hct := colexCut_top target
        have hcast : ∀ (n : Nat) (hn : n = target.val) (hle : n ≤ target.val),
            finSlice target.val 0 n hle = finSlice target.val 0 target.val le_rfl := by
          intro n hn _; subst hn; rfl
        rw [hcast _ hct (colexCut_le_target target k), finSlice_full]
      rwa [htop] at hfull
    have hπ_eval : ∀ X : Fin k → Fin r → Bool, π.eval X = P.eval (yOf X) := by
      intro X
      dsimp only [π, MultiPassBitBP.eval]
      rw [eval_compileNOFPhases, hrun_eq X]
      simp [List.finRange_succ]
    have hπ_cost : π.cost ≤ k * S := by
      have hc := cost_compileNOFPhases_le P.accept phases P.start
      have hlen : phases.length = k := by simp [phases]
      rw [hlen] at hc
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte] at hc
      have hS1 : 1 ≤ S := by omega
      have hmul : (k - 1) * S + 1 ≤ k * S := by
        have hk_eq : k = (k - 1) + 1 := by omega
        calc
          (k - 1) * S + 1 ≤ (k - 1) * S + S := by omega
          _ = ((k - 1) + 1) * S := by ring
          _ = k * S := by rw [← hk_eq]
      exact le_trans hc hmul
    have hbias_π : 1 / 2 + ε < unifProbFin (fun X => π.eval X == f X) := by
      simpa only [hπ_eval] using hbias_X
    have hlb := hC π hbias_π
    omega

/-- **GR14 Adjusted Seeded Generator (`GR14 §4`, p. 701):**
Given an additional seed `b : Fin m → Bool` and `t` strings `y : Fin t → Fin r → Bool`, outputs
`f₁(b, y_{i_{j,1}}, …, y_{i_{j,k}})` over all `k`-subsets in anti-lexicographic order. -/
noncomputable def gr14AdjustedPRG {t k m r : Nat} (hm : 0 < m)
    (f : (Fin m → Bool) → (Fin k → Fin r → Bool) → (Fin m → Bool))
    (seed : (Fin m → Bool) × (Fin t → Fin r → Bool))
    (idx : Fin (Nat.choose t k)) : Bool :=
  firstBit hm (f seed.1 (fun j : Fin k => seed.2 ((colexTuple t k idx).1 j)))

/-- Helper lookup for player `j` in `Lemma 19`: given `S_tgt`, outside strings `w_out`, and
suffix inputs `suf : Fin (k - (j + 1)) → Fin r → Bool` (representing `X (j + 1), …, X (k - 1)`),
computes `(mergeSubsetStrings S_tgt w_out X) u` for any `u < S_tgt.1 j`. -/
private def playerLookup {t k r : Nat} (S_tgt : DecKTuple t k) (w_out : Fin t → Fin r → Bool)
    (j : Nat) (suf : Fin (k - (j + 1)) → Fin r → Bool) (u : Fin t) : Fin r → Bool :=
  match (List.finRange (k - (j + 1))).find? (fun d => decide (S_tgt.1 ⟨j + 1 + d.val, by omega⟩ = u)) with
  | some d => suf d
  | none => w_out u

/-- Exact correctness of `playerLookup` whenever `u < S_tgt.1 j` (`j < k`). -/
private theorem playerLookup_eq_merge {t k r : Nat} (S_tgt : DecKTuple t k)
    (w_out : Fin t → Fin r → Bool) (X : Fin k → Fin r → Bool) (j : Fin k)
    {u : Fin t} (hu : u < S_tgt.1 j) :
    playerLookup S_tgt w_out j.val (suffixInputs X (j.val + 1)) u =
      mergeSubsetStrings S_tgt w_out X u := by
  unfold playerLookup
  cases hfind : (List.finRange (k - (j.val + 1))).find?
      (fun d => decide (S_tgt.1 ⟨j.val + 1 + d.val, by omega⟩ = u)) with
  | some d =>
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      rw [← hpred, mergeSubsetStrings_at]
      rfl
  | none =>
      have hnone_all : ∀ d : Fin (k - (j.val + 1)), S_tgt.1 ⟨j.val + 1 + d.val, by omega⟩ ≠ u := by
        intro d heq
        have hfalse := List.find?_eq_none.mp hfind d (List.mem_finRange d)
        simp [heq] at hfalse
      have hout : ∀ v : Fin k, S_tgt.1 v ≠ u := by
        intro v heq
        by_cases hv : v.val ≤ j.val
        · rcases eq_or_lt_of_le hv with hEq | hLt
          · have hvj : v = j := Fin.ext hEq
            rw [hvj] at heq; exact ne_of_gt hu heq
          · exact ne_of_gt (lt_trans hu (S_tgt.2 hLt)) heq
        · have hgt : j.val + 1 ≤ v.val := by omega
          exact hnone_all ⟨v.val - (j.val + 1), by omega⟩ (by
            have hidx : (⟨j.val + 1 + (v.val - (j.val + 1)), by omega⟩ : Fin k) = v :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; exact heq)
      exact (mergeSubsetStrings_outside S_tgt w_out X hout).symm

/-- **GR14 Lemma 19 (Conservative One-Way Unicast Lower Bound -> Next-Bit Space PRG):**
Fix `1 ≤ k`, `0 < m`, `f : {0,1}^m × ({0,1}^r)^k → {0,1}^m`, `ε : ℚ`, and `C : Nat`.
If every conservative one-way unicast protocol `P` wrt `f` computing `firstBit hm ∘ f` with
prediction probability `> 1 / 2 + ε` has `C ≤ P.msgLen`, then for every space bound `S < C`,
`gr14AdjustedPRG hm f` is a Definition-8 `ε`-next-bit PRG for space `S`. -/
theorem gr14_lemma19_conservative_unicast_prg {t k m r S C : Nat} (hm : 0 < m) (hk : 1 ≤ k)
    (f : (Fin m → Bool) → (Fin k → Fin r → Bool) → (Fin m → Bool)) {ε : ℚ}
    (hC : ∀ P : ConservativeUnicastProtocol k (Fin m → Bool) (Fin r → Bool) Bool f,
      1 / 2 + ε < probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin r → Bool)))
        (fun p => decide (P.eval (by omega) p.1 p.2 = firstBit hm (f p.1 p.2))) →
      C ≤ P.msgLen)
    (hS : S < C) :
    IsNextBitSpacePRG (gr14AdjustedPRG (t := t) (k := k) hm f) S ε := by
  intro target P0
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hP⟩ := exists_pos_bias_predictor target (gr14AdjustedPRG hm f) P0 hgt
  let S_tgt := colexTuple t k target
  obtain ⟨w_out, hw_out⟩ := exists_fixed_outside_subset_seeded_ge (B := Fin m → Bool) S_tgt
    (fun q : (Fin m → Bool) × (Fin t → Fin r → Bool) =>
      P.eval (fun j : Fin target.val =>
        gr14AdjustedPRG hm f q ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
        gr14AdjustedPRG hm f q target)
  -- Construct the conservative one-way unicast protocol `U` of exact message length `S`.
  let blockBit (j : Fin k) (suf : Fin (k - (j.val + 1)) → Fin r → Bool)
      (pf : (Fin (k - j.val) → Fin r → Bool) → (Fin m → Bool))
      (idx : Fin target.val) : Bool :=
    let idxFull : Fin (Nat.choose t k) := ⟨idx.val, lt_trans idx.isLt target.isLt⟩
    let zs : Fin (k - j.val) → Fin r → Bool := fun d =>
      playerLookup S_tgt w_out j.val suf ((colexTuple t k idxFull).1 ⟨j.val + d.val, by omega⟩)
    firstBit hm (pf zs)
  -- Encode initial state `P.start : Fin (2 ^ S)` cleanly via shifting `M_0 = 0^S ↦ P.start`.
  let encState (st : Fin (2 ^ S)) : Fin S → Bool :=
    fun i => xor (finValToBits st i) (finValToBits P.start i)
  let decState (bits : Fin S → Bool) : Fin (2 ^ S) :=
    bitsToFinVal (fun i => xor (bits i) (finValToBits P.start i))
  have hbits_round : ∀ st : Fin (2 ^ S), bitsToFinVal (finValToBits st) = st := by
    intro st
    obtain ⟨u, rfl⟩ := (bitsToFinVal_bijective S).2 st
    rw [finValToBits_bitsToFinVal]
  have hdec_zero : decState (fun _ => false) = P.start := by
    dsimp only [decState]
    have hx : (fun i : Fin S => xor false (finValToBits P.start i)) = finValToBits P.start := by
      funext i; cases finValToBits P.start i <;> rfl
    rw [hx, hbits_round]
  have hdec_enc : ∀ st : Fin (2 ^ S), decState (encState st) = st := by
    intro st
    dsimp only [decState, encState]
    have hx : (fun i : Fin S => xor (xor (finValToBits st i) (finValToBits P.start i))
        (finValToBits P.start i)) = finValToBits st := by
      funext i; cases finValToBits st i <;> cases finValToBits P.start i <;> rfl
    rw [hx, hbits_round]
  let U : ConservativeUnicastProtocol k (Fin m → Bool) (Fin r → Bool) Bool f :=
    { msgLen := S
      send := fun j suf prevMsg pf =>
        let sl := finSlice target.val (colexCut t k target j.val)
          (colexCut t k target (j.val + 1)) (colexCut_le_target target (j.val + 1))
        encState (runBitSlice (P.step 0) (decState prevMsg) (blockBit j suf pf) sl)
      output := fun prevMsg pf =>
        let jLast : Fin k := ⟨k - 1, by omega⟩
        let sufEmpty : Fin (k - (jLast.val + 1)) → Fin r → Bool := fun d =>
          Fin.elim0 (d.cast (by dsimp only [jLast]; omega))
        let pf' : (Fin (k - jLast.val) → Fin r → Bool) → (Fin m → Bool) := pf
        let sl := finSlice target.val (colexCut t k target jLast.val)
          (colexCut t k target (jLast.val + 1)) (colexCut_le_target target (jLast.val + 1))
        P.accept (runBitSlice (P.step 0) (decState prevMsg) (blockBit jLast sufEmpty pf') sl) }
  -- Key agreement: on block `j`, `blockBit` matches `gr14AdjustedPRG hm f (b, mergeSubsetStrings S_tgt w_out X)`.
  have hbit_agree : ∀ (b : Fin m → Bool) (X : Fin k → Fin r → Bool) (j : Fin k)
      (idx : Fin target.val),
      idx ∈ finSlice target.val (colexCut t k target j.val)
        (colexCut t k target (j.val + 1)) (colexCut_le_target target (j.val + 1)) →
      blockBit j (suffixInputs X (j.val + 1)) (partialFnAt f b X j.val) idx =
        gr14AdjustedPRG hm f (b, mergeSubsetStrings S_tgt w_out X)
          ⟨idx.val, lt_trans idx.isLt target.isLt⟩ := by
    intro b X j idx hidx
    obtain ⟨hlo, hhi⟩ := mem_finSlice_bounds (colexCut_le_target target (j.val + 1)) hidx
    let idxFull : Fin (Nat.choose t k) := ⟨idx.val, lt_trans idx.isLt target.isLt⟩
    obtain ⟨_, hpre, htail⟩ := colexTuple_of_mem_block target idxFull j.isLt hlo hhi
    dsimp only [blockBit, partialFnAt, gr14AdjustedPRG]
    congr 2
    funext u
    dsimp only [spliceInputs]
    by_cases hu : u.val < j.val
    · simp only [hu, ↓reduceDIte]
      rw [hpre u hu, mergeSubsetStrings_at]
    · simp only [hu, ↓reduceDIte]
      have hge : j.val ≤ u.val := not_lt.mp hu
      have hidx_u : (⟨j.val + (u.val - j.val), by omega⟩ : Fin k) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_u]
      exact playerLookup_eq_merge S_tgt w_out X j (htail u hge)
  -- Helper: `runBitSlice` agrees whenever the input bit streams agree on `l`.
  have hrun_congr : ∀ (l : List (Fin target.val)) (st : Fin (2 ^ S))
      (y₁ y₂ : Fin target.val → Bool), (∀ idx ∈ l, y₁ idx = y₂ idx) →
      runBitSlice (P.step 0) st y₁ l = runBitSlice (P.step 0) st y₂ l := by
    intro l
    induction l with
    | nil => intro _ _ _ _; rfl
    | cons a rest ih =>
        intro st y₁ y₂ hall
        simp only [runBitSlice, List.foldl_cons, hall a (List.mem_cons_self ..)]
        exact ih _ y₁ y₂ fun idx h => hall idx (List.mem_cons_of_mem a h)
  -- Induction on `u ≤ k - 1`: `decState (U.msgAt b X u) = runBitSlice ... (finSlice 0 (colexCut u))`.
  have hmsg_sim : ∀ (b : Fin m → Bool) (X : Fin k → Fin r → Bool) (u : Nat) (hu : u ≤ k),
      decState (U.msgAt b X u hu) =
        runBitSlice (P.step 0) P.start
          (fun idx : Fin target.val =>
            gr14AdjustedPRG hm f (b, mergeSubsetStrings S_tgt w_out X)
              ⟨idx.val, lt_trans idx.isLt target.isLt⟩)
          (finSlice target.val 0 (colexCut t k target u) (colexCut_le_target target u)) := by
    intro b X u hu
    induction u with
    | zero =>
        have h0 : finSlice target.val 0 (colexCut t k target 0) (colexCut_le_target target 0) =
            [] := by
          unfold finSlice
          have hc : colexCut t k target 0 = 0 := colexCut_zero target
          simp [hc]
        rw [h0]
        exact hdec_zero
    | succ u ih =>
        dsimp only [ConservativeUnicastProtocol.msgAt, U]
        rw [hdec_enc, ih (Nat.le_of_lt hu)]
        rw [hrun_congr _ _ _ _ (fun idx hidx => hbit_agree b X ⟨u, hu⟩ idx hidx)]
        rw [← runBitSlice_append,
          finSlice_append (Nat.zero_le _) (colexCut_mono target (Nat.le_succ u))
            (colexCut_le_target target (u + 1))]
  have hU_eval : ∀ (b : Fin m → Bool) (X : Fin k → Fin r → Bool),
      U.eval (by omega) b X =
        P.eval (fun j : Fin target.val =>
          gr14AdjustedPRG hm f (b, mergeSubsetStrings S_tgt w_out X)
            ⟨j.val, lt_trans j.isLt target.isLt⟩) := by
    intro b X
    dsimp only [ConservativeUnicastProtocol.eval, U, MultiPassBitBP.eval]
    rw [hmsg_sim b X (k - 1) (by omega)]
    have hsuf_eq : (fun d : Fin (k - ((k - 1) + 1)) => Fin.elim0 (d.cast (by omega))) =
        suffixInputs X ((k - 1) + 1) := by
      funext d; exact Fin.elim0 (d.cast (by omega))
    rw [hsuf_eq, hrun_congr _ _ _ _ (fun idx hidx => hbit_agree b X ⟨k - 1, by omega⟩ idx hidx)]
    rw [← runBitSlice_append,
      finSlice_append (Nat.zero_le _) (colexCut_mono target (Nat.le_succ (k - 1)))
        (colexCut_le_target target ((k - 1) + 1))]
    have htop : finSlice target.val 0 (colexCut t k target ((k - 1) + 1))
        (colexCut_le_target target ((k - 1) + 1)) = List.finRange target.val := by
      have hct : colexCut t k target ((k - 1) + 1) = target.val := by
        rw [show (k - 1) + 1 = k by omega]; exact colexCut_top target
      have hcast : ∀ (n : Nat) (hn : n = target.val) (hle : n ≤ target.val),
          finSlice target.val 0 n hle = finSlice target.val 0 target.val le_rfl := by
        intro n hn _; subst hn; rfl
      rw [hcast _ hct (colexCut_le_target target ((k - 1) + 1)), finSlice_full]
    rw [htop]
    simp [List.finRange_succ]
  -- Compare `unifProbFin` and `probEvent (unifDist _)`.
  have hprob_eq :
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin r → Bool)))
        (fun p => decide (U.eval (by omega) p.1 p.2 = firstBit hm (f p.1 p.2))) =
      unifProbFin (fun p : (Fin m → Bool) × (Fin k → Fin r → Bool) =>
        P.eval (fun j : Fin target.val =>
          gr14AdjustedPRG hm f (p.1, mergeSubsetStrings S_tgt w_out p.2)
            ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
          gr14AdjustedPRG hm f (p.1, mergeSubsetStrings S_tgt w_out p.2) target) := by
    unfold probEvent unifProbFin unifDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1; congr 1; congr 1
    ext ⟨b, X⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, beq_iff_eq]
    rw [hU_eval b X]
    have hat : gr14AdjustedPRG hm f (b, mergeSubsetStrings S_tgt w_out X) target =
        firstBit hm (f b X) := by
      unfold gr14AdjustedPRG; congr 2; funext j; exact mergeSubsetStrings_at S_tgt w_out X j
    rw [hat]
  have hbias_U : 1 / 2 + ε <
      probEvent (unifDist ((Fin m → Bool) × (Fin k → Fin r → Bool)))
        (fun p => decide (U.eval (by omega) p.1 p.2 = firstBit hm (f p.1 p.2))) := by
    rw [hprob_eq]
    exact lt_of_lt_of_le hP hw_out
  have hlb := hC U hbias_U
  dsimp only [U] at hlb
  omega

/-- **Definition-8 Next-Bit PRG -> Definition-7 Distinguishing Advantage (`MultiPassBitBP 1 S M`):**
Any Definition-8 `ε`-next-bit PRG for space `S` fools every `1`-pass space-`S` branching program
`B : MultiPassBitBP 1 S M` within distinguishing advantage `M * ε`. -/
theorem nextBitPRG_implies_distAdvFin_le {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {M S : Nat} (G : Seed → Fin M → Bool) {ε : ℚ} (_hε : 0 ≤ ε)
    (hPRG : IsNextBitSpacePRG G S ε) (B : MultiPassBitBP 1 S M) :
    distAdvFin G B.eval ≤ (M : ℚ) * ε := by
  by_cases hM : M = 0
  · subst hM
    unfold distAdvFin genProbFin unifProbFin
    have huniq : ∀ y : Fin 0 → Bool, y = fun i => Fin.elim0 i := fun y => funext fun i => Fin.elim0 i
    have hgen :
        ((Finset.univ.filter fun z : Seed => B.eval (G z) = true).card : ℚ) /
          (Fintype.card Seed : ℚ) =
        if B.eval (fun i => Fin.elim0 i) = true then 1 else 0 := by
      have hcard : (Fintype.card Seed : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Fintype.card_pos (α := Seed))
      by_cases hB : B.eval (fun i => Fin.elim0 i) = true
      · have hf : (Finset.univ.filter fun z : Seed => B.eval (G z) = true) = Finset.univ := by
          ext z; simp [huniq (G z), hB]
        rw [hf, Finset.card_univ, div_self hcard]
        simp only [hB, ↓reduceIte]
      · have hf : (Finset.univ.filter fun z : Seed => B.eval (G z) = true) = ∅ := by
          ext z; simp [huniq (G z), hB]
        rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
        simp [hB]
    have hunif :
        ((Finset.univ.filter fun y : Fin 0 → Bool => B.eval y = true).card : ℚ) /
          (Fintype.card (Fin 0 → Bool) : ℚ) =
        if B.eval (fun i => Fin.elim0 i) = true then 1 else 0 := by
      have hcard : (Fintype.card (Fin 0 → Bool) : ℚ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Fintype.card_pos (α := Fin 0 → Bool))
      by_cases hB : B.eval (fun i => Fin.elim0 i) = true
      · have hf : (Finset.univ.filter fun y : Fin 0 → Bool => B.eval y = true) = Finset.univ := by
          ext y; simp [huniq y, hB]
        rw [hf, Finset.card_univ, div_self hcard]
        simp only [hB, ↓reduceIte]
      · have hf : (Finset.univ.filter fun y : Fin 0 → Bool => B.eval y = true) = ∅ := by
          ext y; simp [huniq y, hB]
        rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
        simp [hB]
    rw [hgen, hunif, sub_self, abs_zero]
    simp
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    obtain ⟨target, flip, r₀, hyao⟩ := bns_yao_hybrid_predictor hMpos G B.eval
    -- Compile `bnsNextBitPred B.eval flip target r₀` into a `1`-pass predictor on `Fin target.val`.
    let sufSlice := finSlice M target.val M le_rfl
    let P : MultiPassBitBP 1 S target.val :=
      { start := B.start
        step := fun p j => B.step p ⟨j.val, lt_trans j.isLt target.isLt⟩
        accept := fun st => xor (xor (B.accept (runBitSlice (B.step 0) st r₀ sufSlice)) flip) (!r₀ target) }
    have hP_eq : ∀ z : Seed,
        P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) =
        bnsNextBitPred B.eval flip target r₀ (G z) := by
      intro z
      dsimp only [P, MultiPassBitBP.eval, bnsNextBitPred]
      simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil]
      congr 3
      let yHyb : Fin M → Bool := fun j => if j.val < target.val then G z j else r₀ j
      have hfull : List.finRange M = finSlice M 0 target.val (le_of_lt target.isLt) ++ sufSlice := by
        rw [finSlice_append (Nat.zero_le _) (le_of_lt target.isLt) le_rfl, finSlice_full]
      rw [hfull, runBitSlice_append]
      have hpref :
          runBitSlice (fun j => B.step 0 ⟨j.val, lt_trans j.isLt target.isLt⟩) B.start
            (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩)
            (List.finRange target.val) =
          runBitSlice (B.step 0) B.start yHyb (finSlice M 0 target.val (le_of_lt target.isLt)) := by
        unfold runBitSlice
        have hmap : finSlice M 0 target.val (le_of_lt target.isLt) =
            (List.finRange target.val).map fun j => ⟨j.val, lt_trans j.isLt target.isLt⟩ := by
          apply List.map_injective_iff.mpr Fin.val_injective
          rw [List.map_map]
          apply List.ext_getElem
          · simp [finSlice]
          · intro i hi1 hi2
            simp [finSlice]
        rw [hmap, List.foldl_map]
        have hstep_eq : ∀ (l : List (Fin target.val)) (st : Fin (2 ^ S)),
            l.foldl (fun s j => B.step 0 ⟨j.val, lt_trans j.isLt target.isLt⟩ s
              (G z ⟨j.val, lt_trans j.isLt target.isLt⟩)) st =
            l.foldl (fun s j => B.step 0 ⟨j.val, lt_trans j.isLt target.isLt⟩ s
              (yHyb ⟨j.val, lt_trans j.isLt target.isLt⟩)) st := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a rest ih =>
              intro st
              simp only [List.foldl_cons, yHyb, a.isLt, ↓reduceIte]
              exact ih _
        exact hstep_eq (List.finRange target.val) B.start
      rw [hpref]
      have hsuf : ∀ (l : List (Fin M)) (st : Fin (2 ^ S)),
          (∀ j ∈ l, target.val ≤ j.val) →
          runBitSlice (B.step 0) st r₀ l = runBitSlice (B.step 0) st yHyb l := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a rest ih =>
            intro st hall
            have ha : ¬ (a.val < target.val) := not_lt.mpr (hall a (List.mem_cons_self ..))
            simp only [runBitSlice, List.foldl_cons, yHyb, ha, ↓reduceIte]
            exact ih _ fun j hj => hall j (List.mem_cons_of_mem a hj)
      exact hsuf sufSlice _ fun j hj => (mem_finSlice_bounds le_rfl hj).1
    have hpred := hPRG target P
    have hle_eps : unifProbFin (fun z : Seed =>
        bnsNextBitPred B.eval flip target r₀ (G z) == G z target) - 1 / 2 ≤ ε := by
      have heq : (fun z : Seed => bnsNextBitPred B.eval flip target r₀ (G z) == G z target) =
          fun z : Seed =>
            P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
              G z target := by
        funext z; rw [hP_eq z]
      rw [heq]
      exact (abs_le.mp hpred).2
    have hdiv : distAdvFin G B.eval / (M : ℚ) ≤ ε := le_trans hyao hle_eps
    have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
    exact (div_le_iff₀ hMq).mp hdiv |> fun h => by linarith

/-- Compiles any `ROBP (2 ^ S) M` (`NisanZuckermanBlockSourcePRG`) into a `1`-pass
`MultiPassBitBP 1 S M` with identical evaluation on every `y : Fin M → Bool`. -/
def robpToMultiPassBitBP {S M : Nat} (R : ROBP (2 ^ S) M) : MultiPassBitBP 1 S M where
  start := R.start
  step _ := R.step
  accept := R.acc

/-- Pointwise evaluation equivalence between `robpToMultiPassBitBP R` and `robpEval R`. -/
theorem eval_robpToMultiPassBitBP {S M : Nat} (R : ROBP (2 ^ S) M) (y : Fin M → Bool) :
    (robpToMultiPassBitBP R).eval y = robpEval R y := by
  dsimp only [MultiPassBitBP.eval, robpToMultiPassBitBP, robpEval]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil]
  congr 1
  have hrun : ∀ (m : Nat) (hm : m ≤ M),
      runBitSlice R.step R.start y (finSlice M 0 m hm) =
        robpRunFrom R R.start 0 m (by omega) (fun i => y ⟨i.val, by omega⟩) := by
    intro m hm
    induction m with
    | zero => simp [finSlice, runBitSlice, robpRunFrom]
    | succ m ih =>
        have hsplit : finSlice M 0 (m + 1) hm =
            finSlice M 0 m (Nat.le_of_lt hm) ++ [⟨m, hm⟩] := by
          apply List.map_injective_iff.mpr Fin.val_injective
          rw [List.map_append]
          apply List.ext_getElem
          · simp [finSlice]
          · intro i hi1 hi2
            simp only [List.length_map, List.length_append, List.length_singleton] at hi1 hi2
            by_cases him : i < m
            · simp [finSlice, List.getElem_append_left, him]
            · have hi_eq : i = m := by
                have : (finSlice M 0 (m + 1) hm).length = m + 1 := by simp [finSlice]
                omega
              subst hi_eq
              simp [finSlice]
        rw [hsplit, runBitSlice_append, ih (Nat.le_of_lt hm)]
        simp [runBitSlice, robpRunFrom]
  rw [← finSlice_full M, hrun M le_rfl]

/-- **Definition-8 Next-Bit PRG -> `NisanZuckermanBlockSourcePRG.robpFools`:**
Any Definition-8 `ε`-next-bit PRG for space `S` fools every `ROBP (2 ^ S) M` within `M * ε`. -/
theorem nextBitPRG_implies_robpFools {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {M S : Nat} (G : Seed → Fin M → Bool) {ε : ℚ} (hε : 0 ≤ ε)
    (hPRG : IsNextBitSpacePRG G S ε) :
    robpFools (2 ^ S) M G ((M : ℚ) * ε) := by
  intro R
  have hB := nextBitPRG_implies_distAdvFin_le G hε hPRG (robpToMultiPassBitBP R)
  have heq_gen : robpProb R (mapDist G (unifDist Seed)) =
      genProbFin G (robpToMultiPassBitBP R).eval := by
    rw [robpProb, probEvent_mapDist]
    unfold probEvent genProbFin unifProbFin unifDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1; congr 1; congr 1; ext z; simp [eval_robpToMultiPassBitBP]
  have heq_unif : robpProb R (unifDist (Fin M → Bool)) =
      unifProbFin (robpToMultiPassBitBP R).eval := by
    unfold robpProb probEvent unifProbFin unifDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1; congr 1; congr 1; ext y; simp [eval_robpToMultiPassBitBP]
  rw [heq_gen, heq_unif]
  exact hB

end Lemmas18And19

/-! ## Section 4: Explicit `O(log² N)`-Seed Logspace PRG (`GR14 Corollary 20`) -/

section Corollary20

/-- Absorption identity `(k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k`. -/
private theorem succ_mul_choose_succ_eq : ∀ n k : Nat,
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [Nat.choose]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_succ_eq n (k + 1)
      have ih2 := succ_mul_choose_succ_eq n k
      have hpas : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      calc (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1))
          = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
              (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n.choose k + n.choose (k + 1)) +
              (n + 1) * n.choose (k + 1) := by rw [ih2, hpas, ih1]
        _ = (n + 1 + 1) * (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by rw [← hpas]

/-- Elementary binomial lower bound: `M ^ k ≤ Nat.choose (k * M) k` for all `k` and `1 ≤ M`. -/
theorem pow_le_choose_mul (k M : Nat) (hM : 1 ≤ M) : M ^ k ≤ Nat.choose (k * M) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hmul : (k + 1) * Nat.choose ((k + 1) * M) (k + 1) =
          ((k + 1) * M) * Nat.choose ((k + 1) * M - 1) k := by
        have hpos : 1 ≤ (k + 1) * M := by nlinarith
        have hstep := succ_mul_choose_succ_eq ((k + 1) * M - 1) k
        have hsub : (k + 1) * M - 1 + 1 = (k + 1) * M := by omega
        rwa [hsub] at hstep
      have hmono : Nat.choose (k * M) k ≤ Nat.choose ((k + 1) * M - 1) k := by
        refine Nat.choose_le_choose k ?_
        have : (k + 1) * M = k * M + M := by ring
        omega
      have h1 : (k + 1) * M ^ (k + 1) ≤ (k + 1) * Nat.choose ((k + 1) * M) (k + 1) := by
        rw [hmul, Nat.pow_succ]
        calc
          (k + 1) * (M ^ k * M) = ((k + 1) * M) * M ^ k := by ring
          _ ≤ ((k + 1) * M) * Nat.choose (k * M) k := Nat.mul_le_mul_left _ ih
          _ ≤ ((k + 1) * M) * Nat.choose ((k + 1) * M - 1) k := Nat.mul_le_mul_left _ hmono
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos k)

/-- Explicit bijection flattening `Fin a → Fin b → Bool` into `Fin (a * b) → Bool`. -/
def flatBlocksEquiv (a b : Nat) : (Fin (a * b) → Bool) ≃ (Fin a → Fin b → Bool) where
  toFun z i j := z ⟨i.val * b + j.val, by
    have h1 : i.val + 1 ≤ a := i.isLt
    have h2 : j.val < b := j.isLt
    calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left h2 _
      _ = (i.val + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h1⟩
  invFun f idx :=
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by have := idx.isLt; subst hb0; simp at this
    f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩
      ⟨idx.val % b, Nat.mod_lt idx.val hb⟩
  left_inv z := by
    funext idx
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by have := idx.isLt; subst hb0; simp at this
    dsimp only
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv f := by
    funext i j
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    dsimp only
    have h1 : (⟨(i.val * b + j.val) / b,
        Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ by
          have hi : i.val + 1 ≤ a := i.isLt
          have hj : j.val < b := j.isLt
          calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left hj _
            _ = (i.val + 1) * b := by ring
            _ ≤ a * b := Nat.mul_le_mul_right b hi)⟩ : Fin a) = i := by
      apply Fin.ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have h2 : (⟨(i.val * b + j.val) % b, Nat.mod_lt _ hb⟩ : Fin b) = j := by
      apply Fin.ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [h1, h2]

/-- Total seed length `m + (b * 2 ^ c') * r = O_{c, c'}(log² N)` of the GR14 Corollary 20 PRG. -/
def gr14PRGSeedLen (b c c' : Nat) : Nat :=
  gr14M b c + (b * 2 ^ c') * gr14R b c

/-- Output bit-length `Nat.choose (b * 2 ^ c') b ≥ 2 ^ (c' * b) = N ^ c'` of the GR14 PRG. -/
def gr14PRGOutLen (b c' : Nat) : Nat :=
  Nat.choose (b * 2 ^ c') b

/-- Bijection flattening the GR14 Corollary 20 seed space into `Fin (gr14PRGSeedLen b c c') → Bool`. -/
def gr14SeedEquiv (b c c' : Nat) :
    (Fin (gr14PRGSeedLen b c c') → Bool) ≃
      ((Fin (gr14M b c) → Bool) × (Fin (b * 2 ^ c') → Fin (gr14R b c) → Bool)) :=
  (splitBitsEquiv (gr14M b c) ((b * 2 ^ c') * gr14R b c)).trans
    (Equiv.prodCongr (Equiv.refl _) (flatBlocksEquiv (b * 2 ^ c') (gr14R b c)))

/-- `0 < gr14M b c` whenever `1 ≤ b` and `1 ≤ c`. -/
theorem gr14M_pos {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) : 0 < gr14M b c := by
  have h64 := gr14BaseB0_ge_64 hb hc
  unfold gr14M; omega

/-- **GR14 Corollary 20 Explicit `O(log² N)`-Seed Logspace PRG (`gr14PRG`):**
Stretches `gr14PRGSeedLen b c c' = O_{c, c'}(b²)` uniform bits to `gr14PRGOutLen b c' ≥ 2 ^ (c' * b)`
pseudorandom bits by evaluating the first bit of `composedExt (gr14BaseExt b c) b` across all
`b`-subsets of `b * 2 ^ c'` strings in anti-lexicographic (`colex`) order. -/
noncomputable def gr14PRG (b c c' : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (z : Fin (gr14PRGSeedLen b c c') → Bool) : Fin (gr14PRGOutLen b c') → Bool :=
  gr14AdjustedPRG (t := b * 2 ^ c') (k := b) (gr14M_pos hb hc)
    (composedExt (gr14BaseExt b c) b) (gr14SeedEquiv b c c' z)

/-- Bijective reindexing of seed space preserves `IsNextBitSpacePRG`. -/
private theorem isNextBitSpacePRG_comp_equiv {Seed₁ Seed₂ : Type}
    [Fintype Seed₁] [Fintype Seed₂] [Nonempty Seed₁] [Nonempty Seed₂] {M S : Nat}
    (e : Seed₁ ≃ Seed₂) (G : Seed₂ → Fin M → Bool) {ε : ℚ}
    (h : IsNextBitSpacePRG G S ε) :
    IsNextBitSpacePRG (fun z => G (e z)) S ε := by
  intro target P
  have hEq :
      unifProbFin (fun z : Seed₁ =>
        P.eval (fun j : Fin target.val => G (e z) ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
          G (e z) target) =
      unifProbFin (fun z : Seed₂ =>
        P.eval (fun j : Fin target.val => G z ⟨j.val, lt_trans j.isLt target.isLt⟩) ==
          G z target) := by
    unfold unifProbFin
    rw [Fintype.card_congr e]
    congr 2
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      simpa using (Finset.mem_filter.mp hw).2
  rw [hEq]
  exact h target P

/-- **GR14 Corollary 20 (`O(log² N)`-Seed `N^{-c}` Next-Bit PRG for Logspace):**
For every `b ≥ 1`, `c ≥ 1`, `c' ≥ 1` (`N = 2 ^ b`), `gr14PRG b c c' hb hc`:
1. Produces `gr14PRGOutLen b c' ≥ 2 ^ (c' * b) = N ^ c'` output bits;
2. Uses `gr14PRGSeedLen b c c' ≤ (52 * (c + 2) * b + 192) * (b * 2 ^ c' + 1) = O_{c, c'}(log² N)`
   seed bits;
3. Is a Definition-8 `N^{-c}`-next-bit PRG for every space bound `S ≤ b = log₂ N`. -/
theorem gr14_cor20_nextbit_space_prg (b c c' : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    2 ^ (c' * b) ≤ gr14PRGOutLen b c' ∧
    gr14PRGSeedLen b c c' ≤ (52 * (c + 2) * b + 192) * (b * 2 ^ c' + 1) ∧
    ∀ S : Nat, S ≤ b →
      IsNextBitSpacePRG (gr14PRG b c c' hb hc) S ((1 : ℚ) / (2 ^ b : ℚ) ^ c) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold gr14PRGOutLen
    have hpow : 2 ^ (c' * b) = (2 ^ c') ^ b := by rw [← Nat.pow_mul]
    rw [hpow]
    exact pow_le_choose_mul b (2 ^ c') Nat.one_le_two_pow
  · unfold gr14PRGSeedLen
    have hm := gr14M_le_linear hb hc
    have hr := gr14R_le_linear hb hc
    have hm_le : gr14M b c ≤ 52 * (c + 2) * b + 192 := by nlinarith
    calc
      gr14M b c + b * 2 ^ c' * gr14R b c
          ≤ (52 * (c + 2) * b + 192) + b * 2 ^ c' * (52 * (c + 2) * b + 192) :=
            Nat.add_le_add hm_le (Nat.mul_le_mul_left _ hr)
      _ = (52 * (c + 2) * b + 192) * (b * 2 ^ c' + 1) := by ring
  · intro S hSb
    obtain ⟨hExt, hErrLt, hDiff⟩ := gr14_cor20_baseExt_isStrongExtractor hb hc
    have hε_nn : (0 : ℚ) ≤ (3 : ℚ) / (2 : ℚ) ^ (gr14ErrExp b c + 2) := by positivity
    have hpow_cb : (1 : ℚ) / (2 ^ b : ℚ) ^ c = (1 : ℚ) / (2 : ℚ) ^ (c * b) := by
      rw [← pow_mul, mul_comm]
    rw [hpow_cb]
    refine isNextBitSpacePRG_comp_equiv (gr14SeedEquiv b c c') _ ?_
    refine gr14_lemma19_conservative_unicast_prg (gr14M_pos hb hc) hb
      (composedExt (gr14BaseExt b c) b) (C := b + 1) ?_ (by omega)
    intro P hbias
    have hlt := gr14_theorem17_firstBit_unicast_lb_dyadic (gr14M_pos hb hc) (by omega)
      (gr14BaseExt b c) hε_nn hExt hErrLt P (le_of_lt hbias)
    have hr_ge : gr14T0 b c ≤ gr14R b c := Nat.sub_le _ _
    have hsub : gr14R b c = gr14T0 b c + ((c + 2) * b + 2) := by omega
    nlinarith

/-- Elementary quadratic-vs-exponential bound: `200 * b ^ 2 < 2 ^ (2 * b - 9)` for all `b ≥ 12`. -/
private theorem quadratic_lt_two_pow_of_ge_twelve : ∀ b : Nat, 12 ≤ b → 200 * b ^ 2 < 2 ^ (2 * b - 9)
  | b, hb => by
      induction b with
      | zero => omega
      | succ k ih =>
          by_cases hk : 12 ≤ k
          · have h1 := ih hk
            have hexp : 2 * (k + 1) - 9 = (2 * k - 9) + 2 := by omega
            rw [hexp, Nat.pow_add]
            have hsq : 200 * (k + 1) ^ 2 ≤ 4 * (200 * k ^ 2) := by nlinarith
            omega
          · have hk11 : k = 11 := by omega
            subst hk11
            norm_num

/-- **GR14 Corollary 20 Strict Polynomial Stretch (`log₂ N ≥ 12`):**
For every `b ≥ 12`, `c ≥ 1`, `c' ≥ 2` with `c + 2 ≤ 128` (in particular all `1 ≤ c ≤ 126`),
`gr14PRGSeedLen b c c' < 2 ^ (c' * b) ≤ gr14PRGOutLen b c'`. -/
theorem gr14_cor20_strict_stretch {b c c' : Nat} (hb : 12 ≤ b) (hc : 1 ≤ c) (hc' : 2 ≤ c')
    (hc_bd : c + 2 ≤ 128) :
    gr14PRGSeedLen b c c' < 2 ^ (c' * b) ∧ 2 ^ (c' * b) ≤ gr14PRGOutLen b c' := by
  obtain ⟨hout, hseed, _⟩ := gr14_cor20_nextbit_space_prg b c c' (by omega) hc
  refine ⟨?_, hout⟩
  have h1 : 52 * (c + 2) * b + 192 ≤ 68 * (c + 2) * b := by nlinarith
  have h2 : b * 2 ^ c' + 1 ≤ 2 * (b * 2 ^ c') := by
    have : 1 ≤ b * 2 ^ c' := Nat.mul_pos (by omega) (Nat.two_pow_pos c')
    omega
  have hseed2 : gr14PRGSeedLen b c c' ≤ 136 * (c + 2) * b ^ 2 * 2 ^ c' := by
    calc
      gr14PRGSeedLen b c c' ≤ (52 * (c + 2) * b + 192) * (b * 2 ^ c' + 1) := hseed
      _ ≤ (68 * (c + 2) * b) * (2 * (b * 2 ^ c')) := Nat.mul_le_mul h1 h2
      _ = 136 * (c + 2) * b ^ 2 * 2 ^ c' := by ring
  have hquad := quadratic_lt_two_pow_of_ge_twelve b hb
  have hpow_split : 2 ^ (c' * b) = 2 ^ c' * 2 ^ (c' * (b - 1)) := by
    rw [← Nat.pow_add]
    congr 1
    have : b = (b - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hpow_c' : 2 ^ (2 * b - 2) ≤ 2 ^ (c' * (b - 1)) := by
    refine Nat.pow_le_pow_right (by omega) ?_
    have : 2 * (b - 1) ≤ c' * (b - 1) := Nat.mul_le_mul_right (b - 1) hc'
    omega
  have hpow_c_split : 128 * 2 ^ (2 * b - 9) = 2 ^ (2 * b - 2) := by
    have : 2 * b - 2 = (2 * b - 9) + 7 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hlt_inner : 136 * (c + 2) * b ^ 2 < 2 ^ (c' * (b - 1)) := by
    calc
      136 * (c + 2) * b ^ 2 ≤ (c + 2) * (200 * b ^ 2) := by nlinarith
      _ < (c + 2) * 2 ^ (2 * b - 9) := Nat.mul_lt_mul_of_pos_left hquad (by omega)
      _ ≤ 128 * 2 ^ (2 * b - 9) := Nat.mul_le_mul_right _ hc_bd
      _ = 2 ^ (2 * b - 2) := hpow_c_split
      _ ≤ 2 ^ (c' * (b - 1)) := hpow_c'
  have hlt_full : 136 * (c + 2) * b ^ 2 * 2 ^ c' < 2 ^ (c' * b) := by
    rw [hpow_split, Nat.mul_comm (2 ^ c')]
    exact Nat.mul_lt_mul_of_pos_right hlt_inner (Nat.two_pow_pos c')
  exact lt_of_le_of_lt hseed2 hlt_full

/-- Truncated `N ^ c' = 2 ^ (c' * b)`-bit GR14 PRG with error exponent `c + c'` for direct
Definition-7 distinguishing security against `ROBP (2 ^ b) (2 ^ (c' * b))` and
`MultiPassBitBP 1 b (2 ^ (c' * b))`. -/
noncomputable def gr14TruncPRG (b c c' : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (z : Fin (gr14PRGSeedLen b (c + c') c') → Bool) : Fin (2 ^ (c' * b)) → Bool :=
  let hout := (gr14_cor20_nextbit_space_prg b (c + c') c' hb (by omega)).1
  fun i => gr14PRG b (c + c') c' hb (by omega) z ⟨i.val, lt_of_lt_of_le i.isLt hout⟩

/-- **GR14 Corollary 20 Definition-7 Distinguisher & `ROBP` Fooling Theorem
(`gr14_cor20_robp_distinguisher_prg`):**
For every `b ≥ 1`, `c ≥ 1`, `c' ≥ 1` (`N = 2 ^ b`), `gr14TruncPRG b c c' hb hc`:
1. Uses seed length `gr14PRGSeedLen b (c + c') c' ≤ (52 * (c + c' + 2) * b + 192) * (b * 2 ^ c' + 1)`
   (`= O_{c, c'}(log² N)`);
2. Fools every width-`2 ^ b` length-`N ^ c'` `ROBP` within error `N^{-c}` (`robpFools`);
3. Fools every `1`-pass space-`b` `MultiPassBitBP 1 b (N ^ c')` within `distAdvFin ≤ N^{-c}`. -/
theorem gr14_cor20_robp_distinguisher_prg (b c c' : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    gr14PRGSeedLen b (c + c') c' ≤ (52 * (c + c' + 2) * b + 192) * (b * 2 ^ c' + 1) ∧
    robpFools (2 ^ b) (2 ^ (c' * b)) (gr14TruncPRG b c c' hb hc) ((1 : ℚ) / (2 ^ b : ℚ) ^ c) ∧
    ∀ B : MultiPassBitBP 1 b (2 ^ (c' * b)),
      distAdvFin (gr14TruncPRG b c c' hb hc) B.eval ≤ (1 : ℚ) / (2 ^ b : ℚ) ^ c := by
  obtain ⟨hout, hseed, hnb⟩ := gr14_cor20_nextbit_space_prg b (c + c') c' hb (by omega)
  have hnb_trunc : IsNextBitSpacePRG (gr14TruncPRG b c c' hb hc) b
      ((1 : ℚ) / (2 ^ b : ℚ) ^ (c + c')) := by
    intro target P
    exact hnb b le_rfl ⟨target.val, lt_of_lt_of_le target.isLt hout⟩ P
  have hprod_eq :
      ((2 ^ (c' * b) : Nat) : ℚ) * ((1 : ℚ) / (2 ^ b : ℚ) ^ (c + c')) =
        (1 : ℚ) / (2 ^ b : ℚ) ^ c := by
    have h1 : ((2 ^ (c' * b) : Nat) : ℚ) = (2 ^ b : ℚ) ^ c' := by
      rw [Nat.mul_comm, Nat.pow_mul]; norm_cast
    rw [h1, pow_add]
    have h2 : (2 ^ b : ℚ) ^ c ≠ 0 := by positivity
    have h3 : (2 ^ b : ℚ) ^ c' ≠ 0 := by positivity
    field_simp [h2, h3]
  refine ⟨hseed, ?_, ?_⟩
  · have hrf := nextBitPRG_implies_robpFools (gr14TruncPRG b c c' hb hc) (by positivity) hnb_trunc
    rwa [hprod_eq] at hrf
  · intro B
    have hda := nextBitPRG_implies_distAdvFin_le (gr14TruncPRG b c c' hb hc) (by positivity) hnb_trunc B
    rwa [hprod_eq] at hda

/-- **GR14 `O(log² N)` Deterministic `BPL` / Bounded-Error Space Simulation:**
For every `b ≥ 3`, `c' ≥ 1`, `gr14TruncPRG b 1 c'` fools every bounded-error width-`2 ^ b`,
length-`2 ^ (c' * b)` randomized space-`b` machine strictly around `1/2`, so exhaustive seed
enumeration `detEnumPRG` decides it deterministically using `O_{c'}(b²)` seed bits. -/
theorem gr14_deterministic_logspace_sim (b c' : Nat) (hb : 3 ≤ b) :
    gr14PRGSeedLen b (1 + c') c' ≤ (52 * (1 + c' + 2) * b + 192) * (b * 2 ^ c' + 1) ∧
    ∀ (M : RandSpaceStepMachine b (2 ^ (c' * b))) (ans : Bool),
      HasBoundedError M ans →
      SimulatesWithPRG (gr14TruncPRG b 1 c' (by omega) le_rfl) M ans ∧
      detEnumPRG (gr14TruncPRG b 1 c' (by omega) le_rfl) M = ans := by
  obtain ⟨hseed, hrf, _⟩ := gr14_cor20_robp_distinguisher_prg b 1 c' (by omega) le_rfl
  have hε : (1 : ℚ) / (2 ^ b : ℚ) ^ 1 < (1 : ℚ) / 6 := by
    rw [pow_one]
    have h8 : (8 : ℚ) ≤ (2 ^ b : ℚ) := by
      have : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
      exact_mod_cast this
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  exact ⟨hseed, fun M ans hErr =>
    boundedError_of_robpFools (gr14TruncPRG b 1 c' (by omega) le_rfl) hε hrf M ans hErr⟩

end Corollary20

end PNP.GR14SpacePRGSeedSqTheorem
