/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.PS17BeyondLogDisjCore

/-!
# Beyond-`log n` `DISJ_{n,k}` Lower & Simultaneous Upper Bounds (`Theorems 4.3, 4.5, 4.6, 4.8`)

This module finishes Section 4 of Vladimir V. Podolskii and Alexander A. Sherstov, *"Inner Product
and Set Disjointness: Beyond Logarithmically Many Parties"* (ECCC Report No. 184, 2017; *ACM
Transactions on Computation Theory* 12(4):24, 2020, `doi:10.1145/3428671`), building on
`PNP.PS17BeyondLogDisjCore`:

1. **Truncated-Weight `ℓ`-Discrepancy (`Theorem 4.3`):**
   - Proves `ps17_sigma_l_discrepancy_ub` and `ps17_sigma_l_discrepancy_binomLe_ub` for
     `⊕ᵢ DISJ_{nᵢ,k}` under `⊗ᵢ σ_{nᵢ,k,ℓ}` for every `1 ≤ ℓ ≤ k`.

2. **Composition Lower Bound & Tight `UDISJ`/`DISJ` Bounds (`Theorems 4.5, 4.6, 4.8`):**
   - Proves the composition lower bound `ps17_composed_udisj_lb` (`Theorem 4.5`) for `f ∘ UDISJ_{r,k}`.
   - Proves the `[PS17-E1]` repaired polynomial lower bound `ps17_udisj_rand_nof_lb_poly` (`Eq. (4.19)`)
     and tight beyond-`log n` lower bounds `ps17_udisj_rand_nof_lb` and `ps17_disj_rand_nof_lb`
     (`Eq. (4.20)`) for all `n ≥ 2` and `k ≥ log_2 n`.
   - Proves the matching simultaneous randomized upper bound `ps17_disj_simultaneous_ub` (`Theorem 4.8`)
     via random row-mask reduction to `PS17CylinderAndGIPCore.ps17_gip_simultaneous_ub`.
-/

set_option autoImplicit false

namespace PNP.PS17BeyondLogDisjTheorem

open scoped BigOperators
open Finset
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.PS17CylinderAndGIPCore
open PNP.PS17BeyondLogDisjCore

private theorem dite_t {α : Type*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by simp [h]

private theorem dite_f {α : Type*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : ¬ p) : (if hp : p then a hp else b hp) = b h := by simp [h]

private def prefixLCyl (k l : Nat) : Finset (Fin k) :=
  Finset.univ.filter fun j => j.val < l

private theorem ps17Weight_tailPrefix {k l : Nat} (hlk : l ≤ k) (u : Fin k → Bool)
    (hu : ∀ j : Fin k, l ≤ j.val → u j = true) :
    ps17Weight u = ps17Weight (fun i : Fin l => u (i.castLE hlk)) + (k - l) := by
  have hsub : (Finset.univ.filter fun j : Fin k => u j = true) =
      (Finset.univ.filter fun i : Fin l => u (i.castLE hlk) = true).map
        ⟨Fin.castLE hlk, Fin.castLE_injective hlk⟩ ∪
      Finset.univ.filter fun j : Fin k => l ≤ j.val := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.ext_iff]
    constructor
    · intro hj; by_cases hjl : j.val < l
      · exact Or.inl ⟨⟨j.val, hjl⟩, hj, rfl⟩
      · exact Or.inr (by omega)
    · rintro (⟨i, hi, heq⟩ | hge)
      · rwa [← Fin.ext heq]
      · exact hu j hge
  have hdisj : Disjoint ((Finset.univ.filter fun i : Fin l => u (i.castLE hlk) = true).map
        ⟨Fin.castLE hlk, Fin.castLE_injective hlk⟩)
      (Finset.univ.filter fun j : Fin k => l ≤ j.val) := by
    rw [Finset.disjoint_left]; rintro j h1 h2; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
    exact absurd (Finset.mem_filter.mp h2).2 (not_le_of_gt i.isLt)
  have htail_c : (Finset.univ.filter fun j : Fin k => l ≤ j.val).card = k - l := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j => l ≤ j.val)
    have hlt_c : (Finset.univ.filter fun j : Fin k => ¬ l ≤ j.val).card = l := by
      have hb : (Finset.univ.filter fun j : Fin k => ¬ l ≤ j.val).card = (Finset.univ : Finset (Fin l)).card :=
        Finset.card_bij (fun j hj => (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin l))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin l → Nat) h))
          (fun i _ => ⟨i.castLE hlk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_gt i.isLt⟩, rfl⟩)
      simpa using hb
    rw [Finset.card_univ, Fintype.card_fin] at hcomp; omega
  dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
  rw [hsub, Finset.card_union_of_disjoint hdisj, Finset.card_map, htail_c]

private theorem sigmaDist_reindex {n k l : Nat} (σ : Fin k ≃ Fin k)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    sigmaDist n k l (fun j => X (σ j)) = sigmaDist n k l X ∧
      disjPS17 k n (fun j => X (σ j)) = disjPS17 k n X := by
  have hall (r : Fin n) : (∀ j : Fin k, X (σ j) r = true) ↔ ∀ j : Fin k, X j r = true :=
    ⟨fun h j => σ.apply_symm_apply j ▸ h (σ.symm j), fun h j => h (σ j)⟩
  have hwt (r : Fin n) : ps17Weight (fun j => X (σ j) r) = ps17Weight (fun j => X j r) := by
    dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
    refine Finset.card_bij (fun j _ => σ j) (fun _ hj => by simpa using hj)
      (fun _ _ _ _ h => σ.injective h) (fun j hj => ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)
  have hA : allOnesRows k n (fun j => X (σ j)) = allOnesRows k n X := by
    ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and]; exact hall r
  have h0 : (fun j => X (σ j)) ∈ sigmaSupp0 n k l ↔ X ∈ sigmaSupp0 n k l := by
    simp only [sigmaSupp0, sigmaGoodRows, Finset.mem_filter, Finset.mem_univ, true_and, hwt]
  have h1 : (fun j => X (σ j)) ∈ sigmaSupp1 n k l ↔ X ∈ sigmaSupp1 n k l := by
    simp only [sigmaSupp1, sigmaGoodRows, Finset.mem_filter, Finset.mem_univ, true_and, hA, hwt]
  exact ⟨by simp only [sigmaDist, sigmaDist0, sigmaDist1, h0, h1],
    Bool.eq_iff_iff.mpr (by simp only [disjPS17_eq_true_iff, hA])⟩

private theorem binomLe_lt_of_lt {k l : Nat} (hl : 1 ≤ l) (hlk : l < k) : 2 ^ l < binomLe k l := by
  rw [← binomLe_self l]; dsimp only [binomLe]
  exact Finset.sum_lt_sum (fun i _ => Nat.choose_le_choose i (le_of_lt hlk))
    ⟨1, Finset.mem_range.mpr (by omega), by simp [hlk]⟩

private def tailGoodRows (k l : Nat) : Finset (Fin k → Bool) :=
  (sigmaGoodRows k l).filter fun u => ∀ j : Fin k, l ≤ j.val → u j = true

private def tailBadRows (k l : Nat) : Finset (Fin k → Bool) :=
  sigmaGoodRows k l \ tailGoodRows k l

private theorem card_tailGoodRows {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (tailGoodRows k l).card = 2 ^ l - 1 := by
  have hsg : (tailGoodRows k l).card = (sigmaGoodRows l l).card :=
    Finset.card_bij (fun u _ (j : Fin l) => u (j.castLE hlk))
      (fun u hu => by
        obtain ⟨huG, huT⟩ := Finset.mem_filter.mp hu
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp huG).2
        simp only [sigmaGoodRows, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ps17Weight_tailPrefix hlk u huT] at h1 h2; omega)
      (fun u₁ hu₁ u₂ hu₂ h => funext fun j => if hj : j.val < l then congrFun h ⟨j.val, hj⟩ else
        ((Finset.mem_filter.mp hu₁).2 j (by omega)).trans ((Finset.mem_filter.mp hu₂).2 j (by omega)).symm)
      (fun v hv => ⟨fun j => if hj : j.val < l then v ⟨j.val, hj⟩ else true, by
        have hwt := ps17Weight_tailPrefix hlk (fun j => if hj : j.val < l then v ⟨j.val, hj⟩ else true)
          (fun j hj => by simp [not_lt_of_ge hj])
        have hsub : (fun i : Fin l => if hj : (i.castLE hlk).val < l then
              v ⟨(i.castLE hlk).val, hj⟩ else true) = v :=
          funext fun i => by simp [i.isLt]
        rw [hsub] at hwt
        have hv2 := (Finset.mem_filter.mp hv).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwt]; omega⟩,
          fun j hj => by simp [not_lt_of_ge hj]⟩, funext fun j => by simp [j.isLt]⟩)
  rw [hsg, card_sigmaGoodRows hl le_rfl, binomLe_eq_two_pow_of_le le_rfl]

private theorem card_tailBadRows {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (tailBadRows k l).card = (binomLe k l - 1) - (2 ^ l - 1) := by
  rw [tailBadRows, tailGoodRows, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    ← tailGoodRows, card_sigmaGoodRows hl hlk,
    card_tailGoodRows hl hlk]

private def tailTrueRows (n k l : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun r => ∀ j : Fin k, l ≤ j.val → X j r = true

private noncomputable def liftL {n k l : Nat} (_hlk : l ≤ k) (S : Finset (Fin n))
    (out : {r : Fin n // r ∉ S} → Fin k → Bool)
    (Y : NOFDomain l (fun _ => Fin S.card → Bool)) : NOFDomain k (fun _ => Fin n → Bool) :=
  fun j r =>
    if hr : r ∈ S then
      if hj : j.val < l then Y ⟨j.val, hj⟩ (Fintype.equivFinOfCardEq (Fintype.card_coe S) ⟨r, hr⟩)
      else true
    else out ⟨r, hr⟩ j

private theorem liftL_inj {n k l : Nat} (hlk : l ≤ k) (S : Finset (Fin n))
    (out : {r : Fin n // r ∉ S} → Fin k → Bool) : Function.Injective (liftL hlk S out) := by
  intro Y₁ Y₂ h; funext j t
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hr := congrFun (congrFun h (j.castLE hlk)) (e.symm t).1
  simp only [liftL, Fin.val_castLE, (e.symm t).2, j.isLt, ↓reduceDIte, Fin.eta] at hr
  exact (congrArg (Y₁ j) (e.apply_symm_apply t)).symm.trans (hr.trans (congrArg (Y₂ j) (e.apply_symm_apply t)))

private theorem liftL_props {n k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) (S : Finset (Fin n))
    (out : {r : Fin n // r ∉ S} → Fin k → Bool) (hout : ∀ r, out r ∈ tailBadRows k l)
    (Y : NOFDomain l (fun _ => Fin S.card → Bool)) :
    tailTrueRows n k l (liftL hlk S out Y) = S ∧
      (liftL hlk S out Y ∈ sigmaSupp0 n k l ↔ Y ∈ sigmaSupp0 S.card l l) ∧
      (liftL hlk S out Y ∈ sigmaSupp1 n k l ↔ Y ∈ sigmaSupp1 S.card l l) ∧
      disjPS17 k n (liftL hlk S out Y) = disjPS17 l S.card Y := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hbad_not_tail (r : {r : Fin n // r ∉ S}) : ¬ ∀ j : Fin k, l ≤ j.val → out r j = true := fun h =>
    (Finset.mem_sdiff.mp (hout r)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hout r)).1, h⟩)
  have hbad_not_1 (r : {r : Fin n // r ∉ S}) : ¬ ∀ j : Fin k, out r j = true :=
    sigmaGoodRows_not_allOnes (le_trans hl hlk) _ (Finset.mem_sdiff.mp (hout r)).1
  have ht : tailTrueRows n k l (liftL hlk S out Y) = S := by
    ext r; simp only [tailTrueRows, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r ∈ S
    · refine ⟨fun _ => hr, fun _ j hj => by simp [liftL, hr, not_lt_of_ge hj]⟩
    · refine ⟨fun h => False.elim (hbad_not_tail ⟨r, hr⟩ fun j hj => by
        have hj' := h j hj; dsimp only [liftL] at hj'; rwa [dite_f hr] at hj'),
        fun h => absurd h hr⟩
  have hrow_good (r : Fin n) (hr : r ∈ S) :
      ((fun j => liftL hlk S out Y j r) ∈ sigmaGoodRows k l) ↔
        ((fun j : Fin l => Y j (e ⟨r, hr⟩)) ∈ sigmaGoodRows l l) := by
    have hwt := ps17Weight_tailPrefix hlk (fun j => liftL hlk S out Y j r)
      (fun j hj => by simp [liftL, hr, not_lt_of_ge hj])
    have hsub : (fun j : Fin l => liftL hlk S out Y (j.castLE hlk) r) =
        fun j : Fin l => Y j (e ⟨r, hr⟩) :=
      funext fun j => by simp [liftL, hr, j.isLt, e]
    rw [hsub] at hwt
    simp only [sigmaGoodRows, Finset.mem_filter, Finset.mem_univ, true_and, hwt]; omega
  have hall_eq : allOnesRows k n (liftL hlk S out Y) =
      (allOnesRows l S.card Y).map
        ⟨fun t => (e.symm t).1, fun _ _ h => e.symm.injective (Subtype.ext h)⟩ := by
    ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hr
      by_cases hrS : r ∈ S
      · refine ⟨e ⟨r, hrS⟩, fun i => ?_, congrArg Subtype.val (e.symm_apply_apply ⟨r, hrS⟩)⟩
        have hri := hr (i.castLE hlk)
        dsimp only [liftL] at hri
        simp only [Fin.val_castLE] at hri
        rw [dite_t hrS, dite_t i.isLt] at hri
        simpa [e] using hri
      · exact False.elim (hbad_not_1 ⟨r, hrS⟩ fun j => by
          have hrj := hr j; dsimp only [liftL] at hrj
          rwa [dite_f hrS] at hrj)
    · rintro ⟨t, ht, heq⟩ j
      have hrS : r ∈ S := heq ▸ (e.symm t).2
      dsimp only [liftL]
      rw [dite_t hrS]
      split_ifs with hj
      · have he : e ⟨r, hrS⟩ = t := by
          rw [← Equiv.apply_symm_apply e t]
          exact congrArg e (Subtype.ext heq.symm)
        rw [he]; exact ht ⟨j.val, hj⟩
      · rfl
  have hs0 : liftL hlk S out Y ∈ sigmaSupp0 n k l ↔ Y ∈ sigmaSupp0 S.card l l := by
    simp only [sigmaSupp0, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h t => ?_, fun h r => ?_⟩
    · have h1 := (hrow_good (e.symm t).1 (e.symm t).2).mp (h (e.symm t).1)
      rwa [e.apply_symm_apply] at h1
    · by_cases hrS : r ∈ S
      · exact (hrow_good r hrS).mpr (h (e ⟨r, hrS⟩))
      · have hsub : (fun j => liftL hlk S out Y j r) = out ⟨r, hrS⟩ := funext fun j => by
          dsimp only [liftL]; rw [dite_f hrS]
        rw [hsub]; exact (Finset.mem_sdiff.mp (hout ⟨r, hrS⟩)).1
  have hs1 : liftL hlk S out Y ∈ sigmaSupp1 n k l ↔ Y ∈ sigmaSupp1 S.card l l := by
    simp only [sigmaSupp1, Finset.mem_filter, Finset.mem_univ, true_and, hall_eq, Finset.card_map,
      Finset.mem_map]
    refine ⟨fun ⟨hc, hr⟩ => ⟨hc, fun t ht => ?_⟩, fun ⟨hc, hr⟩ => ⟨hc, fun r hrA => ?_⟩⟩
    · have hnotin : ¬ ∃ t' ∈ allOnesRows l S.card Y, (e.symm t').1 = (e.symm t).1 := by
        rintro ⟨t', ht', heq⟩
        have hteq : t' = t := e.symm.injective (Subtype.ext heq)
        exact ht (hteq ▸ ht')
      have h1 := (hrow_good (e.symm t).1 (e.symm t).2).mp (hr (e.symm t).1 hnotin)
      rwa [e.apply_symm_apply] at h1
    · by_cases hrS : r ∈ S
      · refine (hrow_good r hrS).mpr (hr (e ⟨r, hrS⟩) fun hm => hrA ⟨e ⟨r, hrS⟩, hm, ?_⟩)
        exact congrArg Subtype.val (e.symm_apply_apply ⟨r, hrS⟩)
      · have hsub : (fun j => liftL hlk S out Y j r) = out ⟨r, hrS⟩ := funext fun j => by
          dsimp only [liftL]; rw [dite_f hrS]
        rw [hsub]; exact (Finset.mem_sdiff.mp (hout ⟨r, hrS⟩)).1
  exact ⟨ht, hs0, hs1, Bool.eq_iff_iff.mpr (by simp only [disjPS17_eq_true_iff, hall_eq, Finset.map_eq_empty])⟩

private abbrev TailIdx (n k l : Nat) :=
  (S : Finset (Fin n)) × ({r : Fin n // r ∉ S} → tailBadRows k l)

private noncomputable def mixPairL {n k l : Nat} (hlk : l ≤ k) (S : Finset (Fin n))
    (out : {r : Fin n // r ∉ S} → Fin k → Bool) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ := by
  classical
  exact if h : ∃ Y : NOFDomain l (fun _ => Fin S.card → Bool), liftL hlk S out Y = X
    then sigmaDist S.card l l (Classical.choose h) else 0

private noncomputable def tailWt (n k l : Nat) (q : ℝ) (p : TailIdx n k l) : ℝ :=
  if 1 ≤ p.1.card then
    binomProb (n - 1) q (p.1.card - 1) * ((n.choose p.1.card : ℝ)⁻¹ *
      (((tailBadRows k l).card ^ (n - p.1.card) : Nat) : ℝ)⁻¹)
  else 0

private noncomputable def sigmaTildeL {n k l : Nat} (hlk : l ≤ k)
    (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  let q : ℝ := ((2 ^ l - 1 : Nat) : ℝ) / ((binomLe k l - 1 : Nat) : ℝ)
  ∑ p : TailIdx n k l, tailWt n k l q p * mixPairL hlk p.1 (fun r => (p.2 r).1) X

private theorem binomProb_succ_eq_div {n s K M O : Nat} (hsn : s + 1 ≤ n) (hK : 0 < K) (hKO : M + O = K) :
    let q : ℝ := (M : ℝ) / (K : ℝ)
    binomProb n q (s + 1) * ((K ^ n : Nat) : ℝ) =
      ((n.choose (s + 1) * M ^ (s + 1) * O ^ (n - (s + 1)) : Nat) : ℝ) := by
  intro q; dsimp only [binomProb, q]
  have h1q : 1 - (M : ℝ) / (K : ℝ) = (O : ℝ) / (K : ℝ) := by
    have hKc : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
    have hsum : (M : ℝ) + (O : ℝ) = (K : ℝ) := by exact_mod_cast hKO
    field_simp [hKc]; linarith
  have hK_pow : (K : ℝ) ^ (s + 1) * (K : ℝ) ^ (n - (s + 1)) = (K : ℝ) ^ n := by
    rw [← pow_add, show s + 1 + (n - (s + 1)) = n by omega]
  have hKn1 : (K : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hK)
  have hKn2 : (K : ℝ) ^ (n - (s + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hK)
  rw [h1q, div_pow, div_pow]; push_cast; field_simp [hKn1, hKn2]
  linear_combination ((n.choose (s + 1) : ℝ) * (M : ℝ) ^ (s + 1) * (O : ℝ) ^ (n - (s + 1))) * hK_pow.symm

private theorem tail_cancel_zero {n M O c1 c2 s1 Ks Ko Kn : ℝ}
    (hn : n ≠ 0) (hc2 : c2 ≠ 0) (hs1 : s1 ≠ 0) (hO : O ≠ 0) (hM : M ≠ 0) (hKs : Ks ≠ 0) (hKo : Ko ≠ 0)
    (hKn : Kn = Ks * Ko) (hch : c1 * n = s1 * c2) :
    (1 / 2 : ℝ) * (n * Kn)⁻¹ -
      c1 * (M / Ks) * (O / Ko) * (c2⁻¹ * O⁻¹) * ((1 / 2 : ℝ) * (s1 * M)⁻¹) = 0 := by
  subst hKn
  field_simp [hn, hc2, hs1, hO, hM, hKs, hKo]
  linear_combination -hch

private theorem l1Dist_sigmaDist_sigmaTildeL {n k l : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l < k) :
    let q : ℝ := ((2 ^ l - 1 : Nat) : ℝ) / ((binomLe k l - 1 : Nat) : ℝ)
    l1Dist (sigmaDist n k l) (sigmaTildeL (le_of_lt hlk)) ≤
      Real.sqrt (1 - q) / (2 * Real.sqrt (q * (n : ℝ))) := by
  classical
  intro q
  let K : Nat := binomLe k l - 1; let M : Nat := 2 ^ l - 1; let O : Nat := (tailBadRows k l).card
  have h2l_lt := binomLe_lt_of_lt hl hlk
  have h2l_ge : 2 ≤ 2 ^ l := by have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl; omega
  have hM_pos : 0 < M := by omega
  have hO_eq : O = K - M := card_tailBadRows hl (le_of_lt hlk)
  have hO_pos : 0 < O := by omega
  have hK_pos : 0 < K := by omega
  have hKO : M + O = K := by omega
  have hq_pos : 0 < q := div_pos (by exact_mod_cast hM_pos) (by exact_mod_cast hK_pos)
  have hq_lt : q < 1 := by dsimp only [q]; rw [div_lt_one (by exact_mod_cast hK_pos)]; exact_mod_cast (by omega : M < K)
  have h1q : 1 - q = (O : ℝ) / (K : ℝ) := by
    have hKc : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK_pos
    have hsum : (M : ℝ) + (O : ℝ) = (K : ℝ) := by exact_mod_cast hKO
    change 1 - (M : ℝ) / (K : ℝ) = (O : ℝ) / (K : ℝ)
    field_simp [hKc]; linarith
  have hk1 : 1 ≤ k := le_trans hl (le_of_lt hlk)
  have hX_out (X : NOFDomain k (fun _ => Fin n → Bool)) (hX : X ∈ sigmaSupp0 n k l ∨ X ∈ sigmaSupp1 n k l)
      (r : Fin n) (hr : r ∉ tailTrueRows n k l X) : (fun j => X j r) ∈ tailBadRows k l := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun hT =>
      hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩)⟩
    rcases hX with h0 | h1
    · exact (Finset.mem_filter.mp h0).2 r
    · exact (Finset.mem_filter.mp h1).2.2 r fun hall =>
        hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j _ => (Finset.mem_filter.mp hall).2 j⟩)
  have hX_Y (X : NOFDomain k (fun _ => Fin n → Bool)) (hX : X ∈ sigmaSupp0 n k l ∨ X ∈ sigmaSupp1 n k l) :
      let S := tailTrueRows n k l X
      let out : {r : Fin n // r ∉ S} → tailBadRows k l := fun r => ⟨fun j => X j r.1, hX_out X hX r.1 r.2⟩
      ∃ Y : NOFDomain l (fun _ => Fin S.card → Bool), liftL (le_of_lt hlk) S (fun r => (out r).1) Y = X := by
    intro S out; let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    refine ⟨fun j t => X (j.castLE (le_of_lt hlk)) (e.symm t).1, funext fun j => funext fun r => ?_⟩
    by_cases hr : r ∈ S
    · by_cases hj : j.val < l
      · simp [liftL, hr, hj, e]
      · simp only [liftL, hr, ↓reduceDIte, hj]; exact ((Finset.mem_filter.mp hr).2 j (by omega)).symm
    · simp [liftL, hr, out]
  have hex_uniq (X : NOFDomain k (fun _ => Fin n → Bool)) (p : TailIdx n k l)
      (Y : NOFDomain l (fun _ => Fin p.1.card → Bool))
      (hY : liftL (le_of_lt hlk) p.1 (fun r => (p.2 r).1) Y = X) :
      p.1 = tailTrueRows n k l X ∧ ∀ r : {r : Fin n // r ∉ p.1}, (p.2 r).1 = fun j => X j r.1 := by
    have ht := (liftL_props hl (le_of_lt hlk) p.1 _ (fun r => (p.2 r).2) Y).1
    rw [hY] at ht
    refine ⟨ht.symm, fun r => funext fun j => by
      have h0 := congrFun (congrFun hY j) r.1
      dsimp only [liftL] at h0
      rwa [dite_f r.2] at h0⟩
  have htilde_pt (X : NOFDomain k (fun _ => Fin n → Bool)) (hX : X ∈ sigmaSupp0 n k l ∨ X ∈ sigmaSupp1 n k l) :
      sigmaTildeL (le_of_lt hlk) X =
        let S₀ := tailTrueRows n k l X
        let out₀ : {r : Fin n // r ∉ S₀} → tailBadRows k l := fun r => ⟨fun j => X j r.1, hX_out X hX r.1 r.2⟩
        let p₀ : TailIdx n k l := ⟨S₀, out₀⟩
        tailWt n k l q p₀ * sigmaDist S₀.card l l (Classical.choose (hX_Y X hX)) := by
    let S₀ := tailTrueRows n k l X
    let out₀ : {r : Fin n // r ∉ S₀} → tailBadRows k l := fun r => ⟨fun j => X j r.1, hX_out X hX r.1 r.2⟩
    let p₀ : TailIdx n k l := ⟨S₀, out₀⟩
    rw [sigmaTildeL, Finset.sum_eq_single p₀ (fun p _ hne => by
      dsimp only [mixPairL]
      rw [dite_f (fun ⟨Y, hY⟩ => by
        obtain ⟨hS, ho⟩ := hex_uniq X p Y hY
        cases p with
        | mk S₁ out₁ =>
            dsimp only at hS ho; subst hS
            exact hne (Sigma.ext rfl (heq_of_eq (funext fun r => Subtype.ext (ho r))))),
        mul_zero])
      (fun hm => absurd (Finset.mem_univ _) hm)]
    dsimp only [mixPairL]; rw [dite_t (hX_Y X hX)]
  have h0_card (t : Nat) (ht : t ≤ n) :
      ((sigmaSupp0 n k l).filter fun X => (tailTrueRows n k l X).card = t).card = n.choose t * M ^ t * O ^ (n - t) := by
    have hpart : ((sigmaSupp0 n k l).filter fun X => (tailTrueRows n k l X).card = t) =
        ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion fun S =>
          (sigmaSupp0 n k l).filter fun X => tailTrueRows n k l X = S := by
      ext X; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hX, hc⟩ => ⟨tailTrueRows n k l X, hc, hX, rfl⟩, fun ⟨S, hc, hX, heq⟩ => ⟨hX, heq ▸ hc⟩⟩
    have hdisj : (((Finset.univ : Finset (Fin n)).powersetCard t : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).PairwiseDisjoint
        (fun S => (sigmaSupp0 n k l).filter fun X => tailTrueRows n k l X = S) := fun _ _ _ _ hne =>
      Finset.disjoint_left.mpr fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hS_c (S : Finset (Fin n)) (hSc : S.card = t) :
        ((sigmaSupp0 n k l).filter fun X => tailTrueRows n k l X = S).card = M ^ t * O ^ (n - t) := by
      let OutMap := {r : Fin n // r ∉ S} → tailBadRows k l
      have hOc : Fintype.card OutMap = O ^ (n - t) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hSc]
      have hSc0 : (sigmaSupp0 S.card l l).card = M ^ t := by
        rw [card_sigmaSupp0, card_sigmaGoodRows hl le_rfl, binomLe_eq_two_pow_of_le le_rfl, hSc]
      let A := (sigmaSupp0 S.card l l) ×ˢ (Finset.univ : Finset OutMap)
      let eS := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      have hb : ((sigmaSupp0 n k l).filter fun X => tailTrueRows n k l X = S).card = A.card := by
        refine Finset.card_bij
          (fun X hX => (⟨fun j u => X (j.castLE (le_of_lt hlk)) (eS.symm u).1,
            fun r => ⟨fun j => X j r.1, hX_out X (Or.inl (Finset.mem_filter.mp hX).1) r.1
              (by rw [(Finset.mem_filter.mp hX).2]; exact r.2)⟩⟩ : _ × OutMap))
          (fun X hX => by
            let out : OutMap := fun r => ⟨fun j => X j r.1, hX_out X (Or.inl (Finset.mem_filter.mp hX).1) r.1
              (by rw [(Finset.mem_filter.mp hX).2]; exact r.2)⟩
            let Y : NOFDomain l (fun _ => Fin S.card → Bool) :=
              fun j u => X (j.castLE (le_of_lt hlk)) (eS.symm u).1
            have hY : liftL (le_of_lt hlk) S (fun r => (out r).1) Y = X := by
              funext j r; by_cases hr : r ∈ S
              · by_cases hj : j.val < l
                · simp [liftL, hr, hj, Y, eS]
                · dsimp only [liftL]
                  rw [dite_t hr, dite_f hj]
                  exact ((Finset.mem_filter.mp (show r ∈ tailTrueRows n k l X by
                    rw [(Finset.mem_filter.mp hX).2]; exact hr)).2 j (by omega)).symm
              · dsimp only [liftL]; rw [dite_f hr]
            exact Finset.mem_product.mpr ⟨(liftL_props hl (le_of_lt hlk) S (fun r => (out r).1)
              (fun r => (out r).2) Y).2.1.mp (hY ▸ (Finset.mem_filter.mp hX).1), Finset.mem_univ _⟩)
          (fun X₁ hX₁ X₂ hX₂ h => funext fun j => funext fun r => by
            by_cases hr : r ∈ S
            · by_cases hj : j.val < l
              · have h1 := congrFun (congrFun (congrArg Prod.fst h) ⟨j.val, hj⟩) (eS ⟨r, hr⟩)
                simpa [eS] using h1
              · have hr1 : r ∈ tailTrueRows n k l X₁ := by rw [(Finset.mem_filter.mp hX₁).2]; exact hr
                have hr2 : r ∈ tailTrueRows n k l X₂ := by rw [(Finset.mem_filter.mp hX₂).2]; exact hr
                exact ((Finset.mem_filter.mp hr1).2 j (by omega)).trans
                  ((Finset.mem_filter.mp hr2).2 j (by omega)).symm
            · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd h) ⟨r, hr⟩)) j)
          (fun p hp => by
            let X := liftL (le_of_lt hlk) S (fun r => (p.2 r).1) p.1
            have hp_l := liftL_props hl (le_of_lt hlk) S (fun r => (p.2 r).1) (fun r => (p.2 r).2) p.1
            refine ⟨X, Finset.mem_filter.mpr ⟨hp_l.2.1.mpr (Finset.mem_product.mp hp).1, hp_l.1⟩, Prod.ext ?_ ?_⟩
            · funext j u; dsimp only [X, liftL]; simp only [Fin.val_castLE]
              rw [dite_t (eS.symm u).2, dite_t j.isLt, eS.apply_symm_apply]
            · funext r; ext1; funext j; dsimp only [X, liftL]; rw [dite_f r.2])
      rw [hb, Finset.card_product, hSc0, Finset.card_univ, hOc]
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun S hS => hS_c S (Finset.mem_powersetCard.mp hS).2),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hL1_fib : l1Dist (sigmaDist n k l) (sigmaTildeL (le_of_lt hlk)) =
      ∑ t ∈ range (n + 1), ∑ X ∈ (sigmaSupp0 n k l).filter (fun X => (tailTrueRows n k l X).card = t),
        |sigmaDist n k l X - sigmaTildeL (le_of_lt hlk) X| := by
    have hsplit : l1Dist (sigmaDist n k l) (sigmaTildeL (le_of_lt hlk)) =
        ∑ X ∈ sigmaSupp0 n k l, |sigmaDist n k l X - sigmaTildeL (le_of_lt hlk) X| := by
      rw [l1Dist]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun X _ hnot0 => ?_
      by_cases h1 : X ∈ sigmaSupp1 n k l
      · have hnot0' := hnot0
        obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp h1).2.1
        have hr₀_mem : r₀ ∈ allOnesRows k n X := by rw [hr₀]; exact Finset.mem_singleton_self r₀
        have hr₀t : r₀ ∈ tailTrueRows n k l X :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j _ => (Finset.mem_filter.mp hr₀_mem).2 j⟩
        have hspos : 1 ≤ (tailTrueRows n k l X).card := Finset.card_pos.mpr ⟨r₀, hr₀t⟩
        rw [htilde_pt X (Or.inr h1)]
        let S₀ := tailTrueRows n k l X
        have hspos' : 1 ≤ S₀.card := hspos
        let s₀ := S₀.card - 1
        have hs₀_eq : S₀.card = s₀ + 1 := by dsimp only [s₀]; omega
        let out₀ : {r : Fin n // r ∉ S₀} → tailBadRows k l := fun r => ⟨fun j => X j r.1, hX_out X (Or.inr h1) r.1 r.2⟩
        let Y₀ := Classical.choose (hX_Y X (Or.inr h1))
        have hp := liftL_props hl (le_of_lt hlk) S₀ (fun r => (out₀ r).1) (fun r => (out₀ r).2) Y₀
        rw [Classical.choose_spec (hX_Y X (Or.inr h1))] at hp
        have hY1 : Y₀ ∈ sigmaSupp1 S₀.card l l := hp.2.2.1.mp h1
        have hY0 : Y₀ ∉ sigmaSupp0 S₀.card l l := Finset.disjoint_right.mp (sigmaSupp0_disj_sigmaSupp1 hl) hY1
        have hsd : sigmaDist n k l X = (1 / 2 : ℝ) * ((n * K ^ (n - 1) : Nat) : ℝ)⁻¹ := by
          dsimp only [sigmaDist, sigmaDist0, sigmaDist1]
          rw [ite_f hnot0', ite_t h1, card_sigmaSupp1 hl (le_of_lt hlk), card_sigmaGoodRows hl (le_of_lt hlk)]; ring
        have hsdY : sigmaDist S₀.card l l Y₀ = (1 / 2 : ℝ) * (((s₀ + 1) * M ^ s₀ : Nat) : ℝ)⁻¹ := by
          dsimp only [sigmaDist, sigmaDist0, sigmaDist1]
          rw [ite_f hY0, ite_t hY1, card_sigmaSupp1 hl le_rfl, card_sigmaGoodRows hl le_rfl,
            binomLe_eq_two_pow_of_le le_rfl, hs₀_eq, Nat.add_sub_cancel]; ring
        have hs₀_lt : s₀ < n := by have := (Finset.card_le_univ S₀).trans_eq (Fintype.card_fin n); omega
        have hch_nat := mul_choose_eq_left_choose hn (Nat.succ_pos s₀) (by omega : s₀ + 1 ≤ n)
        have hch : ((n - 1).choose s₀ : ℝ) * (n : ℝ) = ((s₀ : ℝ) + 1) * (n.choose (s₀ + 1) : ℝ) := by
          have hch' : ((n - 1).choose s₀ : ℝ) * (n : ℝ) = ((s₀ + 1 : Nat) : ℝ) * (n.choose (s₀ + 1) : ℝ) := by
            exact_mod_cast (by simpa [Nat.mul_comm] using hch_nat.symm :
              (n - 1).choose s₀ * n = (s₀ + 1) * n.choose (s₀ + 1))
          push_cast at hch'; exact hch'
        have hpowK : (K : ℝ) ^ s₀ * (K : ℝ) ^ (n - 1 - s₀) = (K : ℝ) ^ (n - 1) := by
          rw [← pow_add, show s₀ + (n - 1 - s₀) = n - 1 by omega]
        apply abs_eq_zero.mpr
        dsimp only [tailWt, binomProb]; rw [ite_t hspos', hsd, hsdY, hs₀_eq, Nat.add_sub_cancel,
          show n - (s₀ + 1) = n - 1 - s₀ by omega, h1q]
        dsimp only [q]; rw [div_pow, div_pow]
        have hneK : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK_pos
        have hneN : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
        have hneS1 : ((s₀ : ℝ) + 1) ≠ 0 := by positivity
        have hneCh : (n.choose (s₀ + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        push_cast
        have hne1 : (O : ℝ) ^ (n - 1 - s₀) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hO_pos)
        have hne2 : (M : ℝ) ^ s₀ ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hM_pos)
        have hne3 : (K : ℝ) ^ s₀ ≠ 0 := pow_ne_zero _ hneK
        have hne4 : (K : ℝ) ^ (n - 1 - s₀) ≠ 0 := pow_ne_zero _ hneK
        exact tail_cancel_zero hneN hneCh hneS1 hne1 hne2 hne3 hne4 hpowK.symm hch
      · have hsd0 : sigmaDist n k l X = 0 := by simp [sigmaDist, sigmaDist0, sigmaDist1, hnot0, h1]
        have ht0 : sigmaTildeL (le_of_lt hlk) X = 0 := Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ (by
          dsimp only [mixPairL]; split_ifs with hex
          · have hp := liftL_props hl (le_of_lt hlk) p.1 (fun r => (p.2 r).1) (fun r => (p.2 r).2)
              (Classical.choose hex)
            rw [Classical.choose_spec hex] at hp
            simp [sigmaDist, sigmaDist0, sigmaDist1, mt hp.2.1.mpr hnot0, mt hp.2.2.1.mpr h1]
          · rfl)
        simp [hsd0, ht0]
    rw [hsplit]
    exact (Finset.sum_fiberwise_of_maps_to (fun X _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))) _).symm
  rw [hL1_fib, Finset.sum_range_succ']
  have ht0_eq : (∑ X ∈ (sigmaSupp0 n k l).filter (fun X => (tailTrueRows n k l X).card = 0),
        |sigmaDist n k l X - sigmaTildeL (le_of_lt hlk) X|) = (1 / 2 : ℝ) * binomProb n q 0 := by
    have hpt (X : NOFDomain k (fun _ => Fin n → Bool))
        (hX : X ∈ (sigmaSupp0 n k l).filter (fun X => (tailTrueRows n k l X).card = 0)) :
        |sigmaDist n k l X - sigmaTildeL (le_of_lt hlk) X| = (1 / 2 : ℝ) * ((K ^ n : Nat) : ℝ)⁻¹ := by
      obtain ⟨hX0, hc0⟩ := Finset.mem_filter.mp hX
      have hsd : sigmaDist n k l X = (1 / 2 : ℝ) * ((K ^ n : Nat) : ℝ)⁻¹ := by
        dsimp only [sigmaDist, sigmaDist0, sigmaDist1]
        rw [ite_t hX0, ite_f (Finset.disjoint_left.mp (sigmaSupp0_disj_sigmaSupp1 hk1) hX0),
          card_sigmaSupp0, card_sigmaGoodRows hl (le_of_lt hlk)]; ring
      rw [htilde_pt X (Or.inl hX0)]; dsimp only [tailWt]
      rw [ite_f (by rw [hc0]; decide : ¬ 1 ≤ (tailTrueRows n k l X).card), zero_mul, sub_zero, hsd]
      exact abs_of_nonneg (by positivity)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, h0_card 0 (Nat.zero_le n), Nat.choose_zero_right,
      pow_zero, one_mul, Nat.sub_zero, nsmul_eq_mul]
    dsimp only [binomProb]; rw [Nat.choose_zero_right, pow_zero, Nat.sub_zero, h1q, div_pow]
    have hK_ne : ((K ^ n : Nat) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.pow_pos hK_pos)
    push_cast; field_simp [hK_ne]
  have hts_eq (s : Nat) (hs : s ∈ range n) :
      (∑ X ∈ (sigmaSupp0 n k l).filter (fun X => (tailTrueRows n k l X).card = s + 1),
        |sigmaDist n k l X - sigmaTildeL (le_of_lt hlk) X|) =
      (1 / 2 : ℝ) * |binomProb n q (s + 1) - binomProb (n - 1) q s| := by
    have hslt : s < n := Finset.mem_range.mp hs
    have hpt (X : NOFDomain k (fun _ => Fin n → Bool))
        (hX : X ∈ (sigmaSupp0 n k l).filter (fun X => (tailTrueRows n k l X).card = s + 1)) :
        |sigmaDist n k l X - sigmaTildeL (le_of_lt hlk) X| =
          (1 / 2 : ℝ) * |binomProb n q (s + 1) - binomProb (n - 1) q s| /
            ((n.choose (s + 1) * M ^ (s + 1) * O ^ (n - (s + 1)) : Nat) : ℝ) := by
      obtain ⟨hX0, hcs⟩ := Finset.mem_filter.mp hX
      rw [htilde_pt X (Or.inl hX0)]
      let S₀ := tailTrueRows n k l X
      let out₀ : {r : Fin n // r ∉ S₀} → tailBadRows k l := fun r => ⟨fun j => X j r.1, hX_out X (Or.inl hX0) r.1 r.2⟩
      let Y₀ := Classical.choose (hX_Y X (Or.inl hX0))
      have hp := liftL_props hl (le_of_lt hlk) S₀ (fun r => (out₀ r).1) (fun r => (out₀ r).2) Y₀
      rw [Classical.choose_spec (hX_Y X (Or.inl hX0))] at hp
      have hY0 : Y₀ ∈ sigmaSupp0 S₀.card l l := hp.2.1.mp hX0
      have hsd : sigmaDist n k l X = (1 / 2 : ℝ) * ((K ^ n : Nat) : ℝ)⁻¹ := by
        dsimp only [sigmaDist, sigmaDist0, sigmaDist1]
        rw [ite_t hX0, ite_f (Finset.disjoint_left.mp (sigmaSupp0_disj_sigmaSupp1 hk1) hX0),
          card_sigmaSupp0, card_sigmaGoodRows hl (le_of_lt hlk)]; ring
      have hsdY : sigmaDist S₀.card l l Y₀ = (1 / 2 : ℝ) * ((M ^ (s + 1) : Nat) : ℝ)⁻¹ := by
        dsimp only [sigmaDist, sigmaDist0, sigmaDist1]
        rw [ite_t hY0, ite_f (Finset.disjoint_left.mp (sigmaSupp0_disj_sigmaSupp1 hl) hY0),
          card_sigmaSupp0, card_sigmaGoodRows hl le_rfl, binomLe_eq_two_pow_of_le le_rfl]
        change (1 / 2 : ℝ) * ((M ^ S₀.card : Nat) : ℝ)⁻¹ + _ = _; rw [hcs]; ring
      have hch_pos : 0 < n.choose (s + 1) * M ^ (s + 1) * O ^ (n - (s + 1)) :=
        Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos hM_pos)) (Nat.pow_pos hO_pos)
      have hbin := binomProb_succ_eq_div (by omega : s + 1 ≤ n) hK_pos hKO
      have hwt_eq : tailWt n k l q ⟨S₀, out₀⟩ =
          binomProb (n - 1) q s * ((n.choose (s + 1) : ℝ)⁻¹ * ((O ^ (n - (s + 1)) : Nat) : ℝ)⁻¹) := by
        dsimp only [tailWt]
        rw [ite_t (by rw [hcs]; exact Nat.succ_pos s), hcs, Nat.add_sub_cancel]
      change |sigmaDist n k l X - tailWt n k l q ⟨S₀, out₀⟩ * sigmaDist S₀.card l l Y₀| = _
      rw [hwt_eq, hsd, hsdY]
      have hdiff_eq : (1 / 2 : ℝ) * ((K ^ n : Nat) : ℝ)⁻¹ -
            binomProb (n - 1) q s * ((n.choose (s + 1) : ℝ)⁻¹ * ((O ^ (n - (s + 1)) : Nat) : ℝ)⁻¹) *
              ((1 / 2 : ℝ) * ((M ^ (s + 1) : Nat) : ℝ)⁻¹) =
          (1 / 2 : ℝ) * (binomProb n q (s + 1) - binomProb (n - 1) q s) /
            ((n.choose (s + 1) * M ^ (s + 1) * O ^ (n - (s + 1)) : Nat) : ℝ) := by
        have hKn_ne : (K : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hK_pos)
        have hM_ne : (M : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hM_pos)
        have hO_ne : (O : ℝ) ^ (n - (s + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hO_pos)
        have hCh_ne : (n.choose (s + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        have hbin' : binomProb n q (s + 1) * (K : ℝ) ^ n =
            (n.choose (s + 1) : ℝ) * (M : ℝ) ^ (s + 1) * (O : ℝ) ^ (n - (s + 1)) := by
          have hq_eq : q = (M : ℝ) / (K : ℝ) := rfl
          rw [hq_eq]
          simpa [Nat.cast_pow, Nat.cast_mul] using hbin
        have hmul_comm : (n.choose (s + 1) : ℝ) * (O : ℝ) ^ (n - (s + 1)) * (M : ℝ) ^ (s + 1) =
            binomProb n q (s + 1) * (K : ℝ) ^ n := by
          rw [hbin']; ring
        push_cast
        field_simp [hKn_ne, hM_ne, hO_ne, hCh_ne]
        rw [hmul_comm]; ring
      rw [hdiff_eq, abs_div,
        abs_of_pos (by exact_mod_cast hch_pos :
          0 < ((n.choose (s + 1) * M ^ (s + 1) * O ^ (n - (s + 1)) : Nat) : ℝ)),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, h0_card (s + 1) (by omega), nsmul_eq_mul]
    have hD_ne : ((n.choose (s + 1) * M ^ (s + 1) * O ^ (n - (s + 1)) : Nat) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt
        (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos hM_pos)) (Nat.pow_pos hO_pos))
    field_simp [hD_ne]
  rw [ht0_eq, Finset.sum_congr rfl hts_eq, ← Finset.mul_sum, ← mul_add, add_comm _ (binomProb n q 0)]
  exact binom_l1_succ_le hn hq_pos hq_lt

private theorem sigmaTildeL_tensor_disc {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → Nat} (hn : ∀ i, 1 ≤ n i) {k l : Nat} (hl : 1 ≤ l) (hlk : l < k) :
    let q : ℝ := ((2 ^ l - 1 : Nat) : ℝ) / ((binomLe k l - 1 : Nat) : ℝ)
    HasSDiscrepancyBound
      (xorPartialFun (fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X))
        Finset.univ)
      (prodDist (fun i => sigmaTildeL (n := n i) (le_of_lt hlk)) Finset.univ) (prefixLCyl k l)
      (∏ i : ι, (Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) /
        (2 * Real.sqrt (q * (n i : ℝ)))) := by
  intro q C hC
  let M : Nat := 2 ^ l - 1; let K : Nat := binomLe k l - 1; let O : Nat := (tailBadRows k l).card
  have h2l_lt := binomLe_lt_of_lt hl hlk
  have h2l_ge : 2 ≤ 2 ^ l := by have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl; omega
  have hO_eq : O = K - M := card_tailBadRows hl (le_of_lt hlk)
  have hq_pos : 0 < q := div_pos (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast (by omega : 0 < K))
  have hq_le : q ≤ 1 := by
    dsimp only [q]; rw [div_le_one (by exact_mod_cast (by omega : 0 < K))]; exact_mod_cast (by omega : M ≤ K)
  have htail_true : ∀ j : Fin k, l ≤ j.val → ∀ w, C j w = true := fun j hj w =>
    hC j (by simp [prefixLCyl, hj]) w
  let F := fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X)
  let F_small (S : (i : ι) → Finset (Fin (n i))) :=
    fun i (Y : NOFDomain l (fun _ => Fin (S i).card → Bool)) => some (disjPS17 l (S i).card Y)
  have hcorr_p (p : (i : ι) → TailIdx (n i) k l) (hp : ∀ i, 1 ≤ (p i).1.card) :
      |cylCorrReal (xorPartialFun F Finset.univ)
          (prodDist (fun i => mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1)) Finset.univ) C| ≤
        ∏ i : ι, (Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) /
          (2 * Real.sqrt (((p i).1.card : Nat) : ℝ)) := by
    let S := fun i : ι => (p i).1; let out := fun i : ι => (p i).2
    let e (i : ι) := Fintype.equivFinOfCardEq (Fintype.card_coe (S i))
    let liftAll : NOFDomain l (fun _ => (i : (Finset.univ : Finset ι)) → Fin (S i.1).card → Bool) →
        NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) :=
      fun Y j i => liftL (le_of_lt hlk) (S i.1) (fun r => (out i.1 r).1) (fun a => Y a i) j
    have h_inj : Function.Injective liftAll := fun Y₁ Y₂ h => funext fun a => funext fun i =>
      congrFun (liftL_inj (le_of_lt hlk) (S i.1) (fun r => (out i.1 r).1)
        (funext fun j => funext fun r => congrFun (congrFun (congrFun h j) i) r)) a
    let C_small : CylPred l (fun _ => (i : (Finset.univ : Finset ι)) → Fin (S i.1).card → Bool) :=
      fun j w => C (j.castLE (le_of_lt hlk)) fun q hq i r =>
        if hr : r ∈ S i.1 then
          if hql : q.val < l then
            w ⟨q.val, hql⟩ (fun heq => hq (Fin.ext (by simpa [Fin.ext_iff] using heq))) i (e i ⟨r, hr⟩)
          else true
        else (out i.1 ⟨r, hr⟩).1 q
    have hC_match (Y : NOFDomain l (fun _ => (i : (Finset.univ : Finset ι)) → Fin (S i.1).card → Bool)) :
        cylInterEval C (liftAll Y) = cylInterEval C_small Y := by
      apply Bool.eq_iff_iff.mpr; simp only [cylInterEval_eq_true_iff]
      refine ⟨fun h j => ?_, fun h j => if hjl : j.val < l then ?_ else htail_true j (by omega) _⟩
      · convert h (j.castLE (le_of_lt hlk)) using 2; funext q hq i r
        by_cases hr : r ∈ S i.1 <;> by_cases hql : q.val < l <;> simp [liftAll, liftL, nofViewOf, hr, hql, e]
      · have hi := h ⟨j.val, hjl⟩
        have hview : ∀ (jx : Fin k), jx = (⟨j.val, hjl⟩ : Fin l).castLE (le_of_lt hlk) →
            C jx (nofViewOf jx (liftAll Y)) = C_small ⟨j.val, hjl⟩ (nofViewOf ⟨j.val, hjl⟩ Y) := by
          rintro jx rfl
          congr 1
        exact (hview j (Fin.ext rfl)).trans hi
    let Lset := Finset.univ.filter
      fun X : NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) =>
      ∃ Y, liftAll Y = X
    have hrew : cylCorrReal (xorPartialFun F Finset.univ)
          (prodDist (fun i => mixPairL (le_of_lt hlk) (S i) (fun r => (out i r).1)) Finset.univ) C =
        cylCorrReal (xorPartialFun (fun i => F_small S i) Finset.univ)
          (prodDist (fun i => sigmaDist (S i).card l l) Finset.univ) C_small := by
      rw [cylCorrReal, cylCorrReal]
      have hsub : (∑ X : NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool),
            if cylInterEval C X = true then
              prodDist (fun i => mixPairL (le_of_lt hlk) (S i) (fun r => (out i r).1)) Finset.univ X *
                ps17SgnOpt (xorPartialFun F Finset.univ X) else 0) =
          ∑ X ∈ Lset, if cylInterEval C X = true then
            prodDist (fun i => mixPairL (le_of_lt hlk) (S i) (fun r => (out i r).1)) Finset.univ X *
              ps17SgnOpt (xorPartialFun F Finset.univ X) else 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun X _ hnot => ?_
        have hnex : ¬ ∀ i : ι, ∃ Yᵢ, liftL (le_of_lt hlk) (S i) (fun r => (out i r).1) Yᵢ =
            fun j => X j ⟨i, Finset.mem_univ i⟩ := fun hall => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a i => Classical.choose (hall i.1) a,
          funext fun j => funext fun i => congrFun (Classical.choose_spec (hall i.1)) j⟩)
        push Not at hnex; obtain ⟨i₀, hi₀⟩ := hnex
        have hpd0 : prodDist (fun i => mixPairL (le_of_lt hlk) (S i) (fun r => (out i r).1)) Finset.univ X = 0 := by
          dsimp only [prodDist]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, Finset.mem_univ i₀⟩) (by
            dsimp only [mixPairL]; rw [dite_f (not_exists.mpr hi₀)])
        simp [hpd0]
      rw [hsub]; symm
      refine Finset.sum_bij (fun Y _ => liftAll Y)
        (fun Y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, rfl⟩)
        (fun _ _ _ _ h => h_inj h)
        (fun X hX => by obtain ⟨Y, rfl⟩ := (Finset.mem_filter.mp hX).2; exact ⟨Y, Finset.mem_univ _, rfl⟩)
        (fun Y _ => ?_)
      rw [hC_match]
      have hpd_eq : prodDist (fun i => sigmaDist (S i).card l l) Finset.univ Y =
          prodDist (fun i => mixPairL (le_of_lt hlk) (S i) (fun r => (out i r).1)) Finset.univ (liftAll Y) := by
        dsimp only [prodDist]; refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [mixPairL]
        have hex : ∃ Yᵢ, liftL (le_of_lt hlk) (S i.1) (fun r => (out i.1 r).1) Yᵢ = fun j => liftAll Y j i :=
          ⟨fun a => Y a i, rfl⟩
        rw [dite_t hex, liftL_inj (le_of_lt hlk) (S i.1) (fun r => (out i.1 r).1) (Classical.choose_spec hex)]
      have hsgn_eq : ps17SgnOpt (xorPartialFun (fun i => F_small S i) Finset.univ Y) =
          ps17SgnOpt (xorPartialFun F Finset.univ (liftAll Y)) := by
        rw [ps17SgnOpt_xorPartialFun, ps17SgnOpt_xorPartialFun]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hd := (liftL_props hl (le_of_lt hlk) (S i.1) (fun r => (out i.1 r).1)
          (fun r => (out i.1 r).2) (fun a => Y a i)).2.2.2
        change ps17SgnOpt (some (disjPS17 l (S i.1).card fun a => Y a i)) =
          ps17SgnOpt (some (disjPS17 k (n i.1) fun j => liftL (le_of_lt hlk) (S i.1) (fun r => (out i.1 r).1)
            (fun a => Y a i) j))
        rw [hd]
      rw [hpd_eq, hsgn_eq]
    rw [hrew]; exact ps17_sigma_discrepancy_ub hp hl C_small
      ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin], fun _ hj => absurd (Finset.mem_univ _) hj⟩
  let fP (i : ι) (p : TailIdx (n i) k l) : ℝ :=
    tailWt (n i) k l q p * ((Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) /
      (2 * Real.sqrt ((p.1.card : Nat) : ℝ)))
  have hwt_nn (i : ι) (p : TailIdx (n i) k l) : 0 ≤ tailWt (n i) k l q p := by
    dsimp only [tailWt, binomProb]; split_ifs <;> positivity
  have hcorr_rew : cylCorrReal (xorPartialFun F Finset.univ)
        (prodDist (fun i => sigmaTildeL (n := n i) (le_of_lt hlk)) Finset.univ) C =
      ∑ p : (i : ι) → TailIdx (n i) k l, (∏ i : ι, tailWt (n i) k l q (p i)) *
        cylCorrReal (xorPartialFun F Finset.univ)
          (prodDist (fun i => mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1)) Finset.univ) C := by
    rw [cylCorrReal]
    have hpd_rew (y : NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
        prodDist (fun i => sigmaTildeL (n := n i) (le_of_lt hlk)) Finset.univ y =
          ∑ p : (i : ι) → TailIdx (n i) k l, (∏ i : ι, tailWt (n i) k l q (p i)) *
            prodDist (fun i => mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1)) Finset.univ y := by
      dsimp only [prodDist]
      rw [Finset.prod_coe_sort (Finset.univ : Finset ι)
          (fun i => sigmaTildeL (n := n i) (le_of_lt hlk) (fun j => y j ⟨i, Finset.mem_univ i⟩))]
      simp_rw [sigmaTildeL]
      have hfac : ∀ p : (i : ι) → TailIdx (n i) k l,
          (∏ i : ι, tailWt (n i) k l q (p i) *
              mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1) (fun j => y j ⟨i, Finset.mem_univ i⟩)) =
            (∏ i : ι, tailWt (n i) k l q (p i)) *
              ∏ i : (Finset.univ : Finset ι), mixPairL (le_of_lt hlk) (p i.1).1 (fun r => ((p i.1).2 r).1)
                (fun j => y j i) := fun p => by
        rw [Finset.prod_mul_distrib, Finset.prod_coe_sort (Finset.univ : Finset ι)
          (fun i => mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1) (fun j => y j ⟨i, Finset.mem_univ i⟩))]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun p _ => hfac p
    have hterm (y : NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
        (if cylInterEval C y = true then prodDist (fun i => sigmaTildeL (n := n i) (le_of_lt hlk)) Finset.univ y *
            ps17SgnOpt (xorPartialFun F Finset.univ y) else 0) =
          ∑ p : (i : ι) → TailIdx (n i) k l, (∏ i : ι, tailWt (n i) k l q (p i)) *
            (if cylInterEval C y = true then
              prodDist (fun i => mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1)) Finset.univ y *
                ps17SgnOpt (xorPartialFun F Finset.univ y) else 0) := by
      rw [hpd_rew y, Finset.sum_mul]; split_ifs
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · simp
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => by rw [cylCorrReal, Finset.mul_sum]
  rw [hcorr_rew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle_sum : (∑ p : (i : ι) → TailIdx (n i) k l, |(∏ i : ι, tailWt (n i) k l q (p i)) *
        cylCorrReal (xorPartialFun F Finset.univ)
          (prodDist (fun i => mixPairL (le_of_lt hlk) (p i).1 (fun r => ((p i).2 r).1)) Finset.univ) C|) ≤
      ∑ p : (i : ι) → TailIdx (n i) k l, ∏ i : ι, fP i (p i) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp_pos : ∀ i, 1 ≤ (p i).1.card
    · have hwn : 0 ≤ ∏ i : ι, tailWt (n i) k l q (p i) :=
        Finset.prod_nonneg fun i _ => hwt_nn i (p i)
      rw [abs_mul, abs_of_nonneg hwn]
      exact (mul_le_mul_of_nonneg_left (hcorr_p p hp_pos) hwn).trans_eq Finset.prod_mul_distrib.symm
    · push Not at hp_pos; obtain ⟨i₀, hi₀⟩ := hp_pos
      have hw0 : tailWt (n i₀) k l q (p i₀) = 0 := by
        dsimp only [tailWt]; rw [ite_f (not_le_of_gt hi₀)]
      have hp0 : (∏ i : ι, tailWt (n i) k l q (p i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hw0
      have hf0 : (∏ i : ι, fP i (p i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp only [fP]; rw [hw0, zero_mul])
      rw [hp0, zero_mul, abs_zero, hf0]
  refine hle_sum.trans ?_
  rw [← Fintype.prod_sum]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (hwt_nn i p) (by positivity)) fun i _ => ?_
  have hsum_s : (∑ p : TailIdx (n i) k l, fP i p) =
      ∑ s ∈ range (n i), ∑ p ∈ (Finset.univ : Finset (TailIdx (n i) k l)).filter (fun p => p.1.card = s + 1),
        fP i p := by
    have hsub : (∑ p : TailIdx (n i) k l, fP i p) =
        ∑ p ∈ Finset.univ.filter (fun p : TailIdx (n i) k l => 1 ≤ p.1.card), fP i p := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp only [fP, tailWt]; rw [ite_f hp, zero_mul]
    rw [hsub]
    have hmaps : ∀ p ∈ Finset.univ.filter (fun p : TailIdx (n i) k l => 1 ≤ p.1.card),
        p.1.card - 1 ∈ range (n i) := fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.card_le_univ p.1).trans_eq (Fintype.card_fin (n i))
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun p : TailIdx (n i) k l => 1 ≤ p.1.card)
      (t := Finset.range (n i)) (g := fun p => p.1.card - 1) hmaps (f := fP i)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hs_eq (s : Nat) (hs : s ∈ range (n i)) :
      (∑ p ∈ (Finset.univ : Finset (TailIdx (n i) k l)).filter (fun p => p.1.card = s + 1), fP i p) =
        (((Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ)) / 2) *
          (((n i - 1).choose s : ℝ) * q ^ s * (1 - q) ^ (n i - 1 - s) / Real.sqrt ((s + 1 : Nat) : ℝ)) := by
    have hslt : s < n i := Finset.mem_range.mp hs
    have hfib : (Finset.univ.filter fun p : TailIdx (n i) k l => p.1.card = s + 1) =
        ((Finset.univ : Finset (Fin (n i))).powersetCard (s + 1)).sigma
          (fun S => (Finset.univ : Finset ({r : Fin (n i) // r ∉ S} → tailBadRows k l))) := by
      ext ⟨S, out⟩; simp [Finset.mem_sigma, Finset.mem_powersetCard]
    rw [hfib, Finset.sum_sigma]
    have hS_c (S : Finset (Fin (n i))) (hS : S ∈ (Finset.univ : Finset (Fin (n i))).powersetCard (s + 1)) :
        (∑ _out : {r : Fin (n i) // r ∉ S} → tailBadRows k l, fP i ⟨S, _out⟩) =
          ((n i).choose (s + 1) : ℝ)⁻¹ * (((Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) *
              Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) / 2) *
            (((n i - 1).choose s : ℝ) * q ^ s * (1 - q) ^ (n i - 1 - s) / Real.sqrt ((s + 1 : Nat) : ℝ))) := by
      have hSc := (Finset.mem_powersetCard.mp hS).2
      have hOc : Fintype.card ({r : Fin (n i) // r ∉ S} → tailBadRows k l) = O ^ (n i - (s + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_fin, hSc]
      have hpt : ∀ out : {r : Fin (n i) // r ∉ S} → tailBadRows k l, fP i ⟨S, out⟩ =
          binomProb (n i - 1) q s * ((n i).choose (s + 1) : ℝ)⁻¹ * ((O ^ (n i - (s + 1)) : Nat) : ℝ)⁻¹ *
            ((Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) /
              (2 * Real.sqrt ((s + 1 : Nat) : ℝ))) := fun _ => by
        dsimp only [fP, tailWt]; rw [ite_t (by rw [hSc]; exact Nat.succ_pos s : 1 ≤ S.card), hSc,
          Nat.add_sub_cancel]
        dsimp only [O]; ring
      rw [Finset.sum_congr rfl (fun o _ => hpt o), Finset.sum_const, Finset.card_univ, hOc, nsmul_eq_mul]
      have hOne : ((O ^ (n i - (s + 1)) : Nat) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < O))
      dsimp only [binomProb]; field_simp [hOne]
    rw [Finset.sum_congr rfl hS_c, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega : s + 1 ≤ n i)))]
  rw [hsum_s, Finset.sum_congr rfl hs_eq, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (ps17_fact2_1_inv_succ (hn i) hq_pos hq_le) (by positivity)).trans_eq (by ring)

private theorem ps17_l_factor_le_sqrt_prod {M K : ℝ} (hM1 : 1 ≤ M) (hMK : M ≤ K) :
    ((Real.sqrt M + 1) * Real.sqrt (M - 1) + Real.sqrt (1 - M / K)) / (2 * Real.sqrt (M / K)) ≤
      Real.sqrt (M * K) := by
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hsq1 : ((Real.sqrt M + 1) * Real.sqrt (M - 1)) ^ 2 ≤ (2 * M - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hsqrt_am : 2 * Real.sqrt M ≤ M + 1 := by
      have : 0 ≤ (Real.sqrt M - 1) ^ 2 := sq_nonneg _; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ M)]
    have h1 : (Real.sqrt M + 1) ^ 2 * (M - 1) = (M + 1 + 2 * Real.sqrt M) * (M - 1) := by
      have := Real.sq_sqrt (by linarith : 0 ≤ M); ring_nf; rw [Real.sq_sqrt (by linarith)]; ring
    nlinarith [mul_le_mul_of_nonneg_right (show M + 1 + 2 * Real.sqrt M ≤ 2 * (M + 1) by linarith)
      (by linarith : 0 ≤ M - 1)]
  have hfac1 : (Real.sqrt M + 1) * Real.sqrt (M - 1) ≤ 2 * M - 1 := by
    have : 0 ≤ (Real.sqrt M + 1) * Real.sqrt (M - 1) := by positivity
    nlinarith
  have h1q : Real.sqrt (1 - M / K) ≤ 1 := by
    rw [Real.sqrt_le_one, show 1 - M / K = (K - M) / K by field_simp [ne_of_gt (by linarith : 0 < K)],
      div_le_one (by linarith)]; linarith
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (M / K))]
  calc (Real.sqrt M + 1) * Real.sqrt (M - 1) + Real.sqrt (1 - M / K)
      ≤ (2 * M - 1) + 1 := add_le_add hfac1 h1q
    _ = 2 * M := by ring
    _ = Real.sqrt (M * K) * (2 * Real.sqrt (M / K)) := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith)]
        have hK_ne : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        field_simp [hK_ne]; linarith [Real.mul_self_sqrt (by linarith : 0 ≤ M)]

/-- **Theorem 4.3 (Sharp Truncated-Weight `ℓ`-Discrepancy Bound, `ps17_sigma_l_discrepancy_ub`):**
For every `1 ≤ ℓ ≤ k`, finite index set `ι`, and `n i ≥ 1`, the `ℓ`-party discrepancy of
`⊕ᵢ DISJ_{nᵢ,k}` under `⊗ᵢ σ_{nᵢ,k,ℓ}` is at most `∏ᵢ √((2^ℓ - 1) (binomLe k ℓ - 1) / nᵢ)`. -/
theorem ps17_sigma_l_discrepancy_ub {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → Nat} (hn : ∀ i, 1 ≤ n i) {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    HasLDiscrepancyBound
      (xorPartialFun (fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X))
        Finset.univ)
      (prodDist (fun i => sigmaDist (n i) k l) Finset.univ) l
      (∏ i : ι, Real.sqrt (((2 ^ l - 1 : Nat) : ℝ) * ((binomLe k l - 1 : Nat) : ℝ)) /
        Real.sqrt ((n i : Nat) : ℝ)) := by
  by_cases hE : IsEmpty ι
  · intro C _
    rw [Finset.prod_eq_one fun i _ => False.elim (hE.false i)]
    let x0 : NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) :=
      fun _ i => False.elim (hE.false i.1)
    rw [cylCorrReal, Fintype.sum_subsingleton _ x0]
    have hpd1 : prodDist (fun i => sigmaDist (n i) k l) Finset.univ x0 = 1 := by
      dsimp only [prodDist]; exact Finset.prod_eq_one fun i _ => False.elim (hE.false i.1)
    have hsgn : |ps17SgnOpt (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ x0)| ≤ 1 := by
      rw [ps17SgnOpt_xorPartialFun, Finset.prod_eq_one fun i _ => False.elim (hE.false i.1)]; norm_num
    rw [hpd1]; split_ifs <;> simp [hsgn]
  · intro C ⟨Scyl, hSc_le, hSc_supp⟩
    let a : Nat := Scyl.card
    let eS := Fintype.equivFinOfCardEq (Fintype.card_coe Scyl)
    let eC : (Scylᶜ : Finset (Fin k)) ≃ Fin (k - a) := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
    let eSum : Scyl ⊕ (Scylᶜ : Finset (Fin k)) ≃ Fin k :=
      ((Equiv.sumCongr eS eC).trans finSumFinEquiv).trans (Fin.castOrderIso (by omega)).toEquiv
    let eSplit : Fin k ≃ Scyl ⊕ (Scylᶜ : Finset (Fin k)) :=
      { toFun := fun x => if hx : x ∈ Scyl then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x => by by_cases hx : x ∈ Scyl <;> simp [hx]
        right_inv := fun s => by cases s with
          | inl x => simp [x.2]
          | inr x => simp [Finset.mem_compl.mp x.2] }
    let σ : Fin k ≃ Fin k := eSum.symm.trans eSplit.symm
    obtain ⟨C', hC'_eq, hC'_supp⟩ := cylCorrReal_reindex σ
      (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ)
      (prodDist (fun i => sigmaDist (n i) k l) Finset.univ) C
    have hreidx_corr : cylCorrReal (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ)
          (prodDist (fun i => sigmaDist (n i) k l) Finset.univ) C =
        cylCorrReal (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ)
          (prodDist (fun i => sigmaDist (n i) k l) Finset.univ) C' := by
      rw [hC'_eq]; dsimp only [cylCorrReal]; refine Finset.sum_congr rfl fun y _ => ?_
      have hcast : (fun j => σ.apply_symm_apply j ▸ y (σ.symm j)) = fun j => y (σ.symm j) := funext fun _ => by simp
      simp only [hcast]
      have hpd : prodDist (fun i => sigmaDist (n i) k l) Finset.univ (fun j => y (σ.symm j)) =
          prodDist (fun i => sigmaDist (n i) k l) Finset.univ y := by
        dsimp only [prodDist]; exact Finset.prod_congr rfl fun i _ => (sigmaDist_reindex σ.symm (fun j => y j i)).1
      have hfx : ps17SgnOpt (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ
            (fun j => y (σ.symm j))) =
          ps17SgnOpt (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ y) := by
        rw [ps17SgnOpt_xorPartialFun, ps17SgnOpt_xorPartialFun]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hd := (sigmaDist_reindex (l := l) σ.symm (fun j => y j i)).2
        change ps17SgnOpt (some (disjPS17 k (n i) fun j => y (σ.symm j) i)) =
          ps17SgnOpt (some (disjPS17 k (n i) fun j => y j i))
        rw [hd]
      rw [hpd, hfx]
    have hC'_pref : cylHasSupport C' (prefixLCyl k l) := cylHasSupport_mono (fun j hj => by
      have hjSc : σ j ∈ Scyl := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hs : eSum.symm j with
      | inl x =>
          have h1 := congrArg eSum hs; rw [eSum.apply_symm_apply] at h1
          have hlt_a : j.val < a := by
            rw [h1]
            dsimp only [eSum, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
              RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, finSumFinEquiv_apply_left]
            exact (eS x).isLt
          omega
      | inr x => exact absurd (Finset.mem_compl.mp x.2) (by simpa [σ, hs, eSplit] using hjSc))
      (hC'_supp Scyl hSc_supp)
    rw [hreidx_corr]
    rcases eq_or_lt_of_le hlk with rfl | hl_lt
    · refine (ps17_sigma_discrepancy_ub hn hl C'
          ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin], fun _ hj => absurd (Finset.mem_univ _) hj⟩).trans
        (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_)
      rw [binomLe_self]
      have h2k_pos : 1 ≤ 2 ^ l - 1 := by have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl; omega
      have hM1 : (1 : ℝ) ≤ ((2 ^ l - 1 : Nat) : ℝ) := by exact_mod_cast h2k_pos
      have hf := ps17_l_factor_le_sqrt_prod hM1 le_rfl
      rw [div_self (by linarith), sub_self, Real.sqrt_zero, add_zero, Real.sqrt_one, mul_one] at hf
      rw [show ((2 ^ l - 2 : Nat) : ℝ) = ((2 ^ l - 1 : Nat) : ℝ) - 1 by
        rw [show 2 ^ l - 2 = (2 ^ l - 1) - 1 by omega, Nat.cast_sub h2k_pos, Nat.cast_one]]
      rw [← div_div]
      exact div_le_div_of_nonneg_right hf (Real.sqrt_nonneg _)
    · let q : ℝ := ((2 ^ l - 1 : Nat) : ℝ) / ((binomLe k l - 1 : Nat) : ℝ)
      let F := fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X)
      let a_i (i : ι) : ℝ := (Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) /
        (2 * Real.sqrt (q * (n i : ℝ)))
      let b_i (i : ι) : ℝ := Real.sqrt (1 - q) / (2 * Real.sqrt (q * (n i : ℝ)))
      let D (A : Finset ι) : ℝ := ∏ i ∈ A, a_i i
      have hD_nn (A : Finset ι) : 0 ≤ D A := Finset.prod_nonneg fun i _ => by dsimp only [a_i]; positivity
      have hD := hasSDiscrepancyBound_prodDist_sub F (fun i => sigmaTildeL (n := n i) (le_of_lt hl_lt))
        (prefixLCyl k l) a_i fun A => sigmaTildeL_tensor_disc (ι := A) (n := fun i => n i.1)
          (fun i => hn i.1) hl hl_lt
      have hcont := ps17_discrepancy_l1_continuity_S F (fun i => sigmaDist (n i) k l)
        (fun i => sigmaTildeL (n := n i) (le_of_lt hl_lt)) (prefixLCyl k l) D hD_nn hD C' hC'_pref
      refine hcont.trans ?_
      have hsum_le : (∑ A : Finset ι, D A * ∏ i ∈ Finset.univ \ A,
            l1Dist (sigmaDist (n i) k l) (sigmaTildeL (le_of_lt hl_lt))) ≤
          ∑ A : Finset ι, (∏ i ∈ A, a_i i) * ∏ i ∈ Finset.univ \ A, b_i i :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            fun i _ => l1Dist_sigmaDist_sigmaTildeL (hn i) hl hl_lt) (hD_nn A)
      refine hsum_le.trans ?_
      have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by ext; simp
      rw [hpow, ← Finset.prod_add]
      refine Finset.prod_le_prod₀ (fun i _ => by dsimp only [a_i, b_i]; positivity) fun i _ => ?_
      have h2l_lt := binomLe_lt_of_lt hl hl_lt
      have h2l_ge : 2 ≤ 2 ^ l := by have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl; omega
      have hM1 : (1 : ℝ) ≤ ((2 ^ l - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ l - 1)
      have hMK : ((2 ^ l - 1 : Nat) : ℝ) ≤ ((binomLe k l - 1 : Nat) : ℝ) := by
        exact_mod_cast (by omega : 2 ^ l - 1 ≤ binomLe k l - 1)
      have hf := ps17_l_factor_le_sqrt_prod hM1 hMK
      have h2m : ((2 ^ l - 2 : Nat) : ℝ) = ((2 ^ l - 1 : Nat) : ℝ) - 1 := by
        rw [show 2 ^ l - 2 = (2 ^ l - 1) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ 2 ^ l - 1), Nat.cast_one]
      have hsq_q : Real.sqrt (q * (n i : ℝ)) = Real.sqrt q * Real.sqrt (n i : ℝ) :=
        Real.sqrt_mul (by dsimp only [q]; positivity) _
      dsimp only [a_i, b_i]
      rw [← add_div, hsq_q,
        show ((Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) +
              Real.sqrt (1 - q)) / (2 * (Real.sqrt q * Real.sqrt (n i : ℝ))) =
            (((Real.sqrt ((2 ^ l - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ l - 2 : Nat) : ℝ) +
              Real.sqrt (1 - q)) / (2 * Real.sqrt q)) / Real.sqrt (n i : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by rw [h2m]; exact hf) (Real.sqrt_nonneg _)

/-- **Theorem 4.3 (`binomLe` Form, `ps17_sigma_l_discrepancy_binomLe_ub`):**
For every `1 ≤ ℓ ≤ k`, finite index set `ι`, and `n i ≥ 1`,
`disc_ℓ(⊕ᵢ DISJ_{nᵢ,k}, ⊗ᵢ σ_{nᵢ,k,ℓ}) ≤ ∏ᵢ (binomLe k ℓ / √nᵢ)`. -/
theorem ps17_sigma_l_discrepancy_binomLe_ub {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → Nat} (hn : ∀ i, 1 ≤ n i) {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    HasLDiscrepancyBound
      (xorPartialFun (fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X))
        Finset.univ)
      (prodDist (fun i => sigmaDist (n i) k l) Finset.univ) l
      (∏ i : ι, (binomLe k l : ℝ) / Real.sqrt ((n i : Nat) : ℝ)) := by
  intro C hC
  refine (ps17_sigma_l_discrepancy_ub hn hl hlk C hC).trans
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h2l_le : 2 ^ l ≤ binomLe k l := by
    rw [← binomLe_self l]; dsimp only [binomLe]; exact Finset.sum_le_sum fun w _ => Nat.choose_le_choose w hlk
  have hM : ((2 ^ l - 1 : Nat) : ℝ) ≤ (binomLe k l : ℝ) := by exact_mod_cast (by omega : 2 ^ l - 1 ≤ binomLe k l)
  have hK : ((binomLe k l - 1 : Nat) : ℝ) ≤ (binomLe k l : ℝ) := by
    have := binomLe_pos k l; exact_mod_cast (by omega : binomLe k l - 1 ≤ binomLe k l)
  calc Real.sqrt (((2 ^ l - 1 : Nat) : ℝ) * ((binomLe k l - 1 : Nat) : ℝ))
      ≤ Real.sqrt ((binomLe k l : ℝ) * (binomLe k l : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul hM hK (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (binomLe k l : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)


/-! ## Section 4: Composition Lower Bound, Repaired `UDISJ`/`DISJ` Bounds, & Simultaneous UB -/

/-- Partial composed function `f ∘ UDISJ_{r,k}` over `n_out` independent `r × k` blocks. -/
def composedPartialFun {n_out r k : Nat} (f : (Fin n_out → Bool) → Option Bool)
    (X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool)) : Option Bool :=
  if h : ∀ i : Fin n_out, (udisjPS17 k r (fun j q => X j i q)).isSome then
    f (fun i => (udisjPS17 k r (fun j q => X j i q)).get (h i))
  else none

private def nofBlockEquiv (n_out r k : Nat) :
    NOFDomain k (fun _ => Fin n_out → Fin r → Bool) ≃
      ((i : Fin n_out) → NOFDomain k (fun _ => Fin r → Bool)) where
  toFun X i j q := X j i q
  invFun Y j i q := Y i j q
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_half_pow_lt_two (m : Nat) :
    ∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ t < 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ']
      have hsub : (∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ (t + 1)) =
          (1 / 2 : ℝ) * ∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub]
      linarith

/-- **Theorem 4.5 (`ps17_composed_udisj_lb`):**
For any `n_out, r, k, d ≥ 1`, any partial function `f : (Fin n_out → Bool) → Option Bool`
with `¬ HasPartialApproxDegLe f δ (d - 1)`, and any randomized NOF protocol `R` computing
`f ∘ UDISJ_{r,k}` with pointwise error `≤ ε` on its domain,
`δ - ε ≤ 2 ^ R.cost * ((6 * n_out * binomLe k (min R.cost k)) / (d * √r)) ^ d`. -/
theorem ps17_composed_udisj_lb {n_out r k d : Nat} (hn : 1 ≤ n_out) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (f : (Fin n_out → Bool) → Option Bool)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (_hδ0 : 0 ≤ δ) (hdeg : ¬ HasPartialApproxDegLe f δ (d - 1))
    (R : RandNOFProtocol k (fun _ => Fin n_out → Fin r → Bool) Bool)
    (herr : ∀ X b, composedPartialFun f X = some b →
      randErrProbPartial R (composedPartialFun f) X ≤ ε) :
    δ - ε ≤ (2 : ℝ) ^ R.cost *
      ((6 * (n_out : ℝ) * (binomLe k (min R.cost k) : ℝ)) /
        ((d : ℝ) * Real.sqrt (r : ℝ))) ^ d := by
  by_cases hδε : δ ≤ ε
  · exact le_trans (sub_nonpos.mpr hδε) (by positivity)
  · have hε_lt_δ : ε < δ := lt_of_not_ge hδε
    have hδ_lt_one : δ < 1 := by
      by_contra hge
      exact hdeg (hasPartialApproxDegLe_of_one_le f (not_lt.mp hge) (d - 1))
    let Pi : NOFDomain k (fun _ => Fin n_out → Fin r → Bool) → ℝ := fun X =>
      ∑ seed : Fin R.numSeeds, R.weight seed * (if (R.proto seed).eval X then 1 else 0)
    have hPi_nn (X : _) : 0 ≤ Pi X :=
      Finset.sum_nonneg fun seed _ => mul_nonneg (R.weight_nonneg seed) (by split_ifs <;> norm_num)
    have hPi_le (X : _) : Pi X ≤ 1 := by
      have h1 : Pi X ≤ ∑ seed : Fin R.numSeeds, R.weight seed :=
        Finset.sum_le_sum fun seed _ => by
          by_cases he : (R.proto seed).eval X = true
          · simp [he]
          · simp [he, R.weight_nonneg seed]
      exact h1.trans_eq R.weight_sum
    have hPi_dom (X : _) {b : Bool} (hX : composedPartialFun f X = some b) :
        |bool01 b - Pi X| ≤ ε := by
      have herrX := herr X b hX
      dsimp only [randErrProbPartial] at herrX
      rw [hX] at herrX
      cases b
      · have hpi : Pi X = ∑ seed : Fin R.numSeeds,
            if (R.proto seed).eval X = false then 0 else R.weight seed :=
          Finset.sum_congr rfl fun seed _ => by
            cases (R.proto seed).eval X <;> simp
        rw [bool01, ite_f Bool.false_ne_true, zero_sub, abs_neg, abs_of_nonneg (hPi_nn X), hpi]
        exact herrX
      · have hpi : 1 - Pi X = ∑ seed : Fin R.numSeeds,
            if (R.proto seed).eval X = true then 0 else R.weight seed := by
          rw [← R.weight_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun seed _ => ?_
          cases (R.proto seed).eval X <;> simp
        rw [bool01, ite_t rfl, hpi, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by
          split_ifs; exacts [le_rfl, R.weight_nonneg _])]
        exact herrX
    have hR_pos : 1 ≤ R.cost := by
      by_contra hR0
      have hcost0 : R.cost = 0 := by omega
      have hconst : ∀ (π : NOFProtocol k (fun _ => Fin n_out → Fin r → Bool) Bool),
          π.cost = 0 → ∀ X₁ X₂, π.eval X₁ = π.eval X₂ := by
        intro π hπ X₁ X₂
        cases π with
        | leaf a => rfl
        | speak j g l_p r_p => simp [NOFProtocol.cost] at hπ
      let X₀ : NOFDomain k (fun _ => Fin n_out → Fin r → Bool) := fun _ _ _ => false
      have hPi_const (X : _) : Pi X = Pi X₀ := by
        refine Finset.sum_congr rfl fun seed _ => ?_
        rw [hconst (R.proto seed) (Nat.le_zero.mp (hcost0 ▸ R.cost_le seed)) X X₀]
      let pC : (Fin n_out → Bool) → ℝ := fun _ => Pi X₀
      have hpC_mem : pC ∈ polySubmodule n_out (d - 1) := by
        have hsm : pC = Pi X₀ • SherstovApproxDegreeDualCore.walshChi (n := n_out) ∅ := by
          ext z; dsimp only [pC, _root_.Pi.smul_apply, smul_eq_mul]; simp [walshChi_empty]
        rw [hsm]
        exact Submodule.smul_mem _ _ (walshChi_mem_polySubmodule (by simp))
      refine hdeg ⟨pC, hpC_mem, fun z b hfz => ?_, fun z _ => ?_⟩
      · let Xz : NOFDomain k (fun _ => Fin n_out → Fin r → Bool) := fun _ i q =>
          if z i then false else decide (q.val = 0)
        have hu (i : Fin n_out) : udisjPS17 k r (fun j q => Xz j i q) = some (z i) := by
          cases hzi : z i
          · have hall : allOnesRows k r (fun j q => Xz j i q) = {⟨0, hr⟩} := by
              ext q
              simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff, Xz, hzi, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq]
              exact ⟨fun h => h ⟨0, hk⟩, fun hq _ => hq⟩
            have hd : disjPS17 k r (fun j q => Xz j i q) = false :=
              (disjPS17_eq_false_iff k r _).mpr ⟨⟨0, hr⟩, by simp [hall]⟩
            simp [udisjPS17, hall, hd]
          · have hall : allOnesRows k r (fun j q => Xz j i q) = ∅ := by
              ext q
              simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, Xz, hzi, ↓reduceIte]
              exact fun h => Bool.false_ne_true (h ⟨0, hk⟩)
            have hd : disjPS17 k r (fun j q => Xz j i q) = true :=
              (disjPS17_eq_true_iff k r _).mpr hall
            simp [udisjPS17, hall, hd]
        have hcomp : composedPartialFun f Xz = some b := by
          dsimp only [composedPartialFun]
          have hs : ∀ i : Fin n_out, (udisjPS17 k r (fun j q => Xz j i q)).isSome = true :=
            fun i => by simp [hu i]
          rw [dite_t hs]
          convert hfz using 2; funext i
          simp only [hu i, Option.get_some]
        have hbd := hPi_dom Xz hcomp
        rw [hPi_const Xz] at hbd
        exact hbd.trans (le_of_lt hε_lt_δ)
      · rw [abs_of_nonneg (hPi_nn X₀)]
        exact (hPi_le X₀).trans (by linarith)
    let l : Nat := min R.cost k
    have hl : 1 ≤ l := le_min hR_pos hk
    have hlk : l ≤ k := Nat.min_le_right _ _
    let μz (z : Fin n_out → Bool) (i : Fin n_out) (Xi : NOFDomain k (fun _ => Fin r → Bool)) : ℝ :=
      if z i then sigmaDist0 r k l Xi else sigmaDist1 r k l Xi
    have hμz_nn (z : Fin n_out → Bool) (i : Fin n_out) (Xi : _) : 0 ≤ μz z i Xi := by
      dsimp only [μz, sigmaDist0, sigmaDist1]; split_ifs <;> positivity
    have hμz_sum (z : Fin n_out → Bool) (i : Fin n_out) :
        (∑ Xi : NOFDomain k (fun _ => Fin r → Bool), μz z i Xi) = 1 := by
      dsimp only [μz]; split_ifs
      · exact sum_sigmaDist0 hl hlk
      · exact sum_sigmaDist1 hr hl hlk
    have hμz_prod_sum (z : Fin n_out → Bool) :
        (∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
          ∏ i : Fin n_out, μz z i (fun j q => X j i q)) = 1 := by
      rw [Fintype.sum_equiv (nofBlockEquiv n_out r k)
        (fun X => ∏ i : Fin n_out, μz z i (fun j q => X j i q))
        (fun Y => ∏ i : Fin n_out, μz z i (Y i)) (fun _ => rfl), ← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hμz_sum z i
    have hμz_match (z : Fin n_out → Bool) (X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool))
        (hne : (∏ i : Fin n_out, μz z i (fun j q => X j i q)) ≠ 0) :
        composedPartialFun f X = f z := by
      have hi_ne (i : Fin n_out) : μz z i (fun j q => X j i q) ≠ 0 := fun h0 =>
        hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hu (i : Fin n_out) : udisjPS17 k r (fun j q => X j i q) = some (z i) := by
        have hzi := hi_ne i
        dsimp only [μz] at hzi
        cases hzb : z i
        · simp only [hzb, Bool.false_eq_true, ↓reduceIte, sigmaDist1, ne_eq, ite_eq_right_iff,
            inv_eq_zero, Nat.cast_eq_zero, Classical.not_imp] at hzi
          exact (disj_sigmaSupp1 hzi.1).2
        · simp only [hzb, ↓reduceIte, sigmaDist0, ne_eq, ite_eq_right_iff, inv_eq_zero,
            Nat.cast_eq_zero, Classical.not_imp] at hzi
          exact (disj_sigmaSupp0 hk hzi.1).2
      dsimp only [composedPartialFun]
      have hs : ∀ i : Fin n_out, (udisjPS17 k r (fun j q => X j i q)).isSome = true :=
        fun i => by simp [hu i]
      rw [dite_t hs]
      congr 1; funext i
      simp only [hu i, Option.get_some]
    let pAvg (z : Fin n_out → Bool) : ℝ :=
      ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
        (∏ i : Fin n_out, μz z i (fun j q => X j i q)) * Pi X
    have hpAvg_le (z : Fin n_out → Bool) : |pAvg z| ≤ 1 := by
      have hnn : 0 ≤ pAvg z := Finset.sum_nonneg fun X _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => hμz_nn z i _) (hPi_nn X)
      have hle : pAvg z ≤ ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
          ∏ i : Fin n_out, μz z i (fun j q => X j i q) :=
        Finset.sum_le_sum fun X _ => mul_le_of_le_one_right
          (Finset.prod_nonneg fun i _ => hμz_nn z i _) (hPi_le X)
      rw [abs_of_nonneg hnn]
      exact hle.trans_eq (hμz_prod_sum z)
    have hpAvg_dom (z : Fin n_out → Bool) {b : Bool} (hf : f z = some b) :
        |bool01 b - pAvg z| ≤ ε := by
      have hsub : bool01 b - pAvg z =
          ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            (∏ i : Fin n_out, μz z i (fun j q => X j i q)) * (bool01 b - Pi X) := by
        have h1 : bool01 b = ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            (∏ i : Fin n_out, μz z i (fun j q => X j i q)) * bool01 b := by
          rw [← Finset.sum_mul, hμz_prod_sum z, one_mul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (X : _) :
          |(∏ i : Fin n_out, μz z i (fun j q => X j i q)) * (bool01 b - Pi X)| ≤
            (∏ i : Fin n_out, μz z i (fun j q => X j i q)) * ε := by
        have hpn : 0 ≤ ∏ i : Fin n_out, μz z i (fun j q => X j i q) :=
          Finset.prod_nonneg fun i _ => hμz_nn z i (fun j q => X j i q)
        rw [abs_mul, abs_of_nonneg hpn]
        by_cases h0 : (∏ i : Fin n_out, μz z i (fun j q => X j i q)) = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hPi_dom X ((hμz_match z X h0).trans hf)) hpn
      refine (Finset.sum_le_sum fun X _ => hterm X).trans ?_
      rw [← Finset.sum_mul, hμz_prod_sum z, one_mul]
    have hμz_walsh (z : Fin n_out → Bool) (i : Fin n_out) (Xi : NOFDomain k (fun _ => Fin r → Bool)) :
        μz z i Xi = sigmaDist r k l Xi *
          (1 + SherstovApproxDegreeDualCore.sgn (z i) * ps17SgnOpt (some (disjPS17 k r Xi))) := by
      dsimp only [μz, sigmaDist]
      by_cases h0 : Xi ∈ sigmaSupp0 r k l
      · have hnot1 : Xi ∉ sigmaSupp1 r k l :=
          Finset.disjoint_left.mp (sigmaSupp0_disj_sigmaSupp1 hk) h0
        have hd0 := (disj_sigmaSupp0 hk h0).1
        (cases z i <;>
          simp [sigmaDist1, hnot1, hd0, SherstovApproxDegreeDualCore.sgn, ps17SgnOpt, ps17Sgn]); ring
      · by_cases h1 : Xi ∈ sigmaSupp1 r k l
        · have hd1 := (disj_sigmaSupp1 h1).1
          (cases z i <;>
            simp [sigmaDist0, h0, hd1, SherstovApproxDegreeDualCore.sgn, ps17SgnOpt, ps17Sgn]); ring
        · cases z i <;> simp [sigmaDist0, sigmaDist1, h0, h1]
    have hfourier_eq (S : Finset (Fin n_out)) :
        fourierCoeff pAvg S =
          ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * Pi X *
              ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) := by
      have hprod_walsh (z : Fin n_out → Bool) (X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool)) :
          (∏ i : Fin n_out, μz z i (fun j q => X j i q)) =
            (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
              ∑ T : Finset (Fin n_out), SherstovApproxDegreeDualCore.walshChi T z *
                ∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) := by
        simp_rw [hμz_walsh, Finset.prod_mul_distrib, Finset.prod_one_add]
        congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp only [SherstovApproxDegreeDualCore.walshChi]; rw [Finset.prod_mul_distrib]
      rw [fourierCoeff]
      have hsum_z : (∑ z : Fin n_out → Bool, pAvg z * SherstovApproxDegreeDualCore.walshChi S z) =
          ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * Pi X *
              ∑ T : Finset (Fin n_out), (∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) *
                ∑ z : Fin n_out → Bool, SherstovApproxDegreeDualCore.walshChi T z *
                  SherstovApproxDegreeDualCore.walshChi S z := by
        have hinner (z : Fin n_out → Bool) :
            pAvg z * SherstovApproxDegreeDualCore.walshChi S z =
              ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
                (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * Pi X *
                  ∑ T : Finset (Fin n_out),
                    (∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) *
                      (SherstovApproxDegreeDualCore.walshChi T z *
                        SherstovApproxDegreeDualCore.walshChi S z) := by
          dsimp only [pAvg]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun X _ => ?_
          have hsw : (∑ T : Finset (Fin n_out), SherstovApproxDegreeDualCore.walshChi T z *
                ∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) *
                SherstovApproxDegreeDualCore.walshChi S z =
              ∑ T : Finset (Fin n_out), (∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) *
                (SherstovApproxDegreeDualCore.walshChi T z * SherstovApproxDegreeDualCore.walshChi S z) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ => by ring
          rw [hprod_walsh z X, mul_right_comm _ _ (Pi X), mul_assoc, hsw]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        simp_rw [← Finset.mul_sum, Finset.sum_comm (t := (Finset.univ : Finset (Finset (Fin n_out))))]
        congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_sum]
      rw [hsum_z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      have hT : (∑ T : Finset (Fin n_out),
            (∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) *
              ∑ z : Fin n_out → Bool, SherstovApproxDegreeDualCore.walshChi T z *
                SherstovApproxDegreeDualCore.walshChi S z) =
          ((2 ^ n_out : Nat) : ℝ) * ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) := by
        have hpt (T : Finset (Fin n_out)) :
            (∏ i ∈ T, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) *
              ∑ z : Fin n_out → Bool, SherstovApproxDegreeDualCore.walshChi T z *
                SherstovApproxDegreeDualCore.walshChi S z =
            if T = S then ((2 ^ n_out : Nat) : ℝ) *
              ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) else 0 := by
          rw [SherstovApproxDegreeDualCore.sum_walshChi_mul]
          split_ifs with hTS
          · subst hTS; push_cast; ring
          · simp
        simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hT]
      have h2ne : ((2 ^ n_out : Nat) : ℝ) ≠ 0 := by positivity
      field_simp [h2ne]
    have hcoeff_bd (S : Finset (Fin n_out)) (hSne : S.Nonempty) :
        |fourierCoeff pAvg S| ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
      have hpi_split (X : _) :
          Pi X = (1 / 2 : ℝ) - (1 / 2 : ℝ) * ∑ seed : Fin R.numSeeds, R.weight seed *
            ps17Sgn ((R.proto seed).eval X) := by
        dsimp only [Pi]
        have h1 : (∑ seed : Fin R.numSeeds, R.weight seed * (if (R.proto seed).eval X then (1 : ℝ) else 0)) =
            ∑ seed : Fin R.numSeeds, ((1 / 2 : ℝ) * R.weight seed -
              (1 / 2 : ℝ) * (R.weight seed * ps17Sgn ((R.proto seed).eval X))) :=
          Finset.sum_congr rfl fun seed _ => by
            (cases (R.proto seed).eval X <;> simp [ps17Sgn]); ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, R.weight_sum, mul_one]
      have hconst_zero : (∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
          (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
            ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) = 0 := by
        rw [Fintype.sum_equiv (nofBlockEquiv n_out r k) _
          (fun Y => ∏ i : Fin n_out, sigmaDist r k l (Y i) *
            if i ∈ S then ps17SgnOpt (some (disjPS17 k r (Y i))) else 1) (fun X => by
              rw [Finset.prod_mul_distrib]
              congr 1
              simp only [Finset.prod_ite_mem, Finset.univ_inter]
              rfl)]
        rw [← Fintype.prod_sum (fun i Xi => sigmaDist r k l Xi *
          if i ∈ S then ps17SgnOpt (some (disjPS17 k r Xi)) else 1)]
        obtain ⟨i₀, hi₀⟩ := hSne
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          simp only [ite_t hi₀]
          exact sigmaDist0_balanced_sum hr hl hlk)
      have hleaf_bd (seed : Fin R.numSeeds) (leaf : CylPred k (fun _ => Fin n_out → Fin r → Bool) × Bool)
          (hleaf : leaf ∈ nofLeaves (R.proto seed)) :
          |∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
              if cylInterEval leaf.1 X = true then
                (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
                  ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))
              else 0| ≤ ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
        let DomS := NOFDomain k (fun _ => (i : (Finset.univ : Finset S)) → Fin r → Bool)
        let DomC := NOFDomain k (fun _ => (i : (Sᶜ : Finset (Fin n_out))) → Fin r → Bool)
        let combineSC : DomS × DomC → NOFDomain k (fun _ => Fin n_out → Fin r → Bool) :=
          fun ⟨XS, Xc⟩ j i => if hi : i ∈ S then XS j ⟨⟨i, hi⟩, Finset.mem_univ _⟩
            else Xc j ⟨i, Finset.mem_compl.mpr hi⟩
        let eSC : DomS × DomC ≃ NOFDomain k (fun _ => Fin n_out → Fin r → Bool) :=
          { toFun := combineSC
            invFun := fun X => (fun j i => X j i.1.1, fun j i => X j i.1)
            left_inv := fun ⟨XS, Xc⟩ => Prod.ext
              (funext fun j => funext fun ⟨⟨i, hi⟩, _⟩ => by simp [combineSC, hi])
              (funext fun j => funext fun ⟨i, hi⟩ => by simp [combineSC, Finset.mem_compl.mp hi])
            right_inv := fun X => funext fun j => funext fun i => by by_cases hi : i ∈ S <;> simp [combineSC, hi] }
        let wC (Xc : DomC) : ℝ := ∏ i : (Sᶜ : Finset (Fin n_out)), sigmaDist r k l (fun j q => Xc j i q)
        have hwC_nn (Xc : DomC) : 0 ≤ wC Xc :=
          Finset.prod_nonneg fun _ _ => by dsimp only [sigmaDist, sigmaDist0, sigmaDist1]; split_ifs <;> positivity
        have hwC_sum : (∑ Xc : DomC, wC Xc) = 1 := by
          let eC : DomC ≃ ((i : (Sᶜ : Finset (Fin n_out))) → NOFDomain k (fun _ => Fin r → Bool)) :=
            { toFun := fun Xc i j q => Xc j i q, invFun := fun Y j i q => Y i j q
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          dsimp only [wC]
          rw [Fintype.sum_equiv eC (fun Xc => ∏ i : (Sᶜ : Finset (Fin n_out)), sigmaDist r k l fun j q => Xc j i q)
            (fun Y => ∏ i : (Sᶜ : Finset (Fin n_out)), sigmaDist r k l (Y i)) (fun _ => rfl),
            ← Fintype.prod_sum]
          refine Finset.prod_eq_one fun i _ => ?_
          dsimp only [sigmaDist]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sigmaDist0 hl hlk,
            sum_sigmaDist1 hr hl hlk]
          ring
        obtain ⟨Scyl, hScyl_le, hScyl_supp⟩ := nofLeaves_activeSpeakers_support (R.proto seed) leaf hleaf
        have hScyl_l : Scyl.card ≤ l := le_trans hScyl_le (le_min (le_trans (Nat.min_le_left _ _) (R.cost_le seed))
          (Nat.min_le_right _ _))
        let CX (Xc : DomC) : CylPred k (fun _ => (i : (Finset.univ : Finset S)) → Fin r → Bool) :=
          fun j w => leaf.1 j fun q hq i => if hi : i ∈ S then w q hq ⟨⟨i, hi⟩, Finset.mem_univ _⟩
            else Xc q ⟨i, Finset.mem_compl.mpr hi⟩
        have hCX_l (Xc : DomC) : IsLCylPred l (CX Xc) :=
          ⟨Scyl, hScyl_l, fun j hj w => hScyl_supp j hj _⟩
        have hsum_rew : (∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
              if cylInterEval leaf.1 X = true then
                (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
                  ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) else 0) =
            ∑ Xc : DomC, wC Xc * cylCorrReal
              (xorPartialFun (fun (_ : S) (Y : NOFDomain k (fun _ => Fin r → Bool)) => some (disjPS17 k r Y))
                Finset.univ)
              (prodDist (fun (_ : S) => sigmaDist r k l) Finset.univ) (CX Xc) := by
          rw [← (Fintype.sum_equiv eSC
            (fun p => if cylInterEval leaf.1 (eSC p) = true then
              (∏ i : Fin n_out, sigmaDist r k l (fun j q => (eSC p) j i q)) *
                ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => (eSC p) j i q))) else 0)
            (fun X => if cylInterEval leaf.1 X = true then
              (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
                ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) else 0)
            (fun _ => rfl)), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun Xc _ => ?_
          rw [cylCorrReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun XS _ => ?_
          have hcyl : cylInterEval leaf.1 (eSC (XS, Xc)) = cylInterEval (CX Xc) XS := rfl
          have hXS_eq' : XS = (fun j (x : (Finset.univ : Finset S)) => (eSC (XS, Xc)) j x.1.1) :=
            (congrArg Prod.fst (eSC.left_inv (XS, Xc))).symm
          have hXS_eq (x : (Finset.univ : Finset S)) :
              (fun j q => XS j x q) = (fun j q => (eSC (XS, Xc)) j x.1.1 q) :=
            funext fun j => congrFun (congrFun hXS_eq' j) x
          have hpd : (∏ i : Fin n_out, sigmaDist r k l (fun j q => (eSC (XS, Xc)) j i q)) =
              wC Xc * prodDist (fun (_ : S) => sigmaDist r k l) Finset.univ XS := by
            rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n_out)))
              (fun i => i ∈ S)]
            have hS_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin n_out => i ∈ S),
                sigmaDist r k l (fun j q => (eSC (XS, Xc)) j i q)) =
                prodDist (fun (_ : S) => sigmaDist r k l) Finset.univ XS := by
              have hf : Finset.univ.filter (fun i : Fin n_out => i ∈ S) = S := by ext; simp
              rw [hf, ← Finset.prod_coe_sort S]
              dsimp only [prodDist]
              exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ : S => Finset.mem_univ _))
                (fun i => sigmaDist r k l (fun j q => XS j i q))
                (fun i => sigmaDist r k l (fun j q => (eSC (XS, Xc)) j i.1 q))
                (fun x => congrArg (sigmaDist r k l) (hXS_eq x))).symm
            have hC_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin n_out => i ∉ S),
                sigmaDist r k l (fun j q => (eSC (XS, Xc)) j i q)) = wC Xc := by
              have hf : Finset.univ.filter (fun i : Fin n_out => i ∉ S) = Sᶜ := by
                ext i; simp [Finset.mem_compl]
              rw [hf, ← Finset.prod_coe_sort (Sᶜ : Finset (Fin n_out))]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [eSC, combineSC, Finset.mem_compl.mp i.2]
            rw [hS_eq, hC_eq, mul_comm]
          have hsgn : (∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => (eSC (XS, Xc)) j i q)))) =
              ps17SgnOpt (xorPartialFun (fun (_ : S) Y => some (disjPS17 k r Y)) Finset.univ XS) := by
            rw [ps17SgnOpt_xorPartialFun, ← Finset.prod_coe_sort S]
            exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ : S => Finset.mem_univ _))
              (fun i => ps17SgnOpt (some (disjPS17 k r fun j q => XS j i q)))
              (fun i => ps17SgnOpt (some (disjPS17 k r fun j q => (eSC (XS, Xc)) j i.1 q)))
              (fun x => congrArg (fun f => ps17SgnOpt (some (disjPS17 k r f))) (hXS_eq x))).symm
          rw [hcyl]; split_ifs
          · rw [hpd, hsgn]; ring
          · ring
        rw [hsum_rew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hdisc_bd (Xc : DomC) : |cylCorrReal (xorPartialFun (fun (_ : S) Y => some (disjPS17 k r Y))
            Finset.univ) (prodDist (fun (_ : S) => sigmaDist r k l) Finset.univ) (CX Xc)| ≤
            ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
          have hb := ps17_sigma_l_discrepancy_binomLe_ub (ι := S) (n := fun _ => r)
            (fun _ => hr) hl hlk (CX Xc) (hCX_l Xc)
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using hb
        calc ∑ Xc : DomC, |wC Xc * cylCorrReal _ _ (CX Xc)|
            = ∑ Xc : DomC, wC Xc * |cylCorrReal _ _ (CX Xc)| :=
              Finset.sum_congr rfl fun Xc _ => by rw [abs_mul, abs_of_nonneg (hwC_nn Xc)]
          _ ≤ ∑ Xc : DomC, wC Xc * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card :=
              Finset.sum_le_sum fun Xc _ => mul_le_mul_of_nonneg_left (hdisc_bd Xc) (hwC_nn Xc)
          _ = ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by rw [← Finset.sum_mul, hwC_sum, one_mul]
      have hseed_bd (seed : Fin R.numSeeds) :
          |∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
              (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * ps17Sgn ((R.proto seed).eval X) *
                ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))| ≤
            (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
        have hpart := nofProtocol_partition_sum (R.proto seed) (fun X a =>
          (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * ps17Sgn a *
            ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))))
        have hrew : (∑ X, (∏ i, sigmaDist r k l (fun j q => X j i q)) * ps17Sgn ((R.proto seed).eval X) *
            ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) =
            ∑ idx : Fin (nofLeaves (R.proto seed)).length,
              ps17Sgn ((nofLeaves (R.proto seed)).get idx).2 *
                ∑ X, if cylInterEval ((nofLeaves (R.proto seed)).get idx).1 X = true then
                  (∏ i, sigmaDist r k l (fun j q => X j i q)) *
                    ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) else 0 := by
          rw [hpart]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun X _ => by split_ifs <;> ring
        rw [hrew]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm (idx : Fin (nofLeaves (R.proto seed)).length) :
            |ps17Sgn ((nofLeaves (R.proto seed)).get idx).2 *
                ∑ X, if cylInterEval ((nofLeaves (R.proto seed)).get idx).1 X = true then
                  (∏ i, sigmaDist r k l (fun j q => X j i q)) *
                    ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) else 0| ≤
              ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
          rw [abs_mul, abs_ps17Sgn, one_mul]
          exact hleaf_bd seed _ (List.get_mem _ idx)
        refine (Finset.sum_le_sum fun idx _ => hterm idx).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hlen : ((nofLeaves (R.proto seed)).length : ℝ) ≤ (2 : ℝ) ^ R.cost := by
          exact_mod_cast (nofLeaves_length_le_two_pow_cost (R.proto seed)).trans
            (Nat.pow_le_pow_right (by decide) (R.cost_le seed))
        exact mul_le_mul_of_nonneg_right hlen (by positivity)
      rw [hfourier_eq S]
      have hsplit_pi : (∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * Pi X *
              ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) =
          -(1 / 2 : ℝ) * ∑ seed : Fin R.numSeeds, R.weight seed *
            ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
              (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * ps17Sgn ((R.proto seed).eval X) *
                ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) := by
        have hpt (X : _) :
            (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * Pi X *
                ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) =
              (1 / 2 : ℝ) * ((∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
                ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) -
              (1 / 2 : ℝ) * ∑ seed : Fin R.numSeeds, R.weight seed *
                ((∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * ps17Sgn ((R.proto seed).eval X) *
                  ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))) := by
          rw [hpi_split X, mul_sub, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun seed _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hconst_zero, mul_zero, zero_sub]
        rw [Finset.sum_comm]
        have hpull : (∑ seed : Fin R.numSeeds, ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            R.weight seed * ((∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
              ps17Sgn ((R.proto seed).eval X) * ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))))) =
          ∑ seed : Fin R.numSeeds, R.weight seed * ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
            (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) * ps17Sgn ((R.proto seed).eval X) *
              ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q))) :=
          Finset.sum_congr rfl fun seed _ => (Finset.mul_sum _ _ _).symm
        rw [hpull]; ring
      rw [hsplit_pi, abs_mul, show |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) by norm_num, mul_assoc (1 / 2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      calc ∑ seed : Fin R.numSeeds, |R.weight seed *
              ∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
                (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
                  ps17Sgn ((R.proto seed).eval X) *
                  ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))|
          = ∑ seed : Fin R.numSeeds, R.weight seed *
              |∑ X : NOFDomain k (fun _ => Fin n_out → Fin r → Bool),
                (∏ i : Fin n_out, sigmaDist r k l (fun j q => X j i q)) *
                  ps17Sgn ((R.proto seed).eval X) *
                  ∏ i ∈ S, ps17SgnOpt (some (disjPS17 k r (fun j q => X j i q)))| :=
            Finset.sum_congr rfl fun seed _ => by rw [abs_mul, abs_of_nonneg (R.weight_nonneg seed)]
        _ ≤ ∑ seed : Fin R.numSeeds,
              R.weight seed * ((2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card) :=
            Finset.sum_le_sum fun seed _ => mul_le_mul_of_nonneg_left (hseed_bd seed) (R.weight_nonneg seed)
        _ = (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
            rw [← Finset.sum_mul, R.weight_sum, one_mul]
    let pTrunc (z : Fin n_out → Bool) : ℝ :=
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n_out) => S.card ≤ d - 1),
        fourierCoeff pAvg S * SherstovApproxDegreeDualCore.walshChi S z
    let errTail : ℝ :=
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n_out) => d ≤ S.card), |fourierCoeff pAvg S|
    have hpTrunc_mem : pTrunc ∈ polySubmodule n_out (d - 1) :=
      sum_walshChi_mem_polySubmodule (n := n_out) (d := d - 1) (fourierCoeff pAvg)
    have hpTrunc_err (z : Fin n_out → Bool) : |pAvg z - pTrunc z| ≤ errTail := by
      have hexp := fourier_expansion pAvg z
      have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n_out))))
        (p := fun S => S.card ≤ d - 1) (f := fun S => fourierCoeff pAvg S * SherstovApproxDegreeDualCore.walshChi S z)
      have hnot : (Finset.univ.filter fun S : Finset (Fin n_out) => ¬ S.card ≤ d - 1) =
          Finset.univ.filter fun S : Finset (Fin n_out) => d ≤ S.card := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdiff : pAvg z - pTrunc z =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n_out) => d ≤ S.card),
            fourierCoeff pAvg S * SherstovApproxDegreeDualCore.walshChi S z := by
        rw [hexp, ← hpart, hnot]; dsimp only [pTrunc]; ring
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [abs_mul, abs_walshChi, mul_one]
    have hδ_lt : δ < ε + errTail := by
      by_contra hle
      push Not at hle
      refine hdeg ⟨pTrunc, hpTrunc_mem, fun z b hfz => ?_, fun z _ => ?_⟩
      · have h1 := abs_sub_le (bool01 b) (pAvg z) (pTrunc z)
        have h2 := hpAvg_dom z hfz
        have h3 := hpTrunc_err z
        linarith
      · have h1 : |pTrunc z| ≤ |pAvg z| + |pAvg z - pTrunc z| := by
          simpa [sub_eq_add_neg] using abs_sub_le (0 : ℝ) (pAvg z) (pTrunc z)
        have h2 := hpAvg_le z
        have h3 := hpTrunc_err z
        linarith
    let α : ℝ := (Real.exp 1 * (n_out : ℝ) / (d : ℝ)) * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ))
    have hα_nn : 0 ≤ α := by positivity
    have h6_ge : 2 * Real.exp 1 ≤ 6 := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have h2α_le : 2 * α ≤ (6 * (n_out : ℝ) * (binomLe k l : ℝ)) / ((d : ℝ) * Real.sqrt (r : ℝ)) := by
      dsimp only [α]
      rw [show (2 : ℝ) * ((Real.exp 1 * (n_out : ℝ) / (d : ℝ)) * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ))) =
          ((2 * Real.exp 1) * (n_out : ℝ) * (binomLe k l : ℝ)) / ((d : ℝ) * Real.sqrt (r : ℝ)) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6_ge (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (by positivity)
    by_cases hα_big : (1 / 2 : ℝ) ≤ α
    · have h1_le_2α : (1 : ℝ) ≤ 2 * α := by linarith
      have hpow_ge1 : (1 : ℝ) ≤ (2 * α) ^ d := one_le_pow₀ h1_le_2α
      have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R.cost := one_le_pow₀ (by norm_num)
      have hle_rhs : (1 : ℝ) ≤ (2 : ℝ) ^ R.cost *
          ((6 * (n_out : ℝ) * (binomLe k l : ℝ)) / ((d : ℝ) * Real.sqrt (r : ℝ))) ^ d :=
        (hpow_ge1.trans (pow_le_pow_left₀ (by positivity) h2α_le d)).trans
          (le_mul_of_one_le_left (by positivity) h2R_ge1)
      linarith
    · have hα_lt : α < 1 / 2 := lt_of_not_ge hα_big
      have herrTail_bd : errTail ≤ (2 : ℝ) ^ R.cost * α ^ d := by
        have hpart_i : (Finset.univ.filter fun S : Finset (Fin n_out) => d ≤ S.card) =
            (Finset.Icc d n_out).biUnion fun i => (Finset.univ : Finset (Fin n_out)).powersetCard i := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
          exact ⟨fun hs => ⟨S.card, ⟨hs, (Finset.card_le_univ S).trans_eq (Fintype.card_fin n_out)⟩, rfl⟩,
            fun ⟨i, hi, heq⟩ => heq ▸ hi.1⟩
        have hdisj_i : ((Finset.Icc d n_out : Finset Nat) : Set Nat).PairwiseDisjoint
            (fun i => (Finset.univ : Finset (Fin n_out)).powersetCard i) := fun _ _ _ _ hne =>
          Finset.disjoint_left.mpr fun S h1 h2 =>
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
        have hsum_le1 : errTail ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n_out) => d ≤ S.card),
            (1 / 2 : ℝ) ^ 1 * (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hd (Finset.mem_filter.mp hS).2)
          simpa using hcoeff_bd S hSne
        rw [hpart_i, Finset.sum_biUnion hdisj_i] at hsum_le1
        have hi_le (i : Nat) (hi : i ∈ Finset.Icc d n_out) :
            (∑ S ∈ (Finset.univ : Finset (Fin n_out)).powersetCard i,
              (1 / 2 : ℝ) ^ 1 * (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card) ≤
              ((1 / 2 : ℝ) * (2 : ℝ) ^ R.cost) * α ^ i := by
          have hid : d ≤ i := (Finset.mem_Icc.mp hi).1
          have hin : i ≤ n_out := (Finset.mem_Icc.mp hi).2
          have hi_pos : 1 ≤ i := le_trans hd hid
          have hconst : (∑ S ∈ (Finset.univ : Finset (Fin n_out)).powersetCard i,
                (1 / 2 : ℝ) ^ 1 * (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card) =
              ((1 / 2 : ℝ) * (2 : ℝ) ^ R.cost) *
                ((n_out.choose i : ℝ) * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ i) := by
            have hcon : (∑ S ∈ (Finset.univ : Finset (Fin n_out)).powersetCard i,
                  (1 / 2 : ℝ) ^ 1 * (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ S.card) =
                ∑ _S ∈ (Finset.univ : Finset (Fin n_out)).powersetCard i,
                  (1 / 2 : ℝ) ^ 1 * (2 : ℝ) ^ R.cost * ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ i :=
              Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
            rw [hcon, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
          rw [hconst]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hch_le : (n_out.choose i : ℝ) ≤ (Real.exp 1 * (n_out : ℝ) / (d : ℝ)) ^ i := by
            have h1 : (n_out.choose i : ℝ) ≤ (binomLe n_out i : ℝ) := by
              exact_mod_cast Finset.single_le_sum (f := fun j => n_out.choose j)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
            have h2 := binomLe_le_exp_mul_div_pow hi_pos hin
            have h3 : Real.exp 1 * (n_out : ℝ) / (i : ℝ) ≤ Real.exp 1 * (n_out : ℝ) / (d : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hd) (by exact_mod_cast hid)
            exact (h1.trans h2).trans (pow_le_pow_left₀ (by positivity) h3 i)
          rw [show α ^ i = (Real.exp 1 * (n_out : ℝ) / (d : ℝ)) ^ i *
              ((binomLe k l : ℝ) / Real.sqrt (r : ℝ)) ^ i from mul_pow _ _ _]
          exact mul_le_mul_of_nonneg_right hch_le (by positivity)
        have hsum_le2 : errTail ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ R.cost) * ∑ i ∈ Finset.Icc d n_out, α ^ i := by
          rw [Finset.mul_sum]
          exact hsum_le1.trans (Finset.sum_le_sum hi_le)
        have hgeo : (∑ i ∈ Finset.Icc d n_out, α ^ i) ≤ 2 * α ^ d := by
          by_cases hdn : n_out < d
          · have he : Finset.Icc d n_out = ∅ := Finset.Icc_eq_empty_of_lt hdn
            rw [he, Finset.sum_empty]; positivity
          · have hdn_le : d ≤ n_out := Nat.le_of_not_lt hdn
            have hbij : (∑ i ∈ Finset.Icc d n_out, α ^ i) =
                ∑ t ∈ Finset.range (n_out + 1 - d), α ^ (d + t) := by
              symm
              refine Finset.sum_bij (fun t _ => d + t)
                (fun t ht => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun i hi => ⟨i - d, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
                  by have := Finset.mem_Icc.mp hi; omega⟩)
                fun _ _ => rfl
            rw [hbij]
            have hle_half : (∑ t ∈ Finset.range (n_out + 1 - d), α ^ (d + t)) ≤
                α ^ d * ∑ t ∈ Finset.range (n_out + 1 - d), (1 / 2 : ℝ) ^ t := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun t _ => ?_
              rw [pow_add]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_nn (le_of_lt hα_lt) t) (by positivity)
            exact hle_half.trans ((mul_le_mul_of_nonneg_left (le_of_lt (sum_half_pow_lt_two _))
              (by positivity)).trans_eq (by ring))
        exact hsum_le2.trans ((mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (by ring))
      have hα_rhs : (2 : ℝ) ^ R.cost * α ^ d ≤ (2 : ℝ) ^ R.cost *
          ((6 * (n_out : ℝ) * (binomLe k l : ℝ)) / ((d : ℝ) * Real.sqrt (r : ℝ))) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_nn
          (h2α_le.trans' (by linarith : α ≤ 2 * α)) d) (by positivity)
      linarith

private theorem pow_two_ge_48_mul_add_one (m : Nat) (hm : 16 ≤ m) :
    48 * (m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      calc 48 * (k + 1 + 1) = 48 * (k + 1) + 48 := by ring
        _ ≤ 48 * (k + 1) + 48 * (k + 1) := by omega
        _ = 2 * (48 * (k + 1)) := by ring
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem logb_three_mul_le_div_16 {y : ℝ} (hy : 256 ≤ y) :
    Real.logb 2 (3 * y) ≤ y / 16 := by
  have hy_pos : 0 < y := by linarith
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
  let t : ℝ := y / 16
  let m : Nat := Nat.floor t
  have ht16 : 16 ≤ t := by dsimp only [t]; linarith
  have hm16 : 16 ≤ m := Nat.le_floor ht16
  have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hmt : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
  have h48 : 48 * t ≤ (2 : ℝ) ^ m := by
    have h1 : 48 * t ≤ 48 * ((m : ℝ) + 1) := by linarith
    have h2 : (48 : ℝ) * ((m : ℝ) + 1) ≤ ((2 ^ m : Nat) : ℝ) := by
      exact_mod_cast pow_two_ge_48_mul_add_one m hm16
    push_cast at h2
    exact h1.trans h2
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmt
  exact (by dsimp only [t]; linarith : 3 * y = 48 * t) ▸ h48.trans hpow

private def pullBlockProto {m r n k : Nat} (_hmr : m * r ≤ n) (hr : 0 < r) :
    NOFProtocol k (fun _ => Fin n → Bool) Bool →
      NOFProtocol k (fun _ => Fin m → Fin r → Bool) Bool
  | .leaf a => .leaf a
  | .speak j g l_p r_p => .speak j (fun w => g (fun q hq row =>
      if h : row.val < m * r then
        w q hq ⟨row.val / r, (Nat.div_lt_iff_lt_mul hr).mpr h⟩
          ⟨row.val % r, Nat.mod_lt _ hr⟩
      else false)) (pullBlockProto _hmr hr l_p) (pullBlockProto _hmr hr r_p)

private theorem pullBlockProto_cost {m r n k : Nat} (hmr : m * r ≤ n) (hr : 0 < r)
    (π : NOFProtocol k (fun _ => Fin n → Bool) Bool) :
    (pullBlockProto hmr hr π).cost = π.cost := by
  induction π with
  | leaf _ => rfl
  | speak _ _ _ _ ihl ihr => dsimp only [pullBlockProto, NOFProtocol.cost]; rw [ihl, ihr]

private theorem pullBlockProto_eval {m r n k : Nat} (hmr : m * r ≤ n) (hr : 0 < r)
    (X : NOFDomain k (fun _ => Fin m → Fin r → Bool)) :
    ∀ π : NOFProtocol k (fun _ => Fin n → Bool) Bool,
      (pullBlockProto hmr hr π).eval X =
        π.eval (fun j row => if h : row.val < m * r then
          X j ⟨row.val / r, (Nat.div_lt_iff_lt_mul hr).mpr h⟩ ⟨row.val % r, Nat.mod_lt _ hr⟩
        else false)
  | .leaf _ => rfl
  | .speak j g l_p r_p => by
      dsimp only [pullBlockProto, NOFProtocol.eval]
      by_cases hc : (g fun q (_ : q ≠ j) row => if h : row.val < m * r then
          X q ⟨row.val / r, (Nat.div_lt_iff_lt_mul hr).mpr h⟩ ⟨row.val % r, Nat.mod_lt _ hr⟩ else false) = true
      · simp only [hc]
        exact pullBlockProto_eval hmr hr X r_p
      · simp only [hc]
        exact pullBlockProto_eval hmr hr X l_p

/-- **Theorem 4.6 (Polynomial Lower Bound, Eq. `(4.19)` & `[PS17-E1]`):**
For any `n ≥ 2` and `k ≥ 1`, every public-coin randomized `k`-party NOF protocol computing
`UDISJ_{n,k}` with pointwise error `≤ 1 / 3` satisfies `1 ≤ R.cost` and
`(n : ℝ) ≤ (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * (binomLe k (min R.cost k) : ℝ) ^ 2`. -/
theorem ps17_udisj_rand_nof_lb_poly {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X b, udisjPS17 k n X = some b → randErrProbPartial R (udisjPS17 k n) X ≤ 1 / 3) :
    1 ≤ R.cost ∧
      (n : ℝ) ≤ (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * (binomLe k (min R.cost k) : ℝ) ^ 2 := by
  let X0 : NOFDomain k (fun _ => Fin n → Bool) := fun _ _ => false
  let X1 : NOFDomain k (fun _ => Fin n → Bool) := fun _ r => if r.val = 0 then true else false
  have hx0 : udisjPS17 k n X0 = some true := by
    have hall : allOnesRows k n X0 = ∅ := by
      ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; exact fun h => Bool.false_ne_true (h ⟨0, hk⟩)
    have hd : disjPS17 k n X0 = true := (disjPS17_eq_true_iff k n X0).mpr hall
    simp [udisjPS17, hall, hd]
  have hx1 : udisjPS17 k n X1 = some false := by
    have hall : allOnesRows k n X1 = {⟨0, by omega⟩} := by
      ext r
      simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, X1]
      exact ⟨fun h => by simpa using h ⟨0, hk⟩, fun hr _ => by simp [hr]⟩
    have hd : disjPS17 k n X1 = false := (disjPS17_eq_false_iff k n X1).mpr ⟨⟨0, by omega⟩, by simp [hall]⟩
    simp [udisjPS17, hall, hd]
  have hR_pos : 1 ≤ R.cost := randNOF_pos_cost_of_two_values (udisjPS17 k n) hx1 hx0
    (by norm_num : 2 * (1 / 3 : ℝ) < 1) R herr
  refine ⟨hR_pos, ?_⟩
  let l : Nat := min R.cost k
  let B : ℝ := (binomLe k l : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast binomLe_pos k l
  have hR1 : (1 : ℝ) ≤ (R.cost : ℝ) := by exact_mod_cast hR_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hthresh : Real.sqrt (n : ℝ) ≤ 2628 * B
  · have hnsq : (n : ℝ) ≤ (2628 * B) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hthresh 2
      rwa [Real.sq_sqrt hn_pos.le] at h
    have h2628 : (2628 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 := by
      have h1 : (2628 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 34 := by norm_num
      have h2 : (1 : ℝ) ≤ (R.cost : ℝ) ^ 4 := one_le_pow₀ hR1
      nlinarith
    calc (n : ℝ) ≤ (2628 : ℝ) ^ 2 * B ^ 2 := by linarith [show (2628 * B) ^ 2 = (2628 : ℝ) ^ 2 * B ^ 2 by ring]
      _ ≤ ((2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4) * B ^ 2 :=
          mul_le_mul_of_nonneg_right h2628 (sq_nonneg _)
      _ = (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * B ^ 2 := by ring
  · have hthresh_gt : 2628 * B < Real.sqrt (n : ℝ) := lt_of_not_ge hthresh
    let r : Nat := Nat.ceil ((72 : ℝ) * Real.sqrt (n : ℝ) * B)
    have hr_pos : 1 ≤ r := by
      exact Nat.ceil_pos.mpr (by positivity)
    have hr_lt : (r : ℝ) < 73 * Real.sqrt (n : ℝ) * B := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (72 : ℝ) * Real.sqrt (n : ℝ) * B)
      have hge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * B := one_le_mul_of_one_le_of_one_le hsqn_ge1 hB1
      linarith
    have h36r_le_n : 36 * r ≤ n := by
      have hreal : 36 * (r : ℝ) < (n : ℝ) := by
        calc 36 * (r : ℝ) < 36 * (73 * Real.sqrt (n : ℝ) * B) := by linarith
          _ = Real.sqrt (n : ℝ) * (2628 * B) := by ring
          _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_lt_mul_of_pos_left hthresh_gt (Real.sqrt_pos.mpr hn_pos)
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      exact_mod_cast hreal.le
    let m : Nat := n / r
    have hm36 : 36 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr h36r_le_n
    have hm_pos : 1 ≤ m := by omega
    have hmr_le : m * r ≤ n := Nat.div_mul_le_self n r
    have hn_lt_2mr : n ≤ 2 * m * r := by
      have hlt : n < (m + 1) * r := by
        dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega : 0 < r)
      have hle : (m + 1) * r ≤ 2 * m * r := Nat.mul_le_mul_right r (by omega : m + 1 ≤ 2 * m)
      omega
    let d : Nat := Nat.ceil (Real.sqrt (m : ℝ) / 6)
    have hd_ge : Real.sqrt (m : ℝ) / 6 ≤ (d : ℝ) := Nat.le_ceil _
    have hd_pos : 1 ≤ d := by
      refine Nat.ceil_pos.mpr ?_
      exact div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hm_pos)) (by norm_num)
    have hdeg_not : ¬ HasPartialApproxDegLe (andTildeBool m) (5 / 12 : ℝ) (d - 1) := by
      intro hdeg
      have hns := ps17_partial_and_univariate_deg_lb hm_pos (by norm_num) (by norm_num) hdeg
      have hd_lt : ((d - 1 : Nat) : ℝ) < Real.sqrt (m : ℝ) / 6 := by
        have h1 : (d : ℝ) < Real.sqrt (m : ℝ) / 6 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hd_cast : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by zify [hd_pos]
        linarith
      have hsq_lt : ((d - 1 : Nat) : ℝ) ^ 2 < (m : ℝ) / 36 := by
        have h1 := pow_lt_pow_left₀ hd_lt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
        rw [div_pow, Real.sq_sqrt (by exact_mod_cast (Nat.zero_le m))] at h1
        linarith
      linarith
    let embed : NOFDomain k (fun _ => Fin m → Fin r → Bool) → NOFDomain k (fun _ => Fin n → Bool) :=
      fun X j row => if h : row.val < m * r then
        X j ⟨row.val / r, (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr h⟩
          ⟨row.val % r, Nat.mod_lt _ (by omega : 0 < r)⟩
      else false
    let R' : RandNOFProtocol k (fun _ => Fin m → Fin r → Bool) Bool :=
      { numSeeds := R.numSeeds, numSeeds_pos := R.numSeeds_pos, weight := R.weight,
        weight_nonneg := R.weight_nonneg, weight_sum := R.weight_sum,
        proto seed := pullBlockProto hmr_le hr_pos (R.proto seed)
        cost := R.cost
        cost_le seed := (pullBlockProto_cost hmr_le hr_pos _).le.trans (R.cost_le seed) }
    have hR'_eval (seed : Fin R.numSeeds) (X : NOFDomain k (fun _ => Fin m → Fin r → Bool)) :
        (R'.proto seed).eval X = (R.proto seed).eval (embed X) :=
      pullBlockProto_eval hmr_le hr_pos X (R.proto seed)
    have hcomp_udisj (X : NOFDomain k (fun _ => Fin m → Fin r → Bool)) {b : Bool}
        (hX : composedPartialFun (andTildeBool m) X = some b) :
        udisjPS17 k n (embed X) = some b := by
      dsimp only [composedPartialFun] at hX
      split_ifs at hX with hs
      · let z : Fin m → Bool := fun i => (udisjPS17 k r (fun j q => X j i q)).get (hs i)
        have hzu (i : Fin m) : udisjPS17 k r (fun j q => X j i q) = some (z i) := by
          dsimp only [z]; simp
        have hrow_card (i : Fin m) : (allOnesRows k r (fun j q => X j i q)).card ≤ 1 ∧
            (z i = true ↔ allOnesRows k r (fun j q => X j i q) = ∅) := by
          have hzi := hzu i
          dsimp only [udisjPS17] at hzi
          split_ifs at hzi with hc
          · simp only [Option.some.injEq] at hzi
            exact ⟨hc, by rw [← hzi]; exact disjPS17_eq_true_iff k r _⟩

        let rowMap : (i : Fin m) × Fin r → Fin n := fun p => ⟨p.1.val * r + p.2.val, by
          have hi := p.1.isLt; have hq := p.2.isLt; nlinarith⟩
        have hmap_eq : allOnesRows k n (embed X) =
            (Finset.univ.filter fun p : (i : Fin m) × Fin r =>
              p.2 ∈ allOnesRows k r (fun j q => X j p.1 q)).map
                ⟨rowMap, fun p₁ p₂ heq => by
                  have hv : p₁.1.val * r + p₁.2.val = p₂.1.val * r + p₂.2.val := congrArg Fin.val heq
                  have h1 : p₁.2.val < r := p₁.2.isLt
                  have h2 : p₂.2.val < r := p₂.2.isLt
                  have hi : p₁.1.val = p₂.1.val := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
                  exact Sigma.ext (Fin.ext hi) (heq_of_eq (Fin.ext (by nlinarith)))⟩ := by
          ext row
          simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hall
            have hmr : row.val < m * r := by
              by_contra hge
              have := hall ⟨0, hk⟩
              simp [embed, hge] at this
            have hq_eq : (row.val / r) * r + row.val % r = row.val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod row.val r
            refine ⟨⟨⟨row.val / r, (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hmr⟩,
              ⟨row.val % r, Nat.mod_lt _ (by omega : 0 < r)⟩⟩, fun j => ?_, Fin.ext hq_eq⟩
            have hj := hall j
            simpa [embed, hmr] using hj
          · rintro ⟨⟨i, q⟩, hq, rfl⟩ j
            have hlt : i.val * r + q.val < m * r := by have := i.isLt; have := q.isLt; nlinarith
            have hdiv : (i.val * r + q.val) / r = i.val := by
              rw [Nat.mul_comm i.val r, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt q.isLt, add_zero]
            have hmod : (i.val * r + q.val) % r = q.val := by
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt q.isLt]
            have hq' := hq j
            change (if h : i.val * r + q.val < m * r then
              X j ⟨(i.val * r + q.val) / r, (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr h⟩
                ⟨(i.val * r + q.val) % r, Nat.mod_lt _ (by omega : 0 < r)⟩ else false) = true
            rw [dite_t hlt]
            have hi_eq : (⟨(i.val * r + q.val) / r, (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hlt⟩ :
                Fin m) = i := Fin.ext hdiv
            have hq_eq' : (⟨(i.val * r + q.val) % r, Nat.mod_lt _ (by omega : 0 < r)⟩ : Fin r) = q :=
              Fin.ext hmod
            rw [hi_eq, hq_eq']; exact hq'
        have htotal : (allOnesRows k n (embed X)).card =
            (Finset.univ.filter fun i : Fin m => z i = false).card := by
          rw [hmap_eq, Finset.card_map]
          have hfib : (Finset.univ.filter fun p : (i : Fin m) × Fin r =>
              p.2 ∈ allOnesRows k r (fun j q => X j p.1 q)) =
              (Finset.univ.filter fun i : Fin m => z i = false).sigma fun i =>
                allOnesRows k r (fun j q => X j i q) := by
            ext ⟨i, q⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma]
            constructor
            · intro hq
              have hne : allOnesRows k r (fun j q => X j i q) ≠ ∅ :=
                Finset.nonempty_iff_ne_empty.mp ⟨q, hq⟩
              have hnz : z i ≠ true := fun ht => hne ((hrow_card i).2.mp ht)
              exact ⟨Bool.eq_false_iff.mpr hnz, hq⟩
            · rintro ⟨_, hq⟩; exact hq
          rw [hfib, Finset.card_sigma]
          have hcard_one : ∀ i ∈ Finset.univ.filter (fun i : Fin m => z i = false),
              (allOnesRows k r (fun j q => X j i q)).card = 1 := fun i hi => by
            have hzf := (Finset.mem_filter.mp hi).2
            have hne : allOnesRows k r (fun j q => X j i q) ≠ ∅ := fun hemp => by
              have := (hrow_card i).2.mpr hemp; rw [hzf] at this; cases this
            have hge1 : 1 ≤ (allOnesRows k r (fun j q => X j i q)).card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
            have hle1 := (hrow_card i).1
            omega
          rw [Finset.sum_congr rfl hcard_one, Finset.sum_const, smul_eq_mul, mul_one]
        have hcomp_wt : ps17Weight z + (Finset.univ.filter fun i : Fin m => z i = false).card = m := by
          dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
          have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun i => z i = true)
          have heq : (Finset.univ.filter fun i : Fin m => ¬ z i = true) =
              Finset.univ.filter fun i : Fin m => z i = false := by
            ext i; simp [Bool.not_eq_true]
          rw [heq, Finset.card_univ, Fintype.card_fin] at hc; exact hc
        dsimp only [andTildeBool] at hX
        split_ifs at hX with hwt
        · simp only [Option.some.injEq] at hX
          rw [← hX]
          change m - 1 ≤ ps17Weight z at hwt
          have hne_le1 : (Finset.univ.filter fun i : Fin m => z i = false).card ≤ 1 := by omega
          have hcard_le1 : (allOnesRows k n (embed X)).card ≤ 1 := by omega
          have hdisj_iff : (decide (∀ i : Fin m, z i = true) = true) ↔
              (disjPS17 k n (embed X) = true) := by
            rw [decide_eq_true_eq, disjPS17_eq_true_iff, ← Finset.card_eq_zero, htotal, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            simp [Bool.not_eq_false]
          dsimp only [udisjPS17]
          rw [ite_t hcard_le1]
          exact congrArg some (Bool.eq_iff_iff.mpr hdisj_iff).symm
    have herr' (X : _) {b : Bool} (hX : composedPartialFun (andTildeBool m) X = some b) :
        randErrProbPartial R' (composedPartialFun (andTildeBool m)) X ≤ 1 / 3 := by
      have hdom := hcomp_udisj X hX
      have herr_orig := herr (embed X) b hdom
      dsimp only [randErrProbPartial] at herr_orig ⊢
      rw [hdom] at herr_orig
      rw [hX]
      simpa only [hR'_eval] using herr_orig
    have hcomp_lb := ps17_composed_udisj_lb hm_pos hr_pos hk hd_pos (andTildeBool m)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 5 / 12) hdeg_not R' herr'
    have hbase_le : (6 * (m : ℝ) * B) / ((d : ℝ) * Real.sqrt (r : ℝ)) ≤ 1 / 2 := by
      have hm_le : (m : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hr_pos)]; exact_mod_cast hmr_le
      have hsq_m_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) / Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_div hn_pos.le]; exact Real.sqrt_le_sqrt hm_le
      have hr72 : (72 : ℝ) * Real.sqrt (n : ℝ) * B ≤ (r : ℝ) := Nat.le_ceil _
      calc (6 * (m : ℝ) * B) / ((d : ℝ) * Real.sqrt (r : ℝ))
          ≤ (6 * (m : ℝ) * B) / ((Real.sqrt (m : ℝ) / 6) * Real.sqrt (r : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hd_ge (Real.sqrt_nonneg _))
        _ = (36 * Real.sqrt (m : ℝ) * B) / Real.sqrt (r : ℝ) := by
            have hsqm : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hm_pos))
            have hsqr : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hr_pos))
            field_simp [hsqm, hsqr]; rw [Real.sq_sqrt (by exact_mod_cast (Nat.zero_le m))]; ring
        _ ≤ (36 * (Real.sqrt (n : ℝ) / Real.sqrt (r : ℝ)) * B) / Real.sqrt (r : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_m_le (by norm_num)) (by positivity)) (Real.sqrt_nonneg _)
        _ = (36 * Real.sqrt (n : ℝ) * B) / (r : ℝ) := by
            have hsqr : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hr_pos))
            field_simp [hsqr]; rw [Real.sq_sqrt (by exact_mod_cast (Nat.zero_le r))]
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (by exact_mod_cast hr_pos)]; linarith
    have h12_le : (1 / 12 : ℝ) ≤ (2 : ℝ) ^ R'.cost * (1 / 2 : ℝ) ^ d := by
      have hsub : (5 / 12 : ℝ) - 1 / 3 = 1 / 12 := by norm_num
      have hpow_le := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (6 * (m : ℝ) * B) /
        ((d : ℝ) * Real.sqrt (r : ℝ))) hbase_le d
      have heqR : R'.cost = R.cost := rfl
      have heqB : (binomLe k (min R'.cost k) : ℝ) = B := rfl
      rw [heqR, heqB] at hcomp_lb
      exact hsub ▸ hcomp_lb.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hd_lt_R4 : d < R.cost + 4 := by
      by_contra hge
      have hpow : (2 : ℝ) ^ (R.cost + 4) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
      have hinv : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (R.cost + 4) := by
        simp only [one_div, inv_pow]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
      have hbad : (2 : ℝ) ^ R.cost * (1 / 2 : ℝ) ^ d ≤ (1 / 16 : ℝ) := by
        refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
        rw [one_div, inv_pow, pow_add]
        have hne : (2 : ℝ) ^ R.cost ≠ 0 := by positivity
        field_simp [hne]; norm_num
      linarith
    have hd_le_4R : (d : ℝ) ≤ 4 * (R.cost : ℝ) := by
      have : d ≤ 4 * R.cost := by omega
      exact_mod_cast this
    have hm_le_R2 : (m : ℝ) ≤ 576 * (R.cost : ℝ) ^ 2 := by
      have h1 : Real.sqrt (m : ℝ) ≤ 24 * (R.cost : ℝ) := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by exact_mod_cast (Nat.zero_le m))] at h2
      linarith
    have hn_le_2mr : (n : ℝ) ≤ 2 * (m : ℝ) * (r : ℝ) := by exact_mod_cast hn_lt_2mr
    have hsqn_lt : Real.sqrt (n : ℝ) ≤ 84096 * (R.cost : ℝ) ^ 2 * B := by
      have hn_le_prod : (n : ℝ) ≤ Real.sqrt (n : ℝ) * (84096 * (R.cost : ℝ) ^ 2 * B) := by
        calc (n : ℝ) ≤ 2 * (m : ℝ) * (r : ℝ) := hn_le_2mr
          _ ≤ 2 * (576 * (R.cost : ℝ) ^ 2) * (73 * Real.sqrt (n : ℝ) * B) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_le_R2 (by norm_num)) hr_lt.le
                (by exact_mod_cast (Nat.zero_le r)) (by positivity)
          _ = Real.sqrt (n : ℝ) * (84096 * (R.cost : ℝ) ^ 2 * B) := by ring
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
      conv_lhs at hn_le_prod => rw [hn_eq]
      exact le_of_mul_le_mul_left hn_le_prod hsq_pos
    have hnsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqn_lt 2
    rw [Real.sq_sqrt hn_pos.le] at hnsq
    have h84096 : (84096 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 34 := by norm_num
    calc (n : ℝ) ≤ (84096 : ℝ) ^ 2 * ((R.cost : ℝ) ^ 4 * B ^ 2) := by
          refine hnsq.trans_eq ?_; ring
      _ ≤ (2 : ℝ) ^ 34 * ((R.cost : ℝ) ^ 4 * B ^ 2) :=
          mul_le_mul_of_nonneg_right h84096 (by positivity)
      _ = (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * B ^ 2 := by ring

/-- **Theorem 4.6 (Beyond-`log n` Tight Lower Bound on `UDISJ_{n,k}`, Eq. `(4.20)`):**
For every `n ≥ 2` and `k ≥ log_2 n`, any public-coin randomized NOF protocol computing
`UDISJ_{n,k}` with pointwise error `≤ 1 / 3` satisfies `1 ≤ R.cost` and
`(1 / 512 : ℝ) * (⌈log_2 n / log_2(1 + k / log_2 n)⌉ + 1) ≤ R.cost`. -/
theorem ps17_udisj_rand_nof_lb {n k : Nat} (hn : 2 ≤ n)
    (hk : Real.logb 2 (n : ℝ) ≤ (k : ℝ))
    (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X b, udisjPS17 k n X = some b → randErrProbPartial R (udisjPS17 k n) X ≤ 1 / 3) :
    1 ≤ R.cost ∧
      (1 / 512 : ℝ) * (Nat.ceil (Real.logb 2 (n : ℝ) /
        Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) ≤ (R.cost : ℝ) := by
  let M0 : ℝ := Real.logb 2 (n : ℝ)
  have hM0_ge1 : 1 ≤ M0 := by
    dsimp only [M0]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by norm_num) hM0_ge1
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := hM0_ge1.trans hk
    exact_mod_cast this
  obtain ⟨hR_pos, hpoly⟩ := ps17_udisj_rand_nof_lb_poly hn hk1 R herr
  refine ⟨hR_pos, ?_⟩
  have hlog_ge1 : 1 ≤ Real.logb 2 (1 + (k : ℝ) / M0) := by
    have hkm : 1 ≤ (k : ℝ) / M0 := (one_le_div hM0_pos).mpr hk
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (1 + (k : ℝ) / M0) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  let L0 : ℝ := M0 / Real.logb 2 (1 + (k : ℝ) / M0)
  have hL0_le_M0 : L0 ≤ M0 := div_le_self hM0_pos.le hlog_ge1
  have hL0_nn : 0 ≤ L0 := div_nonneg hM0_pos.le (by linarith)
  by_cases hRk : k < R.cost
  · have hceil_le_k : Nat.ceil L0 ≤ k := Nat.ceil_le.mpr (hL0_le_M0.trans hk)
    have h1 : ((Nat.ceil L0 : ℝ) + 1) ≤ (R.cost : ℝ) := by
      have : Nat.ceil L0 + 1 ≤ R.cost := by omega
      exact_mod_cast this
    have h2 : (1 / 512 : ℝ) * ((Nat.ceil L0 : ℝ) + 1) ≤ (Nat.ceil L0 : ℝ) + 1 := by
      have : 0 ≤ (Nat.ceil L0 : ℝ) + 1 := by positivity
      linarith
    exact h2.trans h1
  · have hRk_le : R.cost ≤ k := Nat.le_of_not_lt hRk
    have hmin : min R.cost k = R.cost := Nat.min_eq_left hRk_le
    rw [hmin] at hpoly
    have hL0_le_256R : L0 ≤ 256 * (R.cost : ℝ) := by
      by_contra hlt
      have h256R_lt : 256 * (R.cost : ℝ) < L0 := lt_of_not_ge hlt
      have hR_pos_r : (0 : ℝ) < (R.cost : ℝ) := by exact_mod_cast hR_pos
      have hbin_le := binomLe_le_three_mul_div_pow hR_pos hRk_le
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 *
          (3 * (k : ℝ) / (R.cost : ℝ)) ^ (2 * R.cost) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hbin_le 2
        rw [← pow_mul, Nat.mul_comm R.cost 2] at hsq
        exact hpoly.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have hn_log : M0 ≤ 34 + 4 * Real.logb 2 (R.cost : ℝ) +
          (2 * (R.cost : ℝ)) * Real.logb 2 (3 * (k : ℝ) / (R.cost : ℝ)) := by
        have hpos_r : 0 < (2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 * (3 * (k : ℝ) / (R.cost : ℝ)) ^ (2 * R.cost) := by
          positivity
        have hl1 : M0 ≤ Real.logb 2 ((2 : ℝ) ^ 34 * (R.cost : ℝ) ^ 4 *
            (3 * (k : ℝ) / (R.cost : ℝ)) ^ (2 * R.cost)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_le
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hl1
        push_cast at hl1
        linarith
      have hlogR_le : Real.logb 2 (R.cost : ℝ) ≤ (R.cost : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hR_pos_r]
        have hnat : R.cost ≤ 2 ^ R.cost := Nat.lt_two_pow_self.le
        have : (R.cost : ℝ) ≤ (2 : ℝ) ^ R.cost := by exact_mod_cast hnat
        simpa [Real.rpow_natCast] using this
      let y : ℝ := M0 / (R.cost : ℝ)
      let x : ℝ := (k : ℝ) / M0
      have hx1 : 1 ≤ x := (one_le_div hM0_pos).mpr hk
      have hy256 : 256 ≤ y := by
        have : 256 ≤ L0 / (R.cost : ℝ) := (le_div_iff₀ hR_pos_r).mpr h256R_lt.le
        have : L0 / (R.cost : ℝ) ≤ y := div_le_div_of_nonneg_right hL0_le_M0 hR_pos_r.le
        linarith
      have hM0_ge256 : 256 ≤ M0 := by
        have : (1 : ℝ) ≤ (R.cost : ℝ) := by exact_mod_cast hR_pos
        linarith [hL0_le_M0, h256R_lt]
      have h3kR_eq : 3 * (k : ℝ) / (R.cost : ℝ) = (3 * y) * x := by
        dsimp only [y, x]
        field_simp [ne_of_gt hM0_pos, ne_of_gt hR_pos_r]
      have h3kR_le : 3 * (k : ℝ) / (R.cost : ℝ) ≤ (3 * y) * (1 + x) := by
        rw [h3kR_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hlog_split : Real.logb 2 (3 * (k : ℝ) / (R.cost : ℝ)) ≤
          Real.logb 2 (3 * y) + Real.logb 2 (1 + x) := by
        have h1 : Real.logb 2 (3 * (k : ℝ) / (R.cost : ℝ)) ≤ Real.logb 2 ((3 * y) * (1 + x)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h3kR_le
        rwa [Real.logb_mul (by positivity) (by positivity)] at h1
      have hterm1 : (2 * (R.cost : ℝ)) * Real.logb 2 (3 * y) ≤ (1 / 8 : ℝ) * M0 := by
        have hlb := logb_three_mul_le_div_16 hy256
        have h2 := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ 2 * (R.cost : ℝ))
        refine h2.trans_eq ?_
        dsimp only [y]
        field_simp [ne_of_gt hR_pos_r]
        ring
      have hterm2 : (2 * (R.cost : ℝ)) * Real.logb 2 (1 + x) < (1 / 128 : ℝ) * M0 := by
        have hlog1x_pos : 0 < Real.logb 2 (1 + x) := hlog_ge1.trans_lt' (by norm_num)
        have hR_lt_L0 : 256 * (R.cost : ℝ) * Real.logb 2 (1 + x) < M0 := by
          have := mul_lt_mul_of_pos_right h256R_lt hlog1x_pos
          dsimp only [L0, x] at this
          rwa [div_mul_cancel₀ _ (ne_of_gt hlog1x_pos)] at this
        linarith
      have hR_lt_M0 : 256 * (R.cost : ℝ) < M0 := h256R_lt.trans_le hL0_le_M0
      have hmain : M0 ≤ 34 + 4 * (R.cost : ℝ) +
          (2 * (R.cost : ℝ)) * (Real.logb 2 (3 * y) + Real.logb 2 (1 + x)) := by
        calc M0 ≤ 34 + 4 * Real.logb 2 (R.cost : ℝ) +
              (2 * (R.cost : ℝ)) * Real.logb 2 (3 * (k : ℝ) / (R.cost : ℝ)) := hn_log
          _ ≤ 34 + 4 * (R.cost : ℝ) +
              (2 * (R.cost : ℝ)) * (Real.logb 2 (3 * y) + Real.logb 2 (1 + x)) :=
              add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogR_le (by norm_num)))
                (mul_le_mul_of_nonneg_left hlog_split (by positivity))
      linarith
    have hR1 : (1 : ℝ) ≤ (R.cost : ℝ) := by exact_mod_cast hR_pos
    have hceil_lt : (Nat.ceil L0 : ℝ) + 1 < L0 + 2 := by
      have := Nat.ceil_lt_add_one hL0_nn
      linarith
    linarith

/-- **Theorem 4.6 (`DISJ_{n,k}` Form, `ps17_disj_rand_nof_lb`):**
For every `n ≥ 2` and `k ≥ log_2 n`, any public-coin randomized NOF protocol computing total
`DISJ_{n,k}` with pointwise error `≤ 1 / 3` satisfies `1 ≤ R.cost` and
`(1 / 512 : ℝ) * (⌈log_2 n / log_2(1 + k / log_2 n)⌉ + 1) ≤ R.cost`. -/
theorem ps17_disj_rand_nof_lb {n k : Nat} (hn : 2 ≤ n)
    (hk : Real.logb 2 (n : ℝ) ≤ (k : ℝ))
    (R : RandNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (herr : ∀ X : NOFDomain k (fun _ => Fin n → Bool), R.errProb (disjPS17 k n) X ≤ 1 / 3) :
    1 ≤ R.cost ∧
      (1 / 512 : ℝ) * (Nat.ceil (Real.logb 2 (n : ℝ) /
        Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) ≤ (R.cost : ℝ) :=
  ps17_udisj_rand_nof_lb hn hk R fun X b hX => by
    dsimp only [udisjPS17] at hX
    split_ifs at hX with hc
    · simp only [Option.some.injEq] at hX
      dsimp only [randErrProbPartial, udisjPS17]
      rw [ite_t hc]
      exact herr X

private def simMaskPull {k n : Nat} (A : Fin n → Bool)
    (S0 : SimNOFProtocol k (fun _ => Fin n → Bool) Bool) :
    SimNOFProtocol k (fun _ => Fin n → Bool) Bool where
  msgLen := S0.msgLen
  msg j w := S0.msg j fun r hr row => if A row then w r hr row else false
  combine v := !S0.combine v

private theorem simMaskPull_eval {k n : Nat} (A : Fin n → Bool)
    (S0 : SimNOFProtocol k (fun _ => Fin n → Bool) Bool)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    (simMaskPull A S0).eval X = !S0.eval (fun j row => if A row then X j row else false) :=
  rfl

private noncomputable def simDisjSingleRound {k n : Nat}
    (Sgip : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool) :
    SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool :=
  let e := (Fintype.equivFin ((Fin n → Bool) × Fin Sgip.numSeeds)).symm
  { numSeeds := Fintype.card ((Fin n → Bool) × Fin Sgip.numSeeds)
    numSeeds_pos := Fintype.card_pos_iff.mpr ⟨(fun _ => false, ⟨0, Sgip.numSeeds_pos⟩)⟩
    weight idx := (((2 ^ n : Nat) : ℝ)⁻¹) * Sgip.weight (e idx).2
    weight_nonneg idx := mul_nonneg (by positivity) (Sgip.weight_nonneg _)
    weight_sum := by
      rw [Fintype.sum_equiv e _ (fun p => (((2 ^ n : Nat) : ℝ)⁻¹) * Sgip.weight p.2) (fun _ => rfl),
        Fintype.sum_prod_type]
      have hinner : (∑ seed : Fin Sgip.numSeeds,
          (((2 ^ n : Nat) : ℝ)⁻¹) * Sgip.weight seed) = (((2 ^ n : Nat) : ℝ)⁻¹) := by
        rw [← Finset.mul_sum, Sgip.weight_sum, mul_one]
      rw [Finset.sum_congr rfl (fun _ _ => hinner)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    proto idx := simMaskPull (e idx).1 (Sgip.proto (e idx).2)
    cost := Sgip.cost
    cost_le idx := Sgip.cost_le (e idx).2 }

private noncomputable def simConstTrue (k : Nat) (X : Fin k → Type) : SimRandNOFProtocol k X Bool where
  numSeeds := 1
  numSeeds_pos := by decide
  weight _ := 1
  weight_nonneg _ := by norm_num
  weight_sum := by simp
  proto _ := { msgLen _ := 0, msg _ _ i := i.elim0, combine _ := true }
  cost := 0
  cost_le _ := by simp [SimNOFProtocol.simCost]

private noncomputable def simRandAll {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) : Nat → SimRandNOFProtocol k X Bool
  | 0 => simConstTrue k X
  | m + 1 => simRand_pair S (simRandAll S m) Bool.and

private theorem simRandAll_cost {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) :
    ∀ m : Nat, (simRandAll S m).cost = m * S.cost
  | 0 => by simp [simRandAll, simConstTrue]
  | m + 1 => by
      dsimp only [simRandAll, simRand_pair]
      rw [simRandAll_cost S m]
      ring

private theorem simRandAll_true_err_le {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) (x : NOFDomain k X) :
    ∀ m : Nat, (simRandAll S m).toRandNOFProtocol.errProb (fun _ => true) x ≤
      (m : ℝ) * S.toRandNOFProtocol.errProb (fun _ => true) x
  | 0 => by
      rw [SimRandNOFProtocol.errProb_eq]
      dsimp only [simRandAll, simConstTrue, SimNOFProtocol.eval]
      simp
  | m + 1 => by
      have hpair := simRand_pair_errProb_le S (simRandAll S m) Bool.and
        (fun _ => true) (fun _ => true) x
      have heq : (fun y : NOFDomain k X => (true && true : Bool)) = (fun _ => true) := rfl
      rw [heq] at hpair
      have ih := simRandAll_true_err_le S x m
      have hnext := hpair.trans (add_le_add le_rfl ih)
      exact hnext.trans_eq (by push_cast; ring)

private theorem simRandAll_false_err_eq {k : Nat} {X : Fin k → Type}
    (S : SimRandNOFProtocol k X Bool) (x : NOFDomain k X) :
    ∀ m : Nat, (simRandAll S m).toRandNOFProtocol.errProb (fun _ => false) x =
      (S.toRandNOFProtocol.errProb (fun _ => false) x) ^ m
  | 0 => by
      dsimp only [simRandAll, simConstTrue]
      rw [SimRandNOFProtocol.errProb_eq, Fin.sum_univ_one]
      simp [SimNOFProtocol.eval]
  | m + 1 => by
      have hpair_eq (S₁ S₂ : SimRandNOFProtocol k X Bool) :
          (simRand_pair S₁ S₂ Bool.and).toRandNOFProtocol.errProb (fun _ => false) x =
            S₁.toRandNOFProtocol.errProb (fun _ => false) x *
              S₂.toRandNOFProtocol.errProb (fun _ => false) x := by
        rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
        dsimp only [simRand_pair]
        let e2 : Fin (S₁.numSeeds * S₂.numSeeds) ≃ Fin S₁.numSeeds × Fin S₂.numSeeds :=
          (Fin.castOrderIso (by simp only [Fintype.card_prod, Fintype.card_fin])).toEquiv.trans
            (Fintype.equivFin (Fin S₁.numSeeds × Fin S₂.numSeeds)).symm
        change (∑ idx : Fin (S₁.numSeeds * S₂.numSeeds),
            if (simPair (S₁.proto (e2 idx).1) (S₂.proto (e2 idx).2) Bool.and).eval x = false
            then (0 : ℝ) else S₁.weight (e2 idx).1 * S₂.weight (e2 idx).2) = _
        rw [Fintype.sum_equiv e2 _ (fun p => if ((S₁.proto p.1).eval x && (S₂.proto p.2).eval x) = false
            then (0 : ℝ) else S₁.weight p.1 * S₂.weight p.2) (fun idx => by rw [simPair_eval]),
          Fintype.sum_prod_type]
        have hpt (r₁ : Fin S₁.numSeeds) (r₂ : Fin S₂.numSeeds) :
            (if ((S₁.proto r₁).eval x && (S₂.proto r₂).eval x) = false
              then (0 : ℝ) else S₁.weight r₁ * S₂.weight r₂) =
            (if (S₁.proto r₁).eval x = false then (0 : ℝ) else S₁.weight r₁) *
              (if (S₂.proto r₂).eval x = false then (0 : ℝ) else S₂.weight r₂) := by
          cases (S₁.proto r₁).eval x <;> cases (S₂.proto r₂).eval x <;> simp
        simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [simRandAll, hpair_eq, simRandAll_false_err_eq S x m, pow_succ']

/-- **Theorem 4.8 (Simultaneous Randomized Upper Bound for `DISJ_{n,k}`):**
For every target error `ε > 0`, there exists a constant `C > 0` such that for all `n, k ≥ 2` with
`k ≥ log_2 n`, there is a public-coin simultaneous randomized `k`-party NOF protocol `S`
computing `DISJ_{n,k}` with pointwise error at most `ε` and cost at most
`C * (⌈log_2 n / log_2(1 + k / log_2 n)⌉ + 1)`. -/
theorem ps17_disj_simultaneous_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : Nat}, 2 ≤ n → 2 ≤ k → Real.logb 2 (n : ℝ) ≤ (k : ℝ) →
      ∃ S : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool,
        (∀ x : NOFDomain k (fun _ => Fin n → Bool),
          S.toRandNOFProtocol.errProb (disjPS17 k n) x ≤ ε) ∧
        (S.cost : ℝ) ≤ C *
          (Nat.ceil (Real.logb 2 (n : ℝ) /
            Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) := by
  let t : Nat := Nat.ceil (max 0 (Real.logb 2 (1 / ε))) + 1
  let m : Nat := 2 * t
  have hm_pos : 1 ≤ m := by omega
  let ε₁ : ℝ := min (1 / 4 : ℝ) (ε / (m : ℝ))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (div_pos hε (by exact_mod_cast hm_pos))
  have hε₁_le_quarter : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_le_div : ε₁ ≤ ε / (m : ℝ) := min_le_right _ _
  have hgip : ∃ C0 : ℝ, 0 < C0 ∧ ∀ {n k : Nat}, 2 ≤ n → 2 ≤ k → Real.logb 2 (n : ℝ) ≤ (k : ℝ) →
      ∃ Sg : SimRandNOFProtocol k (fun _ => Fin n → Bool) Bool,
        (∀ x, Sg.toRandNOFProtocol.errProb (gip k n) x ≤ ε₁) ∧
        (Sg.cost : ℝ) ≤ C0 *
          (Nat.ceil (Real.logb 2 (n : ℝ) /
            Real.logb 2 (1 + (k : ℝ) / Real.logb 2 (n : ℝ))) + 1 : ℝ) :=
    ⟨_, by positivity, fun hn hk2 hk => ps17_gip_simultaneous_ub hn hk2 hk hε₁_pos⟩
  obtain ⟨C0, hC0_pos, hC0⟩ := hgip
  refine ⟨(m : ℝ) * C0, by positivity, fun {n k} hn hk2 hk => ?_⟩
  obtain ⟨Sg, hSg_err, hSg_cost⟩ := hC0 hn hk2 hk
  let S1 := simDisjSingleRound Sg
  let S := simRandAll S1 m
  have hgip_mask (A : Fin n → Bool) (x : NOFDomain k (fun _ => Fin n → Bool)) :
      gip k n (fun j row => if A row then x j row else false) =
        xorFinset (allOnesRows k n x) A := by
    dsimp only [gip, xorFinset]
    have hfilt : Finset.univ.filter (fun row : Fin n => row ∈ allOnesRows k n x) =
        allOnesRows k n x := by ext; simp
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun row => row ∈ allOnesRows k n x)]
    have hnot : (∏ row ∈ Finset.univ.filter (fun row : Fin n => row ∉ allOnesRows k n x),
        BPSNOFDiscrepancyAndGIPBounds.sgn
          ((List.finRange k).all fun j => if A row then x j row else false)) = 1 := by
      refine Finset.prod_eq_one fun row hr => ?_
      have hrn : row ∉ allOnesRows k n x := (Finset.mem_filter.mp hr).2
      have hf : ((List.finRange k).all fun j => if A row then x j row else false) = false := by
        by_contra htrue
        have htr := Bool.eq_true_of_not_eq_false htrue
        rw [List.all_eq_true] at htr
        apply hrn
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hj := htr j (List.mem_finRange j)
        by_cases hA : A row = true
        · simpa [hA] using hj
        · simp [hA] at hj
      rw [hf]; rfl
    rw [hnot, mul_one, hfilt]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun row hr => ?_
    have hall : ∀ j : Fin k, x j row = true := (Finset.mem_filter.mp hr).2
    have heq : ((List.finRange k).all fun j => if A row then x j row else false) = A row := by
      cases hA : A row
      · apply Bool.eq_false_iff.mpr; intro h
        rw [List.all_eq_true] at h
        exact Bool.false_ne_true (by simpa [hA] using h ⟨0, by omega⟩ (List.mem_finRange _))
      · rw [List.all_eq_true]; intro j _; simp [hall j]
    rw [heq]
  have hS1_true (x : NOFDomain k (fun _ => Fin n → Bool)) (hx : disjPS17 k n x = true) :
      S1.toRandNOFProtocol.errProb (fun _ => true) x ≤ ε₁ := by
    have hemp : allOnesRows k n x = ∅ := (disjPS17_eq_true_iff k n x).mp hx
    rw [SimRandNOFProtocol.errProb_eq]
    dsimp only [S1, simDisjSingleRound]
    let e := (Fintype.equivFin ((Fin n → Bool) × Fin Sg.numSeeds)).symm
    change (∑ idx : Fin (Fintype.card ((Fin n → Bool) × Fin Sg.numSeeds)),
        if (simMaskPull (e idx).1 (Sg.proto (e idx).2)).eval x = true then (0 : ℝ)
        else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight (e idx).2) ≤ ε₁
    rw [Fintype.sum_equiv e _ (fun p => if (simMaskPull p.1 (Sg.proto p.2)).eval x = true then (0 : ℝ)
        else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight p.2) (fun _ => rfl), Fintype.sum_prod_type]
    have hA (A : Fin n → Bool) :
        (∑ seed : Fin Sg.numSeeds, if (simMaskPull A (Sg.proto seed)).eval x = true then (0 : ℝ)
          else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight seed) ≤
          (((2 ^ n : Nat) : ℝ)⁻¹) * ε₁ := by
      have hg0 : gip k n (fun j row => if A row then x j row else false) = false := by
        rw [hgip_mask, hemp]; simp [xorFinset]
      have hterm (seed : Fin Sg.numSeeds) :
          (if (simMaskPull A (Sg.proto seed)).eval x = true then (0 : ℝ)
            else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight seed) =
          (((2 ^ n : Nat) : ℝ)⁻¹) *
            (if (Sg.proto seed).eval (fun j row => if A row then x j row else false) = false
              then (0 : ℝ) else Sg.weight seed) := by
        rw [simMaskPull_eval]
        cases (Sg.proto seed).eval (fun j row => if A row then x j row else false) <;> simp
      simp_rw [hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have herrA := hSg_err (fun j row => if A row then x j row else false)
      rw [SimRandNOFProtocol.errProb_eq, hg0] at herrA
      exact herrA
    calc ∑ A : Fin n → Bool, _
        ≤ ∑ _A : Fin n → Bool, (((2 ^ n : Nat) : ℝ)⁻¹) * ε₁ := Finset.sum_le_sum fun A _ => hA A
      _ = ε₁ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hS1_false (x : NOFDomain k (fun _ => Fin n → Bool)) (hx : disjPS17 k n x = false) :
      S1.toRandNOFProtocol.errProb (fun _ => false) x ≤ 5 / 8 := by
    obtain ⟨r₀, hr₀⟩ := (disjPS17_eq_false_iff k n x).mp hx
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun A row => if row = r₀ then !A row else A row
        invFun := fun A row => if row = r₀ then !A row else A row
        left_inv := fun A => funext fun row => by by_cases h : row = r₀ <;> simp [h]
        right_inv := fun A => funext fun row => by by_cases h : row = r₀ <;> simp [h] }
    have hflip_xor (A : Fin n → Bool) :
        xorFinset (allOnesRows k n x) (flip A) = !xorFinset (allOnesRows k n x) A := by
      apply (by decide : ∀ a b : Bool, BPSNOFDiscrepancyAndGIPBounds.sgn a =
          BPSNOFDiscrepancyAndGIPBounds.sgn b → a = b)
      have hsgn_not (b : Bool) : BPSNOFDiscrepancyAndGIPBounds.sgn (!b) =
          -BPSNOFDiscrepancyAndGIPBounds.sgn b := by cases b <;> rfl
      rw [sgn_xorFinset, hsgn_not, sgn_xorFinset,
        ← Finset.mul_prod_erase (allOnesRows k n x) _ hr₀,
        ← Finset.mul_prod_erase (allOnesRows k n x) _ hr₀]
      have hrest : (∏ row ∈ (allOnesRows k n x).erase r₀,
            BPSNOFDiscrepancyAndGIPBounds.sgn (flip A row)) =
          ∏ row ∈ (allOnesRows k n x).erase r₀, BPSNOFDiscrepancyAndGIPBounds.sgn (A row) :=
        Finset.prod_congr rfl fun row hr => by
          simp [flip, (Finset.mem_erase.mp hr).1]
      rw [hrest, show flip A r₀ = !A r₀ by simp [flip], hsgn_not]
      ring
    rw [SimRandNOFProtocol.errProb_eq]
    dsimp only [S1, simDisjSingleRound]
    let e := (Fintype.equivFin ((Fin n → Bool) × Fin Sg.numSeeds)).symm
    change (∑ idx : Fin (Fintype.card ((Fin n → Bool) × Fin Sg.numSeeds)),
        if (simMaskPull (e idx).1 (Sg.proto (e idx).2)).eval x = false then (0 : ℝ)
        else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight (e idx).2) ≤ 5 / 8
    rw [Fintype.sum_equiv e _ (fun p => if (simMaskPull p.1 (Sg.proto p.2)).eval x = false then (0 : ℝ)
        else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight p.2) (fun _ => rfl), Fintype.sum_prod_type]
    let errA (A : Fin n → Bool) : ℝ :=
      ∑ seed : Fin Sg.numSeeds, if (Sg.proto seed).eval (fun j row => if A row then x j row else false) = true
        then (0 : ℝ) else Sg.weight seed
    have hA_term (A : Fin n → Bool) :
        (∑ seed : Fin Sg.numSeeds, if (simMaskPull A (Sg.proto seed)).eval x = false then (0 : ℝ)
          else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight seed) =
        (((2 ^ n : Nat) : ℝ)⁻¹) * errA A := by
      have hpt (seed : Fin Sg.numSeeds) :
          (if (simMaskPull A (Sg.proto seed)).eval x = false then (0 : ℝ)
            else (((2 ^ n : Nat) : ℝ)⁻¹) * Sg.weight seed) =
          (((2 ^ n : Nat) : ℝ)⁻¹) * (if (Sg.proto seed).eval (fun j row => if A row then x j row else false) = true
            then (0 : ℝ) else Sg.weight seed) := by
        rw [simMaskPull_eval]
        cases (Sg.proto seed).eval (fun j row => if A row then x j row else false) <;> simp
      simp_rw [hpt, ← Finset.mul_sum]
      rfl
    have hpair_le (A : Fin n → Bool) : errA A + errA (flip A) ≤ 1 + ε₁ := by
      have hsub (B : Fin n → Bool) (hg : gip k n (fun j row => if B row then x j row else false) = true) :
          errA B ≤ ε₁ := by
        have herrB := hSg_err (fun j row => if B row then x j row else false)
        rw [SimRandNOFProtocol.errProb_eq, hg] at herrB
        exact herrB
      have hle1 (B : Fin n → Bool) : errA B ≤ 1 := by
        refine (Finset.sum_le_sum fun seed _ => by split_ifs; exacts [Sg.weight_nonneg _, le_rfl]).trans_eq
          Sg.weight_sum
      cases hgA : gip k n (fun j row => if A row then x j row else false)
      · have hgF : gip k n (fun j row => if flip A row then x j row else false) = true := by
          rw [hgip_mask, hflip_xor, ← hgip_mask A x, hgA]; rfl
        linarith [hle1 A, hsub (flip A) hgF]
      · linarith [hsub A hgA, hle1 (flip A)]
    have hsum_pair : 2 * (∑ A : Fin n → Bool, errA A) = ∑ A : Fin n → Bool, (errA A + errA (flip A)) := by
      rw [Finset.sum_add_distrib, Fintype.sum_equiv flip _ errA (fun _ => rfl)]
      ring
    have hsum_le : 2 * (∑ A : Fin n → Bool, errA A) ≤ ((2 ^ n : Nat) : ℝ) * (1 + ε₁) := by
      rw [hsum_pair]
      refine (Finset.sum_le_sum fun A _ => hpair_le A).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hA_term, ← Finset.mul_sum]
    calc (((2 ^ n : Nat) : ℝ)⁻¹) * ∑ A : Fin n → Bool, errA A
        ≤ (((2 ^ n : Nat) : ℝ)⁻¹) * (((2 ^ n : Nat) : ℝ) * (1 + ε₁) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + ε₁) / 2 := by
          field_simp [show ((2 ^ n : Nat) : ℝ) ≠ 0 by positivity]
      _ ≤ 5 / 8 := by linarith
  refine ⟨S, fun x => ?_, ?_⟩
  · by_cases hx : disjPS17 k n x = true
    · have herr_eq : S.toRandNOFProtocol.errProb (disjPS17 k n) x =
          S.toRandNOFProtocol.errProb (fun _ => true) x := by
        rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
        exact Finset.sum_congr rfl fun r _ => by rw [hx]
      rw [herr_eq]
      exact (simRandAll_true_err_le S1 x m).trans (by
        calc (m : ℝ) * S1.toRandNOFProtocol.errProb (fun _ => true) x
            ≤ (m : ℝ) * ε₁ := mul_le_mul_of_nonneg_left (hS1_true x hx) (by positivity)
          _ ≤ (m : ℝ) * (ε / (m : ℝ)) := mul_le_mul_of_nonneg_left hε₁_le_div (by positivity)
          _ = ε := mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hm_pos))
    · have hxf : disjPS17 k n x = false := Bool.eq_false_iff.mpr hx
      have herr_eq : S.toRandNOFProtocol.errProb (disjPS17 k n) x =
          S.toRandNOFProtocol.errProb (fun _ => false) x := by
        rw [SimRandNOFProtocol.errProb_eq, SimRandNOFProtocol.errProb_eq]
        exact Finset.sum_congr rfl fun r _ => by rw [hxf]
      rw [herr_eq, simRandAll_false_err_eq]
      have hpow_le : (S1.toRandNOFProtocol.errProb (fun _ => false) x) ^ m ≤ (1 / 2 : ℝ) ^ t := by
        have h1 : (S1.toRandNOFProtocol.errProb (fun _ => false) x) ^ m ≤ (5 / 8 : ℝ) ^ m := by
          refine pow_le_pow_left₀ ?_ (hS1_false x hxf) m
          rw [SimRandNOFProtocol.errProb_eq]
          exact Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, S1.weight_nonneg _]
        have h2 : (5 / 8 : ℝ) ^ (2 * t) ≤ (1 / 2 : ℝ) ^ t := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num : (5 / 8 : ℝ) ^ 2 ≤ 1 / 2) t
        exact h1.trans h2
      have hhalf_le : (1 / 2 : ℝ) ^ t ≤ ε := by
        have ht_ge : Real.logb 2 (1 / ε) ≤ (t : ℝ) := by
          have hceil := Nat.le_ceil (max 0 (Real.logb 2 (1 / ε)))
          have : max 0 (Real.logb 2 (1 / ε)) ≤ (Nat.ceil (max 0 (Real.logb 2 (1 / ε))) : ℝ) := hceil
          have hle_t : (Nat.ceil (max 0 (Real.logb 2 (1 / ε))) : ℝ) ≤ (t : ℝ) := by
            dsimp only [t]; push_cast; linarith
          exact (le_max_right 0 _).trans (hceil.trans hle_t)
        have h2t : 1 / ε ≤ (2 : ℝ) ^ t := by
          have h1 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp ht_ge
          simpa [Real.rpow_natCast] using h1
        rw [one_div, inv_pow, ← one_div]
        exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ t)).mpr (by
          have := (div_le_iff₀ hε).mp h2t
          linarith)
      exact hpow_le.trans hhalf_le
  · have hSc : (S.cost : ℝ) = (m : ℝ) * (Sg.cost : ℝ) := by
      dsimp only [S]
      rw [simRandAll_cost S1 m]
      change ((m * Sg.cost : Nat) : ℝ) = _
      push_cast; rfl
    rw [hSc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hSg_cost (by positivity)

end PNP.PS17BeyondLogDisjTheorem
