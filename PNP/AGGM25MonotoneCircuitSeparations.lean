/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import PNP.AGGM25LocalCouplingCore
import PNP.AGGM25RandomDNFRefutationCore
import PNP.BoundedDepthFregeAndInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import PNP.Boppana97AverageSensitivityCore
import PNP.AC0ParityLowerBound
import PNP.HRST17AverageCaseDepthHierarchyTheorem

/-!
# `w`-XOR Width–Error Tradeoff, Monotone Circuits, & Barrier Links (`AGGM25MonotoneCircuitSeparations`)

This module completes Section 2.5 and the monotone/classical circuit-barrier connections of
Alekseev, Göös, Guan, Maystre, Riazanov, Sokolov, and Yuan (*CCC 2025*,
`doi:10.4230/LIPIcs.CCC.2025.29`), while Sections 3.2–3.3 (Surjectivity `Def 15`/`Thm 16`/`Lem 17`
and Semi-Couplings `Lem 18`/`Thm 19`) live in `PNP.AGGM25LocalCouplingSeparations`:

1. **Width–Error `w`-XOR Tradeoff (`Theorem 14`, `[AGGM25-E5]`, `[P2-AGGM25-E8](a)`, `Section 1`):**
   - Proves exact uniform distribution on odd-parity strings and exact `(w - 1)`-wise
     independence under Step 2 flipping (`odd_parity_k_minus_one_indep`).
   - Constructs `aggmwF`, `aggmwDNF` (monotone in `a`), and `aggmwDist`, proving the universal
     `Theorem 14` tradeoff for all `N ≥ 2 ^ 140`, `Nat.log 2 N ≤ w`, `w ^ 4 ≤ N` (hence
     `w ^ 3 ≤ N`, plus explicit `[P2-AGGM25-E8](a)` refutation showing `w = N` is infeasible).
2. **Monotone Circuits & Classical `DNF`/`AC⁰`/`Monotone` Separations (`Section 2`):**
   - Compiles any positive-literal `DNF` into a well-formed `MonotoneCircuit` preserving exact
     evaluation (`posDNFToMonoCircuit`), certifying `aggm25_thm1_monotone_circuit_witness`.
   - Proves `Addr ∘ Tribes` requires exponential DNF width `≥ tribesCols (2 * h) ≥ 2^(2h-1)`,
     shows `aggmwF h w` (`2 ≤ w`) breaks monotonicity via `vecXor`, and connects directly to
     `MonotoneKWAndRazborovBarrier`, `AC0ParityLowerBound`, `Boppana97DNFInfluenceBoundCore`,
     and `HRST17AverageCaseDepthHierarchyTheorem`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGGM25MonotoneCircuitSeparations

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.IK10ReadOnceKWiseConcentrationCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.AGGM25LocalCouplingCore
open PNP.AGGM25RandomDNFRefutationCore

/-! ## Section 1: `w`-XOR Width–Error Tradeoff (`Theorem 14`, `[AGGM25-E5]`, `[P2-AGGM25-E8](a)`) -/

section WXorTheorem14

private theorem prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- Parity XOR over a Boolean vector `Fin w → Bool`. -/
def vecXor {w : ℕ} (v : Fin w → Bool) : Bool :=
  decide ((Finset.univ.filter fun s : Fin w => v s = true).card % 2 = 1)

/-- Flipping coordinate `s₀` flips `vecXor v`. -/
theorem vecXor_update_flip {w : ℕ} (v : Fin w → Bool) (s₀ : Fin w) :
    vecXor (Function.update v s₀ (!(v s₀))) = !(vecXor v) := by
  let v' := Function.update v s₀ (!(v s₀))
  let R : Finset (Fin w) := (Finset.univ.erase s₀).filter fun s => v s = true
  let S : Finset (Fin w) := Finset.univ.filter fun s => v s = true
  let S' : Finset (Fin w) := Finset.univ.filter fun s => v' s = true
  have hS'_eq_R : (S'.erase s₀) = R := by
    ext s
    by_cases hne : s = s₀
    · subst hne; simp [S', R]
    · simp [S', R, v', hne, Function.update_of_ne]
  have hS_eq_R : (S.erase s₀) = R := by
    ext s
    by_cases hne : s = s₀
    · subst hne; simp [S, R]
    · simp [S, R, hne]
  have hcard_eq : (if v s₀ = true then S'.card + 1 = S.card else S'.card = S.card + 1) := by
    cases hv0 : v s₀
    · have hs_not : s₀ ∉ S := by simp [S, hv0]
      have hs'_mem : s₀ ∈ S' := by simp [S', v', hv0]
      have hc1 := Finset.card_erase_add_one hs'_mem
      rw [hS'_eq_R, ← hS_eq_R, Finset.erase_eq_of_notMem hs_not] at hc1
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hc1.symm
    · have hs_mem : s₀ ∈ S := by simp [S, hv0]
      have hs'_not : s₀ ∉ S' := by simp [S', v', hv0]
      have hc1 := Finset.card_erase_add_one hs_mem
      rw [hS_eq_R, ← hS'_eq_R, Finset.erase_eq_of_notMem hs'_not] at hc1
      simp only [↓reduceIte]
      exact hc1
  unfold vecXor
  change decide (S'.card % 2 = 1) = !(decide (S.card % 2 = 1))
  cases hv0 : v s₀ <;> simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hcard_eq
  · rw [hcard_eq]
    rcases Nat.mod_two_eq_zero_or_one S.card with h0 | h1
    · have h1' : (S.card + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (S.card + 1) % 2 = 0 := by omega
      simp [h1, h0']
  · rw [← hcard_eq]
    rcases Nat.mod_two_eq_zero_or_one S'.card with h0 | h1
    · have h1' : (S'.card + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (S'.card + 1) % 2 = 0 := by omega
      simp [h1, h0']

/-- Step-2 odd-parity correction map (`[AGGM25-E5]`): if `vecXor z = false`, flip `z` at `s₀`. -/
def oddParityStep2 (w : ℕ) (zs : (Fin w → Bool) × Fin w) : Fin w → Bool :=
  if vecXor zs.1 then zs.1 else Function.update zs.1 zs.2 (!(zs.1 zs.2))

/-- `oddParityStep2` always outputs an odd-parity string when `1 ≤ w`. -/
theorem vecXor_oddParityStep2 {w : ℕ} (zs : (Fin w → Bool) × Fin w) :
    vecXor (oddParityStep2 w zs) = true := by
  unfold oddParityStep2
  by_cases hx : vecXor zs.1 = true
  · simp [hx]
  · have hxf : vecXor zs.1 = false := Bool.eq_false_of_not_eq_true hx
    simp [hxf, vecXor_update_flip]

/-- Exact distribution induced by `oddParityStep2` on uniform `z` and `s₀`. -/
noncomputable def oddParityDist (w : ℕ) (hw : 1 ≤ w) : ProbDist (Fin w → Bool) :=
  letI : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  mapProbDist (oddParityStep2 w) (unifProbDist ((Fin w → Bool) × Fin w))

/-- Pointwise mass of `oddParityDist w`: exact uniform over odd-parity vectors (`2 / 2^w` if
`vecXor u = true`, `0` otherwise). -/
theorem oddParityDist_p {w : ℕ} (hw : 1 ≤ w) (u : Fin w → Bool) :
    (oddParityDist w hw).p u = if vecXor u = true then 2 * (1 / 2 : ℝ) ^ w else 0 := by
  unfold oddParityDist mapProbDist unifProbDist
  dsimp only
  have hcard : Fintype.card ((Fin w → Bool) × Fin w) = 2 ^ w * w := by
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ s : Fin w,
      (∑ z : Fin w → Bool, if oddParityStep2 w (z, s) = u
        then ((Fintype.card ((Fin w → Bool) × Fin w) : ℝ))⁻¹ else 0) =
        if vecXor u = true then 2 * ((Fintype.card ((Fin w → Bool) × Fin w) : ℝ))⁻¹ else 0 := by
    intro s
    by_cases hu : vecXor u = true
    · simp only [hu, ↓reduceIte]
      let u' := Function.update u s (!(u s))
      have hne : u' ≠ u := by
        intro heq
        have hs : u' s = u s := congrFun heq s
        simp [u'] at hs
      have hiff : ∀ z : Fin w → Bool, oddParityStep2 w (z, s) = u ↔ (z = u ∨ z = u') := by
        intro z
        unfold oddParityStep2
        constructor
        · intro hz
          by_cases hzx : vecXor z = true
          · simp only [hzx, ↓reduceIte] at hz
            exact Or.inl hz
          · have hzf : vecXor z = false := Bool.eq_false_of_not_eq_true hzx
            simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hz
            right
            funext i
            by_cases hi : i = s
            · subst hi
              have hzs := congrFun hz i
              simp only [Function.update_self] at hzs
              have : !(u i) = z i := by cases hz' : z i <;> cases hu' : u i <;> simp_all
              cases hz' : z i <;> cases hu' : u i <;> simp_all [u']
            · have hzi := congrFun hz i
              simpa [u', Function.update_of_ne hi] using hzi
        · rintro (rfl | rfl)
          · simp [hu]
          · have hu'f : vecXor u' = false := by simp [u', vecXor_update_flip, hu]
            simp only [hu'f, Bool.false_eq_true, ↓reduceIte]
            funext i
            by_cases hi : i = s
            · subst hi; simp [u']
            · simp [u', Function.update_of_ne hi]
      have hcong :
          (∑ z : Fin w → Bool, if oddParityStep2 w (z, s) = u
            then ((Fintype.card ((Fin w → Bool) × Fin w) : ℝ))⁻¹ else 0) =
          (∑ z : Fin w → Bool, if z = u then ((Fintype.card ((Fin w → Bool) × Fin w) : ℝ))⁻¹ else 0) +
          (∑ z : Fin w → Bool, if z = u' then ((Fintype.card ((Fin w → Bool) × Fin w) : ℝ))⁻¹ else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzu : z = u
        · have hz_step : oddParityStep2 w (z, s) = u := (hiff z).mpr (Or.inl hzu)
          have hne' : z ≠ u' := fun heq => hne (heq.symm.trans hzu)
          rw [hz_step]
          simp [hzu, Ne.symm hne]
        · by_cases hzu' : z = u'
          · have hz_step : oddParityStep2 w (z, s) = u := (hiff z).mpr (Or.inr hzu')
            rw [hz_step]
            simp [hzu, hzu', hne]
          · have hnot : oddParityStep2 w (z, s) ≠ u := fun hc =>
              ((hiff z).mp hc).elim hzu hzu'
            simp [hzu, hzu', hnot]
      rw [hcong]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · have huf : vecXor u = false := Bool.eq_false_of_not_eq_true hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : oddParityStep2 w (z, s) ≠ u := by
        intro hc
        have hx := vecXor_oddParityStep2 (w := w) (z, s)
        rw [hc, huf] at hx
        exact Bool.false_ne_true hx
      simp [hne]
  rw [Finset.sum_congr rfl (fun s _ => hinner s), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  by_cases hu : vecXor u = true
  · simp only [hu, ↓reduceIte, hcard]
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    push_cast
    rw [one_div, inv_pow, mul_inv]
    field_simp [hw_pos.ne']
  · simp [hu]

/-- **`[AGGM25-E5]` Exact `(w - 1)`-Wise Independence of Odd-Parity Strings:**
For any subset `S : Finset (Fin w)` of cardinality `S.card < w` and any pattern `β`,
`Pr_{u ~ oddParityDist w}[∀ s ∈ S, u s = β s] = 2^{-|S|}`. -/
theorem odd_parity_k_minus_one_indep {w : ℕ} (hw : 1 ≤ w)
    (S : Finset (Fin w)) (hS : S.card < w) (β : Fin w → Bool) :
    probEvent (oddParityDist w hw) (fun u => ∀ s ∈ S, u s = β s) = (1 / 2 : ℝ) ^ S.card := by
  have hex : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨q, hq⟩ := hex
  have hq_not : q ∉ S := (Finset.mem_sdiff.mp hq).2
  let flipQ : (Fin w → Bool) ≃ (Fin w → Bool) :=
    { toFun := fun u => Function.update u q (!(u q))
      invFun := fun u => Function.update u q (!(u q))
      left_inv := fun u => by
        funext s
        by_cases hs : s = q
        · subst hs; simp
        · simp [Function.update_of_ne hs]
      right_inv := fun u => by
        funext s
        by_cases hs : s = q
        · subst hs; simp
        · simp [Function.update_of_ne hs] }
  have hcond_eq : ∀ u : Fin w → Bool,
      (∀ s ∈ S, flipQ u s = β s) ↔ (∀ s ∈ S, u s = β s) := by
    intro u
    constructor <;> intro h s hs <;> have hne : s ≠ q := fun heq => hq_not (heq ▸ hs)
    · simpa [flipQ, Function.update_of_ne hne] using h s hs
    · simpa [flipQ, Function.update_of_ne hne] using h s hs
  have hsum_flip :
      probEvent (oddParityDist w hw) (fun u => ∀ s ∈ S, u s = β s) =
        ∑ u : Fin w → Bool,
          if ∀ s ∈ S, u s = β s then (oddParityDist w hw).p (flipQ u) else 0 := by
    unfold probEvent
    symm
    refine Fintype.sum_equiv flipQ _ _ fun u => ?_
    by_cases h : ∀ s ∈ S, u s = β s
    · simp only [eq_true h, eq_true ((hcond_eq u).mpr h), ite_true]
    · simp only [eq_false h, eq_false (mt (hcond_eq u).mp h), ite_false]
  have hdouble :
      2 * probEvent (oddParityDist w hw) (fun u => ∀ s ∈ S, u s = β s) =
        ∑ u : Fin w → Bool, if ∀ s ∈ S, u s = β s then 2 * (1 / 2 : ℝ) ^ w else 0 := by
    have h1 : 2 * probEvent (oddParityDist w hw) (fun u => ∀ s ∈ S, u s = β s) =
        probEvent (oddParityDist w hw) (fun u => ∀ s ∈ S, u s = β s) +
          probEvent (oddParityDist w hw) (fun u => ∀ s ∈ S, u s = β s) := by ring
    rw [h1]
    conv_lhs => arg 2; rw [hsum_flip]
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : ∀ s ∈ S, u s = β s
    · simp only [eq_true h, ite_true]
      rw [oddParityDist_p hw u, oddParityDist_p hw (flipQ u)]
      have hflip : vecXor (flipQ u) = !(vecXor u) := vecXor_update_flip u q
      rw [hflip]
      cases vecXor u <;> simp
    · simp [h]
  have hunif_sum :
      (∑ u : Fin w → Bool, if ∀ s ∈ S, u s = β s then 2 * (1 / 2 : ℝ) ^ w else 0) =
        2 * (1 / 2 : ℝ) ^ S.card := by
    have h2 : (∑ u : Fin w → Bool, if ∀ s ∈ S, u s = β s then 2 * (1 / 2 : ℝ) ^ w else 0) =
        2 * probEvent (unifProbDist (Fin w → Bool)) (fun u => ∀ s ∈ S, u s = β s) := by
      unfold probEvent
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hp_u : (unifProbDist (Fin w → Bool)).p u = (1 / 2 : ℝ) ^ w := by
        unfold unifProbDist
        simp [one_div, inv_pow]
      rw [hp_u]
      split_ifs <;> ring
    rw [h2]
    convert congrArg (2 * ·) (probEvent_unif_fun_restrict S β)
  linarith

/-- Input bit-length for the `w`-XOR AGGM construction (`w * (2h)^2 * r_{2h} + w * 2^{2h}`). -/
noncomputable def aggmwSize (h w : ℕ) : ℕ :=
  (w * (2 * h)) * ((2 * h) * tribesCols (2 * h)) + w * 2 ^ (2 * h)

/-- Structured `w`-XOR input `(A_1, ..., A_w, p_1, ..., p_w)`. -/
abbrev AGGMInputW (h w : ℕ) :=
  (Fin w → Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool) ×
    (Fin w → (Fin (2 * h) → Bool) → Bool)

/-- Flattening bijection for matrix coordinates in `AGGMInputW h w`. -/
noncomputable def matWTupleEquiv (h w : ℕ) :
    (Fin w → Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool) ≃
      (Fin ((w * (2 * h)) * ((2 * h) * tribesCols (2 * h))) → Bool) where
  toFun A u :=
    let p1 := finProdFinEquiv.symm u
    let p0 := finProdFinEquiv.symm p1.1
    let p2 := finProdFinEquiv.symm p1.2
    A p0.1 p0.2 p2.1 p2.2
  invFun v s i k j :=
    v (finProdFinEquiv (finProdFinEquiv (s, i), finProdFinEquiv (k, j)))
  left_inv A := by
    funext s i k j
    simp only [finProdFinEquiv.symm_apply_apply]
  right_inv v := by
    funext u
    have heq : finProdFinEquiv
        (finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm u).1),
          finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm u).2)) = u := by
      rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply,
        finProdFinEquiv.apply_symm_apply]
    exact congrArg v heq

/-- Flattening bijection for pointer tables in `AGGMInputW h w`. -/
def ptrWTableEquiv (h w : ℕ) :
    (Fin w → (Fin (2 * h) → Bool) → Bool) ≃ (Fin (w * 2 ^ (2 * h)) → Bool) where
  toFun p u :=
    let sb := finProdFinEquiv.symm u
    p sb.1 ((bitAddrEquiv (2 * h)).symm sb.2)
  invFun v s a := v (finProdFinEquiv (s, bitAddrEquiv (2 * h) a))
  left_inv p := by
    funext s a
    simp only [finProdFinEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv v := by
    funext u
    have heq : finProdFinEquiv
        ((finProdFinEquiv.symm u).1, bitAddrEquiv (2 * h) ((bitAddrEquiv (2 * h)).symm
          (finProdFinEquiv.symm u).2)) = u := by
      rw [Equiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
    exact congrArg v heq

/-- Complete input flattening equivalence `AGGMInputW h w ≃ (Fin (aggmwSize h w) → Bool)`. -/
noncomputable def aggmwInputEquiv (h w : ℕ) :
    AGGMInputW h w ≃ (Fin (aggmwSize h w) → Bool) :=
  (Equiv.prodCongr (matWTupleEquiv h w) (ptrWTableEquiv h w)).trans
    (padBitsEquiv ((w * (2 * h)) * ((2 * h) * tribesCols (2 * h))) (w * 2 ^ (2 * h)))

/-- Bit index for matrix coordinate `(s, i, k, j)` in `Fin (aggmwSize h w)`. -/
noncomputable def matWCoordIdx (h w : ℕ) (s : Fin w) (i k : Fin (2 * h))
    (j : Fin (tribesCols (2 * h))) : Fin (aggmwSize h w) :=
  let u := finProdFinEquiv (finProdFinEquiv (s, i), finProdFinEquiv (k, j))
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩

/-- Bit index for pointer coordinate `(s, a)` in `Fin (aggmwSize h w)`. -/
noncomputable def ptrWCoordIdx (h w : ℕ) (s : Fin w) (a : Fin (2 * h) → Bool) :
    Fin (aggmwSize h w) :=
  let m1 := (w * (2 * h)) * ((2 * h) * tribesCols (2 * h))
  let v := finProdFinEquiv (s, bitAddrEquiv (2 * h) a)
  ⟨m1 + v.val, by unfold aggmwSize; have := v.isLt; omega⟩

/-- Matrix coordinate recovery for `aggmwInputEquiv`. -/
@[simp]
theorem aggmwInputEquiv_matWCoordIdx (h w : ℕ)
    (A : Fin w → Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool)
    (p : Fin w → (Fin (2 * h) → Bool) → Bool)
    (s : Fin w) (i k : Fin (2 * h)) (j : Fin (tribesCols (2 * h))) :
    aggmwInputEquiv h w (A, p) (matWCoordIdx h w s i k j) = A s i k j := by
  let m1 := (w * (2 * h)) * ((2 * h) * tribesCols (2 * h))
  let u := finProdFinEquiv (finProdFinEquiv (s, i), finProdFinEquiv (k, j))
  change (if hu : u.val < m1 then matWTupleEquiv h w A ⟨u.val, hu⟩
      else ptrWTableEquiv h w p ⟨u.val - m1, by have := u.isLt; omega⟩) = A s i k j
  split_ifs with hu
  · have hu' : (⟨u.val, hu⟩ : Fin m1) = u := Fin.ext rfl
    rw [hu']
    dsimp only [matWTupleEquiv, Equiv.coe_fn_mk, u]
    simp only [finProdFinEquiv.symm_apply_apply]
  · exact absurd u.isLt hu

/-- Pointer coordinate recovery for `aggmwInputEquiv`. -/
@[simp]
theorem aggmwInputEquiv_ptrWCoordIdx (h w : ℕ)
    (A : Fin w → Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool)
    (p : Fin w → (Fin (2 * h) → Bool) → Bool)
    (s : Fin w) (a : Fin (2 * h) → Bool) :
    aggmwInputEquiv h w (A, p) (ptrWCoordIdx h w s a) = p s a := by
  let m1 := (w * (2 * h)) * ((2 * h) * tribesCols (2 * h))
  let v := finProdFinEquiv (s, bitAddrEquiv (2 * h) a)
  change (if hu : m1 + v.val < m1 then matWTupleEquiv h w A ⟨m1 + v.val, hu⟩
      else ptrWTableEquiv h w p ⟨m1 + v.val - m1, by have := v.isLt; omega⟩) = p s a
  split_ifs with hu
  · omega
  · have hv : (⟨m1 + v.val - m1, by have := v.isLt; omega⟩ : Fin (w * 2 ^ (2 * h))) = v :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hv]
    dsimp only [ptrWTableEquiv, Equiv.coe_fn_mk, v]
    simp only [finProdFinEquiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Injectivity of `matWCoordIdx`. -/
theorem matWCoordIdx_injective (h w : ℕ) :
    Function.Injective (fun q : Fin w × Fin (2 * h) × Fin (2 * h) × Fin (tribesCols (2 * h)) =>
      matWCoordIdx h w q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rintro ⟨s₁, i₁, k₁, j₁⟩ ⟨s₂, i₂, k₂, j₂⟩ heq
  dsimp only at heq
  have hv : (finProdFinEquiv (finProdFinEquiv (s₁, i₁), finProdFinEquiv (k₁, j₁))).val =
      (finProdFinEquiv (finProdFinEquiv (s₂, i₂), finProdFinEquiv (k₂, j₂))).val := by
    simpa [matWCoordIdx] using congrArg Fin.val heq
  have h1 := finProdFinEquiv.injective (Fin.ext hv)
  have hsi := finProdFinEquiv.injective (congrArg Prod.fst h1)
  have hkj := finProdFinEquiv.injective (congrArg Prod.snd h1)
  have hs : s₁ = s₂ := congrArg Prod.fst hsi
  have hi : i₁ = i₂ := congrArg Prod.snd hsi
  have hk : k₁ = k₂ := congrArg Prod.fst hkj
  have hj : j₁ = j₂ := congrArg Prod.snd hkj
  subst hs; subst hi; subst hk; subst hj; rfl

/-- Injectivity of `ptrWCoordIdx`. -/
theorem ptrWCoordIdx_injective (h w : ℕ) :
    Function.Injective (fun q : Fin w × (Fin (2 * h) → Bool) => ptrWCoordIdx h w q.1 q.2) := by
  rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ heq
  dsimp only at heq
  have hv : (finProdFinEquiv (s₁, bitAddrEquiv (2 * h) a₁)).val =
      (finProdFinEquiv (s₂, bitAddrEquiv (2 * h) a₂)).val := by
    have hval := congrArg Fin.val heq
    dsimp only [ptrWCoordIdx] at hval
    omega
  have hp := finProdFinEquiv.injective (Fin.ext hv)
  have hs : s₁ = s₂ := congrArg Prod.fst hp
  have ha : a₁ = a₂ := (bitAddrEquiv (2 * h)).injective (congrArg Prod.snd hp)
  subst hs; subst ha; rfl

/-- Disjointness of `matWCoordIdx` and `ptrWCoordIdx`. -/
theorem matWCoordIdx_ne_ptrWCoordIdx (h w : ℕ) (s₁ s₂ : Fin w) (i k : Fin (2 * h))
    (j : Fin (tribesCols (2 * h))) (a : Fin (2 * h) → Bool) :
    matWCoordIdx h w s₁ i k j ≠ ptrWCoordIdx h w s₂ a := by
  intro heq
  have h1 : (matWCoordIdx h w s₁ i k j).val <
      (w * (2 * h)) * ((2 * h) * tribesCols (2 * h)) :=
    (finProdFinEquiv (finProdFinEquiv (s₁, i), finProdFinEquiv (k, j))).isLt
  have h2 : (w * (2 * h)) * ((2 * h) * tribesCols (2 * h)) ≤ (ptrWCoordIdx h w s₂ a).val :=
    Nat.le_add_right _ _
  have hv := congrArg Fin.val heq
  omega

/-- Total Hamming weight of the `w * 2h` Tribes outputs `a : Fin w → Fin (2 * h) → Bool`. -/
def wWeight {h w : ℕ} (a : Fin w → Fin (2 * h) → Bool) : ℕ :=
  ∑ s : Fin w, hammingWeight (a s)

/-- Outer `w`-XOR monotone-in-`a` function `g_w(a, p)` (`Theorem 14`). -/
def mAddrW (h w : ℕ) (a : Fin w → Fin (2 * h) → Bool)
    (p : Fin w → (Fin (2 * h) → Bool) → Bool) : Bool :=
  if wWeight a < h * w then false
  else if wWeight a = h * w then vecXor (fun s => p s (a s))
  else true

/-- Target `w`-XOR distinguishing function `aggmwF h w`. -/
noncomputable def aggmwF (h w : ℕ) (x : Fin (aggmwSize h w) → Bool) : Bool :=
  let Ap := (aggmwInputEquiv h w).symm x
  mAddrW h w (fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Ap.1 s i)) Ap.2

/-- Conjunction of positive literals asserting column `j` of matrix `(s, i)` is all `true`. -/
noncomputable def colWTerm (h w : ℕ) (s : Fin w) (i : Fin (2 * h))
    (j : Fin (tribesCols (2 * h))) : Term (aggmwSize h w) :=
  (List.finRange (2 * h)).map fun k => ⟨matWCoordIdx h w s i k j, true⟩

/-- Cartesian product of witness-column terms across a list `H : List (Fin w × Fin (2 * h))`. -/
noncomputable def colWChoices (h w : ℕ) :
    List (Fin w × Fin (2 * h)) → List (Term (aggmwSize h w))
  | [] => [[]]
  | si :: rest =>
      (List.finRange (tribesCols (2 * h))).flatMap fun j =>
        (colWChoices h w rest).map fun t => colWTerm h w si.1 si.2 j ++ t

/-- Specification of `colWChoices`: length `H.length * (2 * h)` and exact satisfaction. -/
theorem colWChoices_spec (h w : ℕ) :
    ∀ (H : List (Fin w × Fin (2 * h))) (x : Fin (aggmwSize h w) → Bool),
      (∀ t ∈ colWChoices h w H, t.length = H.length * (2 * h)) ∧
      ((∃ t ∈ colWChoices h w H, Term.eval x t = true) ↔
        ∀ si ∈ H, ∃ j : Fin (tribesCols (2 * h)),
          ∀ k : Fin (2 * h), x (matWCoordIdx h w si.1 si.2 k j) = true)
  | [], x => by
      refine ⟨fun t ht => ?_, ?_⟩
      · simp [colWChoices] at ht; subst ht; simp
      · simp [colWChoices, Term.eval]
  | si :: rest, x => by
      have ih := colWChoices_spec h w rest x
      refine ⟨fun t ht => ?_, ?_⟩
      · simp only [colWChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at ht
        obtain ⟨j, t', ht', rfl⟩ := ht
        rw [List.length_append, show (colWTerm h w si.1 si.2 j).length = 2 * h by simp [colWTerm],
          ih.1 t' ht', List.length_cons]
        ring
      · constructor
        · rintro ⟨t, ht, hev⟩ si' hsi'
          simp only [colWChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at ht
          obtain ⟨j, t', ht', rfl⟩ := ht
          have hev_app : Term.eval x (colWTerm h w si.1 si.2 j) = true ∧ Term.eval x t' = true := by
            simpa [Term.eval] using hev
          rcases List.mem_cons.mp hsi' with rfl | hrest
          · refine ⟨j, fun k => ?_⟩
            have hlit := (List.all_eq_true.mp hev_app.1) ⟨matWCoordIdx h w si'.1 si'.2 k j, true⟩
              (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
            simpa [Lit.eval] using hlit
          · exact ih.2.mp ⟨t', ht', hev_app.2⟩ si' hrest
        · intro hall
          obtain ⟨j, hj⟩ := hall si (List.mem_cons_self)
          obtain ⟨t', ht', ht'_ev⟩ := ih.2.mpr fun si' hsi' => hall si' (List.mem_cons_of_mem _ hsi')
          refine ⟨colWTerm h w si.1 si.2 j ++ t', ?_, ?_⟩
          · simp only [colWChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
            exact ⟨j, t', ht', rfl⟩
          · have h1 : Term.eval x (colWTerm h w si.1 si.2 j) = true := by
              simpa [colWTerm, Term.eval, Lit.eval] using hj
            simpa [Term.eval] using And.intro h1 ht'_ev

/-- Enumerating `w`-tuples of `Fin (2 * h) → Bool` vectors via `allVecs (w * (2 * h))`. -/
def flatToMatVec {w m : ℕ} (v : Fin (w * m) → Bool) (s : Fin w) (i : Fin m) : Bool :=
  v (finProdFinEquiv (s, i))

/-- Constructive DNF `aggmwDNF h w` computing `aggmwF h w` with width `≤ (h * w + 1) * (2 * h) + w`.
Crucially monotone in `a` (`0`-entries of `a` require zero negative literals). -/
noncomputable def aggmwDNF (h w : ℕ) : DNF (aggmwSize h w) :=
  let allPairs : List (Fin w × Fin (2 * h)) :=
    (List.finRange w).flatMap fun s => (List.finRange (2 * h)).map fun i => (s, i)
  let gtTerms := (sublistsOfLen (h * w + 1) allPairs).flatMap (colWChoices h w)
  let eqTerms := ((allVecs (w * (2 * h))).filter
      (fun v => decide (wWeight (flatToMatVec v) = h * w))).flatMap fun v =>
    let a := flatToMatVec v
    let H := allPairs.filter fun si => a si.1 si.2
    let pTerms := ((allVecs w).filter vecXor).map fun β =>
      (List.finRange w).map fun s => ⟨ptrWCoordIdx h w s (a s), β s⟩
    (colWChoices h w H).flatMap fun t => pTerms.map fun pt => pt ++ t
  gtTerms ++ eqTerms

/-- Specification of `aggmwDNF h w`: exact evaluation `aggmwF h w` and width `≤ (h * w + 1) * (2 * h) + w`. -/
theorem aggmwDNF_spec {h w : ℕ} (hh : 1 ≤ h) :
    (∀ x, (aggmwDNF h w).eval x = aggmwF h w x) ∧
      (aggmwDNF h w).hasWidth ((h * w + 1) * (2 * h) + w) := by
  have hwidth : (aggmwDNF h w).hasWidth ((h * w + 1) * (2 * h) + w) := by
    intro T hT
    unfold aggmwDNF at hT
    dsimp only at hT
    let allPairs : List (Fin w × Fin (2 * h)) :=
      (List.finRange w).flatMap fun s => (List.finRange (2 * h)).map fun i => (s, i)
    rcases List.mem_append.mp hT with hgt | heq
    · simp only [List.mem_flatMap] at hgt
      obtain ⟨H, hH, hTc⟩ := hgt
      have hHlen := (sublistsOfLen_spec (h * w + 1) allPairs H hH).1
      have hTlen := (colWChoices_spec h w H (fun _ => false)).1 T hTc
      rw [hTlen, hHlen]
      omega
    · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map] at heq
      obtain ⟨v, ⟨_, hv_wt⟩, t, ht, pt, ⟨β, _, rfl⟩, rfl⟩ := heq
      let a := flatToMatVec v
      let H := allPairs.filter fun si => a si.1 si.2
      have hall_nd : allPairs.Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun s _ => (List.nodup_finRange _).map (fun _ _ h => by
          simpa using congrArg Prod.snd h), ?_⟩
        exact (List.nodup_finRange w).imp fun {s₁ s₂} hne p hp₁ hp₂ => by
          obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hp₁
          obtain ⟨i₂, _, h_eq⟩ := List.mem_map.mp hp₂
          exact hne (congrArg Prod.fst h_eq).symm
      have hH_nd : H.Nodup := hall_nd.filter _
      have hto : H.toFinset = Finset.univ.filter fun si : Fin w × Fin (2 * h) =>
          a si.1 si.2 = true := by
        ext ⟨s, i⟩
        simp [H, allPairs]
      have hH_card : H.toFinset.card = wWeight a := by
        rw [hto, ← Fintype.card_subtype (fun si : Fin w × Fin (2 * h) => a si.1 si.2 = true)]
        let eH : { si : Fin w × Fin (2 * h) // a si.1 si.2 = true } ≃
            (Σ s : Fin w, { i : Fin (2 * h) // a s i = true }) :=
          { toFun := fun ⟨⟨s, i⟩, hi⟩ => ⟨s, ⟨i, hi⟩⟩
            invFun := fun ⟨s, ⟨i, hi⟩⟩ => ⟨(s, i), hi⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        rw [Fintype.card_congr eH, Fintype.card_sigma]
        simp [Fintype.card_subtype, wWeight, hammingWeight]
      have hHlen : H.length = h * w := by
        rw [← List.toFinset_card_of_nodup hH_nd, hH_card, hv_wt]
      have htlen := (colWChoices_spec h w H (fun _ => false)).1 t ht
      rw [List.length_append, List.length_map, List.length_finRange, htlen, hHlen]
      have h2h : 1 ≤ 2 * h := by omega
      calc
        w + h * w * (2 * h) = (h * w) * (2 * h) + w := by ring
        _ ≤ (h * w + 1) * (2 * h) + w := by
          have : h * w * (2 * h) ≤ (h * w + 1) * (2 * h) :=
            Nat.mul_le_mul_right (2 * h) (Nat.le_succ _)
          omega
  refine ⟨?_, hwidth⟩
  intro x
  set Ap := (aggmwInputEquiv h w).symm x
  let a : Fin w → Fin (2 * h) → Bool := fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Ap.1 s i)
  have hx_mat : ∀ s i k j, x (matWCoordIdx h w s i k j) = Ap.1 s i k j := by
    intro s i k j
    have heq := (aggmwInputEquiv h w).apply_symm_apply x
    calc
      x (matWCoordIdx h w s i k j)
          = aggmwInputEquiv h w Ap (matWCoordIdx h w s i k j) := by rw [← heq]
      _ = Ap.1 s i k j := aggmwInputEquiv_matWCoordIdx h w Ap.1 Ap.2 s i k j
  have hx_ptr : ∀ s a₀, x (ptrWCoordIdx h w s a₀) = Ap.2 s a₀ := by
    intro s a₀
    have heq := (aggmwInputEquiv h w).apply_symm_apply x
    calc
      x (ptrWCoordIdx h w s a₀)
          = aggmwInputEquiv h w Ap (ptrWCoordIdx h w s a₀) := by rw [← heq]
      _ = Ap.2 s a₀ := aggmwInputEquiv_ptrWCoordIdx h w Ap.1 Ap.2 s a₀
  let allPairs : List (Fin w × Fin (2 * h)) :=
    (List.finRange w).flatMap fun s => (List.finRange (2 * h)).map fun i => (s, i)
  have hall_nd : allPairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun s _ => (List.nodup_finRange _).map (fun _ _ h => by
      simpa using congrArg Prod.snd h), ?_⟩
    exact (List.nodup_finRange w).imp fun hne => List.disjoint_left.mpr fun p hp₁ hp₂ => by
      obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨i₂, _, h_eq⟩ := List.mem_map.mp hp₂
      exact hne (congrArg Prod.fst h_eq).symm
  have ha_card : ∀ b : Fin w → Fin (2 * h) → Bool,
      (Finset.univ.filter fun si : Fin w × Fin (2 * h) => b si.1 si.2 = true).card = wWeight b := by
    intro b
    rw [← Fintype.card_subtype (fun si : Fin w × Fin (2 * h) => b si.1 si.2 = true)]
    let eH : { si : Fin w × Fin (2 * h) // b si.1 si.2 = true } ≃
        (Σ s : Fin w, { i : Fin (2 * h) // b s i = true }) :=
      { toFun := fun ⟨⟨s, i⟩, hi⟩ => ⟨s, ⟨i, hi⟩⟩
        invFun := fun ⟨s, ⟨i, hi⟩⟩ => ⟨(s, i), hi⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr eH, Fintype.card_sigma]
    simp [Fintype.card_subtype, wWeight, hammingWeight]
  have hev_iff : (aggmwDNF h w).eval x = true ↔ aggmwF h w x = true := by
    constructor
    · intro hd
      unfold aggmwDNF DNF.eval at hd
      obtain ⟨T, hT, hTev⟩ := List.any_eq_true.mp hd
      rcases List.mem_append.mp hT with hgt | heq
      · simp only [List.mem_flatMap] at hgt
        obtain ⟨H, hH, hTc⟩ := hgt
        obtain ⟨hHlen, hHsub⟩ := sublistsOfLen_spec (h * w + 1) allPairs H hH
        have hHnd : H.Nodup := hHsub.nodup hall_nd
        have hcols := (colWChoices_spec h w H x).2.mp ⟨T, hTc, hTev⟩
        have hsub_fin : H.toFinset ⊆ Finset.univ.filter fun si : Fin w × Fin (2 * h) =>
            a si.1 si.2 = true := by
          intro si hsi
          rw [List.mem_toFinset] at hsi
          obtain ⟨j, hj⟩ := hcols si hsi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [a, tribesBool, decide_eq_true_eq]
          exact ⟨j, fun k => by rw [← hx_mat si.1 si.2 k j]; exact hj k⟩
        have hwt : h * w + 1 ≤ wWeight a := by
          calc
            h * w + 1 = H.length := hHlen.symm
            _ = H.toFinset.card := (List.toFinset_card_of_nodup hHnd).symm
            _ ≤ (Finset.univ.filter fun si : Fin w × Fin (2 * h) => a si.1 si.2 = true).card :=
                Finset.card_le_card hsub_fin
            _ = wWeight a := ha_card a
        unfold aggmwF mAddrW
        change (if wWeight a < h * w then false
          else if wWeight a = h * w then vecXor (fun s => Ap.2 s (a s)) else true) = true
        split_ifs
        · omega
        · omega
        · rfl
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map] at heq
        obtain ⟨v, ⟨_, hv_wt⟩, t, ht, pt, ⟨β, ⟨_, hβ_xor⟩, rfl⟩, rfl⟩ := heq
        let a₀ := flatToMatVec v
        let H := allPairs.filter fun si => a₀ si.1 si.2
        have hboth : Term.eval x ((List.finRange w).map fun s => ⟨ptrWCoordIdx h w s (a₀ s), β s⟩) =
            true ∧ Term.eval x t = true := by
          simpa [Term.eval] using hTev
        have hpt_eq : ∀ s : Fin w, Ap.2 s (a₀ s) = β s := fun s => by
          rw [← hx_ptr s (a₀ s)]
          have hs_mem : (⟨ptrWCoordIdx h w s (a₀ s), β s⟩ : Lit (aggmwSize h w)) ∈
              (List.finRange w).map (fun s => ⟨ptrWCoordIdx h w s (a₀ s), β s⟩) :=
            List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
          have hlit := (List.all_eq_true.mp hboth.1) _ hs_mem
          cases hβs : β s <;> simp_all [Lit.eval]
        have hcols := (colWChoices_spec h w H x).2.mp ⟨t, ht, hboth.2⟩
        have hsub_fin : (Finset.univ.filter fun si : Fin w × Fin (2 * h) => a₀ si.1 si.2 = true) ⊆
            Finset.univ.filter fun si : Fin w × Fin (2 * h) => a si.1 si.2 = true := by
          intro si hsi
          have ha₀si : a₀ si.1 si.2 = true := (Finset.mem_filter.mp hsi).2
          have hmem_all : si ∈ allPairs := by
            simp only [allPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
            exact ⟨si.1, si.2, rfl⟩
          have hsiH : si ∈ H := List.mem_filter.mpr ⟨hmem_all, ha₀si⟩
          obtain ⟨j, hj⟩ := hcols si hsiH
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [a, tribesBool, decide_eq_true_eq]
          exact ⟨j, fun k => by rw [← hx_mat si.1 si.2 k j]; exact hj k⟩
        have hwt_ge : h * w ≤ wWeight a := by
          rw [← ha_card a, ← hv_wt, ← ha_card a₀]
          exact Finset.card_le_card hsub_fin
        unfold aggmwF mAddrW
        change (if wWeight a < h * w then false
          else if wWeight a = h * w then vecXor (fun s => Ap.2 s (a s)) else true) = true
        by_cases heq_wt : wWeight a = h * w
        · have hset_eq : (Finset.univ.filter fun si : Fin w × Fin (2 * h) => a₀ si.1 si.2 = true) =
              Finset.univ.filter fun si : Fin w × Fin (2 * h) => a si.1 si.2 = true := by
            refine Finset.eq_of_subset_of_card_le hsub_fin ?_
            rw [ha_card a, ha_card a₀, heq_wt, hv_wt]
          have ha_eq : a = a₀ := by
            funext s i
            have hm : (s, i) ∈ (Finset.univ.filter fun si : Fin w × Fin (2 * h) => a si.1 si.2 = true) ↔
                (s, i) ∈ (Finset.univ.filter fun si : Fin w × Fin (2 * h) => a₀ si.1 si.2 = true) := by
              rw [hset_eq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            cases h1 : a s i <;> cases h2 : a₀ s i <;> simp_all
          have hnotlt : ¬ wWeight a < h * w := Nat.not_lt.mpr hwt_ge
          simp only [hnotlt, heq_wt, ↓reduceIte]
          rw [ha_eq]
          simpa [hpt_eq] using hβ_xor
        · have hnotlt : ¬ wWeight a < h * w := Nat.not_lt.mpr hwt_ge
          simp only [hnotlt, heq_wt, ↓reduceIte]
    · intro hf
      unfold aggmwF mAddrW at hf
      change (if wWeight a < h * w then false
        else if wWeight a = h * w then vecXor (fun s => Ap.2 s (a s)) else true) = true at hf
      unfold aggmwDNF DNF.eval
      refine List.any_eq_true.mpr ?_
      by_cases hlt : wWeight a < h * w
      · simp [hlt] at hf
      · by_cases heq_wt : wWeight a = h * w
        · simp [hlt, heq_wt] at hf
          let v : Fin (w * (2 * h)) → Bool := fun u =>
            let p := finProdFinEquiv.symm u
            a p.1 p.2
          let a₀ := flatToMatVec v
          have hv_eq : a₀ = a := by
            funext s i
            dsimp only [a₀, flatToMatVec, v]
            rw [finProdFinEquiv.symm_apply_apply]
          let H := allPairs.filter fun si => a₀ si.1 si.2
          have hcols_sat : ∀ si ∈ H, ∃ j : Fin (tribesCols (2 * h)),
              ∀ k : Fin (2 * h), x (matWCoordIdx h w si.1 si.2 k j) = true := by
            intro si hsi
            have h1 : a si.1 si.2 = true := by
              have hmem := (List.mem_filter.mp hsi).2
              simpa [hv_eq] using hmem
            simp only [a, tribesBool, decide_eq_true_eq] at h1
            obtain ⟨j, hj⟩ := h1
            exact ⟨j, fun k => by rw [hx_mat si.1 si.2 k j]; exact hj k⟩
          obtain ⟨t, ht, htev⟩ := (colWChoices_spec h w H x).2.mpr hcols_sat
          let β : Fin w → Bool := fun s => Ap.2 s (a s)
          let pt : Term (aggmwSize h w) :=
            (List.finRange w).map fun s => ⟨ptrWCoordIdx h w s (a₀ s), β s⟩
          refine ⟨pt ++ t, List.mem_append_right _ ?_, ?_⟩
          · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]
            refine ⟨v, ⟨mem_allVecs v, by change wWeight a₀ = h * w; rw [hv_eq]; exact heq_wt⟩,
              t, ht, pt, ⟨β, ⟨mem_allVecs β, hf⟩, rfl⟩, rfl⟩
          · have hpt_ev : Term.eval x pt = true := by
              unfold pt Term.eval Lit.eval
              rw [List.all_map]
              refine List.all_eq_true.mpr fun s _ => ?_
              simp [hv_eq, hx_ptr s (a s), β]
            simpa [Term.eval] using And.intro hpt_ev htev
        · have hgt : h * w + 1 ≤ wWeight a := by omega
          let Hfull := allPairs.filter fun si => a si.1 si.2
          have hHfull_len : Hfull.length = wWeight a := by
            have hnd : Hfull.Nodup := hall_nd.filter _
            have hto : Hfull.toFinset = Finset.univ.filter fun si : Fin w × Fin (2 * h) =>
                a si.1 si.2 = true := by
              ext ⟨s, i⟩; simp [Hfull, allPairs]
            rw [← List.toFinset_card_of_nodup hnd, hto, ha_card]
          let H := Hfull.take (h * w + 1)
          have hH_sub : H.Sublist allPairs := (List.take_sublist _ _).trans List.filter_sublist
          have hH_len : H.length = h * w + 1 := by
            rw [List.length_take, hHfull_len, Nat.min_eq_left hgt]
          have hH_mem : H ∈ sublistsOfLen (h * w + 1) allPairs :=
            mem_sublistsOfLen_of_sublist hH_sub hH_len
          have hcols_sat : ∀ si ∈ H, ∃ j : Fin (tribesCols (2 * h)),
              ∀ k : Fin (2 * h), x (matWCoordIdx h w si.1 si.2 k j) = true := by
            intro si hsi
            have hi_full := (List.take_sublist (h * w + 1) Hfull).mem hsi
            have h1 : a si.1 si.2 = true := by simpa [Hfull] using (List.mem_filter.mp hi_full).2
            simp only [a, tribesBool, decide_eq_true_eq] at h1
            obtain ⟨j, hj⟩ := h1
            exact ⟨j, fun k => by rw [hx_mat si.1 si.2 k j]; exact hj k⟩
          obtain ⟨T, hT, hTev⟩ := (colWChoices_spec h w H x).2.mpr hcols_sat
          refine ⟨T, List.mem_append_left _ ?_, hTev⟩
          exact List.mem_flatMap.mpr ⟨H, hH_mem, hT⟩
  cases h1 : (aggmwDNF h w).eval x <;> cases h2 : aggmwF h w x
  · rfl
  · exact absurd (hev_iff.mpr h2) (by simp [h1])
  · exact absurd (hev_iff.mp h1) (by simp [h2])
  · rfl

/-- Conditional Step-2 pointer perturbation helper (`Theorem 14` Step 2). -/
def step2WTable {h w : ℕ} (a : Fin w → Fin (2 * h) → Bool)
    (p : Fin w → (Fin (2 * h) → Bool) → Bool) (s₀ : Fin w) :
    Fin w → (Fin (2 * h) → Bool) → Bool :=
  if wWeight a = h * w ∧ vecXor (fun s => p s (a s)) = false then
    Function.update p s₀ (Function.update (p s₀) (a s₀) (!(p s₀ (a s₀))))
  else p

/-- Definition of the `w`-XOR adversarial distribution `aggmwDist h w` (`§2.5`). -/
noncomputable def aggmwDist (h w : ℕ) (hw : 1 ≤ w) : ProbDist (Fin (aggmwSize h w) → Bool) :=
  letI : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  mapProbDist
    (fun Aps : AGGMInputW h w × Fin w =>
      let a : Fin w → Fin (2 * h) → Bool :=
        fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Aps.1.1 s i)
      aggmwInputEquiv h w (Aps.1.1, step2WTable a Aps.1.2 Aps.2))
    (prodJoint (unifProbDist (AGGMInputW h w)) (unifProbDist (Fin w)))

/-- Split pointer tables `p : Fin w → (Fin m → Bool) → Bool` into diagonal bits `(p s (a s))`
and independent off-diagonal bits `{ b // b ≠ a s }`. -/
def splitWTable {m w : ℕ} (a : Fin w → Fin m → Bool) :
    (Fin w → (Fin m → Bool) → Bool) ≃
      (Fin w → Bool) × (∀ s : Fin w, { b : Fin m → Bool // b ≠ a s } → Bool) where
  toFun p := (fun s => p s (a s), fun s b => p s b.1)
  invFun qr s b := if hb : b = a s then qr.1 s else qr.2 s ⟨b, hb⟩
  left_inv p := by
    funext s b
    by_cases hb : b = a s
    · subst hb; simp
    · simp [hb]
  right_inv qr := by
    ext s b
    · simp
    · simp [b.2]

/-- Under `step2WTable`, off-diagonal entries `b ≠ a s` remain strictly unchanged, while when
`wWeight a = h * w`, the diagonal vector equals `oddParityStep2 w ((fun s => p s (a s)), s₀)`. -/
theorem splitWTable_step2WTable {h w : ℕ} (a : Fin w → Fin (2 * h) → Bool)
    (p : Fin w → (Fin (2 * h) → Bool) → Bool) (s₀ : Fin w) :
    (splitWTable a (step2WTable a p s₀)).2 = (splitWTable a p).2 ∧
      (wWeight a = h * w →
        (splitWTable a (step2WTable a p s₀)).1 = oddParityStep2 w (fun s => p s (a s), s₀)) ∧
      (wWeight a ≠ h * w → (splitWTable a (step2WTable a p s₀)).1 = fun s => p s (a s)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext s b
    unfold step2WTable
    split_ifs with hcond
    · by_cases hs : s = s₀
      · subst hs; simp [splitWTable, Function.update_self, Function.update_of_ne b.2]
      · simp [splitWTable, Function.update_of_ne hs]
    · rfl
  · intro hwt
    funext s
    unfold step2WTable oddParityStep2 splitWTable
    dsimp only
    by_cases hxor : vecXor (fun s => p s (a s)) = true
    · simp [hwt, hxor]
    · have hxf : vecXor (fun s => p s (a s)) = false := Bool.eq_false_of_not_eq_true hxor
      simp only [hwt, hxf, and_self, ↓reduceIte, Bool.false_eq_true]
      by_cases hs : s = s₀
      · subst hs; simp
      · simp [Function.update_of_ne hs]
  · intro hne
    funext s
    unfold step2WTable splitWTable
    simp [hne]

/-- Pushforward of uniform `(p, s₀)` under `splitWTable a (step2WTable a p s₀)` when
`wWeight a = h * w` equals `prodJoint (oddParityDist w) (unifProbDist _)`. -/
theorem map_splitWTable_step2_eq_prod {h w : ℕ} (hw : 1 ≤ w)
    (a : Fin w → Fin (2 * h) → Bool) [Nonempty (Fin w)]
    [DecidableEq (∀ s : Fin w, { b : Fin (2 * h) → Bool // b ≠ a s } → Bool)]
    (hwt : wWeight a = h * w) :
    mapProbDist (fun ps : (Fin w → (Fin (2 * h) → Bool) → Bool) × Fin w =>
        splitWTable a (step2WTable a ps.1 ps.2))
      (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool)) (unifProbDist (Fin w))) =
      prodJoint (oddParityDist w hw)
        (unifProbDist (∀ s : Fin w, { b : Fin (2 * h) → Bool // b ≠ a s } → Bool)) := by
  let Off := ∀ s : Fin w, { b : Fin (2 * h) → Bool // b ≠ a s } → Bool
  let rearrEquiv : ((Fin w → Bool) × Off) × Fin w ≃ ((Fin w → Bool) × Fin w) × Off :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun r => ((r.1.1, r.2), r.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let bigEquiv : (Fin w → (Fin (2 * h) → Bool) → Bool) × Fin w ≃
      ((Fin w → Bool) × Fin w) × Off :=
    (Equiv.prodCongr (splitWTable a) (Equiv.refl (Fin w))).trans rearrEquiv
  let fBase : ((Fin w → Bool) × Fin w) × Off → (Fin w → Bool) × Off :=
    fun r => (oddParityStep2 w r.1, r.2)
  have hcomp : ∀ ps : (Fin w → (Fin (2 * h) → Bool) → Bool) × Fin w,
      splitWTable a (step2WTable a ps.1 ps.2) = fBase (bigEquiv ps) := by
    intro ⟨p, s₀⟩
    ext1
    · exact (splitWTable_step2WTable a p s₀).2.1 hwt
    · exact (splitWTable_step2WTable a p s₀).1
  have hunif : mapProbDist bigEquiv
        (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool)) (unifProbDist (Fin w))) =
      prodJoint (unifProbDist ((Fin w → Bool) × Fin w)) (unifProbDist Off) := by
    rw [← unifProbDist_prod_eq_prodJoint, mapProbDist_equiv_unif bigEquiv,
      unifProbDist_prod_eq_prodJoint]
  ext qr
  have hmap1 :
      (mapProbDist (fun ps => splitWTable a (step2WTable a ps.1 ps.2))
          (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool))
            (unifProbDist (Fin w)))).p qr =
        (mapProbDist fBase (mapProbDist bigEquiv
          (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool))
            (unifProbDist (Fin w))))).p qr := by
    unfold mapProbDist
    dsimp only
    have heq2 :
        (∑ r : ((Fin w → Bool) × Fin w) × Off,
            if fBase r = qr then ∑ x, if bigEquiv x = r then
              (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool))
                (unifProbDist (Fin w))).p x else 0 else 0) =
          ∑ x, if fBase (bigEquiv x) = qr then
            (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool))
              (unifProbDist (Fin w))).p x else 0 := by
      have hite : ∀ r : ((Fin w → Bool) × Fin w) × Off,
          (if fBase r = qr then ∑ x, if bigEquiv x = r then
            (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool))
              (unifProbDist (Fin w))).p x else 0 else 0) =
          ∑ x, if fBase r = qr then (if bigEquiv x = r then
            (prodJoint (unifProbDist (Fin w → (Fin (2 * h) → Bool) → Bool))
              (unifProbDist (Fin w))).p x else 0) else 0 := by
        intro r; split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (bigEquiv x)]
      · simp
      · intro r _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hcomp]
    exact heq2.symm
  rw [hmap1, hunif]
  unfold oddParityDist mapProbDist prodJoint fBase
  dsimp only
  rw [Fintype.sum_prod_type]
  have hfac :
      (∑ zs : (Fin w → Bool) × Fin w, ∑ o : Off,
          if (oddParityStep2 w zs, o) = qr then
            (unifProbDist ((Fin w → Bool) × Fin w)).p zs * (unifProbDist Off).p o else 0) =
        (∑ zs : (Fin w → Bool) × Fin w,
            if oddParityStep2 w zs = qr.1 then (unifProbDist ((Fin w → Bool) × Fin w)).p zs else 0) *
          (unifProbDist Off).p qr.2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun zs _ => ?_
    rw [Finset.sum_eq_single qr.2]
    · by_cases h1 : oddParityStep2 w zs = qr.1
      · simp [h1, Prod.ext_iff]
      · simp [h1, Prod.ext_iff]
    · intro o _ hne
      have : ¬ (oddParityStep2 w zs, o) = qr := fun h => hne (congrArg Prod.snd h)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact hfac

/-- Advantage lower bound for `aggmwDist h w` vs uniform (`§2.5`):
when `1 ≤ h, 1 ≤ w` and `2 * h * w ≤ 2 ^ (2 * h)`,
`1 / (8 * √(h * w)) ≤ Pr_{aggmwDist}[aggmwF = 1] - Pr_U[aggmwF = 1]`. -/
theorem aggmw_advantage_lb {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (hhw : 2 * (h * w) ≤ 2 ^ (2 * h)) :
    1 / (8 * Real.sqrt ((h * w : ℕ) : ℝ)) ≤
      probEvent (aggmwDist h w hw) (fun x => aggmwF h w x = true) -
        probEvent (unifProbDist (Fin (aggmwSize h w) → Bool)) (fun u => aggmwF h w u = true) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let m := 2 * h
  let r := tribesCols m
  let H := h * w
  have hh_pos : 1 ≤ H := Nat.mul_pos hh hw
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  let aOf : (Fin w → Fin m → Fin m → Fin r → Bool) → (Fin w → Fin m → Bool) :=
    fun A s i => tribesBool m r (A s i)
  have hxor_half : probEvent (unifProbDist (Fin w → Bool)) (fun v => vecXor v = true) = 1 / 2 := by
    let flip0 : (Fin w → Bool) ≃ (Fin w → Bool) :=
      { toFun := fun v => Function.update v ⟨0, hw⟩ (!(v ⟨0, hw⟩))
        invFun := fun v => Function.update v ⟨0, hw⟩ (!(v ⟨0, hw⟩))
        left_inv := fun v => by
          funext s
          by_cases hs : s = ⟨0, hw⟩
          · subst hs; simp
          · simp [Function.update_of_ne hs]
        right_inv := fun v => by
          funext s
          by_cases hs : s = ⟨0, hw⟩
          · subst hs; simp
          · simp [Function.update_of_ne hs] }
    have hnot_eq : probEvent (unifProbDist (Fin w → Bool)) (fun v => vecXor v = false) =
        probEvent (unifProbDist (Fin w → Bool)) (fun v => vecXor v = true) := by
      unfold probEvent
      symm
      refine Fintype.sum_equiv flip0 _ _ fun v => ?_
      have hfl : vecXor (flip0 v) = !(vecXor v) := vecXor_update_flip v ⟨0, hw⟩
      have hunif_v : (unifProbDist (Fin w → Bool)).p (flip0 v) =
          (unifProbDist (Fin w → Bool)).p v := rfl
      cases hv : vecXor v <;> simp [hfl, hv, hunif_v]
    have hcompl := probEvent_not (unifProbDist (Fin w → Bool)) (fun v => vecXor v = true)
    have hneg_eq : probEvent (unifProbDist (Fin w → Bool)) (fun v => ¬ vecXor v = true) =
        probEvent (unifProbDist (Fin w → Bool)) (fun v => vecXor v = false) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hv : vecXor v <;> simp [hv]
    linarith
  have hdiff_eq :
      probEvent (aggmwDist h w hw) (fun x => aggmwF h w x = true) -
          probEvent (unifProbDist (Fin (aggmwSize h w) → Bool)) (fun u => aggmwF h w u = true) =
        (1 / 2 : ℝ) * probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool))
          (fun A => wWeight (aOf A) = H) := by
    have hD : probEvent (aggmwDist h w hw) (fun x => aggmwF h w x = true) =
        probEvent (prodJoint (unifProbDist (AGGMInputW h w)) (unifProbDist (Fin w)))
          (fun Aps => mAddrW h w (aOf Aps.1.1) (step2WTable (aOf Aps.1.1) Aps.1.2 Aps.2) = true) := by
      unfold aggmwDist
      rw [probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun Aps _ => ?_
      dsimp only
      dsimp only [aOf, m, r]
      have hiff : aggmwF h w (aggmwInputEquiv h w (Aps.1.1, step2WTable
            (fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Aps.1.1 s i)) Aps.1.2 Aps.2)) =
          true ↔ mAddrW h w (fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Aps.1.1 s i))
            (step2WTable (fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Aps.1.1 s i))
              Aps.1.2 Aps.2) = true := by
        unfold aggmwF
        rw [(aggmwInputEquiv h w).symm_apply_apply]
      by_cases hc : aggmwF h w (aggmwInputEquiv h w (Aps.1.1, step2WTable
            (fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Aps.1.1 s i))
            Aps.1.2 Aps.2)) = true
      · have hc' := hiff.mp hc
        simp only [eq_true hc, eq_true hc', ite_true]
      · have hc' := mt hiff.mpr hc
        simp only [eq_false hc, eq_false hc', ite_false]
    have hU : probEvent (unifProbDist (Fin (aggmwSize h w) → Bool)) (fun u => aggmwF h w u = true) =
        probEvent (unifProbDist (AGGMInputW h w))
          (fun Ap => mAddrW h w (aOf Ap.1) Ap.2 = true) := by
      rw [← mapProbDist_equiv_unif (aggmwInputEquiv h w), probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun Ap _ => ?_
      dsimp only [aOf, m, r]
      have hiff : aggmwF h w (aggmwInputEquiv h w Ap) = true ↔
          mAddrW h w (fun s i => tribesBool (2 * h) (tribesCols (2 * h)) (Ap.1 s i)) Ap.2 = true := by
        unfold aggmwF
        rw [(aggmwInputEquiv h w).symm_apply_apply]
      by_cases hc : aggmwF h w (aggmwInputEquiv h w Ap) = true
      · have hc' := hiff.mp hc
        simp only [eq_true hc, eq_true hc', ite_true]
      · have hc' := mt hiff.mpr hc
        simp only [eq_false hc, eq_false hc', ite_false]
    let P_ps := prodJoint (unifProbDist (Fin w → (Fin m → Bool) → Bool)) (unifProbDist (Fin w))
    let evalD : (Fin w → Fin m → Fin m → Fin r → Bool) → ℝ := fun A =>
      probEvent P_ps (fun ps => mAddrW h w (aOf A) (step2WTable (aOf A) ps.1 ps.2) = true)
    let evalU : (Fin w → Fin m → Fin m → Fin r → Bool) → ℝ := fun A =>
      probEvent (unifProbDist (Fin w → (Fin m → Bool) → Bool))
        (fun p => mAddrW h w (aOf A) p = true)
    have hD_sum : probEvent (aggmwDist h w hw) (fun x => aggmwF h w x = true) =
        ∑ A : Fin w → Fin m → Fin m → Fin r → Bool,
          (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A * evalD A := by
      rw [hD, unifProbDist_prod_eq_prodJoint]
      unfold evalD P_ps probEvent prodJoint
      dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₀ _ => ?_
      split_ifs <;> ring
    have hU_sum : probEvent (unifProbDist (Fin (aggmwSize h w) → Bool)) (fun u => aggmwF h w u = true) =
        ∑ A : Fin w → Fin m → Fin m → Fin r → Bool,
          (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A * evalU A := by
      rw [hU, unifProbDist_prod_eq_prodJoint]
      unfold evalU probEvent prodJoint
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hD_sum, hU_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ A : Fin w → Fin m → Fin m → Fin r → Bool,
        (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A * evalD A -
          (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A * evalU A =
        (1 / 2 : ℝ) *
          (if wWeight (aOf A) = H
            then (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A else 0) := by
      intro A
      by_cases hwt : wWeight (aOf A) = H
      · have hevD : evalD A = 1 := by
          unfold evalD probEvent
          have hall : ∀ ps : (Fin w → (Fin m → Bool) → Bool) × Fin w,
              mAddrW h w (aOf A) (step2WTable (aOf A) ps.1 ps.2) = true := by
            intro ⟨p, s₀⟩
            unfold mAddrW
            change (if wWeight (aOf A) < H then false else if wWeight (aOf A) = H then
              vecXor (fun s => step2WTable (aOf A) p s₀ s (aOf A s)) else true) = true
            simp only [hwt, lt_self_iff_false, ↓reduceIte]
            have hdiag : (fun s => step2WTable (aOf A) p s₀ s (aOf A s)) =
                oddParityStep2 w (fun s => p s (aOf A s), s₀) :=
              (splitWTable_step2WTable (aOf A) p s₀).2.1 hwt
            rw [hdiag]
            exact vecXor_oddParityStep2 _
          simp_rw [fun ps => eq_true (hall ps), ite_true]
          exact P_ps.sum_one
        have hevU : evalU A = 1 / 2 := by
          unfold evalU
          let _instDec : DecidableEq (∀ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s } → Bool) :=
            Classical.decEq _
          have hmap_u : mapProbDist (splitWTable (aOf A))
                (unifProbDist (Fin w → (Fin m → Bool) → Bool)) =
              prodJoint (unifProbDist (Fin w → Bool))
                (unifProbDist (∀ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s } → Bool)) := by
            rw [mapProbDist_equiv_unif (splitWTable (aOf A)), unifProbDist_prod_eq_prodJoint]
          have hcong : probEvent (unifProbDist (Fin w → (Fin m → Bool) → Bool))
                (fun p => mAddrW h w (aOf A) p = true) =
              probEvent (mapProbDist (splitWTable (aOf A))
                  (unifProbDist (Fin w → (Fin m → Bool) → Bool)))
                (fun qr => vecXor qr.1 = true) := by
            rw [probEvent_mapProbDist]
            unfold probEvent
            refine Finset.sum_congr rfl fun p _ => ?_
            have hiff : mAddrW h w (aOf A) p = true ↔ vecXor (splitWTable (aOf A) p).1 = true := by
              unfold mAddrW splitWTable
              change (if wWeight (aOf A) < H then false
                else if wWeight (aOf A) = H then vecXor (fun s => p s (aOf A s)) else true) = true ↔ _
              simp [hwt]
            by_cases hc : mAddrW h w (aOf A) p = true
            · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
            · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
          rw [hcong, hmap_u, ← probEvent_fstMargin _ (fun v => vecXor v = true), fstMargin_prodJoint]
          exact hxor_half
        simp only [hwt, ↓reduceIte]
        rw [hevD, hevU]
        ring
      · have hsame : evalD A = evalU A := by
          unfold evalD evalU P_ps probEvent prodJoint
          dsimp only
          rw [Fintype.sum_prod_type]
          have hpt : ∀ p,
              (∑ s₀ : Fin w,
                if mAddrW h w (aOf A) (step2WTable (aOf A) p s₀) = true
                then (unifProbDist (Fin w → (Fin m → Bool) → Bool)).p p * (unifProbDist (Fin w)).p s₀
                else 0) =
              if mAddrW h w (aOf A) p = true
              then (unifProbDist (Fin w → (Fin m → Bool) → Bool)).p p else 0 := by
            intro p
            have hs_eq : ∀ s₀ : Fin w, step2WTable (aOf A) p s₀ = p := fun s₀ => by
              unfold step2WTable; simp [show wWeight (aOf A) ≠ h * w from hwt]
            simp_rw [hs_eq]
            by_cases hm : mAddrW h w (aOf A) p = true
            · simp only [hm, ↓reduceIte, ← Finset.mul_sum, (unifProbDist (Fin w)).sum_one, mul_one]
            · simp [hm]
          exact Finset.sum_congr rfl fun p _ => hpt p
        rw [hsame]
        simp only [hwt, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl (fun A _ => hterm A), ← Finset.mul_sum]
    rfl
  rw [hdiff_eq]
  obtain ⟨ht_lo, _, _⟩ := tribesBool_prob_bounds hm_pos
  have hf_lo : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ≤
      probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => tribesBool m r M = false) := by
    have hnot := probEvent_not (unifProbDist (Fin m → Fin r → Bool))
      (fun M => tribesBool m r M = true)
    have heq : probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => ¬ tribesBool m r M = true) =
        probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => tribesBool m r M = false) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun M _ => ?_
      cases hM : tribesBool m r M <;> simp [hM]
    rw [← heq, hnot]
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := pow_succ' (1 / 2 : ℝ) m
    linarith [tribesBool_prob_bounds hm_pos |>.2.1]
  let flatPair : (Fin w → Fin m → Fin m → Fin r → Bool) ≃
      (Fin (2 * H) → Fin m → Fin r → Bool) :=
    { toFun := fun A q =>
        let p := finProdFinEquiv.symm (finCongr (show 2 * H = w * m by dsimp only [H, m]; ring) q)
        A p.1 p.2
      invFun := fun B s i =>
        B ((finCongr (show 2 * H = w * m by dsimp only [H, m]; ring)).symm (finProdFinEquiv (s, i)))
      left_inv := fun A => by
        funext s i
        simp only [Equiv.apply_symm_apply, finProdFinEquiv.symm_apply_apply]
      right_inv := fun B => by
        funext q
        simp only [finProdFinEquiv.apply_symm_apply, Equiv.symm_apply_apply] }
  let W := Finset.univ.filter fun a : Fin (2 * H) → Bool => hammingWeight a = H
  have hprob_flat :
      probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool))
          (fun A => wWeight (aOf A) = H) =
        probEvent (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool))
          (fun B => hammingWeight (fun q => tribesBool m r (B q)) = H) := by
    rw [← mapProbDist_equiv_unif flatPair, probEvent_mapProbDist]
    unfold probEvent
    refine Finset.sum_congr rfl fun A _ => ?_
    have hwt_eq : hammingWeight (fun q => tribesBool m r (flatPair A q)) = wWeight (aOf A) := by
      let eIdx : Fin (2 * H) ≃ Fin w × Fin m :=
        (finCongr (show 2 * H = w * m by dsimp only [H, m]; ring)).trans finProdFinEquiv.symm
      let eSub : { q : Fin (2 * H) // tribesBool m r (flatPair A q) = true } ≃
          (Σ s : Fin w, { i : Fin m // aOf A s i = true }) :=
        { toFun := fun ⟨q, hq⟩ => ⟨(eIdx q).1, ⟨(eIdx q).2, hq⟩⟩
          invFun := fun ⟨s, ⟨i, hi⟩⟩ => ⟨eIdx.symm (s, i), by
            have hid : flatPair A (eIdx.symm (s, i)) = A s i := by
              change A ((finProdFinEquiv.symm (finProdFinEquiv (s, i))).1)
                ((finProdFinEquiv.symm (finProdFinEquiv (s, i))).2) = A s i
              rw [finProdFinEquiv.symm_apply_apply]
            change tribesBool m r (flatPair A (eIdx.symm (s, i))) = true
            rw [hid]
            exact hi⟩
          left_inv := fun ⟨q, _⟩ => Subtype.ext (eIdx.symm_apply_apply q)
          right_inv := fun ⟨s, ⟨i, _⟩⟩ => by
            ext1
            · simp [eIdx.apply_symm_apply]
            · simp [eIdx.apply_symm_apply] }
      change (Finset.univ.filter fun q : Fin (2 * H) => tribesBool m r (flatPair A q) = true).card =
        wWeight (aOf A)
      rw [← Fintype.card_subtype, Fintype.card_congr eSub, Fintype.card_sigma]
      unfold wWeight hammingWeight
      simp only [Fintype.card_subtype]
      refine Finset.sum_congr rfl fun s _ => congrArg Finset.card (by ext i; simp)
    simp [hwt_eq]
  rw [hprob_flat]
  have hpoint : ∀ a : Fin (2 * H) → Bool, hammingWeight a = H →
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H) ≤
        probEvent (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool))
          (fun B => ∀ q : Fin (2 * H), tribesBool m r (B q) = a q) := by
    intro a ha
    rw [unifProbDist_fin_eq_prodSeq, probEvent_prodSeq_forall (2 * H)
      (fun _ => unifProbDist (Fin m → Fin r → Bool))
      (fun q M => tribesBool m r M = a q)]
    let f_lo : Fin (2 * H) → ℝ := fun q =>
      if a q = true then (1 / 2 : ℝ) else (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m)
    have hf_nn : ∀ q ∈ (Finset.univ : Finset (Fin (2 * H))), 0 ≤ f_lo q := fun q _ => by
      dsimp only [f_lo]
      split_ifs
      · positivity
      · have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    have hf_le : ∀ q ∈ (Finset.univ : Finset (Fin (2 * H))),
        f_lo q ≤ probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => tribesBool m r M = a q) := fun q _ => by
      dsimp only [f_lo]
      cases hq : a q
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf_lo
      · simp only [↓reduceIte]; exact ht_lo
    have hprod_le : ∏ q : Fin (2 * H), f_lo q ≤
        ∏ q : Fin (2 * H), probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => tribesBool m r M = a q) :=
      prod_le_prod_nonneg Finset.univ f_lo _ hf_nn hf_le
    let S1 := Finset.univ.filter fun q : Fin (2 * H) => a q = true
    let S0 := Finset.univ.filter fun q : Fin (2 * H) => ¬ a q = true
    have hS1 : S1.card = H := ha
    have hS0 : S0.card = H := by
      have hc := Finset.card_filter_add_card_filter_not (fun q : Fin (2 * H) => a q = true)
        (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      change S1.card + S0.card = 2 * H at hc
      omega
    have hprod_eq : ∏ q : Fin (2 * H), f_lo q =
        (1 / 2 : ℝ) ^ (2 * H) * (1 - (1 / 2 : ℝ) ^ m) ^ H := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin (2 * H) => a q = true)]
      have p1 : (∏ q ∈ Finset.univ.filter (fun q : Fin (2 * H) => a q = true), f_lo q) =
          (1 / 2 : ℝ) ^ H := by
        rw [Finset.prod_congr rfl (fun q hq =>
            show f_lo q = 1 / 2 by simp [f_lo, (Finset.mem_filter.mp hq).2]),
          Finset.prod_const]
        exact congrArg ((1 / 2 : ℝ) ^ ·) hS1
      have p0 : (∏ q ∈ Finset.univ.filter (fun q : Fin (2 * H) => ¬ a q = true), f_lo q) =
          ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m)) ^ H := by
        rw [Finset.prod_congr rfl (fun q hq => by
            have hnt : ¬ a q = true := (Finset.mem_filter.mp hq).2
            show f_lo q = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m)
            simp [f_lo, hnt]),
          Finset.prod_const]
        exact congrArg (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ m)) ^ ·) hS0
      change (∏ q ∈ S1, f_lo q) * (∏ q ∈ S0, f_lo q) = _
      rw [p1, p0, mul_pow, ← mul_assoc, ← pow_add, show H + H = 2 * H by ring]
    have hbern : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ m) ^ H := by
      have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      have hx1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb := real_one_sub_pow_ge hx0 hx1 H
      have hhwR : (2 * (H : ℝ)) * (1 / 2 : ℝ) ^ m ≤ 1 := by
        have hnatR : (2 * (H : ℝ)) ≤ (2 : ℝ) ^ m := by exact_mod_cast hhw
        have hpow2 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        calc
          (2 * (H : ℝ)) * (1 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right hnatR hx0
          _ = 1 := hpow2
      linarith
    have hlast : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H) ≤
        (1 / 2 : ℝ) ^ (2 * H) * (1 - (1 / 2 : ℝ) ^ m) ^ H := by
      calc
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H) = (1 / 2 : ℝ) ^ (2 * H) * (1 / 2 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (2 * H) * (1 - (1 / 2 : ℝ) ^ m) ^ H :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
    exact (hlast.trans hprod_eq.symm.le).trans hprod_le
  have hsum_eq :
      probEvent (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool))
          (fun B => hammingWeight (fun q => tribesBool m r (B q)) = H) =
        ∑ a ∈ W, probEvent (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool))
          (fun B => ∀ q : Fin (2 * H), tribesBool m r (B q) = a q) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    dsimp only
    by_cases hB : hammingWeight (fun q => tribesBool m r (B q)) = H
    · have hmem : (fun q => tribesBool m r (B q)) ∈ W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
      have hsumW : (∑ a ∈ W, if ∀ q : Fin (2 * H), tribesBool m r (B q) = a q
          then (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool)).p B else 0) =
          (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool)).p B := by
        rw [Finset.sum_eq_single (fun q => tribesBool m r (B q))]
        · simp
        · intro a _ hne
          have hf : ¬ ∀ q, tribesBool m r (B q) = a q := fun h => hne (funext h).symm
          simp [hf]
        · intro hnot; exact absurd hmem hnot
      have hleft : (if hammingWeight (fun q => tribesBool m r (B q)) = H
          then (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool)).p B else 0) =
          (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool)).p B := by simp [hB]
      exact hleft.trans hsumW.symm
    · have hzero : ∀ a ∈ W, (if ∀ q : Fin (2 * H), tribesBool m r (B q) = a q
          then (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool)).p B else 0) = 0 := by
        intro a ha
        have hf : ¬ ∀ q, tribesBool m r (B q) = a q := by
          intro h; have heq := funext h; rw [← heq] at ha; exact hB (Finset.mem_filter.mp ha).2
        simp [hf]
      have hleft0 : (if hammingWeight (fun q => tribesBool m r (B q)) = H
          then (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool)).p B else 0) = 0 := by simp [hB]
      exact hleft0.trans (Finset.sum_eq_zero hzero).symm
  have hW_card : W.card = Nat.choose (2 * H) H := by
    have hprob := unif_hammingWeight_prob (2 * H) H
    unfold probEvent unifProbDist at hprob
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool] at hprob
    change (W.card : ℝ) * ((2 ^ (2 * H) : ℕ) : ℝ)⁻¹ = (Nat.choose (2 * H) H : ℝ) / (2 ^ (2 * H) : ℝ) at hprob
    have h2pos : (0 : ℝ) < (2 ^ (2 * H) : ℝ) := by positivity
    rw [div_eq_mul_inv] at hprob
    push_cast at hprob
    exact_mod_cast mul_right_cancel₀ (inv_ne_zero h2pos.ne') hprob
  have hprob_ge : (Nat.choose (2 * H) H : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H)) ≤
      probEvent (unifProbDist (Fin (2 * H) → Fin m → Fin r → Bool))
        (fun B => hammingWeight (fun q => tribesBool m r (B q)) = H) := by
    rw [hsum_eq]
    calc
      (Nat.choose (2 * H) H : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H))
          = ∑ _a ∈ W, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H) := by
            rw [Finset.sum_const, nsmul_eq_mul, hW_card]
      _ ≤ ∑ a ∈ W, _ := Finset.sum_le_sum fun a ha => hpoint a (Finset.mem_filter.mp ha).2
  have hcb_R : (4 ^ (2 * H) : ℝ) ≤ 4 * (H : ℝ) * (Nat.choose (2 * H) H : ℝ) ^ 2 := by
    have h16 : (16 : ℕ) ^ H = 4 ^ (2 * H) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]
    have hnat := central_binom_bound hh_pos
    rw [h16] at hnat
    exact_mod_cast hnat
  have hsq_le : ((1 : ℝ) / (2 * Real.sqrt (H : ℝ))) ^ 2 ≤
      ((Nat.choose (2 * H) H : ℝ) * (1 / 2 : ℝ) ^ (2 * H)) ^ 2 := by
    have hH_nn : (0 : ℝ) ≤ (H : ℝ) := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt hH_nn, one_pow]
    have hpow2 : ((1 / 2 : ℝ) ^ (2 * H)) ^ 2 = ((4 : ℝ) ^ (2 * H))⁻¹ := by
      rw [← pow_mul, mul_comm (2 * H) 2, pow_mul]; norm_num; rw [← inv_pow]; congr 1; norm_num
    rw [mul_pow, hpow2, ← div_eq_mul_inv, one_div, le_div_iff₀ (by positivity),
      mul_comm _ ((4 : ℝ) ^ (2 * H)), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h4eq : (2 : ℝ) ^ 2 * (H : ℝ) = 4 * (H : ℝ) := by norm_num
    rw [h4eq]
    linarith
  have hbin_ge : 1 / (2 * Real.sqrt (H : ℝ)) ≤ (Nat.choose (2 * H) H : ℝ) * (1 / 2 : ℝ) ^ (2 * H) := by
    nlinarith [sq_nonneg ((Nat.choose (2 * H) H : ℝ) * (1 / 2 : ℝ) ^ (2 * H) -
      1 / (2 * Real.sqrt (H : ℝ))),
      show (0 : ℝ) ≤ (Nat.choose (2 * H) H : ℝ) * (1 / 2 : ℝ) ^ (2 * H) by positivity]
  calc
    1 / (8 * Real.sqrt (H : ℝ))
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / (2 * Real.sqrt (H : ℝ)))) := by ring
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((Nat.choose (2 * H) H : ℝ) * (1 / 2 : ℝ) ^ (2 * H))) := by
        nlinarith
    _ = (1 / 2 : ℝ) * ((Nat.choose (2 * H) H : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * H))) := by ring
    _ ≤ (1 / 2 : ℝ) * _ := mul_le_mul_of_nonneg_left hprob_ge (by norm_num)

/-- **Lemma 14 Independence (`aggmwDist_indep_lemma`, `[AGGM25-E5]`):**
For `1 ≤ h, 1 ≤ w`, and `k ≤ 2 ^ (2 * h - 1)`, `aggmwDist h w` is multiplicative
`(2 * k^w * 2^{-(h * w)}, k)`-independent. -/
theorem aggmwDist_indep_lemma {h w k : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (hk : k ≤ 2 ^ (2 * h - 1)) :
    IsMultEpsKIndep (aggmwDist h w hw) (2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ (h * w)) k := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  intro I hI α
  let m := 2 * h
  let r := tribesCols m
  let H := h * w
  let aOf : (Fin w → Fin m → Fin m → Fin r → Bool) → (Fin w → Fin m → Bool) :=
    fun A s i => tribesBool m r (A s i)
  let I_ptr (s : Fin w) : Finset (Fin m → Bool) :=
    Finset.univ.filter fun a => ptrWCoordIdx h w s a ∈ I
  let I_mat (s : Fin w) (i : Fin m) : Finset (Fin m × Fin r) :=
    Finset.univ.filter fun kj => matWCoordIdx h w s i kj.1 kj.2 ∈ I
  let E_mat (A : Fin w → Fin m → Fin m → Fin r → Bool) : Prop :=
    ∀ s : Fin w, ∀ i : Fin m, ∀ kj ∈ I_mat s i, A s i kj.1 kj.2 = α (matWCoordIdx h w s i kj.1 kj.2)
  let BadA (A : Fin w → Fin m → Fin m → Fin r → Bool) : Prop :=
    E_mat A ∧ wWeight (aOf A) = H ∧ ∀ s : Fin w, aOf A s ∈ I_ptr s
  have hcard : (∑ s : Fin w, ∑ i : Fin m, (I_mat s i).card) + (∑ s : Fin w, (I_ptr s).card) =
      I.card := by
    let eI : { u : Fin (aggmwSize h w) // u ∈ I } ≃
        ({ p : (Fin w × Fin m) × (Fin m × Fin r) // p.2 ∈ I_mat p.1.1 p.1.2 } ⊕
          { q : Fin w × (Fin m → Bool) // q.2 ∈ I_ptr q.1 }) :=
      { toFun := fun ⟨u, hu⟩ =>
          let m1 := (w * m) * (m * r)
          if hlt : u.val < m1 then
            let p1 := finProdFinEquiv.symm ⟨u.val, hlt⟩
            let p0 := finProdFinEquiv.symm p1.1
            let p2 := finProdFinEquiv.symm p1.2
            have heq : matWCoordIdx h w p0.1 p0.2 p2.1 p2.2 = u := by
              ext
              change (finProdFinEquiv (finProdFinEquiv (p0.1, p0.2),
                finProdFinEquiv (p2.1, p2.2))).val = u.val
              rw [finProdFinEquiv.apply_symm_apply p1.1, finProdFinEquiv.apply_symm_apply p1.2,
                finProdFinEquiv.apply_symm_apply ⟨u.val, hlt⟩]
            Sum.inl ⟨((p0.1, p0.2), p2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩⟩
          else
            have hlt_tot : u.val < m1 + w * 2 ^ m := by
              simpa [m1, m, r, aggmwSize] using u.isLt
            let q := finProdFinEquiv.symm ⟨u.val - m1, by dsimp only [m1] at hlt ⊢; omega⟩
            let a := (bitAddrEquiv m).symm q.2
            have heq : ptrWCoordIdx h w q.1 a = u := by
              ext
              change m1 + (finProdFinEquiv (q.1, bitAddrEquiv m a)).val = u.val
              have hq : finProdFinEquiv (q.1, bitAddrEquiv m a) = ⟨u.val - m1, by
                  dsimp only [m1] at hlt ⊢; omega⟩ := by
                dsimp only [a]; rw [Equiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
              rw [hq]
              dsimp only [m1] at hlt ⊢
              omega
            Sum.inr ⟨(q.1, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩⟩
        invFun := fun s => match s with
          | Sum.inl ⟨p, hp⟩ =>
              ⟨matWCoordIdx h w p.1.1 p.1.2 p.2.1 p.2.2, (Finset.mem_filter.mp hp).2⟩
          | Sum.inr ⟨q, hq⟩ =>
              ⟨ptrWCoordIdx h w q.1 q.2, (Finset.mem_filter.mp hq).2⟩
        left_inv := fun ⟨u, hu⟩ => by
          by_cases hlt : u.val < (w * m) * (m * r)
          · simp only [hlt, ↓reduceDIte]
            apply Subtype.ext
            ext
            dsimp only [matWCoordIdx]
            rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply,
              finProdFinEquiv.apply_symm_apply]
          · simp only [hlt, ↓reduceDIte]
            apply Subtype.ext
            ext
            dsimp only [ptrWCoordIdx]
            let rem : Fin (w * 2 ^ m) := ⟨u.val - (w * m) * (m * r), by
              have hu' := u.isLt
              unfold aggmwSize at hu'
              dsimp only [m, r] at hu' hlt ⊢
              omega⟩
            have hq : finProdFinEquiv ((finProdFinEquiv.symm rem).1,
                bitAddrEquiv m ((bitAddrEquiv m).symm (finProdFinEquiv.symm rem).2)) = rem := by
              rw [Equiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
            have hval : (finProdFinEquiv ((finProdFinEquiv.symm rem).1,
                bitAddrEquiv m ((bitAddrEquiv m).symm (finProdFinEquiv.symm rem).2))).val =
                u.val - (w * m) * (m * r) := by
              simpa [rem] using congrArg Fin.val hq
            change (w * m) * (m * r) + (finProdFinEquiv ((finProdFinEquiv.symm rem).1,
                bitAddrEquiv m ((bitAddrEquiv m).symm (finProdFinEquiv.symm rem).2))).val = u.val
            rw [hval]
            dsimp only [m, r] at hlt ⊢
            omega
        right_inv := fun s => by
          cases s with
          | inl p =>
              rcases p with ⟨⟨⟨s, i⟩, ⟨k', j⟩⟩, hp⟩
              have hlt : (matWCoordIdx h w s i k' j).val < (w * m) * (m * r) :=
                (finProdFinEquiv (finProdFinEquiv (s, i), finProdFinEquiv (k', j))).isLt
              simp only [hlt, ↓reduceDIte]
              rw [Sum.inl.injEq, Subtype.ext_iff]
              dsimp only [matWCoordIdx]
              simp only [finProdFinEquiv.symm_apply_apply]
          | inr q =>
              rcases q with ⟨⟨s, a⟩, hq⟩
              have hnlt : ¬ (ptrWCoordIdx h w s a).val < (w * m) * (m * r) := by
                dsimp only [ptrWCoordIdx, m, r]; omega
              simp only [hnlt, ↓reduceDIte]
              rw [Sum.inr.injEq, Subtype.ext_iff]
              dsimp only [ptrWCoordIdx]
              have hv_lt : (finProdFinEquiv (s, bitAddrEquiv m a)).val < w * 2 ^ (2 * h) := by
                simpa [m] using (finProdFinEquiv (s, bitAddrEquiv m a)).isLt
              have hv : (⟨(w * m) * (m * r) + (finProdFinEquiv (s, bitAddrEquiv m a)).val -
                  (w * m) * (m * r), by omega⟩ :
                  Fin (w * 2 ^ (2 * h))) = finProdFinEquiv (s, bitAddrEquiv (2 * h) a) := by
                apply Fin.ext
                change (w * m) * (m * r) + (finProdFinEquiv (s, bitAddrEquiv m a)).val -
                    (w * m) * (m * r) = (finProdFinEquiv (s, bitAddrEquiv m a)).val
                exact Nat.add_sub_cancel_left _ _
              rw [hv]
              dsimp only [m]
              simp only [finProdFinEquiv.symm_apply_apply, Equiv.symm_apply_apply] }
    have hcc := Fintype.card_congr eI
    have h1 : Fintype.card { p : (Fin w × Fin m) × (Fin m × Fin r) // p.2 ∈ I_mat p.1.1 p.1.2 } =
        ∑ s : Fin w, ∑ i : Fin m, (I_mat s i).card := by
      let eM : { p : (Fin w × Fin m) × (Fin m × Fin r) // p.2 ∈ I_mat p.1.1 p.1.2 } ≃
          (Σ si : Fin w × Fin m, { kj : Fin m × Fin r // kj ∈ I_mat si.1 si.2 }) :=
        { toFun := fun ⟨⟨si, kj⟩, hp⟩ => ⟨si, ⟨kj, hp⟩⟩
          invFun := fun ⟨si, ⟨kj, hp⟩⟩ => ⟨(si, kj), hp⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr eM, Fintype.card_sigma, Fintype.sum_prod_type]
      simp [Fintype.card_coe]
    have h2 : Fintype.card { q : Fin w × (Fin m → Bool) // q.2 ∈ I_ptr q.1 } =
        ∑ s : Fin w, (I_ptr s).card := by
      let eP : { q : Fin w × (Fin m → Bool) // q.2 ∈ I_ptr q.1 } ≃
          (Σ s : Fin w, { a : Fin m → Bool // a ∈ I_ptr s }) :=
        { toFun := fun ⟨⟨s, a⟩, hp⟩ => ⟨s, ⟨a, hp⟩⟩
          invFun := fun ⟨s, ⟨a, hp⟩⟩ => ⟨(s, a), hp⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_sigma]
      simp [Fintype.card_coe]
    simpa [Fintype.card_sum, Fintype.card_coe, h1, h2] using hcc.symm
  have hE_prob : probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat =
      (1 / 2 : ℝ) ^ (∑ s : Fin w, ∑ i : Fin m, (I_mat s i).card) := by
    let eW : (Fin w → Fin m → Fin m → Fin r → Bool) ≃ (Fin w × Fin m → Fin m → Fin r → Bool) :=
      { toFun := fun A si => A si.1 si.2
        invFun := fun B s i => B (s, i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat =
        probEvent (unifProbDist (Fin w × Fin m → Fin m → Fin r → Bool))
          (fun B => ∀ si : Fin w × Fin m, ∀ kj ∈ I_mat si.1 si.2,
            B si kj.1 kj.2 = α (matWCoordIdx h w si.1 si.2 kj.1 kj.2)) := by
      rw [← mapProbDist_equiv_unif eW, probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun A _ => ?_
      simp [E_mat, eW, Prod.forall]
    let eWM : (Fin w × Fin m → Fin m → Fin r → Bool) ≃
        (Fin (w * m) → (Fin m × Fin r → Bool)) :=
      { toFun := fun B q kj => B (finProdFinEquiv.symm q) kj.1 kj.2
        invFun := fun C si k j => C (finProdFinEquiv si) (k, j)
        left_inv := fun B => by funext si k j; simp [finProdFinEquiv.symm_apply_apply]
        right_inv := fun C => by
          funext q kj
          dsimp only
          rw [finProdFinEquiv.apply_symm_apply, Prod.mk.eta] }
    rw [h1, ← mapProbDist_equiv_unif eWM.symm, probEvent_mapProbDist]
    have hcong : probEvent (unifProbDist (Fin (w * m) → Fin m × Fin r → Bool))
          (fun C => ∀ si : Fin w × Fin m, ∀ kj ∈ I_mat si.1 si.2,
            eWM.symm C si kj.1 kj.2 = α (matWCoordIdx h w si.1 si.2 kj.1 kj.2)) =
        probEvent (unifProbDist (Fin (w * m) → Fin m × Fin r → Bool))
          (fun C => ∀ q : Fin (w * m), ∀ kj ∈ I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2,
            C q kj = α (matWCoordIdx h w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj.1 kj.2)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun C _ => ?_
      have hiff :
          (∀ si : Fin w × Fin m, ∀ kj ∈ I_mat si.1 si.2,
            eWM.symm C si kj.1 kj.2 = α (matWCoordIdx h w si.1 si.2 kj.1 kj.2)) ↔
          ∀ q : Fin (w * m), ∀ kj ∈ I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2,
            C q kj = α (matWCoordIdx h w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj.1 kj.2) := by
        constructor
        · intro h q kj hkj
          have heWM_symm : ∀ (C' : Fin (w * m) → Fin m × Fin r → Bool)
              (si : Fin w × Fin m) (kj' : Fin m × Fin r),
              eWM.symm C' si kj'.1 kj'.2 = C' (finProdFinEquiv si) kj' := fun _ _ _ => rfl
          have hq := h (finProdFinEquiv.symm q) kj hkj
          rw [heWM_symm, finProdFinEquiv.apply_symm_apply] at hq
          exact hq
        · intro h si kj hkj
          have hq := h (finProdFinEquiv si) kj (by simpa [finProdFinEquiv.symm_apply_apply] using hkj)
          simpa [eWM, finProdFinEquiv.symm_apply_apply] using hq
      by_cases hc : ∀ si : Fin w × Fin m, ∀ kj ∈ I_mat si.1 si.2,
          eWM.symm C si kj.1 kj.2 = α (matWCoordIdx h w si.1 si.2 kj.1 kj.2)
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    rw [hcong, unifProbDist_fin_eq_prodSeq, probEvent_prodSeq_forall (w * m)
      (fun _ => unifProbDist (Fin m × Fin r → Bool))
      (fun q g => ∀ kj ∈ I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2,
        g kj = α (matWCoordIdx h w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj.1 kj.2))]
    have hfac : ∀ q : Fin (w * m),
        probEvent (unifProbDist (Fin m × Fin r → Bool))
          (fun g => ∀ kj ∈ I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2,
            g kj = α (matWCoordIdx h w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj.1 kj.2)) =
          (1 / 2 : ℝ) ^ (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card :=
      fun q => probEvent_unif_fun_restrict _ _
    rw [Finset.prod_congr rfl (fun q _ => hfac q), Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (Fintype.sum_equiv finProdFinEquiv.symm _ (fun si : Fin w × Fin m => (I_mat si.1 si.2).card)
      (fun _ => rfl)).trans (Fintype.sum_prod_type _)
  have hE_pos : 0 < probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat := by
    rw [hE_prob]; positivity
  let J_len := ∑ s : Fin w, (I_ptr s).card
  have hdiv_pow : (1 / 2 : ℝ) ^ J_len *
      probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat = (1 / 2 : ℝ) ^ I.card := by
    rw [hE_prob, ← pow_add, add_comm, hcard]
  let P_ps := prodJoint (unifProbDist (Fin w → (Fin m → Bool) → Bool)) (unifProbDist (Fin w))
  have hinner_bds : ∀ A : Fin w → Fin m → Fin m → Fin r → Bool, E_mat A →
      let qA := probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
        step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀))
      (if wWeight (aOf A) = H ∧ ∀ s : Fin w, aOf A s ∈ I_ptr s
        then 0 ≤ qA ∧ qA ≤ 2 * (1 / 2 : ℝ) ^ J_len
        else qA = (1 / 2 : ℝ) ^ J_len) := by
    intro A _
    dsimp only
    let S_hit : Finset (Fin w) := Finset.univ.filter fun s => aOf A s ∈ I_ptr s
    let Off := ∀ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s } → Bool
    let _decOff : DecidableEq Off := Classical.decEq Off
    let I_off (s : Fin w) : Finset { b : Fin m → Bool // b ≠ aOf A s } :=
      Finset.univ.filter fun b => b.1 ∈ I_ptr s
    have hcard_off : S_hit.card + ∑ s : Fin w, (I_off s).card = J_len := by
      let eJ : (Σ s : Fin w, { a₀ : Fin m → Bool // a₀ ∈ I_ptr s }) ≃
          ({ s : Fin w // s ∈ S_hit } ⊕ Σ s : Fin w, { b : { x // x ≠ aOf A s } // b ∈ I_off s }) :=
        { toFun := fun ⟨s, ⟨a₀, ha₀⟩⟩ =>
            if heq : a₀ = aOf A s then
              Sum.inl ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← heq]⟩⟩
            else
              Sum.inr ⟨s, ⟨⟨a₀, heq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩⟩
          invFun := fun t => match t with
            | Sum.inl ⟨s, hs⟩ => ⟨s, ⟨aOf A s, (Finset.mem_filter.mp hs).2⟩⟩
            | Sum.inr ⟨s, ⟨⟨b, _⟩, hb⟩⟩ => ⟨s, ⟨b, (Finset.mem_filter.mp hb).2⟩⟩
          left_inv := fun ⟨s, ⟨a₀, ha₀⟩⟩ => by
            by_cases heq : a₀ = aOf A s
            · simp [heq]
            · simp [heq]
          right_inv := fun t => by
            cases t with
            | inl s => simp
            | inr b => simp [b.2.1.2] }
      have hcc := Fintype.card_congr eJ
      simpa [Fintype.card_sum, Fintype.card_sigma, Fintype.card_subtype, J_len, I_off, S_hit] using
        hcc.symm
    let offTarget : Off := fun s b => α (ptrWCoordIdx h w s b.1)
    let flatOffEquiv : Off ≃ ((Σ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s }) → Bool) :=
      { toFun := fun o sb => o sb.1 sb.2
        invFun := fun f s b => f ⟨s, b⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let S_off : Finset (Σ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s }) :=
      Finset.univ.filter fun sb => sb.2 ∈ I_off sb.1
    have hS_off_card : S_off.card = ∑ s : Fin w, (I_off s).card := by
      let eSO : { sb : Σ s : Fin w, { b // b ≠ aOf A s } // sb.2 ∈ I_off sb.1 } ≃
          Σ s : Fin w, { b : { x // x ≠ aOf A s } // b ∈ I_off s } :=
        { toFun := fun ⟨⟨s, b⟩, hb⟩ => ⟨s, ⟨b, hb⟩⟩
          invFun := fun ⟨s, ⟨b, hb⟩⟩ => ⟨⟨s, b⟩, hb⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      change (Finset.univ.filter fun sb : Σ s : Fin w, { b // b ≠ aOf A s } =>
        sb.2 ∈ I_off sb.1).card = _
      rw [← Fintype.card_subtype, Fintype.card_congr eSO, Fintype.card_sigma]
      simp only [Fintype.card_subtype]
      refine Finset.sum_congr rfl fun s _ => congrArg Finset.card (by ext b; simp)
    have hoff_prob :
        probEvent (unifProbDist Off) (fun o => ∀ s : Fin w, ∀ b ∈ I_off s, o s b = α (ptrWCoordIdx h w s b.1)) =
          (1 / 2 : ℝ) ^ (∑ s : Fin w, (I_off s).card) := by
      rw [← mapProbDist_equiv_unif flatOffEquiv.symm, probEvent_mapProbDist]
      have hcong :
          probEvent (unifProbDist ((Σ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s }) → Bool))
              (fun f => ∀ s : Fin w, ∀ b ∈ I_off s, flatOffEquiv.symm f s b = α (ptrWCoordIdx h w s b.1)) =
            probEvent (unifProbDist ((Σ s : Fin w, { b : Fin m → Bool // b ≠ aOf A s }) → Bool))
              (fun f => ∀ sb ∈ S_off, f sb = α (ptrWCoordIdx h w sb.1 sb.2.1)) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun f _ => ?_
        have hiff : (∀ s, ∀ b ∈ I_off s, flatOffEquiv.symm f s b = α (ptrWCoordIdx h w s b.1)) ↔
            ∀ sb ∈ S_off, f sb = α (ptrWCoordIdx h w sb.1 sb.2.1) := by
          constructor
          · intro h ⟨s, b⟩ hsb; exact h s b (Finset.mem_filter.mp hsb).2
          · intro h s b hb; exact h ⟨s, b⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        by_cases hc : ∀ s, ∀ b ∈ I_off s, flatOffEquiv.symm f s b = α (ptrWCoordIdx h w s b.1)
        · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
        · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
      rw [hcong, probEvent_unif_fun_restrict, hS_off_card]
    by_cases hwt : wWeight (aOf A) = H
    · have hmap := @map_splitWTable_step2_eq_prod h w hw (aOf A) ⟨⟨0, hw⟩⟩ (Classical.decEq _) hwt
      have hsplit_prob :
          probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
              step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) =
            probEvent (oddParityDist w hw)
                (fun v => ∀ s ∈ S_hit, v s = α (ptrWCoordIdx h w s (aOf A s))) *
              probEvent (unifProbDist Off)
                (fun o => ∀ s : Fin w, ∀ b ∈ I_off s, o s b = α (ptrWCoordIdx h w s b.1)) := by
        have h1 :
            probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
                step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) =
              probEvent (prodJoint (oddParityDist w hw) (unifProbDist Off))
                (fun vo => (∀ s ∈ S_hit, vo.1 s = α (ptrWCoordIdx h w s (aOf A s))) ∧
                  (∀ s : Fin w, ∀ b ∈ I_off s, vo.2 s b = α (ptrWCoordIdx h w s b.1))) := by
          rw [← hmap, probEvent_mapProbDist]
          unfold probEvent
          refine Finset.sum_congr rfl fun ps _ => ?_
          dsimp only [P_ps, m]
          have hiff :
              (∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
                step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) ↔
              ((∀ s ∈ S_hit, (splitWTable (aOf A) (step2WTable (aOf A) ps.1 ps.2)).1 s =
                  α (ptrWCoordIdx h w s (aOf A s))) ∧
                (∀ s : Fin w, ∀ b ∈ I_off s, (splitWTable (aOf A) (step2WTable (aOf A) ps.1 ps.2)).2 s b =
                  α (ptrWCoordIdx h w s b.1))) := by
            constructor
            · intro h
              exact ⟨fun s hs => h s (aOf A s) (Finset.mem_filter.mp hs).2,
                fun s b hb => h s b.1 (Finset.mem_filter.mp hb).2⟩
            · rintro ⟨hd, ho⟩ s a₀ ha₀
              by_cases heq : a₀ = aOf A s
              · subst heq; exact hd s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩)
              · exact ho s ⟨a₀, heq⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩)
          split_ifs with hcL hcR1 hcR2
          · rfl
          · exact False.elim (hcR1 (hiff.mp hcL))
          · exact False.elim (hcL (hiff.mpr hcR2))
          · rfl
        rw [h1]
        unfold probEvent prodJoint
        dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases hP : ∀ s ∈ S_hit, v s = α (ptrWCoordIdx h w s (aOf A s)) <;>
          by_cases hQ : ∀ s : Fin w, ∀ b ∈ I_off s, o s b = α (ptrWCoordIdx h w s b.1)
        · simp only [eq_true hP, eq_true hQ, true_and, ↓reduceIte]
        · simp only [eq_true hP, eq_false hQ, true_and, ↓reduceIte, mul_zero]
        · simp only [eq_false hP, eq_true hQ, false_and, ↓reduceIte, zero_mul]
        · simp only [eq_false hP, eq_false hQ, false_and, ↓reduceIte, zero_mul]
      by_cases hall_hit : ∀ s : Fin w, aOf A s ∈ I_ptr s
      · split_ifs with hif
        · have hSh_univ : S_hit = Finset.univ := by
            ext s; simp [S_hit, hall_hit s]
          have hSh_card : S_hit.card = w := by rw [hSh_univ, Finset.card_univ, Fintype.card_fin]
          rw [hsplit_prob, hoff_prob]
          have hodd_le : probEvent (oddParityDist w hw)
              (fun v => ∀ s ∈ S_hit, v s = α (ptrWCoordIdx h w s (aOf A s))) ≤
              2 * (1 / 2 : ℝ) ^ w := by
            let β₀ : Fin w → Bool := fun s => α (ptrWCoordIdx h w s (aOf A s))
            have h1 : probEvent (oddParityDist w hw)
                (fun v => ∀ s ∈ S_hit, v s = α (ptrWCoordIdx h w s (aOf A s))) =
                (oddParityDist w hw).p β₀ := by
              unfold probEvent
              rw [Finset.sum_eq_single β₀]
              · simp [hSh_univ, β₀]
              · intro v _ hne
                have hf : ¬ ∀ s ∈ S_hit, v s = α (ptrWCoordIdx h w s (aOf A s)) := by
                  intro hv
                  exact hne (funext fun s => hv s (hSh_univ ▸ Finset.mem_univ s))
                simp [hf]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [h1, oddParityDist_p hw β₀]
            split_ifs
            · exact le_rfl
            · positivity
          refine ⟨mul_nonneg (probEvent_nonneg _ _) (by positivity), ?_⟩
          have hexp : w + ∑ s : Fin w, (I_off s).card = J_len := by
            linarith [hSh_card, hcard_off]
          calc
            _ ≤ (2 * (1 / 2 : ℝ) ^ w) * (1 / 2 : ℝ) ^ (∑ s : Fin w, (I_off s).card) :=
                mul_le_mul_of_nonneg_right hodd_le (by positivity)
            _ = 2 * (1 / 2 : ℝ) ^ J_len := by
                rw [mul_assoc, ← pow_add, hexp]
        · exact absurd ⟨hwt, hall_hit⟩ hif
      · split_ifs with hif
        · exact absurd hif.2 hall_hit
        · have hSh_lt : S_hit.card < w := by
            have hss : S_hit ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => hall_hit fun s => ?_⟩
              have hs : s ∈ S_hit := heq.symm ▸ Finset.mem_univ s
              exact (Finset.mem_filter.mp hs).2
            have := Finset.card_lt_card hss
            simpa using this
          rw [hsplit_prob, hoff_prob, odd_parity_k_minus_one_indep hw S_hit hSh_lt,
            ← pow_add, hcard_off]
    · split_ifs with hif
      · exact absurd hif.1 hwt
      · have hs_eq : ∀ p s₀, step2WTable (aOf A) p s₀ = p := fun p s₀ => by
          unfold step2WTable; simp [show wWeight (aOf A) ≠ h * w from hwt]
        have hcong : probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
              step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) =
            probEvent (unifProbDist (Fin w → (Fin m → Bool) → Bool))
              (fun p => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s, p s a₀ = α (ptrWCoordIdx h w s a₀)) := by
          unfold P_ps probEvent prodJoint
          dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [hs_eq p]
          by_cases hp : ∀ s : Fin w, ∀ a₀ ∈ I_ptr s, p s a₀ = α (ptrWCoordIdx h w s a₀)
          · have hsub : ∀ s₀ : Fin w,
                (if ∀ s : Fin w, ∀ a₀ ∈ I_ptr s, p s a₀ = α (ptrWCoordIdx h w s a₀)
                  then (unifProbDist (Fin w → (Fin m → Bool) → Bool)).p p * (unifProbDist (Fin w)).p s₀
                  else 0) =
                (unifProbDist (Fin w → (Fin m → Bool) → Bool)).p p * (unifProbDist (Fin w)).p s₀ :=
              fun _ => by simp only [eq_true hp, ite_true]
            simp_rw [hsub, ← Finset.mul_sum, (unifProbDist (Fin w)).sum_one, mul_one, eq_true hp,
              ite_true]
          · have hsub : ∀ s₀ : Fin w,
                (if ∀ s : Fin w, ∀ a₀ ∈ I_ptr s, p s a₀ = α (ptrWCoordIdx h w s a₀)
                  then (unifProbDist (Fin w → (Fin m → Bool) → Bool)).p p * (unifProbDist (Fin w)).p s₀
                  else 0) = 0 :=
              fun _ => by simp only [eq_false hp, ite_false]
            simp_rw [hsub, Finset.sum_const_zero, eq_false hp, ite_false]
        let flatPtrEquiv : (Fin w → (Fin m → Bool) → Bool) ≃
            (Fin w × (Fin m → Bool) → Bool) :=
          { toFun := fun p q => p q.1 q.2
            invFun := fun f s a => f (s, a)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let S_ptr : Finset (Fin w × (Fin m → Bool)) := Finset.univ.filter fun q => q.2 ∈ I_ptr q.1
        have hS_ptr_card : S_ptr.card = J_len := by
          let eSP : { q : Fin w × (Fin m → Bool) // q.2 ∈ I_ptr q.1 } ≃
              Σ s : Fin w, { a₀ : Fin m → Bool // a₀ ∈ I_ptr s } :=
            { toFun := fun ⟨⟨s, a⟩, hq⟩ => ⟨s, ⟨a, hq⟩⟩
              invFun := fun ⟨s, ⟨a, ha⟩⟩ => ⟨(s, a), ha⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          change (Finset.univ.filter fun q : Fin w × (Fin m → Bool) => q.2 ∈ I_ptr q.1).card = J_len
          rw [← Fintype.card_subtype, Fintype.card_congr eSP, Fintype.card_sigma]
          simp only [Fintype.card_subtype, J_len]
          refine Finset.sum_congr rfl fun s _ => congrArg Finset.card (by ext a; simp)
        rw [hcong, ← mapProbDist_equiv_unif flatPtrEquiv.symm, probEvent_mapProbDist]
        have hcong2 :
            probEvent (unifProbDist (Fin w × (Fin m → Bool) → Bool))
                (fun f => ∀ s, ∀ a₀ ∈ I_ptr s, flatPtrEquiv.symm f s a₀ = α (ptrWCoordIdx h w s a₀)) =
              probEvent (unifProbDist (Fin w × (Fin m → Bool) → Bool))
                (fun f => ∀ q ∈ S_ptr, f q = α (ptrWCoordIdx h w q.1 q.2)) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun f _ => ?_
          have hiff : (∀ s, ∀ a₀ ∈ I_ptr s, flatPtrEquiv.symm f s a₀ = α (ptrWCoordIdx h w s a₀)) ↔
              ∀ q ∈ S_ptr, f q = α (ptrWCoordIdx h w q.1 q.2) := by
            constructor
            · intro h ⟨s, a₀⟩ hq; exact h s a₀ (Finset.mem_filter.mp hq).2
            · intro h s a₀ ha₀; exact h (s, a₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩)
          by_cases hc : ∀ s, ∀ a₀ ∈ I_ptr s, flatPtrEquiv.symm f s a₀ = α (ptrWCoordIdx h w s a₀)
          · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
          · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
        rw [hcong2, probEvent_unif_fun_restrict, hS_ptr_card]
  have hD_eval :
      probEvent (aggmwDist h w hw) (fun x => ∀ u ∈ I, x u = α u) =
        ∑ A : Fin w → Fin m → Fin m → Fin r → Bool,
          if E_mat A then
            (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A *
              probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
                step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀))
          else 0 := by
    unfold aggmwDist
    rw [probEvent_mapProbDist, unifProbDist_prod_eq_prodJoint]
    unfold probEvent P_ps prodJoint
    dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hsplit_inner : ∀ p : Fin w → (Fin m → Bool) → Bool, ∀ s₀ : Fin w,
        (∀ u ∈ I, aggmwInputEquiv h w (A, step2WTable (aOf A) p s₀) u = α u) ↔
          (E_mat A ∧ ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
            step2WTable (aOf A) p s₀ s a₀ = α (ptrWCoordIdx h w s a₀)) := by
      intro p s₀
      constructor
      · intro hIu
        refine ⟨fun s i kj hkj => ?_, fun s a₀ ha₀ => ?_⟩
        · have hu := hIu (matWCoordIdx h w s i kj.1 kj.2) (Finset.mem_filter.mp hkj).2
          simpa using hu
        · have hu := hIu (ptrWCoordIdx h w s a₀) (Finset.mem_filter.mp ha₀).2
          simpa using hu
      · rintro ⟨hmat, hptr⟩ u hu
        let m1 := (w * m) * (m * r)
        by_cases hlt : u.val < m1
        · let p1 := finProdFinEquiv.symm ⟨u.val, hlt⟩
          let p0 := finProdFinEquiv.symm p1.1
          let p2 := finProdFinEquiv.symm p1.2
          have heq : matWCoordIdx h w p0.1 p0.2 p2.1 p2.2 = u := by
            ext
            change (finProdFinEquiv (finProdFinEquiv (p0.1, p0.2),
              finProdFinEquiv (p2.1, p2.2))).val = u.val
            rw [finProdFinEquiv.apply_symm_apply p1.1, finProdFinEquiv.apply_symm_apply p1.2,
              finProdFinEquiv.apply_symm_apply ⟨u.val, hlt⟩]
          rw [← heq, aggmwInputEquiv_matWCoordIdx]
          exact hmat p0.1 p0.2 p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩)
        · have hu_sub : u.val - m1 < w * 2 ^ m := by
            have hu' := u.isLt
            unfold aggmwSize at hu'
            dsimp only [m1, m, r] at hu' hlt ⊢
            omega
          let q := finProdFinEquiv.symm ⟨u.val - m1, hu_sub⟩
          let a₀ := (bitAddrEquiv m).symm q.2
          have heq : ptrWCoordIdx h w q.1 a₀ = u := by
            ext
            change m1 + (finProdFinEquiv (q.1, bitAddrEquiv m a₀)).val = u.val
            have hq : finProdFinEquiv (q.1, bitAddrEquiv m a₀) = ⟨u.val - m1, hu_sub⟩ := by
              dsimp only [a₀]; rw [Equiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
            have hqv := congrArg Fin.val hq
            dsimp only at hqv
            rw [hqv]; omega
          rw [← heq, aggmwInputEquiv_ptrWCoordIdx]
          exact hptr q.1 a₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩)
    by_cases hEA : E_mat A
    · simp only [hEA, ↓reduceIte, true_and]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₀ _ => ?_
      have hiff := hsplit_inner p s₀
      simp only [hEA, true_and] at hiff
      split_ifs with hcL hcR1 hcR2
      · ring
      · exact False.elim (hcR1 (hiff.mp hcL))
      · exact False.elim (hcL (hiff.mpr hcR2))
      · ring
    · simp only [hEA, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s₀ _ => ?_
      split_ifs with hcL
      · exact False.elim (hEA ((hsplit_inner p s₀).mp hcL).1)
      · rfl
  have hdiff_bound :
      |probEvent (aggmwDist h w hw) (fun x => ∀ u ∈ I, x u = α u) - (1 / 2 : ℝ) ^ I.card| ≤
        (1 / 2 : ℝ) ^ J_len * probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) BadA := by
    have hdiff_eq :
        probEvent (aggmwDist h w hw) (fun x => ∀ u ∈ I, x u = α u) - (1 / 2 : ℝ) ^ I.card =
          ∑ A : Fin w → Fin m → Fin m → Fin r → Bool,
            if BadA A then (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A *
              (probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
                step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) -
                (1 / 2 : ℝ) ^ J_len)
            else 0 := by
      rw [hD_eval, ← hdiv_pow]
      unfold probEvent
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hEA : E_mat A
      · have hb := hinner_bds A hEA
        dsimp only at hb
        by_cases hbad : wWeight (aOf A) = H ∧ ∀ s : Fin w, aOf A s ∈ I_ptr s
        · have hB : BadA A := ⟨hEA, hbad⟩
          simp only [hEA, hB, ↓reduceIte]
          ring
        · have hB : ¬ BadA A := fun hg => hbad ⟨hg.2.1, hg.2.2⟩
          simp only [hbad, ↓reduceIte] at hb
          unfold probEvent at hb
          simp only [hEA, hB, hb, ↓reduceIte]
          ring
      · have hB : ¬ BadA A := fun hg => hEA hg.1
        simp [hEA, hB]
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold probEvent
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases hB : BadA A
    · have hb : 0 ≤ probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
            step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) ∧
          probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
            step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) ≤ 2 * (1 / 2 : ℝ) ^ J_len := by
        have hbad : wWeight (aOf A) = H ∧ ∀ s : Fin w, aOf A s ∈ I_ptr s := ⟨hB.2.1, hB.2.2⟩
        simpa [hbad] using hinner_bds A hB.1
      simp only [hB, ↓reduceIte, abs_mul]
      have hp_nn : 0 ≤ (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A :=
        (unifProbDist _).nonneg A
      have habs_q : |probEvent P_ps (fun ps => ∀ s : Fin w, ∀ a₀ ∈ I_ptr s,
          step2WTable (aOf A) ps.1 ps.2 s a₀ = α (ptrWCoordIdx h w s a₀)) - (1 / 2 : ℝ) ^ J_len| ≤
          (1 / 2 : ℝ) ^ J_len := by
        rw [abs_le]
        constructor <;> linarith [hb.1, hb.2]
      rw [abs_of_nonneg hp_nn]
      calc
        _ ≤ (unifProbDist _).p A * (1 / 2 : ℝ) ^ J_len := mul_le_mul_of_nonneg_left habs_q hp_nn
        _ = (1 / 2 : ℝ) ^ J_len * (unifProbDist _).p A := by ring
    · simp [hB]
  have hcond_a₀ : ∀ a₀ : Fin w → Fin m → Bool, wWeight a₀ = H →
      probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ aOf A = a₀) ≤
        2 * (1 / 2 : ℝ) ^ H * probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat := by
    intro a₀ ha₀
    let m1_cnt := w * m
    have hmat_sum_le : ∑ s : Fin w, ∑ i : Fin m, (I_mat s i).card ≤ 2 ^ (m - 1) := by
      have h1 : ∑ s : Fin w, ∑ i : Fin m, (I_mat s i).card ≤ I.card := by omega
      exact h1.trans (hI.trans hk)
    let eWM : (Fin w → Fin m → Fin m → Fin r → Bool) ≃ (Fin (w * m) → Fin m → Fin r → Bool) :=
      { toFun := fun A q => A (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
        invFun := fun B s i => B (finProdFinEquiv (s, i))
        left_inv := fun A => by funext s i; simp [finProdFinEquiv.symm_apply_apply]
        right_inv := fun B => by funext q; exact congrArg B (finProdFinEquiv.apply_symm_apply q) }
    have heWM_symm : ∀ (B : Fin (w * m) → Fin m → Fin r → Bool) (s : Fin w) (i : Fin m),
        eWM.symm B s i = B (finProdFinEquiv (s, i)) := fun _ _ _ => rfl
    let E_q (q : Fin (w * m)) (M : Fin m → Fin r → Bool) : Prop :=
      ∀ kj ∈ I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2,
        M kj.1 kj.2 = α (matWCoordIdx h w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj.1 kj.2)
    let a_q (q : Fin (w * m)) : Bool := a₀ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
    have hL :
        probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) (fun A => E_mat A ∧ aOf A = a₀) =
          ∏ q : Fin (w * m), probEvent (unifProbDist (Fin m → Fin r → Bool))
            (fun M => E_q q M ∧ tribesBool m r M = a_q q) := by
      rw [← mapProbDist_equiv_unif eWM.symm, probEvent_mapProbDist]
      have hcong :
          probEvent (unifProbDist (Fin (w * m) → Fin m → Fin r → Bool))
              (fun B => E_mat (eWM.symm B) ∧ aOf (eWM.symm B) = a₀) =
            probEvent (unifProbDist (Fin (w * m) → Fin m → Fin r → Bool))
              (fun B => ∀ q : Fin (w * m), E_q q (B q) ∧ tribesBool m r (B q) = a_q q) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun B _ => ?_
        have hiff : (E_mat (eWM.symm B) ∧ aOf (eWM.symm B) = a₀) ↔
            ∀ q : Fin (w * m), E_q q (B q) ∧ tribesBool m r (B q) = a_q q := by
          constructor
          · rintro ⟨h1, h2⟩ q
            refine ⟨fun kj hkj => ?_, ?_⟩
            · have h1' := h1 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj hkj
              rw [heWM_symm, Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h1'
              exact h1'
            · have hpt := congrFun (congrFun h2 (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
              dsimp only [aOf] at hpt
              rw [heWM_symm, Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hpt
              exact hpt
          · intro hall
            refine ⟨fun s i kj hkj => ?_, ?_⟩
            · have hq := (hall (finProdFinEquiv (s, i))).1 kj
                (by simpa [finProdFinEquiv.symm_apply_apply] using hkj)
              simpa [E_q, eWM, finProdFinEquiv.symm_apply_apply] using hq
            · funext s i
              have hq := (hall (finProdFinEquiv (s, i))).2
              dsimp only [a_q] at hq
              rwa [finProdFinEquiv.symm_apply_apply] at hq
        by_cases hc : E_mat (eWM.symm B) ∧ aOf (eWM.symm B) = a₀
        · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
        · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
      rw [hcong, unifProbDist_fin_eq_prodSeq]
      exact probEvent_prodSeq_forall (w * m) (fun _ => unifProbDist (Fin m → Fin r → Bool))
        (fun q M => E_q q M ∧ tribesBool m r M = a_q q)
    have hR : probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat =
        ∏ q : Fin (w * m), probEvent (unifProbDist (Fin m → Fin r → Bool)) (E_q q) := by
      rw [← mapProbDist_equiv_unif eWM.symm, probEvent_mapProbDist]
      have hcong :
          probEvent (unifProbDist (Fin (w * m) → Fin m → Fin r → Bool)) (fun B => E_mat (eWM.symm B)) =
            probEvent (unifProbDist (Fin (w * m) → Fin m → Fin r → Bool))
              (fun B => ∀ q : Fin (w * m), E_q q (B q)) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun B _ => ?_
        have hiff : E_mat (eWM.symm B) ↔ ∀ q : Fin (w * m), E_q q (B q) := by
          constructor
          · intro h1 q kj hkj
            have h1' := h1 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 kj hkj
            rw [heWM_symm, Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h1'
            exact h1'
          · intro h s i kj hkj
            have hq := h (finProdFinEquiv (s, i)) kj
              (by simpa [finProdFinEquiv.symm_apply_apply] using hkj)
            simpa [E_q, eWM, finProdFinEquiv.symm_apply_apply] using hq
        by_cases hc : E_mat (eWM.symm B)
        · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
        · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
      rw [hcong, unifProbDist_fin_eq_prodSeq]
      exact probEvent_prodSeq_forall (w * m) (fun _ => unifProbDist (Fin m → Fin r → Bool)) E_q
    let factor : Fin (w * m) → ℝ := fun q =>
      if a_q q = true then 1
      else (1 - (1 / 2 : ℝ) ^ m) ^
        (r - min r (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card)
    have hpt : ∀ q : Fin (w * m),
        probEvent (unifProbDist (Fin m → Fin r → Bool)) (fun M => E_q q M ∧ tribesBool m r M = a_q q) ≤
          factor q * probEvent (unifProbDist (Fin m → Fin r → Bool)) (E_q q) := fun q => by
      cases hq : a_q q
      · simp only [factor, hq, Bool.false_eq_true, ↓reduceIte]
        exact tribesBool_cond_false_prob_le _ _
      · simp only [factor, hq, ↓reduceIte, one_mul]
        exact probEvent_mono _ fun _ hm => hm.1
    have hprod_le : (∏ q : Fin (w * m), probEvent (unifProbDist (Fin m → Fin r → Bool))
          (fun M => E_q q M ∧ tribesBool m r M = a_q q)) ≤
        (∏ q : Fin (w * m), factor q) * ∏ q : Fin (w * m),
          probEvent (unifProbDist (Fin m → Fin r → Bool)) (E_q q) := by
      rw [← Finset.prod_mul_distrib]
      exact prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => probEvent_nonneg _ _) (fun q _ => hpt q)
    let S0 := Finset.univ.filter fun q : Fin (w * m) => a_q q = false
    have hS0_card : S0.card = H := by
      let S1 := Finset.univ.filter fun q : Fin (w * m) => a_q q = true
      have hS1_card : S1.card = wWeight a₀ := by
        let eS1 : { q : Fin (w * m) // a_q q = true } ≃
            (Σ s : Fin w, { i : Fin m // a₀ s i = true }) :=
          { toFun := fun ⟨q, hq⟩ => ⟨(finProdFinEquiv.symm q).1, ⟨(finProdFinEquiv.symm q).2, hq⟩⟩
            invFun := fun ⟨s, ⟨i, hi⟩⟩ =>
              ⟨finProdFinEquiv (s, i), by dsimp only [a_q]; rw [finProdFinEquiv.symm_apply_apply]; exact hi⟩
            left_inv := fun ⟨q, _⟩ => Subtype.ext (finProdFinEquiv.apply_symm_apply q)
            right_inv := fun ⟨s, ⟨i, _⟩⟩ => by
              ext1
              · simp [finProdFinEquiv.symm_apply_apply]
              · simp [finProdFinEquiv.symm_apply_apply] }
        change (Finset.univ.filter fun q : Fin (w * m) => a_q q = true).card = wWeight a₀
        rw [← Fintype.card_subtype, Fintype.card_congr eS1, Fintype.card_sigma]
        unfold wWeight hammingWeight
        simp only [Fintype.card_subtype]
        refine Finset.sum_congr rfl fun s _ => congrArg Finset.card (by ext i; simp)
      have hc := Finset.card_filter_add_card_filter_not (fun q : Fin (w * m) => a_q q = true)
        (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hS0_eq : S0 = Finset.univ.filter fun q : Fin (w * m) => ¬ a_q q = true := by
        ext q; cases h : a_q q <;> simp [S0, h]
      change S1.card + (Finset.univ.filter fun q : Fin (w * m) => ¬ a_q q = true).card = w * m at hc
      rw [← hS0_eq, hS1_card, ha₀] at hc
      have hwm : w * m = 2 * H := by dsimp only [m, H]; ring
      omega
    have hfac_prod : (∏ q : Fin (w * m), factor q) =
        (1 - (1 / 2 : ℝ) ^ m) ^ (∑ q ∈ S0,
          (r - min r (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin (w * m) => a_q q = false)]
      have p1 : (∏ q ∈ Finset.univ.filter (fun q : Fin (w * m) => ¬ a_q q = false), factor q) = 1 :=
        Finset.prod_eq_one fun q hq => by
          simp [factor, Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hq).2]
      have hfq : ∀ q ∈ S0, factor q =
          (1 - (1 / 2 : ℝ) ^ m) ^
            (r - min r (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card) := by
        intro q hq
        have hqm : a_q q = false := (Finset.mem_filter.mp hq).2
        dsimp only [factor]
        simp only [hqm, Bool.false_eq_true, ↓reduceIte]
      have p0 : (∏ q ∈ S0, factor q) =
          (1 - (1 / 2 : ℝ) ^ m) ^ (∑ q ∈ S0,
            (r - min r (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card)) := by
        rw [Finset.prod_congr rfl hfq, Finset.prod_pow_eq_pow_sum]
      change (∏ q ∈ S0, factor q) * _ = _
      rw [p1, p0, mul_one]
    set s := ∑ q ∈ S0,
      (r - min r (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card)
    have hs_ge : H * r ≤ s + 2 ^ (m - 1) := by
      have hsum_min :
          ∑ q ∈ S0, min r (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card ≤
            2 ^ (m - 1) := by
        calc
          _ ≤ ∑ q ∈ S0, (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card :=
              Finset.sum_le_sum fun q _ => Nat.min_le_right _ _
          _ ≤ ∑ q : Fin (w * m),
                (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = ∑ s : Fin w, ∑ i : Fin m, (I_mat s i).card :=
              (Fintype.sum_equiv finProdFinEquiv.symm _
                (fun si : Fin w × Fin m => (I_mat si.1 si.2).card) (fun _ => rfl)).trans
                (Fintype.sum_prod_type _)
          _ ≤ 2 ^ (m - 1) := hmat_sum_le
      have hadd : s + ∑ q ∈ S0, min r
            (I_mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).card = ∑ _q ∈ S0, r := by
        dsimp only [s]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Nat.sub_add_cancel (Nat.min_le_left _ _)
      rw [Finset.sum_const, nsmul_eq_mul, hS0_card] at hadd
      linarith
    have h1x0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h1x1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ m) ^ (2 ^ (m - 1)) := by
      have hb := real_one_sub_pow_ge (x := (1 / 2 : ℝ) ^ m) (by positivity) (by linarith) (2 ^ (m - 1))
      have hhalf : ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 / 2 := by
        have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by dsimp only [m]; omega : 1 ≤ m)).symm
        calc
          ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m
              = ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ ((m - 1) + 1) := by congr 2
          _ = (2 : ℝ) ^ (m - 1) * ((1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ)) := by
              push_cast; rw [pow_succ]
          _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m - 1) * (1 / 2 : ℝ) := by rw [mul_pow]; ring
          _ = 1 / 2 := by norm_num
      linarith
    have hpow_hi : (1 - (1 / 2 : ℝ) ^ m) ^ s * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ H := by
      calc
        (1 - (1 / 2 : ℝ) ^ m) ^ s * (1 / 2 : ℝ)
            ≤ (1 - (1 / 2 : ℝ) ^ m) ^ s * (1 - (1 / 2 : ℝ) ^ m) ^ (2 ^ (m - 1)) :=
              mul_le_mul_of_nonneg_left hbern (pow_nonneg h1x0 _)
        _ = (1 - (1 / 2 : ℝ) ^ m) ^ (s + 2 ^ (m - 1)) := (pow_add _ _ _).symm
        _ ≤ (1 - (1 / 2 : ℝ) ^ m) ^ (H * r) := pow_le_pow_of_le_one h1x0 h1x1 hs_ge
        _ = ((1 - (1 / 2 : ℝ) ^ m) ^ r) ^ H := by rw [mul_comm H r, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ H := pow_le_pow_left₀ (pow_nonneg h1x0 r) (tribesCols_pow_le m) H
    have hfac_le : ∏ q : Fin (w * m), factor q ≤ 2 * (1 / 2 : ℝ) ^ H := by
      rw [hfac_prod]; linarith
    rw [hL, hR]
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hfac_le (Finset.prod_nonneg fun _ _ => probEvent_nonneg _ _))
  let W_bad : Finset (Fin w → Fin m → Bool) :=
    (Fintype.piFinset fun s => I_ptr s).filter fun a => wWeight a = H
  have hBadA_sum :
      probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) BadA =
        ∑ a₀ ∈ W_bad, probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool))
          (fun A => E_mat A ∧ aOf A = a₀) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    by_cases hA : BadA A
    · have hmem : aOf A ∈ W_bad :=
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun s => hA.2.2 s), hA.2.1⟩
      have hsumW : (∑ a₀ ∈ W_bad, if E_mat A ∧ aOf A = a₀
          then (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A else 0) =
          (unifProbDist _).p A := by
        rw [Finset.sum_eq_single (aOf A)]
        · simp [hA.1]
        · intro a₀ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      have hleft : (if BadA A then (unifProbDist _).p A else 0) = (unifProbDist _).p A := by simp [hA]
      exact hleft.trans hsumW.symm
    · have hzero : ∀ a₀ ∈ W_bad, (if E_mat A ∧ aOf A = a₀
          then (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)).p A else 0) = 0 := by
        intro a₀ ha₀
        have hf : ¬ (E_mat A ∧ aOf A = a₀) := by
          intro hgood
          have hm1 := Finset.mem_filter.mp ha₀
          have hall : ∀ s, aOf A s ∈ I_ptr s := fun s =>
            hgood.2 ▸ Fintype.mem_piFinset.mp hm1.1 s
          exact hA ⟨hgood.1, hgood.2 ▸ hm1.2, hall⟩
        simp [hf]
      have hleft0 : (if BadA A then (unifProbDist _).p A else 0) = 0 := by simp [hA]
      exact hleft0.trans (Finset.sum_eq_zero hzero).symm
  have hW_card : (W_bad.card : ℝ) ≤ (k : ℝ) ^ w := by
    have hsub : W_bad.card ≤ ∏ s : Fin w, (I_ptr s).card :=
      (Finset.card_filter_le _ _).trans (by rw [Fintype.card_piFinset])
    have hcard_ptr : ∀ s : Fin w, (I_ptr s).card ≤ k := fun s => by
      have h1 : (I_ptr s).card ≤ ∑ s' : Fin w, (I_ptr s').card :=
        Finset.single_le_sum (f := fun s' : Fin w => (I_ptr s').card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have h2 : ∑ s' : Fin w, (I_ptr s').card ≤ I.card := by
        rw [← hcard]; exact Nat.le_add_left _ _
      exact (h1.trans h2).trans hI
    have hprod_le : (∏ s : Fin w, (I_ptr s).card) ≤ k ^ w := by
      calc
        ∏ s : Fin w, (I_ptr s).card ≤ ∏ _s : Fin w, k := by
            gcongr with s _
            exact hcard_ptr s
        _ = k ^ w := by simp [Finset.prod_const]
    exact_mod_cast hsub.trans hprod_le
  have hBad_le : probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) BadA ≤
      2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ H *
        probEvent (unifProbDist (Fin w → Fin m → Fin m → Fin r → Bool)) E_mat := by
    rw [hBadA_sum]
    calc
      ∑ a₀ ∈ W_bad, probEvent _ (fun A => E_mat A ∧ aOf A = a₀)
          ≤ ∑ _a₀ ∈ W_bad, (2 * (1 / 2 : ℝ) ^ H * probEvent _ E_mat) :=
            Finset.sum_le_sum fun a₀ ha₀ => hcond_a₀ a₀ (Finset.mem_filter.mp ha₀).2
      _ = (W_bad.card : ℝ) * (2 * (1 / 2 : ℝ) ^ H * probEvent _ E_mat) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ w * (2 * (1 / 2 : ℝ) ^ H * probEvent _ E_mat) :=
          mul_le_mul_of_nonneg_right hW_card (mul_nonneg (by positivity) hE_pos.le)
      _ = 2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ H * probEvent _ E_mat := by ring
  have hfinal : |probEvent (aggmwDist h w hw) (fun x => ∀ u ∈ I, x u = α u) - (1 / 2 : ℝ) ^ I.card| ≤
      2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ H * (1 / 2 : ℝ) ^ I.card := by
    calc
      |probEvent (aggmwDist h w hw) (fun x => ∀ u ∈ I, x u = α u) - (1 / 2 : ℝ) ^ I.card|
          ≤ (1 / 2 : ℝ) ^ J_len * probEvent _ BadA := hdiff_bound
      _ ≤ (1 / 2 : ℝ) ^ J_len * (2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ H * probEvent _ E_mat) :=
          mul_le_mul_of_nonneg_left hBad_le (by positivity)
      _ = 2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ H * ((1 / 2 : ℝ) ^ J_len * probEvent _ E_mat) := by ring
      _ = 2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ H * (1 / 2 : ℝ) ^ I.card := by rw [hdiv_pow]
  rw [abs_le] at hfinal
  exact ⟨by linarith [hfinal.1], by linarith [hfinal.2]⟩

/-- Total non-padded bit-length `(512 * h * w) * aggmwSize h w` for `Theorem 14`. -/
noncomputable def blockBitsW (h w : ℕ) : ℕ :=
  (512 * h * w) * aggmwSize h w

/-- Elementary upper envelope `512 * h * w^2 * (4 * h^2 + 1) * 2^(2h)` for `blockBitsW h w`. -/
def blockBitsWBound (h w : ℕ) : ℕ :=
  512 * h * w ^ 2 * (4 * h ^ 2 + 1) * 2 ^ (2 * h)

/-- Lower and upper bounds on `blockBitsW h w` for `1 ≤ h, 1 ≤ w`. -/
theorem blockBitsW_bounds {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    2 ^ (2 * h) ≤ blockBitsW h w ∧ blockBitsW h w ≤ blockBitsWBound h w := by
  have hr : tribesCols (2 * h) ≤ 2 ^ (2 * h) := tribesCols_le_two_pow (2 * h)
  have h1 : 2 ^ (2 * h) ≤ aggmwSize h w := by
    unfold aggmwSize
    have : 2 ^ (2 * h) ≤ w * 2 ^ (2 * h) := Nat.le_mul_of_pos_left _ hw
    omega
  have h2 : aggmwSize h w ≤ w * (4 * h ^ 2 + 1) * 2 ^ (2 * h) := by
    unfold aggmwSize
    calc
      (w * (2 * h)) * ((2 * h) * tribesCols (2 * h)) + w * 2 ^ (2 * h)
          ≤ (w * (2 * h)) * ((2 * h) * 2 ^ (2 * h)) + w * 2 ^ (2 * h) := by gcongr
      _ = w * (4 * h ^ 2 + 1) * 2 ^ (2 * h) := by ring
  refine ⟨?_, ?_⟩
  · exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · unfold blockBitsW blockBitsWBound
    calc
      512 * h * w * aggmwSize h w
          ≤ 512 * h * w * (w * (4 * h ^ 2 + 1) * 2 ^ (2 * h)) := Nat.mul_le_mul_left _ h2
      _ = 512 * h * w ^ 2 * (4 * h ^ 2 + 1) * 2 ^ (2 * h) := by ring

/-- Base bound at `h = 19` (`blockBitsWBound 19 w ≤ 2 ^ 70 * w ^ 2`). -/
theorem blockBitsWBound_19_le (w : ℕ) : blockBitsWBound 19 w ≤ 2 ^ 70 * w ^ 2 := by
  have hcoeff : 512 * 19 * (4 * 19 ^ 2 + 1) ≤ 2 ^ 32 := by decide
  have hc : 2 ^ 32 * 2 ^ 38 = 2 ^ 70 := by decide
  calc
    blockBitsWBound 19 w = (512 * 19 * (4 * 19 ^ 2 + 1)) * 2 ^ (2 * 19) * w ^ 2 := by
      unfold blockBitsWBound; ring
    _ ≤ (2 ^ 32 * 2 ^ (2 * 19)) * w ^ 2 := by gcongr
    _ = 2 ^ 70 * w ^ 2 := by rw [show 2 * 19 = 38 by norm_num, hc]

/-- Key inductive bounds for `Theorem 14` (`19 ≤ h`, `140 ≤ w`):
(1) `4 * h^2 * (2^14 * (h + 1)^3 * 2^(2h)) ≤ 2^(4h)`,
(2) `2^28 * (h + 1)^6 * 2^(4h) ≤ 2^(8h)`,
(3) `2048 * h ≤ 2^h`, and
(4) `6 * h + 6 * w ≤ h * w`. -/
theorem thm14_poly_bounds {h w : ℕ} (hh : 19 ≤ h) (hw : 140 ≤ w) :
    2 ^ 16 * (h + 1) ^ 5 ≤ 2 ^ (2 * h) ∧
      2 ^ 28 * (h + 1) ^ 6 ≤ 2 ^ (4 * h) ∧
      2048 * h ≤ 2 ^ h ∧
      6 * h + 6 * w ≤ h * w := by
  have hb1 : ∀ {u : ℕ}, 19 ≤ u → 2 ^ 16 * (u + 1) ^ 5 ≤ 2 ^ (2 * u) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have h5 : (u + 2) ^ 5 ≤ 4 * (u + 1) ^ 5 := by
          have h19 : 19 * (u + 2) ≤ 20 * (u + 1) := by omega
          have hpow := Nat.pow_le_pow_left h19 5
          rw [mul_pow, mul_pow] at hpow
          have hc : (20 : ℕ) ^ 5 ≤ 4 * 19 ^ 5 := by decide
          have hr : 19 ^ 5 * (u + 2) ^ 5 ≤ 19 ^ 5 * (4 * (u + 1) ^ 5) := by
            calc
              19 ^ 5 * (u + 2) ^ 5 ≤ 20 ^ 5 * (u + 1) ^ 5 := hpow
              _ ≤ (4 * 19 ^ 5) * (u + 1) ^ 5 := Nat.mul_le_mul_right _ hc
              _ = 19 ^ 5 * (4 * (u + 1) ^ 5) := by ring
          exact Nat.le_of_mul_le_mul_left hr (by positivity)
        rw [show 2 * (u + 1) = 2 * u + 2 by ring, pow_add, show 2 ^ 2 = 4 by norm_num]
        calc
          2 ^ 16 * (u + 2) ^ 5 ≤ 2 ^ 16 * (4 * (u + 1) ^ 5) := Nat.mul_le_mul_left _ h5
          _ = (2 ^ 16 * (u + 1) ^ 5) * 4 := by ring
          _ ≤ 2 ^ (2 * u) * 4 := Nat.mul_le_mul_right 4 ih
  have hb2 : ∀ {u : ℕ}, 19 ≤ u → 2 ^ 28 * (u + 1) ^ 6 ≤ 2 ^ (4 * u) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have h6 : (u + 2) ^ 6 ≤ 16 * (u + 1) ^ 6 := by
          have h19 : 19 * (u + 2) ≤ 20 * (u + 1) := by omega
          have hpow := Nat.pow_le_pow_left h19 6
          rw [mul_pow, mul_pow] at hpow
          have hc : (20 : ℕ) ^ 6 ≤ 16 * 19 ^ 6 := by decide
          have hr : 19 ^ 6 * (u + 2) ^ 6 ≤ 19 ^ 6 * (16 * (u + 1) ^ 6) := by
            calc
              19 ^ 6 * (u + 2) ^ 6 ≤ 20 ^ 6 * (u + 1) ^ 6 := hpow
              _ ≤ (16 * 19 ^ 6) * (u + 1) ^ 6 := Nat.mul_le_mul_right _ hc
              _ = 19 ^ 6 * (16 * (u + 1) ^ 6) := by ring
          exact Nat.le_of_mul_le_mul_left hr (by positivity)
        rw [show 4 * (u + 1) = 4 * u + 4 by ring, pow_add, show 2 ^ 4 = 16 by norm_num]
        calc
          2 ^ 28 * (u + 2) ^ 6 ≤ 2 ^ 28 * (16 * (u + 1) ^ 6) := Nat.mul_le_mul_left _ h6
          _ = (2 ^ 28 * (u + 1) ^ 6) * 16 := by ring
          _ ≤ 2 ^ (4 * u) * 16 := Nat.mul_le_mul_right 16 ih
  have hb3 : ∀ {u : ℕ}, 19 ≤ u → 2048 * u ≤ 2 ^ u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have hstep : 2048 * (u + 1) ≤ 2 * (2048 * u) := by omega
        rw [pow_succ']
        exact hstep.trans (Nat.mul_le_mul_left 2 ih)
  have hb4 : 6 * h + 6 * w ≤ h * w := by nlinarith
  exact ⟨hb1 hh, hb2 hh, hb3 hh, hb4⟩

/-- Width and exact evaluation of `dnfChoices` for arbitrary (not necessarily monotone) DNFs. -/
theorem dnfChoices_eval_width (t n ℓ : ℕ) (D : DNF n) (hw : D.hasWidth ℓ) :
    ∀ (H : List (Fin t)) (xs : Fin t → Fin n → Bool),
      (∀ T ∈ dnfChoices t n D H, T.length ≤ H.length * ℓ) ∧
      ((∃ T ∈ dnfChoices t n D H, Term.eval (flattenFunEquiv t n xs) T = true) ↔
        ∀ b ∈ H, D.eval (xs b) = true)
  | [], xs => by
      refine ⟨fun T hT => ?_, ?_⟩
      · simp [dnfChoices] at hT; subst hT; simp
      · simp [dnfChoices, Term.eval]
  | b :: rest, xs => by
      have ih := dnfChoices_eval_width t n ℓ D hw rest xs
      refine ⟨fun T hT => ?_, ?_⟩
      · simp only [dnfChoices, List.mem_flatMap, List.mem_map] at hT
        obtain ⟨Tb, ⟨T₀, hT₀, rfl⟩, T', hT', rfl⟩ := hT
        have hsp := liftBlockTerm_spec t n b T₀ xs
        rw [List.length_append, hsp.1, List.length_cons]
        have hT₀_le : T₀.length ≤ ℓ := hw T₀ hT₀
        have hlen' := ih.1 T' hT'
        calc
          T₀.length + T'.length ≤ ℓ + rest.length * ℓ := Nat.add_le_add hT₀_le hlen'
          _ = (rest.length + 1) * ℓ := by ring
      · constructor
        · rintro ⟨T, hT, hTev⟩ b' hb'
          simp only [dnfChoices, List.mem_flatMap, List.mem_map] at hT
          obtain ⟨Tb, ⟨T₀, hT₀, rfl⟩, T', hT', rfl⟩ := hT
          have hev_app : Term.eval (flattenFunEquiv t n xs) (liftBlockTerm t n b T₀) = true ∧
              Term.eval (flattenFunEquiv t n xs) T' = true := by
            simpa [Term.eval] using hTev
          rcases List.mem_cons.mp hb' with hbeq | hrest
          · rw [hbeq]
            have hsp := (liftBlockTerm_spec t n b T₀ xs).2.2
            rw [hsp] at hev_app
            exact List.any_eq_true.mpr ⟨T₀, hT₀, hev_app.1⟩
          · exact ih.2.mp ⟨T', hT', hev_app.2⟩ b' hrest
        · intro hall
          have hDb := hall b (List.mem_cons_self)
          obtain ⟨T₀, hT₀, hT₀_ev⟩ := List.any_eq_true.mp hDb
          obtain ⟨T', hT', hT'_ev⟩ := ih.2.mpr fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')
          refine ⟨liftBlockTerm t n b T₀ ++ T', ?_, ?_⟩
          · simp only [dnfChoices, List.mem_flatMap, List.mem_map]
            exact ⟨liftBlockTerm t n b T₀, ⟨T₀, hT₀, rfl⟩, T', hT', rfl⟩
          · have hsp := (liftBlockTerm_spec t n b T₀ xs).2.2
            rw [← hsp] at hT₀_ev
            simpa [Term.eval] using And.intro hT₀_ev hT'_ev

/-- Width and exact evaluation of `compDNF` for monotone outer `g` and arbitrary DNF `D`. -/
theorem compDNF_eval_width (t n ℓ : ℕ) (g : (Fin t → Bool) → Bool) (D : DNF n)
    (hg_mono : ∀ v₁ v₂ : Fin t → Bool, (∀ b, v₁ b = true → v₂ b = true) →
      g v₁ = true → g v₂ = true)
    (hw : D.hasWidth ℓ) :
    (∀ xs : Fin t → Fin n → Bool,
      (compDNF t n g D).eval (flattenFunEquiv t n xs) = g (fun b => D.eval (xs b))) ∧
      (compDNF t n g D).hasWidth (t * ℓ) := by
  have hwidth : (compDNF t n g D).hasWidth (t * ℓ) := by
    intro T hT
    unfold compDNF at hT
    simp only [List.mem_flatMap, List.mem_filter] at hT
    obtain ⟨v, _, hTc⟩ := hT
    set H := (List.finRange t).filter (fun b => v b)
    have hHlen : H.length ≤ t := ((List.filter_sublist).length_le).trans (by simp)
    have hlen := (dnfChoices_eval_width t n ℓ D hw H (fun _ _ => false)).1 T hTc
    exact hlen.trans (Nat.mul_le_mul_right ℓ hHlen)
  refine ⟨?_, hwidth⟩
  intro xs
  have hev_iff : (compDNF t n g D).eval (flattenFunEquiv t n xs) = true ↔
      g (fun b => D.eval (xs b)) = true := by
    constructor
    · intro h
      unfold compDNF DNF.eval at h
      simp only [List.any_eq_true, List.mem_flatMap, List.mem_filter] at h
      obtain ⟨T, ⟨v, ⟨_, hgv⟩, hTc⟩, hTev⟩ := h
      set H := (List.finRange t).filter (fun b => v b)
      have hblocks := (dnfChoices_eval_width t n ℓ D hw H xs).2.mp ⟨T, hTc, hTev⟩
      refine hg_mono v (fun b => D.eval (xs b)) (fun b hb => ?_) hgv
      exact hblocks b (List.mem_filter.mpr ⟨List.mem_finRange b, hb⟩)
    · intro hg
      let v : Fin t → Bool := fun b => D.eval (xs b)
      set H := (List.finRange t).filter (fun b => v b)
      have hblocks : ∀ b ∈ H, D.eval (xs b) = true := fun b hb => by
        simpa [H, v] using (List.mem_filter.mp hb).2
      obtain ⟨T, hT, hTev⟩ := (dnfChoices_eval_width t n ℓ D hw H xs).2.mpr hblocks
      unfold compDNF DNF.eval
      refine List.any_eq_true.mpr ⟨T, List.mem_flatMap.mpr ⟨v, ?_, hT⟩, hTev⟩
      exact List.mem_filter.mpr ⟨mem_allVecs v, hg⟩
  cases h1 : (compDNF t n g D).eval (flattenFunEquiv t n xs) <;>
    cases h2 : g (fun b => D.eval (xs b))
  · rfl
  · exact absurd (hev_iff.mpr h2) (by simp [h1])
  · exact absurd (hev_iff.mp h1) (by simp [h2])
  · rfl

/-- `liftPrefixDNF` preserves DNF width without requiring positive-literal restriction. -/
theorem liftPrefixDNF_hasWidth {n₀ N : ℕ} (hle : n₀ ≤ N) (F : DNF n₀) (k : ℕ)
    (hw : F.hasWidth k) : (liftPrefixDNF hle F).hasWidth k := by
  intro T hT
  obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
  rw [List.length_map]
  exact hw T₀ hT₀

/-- Parametric `Theorem 14` construction (`w`-XOR tradeoff for fixed scale `h ≥ 19` and
width parameter `w ≥ 140` with `w ^ 4 ≤ N`). -/
theorem aggm25_thm14_parametric {h w N : ℕ} (hh : 19 ≤ h) (hw : 140 ≤ w)
    (hle : blockBitsW h w ≤ N) (hN_ub : N ≤ blockBitsWBound (h + 1) w) (hw4 : w ^ 4 ≤ N) :
    let t := 512 * h * w
    let n := aggmwSize h w
    let k := Nat.floor ((N : ℝ) ^ (1 / 24 : ℝ))
    let D₀ := prodBoolDist t n (aggmwDist h w (by omega))
    let D := padPrefixDist hle D₀
    let α := (probEvent (aggmwDist h w (by omega)) (fun x => (aggmwDNF h w).eval x = true) +
        probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmwDNF h w).eval u = true)) / 2
    let F₀ := compDNF t n (threshBool t α) (aggmwDNF h w)
    let F := liftPrefixDNF hle F₀
    IsMultEpsKIndep D ((N : ℝ) ^ (-(w : ℝ) / 16)) k ∧
      F.hasWidth (t * ((h * w + 1) * (2 * h) + w)) ∧
      (3 / 4 : ℝ) ≤
        probEvent D (fun x => F.eval x = true) -
          probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true) := by
  intro t n k D₀ D α F₀ F
  have hh1 : 1 ≤ h := by omega
  have hw1 : 1 ≤ w := by omega
  have ht1 : 1 ≤ t := Nat.succ_le_of_lt (by positivity)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := thm14_poly_bounds hh hw
  have hC_ub : 512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) * 2 ^ (2 * (h + 1)) ≤
      2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h) := by
    have hp1 : 4 * (h + 1) ^ 2 + 1 ≤ 5 * (h + 1) ^ 2 := by nlinarith
    calc
      512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) * 2 ^ (2 * (h + 1))
          = 512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) * (4 * 2 ^ (2 * h)) := by
            rw [show 2 * (h + 1) = 2 * h + 2 by ring, pow_add, show 2 ^ 2 = 4 by norm_num]; ring
      _ ≤ 512 * (h + 1) * (5 * (h + 1) ^ 2) * (4 * 2 ^ (2 * h)) := by gcongr
      _ = 10240 * (h + 1) ^ 3 * 2 ^ (2 * h) := by ring
      _ ≤ 2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h) := by
            have h14 : 10240 ≤ 2 ^ 14 := by decide
            gcongr
  have hw2_bound : w ^ 2 ≤ 2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h) := by
    have h4_le : w ^ 2 * w ^ 2 ≤ w ^ 2 * (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) := by
      calc
        w ^ 2 * w ^ 2 = w ^ 4 := by ring
        _ ≤ N := hw4
        _ ≤ blockBitsWBound (h + 1) w := hN_ub
        _ = (512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) * 2 ^ (2 * (h + 1))) * w ^ 2 := by
              unfold blockBitsWBound; ring
        _ ≤ (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) * w ^ 2 := Nat.mul_le_mul_right _ hC_ub
        _ = w ^ 2 * (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) := by ring
    exact Nat.le_of_mul_le_mul_left h4_le (by positivity)
  have hN_8h : N ≤ 2 ^ (8 * h) := by
    calc
      N ≤ (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) * w ^ 2 := by
            calc
              N ≤ blockBitsWBound (h + 1) w := hN_ub
              _ = (512 * (h + 1) * (4 * (h + 1) ^ 2 + 1) * 2 ^ (2 * (h + 1))) * w ^ 2 := by
                    unfold blockBitsWBound; ring
              _ ≤ _ := Nat.mul_le_mul_right _ hC_ub
      _ ≤ (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) * (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) :=
            Nat.mul_le_mul_left _ hw2_bound
      _ = (2 ^ 28 * (h + 1) ^ 6) * 2 ^ (4 * h) := by
            have h4h : 2 ^ (2 * h) * 2 ^ (2 * h) = 2 ^ (4 * h) := by
              rw [← pow_add, show 2 * h + 2 * h = 4 * h by ring]
            calc
              (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) * (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h))
                  = (2 ^ 28 * (h + 1) ^ 6) * (2 ^ (2 * h) * 2 ^ (2 * h)) := by ring
              _ = (2 ^ 28 * (h + 1) ^ 6) * 2 ^ (4 * h) := by rw [h4h]
      _ ≤ 2 ^ (4 * h) * 2 ^ (4 * h) := Nat.mul_le_mul_right _ hb2
      _ = 2 ^ (8 * h) := by rw [← pow_add, show 4 * h + 4 * h = 8 * h by ring]
  have hhw_2h : 2 * (h * w) ≤ 2 ^ (2 * h) := by
    have hsq : (2 * (h * w)) ^ 2 ≤ (2 ^ (2 * h)) ^ 2 := by
      calc
        (2 * (h * w)) ^ 2 = 4 * h ^ 2 * w ^ 2 := by ring
        _ ≤ 4 * (h + 1) ^ 2 * (2 ^ 14 * (h + 1) ^ 3 * 2 ^ (2 * h)) := by gcongr; omega
        _ = (2 ^ 16 * (h + 1) ^ 5) * 2 ^ (2 * h) := by ring
        _ ≤ 2 ^ (2 * h) * 2 ^ (2 * h) := Nat.mul_le_mul_right _ hb1
        _ = (2 ^ (2 * h)) ^ 2 := by ring
    exact_mod_cast le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity) (by exact_mod_cast hsq)
  have hk_24 : k ^ 24 ≤ N := by
    have hk_r : (k : ℝ) ≤ (N : ℝ) ^ (1 / 24 : ℝ) := Nat.floor_le (by positivity)
    have hpow24 : (k : ℝ) ^ 24 ≤ ((N : ℝ) ^ (1 / 24 : ℝ)) ^ (24 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk_r 24
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 24 : ℝ)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg N), show (1 / 24 : ℝ) * ((24 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpow24
    exact_mod_cast hpow24
  have hk_2m1 : k ≤ 2 ^ (2 * h - 1) := by
    have hle24 : k ^ 24 ≤ (2 ^ (2 * h - 1)) ^ 24 := by
      have hexp : 8 * h ≤ 24 * (2 * h - 1) := by omega
      calc
        k ^ 24 ≤ N := hk_24
        _ ≤ 2 ^ (8 * h) := hN_8h
        _ ≤ 2 ^ (24 * (2 * h - 1)) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = (2 ^ (2 * h - 1)) ^ 24 := by rw [← pow_mul, mul_comm 24 _]
    exact_mod_cast le_of_pow_le_pow_left₀ (by omega : 24 ≠ 0) (by positivity)
      (by exact_mod_cast hle24)
  set ε₀ : ℝ := 2 * (k : ℝ) ^ w * (1 / 2 : ℝ) ^ (h * w)
  have hε₀_nn : 0 ≤ ε₀ := by positivity
  have hmult_blk : IsMultEpsKIndep (aggmwDist h w hw1) ε₀ k :=
    aggmwDist_indep_lemma hh1 hw1 hk_2m1
  have hN_ge_2_38 : 2 ^ (2 * h) ≤ N :=
    (blockBitsW_bounds hh1 hw1).1.trans hle
  have hN_pos : 1 ≤ N := (Nat.one_le_pow (2 * h) 2 (by omega)).trans hN_ge_2_38
  have hnat48 : (2048 * h * w) ^ 48 * k ^ (48 * w) * N ^ (3 * w) ≤ (2 ^ (h * w)) ^ 48 := by
    have hlin : 2048 * h * w ≤ 2 ^ (h + w) := by
      have hw_2w : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
      rw [pow_add]
      exact Nat.mul_le_mul hb3 hw_2w
    have hcoeff6 : (2048 * h * w) ^ 6 ≤ 2 ^ (h * w) := by
      calc
        (2048 * h * w) ^ 6 ≤ (2 ^ (h + w)) ^ 6 := Nat.pow_le_pow_left hlin 6
        _ = 2 ^ (6 * h + 6 * w) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (h * w) := Nat.pow_le_pow_right (by norm_num) hb4
    have hcoeff48 : (2048 * h * w) ^ 48 ≤ 2 ^ (8 * (h * w)) := by
      have h8 : 48 = 6 * 8 := by norm_num
      calc
        (2048 * h * w) ^ 48 = ((2048 * h * w) ^ 6) ^ 8 := by rw [← pow_mul]
        _ ≤ (2 ^ (h * w)) ^ 8 := Nat.pow_le_pow_left hcoeff6 8
        _ = 2 ^ (8 * (h * w)) := by rw [← pow_mul, mul_comm (h * w) 8]
    have hkN : k ^ (48 * w) * N ^ (3 * w) ≤ 2 ^ (40 * (h * w)) := by
      calc
        k ^ (48 * w) * N ^ (3 * w) = (k ^ 24) ^ (2 * w) * N ^ (3 * w) := by
            rw [← pow_mul]; ring_nf
        _ ≤ N ^ (2 * w) * N ^ (3 * w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk_24 _)
        _ = N ^ (5 * w) := by rw [← pow_add, show 2 * w + 3 * w = 5 * w by ring]
        _ ≤ (2 ^ (8 * h)) ^ (5 * w) := Nat.pow_le_pow_left hN_8h _
        _ = 2 ^ (40 * (h * w)) := by rw [← pow_mul]; ring_nf
    calc
      (2048 * h * w) ^ 48 * k ^ (48 * w) * N ^ (3 * w)
          ≤ 2 ^ (8 * (h * w)) * 2 ^ (40 * (h * w)) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul hcoeff48 hkN
      _ = 2 ^ (48 * (h * w)) := by rw [← pow_add]; ring_nf
      _ = (2 ^ (h * w)) ^ 48 := by rw [← pow_mul, mul_comm (h * w) 48]
  have hpow16 : (2 * (t : ℝ) * ε₀) ^ 16 * (N : ℝ) ^ w ≤ 1 := by
    have h48_le : ((2 * (t : ℝ) * ε₀) ^ 16 * (N : ℝ) ^ w) ^ 3 ≤ 1 := by
      have heq_t : 2 * (t : ℝ) * ε₀ =
          ((2048 * h * w : ℕ) : ℝ) * (k : ℝ) ^ w / ((2 ^ (h * w) : ℕ) : ℝ) := by
        dsimp only [t, ε₀]
        push_cast
        rw [one_div, inv_pow, div_eq_mul_inv]
        ring
      rw [heq_t, mul_pow, ← pow_mul, show 16 * 3 = 48 by norm_num, div_pow, mul_pow,
        ← pow_mul, div_mul_eq_mul_div, div_le_one (by positivity)]
      have hcast : (((2048 * h * w : ℕ) : ℝ) ^ 48 * (k : ℝ) ^ (w * 48)) *
          ((N : ℝ) ^ w) ^ 3 ≤ ((2 ^ (h * w) : ℕ) : ℝ) ^ 48 := by
        have hnat' : (((2048 * h * w) ^ 48 * k ^ (48 * w) * N ^ (3 * w) : ℕ) : ℝ) ≤
            (((2 ^ (h * w)) ^ 48 : ℕ) : ℝ) := by exact_mod_cast hnat48
        calc
          (((2048 * h * w : ℕ) : ℝ) ^ 48 * (k : ℝ) ^ (w * 48)) * ((N : ℝ) ^ w) ^ 3
              = (((2048 * h * w) ^ 48 * k ^ (48 * w) * N ^ (3 * w) : ℕ) : ℝ) := by
                push_cast; rw [← pow_mul, mul_comm w 48]; ring
          _ ≤ (((2 ^ (h * w)) ^ 48 : ℕ) : ℝ) := hnat'
          _ = ((2 ^ (h * w) : ℕ) : ℝ) ^ 48 := by push_cast; rfl
      exact hcast
    exact le_of_pow_le_pow_left₀ (by omega : 3 ≠ 0) (by norm_num) (by simpa only [one_pow] using h48_le)
  have hden_pos : (0 : ℝ) < ((2 ^ (h * w) : ℕ) : ℝ) := by positivity
  have heps_N : 2 * (t : ℝ) * ε₀ ≤ (N : ℝ) ^ (-(w : ℝ) / 16) := by
    have hnum_nn : 0 ≤ 2 * (t : ℝ) * ε₀ := by positivity
    have hsub := div_le_rpow_neg_of_pow_mul_le (num := 2 * (t : ℝ) * ε₀) (den := 1)
      (p := 16) (w := w) (by omega) hN_pos hnum_nn (by norm_num) (by
        simpa [div_one] using hpow16)
    simpa [div_one, neg_div] using hsub
  have htε₀_half : (t : ℝ) * ε₀ ≤ 1 / 2 := by
    have hN_16 : (2 ^ 16 : ℝ) ≤ (N : ℝ) ^ w := by
      have h38 : 2 ^ 16 ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnw : 2 ^ 16 ≤ N ^ w := (h38.trans hN_ge_2_38).trans (Nat.le_self_pow (by omega) N)
      exact_mod_cast hnw
    have hlt1 : 2 * (t : ℝ) * ε₀ ≤ 1 / 2 := by
      refine le_of_pow_le_pow_left₀ (by omega : 16 ≠ 0) (by norm_num) ?_
      have hinv16 : ((1 / 2 : ℝ) ^ 16) = ((2 ^ 16 : ℝ)⁻¹) := by norm_num
      calc
        (2 * (t : ℝ) * ε₀) ^ 16
            = ((2 * (t : ℝ) * ε₀) ^ 16 * (N : ℝ) ^ w) / (N : ℝ) ^ w := by
              have : (N : ℝ) ^ w ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
              field_simp [this]
        _ ≤ 1 / (N : ℝ) ^ w := div_le_div_of_nonneg_right hpow16 (by positivity)
        _ ≤ 1 / (2 ^ 16 : ℝ) := one_div_le_one_div_of_le (by norm_num) hN_16
        _ = (1 / 2 : ℝ) ^ 16 := by norm_num
    linarith [show 0 ≤ (t : ℝ) * ε₀ by positivity]
  have hD₀_indep : IsMultEpsKIndep D₀ (2 * (t : ℝ) * ε₀) k :=
    aggm25_lemma13_prod hε₀_nn htε₀_half hmult_blk
  have hD₀_N : IsMultEpsKIndep D₀ ((N : ℝ) ^ (-(w : ℝ) / 16)) k := hD₀_indep.mono heps_N le_rfl
  obtain ⟨hdnf_ev, hdnf_w⟩ := aggmwDNF_spec hh1 (w := w)
  obtain ⟨hF₀_ev, hF₀_w⟩ := compDNF_eval_width t n ((h * w + 1) * (2 * h) + w)
    (threshBool t α) (aggmwDNF h w) (fun _ _ hle' h1 => threshBool_monotone t α hle' h1) hdnf_w
  have hF_w := liftPrefixDNF_hasWidth hle F₀ (t * ((h * w + 1) * (2 * h) + w)) hF₀_w
  obtain ⟨hD_indep, hD_prob, hU_prob⟩ := padPrefixDist_spec hle hD₀_N F₀
  have hamp : (3 / 4 : ℝ) ≤
      probEvent D₀ (fun x => F₀.eval x = true) -
        probEvent (unifProbDist (Fin (t * n) → Bool)) (fun u => F₀.eval u = true) := by
    have hδ_pos : (0 : ℝ) < 1 / (8 * Real.sqrt ((h * w : ℕ) : ℝ)) := by positivity
    have h7 := aggmw_advantage_lb hh1 hw1 hhw_2h
    have hadv : 1 / (8 * Real.sqrt ((h * w : ℕ) : ℝ)) ≤
        probEvent (aggmwDist h w hw1) (fun x => (aggmwDNF h w).eval x = true) -
          probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmwDNF h w).eval u = true) := by
      have he1 : probEvent (aggmwDist h w hw1) (fun x => (aggmwDNF h w).eval x = true) =
          probEvent (aggmwDist h w hw1) (fun x => aggmwF h w x = true) := by
        unfold probEvent; simp_rw [hdnf_ev]
      have he2 : probEvent (unifProbDist (Fin n → Bool)) (fun u => (aggmwDNF h w).eval u = true) =
          probEvent (unifProbDist (Fin n → Bool)) (fun u => aggmwF h w u = true) := by
        unfold probEvent; simp_rw [hdnf_ev]
      rw [he1, he2]
      exact h7
    have ht_ge : (8 : ℝ) ≤ (t : ℝ) * (1 / (8 * Real.sqrt ((h * w : ℕ) : ℝ))) ^ 2 := by
      have hhw_pos : (0 : ℝ) < ((h * w : ℕ) : ℝ) := by positivity
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hhw_pos.le]
      have heq : (t : ℝ) * (1 / (8 ^ 2 * ((h * w : ℕ) : ℝ))) = 8 := by
        dsimp only [t]; push_cast; field_simp [hhw_pos.ne']; ring
      linarith
    have hcheb := aggm25_lemma11_rational_chebyshev_amp (aggmwDist h w hw1)
      (unifProbDist (Fin n → Bool)) (fun x => (aggmwDNF h w).eval x) hδ_pos hadv ht1 ht_ge
    dsimp only at hcheb
    have hmap_D : probEvent D₀ (fun x => F₀.eval x = true) =
        probEvent (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin n → Bool) t
            (fun _ => aggmwDist h w hw1))
          (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmwDNF h w).eval (xs b))) := by
      unfold D₀ prodBoolDist
      rw [probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hiff : F₀.eval (flattenFunEquiv t n xs) = true ↔
          (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmwDNF h w).eval (xs b)) := by
        rw [hF₀_ev xs]
        unfold threshBool
        rw [decide_eq_true_eq]
      by_cases hc : F₀.eval (flattenFunEquiv t n xs) = true
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    have hmap_U : probEvent (unifProbDist (Fin (t * n) → Bool)) (fun u => F₀.eval u = true) =
        probEvent (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin n → Bool) t
            (fun _ => unifProbDist (Fin n → Bool)))
          (fun us => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmwDNF h w).eval (us b))) := by
      have hflat : mapProbDist (flattenFunEquiv t n)
            (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin n → Bool) t
              (fun _ => unifProbDist (Fin n → Bool))) =
          unifProbDist (Fin (t * n) → Bool) := by
        rw [← unifProbDist_fin_eq_prodSeq (Fin n → Bool) t,
          mapProbDist_equiv_unif (flattenFunEquiv t n)]
      rw [← hflat, probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun us _ => ?_
      have hiff : F₀.eval (flattenFunEquiv t n us) = true ↔
          (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((aggmwDNF h w).eval (us b)) := by
        rw [hF₀_ev us]
        unfold threshBool
        rw [decide_eq_true_eq]
      by_cases hc : F₀.eval (flattenFunEquiv t n us) = true
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    rw [hmap_D, hmap_U]
    exact hcheb
  rw [hD_prob, hU_prob]
  exact ⟨hD_indep, hF_w, hamp⟩

/-- **Universal `Theorem 14` (`w`-XOR Width–Error Tradeoff, `[AGGM25-E5]`, `[P2-AGGM25-E8](a)`):**
For every `N ≥ 2 ^ 140` and `w` satisfying `Nat.log 2 N ≤ w` and `w ^ 4 ≤ N` (which also gives
`w ^ 3 ≤ N` and `w ≤ N^{1/4}`), there explicitly exist `D` and a `DNF N` of width `≤ 256 * w ^ 5`
such that `D` is `(N^{-w/16}, ⌊N^{1/24}⌋)`-independent yet distinguished from uniform with
advantage `≥ 3 / 4`. -/
theorem aggm25_thm14_w_xor_tradeoff :
    ∀ {N w : ℕ}, 2 ^ 140 ≤ N → Nat.log 2 N ≤ w → w ^ 4 ≤ N →
      ∃ (D : ProbDist (Fin N → Bool)) (F : DNF N),
        IsMultEpsKIndep D ((N : ℝ) ^ (-(w : ℝ) / 16)) (Nat.floor ((N : ℝ) ^ (1 / 24 : ℝ))) ∧
        F.hasWidth (256 * w ^ 5) ∧
        (3 / 4 : ℝ) ≤
          probEvent D (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true) := by
  intro N w hN hlog hw4
  have hw_ge : 140 ≤ w := by
    have h140 : 140 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) hN
    omega
  have hex : ∃ h : ℕ, N < blockBitsWBound (h + 1) w := by
    refine ⟨N, ?_⟩
    have hpow : N < 2 ^ (2 * (N + 1)) :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (show N ≤ 2 * (N + 1) by omega))
    unfold blockBitsWBound
    have hcoeff : 1 ≤ 512 * (N + 1) * w ^ 2 * (4 * (N + 1) ^ 2 + 1) :=
      Nat.succ_le_of_lt (by positivity)
    exact hpow.trans_le (Nat.le_mul_of_pos_left _ hcoeff)
  let h : ℕ := @Nat.find (fun h => N < blockBitsWBound (h + 1) w) (Classical.decPred _) hex
  have hN_lt : N < blockBitsWBound (h + 1) w :=
    @Nat.find_spec (fun h => N < blockBitsWBound (h + 1) w) (Classical.decPred _) hex
  have hh_ge : 19 ≤ h := by
    by_contra hlt
    push Not at hlt
    have hmono : blockBitsWBound (h + 1) w ≤ blockBitsWBound 19 w := by
      unfold blockBitsWBound
      have h1 : h + 1 ≤ 19 := by omega
      gcongr
    have h19 : blockBitsWBound 19 w ≤ 2 ^ 70 * w ^ 2 := blockBitsWBound_19_le w
    have hsq : (blockBitsWBound (h + 1) w) ^ 2 ≤ N ^ 2 := by
      calc
        (blockBitsWBound (h + 1) w) ^ 2 ≤ (2 ^ 70 * w ^ 2) ^ 2 :=
            Nat.pow_le_pow_left (hmono.trans h19) 2
        _ = 2 ^ 140 * w ^ 4 := by ring
        _ ≤ N * N := Nat.mul_le_mul hN hw4
        _ = N ^ 2 := by ring
    have hleN : blockBitsWBound (h + 1) w ≤ N := by
      exact_mod_cast le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity)
        (by exact_mod_cast hsq)
    omega
  have hh_pos : 1 ≤ h := by omega
  have hw_pos : 1 ≤ w := by omega
  have hpred_lt : h - 1 < h := by omega
  have hmin := @Nat.find_min (fun h => N < blockBitsWBound (h + 1) w) (Classical.decPred _)
    hex (h - 1) hpred_lt
  have hbound_le : blockBitsWBound h w ≤ N := by
    have : ¬ N < blockBitsWBound (h - 1 + 1) w := hmin
    have hid : h - 1 + 1 = h := by omega
    rw [hid] at this
    omega
  have hbits_le : blockBitsW h w ≤ N := (blockBitsW_bounds hh_pos hw_pos).2.trans hbound_le
  have h2h_le : 2 * h ≤ w := by
    refine le_trans (Nat.le_log_of_pow_le (by omega) ?_) hlog
    exact (blockBitsW_bounds hh_pos hw_pos).1.trans hbits_le
  have hw_le : (512 * h * w) * ((h * w + 1) * (2 * h) + w) ≤ 256 * w ^ 5 := by
    have h_inner : 2 * ((h * w + 1) * (2 * h) + w) ≤ 2 * w ^ 3 := by
      have hh2 : (2 * h) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left h2h_le 2
      have hw3 : 4 * h + 2 * w ≤ w ^ 3 := by
        have h1 : w ≤ w ^ 2 := Nat.le_self_pow (by omega) w
        have h2 : w ^ 2 ≤ w ^ 3 := by
          calc
            w ^ 2 = 1 * w ^ 2 := by ring
            _ ≤ w * w ^ 2 := Nat.mul_le_mul_right _ hw_pos
            _ = w ^ 3 := by ring
        nlinarith [h2h_le, hw_ge]
      have hm : (2 * h) ^ 2 * w ≤ w ^ 3 := by
        calc
          (2 * h) ^ 2 * w ≤ w ^ 2 * w := Nat.mul_le_mul_right w hh2
          _ = w ^ 3 := by ring
      nlinarith
    calc
      (512 * h * w) * ((h * w + 1) * (2 * h) + w)
          = (128 * (2 * h) * w) * (2 * ((h * w + 1) * (2 * h) + w)) := by ring
      _ ≤ (128 * w * w) * (2 * w ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 128 h2h_le)) h_inner
      _ = 256 * w ^ 5 := by ring
  obtain ⟨hD_indep, hF_w, hF_adv⟩ := aggm25_thm14_parametric hh_ge hw_ge hbits_le hN_lt.le hw4
  exact ⟨_, _, hD_indep, fun T hT => (hF_w T hT).trans hw_le, hF_adv⟩

/-- **Cold-P2 Feasibility Counterexample (`[P2-AGGM25-E8](a)`):**
Setting `w = N` (above any polynomial upper bound `w ≤ N^{1/3}`) cannot embed into `N`-bit inputs
even with a single Tribes block (`h = 1`): `blockBitsW h N > 2 * N > N` for every `h ≥ 1, N ≥ 1`,
showing the unstated polynomial upper bound `w ≤ N^{O(1)}` is essential in `Theorem 14`. -/
theorem aggm25_thm14_w_eq_n_infeasible_witness {h N : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N) :
    2 * N ≤ aggmwSize h N ∧ N < blockBitsW h N := by
  have h1 : 2 ^ (2 * h) ≥ 4 := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hagg : 4 * N ≤ aggmwSize h N := by
    unfold aggmwSize
    have hm : N * 4 ≤ N * 2 ^ (2 * h) := Nat.mul_le_mul_left N h1
    omega
  refine ⟨by omega, ?_⟩
  have hmul : 1 ≤ 512 * h * N := Nat.succ_le_of_lt (by positivity)
  have hb : 4 * N ≤ blockBitsW h N := by
    unfold blockBitsW
    calc
      4 * N ≤ 1 * aggmwSize h N := by simpa using hagg
      _ ≤ (512 * h * N) * aggmwSize h N := Nat.mul_le_mul_right _ hmul
  omega

end WXorTheorem14

/-! ## Section 2: Monotone Circuits, Exponential DNF Width, & Classical Barrier Links -/

section MonotoneAndBarrierConnections

open BoundedDepthFregeAndInterpolation

private theorem getElem_append_singleton {α : Type*} (xs : List α) (g : α)
    (hi : xs.length < (xs ++ [g]).length) :
    GetElem.getElem (xs ++ [g]) xs.length hi = g := by
  simp

/-- Compile a `Term n` over an accumulator gate list into `(gates, outputWire)` using only `MonoGate.and`. -/
def posTermMonoGates {n : ℕ} (acc : List (MonoGate n)) :
    Term n → List (MonoGate n) × MonoWire n
  | [] => (acc, .const true)
  | l :: ls =>
      let res := posTermMonoGates acc ls
      (res.1 ++ [.and (.var l.var) res.2], .gate res.1.length)

private theorem posTermMonoGates_spec {n : ℕ} (acc : List (MonoGate n))
    (hacc : ∀ (i : ℕ) (hi : i < acc.length), acc[i].valid i = true) :
    ∀ (T : Term n),
      let res := posTermMonoGates acc T
      (∃ ext, res.1 = acc ++ ext) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : ℕ) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      ((∀ l ∈ T, l.pos = true) → ∀ z : Fin n → Bool,
        res.2.eval z (evalMonoGates z res.1 []) = T.eval z)
  | [] => ⟨⟨[], (List.append_nil acc).symm⟩, rfl, hacc, fun _ _ => rfl⟩
  | l :: ls => by
      have ih := posTermMonoGates_spec acc hacc ls
      obtain ⟨⟨ext, hgs⟩, hwv, hvalid, heval⟩ := ih
      set gs := (posTermMonoGates acc ls).1
      set w := (posTermMonoGates acc ls).2
      refine ⟨⟨ext ++ [.and (.var l.var) w], ?_⟩, ?_, ?_, ?_⟩
      · change gs ++ [.and (.var l.var) w] = acc ++ (ext ++ [.and (.var l.var) w])
        rw [hgs, List.append_assoc]
      · simp [posTermMonoGates, MonoWire.valid]
      · intro i hi
        have hlen : (gs ++ [MonoGate.and (MonoWire.var l.var) w]).length = gs.length + 1 := by simp
        dsimp only [posTermMonoGates] at hi ⊢
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hi)) with hlt | heq
        · rw [List.getElem_append_left hlt]
          exact hvalid i hlt
        · subst heq
          have hget :
              GetElem.getElem (gs ++ [MonoGate.and (MonoWire.var l.var) w]) gs.length (by simp) =
                MonoGate.and (MonoWire.var l.var) w :=
            getElem_append_singleton gs (MonoGate.and (MonoWire.var l.var) w) (by simp)
          change MonoGate.valid gs.length
            (GetElem.getElem (gs ++ [MonoGate.and (MonoWire.var l.var) w]) gs.length (by simp)) = true
          rw [hget]
          simp only [MonoGate.valid, Bool.and_eq_true]
          exact ⟨rfl, hwv⟩
      · intro hpos z
        have hl_pos : l.pos = true := hpos l List.mem_cons_self
        have hls_pos : ∀ l' ∈ ls, l'.pos = true := fun l' hl' =>
          hpos l' (List.mem_cons_of_mem _ hl')
        change (MonoWire.gate gs.length).eval z (evalMonoGates z (gs ++ [.and (.var l.var) w]) []) =
          Term.eval z (l :: ls)
        rw [MonoWire.eval, evalMonoGates_snoc_getD]
        change (z l.var && w.eval z (evalMonoGates z gs [])) = (l.eval z && Term.eval z ls)
        rw [heval hls_pos z]
        simp [Lit.eval, hl_pos]

/-- Compile a `DNF n` over an accumulator gate list into `(gates, outputWire)` using `MonoGate.and`/`or`. -/
def posDNFMonoGates {n : ℕ} (acc : List (MonoGate n)) :
    DNF n → List (MonoGate n) × MonoWire n
  | [] => (acc, .const false)
  | T :: Ts =>
      let rT := posTermMonoGates acc T
      let rTs := posDNFMonoGates rT.1 Ts
      (rTs.1 ++ [.or rT.2 rTs.2], .gate rTs.1.length)

private theorem posDNFMonoGates_spec {n : ℕ} :
    ∀ (F : DNF n) (acc : List (MonoGate n)),
      (∀ (i : ℕ) (hi : i < acc.length), acc[i].valid i = true) →
      let res := posDNFMonoGates acc F
      (∃ ext, res.1 = acc ++ ext) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : ℕ) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      ((∀ T ∈ F, ∀ l ∈ T, l.pos = true) → ∀ z : Fin n → Bool,
        res.2.eval z (evalMonoGates z res.1 []) = F.eval z)
  | [], acc, hacc => ⟨⟨[], (List.append_nil acc).symm⟩, rfl, hacc, fun _ _ => rfl⟩
  | T :: Ts, acc, hacc => by
      obtain ⟨⟨e1, hgs1⟩, hw1, hval1, hev1⟩ := posTermMonoGates_spec acc hacc T
      set gs1 := (posTermMonoGates acc T).1
      set wT := (posTermMonoGates acc T).2
      obtain ⟨⟨e2, hgs2⟩, hw2, hval2, hev2⟩ := posDNFMonoGates_spec Ts gs1 hval1
      set gs2 := (posDNFMonoGates gs1 Ts).1
      set wTs := (posDNFMonoGates gs1 Ts).2
      have hle : gs1.length ≤ gs2.length := by rw [hgs2, List.length_append]; omega
      have hw1' : wT.valid gs2.length = true := MonoWire.valid_mono hle hw1
      refine ⟨⟨e1 ++ (e2 ++ [.or wT wTs]), ?_⟩, ?_, ?_, ?_⟩
      · change gs2 ++ [.or wT wTs] = acc ++ (e1 ++ (e2 ++ [.or wT wTs]))
        rw [hgs2, hgs1, List.append_assoc, List.append_assoc]
      · simp [posDNFMonoGates, MonoWire.valid]
      · intro i hi
        have hlen : (gs2 ++ [MonoGate.or wT wTs]).length = gs2.length + 1 := by simp
        dsimp only [posDNFMonoGates] at hi ⊢
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hi)) with hlt | heq
        · rw [List.getElem_append_left hlt]
          exact hval2 i hlt
        · subst heq
          have hget :
              GetElem.getElem (gs2 ++ [MonoGate.or wT wTs]) gs2.length (by simp) =
                MonoGate.or wT wTs :=
            getElem_append_singleton gs2 (MonoGate.or wT wTs) (by simp)
          change MonoGate.valid gs2.length
            (GetElem.getElem (gs2 ++ [MonoGate.or wT wTs]) gs2.length (by simp)) = true
          rw [hget]
          simp [MonoGate.valid, hw1', hw2]
      · intro hpos z
        have hT_pos : ∀ l ∈ T, l.pos = true := hpos T List.mem_cons_self
        have hTs_pos : ∀ T' ∈ Ts, ∀ l ∈ T', l.pos = true := fun T' hT' =>
          hpos T' (List.mem_cons_of_mem _ hT')
        change (MonoWire.gate gs2.length).eval z (evalMonoGates z (gs2 ++ [.or wT wTs]) []) =
          DNF.eval (T :: Ts) z
        rw [MonoWire.eval, evalMonoGates_snoc_getD]
        change (wT.eval z (evalMonoGates z gs2 []) || wTs.eval z (evalMonoGates z gs2 [])) =
          (T.eval z || DNF.eval Ts z)
        have hwT_eq : wT.eval z (evalMonoGates z gs2 []) = wT.eval z (evalMonoGates z gs1 []) := by
          rw [hgs2]
          exact MonoWire.eval_append z gs1 e2 hw1
        rw [hwT_eq, hev1 hT_pos z, hev2 hTs_pos z]

/-- Compile any positive-literal `DNF n` into a well-formed negation-free `MonotoneCircuit n`. -/
def posDNFToMonoCircuit {n : ℕ} (F : DNF n) : MonotoneCircuit n :=
  let res := posDNFMonoGates [] F
  ⟨res.1, res.2⟩

/-- `posDNFToMonoCircuit F` is well-formed (hence monotone) and matches `F.eval` when all literals
in `F` are positive. -/
theorem posDNFToMonoCircuit_spec {n : ℕ} (F : DNF n)
    (hpos : ∀ T ∈ F, ∀ l ∈ T, l.pos = true) :
    (posDNFToMonoCircuit F).WellFormed ∧
      ∀ z : Fin n → Bool, (posDNFToMonoCircuit F).eval z = F.eval z := by
  have hs := posDNFMonoGates_spec F [] (fun i hi => by simp at hi)
  exact ⟨⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2 hpos⟩

/-- **Monotone-Circuit GLN Refutation Witness (`Theorem 1` + `MonotoneCircuit`):**
For every `N ≥ 2 ^ 380`, there explicitly exists a well-formed negation-free `MonotoneCircuit N`
and an `(N^{-1/5}, ⌊N^{1/5}⌋)`-independent distribution `D` distinguished with advantage `≥ 3/4`. -/
theorem aggm25_thm1_monotone_circuit_witness :
    ∀ N : ℕ, 2 ^ 380 ≤ N →
      ∃ (D : ProbDist (Fin N → Bool)) (C : MonotoneCircuit N),
        C.WellFormed ∧
        IsMultEpsKIndep D ((N : ℝ) ^ (-(1 / 5 : ℝ))) (Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))) ∧
        (3 / 4 : ℝ) ≤
          probEvent D (fun x => C.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => C.eval u = true) := by
  intro N hN
  obtain ⟨D, F, hD, _, hpos, hadv⟩ := aggm25_thm1_gln_refutation_dnf N hN
  obtain ⟨hwf, hev⟩ := posDNFToMonoCircuit_spec F hpos
  refine ⟨D, posDNFToMonoCircuit F, hwf, hD, ?_⟩
  have h1 : probEvent D (fun x => (posDNFToMonoCircuit F).eval x = true) =
      probEvent D (fun x => F.eval x = true) := by
    unfold probEvent; refine Finset.sum_congr rfl fun x _ => ?_; simp [hev x]
  have h2 : probEvent (unifProbDist (Fin N → Bool)) (fun u => (posDNFToMonoCircuit F).eval u = true) =
      probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true) := by
    unfold probEvent; refine Finset.sum_congr rfl fun u _ => ?_; simp [hev u]
  rwa [h1, h2]

/-- Flattened `Tribes` predicate on `m * r` variables. -/
def tribesFlatBool (m r : ℕ) (x : Fin (m * r) → Bool) : Bool :=
  tribesBool m r (fun i j => x (finProdFinEquiv (i, j)))

/-- Any `DNF (m * r)` computing `tribesFlatBool m r` (`1 ≤ m`) requires at least `r` terms. -/
theorem tribesFlatBool_dnf_size_lb {m r : ℕ} (hm : 1 ≤ m) (F : DNF (m * r))
    (hF : ∀ x : Fin (m * r) → Bool, F.eval x = tribesFlatBool m r x) :
    r ≤ F.length := by
  let M0 : Fin m → Fin r → Bool := fun i _ => if i.val = 0 then false else true
  let Mcol (j₀ : Fin r) : Fin m → Fin r → Bool := fun i j =>
    if j = j₀ then true else if i.val = 0 then false else true
  let flat : (Fin m → Fin r → Bool) → (Fin (m * r) → Bool) := fun M u =>
    M (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  have hM0_false : tribesFlatBool m r (flat M0) = false := by
    simp only [tribesFlatBool, tribesBool, decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    have h0 := hj ⟨0, hm⟩
    simp [flat, M0, finProdFinEquiv.symm_apply_apply] at h0
  have hMcol_true : ∀ j₀ : Fin r, tribesFlatBool m r (flat (Mcol j₀)) = true := by
    intro j₀
    simp only [tribesFlatBool, tribesBool, decide_eq_true_eq]
    refine ⟨j₀, fun i => ?_⟩
    dsimp only [flat]
    rw [finProdFinEquiv.symm_apply_apply]
    simp [Mcol]
  let pickTerm (j₀ : Fin r) : Term (m * r) :=
    (F.find? (fun T => T.eval (flat (Mcol j₀)))).getD []
  have hpick_spec : ∀ j₀ : Fin r, pickTerm j₀ ∈ F ∧ (pickTerm j₀).eval (flat (Mcol j₀)) = true := by
    intro j₀
    have hev : F.eval (flat (Mcol j₀)) = true := by rw [hF, hMcol_true j₀]
    obtain ⟨T, hTm, hTe⟩ := List.any_eq_true.mp hev
    cases hf : F.find? (fun T => T.eval (flat (Mcol j₀))) with
    | none =>
        have hnt := List.find?_eq_none.mp hf T hTm
        simp [hTe] at hnt
    | some T' =>
        simp only [pickTerm, hf, Option.getD_some]
        exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩
  have hinj : Function.Injective pickTerm := by
    intro j₁ j₂ heq
    by_contra hne
    obtain ⟨hmem1, hev1⟩ := hpick_spec j₁
    obtain ⟨_, hev2⟩ := hpick_spec j₂
    rw [← heq] at hev2
    have hall : (pickTerm j₁).eval (flat M0) = true := by
      simp only [Term.eval, List.all_eq_true] at hev1 hev2 ⊢
      intro l hl
      let ij := finProdFinEquiv.symm l.var
      have hl_var : l.var = finProdFinEquiv ij := (finProdFinEquiv.apply_symm_apply l.var).symm
      by_cases h1 : ij.2 = j₁
      · have h2 : ij.2 ≠ j₂ := h1 ▸ hne
        have he := hev2 l hl
        have hsame : flat (Mcol j₂) l.var = flat M0 l.var := by
          rw [hl_var]
          dsimp only [flat]
          rw [finProdFinEquiv.symm_apply_apply]
          simp [Mcol, M0, h2]
        simpa [Lit.eval, hsame] using he
      · have he := hev1 l hl
        have hsame : flat (Mcol j₁) l.var = flat M0 l.var := by
          rw [hl_var]
          dsimp only [flat]
          rw [finProdFinEquiv.symm_apply_apply]
          simp [Mcol, M0, h1]
        simpa [Lit.eval, hsame] using he
    have hf0 : F.eval (flat M0) = true := List.any_eq_true.mpr ⟨pickTerm j₁, hmem1, hall⟩
    rw [hF, hM0_false] at hf0
    cases hf0
  have hsub : Finset.image pickTerm Finset.univ ⊆ F.toFinset := by
    intro T hT
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hT
    exact List.mem_toFinset.mpr (hpick_spec j₀).1
  calc
    r = (Finset.univ : Finset (Fin r)).card := by simp
    _ = (Finset.image pickTerm Finset.univ).card :=
        (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ F.toFinset.card := Finset.card_le_card hsub
    _ ≤ F.length := List.toFinset_card_le F

/-- Restrict a DNF `F` along partial constant valuation `σ : Fin n → Option Bool` and variable
embedding `ι : Fin n₀ → Fin n`, dropping falsified terms and satisfied literals. -/
def restrictEmbedDNF {n n₀ : ℕ} (σ : Fin n → Option Bool) (ι : Fin n₀ → Fin n)
    (F : DNF n) : DNF n₀ :=
  F.filterMap fun T =>
    let dec := T.foldl (fun acc (l : Lit n) => match acc with
      | none => none
      | some ls =>
          match σ l.var with
          | some b => if l.pos == b then some ls else none
          | none =>
              match (List.finRange n₀).find? (fun u => ι u == l.var) with
              | some u => some (ls ++ [⟨u, l.pos⟩])
              | none => none) (some [])
    dec

private theorem restrictEmbedDNF_eval_len {n n₀ : ℕ} (σ : Fin n → Option Bool)
    (ι : Fin n₀ → Fin n)
    (hσ_cov : ∀ v : Fin n, σ v = none → ∃ u : Fin n₀, ι u = v) (F : DNF n) :
    (restrictEmbedDNF σ ι F).length ≤ F.length ∧
      ∀ (x : Fin n₀ → Bool) (z : Fin n → Bool),
        (∀ u : Fin n₀, z (ι u) = x u) →
        (∀ v : Fin n, ∀ b : Bool, σ v = some b → z v = b) →
        (restrictEmbedDNF σ ι F).eval x = F.eval z := by
  have hlen : (restrictEmbedDNF σ ι F).length ≤ F.length := List.length_filterMap_le _ _
  refine ⟨hlen, fun x z hzx hzσ => ?_⟩
  have hterm : ∀ (T : Term n) (acc : Option (Term n₀)),
      let res := T.foldl (fun a (l : Lit n) => match a with
        | none => none
        | some ls => match σ l.var with
          | some b => if l.pos == b then some ls else none
          | none => match (List.finRange n₀).find? (fun u => ι u == l.var) with
            | some u => some (ls ++ [⟨u, l.pos⟩])
            | none => none) acc
      (res = none → (match acc with | none => False | some _ => True) → T.eval z = false) ∧
      (∀ ls' : Term n₀, res = some ls' → ∃ ls : Term n₀, acc = some ls ∧
        (ls'.eval x = true ↔ ls.eval x = true ∧ T.eval z = true)) := by
    intro T
    induction T with
    | nil =>
        intro acc
        refine ⟨fun hn => by cases acc <;> simp_all, fun ls' hs => ?_⟩
        cases acc with
        | none => simp at hs
        | some ls =>
            obtain rfl := Option.some.inj hs
            exact ⟨ls, rfl, by simp [Term.eval]⟩
    | cons l ls ih =>
        intro acc
        simp only [List.foldl_cons]
        cases acc with
        | none =>
            have ih' := ih none
            exact ⟨fun _ h => False.elim h, fun ls' hs => by
              obtain ⟨_, h1, _⟩ := ih'.2 ls' hs; cases h1⟩
        | some cur =>
            cases hσv : σ l.var with
            | some b =>
                have hzb : z l.var = b := hzσ l.var b hσv
                by_cases hpb : (l.pos == b) = true
                · have hl_eq : l.eval z = true := by
                    have h1 : l.pos = b := beq_iff_eq.mp hpb
                    simp [Lit.eval, hzb, h1]
                  simp only [hpb, ↓reduceIte]
                  obtain ⟨ih_none, ih_some⟩ := ih (some cur)
                  refine ⟨fun hn _ => ?_, fun ls' hs => ?_⟩
                  · have hls_f := ih_none hn trivial
                    cases hlz : l.eval z <;> simp_all [Term.eval]
                  · obtain ⟨cur', hcur', hiff⟩ := ih_some ls' hs
                    obtain rfl := Option.some.inj hcur'
                    exact ⟨cur, rfl, by simpa [Term.eval, hl_eq] using hiff⟩
                · have hpf : (l.pos == b) = false := Bool.eq_false_iff.mpr hpb
                  have hl_eq : l.eval z = false := by
                    have hne : l.pos ≠ b := fun h => hpb (beq_iff_eq.mpr h)
                    cases hp : l.pos <;> cases b <;> simp_all [Lit.eval]
                  simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                  have ih' := ih none
                  exact ⟨fun _ _ => by simp [Term.eval, hl_eq], fun ls' hs => by
                    obtain ⟨_, h1, _⟩ := ih'.2 ls' hs; cases h1⟩
            | none =>
                obtain ⟨u₀, hu₀⟩ := hσ_cov l.var hσv
                have hfind_ne : (List.finRange n₀).find? (fun u => ι u == l.var) ≠ none := by
                  intro hnone
                  have hf := List.find?_eq_none.mp hnone u₀ (List.mem_finRange u₀)
                  simp [hu₀] at hf
                cases hfind : (List.finRange n₀).find? (fun u => ι u == l.var) with
                | none => exact absurd hfind hfind_ne
                | some u =>
                    have hsome : (ι u == l.var) = true :=
                      List.find?_some (p := fun u : Fin n₀ => ι u == l.var) hfind
                    have hu_eq : ι u = l.var := beq_iff_eq.mp hsome
                    have hl_iff : (Lit.mk u l.pos).eval x = l.eval z := by
                      simp [Lit.eval, ← hu_eq, hzx u]
                    simp only
                    obtain ⟨ih_none, ih_some⟩ := ih (some (cur ++ [⟨u, l.pos⟩]))
                    refine ⟨fun hn _ => ?_, fun ls' hs => ?_⟩
                    · have hls_f : ls.all (Lit.eval z) = false := ih_none hn trivial
                      simp only [Term.eval, List.all_cons, hls_f, Bool.and_false]
                    · obtain ⟨cur', hcur', hiff⟩ := ih_some ls' hs
                      obtain rfl := Option.some.inj hcur'
                      refine ⟨cur, rfl, ?_⟩
                      rw [hiff]
                      simp only [Term.eval, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
                        hl_iff, Bool.and_eq_true]
                      tauto
  have hiff : (restrictEmbedDNF σ ι F).eval x = true ↔ F.eval z = true := by
    unfold restrictEmbedDNF DNF.eval
    simp only [List.any_eq_true, List.mem_filterMap]
    constructor
    · rintro ⟨T₀, ⟨T, hTm, hTf⟩, hT₀ev⟩
      obtain ⟨_, hsome⟩ := hterm T (some [])
      obtain ⟨ls, hls, hev⟩ := hsome T₀ hTf
      obtain rfl := Option.some.inj hls
      exact ⟨T, hTm, (hev.mp hT₀ev).2⟩
    · rintro ⟨T, hTm, hTev⟩
      obtain ⟨hnone, hsome⟩ := hterm T (some [])
      cases hTf : T.foldl _ (some []) with
      | none =>
          have hf := hnone hTf trivial
          rw [hf] at hTev; cases hTev
      | some T₀ =>
          obtain ⟨ls, hls, hev⟩ := hsome T₀ hTf
          obtain rfl := Option.some.inj hls
          exact ⟨T₀, ⟨T, hTm, hTf⟩, hev.mpr ⟨rfl, hTev⟩⟩
  cases hL : (restrictEmbedDNF σ ι F).eval x <;> cases hR : F.eval z
  · rfl
  · exact absurd (hiff.mpr hR) (by simp [hL])
  · exact absurd (hiff.mp hL) (by simp [hR])
  · rfl

/-- **Exponential DNF Size Lower Bound for `aggmF h` (`≥ tribesCols (2*h) ≥ 2^(2h-1)`):**
Any DNF computing `aggmF h` (`1 ≤ h`) must contain at least `tribesCols (2 * h)` terms (by fixing
`h - 1` auxiliary Tribes blocks to `true`, the rest to `false`, and all pointers to `true`). -/
theorem aggmF_dnf_size_lb {h : ℕ} (hh : 1 ≤ h)
    (F : DNF (aggmSize (2 * h) (tribesCols (2 * h))))
    (hF : ∀ z, F.eval z = aggmF h z) :
    tribesCols (2 * h) ≤ F.length ∧ 2 ^ (2 * h - 1) ≤ F.length := by
  let m := 2 * h
  let r := tribesCols m
  let ι : Fin (m * r) → Fin (aggmSize m r) := fun u =>
    let p := finProdFinEquiv.symm u
    matCoordIdx m r ⟨0, by omega⟩ p.1 p.2
  let σ : Fin (aggmSize m r) → Option Bool := fun v =>
    if hlt : v.val < m * (m * r) then
      let p1 := finProdFinEquiv.symm ⟨v.val, hlt⟩
      if p1.1.val = 0 then none
      else if p1.1.val < h then some true else some false
    else some true
  have hσ_cov : ∀ v : Fin (aggmSize m r), σ v = none → ∃ u : Fin (m * r), ι u = v := by
    intro v hv
    by_cases hlt : v.val < m * (m * r)
    · dsimp only [σ] at hv
      simp only [hlt, ↓reduceDIte] at hv
      by_cases h0 : (finProdFinEquiv.symm ⟨v.val, hlt⟩).1.val = 0
      · refine ⟨(finProdFinEquiv.symm ⟨v.val, hlt⟩).2, ?_⟩
        ext
        dsimp only [ι, matCoordIdx]
        have hf : (finProdFinEquiv.symm ⟨v.val, hlt⟩).1 = ⟨0, by omega⟩ := Fin.ext h0
        rw [finProdFinEquiv.apply_symm_apply, ← hf, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
      · simp only [h0, ↓reduceIte] at hv
        split_ifs at hv
    · dsimp only [σ] at hv
      simp only [hlt, ↓reduceDIte] at hv
      cases hv
  obtain ⟨hlen, heval⟩ := restrictEmbedDNF_eval_len σ ι hσ_cov F
  have hF0 : ∀ x : Fin (m * r) → Bool, (restrictEmbedDNF σ ι F).eval x = tribesFlatBool m r x := by
    intro x
    let A : Fin m → Fin m → Fin r → Bool := fun i k j =>
      if i.val = 0 then x (finProdFinEquiv (k, j)) else if i.val < h then true else false
    let z := aggmInputEquiv m r (A, fun _ => true)
    have hzx : ∀ u : Fin (m * r), z (ι u) = x u := fun u => by
      dsimp only [ι, z]
      rw [aggmInputEquiv_matCoordIdx]
      dsimp only [A]
      simp only [↓reduceIte]
      exact congrArg x (finProdFinEquiv.apply_symm_apply u)
    have hzσ : ∀ v b, σ v = some b → z v = b := by
      intro v b hvb
      by_cases hlt : v.val < m * (m * r)
      · let p1 := finProdFinEquiv.symm ⟨v.val, hlt⟩
        let p2 := finProdFinEquiv.symm p1.2
        have hv_eq : v = matCoordIdx m r p1.1 p2.1 p2.2 := by
          ext; dsimp only [matCoordIdx]
          have heq1 : finProdFinEquiv (p1.1, finProdFinEquiv (p2.1, p2.2)) = ⟨v.val, hlt⟩ := by
            rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
          exact (congrArg Fin.val heq1).symm
        rw [hv_eq, show z = aggmInputEquiv m r (A, fun _ => true) from rfl,
          aggmInputEquiv_matCoordIdx]
        dsimp only [σ] at hvb
        simp only [hlt, ↓reduceDIte] at hvb
        dsimp only [p1, A] at *
        by_cases h0 : (finProdFinEquiv.symm ⟨v.val, hlt⟩).1.val = 0
        · simp only [h0, ↓reduceIte] at hvb; cases hvb
        · simp only [h0, ↓reduceIte] at hvb ⊢
          by_cases hlth : (finProdFinEquiv.symm ⟨v.val, hlt⟩).1.val < h
          · simp only [hlth, ↓reduceIte, Option.some.injEq] at hvb ⊢; exact hvb
          · simp only [hlth, ↓reduceIte, Option.some.injEq] at hvb ⊢; exact hvb
      · have htot : v.val < m * (m * r) + 2 ^ m := v.isLt
        let a := (bitAddrEquiv m).symm ⟨v.val - m * (m * r), by omega⟩
        have hv_eq : v = ptrCoordIdx m r a := by
          ext; simp [ptrCoordIdx, a, Equiv.apply_symm_apply]; omega
        dsimp only [σ] at hvb
        simp only [hlt, ↓reduceDIte] at hvb
        obtain rfl := Option.some.inj hvb
        rw [hv_eq, show z = aggmInputEquiv m r (A, fun _ => true) from rfl,
          aggmInputEquiv_ptrCoordIdx]
    rw [heval x z hzx hzσ, hF z]
    unfold aggmF mAddr tribesFlatBool
    rw [(aggmInputEquiv m r).symm_apply_apply]
    dsimp only
    let a : Fin m → Bool := fun i => tribesBool m r (A i)
    have ha_eq : ∀ i : Fin m, a i =
        if i.val = 0 then tribesBool m r (fun k j => x (finProdFinEquiv (k, j)))
        else decide (i.val < h) := by
      intro i
      by_cases h0 : i.val = 0
      · simp [a, h0, A]
      · by_cases hlth : i.val < h
        · have htb : tribesBool m r (A i) = true := by
            simp only [tribesBool, decide_eq_true_eq]
            refine ⟨⟨0, tribesCols_pos m⟩, fun k => ?_⟩
            simp [A, h0, hlth]
          dsimp only [a]
          simp [h0, hlth, htb]
        · have htb : tribesBool m r (A i) = false := by
            simp only [tribesBool, decide_eq_false_iff_not]
            rintro ⟨j, hj⟩
            have hc := hj ⟨0, by omega⟩
            simp [A, h0, hlth] at hc
          dsimp only [a]
          simp [h0, hlth, htb]
    have hwt : hammingWeight a =
        (h - 1) + if tribesBool m r (fun k j => x (finProdFinEquiv (k, j))) = true then 1 else 0 := by
      let S_pos := (Finset.univ : Finset (Fin m)).filter fun i => 0 < i.val ∧ i.val < h
      have hS_pos_card : S_pos.card = h - 1 := by
        let eS : { i : Fin m // i ∈ S_pos } ≃ Fin (h - 1) :=
          { toFun := fun ⟨i, hi⟩ =>
              ⟨i.val - 1, by
                have := (Finset.mem_filter.mp hi).2
                omega⟩
            invFun := fun k =>
              ⟨⟨k.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ k.isLt)
                  (le_trans (Nat.sub_add_cancel hh).le (by dsimp only [m]; omega))⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨Nat.succ_pos _, Nat.lt_of_lt_of_le (Nat.succ_lt_succ k.isLt)
                    (Nat.sub_add_cancel hh).le⟩⟩⟩
            left_inv := fun ⟨i, hi⟩ =>
              Subtype.ext (Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.mp hi).2.1))
            right_inv := fun k => Fin.ext (Nat.add_sub_cancel k.val 1) }
        have hcc := Fintype.card_congr eS
        simpa [Fintype.card_coe] using hcc
      let i0 : Fin m := ⟨0, by omega⟩
      have h0_mem : i0 ∉ S_pos := by simp [S_pos, i0]
      have hfilt : (Finset.univ.filter fun i : Fin m => a i = true) =
          if tribesBool m r (fun k j => x (finProdFinEquiv (k, j))) = true
          then insert i0 S_pos else S_pos := by
        ext i
        rw [Finset.mem_filter]
        by_cases h0 : i.val = 0
        · have hi0 : i = i0 := Fin.ext h0
          rw [hi0]
          split_ifs with ht <;> simp [ha_eq, i0, ht, h0_mem]
        · have hi0 : i ≠ i0 := fun h => h0 (congrArg Fin.val h)
          have hpos0 : 0 < i.val := by omega
          by_cases hlt : i.val < h <;> split_ifs with ht <;> simp [ha_eq, h0, hi0, hlt, hpos0, S_pos]
      unfold hammingWeight
      rw [hfilt]
      split_ifs
      · rw [Finset.card_insert_of_notMem h0_mem, hS_pos_card]
      · rw [hS_pos_card]; omega
    change (if hammingWeight a < h then false else if hammingWeight a = h then true else true) = _
    rw [hwt]
    cases htb : tribesBool m r (fun k j => x (finProdFinEquiv (k, j))) <;> simp <;> omega
  have hrb := tribesFlatBool_dnf_size_lb (by omega : 1 ≤ m) (restrictEmbedDNF σ ι F) hF0
  have h1 := hrb.trans hlen
  exact ⟨h1, (two_pow_pred_le_tribesCols (by omega : 1 ≤ m)).trans h1⟩

/-- Unlike the original monotone `aggmF h`, the `w`-XOR variant `aggmwF h w` (`2 ≤ w`) is
non-monotone: flipping one pointer bit breaks `vecXor` from odd (`1`) to even (`0`). -/
theorem aggmwF_not_monotone {h w : ℕ} (hh : 1 ≤ h) (hw : 2 ≤ w) :
    ∃ x y : Fin (aggmwSize h w) → Bool,
      (∀ u, x u = true → y u = true) ∧ aggmwF h w x = true ∧ aggmwF h w y = false := by
  set m := 2 * h
  set r := tribesCols m
  let A : Fin w → Fin m → Fin m → Fin r → Bool := fun _ i _ _ =>
    if i.val < h then true else false
  let p1 : Fin w → (Fin m → Bool) → Bool := fun s _ => if s.val = 0 then true else false
  let p2 : Fin w → (Fin m → Bool) → Bool := fun s _ =>
    if s.val = 0 ∨ s.val = 1 then true else false
  let x := aggmwInputEquiv h w (A, p1)
  let y := aggmwInputEquiv h w (A, p2)
  have ha_eq : ∀ s i, tribesBool m r (A s i) = decide (i.val < h) := fun s i => by
    by_cases hl : i.val < h
    · have : tribesBool m r (A s i) = true := by
        simp only [tribesBool, decide_eq_true_eq]
        exact ⟨⟨0, tribesCols_pos m⟩, fun _ => by simp [A, hl]⟩
      simp [hl, this]
    · have : tribesBool m r (A s i) = false := by
        simp only [tribesBool, decide_eq_false_iff_not]
        rintro ⟨j, hj⟩
        have hc := hj ⟨0, by omega⟩
        simp [A, hl] at hc
      simp [hl, this]
  have hwt : wWeight (fun s i => tribesBool m r (A s i)) = h * w := by
    have hpt : ∀ s : Fin w, hammingWeight (fun i : Fin m => tribesBool m r (A s i)) = h := fun s => by
      let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < h
      have hS_card : S.card = h := by
        let e : { i : Fin m // i ∈ S } ≃ Fin h :=
          { toFun := fun ⟨i, hi⟩ => ⟨i.val, (Finset.mem_filter.mp hi).2⟩
            invFun := fun k => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        simpa [Fintype.card_coe] using Fintype.card_congr e
      have hfilt : Finset.univ.filter (fun i : Fin m => tribesBool m r (A s i) = true) = S := by
        ext i; simp [S, ha_eq]
      unfold hammingWeight
      rw [hfilt, hS_card]
    unfold wWeight
    change (∑ s : Fin w, hammingWeight (fun i => tribesBool m r (A s i))) = h * w
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hlt : u.val < (w * m) * (m * r)
    · let p := finProdFinEquiv.symm ⟨u.val, hlt⟩
      let q1 := finProdFinEquiv.symm p.1
      let q2 := finProdFinEquiv.symm p.2
      have heq : matWCoordIdx h w q1.1 q1.2 q2.1 q2.2 = u := by
        ext
        change (finProdFinEquiv (finProdFinEquiv (q1.1, q1.2), finProdFinEquiv (q2.1, q2.2))).val = u.val
        have h1 : finProdFinEquiv (q1.1, q1.2) = p.1 := finProdFinEquiv.apply_symm_apply p.1
        have h2 : finProdFinEquiv (q2.1, q2.2) = p.2 := finProdFinEquiv.apply_symm_apply p.2
        have h3 : finProdFinEquiv p = ⟨u.val, hlt⟩ := finProdFinEquiv.apply_symm_apply ⟨u.val, hlt⟩
        rw [h1, h2, Prod.mk.eta, h3]
      rw [← heq] at hu ⊢
      dsimp only [x, y] at hu ⊢
      rwa [aggmwInputEquiv_matWCoordIdx] at hu ⊢
    · have hu_sub : u.val - (w * m) * (m * r) < w * 2 ^ m := by
        have htot := u.isLt
        unfold aggmwSize at htot
        dsimp only [m, r] at htot hlt ⊢
        omega
      let q : Fin w × Fin (2 ^ m) := finProdFinEquiv.symm (⟨u.val - (w * m) * (m * r), hu_sub⟩ : Fin (w * 2 ^ m))
      let a₀ := (bitAddrEquiv m).symm q.2
      have heq : ptrWCoordIdx h w q.1 a₀ = u := by
        ext
        change (w * m) * (m * r) + (finProdFinEquiv (q.1, bitAddrEquiv m a₀)).val = u.val
        have h1 : finProdFinEquiv (q.1, bitAddrEquiv m a₀) = ⟨u.val - (w * m) * (m * r), hu_sub⟩ := by
          dsimp only [a₀]; rw [Equiv.apply_symm_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
        have h1v := congrArg Fin.val h1
        dsimp only at h1v
        rw [h1v]
        omega
      rw [← heq] at hu ⊢
      dsimp only [x, y] at hu ⊢
      rw [aggmwInputEquiv_ptrWCoordIdx] at hu ⊢
      simp only [p1, p2] at hu ⊢
      split_ifs at hu ⊢ <;> simp_all
  · unfold aggmwF mAddrW
    rw [(aggmwInputEquiv h w).symm_apply_apply]
    dsimp only
    change (if wWeight _ < h * w then false else if wWeight _ = h * w then vecXor _ else true) = true
    rw [hwt]
    simp only [lt_self_iff_false, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun s : Fin w => p1 s (fun i => tribesBool m r (A s i)) = true) =
        {⟨0, by omega⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, p1]
      constructor
      · intro hs
        by_cases h0 : s.val = 0
        · exact Fin.ext h0
        · simp [h0] at hs
      · intro hs; subst hs; simp
    unfold vecXor
    rw [hfilt, Finset.card_singleton]
    decide
  · unfold aggmwF mAddrW
    rw [(aggmwInputEquiv h w).symm_apply_apply]
    dsimp only
    change (if wWeight _ < h * w then false else if wWeight _ = h * w then vecXor _ else true) = false
    rw [hwt]
    simp only [lt_self_iff_false, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun s : Fin w => p2 s (fun i => tribesBool m r (A s i)) = true) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, p2]
      constructor
      · intro hs
        by_cases h01 : s.val = 0 ∨ s.val = 1
        · rcases h01 with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
        · simp [h01] at hs
      · rintro (rfl | rfl) <;> simp
    have hne : (⟨0, by omega⟩ : Fin w) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    unfold vecXor
    rw [hfilt, Finset.card_pair hne]
    decide

/-- **Classical Circuit/DNF/AC⁰ Barrier Connections (`MonotoneKWAndRazborovBarrier`,
`AC0ParityLowerBound`, `Boppana97DNFInfluenceBoundCore`, `HRST17`):**
Connects the AGGM '25 DNF/monotone separation to (1) linear general vs. monotone inapproximability
of `PARITY`, (2) the `2^{n-1}` depth-2 DNF lower bound on `PARITY`, (3) Boppana's `n`-independent
`2 log₂(s + 1) + 4` average-sensitivity bound on size-`s` DNFs, and (4) the Håstad–Rossman–Servedio–Tan
`AC⁰_{d-1} ⊊ AC⁰_d` depth hierarchy. -/
theorem aggm25_classical_barrier_connections :
    (∀ m : ℕ, 2 ≤ m →
      (MonotoneKWAndRazborovBarrier.parityInterpCircuit m).WellFormed ∧
      (MonotoneKWAndRazborovBarrier.parityInterpCircuit m).size = 4 * m ∧
      (∀ x, (MonotoneKWAndRazborovBarrier.parityInterpCircuit m).eval x =
        MonotoneKWAndRazborovBarrier.parityFn m x) ∧
      ∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter (fun x => C.eval x ≠
          MonotoneKWAndRazborovBarrier.parityFn m x)).card) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (f : AC0ParityLowerBound.DNF n),
      (∀ w, w.length = n → f.eval (PNP.ConstructiveKarpLipton.wordAssignment (m := n) w) =
        AC0ParityLowerBound.parityWord w) → 2 ^ (n - 1) ≤ f.length) ∧
    (∀ {n s : ℕ} (F : DNF n), F.length ≤ s →
      Boppana97AverageSensitivityCore.avgSens (DNF.eval F) ≤ (2 * Nat.log 2 (s + 1) + 4 : ℝ)) ∧
    (∀ (d : ℕ) (hd : 2 ≤ d),
      let h := max 6 (d + 10)
      let m := 2 * h
      ∀ (isOrC : Bool) (C : HRST17.LayeredAC0
          (HRST17SipserFunctionCore.hrst17VarCount d m hd (by omega)) (d - 1)),
        C.gateCount ≤ 2 ^ (2 ^ (m - 1)) →
        ∃ x : Fin (HRST17SipserFunctionCore.hrst17VarCount d m hd (by omega)) → Bool,
          C.eval isOrC x ≠ HRST17SipserFunctionCore.hrst17Sipser d m hd (by omega) x) :=
  ⟨fun _ hm =>
      let hp := MonotoneKWAndRazborovBarrier.parity_linear_interp_vs_monotone_inapprox hm
      ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2⟩,
    fun _ hn f hf => AC0ParityLowerBound.parity_dnf_requires_exp_terms hn f hf,
    fun F hF => boppana97_size_s_dnf_avgSens_le_natLog F hF,
    fun d hd => HRST17.hrst17_worst_case_depth_hierarchy d hd⟩

end MonotoneAndBarrierConnections

end PNP.AGGM25MonotoneCircuitSeparations