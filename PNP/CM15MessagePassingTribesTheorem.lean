/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM15CoordHellingerDisj2Core
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Log

/-!
# Chattopadhyay--Mukhopadhyay Message-Passing Tribes Direct Sum & Lower Bounds (`CM15`)
Completes the direct-sum reduction chain and unconditional communication complexity lower bounds of
Arkadev Chattopadhyay and Sagnik Mukhopadhyay, *"Tribes Is Hard in the Message Passing Model"*,
*STACS 2015* (`https://doi.org/10.4230/LIPIcs.STACS.2015.224`) / `arXiv:1602.06079v1`
(`https://doi.org/10.48550/arXiv.1602.06079`):
1. **`Theorem 9`, `Observation 10`, & `Lemma 11` (`Disj_{ℓ,k} → Disj_{2,k}`):** uniform permutation
   telescoping gives `(ℓ - 1) · PIC_{ζ_2}(disjToDisj2Proto Π) ≤ PIC_{ζ_ℓ}(Π)` for all `ℓ ≥ 2`.
2. **Refutation of Published Eq. `(52)` (`[CM15-E4]`) & Cold-P2 Finite Gibbs--Jensen Bound:**
   constructs pure `1`-bit protocols with `∑_i H_2(Π^i) > log_2 k + 1` (`∀ k ≥ 3`, concrete `k = 16`
   with `5 > 2 > log_2 3` and `k = 64` with `7 > 2`), and proves
   `∑_i H_2(Π^i) ≤ 2 R_exp + k · geomEnt (R_exp / k)` with zero `k = Ω(log n)` restriction.
3. **`Theorem 1` Unconditional Lower Bounds:** `R_{1/3}^{coord}(Tribes_{m,ℓ,k}) ≥ 2⁻¹⁸ m (ℓ - 1) k`,
   general `δ ∈ [0, 1/2)` bound `((1 - 2δ)⁴ / 2¹⁶) m (ℓ - 1) k`, single-block `Disj_{ℓ,k}` corollary,
   plus the exact little-endian `⌈log_2 k⌉`-bit node-address codec (`natToBitsLE`, `decodeNodeBits`)
   driving the `(⌈log_2 k⌉ + 2)`-factor arbitrary `k`-node point-to-point simulation in the atlas.
-/

namespace PNP.CM15MessagePassingTribesTheorem
open PNP.IK10MomentMethodChernoffCore PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.Dinur23HellingerAndMissingElementCore PNP.CM15PlantingAndPICDirectSumCore
open PNP.CM15CoordHellingerDisj2Core

/-! ## Section 1: `Theorem 9`, `Observation 10`, & `Lemma 11` (`Disj_{ℓ,k} → Disj_{2,k}`) -/
section DisjDirectSum
/-- Averaging `g (τ c₀)` over `Equiv.Perm (Fin ℓ)` equals the uniform average over `Fin ℓ`. -/
theorem sum_perm_apply_eq {ℓ : Nat} [NeZero ℓ] (c₀ : Fin ℓ) (g : Fin ℓ → ℝ) : ∑ τ : Equiv.Perm (Fin ℓ), g (τ c₀) =
      ((Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) / (ℓ : ℝ)) * ∑ w : Fin ℓ, g w := by
  let fib : Fin ℓ → Finset (Equiv.Perm (Fin ℓ)) := fun w => Finset.univ.filter fun τ => τ c₀ = w
  have hfib_card : ∀ w : Fin ℓ, (fib w).card = (fib c₀).card := fun w =>
    Finset.card_bij (fun τ _ => Equiv.swap w c₀ * τ)
      (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hτ).2]⟩)
      (fun _ _ _ _ h => mul_left_cancel h) (fun τ hτ => ⟨Equiv.swap w c₀ * τ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hτ).2]⟩,
        by simp [← mul_assoc]⟩)
  have hpart : ∀ f : Equiv.Perm (Fin ℓ) → ℝ,
      ∑ τ : Equiv.Perm (Fin ℓ), f τ = ∑ w : Fin ℓ, ∑ τ ∈ fib w, f τ := fun f => by
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_congr (by ext τ; simp [fib]) fun _ _ => rfl
    · intro w₁ _ w₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro τ h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hcard : (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) = (ℓ : ℝ) * ((fib c₀).card : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hfib_card,
      Fintype.card_fin] using hpart (fun _ => (1 : ℝ))
  rw [hpart (fun τ => g (τ c₀)), hcard, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Finset.sum_congr rfl fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2],
      Finset.sum_const, hfib_card w, nsmul_eq_mul]
/-- Slot column `idx < ℓ - 1` inside `Fin ℓ`. -/
def slotCol {ℓ : Nat} (hℓ : 2 ≤ ℓ) (idx : Fin (ℓ - 1)) : Fin ℓ := ⟨idx.1, by omega⟩
/-- Distinguished last column `ℓ - 1` inside `Fin ℓ`. -/
def lastCol {ℓ : Nat} (hℓ : 2 ≤ ℓ) : Fin ℓ := ⟨ℓ - 1, by omega⟩
/-- Header sent by coordinator in `CM15` `Theorem 9` (`Disj_ℓ → Disj_2`). -/
abbrev Disj2Hdr (k ℓ : Nat) : Type :=
  Fin (ℓ - 1) × Equiv.Perm (Fin ℓ) × (Fin (ℓ - 1) → Bool ⊕ Bool) × (Fin (ℓ - 1) → Fin k)
/-- Coordinator preamble distribution for `Theorem 9`. -/
noncomputable def disj2PreCoordDist (k ℓ : Nat) [NeZero k] (hℓ : 2 ≤ ℓ) :
    ProbDist (Fin (ℓ - 1) × Equiv.Perm (Fin ℓ) × (Fin (ℓ - 1) → ColLatent k)) :=
  have : Nonempty (Fin (ℓ - 1)) := ⟨⟨0, by omega⟩⟩
  prodProbDist (unifDist (Fin (ℓ - 1))) (prodProbDist (unifDist (Equiv.Perm (Fin ℓ)))
    (piProbDist _ fun _ : Fin (ℓ - 1) => colLatentDist k))
/-- Per-processor preamble coin distribution for `Theorem 9`. -/
noncomputable def disj2PrePlayerDist (k ℓ : Nat) (_ : Fin k) : ProbDist (Fin (ℓ - 1) → Bool) :=
  piProbDist _ fun _ : Fin (ℓ - 1) => unifDist Bool
/-- Coordinator header map for `Theorem 9`. -/
def disj2MkHdr {k ℓ : Nat} [NeZero k]
    (pc : Fin (ℓ - 1) × Equiv.Perm (Fin ℓ) × (Fin (ℓ - 1) → ColLatent k)) (i : Fin k) :
    Disj2Hdr k ℓ :=
  (pc.1, pc.2.1, fun t => if t.1 < pc.1.1 then Sum.inl (pc.2.2 t).1.1
     else if pc.1.1 < t.1 then Sum.inr (ipBit (pc.2.2 t).1.1 (pc.2.2 t).1.2 i ((pc.2.2 t).2 i))
     else Sum.inl false,
   fun t => if t = pc.1 then ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ else (pc.2.2 t).1.2)
/-- Input embedding for processor `i` in `Theorem 9` (`Disj_ℓ → Disj_2`). -/
def disj2MkInput {k ℓ : Nat} (_hℓ : 2 ≤ ℓ) (i : Fin k) (x_i : Fin 2 → Bool)
    (pp : Fin (ℓ - 1) → Bool) (h : Disj2Hdr k ℓ) : Fin ℓ → Bool := fun r =>
  let s := h.2.1.symm r
  if hs : s.1 < ℓ - 1 then let t : Fin (ℓ - 1) := ⟨s.1, hs⟩; if t = h.1 then x_i 0
    else match h.2.2.1 t with | Sum.inl m => ipBit m (h.2.2.2 t) i (pp t) | Sum.inr b => b
  else x_i 1
/-- **`CM15` `Theorem 9` Reduction Protocol (`disjToDisj2Proto`):** reduces `Disj_{2,k}` to `Disj_{ℓ,k}`. -/
noncomputable abbrev disjToDisj2Proto {k ℓ R : Nat} [NeZero k] (hℓ : 2 ≤ ℓ)
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) : CoordPrivProto k R (Fin 2 → Bool) Bool :=
  have : Nonempty (Fin (ℓ - 1)) := ⟨⟨0, by omega⟩⟩
  prependHeaderCoordProto prot (disj2PreCoordDist k ℓ hℓ) (disj2PrePlayerDist k ℓ) disj2MkHdr (disj2MkInput hℓ)
/-- **`Observation 10` (`obs10_disj_to_disj2_correct`):** `disjToDisj2Proto` preserves `δ`-error correctness. -/
theorem obs10_disj_to_disj2_correct {k ℓ R : Nat} [NeZero k] (hℓ : 2 ≤ ℓ)
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) {δ : ℝ}
    (hprot : prot.ComputesWithinErr (cm15Disj k ℓ) δ) :
    (disjToDisj2Proto hℓ prot).ComputesWithinErr (cm15Disj k 2) δ := by
  have : Nonempty (Fin (ℓ - 1)) := ⟨⟨0, by omega⟩⟩
  refine prependHeaderCoordProto_correct_of_collapse prot (disj2PreCoordDist k ℓ hℓ)
    (disj2PrePlayerDist k ℓ) disj2MkHdr (disj2MkInput hℓ) (cm15Disj k ℓ) (cm15Disj k 2)
    hprot fun x pc pp => ?_
  rw [Bool.eq_iff_iff, cm15Disj_eq_true_iff, cm15Disj_eq_true_iff]; constructor
  · rintro ⟨r, hr⟩; by_cases hs : (pc.2.1.symm r).1 < ℓ - 1
    · let t : Fin (ℓ - 1) := ⟨(pc.2.1.symm r).1, hs⟩; by_cases ht : t = pc.1
      · exact ⟨0, fun i => by simpa [disj2MkInput, disj2MkHdr, hs, t, ht] using hr i⟩
      · have hbad := hr (pc.2.2 t).1.2; dsimp only [disj2MkInput, disj2MkHdr] at hbad
        simp only [hs, ↓reduceDIte, show (⟨(pc.2.1.symm r).1, hs⟩ : Fin (ℓ - 1)) = t from rfl, ht, ↓reduceIte] at hbad
        rcases Nat.lt_or_gt_of_ne (fun e => ht (Fin.ext e)) with hlt | hgt <;>
          [ (dsimp only [t] at hlt; simp [hlt, ipBit] at hbad);
            (dsimp only [t] at hgt; simp [Nat.not_lt.mpr hgt.le, hgt, ipBit] at hbad) ]
    · exact ⟨1, fun i => by simpa [disj2MkInput, disj2MkHdr, hs] using hr i⟩
  · rintro ⟨c, hc⟩; fin_cases c
    · exact ⟨pc.2.1 (slotCol hℓ pc.1), fun i => by simpa [disj2MkInput, disj2MkHdr, slotCol, pc.1.isLt] using hc i⟩
    · exact ⟨pc.2.1 (lastCol hℓ), fun i => by simpa [disj2MkInput, disj2MkHdr, lastCol] using hc i⟩
/-- **`Theorem 9` & `Lemma 11` (`theorem9_pic_disj_direct_sum`):** `(ℓ - 1) * PIC_{ζ_2}(disjToDisj2Proto hℓ prot) ≤
PIC_{ζ_ℓ}(prot)` for all `2 ≤ ℓ`. -/
theorem theorem9_pic_disj_direct_sum {k ℓ R : Nat} [NeZero k] [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) :
    ((ℓ - 1 : Nat) : ℝ) * partialIC (disjToDisj2Proto hℓ prot) ≤ partialIC prot := by
  have : NeZero (ℓ - 1) := ⟨by omega⟩; have : Nonempty (Fin (ℓ - 1)) := ⟨⟨0, by omega⟩⟩
  unfold partialIC; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  let Coins := prot.PrivCoord × ∀ p, prot.PrivCoin p
  let PreT := (Fin (ℓ - 1) × Equiv.Perm (Fin ℓ) × (Fin (ℓ - 1) → ColLatent k)) × (Fin k → Fin (ℓ - 1) → Bool)
  let Z2L := ColLatent k × ColLatent k × Fin 2; let ColT := (Fin (ℓ - 1) → ColLatent k) × (ColLatent k × Coins)
  let WorkT := Fin (ℓ - 1) × Equiv.Perm (Fin ℓ) × ColT
  let μPre : ProbDist PreT := prodProbDist (disj2PreCoordDist k ℓ hℓ) (piProbDist _ (disj2PrePlayerDist k ℓ))
  let μ0 := prodProbDist (prodProbDist (zetaDist k 2) μPre) prot.allCoinsDist
  have h1 := prependHeaderCoordProto_rvCondInfo_eq prot (disj2PreCoordDist k ℓ hℓ)
    (disj2PrePlayerDist k ℓ) disj2MkHdr (disj2MkInput hℓ) (zetaDist k 2) (fun s => s.2.2.2)
    (fun s => maskAt s.2.2.1 (s.2.2.2 i)) (fun s => (s.1, s.2.1, s.2.2.1)) i
  have h2 := prependHeaderCoordProto_rvCondInfo_eq prot (disj2PreCoordDist k ℓ hℓ)
    (disj2PrePlayerDist k ℓ) disj2MkHdr (disj2MkInput hℓ) (zetaDist k 2) (fun s => s.2.2.2)
    (fun s => maskAt s.2.2.1 s.1) (fun s => (s.2.2.2 i, s.2.1, s.2.2.1)) i
  dsimp only [disjToDisj2Proto] at h1 h2 ⊢; rw [h1, h2]
  let fV0 := fun ω : (ZetaSample k 2 × PreT) × Coins =>
    prot.localView i (fun p => disj2MkInput hℓ p (ω.1.1.2.2.2 p) (ω.1.2.2 p) (disj2MkHdr ω.1.2.1 p)) ω.2.1 ω.2.2
  have hpull : ∀ {A C : Type} [Fintype A] [Nonempty A] [Fintype C] (fA : ZetaSample k 2 → A) (fC : ZetaSample k 2 → C),
      rvCondInfo μ0 (fun ω => fA ω.1.1) (fun ω => (disj2MkHdr ω.1.2.1 i, fV0 ω)) (fun ω => fC ω.1.1) =
      rvCondInfo μ0 (fun ω => fA ω.1.1) (fun ω => ((disj2MkHdr ω.1.2.1 i).2.2, fV0 ω))
        (fun ω => ((ω.1.2.1.1, ω.1.2.1.2.1), fC ω.1.1)) := fun fA fC => by
    have hind : rvCondInfo μ0 (fun ω => fA ω.1.1) (fun ω => (ω.1.2.1.1, ω.1.2.1.2.1)) (fun ω => fC ω.1.1) = 0 :=
      (rvCondInfo_congr_cond μ0 _ _ _ _ fun _ _ => by simp).trans
        (prodProbDist_cond_indep (zetaDist k 2) μPre prot.allCoinsDist fA (fun p => (p.1.1, p.1.2.1)) fC (fun _ => ()))
    exact (rvCondInfo_congr_inj μ0 _ (fun ω => ((ω.1.2.1.1, ω.1.2.1.2.1), ((disj2MkHdr ω.1.2.1 i).2.2, fV0 ω))) _ _
      (g₁ := fun x => x) (g₂ := fun p => ((p.1.1, p.1.2, p.2.1), p.2.2)) (fun _ _ h => h)
      (fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; rfl)
      (fun _ _ => Iff.rfl)).trans (fact13_condInfo_exchange μ0 _ _ _ _ hind).1
  rw [hpull (fun s => maskAt s.2.2.1 (s.2.2.2 i)) (fun s => (s.1, s.2.1, s.2.2.1)),
      hpull (fun s => maskAt s.2.2.1 s.1) (fun s => (s.2.2.2 i, s.2.1, s.2.2.1))]
  let z2Re : Z2L ≃ (Fin 2 × (Fin 2 → ColLatent k)) := ⟨fun ⟨u, l, w⟩ => (w, fun c => if c = w then l else u),
     fun ⟨w, C⟩ => (C (otherCol w), C w, w),
     fun ⟨_, _, w⟩ => by have hne := otherCol_ne w; dsimp only; simp [hne],
     fun ⟨w, C⟩ => Prod.ext rfl (funext fun c => by fin_cases w <;> fin_cases c <;> simp [otherCol])⟩
  let z2S : Z2L → ZetaSample k 2 := fun x => colsToZeta (z2Re x).1 (z2Re x).2
  let μZ2 : ProbDist Z2L := prodProbDist (colLatentDist k) (prodProbDist (colLatentDist k) (unifDist (Fin 2)))
  have hz2 : pushDist z2S μZ2 = zetaDist k 2 := by
    have hq : pushDist z2Re μZ2 = zetaColsLatentDist k 2 := pushDist_equiv_of_p_eq z2Re μZ2 _ fun ⟨u, l, w⟩ => by
        change (colLatentDist k).p u * ((colLatentDist k).p l * (unifDist (Fin 2)).p w) =
          (unifDist (Fin 2)).p w * ∏ c : Fin 2, (colLatentDist k).p (if c = w then l else u)
        fin_cases w <;> simp [Fin.prod_univ_two, mul_comm, mul_assoc]
    unfold zetaDist; rw [← hq, pushDist_comp]; rfl
  let μLat := prodProbDist (prodProbDist μZ2 μPre) prot.allCoinsDist
  have hlat : pushDist (fun ω : (Z2L × PreT) × Coins => ((z2S ω.1.1, ω.1.2), ω.2)) μLat = μ0 := by
    have h := pushDist_prod_left (f := fun q : Z2L × PreT => (z2S q.1, q.2)) (prodProbDist μZ2 μPre) prot.allCoinsDist
    rw [pushDist_prod_left (f := z2S) μZ2 μPre, hz2] at h; exact h
  let mkτ : Fin (ℓ - 1) → Equiv.Perm (Fin ℓ) → Fin 2 → Equiv.Perm (Fin ℓ) := fun idx σ w =>
    if w = 1 then σ else σ * Equiv.swap (slotCol hℓ idx) (lastCol hℓ)
  have hmkτ_inj : ∀ idx w σ₁ σ₂, mkτ idx σ₁ w = mkτ idx σ₂ w → σ₁ = σ₂ := fun idx w σ₁ σ₂ h => by
    dsimp only [mkτ] at h; by_cases h1 : w = 1
    · simpa [h1] using h
    · simp only [h1, ↓reduceIte] at h; exact mul_right_cancel h
  let μCol : ProbDist ColT := prodProbDist (piProbDist (fun _ : Fin (ℓ - 1) => ColLatent k) fun _ => colLatentDist k)
    (prodProbDist (colLatentDist k) prot.allCoinsDist)
  let μPermCol := prodProbDist (unifDist (Equiv.Perm (Fin ℓ))) μCol
  let μWork : ProbDist WorkT := prodProbDist (unifDist (Fin (ℓ - 1))) μPermCol
  let Φ : ((Z2L × PreT) × Coins) → WorkT × Fin 2 := fun ω => ((ω.1.2.1.1, mkτ ω.1.2.1.1 ω.1.2.1.2.1 ω.1.1.2.2,
      (swapSlot ω.1.2.1.1 ω.1.1.1 ω.1.2.1.2.2 ω.1.2.2, (ω.1.1.2.1, ω.2))), ω.1.1.2.2)
  have hΦ : pushDist Φ μLat = prodProbDist μWork (unifDist (Fin 2)) := by
    let MidL := ColLatent k × ((Fin (ℓ - 1) × (Fin (ℓ - 1) → ColLatent k)) × (Fin k → Fin (ℓ - 1) → Bool))
    let MidR := Equiv.Perm (Fin ℓ) × ColLatent k × Coins × Fin 2
    let eR : ((Z2L × PreT) × Coins) ≃ (MidL × MidR) :=
      ⟨fun ⟨⟨⟨u, l, w⟩, ⟨⟨idx, σ, off⟩, pp⟩⟩, c⟩ => ((u, ((idx, off), pp)), (σ, l, c, w)),
       fun ⟨⟨u, ⟨⟨idx, off⟩, pp⟩⟩, ⟨σ, l, c, w⟩⟩ => (((u, l, w), ((idx, σ, off), pp)), c),
       fun ⟨⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, _⟩⟩, _⟩ => rfl, fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, ⟨_, _, _, _⟩⟩ => rfl⟩
    let eT : ((Fin (ℓ - 1) × (Fin (ℓ - 1) → ColLatent k)) × MidR) ≃ (WorkT × Fin 2) :=
      ⟨fun ⟨⟨idx, S⟩, ⟨σ, l, c, w⟩⟩ => ((idx, mkτ idx σ w, (S, (l, c))), w),
       fun ⟨⟨idx, τ, ⟨S, ⟨l, c⟩⟩⟩, w⟩ => ((idx, S), (mkτ idx τ w, l, c, w)),
       fun ⟨⟨idx, _⟩, ⟨_, _, _, w⟩⟩ =>
         Prod.ext rfl (Prod.ext (by dsimp only [mkτ]; by_cases hw : w = 1 <;> simp [hw, mul_assoc]) rfl),
       fun ⟨⟨idx, _, ⟨_, ⟨_, _⟩⟩⟩, w⟩ => Prod.ext (Prod.ext rfl (Prod.ext (by
           dsimp only [mkτ]; by_cases hw : w = 1 <;> simp [hw, mul_assoc]) rfl)) rfl⟩
    let νR : ProbDist MidR := prodProbDist (unifDist (Equiv.Perm (Fin ℓ)))
      (prodProbDist (colLatentDist k) (prodProbDist prot.allCoinsDist (unifDist (Fin 2))))
    let νL : ProbDist MidL := prodProbDist (colLatentDist k) (prodProbDist
      (prodProbDist (unifDist (Fin (ℓ - 1))) (piProbDist _ fun _ => colLatentDist k))
      (piProbDist _ (disj2PrePlayerDist k ℓ)))
    have heR : pushDist eR μLat = prodProbDist νL νR :=
      pushDist_equiv_of_p_eq eR _ _ fun ⟨⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, _⟩⟩, _⟩ => by
        unfold μLat μZ2 μPre disj2PreCoordDist νL νR prodProbDist; dsimp only [eR, Equiv.coe_fn_mk]; ring
    have hsw : pushDist (fun q : MidL => (q.2.1.1, swapSlot q.2.1.1 q.1 q.2.1.2 q.2.2)) νL =
        prodProbDist (unifDist (Fin (ℓ - 1))) (piProbDist _ fun _ => colLatentDist k) :=
      swap_slot_pushDist (k := k) (n := ℓ - 1) (prodProbDist bernOneThird (unifDist (Fin k))) (unifDist Bool)
    have h1 : pushDist (fun p : MidL × MidR =>
        ((p.1.2.1.1, swapSlot p.1.2.1.1 p.1.1 p.1.2.1.2 p.1.2.2), p.2)) (pushDist eR μLat) =
        prodProbDist (prodProbDist (unifDist (Fin (ℓ - 1))) (piProbDist _ fun _ => colLatentDist k)) νR := by
      rw [heR, pushDist_prod_left (f := fun q : MidL => (q.2.1.1, swapSlot q.2.1.1 q.1 q.2.1.2 q.2.2)) νL νR, hsw]
    rw [show Φ = eT ∘ (fun p : MidL × MidR =>
          ((p.1.2.1.1, swapSlot p.1.2.1.1 p.1.1 p.1.2.1.2 p.1.2.2), p.2)) ∘ eR from rfl,
      ← pushDist_comp, ← pushDist_comp, h1]
    exact pushDist_equiv_of_p_eq eT _ _ fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by
      unfold μWork μPermCol μCol νR prodProbDist unifDist; dsimp only [eT, Equiv.coe_fn_mk]; ring
  let Xof : Equiv.Perm (Fin ℓ) → (Fin (ℓ - 1) → ColLatent k) → Fin k → Fin ℓ → Bool :=
    fun τ S p r => if hs : (τ.symm r).1 < ℓ - 1 then
      let c := S ⟨(τ.symm r).1, hs⟩; ipBit c.1.1 c.1.2 p (c.2 p) else true
  let hdrOf : Fin (ℓ - 1) → (Fin (ℓ - 1) → ColLatent k) →
      (Fin (ℓ - 1) → Bool ⊕ Bool) × (Fin (ℓ - 1) → Fin k) := fun idx S =>
    (fun t => if t.1 < idx.1 then Sum.inl (S t).1.1
       else if idx.1 < t.1 then Sum.inr (ipBit (S t).1.1 (S t).1.2 i ((S t).2 i))
       else Sum.inl false,
     fun t => if t = idx then ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ else (S t).1.2)
  let fVf := fun ω : WorkT => prot.localView i (Xof ω.2.1 ω.2.2.1) ω.2.2.2.2.1 ω.2.2.2.2.2
  have hfac : ∀ ω, fV0 ((z2S ω.1.1, ω.1.2), ω.2) = fVf (Φ ω).1 ∧
      (disj2MkHdr ω.1.2.1 i).2.2 = hdrOf (Φ ω).1.1 (Φ ω).1.2.2.1 :=
    fun ⟨⟨⟨u, l, w⟩, ⟨⟨idx, σ, off⟩, pp⟩⟩, c⟩ => by
      refine ⟨?_, Prod.ext (funext fun t => ?_) (funext fun t => ?_)⟩
      · dsimp only [fV0, fVf, Φ, CoordPrivProto.localView]; congr 3; funext p r
        dsimp only [disj2MkInput, disj2MkHdr, Xof, swapSlot, mkτ, z2S, colsToZeta, z2Re]
        by_cases hw1 : w = 1
        · subst hw1; simp only [↓reduceIte]; by_cases hs : (σ.symm r).1 < ℓ - 1
          · simp only [hs, ↓reduceDIte]; by_cases ht : (⟨(σ.symm r).1, hs⟩ : Fin (ℓ - 1)) = idx
            · simp [ht]
            · by_cases hlt : (⟨(σ.symm r).1, hs⟩ : Fin (ℓ - 1)).1 < idx.1 <;> [simp [ht, hlt]; simp [ht, hlt,
                  Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun e => ht (Fin.ext e.symm))]]
          · simp [hs]
        · have hw0 : w = 0 := by fin_cases w <;> [rfl; exact absurd rfl hw1]
          subst hw0; simp only [hw1, ↓reduceIte]
          have hsym : (σ * Equiv.swap (slotCol hℓ idx) (lastCol hℓ)).symm r =
              Equiv.swap (slotCol hℓ idx) (lastCol hℓ) (σ.symm r) := by simp [Equiv.Perm.mul_def]
          simp only [hsym]; by_cases hs : (σ.symm r).1 < ℓ - 1
          · simp only [hs, ↓reduceDIte]; by_cases ht : (⟨(σ.symm r).1, hs⟩ : Fin (ℓ - 1)) = idx
            · have hsc : σ.symm r = slotCol hℓ idx := Fin.ext (by simpa [slotCol] using congrArg Fin.val ht)
              simp only [ht, ↓reduceIte]; simp [hsc, lastCol]
            · have hswp : Equiv.swap (slotCol hℓ idx) (lastCol hℓ) (σ.symm r) = σ.symm r := Equiv.swap_apply_of_ne_of_ne
                  (fun e => ht (Fin.ext (by simpa [slotCol] using congrArg Fin.val e)))
                  (fun e => Nat.ne_of_lt hs (by simpa [lastCol] using congrArg Fin.val e))
              simp only [hswp, hs, ↓reduceDIte, ht, ↓reduceIte]
              by_cases hlt : (⟨(σ.symm r).1, hs⟩ : Fin (ℓ - 1)).1 < idx.1 <;> [simp [hlt]; simp [hlt,
                  Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun e => ht (Fin.ext e.symm))]]
          · have hsc : σ.symm r = lastCol hℓ := Fin.ext (by have := (σ.symm r).isLt; dsimp only [lastCol]; omega)
            have hswp : Equiv.swap (slotCol hℓ idx) (lastCol hℓ) (σ.symm r) = slotCol hℓ idx := by
              rw [hsc, Equiv.swap_apply_right]
            simp only [hswp, hs, ↓reduceDIte]; simp [slotCol, idx.isLt]
      · dsimp only [disj2MkHdr, hdrOf, Φ, swapSlot]; by_cases h2 : t.1 < idx.1
        · simp [show t ≠ idx from fun e => Nat.ne_of_lt h2 (congrArg Fin.val e), h2]
        · by_cases h3 : idx.1 < t.1 <;> [simp [show t ≠ idx from fun e => Nat.ne_of_gt h3 (congrArg Fin.val e), h2, h3];
             simp [h2, h3]]
      · dsimp only [disj2MkHdr, hdrOf, Φ, swapSlot]; by_cases h1 : t = idx
        · simp [h1]
        · by_cases h2 : t.1 < idx.1 <;> simp [h1, h2]
  rw [← hlat, rvCondInfo_pushDist, rvCondInfo_pushDist]
  have hB : ((fun ω => ((disj2MkHdr ω.1.2.1 i).2.2, fV0 ω)) ∘ fun ω => ((z2S ω.1.1, ω.1.2), ω.2)) =
      (fun ω => (hdrOf (Φ ω).1.1 (Φ ω).1.2.2.1, fVf (Φ ω).1)) :=
    funext fun ω => Prod.ext (hfac ω).2 (hfac ω).1
  let aX : Fin (ℓ - 1) → ColT → Bool := fun idx ω =>
    let c := ω.1 idx; ipBit c.1.1 c.1.2 i (c.2 i)
  let aM : Fin (ℓ - 1) → ColT → Bool := fun idx ω => (ω.1 idx).1.1
  let cX : Fin (ℓ - 1) → ColT → Bool × Fin k × Bool × Fin k := fun idx ω =>
    ((ω.1 idx).1.1, (ω.1 idx).1.2, ((ω.2.1).1.1, (ω.2.1).1.2))
  let cM : Fin (ℓ - 1) → ColT → Bool × Fin k × Fin k := fun idx ω =>
    (ipBit (ω.1 idx).1.1 (ω.1 idx).1.2 i ((ω.1 idx).2 i), (ω.1 idx).1.2, (ω.2.1).1.2)
  let vW : WorkT → ((Fin (ℓ - 1) → Bool ⊕ Bool) × (Fin (ℓ - 1) → Fin k)) ×
      (prot.Hdr i × LocalView R) := fun ω => (hdrOf ω.1 ω.2.2.1, fVf ω)
  have hT1 : rvCondInfo μLat ((fun ω => maskAt ω.1.1.2.2.1 (ω.1.1.2.2.2 i)) ∘ fun ω => ((z2S ω.1.1, ω.1.2), ω.2))
      ((fun ω => ((disj2MkHdr ω.1.2.1 i).2.2, fV0 ω)) ∘ fun ω => ((z2S ω.1.1, ω.1.2), ω.2))
      ((fun ω => ((ω.1.2.1.1, ω.1.2.1.2.1), (ω.1.1.1, ω.1.1.2.1, ω.1.1.2.2.1))) ∘ fun ω => ((z2S ω.1.1, ω.1.2), ω.2)) =
      rvCondInfo μWork (fun ω => aX ω.1 ω.2.2) vW (fun ω => (ω.1, (ω.2.1, cX ω.1 ω.2.2))) := by
    rw [← rvCondInfo_drop_indep_cond μWork (unifDist (Fin 2)), ← hΦ, rvCondInfo_pushDist, hB]
    dsimp only [Function.comp_def]
    rw [rvCondInfo_congr_cond μLat _ _ (fun ω => (ω.1.1.2.2, (ω.1.2.1.1, (mkτ ω.1.2.1.1 ω.1.2.1.2.1 ω.1.1.2.2,
          (ω.1.1.1.1.1, ω.1.1.1.1.2, (ω.1.1.2.1.1.1, ω.1.1.2.1.1.2)))))) _
      (fun ⟨⟨⟨u₁, l₁, w₁⟩, ⟨⟨idx₁, σ₁, _⟩, _⟩⟩, _⟩ ⟨⟨⟨u₂, l₂, w₂⟩, ⟨⟨idx₂, σ₂, _⟩, _⟩⟩, _⟩ => by
      simp only [Prod.ext_iff, funext_iff, z2S, colsToZeta, z2Re, Equiv.coe_fn_mk]; constructor
      · rintro ⟨hw, hidx, hτ, hu1, hu2, hl1, hl2⟩; subst hw hidx
        exact ⟨⟨rfl, hmkτ_inj _ _ _ _ hτ⟩, fun c => by split_ifs <;> assumption,
          fun c => by split_ifs <;> assumption, rfl⟩
      · rintro ⟨⟨hidx, hσ⟩, hM, hZ, hw⟩; subst hidx hσ hw
        have hMo := hM (otherCol w₁); have hMw := hM w₁; have hZo := hZ (otherCol w₁); have hZw := hZ w₁
        simp only [↓reduceIte, otherCol_ne w₁] at hMo hMw hZo hZw
        exact ⟨rfl, rfl, rfl, hMo, hZo, hMw, hZw⟩)]
    refine (rvCondInfo_congr_left_given_cond μLat _ (fun ω => ipBit ω.1.1.1.1.1 ω.1.1.1.1.2 i (ω.1.1.1.2 i)) _ _
      fun ⟨⟨⟨_, _, w₁⟩, _⟩, _⟩ ⟨⟨⟨_, _, w₂⟩, _⟩, _⟩ hC => by
        have hw : w₁ = w₂ := (Prod.mk.inj hC).1; subst hw
        simp only [funext_iff, maskAt, z2S, colsToZeta, z2Re, Equiv.coe_fn_mk]; exact
          ⟨fun h => by simpa [otherCol_ne w₁] using h (otherCol w₁),
           fun h r => by by_cases hr : r = w₁ <;> simp [hr, h]⟩).trans ?_
    exact (congrArg₂ (fun g₁ g₂ => rvCondInfo μLat g₁ g₂ _) (funext fun ω => by simp [Φ, aX, swapSlot]) rfl).trans
      (congrArg (rvCondInfo μLat _ _) (funext fun ω => by simp [Φ, cX, swapSlot]))
  have hT2 : rvCondInfo μLat ((fun ω => maskAt ω.1.1.2.2.1 ω.1.1.1) ∘ fun ω => ((z2S ω.1.1, ω.1.2), ω.2))
      ((fun ω => ((disj2MkHdr ω.1.2.1 i).2.2, fV0 ω)) ∘ fun ω => ((z2S ω.1.1, ω.1.2), ω.2))
      ((fun ω => ((ω.1.2.1.1, ω.1.2.1.2.1), (ω.1.1.2.2.2 i, ω.1.1.2.1, ω.1.1.2.2.1))) ∘
        fun ω => ((z2S ω.1.1, ω.1.2), ω.2)) =
      rvCondInfo μWork (fun ω => aM ω.1 ω.2.2) vW (fun ω => (ω.1, (ω.2.1, cM ω.1 ω.2.2))) := by
    rw [← rvCondInfo_drop_indep_cond μWork (unifDist (Fin 2)), ← hΦ, rvCondInfo_pushDist, hB]
    dsimp only [Function.comp_def]
    rw [rvCondInfo_congr_cond μLat _ _ (fun ω => (ω.1.1.2.2, (ω.1.2.1.1, (mkτ ω.1.2.1.1 ω.1.2.1.2.1 ω.1.1.2.2,
          (ipBit ω.1.1.1.1.1 ω.1.1.1.1.2 i (ω.1.1.1.2 i), ω.1.1.1.1.2, ω.1.1.2.1.1.2))))) _
      (fun ⟨⟨⟨u₁, l₁, w₁⟩, ⟨⟨idx₁, σ₁, _⟩, _⟩⟩, _⟩ ⟨⟨⟨u₂, l₂, w₂⟩, ⟨⟨idx₂, σ₂, _⟩, _⟩⟩, _⟩ => by
      simp only [Prod.ext_iff, funext_iff, z2S, colsToZeta, z2Re, Equiv.coe_fn_mk]; constructor
      · rintro ⟨hw, hidx, hτ, hX, hu2, hl2⟩; subst hw hidx
        exact ⟨⟨rfl, hmkτ_inj _ _ _ _ hτ⟩, fun c => by by_cases hc : c = w₁ <;> simp [hc, hX],
          fun c => by split_ifs <;> assumption, rfl⟩
      · rintro ⟨⟨hidx, hσ⟩, hX, hZ, hw⟩; subst hidx hσ hw
        have hXo := hX (otherCol w₁); have hZo := hZ (otherCol w₁); have hZw := hZ w₁
        simp only [↓reduceIte, otherCol_ne w₁] at hXo hZo hZw
        exact ⟨rfl, rfl, rfl, hXo, hZo, hZw⟩)]
    refine (rvCondInfo_congr_left_given_cond μLat _ (fun ω => ω.1.1.1.1.1) _ _
      fun ⟨⟨⟨_, _, w₁⟩, _⟩, _⟩ ⟨⟨⟨_, _, w₂⟩, _⟩, _⟩ hC => by
        have hw : w₁ = w₂ := (Prod.mk.inj hC).1; subst hw
        simp only [funext_iff, maskAt, z2S, colsToZeta, z2Re, Equiv.coe_fn_mk]; exact
          ⟨fun h => by simpa [otherCol_ne w₁] using h (otherCol w₁),
           fun h r => by by_cases hr : r = w₁ <;> simp [hr, h]⟩).trans ?_
    exact (congrArg₂ (fun g₁ g₂ => rvCondInfo μLat g₁ g₂ _) (funext fun ω => by simp [Φ, aM, swapSlot]) rfl).trans
      (congrArg (rvCondInfo μLat _ _) (funext fun ω => by simp [Φ, cM, swapSlot]))
  rw [hT1, hT2, mul_add]
  have hu1 := card_mul_rvCondInfo_unif_fst μPermCol (fun (idx : Fin (ℓ - 1)) ω => aX idx ω.2)
    (fun idx ω => vW (idx, ω)) (fun idx ω => (ω.1, cX idx ω.2))
  have hu2 := card_mul_rvCondInfo_unif_fst μPermCol (fun (idx : Fin (ℓ - 1)) ω => aM idx ω.2)
    (fun idx ω => vW (idx, ω)) (fun idx ω => (ω.1, cM idx ω.2))
  simp only [Fintype.card_fin] at hu1 hu2; rw [hu1, hu2]
  have hp_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hperm : ∀ idx : Fin (ℓ - 1), rvCondInfo μPermCol (fun ω => aX idx ω.2) (fun ω => vW (idx, ω))
        (fun ω => (ω.1, cX idx ω.2)) +
      rvCondInfo μPermCol (fun ω => aM idx ω.2) (fun ω => vW (idx, ω)) (fun ω => (ω.1, cM idx ω.2)) =
      (1 / (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ)) * ∑ τ : Equiv.Perm (Fin ℓ),
        (rvCondInfo μCol (aX idx) (fun ω => vW (idx, τ, ω)) (cX idx) +
          rvCondInfo μCol (aM idx) (fun ω => vW (idx, τ, ω)) (cM idx)) := fun idx => by
    have ha := card_mul_rvCondInfo_unif_fst μCol (fun (_ : Equiv.Perm (Fin ℓ)) => aX idx)
      (fun τ ω => vW (idx, τ, ω)) (fun _ => cX idx)
    have hb := card_mul_rvCondInfo_unif_fst μCol (fun (_ : Equiv.Perm (Fin ℓ)) => aM idx)
      (fun τ ω => vW (idx, τ, ω)) (fun _ => cM idx)
    rw [Finset.sum_add_distrib, ← ha, ← hb, ← mul_add, ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun idx _ => hperm idx, ← Finset.mul_sum, Finset.sum_comm]
  let μAllC := prodProbDist (piProbDist (fun _ : Fin ℓ => ColLatent k) fun _ => colLatentDist k) prot.allCoinsDist
  let picAt : Fin ℓ → ℝ := fun w => rvCondInfo μAllC (fun ω => maskAt w ((colsToZeta w ω.1).2.2.2 i))
      (fun ω => prot.localView i (colsToZeta w ω.1).2.2.2 ω.2.1 ω.2.2)
      (fun ω => ((colsToZeta w ω.1).1, (colsToZeta w ω.1).2.1)) +
    rvCondInfo μAllC (fun ω => maskAt w (colsToZeta w ω.1).1)
      (fun ω => prot.localView i (colsToZeta w ω.1).2.2.2 ω.2.1 ω.2.2)
      (fun ω => ((colsToZeta w ω.1).2.2.2 i, (colsToZeta w ω.1).2.1))
  have hper_τ : ∀ τ : Equiv.Perm (Fin ℓ),
      (∑ idx : Fin (ℓ - 1), (rvCondInfo μCol (aX idx) (fun ω => vW (idx, τ, ω)) (cX idx) +
        rvCondInfo μCol (aM idx) (fun ω => vW (idx, τ, ω)) (cM idx))) ≤
      picAt (τ (lastCol hℓ)) := fun τ => by
    have hds := abstract_switched_direct_sum (fun _ : Fin (ℓ - 1) => colLatentDist k)
      (prodProbDist (colLatentDist k) prot.allCoinsDist) (fun c => ipBit c.1.1 c.1.2 i (c.2 i))
      (fun c => c.1.1) (fun c => c.1.2) (fun ω => prot.localView i (Xof τ ω.1) ω.2.2.1 ω.2.2.2)
      (fun lc => (lc.1.1.1, lc.1.1.2)) (fun lc => lc.1.1.2)
    dsimp only at hds; let z0 : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
    refine (le_of_eq (Finset.sum_congr rfl fun idx _ => congrArg₂ (· + ·)
      (rvCondInfo_congr_inj μCol _ _ _ _ (g₁ := fun x => x) (g₂ := hdrFlatMap idx false z0)
        (fun _ _ h => h) (hdrFlatMap_injective idx _ _) (fun _ _ => by simp only [Prod.ext_iff, cX]))
      (rvCondInfo_congr_inj μCol _ _ _ _ (g₁ := fun x => x) (g₂ := hdrFlatMap idx false z0)
        (fun _ _ h => h) (hdrFlatMap_injective idx _ _)
        (fun _ _ => by simp only [Prod.ext_iff, cM])))).trans (hds.trans_eq ?_)
    have hlt_of_ne : ∀ r : Fin ℓ, r ≠ τ (lastCol hℓ) → (τ.symm r).1 < ℓ - 1 := fun r hr => by
      have := (τ.symm r).isLt; by_contra hge
      exact hr (τ.symm_apply_eq.mp (Fin.ext (by dsimp only [lastCol]; omega)))
    let eCol : ColT ≃ ((Fin ℓ → ColLatent k) × Coins) := ⟨fun ⟨S, ⟨l, c⟩⟩ =>
         (fun r => if hs : (τ.symm r).1 < ℓ - 1 then S ⟨(τ.symm r).1, hs⟩ else l, c),
       fun ⟨C, c⟩ => (fun t => C (τ (slotCol hℓ t)), (C (τ (lastCol hℓ)), c)),
       fun ⟨_, ⟨_, _⟩⟩ => Prod.ext (funext fun t => by simp [slotCol, t.isLt]) (Prod.ext (by simp [lastCol]) rfl),
       fun ⟨_, _⟩ => Prod.ext (funext fun r => by
         by_cases hs : (τ.symm r).1 < ℓ - 1
         · simp [hs, slotCol, show (⟨(τ.symm r).1, _⟩ : Fin ℓ) = τ.symm r from rfl]
         · have hl : τ.symm r = lastCol hℓ := Fin.ext (by have := (τ.symm r).isLt; dsimp only [lastCol]; omega)
           simp [hs, ← hl]) rfl⟩
    have hpushC : pushDist eCol μCol = μAllC := pushDist_equiv_of_p_eq eCol μCol μAllC fun ⟨S, ⟨l, c⟩⟩ => by
        change (∏ t : Fin (ℓ - 1), (colLatentDist k).p (S t)) * ((colLatentDist k).p l * prot.allCoinsDist.p c) =
          (∏ r : Fin ℓ, (colLatentDist k).p (if hs : (τ.symm r).1 < ℓ - 1 then S ⟨(τ.symm r).1, hs⟩ else l)) *
            prot.allCoinsDist.p c
        rw [← mul_assoc]; congr 1
        rw [Fintype.prod_equiv τ.symm _ (fun s => (colLatentDist k).p (if hs : s.1 < ℓ - 1 then S ⟨s.1, hs⟩ else l))
            (fun r => by simp),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lastCol hℓ)), mul_comm]
        simp only [lastCol, lt_self_iff_false, ↓reduceDIte]; congr 1
        exact Finset.prod_bij (fun t _ => slotCol hℓ t) (fun t _ => Finset.mem_erase.mpr
            ⟨fun e => Nat.ne_of_lt t.isLt (congrArg Fin.val e), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa [slotCol] using congrArg Fin.val h))
          (fun s hs => ⟨⟨s.1, by
            have hne : s.1 ≠ ℓ - 1 := fun e => (Finset.mem_erase.mp hs).1 (Fin.ext e)
            have := s.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun t _ => by simp [slotCol, t.isLt])
    dsimp only [picAt]; rw [← hpushC, rvCondInfo_pushDist, rvCondInfo_pushDist]
    have hXeq : ∀ S l, (colsToZeta (τ (lastCol hℓ)) (eCol (S, l)).1).2.2.2 = Xof τ S :=
      fun S l => funext fun p => funext fun r => by
        dsimp only [eCol, Xof, colsToZeta]
        by_cases hr : r = τ (lastCol hℓ) <;> [ (subst hr; simp [lastCol]); simp [hr, hlt_of_ne r hr] ]
    let liftV : (Fin (ℓ - 1) → Bool) → (Fin ℓ → Bool) := fun v r =>
      if hs : (τ.symm r).1 < ℓ - 1 then v ⟨(τ.symm r).1, hs⟩ else false
    have hlift_inj : Function.Injective liftV := fun _ _ h => funext fun t => by
      simpa [liftV, slotCol, t.isLt] using congrFun h (τ (slotCol hℓ t))
    refine congrArg₂ (· + ·) ?_ ?_
    · have h1 := rvCondInfo_congr_inj μCol (fun ω t => ipBit (ω.1 t).1.1 (ω.1 t).1.2 i ((ω.1 t).2 i))
        (fun ω => prot.localView i (Xof τ ω.1) ω.2.2.1 ω.2.2.2)
        (fun ω => (fun t => (ω.1 t).1.1, fun t => (ω.1 t).1.2, (ω.2.1.1.1, ω.2.1.1.2)))
        (fun ω => ((colsToZeta (τ (lastCol hℓ)) (eCol ω).1).1, (colsToZeta (τ (lastCol hℓ)) (eCol ω).1).2.1))
        (g₁ := liftV) (g₂ := fun x => x) hlift_inj (fun _ _ h => h)
        (fun ⟨S₁, ⟨l₁, _⟩⟩ ⟨S₂, ⟨l₂, _⟩⟩ => by
          simp only [Prod.ext_iff, funext_iff, colsToZeta, eCol, Equiv.coe_fn_mk]; exact ⟨fun ⟨hM, hZ, hl1, hl2⟩ =>
               ⟨fun r => by by_cases hs : (τ.symm r).1 < ℓ - 1 <;> simp [hs, hM, hl1],
                fun r => by by_cases hs : (τ.symm r).1 < ℓ - 1 <;> simp [hs, hZ, hl2]⟩,
             fun ⟨hM, hZ⟩ => ⟨fun t => by simpa [slotCol, t.isLt] using hM (τ (slotCol hℓ t)),
               fun t => by simpa [slotCol, t.isLt] using hZ (τ (slotCol hℓ t)),
               by simpa [lastCol] using hM (τ (lastCol hℓ)),
               by simpa [lastCol] using hZ (τ (lastCol hℓ))⟩⟩)
      refine h1.symm.trans (congrArg₂ (fun g₁ g₂ => rvCondInfo μCol g₁ g₂ _) (funext fun ⟨S, l⟩ => funext fun r => ?_)
        (funext fun ⟨S, ⟨l, c⟩⟩ => by dsimp only [Function.comp_def]; rw [hXeq S (l, c)]; rfl))
      dsimp only [Function.comp_def, liftV, maskAt]; rw [hXeq S l]
      by_cases hr : r = τ (lastCol hℓ) <;> [ (subst hr; simp [lastCol]); simp [hr, hlt_of_ne r hr, Xof] ]
    · have h2 := rvCondInfo_congr_inj μCol (fun ω t => (ω.1 t).1.1)
        (fun ω => prot.localView i (Xof τ ω.1) ω.2.2.1 ω.2.2.2)
        (fun ω => (fun t => ipBit (ω.1 t).1.1 (ω.1 t).1.2 i ((ω.1 t).2 i), fun t => (ω.1 t).1.2, ω.2.1.1.2))
        (fun ω => (Xof τ ω.1 i, (colsToZeta (τ (lastCol hℓ)) (eCol ω).1).2.1))
        (g₁ := liftV) (g₂ := fun x => x) hlift_inj (fun _ _ h => h)
        (fun ⟨S₁, ⟨l₁, _⟩⟩ ⟨S₂, ⟨l₂, _⟩⟩ => by
          simp only [Prod.ext_iff, funext_iff, colsToZeta, eCol, Xof, Equiv.coe_fn_mk]; exact ⟨fun ⟨hX, hZ, hl2⟩ =>
               ⟨fun r => by split_ifs with hs; exact hX ⟨_, hs⟩; rfl,
                fun r => by by_cases hs : (τ.symm r).1 < ℓ - 1 <;> simp [hs, hZ, hl2]⟩,
             fun ⟨hX, hZ⟩ => ⟨fun t => by simpa [slotCol, t.isLt] using hX (τ (slotCol hℓ t)),
               fun t => by simpa [slotCol, t.isLt] using hZ (τ (slotCol hℓ t)),
               by simpa [lastCol] using hZ (τ (lastCol hℓ))⟩⟩)
      refine h2.symm.trans ?_
      have hg1 : (fun ω : ColT => liftV (fun t => (ω.1 t).1.1)) =
          (fun ω => maskAt (τ (lastCol hℓ)) (colsToZeta (τ (lastCol hℓ)) ω.1).1) ∘ eCol :=
        funext fun ⟨S, l⟩ => funext fun r => by
          dsimp only [Function.comp_def, liftV, maskAt, colsToZeta, eCol, Equiv.coe_fn_mk]
          by_cases hr : r = τ (lastCol hℓ) <;> [ (subst hr; simp [lastCol]); simp [hr, hlt_of_ne r hr] ]
      have hg2 : (fun ω : ColT => prot.localView i (Xof τ ω.1) ω.2.2.1 ω.2.2.2) =
          (fun ω => prot.localView i (colsToZeta (τ (lastCol hℓ)) ω.1).2.2.2 ω.2.1 ω.2.2) ∘ eCol :=
        funext fun ⟨S, ⟨l, c⟩⟩ => by dsimp only [Function.comp_def]; rw [hXeq S (l, c)]; rfl
      have hg3 : (fun ω : ColT => (Xof τ ω.1 i, (colsToZeta (τ (lastCol hℓ)) (eCol ω).1).2.1)) =
          (fun ω => ((colsToZeta (τ (lastCol hℓ)) ω.1).2.2.2 i, (colsToZeta (τ (lastCol hℓ)) ω.1).2.1)) ∘ eCol :=
        funext fun ⟨S, l⟩ => by dsimp only [Function.comp_def]; rw [hXeq S l]
      rw [hg1, hg2, hg3]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hper_τ τ) (by positivity)).trans_eq ?_
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  rw [sum_perm_apply_eq (lastCol hℓ) picAt, one_div, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hp_pos.ne', one_mul]
  have hpushW : pushDist (fun x : Fin ℓ × ((Fin ℓ → ColLatent k) × Coins) =>
        (colsToZeta x.1 x.2.1, x.2.2)) (prodProbDist (unifDist (Fin ℓ)) μAllC) =
      prodProbDist (zetaDist k ℓ) prot.allCoinsDist := by
    let eW : (Fin ℓ × ((Fin ℓ → ColLatent k) × Coins)) ≃ ((Fin ℓ × (Fin ℓ → ColLatent k)) × Coins) :=
      ⟨fun ⟨w, ⟨C, c⟩⟩ => ((w, C), c), fun ⟨⟨w, C⟩, c⟩ => (w, (C, c)), fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
    have heW : pushDist eW (prodProbDist (unifDist (Fin ℓ)) μAllC) =
        prodProbDist (zetaColsLatentDist k ℓ) prot.allCoinsDist :=
      pushDist_equiv_of_p_eq eW _ _ fun ⟨_, ⟨_, _⟩⟩ => by
        unfold μAllC zetaColsLatentDist prodProbDist; dsimp only [eW, Equiv.coe_fn_mk]; ring
    rw [show (fun x : Fin ℓ × ((Fin ℓ → ColLatent k) × Coins) => (colsToZeta x.1 x.2.1, x.2.2)) =
        (fun p : (Fin ℓ × (Fin ℓ → ColLatent k)) × Coins => ((fun wc => colsToZeta wc.1 wc.2) p.1, p.2)) ∘ eW from rfl,
      ← pushDist_comp, heW]
    exact pushDist_prod_left (f := fun wc : Fin ℓ × (Fin ℓ → ColLatent k) => colsToZeta wc.1 wc.2) _ _
  have huW1 := card_mul_rvCondInfo_unif_fst μAllC (fun (w : Fin ℓ) ω => maskAt w ((colsToZeta w ω.1).2.2.2 i))
    (fun w ω => prot.localView i (colsToZeta w ω.1).2.2.2 ω.2.1 ω.2.2)
    (fun w ω => ((colsToZeta w ω.1).1, (colsToZeta w ω.1).2.1))
  have huW2 := card_mul_rvCondInfo_unif_fst μAllC (fun (w : Fin ℓ) ω => maskAt w (colsToZeta w ω.1).1)
    (fun w ω => prot.localView i (colsToZeta w ω.1).2.2.2 ω.2.1 ω.2.2)
    (fun w ω => ((colsToZeta w ω.1).2.2.2 i, (colsToZeta w ω.1).2.1))
  simp only [Fintype.card_fin] at huW1 huW2
  rw [Finset.sum_add_distrib, ← huW1, ← huW2, ← mul_add, ← mul_assoc,
    inv_mul_cancel₀ hℓpos.ne', one_mul, ← hpushW, rvCondInfo_pushDist, rvCondInfo_pushDist]
  exact congrArg₂ (· + ·)
    (rvCondInfo_congr_cond _ _ _ _ _ fun _ _ => by simp only [Prod.ext_iff, colsToZeta]; tauto).symm
    (rvCondInfo_congr_cond _ _ _ _ _ fun _ _ => by simp only [Prod.ext_iff, colsToZeta]; tauto).symm
end DisjDirectSum

/-! ## Section 2: Communication Cost, `[CM15-E4]` Refutations, & Finite Gibbs--Jensen Upper Bound -/
section CostAndGibbs
/-- Bit cost of a single clocked coordinator round (`0` for `.silent`, `1` for `.sentTo` / `.askedFrom`). -/
def eventBitCost {k : Nat} : RoundEvent k → Nat
  | .silent => 0 | .sentTo _ _ => 1 | .askedFrom _ _ => 1
/-- Total bits communicated across all `R` rounds of a global event transcript. -/
def msgCost {k R : Nat} (τ : Fin R → RoundEvent k) : Nat := ∑ t : Fin R, eventBitCost (τ t)
/-- Every round transmits at most `1` bit, so `msgCost τ ≤ R`. -/
theorem msgCost_le_rounds {k R : Nat} (τ : Fin R → RoundEvent k) : msgCost τ ≤ R :=
  calc msgCost τ ≤ ∑ _ : Fin R, 1 := Finset.sum_le_sum fun t _ => by cases τ t <;> simp [eventBitCost]
    _ = R := by simp
/-- Summing all `k` players' local transcript lengths equals the exact total bit count `msgCost τ`. -/
theorem sum_rawProjView_length_eq_msgCost {k : Nat} : ∀ {t : Nat} (τ : Fin t → RoundEvent k),
      ∑ i : Fin k, (rawProjView i τ).length = ∑ s : Fin t, eventBitCost (τ s)
  | 0, _ => by simp [rawProjView]
  | m + 1, τ => by
      have ih := sum_rawProjView_length_eq_msgCost (fun j : Fin m => τ j.castSucc)
      have hlast : ∑ i : Fin k, (eventViewPiece i (τ (Fin.last m))).length = eventBitCost (τ (Fin.last m)) := by
        cases τ (Fin.last m) with
        | silent => simp [eventViewPiece, eventBitCost]
        | sentTo p b =>
            simp only [eventViewPiece, eventBitCost]
            rw [Finset.sum_eq_single p] <;>
              [simp; (intro i _ hi; simp [hi.symm]); (intro h; exact absurd (Finset.mem_univ _) h)]
        | askedFrom p b =>
            simp only [eventViewPiece, eventBitCost]
            rw [Finset.sum_eq_single p] <;>
              [simp; (intro i _ hi; simp [hi.symm]); (intro h; exact absurd (Finset.mem_univ _) h)]
      rw [Fin.sum_univ_castSucc, ← ih, ← hlast, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [rawProjView]
/-- Expected total number of communicated bits of `prot` under input distribution `μ`. -/
noncomputable def expectedMsgCost {k R : Nat} {α β : Type} [Fintype α]
    (prot : CoordPrivProto k R α β) (μ : ProbDist (Fin k → α)) : ℝ :=
  ∑ ω : (Fin k → α) × (prot.PrivCoord × ∀ p, prot.PrivCoin p),
    (prodProbDist μ prot.allCoinsDist).p ω * (msgCost (prot.evalTranscript ω.1 ω.2.1 ω.2.2) : ℝ)
/-- Expected communication cost is bounded above by the worst-case clocked round budget `R`. -/
theorem expectedMsgCost_le_rounds {k R : Nat} {α β : Type} [Fintype α]
    (prot : CoordPrivProto k R α β) (μ : ProbDist (Fin k → α)) : expectedMsgCost prot μ ≤ (R : ℝ) :=
  (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (msgCost_le_rounds _))
    ((prodProbDist μ prot.allCoinsDist).nonneg ω)).trans_eq
    (by rw [← Finset.sum_mul, (prodProbDist μ prot.allCoinsDist).sum_one, one_mul])
/-- Sum of expected local-view lengths equals expected global message cost under any measure `ν`. -/
theorem sum_expected_projView_length {k R : Nat} {Ω : Type} [Fintype Ω]
    (ν : ProbDist Ω) (τ : Ω → Fin R → RoundEvent k) :
    (∑ i : Fin k, ∑ v : LocalView R, (pushDist (fun ω => projView i (τ ω)) ν).p v * (v.1.length : ℝ)) =
      ∑ ω : Ω, ν.p ω * (msgCost (τ ω) : ℝ) := by
  classical
  have hper : ∀ i : Fin k, (∑ v : LocalView R, (pushDist (fun ω => projView i (τ ω)) ν).p v * (v.1.length : ℝ)) =
      ∑ ω : Ω, ν.p ω * ((rawProjView i (τ ω)).length : ℝ) := fun i => by
    simp_rw [pushDist_p, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (projView i (τ ω))] <;>
      [simp [projView]; (intro v _ hv; simp [Ne.symm hv]); (intro h; exact absurd (Finset.mem_univ _) h)]
  simp_rw [hper]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => by
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_rawProjView_length_eq_msgCost]; rfl
/-- Constant random variables carry zero Shannon entropy. -/
theorem rvEnt_unit {Ω : Type} [Fintype Ω] (μ : ProbDist Ω) : rvEnt μ (fun _ => ()) = 0 := by
  unfold rvEnt entropy2; simp [pushDist_p, μ.sum_one]
/-- Conditional mutual information is bounded above by the Shannon entropy of its second argument. -/
theorem rvCondInfo_le_rvEnt_snd {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) :
    rvCondInfo μ fA fB fC ≤ rvEnt μ fB := by
  have h1 := rvCondInfo_nonneg μ fB fC (fun _ => ())
  rw [rvCondInfo_eq_rvEnt, rvEnt_unit, rvEnt_congr_fiber μ (fun ω => (fB ω, ())) fB (fun _ _ => by simp),
    rvEnt_congr_fiber μ (fun ω => (fC ω, ())) fC (fun _ _ => by simp),
    rvEnt_congr_fiber μ (fun ω => ((fB ω, fC ω), ())) (fun ω => (fB ω, fC ω)) (fun _ _ => by simp)] at h1
  have h2 := rvCondInfo_nonneg μ fB fB (fun ω => (fA ω, fC ω))
  rw [rvCondInfo_eq_rvEnt, rvEnt_congr_fiber μ (fun ω => (fB ω, (fA ω, fC ω))) (fun ω => ((fA ω, fB ω), fC ω))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => ((fB ω, fB ω), (fA ω, fC ω))) (fun ω => ((fA ω, fB ω), fC ω))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto)] at h2
  rw [rvCondInfo_eq_rvEnt]; linarith
/-- For a pure coordinator protocol (`IsPure`), `localView` and `projView` have identical entropy. -/
theorem isPure_localView_rvEnt_eq {k R : Nat} {α β Ω : Type} [Fintype Ω]
    (prot : CoordPrivProto k R α β) (hpure : prot.IsPure) (μ : ProbDist Ω)
    (fX : Ω → Fin k → α) (fR0 : Ω → prot.PrivCoord) (fR : Ω → ∀ p, prot.PrivCoin p) (i : Fin k) :
    rvEnt μ (fun ω => prot.localView i (fX ω) (fR0 ω) (fR ω)) =
      rvEnt μ (fun ω => projView i (prot.evalTranscript (fX ω) (fR0 ω) (fR ω))) :=
  rvEnt_congr_fiber μ _ _ fun ω₁ ω₂ => by
    have := hpure i
    simp [CoordPrivProto.localView, Subsingleton.elim (prot.initHdr (fR0 ω₁) i) (prot.initHdr (fR0 ω₂) i)]
/-- Upper bound `switchedIC prot ≤ 2 * ∑_i H_2(Π^i)` for any pure `Tribes` coordinator protocol. -/
theorem switchedIC_le_two_sum_projView_rvEnt {k m ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) (hpure : prot.IsPure) :
    let μ := prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist
    switchedIC prot ≤ 2 * ∑ i : Fin k,
      rvEnt μ (fun ω => projView i (prot.evalTranscript (fun p t r => (ω.1 t).2.2.2 p r) ω.2.1 ω.2.2)) := by
  dsimp only; unfold switchedIC; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  have h1 := rvCondInfo_le_rvEnt_snd (prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist)
    (fun ω t r => (ω.1 t).2.2.2 i r)
    (fun ω => prot.localView i (fun p t r => (ω.1 t).2.2.2 p r) ω.2.1 ω.2.2)
    (fun ω => (fun t => (ω.1 t).1, fun t => (ω.1 t).2.1, fun t => (ω.1 t).2.2.1))
  have h2 := rvCondInfo_le_rvEnt_snd (prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist)
    (fun ω t => (ω.1 t).1) (fun ω => prot.localView i (fun p t r => (ω.1 t).2.2.2 p r) ω.2.1 ω.2.2)
    (fun ω => (fun t r => (ω.1 t).2.2.2 i r, fun t => (ω.1 t).2.1, fun t => (ω.1 t).2.2.1))
  rw [isPure_localView_rvEnt_eq prot hpure] at h1 h2; linarith
/-- Upper bound `switchedICDisj prot ≤ 2 * ∑_i H_2(Π^i)` for any pure `Disj_{ℓ,k}` protocol. -/
theorem switchedICDisj_le_two_sum_projView_rvEnt {k ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) (hpure : prot.IsPure) :
    let μ := prodProbDist (zetaDist k ℓ) prot.allCoinsDist
    switchedICDisj prot ≤ 2 * ∑ i : Fin k,
      rvEnt μ (fun ω => projView i (prot.evalTranscript ω.1.2.2.2 ω.2.1 ω.2.2)) := by
  dsimp only; unfold switchedICDisj; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  have h1 := rvCondInfo_le_rvEnt_snd (prodProbDist (zetaDist k ℓ) prot.allCoinsDist)
    (fun ω => ω.1.2.2.2 i) (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2)
    (fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2.1))
  have h2 := rvCondInfo_le_rvEnt_snd (prodProbDist (zetaDist k ℓ) prot.allCoinsDist)
    (fun ω => ω.1.1) (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2)
    (fun ω => (ω.1.2.2.2 i, ω.1.2.1, ω.1.2.2.1))
  rw [isPure_localView_rvEnt_eq prot hpure] at h1 h2; linarith
/-- **`[CM15-E4]` `1`-Bit Counterexample Protocol (`e4WitnessProto`):** coordinator picks uniform `r₀ : Fin k` and sends
`1` bit to `r₀`, so `expectedMsgCost = 1` while `∑_i H_2(Π^i) > log_2 k + 1`. -/
noncomputable def e4WitnessProto (k : Nat) [NeZero k] : CoordPrivProto k 1 Unit Bool where
  PrivCoord := Fin k
  PrivCoin := fun _ => Unit
  Hdr := fun _ => Unit
  coordCoinDist := unifDist (Fin k)
  coinDist := fun _ => diracProbDist ()
  initHdr := fun _ _ => ()
  coordStep := fun _ r₀ _ => .sendTo r₀ true
  playerStep := fun _ _ _ _ _ => false
  output := fun _ _ => false
/-- Exact per-player entropy sum of `e4WitnessProto k` equals `log_2 k + (k - 1) log_2 (k / (k - 1))`. -/
theorem e4WitnessProto_entropy_sum (k : Nat) [NeZero k] (hk : 2 ≤ k) : (e4WitnessProto k).IsPure ∧
    expectedMsgCost (e4WitnessProto k) (diracProbDist fun _ => ()) = 1 ∧
    (∑ i : Fin k, rvEnt (e4WitnessProto k).allCoinsDist
        (fun c => projView i ((e4WitnessProto k).evalTranscript (fun _ => ()) c.1 c.2))) =
      Real.logb 2 (k : ℝ) + ((k : ℝ) - 1) * Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have htr : ∀ (r₀ : Fin k) (r : ∀ _ : Fin k, Unit),
      (e4WitnessProto k).evalTranscript (fun _ => ()) r₀ r = fun _ => .sentTo r₀ true :=
    fun r₀ r => funext fun t => by fin_cases t; rfl
  refine ⟨fun _ => ⟨fun _ _ => rfl⟩, ?_, ?_⟩
  · unfold expectedMsgCost
    have hcost : ∀ ω : (Fin k → Unit) × ((e4WitnessProto k).PrivCoord × ∀ p, (e4WitnessProto k).PrivCoin p),
        msgCost ((e4WitnessProto k).evalTranscript ω.1 ω.2.1 ω.2.2) = 1 := fun ⟨x, r₀, r⟩ => by
      rw [show x = fun _ => () from funext fun _ => rfl, htr r₀ r]; simp [msgCost, eventBitCost]
    rw [Finset.sum_congr rfl fun ω _ => by rw [hcost ω, Nat.cast_one, mul_one]]
    exact (prodProbDist _ _).sum_one
  · let v0 : LocalView 1 := ⟨[], by decide⟩; let v1 : LocalView 1 := ⟨[(false, true)], by decide⟩
    have hvne : v1 ≠ v0 := by
      intro h; have := congrArg (fun v => v.1.length) h; simp [v0, v1] at this
    have hall_p : ∀ r₀ : Fin k, (e4WitnessProto k).allCoinsDist.p (r₀, fun _ => ()) = 1 / (k : ℝ) := fun r₀ => by
        change (unifDist (Fin k)).p r₀ * ∏ _ : Fin k, (diracProbDist ()).p () = 1 / (k : ℝ)
        simp [unifDist, diracProbDist]
    have hper : ∀ i : Fin k, rvEnt (e4WitnessProto k).allCoinsDist
        (fun c => projView i ((e4WitnessProto k).evalTranscript (fun _ => ()) c.1 c.2)) =
        (1 / (k : ℝ)) * Real.logb 2 (k : ℝ) +
          (((k : ℝ) - 1) / (k : ℝ)) * Real.logb 2 ((k : ℝ) / ((k : ℝ) - 1)) := fun i => by
      let f := fun c : (e4WitnessProto k).PrivCoord × ∀ p, (e4WitnessProto k).PrivCoin p =>
        projView i ((e4WitnessProto k).evalTranscript (fun _ => ()) c.1 c.2)
      let P := pushDist f (e4WitnessProto k).allCoinsDist
      have hmap : ∀ (r₀ : Fin k) (r : ∀ _ : Fin k, Unit), f (r₀, r) = if r₀ = i then v1 else v0 :=
        fun r₀ r => Subtype.ext <| by
          dsimp only [f]; rw [htr r₀ r]
          dsimp only [projView, rawProjView, eventViewPiece, v0, v1]; by_cases h : r₀ = i <;> simp [h]
      have hp_eq : ∀ v : LocalView 1, P.p v = ∑ r₀ : Fin k, ∑ r : ∀ _ : Fin k, Unit,
          if f (r₀, r) = v then (e4WitnessProto k).allCoinsDist.p (r₀, r) else 0 := fun v => by
        rw [pushDist_p, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun r _ => by
          by_cases h : f (r₀, r) = v <;> simp [h]
      have hp1 : P.p v1 = 1 / (k : ℝ) := by
        rw [hp_eq v1, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (fun _ => ())] <;>
            [simp [hmap, hall_p]; (intro r _ hr; exact absurd (funext fun _ => rfl) hr);
             (intro h; exact absurd (Finset.mem_univ _) h)]
        · intro r₀ _ hr₀; exact Finset.sum_eq_zero fun r _ => by simp [hmap, hr₀, hvne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hp0 : P.p v0 = ((k : ℝ) - 1) / (k : ℝ) := by
        rw [hp_eq v0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          Finset.sum_eq_zero fun r _ => by simp [hmap, hvne], zero_add,
          Finset.sum_congr rfl (g := fun _ => 1 / (k : ℝ)) fun r₀ hr₀ => by
            rw [Finset.sum_eq_single (fun _ => ())] <;> [simp [hmap, (Finset.mem_erase.mp hr₀).1, hall_p];
               (intro r _ hr; exact absurd (funext fun _ => rfl) hr);
               (intro h; exact absurd (Finset.mem_univ _) h)],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      have hp_other : ∀ v : LocalView 1, v ≠ v1 → v ≠ v0 → P.p v = 0 := fun v h1 h0 => by
        rw [hp_eq v]; exact Finset.sum_eq_zero fun r₀ _ => Finset.sum_eq_zero fun r _ => by
          rw [hmap r₀ r]; by_cases h : r₀ = i <;> simp [h, h1.symm, h0.symm]
      change entropy2 P = _; unfold entropy2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvne.symm, Finset.mem_univ v0⟩),
        Finset.sum_eq_zero fun v hv => by
          rw [hp_other v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1]; simp,
        add_zero, hp1, hp0, Real.logb_div one_ne_zero hkpos.ne', Real.logb_one, zero_sub,
        Real.logb_div hk1pos.ne' hkpos.ne', Real.logb_div hkpos.ne' hk1pos.ne']; ring
    simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
/-- Elementary bound `log_2 3 < 2`. -/
theorem logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  have h := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : Nat))
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
/-- **`[CM15-E4]` General Refutation (`∀ k ≥ 3`):** `e4WitnessProto k` has `expectedMsgCost = 1` yet `log_2 k + 1 < ∑_i
H_2(Π^i)` (refuting `∑_i H_2(Π^i) ≤ (log_2 3) * R_exp` for every `k ≥ 3`). -/
theorem e4_refute_eq52_general (k : Nat) [NeZero k] (hk : 3 ≤ k) : (e4WitnessProto k).IsPure ∧
    expectedMsgCost (e4WitnessProto k) (diracProbDist fun _ => ()) = 1 ∧
    Real.logb 2 (k : ℝ) + 1 < ∑ i : Fin k, rvEnt (e4WitnessProto k).allCoinsDist
      (fun c => projView i ((e4WitnessProto k).evalTranscript (fun _ => ()) c.1 c.2)) := by
  obtain ⟨hp, hc, hsum⟩ := e4WitnessProto_entropy_sum k (by omega)
  refine ⟨hp, hc, ?_⟩; rw [hsum]; let n : Nat := k - 1; have hn2 : 2 ≤ n := by omega
  have hnr : (n : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hratio : (k : ℝ) / ((k : ℝ) - 1) = 1 + 1 / (n : ℝ) := by
    rw [← hnr]; field_simp [hnpos.ne']; linarith [hnr]
  have hpow : (2 : ℝ) < (1 + 1 / (n : ℝ)) ^ n := by
    have hbern : ∀ m : Nat, 1 + (m : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ m := fun m => by
      induction m with | zero => simp | succ m ih =>
        have h1 : (1 + (m : ℝ) * (1 / (n : ℝ))) + 1 / (n : ℝ) ≤ (1 + (m : ℝ) * (1 / (n : ℝ))) * (1 + 1 / (n : ℝ)) := by
          have : 0 ≤ (m : ℝ) * (1 / (n : ℝ)) * (1 / (n : ℝ)) := by positivity
          linarith
        calc 1 + ((m + 1 : Nat) : ℝ) * (1 / (n : ℝ)) = (1 + (m : ℝ) * (1 / (n : ℝ))) + 1 / (n : ℝ) := by push_cast; ring
          _ ≤ (1 + (m : ℝ) * (1 / (n : ℝ))) * (1 + 1 / (n : ℝ)) := h1
          _ ≤ (1 + 1 / (n : ℝ)) ^ (m + 1) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (hbern (n - 2)) (by positivity : (0 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ 2)
    rw [← pow_add, show 2 + (n - 2) = n by omega,
      show ((n - 2 : Nat) : ℝ) = (n : ℝ) - 2 by rw [Nat.cast_sub hn2]; norm_num] at hmul
    have hpoly : (1 + 1 / (n : ℝ)) ^ 2 * (1 + ((n : ℝ) - 2) * (1 / (n : ℝ))) - 2 =
        2 * ((n : ℝ) ^ 2 - (n : ℝ) - 1) / (n : ℝ) ^ 3 := by field_simp [hnpos.ne']; ring
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) ^ 2 - (n : ℝ) - 1) / (n : ℝ) ^ 3 := div_pos (by nlinarith) (pow_pos hnpos 3)
    linarith
  have hlog : (1 : ℝ) < (n : ℝ) * Real.logb 2 (1 + 1 / (n : ℝ)) := by
    have hlt := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2) hpow
    rwa [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlt
  rw [hratio, ← hnr]; linarith
/-- **`[CM15-E4]` Concrete Refutation at `k = 16`:** `expectedMsgCost = 1`, `log_2 3 < 2 < 5 < ∑_i H_2(Π^i)`. -/
theorem e4_refute_eq52_k16 : (e4WitnessProto 16).IsPure ∧
    expectedMsgCost (e4WitnessProto 16) (diracProbDist fun _ => ()) = 1 ∧
    Real.logb 2 3 < 2 ∧ (5 : ℝ) < ∑ i : Fin 16, rvEnt (e4WitnessProto 16).allCoinsDist
      (fun c => projView i ((e4WitnessProto 16).evalTranscript (fun _ => ()) c.1 c.2)) := by
  obtain ⟨hp, hc, hgt⟩ := e4_refute_eq52_general 16 (by omega)
  have h16 : Real.logb 2 ((16 : Nat) : ℝ) = 4 := by
    rw [show ((16 : Nat) : ℝ) = (2 : ℝ) ^ (4 : Nat) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  exact ⟨hp, hc, logb_two_three_lt_two, by linarith⟩
/-- **`[CM15-E4]` Concrete Refutation at `k = 64`:** `expectedMsgCost = 1`, `log_2 3 < 2 < 7 < ∑_i H_2(Π^i)`. -/
theorem e4_refute_eq52_k64 : (e4WitnessProto 64).IsPure ∧
    expectedMsgCost (e4WitnessProto 64) (diracProbDist fun _ => ()) = 1 ∧
    Real.logb 2 3 < 2 ∧ (7 : ℝ) < ∑ i : Fin 64, rvEnt (e4WitnessProto 64).allCoinsDist
      (fun c => projView i ((e4WitnessProto 64).evalTranscript (fun _ => ()) c.1 c.2)) := by
  obtain ⟨hp, hc, hgt⟩ := e4_refute_eq52_general 64 (by omega)
  have h64 : Real.logb 2 ((64 : Nat) : ℝ) = 6 := by
    rw [show ((64 : Nat) : ℝ) = (2 : ℝ) ^ (6 : Nat) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  exact ⟨hp, hc, logb_two_three_lt_two, by linarith⟩
/-- Geometric entropy envelope `g(x) = x log_2(1 + 1/x) + log_2(1 + x)` (`0` for `x ≤ 0`). -/
noncomputable def geomEnt (x : ℝ) : ℝ := if x ≤ 0 then 0 else x * Real.logb 2 (1 + 1 / x) + Real.logb 2 (1 + x)
/-- Exact count of `LocalView R` transcripts of length `t ≤ R` is `4^t`. -/
theorem card_localView_len (R t : Nat) (ht : t ≤ R) :
    (Finset.univ.filter fun v : LocalView R => v.1.length = t).card = 4 ^ t := by
  have hbij : (Finset.univ.filter fun v : LocalView R => v.1.length = t).card =
      (Finset.univ : Finset (Fin t → Bool × Bool)).card :=
    Finset.card_bij (fun v hv => fun j : Fin t => v.1[j.1]'(by have := (Finset.mem_filter.mp hv).2; omega))
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ heq => Subtype.ext <| List.ext_getElem
        ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) fun j hj₁ _ => by
          simpa using congrFun heq ⟨j, (Finset.mem_filter.mp hv₁).2 ▸ hj₁⟩)
      (fun f _ => ⟨⟨List.ofFn f, by simp [ht]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, funext fun j => by simp⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
/-- Finite Gibbs cross-entropy inequality: `H_2(P) ≤ ∑_a -(P(a) log_2 Q(a))` whenever `Q > 0` and `∑ Q ≤ 1`. -/
theorem entropy2_le_cross_entropy {α : Type} [Fintype α] (P : ProbDist α) (Q : α → ℝ)
    (hQpos : ∀ a, 0 < Q a) (hQsum : ∑ a : α, Q a ≤ 1) :
    entropy2 P ≤ ∑ a : α, -(P.p a * Real.logb 2 (Q a)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hkl : ∑ a : α, (P.p a * Real.logb 2 (Q a) - P.p a * Real.logb 2 (P.p a)) ≤ 0 :=
    (Finset.sum_le_sum (g := fun a => (Q a - P.p a) / Real.log 2) fun a _ => by
      rcases (P.nonneg a).eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [zero_mul, sub_zero, sub_self]; exact div_nonneg (hQpos a).le hlog2.le
      · have hmul : P.p a * Real.log (Q a / P.p a) ≤ Q a - P.p a := by
          have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hQpos a) hpos)) hpos.le
          rwa [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at this
        rw [show P.p a * Real.logb 2 (Q a) - P.p a * Real.logb 2 (P.p a) =
            (P.p a * Real.log (Q a / P.p a)) / Real.log 2 by
          rw [Real.log_div (hQpos a).ne' hpos.ne', Real.logb, Real.logb]; ring]
        exact div_le_div_of_nonneg_right hmul hlog2.le).trans
      (by rw [← Finset.sum_div, Finset.sum_sub_distrib, P.sum_one]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2.le)
  unfold entropy2; linarith [Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun a => P.p a * Real.logb 2 (Q a)) (g := fun a => P.p a * Real.logb 2 (P.p a)),
    Finset.sum_neg_distrib (s := Finset.univ) (f := fun a => P.p a * Real.logb 2 (P.p a)),
    Finset.sum_neg_distrib (s := Finset.univ) (f := fun a => P.p a * Real.logb 2 (Q a))]
/-- **Finite Gibbs--KL Entropy Bound on `LocalView R`:** for any `μ₀ > 0` and distribution `P` on `LocalView R` with
expected length `μ`, `H_2(P) ≤ 2 μ + μ log_2(1 + 1/μ₀) + log_2(1 + μ₀)`. -/
theorem localView_entropy2_le_gibbs {R : Nat} (P : ProbDist (LocalView R)) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    let μ := ∑ v : LocalView R, P.p v * (v.1.length : ℝ)
    entropy2 P ≤ 2 * μ + μ * Real.logb 2 (1 + 1 / μ₀) + Real.logb 2 (1 + μ₀) := by
  dsimp only; let q : ℝ := μ₀ / (μ₀ + 1); have h1pos : (0 : ℝ) < μ₀ + 1 := by linarith
  have hqpos : 0 < q := div_pos hμ₀ h1pos
  let Q : LocalView R → ℝ := fun v => (1 / (μ₀ + 1)) * q ^ v.1.length * (1 / 4 : ℝ) ^ v.1.length
  have hQsum : ∑ v : LocalView R, Q v ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (R + 1))
      (g := fun v : LocalView R => v.1.length) (f := Q)
      (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le v.2))]
    have hterm : ∀ t ∈ Finset.range (R + 1), (∑ v ∈ Finset.univ.filter fun v : LocalView R => v.1.length = t, Q v) =
          (1 / (μ₀ + 1)) * q ^ t := fun t ht => by
      rw [Finset.sum_congr rfl (g := fun _ => (1 / (μ₀ + 1)) * q ^ t * (1 / 4 : ℝ) ^ t)
            fun v hv => by dsimp only [Q]; rw [(Finset.mem_filter.mp hv).2],
        Finset.sum_const, card_localView_len R t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)),
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h4 : (4 : ℝ) ^ t * (1 / 4 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
      calc (4 : ℝ) ^ t * ((1 / (μ₀ + 1)) * q ^ t * (1 / 4 : ℝ) ^ t) =
            (1 / (μ₀ + 1)) * q ^ t * ((4 : ℝ) ^ t * (1 / 4 : ℝ) ^ t) := by ring
        _ = (1 / (μ₀ + 1)) * q ^ t := by rw [h4, mul_one]
    have hgeom : ∀ n : Nat, (1 - q) * ∑ t ∈ Finset.range n, q ^ t = 1 - q ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← (show 1 - q = 1 / (μ₀ + 1) by dsimp only [q]; field_simp [h1pos.ne']; ring), hgeom (R + 1)]
    linarith [pow_nonneg hqpos.le (R + 1)]
  have hlogQ : ∀ v : LocalView R, -Real.logb 2 (Q v) =
      (v.1.length : ℝ) * (2 + Real.logb 2 (1 + 1 / μ₀)) + Real.logb 2 (1 + μ₀) := fun v => by
    dsimp only [Q]
    have h4 : Real.logb 2 ((1 / 4 : ℝ) ^ v.1.length) = -2 * (v.1.length : ℝ) := by
      rw [Real.logb_pow, Real.logb_div one_ne_zero (by norm_num), Real.logb_one, zero_sub,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; ring
    have hqlog : Real.logb 2 (q ^ v.1.length) = -(v.1.length : ℝ) * Real.logb 2 (1 + 1 / μ₀) := by
      rw [Real.logb_pow, show q = (1 + 1 / μ₀)⁻¹ by dsimp only [q]; field_simp [hμ₀.ne', h1pos.ne'],
        Real.logb_inv]; ring
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_div one_ne_zero h1pos.ne', Real.logb_one, zero_sub, hqlog, h4, add_comm μ₀ 1]; ring
  refine (entropy2_le_cross_entropy P Q (fun v => by positivity) hQsum).trans_eq ?_
  have hrhs : ∀ v : LocalView R, -(P.p v * Real.logb 2 (Q v)) =
      (P.p v * (v.1.length : ℝ)) * (2 + Real.logb 2 (1 + 1 / μ₀)) + P.p v * Real.logb 2 (1 + μ₀) := fun v => by
    rw [show -(P.p v * Real.logb 2 (Q v)) = P.p v * (-Real.logb 2 (Q v)) by ring, hlogQ v]; ring
  simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]; ring
/-- If a `LocalView R` distribution has expected length `0`, it is supported on `[]` and has entropy `0`. -/
theorem localView_entropy2_eq_zero_of_mean_zero {R : Nat} (P : ProbDist (LocalView R))
    (h0 : ∑ v : LocalView R, P.p v * (v.1.length : ℝ) = 0) : entropy2 P = 0 := by
  let v0 : LocalView R := ⟨[], Nat.zero_le R⟩
  have hzero : ∀ v : LocalView R, v ≠ v0 → P.p v = 0 := fun v hv => by
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (P.nonneg w) (Nat.cast_nonneg _)).mp h0 v (Finset.mem_univ v)) with hp | hlen
    · exact hp
    · exact absurd (Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp hlen))) hv
  have hp0 : P.p v0 = 1 := by
    have h1 := P.sum_one
    rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0),
      Finset.sum_eq_zero fun v hv => hzero v (Finset.mem_erase.mp hv).1, add_zero] at h1
  unfold entropy2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0),
    Finset.sum_eq_zero fun v hv => by rw [hzero v (Finset.mem_erase.mp hv).1]; simp, add_zero, hp0]
  simp
/-- **`[CM15-E4-COLD-P2-JENSEN]` Exact Concave--Jensen Geometric Entropy Sum Bound:** `∑_i H_2(P i) ≤ 2 R_exp + k ·
geomEnt (R_exp / k)` for all `k ≥ 1` (zero `k = Ω(log n)` side condition). -/
theorem cold_p2_concave_jensen_entropy_sum_bound {k R : Nat} [NeZero k] (P : Fin k → ProbDist (LocalView R)) :
    let R_exp := ∑ i : Fin k, ∑ v : LocalView R, (P i).p v * (v.1.length : ℝ)
    ∑ i : Fin k, entropy2 (P i) ≤ 2 * R_exp + (k : ℝ) * geomEnt (R_exp / (k : ℝ)) := by
  dsimp only; let R_exp := ∑ i : Fin k, ∑ v : LocalView R, (P i).p v * (v.1.length : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hnn : ∀ i : Fin k, 0 ≤ ∑ v : LocalView R, (P i).p v * (v.1.length : ℝ) := fun i =>
    Finset.sum_nonneg fun v _ => mul_nonneg ((P i).nonneg v) (Nat.cast_nonneg _)
  rcases (Finset.sum_nonneg fun i _ => hnn i : 0 ≤ R_exp).eq_or_lt with h0 | hpos
  · have hall := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp h0.symm i (Finset.mem_univ i)
    rw [← h0]; simp [geomEnt, fun i => localView_entropy2_eq_zero_of_mean_zero (P i) (hall i)]
  · let μ₀ : ℝ := R_exp / (k : ℝ); have hμ₀ : 0 < μ₀ := div_pos hpos hkpos
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => localView_entropy2_le_gibbs (P i) hμ₀
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hge : geomEnt μ₀ = μ₀ * Real.logb 2 (1 + 1 / μ₀) + Real.logb 2 (1 + μ₀) := by
      unfold geomEnt; simp [not_le.mpr hμ₀]
    rw [hge]; have hkμ : (k : ℝ) * μ₀ = R_exp := mul_div_cancel₀ R_exp hkpos.ne'
    linarith [show (k : ℝ) * (μ₀ * Real.logb 2 (1 + 1 / μ₀) + Real.logb 2 (1 + μ₀)) =
      R_exp * Real.logb 2 (1 + 1 / μ₀) + (k : ℝ) * Real.logb 2 (1 + μ₀) by
        rw [mul_add, ← mul_assoc, hkμ]]
/-- Generic Cold-P2 Gibbs--Jensen bound on `∑_i H_2(projView i)` pushed from any latent input source `νS`. -/
theorem sum_projView_rvEnt_le_cold_p2 {k R : Nat} [NeZero k] {ΩS α β : Type}
    [Fintype ΩS] [Fintype α] (prot : CoordPrivProto k R α β) (νS : ProbDist ΩS)
    (mkX : ΩS → Fin k → α) :
    let μ := prodProbDist νS prot.allCoinsDist; let R_exp := expectedMsgCost prot (pushDist mkX νS)
    (∑ i : Fin k, rvEnt μ (fun ω => projView i (prot.evalTranscript (mkX ω.1) ω.2.1 ω.2.2))) ≤
      2 * R_exp + (k : ℝ) * geomEnt (R_exp / (k : ℝ)) ∧
    ∀ {μ₀ : ℝ}, 0 < μ₀ → (∑ i : Fin k, rvEnt μ (fun ω => projView i (prot.evalTranscript (mkX ω.1) ω.2.1 ω.2.2))) ≤
        (2 + Real.logb 2 (1 + 1 / μ₀)) * R_exp + (k : ℝ) * Real.logb 2 (1 + μ₀) := by
  dsimp only; let μ := prodProbDist νS prot.allCoinsDist
  let τ : ΩS × (prot.PrivCoord × ∀ p, prot.PrivCoin p) → Fin R → RoundEvent k :=
    fun ω => prot.evalTranscript (mkX ω.1) ω.2.1 ω.2.2
  have hpush := pushDist_prod_left (f := mkX) νS prot.allCoinsDist
  have hRexp : (∑ i : Fin k, ∑ v : LocalView R, (pushDist (fun ω => projView i (τ ω)) μ).p v * (v.1.length : ℝ)) =
      expectedMsgCost prot (pushDist mkX νS) := by
    classical
    rw [sum_expected_projView_length μ τ]; unfold expectedMsgCost; rw [← hpush]
    simp_rw [pushDist_p, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (mkX ω.1, ω.2)] <;>
      [simp [μ, τ]; (intro x _ hx; simp [Ne.symm hx]); (intro h; exact absurd (Finset.mem_univ _) h)]
  refine ⟨?_, fun {μ₀} hμ₀ => ?_⟩
  · have hj := cold_p2_concave_jensen_entropy_sum_bound (fun i => pushDist (fun ω => projView i (τ ω)) μ)
    dsimp only at hj; rw [hRexp] at hj; exact hj
  · have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      localView_entropy2_le_gibbs (pushDist (fun ω => projView i (τ ω)) μ) hμ₀
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hRexp] at hsum; unfold rvEnt; linarith
/-- Combined switched-IC upper bound for pure `Tribes` coordinator protocols via Cold-P2 Gibbs--Jensen. -/
theorem switchedIC_le_cold_p2_gibbs {k m ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) (hpure : prot.IsPure) :
    let R_exp := expectedMsgCost prot (zetaTribesInputDist k m ℓ)
    switchedIC prot ≤ 4 * R_exp + 2 * (k : ℝ) * geomEnt (R_exp / (k : ℝ)) ∧
    ∀ {μ₀ : ℝ}, 0 < μ₀ → switchedIC prot ≤ 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) * R_exp +
        2 * (k : ℝ) * Real.logb 2 (1 + μ₀) := by
  obtain ⟨h1, h2⟩ := sum_projView_rvEnt_le_cold_p2 prot (zetaTribesDist k m ℓ) (fun S p t r => (S t).2.2.2 p r)
  have hbase := switchedIC_le_two_sum_projView_rvEnt prot hpure; dsimp only [zetaTribesInputDist] at h1 h2 hbase ⊢
  exact ⟨by linarith, fun {μ₀} hμ₀ => by linarith [h2 hμ₀]⟩
/-- Combined switched-IC upper bound for pure `Disj_{ℓ,k}` coordinator protocols via Cold-P2 Gibbs--Jensen. -/
theorem switchedICDisj_le_cold_p2_gibbs {k ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) (hpure : prot.IsPure) :
    ∀ {μ₀ : ℝ}, 0 < μ₀ → switchedICDisj prot ≤
      2 * (2 + Real.logb 2 (1 + 1 / μ₀)) * expectedMsgCost prot (zetaInputDist k ℓ) +
        2 * (k : ℝ) * Real.logb 2 (1 + μ₀) := fun {μ₀} hμ₀ => by
  have h2 := (sum_projView_rvEnt_le_cold_p2 prot (zetaDist k ℓ) (fun s => s.2.2.2)).2 hμ₀
  have hbase := switchedICDisj_le_two_sum_projView_rvEnt prot hpure; dsimp only [zetaInputDist] at h2 hbase ⊢; linarith
end CostAndGibbs

/-! ## Section 3: `Theorem 1` Unconditional Coordinator Lower Bounds (`Tribes_{m,ℓ,k}` & `Disj_{ℓ,k}`) -/
section Theorem1Coord
/-- Elementary bound `1 / 2 ≤ Real.log 2` via `Real.log (1 / 2) ≤ -1 / 2`. -/
theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith
/-- Elementary bound `Real.logb 2 (1 + x) ≤ 2 * x` for `0 ≤ x`. -/
theorem logb_two_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.logb 2 (1 + x) ≤ 2 * x := by
  have h1 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  rw [Real.logb]
  calc Real.log (1 + x) / Real.log 2 ≤ x / Real.log 2 := div_le_div_of_nonneg_right h1 (Real.log_pos one_lt_two).le
    _ ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx (by norm_num) one_half_le_log_two
    _ = 2 * x := by ring
/-- **Full `CM15` Switched-IC Lower Bound for `Tribes_{m,ℓ,k}`:** `m (ℓ - 1) ((k - 1) / 192) (1 - 2δ)² ≤ switchedIC
prot` for all `k ≥ 2, m ≥ 1, ℓ ≥ 2, δ ≤ 1/2`. -/
theorem cm15_tribes_ic_lower_bound {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ]
    (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (hprot : prot.ComputesWithinErr (cm15Tribes k m ℓ) δ) :
    (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (((k - 1 : ℝ) / 192) * (1 - 2 * δ) ^ 2) ≤ switchedIC prot := by
  have h12 := theorem12_pic_disj2_lower_bound hk (disjToDisj2Proto hℓ (tribesToDisjProto prot)) hδ
    (obs10_disj_to_disj2_correct hℓ _ (theorem6_tribes_to_disj_correct prot hprot))
  have h9' : ((ℓ - 1 : Nat) : ℝ) * (((k - 1 : ℝ) / 192) * (1 - 2 * δ) ^ 2) ≤ partialIC (tribesToDisjProto prot) :=
    (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)).trans (theorem9_pic_disj_direct_sum hℓ _)
  have h8' := (mul_le_mul_of_nonneg_left h9' (Nat.cast_nonneg m)).trans (lemma8_tribes_to_disj_direct_sum prot)
  rwa [← mul_assoc] at h8'
/-- Reusable Gibbs contradiction at `δ = 1/3`: `A k / 3456 ≤ ic` and Gibbs envelope imply `2⁻¹⁸ A k ≤ R_exp`. -/
theorem gibbs_lb_one_third {A k ic R_exp : ℝ} (hA : 1 ≤ A) (hk : 0 < k) (hic : A * k / 3456 ≤ ic)
    (hgibbs : ∀ {μ₀ : ℝ}, 0 < μ₀ → ic ≤ 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) * R_exp + 2 * k * Real.logb 2 (1 + μ₀)) :
    (1 / 2 ^ 18 : ℝ) * A * k ≤ R_exp := by
  by_contra hlt; push Not at hlt; let μ₀ : ℝ := (1 / 2 ^ 18 : ℝ) * A; have hμ₀ : 0 < μ₀ := by positivity
  have hinv : 1 + 1 / μ₀ ≤ (2 : ℝ) ^ (19 : Nat) := by
    have hdiv : 1 / μ₀ ≤ (2 : ℝ) ^ (18 : Nat) := by
      rw [div_le_iff₀ hμ₀]; dsimp only [μ₀]; norm_num; linarith
    norm_num at hdiv ⊢; linarith
  have hlog1 : Real.logb 2 (1 + 1 / μ₀) ≤ 19 := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < 1 + 1 / μ₀) hinv
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hlog2 := logb_two_one_add_le hμ₀.le; have hup := hgibbs hμ₀
  have hcoeff0 : 0 ≤ 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) := by
    have := Real.logb_nonneg one_lt_two (by linarith [one_div_pos.mpr hμ₀] : (1 : ℝ) ≤ 1 + 1 / μ₀)
    linarith
  have hstep1 : 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) * R_exp ≤ 42 * (μ₀ * k) := by
    nlinarith [mul_pos hμ₀ hk, show R_exp ≤ μ₀ * k by dsimp only [μ₀]; linarith]
  have hstep2 : 2 * k * Real.logb 2 (1 + μ₀) ≤ 4 * (μ₀ * k) := by nlinarith
  have htot : A * k / 3456 ≤ 46 * (μ₀ * k) := by linarith
  dsimp only [μ₀] at htot; nlinarith [mul_pos (by linarith : (0 : ℝ) < A) hk]
/-- **`Theorem 1` (`CM15`, `δ = 1/3`, Coordinator Model, Unconditional for ALL `k ≥ 2, m ≥ 1, ℓ ≥ 2`):** every pure
`1/3`-error private-coin coordinator protocol for `Tribes_{m,ℓ,k}` incurs expected bit cost and worst-case round count
at least `2⁻¹⁸ m (ℓ - 1) k = Ω(m ℓ k)`. -/
theorem theorem1_tribes_coord_lb_one_third {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ]
    (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool)
    (hpure : prot.IsPure) (hprot : prot.ComputesWithinErr (cm15Tribes k m ℓ) (1 / 3)) :
    (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ expectedMsgCost prot (zetaTribesInputDist k m ℓ) ∧
    (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hℓ1 : (1 : ℝ) ≤ ((ℓ - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - 1)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hic := cm15_tribes_ic_lower_bound hk hℓ prot (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hprot
  have hic' : ((m : ℝ) * ((ℓ - 1 : Nat) : ℝ)) * (k : ℝ) / 3456 ≤ switchedIC prot :=
    (by have : 0 ≤ (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) := by positivity
        nlinarith : _ ≤ (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (((k - 1 : ℝ) / 192) * (1 - 2 * (1 / 3 : ℝ)) ^ 2)).trans hic
  have hlb := gibbs_lb_one_third (A := (m : ℝ) * ((ℓ - 1 : Nat) : ℝ)) (k := (k : ℝ))
    (by nlinarith) (by linarith) hic' (switchedIC_le_cold_p2_gibbs prot hpure).2
  have hlb' : (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤
      expectedMsgCost prot (zetaTribesInputDist k m ℓ) := by linarith
  exact ⟨hlb', hlb'.trans (expectedMsgCost_le_rounds prot _)⟩
/-- **`Theorem 1` (`CM15`, General `δ ∈ [0, 1/2)`):** every pure `δ`-error coordinator protocol for `Tribes_{m,ℓ,k}`
satisfies `((1 - 2δ)⁴ / 2¹⁶) m (ℓ - 1) k ≤ expectedMsgCost ≤ R`. -/
theorem theorem1_tribes_coord_lb_general {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ]
    (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool)
    (hpure : prot.IsPure) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hprot : prot.ComputesWithinErr (cm15Tribes k m ℓ) δ) :
    ((1 - 2 * δ) ^ 4 / 2 ^ 16 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤
      expectedMsgCost prot (zetaTribesInputDist k m ℓ) ∧
    ((1 - 2 * δ) ^ 4 / 2 ^ 16 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ) := by
  let c : ℝ := 1 - 2 * δ; have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith
  have hc2le : c ^ 2 ≤ 1 := by nlinarith
  have hc4c2 : c ^ 4 ≤ c ^ 2 := by
    rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]; exact mul_le_of_le_one_right (sq_nonneg c) hc2le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hℓ1 : (1 : ℝ) ≤ ((ℓ - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - 1)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let A : ℝ := (m : ℝ) * ((ℓ - 1 : Nat) : ℝ); have hA1 : 1 ≤ A := by dsimp only [A]; nlinarith
  have hAc2 : 0 ≤ A * c ^ 2 := by positivity
  have hic' : A * (k : ℝ) * c ^ 2 / 384 ≤ switchedIC prot :=
    (by nlinarith : _ ≤ A * (((k - 1 : ℝ) / 192) * c ^ 2)).trans
      (by simpa only [A, c] using cm15_tribes_ic_lower_bound hk hℓ prot hδ.le hprot)
  have hlb : (c ^ 4 / 2 ^ 16 : ℝ) * A * (k : ℝ) ≤ expectedMsgCost prot (zetaTribesInputDist k m ℓ) := by
    by_contra hlt; push Not at hlt; let μ₀ : ℝ := (c ^ 4 / 2 ^ 16 : ℝ) * A
    have hμ₀ : 0 < μ₀ := by positivity
    have hinv : 1 + 1 / μ₀ ≤ (2 : ℝ) ^ (17 : Nat) / c ^ 4 := by
      have hdiv : 1 / μ₀ ≤ (2 : ℝ) ^ (16 : Nat) / c ^ 4 := by
        rw [div_le_div_iff₀ hμ₀ (pow_pos hc0 4)]; dsimp only [μ₀]
        have : (2 : ℝ) ^ (16 : Nat) * (c ^ 4 / 2 ^ 16) = c ^ 4 := by ring
        nlinarith [pow_pos hc0 4]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (16 : Nat) / c ^ 4 :=
        (one_le_div (pow_pos hc0 4)).mpr (by norm_num; linarith [hc4c2.trans hc2le])
      have h2eq : (2 : ℝ) ^ (17 : Nat) / c ^ 4 = (2 : ℝ) ^ (16 : Nat) / c ^ 4 + (2 : ℝ) ^ (16 : Nat) / c ^ 4 := by ring
      linarith
    have hlogc : Real.logb 2 (1 / c) ≤ 2 / c := by
      have h1 : Real.log (1 / c) ≤ 1 / c := by
        linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hc0)]
      rw [Real.logb]
      calc Real.log (1 / c) / Real.log 2 ≤ (1 / c) / Real.log 2 :=
            div_le_div_of_nonneg_right h1 (Real.log_pos one_lt_two).le
        _ ≤ (1 / c) / (1 / 2) := div_le_div_of_nonneg_left (one_div_pos.mpr hc0).le (by norm_num) one_half_le_log_two
        _ = 2 / c := by ring
    have hc_le : 1 / c ≤ 1 / c ^ 2 := by rw [div_le_div_iff₀ hc0 (pow_pos hc0 2)]; nlinarith
    have hlog1 : Real.logb 2 (1 + 1 / μ₀) ≤ 17 + 8 / c ^ 2 := by
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < 1 + 1 / μ₀) hinv
      rw [Real.logb_div (by positivity) (pow_pos hc0 4).ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at h; push_cast at h
      have hneg : -Real.logb 2 c = Real.logb 2 (1 / c) := by rw [one_div, Real.logb_inv]
      have h8 : 4 * (2 / c) = 8 * (1 / c) := by ring
      have h8' : 8 * (1 / c ^ 2) = 8 / c ^ 2 := by ring
      linarith
    have hlog2 := logb_two_one_add_le hμ₀.le; have hup := (switchedIC_le_cold_p2_gibbs prot hpure).2 hμ₀
    have h1c2 : (1 : ℝ) ≤ 1 / c ^ 2 := (one_le_div (pow_pos hc0 2)).mpr hc2le
    have hcoeff : 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) ≤ 54 / c ^ 2 := by
      have h38 : (38 : ℝ) + 16 / c ^ 2 ≤ 54 / c ^ 2 := by
        have : (38 : ℝ) ≤ 38 * (1 / c ^ 2) := by linarith
        linarith [show 38 * (1 / c ^ 2) + 16 / c ^ 2 = 54 / c ^ 2 by ring]
      linarith [show 2 * (2 + (17 + 8 / c ^ 2)) = 38 + 16 / c ^ 2 by ring]
    have hcoeff0 : 0 ≤ 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) := by
      have := Real.logb_nonneg one_lt_two (by linarith [one_div_pos.mpr hμ₀] : (1 : ℝ) ≤ 1 + 1 / μ₀)
      linarith
    have hstep1 : 2 * (2 + Real.logb 2 (1 + 1 / μ₀)) *
        expectedMsgCost prot (zetaTribesInputDist k m ℓ) ≤ (54 / c ^ 2) * (μ₀ * (k : ℝ)) :=
      (mul_le_mul_of_nonneg_left (by dsimp only [μ₀]; linarith) hcoeff0).trans
        (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    have hstep2 : 2 * (k : ℝ) * Real.logb 2 (1 + μ₀) ≤ 4 * (μ₀ * (k : ℝ)) := by nlinarith
    have htot : A * (k : ℝ) * c ^ 2 / 384 ≤ ((54 * c ^ 2 + 4 * c ^ 4) / 2 ^ 16) * (A * (k : ℝ)) := by
      rw [← (show (54 / c ^ 2 + 4) * (μ₀ * (k : ℝ)) =
        ((54 * c ^ 2 + 4 * c ^ 4) / 2 ^ 16) * (A * (k : ℝ)) by dsimp only [μ₀]; field_simp [hc0.ne'])]
      linarith
    have h58 : ((54 * c ^ 2 + 4 * c ^ 4) / 2 ^ 16) * (A * (k : ℝ)) ≤ (58 / 2 ^ 16 : ℝ) * (A * (k : ℝ) * c ^ 2) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (54 * c ^ 2 + 4 * c ^ 4) / 2 ^ 16 ≤ (58 / 2 ^ 16) * c ^ 2)
        (by positivity : (0 : ℝ) ≤ A * (k : ℝ)); linarith
    have hlt58 : (58 / 2 ^ 16 : ℝ) * (A * (k : ℝ) * c ^ 2) <
        (1 / 384 : ℝ) * (A * (k : ℝ) * c ^ 2) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    linarith
  have hlb' : ((1 - 2 * δ) ^ 4 / 2 ^ 16 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤
      expectedMsgCost prot (zetaTribesInputDist k m ℓ) := by dsimp only [c, A] at hlb; linarith
  exact ⟨hlb', hlb'.trans (expectedMsgCost_le_rounds prot _)⟩
/-- **`Disj_{ℓ,k}` Corollary (`δ = 1/3`):** every pure `1/3`-error coordinator protocol for `Disj_{ℓ,k}` satisfies `2⁻¹⁸
(ℓ - 1) k ≤ expectedMsgCost ≤ R` for all `k ≥ 2, ℓ ≥ 2`. -/
theorem corollary_disj_coord_lb_one_third {k ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool)
    (hpure : prot.IsPure) (hprot : prot.ComputesWithinErr (cm15Disj k ℓ) (1 / 3)) :
    (1 / 2 ^ 18 : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ expectedMsgCost prot (zetaInputDist k ℓ) ∧
    (1 / 2 ^ 18 : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ) := by
  have hℓ1 : (1 : ℝ) ≤ ((ℓ - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - 1)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h12 := theorem12_pic_disj2_lower_bound hk (disjToDisj2Proto hℓ prot)
    (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) (obs10_disj_to_disj2_correct hℓ prot hprot)
  have hpic : ((ℓ - 1 : Nat) : ℝ) * (((k - 1 : ℝ) / 192) * (1 - 2 * (1 / 3 : ℝ)) ^ 2) ≤ switchedICDisj prot :=
    ((mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)).trans
      (theorem9_pic_disj_direct_sum hℓ prot)).trans (partialIC_le_switchedICDisj prot)
  have hic' : ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) / 3456 ≤ switchedICDisj prot :=
    (by nlinarith : _ ≤ ((ℓ - 1 : Nat) : ℝ) * (((k - 1 : ℝ) / 192) * (1 - 2 * (1 / 3 : ℝ)) ^ 2)).trans hpic
  have hlb := gibbs_lb_one_third hℓ1 (by linarith) hic' (switchedICDisj_le_cold_p2_gibbs prot hpure)
  exact ⟨hlb, hlb.trans (expectedMsgCost_le_rounds prot _)⟩
end Theorem1Coord

/-! ## Section 4: Little-Endian `⌈log_2 k⌉`-Bit Node-Address Codec for Point-to-Point Simulation -/
section P2PSimulation
/-- Little-endian `L`-bit binary encoding of `n : Nat`. -/
def natToBitsLE : Nat → Nat → List Bool
  | 0, _ => [] | L + 1, n => decide (n % 2 = 1) :: natToBitsLE L (n / 2)
/-- Length of `natToBitsLE L n` is `L`. -/
theorem natToBitsLE_length : ∀ (L n : Nat), (natToBitsLE L n).length = L
  | 0, _ => rfl | L + 1, n => by simp [natToBitsLE, natToBitsLE_length L (n / 2)]
/-- Folding `natToBitsLE L n` back into `Nat` recovers `n` whenever `n < 2 ^ L`. -/
theorem foldr_natToBitsLE : ∀ (L n : Nat), n < 2 ^ L →
    (natToBitsLE L n).foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0 = n
  | 0, n, h => by simp [natToBitsLE]; omega
  | L + 1, n, h => by
      have hdiv : n / 2 < 2 ^ L := by rw [pow_succ'] at h; omega
      simp only [natToBitsLE, List.foldr_cons, foldr_natToBitsLE L (n / 2) hdiv]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega
/-- Decode a little-endian bit list into `Fin k` (falling back to `dflt` on out-of-range values). -/
def decodeNodeBits {k : Nat} (dflt : Fin k) (bits : List Bool) : Fin k :=
  let n := bits.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0
  if h : n < k then ⟨n, h⟩ else dflt
/-- Exact round-trip decoding of `Fin k` from `Nat.clog 2 k` little-endian address bits. -/
theorem decodeNodeBits_natToBitsLE {k : Nat} (dflt v : Fin k) :
    decodeNodeBits dflt (natToBitsLE (Nat.clog 2 k) v.val) = v := by
  have hlt : v.val < 2 ^ Nat.clog 2 k := lt_of_lt_of_le v.isLt (Nat.le_pow_clog (by norm_num) k)
  unfold decodeNodeBits; simp only [foldr_natToBitsLE _ _ hlt, v.isLt, ↓reduceDIte]
end P2PSimulation
end PNP.CM15MessagePassingTribesTheorem
