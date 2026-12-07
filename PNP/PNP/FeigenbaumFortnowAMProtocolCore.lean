/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomSelfReducibilityCore
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.PolyTimeTransducerBridge

/-!
# Feigenbaum–Fortnow Protocol Core: Bounded Chebyshev Concentration and `AM/poly ∩ coNP/poly`

This module formalizes the Feigenbaum–Fortnow (*SIAM J. Comput.* 22(5):994–1005, 1993; *Structures*
1991, Theorem 3.1) two-round Arthur–Merlin protocol placing the complement `Lᶜ` of any
non-adaptively random-self-reducible `NP` language in `AM/poly ⊆ NP/poly` (and in uniform `AM`
whenever the expected `YES`-query mass and query count are polynomial-time computable):

1. **Bounded Integer Chebyshev Concentration (`Section 1`):**
   * `blockSum f m t w` summing bounded natural-valued observables `0 ≤ f u ≤ B` across `t`
     independent `m`-bit blocks in `wordsOfLen (t * m)`.
   * `chebyshev_bounded_block_tail`: exact integer second-moment tail inequality
     `gap ^ 2 * count ≤ t * B ^ 2 * (2 ^ m) ^ (t + 2)` with `1/20`-quantile specializations for
     bounded sums (`chebyshev_blockSum_deviate_20`), upper `5 u` bad-seed bounds
     (`chebyshev_blockCount_upper_20`), and union bounds (`ff_two_twentieths_to_third`).
2. **Constructive Feigenbaum–Fortnow AM Verifier (`Section 2`):**
   * `ffProtocolCheck`: deterministic `CorePolyTimeFn`-compiled verifier taking `(x, q, e, rLen, B, ρ, w)`
     where Arthur reveals `t = 12 * (300 * q^2 + 300)` independent seeds `r_j ∈ {0, 1}^{rLen}`,
     and Merlin returns `w = pairWord ansVec witPack` encoding all `t * q` claimed query answers
     and packed fixed-stride `NP` witnesses (`slotDecode`).
   * `ffProtocol_soundness_completeness`: unified `≥ 2/3` completeness (`L x = false`) and `≤ 1/3`
     soundness (`L x = true`) over `wordsOfLen rLenAM` whenever `e` approximates `t * M_{|x|} / 2^{rLen}`
     within `±1`.
3. **Feigenbaum–Fortnow `AM/poly`, `coNP/poly`, and Uniform `AM` Theorems (`Section 3`):**
   * `feigenbaum_fortnow_rsr_in_AMPoly`: `InNP L → IsNonAdaptiveRSR L k → InCoreAMPoly (fun x => !L x)`.
   * `feigenbaum_fortnow_rsr_in_coNPPoly`: `InNP L → IsNonAdaptiveRSR L k → InCoNPPoly L` via Adleman
     derandomization (`inCoreAMPoly_implies_inNPPoly`).
   * `feigenbaum_fortnow_rsr_in_NPPoly_inter_coNPPoly`: `InNP L → IsNonAdaptiveRSR L k → InNPPoly L ∧ InCoNPPoly L`.
   * `feigenbaum_fortnow_uniform_mass_in_AM`: `InNP L → IsUniformMassNonAdaptiveRSR L k → InBM_AM (fun x => !L x)`,
     together with `InBM_PiP 2 (fun x => !L x)`, `InCoNPPoly L`, and the unconditional instantiation
     `parityWord_neg_in_AM`.

Literature context:
* Feigenbaum & Fortnow (1993), *Random-self-reducibility of complete sets*, *SIAM J. Comput.*
  22(5):994–1005 (*Structures* 1991, pp. 124–132).
* Adleman (1978), *Two theorems on random polynomial time*, *FOCS* 1978.
-/

set_option autoImplicit false

namespace PNP.FeigenbaumFortnowAMProtocolCore

open PNP.ImpagliazzoFiveWorldsCore (Word InP InNP inP_implies_bmPolyTimeBool
  bmPolyTimeBool_implies_inP core_unaryLe unaryLe unaryLe_eq core_boundedIndexFold
  core_takeUnary takeUnary takeUnary_eq core_dropUnary dropUnary dropUnary_eq core_unaryId)
open PNP.RandomSelfReducibilityCore (rsrOracleVec rsrOracleVec_length rsrQueryHitCount
  rsrYesCount IsNonAdaptiveRSR IsExactNonAdaptiveRSR IsPolyNonAdaptiveRSR
  IsUniformMassNonAdaptiveRSR rsrYesCount_eq_sum_queries rsrYesCount_le
  rsrYesCount_eq_of_length_eq wordsOfLen_take_filter_rsr parityWord
  parityWord_isUniformMass2RSR xorWords)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly InCoreAMPoly InCoreCoAMPoly
  inCoreAMPoly_implies_inNPPoly inNP_implies_inNPPoly inNP_implies_coreVerifier
  blockCount blockCount_add_neg core_polyUnary core_andBit core_orBit core_notBit core_eqBit
  wordsOfLen_add_eq_flatMap bt_sum_flatMap_nat bt_sum_mul_const_nat bt_sum_const_mul_nat
  bt_filter_le_sum_nat)
open PNP.MerlinArthurProofSystems (AMProofSystem PolyBoundedAMProofs InBM_AM
  inBM_AM_subset_inBM_PiP2 inBM_AM_to_inCoreAMPoly)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton
  inBM_P_implies_inBM_NP)
open PNP.SecondOrderBoundedArith (encodeVarWord decodeVarWord encodeVarWord_length
  decodeVarWord_encodeVarWord core_decodeVarWord)
open PNP.SecondOrderPHHierarchy (InBM_PiP slotDecode allWordsOfLen mem_allWordsOfLen_iff
  core_take core_drop core_boundedAll)
open PNP.CanonicalPairsAndOptimalSystems (core_lenLe)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_consBit_of core_headBit core_tailW_of core_isNil_of
  core_fst core_snd core_fst_of core_snd_of core_comp core_pair core_append core_ite
  core_iteBool core_unaryLenMul)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)

/-! ## Section 1: Bounded Integer Chebyshev Concentration Over Block Draws -/

/-- Sum of observable `f : Word → Nat` across `t` consecutive `m`-bit slices of `w`. -/
def blockSum (f : Word → Nat) (m : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | t + 1, w => f (w.take m) + blockSum f m t (w.drop m)

/-- `blockSum` of a Boolean `0/1` indicator agrees with `BogdanovTrevisanAMDerandCore.blockCount`. -/
theorem blockSum_bool_eq_blockCount (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (w : Word),
      blockSum (fun u => if P u then 1 else 0) m t w = blockCount P m t w
  | 0, _ => rfl
  | t + 1, w => by
      simp only [blockSum, blockCount, blockSum_bool_eq_blockCount P m t (w.drop m)]

-- Integer list sum helpers over `wordsOfLen`.
private theorem ff_sum_add_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem ff_sum_flatMap_int {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem ff_sum_const_mul_int {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    (xs.map fun a => c * f a).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem ff_sum_mul_const_int {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    (xs.map fun a => f a * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem ff_sum_map_const_int {α : Type} (xs : List α) (c : Int) :
    (xs.map fun _ => c).sum = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

private theorem ff_filter_le_sum_int {α : Type} (xs : List α) (p : α → Bool)
    (w : α → Int) (c : Int) (h0 : ∀ x ∈ xs, 0 ≤ w x)
    (h : ∀ x ∈ xs, p x = true → c ≤ w x) :
    c * ((xs.filter p).length : Int) ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have h0' : ∀ x ∈ as, 0 ≤ w x := fun x hx => h0 x (List.mem_cons_of_mem a hx)
      have ih' := ih h0' fun x hx hp => h x (List.mem_cons_of_mem a hx) hp
      have ha0 := h0 a List.mem_cons_self
      have ha := h a List.mem_cons_self
      cases hpa : p a with
      | false =>
          simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons]
          linarith
      | true =>
          simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, Nat.cast_add,
            Nat.cast_one, List.map_cons, List.sum_cons]
          have hc := ha hpa
          nlinarith

private theorem ff_wordsOfLen_add_sum_int (k m : Nat) (f g : Word → Int) :
    ((wordsOfLen (k + m)).map fun w => f (w.take k) * g (w.drop k)).sum =
      ((wordsOfLen k).map f).sum * ((wordsOfLen m).map g).sum := by
  rw [wordsOfLen_add_eq_flatMap, ff_sum_flatMap_int]
  have h1 : (wordsOfLen k).map (fun u =>
      (((wordsOfLen m).map fun v => u ++ v).map fun w => f (w.take k) * g (w.drop k)).sum) =
      (wordsOfLen k).map (fun u => f u * ((wordsOfLen m).map g).sum) := by
    refine List.map_congr_left fun u hu => ?_
    have huk : u.length = k := (mem_wordsOfLen_iff k u).mp hu
    rw [List.map_map]
    have hm : ((wordsOfLen m).map ((fun w => f (w.take k) * g (w.drop k)) ∘ fun v => u ++ v)) =
        (wordsOfLen m).map (fun v => f u * g v) := by
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_def]
      rw [List.take_left' huk, List.drop_left' huk]
    rw [hm, ff_sum_const_mul_int]
  rw [h1, ff_sum_mul_const_int]

private theorem ff_filter_len_le_of_imp {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have iha := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      cases hp : p a
      · cases hq : q a <;> simp [hp, hq] <;> omega
      · have hq := h a List.mem_cons_self hp
        simp [hp, hq, iha]

private theorem ff_filter_add_not {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun a => !p a).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      cases hp : p a <;> simp only [List.filter_cons, hp, Bool.false_eq_true, Bool.not_false,
        Bool.not_true, ↓reduceIte, List.length_cons] <;> omega

private theorem ff_wordsOfLen_add_sum_int_left (k m : Nat) (f : Word → Int) :
    ((wordsOfLen (k + m)).map fun w => f (w.take k)).sum =
      ((wordsOfLen k).map f).sum * (2 ^ m : Int) := by
  have h := ff_wordsOfLen_add_sum_int k m f (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ff_sum_map_const_int, wordsOfLen_length]
  simp [Nat.cast_pow]

private theorem ff_wordsOfLen_add_sum_int_right (k m : Nat) (g : Word → Int) :
    ((wordsOfLen (k + m)).map fun w => g (w.drop k)).sum =
      (2 ^ k : Int) * ((wordsOfLen m).map g).sum := by
  have h := ff_wordsOfLen_add_sum_int k m (fun _ => 1) g
  simp only [one_mul] at h
  rw [h, ff_sum_map_const_int, wordsOfLen_length]
  simp [Nat.cast_pow]

-- Centered integer deviation sum across `t` independent `m`-bit slices.
private def blockDevSumNat (f : Word → Nat) (m K : Nat) : Nat → Word → Int
  | 0, _ => 0
  | t + 1, w => ((f (w.take m) : Int) * (2 ^ m : Int) - (K : Int)) +
      blockDevSumNat f m K t (w.drop m)

private theorem blockDevSumNat_eq (f : Word → Nat) (m K t : Nat) (w : Word) :
    blockDevSumNat f m K t w =
      (blockSum f m t w : Int) * (2 ^ m : Int) - ((t * K : Nat) : Int) := by
  induction t generalizing w with
  | zero => simp [blockDevSumNat, blockSum]
  | succ t ih =>
      simp only [blockDevSumNat, blockSum, ih (w.drop m), Nat.cast_add, Nat.succ_mul]
      ring

private theorem single_devNat_sum_zero (f : Word → Nat) (m : Nat) :
    let K := ((wordsOfLen m).map f).sum
    ((wordsOfLen m).map fun u => (f u : Int) * (2 ^ m : Int) - (K : Int)).sum = 0 := by
  intro K
  have hsplit : ∀ xs : List Word,
      (xs.map fun u => (f u : Int) * (2 ^ m : Int) - (K : Int)).sum =
      ((xs.map f).sum : Int) * (2 ^ m : Int) - (xs.length : Int) * (K : Int) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
  rw [hsplit (wordsOfLen m), wordsOfLen_length]
  dsimp only [K]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem single_devNat_sq_sum_le (f : Word → Nat) (m B : Nat)
    (hbd : ∀ u ∈ wordsOfLen m, f u ≤ B) :
    let K := ((wordsOfLen m).map f).sum
    ((wordsOfLen m).map fun u => ((f u : Int) * (2 ^ m : Int) - (K : Int)) ^ 2).sum ≤
      (B : Int) ^ 2 * (2 ^ m : Int) ^ 3 := by
  intro K
  have hK_le : K ≤ (wordsOfLen m).length * B := by
    have hgen : ∀ xs : List Word, (∀ u ∈ xs, f u ≤ B) → (xs.map f).sum ≤ xs.length * B := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hxs a List.mem_cons_self
          have h2 := ih fun u hu => hxs u (List.mem_cons_of_mem _ hu)
          omega
    exact hgen (wordsOfLen m) hbd
  rw [wordsOfLen_length] at hK_le
  have hpt : ∀ u ∈ wordsOfLen m,
      ((f u : Int) * (2 ^ m : Int) - (K : Int)) ^ 2 ≤ ((B : Int) * (2 ^ m : Int)) ^ 2 := by
    intro u hu
    have hfu : (f u : Int) ≤ (B : Int) := Int.ofNat_le.mpr (hbd u hu)
    have hKI : (K : Int) ≤ (2 ^ m : Int) * (B : Int) := by exact_mod_cast hK_le
    have h2pos : (0 : Int) ≤ (2 ^ m : Int) := by positivity
    have hB0 : (0 : Int) ≤ (B : Int) := Int.natCast_nonneg B
    have hK0 : (0 : Int) ≤ (K : Int) := Int.natCast_nonneg K
    have hf0 : (0 : Int) ≤ (f u : Int) := Int.natCast_nonneg _
    have hlow : -((B : Int) * (2 ^ m : Int)) ≤ (f u : Int) * (2 ^ m : Int) - (K : Int) := by
      nlinarith
    have hhigh : (f u : Int) * (2 ^ m : Int) - (K : Int) ≤ (B : Int) * (2 ^ m : Int) := by
      nlinarith
    exact sq_le_sq.mpr (abs_le.mpr ⟨by rw [abs_of_nonneg (by positivity)]; exact hlow,
      by rw [abs_of_nonneg (by positivity)]; exact hhigh⟩)
  have hsum : ∀ xs : List Word, (∀ u ∈ xs, ((f u : Int) * (2 ^ m : Int) - (K : Int)) ^ 2 ≤
      ((B : Int) * (2 ^ m : Int)) ^ 2) →
      (xs.map fun u => ((f u : Int) * (2 ^ m : Int) - (K : Int)) ^ 2).sum ≤
        (xs.length : Int) * ((B : Int) * (2 ^ m : Int)) ^ 2 := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hxs a List.mem_cons_self
        have h2 := ih fun u hu => hxs u (List.mem_cons_of_mem _ hu)
        linarith
  have hs := hsum (wordsOfLen m) hpt
  rw [wordsOfLen_length] at hs
  have hrhs : ((2 ^ m : Nat) : Int) * ((B : Int) * (2 ^ m : Int)) ^ 2 =
      (B : Int) ^ 2 * (2 ^ m : Int) ^ 3 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; ring
  exact hs.trans_eq hrhs

private theorem blockDevSumNat_sum_zero (f : Word → Nat) (m t : Nat) :
    let K := ((wordsOfLen m).map f).sum
    ((wordsOfLen (t * m)).map (blockDevSumNat f m K t)).sum = 0 := by
  intro K
  induction t with
  | zero => simp [wordsOfLen, blockDevSumNat]
  | succ t ih =>
      have hmul : (t + 1) * m = m + t * m := by ring
      rw [hmul]
      have h0 : ((wordsOfLen (m + t * m)).map (blockDevSumNat f m K (t + 1))).sum =
          ((wordsOfLen (m + t * m)).map fun w =>
            ((f (w.take m) : Int) * (2 ^ m : Int) - (K : Int)) +
              blockDevSumNat f m K t (w.drop m)).sum := rfl
      have hL := ff_wordsOfLen_add_sum_int_left m (t * m)
        (fun u => (f u : Int) * (2 ^ m : Int) - (K : Int))
      have hR := ff_wordsOfLen_add_sum_int_right m (t * m) (blockDevSumNat f m K t)
      rw [h0, ff_sum_add_int, hL, hR, single_devNat_sum_zero f m, ih, zero_mul, mul_zero, add_zero]

private theorem blockDevSumNat_sq_sum_le (f : Word → Nat) (m t B : Nat)
    (hbd : ∀ u ∈ wordsOfLen m, f u ≤ B) :
    let K := ((wordsOfLen m).map f).sum
    ((wordsOfLen (t * m)).map fun w => blockDevSumNat f m K t w ^ 2).sum ≤
      (t : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 2) := by
  intro K
  induction t with
  | zero => simp [wordsOfLen, blockDevSumNat]
  | succ t ih =>
      have hmul : (t + 1) * m = m + t * m := by ring
      rw [hmul]
      let d : Word → Int := fun u => (f u : Int) * (2 ^ m : Int) - (K : Int)
      have hexp : ∀ w : Word, blockDevSumNat f m K (t + 1) w ^ 2 =
          d (w.take m) ^ 2 + (2 * d (w.take m) * blockDevSumNat f m K t (w.drop m) +
            blockDevSumNat f m K t (w.drop m) ^ 2) := fun w => by
        dsimp only [blockDevSumNat, d]; ring
      have hmap : ((wordsOfLen (m + t * m)).map fun w => blockDevSumNat f m K (t + 1) w ^ 2).sum =
          ((wordsOfLen (m + t * m)).map fun w => d (w.take m) ^ 2).sum +
          ((wordsOfLen (m + t * m)).map fun w =>
            2 * d (w.take m) * blockDevSumNat f m K t (w.drop m)).sum +
          ((wordsOfLen (m + t * m)).map fun w => blockDevSumNat f m K t (w.drop m) ^ 2).sum := by
        have hm1 : ((wordsOfLen (m + t * m)).map fun w => blockDevSumNat f m K (t + 1) w ^ 2).sum =
            ((wordsOfLen (m + t * m)).map fun w => d (w.take m) ^ 2 +
              (2 * d (w.take m) * blockDevSumNat f m K t (w.drop m) +
                blockDevSumNat f m K t (w.drop m) ^ 2)).sum :=
          congrArg List.sum (List.map_congr_left fun w _ => hexp w)
        rw [hm1, ff_sum_add_int, ff_sum_add_int]; ring
      have hcross : ((wordsOfLen (m + t * m)).map fun w =>
          2 * d (w.take m) * blockDevSumNat f m K t (w.drop m)).sum = 0 := by
        have h := ff_wordsOfLen_add_sum_int m (t * m) (fun u => 2 * d u) (blockDevSumNat f m K t)
        rw [h, blockDevSumNat_sum_zero f m t, mul_zero]
      have hleft : ((wordsOfLen (m + t * m)).map fun w => d (w.take m) ^ 2).sum =
          ((wordsOfLen m).map fun u => d u ^ 2).sum * (2 ^ (t * m) : Int) := by
        have h := ff_wordsOfLen_add_sum_int_left m (t * m) (fun u => d u ^ 2)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      have hright : ((wordsOfLen (m + t * m)).map fun w => blockDevSumNat f m K t (w.drop m) ^ 2).sum =
          (2 ^ m : Int) * ((wordsOfLen (t * m)).map fun w => blockDevSumNat f m K t w ^ 2).sum :=
        ff_wordsOfLen_add_sum_int_right m (t * m) (fun w => blockDevSumNat f m K t w ^ 2)
      have hs1 := single_devNat_sq_sum_le f m B hbd
      have hpow1 : ((wordsOfLen m).map fun u => d u ^ 2).sum * (2 ^ (t * m) : Int) ≤
          (B : Int) ^ 2 * (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t := by
        have heq_p : (2 ^ (t * m) : Int) = (2 ^ m : Int) ^ t := by rw [Nat.mul_comm, pow_mul]
        rw [heq_p]
        exact mul_le_mul_of_nonneg_right hs1 (by positivity)
      have hpow2 : (2 ^ m : Int) *
          ((wordsOfLen (t * m)).map fun w => blockDevSumNat f m K t w ^ 2).sum ≤
          (t : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 3) := by
        calc (2 ^ m : Int) * ((wordsOfLen (t * m)).map fun w => blockDevSumNat f m K t w ^ 2).sum
            ≤ (2 ^ m : Int) * ((t : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 2)) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (t : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 3) := by rw [pow_succ']; ring
      have hcomb : (B : Int) ^ 2 * (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t +
          (t : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 3) =
          ((t + 1 : Nat) : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 1 + 2) := by
        have hp3t : (2 ^ m : Int) ^ 3 * (2 ^ m : Int) ^ t = (2 ^ m : Int) ^ (t + 3) := by
          rw [← pow_add, Nat.add_comm 3 t]
        rw [mul_assoc ((B : Int) ^ 2), hp3t, show t + 3 = t + 1 + 2 from rfl,
          Nat.cast_add, Nat.cast_one]; ring
      rw [hmap, hcross, add_zero, hleft, hright]
      exact (add_le_add hpow1 hpow2).trans_eq hcomb

/-- **Finite Bounded Integer Chebyshev Second-Moment Tail Bound (`chebyshev_bounded_block_tail`):**
For any observable `0 ≤ f u ≤ B` on `wordsOfLen m` with sum `K = ∑_u f u`, the fraction of
`t`-block draws deviating by `≥ gap` from `t * K / 2^m` obeys
`gap ^ 2 * count ≤ t * B ^ 2 * (2 ^ m) ^ (t + 2)`. -/
theorem chebyshev_bounded_block_tail (f : Word → Nat) (m t B gap : Nat)
    (hbd : ∀ u ∈ wordsOfLen m, f u ≤ B) :
    let K := ((wordsOfLen m).map f).sum
    gap ^ 2 * ((wordsOfLen (t * m)).filter fun w =>
        decide (gap ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
          ((t * K : Nat) : Int)))).length ≤
      t * B ^ 2 * (2 ^ m) ^ (t + 2) := by
  intro K
  have hsq : ((gap : Int) ^ 2) * (((wordsOfLen (t * m)).filter fun w =>
      decide (gap ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
        ((t * K : Nat) : Int)))).length : Int) ≤
      (t : Int) * (B : Int) ^ 2 * (2 ^ m : Int) ^ (t + 2) := by
    have hpt : ∀ w ∈ wordsOfLen (t * m),
        decide (gap ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
          ((t * K : Nat) : Int))) = true →
        (gap : Int) ^ 2 ≤ blockDevSumNat f m K t w ^ 2 := by
      intro w _ hw
      have hle : (gap : Int) ≤ Int.natAbs (blockDevSumNat f m K t w) := by
        rw [blockDevSumNat_eq]; exact Int.ofNat_le.mpr (decide_eq_true_eq.mp hw)
      have h1 := mul_self_le_mul_self (Int.natCast_nonneg gap) hle
      rwa [← sq, ← sq, Int.natAbs_sq] at h1
    have hfilt := ff_filter_le_sum_int (wordsOfLen (t * m))
      (fun w => decide (gap ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
        ((t * K : Nat) : Int))))
      (fun w => blockDevSumNat f m K t w ^ 2) ((gap : Int) ^ 2)
      (fun _ _ => sq_nonneg _) hpt
    exact hfilt.trans (blockDevSumNat_sq_sum_le f m t B hbd)
  exact Int.ofNat_le.mp (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsq)

/-- `1/20`-probability concentration for `blockSum` deviating by `u * 2^m` when `u = 300 * B^2 + 300`
and `t = 12 * u`. -/
theorem chebyshev_blockSum_deviate_20 (f : Word → Nat) (m B : Nat)
    (hbd : ∀ u ∈ wordsOfLen m, f u ≤ B) :
    let u := 300 * B ^ 2 + 300
    let t := 12 * u
    let K := ((wordsOfLen m).map f).sum
    20 * ((wordsOfLen (t * m)).filter fun w =>
        decide (u * 2 ^ m ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
          ((t * K : Nat) : Int)))).length ≤ 2 ^ (t * m) := by
  intro u t K
  have htail := chebyshev_bounded_block_tail f m t B (u * 2 ^ m) hbd
  dsimp only at htail
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have h2m_pos : 0 < (2 ^ m) ^ 2 := Nat.pow_pos (Nat.two_pow_pos m)
  have hdiv_pos : 0 < u ^ 2 * (2 ^ m) ^ 2 := Nat.mul_pos (Nat.pow_pos hu_pos) h2m_pos
  have hpow : (2 ^ m) ^ (t + 2) = (2 ^ m) ^ 2 * 2 ^ (t * m) := by
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm m t, Nat.mul_comm]
  have h20 : 20 * (u ^ 2 * (2 ^ m) ^ 2) * ((wordsOfLen (t * m)).filter fun w =>
      decide (u * 2 ^ m ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
        ((t * K : Nat) : Int)))).length ≤
      (u ^ 2 * (2 ^ m) ^ 2) * 2 ^ (t * m) := by
    have hcoeff : 20 * t * B ^ 2 ≤ u ^ 2 := by
      have ht : 20 * t * B ^ 2 = (240 * B ^ 2) * u := by dsimp only [t]; ring
      have h240 : 240 * B ^ 2 ≤ u := by dsimp only [u]; omega
      calc 20 * t * B ^ 2 = (240 * B ^ 2) * u := ht
        _ ≤ u * u := Nat.mul_le_mul_right u h240
        _ = u ^ 2 := (Nat.pow_two u).symm
    calc 20 * (u ^ 2 * (2 ^ m) ^ 2) * _
        = 20 * ((u * 2 ^ m) ^ 2 * _) := by rw [Nat.mul_pow]; ring
      _ ≤ 20 * (t * B ^ 2 * (2 ^ m) ^ (t + 2)) := Nat.mul_le_mul_left 20 htail
      _ = (20 * t * B ^ 2) * ((2 ^ m) ^ 2 * 2 ^ (t * m)) := by rw [hpow]; ring
      _ ≤ u ^ 2 * ((2 ^ m) ^ 2 * 2 ^ (t * m)) := Nat.mul_le_mul_right _ hcoeff
      _ = (u ^ 2 * (2 ^ m) ^ 2) * 2 ^ (t * m) := by ring
  have h20' : (20 * ((wordsOfLen (t * m)).filter fun w =>
      decide (u * 2 ^ m ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
        ((t * K : Nat) : Int)))).length) * (u ^ 2 * (2 ^ m) ^ 2) ≤
      2 ^ (t * m) * (u ^ 2 * (2 ^ m) ^ 2) := by
    linarith [h20]
  exact Nat.le_of_mul_le_mul_right h20' hdiv_pos

/-- `1/20`-tail bound showing at most `1/20` of `t`-block draws hit `≥ 5 * u` bad blocks when
`3 * |Bad| ≤ 2^m`, `600 ≤ u`, and `t = 12 * u`. -/
theorem chebyshev_blockCount_upper_20 (Bad : Word → Bool) (m u : Nat)
    (hu : 600 ≤ u) (hbad : 3 * ((wordsOfLen m).filter Bad).length ≤ 2 ^ m) :
    let t := 12 * u
    20 * ((wordsOfLen (t * m)).filter fun w => decide (5 * u ≤ blockCount Bad m t w)).length ≤
      2 ^ (t * m) := by
  intro t
  let f : Word → Nat := fun u => if Bad u then 1 else 0
  have hbd : ∀ w ∈ wordsOfLen m, f w ≤ 1 := fun w _ => by
    dsimp only [f]; split_ifs <;> omega
  have hK : ((wordsOfLen m).map f).sum = ((wordsOfLen m).filter Bad).length := by
    clear hbad
    induction wordsOfLen m with
    | nil => simp
    | cons a as ih =>
        cases ha : Bad a <;> simp [f, ha, ih, Nat.add_comm]
  have htail := chebyshev_bounded_block_tail f m t 1 (u * 2 ^ m) hbd
  dsimp only at htail
  rw [hK] at htail
  have hsub : ((wordsOfLen (t * m)).filter fun w => decide (5 * u ≤ blockCount Bad m t w)).length ≤
      ((wordsOfLen (t * m)).filter fun w =>
        decide (u * 2 ^ m ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
          ((t * ((wordsOfLen m).filter Bad).length : Nat) : Int)))).length := by
    have himp : ∀ w : Word, decide (5 * u ≤ blockCount Bad m t w) = true →
        decide (u * 2 ^ m ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
          ((t * ((wordsOfLen m).filter Bad).length : Nat) : Int))) = true := by
      intro w hw
      rw [decide_eq_true_eq] at hw ⊢
      rw [blockSum_bool_eq_blockCount]
      have hbad4 : t * ((wordsOfLen m).filter Bad).length ≤ 4 * u * 2 ^ m := by
        calc t * ((wordsOfLen m).filter Bad).length
            = 4 * u * (3 * ((wordsOfLen m).filter Bad).length) := by dsimp only [t]; ring
          _ ≤ 4 * u * 2 ^ m := Nat.mul_le_mul_left _ hbad
      have hdiff_nat : u * 2 ^ m + t * ((wordsOfLen m).filter Bad).length ≤
          blockCount Bad m t w * 2 ^ m := by
        have h1 : 5 * u * 2 ^ m ≤ blockCount Bad m t w * 2 ^ m := Nat.mul_le_mul_right _ hw
        calc u * 2 ^ m + t * ((wordsOfLen m).filter Bad).length
            ≤ u * 2 ^ m + 4 * u * 2 ^ m := Nat.add_le_add_left hbad4 _
          _ = 5 * u * 2 ^ m := by ring
          _ ≤ blockCount Bad m t w * 2 ^ m := h1
      have hdiff_int : ((u * 2 ^ m : Nat) : Int) ≤
          (blockCount Bad m t w : Int) * (2 ^ m : Int) -
            ((t * ((wordsOfLen m).filter Bad).length : Nat) : Int) := by
        have hI : ((u * 2 ^ m + t * ((wordsOfLen m).filter Bad).length : Nat) : Int) ≤
            ((blockCount Bad m t w * 2 ^ m : Nat) : Int) := Int.ofNat_le.mpr hdiff_nat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hI ⊢
        linarith
      exact Int.ofNat_le.mp (hdiff_int.trans Int.le_natAbs)
    exact ff_filter_len_le_of_imp (wordsOfLen (t * m)) fun w _ => himp w
  have h2m_pos : 0 < (2 ^ m) ^ 2 := Nat.pow_pos (Nat.two_pow_pos m)
  have hu_pos : 0 < u := by omega
  have hdiv_pos : 0 < u ^ 2 * (2 ^ m) ^ 2 := Nat.mul_pos (Nat.pow_pos hu_pos) h2m_pos
  have hpow : (2 ^ m) ^ (t + 2) = (2 ^ m) ^ 2 * 2 ^ (t * m) := by
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm m t, Nat.mul_comm]
  have h20 : (20 * ((wordsOfLen (t * m)).filter fun w =>
      decide (5 * u ≤ blockCount Bad m t w)).length) * (u ^ 2 * (2 ^ m) ^ 2) ≤
      2 ^ (t * m) * (u ^ 2 * (2 ^ m) ^ 2) := by
    calc (20 * ((wordsOfLen (t * m)).filter fun w =>
            decide (5 * u ≤ blockCount Bad m t w)).length) * (u ^ 2 * (2 ^ m) ^ 2)
        ≤ 20 * ((u * 2 ^ m) ^ 2 * ((wordsOfLen (t * m)).filter fun w =>
            decide (u * 2 ^ m ≤ Int.natAbs ((blockSum f m t w : Int) * (2 ^ m : Int) -
              ((t * ((wordsOfLen m).filter Bad).length : Nat) : Int)))).length) := by
            rw [Nat.mul_pow]
            calc 20 * ((wordsOfLen (t * m)).filter _).length * (u ^ 2 * (2 ^ m) ^ 2)
                = 20 * (u ^ 2 * (2 ^ m) ^ 2 * ((wordsOfLen (t * m)).filter _).length) := by ring
              _ ≤ 20 * (u ^ 2 * (2 ^ m) ^ 2 * ((wordsOfLen (t * m)).filter _).length) :=
                    Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left _ hsub)
      _ ≤ 20 * (t * 1 ^ 2 * (2 ^ m) ^ (t + 2)) := Nat.mul_le_mul_left 20 htail
      _ = (240 * u) * ((2 ^ m) ^ 2 * 2 ^ (t * m)) := by dsimp only [t]; rw [hpow]; ring
      _ ≤ (u * u) * ((2 ^ m) ^ 2 * 2 ^ (t * m)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right u (by omega))
      _ = 2 ^ (t * m) * (u ^ 2 * (2 ^ m) ^ 2) := by rw [← Nat.pow_two]; ring
  exact Nat.le_of_mul_le_mul_right h20 hdiv_pos

/-- Union-bound helper: two `≤ 1/20` bad-event counts yield `3 * |Bad₁ ∪ Bad₂| ≤ 2^N` and
`2 * 2^N ≤ 3 * |¬Bad₁ ∧ ¬Bad₂|`. -/
theorem ff_two_twentieths_to_third (N : Nat) (p₁ p₂ : Word → Bool)
    (hp₁ : 20 * ((wordsOfLen N).filter p₁).length ≤ 2 ^ N)
    (hp₂ : 20 * ((wordsOfLen N).filter p₂).length ≤ 2 ^ N) :
    3 * ((wordsOfLen N).filter fun w => p₁ w || p₂ w).length ≤ 2 ^ N ∧
    2 * 2 ^ N ≤ 3 * ((wordsOfLen N).filter fun w => !(p₁ w || p₂ w)).length := by
  have hdisj : ((wordsOfLen N).filter fun w => p₁ w || p₂ w).length ≤
      ((wordsOfLen N).filter p₁).length + ((wordsOfLen N).filter p₂).length := by
    clear hp₁ hp₂
    induction wordsOfLen N with
    | nil => simp
    | cons a as ih =>
        cases h1 : p₁ a <;> cases h2 : p₂ a <;> simp [h1, h2] <;> omega
  have hneg : ((wordsOfLen N).filter fun w => p₁ w || p₂ w).length +
      ((wordsOfLen N).filter fun w => !(p₁ w || p₂ w)).length = 2 ^ N := by
    rw [ff_filter_add_not (wordsOfLen N) (fun w => p₁ w || p₂ w), wordsOfLen_length]
  have h3 : 3 * ((wordsOfLen N).filter fun w => p₁ w || p₂ w).length ≤ 2 ^ N := by omega
  exact ⟨h3, by omega⟩

/-! ## Section 2: Constructive Feigenbaum–Fortnow AM Verifier and Correctness -/

-- `CorePolyTimeFn` closure for `List.range (bFn u).length |>.countP (P u)` via `core_boundedIndexFold`.
private theorem core_boundedCount_ff {bFn : Word → Word} {P : Word → Nat → Bool}
    (hb : CorePolyTimeFn bFn)
    (hP : CorePolyTimeFn (fun p => [P (fstWord p) (sndWord p).length])) :
    CorePolyTimeFn (fun u => List.replicate ((List.range (bFn u).length).countP (P u)) true) := by
  rcases hb with ⟨wb⟩
  have hb' : CorePolyTimeFn bFn := ⟨wb⟩
  let stepFn : Word → Word → Word → Word := fun u idxW st =>
    if P u idxW.length then true :: st else st
  have hbit : CorePolyTimeFn (fun p =>
      [P (fstWord p) (fstWord (sndWord p)).length]) :=
    (core_comp hP (core_pair core_fst (core_fst_of core_snd))).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hbit (core_consBit_of (core_snd_of core_snd) true)
      (core_snd_of core_snd)).of_eq fun _ => rfl
  let Inv : Word → Nat → Word → Prop := fun u k st =>
    k ≤ (bFn u).length ∧ st = List.replicate ((List.range k).countP (P u)) true
  have hfold := core_boundedIndexFold hb' (core_const []) hstep Inv wb.coeff wb.deg
    (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (fun u k st hk ⟨_, hst⟩ => by
      refine ⟨hk, ?_⟩
      dsimp only [stepFn]
      rw [hst, List.length_replicate, List.range_succ, List.countP_append,
        List.countP_cons, List.countP_nil, Nat.zero_add]
      cases P u k <;> simp [List.replicate_succ])
    (fun u k st ⟨hle, hst⟩ => by
      rw [hst, List.length_replicate]
      have hc : (List.range k).countP (P u) ≤ k := by
        simpa [List.length_range] using List.countP_le_length (p := P u) (l := List.range k)
      exact (hc.trans hle).trans (wb.toPolyWitness.len_le u))
  have hspec : ∀ u (n : Nat),
      (List.range n).foldl (fun st k => stepFn u (List.replicate k true) st) [] =
        List.replicate ((List.range n).countP (P u)) true := by
    intro u n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [stepFn]
        rw [List.length_replicate, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
        cases P u n <;> simp [List.replicate_succ]
  exact hfold.of_eq fun u => hspec u (bFn u).length

-- Unary inequality test `[decide ((f u).length ≤ (g u).length)]`.
private theorem core_lenLe_ff {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length ≤ (g u).length)]) :=
  (core_comp core_lenLe (core_pair hf hg)).of_eq fun _ => by
    simp only [fstWord_pairWord, sndWord_pairWord]

-- Unary equality test `[decide ((f u).length = (g u).length)]`.
private theorem core_lenEq_ff {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length = (g u).length)]) :=
  (core_andBit (core_lenLe_ff hf hg) (core_lenLe_ff hg hf)).of_eq fun u => by
    cases hle1 : decide ((f u).length ≤ (g u).length) <;>
      cases hle2 : decide ((g u).length ≤ (f u).length) <;>
      simp_all <;> omega

-- Head bit helper `[w.headD false]` in `CorePolyTimeFn`.
private theorem core_headBool_ff {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

-- Fixed-stride slot decoding in `CorePolyTimeFn`.
private theorem core_slotDecode_ff {WFn sFn iFn : Word → Word}
    (hW : CorePolyTimeFn WFn) (hs : CorePolyTimeFn sFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => slotDecode (WFn u) (sFn u).length (iFn u).length) :=
  (core_comp core_decodeVarWord
    (core_take (core_drop hW (core_unaryLenMul hi hs)) hs)).of_eq fun u => by
    simp only [slotDecode, List.length_replicate]

/-- Feigenbaum–Fortnow AM protocol verifier predicate on input `x`, unary query count `qW`,
unary expected-`YES` threshold `eW`, unary per-trial randomness length `rLenW`, unary `NP` witness
bound `bW`, packed coins `ρ`, and Merlin's packed message `w = pairWord ansVec witPack`. -/
def ffProtocolCheck (V_np queryAt evalFn : Word → Word) (cw kw : Nat)
    (x qW eW rLenW bW ρ w : Word) : Bool :=
  let q := qW.length
  let rLen := rLenW.length
  let B := bW.length
  let u := 300 * q ^ 2 + 300
  let t := 12 * u
  let ansVec := fstWord w
  let witPack := sndWord w
  decide (ansVec.length = t * q) &&
  ((List.range t).all fun j =>
    let rj := (ρ.drop (j * rLen)).take rLen
    (List.range q).all fun i =>
      let m := j * q + i
      let qij := queryAt (pairWord (pairWord x rj) (List.replicate i true))
      let wit := slotDecode witPack (B + 1) m
      if (ansVec.drop m).headD false then
        decide (wit.length ≤ cw * (qij.length + 1) ^ kw) &&
          decide (V_np (pairWord qij wit) = [true])
      else true) &&
  decide (7 * u ≤ (List.range t).countP fun j =>
    let rj := (ρ.drop (j * rLen)).take rLen
    let vecj := (ansVec.drop (j * q)).take q
    decide (evalFn (pairWord (pairWord x rj) vecj) = [false])) &&
  decide (eW.length ≤ (List.range (t * q)).countP (fun m => (ansVec.drop m).headD false) + u)

/-- Polynomial-time computability (`CorePolyTimeFn`) of `ffProtocolCheck` composed with any
polynomial-time parameter extractors `(xFn, qFn, eFn, rLenFn, bFn, ρFn, wFn)`. -/
theorem core_ffProtocolCheck {V_np queryAt evalFn : Word → Word} (cw kw : Nat)
    (hV : CorePolyTimeFn V_np) (hq : CorePolyTimeFn queryAt) (he : CorePolyTimeFn evalFn)
    {xFn qFn eFn rLenFn bFn ρFn wFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hqF : CorePolyTimeFn qFn) (heF : CorePolyTimeFn eFn)
    (hrF : CorePolyTimeFn rLenFn) (hbF : CorePolyTimeFn bFn)
    (hρ : CorePolyTimeFn ρFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun z => [ffProtocolCheck V_np queryAt evalFn cw kw
      (xFn z) (qFn z) (eFn z) (rLenFn z) (bFn z) (ρFn z) (wFn z)]) := by
  let uFn : Word → Word := fun z =>
    List.replicate (300 * (qFn z).length ^ 2 + 300) true
  have huFn : CorePolyTimeFn uFn :=
    (core_append (core_unaryLenMul (core_const (List.replicate 300 true))
      (core_unaryLenMul hqF hqF)) (core_const (List.replicate 300 true))).of_eq fun z => by
      dsimp only [uFn]
      rw [← List.replicate_add, List.length_replicate, List.length_replicate, ← Nat.pow_two]
  let tFn : Word → Word := fun z => List.replicate (12 * (uFn z).length) true
  have htFn : CorePolyTimeFn tFn :=
    (core_unaryLenMul (core_const (List.replicate 12 true)) huFn).of_eq fun z => by
      simp [tFn]
  let tqFn : Word → Word := fun z => List.replicate ((tFn z).length * (qFn z).length) true
  have htqFn : CorePolyTimeFn tqFn := core_unaryLenMul htFn hqF
  let ansFn : Word → Word := fun z => fstWord (wFn z)
  let witPackFn : Word → Word := fun z => sndWord (wFn z)
  have hansFn : CorePolyTimeFn ansFn := core_fst_of hw
  have hwitPackFn : CorePolyTimeFn witPackFn := core_snd_of hw
  let c1Fn : Word → Bool := fun z => decide ((ansFn z).length = (tqFn z).length)
  have hc1 : CorePolyTimeFn (fun z => [c1Fn z]) := core_lenEq_ff hansFn htqFn
  let innerCheck : Word → Nat → Bool := fun p i =>
    let z := fstWord p
    let jW := sndWord p
    let rj := ((ρFn z).drop (jW.length * (rLenFn z).length)).take (rLenFn z).length
    let m := jW.length * (qFn z).length + i
    let qij := queryAt (pairWord (pairWord (xFn z) rj) (List.replicate i true))
    let wit := slotDecode (witPackFn z) ((bFn z).length + 1) m
    if ((ansFn z).drop m).headD false then
      decide (wit.length ≤ cw * (qij.length + 1) ^ kw) && decide (V_np (pairWord qij wit) = [true])
    else true
  have hInner : CorePolyTimeFn (fun p2 => [innerCheck (fstWord p2) (sndWord p2).length]) := by
    let zF : Word → Word := fun p2 => fstWord (fstWord p2)
    let jF : Word → Word := fun p2 => sndWord (fstWord p2)
    let iF : Word → Word := fun p2 => List.replicate (sndWord p2).length true
    have hzF : CorePolyTimeFn zF := core_fst_of core_fst
    have hjF : CorePolyTimeFn jF := core_snd_of core_fst
    have hiF : CorePolyTimeFn iF := core_unaryId core_snd
    have hrj : CorePolyTimeFn (fun p2 =>
        ((ρFn (zF p2)).drop ((jF p2).length * (rLenFn (zF p2)).length)).take
          (rLenFn (zF p2)).length) :=
      (core_take (core_drop (core_comp hρ hzF)
        (core_unaryLenMul hjF (core_comp hrF hzF))) (core_comp hrF hzF)).of_eq fun _ => by
        simp only [List.length_replicate]
    have hmF : CorePolyTimeFn (fun p2 =>
        List.replicate ((jF p2).length * (qFn (zF p2)).length + (iF p2).length) true) :=
      (core_append (core_unaryLenMul hjF (core_comp hqF hzF)) hiF).of_eq fun _ => by
        dsimp only [iF]
        rw [List.length_replicate, ← List.replicate_add]
    have hqij : CorePolyTimeFn (fun p2 =>
        queryAt (pairWord (pairWord (xFn (zF p2)) (((ρFn (zF p2)).drop
          ((jF p2).length * (rLenFn (zF p2)).length)).take (rLenFn (zF p2)).length))
          (iF p2))) :=
      core_comp hq (core_pair (core_pair (core_comp hx hzF) hrj) hiF)
    have hwit : CorePolyTimeFn (fun p2 =>
        slotDecode (witPackFn (zF p2)) ((bFn (zF p2)).length + 1)
          ((jF p2).length * (qFn (zF p2)).length + (iF p2).length)) :=
      (core_slotDecode_ff (core_comp hwitPackFn hzF)
        (core_consBit_of (core_comp hbF hzF) true) hmF).of_eq fun _ => by
        simp only [List.length_cons, List.length_replicate]
    have hcond : CorePolyTimeFn (fun p2 =>
        [((ansFn (zF p2)).drop
          ((jF p2).length * (qFn (zF p2)).length + (iF p2).length)).headD false]) :=
      (core_headBool_ff (core_drop (core_comp hansFn hzF) hmF)).of_eq fun _ => by
        simp only [List.length_replicate]
    have hlenB : CorePolyTimeFn (fun p2 =>
        [decide ((slotDecode (witPackFn (zF p2)) ((bFn (zF p2)).length + 1)
          ((jF p2).length * (qFn (zF p2)).length + (iF p2).length)).length ≤
          cw * ((queryAt (pairWord (pairWord (xFn (zF p2)) (((ρFn (zF p2)).drop
            ((jF p2).length * (rLenFn (zF p2)).length)).take (rLenFn (zF p2)).length))
            (iF p2))).length + 1) ^ kw)]) :=
      (core_lenLe_ff hwit (core_polyUnary cw kw hqij)).of_eq fun _ => by
        simp only [List.length_replicate]
    have hVchk : CorePolyTimeFn (fun p2 =>
        [decide (V_np (pairWord (queryAt (pairWord (pairWord (xFn (zF p2)) (((ρFn (zF p2)).drop
          ((jF p2).length * (rLenFn (zF p2)).length)).take (rLenFn (zF p2)).length))
          (iF p2))) (slotDecode (witPackFn (zF p2)) ((bFn (zF p2)).length + 1)
          ((jF p2).length * (qFn (zF p2)).length + (iF p2).length))) = [true])]) :=
      (core_eqBit (core_comp hV (core_pair hqij hwit)) (core_const [true])).of_eq fun p2 => by
        simp
    exact (core_iteBool hcond (core_andBit hlenB hVchk) (core_const [true])).of_eq fun p2 => by
      dsimp only [innerCheck, zF, jF, iF]
      simp only [List.length_replicate]
      split_ifs <;> rfl
  have hInnerBound : CorePolyTimeFn (fun p =>
      [(List.range (qFn (fstWord p)).length).all fun i => innerCheck p i]) :=
    core_boundedAll (core_comp hqF core_fst) hInner
  let outerStep : Word → Nat → Bool := fun z j =>
    (List.range (qFn z).length).all fun i => innerCheck (pairWord z (List.replicate j true)) i
  have hOuterStep : CorePolyTimeFn (fun p => [outerStep (fstWord p) (sndWord p).length]) :=
    (core_comp hInnerBound (core_pair core_fst (core_unaryId core_snd))).of_eq fun p => by
      dsimp only [outerStep]
      simp only [fstWord_pairWord]
  let c2Fn : Word → Bool := fun z => (List.range (tFn z).length).all (outerStep z)
  have hc2 : CorePolyTimeFn (fun z => [c2Fn z]) := core_boundedAll htFn hOuterStep
  let evalFalseAt : Word → Nat → Bool := fun z j =>
    let rj := ((ρFn z).drop (j * (rLenFn z).length)).take (rLenFn z).length
    let vecj := ((ansFn z).drop (j * (qFn z).length)).take (qFn z).length
    decide (evalFn (pairWord (pairWord (xFn z) rj) vecj) = [false])
  have hEvalFalse : CorePolyTimeFn (fun p => [evalFalseAt (fstWord p) (sndWord p).length]) := by
    have hrj : CorePolyTimeFn (fun p =>
        ((ρFn (fstWord p)).drop ((sndWord p).length * (rLenFn (fstWord p)).length)).take
          (rLenFn (fstWord p)).length) :=
      (core_take (core_drop (core_comp hρ core_fst)
        (core_unaryLenMul core_snd (core_comp hrF core_fst)))
        (core_comp hrF core_fst)).of_eq fun _ => by simp only [List.length_replicate]
    have hvecj : CorePolyTimeFn (fun p =>
        ((ansFn (fstWord p)).drop ((sndWord p).length * (qFn (fstWord p)).length)).take
          (qFn (fstWord p)).length) :=
      (core_take (core_drop (core_comp hansFn core_fst)
        (core_unaryLenMul core_snd (core_comp hqF core_fst)))
        (core_comp hqF core_fst)).of_eq fun _ => by simp only [List.length_replicate]
    exact (core_eqBit (core_comp he (core_pair (core_pair (core_comp hx core_fst) hrj) hvecj))
      (core_const [false])).of_eq fun _ => by simp [evalFalseAt]
  let c3Fn : Word → Bool := fun z =>
    decide (7 * (uFn z).length ≤ (List.range (tFn z).length).countP (evalFalseAt z))
  have hc3 : CorePolyTimeFn (fun z => [c3Fn z]) :=
    (core_lenLe_ff (core_unaryLenMul (core_const (List.replicate 7 true)) huFn)
      (core_boundedCount_ff htFn hEvalFalse)).of_eq fun z => by
      simp only [c3Fn, List.length_replicate]
  let ansBitAt : Word → Nat → Bool := fun z m => ((ansFn z).drop m).headD false
  have hAnsBit : CorePolyTimeFn (fun p => [ansBitAt (fstWord p) (sndWord p).length]) :=
    (core_headBool_ff (core_drop (core_comp hansFn core_fst) core_snd)).of_eq fun _ => rfl
  let c4Fn : Word → Bool := fun z =>
    decide ((eFn z).length ≤ (List.range (tqFn z).length).countP (ansBitAt z) + (uFn z).length)
  have hc4 : CorePolyTimeFn (fun z => [c4Fn z]) :=
    (core_lenLe_ff heF (core_append (core_boundedCount_ff htqFn hAnsBit) huFn)).of_eq fun z => by
      simp only [c4Fn, List.length_append, List.length_replicate]
  exact (core_andBit (core_andBit hc1 hc2) (core_andBit hc3 hc4)).of_eq fun z => by
    dsimp only [ffProtocolCheck, c1Fn, c2Fn, c3Fn, c4Fn, outerStep, innerCheck, evalFalseAt,
      ansBitAt, ansFn, witPackFn, uFn, tFn, tqFn]
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, Bool.and_assoc]

-- Private fixed-stride flatMap extraction helpers matching `SecondOrderPHDefinability`.
private theorem ff_flatMap_drop_take (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      ∀ (j : Nat) (hj : j < ws.length),
        ((ws.flatMap id).drop (j * stride)).take stride = ws[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | w :: rest, hlen, 0, _ => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, id, List.getElem_cons_zero]
      rw [← hw, List.take_left]
  | w :: rest, hlen, j + 1, hj => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.getElem_cons_succ]
      rw [show (j + 1) * stride = stride + j * stride by rw [Nat.succ_mul, Nat.add_comm],
        ← List.drop_drop, ← hw, List.drop_left, hw]
      exact ff_flatMap_drop_take stride rest
        (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) j (Nat.lt_of_succ_lt_succ hj)

private theorem ff_flatMap_length (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      (ws.flatMap id).length = ws.length * stride
  | [], _ => by simp
  | w :: rest, hlen => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.length_append, List.length_cons, hw, Nat.succ_mul,
        Nat.add_comm]
      rw [ff_flatMap_length stride rest (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]

private theorem ff_skolemizeBoundedExists (b B : Nat) (P : Nat → Word → Bool)
    (h : ∀ m < b, ∃ w : Word, w.length ≤ B ∧ P m w = true) :
    ∃ W : Word, W.length = b * (B + 1) ∧
      ∀ m < b, (slotDecode W (B + 1) m).length ≤ B ∧ P m (slotDecode W (B + 1) m) = true := by
  let pick : Nat → Word := fun m =>
    let cands := (List.range (B + 1)).flatMap fun len => allWordsOfLen len
    (cands.find? fun w => P m w).getD []
  have hpick : ∀ m < b, (pick m).length ≤ B ∧ P m (pick m) = true := by
    intro m hm
    obtain ⟨w₀, hw₀, hP₀⟩ := h m hm
    let cands := (List.range (B + 1)).flatMap fun len => allWordsOfLen len
    have hmem : w₀ ∈ cands := List.mem_flatMap.mpr
      ⟨w₀.length, List.mem_range.mpr (by omega), (mem_allWordsOfLen_iff w₀.length w₀).mpr rfl⟩
    cases hf : cands.find? (fun w => P m w) with
    | none =>
        have hfalse := List.find?_eq_none.mp hf w₀ hmem
        exact absurd hP₀ hfalse
    | some w =>
        have hPw := List.find?_some hf
        have hmw := List.mem_of_find?_eq_some hf
        rcases List.mem_flatMap.mp hmw with ⟨len, hlen, hwl⟩
        have hle : w.length ≤ B := by
          have hl := (mem_allWordsOfLen_iff len w).mp hwl
          have hr := List.mem_range.mp hlen
          omega
        exact ⟨by simpa only [pick, cands, hf, Option.getD_some] using hle,
          by simpa only [pick, cands, hf, Option.getD_some] using hPw⟩
  let slots : List Word := (List.range b).map fun m => encodeVarWord (pick m) (B + 1)
  have hslots_len : ∀ s ∈ slots, s.length = B + 1 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
    exact encodeVarWord_length (pick m) (Nat.lt_succ_of_le (hpick m (List.mem_range.mp hm)).1)
  refine ⟨slots.flatMap id, ?_, fun m hm => ?_⟩
  · rw [ff_flatMap_length (B + 1) slots hslots_len, List.length_map, List.length_range]
  · have hdt := ff_flatMap_drop_take (B + 1) slots hslots_len m (by simp [slots, hm])
    dsimp only [slotDecode]
    rw [hdt]
    simp only [slots, List.getElem_map, List.getElem_range]
    rw [decodeVarWord_encodeVarWord (pick m) (Nat.lt_succ_of_le (hpick m hm).1)]
    exact hpick m hm

-- Polynomial length bound for all queries and `NP` witnesses generated by an RSR on input `x`.
private theorem ff_query_witness_poly_bound
    (queryAt : Word → Word) (cQ kQ cR kR cw kw : Nat)
    (hq : BMPolyTimeFn queryAt) :
    ∃ cB kB : Nat, ∀ (x r : Word) (i : Nat),
      r.length = cR * (x.length + 1) ^ kR →
      i < cQ * (x.length + 1) ^ kQ →
      let qij := queryAt (pairWord (pairWord x r) (List.replicate i true))
      cw * (qij.length + 1) ^ kw ≤ cB * (x.length + 1) ^ kB := by
  rcases (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq with ⟨wq⟩
  let kIn := max (max 1 kR) kQ
  let cIn := 4 + 2 * cR + cQ + 4
  let cQbd := wq.coeff * (cIn + 1) ^ wq.deg + 1
  let kQbd := wq.deg * kIn
  refine ⟨cw * cQbd ^ kw + 1, kw * kQbd, fun x r i hr hi => ?_⟩
  dsimp only
  let qij := queryAt (pairWord (pairWord x r) (List.replicate i true))
  have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hx_le : x.length ≤ (x.length + 1) ^ kIn :=
    (Nat.le_succ _).trans ((Nat.pow_one _).symm.le.trans
      (Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hr_le : r.length ≤ cR * (x.length + 1) ^ kIn :=
    hr.symm ▸ Nat.mul_le_mul_left cR
      (Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hi_le : i ≤ cQ * (x.length + 1) ^ kIn :=
    (Nat.le_of_lt hi).trans (Nat.mul_le_mul_left cQ
      (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
  have h1_le : 1 ≤ (x.length + 1) ^ kIn := Nat.one_le_pow _ _ hn1
  have hArg : (pairWord (pairWord x r) (List.replicate i true)).length + 1 ≤
      (cIn + 1) * (x.length + 1) ^ kIn := by
    rw [pairWord_length, pairWord_length, List.length_replicate]
    dsimp only [cIn]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have hq_len : qij.length + 1 ≤ cQbd * (x.length + 1) ^ kQbd := by
    have hw := wq.toPolyWitness.len_le (pairWord (pairWord x r) (List.replicate i true))
    have hpow := Nat.pow_le_pow_left hArg wq.deg
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kIn wq.deg] at hpow
    have h1q : 1 ≤ (x.length + 1) ^ kQbd := Nat.one_le_pow _ _ hn1
    calc qij.length + 1
        ≤ wq.coeff * ((pairWord (pairWord x r) (List.replicate i true)).length + 1) ^ wq.deg + 1 := by
            dsimp only [qij]; omega
      _ ≤ wq.coeff * ((cIn + 1) ^ wq.deg * (x.length + 1) ^ kQbd) + 1 := by gcongr
      _ ≤ wq.coeff * (cIn + 1) ^ wq.deg * (x.length + 1) ^ kQbd +
            1 * (x.length + 1) ^ kQbd := by
            rw [Nat.mul_assoc]; exact Nat.add_le_add_left (by omega) _
      _ = cQbd * (x.length + 1) ^ kQbd := by dsimp only [cQbd]; ring
  have hqpow := Nat.pow_le_pow_left hq_len kw
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kQbd kw] at hqpow
  calc cw * (qij.length + 1) ^ kw
      ≤ cw * (cQbd ^ kw * (x.length + 1) ^ (kw * kQbd)) := Nat.mul_le_mul_left cw hqpow
    _ = cw * cQbd ^ kw * (x.length + 1) ^ (kw * kQbd) := by ring
    _ ≤ (cw * cQbd ^ kw + 1) * (x.length + 1) ^ (kw * kQbd) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)

-- Indexing `(xs.drop k).headD false` equals `xs[k]` when `k < xs.length`.
private theorem ff_drop_headD_eq_getElem (xs : Word) {k : Nat} (hk : k < xs.length) :
    (xs.drop k).headD false = xs[k] := by
  have hcons : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hcons, List.headD_cons]

-- Sum of `countP` over `t * q` consecutive indices splits into `t` blocks of length `q`.
private theorem ff_countP_range_mul (p : Nat → Bool) (t q : Nat) :
    (List.range (t * q)).countP p =
      ((List.range t).map fun j => (List.range q).countP fun i => p (j * q + i)).sum := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.succ_mul, List.range_add, List.countP_append, ih, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, List.countP_map]
      rfl

-- `blockSum` equals explicit slice sum across `j < t`.
private theorem ff_blockSum_eq_range_sum (f : Word → Nat) (m : Nat) :
    ∀ (t : Nat) (w : Word),
      blockSum f m t w = ((List.range t).map fun j => f ((w.drop (j * m)).take m)).sum
  | 0, _ => rfl
  | t + 1, w => by
      rw [blockSum, ff_blockSum_eq_range_sum f m t (w.drop m), List.range_succ_eq_map,
        List.map_cons, List.sum_cons, Nat.zero_mul, List.drop_zero]
      congr 1
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_def, List.drop_drop]
      rw [show (j + 1) * m = m + j * m by ring]

-- `blockCount` equals explicit slice count across `j < t`.
private theorem ff_blockCount_eq_range_countP (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (w : Word),
      blockCount P m t w = (List.range t).countP fun j => P ((w.drop (j * m)).take m)
  | 0, _ => rfl
  | t + 1, w => by
      rw [blockCount, ff_blockCount_eq_range_countP P m t (w.drop m), List.range_succ_eq_map,
        List.countP_cons, List.countP_map, Nat.zero_mul, List.drop_zero, Nat.add_comm]
      congr 1
      refine List.countP_congr fun j _ => ?_
      simp only [Function.comp_def, List.drop_drop]
      rw [show (j + 1) * m = m + j * m by ring]

-- Monotonicity and strict gap for `countP` on `List.range q`.
private theorem ff_countP_mono_strict (q : Nat) (p₁ p₂ : Nat → Bool)
    (himp : ∀ i < q, p₁ i = true → p₂ i = true) :
    (List.range q).countP p₁ ≤ (List.range q).countP p₂ ∧
      ((∃ i₀ < q, p₁ i₀ = false ∧ p₂ i₀ = true) →
        (List.range q).countP p₁ + 1 ≤ (List.range q).countP p₂) := by
  induction q with
  | zero =>
      refine ⟨le_rfl, ?_⟩
      rintro ⟨i₀, hi₀, _⟩
      exact absurd hi₀ (Nat.not_lt_zero _)
  | succ q ih =>
      have himpq : ∀ i < q, p₁ i = true → p₂ i = true := fun i hi => himp i (Nat.lt_succ_of_lt hi)
      obtain ⟨hle, hst⟩ := ih himpq
      rw [List.range_succ, List.countP_append, List.countP_append, List.countP_cons,
        List.countP_cons, List.countP_nil, List.countP_nil]
      have htop : (if p₁ q then 1 else 0) ≤ if p₂ q then 1 else 0 := by
        cases h1 : p₁ q
        · simp
        · simp [himp q (Nat.lt_succ_self q) h1]
      constructor
      · simp only [Nat.zero_add]; omega
      · rintro ⟨i₀, hi₀, hf, ht⟩
        by_cases hiq : i₀ < q
        · have hs := hst ⟨i₀, hiq, hf, ht⟩
          simp only [Nat.zero_add]; omega
        · have heq : i₀ = q := by omega
          subst heq
          simp only [Nat.zero_add, hf, ht, Bool.false_eq_true, ↓reduceIte]
          omega

-- Slicing `(ρ.take (t * rLen)).drop (j * rLen) |>.take rLen` matches `(ρ.drop (j * rLen)).take rLen`.
private theorem ff_take_drop_take_prefix (ρ : Word) {j t rLen : Nat} (hj : j < t) :
    (((ρ.take (t * rLen)).drop (j * rLen)).take rLen) = (ρ.drop (j * rLen)).take rLen := by
  rw [List.drop_take, List.take_take]
  have hmin : min rLen (t * rLen - j * rLen) = rLen := by
    have hmul : j * rLen + rLen ≤ t * rLen := by
      calc j * rLen + rLen = (j + 1) * rLen := by ring
        _ ≤ t * rLen := Nat.mul_le_mul_right rLen hj
    exact Nat.min_eq_left (by omega)
  rw [hmin]

-- Congruence for `List.all` under elementwise equality on `xs`.
private theorem ff_all_congr {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ a ∈ xs, p a = q a) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

-- Union bound for `List.countP` (`xs.countP q ≤ xs.countP p + xs.countP (fun a => !p a && q a)`).
private theorem ff_countP_le_add_not_and {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP q ≤ xs.countP p + xs.countP (fun a => !p a && q a) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.countP_cons]
      cases p a <;> cases q a <;> simp <;> omega

section ClassicalProtocol

open Classical

/-- **Unified Soundness & Completeness of the Feigenbaum–Fortnow AM Protocol
(`ffProtocol_soundness_completeness`):**
For any `L ∈ InNP` (`V_np`, `(cw, kw)`), `IsNonAdaptiveRSR` data `(queryAt, evalFn, k, ...)` on
input `x`, query-count word `qW` of length `q = k |x|`, unary bound `bW` of length `B` dominating
all `NP` witnesses for queries of `x`, any threshold `eW` within `±1` of `t * M_{|x|} / 2^{rLen}`,
and any Arthur coin length `rLenAM ≥ t * rLen`:
1. If `(!L x) = true` (`L x = false`), then at least `2/3` of `ρ ∈ wordsOfLen rLenAM` possess a witness
   `w` of length `≤ 2 * (t * q) + t * q * (B + 1) + 1` accepted by `ffProtocolCheck`.
2. If `(!L x) = false` (`L x = true`), then at most `1/3` of `ρ ∈ wordsOfLen rLenAM` possess any `w`
   accepted by `ffProtocolCheck`. -/
theorem ffProtocol_soundness_completeness
    {L : Word → Bool} {k : Nat → Nat}
    {V_np queryAt evalFn : Word → Word} {cw kw cQ kQ cR kR : Nat}
    (hV_spec : ∀ z : Word, L z = true ↔
      ∃ w : Word, w.length ≤ cw * (z.length + 1) ^ kw ∧ V_np (pairWord z w) = [true])
    (hk : ∀ n : Nat, 1 ≤ k n ∧ k n ≤ cQ * (n + 1) ^ kQ)
    (hcorr : ∀ x : Word,
      let rLen := cR * (x.length + 1) ^ kR
      2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
        decide (evalFn (pairWord (pairWord x r)
          (rsrOracleVec queryAt L x r (k x.length))) = [L x])).length)
    (x qW eW rLenW bW : Word) (rLenAM : Nat)
    (hqW : qW.length = k x.length)
    (hrLenW : rLenW.length = cR * (x.length + 1) ^ kR)
    (hB : ∀ r : Word, r.length = rLenW.length → ∀ i < qW.length,
      let qij := queryAt (pairWord (pairWord x r) (List.replicate i true))
      cw * (qij.length + 1) ^ kw ≤ bW.length)
    (heW :
      let q := qW.length
      let rLen := rLenW.length
      let u := 300 * q ^ 2 + 300
      let t := 12 * u
      let K := rsrYesCount queryAt L x rLen q
      eW.length * 2 ^ rLen ≤ t * K + 2 ^ rLen ∧ t * K ≤ (eW.length + 1) * 2 ^ rLen)
    (hAM_ge :
      let q := qW.length
      let rLen := rLenW.length
      let u := 300 * q ^ 2 + 300
      let t := 12 * u
      t * rLen ≤ rLenAM) :
    let q := qW.length
    let B := bW.length
    let u := 300 * q ^ 2 + 300
    let t := 12 * u
    let mw := 2 * (t * q) + t * q * (B + 1) + 1
    ((!L x) = true →
      2 * 2 ^ rLenAM ≤ 3 * ((wordsOfLen rLenAM).filter fun ρ =>
        decide (∃ w : Word, w.length ≤ mw ∧
          ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ w = true)).length) ∧
    ((!L x) = false →
      3 * ((wordsOfLen rLenAM).filter fun ρ =>
        decide (∃ w : Word,
          ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ w = true)).length ≤
        2 ^ rLenAM) := by
  intro q B u t mw
  dsimp only at hB heW hAM_ge
  set rLen := rLenW.length
  set e := eW.length
  set K := rsrYesCount queryAt L x rLen q
  have hq_pos : 0 < q := by have := (hk x.length).1; omega
  have hu_ge : 600 ≤ u := by dsimp only [u]; nlinarith
  let yesTrial : Word → Nat := fun r =>
    ((List.range q).filter fun i => L (queryAt (pairWord (pairWord x r) (List.replicate i true)))).length
  have hyes_bd : ∀ r ∈ wordsOfLen rLen, yesTrial r ≤ q := by
    intro r _
    calc yesTrial r ≤ (List.range q).length := List.length_filter_le _ _
      _ = q := List.length_range
  have hyes_sum : ((wordsOfLen rLen).map yesTrial).sum = K := by
    dsimp only [K, rsrYesCount, yesTrial]
  let Bad : Word → Bool := fun r =>
    !(decide (evalFn (pairWord (pairWord x r) (rsrOracleVec queryAt L x r q)) = [L x]))
  have hBad_frac : 3 * ((wordsOfLen rLen).filter Bad).length ≤ 2 ^ rLen := by
    have hc := hcorr x
    dsimp only at hc
    have hp := ff_filter_add_not (wordsOfLen rLen) fun r => !Bad r
    have hbe : (wordsOfLen rLen).filter (fun r => !(!Bad r)) = (wordsOfLen rLen).filter Bad :=
      List.filter_congr fun r _ => Bool.not_not (Bad r)
    have hgood_eq : (wordsOfLen rLen).filter (fun r => !Bad r) =
        (wordsOfLen rLen).filter fun r =>
          decide (evalFn (pairWord (pairWord x r)
            (rsrOracleVec queryAt L x r (k x.length))) = [L x]) :=
      List.filter_congr fun r _ => by
        dsimp only [Bad]
        rw [Bool.not_not, ← hqW]
    rw [wordsOfLen_length, hbe, hgood_eq, hrLenW] at hp
    rw [hrLenW]
    clear * - hc hp
    omega
  let pBad : Word → Bool := fun ρ₀ => decide (5 * u ≤ blockCount Bad rLen t ρ₀)
  let pDev : Word → Bool := fun ρ₀ =>
    decide (u * 2 ^ rLen ≤ Int.natAbs ((blockSum yesTrial rLen t ρ₀ : Int) * (2 ^ rLen : Int) -
      ((t * K : Nat) : Int)))
  have hpBad_20 : 20 * ((wordsOfLen (t * rLen)).filter pBad).length ≤ 2 ^ (t * rLen) :=
    chebyshev_blockCount_upper_20 Bad rLen u hu_ge hBad_frac
  have hpDev_20 : 20 * ((wordsOfLen (t * rLen)).filter pDev).length ≤ 2 ^ (t * rLen) := by
    have h20 := chebyshev_blockSum_deviate_20 yesTrial rLen q hyes_bd
    dsimp only at h20
    rwa [hyes_sum] at h20
  obtain ⟨hUnionBad, hUnionGood⟩ :=
    ff_two_twentieths_to_third (t * rLen) pBad pDev hpBad_20 hpDev_20
  have hdev_bounds : ∀ ρ₀ : Word, pDev ρ₀ = false →
      e ≤ blockSum yesTrial rLen t ρ₀ + u ∧ blockSum yesTrial rLen t ρ₀ ≤ e + u := by
    intro ρ₀ hp0
    set S := blockSum yesTrial rLen t ρ₀
    have hlt : Int.natAbs ((S : Int) * (2 ^ rLen : Int) - ((t * K : Nat) : Int)) < u * 2 ^ rLen := by
      by_contra hge
      have ht : pDev ρ₀ = true := decide_eq_true (Nat.le_of_not_lt hge)
      rw [ht] at hp0
      cases hp0
    have he1 : e * 2 ^ rLen ≤ t * K + 2 ^ rLen := heW.1
    have he2 : t * K ≤ (e + 1) * 2 ^ rLen := heW.2
    constructor
    · by_contra hbad1
      have hle1 : S + u + 1 ≤ e := Nat.lt_of_not_ge hbad1
      have hmul1 : (S + u + 1) * 2 ^ rLen ≤ e * 2 ^ rLen := Nat.mul_le_mul_right _ hle1
      have hNatPlus : S * 2 ^ rLen + u * 2 ^ rLen + 2 ^ rLen ≤ t * K + 2 ^ rLen := by
        calc S * 2 ^ rLen + u * 2 ^ rLen + 2 ^ rLen
            = (S + u + 1) * 2 ^ rLen := by ring
          _ ≤ e * 2 ^ rLen := hmul1
          _ ≤ t * K + 2 ^ rLen := he1
      have hNat : S * 2 ^ rLen + u * 2 ^ rLen ≤ t * K := Nat.add_le_add_iff_right.mp hNatPlus
      have hInt : ((u * 2 ^ rLen : Nat) : Int) ≤
          ((t * K : Nat) : Int) - (S : Int) * (2 ^ rLen : Int) := by
        have hI : ((S * 2 ^ rLen + u * 2 ^ rLen : Nat) : Int) ≤ ((t * K : Nat) : Int) :=
          Int.ofNat_le.mpr hNat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hI ⊢
        linarith
      have hsymm : Int.natAbs ((S : Int) * (2 ^ rLen : Int) - ((t * K : Nat) : Int)) =
          Int.natAbs (((t * K : Nat) : Int) - (S : Int) * (2 ^ rLen : Int)) := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have habs : ((u * 2 ^ rLen : Nat) : Int) ≤
          (Int.natAbs ((S : Int) * (2 ^ rLen : Int) - ((t * K : Nat) : Int)) : Int) := by
        rw [hsymm]
        exact hInt.trans Int.le_natAbs
      exact absurd (Int.ofNat_le.mp habs) (Nat.not_le_of_lt hlt)
    · by_contra hbad2
      have hle2 : e + u + 1 ≤ S := Nat.lt_of_not_ge hbad2
      have hmul2 : (e + u + 1) * 2 ^ rLen ≤ S * 2 ^ rLen := Nat.mul_le_mul_right _ hle2
      have hNat : t * K + u * 2 ^ rLen ≤ S * 2 ^ rLen := by
        calc t * K + u * 2 ^ rLen
            ≤ (e + 1) * 2 ^ rLen + u * 2 ^ rLen := Nat.add_le_add_right he2 _
          _ = (e + u + 1) * 2 ^ rLen := by ring
          _ ≤ S * 2 ^ rLen := hmul2
      have hInt : ((u * 2 ^ rLen : Nat) : Int) ≤
          (S : Int) * (2 ^ rLen : Int) - ((t * K : Nat) : Int) := by
        have hI : ((t * K + u * 2 ^ rLen : Nat) : Int) ≤ ((S * 2 ^ rLen : Nat) : Int) :=
          Int.ofNat_le.mpr hNat
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hI ⊢
        linarith
      have habs : ((u * 2 ^ rLen : Nat) : Int) ≤
          (Int.natAbs ((S : Int) * (2 ^ rLen : Int) - ((t * K : Nat) : Int)) : Int) :=
        hInt.trans Int.le_natAbs
      exact absurd (Int.ofNat_le.mp habs) (Nat.not_le_of_lt hlt)
  have hprefix_inv : ∀ ρ w : Word,
      ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ w =
        ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW (ρ.take (t * rLen)) w := by
    intro ρ w
    unfold ffProtocolCheck
    dsimp only
    have hL1 : ((List.range t).all fun j =>
        (List.range q).all fun i =>
          let m := j * q + i
          let qij := queryAt (pairWord (pairWord x ((ρ.drop (j * rLen)).take rLen))
            (List.replicate i true))
          let wit := slotDecode (sndWord w) (B + 1) m
          if ((fstWord w).drop m).headD false then
            decide (wit.length ≤ cw * (qij.length + 1) ^ kw) &&
              decide (V_np (pairWord qij wit) = [true])
          else true) =
        ((List.range t).all fun j =>
          (List.range q).all fun i =>
            let m := j * q + i
            let qij := queryAt (pairWord (pairWord x
              (((ρ.take (t * rLen)).drop (j * rLen)).take rLen)) (List.replicate i true))
            let wit := slotDecode (sndWord w) (B + 1) m
            if ((fstWord w).drop m).headD false then
              decide (wit.length ≤ cw * (qij.length + 1) ^ kw) &&
                decide (V_np (pairWord qij wit) = [true])
            else true) := by
      refine ff_all_congr (List.range t) fun j hj => ?_
      have hslice := ff_take_drop_take_prefix ρ (List.mem_range.mp hj) (rLen := rLen)
      dsimp only [rLen] at hslice
      rw [hslice]
    have hL2 : ((List.range t).countP fun j =>
        decide (evalFn (pairWord (pairWord x ((ρ.drop (j * rLen)).take rLen))
          ((fstWord w).drop (j * q) |>.take q)) = [false])) =
        ((List.range t).countP fun j =>
          decide (evalFn (pairWord (pairWord x (((ρ.take (t * rLen)).drop (j * rLen)).take rLen))
            ((fstWord w).drop (j * q) |>.take q)) = [false])) := by
      refine List.countP_congr fun j hj => ?_
      have hslice := ff_take_drop_take_prefix ρ (List.mem_range.mp hj) (rLen := rLen)
      dsimp only [rLen] at hslice
      rw [hslice]
    simp only [rLen] at hL1 hL2 ⊢
    rw [hL1, hL2]
  have hfilter_lift : ∀ P : Word → Bool,
      ((wordsOfLen rLenAM).filter fun ρ => P (ρ.take (t * rLen))).length =
        2 ^ (rLenAM - t * rLen) * ((wordsOfLen (t * rLen)).filter P).length := by
    intro P
    have hsplit : rLenAM = t * rLen + (rLenAM - t * rLen) := (Nat.add_sub_of_le hAM_ge).symm
    conv_lhs => rw [hsplit]
    exact wordsOfLen_take_filter_rsr (t * rLen) (rLenAM - t * rLen) P
  have hpow_lift : 2 ^ rLenAM = 2 ^ (rLenAM - t * rLen) * 2 ^ (t * rLen) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hAM_ge]
  constructor
  · intro hLfalse
    have hLx : L x = false := Bool.eq_false_iff.mpr (by intro h; simp [h] at hLfalse)
    let GoodPred : Word → Bool := fun ρ₀ =>
      decide (∃ w : Word, w.length ≤ mw ∧
        ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ₀ w = true)
    have hbase : 2 * 2 ^ (t * rLen) ≤ 3 * ((wordsOfLen (t * rLen)).filter GoodPred).length := by
      refine hUnionGood.trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp (wordsOfLen (t * rLen)) ?_))
      intro ρ₀ hρ₀ hgood
      have hnbad : pBad ρ₀ = false := by
        by_contra h1; simp [Bool.eq_true_of_not_eq_false h1] at hgood
      have hndev : pDev ρ₀ = false := by
        by_contra h1; simp [Bool.eq_true_of_not_eq_false h1] at hgood
      have hρ₀_len : ρ₀.length = t * rLen := (mem_wordsOfLen_iff _ _).mp hρ₀
      have hBad_lt : blockCount Bad rLen t ρ₀ < 5 * u := by
        by_contra hge
        have ht : pBad ρ₀ = true := decide_eq_true (Nat.le_of_not_lt hge)
        rw [ht] at hnbad; cases hnbad
      have hGood_ge : 7 * u ≤ (List.range t).countP fun j =>
          decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
            (rsrOracleVec queryAt L x ((ρ₀.drop (j * rLen)).take rLen) q)) = [false]) := by
        have hadd := blockCount_add_neg Bad rLen t ρ₀
        have hgood_cnt : 7 * u ≤ blockCount (fun r => !Bad r) rLen t ρ₀ := by
          change blockCount Bad rLen t ρ₀ + blockCount (fun r => !Bad r) rLen t ρ₀ = 12 * u at hadd
          have hbe : blockCount (fun r => !Bad r) rLen (12 * u) ρ₀ =
              blockCount (fun r => !Bad r) rLen t ρ₀ := rfl
          rw [hbe] at hadd
          omega
        rw [ff_blockCount_eq_range_countP] at hgood_cnt
        refine hgood_cnt.trans_eq ?_
        refine List.countP_congr fun j _ => ?_
        simp [Bad, hLx]
      have hS_bound := (hdev_bounds ρ₀ hndev).1
      have hrj_len : ∀ j < t, ((ρ₀.drop (j * rLen)).take rLen).length = rLen := by
        intro j hj
        rw [List.length_take, List.length_drop, hρ₀_len]
        have hmul : j * rLen + rLen ≤ t * rLen := by
          calc j * rLen + rLen = (j + 1) * rLen := by ring
            _ ≤ t * rLen := Nat.mul_le_mul_right rLen hj
        omega
      let blocks : List Word := (List.range t).map fun j =>
        rsrOracleVec queryAt L x ((ρ₀.drop (j * rLen)).take rLen) q
      have hblocks_len : ∀ b ∈ blocks, b.length = q := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
        exact rsrOracleVec_length ..
      let ansVec : Word := blocks.flatMap id
      have hans_len : ansVec.length = t * q := by
        dsimp only [ansVec]
        rw [ff_flatMap_length q blocks hblocks_len, List.length_map, List.length_range]
      have hans_slice : ∀ j < t, (ansVec.drop (j * q)).take q =
          rsrOracleVec queryAt L x ((ρ₀.drop (j * rLen)).take rLen) q := by
        intro j hj
        dsimp only [ansVec]
        have hdt := ff_flatMap_drop_take q blocks hblocks_len j (by simp [blocks, hj])
        simpa [blocks] using hdt
      have hans_bit : ∀ j < t, ∀ i < q, (ansVec.drop (j * q + i)).headD false =
          L (queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
            (List.replicate i true))) := by
        intro j hj i hi
        have hm_lt : j * q + i < ansVec.length := by
          rw [hans_len]
          calc j * q + i < j * q + q := Nat.add_lt_add_left hi _
            _ = (j + 1) * q := by ring
            _ ≤ t * q := Nat.mul_le_mul_right q hj
        rw [ff_drop_headD_eq_getElem ansVec hm_lt]
        let row := (ansVec.drop (j * q)).take q
        have heq_take : row =
            rsrOracleVec queryAt L x ((ρ₀.drop (j * rLen)).take rLen) q := hans_slice j hj
        have hidx : i < row.length := by rw [heq_take, rsrOracleVec_length]; exact hi
        have hget : row[i] = ansVec[j * q + i] := by
          dsimp only [row]
          rw [List.getElem_take, List.getElem_drop]
        rw [← hget]
        simp only [heq_take, rsrOracleVec, List.getElem_map, List.getElem_range]
      let Pslot : Nat → Word → Bool := fun m wit =>
        let j := m / q
        let i := m % q
        let qij := queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
          (List.replicate i true))
        if L qij then
          decide (wit.length ≤ cw * (qij.length + 1) ^ kw) &&
            decide (V_np (pairWord qij wit) = [true])
        else true
      have hEx : ∀ m < t * q, ∃ wit : Word, wit.length ≤ B ∧ Pslot m wit = true := by
        intro m hm
        have hj : m / q < t := Nat.div_lt_of_lt_mul (hm.trans_eq (Nat.mul_comm t q))
        have hi : m % q < q := Nat.mod_lt m hq_pos
        let qij := queryAt (pairWord (pairWord x ((ρ₀.drop ((m / q) * rLen)).take rLen))
          (List.replicate (m % q) true))
        cases hLq : L qij
        · exact ⟨[], Nat.zero_le B, by simp [Pslot, qij, hLq]⟩
        · obtain ⟨wit, hwlen, hVok⟩ := (hV_spec qij).mp hLq
          refine ⟨wit, hwlen.trans (hB _ (hrj_len _ hj) _ hi), ?_⟩
          simp [Pslot, qij, hLq, hwlen, hVok]
      obtain ⟨witPack, hwitLen, hwitSpec⟩ := ff_skolemizeBoundedExists (t * q) B Pslot hEx
      let w := pairWord ansVec witPack
      refine decide_eq_true ⟨w, ?_, ?_⟩
      · dsimp only [w, mw]
        rw [pairWord_length, hans_len, hwitLen]
      · unfold ffProtocolCheck
        dsimp only [w]
        rw [fstWord_pairWord, sndWord_pairWord, hans_len]
        have hc1 : decide (t * q = t * q) = true := decide_eq_true rfl
        have hc2 : ((List.range t).all fun j =>
            (List.range q).all fun i =>
              let m := j * q + i
              let qij := queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
                (List.replicate i true))
              let wit := slotDecode witPack (B + 1) m
              if (ansVec.drop m).headD false then
                decide (wit.length ≤ cw * (qij.length + 1) ^ kw) &&
                  decide (V_np (pairWord qij wit) = [true])
              else true) = true := by
          rw [List.all_eq_true]
          intro j hj
          rw [List.mem_range] at hj
          rw [List.all_eq_true]
          intro i hi
          rw [List.mem_range] at hi
          have hm_lt : j * q + i < t * q := by
            calc j * q + i < j * q + q := Nat.add_lt_add_left hi _
              _ = (j + 1) * q := by ring
              _ ≤ t * q := Nat.mul_le_mul_right q hj
          have hdiv : (j * q + i) / q = j := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq_pos,
              Nat.div_eq_of_lt hi, Nat.zero_add]
          have hmod : (j * q + i) % q = i := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
          have hsp := (hwitSpec (j * q + i) hm_lt).2
          dsimp only [Pslot] at hsp
          rw [hdiv, hmod] at hsp
          dsimp only
          rw [hans_bit j hj i hi]
          exact hsp
        have hc3 : decide (7 * u ≤ (List.range t).countP fun j =>
            decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
              ((ansVec.drop (j * q)).take q)) = [false])) = true := by
          rw [decide_eq_true_eq]
          refine hGood_ge.trans_eq ?_
          refine List.countP_congr fun j hj => ?_
          rw [hans_slice j (List.mem_range.mp hj)]
        have hc4 : decide (e ≤ (List.range (t * q)).countP (fun m => (ansVec.drop m).headD false) +
            u) = true := by
          rw [decide_eq_true_eq, ff_countP_range_mul]
          have hsum_eq : ((List.range t).map fun j => (List.range q).countP fun i =>
              (ansVec.drop (j * q + i)).headD false).sum = blockSum yesTrial rLen t ρ₀ := by
            rw [ff_blockSum_eq_range_sum]
            refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
            have hjt := List.mem_range.mp hj
            dsimp only [yesTrial]
            have hfilt_eq : (List.range q).countP (fun i => (ansVec.drop (j * q + i)).headD false) =
                ((List.range q).filter (fun i => L (queryAt (pairWord (pairWord x
                  ((ρ₀.drop (j * rLen)).take rLen)) (List.replicate i true))))).length := by
              rw [← List.countP_eq_length_filter]
              exact List.countP_congr fun i hi => Bool.eq_iff_iff.mp (hans_bit j hjt i (List.mem_range.mp hi))
            exact hfilt_eq
          rw [hsum_eq]
          exact hS_bound
        exact Bool.and_eq_true _ _ |>.mpr
          ⟨Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨hc1, hc2⟩, hc3⟩, hc4⟩
    have hcongr : ((wordsOfLen rLenAM).filter fun ρ =>
        decide (∃ w : Word, w.length ≤ mw ∧
          ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ w = true)) =
        (wordsOfLen rLenAM).filter fun ρ => GoodPred (ρ.take (t * rLen)) := by
      refine List.filter_congr fun ρ _ => ?_
      simp only [GoodPred, decide_eq_decide]
      constructor
      · rintro ⟨w, hwl, hwok⟩; exact ⟨w, hwl, hprefix_inv ρ w ▸ hwok⟩
      · rintro ⟨w, hwl, hwok⟩; exact ⟨w, hwl, (hprefix_inv ρ w).symm ▸ hwok⟩
    rw [hcongr, hfilter_lift GoodPred, hpow_lift]
    calc 2 * (2 ^ (rLenAM - t * rLen) * 2 ^ (t * rLen))
        = 2 ^ (rLenAM - t * rLen) * (2 * 2 ^ (t * rLen)) := by ring
      _ ≤ 2 ^ (rLenAM - t * rLen) * (3 * ((wordsOfLen (t * rLen)).filter GoodPred).length) :=
          Nat.mul_le_mul_left _ hbase
      _ = 3 * (2 ^ (rLenAM - t * rLen) * ((wordsOfLen (t * rLen)).filter GoodPred).length) := by ring
  · intro hLfalse
    have hLx : L x = true := by
      by_contra hf
      have heq : L x = false := Bool.eq_false_iff.mpr hf
      simp [heq] at hLfalse
    let AccPred : Word → Bool := fun ρ₀ =>
      decide (∃ w : Word,
        ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ₀ w = true)
    have himp : ∀ ρ₀ ∈ wordsOfLen (t * rLen),
        AccPred ρ₀ = true → (pBad ρ₀ || pDev ρ₀) = true := by
      intro ρ₀ _ hacc
      by_contra hnot
      have hgood : !(pBad ρ₀ || pDev ρ₀) = true := by simp [Bool.eq_false_iff.mpr hnot]
      have hnbad : pBad ρ₀ = false := by
        by_contra h1; simp [Bool.eq_true_of_not_eq_false h1] at hgood
      have hndev : pDev ρ₀ = false := by
        by_contra h1; simp [Bool.eq_true_of_not_eq_false h1] at hgood
      have hBad_lt : blockCount Bad rLen t ρ₀ < 5 * u := by
        by_contra hge
        have ht : pBad ρ₀ = true := decide_eq_true (Nat.le_of_not_lt hge)
        rw [ht] at hnbad; cases hnbad
      have hS_le : blockSum yesTrial rLen t ρ₀ ≤ e + u := (hdev_bounds ρ₀ hndev).2
      rw [decide_eq_true_eq] at hacc
      rcases hacc with ⟨w, hchk⟩
      unfold ffProtocolCheck at hchk
      dsimp only at hchk
      set ansVec := fstWord w
      set witPack := sndWord w
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hans_len, hAll⟩, hFalseCnt⟩, hClaimCnt⟩
      rw [List.all_eq_true] at hAll
      have hSoundBit : ∀ j < t, ∀ i < q,
          (ansVec.drop (j * q + i)).headD false = true →
          L (queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
            (List.replicate i true))) = true := by
        intro j hj i hi hbit
        have hJi := hAll j (List.mem_range.mpr hj)
        rw [List.all_eq_true] at hJi
        have hSpec := hJi i (List.mem_range.mpr hi)
        have hbit' : (ansVec.drop (j * qW.length + i)).headD false = true := hbit
        simp only [hbit', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hSpec
        exact (hV_spec _).mpr ⟨_, hSpec.1, hSpec.2⟩
      have hClaimLe_and_Flip : ∀ j < t,
          (List.range q).countP (fun i => (ansVec.drop (j * q + i)).headD false) ≤
            yesTrial ((ρ₀.drop (j * rLen)).take rLen) ∧
          ((!Bad ((ρ₀.drop (j * rLen)).take rLen) &&
            decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
              ((ansVec.drop (j * q)).take q)) = [false])) = true →
            (List.range q).countP (fun i => (ansVec.drop (j * q + i)).headD false) + 1 ≤
              yesTrial ((ρ₀.drop (j * rLen)).take rLen)) := by
        intro j hj
        have heq_yes : yesTrial ((ρ₀.drop (j * rLen)).take rLen) =
            (List.range q).countP fun i => L (queryAt (pairWord (pairWord x
              ((ρ₀.drop (j * rLen)).take rLen)) (List.replicate i true))) := by
          dsimp only [yesTrial]; rw [List.countP_eq_length_filter]
        rw [heq_yes]
        obtain ⟨hle, hst⟩ := ff_countP_mono_strict q
          (fun i => (ansVec.drop (j * q + i)).headD false)
          (fun i => L (queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
            (List.replicate i true))))
          (hSoundBit j hj)
        refine ⟨hle, fun hboth => hst ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_false',
          Bad, decide_eq_true_eq, hLx] at hboth
        rcases hboth with ⟨hgood_eval, hbad_eval⟩
        have hdiff_vec : ((ansVec.drop (j * q)).take q) ≠
            rsrOracleVec queryAt L x ((ρ₀.drop (j * rLen)).take rLen) q := by
          intro heq
          rw [heq, hgood_eval] at hbad_eval
          cases hbad_eval
        let row := (ansVec.drop (j * q)).take q
        let oracleRow := rsrOracleVec queryAt L x ((ρ₀.drop (j * rLen)).take rLen) q
        have hlen1 : row.length = q := by
          dsimp only [row]
          rw [List.length_take, List.length_drop, hans_len]
          have hmul : j * q + q ≤ t * q := by
            calc j * q + q = (j + 1) * q := by ring
              _ ≤ t * q := Nat.mul_le_mul_right q hj
          exact Nat.min_eq_left (Nat.le_sub_of_add_le' hmul)
        have hlen2 : oracleRow.length = q := by
          dsimp only [oracleRow]
          exact rsrOracleVec_length ..
        have hex_idx : ∃ i₀ < q, row[i₀]? ≠ oracleRow[i₀]? := by
          by_contra hall
          apply hdiff_vec
          refine List.ext_getElem (hlen1.trans hlen2.symm) fun i hi1 hi2 => ?_
          have hnot := hall
          push Not at hnot
          have heqOpt := hnot i (hlen1 ▸ hi1)
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.some.injEq] at heqOpt
          exact heqOpt
        rcases hex_idx with ⟨i₀, hi₀, hneq⟩
        have hget1 : row[i₀]? = some ((ansVec.drop (j * q + i₀)).headD false) := by
          have hm_lt : j * q + i₀ < ansVec.length := by
            rw [hans_len]
            calc j * q + i₀ < j * q + q := Nat.add_lt_add_left hi₀ _
              _ = (j + 1) * q := by ring
              _ ≤ t * q := Nat.mul_le_mul_right q hj
          rw [List.getElem?_eq_getElem (by omega)]
          dsimp only [row]
          rw [List.getElem_take, List.getElem_drop, ff_drop_headD_eq_getElem ansVec hm_lt]
        have hget2 : oracleRow[i₀]? =
            some (L (queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
              (List.replicate i₀ true)))) := by
          rw [List.getElem?_eq_getElem (by rw [hlen2]; exact hi₀)]
          dsimp only [oracleRow]
          simp [rsrOracleVec]
        rw [hget1, hget2, ne_eq, Option.some.injEq] at hneq
        refine ⟨i₀, hi₀, ?_⟩
        cases hb1 : (ansVec.drop (j * q + i₀)).headD false
        · cases hb2 : L (queryAt (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
              (List.replicate i₀ true)))
          · exact absurd (hb1.trans hb2.symm) hneq
          · exact ⟨rfl, rfl⟩
        · exact absurd (hSoundBit j hj i₀ hi₀ hb1) (by rw [hb1] at hneq; exact fun h => hneq h.symm)
      let flipJ : Nat → Bool := fun j =>
        !Bad ((ρ₀.drop (j * rLen)).take rLen) &&
          decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
            ((ansVec.drop (j * q)).take q)) = [false])
      have hflip_count : 2 * u + 1 ≤ (List.range t).countP flipJ := by
        have hbad_cnt : (List.range t).countP (fun j => Bad ((ρ₀.drop (j * rLen)).take rLen)) < 5 * u := by
          rw [← ff_blockCount_eq_range_countP Bad rLen t ρ₀]
          exact hBad_lt
        have hunion := ff_countP_le_add_not_and (List.range t)
          (fun j => Bad ((ρ₀.drop (j * rLen)).take rLen))
          (fun j => decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
            ((ansVec.drop (j * q)).take q)) = [false]))
        have hfl : (List.range t).countP (fun j =>
            !Bad ((ρ₀.drop (j * rLen)).take rLen) &&
              decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
                ((ansVec.drop (j * q)).take q)) = [false])) = (List.range t).countP flipJ := rfl
        rw [hfl] at hunion
        have hfc : 7 * u ≤ (List.range t).countP fun j =>
            decide (evalFn (pairWord (pairWord x ((ρ₀.drop (j * rLen)).take rLen))
              ((ansVec.drop (j * q)).take q)) = [false]) := hFalseCnt
        have ht_def : 7 * u ≤ (List.range t).countP (fun j => Bad ((ρ₀.drop (j * rLen)).take rLen)) +
            (List.range t).countP flipJ := hfc.trans hunion
        have hcalc : 5 * u + (2 * u + 1) ≤ 5 * u + (List.range t).countP flipJ := by
          calc 5 * u + (2 * u + 1)
              = 7 * u + 1 := by ring
            _ ≤ (List.range t).countP (fun j => Bad ((ρ₀.drop (j * rLen)).take rLen)) +
                  (List.range t).countP flipJ + 1 := Nat.succ_le_succ ht_def
            _ = ((List.range t).countP (fun j => Bad ((ρ₀.drop (j * rLen)).take rLen)) + 1) +
                  (List.range t).countP flipJ := by ring
            _ ≤ 5 * u + (List.range t).countP flipJ := Nat.add_le_add_right hbad_cnt _
        exact Nat.le_of_add_le_add_left hcalc
      have hsum_gap : ((List.range t).map fun j =>
          (List.range q).countP fun i => (ansVec.drop (j * q + i)).headD false).sum +
          (List.range t).countP flipJ ≤ blockSum yesTrial rLen t ρ₀ := by
        rw [ff_blockSum_eq_range_sum]
        have hgen : ∀ (js : List Nat),
            (∀ j ∈ js,
              (List.range q).countP (fun i => (ansVec.drop (j * q + i)).headD false) ≤
                yesTrial ((ρ₀.drop (j * rLen)).take rLen) ∧
              (flipJ j = true →
                (List.range q).countP (fun i => (ansVec.drop (j * q + i)).headD false) + 1 ≤
                  yesTrial ((ρ₀.drop (j * rLen)).take rLen))) →
            (js.map fun j => (List.range q).countP fun i =>
              (ansVec.drop (j * q + i)).headD false).sum + js.countP flipJ ≤
              (js.map fun j => yesTrial ((ρ₀.drop (j * rLen)).take rLen)).sum := by
          intro js hjs
          induction js with
          | nil => simp
          | cons j rest ihr =>
              obtain ⟨hle_j, hst_j⟩ := hjs j List.mem_cons_self
              have ihr' := ihr fun a ha => hjs a (List.mem_cons_of_mem _ ha)
              simp only [List.map_cons, List.sum_cons, List.countP_cons]
              cases hf : flipJ j
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
              · have hs := hst_j hf
                simp only [↓reduceIte]; omega
        exact hgen (List.range t) fun j hj => hClaimLe_and_Flip j (List.mem_range.mp hj)
      have hClaim_sum : e ≤ ((List.range t).map fun j =>
          (List.range q).countP fun i => (ansVec.drop (j * q + i)).headD false).sum + u := by
        simpa only [ff_countP_range_mul] using hClaimCnt
      clear * - hClaim_sum hS_le hflip_count hsum_gap
      omega
    have hcount_le : ((wordsOfLen (t * rLen)).filter AccPred).length ≤
        ((wordsOfLen (t * rLen)).filter fun ρ₀ => pBad ρ₀ || pDev ρ₀).length :=
      @ff_filter_len_le_of_imp Word (wordsOfLen (t * rLen))
        AccPred (fun ρ₀ => pBad ρ₀ || pDev ρ₀) himp
    have hbase : 3 * ((wordsOfLen (t * rLen)).filter AccPred).length ≤ 2 ^ (t * rLen) :=
      (Nat.mul_le_mul_left 3 hcount_le).trans hUnionBad
    have hcongr : ((wordsOfLen rLenAM).filter fun ρ =>
        decide (∃ w : Word,
          ffProtocolCheck V_np queryAt evalFn cw kw x qW eW rLenW bW ρ w = true)) =
        (wordsOfLen rLenAM).filter fun ρ => AccPred (ρ.take (t * rLen)) := by
      refine List.filter_congr fun ρ _ => ?_
      simp only [AccPred, decide_eq_decide]
      constructor
      · rintro ⟨w, hwok⟩; exact ⟨w, hprefix_inv ρ w ▸ hwok⟩
      · rintro ⟨w, hwok⟩; exact ⟨w, (hprefix_inv ρ w).symm ▸ hwok⟩
    rw [hcongr, hfilter_lift AccPred, hpow_lift]
    calc 3 * (2 ^ (rLenAM - t * rLen) * ((wordsOfLen (t * rLen)).filter AccPred).length)
        = 2 ^ (rLenAM - t * rLen) * (3 * ((wordsOfLen (t * rLen)).filter AccPred).length) := by ring
      _ ≤ 2 ^ (rLenAM - t * rLen) * 2 ^ (t * rLen) := Nat.mul_le_mul_left _ hbase

/-! ## Section 3: Feigenbaum–Fortnow `AM/poly`, `coNP/poly`, and Uniform `AM` Theorems -/

/-- **Feigenbaum–Fortnow (1993, Theorem 3.1) `NP ∩ RSR ⇒ coL ∈ AM/poly`:**
Every `NP` language having a `k(n)`-non-adaptive random-self-reduction has its complement
`fun x => !L x` in `InCoreAMPoly` (using polynomial-size unary advice encoding `k(|x|)` and the
expected `YES`-query threshold `⌊t * M_{|x|} / 2^{rLen}⌋`). -/
theorem feigenbaum_fortnow_rsr_in_AMPoly {L : Word → Bool} {k : Nat → Nat}
    (hNP : InNP L) (hRSR : IsNonAdaptiveRSR L k) :
    InCoreAMPoly (fun x => !L x) := by
  obtain ⟨V_np, cw, kw, hV_bm, hV_spec⟩ := inNP_implies_coreVerifier hNP
  rcases hRSR with ⟨queryAt, evalFn, cQ, kQ, cR, kR, hcQ, hq_bm, he_bm, hk, hmarg, hcorr⟩
  have hV_core : CorePolyTimeFn V_np := (corePolyTimeFn_iff_bmPolyTimeFn V_np).mpr hV_bm
  have hq_core : CorePolyTimeFn queryAt := (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq_bm
  have he_core : CorePolyTimeFn evalFn := (corePolyTimeFn_iff_bmPolyTimeFn evalFn).mpr he_bm
  obtain ⟨cB, kB, hB_bd⟩ := ff_query_witness_poly_bound queryAt cQ kQ cR kR cw kw hq_bm
  let cr := (3600 * cQ ^ 2 + 3600) * cR + 1
  let kr := 2 * kQ + kR
  have ht_rLen_le : ∀ n : Nat,
      let q := k n
      let u := 300 * q ^ 2 + 300
      let t := 12 * u
      t * (cR * (n + 1) ^ kR) ≤ cr * (n + 1) ^ kr := by
    intro n q u t
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hq_le : q ≤ cQ * (n + 1) ^ kQ := (hk n).2
    have hq2 : q ^ 2 ≤ cQ ^ 2 * (n + 1) ^ (2 * kQ) := by
      have h1 := Nat.pow_le_pow_left hq_le 2
      rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kQ 2] at h1
    have h1pow : 1 ≤ (n + 1) ^ (2 * kQ) := Nat.one_le_pow _ _ hn1
    have ht_le : t ≤ (3600 * cQ ^ 2 + 3600) * (n + 1) ^ (2 * kQ) := by
      dsimp only [t, u]
      nlinarith
    calc t * (cR * (n + 1) ^ kR)
        ≤ (3600 * cQ ^ 2 + 3600) * (n + 1) ^ (2 * kQ) * (cR * (n + 1) ^ kR) :=
          Nat.mul_le_mul_right _ ht_le
      _ = (3600 * cQ ^ 2 + 3600) * cR * (n + 1) ^ kr := by
          dsimp only [kr]; rw [Nat.pow_add]; ring
      _ ≤ cr * (n + 1) ^ kr := Nat.mul_le_mul_right _ (by dsimp only [cr]; omega)
  let tVal (n : Nat) : Nat := 12 * (300 * (k n) ^ 2 + 300)
  let EVal (n : Nat) : Nat :=
    (tVal n * rsrYesCount queryAt L (List.replicate n false) (cR * (n + 1) ^ kR) (k n)) /
      2 ^ (cR * (n + 1) ^ kR)
  let adv : Nat → Word := fun n =>
    pairWord (List.replicate (k n) true) (List.replicate (EVal n) true)
  have hE_le : ∀ n : Nat, EVal n ≤ tVal n * k n := by
    intro n
    have hK := rsrYesCount_le queryAt L (List.replicate n false) (cR * (n + 1) ^ kR) (k n)
    have h2pos : 0 < 2 ^ (cR * (n + 1) ^ kR) := Nat.two_pow_pos _
    have hmul : tVal n * rsrYesCount queryAt L (List.replicate n false) (cR * (n + 1) ^ kR) (k n) ≤
        2 ^ (cR * (n + 1) ^ kR) * (tVal n * k n) := by
      calc tVal n * rsrYesCount queryAt L (List.replicate n false) (cR * (n + 1) ^ kR) (k n)
          ≤ tVal n * (k n * 2 ^ (cR * (n + 1) ^ kR)) := Nat.mul_le_mul_left _ hK
        _ = 2 ^ (cR * (n + 1) ^ kR) * (tVal n * k n) := by ring
    exact Nat.div_le_of_le_mul hmul
  let ca := 2 * cQ + (3600 * cQ ^ 2 + 3600) * cQ + 2
  let ka := 3 * kQ
  have hadv_len : ∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka := by
    intro n
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hq_le : k n ≤ cQ * (n + 1) ^ kQ := (hk n).2
    have hq2 : (k n) ^ 2 ≤ cQ ^ 2 * (n + 1) ^ (2 * kQ) := by
      have h1 := Nat.pow_le_pow_left hq_le 2
      rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kQ 2] at h1
    have h1pow : 1 ≤ (n + 1) ^ (2 * kQ) := Nat.one_le_pow _ _ hn1
    have ht_le : tVal n ≤ (3600 * cQ ^ 2 + 3600) * (n + 1) ^ (2 * kQ) := by
      dsimp only [tVal]; nlinarith
    have htk_le : tVal n * k n ≤ (3600 * cQ ^ 2 + 3600) * cQ * (n + 1) ^ ka := by
      calc tVal n * k n
          ≤ (3600 * cQ ^ 2 + 3600) * (n + 1) ^ (2 * kQ) * (cQ * (n + 1) ^ kQ) :=
            Nat.mul_le_mul ht_le hq_le
        _ = (3600 * cQ ^ 2 + 3600) * cQ * (n + 1) ^ ka := by
            dsimp only [ka]; rw [show 3 * kQ = 2 * kQ + kQ by ring, Nat.pow_add]; ring
    have hq_ka : k n ≤ cQ * (n + 1) ^ ka :=
      hq_le.trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_right hn1 (by dsimp only [ka]; omega)))
    have h1_ka : 1 ≤ (n + 1) ^ ka := Nat.one_le_pow _ _ hn1
    dsimp only [adv]
    rw [pairWord_length, List.length_replicate, List.length_replicate]
    calc 2 * k n + EVal n + 1
        ≤ 2 * (cQ * (n + 1) ^ ka) + tVal n * k n + (n + 1) ^ ka := by
          have := hE_le n; omega
      _ ≤ 2 * (cQ * (n + 1) ^ ka) + (3600 * cQ ^ 2 + 3600) * cQ * (n + 1) ^ ka +
            2 * (n + 1) ^ ka := by omega
      _ = ca * (n + 1) ^ ka := by dsimp only [ca]; ring
  let cw_m := 2 * ((3600 * cQ ^ 2 + 3600) * cQ) + (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) + 2
  let kw_m := 3 * kQ + kB
  let V_am : Word → Word := fun z =>
    let x := fstWord (fstWord z)
    let a := sndWord (fstWord z)
    let ρ := fstWord (sndWord z)
    let w := sndWord (sndWord z)
    [ffProtocolCheck V_np queryAt evalFn cw kw x (fstWord a) (sndWord a)
      (List.replicate (cR * (x.length + 1) ^ kR) true)
      (List.replicate (cB * (x.length + 1) ^ kB) true) ρ w]
  have hV_am : CorePolyTimeFn V_am :=
    core_ffProtocolCheck cw kw hV_core hq_core he_core
      (core_fst_of core_fst) (core_fst_of (core_snd_of core_fst))
      (core_snd_of (core_snd_of core_fst))
      (core_polyUnary cR kR (core_fst_of core_fst))
      (core_polyUnary cB kB (core_fst_of core_fst))
      (core_fst_of core_snd) (core_snd_of core_snd)
  refine ⟨V_am, ca, ka, cr, kr, cw_m, kw_m, adv,
    (corePolyTimeFn_iff_bmPolyTimeFn V_am).mp hV_am, hadv_len, fun x => ?_⟩
  have hK_eq : rsrYesCount queryAt L x (cR * (x.length + 1) ^ kR) (k x.length) =
      rsrYesCount queryAt L (List.replicate x.length false) (cR * (x.length + 1) ^ kR) (k x.length) :=
    rsrYesCount_eq_of_length_eq queryAt L (k x.length) (cR * (x.length + 1) ^ kR)
      fun i z hi => hmarg x (List.replicate x.length false) i z (by simp) hi
  have heW :
      let q := (List.replicate (k x.length) true).length
      let rLen := (List.replicate (cR * (x.length + 1) ^ kR) true).length
      let u := 300 * q ^ 2 + 300
      let t := 12 * u
      let K := rsrYesCount queryAt L x rLen q
      (List.replicate (EVal x.length) true).length * 2 ^ rLen ≤ t * K + 2 ^ rLen ∧
      t * K ≤ ((List.replicate (EVal x.length) true).length + 1) * 2 ^ rLen := by
    simp only [List.length_replicate, hK_eq]
    dsimp only [EVal, tVal]
    set M := 12 * (300 * (k x.length) ^ 2 + 300) *
      rsrYesCount queryAt L (List.replicate x.length false) (cR * (x.length + 1) ^ kR) (k x.length)
    set D := 2 ^ (cR * (x.length + 1) ^ kR)
    have hD : 0 < D := Nat.two_pow_pos _
    have hdm : M / D * D ≤ M := Nat.div_mul_le_self M D
    have hdiv := Nat.div_add_mod M D
    have hmod := Nat.mod_lt M hD
    have hlt : M < (M / D + 1) * D := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M / D) D]
      omega
    exact ⟨hdm.trans (Nat.le_add_right _ _), Nat.le_of_lt hlt⟩
  have hB_x : ∀ r : Word, r.length = (List.replicate (cR * (x.length + 1) ^ kR) true).length →
      ∀ i < (List.replicate (k x.length) true).length,
      let qij := queryAt (pairWord (pairWord x r) (List.replicate i true))
      cw * (qij.length + 1) ^ kw ≤ (List.replicate (cB * (x.length + 1) ^ kB) true).length := by
    intro r hr i hi
    rw [List.length_replicate] at hr hi ⊢
    exact hB_bd x r i hr (hi.trans_le (hk x.length).2)
  have hSC := ffProtocol_soundness_completeness hV_spec hk hcorr
    x (List.replicate (k x.length) true) (List.replicate (EVal x.length) true)
    (List.replicate (cR * (x.length + 1) ^ kR) true)
    (List.replicate (cB * (x.length + 1) ^ kB) true)
    (cr * (x.length + 1) ^ kr)
    (List.length_replicate ..) (List.length_replicate ..) hB_x heW
    (by simpa [List.length_replicate] using ht_rLen_le x.length)
  have hmw_le :
      2 * (12 * (300 * (k x.length) ^ 2 + 300) * k x.length) +
        12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1) + 1 ≤
      cw_m * (x.length + 1) ^ kw_m := by
    have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hq_le : k x.length ≤ cQ * (x.length + 1) ^ kQ := (hk x.length).2
    have hq2 : (k x.length) ^ 2 ≤ cQ ^ 2 * (x.length + 1) ^ (2 * kQ) := by
      have h1 := Nat.pow_le_pow_left hq_le 2
      rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kQ 2] at h1
    have h1pow : 1 ≤ (x.length + 1) ^ (2 * kQ) := Nat.one_le_pow _ _ hn1
    have ht_le : 12 * (300 * (k x.length) ^ 2 + 300) ≤
        (3600 * cQ ^ 2 + 3600) * (x.length + 1) ^ (2 * kQ) := by nlinarith
    have htk_le : 12 * (300 * (k x.length) ^ 2 + 300) * k x.length ≤
        (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ (3 * kQ) := by
      calc 12 * (300 * (k x.length) ^ 2 + 300) * k x.length
          ≤ (3600 * cQ ^ 2 + 3600) * (x.length + 1) ^ (2 * kQ) * (cQ * (x.length + 1) ^ kQ) :=
            Nat.mul_le_mul ht_le hq_le
        _ = (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ (3 * kQ) := by
            rw [show 3 * kQ = 2 * kQ + kQ by ring, Nat.pow_add]; ring
    have h1_kw : 1 ≤ (x.length + 1) ^ kw_m := Nat.one_le_pow _ _ hn1
    have h1_kB : 1 ≤ (x.length + 1) ^ kB := Nat.one_le_pow _ _ hn1
    have htk_kw : 12 * (300 * (k x.length) ^ 2 + 300) * k x.length ≤
        (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ kw_m :=
      htk_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [kw_m]; omega)))
    have hprod_kw : 12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1) ≤
        (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) * (x.length + 1) ^ kw_m := by
      calc 12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1)
          ≤ (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ (3 * kQ) *
              ((cB + 1) * (x.length + 1) ^ kB) := by
            apply Nat.mul_le_mul htk_le
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add_left h1_kB _
        _ = (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) * (x.length + 1) ^ kw_m := by
            dsimp only [kw_m]; rw [Nat.pow_add]; ring
    calc 2 * (12 * (300 * (k x.length) ^ 2 + 300) * k x.length) +
          12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1) + 1
        ≤ 2 * ((3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ kw_m) +
            (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) * (x.length + 1) ^ kw_m +
            2 * (x.length + 1) ^ kw_m := by
            have := Nat.mul_le_mul_left 2 htk_kw
            omega
      _ = cw_m * (x.length + 1) ^ kw_m := by dsimp only [cw_m]; ring
  have hV_iff : ∀ ρ w : Word,
      V_am (pairWord (pairWord x (adv x.length)) (pairWord ρ w)) = [true] ↔
        ffProtocolCheck V_np queryAt evalFn cw kw x (List.replicate (k x.length) true)
          (List.replicate (EVal x.length) true)
          (List.replicate (cR * (x.length + 1) ^ kR) true)
          (List.replicate (cB * (x.length + 1) ^ kB) true) ρ w = true := by
    intro ρ w
    dsimp only [V_am, adv]
    simp only [fstWord_pairWord, sndWord_pairWord, List.cons.injEq, and_true]
  constructor
  · intro hcomp
    have hc := hSC.1 hcomp
    simp only [List.length_replicate] at hc
    refine hc.trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp _ fun ρ _ hρ => ?_))
    rw [decide_eq_true_eq] at hρ ⊢
    rcases hρ with ⟨w, hwl, hwok⟩
    exact ⟨w, hwl.trans hmw_le, (hV_iff ρ w).mpr hwok⟩
  · intro hsnd
    have hs := hSC.2 hsnd
    refine le_trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp _ fun ρ _ hρ => ?_)) hs
    rw [decide_eq_true_eq] at hρ ⊢
    rcases hρ with ⟨w, _, hwok⟩
    exact ⟨w, (hV_iff ρ w).mp hwok⟩

/-- **Feigenbaum–Fortnow (1993) `NP ∩ RSR ⇒ L ∈ coNP/poly`:**
Every non-adaptively random-self-reducible `NP` language belongs to `InCoNPPoly`, obtained by
applying Adleman derandomization (`inCoreAMPoly_implies_inNPPoly`) to `feigenbaum_fortnow_rsr_in_AMPoly`. -/
theorem feigenbaum_fortnow_rsr_in_coNPPoly {L : Word → Bool} {k : Nat → Nat}
    (hNP : InNP L) (hRSR : IsNonAdaptiveRSR L k) :
    InCoNPPoly L :=
  inCoreAMPoly_implies_inNPPoly (feigenbaum_fortnow_rsr_in_AMPoly hNP hRSR)

/-- Every non-adaptively random-self-reducible `NP` language belongs to `NP/poly ∩ coNP/poly`. -/
theorem feigenbaum_fortnow_rsr_in_NPPoly_inter_coNPPoly {L : Word → Bool} {k : Nat → Nat}
    (hNP : InNP L) (hRSR : IsNonAdaptiveRSR L k) :
    InNPPoly L ∧ InCoNPPoly L :=
  ⟨inNP_implies_inNPPoly hNP, feigenbaum_fortnow_rsr_in_coNPPoly hNP hRSR⟩

/-- Existential polynomial-query version of `feigenbaum_fortnow_rsr_in_AMPoly` and
`feigenbaum_fortnow_rsr_in_coNPPoly`. -/
theorem feigenbaum_fortnow_poly_rsr_in_AMPoly {L : Word → Bool}
    (hNP : InNP L) (hRSR : IsPolyNonAdaptiveRSR L) :
    InCoreAMPoly (fun x => !L x) ∧ InCoNPPoly L := by
  rcases hRSR with ⟨k, hk⟩
  exact ⟨feigenbaum_fortnow_rsr_in_AMPoly hNP hk, feigenbaum_fortnow_rsr_in_coNPPoly hNP hk⟩

/-- **Uniform-Mass Feigenbaum–Fortnow Theorem (`NP ∩ UniformMassRSR ⇒ coL ∈ AM`):**
When an `NP` language `L` has a non-adaptive random-self-reduction whose query count `k(|x|)`
and scaled `YES`-query threshold `e(|x|)` are polynomial-time computable without advice
(`IsUniformMassNonAdaptiveRSR`), its complement `fun x => !L x` has a uniform zero-advice
polynomially bounded Arthur–Merlin proof system (`InBM_AM`). -/
theorem feigenbaum_fortnow_uniform_mass_in_AM {L : Word → Bool} {k : Nat → Nat}
    (hNP : InNP L) (hRSR : IsUniformMassNonAdaptiveRSR L k) :
    InBM_AM (fun x => !L x) := by
  obtain ⟨V_np, cw, kw, hV_bm, hV_spec⟩ := inNP_implies_coreVerifier hNP
  rcases hRSR with ⟨queryAt, evalFn, massFn, cQ, kQ, cR, kR, hcQ, hq_bm, he_bm, hm_bm,
    hk_bm, hk, hmarg, hcorr, hmass_spec⟩
  have hV_core : CorePolyTimeFn V_np := (corePolyTimeFn_iff_bmPolyTimeFn V_np).mpr hV_bm
  have hq_core : CorePolyTimeFn queryAt := (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq_bm
  have he_core : CorePolyTimeFn evalFn := (corePolyTimeFn_iff_bmPolyTimeFn evalFn).mpr he_bm
  have hm_core : CorePolyTimeFn massFn := (corePolyTimeFn_iff_bmPolyTimeFn massFn).mpr hm_bm
  let kFn : Word → Word := fun x => List.replicate (k x.length) true
  have hk_core : CorePolyTimeFn kFn := (corePolyTimeFn_iff_bmPolyTimeFn kFn).mpr hk_bm
  obtain ⟨cB, kB, hB_bd⟩ := ff_query_witness_poly_bound queryAt cQ kQ cR kR cw kw hq_bm
  let cr := (3600 * cQ ^ 2 + 3600) * cR + 1
  let kr := 2 * kQ + kR
  have ht_rLen_le : ∀ n : Nat,
      let q := k n
      let u := 300 * q ^ 2 + 300
      let t := 12 * u
      t * (cR * (n + 1) ^ kR) ≤ cr * (n + 1) ^ kr := by
    intro n q u t
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hq_le : q ≤ cQ * (n + 1) ^ kQ := (hk n).2
    have hq2 : q ^ 2 ≤ cQ ^ 2 * (n + 1) ^ (2 * kQ) := by
      have h1 := Nat.pow_le_pow_left hq_le 2
      rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kQ 2] at h1
    have h1pow : 1 ≤ (n + 1) ^ (2 * kQ) := Nat.one_le_pow _ _ hn1
    have ht_le : t ≤ (3600 * cQ ^ 2 + 3600) * (n + 1) ^ (2 * kQ) := by dsimp only [t, u]; nlinarith
    calc t * (cR * (n + 1) ^ kR)
        ≤ (3600 * cQ ^ 2 + 3600) * (n + 1) ^ (2 * kQ) * (cR * (n + 1) ^ kR) :=
          Nat.mul_le_mul_right _ ht_le
      _ = (3600 * cQ ^ 2 + 3600) * cR * (n + 1) ^ kr := by
          dsimp only [kr]; rw [Nat.pow_add]; ring
      _ ≤ cr * (n + 1) ^ kr := Nat.mul_le_mul_right _ (by dsimp only [cr]; omega)
  let tFn : Word → Word := fun x => List.replicate (12 * (300 * (kFn x).length ^ 2 + 300)) true
  have htFn : CorePolyTimeFn tFn := by
    have huFn : CorePolyTimeFn (fun x => List.replicate (300 * (kFn x).length ^ 2 + 300) true) :=
      (core_append (core_unaryLenMul (core_const (List.replicate 300 true))
        (core_unaryLenMul hk_core hk_core)) (core_const (List.replicate 300 true))).of_eq fun x => by
        rw [List.length_replicate, List.length_replicate, List.length_replicate,
          List.replicate_add, ← Nat.pow_two]
    exact (core_unaryLenMul (core_const (List.replicate 12 true)) huFn).of_eq fun x => by
      simp [tFn, List.length_replicate]
  let eFn : Word → Word := fun x => massFn (pairWord x (tFn x))
  have heFn : CorePolyTimeFn eFn := core_comp hm_core (core_pair core_id htFn)
  let R : Word → Bool := fun z =>
    let x := fstWord (fstWord z)
    let ρ := sndWord (fstWord z)
    let w := sndWord z
    ffProtocolCheck V_np queryAt evalFn cw kw x (kFn x) (eFn x)
      (List.replicate (cR * (x.length + 1) ^ kR) true)
      (List.replicate (cB * (x.length + 1) ^ kB) true) ρ w
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    core_ffProtocolCheck cw kw hV_core hq_core he_core
      (core_fst_of core_fst) (core_comp hk_core (core_fst_of core_fst))
      (core_comp heFn (core_fst_of core_fst))
      (core_polyUnary cR kR (core_fst_of core_fst))
      (core_polyUnary cB kB (core_fst_of core_fst))
      (core_snd_of core_fst) core_snd
  obtain ⟨prog, c, kProg, hprog⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x ρ π : Word,
      BinaryMachine.evaluate prog (pairWord (pairWord x ρ) π)
        (c * ((pairWord (pairWord x ρ) π).length + 1) ^ kProg) = some (R (pairWord (pairWord x ρ) π)) :=
    fun x ρ π => hprog (pairWord (pairWord x ρ) π)
  let cw_m := 2 * ((3600 * cQ ^ 2 + 3600) * cQ) + (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) + 2
  let kw_m := 3 * kQ + kB
  have hSC_all : ∀ x : Word,
      ((!L x) = true →
        2 * 2 ^ (cr * (x.length + 1) ^ kr) ≤ 3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun ρ =>
          decide (∃ π : Word, π.length ≤ cw_m * (x.length + 1) ^ kw_m ∧
            R (pairWord (pairWord x ρ) π) = true)).length) ∧
      ((!L x) = false →
        3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun ρ =>
          decide (∃ π : Word, R (pairWord (pairWord x ρ) π) = true)).length ≤
          2 ^ (cr * (x.length + 1) ^ kr)) := by
    intro x
    have hB_x : ∀ r : Word, r.length = (List.replicate (cR * (x.length + 1) ^ kR) true).length →
        ∀ i < (kFn x).length,
        let qij := queryAt (pairWord (pairWord x r) (List.replicate i true))
        cw * (qij.length + 1) ^ kw ≤ (List.replicate (cB * (x.length + 1) ^ kB) true).length := by
      intro r hr i hi
      rw [List.length_replicate] at hr ⊢
      dsimp only [kFn] at hi
      rw [List.length_replicate] at hi
      exact hB_bd x r i hr (hi.trans_le (hk x.length).2)
    have heW := hmass_spec x (tFn x)
    dsimp only at heW
    simp only [kFn, tFn, List.length_replicate] at heW ⊢
    have hSC := ffProtocol_soundness_completeness hV_spec hk hcorr
      x (kFn x) (eFn x) (List.replicate (cR * (x.length + 1) ^ kR) true)
      (List.replicate (cB * (x.length + 1) ^ kB) true) (cr * (x.length + 1) ^ kr)
      (List.length_replicate ..) (List.length_replicate ..) hB_x
      (by simpa only [kFn, eFn, tFn, List.length_replicate] using heW)
      (by simpa only [kFn, List.length_replicate] using ht_rLen_le x.length)
    have hmw_le :
        2 * (12 * (300 * (k x.length) ^ 2 + 300) * k x.length) +
          12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1) + 1 ≤
        cw_m * (x.length + 1) ^ kw_m := by
      have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      have hq_le : k x.length ≤ cQ * (x.length + 1) ^ kQ := (hk x.length).2
      have hq2 : (k x.length) ^ 2 ≤ cQ ^ 2 * (x.length + 1) ^ (2 * kQ) := by
        have h1 := Nat.pow_le_pow_left hq_le 2
        rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kQ 2] at h1
      have h1pow : 1 ≤ (x.length + 1) ^ (2 * kQ) := Nat.one_le_pow _ _ hn1
      have ht_le : 12 * (300 * (k x.length) ^ 2 + 300) ≤
          (3600 * cQ ^ 2 + 3600) * (x.length + 1) ^ (2 * kQ) := by nlinarith
      have htk_le : 12 * (300 * (k x.length) ^ 2 + 300) * k x.length ≤
          (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ (3 * kQ) := by
        calc 12 * (300 * (k x.length) ^ 2 + 300) * k x.length
            ≤ (3600 * cQ ^ 2 + 3600) * (x.length + 1) ^ (2 * kQ) * (cQ * (x.length + 1) ^ kQ) :=
              Nat.mul_le_mul ht_le hq_le
          _ = (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ (3 * kQ) := by
              rw [show 3 * kQ = 2 * kQ + kQ by ring, Nat.pow_add]; ring
      have h1_kw : 1 ≤ (x.length + 1) ^ kw_m := Nat.one_le_pow _ _ hn1
      have h1_kB : 1 ≤ (x.length + 1) ^ kB := Nat.one_le_pow _ _ hn1
      have htk_kw : 12 * (300 * (k x.length) ^ 2 + 300) * k x.length ≤
          (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ kw_m :=
        htk_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [kw_m]; omega)))
      have hprod_kw : 12 * (300 * (k x.length) ^ 2 + 300) * k x.length *
            (cB * (x.length + 1) ^ kB + 1) ≤
          (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) * (x.length + 1) ^ kw_m := by
        calc 12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1)
            ≤ (3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ (3 * kQ) *
                ((cB + 1) * (x.length + 1) ^ kB) := by
              apply Nat.mul_le_mul htk_le
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.add_le_add_left h1_kB _
          _ = (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) * (x.length + 1) ^ kw_m := by
              dsimp only [kw_m]; rw [Nat.pow_add]; ring
      calc 2 * (12 * (300 * (k x.length) ^ 2 + 300) * k x.length) +
            12 * (300 * (k x.length) ^ 2 + 300) * k x.length * (cB * (x.length + 1) ^ kB + 1) + 1
          ≤ 2 * ((3600 * cQ ^ 2 + 3600) * cQ * (x.length + 1) ^ kw_m) +
              (3600 * cQ ^ 2 + 3600) * cQ * (cB + 1) * (x.length + 1) ^ kw_m +
              2 * (x.length + 1) ^ kw_m := by
              have := Nat.mul_le_mul_left 2 htk_kw
              omega
        _ = cw_m * (x.length + 1) ^ kw_m := by dsimp only [cw_m]; ring
    have hR_iff : ∀ ρ w : Word,
        R (pairWord (pairWord x ρ) w) = true ↔
          ffProtocolCheck V_np queryAt evalFn cw kw x (List.replicate (k x.length) true) (eFn x)
            (List.replicate (cR * (x.length + 1) ^ kR) true)
            (List.replicate (cB * (x.length + 1) ^ kB) true) ρ w = true := by
      intro ρ w
      dsimp only [R, kFn, eFn, tFn]
      simp only [fstWord_pairWord, sndWord_pairWord]
    constructor
    · intro hcomp
      have hc := hSC.1 hcomp
      simp only [List.length_replicate, kFn] at hc
      refine hc.trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp _ fun ρ _ hρ => ?_))
      rw [decide_eq_true_eq] at hρ ⊢
      rcases hρ with ⟨w, hwl, hwok⟩
      exact ⟨w, hwl.trans hmw_le, (hR_iff ρ w).mpr hwok⟩
    · intro hsnd
      have hs := hSC.2 hsnd
      simp only [kFn] at hs
      refine le_trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp _ fun ρ _ hρ => ?_)) hs
      rw [decide_eq_true_eq] at hρ ⊢
      rcases hρ with ⟨π, hpok⟩
      exact ⟨π, (hR_iff ρ π).mp hpok⟩
  let A : AMProofSystem (fun x => !L x) :=
    { prog := prog
      c := c
      k := kProg
      cr := cr
      kr := kr
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        have hc := (hSC_all x).1 hx
        refine hc.trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp _ fun ρ _ hρ => ?_))
        rw [decide_eq_true_eq] at hρ ⊢
        rcases hρ with ⟨π, hlen, hpok⟩
        exact ⟨π, by rw [hR_pair, hpok]⟩
      sound := fun x hx => by
        have hs := (hSC_all x).2 hx
        refine le_trans (Nat.mul_le_mul_left 3 (ff_filter_len_le_of_imp _ fun ρ _ hρ => ?_)) hs
        rw [decide_eq_true_eq] at hρ ⊢
        rcases hρ with ⟨π, hev⟩
        rw [hR_pair] at hev
        exact ⟨π, Option.some.inj hev⟩ }
  refine ⟨A, cw_m, kw_m, fun x hx => ?_⟩
  have hc := (hSC_all x).1 hx
  dsimp only [AMProofSystem.rLen, AMProofSystem.accepts, A]
  refine hc.trans_eq (congrArg (3 * ·) (congrArg List.length (List.filter_congr fun ρ _ => ?_)))
  simp only [decide_eq_decide, beq_iff_eq]
  constructor
  · rintro ⟨π, hlen, hpok⟩; exact ⟨π, hlen, by rw [hR_pair, hpok]⟩
  · rintro ⟨π, hlen, hacc⟩
    rw [hR_pair] at hacc
    exact ⟨π, hlen, Option.some.inj hacc⟩

/-- Under `IsUniformMassNonAdaptiveRSR`, `fun x => !L x` also lies in uniform `InBM_PiP 2`
by Babai–Moran (`AM ⊆ Π₂ᵖ`). -/
theorem feigenbaum_fortnow_uniform_mass_in_PiP2 {L : Word → Bool} {k : Nat → Nat}
    (hNP : InNP L) (hRSR : IsUniformMassNonAdaptiveRSR L k) :
    InBM_PiP 2 (fun x => !L x) :=
  inBM_AM_subset_inBM_PiP2 (feigenbaum_fortnow_uniform_mass_in_AM hNP hRSR)

/-- Under `IsUniformMassNonAdaptiveRSR`, `L` also lies in `InCoNPPoly`. -/
theorem feigenbaum_fortnow_uniform_mass_in_coNPPoly {L : Word → Bool} {k : Nat → Nat}
    (hNP : InNP L) (hRSR : IsUniformMassNonAdaptiveRSR L k) :
    InCoNPPoly L :=
  inCoreAMPoly_implies_inNPPoly (inBM_AM_to_inCoreAMPoly (feigenbaum_fortnow_uniform_mass_in_AM hNP hRSR))

/-- Unconditional instantiation on `parityWord`: the complement `!parityWord` belongs to uniform
`InBM_AM` via `parityWord_isUniformMass2RSR`. -/
theorem parityWord_neg_in_AM : InBM_AM (fun x => !parityWord x) := by
  have hParCore : CorePolyTimeFn (fun u => [parityWord u]) := by
    let step : Bool → Word → Word → Word := fun b acc _ => [xor b (acc.headD false)]
    have hb : CorePolyTimeFn (fun p : Word => [(fstWord p).headD false]) :=
      core_headBool_ff core_fst
    have ha : CorePolyTimeFn (fun p : Word => [(fstWord (sndWord p)).headD false]) :=
      core_headBool_ff (core_fst_of core_snd)
    have hstep : CorePolyTimeFn
        (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_iteBool hb (core_notBit ha) ha).of_eq fun p => by
        dsimp only [step]
        cases (fstWord p).headD false <;> cases (fstWord (sndWord p)).headD false <;> rfl
    have hloop := PNP.HeytingFPBinaryBridge.core_loopBits_bounded core_id (core_const [false]) hstep
      (fun _ acc => acc.length = 1) 1 0
      (fun _ => rfl)
      (fun _ _ acc hacc => ⟨hacc ▸ by simp, by simp [step]⟩)
    have hfold : ∀ (u : Word) (xs : Word) (acc : Bool),
        xs.foldl (fun a b => step b a u) [acc] = [xs.foldl xor acc] := by
      intro u xs
      induction xs with
      | nil => intro acc; rfl
      | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons, step, List.headD_cons]
          have hcomm : xor x acc = xor acc x := by cases x <;> cases acc <;> rfl
          rw [hcomm, ih]
    exact hloop.of_eq fun u => by simpa [parityWord] using hfold u u false
  have hNP : InNP parityWord :=
    inBM_P_implies_inBM_NP ((inBM_P_iff_corePolyTimeFn_singleton parityWord).mpr hParCore)
  exact feigenbaum_fortnow_uniform_mass_in_AM hNP parityWord_isUniformMass2RSR

end ClassicalProtocol

end PNP.FeigenbaumFortnowAMProtocolCore

