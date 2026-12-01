/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantMarionTieredPSpaceBridge
import PNP.LeivantTieredWordRecFPEquiv
import PNP.LeivantMarionTieredPSpaceTier1

/-!
# Depth-First Stack Compiler for Leivant–Marion Tiered Recurrence (`PNP.LeivantMarionTieredPSpaceDFS`)

This module implements the 12-register DFS binary-stack compiler `substDfsProg` and its exact
operational time/space simulation theorem `substDfsProg_run` on top of
`PNP.LeivantMarionTieredPSpaceTier1`, isolating stack invariants and polynomial resource bounds from
the top-level `TieredSubstProg` compiler and Savitch completeness proof in
`PNP.LeivantMarionTieredPSpace`.
-/

set_option autoImplicit false

namespace PNP.LeivantMarionTieredPSpaceDFS

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.BinaryMachine hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.LeivantMarionTieredPSpaceTier1

/-! ## Section 1: Tiered Vector Helpers & Polynomial Bounds -/

/-- Convert a finite vector `Fin m → Word` into a `TierEnv (List.replicate m 1)`. -/
def toTier1Env {m : Nat} (t1 : Fin m → Word) : TierEnv (List.replicate m 1) :=
  fun i => t1 (Fin.cast List.length_replicate i)

/-- Prepend two tier-0 results `(r0, r1)` in front of a parameter vector `t0 : Fin n → Word`. -/
def cons2Env {n : Nat} (r0 r1 : Word) (t0 : Fin n → Word) : Fin (n + 2) → Word :=
  Fin.cons r0 (Fin.cons r1 t0)

private theorem foldl_finRange_cast {a b : Nat} (h : a = b) (f : Fin b → Nat) :
    (List.finRange a).foldl (fun acc i => acc + f (Fin.cast h i)) 0 =
      (List.finRange b).foldl (fun acc i => acc + f i) 0 := by
  subst h; rfl

private theorem finRange_sum_eq_sumWordVec :
    ∀ {m : Nat} (t1 : Fin m → Word),
      (List.finRange m).foldl (fun acc i => acc + (t1 i).length) 0 = sumWordVec t1
  | 0, _ => rfl
  | m + 1, t1 => by
      rw [pspace_foldl_finRange_succ_add m (fun i => (t1 i).length),
        finRange_sum_eq_sumWordVec (fun i => t1 i.succ)]
      rfl

/-- Sum of tier-1 input word lengths under `toTier1Env`. -/
theorem sumTierAll_toTier1Env {m : Nat} (t1 : Fin m → Word) :
    sumTierAll (toTier1Env t1) = sumWordVec t1 := by
  unfold sumTierAll toTier1Env
  rw [foldl_finRange_cast List.length_replicate (fun i : Fin m => (t1 i).length)]
  exact finRange_sum_eq_sumWordVec t1


/-- Every coordinate word length is bounded by `maxWordVec`. -/
theorem le_maxWordVec : ∀ {n : Nat} (t0 : Fin n → Word) (j : Fin n),
    (t0 j).length ≤ maxWordVec t0
  | 0, _, j => Fin.elim0 j
  | _ + 1, t0, j => by
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact Nat.le_max_left _ _
      · exact le_trans (le_maxWordVec (fun i => t0 i.succ) j') (Nat.le_max_right _ _)

/-- Unfold `maxWordVec` on `Fin.cons`. -/
theorem maxWordVec_cons {n : Nat} (w : Word) (v : Fin n → Word) :
    maxWordVec (Fin.cons w v) = max w.length (maxWordVec v) := by
  simp only [maxWordVec, Fin.cons_zero]
  congr 1

/-- `maxWordVec` on `Fin.elim0` vanishes. -/
theorem maxWordVec_elim0 : maxWordVec Fin.elim0 = 0 := rfl

/-- Unfold `maxWordVec` on `cons2Env`. -/
theorem maxWordVec_cons2 {n : Nat} (r0 r1 : Word) (t0 : Fin n → Word) :
    maxWordVec (cons2Env r0 r1 t0) = max r0.length (max r1.length (maxWordVec t0)) := by
  unfold cons2Env
  rw [maxWordVec_cons, maxWordVec_cons]


/-! ## Section 2: Tier-1 Shuttle, DFS Stack Invariants & `substDfsProg_run` -/

private theorem encWordVec_toTier1Env {m : Nat} (t1 : Fin m → Word) :
    encWordVec (toTier1Env t1) = encWordVec t1 := by
  unfold encWordVec
  apply congrArg encWordList
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, toTier1Env, Fin.cast]

/-- Encoded finite word vector length bound in terms of arity and `maxWordVec`. -/
theorem encWordVec_length_le_vec {k : Nat} (v : Fin k → Word) :
    (encWordVec v).length ≤ 2 * k * maxWordVec v + k := by
  have h1 := encWordList_length_le (List.ofFn v)
  rw [List.length_ofFn, maxWordList_ofFn] at h1
  unfold encWordVec
  have h2 : k * (2 * maxWordVec v + 1) = 2 * k * maxWordVec v + k := by ring
  omega

/-- Encoded binary representation of `cons2Env r0 r1 t0`. -/
theorem encWordVec_cons2_eq {n : Nat} (r0 r1 : Word) (t0 : Fin n → Word) :
    encWordVec (cons2Env r0 r1 t0) = encWord r0 ++ encWord r1 ++ encWordVec t0 := by
  simp only [cons2Env, encWordVec_cons, List.append_assoc]

private theorem list_ofFn_reverse_reverse {k : Nat} (v : Fin k → Word) :
    (List.ofFn v).reverse.reverse = List.ofFn v := List.reverse_reverse _

/-- Encoding length is invariant under list reversal. -/
theorem encWordList_reverse_len_eq (xs : List Word) :
    (encWordList xs.reverse).length = (encWordList xs).length := by
  have h1 : ∀ l : List Word, (encWordList l).length = 2 * (l.map List.length).sum + l.length := by
    intro l; induction l with
    | nil => simp [encWordList]
    | cons x xs ih => simp [encWordList_cons, encWord_len, ih]; ring
  rw [h1, h1, List.map_reverse, List.sum_reverse, List.length_reverse]

/-- Maximum word length is bounded by total sum of word lengths. -/
theorem maxWordVec_le_sumWordVec :
    ∀ {m : Nat} (t1 : Fin m → Word), maxWordVec t1 ≤ sumWordVec t1
  | 0, _ => Nat.zero_le 0
  | _ + 1, _ =>
      Nat.max_le.mpr ⟨Nat.le_add_right _ _,
        Nat.le_trans (maxWordVec_le_sumWordVec _) (Nat.le_add_left _ _)⟩

/-- Runs a tier-1 `TieredWordProg (List.replicate m 1) 0` on inputs stored in `sr6` by temporarily
shuttling the `m`-word vector into `sr5`, preserving `sr6..sr10` and `CleanSubstState`. -/
def runTier1FromSr6 (m : Nat) (e : TieredWordProg (List.replicate m 1) 0) : RProg 12 :=
  .seq (popPushN sr6 sr2 sr1 m)
    (.seq (.clear sr1)
      (.seq (popPushN sr2 sr5 sr1 m)
        (.seq (.clear sr1)
          (.seq (compileTier1 e)
            (.seq (popPushN sr5 sr2 sr1 m)
              (.seq (.clear sr1)
                (.seq (popPushN sr2 sr6 sr1 m) (.clear sr1))))))))

/-- Operational time/space correctness of `runTier1FromSr6`. -/
theorem runTier1FromSr6_run {m : Nat} (e : TieredWordProg (List.replicate m 1) 0) :
    ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧
      ∀ (t1 : Fin m → Word) (s : RState 12) (rem6 : Word),
        CleanSubstState s → s sr6 = encWordVec t1 ++ rem6 →
        RRun (runTier1FromSr6 m e) s (outState12 s (evalTiered e (toTier1Env t1)))
          (C * (sumWordVec t1 + 1) ^ D) (M * rtotalLen s + C * (sumWordVec t1 + 1) ^ D) := by
  obtain ⟨M1, C1, D1, hM1, hC1, he1⟩ := compileTier1_run e
  obtain ⟨cL, dL, hcL, hL⟩ := tieredWordProg_poly_bound e
  let D := max D1 (max dL 1)
  let C := C1 + cL + 12 * m + 10
  refine ⟨M1, C, D, hM1, by clear * -; omega, fun t1 s rem6 hsub hs6 => ?_⟩
  have hclean := hsub.1
  have hs5 := hsub.2
  let xs := List.ofFn t1
  have hxs_len : xs.length = m := List.length_ofFn
  have hxs_max : maxWordList xs = maxWordVec t1 := maxWordList_ofFn t1
  have hs6' : s sr6 = encWordList xs ++ rem6 := hs6
  have hs2' : s sr2 = encWordList [] ++ [] := by simp [hclean.2.2.1, encWordList_nil]
  obtain ⟨tmp1, htmp1, hp1⟩ := popPushN_run (by decide : sr6 ≠ sr2) (by decide : sr6 ≠ sr1)
    (by decide : sr2 ≠ sr1) xs rem6 [] [] s hs6' hs2'
  rw [hxs_len, hxs_max, hclean.2.1, List.length_nil, Nat.zero_max, List.append_nil, List.append_nil,
    supd_eq_self12 s hclean.2.1] at hp1
  rw [hxs_max, hclean.2.1, List.length_nil, Nat.zero_max] at htmp1
  let s1 := supd (supd (supd s sr6 rem6) sr2 (encWordList xs.reverse)) sr1 tmp1
  have hcl1 := RRun.clear sr1 s1
  let s2 := supd s1 sr1 []
  have hs2_2 : s2 sr2 = encWordList xs.reverse ++ [] := by simp [s2, s1, supd]
  have hs2_5 : s2 sr5 = encWordList [] ++ [] := by simp [s2, s1, supd, hs5, encWordList_nil]
  obtain ⟨tmp2, htmp2, hp2⟩ := popPushN_run (by decide : sr2 ≠ sr5) (by decide : sr2 ≠ sr1)
    (by decide : sr5 ≠ sr1) xs.reverse [] [] [] s2 hs2_2 hs2_5
  have hs2_1 : s2 sr1 = [] := by simp [s2, supd]
  have hrev_len : xs.reverse.length = m := by rw [List.length_reverse, hxs_len]
  have hs2_cl : supd s2 sr1 [] = s2 := supd_eq_self12 s2 hs2_1
  rw [hrev_len, List.reverse_reverse, maxWordList_reverse, hxs_max, hs2_1, List.length_nil,
    Nat.zero_max, List.append_nil, List.append_nil, hs2_cl] at hp2
  rw [hs2_1, List.length_nil, Nat.zero_max, maxWordList_reverse, hxs_max] at htmp2
  let s3 := supd (supd (supd s2 sr2 []) sr5 (encWordList xs)) sr1 tmp2
  have hcl2 := RRun.clear sr1 s3
  let s4 := supd s3 sr1 []
  have hs4_clean : CleanScratch12 s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s4, s3, s2, s1, supd, hclean.1, hclean.2.2.2.1, hclean.2.2.2.2.1, hclean.2.2.2.2.2]
  have hs4_5 : s4 sr5 = encWordVec (toTier1Env t1) ++ [] := by
    rw [encWordVec_toTier1Env]
    simp [s4, s3, s2, s1, supd, encWordVec, xs]
  have htier := he1 (toTier1Env t1) s4 [] hs4_clean hs4_5
  let res := evalTiered e (toTier1Env t1)
  let s5 := outState12 s4 res
  have hs5_5 : s5 sr5 = encWordList xs ++ [] := by simp [s5, outState12, s4, s3, supd]
  have hs5_2 : s5 sr2 = encWordList [] ++ [] := by
    simp [s5, outState12, s4, s3, s2, supd, encWordList_nil]
  obtain ⟨tmp3, htmp3, hp3⟩ := popPushN_run (by decide : sr5 ≠ sr2) (by decide : sr5 ≠ sr1)
    (by decide : sr2 ≠ sr1) xs [] [] [] s5 hs5_5 hs5_2
  have hs5_1 : s5 sr1 = [] := by simp [s5, outState12, s4, s3, supd]
  have hs5_cl : supd s5 sr1 [] = s5 := supd_eq_self12 s5 hs5_1
  rw [hxs_len, hxs_max, hs5_1, List.length_nil, Nat.zero_max, List.append_nil, List.append_nil,
    hs5_cl] at hp3
  rw [hxs_max, hs5_1, List.length_nil, Nat.zero_max] at htmp3
  let s6 := supd (supd (supd s5 sr5 []) sr2 (encWordList xs.reverse)) sr1 tmp3
  have hcl3 := RRun.clear sr1 s6
  let s7 := supd s6 sr1 []
  have hs7_2 : s7 sr2 = encWordList xs.reverse ++ [] := by simp [s7, s6, supd]
  have hs7_6 : s7 sr6 = encWordList [] ++ rem6 := by
    simp [s7, s6, s5, outState12, s4, s3, s2, s1, supd, encWordList_nil]
  obtain ⟨tmp4, htmp4, hp4⟩ := popPushN_run (by decide : sr2 ≠ sr6) (by decide : sr2 ≠ sr1)
    (by decide : sr6 ≠ sr1) xs.reverse [] [] rem6 s7 hs7_2 hs7_6
  have hs7_1 : s7 sr1 = [] := by simp [s7, supd]
  have hs7_cl : supd s7 sr1 [] = s7 := supd_eq_self12 s7 hs7_1
  rw [hrev_len, List.reverse_reverse, maxWordList_reverse, hxs_max, hs7_1, List.length_nil,
    Nat.zero_max, List.append_nil, hs7_cl] at hp4
  rw [hs7_1, List.length_nil, Nat.zero_max, maxWordList_reverse, hxs_max] at htmp4
  let s8 := supd (supd (supd s7 sr2 []) sr6 (encWordList xs ++ rem6)) sr1 tmp4
  have hcl4 := RRun.clear sr1 s8
  have hfin_eq : supd s8 sr1 [] = outState12 s res := by
    funext i
    by_cases hi0 : i = sr0
    · subst hi0; simp [s8, s7, s6, s5, outState12, s4, s3, s2, s1, supd]
    · by_cases hi1 : i = sr1
      · subst hi1; simp [s8, outState12, supd, hi0, hclean.2.1]
      · by_cases hi2 : i = sr2
        · subst hi2; simp [s8, s7, outState12, supd, hi0, hi1, hclean.2.2.1]
        · by_cases hi5 : i = sr5
          · subst hi5; simp [s8, s7, s6, outState12, supd, hi0, hi1, hi2, hs5]
          · by_cases hi6 : i = sr6
            · subst hi6; simp [s8, outState12, supd, hi0, hi1, hs6', xs]
            · simp [s8, s7, s6, s5, outState12, s4, s3, s2, s1, supd, hi0, hi1, hi2, hi5, hi6]
  rw [hfin_eq] at hcl4
  set L := sumWordVec t1
  have hL_eq : sumTierAll (toTier1Env t1) = L := sumTierAll_toTier1Env t1
  rw [hL_eq] at htier
  have hall := hp1.seq (hcl1.seq (hp2.seq (hcl2.seq (htier.seq (hp3.seq (hcl3.seq (hp4.seq hcl4)))))))
  have hmax_t1 : maxWordVec t1 ≤ L := maxWordVec_le_sumWordVec t1
  have hlen_res : res.length ≤ cL * (L + 1) ^ dL := by
    have h := (hL (toTier1Env t1)).1
    rwa [hL_eq] at h
  have hrev : (encWordList xs.reverse).length = (encWordList xs).length := encWordList_reverse_len_eq xs
  have hs1_len : rtotalLen s1 = rtotalLen s + tmp1.length := by
    rw [rtotalLen_eq_sum12 s1, rtotalLen_eq_sum12 s]
    simp [s1, supd, hs6', hclean.2.1, hclean.2.2.1, List.length_append, hrev]
    clear * -; omega
  have hs2_len : rtotalLen s2 = rtotalLen s := by
    rw [rtotalLen_eq_sum12 s2, rtotalLen_eq_sum12 s]
    simp [s2, s1, supd, hs6', hclean.2.1, hclean.2.2.1, List.length_append, hrev]
    clear * -; omega
  have hs3_len : rtotalLen s3 = rtotalLen s + tmp2.length := by
    rw [rtotalLen_eq_sum12 s3, rtotalLen_eq_sum12 s]
    simp [s3, s2, s1, supd, hs6', hs5, hclean.2.1, hclean.2.2.1, List.length_append]
    clear * -; omega
  have hs4_len : rtotalLen s4 = rtotalLen s := by
    rw [rtotalLen_eq_sum12 s4, rtotalLen_eq_sum12 s]
    simp [s4, s3, s2, s1, supd, hs6', hs5, hclean.2.1, hclean.2.2.1, List.length_append]
    clear * -; omega
  have hs5_len : rtotalLen s5 = rtotalLen s + res.length := by
    rw [rtotalLen_outState12 s4 hs4_clean.1 res, hs4_len]
  have hs6_len : rtotalLen s6 = rtotalLen s + res.length + tmp3.length := by
    rw [rtotalLen_eq_sum12 s6, rtotalLen_eq_sum12 s]
    simp [s6, s5, outState12, s4, s3, s2, s1, supd, hs6', hs5,
      hclean.1, hclean.2.1, hclean.2.2.1, List.length_append, hrev]
    clear * -; omega
  have hs7_len : rtotalLen s7 = rtotalLen s + res.length := by
    rw [rtotalLen_eq_sum12 s7, rtotalLen_eq_sum12 s]
    simp [s7, s6, s5, outState12, s4, s3, s2, s1, supd, hs6', hs5,
      hclean.1, hclean.2.1, hclean.2.2.1, List.length_append, hrev]
    clear * -; omega
  have hs8_len : rtotalLen s8 = rtotalLen s + res.length + tmp4.length := by
    rw [rtotalLen_eq_sum12 s8, rtotalLen_eq_sum12 s]
    simp [s8, s7, s6, s5, outState12, s4, s3, s2, s1, supd, hs6', hs5,
      hclean.1, hclean.2.1, hclean.2.2.1, List.length_append]
    clear * -; omega
  have hm_c1 : C1 * (L + 1) ^ D1 ≤ C1 * (L + 1) ^ D :=
    pspace_poly_mono_deg (Nat.le_max_left D1 (max dL 1))
  have hm_cL : cL * (L + 1) ^ dL ≤ cL * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_left dL 1) (Nat.le_max_right D1 (max dL 1)))
  have hd1 : 1 ≤ D := le_trans (Nat.le_max_right dL 1) (Nat.le_max_right D1 (max dL 1))
  have hpow1 : L + 1 ≤ (L + 1) ^ D := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos L) hd1
  have hpow0 : 1 ≤ (L + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hm_le : m ≤ m * (L + 1) ^ D := Nat.le_mul_of_pos_right m hpow0
  have hMle : rtotalLen s ≤ M1 * rtotalLen s := Nat.le_mul_of_pos_left (rtotalLen s) hM1
  have hCadd : C * (L + 1) ^ D =
      C1 * (L + 1) ^ D + cL * (L + 1) ^ D + 12 * (m * (L + 1) ^ D) + 10 * (L + 1) ^ D := by
    dsimp only [C]; ring
  change RRun (runTier1FromSr6 m e) s (outState12 s res)
    (C * (L + 1) ^ D) (M1 * rtotalLen s + C * (L + 1) ^ D)
  refine hall.mono (by clear * - hm_c1 hm_le hpow0 hCadd; omega) ?_
  simp only [Nat.max_le]
  rw [hs1_len, hs2_len, hs3_len, hs4_len, hs5_len, hs6_len, hs7_len, hs8_len, hCadd]
  clear * - hMle hpow0 hpow1 hmax_t1 hlen_res hm_c1 hm_cL htmp1 htmp2 htmp3 htmp4
  omega

/-- Linear-in-exponent bound `n ≤ 2 ^ n`. -/
theorem self_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := self_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]
      omega

/-- Polynomial bound `c * (x + 1) ^ d ≤ 2 ^ ((c + d + 1) * (x + 1))`. -/
theorem poly_le_exp2 (c d x : Nat) :
    c * (x + 1) ^ d ≤ 2 ^ ((c + d + 1) * (x + 1)) := by
  have hc : c ≤ 2 ^ c := self_le_two_pow c
  have hx : x + 1 ≤ 2 ^ (x + 1) := self_le_two_pow (x + 1)
  have hpow : (x + 1) ^ d ≤ 2 ^ (d * (x + 1)) := by
    calc (x + 1) ^ d ≤ (2 ^ (x + 1)) ^ d := Nat.pow_le_pow_left hx d
      _ = 2 ^ ((x + 1) * d) := (Nat.pow_mul 2 (x + 1) d).symm
      _ = 2 ^ (d * (x + 1)) := by rw [Nat.mul_comm]
  have hmul : c * (x + 1) ^ d ≤ 2 ^ (c + d * (x + 1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hc hpow
  have hexp : c + d * (x + 1) ≤ (c + d + 1) * (x + 1) := by
    have h1 : 1 ≤ x + 1 := Nat.succ_pos x
    nlinarith
  exact le_trans hmul (Nat.pow_le_pow_right (by decide) hexp)

/-- Collapse `2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1)`. -/
theorem two_pow_add_two_pow (a b : Nat) :
    2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by
  have ha : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (Nat.le_max_left a b)
  have hb : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (Nat.le_max_right a b)
  rw [Nat.pow_succ]
  omega

/-- Collapse `2 ^ a + K ≤ 2 ^ (a + K + 1)`. -/
theorem two_pow_add_const_le {a K : Nat} :
    2 ^ a + K ≤ 2 ^ (a + K + 1) := by
  have hK : K ≤ 2 ^ K := self_le_two_pow K
  have h1 : 2 ^ a + K ≤ 2 ^ a + 2 ^ K := Nat.add_le_add_left hK (2 ^ a)
  have h2 := two_pow_add_two_pow a K
  have h3 : max a K + 1 ≤ a + K + 1 := by omega
  exact le_trans h1 (le_trans h2 (Nat.pow_le_pow_right (by decide) h3))

/-- Polynomial output-length bound specification for a tier-1/tier-0 program. -/
def PolyOutSpec {m n : Nat} (f : (Fin m → Word) → (Fin n → Word) → Word) : Prop :=
  ∃ c d : Nat, 1 ≤ c ∧ ∀ t1 t0, (f t1 t0).length ≤ c * (sumWordVec t1 + 1) ^ d + maxWordVec t0

/-- Polynomial output-length bound specification for a tuple of subprograms. -/
def PolyVecOutSpec {m n k : Nat}
    (fv : (Fin m → Word) → (Fin n → Word) → Fin k → Word) : Prop :=
  ∃ c d : Nat, 1 ≤ c ∧
    ∀ t1 t0, maxWordVec (fv t1 t0) ≤ c * (sumWordVec t1 + 1) ^ d + maxWordVec t0

/-- Register-machine operational specification placing output word in `sr0`. -/
def PolyRRunSpec {m n : Nat} (P : RProg 12)
    (f : (Fin m → Word) → (Fin n → Word) → Word) : Prop :=
  ∃ M cT cS dT dS : Nat, 1 ≤ M ∧ 1 ≤ cT ∧ 1 ≤ cS ∧
    ∀ (t1 : Fin m → Word) (t0 : Fin n → Word) (s : RState 12) (rem6 rem7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ rem6 → s sr7 = encWordVec t0 ++ rem7 →
      RRun P s (outState12 s (f t1 t0))
        (2 ^ (cT * (sumWordVec t1 + 1) ^ dT))
        (M * rtotalLen s + cS * (sumWordVec t1 + 1) ^ dS * (maxWordVec t0 + 1))

/-- Register-machine operational specification pushing vector frames onto `sr7`. -/
def PolyVecRRunSpec {m n k : Nat} (P : RProg 12)
    (fv : (Fin m → Word) → (Fin n → Word) → Fin k → Word) : Prop :=
  ∃ M cT cS dT dS : Nat, 1 ≤ M ∧ 1 ≤ cT ∧ 1 ≤ cS ∧
    ∀ (t1 : Fin m → Word) (t0 : Fin n → Word) (s : RState 12) (rem6 rem7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ rem6 → s sr7 = encWordVec t0 ++ rem7 →
      RRun P s (supd s sr7 (encWordVec (fv t1 t0) ++ s sr7))
        (2 ^ (cT * (sumWordVec t1 + 1) ^ dT))
        (M * rtotalLen s + cS * (sumWordVec t1 + 1) ^ dS * (maxWordVec t0 + 1))

/-- Copies frames `0 .. k - 1` from `sr7` onto `sr10` in reversed push order. -/
private def dupArgsSr7 : Nat → RProg 12
  | 0 => .nop
  | k + 1 =>
      .seq (dupArgsSr7 k) (.seq (fetchFrameR sr7 k) (.seq (.pushFrame sr0 sr10) (.clear sr0)))

/-- Duplicates the top `n` frames of `sr7` (`encWordVec t0`) right on top of `sr7`. -/
private def dupTopSr7 (n : Nat) : RProg 12 :=
  .seq (dupArgsSr7 n) (.seq (popPushN sr10 sr7 sr1 n) (.clear sr1))

private theorem list_ofFn_castLE_succ {n k : Nat} (t0 : Fin n → Word) (hk : k + 1 ≤ n) :
    List.ofFn (fun i : Fin (k + 1) => t0 (Fin.castLE hk i)) =
      List.ofFn (fun i : Fin k => t0 (Fin.castLE (Nat.le_of_succ_le hk) i)) ++
        [t0 ⟨k, hk⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    by_cases hi : i < k
    · have hk_lt : i < (List.ofFn fun j : Fin k =>
          t0 (Fin.castLE (Nat.le_of_succ_le hk) j)).length := by simp [hi]
      simp only [List.getElem_append_left hk_lt, List.getElem_ofFn]
      rfl
    · have hieq : i = k := by omega
      subst hieq
      have hk_le : (List.ofFn fun j : Fin i =>
          t0 (Fin.castLE (Nat.le_of_succ_le hk) j)).length ≤ i := by simp
      rw [List.getElem_append_right hk_le, List.getElem_ofFn]
      simp [List.length_ofFn]

private theorem list_ofFn_castLE_eq {n : Nat} (t0 : Fin n → Word) :
    List.ofFn (fun i : Fin n => t0 (Fin.castLE le_rfl i)) = List.ofFn t0 := by
  apply List.ext_getElem <;> simp

private theorem maxWordList_le_of_mem :
    ∀ {xs : List Word} {B : Nat}, (∀ w ∈ xs, w.length ≤ B) → maxWordList xs ≤ B
  | [], _, _ => Nat.zero_le _
  | _ :: _, _, h => Nat.max_le.mpr ⟨h _ List.mem_cons_self,
      maxWordList_le_of_mem (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

private theorem dupArgsSr7_run {n : Nat} (t0 : Fin n → Word) (rem7 : Word) :
    ∀ (k : Nat) (hk : k ≤ n) (s : RState 12),
      CleanSubstState s → s sr7 = encWordVec t0 ++ rem7 →
      RRun (dupArgsSr7 k) s
        (supd s sr10 (encWordList (List.ofFn (fun i : Fin k =>
          t0 (Fin.castLE hk i))).reverse ++ s sr10))
        (k * (4 * k + 8))
        (rtotalLen s + 2 * k * maxWordVec t0 + k + 5 * maxWordVec t0 + 6)
  | 0, _, s, _, _ => by
      simp only [dupArgsSr7, List.ofFn_zero, List.reverse_nil, encWordList_nil,
        List.nil_append, supd_eq_self12 s rfl, Nat.zero_mul, Nat.add_zero]
      exact (RRun.nop s).mono le_rfl (by omega)
  | k + 1, hk, s, hsub, hs7 => by
      have hk0 : k ≤ n := Nat.le_of_succ_le hk
      have hih := dupArgsSr7_run t0 rem7 k hk0 s hsub hs7
      let pref := List.ofFn (fun i : Fin k => t0 (Fin.castLE hk0 i))
      let s1 := supd s sr10 (encWordList pref.reverse ++ s sr10)
      have hclean := hsub.1
      have hs1_clean : CleanScratch12 s1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [s1, supd, hclean.1, hclean.2.1, hclean.2.2.1, hclean.2.2.2.1,
            hclean.2.2.2.2.1, hclean.2.2.2.2.2]
      let xs := List.ofFn t0
      have hs1_7 : s1 sr7 = encWordList xs ++ rem7 := by
        simpa only [s1, supd_ne12 _ (by decide : sr7 ≠ sr10), encWordVec, xs] using hs7
      have hk_lt : k < xs.length := by simpa [xs, List.length_ofFn] using hk
      have hfet := fetchFrameR_run (by decide : sr7 ≠ sr0) (by decide : sr7 ≠ sr1)
        (by decide : sr7 ≠ sr2) xs rem7 k hk_lt s1 hs1_7
        hs1_clean.1 hs1_clean.2.1 hs1_clean.2.2.1
      have hget : xs[k] = t0 ⟨k, hk⟩ := by simp [xs]
      rw [hget] at hfet
      let w := t0 ⟨k, hk⟩
      let s2 := outState12 s1 w
      have hpf := RRun.pushFrame (by decide : sr0 ≠ sr10) s2
      have hs2_0 : s2 sr0 = w := supd_self12 _ _ _
      have hs2_10 : s2 sr10 = encWordList pref.reverse ++ s sr10 := by
        simp [s2, outState12, s1, supd]
      rw [hs2_0, hs2_10] at hpf
      let s3 := supd s2 sr10 (encWord w ++ encWordList pref.reverse ++ s sr10)
      have hpf' : RRun (.pushFrame sr0 sr10) s2 s3 1 (rtotalLen s2 + 2 * w.length + 1) := by
        simpa only [s3, List.append_assoc] using hpf
      have hcl := RRun.clear sr0 s3
      have hfin_eq : supd s3 sr0 [] =
          supd s sr10 (encWordList (List.ofFn (fun i : Fin (k + 1) =>
            t0 (Fin.castLE hk i))).reverse ++ s sr10) := by
        rw [list_ofFn_castLE_succ t0 hk, List.reverse_append, List.reverse_singleton,
          List.singleton_append, encWordList_cons]
        funext i
        by_cases hi10 : i = sr10
        · subst hi10; simp [s3, supd, w, pref, List.append_assoc]
        · by_cases hi0 : i = sr0
          · subst hi0; simp [s3, supd, hclean.1]
          · simp [s3, s2, outState12, s1, supd, hi10, hi0]
      rw [hfin_eq] at hcl
      have hw_le : w.length ≤ maxWordVec t0 := le_maxWordVec t0 ⟨k, hk⟩
      have hpref_len : (encWordList pref.reverse).length ≤ 2 * k * maxWordVec t0 + k := by
        rw [encWordList_reverse_len_eq]
        have h1 := encWordList_length_le pref
        have hplen : pref.length = k := by simp [pref]
        have hpmax : maxWordList pref ≤ maxWordVec t0 := by
          refine maxWordList_le_of_mem ?_
          intro z hz
          simp only [pref, List.mem_ofFn] at hz
          rcases hz with ⟨j, hzj⟩
          rw [← hzj]
          exact le_maxWordVec t0 _
        rw [hplen] at h1
        have h2 : k * (2 * maxWordList pref + 1) ≤ 2 * k * maxWordVec t0 + k := by
          have := Nat.mul_le_mul_left k (by omega : 2 * maxWordList pref + 1 ≤ 2 * maxWordVec t0 + 1)
          have hring : k * (2 * maxWordVec t0 + 1) = 2 * k * maxWordVec t0 + k := by ring
          omega
        exact le_trans h1 h2
      have hs1_len : rtotalLen s1 ≤ rtotalLen s + (encWordList pref.reverse).length := by
        rw [rtotalLen_eq_sum12 s1, rtotalLen_eq_sum12 s]
        simp [s1, supd, List.length_append]
        clear * -; omega
      have hs2_len : rtotalLen s2 = rtotalLen s1 + w.length :=
        rtotalLen_outState12 s1 hs1_clean.1 w
      have hs3_len : rtotalLen s3 ≤ rtotalLen s2 + 2 * w.length + 1 := by
        have ha := rtotalLen_supd_eq s2 sr10 (encWord w ++ encWordList pref.reverse ++ s sr10)
        rw [hs2_10] at ha
        simp only [List.length_append, encWord_len] at ha
        change rtotalLen s3 + ((encWordList pref.reverse).length + (s sr10).length) =
          rtotalLen s2 + (2 * w.length + 1 + (encWordList pref.reverse).length + (s sr10).length) at ha
        clear * - ha; omega
      have hmax_xs : maxWordList (List.ofFn t0) = maxWordVec t0 := maxWordList_ofFn t0
      rw [hmax_xs] at hfet
      have hall := hih.seq (hfet.seq (hpf'.seq hcl))
      have htim : k * (4 * k + 8) + (4 * k + 5 + (1 + 1)) ≤ (k + 1) * (4 * (k + 1) + 8) := by
        have hring : (k + 1) * (4 * (k + 1) + 8) = k * (4 * k + 8) + 8 * k + 12 := by ring
        omega
      refine hall.mono htim ?_
      simp only [Nat.max_le]
      have h2mul : 2 * (k + 1) * maxWordVec t0 = 2 * k * maxWordVec t0 + 2 * maxWordVec t0 := by ring
      clear * - hw_le hpref_len hs1_len hs2_len hs3_len h2mul
      omega

private theorem dupTopSr7_run {n : Nat} (t0 : Fin n → Word) (s : RState 12) (rem7 : Word)
    (hsub : CleanSubstState s) (hs7 : s sr7 = encWordVec t0 ++ rem7) :
    RRun (dupTopSr7 n) s (supd s sr7 (encWordVec t0 ++ s sr7))
      (n * (4 * n + 8) + 2 * n + 1)
      (rtotalLen s + (2 * n + 9) * maxWordVec t0 + n + 7) := by
  have hd := dupArgsSr7_run t0 rem7 n le_rfl s hsub hs7
  rw [list_ofFn_castLE_eq] at hd
  let xs := List.ofFn t0
  let s1 := supd s sr10 (encWordList xs.reverse ++ s sr10)
  have hclean := hsub.1
  have hs1_10 : s1 sr10 = encWordList xs.reverse ++ s sr10 := supd_self12 _ _ _
  have hs1_7 : s1 sr7 = encWordList [] ++ s sr7 := by
    simp [s1, supd, encWordList_nil]
  have hp := popPushN_run (by decide : sr10 ≠ sr7) (by decide : sr10 ≠ sr1)
    (by decide : sr7 ≠ sr1) xs.reverse (s sr10) [] (s sr7) s1 hs1_10 hs1_7
  rcases hp with ⟨tmpW, htmpW, hp⟩
  have hxs_len : xs.length = n := List.length_ofFn
  have hxs_max : maxWordList xs = maxWordVec t0 := maxWordList_ofFn t0
  have hs1_1 : s1 sr1 = [] := by simp [s1, supd, hclean.2.1]
  have hs1_cl : supd s1 sr1 [] = s1 := supd_eq_self12 s1 hs1_1
  rw [List.length_reverse, hxs_len, List.reverse_reverse, maxWordList_reverse, hxs_max,
    List.append_nil, hs1_1, List.length_nil, Nat.zero_max, hs1_cl] at hp
  rw [hs1_1, List.length_nil, Nat.zero_max, maxWordList_reverse, hxs_max] at htmpW
  let s2 := supd (supd (supd s1 sr10 (s sr10)) sr7 (encWordList xs ++ s sr7)) sr1 tmpW
  have hcl := RRun.clear sr1 s2
  have hfin_eq : supd s2 sr1 [] = supd s sr7 (encWordVec t0 ++ s sr7) := by
    funext i
    by_cases hi1 : i = sr1
    · subst hi1; simp [s2, supd, hclean.2.1]
    · by_cases hi7 : i = sr7
      · subst hi7; simp [s2, s1, supd, encWordVec, xs]
      · by_cases hi10 : i = sr10
        · subst hi10; simp [s2, supd]
        · simp [s2, s1, supd, hi1, hi7, hi10]
  rw [hfin_eq] at hcl
  have hs1_len : rtotalLen s1 = rtotalLen s + (encWordList xs.reverse).length := by
    rw [rtotalLen_eq_sum12 s1, rtotalLen_eq_sum12 s]
    simp [s1, supd, List.length_append]
    clear * -; omega
  have henc_le : (encWordList xs.reverse).length ≤ 2 * n * maxWordVec t0 + n := by
    rw [encWordList_reverse_len_eq]
    exact encWordVec_length_le_vec t0
  have hs2_len : rtotalLen s2 = rtotalLen s + (encWordList xs).length + tmpW.length := by
    rw [rtotalLen_eq_sum12 s2, rtotalLen_eq_sum12 s]
    simp [s2, s1, supd, hclean.2.1, List.length_append]
    clear * -; omega
  have henc_le2 : (encWordList xs).length ≤ 2 * n * maxWordVec t0 + n := by
    exact encWordVec_length_le_vec t0
  have hring : (2 * n + 9) * maxWordVec t0 =
      2 * n * maxWordVec t0 + 9 * maxWordVec t0 := by ring
  refine (hd.seq (hp.seq hcl)).mono le_rfl ?_
  simp only [Nat.max_le]
  rw [hs1_len, hs2_len, hring]
  clear * - henc_le henc_le2 htmpW
  omega

/-- Abstract DFS execution stack frame for compiling `TieredSubstProg.substRec`. -/
private inductive DfsFrame (n : Nat) where
  | eval (w : Word) (t0 : Fin n → Word)
  | waitR1 (b : Bool) (ws : Word) (t0 : Fin n → Word)
  | combine (b : Bool) (ws : Word) (t0 : Fin n → Word)

private def frameWeight {n : Nat} : DfsFrame n → Nat
  | .eval w _ => 6 * 2 ^ w.length - 3
  | .waitR1 _ ws _ => 6 * 2 ^ ws.length - 1
  | .combine _ _ _ => 1

private def dfsMeasure {n : Nat} (stk : List (DfsFrame n)) : Nat :=
  (stk.map frameWeight).sum

private def frameLevel {n : Nat} : DfsFrame n → Nat
  | .eval w _ => w.length
  | .waitR1 _ ws _ => ws.length + 1
  | .combine _ ws _ => ws.length + 1

private def tailResExpect {n : Nat} : List (DfsFrame n) → List Nat
  | [] => []
  | .eval _ _ :: rest => tailResExpect rest
  | .waitR1 _ _ _ :: rest => tailResExpect rest
  | .combine _ ws _ :: rest => ws.length :: tailResExpect rest

private def stkResExpect {n : Nat} (D_w : Nat) : List (DfsFrame n) → List Nat
  | [] => [D_w]
  | .eval _ _ :: rest => tailResExpect rest
  | .waitR1 _ ws _ :: rest => ws.length :: tailResExpect rest
  | .combine _ ws _ :: rest => ws.length :: ws.length :: tailResExpect rest

private def StackTailWF {n : Nat} (D_w Psub B0 : Nat) : Nat → List (DfsFrame n) → Prop
  | _, [] => True
  | _, .eval _ _ :: _ => False
  | minL, .waitR1 _ ws t0 :: rest =>
      minL ≤ ws.length + 1 ∧ ws.length + 1 ≤ D_w ∧
        maxWordVec t0 ≤ (D_w - (ws.length + 1)) * Psub + B0 ∧
        StackTailWF D_w Psub B0 (ws.length + 2) rest
  | minL, .combine _ ws t0 :: rest =>
      minL ≤ ws.length + 1 ∧ ws.length + 1 ≤ D_w ∧
        maxWordVec t0 ≤ (D_w - (ws.length + 1)) * Psub + B0 ∧
        StackTailWF D_w Psub B0 (ws.length + 2) rest

private def StackWF {n : Nat} (D_w Psub B0 : Nat) : List (DfsFrame n) → Prop
  | [] => True
  | .eval w t0 :: rest =>
      w.length ≤ D_w ∧ maxWordVec t0 ≤ (D_w - w.length) * Psub + B0 ∧
        StackTailWF D_w Psub B0 (w.length + 1) rest
  | f :: rest => StackTailWF D_w Psub B0 0 (f :: rest)

private theorem stackTailWF_len {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (minL : Nat) (stk : List (DfsFrame n)),
      minL ≤ D_w + 1 → StackTailWF D_w Psub B0 minL stk → minL + stk.length ≤ D_w + 1
  | minL, [], hmin, _ => by simpa using hmin
  | _, .eval _ _ :: _, _, hf => False.elim hf
  | minL, .waitR1 _ ws _ :: rest, _, ⟨h1, h2, _, hrest⟩ => by
      have ih := stackTailWF_len D_w Psub B0 (ws.length + 2) rest (by omega) hrest
      simp only [List.length_cons]
      omega
  | minL, .combine _ ws _ :: rest, _, ⟨h1, h2, _, hrest⟩ => by
      have ih := stackTailWF_len D_w Psub B0 (ws.length + 2) rest (by omega) hrest
      simp only [List.length_cons]
      omega

private theorem stackWF_len {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (stk : List (DfsFrame n)), StackWF D_w Psub B0 stk → stk.length ≤ D_w + 1
  | [], _ => Nat.zero_le _
  | .eval w _ :: rest, ⟨h1, _, hrest⟩ => by
      have ih := stackTailWF_len D_w Psub B0 (w.length + 1) rest (by omega) hrest
      simp only [List.length_cons]
      omega
  | .waitR1 b ws t0 :: rest, h => by
      simpa using stackTailWF_len D_w Psub B0 0 (.waitR1 b ws t0 :: rest) (Nat.zero_le _) h
  | .combine b ws t0 :: rest, h => by
      simpa using stackTailWF_len D_w Psub B0 0 (.combine b ws t0 :: rest) (Nat.zero_le _) h

private theorem stackTailWF_mono {n : Nat} {D_w Psub B0 a b : Nat} {stk : List (DfsFrame n)}
    (hab : a ≤ b) (h : StackTailWF D_w Psub B0 b stk) : StackTailWF D_w Psub B0 a stk := by
  cases stk with
  | nil => trivial
  | cons f rest =>
      cases f with
      | eval => exact h
      | waitR1 _ _ _ => exact ⟨le_trans hab h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      | combine _ _ _ => exact ⟨le_trans hab h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private def dfsStepPure {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word) :
    List (DfsFrame n) × List Word → List (DfsFrame n) × List Word
  | ([], rs) => ([], rs)
  | (.eval [] t0 :: rest, rs) => (rest, fBase t1 t0 :: rs)
  | (.eval (b :: ws) t0 :: rest, rs) =>
      (.eval ws ((if b then f1f else f0f) t1 t0) :: .waitR1 b ws t0 :: rest, rs)
  | (.waitR1 b ws t0 :: rest, rs) =>
      (.eval ws ((if b then f1t else f0t) t1 t0) :: .combine b ws t0 :: rest, rs)
  | (.combine b _ t0 :: rest, r1 :: r0 :: rs) =>
      (rest, (if b then fStep1 else fStep0) t1 (cons2Env r0 r1 t0) :: rs)
  | (stk, rs) => (stk, rs)

private def dfsEvalFuel {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word) :
    Nat → List (DfsFrame n) → List Word → List Word
  | 0, _, rs => rs
  | _ + 1, [], rs => rs
  | K + 1, stk, rs =>
      let p := dfsStepPure t1 fBase f0f f0t f1f f1t fStep0 fStep1 (stk, rs)
      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K p.1 p.2

private def stackSr7 {n : Nat} : List (DfsFrame n) → Word
  | [] => []
  | .eval _ t0 :: rest => encWordVec t0 ++ stackSr7 rest
  | .waitR1 _ _ t0 :: rest => encWordVec t0 ++ stackSr7 rest
  | .combine _ _ t0 :: rest => encWordVec t0 ++ stackSr7 rest

private def stackSr8 {n : Nat} : List (DfsFrame n) → Word
  | [] => []
  | .eval _ _ :: rest => [true] ++ stackSr8 rest
  | .waitR1 b _ _ :: rest => [false, false, b] ++ stackSr8 rest
  | .combine b _ _ :: rest => [false, true, b] ++ stackSr8 rest

private def stackSr9 {n : Nat} : List (DfsFrame n) → Word
  | [] => []
  | .eval w _ :: rest => encWord w ++ stackSr9 rest
  | .waitR1 _ ws _ :: rest => encWord ws ++ stackSr9 rest
  | .combine _ _ _ :: rest => stackSr9 rest

/-- Push `sr0` onto frame stack `sr10` and clear `sr0`. -/
def pushSr0ToSr10 : RProg 12 :=
  .seq (.pushFrame sr0 sr10) (.clear sr0)

/-- Discard top `k` frames from `sr7` via scratch registers `sr2` and `sr1`. -/
def popDiscardSr7 (k : Nat) : RProg 12 :=
  .seq (popPushN sr7 sr2 sr1 k) (.seq (.clear sr2) (.clear sr1))

private def pop2Sr10ToSr7 : RProg 12 :=
  .seq (popPushN sr10 sr7 sr1 2) (.clear sr1)

private def dfsStepEval (n : Nat) (pBase p0f p1f : RProg 12) : RProg 12 :=
  .popFrame sr9 sr0 .nop
    (.popBit sr0
      (.seq pBase (.seq pushSr0ToSr10 (popDiscardSr7 n)))
      (.seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p0f (pushConstR sr8 [true, false, false, false])))))
      (.seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p1f (pushConstR sr8 [true, false, false, true]))))))

private def dfsStepWaitR1 (p0t p1t : RProg 12) : RProg 12 :=
  .popBit sr8 .nop
    (.seq p0t (pushConstR sr8 [true, false, true, false]))
    (.seq p1t (pushConstR sr8 [true, false, true, true]))

private def dfsStepCombineArm (n : Nat) (pStep : RProg 12) : RProg 12 :=
  .seq pop2Sr10ToSr7 (.seq pStep (.seq pushSr0ToSr10 (popDiscardSr7 (n + 2))))

private def dfsStepCombine (n : Nat) (pStep0 pStep1 : RProg 12) : RProg 12 :=
  .popBit sr8 .nop (dfsStepCombineArm n pStep0) (dfsStepCombineArm n pStep1)

private def substDfsLoop (n : Nat) (pBase p0f p0t p1f p1t pStep0 pStep1 : RProg 12) : RProg 12 :=
  .whilePop sr8
    (.popBit sr8 .nop (dfsStepWaitR1 p0t p1t) (dfsStepCombine n pStep0 pStep1))
    (dfsStepEval n pBase p0f p1f)

/-- Compiles a `TieredSubstProg.substRec` node into an `RProg 12` stack-based DFS machine. -/
def substDfsProg (n : Nat) (pDrv pBase p0f p0t p1f p1t pStep0 pStep1 : RProg 12) : RProg 12 :=
  .seq (.pushFrame sr8 sr10)
    (.seq (.clear sr8)
      (.seq (.pushFrame sr9 sr10)
        (.seq (.clear sr9)
          (.seq pDrv
            (.seq (.pushFrame sr0 sr9)
              (.seq (.clear sr0)
                (.seq (.pushBit sr8 true)
                  (.seq (dupTopSr7 n)
                    (.seq (substDfsLoop n pBase p0f p0t p1f p1t pStep0 pStep1)
                      (.popFrame sr10 sr0 .nop
                        (.popFrame sr10 sr9 .nop
                          (.popFrame sr10 sr8 .nop .nop))))))))))))

/-- Generic structural binary recurrence evaluator parameterized by pure step functions. -/
def evalRecGen {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word) :
    Word → (Fin n → Word) → Word
  | [], t0 => fBase t1 t0
  | false :: ws, t0 =>
      let r0 := evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f0f t1 t0)
      let r1 := evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f0t t1 t0)
      fStep0 t1 (cons2Env r0 r1 t0)
  | true :: ws, t0 =>
      let r0 := evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f1f t1 t0)
      let r1 := evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f1t t1 t0)
      fStep1 t1 (cons2Env r0 r1 t0)

private theorem frameWeight_pos {n : Nat} (f : DfsFrame n) : 1 ≤ frameWeight f := by
  cases f with
  | eval w _ =>
      have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by decide)
      simp only [frameWeight]; omega
  | waitR1 _ ws _ =>
      have h1 : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
      simp only [frameWeight]; omega
  | combine _ _ _ => exact le_rfl

private theorem dfsMeasure_eq_zero_iff {n : Nat} :
    ∀ stk : List (DfsFrame n), dfsMeasure stk = 0 ↔ stk = []
  | [] => by simp [dfsMeasure]
  | f :: rest => by
      have hf := frameWeight_pos f
      simp only [dfsMeasure, List.map_cons, List.sum_cons]
      constructor
      · intro h; omega
      · intro h; cases h

private theorem dfsMeasure_step_eval_cons {n : Nat} (b : Bool) (ws : Word)
    (t0 t0' : Fin n → Word) (rest : List (DfsFrame n)) :
    dfsMeasure (.eval ws t0' :: .waitR1 b ws t0 :: rest) + 1 =
      dfsMeasure (.eval (b :: ws) t0 :: rest) := by
  simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight, List.length_cons,
    Nat.pow_succ]
  have h1 : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
  omega

private theorem dfsMeasure_step_waitR1 {n : Nat} (b : Bool) (ws : Word)
    (t0 t0' : Fin n → Word) (rest : List (DfsFrame n)) :
    dfsMeasure (.eval ws t0' :: .combine b ws t0 :: rest) + 1 =
      dfsMeasure (.waitR1 b ws t0 :: rest) := by
  simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight]
  have h1 : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
  omega

private theorem dfsEvalFuel_nil {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word) :
    ∀ K rs, dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K [] rs = rs
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem dfsEvalFuel_mono {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word) :
    ∀ (K : Nat) (stk : List (DfsFrame n)) (rs : List Word),
      dfsMeasure stk ≤ K →
      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 (K + 1) stk rs =
        dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K stk rs
  | 0, stk, rs, hK => by
      have h0 : dfsMeasure stk = 0 := by omega
      rcases (dfsMeasure_eq_zero_iff stk).mp h0 with rfl
      simp [dfsEvalFuel]
  | K + 1, [], rs, _ => by simp [dfsEvalFuel]
  | K + 1, .eval [] t0 :: rest, rs, hK => by
      simp only [dfsEvalFuel, dfsStepPure]
      have h1 : dfsMeasure rest ≤ K := by
        simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight, List.length_nil,
          Nat.pow_zero] at hK
        change 3 + dfsMeasure rest ≤ K + 1 at hK
        omega
      exact dfsEvalFuel_mono t1 fBase f0f f0t f1f f1t fStep0 fStep1 K rest _ h1
  | K + 1, .eval (b :: ws) t0 :: rest, rs, hK => by
      simp only [dfsEvalFuel, dfsStepPure]
      have hm := dfsMeasure_step_eval_cons b ws t0 ((if b then f1f else f0f) t1 t0) rest
      have h1 : dfsMeasure (.eval ws ((if b then f1f else f0f) t1 t0) ::
          .waitR1 b ws t0 :: rest) ≤ K := by omega
      exact dfsEvalFuel_mono t1 fBase f0f f0t f1f f1t fStep0 fStep1 K _ _ h1
  | K + 1, .waitR1 b ws t0 :: rest, rs, hK => by
      simp only [dfsEvalFuel, dfsStepPure]
      have hm := dfsMeasure_step_waitR1 b ws t0 ((if b then f1t else f0t) t1 t0) rest
      have h1 : dfsMeasure (.eval ws ((if b then f1t else f0t) t1 t0) ::
          .combine b ws t0 :: rest) ≤ K := by omega
      exact dfsEvalFuel_mono t1 fBase f0f f0t f1f f1t fStep0 fStep1 K _ _ h1
  | K + 1, .combine b ws t0 :: rest, rs, hK => by
      cases rs with
      | nil => dsimp only [dfsEvalFuel, dfsStepPure]
      | cons r1 rs' =>
          cases rs' with
          | nil => dsimp only [dfsEvalFuel, dfsStepPure]
          | cons r0 rs'' =>
              simp only [dfsEvalFuel, dfsStepPure]
              have h1 : dfsMeasure rest ≤ K := by
                simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight] at hK
                change 1 + dfsMeasure rest ≤ K + 1 at hK
                omega
              exact dfsEvalFuel_mono t1 fBase f0f f0t f1f f1t fStep0 fStep1 K rest _ h1

private theorem dfsEvalFuel_ge {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word)
    {K K' : Nat} (stk : List (DfsFrame n)) (rs : List Word)
    (hK : dfsMeasure stk ≤ K) (hKK' : K ≤ K') :
    dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K' stk rs =
      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K stk rs := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKK'
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact (dfsEvalFuel_mono t1 fBase f0f f0t f1f f1t fStep0 fStep1 (K + d) stk rs
        (le_trans hK (Nat.le_add_right K d))).trans (ih (Nat.le_add_right K d))

private theorem dfsEvalFuel_eval {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word) :
    ∀ (w : Word) (t0 : Fin n → Word) (rest : List (DfsFrame n)) (rs : List Word),
      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1
        (dfsMeasure (.eval w t0 :: rest)) (.eval w t0 :: rest) rs =
      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 (dfsMeasure rest) rest
        (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 w t0 :: rs)
  | [], t0, rest, rs => by
      have hm : dfsMeasure (.eval [] t0 :: rest) = dfsMeasure rest + 3 := by
        simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight, List.length_nil,
          Nat.pow_zero]; omega
      rw [hm]
      simp only [dfsEvalFuel, dfsStepPure, evalRecGen]
      exact dfsEvalFuel_ge t1 fBase f0f f0t f1f f1t fStep0 fStep1 rest _
        le_rfl (by omega)
  | b :: ws, t0, rest, rs => by
      have hm1 := dfsMeasure_step_eval_cons b ws t0 ((if b then f1f else f0f) t1 t0) rest
      have hne0 : ∃ k, dfsMeasure (.eval (b :: ws) t0 :: rest) = k + 1 :=
        ⟨dfsMeasure (.eval ws ((if b then f1f else f0f) t1 t0) ::
          .waitR1 b ws t0 :: rest), hm1.symm⟩
      rcases hne0 with ⟨k1, hk1⟩
      rw [hk1]
      simp only [dfsEvalFuel, dfsStepPure]
      have hk1' : k1 = dfsMeasure (.eval ws ((if b then f1f else f0f) t1 t0) ::
          .waitR1 b ws t0 :: rest) := by omega
      rw [hk1', dfsEvalFuel_eval t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws
        ((if b then f1f else f0f) t1 t0) (.waitR1 b ws t0 :: rest) rs]
      have hm2 := dfsMeasure_step_waitR1 b ws t0 ((if b then f1t else f0t) t1 t0) rest
      rw [← hm2]
      simp only [dfsEvalFuel, dfsStepPure]
      rw [dfsEvalFuel_eval t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws
        ((if b then f1t else f0t) t1 t0) (.combine b ws t0 :: rest) _]
      have hm3 : dfsMeasure (.combine b ws t0 :: rest) = dfsMeasure rest + 1 := by
        simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight]; omega
      rw [hm3]
      cases b <;> simp only [dfsEvalFuel, dfsStepPure, evalRecGen, Bool.false_eq_true, ↓reduceIte]

private def ResMatch (D_w Psub Pstep Pbase B0 : Nat) {n : Nat}
    (stk : List (DfsFrame n)) (rs : List Word) : Prop :=
  List.Forall₂ (fun (r : Word) (l : Nat) =>
    l ≤ D_w ∧ r.length ≤ l * Pstep + Pbase + D_w * Psub + B0) rs (stkResExpect D_w stk)

/-- Register state matching predicate for `substDfsLoop` across DFS configurations. -/
private def DfsState {m n : Nat} (t1 : Fin m → Word) (rem6 origTail7 base10 : Word)
    (stk : List (DfsFrame n)) (rs : List Word) (s : RState 12) : Prop :=
  CleanSubstState s ∧
  s sr6 = encWordVec t1 ++ rem6 ∧
  s sr7 = stackSr7 stk ++ origTail7 ∧
  s sr8 = stackSr8 stk ∧
  s sr9 = stackSr9 stk ∧
  s sr10 = encWordList rs ++ base10

private theorem stackSr8_length_le {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (stk : List (DfsFrame n)), StackWF D_w Psub B0 stk →
      (stackSr8 stk).length ≤ 3 * (D_w + 1) := by
  intro stk hwf
  have hlen : (stackSr8 stk).length ≤ 3 * stk.length := by
    clear * -
    induction stk with
    | nil => simp [stackSr8]
    | cons f rest ih =>
        cases f <;> simp only [stackSr8, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢ <;> omega
  have hstk := stackWF_len D_w Psub B0 stk hwf
  omega

private theorem stackTailWF_sr9_le {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (minL : Nat) (stk : List (DfsFrame n)),
      StackTailWF D_w Psub B0 minL stk →
      (stackSr9 stk).length ≤ stk.length * (2 * D_w + 1)
  | _, [], _ => by simp [stackSr9]
  | _, .eval _ _ :: _, hf => False.elim hf
  | _, .waitR1 _ ws _ :: rest, ⟨_, h2, _, hrest⟩ => by
      have ih := stackTailWF_sr9_le D_w Psub B0 (ws.length + 2) rest hrest
      simp only [stackSr9, List.length_append, encWord_len, List.length_cons]
      have hmul : (rest.length + 1) * (2 * D_w + 1) = rest.length * (2 * D_w + 1) + (2 * D_w + 1) := by
        ring
      omega
  | _, .combine _ ws _ :: rest, ⟨_, h2, _, hrest⟩ => by
      have ih := stackTailWF_sr9_le D_w Psub B0 (ws.length + 2) rest hrest
      simp only [stackSr9, List.length_cons]
      have hmul : (rest.length + 1) * (2 * D_w + 1) = rest.length * (2 * D_w + 1) + (2 * D_w + 1) := by
        ring
      omega

private theorem stackSr9_length_le {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (stk : List (DfsFrame n)), StackWF D_w Psub B0 stk →
      (stackSr9 stk).length ≤ (D_w + 1) * (2 * D_w + 1) := by
  intro stk hwf
  have hstk := stackWF_len D_w Psub B0 stk hwf
  have hmul : ∀ k, k ≤ D_w + 1 → k * (2 * D_w + 1) ≤ (D_w + 1) * (2 * D_w + 1) :=
    fun _ hk => Nat.mul_le_mul_right _ hk
  cases stk with
  | nil => simp [stackSr9]
  | cons f rest =>
      cases f with
      | eval w t0 =>
          rcases hwf with ⟨h1, _, hrest⟩
          have ih := stackTailWF_sr9_le D_w Psub B0 (w.length + 1) rest hrest
          simp only [stackSr9, List.length_append, encWord_len]
          simp only [List.length_cons] at hstk
          have hb := hmul (rest.length + 1) hstk
          have hring : (rest.length + 1) * (2 * D_w + 1) =
              rest.length * (2 * D_w + 1) + (2 * D_w + 1) := by ring
          omega
      | waitR1 b ws t0 =>
          have h1 := stackTailWF_sr9_le D_w Psub B0 0 (.waitR1 b ws t0 :: rest) hwf
          exact le_trans h1 (hmul _ hstk)
      | combine b ws t0 =>
          have h1 := stackTailWF_sr9_le D_w Psub B0 0 (.combine b ws t0 :: rest) hwf
          exact le_trans h1 (hmul _ hstk)

private theorem stackTailWF_sr7_le {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (minL : Nat) (stk : List (DfsFrame n)),
      StackTailWF D_w Psub B0 minL stk →
      (stackSr7 stk).length ≤ stk.length * (2 * n * (D_w * Psub + B0) + n)
  | _, [], _ => by simp [stackSr7]
  | _, .eval _ _ :: _, hf => False.elim hf
  | _, .waitR1 _ ws t0 :: rest, ⟨_, h2, h3, hrest⟩ => by
      have ih := stackTailWF_sr7_le D_w Psub B0 (ws.length + 2) rest hrest
      have henc := encWordVec_length_le_vec t0
      have hmax : maxWordVec t0 ≤ D_w * Psub + B0 :=
        le_trans h3 (Nat.add_le_add_right (Nat.mul_le_mul_right Psub (Nat.sub_le _ _)) _)
      have henc' : (encWordVec t0).length ≤ 2 * n * (D_w * Psub + B0) + n := by
        have := Nat.mul_le_mul_left (2 * n) hmax
        omega
      simp only [stackSr7, List.length_append, List.length_cons]
      have hmul : (rest.length + 1) * (2 * n * (D_w * Psub + B0) + n) =
          rest.length * (2 * n * (D_w * Psub + B0) + n) + (2 * n * (D_w * Psub + B0) + n) := by
        ring
      omega
  | _, .combine _ ws t0 :: rest, ⟨_, h2, h3, hrest⟩ => by
      have ih := stackTailWF_sr7_le D_w Psub B0 (ws.length + 2) rest hrest
      have henc := encWordVec_length_le_vec t0
      have hmax : maxWordVec t0 ≤ D_w * Psub + B0 :=
        le_trans h3 (Nat.add_le_add_right (Nat.mul_le_mul_right Psub (Nat.sub_le _ _)) _)
      have henc' : (encWordVec t0).length ≤ 2 * n * (D_w * Psub + B0) + n := by
        have := Nat.mul_le_mul_left (2 * n) hmax
        omega
      simp only [stackSr7, List.length_append, List.length_cons]
      have hmul : (rest.length + 1) * (2 * n * (D_w * Psub + B0) + n) =
          rest.length * (2 * n * (D_w * Psub + B0) + n) + (2 * n * (D_w * Psub + B0) + n) := by
        ring
      omega

private theorem stackSr7_length_le {n : Nat} (D_w Psub B0 : Nat) :
    ∀ (stk : List (DfsFrame n)), StackWF D_w Psub B0 stk →
      (stackSr7 stk).length ≤ (D_w + 1) * (2 * n * (D_w * Psub + B0) + n) := by
  intro stk hwf
  have hstk := stackWF_len D_w Psub B0 stk hwf
  have hmul : ∀ k, k ≤ D_w + 1 →
      k * (2 * n * (D_w * Psub + B0) + n) ≤ (D_w + 1) * (2 * n * (D_w * Psub + B0) + n) :=
    fun _ hk => Nat.mul_le_mul_right _ hk
  cases stk with
  | nil => simp [stackSr7]
  | cons f rest =>
      cases f with
      | eval w t0 =>
          rcases hwf with ⟨_, h2, hrest⟩
          have ih := stackTailWF_sr7_le D_w Psub B0 (w.length + 1) rest hrest
          have henc := encWordVec_length_le_vec t0
          have hmax : maxWordVec t0 ≤ D_w * Psub + B0 :=
            le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_right Psub (Nat.sub_le _ _)) _)
          have henc' : (encWordVec t0).length ≤ 2 * n * (D_w * Psub + B0) + n := by
            have := Nat.mul_le_mul_left (2 * n) hmax
            omega
          simp only [stackSr7, List.length_append]
          simp only [List.length_cons] at hstk
          have hb := hmul (rest.length + 1) hstk
          have hring : (rest.length + 1) * (2 * n * (D_w * Psub + B0) + n) =
              rest.length * (2 * n * (D_w * Psub + B0) + n) +
                (2 * n * (D_w * Psub + B0) + n) := by ring
          omega
      | waitR1 b ws t0 =>
          have h1 := stackTailWF_sr7_le D_w Psub B0 0 (.waitR1 b ws t0 :: rest) hwf
          exact le_trans h1 (hmul _ hstk)
      | combine b ws t0 =>
          have h1 := stackTailWF_sr7_le D_w Psub B0 0 (.combine b ws t0 :: rest) hwf
          exact le_trans h1 (hmul _ hstk)

private theorem encWordList_resMatch_le (D_w Psub Pstep Pbase B0 : Nat) {n : Nat}
    (stk : List (DfsFrame n)) (rs : List Word)
    (hwf : StackWF D_w Psub B0 stk)
    (hres : ResMatch D_w Psub Pstep Pbase B0 stk rs) :
    (encWordList rs).length ≤
      (D_w + 2) * (2 * (D_w * Pstep + Pbase + D_w * Psub + B0) + 1) := by
  have hlen_exp : (stkResExpect D_w stk).length ≤ D_w + 2 := by
    have hstk := stackWF_len D_w Psub B0 stk hwf
    have htail : ∀ l : List (DfsFrame n), (tailResExpect l).length ≤ l.length := by
      intro l; induction l with
      | nil => simp [tailResExpect]
      | cons g rest ih => cases g <;> simp only [tailResExpect, List.length_cons] <;> omega
    cases stk with
    | nil => simp [stkResExpect]
    | cons f rest =>
        have ht := htail rest
        cases f <;> simp only [stkResExpect, List.length_cons] at hstk ⊢ <;> omega
  have hlen_rs : rs.length = (stkResExpect D_w stk).length := hres.length_eq
  have hmax_rs : maxWordList rs ≤ D_w * Pstep + Pbase + D_w * Psub + B0 := by
    refine maxWordList_le_of_mem ?_
    intro r hr
    obtain ⟨l, hlD, hrl⟩ : ∃ l : Nat, l ≤ D_w ∧ r.length ≤ l * Pstep + Pbase + D_w * Psub + B0 := by
      clear * - hres hr
      unfold ResMatch at hres
      generalize stkResExpect D_w stk = es at hres
      induction hres with
      | nil => cases hr
      | cons ha _ ih =>
          rcases List.mem_cons.mp hr with rfl | htl
          · exact ⟨_, ha.1, ha.2⟩
          · exact ih htl
    have hmul : l * Pstep ≤ D_w * Pstep := Nat.mul_le_mul_right Pstep hlD
    omega
  have h1 := encWordList_length_le rs
  have h2 := Nat.mul_le_mul (by omega : rs.length ≤ D_w + 2)
    (by omega : 2 * maxWordList rs + 1 ≤ 2 * (D_w * Pstep + Pbase + D_w * Psub + B0) + 1)
  exact le_trans h1 h2

private theorem dfsState_rtotalLen {m n : Nat} (t1 : Fin m → Word) (rem6 origTail7 base10 : Word)
    (stk : List (DfsFrame n)) (rs : List Word) (s : RState 12)
    (hs : DfsState t1 rem6 origTail7 base10 stk rs s) :
    rtotalLen s = (encWordVec t1 ++ rem6).length + origTail7.length + base10.length +
      (stackSr7 stk).length + (stackSr8 stk).length + (stackSr9 stk).length +
      (encWordList rs).length := by
  rcases hs with ⟨⟨hc, h5⟩, h6, h7, h8, h9, h10⟩
  rw [rtotalLen_eq_sum12 s, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    hc.2.2.2.2.2, h5, h6, h7, h8, h9, h10]
  simp only [List.length_nil, List.length_append]
  omega

/-- Operational correctness of `pushSr0ToSr10`. -/
theorem pushSr0ToSr10_run (s : RState 12) (w : Word) (h0 : s sr0 = []) :
    RRun pushSr0ToSr10 (outState12 s w) (supd s sr10 (encWord w ++ s sr10)) 2
      (rtotalLen s + 3 * w.length + 1) := by
  let s1 := outState12 s w
  have hpf := RRun.pushFrame (by decide : sr0 ≠ sr10) s1
  have hs1_0 : s1 sr0 = w := supd_self12 _ _ _
  have hs1_10 : s1 sr10 = s sr10 := by simp [s1, outState12, supd]
  rw [hs1_0, hs1_10, rtotalLen_outState12 s h0 w] at hpf
  let s2 := supd s1 sr10 (encWord w ++ s sr10)
  have hcl := RRun.clear sr0 s2
  have hs2_eq : supd s2 sr0 [] = supd s sr10 (encWord w ++ s sr10) := by
    dsimp only [s2, s1, outState12]
    rw [supd_comm12 _ (by decide : sr0 ≠ sr10), supd_idem12,
      supd_eq_self12 _ (by rw [supd_ne12 _ (by decide), h0])]
  rw [hs2_eq] at hcl
  have hs2_len : rtotalLen s2 ≤ rtotalLen s + 3 * w.length + 1 := by
    have ha := rtotalLen_supd_eq s1 sr10 (encWord w ++ s sr10)
    change rtotalLen s2 + (s1 sr10).length = rtotalLen s1 + (encWord w ++ s sr10).length at ha
    rw [hs1_10, rtotalLen_outState12 s h0 w, List.length_append, encWord_len] at ha
    clear * - ha; omega
  exact (hpf.seq hcl).mono le_rfl (Nat.max_le.mpr ⟨by clear * -; omega, hs2_len⟩)

/-- Operational correctness of `popDiscardSr7`. -/
theorem popDiscardSr7_run (k : Nat) (xs : List Word) (rem7 : Word) (s : RState 12)
    (hlen : xs.length = k) (h1 : s sr1 = []) (h2 : s sr2 = [])
    (h7 : s sr7 = encWordList xs ++ rem7) :
    RRun (popDiscardSr7 k) s (supd s sr7 rem7) (2 * k + 2)
      (rtotalLen s + 5 * maxWordList xs + 1) := by
  have h2' : s sr2 = encWordList [] ++ [] := by simpa [encWordList_nil] using h2
  obtain ⟨tmpW, htmpW, hp⟩ := popPushN_run (by decide : sr7 ≠ sr2) (by decide : sr7 ≠ sr1)
    (by decide : sr2 ≠ sr1) xs rem7 [] [] s h7 h2'
  have hs_cl : supd s sr1 [] = s := supd_eq_self12 s h1
  rw [hlen, h1, List.length_nil, Nat.zero_max, List.append_nil, List.append_nil, hs_cl] at hp
  rw [h1, List.length_nil, Nat.zero_max] at htmpW
  let s1 := supd (supd (supd s sr7 rem7) sr2 (encWordList xs.reverse)) sr1 tmpW
  have hcl2 := RRun.clear sr2 s1
  let s2 := supd s1 sr2 []
  have hcl1 := RRun.clear sr1 s2
  have hfin_eq : supd s2 sr1 [] = supd s sr7 rem7 := by
    funext i
    by_cases hi1 : i = sr1
    · subst hi1; simp [s2, supd, h1]
    · by_cases hi2 : i = sr2
      · subst hi2; simp [s2, supd, h2]
      · by_cases hi7 : i = sr7
        · subst hi7; simp [s2, s1, supd]
        · simp [s2, s1, supd, hi1, hi2, hi7]
  rw [hfin_eq] at hcl1
  have hs1_len : rtotalLen s1 ≤ rtotalLen s + tmpW.length := by
    let sa := supd s sr7 rem7
    let sb := supd sa sr2 (encWordList xs.reverse)
    have ha := rtotalLen_supd_eq s sr7 rem7
    have hb := rtotalLen_supd_eq sa sr2 (encWordList xs.reverse)
    have hc := rtotalLen_supd_eq sb sr1 tmpW
    have hsa_2 : sa sr2 = [] := by simp [sa, supd, h2]
    have hsb_1 : sb sr1 = [] := by simp [sb, sa, supd, h1]
    change rtotalLen sa + (s sr7).length = rtotalLen s + rem7.length at ha
    change rtotalLen sb + (sa sr2).length = rtotalLen sa + (encWordList xs.reverse).length at hb
    change rtotalLen s1 + (sb sr1).length = rtotalLen sb + tmpW.length at hc
    rw [h7, List.length_append] at ha
    rw [hsa_2, List.length_nil, Nat.add_zero, encWordList_reverse_len_eq] at hb
    rw [hsb_1, List.length_nil, Nat.add_zero] at hc
    clear * - ha hb hc; omega
  have hs2_len : rtotalLen s2 ≤ rtotalLen s + tmpW.length :=
    le_trans (rtotalLen_supd_clear s1 sr2) hs1_len
  refine (hp.seq (hcl2.seq hcl1)).mono le_rfl ?_
  simp only [Nat.max_le]
  clear * - hs1_len hs2_len htmpW; omega

private theorem pop2Sr10ToSr7_run (r1 r0 : Word) (rem10 rem7 : Word) (s : RState 12)
    (h1 : s sr1 = []) (h7 : s sr7 = rem7)
    (h10 : s sr10 = encWord r1 ++ encWord r0 ++ rem10) :
    RRun pop2Sr10ToSr7 s (supd (supd s sr10 rem10) sr7 (encWord r0 ++ encWord r1 ++ rem7)) 5
      (rtotalLen s + 5 * max r1.length r0.length + 1) := by
  have h10' : s sr10 = encWordList [r1, r0] ++ rem10 := by
    simpa [encWordList_cons, encWordList_nil, List.append_assoc] using h10
  have h7' : s sr7 = encWordList [] ++ rem7 := by simpa [encWordList_nil] using h7
  obtain ⟨tmpW, htmpW, hp⟩ := popPushN_run (by decide : sr10 ≠ sr7) (by decide : sr10 ≠ sr1)
    (by decide : sr7 ≠ sr1) [r1, r0] rem10 [] rem7 s h10' h7'
  have hs_cl : supd s sr1 [] = s := supd_eq_self12 s h1
  have hmax : maxWordList [r1, r0] = max r1.length r0.length := by simp [maxWordList]
  rw [List.length_cons, List.length_singleton, List.reverse_cons, List.reverse_singleton,
    List.singleton_append, List.append_nil, h1, List.length_nil, Nat.zero_max, hs_cl, hmax] at hp
  rw [h1, List.length_nil, Nat.zero_max, hmax] at htmpW
  let s1 := supd (supd (supd s sr10 rem10) sr7 (encWordList [r0, r1] ++ rem7)) sr1 tmpW
  have hcl := RRun.clear sr1 s1
  have hfin_eq : supd s1 sr1 [] =
      supd (supd s sr10 rem10) sr7 (encWord r0 ++ encWord r1 ++ rem7) := by
    funext i
    by_cases hi1 : i = sr1
    · subst hi1; simp [s1, supd, h1]
    · by_cases hi7 : i = sr7
      · subst hi7; simp [s1, supd, encWordList_cons, encWordList_nil, List.append_assoc]
      · by_cases hi10 : i = sr10
        · subst hi10; simp [s1, supd]
        · simp [s1, supd, hi1, hi7, hi10]
  rw [hfin_eq] at hcl
  have hs1_len : rtotalLen s1 ≤ rtotalLen s + tmpW.length := by
    let sa := supd s sr10 rem10
    let sb := supd sa sr7 (encWordList [r0, r1] ++ rem7)
    have ha := rtotalLen_supd_eq s sr10 rem10
    have hb := rtotalLen_supd_eq sa sr7 (encWordList [r0, r1] ++ rem7)
    have hc := rtotalLen_supd_eq sb sr1 tmpW
    have hsa_7 : sa sr7 = rem7 := by simp [sa, supd, h7]
    have hsb_1 : sb sr1 = [] := by simp [sb, sa, supd, h1]
    change rtotalLen sa + (s sr10).length = rtotalLen s + rem10.length at ha
    change rtotalLen sb + (sa sr7).length = rtotalLen sa + (encWordList [r0, r1] ++ rem7).length at hb
    change rtotalLen s1 + (sb sr1).length = rtotalLen sb + tmpW.length at hc
    rw [h10] at ha
    rw [hsa_7] at hb
    rw [hsb_1, List.length_nil, Nat.add_zero] at hc
    simp only [encWordList_cons, encWordList_nil, List.length_append, encWord_len,
      List.append_nil] at ha hb
    clear * - ha hb hc; omega
  refine (hp.seq hcl).mono le_rfl ?_
  simp only [Nat.max_le]
  clear * - hs1_len htmpW; omega

private theorem dfsStep_eval_nil_run {m n : Nat} (pBase p0f p1f : RProg 12)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (t1 : Fin m → Word) (t0 : Fin n → Word) (rem6 origTail7 base10 : Word)
    (rest : List (DfsFrame n)) (rs : List Word) (s : RState 12)
    (hsub : CleanSubstState s) (h6 : s sr6 = encWordVec t1 ++ rem6)
    (h7 : s sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7)
    (h8 : s sr8 = stackSr8 rest) (h9 : s sr9 = encWord [] ++ stackSr9 rest)
    (h10 : s sr10 = encWordList rs ++ base10)
    {M_b T_b A_b : Nat}
    (hb : RRun pBase (supd s sr9 (stackSr9 rest))
      (outState12 (supd s sr9 (stackSr9 rest)) (fBase t1 t0))
      T_b (M_b * rtotalLen (supd s sr9 (stackSr9 rest)) + A_b)) :
    let res := fBase t1 t0
    ∃ s', DfsState t1 rem6 origTail7 base10 rest (res :: rs) s' ∧
      RRun (dfsStepEval n pBase p0f p1f) s s' (T_b + 2 * n + 6)
        (max (rtotalLen s) (max (M_b * rtotalLen s + A_b)
          (rtotalLen s + 3 * res.length + 5 * maxWordVec t0 + 3))) := by
  intro res
  have hclean := hsub.1
  let s1 := supd s sr9 (stackSr9 rest)
  have hb' : RRun pBase s1 (outState12 s1 res) T_b (M_b * rtotalLen s1 + A_b) := hb
  have hs1_0 : s1 sr0 = [] := by simp [s1, supd, hclean.1]
  have hs1_cl0 : supd s1 sr0 [] = s1 := supd_eq_self12 s1 hs1_0
  have hps := pushSr0ToSr10_run s1 res hs1_0
  let s2 := supd s1 sr10 (encWord res ++ s1 sr10)
  have hs2_1 : s2 sr1 = [] := by simp [s2, s1, supd, hclean.2.1]
  have hs2_2 : s2 sr2 = [] := by simp [s2, s1, supd, hclean.2.2.1]
  have hs2_7 : s2 sr7 = encWordList (List.ofFn t0) ++ (stackSr7 rest ++ origTail7) := by
    simp [s2, s1, supd, encWordVec, h7, List.append_assoc]
  have hpd := popDiscardSr7_run n (List.ofFn t0) (stackSr7 rest ++ origTail7) s2
    List.length_ofFn hs2_1 hs2_2 hs2_7
  let sFin := supd s2 sr7 (stackSr7 rest ++ origTail7)
  have hfin_dfs : DfsState t1 rem6 origTail7 base10 rest (res :: rs) sFin := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sFin, s2, s1];
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.1]
    · dsimp only [sFin, s2, s1];
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.1]
    · dsimp only [sFin, s2, s1];
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.1]
    · dsimp only [sFin, s2, s1];
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.1]
    · dsimp only [sFin, s2, s1];
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.1]
    · dsimp only [sFin, s2, s1];
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.2]
    · dsimp only [sFin, s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hsub.2]
    · dsimp only [sFin, s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h6]
    · dsimp only [sFin]; exact supd_self12 _ _ _
    · dsimp only [sFin, s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h8]
    · dsimp only [sFin, s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
    · dsimp only [sFin, s2, s1]
      rw [supd_ne12 _ (by decide), supd_self12, supd_ne12 _ (by decide), h10, encWordList_cons, List.append_assoc]
  refine ⟨sFin, hfin_dfs, ?_⟩
  have hs1_len : rtotalLen s1 ≤ rtotalLen s := by
    have ha := rtotalLen_supd_eq s sr9 (stackSr9 rest)
    change rtotalLen s1 + (s sr9).length = rtotalLen s + (stackSr9 rest).length at ha
    rw [h9, List.length_append, encWord_len] at ha
    clear * - ha; omega
  have hs2_len : rtotalLen s2 ≤ rtotalLen s + 2 * res.length + 1 := by
    have ha := rtotalLen_supd_eq s1 sr10 (encWord res ++ s1 sr10)
    change rtotalLen s2 + (s1 sr10).length = rtotalLen s1 + (encWord res ++ s1 sr10).length at ha
    rw [List.length_append, encWord_len] at ha
    clear * - ha hs1_len; omega
  have hmax_xs : maxWordList (List.ofFn t0) = maxWordVec t0 := maxWordList_ofFn t0
  rw [hmax_xs] at hpd
  have hbody := hb'.seq (hps.seq hpd)
  have hpb := RRun.popBitNil
    (pN := .seq pBase (.seq pushSr0ToSr10 (popDiscardSr7 n)))
    (p0 := .seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
      (.seq p0f (pushConstR sr8 [true, false, false, false])))))
    (p1 := .seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
      (.seq p1f (pushConstR sr8 [true, false, false, true])))))
    (s := s1) hs1_0 hbody
  have hpb' : RRun (.popBit sr0
      (.seq pBase (.seq pushSr0ToSr10 (popDiscardSr7 n)))
      (.seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p0f (pushConstR sr8 [true, false, false, false])))))
      (.seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p1f (pushConstR sr8 [true, false, false, true]))))))
      (supd s1 sr0 []) sFin (T_b + (2 + (2 * n + 2)) + 1)
      (max (rtotalLen s1) (max (M_b * rtotalLen s1 + A_b)
        (max (rtotalLen s1 + 3 * res.length + 1) (rtotalLen s2 + 5 * maxWordVec t0 + 1)))) := by
    rw [hs1_cl0]; exact hpb
  have hstep := RRun.popFrameOk (by decide : sr9 ≠ sr0) h9 (pE := .nop) hpb'
  refine hstep.mono (by clear * -; omega) ?_
  simp only [Nat.max_le]
  have hm : M_b * rtotalLen s1 ≤ M_b * rtotalLen s := Nat.mul_le_mul_left M_b hs1_len
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact le_trans hs1_len (le_max_left _ _)
  · exact le_trans (Nat.add_le_add_right hm A_b) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by clear * - hs1_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (by clear * - hs2_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem dfsStep_eval_cons_run {m n : Nat} (pBase p0f p1f : RProg 12)
    (f0f f1f : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (t1 : Fin m → Word) (b : Bool) (ws : Word) (t0 : Fin n → Word)
    (rem6 origTail7 base10 : Word) (rest : List (DfsFrame n)) (rs : List Word) (s : RState 12)
    (hsub : CleanSubstState s) (h6 : s sr6 = encWordVec t1 ++ rem6)
    (h7 : s sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7)
    (h8 : s sr8 = stackSr8 rest) (h9 : s sr9 = encWord (b :: ws) ++ stackSr9 rest)
    (h10 : s sr10 = encWordList rs ++ base10)
    {M_f T_f A_f : Nat}
    (hf :
      let sPre := supd s sr9 (encWord ws ++ encWord ws ++ stackSr9 rest)
      let nxt := (if b then f1f else f0f) t1 t0
      RRun (if b then p1f else p0f) sPre (supd sPre sr7 (encWordVec nxt ++ sPre sr7))
        T_f (M_f * rtotalLen sPre + A_f)) :
    let nxt := (if b then f1f else f0f) t1 t0
    ∃ s', DfsState t1 rem6 origTail7 base10 (.eval ws nxt :: .waitR1 b ws t0 :: rest) rs s' ∧
      RRun (dfsStepEval n pBase p0f p1f) s s' (T_f + 9)
        (max (rtotalLen s) (max (M_f * (rtotalLen s + 2 * ws.length + 1) + A_f)
          (rtotalLen s + 5 * ws.length + 2 * n * maxWordVec nxt + n + 5))) := by
  intro nxt
  have hclean := hsub.1
  let s1 := supd (supd s sr9 (stackSr9 rest)) sr0 (b :: ws)
  let s2 := supd s1 sr0 ws
  have hs2_eq : s2 = supd (supd s sr9 (stackSr9 rest)) sr0 ws := by
    dsimp only [s2, s1]; rw [supd_idem12]
  have hs2_0 : s2 sr0 = ws := supd_self12 _ _ _
  have hs2_9 : s2 sr9 = stackSr9 rest := by
    dsimp only [s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
  have hpf1 := RRun.pushFrame (by decide : sr0 ≠ sr9) s2
  rw [hs2_0, hs2_9] at hpf1
  let s3 := supd s2 sr9 (encWord ws ++ stackSr9 rest)
  have hs3_0 : s3 sr0 = ws := by
    dsimp only [s3]; rw [supd_ne12 _ (by decide), hs2_0]
  have hs3_9 : s3 sr9 = encWord ws ++ stackSr9 rest := supd_self12 _ _ _
  have hpf2 := RRun.pushFrame (by decide : sr0 ≠ sr9) s3
  rw [hs3_0, hs3_9] at hpf2
  let s4 := supd s3 sr9 (encWord ws ++ (encWord ws ++ stackSr9 rest))
  have hcl0 := RRun.clear sr0 s4
  let sPre := supd s sr9 (encWord ws ++ encWord ws ++ stackSr9 rest)
  have hsPre_eq : supd s4 sr0 [] = sPre := by
    dsimp only [sPre, s4, s3]
    rw [hs2_eq, supd_comm12 _ (by decide : sr0 ≠ sr9), supd_idem12,
      supd_comm12 _ (by decide : sr0 ≠ sr9), supd_idem12, supd_idem12,
      supd_eq_self12 _ (by rw [supd_ne12 _ (by decide), hclean.1]), List.append_assoc]
  rw [hsPre_eq] at hcl0
  have hf' : RRun (if b then p1f else p0f) sPre (supd sPre sr7 (encWordVec nxt ++ sPre sr7))
      T_f (M_f * rtotalLen sPre + A_f) := hf
  let s5 := supd sPre sr7 (encWordVec nxt ++ sPre sr7)
  have hs1_len : rtotalLen s1 ≤ rtotalLen s + ws.length := by
    let s1a := supd s sr9 (stackSr9 rest)
    have ha := rtotalLen_supd_eq s sr9 (stackSr9 rest)
    have hb := rtotalLen_supd_eq s1a sr0 (b :: ws)
    have hs1a_0 : s1a sr0 = [] := by dsimp only [s1a]; rw [supd_ne12 _ (by decide), hclean.1]
    change rtotalLen s1a + (s sr9).length = rtotalLen s + (stackSr9 rest).length at ha
    change rtotalLen s1 + (s1a sr0).length = rtotalLen s1a + (b :: ws).length at hb
    rw [h9, List.length_append, encWord_len, List.length_cons] at ha
    rw [hs1a_0, List.length_nil, Nat.add_zero, List.length_cons] at hb
    clear * - ha hb; omega
  have hs2_len : rtotalLen s2 ≤ rtotalLen s + ws.length := by
    have ha := rtotalLen_supd_eq s1 sr0 ws
    have hs1_0 : s1 sr0 = b :: ws := supd_self12 _ _ _
    change rtotalLen s2 + (s1 sr0).length = rtotalLen s1 + ws.length at ha
    rw [hs1_0, List.length_cons] at ha
    clear * - ha hs1_len; omega
  have hs3_len : rtotalLen s3 ≤ rtotalLen s + 3 * ws.length + 1 := by
    have ha := rtotalLen_supd_eq s2 sr9 (encWord ws ++ stackSr9 rest)
    change rtotalLen s3 + (s2 sr9).length = rtotalLen s2 + (encWord ws ++ stackSr9 rest).length at ha
    rw [hs2_9, List.length_append, encWord_len] at ha
    clear * - ha hs2_len; omega
  have hs4_len : rtotalLen s4 ≤ rtotalLen s + 5 * ws.length + 2 := by
    have ha := rtotalLen_supd_eq s3 sr9 (encWord ws ++ (encWord ws ++ stackSr9 rest))
    change rtotalLen s4 + (s3 sr9).length =
      rtotalLen s3 + (encWord ws ++ (encWord ws ++ stackSr9 rest)).length at ha
    rw [hs3_9] at ha
    simp only [List.length_append, encWord_len] at ha
    clear * - ha hs3_len; omega
  have hsPre_len : rtotalLen sPre ≤ rtotalLen s + 2 * ws.length + 1 := by
    have ha := rtotalLen_supd_eq s sr9 (encWord ws ++ encWord ws ++ stackSr9 rest)
    change rtotalLen sPre + (s sr9).length =
      rtotalLen s + (encWord ws ++ encWord ws ++ stackSr9 rest).length at ha
    rw [h9] at ha
    simp only [List.length_append, encWord_len, List.length_cons] at ha
    clear * - ha; omega
  have hs5_len : rtotalLen s5 ≤ rtotalLen s + 2 * ws.length + 1 + (encWordVec nxt).length := by
    have ha := rtotalLen_supd_eq sPre sr7 (encWordVec nxt ++ sPre sr7)
    change rtotalLen s5 + (sPre sr7).length = rtotalLen sPre + (encWordVec nxt ++ sPre sr7).length at ha
    rw [List.length_append] at ha
    clear * - ha hsPre_len; omega
  have hvec_le := encWordVec_length_le_vec nxt
  have hmul_le : M_f * rtotalLen sPre ≤ M_f * (rtotalLen s + 2 * ws.length + 1) :=
    Nat.mul_le_mul_left M_f hsPre_len
  cases b
  · have hpc := pushConstR_run sr8 [true, false, false, false] s5
    let sFin := supd s5 sr8 ([true, false, false, false] ++ s5 sr8)
    have hfin_dfs : DfsState t1 rem6 origTail7 base10
        (.eval ws nxt :: .waitR1 false ws t0 :: rest) rs sFin := by
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.2]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hsub.2]
      · dsimp only [sFin, s5, sPre]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h6]
      · dsimp only [sFin, s5, sPre, stackSr7]
        rw [supd_ne12 _ (by decide), supd_self12, supd_ne12 _ (by decide), h7]
        simp only [List.append_assoc]
      · dsimp only [sFin, s5, sPre, stackSr8]
        rw [supd_self12, supd_ne12 _ (by decide), supd_ne12 _ (by decide), h8]
        rfl
      · dsimp only [sFin, s5, sPre, stackSr9]
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12, List.append_assoc]
      · dsimp only [sFin, s5, sPre]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h10]
    refine ⟨sFin, hfin_dfs, ?_⟩
    have hf0 : RRun p0f sPre s5 T_f (M_f * rtotalLen sPre + A_f) := hf'
    have hseq := hpf1.seq (hpf2.seq (hcl0.seq (hf0.seq hpc)))
    have hseq' : RRun (.seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p0f (pushConstR sr8 [true, false, false, false])))))
        (supd s1 sr0 ws) sFin (1 + (1 + (1 + (T_f + [true, false, false, false].length))))
        (max (rtotalLen s2 + 2 * ws.length + 1)
          (max (rtotalLen s3 + 2 * ws.length + 1)
            (max (rtotalLen s4) (max (M_f * rtotalLen sPre + A_f)
              (rtotalLen s5 + [true, false, false, false].length))))) := hseq
    have hpb := RRun.popBitCons (s := s1) (r := sr0) (b := false) (bs := ws)
      (supd_self12 _ _ _)
      (pN := .seq pBase (.seq pushSr0ToSr10 (popDiscardSr7 n)))
      (p0 := .seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p0f (pushConstR sr8 [true, false, false, false])))))
      (p1 := .seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p1f (pushConstR sr8 [true, false, false, true])))))
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hseq')
    have hstep := RRun.popFrameOk (by decide : sr9 ≠ sr0) h9 (pE := .nop) hpb
    refine hstep.mono (by simp only [List.length_cons, List.length_nil]; clear * -; omega) ?_
    simp only [Nat.max_le, List.length_cons, List.length_nil]
    refine ⟨le_max_left _ _, le_trans hs1_len (by clear * -; omega), ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (by clear * - hs2_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs3_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs4_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (Nat.add_le_add_right hmul_le A_f) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs5_len hvec_le; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hpc := pushConstR_run sr8 [true, false, false, true] s5
    let sFin := supd s5 sr8 ([true, false, false, true] ++ s5 sr8)
    have hfin_dfs : DfsState t1 rem6 origTail7 base10
        (.eval ws nxt :: .waitR1 true ws t0 :: rest) rs sFin := by
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.1]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.2]
      · dsimp only [sFin, s5, sPre];
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hsub.2]
      · dsimp only [sFin, s5, sPre]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h6]
      · dsimp only [sFin, s5, sPre, stackSr7]
        rw [supd_ne12 _ (by decide), supd_self12, supd_ne12 _ (by decide), h7]
        simp only [List.append_assoc]
      · dsimp only [sFin, s5, sPre, stackSr8]
        rw [supd_self12, supd_ne12 _ (by decide), supd_ne12 _ (by decide), h8]
        rfl
      · dsimp only [sFin, s5, sPre, stackSr9]
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12, List.append_assoc]
      · dsimp only [sFin, s5, sPre]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h10]
    refine ⟨sFin, hfin_dfs, ?_⟩
    have hf1 : RRun p1f sPre s5 T_f (M_f * rtotalLen sPre + A_f) := hf'
    have hseq := hpf1.seq (hpf2.seq (hcl0.seq (hf1.seq hpc)))
    have hseq' : RRun (.seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p1f (pushConstR sr8 [true, false, false, true])))))
        (supd s1 sr0 ws) sFin (1 + (1 + (1 + (T_f + [true, false, false, true].length))))
        (max (rtotalLen s2 + 2 * ws.length + 1)
          (max (rtotalLen s3 + 2 * ws.length + 1)
            (max (rtotalLen s4) (max (M_f * rtotalLen sPre + A_f)
              (rtotalLen s5 + [true, false, false, true].length))))) := hseq
    have hpb := RRun.popBitCons (s := s1) (r := sr0) (b := true) (bs := ws)
      (supd_self12 _ _ _)
      (pN := .seq pBase (.seq pushSr0ToSr10 (popDiscardSr7 n)))
      (p0 := .seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p0f (pushConstR sr8 [true, false, false, false])))))
      (p1 := .seq (.pushFrame sr0 sr9) (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0)
        (.seq p1f (pushConstR sr8 [true, false, false, true])))))
      (by simpa only [↓reduceIte] using hseq')
    have hstep := RRun.popFrameOk (by decide : sr9 ≠ sr0) h9 (pE := .nop) hpb
    refine hstep.mono (by simp only [List.length_cons, List.length_nil]; clear * -; omega) ?_
    simp only [Nat.max_le, List.length_cons, List.length_nil]
    refine ⟨le_max_left _ _, le_trans hs1_len (by clear * -; omega), ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (by clear * - hs2_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs3_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs4_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (Nat.add_le_add_right hmul_le A_f) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs5_len hvec_le; omega) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem dfsStep_waitR1_run {m n : Nat} (p0t p1t : RProg 12)
    (f0t f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (t1 : Fin m → Word) (b : Bool) (ws : Word) (t0 : Fin n → Word)
    (rem6 origTail7 base10 : Word) (rest : List (DfsFrame n)) (rs : List Word) (s : RState 12)
    (hsub : CleanSubstState s) (h6 : s sr6 = encWordVec t1 ++ rem6)
    (h7 : s sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7)
    (h8 : s sr8 = b :: stackSr8 rest) (h9 : s sr9 = encWord ws ++ stackSr9 rest)
    (h10 : s sr10 = encWordList rs ++ base10)
    {M_t T_t A_t : Nat}
    (ht :
      let s1 := supd s sr8 (stackSr8 rest)
      let nxt := (if b then f1t else f0t) t1 t0
      RRun (if b then p1t else p0t) s1 (supd s1 sr7 (encWordVec nxt ++ s1 sr7))
        T_t (M_t * rtotalLen s1 + A_t)) :
    let nxt := (if b then f1t else f0t) t1 t0
    ∃ s', DfsState t1 rem6 origTail7 base10 (.eval ws nxt :: .combine b ws t0 :: rest) rs s' ∧
      RRun (dfsStepWaitR1 p0t p1t) s s' (T_t + 5)
        (max (rtotalLen s) (max (M_t * rtotalLen s + A_t)
          (rtotalLen s + 2 * n * maxWordVec nxt + n + 4))) := by
  intro nxt
  have hclean := hsub.1
  let s1 := supd s sr8 (stackSr8 rest)
  let s2 := supd s1 sr7 (encWordVec nxt ++ s1 sr7)
  have hs1_len : rtotalLen s1 ≤ rtotalLen s := by
    have ha := rtotalLen_supd_eq s sr8 (stackSr8 rest)
    change rtotalLen s1 + (s sr8).length = rtotalLen s + (stackSr8 rest).length at ha
    rw [h8, List.length_cons] at ha
    clear * - ha; omega
  have hs2_len : rtotalLen s2 ≤ rtotalLen s + (encWordVec nxt).length := by
    have ha := rtotalLen_supd_eq s1 sr7 (encWordVec nxt ++ s1 sr7)
    simp only [List.length_append] at ha
    change rtotalLen s2 + (s1 sr7).length = rtotalLen s1 + ((encWordVec nxt).length + (s1 sr7).length) at ha
    clear * - ha hs1_len; omega
  have hvec_le := encWordVec_length_le_vec nxt
  have hmul : M_t * rtotalLen s1 ≤ M_t * rtotalLen s := Nat.mul_le_mul_left M_t hs1_len
  cases b
  · have hpc := pushConstR_run sr8 [true, false, true, false] s2
    let sFin := supd s2 sr8 ([true, false, true, false] ++ s2 sr8)
    have hfin_dfs : DfsState t1 rem6 origTail7 base10
        (.eval ws nxt :: .combine false ws t0 :: rest) rs sFin := by
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [sFin, s2, s1, supd, hclean.1, hclean.2.1, hclean.2.2.1,
          hclean.2.2.2.1, hclean.2.2.2.2.1, hclean.2.2.2.2.2, hsub.2, h6, h7, h9, h10,
          stackSr7, stackSr8, stackSr9, List.append_assoc]
    refine ⟨sFin, hfin_dfs, ?_⟩
    have ht0 : RRun p0t s1 s2 T_t (M_t * rtotalLen s1 + A_t) := ht
    have hpb := RRun.popBitCons (s := s) (r := sr8) (b := false) (bs := stackSr8 rest) h8
      (pN := .nop)
      (p0 := .seq p0t (pushConstR sr8 [true, false, true, false]))
      (p1 := .seq p1t (pushConstR sr8 [true, false, true, true]))
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using ht0.seq hpc)
    refine hpb.mono (by simp only [List.length_cons, List.length_nil]; omega) ?_
    simp only [Nat.max_le, List.length_cons, List.length_nil]
    refine ⟨le_max_left _ _, ?_, ?_⟩
    · exact le_trans (Nat.add_le_add_right hmul A_t) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs2_len hvec_le; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hpc := pushConstR_run sr8 [true, false, true, true] s2
    let sFin := supd s2 sr8 ([true, false, true, true] ++ s2 sr8)
    have hfin_dfs : DfsState t1 rem6 origTail7 base10
        (.eval ws nxt :: .combine true ws t0 :: rest) rs sFin := by
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [sFin, s2, s1, supd, hclean.1, hclean.2.1, hclean.2.2.1,
          hclean.2.2.2.1, hclean.2.2.2.2.1, hclean.2.2.2.2.2, hsub.2, h6, h7, h9, h10,
          stackSr7, stackSr8, stackSr9, List.append_assoc]
    refine ⟨sFin, hfin_dfs, ?_⟩
    have ht1 : RRun p1t s1 s2 T_t (M_t * rtotalLen s1 + A_t) := ht
    have hpb := RRun.popBitCons (s := s) (r := sr8) (b := true) (bs := stackSr8 rest) h8
      (pN := .nop)
      (p0 := .seq p0t (pushConstR sr8 [true, false, true, false]))
      (p1 := .seq p1t (pushConstR sr8 [true, false, true, true]))
      (by simpa only [↓reduceIte] using ht1.seq hpc)
    refine hpb.mono (by simp only [List.length_cons, List.length_nil]; omega) ?_
    simp only [Nat.max_le, List.length_cons, List.length_nil]
    refine ⟨le_max_left _ _, ?_, ?_⟩
    · exact le_trans (Nat.add_le_add_right hmul A_t) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by clear * - hs2_len hvec_le; omega) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem dfsStep_combine_run {m n : Nat} (pStep0 pStep1 : RProg 12)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word)
    (t1 : Fin m → Word) (b : Bool) (_ws : Word) (t0 : Fin n → Word) (r1 r0 : Word)
    (rem6 origTail7 base10 : Word) (rest : List (DfsFrame n)) (rsRest : List Word) (s : RState 12)
    (hsub : CleanSubstState s) (h6 : s sr6 = encWordVec t1 ++ rem6)
    (h7 : s sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7)
    (h8 : s sr8 = b :: stackSr8 rest) (h9 : s sr9 = stackSr9 rest)
    (h10 : s sr10 = encWordList (r1 :: r0 :: rsRest) ++ base10)
    {M_s T_s A_s : Nat}
    (hs :
      let sMid := supd (supd (supd s sr8 (stackSr8 rest)) sr7
        (encWordVec (cons2Env r0 r1 t0) ++ stackSr7 rest ++ origTail7))
        sr10 (encWordList rsRest ++ base10)
      let res := (if b then fStep1 else fStep0) t1 (cons2Env r0 r1 t0)
      RRun (if b then pStep1 else pStep0) sMid (outState12 sMid res)
        T_s (M_s * rtotalLen sMid + A_s)) :
    let res := (if b then fStep1 else fStep0) t1 (cons2Env r0 r1 t0)
    ∃ s', DfsState t1 rem6 origTail7 base10 rest (res :: rsRest) s' ∧
      RRun (dfsStepCombine n pStep0 pStep1) s s' (T_s + 2 * n + 14)
        (max (rtotalLen s) (max (M_s * rtotalLen s + A_s)
          (rtotalLen s + 3 * res.length + 5 * maxWordVec (cons2Env r0 r1 t0) + 7))) := by
  intro res
  have hclean := hsub.1
  let s1 := supd s sr8 (stackSr8 rest)
  have hpop2 := pop2Sr10ToSr7_run r1 r0 (encWordList rsRest ++ base10)
    (encWordVec t0 ++ stackSr7 rest ++ origTail7) s1
    (by simp [s1, supd, hclean.2.1])
    (by simp [s1, supd, h7, List.append_assoc])
    (by simp [s1, supd, h10, encWordList_cons, List.append_assoc])
  let s3 := supd (supd s1 sr10 (encWordList rsRest ++ base10)) sr7
    (encWord r0 ++ encWord r1 ++ (encWordVec t0 ++ stackSr7 rest ++ origTail7))
  have hs3_eq : s3 = supd (supd s1 sr7 (encWordVec (cons2Env r0 r1 t0) ++
      stackSr7 rest ++ origTail7)) sr10 (encWordList rsRest ++ base10) := by
    dsimp only [s3]
    rw [supd_comm12 _ (by decide : sr10 ≠ sr7), encWordVec_cons2_eq]
    simp only [List.append_assoc]
  have hs' : RRun (if b then pStep1 else pStep0) s3 (outState12 s3 res)
      T_s (M_s * rtotalLen s3 + A_s) := by
    rwa [← hs3_eq] at hs
  have hs3_0 : s3 sr0 = [] := by
    dsimp only [s3, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.1]
  have hps := pushSr0ToSr10_run s3 res hs3_0
  let s4 := supd s3 sr10 (encWord res ++ s3 sr10)
  have hs4_1 : s4 sr1 = [] := by
    dsimp only [s4, s3, s1]
    rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
      supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.1]
  have hs4_2 : s4 sr2 = [] := by
    dsimp only [s4, s3, s1]
    rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
      supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.1]
  have hs4_7 : s4 sr7 = encWordList (List.ofFn (cons2Env r0 r1 t0)) ++
      (stackSr7 rest ++ origTail7) := by
    dsimp only [s4, s3]
    rw [supd_ne12 _ (by decide : sr7 ≠ sr10), supd_self12]
    change _ = encWordVec (cons2Env r0 r1 t0) ++ (stackSr7 rest ++ origTail7)
    rw [encWordVec_cons2_eq]; simp only [List.append_assoc]
  have hpd := popDiscardSr7_run (n + 2) (List.ofFn (cons2Env r0 r1 t0))
    (stackSr7 rest ++ origTail7) s4 List.length_ofFn hs4_1 hs4_2 hs4_7
  let sFin := supd s4 sr7 (stackSr7 rest ++ origTail7)
  have hfin_dfs : DfsState t1 rem6 origTail7 base10 rest (res :: rsRest) sFin := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.1]
    · dsimp only [sFin]; rw [supd_ne12 _ (by decide), hs4_1]
    · dsimp only [sFin]; rw [supd_ne12 _ (by decide), hs4_2]
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.1]
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.1]
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), hclean.2.2.2.2.2]
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), hsub.2]
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), h6]
    · dsimp only [sFin]; exact supd_self12 _ _ _
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_self12]
    · dsimp only [sFin, s4, s3, s1]
      rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), h9]
    · dsimp only [sFin, s4, s3]
      rw [supd_ne12 _ (by decide), supd_self12, supd_ne12 _ (by decide), supd_self12,
        encWordList_cons, List.append_assoc]
  refine ⟨sFin, hfin_dfs, ?_⟩
  have hs1_len : rtotalLen s1 ≤ rtotalLen s := by
    have ha := rtotalLen_supd_eq s sr8 (stackSr8 rest)
    change rtotalLen s1 + (s sr8).length = rtotalLen s + (stackSr8 rest).length at ha
    rw [h8, List.length_cons] at ha
    clear * - ha; omega
  have hs3_len : rtotalLen s3 ≤ rtotalLen s := by
    have hlen : rtotalLen s3 ≤ rtotalLen s1 := by
      let s3a := supd s1 sr10 (encWordList rsRest ++ base10)
      have ha := rtotalLen_supd_eq s1 sr10 (encWordList rsRest ++ base10)
      have hb := rtotalLen_supd_eq s3a sr7
        (encWord r0 ++ encWord r1 ++ (encWordVec t0 ++ stackSr7 rest ++ origTail7))
      have hs1_10 : s1 sr10 = encWordList (r1 :: r0 :: rsRest) ++ base10 := by
        simp [s1, supd, h10]
      have hs3a_7 : s3a sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7 := by
        simp [s3a, s1, supd, h7]
      change rtotalLen s3a + (s1 sr10).length = rtotalLen s1 + (encWordList rsRest ++ base10).length at ha
      change rtotalLen s3 + (s3a sr7).length =
        rtotalLen s3a + (encWord r0 ++ encWord r1 ++ (encWordVec t0 ++ stackSr7 rest ++ origTail7)).length at hb
      rw [hs1_10, encWordList_cons, encWordList_cons] at ha
      rw [hs3a_7] at hb
      simp only [List.length_append, encWord_len] at ha hb
      clear * - ha hb; omega
    exact le_trans hlen hs1_len
  have hs4_len : rtotalLen s4 ≤ rtotalLen s + 2 * res.length + 1 := by
    have ha := rtotalLen_supd_eq s3 sr10 (encWord res ++ s3 sr10)
    change rtotalLen s4 + (s3 sr10).length = rtotalLen s3 + (encWord res ++ s3 sr10).length at ha
    rw [List.length_append, encWord_len] at ha
    clear * - ha hs3_len; omega
  have hmax_c2 : maxWordList (List.ofFn (cons2Env r0 r1 t0)) =
      maxWordVec (cons2Env r0 r1 t0) := maxWordList_ofFn _
  rw [hmax_c2] at hpd
  have hmax_r01 : max r1.length r0.length ≤ maxWordVec (cons2Env r0 r1 t0) := by
    rw [maxWordVec_cons2]
    clear * -; omega
  have hrun_arm :
      RRun (if b then dfsStepCombineArm n pStep1 else dfsStepCombineArm n pStep0) s1 sFin
        (T_s + 2 * n + 13)
        (max (rtotalLen s1 + 5 * max r1.length r0.length + 1)
          (max (M_s * rtotalLen s3 + A_s)
            (max (rtotalLen s3 + 3 * res.length + 1)
              (rtotalLen s4 + 5 * maxWordVec (cons2Env r0 r1 t0) + 1)))) := by
    have hall := hpop2.seq (hs'.seq (hps.seq hpd))
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte, dfsStepCombineArm] using
        hall.mono (by clear * -; omega) le_rfl
    · simpa only [↓reduceIte, dfsStepCombineArm] using
        hall.mono (by clear * -; omega) le_rfl
  have hpb := RRun.popBitCons (s := s) (r := sr8) (b := b) (bs := stackSr8 rest) h8
    (pN := .nop) (p0 := dfsStepCombineArm n pStep0) (p1 := dfsStepCombineArm n pStep1) hrun_arm
  refine hpb.mono (by omega) ?_
  simp only [Nat.max_le]
  have hmul : M_s * rtotalLen s3 ≤ M_s * rtotalLen s := Nat.mul_le_mul_left M_s hs3_len
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by clear * - hs1_len hmax_r01; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (Nat.add_le_add_right hmul A_s) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by clear * - hs3_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (by clear * - hs4_len; omega) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem resMatch_push_base {D_w Psub Pstep Pbase B0 : Nat} {n : Nat}
    (t0 : Fin n → Word) (rest : List (DfsFrame n)) (rs : List Word) (res : Word)
    (hwf : StackWF D_w Psub B0 (.eval [] t0 :: rest))
    (hres : ResMatch D_w Psub Pstep Pbase B0 (.eval [] t0 :: rest) rs)
    (hlen : res.length ≤ Pbase + D_w * Psub + B0) :
    StackWF D_w Psub B0 rest ∧ ResMatch D_w Psub Pstep Pbase B0 rest (res :: rs) := by
  have htail := hwf.2.2
  have hwf' : StackWF D_w Psub B0 rest := by
    cases rest with
    | nil => trivial
    | cons f rest' =>
        cases f with
        | eval => exact False.elim htail
        | waitR1 => exact stackTailWF_mono (Nat.zero_le _) htail
        | combine => exact stackTailWF_mono (Nat.zero_le _) htail
  refine ⟨hwf', ?_⟩
  cases rest with
  | nil =>
      simp only [ResMatch, stkResExpect] at hres ⊢
      exact List.Forall₂.cons ⟨le_rfl, by omega⟩ hres
  | cons f rest' =>
      cases f with
      | eval => exact False.elim htail
      | waitR1 b ws t0' =>
          simp only [ResMatch, stkResExpect, tailResExpect] at hres ⊢
          exact List.Forall₂.cons ⟨by have := htail.2.1; omega, hlen.trans (by omega)⟩ hres
      | combine b ws t0' =>
          simp only [ResMatch, stkResExpect, tailResExpect] at hres ⊢
          exact List.Forall₂.cons ⟨by have := htail.2.1; omega, hlen.trans (by omega)⟩ hres

private theorem stackStep_eval_cons {D_w Psub Pstep Pbase B0 : Nat} {n : Nat}
    (b : Bool) (ws : Word) (t0 t0' : Fin n → Word) (rest : List (DfsFrame n)) (rs : List Word)
    (hwf : StackWF D_w Psub B0 (.eval (b :: ws) t0 :: rest))
    (hres : ResMatch D_w Psub Pstep Pbase B0 (.eval (b :: ws) t0 :: rest) rs)
    (hmax : maxWordVec t0' ≤ Psub + maxWordVec t0) :
    StackWF D_w Psub B0 (.eval ws t0' :: .waitR1 b ws t0 :: rest) ∧
    ResMatch D_w Psub Pstep Pbase B0 (.eval ws t0' :: .waitR1 b ws t0 :: rest) rs := by
  rcases hwf with ⟨h1, h2, htail⟩
  simp only [List.length_cons] at h1 h2 htail
  have hsub_le : (D_w - (ws.length + 1)) * Psub + Psub ≤ (D_w - ws.length) * Psub := by
    have heq : D_w - ws.length = (D_w - (ws.length + 1)) + 1 := by omega
    rw [heq, Nat.add_mul, Nat.one_mul]
  refine ⟨⟨by omega, by clear * - hmax h2 hsub_le; omega,
    ⟨le_rfl, h1, h2, htail⟩⟩, hres⟩

private theorem stackStep_waitR1 {D_w Psub Pstep Pbase B0 : Nat} {n : Nat}
    (b : Bool) (ws : Word) (t0 t0' : Fin n → Word) (rest : List (DfsFrame n)) (rs : List Word)
    (hwf : StackWF D_w Psub B0 (.waitR1 b ws t0 :: rest))
    (hres : ResMatch D_w Psub Pstep Pbase B0 (.waitR1 b ws t0 :: rest) rs)
    (hmax : maxWordVec t0' ≤ Psub + maxWordVec t0) :
    StackWF D_w Psub B0 (.eval ws t0' :: .combine b ws t0 :: rest) ∧
    ResMatch D_w Psub Pstep Pbase B0 (.eval ws t0' :: .combine b ws t0 :: rest) rs := by
  rcases hwf with ⟨_, h2, h3, htail⟩
  have hsub_le : (D_w - (ws.length + 1)) * Psub + Psub ≤ (D_w - ws.length) * Psub := by
    have heq : D_w - ws.length = (D_w - (ws.length + 1)) + 1 := by omega
    rw [heq, Nat.add_mul, Nat.one_mul]
  refine ⟨⟨by omega, by clear * - hmax h3 hsub_le; omega,
    ⟨le_rfl, h2, h3, htail⟩⟩, hres⟩

private theorem stackStep_combine {D_w Psub Pstep Pbase B0 : Nat} {n : Nat}
    (b : Bool) (ws : Word) (t0 : Fin n → Word) (rest : List (DfsFrame n)) (r1 r0 res : Word)
    (rsRest : List Word)
    (hwf : StackWF D_w Psub B0 (.combine b ws t0 :: rest))
    (hres : ResMatch D_w Psub Pstep Pbase B0 (.combine b ws t0 :: rest) (r1 :: r0 :: rsRest))
    (hlen : res.length ≤ Pstep + max r0.length (max r1.length (maxWordVec t0))) :
    StackWF D_w Psub B0 rest ∧ ResMatch D_w Psub Pstep Pbase B0 rest (res :: rsRest) := by
  rcases hwf with ⟨_, h2, h3, htail⟩
  simp only [ResMatch, stkResExpect, List.forall₂_cons] at hres
  rcases hres with ⟨⟨_, hr1⟩, ⟨_, hr0⟩, hrest⟩
  have hres_len : res.length ≤ (ws.length + 1) * Pstep + Pbase + D_w * Psub + B0 := by
    have ht0 : maxWordVec t0 ≤ ws.length * Pstep + Pbase + D_w * Psub + B0 := by
      have hm : (D_w - (ws.length + 1)) * Psub ≤ D_w * Psub :=
        Nat.mul_le_mul_right Psub (Nat.sub_le _ _)
      omega
    have hmul : (ws.length + 1) * Pstep = Pstep + ws.length * Pstep := by ring
    omega
  have hwf' : StackWF D_w Psub B0 rest := by
    cases rest with
    | nil => trivial
    | cons f rest' =>
        cases f with
        | eval => exact False.elim htail
        | waitR1 => exact stackTailWF_mono (Nat.zero_le _) htail
        | combine => exact stackTailWF_mono (Nat.zero_le _) htail
  refine ⟨hwf', ?_⟩
  cases rest with
  | nil =>
      simp only [ResMatch, stkResExpect] at hrest ⊢
      exact List.Forall₂.cons ⟨le_rfl, le_trans hres_len (by
        have hm := Nat.mul_le_mul_right Pstep h2
        omega)⟩ hrest
  | cons f rest' =>
      cases f with
      | eval => exact False.elim htail
      | waitR1 b' ws' t0' =>
          simp only [ResMatch, stkResExpect, tailResExpect] at hrest ⊢
          have hle : ws.length + 1 ≤ ws'.length := by have := htail.1; omega
          exact List.Forall₂.cons ⟨by have := htail.2.1; omega, le_trans hres_len (by
            have hm := Nat.mul_le_mul_right Pstep hle
            omega)⟩ hrest
      | combine b' ws' t0' =>
          simp only [ResMatch, stkResExpect, tailResExpect] at hrest ⊢
          have hle : ws.length + 1 ≤ ws'.length := by have := htail.1; omega
          exact List.Forall₂.cons ⟨by have := htail.2.1; omega, le_trans hres_len (by
            have hm := Nat.mul_le_mul_right Pstep hle
            omega)⟩ hrest

private def dfsEMax (D_w Psub Pstep Pbase B0 : Nat) : Nat :=
  D_w * Pstep + Pbase + D_w * Psub + B0

private def dfsRMax (n R_base D_w Psub Pstep Pbase B0 : Nat) : Nat :=
  R_base + ((D_w + 1) * (2 * n * (D_w * Psub + B0) + n) + 3 * (D_w + 1) +
    (D_w + 1) * (2 * D_w + 1) + (D_w + 2) * (2 * dfsEMax D_w Psub Pstep Pbase B0 + 1))

private def dfsOutMax (D_w Psub Pstep Pbase B0 : Nat) : Nat :=
  Psub + Pstep + Pbase + dfsEMax D_w Psub Pstep Pbase B0

private def dfsSLoop (n R_base D_w Psub Pstep Pbase B0 M_max C_sub : Nat) : Nat :=
  M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) +
    C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1) +
    5 * D_w + (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0 + n + 10

private theorem tstep_mul_add (K T_sub n : Nat) :
    T_sub + 2 * n + 16 + (K * (T_sub + 2 * n + 16) + 1) ≤ (K + 1) * (T_sub + 2 * n + 16) + 1 := by
  rw [Nat.add_mul, Nat.one_mul]; omega

private theorem dfsSLoop_ge_rMax (n R_base D_w Psub Pstep Pbase B0 M_max C_sub : Nat)
    (hM : 1 ≤ M_max) :
    dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
      dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub := by
  have hadd : dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
      dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
  have hmul : dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
      M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
    le_trans hadd (Nat.le_mul_of_pos_left _ hM)
  unfold dfsSLoop
  omega

private theorem dfsSLoop_ge_evalNil (n R_base D_w Psub Pstep Pbase B0 M_max C_sub : Nat)
    (hM : 1 ≤ M_max) {rLen t0Len resLen : Nat}
    (hr : rLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0)
    (ht0 : t0Len ≤ dfsEMax D_w Psub Pstep Pbase B0)
    (hres : resLen ≤ Pbase + t0Len) :
    max rLen (max (M_max * rLen + C_sub * (t0Len + 1)) (rLen + 3 * resLen + 5 * t0Len + 3)) ≤
      dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub := by
  have hR := dfsSLoop_ge_rMax n R_base D_w Psub Pstep Pbase B0 M_max C_sub hM
  refine Nat.max_le.mpr ⟨le_trans hr hR, Nat.max_le.mpr ⟨?_, ?_⟩⟩
  · have hmc : C_sub * (t0Len + 1) ≤ C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1) :=
      Nat.mul_le_mul_left C_sub (by omega)
    have hr_add : rLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have hmr : M_max * rLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      Nat.mul_le_mul_left M_max hr_add
    unfold dfsSLoop; omega
  · have hadd : dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
        dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have hr_mul : rLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      le_trans hr (le_trans hadd (Nat.le_mul_of_pos_left _ hM))
    have hres_out : resLen ≤ dfsOutMax D_w Psub Pstep Pbase B0 := by unfold dfsOutMax; omega
    have ht0_out : t0Len ≤ dfsOutMax D_w Psub Pstep Pbase B0 := by unfold dfsOutMax; omega
    have h8o : 8 * dfsOutMax D_w Psub Pstep Pbase B0 ≤
        (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0 :=
      Nat.mul_le_mul_right (dfsOutMax D_w Psub Pstep Pbase B0) (by omega)
    unfold dfsSLoop; omega

private theorem dfsSLoop_ge_evalCons (n R_base D_w Psub Pstep Pbase B0 M_max C_sub : Nat)
    (hM : 1 ≤ M_max) {rLen wsLen t0Len nxtLen : Nat}
    (hr : rLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0)
    (hws : wsLen ≤ D_w)
    (ht0 : t0Len ≤ dfsEMax D_w Psub Pstep Pbase B0)
    (hnxt : nxtLen ≤ Psub + t0Len) :
    max rLen (max (M_max * (rLen + 2 * wsLen + 1) + C_sub * (t0Len + 1))
      (rLen + 5 * wsLen + 2 * n * nxtLen + n + 5)) ≤
      dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub := by
  have hR := dfsSLoop_ge_rMax n R_base D_w Psub Pstep Pbase B0 M_max C_sub hM
  refine Nat.max_le.mpr ⟨le_trans hr hR, Nat.max_le.mpr ⟨?_, ?_⟩⟩
  · have hmc : C_sub * (t0Len + 1) ≤ C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1) :=
      Nat.mul_le_mul_left C_sub (by omega)
    have hr_add : rLen + 2 * wsLen + 1 ≤
        dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have hmr : M_max * (rLen + 2 * wsLen + 1) ≤
        M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      Nat.mul_le_mul_left M_max hr_add
    unfold dfsSLoop; omega
  · have hadd : dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
        dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have hr_mul : rLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      le_trans hr (le_trans hadd (Nat.le_mul_of_pos_left _ hM))
    have hnxt_out : nxtLen ≤ dfsOutMax D_w Psub Pstep Pbase B0 := by unfold dfsOutMax; omega
    have h2n : 2 * n * nxtLen ≤ 2 * n * dfsOutMax D_w Psub Pstep Pbase B0 :=
      Nat.mul_le_mul_left (2 * n) hnxt_out
    have h8o : 2 * n * dfsOutMax D_w Psub Pstep Pbase B0 ≤
        (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0 :=
      Nat.mul_le_mul_right (dfsOutMax D_w Psub Pstep Pbase B0) (by omega)
    unfold dfsSLoop; omega

private theorem dfsSLoop_ge_waitR1 (n R_base D_w Psub Pstep Pbase B0 M_max C_sub : Nat)
    (hM : 1 ≤ M_max) {r0Len raLen t0Len nxtLen : Nat}
    (hr0 : r0Len ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0)
    (hra : raLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0)
    (ht0 : t0Len ≤ dfsEMax D_w Psub Pstep Pbase B0)
    (hnxt : nxtLen ≤ Psub + t0Len) :
    max r0Len (max raLen (max (M_max * raLen + C_sub * (t0Len + 1))
      (raLen + 2 * n * nxtLen + n + 4))) ≤
      dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub := by
  have hR := dfsSLoop_ge_rMax n R_base D_w Psub Pstep Pbase B0 M_max C_sub hM
  refine Nat.max_le.mpr ⟨le_trans hr0 hR, Nat.max_le.mpr ⟨le_trans hra hR, Nat.max_le.mpr ⟨?_, ?_⟩⟩⟩
  · have hmc : C_sub * (t0Len + 1) ≤ C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1) :=
      Nat.mul_le_mul_left C_sub (by omega)
    have ha_add : raLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have hmr : M_max * raLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      Nat.mul_le_mul_left M_max ha_add
    unfold dfsSLoop; omega
  · have hadd : dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
        dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have ha_mul : raLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      le_trans hra (le_trans hadd (Nat.le_mul_of_pos_left _ hM))
    have hnxt_out : nxtLen ≤ dfsOutMax D_w Psub Pstep Pbase B0 := by unfold dfsOutMax; omega
    have h2n : 2 * n * nxtLen ≤ 2 * n * dfsOutMax D_w Psub Pstep Pbase B0 :=
      Nat.mul_le_mul_left (2 * n) hnxt_out
    have h8o : 2 * n * dfsOutMax D_w Psub Pstep Pbase B0 ≤
        (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0 :=
      Nat.mul_le_mul_right (dfsOutMax D_w Psub Pstep Pbase B0) (by omega)
    unfold dfsSLoop; omega

private theorem dfsSLoop_ge_combine (n R_base D_w Psub Pstep Pbase B0 M_max C_sub : Nat)
    (hM : 1 ≤ M_max) {r0Len raLen c2Len resLen : Nat}
    (hr0 : r0Len ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0)
    (hra : raLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0)
    (hc2 : c2Len ≤ dfsEMax D_w Psub Pstep Pbase B0)
    (hres : resLen ≤ Pstep + c2Len) :
    max r0Len (max raLen (max (M_max * raLen + C_sub * (c2Len + 1))
      (raLen + 3 * resLen + 5 * c2Len + 7))) ≤
      dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub := by
  have hR := dfsSLoop_ge_rMax n R_base D_w Psub Pstep Pbase B0 M_max C_sub hM
  refine Nat.max_le.mpr ⟨le_trans hr0 hR, Nat.max_le.mpr ⟨le_trans hra hR, Nat.max_le.mpr ⟨?_, ?_⟩⟩⟩
  · have hmc : C_sub * (c2Len + 1) ≤ C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1) :=
      Nat.mul_le_mul_left C_sub (by omega)
    have ha_add : raLen ≤ dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have hmr : M_max * raLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      Nat.mul_le_mul_left M_max ha_add
    unfold dfsSLoop; omega
  · have hadd : dfsRMax n R_base D_w Psub Pstep Pbase B0 ≤
        dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 := by omega
    have ha_mul : raLen ≤ M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) :=
      le_trans hra (le_trans hadd (Nat.le_mul_of_pos_left _ hM))
    have hres_out : resLen ≤ dfsOutMax D_w Psub Pstep Pbase B0 := by unfold dfsOutMax; omega
    have hc2_out : c2Len ≤ dfsOutMax D_w Psub Pstep Pbase B0 := by unfold dfsOutMax; omega
    have h8o : 8 * dfsOutMax D_w Psub Pstep Pbase B0 ≤
        (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0 :=
      Nat.mul_le_mul_right (dfsOutMax D_w Psub Pstep Pbase B0) (by omega)
    unfold dfsSLoop; omega

private theorem substDfsLoop_run (m n : Nat)
    (pBase p0f p0t p1f p1t pStep0 pStep1 : RProg 12)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word)
    (t1 : Fin m → Word) (rem6 origTail7 base10 : Word)
    (D_w Psub Pstep Pbase B0 M_max T_sub C_sub : Nat)
    (hMmax : 1 ≤ M_max)
    (hfBase_len : ∀ t0, (fBase t1 t0).length ≤ Pbase + maxWordVec t0)
    (hf0f_len : ∀ t0, maxWordVec (f0f t1 t0) ≤ Psub + maxWordVec t0)
    (hf0t_len : ∀ t0, maxWordVec (f0t t1 t0) ≤ Psub + maxWordVec t0)
    (hf1f_len : ∀ t0, maxWordVec (f1f t1 t0) ≤ Psub + maxWordVec t0)
    (hf1t_len : ∀ t0, maxWordVec (f1t t1 t0) ≤ Psub + maxWordVec t0)
    (hfStep0_len : ∀ u, (fStep0 t1 u).length ≤ Pstep + maxWordVec u)
    (hfStep1_len : ∀ u, (fStep1 t1 u).length ≤ Pstep + maxWordVec u)
    (hpBase_run : ∀ (t0 : Fin n → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec t0 ++ r7 →
      RRun pBase s (outState12 s (fBase t1 t0)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec t0 + 1)))
    (hp0f_run : ∀ (t0 : Fin n → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec t0 ++ r7 →
      RRun p0f s (supd s sr7 (encWordVec (f0f t1 t0) ++ s sr7)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec t0 + 1)))
    (hp0t_run : ∀ (t0 : Fin n → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec t0 ++ r7 →
      RRun p0t s (supd s sr7 (encWordVec (f0t t1 t0) ++ s sr7)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec t0 + 1)))
    (hp1f_run : ∀ (t0 : Fin n → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec t0 ++ r7 →
      RRun p1f s (supd s sr7 (encWordVec (f1f t1 t0) ++ s sr7)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec t0 + 1)))
    (hp1t_run : ∀ (t0 : Fin n → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec t0 ++ r7 →
      RRun p1t s (supd s sr7 (encWordVec (f1t t1 t0) ++ s sr7)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec t0 + 1)))
    (hpStep0_run : ∀ (u : Fin (n + 2) → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec u ++ r7 →
      RRun pStep0 s (outState12 s (fStep0 t1 u)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec u + 1)))
    (hpStep1_run : ∀ (u : Fin (n + 2) → Word) (s : RState 12) (r6 r7 : Word),
      CleanSubstState s → s sr6 = encWordVec t1 ++ r6 → s sr7 = encWordVec u ++ r7 →
      RRun pStep1 s (outState12 s (fStep1 t1 u)) T_sub
        (M_max * rtotalLen s + C_sub * (maxWordVec u + 1))) :
    ∀ (K : Nat) (stk : List (DfsFrame n)) (rs : List Word) (s : RState 12),
      dfsMeasure stk ≤ K →
      StackWF D_w Psub B0 stk →
      ResMatch D_w Psub Pstep Pbase B0 stk rs →
      DfsState t1 rem6 origTail7 base10 stk rs s →
      ∃ s', DfsState t1 rem6 origTail7 base10 ([] : List (DfsFrame n))
          (dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K stk rs) s' ∧
        RRun (substDfsLoop n pBase p0f p0t p1f p1t pStep0 pStep1) s s'
          (K * (T_sub + 2 * n + 16) + 1)
          (dfsSLoop n ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
            D_w Psub Pstep Pbase B0 M_max C_sub) := by
  intro K
  induction K with
  | zero =>
      intro stk rs s hK hwf hres hdfs
      have h0 : dfsMeasure stk = 0 := Nat.eq_zero_of_le_zero hK
      rcases (dfsMeasure_eq_zero_iff stk).mp h0 with rfl
      have hlen_s : rtotalLen s ≤
          dfsRMax n ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
            D_w Psub Pstep Pbase B0 := by
        rw [dfsState_rtotalLen t1 rem6 origTail7 base10 [] rs s hdfs]
        have henc := encWordList_resMatch_le D_w Psub Pstep Pbase B0 [] rs hwf hres
        simp only [stackSr7, stackSr8, stackSr9, List.length_nil]
        unfold dfsRMax dfsEMax
        omega
      have hsr8 : s sr8 = [] := hdfs.2.2.2.1
      have hw : RRun (substDfsLoop n pBase p0f p0t p1f p1t pStep0 pStep1) s s 1 (rtotalLen s) :=
        RRun.whileNil hsr8
      exact ⟨s, hdfs, hw.mono (by omega)
        (le_trans hlen_s (dfsSLoop_ge_rMax n _ D_w Psub Pstep Pbase B0 M_max C_sub hMmax))⟩
  | succ K ih =>
      intro stk rs s hK hwf hres hdfs
      have hs_len : rtotalLen s ≤
          dfsRMax n ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
            D_w Psub Pstep Pbase B0 := by
        rw [dfsState_rtotalLen t1 rem6 origTail7 base10 stk rs s hdfs]
        have h7 := stackSr7_length_le D_w Psub B0 stk hwf
        have h8 := stackSr8_length_le D_w Psub B0 stk hwf
        have h9 := stackSr9_length_le D_w Psub B0 stk hwf
        have h10 := encWordList_resMatch_le D_w Psub Pstep Pbase B0 stk rs hwf hres
        unfold dfsRMax dfsEMax
        omega
      have hR_le :
          dfsRMax n ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
            D_w Psub Pstep Pbase B0 ≤
          dfsSLoop n ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
            D_w Psub Pstep Pbase B0 M_max C_sub :=
        dfsSLoop_ge_rMax n _ D_w Psub Pstep Pbase B0 M_max C_sub hMmax
      cases stk with
      | nil =>
          have hsr8 : s sr8 = [] := hdfs.2.2.2.1
          simp only [dfsEvalFuel_nil]
          exact ⟨s, hdfs, (RRun.whileNil hsr8).mono (by omega) (le_trans hs_len hR_le)⟩
      | cons top rest =>
          cases top with
          | eval w t0 =>
              have ht0_bound : maxWordVec t0 ≤ dfsEMax D_w Psub Pstep Pbase B0 := by
                have hm : (D_w - w.length) * Psub ≤ D_w * Psub :=
                  Nat.mul_le_mul_right Psub (Nat.sub_le _ _)
                have ht0 := hwf.2.1
                unfold dfsEMax; omega
              let s_sub := supd s sr8 (stackSr8 rest)
              have hc_sub : CleanSubstState s_sub :=
                ⟨⟨hdfs.1.1.1, hdfs.1.1.2.1, hdfs.1.1.2.2.1, hdfs.1.1.2.2.2.1,
                  hdfs.1.1.2.2.2.2.1, hdfs.1.1.2.2.2.2.2⟩, hdfs.1.2⟩
              have h6_sub : s_sub sr6 = encWordVec t1 ++ rem6 := by
                dsimp only [s_sub]; rw [supd_ne12 _ (by decide), hdfs.2.1]
              have h7_sub : s_sub sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7 := by
                dsimp only [s_sub]; rw [supd_ne12 _ (by decide)]
                simpa [stackSr7, List.append_assoc] using hdfs.2.2.1
              have h8_sub : s_sub sr8 = stackSr8 rest := supd_self12 _ _ _
              have h9_sub : s_sub sr9 = encWord w ++ stackSr9 rest := by
                dsimp only [s_sub]; rw [supd_ne12 _ (by decide)]
                simpa [stackSr9] using hdfs.2.2.2.2.1
              have h10_sub : s_sub sr10 = encWordList rs ++ base10 := by
                dsimp only [s_sub]; rw [supd_ne12 _ (by decide), hdfs.2.2.2.2.2]
              have hs_sub_len : rtotalLen s_sub ≤ rtotalLen s := by
                have ha := rtotalLen_supd_eq s sr8 (stackSr8 rest)
                change rtotalLen s_sub + (s sr8).length = rtotalLen s + (stackSr8 rest).length at ha
                rw [hdfs.2.2.2.1] at ha
                simp only [stackSr8, List.length_append, List.length_cons, List.length_nil] at ha
                clear * - ha; omega
              cases w with
              | nil =>
                  let s1a := supd s_sub sr9 (stackSr9 rest)
                  have hc : CleanSubstState s1a :=
                    ⟨⟨hc_sub.1.1, hc_sub.1.2.1, hc_sub.1.2.2.1, hc_sub.1.2.2.2.1,
                      hc_sub.1.2.2.2.2.1, hc_sub.1.2.2.2.2.2⟩, hc_sub.2⟩
                  have h6' : s1a sr6 = encWordVec t1 ++ rem6 := by
                    dsimp only [s1a]; rw [supd_ne12 _ (by decide), h6_sub]
                  have h7' : s1a sr7 = encWordVec t0 ++ (stackSr7 rest ++ origTail7) := by
                    dsimp only [s1a]; rw [supd_ne12 _ (by decide)]
                    simpa [List.append_assoc] using h7_sub
                  have hb := hpBase_run t0 s1a rem6 (stackSr7 rest ++ origTail7) hc h6' h7'
                  obtain ⟨s1, hs1_dfs, hs1_run⟩ := dfsStep_eval_nil_run pBase p0f p1f fBase t1 t0
                    rem6 origTail7 base10 rest rs s_sub hc_sub h6_sub
                    (by simpa [List.append_assoc] using h7_sub) h8_sub h9_sub h10_sub hb
                  have hres_len := hfBase_len t0
                  have ht0_le : maxWordVec t0 ≤ D_w * Psub + B0 := by simpa using hwf.2.1
                  have ⟨hwf1, hres1⟩ := resMatch_push_base t0 rest rs (fBase t1 t0) hwf hres
                    (le_trans hres_len (by omega))
                  have hm_le : dfsMeasure rest ≤ K := by
                    simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight,
                      List.length_nil, Nat.pow_zero] at hK
                    change 3 + dfsMeasure rest ≤ K + 1 at hK
                    omega
                  obtain ⟨s', hs'_dfs, hs'_run⟩ := ih rest (fBase t1 t0 :: rs) s1 hm_le hwf1 hres1 hs1_dfs
                  have hs1_space := dfsSLoop_ge_evalNil n
                    ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
                    D_w Psub Pstep Pbase B0 M_max C_sub hMmax
                    (le_trans hs_sub_len hs_len) ht0_bound hres_len
                  have hwhile := RRun.whileCons (r := sr8)
                    (p0 := .popBit sr8 .nop (dfsStepWaitR1 p0t p1t) (dfsStepCombine n pStep0 pStep1))
                    (p1 := dfsStepEval n pBase p0f p1f)
                    (b := true) (bs := stackSr8 rest) (by simpa [stackSr8] using hdfs.2.2.2.1)
                    (by simpa only [↓reduceIte] using hs1_run) hs'_run
                  have hev : dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 (K + 1)
                      (.eval [] t0 :: rest) rs =
                      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K rest (fBase t1 t0 :: rs) := rfl
                  rw [hev]
                  refine ⟨s', hs'_dfs, hwhile.mono ?_ ?_⟩
                  · have ht := tstep_mul_add K T_sub n; clear * - ht; omega
                  · exact Nat.max_le.mpr ⟨le_trans hs_len hR_le, Nat.max_le.mpr ⟨hs1_space, le_rfl⟩⟩
              | cons b ws =>
                  let nxt := (if b then f1f else f0f) t1 t0
                  let sPre := supd s_sub sr9 (encWord ws ++ encWord ws ++ stackSr9 rest)
                  have hc : CleanSubstState sPre :=
                    ⟨⟨hc_sub.1.1, hc_sub.1.2.1, hc_sub.1.2.2.1, hc_sub.1.2.2.2.1,
                      hc_sub.1.2.2.2.2.1, hc_sub.1.2.2.2.2.2⟩, hc_sub.2⟩
                  have h6' : sPre sr6 = encWordVec t1 ++ rem6 := by
                    dsimp only [sPre]; rw [supd_ne12 _ (by decide), h6_sub]
                  have h7' : sPre sr7 = encWordVec t0 ++ (stackSr7 rest ++ origTail7) := by
                    dsimp only [sPre]; rw [supd_ne12 _ (by decide)]
                    simpa [List.append_assoc] using h7_sub
                  have hf_arm : RRun (if b then p1f else p0f) sPre
                      (supd sPre sr7 (encWordVec nxt ++ sPre sr7)) T_sub
                      (M_max * rtotalLen sPre + C_sub * (maxWordVec t0 + 1)) := by
                    cases b
                    · exact hp0f_run t0 sPre rem6 (stackSr7 rest ++ origTail7) hc h6' h7'
                    · exact hp1f_run t0 sPre rem6 (stackSr7 rest ++ origTail7) hc h6' h7'
                  obtain ⟨s1, hs1_dfs, hs1_run⟩ := dfsStep_eval_cons_run pBase p0f p1f f0f f1f
                    t1 b ws t0 rem6 origTail7 base10 rest rs s_sub hc_sub h6_sub
                    (by simpa [List.append_assoc] using h7_sub) h8_sub h9_sub h10_sub hf_arm
                  have hnxt_len : maxWordVec nxt ≤ Psub + maxWordVec t0 := by
                    cases b
                    · exact hf0f_len t0
                    · exact hf1f_len t0
                  obtain ⟨hwf1, hres1⟩ := stackStep_eval_cons b ws t0 nxt rest rs hwf hres hnxt_len
                  have hm_step := dfsMeasure_step_eval_cons b ws t0 nxt rest
                  have hm_le : dfsMeasure (.eval ws nxt :: .waitR1 b ws t0 :: rest) ≤ K := by omega
                  obtain ⟨s', hs'_dfs, hs'_run⟩ := ih _ rs s1 hm_le hwf1 hres1 hs1_dfs
                  have hws_le : ws.length ≤ D_w := by have := hwf.1; simp only [List.length_cons] at this; omega
                  have hs1_space := dfsSLoop_ge_evalCons n
                    ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
                    D_w Psub Pstep Pbase B0 M_max C_sub hMmax
                    (le_trans hs_sub_len hs_len) hws_le ht0_bound hnxt_len
                  have hwhile := RRun.whileCons (r := sr8)
                    (p0 := .popBit sr8 .nop (dfsStepWaitR1 p0t p1t) (dfsStepCombine n pStep0 pStep1))
                    (p1 := dfsStepEval n pBase p0f p1f)
                    (b := true) (bs := stackSr8 rest)
                    (by simpa [stackSr8] using hdfs.2.2.2.1)
                    (by simpa only [↓reduceIte] using hs1_run) hs'_run
                  have hev : dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 (K + 1)
                      (.eval (b :: ws) t0 :: rest) rs =
                      dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K
                        (.eval ws nxt :: .waitR1 b ws t0 :: rest) rs := rfl
                  rw [hev]
                  refine ⟨s', hs'_dfs, hwhile.mono ?_ ?_⟩
                  · have ht := tstep_mul_add K T_sub n; clear * - ht; omega
                  · exact Nat.max_le.mpr ⟨le_trans hs_len hR_le, Nat.max_le.mpr ⟨hs1_space, le_rfl⟩⟩
          | waitR1 b ws t0 =>
              have ht0_bound : maxWordVec t0 ≤ dfsEMax D_w Psub Pstep Pbase B0 := by
                have hm : (D_w - (ws.length + 1)) * Psub ≤ D_w * Psub :=
                  Nat.mul_le_mul_right Psub (Nat.sub_le _ _)
                have ht0 := hwf.2.2.1
                unfold dfsEMax; omega
              let s_a := supd s sr8 (b :: stackSr8 rest)
              have hs_a_clean : CleanSubstState s_a :=
                ⟨⟨hdfs.1.1.1, hdfs.1.1.2.1, hdfs.1.1.2.2.1, hdfs.1.1.2.2.2.1,
                  hdfs.1.1.2.2.2.2.1, hdfs.1.1.2.2.2.2.2⟩, hdfs.1.2⟩
              have hs_a_6 : s_a sr6 = encWordVec t1 ++ rem6 := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide), hdfs.2.1]
              have hs_a_7 : s_a sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7 := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide)]
                simpa [stackSr7, List.append_assoc] using hdfs.2.2.1
              have hs_a_8 : s_a sr8 = b :: stackSr8 rest := supd_self12 _ _ _
              have hs_a_9 : s_a sr9 = encWord ws ++ stackSr9 rest := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide)]
                simpa [stackSr9] using hdfs.2.2.2.2.1
              have hs_a_10 : s_a sr10 = encWordList rs ++ base10 := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide), hdfs.2.2.2.2.2]
              have hs_a_len : rtotalLen s_a ≤ rtotalLen s := by
                have ha := rtotalLen_supd_eq s sr8 (b :: stackSr8 rest)
                change rtotalLen s_a + (s sr8).length = rtotalLen s + (b :: stackSr8 rest).length at ha
                rw [hdfs.2.2.2.1] at ha
                simp only [stackSr8, List.length_cons, List.length_append] at ha
                clear * - ha; omega
              let nxt := (if b then f1t else f0t) t1 t0
              let s_sub := supd s_a sr8 (stackSr8 rest)
              have hc_sub : CleanSubstState s_sub :=
                ⟨⟨hs_a_clean.1.1, hs_a_clean.1.2.1, hs_a_clean.1.2.2.1, hs_a_clean.1.2.2.2.1,
                  hs_a_clean.1.2.2.2.2.1, hs_a_clean.1.2.2.2.2.2⟩, hs_a_clean.2⟩
              have h6_sub : s_sub sr6 = encWordVec t1 ++ rem6 := by
                dsimp only [s_sub]; rw [supd_ne12 _ (by decide), hs_a_6]
              have h7_sub : s_sub sr7 = encWordVec t0 ++ (stackSr7 rest ++ origTail7) := by
                dsimp only [s_sub]; rw [supd_ne12 _ (by decide)]
                simpa [List.append_assoc] using hs_a_7
              have ht_arm : RRun (if b then p1t else p0t) s_sub
                  (supd s_sub sr7 (encWordVec nxt ++ s_sub sr7)) T_sub
                  (M_max * rtotalLen s_sub + C_sub * (maxWordVec t0 + 1)) := by
                cases b
                · exact hp0t_run t0 s_sub rem6 (stackSr7 rest ++ origTail7) hc_sub h6_sub h7_sub
                · exact hp1t_run t0 s_sub rem6 (stackSr7 rest ++ origTail7) hc_sub h6_sub h7_sub
              obtain ⟨s1, hs1_dfs, hs1_run⟩ := dfsStep_waitR1_run p0t p1t f0t f1t
                t1 b ws t0 rem6 origTail7 base10 rest rs s_a hs_a_clean hs_a_6 hs_a_7 hs_a_8 hs_a_9 hs_a_10 ht_arm
              let s_0 := supd s sr8 (false :: b :: stackSr8 rest)
              have hs_0_eq : supd s_0 sr8 (b :: stackSr8 rest) = s_a := by
                dsimp only [s_0, s_a]; rw [supd_idem12]
              have hs_0_8 : s_0 sr8 = false :: b :: stackSr8 rest := supd_self12 _ _ _
              have hs_0_len : rtotalLen s_0 ≤ rtotalLen s := by
                have ha := rtotalLen_supd_eq s sr8 (false :: b :: stackSr8 rest)
                change rtotalLen s_0 + (s sr8).length = rtotalLen s + (false :: b :: stackSr8 rest).length at ha
                rw [hdfs.2.2.2.1] at ha
                simp only [stackSr8, List.length_cons, List.length_append] at ha
                clear * - ha; omega
              have hpb_wait := RRun.popBitCons (s := s_0) (r := sr8) (b := false) (bs := b :: stackSr8 rest)
                hs_0_8 (pN := .nop) (p0 := dfsStepWaitR1 p0t p1t) (p1 := dfsStepCombine n pStep0 pStep1)
                (by simpa only [Bool.false_eq_true, ↓reduceIte, hs_0_eq] using hs1_run)
              have hnxt_len : maxWordVec nxt ≤ Psub + maxWordVec t0 := by
                cases b
                · exact hf0t_len t0
                · exact hf1t_len t0
              obtain ⟨hwf1, hres1⟩ := stackStep_waitR1 b ws t0 nxt rest rs hwf hres hnxt_len
              have hm_step := dfsMeasure_step_waitR1 b ws t0 nxt rest
              have hm_le : dfsMeasure (.eval ws nxt :: .combine b ws t0 :: rest) ≤ K := by omega
              obtain ⟨s', hs'_dfs, hs'_run⟩ := ih _ rs s1 hm_le hwf1 hres1 hs1_dfs
              have hpb_space := dfsSLoop_ge_waitR1 n
                ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
                D_w Psub Pstep Pbase B0 M_max C_sub hMmax
                (le_trans hs_0_len hs_len) (le_trans hs_a_len hs_len) ht0_bound hnxt_len
              have hwhile := RRun.whileCons (r := sr8)
                (p0 := .popBit sr8 .nop (dfsStepWaitR1 p0t p1t) (dfsStepCombine n pStep0 pStep1))
                (p1 := dfsStepEval n pBase p0f p1f)
                (b := false) (bs := false :: b :: stackSr8 rest)
                (by simpa [stackSr8] using hdfs.2.2.2.1)
                (by simpa only [Bool.false_eq_true, ↓reduceIte] using hpb_wait) hs'_run
              have hev : dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 (K + 1)
                  (.waitR1 b ws t0 :: rest) rs =
                  dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K
                    (.eval ws nxt :: .combine b ws t0 :: rest) rs := rfl
              rw [hev]
              refine ⟨s', hs'_dfs, hwhile.mono ?_ ?_⟩
              · have ht := tstep_mul_add K T_sub n; clear * - ht; omega
              · exact Nat.max_le.mpr ⟨le_trans hs_len hR_le, Nat.max_le.mpr ⟨hpb_space, le_rfl⟩⟩
          | combine b ws t0 =>
              have hr_match : ∃ r1 r0 rsRest, rs = r1 :: r0 :: rsRest ∧
                  r1.length ≤ ws.length * Pstep + Pbase + D_w * Psub + B0 ∧
                  r0.length ≤ ws.length * Pstep + Pbase + D_w * Psub + B0 := by
                have hfa := hres
                simp only [ResMatch, stkResExpect] at hfa
                cases rs with
                | nil => simp at hfa
                | cons r1 rs1 =>
                    cases rs1 with
                    | nil => simp at hfa
                    | cons r0 rsRest =>
                        simp only [List.forall₂_cons] at hfa
                        exact ⟨r1, r0, rsRest, rfl, hfa.1.2, hfa.2.1.2⟩
              rcases hr_match with ⟨r1, r0, rsRest, rfl, hr1_len, hr0_len⟩
              have ht0_bound : maxWordVec t0 ≤ dfsEMax D_w Psub Pstep Pbase B0 := by
                have hm : (D_w - (ws.length + 1)) * Psub ≤ D_w * Psub :=
                  Nat.mul_le_mul_right Psub (Nat.sub_le _ _)
                have ht0 := hwf.2.2.1
                unfold dfsEMax; omega
              have hc2_bound : maxWordVec (cons2Env r0 r1 t0) ≤ dfsEMax D_w Psub Pstep Pbase B0 := by
                rw [maxWordVec_cons2]
                have hm : ws.length ≤ D_w := by have := hwf.2.1; omega
                have hpm : ws.length * Pstep ≤ D_w * Pstep := Nat.mul_le_mul_right Pstep hm
                unfold dfsEMax at ht0_bound ⊢
                clear * - hr0_len hr1_len hpm ht0_bound; omega
              let s_a := supd s sr8 (b :: stackSr8 rest)
              have hs_a_clean : CleanSubstState s_a :=
                ⟨⟨hdfs.1.1.1, hdfs.1.1.2.1, hdfs.1.1.2.2.1, hdfs.1.1.2.2.2.1,
                  hdfs.1.1.2.2.2.2.1, hdfs.1.1.2.2.2.2.2⟩, hdfs.1.2⟩
              have hs_a_6 : s_a sr6 = encWordVec t1 ++ rem6 := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide), hdfs.2.1]
              have hs_a_7 : s_a sr7 = encWordVec t0 ++ stackSr7 rest ++ origTail7 := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide)]
                simpa [stackSr7, List.append_assoc] using hdfs.2.2.1
              have hs_a_8 : s_a sr8 = b :: stackSr8 rest := supd_self12 _ _ _
              have hs_a_9 : s_a sr9 = stackSr9 rest := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide)]
                simpa [stackSr9] using hdfs.2.2.2.2.1
              have hs_a_10 : s_a sr10 = encWordList (r1 :: r0 :: rsRest) ++ base10 := by
                dsimp only [s_a]; rw [supd_ne12 _ (by decide), hdfs.2.2.2.2.2]
              have hs_a_len : rtotalLen s_a ≤ rtotalLen s := by
                have ha := rtotalLen_supd_eq s sr8 (b :: stackSr8 rest)
                change rtotalLen s_a + (s sr8).length = rtotalLen s + (b :: stackSr8 rest).length at ha
                rw [hdfs.2.2.2.1] at ha
                simp only [stackSr8, List.length_cons, List.length_append] at ha
                clear * - ha; omega
              let res := (if b then fStep1 else fStep0) t1 (cons2Env r0 r1 t0)
              let sMid := supd (supd (supd s_a sr8 (stackSr8 rest)) sr7
                (encWordVec (cons2Env r0 r1 t0) ++ stackSr7 rest ++ origTail7))
                sr10 (encWordList rsRest ++ base10)
              have hc_mid : CleanSubstState sMid :=
                ⟨⟨hs_a_clean.1.1, hs_a_clean.1.2.1, hs_a_clean.1.2.2.1, hs_a_clean.1.2.2.2.1,
                  hs_a_clean.1.2.2.2.2.1, hs_a_clean.1.2.2.2.2.2⟩, hs_a_clean.2⟩
              have h6_mid : sMid sr6 = encWordVec t1 ++ rem6 := by
                dsimp only [sMid]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                  supd_ne12 _ (by decide), hs_a_6]
              have h7_mid : sMid sr7 = encWordVec (cons2Env r0 r1 t0) ++ (stackSr7 rest ++ origTail7) := by
                dsimp only [sMid]; rw [supd_ne12 _ (by decide), supd_self12, List.append_assoc]
              have hs_arm : RRun (if b then pStep1 else pStep0) sMid (outState12 sMid res)
                  T_sub (M_max * rtotalLen sMid + C_sub * (maxWordVec (cons2Env r0 r1 t0) + 1)) := by
                cases b
                · exact hpStep0_run (cons2Env r0 r1 t0) sMid rem6 (stackSr7 rest ++ origTail7)
                    hc_mid h6_mid h7_mid
                · exact hpStep1_run (cons2Env r0 r1 t0) sMid rem6 (stackSr7 rest ++ origTail7)
                    hc_mid h6_mid h7_mid
              obtain ⟨s1, hs1_dfs, hs1_run⟩ := dfsStep_combine_run pStep0 pStep1 fStep0 fStep1
                t1 b ws t0 r1 r0 rem6 origTail7 base10 rest rsRest s_a
                hs_a_clean hs_a_6 hs_a_7 hs_a_8 hs_a_9 hs_a_10 hs_arm
              let s_0 := supd s sr8 (true :: b :: stackSr8 rest)
              have hs_0_eq : supd s_0 sr8 (b :: stackSr8 rest) = s_a := by
                dsimp only [s_0, s_a]; rw [supd_idem12]
              have hs_0_8 : s_0 sr8 = true :: b :: stackSr8 rest := supd_self12 _ _ _
              have hs_0_len : rtotalLen s_0 ≤ rtotalLen s := by
                have ha := rtotalLen_supd_eq s sr8 (true :: b :: stackSr8 rest)
                change rtotalLen s_0 + (s sr8).length = rtotalLen s + (true :: b :: stackSr8 rest).length at ha
                rw [hdfs.2.2.2.1] at ha
                simp only [stackSr8, List.length_cons, List.length_append] at ha
                clear * - ha; omega
              have hpb_comb := RRun.popBitCons (s := s_0) (r := sr8) (b := true) (bs := b :: stackSr8 rest)
                hs_0_8 (pN := .nop) (p0 := dfsStepWaitR1 p0t p1t) (p1 := dfsStepCombine n pStep0 pStep1)
                (by simpa only [↓reduceIte, hs_0_eq] using hs1_run)
              have hres_bound : res.length ≤ Pstep + maxWordVec (cons2Env r0 r1 t0) := by
                cases b
                · exact hfStep0_len (cons2Env r0 r1 t0)
                · exact hfStep1_len (cons2Env r0 r1 t0)
              have hres_len : res.length ≤ Pstep + max r0.length (max r1.length (maxWordVec t0)) := by
                rwa [maxWordVec_cons2] at hres_bound
              obtain ⟨hwf1, hres1⟩ := stackStep_combine b ws t0 rest r1 r0 res rsRest hwf hres hres_len
              have hm_le : dfsMeasure rest ≤ K := by
                simp only [dfsMeasure, List.map_cons, List.sum_cons, frameWeight] at hK
                change 1 + dfsMeasure rest ≤ K + 1 at hK
                omega
              obtain ⟨s', hs'_dfs, hs'_run⟩ := ih rest (res :: rsRest) s1 hm_le hwf1 hres1 hs1_dfs
              have hpb_space := dfsSLoop_ge_combine n
                ((encWordVec t1 ++ rem6).length + origTail7.length + base10.length)
                D_w Psub Pstep Pbase B0 M_max C_sub hMmax
                (le_trans hs_0_len hs_len) (le_trans hs_a_len hs_len) hc2_bound hres_bound
              have hwhile := RRun.whileCons (r := sr8)
                (p0 := .popBit sr8 .nop (dfsStepWaitR1 p0t p1t) (dfsStepCombine n pStep0 pStep1))
                (p1 := dfsStepEval n pBase p0f p1f)
                (b := false) (bs := true :: b :: stackSr8 rest)
                (by simpa [stackSr8] using hdfs.2.2.2.1)
                (by simpa only [Bool.false_eq_true, ↓reduceIte] using hpb_comb) hs'_run
              have hev : dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 (K + 1)
                  (.combine b ws t0 :: rest) (r1 :: r0 :: rsRest) =
                  dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K rest (res :: rsRest) := by
                cases b <;> rfl
              rw [hev]
              refine ⟨s', hs'_dfs, hwhile.mono ?_ ?_⟩
              · have ht := tstep_mul_add K T_sub n; clear * - ht; omega
              · exact Nat.max_le.mpr ⟨le_trans hs_len hR_le, Nat.max_le.mpr ⟨hpb_space, le_rfl⟩⟩

/-- Monotonicity of `c * X ^ d` in both coefficient and degree for `1 ≤ X`. -/
theorem poly_mono_both {c1 c2 d1 d2 X : Nat} (hX : 1 ≤ X) (hc : c1 ≤ c2) (hd : d1 ≤ d2) :
    c1 * X ^ d1 ≤ c2 * X ^ d2 :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hX hd)

/-- Sum of two `2 ^ poly` step bounds fits in a single `2 ^ poly` bound. -/
theorem two_pow_poly_add {c1 c2 d1 d2 X : Nat} (hX : 1 ≤ X) :
    2 ^ (c1 * X ^ d1) + 2 ^ (c2 * X ^ d2) ≤ 2 ^ ((max c1 c2 + 1) * X ^ max d1 d2) := by
  have h1 : c1 * X ^ d1 ≤ max c1 c2 * X ^ max d1 d2 :=
    poly_mono_both hX (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h2 : c2 * X ^ d2 ≤ max c1 c2 * X ^ max d1 d2 :=
    poly_mono_both hX (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hsum := two_pow_add_two_pow (c1 * X ^ d1) (c2 * X ^ d2)
  have hexp : max (c1 * X ^ d1) (c2 * X ^ d2) + 1 ≤ (max c1 c2 + 1) * X ^ max d1 d2 := by
    have hp : 1 ≤ X ^ max d1 d2 := Nat.one_le_pow _ _ hX
    have hm : max (c1 * X ^ d1) (c2 * X ^ d2) ≤ max c1 c2 * X ^ max d1 d2 := max_le h1 h2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact le_trans hsum (Nat.pow_le_pow_right (by decide) hexp)

/-- Adding a constant overhead to `2 ^ poly` stays `2 ^ poly`. -/
theorem two_pow_poly_add_const {c d K X : Nat} (hX : 1 ≤ X) :
    2 ^ (c * X ^ d) + K ≤ 2 ^ ((c + K + 1) * X ^ d) := by
  have h1 : 2 ^ (c * X ^ d) + K ≤ 2 ^ (c * X ^ d + K + 1) := two_pow_add_const_le
  have hp : 1 ≤ X ^ d := Nat.one_le_pow _ _ hX
  have hexp : c * X ^ d + K + 1 ≤ (c + K + 1) * X ^ d := by
    have hk : K + 1 ≤ (K + 1) * X ^ d := by simpa using Nat.mul_le_mul_left (K + 1) hp
    have hr : (c + K + 1) * X ^ d = c * X ^ d + (K + 1) * X ^ d := by ring
    omega
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)

/-- Product of two `2 ^ poly` step bounds fits in `2 ^ poly`. -/
theorem two_pow_poly_mul_two_pow {c1 c2 d1 d2 X : Nat} (hX : 1 ≤ X) :
    2 ^ (c1 * X ^ d1) * 2 ^ (c2 * X ^ d2) ≤ 2 ^ ((c1 + c2) * X ^ max d1 d2) := by
  rw [← Nat.pow_add]
  have h1 : c1 * X ^ d1 ≤ c1 * X ^ max d1 d2 :=
    poly_mono_both hX le_rfl (Nat.le_max_left _ _)
  have h2 : c2 * X ^ d2 ≤ c2 * X ^ max d1 d2 :=
    poly_mono_both hX le_rfl (Nat.le_max_right _ _)
  have hr : (c1 + c2) * X ^ max d1 d2 = c1 * X ^ max d1 d2 + c2 * X ^ max d1 d2 := by ring
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem substDfsPrep_run (s : RState 12) (hsub : CleanSubstState s)
    {pCont : RProg 12} {sCont : RState 12} {tCont mCont : Nat}
    (hcont : RRun pCont
      (supd (supd (supd s sr8 []) sr9 []) sr10 (encWord (s sr9) ++ encWord (s sr8) ++ s sr10))
      sCont tCont mCont) :
    RRun (.seq (.pushFrame sr8 sr10) (.seq (.clear sr8) (.seq (.pushFrame sr9 sr10) (.seq (.clear sr9) pCont))))
      s sCont (4 + tCont) (max (3 * rtotalLen s + 2) mCont) := by
  let s1 := supd (supd (supd s sr8 []) sr9 []) sr10 (encWord (s sr9) ++ encWord (s sr8) ++ s sr10)
  have hcont' : RRun pCont s1 sCont tCont mCont := hcont
  have hclean := hsub.1
  have hp1 := RRun.pushFrame (by decide : sr8 ≠ sr10) s
  let sa := supd s sr10 (encWord (s sr8) ++ s sr10)
  have hsa_8 : sa sr8 = s sr8 := by dsimp only [sa]; rw [supd_ne12 _ (by decide)]
  have hcl1 := RRun.clear sr8 sa
  let sb := supd sa sr8 []
  have hsb_9 : sb sr9 = s sr9 := by
    dsimp only [sb, sa]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]
  have hsb_10 : sb sr10 = encWord (s sr8) ++ s sr10 := by
    dsimp only [sb, sa]; rw [supd_ne12 _ (by decide), supd_self12]
  have hp2 := RRun.pushFrame (by decide : sr9 ≠ sr10) sb
  rw [hsb_9, hsb_10] at hp2
  let sc := supd sb sr10 (encWord (s sr9) ++ (encWord (s sr8) ++ s sr10))
  have hcl2 := RRun.clear sr9 sc
  have hsfin_eq : supd sc sr9 [] = s1 := by
    funext i
    by_cases hi9 : i = sr9
    · subst hi9; simp [s1, sc, supd]
    · by_cases hi10 : i = sr10
      · subst hi10; simp [s1, sc, sb, sa, supd, List.append_assoc]
      · by_cases hi8 : i = sr8
        · subst hi8; simp [s1, sc, sb, sa, supd]
        · simp [s1, sc, sb, sa, supd, hi9, hi10, hi8]
  have hcl2' : RRun (.clear sr9) sc s1 1 (rtotalLen sc) := hsfin_eq ▸ hcl2
  have h8_le : (s sr8).length ≤ rtotalLen s := by
    rw [rtotalLen_eq_sum12 s]; omega
  have h89_le : (s sr8).length + (s sr9).length ≤ rtotalLen s := by
    rw [rtotalLen_eq_sum12 s]; omega
  have hsa_len : rtotalLen sa = rtotalLen s + 2 * (s sr8).length + 1 := by
    have ha := rtotalLen_supd_eq s sr10 (encWord (s sr8) ++ s sr10)
    change rtotalLen sa + (s sr10).length = rtotalLen s + (encWord (s sr8) ++ s sr10).length at ha
    rw [List.length_append, encWord_len] at ha
    clear * - ha; omega
  have hsb_len : rtotalLen sb ≤ rtotalLen s + (s sr8).length + 1 := by
    have ha := rtotalLen_supd_eq sa sr8 []
    change rtotalLen sb + (sa sr8).length = rtotalLen sa + ([] : Word).length at ha
    rw [hsa_8, List.length_nil] at ha
    clear * - ha hsa_len; omega
  have hsc_len : rtotalLen sc ≤ rtotalLen s + (s sr8).length + 2 * (s sr9).length + 2 := by
    have ha := rtotalLen_supd_eq sb sr10 (encWord (s sr9) ++ (encWord (s sr8) ++ s sr10))
    change rtotalLen sc + (sb sr10).length =
      rtotalLen sb + (encWord (s sr9) ++ (encWord (s sr8) ++ s sr10)).length at ha
    rw [hsb_10] at ha
    simp only [List.length_append, encWord_len] at ha
    clear * - ha hsb_len; omega
  refine (hp1.seq (hcl1.seq (hp2.seq (hcl2'.seq hcont')))).mono (by clear * -; omega) ?_
  apply Nat.max_le.mpr
  refine ⟨le_trans (by clear * - h8_le; omega) (le_max_left _ _), ?_⟩
  apply Nat.max_le.mpr
  refine ⟨le_trans (by clear * - hsa_len h8_le; omega) (le_max_left _ _), ?_⟩
  apply Nat.max_le.mpr
  refine ⟨le_trans (by clear * - hsb_len h89_le; omega) (le_max_left _ _), ?_⟩
  exact Nat.max_le.mpr ⟨le_trans (by clear * - hsc_len h89_le; omega) (le_max_left _ _),
    le_max_right _ _⟩

private theorem substDfsPushWork_run (s : RState 12) (wDrv : Word)
    (h0 : s sr0 = []) (h8 : s sr8 = []) (h9 : s sr9 = [])
    {pCont : RProg 12} {sCont : RState 12} {tCont mCont : Nat}
    (hcont : RRun pCont (supd (supd s sr8 [true]) sr9 (encWord wDrv)) sCont tCont mCont) :
    RRun (.seq (.pushFrame sr0 sr9) (.seq (.clear sr0) (.seq (.pushBit sr8 true) pCont)))
      (outState12 s wDrv) sCont (3 + tCont) (max (rtotalLen s + 3 * wDrv.length + 2) mCont) := by
  let s1 := outState12 s wDrv
  have hp := RRun.pushFrame (by decide : sr0 ≠ sr9) s1
  have hs1_0 : s1 sr0 = wDrv := supd_self12 _ _ _
  have hs1_9 : s1 sr9 = [] := by dsimp only [s1, outState12]; rw [supd_ne12 _ (by decide), h9]
  rw [hs1_0, hs1_9, List.append_nil] at hp
  let s2 := supd s1 sr9 (encWord wDrv)
  have hcl := RRun.clear sr0 s2
  let s3 := supd s2 sr0 []
  have hs3_eq : s3 = supd s sr9 (encWord wDrv) := by
    funext i
    by_cases hi0 : i = sr0
    · subst hi0; simp [s3, supd, h0]
    · by_cases hi9 : i = sr9
      · subst hi9; simp [s3, s2, supd]
      · simp [s3, s2, s1, outState12, supd, hi0, hi9]
  have hcl' : RRun (.clear sr0) s2 (supd s sr9 (encWord wDrv)) 1 (rtotalLen s2) := hs3_eq ▸ hcl
  have hpb := RRun.pushBit sr8 true (supd s sr9 (encWord wDrv))
  have hs_8 : (supd s sr9 (encWord wDrv)) sr8 = [] := by rw [supd_ne12 _ (by decide), h8]
  rw [hs_8] at hpb
  have hfin_eq : supd (supd s sr9 (encWord wDrv)) sr8 [true] =
      supd (supd s sr8 [true]) sr9 (encWord wDrv) := by
    rw [supd_comm12 _ (by decide : sr9 ≠ sr8)]
  have hpb' : RRun (.pushBit sr8 true) (supd s sr9 (encWord wDrv))
      (supd (supd s sr8 [true]) sr9 (encWord wDrv)) 1
      (rtotalLen (supd s sr9 (encWord wDrv)) + 1) := hfin_eq ▸ hpb
  have hs1_len : rtotalLen s1 = rtotalLen s + wDrv.length := rtotalLen_outState12 s h0 wDrv
  have hs2_len : rtotalLen s2 = rtotalLen s + 3 * wDrv.length + 1 := by
    have ha := rtotalLen_supd_eq s1 sr9 (encWord wDrv)
    change rtotalLen s2 + (s1 sr9).length = rtotalLen s1 + (encWord wDrv).length at ha
    rw [hs1_9, List.length_nil, encWord_len, hs1_len] at ha
    clear * - ha; omega
  have hs3_len : rtotalLen (supd s sr9 (encWord wDrv)) = rtotalLen s + 2 * wDrv.length + 1 := by
    have ha := rtotalLen_supd_eq s sr9 (encWord wDrv)
    change rtotalLen (supd s sr9 (encWord wDrv)) + (s sr9).length =
      rtotalLen s + (encWord wDrv).length at ha
    rw [h9, List.length_nil, encWord_len] at ha
    clear * - ha; omega
  refine (hp.seq (hcl'.seq (hpb'.seq hcont))).mono (by clear * -; omega) ?_
  apply Nat.max_le.mpr
  refine ⟨le_trans (by clear * - hs1_len; omega) (le_max_left _ _), ?_⟩
  apply Nat.max_le.mpr
  refine ⟨le_trans (by clear * - hs2_len; omega) (le_max_left _ _), ?_⟩
  exact Nat.max_le.mpr ⟨le_trans (by clear * - hs3_len; omega) (le_max_left _ _), le_max_right _ _⟩

private theorem substDfsPopOut_run (s sEnd : RState 12) (res : Word)
    (hc : CleanSubstState sEnd)
    (h1 : sEnd sr1 = s sr1) (h2 : sEnd sr2 = s sr2) (h3 : sEnd sr3 = s sr3)
    (h4 : sEnd sr4 = s sr4) (h5 : sEnd sr5 = s sr5) (h6 : sEnd sr6 = s sr6)
    (h7 : sEnd sr7 = s sr7) (h11 : sEnd sr11 = s sr11)
    (h8 : sEnd sr8 = []) (h9 : sEnd sr9 = [])
    (h10 : sEnd sr10 = encWord res ++ encWord (s sr9) ++ encWord (s sr8) ++ s sr10) :
    RRun (.popFrame sr10 sr0 .nop (.popFrame sr10 sr9 .nop (.popFrame sr10 sr8 .nop .nop)))
      sEnd (outState12 s res) 3 (rtotalLen sEnd) := by
  let s1 := supd (supd sEnd sr10 (encWord (s sr9) ++ encWord (s sr8) ++ s sr10)) sr0 res
  let s2 := supd (supd s1 sr10 (encWord (s sr8) ++ s sr10)) sr9 (s sr9)
  let s3 := supd (supd s2 sr10 (s sr10)) sr8 (s sr8)
  have hs3_eq : s3 = outState12 s res := by
    funext i
    by_cases hi8 : i = sr8
    · subst hi8; simp [s3, outState12, supd]
    · by_cases hi9 : i = sr9
      · subst hi9; simp [s3, s2, outState12, supd]
      · by_cases hi10 : i = sr10
        · subst hi10; simp [s3, outState12, supd]
        · by_cases hi0 : i = sr0
          · subst hi0; simp [s3, s2, s1, outState12, supd]
          · simp only [s3, s2, s1, outState12]
            rw [supd_ne12 _ hi8, supd_ne12 _ hi10, supd_ne12 _ hi9, supd_ne12 _ hi10,
              supd_ne12 _ hi0, supd_ne12 _ hi10, supd_ne12 _ hi0]
            fin_cases i
            · exact absurd rfl hi0
            · exact h1
            · exact h2
            · exact h3
            · exact h4
            · exact h5
            · exact h6
            · exact h7
            · exact absurd rfl hi8
            · exact absurd rfl hi9
            · exact absurd rfl hi10
            · exact h11
  have hp3 := RRun.popFrameOk (by decide : sr10 ≠ sr8)
    (show s2 sr10 = encWord (s sr8) ++ s sr10 by
      dsimp only [s2]; rw [supd_ne12 _ (by decide), supd_self12])
    (pE := .nop) (RRun.nop s3)
  rw [hs3_eq] at hp3
  have hp2 := RRun.popFrameOk (by decide : sr10 ≠ sr9)
    (show s1 sr10 = encWord (s sr9) ++ (encWord (s sr8) ++ s sr10) by
      dsimp only [s1]; rw [supd_ne12 _ (by decide), supd_self12, List.append_assoc])
    (pE := .nop) hp3
  have hp1 := RRun.popFrameOk (by decide : sr10 ≠ sr0)
    (show sEnd sr10 = encWord res ++ (encWord (s sr9) ++ encWord (s sr8) ++ s sr10) by
      simpa only [List.append_assoc] using h10)
    (pE := .nop) hp2
  have hs1_len : rtotalLen s1 ≤ rtotalLen sEnd := by
    let sa := supd sEnd sr10 (encWord (s sr9) ++ encWord (s sr8) ++ s sr10)
    have ha := rtotalLen_supd_eq sEnd sr10 (encWord (s sr9) ++ encWord (s sr8) ++ s sr10)
    have hb := rtotalLen_supd_eq sa sr0 res
    have hsa_0 : sa sr0 = [] := by dsimp only [sa]; rw [supd_ne12 _ (by decide), hc.1.1]
    change rtotalLen sa + (sEnd sr10).length =
      rtotalLen sEnd + (encWord (s sr9) ++ encWord (s sr8) ++ s sr10).length at ha
    change rtotalLen s1 + (sa sr0).length = rtotalLen sa + res.length at hb
    rw [h10] at ha
    simp only [List.length_append, encWord_len] at ha
    rw [hsa_0, List.length_nil, Nat.add_zero] at hb
    clear * - ha hb; omega
  have hs2_len : rtotalLen s2 ≤ rtotalLen sEnd := by
    let sa := supd s1 sr10 (encWord (s sr8) ++ s sr10)
    have ha := rtotalLen_supd_eq s1 sr10 (encWord (s sr8) ++ s sr10)
    have hb := rtotalLen_supd_eq sa sr9 (s sr9)
    have hs1_10 : s1 sr10 = encWord (s sr9) ++ encWord (s sr8) ++ s sr10 := by
      dsimp only [s1]; rw [supd_ne12 _ (by decide), supd_self12, List.append_assoc]
    have hsa_9 : sa sr9 = [] := by
      dsimp only [sa, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), h9]
    change rtotalLen sa + (s1 sr10).length = rtotalLen s1 + (encWord (s sr8) ++ s sr10).length at ha
    change rtotalLen s2 + (sa sr9).length = rtotalLen sa + (s sr9).length at hb
    rw [hs1_10] at ha
    simp only [List.length_append, encWord_len] at ha
    rw [hsa_9, List.length_nil, Nat.add_zero] at hb
    clear * - ha hb hs1_len; omega
  have hs3_len : rtotalLen s3 ≤ rtotalLen sEnd := by
    let sa := supd s2 sr10 (s sr10)
    have ha := rtotalLen_supd_eq s2 sr10 (s sr10)
    have hb := rtotalLen_supd_eq sa sr8 (s sr8)
    have hs2_10 : s2 sr10 = encWord (s sr8) ++ s sr10 := by
      dsimp only [s2]; rw [supd_ne12 _ (by decide), supd_self12]
    have hsa_8 : sa sr8 = [] := by
      dsimp only [sa, s2, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), h8]
    change rtotalLen sa + (s2 sr10).length = rtotalLen s2 + (s sr10).length at ha
    change rtotalLen s3 + (sa sr8).length = rtotalLen sa + (s sr8).length at hb
    rw [hs2_10] at ha
    simp only [List.length_append, encWord_len] at ha
    rw [hsa_8, List.length_nil, Nat.add_zero] at hb
    clear * - ha hb hs2_len; omega
  have hout_len : rtotalLen (outState12 s res) ≤ rtotalLen sEnd := hs3_eq ▸ hs3_len
  refine hp1.mono le_rfl ?_
  simp only [Nat.max_le]
  clear * - hs1_len hs2_len hout_len; omega

private theorem mul_le_triple (a b c A B C : Nat) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    a * b * c ≤ A * B * C :=
  Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

private theorem dfsSLoop_poly_le {n R_base D_w Psub Pstep Pbase B0 M_max C_sub Ptop : Nat}
    (hM : 1 ≤ M_max) (hPt : 1 ≤ Ptop)
    (hDw : D_w ≤ Ptop) (hPsub : Psub ≤ Ptop) (hPstep : Pstep ≤ Ptop)
    (hPbase : Pbase ≤ Ptop) (hCs : C_sub ≤ Ptop) :
    dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub ≤
      M_max * R_base + (M_max + 1) * (100 * (n + 1) * Ptop ^ 3) * (B0 + 1) := by
  have hp2 : 1 ≤ Ptop ^ 2 := Nat.one_le_pow _ _ hPt
  have hp3 : 1 ≤ Ptop ^ 3 := Nat.one_le_pow _ _ hPt
  have hB1 : 1 ≤ B0 + 1 := Nat.succ_pos B0
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hP2 : Ptop ≤ Ptop ^ 2 := by
    simpa [Nat.pow_two] using Nat.mul_le_mul_left Ptop hPt
  have hP3 : Ptop ^ 2 ≤ Ptop ^ 3 := by
    calc Ptop ^ 2 = Ptop ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ Ptop ^ 2 * Ptop := Nat.mul_le_mul_left _ hPt
      _ = Ptop ^ 3 := (Nat.pow_succ Ptop 2).symm
  have hP13 : Ptop ≤ Ptop ^ 3 := le_trans hP2 hP3
  let Q := (n + 1) * Ptop ^ 3 * (B0 + 1)
  have hQ_Pt : Ptop ^ 3 * (B0 + 1) ≤ Q := by
    have h1 := Nat.mul_le_mul_right (Ptop ^ 3 * (B0 + 1)) hn1
    rw [Nat.one_mul] at h1
    simpa [Q, Nat.mul_assoc] using h1
  have hQ_P3 : Ptop ^ 3 ≤ Q := le_trans (by simpa using Nat.mul_le_mul_left (Ptop ^ 3) hB1) hQ_Pt
  have hQ_n1 : n + 1 ≤ Q := by
    have h1 : n + 1 ≤ (n + 1) * (Ptop ^ 3 * (B0 + 1)) := by
      simpa using Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul hp3 hB1)
    simpa [Q, Nat.mul_assoc] using h1
  have hQ_nP2B : (n + 1) * Ptop ^ 2 * (B0 + 1) ≤ Q :=
      mul_le_triple (n + 1) (Ptop ^ 2) (B0 + 1) (n + 1) (Ptop ^ 3) (B0 + 1) le_rfl hP3 le_rfl
  have hDw_Q : D_w ≤ Q := le_trans hDw (le_trans hP13 hQ_P3)
  have hP2_B : Ptop ^ 2 ≤ Ptop ^ 2 * (B0 + 1) := by simpa using Nat.mul_le_mul_left (Ptop ^ 2) hB1
  have hB_P2B : B0 + 1 ≤ Ptop ^ 2 * (B0 + 1) := by simpa using Nat.mul_le_mul_right (B0 + 1) hp2
  have hP2B_Q : Ptop ^ 2 * (B0 + 1) ≤ Q := le_trans (Nat.mul_le_mul_right (B0 + 1) hP3) hQ_Pt
  have hmul_sub : D_w * Psub ≤ Ptop ^ 2 := by simpa [Nat.pow_two] using Nat.mul_le_mul hDw hPsub
  have hmul_step : D_w * Pstep ≤ Ptop ^ 2 := by simpa [Nat.pow_two] using Nat.mul_le_mul hDw hPstep
  have hEmax : dfsEMax D_w Psub Pstep Pbase B0 ≤ 3 * Ptop ^ 2 + B0 := by unfold dfsEMax; omega
  have hEmaxB : dfsEMax D_w Psub Pstep Pbase B0 + 1 ≤ 4 * (Ptop ^ 2 * (B0 + 1)) := by omega
  have hOutB : dfsOutMax D_w Psub Pstep Pbase B0 ≤ 7 * (Ptop ^ 2 * (B0 + 1)) := by
    unfold dfsOutMax; have : Psub + Pstep + Pbase ≤ 3 * Ptop ^ 2 := by omega
    omega
  have hStk1 : (D_w + 1) * (2 * n * (D_w * Psub + B0) + n) ≤ 10 * Q := by
    have h1 : D_w + 1 ≤ 2 * Ptop := by omega
    have ha : 2 * n * (D_w * Psub + B0) ≤ 4 * (n * Ptop ^ 2 * (B0 + 1)) := by
      have hds : D_w * Psub + B0 ≤ 2 * (Ptop ^ 2 * (B0 + 1)) := by omega
      calc 2 * n * (D_w * Psub + B0) ≤ 2 * n * (2 * (Ptop ^ 2 * (B0 + 1))) := Nat.mul_le_mul_left _ hds
        _ = 4 * (n * Ptop ^ 2 * (B0 + 1)) := by ring
    have hb : n * Ptop ^ 2 * (B0 + 1) ≤ (n + 1) * Ptop ^ 2 * (B0 + 1) :=
      mul_le_triple n (Ptop ^ 2) (B0 + 1) (n + 1) (Ptop ^ 2) (B0 + 1) (Nat.le_succ n) le_rfl le_rfl
    have hc : n ≤ (n + 1) * Ptop ^ 2 * (B0 + 1) := by
      have h1 : 1 ≤ Ptop ^ 2 * (B0 + 1) := Nat.mul_le_mul hp2 hB1
      calc n ≤ n + 1 := Nat.le_succ n
        _ = (n + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 1) * (Ptop ^ 2 * (B0 + 1)) := Nat.mul_le_mul_left _ h1
        _ = (n + 1) * Ptop ^ 2 * (B0 + 1) := by ring
    have h2 : 2 * n * (D_w * Psub + B0) + n ≤ 5 * ((n + 1) * Ptop ^ 2 * (B0 + 1)) := by omega
    calc (D_w + 1) * (2 * n * (D_w * Psub + B0) + n)
        ≤ (2 * Ptop) * (5 * ((n + 1) * Ptop ^ 2 * (B0 + 1))) := Nat.mul_le_mul h1 h2
      _ = 10 * ((n + 1) * (Ptop * Ptop ^ 2) * (B0 + 1)) := by ring
      _ = 10 * Q := by rw [show Ptop * Ptop ^ 2 = Ptop ^ 3 by ring]
  have hStk2 : 3 * (D_w + 1) ≤ 6 * Q := by
    have hP1Q : Ptop ≤ Q := le_trans hP13 hQ_P3
    omega
  have hStk3 : (D_w + 1) * (2 * D_w + 1) ≤ 6 * Q := by
    have h1 : D_w + 1 ≤ 2 * Ptop := by omega
    have h2 : 2 * D_w + 1 ≤ 3 * Ptop := by omega
    have hP2Q : Ptop ^ 2 ≤ Q := le_trans hP3 hQ_P3
    calc (D_w + 1) * (2 * D_w + 1) ≤ (2 * Ptop) * (3 * Ptop) := Nat.mul_le_mul h1 h2
      _ = 6 * Ptop ^ 2 := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left 6 hP2Q
  have hStk4 : (D_w + 2) * (2 * dfsEMax D_w Psub Pstep Pbase B0 + 1) ≤ 24 * Q := by
    have h1 : D_w + 2 ≤ 3 * Ptop := by omega
    have h2 : 2 * dfsEMax D_w Psub Pstep Pbase B0 + 1 ≤ 8 * (Ptop ^ 2 * (B0 + 1)) := by omega
    calc (D_w + 2) * (2 * dfsEMax D_w Psub Pstep Pbase B0 + 1)
        ≤ (3 * Ptop) * (8 * (Ptop ^ 2 * (B0 + 1))) := Nat.mul_le_mul h1 h2
      _ = 24 * (Ptop ^ 3 * (B0 + 1)) := by ring
      _ ≤ 24 * Q := Nat.mul_le_mul_left 24 hQ_Pt
  have hRmax : dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1 ≤ R_base + 49 * Q := by
    unfold dfsRMax; omega
  have hMR : M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1) ≤
      M_max * R_base + M_max * (49 * Q) := by
    calc M_max * (dfsRMax n R_base D_w Psub Pstep Pbase B0 + 2 * D_w + 1)
        ≤ M_max * (R_base + 49 * Q) := Nat.mul_le_mul_left _ hRmax
      _ = M_max * R_base + M_max * (49 * Q) := by ring
  have hCterm : C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1) ≤ 4 * Q := by
    calc C_sub * (dfsEMax D_w Psub Pstep Pbase B0 + 1)
        ≤ Ptop * (4 * (Ptop ^ 2 * (B0 + 1))) := Nat.mul_le_mul hCs hEmaxB
      _ = 4 * (Ptop ^ 3 * (B0 + 1)) := by ring
      _ ≤ 4 * Q := Nat.mul_le_mul_left 4 hQ_Pt
  have hOutterm : (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0 ≤ 56 * Q := by
    calc (2 * n + 8) * dfsOutMax D_w Psub Pstep Pbase B0
        ≤ (8 * (n + 1)) * (7 * (Ptop ^ 2 * (B0 + 1))) := Nat.mul_le_mul (by omega) hOutB
      _ = 56 * ((n + 1) * Ptop ^ 2 * (B0 + 1)) := by ring
      _ ≤ 56 * Q := Nat.mul_le_mul_left 56 hQ_nP2B
  have hSum_le : M_max * (49 * Q) + 75 * Q ≤ (M_max + 1) * (100 * (n + 1) * Ptop ^ 3) * (B0 + 1) := by
    have hcoeff : M_max * 49 + 75 ≤ (M_max + 1) * 100 := by omega
    calc M_max * (49 * Q) + 75 * Q = (M_max * 49 + 75) * Q := by ring
      _ ≤ ((M_max + 1) * 100) * Q := Nat.mul_le_mul_right Q hcoeff
      _ = (M_max + 1) * (100 * (n + 1) * Ptop ^ 3) * (B0 + 1) := by dsimp only [Q]; ring
  unfold dfsSLoop
  have hn10 : n + 10 ≤ 10 * Q := by omega
  have h5Dw : 5 * D_w ≤ 5 * Q := by omega
  omega

private theorem evalRecGen_len_bound {m n : Nat} (t1 : Fin m → Word)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word)
    (Pbase Psub Pstep : Nat)
    (hb_len : ∀ u, (fBase t1 u).length ≤ Pbase + maxWordVec u)
    (h0f_len : ∀ u, maxWordVec (f0f t1 u) ≤ Psub + maxWordVec u)
    (h0t_len : ∀ u, maxWordVec (f0t t1 u) ≤ Psub + maxWordVec u)
    (h1f_len : ∀ u, maxWordVec (f1f t1 u) ≤ Psub + maxWordVec u)
    (h1t_len : ∀ u, maxWordVec (f1t t1 u) ≤ Psub + maxWordVec u)
    (hstep0_len : ∀ u, (fStep0 t1 u).length ≤ Pstep + maxWordVec u)
    (hstep1_len : ∀ u, (fStep1 t1 u).length ≤ Pstep + maxWordVec u) :
    ∀ (w : Word) (u : Fin n → Word),
      (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 w u).length ≤
        w.length * Pstep + Pbase + w.length * Psub + maxWordVec u
  | [], u => by
      simp only [evalRecGen, List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      exact hb_len u
  | false :: ws, u => by
      dsimp only [evalRecGen]
      have hr0 := evalRecGen_len_bound t1 fBase f0f f0t f1f f1t fStep0 fStep1
        Pbase Psub Pstep hb_len h0f_len h0t_len h1f_len h1t_len hstep0_len hstep1_len ws (f0f t1 u)
      have hr1 := evalRecGen_len_bound t1 fBase f0f f0t f1f f1t fStep0 fStep1
        Pbase Psub Pstep hb_len h0f_len h0t_len h1f_len h1t_len hstep0_len hstep1_len ws (f0t t1 u)
      have h0f_u := h0f_len u
      have h0t_u := h0t_len u
      have hs := hstep0_len (cons2Env
        (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f0f t1 u))
        (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f0t t1 u)) u)
      rw [maxWordVec_cons2] at hs
      have hmul1 : (ws.length + 1) * Pstep = Pstep + ws.length * Pstep := by ring
      have hmul2 : (ws.length + 1) * Psub = ws.length * Psub + Psub := by ring
      simp only [List.length_cons]
      omega
  | true :: ws, u => by
      dsimp only [evalRecGen]
      have hr0 := evalRecGen_len_bound t1 fBase f0f f0t f1f f1t fStep0 fStep1
        Pbase Psub Pstep hb_len h0f_len h0t_len h1f_len h1t_len hstep0_len hstep1_len ws (f1f t1 u)
      have hr1 := evalRecGen_len_bound t1 fBase f0f f0t f1f f1t fStep0 fStep1
        Pbase Psub Pstep hb_len h0f_len h0t_len h1f_len h1t_len hstep0_len hstep1_len ws (f1t t1 u)
      have h1f_u := h1f_len u
      have h1t_u := h1t_len u
      have hs := hstep1_len (cons2Env
        (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f1f t1 u))
        (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 ws (f1t t1 u)) u)
      rw [maxWordVec_cons2] at hs
      have hmul1 : (ws.length + 1) * Pstep = Pstep + ws.length * Pstep := by ring
      have hmul2 : (ws.length + 1) * Psub = ws.length * Psub + Psub := by ring
      simp only [List.length_cons]
      omega

private theorem substDfsProg_time_bound {L n cTd dTd cLd dLd cT_sub dT_sub wLen K : Nat}
    (hw : wLen ≤ cLd * (L + 1) ^ dLd)
    (hK : K ≤ 6 * 2 ^ wLen) :
    let X := L + 1
    let dT_drv := max (cTd + dTd + 1) 1
    let cT_drv := max (cTd + dTd + 1) 1
    let dT_loop := max dLd (max dT_sub 1)
    let cT_loop := cLd + cT_sub + 2 * n + 20
    let cT := max cT_drv cT_loop + 17 + n * (4 * n + 8) + 2 * n
    let dT := max dT_drv dT_loop
    4 + (cTd * X ^ dTd + (3 + (n * (4 * n + 8) + 2 * n + 1 +
      (K * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16) + 1 + 3)))) ≤
      2 ^ (cT * X ^ dT) := by
  intro X dT_drv cT_drv dT_loop cT_loop cT dT
  have hX : 1 ≤ X := Nat.succ_pos L
  have hdrv_pow : cTd * X ^ dTd ≤ 2 ^ (cT_drv * X ^ dT_drv) := by
    have hp := poly_le_exp2 cTd dTd L
    have hp1 : (cTd + dTd + 1) * X ^ 1 ≤ cT_drv * X ^ dT_drv :=
      poly_mono_both hX (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    rw [pow_one] at hp1
    exact le_trans hp (Nat.pow_le_pow_right (by decide) hp1)
  have hK_le : K ≤ 6 * 2 ^ (cLd * X ^ dLd) :=
    le_trans hK (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide) hw))
  have hKT_le : K * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16) ≤
      6 * (2 ^ (cLd * X ^ dLd) * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16)) := by
    calc K * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16)
        ≤ (6 * 2 ^ (cLd * X ^ dLd)) * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16) :=
          Nat.mul_le_mul_right _ hK_le
      _ = 6 * (2 ^ (cLd * X ^ dLd) * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16)) := by ring
  have hTsub_pow : 2 ^ (cT_sub * X ^ dT_sub) + (2 * n + 16) ≤ 2 ^ ((cT_sub + 2 * n + 17) * X ^ dT_sub) := by
    simpa [Nat.add_assoc] using (two_pow_poly_add_const (c := cT_sub) (d := dT_sub) (K := 2 * n + 16) hX)
  have hmul_pow : 2 ^ (cLd * X ^ dLd) * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16) ≤
      2 ^ ((cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub) :=
    le_trans (Nat.mul_le_mul_left _ hTsub_pow) (two_pow_poly_mul_two_pow hX)
  have h6_mul : 6 * 2 ^ ((cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub) ≤
      2 ^ (cT_loop * X ^ dT_loop) := by
    have hp1 : 1 ≤ X ^ dT_loop := Nat.one_le_pow _ _ hX
    have h6 : 6 ≤ 2 ^ 3 := by decide
    have hexp : 3 + (cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub ≤ cT_loop * X ^ dT_loop := by
      have h1 : (cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub ≤
          (cLd + cT_sub + 2 * n + 17) * X ^ dT_loop :=
        poly_mono_both hX (by omega) (by dsimp only [dT_loop]; omega)
      have h2 : 3 ≤ 3 * X ^ dT_loop := by simpa using Nat.mul_le_mul_left 3 hp1
      have hr : cT_loop * X ^ dT_loop = (cLd + cT_sub + 2 * n + 17) * X ^ dT_loop + 3 * X ^ dT_loop := by
        dsimp only [cT_loop]; ring
      omega
    calc 6 * 2 ^ ((cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub)
        ≤ 2 ^ 3 * 2 ^ ((cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub) := Nat.mul_le_mul_right _ h6
      _ = 2 ^ (3 + (cLd + (cT_sub + 2 * n + 17)) * X ^ max dLd dT_sub) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (cT_loop * X ^ dT_loop) := Nat.pow_le_pow_right (by decide) hexp
  have hloop_pow : K * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16) ≤ 2 ^ (cT_loop * X ^ dT_loop) :=
    le_trans hKT_le (le_trans (Nat.mul_le_mul_left 6 hmul_pow) h6_mul)
  have hsum_pow : cTd * X ^ dTd + K * (2 ^ (cT_sub * X ^ dT_sub) + 2 * n + 16) ≤
      2 ^ ((max cT_drv cT_loop + 1) * X ^ dT) :=
    le_trans (Nat.add_le_add hdrv_pow hloop_pow) (two_pow_poly_add hX)
  have hconst_pow : 2 ^ ((max cT_drv cT_loop + 1) * X ^ dT) + (15 + n * (4 * n + 8) + 2 * n) ≤
      2 ^ (cT * X ^ dT) := by
    have h1 := two_pow_poly_add_const (c := max cT_drv cT_loop + 1) (d := dT)
      (K := 15 + n * (4 * n + 8) + 2 * n) hX
    exact le_trans h1 (Nat.pow_le_pow_right (by decide)
      (poly_mono_both hX (by dsimp only [cT]; omega) le_rfl))
  omega

private def dfsSpaceMFin (M_max : Nat) : Nat := 3 * M_max + 4
private def dfsSpaceDSFin (dP dTd : Nat) : Nat := 3 * dP + dTd + 1
private def dfsSpaceCSFin (n M_max cP cTd : Nat) : Nat :=
  (M_max + 1) * (100 * (n + 1) * cP ^ 3 + 2 * n + 10) +
    M_max * (2 * n + 4) + cTd + (2 * n + 13) * cP + 20

private theorem substDfsProg_space_bound
    {n rS rPrep rWork rEnd R_base D_w Psub Pstep Pbase B0 M_d M_max C_sub Ptop cTd dTd X cP dP : Nat}
    (hX : 1 ≤ X) (hM : 1 ≤ M_max) (hMd : M_d ≤ M_max) (hcP : 1 ≤ cP)
    (hPtop_def : Ptop = cP * X ^ dP)
    (hDw : D_w ≤ Ptop) (hPsub : Psub ≤ Ptop) (hPstep : Pstep ≤ Ptop)
    (hPbase : Pbase ≤ Ptop) (hCs : C_sub ≤ Ptop)
    (hRbase : R_base ≤ 3 * rS + (2 * n + 2) * (B0 + 1))
    (hsPrep : rPrep ≤ 3 * rS + 2)
    (hsWork : rWork ≤ 3 * rS + 2 * D_w + 4)
    (hsEnd : rEnd ≤ R_base + 24 * (n + 1) * Ptop ^ 3 * (B0 + 1)) :
    max (3 * rS + 2)
      (max (M_d * rPrep + cTd * X ^ dTd)
        (max (rPrep + 3 * D_w + 2)
          (max (rWork + (2 * n + 9) * B0 + n + 7)
            (max (dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub) rEnd)))) ≤
      dfsSpaceMFin M_max * rS + dfsSpaceCSFin n M_max cP cTd * X ^ dfsSpaceDSFin dP dTd * (B0 + 1) := by
  let M_fin := dfsSpaceMFin M_max
  let dS_fin := dfsSpaceDSFin dP dTd
  let cS_fin := dfsSpaceCSFin n M_max cP cTd
  subst hPtop_def
  have hPt_ge1 : 1 ≤ cP * X ^ dP := Nat.mul_le_mul hcP (Nat.one_le_pow _ _ hX)
  have h1_X : 1 ≤ X ^ dS_fin := Nat.one_le_pow _ _ hX
  have hB1 : 1 ≤ B0 + 1 := Nat.succ_pos B0
  have hXd_B : X ^ dS_fin ≤ X ^ dS_fin * (B0 + 1) := by
    simpa using Nat.mul_le_mul_left (X ^ dS_fin) hB1
  have h1_XB : 1 ≤ X ^ dS_fin * (B0 + 1) := le_trans h1_X hXd_B
  have hB_XB : B0 + 1 ≤ X ^ dS_fin * (B0 + 1) := by
    simpa using Nat.mul_le_mul_right (B0 + 1) h1_X
  have hcP_X : cP * X ^ dP ≤ cP * X ^ dS_fin :=
    poly_mono_both hX le_rfl (by dsimp only [dS_fin, dfsSpaceDSFin]; omega)
  have hcP_XB : cP * X ^ dP ≤ cP * X ^ dS_fin * (B0 + 1) := by
    have := Nat.mul_le_mul_left (cP * X ^ dP) hB1
    calc cP * X ^ dP ≤ cP * X ^ dP * (B0 + 1) := by simpa using this
      _ ≤ cP * X ^ dS_fin * (B0 + 1) := Nat.mul_le_mul_right _ hcP_X
  have hP3_pow : (cP * X ^ dP) ^ 3 = cP ^ 3 * X ^ (3 * dP) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm dP 3]
  have hP3_X : (cP * X ^ dP) ^ 3 ≤ cP ^ 3 * X ^ dS_fin := by
    rw [hP3_pow]
    exact poly_mono_both hX le_rfl (by dsimp only [dS_fin, dfsSpaceDSFin]; omega)
  have hTd_X : cTd * X ^ dTd ≤ cTd * X ^ dS_fin :=
    poly_mono_both hX le_rfl (by dsimp only [dS_fin, dfsSpaceDSFin]; omega)
  have hTd_XB : cTd * X ^ dTd ≤ cTd * X ^ dS_fin * (B0 + 1) :=
    le_trans hTd_X (by
      calc cTd * X ^ dS_fin = cTd * X ^ dS_fin * 1 := (Nat.mul_one _).symm
        _ ≤ cTd * X ^ dS_fin * (B0 + 1) := Nat.mul_le_mul_left _ hB1)
  have hDw_XB : D_w ≤ cP * X ^ dS_fin * (B0 + 1) := le_trans hDw hcP_XB
  have hloop_bound := dfsSLoop_poly_le (n := n) (R_base := R_base) (D_w := D_w)
    (Psub := Psub) (Pstep := Pstep) (Pbase := Pbase) (B0 := B0)
    (M_max := M_max) (C_sub := C_sub) (Ptop := cP * X ^ dP)
    hM hPt_ge1 hDw hPsub hPstep hPbase hCs
  have hMRbase : M_max * R_base ≤ 3 * M_max * rS + M_max * (2 * n + 2) * (B0 + 1) := by
    calc M_max * R_base ≤ M_max * (3 * rS + (2 * n + 2) * (B0 + 1)) := Nat.mul_le_mul_left _ hRbase
      _ = 3 * M_max * rS + M_max * (2 * n + 2) * (B0 + 1) := by ring
  have hMR_XB : M_max * (2 * n + 2) * (B0 + 1) ≤ M_max * (2 * n + 2) * X ^ dS_fin * (B0 + 1) := by
    calc M_max * (2 * n + 2) * (B0 + 1) = (M_max * (2 * n + 2)) * 1 * (B0 + 1) := by ring
      _ ≤ (M_max * (2 * n + 2)) * X ^ dS_fin * (B0 + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1_X)
  have hBig1 : (M_max + 1) * (100 * (n + 1) * (cP * X ^ dP) ^ 3) * (B0 + 1) ≤
      (M_max + 1) * (100 * (n + 1) * cP ^ 3) * X ^ dS_fin * (B0 + 1) := by
    calc (M_max + 1) * (100 * (n + 1) * (cP * X ^ dP) ^ 3) * (B0 + 1)
        ≤ (M_max + 1) * (100 * (n + 1) * (cP ^ 3 * X ^ dS_fin)) * (B0 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP3_X))
      _ = (M_max + 1) * (100 * (n + 1) * cP ^ 3) * X ^ dS_fin * (B0 + 1) := by ring
  have hBig2 : 24 * (n + 1) * (cP * X ^ dP) ^ 3 * (B0 + 1) ≤
      24 * (n + 1) * cP ^ 3 * X ^ dS_fin * (B0 + 1) := by
    calc 24 * (n + 1) * (cP * X ^ dP) ^ 3 * (B0 + 1)
        ≤ 24 * (n + 1) * (cP ^ 3 * X ^ dS_fin) * (B0 + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP3_X)
      _ = 24 * (n + 1) * cP ^ 3 * X ^ dS_fin * (B0 + 1) := by ring
  have hMd_prep : M_d * rPrep ≤ 3 * M_max * rS + 2 * M_max := by
    calc M_d * rPrep ≤ M_max * (3 * rS + 2) := Nat.mul_le_mul hMd hsPrep
      _ = 3 * M_max * rS + 2 * M_max := by ring
  have h2M_XB : 2 * M_max ≤ M_max * (2 * n + 4) * X ^ dS_fin * (B0 + 1) := by
    have hc : 2 * M_max ≤ M_max * (2 * n + 4) := by
      have : M_max * (2 * n + 4) = 2 * M_max * n + 4 * M_max := by ring
      omega
    calc 2 * M_max ≤ M_max * (2 * n + 4) := hc
      _ = M_max * (2 * n + 4) * 1 := (Nat.mul_one _).symm
      _ ≤ M_max * (2 * n + 4) * (X ^ dS_fin * (B0 + 1)) := Nat.mul_le_mul_left _ h1_XB
      _ = M_max * (2 * n + 4) * X ^ dS_fin * (B0 + 1) := by ring
  have hExp : cS_fin * X ^ dS_fin * (B0 + 1) =
      (M_max + 1) * (100 * (n + 1) * cP ^ 3) * X ^ dS_fin * (B0 + 1) +
        (M_max + 1) * (2 * n + 10) * X ^ dS_fin * (B0 + 1) +
        M_max * (2 * n + 4) * X ^ dS_fin * (B0 + 1) +
        cTd * X ^ dS_fin * (B0 + 1) +
        (2 * n + 13) * (cP * X ^ dS_fin * (B0 + 1)) +
        20 * (X ^ dS_fin * (B0 + 1)) := by
    dsimp only [cS_fin, dfsSpaceCSFin]; ring
  have hM_fin : M_fin * rS = (3 * M_max + 4) * rS := rfl
  have hM_3 : 3 * rS ≤ M_fin * rS := Nat.mul_le_mul_right rS (by dsimp only [M_fin, dfsSpaceMFin]; omega)
  have hM_3M : 3 * M_max * rS ≤ M_fin * rS :=
    Nat.mul_le_mul_right rS (by dsimp only [M_fin, dfsSpaceMFin]; omega)
  have h2n_B : (2 * n + 9) * B0 ≤ (2 * n + 9) * (X ^ dS_fin * (B0 + 1)) := by
    have : B0 ≤ X ^ dS_fin * (B0 + 1) := le_trans (Nat.le_succ B0) hB_XB
    exact Nat.mul_le_mul_left _ this
  have h2n2_B : (2 * n + 2) * (B0 + 1) ≤ (2 * n + 2) * (X ^ dS_fin * (B0 + 1)) :=
    Nat.mul_le_mul_left _ hB_XB
  have hn7 : n + 11 ≤ (n + 11) * (X ^ dS_fin * (B0 + 1)) := by
    simpa using Nat.mul_le_mul_left (n + 11) h1_XB
  have hM1_2n10 : M_max * (2 * n + 2) * X ^ dS_fin * (B0 + 1) ≤
      (M_max + 1) * (2 * n + 10) * X ^ dS_fin * (B0 + 1) := by
    have hcoeff : M_max * (2 * n + 2) ≤ (M_max + 1) * (2 * n + 10) := by
      have : (M_max + 1) * (2 * n + 10) = M_max * (2 * n + 2) + 8 * M_max + 2 * n + 10 := by ring
      omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
  have hBig2_le : 24 * (n + 1) * cP ^ 3 * X ^ dS_fin * (B0 + 1) ≤
      (M_max + 1) * (100 * (n + 1) * cP ^ 3) * X ^ dS_fin * (B0 + 1) := by
    have hcoeff : 24 * (n + 1) * cP ^ 3 ≤ (M_max + 1) * (100 * (n + 1) * cP ^ 3) := by
      have : 1 ≤ M_max + 1 := Nat.succ_pos M_max
      calc 24 * (n + 1) * cP ^ 3 ≤ 100 * (n + 1) * cP ^ 3 := by
            have := Nat.mul_le_mul_right (cP ^ 3) (by omega : 24 * (n + 1) ≤ 100 * (n + 1))
            simpa [Nat.mul_assoc] using this
        _ = 1 * (100 * (n + 1) * cP ^ 3) := (Nat.one_mul _).symm
        _ ≤ (M_max + 1) * (100 * (n + 1) * cP ^ 3) := Nat.mul_le_mul_right _ this
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
  have h2n2_c : (2 * n + 2) * (X ^ dS_fin * (B0 + 1)) ≤ (2 * n + 13) * (cP * X ^ dS_fin * (B0 + 1)) := by
    have hc : (2 * n + 2) * 1 ≤ (2 * n + 13) * cP := Nat.mul_le_mul (by omega) hcP
    calc (2 * n + 2) * (X ^ dS_fin * (B0 + 1)) = ((2 * n + 2) * 1) * (X ^ dS_fin * (B0 + 1)) := by ring
      _ ≤ ((2 * n + 13) * cP) * (X ^ dS_fin * (B0 + 1)) := Nat.mul_le_mul_right _ hc
      _ = (2 * n + 13) * (cP * X ^ dS_fin * (B0 + 1)) := by ring
  have h3Dw : 3 * D_w ≤ (2 * n + 13) * (cP * X ^ dS_fin * (B0 + 1)) :=
    le_trans (Nat.mul_le_mul_left 3 hDw_XB) (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * n + 13))
  have h2Dw : 2 * D_w ≤ (2 * n + 13) * (cP * X ^ dS_fin * (B0 + 1)) :=
    le_trans (Nat.mul_le_mul_left 2 hDw_XB) (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * n + 13))
  change max (3 * rS + 2)
      (max (M_d * rPrep + cTd * X ^ dTd)
        (max (rPrep + 3 * D_w + 2)
          (max (rWork + (2 * n + 9) * B0 + n + 7)
            (max (dfsSLoop n R_base D_w Psub Pstep Pbase B0 M_max C_sub) rEnd)))) ≤
      M_fin * rS + cS_fin * X ^ dS_fin * (B0 + 1)
  simp only [Nat.max_le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - h1_XB hM_3 hExp; omega
  · clear * - hMd_prep hM_3M h2M_XB hTd_XB hExp; omega
  · clear * - hsPrep hM_3 h3Dw h1_XB hExp; omega
  · have h2n_sum : (2 * n + 9) * (X ^ dS_fin * (B0 + 1)) + (n + 11) * (X ^ dS_fin * (B0 + 1)) ≤
        (M_max + 1) * (2 * n + 10) * X ^ dS_fin * (B0 + 1) + 20 * (X ^ dS_fin * (B0 + 1)) := by
      have hc : (2 * n + 9) + (n + 11) ≤ (M_max + 1) * (2 * n + 10) + 20 := by
        have h2le : 2 ≤ M_max + 1 := by omega
        have h1 : 2 * (2 * n + 10) ≤ (M_max + 1) * (2 * n + 10) :=
          Nat.mul_le_mul_right (2 * n + 10) h2le
        omega
      calc (2 * n + 9) * (X ^ dS_fin * (B0 + 1)) + (n + 11) * (X ^ dS_fin * (B0 + 1))
          = ((2 * n + 9) + (n + 11)) * (X ^ dS_fin * (B0 + 1)) := by ring
        _ ≤ ((M_max + 1) * (2 * n + 10) + 20) * (X ^ dS_fin * (B0 + 1)) := Nat.mul_le_mul_right _ hc
        _ = (M_max + 1) * (2 * n + 10) * X ^ dS_fin * (B0 + 1) + 20 * (X ^ dS_fin * (B0 + 1)) := by ring
    clear * - hsWork hM_3 h2Dw h2n_B hn7 h2n_sum hExp; omega
  · clear * - hloop_bound hMRbase hM_3M hMR_XB hM1_2n10 hBig1 hExp; omega
  · clear * - hsEnd hRbase hM_3 h2n2_B h2n2_c hBig2 hBig2_le hExp; omega

private theorem monoSubRRun {m k : Nat} {P : RProg 12} {f : (Fin m → Word) → (Fin k → Word) → Word}
    {M0 cT0 cS0 dT0 dS0 M_max cT_sub dT_sub C_sub : Nat} (t1 : Fin m → Word)
    (hM : M0 ≤ M_max) (hcT : cT0 ≤ cT_sub) (hdT : dT0 ≤ dT_sub)
    (hC : cS0 * (sumWordVec t1 + 1) ^ dS0 ≤ C_sub)
    (hrun : ∀ (u : Fin k → Word) (s0 : RState 12) (r6 r7 : Word),
      CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 → s0 sr7 = encWordVec u ++ r7 →
      RRun P s0 (outState12 s0 (f t1 u)) (2 ^ (cT0 * (sumWordVec t1 + 1) ^ dT0))
        (M0 * rtotalLen s0 + cS0 * (sumWordVec t1 + 1) ^ dS0 * (maxWordVec u + 1))) :
    ∀ (u : Fin k → Word) (s0 : RState 12) (r6 r7 : Word),
      CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 → s0 sr7 = encWordVec u ++ r7 →
      RRun P s0 (outState12 s0 (f t1 u)) (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + C_sub * (maxWordVec u + 1)) := by
  intro u s0 r6 r7 hc0 h6 h7
  refine (hrun u s0 r6 r7 hc0 h6 h7).mono
    (Nat.pow_le_pow_right (by decide) (poly_mono_both (Nat.succ_pos _) hcT hdT)) ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hM) (Nat.mul_le_mul_right _ hC)

private theorem monoSubVecRRun {m k : Nat} {P : RProg 12}
    {fv : (Fin m → Word) → (Fin k → Word) → Fin k → Word}
    {M0 cT0 cS0 dT0 dS0 M_max cT_sub dT_sub C_sub : Nat} (t1 : Fin m → Word)
    (hM : M0 ≤ M_max) (hcT : cT0 ≤ cT_sub) (hdT : dT0 ≤ dT_sub)
    (hC : cS0 * (sumWordVec t1 + 1) ^ dS0 ≤ C_sub)
    (hrun : ∀ (u : Fin k → Word) (s0 : RState 12) (r6 r7 : Word),
      CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 → s0 sr7 = encWordVec u ++ r7 →
      RRun P s0 (supd s0 sr7 (encWordVec (fv t1 u) ++ s0 sr7))
        (2 ^ (cT0 * (sumWordVec t1 + 1) ^ dT0))
        (M0 * rtotalLen s0 + cS0 * (sumWordVec t1 + 1) ^ dS0 * (maxWordVec u + 1))) :
    ∀ (u : Fin k → Word) (s0 : RState 12) (r6 r7 : Word),
      CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 → s0 sr7 = encWordVec u ++ r7 →
      RRun P s0 (supd s0 sr7 (encWordVec (fv t1 u) ++ s0 sr7))
        (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + C_sub * (maxWordVec u + 1)) := by
  intro u s0 r6 r7 hc0 h6 h7
  refine (hrun u s0 r6 r7 hc0 h6 h7).mono
    (Nat.pow_le_pow_right (by decide) (poly_mono_both (Nat.succ_pos _) hcT hdT)) ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hM) (Nat.mul_le_mul_right _ hC)

private theorem substDfsProg_run_core {m n : Nat}
    (pDrv pBase p0f p0t p1f p1t pStep0 pStep1 : RProg 12)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word)
    (t1 : Fin m → Word) (t0 : Fin n → Word) (s : RState 12) (rem6 rem7 : Word)
    (wDrv : Word)
    (cBase dBase cSub dSub cStep dStep cLd dLd : Nat)
    (M_max M_d cTd dTd cT_sub dT_sub cS_sub dS_sub cP dP : Nat)
    (hsub : CleanSubstState s) (hs6 : s sr6 = encWordVec t1 ++ rem6)
    (hs7 : s sr7 = encWordVec t0 ++ rem7)
    (hcP : 1 ≤ cP) (hMmax : 1 ≤ M_max) (hMd : M_d ≤ M_max)
    (hcP_bounds : max cLd (max cSub (max cStep (max cBase cS_sub))) ≤ cP)
    (hdP_bounds : max dLd (max dSub (max dStep (max dBase dS_sub))) ≤ dP)
    (hwDrv_len : wDrv.length ≤ cLd * (sumWordVec t1 + 1) ^ dLd)
    (hfBase : ∀ u, (fBase t1 u).length ≤ cBase * (sumWordVec t1 + 1) ^ dBase + maxWordVec u)
    (hf0f : ∀ u, maxWordVec (f0f t1 u) ≤ cSub * (sumWordVec t1 + 1) ^ dSub + maxWordVec u)
    (hf0t : ∀ u, maxWordVec (f0t t1 u) ≤ cSub * (sumWordVec t1 + 1) ^ dSub + maxWordVec u)
    (hf1f : ∀ u, maxWordVec (f1f t1 u) ≤ cSub * (sumWordVec t1 + 1) ^ dSub + maxWordVec u)
    (hf1t : ∀ u, maxWordVec (f1t t1 u) ≤ cSub * (sumWordVec t1 + 1) ^ dSub + maxWordVec u)
    (hfSt0 : ∀ u, (fStep0 t1 u).length ≤ cStep * (sumWordVec t1 + 1) ^ dStep + maxWordVec u)
    (hfSt1 : ∀ u, (fStep1 t1 u).length ≤ cStep * (sumWordVec t1 + 1) ^ dStep + maxWordVec u)
    (hDrv_r : ∀ s0 r6, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      RRun pDrv s0 (outState12 s0 wDrv) (cTd * (sumWordVec t1 + 1) ^ dTd)
        (M_d * rtotalLen s0 + cTd * (sumWordVec t1 + 1) ^ dTd))
    (hpBase_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun pBase s0 (outState12 s0 (fBase t1 u)) (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1)))
    (hp0f_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun p0f s0 (supd s0 sr7 (encWordVec (f0f t1 u) ++ s0 sr7))
        (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1)))
    (hp0t_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun p0t s0 (supd s0 sr7 (encWordVec (f0t t1 u) ++ s0 sr7))
        (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1)))
    (hp1f_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun p1f s0 (supd s0 sr7 (encWordVec (f1f t1 u) ++ s0 sr7))
        (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1)))
    (hp1t_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun p1t s0 (supd s0 sr7 (encWordVec (f1t t1 u) ++ s0 sr7))
        (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1)))
    (hpStep0_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun pStep0 s0 (outState12 s0 (fStep0 t1 u)) (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1)))
    (hpStep1_l : ∀ u s0 r6 r7, CleanSubstState s0 → s0 sr6 = encWordVec t1 ++ r6 →
      s0 sr7 = encWordVec u ++ r7 →
      RRun pStep1 s0 (outState12 s0 (fStep1 t1 u)) (2 ^ (cT_sub * (sumWordVec t1 + 1) ^ dT_sub))
        (M_max * rtotalLen s0 + cS_sub * (sumWordVec t1 + 1) ^ dS_sub * (maxWordVec u + 1))) :
    let X := sumWordVec t1 + 1
    let cT := max (max (cTd + dTd + 1) 1) (cLd + cT_sub + 2 * n + 20) + 17 + n * (4 * n + 8) + 2 * n
    let dT := max (max (cTd + dTd + 1) 1) (max dLd (max dT_sub 1))
    RRun (substDfsProg n pDrv pBase p0f p0t p1f p1t pStep0 pStep1) s
      (outState12 s (evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 wDrv t0))
      (2 ^ (cT * X ^ dT))
      (dfsSpaceMFin M_max * rtotalLen s +
        dfsSpaceCSFin n M_max cP cTd * X ^ dfsSpaceDSFin dP dTd * (maxWordVec t0 + 1)) := by
  intro X cT dT
  have hX : 1 ≤ X := Nat.succ_pos (sumWordVec t1)
  let B0 := maxWordVec t0
  let D_w := wDrv.length
  let Pbase := cBase * X ^ dBase
  let Psub := cSub * X ^ dSub
  let Pstep := cStep * X ^ dStep
  let C_sub := cS_sub * X ^ dS_sub
  let Ptop := cP * X ^ dP
  have hcP_l : cLd ≤ cP ∧ cSub ≤ cP ∧ cStep ≤ cP ∧ cBase ≤ cP ∧ cS_sub ≤ cP := by
    omega
  have hdP_l : dLd ≤ dP ∧ dSub ≤ dP ∧ dStep ≤ dP ∧ dBase ≤ dP ∧ dS_sub ≤ dP := by
    omega
  have hDw_Pt : D_w ≤ Ptop := le_trans hwDrv_len (poly_mono_both hX hcP_l.1 hdP_l.1)
  have hPsub_Pt : Psub ≤ Ptop := poly_mono_both hX hcP_l.2.1 hdP_l.2.1
  have hPstep_Pt : Pstep ≤ Ptop := poly_mono_both hX hcP_l.2.2.1 hdP_l.2.2.1
  have hPbase_Pt : Pbase ≤ Ptop := poly_mono_both hX hcP_l.2.2.2.1 hdP_l.2.2.2.1
  have hCs_Pt : C_sub ≤ Ptop := poly_mono_both hX hcP_l.2.2.2.2 hdP_l.2.2.2.2
  let base10 := encWord (s sr9) ++ encWord (s sr8) ++ s sr10
  let sPrep := supd (supd (supd s sr8 []) sr9 []) sr10 base10
  have hc_prep : CleanSubstState sPrep := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [sPrep, supd, hsub.1.1, hsub.1.2.1, hsub.1.2.2.1, hsub.1.2.2.2.1,
        hsub.1.2.2.2.2.1, hsub.1.2.2.2.2.2, hsub.2]
  have hsPrep_6 : sPrep sr6 = encWordVec t1 ++ rem6 := by
    dsimp only [sPrep]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs6]
  have hsPrep_7 : sPrep sr7 = encWordVec t0 ++ rem7 := by
    dsimp only [sPrep]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs7]
  have hsPrep_8 : sPrep sr8 = [] := by
    dsimp only [sPrep]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
  have hsPrep_9 : sPrep sr9 = [] := by
    dsimp only [sPrep]; rw [supd_ne12 _ (by decide), supd_self12]
  have hsPrep_len : rtotalLen sPrep ≤ 3 * rtotalLen s + 2 := by
    have ha := rtotalLen_supd_eq s sr8 []
    let sa := supd s sr8 []
    let sb := supd sa sr9 []
    have hb := rtotalLen_supd_eq sa sr9 []
    have hc := rtotalLen_supd_eq sb sr10 base10
    have h8s : (s sr8).length ≤ rtotalLen s := by rw [rtotalLen_eq_sum12 s]; omega
    have h9s : (s sr9).length ≤ rtotalLen s := by rw [rtotalLen_eq_sum12 s]; omega
    have hsa_9 : sa sr9 = s sr9 := by dsimp only [sa]; rw [supd_ne12 _ (by decide)]
    have hsb_10 : sb sr10 = s sr10 := by
      dsimp only [sb, sa]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]
    change rtotalLen sa + (s sr8).length = rtotalLen s + 0 at ha
    change rtotalLen sb + (sa sr9).length = rtotalLen sa + 0 at hb
    change rtotalLen sPrep + (sb sr10).length = rtotalLen sb + base10.length at hc
    rw [hsa_9] at hb
    rw [hsb_10] at hc
    have hb10 : base10.length = 2 * (s sr9).length + 1 + (2 * (s sr8).length + 1) + (s sr10).length := by
      dsimp only [base10]; simp only [List.length_append, encWord_len]
    clear * - ha hb hc hb10 h8s h9s; omega
  have hdrv_run := hDrv_r sPrep rem6 hc_prep hsPrep_6
  let sWork := supd (supd sPrep sr8 [true]) sr9 (encWord wDrv)
  have hc_work : CleanSubstState sWork := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [sWork, supd, hc_prep.1.1, hc_prep.1.2.1, hc_prep.1.2.2.1, hc_prep.1.2.2.2.1,
        hc_prep.1.2.2.2.2.1, hc_prep.1.2.2.2.2.2, hc_prep.2]
  have hsWork_7 : sWork sr7 = encWordVec t0 ++ rem7 := by
    dsimp only [sWork]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hsPrep_7]
  have hdup_run := dupTopSr7_run t0 sWork rem7 hc_work hsWork_7
  let sInit := supd sWork sr7 (encWordVec t0 ++ sWork sr7)
  have hdfs_init : DfsState t1 rem6 (encWordVec t0 ++ rem7) base10 [.eval wDrv t0] [] sInit := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.1.1]
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.1.2.1]
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.1.2.2.1]
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.1.2.2.2.1]
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.1.2.2.2.2.1]
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.1.2.2.2.2.2]
    · dsimp only [sInit]; rw [supd_ne12 _ (by decide), hc_work.2]
    · dsimp only [sInit, sWork]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), hsPrep_6]
    · dsimp only [sInit, stackSr7]; rw [supd_self12, hsWork_7, List.append_assoc, List.nil_append]
    · dsimp only [sInit, sWork, stackSr8]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_self12]; rfl
    · dsimp only [sInit, sWork, stackSr9]; rw [supd_ne12 _ (by decide), supd_self12, List.append_nil]
    · dsimp only [sInit, sWork, sPrep]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide),
        supd_ne12 _ (by decide), supd_self12, encWordList_nil, List.nil_append]
  have hwf_init : StackWF D_w Psub B0 [.eval wDrv t0] := by
    refine ⟨le_rfl, ?_, trivial⟩
    have : (D_w - wDrv.length) * Psub = 0 := by simp [D_w]
    omega
  have hres_init : ResMatch D_w Psub Pstep Pbase B0 [.eval wDrv t0] [] := by
    simp only [ResMatch, stkResExpect, tailResExpect, List.Forall₂.nil]
  let T_sub := 2 ^ (cT_sub * X ^ dT_sub)
  let K := dfsMeasure [.eval wDrv t0]
  obtain ⟨sEnd, hsEnd_dfs, hloop_run⟩ := substDfsLoop_run m n
    pBase p0f p0t p1f p1t pStep0 pStep1 fBase f0f f0t f1f f1t fStep0 fStep1
    t1 rem6 (encWordVec t0 ++ rem7) base10 D_w Psub Pstep Pbase B0 M_max T_sub C_sub hMmax
    hfBase hf0f hf0t hf1f hf1t hfSt0 hfSt1
    hpBase_l hp0f_l hp0t_l hp1f_l hp1t_l hpStep0_l hpStep1_l
    K [.eval wDrv t0] [] sInit le_rfl hwf_init hres_init hdfs_init
  have hev_out : dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1 K [.eval wDrv t0] [] =
      [evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 wDrv t0] := by
    change dfsEvalFuel t1 fBase f0f f0t f1f f1t fStep0 fStep1
      (dfsMeasure [.eval wDrv t0]) [.eval wDrv t0] [] = _
    rw [dfsEvalFuel_eval t1 fBase f0f f0t f1f f1t fStep0 fStep1 wDrv t0 [] []]
    rfl
  rw [hev_out] at hsEnd_dfs
  let res := evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1 wDrv t0
  have hsEnd_1 : sEnd sr1 = s sr1 := by rw [hsEnd_dfs.1.1.2.1, hsub.1.2.1]
  have hsEnd_2 : sEnd sr2 = s sr2 := by rw [hsEnd_dfs.1.1.2.2.1, hsub.1.2.2.1]
  have hsEnd_3 : sEnd sr3 = s sr3 := by rw [hsEnd_dfs.1.1.2.2.2.1, hsub.1.2.2.2.1]
  have hsEnd_4 : sEnd sr4 = s sr4 := by rw [hsEnd_dfs.1.1.2.2.2.2.1, hsub.1.2.2.2.2.1]
  have hsEnd_5 : sEnd sr5 = s sr5 := by rw [hsEnd_dfs.1.2, hsub.2]
  have hsEnd_6 : sEnd sr6 = s sr6 := by rw [hsEnd_dfs.2.1, hs6]
  have hsEnd_7 : sEnd sr7 = s sr7 := by rw [hsEnd_dfs.2.2.1, hs7]; rfl
  have hsEnd_11 : sEnd sr11 = s sr11 := by rw [hsEnd_dfs.1.1.2.2.2.2.2, hsub.1.2.2.2.2.2]
  have hsEnd_8 : sEnd sr8 = [] := hsEnd_dfs.2.2.2.1
  have hsEnd_9 : sEnd sr9 = [] := hsEnd_dfs.2.2.2.2.1
  have hsEnd_10 : sEnd sr10 = encWord res ++ encWord (s sr9) ++ encWord (s sr8) ++ s sr10 := by
    simpa [encWordList_cons, encWordList_nil, base10, List.append_assoc] using hsEnd_dfs.2.2.2.2.2
  have hpop_run := substDfsPopOut_run s sEnd res hsEnd_dfs.1 hsEnd_1 hsEnd_2 hsEnd_3 hsEnd_4
    hsEnd_5 hsEnd_6 hsEnd_7 hsEnd_11 hsEnd_8 hsEnd_9 hsEnd_10
  have hpw_cont := substDfsPushWork_run sPrep wDrv hc_prep.1.1 hsPrep_8 hsPrep_9
    (hdup_run.seq (hloop_run.seq hpop_run))
  have hall := substDfsPrep_run s hsub (hdrv_run.seq hpw_cont)
  have hK_b : K ≤ 6 * 2 ^ D_w := by
    dsimp only [K, D_w]; simp only [dfsMeasure, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, frameWeight]; omega
  have hT_le := substDfsProg_time_bound (n := n) (cTd := cTd) (dTd := dTd) (cT_sub := cT_sub)
    (dT_sub := dT_sub) hwDrv_len hK_b
  have hRbase_le : (encWordVec t1 ++ rem6).length + (encWordVec t0 ++ rem7).length + base10.length ≤
      3 * rtotalLen s + (2 * n + 2) * (B0 + 1) := by
    have h6s : (encWordVec t1 ++ rem6).length = (s sr6).length := by rw [hs6]
    have h7s : (encWordVec t0 ++ rem7).length = (s sr7).length := by rw [hs7]
    have hb10 : base10.length = 2 * (s sr9).length + 2 * (s sr8).length + (s sr10).length + 2 := by
      dsimp only [base10]; simp only [List.length_append, encWord_len]; omega
    have h2b : 2 ≤ (2 * n + 2) * (B0 + 1) := by
      have h1 : 1 ≤ B0 + 1 := Nat.succ_pos B0
      have h2 := Nat.mul_le_mul_left (2 * n + 2) h1
      rw [Nat.mul_one] at h2
      omega
    rw [h6s, h7s, hb10, rtotalLen_eq_sum12 s]
    clear * - h2b
    omega
  have hsWork_len : rtotalLen sWork ≤ 3 * rtotalLen s + 2 * D_w + 4 := by
    have ha := rtotalLen_supd_eq sPrep sr8 [true]
    let sa := supd sPrep sr8 [true]
    have hb := rtotalLen_supd_eq sa sr9 (encWord wDrv)
    have hsa_9 : sa sr9 = [] := by dsimp only [sa]; rw [supd_ne12 _ (by decide), hsPrep_9]
    change rtotalLen sa + (sPrep sr8).length = rtotalLen sPrep + 1 at ha
    change rtotalLen sWork + (sa sr9).length = rtotalLen sa + (encWord wDrv).length at hb
    rw [hsPrep_8, List.length_nil] at ha
    rw [hsa_9, List.length_nil, encWord_len] at hb
    clear * - ha hb hsPrep_len; omega
  have hPt_ge1 : 1 ≤ Ptop := Nat.mul_le_mul hcP (Nat.one_le_pow _ _ hX)
  have hsEnd_len : rtotalLen sEnd ≤
      ((encWordVec t1 ++ rem6).length + (encWordVec t0 ++ rem7).length + base10.length) +
        24 * (n + 1) * Ptop ^ 3 * (B0 + 1) := by
    have hrt := dfsState_rtotalLen t1 rem6 (encWordVec t0 ++ rem7) base10 [] [res] sEnd hsEnd_dfs
    have hres_len : res.length ≤ D_w * Pstep + Pbase + D_w * Psub + B0 :=
      evalRecGen_len_bound t1 fBase f0f f0t f1f f1t fStep0 fStep1
        Pbase Psub Pstep hfBase hf0f hf0t hf1f hf1t hfSt0 hfSt1 wDrv t0
    have henc1 : (encWordList [res]).length = 2 * res.length + 1 := by
      simp [encWordList_cons, encWordList_nil, encWord_len]
    rw [hrt, henc1]
    simp only [stackSr7, stackSr8, stackSr9, List.length_nil, Nat.add_zero]
    have hp2 : 1 ≤ Ptop ^ 2 := Nat.one_le_pow _ _ hPt_ge1
    have hp3 : 1 ≤ Ptop ^ 3 := Nat.one_le_pow _ _ hPt_ge1
    have hP3 : Ptop ^ 2 ≤ Ptop ^ 3 := by
      calc Ptop ^ 2 = Ptop ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ Ptop ^ 2 * Ptop := Nat.mul_le_mul_left _ hPt_ge1
        _ = Ptop ^ 3 := (Nat.pow_succ Ptop 2).symm
    have hP13 : Ptop ≤ Ptop ^ 3 := le_trans (by
      simpa [Nat.pow_two] using Nat.mul_le_mul_left Ptop hPt_ge1) hP3
    have hm1 : D_w * Pstep ≤ Ptop ^ 2 := by simpa [Nat.pow_two] using Nat.mul_le_mul hDw_Pt hPstep_Pt
    have hm2 : D_w * Psub ≤ Ptop ^ 2 := by simpa [Nat.pow_two] using Nat.mul_le_mul hDw_Pt hPsub_Pt
    have hres_b : 2 * res.length + 1 ≤ 8 * Ptop ^ 3 * (B0 + 1) := by
      have h1 : Ptop ≤ Ptop ^ 3 * (B0 + 1) :=
        le_trans hP13 (by simpa using Nat.mul_le_mul_left (Ptop ^ 3) (Nat.succ_pos B0))
      have h2 : Ptop ^ 2 ≤ Ptop ^ 3 * (B0 + 1) :=
        le_trans hP3 (by simpa using Nat.mul_le_mul_left (Ptop ^ 3) (Nat.succ_pos B0))
      have h3 : B0 + 1 ≤ Ptop ^ 3 * (B0 + 1) := by
        simpa using Nat.mul_le_mul_right (B0 + 1) hp3
      have hbase3 : Pbase ≤ Ptop ^ 3 * (B0 + 1) := le_trans hPbase_Pt h1
      have h8_eq : 8 * (Ptop ^ 3 * (B0 + 1)) = 8 * Ptop ^ 3 * (B0 + 1) := by ring
      clear * - hres_len hm1 hm2 h1 h2 h3 hbase3 h8_eq; omega
    have h8_b : 8 * Ptop ^ 3 * (B0 + 1) ≤ 24 * (n + 1) * Ptop ^ 3 * (B0 + 1) := by
      have h1 : 8 ≤ 24 * (n + 1) := by omega
      have h := Nat.mul_le_mul_right (Ptop ^ 3 * (B0 + 1)) h1
      simpa [Nat.mul_assoc] using h
    clear * - hrt henc1 hres_b h8_b; omega
  have hS_le := substDfsProg_space_bound (n := n) (X := X) (cP := cP) (dP := dP)
    (cTd := cTd) (dTd := dTd) (rS := rtotalLen s) (rPrep := rtotalLen sPrep)
    (rWork := rtotalLen sWork) (rEnd := rtotalLen sEnd)
    (R_base := (encWordVec t1 ++ rem6).length + (encWordVec t0 ++ rem7).length + base10.length)
    (D_w := D_w) (Psub := Psub) (Pstep := Pstep) (Pbase := Pbase) (B0 := B0)
    (M_d := M_d) (M_max := M_max) (C_sub := C_sub) (Ptop := Ptop)
    hX hMmax hMd hcP rfl hDw_Pt hPsub_Pt hPstep_Pt hPbase_Pt hCs_Pt
    hRbase_le hsPrep_len hsWork_len hsEnd_len
  exact hall.mono hT_le hS_le

private theorem max7_mem {a b c d e f g : Nat} :
    let m := max a (max b (max c (max d (max e (max f g)))))
    a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧ f ≤ m ∧ g ≤ m :=
  ⟨Nat.le_max_left _ _,
   le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
   le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)⟩

private theorem max6_mem {a b c d e f : Nat} :
    let m := max a (max b (max c (max d (max e f))))
    a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧ f ≤ m :=
  ⟨Nat.le_max_left _ _,
   le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
   le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
     (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩

private theorem max4_mem {a b c d : Nat} :
    let m := max a (max b (max c d))
    a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m :=
  ⟨Nat.le_max_left _ _,
   le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
   le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
   le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩

/-- Exact polynomial time and space operational correctness of `substDfsProg`. -/
theorem substDfsProg_run {m n : Nat}
    (drv : TieredWordProg (List.replicate m 1) 0)
    (pBase p0f p0t p1f p1t pStep0 pStep1 : RProg 12)
    (fBase : (Fin m → Word) → (Fin n → Word) → Word)
    (f0f f0t f1f f1t : (Fin m → Word) → (Fin n → Word) → Fin n → Word)
    (fStep0 fStep1 : (Fin m → Word) → (Fin (n + 2) → Word) → Word)
    (hBase_len : PolyOutSpec fBase)
    (h0f_len : PolyVecOutSpec f0f) (h0t_len : PolyVecOutSpec f0t)
    (h1f_len : PolyVecOutSpec f1f) (h1t_len : PolyVecOutSpec f1t)
    (hStep0_len : PolyOutSpec fStep0) (hStep1_len : PolyOutSpec fStep1)
    (hpBase : PolyRRunSpec pBase fBase)
    (hp0f : PolyVecRRunSpec p0f f0f) (hp0t : PolyVecRRunSpec p0t f0t)
    (hp1f : PolyVecRRunSpec p1f f1f) (hp1t : PolyVecRRunSpec p1t f1t)
    (hpStep0 : PolyRRunSpec pStep0 fStep0) (hpStep1 : PolyRRunSpec pStep1 fStep1) :
    PolyRRunSpec (substDfsProg n (runTier1FromSr6 m drv) pBase p0f p0t p1f p1t pStep0 pStep1)
      (fun t1 t0 => evalRecGen t1 fBase f0f f0t f1f f1t fStep0 fStep1
        (evalTiered drv (toTier1Env t1)) t0) := by
  obtain ⟨cBase, dBase, _, hfBase⟩ := hBase_len
  obtain ⟨c0f, d0f, _, hf0f⟩ := h0f_len
  obtain ⟨c0t, d0t, _, hf0t⟩ := h0t_len
  obtain ⟨c1f, d1f, _, hf1f⟩ := h1f_len
  obtain ⟨c1t, d1t, _, hf1t⟩ := h1t_len
  obtain ⟨cSt0, dSt0, _, hfSt0⟩ := hStep0_len
  obtain ⟨cSt1, dSt1, _, hfSt1⟩ := hStep1_len
  obtain ⟨M_b, cTb, cSb, dTb, dSb, hMb, hcTb, hcSb, hpBase_r⟩ := hpBase
  obtain ⟨M_0f, cT0f, cS0f, dT0f, dS0f, hM0f, hcT0f, hcS0f, hp0f_r⟩ := hp0f
  obtain ⟨M_0t, cT0t, cS0t, dT0t, dS0t, hM0t, hcT0t, hcS0t, hp0t_r⟩ := hp0t
  obtain ⟨M_1f, cT1f, cS1f, dT1f, dS1f, hM1f, hcT1f, hcS1f, hp1f_r⟩ := hp1f
  obtain ⟨M_1t, cT1t, cS1t, dT1t, dS1t, hM1t, hcT1t, hcS1t, hp1t_r⟩ := hp1t
  obtain ⟨M_s0, cTs0, cSs0, dTs0, dSs0, hMs0, hcTs0, hcSs0, hpStep0_r⟩ := hpStep0
  obtain ⟨M_s1, cTs1, cSs1, dTs1, dSs1, hMs1, hcTs1, hcSs1, hpStep1_r⟩ := hpStep1
  obtain ⟨M_d, cTd, dTd, hMd, hcTd, hDrv_r⟩ := runTier1FromSr6_run drv
  obtain ⟨cLd, dLd, _, hLd⟩ := tieredWordProg_poly_bound drv
  let M_sub := max M_b (max M_0f (max M_0t (max M_1f (max M_1t (max M_s0 M_s1)))))
  let M_max := max M_sub M_d
  let cT_sub := max cTb (max cT0f (max cT0t (max cT1f (max cT1t (max cTs0 cTs1)))))
  let dT_sub := max dTb (max dT0f (max dT0t (max dT1f (max dT1t (max dTs0 dTs1)))))
  let cS_sub := max cSb (max cS0f (max cS0t (max cS1f (max cS1t (max cSs0 cSs1)))))
  let dS_sub := max dSb (max dS0f (max dS0t (max dS1f (max dS1t (max dSs0 dSs1)))))
  let cSub := max c0f (max c0t (max c1f c1t))
  let dSub := max d0f (max d0t (max d1f d1t))
  let cStep := max cSt0 cSt1
  let dStep := max dSt0 dSt1
  let cP := max cLd (max cSub (max cStep (max cBase (max cS_sub 1))))
  let dP := max dLd (max dSub (max dStep (max dBase (max dS_sub 1))))
  let cT := max (max (cTd + dTd + 1) 1) (cLd + cT_sub + 2 * n + 20) + 17 + n * (4 * n + 8) + 2 * n
  let dT := max (max (cTd + dTd + 1) 1) (max dLd (max dT_sub 1))
  let M_fin := dfsSpaceMFin M_max
  let dS_fin := dfsSpaceDSFin dP dTd
  let cS_fin := dfsSpaceCSFin n M_max cP cTd
  refine ⟨M_fin, cT, cS_fin, dT, dS_fin, by dsimp only [M_fin, dfsSpaceMFin]; omega,
    by dsimp only [cT]; omega,
    by dsimp only [cS_fin, dfsSpaceCSFin]; omega,
    fun t1 t0 s rem6 rem7 hsub hs6 hs7 => ?_⟩
  have hX : 1 ≤ sumWordVec t1 + 1 := Nat.succ_pos _
  have hMd_le : M_d ≤ M_max := Nat.le_max_right _ _
  have hMsub_le : M_sub ≤ M_max := Nat.le_max_left _ _
  obtain ⟨hMb0, hM0f0, hM0t0, hM1f0, hM1t0, hMs00, hMs10⟩ :=
    max7_mem (a := M_b) (b := M_0f) (c := M_0t) (d := M_1f) (e := M_1t) (f := M_s0) (g := M_s1)
  have hMb : M_b ≤ M_max := le_trans hMb0 hMsub_le
  have hM0f : M_0f ≤ M_max := le_trans hM0f0 hMsub_le
  have hM0t : M_0t ≤ M_max := le_trans hM0t0 hMsub_le
  have hM1f : M_1f ≤ M_max := le_trans hM1f0 hMsub_le
  have hM1t : M_1t ≤ M_max := le_trans hM1t0 hMsub_le
  have hMs0 : M_s0 ≤ M_max := le_trans hMs00 hMsub_le
  have hMs1 : M_s1 ≤ M_max := le_trans hMs10 hMsub_le
  have hMmax : 1 ≤ M_max := le_trans hMd hMd_le
  obtain ⟨hcP1, hcP2, hcP3, hcP4, hcP5, hcP6⟩ :=
    max6_mem (a := cLd) (b := cSub) (c := cStep) (d := cBase) (e := cS_sub) (f := 1)
  obtain ⟨hdP1, hdP2, hdP3, hdP4, hdP5, _⟩ :=
    max6_mem (a := dLd) (b := dSub) (c := dStep) (d := dBase) (e := dS_sub) (f := 1)
  have hcP : 1 ≤ cP := hcP6
  obtain ⟨hcTb, hcT0f, hcT0t, hcT1f, hcT1t, hcTs0, hcTs1⟩ :=
    max7_mem (a := cTb) (b := cT0f) (c := cT0t) (d := cT1f) (e := cT1t) (f := cTs0) (g := cTs1)
  obtain ⟨hdTb, hdT0f, hdT0t, hdT1f, hdT1t, hdTs0, hdTs1⟩ :=
    max7_mem (a := dTb) (b := dT0f) (c := dT0t) (d := dT1f) (e := dT1t) (f := dTs0) (g := dTs1)
  obtain ⟨hcSb, hcS0f, hcS0t, hcS1f, hcS1t, hcSs0, hcSs1⟩ :=
    max7_mem (a := cSb) (b := cS0f) (c := cS0t) (d := cS1f) (e := cS1t) (f := cSs0) (g := cSs1)
  obtain ⟨hdSb, hdS0f, hdS0t, hdS1f, hdS1t, hdSs0, hdSs1⟩ :=
    max7_mem (a := dSb) (b := dS0f) (c := dS0t) (d := dS1f) (e := dS1t) (f := dSs0) (g := dSs1)
  obtain ⟨hcSub0, hcSub1, hcSub2, hcSub3⟩ :=
    max4_mem (a := c0f) (b := c0t) (c := c1f) (d := c1t)
  obtain ⟨hdSub0, hdSub1, hdSub2, hdSub3⟩ :=
    max4_mem (a := d0f) (b := d0t) (c := d1f) (d := d1t)
  have hcP_b : max cLd (max cSub (max cStep (max cBase cS_sub))) ≤ cP :=
    Nat.max_le.mpr ⟨hcP1, Nat.max_le.mpr ⟨hcP2, Nat.max_le.mpr ⟨hcP3, Nat.max_le.mpr ⟨hcP4, hcP5⟩⟩⟩⟩
  have hdP_b : max dLd (max dSub (max dStep (max dBase dS_sub))) ≤ dP :=
    Nat.max_le.mpr ⟨hdP1, Nat.max_le.mpr ⟨hdP2, Nat.max_le.mpr ⟨hdP3, Nat.max_le.mpr ⟨hdP4, hdP5⟩⟩⟩⟩
  have hCs_b : ∀ {a d}, a ≤ cS_sub → d ≤ dS_sub →
      a * (sumWordVec t1 + 1) ^ d ≤ cS_sub * (sumWordVec t1 + 1) ^ dS_sub :=
    fun ha hd => poly_mono_both hX ha hd
  have hSub_b : ∀ {a d}, a ≤ cSub → d ≤ dSub →
      ∀ u : Fin n → Word, a * (sumWordVec t1 + 1) ^ d + maxWordVec u ≤
        cSub * (sumWordVec t1 + 1) ^ dSub + maxWordVec u :=
    fun ha hd u => Nat.add_le_add_right (poly_mono_both hX ha hd) _
  have hSt_b : ∀ {a d}, a ≤ cStep → d ≤ dStep →
      ∀ u : Fin (n + 2) → Word, a * (sumWordVec t1 + 1) ^ d + maxWordVec u ≤
        cStep * (sumWordVec t1 + 1) ^ dStep + maxWordVec u :=
    fun ha hd u => Nat.add_le_add_right (poly_mono_both hX ha hd) _
  exact substDfsProg_run_core (runTier1FromSr6 m drv) pBase p0f p0t p1f p1t pStep0 pStep1
    fBase f0f f0t f1f f1t fStep0 fStep1 t1 t0 s rem6 rem7 (evalTiered drv (toTier1Env t1))
    cBase dBase cSub dSub cStep dStep cLd dLd M_max M_d cTd dTd cT_sub dT_sub cS_sub dS_sub cP dP
    hsub hs6 hs7 hcP hMmax hMd_le hcP_b hdP_b
    (by have h1 := hLd (toTier1Env t1); rw [sumTierAll_toTier1Env] at h1; exact h1.1)
    (fun u => hfBase t1 u)
    (fun u => le_trans (hf0f t1 u) (hSub_b hcSub0 hdSub0 u))
    (fun u => le_trans (hf0t t1 u) (hSub_b hcSub1 hdSub1 u))
    (fun u => le_trans (hf1f t1 u) (hSub_b hcSub2 hdSub2 u))
    (fun u => le_trans (hf1t t1 u) (hSub_b hcSub3 hdSub3 u))
    (fun u => le_trans (hfSt0 t1 u) (hSt_b (Nat.le_max_left _ _) (Nat.le_max_left _ _) u))
    (fun u => le_trans (hfSt1 t1 u) (hSt_b (Nat.le_max_right _ _) (Nat.le_max_right _ _) u))
    (fun s0 r6 hc0 h6 => hDrv_r t1 s0 r6 hc0 h6)
    (monoSubRRun t1 hMb hcTb hdTb (hCs_b hcSb hdSb)
      (fun u s0 r6 r7 hc0 h6 h7 => hpBase_r t1 u s0 r6 r7 hc0 h6 h7))
    (monoSubVecRRun t1 hM0f hcT0f hdT0f (hCs_b hcS0f hdS0f)
      (fun u s0 r6 r7 hc0 h6 h7 => hp0f_r t1 u s0 r6 r7 hc0 h6 h7))
    (monoSubVecRRun t1 hM0t hcT0t hdT0t (hCs_b hcS0t hdS0t)
      (fun u s0 r6 r7 hc0 h6 h7 => hp0t_r t1 u s0 r6 r7 hc0 h6 h7))
    (monoSubVecRRun t1 hM1f hcT1f hdT1f (hCs_b hcS1f hdS1f)
      (fun u s0 r6 r7 hc0 h6 h7 => hp1f_r t1 u s0 r6 r7 hc0 h6 h7))
    (monoSubVecRRun t1 hM1t hcT1t hdT1t (hCs_b hcS1t hdS1t)
      (fun u s0 r6 r7 hc0 h6 h7 => hp1t_r t1 u s0 r6 r7 hc0 h6 h7))
    (monoSubRRun t1 hMs0 hcTs0 hdTs0 (hCs_b hcSs0 hdSs0)
      (fun u s0 r6 r7 hc0 h6 h7 => hpStep0_r t1 u s0 r6 r7 hc0 h6 h7))
    (monoSubRRun t1 hMs1 hcTs1 hdTs1 (hCs_b hcSs1 hdSs1)
      (fun u s0 r6 r7 hc0 h6 h7 => hpStep1_r t1 u s0 r6 r7 hc0 h6 h7))

end PNP.LeivantMarionTieredPSpaceDFS
