/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH91MultiRoundParallelQueryCore

/-!
# Buss–Hay (1991) Constant-Round Parallel `NP` Query Collapse (`P_{||r}^{NP} = P_{||1}^{NP}`)

This module proves the two flagship constant-round parallel query collapse theorems of Samuel R.
Buss and Louise Hay (*"On truth-table reducibility to SAT"*, *Information and Computation*
**91**(1):86–102, March 1991, `doi:10.1016/0890-5401(91)90075-d`):

1. **Unary Multiplication & Row-Major Census-Product Grid Builders (`unaryMulW`, `gridPairsW`):**
   Provides polynomial-time unary multiplication and row-major Cartesian-product query grid
   generators over `CorePolyTimeFn`, together with exact slice-indexing lemmas for extracting rows
   and individual entries from flattened parallel answer vectors, plus the monotone threshold
   counting lemma (`countTrueBits_threshold_range`).
2. **Flagship Theorem 1 — Two-Round-to-One-Round Collapse (`two_round_collapse_to_one_round`):**
   Proves `P_{||2}^{NP} = P_{||1}^{NP}` (`InMultiRoundParallelNP 2 L ↔ InMultiRoundParallelNP 1 L`)
   via Buss and Hay's constructive census-product protocol (Theorem 2 of BH 1991): in a single
   parallel round of `m + 2 * (m + 1) * (n + 1)` `NP` queries, ask the `m` Round-1 census queries
   `C_1, ..., C_m` together with all `(m + 1) * (n + 1)` pairs `(Q_{c, d}, Acc_{c, d})`. Recover
   `c*` and `d*` deterministically by counting `true` answers, prove by
   `unique_witness_set_at_true_census` that at `(c*, d*)` the Round-1 and Round-2 witness sets are
   uniquely forced to `(S*, T*)`, and conclude `Acc_{c*, d*} = true ↔ M accepts x`.
3. **Flagship Theorem 2 — Inductive Constant-Round Collapse (`buss_hay_constant_round_collapse`):**
   Proves the Round-Fusion Lemma (`fuse_first_two_rounds`: `P_{||(r+2)}^{NP} ⊆ P_{||(r+1)}^{NP}`),
   which recovers both full answer vectors `(a_0, a_1)` in Round 0 using a contiguous `Bit2_{c, d, k}`
   answer slice and forwards `(a_0, a_1)` to rounds `2, ..., r + 1`. By induction on `r`, proves
   `∀ r ≥ 1, P_{||r}^{NP} = P_{||1}^{NP}` (`InMultiRoundParallelNP r L ↔ InMultiRoundParallelNP 1 L`),
   together with the direct `r`-tuple census-uniqueness theorem (`census_tuple_unique_execution`)
   and explicit polynomial product query-count bound `O(∏_{i=1}^r (m_i + 1))`
   (`buss_hay_r_round_product_query_bound`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BH91ConstantRoundCollapseCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ImpagliazzoFiveWorldsCore (InP InNP takeUnary takeUnary_eq core_takeUnary
  dropUnary dropUnary_eq core_dropUnary)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList decodeWordList_encodeWordList
  length_decodeWordList_le encodeWordList_length_le_of_bound
  core_foldWordList core_foldWordList_add core_loopN_bounded
  revWordListW core_revWordListW revWordListW_encodeWordList
  appendWordListW core_appendWordListW appendWordListW_encodeWordList
  mapWordListW core_mapWordListW mapWordListW_encodeWordList
  flatMapWordListW core_flatMapWordListW flatMapWordListW_encodeWordList
  containsWordListW core_containsWordListW containsWordListW_encodeWordList
  countWordListW core_countWordListW countWordListW_eq
  rangeUnaryW core_rangeUnaryW rangeUnaryW_eq
  tailWordListW core_tailWordListW tailWordListW_encodeWordList
  getElemUnaryW core_getElemUnaryW getElemUnaryW_encodeWordList
  unaryWord unaryWord_length unaryMulNat core_unaryMulNat unaryPowNat core_unaryPowNat
  unaryLeW core_unaryLeW)
open PNP.YapThirdLevelCollapseCore (core_headD_false core_isPairWord)
open PNP.BH91MultiRoundParallelQueryCore

/-! ## Section 1: Unary Multiplication, Threshold Counting, and Row-Major Query Grids -/

private def unaryMulStepW (st b : Word) : Word :=
  let rem := fstWord st; let acc := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (b ++ acc)

/-- Unary multiplication: produces a word of exact length `a.length * b.length`. -/
def unaryMulW (a b : Word) : Word :=
  sndWord (Nat.repeat (fun st => unaryMulStepW st b) a.length (pairWord a []))

private theorem repeat_unaryMulStepW (b : Word) :
    ∀ (k : Nat) (rem acc : Word),
      Nat.repeat (fun st => unaryMulStepW st b) k (pairWord rem acc) =
        pairWord (rem.drop k) ((List.replicate (min k rem.length) b).flatten ++ acc)
  | 0, rem, acc => rfl
  | k + 1, rem, acc => by
      change unaryMulStepW (Nat.repeat (fun st => unaryMulStepW st b) k (pairWord rem acc)) b = _
      rw [repeat_unaryMulStepW b k rem acc]
      simp only [unaryMulStepW, fstWord_pairWord, sndWord_pairWord]
      by_cases hlt : k < rem.length
      · have hcons : rem.drop k = rem[k] :: rem.drop (k + 1) := List.drop_eq_getElem_cons hlt
        rw [hcons]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        congr 1
        have hmin1 : min k rem.length = k := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmin2 : min (k + 1) rem.length = k + 1 := Nat.min_eq_left hlt
        rw [hmin1, hmin2, List.replicate_succ, List.flatten_cons, List.append_assoc]
      · have hnil : rem.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hnil' : rem.drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hmin1 : min k rem.length = rem.length := Nat.min_eq_right (by omega)
        have hmin2 : min (k + 1) rem.length = rem.length := Nat.min_eq_right (by omega)
        rw [hnil, hnil', hmin1, hmin2]
        simp

/-- Exact length of `unaryMulW a b` is `a.length * b.length`. -/
@[simp] theorem unaryMulW_length (a b : Word) : (unaryMulW a b).length = a.length * b.length := by
  unfold unaryMulW
  rw [repeat_unaryMulStepW b a.length a [], sndWord_pairWord, Nat.min_self, List.append_nil]
  have hflat : ∀ n : Nat, (List.replicate n b).flatten.length = n * b.length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
        omega
  exact hflat a.length

/-- `unaryMulW` is computable in `CorePolyTimeFn`. -/
theorem core_unaryMulW {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => unaryMulW (aFn u) (bFn u)) := by
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hb_u := core_comp ⟨wb⟩ (core_snd_of core_snd)
  have hstep : CorePolyTimeFn (fun p =>
      unaryMulStepW (fstWord (sndWord p)) (bFn (sndWord (sndWord p)))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_append hb_u hacc))).of_eq fun _ => rfl
  let Cbd := 2 * wa.coeff + wa.coeff * wb.coeff + 2
  let Dbd := max wa.deg (wa.deg + wb.deg)
  have hloop := @core_loopN_bounded aFn (fun u => pairWord (aFn u) [])
    (fun st u => unaryMulStepW st (bFn u))
    ⟨wa⟩ (core_pair ⟨wa⟩ (core_const [])) hstep
    (fun u st => ∃ r acc : Word, st = pairWord r acc ∧ r.length ≤ (aFn u).length ∧
      r.length * (bFn u).length + acc.length ≤ (aFn u).length * (bFn u).length)
    Cbd Dbd
    (fun u => ⟨aFn u, [], rfl, Nat.le_refl _, by simp⟩)
    (fun u _ ⟨r, acc, hst_eq, hr_le, hsum_le⟩ => by
      subst hst_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1_Dbd : 1 ≤ (u.length + 1) ^ Dbd := Nat.pow_pos hn
      have ha_le : (aFn u).length ≤ wa.coeff * (u.length + 1) ^ Dbd :=
        Nat.le_trans (wa.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hab_le : (aFn u).length * (bFn u).length ≤ (wa.coeff * wb.coeff) * (u.length + 1) ^ Dbd := by
        calc (aFn u).length * (bFn u).length
            ≤ (wa.coeff * (u.length + 1) ^ wa.deg) * (wb.coeff * (u.length + 1) ^ wb.deg) :=
                Nat.mul_le_mul (wa.len_le u) (wb.len_le u)
          _ = (wa.coeff * wb.coeff) * ((u.length + 1) ^ wa.deg * (u.length + 1) ^ wb.deg) := by ring
          _ = (wa.coeff * wb.coeff) * (u.length + 1) ^ (wa.deg + wb.deg) := by rw [Nat.pow_add]
          _ ≤ (wa.coeff * wb.coeff) * (u.length + 1) ^ Dbd :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
      have hst_bd : (pairWord r acc).length ≤ Cbd * (u.length + 1) ^ Dbd := by
        rw [pairWord_length]
        have hCbd_eq : Cbd * (u.length + 1) ^ Dbd =
            2 * (wa.coeff * (u.length + 1) ^ Dbd) +
            (wa.coeff * wb.coeff) * (u.length + 1) ^ Dbd + 2 * (u.length + 1) ^ Dbd := by
          dsimp only [Cbd]; ring
        omega
      refine ⟨hst_bd, ?_⟩
      cases r with
      | nil => exact ⟨[], acc, by simp [unaryMulStepW], hr_le, hsum_le⟩
      | cons _ rs =>
          refine ⟨rs, bFn u ++ acc, by simp [unaryMulStepW],
            by simp only [List.length_cons] at hr_le; omega, ?_⟩
          simp only [List.length_cons, Nat.succ_mul] at hsum_le
          rw [List.length_append]
          omega)
  exact core_snd_of hloop

/-- Monotone threshold counting lemma: for `cStar ≤ m`, counting `true` bits of
`[decide (1 ≤ cStar), ..., decide (m ≤ cStar)]` recovers `cStar` exactly. -/
theorem countTrueBits_threshold_range (m cStar : Nat) (hc : cStar ≤ m) :
    countTrueBits ((List.range m).map fun i => decide (i + 1 ≤ cStar)) = cStar := by
  induction m with
  | zero =>
      have : cStar = 0 := Nat.eq_zero_of_le_zero hc
      subst this; rfl
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      unfold countTrueBits
      rw [List.filter_append, List.length_append]
      by_cases hlt : cStar ≤ m
      · have hf : decide (m + 1 ≤ cStar) = false := decide_eq_false (by omega)
        rw [hf]
        simpa [countTrueBits] using ih hlt
      · have heq : cStar = m + 1 := by omega
        subst heq
        have hall : ∀ k : Nat, countTrueBits ((List.range k).map fun i => decide (i + 1 ≤ k + 1)) = k := by
          intro k
          have hmap : ((List.range k).map fun i => decide (i + 1 ≤ k + 1)) = List.replicate k true := by
            apply List.ext_getElem
            · simp
            · intro j hj _
              simp only [List.length_map, List.length_range] at hj
              simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, decide_eq_true_eq]
              omega
          rw [hmap]
          unfold countTrueBits
          have hflt : (List.replicate k true).filter id = List.replicate k true := by
            induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
          rw [hflt, List.length_replicate]
        have h1 := hall m
        unfold countTrueBits at h1
        rw [h1]
        simp

/-- Row-major Cartesian product of `(c, d)` pairs (`0 ≤ c ≤ m`, `0 ≤ d ≤ n`) encoded as
`[pairWord (unaryWord c) (unaryWord d), ...]`. -/
def gridPairsList (m n : Nat) : List Word :=
  (List.range (m + 1)).flatMap fun c =>
    (List.range (n + 1)).map fun d => pairWord (unaryWord c) (unaryWord d)

/-- `gridPairsList m n` has length `(m + 1) * (n + 1)`. -/
@[simp] theorem gridPairsList_length (m n : Nat) :
    (gridPairsList m n).length = (m + 1) * (n + 1) := by
  unfold gridPairsList
  have hflat : ∀ (cs : List Nat),
      (cs.flatMap fun c => (List.range (n + 1)).map fun d => pairWord (unaryWord c) (unaryWord d)).length =
        cs.length * (n + 1) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
          List.length_cons, ih, Nat.succ_mul]
        omega
  have h := hflat (List.range (m + 1))
  simp only [List.length_range] at h
  exact h

/-- Exact row-slice identity: slicing `gridPairsList m n` starting at `c * (n + 1)` of length `n + 1`
gives `[(c, 0), ..., (c, n)]`. -/
theorem gridPairsList_row_slice (m n c : Nat) (hc : c ≤ m) :
    ((gridPairsList m n).drop (c * (n + 1))).take (n + 1) =
      (List.range (n + 1)).map fun d => pairWord (unaryWord c) (unaryWord d) := by
  unfold gridPairsList
  have hsplit : List.range (m + 1) =
      List.range c ++ ([c] ++ (List.range (m - c)).map (· + (c + 1))) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases h1 : i < c
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        by_cases h2 : i = c
        · subst h2; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hpre_len : ((List.range c).flatMap fun c' =>
      (List.range (n + 1)).map fun d => pairWord (unaryWord c') (unaryWord d)).length = c * (n + 1) := by
    have hf : ∀ cs : List Nat,
        (cs.flatMap fun c' => (List.range (n + 1)).map fun d => pairWord (unaryWord c') (unaryWord d)).length =
          cs.length * (n + 1) := by
      intro cs; induction cs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul]; omega
    have h := hf (List.range c)
    simp only [List.length_range] at h
    exact h
  rw [← hpre_len, List.drop_left]
  have hrow_len : ((List.range (n + 1)).map fun d => pairWord (unaryWord c) (unaryWord d)).length =
      n + 1 := by simp
  rw [List.take_append_of_le_length (Nat.le_of_eq hrow_len.symm),
    List.take_of_length_le (Nat.le_of_eq hrow_len)]

/-- Exact element lookup in `gridPairsList m n` at `c * (n + 1) + d` (`c ≤ m`, `d ≤ n`). -/
theorem gridPairsList_getD (m n c d : Nat) (hc : c ≤ m) (hd : d ≤ n) :
    (gridPairsList m n).getD (c * (n + 1) + d) [] = pairWord (unaryWord c) (unaryWord d) := by
  have hrow := gridPairsList_row_slice m n c hc
  have h1 : (((gridPairsList m n).drop (c * (n + 1))).take (n + 1)).getD d [] =
      (gridPairsList m n).getD (c * (n + 1) + d) [] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    have hdlt : d < n + 1 := by omega
    simp [hdlt]
  rw [← h1, hrow]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : d < n + 1),
    Option.map_some, Option.getD_some]

/-- `CorePolyTimeFn`-computable row-major grid generator matching `encodeWordList (gridPairsList m n)`. -/
def gridPairsW (mU nU : Word) : Word :=
  flatMapWordListW
    (fun cU nu => mapWordListW (fun dU cu => pairWord cu dU) (rangeUnaryW (true :: nu)) cU)
    (rangeUnaryW (true :: mU)) nU

/-- `gridPairsW (unaryWord m) (unaryWord n) = encodeWordList (gridPairsList m n)`. -/
@[simp] theorem gridPairsW_eq (m n : Nat) :
    gridPairsW (unaryWord m) (unaryWord n) = encodeWordList (gridPairsList m n) := by
  unfold gridPairsW gridPairsList
  have hm : (true :: unaryWord m).length = m + 1 := by simp [unaryWord_length]
  have hn : (true :: unaryWord n).length = n + 1 := by simp [unaryWord_length]
  rw [rangeUnaryW_eq, hm, flatMapWordListW_encodeWordList]
  congr 1
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro c _
  rw [rangeUnaryW_eq, hn, mapWordListW_encodeWordList, decodeWordList_encodeWordList, List.map_map]
  rfl

private theorem rangeUnaryW_length_le (w : Word) :
    (rangeUnaryW w).length ≤ 3 * (w.length + 1) ^ 2 := by
  rw [rangeUnaryW_eq]
  have h := encodeWordList_length_le_of_bound w.length w.length ((List.range w.length).map unaryWord)
    (by simp)
    (fun u hu => by
      rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; simp [unaryWord_length]; omega)
  have h1 : w.length * (2 * w.length + 1) ≤ 3 * (w.length + 1) ^ 2 := by nlinarith
  exact Nat.le_trans h h1

/-- `gridPairsW` is computable in `CorePolyTimeFn`. -/
theorem core_gridPairsW {mFn nFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => gridPairsW (mFn u) (nFn u)) := by
  have hrow_poly : CorePolyTimeFn (fun p =>
      mapWordListW (fun dU cu => pairWord cu dU) (rangeUnaryW (true :: sndWord p)) (fstWord p)) := by
    have hinner := core_rangeUnaryW (core_consBit_of core_snd true)
    refine core_mapWordListW hinner core_fst (core_pair core_snd core_fst) 15 2 (fun p dU hdU => ?_)
    have hfst : (fstWord p).length ≤ p.length := fstWord_length_le p
    have hsnd : (sndWord p).length ≤ p.length := sndWord_length_le p
    have hlen_r := rangeUnaryW_length_le (true :: sndWord p)
    have hr_le : (rangeUnaryW (true :: sndWord p)).length ≤ 12 * (p.length + 1) ^ 2 := by
      simp only [List.length_cons] at hlen_r
      have : ((sndWord p).length + 1 + 1) ^ 2 ≤ (2 * (p.length + 1)) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have : (2 * (p.length + 1)) ^ 2 = 4 * (p.length + 1) ^ 2 := by ring
      omega
    rw [pairWord_length]
    have hp1 : p.length + 1 ≤ (p.length + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ (p.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    omega
  have hrm := core_rangeUnaryW (core_consBit_of hm true)
  rcases hrm with ⟨wrm⟩
  rcases hn with ⟨wn⟩
  have hrm' : CorePolyTimeFn (fun u => rangeUnaryW (true :: mFn u)) := ⟨wrm⟩
  have hn' : CorePolyTimeFn nFn := ⟨wn⟩
  let C_e := 4 * (wrm.coeff + 2) * (wn.coeff + 2) + 20 * (wn.coeff + 2) ^ 2
  let D_e := max (wrm.deg + wn.deg) (2 * wn.deg)
  refine core_flatMapWordListW hrm' hn' hrow_poly C_e D_e (fun u cU hcU => ?_)
  have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have hc_le : cU.length ≤ wrm.coeff * (u.length + 1) ^ wrm.deg :=
    Nat.le_trans hcU (wrm.len_le u)
  have hnu_le : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ wn.deg := wn.len_le u
  rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
  set N := (true :: nFn u).length
  have hN_le : N ≤ (wn.coeff + 2) * (u.length + 1) ^ wn.deg := by
    have h1 : 1 ≤ (u.length + 1) ^ wn.deg := Nat.pow_pos hn1
    dsimp only [N]; simp only [List.length_cons]; rw [Nat.add_mul]; omega
  have hbd := encodeWordList_length_le_of_bound N (2 * cU.length + N + 1)
    ((List.range N).map fun d => pairWord cU (unaryWord d))
    (by simp)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      rw [pairWord_length, unaryWord_length]; omega)
  have hterm1 : N * (4 * cU.length) ≤ 4 * (wrm.coeff + 2) * (wn.coeff + 2) * (u.length + 1) ^ D_e := by
    have hpow : (u.length + 1) ^ (wrm.deg + wn.deg) ≤ (u.length + 1) ^ D_e :=
      Nat.pow_le_pow_right hn1 (le_max_left _ _)
    calc N * (4 * cU.length)
        ≤ ((wn.coeff + 2) * (u.length + 1) ^ wn.deg) * (4 * (wrm.coeff * (u.length + 1) ^ wrm.deg)) :=
            Nat.mul_le_mul hN_le (Nat.mul_le_mul_left 4 hc_le)
      _ = 4 * wrm.coeff * (wn.coeff + 2) * ((u.length + 1) ^ wrm.deg * (u.length + 1) ^ wn.deg) := by ring
      _ = 4 * wrm.coeff * (wn.coeff + 2) * (u.length + 1) ^ (wrm.deg + wn.deg) := by rw [Nat.pow_add]
      _ ≤ 4 * (wrm.coeff + 2) * (wn.coeff + 2) * (u.length + 1) ^ D_e := by
            have hc2 : 4 * wrm.coeff * (wn.coeff + 2) ≤ 4 * (wrm.coeff + 2) * (wn.coeff + 2) := by nlinarith
            exact Nat.mul_le_mul hc2 hpow
  have hterm2 : N * (2 * N + 3) ≤ 20 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ D_e := by
    have hN_pos : 1 ≤ N := by dsimp only [N]; simp
    have hsq : N * (2 * N + 3) ≤ 5 * (N * N) := by nlinarith
    have hpow : (u.length + 1) ^ (2 * wn.deg) ≤ (u.length + 1) ^ D_e :=
      Nat.pow_le_pow_right hn1 (le_max_right _ _)
    calc N * (2 * N + 3)
        ≤ 5 * (N * N) := hsq
      _ ≤ 5 * (((wn.coeff + 2) * (u.length + 1) ^ wn.deg) * ((wn.coeff + 2) * (u.length + 1) ^ wn.deg)) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul hN_le hN_le)
      _ = 5 * (wn.coeff + 2) ^ 2 * ((u.length + 1) ^ wn.deg * (u.length + 1) ^ wn.deg) := by ring
      _ = 5 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ (2 * wn.deg) := by
            rw [← Nat.pow_add, show wn.deg + wn.deg = 2 * wn.deg by omega]
      _ ≤ 20 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ D_e := by
            have h5 : 5 * (wn.coeff + 2) ^ 2 ≤ 20 * (wn.coeff + 2) ^ 2 := by nlinarith
            exact Nat.mul_le_mul h5 hpow
  have hmul_split : N * (2 * (2 * cU.length + N + 1) + 1) = N * (4 * cU.length) + N * (2 * N + 3) := by ring
  have hCe_eq : C_e * (u.length + 1) ^ D_e =
      4 * (wrm.coeff + 2) * (wn.coeff + 2) * (u.length + 1) ^ D_e +
      20 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ D_e := by
    dsimp only [C_e]; ring
  have hfinal : N * (2 * (2 * cU.length + N + 1) + 1) ≤ C_e * (u.length + 1) ^ D_e := by omega
  exact Nat.le_trans hbd hfinal

/-- Reusable helper for `mapWordListW` wrapping each element `e` of `xsFn` as
`pairWord tag (pairWord (xFn u) e)` in `CorePolyTimeFn`. -/
theorem core_tagQueriesW (tag : Word) {xFn xsFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u =>
      mapWordListW (fun e x => pairWord tag (pairWord x e)) (xsFn u) (xFn u)) := by
  rcases hx with ⟨wx⟩
  rcases hxs with ⟨wxs⟩
  let C := 2 * tag.length + 2 * wx.coeff + wxs.coeff + 4
  let D := max wx.deg wxs.deg
  refine core_mapWordListW ⟨wxs⟩ ⟨wx⟩
    (core_pair (core_const tag) (core_pair core_snd core_fst)) C D (fun u e he => ?_)
  have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
  have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
  have hx_le : (xFn u).length ≤ wx.coeff * (u.length + 1) ^ D :=
    Nat.le_trans (wx.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
  have he_le : e.length ≤ wxs.coeff * (u.length + 1) ^ D :=
    Nat.le_trans he (Nat.le_trans (wxs.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))))
  rw [pairWord_length, pairWord_length]
  have hC_eq : C * (u.length + 1) ^ D =
      (2 * tag.length + 4) * (u.length + 1) ^ D + 2 * (wx.coeff * (u.length + 1) ^ D) +
      wxs.coeff * (u.length + 1) ^ D := by dsimp only [C]; ring
  have htag_le : 2 * tag.length + 2 ≤ (2 * tag.length + 4) * (u.length + 1) ^ D := by nlinarith
  omega

/-- Helper bounding a single `verifyWitnessBatchW` witness size in terms of `|qsW|` and `(cw, kw)`. -/
theorem witnessBatch_poly_bound (qsW : Word) (t cw kw : Nat) (ht : t ≤ (decodeWordList qsW).length) :
    t * (4 * qsW.length + 2 * (cw * (qsW.length + 1) ^ kw) + 3) ≤
      (2 * cw + 7) * (qsW.length + 1) ^ (kw + 2) := by
  have ht_le : t ≤ qsW.length := Nat.le_trans ht (length_decodeWordList_le qsW)
  have hn : 1 ≤ qsW.length + 1 := Nat.succ_pos _
  have h1_kw : 1 ≤ (qsW.length + 1) ^ kw := Nat.pow_pos hn
  have hpow_kw : (qsW.length + 1) ^ kw ≤ (qsW.length + 1) ^ (kw + 1) :=
    Nat.pow_le_pow_right hn (Nat.le_succ kw)
  have hlin_kw : qsW.length + 1 ≤ (qsW.length + 1) ^ (kw + 1) := by
    simpa using Nat.pow_le_pow_right hn (Nat.le_add_left 1 kw)
  have hinner : 4 * qsW.length + 2 * (cw * (qsW.length + 1) ^ kw) + 3 ≤
      (2 * cw + 7) * (qsW.length + 1) ^ (kw + 1) := by
    have h2cw : 2 * (cw * (qsW.length + 1) ^ kw) ≤ (2 * cw) * (qsW.length + 1) ^ (kw + 1) := by
      calc 2 * (cw * (qsW.length + 1) ^ kw) = (2 * cw) * (qsW.length + 1) ^ kw := by ring
        _ ≤ (2 * cw) * (qsW.length + 1) ^ (kw + 1) := Nat.mul_le_mul_left _ hpow_kw
    rw [Nat.add_mul]; omega
  calc t * (4 * qsW.length + 2 * (cw * (qsW.length + 1) ^ kw) + 3)
      ≤ (qsW.length + 1) * ((2 * cw + 7) * (qsW.length + 1) ^ (kw + 1)) :=
          Nat.mul_le_mul (by omega) hinner
    _ = (2 * cw + 7) * (qsW.length + 1) ^ (kw + 2) := by rw [Nat.pow_succ]; ring

/-! ## Section 2: Flagship Theorem 1 — Two-Round-to-One-Round Collapse (`P_{||2}^{NP} = P_{||1}^{NP}`) -/

/-- Concrete `NP` verifier for Buss–Hay's 2-round-to-1-round collapse oracle (`C_c`, `Q_{c, d}`, `Acc_{c, d}`):
- tag `[false, false]`: `C_c(x)` (`pairWord [false, false] (pairWord x cU)`)
- tag `[false, true]`:  `Q_{c, d}(x)` (`pairWord [false, true] (pairWord x (pairWord cU dU))`)
- tag `[true, false]`:  `Acc_{c, d}(x)` (`pairWord [true, false] (pairWord x (pairWord cU dU))`). -/
def bh91TwoRoundVer (M : MultiRoundParallelMachine 2) (verA : Word → Word → Bool)
    (q W : Word) : Bool :=
  isPairWord q && isPairWord (sndWord q) &&
    let tag := fstWord q
    let x := fstWord (sndWord q)
    let arg := sndWord (sndWord q)
    let qs1W := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
    if tag == [false, false] then
      verifyWitnessBatchW verA qs1W arg W
    else if tag == [false, true] then
      isPairWord arg && isPairWord W &&
        let cU := fstWord arg; let dU := sndWord arg
        let W1 := fstWord W; let W2 := sndWord W
        let a1 := charVecW (countWordListW qs1W) (extractWitIdxsW W1)
        let qs2W := M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))
        verifyWitnessBatchW verA qs1W cU W1 && verifyWitnessBatchW verA qs2W dU W2
    else if tag == [true, false] then
      isPairWord arg && isPairWord W &&
        let cU := fstWord arg; let dU := sndWord arg
        let W1 := fstWord W; let W2 := sndWord W
        let a1 := charVecW (countWordListW qs1W) (extractWitIdxsW W1)
        let qs2W := M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))
        let a2 := charVecW (countWordListW qs2W) (extractWitIdxsW W2)
        verifyWitnessBatchW verA qs1W cU W1 && verifyWitnessBatchW verA qs2W dU W2 &&
          M.decideOut (pairWord x (pairWord a1 (pairWord a2 [])))
    else false

/-- `bh91TwoRoundVer` is computable in `CorePolyTimeFn`. -/
theorem core_bh91TwoRoundVer (M : MultiRoundParallelMachine 2) {verA : Word → Word → Bool}
    (hverA : CorePolyTimeFn (fun p => [verA (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun p => [bh91TwoRoundVer M verA (fstWord p) (sndWord p)]) := by
  have hq := core_fst; have hW := core_snd
  have htag := core_fst_of hq; have hsnd := core_snd_of hq
  have hx := core_fst_of hsnd; have harg := core_snd_of hsnd
  have hqs1 := core_comp (M.roundQueryGen_poly ⟨0, by decide⟩) (core_pair hx (core_const []))
  have hcU := core_fst_of harg; have hdU := core_snd_of harg
  have hW1 := core_fst_of hW; have hW2 := core_snd_of hW
  have ha1 := core_charVecW (core_countWordListW hqs1) (core_extractWitIdxsW hW1)
  have hqs2 := core_comp (M.roundQueryGen_poly ⟨1, by decide⟩)
    (core_pair hx (core_pair ha1 (core_const [])))
  have ha2 := core_charVecW (core_countWordListW hqs2) (core_extractWitIdxsW hW2)
  have hvbC := core_verifyWitnessBatchW hverA hqs1 harg hW
  have hvb1 := core_verifyWitnessBatchW hverA hqs1 hcU hW1
  have hvb2 := core_verifyWitnessBatchW hverA hqs2 hdU hW2
  have hdec := core_comp M.decideOut_poly (core_pair hx (core_pair ha1 (core_pair ha2 (core_const []))))
  have hQ := core_andBool (core_andBool (core_isPairWord harg) (core_isPairWord hW))
    (core_andBool hvb1 hvb2)
  have hAcc := core_andBool (core_andBool (core_isPairWord harg) (core_isPairWord hW))
    (core_andBool (core_andBool hvb1 hvb2) hdec)
  have hbr : CorePolyTimeFn (fun p =>
      [let q := fstWord p; let W := sndWord p
       let tag := fstWord q; let x := fstWord (sndWord q); let arg := sndWord (sndWord q)
       let qs1W := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
       if tag == [false, false] then verifyWitnessBatchW verA qs1W arg W
       else if tag == [false, true] then
         isPairWord arg && isPairWord W &&
           (verifyWitnessBatchW verA qs1W (fstWord arg) (fstWord W) &&
            verifyWitnessBatchW verA
              (M.roundQueryGen ⟨1, by decide⟩
                (pairWord x (pairWord (charVecW (countWordListW qs1W) (extractWitIdxsW (fstWord W))) [])))
              (sndWord arg) (sndWord W))
       else if tag == [true, false] then
         isPairWord arg && isPairWord W &&
           (verifyWitnessBatchW verA qs1W (fstWord arg) (fstWord W) &&
            verifyWitnessBatchW verA
              (M.roundQueryGen ⟨1, by decide⟩
                (pairWord x (pairWord (charVecW (countWordListW qs1W) (extractWitIdxsW (fstWord W))) [])))
              (sndWord arg) (sndWord W) &&
            M.decideOut (pairWord x (pairWord (charVecW (countWordListW qs1W) (extractWitIdxsW (fstWord W)))
              (pairWord (charVecW (countWordListW (M.roundQueryGen ⟨1, by decide⟩
                (pairWord x (pairWord (charVecW (countWordListW qs1W) (extractWitIdxsW (fstWord W))) []))))
                (extractWitIdxsW (sndWord W))) []))))
       else false]) :=
    (core_iteBool (core_eq htag (core_const [false, false])) hvbC
      (core_iteBool (core_eq htag (core_const [false, true])) hQ
        (core_iteBool (core_eq htag (core_const [true, false])) hAcc (core_const [false])))).of_eq
      fun p => by dsimp only; split_ifs <;> rfl
  exact (core_andBool (core_andBool (core_isPairWord hq) (core_isPairWord hsnd)) hbr).of_eq fun p => by
    simp only [bh91TwoRoundVer, Bool.and_assoc]

/-- **Flagship Theorem 1 (Buss–Hay 1991, Theorem 2 — Constructive Two-Round-to-One-Round Collapse):**
For every `M : MultiRoundParallelMachine 2` with `NP` oracle `A ∈ InNP`, there exist a concrete
`NP` oracle `B ∈ InNP` and a `1`-round parallel machine `M₁ : MultiRoundParallelMachine 1`
deciding the exact same language using `m(x) + 2 * (m(x) + 1) * (n(x) + 1)` queries in its single
parallel round (where `m(x)` is Round-1's batch size and `n(x)` is an explicit polynomial upper
bound on Round-2's batch size). -/
theorem two_round_collapse_constructive {A : Word → Bool} (hA : InNP A)
    (M : MultiRoundParallelMachine 2) :
    ∃ (B : Word → Bool) (_ : InNP B) (M₁ : MultiRoundParallelMachine 1) (nBound : Word → Nat),
      (∀ x : Word, M₁.eval B x = M.eval A x) ∧
      (∀ x : Word,
        (execRoundQueries M₁ B x ⟨0, by decide⟩).length =
          (execRoundQueries M A x ⟨0, by decide⟩).length +
            2 * ((execRoundQueries M A x ⟨0, by decide⟩).length + 1) * (nBound x + 1)) := by
  obtain ⟨verA, cw, kw, hverA, hcompA, hsoundA⟩ := inNP_has_core_verifier hA
  let qs1W (x : Word) : Word := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
  have hqs1_poly : CorePolyTimeFn qs1W :=
    core_comp (M.roundQueryGen_poly ⟨0, by decide⟩) (core_pair core_id (core_const []))
  rcases hqs1_poly with ⟨wq1⟩
  have hqs1_poly' : CorePolyTimeFn qs1W := ⟨wq1⟩
  rcases M.roundQueryGen_poly ⟨1, by decide⟩ with ⟨wq2⟩
  have hqs2_poly' : CorePolyTimeFn (M.roundQueryGen ⟨1, by decide⟩) := ⟨wq2⟩
  -- Uniform polynomial upper bound on Round-2 query batch size & bit-length over ALL `a` of length `m(x)`.
  let nBound (x : Word) : Nat :=
    wq2.coeff * (2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3) ^ wq2.deg
  have hnBound_ge : ∀ (x a : Word), a.length = (decodeWordList (qs1W x)).length →
      (M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a []))).length ≤ nBound x := by
    intro x a ha
    have hlen : (pairWord x (pairWord a [])).length + 1 =
        2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3 := by
      rw [pairWord_length, pairWord_length, ha]; simp; omega
    have hle := wq2.len_le (pairWord x (pairWord a []))
    rw [hlen] at hle
    exact hle
  have hnBoundU_poly : CorePolyTimeFn (fun x => unaryWord (nBound x)) := by
    have hmU := core_countWordListW hqs1_poly'
    have hbase : CorePolyTimeFn (fun x =>
        x ++ x ++ countWordListW (qs1W x) ++ countWordListW (qs1W x) ++ [true, true]) :=
      core_append (core_append (core_append (core_append core_id core_id) hmU) hmU) (core_const [true, true])
    exact (core_polyUnary wq2.coeff wq2.deg hbase).of_eq fun x => by
      simp only [nBound, List.length_append, countWordListW_eq, unaryWord_length, List.length_cons,
        List.length_nil]
      congr 1; congr 1; congr 1; omega
  -- Explicit polynomial witness-length bound `(Cw, Kw)` for `bh91TwoRoundVer M verA`.
  let Cq1 := wq1.coeff + 1
  let Dq1 := wq1.deg
  let C_in2 := 2 + 2 * wq1.coeff + 4
  let D_in2 := max 1 wq1.deg
  let Cq2 := wq2.coeff * C_in2 ^ wq2.deg + 1
  let Dq2 := D_in2 * wq2.deg
  let Cw := 2 * (2 * cw + 7) * Cq1 ^ (kw + 2) + (2 * cw + 7) * Cq2 ^ (kw + 2) + 2
  let Kw := max (Dq1 * (kw + 2)) (Dq2 * (kw + 2))
  let B (q : Word) : Bool :=
    @decide (∃ W : Word, W.length ≤ Cw * (q.length + 1) ^ Kw ∧ bh91TwoRoundVer M verA q W = true)
      (Classical.dec _)
  have hB_inNP : InNP B :=
    core_polyVerifier_implies_inNP (bh91TwoRoundVer M verA) Cw Kw
      (core_bh91TwoRoundVer M hverA) fun q => by
        dsimp only [B]; exact @decide_eq_true_iff _ (Classical.dec _)
  have hW1_bd : ∀ (q x : Word) (W1 : Word), x.length ≤ q.length →
      W1.length ≤ (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) →
      W1.length ≤ (2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw := by
    intro q x W1 hx hW1
    have hq1_le : (qs1W x).length + 1 ≤ Cq1 * (q.length + 1) ^ Dq1 := by
      have h1 : (qs1W x).length ≤ wq1.coeff * (q.length + 1) ^ Dq1 :=
        Nat.le_trans (wq1.len_le x)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _))
      have h2 : 1 ≤ (q.length + 1) ^ Dq1 := Nat.pow_pos (Nat.succ_pos _)
      dsimp only [Cq1]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (q.length + 1) ^ (Dq1 * (kw + 2)) ≤ (q.length + 1) ^ Kw :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    calc W1.length
        ≤ (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) := hW1
      _ ≤ (2 * cw + 7) * (Cq1 * (q.length + 1) ^ Dq1) ^ (kw + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1_le _)
      _ = (2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ (Dq1 * (kw + 2)) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ (2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw := Nat.mul_le_mul_left _ hpow
  have hW2_bd : ∀ (q x a1 : Word) (W2 : Word),
      x.length ≤ q.length → a1.length = (decodeWordList (qs1W x)).length →
      let qs2W := M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))
      W2.length ≤ (2 * cw + 7) * (qs2W.length + 1) ^ (kw + 2) →
      W2.length ≤ (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw := by
    intro q x a1 W2 hx ha1 qs2W hW2
    have hn : 1 ≤ q.length + 1 := Nat.succ_pos _
    have h1_D : 1 ≤ (q.length + 1) ^ D_in2 := Nat.pow_pos hn
    have hq_D : q.length + 1 ≤ (q.length + 1) ^ D_in2 := by
      simpa using Nat.pow_le_pow_right hn (le_max_left 1 wq1.deg)
    have hq1_D : (q.length + 1) ^ wq1.deg ≤ (q.length + 1) ^ D_in2 :=
      Nat.pow_le_pow_right hn (le_max_right 1 wq1.deg)
    have hm_le : (decodeWordList (qs1W x)).length ≤ wq1.coeff * (q.length + 1) ^ D_in2 :=
      Nat.le_trans (length_decodeWordList_le _)
        (Nat.le_trans (wq1.len_le x)
          (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _) hq1_D)))
    have hin_le : 2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3 ≤ C_in2 * (q.length + 1) ^ D_in2 := by
      have h2m : 2 * (decodeWordList (qs1W x)).length ≤ (2 * wq1.coeff) * (q.length + 1) ^ D_in2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hm_le
      have hC : C_in2 * (q.length + 1) ^ D_in2 =
          2 * (q.length + 1) ^ D_in2 + (2 * wq1.coeff) * (q.length + 1) ^ D_in2 +
          4 * (q.length + 1) ^ D_in2 := by dsimp only [C_in2]; ring
      omega
    have hqs2_le : qs2W.length + 1 ≤ Cq2 * (q.length + 1) ^ Dq2 := by
      have h1 : qs2W.length ≤ nBound x := hnBound_ge x a1 ha1
      have h2 : nBound x ≤ wq2.coeff * C_in2 ^ wq2.deg * (q.length + 1) ^ Dq2 := by
        dsimp only [nBound, Dq2]
        calc wq2.coeff * (2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3) ^ wq2.deg
            ≤ wq2.coeff * (C_in2 * (q.length + 1) ^ D_in2) ^ wq2.deg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin_le _)
          _ = wq2.coeff * C_in2 ^ wq2.deg * (q.length + 1) ^ (D_in2 * wq2.deg) := by
                rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      have h1_Dq2 : 1 ≤ (q.length + 1) ^ Dq2 := Nat.pow_pos hn
      dsimp only [Cq2]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (q.length + 1) ^ (Dq2 * (kw + 2)) ≤ (q.length + 1) ^ Kw :=
      Nat.pow_le_pow_right hn (le_max_right _ _)
    calc W2.length
        ≤ (2 * cw + 7) * (qs2W.length + 1) ^ (kw + 2) := hW2
      _ ≤ (2 * cw + 7) * (Cq2 * (q.length + 1) ^ Dq2) ^ (kw + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqs2_le _)
      _ = (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ (Dq2 * (kw + 2)) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw := Nat.mul_le_mul_left _ hpow
  -- Exact soundness & completeness of `B` on `C_c`, `Q_{c*, d}`, and `Acc_{c*, d*}`.
  have hB_C : ∀ (x : Word) (c : Nat),
      B (pairWord [false, false] (pairWord x (unaryWord c))) =
        decide (c ≤ countYes A (decodeWordList (qs1W x))) := by
    intro x c
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]
    rw [@decide_eq_true_iff _ (Classical.dec _), decide_eq_true_iff]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [bh91TwoRoundVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, Bool.true_and] at hW
      have := (verifyWitnessBatchW_sound hsoundA (qs1W x) (unaryWord c) W hW).2.2.2
      simpa [unaryWord_length] using this
    · intro hcnt
      obtain ⟨W, hW_le, hW_ok⟩ := exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) c hcnt
      have hW_poly := witnessBatch_poly_bound (qs1W x) c cw kw
        (Nat.le_trans hcnt (countYes_le_length A _))
      have hx_le : x.length ≤ (pairWord [false, false] (pairWord x (unaryWord c))).length := by
        rw [pairWord_length, pairWord_length]; omega
      have h1 := hW1_bd _ x W hx_le (Nat.le_trans hW_le hW_poly)
      have hCw : (2 * cw + 7) * Cq1 ^ (kw + 2) ≤ Cw := by
        dsimp only [Cw]; rw [Nat.mul_assoc]; omega
      refine ⟨W, Nat.le_trans h1 (Nat.mul_le_mul_right _ hCw), ?_⟩
      simp only [bh91TwoRoundVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, Bool.true_and]
      exact hW_ok
  have hB_Q_at_cStar : ∀ (x : Word) (d : Nat),
      let qs1 := decodeWordList (qs1W x)
      let cStar := countYes A qs1
      let a1 := qs1.map A
      let qs2 := decodeWordList (M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 [])))
      B (pairWord [false, true] (pairWord x (pairWord (unaryWord cStar) (unaryWord d)))) =
        decide (d ≤ countYes A qs2) := by
    intro x d qs1 cStar a1 qs2
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]
    rw [@decide_eq_true_iff _ (Classical.dec _), decide_eq_true_iff]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [bh91TwoRoundVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([false, true] == [false, false]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hW
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        (fstWord W) (unaryWord_length cStar) hW.2.1
      rw [ha1_eq] at hW
      have := (verifyWitnessBatchW_sound hsoundA
        (M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))) (unaryWord d)
        (sndWord W) hW.2.2).2.2.2
      simpa [unaryWord_length, qs2] using this
    · intro hcnt
      obtain ⟨W1, hW1_le, hW1_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cStar (Nat.le_refl cStar)
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        W1 (unaryWord_length cStar) hW1_ok
      set qs2W := M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))
      obtain ⟨W2, hW2_le, hW2_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA qs2W d hcnt
      let q := pairWord [false, true] (pairWord x (pairWord (unaryWord cStar) (unaryWord d)))
      have hx_le : x.length ≤ q.length := by
        dsimp only [q]; rw [pairWord_length, pairWord_length]; omega
      have h1 := hW1_bd q x W1 hx_le
        (Nat.le_trans hW1_le (witnessBatch_poly_bound (qs1W x) cStar cw kw (countYes_le_length A _)))
      have h2 := hW2_bd q x a1 W2 hx_le (by simp [a1, qs1])
        (Nat.le_trans hW2_le (witnessBatch_poly_bound qs2W d cw kw (Nat.le_trans hcnt (countYes_le_length A _))))
      have h1_Kw : 1 ≤ (q.length + 1) ^ Kw := Nat.pow_pos (Nat.succ_pos _)
      have hW_len : (pairWord W1 W2).length ≤ Cw * (q.length + 1) ^ Kw := by
        rw [pairWord_length]
        have hCw_eq : Cw * (q.length + 1) ^ Kw =
            2 * ((2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw) +
            (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw + 2 * (q.length + 1) ^ Kw := by
          dsimp only [Cw]; ring
        omega
      refine ⟨pairWord W1 W2, hW_len, ?_⟩
      simp only [bh91TwoRoundVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([false, true] == [false, false]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true]
      rw [ha1_eq]
      exact ⟨hW1_ok, hW2_ok⟩
  have hB_Acc_at_true : ∀ (x : Word),
      let qs1 := decodeWordList (qs1W x)
      let cStar := countYes A qs1
      let a1 := qs1.map A
      let qs2 := decodeWordList (M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 [])))
      let dStar := countYes A qs2
      B (pairWord [true, false] (pairWord x (pairWord (unaryWord cStar) (unaryWord dStar)))) =
        M.eval A x := by
    intro x qs1 cStar a1 qs2 dStar
    have hhist2 : execHistory M A x 2 (Nat.le_refl 2) = [a1, qs2.map A] := rfl
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]
    rw [@decide_eq_true_iff _ (Classical.dec _)]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [bh91TwoRoundVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true, false] == [false, false]) = false from rfl,
        show ([true, false] == [false, true]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hW
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        (fstWord W) (unaryWord_length cStar) hW.2.1.1
      rw [ha1_eq] at hW
      have ha2_eq := charVecW_extractWitIdxsW_eq_answers hsoundA
        (M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))) (unaryWord dStar)
        (sndWord W) (unaryWord_length dStar) hW.2.1.2
      rw [ha2_eq] at hW
      unfold MultiRoundParallelMachine.eval
      rw [hhist2]
      exact hW.2.2
    · intro hMeval
      obtain ⟨W1, hW1_le, hW1_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cStar (Nat.le_refl cStar)
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        W1 (unaryWord_length cStar) hW1_ok
      set qs2W := M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))
      obtain ⟨W2, hW2_le, hW2_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA qs2W dStar (Nat.le_refl dStar)
      have ha2_eq := charVecW_extractWitIdxsW_eq_answers hsoundA qs2W (unaryWord dStar)
        W2 (unaryWord_length dStar) hW2_ok
      let q := pairWord [true, false] (pairWord x (pairWord (unaryWord cStar) (unaryWord dStar)))
      have hx_le : x.length ≤ q.length := by
        dsimp only [q]; rw [pairWord_length, pairWord_length]; omega
      have h1 := hW1_bd q x W1 hx_le
        (Nat.le_trans hW1_le (witnessBatch_poly_bound (qs1W x) cStar cw kw (countYes_le_length A _)))
      have h2 := hW2_bd q x a1 W2 hx_le (by simp [a1, qs1])
        (Nat.le_trans hW2_le (witnessBatch_poly_bound qs2W dStar cw kw (countYes_le_length A _)))
      have h1_Kw : 1 ≤ (q.length + 1) ^ Kw := Nat.pow_pos (Nat.succ_pos _)
      have hW_len : (pairWord W1 W2).length ≤ Cw * (q.length + 1) ^ Kw := by
        rw [pairWord_length]
        have hCw_eq : Cw * (q.length + 1) ^ Kw =
            2 * ((2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw) +
            (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw + 2 * (q.length + 1) ^ Kw := by
          dsimp only [Cw]; ring
        omega
      refine ⟨pairWord W1 W2, hW_len, ?_⟩
      simp only [bh91TwoRoundVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true, false] == [false, false]) = false from rfl,
        show ([true, false] == [false, true]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true]
      rw [ha1_eq, ha2_eq]
      unfold MultiRoundParallelMachine.eval at hMeval
      rw [hhist2] at hMeval
      exact ⟨⟨hW1_ok, hW2_ok⟩, hMeval⟩
  -- Build the 1-round parallel machine `M₁` querying `[C_1..C_m] ++ [Q_{c,d}] ++ [Acc_{c,d}]`.
  let mU (x : Word) : Word := countWordListW (qs1W x)
  let nU (x : Word) : Word := unaryWord (nBound x)
  have hmU_poly : CorePolyTimeFn mU := core_countWordListW hqs1_poly'
  let cRangeW (x : Word) : Word :=
    mapWordListW (fun jU _ => true :: jU) (rangeUnaryW (mU x)) []
  have hcRange_poly : CorePolyTimeFn cRangeW := by
    have hr := core_rangeUnaryW hmU_poly
    rcases hr with ⟨wr⟩
    refine core_mapWordListW ⟨wr⟩ (core_const []) (core_consBit_of core_fst true)
      (wr.coeff + 1) wr.deg (fun u w hw => by
        have h1 : 1 ≤ (u.length + 1) ^ wr.deg := Nat.pow_pos (Nat.succ_pos _)
        have := wr.len_le u
        simp only [List.length_cons]; rw [Nat.add_mul, Nat.one_mul]; omega)
  let cQueriesW (x : Word) : Word :=
    mapWordListW (fun cU y => pairWord [false, false] (pairWord y cU)) (cRangeW x) x
  let qQueriesW (x : Word) : Word :=
    mapWordListW (fun cd y => pairWord [false, true] (pairWord y cd)) (gridPairsW (mU x) (nU x)) x
  let accQueriesW (x : Word) : Word :=
    mapWordListW (fun cd y => pairWord [true, false] (pairWord y cd)) (gridPairsW (mU x) (nU x)) x
  let allQueriesW (p : Word) : Word :=
    let x := fstWord p
    appendWordListW (cQueriesW x) (appendWordListW (qQueriesW x) (accQueriesW x))
  have hallQueries_poly : CorePolyTimeFn allQueriesW := by
    have hgp := core_gridPairsW hmU_poly hnBoundU_poly
    have hC := core_tagQueriesW [false, false] core_id hcRange_poly
    have hQ := core_tagQueriesW [false, true] core_id hgp
    have hAcc := core_tagQueriesW [true, false] core_id hgp
    exact core_comp (core_appendWordListW hC (core_appendWordListW hQ hAcc)) core_fst
  let postDec (p : Word) : Bool :=
    let x := fstWord p
    let ans := getElemUnaryW (sndWord p) []
    let mu := mU x
    let nu := nU x
    let cStarU := countTrueBitsW (takeUnary mu ans)
    let rowOff := unaryMulW cStarU (true :: nu)
    let qRow := takeUnary nu (dropUnary (true :: (mu ++ rowOff)) ans)
    let dStarU := countTrueBitsW qRow
    let gridSz := unaryMulW (true :: mu) (true :: nu)
    let accOff := mu ++ gridSz ++ rowOff ++ dStarU
    getBitUnaryW ans accOff
  have hpostDec_poly : CorePolyTimeFn (fun p => [postDec p]) := by
    have hx := core_fst
    have hans := core_getElemUnaryW core_snd (core_const [])
    have hmu := core_comp hmU_poly hx
    have hnu := core_comp hnBoundU_poly hx
    have hcStar := core_countTrueBitsW (core_takeUnary hmu hans)
    have hrowOff := core_unaryMulW hcStar (core_consBit_of hnu true)
    have hqRow := core_takeUnary hnu (core_dropUnary (core_consBit_of (core_append hmu hrowOff) true) hans)
    have hdStar := core_countTrueBitsW hqRow
    have hgridSz := core_unaryMulW (core_consBit_of hmu true) (core_consBit_of hnu true)
    have haccOff := core_append (core_append (core_append hmu hgridSz) hrowOff) hdStar
    exact (core_getBitUnaryW hans haccOff).of_eq fun _ => rfl
  let M₁ : MultiRoundParallelMachine 1 :=
    { roundQueryGen := fun _ => allQueriesW
      roundQueryGen_poly := fun _ => hallQueries_poly
      decideOut := postDec
      decideOut_poly := hpostDec_poly }
  refine ⟨B, hB_inNP, M₁, nBound, fun x => ?_, fun x => ?_⟩
  · -- Exact soundness & completeness of `M₁.eval B x = M.eval A x`.
    set qs1 := decodeWordList (qs1W x)
    set m := qs1.length
    set n := nBound x
    set cStar := countYes A qs1
    set a1 := qs1.map A
    set qs2W := M.roundQueryGen ⟨1, by decide⟩ (pairWord x (pairWord a1 []))
    set qs2 := decodeWordList qs2W
    set dStar := countYes A qs2
    have hm_eq : mU x = unaryWord m := countWordListW_eq (qs1W x)
    have hc_le : cStar ≤ m := countYes_le_length A qs1
    have hqs2_le_n : qs2.length ≤ n :=
      Nat.le_trans (length_decodeWordList_le qs2W) (hnBound_ge x a1 (by simp [a1, qs1]))
    have hd_le : dStar ≤ n := Nat.le_trans (countYes_le_length A qs2) hqs2_le_n
    let cList : List Word := (List.range m).map fun i =>
      pairWord [false, false] (pairWord x (unaryWord (i + 1)))
    let qList : List Word := (gridPairsList m n).map fun cd =>
      pairWord [false, true] (pairWord x cd)
    let accList : List Word := (gridPairsList m n).map fun cd =>
      pairWord [true, false] (pairWord x cd)
    have hall_eq : allQueriesW (pairWord x []) = encodeWordList (cList ++ (qList ++ accList)) := by
      dsimp only [allQueriesW, cQueriesW, qQueriesW, accQueriesW, cRangeW, nU]
      rw [fstWord_pairWord, hm_eq, rangeUnaryW_eq, unaryWord_length, mapWordListW_encodeWordList,
        List.map_map, mapWordListW_encodeWordList, List.map_map, gridPairsW_eq,
        mapWordListW_encodeWordList, mapWordListW_encodeWordList, appendWordListW_encodeWordList,
        appendWordListW_encodeWordList]
      apply congrArg encodeWordList
      apply congrArg (· ++ (qList ++ accList))
      apply List.map_congr_left
      intro i _
      simp [Function.comp_def, unaryWord, List.replicate_succ]
    set ansC := cList.map B
    set ansQ := qList.map B
    set ansAcc := accList.map B
    set ans := ansC ++ (ansQ ++ ansAcc)
    have hhist1 : execHistory M₁ B x 1 (Nat.le_refl 1) = [ans] := by
      simp only [execHistory, encodeWordList, M₁, hall_eq, decodeWordList_encodeWordList,
        List.nil_append, List.map_append, ans, ansC, ansQ, ansAcc]
    have hansC_len : ansC.length = m := by simp [ansC, cList]
    have hansQ_len : ansQ.length = (m + 1) * (n + 1) := by simp [ansQ, qList]
    have hansC_eq : ansC = (List.range m).map fun i => decide (i + 1 ≤ cStar) := by
      simp only [ansC, cList, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro i _; exact hB_C x (i + 1)
    have hcStar_rec : countTrueBits (ans.take m) = cStar := by
      have ht : ans.take m = ansC := by
        dsimp only [ans]; rw [← hansC_len]; exact List.take_left
      rw [ht, hansC_eq]
      exact countTrueBits_threshold_range m cStar hc_le
    have hqRow_eq : (ans.drop (m + cStar * (n + 1) + 1)).take n =
        (List.range n).map fun j => decide (j + 1 ≤ dStar) := by
      have hdrop_m : ans.drop m = ansQ ++ ansAcc := by
        dsimp only [ans]; rw [← hansC_len]; exact List.drop_left
      have hle_q : cStar * (n + 1) + (n + 1) ≤ ansQ.length := by
        rw [hansQ_len]
        have : cStar * (n + 1) + (n + 1) = (cStar + 1) * (n + 1) := by ring
        rw [this]
        exact Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hc_le 1)
      have hrow_full : ((ansQ ++ ansAcc).drop (cStar * (n + 1))).take (n + 1) =
          (List.range (n + 1)).map fun d => decide (d ≤ dStar) := by
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        dsimp only [ansQ, qList]
        rw [← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take,
          gridPairsList_row_slice m n cStar hc_le, List.map_map, List.map_map]
        apply List.map_congr_left
        intro d _
        exact hB_Q_at_cStar x d
      have hdrop1 : (ans.drop (m + cStar * (n + 1) + 1)).take n =
          (((ansQ ++ ansAcc).drop (cStar * (n + 1))).take (n + 1)).drop 1 := by
        rw [List.drop_take, show m + cStar * (n + 1) + 1 = m + (cStar * (n + 1) + 1) by omega,
          ← List.drop_drop, hdrop_m, ← List.drop_drop]
        simp [Nat.add_comm]
      rw [hdrop1, hrow_full]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1; exact propext (by omega)
    have hdStar_rec : countTrueBits ((ans.drop (m + cStar * (n + 1) + 1)).take n) = dStar := by
      rw [hqRow_eq]
      exact countTrueBits_threshold_range n dStar hd_le
    unfold MultiRoundParallelMachine.eval
    rw [hhist1]
    dsimp only [M₁, postDec]
    have hget0 : getElemUnaryW (encodeWordList [ans]) [] = ans := by
      have := getElemUnaryW_encodeWordList [ans] 0
      simpa [unaryWord] using this
    rw [fstWord_pairWord, sndWord_pairWord, hget0, hm_eq, takeUnary_eq, unaryWord_length,
      countTrueBitsW_eq, hcStar_rec]
    have hrowOff_len : (unaryMulW (unaryWord cStar) (true :: nU x)).length = cStar * (n + 1) := by
      simp [nU, n, unaryWord_length]
    have hdrop_len : (true :: (unaryWord m ++ unaryMulW (unaryWord cStar) (true :: nU x))).length =
        m + cStar * (n + 1) + 1 := by
      simp [hrowOff_len, unaryWord_length]
    rw [dropUnary_eq, hdrop_len, takeUnary_eq, show (nU x).length = n from unaryWord_length n,
      countTrueBitsW_eq, hdStar_rec]
    have haccOff_len :
        (unaryWord m ++ unaryMulW (true :: unaryWord m) (true :: nU x) ++
          unaryMulW (unaryWord cStar) (true :: nU x) ++ unaryWord dStar).length =
        m + (m + 1) * (n + 1) + cStar * (n + 1) + dStar := by
      simp [nU, n, unaryWord_length]; omega
    have hbit_eq : getBitUnaryW ans
        (unaryWord m ++ unaryMulW (true :: unaryWord m) (true :: nU x) ++
          unaryMulW (unaryWord cStar) (true :: nU x) ++ unaryWord dStar) =
        ans.getD (m + (m + 1) * (n + 1) + cStar * (n + 1) + dStar) false := by
      have h1 := getBitUnaryW_eq ans (m + (m + 1) * (n + 1) + cStar * (n + 1) + dStar)
      unfold getBitUnaryW at h1 ⊢
      rw [dropUnaryW_eq_drop, unaryWord_length] at h1
      rw [dropUnaryW_eq_drop, haccOff_len]
      exact h1
    rw [hbit_eq]
    have hans_acc : ans.getD (m + (m + 1) * (n + 1) + cStar * (n + 1) + dStar) false =
        ansAcc.getD (cStar * (n + 1) + dStar) false := by
      have hidx_lt : cStar * (n + 1) + dStar < (gridPairsList m n).length := by
        rw [gridPairsList_length]
        have h1 : cStar * (n + 1) + dStar < (cStar + 1) * (n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (cStar + 1) * (n + 1) ≤ (m + 1) * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hc_le 1)
        omega
      dsimp only [ans]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hansC_len]; omega), hansC_len,
        show m + (m + 1) * (n + 1) + cStar * (n + 1) + dStar - m =
          (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) by omega,
        List.getElem?_append_right (by rw [hansQ_len]; omega), hansQ_len,
        show (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) - (m + 1) * (n + 1) =
          cStar * (n + 1) + dStar by omega]
    rw [hans_acc]
    have hidx_lt : cStar * (n + 1) + dStar < (gridPairsList m n).length := by
      rw [gridPairsList_length]
      have h1 : cStar * (n + 1) + dStar < (cStar + 1) * (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (cStar + 1) * (n + 1) ≤ (m + 1) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hc_le 1)
      omega
    dsimp only [ansAcc, accList]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hidx_lt, Option.map_some, Option.getD_some]
    have hgd := gridPairsList_getD m n cStar dStar hc_le hd_le
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hgd
    rw [hgd]
    exact hB_Acc_at_true x
  · -- Exact query-count receipt: `m + 2 * (m + 1) * (nBound x + 1)`.
    unfold execRoundQueries execHistory
    dsimp only [M₁, allQueriesW, cQueriesW, qQueriesW, accQueriesW, cRangeW, mU, nU]
    rw [encodeWordList, fstWord_pairWord, countWordListW_eq (qs1W x), rangeUnaryW_eq,
      unaryWord_length, mapWordListW_encodeWordList, mapWordListW_encodeWordList,
      gridPairsW_eq, mapWordListW_encodeWordList, mapWordListW_encodeWordList,
      appendWordListW_encodeWordList, appendWordListW_encodeWordList,
      decodeWordList_encodeWordList]
    simp only [List.length_append, List.length_map, List.length_range, gridPairsList_length]
    dsimp only [qs1W]
    ring

/-- **Flagship Theorem 1 (Buss–Hay 1991, Theorem 2):** `P_{||2}^{NP} = P_{||1}^{NP}`. -/
theorem two_round_collapse_to_one_round (L : Word → Bool) :
    InMultiRoundParallelNP 2 L ↔ InMultiRoundParallelNP 1 L := by
  constructor
  · rintro ⟨A, hA, M, hM⟩
    obtain ⟨B, hB, M₁, _, hsim, _⟩ := two_round_collapse_constructive hA M
    exact ⟨B, hB, M₁, fun x => (hsim x).trans (hM x)⟩
  · exact inMultiRoundParallelNP_mono (by decide)

/-! ## Section 3: Round-Fusion Lemma & Inductive Constant-Round Collapse (`∀ r ≥ 1, P_{||r}^{NP} = P_{||1}^{NP}`) -/

/-- Row-major 3D grid of `((c, d), k)` triples (`0 ≤ c ≤ m`, `0 ≤ d ≤ n`, `0 ≤ k < n`) encoded as
`[pairWord (pairWord (unaryWord c) (unaryWord d)) (unaryWord k), ...]`. -/
def tripleGridList (m n : Nat) : List Word :=
  (gridPairsList m n).flatMap fun cd =>
    (List.range n).map fun k => pairWord cd (unaryWord k)

/-- Exact contiguous slice of `tripleGridList m n` at `(c, d)` (`c ≤ m`, `d ≤ n`) of length `n`:
yields `[((c, d), 0), ..., ((c, d), n - 1)]`. -/
theorem tripleGridList_block_slice (m n c d : Nat) (hc : c ≤ m) (hd : d ≤ n) :
    ((tripleGridList m n).drop ((c * (n + 1) + d) * n)).take n =
      (List.range n).map fun k => pairWord (pairWord (unaryWord c) (unaryWord d)) (unaryWord k) := by
  unfold tripleGridList
  set idx := c * (n + 1) + d
  let gp := gridPairsList m n
  have hidx_lt : idx < gp.length := by
    dsimp only [gp]
    rw [gridPairsList_length]
    have h1 : c * (n + 1) + d < (c + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (c + 1) * (n + 1) ≤ (m + 1) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hc 1)
    omega
  have hsplit : gp = gp.take idx ++ [gp[idx]'hidx_lt] ++ gp.drop (idx + 1) := by
    have h1 := List.take_append_drop idx gp
    have h2 : gp.drop idx = gp[idx]'hidx_lt :: gp.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx_lt
    rw [h2] at h1
    exact h1.symm.trans (by simp [List.append_assoc])
  have hflat_len : ∀ ws : List Word,
      (ws.flatMap fun cd => (List.range n).map fun k => pairWord cd (unaryWord k)).length =
        ws.length * n := by
    intro ws
    induction ws with
    | nil => simp
    | cons _ _ ih => simp [ih, Nat.succ_mul]; omega
  change ((gp.flatMap fun cd => (List.range n).map fun k => pairWord cd (unaryWord k)).drop
    (idx * n)).take n = _
  conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hpre_len : ((gp.take idx).flatMap fun cd =>
      (List.range n).map fun k => pairWord cd (unaryWord k)).length = idx * n := by
    rw [hflat_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx_lt)]
  rw [List.append_assoc, ← hpre_len, List.drop_left]
  have hblk_len : ((List.range n).map fun k =>
      pairWord (gp[idx]'hidx_lt) (unaryWord k)).length = n := by simp
  rw [List.take_append_of_le_length (Nat.le_of_eq hblk_len.symm),
    List.take_of_length_le (Nat.le_of_eq hblk_len)]
  have hgd : gp.getD idx [] = pairWord (unaryWord c) (unaryWord d) :=
    gridPairsList_getD m n c d hc hd
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hgd
  rw [hgd]

/-- `CorePolyTimeFn`-computable 3D grid generator matching `encodeWordList (tripleGridList m n)`. -/
def tripleGridW (mU nU : Word) : Word :=
  flatMapWordListW
    (fun cd nu => mapWordListW (fun kU c => pairWord c kU) (rangeUnaryW nu) cd)
    (gridPairsW mU nU) nU

/-- `tripleGridW (unaryWord m) (unaryWord n) = encodeWordList (tripleGridList m n)`. -/
@[simp] theorem tripleGridW_eq (m n : Nat) :
    tripleGridW (unaryWord m) (unaryWord n) = encodeWordList (tripleGridList m n) := by
  unfold tripleGridW tripleGridList
  rw [gridPairsW_eq, flatMapWordListW_encodeWordList]
  congr 1
  apply List.flatMap_congr
  intro cd _
  rw [rangeUnaryW_eq, unaryWord_length, mapWordListW_encodeWordList, decodeWordList_encodeWordList,
    List.map_map]
  rfl

/-- `tripleGridW` is computable in `CorePolyTimeFn`. -/
theorem core_tripleGridW {mFn nFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => tripleGridW (mFn u) (nFn u)) := by
  have hblk_poly : CorePolyTimeFn (fun p =>
      mapWordListW (fun kU c => pairWord c kU) (rangeUnaryW (sndWord p)) (fstWord p)) := by
    refine core_mapWordListW (core_rangeUnaryW core_snd) core_fst
      (core_pair core_snd core_fst) 15 2 (fun p kU hkU => ?_)
    have hfst : (fstWord p).length ≤ p.length := fstWord_length_le p
    have hsnd : (sndWord p).length ≤ p.length := sndWord_length_le p
    have hlen_r := rangeUnaryW_length_le (sndWord p)
    have hr_le : (rangeUnaryW (sndWord p)).length ≤ 3 * (p.length + 1) ^ 2 :=
      Nat.le_trans hlen_r (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
    rw [pairWord_length]
    have hp1 : p.length + 1 ≤ (p.length + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ (p.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    omega
  have hgp := core_gridPairsW hm hn
  rcases hgp with ⟨wgp⟩
  rcases hn with ⟨wn⟩
  let C_e := 4 * (wgp.coeff + 2) * (wn.coeff + 2) + 20 * (wn.coeff + 2) ^ 2
  let D_e := max (wgp.deg + wn.deg) (2 * wn.deg)
  refine core_flatMapWordListW ⟨wgp⟩ ⟨wn⟩ hblk_poly C_e D_e (fun u cd hcd => ?_)
  have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have hcd_le : cd.length ≤ wgp.coeff * (u.length + 1) ^ wgp.deg :=
    Nat.le_trans hcd (wgp.len_le u)
  have hnu_le : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ wn.deg := wn.len_le u
  rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
  set N := (nFn u).length
  have hN_le : N ≤ (wn.coeff + 2) * (u.length + 1) ^ wn.deg := by
    have h1 : 1 ≤ (u.length + 1) ^ wn.deg := Nat.pow_pos hn1
    dsimp only [N]; rw [Nat.add_mul]; omega
  have hbd := encodeWordList_length_le_of_bound N (2 * cd.length + N + 1)
    ((List.range N).map fun k => pairWord cd (unaryWord k))
    (by simp)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      rw [pairWord_length, unaryWord_length]; omega)
  have hterm1 : N * (4 * cd.length) ≤ 4 * (wgp.coeff + 2) * (wn.coeff + 2) * (u.length + 1) ^ D_e := by
    have hpow : (u.length + 1) ^ (wgp.deg + wn.deg) ≤ (u.length + 1) ^ D_e :=
      Nat.pow_le_pow_right hn1 (le_max_left _ _)
    calc N * (4 * cd.length)
        ≤ ((wn.coeff + 2) * (u.length + 1) ^ wn.deg) * (4 * (wgp.coeff * (u.length + 1) ^ wgp.deg)) :=
            Nat.mul_le_mul hN_le (Nat.mul_le_mul_left 4 hcd_le)
      _ = 4 * wgp.coeff * (wn.coeff + 2) * ((u.length + 1) ^ wgp.deg * (u.length + 1) ^ wn.deg) := by ring
      _ = 4 * wgp.coeff * (wn.coeff + 2) * (u.length + 1) ^ (wgp.deg + wn.deg) := by rw [Nat.pow_add]
      _ ≤ 4 * (wgp.coeff + 2) * (wn.coeff + 2) * (u.length + 1) ^ D_e := by
            have hc2 : 4 * wgp.coeff * (wn.coeff + 2) ≤ 4 * (wgp.coeff + 2) * (wn.coeff + 2) := by nlinarith
            exact Nat.mul_le_mul hc2 hpow
  have hterm2 : N * (2 * N + 3) ≤ 20 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ D_e := by
    have h1_D : 1 ≤ (u.length + 1) ^ D_e := Nat.pow_pos hn1
    have hpow : (u.length + 1) ^ (2 * wn.deg) ≤ (u.length + 1) ^ D_e :=
      Nat.pow_le_pow_right hn1 (le_max_right _ _)
    by_cases hN0 : N = 0
    · rw [hN0]; simp
    · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hsq : N * (2 * N + 3) ≤ 5 * (N * N) := by nlinarith
      calc N * (2 * N + 3)
          ≤ 5 * (N * N) := hsq
        _ ≤ 5 * (((wn.coeff + 2) * (u.length + 1) ^ wn.deg) * ((wn.coeff + 2) * (u.length + 1) ^ wn.deg)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul hN_le hN_le)
        _ = 5 * (wn.coeff + 2) ^ 2 * ((u.length + 1) ^ wn.deg * (u.length + 1) ^ wn.deg) := by ring
        _ = 5 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ (2 * wn.deg) := by
              rw [← Nat.pow_add, show wn.deg + wn.deg = 2 * wn.deg by omega]
        _ ≤ 20 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ D_e := by
              have h5 : 5 * (wn.coeff + 2) ^ 2 ≤ 20 * (wn.coeff + 2) ^ 2 := by nlinarith
              exact Nat.mul_le_mul h5 hpow
  have hmul_split : N * (2 * (2 * cd.length + N + 1) + 1) = N * (4 * cd.length) + N * (2 * N + 3) := by ring
  have hCe_eq : C_e * (u.length + 1) ^ D_e =
      4 * (wgp.coeff + 2) * (wn.coeff + 2) * (u.length + 1) ^ D_e +
      20 * (wn.coeff + 2) ^ 2 * (u.length + 1) ^ D_e := by
    dsimp only [C_e]; ring
  have hfinal : N * (2 * (2 * cd.length + N + 1) + 1) ≤ C_e * (u.length + 1) ^ D_e := by omega
  exact Nat.le_trans hbd hfinal

/-- Concrete `NP` verifier for Buss–Hay's round-fusion oracle (`A`, `Q_{c, d}`, `Bit2_{c, d, k}`):
- tag `[true, true]`:   direct `A`-query `pairWord [true, true] qA`
- tag `[false, true]`:  `Q_{c, d}(x)` (`pairWord [false, true] (pairWord x (pairWord cU dU))`)
- tag `[true, false]`:  `Bit2_{c, d, k}(x)` (`pairWord [true, false] (pairWord x (pairWord (pairWord cU dU) kU))`). -/
def bh91FuseVer {r : Nat} (M : MultiRoundParallelMachine (r + 2)) (verA : Word → Word → Bool)
    (q W : Word) : Bool :=
  isPairWord q &&
    let tag := fstWord q
    let body := sndWord q
    if tag == [true, true] then
      verA body W
    else
      isPairWord body &&
        let x := fstWord body
        let arg := sndWord body
        let qs1W := M.roundQueryGen ⟨0, by omega⟩ (pairWord x [])
        if tag == [false, true] then
          isPairWord arg && isPairWord W &&
            let cU := fstWord arg; let dU := sndWord arg
            let W1 := fstWord W; let W2 := sndWord W
            let a1 := charVecW (countWordListW qs1W) (extractWitIdxsW W1)
            let qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
            verifyWitnessBatchW verA qs1W cU W1 && verifyWitnessBatchW verA qs2W dU W2
        else if tag == [true, false] then
          isPairWord arg && isPairWord (fstWord arg) && isPairWord W &&
            let cU := fstWord (fstWord arg); let dU := sndWord (fstWord arg)
            let kU := sndWord arg
            let W1 := fstWord W; let W2 := sndWord W
            let a1 := charVecW (countWordListW qs1W) (extractWitIdxsW W1)
            let qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
            verifyWitnessBatchW verA qs1W cU W1 && verifyWitnessBatchW verA qs2W dU W2 &&
              containsWordListW (extractWitIdxsW W2) kU
        else false

/-- `bh91FuseVer` is computable in `CorePolyTimeFn`. -/
theorem core_bh91FuseVer {r : Nat} (M : MultiRoundParallelMachine (r + 2))
    {verA : Word → Word → Bool}
    (hverA : CorePolyTimeFn (fun p => [verA (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun p => [bh91FuseVer M verA (fstWord p) (sndWord p)]) := by
  have hq := core_fst; have hW := core_snd
  have htag := core_fst_of hq; have hbody := core_snd_of hq
  have hx := core_fst_of hbody; have harg := core_snd_of hbody
  have hqs1 := core_comp (M.roundQueryGen_poly ⟨0, by omega⟩) (core_pair hx (core_const []))
  have hW1 := core_fst_of hW; have hW2 := core_snd_of hW
  have ha1 := core_charVecW (core_countWordListW hqs1) (core_extractWitIdxsW hW1)
  have hqs2 := core_comp (M.roundQueryGen_poly ⟨1, by omega⟩)
    (core_pair hx (core_pair ha1 (core_const [])))
  have hA : CorePolyTimeFn (fun p => [verA (sndWord (fstWord p)) (sndWord p)]) :=
    (core_comp hverA (core_pair hbody hW)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hQ_vb1 := core_verifyWitnessBatchW hverA hqs1 (core_fst_of harg) hW1
  have hQ_vb2 := core_verifyWitnessBatchW hverA hqs2 (core_snd_of harg) hW2
  have hQ := core_andBool (core_andBool (core_isPairWord harg) (core_isPairWord hW))
    (core_andBool hQ_vb1 hQ_vb2)
  have hB_vb1 := core_verifyWitnessBatchW hverA hqs1 (core_fst_of (core_fst_of harg)) hW1
  have hB_vb2 := core_verifyWitnessBatchW hverA hqs2 (core_snd_of (core_fst_of harg)) hW2
  have hB_mem := core_containsWordListW (core_extractWitIdxsW hW2) (core_snd_of harg)
  have hBit := core_andBool
    (core_andBool (core_andBool (core_isPairWord harg) (core_isPairWord (core_fst_of harg)))
      (core_isPairWord hW))
    (core_andBool (core_andBool hB_vb1 hB_vb2) hB_mem)
  have hbr2 : CorePolyTimeFn (fun p =>
      [let q := fstWord p; let W := sndWord p
       let tag := fstWord q; let body := sndWord q
       let x := fstWord body; let arg := sndWord body
       let qs1W := M.roundQueryGen ⟨0, by omega⟩ (pairWord x [])
       let a1 := charVecW (countWordListW qs1W) (extractWitIdxsW (fstWord W))
       let qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
       if tag == [false, true] then
         isPairWord arg && isPairWord W &&
           (verifyWitnessBatchW verA qs1W (fstWord arg) (fstWord W) &&
            verifyWitnessBatchW verA qs2W (sndWord arg) (sndWord W))
       else if tag == [true, false] then
         isPairWord arg && isPairWord (fstWord arg) && isPairWord W &&
           (verifyWitnessBatchW verA qs1W (fstWord (fstWord arg)) (fstWord W) &&
            verifyWitnessBatchW verA qs2W (sndWord (fstWord arg)) (sndWord W) &&
            containsWordListW (extractWitIdxsW (sndWord W)) (sndWord arg))
       else false]) :=
    (core_iteBool (core_eq htag (core_const [false, true])) hQ
      (core_iteBool (core_eq htag (core_const [true, false])) hBit (core_const [false]))).of_eq
      fun p => by dsimp only; split_ifs <;> rfl
  have hbr1 : CorePolyTimeFn (fun p =>
      [let q := fstWord p; let W := sndWord p
       if fstWord q == [true, true] then verA (sndWord q) W
       else isPairWord (sndWord q) &&
         let tag := fstWord q; let body := sndWord q
         let x := fstWord body; let arg := sndWord body
         let qs1W := M.roundQueryGen ⟨0, by omega⟩ (pairWord x [])
         let a1 := charVecW (countWordListW qs1W) (extractWitIdxsW (fstWord W))
         let qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
         if tag == [false, true] then
           isPairWord arg && isPairWord W &&
             (verifyWitnessBatchW verA qs1W (fstWord arg) (fstWord W) &&
              verifyWitnessBatchW verA qs2W (sndWord arg) (sndWord W))
         else if tag == [true, false] then
           isPairWord arg && isPairWord (fstWord arg) && isPairWord W &&
             (verifyWitnessBatchW verA qs1W (fstWord (fstWord arg)) (fstWord W) &&
              verifyWitnessBatchW verA qs2W (sndWord (fstWord arg)) (sndWord W) &&
              containsWordListW (extractWitIdxsW (sndWord W)) (sndWord arg))
         else false]) :=
    (core_iteBool (core_eq htag (core_const [true, true])) hA
      (core_andBool (core_isPairWord hbody) hbr2)).of_eq fun p => by dsimp only; split_ifs <;> rfl
  exact (core_andBool (core_isPairWord hq) hbr1).of_eq fun p => by
    simp only [bh91FuseVer, Bool.and_assoc]

/-- **Round-Fusion Lemma (`P_{||(r+2)}^{NP} ⊆ P_{||(r+1)}^{NP}`):**
For every `r : Nat`, fusing the first two parallel rounds of any `(r + 2)`-round `NP`-oracle
machine into a single round that recovers BOTH full answer vectors `(a_0, a_1)` yields an
equivalent `(r + 1)`-round `NP`-oracle machine. -/
theorem fuse_first_two_rounds {r : Nat} {L : Word → Bool}
    (hL : InMultiRoundParallelNP (r + 2) L) : InMultiRoundParallelNP (r + 1) L := by
  rcases hL with ⟨A, hA, M, hM⟩
  obtain ⟨verA, cw, kw, hverA, hcompA, hsoundA⟩ := inNP_has_core_verifier hA
  let qs1W (x : Word) : Word := M.roundQueryGen ⟨0, by omega⟩ (pairWord x [])
  have hqs1_poly : CorePolyTimeFn qs1W :=
    core_comp (M.roundQueryGen_poly ⟨0, by omega⟩) (core_pair core_id (core_const []))
  rcases hqs1_poly with ⟨wq1⟩
  have hqs1_poly' : CorePolyTimeFn qs1W := ⟨wq1⟩
  rcases M.roundQueryGen_poly ⟨1, by omega⟩ with ⟨wq2⟩
  let nBound (x : Word) : Nat :=
    wq2.coeff * (2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3) ^ wq2.deg
  have hnBound_ge : ∀ (x a : Word), a.length = (decodeWordList (qs1W x)).length →
      (M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a []))).length ≤ nBound x := by
    intro x a ha
    have hlen : (pairWord x (pairWord a [])).length + 1 =
        2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3 := by
      rw [pairWord_length, pairWord_length, ha]; simp; omega
    have hle := wq2.len_le (pairWord x (pairWord a []))
    rw [hlen] at hle
    exact hle
  have hnBoundU_poly : CorePolyTimeFn (fun x => unaryWord (nBound x)) := by
    have hmU := core_countWordListW hqs1_poly'
    have hbase :=
      core_append (core_append (core_append (core_append core_id core_id) hmU) hmU) (core_const [true, true])
    exact (core_polyUnary wq2.coeff wq2.deg hbase).of_eq fun x => by
      simp only [nBound, List.length_append, countWordListW_eq, unaryWord_length, List.length_cons,
        List.length_nil]
      congr 1; congr 1; congr 1; omega
  let Cq1 := wq1.coeff + 1; let Dq1 := wq1.deg
  let C_in2 := 2 + 2 * wq1.coeff + 4; let D_in2 := max 1 wq1.deg
  let Cq2 := wq2.coeff * C_in2 ^ wq2.deg + 1; let Dq2 := D_in2 * wq2.deg
  let Cw := cw + 2 * (2 * cw + 7) * Cq1 ^ (kw + 2) + (2 * cw + 7) * Cq2 ^ (kw + 2) + 2
  let Kw := max kw (max (Dq1 * (kw + 2)) (Dq2 * (kw + 2)))
  let B (q : Word) : Bool :=
    @decide (∃ W : Word, W.length ≤ Cw * (q.length + 1) ^ Kw ∧ bh91FuseVer M verA q W = true)
      (Classical.dec _)
  have hB_inNP : InNP B :=
    core_polyVerifier_implies_inNP (bh91FuseVer M verA) Cw Kw
      (core_bh91FuseVer M hverA) fun q => by
        dsimp only [B]; exact @decide_eq_true_iff _ (Classical.dec _)
  have hW1_bd : ∀ (q x : Word) (W1 : Word), x.length ≤ q.length →
      W1.length ≤ (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) →
      W1.length ≤ (2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw := by
    intro q x W1 hx hW1
    have hq1_le : (qs1W x).length + 1 ≤ Cq1 * (q.length + 1) ^ Dq1 := by
      have h1 : (qs1W x).length ≤ wq1.coeff * (q.length + 1) ^ Dq1 :=
        Nat.le_trans (wq1.len_le x)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _))
      have h2 : 1 ≤ (q.length + 1) ^ Dq1 := Nat.pow_pos (Nat.succ_pos _)
      dsimp only [Cq1]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (q.length + 1) ^ (Dq1 * (kw + 2)) ≤ (q.length + 1) ^ Kw :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))
    calc W1.length
        ≤ (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) := hW1
      _ ≤ (2 * cw + 7) * (Cq1 * (q.length + 1) ^ Dq1) ^ (kw + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1_le _)
      _ = (2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ (Dq1 * (kw + 2)) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ (2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw := Nat.mul_le_mul_left _ hpow
  have hW2_bd : ∀ (q x a1 : Word) (W2 : Word),
      x.length ≤ q.length → a1.length = (decodeWordList (qs1W x)).length →
      let qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
      W2.length ≤ (2 * cw + 7) * (qs2W.length + 1) ^ (kw + 2) →
      W2.length ≤ (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw := by
    intro q x a1 W2 hx ha1 qs2W hW2
    have hn : 1 ≤ q.length + 1 := Nat.succ_pos _
    have h1_D : 1 ≤ (q.length + 1) ^ D_in2 := Nat.pow_pos hn
    have hq_D : q.length + 1 ≤ (q.length + 1) ^ D_in2 := by
      simpa using Nat.pow_le_pow_right hn (le_max_left 1 wq1.deg)
    have hq1_D : (q.length + 1) ^ wq1.deg ≤ (q.length + 1) ^ D_in2 :=
      Nat.pow_le_pow_right hn (le_max_right 1 wq1.deg)
    have hm_le : (decodeWordList (qs1W x)).length ≤ wq1.coeff * (q.length + 1) ^ D_in2 :=
      Nat.le_trans (length_decodeWordList_le _)
        (Nat.le_trans (wq1.len_le x)
          (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _) hq1_D)))
    have hin_le : 2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3 ≤ C_in2 * (q.length + 1) ^ D_in2 := by
      have h2m : 2 * (decodeWordList (qs1W x)).length ≤ (2 * wq1.coeff) * (q.length + 1) ^ D_in2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hm_le
      have hC : C_in2 * (q.length + 1) ^ D_in2 =
          2 * (q.length + 1) ^ D_in2 + (2 * wq1.coeff) * (q.length + 1) ^ D_in2 +
          4 * (q.length + 1) ^ D_in2 := by dsimp only [C_in2]; ring
      omega
    have hqs2_le : qs2W.length + 1 ≤ Cq2 * (q.length + 1) ^ Dq2 := by
      have h1 : qs2W.length ≤ nBound x := hnBound_ge x a1 ha1
      have h2 : nBound x ≤ wq2.coeff * C_in2 ^ wq2.deg * (q.length + 1) ^ Dq2 := by
        dsimp only [nBound, Dq2]
        calc wq2.coeff * (2 * x.length + 2 * (decodeWordList (qs1W x)).length + 3) ^ wq2.deg
            ≤ wq2.coeff * (C_in2 * (q.length + 1) ^ D_in2) ^ wq2.deg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin_le _)
          _ = wq2.coeff * C_in2 ^ wq2.deg * (q.length + 1) ^ (D_in2 * wq2.deg) := by
                rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      have h1_Dq2 : 1 ≤ (q.length + 1) ^ Dq2 := Nat.pow_pos hn
      dsimp only [Cq2]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (q.length + 1) ^ (Dq2 * (kw + 2)) ≤ (q.length + 1) ^ Kw :=
      Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _))
    calc W2.length
        ≤ (2 * cw + 7) * (qs2W.length + 1) ^ (kw + 2) := hW2
      _ ≤ (2 * cw + 7) * (Cq2 * (q.length + 1) ^ Dq2) ^ (kw + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqs2_le _)
      _ = (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ (Dq2 * (kw + 2)) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw := Nat.mul_le_mul_left _ hpow
  -- Three exact oracle specifications for `B`:
  have hB_A : ∀ qA : Word, B (pairWord [true, true] qA) = A qA := by
    intro qA
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]; rw [@decide_eq_true_iff _ (Classical.dec _)]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [bh91FuseVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, Bool.true_and] at hW
      exact hsoundA qA W hW
    · intro hAq
      obtain ⟨W, hW_le, hW_ok⟩ := hcompA qA hAq
      have hq_le : qA.length ≤ (pairWord [true, true] qA).length := by
        rw [pairWord_length]; omega
      have hpow : (qA.length + 1) ^ kw ≤ ((pairWord [true, true] qA).length + 1) ^ Kw :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hq_le 1) kw)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      have hcw : cw ≤ Cw := by dsimp only [Cw]; omega
      refine ⟨W, Nat.le_trans hW_le (Nat.mul_le_mul hcw hpow), ?_⟩
      simp [bh91FuseVer, isPairWord_pairWord, hW_ok]
  have hB_Q_at_cStar : ∀ (x : Word) (d : Nat),
      let qs1 := decodeWordList (qs1W x)
      let cStar := countYes A qs1
      let a1 := qs1.map A
      let qs2 := decodeWordList (M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 [])))
      B (pairWord [false, true] (pairWord x (pairWord (unaryWord cStar) (unaryWord d)))) =
        decide (d ≤ countYes A qs2) := by
    intro x d qs1 cStar a1 qs2
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]; rw [@decide_eq_true_iff _ (Classical.dec _), decide_eq_true_iff]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [bh91FuseVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([false, true] == [true, true]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hW
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        (fstWord W) (unaryWord_length cStar) hW.2.1
      rw [ha1_eq] at hW
      have := (verifyWitnessBatchW_sound hsoundA
        (M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))) (unaryWord d)
        (sndWord W) hW.2.2).2.2.2
      simpa [unaryWord_length, qs2] using this
    · intro hcnt
      obtain ⟨W1, hW1_le, hW1_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cStar (Nat.le_refl cStar)
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        W1 (unaryWord_length cStar) hW1_ok
      set qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
      obtain ⟨W2, hW2_le, hW2_ok⟩ := exists_verifyWitnessBatchW_of_le_countYes hcompA qs2W d hcnt
      let q := pairWord [false, true] (pairWord x (pairWord (unaryWord cStar) (unaryWord d)))
      have hx_le : x.length ≤ q.length := by
        dsimp only [q]; rw [pairWord_length, pairWord_length]; omega
      have h1 := hW1_bd q x W1 hx_le
        (Nat.le_trans hW1_le (witnessBatch_poly_bound (qs1W x) cStar cw kw (countYes_le_length A _)))
      have h2 := hW2_bd q x a1 W2 hx_le (by simp [a1, qs1])
        (Nat.le_trans hW2_le (witnessBatch_poly_bound qs2W d cw kw (Nat.le_trans hcnt (countYes_le_length A _))))
      have h1_Kw : 1 ≤ (q.length + 1) ^ Kw := Nat.pow_pos (Nat.succ_pos _)
      have hW_len : (pairWord W1 W2).length ≤ Cw * (q.length + 1) ^ Kw := by
        rw [pairWord_length]
        have hCw_eq : Cw * (q.length + 1) ^ Kw =
            cw * (q.length + 1) ^ Kw +
            2 * ((2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw) +
            (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw + 2 * (q.length + 1) ^ Kw := by
          dsimp only [Cw]; ring
        omega
      refine ⟨pairWord W1 W2, hW_len, ?_⟩
      simp only [bh91FuseVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([false, true] == [true, true]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true]
      rw [ha1_eq]
      exact ⟨hW1_ok, hW2_ok⟩
  have hB_Bit2_at_true : ∀ (x : Word) (k : Nat),
      let qs1 := decodeWordList (qs1W x)
      let cStar := countYes A qs1
      let a1 := qs1.map A
      let qs2 := decodeWordList (M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 [])))
      let dStar := countYes A qs2
      k < qs2.length →
      B (pairWord [true, false] (pairWord x (pairWord (pairWord (unaryWord cStar) (unaryWord dStar)) (unaryWord k)))) =
        (qs2.map A).getD k false := by
    intro x k qs1 cStar a1 qs2 dStar hk
    have hcontains_eq : ∀ (idxs : List Nat),
        containsWordListW (encodeWordList (idxs.map unaryWord)) (unaryWord k) = idxs.contains k := by
      intro idxs
      rw [containsWordListW_encodeWordList]
      induction idxs with
      | nil => rfl
      | cons i is ih =>
          simp only [List.map_cons, List.contains_cons, ih]
          congr 1
          by_cases h : i = k
          · subst h; simp
          · have hne : unaryWord i ≠ unaryWord k := fun he =>
              h (by have := congrArg List.length he; simpa [unaryWord_length] using this)
            simp [h, Ne.symm h, hne, Ne.symm hne]
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]; rw [@decide_eq_true_iff _ (Classical.dec _)]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [bh91FuseVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true, false] == [true, true]) = false from rfl,
        show ([true, false] == [false, true]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hW
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        (fstWord W) (unaryWord_length cStar) hW.2.1.1
      rw [ha1_eq] at hW
      set qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
      have ha2_eq := charVecW_extractWitIdxsW_eq_answers hsoundA qs2W (unaryWord dStar)
        (sndWord W) (unaryWord_length dStar) hW.2.1.2
      rw [countWordListW_eq, extractWitIdxsW_eq, charVecW_encode] at ha2_eq
      rw [extractWitIdxsW_eq, hcontains_eq] at hW
      have hcv_k := charVec_getElem qs2.length ((decodeWordList (sndWord W)).map fun e => (fstWord e).length) k hk
      rw [ha2_eq] at hcv_k
      exact hcv_k.trans hW.2.2
    · intro hbit
      obtain ⟨W1, hW1_le, hW1_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cStar (Nat.le_refl cStar)
      have ha1_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        W1 (unaryWord_length cStar) hW1_ok
      set qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a1 []))
      obtain ⟨W2, hW2_le, hW2_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA qs2W dStar (Nat.le_refl dStar)
      have ha2_eq := charVecW_extractWitIdxsW_eq_answers hsoundA qs2W (unaryWord dStar)
        W2 (unaryWord_length dStar) hW2_ok
      rw [countWordListW_eq, extractWitIdxsW_eq, charVecW_encode] at ha2_eq
      have hcv_k := charVec_getElem qs2.length ((decodeWordList W2).map fun e => (fstWord e).length) k hk
      rw [ha2_eq] at hcv_k
      have hmem_k : containsWordListW (extractWitIdxsW W2) (unaryWord k) = true := by
        rw [extractWitIdxsW_eq, hcontains_eq, ← hcv_k]; exact hbit
      let q := pairWord [true, false]
        (pairWord x (pairWord (pairWord (unaryWord cStar) (unaryWord dStar)) (unaryWord k)))
      have hx_le : x.length ≤ q.length := by
        dsimp only [q]; rw [pairWord_length, pairWord_length]; omega
      have h1 := hW1_bd q x W1 hx_le
        (Nat.le_trans hW1_le (witnessBatch_poly_bound (qs1W x) cStar cw kw (countYes_le_length A _)))
      have h2 := hW2_bd q x a1 W2 hx_le (by simp [a1, qs1])
        (Nat.le_trans hW2_le (witnessBatch_poly_bound qs2W dStar cw kw (countYes_le_length A _)))
      have h1_Kw : 1 ≤ (q.length + 1) ^ Kw := Nat.pow_pos (Nat.succ_pos _)
      have hW_len : (pairWord W1 W2).length ≤ Cw * (q.length + 1) ^ Kw := by
        rw [pairWord_length]
        have hCw_eq : Cw * (q.length + 1) ^ Kw =
            cw * (q.length + 1) ^ Kw +
            2 * ((2 * cw + 7) * Cq1 ^ (kw + 2) * (q.length + 1) ^ Kw) +
            (2 * cw + 7) * Cq2 ^ (kw + 2) * (q.length + 1) ^ Kw + 2 * (q.length + 1) ^ Kw := by
          dsimp only [Cw]; ring
        omega
      refine ⟨pairWord W1 W2, hW_len, ?_⟩
      simp only [bh91FuseVer, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true, false] == [true, true]) = false from rfl,
        show ([true, false] == [false, true]) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true]
      rw [ha1_eq]
      exact ⟨⟨hW1_ok, hW2_ok⟩, hmem_k⟩
  -- Build the `(r + 1)`-round machine `M'` recovering `(a0, a1)` in Round 0 and forwarding to rounds `2..r+1`.
  let mU (x : Word) : Word := countWordListW (qs1W x)
  let nU (x : Word) : Word := unaryWord (nBound x)
  have hmU_poly : CorePolyTimeFn mU := core_countWordListW hqs1_poly'
  let tagA (qsW : Word) : Word := mapWordListW (fun q _ => pairWord [true, true] q) qsW []
  have htagA_poly : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun u => tagA (f u)) := by
    intro f hf
    rcases hf with ⟨wf⟩
    refine core_mapWordListW ⟨wf⟩ (core_const []) (core_pair (core_const [true, true]) core_fst)
      (wf.coeff + 6) wf.deg (fun u w hw => by
        have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos (Nat.succ_pos _)
        have := wf.len_le u
        rw [pairWord_length, Nat.add_mul]; simp; omega)
  let round0Gen (p : Word) : Word :=
    let x := fstWord p
    let q0 := tagA (qs1W x)
    let qQ := mapWordListW (fun cd y => pairWord [false, true] (pairWord y cd)) (gridPairsW (mU x) (nU x)) x
    let qBit := mapWordListW (fun cdk y => pairWord [true, false] (pairWord y cdk)) (tripleGridW (mU x) (nU x)) x
    appendWordListW q0 (appendWordListW qQ qBit)
  have hround0_poly : CorePolyTimeFn round0Gen := by
    have hq0 := htagA_poly hqs1_poly'
    have hqQ := core_tagQueriesW [false, true] core_id (core_gridPairsW hmU_poly hnBoundU_poly)
    have hqBit := core_tagQueriesW [true, false] core_id (core_tripleGridW hmU_poly hnBoundU_poly)
    exact core_comp (core_appendWordListW hq0 (core_appendWordListW hqQ hqBit)) core_fst
  let expandHist (p : Word) : Word :=
    let x := fstWord p
    let hist' := sndWord p
    let ans0 := getElemUnaryW hist' []
    let rest := tailWordListW hist'
    let mu := mU x; let nu := nU x
    let a0 := takeUnary mu ans0
    let cStarU := countTrueBitsW a0
    let rowOff := unaryMulW cStarU (true :: nu)
    let qRow := takeUnary nu (dropUnary (true :: (mu ++ rowOff)) ans0)
    let dStarU := countTrueBitsW qRow
    let qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a0 []))
    let m2U := countWordListW qs2W
    let gridSz := unaryMulW (true :: mu) (true :: nu)
    let bitOff := unaryMulW (rowOff ++ dStarU) nu
    let a1 := takeUnary m2U (dropUnary (mu ++ gridSz ++ bitOff) ans0)
    pairWord a0 (pairWord a1 rest)
  have hexpandHist_poly : CorePolyTimeFn expandHist := by
    have hx := core_fst
    have hans0 := core_getElemUnaryW core_snd (core_const [])
    have hrest := core_tailWordListW core_snd
    have hmu := core_comp hmU_poly hx
    have hnu := core_comp hnBoundU_poly hx
    have ha0 := core_takeUnary hmu hans0
    have hcStar := core_countTrueBitsW ha0
    have hrowOff := core_unaryMulW hcStar (core_consBit_of hnu true)
    have hqRow := core_takeUnary hnu (core_dropUnary (core_consBit_of (core_append hmu hrowOff) true) hans0)
    have hdStar := core_countTrueBitsW hqRow
    have hqs2 := core_comp (M.roundQueryGen_poly ⟨1, by omega⟩) (core_pair hx (core_pair ha0 (core_const [])))
    have hm2 := core_countWordListW hqs2
    have hgridSz := core_unaryMulW (core_consBit_of hmu true) (core_consBit_of hnu true)
    have hbitOff := core_unaryMulW (core_append hrowOff hdStar) hnu
    have ha1 := core_takeUnary hm2 (core_dropUnary (core_append (core_append hmu hgridSz) hbitOff) hans0)
    exact (core_pair ha0 (core_pair ha1 hrest)).of_eq fun _ => rfl
  let M' : MultiRoundParallelMachine (r + 1) :=
    { roundQueryGen := fun i p =>
        if h0 : i.val = 0 then round0Gen p
        else tagA (M.roundQueryGen ⟨i.val + 1, by omega⟩ (pairWord (fstWord p) (expandHist p)))
      roundQueryGen_poly := fun i => by
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; exact hround0_poly
        · simp only [h0, ↓reduceDIte]
          exact htagA_poly (core_comp (M.roundQueryGen_poly ⟨i.val + 1, by omega⟩)
            (core_pair core_fst hexpandHist_poly))
      decideOut := fun p => M.decideOut (pairWord (fstWord p) (expandHist p))
      decideOut_poly := core_comp M.decideOut_poly (core_pair core_fst hexpandHist_poly) }
  refine ⟨B, hB_inNP, M', fun x => ?_⟩
  set qs1 := decodeWordList (qs1W x)
  set m := qs1.length
  set n := nBound x
  set a0 := qs1.map A
  set cStar := countYes A qs1
  set qs2W := M.roundQueryGen ⟨1, by omega⟩ (pairWord x (pairWord a0 []))
  set qs2 := decodeWordList qs2W
  set a1 := qs2.map A
  set dStar := countYes A qs2
  have hm_eq : mU x = unaryWord m := countWordListW_eq (qs1W x)
  have hc_le : cStar ≤ m := countYes_le_length A qs1
  have hqs2_le_n : qs2.length ≤ n :=
    Nat.le_trans (length_decodeWordList_le qs2W) (hnBound_ge x a0 (by simp [a0, qs1]))
  have hd_le : dStar ≤ n := Nat.le_trans (countYes_le_length A qs2) hqs2_le_n
  -- Prove that `tagA u` maps `decodeWordList u` by `pairWord [true, true]`.
  have hdecode_tagA : ∀ u : Word, decodeWordList (tagA u) = (decodeWordList u).map (pairWord [true, true]) := by
    intro u
    unfold tagA mapWordListW
    have hfold : ∀ (ws acc : List Word),
        ws.foldl (fun a w => pairWord (pairWord [true, true] w) a) (encodeWordList acc) =
          encodeWordList ((ws.map (pairWord [true, true])).reverse ++ acc) := by
      intro ws
      induction ws with
      | nil => intro acc; rfl
      | cons w ws ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          exact ih (pairWord [true, true] w :: acc)
    have h := hfold (decodeWordList u) []
    simp only [encodeWordList, List.append_nil] at h
    rw [h, revWordListW_encodeWordList, List.reverse_reverse, decodeWordList_encodeWordList]
  have hdecode_app : ∀ u v : Word,
      decodeWordList (appendWordListW u v) = decodeWordList u ++ decodeWordList v := by
    intro u v
    unfold appendWordListW
    have hfold : ∀ (ws acc : List Word),
        ws.foldl (fun a w => pairWord w a) (encodeWordList acc) = encodeWordList (ws.reverse ++ acc) := by
      intro ws; induction ws with
      | nil => intro acc; rfl
      | cons w ws ih =>
          intro acc
          simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih (w :: acc)
    have hrev_dec : ∀ w : Word, decodeWordList (revWordListW w) = (decodeWordList w).reverse := by
      intro w; unfold revWordListW
      have h := hfold (decodeWordList w) []
      simp only [encodeWordList, List.append_nil] at h
      rw [h, decodeWordList_encodeWordList]
    have hfold_v : ∀ (ws : List Word) (acc : Word),
        decodeWordList (ws.foldl (fun a w => pairWord w a) acc) = ws.reverse ++ decodeWordList acc := by
      intro ws; induction ws with
      | nil => intro acc; simp
      | cons w ws ih =>
          intro acc
          simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [ih (pairWord w acc)]
          have hd : decodeWordList (pairWord w acc) = w :: decodeWordList acc := by
            rw [decodeWordList]; simp [isPairWord_pairWord]
          rw [hd]
    rw [hfold_v, hrev_dec, List.reverse_reverse]
  let qList : List Word := (gridPairsList m n).map fun cd => pairWord [false, true] (pairWord x cd)
  let bitList : List Word := (tripleGridList m n).map fun cdk => pairWord [true, false] (pairWord x cdk)
  set ansQ := qList.map B
  set ansBit := bitList.map B
  set ans0 := a0 ++ (ansQ ++ ansBit)
  have hhist0 : execHistory M' B x 1 (Nat.succ_le_succ (Nat.zero_le r)) = [ans0] := by
    simp only [execHistory, encodeWordList, M', ↓reduceDIte, round0Gen, fstWord_pairWord,
      hdecode_app, hdecode_tagA, hm_eq, nU, gridPairsW_eq, tripleGridW_eq,
      mapWordListW_encodeWordList, decodeWordList_encodeWordList, List.nil_append,
      List.map_append, List.map_map, Function.comp_def]
    congr 1
    dsimp only [ans0]
    congr 1
    · apply List.map_congr_left
      intro q _; exact hB_A q
    · simp [ansQ, ansBit, qList, bitList, List.map_map, Function.comp_def, n]
  have hexpand_spec : ∀ rest : List Word,
      expandHist (pairWord x (encodeWordList (ans0 :: rest))) =
        encodeWordList (a0 :: a1 :: rest) := by
    intro rest
    have ha0_len : a0.length = m := by simp [a0, m]
    have hansQ_len : ansQ.length = (m + 1) * (n + 1) := by simp [ansQ, qList]
    have hget0 : getElemUnaryW (encodeWordList (ans0 :: rest)) [] = ans0 := by
      have := getElemUnaryW_encodeWordList (ans0 :: rest) 0
      simpa [unaryWord] using this
    have htake_a0 : ans0.take m = a0 := by
      dsimp only [ans0]; rw [← ha0_len]; exact List.take_left
    have hc_eq : countTrueBits a0 = cStar := (countYes_eq_countTrueBits A qs1).symm
    have hdrop_m : ans0.drop m = ansQ ++ ansBit := by
      dsimp only [ans0]; rw [← ha0_len]; exact List.drop_left
    have hqRow_eq : (ans0.drop (m + cStar * (n + 1) + 1)).take n =
        (List.range n).map fun j => decide (j + 1 ≤ dStar) := by
      have hle_q : cStar * (n + 1) + (n + 1) ≤ ansQ.length := by
        rw [hansQ_len]
        have : cStar * (n + 1) + (n + 1) = (cStar + 1) * (n + 1) := by ring
        rw [this]
        exact Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hc_le 1)
      have hrow_full : ((ansQ ++ ansBit).drop (cStar * (n + 1))).take (n + 1) =
          (List.range (n + 1)).map fun d => decide (d ≤ dStar) := by
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        dsimp only [ansQ, qList]
        rw [← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take,
          gridPairsList_row_slice m n cStar hc_le, List.map_map, List.map_map]
        apply List.map_congr_left
        intro d _
        exact hB_Q_at_cStar x d
      have hdrop1 : (ans0.drop (m + cStar * (n + 1) + 1)).take n =
          (((ansQ ++ ansBit).drop (cStar * (n + 1))).take (n + 1)).drop 1 := by
        rw [List.drop_take, show m + cStar * (n + 1) + 1 = m + (cStar * (n + 1) + 1) by omega,
          ← List.drop_drop, hdrop_m, ← List.drop_drop]
        simp [Nat.add_comm]
      rw [hdrop1, hrow_full]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1; exact propext (by omega)
    have hd_rec : countTrueBits ((ans0.drop (m + cStar * (n + 1) + 1)).take n) = dStar := by
      rw [hqRow_eq]; exact countTrueBits_threshold_range n dStar hd_le
    have ha1_rec : (ans0.drop (m + (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) * n)).take qs2.length = a1 := by
      have hdrop_all : ans0.drop (m + (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) * n) =
          ansBit.drop ((cStar * (n + 1) + dStar) * n) := by
        rw [show m + (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) * n =
            (m + (m + 1) * (n + 1)) + (cStar * (n + 1) + dStar) * n by omega,
          ← List.drop_drop, show m + (m + 1) * (n + 1) = m + (m + 1) * (n + 1) from rfl,
          ← List.drop_drop, hdrop_m, ← hansQ_len, List.drop_left]
      rw [hdrop_all]
      have hblk_n : (ansBit.drop ((cStar * (n + 1) + dStar) * n)).take n =
          (List.range n).map fun k =>
            B (pairWord [true, false]
              (pairWord x (pairWord (pairWord (unaryWord cStar) (unaryWord dStar)) (unaryWord k)))) := by
        dsimp only [ansBit, bitList]
        rw [← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take,
          tripleGridList_block_slice m n cStar dStar hc_le hd_le, List.map_map, List.map_map]
        rfl
      have htake_sub : (ansBit.drop ((cStar * (n + 1) + dStar) * n)).take qs2.length =
          ((ansBit.drop ((cStar * (n + 1) + dStar) * n)).take n).take qs2.length := by
        rw [List.take_take, Nat.min_eq_left hqs2_le_n]
      rw [htake_sub, hblk_n]
      apply List.ext_getElem
      · simp [a1, hqs2_le_n]
      · intro k hk1 hk2
        have hk : k < qs2.length := by simpa [a1] using hk2
        simp only [List.getElem_take, List.getElem_map, List.getElem_range]
        rw [hB_Bit2_at_true x k hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, a1, qs2, qs2W, a0, qs1,
          List.getElem_map]
        rw [List.getElem?_eq_getElem hk]
        rfl
    dsimp only [expandHist]
    rw [fstWord_pairWord, sndWord_pairWord, hget0, tailWordListW_encodeWordList, hm_eq,
      takeUnary_eq, unaryWord_length, htake_a0, countTrueBitsW_eq, hc_eq]
    have hrowOff_len : (unaryMulW (unaryWord cStar) (true :: nU x)).length = cStar * (n + 1) := by
      simp [nU, n, unaryWord_length]
    have hdrop1_len : (true :: (unaryWord m ++ unaryMulW (unaryWord cStar) (true :: nU x))).length =
        m + cStar * (n + 1) + 1 := by
      simp [hrowOff_len, unaryWord_length]
    rw [dropUnary_eq (true :: _), hdrop1_len, takeUnary_eq (nU x),
      show (nU x).length = n from unaryWord_length n, countTrueBitsW_eq, hd_rec]
    have hdrop2_len : (unaryWord m ++ unaryMulW (true :: unaryWord m) (true :: nU x) ++
        unaryMulW (unaryMulW (unaryWord cStar) (true :: nU x) ++ unaryWord dStar) (nU x)).length =
        m + (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) * n := by
      simp [nU, n, unaryWord_length]; omega
    rw [dropUnary_eq, hdrop2_len, countWordListW_eq, takeUnary_eq, unaryWord_length]
    change pairWord a0 (pairWord ((ans0.drop (m + (m + 1) * (n + 1) + (cStar * (n + 1) + dStar) * n)).take qs2.length)
      (encodeWordList rest)) = _
    rw [ha1_rec]
    rfl
  -- Prove by induction on `j ≤ r` that `execHistory M' B x (j + 1)` matches `execHistory M A x (j + 2)`.
  have hhist_sync : ∀ (j : Nat) (hj : j ≤ r),
      ∃ rest : List Word,
        execHistory M' B x (j + 1) (Nat.succ_le_succ hj) = ans0 :: rest ∧
        execHistory M A x (j + 2) (Nat.succ_le_succ (Nat.succ_le_succ hj)) = a0 :: a1 :: rest := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨[], hhist0, ?_⟩
        rfl
    | succ j ih =>
        intro hj
        obtain ⟨rest, hM'j, hMj⟩ := ih (Nat.le_of_succ_le hj)
        have hstep_M' : execHistory M' B x (j + 2) (Nat.succ_le_succ hj) =
            ans0 :: (rest ++ [(decodeWordList (M.roundQueryGen ⟨j + 2, Nat.succ_le_succ (Nat.succ_le_succ hj)⟩
              (pairWord x (encodeWordList (a0 :: a1 :: rest))))).map A]) := by
          change execHistory M' B x (j + 1) _ ++ _ = _
          rw [hM'j, List.cons_append]
          congr 1; congr 1; congr 1
          dsimp only [M']
          have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [hne, ↓reduceDIte, fstWord_pairWord, hexpand_spec rest, hdecode_tagA,
            List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro q _; exact hB_A q
        have hstep_M : execHistory M A x (j + 3) (Nat.succ_le_succ (Nat.succ_le_succ hj)) =
            a0 :: a1 :: (rest ++ [(decodeWordList (M.roundQueryGen ⟨j + 2, Nat.succ_le_succ (Nat.succ_le_succ hj)⟩
              (pairWord x (encodeWordList (a0 :: a1 :: rest))))).map A]) := by
          change execHistory M A x (j + 2) _ ++ _ = _
          rw [hMj]
          simp [List.cons_append]
        exact ⟨rest ++ [_], hstep_M', hstep_M⟩
  obtain ⟨rest, hM'r, hMr⟩ := hhist_sync r (Nat.le_refl r)
  unfold MultiRoundParallelMachine.eval
  rw [hM'r]
  dsimp only [M']
  rw [fstWord_pairWord, hexpand_spec rest, ← hMr]
  exact hM x

/-- **Flagship Theorem 2 (Buss–Hay 1991 — Inductive Constant-Round Collapse):**
For EVERY fixed constant `r ≥ 1`, `r` rounds of parallel `NP` queries collapse unconditionally to
**1 single parallel round**: `P_{||r}^{NP} = P_{||1}^{NP}`
(`InMultiRoundParallelNP r L ↔ InMultiRoundParallelNP 1 L`). -/
theorem buss_hay_constant_round_collapse (r : Nat) (hr : 1 ≤ r) (L : Word → Bool) :
    InMultiRoundParallelNP r L ↔ InMultiRoundParallelNP 1 L := by
  constructor
  · intro hL
    induction r with
    | zero => omega
    | succ r ih =>
        cases r with
        | zero => exact hL
        | succ r' =>
            exact ih (Nat.succ_pos r') (fuse_first_two_rounds hL)
  · exact inMultiRoundParallelNP_mono hr

/-- Corollary: `P_{||r}^{NP} = P_{||1}^{SAT}` for every fixed `r ≥ 1`. -/
theorem buss_hay_constant_round_collapse_sat (r : Nat) (hr : 1 ≤ r) (L : Word → Bool) :
    InMultiRoundParallelNP r L ↔ InMultiRoundParallel 1 SATCertificate.satWord L :=
  (buss_hay_constant_round_collapse r hr L).trans (inMultiRoundParallelNP_iff_satWord 1 L)

/-! ### Direct `r`-Round Census-Tuple Uniqueness & Explicit Product Query-Count Bound -/

/-- A valid candidate witness-index trajectory `(S_0, ..., S_{k-1})` for the first `k ≤ r` rounds
of `M` on input `x` with respect to oracle `A` and census tuple `cs : Fin r → Nat`:
in each round `i < k`, `S_i` is a strictly increasing list of `cs i` valid `A`-indices in the
round-`i` query batch determined by the previous characteristic vectors `[charVec ... S_0, ...]`. -/
def ValidCensusTrajectory {r : Nat} (M : MultiRoundParallelMachine r) (A : Word → Bool)
    (x : Word) (cs : Fin r → Nat) : (k : Nat) → k ≤ r → List (List Nat) → Prop
  | 0, _, ss => ss = []
  | k + 1, hk, ss =>
      ∃ prevS sk, ss = prevS ++ [sk] ∧
        ValidCensusTrajectory M A x cs k (Nat.le_of_succ_le hk) prevS ∧
        let prevAns := execHistory M A x k (Nat.le_of_succ_le hk)
        let qs := decodeWordList (M.roundQueryGen ⟨k, hk⟩ (pairWord x (encodeWordList prevAns)))
        sk.length = cs ⟨k, hk⟩ ∧ sk.Pairwise (· < ·) ∧
        ∀ i ∈ sk, i < qs.length ∧ A qs[i]! = true

/-- True round-`i` census count `c*_i = countYes A (execRoundQueries M A x i)`. -/
def trueCensusTuple {r : Nat} (M : MultiRoundParallelMachine r) (A : Word → Bool)
    (x : Word) (i : Fin r) : Nat :=
  countYes A (execRoundQueries M A x i)

/-- Every `k`-step valid census trajectory has length `k`. -/
theorem validCensusTrajectory_length {r : Nat} (M : MultiRoundParallelMachine r) (A : Word → Bool)
    (x : Word) (cs : Fin r → Nat) :
    ∀ (k : Nat) (hk : k ≤ r) (ss : List (List Nat)),
      ValidCensusTrajectory M A x cs k hk ss → ss.length = k
  | 0, _, _, hval => by subst hval; rfl
  | k + 1, hk, _, ⟨prevS, sk, hss, hprev, _⟩ => by
      subst hss
      simp [validCensusTrajectory_length M A x cs k (Nat.le_of_succ_le hk) prevS hprev]

/-- **Direct `r`-Round Census-Tuple Uniqueness Theorem:**
When a candidate trajectory `ss` is valid at the true census tuple `trueCensusTuple M A x`, the
resulting characteristic bit-vectors at every round `k ≤ r` uniquely recover `execHistory M A x k`! -/
theorem census_tuple_unique_execution {r : Nat} (M : MultiRoundParallelMachine r)
    (A : Word → Bool) (x : Word) :
    ∀ (k : Nat) (hk : k ≤ r) (ss : List (List Nat)),
      ValidCensusTrajectory M A x (trueCensusTuple M A x) k hk ss →
      (List.range k).map (fun i =>
        if hi : i < r then
          charVec (execRoundQueries M A x ⟨i, hi⟩).length (ss.getD i [])
        else []) =
      execHistory M A x k hk
  | 0, _, ss, hval => by
      subst hval; rfl
  | k + 1, hk, ss, ⟨prevS, sk, hss, hprev, hlen, hpw, hmem⟩ => by
      subst hss
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have ih := census_tuple_unique_execution M A x k hk' prevS hprev
      have hprev_len : prevS.length = k :=
        validCensusTrajectory_length M A x (trueCensusTuple M A x) k hk' prevS hprev
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hprefix : (List.range k).map (fun i =>
            if hi : i < r then charVec (execRoundQueries M A x ⟨i, hi⟩).length ((prevS ++ [sk]).getD i [])
            else []) =
          (List.range k).map (fun i =>
            if hi : i < r then charVec (execRoundQueries M A x ⟨i, hi⟩).length (prevS.getD i [])
            else []) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        have hget : (prevS ++ [sk]).getD i [] = prevS.getD i [] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < prevS.length)]
        rw [hget]
      rw [hprefix, ih]
      have hk_lt : k < r := hk
      simp only [hk_lt, ↓reduceDIte]
      have hget_k : (prevS ++ [sk]).getD k [] = sk := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : prevS.length ≤ k),
          hprev_len]
      rw [hget_k]
      have hlast : charVec (execRoundQueries M A x ⟨k, hk⟩).length sk =
          (execRoundQueries M A x ⟨k, hk⟩).map A :=
        unique_witness_set_at_true_census A (execRoundQueries M A x ⟨k, hk⟩) sk hlen hpw hmem
      rw [hlast]
      rfl

/-- Exact direct `r`-round Buss–Hay census-product query count for batch sizes `ms : List Nat`:
asks every prefix census-existence query `Q_{c_0, ..., c_k}` (`k < r`) plus every acceptance
query `Acc_{c_0, ..., c_{r-1}}`. -/
def bussHayProductQueries (ms : List Nat) : Nat :=
  ((List.range ms.length).map fun k => ((ms.take (k + 1)).map (· + 1)).prod).sum +
    (ms.map (· + 1)).prod

/-- **Explicit Product Query-Count Bound (`O(∏_{i=1}^r (m_i + 1))`):**
1. For every batch-size list `ms`, `bussHayProductQueries ms ≤ (ms.length + 1) * ∏_{i} (m_i + 1)`.
2. When every round asks at least 1 query (`∀ m ∈ ms, 1 ≤ m`), the geometric prefix sum satisfies
   the sharp linear-factor bound `bussHayProductQueries ms ≤ 3 * ∏_{i} (m_i + 1)`.
3. For any fixed `r : Nat` and uniform polynomial batch bound `m_i ≤ c * (n + 1) ^ k`,
   `bussHayProductQueries ms ≤ (r + 1) * (c + 1) ^ r * (n + 1) ^ (k * r)` (strictly polynomial). -/
theorem buss_hay_r_round_product_query_bound (ms : List Nat) :
    bussHayProductQueries ms ≤ (ms.length + 1) * (ms.map (· + 1)).prod ∧
    ((∀ m ∈ ms, 1 ≤ m) → bussHayProductQueries ms ≤ 3 * (ms.map (· + 1)).prod) ∧
    (∀ c k n : Nat, (∀ m ∈ ms, m ≤ c * (n + 1) ^ k) →
      bussHayProductQueries ms ≤
        (ms.length + 1) * (c + 1) ^ ms.length * (n + 1) ^ (k * ms.length)) := by
  have hprod_take_le : ∀ (ls : List Nat) (t : Nat),
      ((ls.take t).map (· + 1)).prod ≤ (ls.map (· + 1)).prod := by
    intro ls t
    have hsplit : ls = ls.take t ++ ls.drop t := (List.take_append_drop t ls).symm
    conv_rhs => rw [hsplit, List.map_append, List.prod_append]
    have hpos : 1 ≤ ((ls.drop t).map (· + 1)).prod := by
      induction (ls.drop t) with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos (Nat.succ_pos a) ih
    exact Nat.le_mul_of_pos_right _ hpos
  have hbound1 : bussHayProductQueries ms ≤ (ms.length + 1) * (ms.map (· + 1)).prod := by
    unfold bussHayProductQueries
    have hsum : ((List.range ms.length).map fun k => ((ms.take (k + 1)).map (· + 1)).prod).sum ≤
        ms.length * (ms.map (· + 1)).prod := by
      have hle_sum : ∀ (is : List Nat) (f : Nat → Nat) (B : Nat),
          (∀ i ∈ is, f i ≤ B) → (is.map f).sum ≤ is.length * B := by
        intro is f B hf
        induction is with
        | nil => simp
        | cons i is ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h1 := hf i (List.mem_cons_self ..)
            have h2 := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
            omega
      simpa using hle_sum (List.range ms.length) (fun k => ((ms.take (k + 1)).map (· + 1)).prod)
        (ms.map (· + 1)).prod (fun k _ => hprod_take_le ms (k + 1))
    rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨hbound1, fun hge1 => ?_, fun c k n hpoly => ?_⟩
  · -- Geometric sum bound when `∀ m ∈ ms, 1 ≤ m` (each factor `m + 1 ≥ 2`).
    unfold bussHayProductQueries
    have hgeom : ∀ ls : List Nat, (∀ m ∈ ls, 1 ≤ m) →
        ((List.range ls.length).map fun j => ((ls.take (j + 1)).map (· + 1)).prod).sum ≤
          2 * (ls.map (· + 1)).prod := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => intro _; simp
      | append_singleton xs m ih =>
          intro hxs
          have hxs' : ∀ a ∈ xs, 1 ≤ a := fun a ha => hxs a (List.mem_append_left _ ha)
          have hm1 : 1 ≤ m := hxs m (List.mem_append_right _ (List.mem_cons_self ..))
          have hih := ih hxs'
          rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
            List.map_singleton, List.sum_append, List.sum_singleton]
          have hpre : (List.range xs.length).map (fun j => (((xs ++ [m]).take (j + 1)).map (· + 1)).prod) =
              (List.range xs.length).map (fun j => ((xs.take (j + 1)).map (· + 1)).prod) := by
            apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            rw [List.take_append_of_le_length (by omega)]
          rw [hpre, List.take_of_length_le (by simp), List.map_append, List.prod_append,
            List.map_singleton, List.prod_singleton]
          have hm2 : 2 ≤ m + 1 := by omega
          have hmul : 2 * (xs.map (· + 1)).prod ≤ (xs.map (· + 1)).prod * (m + 1) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm2
          omega
    have h := hgeom ms hge1
    omega
  · -- Polynomial bound when `∀ m ∈ ms, m ≤ c * (n + 1) ^ k`.
    have hprod_poly : ∀ ls : List Nat, (∀ m ∈ ls, m ≤ c * (n + 1) ^ k) →
        (ls.map (· + 1)).prod ≤ (c + 1) ^ ls.length * (n + 1) ^ (k * ls.length) := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons m ls ih =>
          intro hls
          have hm := hls m (List.mem_cons_self ..)
          have htail := ih (fun a ha => hls a (List.mem_cons_of_mem _ ha))
          have h1 : 1 ≤ (n + 1) ^ k := Nat.pow_pos (Nat.succ_pos n)
          have hm1 : m + 1 ≤ (c + 1) * (n + 1) ^ k := by rw [Nat.add_mul, Nat.one_mul]; omega
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          calc (m + 1) * (ls.map (· + 1)).prod
              ≤ ((c + 1) * (n + 1) ^ k) * ((c + 1) ^ ls.length * (n + 1) ^ (k * ls.length)) :=
                  Nat.mul_le_mul hm1 htail
            _ = ((c + 1) ^ ls.length * (c + 1)) * ((n + 1) ^ (k * ls.length) * (n + 1) ^ k) := by ring
            _ = (c + 1) ^ (ls.length + 1) * (n + 1) ^ (k * ls.length + k) := by
                  rw [← Nat.pow_succ, ← Nat.pow_add]
            _ = (c + 1) ^ (ls.length + 1) * (n + 1) ^ (k * (ls.length + 1)) := by
                  rw [Nat.mul_add, Nat.mul_one]
    calc bussHayProductQueries ms
        ≤ (ms.length + 1) * (ms.map (· + 1)).prod := hbound1
      _ ≤ (ms.length + 1) * ((c + 1) ^ ms.length * (n + 1) ^ (k * ms.length)) :=
            Nat.mul_le_mul_left _ (hprod_poly ms hpoly)
      _ = (ms.length + 1) * (c + 1) ^ ms.length * (n + 1) ^ (k * ms.length) := by ring

end PNP.BH91ConstantRoundCollapseCore


