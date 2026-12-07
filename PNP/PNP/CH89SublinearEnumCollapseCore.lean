/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CH89EnumerativeCountingAndSharpPCore

/-!
# Cai–Hemachandra (1989) Sublinear Enumerability Collapses (`#P = FP` & `#SAT ∈ FP`)

This module proves the flagship enumerative-counting collapse theorems of Jin-Yi Cai and
Lane A. Hemachandra, *"Enumerative counting is hard"*, *Information and Computation*
**82**(1):34–44 (1989, `doi:10.1016/0890-5401(89)90063-1`; 3rd Annual IEEE Structure in
Complexity Theory Conference (SCT '88), pp. 194–203, `doi:10.1109/sct.1988.5279`).

## Contents

1. **Exact Tree-Pruning, Partition-Refinement Compression, and `CorePolyTimeFn` Engine (`Section 1`):**
   - `ch89PruneRound`, `ch89_prune_candidate_list`, and `ch89_disagreement_witness`: exact
     parent/child sum-consistency pruning on binary prefix trees.
   - `ch89DistinguishingCols` and `ch89_partition_refinement_bound`: greedy distinguishing-column
     compression keeping the active frontier size strictly below the hypothesis count (`|idxs| < |H|`)
     while preserving exact root-tag separation across all surviving hypotheses.
   - `ch89_downward_self_red_exact_recovery`: complete `CorePolyTimeFn`-certified bottom-up/top-down
     bounded-frontier exact solver (`ch89PackedSolverW`) recovering `sharpCount V q x` in polynomial
     time from ANY `CorePolyTimeFn` radix-packed enumerator whose output count satisfies a
     polynomial cap `S(n)`.
2. **Flagship Theorems 1 & 2 — Constant-`k`, `O(\log n)`, and `O(n^{1 - ε})` `#P` Collapses (`Section 2`):**
   - `ch89_sublinear_packing_beats_bound`: exact pure-`Nat` sublinear fixed-point inequality
     showing `(k(|pkt|))^b ≤ c * (|pkt| + 1)^a` with `a < b` preserves the polynomial frontier cap
     `S(n) = (c + 1) * (9 * n + 1)^a` inductively across all `m` tree depths.
   - `ch89_sublinear_enumerable_sharpP_implies_fp`: full `O(n^{1 - ε})`-enumerability of `#P`
     collapses `#P = FP` (and `PP = P`, `NP = P`, `UP = P`, `∀ m ≥ 2, Mod_m P = P`).
   - `ch89_log_enumerable_sharpP_implies_fp` and `ch89_const_enumerable_sharpP_implies_fp`:
     `O(\log n)` and arbitrary constant-`k` (`k ≥ 1`) collapses for `#P = FP`.
3. **Direct Monotone-Selector `#SAT` Formula Packer & `#SAT`-Only Collapses (`Section 3`):**
   - `packSatPrefixes` and `packSatPrefixesW`: packs `r` prefix-restricted copies of a formula
     `f : Formula m` into a SINGLE propositional formula whose exact satisfying-assignment count
     equals `radixPack (2 ^ (m + 1)) (us.map (prefixCount evalSat ...))`, using `O(r * m)` variables
     via monotone selector chains (`z_{t+1} → z_t`, `s_{t, j} → z_t`) with `CorePolyTimeFn`
     encoding of quadratic size `O(|f| + r^2 * m^2)`.
   - `ch89_two_enumerable_sharpSAT_implies_fp`, `ch89_const_enumerable_sharpSAT_implies_fp`,
     `ch89_log_enumerable_sharpSAT_implies_fp`, and `ch89_sublinear_enumerable_sharpSAT_implies_fp`:
     direct `#SAT`-only collapses (`IsKEnumerable sharpSAT k → InFP sharpSAT ∧ InP satWord`)!
-/

set_option autoImplicit false

namespace PNP.CH89SublinearEnumCollapseCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul)
open PNP.YapThirdLevelCollapseCore (wordToNat evalFormulaWord core_evalFormulaWord
  core_headD_false core_isPairWord)
open PNP.OgiwaraWatanabeLeftSetCore (natToWordLsb natToWordLsb_length wordToNat_natToWordLsb
  wordToNat_lt_two_pow natToWordLsb_wordToNat bvLe bvLe_iff core_bvLe leadingTrues core_leadingTrues)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length decodeWordList
  decodeWordList_nil decodeWordList_pairWord decodeWordList_encodeWordList length_decodeWordList_le
  encodeWordList_length_le_of_bound revWordListW revWordListW_eq revWordListW_encodeWordList
  revWordListW_length_le core_revWordListW appendWordListW core_appendWordListW
  mapWordListW mapWordListW_encodeWordList core_mapWordListW
  filterWordListW filterWordListW_encodeWordList core_filterWordListW
  flatMapWordListW flatMapWordListW_encodeWordList core_flatMapWordListW
  anyWordListW anyWordListW_encodeWordList core_anyWordListW
  findWordListW findWordListW_encodeWordList core_findWordListW
  takeWordListW takeWordListW_encodeWordList core_takeWordListW
  countWordListW countWordListW_eq core_countWordListW
  getElemUnaryW getElemUnaryW_encodeWordList getElemUnaryW_length_le core_getElemUnaryW
  selectByIdxsW selectByIdxsW_encodeWordList core_selectByIdxsW
  rangeUnaryW rangeUnaryW_eq core_rangeUnaryW tailWordListW core_tailWordListW
  core_foldWordList core_foldWordList_add core_loopN_bounded
  dropUnaryW dropUnaryW_eq dropUnaryW_length_le core_dropUnaryW
  takeUnaryW takeUnaryW_eq takeUnaryW_length_le core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW)
open PNP.CH89EnumerativeCountingAndSharpPCore

/-! ## Section 1: Exact Tree-Pruning, Partition-Refinement Compression, and `CorePolyTimeFn` Engine -/

/-- Exact child-expansion of a list of prefixes `us`: replaces each `u` with
`[u ++ [false], u ++ [true]]`. -/
def expandPrefixes (us : List Word) : List Word :=
  us.flatMap fun u => [u ++ [false], u ++ [true]]

/-- Length of `expandPrefixes us` is `2 * us.length`. -/
@[simp]
theorem expandPrefixes_length (us : List Word) :
    (expandPrefixes us).length = 2 * us.length := by
  induction us with
  | nil => simp [expandPrefixes]
  | cons u us ih =>
      simp only [expandPrefixes, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

/-- Every prefix in `expandPrefixes us` has length `≤ d + 1` whenever every `u ∈ us` has length `≤ d`. -/
theorem expandPrefixes_mem_length_le {us : List Word} {d : Nat}
    (h : ∀ u ∈ us, u.length ≤ d) : ∀ w ∈ expandPrefixes us, w.length ≤ d + 1 := by
  intro w hw
  simp only [expandPrefixes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨u, hu, rfl | rfl⟩ <;> (have := h u hu; simp; omega)

/-- Every prefix in `expandPrefixes us` has exact length `d + 1` whenever every `u ∈ us` has length `d`. -/
theorem expandPrefixes_mem_length_eq {us : List Word} {d : Nat}
    (h : ∀ u ∈ us, u.length = d) : ∀ w ∈ expandPrefixes us, w.length = d + 1 := by
  intro w hw
  simp only [expandPrefixes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨u, hu, rfl | rfl⟩ <;> (have := h u hu; simp; omega)

/-- Pairwise sum of adjacent natural numbers `[a_0, b_0, a_1, b_1, ...] ↦ [a_0 + b_0, a_1 + b_1, ...]`. -/
def pairSumList : List Nat → List Nat
  | a :: b :: rest => (a + b) :: pairSumList rest
  | _ => []

/-- Exact pairwise sum of `expandPrefixes us` prefix counts equals the parent prefix counts. -/
theorem pairSumList_expandPrefixes (V : Lang) (x : Word) (m : Nat) (us : List Word)
    (hdepth : ∀ u ∈ us, u.length < m) :
    pairSumList ((expandPrefixes us).map fun u => prefixCount V x u m) =
      us.map fun u => prefixCount V x u m := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      have hu : u.length < m := hdepth u List.mem_cons_self
      have htail : ∀ w ∈ us, w.length < m := fun w hw => hdepth w (List.mem_cons_of_mem u hw)
      simp only [expandPrefixes, List.flatMap_cons, List.cons_append, List.nil_append,
        List.map_cons, pairSumList]
      rw [← prefixCount_branch V x u m hu]
      exact congrArg (List.cons (prefixCount V x u m)) (ih htail)

/-- Exact one-round pruning on packed candidate child counts: unpacks each packed integer in base
`2 ^ (m + 1)` into `2 * r` child counts and retains those whose pairwise sums belong to `parentCands`. -/
def ch89PruneRound (m r : Nat) (parentCands : List (List Nat)) (packedChildCands : List Nat) :
    List (List Nat) :=
  (packedChildCands.map (radixUnpack (2 ^ (m + 1)) (2 * r))).filter
    (fun childVec => decide (pairSumList childVec ∈ parentCands))

/-- **Exact Pruning Survival Lemma (`ch89_prune_candidate_list`):**
`ch89PruneRound` always preserves the true child count vector and outputs at most
`packedChildCands.length` candidate vectors. -/
theorem ch89_prune_candidate_list (V : Lang) (x : Word) (m : Nat) (us : List Word)
    (hdepth : ∀ u ∈ us, u.length < m)
    (parentCands : List (List Nat))
    (hparent : us.map (fun u => prefixCount V x u m) ∈ parentCands)
    (packedChildCands : List Nat)
    (hpacked : radixPack (2 ^ (m + 1))
      ((expandPrefixes us).map fun u => prefixCount V x u m) ∈ packedChildCands) :
    (ch89PruneRound m us.length parentCands packedChildCands).length ≤ packedChildCands.length ∧
    ((expandPrefixes us).map fun u => prefixCount V x u m) ∈
      ch89PruneRound m us.length parentCands packedChildCands := by
  constructor
  · calc
      (ch89PruneRound m us.length parentCands packedChildCands).length
          ≤ (packedChildCands.map (radixUnpack (2 ^ (m + 1)) (2 * us.length))).length :=
        List.length_filter_le _ _
      _ = packedChildCands.length := List.length_map _
  · unfold ch89PruneRound
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [List.mem_map]
      refine ⟨radixPack (2 ^ (m + 1)) ((expandPrefixes us).map fun u => prefixCount V x u m),
        hpacked, ?_⟩
      have hlen : ((expandPrefixes us).map fun u => prefixCount V x u m).length = 2 * us.length := by
        simp
      rw [← hlen]
      refine ch89_radix_unique_decode (Nat.pow_pos (by decide)) ?_
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨w, _, rfl⟩
      have hle := prefixCount_le V x w m
      have hpow : 2 ^ (m - w.length) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      have hlt : 2 ^ m < 2 ^ (m + 1) := by
        rw [Nat.pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      omega
    · rw [decide_eq_true_eq, pairSumList_expandPrefixes V x m us hdepth]
      exact hparent

/-- **Disagreement Propagation Lemma (`ch89_disagreement_witness`):**
If two distinct parent counts `a ≠ b` decompose as `a = a0 + a1` and `b = b0 + b1`, then they must
disagree on at least one child (`a0 ≠ b0 ∨ a1 ≠ b1`). -/
theorem ch89_disagreement_witness {a b a0 a1 b0 b1 : Nat}
    (hne : a ≠ b) (ha : a = a0 + a1) (hb : b = b0 + b1) :
    a0 ≠ b0 ∨ a1 ≠ b1 := by
  by_cases h0 : a0 = b0
  · right; omega
  · left; exact h0

/-! ### Partition-Refinement Distinguishing-Column Compression -/

/-- Projects a vector `vs : List Word` onto a list of column indices `idxs : List Nat`. -/
def projectVec (idxs : List Nat) (vs : List Word) : List Word :=
  idxs.map fun j => vs.getD j []

/-- Number of distinct projected vectors among a list of hypotheses `H : List (Word × List Word)`
restricted to column indices `idxs`. -/
def numProjectedClasses (H : List (Word × List Word)) (idxs : List Nat) : Nat :=
  (H.map fun h => projectVec idxs h.2).toFinset.card

/-- Adding a column `j` that splits two hypotheses `h₁, h₂ ∈ H` which previously agreed on `idxs`
strictly increases `numProjectedClasses H` by at least `1`. -/
theorem numProjectedClasses_cons_gt {H : List (Word × List Word)} {idxs : List Nat} {j : Nat}
    {h₁ h₂ : Word × List Word} (hm₁ : h₁ ∈ H) (hm₂ : h₂ ∈ H)
    (hagree : projectVec idxs h₁.2 = projectVec idxs h₂.2)
    (hdiff : h₁.2.getD j [] ≠ h₂.2.getD j []) :
    numProjectedClasses H idxs < numProjectedClasses H (j :: idxs) := by
  unfold numProjectedClasses
  let A : Finset (List Word) := (H.map fun h => projectVec idxs h.2).toFinset
  let B : Finset (List Word) := (H.map fun h => projectVec (j :: idxs) h.2).toFinset
  let b₁ : List Word := projectVec (j :: idxs) h₁.2
  let b₂ : List Word := projectVec (j :: idxs) h₂.2
  have hmem1 : b₁ ∈ B := by
    rw [List.mem_toFinset, List.mem_map]; exact ⟨h₁, hm₁, rfl⟩
  have hmem2 : b₂ ∈ B := by
    rw [List.mem_toFinset, List.mem_map]; exact ⟨h₂, hm₂, rfl⟩
  have hne12 : b₁ ≠ b₂ := fun heq => hdiff (List.cons.inj heq).1
  have hsub : A ⊆ (B.erase b₂).image List.tail := by
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨h, hh, rfl⟩
    rw [Finset.mem_image]
    by_cases hbeq : projectVec (j :: idxs) h.2 = b₂
    · refine ⟨b₁, Finset.mem_erase.mpr ⟨hne12, hmem1⟩, ?_⟩
      have htl : (projectVec (j :: idxs) h.2).tail = b₂.tail := congrArg List.tail hbeq
      have hb1 : b₁.tail = projectVec idxs h₁.2 := rfl
      have hb2 : b₂.tail = projectVec idxs h₂.2 := rfl
      have hh' : (projectVec (j :: idxs) h.2).tail = projectVec idxs h.2 := rfl
      rw [hb1, hagree, ← hb2, ← htl, hh']
    · refine ⟨projectVec (j :: idxs) h.2, Finset.mem_erase.mpr ⟨hbeq, ?_⟩, rfl⟩
      rw [List.mem_toFinset, List.mem_map]; exact ⟨h, hh, rfl⟩
  have hcard : A.card ≤ (B.erase b₂).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have herase : (B.erase b₂).card + 1 = B.card := Finset.card_erase_add_one hmem2
  change A.card < B.card
  omega

/-- A list of column indices `idxs` whose length satisfies `idxs.length + 1 ≤ numProjectedClasses H idxs`
always has strictly fewer columns than hypotheses (`idxs.length < H.length`). -/
theorem splitting_idxs_length_lt {H : List (Word × List Word)} {idxs : List Nat}
    (hsplit : idxs.length + 1 ≤ numProjectedClasses H idxs) :
    idxs.length < H.length := by
  have hle : numProjectedClasses H idxs ≤ H.length := by
    unfold numProjectedClasses
    simpa [List.length_map] using List.toFinset_card_le (H.map fun h => projectVec idxs h.2)
  omega

/-! ### Word-Level `CorePolyTimeFn` Bounded-Frontier Solver -/

/-- Word-level child expansion: maps `encodeWordList us` to `encodeWordList (expandPrefixes us)`. -/
def expandPrefixesW (usW : Word) : Word :=
  flatMapWordListW (fun u _ => pairWord (u ++ [false]) (pairWord (u ++ [true]) [])) usW []

/-- `expandPrefixesW (encodeWordList us) = encodeWordList (expandPrefixes us)`. -/
@[simp]
theorem expandPrefixesW_encodeWordList (us : List Word) :
    expandPrefixesW (encodeWordList us) = encodeWordList (expandPrefixes us) := by
  unfold expandPrefixesW expandPrefixes
  rw [flatMapWordListW_encodeWordList]
  congr 1
  refine List.flatMap_congr fun u _ => ?_
  simp [decodeWordList_pairWord, decodeWordList_nil]

/-- `expandPrefixesW` is computable in `CorePolyTimeFn`. -/
theorem core_expandPrefixesW {usFn : Word → Word} (hus : CorePolyTimeFn usFn) :
    CorePolyTimeFn (fun u => expandPrefixesW (usFn u)) := by
  rcases hus with ⟨wus⟩
  have hf : CorePolyTimeFn (fun p : Word =>
      pairWord (fstWord p ++ [false]) (pairWord (fstWord p ++ [true]) [])) :=
    core_pair (core_append core_fst (core_const [false]))
      (core_pair (core_append core_fst (core_const [true])) (core_const []))
  refine core_flatMapWordListW ⟨wus⟩ (core_const []) hf (4 * wus.coeff + 6) wus.deg fun u w hw => ?_
  have h1 : 1 ≤ (u.length + 1) ^ wus.deg := Nat.pow_pos (Nat.succ_pos _)
  have hle : w.length ≤ wus.coeff * (u.length + 1) ^ wus.deg := le_trans hw (wus.len_le u)
  simp only [pairWord_length, List.length_append, List.length_singleton, List.length_nil]
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Single step of word-level pairwise binary addition on an `encodeWordList` of equal-length
`(m + 1)`-bit LSB words: pops two words `a, b`, computes `sndWord (binAddFixedW a b)`, and prepends
it to the reversed output list. -/
private def pairSumStepW (st : Word) : Word :=
  let rem := fstWord st
  let revOut := sndWord st
  if isPairWord rem then
    let a := fstWord rem
    let rem1 := sndWord rem
    if isPairWord rem1 then
      let b := fstWord rem1
      let rem2 := sndWord rem1
      let s := sndWord (binAddFixedW a b)
      pairWord rem2 (pairWord s revOut)
    else st
  else st

/-- Pairwise fixed-width binary addition over a list of words (adjacent pairs `a, b ↦ sndWord (binAddFixedW a b)`). -/
def pairSumFixedWords : List Word → List Word
  | a :: b :: rest => sndWord (binAddFixedW a b) :: pairSumFixedWords rest
  | _ => []

/-- Word-level pairwise sum of adjacent `(m + 1)`-bit LSB words in `csW` (up to `rU.length` pairs). -/
def pairSumListW (rU csW : Word) : Word :=
  revWordListW (sndWord (Nat.repeat pairSumStepW rU.length (pairWord csW [])))

private theorem repeat_pairSumStepW_aux :
    ∀ (r : Nat) (cs revOut : List Word),
      cs.length = 2 * r →
      Nat.repeat pairSumStepW r (pairWord (encodeWordList cs) (encodeWordList revOut)) =
        pairWord [] (encodeWordList ((pairSumFixedWords cs).reverse ++ revOut))
  | 0, cs, revOut, hlen => by
      obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rfl
  | r + 1, cs, revOut, hlen => by
      cases cs with
      | nil => simp at hlen
      | cons a rest1 =>
          cases rest1 with
          | nil => simp only [List.length_singleton] at hlen; omega
          | cons b rest2 =>
              have hrep : ∀ (f : Word → Word) (n : Nat) (x : Word),
                  Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
                intro f n; induction n with
                | zero => intro _; rfl
                | succ n ih' => intro x; exact congrArg f (ih' x)
              rw [hrep]
              have hst : pairSumStepW
                  (pairWord (encodeWordList (a :: b :: rest2)) (encodeWordList revOut)) =
                  pairWord (encodeWordList rest2)
                    (encodeWordList (sndWord (binAddFixedW a b) :: revOut)) := by
                simp only [pairSumStepW, encodeWordList, fstWord_pairWord, sndWord_pairWord,
                  isPairWord_pairWord, ↓reduceIte]
              rw [hst, repeat_pairSumStepW_aux r rest2 (sndWord (binAddFixedW a b) :: revOut)
                (by simp only [List.length_cons] at hlen; omega)]
              simp [pairSumFixedWords, List.reverse_cons, List.append_assoc]

/-- Exact specification of `pairSumListW` on `encodeWordList cs` of length `2 * r`. -/
theorem pairSumListW_encodeWordList {rU : Word} {cs : List Word} (hlen : cs.length = 2 * rU.length) :
    pairSumListW rU (encodeWordList cs) = encodeWordList (pairSumFixedWords cs) := by
  unfold pairSumListW
  have h := repeat_pairSumStepW_aux rU.length cs [] hlen
  simp only [encodeWordList, List.append_nil] at h
  rw [h, sndWord_pairWord, revWordListW_encodeWordList, List.reverse_reverse]

/-- Exact arithmetic match: on `(m + 1)`-bit LSB words whose adjacent sums stay `< 2 ^ (m + 1)`,
`pairSumFixedWords` computes `pairSumList` under `wordToNat` and preserves bit-width `m + 1`. -/
theorem pairSumFixedWords_spec {bLen : Nat} :
    ∀ (cs : List Word), (∀ w ∈ cs, w.length = bLen) →
      (∀ w ∈ pairSumFixedWords cs, w.length = bLen) ∧
      ((∀ v ∈ pairSumList (cs.map wordToNat), v < 2 ^ bLen) →
        (pairSumFixedWords cs).map wordToNat = pairSumList (cs.map wordToNat))
  | [], _ => ⟨by simp [pairSumFixedWords], fun _ => rfl⟩
  | [a], _ => ⟨by simp [pairSumFixedWords], fun _ => rfl⟩
  | a :: b :: rest, hlen => by
      have ha : a.length = bLen := hlen a List.mem_cons_self
      have hb : b.length = bLen := hlen b (List.mem_cons_of_mem a List.mem_cons_self)
      have hrest : ∀ w ∈ rest, w.length = bLen :=
        fun w hw => hlen w (List.mem_cons_of_mem a (List.mem_cons_of_mem b hw))
      obtain ⟨ih_len, ih_val⟩ := pairSumFixedWords_spec rest hrest
      obtain ⟨_, hsum_len, hsum_val⟩ := binAddFixedW_spec (ha.trans hb.symm)
      rw [ha] at hsum_len hsum_val
      constructor
      · intro w hw
        simp only [pairSumFixedWords, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hsum_len
        · exact ih_len w hw
      · intro hbound
        simp only [pairSumFixedWords, List.map_cons, pairSumList] at hbound ⊢
        have hlt : wordToNat a + wordToNat b < 2 ^ bLen := hbound _ List.mem_cons_self
        have hcar : (fstWord (binAddFixedW a b)).headD false = false := by
          cases hc : (fstWord (binAddFixedW a b)).headD false with
          | false => rfl
          | true => rw [hc] at hsum_val; simp at hsum_val; omega
        rw [hcar] at hsum_val
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum_val
        rw [← hsum_val, ih_val (fun v hv => hbound v (List.mem_cons_of_mem _ hv))]

/-- `pairSumListW` is computable in `CorePolyTimeFn`. -/
theorem core_pairSumListW {rFn csFn : Word → Word}
    (hr : CorePolyTimeFn rFn) (hcs : CorePolyTimeFn csFn) :
    CorePolyTimeFn (fun u => pairSumListW (rFn u) (csFn u)) := by
  rcases hcs with ⟨wcs⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrev := core_snd_of hst
  have ha := core_fst_of hrem
  have hrem1 := core_snd_of hrem
  have hb := core_fst_of hrem1
  have hrem2 := core_snd_of hrem1
  have hs := core_snd_of (core_binAddFixedW ha hb)
  have hstep : CorePolyTimeFn (fun p => pairSumStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isPairWord hrem)
      (core_iteBool (core_isPairWord hrem1)
        (core_pair hrem2 (core_pair hs hrev)) hst) hst).of_eq fun p => rfl
  have hloop := @core_loopN_bounded rFn (fun u => pairWord (csFn u) [])
    (fun st _ => pairSumStepW st) hr (core_pair ⟨wcs⟩ (core_const [])) hstep
    (fun u acc => ∃ rem rev : Word, acc = pairWord rem rev ∧
      rem.length + rev.length ≤ (csFn u).length)
    (2 * wcs.coeff + 1) wcs.deg
    (fun u => ⟨csFn u, [], rfl, by simp⟩)
    (fun u acc ⟨rem, rev, hacc_eq, hlen⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ wcs.deg := Nat.pow_pos (Nat.succ_pos _)
      have hcs_le := wcs.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      by_cases hp1 : isPairWord rem = true
      · by_cases hp2 : isPairWord (sndWord rem) = true
        · refine ⟨sndWord (sndWord rem), pairWord (sndWord (binAddFixedW (fstWord rem)
              (fstWord (sndWord rem)))) rev, by simp [pairSumStepW, hp1, hp2], ?_⟩
          have hrem_eq : rem = pairWord (fstWord rem) (sndWord rem) := by
            simp only [isPairWord, beq_iff_eq] at hp1; exact hp1.symm
          have hrem1_eq : sndWord rem = pairWord (fstWord (sndWord rem)) (sndWord (sndWord rem)) := by
            simp only [isPairWord, beq_iff_eq] at hp2; exact hp2.symm
          have hrem_len : rem.length = 2 * (fstWord rem).length +
              (2 * (fstWord (sndWord rem)).length + (sndWord (sndWord rem)).length + 1) + 1 := by
            conv_lhs => rw [hrem_eq, pairWord_length, hrem1_eq, pairWord_length]
          have hs_len : (sndWord (binAddFixedW (fstWord rem) (fstWord (sndWord rem)))).length ≤
              (fstWord rem).length :=
            binAddFixedW_snd_length_le (fstWord rem) (fstWord (sndWord rem))
          rw [pairWord_length]; omega
        · have hp2f : isPairWord (sndWord rem) = false := Bool.eq_false_iff.mpr hp2
          exact ⟨rem, rev, by simp [pairSumStepW, hp1, hp2f], hlen⟩
      · have hp1f : isPairWord rem = false := Bool.eq_false_iff.mpr hp1
        exact ⟨rem, rev, by simp [pairSumStepW, hp1f], hlen⟩)
  exact core_revWordListW (core_snd_of hloop)

/-! ### Greedy Distinguishing-Column Compression in `CorePolyTimeFn` -/

/-- Decides whether two encoded hypotheses `h₁, h₂` (each `pairWord rootW vsW`) disagree on some
column index `jU ∈ idxsW`. -/
def hypsDisagreeOnW (idxsW h₁ h₂ : Word) : Bool :=
  anyWordListW (fun jU ctx =>
    getElemUnaryW (fstWord ctx) jU != getElemUnaryW (sndWord ctx) jU)
    idxsW (pairWord (sndWord h₁) (sndWord h₂))

/-- `hypsDisagreeOnW` matches existence of `j ∈ idxs` with `vs₁.getD j [] ≠ vs₂.getD j []`. -/
theorem hypsDisagreeOnW_iff (idxs : List Nat) (r₁ r₂ : Word) (vs₁ vs₂ : List Word) :
    hypsDisagreeOnW (encodeWordList (idxs.map unaryWord))
      (pairWord r₁ (encodeWordList vs₁)) (pairWord r₂ (encodeWordList vs₂)) = true ↔
      ∃ j ∈ idxs, vs₁.getD j [] ≠ vs₂.getD j [] := by
  unfold hypsDisagreeOnW
  rw [sndWord_pairWord, sndWord_pairWord, anyWordListW_encodeWordList, List.any_eq_true]
  simp only [List.mem_map, fstWord_pairWord, sndWord_pairWord, getElemUnaryW_decodeWordList,
    decodeWordList_encodeWordList, bne_iff_ne]
  constructor
  · rintro ⟨jU, ⟨j, hj, rfl⟩, hne⟩
    rw [unaryWord_length] at hne
    exact ⟨j, hj, hne⟩
  · rintro ⟨j, hj, hne⟩
    exact ⟨unaryWord j, ⟨j, hj, rfl⟩, by simpa using hne⟩

/-- `hypsDisagreeOnW` is computable in `CorePolyTimeFn`. -/
theorem core_hypsDisagreeOnW {idxsFn h1Fn h2Fn : Word → Word}
    (hidxs : CorePolyTimeFn idxsFn) (h1 : CorePolyTimeFn h1Fn) (h2 : CorePolyTimeFn h2Fn) :
    CorePolyTimeFn (fun u => [hypsDisagreeOnW (idxsFn u) (h1Fn u) (h2Fn u)]) := by
  have hp : CorePolyTimeFn (fun q : Word =>
      [getElemUnaryW (fstWord (sndWord q)) (fstWord q) !=
       getElemUnaryW (sndWord (sndWord q)) (fstWord q)]) :=
    (core_notBool (core_eq (core_getElemUnaryW (core_fst_of core_snd) core_fst)
      (core_getElemUnaryW (core_snd_of core_snd) core_fst))).of_eq fun q => by
      simp [bne]
  exact core_anyWordListW hidxs (core_pair (core_snd_of h1) (core_snd_of h2)) hp

/-- Inner greedy update for a single ordered pair `(h₁, h₂)` of hypotheses:
if `fstWord h₁ ≠ fstWord h₂`, `idxsW` has fewer than `|H|` elements, `h₁` and `h₂` do not yet
disagree on `idxsW`, and `rangeW = rangeUnaryW tU` contains a distinguishing index `jU`,
prepend `jU` to `idxsW`. -/
def greedyAddColStepW (h₂ idxsW ctx : Word) : Word :=
  let h₁ := fstWord ctx
  let hCntU := fstWord (sndWord ctx)
  let rangeW := sndWord (sndWord ctx)
  if fstWord h₁ == fstWord h₂ then idxsW
  else if unaryLeW hCntU (countWordListW idxsW) then idxsW
  else if hypsDisagreeOnW idxsW h₁ h₂ then idxsW
  else
    let res := findWordListW (fun jU p =>
      getElemUnaryW (fstWord p) jU != getElemUnaryW (sndWord p) jU)
      rangeW (pairWord (sndWord h₁) (sndWord h₂))
    if (fstWord res).headD false then pairWord (sndWord res) idxsW
    else idxsW

/-- Inner greedy pass over `h₂ ∈ decodeWordList hW` for a fixed hypothesis `h₁`. -/
def compressColsInnerW (h₁ hW tU idxs0 : Word) : Word :=
  (decodeWordList hW).foldl
    (fun idxs' h₂ => greedyAddColStepW h₂ idxs'
      (pairWord h₁ (pairWord (countWordListW hW) (rangeUnaryW tU))))
    idxs0

/-- Full greedy distinguishing-column selector over all ordered pairs `(h₁, h₂) ∈ H × H`:
returns an `encodeWordList` of unary column indices `idxsW` with `|idxs| ≤ |H|` separating all
distinct-root pairs in `H`. -/
def compressColsW (tU hW : Word) : Word :=
  (decodeWordList hW).foldl (fun idxs h₁ => compressColsInnerW h₁ hW tU idxs) []

/-- Helper: every step of `greedyAddColStepW` preserves the list-encoding shape, keeps every index
`< t`, preserves the splitting invariant `|idxs| + 1 ≤ numProjectedClasses H idxs`, and ensures
`h₁, h₂` disagree on the output whenever `h₁, h₂ ∈ H` with `h₁.1 ≠ h₂.1` and `H` is separated. -/
private theorem greedyAddColStepW_spec
    {t : Nat} {H : List (Word × List Word)}
    (hH_len : ∀ h ∈ H, h.2.length = t)
    (hH_sep : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁.1 ≠ h₂.1 → h₁.2 ≠ h₂.2)
    {h₁ h₂ : Word × List Word} (hm₁ : h₁ ∈ H) (hm₂ : h₂ ∈ H)
    {idxs : List Nat}
    (hidxs_lt : ∀ j ∈ idxs, j < t)
    (hsplit : idxs.length + 1 ≤ numProjectedClasses H idxs) :
    ∃ idxs' : List Nat,
      greedyAddColStepW (pairWord h₂.1 (encodeWordList h₂.2))
        (encodeWordList (idxs.map unaryWord))
        (pairWord (pairWord h₁.1 (encodeWordList h₁.2))
          (pairWord (unaryWord H.length) (rangeUnaryW (unaryWord t)))) =
        encodeWordList (idxs'.map unaryWord) ∧
      (∀ j ∈ idxs, j ∈ idxs') ∧
      (∀ j ∈ idxs', j < t) ∧
      idxs'.length + 1 ≤ numProjectedClasses H idxs' ∧
      (h₁.1 ≠ h₂.1 → ∃ j ∈ idxs', h₁.2.getD j [] ≠ h₂.2.getD j []) := by
  have hidxs_lt_H : idxs.length < H.length := splitting_idxs_length_lt hsplit
  dsimp only [greedyAddColStepW]
  simp only [fstWord_pairWord, sndWord_pairWord, countWordListW_eq, decodeWordList_encodeWordList,
    List.length_map, unaryLeW_eq, unaryWord_length]
  by_cases hr : h₁.1 = h₂.1
  · have hbeq : (h₁.1 == h₂.1) = true := beq_iff_eq.mpr hr
    simp only [hbeq, ↓reduceIte]
    exact ⟨idxs, rfl, fun _ h => h, hidxs_lt, hsplit, fun hne => absurd hr hne⟩
  · have hbeq : (h₁.1 == h₂.1) = false := beq_false_of_ne hr
    have hnotle : decide (H.length ≤ idxs.length) = false := decide_eq_false (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnotle]
    by_cases hdis : hypsDisagreeOnW (encodeWordList (idxs.map unaryWord))
        (pairWord h₁.1 (encodeWordList h₁.2)) (pairWord h₂.1 (encodeWordList h₂.2)) = true
    · simp only [hdis, ↓reduceIte]
      have hex := (hypsDisagreeOnW_iff idxs h₁.1 h₂.1 h₁.2 h₂.2).mp hdis
      exact ⟨idxs, rfl, fun _ h => h, hidxs_lt, hsplit, fun _ => hex⟩
    · have hdisf : hypsDisagreeOnW (encodeWordList (idxs.map unaryWord))
          (pairWord h₁.1 (encodeWordList h₁.2)) (pairWord h₂.1 (encodeWordList h₂.2)) = false :=
        Bool.eq_false_iff.mpr hdis
      simp only [hdisf, Bool.false_eq_true, ↓reduceIte, rangeUnaryW_eq, unaryWord_length,
        findWordListW_encodeWordList]
      have hvec_ne : h₁.2 ≠ h₂.2 := hH_sep h₁ hm₁ h₂ hm₂ hr
      have hlen1 : h₁.2.length = t := hH_len h₁ hm₁
      have hlen2 : h₂.2.length = t := hH_len h₂ hm₂
      have hex_j : ∃ j < t, h₁.2.getD j [] ≠ h₂.2.getD j [] := by
        by_contra hall
        apply hvec_ne
        refine List.ext_getElem (hlen1.trans hlen2.symm) fun k hk1 hk2 => ?_
        have hkt : k < t := by omega
        have heq : h₁.2.getD k [] = h₂.2.getD k [] := by
          by_contra hne; exact hall ⟨k, hkt, hne⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
          List.getElem?_eq_getElem hk2] using heq
      set pred : Word → Bool := fun jU =>
        getElemUnaryW (encodeWordList h₁.2) jU != getElemUnaryW (encodeWordList h₂.2) jU
      have hpred_eq : ∀ j : Nat, pred (unaryWord j) = decide (h₁.2.getD j [] ≠ h₂.2.getD j []) := by
        intro j
        rw [Bool.eq_iff_iff]
        simp only [pred, getElemUnaryW_decodeWordList, decodeWordList_encodeWordList,
          unaryWord_length, bne_iff_ne, decide_eq_true_eq]
      have hex_find : ∃ w ∈ (List.range t).map unaryWord, pred w = true := by
        rcases hex_j with ⟨j, hjt, hne⟩
        refine ⟨unaryWord j, List.mem_map.mpr ⟨j, List.mem_range.mpr hjt, rfl⟩, ?_⟩
        rw [hpred_eq j, decide_eq_true_eq]; exact hne
      cases hfind : ((List.range t).map unaryWord).find? pred with
      | none =>
          exfalso
          rcases hex_find with ⟨w, hw, hp⟩
          have hne := List.find?_eq_none.mp hfind w hw
          exact hne hp
      | some jU =>
          have hjU_mem : jU ∈ (List.range t).map unaryWord := List.mem_of_find?_eq_some hfind
          have hjU_pred : pred jU = true := List.find?_some hfind
          rcases List.mem_map.mp hjU_mem with ⟨j, hj_mem, rfl⟩
          have hj_lt : j < t := List.mem_range.mp hj_mem
          have hdiff : h₁.2.getD j [] ≠ h₂.2.getD j [] := by
            rw [hpred_eq j, decide_eq_true_eq] at hjU_pred; exact hjU_pred
          have hagree : projectVec idxs h₁.2 = projectVec idxs h₂.2 := by
            unfold projectVec
            refine List.map_congr_left fun k hk => ?_
            by_contra hne
            exact hdis ((hypsDisagreeOnW_iff idxs h₁.1 h₂.1 h₁.2 h₂.2).mpr ⟨k, hk, hne⟩)
          have hgt := numProjectedClasses_cons_gt hm₁ hm₂ hagree hdiff
          refine ⟨j :: idxs, ?_, fun _ h => List.mem_cons_of_mem j h, ?_, ?_, ?_⟩
          · have hfind' : ((List.range t).map unaryWord).find? (fun jU =>
                getElemUnaryW (encodeWordList h₁.2) jU != getElemUnaryW (encodeWordList h₂.2) jU) =
                some (unaryWord j) := hfind
            simp only [hfind', fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
              List.map_cons, encodeWordList]
          · intro k hk
            rcases List.mem_cons.mp hk with rfl | hk'
            · exact hj_lt
            · exact hidxs_lt k hk'
          · simp only [List.length_cons]; omega
          · intro _; exact ⟨j, List.mem_cons_self, hdiff⟩

/-- Encode a list of `(rootCountWord, frontierVec)` hypotheses as a `Word`. -/
def encodeHypList (H : List (Word × List Word)) : Word :=
  encodeWordList (H.map fun h => pairWord h.1 (encodeWordList h.2))

/-- **Partition-Refinement Column Compression (`compressColsW_spec`):**
Given a nonempty list `H` of root-count hypotheses with pairwise distinct frontier vectors
of uniform width `t`, `compressColsW (unaryWord t) (encodeHypList H)` produces an encoded unary
index list `idxs` with `idxs.length < H.length`, every `j ∈ idxs` satisfying `j < t`, and
separating every pair `(h₁, h₂) ∈ H × H` with `h₁.1 ≠ h₂.1`. -/
theorem compressColsW_spec {t : Nat} {H : List (Word × List Word)}
    (hH_nonempty : H ≠ [])
    (hH_len : ∀ h ∈ H, h.2.length = t)
    (hH_sep : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁.1 ≠ h₂.1 → h₁.2 ≠ h₂.2) :
    ∃ idxs : List Nat,
      compressColsW (unaryWord t) (encodeHypList H) = encodeWordList (idxs.map unaryWord) ∧
      idxs.length < H.length ∧
      (∀ j ∈ idxs, j < t) ∧
      ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁.1 ≠ h₂.1 → projectVec idxs h₁.2 ≠ projectVec idxs h₂.2 := by
  -- Inner fold invariant over any sublist `xs₂` of `H` for fixed `h₁ ∈ H`.
  have hinner : ∀ (h₁ : Word × List Word), h₁ ∈ H →
      ∀ (xs₂ : List (Word × List Word)), (∀ h ∈ xs₂, h ∈ H) →
      ∀ (idxs : List Nat),
        (∀ j ∈ idxs, j < t) →
        idxs.length + 1 ≤ numProjectedClasses H idxs →
        ∃ idxs' : List Nat,
          (xs₂.map fun h => pairWord h.1 (encodeWordList h.2)).foldl
            (fun acc h₂W => greedyAddColStepW h₂W acc
              (pairWord (pairWord h₁.1 (encodeWordList h₁.2))
                (pairWord (unaryWord H.length) (rangeUnaryW (unaryWord t)))))
            (encodeWordList (idxs.map unaryWord)) =
            encodeWordList (idxs'.map unaryWord) ∧
          (∀ j ∈ idxs, j ∈ idxs') ∧
          (∀ j ∈ idxs', j < t) ∧
          idxs'.length + 1 ≤ numProjectedClasses H idxs' ∧
          (∀ h₂ ∈ xs₂, h₁.1 ≠ h₂.1 → ∃ j ∈ idxs', h₁.2.getD j [] ≠ h₂.2.getD j []) := by
    intro h₁ hm₁ xs₂
    induction xs₂ with
    | nil =>
        intro _ idxs hlt hsp
        exact ⟨idxs, rfl, fun _ h => h, hlt, hsp, fun _ h => absurd h List.not_mem_nil⟩
    | cons h₂ rest ih =>
        intro hsub idxs hlt hsp
        have hm₂ : h₂ ∈ H := hsub h₂ List.mem_cons_self
        have hsub' : ∀ h ∈ rest, h ∈ H := fun h hh => hsub h (List.mem_cons_of_mem h₂ hh)
        obtain ⟨idxs1, heq1, hmon1, hlt1, hsp1, hsep1⟩ :=
          greedyAddColStepW_spec hH_len hH_sep hm₁ hm₂ hlt hsp
        obtain ⟨idxs2, heq2, hmon2, hlt2, hsp2, hsep2⟩ := ih hsub' idxs1 hlt1 hsp1
        refine ⟨idxs2, ?_, fun j hj => hmon2 j (hmon1 j hj), hlt2, hsp2, ?_⟩
        · simp only [List.map_cons, List.foldl_cons, heq1, heq2]
        · intro h hm hne
          rcases List.mem_cons.mp hm with rfl | hm'
          · rcases hsep1 hne with ⟨j, hj, hdiff⟩
            exact ⟨j, hmon2 j hj, hdiff⟩
          · exact hsep2 h hm' hne
  -- Outer fold invariant over any sublist `xs₁` of `H`.
  have houter : ∀ (xs₁ : List (Word × List Word)), (∀ h ∈ xs₁, h ∈ H) →
      ∀ (idxs : List Nat),
        (∀ j ∈ idxs, j < t) →
        idxs.length + 1 ≤ numProjectedClasses H idxs →
        ∃ idxs' : List Nat,
          (xs₁.map fun h => pairWord h.1 (encodeWordList h.2)).foldl
            (fun acc h₁W =>
              (H.map fun h => pairWord h.1 (encodeWordList h.2)).foldl
                (fun acc' h₂W => greedyAddColStepW h₂W acc'
                  (pairWord h₁W (pairWord (unaryWord H.length) (rangeUnaryW (unaryWord t)))))
                acc)
            (encodeWordList (idxs.map unaryWord)) =
            encodeWordList (idxs'.map unaryWord) ∧
          (∀ j ∈ idxs, j ∈ idxs') ∧
          (∀ j ∈ idxs', j < t) ∧
          idxs'.length + 1 ≤ numProjectedClasses H idxs' ∧
          (∀ h₁ ∈ xs₁, ∀ h₂ ∈ H, h₁.1 ≠ h₂.1 → ∃ j ∈ idxs', h₁.2.getD j [] ≠ h₂.2.getD j []) := by
    intro xs₁
    induction xs₁ with
    | nil =>
        intro _ idxs hlt hsp
        exact ⟨idxs, rfl, fun _ h => h, hlt, hsp, fun _ h => absurd h List.not_mem_nil⟩
    | cons h₁ rest ih =>
        intro hsub idxs hlt hsp
        have hm₁ : h₁ ∈ H := hsub h₁ List.mem_cons_self
        have hsub' : ∀ h ∈ rest, h ∈ H := fun h hh => hsub h (List.mem_cons_of_mem h₁ hh)
        obtain ⟨idxs1, heq1, hmon1, hlt1, hsp1, hsep1⟩ :=
          hinner h₁ hm₁ H (fun _ h => h) idxs hlt hsp
        obtain ⟨idxs2, heq2, hmon2, hlt2, hsp2, hsep2⟩ := ih hsub' idxs1 hlt1 hsp1
        refine ⟨idxs2, ?_, fun j hj => hmon2 j (hmon1 j hj), hlt2, hsp2, ?_⟩
        · simp only [List.map_cons, List.foldl_cons, heq1, heq2]
        · intro a ha b hb hne
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases hsep1 b hb hne with ⟨j, hj, hdiff⟩
            exact ⟨j, hmon2 j hj, hdiff⟩
          · exact hsep2 a ha' b hb hne
  have hbase : 0 + 1 ≤ numProjectedClasses H [] := by
    cases H with
    | nil => exact absurd rfl hH_nonempty
    | cons h0 rest =>
        unfold numProjectedClasses
        have hmem : projectVec [] h0.2 ∈ ((h0 :: rest).map fun h => projectVec [] h.2).toFinset := by
          rw [List.mem_toFinset, List.mem_map]; exact ⟨h0, List.mem_cons_self, rfl⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
  obtain ⟨idxs, heq, _, hlt, hsp, hsep⟩ := houter H (fun _ h => h) [] (by simp) hbase
  refine ⟨idxs, ?_, splitting_idxs_length_lt hsp, hlt, ?_⟩
  · unfold compressColsW compressColsInnerW encodeHypList
    simp only [countWordListW_eq, decodeWordList_encodeWordList, List.length_map]
    simpa [encodeWordList] using heq
  · intro h₁ hm₁ h₂ hm₂ hne hproj
    rcases hsep h₁ hm₁ h₂ hm₂ hne with ⟨j, hj, hdiff⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hj
    have := congrArg (fun l : List Word => l[idx]?) hproj
    simp only [projectVec, List.getElem?_map, List.getElem?_eq_getElem hidx_lt,
      Option.map_some, Option.some.injEq] at this
    exact hdiff this

/-- `greedyAddColStepW` is computable in `CorePolyTimeFn`. -/
private theorem core_greedyAddColStepW :
    CorePolyTimeFn (fun p =>
      greedyAddColStepW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have h_h2 := core_fst
  have h_idxs := core_fst_of core_snd
  have h_ctx := core_snd_of core_snd
  have h_h1 := core_fst_of h_ctx
  have h_hCnt := core_fst_of (core_snd_of h_ctx)
  have h_range := core_snd_of (core_snd_of h_ctx)
  have h_find_pred : CorePolyTimeFn (fun q : Word =>
      [getElemUnaryW (fstWord (sndWord q)) (fstWord q) !=
       getElemUnaryW (sndWord (sndWord q)) (fstWord q)]) :=
    (core_notBool (core_eq (core_getElemUnaryW (core_fst_of core_snd) core_fst)
      (core_getElemUnaryW (core_snd_of core_snd) core_fst))).of_eq fun q => by simp [bne]
  have h_res := @core_findWordListW
    (fun jU p => getElemUnaryW (fstWord p) jU != getElemUnaryW (sndWord p) jU)
    _ _ h_range (core_pair (core_snd_of h_h1) (core_snd_of h_h2)) h_find_pred
  exact (core_iteBool (core_eq (core_fst_of h_h1) (core_fst_of h_h2)) h_idxs
    (core_iteBool (core_unaryLeW h_hCnt (core_countWordListW h_idxs)) h_idxs
      (core_iteBool (core_hypsDisagreeOnW h_idxs h_h1 h_h2) h_idxs
        (core_iteBool (core_headD_false (core_fst_of h_res))
          (core_pair (core_snd_of h_res) h_idxs) h_idxs)))).of_eq fun p => rfl

/-- Helper length bound for one step of `greedyAddColStepW` when `rangeW = rangeUnaryW tU`. -/
private theorem greedyAddColStepW_length_le (h₂ idxs h₁ hCnt tU : Word) :
    (greedyAddColStepW h₂ idxs (pairWord h₁ (pairWord hCnt (rangeUnaryW tU)))).length ≤
      idxs.length + (2 * tU.length + 1) := by
  dsimp only [greedyAddColStepW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases h1 : (fstWord h₁ == fstWord h₂) = true
  · simp only [h1, ↓reduceIte]; omega
  · have h1f : (fstWord h₁ == fstWord h₂) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : unaryLeW hCnt (countWordListW idxs) = true
    · simp only [h2, ↓reduceIte]; omega
    · have h2f : unaryLeW hCnt (countWordListW idxs) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : hypsDisagreeOnW idxs h₁ h₂ = true
      · simp only [h3, ↓reduceIte]; omega
      · have h3f : hypsDisagreeOnW idxs h₁ h₂ = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte, rangeUnaryW_eq,
          findWordListW_encodeWordList, fstWord_pairWord, sndWord_pairWord]
        cases hf : ((List.range tU.length).map unaryWord).find?
            (fun jU => getElemUnaryW (sndWord h₁) jU != getElemUnaryW (sndWord h₂) jU) with
        | none =>
            simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
            omega
        | some jU =>
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
              pairWord_length]
            have hmem := List.mem_of_find?_eq_some hf
            rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
            have hj_lt : j < tU.length := List.mem_range.mp hj
            simp only [unaryWord_length]
            omega

/-- Helper invariant preservation for `greedyAddColStepW`: preserves `encodeWordList js` with
`|js| ≤ |decodeWordList hW|` and every element length `≤ tU.length`. -/
private theorem greedyAddColStepW_preserves_inv (h₁ h₂ hW tU idxs : Word)
    (hinv : ∃ js : List Word, idxs = encodeWordList js ∧
      js.length ≤ (decodeWordList hW).length ∧
      ∀ w ∈ js, w.length ≤ tU.length) :
    ∃ js' : List Word,
      greedyAddColStepW h₂ idxs (pairWord h₁ (pairWord (countWordListW hW) (rangeUnaryW tU))) =
        encodeWordList js' ∧
      js'.length ≤ (decodeWordList hW).length ∧
      ∀ w ∈ js', w.length ≤ tU.length := by
  rcases hinv with ⟨js, rfl, hjl, hje⟩
  dsimp only [greedyAddColStepW]
  simp only [fstWord_pairWord, sndWord_pairWord, countWordListW_eq, decodeWordList_encodeWordList,
    unaryLeW_eq, unaryWord_length]
  by_cases h1 : (fstWord h₁ == fstWord h₂) = true
  · simp only [h1, ↓reduceIte]; exact ⟨js, rfl, hjl, hje⟩
  · have h1f : (fstWord h₁ == fstWord h₂) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : decide ((decodeWordList hW).length ≤ js.length) = true
    · simp only [h2, ↓reduceIte]; exact ⟨js, rfl, hjl, hje⟩
    · have h2f : decide ((decodeWordList hW).length ≤ js.length) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : hypsDisagreeOnW (encodeWordList js) h₁ h₂ = true
      · simp only [h3, ↓reduceIte]; exact ⟨js, rfl, hjl, hje⟩
      · have h3f : hypsDisagreeOnW (encodeWordList js) h₁ h₂ = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte, rangeUnaryW_eq,
          findWordListW_encodeWordList, fstWord_pairWord, sndWord_pairWord]
        cases hf : ((List.range tU.length).map unaryWord).find?
            (fun jU => getElemUnaryW (sndWord h₁) jU != getElemUnaryW (sndWord h₂) jU) with
        | none =>
            simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
            exact ⟨js, rfl, hjl, hje⟩
        | some jU =>
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte]
            have hmem := List.mem_of_find?_eq_some hf
            rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
            have hj_lt : j < tU.length := List.mem_range.mp hj
            have hlt_cnt : js.length < (decodeWordList hW).length := by
              simp only [decide_eq_true_eq] at h2; omega
            refine ⟨unaryWord j :: js, rfl, by simp; omega, ?_⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · simp; omega
            · exact hje w hw'

/-- `compressColsInnerW` is computable in `CorePolyTimeFn` on packed inputs
`p = pairWord h₁ (pairWord idxs0 (pairWord tU hW))`. -/
private theorem core_compressColsInnerW :
    CorePolyTimeFn (fun p =>
      compressColsInnerW (fstWord p) (sndWord (sndWord (sndWord p)))
        (fstWord (sndWord (sndWord p))) (fstWord (sndWord p))) := by
  have h_step : CorePolyTimeFn (fun q =>
      greedyAddColStepW (fstWord q) (fstWord (sndWord q))
        (pairWord (fstWord (sndWord (sndWord q)))
          (pairWord (countWordListW (sndWord (sndWord (sndWord (sndWord (sndWord q))))))
            (rangeUnaryW (fstWord (sndWord (sndWord (sndWord (sndWord q))))))))) := by
    have q_h2 := core_fst
    have q_idxs := core_fst_of core_snd
    have q_p := core_snd_of core_snd
    have q_h1 := core_fst_of q_p
    have q_th := core_snd_of (core_snd_of q_p)
    have q_tU := core_fst_of q_th
    have q_hW := core_snd_of q_th
    exact (core_comp core_greedyAddColStepW (core_pair q_h2 (core_pair q_idxs
      (core_pair q_h1 (core_pair (core_countWordListW q_hW) (core_rangeUnaryW q_tU)))))).of_eq
      fun q => by simp only [fstWord_pairWord, sndWord_pairWord]
  refine (core_foldWordList_add
    (core_snd_of (core_snd_of core_snd)) (core_fst_of core_snd) h_step 2 1 ?_).of_eq fun p => rfl
  intro p w acc _
  have ht_le : (fstWord (sndWord (sndWord p))).length ≤ p.length :=
    le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
  have hstep_le := greedyAddColStepW_length_le w acc (fstWord p)
    (countWordListW (sndWord (sndWord (sndWord p)))) (fstWord (sndWord (sndWord p)))
  have h2 : 2 * (fstWord (sndWord (sndWord p))).length + 1 ≤ 2 * (p.length + 1) ^ 1 := by
    rw [pow_one]; omega
  omega

/-- `compressColsInnerW` preserves the encoded-index-list invariant. -/
private theorem compressColsInnerW_preserves_inv (h₁ hW tU idxs0 : Word)
    (hinv : ∃ js : List Word, idxs0 = encodeWordList js ∧
      js.length ≤ (decodeWordList hW).length ∧
      ∀ w ∈ js, w.length ≤ tU.length) :
    ∃ js' : List Word,
      compressColsInnerW h₁ hW tU idxs0 = encodeWordList js' ∧
      js'.length ≤ (decodeWordList hW).length ∧
      ∀ w ∈ js', w.length ≤ tU.length := by
  unfold compressColsInnerW
  suffices h : ∀ (ws : List Word) (a0 : Word),
      (∃ js : List Word, a0 = encodeWordList js ∧
        js.length ≤ (decodeWordList hW).length ∧
        ∀ w ∈ js, w.length ≤ tU.length) →
      ∃ js' : List Word,
        ws.foldl (fun idxs' h₂ => greedyAddColStepW h₂ idxs'
          (pairWord h₁ (pairWord (countWordListW hW) (rangeUnaryW tU)))) a0 =
          encodeWordList js' ∧
        js'.length ≤ (decodeWordList hW).length ∧
        ∀ w ∈ js', w.length ≤ tU.length from h (decodeWordList hW) idxs0 hinv
  intro ws; induction ws with
  | nil => intro a0 h0; exact h0
  | cons w ws ih =>
      intro a0 h0
      rw [List.foldl_cons]
      exact ih _ (greedyAddColStepW_preserves_inv h₁ w hW tU a0 h0)

/-- `compressColsW` is computable in `CorePolyTimeFn`. -/
theorem core_compressColsW {tFn hFn : Word → Word}
    (ht : CorePolyTimeFn tFn) (hh : CorePolyTimeFn hFn) :
    CorePolyTimeFn (fun u => compressColsW (tFn u) (hFn u)) := by
  rcases ht with ⟨wt⟩
  rcases hh with ⟨wh⟩
  let D_in := wh.deg + wt.deg
  let C_in := 2 * wh.coeff * wt.coeff + wh.coeff + 1
  have h_idxs_bd : ∀ (u idxs : Word),
      (∃ js : List Word, idxs = encodeWordList js ∧
        js.length ≤ (decodeWordList (hFn u)).length ∧
        ∀ w ∈ js, w.length ≤ (tFn u).length) →
      idxs.length ≤ C_in * (u.length + 1) ^ D_in := by
    rintro u idxs ⟨js, rfl, hjl, hje⟩
    have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have h1_t : 1 ≤ (u.length + 1) ^ wt.deg := Nat.pow_pos hn1
    have hlen1 := encodeWordList_length_le_of_bound (decodeWordList (hFn u)).length (tFn u).length
      js hjl hje
    have hlen2 : (decodeWordList (hFn u)).length ≤ wh.coeff * (u.length + 1) ^ wh.deg :=
      le_trans (length_decodeWordList_le _) (wh.len_le u)
    have hlen3 : 2 * (tFn u).length + 1 ≤ (2 * wt.coeff + 1) * (u.length + 1) ^ wt.deg := by
      have := Nat.mul_le_mul_left 2 (wt.len_le u)
      linarith
    calc (encodeWordList js).length
        ≤ (decodeWordList (hFn u)).length * (2 * (tFn u).length + 1) := hlen1
      _ ≤ (wh.coeff * (u.length + 1) ^ wh.deg) * ((2 * wt.coeff + 1) * (u.length + 1) ^ wt.deg) :=
        Nat.mul_le_mul hlen2 hlen3
      _ ≤ C_in * (u.length + 1) ^ D_in := by
        have hpow : (u.length + 1) ^ wh.deg * (u.length + 1) ^ wt.deg = (u.length + 1) ^ D_in :=
          (Nat.pow_add _ _ _).symm
        have heq : (wh.coeff * (u.length + 1) ^ wh.deg) * ((2 * wt.coeff + 1) * (u.length + 1) ^ wt.deg) =
            (2 * wh.coeff * wt.coeff + wh.coeff) * (u.length + 1) ^ D_in := by
          rw [← hpow]; ring
        rw [heq]
        exact Nat.mul_le_mul_right _ (by dsimp only [C_in]; omega)
  have h_outer_step : CorePolyTimeFn (fun q =>
      compressColsInnerW (fstWord q) (hFn (sndWord (sndWord q)))
        (tFn (sndWord (sndWord q))) (fstWord (sndWord q))) :=
    (core_comp core_compressColsInnerW (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_pair (core_comp ⟨wt⟩ (core_snd_of core_snd))
        (core_comp ⟨wh⟩ (core_snd_of core_snd)))))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_foldWordList ⟨wh⟩ (core_const []) h_outer_step
    (fun u _ acc => ∃ js : List Word, acc = encodeWordList js ∧
      js.length ≤ (decodeWordList (hFn u)).length ∧
      ∀ w ∈ js, w.length ≤ (tFn u).length)
    C_in D_in
    (fun u => ⟨[], rfl, by simp, by simp⟩)
    (fun u rem acc _ _ hinv =>
      ⟨h_idxs_bd u acc hinv,
        compressColsInnerW_preserves_inv (fstWord rem) (hFn u) (tFn u) acc hinv⟩)
    (fun u _ acc _ _ hinv => h_idxs_bd u acc hinv)).of_eq fun u => rfl

/-! ### Generic Bounded-Frontier Downward Self-Reduction Engine -/

/-- Uniqueness of fixed-width LSB binary representation: any `w : Word` of length `b` equals
`natToWordLsb b (wordToNat w)`. -/
theorem eq_natToWordLsb_of_length (w : Word) :
    w = natToWordLsb w.length (wordToNat w) := by
  induction w with
  | nil => rfl
  | cons bit ws ih =>
      simp only [List.length_cons, natToWordLsb]
      have hwn : wordToNat (bit :: ws) = (if bit then 1 else 0) + 2 * wordToNat ws := rfl
      cases bit with
      | false =>
          have hmod : (0 + 2 * wordToNat ws) % 2 = 0 := by omega
          have hdiv : (0 + 2 * wordToNat ws) / 2 = wordToNat ws := by omega
          simp only [hwn, Bool.false_eq_true, ↓reduceIte, hmod, hdiv]
          exact congrArg (false :: ·) ih
      | true =>
          have hmod : (1 + 2 * wordToNat ws) % 2 = 1 := by omega
          have hdiv : (1 + 2 * wordToNat ws) / 2 = wordToNat ws := by omega
          simp only [hwn, ↓reduceIte, hmod, hdiv]
          exact congrArg (true :: ·) ih

/-- Appending `false` padding to an LSB-first word preserves its natural number value. -/
private theorem wordToNat_append_replicate_false (u : Word) (k : Nat) :
    wordToNat (u ++ List.replicate k false) = wordToNat u := by
  induction u with
  | nil =>
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [List.nil_append] at ih ⊢
          simp [List.replicate_succ, wordToNat, ih]
  | cons b bs ih =>
      simp [List.cons_append, wordToNat, ih]

/-- `padLsbW bU w` equals `natToWordLsb bU.length (wordToNat w % 2 ^ bU.length)`. -/
theorem padLsbW_eq_natToWordLsb (bU w : Word) :
    padLsbW bU w = natToWordLsb bU.length (wordToNat w % 2 ^ bU.length) := by
  have htake : ∀ (n : Nat) (bs : Word), wordToNat (bs.take n) = wordToNat bs % 2 ^ n := by
    intro n; induction n with
    | zero => intro _; simp [wordToNat, Nat.mod_one]
    | succ k ih =>
        intro bs; cases bs with
        | nil => simp [wordToNat]
        | cons bit bs =>
            simp only [List.take_succ_cons, wordToNat, ih bs, Nat.pow_succ]
            have hmod : ∀ b : Nat, b ≤ 1 →
                b + 2 * (wordToNat bs % 2 ^ k) = (b + 2 * wordToNat bs) % (2 ^ k * 2) := by
              intro b hb
              have hdiv := Nat.div_add_mod (wordToNat bs) (2 ^ k)
              have hlt : b + 2 * (wordToNat bs % 2 ^ k) < 2 ^ k * 2 := by
                have := Nat.mod_lt (wordToNat bs) (Nat.pow_pos (by decide : 0 < 2) (n := k))
                omega
              have heq : b + 2 * wordToNat bs =
                  (b + 2 * (wordToNat bs % 2 ^ k)) + (2 ^ k * 2) * (wordToNat bs / 2 ^ k) := by
                linarith
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
            cases bit with
            | false => simpa using hmod 0 (by decide)
            | true => simpa using hmod 1 (by decide)
  have hwn : wordToNat (padLsbW bU w) = wordToNat w % 2 ^ bU.length := by
    have happ : (w ++ List.replicate bU.length false).take bU.length =
        w.take bU.length ++ List.replicate (bU.length - w.length) false := by
      rw [List.take_append, List.take_replicate, Nat.min_eq_left (Nat.sub_le _ _)]
    simp only [padLsbW, takeUnaryW_eq, happ, wordToNat_append_replicate_false, htake]
  have hlen : (padLsbW bU w).length = bU.length := padLsbW_length bU w
  have heq := eq_natToWordLsb_of_length (padLsbW bU w)
  rw [hlen, hwn] at heq
  exact heq

/-- `sliceBlocksW bU rU vW` is always an `encodeWordList` of `rU.length` words of length `bU.length`. -/
theorem sliceBlocksW_eq_encodeWordList (bU rU vW : Word) :
    sliceBlocksW bU rU vW =
      encodeWordList ((List.range rU.length).map fun i => padLsbW bU (vW.drop (i * bU.length))) := by
  have h1 := decodeWordList_sliceBlocksW bU rU vW
  unfold sliceBlocksW at h1 ⊢
  rw [revWordListW_eq] at h1 ⊢
  rw [decodeWordList_encodeWordList] at h1
  rw [h1]

/-- Exact bit-slice recovery of a radix-packed vector of `r` counts strictly below `2 ^ b`. -/
theorem sliceBlocksW_radixPack {b r : Nat} {cs : List Nat} {vW : Word}
    (hlen : cs.length = r) (hlt : ∀ c ∈ cs, c < 2 ^ b)
    (hv : wordToNat vW = radixPack (2 ^ b) cs) :
    sliceBlocksW (unaryWord b) (unaryWord r) vW =
      encodeWordList (cs.map (natToWordLsb b)) := by
  subst hlen
  rw [sliceBlocksW_eq_encodeWordList]
  congr 1
  have hslice := ch89_radix_pow2_slice_eq (unaryWord b) (unaryWord cs.length) vW
  simp only [unaryWord_length, decodeWordList_sliceBlocksW] at hslice
  rw [hv, ch89_radix_unique_decode (Nat.pow_pos (by decide : 0 < 2)) hlt] at hslice
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi_cs : i < cs.length := by simp at hi1; exact hi1
  have hwn_i : wordToNat (padLsbW (unaryWord b) (vW.drop (i * b))) = cs[i] := by
    have hget := congrArg (fun l : List Nat => l[i]?) hslice
    have hi_map : i < ((List.range cs.length).map fun k => padLsbW (unaryWord b) (vW.drop (k * b))).length := by
      simp [hi_cs]
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hi_cs,
      Option.map_some, Option.map_some, List.getElem?_eq_getElem hi_cs] at hget
    exact Option.some.inj hget
  have hblen : (padLsbW (unaryWord b) (vW.drop (i * b))).length = b := by
    simp [padLsbW_length]
  simp only [List.getElem_map, List.getElem_range]
  have heq := eq_natToWordLsb_of_length (padLsbW (unaryWord b) (vW.drop (i * b)))
  rw [hblen, hwn_i] at heq
  simpa [unaryWord_length] using heq

/-- Unconditional bit-length bound for `sliceBlocksW bU rU vW`. -/
theorem sliceBlocksW_length_le (bU rU vW : Word) :
    (sliceBlocksW bU rU vW).length ≤ rU.length * (2 * bU.length + 1) := by
  rw [sliceBlocksW_eq_encodeWordList]
  refine encodeWordList_length_le_of_bound rU.length bU.length _ (by simp) ?_
  intro w hw
  rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
  exact Nat.le_of_eq (padLsbW_length bU _)

/-- Single-candidate consistency matcher for one round of Cai–Hemachandra downward self-reduction:
given a packed candidate `cand` and context `ctx = pairWord m1U (pairWord uCompCntU (pairWord uNextCntU hCompW))`,
unpacks `vsW = sliceBlocksW m1U uNextCntU cand`, sums adjacent pairs via `pairSumListW`, and checks
whether `sumsW` matches some surviving compressed hypothesis `h ∈ hCompW`. If found, emits
`pairWord [true] (pairWord (fstWord h) vsW)`; otherwise `pairWord [false] []`. -/
def ch89MatchCandW (cand ctx : Word) : Word :=
  let m1U := fstWord ctx
  let uCompCntU := fstWord (sndWord ctx)
  let uNextCntU := fstWord (sndWord (sndWord ctx))
  let hCompW := sndWord (sndWord (sndWord ctx))
  let vsW := sliceBlocksW m1U uNextCntU cand
  let sumsW := pairSumListW uCompCntU vsW
  let found := findWordListW (fun h target => sndWord h == target) hCompW sumsW
  if (fstWord found).headD false then
    pairWord [true] (pairWord (fstWord (sndWord found)) vsW)
  else
    pairWord [false] []

/-- `ch89MatchCandW` is computable in `CorePolyTimeFn`. -/
private theorem core_ch89MatchCandW :
    CorePolyTimeFn (fun p => ch89MatchCandW (fstWord p) (sndWord p)) := by
  have hcand := core_fst
  have hctx := core_snd
  have hm1 := core_fst_of hctx
  have huc := core_fst_of (core_snd_of hctx)
  have hun := core_fst_of (core_snd_of (core_snd_of hctx))
  have hhc := core_snd_of (core_snd_of (core_snd_of hctx))
  have hvs := core_sliceBlocksW hm1 hun hcand
  have hsums := core_pairSumListW huc hvs
  have hpred : CorePolyTimeFn (fun q => [sndWord (fstWord q) == sndWord q]) :=
    core_eq (core_snd_of core_fst) core_snd
  have hfound := @core_findWordListW (fun h target => sndWord h == target) _ _ hhc hsums hpred
  exact (core_iteBool (core_headD_false (core_fst_of hfound))
    (core_pair (core_const [true]) (core_pair (core_fst_of (core_snd_of hfound)) hvs))
    (core_const (pairWord [false] []))).of_eq fun p => rfl

/-- Unconditional bit-length bound for `ch89MatchCandW cand ctx`. -/
private theorem ch89MatchCandW_length_le (cand ctx : Word) :
    (ch89MatchCandW cand ctx).length ≤
      2 * (sndWord (sndWord (sndWord ctx))).length +
        (fstWord (sndWord (sndWord ctx))).length * (2 * (fstWord ctx).length + 1) + 4 := by
  dsimp only [ch89MatchCandW]
  set m1U := fstWord ctx
  set uCompCntU := fstWord (sndWord ctx)
  set uNextCntU := fstWord (sndWord (sndWord ctx))
  set hCompW := sndWord (sndWord (sndWord ctx))
  set vsW := sliceBlocksW m1U uNextCntU cand
  set sumsW := pairSumListW uCompCntU vsW
  have hvs_le : vsW.length ≤ uNextCntU.length * (2 * m1U.length + 1) :=
    sliceBlocksW_length_le m1U uNextCntU cand
  have hfind_le : (fstWord (sndWord (findWordListW (fun h target => sndWord h == target)
      hCompW sumsW))).length ≤ hCompW.length := by
    have h1 := findWordListW_encodeWordList (fun h target => sndWord h == target) sumsW
      (decodeWordList hCompW)
    have hdec : encodeWordList (decodeWordList hCompW) = hCompW ∨ True := Or.inr trivial
    -- Prove directly by inspecting `findWordListW`:
    have aux : ∀ (ws : List Word) (target : Word),
        (fstWord (sndWord (findWordListW (fun h t => sndWord h == t)
          (encodeWordList ws) target))).length ≤ (encodeWordList ws).length := by
      intro ws target
      rw [findWordListW_encodeWordList]
      cases hf : ws.find? (fun h => sndWord h == target) with
      | none =>
          simp only [sndWord_pairWord]
          exact le_trans (fstWord_length_le []) (Nat.zero_le _)
      | some w =>
          have hmem := List.mem_of_find?_eq_some hf
          have hw_le : w.length ≤ (encodeWordList ws).length := by
            clear hf
            induction ws with
            | nil => cases hmem
            | cons a as ih =>
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · simp [encodeWordList, pairWord_length]; omega
                · have := ih hmem'
                  simp only [encodeWordList, pairWord_length]; omega
          simp only [sndWord_pairWord]
          exact le_trans (fstWord_length_le w) hw_le
    -- `findWordListW p xs ctx` only reads `decodeWordList xs`:
    have hfold : findWordListW (fun h target => sndWord h == target) hCompW sumsW =
        findWordListW (fun h target => sndWord h == target)
          (encodeWordList (decodeWordList hCompW)) sumsW := by
      unfold findWordListW
      rw [decodeWordList_encodeWordList]
    rw [hfold]
    exact le_trans (aux (decodeWordList hCompW) sumsW)
      (PNP.OgiwaraWatanabePeqNPTheorem.encodeWordList_decodeWordList_length_le hCompW)
  split_ifs
  · rw [pairWord_length, pairWord_length]
    simp only [List.length_singleton]
    omega
  · rw [pairWord_length]; simp

/-- Builds the surviving hypothesis list for the next round from the clamped raw candidates
`rawCandsW`, width `m1U`, compressed/expanded prefix counts `uCompCntU`, `uNextCntU`, and
compressed hypotheses `hCompW`. -/
def ch89BuildNextHypsW (rawCandsW m1U uCompCntU uNextCntU hCompW : Word) : Word :=
  let ctx := pairWord m1U (pairWord uCompCntU (pairWord uNextCntU hCompW))
  let matched := mapWordListW ch89MatchCandW rawCandsW ctx
  let kept := filterWordListW (fun z _ => (fstWord z).headD false) matched []
  mapWordListW (fun z _ => sndWord z) kept []

/-- `ch89BuildNextHypsW` is computable in `CorePolyTimeFn`. -/
private theorem core_ch89BuildNextHypsW {rFn m1Fn ucFn unFn hcFn : Word → Word}
    (hr : CorePolyTimeFn rFn) (hm1 : CorePolyTimeFn m1Fn)
    (huc : CorePolyTimeFn ucFn) (hun : CorePolyTimeFn unFn) (hhc : CorePolyTimeFn hcFn) :
    CorePolyTimeFn (fun u => ch89BuildNextHypsW (rFn u) (m1Fn u) (ucFn u) (unFn u) (hcFn u)) := by
  have hctxFn := core_pair hm1 (core_pair huc (core_pair hun hhc))
  rcases hctxFn with ⟨wctx⟩
  have hmatched : CorePolyTimeFn (fun u => mapWordListW ch89MatchCandW (rFn u)
      (pairWord (m1Fn u) (pairWord (ucFn u) (pairWord (unFn u) (hcFn u))))) := by
    refine core_mapWordListW hr ⟨wctx⟩ core_ch89MatchCandW
      (2 * wctx.coeff * wctx.coeff + 3 * wctx.coeff + 4) (2 * wctx.deg) ?_
    intro u cand _
    set ctx := pairWord (m1Fn u) (pairWord (ucFn u) (pairWord (unFn u) (hcFn u)))
    have hctx_le : ctx.length ≤ wctx.coeff * (u.length + 1) ^ wctx.deg := wctx.len_le u
    have hm1_le : (fstWord ctx).length ≤ ctx.length := fstWord_length_le _
    have hun_le : (fstWord (sndWord (sndWord ctx))).length ≤ ctx.length :=
      le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
    have hhc_le : (sndWord (sndWord (sndWord ctx))).length ≤ ctx.length :=
      le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
    have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have h1d : 1 ≤ (u.length + 1) ^ wctx.deg := Nat.pow_pos hn1
    have h12d : 1 ≤ (u.length + 1) ^ (2 * wctx.deg) := Nat.pow_pos hn1
    have hdd : (u.length + 1) ^ wctx.deg ≤ (u.length + 1) ^ (2 * wctx.deg) :=
      Nat.pow_le_pow_right hn1 (by omega)
    have hsq : ctx.length * ctx.length ≤ wctx.coeff * wctx.coeff * (u.length + 1) ^ (2 * wctx.deg) := by
      calc ctx.length * ctx.length
          ≤ (wctx.coeff * (u.length + 1) ^ wctx.deg) * (wctx.coeff * (u.length + 1) ^ wctx.deg) :=
            Nat.mul_le_mul hctx_le hctx_le
        _ = wctx.coeff * wctx.coeff * ((u.length + 1) ^ wctx.deg * (u.length + 1) ^ wctx.deg) := by ring
        _ = wctx.coeff * wctx.coeff * (u.length + 1) ^ (2 * wctx.deg) := by
            rw [← Nat.pow_add, show wctx.deg + wctx.deg = 2 * wctx.deg by omega]
    have hprod : (fstWord (sndWord (sndWord ctx))).length * (2 * (fstWord ctx).length + 1) ≤
        2 * (ctx.length * ctx.length) + ctx.length := by
      have h1 : (fstWord (sndWord (sndWord ctx))).length * (2 * (fstWord ctx).length + 1) ≤
          ctx.length * (2 * ctx.length + 1) :=
        Nat.mul_le_mul hun_le (by omega)
      calc (fstWord (sndWord (sndWord ctx))).length * (2 * (fstWord ctx).length + 1)
          ≤ ctx.length * (2 * ctx.length + 1) := h1
        _ = 2 * (ctx.length * ctx.length) + ctx.length := by ring
    have hstep := ch89MatchCandW_length_le cand ctx
    have hlin : ctx.length ≤ wctx.coeff * (u.length + 1) ^ (2 * wctx.deg) :=
      le_trans hctx_le (Nat.mul_le_mul_left _ hdd)
    calc (ch89MatchCandW cand ctx).length
        ≤ 2 * (sndWord (sndWord (sndWord ctx))).length +
            (fstWord (sndWord (sndWord ctx))).length * (2 * (fstWord ctx).length + 1) + 4 := hstep
      _ ≤ 2 * ctx.length + (2 * (ctx.length * ctx.length) + ctx.length) + 4 := by omega
      _ ≤ 2 * (wctx.coeff * wctx.coeff * (u.length + 1) ^ (2 * wctx.deg)) +
            3 * (wctx.coeff * (u.length + 1) ^ (2 * wctx.deg)) +
            4 * (u.length + 1) ^ (2 * wctx.deg) := by omega
      _ = (2 * wctx.coeff * wctx.coeff + 3 * wctx.coeff + 4) * (u.length + 1) ^ (2 * wctx.deg) := by ring
  have hkept : CorePolyTimeFn (fun u =>
      filterWordListW (fun z _ => (fstWord z).headD false)
        (mapWordListW ch89MatchCandW (rFn u)
          (pairWord (m1Fn u) (pairWord (ucFn u) (pairWord (unFn u) (hcFn u))))) []) :=
    core_filterWordListW hmatched (core_const []) (core_headD_false (core_fst_of core_fst))
  rcases hkept with ⟨wkept⟩
  exact core_mapWordListW (f := fun z _ => sndWord z) ⟨wkept⟩ (core_const [])
    (core_snd_of core_fst) wkept.coeff wkept.deg
    (fun u w hw => le_trans (sndWord_length_le w) (le_trans hw (wkept.len_le u)))

/-- Exact list-level specification of `ch89BuildNextHypsW` on encoded inputs. -/
private theorem ch89BuildNextHypsW_spec
    {m uCompLen : Nat} {rawCands : List Word} {H' : List (Word × List Word)} :
    ∃ H_next : List (Word × List Word),
      ch89BuildNextHypsW (encodeWordList rawCands) (unaryWord (m + 1))
        (unaryWord uCompLen) (unaryWord (2 * uCompLen)) (encodeHypList H') =
        encodeHypList H_next ∧
      H_next.length ≤ rawCands.length ∧
      (∀ h ∈ H_next,
        ∃ cand ∈ rawCands, ∃ h' ∈ H',
          h.1 = h'.1 ∧
          encodeWordList h.2 = sliceBlocksW (unaryWord (m + 1)) (unaryWord (2 * uCompLen)) cand ∧
          h.2.length = 2 * uCompLen ∧
          (∀ v ∈ h.2, v.length = m + 1) ∧
          pairSumFixedWords h.2 = h'.2) ∧
      (∀ (trueRootW : Word) (truePrevVs trueVs : List Word) (cand : Word),
        cand ∈ rawCands →
        (trueRootW, truePrevVs) ∈ H' →
        (∀ h₁ ∈ H', ∀ h₂ ∈ H', h₁.1 ≠ h₂.1 → h₁.2 ≠ h₂.2) →
        sliceBlocksW (unaryWord (m + 1)) (unaryWord (2 * uCompLen)) cand = encodeWordList trueVs →
        trueVs.length = 2 * uCompLen →
        (∀ v ∈ trueVs, v.length = m + 1) →
        pairSumFixedWords trueVs = truePrevVs →
        (trueRootW, trueVs) ∈ H_next) := by
  set m1U := unaryWord (m + 1)
  set ucU := unaryWord uCompLen
  set unU := unaryWord (2 * uCompLen)
  set hCompW := encodeHypList H'
  set ctx := pairWord m1U (pairWord ucU (pairWord unU hCompW))
  let findMatch : Word → Option (Word × List Word) := fun cand =>
    let vs := decodeWordList (sliceBlocksW m1U unU cand)
    H'.find? (fun h' => encodeWordList h'.2 == pairSumListW ucU (encodeWordList vs))
  let H_next : List (Word × List Word) :=
    rawCands.filterMap fun cand =>
      (findMatch cand).map fun h' =>
        (h'.1, decodeWordList (sliceBlocksW m1U unU cand))
  have hmatch_eq : ∀ cand : Word,
      ch89MatchCandW cand ctx =
        match findMatch cand with
        | none => pairWord [false] []
        | some h' => pairWord [true] (pairWord h'.1 (sliceBlocksW m1U unU cand)) := by
    intro cand
    dsimp only [ch89MatchCandW, ctx, findMatch, hCompW, encodeHypList]
    simp only [fstWord_pairWord, sndWord_pairWord, findWordListW_encodeWordList]
    have hvs_enc : encodeWordList (decodeWordList (sliceBlocksW m1U unU cand)) =
        sliceBlocksW m1U unU cand := by
      rw [sliceBlocksW_eq_encodeWordList, decodeWordList_encodeWordList]
    rw [hvs_enc]
    have hfind_map : (H'.map fun h => pairWord h.1 (encodeWordList h.2)).find?
        (fun h => sndWord h == pairSumListW ucU (sliceBlocksW m1U unU cand)) =
        (H'.find? (fun h' => encodeWordList h'.2 == pairSumListW ucU (sliceBlocksW m1U unU cand))).map
          (fun h => pairWord h.1 (encodeWordList h.2)) := by
      induction H' with
      | nil => rfl
      | cons a as ih =>
          simp only [List.map_cons, List.find?_cons, sndWord_pairWord]
          cases (encodeWordList a.2 == pairSumListW ucU (sliceBlocksW m1U unU cand)) <;> simp [ih]
    rw [hfind_map]
    cases H'.find? (fun h' => encodeWordList h'.2 == pairSumListW ucU (sliceBlocksW m1U unU cand)) with
    | none => simp
    | some h' => simp
  have henc_next :
      ch89BuildNextHypsW (encodeWordList rawCands) m1U ucU unU hCompW = encodeHypList H_next := by
    dsimp only [ch89BuildNextHypsW, encodeHypList]
    rw [mapWordListW_encodeWordList, filterWordListW_encodeWordList, mapWordListW_encodeWordList]
    congr 1
    induction rawCands with
    | nil => rfl
    | cons c cs ih =>
        simp only [List.map_cons, List.filter_cons, List.filterMap_cons, H_next] at ih ⊢
        rw [hmatch_eq c]
        cases hfm : findMatch c with
        | none =>
            simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
              Option.map_none]
            exact ih
        | some h' =>
            simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
              List.map_cons, Option.map_some]
            have hvs_enc : encodeWordList (decodeWordList (sliceBlocksW m1U unU c)) =
                sliceBlocksW m1U unU c := by
              rw [sliceBlocksW_eq_encodeWordList, decodeWordList_encodeWordList]
            rw [hvs_enc]
            exact congrArg (pairWord h'.1 (sliceBlocksW m1U unU c) :: ·) ih
  refine ⟨H_next, henc_next, List.length_filterMap_le _ _, ?_, ?_⟩
  · intro h hh
    rcases List.mem_filterMap.mp hh with ⟨cand, hcand_mem, hsome⟩
    cases hfm : findMatch cand with
    | none => rw [hfm] at hsome; simp at hsome
    | some h' =>
        rw [hfm] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        have h'mem : h' ∈ H' := List.mem_of_find?_eq_some hfm
        have h'pred : (encodeWordList h'.2 ==
            pairSumListW ucU (encodeWordList (decodeWordList (sliceBlocksW m1U unU cand)))) = true :=
          List.find?_some (p := fun (h' : Word × List Word) => encodeWordList h'.2 ==
            pairSumListW ucU (encodeWordList (decodeWordList (sliceBlocksW m1U unU cand)))) hfm
        set vs := decodeWordList (sliceBlocksW m1U unU cand)
        have hvs_enc : encodeWordList vs = sliceBlocksW m1U unU cand := by
          simp only [vs]; rw [sliceBlocksW_eq_encodeWordList, decodeWordList_encodeWordList]
        have hvs_len : vs.length = 2 * uCompLen := by
          simp only [vs, decodeWordList_sliceBlocksW, List.length_map, List.length_range,
            unU, unaryWord_length]
        have hvs_wlen : ∀ v ∈ vs, v.length = m + 1 := by
          intro v hv
          simp only [vs, decodeWordList_sliceBlocksW, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨i, _, rfl⟩
          simp [m1U, padLsbW_length]
        have hps_eq : pairSumListW ucU (encodeWordList vs) =
            encodeWordList (pairSumFixedWords vs) :=
          pairSumListW_encodeWordList (by simpa [ucU] using hvs_len)
        rw [hps_eq, beq_iff_eq] at h'pred
        have hps_val : pairSumFixedWords vs = h'.2 := by
          have := congrArg decodeWordList h'pred.symm
          simpa [decodeWordList_encodeWordList] using this
        exact ⟨cand, hcand_mem, h', h'mem, rfl, hvs_enc, hvs_len, hvs_wlen, hps_val⟩
  · intro trueRootW truePrevVs trueVs cand hcand_mem htrue_mem hsep hslice hlen _ hps
    have hvs_dec : decodeWordList (sliceBlocksW m1U unU cand) = trueVs := by
      rw [hslice, decodeWordList_encodeWordList]
    have hps_w : pairSumListW ucU (encodeWordList trueVs) = encodeWordList truePrevVs := by
      rw [pairSumListW_encodeWordList (by simpa [ucU] using hlen), hps]
    cases hfm : findMatch cand with
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfm (trueRootW, truePrevVs) htrue_mem
        simp only [hvs_dec, hps_w, beq_self_eq_true, not_true_eq_false] at hnone
    | some h' =>
        have h'mem : h' ∈ H' := List.mem_of_find?_eq_some hfm
        have h'pred := List.find?_some hfm
        simp only [hvs_dec, hps_w, beq_iff_eq] at h'pred
        have h'vec : h'.2 = truePrevVs := by
          have := congrArg decodeWordList h'pred
          simpa [decodeWordList_encodeWordList] using this
        have h'root : h'.1 = trueRootW := by
          by_contra hne
          exact hsep h' h'mem (trueRootW, truePrevVs) htrue_mem hne h'vec
        rw [List.mem_filterMap]
        refine ⟨cand, hcand_mem, ?_⟩
        rw [hfm, Option.map_some, hvs_dec, h'root]

/-- One round of the generic Cai–Hemachandra downward self-reduction engine.
State `st = pairWord remU (pairWord usW hW)`; context `ctx = pairWord x (pairWord mU sBoundU)`. -/
def ch89RoundStepW (eW : Word → Word) (packQ : Word → Word → Word) (st ctx : Word) : Word :=
  let remU := fstWord st
  let usW := fstWord (sndWord st)
  let hW := sndWord (sndWord st)
  let x := fstWord ctx
  let mU := fstWord (sndWord ctx)
  let sBoundU := sndWord (sndWord ctx)
  if remU.isEmpty then st
  else
    let idxsW := compressColsW (countWordListW usW) hW
    let usCompW := selectByIdxsW idxsW usW
    let hCompW := mapWordListW (fun h idxs => pairWord (fstWord h) (selectByIdxsW idxs (sndWord h)))
      hW idxsW
    let usNextW := expandPrefixesW usCompW
    let pkt := packQ (pairWord x mU) usNextW
    let rawCandsW := takeWordListW sBoundU (eW pkt)
    let hNextW := ch89BuildNextHypsW rawCandsW (true :: mU) (countWordListW usCompW)
      (countWordListW usNextW) hCompW
    pairWord remU.tail (pairWord usNextW hNextW)

/-- Initial depth-0 state for `ch89GenericSolverW`: queries `eW` on the singleton empty prefix `[[]]`,
clamps to `sBoundU` candidates, and initializes `H_0 = [(rW, [rW])]` with `(m + 1)`-bit root tags. -/
def ch89InitStateW (eW : Word → Word) (packQ : Word → Word → Word) (x mU sBoundU : Word) : Word :=
  let us0W := encodeWordList [[]]
  let pkt0 := packQ (pairWord x mU) us0W
  let raw0W := takeWordListW sBoundU (eW pkt0)
  let h0W := mapWordListW
    (fun cand m1U =>
      let rW := padLsbW m1U cand
      pairWord rW (encodeWordList [rW]))
    raw0W (true :: mU)
  pairWord mU (pairWord us0W h0W)

/-- Generic polynomial-time bounded-frontier downward self-reduction solver parameterized by an
enumerator `eW`, query packer `packQ`, leaf evaluator `evalLeaf`, depth `mFn`, and cap `sFn`. -/
def ch89GenericSolverW (eW : Word → Word) (packQ : Word → Word → Word)
    (evalLeaf : Word → Word → Bool) (mFn sFn : Word → Word) (x : Word) : Word :=
  let mU := mFn x
  let sBoundU := sFn x
  let ctx := pairWord x (pairWord mU sBoundU)
  let init := ch89InitStateW eW packQ x mU sBoundU
  let fin := Nat.repeat (fun st => ch89RoundStepW eW packQ st ctx) mU.length init
  let usFinalW := fstWord (sndWord fin)
  let hFinalW := sndWord (sndWord fin)
  let leafVecW := mapWordListW
    (fun u ctxL =>
      let xL := fstWord ctxL
      let m1L := sndWord ctxL
      if evalLeaf xL u then padLsbW m1L [true] else padLsbW m1L [])
    usFinalW (pairWord x (true :: mU))
  let found := findWordListW (fun h target => sndWord h == target) hFinalW leafVecW
  fstWord (sndWord found)

/-- `ch89RoundStepW` is computable in `CorePolyTimeFn`. -/
private theorem core_ch89RoundStepW {eW : Word → Word} {packQ : Word → Word → Word}
    (heW : CorePolyTimeFn eW)
    (hpackQ : CorePolyTimeFn (fun p => packQ (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun p => ch89RoundStepW eW packQ (fstWord p) (sndWord p)) := by
  have hst := core_fst
  have hctx := core_snd
  have hrem := core_fst_of hst
  have hus := core_fst_of (core_snd_of hst)
  have hh := core_snd_of (core_snd_of hst)
  have hx := core_fst_of hctx
  have hmU := core_fst_of (core_snd_of hctx)
  have hsB := core_snd_of (core_snd_of hctx)
  have hidxs := core_compressColsW (core_countWordListW hus) hh
  have husComp := core_selectByIdxsW hidxs hus
  -- `hCompW` via `core_mapWordListW`
  have hprojFn : CorePolyTimeFn (fun q =>
      pairWord (fstWord (fstWord q)) (selectByIdxsW (sndWord q) (sndWord (fstWord q)))) :=
    core_pair (core_fst_of core_fst) (core_selectByIdxsW core_snd (core_snd_of core_fst))
  rcases hidxs with ⟨widxs⟩
  rcases hh with ⟨wh⟩
  have hhComp : CorePolyTimeFn (fun p =>
      mapWordListW (fun h idxs => pairWord (fstWord h) (selectByIdxsW idxs (sndWord h)))
        (sndWord (sndWord (fstWord p)))
        (compressColsW (countWordListW (fstWord (sndWord (fstWord p))))
          (sndWord (sndWord (fstWord p))))) := by
    refine core_mapWordListW ⟨wh⟩ ⟨widxs⟩ hprojFn
      (2 * widxs.coeff * wh.coeff + widxs.coeff + 2 * wh.coeff + 1) (widxs.deg + wh.deg) ?_
    intro p h hh_le
    have hsel_le : (selectByIdxsW (compressColsW (countWordListW (fstWord (sndWord (fstWord p))))
        (sndWord (sndWord (fstWord p)))) (sndWord h)).length ≤
        (compressColsW (countWordListW (fstWord (sndWord (fstWord p))))
          (sndWord (sndWord (fstWord p)))).length * (2 * h.length + 1) := by
      unfold selectByIdxsW
      set iW := compressColsW (countWordListW (fstWord (sndWord (fstWord p))))
        (sndWord (sndWord (fstWord p)))
      have h1 : mapWordListW (fun idxU xs => getElemUnaryW xs idxU) iW (sndWord h) =
          encodeWordList ((decodeWordList iW).map (fun idxU => getElemUnaryW (sndWord h) idxU)) := by
        have h2 := mapWordListW_encodeWordList (fun idxU xs => getElemUnaryW xs idxU)
          (decodeWordList iW) (sndWord h)
        unfold mapWordListW at h2 ⊢
        simpa [decodeWordList_encodeWordList] using h2
      rw [h1]
      refine encodeWordList_length_le_of_bound iW.length h.length _
        (by rw [List.length_map]; exact length_decodeWordList_le iW) ?_
      intro w hw
      rcases List.mem_map.mp hw with ⟨idxU, _, rfl⟩
      exact le_trans (getElemUnaryW_length_le _ _) (sndWord_length_le h)
    have hn1 : 1 ≤ p.length + 1 := Nat.succ_pos _
    have h1i : 1 ≤ (p.length + 1) ^ widxs.deg := Nat.pow_pos hn1
    have h1h : 1 ≤ (p.length + 1) ^ wh.deg := Nat.pow_pos hn1
    have h1ih : 1 ≤ (p.length + 1) ^ (widxs.deg + wh.deg) := Nat.pow_pos hn1
    have hi_bd := widxs.len_le p
    have hh_bd : h.length ≤ wh.coeff * (p.length + 1) ^ wh.deg := le_trans hh_le (wh.len_le p)
    have hh_bd2 : h.length ≤ wh.coeff * (p.length + 1) ^ (widxs.deg + wh.deg) :=
      le_trans hh_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega)))
    have hprod : (compressColsW (countWordListW (fstWord (sndWord (fstWord p))))
        (sndWord (sndWord (fstWord p)))).length * (2 * h.length + 1) ≤
        (2 * widxs.coeff * wh.coeff + widxs.coeff) * (p.length + 1) ^ (widxs.deg + wh.deg) := by
      have h2 : 2 * h.length + 1 ≤ (2 * wh.coeff + 1) * (p.length + 1) ^ wh.deg := by
        have := Nat.mul_le_mul_left 2 hh_bd; linarith
      calc _ ≤ (widxs.coeff * (p.length + 1) ^ widxs.deg) *
                ((2 * wh.coeff + 1) * (p.length + 1) ^ wh.deg) := Nat.mul_le_mul hi_bd h2
        _ = (2 * widxs.coeff * wh.coeff + widxs.coeff) * (p.length + 1) ^ (widxs.deg + wh.deg) := by
            rw [Nat.pow_add]; ring
    rw [pairWord_length]
    have hf_le : (fstWord h).length ≤ h.length := fstWord_length_le h
    have hrhs : (2 * widxs.coeff * wh.coeff + widxs.coeff + 2 * wh.coeff + 1) *
        (p.length + 1) ^ (widxs.deg + wh.deg) =
        (2 * widxs.coeff * wh.coeff + widxs.coeff) * (p.length + 1) ^ (widxs.deg + wh.deg) +
        2 * (wh.coeff * (p.length + 1) ^ (widxs.deg + wh.deg)) +
        (p.length + 1) ^ (widxs.deg + wh.deg) := by ring
    omega
  have husNext := core_expandPrefixesW husComp
  have hpkt : CorePolyTimeFn (fun p =>
      packQ (pairWord (fstWord (sndWord p)) (fstWord (sndWord (sndWord p))))
        (expandPrefixesW (selectByIdxsW
          (compressColsW (countWordListW (fstWord (sndWord (fstWord p))))
            (sndWord (sndWord (fstWord p))))
          (fstWord (sndWord (fstWord p)))))) :=
    (core_comp hpackQ (core_pair (core_pair hx hmU) husNext)).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hraw := core_takeWordListW hsB (core_comp heW hpkt)
  have hhNext := core_ch89BuildNextHypsW hraw (core_consBit_of hmU true)
    (core_countWordListW husComp) (core_countWordListW husNext) hhComp
  exact (core_iteBool (core_isNil_of hrem) hst
    (core_pair (core_tailW_of hrem) (core_pair husNext hhNext))).of_eq fun _ => rfl

/-- Unconditional structural state invariant preserved by `ch89InitStateW` and every iteration
of `ch89RoundStepW`, guaranteeing a uniform polynomial state-size bound independent of depth. -/
private def Ch89StateShape (m S : Nat) (acc : Word) : Prop :=
  ∃ (rem : Word) (U : List Word) (H : List (Word × List Word)),
    acc = pairWord rem (pairWord (encodeWordList U) (encodeHypList H)) ∧
    rem.length ≤ m ∧
    U.length ≤ 2 * S + 1 ∧
    (∀ u ∈ U, rem.length + u.length ≤ m) ∧
    H.length ≤ S ∧
    (∀ h ∈ H, h.1.length ≤ m + 1 ∧ h.2.length ≤ 2 * S + 1 ∧ ∀ v ∈ h.2, v.length ≤ m + 1)

/-- Uniform polynomial bit-length bound for any state satisfying `Ch89StateShape m S acc`. -/
private theorem ch89StateShape_length_le {m S : Nat} {acc : Word}
    (hsh : Ch89StateShape m S acc) :
    acc.length ≤ 2 * m + 4 * (2 * S + 1) * (2 * m + 1) +
      S * (4 * m + 2 * (2 * S + 1) * (2 * m + 3) + 7) + 2 := by
  rcases hsh with ⟨rem, U, H, rfl, hrem_le, hU_len, hU_w, hH_len, hH_w⟩
  have hU_enc : (encodeWordList U).length ≤ (2 * S + 1) * (2 * m + 1) :=
    encodeWordList_length_le_of_bound (2 * S + 1) m U hU_len (fun u hu => by
      have := hU_w u hu; omega)
  have hH_enc : (encodeHypList H).length ≤ S * (4 * m + 2 * (2 * S + 1) * (2 * m + 3) + 7) := by
    unfold encodeHypList
    have hmap_len : (H.map fun h => pairWord h.1 (encodeWordList h.2)).length ≤ S := by
      simpa using hH_len
    have h1 := encodeWordList_length_le_of_bound S
      (2 * (m + 1) + (2 * S + 1) * (2 * (m + 1) + 1) + 1)
      (H.map fun h => pairWord h.1 (encodeWordList h.2)) hmap_len (fun w hw => by
        rcases List.mem_map.mp hw with ⟨h, hh, rfl⟩
        rcases hH_w h hh with ⟨h1l, h2l, h2v⟩
        have h2enc := encodeWordList_length_le_of_bound (2 * S + 1) (m + 1) h.2 h2l h2v
        rw [pairWord_length]; omega)
    have hcoef : 2 * (2 * (m + 1) + (2 * S + 1) * (2 * (m + 1) + 1) + 1) + 1 =
        4 * m + 2 * (2 * S + 1) * (2 * m + 3) + 7 := by ring
    simpa [hcoef] using h1
  have hmul : 2 * ((2 * S + 1) * (2 * m + 1)) ≤ 4 * (2 * S + 1) * (2 * m + 1) := by
    have : 4 * (2 * S + 1) * (2 * m + 1) = 2 * ((2 * S + 1) * (2 * m + 1)) +
        2 * ((2 * S + 1) * (2 * m + 1)) := by ring
    omega
  rw [pairWord_length, pairWord_length]
  omega

/-- Helper: `takeWordListW nU z = encodeWordList ((decodeWordList z).take nU.length)` for any `nU, z`. -/
theorem takeWordListW_eq_encodeWordList (nU z : Word) :
    takeWordListW nU z = encodeWordList ((decodeWordList z).take nU.length) := by
  have hfold : ∀ (ws : List Word) (rem : Word) (rev : List Word),
      (ws.foldl (fun st w =>
        let r := fstWord st; let out := sndWord st
        if r.isEmpty then st else pairWord r.tail (pairWord w out))
        (pairWord rem (encodeWordList rev))) =
        pairWord (rem.drop ws.length) (encodeWordList ((ws.take rem.length).reverse ++ rev)) := by
    intro ws; induction ws with
    | nil => intro _ _; simp
    | cons w ws ih =>
        intro rem rev
        cases rem with
        | nil =>
            simp only [List.foldl_cons, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte,
              List.drop_nil, List.length_nil, List.take_zero, List.reverse_nil, List.nil_append]
            simpa using ih [] rev
        | cons _ rem =>
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons, List.drop_succ_cons,
              List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
            exact ih rem (w :: rev)
  unfold takeWordListW
  have h := hfold (decodeWordList z) nU []
  simp only [encodeWordList, List.append_nil] at h
  rw [h, sndWord_pairWord, revWordListW_encodeWordList, List.reverse_reverse]

/-- `ch89InitStateW` satisfies `Ch89StateShape mU.length sBoundU.length`. -/
private theorem ch89InitStateW_shape (eW : Word → Word) (packQ : Word → Word → Word)
    (x mU sBoundU : Word) :
    Ch89StateShape mU.length sBoundU.length (ch89InitStateW eW packQ x mU sBoundU) := by
  dsimp only [ch89InitStateW]
  rw [takeWordListW_eq_encodeWordList, mapWordListW_encodeWordList]
  set raw0 := (decodeWordList (eW (packQ (pairWord x mU) (encodeWordList [[]])))).take sBoundU.length
  let H0 : List (Word × List Word) := raw0.map fun cand =>
    let rW := padLsbW (true :: mU) cand
    (rW, [rW])
  refine ⟨mU, [[]], H0, ?_, Nat.le_refl _, by simp, by simp, ?_, ?_⟩
  · congr 2; unfold encodeHypList; simp [H0, List.map_map, Function.comp_def]
  · simp [H0, raw0]
  · intro h hh
    rcases List.mem_map.mp hh with ⟨cand, _, rfl⟩
    have hlen : (padLsbW (true :: mU) cand).length = mU.length + 1 := by
      rw [padLsbW_length]; simp
    refine ⟨Nat.le_of_eq hlen, by simp, ?_⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv; exact Nat.le_of_eq hlen

/-- `ch89RoundStepW` preserves `Ch89StateShape mU.length sBoundU.length`. -/
private theorem ch89RoundStepW_preserves_shape (eW : Word → Word) (packQ : Word → Word → Word)
    (x mU sBoundU acc : Word)
    (hsh : Ch89StateShape mU.length sBoundU.length acc) :
    Ch89StateShape mU.length sBoundU.length
      (ch89RoundStepW eW packQ acc (pairWord x (pairWord mU sBoundU))) := by
  rcases hsh with ⟨rem, U, H, rfl, hrem_le, hU_len, hU_w, hH_len, hH_w⟩
  unfold ch89RoundStepW
  simp only [fstWord_pairWord, sndWord_pairWord]
  cases rem with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact ⟨[], U, H, rfl, hrem_le, hU_len, hU_w, hH_len, hH_w⟩
  | cons rbit rtail =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      have hidxs_inv : ∃ js : List Word,
          compressColsW (countWordListW (encodeWordList U)) (encodeHypList H) = encodeWordList js ∧
          js.length ≤ H.length ∧ ∀ w ∈ js, w.length ≤ U.length := by
        unfold compressColsW
        have hstep : ∀ (ws : List Word) (a0 : Word),
            (∃ js : List Word, a0 = encodeWordList js ∧
              js.length ≤ (decodeWordList (encodeHypList H)).length ∧
              ∀ w ∈ js, w.length ≤ (countWordListW (encodeWordList U)).length) →
            ∃ js' : List Word,
              ws.foldl (fun idxs h₁ => compressColsInnerW h₁ (encodeHypList H)
                (countWordListW (encodeWordList U)) idxs) a0 = encodeWordList js' ∧
              js'.length ≤ (decodeWordList (encodeHypList H)).length ∧
              ∀ w ∈ js', w.length ≤ (countWordListW (encodeWordList U)).length := by
          intro ws; induction ws with
          | nil => intro a0 h0; exact h0
          | cons w ws ih =>
              intro a0 h0
              rw [List.foldl_cons]
              exact ih _ (compressColsInnerW_preserves_inv w (encodeHypList H)
                (countWordListW (encodeWordList U)) a0 h0)
        obtain ⟨js, heq, hjl, hje⟩ := hstep (decodeWordList (encodeHypList H)) []
          ⟨[], rfl, by simp, by simp⟩
        simp only [encodeHypList, decodeWordList_encodeWordList, List.length_map,
          countWordListW_eq, unaryWord_length] at hjl hje
        exact ⟨js, heq, hjl, hje⟩
      rcases hidxs_inv with ⟨js, hidxs_eq, hjs_len, _⟩
      set idxsW := compressColsW (countWordListW (encodeWordList U)) (encodeHypList H)
      have husComp_eq : selectByIdxsW idxsW (encodeWordList U) =
          encodeWordList (js.map fun jW => U.getD jW.length []) := by
        rw [hidxs_eq]
        unfold selectByIdxsW
        rw [mapWordListW_encodeWordList]
        congr 1
        refine List.map_congr_left fun jW _ => ?_
        rw [getElemUnaryW_decodeWordList, decodeWordList_encodeWordList]
      set U' := js.map fun jW => U.getD jW.length []
      have hU'_len : U'.length ≤ sBoundU.length := by
        simp only [U', List.length_map]; exact le_trans hjs_len hH_len
      have hU'_w : ∀ u ∈ U', rtail.length + 1 + u.length ≤ mU.length := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨jW, _, rfl⟩
        by_cases hj : jW.length < U.length
        · have hmem : U[jW.length] ∈ U := List.getElem_mem hj
          have hget : U.getD jW.length [] = U[jW.length] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [hget]
          have := hU_w U[jW.length] hmem
          simp only [List.length_cons] at this; omega
        · have hget : U.getD jW.length [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hget]
          simp only [List.length_cons] at hrem_le; simp; omega
      have husNext_eq : expandPrefixesW (encodeWordList U') = encodeWordList (expandPrefixes U') :=
        expandPrefixesW_encodeWordList U'
      set Unext := expandPrefixes U'
      have hUnext_len : Unext.length ≤ 2 * sBoundU.length + 1 := by
        simp only [Unext, expandPrefixes_length]; omega
      have hUnext_w : ∀ u ∈ Unext, rtail.length + u.length ≤ mU.length := by
        intro u hu
        rcases List.mem_flatMap.mp hu with ⟨v, hv, hmem⟩
        have hv_w := hU'_w v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> (simp only [List.length_append, List.length_singleton]; omega)
      -- Compressed hypothesis list `H'`
      let H' : List (Word × List Word) :=
        H.map fun h => (h.1, js.map fun jW => h.2.getD jW.length [])
      have hhComp_eq : mapWordListW (fun h idxs => pairWord (fstWord h) (selectByIdxsW idxs (sndWord h)))
          (encodeHypList H) idxsW = encodeHypList H' := by
        unfold encodeHypList
        rw [mapWordListW_encodeWordList]
        simp only [H', List.map_map]
        congr 1
        refine List.map_congr_left fun h _ => ?_
        simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord, hidxs_eq]
        congr 1
        unfold selectByIdxsW
        rw [mapWordListW_encodeWordList]
        congr 1
        refine List.map_congr_left fun jW _ => ?_
        rw [getElemUnaryW_decodeWordList, decodeWordList_encodeWordList]
      -- Raw candidates clamped to `sBoundU.length`
      set pkt := packQ (pairWord x mU) (encodeWordList Unext)
      set rawCands := (decodeWordList (eW pkt)).take sBoundU.length
      have hraw_eq : takeWordListW sBoundU (eW pkt) = encodeWordList rawCands :=
        takeWordListW_eq_encodeWordList sBoundU (eW pkt)
      have hbuild : ∃ H_next : List (Word × List Word),
          ch89BuildNextHypsW (encodeWordList rawCands) (true :: mU)
            (countWordListW (encodeWordList U')) (countWordListW (encodeWordList Unext))
            (encodeHypList H') = encodeHypList H_next ∧
          H_next.length ≤ rawCands.length ∧
          ∀ h ∈ H_next, h.1.length ≤ mU.length + 1 ∧ h.2.length ≤ 2 * sBoundU.length + 1 ∧
            ∀ v ∈ h.2, v.length ≤ mU.length + 1 := by
        set m1U := true :: mU
        set ucU := countWordListW (encodeWordList U')
        set unU := countWordListW (encodeWordList Unext)
        set ctxB := pairWord m1U (pairWord ucU (pairWord unU (encodeHypList H')))
        let fm : Word → Option (Word × List Word) := fun cand =>
          H'.find? (fun h' => encodeWordList h'.2 == pairSumListW ucU (sliceBlocksW m1U unU cand))
        let H_next : List (Word × List Word) :=
          rawCands.filterMap fun cand =>
            (fm cand).map fun h' => (h'.1, decodeWordList (sliceBlocksW m1U unU cand))
        have hmatch_c : ∀ cand : Word,
            ch89MatchCandW cand (pairWord m1U (pairWord ucU (pairWord unU (encodeHypList H')))) =
              match fm cand with
              | none => pairWord [false] []
              | some h' => pairWord [true] (pairWord h'.1 (sliceBlocksW m1U unU cand)) := by
          intro cand
          dsimp only [ch89MatchCandW, fm, encodeHypList]
          simp only [fstWord_pairWord, sndWord_pairWord, findWordListW_encodeWordList]
          have hfm_map : (H'.map fun h => pairWord h.1 (encodeWordList h.2)).find?
              (fun h => sndWord h == pairSumListW ucU (sliceBlocksW m1U unU cand)) =
              (H'.find? (fun h' => encodeWordList h'.2 == pairSumListW ucU (sliceBlocksW m1U unU cand))).map
                (fun h => pairWord h.1 (encodeWordList h.2)) := by
            induction H' with
            | nil => rfl
            | cons a as ih =>
                simp only [List.map_cons, List.find?_cons, sndWord_pairWord]
                cases (encodeWordList a.2 == pairSumListW ucU (sliceBlocksW m1U unU cand)) <;> simp [ih]
          rw [hfm_map]
          cases H'.find? (fun h' => encodeWordList h'.2 == pairSumListW ucU (sliceBlocksW m1U unU cand)) with
          | none => simp
          | some h' => simp
        have henc : ch89BuildNextHypsW (encodeWordList rawCands) m1U ucU unU (encodeHypList H') =
            encodeHypList H_next := by
          dsimp only [ch89BuildNextHypsW]
          rw [mapWordListW_encodeWordList, filterWordListW_encodeWordList, mapWordListW_encodeWordList]
          have hmatch_c' : ∀ cand : Word,
              ch89MatchCandW cand (pairWord m1U (pairWord ucU (pairWord unU
                (encodeWordList (H'.map fun h => pairWord h.1 (encodeWordList h.2)))))) =
                match fm cand with
                | none => pairWord [false] []
                | some h' => pairWord [true] (pairWord h'.1 (sliceBlocksW m1U unU cand)) := hmatch_c
          unfold encodeHypList
          congr 1
          dsimp only [H_next]
          induction rawCands with
          | nil => rfl
          | cons c cs ih =>
              simp only [List.map_cons, List.filter_cons, List.filterMap_cons] at ih ⊢
              rw [hmatch_c' c]
              cases hfm : fm c with
              | none =>
                  simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
                    Option.map_none]
                  exact ih
              | some h' =>
                  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
                    List.map_cons, Option.map_some]
                  have hvs_enc : encodeWordList (decodeWordList (sliceBlocksW m1U unU c)) =
                      sliceBlocksW m1U unU c := by
                    rw [sliceBlocksW_eq_encodeWordList, decodeWordList_encodeWordList]
                  rw [hvs_enc]
                  exact congrArg (pairWord h'.1 (sliceBlocksW m1U unU c) :: ·) ih
        refine ⟨H_next, henc, List.length_filterMap_le _ _, ?_⟩
        intro h hh
        rcases List.mem_filterMap.mp hh with ⟨cand, _, hsome⟩
        cases hfm : fm cand with
        | none => rw [hfm] at hsome; simp at hsome
        | some h' =>
            rw [hfm] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
            subst hsome
            have h'mem : h' ∈ H' := List.mem_of_find?_eq_some hfm
            rcases List.mem_map.mp h'mem with ⟨h0, hh0, rfl⟩
            refine ⟨(hH_w h0 hh0).1, ?_, ?_⟩
            · simp only [decodeWordList_sliceBlocksW, List.length_map, List.length_range, unU,
                countWordListW_eq, decodeWordList_encodeWordList, unaryWord_length]
              exact hUnext_len
            · intro v hv
              simp only [decodeWordList_sliceBlocksW, List.mem_map, List.mem_range] at hv
              rcases hv with ⟨i, _, rfl⟩
              rw [padLsbW_length]; simp [m1U]
      obtain ⟨H_next, hbuild_eq, hHnext_len, hHnext_w⟩ := hbuild
      refine ⟨rtail, Unext, H_next, ?_, by simp only [List.length_cons] at hrem_le; omega,
        hUnext_len, hUnext_w, le_trans hHnext_len (by simp [rawCands]), hHnext_w⟩
      dsimp only [idxsW, U', Unext, pkt, rawCands] at husComp_eq husNext_eq hhComp_eq hraw_eq hbuild_eq ⊢
      rw [husComp_eq, husNext_eq, hhComp_eq, hraw_eq, hbuild_eq]

/-- `ch89GenericSolverW` is computable in `CorePolyTimeFn` for ANY `CorePolyTimeFn` enumerator `eW`,
query packer `packQ`, leaf evaluator `evalLeaf`, depth `mFn`, and cap `sFn`. -/
theorem core_ch89GenericSolverW {eW : Word → Word} {packQ : Word → Word → Word}
    {evalLeaf : Word → Word → Bool} {mFn sFn : Word → Word}
    (heW : CorePolyTimeFn eW)
    (hpackQ : CorePolyTimeFn (fun p => packQ (fstWord p) (sndWord p)))
    (heval : CorePolyTimeFn (fun p => [evalLeaf (fstWord p) (sndWord p)]))
    (hm : CorePolyTimeFn mFn) (hs : CorePolyTimeFn sFn) :
    CorePolyTimeFn (ch89GenericSolverW eW packQ evalLeaf mFn sFn) := by
  rcases hm with ⟨wm⟩
  rcases hs with ⟨ws⟩
  -- 1. `ch89InitStateW` is in `CorePolyTimeFn`
  have hinit : CorePolyTimeFn (fun x => ch89InitStateW eW packQ x (mFn x) (sFn x)) := by
    have hpkt0 : CorePolyTimeFn (fun x => packQ (pairWord x (mFn x)) (encodeWordList [[]])) :=
      (core_comp hpackQ (core_pair (core_pair core_id ⟨wm⟩) (core_const (encodeWordList [[]])))).of_eq
        fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hraw0 := core_takeWordListW ⟨ws⟩ (core_comp heW hpkt0)
    have hmapElem : CorePolyTimeFn (fun p =>
        let rW := padLsbW (sndWord p) (fstWord p)
        pairWord rW (encodeWordList [rW])) :=
      let hr := core_padLsbW core_snd core_fst
      core_pair hr (core_pair hr (core_const []))
    have hh0 : CorePolyTimeFn (fun x =>
        mapWordListW (fun cand m1U => let rW := padLsbW m1U cand; pairWord rW (encodeWordList [rW]))
          (takeWordListW (sFn x) (eW (packQ (pairWord x (mFn x)) (encodeWordList [[]]))))
          (true :: mFn x)) := by
      refine core_mapWordListW hraw0 (core_consBit_of ⟨wm⟩ true) hmapElem
        (4 * wm.coeff + 6) wm.deg ?_
      intro x cand _
      have hlen : (padLsbW (true :: mFn x) cand).length = (mFn x).length + 1 := by
        rw [padLsbW_length]; simp
      have hm_le := wm.len_le x
      have h1 : 1 ≤ (x.length + 1) ^ wm.deg := Nat.pow_pos (Nat.succ_pos _)
      dsimp only [encodeWordList]
      rw [pairWord_length, pairWord_length, hlen]
      simp only [List.length_nil]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    exact core_pair ⟨wm⟩ (core_pair (core_const (encodeWordList [[]])) hh0)
  -- 2. Loop step for `core_loopN_bounded`
  have hstep : CorePolyTimeFn (fun p =>
      ch89RoundStepW eW packQ (fstWord (sndWord p))
        (pairWord (sndWord (sndWord p)) (pairWord (mFn (sndWord (sndWord p))) (sFn (sndWord (sndWord p)))))) := by
    have hu := core_snd_of core_snd
    exact (core_comp (core_ch89RoundStepW heW hpackQ)
      (core_pair (core_fst_of core_snd)
        (core_pair hu (core_pair (core_comp ⟨wm⟩ hu) (core_comp ⟨ws⟩ hu))))).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  -- 3. Uniform polynomial bound for `Ch89StateShape (mFn x).length (sFn x).length acc`
  let D := 2 * ws.deg + wm.deg
  let C := 8 * ws.coeff * ws.coeff * wm.coeff + 12 * ws.coeff * ws.coeff +
    28 * ws.coeff * wm.coeff + 25 * ws.coeff + 10 * wm.coeff + 6
  have hloop : CorePolyTimeFn (fun x =>
      Nat.repeat (fun st => ch89RoundStepW eW packQ st (pairWord x (pairWord (mFn x) (sFn x))))
        (mFn x).length (ch89InitStateW eW packQ x (mFn x) (sFn x))) := by
    refine core_loopN_bounded ⟨wm⟩ hinit hstep
      (fun x acc => Ch89StateShape (mFn x).length (sFn x).length acc) C D
      (fun x => ch89InitStateW_shape eW packQ x (mFn x) (sFn x))
      (fun x acc hsh => ?_)
    refine ⟨?_, ch89RoundStepW_preserves_shape eW packQ x (mFn x) (sFn x) acc hsh⟩
    have hbd := ch89StateShape_length_le hsh
    set m := (mFn x).length
    set S := (sFn x).length
    set N := x.length + 1
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hm_le : m ≤ wm.coeff * N ^ wm.deg := wm.len_le x
    have hS_le : S ≤ ws.coeff * N ^ ws.deg := ws.len_le x
    have hND : 1 ≤ N ^ D := Nat.pow_pos hN1
    have hm_D : m ≤ wm.coeff * N ^ D :=
      le_trans hm_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega)))
    have hS_D : S ≤ ws.coeff * N ^ D :=
      le_trans hS_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega)))
    have hSm_D : S * m ≤ ws.coeff * wm.coeff * N ^ D := by
      calc S * m ≤ (ws.coeff * N ^ ws.deg) * (wm.coeff * N ^ wm.deg) := Nat.mul_le_mul hS_le hm_le
        _ = ws.coeff * wm.coeff * N ^ (ws.deg + wm.deg) := by rw [Nat.pow_add]; ring
        _ ≤ ws.coeff * wm.coeff * N ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega))
    have hSS_D : S * S ≤ ws.coeff * ws.coeff * N ^ D := by
      calc S * S ≤ (ws.coeff * N ^ ws.deg) * (ws.coeff * N ^ ws.deg) := Nat.mul_le_mul hS_le hS_le
        _ = ws.coeff * ws.coeff * N ^ (ws.deg + ws.deg) := by rw [Nat.pow_add]; ring
        _ ≤ ws.coeff * ws.coeff * N ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega))
    have hSSm_D : S * S * m ≤ ws.coeff * ws.coeff * wm.coeff * N ^ D := by
      calc S * S * m
          ≤ (ws.coeff * ws.coeff * N ^ (ws.deg + ws.deg)) * (wm.coeff * N ^ wm.deg) := by
            refine Nat.mul_le_mul ?_ hm_le
            calc S * S ≤ (ws.coeff * N ^ ws.deg) * (ws.coeff * N ^ ws.deg) := Nat.mul_le_mul hS_le hS_le
              _ = ws.coeff * ws.coeff * N ^ (ws.deg + ws.deg) := by rw [Nat.pow_add]; ring
        _ = ws.coeff * ws.coeff * wm.coeff * N ^ D := by
            have hD : ws.deg + ws.deg + wm.deg = D := by dsimp [D]; omega
            rw [← hD, Nat.pow_add]; ring
    have hexpand :
        2 * m + 4 * (2 * S + 1) * (2 * m + 1) + S * (4 * m + 2 * (2 * S + 1) * (2 * m + 3) + 7) + 2 =
        8 * (S * S * m) + 12 * (S * S) + 24 * (S * m) + 21 * S + 10 * m + 6 := by ring
    rw [hexpand] at hbd
    have hCeq : C * N ^ D =
        8 * (ws.coeff * ws.coeff * wm.coeff * N ^ D) +
        12 * (ws.coeff * ws.coeff * N ^ D) +
        28 * (ws.coeff * wm.coeff * N ^ D) +
        25 * (ws.coeff * N ^ D) +
        10 * (wm.coeff * N ^ D) +
        6 * N ^ D := by dsimp only [C]; ring
    omega
  -- 4. Leaf evaluation and final lookup
  have husFin := core_fst_of (core_snd_of hloop)
  have hhFin := core_snd_of (core_snd_of hloop)
  have hleafElem : CorePolyTimeFn (fun p =>
      let u := fstWord p
      let xL := fstWord (sndWord p)
      let m1L := sndWord (sndWord p)
      if evalLeaf xL u then padLsbW m1L [true] else padLsbW m1L []) :=
    (core_iteBool
      ((core_comp heval (core_pair (core_fst_of core_snd) core_fst)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord])
      (core_padLsbW (core_snd_of core_snd) (core_const [true]))
      (core_padLsbW (core_snd_of core_snd) (core_const []))).of_eq fun _ => rfl
  have hleafVec : CorePolyTimeFn (fun x =>
      mapWordListW
        (fun u ctxL =>
          if evalLeaf (fstWord ctxL) u then padLsbW (sndWord ctxL) [true]
          else padLsbW (sndWord ctxL) [])
        (fstWord (sndWord (Nat.repeat (fun st => ch89RoundStepW eW packQ st
          (pairWord x (pairWord (mFn x) (sFn x)))) (mFn x).length
          (ch89InitStateW eW packQ x (mFn x) (sFn x)))))
        (pairWord x (true :: mFn x))) := by
    refine core_mapWordListW husFin (core_pair core_id (core_consBit_of ⟨wm⟩ true)) hleafElem
      (wm.coeff + 1) wm.deg ?_
    intro x u _
    have hm_le := wm.len_le x
    have h1 : 1 ≤ (x.length + 1) ^ wm.deg := Nat.pow_pos (Nat.succ_pos _)
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases he : evalLeaf x u = true
    · simp only [he, ↓reduceIte, padLsbW_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega
    · have hef : evalLeaf x u = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte, padLsbW_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hpred : CorePolyTimeFn (fun q => [sndWord (fstWord q) == sndWord q]) :=
    core_eq (core_snd_of core_fst) core_snd
  have hfound := @core_findWordListW (fun h target => sndWord h == target) _ _ hhFin hleafVec hpred
  exact (core_fst_of (core_snd_of hfound)).of_eq fun x => rfl

/-- Helper: `binAddFixedW` of two fixed-width `b`-bit encodings whose sum is `< 2 ^ b`
produces the exact `b`-bit encoding of their sum. -/
private theorem binAddFixedW_natToWordLsb {b u v : Nat} (hsum : u + v < 2 ^ b) :
    sndWord (binAddFixedW (natToWordLsb b u) (natToWordLsb b v)) =
      natToWordLsb b (u + v) := by
  have hlen1 : (natToWordLsb b u).length = b := natToWordLsb_length b u
  have hlen2 : (natToWordLsb b v).length = b := natToWordLsb_length b v
  have hspec := binAddFixedW_spec (hlen1.trans hlen2.symm)
  have hwn1 : wordToNat (natToWordLsb b u) = u := wordToNat_natToWordLsb b u (by omega)
  have hwn2 : wordToNat (natToWordLsb b v) = v := wordToNat_natToWordLsb b v (by omega)
  rw [hlen1, hwn1, hwn2] at hspec
  have hcarry : (fstWord (binAddFixedW (natToWordLsb b u) (natToWordLsb b v))).headD false = false := by
    have hc := hspec.2.2
    cases hcb : (fstWord (binAddFixedW (natToWordLsb b u) (natToWordLsb b v))).headD false
    · rfl
    · rw [hcb] at hc; simp only [↓reduceIte] at hc; omega
  have hwn_out : wordToNat (sndWord (binAddFixedW (natToWordLsb b u) (natToWordLsb b v))) = u + v := by
    have hc := hspec.2.2
    rw [hcarry] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    omega
  have heq := eq_natToWordLsb_of_length (sndWord (binAddFixedW (natToWordLsb b u) (natToWordLsb b v)))
  rw [hspec.2.1, hwn_out] at heq
  exact heq

/-- Semantic invariant for round `d ≤ m` of `ch89GenericSolverW`. -/
private def Ch89SemInv (m S : Nat) (hcnt : Word → Nat) (d : Nat) (st : Word) : Prop :=
  ∃ (U : List Word) (H : List (Word × List Word)),
    st = pairWord (unaryWord (m - d)) (pairWord (encodeWordList U) (encodeHypList H)) ∧
    U.length ≤ 2 * S ∧
    (∀ u ∈ U, u.length = d) ∧
    H.length ≤ S ∧
    (∀ h ∈ H, h.2.length = U.length ∧ ∀ v ∈ h.2, v.length = m + 1) ∧
    (natToWordLsb (m + 1) (hcnt []), U.map (fun u => natToWordLsb (m + 1) (hcnt u))) ∈ H ∧
    (∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁.1 ≠ h₂.1 → h₁.2 ≠ h₂.2)

/-- One inductive round preservation step for `Ch89SemInv`. -/
private theorem ch89_semInv_step
    {eW : Word → Word} {packQ : Word → Word → Word} {x : Word} {m S d : Nat}
    {hcnt : Word → Nat} {st : Word}
    (hd : d < m)
    (hcnt_le : ∀ u : Word, u.length ≤ m → hcnt u ≤ 2 ^ m)
    (hcnt_branch : ∀ u : Word, u.length < m →
      hcnt u = hcnt (u ++ [false]) + hcnt (u ++ [true]))
    (henum : ∀ U : List Word, U.length ≤ 2 * S → (∀ u ∈ U, u.length ≤ m) →
      let cands := decodeWordList (eW (packQ (pairWord x (unaryWord m)) (encodeWordList U)))
      cands.length ≤ S ∧
      ∃ w ∈ cands, wordToNat w = radixPack (2 ^ (m + 1)) (U.map hcnt))
    (hinv : Ch89SemInv m S hcnt d st) :
    Ch89SemInv m S hcnt (d + 1)
      (ch89RoundStepW eW packQ st (pairWord x (pairWord (unaryWord m) (unaryWord S)))) := by
  set mU := unaryWord m
  set sU := unaryWord S
  set trueRootW := natToWordLsb (m + 1) (hcnt [])
  rcases hinv with ⟨U, H, rfl, _, hU_d, hH_len, hH_shape, htruth, hsep⟩
  have hH_ne : H ≠ [] := fun h => by rw [h] at htruth; cases htruth
  have hmd_eq : unaryWord (m - d) = true :: unaryWord (m - (d + 1)) := by
    have : m - d = (m - (d + 1)) + 1 := by omega
    rw [this]; rfl
  unfold ch89RoundStepW
  simp only [fstWord_pairWord, sndWord_pairWord, hmd_eq, List.isEmpty_cons,
    Bool.false_eq_true, ↓reduceIte, List.tail_cons, countWordListW_eq,
    decodeWordList_encodeWordList]
  obtain ⟨idxs, hidxs_eq, hidxs_lt_H, hidxs_lt_U, hidxs_sep⟩ :=
    compressColsW_spec hH_ne (fun h hh => (hH_shape h hh).1) hsep
  rw [hidxs_eq]
  have husComp_eq : selectByIdxsW (encodeWordList (idxs.map unaryWord)) (encodeWordList U) =
      encodeWordList (idxs.map fun j => U.getD j []) := by
    unfold selectByIdxsW
    rw [mapWordListW_encodeWordList, List.map_map]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp [getElemUnaryW_decodeWordList, decodeWordList_encodeWordList]
  set U' := idxs.map fun j => U.getD j []
  have hU'_len : U'.length = idxs.length := by simp [U']
  have hU'_le_S : U'.length ≤ S := by omega
  have hU'_d : ∀ u ∈ U', u.length = d := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
    have hj_lt : j < U.length := hidxs_lt_U j hj
    have hget : U.getD j [] = U[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    rw [hget]
    exact hU_d U[j] (List.getElem_mem hj_lt)
  let H' : List (Word × List Word) := H.map fun h => (h.1, projectVec idxs h.2)
  have hhComp_eq : mapWordListW (fun h idx => pairWord (fstWord h) (selectByIdxsW idx (sndWord h)))
      (encodeHypList H) (encodeWordList (idxs.map unaryWord)) = encodeHypList H' := by
    unfold encodeHypList
    rw [mapWordListW_encodeWordList]
    simp only [H', List.map_map]
    congr 1; refine List.map_congr_left fun h _ => ?_
    simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord]
    congr 1
    unfold selectByIdxsW projectVec
    rw [mapWordListW_encodeWordList, List.map_map]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp [getElemUnaryW_decodeWordList, decodeWordList_encodeWordList]
  have hsep' : ∀ h₁ ∈ H', ∀ h₂ ∈ H', h₁.1 ≠ h₂.1 → h₁.2 ≠ h₂.2 := by
    intro a ha b hb hne
    rcases List.mem_map.mp ha with ⟨h₁, hm₁, rfl⟩
    rcases List.mem_map.mp hb with ⟨h₂, hm₂, rfl⟩
    exact hidxs_sep h₁ hm₁ h₂ hm₂ hne
  have htruth' : (trueRootW, U'.map (fun u => natToWordLsb (m + 1) (hcnt u))) ∈ H' := by
    rw [List.mem_map]
    refine ⟨(trueRootW, U.map (fun u => natToWordLsb (m + 1) (hcnt u))), htruth, ?_⟩
    congr 1
    unfold projectVec
    simp only [U', List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < U.length := hidxs_lt_U j hj
    simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj_lt, Option.map_some, Option.getD_some]
  set Unext := expandPrefixes U'
  have husNext_eq : expandPrefixesW (encodeWordList U') = encodeWordList Unext :=
    expandPrefixesW_encodeWordList U'
  have hUnext_len : Unext.length = 2 * U'.length := expandPrefixes_length U'
  have hUnext_d1 : ∀ u ∈ Unext, u.length = d + 1 := by
    intro u hu
    rcases List.mem_flatMap.mp hu with ⟨v, hv, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> (simp [hU'_d v hv])
  obtain ⟨hlen_c, w_true, hw_mem, hw_val⟩ := henum Unext (by omega)
    (fun u hu => by rw [hUnext_d1 u hu]; omega)
  set cands := decodeWordList (eW (packQ (pairWord x mU) (encodeWordList Unext)))
  have htake_c : takeWordListW sU (eW (packQ (pairWord x mU) (encodeWordList Unext))) =
      encodeWordList cands := by
    rw [takeWordListW_eq_encodeWordList, unaryWord_length, List.take_of_length_le hlen_c]
  have hm1_eq : (true :: mU) = unaryWord (m + 1) := rfl
  obtain ⟨H_next, hbuild_eq, hHnext_len, hHnext_mem, hHnext_truth⟩ :=
    @ch89BuildNextHypsW_spec m U'.length cands H'
  set trueNextVs := Unext.map fun u => natToWordLsb (m + 1) (hcnt u)
  set truePrevVs := U'.map fun u => natToWordLsb (m + 1) (hcnt u)
  have hslice_true : sliceBlocksW (unaryWord (m + 1)) (unaryWord (2 * U'.length)) w_true =
      encodeWordList trueNextVs := by
    have hlt_all : ∀ c ∈ Unext.map hcnt, c < 2 ^ (m + 1) := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
      have h1 := hcnt_le u (by rw [hUnext_d1 u hu]; omega)
      have h3 : 2 ^ m < 2 ^ (m + 1) := by
        rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := m); omega
      omega
    simpa [trueNextVs, List.map_map, Function.comp_def] using
      sliceBlocksW_radixPack (b := m + 1) (r := 2 * U'.length) (cs := Unext.map hcnt)
        (by simp [hUnext_len]) hlt_all hw_val
  have hps_true : pairSumFixedWords trueNextVs = truePrevVs := by
    have aux : ∀ (vs : List Word), (∀ v ∈ vs, v.length = d) →
        pairSumFixedWords ((expandPrefixes vs).map fun u => natToWordLsb (m + 1) (hcnt u)) =
          vs.map fun v => natToWordLsb (m + 1) (hcnt v) := by
      intro vs; induction vs with
      | nil => intro _; rfl
      | cons v vs ih =>
          intro hvd
          have hv : v.length = d := hvd v List.mem_cons_self
          have hbr : hcnt v = hcnt (v ++ [false]) + hcnt (v ++ [true]) :=
            hcnt_branch v (by omega)
          have hlt_sum : hcnt (v ++ [false]) + hcnt (v ++ [true]) < 2 ^ (m + 1) := by
            rw [← hbr]
            have h1 := hcnt_le v (by omega)
            have h3 : 2 ^ m < 2 ^ (m + 1) := by
              rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := m); omega
            omega
          have hadd := binAddFixedW_natToWordLsb hlt_sum
          rw [← hbr] at hadd
          simp only [expandPrefixes, List.flatMap_cons, List.map_cons,
            List.cons_append, List.nil_append, pairSumFixedWords, hadd]
          exact congrArg (natToWordLsb (m + 1) (hcnt v) :: ·)
            (ih fun w hw => hvd w (List.mem_cons_of_mem v hw))
    exact aux U' hU'_d
  have htruth_next : (trueRootW, trueNextVs) ∈ H_next :=
    hHnext_truth trueRootW truePrevVs trueNextVs w_true hw_mem htruth' hsep' hslice_true
      (by simp [trueNextVs, hUnext_len])
      (fun v hv => by rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact natToWordLsb_length _ _)
      hps_true
  have hsep_next : ∀ h₁ ∈ H_next, ∀ h₂ ∈ H_next, h₁.1 ≠ h₂.1 → h₁.2 ≠ h₂.2 := by
    intro h₁ hh₁ h₂ hh₂ hne heq
    rcases hHnext_mem h₁ hh₁ with ⟨_, _, h₁', hm₁', hr₁, _, _, _, hps₁⟩
    rcases hHnext_mem h₂ hh₂ with ⟨_, _, h₂', hm₂', hr₂, _, _, _, hps₂⟩
    apply hsep' h₁' hm₁' h₂' hm₂' (by rw [← hr₁, ← hr₂]; exact hne)
    rw [← hps₁, ← hps₂, heq]
  refine ⟨Unext, H_next, ?_, by omega, hUnext_d1, le_trans hHnext_len hlen_c, ?_,
    htruth_next, hsep_next⟩
  · simp only [husComp_eq, hhComp_eq, husNext_eq, htake_c,
      decodeWordList_encodeWordList, hUnext_len, hm1_eq, hbuild_eq]
  · intro h hh
    rcases hHnext_mem h hh with ⟨_, _, _, _, _, _, hlen, hw, _⟩
    exact ⟨by omega, hw⟩

/-- **Master Soundness Theorem for `ch89GenericSolverW` (`ch89_generic_solver_exact`):**
Whenever `mFn x = unaryWord (m x)`, `sFn x = unaryWord (S x)` with `1 ≤ S x`, and `eW` enumerates
`radixPack (2 ^ (m x + 1)) (U.map hcnt)` on EVERY packet `packQ (pairWord x (unaryWord (m x))) (encodeWordList U)`
of frontier size `U.length ≤ 2 * S x` with list size `≤ S x`, the solver recovers the EXACT count
`wordToNat (ch89GenericSolverW ... x) = hcnt []`! -/
theorem ch89_generic_solver_exact
    {eW : Word → Word} {packQ : Word → Word → Word} {evalLeaf : Word → Word → Bool}
    {mFn sFn : Word → Word} {x : Word} {m S : Nat}
    (hm_eq : mFn x = unaryWord m)
    (hs_eq : sFn x = unaryWord S)
    (hS_pos : 1 ≤ S)
    (hcnt : Word → Nat)
    (hcnt_le : ∀ u : Word, u.length ≤ m → hcnt u ≤ 2 ^ m)
    (hcnt_branch : ∀ u : Word, u.length < m →
      hcnt u = hcnt (u ++ [false]) + hcnt (u ++ [true]))
    (hcnt_leaf : ∀ u : Word, u.length = m → hcnt u = if evalLeaf x u then 1 else 0)
    (henum : ∀ U : List Word, U.length ≤ 2 * S → (∀ u ∈ U, u.length ≤ m) →
      let cands := decodeWordList (eW (packQ (pairWord x (unaryWord m)) (encodeWordList U)))
      cands.length ≤ S ∧
      ∃ w ∈ cands, wordToNat w = radixPack (2 ^ (m + 1)) (U.map hcnt)) :
    wordToNat (ch89GenericSolverW eW packQ evalLeaf mFn sFn x) = hcnt [] := by
  set mU := unaryWord m
  set sU := unaryWord S
  set ctx := pairWord x (pairWord mU sU)
  set trueRootW := natToWordLsb (m + 1) (hcnt [])
  have hroot_lt : hcnt [] < 2 ^ (m + 1) := by
    have h1 := hcnt_le [] (Nat.zero_le m)
    have h2 : 2 ^ m < 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := m); omega
    simpa using Nat.lt_of_le_of_lt h1 h2
  -- Base case `d = 0`
  have hbase : Ch89SemInv m S hcnt 0 (ch89InitStateW eW packQ x mU sU) := by
    obtain ⟨hlen0, w0, hw0_mem, hw0_val⟩ := henum [[]] (by simp; omega) (by simp)
    set cands0 := decodeWordList (eW (packQ (pairWord x mU) (encodeWordList [[]])))
    have htake0 : takeWordListW sU (eW (packQ (pairWord x mU) (encodeWordList [[]]))) =
        encodeWordList cands0 := by
      rw [takeWordListW_eq_encodeWordList, unaryWord_length, List.take_of_length_le hlen0]
    dsimp only [ch89InitStateW]
    rw [htake0, mapWordListW_encodeWordList]
    have hm1_eq : (true :: mU) = unaryWord (m + 1) := rfl
    let H0 : List (Word × List Word) := cands0.map fun cand =>
      let rW := padLsbW (unaryWord (m + 1)) cand
      (rW, [rW])
    refine ⟨[[]], H0, ?_, by simp; omega, by simp, by simpa [H0] using hlen0, ?_, ?_, ?_⟩
    · simp only [Nat.sub_zero, mU, hm1_eq]
      congr 2; unfold encodeHypList; simp [H0, List.map_map, Function.comp_def]
    · intro h hh
      rcases List.mem_map.mp hh with ⟨cand, _, rfl⟩
      refine ⟨rfl, fun v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      simp [padLsbW_length]
    · rw [List.mem_map]
      refine ⟨w0, hw0_mem, ?_⟩
      have hpad : padLsbW (unaryWord (m + 1)) w0 = trueRootW := by
        rw [padLsbW_eq_natToWordLsb, unaryWord_length, hw0_val]
        simp only [List.map_cons, List.map_nil, radixPack, Nat.mul_zero, Nat.add_zero]
        rw [Nat.mod_eq_of_lt hroot_lt]
      simp [hpad, trueRootW]
    · intro h₁ hh₁ h₂ hh₂ hne heq
      rcases List.mem_map.mp hh₁ with ⟨c₁, _, rfl⟩
      rcases List.mem_map.mp hh₂ with ⟨c₂, _, rfl⟩
      exact hne (List.cons.inj heq).1
  -- Run `m` rounds via induction
  have hrun : ∀ k ≤ m, Ch89SemInv m S hcnt k (Nat.repeat (fun st => ch89RoundStepW eW packQ st ctx) k
      (ch89InitStateW eW packQ x mU sU)) := by
    intro k; induction k with
    | zero => intro _; exact hbase
    | succ k ih =>
        intro hk
        exact ch89_semInv_step (by omega) hcnt_le hcnt_branch henum (ih (by omega))
  obtain ⟨U_fin, H_fin, hfin_eq, _, hUfin_m, _, _, htruth_fin, hsep_fin⟩ := hrun m (Nat.le_refl m)
  -- Final leaf matching recovers `trueRootW`
  dsimp only [ch89GenericSolverW]
  simp only [hm_eq, hs_eq]
  have hfin_eq' : Nat.repeat (fun st => ch89RoundStepW eW packQ st
        (pairWord x (pairWord (unaryWord m) (unaryWord S)))) (unaryWord m).length
        (ch89InitStateW eW packQ x (unaryWord m) (unaryWord S)) =
      pairWord (unaryWord (m - m)) (pairWord (encodeWordList U_fin) (encodeHypList H_fin)) := by
    simpa [ctx, mU, sU] using hfin_eq
  rw [hfin_eq', sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, mapWordListW_encodeWordList]
  have hleaf_eq : (U_fin.map fun u =>
      if evalLeaf x u then padLsbW (true :: mU) [true] else padLsbW (true :: mU) []) =
      U_fin.map fun u => natToWordLsb (m + 1) (hcnt u) := by
    refine List.map_congr_left fun u hu => ?_
    have hlu := hcnt_leaf u (hUfin_m u hu)
    rw [hlu]
    have hm1_eq : (true :: mU) = unaryWord (m + 1) := rfl
    rw [hm1_eq]
    cases evalLeaf x u with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, padLsbW_eq_natToWordLsb, unaryWord_length,
          wordToNat, Nat.zero_mod]
    | true =>
        simp only [↓reduceIte, padLsbW_eq_natToWordLsb, unaryWord_length]
        have h1lt : 1 < 2 ^ (m + 1) := by
          have := Nat.pow_pos (by decide : 0 < 2) (n := m); rw [Nat.pow_succ]; omega
        have hwn : wordToNat [true] = 1 := rfl
        rw [hwn, Nat.mod_eq_of_lt h1lt]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hleaf_eq]
  set leafVec := U_fin.map fun u => natToWordLsb (m + 1) (hcnt u)
  unfold encodeHypList
  rw [findWordListW_encodeWordList]
  have hfind_map : (H_fin.map fun h => pairWord h.1 (encodeWordList h.2)).find?
      (fun h => sndWord h == encodeWordList leafVec) =
      (H_fin.find? (fun h => encodeWordList h.2 == encodeWordList leafVec)).map
        (fun h => pairWord h.1 (encodeWordList h.2)) := by
    rw [List.find?_map]
    exact congrArg (Option.map _)
      (congrArg (fun p => H_fin.find? p) (funext fun h => by simp))
  rw [hfind_map]
  cases hf : H_fin.find? (fun h => encodeWordList h.2 == encodeWordList leafVec) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf (trueRootW, leafVec) htruth_fin
      simp at hnone
  | some h_ans =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [beq_iff_eq] at hpred
      have hvec : h_ans.2 = leafVec := by
        have := congrArg decodeWordList hpred
        simpa [decodeWordList_encodeWordList] using this
      have hroot : h_ans.1 = trueRootW := by
        by_contra hne
        exact hsep_fin h_ans hmem (trueRootW, leafVec) htruth_fin hne hvec
      simp only [Option.map_some, sndWord_pairWord, fstWord_pairWord, hroot, trueRootW]
      exact wordToNat_natToWordLsb (m + 1) _ hroot_lt

/-! ## Section 2: Sublinear, Logarithmic, and Constant-`k` `#P` Collapses -/

/-- Exact linear bit-length bound for the `#P` radix packet
`pairWord x (pairWord (unaryWord m) (encodeWordList U))`:
when `U.length ≤ 2 * S`, `1 ≤ S`, and every `u ∈ U` has `u.length ≤ m`, the total packet length
satisfies `pkt.length + 1 ≤ 9 * (x.length + m + 1) * S`. -/
theorem ch89_sharpP_packet_length_le (x : Word) (m S : Nat) (U : List Word)
    (hS : 1 ≤ S) (hU_len : U.length ≤ 2 * S) (hU_w : ∀ u ∈ U, u.length ≤ m) :
    (pairWord x (pairWord (unaryWord m) (encodeWordList U))).length + 1 ≤
      9 * (x.length + m + 1) * S := by
  have hU_enc := encodeWordList_length_le_of_bound (2 * S) m U hU_len hU_w
  rw [pairWord_length, pairWord_length, unaryWord_length]
  have h1 : 2 * x.length + (2 * m + 2 * S * (2 * m + 1) + 1) + 1 + 1 ≤
      9 * (x.length + m + 1) * S := by
    have hmul : 2 * x.length + 2 * m + 3 ≤ 3 * (x.length + m + 1) * S := by
      have : 2 * x.length + 2 * m + 3 ≤ 3 * (x.length + m + 1) := by omega
      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have hmul2 : 2 * S * (2 * m + 1) ≤ 6 * (x.length + m + 1) * S := by
      have : 2 * (2 * m + 1) ≤ 6 * (x.length + m + 1) := by omega
      calc 2 * S * (2 * m + 1) = 2 * (2 * m + 1) * S := by ring
        _ ≤ 6 * (x.length + m + 1) * S := Nat.mul_le_mul_right S this
    linarith
  omega

/-- **Sublinear Packing Fixed-Point Lemma (`ch89_sublinear_packing_beats_bound`):**
Whenever `a < b` and `∀ N, (k N) ^ b ≤ c * (N + 1) ^ a`, choosing the polynomial frontier cap
`S := (c + 1) * (9 * n + 1) ^ a` guarantees `k N ≤ S` for EVERY packet of length `N` satisfying
`N + 1 ≤ 9 * n * S`! This single pure-`Nat` inequality drives the `O(n^{1 - ε})` collapse for
ALL rational `ε = (b - a) / b > 0`. -/
theorem ch89_sublinear_packing_beats_bound {k : Nat → Nat} {a b c n N : Nat}
    (hab : a < b) (hk : ∀ M, k M ^ b ≤ c * (M + 1) ^ a)
    (hN : N + 1 ≤ 9 * n * ((c + 1) * (9 * n + 1) ^ a)) :
    k N ≤ (c + 1) * (9 * n + 1) ^ a := by
  set S := (c + 1) * (9 * n + 1) ^ a
  have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _))
  have h9n : 9 * n ≤ 9 * n + 1 := Nat.le_succ _
  have hpow_le : k N ^ b ≤ S ^ b := by
    calc k N ^ b
        ≤ c * (N + 1) ^ a := hk N
      _ ≤ c * (9 * n * S) ^ a := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN a)
      _ ≤ (c + 1) * ((9 * n + 1) * S) ^ a :=
          Nat.mul_le_mul (Nat.le_succ c)
            (Nat.pow_le_pow_left (Nat.mul_le_mul_right S h9n) a)
      _ = (c + 1) * ((9 * n + 1) ^ a * S ^ a) := by rw [Nat.mul_pow]
      _ = S * S ^ a := by dsimp only [S]; ring
      _ = S ^ (a + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ S ^ b := Nat.pow_le_pow_right hS_pos hab
  by_contra hgt
  have hlt : S < k N := by omega
  have hb_pos : 0 < b := by omega
  have hpow_lt : S ^ b < k N ^ b := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Helper: polynomial-time unary evaluation of `(c + 1) * (9 * (x.length + q.eval x.length + 1) + 1) ^ a`. -/
private theorem core_unaryPolyCap (q : PolyExpr) (c a : Nat) :
    CorePolyTimeFn (fun x : Word =>
      unaryWord ((c + 1) * (9 * (x.length + q.eval x.length + 1) + 1) ^ a)) := by
  let pBase : PolyExpr := .add (.mul (.const 9) (.add .var (.add q (.const 1)))) (.const 1)
  let pCap : PolyExpr := .mul (.const (c + 1)) (pBase.pow a)
  refine (core_polyExpr_unary pCap).of_eq fun x => ?_
  simp only [pCap, PolyExpr.eval, PolyExpr.eval_pow, pBase, Nat.add_assoc]

/-- **Cai–Hemachandra (1989) Main Sublinear `#P` Collapse Theorem (`ch89_sublinear_enumerable_sharpP_implies_fp`):**
For ANY rational exponent `a / b < 1` (`a < b`, i.e., `k(N) = O(N^{1 - ε})` for `ε = (b - a)/b > 0`),
if every function in `#P` is `k`-enumerable with `k(N)^b ≤ c * (N + 1)^a`, then **`#P = FP`**
(`∀ f, InSharpP f → InFP f`)! -/
theorem ch89_sublinear_enumerable_sharpP_implies_fp {k : Nat → Nat} {a b c : Nat}
    (hab : a < b) (hk : ∀ N, k N ^ b ≤ c * (N + 1) ^ a)
    (henumAll : ∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) :
    ∀ f : Word → Nat, InSharpP f → InFP f := by
  intro f ⟨q, V, hV, hf⟩
  obtain ⟨eW, heW, hspec_e⟩ := henumAll (packedPrefixCount V) (ch89_sharpP_radix_tuple_pack hV)
  let packQ : Word → Word → Word := fun xm usW => pairWord (fstWord xm) (pairWord (sndWord xm) usW)
  let evalLeaf : Word → Word → Bool := fun x u => V (pairWord x u)
  let mFn : Word → Word := fun x => unaryWord (q.eval x.length)
  let sFn : Word → Word := fun x =>
    unaryWord ((c + 1) * (9 * (x.length + q.eval x.length + 1) + 1) ^ a)
  have hpackQ : CorePolyTimeFn (fun p => packQ (fstWord p) (sndWord p)) :=
    core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd)
  have heval : CorePolyTimeFn (fun p => [evalLeaf (fstWord p) (sndWord p)]) :=
    core_comp ((inP_iff_corePolyTimeFn V).mp hV) (core_pair core_fst core_snd)
  have hsolver := core_ch89GenericSolverW heW hpackQ heval (core_polyExpr_unary q)
    (core_unaryPolyCap q c a)
  rw [inFP_iff_corePolyTimeFn]
  refine ⟨ch89GenericSolverW eW packQ evalLeaf mFn sFn, hsolver, fun x => ?_⟩
  set m := q.eval x.length
  set n := x.length + m + 1
  set S := (c + 1) * (9 * n + 1) ^ a
  have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _))
  have hexact := ch89_generic_solver_exact (eW := eW) (packQ := packQ) (evalLeaf := evalLeaf)
    (mFn := mFn) (sFn := sFn) (x := x) (m := m) (S := S) rfl rfl hS_pos
    (fun u => prefixCount V x u m)
    (fun u _ => le_trans (prefixCount_le V x u m)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    (fun u hu => prefixCount_branch V x u m hu)
    (fun u hu => prefixCount_leaf V x u m hu)
    (fun U hU_len hU_w => by
      set pkt := pairWord x (pairWord (unaryWord m) (encodeWordList U))
      have hpkt_eq : packQ (pairWord x (unaryWord m)) (encodeWordList U) = pkt := by
        simp [packQ, pkt]
      rw [hpkt_eq]
      obtain ⟨hcard, hmem⟩ := hspec_e pkt
      have hpkt_len : pkt.length + 1 ≤ 9 * n * S :=
        ch89_sharpP_packet_length_le x m S U hS_pos hU_len hU_w
      have hk_le : k pkt.length ≤ S :=
        ch89_sublinear_packing_beats_bound hab hk hpkt_len
      have hlen_le : (decodeWordList (eW pkt)).length ≤ S := by
        have hlen_dec : (decodeNatList (eW pkt)).length = (decodeWordList (eW pkt)).length := by
          simp [decodeNatList]
        omega
      refine ⟨hlen_le, ?_⟩
      rw [packedPrefixCount_eq V x m U hU_w] at hmem
      rcases List.mem_map.mp hmem with ⟨w, hw_mem, hw_val⟩
      exact ⟨w, hw_mem, hw_val⟩)
  rw [hexact, prefixCount_nil, hf x]; rfl

/-- Pure-`Nat` inequality: `(Nat.log 2 (N + 2) + 1) ^ 2 ≤ 4 * (N + 2)` for all `N : Nat`,
converting logarithmic `k(N) = c * (Nat.log 2 (N + 2) + 1)` into sublinear `a = 1 < b = 2`. -/
theorem nat_log_sq_le_linear (N : Nat) :
    (Nat.log 2 (N + 2) + 1) ^ 2 ≤ 4 * (N + 2) := by
  have haux : ∀ k : Nat, (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
            cases k' with
            | zero => decide
            | succ k'' =>
                have h2 : 2 * (k'' + 3) ^ 2 ≤ 2 * (4 * 2 ^ (k'' + 2)) :=
                  Nat.mul_le_mul_left 2 ih
                have hsq : (k'' + 4) ^ 2 ≤ 2 * (k'' + 3) ^ 2 := by
                  have : (k'' + 4) ^ 2 + (k'' * k'' + 4 * k'' + 2) = 2 * (k'' + 3) ^ 2 := by ring
                  omega
                have hpow : 4 * 2 ^ (k'' + 3) = 2 * (4 * 2 ^ (k'' + 2)) := by
                  rw [Nat.pow_succ]; ring
                exact le_trans hsq (by rw [hpow]; exact h2)
  have hlog : 2 ^ Nat.log 2 (N + 2) ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
  exact le_trans (haux (Nat.log 2 (N + 2))) (Nat.mul_le_mul_left 4 hlog)

/-- **Cai–Hemachandra (1989) `O(log n)`-Enumerable `#P` Collapse Theorem
(`ch89_log_enumerable_sharpP_implies_fp`):**
If every function in `#P` is `O(log n)`-enumerable (`k(N) ≤ c * (Nat.log 2 (N + 2) + 1)`),
then **`#P = FP`**! -/
theorem ch89_log_enumerable_sharpP_implies_fp {k : Nat → Nat} {c : Nat}
    (hk : ∀ N, k N ≤ c * (Nat.log 2 (N + 2) + 1))
    (henumAll : ∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) :
    ∀ f : Word → Nat, InSharpP f → InFP f := by
  refine ch89_sublinear_enumerable_sharpP_implies_fp (a := 1) (b := 2) (c := 8 * c ^ 2)
    (by decide) (fun N => ?_) henumAll
  have h1 : k N ^ 2 ≤ (c * (Nat.log 2 (N + 2) + 1)) ^ 2 := Nat.pow_le_pow_left (hk N) 2
  have h2 := nat_log_sq_le_linear N
  have h3 : N + 2 ≤ 2 * (N + 1) := by omega
  calc k N ^ 2
      ≤ (c * (Nat.log 2 (N + 2) + 1)) ^ 2 := h1
    _ = c ^ 2 * (Nat.log 2 (N + 2) + 1) ^ 2 := Nat.mul_pow _ _ _
    _ ≤ c ^ 2 * (4 * (N + 2)) := Nat.mul_le_mul_left _ h2
    _ ≤ c ^ 2 * (4 * (2 * (N + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 8 * c ^ 2 * (N + 1) ^ 1 := by rw [pow_one]; ring

/-- **Cai–Hemachandra (1989) Constant-`k` `#P` Collapse Theorem
(`ch89_const_enumerable_sharpP_implies_fp`):**
For any constant `k : Nat`, if every function in `#P` is `k`-enumerable, then **`#P = FP`**! -/
theorem ch89_const_enumerable_sharpP_implies_fp (k : Nat)
    (henumAll : ∀ g : Word → Nat, InSharpP g → IsKEnumerable g (fun _ => k)) :
    ∀ f : Word → Nat, InSharpP f → InFP f :=
  ch89_sublinear_enumerable_sharpP_implies_fp (a := 0) (b := 1) (c := k) (by decide)
    (fun _ => by simp) henumAll

/-- Helper: MSB-first Horner remainder `wordToNat w % m` in unary for fixed modulus `m ≥ 2`. -/
def modConstW (m : Nat) (w : Word) : Word :=
  w.reverse.foldl
    (fun rU bit =>
      let r2 := rU ++ rU ++ (if bit then [true] else [])
      if unaryLeW (unaryWord m) r2 then dropUnaryW (unaryWord m) r2 else r2)
    []

/-- Exact arithmetic specification of `modConstW m w` for `m ≥ 2`:
`(modConstW m w).length = wordToNat w % m`. -/
theorem modConstW_length {m : Nat} (hm : 2 ≤ m) (w : Word) :
    (modConstW m w).length = wordToNat w % m := by
  have aux : ∀ (bs : Word) (r : Nat), r < m →
      (bs.foldl
        (fun rU bit =>
          let r2 := rU ++ rU ++ (if bit then [true] else [])
          if unaryLeW (unaryWord m) r2 then dropUnaryW (unaryWord m) r2 else r2)
        (unaryWord r)).length =
      (r * 2 ^ bs.length + wordToNat bs.reverse) % m := by
    intro bs; induction bs with
    | nil =>
        intro r hr
        simp [wordToNat, Nat.mod_eq_of_lt hr]
    | cons bit bs ih =>
        intro r hr
        simp only [List.foldl_cons, List.length_cons, List.reverse_cons]
        set r2 := unaryWord r ++ unaryWord r ++ (if bit then [true] else [])
        have hr2_len : r2.length = 2 * r + (if bit then 1 else 0) := by
          cases bit <;> simp [r2] <;> omega
        have hr2_unary : r2 = unaryWord r2.length := by
          cases bit with
          | false =>
              simp only [r2, Bool.false_eq_true, ↓reduceIte, List.append_nil, unaryWord,
                ← List.replicate_add, List.length_replicate]
          | true =>
              simp only [r2, ↓reduceIte, unaryWord]
              have h1 : List.replicate r true ++ List.replicate r true ++ [true] =
                  List.replicate (r + r + 1) true := by
                rw [← List.replicate_add, show [true] = List.replicate 1 true from rfl,
                  ← List.replicate_add]
              rw [h1, List.length_replicate]
        have hr2_lt : r2.length < 2 * m := by rw [hr2_len]; cases bit <;> simp <;> omega
        set r' := r2.length % m
        have hr'_lt : r' < m := Nat.mod_lt _ (by omega)
        have hstep_eq : (if unaryLeW (unaryWord m) r2 then dropUnaryW (unaryWord m) r2 else r2) =
            unaryWord r' := by
          rw [unaryLeW_eq, unaryWord_length]
          by_cases hle : m ≤ r2.length
          · simp only [decide_eq_true hle, ↓reduceIte, dropUnaryW_eq, unaryWord_length]
            rw [hr2_unary]
            have hdrop : (unaryWord r2.length).drop m = unaryWord (r2.length - m) := by
              simp [unaryWord, List.drop_replicate]
            rw [hdrop]
            congr 1
            have : r2.length % m = r2.length - m := by
              have h1 := Nat.mod_eq_sub_mod hle
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            exact this.symm
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
            rw [hr2_unary]
            congr 1
            exact (Nat.mod_eq_of_lt (by omega)).symm
        rw [hstep_eq, ih r' hr'_lt]
        have happ : ∀ (xs : Word) (b : Bool),
            wordToNat (xs ++ [b]) = wordToNat xs + (if b then 1 else 0) * 2 ^ xs.length := by
          intro xs b; induction xs with
          | nil => cases b <;> simp [wordToNat]
          | cons a as iha =>
              simp only [List.cons_append, List.length_cons, wordToNat, iha, Nat.pow_succ]
              cases a <;> cases b <;> ring
        rw [happ, List.length_reverse]
        have hmod_r' : r' % m = (2 * r + if bit then 1 else 0) % m := by
          simp [r', hr2_len]
        have hcong : (r' * 2 ^ bs.length + wordToNat bs.reverse) % m =
            ((2 * r + (if bit then 1 else 0)) * 2 ^ bs.length + wordToNat bs.reverse) % m := by
          rw [Nat.add_mod, Nat.mul_mod, hmod_r', ← Nat.mul_mod, ← Nat.add_mod]
        rw [hcong]
        congr 1
        rw [Nat.pow_succ]
        ring
  unfold modConstW
  have h := aux w.reverse 0 (by omega)
  simpa [unaryWord] using h

/-- Word reversal is computable in `CorePolyTimeFn`. -/
private theorem core_reverseW {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => (wFn u).reverse) := by
  rcases hw with ⟨ww⟩
  let stepRev : Word → Word → Word := fun st _ =>
    let rem := fstWord st
    let acc := sndWord st
    if rem.isEmpty then st else pairWord rem.tail (rem.headD false :: acc)
  have hrem := core_fst_of (core_fst_of core_snd)
  have hacc := core_snd_of (core_fst_of core_snd)
  have hstep : CorePolyTimeFn (fun p => stepRev (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_headD_false hrem) (core_consBit_of hacc true)
          (core_consBit_of hacc false)))).of_eq fun p => by
      dsimp only [stepRev]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b bs => cases b <;> rfl
  have hrep : ∀ (rem acc : Word),
      Nat.repeat (fun st => stepRev st rem) rem.length (pairWord rem acc) =
        pairWord [] (rem.reverse ++ acc) := by
    intro rem; induction rem with
    | nil => intro acc; simp [Nat.repeat]
    | cons b bs ih =>
        intro acc
        have hstep_n : ∀ (f : Word → Word) (n : Nat) (a : Word),
            Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
          intro f n; induction n with
          | zero => intro _; rfl
          | succ k ih' => intro a; exact congrArg f (ih' a)
        rw [List.length_cons, hstep_n]
        have h1 : stepRev (pairWord (b :: bs) acc) (b :: bs) = pairWord bs (b :: acc) := by
          simp [stepRev]
        have h2 : (fun st => stepRev st (b :: bs)) = (fun st => stepRev st bs) := rfl
        rw [h1, h2, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]
  have hloop := core_loopN_bounded ⟨ww⟩ (core_pair ⟨ww⟩ (core_const [])) hstep
    (fun u st => ∃ rem acc, st = pairWord rem acc ∧ rem.length + acc.length ≤ (wFn u).length)
    (2 * ww.coeff + 1) ww.deg
    (fun u => ⟨wFn u, [], rfl, by simp⟩)
    (fun u st ⟨rem, acc, hst_eq, hlen⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.pow_pos (Nat.succ_pos _)
      have hw_le := ww.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], acc, by simp [stepRev], hlen⟩
      | cons b bs =>
          refine ⟨bs, b :: acc, by simp [stepRev], ?_⟩
          simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    have h := hrep (wFn u) []
    simp only [List.append_nil] at h
    rw [h, sndWord_pairWord]

/-- `modConstW m` is computable in `CorePolyTimeFn` for every `m ≥ 2`. -/
theorem core_modConstW {m : Nat} (hm : 2 ≤ m) {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => modConstW m (wFn u)) := by
  have hrev := core_reverseW hw
  have hbit := core_headD_false core_fst
  have hacc := core_fst_of core_snd
  have hr2 := core_append (core_append hacc hacc)
    (core_iteBool hbit (core_const [true]) (core_const []))
  have hstep : CorePolyTimeFn (fun p =>
      let bit := (fstWord p).headD false
      let rU := fstWord (sndWord p)
      let r2 := rU ++ rU ++ (if bit then [true] else [])
      if unaryLeW (unaryWord m) r2 then dropUnaryW (unaryWord m) r2 else r2) :=
    core_iteBool (core_unaryLeW (core_const (unaryWord m)) hr2)
      (core_dropUnaryW (core_const (unaryWord m)) hr2) hr2
  refine (core_loopBits_bounded hrev (core_const []) hstep
    (fun _ acc => acc.length < m) m 0
    (fun _ => by simp; omega)
    (fun _ bit acc hlt => ?_)).of_eq fun _ => rfl
  refine ⟨by rw [pow_zero, Nat.mul_one]; omega, ?_⟩
  dsimp only
  set r2 := acc ++ acc ++ (if bit then [true] else [])
  have hr2_len : r2.length ≤ 2 * acc.length + 1 := by
    cases bit <;> simp [r2] <;> omega
  rw [unaryLeW_eq, unaryWord_length]
  by_cases hle : m ≤ r2.length
  · simp only [decide_eq_true hle, ↓reduceIte, dropUnaryW_eq, unaryWord_length, List.length_drop]
    omega
  · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Any `InPP` language drops into `InP` as soon as `#P = FP`. -/
theorem ch89_sharpP_eq_fp_implies_pp_eq_p
    (hfp : ∀ f : Word → Nat, InSharpP f → InFP f) :
    ∀ L : Lang, InPP L → InP L := by
  intro L ⟨q, V, hV, hL⟩
  obtain ⟨g, hg, hspec⟩ := (inFP_iff_corePolyTimeFn _).mp (hfp (sharpCount V q) ⟨q, V, hV, fun _ => rfl⟩)
  rw [inP_iff_corePolyTimeFn]
  have h2c : CorePolyTimeFn (fun x => false :: g x) := core_consBit_of hg false
  have hrepF : CorePolyTimeFn (fun x => List.replicate (q.eval x.length) false) :=
    (core_replicateFalse (core_polyExpr_unary q)).of_eq fun x => by simp
  have hpow : CorePolyTimeFn (fun x => List.replicate (q.eval x.length) false ++ [true]) :=
    core_append hrepF (core_const [true])
  have hbU : CorePolyTimeFn (fun x => (false :: g x) ++ (true :: unaryWord (q.eval x.length))) :=
    core_append h2c (core_consBit_of (core_polyExpr_unary q) true)
  have hle := core_bvLe (core_padLsbW hbU h2c) (core_padLsbW hbU hpow)
    (fun x => by simp [padLsbW_length])
  refine (core_notBool hle).of_eq fun x => ?_
  congr 1
  set bU := (false :: g x) ++ (true :: unaryWord (q.eval x.length))
  have hlen1 : (padLsbW bU (false :: g x)).length = bU.length := padLsbW_length _ _
  have hlen2 : (padLsbW bU (List.replicate (q.eval x.length) false ++ [true])).length = bU.length :=
    padLsbW_length _ _
  have hwn_2c : wordToNat (false :: g x) = 2 * sharpCount V q x := by
    simp [wordToNat, hspec x]
  have hwn_pow : wordToNat (List.replicate (q.eval x.length) false ++ [true]) = 2 ^ (q.eval x.length) := by
    induction (q.eval x.length) with
    | zero => rfl
    | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, wordToNat, ih, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_add, Nat.pow_succ]
        ring
  have hwn_lt : ∀ w : Word, wordToNat w < 2 ^ w.length := by
    intro w; induction w with
    | nil => simp [wordToNat]
    | cons b bs ih =>
        simp only [wordToNat, List.length_cons, Nat.pow_succ]
        cases b <;> simp <;> omega
  have hpad_eq : ∀ w : Word, w.length ≤ bU.length → wordToNat (padLsbW bU w) = wordToNat w := by
    intro w hw
    have hlt : wordToNat w < 2 ^ bU.length :=
      Nat.lt_of_lt_of_le (hwn_lt w) (Nat.pow_le_pow_right (by decide) hw)
    rw [padLsbW_eq_natToWordLsb, Nat.mod_eq_of_lt hlt, wordToNat_natToWordLsb _ _ hlt]
  have h1 := hpad_eq (false :: g x) (by simp [bU])
  have h2 := hpad_eq (List.replicate (q.eval x.length) false ++ [true]) (by simp [bU]; omega)
  have hbv := bvLe_iff (hlen1.trans hlen2.symm)
  rw [h1, h2, hwn_2c, hwn_pow] at hbv
  apply Bool.eq_iff_iff.mpr
  rw [hL x, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hbv]
  omega

/-- Any `InModP m` language (`m ≥ 2`) drops into `InP` as soon as `#P = FP`. -/
theorem ch89_sharpP_eq_fp_implies_modP_eq_p
    (hfp : ∀ f : Word → Nat, InSharpP f → InFP f) :
    ∀ m ≥ 2, ∀ L : Lang, InModP m L → InP L := by
  intro m hm L ⟨f, hf, hL⟩
  obtain ⟨g, hg, hspec⟩ := (inFP_iff_corePolyTimeFn f).mp (hfp f hf)
  rw [inP_iff_corePolyTimeFn]
  refine (core_notBool (core_isNil_of (core_modConstW hm hg))).of_eq fun x => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hml := modConstW_length hm (g x)
  rw [hspec x] at hml
  rw [hL x]
  cases h : modConstW m (g x) with
  | nil =>
      rw [h, List.length_nil] at hml
      simp [hml.symm]
  | cons _ _ =>
      rw [h, List.length_cons] at hml
      simp only [List.isEmpty_cons, Bool.not_false, true_iff]
      omega

/-- **Full Structural Counting-Class Collapse Corollary (`ch89_const_enum_implies_pp_and_np_eq_p`):**
If every function in `#P` is `O(n^{1 - ε})`-enumerable (in particular, `O(log n)`- or constant-`k`-enumerable),
then `#P = FP`, `PP = P`, `NP = P`, `UP = P`, and `Mod_m P = P` for every `m ≥ 2`! -/
theorem ch89_const_enum_implies_pp_and_np_eq_p {k : Nat → Nat} {a b c : Nat}
    (hab : a < b) (hk : ∀ N, k N ^ b ≤ c * (N + 1) ^ a)
    (henumAll : ∀ g : Word → Nat, InSharpP g → IsKEnumerable g k) :
    (∀ f : Word → Nat, InSharpP f → InFP f) ∧
    (∀ L : Lang, InPP L → InP L) ∧
    (∀ L : Lang, InNP L → InP L) ∧
    (∀ L : Lang, InUP L → InP L) ∧
    (∀ m ≥ 2, ∀ L : Lang, InModP m L → InP L) := by
  have hfp := ch89_sublinear_enumerable_sharpP_implies_fp hab hk henumAll
  have hpp := ch89_sharpP_eq_fp_implies_pp_eq_p hfp
  have hnp : ∀ L : Lang, InNP L → InP L := fun L hL => hpp L (inNP_subset_pp hL)
  have hup : ∀ L : Lang, InUP L → InP L := fun L hL => hnp L (inUP_subset_np hL)
  have hmod := ch89_sharpP_eq_fp_implies_modP_eq_p hfp
  exact ⟨hfp, hpp, hnp, hup, hmod⟩

/-! ## Section 3: Direct `#SAT` Monotone-Selector Packing and `#SAT`-Only Collapses

Using `packSatFormulaBody`, `countSat_packSatFormulaBody`, and `isValidFormulaW` from
`PNP.CH89EnumerativeCountingAndSharpPCore`, we construct the word-level `CorePolyTimeFn` packer
`packSatPrefixesW` and prove Cai–Hemachandra collapses from enumerability of `#SAT` *alone*
(without assuming `k`-enumerability for all of `#P`). -/

/-- Word-level monotone-selector `#SAT` packer: compiles `xs` (encoded `Formula m`) and an
`encodeWordList`-packed prefix list `usW` into a single encoded formula matching
`encodeFormula (packSatFormulaBody f us hr)` (or `encodeFormula (.falsum : Formula 0)` if `us = []`). -/
def packSatPrefixesW (xs usW : Word) : Word :=
  let nU := leadingTrues xs
  let body := (dropUnaryW nU xs).tail
  let rU := countWordListW usW
  if rU.isEmpty then [false, false, false]
  else
    let m1U := true :: nU
    let totNU := nU ++ rU ++ unaryWord (rU.length * m1U.length)
    let monoTail := mapWordListW
      (fun tU nU' => encImpW (encVarW (nU' ++ true :: tU)) (encVarW (nU' ++ tU)))
      (rangeUnaryW rU.tail) nU
    let monoW := encConjListW (pairWord (encVarW nU) monoTail)
    let scaleList := flatMapWordListW
      (fun tU ctxS =>
        let nU' := fstWord ctxS
        let rU' := fstWord (sndWord ctxS)
        let m1U' := sndWord (sndWord ctxS)
        let base := nU' ++ rU' ++ unaryWord (tU.length * m1U'.length)
        mapWordListW
          (fun jU ctxJ =>
            let tU' := fstWord ctxJ
            let nU'' := fstWord (sndWord ctxJ)
            let base' := sndWord (sndWord ctxJ)
            if tU'.isEmpty then encNegW (encVarW (base' ++ jU))
            else encImpW (encVarW (base' ++ jU)) (encVarW (nU'' ++ tU')))
          (rangeUnaryW m1U') (pairWord tU (pairWord nU' base)))
      (rangeUnaryW rU) (pairWord nU (pairWord rU m1U))
    let scaleW := encConjListW scaleList
    let prefList := flatMapWordListW
      (fun iU ctxP =>
        let nU' := fstWord ctxP
        let rU' := fstWord (sndWord ctxP)
        let usW' := sndWord (sndWord ctxP)
        let u := getElemUnaryW usW' iU
        let uTrim := takeUnaryW nU' u
        let isBlk :=
          if unaryLeW rU' (true :: iU) then encVarW (nU' ++ iU)
          else encConjW (encVarW (nU' ++ iU)) (encNegW (encVarW (nU' ++ true :: iU)))
        mapWordListW
          (fun pU ctxJ =>
            let u' := fstWord ctxJ
            let blk := sndWord ctxJ
            let bit := (dropUnaryW pU u').headD false
            let litW := if bit then encVarW pU else encNegW (encVarW pU)
            encImpW blk litW)
          (rangeUnaryW uTrim) (pairWord uTrim isBlk))
      (rangeUnaryW rU) (pairWord nU (pairWord rU usW))
    let prefW := encConjListW prefList
    totNU ++ [false] ++ encConjW body (encConjW monoW (encConjW scaleW prefW))

/-- `packSatPrefixesW` is computable in `CorePolyTimeFn`. -/
theorem core_packSatPrefixesW :
    CorePolyTimeFn (fun p => packSatPrefixesW (fstWord p) (sndWord p)) := by
  have hEncVar : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun q => encVarW (f q)) :=
    fun hf => core_append (core_append (core_const [true, true, true]) hf) (core_const [false])
  have hEncNeg : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun q => encNegW (f q)) :=
    fun hf => core_append (core_const [false, true]) hf
  have hEncConj : ∀ {f g : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn g →
      CorePolyTimeFn (fun q => encConjW (f q) (g q)) :=
    fun hf hg => core_append (core_append (core_const [true, false]) hf) hg
  have hEncImp : ∀ {f g : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn g →
      CorePolyTimeFn (fun q => encImpW (f q) (g q)) :=
    fun hf hg => hEncNeg (hEncConj hf (hEncNeg hg))
  have hxs := core_fst; have husW := core_snd
  have hnU := core_leadingTrues hxs
  have hbody := core_tailW_of (core_dropUnaryW hnU hxs)
  have hrU := core_countWordListW husW
  have hm1U := core_consBit_of hnU true
  have htotNU := core_append (core_append hnU hrU) (core_unaryLenMul hrU hm1U)
  have hmonoElem : CorePolyTimeFn (fun q =>
      encImpW (encVarW (sndWord q ++ true :: fstWord q)) (encVarW (sndWord q ++ fstWord q))) :=
    hEncImp (hEncVar (core_append core_snd (core_consBit_of core_fst true)))
      (hEncVar (core_append core_snd core_fst))
  have hmonoW := core_encConjListW (core_pair (hEncVar hnU)
    (core_mapWordListW_auto
      (f := fun tU nU' => encImpW (encVarW (nU' ++ true :: tU)) (encVarW (nU' ++ tU)))
      (core_rangeUnaryW (core_tailW_of hrU)) hnU hmonoElem))
  have hscaleInnerElem : CorePolyTimeFn (fun q =>
      let jU := fstWord q; let ctxJ := sndWord q
      let tU' := fstWord ctxJ; let nU'' := fstWord (sndWord ctxJ); let base' := sndWord (sndWord ctxJ)
      if tU'.isEmpty then encNegW (encVarW (base' ++ jU))
      else encImpW (encVarW (base' ++ jU)) (encVarW (nU'' ++ tU'))) :=
    core_iteBool (core_isNil_of (core_fst_of core_snd))
      (hEncNeg (hEncVar (core_append (core_snd_of (core_snd_of core_snd)) core_fst)))
      (hEncImp (hEncVar (core_append (core_snd_of (core_snd_of core_snd)) core_fst))
        (hEncVar (core_append (core_fst_of (core_snd_of core_snd)) (core_fst_of core_snd))))
  let scaleF : Word → Word → Word := fun tU ctxS =>
    let nU' := fstWord ctxS; let rU' := fstWord (sndWord ctxS); let m1U' := sndWord (sndWord ctxS)
    let base := nU' ++ rU' ++ unaryWord (tU.length * m1U'.length)
    mapWordListW
      (fun jU ctxJ =>
        let tU' := fstWord ctxJ; let nU'' := fstWord (sndWord ctxJ); let base' := sndWord (sndWord ctxJ)
        if tU'.isEmpty then encNegW (encVarW (base' ++ jU))
        else encImpW (encVarW (base' ++ jU)) (encVarW (nU'' ++ tU')))
      (rangeUnaryW m1U') (pairWord tU (pairWord nU' base))
  have hscaleOuter : CorePolyTimeFn (fun q => scaleF (fstWord q) (sndWord q)) := by
    have hbase := core_append (core_append (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd)))
      (core_unaryLenMul core_fst (core_snd_of (core_snd_of core_snd)))
    exact core_mapWordListW_auto (core_rangeUnaryW (core_snd_of (core_snd_of core_snd)))
      (core_pair core_fst (core_pair (core_fst_of core_snd) hbase)) hscaleInnerElem
  have hscaleW := core_encConjListW (core_flatMapWordListW_auto (core_rangeUnaryW hrU)
    (core_pair hnU (core_pair hrU hm1U)) hscaleOuter)
  have hprefInnerElem : CorePolyTimeFn (fun q =>
      let pU := fstWord q; let ctxJ := sndWord q
      let u' := fstWord ctxJ; let blk := sndWord ctxJ
      let bit := (dropUnaryW pU u').headD false
      let litW := if bit then encVarW pU else encNegW (encVarW pU)
      encImpW blk litW) :=
    hEncImp (core_snd_of core_snd)
      (core_iteBool (core_headD_false (core_dropUnaryW core_fst (core_fst_of core_snd)))
        (hEncVar core_fst) (hEncNeg (hEncVar core_fst)))
  let prefF : Word → Word → Word := fun iU ctxP =>
    let nU' := fstWord ctxP; let rU' := fstWord (sndWord ctxP); let usW' := sndWord (sndWord ctxP)
    let u := getElemUnaryW usW' iU
    let uTrim := takeUnaryW nU' u
    let isBlk :=
      if unaryLeW rU' (true :: iU) then encVarW (nU' ++ iU)
      else encConjW (encVarW (nU' ++ iU)) (encNegW (encVarW (nU' ++ true :: iU)))
    mapWordListW
      (fun pU ctxJ =>
        let u' := fstWord ctxJ; let blk := sndWord ctxJ
        let bit := (dropUnaryW pU u').headD false
        let litW := if bit then encVarW pU else encNegW (encVarW pU)
        encImpW blk litW)
      (rangeUnaryW uTrim) (pairWord uTrim isBlk)
  have hprefOuter : CorePolyTimeFn (fun q => prefF (fstWord q) (sndWord q)) := by
    have hu := core_getElemUnaryW (core_snd_of (core_snd_of core_snd)) core_fst
    have huTrim := core_takeUnaryW (core_fst_of core_snd) hu
    have hisBlk := core_iteBool
      (core_unaryLeW (core_fst_of (core_snd_of core_snd)) (core_consBit_of core_fst true))
      (hEncVar (core_append (core_fst_of core_snd) core_fst))
      (hEncConj (hEncVar (core_append (core_fst_of core_snd) core_fst))
        (hEncNeg (hEncVar (core_append (core_fst_of core_snd) (core_consBit_of core_fst true)))))
    exact core_mapWordListW_auto (core_rangeUnaryW huTrim) (core_pair huTrim hisBlk) hprefInnerElem
  have hprefW := core_encConjListW (core_flatMapWordListW_auto (core_rangeUnaryW hrU)
    (core_pair hnU (core_pair hrU husW)) hprefOuter)
  exact (core_iteBool (core_isNil_of hrU) (core_const [false, false, false])
    (core_append (core_append htotNU (core_const [false]))
      (hEncConj hbody (hEncConj hmonoW (hEncConj hscaleW hprefW))))).of_eq fun _ => rfl

/-- Exact syntactic correspondence: `packSatPrefixesW (encodeFormula f) (encodeWordList us)`
equals `encodeFormula (packSatFormulaBody f us hr)` for any nonempty `us` (and
`encodeFormula (.falsum : Formula 0)` when `us = []`). -/
theorem packSatPrefixesW_eq_encodeFormula {m : Nat} (f : Formula m) (us : List Word) :
    (us = [] → packSatPrefixesW (encodeFormula f) (encodeWordList us) =
      encodeFormula (.falsum : Formula 0)) ∧
    (∀ hr : 1 ≤ us.length, packSatPrefixesW (encodeFormula f) (encodeWordList us) =
      encodeFormula (packSatFormulaBody f us hr)) := by
  have hlead : leadingTrues (encodeFormula f) = unaryWord m := by
    have aux : ∀ k rest, leadingTrues (List.replicate k true ++ false :: rest) = List.replicate k true := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro rest
          simp only [List.replicate_succ, List.cons_append, leadingTrues]
          exact congrArg _ (ih rest)
    simpa [encodeFormula, SATCertificate.unary, unaryWord, List.append_assoc] using aux m (encodeBody f)
  have hdrop : (dropUnaryW (unaryWord m) (encodeFormula f)).tail = encodeBody f := by
    rw [dropUnaryW_eq, unaryWord_length]
    simp [encodeFormula, SATCertificate.unary, List.append_assoc]
  have hvar : ∀ {N : Nat} (k : Nat) (hk : k < N),
      encVarW (unaryWord k) = encodeBody (.var (⟨k, hk⟩ : Fin N)) := by
    intro _ k _; simp [encVarW, encodeBody, SATCertificate.unary, unaryWord]
  have huadd : ∀ a b : Nat, unaryWord a ++ unaryWord b = unaryWord (a + b) := by
    intro a b; simp [unaryWord]
  have hucons : ∀ k : Nat, true :: unaryWord k = unaryWord (k + 1) := fun _ => rfl
  have hfm : ∀ (l : List Nat) (g : Nat → List Word),
      (l.attach.flatMap fun x => g x.val) = l.flatMap g := by
    intro l g; induction l with
    | nil => rfl
    | cons a as ih => simp [List.attach_cons, List.flatMap_map, ih]
  have hmp : ∀ (l : List Nat) (g : Nat → Word),
      (l.attach.map fun x => g x.val) = l.map g := by
    intro l g; induction l with
    | nil => rfl
    | cons a as ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]
  constructor
  · rintro rfl
    simp [packSatPrefixesW, countWordListW_eq, encodeWordList, decodeWordList_nil, unaryWord,
      encodeFormula, SATCertificate.unary, encodeBody]
  · intro hr
    set r := us.length
    set N := m + r + r * (m + 1)
    have hrne : (unaryWord r).isEmpty = false := by
      cases h : r with | zero => omega | succ k => rfl
    have htail_r : (unaryWord us.length).tail = unaryWord (r - 1) := by
      change (unaryWord r).tail = unaryWord (r - 1)
      cases h : r with | zero => omega | succ k => rfl
    dsimp only [packSatPrefixesW]
    rw [hlead, hdrop, countWordListW_eq, decodeWordList_encodeWordList, hrne, htail_r]
    simp only [Bool.false_eq_true, ↓reduceIte, hucons, unaryWord_length, huadd]
    have hmono_eq : encConjListW (pairWord (encVarW (unaryWord m))
        (mapWordListW (fun tU nU' => encImpW (encVarW (nU' ++ true :: tU)) (encVarW (nU' ++ tU)))
          (rangeUnaryW (unaryWord (r - 1))) (unaryWord m))) =
        encodeBody (conjListF ((.var ⟨m + 0, by omega⟩ : Formula N) ::
          (List.range (r - 1)).attach.map fun ⟨t, ht⟩ =>
            impF (.var ⟨m + (t + 1), by have := List.mem_range.mp ht; omega⟩)
              (.var ⟨m + t, by have := List.mem_range.mp ht; omega⟩))) := by
      rw [← encConjListW_eq]; congr 1
      rw [rangeUnaryW_eq, unaryWord_length, mapWordListW_encodeWordList]
      simp only [List.map_cons, encodeWordList]
      have hhead : encVarW (unaryWord m) = encodeBody (.var (⟨m + 0, by omega⟩ : Fin N)) := by
        simpa using hvar m (by omega : m < N)
      rw [hhead]; congr 2
      rw [List.map_map, List.map_map]
      have hrhs : (List.map (encodeBody ∘ fun x : {x // x ∈ List.range (r - 1)} =>
          impF (.var (⟨m + (x.val + 1), by have := List.mem_range.mp x.property; omega⟩ : Fin N))
            (.var ⟨m + x.val, by have := List.mem_range.mp x.property; omega⟩)) (List.range (r - 1)).attach) =
          (List.range (r - 1)).map fun t =>
            encImpW (encVarW (unaryWord (m + (t + 1)))) (encVarW (unaryWord (m + t))) := by
        rw [← hmp]
        refine List.map_congr_left fun ⟨t, _⟩ _ => ?_
        simp [impF, encodeBody, encImpW, encNegW, encConjW, encVarW,
          SATCertificate.unary, unaryWord, List.append_assoc]
      rw [hrhs]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_def, hucons, huadd]
    have hscale_eq : encConjListW (flatMapWordListW
        (fun tU ctxS =>
          let nU' := fstWord ctxS; let rU' := fstWord (sndWord ctxS); let m1U' := sndWord (sndWord ctxS)
          let base := nU' ++ rU' ++ unaryWord (tU.length * m1U'.length)
          mapWordListW
            (fun jU ctxJ =>
              let tU' := fstWord ctxJ; let nU'' := fstWord (sndWord ctxJ); let base' := sndWord (sndWord ctxJ)
              if tU'.isEmpty then encNegW (encVarW (base' ++ jU))
              else encImpW (encVarW (base' ++ jU)) (encVarW (nU'' ++ tU')))
            (rangeUnaryW m1U') (pairWord tU (pairWord nU' base)))
        (rangeUnaryW (unaryWord r))
        (pairWord (unaryWord m) (pairWord (unaryWord r) (unaryWord (m + 1))))) =
        encodeBody (conjListF ((List.range r).attach.flatMap fun ⟨t, ht⟩ =>
          have ht' : t < r := List.mem_range.mp ht
          (List.range (m + 1)).attach.map fun ⟨j, hj⟩ =>
            have hj' : j < m + 1 := List.mem_range.mp hj
            let sv : Fin N := ⟨m + r + t * (m + 1) + j, by
              have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) ht'
              rw [Nat.succ_mul] at h1; omega⟩
            if t = 0 then .neg (.var sv) else impF (.var sv) (.var ⟨m + t, by omega⟩))) := by
      rw [← encConjListW_eq]; congr 1
      rw [rangeUnaryW_eq, unaryWord_length, flatMapWordListW_encodeWordList]
      congr 1
      rw [List.flatMap_map, List.map_flatMap]
      have hrhs : ((List.range r).attach.flatMap fun x =>
          List.map encodeBody ((List.range (m + 1)).attach.map fun y =>
            if x.val = 0 then .neg (.var (⟨m + r + x.val * (m + 1) + y.val, by
              have h1 : (x.val + 1) * (m + 1) ≤ r * (m + 1) :=
                Nat.mul_le_mul_right (m + 1) (List.mem_range.mp x.property)
              have := List.mem_range.mp y.property; rw [Nat.succ_mul] at h1; omega⟩ : Fin N))
            else impF (.var (⟨m + r + x.val * (m + 1) + y.val, by
              have h1 : (x.val + 1) * (m + 1) ≤ r * (m + 1) :=
                Nat.mul_le_mul_right (m + 1) (List.mem_range.mp x.property)
              have := List.mem_range.mp y.property; rw [Nat.succ_mul] at h1; omega⟩ : Fin N))
              (.var (⟨m + x.val, by have := List.mem_range.mp x.property; omega⟩ : Fin N)))) =
          (List.range r).flatMap fun t => (List.range (m + 1)).map fun j =>
            if t = 0 then encNegW (encVarW (unaryWord (m + r + t * (m + 1) + j)))
            else encImpW (encVarW (unaryWord (m + r + t * (m + 1) + j)))
              (encVarW (unaryWord (m + t))) := by
        rw [← hfm]
        refine List.flatMap_congr fun ⟨t, _⟩ _ => ?_
        rw [List.map_map, ← hmp]
        refine List.map_congr_left fun ⟨j, _⟩ _ => ?_
        by_cases ht0 : t = 0 <;>
          simp [ht0, impF, encodeBody, encImpW, encNegW, encConjW, encVarW,
            SATCertificate.unary, unaryWord, List.append_assoc]
      rw [hrhs]
      refine List.flatMap_congr fun t _ => ?_
      simp only [fstWord_pairWord, sndWord_pairWord, unaryWord_length, rangeUnaryW_eq,
        mapWordListW_encodeWordList, decodeWordList_encodeWordList, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_def, huadd]
      cases t with
      | zero => simp [unaryWord]
      | succ k => simp [unaryWord]
    have hpref_eq : encConjListW (flatMapWordListW
        (fun iU ctxP =>
          let nU' := fstWord ctxP; let rU' := fstWord (sndWord ctxP); let usW' := sndWord (sndWord ctxP)
          let u := getElemUnaryW usW' iU
          let uTrim := takeUnaryW nU' u
          let isBlk :=
            if unaryLeW rU' (true :: iU) then encVarW (nU' ++ iU)
            else encConjW (encVarW (nU' ++ iU)) (encNegW (encVarW (nU' ++ true :: iU)))
          mapWordListW
            (fun pU ctxJ =>
              let u' := fstWord ctxJ; let blk := sndWord ctxJ
              let bit := (dropUnaryW pU u').headD false
              let litW := if bit then encVarW pU else encNegW (encVarW pU)
              encImpW blk litW)
            (rangeUnaryW uTrim) (pairWord uTrim isBlk))
        (rangeUnaryW (unaryWord r))
        (pairWord (unaryWord m) (pairWord (unaryWord r) (encodeWordList us)))) =
        encodeBody (conjListF ((List.range r).attach.flatMap fun ⟨i, hi⟩ =>
          have hi' : i < r := List.mem_range.mp hi
          let u := us.getD i []
          let isBlk : Formula N :=
            if hlt : i + 1 < r then .conj (.var ⟨m + i, by omega⟩) (.neg (.var ⟨m + (i + 1), by omega⟩))
            else .var ⟨m + i, by omega⟩
          (List.range (min u.length m)).attach.map fun ⟨p, hp⟩ =>
            have hp' : p < m := lt_of_lt_of_le (List.mem_range.mp hp) (Nat.min_le_right _ _)
            let litF : Formula N :=
              if u.getD p false then .var ⟨p, by omega⟩ else .neg (.var ⟨p, by omega⟩)
            impF isBlk litF)) := by
      rw [← encConjListW_eq]; congr 1
      rw [rangeUnaryW_eq, unaryWord_length, flatMapWordListW_encodeWordList]
      congr 1
      rw [List.flatMap_map, List.map_flatMap]
      have hrhs : ((List.range r).attach.flatMap fun x =>
          List.map encodeBody ((List.range (min (us.getD x.val []).length m)).attach.map fun y =>
            let isBlk : Formula N :=
              if hlt : x.val + 1 < r then
                .conj (.var ⟨m + x.val, by have := List.mem_range.mp x.property; omega⟩)
                  (.neg (.var ⟨m + (x.val + 1), by omega⟩))
              else .var ⟨m + x.val, by have := List.mem_range.mp x.property; omega⟩
            let litF : Formula N :=
              if (us.getD x.val []).getD y.val false then
                .var ⟨y.val, by
                  have := lt_of_lt_of_le (List.mem_range.mp y.property) (Nat.min_le_right _ _); omega⟩
              else
                .neg (.var ⟨y.val, by
                  have := lt_of_lt_of_le (List.mem_range.mp y.property) (Nat.min_le_right _ _); omega⟩)
            impF isBlk litF)) =
          (List.range r).flatMap fun i =>
            let u := us.getD i []
            let blkW := if r ≤ i + 1 then encVarW (unaryWord (m + i))
              else encConjW (encVarW (unaryWord (m + i))) (encNegW (encVarW (unaryWord (m + (i + 1)))))
            (List.range (min u.length m)).map fun p =>
              encImpW blkW (if u.getD p false then encVarW (unaryWord p) else encNegW (encVarW (unaryWord p))) := by
        rw [← hfm]
        refine List.flatMap_congr fun ⟨i, _⟩ _ => ?_
        rw [List.map_map, ← hmp]
        refine List.map_congr_left fun ⟨p, _⟩ _ => ?_
        dsimp only [Function.comp_def]
        by_cases hlt : i + 1 < r
        · have hnot : ¬(r ≤ i + 1) := by omega
          cases hb : (us.getD i []).getD p false <;>
            simp [hlt, hnot, impF, encodeBody, encImpW, encNegW, encConjW, encVarW,
              SATCertificate.unary, unaryWord, List.append_assoc]
        · have hle : r ≤ i + 1 := by omega
          cases hb : (us.getD i []).getD p false <;>
            simp [hlt, hle, impF, encodeBody, encImpW, encNegW, encConjW, encVarW,
              SATCertificate.unary, unaryWord, List.append_assoc]
      rw [hrhs]
      refine List.flatMap_congr fun i _ => ?_
      simp only [fstWord_pairWord, sndWord_pairWord, getElemUnaryW_decodeWordList,
        decodeWordList_encodeWordList, unaryWord_length, takeUnaryW_eq, rangeUnaryW_eq,
        List.length_take, mapWordListW_encodeWordList, List.map_map,
        unaryLeW_eq, hucons, huadd]
      rw [Nat.min_comm m (us.getD i []).length]
      refine List.map_congr_left fun p hp => ?_
      set ui := us.getD i []
      have hpm : p < min ui.length m := List.mem_range.mp hp
      have hpu : p < ui.length := lt_of_lt_of_le hpm (Nat.min_le_left _ _)
      have hpm' : p < m := lt_of_lt_of_le hpm (Nat.min_le_right _ _)
      have hbit : ((ui.take m).drop p).headD false = ui.getD p false := by
        have hlt_take : p < (ui.take m).length := by rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hlt_take, List.headD_cons, List.getElem_take]
        have hget : ui.getD p false = ui[p] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpu, Option.getD_some]
        exact hget.symm
      simp only [Function.comp_def, dropUnaryW_eq, unaryWord_length, hbit]
      by_cases hle : r ≤ i + 1 <;> simp [hle]
    rw [hmono_eq, hscale_eq, hpref_eq]
    unfold encodeFormula packSatFormulaBody
    simp only [SATCertificate.unary, unaryWord, encodeBody, encodeBody_liftFormula,
      encConjW, List.append_assoc]
    rfl

/-- Helper length bound for `encodeBody (conjListF gs)`. -/
private theorem encodeBody_conjListF_le {K : Nat} (B : Nat) (gs : List (Formula K))
    (hall : ∀ g ∈ gs, (encodeBody g).length ≤ B) :
    (encodeBody (conjListF gs)).length ≤ gs.length * (B + 2) + 4 := by
  induction gs with
  | nil => simp [conjListF, trueF, encodeBody]
  | cons g gs ih =>
      have hg := hall g List.mem_cons_self
      have hrest := ih fun x hx => hall x (List.mem_cons_of_mem g hx)
      simp only [conjListF, encodeBody, List.length_append, List.length_cons,
        List.length_nil] at hrest ⊢
      rw [Nat.succ_mul]; omega

/-- Helper length bound for `List.flatMap` when each chunk has length `≤ k`. -/
private theorem length_flatMap_le_mul {α β : Type} (l : List α) (k : Nat) (fn : α → List β)
    (hk : ∀ a ∈ l, (fn a).length ≤ k) : (l.flatMap fn).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hk a List.mem_cons_self
      have h2 := ih fun x hx => hk x (List.mem_cons_of_mem a hx)
      omega

/-- Quadratic bit-length bound for `packSatPrefixesW (encodeFormula f) (encodeWordList us)`:
when `us.length ≤ 2 * S` (`1 ≤ S`), `(packSatPrefixesW ...).length + 1 ≤ 300 * (|xs| + 1)^2 * S^2`. -/
theorem packSatPrefixesW_length_le {m S : Nat} (f : Formula m) (us : List Word)
    (hS : 1 ≤ S) (hU : us.length ≤ 2 * S) :
    (packSatPrefixesW (encodeFormula f) (encodeWordList us)).length + 1 ≤
      300 * ((encodeFormula f).length + 1) ^ 2 * S ^ 2 := by
  set xs := encodeFormula f
  set n := xs.length + 1
  have hn1 : 1 ≤ n := Nat.succ_pos _
  have hm_lt : m < xs.length := by simp [xs, encodeFormula]; omega
  have hbody_le : (encodeBody f).length ≤ xs.length := by simp [xs, encodeFormula]
  cases hus : us with
  | nil =>
      have h0 := (packSatPrefixesW_eq_encodeFormula f []).1 rfl
      rw [h0]; simp only [encodeFormula, SATCertificate.unary, encodeBody, List.length_append,
        List.length_replicate, List.length_cons, List.length_nil]
      have hsq : 1 ≤ n ^ 2 * S ^ 2 := Nat.mul_pos (Nat.pow_pos hn1) (Nat.pow_pos hS)
      nlinarith
  | cons u0 rest =>
      have hr : 1 ≤ (u0 :: rest).length := by simp
      have h1 := (packSatPrefixesW_eq_encodeFormula f (u0 :: rest)).2 hr
      rw [h1]
      set r := (u0 :: rest).length
      set N := m + r + r * (m + 1)
      have hr_le : r ≤ 2 * S := by rw [hus] at hU; exact hU
      have hN_le : N ≤ 6 * (n * S) := by
        have h1 : m + 1 ≤ n := by omega
        have h2 : r * (m + 1) ≤ (2 * S) * n := Nat.mul_le_mul hr_le h1
        have h3 : m ≤ n * S := le_trans (by omega) (Nat.le_mul_of_pos_right n hS)
        have h4 : r ≤ 2 * (n * S) := by
          have := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left S hn1); linarith
        dsimp only [N]; linarith
      have hvar_le : ∀ (v : Fin N), (encodeBody (.var v)).length ≤ N + 4 := by
        intro v; simp [encodeBody, SATCertificate.unary]
      have hneg_le : ∀ (a : Formula N), (encodeBody (.neg a)).length = (encodeBody a).length + 2 := by
        intro a; simp [encodeBody]
      have hconj_le : ∀ (a b : Formula N),
          (encodeBody (.conj a b)).length = (encodeBody a).length + (encodeBody b).length + 2 := by
        intro a b; simp [encodeBody]
      have himp_le : ∀ (a b : Formula N),
          (encodeBody (impF a b)).length = (encodeBody a).length + (encodeBody b).length + 6 := by
        intro a b; simp [impF, encodeBody]; omega
      have hmono_b : (encodeBody (conjListF ((.var ⟨m + 0, by omega⟩ : Formula N) ::
          (List.range (r - 1)).attach.map fun ⟨t, ht⟩ =>
            impF (.var ⟨m + (t + 1), by have := List.mem_range.mp ht; omega⟩)
              (.var ⟨m + t, by have := List.mem_range.mp ht; omega⟩)))).length ≤
          r * (2 * N + 16) + 4 := by
        refine le_trans (encodeBody_conjListF_le (2 * N + 14) _ fun g hg => ?_) ?_
        · rcases List.mem_cons.mp hg with rfl | hg'
          · have := hvar_le ⟨m + 0, by omega⟩; omega
          · rcases List.mem_map.mp hg' with ⟨⟨t, ht⟩, _, rfl⟩
            rw [himp_le]
            have h1 := hvar_le ⟨m + (t + 1), by have := List.mem_range.mp ht; omega⟩
            have h2 := hvar_le ⟨m + t, by have := List.mem_range.mp ht; omega⟩
            omega
        · simp only [List.length_cons, List.length_map, List.length_attach, List.length_range]
          have : r - 1 + 1 = r := by omega
          rw [this]
      have hscale_b : (encodeBody (conjListF ((List.range r).attach.flatMap fun ⟨t, ht⟩ =>
          have ht' : t < r := List.mem_range.mp ht
          (List.range (m + 1)).attach.map fun ⟨j, hj⟩ =>
            have hj' : j < m + 1 := List.mem_range.mp hj
            let sv : Fin N := ⟨m + r + t * (m + 1) + j, by
              have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) ht'
              rw [Nat.succ_mul] at h1; omega⟩
            if t = 0 then .neg (.var sv) else impF (.var sv) (.var ⟨m + t, by omega⟩)))).length ≤
          r * (m + 1) * (2 * N + 16) + 4 := by
        refine le_trans (encodeBody_conjListF_le (2 * N + 14) _ fun g hg => ?_) ?_
        · rcases List.mem_flatMap.mp hg with ⟨⟨t, ht⟩, _, hg'⟩
          rcases List.mem_map.mp hg' with ⟨⟨j, hj⟩, _, rfl⟩
          split_ifs
          · rw [hneg_le]
            have hsv := hvar_le ⟨m + r + t * (m + 1) + j, by
              have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) :=
                Nat.mul_le_mul_right (m + 1) (List.mem_range.mp ht)
              have := List.mem_range.mp hj; rw [Nat.succ_mul] at h1; omega⟩
            omega
          · rw [himp_le]
            have h1 := hvar_le ⟨m + r + t * (m + 1) + j, by
              have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) :=
                Nat.mul_le_mul_right (m + 1) (List.mem_range.mp ht)
              have := List.mem_range.mp hj; rw [Nat.succ_mul] at h1; omega⟩
            have h2 := hvar_le ⟨m + t, by have := List.mem_range.mp ht; omega⟩
            omega
        · have hfl := length_flatMap_le_mul (List.range r).attach (m + 1)
            (fun (x : {t // t ∈ List.range r}) =>
              (List.range (m + 1)).attach.map fun (y : {j // j ∈ List.range (m + 1)}) =>
                let sv : Fin N := ⟨m + r + x.val * (m + 1) + y.val, by
                  have h1 : (x.val + 1) * (m + 1) ≤ r * (m + 1) :=
                    Nat.mul_le_mul_right (m + 1) (List.mem_range.mp x.property)
                  have := List.mem_range.mp y.property; rw [Nat.succ_mul] at h1; omega⟩
                if x.val = 0 then Formula.neg (.var sv) else impF (.var sv) (.var ⟨m + x.val, by
                  have := List.mem_range.mp x.property; omega⟩))
            (fun _ _ => by simp)
          simp only [List.length_attach, List.length_range] at hfl
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hfl) 4
      have hpref_b : (encodeBody (conjListF ((List.range r).attach.flatMap fun ⟨i, hi⟩ =>
          have hi' : i < r := List.mem_range.mp hi
          let u := (u0 :: rest).getD i []
          let isBlk : Formula N :=
            if hlt : i + 1 < r then .conj (.var ⟨m + i, by omega⟩) (.neg (.var ⟨m + (i + 1), by omega⟩))
            else .var ⟨m + i, by omega⟩
          (List.range (min u.length m)).attach.map fun ⟨p, hp⟩ =>
            have hp' : p < m := lt_of_lt_of_le (List.mem_range.mp hp) (Nat.min_le_right _ _)
            let litF : Formula N :=
              if u.getD p false then .var ⟨p, by omega⟩ else .neg (.var ⟨p, by omega⟩)
            impF isBlk litF))).length ≤
          r * m * (3 * N + 26) + 4 := by
        refine le_trans (encodeBody_conjListF_le (3 * N + 24) _ fun g hg => ?_) ?_
        · rcases List.mem_flatMap.mp hg with ⟨⟨i, hi⟩, _, hg'⟩
          rcases List.mem_map.mp hg' with ⟨⟨p, hp⟩, _, rfl⟩
          rw [himp_le]
          have hblk_le : (encodeBody (if hlt : i + 1 < r then
              .conj (.var (⟨m + i, by have := List.mem_range.mp hi; omega⟩ : Fin N))
                (.neg (.var ⟨m + (i + 1), by omega⟩))
              else .var ⟨m + i, by have := List.mem_range.mp hi; omega⟩)).length ≤ 2 * N + 12 := by
            split_ifs with hlt
            · rw [hconj_le, hneg_le]
              have h1 := hvar_le ⟨m + i, by have := List.mem_range.mp hi; omega⟩
              have h2 := hvar_le ⟨m + (i + 1), by omega⟩
              omega
            · have h1 := hvar_le ⟨m + i, by have := List.mem_range.mp hi; omega⟩; omega
          have hp_lt : p < N := by
            have := lt_of_lt_of_le (List.mem_range.mp hp) (Nat.min_le_right _ _); omega
          have hlit_le : (encodeBody (if ((u0 :: rest).getD i []).getD p false then
              .var (⟨p, hp_lt⟩ : Fin N) else .neg (.var ⟨p, hp_lt⟩))).length ≤ N + 6 := by
            split_ifs
            · have := hvar_le ⟨p, hp_lt⟩; omega
            · rw [hneg_le]; have := hvar_le ⟨p, hp_lt⟩; omega
          omega
        · have hfl := length_flatMap_le_mul (List.range r).attach m
            (fun (x : {i // i ∈ List.range r}) =>
              let u := (u0 :: rest).getD x.val []
              let isBlk : Formula N :=
                if hlt : x.val + 1 < r then
                  .conj (.var ⟨m + x.val, by have := List.mem_range.mp x.property; omega⟩)
                    (.neg (.var ⟨m + (x.val + 1), by omega⟩))
                else .var ⟨m + x.val, by have := List.mem_range.mp x.property; omega⟩
              (List.range (min u.length m)).attach.map fun (y : {p // p ∈ List.range (min u.length m)}) =>
                have hy_lt : y.val < N := by
                  have := lt_of_lt_of_le (List.mem_range.mp y.property) (Nat.min_le_right _ _); omega
                let litF : Formula N :=
                  if u.getD y.val false then .var ⟨y.val, hy_lt⟩ else .neg (.var ⟨y.val, hy_lt⟩)
                impF isBlk litF)
            (fun _ _ => by
              simp only [List.length_map, List.length_attach, List.length_range]
              exact Nat.min_le_right _ _)
          simp only [List.length_attach, List.length_range] at hfl
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hfl) 4
      have hlen_tot : (encodeFormula (packSatFormulaBody f (u0 :: rest) hr)).length =
          N + 1 + (2 + (encodeBody f).length + (2 +
            (encodeBody (conjListF ((.var ⟨m + 0, by omega⟩ : Formula N) ::
              (List.range (r - 1)).attach.map fun ⟨t, ht⟩ =>
                impF (.var ⟨m + (t + 1), by have := List.mem_range.mp ht; omega⟩)
                  (.var ⟨m + t, by have := List.mem_range.mp ht; omega⟩)))).length +
            (2 + (encodeBody (conjListF ((List.range r).attach.flatMap fun ⟨t, ht⟩ =>
              have ht' : t < r := List.mem_range.mp ht
              (List.range (m + 1)).attach.map fun ⟨j, hj⟩ =>
                have hj' : j < m + 1 := List.mem_range.mp hj
                let sv : Fin N := ⟨m + r + t * (m + 1) + j, by
                  have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) ht'
                  rw [Nat.succ_mul] at h1; omega⟩
                if t = 0 then .neg (.var sv) else impF (.var sv) (.var ⟨m + t, by omega⟩)))).length +
            (encodeBody (conjListF ((List.range r).attach.flatMap fun ⟨i, hi⟩ =>
              have hi' : i < r := List.mem_range.mp hi
              let u := (u0 :: rest).getD i []
              let isBlk : Formula N :=
                if hlt : i + 1 < r then
                  .conj (.var ⟨m + i, by omega⟩) (.neg (.var ⟨m + (i + 1), by omega⟩))
                else .var ⟨m + i, by omega⟩
              (List.range (min u.length m)).attach.map fun ⟨p, hp⟩ =>
                have hp' : p < m := lt_of_lt_of_le (List.mem_range.mp hp) (Nat.min_le_right _ _)
                let litF : Formula N :=
                  if u.getD p false then .var ⟨p, by omega⟩ else .neg (.var ⟨p, by omega⟩)
                impF isBlk litF))).length))) := by
        dsimp only [encodeFormula, packSatFormulaBody]
        rw [List.length_append, SATCertificate.unary_length, hconj_le, hconj_le, hconj_le,
          encodeBody_liftFormula]
        dsimp only [r, N]
        omega
      rw [hlen_tot]
      have h1 : 1 ≤ n * S := Nat.mul_pos hn1 hS
      have h2 : n * S ≤ n ^ 2 * S ^ 2 := by
        have : (n * S) * 1 ≤ (n * S) * (n * S) := Nat.mul_le_mul_left _ h1
        linarith [show (n * S) * (n * S) = n ^ 2 * S ^ 2 by ring]
      have hrN : r * (m + 1) ≤ 2 * (n * S) := by
        have : m + 1 ≤ n := by omega
        calc r * (m + 1) ≤ (2 * S) * n := Nat.mul_le_mul hr_le this
          _ = 2 * (n * S) := by ring
      have hrm : r * m ≤ 2 * (n * S) := le_trans (Nat.mul_le_mul_left r (Nat.le_succ m)) hrN
      have h3N : 3 * N + 26 ≤ 44 * (n * S) := by omega
      have h2N : 2 * N + 16 ≤ 28 * (n * S) := by omega
      have hp1 : r * (2 * N + 16) ≤ 56 * (n ^ 2 * S ^ 2) := by
        have hr2 : r ≤ 2 * (n * S) :=
          le_trans hr_le (by have := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left S hn1); linarith)
        calc r * (2 * N + 16) ≤ (2 * (n * S)) * (28 * (n * S)) := Nat.mul_le_mul hr2 h2N
          _ = 56 * (n ^ 2 * S ^ 2) := by ring
      have hp2 : r * (m + 1) * (2 * N + 16) ≤ 56 * (n ^ 2 * S ^ 2) := by
        calc r * (m + 1) * (2 * N + 16) ≤ (2 * (n * S)) * (28 * (n * S)) := Nat.mul_le_mul hrN h2N
          _ = 56 * (n ^ 2 * S ^ 2) := by ring
      have hp3 : r * m * (3 * N + 26) ≤ 88 * (n ^ 2 * S ^ 2) := by
        calc r * m * (3 * N + 26) ≤ (2 * (n * S)) * (44 * (n * S)) := Nat.mul_le_mul hrm h3N
          _ = 88 * (n ^ 2 * S ^ 2) := by ring
      have hsmall : N + 1 + (encodeBody f).length + 22 ≤ 100 * (n ^ 2 * S ^ 2) := by
        have hb : (encodeBody f).length ≤ n * S := le_trans (by omega) (Nat.le_mul_of_pos_right n hS)
        omega
      have htot : 300 * n ^ 2 * S ^ 2 = 300 * (n ^ 2 * S ^ 2) := by ring
      omega

/-- **Quadratic Sublinear Fixed-Point Lemma (`ch89_sat_quad_packing_beats_bound`):**
For ANY `2 * a < b` (`k(N) = O(N^{1/2 - ε})` with `ε = (b - 2a)/(2b) > 0`), choosing polynomial
cap `S := (c + 1) * (300 * n^2 + 1)^a` guarantees `k(N_pkt) ≤ S` for every quadratically packed
`#SAT` formula of length `N_pkt + 1 ≤ 300 * n^2 * S^2`! -/
theorem ch89_sat_quad_packing_beats_bound {k : Nat → Nat} {a b c n N : Nat}
    (hab : 2 * a < b) (hk : ∀ M, k M ^ b ≤ c * (M + 1) ^ a)
    (hN : N + 1 ≤ 300 * n ^ 2 * ((c + 1) * (300 * n ^ 2 + 1) ^ a) ^ 2) :
    k N ≤ (c + 1) * (300 * n ^ 2 + 1) ^ a := by
  set S := (c + 1) * (300 * n ^ 2 + 1) ^ a
  have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _))
  have hpow_le : k N ^ b ≤ S ^ b := by
    calc k N ^ b
        ≤ c * (N + 1) ^ a := hk N
      _ ≤ c * (300 * n ^ 2 * S ^ 2) ^ a := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN a)
      _ ≤ (c + 1) * ((300 * n ^ 2 + 1) * S ^ 2) ^ a :=
          Nat.mul_le_mul (Nat.le_succ c)
            (Nat.pow_le_pow_left (Nat.mul_le_mul_right (S ^ 2) (Nat.le_succ _)) a)
      _ = (c + 1) * ((300 * n ^ 2 + 1) ^ a * (S ^ 2) ^ a) := by rw [Nat.mul_pow]
      _ = S * S ^ (2 * a) := by rw [← Nat.pow_mul]; dsimp only [S]; ring
      _ = S ^ (2 * a + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ S ^ b := Nat.pow_le_pow_right hS_pos hab
  by_contra hgt
  have hlt : S < k N := by omega
  have hpow_lt : S ^ b < k N ^ b := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Helper: `CorePolyTimeFn` unary evaluation of `(c + 1) * (300 * (xs.length + 1)^2 + 1)^a`. -/
private theorem core_unarySatCap (c a : Nat) :
    CorePolyTimeFn (fun xs : Word =>
      unaryWord ((c + 1) * (300 * (xs.length + 1) ^ 2 + 1) ^ a)) := by
  let pN : PolyExpr := .add .var (.const 1)
  let pBase : PolyExpr := .add (.mul (.const 300) (pN.pow 2)) (.const 1)
  let pCap : PolyExpr := .mul (.const (c + 1)) (pBase.pow a)
  refine (core_polyExpr_unary pCap).of_eq fun xs => ?_
  simp only [pCap, PolyExpr.eval, PolyExpr.eval_pow, pBase, pN]

/-- **Flagship Direct `#SAT`-Only Sublinear Collapse (`ch89_sublinear_enumerable_sharpSAT_implies_fp`):**
From enumerability of `#SAT` *alone* (`IsKEnumerable sharpSAT k`) with ANY exponent `2 * a < b`
(`k(N)^b ≤ c * (N + 1)^a`, i.e., `k(N) = O(N^{1/2 - ε})` for any `ε > 0`), **`#SAT ∈ FP`**! -/
theorem ch89_sublinear_enumerable_sharpSAT_implies_fp {k : Nat → Nat} {a b c : Nat}
    (hab : 2 * a < b) (hk : ∀ N, k N ^ b ≤ c * (N + 1) ^ a)
    (henum : IsKEnumerable sharpSAT k) :
    InFP sharpSAT := by
  obtain ⟨eW, heW, hspec_e⟩ := henum
  let packQ : Word → Word → Word := fun xm usW => packSatPrefixesW (fstWord xm) usW
  let evalLeaf : Word → Word → Bool := fun xs u => evalFormulaWord xs u == [true]
  let mFn : Word → Word := leadingTrues
  let sFn : Word → Word := fun xs => unaryWord ((c + 1) * (300 * (xs.length + 1) ^ 2 + 1) ^ a)
  have hpackQ : CorePolyTimeFn (fun p => packQ (fstWord p) (sndWord p)) :=
    (core_comp core_packSatPrefixesW (core_pair (core_fst_of core_fst) core_snd)).of_eq fun _ => by
      simp only [packQ, fstWord_pairWord, sndWord_pairWord]
  have heval : CorePolyTimeFn (fun p => [evalLeaf (fstWord p) (sndWord p)]) :=
    core_eq (core_evalFormulaWord core_fst core_snd) (core_const [true])
  have hsolver := core_ch89GenericSolverW heW hpackQ heval (core_leadingTrues core_id)
    (core_unarySatCap c a)
  rw [inFP_iff_corePolyTimeFn]
  refine ⟨fun xs => if isValidFormulaW xs then ch89GenericSolverW eW packQ evalLeaf mFn sFn xs else [],
    core_iteBool core_isValidFormulaW hsolver (core_const []), fun xs => ?_⟩
  cases hdec : decodeFormula xs with
  | none =>
      have hval : isValidFormulaW xs = false := by
        rw [Bool.eq_false_iff]; intro ht
        have := (isValidFormulaW_iff xs).mp ht
        rw [hdec] at this; simp at this
      simp [hval, sharpSAT, hdec, wordToNat]
  | some p =>
      rcases p with ⟨m, f⟩
      have hxs : xs = encodeFormula f := SATCertificate.decodeFormula_sound hdec
      subst hxs
      have hval : isValidFormulaW (encodeFormula f) = true :=
        (isValidFormulaW_iff _).mpr (by rw [SATCertificate.decodeFormula_encodeFormula]; rfl)
      simp only [hval, ↓reduceIte]
      have hlead : leadingTrues (encodeFormula f) = unaryWord m := by
        have aux : ∀ k rest, leadingTrues (List.replicate k true ++ false :: rest) = List.replicate k true := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
              intro rest
              simp only [List.replicate_succ, List.cons_append, leadingTrues]
              exact congrArg _ (ih rest)
        simpa [encodeFormula, SATCertificate.unary, unaryWord, List.append_assoc] using aux m (encodeBody f)
      set n := (encodeFormula f).length + 1
      set S := (c + 1) * (300 * n ^ 2 + 1) ^ a
      have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _))
      have hexact := ch89_generic_solver_exact (eW := eW) (packQ := packQ) (evalLeaf := evalLeaf)
        (mFn := mFn) (sFn := sFn) (x := encodeFormula f) (m := m) (S := S) hlead rfl hS_pos
        (countSatPrefix f)
        (fun u _ => countSatPrefix_le f u)
        (fun u hu => countSatPrefix_branch f u hu)
        (fun u hu => countSatPrefix_leaf f u hu)
        (fun U hU_len _ => by
          set pkt := packSatPrefixesW (encodeFormula f) (encodeWordList U)
          have hpkt_eq : packQ (pairWord (encodeFormula f) (unaryWord m)) (encodeWordList U) = pkt := by
            simp [packQ, pkt]
          rw [hpkt_eq]
          obtain ⟨hcard, hmem⟩ := hspec_e pkt
          have hpkt_len : pkt.length + 1 ≤ 300 * n ^ 2 * S ^ 2 :=
            packSatPrefixesW_length_le f U hS_pos hU_len
          have hk_le : k pkt.length ≤ S := ch89_sat_quad_packing_beats_bound hab hk hpkt_len
          have hlen_le : (decodeWordList (eW pkt)).length ≤ S := by
            have hdec_len : (decodeNatList (eW pkt)).length = (decodeWordList (eW pkt)).length := by
              simp [decodeNatList]
            omega
          refine ⟨hlen_le, ?_⟩
          have hsharp_pkt : sharpSAT pkt = radixPack (2 ^ (m + 1)) (U.map (countSatPrefix f)) := by
            cases hU : U with
            | nil =>
                have h0 := (packSatPrefixesW_eq_encodeFormula f []).1 rfl
                rw [show pkt = encodeFormula (.falsum : Formula 0) by simpa [pkt, hU] using h0,
                  sharpSAT_encodeFormula]
                simp [countSat, radixPack, Formula.eval]
            | cons u0 rest =>
                have hr : 1 ≤ (u0 :: rest).length := by simp
                have h1 := (packSatPrefixesW_eq_encodeFormula f (u0 :: rest)).2 hr
                rw [show pkt = encodeFormula (packSatFormulaBody f (u0 :: rest) hr) by
                    simpa [pkt, hU] using h1,
                  sharpSAT_encodeFormula, countSat_packSatFormulaBody]
          rw [hsharp_pkt] at hmem
          rcases List.mem_map.mp hmem with ⟨w, hw_mem, hw_val⟩
          exact ⟨w, hw_mem, hw_val⟩)
      rw [hexact, countSatPrefix_nil, sharpSAT_encodeFormula]

/-- Pure-`Nat` inequality `(Nat.log 2 (N + 2) + 1) ^ 3 ≤ 64 * (N + 1)` for all `N : Nat`,
converting logarithmic `#SAT` enumerability into `a = 1, b = 3` (`2 * 1 < 3`). -/
theorem nat_log_cube_le_linear (N : Nat) :
    (Nat.log 2 (N + 2) + 1) ^ 3 ≤ 64 * (N + 1) := by
  have haux : ∀ k : Nat, (k + 1) ^ 3 ≤ 32 * 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
            cases k' with
            | zero => decide
            | succ k'' =>
                cases k'' with
                | zero => decide
                | succ k''' =>
                    have h2 : 2 * (k''' + 4) ^ 3 ≤ 2 * (32 * 2 ^ (k''' + 3)) :=
                      Nat.mul_le_mul_left 2 ih
                    have hcube : (k''' + 5) ^ 3 ≤ 2 * (k''' + 4) ^ 3 := by
                      have : (k''' + 5) ^ 3 + (k''' ^ 3 + 9 * k''' ^ 2 + 21 * k''' + 3) =
                          2 * (k''' + 4) ^ 3 := by ring
                      omega
                    have hpow : 32 * 2 ^ (k''' + 4) = 2 * (32 * 2 ^ (k''' + 3)) := by
                      rw [Nat.pow_succ]; ring
                    exact le_trans hcube (by rw [hpow]; exact h2)
  have hlog : 2 ^ Nat.log 2 (N + 2) ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : N + 2 ≤ 2 * (N + 1) := by omega
  calc (Nat.log 2 (N + 2) + 1) ^ 3
      ≤ 32 * 2 ^ Nat.log 2 (N + 2) := haux _
    _ ≤ 32 * (N + 2) := Nat.mul_le_mul_left 32 hlog
    _ ≤ 32 * (2 * (N + 1)) := Nat.mul_le_mul_left 32 h2
    _ = 64 * (N + 1) := by ring

/-- **Direct `#SAT`-Only `O(log n)`-Enumerability Collapse (`ch89_log_enumerable_sharpSAT_implies_fp`):**
If `#SAT` alone is `O(log n)`-enumerable (`k(N) ≤ c * (Nat.log 2 (N + 2) + 1)`), then `#SAT ∈ FP`! -/
theorem ch89_log_enumerable_sharpSAT_implies_fp {k : Nat → Nat} {c : Nat}
    (hk : ∀ N, k N ≤ c * (Nat.log 2 (N + 2) + 1)) (henum : IsKEnumerable sharpSAT k) :
    InFP sharpSAT := by
  refine ch89_sublinear_enumerable_sharpSAT_implies_fp (a := 1) (b := 3) (c := 64 * c ^ 3)
    (by decide) (fun N => ?_) henum
  calc k N ^ 3
      ≤ (c * (Nat.log 2 (N + 2) + 1)) ^ 3 := Nat.pow_le_pow_left (hk N) 3
    _ = c ^ 3 * (Nat.log 2 (N + 2) + 1) ^ 3 := Nat.mul_pow _ _ _
    _ ≤ c ^ 3 * (64 * (N + 1)) := Nat.mul_le_mul_left _ (nat_log_cube_le_linear N)
    _ = 64 * c ^ 3 * (N + 1) ^ 1 := by rw [pow_one]; ring

/-- **Flagship Theorem 1 — Constant-`k` `#SAT`-Only Collapse (`ch89_const_enumerable_sharpSAT_implies_fp`):**
For ANY constant `k : Nat`, if `#SAT` alone is `k`-enumerable, then **`#SAT ∈ FP`**! -/
theorem ch89_const_enumerable_sharpSAT_implies_fp (k : Nat)
    (henum : IsKEnumerable sharpSAT (fun _ => k)) : InFP sharpSAT :=
  ch89_sublinear_enumerable_sharpSAT_implies_fp (a := 0) (b := 1) (c := k) (by decide)
    (fun _ => by simp) henum

/-- **`2`-Enumerable `#SAT` Collapse (`ch89_two_enumerable_sharpSAT_implies_fp`):**
Even `2`-enumerability of `#SAT` alone collapses `#SAT` into `FP`! -/
theorem ch89_two_enumerable_sharpSAT_implies_fp
    (henum : IsKEnumerable sharpSAT (fun _ => 2)) : InFP sharpSAT :=
  ch89_const_enumerable_sharpSAT_implies_fp 2 henum

/-- Helper: `wordToNat w = 0 ↔ allFalse w = true`. -/
private theorem wordToNat_eq_zero_iff_allFalse (w : Word) :
    wordToNat w = 0 ↔ allFalse w = true := by
  induction w with
  | nil => simp [wordToNat, allFalse]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [wordToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or, allFalse, List.all_cons,
            Bool.not_false, Bool.true_and]
          exact ih
      | true =>
          simp [wordToNat, allFalse]

/-- **`#SAT ∈ FP` Implies `SAT ∈ P` and `NP = P` (`ch89_sharpSAT_inFP_implies_np_eq_p`):**
Whenever `InFP sharpSAT`, `SATCertificate.satWord` lies in `InP` and every `UniversalMachineNKt.InBM_NP`
language lies in `InP` (via the constructive `CorePolyTimeFn` Cook–Levin reduction)! -/
theorem ch89_sharpSAT_inFP_implies_np_eq_p (hfp : InFP sharpSAT) :
    InP SATCertificate.satWord ∧
    ∀ L : Lang, PNP.UniversalMachineNKt.InBM_NP L → InP L := by
  obtain ⟨g, hg, hspec⟩ := (inFP_iff_corePolyTimeFn sharpSAT).mp hfp
  have hsatP : InP SATCertificate.satWord := by
    rw [inP_iff_corePolyTimeFn]
    refine (core_notBool (core_allFalse hg)).of_eq fun xs => ?_
    congr 1
    rw [satWord_eq_decide_sharpSAT_pos xs]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, ← hspec xs, ne_eq,
      ← wordToNat_eq_zero_iff_allFalse]
    omega
  refine ⟨hsatP, fun L hL => ?_⟩
  obtain ⟨red, hred, hcorr⟩ := PNP.PolyTimeTransducerBridge.inBM_NP_cookLevin_reduction hL
  exact (inP_comp hsatP hred).of_eq fun x => (hcorr x).symm

end PNP.CH89SublinearEnumCollapseCore
