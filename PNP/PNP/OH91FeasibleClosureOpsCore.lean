/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PolyTimeTransducerBridge

/-!
# Ogiwara–Hemachandra (1991): Concrete Witness-Counting Classes and Feasible Closure Operators

This module lays the concrete computational foundation for Mitsunori Ogiwara and Lane A.
Hemachandra, *"A complexity theory for feasible closure properties"*, *Proceedings of the 6th
Annual Structure in Complexity Theory Conference (SCT '91)*, pp. 16–29 (1991),
`doi:10.1109/sct.1991.160240` (journal version *J. Comput. System Sci.* 46(3):295–325, 1993).

All verifiers, transducers, reductions, and threshold functions are grounded directly in physical
clocked 3-symbol `BinaryMachine` polynomial-time transducers
(`PNP.HeytingFPBinaryBridge.BMPolyTimeFn`, proved equivalent to `CorePolyTimeFn`), with exact
finite witness counts over fixed-length bitstrings:

1. **Fixed-Length Bitstring Enumeration & Exact Witness Counting (Section 1):**
   Defines `bitstrings n` (exact list of all `2 ^ n` binary words of length `n`) and
   `countWords n p` (exact accepting witness count), proving the foundational counting algebra:
   splitting sums (`countWords_split_sum`), zero-padding invariance (`countWords_pad`), Cartesian
   product (`countWords_prod`), tagged disjoint sum (`countWords_sum`), complementation
   (`countWords_compl`), binary threshold counting (`countWords_lt_nat`), one-hot indexed sum
   (`countWords_oneHot`), and fixed-width tuple products (`countWords_checkBlocks`).
2. **Polynomial-Time Word, Arithmetic, & Query-List Combinators (Section 2):**
   Proves `CorePolyTimeFn` (and hence `BMPolyTimeFn`) membership for Boolean connectives,
   word reversal (`core_reverse`), all-false testing (`core_allFalse`), unary `take`/`drop`
   (`core_takeUnary`, `core_dropUnary`), little-endian binary `<` (`core_ltBits`) and addition
   (`core_addBits`), polynomial-length word list encodings (`encWordList`, `PolyQueryList`), and
   query-list length bounds.
3. **Concrete Witness-Counting Complexity Classes (Section 3):**
   Defines `PolyVerifier` (backed by `BMPolyTimeFn`) and `witnessCount V x`, and uniformly defines
   the concrete complexity classes `InP`, `InNP`, `InCoNP`, `InUP`, `InCoUP`, `InFewP`,
   `InCoFewP`, `InParityP` (`⊕P`), `InCeqP` (`C=P`), `InCoCeqP`, and `InSPP` (`SPP`, gap-`{0,1}`
   exact counting).
4. **Feasible Closure Operators & Universal Lattice Implications (Section 4):**
   Defines the Ogiwara–Hemachandra feasible closure operators (`Union`, `Inter`, `Compl`,
   `SymDiff`, `Join`, `PolyUnion`, `PolyInter`, `RedM`, `Red1TT`, `RedCTT`, `RedDTT`, `RedPosTT`,
   `RedTT`, `RedT`, `Maj`, and `Xor`), and proves the universal closure lattice implications
   (`closed_redT_imp_redTT`, `closed_redTT_imp_compl`, `closed_redTT_imp_red1TT`,
   `closed_redTT_imp_redPosTT`, `closed_redTT_imp_maj`, `closed_redTT_imp_xor`,
   `closed_redPosTT_imp_redCTT`, `closed_redPosTT_imp_redDTT`, `closed_red1TT_imp_compl_and_redM`,
   `closed_redCTT_imp_inter`, `closed_redDTT_imp_union`, `closed_polyInter_imp_redCTT`, and
   `closed_polyUnion_imp_redDTT`).
-/

set_option autoImplicit false

namespace PNP.OH91FeasibleClosureOpsCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le pairWord_inj
  bitsToNat bitsToNat_natToBits bitsToNat_lt_two_pow)
open PNP.WindowCollapseAndMetaComplexity (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp bmPolyTimeFn_pair
  bmPolyTimeFn_append bmPolyTimeFn_eq bmPolyTimeFn_ite bmPolyTimeFn_iteBool
  bmPolyTimeFn_fst bmPolyTimeFn_snd bmPolyTimeFn_tailW bmPolyTimeFn_consBit
  bmPolyTimeFn_headBit bmPolyTimeFn_isNil bmPolyTimeFn_isPairWord bmPolyTimeFn_polyBudget
  core_id core_const core_consBit core_headBit core_tailW core_isNil
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul core_polyBudget core_polyBudget_of)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)

/-- Binary word alias (`List Bool`) used across the Ogiwara–Hemachandra formalization. -/
abbrev Word := List Bool

/-- A decision language over binary words. -/
abbrev Language := Word → Bool

/-- A complexity class of decision languages over binary words. -/
abbrev ComplexityClass := Language → Prop

/-! ## Section 1: Fixed-Length Bitstring Enumeration and Exact Witness Counting -/

/-- Exact canonical list of all `2 ^ n` binary words of length `n`. -/
def bitstrings : Nat → List Word
  | 0 => [[]]
  | n + 1 => (bitstrings n).map (false :: ·) ++ (bitstrings n).map (true :: ·)

/-- `bitstrings n` contains exactly `2 ^ n` words. -/
theorem bitstrings_length : ∀ n : Nat, (bitstrings n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [bitstrings, List.length_append, List.length_map, bitstrings_length n, Nat.pow_succ]
      omega

/-- Membership in `bitstrings n` characterizes words of exact length `n`. -/
theorem mem_bitstrings_iff : ∀ (n : Nat) (w : Word), w ∈ bitstrings n ↔ w.length = n
  | 0, [] => by simp [bitstrings]
  | 0, _ :: _ => by simp [bitstrings]
  | n + 1, [] => by simp [bitstrings]
  | n + 1, false :: w => by
      simp [bitstrings, mem_bitstrings_iff n w]
  | n + 1, true :: w => by
      simp [bitstrings, mem_bitstrings_iff n w]

/-- `bitstrings n` has no duplicate entries. -/
theorem bitstrings_nodup : ∀ n : Nat, (bitstrings n).Nodup
  | 0 => by simp [bitstrings]
  | n + 1 => by
      have ih := bitstrings_nodup n
      rw [bitstrings, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro u hu v hv
      rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
      simp

/-- Exact count of accepting fixed-length witnesses `w` of length `n` satisfying `p w = true`. -/
def countWords (n : Nat) (p : Word → Bool) : Nat :=
  ((bitstrings n).filter p).length

/-- Witness count at length `0` is `1` if `p [] = true` and `0` otherwise. -/
theorem countWords_zero (p : Word → Bool) :
    countWords 0 p = if p [] then 1 else 0 := by
  unfold countWords bitstrings
  cases h : p [] <;> simp [h]

/-- Witness count splits cleanly on the leading bit of length `n + 1` witnesses. -/
theorem countWords_succ (n : Nat) (p : Word → Bool) :
    countWords (n + 1) p =
      countWords n (fun w => p (false :: w)) + countWords n (fun w => p (true :: w)) := by
  unfold countWords
  rw [bitstrings, List.filter_append, List.length_append, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  rfl

/-- Witness count over length `n` never exceeds `2 ^ n`. -/
theorem countWords_le (n : Nat) (p : Word → Bool) : countWords n p ≤ 2 ^ n := by
  unfold countWords
  calc ((bitstrings n).filter p).length
      ≤ (bitstrings n).length := List.length_filter_le p (bitstrings n)
    _ = 2 ^ n := bitstrings_length n

/-- Extensionality for `countWords`: predicates agreeing on all words of length `n` have identical
witness counts. -/
theorem countWords_congr {n : Nat} {p q : Word → Bool}
    (h : ∀ w : Word, w.length = n → p w = q w) :
    countWords n p = countWords n q := by
  unfold countWords
  have hf : (bitstrings n).filter p = (bitstrings n).filter q := by
    apply List.filter_congr
    intro w hw
    exact h w ((mem_bitstrings_iff n w).mp hw)
  rw [hf]

/-- Sum of accepting and rejecting witness counts equals `2 ^ n`. -/
theorem countWords_add_compl (n : Nat) (p : Word → Bool) :
    countWords n p + countWords n (fun w => !p w) = 2 ^ n := by
  induction n generalizing p with
  | zero =>
      simp only [countWords_zero, Nat.pow_zero]
      cases p [] <;> rfl
  | succ n ih =>
      rw [countWords_succ, countWords_succ, Nat.pow_succ]
      have h0 := ih (fun w => p (false :: w))
      have h1 := ih (fun w => p (true :: w))
      omega

/-- Complementing the predicate yields `2 ^ n - countWords n p`. -/
theorem countWords_compl (n : Nat) (p : Word → Bool) :
    countWords n (fun w => !p w) = 2 ^ n - countWords n p := by
  have h := countWords_add_compl n p
  omega

/-- The constant-`false` predicate has witness count `0`. -/
@[simp] theorem countWords_false (n : Nat) : countWords n (fun _ => false) = 0 := by
  unfold countWords
  simp

/-- The constant-`true` predicate has witness count `2 ^ n`. -/
@[simp] theorem countWords_true (n : Nat) : countWords n (fun _ => true) = 2 ^ n := by
  unfold countWords
  simp [bitstrings_length]

/-- Witness count is at least `1` if and only if some length-`n` witness is accepted. -/
theorem countWords_pos_iff (n : Nat) (p : Word → Bool) :
    1 ≤ countWords n p ↔ ∃ w : Word, w.length = n ∧ p w = true := by
  unfold countWords
  constructor
  · intro hpos
    have hne : (bitstrings n).filter p ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hpos
      omega
    rcases List.exists_mem_of_ne_nil _ hne with ⟨w, hw⟩
    rcases List.mem_filter.mp hw with ⟨hm, hp⟩
    exact ⟨w, (mem_bitstrings_iff n w).mp hm, hp⟩
  · rintro ⟨w, hlen, hp⟩
    have hm : w ∈ (bitstrings n).filter p :=
      List.mem_filter.mpr ⟨(mem_bitstrings_iff n w).mpr hlen, hp⟩
    exact List.length_pos_of_mem hm

/-- Witness count is `0` if and only if every length-`n` witness is rejected. -/
theorem countWords_eq_zero_iff (n : Nat) (p : Word → Bool) :
    countWords n p = 0 ↔ ∀ w : Word, w.length = n → p w = false := by
  constructor
  · intro h0 w hlen
    cases hp : p w with
    | false => rfl
    | true =>
        have hpos := (countWords_pos_iff n p).mpr ⟨w, hlen, hp⟩
        omega
  · intro hall
    by_contra hne
    have hpos : 1 ≤ countWords n p := Nat.pos_of_ne_zero hne
    rcases (countWords_pos_iff n p).mp hpos with ⟨w, hlen, hp⟩
    rw [hall w hlen] at hp
    cases hp

/-- Witness count is at most `1` if and only if accepting length-`n` witnesses are unique. -/
theorem countWords_le_one_iff (n : Nat) (p : Word → Bool) :
    countWords n p ≤ 1 ↔
      ∀ w₁ w₂ : Word, w₁.length = n → w₂.length = n → p w₁ = true → p w₂ = true → w₁ = w₂ := by
  unfold countWords
  constructor
  · intro hle w₁ w₂ h1 h2 hp1 hp2
    have hm1 : w₁ ∈ (bitstrings n).filter p :=
      List.mem_filter.mpr ⟨(mem_bitstrings_iff n w₁).mpr h1, hp1⟩
    have hm2 : w₂ ∈ (bitstrings n).filter p :=
      List.mem_filter.mpr ⟨(mem_bitstrings_iff n w₂).mpr h2, hp2⟩
    cases hfl : (bitstrings n).filter p with
    | nil => rw [hfl] at hm1; cases hm1
    | cons a rest =>
        rw [hfl, List.length_cons] at hle
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        rw [hfl] at hm1 hm2
        simp only [List.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
  · intro huniq
    have hnd : ((bitstrings n).filter p).Nodup := (bitstrings_nodup n).filter p
    cases hfl : (bitstrings n).filter p with
    | nil => simp
    | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tl =>
            rw [hfl] at hnd
            have hne : a ≠ b := by
              intro hab
              subst hab
              exact (List.nodup_cons.mp hnd).1 (by simp)
            have ha : a ∈ (bitstrings n).filter p := by rw [hfl]; simp
            have hb : b ∈ (bitstrings n).filter p := by rw [hfl]; simp
            rcases List.mem_filter.mp ha with ⟨ha1, ha2⟩
            rcases List.mem_filter.mp hb with ⟨hb1, hb2⟩
            exact absurd
              (huniq a b ((mem_bitstrings_iff n a).mp ha1) ((mem_bitstrings_iff n b).mp hb1)
                ha2 hb2) hne

/-- Witness count is `1` if and only if there is a unique accepting witness of length `n`. -/
theorem countWords_eq_one_iff (n : Nat) (p : Word → Bool) :
    countWords n p = 1 ↔
      (∃ w : Word, w.length = n ∧ p w = true) ∧
      (∀ w₁ w₂ : Word, w₁.length = n → w₂.length = n → p w₁ = true → p w₂ = true → w₁ = w₂) := by
  rw [← countWords_pos_iff, ← countWords_le_one_iff]
  omega

/-- Exactly one length-`n` word consists entirely of `false` bits. -/
theorem countWords_allFalse : ∀ n : Nat, countWords n (fun w => w.all (!·)) = 1
  | 0 => rfl
  | n + 1 => by
      rw [countWords_succ]
      have h0 : countWords n (fun w => (false :: w).all (!·)) = 1 := by
        simpa using countWords_allFalse n
      have h1 : countWords n (fun w => (true :: w).all (!·)) = 0 := by
        simp [countWords_false]
      omega

/-- Fundamental block-splitting sum law: counting over length `m + n` by splitting into prefix
`w.take m` and suffix `w.drop m` sums `countWords n (p u)` over all `u ∈ bitstrings m`. -/
theorem countWords_split_sum :
    ∀ (m n : Nat) (p : Word → Word → Bool),
      countWords (m + n) (fun w => p (w.take m) (w.drop m)) =
        ((bitstrings m).map (fun u => countWords n (p u))).sum
  | 0, n, p => by
      simp [bitstrings]
  | m + 1, n, p => by
      have hadd : m + 1 + n = (m + n) + 1 := by omega
      rw [hadd, countWords_succ]
      have h0 : countWords (m + n)
          (fun w => p ((false :: w).take (m + 1)) ((false :: w).drop (m + 1))) =
          ((bitstrings m).map (fun u => countWords n (p (false :: u)))).sum := by
        simpa only [List.take_succ_cons, List.drop_succ_cons] using
          countWords_split_sum m n (fun u v => p (false :: u) v)
      have h1 : countWords (m + n)
          (fun w => p ((true :: w).take (m + 1)) ((true :: w).drop (m + 1))) =
          ((bitstrings m).map (fun u => countWords n (p (true :: u)))).sum := by
        simpa only [List.take_succ_cons, List.drop_succ_cons] using
          countWords_split_sum m n (fun u v => p (true :: u) v)
      rw [h0, h1, bitstrings, List.map_append, List.sum_append, List.map_map, List.map_map]
      rfl

/-- Sum of a constant-scaled indicator list `map (fun u => if p u then c else 0)` over
`bitstrings m` equals `countWords m p * c`. -/
theorem sum_map_ite_bitstrings (m : Nat) (p : Word → Bool) (c : Nat) :
    ((bitstrings m).map (fun u => if p u then c else 0)).sum = countWords m p * c := by
  unfold countWords
  generalize bitstrings m = xs
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p a with
      | false => simp [ih]
      | true => simp [ih, Nat.add_mul]; omega

/-- Cartesian product law: independent predicates on prefix `w.take m` and suffix `w.drop m`
multiply their exact witness counts. -/
theorem countWords_prod (m n : Nat) (p q : Word → Bool) :
    countWords (m + n) (fun w => p (w.take m) && q (w.drop m)) =
      countWords m p * countWords n q := by
  rw [countWords_split_sum m n (fun u v => p u && q v)]
  have hmap : (bitstrings m).map (fun u => countWords n (fun v => p u && q v)) =
      (bitstrings m).map (fun u => if p u then countWords n q else 0) := by
    apply List.map_congr_left
    intro u _
    cases p u <;> simp
  rw [hmap, sum_map_ite_bitstrings]

/-- Zero-padding invariance: requiring the trailing `n - m` bits to be all `false` preserves the
exact witness count of a length-`m` predicate when `m ≤ n`. -/
theorem countWords_pad {m n : Nat} (hmn : m ≤ n) (p : Word → Bool) :
    countWords n (fun w => (w.drop m).all (!·) && p (w.take m)) = countWords m p := by
  have heq : n = m + (n - m) := by omega
  rw [heq]
  have hcongr : countWords (m + (n - m)) (fun w => (w.drop m).all (!·) && p (w.take m)) =
      countWords (m + (n - m)) (fun w => p (w.take m) && (w.drop m).all (!·)) := by
    apply countWords_congr
    intro w _
    exact Bool.and_comm _ _
  rw [hcongr, countWords_prod m (n - m) p (fun v => v.all (!·)), countWords_allFalse, Nat.mul_one]

/-- Exact tagged disjoint sum of two predicates of lengths `m` and `n` inside witness length
`max m n + 1`: the leading bit selects the branch and trailing padding bits must be `false`. -/
theorem countWords_sum (m n : Nat) (p q : Word → Bool) :
    countWords (max m n + 1)
      (fun w => match w with
        | false :: r => (r.drop m).all (!·) && p (r.take m)
        | true :: r => (r.drop n).all (!·) && q (r.take n)
        | [] => false) =
      countWords m p + countWords n q := by
  rw [countWords_succ]
  rw [countWords_pad (Nat.le_max_left m n) p, countWords_pad (Nat.le_max_right m n) q]

/-- Exact binary threshold counting: for any `t ≤ 2 ^ n`, the number of `n`-bit little-endian
words with `bitsToNat w < t` is literally `t`. -/
theorem countWords_lt_nat :
    ∀ (n t : Nat), t ≤ 2 ^ n → countWords n (fun w => decide (bitsToNat w < t)) = t
  | 0, t, ht => by
      rw [countWords_zero]
      have h0 : bitsToNat [] = 0 := rfl
      rw [h0]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> rfl
  | n + 1, t, ht => by
      rw [countWords_succ]
      have h0 : countWords n (fun w => decide (bitsToNat (false :: w) < t)) =
          countWords n (fun w => decide (bitsToNat w < (t + 1) / 2)) := by
        apply countWords_congr
        intro w _
        simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      have h1 : countWords n (fun w => decide (bitsToNat (true :: w) < t)) =
          countWords n (fun w => decide (bitsToNat w < t / 2)) := by
        apply countWords_congr
        intro w _
        simp only [bitsToNat, ↓reduceIte]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      rw [h0, h1]
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      have h0le : (t + 1) / 2 ≤ 2 ^ n := by omega
      have h1le : t / 2 ≤ 2 ^ n := by omega
      rw [countWords_lt_nat n ((t + 1) / 2) h0le,
        countWords_lt_nat n (t / 2) h1le]
      omega

/-- Decode a one-hot bitstring (`0^i 1 0^k`) to its unique `true`-bit index `some i`, or `none`
if the bitstring does not contain exactly one `true` bit. -/
def oneHotIdx : Word → Option Nat
  | [] => none
  | true :: r => if r.all (!·) then some 0 else none
  | false :: r => (oneHotIdx r).map (· + 1)

/-- Indexed sum law via one-hot prefix encoding: counting `(idx, v)` of length `M + L` where `idx`
is one-hot at `i < m` (with `m ≤ M`) and `p i v = true` equals `∑_{i < m} countWords L (p i)`. -/
theorem countWords_oneHot :
    ∀ (M m L : Nat) (p : Nat → Word → Bool), m ≤ M →
      countWords (M + L)
        (fun w => match oneHotIdx (w.take M) with
          | some i => if i < m then p i (w.drop M) else false
          | none => false) =
        ((List.range m).map (fun i => countWords L (p i))).sum
  | 0, m, L, p, hm => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      simp [oneHotIdx]
  | M + 1, m, L, p, hm => by
      have hadd : M + 1 + L = (M + L) + 1 := by omega
      rw [hadd, countWords_succ]
      have htrue :
          countWords (M + L)
            (fun w => match oneHotIdx ((true :: w).take (M + 1)) with
              | some i => if i < m then p i ((true :: w).drop (M + 1)) else false
              | none => false) =
            if 0 < m then countWords L (p 0) else 0 := by
        have hcongr :
            countWords (M + L)
              (fun w => match oneHotIdx ((true :: w).take (M + 1)) with
                | some i => if i < m then p i ((true :: w).drop (M + 1)) else false
                | none => false) =
              countWords (M + L)
                (fun w => (w.take M).all (!·) && (if 0 < m then p 0 (w.drop M) else false)) := by
          apply countWords_congr
          intro w _
          simp only [List.take_succ_cons, List.drop_succ_cons, oneHotIdx]
          cases (w.take M).all (!·) <;> simp
        rw [hcongr, countWords_prod M L (fun u => u.all (!·))
            (fun v => if 0 < m then p 0 v else false), countWords_allFalse, Nat.one_mul]
        split_ifs <;> simp
      have hfalse :
          countWords (M + L)
            (fun w => match oneHotIdx ((false :: w).take (M + 1)) with
              | some i => if i < m then p i ((false :: w).drop (M + 1)) else false
              | none => false) =
            ((List.range (m - 1)).map (fun i => countWords L (p (i + 1)))).sum := by
        have hcongr :
            countWords (M + L)
              (fun w => match oneHotIdx ((false :: w).take (M + 1)) with
                | some i => if i < m then p i ((false :: w).drop (M + 1)) else false
                | none => false) =
              countWords (M + L)
                (fun w => match oneHotIdx (w.take M) with
                  | some i => if i < m - 1 then p (i + 1) (w.drop M) else false
                  | none => false) := by
          apply countWords_congr
          intro w _
          simp only [List.take_succ_cons, List.drop_succ_cons, oneHotIdx]
          cases oneHotIdx (w.take M) with
          | none => rfl
          | some i =>
              simp only [Option.map_some]
              have hiff : i + 1 < m ↔ i < m - 1 := by omega
              by_cases h1 : i + 1 < m
              · have h2 : i < m - 1 := hiff.mp h1
                simp [h1, h2]
              · have h2 : ¬ i < m - 1 := fun h => h1 (hiff.mpr h)
                simp [h1, h2]
        rw [hcongr, countWords_oneHot M (m - 1) L (fun i => p (i + 1)) (by omega)]
      rw [htrue, hfalse]
      cases m with
      | zero => simp
      | succ k =>
          simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          simp only [Function.comp_def]
          exact Nat.add_comm _ _

/-- Conjunction of `M` fixed-width length-`L` witness checks across a concatenated block vector of
length `M * L`. -/
def checkBlocks (L : Nat) : Nat → (Nat → Word → Bool) → Word → Bool
  | 0, _, _ => true
  | M + 1, pred, w => pred 0 (w.take L) && checkBlocks L M (fun i => pred (i + 1)) (w.drop L)

/-- Product counting law for `checkBlocks`: counting `M`-tuples of independent length-`L` witnesses
equals the exact product `∏_{i < M} countWords L (pred i)`. -/
theorem countWords_checkBlocks (L : Nat) :
    ∀ (M : Nat) (pred : Nat → Word → Bool),
      countWords (M * L) (checkBlocks L M pred) =
        ((List.range M).map (fun i => countWords L (pred i))).prod
  | 0, pred => by simp [checkBlocks]
  | M + 1, pred => by
      have hmul : (M + 1) * L = L + M * L := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul]
      have hcongr : countWords (L + M * L) (checkBlocks L (M + 1) pred) =
          countWords (L + M * L)
            (fun w => pred 0 (w.take L) && checkBlocks L M (fun i => pred (i + 1)) (w.drop L)) := by
        apply countWords_congr
        intro w _
        rfl
      rw [hcongr, countWords_prod, countWords_checkBlocks L M (fun i => pred (i + 1))]
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      rfl

/-! ## Section 2: Polynomial-Time Word, Arithmetic, and Query-List Combinators -/

/-- Every `CorePolyTimeFn` admits an explicit polynomial output-length bound. -/
theorem corePolyTimeFn_len_le {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d := by
  rcases hf with ⟨wf⟩
  exact ⟨wf.coeff, wf.deg, fun x => wf.toPolyWitness.len_le x⟩

/-- Every clocked `BinaryMachine` polynomial-time function admits a polynomial output-length
bound. -/
theorem bmPolyTimeFn_len_le {f : Word → Word} (hf : BMPolyTimeFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d :=
  corePolyTimeFn_len_le ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)

/-- Monotonicity helper: `1 ≤ (n + 1) ^ d` for all `n, d : Nat`. -/
theorem one_le_succ_pow (n d : Nat) : 1 ≤ (n + 1) ^ d :=
  Nat.one_le_pow d (n + 1) (Nat.succ_pos n)

/-- Polynomial dominance helper: any two polynomials `c₁ * (n + 1)^d₁` and `c₂ * (n + 1)^d₂` are
bounded above by `(c₁ + c₂) * (n + 1)^(max d₁ d₂)`. -/
theorem poly_add_le (c₁ d₁ c₂ d₂ n : Nat) :
    c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ ≤ (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := by
  have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d₂)
  have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d₂)
  have hm1 := Nat.mul_le_mul_left c₁ h1
  have hm2 := Nat.mul_le_mul_left c₂ h2
  rw [Nat.add_mul]
  omega

/-- Polynomial composition bound: substituting `m ≤ c₁ * (n + 1)^d₁` into `c₂ * (m + 1)^d₂`
is bounded by `c₂ * (c₁ + 1)^d₂ * (n + 1)^(d₁ * d₂)`. -/
theorem poly_comp_le {m n c₁ d₁ c₂ d₂ : Nat} (hm : m ≤ c₁ * (n + 1) ^ d₁) :
    c₂ * (m + 1) ^ d₂ ≤ c₂ * (c₁ + 1) ^ d₂ * (n + 1) ^ (d₁ * d₂) := by
  have h1 : 1 ≤ (n + 1) ^ d₁ := one_le_succ_pow n d₁
  have hm1 : m + 1 ≤ (c₁ + 1) * (n + 1) ^ d₁ := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : (m + 1) ^ d₂ ≤ (c₁ + 1) ^ d₂ * (n + 1) ^ (d₁ * d₂) := by
    calc (m + 1) ^ d₂
        ≤ ((c₁ + 1) * (n + 1) ^ d₁) ^ d₂ := Nat.pow_le_pow_left hm1 d₂
      _ = (c₁ + 1) ^ d₂ * ((n + 1) ^ d₁) ^ d₂ := Nat.mul_pow _ _ _
      _ = (c₁ + 1) ^ d₂ * (n + 1) ^ (d₁ * d₂) := by rw [Nat.pow_mul]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c₂ hpow

/-- Boolean negation of a singleton-bit `CorePolyTimeFn` predicate. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction of two singleton-bit `CorePolyTimeFn` predicates. -/
theorem core_andBool {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction of two singleton-bit `CorePolyTimeFn` predicates. -/
theorem core_orBool {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean exclusive-or of two singleton-bit `CorePolyTimeFn` predicates. -/
theorem core_xorBool {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [xor (p x) (q x)]) :=
  (core_iteBool hp (core_notBool hq) hq).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

/-- Unary-length encoding `x ↦ 1^{|x|}` lies in `CorePolyTimeFn`. -/
theorem core_unaryLen : CorePolyTimeFn (fun x => List.replicate x.length true) :=
  (core_unaryLenMul core_id (core_const [true])).of_eq fun x => by
    simp only [List.length_singleton, Nat.mul_one]

/-- Unary-length encoding composed with a `CorePolyTimeFn` function. -/
theorem core_unaryLen_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length true) :=
  core_comp core_unaryLen hf

/-- Reversing a binary word lies in `CorePolyTimeFn`. -/
theorem core_reverse : CorePolyTimeFn List.reverse := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_comp core_headBit hrem)
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hlen⟩
      | cons b rs =>
          exact ⟨rs, b :: out,
            by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hlen ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Testing whether every bit of a binary word is `false` lies in `CorePolyTimeFn`. -/
theorem core_allFalse : CorePolyTimeFn (fun w : Word => [w.all (!·)]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    if b then [false] else acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst (core_const [false]) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      cases fstWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc.length = 1) 1 0
    (fun _ => rfl)
    (fun _ b acc hl => by
      refine ⟨by rw [Nat.pow_zero, Nat.mul_one]; omega, ?_⟩
      dsimp only [step]
      cases b with
      | false => exact hl
      | true => rfl)
  have hfold : ∀ (xs : Word) (ok : Bool) (u : Word),
      xs.foldl (fun a b => step b a u) [ok] = [ok && xs.all (!·)] := by
    intro xs
    induction xs with
    | nil => intro ok u; simp
    | cons b bs ih =>
        intro ok u
        rw [List.foldl_cons]
        have hst : step b [ok] u = [ok && !b] := by
          dsimp only [step]
          cases b <;> cases ok <;> rfl
        rw [hst, ih (ok && !b) u]
        cases b <;> cases ok <;> simp
  exact hloop.of_eq fun w => by simpa using hfold w true w

/-- Dropping `|sndWord p|` leading bits from `fstWord p` lies in `CorePolyTimeFn`. -/
theorem core_dropUnary : CorePolyTimeFn (fun p : Word => (fstWord p).drop (sndWord p).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded core_snd core_fst hstep
    (fun u acc => acc.length ≤ u.length) 1 1
    (fun u => fstWord_length_le u)
    (fun u _ acc hle => ⟨by rw [Nat.one_mul, Nat.pow_one]; omega,
      le_trans (by dsimp only [step]; cases acc <;> simp) hle⟩)
  have hfold : ∀ (ys xs u : Word),
      ys.foldl (fun a b => step b a u) xs = xs.drop ys.length := by
    intro ys
    induction ys with
    | nil => intro xs u; simp
    | cons b ys ih =>
        intro xs u
        rw [List.foldl_cons]
        have hst : step b xs u = xs.tail := rfl
        rw [hst, ih xs.tail u]
        cases xs <;> simp
  exact hloop.of_eq fun p => hfold (sndWord p) (fstWord p) p

/-- Taking `|sndWord p|` leading bits from `fstWord p` lies in `CorePolyTimeFn`. -/
theorem core_takeUnary : CorePolyTimeFn (fun p : Word => (fstWord p).take (sndWord p).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_comp core_headBit hrem)
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_snd (core_pair core_fst (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (fstWord u).length)
    3 1
    (fun u => ⟨fstWord u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, haccEq, hlen⟩ => by
      subst haccEq
      have hfu := fstWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hlen⟩
      | cons b rs =>
          exact ⟨rs, b :: out,
            by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hlen ⊢; omega⟩)
  have hfold : ∀ (ys rem out u : Word),
      sndWord (ys.foldl (fun a b => step b a u) (pairWord rem out)) =
        (rem.take ys.length).reverse ++ out := by
    intro ys
    induction ys with
    | nil => intro rem out u; simp
    | cons b ys ih =>
        intro rem out u
        cases rem with
        | nil =>
            rw [List.foldl_cons]
            have hst : step b (pairWord [] out) u = pairWord [] out := by
              simp [step]
            rw [hst, ih [] out u]
            simp
        | cons b0 rs =>
            rw [List.foldl_cons]
            have hst : step b (pairWord (b0 :: rs) out) u = pairWord rs (b0 :: out) := by
              simp [step]
            rw [hst, ih rs (b0 :: out) u]
            simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
  exact (core_comp core_reverse (core_snd_of hloop)).of_eq fun p => by
    rw [hfold (sndWord p) (fstWord p) [] p, List.append_nil, List.reverse_reverse]

/-- Exact little-endian strict comparison `bitsToNat a < bitsToNat b` via LSB-to-MSB scan. -/
def ltBitsScan (a b : Word) (lt : Bool) : Nat → Bool
  | 0 => lt
  | k + 1 =>
      let ba := a.headD false
      let bb := b.headD false
      let lt' := if ba == bb then lt else bb
      ltBitsScan a.tail b.tail lt' k

/-- Correctness of `ltBitsScan` whenever the step budget covers both word lengths. -/
theorem ltBitsScan_eq :
    ∀ (k : Nat) (a b : Word) (lt : Bool),
      a.length ≤ k → b.length ≤ k →
      ltBitsScan a b lt k =
        if bitsToNat a == bitsToNat b then lt else decide (bitsToNat a < bitsToNat b)
  | 0, a, b, lt, ha, hb => by
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hb)
      subst ha0; subst hb0; rfl
  | k + 1, a, b, lt, ha, hb => by
      simp only [ltBitsScan]
      have ha' : a.tail.length ≤ k := by cases a with | nil => simp | cons _ _ => simp at ha ⊢; omega
      have hb' : b.tail.length ≤ k := by cases b with | nil => simp | cons _ _ => simp at hb ⊢; omega
      rw [ltBitsScan_eq k a.tail b.tail _ ha' hb']
      have hae : bitsToNat a = (if a.headD false then 1 else 0) + 2 * bitsToNat a.tail := by
        cases a with | nil => rfl | cons c cs => rfl
      have hbe : bitsToNat b = (if b.headD false then 1 else 0) + 2 * bitsToNat b.tail := by
        cases b with | nil => rfl | cons c cs => rfl
      rw [hae, hbe]
      cases ha0 : a.headD false <;> cases hb0 : b.headD false <;>
        by_cases heq : bitsToNat a.tail = bitsToNat b.tail
      · simp [heq]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, beq_iff_eq]
        have h1 : ¬ 2 * bitsToNat a.tail = 2 * bitsToNat b.tail := by omega
        simp only [h1, ↓reduceIte, heq]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      · simp [heq]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, beq_iff_eq]
        have h1 : ¬ 2 * bitsToNat a.tail = 1 + 2 * bitsToNat b.tail := by omega
        simp only [h1, ↓reduceIte, heq]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      · simp [heq]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, beq_iff_eq]
        have h1 : ¬ 1 + 2 * bitsToNat a.tail = 2 * bitsToNat b.tail := by omega
        simp only [h1, ↓reduceIte, heq]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      · simp [heq]
      · simp only [↓reduceIte, beq_iff_eq]
        have h1 : ¬ 1 + 2 * bitsToNat a.tail = 1 + 2 * bitsToNat b.tail := by omega
        simp only [h1, ↓reduceIte, heq]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- Little-endian binary strict comparison `bitsToNat (fstWord p) < bitsToNat (sndWord p)` lies in
`CorePolyTimeFn`. -/
theorem core_ltBits :
    CorePolyTimeFn (fun p : Word => [decide (bitsToNat (fstWord p) < bitsToNat (sndWord p))]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let ra := fstWord acc
    let rest := sndWord acc
    let rb := fstWord rest
    let lt := (sndWord rest).headD false
    let ba := ra.headD false
    let bb := rb.headD false
    let lt' := if ba == bb then lt else bb
    pairWord ra.tail (pairWord rb.tail [lt'])
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hra := core_fst_of hacc
  have hrest := core_snd_of hacc
  have hrb := core_fst_of hrest
  have hlt := core_snd_of hrest
  have hba : CorePolyTimeFn (fun p => [(fstWord (fstWord (sndWord p))).headD false]) :=
    (core_ite (core_comp core_headBit hra) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hbb : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
    (core_ite (core_comp core_headBit hrb) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases fstWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons b _ => cases b <;> rfl
  have hltb : CorePolyTimeFn (fun p => [(sndWord (sndWord (fstWord (sndWord p)))).headD false]) :=
    (core_ite (core_comp core_headBit hlt) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases sndWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons b _ => cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_tailW_of hra)
      (core_pair (core_tailW_of hrb)
        (core_ite (core_eq hba hbb) hltb hbb))).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (fstWord (sndWord p))).headD false <;>
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hloop := core_loopBits_bounded (core_append core_fst core_snd)
    (core_pair core_fst (core_pair core_snd (core_const [false]))) hstep
    (fun u acc => ∃ ra rb lt, acc = pairWord ra (pairWord rb [lt]) ∧
      ra.length ≤ (fstWord u).length ∧ rb.length ≤ (sndWord u).length) 5 1
    (fun u => ⟨fstWord u, sndWord u, false, rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨ra, rb, lt, haccEq, hla, hlb⟩ => by
      subst haccEq
      have hfu := fstWord_length_le u
      have hsu := sndWord_length_le u
      refine ⟨by rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      exact ⟨ra.tail, rb.tail, if ra.headD false == rb.headD false then lt else rb.headD false,
        by simp only [step, fstWord_pairWord, sndWord_pairWord, List.headD_cons],
        le_trans (by cases ra <;> simp) hla, le_trans (by cases rb <;> simp) hlb⟩)
  have hfold : ∀ (xs ra rb : Word) (lt : Bool) (u : Word),
      sndWord (sndWord (xs.foldl (fun a b => step b a u) (pairWord ra (pairWord rb [lt])))) =
        [ltBitsScan ra rb lt xs.length] := by
    intro xs
    induction xs with
    | nil => intro ra rb lt u; simp [ltBitsScan]
    | cons _ xs ih =>
        intro ra rb lt u
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
          List.length_cons, ltBitsScan]
        exact ih ra.tail rb.tail _ u
  exact (core_snd_of (core_snd_of hloop)).of_eq fun p => by
    rw [hfold (fstWord p ++ sndWord p) (fstWord p) (sndWord p) false p]
    rw [ltBitsScan_eq (fstWord p ++ sndWord p).length (fstWord p) (sndWord p) false
      (by simp) (by simp)]
    by_cases heq : bitsToNat (fstWord p) = bitsToNat (sndWord p)
    · simp [heq]
    · simp [heq]

/-- Little-endian binary addition step with carry (accumulating reversed output bits). -/
def addBitsLoop (a b revOut : Word) (c : Bool) : Nat → Word
  | 0 => if c then (true :: revOut).reverse else revOut.reverse
  | k + 1 =>
      let ba := a.headD false
      let bb := b.headD false
      let sumBit := xor (xor ba bb) c
      let c' := (ba && bb) || (c && (ba || bb))
      addBitsLoop a.tail b.tail (sumBit :: revOut) c' k

/-- Little-endian binary addition of two binary words. -/
def addBits (a b : Word) : Word :=
  addBitsLoop a b [] false (a.length + b.length)

private theorem bitsToNat_append_shift (u v : Word) :
    bitsToNat (u ++ v) = bitsToNat u + 2 ^ u.length * bitsToNat v := by
  induction u with
  | nil => simp [bitsToNat]
  | cons x xs ih =>
      simp only [List.cons_append, bitsToNat, List.length_cons, ih, Nat.pow_succ]
      ring

/-- Exact arithmetic invariant for `addBitsLoop`. -/
theorem bitsToNat_addBitsLoop :
    ∀ (k : Nat) (a b revOut : Word) (c : Bool),
      a.length ≤ k → b.length ≤ k →
      bitsToNat (addBitsLoop a b revOut c k) =
        bitsToNat revOut.reverse +
          2 ^ revOut.length * (bitsToNat a + bitsToNat b + if c then 1 else 0)
  | 0, a, b, revOut, c, ha, hb => by
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hb)
      subst ha0; subst hb0
      simp only [addBitsLoop, bitsToNat, Nat.add_zero]
      cases c with
      | false => simp
      | true =>
          simp only [↓reduceIte]
          rw [List.reverse_cons, bitsToNat_append_shift]
          simp [bitsToNat, List.length_reverse]
  | k + 1, a, b, revOut, c, ha, hb => by
      simp only [addBitsLoop]
      have ha' : a.tail.length ≤ k := by cases a with | nil => simp | cons _ _ => simp at ha ⊢; omega
      have hb' : b.tail.length ≤ k := by cases b with | nil => simp | cons _ _ => simp at hb ⊢; omega
      rw [bitsToNat_addBitsLoop k a.tail b.tail _ _ ha' hb']
      have hae : bitsToNat a = (if a.headD false then 1 else 0) + 2 * bitsToNat a.tail := by
        cases a with | nil => rfl | cons x xs => rfl
      have hbe : bitsToNat b = (if b.headD false then 1 else 0) + 2 * bitsToNat b.tail := by
        cases b with | nil => rfl | cons x xs => rfl
      rw [hae, hbe, List.reverse_cons, List.length_cons, Nat.pow_succ, bitsToNat_append_shift]
      simp only [List.length_reverse, bitsToNat, Nat.mul_zero, Nat.add_zero]
      cases a.headD false <;> cases b.headD false <;> cases c <;> simp <;> ring

/-- Exact arithmetic correctness of `addBits`: `bitsToNat (addBits a b) = bitsToNat a + bitsToNat b`. -/
theorem bitsToNat_addBits (a b : Word) :
    bitsToNat (addBits a b) = bitsToNat a + bitsToNat b := by
  unfold addBits
  rw [bitsToNat_addBitsLoop (a.length + b.length) a b [] false (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)]
  simp [bitsToNat]

/-- Little-endian binary addition `addBits` lies in `CorePolyTimeFn`. -/
theorem core_addBits : CorePolyTimeFn (fun p : Word => addBits (fstWord p) (sndWord p)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let r0 := sndWord acc
    if rem.isEmpty then acc
    else
      let ra := fstWord r0
      let r1 := sndWord r0
      let rb := fstWord r1
      let r2 := sndWord r1
      let revOut := fstWord r2
      let c := (sndWord r2).headD false
      let ba := ra.headD false
      let bb := rb.headD false
      let sumBit := xor (xor ba bb) c
      let c' := (ba && bb) || (c && (ba || bb))
      pairWord rem.tail (pairWord ra.tail (pairWord rb.tail (pairWord (sumBit :: revOut) [c'])))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hr0 := core_snd_of hacc
  have hra := core_fst_of hr0
  have hr1 := core_snd_of hr0
  have hrb := core_fst_of hr1
  have hr2 := core_snd_of hr1
  have hrev := core_fst_of hr2
  have hcW := core_snd_of hr2
  have hba : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
    (core_ite (core_comp core_headBit hra) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases fstWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons b _ => cases b <;> rfl
  have hbb : CorePolyTimeFn (fun p =>
      [(fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false]) :=
    (core_ite (core_comp core_headBit hrb) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases fstWord (sndWord (sndWord (fstWord (sndWord p)))) with
      | nil => rfl | cons b _ => cases b <;> rfl
  have hcb : CorePolyTimeFn (fun p =>
      [(sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).headD false]) :=
    (core_ite (core_comp core_headBit hcW) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) with
      | nil => rfl | cons b _ => cases b <;> rfl
  have hsum := core_xorBool (core_xorBool hba hbb) hcb
  have hc' := core_orBool (core_andBool hba hbb) (core_andBool hcb (core_orBool hba hbb))
  have hconsOut := core_iteBool hsum (core_consBit_of hrev true) (core_consBit_of hrev false)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_tailW_of hra)
          (core_pair (core_tailW_of hrb)
            (core_pair hconsOut hc'))))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons _ _ =>
          cases xor (xor ((fstWord (sndWord (fstWord (sndWord p)))).headD false)
            ((fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false))
            ((sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).headD false) <;> rfl
  have hinit : CorePolyTimeFn (fun u =>
      pairWord (fstWord u ++ sndWord u)
        (pairWord (fstWord u) (pairWord (sndWord u) (pairWord [] [false])))) :=
    core_pair (core_append core_fst core_snd)
      (core_pair core_fst (core_pair core_snd (core_pair (core_const []) (core_const [false]))))
  have hloop := core_loopBits_bounded (core_append core_fst core_snd) hinit hstep
    (fun u acc => ∃ rem ra rb revOut c,
      acc = pairWord rem (pairWord ra (pairWord rb (pairWord revOut [c]))) ∧
      rem.length + revOut.length = (fstWord u).length + (sndWord u).length ∧
      ra.length ≤ (fstWord u).length ∧ rb.length ≤ (sndWord u).length)
    16 1
    (fun u => ⟨fstWord u ++ sndWord u, fstWord u, sndWord u, [], false, rfl,
      by simp, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, ra, rb, revOut, c, haccEq, hsumLen, hla, hlb⟩ => by
      subst haccEq
      have hfu := fstWord_length_le u
      have hsu := sndWord_length_le u
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length,
          List.length_singleton, Nat.pow_one]
        omega
      · cases rem with
        | nil =>
            exact ⟨[], ra, rb, revOut, c,
              by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hsumLen, hla, hlb⟩
        | cons _ rs =>
            exact ⟨rs, ra.tail, rb.tail,
              xor (xor (ra.headD false) (rb.headD false)) c :: revOut,
              (ra.headD false && rb.headD false) || (c && (ra.headD false || rb.headD false)),
              by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
              by simp only [List.length_cons] at hsumLen ⊢; omega,
              le_trans (by cases ra <;> simp) hla, le_trans (by cases rb <;> simp) hlb⟩)
  have hfold : ∀ (xs rem ra rb revOut : Word) (c : Bool) (u : Word),
      rem.length = xs.length →
      let fin := sndWord (sndWord (sndWord
        (xs.foldl (fun a b => step b a u)
          (pairWord rem (pairWord ra (pairWord rb (pairWord revOut [c])))))))
      (if (sndWord fin).headD false then (true :: fstWord fin).reverse else (fstWord fin).reverse) =
        addBitsLoop ra rb revOut c xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro rem ra rb revOut c u _
        simp [addBitsLoop]
    | cons _ xs ih =>
        intro rem ra rb revOut c u hlen
        cases rem with
        | nil => simp at hlen
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
              List.length_cons, addBitsLoop]
            exact ih rs ra.tail rb.tail _ _ u (Nat.succ.inj hlen)
  have hfin := core_snd_of (core_snd_of (core_snd_of hloop))
  have hfinRev := core_comp core_reverse (core_fst_of hfin)
  have hfinRevCarry := core_comp core_reverse (core_consBit_of (core_fst_of hfin) true)
  exact (core_ite (core_snd_of hfin) hfinRevCarry hfinRev).of_eq fun p => by
    have hf := hfold (fstWord p ++ sndWord p) (fstWord p ++ sndWord p)
      (fstWord p) (sndWord p) [] false p rfl
    dsimp only at hf
    set fin := sndWord (sndWord (sndWord
      ((fstWord p ++ sndWord p).foldl (fun a b => step b a p)
        (pairWord (fstWord p ++ sndWord p)
          (pairWord (fstWord p) (pairWord (sndWord p) (pairWord [] [false])))))))
    have hfinEq :
        (if (sndWord fin).headD false then (true :: fstWord fin).reverse
        else (fstWord fin).reverse) = addBits (fstWord p) (sndWord p) := by
      simpa only [addBits, List.length_append] using hf
    cases hs : sndWord fin with
    | nil =>
        rw [hs] at hfinEq
        simpa [hs] using hfinEq
    | cons b bs =>
        rw [hs] at hfinEq
        cases b <;> simpa [hs] using hfinEq

/-- Canonical right-nested binary encoding of a list of binary words. -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encWordList ws)

/-- Every encoded list has length at least its element count. -/
theorem length_le_encWordList_length : ∀ ws : List Word, ws.length ≤ (encWordList ws).length
  | [] => Nat.le_refl 0
  | w :: ws => by
      simp only [encWordList, pairWord_length, List.length_cons]
      have ih := length_le_encWordList_length ws
      omega

/-- Every word in `ws` has length at most `(encWordList ws).length`. -/
theorem mem_length_le_encWordList_length :
    ∀ (ws : List Word) {q : Word}, q ∈ ws → q.length ≤ (encWordList ws).length
  | [], _, h => by cases h
  | w :: ws, q, h => by
      simp only [encWordList, pairWord_length]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have ih := mem_length_le_encWordList_length ws hmem
        omega

/-- A polynomial-time query-list generator `qs : Word → List Word`, witnessed by a physical clocked
`BinaryMachine` transducer emitting `encWordList (qs x)`. -/
def PolyQueryList (qs : Word → List Word) : Prop :=
  BMPolyTimeFn (fun x => encWordList (qs x))

/-- Every `PolyQueryList` admits a single polynomial `c * (|x| + 1)^d` bounding both the number
of queries `|(qs x)|` and the length `|q|` of every generated query `q ∈ qs x`. -/
theorem polyQueryList_bounds {qs : Word → List Word} (hqs : PolyQueryList qs) :
    ∃ c d : Nat, ∀ x : Word,
      (qs x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ qs x, q.length ≤ c * (x.length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := bmPolyTimeFn_len_le hqs
  refine ⟨c, d, fun x => ⟨le_trans (length_le_encWordList_length (qs x)) (hlen x),
    fun q hq => le_trans (mem_length_le_encWordList_length (qs x) hq) (hlen x)⟩⟩

/-! ## Section 3: Concrete Witness-Counting Complexity Classes -/

/-- A concrete polynomial-time fixed-length witness verifier backed by a physical clocked 3-symbol
`BinaryMachine` transducer (`BMPolyTimeFn`). -/
structure PolyVerifier where
  -- Computable Boolean verification predicate `eval x w`.
  eval : Word → Word → Bool
  -- Proof that `eval` is computable by a polynomial-time clocked `BinaryMachine`.
  poly : BMPolyTimeFn (fun p => [eval (fstWord p) (sndWord p)])
  -- Leading coefficient of the witness-length polynomial `wCoeff * (|x| + 1)^wDeg`.
  wCoeff : Nat
  -- Degree of the witness-length polynomial `wCoeff * (|x| + 1)^wDeg`.
  wDeg : Nat

/-- Fixed witness bit-length `wCoeff * (|x| + 1)^wDeg` of a `PolyVerifier` on input `x`. -/
def PolyVerifier.wLen (V : PolyVerifier) (x : Word) : Nat :=
  V.wCoeff * (x.length + 1) ^ V.wDeg

/-- Exact accepting witness count `#V(x) = |{w : |w| = V.wLen x | V.eval x w = true}|`. -/
def witnessCount (V : PolyVerifier) (x : Word) : Nat :=
  countWords (V.wLen x) (V.eval x)

/-- Witness count never exceeds `2 ^ (V.wLen x)`. -/
theorem witnessCount_le (V : PolyVerifier) (x : Word) :
    witnessCount V x ≤ 2 ^ (V.wLen x) :=
  countWords_le (V.wLen x) (V.eval x)

/-- Concrete deterministic polynomial time `P` (clocked 3-symbol `BinaryMachine` deciders). -/
def InP : ComplexityClass := fun L =>
  BMPolyTimeFn (fun x => [L x])

/-- `InP` agrees with `CorePolyTimeFn (fun x => [L x])`. -/
theorem inP_iff_corePolyTimeFn (L : Language) :
    InP L ↔ CorePolyTimeFn (fun x => [L x]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).symm

/-- `InP` agrees with `PNP.SecondOrderBoundedArith.InBM_P`. -/
theorem inP_iff_inBM_P (L : Language) :
    InP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inP_iff_corePolyTimeFn L).trans (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- `InP` agrees with `PNP.SATCertificate.InP`. -/
theorem inP_iff_satInP (L : Language) :
    InP L ↔ PNP.SATCertificate.InP L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_satInP L)

/-- Concrete nondeterministic polynomial time `NP`: `x ∈ L ↔ #V(x) ≥ 1`. -/
def InNP : ComplexityClass := fun L =>
  ∃ V : PolyVerifier, ∀ x : Word, L x = true ↔ 1 ≤ witnessCount V x

/-- Concrete `co-NP`: `x ∈ L ↔ #V(x) = 0`. -/
def InCoNP : ComplexityClass := fun L =>
  ∃ V : PolyVerifier, ∀ x : Word, L x = true ↔ witnessCount V x = 0

/-- Concrete unambiguous polynomial time `UP`: `∀ x, #V(x) ≤ 1` and `x ∈ L ↔ #V(x) = 1`. -/
def InUP : ComplexityClass := fun L =>
  ∃ V : PolyVerifier, (∀ x : Word, witnessCount V x ≤ 1) ∧
    ∀ x : Word, L x = true ↔ witnessCount V x = 1

/-- Concrete `co-UP`: complement of a `UP` language. -/
def InCoUP : ComplexityClass := fun L =>
  InUP (fun x => !L x)

/-- Concrete `FewP`: polynomially bounded witness count `#V(x) ≤ c * (|x| + 1)^d` and
`x ∈ L ↔ #V(x) ≥ 1`. -/
def InFewP : ComplexityClass := fun L =>
  ∃ (V : PolyVerifier) (c d : Nat),
    (∀ x : Word, witnessCount V x ≤ c * (x.length + 1) ^ d) ∧
    ∀ x : Word, L x = true ↔ 1 ≤ witnessCount V x

/-- Concrete `co-FewP`: complement of a `FewP` language. -/
def InCoFewP : ComplexityClass := fun L =>
  InFewP (fun x => !L x)

/-- Concrete parity polynomial time `⊕P`: `x ∈ L ↔ Odd (#V(x))`. -/
def InParityP : ComplexityClass := fun L =>
  ∃ V : PolyVerifier, ∀ x : Word, L x = true ↔ Odd (witnessCount V x)

/-- Concrete exact-counting class `C=P`: `∃ f` polynomial-time computable in binary such that
`x ∈ L ↔ #V(x) = f(x)`. -/
def InCeqP : ComplexityClass := fun L =>
  ∃ (V : PolyVerifier) (f : Word → Nat),
    BMPolyTimeFn (fun x => natToBits (f x)) ∧
    ∀ x : Word, L x = true ↔ witnessCount V x = f x

/-- Concrete `co-C=P`: complement of a `C=P` language. -/
def InCoCeqP : ComplexityClass := fun L =>
  InCeqP (fun x => !L x)

/-- Concrete gap-`{0, 1}` exact counting class `SPP`: `∃ g` polynomial-time computable in binary
such that `∀ x, #V(x) ∈ {g(x), g(x) + 1}` and `x ∈ L ↔ #V(x) = g(x) + 1`. -/
def InSPP : ComplexityClass := fun L =>
  ∃ (V : PolyVerifier) (g : Word → Nat),
    BMPolyTimeFn (fun x => natToBits (g x)) ∧
    (∀ x : Word, witnessCount V x = g x ∨ witnessCount V x = g x + 1) ∧
    ∀ x : Word, L x = true ↔ witnessCount V x = g x + 1

/-- `InCoNP L` holds if and only if the complement of `L` lies in `InNP`. -/
theorem inCoNP_iff_compl_inNP (L : Language) :
    InCoNP L ↔ InNP (fun x => !L x) := by
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨V, fun x => ?_⟩
    cases hL : L x
    · have hne : witnessCount V x ≠ 0 := by
        intro h0
        have := (hV x).mpr h0
        rw [hL] at this
        cases this
      have hpos : 1 ≤ witnessCount V x := Nat.pos_of_ne_zero hne
      simp [hL, hpos]
    · have h0 : witnessCount V x = 0 := (hV x).mp hL
      simp [hL, h0]
  · rintro ⟨V, hV⟩
    refine ⟨V, fun x => ?_⟩
    cases hL : L x
    · have hpos : 1 ≤ witnessCount V x := (hV x).mp (by simp [hL])
      simp; omega
    · have h0 : ¬ 1 ≤ witnessCount V x := by
        intro hpos
        have := (hV x).mpr hpos
        simp [hL] at this
      simp; omega

/-! ## Section 4: Feasible Closure Operators and Universal Closure Lattice Implications -/

/-- Pointwise language union `A ∪ B`. -/
def langUnion (A B : Language) : Language := fun x => A x || B x

/-- Pointwise language intersection `A ∩ B`. -/
def langInter (A B : Language) : Language := fun x => A x && B x

/-- Pointwise language complement `¬ A`. -/
def langCompl (A : Language) : Language := fun x => !A x

/-- Pointwise symmetric difference `A △ B`. -/
def langSymDiff (A B : Language) : Language := fun x => xor (A x) (B x)

/-- Marked disjoint join `A ⊕ B = {0x | x ∈ A} ∪ {1x | x ∈ B}`. -/
def langJoin (A B : Language) : Language
  | [] => false
  | false :: x => A x
  | true :: x => B x

/-- Polynomial-bounded union `⋃_{i < c * (|x|+1)^d} {x | ⟨x, 1^i⟩ ∈ A}`. -/
def langPolyUnion (A : Language) (c d : Nat) : Language := fun x =>
  (List.range (c * (x.length + 1) ^ d)).any (fun i => A (pairWord x (List.replicate i true)))

/-- Polynomial-bounded intersection `⋂_{i < c * (|x|+1)^d} {x | ⟨x, 1^i⟩ ∈ A}`. -/
def langPolyInter (A : Language) (c d : Nat) : Language := fun x =>
  (List.range (c * (x.length + 1) ^ d)).all (fun i => A (pairWord x (List.replicate i true)))

/-- Polynomial-time many-one reducibility `L ≤_m^p A`. -/
def RedM (L A : Language) : Prop :=
  ∃ f : Word → Word, BMPolyTimeFn f ∧ ∀ x : Word, L x = A (f x)

/-- Polynomial-time 1-truth-table reducibility `L ≤_{1-tt}^p A`. -/
def Red1TT (L A : Language) : Prop :=
  ∃ (q : Word → Word) (f0 f1 : Language),
    BMPolyTimeFn q ∧ InP f0 ∧ InP f1 ∧
    ∀ x : Word, L x = if A (q x) then f1 x else f0 x

/-- Polynomial-time conjunctive truth-table reducibility `L ≤_{ctt}^p A`. -/
def RedCTT (L A : Language) : Prop :=
  ∃ qs : Word → List Word, PolyQueryList qs ∧ ∀ x : Word, L x = (qs x).all A

/-- Polynomial-time disjunctive truth-table reducibility `L ≤_{dtt}^p A`. -/
def RedDTT (L A : Language) : Prop :=
  ∃ qs : Word → List Word, PolyQueryList qs ∧ ∀ x : Word, L x = (qs x).any A

/-- Pointwise monotonicity of a truth-table evaluator `eval x a` on length-`|(qs x)|` answer
vectors. -/
def IsMonotoneEval (qs : Word → List Word) (eval : Word → Word → Bool) : Prop :=
  ∀ (x a b : Word),
    a.length = (qs x).length → b.length = (qs x).length →
    (∀ i : Nat, a.getD i false = true → b.getD i false = true) →
    eval x a = true → eval x b = true

/-- Polynomial-time positive (monotone) truth-table reducibility `L ≤_{pos}^p A`. -/
def RedPosTT (L A : Language) : Prop :=
  ∃ (qs : Word → List Word) (eval : Word → Word → Bool),
    PolyQueryList qs ∧
    BMPolyTimeFn (fun p => [eval (fstWord p) (sndWord p)]) ∧
    IsMonotoneEval qs eval ∧
    ∀ x : Word, L x = eval x ((qs x).map A)

/-- General polynomial-time non-adaptive truth-table reducibility `L ≤_{tt}^p A`. -/
def RedTT (L A : Language) : Prop :=
  ∃ (qs : Word → List Word) (eval : Word → Word → Bool),
    PolyQueryList qs ∧
    BMPolyTimeFn (fun p => [eval (fstWord p) (sndWord p)]) ∧
    ∀ x : Word, L x = eval x ((qs x).map A)

/-- Polynomial-time strict-majority reducibility `L ≤_{maj}^p A` (`|qs| < 2 * |{q ∈ qs | A q}|`). -/
def RedMaj (L A : Language) : Prop :=
  ∃ qs : Word → List Word, PolyQueryList qs ∧
    ∀ x : Word, L x = decide ((qs x).length < 2 * ((qs x).filter A).length)

/-- Polynomial-time parity reducibility `L ≤_{⊕}^p A` (`Odd |{q ∈ qs | A q}|`). -/
def RedXor (L A : Language) : Prop :=
  ∃ qs : Word → List Word, PolyQueryList qs ∧
    ∀ x : Word, L x = decide (Odd ((qs x).filter A).length)

/-- Concrete clocked adaptive polynomial-time oracle machine for `≤_T^p`. -/
structure PolyOracleRed where
  -- Initial machine configuration from input `x`.
  init : Word → Word
  -- Polynomial-time computability of `init`.
  init_poly : BMPolyTimeFn init
  -- Extract the next oracle query from the current configuration.
  nextQuery : Word → Word
  -- Polynomial-time computability of `nextQuery`.
  nextQuery_poly : BMPolyTimeFn nextQuery
  -- Transition configuration given the oracle's Boolean reply.
  step : Word → Bool → Word
  -- Polynomial-time computability of `step`.
  step_poly : BMPolyTimeFn (fun p => step (fstWord p) ((sndWord p).headD false))
  -- Final acceptance decision from the terminal configuration.
  accept : Word → Bool
  -- Polynomial-time computability of `accept`.
  accept_poly : BMPolyTimeFn (fun s => [accept s])
  -- Leading coefficient of the query-count polynomial `qCoeff * (|x| + 1)^qDeg`.
  qCoeff : Nat
  -- Degree of the query-count polynomial `qCoeff * (|x| + 1)^qDeg`.
  qDeg : Nat
  -- Leading coefficient of the state-length polynomial `sCoeff * (|x| + 1)^sDeg`.
  sCoeff : Nat
  -- Degree of the state-length polynomial `sCoeff * (|x| + 1)^sDeg`.
  sDeg : Nat
  -- Uniform polynomial bound on configuration length under any oracle answer sequence.
  state_bound : ∀ (x : Word) (a : Word),
    (a.foldl (fun s b => step s b) (init x)).length ≤ sCoeff * (x.length + 1) ^ sDeg

/-- Run a `PolyOracleRed` for `k` adaptive steps against oracle `A`, returning the terminal state. -/
def PolyOracleRed.runSteps (R : PolyOracleRed) (A : Language) : Nat → Word → Word
  | 0, s => s
  | k + 1, s => R.runSteps A k (R.step s (A (R.nextQuery s)))

/-- Execute a `PolyOracleRed` on input `x` with oracle `A`. -/
def PolyOracleRed.run (R : PolyOracleRed) (A : Language) (x : Word) : Bool :=
  R.accept (R.runSteps A (R.qCoeff * (x.length + 1) ^ R.qDeg) (R.init x))

/-- Adaptive polynomial-time Turing reducibility `L ≤_T^p A`. -/
def RedT (L A : Language) : Prop :=
  ∃ R : PolyOracleRed, ∀ x : Word, L x = R.run A x

/-- Closure of a complexity class `C` under finite union `∪`. -/
def ClosedUnderUnion (C : ComplexityClass) : Prop :=
  ∀ A B, C A → C B → C (langUnion A B)

/-- Closure of a complexity class `C` under finite intersection `∩`. -/
def ClosedUnderInter (C : ComplexityClass) : Prop :=
  ∀ A B, C A → C B → C (langInter A B)

/-- Closure of a complexity class `C` under complementation `¬`. -/
def ClosedUnderCompl (C : ComplexityClass) : Prop :=
  ∀ A, C A → C (langCompl A)

/-- Closure of a complexity class `C` under symmetric difference `△`. -/
def ClosedUnderSymDiff (C : ComplexityClass) : Prop :=
  ∀ A B, C A → C B → C (langSymDiff A B)

/-- Closure of a complexity class `C` under marked disjoint join `A ⊕ B`. -/
def ClosedUnderJoin (C : ComplexityClass) : Prop :=
  ∀ A B, C A → C B → C (langJoin A B)

/-- Closure of a complexity class `C` under polynomial-bounded unions. -/
def ClosedUnderPolyUnion (C : ComplexityClass) : Prop :=
  ∀ A c d, C A → C (langPolyUnion A c d)

/-- Closure of a complexity class `C` under polynomial-bounded intersections. -/
def ClosedUnderPolyInter (C : ComplexityClass) : Prop :=
  ∀ A c d, C A → C (langPolyInter A c d)

/-- Closure of a complexity class `C` under `≤_m^p`. -/
def ClosedUnderRedM (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedM L A → C L

/-- Closure of a complexity class `C` under `≤_{1-tt}^p`. -/
def ClosedUnderRed1TT (C : ComplexityClass) : Prop :=
  ∀ L A, C A → Red1TT L A → C L

/-- Closure of a complexity class `C` under `≤_{ctt}^p`. -/
def ClosedUnderRedCTT (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedCTT L A → C L

/-- Closure of a complexity class `C` under `≤_{dtt}^p`. -/
def ClosedUnderRedDTT (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedDTT L A → C L

/-- Closure of a complexity class `C` under `≤_{pos}^p`. -/
def ClosedUnderRedPosTT (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedPosTT L A → C L

/-- Closure of a complexity class `C` under `≤_{tt}^p`. -/
def ClosedUnderRedTT (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedTT L A → C L

/-- Closure of a complexity class `C` under `≤_T^p`. -/
def ClosedUnderRedT (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedT L A → C L

/-- Closure of a complexity class `C` under polynomial-time majority `≤_{maj}^p`. -/
def ClosedUnderMaj (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedMaj L A → C L

/-- Closure of a complexity class `C` under polynomial-time parity `≤_{⊕}^p`. -/
def ClosedUnderXor (C : ComplexityClass) : Prop :=
  ∀ L A, C A → RedXor L A → C L

/-! ### Universal Closure Lattice Implications -/

private theorem core_foldl_xor :
    CorePolyTimeFn (fun w : Word => [w.foldl xor false]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    if b then [!(acc.headD false)] else acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst
      (core_ite (core_fst_of core_snd) (core_const [false]) (core_const [true]))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      cases fstWord p with
      | nil => rfl
      | cons b _ =>
          cases b with
          | false => rfl
          | true => cases fstWord (sndWord p) with | nil => rfl | cons a _ => cases a <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [false]) hstep
    (fun _ acc => acc.length = 1) 1 0
    (fun _ => rfl)
    (fun _ b acc hl => by
      refine ⟨by rw [Nat.pow_zero, Nat.mul_one]; omega, ?_⟩
      dsimp only [step]
      cases b with
      | false => exact hl
      | true => rfl)
  have hfold : ∀ (xs : Word) (a : Bool) (u : Word),
      xs.foldl (fun acc b => step b acc u) [a] = [xs.foldl xor a] := by
    intro xs
    induction xs with
    | nil => intro a u; rfl
    | cons b bs ih =>
        intro a u
        rw [List.foldl_cons]
        have hst : step b [a] u = [xor a b] := by
          dsimp only [step]
          cases b <;> cases a <;> rfl
        rw [hst, ih (xor a b) u]
        rfl
  exact hloop.of_eq fun w => hfold w false w

private theorem foldl_xor_eq_odd_filter :
    ∀ (ws : List Word) (A : Language) (init : Bool),
      (ws.map A).foldl xor init =
        if init then decide (¬ Odd (ws.filter A).length)
        else decide (Odd (ws.filter A).length)
  | [], A, init => by cases init <;> simp
  | w :: ws, A, init => by
      simp only [List.map_cons, List.foldl_cons, List.filter_cons]
      rw [foldl_xor_eq_odd_filter ws A (xor init (A w))]
      cases hA : A w <;> cases init <;> simp only [Bool.xor_false, Bool.xor_true,
        List.length_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      · exact decide_eq_decide.mpr Nat.odd_add_one.symm
      · exact decide_eq_decide.mpr ⟨fun hodd h1 => Nat.odd_add_one.mp h1 hodd,
          fun hno => Classical.byContradiction fun hne => hno (Nat.odd_add_one.mpr hne)⟩

private theorem core_majority_eval :
    CorePolyTimeFn (fun w : Word => [decide (w.length < 2 * (w.filter id).length)]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    let rem := fstWord acc
    let r0 := sndWord acc
    if rem.isEmpty then acc
    else
      let tr := fstWord r0
      let fl := sndWord r0
      if b then pairWord rem.tail (pairWord (true :: tr) fl)
      else pairWord rem.tail (pairWord tr (true :: fl))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hr0 := core_snd_of hacc
  have htr := core_fst_of hr0
  have hfl := core_snd_of hr0
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite core_fst
        (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of htr true) hfl))
        (core_pair (core_tailW_of hrem) (core_pair htr (core_consBit_of hfl true))))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons _ _ =>
          cases fstWord p with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem tr fl, acc = pairWord rem (pairWord tr fl) ∧
      rem.length + tr.length + fl.length = u.length) 6 1
    (fun u => ⟨u, [], [], rfl, by simp⟩)
    (fun u b acc ⟨rem, tr, fl, haccEq, hlen⟩ => by
      subst haccEq
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], tr, fl, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hlen⟩
      | cons _ rs =>
          cases b with
          | true =>
              exact ⟨rs, true :: tr, fl,
                by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.tail_cons],
                by simp only [List.length_cons] at hlen ⊢; omega⟩
          | false =>
              exact ⟨rs, tr, true :: fl,
                by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.tail_cons],
                by simp only [List.length_cons] at hlen ⊢; omega⟩)
  have hfold : ∀ (xs rem tr fl u : Word), rem.length = xs.length →
      let res := sndWord (xs.foldl (fun a b => step b a u) (pairWord rem (pairWord tr fl)))
      (fstWord res).length = tr.length + (xs.filter id).length ∧
      (sndWord res).length = fl.length + (xs.length - (xs.filter id).length) := by
    intro xs
    induction xs with
    | nil => intro rem tr fl u _; simp
    | cons b bs ih =>
        intro rem tr fl u hlen
        cases rem with
        | nil => simp at hlen
        | cons _ rs =>
            cases b with
            | true =>
                rw [List.foldl_cons]
                have hst' : ∀ b0 : Bool, step true (pairWord (b0 :: rs) (pairWord tr fl)) u =
                    pairWord rs (pairWord (true :: tr) fl) := fun _ => by simp [step]
                rw [hst']
                rcases ih rs (true :: tr) fl u (Nat.succ.inj hlen) with ⟨h1, h2⟩
                have hle := List.length_filter_le id bs
                simp only [List.filter_cons, id_eq, ↓reduceIte, List.length_cons] at h1 h2 ⊢
                exact ⟨by omega, by omega⟩
            | false =>
                rw [List.foldl_cons]
                have hst' : ∀ b0 : Bool, step false (pairWord (b0 :: rs) (pairWord tr fl)) u =
                    pairWord rs (pairWord tr (true :: fl)) := fun _ => by simp [step]
                rw [hst']
                rcases ih rs tr (true :: fl) u (Nat.succ.inj hlen) with ⟨h1, h2⟩
                have hle := List.length_filter_le id bs
                simp only [List.filter_cons, id_eq, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at h1 h2 ⊢
                exact ⟨by omega, by omega⟩
  have hres := core_snd_of hloop
  exact (core_notBool (core_isNil_of (core_comp core_dropUnary hres))).of_eq fun w => by
    have hf := hfold w w [] [] w rfl
    dsimp only at hf
    have hle := List.length_filter_le id w
    have hdrop :
        ((fstWord (sndWord (w.foldl (fun a b => step b a w)
          (pairWord w (pairWord [] []))))).drop
          (sndWord (sndWord (w.foldl (fun a b => step b a w)
            (pairWord w (pairWord [] []))))).length).isEmpty =
        !decide (w.length < 2 * (w.filter id).length) := by
      apply Bool.eq_iff_iff.mpr
      rw [List.isEmpty_iff_length_eq_zero, List.length_drop, hf.1, hf.2]
      simp only [List.length_nil, Nat.zero_add, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    simp only [hdrop, Bool.not_not]

private theorem isEmpty_pairWord (x y : Word) : (pairWord x y).isEmpty = false := by
  cases h : pairWord x y with
  | nil =>
      have hl := pairWord_length x y
      rw [h, List.length_nil] at hl
      omega
  | cons _ _ => rfl

/-- Every non-adaptive truth-table reduction `L ≤_{tt}^p A` is simulated by an adaptive
`PolyOracleRed` (`L ≤_T^p A`). -/
theorem redTT_imp_redT {L A : Language} (h : RedTT L A) : RedT L A := by
  rcases h with ⟨qs, eval, hqs, heval, hspec⟩
  obtain ⟨cQ, dQ, hqLen⟩ := bmPolyTimeFn_len_le hqs
  have hqsCore : CorePolyTimeFn (fun x => encWordList (qs x)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs
  have hevalCore : CorePolyTimeFn (fun p => [eval (fstWord p) (sndWord p)]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr heval
  let initFn : Word → Word := fun x => pairWord x (pairWord (encWordList (qs x)) [])
  let nextQFn : Word → Word := fun s => fstWord (fstWord (sndWord s))
  let stepFn : Word → Bool → Word := fun s b =>
    let x := fstWord s
    let rem := fstWord (sndWord s)
    let revAns := sndWord (sndWord s)
    if rem.isEmpty then s else pairWord x (pairWord (sndWord rem) (b :: revAns))
  let accFn : Word → Bool := fun s =>
    eval (fstWord s) (sndWord (sndWord s)).reverse
  have hinitPoly : BMPolyTimeFn initFn :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_pair core_id (core_pair hqsCore (core_const [])))
  have hnextPoly : BMPolyTimeFn nextQFn :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_fst_of (core_fst_of core_snd))
  have hstepPoly : BMPolyTimeFn (fun p => stepFn (fstWord p) ((sndWord p).headD false)) := by
    have hs := core_fst
    have hx := core_fst_of hs
    have hr := core_snd_of hs
    have hrem := core_fst_of hr
    have hans := core_snd_of hr
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact (core_ite (core_isNil_of hrem) hs
      (core_pair hx (core_pair (core_snd_of hrem)
        (core_ite (core_comp core_headBit core_snd)
          (core_consBit_of hans true) (core_consBit_of hans false))))).of_eq fun p => by
      dsimp only [stepFn]
      cases fstWord (sndWord (fstWord p)) with
      | nil => rfl
      | cons _ _ =>
          cases sndWord p with | nil => rfl | cons b _ => cases b <;> rfl
  have haccPoly : BMPolyTimeFn (fun s => [accFn s]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_comp hevalCore
        (core_pair core_fst (core_comp core_reverse (core_snd_of core_snd)))).of_eq fun s => by
        simp [accFn])
  have hfoldInv : ∀ (x : Word) (a : Word),
      ∃ (ws : List Word) (revAns : Word),
        a.foldl (fun s b => stepFn s b) (initFn x) =
          pairWord x (pairWord (encWordList ws) revAns) ∧
        (encWordList ws).length + revAns.length ≤ (encWordList (qs x)).length := by
    intro x a
    induction a using List.reverseRecOn with
    | nil => exact ⟨qs x, [], rfl, by simp⟩
    | append_singleton a b ih =>
        rcases ih with ⟨ws, revAns, heq, hle⟩
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, heq]
        cases ws with
        | nil =>
            exact ⟨[], revAns, by simp [stepFn, encWordList], hle⟩
        | cons w rest =>
            have hne : (pairWord w (encWordList rest)).isEmpty = false :=
              isEmpty_pairWord w (encWordList rest)
            refine ⟨rest, b :: revAns, ?_, ?_⟩
            · simp only [stepFn, encWordList, fstWord_pairWord, sndWord_pairWord, hne,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [encWordList, pairWord_length] at hle
              simp only [List.length_cons]
              omega
  have hrun : ∀ (x : Word) (k : Nat) (ws : List Word) (revAns : Word),
      ws.length ≤ k →
      PolyOracleRed.runSteps
        ⟨initFn, hinitPoly, nextQFn, hnextPoly, stepFn, hstepPoly, accFn, haccPoly,
          cQ, dQ, 3 * cQ + 6, max dQ 1, fun u a => by
            rcases hfoldInv u a with ⟨ws', rev', heq, hle⟩
            rw [heq, pairWord_length, pairWord_length]
            have hq := hqLen u
            have h1 : 1 ≤ (u.length + 1) ^ max dQ 1 := one_le_succ_pow u.length (max dQ 1)
            have hqPow : (u.length + 1) ^ dQ ≤ (u.length + 1) ^ max dQ 1 :=
              Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_left dQ 1)
            have huPow : u.length + 1 ≤ (u.length + 1) ^ max dQ 1 :=
              Nat.le_self_pow (by omega) (u.length + 1)
            have hqLe : cQ * (u.length + 1) ^ dQ ≤ cQ * (u.length + 1) ^ max dQ 1 :=
              Nat.mul_le_mul_left cQ hqPow
            rw [Nat.add_mul, Nat.mul_assoc]
            omega⟩
        A k (pairWord x (pairWord (encWordList ws) revAns)) =
        pairWord x (pairWord [] ((ws.map A).reverse ++ revAns)) := by
    intro x k
    induction k with
    | zero =>
        intro ws revAns hlen
        have hws : ws = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hws
        simp [PolyOracleRed.runSteps, encWordList]
    | succ k ih =>
        intro ws revAns hlen
        cases ws with
        | nil =>
            simp only [PolyOracleRed.runSteps, stepFn, encWordList, fstWord_pairWord,
              sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            exact ih [] revAns (Nat.zero_le _)
        | cons w rest =>
            have hne : (pairWord w (encWordList rest)).isEmpty = false :=
              isEmpty_pairWord w (encWordList rest)
            simp only [PolyOracleRed.runSteps, nextQFn, stepFn, encWordList,
              fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]
            rw [ih rest (A w :: revAns) (by simp at hlen; omega)]
            simp [List.reverse_cons, List.append_assoc]
  refine ⟨⟨initFn, hinitPoly, nextQFn, hnextPoly, stepFn, hstepPoly, accFn, haccPoly,
    cQ, dQ, 3 * cQ + 6, max dQ 1, fun u a => by
      rcases hfoldInv u a with ⟨ws', rev', heq, hle⟩
      rw [heq, pairWord_length, pairWord_length]
      have hq := hqLen u
      have h1 : 1 ≤ (u.length + 1) ^ max dQ 1 := one_le_succ_pow u.length (max dQ 1)
      have hqPow : (u.length + 1) ^ dQ ≤ (u.length + 1) ^ max dQ 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (le_max_left dQ 1)
      have huPow : u.length + 1 ≤ (u.length + 1) ^ max dQ 1 :=
        Nat.le_self_pow (by omega) (u.length + 1)
      have hqLe : cQ * (u.length + 1) ^ dQ ≤ cQ * (u.length + 1) ^ max dQ 1 :=
        Nat.mul_le_mul_left cQ hqPow
      rw [Nat.add_mul, Nat.mul_assoc]
      omega⟩, fun x => ?_⟩
  unfold PolyOracleRed.run
  rw [hspec x, hrun x (cQ * (x.length + 1) ^ dQ) (qs x) []
    (le_trans (length_le_encWordList_length (qs x)) (hqLen x))]
  simp [accFn]

/-- Closure under `≤_T^p` implies closure under `≤_{tt}^p`. -/
theorem closed_redT_imp_redTT {C : ComplexityClass} (h : ClosedUnderRedT C) :
    ClosedUnderRedTT C :=
  fun _ _ hA hred => h _ _ hA (redTT_imp_redT hred)

/-- Every `≤_{pos}^p` reduction is a `≤_{tt}^p` reduction. -/
theorem redPosTT_imp_redTT {L A : Language} (h : RedPosTT L A) : RedTT L A := by
  rcases h with ⟨qs, eval, hqs, heval, _, hspec⟩
  exact ⟨qs, eval, hqs, heval, hspec⟩

/-- Closure under `≤_{tt}^p` implies closure under `≤_{pos}^p`. -/
theorem closed_redTT_imp_redPosTT {C : ComplexityClass} (h : ClosedUnderRedTT C) :
    ClosedUnderRedPosTT C :=
  fun _ _ hA hred => h _ _ hA (redPosTT_imp_redTT hred)

/-- Every `≤_{1-tt}^p` reduction is a `≤_{tt}^p` reduction. -/
theorem red1TT_imp_redTT {L A : Language} (h : Red1TT L A) : RedTT L A := by
  rcases h with ⟨q, f0, f1, hq, hf0, hf1, hspec⟩
  have hqCore : CorePolyTimeFn q := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hq
  have hf0Core : CorePolyTimeFn (fun x => [f0 x]) := (inP_iff_corePolyTimeFn _).mp hf0
  have hf1Core : CorePolyTimeFn (fun x => [f1 x]) := (inP_iff_corePolyTimeFn _).mp hf1
  refine ⟨fun x => [q x], fun x a => if a.headD false then f1 x else f0 x, ?_, ?_, fun x => ?_⟩
  · exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair hqCore (core_const []))
  · refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    exact (core_ite (core_comp core_headBit core_snd)
      (core_comp hf1Core core_fst) (core_comp hf0Core core_fst)).of_eq fun p => by
      cases sndWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  · simp [hspec x]

/-- Closure under `≤_{tt}^p` implies closure under `≤_{1-tt}^p`. -/
theorem closed_redTT_imp_red1TT {C : ComplexityClass} (h : ClosedUnderRedTT C) :
    ClosedUnderRed1TT C :=
  fun _ _ hA hred => h _ _ hA (red1TT_imp_redTT hred)

/-- Every `≤_m^p` reduction is a `≤_{1-tt}^p` reduction. -/
theorem redM_imp_red1TT {L A : Language} (h : RedM L A) : Red1TT L A := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨f, fun _ => false, fun _ => true, hf,
    bmPolyTimeFn_const [false], bmPolyTimeFn_const [true], fun x => ?_⟩
  rw [hspec x]
  cases A (f x) <;> rfl

/-- Language complementation is a `≤_{1-tt}^p` reduction. -/
theorem compl_red1TT (A : Language) : Red1TT (langCompl A) A := by
  refine ⟨fun x => x, fun _ => true, fun _ => false, bmPolyTimeFn_id,
    bmPolyTimeFn_const [true], bmPolyTimeFn_const [false], fun x => ?_⟩
  unfold langCompl
  cases A x <;> rfl

/-- Closure under `≤_{1-tt}^p` implies closure under both `Compl` and `≤_m^p`. -/
theorem closed_red1TT_imp_compl_and_redM {C : ComplexityClass} (h : ClosedUnderRed1TT C) :
    ClosedUnderCompl C ∧ ClosedUnderRedM C :=
  ⟨fun A hA => h (langCompl A) A hA (compl_red1TT A),
   fun L A hA hred => h L A hA (redM_imp_red1TT hred)⟩

/-- Closure under `≤_{tt}^p` implies closure under `Compl`. -/
theorem closed_redTT_imp_compl {C : ComplexityClass} (h : ClosedUnderRedTT C) :
    ClosedUnderCompl C :=
  (closed_red1TT_imp_compl_and_redM (closed_redTT_imp_red1TT h)).1

/-- Every `≤_{maj}^p` reduction is a `≤_{tt}^p` reduction. -/
theorem redMaj_imp_redTT {L A : Language} (h : RedMaj L A) : RedTT L A := by
  rcases h with ⟨qs, hqs, hspec⟩
  refine ⟨qs, fun _ a => decide (a.length < 2 * (a.filter id).length), hqs,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_majority_eval core_snd), fun x => ?_⟩
  dsimp only
  rw [hspec x, List.length_map, List.filter_map]
  simp

/-- Closure under `≤_{tt}^p` implies closure under `Maj`-closure (`≤_{maj}^p`). -/
theorem closed_redTT_imp_maj {C : ComplexityClass} (h : ClosedUnderRedTT C) :
    ClosedUnderMaj C :=
  fun _ _ hA hred => h _ _ hA (redMaj_imp_redTT hred)

/-- Every `≤_{⊕}^p` reduction is a `≤_{tt}^p` reduction. -/
theorem redXor_imp_redTT {L A : Language} (h : RedXor L A) : RedTT L A := by
  rcases h with ⟨qs, hqs, hspec⟩
  refine ⟨qs, fun _ a => a.foldl xor false, hqs,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_foldl_xor core_snd), fun x => ?_⟩
  dsimp only
  rw [hspec x, foldl_xor_eq_odd_filter (qs x) A false]
  rfl

/-- Closure under `≤_{tt}^p` implies closure under `⊕`-closure (`≤_{⊕}^p`). -/
theorem closed_redTT_imp_xor {C : ComplexityClass} (h : ClosedUnderRedTT C) :
    ClosedUnderXor C :=
  fun _ _ hA hred => h _ _ hA (redXor_imp_redTT hred)

private theorem core_allTrue : CorePolyTimeFn (fun w : Word => [w.all id]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    if b then acc else [false]
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst (core_fst_of core_snd) (core_const [false])).of_eq fun p => by
      dsimp only [step]
      cases fstWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc.length = 1) 1 0
    (fun _ => rfl)
    (fun _ b acc hl => by
      refine ⟨by rw [Nat.pow_zero, Nat.mul_one]; omega, ?_⟩
      dsimp only [step]
      cases b with
      | true => exact hl
      | false => rfl)
  have hfold : ∀ (xs : Word) (ok : Bool) (u : Word),
      xs.foldl (fun a b => step b a u) [ok] = [ok && xs.all id] := by
    intro xs
    induction xs with
    | nil => intro ok u; simp
    | cons b bs ih =>
        intro ok u
        rw [List.foldl_cons]
        have hst : step b [ok] u = [ok && b] := by
          dsimp only [step]
          cases b <;> cases ok <;> rfl
        rw [hst, ih (ok && b) u]
        cases b <;> cases ok <;> simp
  exact hloop.of_eq fun w => by simpa using hfold w true w

private theorem core_anyTrue : CorePolyTimeFn (fun w : Word => [w.any id]) := by
  refine (core_notBool core_allFalse).of_eq fun w => ?_
  have h : w.any id = !w.all (!·) := by
    induction w with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  rw [h]

/-- Every `≤_{ctt}^p` reduction is a `≤_{pos}^p` reduction. -/
theorem redCTT_imp_redPosTT {L A : Language} (h : RedCTT L A) : RedPosTT L A := by
  rcases h with ⟨qs, hqs, hspec⟩
  refine ⟨qs, fun _ a => a.all id, hqs,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_allTrue core_snd), ?_, fun x => ?_⟩
  · intro x a b ha hb hmono hall
    rw [List.all_eq_true] at hall ⊢
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hiA : i < a.length := by omega
    have haI : a[i] = true := hall a[i] (List.getElem_mem hiA)
    have hget : b.getD i false = true :=
      hmono i (by simpa [List.getD_eq_getElem?_getD, hiA] using haI)
    simpa [List.getD_eq_getElem?_getD, hi] using hget
  · dsimp only
    rw [hspec x, List.all_map]
    rfl

/-- Closure under `≤_{pos}^p` implies closure under `≤_{ctt}^p`. -/
theorem closed_redPosTT_imp_redCTT {C : ComplexityClass} (h : ClosedUnderRedPosTT C) :
    ClosedUnderRedCTT C :=
  fun _ _ hA hred => h _ _ hA (redCTT_imp_redPosTT hred)

/-- Every `≤_{dtt}^p` reduction is a `≤_{pos}^p` reduction. -/
theorem redDTT_imp_redPosTT {L A : Language} (h : RedDTT L A) : RedPosTT L A := by
  rcases h with ⟨qs, hqs, hspec⟩
  refine ⟨qs, fun _ a => a.any id, hqs,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_anyTrue core_snd), ?_, fun x => ?_⟩
  · intro x a b ha hb hmono hany
    rw [List.any_eq_true] at hany ⊢
    rcases hany with ⟨v, hv, hvt⟩
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hiB : i < b.length := by omega
    have hget : b.getD i false = true :=
      hmono i (by simpa [List.getD_eq_getElem?_getD, hi] using hvt)
    exact ⟨b[i], List.getElem_mem hiB, by simpa [List.getD_eq_getElem?_getD, hiB] using hget⟩
  · dsimp only
    rw [hspec x, List.any_map]
    rfl

/-- Closure under `≤_{pos}^p` implies closure under `≤_{dtt}^p`. -/
theorem closed_redPosTT_imp_redDTT {C : ComplexityClass} (h : ClosedUnderRedPosTT C) :
    ClosedUnderRedDTT C :=
  fun _ _ hA hred => h _ _ hA (redDTT_imp_redPosTT hred)

/-- Every `≤_m^p` reduction is a `≤_{ctt}^p` reduction (single-element query list). -/
theorem redM_imp_redCTT {L A : Language} (h : RedM L A) : RedCTT L A := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨fun x => [f x],
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_pair ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf) (core_const [])),
    fun x => by simp [hspec x]⟩

/-- Closure under `≤_{ctt}^p` implies closure under `≤_m^p`. -/
theorem closed_redCTT_imp_redM {C : ComplexityClass} (h : ClosedUnderRedCTT C) :
    ClosedUnderRedM C :=
  fun _ _ hA hred => h _ _ hA (redM_imp_redCTT hred)

/-- Every `≤_m^p` reduction is a `≤_{dtt}^p` reduction (single-element query list). -/
theorem redM_imp_redDTT {L A : Language} (h : RedM L A) : RedDTT L A := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨fun x => [f x],
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_pair ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf) (core_const [])),
    fun x => by simp [hspec x]⟩

/-- Closure under `≤_{dtt}^p` implies closure under `≤_m^p`. -/
theorem closed_redDTT_imp_redM {C : ComplexityClass} (h : ClosedUnderRedDTT C) :
    ClosedUnderRedM C :=
  fun _ _ hA hred => h _ _ hA (redM_imp_redDTT hred)

/-- For any Join-closed class, closure under `≤_{ctt}^p` implies closure under `∩`. -/
theorem closed_redCTT_imp_inter {C : ComplexityClass}
    (hJ : ClosedUnderJoin C) (hC : ClosedUnderRedCTT C) :
    ClosedUnderInter C := by
  intro A B hA hB
  refine hC (langInter A B) (langJoin A B) (hJ A B hA hB) ?_
  refine ⟨fun x => [false :: x, true :: x], ?_, fun x => by simp [langInter, langJoin]⟩
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_pair (core_consBit false) (core_pair (core_consBit true) (core_const [])))

/-- For any Join-closed class, closure under `≤_{dtt}^p` implies closure under `∪`. -/
theorem closed_redDTT_imp_union {C : ComplexityClass}
    (hJ : ClosedUnderJoin C) (hD : ClosedUnderRedDTT C) :
    ClosedUnderUnion C := by
  intro A B hA hB
  refine hD (langUnion A B) (langJoin A B) (hJ A B hA hB) ?_
  refine ⟨fun x => [false :: x, true :: x], ?_, fun x => by simp [langUnion, langJoin]⟩
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_pair (core_consBit false) (core_pair (core_consBit true) (core_const [])))

/-- For any Join-closed class, closure under `≤_{tt}^p` implies closure under `△`. -/
theorem closed_redTT_imp_symDiff {C : ComplexityClass}
    (hJ : ClosedUnderJoin C) (hT : ClosedUnderRedTT C) :
    ClosedUnderSymDiff C := by
  intro A B hA hB
  refine hT (langSymDiff A B) (langJoin A B) (hJ A B hA hB) ?_
  refine ⟨fun x => [false :: x, true :: x], fun _ a => a.foldl xor false, ?_,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_foldl_xor core_snd), fun x => ?_⟩
  · exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_pair (core_consBit false) (core_pair (core_consBit true) (core_const [])))
  · simp [langSymDiff, langJoin]

private theorem core_polyRangeQueries (c d : Nat) :
    CorePolyTimeFn (fun x : Word =>
      encWordList ((List.range (c * (x.length + 1) ^ d)).map
        (fun i => pairWord x (List.replicate i true)))) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc
    else
      let rem' := rem.tail
      pairWord rem' (pairWord (pairWord u rem') out)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_pair hu (core_tailW_of hrem)) hout))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let B := fun u : Word => c * (u.length + 1) ^ d
  have hloop := core_loopBits_bounded (core_polyBudget c d)
    (core_pair (core_polyBudget c d) (core_const [])) hstep
    (fun u acc => ∃ k out, k ≤ B u ∧
      acc = pairWord (List.replicate (B u - k) true) out ∧
      out.length ≤ k * (4 * u.length + 2 * B u + 3) + 1)
    (10 * c * c + 20 * c + 8) (2 * d + 1)
    (fun u => ⟨0, [], Nat.zero_le _, by simp [B], by simp⟩)
    (fun u _ acc ⟨k, out, hk, haccEq, houtLen⟩ => by
      subst haccEq
      have h1 : 1 ≤ (u.length + 1) ^ (2 * d + 1) := one_le_succ_pow u.length (2 * d + 1)
      have hpowD : (u.length + 1) ^ d ≤ (u.length + 1) ^ (2 * d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (by omega)
      have hpow2D : (u.length + 1) ^ (2 * d) ≤ (u.length + 1) ^ (2 * d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (by omega)
      have hpowD1 : (u.length + 1) ^ (d + 1) ≤ (u.length + 1) ^ (2 * d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos u.length) (by omega)
      have hBsq : B u * B u ≤ c * c * (u.length + 1) ^ (2 * d + 1) := by
        calc B u * B u
            = (c * c) * ((u.length + 1) ^ d * (u.length + 1) ^ d) := by dsimp [B]; ring
          _ = (c * c) * (u.length + 1) ^ (2 * d) := by
                rw [← Nat.pow_add, show d + d = 2 * d by omega]
          _ ≤ (c * c) * (u.length + 1) ^ (2 * d + 1) := Nat.mul_le_mul_left _ hpow2D
      have hBu : B u * (u.length + 1) ≤ c * (u.length + 1) ^ (2 * d + 1) := by
        calc B u * (u.length + 1)
            = c * (u.length + 1) ^ (d + 1) := by dsimp [B]; rw [Nat.pow_succ]; ring
          _ ≤ c * (u.length + 1) ^ (2 * d + 1) := Nat.mul_le_mul_left _ hpowD1
      have hB1 : B u ≤ c * (u.length + 1) ^ (2 * d + 1) :=
        Nat.mul_le_mul_left _ hpowD
      have hkout : k * (4 * u.length + 2 * B u + 3) ≤
          B u * (4 * (u.length + 1) + 2 * B u + 1) :=
        Nat.mul_le_mul hk (by omega)
      have hBmul : B u * (4 * (u.length + 1) + 2 * B u + 1) =
          4 * (B u * (u.length + 1)) + 2 * (B u * B u) + B u := by ring
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, List.length_replicate]
        have hstepB : (10 * c * c + 20 * c + 8) * (u.length + 1) ^ (2 * d + 1) =
            10 * (c * c * (u.length + 1) ^ (2 * d + 1)) +
            20 * (c * (u.length + 1) ^ (2 * d + 1)) +
            8 * (u.length + 1) ^ (2 * d + 1) := by ring
        omega
      · by_cases hlt : k < B u
        · have hne : (List.replicate (B u - k) true).isEmpty = false := by
            rw [show B u - k = (B u - (k + 1)) + 1 by omega, List.replicate_succ]
            rfl
          have htail : (List.replicate (B u - k) true).tail =
              List.replicate (B u - (k + 1)) true := by
            rw [show B u - k = (B u - (k + 1)) + 1 by omega, List.replicate_succ, List.tail_cons]
          refine ⟨k + 1, pairWord (pairWord u (List.replicate (B u - (k + 1)) true)) out,
            by omega, ?_, ?_⟩
          · simp only [step, fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true,
              ↓reduceIte, htail]
          · rw [pairWord_length, pairWord_length, List.length_replicate, Nat.add_mul, Nat.one_mul]
            omega
        · have heq : B u - k = 0 := by omega
          exact ⟨k, out, hk, by simp [step, heq], houtLen⟩)
  have hfold : ∀ (m : Nat) (out u : Word),
      (List.replicate m true).foldl (fun a b => step b a u)
        (pairWord (List.replicate m true) out) =
      pairWord []
        (encWordList ((List.range m).map (fun i => pairWord u (List.replicate i true))) ++ out) := by
    intro m
    induction m with
    | zero => intro out u; simp [encWordList]
    | succ m ih =>
        intro out u
        simp only [List.replicate_succ, List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [ih (pairWord (pairWord u (List.replicate m true)) out) u]
        have happ : ∀ (xs : List Word) (w z : Word),
            encWordList xs ++ pairWord w z = encWordList (xs ++ [w]) ++ z := by
          intro xs
          induction xs with
          | nil => intro w z; simp [encWordList, pairWord, List.append_assoc]
          | cons a as iha =>
              intro w z
              simp only [List.cons_append, encWordList, pairWord, List.append_assoc]
              have := iha w z
              simpa only [pairWord, List.append_assoc] using
                congrArg (fun t => SATCertificate.unary a.length ++ (a ++ t)) this
        rw [happ]
        congr 2
        congr 1
        rw [List.range_succ, List.map_append, List.map_singleton]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using
      congrArg sndWord (hfold (B x) [] x)

/-- Closure under `≤_{ctt}^p` implies closure under polynomial-bounded intersections. -/
theorem closed_redCTT_imp_polyInter {C : ComplexityClass} (hC : ClosedUnderRedCTT C) :
    ClosedUnderPolyInter C := by
  intro A c d hA
  refine hC (langPolyInter A c d) A hA ?_
  refine ⟨fun x => (List.range (c * (x.length + 1) ^ d)).map
      (fun i => pairWord x (List.replicate i true)),
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_polyRangeQueries c d), fun x => ?_⟩
  unfold langPolyInter
  rw [List.all_map]
  rfl

/-- Closure under `≤_{dtt}^p` implies closure under polynomial-bounded unions. -/
theorem closed_redDTT_imp_polyUnion {C : ComplexityClass} (hD : ClosedUnderRedDTT C) :
    ClosedUnderPolyUnion C := by
  intro A c d hA
  refine hD (langPolyUnion A c d) A hA ?_
  refine ⟨fun x => (List.range (c * (x.length + 1) ^ d)).map
      (fun i => pairWord x (List.replicate i true)),
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_polyRangeQueries c d), fun x => ?_⟩
  unfold langPolyUnion
  rw [List.any_map]
  rfl

private theorem core_lookupQueryList {qs : Word → List Word} (hqs : PolyQueryList qs) (defVal : Word) :
    CorePolyTimeFn (fun z : Word =>
      match getElem? (qs (fstWord z)) (sndWord z).length with
      | some q => q
      | none => defVal) := by
  have hqsCore : CorePolyTimeFn (fun x => encWordList (qs x)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if acc.isEmpty then [] else sndWord acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of core_snd)) (core_const [])
      (core_snd_of (core_fst_of core_snd))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (sndWord p) <;> rfl
  obtain ⟨cQ, dQ, hqLen⟩ := corePolyTimeFn_len_le hqsCore
  have hloop := core_loopBits_bounded core_snd (core_comp hqsCore core_fst) hstep
    (fun u acc => acc.length ≤ cQ * (u.length + 1) ^ dQ) cQ dQ
    (fun u => le_trans (hqLen (fstWord u))
      (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left
        (Nat.succ_le_succ (fstWord_length_le u)) dQ)))
    (fun u _ acc hle => by
      refine ⟨hle, ?_⟩
      dsimp only [step]
      cases acc with
      | nil => simp
      | cons b bs => exact le_trans (sndWord_length_le (b :: bs)) hle)
  have hfold : ∀ (ys : Word) (ws : List Word) (u : Word),
      ys.foldl (fun a b => step b a u) (encWordList ws) = encWordList (ws.drop ys.length) := by
    intro ys
    induction ys with
    | nil => intro ws u; simp
    | cons b ys ih =>
        intro ws u
        cases ws with
        | nil =>
            rw [List.foldl_cons]
            have hst : step b (encWordList []) u = encWordList [] := by simp [step, encWordList]
            rw [hst, ih [] u]
            simp
        | cons w rest =>
            have hne : (pairWord w (encWordList rest)).isEmpty = false :=
              isEmpty_pairWord w (encWordList rest)
            rw [List.foldl_cons]
            have hst : step b (encWordList (w :: rest)) u = encWordList rest := by
              simp only [step, encWordList, hne, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
            rw [hst, ih rest u]
            simp
  exact (core_ite (core_isNil_of hloop) (core_const defVal) (core_fst_of hloop)).of_eq fun z => by
    rw [hfold (sndWord z) (qs (fstWord z)) z]
    cases hdrop : (qs (fstWord z)).drop (sndWord z).length with
    | nil =>
        have hge : (qs (fstWord z)).length ≤ (sndWord z).length :=
          List.drop_eq_nil_iff.mp hdrop
        have hnone : getElem? (qs (fstWord z)) (sndWord z).length = none :=
          List.getElem?_eq_none hge
        simp [encWordList, hnone]
    | cons q rest =>
        have hne : (pairWord q (encWordList rest)).isEmpty = false :=
          isEmpty_pairWord q (encWordList rest)
        have hlt : (sndWord z).length < (qs (fstWord z)).length := by
          by_contra hge
          have hnil := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
          rw [hnil] at hdrop
          cases hdrop
        have hget : getElem? (qs (fstWord z)) (sndWord z).length = some q := by
          let l := qs (fstWord z)
          have hcons : l.drop (sndWord z).length =
              l[(sndWord z).length] :: l.drop ((sndWord z).length + 1) :=
            List.drop_eq_getElem_cons hlt
          rw [hcons] at hdrop
          have hqeq : l[(sndWord z).length] = q := (List.cons.inj hdrop).1
          rw [List.getElem?_eq_getElem hlt, hqeq]
        simp [encWordList, hne, hget]

/-- For any class `C` containing `P` and closed under `≤_m^p`, closure under polynomial-bounded
intersections implies closure under `≤_{ctt}^p`. -/
theorem closed_polyInter_imp_redCTT {C : ComplexityClass}
    (hP : ∀ L, InP L → C L) (hM : ClosedUnderRedM C) (hPI : ClosedUnderPolyInter C) :
    ClosedUnderRedCTT C := by
  intro L A hA hred
  rcases hred with ⟨qs, hqs, hspec⟩
  by_cases hex : ∃ a₀ : Word, A a₀ = true
  · rcases hex with ⟨a₀, ha₀⟩
    obtain ⟨c, d, hbound⟩ := polyQueryList_bounds hqs
    let f : Word → Word := fun z =>
      match getElem? (qs (fstWord z)) (sndWord z).length with
      | some q => q
      | none => a₀
    have hf : BMPolyTimeFn f :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_lookupQueryList hqs a₀)
    have hB : C (fun z => A (f z)) := hM _ A hA ⟨f, hf, fun _ => rfl⟩
    have hPI_B : C (langPolyInter (fun z => A (f z)) c d) := hPI _ c d hB
    have heq : langPolyInter (fun z => A (f z)) c d = L := by
      funext x
      rw [hspec x]
      unfold langPolyInter
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      constructor
      · intro hall q hq
        rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
        have hiB : i < c * (x.length + 1) ^ d := lt_of_lt_of_le hi (hbound x).1
        have hstep := hall i hiB
        simpa only [f, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
          List.getElem?_eq_getElem hi] using hstep
      · intro hall i hiB
        simp only [f, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        by_cases hi : i < (qs x).length
        · rw [List.getElem?_eq_getElem hi]
          let l := qs x
          exact hall l[i] (List.getElem_mem hi)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          exact ha₀
    rw [← heq]
    exact hPI_B
  · have hAfalse : ∀ y : Word, A y = false := by
      intro y
      cases hAy : A y with
      | false => rfl
      | true => exact absurd ⟨y, hAy⟩ hex
    have hLinP : InP L := by
      rw [inP_iff_corePolyTimeFn]
      refine (core_isNil_of ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs)).of_eq fun x => ?_
      rw [hspec x]
      cases hq : qs x with
      | nil => rfl
      | cons q rest =>
          have hne : (pairWord q (encWordList rest)).isEmpty = false :=
            isEmpty_pairWord q (encWordList rest)
          simp [encWordList, hne, hAfalse q]
    exact hP L hLinP

/-- For any class `C` containing `P` and closed under `≤_m^p`, closure under polynomial-bounded
unions implies closure under `≤_{dtt}^p`. -/
theorem closed_polyUnion_imp_redDTT {C : ComplexityClass}
    (hP : ∀ L, InP L → C L) (hM : ClosedUnderRedM C) (hPU : ClosedUnderPolyUnion C) :
    ClosedUnderRedDTT C := by
  intro L A hA hred
  rcases hred with ⟨qs, hqs, hspec⟩
  by_cases hex : ∃ a₀ : Word, A a₀ = false
  · rcases hex with ⟨a₀, ha₀⟩
    obtain ⟨c, d, hbound⟩ := polyQueryList_bounds hqs
    let f : Word → Word := fun z =>
      match getElem? (qs (fstWord z)) (sndWord z).length with
      | some q => q
      | none => a₀
    have hf : BMPolyTimeFn f :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_lookupQueryList hqs a₀)
    have hB : C (fun z => A (f z)) := hM _ A hA ⟨f, hf, fun _ => rfl⟩
    have hPU_B : C (langPolyUnion (fun z => A (f z)) c d) := hPU _ c d hB
    have heq : langPolyUnion (fun z => A (f z)) c d = L := by
      funext x
      rw [hspec x]
      unfold langPolyUnion
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨i, _, hiA⟩
        simp only [f, fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hiA
        by_cases hi : i < (qs x).length
        · rw [List.getElem?_eq_getElem hi] at hiA
          let l := qs x
          exact ⟨l[i], List.getElem_mem hi, hiA⟩
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), ha₀] at hiA
          cases hiA
      · rintro ⟨q, hq, hAq⟩
        rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
        refine ⟨i, lt_of_lt_of_le hi (hbound x).1, ?_⟩
        simpa only [f, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
          List.getElem?_eq_getElem hi] using hAq
    rw [← heq]
    exact hPU_B
  · have hAtrue : ∀ y : Word, A y = true := by
      intro y
      cases hAy : A y with
      | true => rfl
      | false => exact absurd ⟨y, hAy⟩ hex
    have hLinP : InP L := by
      rw [inP_iff_corePolyTimeFn]
      refine (core_notBool (core_isNil_of ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hqs))).of_eq
        fun x => ?_
      rw [hspec x]
      cases hq : qs x with
      | nil => rfl
      | cons q rest =>
          have hne : (pairWord q (encWordList rest)).isEmpty = false :=
            isEmpty_pairWord q (encWordList rest)
          simp [encWordList, hne, hAtrue q]
    exact hP L hLinP

end PNP.OH91FeasibleClosureOpsCore


