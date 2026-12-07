/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH95SuperSparseCollapseCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Hermo (1995) Sharpness Contrasts and Executable `decide` Witnesses

This module proves three unconditional sharpness theorems demonstrating that every hypothesis in
Buhrman and Hermo's (1995) low-density sparse-set collapses (`doi:10.1007/3-540-59042-0_109`) is
tight, together with four kernel-checked executable `decide` witnesses:

1. **Exact Polynomial-Time Advice-Enumeration Cutoff (`bh95_advice_enumeration_threshold_sharp`):**
   - For `a(n) = c · log₂(n + 2) + d`, `2^{a(n)} ≤ 2^d · 2^c · (n + 1)^c` is polynomial, enabling
     `NP ⊆ P / O(log n) ⇒ P = NP`.
   - For `a(n) = (log₂(n + 2))²`, `2^{a(n)}` strictly dominates every polynomial `C · (n + 1)^K`
     for sufficiently large `n`, proving why `O(log n)` is the exact cutoff for polynomial-time
     advice enumeration.
2. **Necessity of Self-Reducibility (`bh95_non_self_reducible_tally_in_p_log_not_p`):**
   - Constructs an explicit computable super-sparse tally language `diagSuperSparseLang` supported
     strictly on doubly-exponential lengths `{1^{2^{2^k}} | k ∈ ℕ}` that unconditionally belongs to
     `P / 1 ⊆ P / O(log n)` (requiring only a single advice bit per input length) yet satisfies
     `¬ InP diagSuperSparseLang`.
   - This proves `P / 1 ⊈ P` and shows that the verifiable self-reducibility of `SAT` is strictly
     indispensable for `NP ⊆ P / O(log n) ⇒ P = NP`.
3. **Necessity of Length Compression for `1`-Sparse Sets (`bh95_one_word_per_length_needs_linear_bits`):**
   - Even `1`-sparse languages `singletonAt w` (`|S ∩ {0,1}^{≤ m}| ≤ 1` for all `m`) can store an
     arbitrary `n`-bit word at length `n`: by finite pigeonhole, no single advice decoder `dec` can
     decide all `1`-sparse languages at length `n` with fewer than `n` bits of advice (and in
     particular not with `O(log n)` advice bits for large `n`), contrasting sharply with
     super-sparse tally sets whose entire query table compresses into `O(log log n) ⊆ O(log n)` bits.
4. **Executable `decide` Witnesses:**
   - `witness_advice_enum_cnf_sat`: concrete 3-variable CNF-SAT witness search across 4 candidate
     2-bit advice strings (1 true oracle + 3 faulty oracles) rejecting all fake witnesses and
     recovering the unique satisfying assignment `[true, false, true]`;
   - `witness_super_sparse_tower_count_256`: exact doubly-exponential tower count
     `|{k | 2^{2^k} ≤ 256}| = 4` (`k = 0, 1, 2, 3`);
   - `witness_one_bit_advice_tally_sim`: exact 1-bit-per-length advice simulation of `{1^2, 1^4}`
     verified exhaustively across all 511 words in `wordsUpTo 8`;
   - `witness_enumeration_budget_table`: exact `2^{a(n)}` budget table contrasting `a = 3, 4, 6`
     and `2^{2 log₂(10)} = 64` vs `2^{(log₂ 10)²} = 512`.
-/

set_option autoImplicit false

namespace PNP.BH95SharpnessAndWitnessTheorem

open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord WordExpr encodeExpr decodeExpr
    decodeExpr_encodeExpr evalExpr)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_const core_comp core_fst core_snd core_eq)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff
    wordsUpTo_length_lt exists_not_mem_of_nodup_length_lt)
open PNP.OgiwaraWatanabeLeftSetCore (IsTally)
open PNP.BH95LowDensityAndLogAdviceCore
open PNP.BH95SuperSparseCollapseCore

/-! ## Section 1: Sharpness of the `O(log n)` Advice-Enumeration Threshold -/

/-- Auxiliary elementary bound: for every `n : Nat`, `n < 2 ^ n`. -/
private theorem lt_two_pow_self (n : Nat) : n < 2 ^ n :=
  Nat.lt_two_pow_self

/-- **Sharpness Contrast 1 (`bh95_advice_enumeration_threshold_sharp`):**
`O(log n)` is the exact polynomial-time threshold for brute-force advice enumeration:
1. For every linear logarithmic bound `a(n) = c * Nat.log2 (n + 2) + d`, the enumeration budget
   `2 ^ a(n)` is bounded by the polynomial `(2 ^ d * 2 ^ c) * (n + 1) ^ c` for all `n` (yielding
   `P = NP` when applied to `SAT`);
2. For quadratic logarithmic advice `a(n) = (Nat.log2 (n + 2)) ^ 2`, the enumeration budget
   `2 ^ a(n)` is strictly super-polynomial: for every polynomial `C * (n + 1) ^ K`, there exists
   an explicit `n` with `C * (n + 1) ^ K < 2 ^ ((Nat.log2 (n + 2)) ^ 2)`. -/
theorem bh95_advice_enumeration_threshold_sharp :
    (∀ c d n : Nat,
      2 ^ (c * Nat.log2 (n + 2) + d) ≤ (2 ^ d * 2 ^ c) * (n + 1) ^ c) ∧
    (∀ C K : Nat, ∃ n : Nat,
      C * (n + 1) ^ K < 2 ^ ((Nat.log2 (n + 2)) ^ 2)) := by
  constructor
  · intro c d n
    have h1 := two_pow_log_advice_le c d n
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have h3 : (n + 2) ^ c ≤ 2 ^ c * (n + 1) ^ c := by
      calc (n + 2) ^ c ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left h2 c
        _ = 2 ^ c * (n + 1) ^ c := Nat.mul_pow _ _ _
    calc 2 ^ (c * Nat.log2 (n + 2) + d)
        ≤ 2 ^ d * (n + 2) ^ c := h1
      _ ≤ 2 ^ d * (2 ^ c * (n + 1) ^ c) := Nat.mul_le_mul_left _ h3
      _ = (2 ^ d * 2 ^ c) * (n + 1) ^ c := by ring
  · intro C K
    let m : Nat := C + 2 * K + 3
    refine ⟨2 ^ m, ?_⟩
    have hlog_ge : m ≤ Nat.log2 (2 ^ m + 2) := by
      have hne : 2 ^ m + 2 ≠ 0 := Nat.succ_ne_zero _
      rw [Nat.le_log2 hne]
      exact Nat.le_add_right (2 ^ m) 2
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have hn1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
      have hsucc : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      omega
    have hpowK : (2 ^ m + 1) ^ K ≤ 2 ^ ((m + 1) * K) := by
      calc (2 ^ m + 1) ^ K ≤ (2 ^ (m + 1)) ^ K := Nat.pow_le_pow_left hn1 K
        _ = 2 ^ ((m + 1) * K) := by rw [← Nat.pow_mul]
    have hC_lt : C < 2 ^ C := lt_two_pow_self C
    have hprod_lt : C * (2 ^ m + 1) ^ K < 2 ^ (C + (m + 1) * K) := by
      have hpos : 0 < 2 ^ ((m + 1) * K) := Nat.pow_pos (by decide)
      calc C * (2 ^ m + 1) ^ K
          ≤ C * 2 ^ ((m + 1) * K) := Nat.mul_le_mul_left C hpowK
        _ < 2 ^ C * 2 ^ ((m + 1) * K) := Nat.mul_lt_mul_of_pos_right hC_lt hpos
        _ = 2 ^ (C + (m + 1) * K) := (Nat.pow_add 2 C ((m + 1) * K)).symm
    have hexp : C + (m + 1) * K ≤ m ^ 2 := by
      have hm_eq : m = C + 2 * K + 3 := rfl
      nlinarith
    have hsq : m ^ 2 ≤ (Nat.log2 (2 ^ m + 2)) ^ 2 := Nat.pow_le_pow_left hlog_ge 2
    exact Nat.lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by decide) (le_trans hexp hsq))

/-! ## Section 2: Unconditional Super-Sparse Tally Set in `P / 1 \ P` -/

/-- Inverse of `bijectiveIndex`: maps every natural index `t` to the `t`-th word in
length-lexicographic order. -/
def indexToWord (t : Nat) : Word :=
  nextWordLex^[t] []

/-- `indexToWord` is a left inverse to `bijectiveIndex`. -/
@[simp] theorem indexToWord_bijectiveIndex (w : Word) :
    indexToWord (bijectiveIndex w) = w :=
  (nextWordLex_hits_word (L := w.length) le_rfl).2

/-- Diagonal truth bit at super-sparse index `idx`: decodes `(eNat, c, k)` via Cantor `Nat.unpair`,
simulates the decoded `WordExpr` on `1^{2^{2^idx}}` for `c * (2^{2^idx} + 1) ^ k` steps, and flips
its Boolean decision bit. -/
def diagSuperSparseBit (idx : Nat) : Bool :=
  let p1 := Nat.unpair idx
  let p2 := Nat.unpair p1.2
  let eNat := p1.1
  let c := p2.1
  let k := p2.2
  match decodeExpr (indexToWord eNat) with
  | none => true
  | some e =>
      let w := List.replicate (tower2 idx) true
      match (evalExpr (c * (w.length + 1) ^ k) [w] e).map Prod.fst with
      | some [true] => false
      | _ => true

/-- Explicit computable super-sparse tally language supported strictly on `{1^{2^{2^idx}}}`:
accepts `1^{2^{2^idx}}` iff `diagSuperSparseBit idx = true`. -/
def diagSuperSparseLang (w : Word) : Bool :=
  if allTrue w then
    let p1 := exactLog2Pair w
    if (fstWord p1).headD false then
      let p2 := exactLog2Pair (sndWord p1)
      if (fstWord p2).headD false then
        diagSuperSparseBit (sndWord p2).length
      else false
    else false
  else false

/-- `diagSuperSparseLang` is super-sparse (`S ⊆ {1^{2^{2^k}}}`). -/
theorem diagSuperSparseLang_isSuperSparse : IsSuperSparse diagSuperSparseLang := by
  intro w hw
  unfold diagSuperSparseLang at hw
  dsimp only at hw
  by_cases hall : allTrue w = true
  · simp only [hall, ↓reduceIte] at hw
    by_cases h1 : (fstWord (exactLog2Pair w)).headD false = true
    · simp only [h1, ↓reduceIte] at hw
      by_cases h2 : (fstWord (exactLog2Pair (sndWord (exactLog2Pair w)))).headD false = true
      · have hrep : w = List.replicate w.length true := (allTrue_iff_eq_replicate w).mp hall
        obtain ⟨h1_iff, h1_len⟩ := exactLog2Pair_spec w
        obtain ⟨e, he⟩ := h1_iff.mp h1
        have heLen : (sndWord (exactLog2Pair w)).length = e := h1_len e he
        obtain ⟨h2_iff, _⟩ := exactLog2Pair_spec (sndWord (exactLog2Pair w))
        obtain ⟨k, hk⟩ := h2_iff.mp h2
        refine ⟨k, ?_⟩
        have hlen : w.length = tower2 k := by unfold tower2; rw [he, ← heLen, hk]
        rw [← hlen]
        exact hrep
      · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hw
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hw
  · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte] at hw

/-- Exact evaluation of `diagSuperSparseLang` on `1^{2^{2^idx}}`. -/
theorem diagSuperSparseLang_at_tower2 (idx : Nat) :
    diagSuperSparseLang (List.replicate (tower2 idx) true) = diagSuperSparseBit idx := by
  unfold diagSuperSparseLang
  set w := List.replicate (tower2 idx) true
  have hall : allTrue w = true := (allTrue_iff_eq_replicate w).mpr (by simp [w])
  have hwLen : w.length = 2 ^ (2 ^ idx) := by simp [w, tower2]
  obtain ⟨h1_iff, h1_len⟩ := exactLog2Pair_spec w
  have h1 : (fstWord (exactLog2Pair w)).headD false = true := h1_iff.mpr ⟨2 ^ idx, hwLen⟩
  have heLen : (sndWord (exactLog2Pair w)).length = 2 ^ idx := h1_len (2 ^ idx) hwLen
  obtain ⟨h2_iff, h2_len⟩ := exactLog2Pair_spec (sndWord (exactLog2Pair w))
  have h2 : (fstWord (exactLog2Pair (sndWord (exactLog2Pair w)))).headD false = true :=
    h2_iff.mpr ⟨idx, heLen⟩
  have hkLen : (sndWord (exactLog2Pair (sndWord (exactLog2Pair w)))).length = idx :=
    h2_len idx heLen
  simp only [hall, h1, h2, ↓reduceIte, hkLen]

/-- Every tally language belongs to `P / 1` (just 1 advice bit per input length `n`). -/
theorem isTally_implies_inPAdvice_one {T : Lang} (hT : IsTally T) :
    InPAdvice (fun _ => 1) T := by
  let dec : Word → Word := fun u => [allTrue (fstWord u) && (sndWord u == [true])]
  have hdecC : CorePolyTimeFn dec :=
    core_andBool (core_allTrue core_fst) (core_eq core_snd (core_const [true]))
  refine ⟨dec, fun n => [T (List.replicate n true)],
    (polyWordFn_iff_corePolyTimeFn dec).mpr hdecC,
    fun _ => le_rfl, fun x => ?_⟩
  dsimp only [dec]
  rw [fstWord_pairWord, sndWord_pairWord]
  by_cases hall : allTrue x = true
  · have hrep : x = List.replicate x.length true := (allTrue_iff_eq_replicate x).mp hall
    rw [hall, Bool.true_and, ← hrep]
    cases T x <;> rfl
  · have hallF : allTrue x = false := Bool.eq_false_iff.mpr hall
    rw [hallF, Bool.false_and]
    cases hTx : T x with
    | false => rfl
    | true =>
        exfalso
        have hrep : allTrue x = true :=
          (allTrue_eq_true_iff x).mpr (hT x hTx)
        exact hall hrep

/-- `diagSuperSparseLang` belongs to `P / 1` (and hence `P / O(log n)`). -/
theorem diagSuperSparseLang_inPAdvice_one : InPAdvice (fun _ => 1) diagSuperSparseLang :=
  isTally_implies_inPAdvice_one (isSuperSparse_implies_isTally diagSuperSparseLang_isSuperSparse)

/-- `diagSuperSparseLang` is strictly outside `InP` (unconditional diagonal separation). -/
theorem diagSuperSparseLang_not_inP : ¬ InP diagSuperSparseLang := by
  rintro ⟨p, c, k, hp⟩
  let idx : Nat := Nat.pair (bijectiveIndex (encodeExpr p.expr)) (Nat.pair c k)
  let w : Word := List.replicate (tower2 idx) true
  have hRun : evalWordProg p (c * (w.length + 1) ^ k) w = some [diagSuperSparseLang w] := hp w
  have hDiag : diagSuperSparseLang w = diagSuperSparseBit idx :=
    diagSuperSparseLang_at_tower2 idx
  have hBit : diagSuperSparseBit idx =
      match evalWordProg p (c * (w.length + 1) ^ k) w with
      | some [true] => false
      | _ => true := by
    unfold diagSuperSparseBit evalWordProg
    simp only [idx, Nat.unpair_pair, indexToWord_bijectiveIndex, decodeExpr_encodeExpr]
    rfl
  rw [hDiag, hBit] at hRun
  cases hEv : evalWordProg p (c * (w.length + 1) ^ k) w with
  | none => rw [hEv] at hRun; cases hRun
  | some out =>
      rw [hEv] at hRun
      have hout := Option.some.inj hRun
      rcases out with _ | ⟨b, _ | ⟨b', rest⟩⟩
      · simp at hout
      · cases b <;> simp at hout
      · simp at hout

/-- **Sharpness Contrast 2 (`bh95_non_self_reducible_tally_in_p_log_not_p`):**
There exists an explicit super-sparse tally set `T ⊆ {1^{2^{2^k}}}` that unconditionally lies in
`P / 1 ⊆ P / O(log n)` yet `T ∉ P`, proving `P / 1 ⊈ P` and showing that the verifiable
self-reducibility of `SAT` is strictly required for `NP ⊆ P / O(log n) ⇒ P = NP`. -/
theorem bh95_non_self_reducible_tally_in_p_log_not_p :
    ∃ T : Lang,
      IsSuperSparse T ∧
      InPAdvice (fun _ => 1) T ∧
      InPLog T ∧
      ¬ InP T :=
  ⟨diagSuperSparseLang,
    diagSuperSparseLang_isSuperSparse,
    diagSuperSparseLang_inPAdvice_one,
    ⟨0, 1, inPAdvice_mono (fun _ => by omega) diagSuperSparseLang_inPAdvice_one⟩,
    diagSuperSparseLang_not_inP⟩

/-! ## Section 3: Why `1`-Sparse Sets Without Length Compression Need Linear Advice Bits -/

/-- The singleton language accepting only the single binary word `w`. -/
def singletonAt (w : Word) : Lang := fun x => x == w

/-- Every singleton language `singletonAt w` is `1`-sparse (`|S ∩ {0,1}^{≤ m}| ≤ 1` for all `m`). -/
theorem singletonAt_isOneSparse (w : Word) :
    IsDensityBounded (fun _ => 1) (singletonAt w) := by
  intro m
  have hsub : ((wordsUpTo m).filter (singletonAt w)).length ≤ 1 := by
    have hnd : ((wordsUpTo m).filter (singletonAt w)).Nodup := by
      have aux : ∀ k : Nat, (wordsUpTo k).Nodup := by
        intro k; induction k with
        | zero => simp [wordsUpTo]
        | succ k ih =>
            simp only [wordsUpTo, List.nodup_append]
            refine ⟨ih, wordsOfLen_nodup (k + 1), ?_⟩
            intro u hu v hv heq; subst heq
            have h1 := (mem_wordsUpTo_iff k u).mp hu
            have h2 := (mem_wordsOfLen_iff (k + 1) u).mp hv
            omega
      exact (aux m).filter _
    cases hL : (wordsUpTo m).filter (singletonAt w) with
    | nil => exact Nat.zero_le 1
    | cons a rest =>
        cases rest with
        | nil => exact le_rfl
        | cons b tl =>
            exfalso
            rw [hL] at hnd
            have ha : a ∈ (wordsUpTo m).filter (singletonAt w) := by rw [hL]; simp
            have hb : b ∈ (wordsUpTo m).filter (singletonAt w) := by rw [hL]; simp
            have haEq : a = w := beq_iff_eq.mp (List.mem_filter.mp ha).2
            have hbEq : b = w := beq_iff_eq.mp (List.mem_filter.mp hb).2
            have hne : a ≠ b := by
              have := (List.nodup_cons.mp hnd).1
              intro h; exact this (h ▸ List.mem_cons_self ..)
            exact hne (haEq.trans hbEq.symm)
  exact hsub

/-- **Sharpness Contrast 3 (`bh95_one_word_per_length_needs_linear_bits`):**
Even a `1`-sparse language (`|S ∩ {0,1}^{≤ m}| ≤ 1`) can store an arbitrary `n`-bit string at
length `n`, requiring at least `n` bits of advice to specify:
1. For any fixed advice decoder `dec : Word → Word`, any length `n`, and any advice bound `b < n`,
   there exists a `1`-sparse language `singletonAt w` (`w.length = n`) that `dec` CANNOT decide
   on `{0,1}^n` using ANY advice string `a` of length `≤ b`;
2. Consequently, for every logarithmic advice bound `c * Nat.log2 (n + 2) + d`, there exists `n`
   at which `dec` fails to cover the `1`-sparse languages of length `n` with `O(log n)` advice. -/
theorem bh95_one_word_per_length_needs_linear_bits :
    (∀ (dec : Word → Word) (n b : Nat), b < n →
      ∃ w : Word, w.length = n ∧ IsDensityBounded (fun _ => 1) (singletonAt w) ∧
        ∀ a : Word, a.length ≤ b →
          ∃ x : Word, x.length = n ∧ dec (pairWord x a) ≠ [singletonAt w x]) ∧
    (∀ (dec : Word → Word) (c d : Nat),
      ∃ n : Nat, c * Nat.log2 (n + 2) + d < n ∧
        ∃ w : Word, w.length = n ∧ IsDensityBounded (fun _ => 1) (singletonAt w) ∧
          ∀ a : Word, a.length ≤ c * Nat.log2 (n + 2) + d →
            ∃ x : Word, x.length = n ∧ dec (pairWord x a) ≠ [singletonAt w x]) := by
  have hpart1 : ∀ (dec : Word → Word) (n b : Nat), b < n →
      ∃ w : Word, w.length = n ∧ IsDensityBounded (fun _ => 1) (singletonAt w) ∧
        ∀ a : Word, a.length ≤ b →
          ∃ x : Word, x.length = n ∧ dec (pairWord x a) ≠ [singletonAt w x] := by
    intro dec n b hbn
    -- Map each candidate advice word `a ∈ wordsUpTo b` to the unique `w ∈ wordsOfLen n` (if any)
    -- for which `dec (·, a)` agrees with `singletonAt w` on `{0,1}^n`.
    let hitOf (a : Word) : Word :=
      match (wordsOfLen n).find? (fun w => (wordsOfLen n).all (fun x => dec (pairWord x a) == [singletonAt w x])) with
      | some w => w
      | none => []
    let covered : List Word := (wordsUpTo b).map hitOf
    have hcovLt : covered.length < (wordsOfLen n).length := by
      have h1 : covered.length = (wordsUpTo b).length := by simp [covered]
      have h2 : (wordsUpTo b).length < 2 ^ (b + 1) := wordsUpTo_length_lt b
      have h3 : 2 ^ (b + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hbn
      have h4 : (wordsOfLen n).length = 2 ^ n := wordsOfLen_length n
      omega
    obtain ⟨w, hwMem, hwNotCov⟩ := exists_not_mem_of_nodup_length_lt (wordsOfLen_nodup n) hcovLt
    have hwLen : w.length = n := (mem_wordsOfLen_iff n w).mp hwMem
    refine ⟨w, hwLen, singletonAt_isOneSparse w, fun a ha => ?_⟩
    by_contra hall
    push Not at hall
    have haMem : a ∈ wordsUpTo b := (mem_wordsUpTo_iff b a).mpr ha
    have hAllTrue : (wordsOfLen n).all (fun x => dec (pairWord x a) == [singletonAt w x]) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact beq_iff_eq.mpr (hall x ((mem_wordsOfLen_iff n x).mp hx))
    cases hfind : (wordsOfLen n).find?
        (fun u => (wordsOfLen n).all (fun x => dec (pairWord x a) == [singletonAt u x])) with
    | none =>
        have hnone := List.find?_eq_none.mp hfind w hwMem
        exact hnone hAllTrue
    | some u =>
        have huSpec := List.find?_some hfind
        have huAll : ∀ x ∈ wordsOfLen n, dec (pairWord x a) = [singletonAt u x] := fun x hx =>
          beq_iff_eq.mp (List.all_eq_true.mp huSpec x hx)
        have hEqW : dec (pairWord w a) = [singletonAt w w] := hall w hwLen
        have hEqU : dec (pairWord w a) = [singletonAt u w] := huAll w hwMem
        have hSing : singletonAt u w = true := by
          have : [singletonAt u w] = [singletonAt w w] := hEqU.symm.trans hEqW
          have h2 : singletonAt u w = singletonAt w w := (List.cons.inj this).1
          simpa [singletonAt] using h2
        have hwu : w = u := beq_iff_eq.mp hSing
        have hhit : hitOf a = w := by simp [hitOf, hfind, hwu]
        exact hwNotCov (List.mem_map.mpr ⟨a, haMem, hhit⟩)
  refine ⟨hpart1, fun dec c d => ?_⟩
  let m : Nat := 2 * c + d + 6
  have hlt_n : c * Nat.log2 (2 ^ m + 2) + d < 2 ^ m := by
    have hlog : Nat.log2 (2 ^ m + 2) ≤ m + 1 := by
      have hlt : 2 ^ m + 2 < 2 ^ (m + 2) := by
        have h1 : 2 ^ (m + 2) = 2 ^ m * 4 := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
        have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        omega
      have hne : 2 ^ m + 2 ≠ 0 := Nat.succ_ne_zero _
      exact Nat.le_of_lt_succ ((Nat.log2_lt hne).mpr hlt)
    have hpow2 : ∀ k : Nat, 5 ≤ k → k * k < 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases hk5 : k < 5
          · have hk4 : k = 4 := by omega
            subst hk4; decide
          · have hih := ih (by omega)
            have h1 : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
            have hs : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
            omega
    have hm5 : 5 ≤ m := by dsimp [m]; omega
    have hsq : m * m < 2 ^ m := hpow2 m hm5
    have hcm : c * (m + 1) + d ≤ m * m := by dsimp [m]; nlinarith
    have hmul : c * Nat.log2 (2 ^ m + 2) ≤ c * (m + 1) := Nat.mul_le_mul_left c hlog
    omega
  exact ⟨2 ^ m, hlt_n, hpart1 dec (2 ^ m) (c * Nat.log2 (2 ^ m + 2) + d) hlt_n⟩

/-! ## Section 4: Executable `decide` Witnesses -/

/-- Concrete 3-variable CNF formula
`(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂) ∧ (x₀ ∨ ¬x₂) ∧ (x₀ ∨ x₂)` whose unique satisfying assignment
is `x₀ = true, x₁ = false, x₂ = true`. -/
def sampleCnf3 (a0 a1 a2 : Bool) : Bool :=
  (a0 || a1) && (!a0 || a2) && (!a1 || !a2) && (a0 || !a2) && (a0 || a2)

/-- Exact prefix-satisfiability predicate for `sampleCnf3` given a partial assignment prefix. -/
def sampleCnf3PrefixSat : Word → Bool
  | [] => true
  | [b0] => [false, true].any fun b1 => [false, true].any fun b2 => sampleCnf3 b0 b1 b2
  | [b0, b1] => [false, true].any fun b2 => sampleCnf3 b0 b1 b2
  | b0 :: b1 :: b2 :: _ => sampleCnf3 b0 b1 b2

/-- Concrete 2-bit advice oracle for `sampleCnf3`: `[true, true]` is the honest oracle; the other
three 2-bit advice strings represent faulty oracles (all-false, flipped, all-true). -/
def sampleCnfOracle (adv pref : Word) : Bool :=
  match adv with
  | [false, false] => false
  | [false, true] => !sampleCnf3PrefixSat pref
  | [true, false] => true
  | _ => sampleCnf3PrefixSat pref

/-- Prefix self-reduction search on `sampleCnf3` using candidate 2-bit advice `adv`. -/
def sampleCnfSearch (adv : Word) : Word :=
  let b0 := sampleCnfOracle adv [true]
  let b1 := sampleCnfOracle adv [b0, true]
  let b2 := sampleCnfOracle adv [b0, b1, true]
  [b0, b1, b2]

/-- Deterministic witness verification on `sampleCnf3` for candidate 2-bit advice `adv`. -/
def sampleCnfVerify (adv : Word) : Bool :=
  match sampleCnfSearch adv with
  | [b0, b1, b2] => sampleCnf3 b0 b1 b2
  | _ => false

/-- **Executable Witness 1 (`decide`):** advice enumeration across all 4 candidate 2-bit advice
strings (`[false, false]`, `[false, true]`, `[true, false]`, `[true, true]`) rejects all 3 faulty
oracles via deterministic verification and recovers the unique satisfying assignment
`[true, false, true]` of `sampleCnf3`. -/
theorem witness_advice_enum_cnf_sat :
    let cands : List Word := [[false, false], [false, true], [true, false], [true, true]]
    cands.map sampleCnfVerify = [false, false, false, true] ∧
    cands.filter sampleCnfVerify = [[true, true]] ∧
    sampleCnfSearch [true, true] = [true, false, true] ∧
    sampleCnf3 true false true = true ∧
    (wordsOfLen 3).filter (fun w =>
      match w with | [a0, a1, a2] => sampleCnf3 a0 a1 a2 | _ => false) = [[true, false, true]] := by
  decide

/-- **Executable Witness 2 (`decide`):** the doubly-exponential super-sparse tower lengths
`2 ^ (2 ^ k) ≤ 256` occur at exact indices `k ∈ [0, 1, 2, 3]` (count `= 4`), giving
`[2, 4, 16, 256]`, while `2 ^ (2 ^ 4) = 65536 > 256`. -/
theorem witness_super_sparse_tower_count_256 :
    (List.range 5).filter (fun k => tower2 k ≤ 256) = [0, 1, 2, 3] ∧
    ((List.range 5).filter (fun k => tower2 k ≤ 256)).length = 4 ∧
    ([0, 1, 2, 3].map tower2) = [2, 4, 16, 256] ∧
    256 < tower2 4 := by
  decide

/-- Exact characterization `tower2 k ≤ 256 ↔ k < 4` (confirming `|{k ∈ ℕ | 2^{2^k} ≤ 256}| = 4`). -/
theorem tower2_le_256_iff (k : Nat) : tower2 k ≤ 256 ↔ k < 4 := by
  constructor
  · intro h
    by_contra hge
    have h4 : 4 ≤ k := by omega
    have hlt : 256 < tower2 k :=
      Nat.lt_of_lt_of_le (by decide : 256 < tower2 4) (tower2_strictMono.monotone h4)
    omega
  · intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Concrete super-sparse tally set `{1^2, 1^4}` for exhaustive 1-bit advice verification. -/
def sampleSuperSparseTally (w : Word) : Bool :=
  allTrue w && (w.length == 2 || w.length == 4)

/-- Balanced binary-tree evaluator checking predicate `p` across all `2 ^ k` words of length `k`
with recursion depth `k` (avoiding linear list-recursion blowup in kernel `decide`). -/
def checkAllWordsOfLen (p : Word → Bool) : Nat → Word → Bool
  | 0, acc => p acc
  | k + 1, acc =>
      checkAllWordsOfLen p k (false :: acc) && checkAllWordsOfLen p k (true :: acc)

/-- **Executable Witness 3 (`decide`):** 1-bit-per-length advice simulation
`adv n = [sampleSuperSparseTally (1^n)]` agrees identically with `sampleSuperSparseTally` on all
511 words of length `≤ 8` (`k = 0..8`, `∑_{k=0}^8 2^k = 511`), and the 3-bit compressed
super-sparse table `[true, true, false]` agrees via `simSuperSparseOracle` on all 31 words of
length `≤ 4` plus all tally words `1^0..1^8`. -/
theorem witness_one_bit_advice_tally_sim :
    ((List.range 9).map (fun k => 2 ^ k)).sum = 511 ∧
    (List.range 9).all (fun k =>
      checkAllWordsOfLen (fun x =>
        let a := [sampleSuperSparseTally (List.replicate x.length true)]
        (allTrue x && (a == [true])) == sampleSuperSparseTally x) k []) = true ∧
    (List.range 5).all (fun k =>
      checkAllWordsOfLen (fun x =>
        simSuperSparseOracle [true, true, false] x == sampleSuperSparseTally x) k []) = true ∧
    (List.range 9).all (fun k =>
      let x := List.replicate k true
      simSuperSparseOracle [true, true, false] x == sampleSuperSparseTally x) = true := by
  decide

/-- **Executable Witness 4 (`decide`):** exact `2 ^ a` advice-enumeration budget table contrasting
`a = 3` (`8`), `a = 4` (`16`), and `a = 6` (`64`), together with logarithmic vs quadratic-log
advice budgets at `n = 8` (`2 ^ (2 · log₂ 10) = 64 < 512 = 2 ^ ((log₂ 10)²)`) and `n = 14`
(`2 ^ (2 · log₂ 16) = 256 < 65536 = 2 ^ ((log₂ 16)²)`). -/
theorem witness_enumeration_budget_table :
    ([3, 4, 6].map (fun a => 2 ^ a)) = [8, 16, 64] ∧
    2 ^ (2 * Nat.log2 (8 + 2)) = 64 ∧
    2 ^ ((Nat.log2 (8 + 2)) ^ 2) = 512 ∧
    2 ^ (2 * Nat.log2 (14 + 2)) = 256 ∧
    2 ^ ((Nat.log2 (14 + 2)) ^ 2) = 65536 := by
  decide

end PNP.BH95SharpnessAndWitnessTheorem
