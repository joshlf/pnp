/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvM99BucketCompilerCore

/-!
# Buhrman–van Melkebeek (1999): Sharpness Contrasts and Executable `decide` Witnesses

This module proves three sharp necessity/optimality theorems for the Buhrman–van Melkebeek (1999)
(`doi:10.1006/jcss.1999.1650`) hard-set measure-zero theorems together with four kernel-checked
executable `decide` witnesses:

1. **Why the Sublinear Query Budget `α < 1` Matters (`bvm99_linear_queries_break_simple_pigeonhole`):**
   - At the counting bottleneck, setting `zLen = bucket.length` (no strict compression `zLen < |bucket|`)
     allows an explicit query-table evaluator `E` whose `inMajRange` covers EVERY target bitmask
     `aMask < 2 ^ bucket.length`, breaking the minority bound of `bvm99_majority_diagonalization_lemma`.
   - At the machine level, unrestricted `≤_{tt}^p` reductions (`PolyTTRed`) with linear query budget
     `2 * (n + 1)` can exhaustively query every binary word of length `≤ Nat.log 2 (n + 1)`,
     defeating the sublinear short-query separation `q(n) < 2 ^ k`.
2. **Why `P`-Hard Sets Have Measure `1` (`bvm99_p_hard_measure_one`):**
   - Every nontrivial language `H` (`∃ y₀ y₁, H y₀ = false ∧ H y₁ = true`) is `≤_m^p`-hard for `InP`
     (`H ∈ HardSetsOf InP PolyManyOneRed`).
   - The complement `{H | H ∉ HardSetsOf InP PolyManyOneRed}` contains only the two constant
     languages `fun _ => false` and `fun _ => true`, which has `p`-measure zero (`HasPMeasureZero`)
     and `p₂`-measure zero (`HasP2MeasureZero`), so `HardSetsOf InP PolyManyOneRed` has `p`-measure `1`
     and `¬ HasPMeasureZero (HardSetsOf InP PolyManyOneRed)` / `¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed)`.
3. **Why `μ_p(NP) ≠ 0` Cannot Be Dropped Unconditionally (`bvm99_p_eq_np_makes_np_hard_measure_one`):**
   - If `InP = InNP`, then `HasPMeasureZero InNP`, `HasP2MeasureZero InNP`, every nontrivial `H` is
     `≤_m^p`-hard (and hence `≤_{n^α-tt}^p`-hard for every `0 ≤ α`) for `InNP`, and
     `HardSetsOf InNP (SublinearTTRed α)` has `p`-measure `1` (in particular, NOT `p₂`-measure `0`).
4. **Executable `decide` Witnesses (Section 4):**
   Four finite kernel-checked `decide` theorems witnessing exact `ℚ`-martingale conservation on
   `{0,1}³`, `2`-query-vs-`4`-input truth-table compression on `Fin 8`, trivial `≤_m`-hardness of
   every non-constant oracle on `Fin 4`, and `q = 2 < m = 4` target freedom.
-/

set_option autoImplicit false

namespace PNP.BvM99SharpnessAndWitnessTheorem

open scoped BigOperators
open PNP.BvM99MeasureAndQueryHardnessCore
open PNP.BvM99ClassMeasureAndBucketCore
open PNP.BvM99BucketCompilerCore

/-! ## Section 1: Sharpness of the Sublinear Query Budget (`α < 1`) -/

/-- Exact enumeration of all binary words of length `≤ m`: `natToWord 0, ..., natToWord (2^(m+1) - 2)`. -/
def allWordsUpToLen (m : ℕ) : List Word :=
  (List.range (2 ^ (m + 1) - 1)).map natToWord

/-- Every word `w` with `w.length ≤ m` appears in `allWordsUpToLen m`, and
`(allWordsUpToLen m).length = 2 ^ (m + 1) - 1`. -/
theorem allWordsUpToLen_spec (m : ℕ) :
    (allWordsUpToLen m).length = 2 ^ (m + 1) - 1 ∧
    ∀ w : Word, w.length ≤ m → w ∈ allWordsUpToLen m := by
  refine ⟨by simp [allWordsUpToLen], fun w hw => ?_⟩
  simp only [allWordsUpToLen, List.mem_map, List.mem_range]
  refine ⟨wordToNat w, ?_, natToWord_wordToNat w⟩
  have h1 := (wordToNat_bounds w).2
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ hw)
  omega

/-- Closed oracle-free `WordProg` emitting `allWordsUpToLen (Nat.log 2 (x.length + 1))` from `[.word x]`. -/
def exhaustiveLogQueryProg : WordProg :=
  .foldNat
    (.binop .natSub
      (.unop .natPow2 (.unop .natSucc (.unop .natLog2 (.binop .natAdd (.unop .wordLen (.var 0)) (.constNat 1)))))
      (.constNat 1))
    .nilList
    -- env: [i, acc, x]
    (.binop .listAppend (.var 1) (.binop .listCons (.unop .natToWord (.var 0)) .nilList))

/-- `exhaustiveLogQueryProg` is oracle-free. -/
theorem exhaustiveLogQueryProg_isOracleFree : exhaustiveLogQueryProg.IsOracleFree := by
  simp [exhaustiveLogQueryProg, WordProg.IsOracleFree]

/-- Polynomial fuel bound for `exhaustiveLogQueryProg`: emits all words of length `≤ Nat.log 2 (|x| + 1)`
using at most `2 * (|x| + 1)` queries. -/
theorem runsIn_exhaustiveLogQueryProg (x : Word) :
    let m := Nat.log 2 (x.length + 1)
    (allWordsUpToLen m).length ≤ 2 * (x.length + 1) ∧
    RunsIn (fun _ => false) exhaustiveLogQueryProg [.word x]
      (.list ((allWordsUpToLen m).map Val.word)) (128 * (x.length + 1) ^ 3) := by
  intro m
  set n := x.length
  set K := 2 ^ (m + 1) - 1
  have hK_le : K ≤ 2 * (n + 1) := by
    have hpow : 2 ^ m ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    dsimp only [K]; omega
  refine ⟨by simp only [allWordsUpToLen, List.length_map, List.length_range]; exact hK_le, ?_⟩
  have hn1 : 1 ≤ n + 1 := by omega
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ hn1
  have h1cu : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ hn1
  have hn_sq : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hsq_cu : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by nlinarith
  have hacc_w : ∀ k ≤ K, ∀ w ∈ (List.range k).map natToWord, w.length ≤ m := by
    intro k hk w hw
    simp only [List.mem_map, List.mem_range] at hw
    rcases hw with ⟨i, hi, rfl⟩
    have h1 := natToWord_length_le_log2 i
    have h2 : i + 1 < 2 ^ (m + 1) := by dsimp only [K] at hk; omega
    have h3 : Nat.log 2 (i + 1) < m + 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h2
    omega
  have hm_le : m ≤ n + 1 := le_trans (log2_le_self (n + 1)) (le_refl _)
  have hv0 : RunsIn (fun _ => false) (.var 0) [.word x] (.word x) (valSize (.word x) + 1) := by
    simpa using runsIn_var0 (fun _ => false) (.word x) []
  have hwl := runsIn_unop (op := .wordLen) hv0; simp only [evalUnaryOp] at hwl
  have hadd := runsIn_binop (op := .natAdd) hwl (runsIn_constNat _ [.word x] 1)
  simp only [evalBinOp] at hadd
  have hlog := runsIn_unop (op := .natLog2) hadd; simp only [evalUnaryOp] at hlog
  have hsucc := runsIn_unop (op := .natSucc) hlog; simp only [evalUnaryOp] at hsucc
  have hpow2 := runsIn_unop (op := .natPow2) hsucc; simp only [evalUnaryOp] at hpow2
  have hsub := runsIn_binop (op := .natSub) hpow2 (runsIn_constNat _ [.word x] 1)
  simp only [evalBinOp] at hsub
  let accVal : ℕ → Val := fun k => .list (((List.range k).map natToWord).map Val.word)
  have hfold := runsIn_foldNat_inv accVal hsub
    (by simpa [accVal] using runsIn_nilList (fun _ => false) [.word x])
    (stepCost := 30 * (n + 1) ^ 2)
    (fun i hi => by
      let envI : List Val := [.nat i, accVal i, .word x]
      have hiv0 : RunsIn (fun _ => false) (.var 0) envI (.nat i) (valSize (.nat i) + 1) := by
        simpa [envI] using runsIn_var0 (fun _ => false) (.nat i) [accVal i, .word x]
      have hiv1 : RunsIn (fun _ => false) (.var 1) envI
          (.list (((List.range i).map natToWord).map Val.word)) (valSize (accVal i) + 1) := by
        simpa [envI, accVal] using runsIn_var1 (fun _ => false) (.nat i) (accVal i) [.word x]
      have hnw := runsIn_unop (op := .natToWord) hiv0; simp only [evalUnaryOp] at hnw
      have hcons := runsIn_binop (op := .listCons) hnw (runsIn_nilList (fun _ => false) envI)
      simp only [evalBinOp] at hcons
      have happ := runsIn_binop (op := .listAppend) hiv1 hcons
      simp only [evalBinOp] at happ
      have heq : Val.list (((List.range i).map natToWord).map Val.word ++ [.word (natToWord i)]) =
          accVal (i + 1) := by
        simp [accVal, List.range_succ, List.map_append]
      rw [heq] at happ
      refine runsIn_mono ?_ happ
      have hi_len : (natToWord i).length ≤ m := hacc_w (i + 1) hi (natToWord i)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
      have hvs_i : valSize (.nat i) ≤ 2 * (n + 1) + 1 := by
        have := log2_le_self i; have hiK : i < K := hi; simp [valSize]; omega
      have hvs_wi : valSize (.word (natToWord i)) ≤ n + 2 := by simp [valSize]; omega
      have hvs_nil : valSize (.list []) = 1 := by simp [valSize]
      have hvs_sing : valSize (.list [.word (natToWord i)]) ≤ n + 4 := by
        rw [valSize_list_cons, hvs_nil]; omega
      have hvs_acc : ∀ k ≤ K, valSize (accVal k) ≤ 7 * (n + 1) ^ 2 := fun k hk => by
        have h1 := valSize_wordList_le ((List.range k).map natToWord) (n + 1) (fun w hw =>
          le_trans (hacc_w k hk w hw) hm_le)
        simp only [List.length_map, List.length_range] at h1
        have h2 : k * (n + 1 + 2) + 1 ≤ (2 * (n + 1)) * (3 * (n + 1)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (le_trans hk hK_le) (by omega)) 1
        have h3 : (2 * (n + 1)) * (3 * (n + 1)) = 6 * (n + 1) ^ 2 := by ring
        have hacc_eq : valSize (accVal k) = valSize (.list (((List.range k).map natToWord).map Val.word)) := rfl
        omega
      have hvs_a0 : valSize (accVal i) ≤ 7 * (n + 1) ^ 2 := hvs_acc i (le_of_lt hi)
      have hvs_a1 : valSize (accVal (i + 1)) ≤ 7 * (n + 1) ^ 2 := hvs_acc (i + 1) hi
      omega)
  refine runsIn_mono ?_ hfold
  have hvs_x : valSize (.word x) = n + 1 := by simp [valSize, n]
  have hvs_n : valSize (.nat n) ≤ n + 1 := by have := log2_le_self n; simp [valSize]; omega
  have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
  have hvs_n1 : valSize (.nat (n + 1)) ≤ n + 2 := by have := log2_le_self (n + 1); simp [valSize]; omega
  have hvs_m : valSize (.nat m) ≤ n + 2 := by have := log2_le_self m; simp [valSize]; omega
  have hvs_m1 : valSize (.nat (m + 1)) ≤ n + 3 := by have := log2_le_self (m + 1); simp [valSize]; omega
  have hvs_2m1 : valSize (.nat (2 ^ (m + 1))) ≤ n + 3 := by
    simp [valSize, Nat.log_pow (by omega : 1 < 2)]; omega
  have hvs_K : valSize (.nat K) ≤ n + 3 := by
    have : Nat.log 2 K ≤ m + 1 := by
      have := Nat.log_mono_right (b := 2) (Nat.sub_le (2 ^ (m + 1)) 1)
      rwa [Nat.log_pow (by omega : 1 < 2)] at this
    simp [valSize]; omega
  have hmul : K * (30 * (n + 1) ^ 2 + 1) ≤ 62 * (n + 1) ^ 3 := by
    have h1 : 30 * (n + 1) ^ 2 + 1 ≤ 31 * (n + 1) ^ 2 := by omega
    calc K * (30 * (n + 1) ^ 2 + 1) ≤ (2 * (n + 1)) * (31 * (n + 1) ^ 2) :=
          Nat.mul_le_mul hK_le h1
      _ = 62 * (n + 1) ^ 3 := by ring
  have hK_def : 2 ^ (m + 1) - 1 = K := rfl
  have hm_def : Nat.log 2 (n + 1) = m := rfl
  have hn_def : x.length = n := rfl
  rw [hn_def, hm_def, hK_def]
  omega

/-- **Sharpness Contrast 1 (`bvm99_linear_queries_break_simple_pigeonhole`):**
Why `α < 1` (strictly sublinear query compression `zLen < bucket.length`) is essential:
1. Whenever `k < 2 ^ (m + 1)` and `zLen = bucket.length = k` (no strict compression), there exist
   explicit `(Q, E)` making `k` short queries (`0` long queries) such that
   `inMajRange Q E m bucket k aMask = true` for EVERY target mask `aMask < 2 ^ k`, so
   `|{a | inMajRange ... = true}| = 2 ^ k` (defeating the minority bound of
   `bvm99_majority_diagonalization_lemma`).
2. With linear query budget `2 * (n + 1)` (unrestricted `PolyTTRed`), `exhaustiveLogQueryProg` queries
   ALL `2 ^ (⌊log₂(n + 1)⌋ + 1) - 1` strings of length `≤ ⌊log₂(n + 1)⌋` in polynomial time. -/
theorem bvm99_linear_queries_break_simple_pigeonhole :
    (∀ (k m : ℕ) (bucket : List Word), bucket.length = k → bucket.Nodup → k < 2 ^ (m + 1) →
      ∃ (Q : Word → List Word) (E : Word → List Bool → Bool),
        (∀ x ∈ bucket, (Q x).length = k ∧ (shortQueries m (Q x)).length = k ∧
          (longQueries m (Q x)).length = 0) ∧
        ∀ aMask < 2 ^ k, inMajRange Q E m bucket k aMask = true) ∧
    (∀ x : Word,
      let m := Nat.log 2 (x.length + 1)
      (allWordsUpToLen m).length ≤ 2 * (x.length + 1) ∧
      (∀ w : Word, w.length ≤ m → w ∈ allWordsUpToLen m) ∧
      RunsIn (fun _ => false) exhaustiveLogQueryProg [.word x]
        (.list ((allWordsUpToLen m).map Val.word)) (128 * (x.length + 1) ^ 3)) := by
  refine ⟨fun k m bucket hlen hnd hkm => ?_, fun x => ?_⟩
  · let qs : List Word := (List.range k).map natToWord
    let Q : Word → List Word := fun _ => qs
    let E : Word → List Bool → Bool := fun x bs => bs.getD (bucket.idxOf x) false
    have hqs_len : qs.length = k := by simp [qs]
    have hqs_nd : qs.Nodup := List.Nodup.map natToWord_injective List.nodup_range
    have hqs_short : ∀ w ∈ qs, w.length ≤ m := by
      intro w hw
      simp only [qs, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩
      have h1 := natToWord_length_le_log2 i
      have h2 : i + 1 < 2 ^ (m + 1) := by omega
      have h3 : Nat.log 2 (i + 1) < m + 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h2
      omega
    have hdedup_eq : ∀ xs : List Word, xs.Nodup → dedupWords xs = xs := by
      intro xs hxs
      have hgen : ∀ (ys acc : List Word), ys.Nodup → (∀ y ∈ ys, y ∉ acc) →
          ys.foldl (fun a y => if decide (y ∈ a) then a else a ++ [y]) acc = acc ++ ys := by
        intro ys; induction ys with
        | nil => intro acc _ _; simp
        | cons y ys ih =>
          intro acc hynd hdisj
          rw [List.nodup_cons] at hynd
          simp only [List.foldl_cons]
          have hnot : y ∉ acc := hdisj y List.mem_cons_self
          have hdec : decide (y ∈ acc) = false := decide_eq_false hnot
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := ih (acc ++ [y]) hynd.2 (fun z hz hmem => by
            rcases List.mem_append.mp hmem with ha | hs
            · exact hdisj z (List.mem_cons_of_mem y hz) ha
            · simp only [List.mem_singleton] at hs; subst hs; exact hynd.1 hz)
          simpa [List.append_assoc] using h1
      simpa [dedupWords] using hgen xs [] hxs (fun _ _ h => by cases h)
    have hfilt_short : qs.filter (fun w => decide (w.length ≤ m)) = qs :=
      List.filter_eq_self.mpr fun w hw => decide_eq_true (hqs_short w hw)
    have hfilt_long : qs.filter (fun w => decide (m < w.length)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw; have := hqs_short w hw; simp; omega
    have hshort_eq : shortQueries m qs = qs := by
      unfold shortQueries; rw [hfilt_short, hdedup_eq qs hqs_nd]
    have hlong_eq : longQueries m qs = [] := by
      unfold longQueries; rw [hfilt_long]; rfl
    have hcomb_eq : ∀ zMask uMask i, i < k →
        (combineQueryAnswers m qs zMask uMask).getD i false = maskBit zMask i := by
      intro zMask uMask i hi
      unfold combineQueryAnswers
      rw [hshort_eq]
      have hi_lt : i < qs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi_lt,
        Option.map_some, Option.getD_some]
      have hlen_i : qs[i].length ≤ m := hqs_short qs[i] (List.getElem_mem hi_lt)
      simp only [hlen_i, ↓reduceIte]
      have hidx : qs.idxOf qs[i] = i := List.Nodup.idxOf_getElem hqs_nd i hi_lt
      rw [hidx]
    refine ⟨Q, E, fun x _ => ⟨hqs_len, by simp [Q, hshort_eq, hqs_len], by simp [Q, hlong_eq]⟩,
      fun aMask ha => ?_⟩
    unfold inMajRange
    rw [List.any_eq_true]
    refine ⟨aMask, List.mem_range.mpr ha, ?_⟩
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < bucket.length := List.mem_range.mp hi
    have hi_k : i < k := by omega
    have hbi : bucket.getD i [] = bucket[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hidx : bucket.idxOf (bucket.getD i []) = i := by
      rw [hbi]; exact List.Nodup.idxOf_getElem hnd i hi'
    have hmaj : majBit Q E m (bucket.getD i []) aMask = maskBit aMask i := by
      unfold majBit
      have hql : (longQueries m (Q (bucket.getD i []))).length = 0 := by simp [Q, hlong_eq]
      rw [hql]
      have hE0 : E (bucket.getD i []) (combineQueryAnswers m (Q (bucket.getD i [])) aMask 0) =
          maskBit aMask i := by
        dsimp only [E, Q]; rw [hidx]; exact hcomb_eq aMask 0 i hi_k
      simp only [pow_zero, List.range_one, List.filter_cons, List.filter_nil, hE0]
      cases maskBit aMask i <;> decide
    rw [hmaj]; simp
  · exact ⟨(runsIn_exhaustiveLogQueryProg x).1, (allWordsUpToLen_spec _).2,
      (runsIn_exhaustiveLogQueryProg x).2⟩

/-! ## Section 2: Why `P`-Hard Sets Have Measure `1` (`bvm99_p_hard_measure_one`) -/

/-- Exact rational martingale succeeding on the constant language `fun _ => b`:
doubles capital on every bit equal to `b`, zeroing out on any disagreement. -/
def constLangMart (b : Bool) : RatMartingale :=
  fun w => if w.all (· == b) then (2 : ℚ) ^ w.length else 0

/-- `constLangMart b` is an exact rational martingale succeeding on `fun _ => b`. -/
theorem constLangMart_spec (b : Bool) :
    IsMartingale (constLangMart b) ∧ Succeeds (constLangMart b) (fun _ => b) := by
  refine ⟨⟨fun w => by unfold constLangMart; split_ifs <;> positivity, fun w => ?_⟩, fun B => ?_⟩
  · unfold constLangMart
    by_cases hw : w.all (· == b) = true
    · rw [List.all_append, List.all_append, hw]
      cases b
      · simp [pow_succ]; ring
      · simp [pow_succ]; ring
    · have hwf : w.all (· == b) = false := Bool.eq_false_iff.mpr hw
      rw [List.all_append, List.all_append, hwf]; simp
  · let k : ℕ := B.num.toNat + 1
    refine ⟨k, ?_⟩
    unfold constLangMart
    have hall : (charPrefix (fun _ => b) k).all (· == b) = true := by
      rw [List.all_eq_true]; intro c hc
      simp only [charPrefix, List.mem_map] at hc
      rcases hc with ⟨_, _, rfl⟩; simp
    simp only [hall, ↓reduceIte, charPrefix_length]
    have h1 : B ≤ (k : ℚ) := by
      have hnum : B.num ≤ (k : ℤ) := by dsimp only [k]; omega
      have hden : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
      have hB : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
      rw [hB, div_le_iff₀ (by positivity : (0 : ℚ) < (B.den : ℚ))]
      have h2 : (B.num : ℚ) ≤ (k : ℚ) := by exact_mod_cast hnum
      have h3 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      nlinarith
    exact le_trans h1 (by exact_mod_cast nat_le_two_pow k)

/-- Closed 1-argument `WordProg` computing `constLangMart b w` in quadratic time. -/
def constLangMartProg (b : Bool) : WordProg :=
  .ite
    (foldAllProg (.unop .wordLen (.var 0))
      (.binop .boolEq (.binop .wordGet (.var 0) (.var 2)) (.constBool b)))
    (.unop .ratOfNat (.unop .natPow2 (.unop .wordLen (.var 0))))
    (.unop .ratOfNat (.constNat 0))

/-- Every singleton constant language `{fun _ => b}` has `p`-measure zero. -/
theorem hasPMeasureZero_singleton_const (b : Bool) :
    HasPMeasureZero ({fun _ => b} : Set Lang) := by
  have hof : (constLangMartProg b).IsOracleFree := by
    simp [constLangMartProg, foldAllProg, WordProg.IsOracleFree]
  have hrun : ∀ w : List Bool,
      RunsIn (fun _ => false) (constLangMartProg b) [.word w] (.rat (constLangMart b w))
        (64 * (w.length + 1) ^ 2) := by
    intro w
    set n := w.length
    have hvs_w : valSize (.word w) = n + 1 := by simp [valSize, n]
    have hv0 : RunsIn (fun _ => false) (.var 0) [.word w] (.word w) (valSize (.word w) + 1) := by
      simpa using runsIn_var0 (fun _ => false) (.word w) []
    have hwl := runsIn_unop (op := .wordLen) hv0; simp only [evalUnaryOp] at hwl
    have hall := runsIn_foldAllProg (fun i => w.getD i false == b) hwl
      (cp := 4 * (n + 1) + 8)
      (fun i hi acc => by
        let envI : List Val := [.nat i, .bool acc, .word w]
        have hiv0 : RunsIn (fun _ => false) (.var 0) envI (.nat i) (valSize (.nat i) + 1) := by
          simpa [envI] using runsIn_var0 (fun _ => false) (.nat i) [.bool acc, .word w]
        have hiv2 : RunsIn (fun _ => false) (.var 2) envI (.word w) (valSize (.word w) + 1) := by
          simpa [envI] using runsIn_var2 (fun _ => false) (.nat i) (.bool acc) (.word w) []
        have hwg := runsIn_binop (op := .wordGet) hiv0 hiv2; simp only [evalBinOp] at hwg
        have hcb := runsIn_constBool (fun _ => false) envI b
        have heq := runsIn_binop (op := .boolEq) hwg hcb; simp only [evalBinOp] at heq
        refine runsIn_mono ?_ heq
        have h1 : valSize (.nat i) ≤ n + 1 := by have := log2_le_self i; simp [valSize]; omega
        have h2 := valSize_bool (w.getD i false)
        have h3 := valSize_bool b
        have h4 := valSize_bool (w.getD i false == b)
        omega)
    have hall_eq : ((List.range n).all fun i => w.getD i false == b) = w.all (· == b) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · intro h c hc
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        have h1 := h i hi
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h1
      · intro h i hi
        have h1 := h w[i] (List.getElem_mem hi)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h1
    rw [hall_eq] at hall
    have hpow := runsIn_unop (op := .natPow2) hwl; simp only [evalUnaryOp] at hpow
    have hrt := runsIn_unop (op := .ratOfNat) hpow; simp only [evalUnaryOp] at hrt
    have hrf := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) [.word w] 0)
    simp only [evalUnaryOp] at hrf
    have hite := runsIn_ite hall (fun _ => hrt) (fun _ => hrf)
    have hval : (if w.all (· == b) = true then Val.rat ((2 ^ n : ℕ) : ℚ) else Val.rat ((0 : ℕ) : ℚ)) =
        .rat (constLangMart b w) := by
      unfold constLangMart; dsimp only [n]; split_ifs <;> simp
    rw [hval] at hite
    refine runsIn_mono ?_ hite
    have hvs_n : valSize (.nat n) ≤ n + 1 := by have := log2_le_self n; simp [valSize]; omega
    have hvs_2n : valSize (.nat (2 ^ n)) = n + 1 := by simp [valSize, Nat.log_pow (by omega : 1 < 2)]
    have hvs_r2n : valSize (.rat ((2 ^ n : ℕ) : ℚ)) ≤ n + 3 := by
      simp [valSize, Nat.log_pow (by omega : 1 < 2)]
    have hvs_0 : valSize (.nat 0) = 1 := by simp [valSize]
    have hvs_r0 : valSize (.rat ((0 : ℕ) : ℚ)) = 2 := by simp [valSize]
    have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hnsq : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have hmul : n * (4 * (n + 1) + 8 + 6) ≤ 18 * (n + 1) ^ 2 := by nlinarith
    dsimp only [n] at hvs_w hvs_n hvs_2n hvs_r2n h1sq hnsq hmul
    dsimp only [n]
    omega
  refine ⟨⟨constLangMart b, (constLangMart_spec b).1, constLangMartProg b, hof, 64, 2, hrun⟩, ?_⟩
  intro L hL; rw [Set.mem_singleton_iff] at hL; subst hL
  exact (constLangMart_spec b).2

/-- Closed constant-word `WordProg` returning a fixed binary word `y` on any input. -/
def constWordProg : Word → WordProg
  | [] => .nilWord
  | b :: bs => .binop .wordCons (.constBool b) (constWordProg bs)

/-- `constWordProg y` is oracle-free and runs in `O(|y|^2)` steps. -/
theorem constWordProg_spec (y : Word) (env : List Val) :
    (constWordProg y).IsOracleFree ∧
    RunsIn (fun _ => false) (constWordProg y) env (.word y) (y.length ^ 2 + 6 * y.length + 4) := by
  induction y with
  | nil => exact ⟨trivial, runsIn_mono (by omega) (runsIn_nilWord _ env)⟩
  | cons b bs ih =>
    refine ⟨⟨trivial, ih.1⟩, ?_⟩
    have h := runsIn_binop (op := .wordCons) (runsIn_constBool _ env b) ih.2
    simp only [evalBinOp] at h
    refine runsIn_mono ?_ h
    have := valSize_bool b
    have hvs : valSize (.word (b :: bs)) = bs.length + 2 := by simp [valSize]
    have hsq : (bs.length + 1) ^ 2 = bs.length ^ 2 + 2 * bs.length + 1 := by ring
    simp only [List.length_cons]; omega

/-- Every nontrivial language `H` (`∃ y₀ y₁, H y₀ = false ∧ H y₁ = true`) is `≤_m^p`-hard for `InP`. -/
theorem nontrivial_mem_hardSets_inP {H : Lang} (hnt : ∃ y₀ y₁ : Word, H y₀ = false ∧ H y₁ = true) :
    H ∈ HardSetsOf InP PolyManyOneRed := by
  rcases hnt with ⟨y₀, y₁, hy₀, hy₁⟩
  intro A hA
  rcases hA with ⟨P, hP⟩
  let f : Word → Word := fun x => if A x then y₁ else y₀
  let prog : WordProg := .ite P.prog (constWordProg y₁) (constWordProg y₀)
  let M : ℕ := max y₀.length y₁.length
  let Cw : ℕ := M ^ 2 + 6 * M + 8
  have hof : prog.IsOracleFree :=
    ⟨P.oracleFree, (constWordProg_spec y₁ []).1, (constWordProg_spec y₀ []).1⟩
  refine ⟨f, ⟨prog, hof, P.c + Cw, P.k⟩, ?_, fun x => ?_⟩
  · intro x
    dsimp only
    have hite := runsIn_ite (hP x) (fun _ => (constWordProg_spec y₁ [.word x]).2)
      (fun _ => (constWordProg_spec y₀ [.word x]).2)
    have hval : (if A x = true then Val.word y₁ else Val.word y₀) = .word (f x) := by
      dsimp only [f]; cases A x <;> rfl
    rw [hval] at hite
    refine runsIn_mono ?_ hite
    have h1 : 1 ≤ (x.length + 1) ^ P.k := Nat.one_le_pow _ _ (by omega)
    have h2 : (P.c + Cw) * (x.length + 1) ^ P.k =
        P.c * (x.length + 1) ^ P.k + Cw * (x.length + 1) ^ P.k := by ring
    have h3 : Cw ≤ Cw * (x.length + 1) ^ P.k := Nat.le_mul_of_pos_right _ h1
    have hsq0 : y₀.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_max_left _ _) 2
    have hsq1 : y₁.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_max_right _ _) 2
    have hle0 : y₀.length ≤ M := le_max_left _ _
    have hle1 : y₁.length ≤ M := le_max_right _ _
    dsimp only [Cw] at h2 h3 ⊢
    omega
  · dsimp only [f]; cases A x <;> simp [hy₀, hy₁]

/-- **Sharpness Contrast 2 (`bvm99_p_hard_measure_one`):**
`HardSetsOf InP PolyManyOneRed` has `p`-measure `1` (its complement `{H | H ∉ HardSetsOf InP PolyManyOneRed}`
is contained in `{fun _ => false, fun _ => true}` and therefore has `p`-measure zero), and
consequently `HardSetsOf InP PolyManyOneRed` has neither `p`-measure zero nor `p₂`-measure zero. -/
theorem bvm99_p_hard_measure_one :
    (∀ H : Lang, (∃ y₀ y₁ : Word, H y₀ = false ∧ H y₁ = true) → H ∈ HardSetsOf InP PolyManyOneRed) ∧
    HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InP PolyManyOneRed}) ∧
    ¬ HasPMeasureZero (HardSetsOf InP PolyManyOneRed) ∧
    ¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed) := by
  have hcomp_sub : {H : Lang | H ∉ HardSetsOf InP PolyManyOneRed} ⊆
      ({fun _ => false} : Set Lang) ∪ {fun _ => true} := by
    intro H hH
    by_cases h0 : ∃ y₀, H y₀ = false
    · by_cases h1 : ∃ y₁, H y₁ = true
      · rcases h0 with ⟨y₀, hy₀⟩; rcases h1 with ⟨y₁, hy₁⟩
        exact absurd (nontrivial_mem_hardSets_inP ⟨y₀, y₁, hy₀, hy₁⟩) hH
      · push Not at h1
        exact Or.inl (funext fun y => Bool.eq_false_iff.mpr (h1 y))
    · push Not at h0
      exact Or.inr (funext fun y => by
        cases hy : H y with | true => rfl | false => exact absurd hy (h0 y))
  have hcomp_zero : HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InP PolyManyOneRed}) :=
    hasPMeasureZero_mono hcomp_sub
      (hasPMeasureZero_union (hasPMeasureZero_singleton_const false) (hasPMeasureZero_singleton_const true))
  have hnot_p2 : ¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed) := by
    intro hp2
    have huniv : HasP2MeasureZero (Set.univ : Set Lang) := by
      have heq : (Set.univ : Set Lang) =
          HardSetsOf InP PolyManyOneRed ∪ {H : Lang | H ∉ HardSetsOf InP PolyManyOneRed} := by
        ext H; simp [em]
      rw [heq]
      exact hasP2MeasureZero_union hp2 (hasPMeasureZero_imp_hasP2MeasureZero hcomp_zero)
    exact not_hasP2MeasureZero_inEXP (hasP2MeasureZero_mono (Set.subset_univ InEXP) huniv)
  exact ⟨fun _ h => nontrivial_mem_hardSets_inP h, hcomp_zero,
    fun hp => hnot_p2 (hasPMeasureZero_imp_hasP2MeasureZero hp), hnot_p2⟩

/-! ## Section 3: Why `μ_p(NP) ≠ 0` Cannot Be Dropped Unconditionally -/

/-- **Sharpness Contrast 3 (`bvm99_p_eq_np_makes_np_hard_measure_one`):**
If `P = NP` (`∀ L, InNP L → InP L`), then `InNP` has `p`-measure zero (and `p₂`-measure zero),
every nontrivial language is `≤_m^p`-hard (hence `≤_{n^α-tt}^p`-hard for all `0 ≤ α`) for `InNP`,
and `HardSetsOf InNP (SublinearTTRed α)` has `p`-measure `1` (in particular, NOT `p₂`-measure zero). -/
theorem bvm99_p_eq_np_makes_np_hard_measure_one (hpeq : ∀ L : Lang, InNP L → InP L) :
    HasPMeasureZero InNP ∧
    HasP2MeasureZero InNP ∧
    HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InNP PolyManyOneRed}) ∧
    (∀ (α : ℚ), 0 ≤ α →
      HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InNP (SublinearTTRed α)}) ∧
      ¬ HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α))) := by
  have hnp_p : HasPMeasureZero InNP := hasPMeasureZero_mono (fun _ h => hpeq _ h) hasPMeasureZero_inP
  have hsub_m : HardSetsOf InP PolyManyOneRed ⊆ HardSetsOf InNP PolyManyOneRed :=
    fun _ hH A hA => hH A (hpeq A hA)
  have hcomp_m : HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InNP PolyManyOneRed}) :=
    hasPMeasureZero_mono (fun _ hH hP => hH (hsub_m hP)) bvm99_p_hard_measure_one.2.1
  refine ⟨hnp_p, hasPMeasureZero_imp_hasP2MeasureZero hnp_p, hcomp_m, fun α hα => ?_⟩
  have hsub_tt : HardSetsOf InP PolyManyOneRed ⊆ HardSetsOf InNP (SublinearTTRed α) :=
    fun _ hH A hA => boundedTTRed_imp_sublinearTTRed hα (polyManyOneRed_imp_boundedTTRed_one (hH A (hpeq A hA)))
  exact ⟨hasPMeasureZero_mono (fun _ hH hP => hH (hsub_tt hP)) bvm99_p_hard_measure_one.2.1,
    fun hp2 => bvm99_p_hard_measure_one.2.2.2 (hasP2MeasureZero_mono hsub_tt hp2)⟩

/-! ## Section 4: Executable Kernel-Checked `decide` Witnesses -/

/-- Exact integer-scaled `ℚ`-martingale numerator on `{0,1}³` doubling on even-parity 3-bit strings
(`b₀ ⊕ b₁ ⊕ b₂ = false`), embedding into `ℚ` via `fun w => (parityMart3Num w : ℚ)`. -/
def parityMart3Num : List Bool → ℕ
  | [] => 1
  | [_] => 1
  | [_, _] => 1
  | [b₀, b₁, b₂] => if xor (xor b₀ b₁) b₂ = false then 2 else 0
  | _ => 0

/-- Concrete finite `ℚ`-martingale on `{0,1}³` doubling on even-parity 3-bit strings. -/
def parityMart3 (w : List Bool) : ℚ := (parityMart3Num w : ℚ)

/-- **Executable `decide` Witness 1 (`witness_martingale_conservation_len3`):**
Exact finite-prefix martingale conservation `∑_{w ∈ {0,1}³} d(w) = 8 · d([])` and exact
step-by-step averaging `d(w0) + d(w1) = 2 · d(w)` on all prefixes of length `≤ 2`, checked
executably by `decide` (with exact `ℚ` lift in `witness_martingale_conservation_len3_rat`). -/
theorem witness_martingale_conservation_len3 :
    ((wordsOfLen 3).map parityMart3Num).sum = 8 * parityMart3Num [] ∧
    (∀ w ∈ wordsOfLen 0, parityMart3Num (w ++ [false]) + parityMart3Num (w ++ [true]) = 2 * parityMart3Num w) ∧
    (∀ w ∈ wordsOfLen 1, parityMart3Num (w ++ [false]) + parityMart3Num (w ++ [true]) = 2 * parityMart3Num w) ∧
    (∀ w ∈ wordsOfLen 2, parityMart3Num (w ++ [false]) + parityMart3Num (w ++ [true]) = 2 * parityMart3Num w) := by
  decide

/-- Exact `ℚ` conservation corollary for `parityMart3` derived directly from the `decide` witness. -/
theorem witness_martingale_conservation_len3_rat :
    ((wordsOfLen 3).map parityMart3).sum = 8 * parityMart3 [] := by
  have h := witness_martingale_conservation_len3.1
  have hcast : ((wordsOfLen 3).map parityMart3).sum = (((wordsOfLen 3).map parityMart3Num).sum : ℚ) := by
    unfold parityMart3
    induction (wordsOfLen 3) with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [hcast, h]; simp [parityMart3]

/-- Concrete 2-query truth-table evaluator mapping an 8-bit oracle bitmask `o < 256` (probing
positions `2` and `5` in `Fin 8`) to a 4-bit output mask in `Fin 16`. -/
def twoQueryEvalFin8 (o : ℕ) : ℕ :=
  let b0 := maskBit o 2
  let b1 := maskBit o 5
  (if b0 then 1 else 0) + (if b1 then 2 else 0) +
    (if xor b0 b1 then 4 else 0) + (if b0 && b1 then 8 else 0)

/-- **Executable `decide` Witness 2 (`witness_two_query_compression_fin8`):**
A `2`-query non-adaptive reduction on `4` independent inputs probing `Fin 8` hits exactly `4` of
the `16` output vectors across all oracles `o : ℕ` (and in particular across all `256` oracles
in `Fin 256`), leaving `12` unreachable targets and forcing a deterministic bit prediction on
the remaining outputs, checked by `decide`. -/
theorem witness_two_query_compression_fin8 :
    ((List.range 16).filter fun t => ([0, 4, 32, 36].any fun o => decide (twoQueryEvalFin8 o = t))).length = 4 ∧
    ((List.range 16).filter fun t => ([0, 4, 32, 36].all fun o => decide (twoQueryEvalFin8 o ≠ t))).length = 12 ∧
    (∀ o : ℕ, twoQueryEvalFin8 o ∈ [0, 5, 6, 11]) ∧
    ∃ target : Fin 16, ∀ o : ℕ, twoQueryEvalFin8 o ≠ target.1 := by
  refine ⟨by decide, by decide, fun o => ?_, ⟨1, by omega⟩, fun o => ?_⟩
  · unfold twoQueryEvalFin8
    cases maskBit o 2 <;> cases maskBit o 5 <;> decide
  · unfold twoQueryEvalFin8
    cases maskBit o 2 <;> cases maskBit o 5 <;> decide

/-- **Executable `decide` Witness 3 (`witness_nontrivial_fin4_many_one_hard`):**
Every non-constant oracle `h < 16` (encoding `Fin 4 → Bool` via `maskBit`) accepts an explicit
many-one reduction `f x := if g x then y₁ else y₀` from every target function `g < 16`, checked
exhaustively over all `2⁴ × 2⁴ = 256` pairs by `decide`. -/
theorem witness_nontrivial_fin4_many_one_hard :
    ((List.range 16).all fun h =>
      match (List.range 4).find? (fun x => !maskBit h x),
            (List.range 4).find? (fun y => maskBit h y) with
      | some y₀, some y₁ =>
          (List.range 16).all fun g =>
            (List.range 4).all fun x =>
              maskBit g x == maskBit h (if maskBit g x then y₁ else y₀)
      | _, _ => true) = true := by
  decide

/-- **Executable `decide` Witness 4 (`witness_query_budget_counting_q2_m4`):**
Quantitative `q = 2 < m = 4` counting witness: `2 ^ q = 4 < 16 = 2 ^ m`, leaving `12 ≥ 2` free
targets with exact minority ratio `2 * 2 ^ q ≤ 2 ^ m`, checked by `decide`. -/
theorem witness_query_budget_counting_q2_m4 :
    2 ^ 2 < 2 ^ 4 ∧
    2 * 2 ^ 2 ≤ 2 ^ 4 ∧
    2 ^ 4 - 2 ^ 2 = 12 ∧
    (Finset.univ.filter fun u : Fin 4 → Bool =>
      decide (u ⟨0, by omega⟩ = u ⟨1, by omega⟩ ∧ u ⟨2, by omega⟩ = u ⟨3, by omega⟩)).card = 4 := by
  decide

end PNP.BvM99SharpnessAndWitnessTheorem
