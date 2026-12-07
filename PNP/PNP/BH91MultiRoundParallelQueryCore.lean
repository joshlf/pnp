/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabePeqNPTheorem

/-!
# Buss–Hay (1991) Multi-Round Parallel Oracle Machines, `CensusSAT`, and Census Uniqueness

This module establishes the concrete polynomial-time computational foundations for Samuel R. Buss
and Louise Hay's paper *"On truth-table reducibility to SAT"* (*Information and Computation*
**91**(1):86–102, March 1991, `doi:10.1016/0890-5401(91)90075-d`):

1. **Concrete `CorePolyTimeFn` & `InNP` Verifier Toolkit:**
   Provides Boolean, unary-arithmetic, bit-counting (`countTrueBitsW`), and characteristic-vector
   (`charVecW`) combinators in `CorePolyTimeFn`, together with bidirectional verifier bridges
   `core_polyVerifier_implies_inNP` (any `CorePolyTimeFn` predicate with a polynomial witness-length
   bound places a language in `InNP`) and `inNP_has_core_verifier` (every `A ∈ InNP` has a
   concrete `CorePolyTimeFn` verifier via `inBM_NP_cookLevin_reduction` and `evalFormulaWord`).
2. **Concrete Multi-Round Non-Adaptive (Parallel) Oracle Machines (`MultiRoundParallelMachine r`):**
   Formalizes `r`-round parallel polynomial-time oracle machines over `CorePolyTimeFn`: at round
   `i : Fin r`, given `x` and all previous answer vectors `(a_0, ..., a_{i-1})`, the machine emits a
   polynomial-size batch `qs_i` of queries to oracle `A`, receives the entire answer vector
   `qs_i.map A` simultaneously, and after `r` rounds outputs `decideOut`. Defines
   `InMultiRoundParallel r A L` (`P_{||r}^A`) and `InMultiRoundParallelNP r L` (`P_{||r}^{NP}`),
   proves explicit polynomial envelopes (`execHistory_poly_bound`), and establishes exact
   equivalence with parallel `SAT` queries (`inMultiRoundParallelNP_iff_satWord`).
3. **Count-Threshold Oracle (`CensusSAT A`) and `CensusSAT A ∈ NP`:**
   Defines `CensusSAT A` (asking whether `|{j | qs[j] ∈ A}| ≥ t`), constructs a reusable strictly
   increasing multi-witness batch verifier `verifyWitnessBatchW` in `CorePolyTimeFn`, and proves
   concretely that `InNP A → InNP (CensusSAT A)` (`censusSAT_inNP`).
4. **Census Uniqueness, Closure Laws, and `P_{||1}^{NP} = P^{NP[O(log n)]}`:**
   Proves the core combinatorial uniqueness lemma (`unique_witness_set_at_true_census`): at the true
   YES-count `c* = countYes A qs`, every strictly increasing `c*`-element witness index list
   uniquely recovers `qs.map A`. Proves closure under `P` inclusion, round monotonicity, complement,
   union, intersection, and `≤^p_m`-reductions, plus the concrete `O(log n)`-query adaptive
   binary-search equivalence (`oneRoundParallelNP_iff_logAdaptiveNP`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BH91MultiRoundParallelQueryCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (exists_not_mem_of_nodup_length_lt)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_clockedInBM_P inBM_P_iff_corePolyTimeFn_singleton
  inBM_NP_of_corePolyTimeReduces inBM_NP_cookLevin_reduction inBM_P_implies_inBM_NP)
open PNP.YapThirdLevelCollapseCore (evalFormulaWord core_evalFormulaWord
  evalFormulaWord_encodeFormula evalFormulaWord_of_satWord_false core_headD_false core_isPairWord)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP inP_implies_bmPolyTimeBool bmPolyTimeBool_implies_inP
  core_verifier_implies_inNP takeUnary takeUnary_eq core_takeUnary dropUnary dropUnary_eq core_dropUnary)
open PNP.OgiwaraWatanabeLeftSetCore (ManyOneWitness ManyOneReduces)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList decodeWordList_encodeWordList
  length_decodeWordList_le encodeWordList_length_le_of_bound
  core_foldWordList core_foldWordList_add core_loopN_bounded
  revWordListW core_revWordListW revWordListW_encodeWordList
  appendWordListW core_appendWordListW appendWordListW_encodeWordList
  mapWordListW core_mapWordListW mapWordListW_encodeWordList
  filterWordListW core_filterWordListW filterWordListW_encodeWordList
  flatMapWordListW core_flatMapWordListW flatMapWordListW_encodeWordList
  anyWordListW core_anyWordListW anyWordListW_encodeWordList
  containsWordListW core_containsWordListW containsWordListW_encodeWordList
  countWordListW core_countWordListW countWordListW_eq
  rangeUnaryW core_rangeUnaryW rangeUnaryW_eq
  tailWordListW core_tailWordListW tailWordListW_encodeWordList
  getElemUnaryW core_getElemUnaryW getElemUnaryW_encodeWordList getElemUnaryW_length_le
  unaryWord unaryWord_length unaryMulNat core_unaryMulNat unaryPowNat core_unaryPowNat
  dropUnaryW core_dropUnaryW takeUnaryW core_takeUnaryW
  unaryLeW core_unaryLeW halfUnaryW core_halfUnaryW)

/-- Binary word (`List Bool`), shared across `CorePolyTimeFn`, `InP`, and `InNP`. -/
abbrev Word := List Bool

private theorem isPairWord_elim {z : Word} (h : isPairWord z = true) :
    z = pairWord (fstWord z) (sndWord z) :=
  (beq_iff_eq.mp h).symm

private theorem sndWord_lt_of_isPairWord {z : Word} (h : isPairWord z = true) :
    (sndWord z).length < z.length := by
  have heq := isPairWord_elim h
  have hl : z.length = 2 * (fstWord z).length + (sndWord z).length + 1 := by
    conv_lhs => rw [heq, pairWord_length]
  omega

/-! ## Section 1: Concrete `CorePolyTimeFn` Boolean, Unary, and `InNP` Verifier Toolkit -/

/-- Boolean negation on singleton-bit words in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by
    cases p u <;> rfl

/-- Boolean conjunction on singleton-bit words in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by
    cases p u <;> rfl

/-- Boolean disjunction on singleton-bit words in `CorePolyTimeFn`. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by
    cases p u <;> rfl

/-- Length-preserving unary projection (`unaryWord (f u).length`) in `CorePolyTimeFn`. -/
theorem core_unaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryWord (f u).length) := by
  have h := core_unaryMulNat 1 hf
  exact h.of_eq fun u => by simp [unaryMulNat]

/-- Unary polynomial `unaryWord (c * ((f u).length + 1) ^ k)` is computable in `CorePolyTimeFn`. -/
theorem core_polyUnary {f : Word → Word} (c k : Nat) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryWord (c * ((f u).length + 1) ^ k)) := by
  have hsucc : CorePolyTimeFn (fun u => true :: f u) := core_consBit_of hf true
  have hpow : CorePolyTimeFn (fun u => unaryPowNat k (true :: f u)) := core_unaryPowNat k hsucc
  have hmul : CorePolyTimeFn (fun u => unaryMulNat c (unaryPowNat k (true :: f u))) :=
    core_unaryMulNat c hpow
  exact hmul.of_eq fun u => by
    simp [unaryMulNat, unaryPowNat, unaryWord_length]

private theorem repeat_tail_eq_drop : ∀ (n : Nat) (w : Word), Nat.repeat List.tail n w = w.drop n
  | 0, _ => rfl
  | n + 1, w => by
      change (Nat.repeat List.tail n w).tail = w.drop (n + 1)
      rw [repeat_tail_eq_drop n w]
      induction n generalizing w with
      | zero => cases w <;> rfl
      | succ m ihm =>
          cases w with
          | nil => rfl
          | cons _ ws => exact ihm ws

/-- Exact characterization of `dropUnaryW nU w` as `w.drop nU.length`. -/
theorem dropUnaryW_eq_drop (nU w : Word) : dropUnaryW nU w = w.drop nU.length :=
  repeat_tail_eq_drop nU.length w

/-- Exact characterization of `unaryLeW a b` as `a.length ≤ b.length`. -/
theorem unaryLeW_eq_decide (a b : Word) : unaryLeW a b = decide (a.length ≤ b.length) := by
  unfold unaryLeW
  rw [dropUnaryW_eq_drop]
  by_cases h : a.length ≤ b.length
  · have hd : a.drop b.length = [] := List.drop_eq_nil_iff.mpr h
    simp [hd, h]
  · have hd : a.drop b.length ≠ [] := fun he => h (List.drop_eq_nil_iff.mp he)
    cases hc : a.drop b.length with
    | nil => exact absurd hc hd
    | cons _ _ => simp [h]

private theorem log2_eq_zero_of_lt_two {n : Nat} (h : n < 2) : Nat.log2 n = 0 := by
  rw [Nat.log2_def]
  have hge : ¬(2 ≤ n) := by omega
  simp [hge]

private theorem pow_log2_le_self {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h2 : 2 ≤ n
      · rw [Nat.log2_def]; simp only [h2, ↓reduceIte, Nat.pow_succ]
        have hih := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
        omega
      · rw [log2_eq_zero_of_lt_two (by omega)]; exact hn

private theorem lt_pow_succ_log2 (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h2 : 2 ≤ n
      · rw [Nat.log2_def]; simp only [h2, ↓reduceIte, Nat.pow_succ]
        have hih := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
        rw [Nat.pow_succ] at hih
        omega
      · rw [log2_eq_zero_of_lt_two (by omega)]; omega

/-- Strict upper bound `Nat.log2 n < n` for all `n ≥ 1`. -/
theorem log2_lt_self_of_pos {n : Nat} (hn : 1 ≤ n) : Nat.log2 n < n := by
  have h1 := pow_log2_le_self hn
  have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
  omega

/-- Exact equality of word lengths via `unaryLeW` in `CorePolyTimeFn`. -/
theorem core_lenEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length = (g u).length)]) :=
  (core_andBool (core_unaryLeW hf hg) (core_unaryLeW hg hf)).of_eq fun u => by
    simp only [unaryLeW_eq_decide]
    by_cases h : (f u).length = (g u).length
    · simp [h]
    · by_cases h1 : (f u).length ≤ (g u).length
      · have h2 : ¬(g u).length ≤ (f u).length := by omega
        simp [h, h1, h2]
      · simp [h, h1]

/-- Strict inequality `(f u).length < (g u).length` in `CorePolyTimeFn`. -/
theorem core_lenLt {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length < (g u).length)]) :=
  (core_unaryLeW (core_consBit_of hf true) hg).of_eq fun u => by
    simp only [unaryLeW_eq_decide, List.length_cons]
    rfl

/-- Count `true` bits in a binary word `w`. -/
def countTrueBits (w : Word) : Nat :=
  (w.filter id).length

private def countTrueStepW (st : Word) : Word :=
  let rem := fstWord st; let acc := sndWord st
  if rem.isEmpty then st
  else pairWord rem.tail (if rem.headD false then true :: acc else acc)

/-- Unary count of `true` bits in `w`, matching `unaryWord (countTrueBits w)`. -/
def countTrueBitsW (w : Word) : Word :=
  sndWord (Nat.repeat countTrueStepW w.length (pairWord w []))

private theorem repeat_countTrueBitsW : ∀ (k : Nat) (rem acc : Word),
    Nat.repeat countTrueStepW k (pairWord rem acc) =
    pairWord (rem.drop k) (unaryWord (countTrueBits (rem.take k)) ++ acc)
  | 0, rem, acc => rfl
  | k + 1, rem, acc => by
      change countTrueStepW (Nat.repeat countTrueStepW k (pairWord rem acc)) = _
      rw [repeat_countTrueBitsW k rem acc]
      simp only [countTrueStepW, fstWord_pairWord, sndWord_pairWord]
      by_cases hlt : k < rem.length
      · have hcons : rem.drop k = rem[k] :: rem.drop (k + 1) := List.drop_eq_getElem_cons hlt
        have htake : rem.take (k + 1) = rem.take k ++ [rem[k]] := List.take_succ_eq_append_getElem hlt
        rw [hcons, htake]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.headD_cons, countTrueBits, List.filter_append, List.length_append]
        cases rem[k] with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, id_eq, List.filter_nil,
              List.length_nil, Nat.add_zero]
        | true =>
            simp only [↓reduceIte, List.filter_cons, id_eq, List.filter_nil, List.length_singleton,
              unaryWord, List.replicate_succ, List.cons_append]
      · have hnil : rem.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hnil' : rem.drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        have htk : rem.take (k + 1) = rem.take k := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [hnil, hnil', htk]
        simp

/-- `countTrueBitsW w = unaryWord (countTrueBits w)`. -/
@[simp] theorem countTrueBitsW_eq (w : Word) :
    countTrueBitsW w = unaryWord (countTrueBits w) := by
  unfold countTrueBitsW
  rw [repeat_countTrueBitsW w.length w [], sndWord_pairWord, List.take_length, List.append_nil]

/-- `countTrueBitsW` is computable in `CorePolyTimeFn`. -/
theorem core_countTrueBitsW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => countTrueBitsW (f u)) := by
  rcases hf with ⟨wf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => countTrueStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_headD_false hrem) (core_consBit_of hacc true) hacc))).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded f (fun u => pairWord (f u) []) (fun st _ => countTrueStepW st)
    ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u st => ∃ r a : Word, st = pairWord r a ∧ r.length + a.length ≤ (f u).length)
    (2 * wf.coeff + 1) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ ⟨r, a, hst_eq, hlen⟩ => by
      subst hst_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos hn
      have hwf := wf.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases r with
      | nil =>
          exact ⟨[], a, by simp [countTrueStepW], hlen⟩
      | cons b rs =>
          cases b with
          | false =>
              refine ⟨rs, a, by simp [countTrueStepW], ?_⟩
              simp only [List.length_cons] at hlen ⊢; omega
          | true =>
              refine ⟨rs, true :: a, by simp [countTrueStepW], ?_⟩
              simp only [List.length_cons] at hlen ⊢; omega)
  exact core_snd_of hloop

/-- `countTrueBits w ≤ w.length`. -/
theorem countTrueBits_le_length (w : Word) : countTrueBits w ≤ w.length :=
  List.length_filter_le id w

/-- Characteristic bit-vector of length `m` for an index list `idxs : List Nat`. -/
def charVec (m : Nat) (idxs : List Nat) : Word :=
  (List.range m).map fun j => idxs.contains j

/-- Length of `charVec m idxs` is `m`. -/
@[simp] theorem charVec_length (m : Nat) (idxs : List Nat) : (charVec m idxs).length = m := by
  simp [charVec]

/-- Element `j < m` of `charVec m idxs` equals `idxs.contains j`. -/
@[simp] theorem charVec_getElem (m : Nat) (idxs : List Nat) (j : Nat) (hj : j < m) :
    (charVec m idxs).getD j false = idxs.contains j := by
  simp [charVec, List.getD_eq_getElem?_getD, hj]

/-- Polynomial-time characteristic bit-vector builder matching `charVec m idxs`. -/
def charVecW (mU idxsW : Word) : Word :=
  (decodeWordList (revWordListW (rangeUnaryW mU))).foldl
    (fun acc jU => containsWordListW idxsW jU :: acc) []

private theorem foldl_charVecW (idxs : List Nat) :
    ∀ (js : List Nat) (acc : Word),
      (js.map unaryWord).foldl
        (fun a jU => containsWordListW (encodeWordList (idxs.map unaryWord)) jU :: a) acc =
      (js.reverse.map fun j => idxs.contains j) ++ acc
  | [], acc => by simp
  | j :: js, acc => by
      rw [List.map_cons, List.foldl_cons]
      have hmem : containsWordListW (encodeWordList (idxs.map unaryWord)) (unaryWord j) =
          idxs.contains j := by
        rw [containsWordListW_encodeWordList]
        induction idxs with
        | nil => rfl
        | cons i is ih =>
            simp only [List.map_cons, List.contains_cons, ih]
            congr 1
            by_cases h : i = j
            · subst h; simp
            · have hne : unaryWord i ≠ unaryWord j := fun he =>
                h (by have := congrArg List.length he; simpa [unaryWord_length] using this)
              simp [h, Ne.symm h, hne, Ne.symm hne]
      rw [hmem, foldl_charVecW idxs js]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- `charVecW (unaryWord m) (encodeWordList (idxs.map unaryWord)) = charVec m idxs`. -/
@[simp] theorem charVecW_encode (m : Nat) (idxs : List Nat) :
    charVecW (unaryWord m) (encodeWordList (idxs.map unaryWord)) = charVec m idxs := by
  unfold charVecW
  rw [rangeUnaryW_eq, unaryWord_length, revWordListW_encodeWordList, decodeWordList_encodeWordList,
    ← List.map_reverse, foldl_charVecW, List.reverse_reverse, List.append_nil]
  rfl

/-- `charVecW` is computable in `CorePolyTimeFn`. -/
theorem core_charVecW {mFn idxsFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hidxs : CorePolyTimeFn idxsFn) :
    CorePolyTimeFn (fun u => charVecW (mFn u) (idxsFn u)) := by
  have hxs := core_revWordListW (core_rangeUnaryW hm)
  have hbit : CorePolyTimeFn (fun p =>
      [containsWordListW (idxsFn (sndWord (sndWord p))) (fstWord p)]) :=
    core_containsWordListW (core_comp hidxs (core_snd_of core_snd)) core_fst
  have hstep : CorePolyTimeFn (fun p =>
      containsWordListW (idxsFn (sndWord (sndWord p))) (fstWord p) :: fstWord (sndWord p)) :=
    (core_iteBool hbit
      (core_consBit_of (core_fst_of core_snd) true)
      (core_consBit_of (core_fst_of core_snd) false)).of_eq fun p => by
        cases containsWordListW (idxsFn (sndWord (sndWord p))) (fstWord p) <;> rfl
  exact core_foldWordList_add hxs (core_const []) hstep 1 0
    (fun _ _ acc _ => by simp)

/-- Bitwise indexing `w.getD idxU.length false` via `dropUnaryW`. -/
def getBitUnaryW (w idxU : Word) : Bool :=
  (dropUnaryW idxU w).headD false

/-- `getBitUnaryW w (unaryWord i) = w.getD i false`. -/
@[simp] theorem getBitUnaryW_eq (w : Word) (i : Nat) :
    getBitUnaryW w (unaryWord i) = w.getD i false := by
  unfold getBitUnaryW
  rw [dropUnaryW_eq_drop, unaryWord_length]
  by_cases h : i < w.length
  · rw [List.drop_eq_getElem_cons h, List.headD_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some]
  · rw [List.drop_eq_nil_iff.mpr (by omega), List.headD_nil, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]

/-- `getBitUnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_getBitUnaryW {wFn idxFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => [getBitUnaryW (wFn u) (idxFn u)]) :=
  core_headD_false (core_dropUnaryW hidx hw)

/-- Every element of `decodeWordList v` has length at most `v.length`. -/
theorem mem_decodeWordList_length_le (v q : Word) (hq : q ∈ decodeWordList v) :
    q.length ≤ v.length := by
  induction hv : v.length using Nat.strong_induction_on generalizing v with
  | h n ih =>
      rw [decodeWordList] at hq
      by_cases hpv : isPairWord v = true
      · simp only [hpv, ↓reduceIte] at hq
        rcases List.mem_cons.mp hq with rfl | hq2
        · rw [← hv]; exact fstWord_length_le v
        · have hlt := sndWord_lt_of_isPairWord hpv
          exact Nat.le_trans (ih (sndWord v).length (by omega) (sndWord v) hq2 rfl)
            (by rw [← hv]; exact sndWord_length_le v)
      · simp [hpv] at hq

private theorem repeat_tailWordListW_succ (n : Nat) (w : Word) :
    Nat.repeat tailWordListW (n + 1) w = Nat.repeat tailWordListW n (tailWordListW w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      change tailWordListW (Nat.repeat tailWordListW (n + 1) w) = _
      rw [ih w]; rfl

/-- Indexing `getElemUnaryW v idxU` agrees with `(decodeWordList v)[idxU.length]!` whenever
`idxU.length < (decodeWordList v).length`. -/
theorem getElemUnaryW_decodeWordList (v idxU : Word)
    (hj : idxU.length < (decodeWordList v).length) :
    getElemUnaryW v idxU = (decodeWordList v).getD idxU.length [] := by
  suffices ∀ (j : Nat) (u w : Word), w.length = j → j < (decodeWordList u).length →
      getElemUnaryW u w = (decodeWordList u).getD j [] from
    this idxU.length v idxU rfl hj
  intro j
  induction j with
  | zero =>
      intro u w hw hlt
      rw [decodeWordList] at hlt ⊢
      by_cases hp : isPairWord u = true
      · simp only [hp, ↓reduceDIte, getElemUnaryW, hw, Nat.repeat, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      · simp [hp] at hlt
  | succ j ih =>
      intro u w hw hlt
      rw [decodeWordList] at hlt ⊢
      by_cases hp : isPairWord u = true
      · simp only [hp, ↓reduceDIte] at hlt ⊢
        have hlt' : j < (decodeWordList (sndWord u)).length := by
          simp only [List.length_cons] at hlt; omega
        have htail : getElemUnaryW u w = getElemUnaryW (sndWord u) (unaryWord j) := by
          unfold getElemUnaryW
          rw [hw, unaryWord_length, repeat_tailWordListW_succ]
          simp [tailWordListW, hp]
        rw [htail, ih (sndWord u) (unaryWord j) (unaryWord_length j) hlt']
        rfl
      · simp [hp] at hlt

/-- Any language `L` decided by a `CorePolyTimeFn` verifier `ver x w` with polynomial witness-length
bound `w.length ≤ cw * (x.length + 1) ^ kw` lies in `InNP L`. -/
theorem core_polyVerifier_implies_inNP {L : Word → Bool} (ver : Word → Word → Bool) (cw kw : Nat)
    (hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]))
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ ver x w = true) :
    InNP L := by
  let padLen (x : Word) : Nat := 2 * cw * (x.length + 1) ^ kw + 1
  let padFn (x : Word) : Word := pairWord x (unaryWord (padLen x))
  let padL (u : Word) : Bool :=
    isPairWord u && (sndWord u == unaryWord (padLen (fstWord u))) && L (fstWord u)
  let verPad (u z : Word) : Bool :=
    isPairWord u &&
      (sndWord u == unaryWord (padLen (fstWord u))) &&
      isPairWord z &&
      unaryLeW (fstWord z) (unaryWord (cw * ((fstWord u).length + 1) ^ kw)) &&
      ver (fstWord u) (fstWord z)
  have hpadFn_poly : CorePolyTimeFn padFn := by
    have h1 : CorePolyTimeFn (fun x => unaryWord (2 * cw * (x.length + 1) ^ kw)) :=
      core_polyUnary (2 * cw) kw core_id
    have h2 : CorePolyTimeFn (fun x => true :: unaryWord (2 * cw * (x.length + 1) ^ kw)) :=
      core_consBit_of h1 true
    exact (core_pair core_id h2).of_eq fun x => by
      dsimp only [padFn, padLen, unaryWord]
      rw [List.replicate_succ]
  have hpadLen_fst : CorePolyTimeFn (fun p => unaryWord (padLen (fstWord (fstWord p)))) := by
    have h1 := core_polyUnary (2 * cw) kw (core_fst_of core_fst)
    exact (core_consBit_of h1 true).of_eq fun p => by
      dsimp only [padLen, unaryWord]
      rw [List.replicate_succ]
  have hverPad_poly : CorePolyTimeFn (fun p => [verPad (fstWord p) (sndWord p)]) := by
    have h1 := core_isPairWord core_fst
    have h2 := core_eq (core_snd_of core_fst) hpadLen_fst
    have h3 := core_isPairWord core_snd
    have h4 := core_unaryLeW (core_fst_of core_snd) (core_polyUnary cw kw (core_fst_of core_fst))
    have h5 : CorePolyTimeFn (fun p => [ver (fstWord (fstWord p)) (fstWord (sndWord p))]) :=
      (core_comp hver (core_pair (core_fst_of core_fst) (core_fst_of core_snd))).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact (core_andBool (core_andBool (core_andBool (core_andBool h1 h2) h3) h4) h5).of_eq fun p => by
      dsimp only [verPad]
  have hpadL_np : InNP padL := by
    refine core_verifier_implies_inNP verPad hverPad_poly fun u => ?_
    dsimp only [padL, verPad]
    constructor
    · intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hp, hsnd⟩, hL⟩
      obtain ⟨w, hw_le, hw_ver⟩ := (hspec (fstWord u)).mp hL
      have hsnd_len : (sndWord u).length = padLen (fstWord u) := by
        rw [hsnd, unaryWord_length]
      have hu_ge : padLen (fstWord u) ≤ u.length := by
        rw [← hsnd_len]; exact sndWord_length_le u
      have h2w : 2 * w.length ≤ u.length := by
        have hpad : 2 * cw * ((fstWord u).length + 1) ^ kw + 1 ≤ u.length := hu_ge
        have : 2 * w.length ≤ 2 * (cw * ((fstWord u).length + 1) ^ kw) := Nat.mul_le_mul_left 2 hw_le
        rw [Nat.mul_assoc] at hpad
        omega
      let z := pairWord w (List.replicate (u.length - 2 * w.length) false)
      refine ⟨z, ?_, ?_⟩
      · simp only [z, pairWord_length, List.length_replicate]; omega
      · simp only [z, Bool.and_eq_true, beq_iff_eq, isPairWord_pairWord, fstWord_pairWord,
          unaryLeW_eq_decide, unaryWord_length, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hp, hsnd⟩, trivial⟩, hw_le⟩, hw_ver⟩
    · rintro ⟨z, _, hz⟩
      simp only [Bool.and_eq_true, beq_iff_eq, unaryLeW_eq_decide, unaryWord_length,
        decide_eq_true_eq] at hz ⊢
      rcases hz with ⟨⟨⟨⟨hp, hsnd⟩, _⟩, hw_le⟩, hw_ver⟩
      exact ⟨⟨hp, hsnd⟩, (hspec (fstWord u)).mpr ⟨fstWord z, hw_le, hw_ver⟩⟩
  refine inBM_NP_of_corePolyTimeReduces padFn hpadFn_poly (fun x => ?_) hpadL_np
  simp [padL, padFn, isPairWord_pairWord]

/-- Every `A ∈ InNP` has a concrete `CorePolyTimeFn` verifier `verA` with polynomial witness-length
completeness AND unconditional soundness across all witness words `w`. -/
theorem inNP_has_core_verifier {A : Word → Bool} (hA : InNP A) :
    ∃ (verA : Word → Word → Bool) (cw kw : Nat),
      CorePolyTimeFn (fun p => [verA (fstWord p) (sndWord p)]) ∧
      (∀ q : Word, A q = true → ∃ w : Word, w.length ≤ cw * (q.length + 1) ^ kw ∧ verA q w = true) ∧
      (∀ q w : Word, verA q w = true → A q = true) := by
  obtain ⟨fA, hfA, hfA_corr⟩ := inBM_NP_cookLevin_reduction hA
  rcases hfA with ⟨wf⟩
  have hfA' : CorePolyTimeFn fA := ⟨wf⟩
  let verA (q w : Word) : Bool := (evalFormulaWord (fA q) w).headD false
  refine ⟨verA, wf.coeff, wf.deg, ?_, fun q hAq => ?_, fun q w hw => ?_⟩
  · exact core_headD_false (core_evalFormulaWord (core_comp hfA' core_fst) core_snd)
  · have hsat : SATCertificate.satWord (fA q) = true := by rw [← hfA_corr q]; exact hAq
    unfold SATCertificate.satWord at hsat
    cases hdec : SATCertificate.decodeFormula (fA q) with
    | none => simp [hdec] at hsat
    | some nf =>
        rcases nf with ⟨n, φ⟩
        simp only [hdec] at hsat
        have hfeq : fA q = SATCertificate.encodeFormula φ := SATCertificate.decodeFormula_sound hdec
        obtain ⟨α, hα⟩ := (PNP.FiniteSearch.sat_iff_satisfiable φ).mp hsat
        let w : Word := (List.finRange n).map α
        have hw_len : w.length = n := by simp [w]
        have hn_le_enc : n ≤ (SATCertificate.encodeFormula φ).length := by
          simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
          omega
        have hw_le : w.length ≤ wf.coeff * (q.length + 1) ^ wf.deg := by
          rw [hw_len]
          exact Nat.le_trans hn_le_enc (by rw [← hfeq]; exact wf.len_le q)
        refine ⟨w, hw_le, ?_⟩
        dsimp only [verA]
        rw [hfeq, evalFormulaWord_encodeFormula φ w α]
        · simp [hα]
        · intro i
          simp [w, List.getD_eq_getElem?_getD]
  · by_contra hfalse
    have hAqf : A q = false := Bool.eq_false_iff.mpr hfalse
    have hsatf : SATCertificate.satWord (fA q) = false := by rw [← hfA_corr q]; exact hAqf
    have hev := evalFormulaWord_of_satWord_false hsatf w
    dsimp only [verA] at hw
    rw [hev] at hw
    cases hw

/-! ## Section 2: Concrete Multi-Round Non-Adaptive (Parallel) Oracle Machines -/

/-- A concrete `r`-round non-adaptive (parallel) polynomial-time oracle machine (`P_{||r}^A`).
In each round `i : Fin r`, `roundQueryGen i` receives `pairWord x (encodeWordList prevAnswers)`
and emits `encodeWordList qs_i`, receiving all answers `qs_i.map A` simultaneously. After `r`
rounds, `decideOut` receives `pairWord x (encodeWordList allAnswers)` and returns a Boolean. -/
structure MultiRoundParallelMachine (r : Nat) where
  -- Round-`i` query-batch generator taking `pairWord x (encodeWordList prevAnswers)`.
  roundQueryGen : Fin r → Word → Word
  -- Polynomial-time computability of every round's query-batch generator.
  roundQueryGen_poly : ∀ i : Fin r, CorePolyTimeFn (roundQueryGen i)
  -- Deterministic polynomial-time post-processor taking `pairWord x (encodeWordList allAnswers)`.
  decideOut : Word → Bool
  -- Polynomial-time computability of the post-processor.
  decideOut_poly : CorePolyTimeFn (fun p => [decideOut p])

/-- Execute the first `k ≤ r` parallel rounds of `M` with oracle `A` on input `x`, returning the
list of answer vectors `[a_0, ..., a_{k-1}]`. -/
def execHistory {r : Nat} (M : MultiRoundParallelMachine r) (A : Word → Bool) (x : Word) :
    (k : Nat) → k ≤ r → List Word
  | 0, _ => []
  | k + 1, hk =>
      let prev := execHistory M A x k (Nat.le_of_succ_le hk)
      let qs := decodeWordList (M.roundQueryGen ⟨k, hk⟩ (pairWord x (encodeWordList prev)))
      prev ++ [qs.map A]

/-- Query batch emitted in round `i : Fin r` during execution of `M` with oracle `A` on input `x`. -/
def execRoundQueries {r : Nat} (M : MultiRoundParallelMachine r) (A : Word → Bool) (x : Word)
    (i : Fin r) : List Word :=
  decodeWordList (M.roundQueryGen i
    (pairWord x (encodeWordList (execHistory M A x i.val (Nat.le_of_lt i.isLt)))))

/-- Final Boolean output of `M : MultiRoundParallelMachine r` with oracle `A` on input `x`. -/
def MultiRoundParallelMachine.eval {r : Nat} (M : MultiRoundParallelMachine r)
    (A : Word → Bool) (x : Word) : Bool :=
  M.decideOut (pairWord x (encodeWordList (execHistory M A x r (Nat.le_refl r))))

/-- The length of `execHistory M A x k hk` is `k`. -/
theorem execHistory_length {r : Nat} (M : MultiRoundParallelMachine r) (A : Word → Bool)
    (x : Word) : ∀ (k : Nat) (hk : k ≤ r), (execHistory M A x k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      simp [execHistory, execHistory_length M A x k (Nat.le_of_succ_le hk)]

/-- Uniform polynomial envelope on the encoded answer history `encodeWordList (execHistory M A x k hk)`
across all oracles `A : Word → Bool` and inputs `x : Word`. -/
theorem execHistory_poly_bound {r : Nat} (M : MultiRoundParallelMachine r) :
    ∀ (k : Nat) (hk : k ≤ r), ∃ C D : Nat,
      ∀ (A : Word → Bool) (x : Word),
        (encodeWordList (execHistory M A x k hk)).length ≤ C * (x.length + 1) ^ D
  | 0, _ => ⟨1, 0, fun _ _ => by simp [execHistory, encodeWordList]⟩
  | k + 1, hk => by
      obtain ⟨C₀, D₀, hprev⟩ := execHistory_poly_bound M k (Nat.le_of_succ_le hk)
      rcases M.roundQueryGen_poly ⟨k, hk⟩ with ⟨wg⟩
      have hlen_app : ∀ (ws : List Word) (w : Word),
          (encodeWordList (ws ++ [w])).length = (encodeWordList ws).length + 2 * w.length + 1 := by
        intro ws w
        induction ws with
        | nil => simp [encodeWordList, pairWord_length]
        | cons u us ih =>
            simp only [List.cons_append, encodeWordList, pairWord_length, ih]
            omega
      let C_in := 2 + C₀ + 2
      let D_in := max 1 D₀
      let C₁ := C₀ + 2 * wg.coeff * C_in ^ wg.deg + 1
      let D₁ := max D₀ (D_in * wg.deg)
      refine ⟨C₁, D₁, fun A x => ?_⟩
      have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
      have hprev_x := hprev A x
      have h1_Din : 1 ≤ (x.length + 1) ^ D_in := Nat.pow_pos hn
      have hx_Din : x.length + 1 ≤ (x.length + 1) ^ D_in := by
        simpa using Nat.pow_le_pow_right hn (le_max_left 1 D₀)
      have hD0_Din : (x.length + 1) ^ D₀ ≤ (x.length + 1) ^ D_in :=
        Nat.pow_le_pow_right hn (le_max_right 1 D₀)
      let prev := execHistory M A x k (Nat.le_of_succ_le hk)
      let inp := pairWord x (encodeWordList prev)
      have hinp_le : inp.length + 1 ≤ C_in * (x.length + 1) ^ D_in := by
        have hp : inp.length = 2 * x.length + (encodeWordList prev).length + 1 := pairWord_length _ _
        have hprev_Din : (encodeWordList prev).length ≤ C₀ * (x.length + 1) ^ D_in :=
          Nat.le_trans hprev_x (Nat.mul_le_mul_left _ hD0_Din)
        dsimp only [C_in]
        rw [Nat.add_mul, Nat.add_mul]
        omega
      let qs := decodeWordList (M.roundQueryGen ⟨k, hk⟩ inp)
      have hqs_le : qs.length ≤ wg.coeff * (inp.length + 1) ^ wg.deg :=
        Nat.le_trans (length_decodeWordList_le _) (wg.len_le inp)
      have hpow_le : (inp.length + 1) ^ wg.deg ≤ C_in ^ wg.deg * (x.length + 1) ^ (D_in * wg.deg) := by
        calc (inp.length + 1) ^ wg.deg
            ≤ (C_in * (x.length + 1) ^ D_in) ^ wg.deg := Nat.pow_le_pow_left hinp_le _
          _ = C_in ^ wg.deg * ((x.length + 1) ^ D_in) ^ wg.deg := Nat.mul_pow _ _ _
          _ = C_in ^ wg.deg * (x.length + 1) ^ (D_in * wg.deg) := by rw [← Nat.pow_mul]
      have hqs_poly : qs.length ≤ wg.coeff * C_in ^ wg.deg * (x.length + 1) ^ D₁ := by
        have hpow_D1 : (x.length + 1) ^ (D_in * wg.deg) ≤ (x.length + 1) ^ D₁ :=
          Nat.pow_le_pow_right hn (le_max_right _ _)
        calc qs.length
            ≤ wg.coeff * (inp.length + 1) ^ wg.deg := hqs_le
          _ ≤ wg.coeff * (C_in ^ wg.deg * (x.length + 1) ^ (D_in * wg.deg)) :=
              Nat.mul_le_mul_left _ hpow_le
          _ = wg.coeff * C_in ^ wg.deg * (x.length + 1) ^ (D_in * wg.deg) := by ring
          _ ≤ wg.coeff * C_in ^ wg.deg * (x.length + 1) ^ D₁ := Nat.mul_le_mul_left _ hpow_D1
      have hprev_D1 : (encodeWordList prev).length ≤ C₀ * (x.length + 1) ^ D₁ :=
        Nat.le_trans hprev_x (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have h1_D1 : 1 ≤ (x.length + 1) ^ D₁ := Nat.pow_pos hn
      change (encodeWordList (prev ++ [qs.map A])).length ≤ C₁ * (x.length + 1) ^ D₁
      rw [hlen_app, List.length_map]
      dsimp only [C₁]
      have hmul : 2 * qs.length ≤ (2 * wg.coeff * C_in ^ wg.deg) * (x.length + 1) ^ D₁ := by
        calc 2 * qs.length
            ≤ 2 * (wg.coeff * C_in ^ wg.deg * (x.length + 1) ^ D₁) := Nat.mul_le_mul_left 2 hqs_poly
          _ = (2 * wg.coeff * C_in ^ wg.deg) * (x.length + 1) ^ D₁ := by ring
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- Explicit polynomial upper bound on both the number of queries emitted in round `i` and the
bit-length of every individual query in `execRoundQueries M A x i`. -/
theorem execRoundQueries_poly_bound {r : Nat} (M : MultiRoundParallelMachine r) (i : Fin r) :
    ∃ C D : Nat, ∀ (A : Word → Bool) (x : Word),
      (execRoundQueries M A x i).length ≤ C * (x.length + 1) ^ D ∧
      ∀ q ∈ execRoundQueries M A x i, q.length ≤ C * (x.length + 1) ^ D := by
  obtain ⟨C₀, D₀, hprev⟩ := execHistory_poly_bound M i.val (Nat.le_of_lt i.isLt)
  rcases M.roundQueryGen_poly i with ⟨wg⟩
  let C_in := 2 + C₀ + 2
  let D_in := max 1 D₀
  let C := wg.coeff * C_in ^ wg.deg
  let D := D_in * wg.deg
  refine ⟨C, D, fun A x => ?_⟩
  have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hx_Din : x.length + 1 ≤ (x.length + 1) ^ D_in := by
    simpa using Nat.pow_le_pow_right hn (le_max_left 1 D₀)
  have hD0_Din : (x.length + 1) ^ D₀ ≤ (x.length + 1) ^ D_in :=
    Nat.pow_le_pow_right hn (le_max_right 1 D₀)
  have h1_Din : 1 ≤ (x.length + 1) ^ D_in := Nat.pow_pos hn
  let inp := pairWord x (encodeWordList (execHistory M A x i.val (Nat.le_of_lt i.isLt)))
  have hinp_le : inp.length + 1 ≤ C_in * (x.length + 1) ^ D_in := by
    have hp : inp.length =
        2 * x.length + (encodeWordList (execHistory M A x i.val (Nat.le_of_lt i.isLt))).length + 1 :=
      pairWord_length _ _
    have hprev_Din : (encodeWordList (execHistory M A x i.val (Nat.le_of_lt i.isLt))).length ≤
        C₀ * (x.length + 1) ^ D_in :=
      Nat.le_trans (hprev A x) (Nat.mul_le_mul_left _ hD0_Din)
    dsimp only [C_in]; rw [Nat.add_mul, Nat.add_mul]; omega
  have hraw : (M.roundQueryGen i inp).length ≤ C * (x.length + 1) ^ D := by
    calc (M.roundQueryGen i inp).length
        ≤ wg.coeff * (inp.length + 1) ^ wg.deg := wg.len_le inp
      _ ≤ wg.coeff * (C_in * (x.length + 1) ^ D_in) ^ wg.deg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinp_le _)
      _ = wg.coeff * (C_in ^ wg.deg * ((x.length + 1) ^ D_in) ^ wg.deg) := by rw [Nat.mul_pow]
      _ = C * (x.length + 1) ^ D := by dsimp only [C, D]; rw [← Nat.pow_mul]; ring
  exact ⟨Nat.le_trans (length_decodeWordList_le _) hraw,
    fun q hq => Nat.le_trans (mem_decodeWordList_length_le _ q hq) hraw⟩

/-- `InMultiRoundParallel r A L` (`P_{||r}^A`): `L` is decided by an `r`-round parallel
polynomial-time oracle machine with oracle `A`. -/
def InMultiRoundParallel (r : Nat) (A L : Word → Bool) : Prop :=
  ∃ M : MultiRoundParallelMachine r, ∀ x : Word, M.eval A x = L x

/-- `InMultiRoundParallelNP r L` (`P_{||r}^{NP}`): `L` is decided by an `r`-round parallel
polynomial-time oracle machine with some `NP` oracle `A ∈ InNP`. -/
def InMultiRoundParallelNP (r : Nat) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, InNP A ∧ InMultiRoundParallel r A L

/-- `P_{||r}^A` is monotone under polynomial-time many-one reductions `A ≤^p_m B` on the oracle. -/
theorem inMultiRoundParallel_of_manyOne_oracle {r : Nat} {A B L : Word → Bool}
    (hred : ManyOneReduces A B) (hL : InMultiRoundParallel r A L) :
    InMultiRoundParallel r B L := by
  rcases hred with ⟨⟨f, hf, hcorr⟩⟩
  rcases hL with ⟨M, hM⟩
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  let M' : MultiRoundParallelMachine r :=
    { roundQueryGen := fun i p => mapWordListW (fun q _ => f q) (M.roundQueryGen i p) []
      roundQueryGen_poly := fun i => by
        rcases M.roundQueryGen_poly i with ⟨wg⟩
        refine core_mapWordListW ⟨wg⟩ (core_const [])
          (core_comp hf' core_fst)
          (wf.coeff * (wg.coeff + 1) ^ wf.deg) (wg.deg * wf.deg)
          (fun u w hw => ?_)
        have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
        have h1 : 1 ≤ (u.length + 1) ^ wg.deg := Nat.pow_pos hn
        have hw1 : w.length + 1 ≤ (wg.coeff + 1) * (u.length + 1) ^ wg.deg := by
          have := wg.len_le u; rw [Nat.add_mul, Nat.one_mul]; omega
        calc (f w).length
            ≤ wf.coeff * (w.length + 1) ^ wf.deg := wf.len_le w
          _ ≤ wf.coeff * ((wg.coeff + 1) * (u.length + 1) ^ wg.deg) ^ wf.deg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw1 _)
          _ = wf.coeff * ((wg.coeff + 1) ^ wf.deg * ((u.length + 1) ^ wg.deg) ^ wf.deg) := by
              rw [Nat.mul_pow]
          _ = (wf.coeff * (wg.coeff + 1) ^ wf.deg) * (u.length + 1) ^ (wg.deg * wf.deg) := by
              rw [← Nat.pow_mul]; ring
      decideOut := M.decideOut
      decideOut_poly := M.decideOut_poly }
  refine ⟨M', fun x => ?_⟩
  have hhist : ∀ (k : Nat) (hk : k ≤ r), execHistory M' B x k hk = execHistory M A x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [execHistory, ih (Nat.le_of_succ_le hk)]
        congr 1
        dsimp only [M']
        have hdec : decodeWordList (mapWordListW (fun q _ => f q)
            (M.roundQueryGen ⟨k, hk⟩
              (pairWord x (encodeWordList (execHistory M A x k (Nat.le_of_succ_le hk))))) []) =
            (decodeWordList (M.roundQueryGen ⟨k, hk⟩
              (pairWord x (encodeWordList (execHistory M A x k (Nat.le_of_succ_le hk)))))).map f := by
          unfold mapWordListW
          have hfold : ∀ (ws acc : List Word),
              ws.foldl (fun a w => pairWord (f w) a) (encodeWordList acc) =
                encodeWordList ((ws.map f).reverse ++ acc) := by
            intro ws
            induction ws with
            | nil => intro acc; rfl
            | cons w ws ihw =>
                intro acc
                simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
                  List.singleton_append]
                exact ihw (f w :: acc)
          have h := hfold (decodeWordList (M.roundQueryGen ⟨k, hk⟩
            (pairWord x (encodeWordList (execHistory M A x k (Nat.le_of_succ_le hk)))))) []
          simp only [encodeWordList, List.append_nil] at h
          rw [h, revWordListW_encodeWordList, List.reverse_reverse, decodeWordList_encodeWordList]
        rw [hdec, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        exact (hcorr q).symm
  unfold MultiRoundParallelMachine.eval
  rw [hhist r (Nat.le_refl r)]
  exact hM x

/-- **Buss–Hay `SAT` Oracle Normalization:** `P_{||r}^{NP}` coincides exactly with `P_{||r}^{SAT}`
(`InMultiRoundParallelNP r L ↔ InMultiRoundParallel r SATCertificate.satWord L`). -/
theorem inMultiRoundParallelNP_iff_satWord (r : Nat) (L : Word → Bool) :
    InMultiRoundParallelNP r L ↔ InMultiRoundParallel r SATCertificate.satWord L := by
  constructor
  · rintro ⟨A, hA, hL⟩
    obtain ⟨f, hf, hcorr⟩ := inBM_NP_cookLevin_reduction hA
    exact inMultiRoundParallel_of_manyOne_oracle ⟨⟨f, hf, hcorr⟩⟩ hL
  · intro hL
    exact ⟨SATCertificate.satWord, PNP.UniversalMachineNKt.inBM_NP_satWord, hL⟩

/-! ## Section 3: Count-Threshold Oracle `CensusSAT A` and Concrete `CensusSAT A ∈ NP` -/

/-- Exact number of YES-queries in a batch `qs` with respect to oracle `A`. -/
def countYes (A : Word → Bool) (qs : List Word) : Nat :=
  (qs.filter A).length

/-- `countYes A qs` equals the number of `true` bits in `qs.map A`. -/
theorem countYes_eq_countTrueBits (A : Word → Bool) (qs : List Word) :
    countYes A qs = countTrueBits (qs.map A) := by
  unfold countYes countTrueBits
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      cases hq : A q <;> simp [hq, ih]

/-- `countYes A qs ≤ qs.length`. -/
theorem countYes_le_length (A : Word → Bool) (qs : List Word) : countYes A qs ≤ qs.length :=
  List.length_filter_le A qs

/-- Count-threshold oracle `CensusSAT A`: given `u = pairWord (encodeWordList qs) (unaryWord t)`,
accepts iff `isPairWord u = true` and at least `(sndWord u).length` queries in
`decodeWordList (fstWord u)` belong to `A`. -/
def CensusSAT (A : Word → Bool) (u : Word) : Bool :=
  isPairWord u && decide ((sndWord u).length ≤ countYes A (decodeWordList (fstWord u)))

/-- On a canonical query `pairWord (encodeWordList qs) (unaryWord t)`, `CensusSAT A` decides
`t ≤ countYes A qs`. -/
@[simp] theorem censusSAT_pairWord (A : Word → Bool) (qs : List Word) (t : Nat) :
    CensusSAT A (pairWord (encodeWordList qs) (unaryWord t)) = decide (t ≤ countYes A qs) := by
  simp [CensusSAT, isPairWord_pairWord, decodeWordList_encodeWordList, unaryWord_length]

/-- Single fold step checking one `(idxU, wit)` pair in a strictly increasing witness list:
state is `pairWord okBit nextMinU`. -/
def witnessBatchStepW (verA : Word → Word → Bool) (qsW mU : Word) (e st : Word) : Word :=
  let ok := (fstWord st).headD false
  let nextMin := sndWord st
  let idxU := fstWord e
  let wit := sndWord e
  let valid := ok && isPairWord e && unaryLeW nextMin idxU &&
    unaryLeW (true :: idxU) mU && verA (getElemUnaryW qsW idxU) wit
  pairWord [valid] (if valid then true :: idxU else nextMin)

/-- Concrete `CorePolyTimeFn`-verifiable multi-witness batch checker: verifies that `witListW`
decodes to exactly `tU.length` pairs `(idxU, wit)` with strictly increasing indices
`0 ≤ idx_0 < ... < idx_{t-1} < |decodeWordList qsW|` and valid `verA`-witnesses. -/
def verifyWitnessBatchW (verA : Word → Word → Bool) (qsW tU witListW : Word) : Bool :=
  let mU := countWordListW qsW
  let lenOk := unaryLeW (countWordListW witListW) tU && unaryLeW tU (countWordListW witListW)
  let st := (decodeWordList witListW).foldl
    (fun acc e => witnessBatchStepW verA qsW mU e acc)
    (pairWord [lenOk] [])
  (fstWord st).headD false

/-- Extract the encoded unary index list `[idxU_0, ..., idxU_{t-1}]` from a witness-pair list. -/
def extractWitIdxsW (witListW : Word) : Word :=
  mapWordListW (fun e _ => unaryWord (fstWord e).length) witListW []

/-- `extractWitIdxsW` on a list of `(unaryWord i, w)` pairs returns `encodeWordList (idxs.map unaryWord)`. -/
@[simp] theorem extractWitIdxsW_encode (pairs : List (Nat × Word)) :
    extractWitIdxsW (encodeWordList (pairs.map fun p => pairWord (unaryWord p.1) p.2)) =
      encodeWordList ((pairs.map Prod.fst).map unaryWord) := by
  unfold extractWitIdxsW
  rw [mapWordListW_encodeWordList, List.map_map, List.map_map]
  apply congrArg encodeWordList
  apply List.map_congr_left
  intro p _
  simp [unaryWord_length]

/-- `extractWitIdxsW` on any `witListW` returns
`encodeWordList ((decodeWordList witListW).map (fun e => unaryWord (fstWord e).length))`. -/
theorem extractWitIdxsW_eq (witListW : Word) :
    extractWitIdxsW witListW =
      encodeWordList (((decodeWordList witListW).map fun e => (fstWord e).length).map unaryWord) := by
  unfold extractWitIdxsW mapWordListW
  have hfold : ∀ (ws acc : List Word),
      ws.foldl (fun a e => pairWord (unaryWord (fstWord e).length) a) (encodeWordList acc) =
        encodeWordList ((ws.map (fun e => unaryWord (fstWord e).length)).reverse ++ acc) := by
    intro ws
    induction ws with
    | nil => intro acc; rfl
    | cons w ws ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        exact ih (unaryWord (fstWord w).length :: acc)
  have h := hfold (decodeWordList witListW) []
  simp only [encodeWordList, List.append_nil] at h
  rw [h, revWordListW_encodeWordList, List.reverse_reverse, List.map_map]
  rfl

/-- `extractWitIdxsW` is computable in `CorePolyTimeFn`. -/
theorem core_extractWitIdxsW {witFn : Word → Word} (hw : CorePolyTimeFn witFn) :
    CorePolyTimeFn (fun u => extractWitIdxsW (witFn u)) := by
  rcases hw with ⟨ww⟩
  exact core_mapWordListW ⟨ww⟩ (core_const []) (core_unaryLen (core_fst_of core_fst))
    ww.coeff ww.deg
    (fun u w hw_le => by
      rw [unaryWord_length]
      exact Nat.le_trans (fstWord_length_le w) (Nat.le_trans hw_le (ww.len_le u)))

private theorem core_witnessBatchStepW {verA : Word → Word → Bool}
    (hverA : CorePolyTimeFn (fun p => [verA (fstWord p) (sndWord p)]))
    {qsFn : Word → Word} (hqs : CorePolyTimeFn qsFn) :
    CorePolyTimeFn (fun p =>
      witnessBatchStepW verA (qsFn (sndWord (sndWord p))) (countWordListW (qsFn (sndWord (sndWord p))))
        (fstWord p) (fstWord (sndWord p))) := by
  have he := core_fst
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hok := core_headD_false (core_fst_of hst)
  have hnextMin := core_snd_of hst
  have hidxU := core_fst_of he
  have hwitE := core_snd_of he
  have hqs_u := core_comp hqs hu
  have hm_u := core_countWordListW hqs_u
  have hqElem := core_getElemUnaryW hqs_u hidxU
  have hver_e : CorePolyTimeFn (fun p =>
      [verA (getElemUnaryW (qsFn (sndWord (sndWord p))) (fstWord (fstWord p)))
        (sndWord (fstWord p))]) :=
    (core_comp hverA (core_pair hqElem hwitE)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hvalid := core_andBool
    (core_andBool
      (core_andBool
        (core_andBool hok (core_isPairWord he))
        (core_unaryLeW hnextMin hidxU))
      (core_unaryLeW (core_consBit_of hidxU true) hm_u))
    hver_e
  exact (core_pair hvalid (core_iteBool hvalid (core_consBit_of hidxU true) hnextMin)).of_eq fun _ => rfl

/-- `verifyWitnessBatchW` is computable in `CorePolyTimeFn`. -/
theorem core_verifyWitnessBatchW {verA : Word → Word → Bool}
    (hverA : CorePolyTimeFn (fun p => [verA (fstWord p) (sndWord p)]))
    {qsFn tFn witFn : Word → Word}
    (hqs : CorePolyTimeFn qsFn) (ht : CorePolyTimeFn tFn) (hwit : CorePolyTimeFn witFn) :
    CorePolyTimeFn (fun u => [verifyWitnessBatchW verA (qsFn u) (tFn u) (witFn u)]) := by
  rcases hqs with ⟨wqs⟩
  have hqs' : CorePolyTimeFn qsFn := ⟨wqs⟩
  have hcntWit := core_countWordListW hwit
  have hlenOk : CorePolyTimeFn (fun u =>
      [unaryLeW (countWordListW (witFn u)) (tFn u) && unaryLeW (tFn u) (countWordListW (witFn u))]) :=
    core_andBool (core_unaryLeW hcntWit ht) (core_unaryLeW ht hcntWit)
  have hinit : CorePolyTimeFn (fun u =>
      pairWord [unaryLeW (countWordListW (witFn u)) (tFn u) &&
        unaryLeW (tFn u) (countWordListW (witFn u))] []) :=
    core_pair hlenOk (core_const [])
  have hstep := core_witnessBatchStepW hverA hqs'
  have hfold := @core_foldWordList witFn
    (fun u => pairWord [unaryLeW (countWordListW (witFn u)) (tFn u) &&
      unaryLeW (tFn u) (countWordListW (witFn u))] [])
    (fun e acc u => witnessBatchStepW verA (qsFn u) (countWordListW (qsFn u)) e acc)
    hwit hinit hstep
    (fun u _ acc => (fstWord acc).length ≤ 1 ∧ (sndWord acc).length ≤ (qsFn u).length ∧ isPairWord acc = true)
    (wqs.coeff + 4) wqs.deg
    (fun _ => ⟨by simp, by simp, isPairWord_pairWord _ _⟩)
    (fun u rem acc _ _ ⟨hfst, hsnd, hpair⟩ => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wqs.deg := Nat.pow_pos hn
      have hqs_bd := wqs.len_le u
      have hacc_len : acc.length ≤ (wqs.coeff + 4) * (u.length + 1) ^ wqs.deg := by
        have heq := isPairWord_elim hpair
        have hpl : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
          conv_lhs => rw [heq, pairWord_length]
        rw [Nat.add_mul]; omega
      refine ⟨hacc_len, ?_⟩
      refine ⟨by simp [witnessBatchStepW], ?_, isPairWord_pairWord _ _⟩
      dsimp only [witnessBatchStepW]
      rw [sndWord_pairWord]
      split_ifs with hv
      · simp only [Bool.and_eq_true, unaryLeW_eq_decide, decide_eq_true_eq, List.length_cons] at hv
        have hm_le : (countWordListW (qsFn u)).length ≤ (qsFn u).length := by
          rw [countWordListW_eq, unaryWord_length]; exact length_decodeWordList_le _
        have hlt := hv.1.2
        simp only [List.length_cons]
        omega
      · exact hsnd)
    (fun u _ acc _ _ ⟨hfst, hsnd, hpair⟩ => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wqs.deg := Nat.pow_pos hn
      have hqs_bd := wqs.len_le u
      have heq := isPairWord_elim hpair
      have hpl : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
        conv_lhs => rw [heq, pairWord_length]
      rw [Nat.add_mul]; omega)
  exact core_headD_false (core_fst_of hfold)

private theorem foldl_witnessBatchStepW_false (verA : Word → Word → Bool) (qsW mU : Word) :
    ∀ (es : List Word) (nm : Word),
      (fstWord (es.foldl (fun acc e => witnessBatchStepW verA qsW mU e acc)
        (pairWord [false] nm))).headD false = false
  | [], _ => rfl
  | e :: es, nm => by
      rw [List.foldl_cons]
      have hst : witnessBatchStepW verA qsW mU e (pairWord [false] nm) = pairWord [false] nm := by
        simp [witnessBatchStepW]
      rw [hst]
      exact foldl_witnessBatchStepW_false verA qsW mU es nm

private theorem foldl_witnessBatchStepW_iff (verA : Word → Word → Bool) (qsW : Word) :
    ∀ (es : List Word) (nm : Word),
      (fstWord (es.foldl (fun acc e => witnessBatchStepW verA qsW (countWordListW qsW) e acc)
        (pairWord [true] nm))).headD false = true ↔
      (es.map (fun e => (fstWord e).length)).Pairwise (· < ·) ∧
      (∀ e ∈ es, isPairWord e = true ∧ nm.length ≤ (fstWord e).length ∧
        (fstWord e).length < (decodeWordList qsW).length ∧
        verA (getElemUnaryW qsW (fstWord e)) (sndWord e) = true)
  | [], nm => by simp
  | e :: es, nm => by
      rw [List.foldl_cons]
      set v := isPairWord e && decide (nm.length ≤ (fstWord e).length) &&
        decide ((fstWord e).length + 1 ≤ (decodeWordList qsW).length) &&
        verA (getElemUnaryW qsW (fstWord e)) (sndWord e)
      have hst : witnessBatchStepW verA qsW (countWordListW qsW) e (pairWord [true] nm) =
          pairWord [v] (if v = true then true :: fstWord e else nm) := by
        simp only [witnessBatchStepW, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
          Bool.true_and, unaryLeW_eq_decide, countWordListW_eq, unaryWord_length,
          List.length_cons, v]
      rw [hst]
      cases hv : v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, foldl_witnessBatchStepW_false, false_iff]
          rintro ⟨_, hall⟩
          have he := hall e (List.mem_cons_self ..)
          have hvt : v = true := by
            dsimp only [v]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨he.1, he.2.1⟩, by omega⟩, he.2.2.2⟩
          rw [hv] at hvt; cases hvt
      | true =>
          simp only [↓reduceIte, foldl_witnessBatchStepW_iff]
          have hv' : isPairWord e = true ∧ nm.length ≤ (fstWord e).length ∧
              (fstWord e).length < (decodeWordList qsW).length ∧
              verA (getElemUnaryW qsW (fstWord e)) (sndWord e) = true := by
            dsimp only [v] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            exact ⟨hv.1.1.1, hv.1.1.2, by omega, hv.2⟩
          simp only [List.map_cons, List.pairwise_cons, List.mem_map, List.mem_cons,
            forall_eq_or_imp, List.length_cons]
          constructor
          · rintro ⟨hpw, hall⟩
            refine ⟨⟨fun y ⟨e', he', hy⟩ => ?_, hpw⟩, hv', fun e' he' => ?_⟩
            · subst hy; have := (hall e' he').2.1; omega
            · have h' := hall e' he'
              exact ⟨h'.1, by omega, h'.2.2.1, h'.2.2.2⟩
          · rintro ⟨⟨hhead, hpw⟩, _, hall⟩
            refine ⟨hpw, fun e' he' => ?_⟩
            have h' := hall e' he'
            have hlt : (fstWord e).length < (fstWord e').length := hhead _ ⟨e', he', rfl⟩
            exact ⟨h'.1, by omega, h'.2.2.1, h'.2.2.2⟩

/-- Exact soundness and completeness characterization of `verifyWitnessBatchW`: it accepts iff
`witListW` decodes to `tU.length` pairs with strictly increasing indices `< |qs|` and valid
`verA`-witnesses. -/
theorem verifyWitnessBatchW_iff (verA : Word → Word → Bool) (qsW tU witListW : Word) :
    verifyWitnessBatchW verA qsW tU witListW = true ↔
      (decodeWordList witListW).length = tU.length ∧
      ((decodeWordList witListW).map fun e => (fstWord e).length).Pairwise (· < ·) ∧
      ∀ e ∈ decodeWordList witListW,
        isPairWord e = true ∧
        (fstWord e).length < (decodeWordList qsW).length ∧
        verA (getElemUnaryW qsW (fstWord e)) (sndWord e) = true := by
  unfold verifyWitnessBatchW
  simp only [unaryLeW_eq_decide, countWordListW_eq, unaryWord_length]
  by_cases hlen : (decodeWordList witListW).length = tU.length
  · have hok : (decide ((decodeWordList witListW).length ≤ tU.length) &&
        decide (tU.length ≤ (decodeWordList witListW).length)) = true := by
      simp [hlen]
    rw [hok]
    have h := foldl_witnessBatchStepW_iff verA qsW (decodeWordList witListW) []
    rw [countWordListW_eq] at h
    rw [h]
    simp [hlen]
  · have hok : (decide ((decodeWordList witListW).length ≤ tU.length) &&
        decide (tU.length ≤ (decodeWordList witListW).length)) = false := by
      by_cases h1 : (decodeWordList witListW).length ≤ tU.length
      · have h2 : ¬tU.length ≤ (decodeWordList witListW).length := by omega
        simp [h1, h2]
      · simp [h1]
    rw [hok, foldl_witnessBatchStepW_false]
    simp [hlen]

/-- Number of YES indices in `List.range qs.length` equals `countYes A qs`. -/
theorem filter_range_length_eq_countYes (A : Word → Bool) (qs : List Word) :
    ((List.range qs.length).filter fun i => A qs[i]!).length = countYes A qs := by
  unfold countYes
  have hmap : qs = (List.range qs.length).map fun i => qs[i]! := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp [getElem!_def, List.getElem?_eq_getElem hi]
  conv_rhs => rw [hmap, List.filter_map]
  simp [Function.comp_def]

/-- Strict-increasing index lists of valid `A`-indices in `qs` have length at most `countYes A qs`. -/
theorem pairwise_lt_valid_length_le_countYes (A : Word → Bool) (qs : List Word) (idxs : List Nat)
    (hpw : idxs.Pairwise (· < ·)) (hmem : ∀ i ∈ idxs, i < qs.length ∧ A qs[i]! = true) :
    idxs.length ≤ countYes A qs := by
  have hnodup : idxs.Nodup := hpw.imp fun h => Nat.ne_of_lt h
  let yesIdxs := (List.range qs.length).filter fun i => A qs[i]!
  have hyes_len : yesIdxs.length = countYes A qs := filter_range_length_eq_countYes A qs
  rw [← hyes_len]
  by_contra hlt
  have hgt : yesIdxs.length < idxs.length := Nat.lt_of_not_le hlt
  obtain ⟨i, hi_mem, hi_not⟩ := exists_not_mem_of_nodup_length_lt hnodup hgt
  obtain ⟨hi_lt, hi_A⟩ := hmem i hi_mem
  exact hi_not (List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, hi_A⟩)

/-- Every `qs` with `t ≤ countYes A qs` has a strictly increasing list of `t` indices `< qs.length`
all accepted by `A`. -/
theorem exists_pairwise_lt_valid_of_le_countYes (A : Word → Bool) (qs : List Word) (t : Nat)
    (ht : t ≤ countYes A qs) :
    ∃ idxs : List Nat, idxs.length = t ∧ idxs.Pairwise (· < ·) ∧
      ∀ i ∈ idxs, i < qs.length ∧ A qs[i]! = true := by
  let yesIdxs := (List.range qs.length).filter fun i => A qs[i]!
  have hyes_len : yesIdxs.length = countYes A qs := filter_range_length_eq_countYes A qs
  have hrange_pw : (List.range qs.length).Pairwise (· < ·) := List.pairwise_lt_range
  have hyes_pw : yesIdxs.Pairwise (· < ·) := hrange_pw.filter _
  refine ⟨yesIdxs.take t, by rw [List.length_take, Nat.min_eq_left (by omega)],
    hyes_pw.sublist (List.take_sublist t yesIdxs), fun i hi => ?_⟩
  have hi' := List.mem_of_mem_take hi
  rw [List.mem_filter, List.mem_range] at hi'
  exact hi'

/-- Helper bounding the encoded length of a witness batch of `t` pairs `(unaryWord i, w)`. -/
theorem encodeWordList_witnessBatch_length_le (pairs : List (Nat × Word)) (m W : Nat)
    (hidx : ∀ p ∈ pairs, p.1 ≤ m) (hwit : ∀ p ∈ pairs, p.2.length ≤ W) :
    (encodeWordList (pairs.map fun p => pairWord (unaryWord p.1) p.2)).length ≤
      pairs.length * (4 * m + 2 * W + 3) := by
  induction pairs with
  | nil => simp [encodeWordList]
  | cons p ps ih =>
      simp only [List.map_cons, encodeWordList, pairWord_length, unaryWord_length,
        List.length_cons]
      have hp1 := hidx p (List.mem_cons_self ..)
      have hp2 := hwit p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hidx q (List.mem_cons_of_mem _ hq))
        (fun q hq => hwit q (List.mem_cons_of_mem _ hq))
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Reusable witness-batch existence helper: given `verA` complete/sound for `A` with bound
`(cw, kw)`, any `qsW` and `t ≤ countYes A (decodeWordList qsW)` has a witness batch `W`
passing `verifyWitnessBatchW verA qsW (unaryWord t) W` with explicit polynomial length bound. -/
theorem exists_verifyWitnessBatchW_of_le_countYes {A : Word → Bool} {verA : Word → Word → Bool}
    {cw kw : Nat}
    (hcomp : ∀ q : Word, A q = true → ∃ w : Word, w.length ≤ cw * (q.length + 1) ^ kw ∧ verA q w = true)
    (qsW : Word) (t : Nat) (ht : t ≤ countYes A (decodeWordList qsW)) :
    ∃ W : Word,
      W.length ≤ t * (4 * qsW.length + 2 * (cw * (qsW.length + 1) ^ kw) + 3) ∧
      verifyWitnessBatchW verA qsW (unaryWord t) W = true := by
  set qs := decodeWordList qsW
  obtain ⟨idxs, hlen_idxs, hpw, hmem⟩ := exists_pairwise_lt_valid_of_le_countYes A qs t ht
  have hchoose : ∀ i : Nat, i < qs.length ∧ A qs[i]! = true →
      ∃ w : Word, w.length ≤ cw * (qsW.length + 1) ^ kw ∧ verA qs[i]! w = true := by
    intro i ⟨hi_lt, hi_A⟩
    obtain ⟨w, hw_le, hw_ver⟩ := hcomp qs[i]! hi_A
    have hq_mem : qs[i]! ∈ decodeWordList qsW := by
      rw [getElem!_pos qs i hi_lt]; exact List.getElem_mem hi_lt
    have hq_le : qs[i]!.length ≤ qsW.length := mem_decodeWordList_length_le qsW _ hq_mem
    have hpow : (qs[i]!.length + 1) ^ kw ≤ (qsW.length + 1) ^ kw :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hq_le 1) kw
    exact ⟨w, Nat.le_trans hw_le (Nat.mul_le_mul_left cw hpow), hw_ver⟩
  have hex_pairs : ∀ js : List Nat, (∀ i ∈ js, i < qs.length ∧ A qs[i]! = true) →
      ∃ ps : List (Nat × Word), ps.map Prod.fst = js ∧
        ∀ p ∈ ps, p.2.length ≤ cw * (qsW.length + 1) ^ kw ∧ verA qs[p.1]! p.2 = true := by
    intro js
    induction js with
    | nil => intro _; exact ⟨[], rfl, fun _ h => nomatch h⟩
    | cons j js ih =>
        intro hjs
        obtain ⟨w, hw_le, hw_ver⟩ := hchoose j (hjs j (List.mem_cons_self ..))
        obtain ⟨ps, hmap, hps⟩ := ih (fun i hi => hjs i (List.mem_cons_of_mem _ hi))
        refine ⟨(j, w) :: ps, by simp [hmap], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hw_le, hw_ver⟩
        · exact hps p hp'
  obtain ⟨ps, hps_fst, hps_ok⟩ := hex_pairs idxs hmem
  let W := encodeWordList (ps.map fun p => pairWord (unaryWord p.1) p.2)
  have hps_len : ps.length = t := by
    have := congrArg List.length hps_fst; simp only [List.length_map] at this; omega
  have hm_le : qs.length ≤ qsW.length := length_decodeWordList_le qsW
  have hW_le : W.length ≤ t * (4 * qsW.length + 2 * (cw * (qsW.length + 1) ^ kw) + 3) := by
    have h1 := encodeWordList_witnessBatch_length_le ps qsW.length (cw * (qsW.length + 1) ^ kw)
      (fun p hp => by
        have hi : p.1 ∈ idxs := hps_fst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        exact Nat.le_trans (Nat.le_of_lt (hmem p.1 hi).1) hm_le)
      (fun p hp => (hps_ok p hp).1)
    rwa [hps_len] at h1
  refine ⟨W, hW_le, (verifyWitnessBatchW_iff verA qsW (unaryWord t) W).mpr ?_⟩
  rw [decodeWordList_encodeWordList, unaryWord_length]
  refine ⟨by simp [hps_len], ?_, fun e he => ?_⟩
  · rw [List.map_map]
    simpa [Function.comp_def, unaryWord_length, hps_fst] using hpw
  · rcases List.mem_map.mp he with ⟨p, hp_mem, rfl⟩
    have hi : p.1 ∈ idxs := hps_fst ▸ List.mem_map.mpr ⟨p, hp_mem, rfl⟩
    have hi_lt : p.1 < qs.length := (hmem p.1 hi).1
    refine ⟨isPairWord_pairWord _ _, by simpa [unaryWord_length] using hi_lt, ?_⟩
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hget : getElemUnaryW qsW (unaryWord p.1) = qs[p.1]! := by
      have h1 := getElemUnaryW_decodeWordList qsW (unaryWord p.1) (by simpa [unaryWord_length] using hi_lt)
      rw [h1, unaryWord_length, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
        Option.getD_some, getElem!_pos qs p.1 hi_lt]
    rw [hget]
    exact (hps_ok p hp_mem).2

/-- Reusable witness-batch soundness helper: whenever `verifyWitnessBatchW verA qsW tU W = true`,
the extracted index list `idxs := (decodeWordList W).map (fun e => (fstWord e).length)` has length
`tU.length`, is strictly increasing, lies in `< |decodeWordList qsW|`, satisfies `A qs[i]! = true`
for every `i ∈ idxs`, and witnesses `tU.length ≤ countYes A (decodeWordList qsW)`. -/
theorem verifyWitnessBatchW_sound {A : Word → Bool} {verA : Word → Word → Bool}
    (hsound : ∀ q w : Word, verA q w = true → A q = true)
    (qsW tU W : Word) (hvb : verifyWitnessBatchW verA qsW tU W = true) :
    let idxs := (decodeWordList W).map fun e => (fstWord e).length
    idxs.length = tU.length ∧
    idxs.Pairwise (· < ·) ∧
    (∀ i ∈ idxs, i < (decodeWordList qsW).length ∧ A ((decodeWordList qsW).getD i []) = true) ∧
    tU.length ≤ countYes A (decodeWordList qsW) := by
  obtain ⟨hlen, hpw, hall⟩ := (verifyWitnessBatchW_iff verA qsW tU W).mp hvb
  let idxs := (decodeWordList W).map fun e => (fstWord e).length
  have hmem_getD : ∀ i ∈ idxs, i < (decodeWordList qsW).length ∧ A ((decodeWordList qsW).getD i []) = true := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨e, he_mem, rfl⟩
    obtain ⟨_, hi_lt, hver_e⟩ := hall e he_mem
    have hget := getElemUnaryW_decodeWordList qsW (fstWord e) hi_lt
    rw [hget] at hver_e
    exact ⟨hi_lt, hsound _ _ hver_e⟩
  set qs := decodeWordList qsW
  have hmem : ∀ i ∈ idxs, i < qs.length ∧ A qs[i]! = true := by
    intro i hi
    obtain ⟨hi_lt, hA⟩ := hmem_getD i hi
    refine ⟨hi_lt, ?_⟩
    rw [getElem!_pos qs i hi_lt]
    simpa [List.getD_eq_getElem?_getD, hi_lt] using hA
  have hidx_len : idxs.length = tU.length := by simp [idxs, hlen]
  exact ⟨hidx_len, hpw, hmem_getD, hidx_len ▸ pairwise_lt_valid_length_le_countYes A qs idxs hpw hmem⟩

/-- **Concrete `CensusSAT A ∈ NP` Theorem:** Whenever `A ∈ InNP`, the count-threshold oracle
`CensusSAT A` lies in `InNP` via an explicit strictly-increasing multi-witness verifier. -/
theorem censusSAT_inNP {A : Word → Bool} (hA : InNP A) : InNP (CensusSAT A) := by
  obtain ⟨verA, cw, kw, hverA, hcompA, hsoundA⟩ := inNP_has_core_verifier hA
  let verC (u witListW : Word) : Bool :=
    isPairWord u && verifyWitnessBatchW verA (fstWord u) (sndWord u) witListW
  have hverC : CorePolyTimeFn (fun p => [verC (fstWord p) (sndWord p)]) :=
    core_andBool (core_isPairWord core_fst)
      (core_verifyWitnessBatchW hverA (core_fst_of core_fst) (core_snd_of core_fst) core_snd)
  refine core_polyVerifier_implies_inNP verC (2 * cw + 7) (kw + 2) hverC fun u => ?_
  unfold CensusSAT verC
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hcnt⟩
    obtain ⟨W, hW_le, hW_ok⟩ :=
      exists_verifyWitnessBatchW_of_le_countYes hcompA (fstWord u) (sndWord u).length hcnt
    have hW_ok' : verifyWitnessBatchW verA (fstWord u) (sndWord u) W = true := by
      rw [verifyWitnessBatchW_iff] at hW_ok ⊢
      simpa [unaryWord_length] using hW_ok
    have hfst_le : (fstWord u).length ≤ u.length := fstWord_length_le u
    have hsnd_le : (sndWord u).length ≤ u.length := sndWord_length_le u
    have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hpow_le : ((fstWord u).length + 1) ^ kw ≤ (u.length + 1) ^ kw :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hfst_le 1) kw
    have hkw_le : (u.length + 1) ^ kw ≤ (u.length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right hn1 (Nat.le_succ kw)
    have hpow2 : u.length + 1 ≤ (u.length + 1) ^ (kw + 1) := by
      simpa using Nat.pow_le_pow_right hn1 (Nat.le_add_left 1 kw)
    have hinner : 4 * (fstWord u).length + 2 * (cw * ((fstWord u).length + 1) ^ kw) + 3 ≤
        (2 * cw + 7) * (u.length + 1) ^ (kw + 1) := by
      have h2cw : 2 * (cw * ((fstWord u).length + 1) ^ kw) ≤
          (2 * cw) * (u.length + 1) ^ (kw + 1) := by
        calc 2 * (cw * ((fstWord u).length + 1) ^ kw)
            = (2 * cw) * ((fstWord u).length + 1) ^ kw := by ring
          _ ≤ (2 * cw) * (u.length + 1) ^ kw := Nat.mul_le_mul_left _ hpow_le
          _ ≤ (2 * cw) * (u.length + 1) ^ (kw + 1) := Nat.mul_le_mul_left _ hkw_le
      rw [Nat.add_mul]
      omega
    have hW_poly : W.length ≤ (2 * cw + 7) * (u.length + 1) ^ (kw + 2) := by
      calc W.length
          ≤ (sndWord u).length * (4 * (fstWord u).length + 2 * (cw * ((fstWord u).length + 1) ^ kw) + 3) := hW_le
        _ ≤ (u.length + 1) * ((2 * cw + 7) * (u.length + 1) ^ (kw + 1)) :=
            Nat.mul_le_mul (by omega) hinner
        _ = (2 * cw + 7) * ((u.length + 1) ^ (kw + 1) * (u.length + 1)) := by ring
        _ = (2 * cw + 7) * (u.length + 1) ^ (kw + 2) := by rw [← Nat.pow_succ]
    exact ⟨W, hW_poly, hp, hW_ok'⟩
  · rintro ⟨W, _, hp, hvb⟩
    exact ⟨hp, (verifyWitnessBatchW_sound hsoundA (fstWord u) (sndWord u) W hvb).2.2.2⟩

/-! ## Section 4: Census Uniqueness, Closure Laws, and `P_{||1}^{NP} = P^{NP[O(log n)]}` -/

/-- **Buss–Hay Census Uniqueness Lemma:** At the true YES-count `c* = countYes A qs`, EVERY
strictly increasing list `idxs` of length `c*` consisting of valid `A`-indices in `qs` uniquely
recovers the exact answer vector: `charVec qs.length idxs = qs.map A`. -/
theorem unique_witness_set_at_true_census (A : Word → Bool) (qs : List Word) (idxs : List Nat)
    (hlen : idxs.length = countYes A qs) (hpw : idxs.Pairwise (· < ·))
    (hmem : ∀ i ∈ idxs, i < qs.length ∧ A qs[i]! = true) :
    charVec qs.length idxs = qs.map A := by
  have hnodup : idxs.Nodup := hpw.imp fun h => Nat.ne_of_lt h
  let yesIdxs := (List.range qs.length).filter fun i => A qs[i]!
  have hyes_len : yesIdxs.length = countYes A qs := filter_range_length_eq_countYes A qs
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < qs.length := by simpa using hj1
    let cv := charVec qs.length idxs
    have hcv_j : cv[j]'hj1 = idxs.contains j := by simp [cv, charVec]
    let mA := qs.map A
    have hmA_j : mA[j]'hj2 = A qs[j] := List.getElem_map ..
    change cv[j]'hj1 = mA[j]'hj2
    rw [hcv_j, hmA_j]
    cases hAj : A qs[j] with
    | false =>
        by_cases hc : idxs.contains j = true
        · have hj_mem : j ∈ idxs := List.contains_iff_mem.mp hc
          have htrue := (hmem j hj_mem).2
          rw [getElem!_pos qs j hj, hAj] at htrue
          cases htrue
        · exact Bool.eq_false_iff.mpr hc
    | true =>
        by_contra hnot
        have hnot_mem : j ∉ idxs := fun hm => hnot (List.contains_iff_mem.mpr hm)
        have hnd2 : (j :: idxs).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnodup⟩
        have hgt : yesIdxs.length < (j :: idxs).length := by simp [hyes_len, hlen]
        obtain ⟨k, hk_mem, hk_not⟩ := exists_not_mem_of_nodup_length_lt hnd2 hgt
        rcases List.mem_cons.mp hk_mem with hkj | hk'
        · subst hkj
          exact hk_not (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by rw [getElem!_pos qs k hj]; exact hAj⟩)
        · obtain ⟨hk_lt, hk_A⟩ := hmem k hk'
          exact hk_not (List.mem_filter.mpr ⟨List.mem_range.mpr hk_lt, hk_A⟩)

/-- Corollary for `verifyWitnessBatchW`: when `tU.length = countYes A (decodeWordList qsW)` and
`verifyWitnessBatchW verA qsW tU W = true`, `charVecW (countWordListW qsW) (extractWitIdxsW W)`
equals the exact oracle answer vector `(decodeWordList qsW).map A`. -/
theorem charVecW_extractWitIdxsW_eq_answers {A : Word → Bool} {verA : Word → Word → Bool}
    (hsound : ∀ q w : Word, verA q w = true → A q = true)
    (qsW tU W : Word) (ht : tU.length = countYes A (decodeWordList qsW))
    (hvb : verifyWitnessBatchW verA qsW tU W = true) :
    charVecW (countWordListW qsW) (extractWitIdxsW W) = (decodeWordList qsW).map A := by
  obtain ⟨hlen, hpw, hmem_getD, _⟩ := verifyWitnessBatchW_sound hsound qsW tU W hvb
  rw [countWordListW_eq, extractWitIdxsW_eq, charVecW_encode]
  refine unique_witness_set_at_true_census A (decodeWordList qsW) _ (hlen.trans ht) hpw fun i hi => ?_
  obtain ⟨hi_lt, hA⟩ := hmem_getD i hi
  refine ⟨hi_lt, ?_⟩
  rw [getElem!_pos (decodeWordList qsW) i hi_lt]
  simpa [List.getD_eq_getElem?_getD, hi_lt] using hA

/-- Exact equivalence `P_{||0}^A = P`: zero-round parallel machines decide precisely `InP`. -/
theorem inMultiRoundParallel_zero_iff_inP (A L : Word → Bool) :
    InMultiRoundParallel 0 A L ↔ InP L := by
  constructor
  · rintro ⟨M, hM⟩
    have hcore : CorePolyTimeFn (fun x => [L x]) :=
      (core_comp M.decideOut_poly (core_pair core_id (core_const []))).of_eq fun x => by
        have hx := hM x
        unfold MultiRoundParallelMachine.eval execHistory at hx
        simpa [encodeWordList] using hx
    exact bmPolyTimeBool_implies_inP ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore)
  · intro hP
    have hcore : CorePolyTimeFn (fun x => [L x]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inP_implies_bmPolyTimeBool hP)
    refine ⟨{
      roundQueryGen := fun i => Fin.elim0 i
      roundQueryGen_poly := fun i => Fin.elim0 i
      decideOut := fun p => L (fstWord p)
      decideOut_poly := core_comp hcore core_fst
    }, fun x => ?_⟩
    simp [MultiRoundParallelMachine.eval, execHistory, encodeWordList]

/-- Round monotonicity: `r₁ ≤ r₂ → P_{||r₁}^A ⊆ P_{||r₂}^A`. -/
theorem inMultiRoundParallel_mono {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {A L : Word → Bool}
    (hL : InMultiRoundParallel r₁ A L) : InMultiRoundParallel r₂ A L := by
  rcases hL with ⟨M, hM⟩
  let takeHist (u : Word) : Word :=
    PNP.OgiwaraWatanabePeqNPTheorem.takeWordListW (unaryWord r₁) u
  have htake_poly : CorePolyTimeFn takeHist :=
    PNP.OgiwaraWatanabePeqNPTheorem.core_takeWordListW (core_const (unaryWord r₁)) core_id
  let M' : MultiRoundParallelMachine r₂ :=
    { roundQueryGen := fun i p =>
        if h : i.val < r₁ then M.roundQueryGen ⟨i.val, h⟩ p else []
      roundQueryGen_poly := fun i => by
        by_cases h : i.val < r₁
        · simp only [h, ↓reduceDIte]; exact M.roundQueryGen_poly ⟨i.val, h⟩
        · simp only [h, ↓reduceDIte]; exact core_const []
      decideOut := fun p => M.decideOut (pairWord (fstWord p) (takeHist (sndWord p)))
      decideOut_poly := core_comp M.decideOut_poly (core_pair core_fst (core_comp htake_poly core_snd)) }
  refine ⟨M', fun x => ?_⟩
  have hprefix : ∀ (k : Nat) (hk : k ≤ r₁),
      execHistory M' A x k (Nat.le_trans hk hle) = execHistory M A x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hlt : k < r₁ := hk
        simp only [execHistory, M', hlt, ↓reduceDIte, ih (Nat.le_of_succ_le hk)]
  have htake_hist : ∀ (k : Nat) (hk : k ≤ r₂), r₁ ≤ k →
      (execHistory M' A x k hk).take r₁ = execHistory M A x r₁ (Nat.le_refl r₁) := by
    intro k
    induction k with
    | zero =>
        intro hk hr0
        have hr1 : r₁ = 0 := Nat.eq_zero_of_le_zero hr0
        subst hr1; rfl
    | succ k ih =>
        intro hk hr
        by_cases hlt : r₁ ≤ k
        · simp only [execHistory]
          have hlen := execHistory_length M' A x k (Nat.le_of_succ_le hk)
          rw [List.take_append_of_le_length (by omega)]
          exact ih (Nat.le_of_succ_le hk) hlt
        · have heq : k + 1 = r₁ := by omega
          subst heq
          have hlen := execHistory_length M' A x (k + 1) hk
          rw [List.take_of_length_le (by omega)]
          exact hprefix (k + 1) (Nat.le_refl _)
  unfold MultiRoundParallelMachine.eval
  dsimp only [M', takeHist]
  rw [fstWord_pairWord, sndWord_pairWord,
    PNP.OgiwaraWatanabePeqNPTheorem.takeWordListW_encodeWordList, htake_hist r₂ (Nat.le_refl r₂) hle]
  exact hM x

/-- Round monotonicity for `NP` oracles: `r₁ ≤ r₂ → P_{||r₁}^{NP} ⊆ P_{||r₂}^{NP}`. -/
theorem inMultiRoundParallelNP_mono {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {L : Word → Bool}
    (hL : InMultiRoundParallelNP r₁ L) : InMultiRoundParallelNP r₂ L := by
  rcases hL with ⟨A, hA, hM⟩
  exact ⟨A, hA, inMultiRoundParallel_mono hle hM⟩

/-- `P ⊆ P_{||r}^A` for every `r : Nat` and every oracle `A`. -/
theorem inP_subset_inMultiRoundParallel (r : Nat) (A : Word → Bool) {L : Word → Bool}
    (hP : InP L) : InMultiRoundParallel r A L :=
  inMultiRoundParallel_mono (Nat.zero_le r) ((inMultiRoundParallel_zero_iff_inP A L).mpr hP)

/-- `P ⊆ P_{||1}^{NP}`. -/
theorem inP_subset_oneRoundParallelNP {L : Word → Bool} (hP : InP L) :
    InMultiRoundParallelNP 1 L :=
  ⟨SATCertificate.satWord, PNP.UniversalMachineNKt.inBM_NP_satWord,
    inP_subset_inMultiRoundParallel 1 SATCertificate.satWord hP⟩

/-- Closure of `P_{||r}^A` under complementation. -/
theorem inMultiRoundParallel_compl {r : Nat} {A L : Word → Bool}
    (hL : InMultiRoundParallel r A L) : InMultiRoundParallel r A (fun x => !L x) := by
  rcases hL with ⟨M, hM⟩
  let M' : MultiRoundParallelMachine r :=
    { roundQueryGen := M.roundQueryGen
      roundQueryGen_poly := M.roundQueryGen_poly
      decideOut := fun p => !M.decideOut p
      decideOut_poly := core_notBool M.decideOut_poly }
  refine ⟨M', fun x => ?_⟩
  have hhist : ∀ (k : Nat) (hk : k ≤ r), execHistory M' A x k hk = execHistory M A x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [execHistory, M', ih (Nat.le_of_succ_le hk)]
  unfold MultiRoundParallelMachine.eval
  dsimp only [M']
  rw [hhist r (Nat.le_refl r)]
  exact congrArg Bool.not (hM x)

/-- Closure of `P_{||r}^{NP}` under complementation. -/
theorem inMultiRoundParallelNP_compl {r : Nat} {L : Word → Bool}
    (hL : InMultiRoundParallelNP r L) : InMultiRoundParallelNP r (fun x => !L x) := by
  rcases hL with ⟨A, hA, hM⟩
  exact ⟨A, hA, inMultiRoundParallel_compl hM⟩

private def binOpSplitStep {r : Nat} (M₁ : MultiRoundParallelMachine r) (j : Fin r)
    (x st a : Word) : Word :=
  let h1 := fstWord st; let h2 := sndWord st
  let m1U := countWordListW (M₁.roundQueryGen j (pairWord x h1))
  let a1 := takeUnary m1U a
  let a2 := dropUnary m1U a
  pairWord (appendWordListW h1 (pairWord a1 [])) (appendWordListW h2 (pairWord a2 []))

private def binOpReplay {r : Nat} (M₁ : MultiRoundParallelMachine r) :
    (k : Nat) → k ≤ r → Word → Word
  | 0, _, _ => pairWord [] []
  | k + 1, hk, p =>
      let prev := binOpReplay M₁ k (Nat.le_of_succ_le hk) p
      let ak := getElemUnaryW (sndWord p) (unaryWord k)
      binOpSplitStep M₁ ⟨k, hk⟩ (fstWord p) prev ak

/-- Closure of `P_{||r}^A` under arbitrary binary Boolean combination `op : Bool → Bool → Bool`
(simultaneously covering union `||` and intersection `&&`). -/
theorem inMultiRoundParallel_binOp {r : Nat} {A L₁ L₂ : Word → Bool}
    (op : Bool → Bool → Bool) (h₁ : InMultiRoundParallel r A L₁) (h₂ : InMultiRoundParallel r A L₂) :
    InMultiRoundParallel r A (fun x => op (L₁ x) (L₂ x)) := by
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  have hsplitStep_poly : ∀ j : Fin r,
      CorePolyTimeFn (fun p => binOpSplitStep M₁ j (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    intro j
    have hx := core_fst
    have hst := core_fst_of core_snd
    have ha := core_snd_of core_snd
    have hh1 := core_fst_of hst
    have hh2 := core_snd_of hst
    have hm1 := core_countWordListW (core_comp (M₁.roundQueryGen_poly j) (core_pair hx hh1))
    have ha1 := core_takeUnary hm1 ha
    have ha2 := core_dropUnary hm1 ha
    exact (core_pair
      (core_appendWordListW hh1 (core_pair ha1 (core_const [])))
      (core_appendWordListW hh2 (core_pair ha2 (core_const [])))).of_eq fun _ => rfl
  have hreplay_poly : ∀ (k : Nat) (hk : k ≤ r), CorePolyTimeFn (binOpReplay M₁ k hk) := by
    intro k
    induction k with
    | zero => intro _; exact core_const (pairWord [] [])
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hak := core_getElemUnaryW core_snd (core_const (unaryWord k))
        exact (core_comp (hsplitStep_poly ⟨k, hk⟩) (core_pair core_fst (core_pair hprev hak))).of_eq
          fun p => by simp [binOpReplay]
  have hop_poly : ∀ {p q : Word → Bool},
      CorePolyTimeFn (fun u => [p u]) → CorePolyTimeFn (fun u => [q u]) →
      CorePolyTimeFn (fun u => [op (p u) (q u)]) := by
    intro p q hp hq
    exact (core_iteBool hp
      (core_iteBool hq (core_const [op true true]) (core_const [op true false]))
      (core_iteBool hq (core_const [op false true]) (core_const [op false false]))).of_eq fun u => by
        cases p u <;> cases q u <;> rfl
  let M : MultiRoundParallelMachine r :=
    { roundQueryGen := fun i p =>
        let st := binOpReplay M₁ i.val (Nat.le_of_lt i.isLt) p
        appendWordListW
          (M₁.roundQueryGen i (pairWord (fstWord p) (fstWord st)))
          (M₂.roundQueryGen i (pairWord (fstWord p) (sndWord st)))
      roundQueryGen_poly := fun i =>
        let hst := hreplay_poly i.val (Nat.le_of_lt i.isLt)
        core_appendWordListW
          (core_comp (M₁.roundQueryGen_poly i) (core_pair core_fst (core_fst_of hst)))
          (core_comp (M₂.roundQueryGen_poly i) (core_pair core_fst (core_snd_of hst)))
      decideOut := fun p =>
        let st := binOpReplay M₁ r (Nat.le_refl r) p
        op (M₁.decideOut (pairWord (fstWord p) (fstWord st)))
           (M₂.decideOut (pairWord (fstWord p) (sndWord st)))
      decideOut_poly :=
        let hst := hreplay_poly r (Nat.le_refl r)
        hop_poly
          (core_comp M₁.decideOut_poly (core_pair core_fst (core_fst_of hst)))
          (core_comp M₂.decideOut_poly (core_pair core_fst (core_snd_of hst))) }
  have hdecode_app : ∀ (u v : Word),
      decodeWordList (appendWordListW u v) = decodeWordList u ++ decodeWordList v := by
    intro u v
    unfold appendWordListW
    have hfold : ∀ (ws acc : List Word),
        ws.foldl (fun a w => pairWord w a) (encodeWordList acc) =
          encodeWordList (ws.reverse ++ acc) := by
      intro ws
      induction ws with
      | nil => intro acc; rfl
      | cons w ws ih =>
          intro acc
          simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih (w :: acc)
    have hrev_dec : ∀ w : Word, decodeWordList (revWordListW w) = (decodeWordList w).reverse := by
      intro w
      unfold revWordListW
      have h := hfold (decodeWordList w) []
      simp only [encodeWordList, List.append_nil] at h
      rw [h, decodeWordList_encodeWordList]
    have hfold_v : ∀ (ws : List Word) (acc : Word),
        decodeWordList (ws.foldl (fun a w => pairWord w a) acc) = ws.reverse ++ decodeWordList acc := by
      intro ws
      induction ws with
      | nil => intro acc; simp
      | cons w ws ih =>
          intro acc
          simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [ih (pairWord w acc)]
          have hd : decodeWordList (pairWord w acc) = w :: decodeWordList acc := by
            rw [decodeWordList]; simp [isPairWord_pairWord]
          rw [hd]
    rw [hfold_v, hrev_dec, List.reverse_reverse]
  refine ⟨M, fun x => ?_⟩
  have hrep_spec : ∀ (k : Nat) (hk : k ≤ r) (rest : List Word),
      binOpReplay M₁ k hk (pairWord x (encodeWordList (execHistory M A x k hk ++ rest))) =
        pairWord (encodeWordList (execHistory M₁ A x k hk))
          (encodeWordList (execHistory M₂ A x k hk)) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk rest
        have hk' : k ≤ r := Nat.le_of_succ_le hk
        have hhist_k : execHistory M A x (k + 1) hk =
            execHistory M A x k hk' ++
              [(decodeWordList (M.roundQueryGen ⟨k, hk⟩
                (pairWord x (encodeWordList (execHistory M A x k hk'))))).map A] := rfl
        dsimp only [binOpReplay]
        rw [hhist_k, List.append_assoc]
        have hih := ih hk' ([(decodeWordList (M.roundQueryGen ⟨k, hk⟩
          (pairWord x (encodeWordList (execHistory M A x k hk'))))).map A] ++ rest)
        rw [hih, fstWord_pairWord, sndWord_pairWord, getElemUnaryW_encodeWordList]
        have hlen_k := execHistory_length M A x k hk'
        let fullL := execHistory M A x k hk' ++
          ([(decodeWordList (M.roundQueryGen ⟨k, hk⟩
            (pairWord x (encodeWordList (execHistory M A x k hk'))))).map A] ++ rest)
        have hget : fullL[k]! =
            (decodeWordList (M.roundQueryGen ⟨k, hk⟩
              (pairWord x (encodeWordList (execHistory M A x k hk'))))).map A := by
          dsimp only [fullL]
          rw [getElem!_pos _ k (by simp [hlen_k]), List.getElem_append_right (by omega)]
          simp [hlen_k]
        change binOpSplitStep M₁ ⟨k, hk⟩ x _ fullL[k]! = _
        rw [hget]
        have hst_k : binOpReplay M₁ k hk' (pairWord x (encodeWordList (execHistory M A x k hk'))) =
            pairWord (encodeWordList (execHistory M₁ A x k hk'))
              (encodeWordList (execHistory M₂ A x k hk')) := by
          simpa using ih hk' []
        dsimp only [M, binOpSplitStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        rw [hst_k, fstWord_pairWord, sndWord_pairWord, hdecode_app, List.map_append,
          countWordListW_eq, takeUnary_eq, dropUnary_eq, unaryWord_length]
        set q1 := decodeWordList (M₁.roundQueryGen ⟨k, hk⟩
          (pairWord x (encodeWordList (execHistory M₁ A x k hk'))))
        set q2 := decodeWordList (M₂.roundQueryGen ⟨k, hk⟩
          (pairWord x (encodeWordList (execHistory M₂ A x k hk'))))
        have htake1 : (q1.map A ++ q2.map A).take q1.length = q1.map A := by
          have : q1.length = (q1.map A).length := (List.length_map ..).symm
          rw [this]; exact List.take_left
        have hdrop1 : (q1.map A ++ q2.map A).drop q1.length = q2.map A := by
          have : q1.length = (q1.map A).length := (List.length_map ..).symm
          rw [this]; exact List.drop_left
        rw [htake1, hdrop1]
        have happ1 : appendWordListW (encodeWordList (execHistory M₁ A x k hk')) (pairWord (q1.map A) []) =
            encodeWordList (execHistory M₁ A x k hk' ++ [q1.map A]) := by
          simpa [encodeWordList] using
            appendWordListW_encodeWordList (execHistory M₁ A x k hk') [q1.map A]
        have happ2 : appendWordListW (encodeWordList (execHistory M₂ A x k hk')) (pairWord (q2.map A) []) =
            encodeWordList (execHistory M₂ A x k hk' ++ [q2.map A]) := by
          simpa [encodeWordList] using
            appendWordListW_encodeWordList (execHistory M₂ A x k hk') [q2.map A]
        rw [happ1, happ2]
        rfl
  unfold MultiRoundParallelMachine.eval
  dsimp only [M]
  have hr := hrep_spec r (Nat.le_refl r) []
  rw [List.append_nil] at hr
  rw [fstWord_pairWord, hr, fstWord_pairWord, sndWord_pairWord]
  exact congrArg₂ op (hM₁ x) (hM₂ x)

/-- Closure of `P_{||r}^{NP}` under union (`L₁ || L₂`). -/
theorem inMultiRoundParallelNP_union {r : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InMultiRoundParallelNP r L₁) (h₂ : InMultiRoundParallelNP r L₂) :
    InMultiRoundParallelNP r (fun x => L₁ x || L₂ x) :=
  (inMultiRoundParallelNP_iff_satWord r _).mpr
    (inMultiRoundParallel_binOp Bool.or
      ((inMultiRoundParallelNP_iff_satWord r L₁).mp h₁)
      ((inMultiRoundParallelNP_iff_satWord r L₂).mp h₂))

/-- Closure of `P_{||r}^{NP}` under intersection (`L₁ && L₂`). -/
theorem inMultiRoundParallelNP_inter {r : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InMultiRoundParallelNP r L₁) (h₂ : InMultiRoundParallelNP r L₂) :
    InMultiRoundParallelNP r (fun x => L₁ x && L₂ x) :=
  (inMultiRoundParallelNP_iff_satWord r _).mpr
    (inMultiRoundParallel_binOp Bool.and
      ((inMultiRoundParallelNP_iff_satWord r L₁).mp h₁)
      ((inMultiRoundParallelNP_iff_satWord r L₂).mp h₂))

/-- Downward closure of `P_{||r}^A` under polynomial-time many-one reductions `L₁ ≤^p_m L₂`. -/
theorem inMultiRoundParallel_of_manyOne {r : Nat} {A L₁ L₂ : Word → Bool}
    (hred : ManyOneReduces L₁ L₂) (h₂ : InMultiRoundParallel r A L₂) :
    InMultiRoundParallel r A L₁ := by
  rcases hred with ⟨⟨f, hf, hcorr⟩⟩
  rcases h₂ with ⟨M, hM⟩
  let M' : MultiRoundParallelMachine r :=
    { roundQueryGen := fun i p => M.roundQueryGen i (pairWord (f (fstWord p)) (sndWord p))
      roundQueryGen_poly := fun i =>
        core_comp (M.roundQueryGen_poly i) (core_pair (core_comp hf core_fst) core_snd)
      decideOut := fun p => M.decideOut (pairWord (f (fstWord p)) (sndWord p))
      decideOut_poly :=
        core_comp M.decideOut_poly (core_pair (core_comp hf core_fst) core_snd) }
  refine ⟨M', fun x => ?_⟩
  have hhist : ∀ (k : Nat) (hk : k ≤ r), execHistory M' A x k hk = execHistory M A (f x) k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [execHistory, M', fstWord_pairWord, sndWord_pairWord, ih (Nat.le_of_succ_le hk)]
  unfold MultiRoundParallelMachine.eval
  dsimp only [M']
  rw [fstWord_pairWord, sndWord_pairWord, hhist r (Nat.le_refl r)]
  exact (hM (f x)).trans (hcorr x).symm

/-- Downward closure of `P_{||r}^{NP}` under polynomial-time many-one reductions `L₁ ≤^p_m L₂`. -/
theorem inMultiRoundParallelNP_of_manyOne {r : Nat} {L₁ L₂ : Word → Bool}
    (hred : ManyOneReduces L₁ L₂) (h₂ : InMultiRoundParallelNP r L₂) :
    InMultiRoundParallelNP r L₁ := by
  rcases h₂ with ⟨A, hA, hM⟩
  exact ⟨A, hA, inMultiRoundParallel_of_manyOne hred hM⟩

/-! ### `O(log n)`-Query Adaptive Oracle Machines & Equivalence `P_{||1}^{NP} = P^{NP[O(log n)]}` -/

/-- Concrete `O(log n)`-query adaptive polynomial-time oracle machine (`P^{A[O(log n)]}`).
Makes `qCount x ≤ logCoeff * Nat.log2 (x.length + 2) + logConst` adaptive queries to `A`. -/
structure LogAdaptiveOracleMachine where
  -- Exact adaptive query count on input `x`.
  qCount : Word → Nat
  -- Unary `qCount` is computable in `CorePolyTimeFn`.
  qCount_poly : CorePolyTimeFn (fun x => unaryWord (qCount x))
  -- Coefficient `c` in `qCount x ≤ c * Nat.log2 (x.length + 2) + d`.
  logCoeff : Nat
  -- Constant `d` in `qCount x ≤ c * Nat.log2 (x.length + 2) + d`.
  logConst : Nat
  -- Explicit logarithmic bound on `qCount x`.
  qCount_le : ∀ x : Word, qCount x ≤ logCoeff * Nat.log2 (x.length + 2) + logConst
  -- Next-query generator taking `pairWord x hist`.
  nextQuery : Word → Word
  -- Polynomial-time computability of `nextQuery`.
  nextQuery_poly : CorePolyTimeFn nextQuery
  -- Final post-processor taking `pairWord x finalHist`.
  decideOut : Word → Bool
  -- Polynomial-time computability of `decideOut`.
  decideOut_poly : CorePolyTimeFn (fun p => [decideOut p])

/-- Run `k` sequential adaptive queries of `M` with oracle `A` on input `x`, accumulating
the answer history `hist` of length `k`. -/
def runAdaptiveSteps (M : LogAdaptiveOracleMachine) (A : Word → Bool) (x : Word) : Nat → Word
  | 0 => []
  | k + 1 =>
      let h := runAdaptiveSteps M A x k
      h ++ [A (M.nextQuery (pairWord x h))]

/-- Final Boolean output of `M : LogAdaptiveOracleMachine` with oracle `A` on input `x`. -/
def LogAdaptiveOracleMachine.eval (M : LogAdaptiveOracleMachine) (A : Word → Bool) (x : Word) : Bool :=
  M.decideOut (pairWord x (runAdaptiveSteps M A x (M.qCount x)))

/-- `InLogAdaptive A L` (`P^{A[O(log n)]}`): `L` is decided by an `O(log n)`-query adaptive
polynomial-time oracle machine with oracle `A`. -/
def InLogAdaptive (A L : Word → Bool) : Prop :=
  ∃ M : LogAdaptiveOracleMachine, ∀ x : Word, M.eval A x = L x

/-- `InLogAdaptiveNP L` (`P^{NP[O(log n)]}`): `L` is decided by an `O(log n)`-query adaptive
polynomial-time oracle machine with some `NP` oracle `A ∈ InNP`. -/
def InLogAdaptiveNP (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, InNP A ∧ InLogAdaptive A L

/-- Level-order list of all binary words of length `< k` (length `2^k - 1`):
root `[]` at index `0`, children of index `p` at `2 * p + 1` (`h ++ [false]`) and `2 * p + 2`
(`h ++ [true]`). -/
def allTreePrefixes : Nat → List Word
  | 0 => []
  | k + 1 => allTreePrefixes k ++ PNP.ConstructiveKarpLipton.wordsOfLen k

private theorem allTreePrefixes_length : ∀ k : Nat, (allTreePrefixes k).length = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      simp only [allTreePrefixes, List.length_append, allTreePrefixes_length k,
        PNP.ConstructiveKarpLipton.wordsOfLen_length]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]; omega

private def expandLayerW (layerW : Word) : Word :=
  flatMapWordListW (fun h _ => pairWord (h ++ [false]) (pairWord (h ++ [true]) [])) layerW []

private theorem wordsOfLen_append_bit : ∀ k : Nat,
    (PNP.ConstructiveKarpLipton.wordsOfLen k).flatMap (fun h => [h ++ [false], h ++ [true]]) =
      PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)
  | 0 => rfl
  | k + 1 => by
      simp only [PNP.ConstructiveKarpLipton.wordsOfLen, List.flatMap_append, List.flatMap_map]
      have ih := wordsOfLen_append_bit k
      have hmap : ∀ (b : Bool) (ws : List Word),
          (ws.flatMap fun h => [(b :: h) ++ [false], (b :: h) ++ [true]]) =
            (ws.flatMap fun h => [h ++ [false], h ++ [true]]).map (b :: ·) := by
        intro b ws
        induction ws with
        | nil => rfl
        | cons w ws ihw =>
            simp only [List.flatMap_cons, List.cons_append, List.map_append, List.map_cons,
              List.map_nil, List.nil_append]
            have h' : List.flatMap (fun h => [b :: (h ++ [false]), b :: (h ++ [true])]) ws =
                List.map (fun x => b :: x) (List.flatMap (fun h => [h ++ [false], h ++ [true]]) ws) := by
              simpa only [List.cons_append] using ihw
            rw [h']
      have h1 : (PNP.ConstructiveKarpLipton.wordsOfLen k).flatMap
          (fun x => [(false :: x) ++ [false], (false :: x) ++ [true]]) =
          (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)).map (false :: ·) := by
        rw [← ih]; exact hmap false _
      have h2 : (PNP.ConstructiveKarpLipton.wordsOfLen k).flatMap
          (fun x => [(true :: x) ++ [false], (true :: x) ++ [true]]) =
          (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)).map (true :: ·) := by
        rw [← ih]; exact hmap true _
      exact congrArg₂ (· ++ ·) h1 h2

private theorem expandLayerW_wordsOfLen (k : Nat) :
    expandLayerW (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen k)) =
      encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)) := by
  unfold expandLayerW
  rw [flatMapWordListW_encodeWordList]
  congr 1
  have hdec : ∀ h : Word, decodeWordList (pairWord (h ++ [false]) (pairWord (h ++ [true]) [])) =
      [h ++ [false], h ++ [true]] := fun h => by
    simp [encodeWordList]
  simp [hdec, wordsOfLen_append_bit k]

private def allTreePrefixesStepW (st : Word) : Word :=
  let rem := fstWord st
  let acc := fstWord (sndWord st)
  let layer := sndWord (sndWord st)
  if rem.isEmpty then st
  else pairWord rem.tail (pairWord (appendWordListW acc layer) (expandLayerW layer))

private def allTreePrefixesW (kU : Word) : Word :=
  fstWord (sndWord (Nat.repeat allTreePrefixesStepW kU.length (pairWord kU (pairWord [] (pairWord [] [])))))

private theorem repeat_allTreePrefixesW (kU : Word) :
    ∀ j : Nat, j ≤ kU.length →
      Nat.repeat allTreePrefixesStepW j (pairWord kU (pairWord [] (pairWord [] []))) =
      pairWord (kU.drop j)
        (pairWord (encodeWordList (allTreePrefixes j))
          (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen j)))
  | 0, _ => rfl
  | j + 1, hj => by
      change allTreePrefixesStepW (Nat.repeat allTreePrefixesStepW j _) = _
      rw [repeat_allTreePrefixesW kU j (by omega)]
      have hcons : kU.drop j = kU[j] :: kU.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      rw [hcons]
      simp only [allTreePrefixesStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, appendWordListW_encodeWordList,
        expandLayerW_wordsOfLen]
      rfl

private theorem allTreePrefixesW_eq (k : Nat) :
    allTreePrefixesW (unaryWord k) = encodeWordList (allTreePrefixes k) := by
  unfold allTreePrefixesW
  rw [unaryWord_length, repeat_allTreePrefixesW (unaryWord k) k (by rw [unaryWord_length]),
    sndWord_pairWord, fstWord_pairWord]

private theorem pow2_log_le_poly (c d n : Nat) :
    2 ^ (c * Nat.log2 (n + 2) + d) ≤ 2 ^ d * (n + 2) ^ c := by
  rw [Nat.pow_add, Nat.mul_comm c (Nat.log2 (n + 2)), Nat.pow_mul, Nat.mul_comm]
  refine Nat.mul_le_mul_left (2 ^ d) (Nat.pow_le_pow_left ?_ c)
  exact pow_log2_le_self (by omega)

/-- Exact heap-indexing identity in `allTreePrefixes`: if `w` of length `j` sits at offset
`idx < 2 ^ j` inside `wordsOfLen j`, then `w ++ [false]` sits at `2 * idx` and `w ++ [true]` sits
at `2 * idx + 1` inside `wordsOfLen (j + 1)`. -/
private theorem wordsOfLen_getElem_append : ∀ (j idx : Nat) (_hidx : idx < 2 ^ j),
    (PNP.ConstructiveKarpLipton.wordsOfLen (j + 1)).getD (2 * idx) [] =
      (PNP.ConstructiveKarpLipton.wordsOfLen j).getD idx [] ++ [false] ∧
    (PNP.ConstructiveKarpLipton.wordsOfLen (j + 1)).getD (2 * idx + 1) [] =
      (PNP.ConstructiveKarpLipton.wordsOfLen j).getD idx [] ++ [true] := by
  intro j idx hidx
  have hexp : ∀ (ws : List Word) (i : Nat) (hi : i < ws.length),
      (ws.flatMap fun h => [h ++ [false], h ++ [true]]).getD (2 * i) [] = ws.getD i [] ++ [false] ∧
      (ws.flatMap fun h => [h ++ [false], h ++ [true]]).getD (2 * i + 1) [] = ws.getD i [] ++ [true] := by
    intro ws
    induction ws with
    | nil => intro i hi; cases hi
    | cons w ws ih =>
        intro i hi
        cases i with
        | zero => simp
        | succ i' =>
            have hlt' : i' < ws.length := by simpa using hi
            have := ih i' hlt'
            simpa [Nat.mul_succ, Nat.add_assoc] using this
  have h := hexp (PNP.ConstructiveKarpLipton.wordsOfLen j) idx
    (by rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]; exact hidx)
  rw [wordsOfLen_append_bit j] at h
  exact h

private theorem allTreePrefixes_getElem_of_lt (k j idx : Nat) (hj : j < k) (hidx : idx < 2 ^ j) :
    (allTreePrefixes k).getD (2 ^ j - 1 + idx) [] =
      (PNP.ConstructiveKarpLipton.wordsOfLen j).getD idx [] := by
  have _ := hidx
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hjk : j < k
      · have hlen := allTreePrefixes_length k
        have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        have hlt_k : 2 ^ j - 1 + idx < (allTreePrefixes k).length := by
          rw [hlen]
          have hp : 2 ^ j + 2 ^ j ≤ 2 ^ k := by
            have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hjk
            rw [Nat.pow_succ] at this; omega
          omega
        simp only [allTreePrefixes, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left hlt_k]
        simpa [List.getD_eq_getElem?_getD] using ih hjk
      · have hjeq : j = k := by omega
        subst hjeq
        have hlen := allTreePrefixes_length j
        simp only [allTreePrefixes, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _)]
        simp [hlen]

private def adaptiveWalkStepW (st ans : Word) : Word :=
  let rem := fstWord st
  let h := fstWord (sndWord st)
  let pU := sndWord (sndWord st)
  if rem.isEmpty then st
  else
    let b := getBitUnaryW ans pU
    let pNext := if b then true :: true :: (pU ++ pU) else true :: (pU ++ pU)
    pairWord rem.tail (pairWord (h ++ [b]) pNext)

private def adaptiveWalkHistW (M : LogAdaptiveOracleMachine) (p : Word) : Word :=
  let x := fstWord p
  let ans := getElemUnaryW (sndWord p) []
  let kU := unaryWord (M.qCount x)
  fstWord (sndWord (Nat.repeat (fun st => adaptiveWalkStepW st ans) kU.length
    (pairWord kU (pairWord [] []))))

private theorem core_adaptiveWalkHistW (M : LogAdaptiveOracleMachine) :
    CorePolyTimeFn (adaptiveWalkHistW M) := by
  have hkFn := core_comp M.qCount_poly core_fst
  have hansFn := core_getElemUnaryW core_snd (core_const [])
  rcases hkFn with ⟨wk⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hh := core_fst_of (core_snd_of hst)
  have hpU := core_snd_of (core_snd_of hst)
  have hans_p := core_comp hansFn (core_snd_of core_snd)
  have hb := core_getBitUnaryW hans_p hpU
  have hp2 := core_append hpU hpU
  have hpNext := core_iteBool hb
    (core_consBit_of (core_consBit_of hp2 true) true)
    (core_consBit_of hp2 true)
  have hhNext := core_iteBool hb
    (core_append hh (core_const [true]))
    (core_append hh (core_const [false]))
  have hstep : CorePolyTimeFn (fun q =>
      adaptiveWalkStepW (fstWord (sndWord q)) (getElemUnaryW (sndWord (sndWord (sndWord q))) [])) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair hhNext hpNext))).of_eq fun q => by
        dsimp only [adaptiveWalkStepW]
        cases getBitUnaryW (getElemUnaryW (sndWord (sndWord (sndWord q))) [])
          (sndWord (sndWord (fstWord (sndWord q)))) <;> rfl
  let Ck := 2 ^ M.logConst * 2 ^ M.logCoeff
  let Cbd := 4 * (M.logCoeff + M.logConst + 1) + 4 * Ck + 10
  let Dbd := max 1 M.logCoeff
  have hloop := @core_loopN_bounded (fun p => unaryWord (M.qCount (fstWord p)))
    (fun p => pairWord (unaryWord (M.qCount (fstWord p))) (pairWord [] []))
    (fun st p => adaptiveWalkStepW st (getElemUnaryW (sndWord p) []))
    ⟨wk⟩ (core_pair ⟨wk⟩ (core_const (pairWord [] []))) hstep
    (fun p st => ∃ j h pU, j ≤ M.qCount (fstWord p) ∧
      st = pairWord ((unaryWord (M.qCount (fstWord p))).drop j) (pairWord h pU) ∧
      h.length = j ∧ pU.length + 2 ≤ 2 ^ (j + 1))
    Cbd Dbd
    (fun p => ⟨0, [], [], Nat.zero_le _, rfl, rfl, by decide⟩)
    (fun p _ ⟨j, h, pU, hj, hst_eq, hh_len, hpU_le⟩ => by
      subst hst_eq
      have hx_le : (fstWord p).length ≤ p.length := fstWord_length_le p
      have hn1 : 1 ≤ p.length + 1 := Nat.succ_pos _
      have h1_Dbd : 1 ≤ (p.length + 1) ^ Dbd := Nat.pow_pos hn1
      have hp_Dbd : p.length + 1 ≤ (p.length + 1) ^ Dbd := by
        simpa using Nat.pow_le_pow_right hn1 (le_max_left 1 M.logCoeff)
      have hlog_Dbd : (p.length + 1) ^ M.logCoeff ≤ (p.length + 1) ^ Dbd :=
        Nat.pow_le_pow_right hn1 (le_max_right 1 M.logCoeff)
      have hq_le := M.qCount_le (fstWord p)
      have hq_lin : M.qCount (fstWord p) ≤ (M.logCoeff + M.logConst + 1) * (p.length + 1) := by
        have hlog : Nat.log2 ((fstWord p).length + 2) ≤ p.length + 1 := by
          have hlt : Nat.log2 ((fstWord p).length + 2) < (fstWord p).length + 2 :=
            log2_lt_self_of_pos (by omega)
          omega
        have h1 : M.logCoeff * Nat.log2 ((fstWord p).length + 2) ≤ M.logCoeff * (p.length + 1) :=
          Nat.mul_le_mul_left _ hlog
        have h2 : M.logConst ≤ M.logConst * (p.length + 1) := Nat.le_mul_of_pos_right _ hn1
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hpow_j : 2 ^ j ≤ Ck * (p.length + 1) ^ M.logCoeff := by
        have hx2 : (fstWord p).length + 2 ≤ 2 * (p.length + 1) := by omega
        calc 2 ^ j
            ≤ 2 ^ (M.logCoeff * Nat.log2 ((fstWord p).length + 2) + M.logConst) :=
                Nat.pow_le_pow_right (by decide) (Nat.le_trans hj hq_le)
          _ ≤ 2 ^ M.logConst * ((fstWord p).length + 2) ^ M.logCoeff := pow2_log_le_poly _ _ _
          _ ≤ 2 ^ M.logConst * (2 * (p.length + 1)) ^ M.logCoeff :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx2 _)
          _ = Ck * (p.length + 1) ^ M.logCoeff := by
              dsimp only [Ck]; rw [Nat.mul_pow]; ring
      have hpU_bd : pU.length ≤ 2 * Ck * (p.length + 1) ^ Dbd := by
        have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; ring
        have h1 : 2 * 2 ^ j ≤ 2 * Ck * (p.length + 1) ^ M.logCoeff := by
          calc 2 * 2 ^ j ≤ 2 * (Ck * (p.length + 1) ^ M.logCoeff) := Nat.mul_le_mul_left 2 hpow_j
            _ = 2 * Ck * (p.length + 1) ^ M.logCoeff := by ring
        have h2 : 2 * Ck * (p.length + 1) ^ M.logCoeff ≤ 2 * Ck * (p.length + 1) ^ Dbd :=
          Nat.mul_le_mul_left _ hlog_Dbd
        omega
      have hrem_bd : ((unaryWord (M.qCount (fstWord p))).drop j).length ≤
          (M.logCoeff + M.logConst + 1) * (p.length + 1) ^ Dbd := by
        rw [List.length_drop, unaryWord_length]
        exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hq_lin (Nat.mul_le_mul_left _ hp_Dbd))
      have hh_bd : h.length ≤ (M.logCoeff + M.logConst + 1) * (p.length + 1) ^ Dbd := by
        rw [hh_len]
        exact Nat.le_trans hj (Nat.le_trans hq_lin (Nat.mul_le_mul_left _ hp_Dbd))
      have hst_bd : (pairWord ((unaryWord (M.qCount (fstWord p))).drop j) (pairWord h pU)).length ≤
          Cbd * (p.length + 1) ^ Dbd := by
        rw [pairWord_length, pairWord_length]
        have h2rem : 2 * ((unaryWord (M.qCount (fstWord p))).drop j).length ≤
            2 * ((M.logCoeff + M.logConst + 1) * (p.length + 1) ^ Dbd) := Nat.mul_le_mul_left 2 hrem_bd
        have h2h : 2 * h.length ≤ 2 * ((M.logCoeff + M.logConst + 1) * (p.length + 1) ^ Dbd) :=
          Nat.mul_le_mul_left 2 hh_bd
        have hCbd_eq : Cbd * (p.length + 1) ^ Dbd =
            4 * ((M.logCoeff + M.logConst + 1) * (p.length + 1) ^ Dbd) +
            4 * (Ck * (p.length + 1) ^ Dbd) + 10 * (p.length + 1) ^ Dbd := by
          dsimp only [Cbd]; ring
        have hpU2 : pU.length ≤ 2 * (Ck * (p.length + 1) ^ Dbd) := by
          simpa [Nat.mul_assoc] using hpU_bd
        omega
      refine ⟨hst_bd, ?_⟩
      by_cases hjlt : j < M.qCount (fstWord p)
      · have hcons : (unaryWord (M.qCount (fstWord p))).drop j =
            true :: (unaryWord (M.qCount (fstWord p))).drop (j + 1) := by
          simp only [unaryWord, List.drop_replicate]
          rw [show M.qCount (fstWord p) - j = (M.qCount (fstWord p) - (j + 1)) + 1 by omega,
            List.replicate_succ]
        let b := getBitUnaryW (getElemUnaryW (sndWord p) []) pU
        let pNext := if b then true :: true :: (pU ++ pU) else true :: (pU ++ pU)
        refine ⟨j + 1, h ++ [b], pNext, hjlt, ?_, by simp [hh_len], ?_⟩
        · change adaptiveWalkStepW _ _ = _
          rw [hcons]; simp [adaptiveWalkStepW, b, pNext]
        · have hpow2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; ring
          dsimp only [pNext]
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append]
              omega
          | true =>
              simp only [↓reduceIte, List.length_cons, List.length_append]
              omega
      · have hnil : (unaryWord (M.qCount (fstWord p))).drop j = [] :=
          List.drop_eq_nil_iff.mpr (by rw [unaryWord_length]; omega)
        exact ⟨j, h, pU, hj, by rw [hnil]; simp [adaptiveWalkStepW], hh_len, hpU_le⟩)
  exact (core_fst_of (core_snd_of hloop)).of_eq fun p => by
    dsimp only [adaptiveWalkHistW]

/-- **Direction 1 (`P^{A[O(log n)]} ⊆ P_{||1}^A`):** Every `O(log n)`-query adaptive machine is
simulated in **one single parallel round** by querying all `2^{qCount x} - 1 ≤ poly(|x|)`
decision-tree nodes simultaneously and walking the unique true branch via heap indexing. -/
theorem inLogAdaptive_subset_oneRoundParallel {A L : Word → Bool}
    (hL : InLogAdaptive A L) : InMultiRoundParallel 1 A L := by
  rcases hL with ⟨M, hM⟩
  have hexpand_poly : CorePolyTimeFn expandLayerW := by
    refine core_flatMapWordListW core_id (core_const [])
      (core_pair (core_append core_fst (core_const [false]))
        (core_pair (core_append core_fst (core_const [true])) (core_const [])))
      6 1 (fun u w hw => by
        simp only [pairWord_length, List.length_append, List.length_singleton, List.length_nil,
          Nat.pow_one]
        omega)
  have htree_poly : CorePolyTimeFn (fun x => allTreePrefixesW (unaryWord (M.qCount x))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hacc := core_fst_of (core_snd_of hst)
    have hlay := core_snd_of (core_snd_of hst)
    have hstep : CorePolyTimeFn (fun p => allTreePrefixesStepW (fstWord (sndWord p))) :=
      (core_iteBool (core_isNil_of hrem) hst
        (core_pair (core_tailW_of hrem)
          (core_pair (core_appendWordListW hacc hlay) (core_comp hexpand_poly hlay)))).of_eq
        fun _ => rfl
    let Ck := 2 ^ M.logConst * 2 ^ M.logCoeff
    let Dk := M.logCoeff + 1
    let Cbd := 20 * (Ck + 1) * (M.logCoeff + M.logConst + 3) + 10
    have hloop := @core_loopN_bounded (fun x => unaryWord (M.qCount x))
      (fun x => pairWord (unaryWord (M.qCount x)) (pairWord [] (pairWord [] [])))
      (fun st _ => allTreePrefixesStepW st) M.qCount_poly
      (core_pair M.qCount_poly (core_const (pairWord [] (pairWord [] [])))) hstep
      (fun x st => ∃ j, j ≤ M.qCount x ∧
        st = pairWord ((unaryWord (M.qCount x)).drop j)
          (pairWord (encodeWordList (allTreePrefixes j))
            (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen j))))
      Cbd (Dk + 1)
      (fun _ => ⟨0, Nat.zero_le _, rfl⟩)
      (fun x _ ⟨j, hj, hst_eq⟩ => by
        subst hst_eq
        have hq_le := M.qCount_le x
        have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hx2 : x.length + 2 ≤ 2 * (x.length + 1) := by omega
        have hpow_j : 2 ^ j ≤ Ck * (x.length + 1) ^ M.logCoeff := by
          calc 2 ^ j
              ≤ 2 ^ (M.logCoeff * Nat.log2 (x.length + 2) + M.logConst) :=
                  Nat.pow_le_pow_right (by decide) (Nat.le_trans hj hq_le)
            _ ≤ 2 ^ M.logConst * (x.length + 2) ^ M.logCoeff := pow2_log_le_poly _ _ _
            _ ≤ 2 ^ M.logConst * (2 * (x.length + 1)) ^ M.logCoeff :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx2 _)
            _ = Ck * (x.length + 1) ^ M.logCoeff := by
                dsimp only [Ck]; rw [Nat.mul_pow]; ring
        have hq_lin : M.qCount x ≤ (M.logCoeff + M.logConst + 1) * (x.length + 1) := by
          have hlog : Nat.log2 (x.length + 2) ≤ x.length + 1 := by
            have hlt : Nat.log2 (x.length + 2) < x.length + 2 := log2_lt_self_of_pos (by omega)
            omega
          have h1 : M.logCoeff * Nat.log2 (x.length + 2) ≤ M.logCoeff * (x.length + 1) :=
            Nat.mul_le_mul_left _ hlog
          have h2 : M.logConst ≤ M.logConst * (x.length + 1) := Nat.le_mul_of_pos_right _ hn1
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        have hj_le_x : j ≤ (M.logCoeff + M.logConst + 1) * (x.length + 1) := Nat.le_trans hj hq_lin
        have hlen_w : (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen j)).length ≤
            2 ^ j * (2 * j + 1) :=
          encodeWordList_length_le_of_bound (2 ^ j) j (PNP.ConstructiveKarpLipton.wordsOfLen j)
            (by rw [PNP.ConstructiveKarpLipton.wordsOfLen_length])
            (fun w hw => by rw [(PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff j w).mp hw])
        have hlen_t : (encodeWordList (allTreePrefixes j)).length ≤ 2 ^ j * (2 * j + 1) := by
          have hall_le : ∀ (m : Nat) (w : Word), w ∈ allTreePrefixes m → w.length ≤ m := by
            intro m
            induction m with
            | zero => intro w hw; cases hw
            | succ m ihm =>
                intro w hw
                simp only [allTreePrefixes, List.mem_append] at hw
                rcases hw with hw1 | hw2
                · exact Nat.le_succ_of_le (ihm w hw1)
                · rw [(PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff m w).mp hw2]; omega
          exact encodeWordList_length_le_of_bound (2 ^ j) j (allTreePrefixes j)
            (by rw [allTreePrefixes_length]; exact Nat.sub_le _ _) (hall_le j)
        have hprod : 2 ^ j * (2 * j + 1) ≤
            (Ck * (2 * (M.logCoeff + M.logConst + 1) + 1)) * (x.length + 1) ^ (Dk + 1) := by
          have h2j : 2 * j + 1 ≤ (2 * (M.logCoeff + M.logConst + 1) + 1) * (x.length + 1) := by
            have h2 := Nat.mul_le_mul_left 2 hj_le_x
            have h2' : 2 * j ≤ (2 * (M.logCoeff + M.logConst + 1)) * (x.length + 1) := by
              simpa [Nat.mul_assoc] using h2
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have h1 := Nat.mul_le_mul hpow_j h2j
          have heq : (Ck * (x.length + 1) ^ M.logCoeff) *
              ((2 * (M.logCoeff + M.logConst + 1) + 1) * (x.length + 1)) =
              (Ck * (2 * (M.logCoeff + M.logConst + 1) + 1)) * (x.length + 1) ^ Dk := by
            dsimp only [Dk]; rw [Nat.pow_succ]; ring
          have hDk_le : (x.length + 1) ^ Dk ≤ (x.length + 1) ^ (Dk + 1) :=
            Nat.pow_le_pow_right hn1 (Nat.le_succ Dk)
          exact Nat.le_trans (heq ▸ h1) (Nat.mul_le_mul_left _ hDk_le)
        have h1_pow : 1 ≤ (x.length + 1) ^ (Dk + 1) := Nat.pow_pos hn1
        have hx_pow : x.length + 1 ≤ (x.length + 1) ^ (Dk + 1) := by
          simpa using Nat.pow_le_pow_right hn1 (show 1 ≤ Dk + 1 by omega)
        have hrem_le : ((unaryWord (M.qCount x)).drop j).length ≤
            (M.logCoeff + M.logConst + 1) * (x.length + 1) ^ (Dk + 1) := by
          rw [List.length_drop, unaryWord_length]
          exact Nat.le_trans (Nat.sub_le _ _)
            (Nat.le_trans hq_lin (Nat.mul_le_mul_left _ hx_pow))
        have hst_bd : (pairWord ((unaryWord (M.qCount x)).drop j)
            (pairWord (encodeWordList (allTreePrefixes j))
              (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen j)))).length ≤
            Cbd * (x.length + 1) ^ (Dk + 1) := by
          rw [pairWord_length, pairWord_length]
          have h3 : 2 * (encodeWordList (allTreePrefixes j)).length +
              (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen j)).length ≤
              (3 * (Ck * (2 * (M.logCoeff + M.logConst + 1) + 1))) * (x.length + 1) ^ (Dk + 1) := by
            calc 2 * (encodeWordList (allTreePrefixes j)).length +
                (encodeWordList (PNP.ConstructiveKarpLipton.wordsOfLen j)).length
                ≤ 3 * (2 ^ j * (2 * j + 1)) := by omega
              _ ≤ 3 * ((Ck * (2 * (M.logCoeff + M.logConst + 1) + 1)) * (x.length + 1) ^ (Dk + 1)) :=
                    Nat.mul_le_mul_left 3 hprod
              _ = (3 * (Ck * (2 * (M.logCoeff + M.logConst + 1) + 1))) * (x.length + 1) ^ (Dk + 1) := by ring
          have hCbd : 2 * (M.logCoeff + M.logConst + 1) +
              3 * (Ck * (2 * (M.logCoeff + M.logConst + 1) + 1)) + 2 ≤ Cbd := by
            dsimp only [Cbd]; nlinarith
          have hmul_bd := Nat.mul_le_mul_right ((x.length + 1) ^ (Dk + 1)) hCbd
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at hmul_bd
          omega
        refine ⟨hst_bd, ?_⟩
        by_cases hjlt : j < M.qCount x
        · have hcons : (unaryWord (M.qCount x)).drop j =
              true :: (unaryWord (M.qCount x)).drop (j + 1) := by
            simp only [unaryWord, List.drop_replicate]
            rw [show M.qCount x - j = (M.qCount x - (j + 1)) + 1 by omega, List.replicate_succ]
          refine ⟨j + 1, hjlt, ?_⟩
          change allTreePrefixesStepW _ = _
          rw [hcons]
          simp only [allTreePrefixesStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, appendWordListW_encodeWordList,
            expandLayerW_wordsOfLen]
          rfl
        · have hnil : (unaryWord (M.qCount x)).drop j = [] :=
            List.drop_eq_nil_iff.mpr (by rw [unaryWord_length]; omega)
          exact ⟨j, hj, by rw [hnil]; simp [allTreePrefixesStepW]⟩)
    exact (core_fst_of (core_snd_of hloop)).of_eq fun x => by
      dsimp only [allTreePrefixesW]
  rcases M.nextQuery_poly with ⟨wnq⟩
  have hnq' : CorePolyTimeFn M.nextQuery := ⟨wnq⟩
  have hgen_poly : CorePolyTimeFn (fun p =>
      mapWordListW (fun h x => M.nextQuery (pairWord x h))
        (allTreePrefixesW (unaryWord (M.qCount (fstWord p)))) (fstWord p)) := by
    have htree_p := core_comp htree_poly core_fst
    rcases htree_p with ⟨wt⟩
    refine core_mapWordListW ⟨wt⟩ core_fst
      (core_comp hnq' (core_pair core_snd core_fst))
      (wnq.coeff * (2 + wt.coeff + 2) ^ wnq.deg) (max 1 wt.deg * wnq.deg)
      (fun u h hh => ?_)
    have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hD1 : 1 ≤ (u.length + 1) ^ max 1 wt.deg := Nat.pow_pos hn
    have hu1 : u.length + 1 ≤ (u.length + 1) ^ max 1 wt.deg := by
      simpa using Nat.pow_le_pow_right hn (le_max_left 1 wt.deg)
    have hwt1 : (u.length + 1) ^ wt.deg ≤ (u.length + 1) ^ max 1 wt.deg :=
      Nat.pow_le_pow_right hn (le_max_right 1 wt.deg)
    have hlen_p : (pairWord (fstWord u) h).length + 1 ≤
        (2 + wt.coeff + 2) * (u.length + 1) ^ max 1 wt.deg := by
      have hf := fstWord_length_le u
      have ht_le := wt.len_le u
      have hwt_le : h.length ≤ wt.coeff * (u.length + 1) ^ max 1 wt.deg :=
        Nat.le_trans hh (Nat.le_trans ht_le (Nat.mul_le_mul_left _ hwt1))
      rw [pairWord_length, Nat.add_mul, Nat.add_mul]
      omega
    calc (M.nextQuery (pairWord (fstWord u) h)).length
        ≤ wnq.coeff * ((pairWord (fstWord u) h).length + 1) ^ wnq.deg := wnq.len_le _
      _ ≤ wnq.coeff * ((2 + wt.coeff + 2) * (u.length + 1) ^ max 1 wt.deg) ^ wnq.deg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_p _)
      _ = (wnq.coeff * (2 + wt.coeff + 2) ^ wnq.deg) * (u.length + 1) ^ (max 1 wt.deg * wnq.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  let M1 : MultiRoundParallelMachine 1 :=
    { roundQueryGen := fun _ p =>
        mapWordListW (fun h x => M.nextQuery (pairWord x h))
          (allTreePrefixesW (unaryWord (M.qCount (fstWord p)))) (fstWord p)
      roundQueryGen_poly := fun _ => hgen_poly
      decideOut := fun p => M.decideOut (pairWord (fstWord p) (adaptiveWalkHistW M p))
      decideOut_poly := core_comp M.decideOut_poly (core_pair core_fst (core_adaptiveWalkHistW M)) }
  refine ⟨M1, fun x => ?_⟩
  set k := M.qCount x
  set ans := (allTreePrefixes k).map fun h => A (M.nextQuery (pairWord x h))
  have hhist1 : execHistory M1 A x 1 (Nat.le_refl 1) = [ans] := by
    simp [execHistory, encodeWordList, M1, allTreePrefixesW_eq, List.map_map, Function.comp_def, ans]
    rfl
  have hwalk_inv : ∀ j : Nat, j ≤ k →
      ∃ idx : Nat, idx < 2 ^ j ∧
        (PNP.ConstructiveKarpLipton.wordsOfLen j).getD idx [] = runAdaptiveSteps M A x j ∧
        Nat.repeat (fun st => adaptiveWalkStepW st ans) j (pairWord (unaryWord k) (pairWord [] [])) =
          pairWord ((unaryWord k).drop j)
            (pairWord (runAdaptiveSteps M A x j) (unaryWord (2 ^ j - 1 + idx))) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨0, by decide, rfl, by simp [runAdaptiveSteps, unaryWord, Nat.repeat]⟩
    | succ j ih =>
        intro hj
        obtain ⟨idx, hidx, hword, hrep⟩ := ih (by omega)
        have hjlt : j < k := hj
        have hpos_2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        have hnode_lt : 2 ^ j - 1 + idx < (allTreePrefixes k).length := by
          rw [allTreePrefixes_length]
          have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hj
          rw [Nat.pow_succ] at this; omega
        have hnode_eq : (allTreePrefixes k).getD (2 ^ j - 1 + idx) [] = runAdaptiveSteps M A x j := by
          rw [allTreePrefixes_getElem_of_lt k j idx hjlt hidx, hword]
        have hbit : getBitUnaryW ans (unaryWord (2 ^ j - 1 + idx)) =
            A (M.nextQuery (pairWord x (runAdaptiveSteps M A x j))) := by
          rw [getBitUnaryW_eq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [ans] using hnode_lt), Option.getD_some]
          simp only [ans, List.getElem_map]
          let atp := allTreePrefixes k
          have hg : atp[2 ^ j - 1 + idx]'hnode_lt = atp.getD (2 ^ j - 1 + idx) [] := by
            simp [atp, List.getD_eq_getElem?_getD, hnode_lt]
          change A (M.nextQuery (pairWord x (atp[2 ^ j - 1 + idx]'hnode_lt))) = _
          rw [hg, hnode_eq]
        set b := A (M.nextQuery (pairWord x (runAdaptiveSteps M A x j)))
        have hcons : (unaryWord k).drop j = true :: (unaryWord k).drop (j + 1) := by
          simp only [unaryWord, List.drop_replicate]
          rw [show k - j = (k - (j + 1)) + 1 by omega, List.replicate_succ]
        have hstep_eq : Nat.repeat (fun st => adaptiveWalkStepW st ans) (j + 1)
              (pairWord (unaryWord k) (pairWord [] [])) =
            pairWord ((unaryWord k).drop (j + 1))
              (pairWord (runAdaptiveSteps M A x (j + 1))
                (unaryWord (2 ^ (j + 1) - 1 + (2 * idx + if b then 1 else 0)))) := by
          change adaptiveWalkStepW (Nat.repeat _ j _) ans = _
          rw [hrep, hcons]
          simp only [adaptiveWalkStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, hbit]
          congr 1; congr 1
          have happ : ∀ a : Nat, unaryWord a ++ unaryWord a = unaryWord (2 * a) := fun a => by
            simp only [unaryWord, ← List.replicate_add]; congr 1; omega
          have hcons1 : ∀ a : Nat, true :: unaryWord a = unaryWord (a + 1) := fun a => by
            simp [unaryWord, List.replicate_succ]
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, happ, hcons1, Nat.add_zero]
              congr 1; rw [Nat.pow_succ]; omega
          | true =>
              simp only [↓reduceIte, happ, hcons1]
              congr 1; rw [Nat.pow_succ]; omega
        have hchild := wordsOfLen_getElem_append j idx hidx
        refine ⟨2 * idx + if b then 1 else 0, ?_, ?_, hstep_eq⟩
        · cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [Nat.pow_succ]; omega
          | true => simp only [↓reduceIte]; rw [Nat.pow_succ]; omega
        · cases hb_eq : b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hchild.1, hword]
              simp [runAdaptiveSteps, b, hb_eq]
          | true =>
              simp only [↓reduceIte, hchild.2, hword]
              simp [runAdaptiveSteps, b, hb_eq]
  obtain ⟨_, _, _, hfinal⟩ := hwalk_inv k (Nat.le_refl k)
  unfold MultiRoundParallelMachine.eval
  rw [hhist1]
  dsimp only [M1, adaptiveWalkHistW]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hget0 : getElemUnaryW (encodeWordList [ans]) [] = ans := by
    have := getElemUnaryW_encodeWordList [ans] 0
    simpa [unaryWord] using this
  rw [hget0, unaryWord_length, hfinal, sndWord_pairWord, fstWord_pairWord]
  exact hM x

/-- Unary `Nat.log2 n` step function (`pairWord cur cnt`), halving `cur` until `cur.length ≤ 1`. -/
def log2UnaryStepW (st : Word) : Word :=
  let cur := fstWord st; let cnt := sndWord st
  if cur.tail.isEmpty then st else pairWord (halfUnaryW cur) (true :: cnt)

/-- Compute `unaryWord (Nat.log2 w.length)` in `CorePolyTimeFn`. -/
def log2UnaryW (w : Word) : Word :=
  sndWord (Nat.repeat log2UnaryStepW w.length (pairWord w []))

/-- `log2UnaryW w = unaryWord (Nat.log2 w.length)` (length form via `Nat.log2`). -/
theorem log2UnaryW_eq (w : Word) : log2UnaryW w = unaryWord (Nat.log2 w.length) := by
  have hshift : ∀ (t : Nat) (u acc : Word),
      Nat.repeat log2UnaryStepW t (pairWord u acc) =
        pairWord (fstWord (Nat.repeat log2UnaryStepW t (pairWord u [])))
          (sndWord (Nat.repeat log2UnaryStepW t (pairWord u [])) ++ acc) := by
    intro t
    induction t with
    | zero => intro u acc; simp [Nat.repeat]
    | succ t ih =>
        intro u acc
        change log2UnaryStepW (Nat.repeat log2UnaryStepW t (pairWord u acc)) = _
        rw [ih u acc]
        set st0 := Nat.repeat log2UnaryStepW t (pairWord u [])
        change log2UnaryStepW (pairWord (fstWord st0) (sndWord st0 ++ acc)) =
          pairWord (fstWord (log2UnaryStepW st0)) (sndWord (log2UnaryStepW st0) ++ acc)
        dsimp only [log2UnaryStepW]
        simp only [fstWord_pairWord, sndWord_pairWord]
        split_ifs <;> simp
  have hrep : ∀ (n : Nat) (k : Nat) (u : Word), u.length = n → n ≤ k + 1 →
      sndWord (Nat.repeat log2UnaryStepW k (pairWord u [])) = unaryWord (Nat.log2 n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro k u hu hle
        by_cases hn2 : n < 2
        · have hlog0 : Nat.log2 n = 0 := log2_eq_zero_of_lt_two hn2
          rw [hlog0]
          have htail : u.tail.isEmpty = true := by
            cases u with
            | nil => rfl
            | cons _ ws =>
                simp only [List.length_cons] at hu
                have : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
                simp [this]
          have hfix : ∀ t : Nat, Nat.repeat log2UnaryStepW t (pairWord u []) = pairWord u [] := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
                change log2UnaryStepW (Nat.repeat log2UnaryStepW t (pairWord u [])) = _
                rw [iht]; simp [log2UnaryStepW, htail]
          rw [hfix k, sndWord_pairWord]; rfl
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hrep_inner : ∀ (t : Nat) (st : Word),
              Nat.repeat log2UnaryStepW (t + 1) st =
                Nat.repeat log2UnaryStepW t (log2UnaryStepW st) := by
            intro t
            induction t with
            | zero => intro st; rfl
            | succ t iht =>
                intro st
                change log2UnaryStepW (Nat.repeat log2UnaryStepW (t + 1) st) = _
                rw [iht st]; rfl
          have htail : u.tail.isEmpty = false := by
            cases u with
            | nil => simp at hu; omega
            | cons _ ws =>
                cases ws with
                | nil => simp at hu; omega
                | cons _ _ => rfl
          rw [hrep_inner, show log2UnaryStepW (pairWord u []) = pairWord (halfUnaryW u) [true] by
            simp [log2UnaryStepW, htail]]
          rw [hshift k' (halfUnaryW u) [true], sndWord_pairWord]
          have hhalf_len : (halfUnaryW u).length = n / 2 := by
            simp [halfUnaryW, unaryWord_length, hu]
          have ih' := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) k' (halfUnaryW u)
            hhalf_len (by omega)
          rw [ih']
          have hge2 : 2 ≤ n := by omega
          conv_rhs => rw [Nat.log2_def]
          simp only [hge2, ↓reduceIte, unaryWord, List.replicate_succ']
  unfold log2UnaryW
  exact hrep w.length w.length w rfl (by omega)

/-- `log2UnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_log2UnaryW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => log2UnaryW (f u)) := by
  rcases hf with ⟨wf⟩
  have hst := core_fst_of core_snd
  have hcur := core_fst_of hst
  have hcnt := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => log2UnaryStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of (core_tailW_of hcur)) hst
      (core_pair (core_halfUnaryW hcur) (core_consBit_of hcnt true))).of_eq fun _ => rfl
  have hloop := @core_loopN_bounded f (fun u => pairWord (f u) []) (fun st _ => log2UnaryStepW st)
    ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u st => ∃ cur cnt : Word, st = pairWord cur cnt ∧
      cur.length + cnt.length ≤ (f u).length)
    (2 * wf.coeff + 1) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ ⟨cur, cnt, hst_eq, hlen⟩ => by
      subst hst_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos hn
      have hwf := wf.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      change ∃ cur' cnt', log2UnaryStepW (pairWord cur cnt) = pairWord cur' cnt' ∧ _
      dsimp only [log2UnaryStepW]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with ht
      · exact ⟨cur, cnt, rfl, hlen⟩
      · refine ⟨halfUnaryW cur, true :: cnt, rfl, ?_⟩
        have hcur2 : 2 ≤ cur.length := by
          cases cur with
          | nil => simp at ht
          | cons _ ws => cases ws with | nil => simp at ht | cons _ _ => simp
        simp only [halfUnaryW, unaryWord_length, List.length_cons]
        omega)
  exact core_snd_of hloop

/-- Single binary-search update step on `pairWord loU hiU` given oracle bit `b`. -/
def binSearchStepW (st : Word) (b : Bool) : Word :=
  let lo := fstWord st; let hi := sndWord st
  let mid := lo ++ halfUnaryW (dropUnaryW lo hi)
  if b then pairWord mid hi else pairWord lo mid

/-- Run binary search over answer bits `hist` starting at `(lo = 0, hi = m + 1)`. -/
def binSearchRunW (mU hist : Word) : Word :=
  hist.foldl binSearchStepW (pairWord [] (true :: mU))

private theorem foldl_binSearchRunW (cStar m K : Nat) (hc : cStar ≤ m) (hK : m + 1 ≤ 2 ^ K) :
    ∀ (hist : Word), hist.length ≤ K →
      (∀ (i : Nat) (hi : i < hist.length),
        let st := (hist.take i).foldl binSearchStepW (pairWord [] (true :: unaryWord m))
        let mid := (fstWord st).length + ((sndWord st).length - (fstWord st).length) / 2
        hist[i] = decide (mid ≤ cStar)) →
      let st := hist.foldl binSearchStepW (pairWord [] (true :: unaryWord m))
      isPairWord st = true ∧
      (fstWord st).length ≤ cStar ∧
      cStar < (sndWord st).length ∧
      (sndWord st).length - (fstWord st).length ≤ 2 ^ (K - hist.length) := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil =>
      intro _ _
      simp only [List.foldl_nil, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        List.length_nil, List.length_cons, unaryWord_length, Nat.sub_zero, Nat.zero_le, true_and]
      exact ⟨by omega, hK⟩
  | append_singleton hs b ih =>
      intro hlen hstep
      have hlen_hs : hs.length ≤ K := by simp at hlen; omega
      have hstep_hs : ∀ (i : Nat) (hi : i < hs.length),
          let st := (hs.take i).foldl binSearchStepW (pairWord [] (true :: unaryWord m))
          let mid := (fstWord st).length + ((sndWord st).length - (fstWord st).length) / 2
          hs[i] = decide (mid ≤ cStar) := by
        intro i hi
        have h := hstep i (by simp; omega)
        have ht : (hs ++ [b]).take i = hs.take i := List.take_append_of_le_length (by omega)
        rw [ht, List.getElem_append_left hi] at h
        exact h
      obtain ⟨_, hlo, hhi, hdiff⟩ := ih hlen_hs hstep_hs
      have hb_eq : b = decide
          ((fstWord (hs.foldl binSearchStepW (pairWord [] (true :: unaryWord m)))).length +
            ((sndWord (hs.foldl binSearchStepW (pairWord [] (true :: unaryWord m)))).length -
              (fstWord (hs.foldl binSearchStepW (pairWord [] (true :: unaryWord m)))).length) / 2 ≤
            cStar) := by
        have h := hstep hs.length (by simp)
        have ht : (hs ++ [b]).take hs.length = hs := List.take_left
        rw [ht] at h
        simpa using h
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := hs.foldl binSearchStepW (pairWord [] (true :: unaryWord m))
      set lo := (fstWord st).length
      set hi := (sndWord st).length
      have hmid_len : (fstWord st ++ halfUnaryW (dropUnaryW (fstWord st) (sndWord st))).length =
          lo + (hi - lo) / 2 := by
        simp [halfUnaryW, dropUnaryW_eq_drop, unaryWord_length, lo, hi]
      have hpow_split : 2 ^ (K - hs.length) = 2 * 2 ^ (K - (hs.length + 1)) := by
        have hlt : hs.length < K := by simp at hlen; omega
        have heq : K - hs.length = (K - (hs.length + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; ring
      have hdiff' : hi - lo ≤ 2 * 2 ^ (K - (hs.length + 1)) := hpow_split ▸ hdiff
      dsimp only [binSearchStepW]
      rw [hb_eq]
      by_cases hm : lo + (hi - lo) / 2 ≤ cStar
      · simp only [hm, decide_true, ↓reduceIte, isPairWord_pairWord, fstWord_pairWord,
          sndWord_pairWord, hmid_len, List.length_append, List.length_singleton, true_and]
        exact ⟨hhi, by omega⟩
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, isPairWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, hmid_len, List.length_append, List.length_singleton,
          true_and]
        exact ⟨hlo, by omega, by omega⟩

/-- **Direction 2 (`P_{||1}^{NP} ⊆ P^{NP[O(log n)]}`):** Every 1-round parallel `NP` machine
reduces to `Nat.log2 (m(x) + 1) + 2 = O(log |x|)` adaptive queries to a single `NP` oracle
(binary search for the true census `c*`, followed by 1 acceptance query `Acc_{c*}`). -/
theorem oneRoundParallelNP_subset_inLogAdaptiveNP {L : Word → Bool}
    (hL : InMultiRoundParallelNP 1 L) : InLogAdaptiveNP L := by
  rcases hL with ⟨A, hA, M, hM⟩
  obtain ⟨verA, cw, kw, hverA, hcompA, hsoundA⟩ := inNP_has_core_verifier hA
  let qs1W (x : Word) : Word := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
  have hqs1_poly : CorePolyTimeFn qs1W :=
    core_comp (M.roundQueryGen_poly ⟨0, by decide⟩) (core_pair core_id (core_const []))
  rcases hqs1_poly with ⟨wq1⟩
  have hqs1_poly' : CorePolyTimeFn qs1W := ⟨wq1⟩
  -- Define the combined NP oracle `B`:
  -- tag `[false]`: `pairWord [false] (pairWord x cU)` asks `cU.length ≤ countYes A (decodeWordList (qs1W x))`.
  -- tag `[true]`:  `pairWord [true]  (pairWord x cU)` asks `∃ valid W of size cU.length` with
  --                `M.decideOut (pairWord x (encodeWordList [charVecW ...])) = true`.
  let verB (q W : Word) : Bool :=
    isPairWord q && isPairWord (sndWord q) &&
      let tag := fstWord q
      let x := fstWord (sndWord q)
      let cU := sndWord (sndWord q)
      let qsW := qs1W x
      if tag == [false] then
        verifyWitnessBatchW verA qsW cU W
      else if tag == [true] then
        verifyWitnessBatchW verA qsW cU W &&
          M.decideOut (pairWord x
            (pairWord (charVecW (countWordListW qsW) (extractWitIdxsW W)) []))
      else false
  have hverB_poly : CorePolyTimeFn (fun p => [verB (fstWord p) (sndWord p)]) := by
    have hq := core_fst
    have hW := core_snd
    have htag := core_fst_of hq
    have hsnd := core_snd_of hq
    have hx := core_fst_of hsnd
    have hcU := core_snd_of hsnd
    have hqsW := core_comp hqs1_poly' hx
    have hvb := core_verifyWitnessBatchW hverA hqsW hcU hW
    have hcv := core_charVecW (core_countWordListW hqsW) (core_extractWitIdxsW hW)
    have hdec := core_comp M.decideOut_poly (core_pair hx (core_pair hcv (core_const [])))
    have hbr : CorePolyTimeFn (fun p =>
        [let tag := fstWord (fstWord p)
         let x := fstWord (sndWord (fstWord p))
         let cU := sndWord (sndWord (fstWord p))
         let qsW := qs1W x
         if tag == [false] then
           verifyWitnessBatchW verA qsW cU (sndWord p)
         else if tag == [true] then
           verifyWitnessBatchW verA qsW cU (sndWord p) &&
             M.decideOut (pairWord x
               (pairWord (charVecW (countWordListW qsW) (extractWitIdxsW (sndWord p))) []))
         else false]) :=
      (core_iteBool (core_eq htag (core_const [false])) hvb
        (core_iteBool (core_eq htag (core_const [true])) (core_andBool hvb hdec) (core_const [false]))).of_eq
        fun p => by dsimp only; split_ifs <;> rfl
    exact (core_andBool (core_andBool (core_isPairWord hq) (core_isPairWord hsnd)) hbr).of_eq
      fun p => by dsimp only [verB]
  let CwB := (2 * cw + 7) * (wq1.coeff + 1) ^ (kw + 2)
  let KwB := wq1.deg * (kw + 2)
  let B' (q : Word) : Bool :=
    @decide (∃ W : Word, W.length ≤ CwB * (q.length + 1) ^ KwB ∧ verB q W = true) (Classical.dec _)
  have hB'_inNP : InNP B' :=
    core_polyVerifier_implies_inNP verB CwB KwB hverB_poly fun q => by
      dsimp only [B']; exact @decide_eq_true_iff _ (Classical.dec _)
  have hW_bound : ∀ (q : Word) (c : Nat),
      let x := fstWord (sndWord q)
      c ≤ (decodeWordList (qs1W x)).length →
      c * (4 * (qs1W x).length + 2 * (cw * ((qs1W x).length + 1) ^ kw) + 3) ≤
        CwB * (q.length + 1) ^ KwB := by
    intro q c x hc
    have hx_le : x.length ≤ q.length := Nat.le_trans (fstWord_length_le _) (sndWord_length_le q)
    have hqs_le : (qs1W x).length ≤ wq1.coeff * (q.length + 1) ^ wq1.deg :=
      Nat.le_trans (wq1.len_le x)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx_le 1) _))
    have hqs1_le : (qs1W x).length + 1 ≤ (wq1.coeff + 1) * (q.length + 1) ^ wq1.deg := by
      have h1 : 1 ≤ (q.length + 1) ^ wq1.deg := Nat.pow_pos (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hc_le : c ≤ (qs1W x).length := Nat.le_trans hc (length_decodeWordList_le _)
    have h1_kw : 1 ≤ ((qs1W x).length + 1) ^ kw := Nat.pow_pos (Nat.succ_pos _)
    have hpow_kw : ((qs1W x).length + 1) ^ kw ≤ ((qs1W x).length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ kw)
    have hlin_kw : (qs1W x).length + 1 ≤ ((qs1W x).length + 1) ^ (kw + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left 1 kw)
    have hinner : 4 * (qs1W x).length + 2 * (cw * ((qs1W x).length + 1) ^ kw) + 3 ≤
        (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 1) := by
      have h2cw : 2 * (cw * ((qs1W x).length + 1) ^ kw) ≤
          (2 * cw) * ((qs1W x).length + 1) ^ (kw + 1) := by
        calc 2 * (cw * ((qs1W x).length + 1) ^ kw)
            = (2 * cw) * ((qs1W x).length + 1) ^ kw := by ring
          _ ≤ (2 * cw) * ((qs1W x).length + 1) ^ (kw + 1) := Nat.mul_le_mul_left _ hpow_kw
      rw [Nat.add_mul]; omega
    calc c * (4 * (qs1W x).length + 2 * (cw * ((qs1W x).length + 1) ^ kw) + 3)
        ≤ ((qs1W x).length + 1) * ((2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 1)) :=
            Nat.mul_le_mul (by omega) hinner
      _ = (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) := by rw [Nat.pow_succ]; ring
      _ ≤ (2 * cw + 7) * ((wq1.coeff + 1) * (q.length + 1) ^ wq1.deg) ^ (kw + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqs1_le _)
      _ = CwB * (q.length + 1) ^ KwB := by
            dsimp only [CwB, KwB]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  have hB'_census : ∀ (x cU : Word),
      B' (pairWord [false] (pairWord x cU)) =
        decide (cU.length ≤ countYes A (decodeWordList (qs1W x))) := by
    intro x cU
    apply Bool.eq_iff_iff.mpr
    dsimp only [B']
    rw [@decide_eq_true_iff _ (Classical.dec _), decide_eq_true_iff]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [verB, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
        ↓reduceIte, Bool.true_and] at hW
      exact (verifyWitnessBatchW_sound hsoundA (qs1W x) cU W hW).2.2.2
    · intro hcnt
      obtain ⟨W, hW_le, hW_ok⟩ := exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cU.length hcnt
      have hW_ok' : verifyWitnessBatchW verA (qs1W x) cU W = true := by
        rw [verifyWitnessBatchW_iff] at hW_ok ⊢
        simpa [unaryWord_length] using hW_ok
      refine ⟨W, Nat.le_trans hW_le ?_, ?_⟩
      · have hbd := hW_bound (pairWord [false] (pairWord x cU)) cU.length
          (by simpa [fstWord_pairWord, sndWord_pairWord] using Nat.le_trans hcnt (countYes_le_length A _))
        simpa [fstWord_pairWord, sndWord_pairWord] using hbd
      · simp [verB, isPairWord_pairWord, hW_ok']
  have hB'_acc : ∀ (x cU : Word),
      cU.length = countYes A (decodeWordList (qs1W x)) →
      B' (pairWord [true] (pairWord x cU)) = M.eval A x := by
    intro x cU hcU
    apply Bool.eq_iff_iff.mpr
    dsimp only [B']
    rw [@decide_eq_true_iff _ (Classical.dec _)]
    have hhist1 : execHistory M A x 1 (Nat.le_refl 1) = [(decodeWordList (qs1W x)).map A] := rfl
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [verB, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true] == [false]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at hW
      have hcv := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) cU W hcU hW.1
      rw [hcv] at hW
      unfold MultiRoundParallelMachine.eval
      rw [hhist1]
      exact hW.2
    · intro hMeval
      obtain ⟨W, hW_le, hW_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cU.length (by omega)
      have hW_ok' : verifyWitnessBatchW verA (qs1W x) cU W = true := by
        rw [verifyWitnessBatchW_iff] at hW_ok ⊢
        simpa [unaryWord_length] using hW_ok
      have hcv := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) cU W hcU hW_ok'
      refine ⟨W, Nat.le_trans hW_le ?_, ?_⟩
      · have hbd := hW_bound (pairWord [true] (pairWord x cU)) cU.length
          (by simpa [fstWord_pairWord, sndWord_pairWord, hcU] using countYes_le_length A (decodeWordList (qs1W x)))
        simpa [fstWord_pairWord, sndWord_pairWord] using hbd
      · simp only [verB, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          show ([true] == [false]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
        refine ⟨hW_ok', ?_⟩
        rw [hcv]
        unfold MultiRoundParallelMachine.eval at hMeval
        rw [hhist1] at hMeval
        exact hMeval
  -- Now construct the `O(log n)` adaptive binary-search machine querying `B'`.
  let mU (x : Word) : Word := countWordListW (qs1W x)
  let kSearch (x : Word) : Nat := Nat.log2 ((decodeWordList (qs1W x)).length + 1) + 1
  have hmU_poly : CorePolyTimeFn mU := core_countWordListW hqs1_poly'
  have hkSearch_poly : CorePolyTimeFn (fun x => unaryWord (kSearch x)) :=
    (core_consBit_of (core_log2UnaryW (core_consBit_of hmU_poly true)) true).of_eq fun x => by
      rw [log2UnaryW_eq]
      simp [mU, countWordListW_eq, unaryWord, List.replicate_succ, kSearch]
  have hbinRun_poly : CorePolyTimeFn (fun p => binSearchRunW (mU (fstWord p)) (sndWord p)) := by
    have hm_p := core_comp hmU_poly core_fst
    rcases hm_p with ⟨wm⟩
    have hst := core_fst_of core_snd
    have hlo := core_fst_of hst
    have hhi := core_snd_of hst
    have hmid := core_append hlo (core_halfUnaryW (core_dropUnaryW hlo hhi))
    have hstep : CorePolyTimeFn (fun q =>
        binSearchStepW (fstWord (sndWord q)) ((fstWord q).headD false)) :=
      (core_iteBool (core_headD_false core_fst) (core_pair hmid hhi) (core_pair hlo hmid)).of_eq
        fun q => by dsimp only [binSearchStepW]
    exact core_loopBits_bounded core_snd (core_pair (core_const []) (core_consBit_of ⟨wm⟩ true))
      hstep
      (fun p st => ∃ lo hi : Word, st = pairWord lo hi ∧
        lo.length ≤ (mU (fstWord p)).length + 1 ∧ hi.length ≤ (mU (fstWord p)).length + 1)
      (3 * wm.coeff + 5) wm.deg
      (fun p => ⟨[], true :: mU (fstWord p), rfl, Nat.zero_le _, by simp⟩)
      (fun p b _ ⟨lo, hi, hst_eq, hlo_le, hhi_le⟩ => by
        subst hst_eq
        have hn : 1 ≤ p.length + 1 := Nat.succ_pos _
        have h1 : 1 ≤ (p.length + 1) ^ wm.deg := Nat.pow_pos hn
        have hwm := wm.len_le p
        have hst_bd : (pairWord lo hi).length ≤ (3 * wm.coeff + 5) * (p.length + 1) ^ wm.deg := by
          rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
        refine ⟨hst_bd, ?_⟩
        set mid := lo ++ halfUnaryW (dropUnaryW lo hi)
        have hmid_le : mid.length ≤ (mU (fstWord p)).length + 1 := by
          simp only [mid, List.length_append, halfUnaryW, dropUnaryW_eq_drop, unaryWord_length,
            List.length_drop]
          omega
        cases b with
        | true => exact ⟨mid, hi, by simp [binSearchStepW, mid], hmid_le, hhi_le⟩
        | false => exact ⟨lo, mid, by simp [binSearchStepW, mid], hlo_le, hmid_le⟩)
  let logC := wq1.deg
  let logD := Nat.log2 (wq1.coeff + 1) + wq1.deg + 4
  have hlog_bound : ∀ x : Word, kSearch x + 1 ≤ logC * Nat.log2 (x.length + 2) + logD := by
    intro x
    have hml : (decodeWordList (qs1W x)).length + 1 ≤ (wq1.coeff + 1) * (x.length + 2) ^ wq1.deg := by
      have h1 := Nat.le_trans (length_decodeWordList_le (qs1W x)) (wq1.len_le x)
      have h2 : (x.length + 1) ^ wq1.deg ≤ (x.length + 2) ^ wq1.deg :=
        Nat.pow_le_pow_left (by omega) _
      have h3 : 1 ≤ (x.length + 2) ^ wq1.deg := Nat.pow_pos (by omega)
      have h4 : wq1.coeff * (x.length + 1) ^ wq1.deg ≤ wq1.coeff * (x.length + 2) ^ wq1.deg :=
        Nat.mul_le_mul_left _ h2
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (wq1.coeff + 1) * (x.length + 2) ^ wq1.deg <
        2 ^ (wq1.deg * Nat.log2 (x.length + 2) + (Nat.log2 (wq1.coeff + 1) + wq1.deg + 1)) := by
      have hc_lt : wq1.coeff + 1 < 2 ^ (Nat.log2 (wq1.coeff + 1) + 1) :=
        lt_pow_succ_log2 (wq1.coeff + 1)
      have hx_lt : x.length + 2 < 2 ^ (Nat.log2 (x.length + 2) + 1) :=
        lt_pow_succ_log2 (x.length + 2)
      have hxp : (x.length + 2) ^ wq1.deg ≤ (2 ^ (Nat.log2 (x.length + 2) + 1)) ^ wq1.deg :=
        Nat.pow_le_pow_left (Nat.le_of_lt hx_lt) _
      calc (wq1.coeff + 1) * (x.length + 2) ^ wq1.deg
          < 2 ^ (Nat.log2 (wq1.coeff + 1) + 1) * (2 ^ (Nat.log2 (x.length + 2) + 1)) ^ wq1.deg := by
              have hpos : 0 < (2 ^ (Nat.log2 (x.length + 2) + 1)) ^ wq1.deg :=
                Nat.pow_pos (Nat.pow_pos (by decide))
              calc (wq1.coeff + 1) * (x.length + 2) ^ wq1.deg
                  ≤ (wq1.coeff + 1) * (2 ^ (Nat.log2 (x.length + 2) + 1)) ^ wq1.deg :=
                      Nat.mul_le_mul_left _ hxp
                _ < 2 ^ (Nat.log2 (wq1.coeff + 1) + 1) * (2 ^ (Nat.log2 (x.length + 2) + 1)) ^ wq1.deg :=
                      Nat.mul_lt_mul_of_pos_right hc_lt hpos
        _ = 2 ^ (Nat.log2 (wq1.coeff + 1) + 1 + (Nat.log2 (x.length + 2) + 1) * wq1.deg) := by
              rw [← Nat.pow_mul, ← Nat.pow_add]
        _ = 2 ^ (wq1.deg * Nat.log2 (x.length + 2) + (Nat.log2 (wq1.coeff + 1) + wq1.deg + 1)) := by
              congr 1; ring
    have hlog_lt : Nat.log2 ((decodeWordList (qs1W x)).length + 1) <
        wq1.deg * Nat.log2 (x.length + 2) + (Nat.log2 (wq1.coeff + 1) + wq1.deg + 1) := by
      rw [Nat.log2_lt (by omega)]
      exact Nat.lt_of_le_of_lt hml hpow
    dsimp only [kSearch, logC, logD]
    omega
  let nextQ (p : Word) : Word :=
    let x := fstWord p
    let hist := sndWord p
    let st := binSearchRunW (mU x) hist
    let lo := fstWord st
    let hi := sndWord st
    if unaryLeW (true :: hist) (unaryWord (kSearch x)) then
      pairWord [false] (pairWord x (lo ++ halfUnaryW (dropUnaryW lo hi)))
    else
      pairWord [true] (pairWord x lo)
  have hnextQ_poly : CorePolyTimeFn nextQ := by
    have hlo := core_fst_of hbinRun_poly
    have hhi := core_snd_of hbinRun_poly
    have hmid := core_append hlo (core_halfUnaryW (core_dropUnaryW hlo hhi))
    have hcond := core_unaryLeW (core_consBit_of core_snd true) (core_comp hkSearch_poly core_fst)
    exact (core_iteBool hcond
      (core_pair (core_const [false]) (core_pair core_fst hmid))
      (core_pair (core_const [true]) (core_pair core_fst hlo))).of_eq fun _ => rfl
  let decOut (p : Word) : Bool :=
    getBitUnaryW (sndWord p) (unaryWord (kSearch (fstWord p)))
  have hdecOut_poly : CorePolyTimeFn (fun p => [decOut p]) :=
    (core_getBitUnaryW core_snd (core_comp hkSearch_poly core_fst)).of_eq fun _ => rfl
  let MA : LogAdaptiveOracleMachine :=
    { qCount := fun x => kSearch x + 1
      qCount_poly := (core_consBit_of hkSearch_poly true).of_eq fun x => by
        simp [unaryWord, List.replicate_succ]
      logCoeff := logC
      logConst := logD
      qCount_le := hlog_bound
      nextQuery := nextQ
      nextQuery_poly := hnextQ_poly
      decideOut := decOut
      decideOut_poly := hdecOut_poly }
  refine ⟨B', hB'_inNP, MA, fun x => ?_⟩
  set m := (decodeWordList (qs1W x)).length
  set cStar := countYes A (decodeWordList (qs1W x))
  set K := kSearch x
  have hK_pow : m + 1 ≤ 2 ^ K := Nat.le_of_lt (lt_pow_succ_log2 (m + 1))
  have hrun_len : ∀ t : Nat, (runAdaptiveSteps MA B' x t).length = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [runAdaptiveSteps, ih]
  have hrun_take : ∀ (t i : Nat), i ≤ t →
      (runAdaptiveSteps MA B' x t).take i = runAdaptiveSteps MA B' x i := by
    intro t
    induction t with
    | zero => intro i hi; have : i = 0 := Nat.eq_zero_of_le_zero hi; subst this; rfl
    | succ t ih =>
        intro i hi
        by_cases hit : i ≤ t
        · simp only [runAdaptiveSteps]
          rw [List.take_append_of_le_length (by rw [hrun_len]; exact hit)]
          exact ih i hit
        · have heq : i = t + 1 := by omega
          subst heq
          rw [List.take_of_length_le (by rw [hrun_len])]
  set runK := runAdaptiveSteps MA B' x K
  have hstep_bits : ∀ (i : Nat) (hi : i < runK.length),
      let st := (runK.take i).foldl binSearchStepW
        (pairWord [] (true :: unaryWord m))
      let mid := (fstWord st).length + ((sndWord st).length - (fstWord st).length) / 2
      runK[i] = decide (mid ≤ cStar) := by
    intro i hi
    have hiK : i < K := by dsimp only [runK] at hi; rwa [hrun_len] at hi
    have htake_eq : runK.take i = runAdaptiveSteps MA B' x i :=
      hrun_take K i (Nat.le_of_lt hiK)
    have hget_eq : runK[i] =
        B' (MA.nextQuery (pairWord x (runAdaptiveSteps MA B' x i))) := by
      have ht1 : runK.take (i + 1) = runAdaptiveSteps MA B' x (i + 1) :=
        hrun_take K (i + 1) hiK
      let tk := runK.take (i + 1)
      have h1 : tk[i]'(by dsimp only [tk]; rw [ht1, hrun_len]; omega) = runK[i] := List.getElem_take
      rw [← h1]
      dsimp only [tk]
      simp only [ht1, runAdaptiveSteps]
      rw [List.getElem_append_right (by rw [hrun_len])]
      simp [hrun_len]
    rw [hget_eq, htake_eq]
    dsimp only [MA, nextQ]
    rw [fstWord_pairWord, sndWord_pairWord, unaryLeW_eq_decide, List.length_cons,
      unaryWord_length, hrun_len]
    have hlt_dec : decide (i + 1 ≤ K) = true := decide_eq_true hiK
    rw [hlt_dec]
    simp only [↓reduceIte, hB'_census]
    have hmU_eq : mU x = unaryWord m := countWordListW_eq (qs1W x)
    rw [hmU_eq]
    congr 1
    simp only [binSearchRunW, List.length_append, halfUnaryW, dropUnaryW_eq_drop,
      unaryWord_length, List.length_drop, runK]
    rfl
  obtain ⟨_, hlo, hhi, hdiff⟩ := foldl_binSearchRunW cStar m K (countYes_le_length A _) hK_pow
    runK (by dsimp only [runK]; rw [hrun_len]) hstep_bits
  have hrunK_len : runK.length = K := hrun_len K
  rw [hrunK_len, Nat.sub_self, Nat.pow_zero] at hdiff
  have hlo_eq : (fstWord (runK.foldl binSearchStepW
      (pairWord [] (true :: unaryWord m)))).length = cStar := by omega
  unfold LogAdaptiveOracleMachine.eval
  dsimp only [MA, decOut]
  rw [fstWord_pairWord, sndWord_pairWord, runAdaptiveSteps, getBitUnaryW_eq,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_append, hrun_len]; simp), Option.getD_some,
    List.getElem_append_right (by rw [hrun_len])]
  simp only [hrun_len, Nat.sub_self, List.getElem_singleton]
  dsimp only [nextQ]
  rw [fstWord_pairWord, sndWord_pairWord, unaryLeW_eq_decide, List.length_cons,
    unaryWord_length, hrun_len, decide_eq_false (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmU_eq : mU x = unaryWord m := countWordListW_eq (qs1W x)
  rw [hmU_eq]
  change B' (pairWord [true] (pairWord x
    (fstWord (runK.foldl binSearchStepW (pairWord [] (true :: unaryWord m)))))) = L x
  rw [hB'_acc x _ hlo_eq, hM x]

/-- **Buss–Hay (1991) `O(log n)`-Adaptive Equivalence (`P_{||1}^{NP} = P^{NP[O(log n)]}`):**
A language is decided by 1 round of parallel `NP` queries iff it is decided by `O(log n)`
adaptive `NP` queries. -/
theorem oneRoundParallelNP_iff_logAdaptiveNP (L : Word → Bool) :
    InMultiRoundParallelNP 1 L ↔ InLogAdaptiveNP L :=
  ⟨oneRoundParallelNP_subset_inLogAdaptiveNP, fun ⟨A, hA, hM⟩ =>
    ⟨A, hA, inLogAdaptive_subset_oneRoundParallel hM⟩⟩

end PNP.BH91MultiRoundParallelQueryCore
