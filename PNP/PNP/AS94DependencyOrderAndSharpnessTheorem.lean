/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AS94SparseBPPAndBorelCantelliCore

/-!
# Allender–Strauss (1994): `BPP` Measure Theorems, Dependency Sharpness, and Executable Witnesses

This module completes the main theorems and sharpness analyses of Eric Allender and Martin Strauss,
*"Measure on Small Complexity Classes, with Applications for BPP"*, *Proceedings of the 35th Annual
Symposium on Foundations of Computer Science (FOCS '94)*, pp. 807–818, IEEE Computer Society, 1994
(`doi:10.1109/sfcs.1994.365713`):

## Contents

1. **Product & Weighted-Sum Martingales and Polynomial-Time Oracle Derandomization (`Section 1`):**
   - `bppWordMart`, `isMartingale_bppWordMart`, `bppWordMart_ge_pow_two_of_maj_err`,
     `ratMaxLog_bppTrialMart_le`, `ratMaxLog_bppWordMart_le`.
   - Concrete `P^A` derandomizer `inPA_bppDerand`.
2. **Allender–Strauss `BPP` Measure Theorems (`LogBPP`, `E_{1/r}`, and Universal `E`) (`Section 2`):**
   - `inLogBPP_subset_inP` and `hasPMeasureZero_badOracles_logBPP`.
   - `bppTrialMartProg`, `bppWordMartProg`, `wordBppSumProg`, `hasEepsMeasureZero_badOracles_bpp`
     (for every `L ∈ InBPP` and every `r ≥ 1`), `hasEMeasureZero_badOracles_bpp`, and the
     simultaneous universal theorem `hasEMeasureZero_not_bpp_subset_PA`
     (`HasEMeasureZero {A | ¬ ∀ L, InBPP L → InPA A L}`).
3. **`P`-Random / `E_{1/r}`-Random / `E`-Random Oracles, Dependency Sharpness, and Lutz Separation (`Section 3`):**
   - `IsPRandom`, `IsEepsRandom`, `IsERandom`, strict hierarchy inclusions, and
     `bpp_subset_PA_of_isEepsRandom` / `bpp_subset_PA_of_isERandom`.
   - Order-dependence (`standard_lex_prefix_exp_size`), polynomial dependency-set sharpness
     (`bet_bit_forces_dep_mem`, `not_hasPMeasureZero_polySparse`), Lutz's unconditional separation
     (`lutz_strict_separation_P_vs_E`), and unified `as94_dependency_sharpness_and_lutz_separation`.
4. **Executable Kernel-Checked Witnesses (`Section 4`):**
   - Five finite `decide`-verified witnesses covering 3-bit Kraft conservation + Ville's
     inequality, 4-bit monotone diagonalization trace, 3-bit `(3/2, 1/2)` sparse betting hitting
     `27/8`, 2-machine `(1/2) d₁ + (1/2) d₂` convex combination, and 3-fold/5-fold majority
     amplification.
-/

namespace PNP.AS94DependencyOrderAndSharpnessTheorem

open PNP.AS94OrderMartingaleAndPMeasureCore
open PNP.AS94PMeasureUnionAndConservationCore
open PNP.AS94SparseBPPAndBorelCantelliCore

/-! ## Section 1: Polynomial-Time Oracle Derandomization (`bppDerandProg` and `inPA_bppDerand`) -/

/-- Helper: computes `zerosWord (36 * |x| + 48) = zerosWord (bppNumTrials |x|)` from `[.word x]`. -/
def bppNumTrialsUnaryProg : WordProg :=
  .letIn (.prim .wordLenUnary (.var 0))
    (.repeatW (.mkPair (.constVal (.word (zerosWord 36))) (.constVal (.word (zerosWord 48))))
      (.prim .concatWord (.mkPair (.var 0) (.var 1))))

/-- `bppNumTrialsUnaryProg` is oracle-free. -/
theorem bppNumTrialsUnaryProg_isOracleFree : bppNumTrialsUnaryProg.isOracleFree = true := rfl

/-- `bppNumTrialsUnaryProg` computes `zerosWord (bppNumTrials |x|)` in linear fuel. -/
theorem runsIn_bppNumTrialsUnaryProg (A : Oracle) (x : Word) :
    RunsIn A [.word x] bppNumTrialsUnaryProg (5000 * (x.length + 1) + 6000)
      (.word (zerosWord (bppNumTrials x.length))) [] := by
  have hlen := runsIn_prim (op := .wordLenUnary)
    (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl)
  simp only [evalPrim, valToWord] at hlen
  set e1 : List Val := [.word (zerosWord x.length), .word x]
  have hcnt := runsIn_mkPair (runsIn_const A e1 (.word (zerosWord 36)))
    (runsIn_const A e1 (.word (zerosWord 48)))
  simp only [List.append_nil] at hcnt
  set Bstep := 120 * x.length + 160
  have hstep : ∀ j acc, j < (zerosWord 36).length →
      acc = .word (zerosWord (48 + j * x.length)) →
      ∃ acc' tr', RunsIn A (acc :: e1) (.prim .concatWord (.mkPair (.var 0) (.var 1))) Bstep acc' tr' ∧
        acc' = .word (zerosWord (48 + (j + 1) * x.length)) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hj36 : j < 36 := by simpa [zerosWord] using hj
    have hcat := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := .word (zerosWord (48 + j * x.length)) :: e1)
          (i := 0) (v := .word (zerosWord (48 + j * x.length))) rfl)
        (runsIn_var_eq (A := A) (env := .word (zerosWord (48 + j * x.length)) :: e1)
          (i := 1) (v := .word (zerosWord x.length)) rfl))
    simp only [evalPrim, valToWord, List.append_nil] at hcat
    have hzw : zerosWord (48 + j * x.length) ++ zerosWord x.length =
        zerosWord (48 + (j + 1) * x.length) := by
      simp only [zerosWord, ← List.replicate_add]
      rw [Nat.add_assoc, ← Nat.succ_mul]
    rw [hzw] at hcat
    refine ⟨_, [], runsIn_mono hcat ?_, rfl, fun _ h => by cases h⟩
    simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_append,
      List.length_replicate, Bstep]
    have h1 : (j + 1) * x.length ≤ 36 * x.length := Nat.mul_le_mul_right _ (by omega)
    have h2 : j * x.length ≤ (j + 1) * x.length := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (48 + j * x.length))) (fun _ => False)
    hcnt (by simp) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have hfull := runsIn_letIn hlen hrep
  simp only [List.append_nil] at hfull
  have hEq : 48 + 36 * x.length = bppNumTrials x.length := by unfold bppNumTrials; omega
  rw [hEq] at hfull
  refine runsIn_mono hfull ?_
  simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate, Bstep]
  omega

/-- Inner bit-query loop step of `bppDerandProg`. -/
def bppDerandStepJ : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.letIn
        (.prim .concatWord (.mkPair (.var 3)
          (.prim .concatWord (.mkPair (.var 1)
            (.prim .consTrue (.var 11))))))
        (.letIn (.query (.var 0))
          (.mkPair (.prim .consFalse (.var 3))
            (.prim .concatWord (.mkPair (.var 2)
              (.ite (.var 0) (.constVal (.word [true])) (.constVal (.word [false])))))))))

/-- Outer trial loop step of `bppDerandProg`. -/
def bppDerandStepTau (prog : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.letIn (.prim .concatWord (.mkPair (.var 4)
          (.prim .concatWord (.mkPair (.var 1) (.constVal (.word [true]))))))
        (.letIn (.prim .snd (.repeatW
            (.mkPair (.var 6) (.mkPair (.constVal (.word [])) (.constVal (.word [])))) bppDerandStepJ))
          (.letIn (.call (.mkPair (.var 9) (.var 0)) prog)
            (.mkPair (.prim .consFalse (.var 4))
              (.prim .ratAdd (.mkPair (.var 3)
                (.ite (.var 0) (.constVal (.rat 1)) (.constVal (.rat (-1)))))))))))

/-- Concrete polynomial-time oracle `WordProg` computing `bppDerandLang` from an oracle-free
decider `prog` and unary polynomial length/padding generators `pRLen`, `pPad`. -/
def bppDerandProg (prog pRLen pPad : WordProg) (e : ℕ) : WordProg :=
  .letIn pPad
    (.letIn (.call (.var 1) pRLen)
      (.letIn (.prim .concatWord (.mkPair (.var 1) (.constVal (.word (true :: zerosWord e ++ [true])))))
        (.letIn (.call (.var 3) bppNumTrialsUnaryProg)
          (.prim .ratLe (.mkPair (.constVal (.rat 0))
            (.prim .snd (.repeatW (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 0))))
              (bppDerandStepTau prog))))))))

/-- **Polynomial-Time Oracle Derandomization (`inPA_bppDerand`):**
Whenever `prog` is an oracle-free polynomial-time decider and `rLen`, `pad` are unary-computable
in polynomial time, the majority-vote oracle derandomization `bppDerandLang` belongs to `InPA A`. -/
theorem inPA_bppDerand (prog pRLen pPad : WordProg) (hof : prog.isOracleFree = true)
    (out : Word → Word → Bool) (rLen pad : ℕ → ℕ) (e : ℕ)
    (cTime kTime cR kR cP kP : ℕ)
    (hprog : ∀ x r, r.length = rLen x.length →
      ∃ rem, evalProg emptyOracle (cTime * (x.length + 1) ^ kTime) [.pair (.word x) (.word r)] prog =
        some (boolVal (out x r), [], rem))
    (hpRLen : ∀ A x, RunsIn A [.word x] pRLen (cR * (x.length + 1) ^ kR) (.word (zerosWord (rLen x.length))) [])
    (hpPad : ∀ A x, RunsIn A [.word x] pPad (cP * (x.length + 1) ^ kP) (.word (zerosWord (pad x.length))) [])
    (hRLen : ∀ n, rLen n ≤ cR * (n + 1) ^ kR)
    (hPad : ∀ n, pad n ≤ cP * (n + 1) ^ kP)
    (A : Oracle) :
    InPA A (bppDerandLang out rLen pad e A) := by
  let D := max (max kTime kR) kP
  let K := 2 * D + 3
  let M := cTime + cR + cP + e + 10
  let C := 200000 * M * M + 50000
  refine ⟨bppDerandProg prog pRLen pPad e, C, K, fun x => ?_⟩
  set n := x.length + 1
  set p0 := pad x.length
  set m0 := rLen x.length
  set T := bppNumTrials x.length
  set pref0 := zerosWord p0 ++ [true] ++ zerosWord e ++ [true]
  have hn1 : 1 ≤ n := by omega
  have hT_eq : T = 36 * x.length + 48 := by unfold T bppNumTrials; omega
  have hT_le : T ≤ 48 * n := by omega
  have hp0_le : p0 ≤ cP * n ^ kP := hPad x.length
  have hm0_le : m0 ≤ cR * n ^ kR := hRLen x.length
  have hpow_le : ∀ {a : ℕ}, a ≤ D → n ^ a ≤ n ^ D := fun h =>
    Nat.pow_le_pow_right hn1 h
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  have hszM1 : ratSize (-1 : ℚ) ≤ 4 := le_trans (ratSize_le_ratMaxLog (-1)) (by simp [ratMaxLog]; decide)
  have hsz0 : ratSize 0 ≤ 4 := le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
  have hpref0_eq : zerosWord p0 ++ (true :: zerosWord e ++ [true]) = pref0 := by
    simp [pref0, List.append_assoc]
  have hpref0_len : pref0.length = p0 + e + 2 := by
    simp only [pref0, zerosWord, List.length_append, List.length_replicate, List.length_singleton]; omega
  -- Evaluate the four `letIn` bindings
  have hpadRun := hpPad A x
  set e1 : List Val := [.word (zerosWord p0), .word x]
  have hrlenRun := runsIn_call (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := .word x) rfl)
    (hpRLen A x)
  simp only [List.append_nil] at hrlenRun
  set e2 : List Val := [.word (zerosWord m0), .word (zerosWord p0), .word x]
  have hprefRun := runsIn_prim (op := .concatWord)
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e2) (i := 1) (v := .word (zerosWord p0)) rfl)
      (runsIn_const A e2 (.word (true :: zerosWord e ++ [true]))))
  simp only [evalPrim, valToWord, List.append_nil, hpref0_eq] at hprefRun
  set e3 : List Val := [.word pref0, .word (zerosWord m0), .word (zerosWord p0), .word x]
  have htrialsRun := runsIn_call (runsIn_var_eq (A := A) (env := e3) (i := 3) (v := .word x) rfl)
    (runsIn_bppNumTrialsUnaryProg A x)
  simp only [List.append_nil] at htrialsRun
  set e4 : List Val := [.word (zerosWord T), .word pref0, .word (zerosWord m0), .word (zerosWord p0), .word x]
  -- Helper score partial sum in ℤ
  let scoreAt : ℕ → ℤ := fun τ =>
    ((List.range τ).map (fun t => if out x (oracleRandWord A e p0 x t m0) then (1 : ℤ) else -1)).sum
  have hscore_abs : ∀ τ, (scoreAt τ).natAbs ≤ τ := by
    intro τ; induction τ with
    | zero => simp [scoreAt]
    | succ τ ih =>
        have hstepS : scoreAt (τ + 1) =
            scoreAt τ + if out x (oracleRandWord A e p0 x τ m0) then (1 : ℤ) else -1 := by
          simp [scoreAt, List.range_succ]
        rw [hstepS]
        split_ifs
        · have := Int.natAbs_add_le (scoreAt τ) 1; simp at this; omega
        · have := Int.natAbs_add_le (scoreAt τ) (-1); simp at this; omega
  have hscore_sz : ∀ τ ≤ T, ratSize (scoreAt τ : ℚ) ≤ 2 * T + 8 := by
    intro τ hτ
    have h1 := ratSize_le_ratMaxLog (scoreAt τ : ℚ)
    have h2 := ratMaxLog_int_cast_le (scoreAt τ)
    have h3 := hscore_abs τ
    omega
  -- Outer repeat loop invariant
  set Bj := 20 * (p0 + e + T + m0 + n) + 120
  set Btau := m0 * (Bj + 1) + cTime * n ^ kTime + 24 * (p0 + e + T + m0 + n) + 240
  have hcntTau := runsIn_mkPair (runsIn_var_eq (A := A) (env := e4) (i := 0) (v := .word (zerosWord T)) rfl)
    (runsIn_mkPair (runsIn_const A e4 (.word [])) (runsIn_const A e4 (.rat 0)))
  simp only [List.append_nil] at hcntTau
  have hstepTau : ∀ τ acc, τ < (zerosWord T).length →
      acc = .pair (.word (zerosWord τ)) (.rat (scoreAt τ : ℚ)) →
      ∃ acc' tr', RunsIn A (acc :: e4) (bppDerandStepTau prog) Btau acc' tr' ∧
        acc' = .pair (.word (zerosWord (τ + 1))) (.rat (scoreAt (τ + 1) : ℚ)) ∧
        ∀ q ∈ tr', True := by
    intro τ acc hτ hacc; subst hacc
    have hτT : τ < T := by simpa [zerosWord] using hτ
    set t0 : List Val := .pair (.word (zerosWord τ)) (.rat (scoreAt τ : ℚ)) :: e4
    have hfst := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := t0) (i := 0)
      (v := .pair (.word (zerosWord τ)) (.rat (scoreAt τ : ℚ))) rfl)
    simp only [evalPrim] at hfst
    set t1 : List Val := .word (zerosWord τ) :: t0
    have hsnd := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := t1) (i := 1)
      (v := .pair (.word (zerosWord τ)) (.rat (scoreAt τ : ℚ))) rfl)
    simp only [evalPrim] at hsnd
    set t2 : List Val := .rat (scoreAt τ : ℚ) :: t1
    set pref1 := pref0 ++ zerosWord τ ++ [true]
    have hpref1_eq : pref0 ++ (zerosWord τ ++ [true]) = pref1 := by simp [pref1, List.append_assoc]
    have hpref1_len : pref1.length = p0 + e + τ + 3 := by
      simp only [pref1, hpref0_len, zerosWord, List.length_append, List.length_replicate,
        List.length_singleton]; omega
    have hpref1Run := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := t2) (i := 4) (v := .word pref0) rfl)
        (runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := t2) (i := 1) (v := .word (zerosWord τ)) rfl)
            (runsIn_const A t2 (.word [true])))))
    simp only [evalPrim, valToWord, List.append_nil, hpref1_eq] at hpref1Run
    set t3 : List Val := .word pref1 :: t2
    -- Inner loop over j = 0 .. m0 - 1
    let rPrefAt : ℕ → Word := fun j => (List.range j).map (fun idx => A (bppAddr e p0 x τ idx))
    have hrPref_len : ∀ j, (rPrefAt j).length = j := fun j => by simp [rPrefAt]
    have hcntJ := runsIn_mkPair (runsIn_var_eq (A := A) (env := t3) (i := 6) (v := .word (zerosWord m0)) rfl)
      (runsIn_mkPair (runsIn_const A t3 (.word [])) (runsIn_const A t3 (.word [])))
    simp only [List.append_nil] at hcntJ
    have hstepJ : ∀ j accJ, j < (zerosWord m0).length →
        accJ = .pair (.word (zerosWord j)) (.word (rPrefAt j)) →
        ∃ accJ' trJ', RunsIn A (accJ :: t3) bppDerandStepJ Bj accJ' trJ' ∧
          accJ' = .pair (.word (zerosWord (j + 1))) (.word (rPrefAt (j + 1))) ∧
          ∀ q ∈ trJ', True := by
      intro j accJ hj haccJ; subst haccJ
      have hjm : j < m0 := by simpa [zerosWord] using hj
      set j0 : List Val := .pair (.word (zerosWord j)) (.word (rPrefAt j)) :: t3
      have hjF := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := j0) (i := 0)
        (v := .pair (.word (zerosWord j)) (.word (rPrefAt j))) rfl)
      simp only [evalPrim] at hjF
      set j1 : List Val := .word (zerosWord j) :: j0
      have hjS := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := j1) (i := 1)
        (v := .pair (.word (zerosWord j)) (.word (rPrefAt j))) rfl)
      simp only [evalPrim] at hjS
      set j2 : List Val := .word (rPrefAt j) :: j1
      set addr := bppAddr e p0 x τ j
      have haddr_eq : pref1 ++ (zerosWord j ++ (true :: x)) = addr := by
        simp [addr, bppAddr, pref1, pref0, List.append_assoc]
      have haddrRun := runsIn_prim (op := .concatWord)
        (runsIn_mkPair (runsIn_var_eq (A := A) (env := j2) (i := 3) (v := .word pref1) rfl)
          (runsIn_prim (op := .concatWord)
            (runsIn_mkPair (runsIn_var_eq (A := A) (env := j2) (i := 1) (v := .word (zerosWord j)) rfl)
              (runsIn_prim (op := .consTrue)
                (runsIn_var_eq (A := A) (env := j2) (i := 11) (v := .word x) rfl)))))
      simp only [evalPrim, valToWord, List.append_nil, haddr_eq] at haddrRun
      set j3 : List Val := .word addr :: j2
      have hqry := runsIn_query (runsIn_var_eq (A := A) (env := j3) (i := 0) (v := .word addr) rfl)
      simp only [valToWord] at hqry
      set j4 : List Val := boolVal (A addr) :: j3
      have hcf := runsIn_prim (op := .consFalse)
        (runsIn_var_eq (A := A) (env := j4) (i := 3) (v := .word (zerosWord j)) rfl)
      have hzwJ : false :: zerosWord j = zerosWord (j + 1) := rfl
      simp only [evalPrim, valToWord, hzwJ] at hcf
      have hbit := runsIn_ite (runsIn_var_eq (A := A) (env := j4) (i := 0) (v := boolVal (A addr)) rfl) (by
        show RunsIn A j4 (if valIsTrue (boolVal (A addr)) then .constVal (.word [true]) else .constVal (.word [false]))
          4 (.word [A addr]) []
        cases A addr
        · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
          exact runsIn_mono (runsIn_const A j4 (.word [false])) (by simp [valSize])
        · simp only [valIsTrue_boolVal, ↓reduceIte]
          exact runsIn_mono (runsIn_const A j4 (.word [true])) (by simp [valSize]))
      simp only [List.nil_append] at hbit
      have hcat := runsIn_prim (op := .concatWord)
        (runsIn_mkPair (runsIn_var_eq (A := A) (env := j4) (i := 2) (v := .word (rPrefAt j)) rfl) hbit)
      have hrNext : rPrefAt j ++ [A addr] = rPrefAt (j + 1) := by
        simp [rPrefAt, addr, List.range_succ]
      simp only [evalPrim, valToWord, List.nil_append, hrNext] at hcat
      have hpairJ := runsIn_mkPair hcf hcat
      have hfullJ := runsIn_letIn hjF (runsIn_letIn hjS (runsIn_letIn haddrRun (runsIn_letIn hqry hpairJ)))
      refine ⟨_, _, runsIn_mono hfullJ ?_, rfl, fun _ _ => trivial⟩
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate,
        List.length_cons, List.length_append, List.length_nil, hrPref_len, hpref1_len,
        bppAddr_length, addr, Bj]
      omega
    rcases runsIn_repeatW (fun j accJ => accJ = .pair (.word (zerosWord j)) (.word (rPrefAt j)))
      (fun _ => True) hcntJ (by simp [rPrefAt, zerosWord]) hstepJ with ⟨accJ, trJ, hrepJ, haccJ, _⟩
    subst haccJ
    simp only [zerosWord, List.length_replicate, List.nil_append] at hrepJ
    have hrand : rPrefAt m0 = oracleRandWord A e p0 x τ m0 := rfl
    rw [hrand] at hrepJ
    have hrRun := runsIn_prim (op := .snd) hrepJ
    simp only [evalPrim] at hrRun
    set rWord := oracleRandWord A e p0 x τ m0
    set t4 : List Val := .word rWord :: t3
    rcases hprog x rWord (oracleRandWord_length A e p0 x τ m0) with ⟨remP, hremP⟩
    have hremP' := evalProg_oracleFree_indep hof emptyOracle A _ _ hremP
    have houtRun := runsIn_call
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := t4) (i := 9) (v := .word x) rfl)
        (runsIn_var_eq (A := A) (env := t4) (i := 0) (v := .word rWord) rfl))
      (runsIn_of_eval hremP')
    simp only [List.append_nil] at houtRun
    set t5 : List Val := boolVal (out x rWord) :: t4
    have hcfTau := runsIn_prim (op := .consFalse)
      (runsIn_var_eq (A := A) (env := t5) (i := 4) (v := .word (zerosWord τ)) rfl)
    have hzwT : false :: zerosWord τ = zerosWord (τ + 1) := rfl
    simp only [evalPrim, valToWord, hzwT] at hcfTau
    have hpm := runsIn_ite (runsIn_var_eq (A := A) (env := t5) (i := 0) (v := boolVal (out x rWord)) rfl) (by
      show RunsIn A t5 (if valIsTrue (boolVal (out x rWord)) then .constVal (.rat 1) else .constVal (.rat (-1)))
        6 (.rat (if out x rWord then 1 else -1)) []
      cases out x rWord
      · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
        exact runsIn_mono (runsIn_const A t5 (.rat (-1))) (by simp only [valSize]; omega)
      · simp only [valIsTrue_boolVal, ↓reduceIte]
        exact runsIn_mono (runsIn_const A t5 (.rat 1)) (by simp only [valSize]; omega))
    simp only [List.nil_append] at hpm
    have hadd := runsIn_prim (op := .ratAdd)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := t5) (i := 3) (v := .rat (scoreAt τ : ℚ)) rfl) hpm)
    have hscNext : (scoreAt τ : ℚ) + (if out x rWord then (1 : ℚ) else -1) = (scoreAt (τ + 1) : ℚ) := by
      simp only [scoreAt, List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add]
      cases out x rWord <;> simp
    simp only [evalPrim, valToRat, List.nil_append, hscNext] at hadd
    have hpairTau := runsIn_mkPair hcfTau hadd
    have hfullTau := runsIn_letIn hfst (runsIn_letIn hsnd (runsIn_letIn hpref1Run
      (runsIn_letIn hrRun (runsIn_letIn houtRun hpairTau))))
    refine ⟨_, _, runsIn_mono hfullTau ?_, rfl, fun _ _ => trivial⟩
    have hszT0 := hscore_sz τ (by omega)
    have hszT1 := hscore_sz (τ + 1) (by omega)
    have hszPM : ratSize (if out x rWord then (1 : ℚ) else -1) ≤ 4 := by split_ifs <;> assumption
    have hrlenW : rWord.length = m0 := oracleRandWord_length A e p0 x τ m0
    simp only [primCost, evalPrim, valToWord, valToRat, valSize, zerosWord, List.length_replicate,
      List.length_cons, List.length_append, List.length_nil, hpref0_len, hrlenW, hscNext, Btau]
    change _ ≤ _
    dsimp only [n]
    omega
  rcases runsIn_repeatW (fun τ acc => acc = .pair (.word (zerosWord τ)) (.rat (scoreAt τ : ℚ)))
    (fun _ => True) hcntTau (by simp [scoreAt, zerosWord]) hstepTau with ⟨accT, trT, hrepT, haccT, _⟩
  subst haccT
  simp only [zerosWord, List.length_replicate, List.nil_append] at hrepT
  have hscoreEnd : scoreAt T = bppDerandScore out A e p0 x m0 := rfl
  rw [hscoreEnd] at hrepT
  have hsndEnd := runsIn_prim (op := .snd) hrepT
  simp only [evalPrim] at hsndEnd
  have hleEnd := runsIn_prim (op := .ratLe) (runsIn_mkPair (runsIn_const A e4 (.rat 0)) hsndEnd)
  have hdecEq : evalPrim .ratLe (.pair (.rat 0) (.rat (bppDerandScore out A e p0 x m0 : ℚ))) =
      boolVal (bppDerandLang out rLen pad e A x) := by
    simp only [evalPrim, valToRat, bppDerandLang]
    exact congrArg boolVal (decide_eq_decide.mpr (by exact_mod_cast Iff.rfl))
  simp only [List.nil_append] at hleEnd
  rw [hdecEq] at hleEnd
  have htop := runsIn_letIn hpadRun (runsIn_letIn hrlenRun (runsIn_letIn hprefRun
    (runsIn_letIn htrialsRun hleEnd)))
  simp only [List.nil_append] at htop
  have htopB : RunsIn A [.word x] (bppDerandProg prog pRLen pPad e) (C * n ^ K)
      (boolVal (bppDerandLang out rLen pad e A x)) trT := by
    refine runsIn_mono htop ?_
    have hpcLe := (primCost_bool_le (.pair (.rat 0) (.rat (bppDerandScore out A e p0 x m0 : ℚ)))).2.2.2
    have hszEnd : ratSize (bppDerandScore out A e p0 x m0 : ℚ) ≤ 2 * T + 8 := hscore_sz T (le_refl T)
    simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate,
      List.length_cons, List.length_append, List.length_nil]
    clear htop hdecEq hleEnd hsndEnd hrepT hscoreEnd hcntTau hstepTau htrialsRun hprefRun hrlenRun hpadRun
      e4 e3 e2 e1 hscore_sz hscore_abs scoreAt
    set P := n ^ D
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hn1
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hK_split : n ^ K = P * P * n * n * n := by
      dsimp only [K, P]
      rw [show 2 * D + 3 = D + D + 3 by omega, pow_add, pow_add, pow_succ, pow_succ, pow_one]
      ac_rfl
    have hkp : n ^ kP ≤ P := hpow_le (le_trans (le_max_right _ _) (le_refl _))
    have hkr : n ^ kR ≤ P := hpow_le (le_trans (le_max_right _ _) (le_max_left _ _))
    have hkt : n ^ kTime ≤ P := hpow_le (le_trans (le_max_left _ _) (le_max_left _ _))
    have hp0P : p0 ≤ M * P := le_trans hp0_le (Nat.mul_le_mul (by dsimp only [M]; omega) hkp)
    have hm0P : m0 ≤ M * P := le_trans hm0_le (Nat.mul_le_mul (by dsimp only [M]; omega) hkr)
    have hctP : cTime * n ^ kTime ≤ M * P := Nat.mul_le_mul (by dsimp only [M]; omega) hkt
    have hcpP : cP * n ^ kP ≤ M * P := Nat.mul_le_mul (by dsimp only [M]; omega) hkp
    have hcrP : cR * n ^ kR ≤ M * P := Nat.mul_le_mul (by dsimp only [M]; omega) hkr
    have heP : e ≤ M * P := le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_right M hP1)
    have hMP1 : 1 ≤ M * P := Nat.mul_le_mul hM1 hP1
    have hMPn : M * P ≤ M * P * n := Nat.le_mul_of_pos_right _ hn1
    have h1_MPn : 1 ≤ M * P * n := le_trans hMP1 hMPn
    have hn_MPn : n ≤ M * P * n := Nat.le_mul_of_pos_left n hMP1
    have hTP : T ≤ 48 * (M * P * n) := le_trans hT_le (Nat.mul_le_mul_left 48 hn_MPn)
    have hBj_le : Bj ≤ 1200 * (M * P * n) := by dsimp only [Bj]; omega
    have hMP2n : M * P * n ≤ M * M * P * P * n := by
      have h := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (M * P) hMP1)
      rw [Nat.mul_one] at h
      exact le_of_le_of_eq h (by ac_rfl)
    have hmBj : m0 * (Bj + 1) ≤ 1201 * (M * M * P * P * n) :=
      le_of_le_of_eq (Nat.mul_le_mul hm0P (by omega : Bj + 1 ≤ 1201 * (M * P * n))) (by ac_rfl)
    have hBtau_le : Btau ≤ 3000 * (M * M * P * P * n) := by dsimp only [Btau]; omega
    have h1_MM : 1 ≤ M * M * P * P * n := le_trans h1_MPn hMP2n
    have hTB : T * (Btau + 1) ≤ 144048 * (M * M * (P * P * n * n)) := by
      have h := Nat.mul_le_mul hT_le (by omega : Btau + 1 ≤ 3001 * (M * M * P * P * n))
      have hc : (48 * n) * (3001 * (M * M * P * P * n)) = 144048 * (M * M * (P * P * n * n)) := by
        rw [show (48 * n) * (3001 * (M * M * P * P * n)) =
          (48 * 3001) * (M * M * (P * P * n * n)) by ac_rfl, show 48 * 3001 = 144048 by decide]
      exact hc ▸ h
    have hPPn2 : P * P * n * n ≤ n ^ K := by
      rw [hK_split]; exact Nat.le_mul_of_pos_right _ hn1
    have hQ1 : M * M * (P * P * n * n) ≤ M * M * n ^ K := Nat.mul_le_mul_left _ hPPn2
    have h1_MMK : 1 ≤ M * M * n ^ K := le_trans (Nat.mul_le_mul (Nat.mul_le_mul hM1 hM1)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP1 hP1) hn1) hn1)) hQ1
    have hMP_MMK : M * P ≤ M * M * n ^ K := by
      have hEq : M * M * P * P * n * n = M * M * (P * P * n * n) := by ac_rfl
      exact le_trans (hEq ▸ le_trans (le_trans hMPn hMP2n) (Nat.le_mul_of_pos_right _ hn1)) hQ1
    have hn_MMK : n ≤ M * M * n ^ K := by
      have hEq : M * M * P * P * n * n = M * M * (P * P * n * n) := by ac_rfl
      exact le_trans (hEq ▸ le_trans (le_trans hn_MPn hMP2n) (Nat.le_mul_of_pos_right _ hn1)) hQ1
    have hC_ge : 200000 * (M * M * n ^ K) ≤ C * n ^ K := by
      have : 200000 * (M * M) ≤ C := by dsimp only [C]; rw [mul_assoc]; omega
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ this
    have hlen_x : x.length ≤ n := by omega
    have hcp' : cP * (x.length + 1) ^ kP ≤ M * P := hcpP
    have hcr' : cR * (x.length + 1) ^ kR ≤ M * P := hcrP
    have hszRes : valSize (boolVal (decide (valToRat (Val.rat 0) ≤
        valToRat (Val.rat (bppDerandScore out A e p0 x m0 : ℚ))))) ≤ 2 := valSize_boolVal_le _
    omega
  rcases htopB.eval with ⟨rem, hrem⟩
  exact ⟨_, rem, hrem⟩

/-! ## Section 2: Allender–Strauss `BPP` Measure Theorems (`LogBPP`, `E_{1/r}`, and Universal `E`) -/

/-- **Complete Derandomization of `LogBPP` (`inLogBPP_subset_inP`):**
Every language decided by a logarithmic-randomness `BPP` machine (`InLogBPP L`) belongs to
deterministic polynomial time `InP L` by exhaustive majority vote over all `2 ^ O(log |x|)` tapes. -/
theorem inLogBPP_subset_inP {L : Lang} (hL : InLogBPP L) : InP L := by
  rcases hL with ⟨M⟩
  let rLenProg : WordProg := .call log2UnaryProg (mulConstUnaryProg M.cLog)
  let p : WordProg :=
    .letIn rLenProg
      (.letIn (.call (.mkPair (.var 1) (.mkPair (.constVal (.word [])) (.var 0))) (countTrueProg M.prog))
        (.letIn (.call (.var 1) pow2RatProg)
          (.prim .ratLe (.mkPair (.var 0) (.prim .ratMul (.mkPair (.constVal (.rat 2)) (.var 1)))))))
  have hof : p.isOracleFree = true := by
    simp [p, rLenProg, WordProg.isOracleFree, log2UnaryProg_isOracleFree,
      mulConstUnaryProg_isOracleFree, countTrueProg_isOracleFree M.isOF, pow2RatProg_isOracleFree]
  let K := M.cLog + M.kTime + 4
  let C := 2 ^ M.cLog * (M.cTime + 300 * M.cLog + 2000) + 10000 * (M.cLog + 1) * (M.cLog + 1) + 10000
  refine ⟨p, C, K, hof, fun x => ?_⟩
  set n := x.length + 1
  set m0 := M.rLen x.length
  have hn1 : 1 ≤ n := by omega
  have h2m0 : 2 ^ m0 ≤ 2 ^ M.cLog * n ^ M.cLog := by
    have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by rw [pow_succ]; omega
    have h3 : (2 ^ (Nat.log 2 n + 1)) ^ M.cLog ≤ (2 * n) ^ M.cLog := Nat.pow_le_pow_left h2 M.cLog
    rw [← pow_mul, Nat.mul_comm] at h3
    rwa [mul_pow] at h3
  have hm0_le : m0 ≤ M.cLog * n := by
    have hlog : Nat.log 2 n + 1 ≤ n := by
      rcases Nat.eq_or_lt_of_le hn1 with h1 | hgt
      · rw [← h1]; decide
      · exact Nat.log_lt_self 2 (by omega)
    exact Nat.mul_le_mul_left M.cLog hlog
  have hrl := runsIn_call (runsIn_log2UnaryProg emptyOracle x)
    (runsIn_mulConstUnaryProg emptyOracle M.cLog (Nat.log 2 (x.length + 1) + 1))
  simp only [List.append_nil] at hrl
  set e1 : List Val := [.word (zerosWord m0), .word x]
  have hcnt := runsIn_call
    (runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := e1) (i := 1) (v := .word x) rfl)
      (runsIn_mkPair (runsIn_const emptyOracle e1 (.word []))
        (runsIn_var_eq (A := emptyOracle) (env := e1) (i := 0) (v := .word (zerosWord m0)) rfl)))
    (runsIn_countTrueProg emptyOracle M.prog M.out x [] m0 (M.cTime * n ^ M.kTime) fun v hv => by
      rcases M.eval_spec x v hv with ⟨rem, hrem⟩
      simpa using runsIn_of_eval hrem)
  simp only [List.nil_append, List.append_nil] at hcnt
  set cntT := ((wordsOfLen m0).filter (fun v => M.out x v)).length
  set e2 : List Val := [.rat (cntT : ℚ), .word (zerosWord m0), .word x]
  have hpow := runsIn_call
    (runsIn_var_eq (A := emptyOracle) (env := e2) (i := 1) (v := .word (zerosWord m0)) rfl)
    (runsIn_pow2RatProg emptyOracle m0)
  simp only [List.append_nil] at hpow
  set e3 : List Val := [.rat ((2 : ℚ) ^ m0), .rat (cntT : ℚ), .word (zerosWord m0), .word x]
  have hmul := runsIn_prim (op := .ratMul)
    (runsIn_mkPair (runsIn_const emptyOracle e3 (.rat 2))
      (runsIn_var_eq (A := emptyOracle) (env := e3) (i := 1) (v := .rat (cntT : ℚ)) rfl))
  simp only [evalPrim, valToRat, List.append_nil] at hmul
  have hle := runsIn_prim (op := .ratLe)
    (runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := e3) (i := 0) (v := .rat ((2 : ℚ) ^ m0)) rfl) hmul)
  have hmaj : bppMajBit M.out m0 x = L x := (bppMajBit_eq_of_err_bound M.out m0 x (L x) (M.err_bound x)).1
  have hdecEq : evalPrim .ratLe (.pair (.rat ((2 : ℚ) ^ m0)) (.rat (2 * (cntT : ℚ)))) = boolVal (L x) := by
    rw [← hmaj]; simp only [evalPrim, valToRat, bppMajBit]; congr 1
    exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
  simp only [List.nil_append] at hle
  rw [hdecEq] at hle
  have htop := runsIn_letIn hrl (runsIn_letIn hcnt (runsIn_letIn hpow hle))
  simp only [List.nil_append] at htop
  refine (runsIn_mono htop ?_).eval
  have hsz2 : ratSize 2 ≤ 4 := le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
  have hszPow : ratSize ((2 : ℚ) ^ m0) ≤ 2 * m0 + 8 :=
    le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_two_pow_le m0; omega)
  have hcnt_le : cntT ≤ 2 ^ m0 := le_trans (List.length_filter_le _ _) (by simp)
  have hszCnt : ratSize (cntT : ℚ) ≤ 2 * m0 + 10 := by
    have h1 := ratSize_le_ratMaxLog (cntT : ℚ)
    have h2 := ratMaxLog_nat_cast_le cntT
    have h3 : Nat.log 2 (cntT + 1) ≤ m0 + 1 := by
      have hpos : 1 ≤ 2 ^ m0 := Nat.one_le_pow _ _ (by omega)
      have hlt : cntT + 1 < 2 ^ (m0 + 2) := by rw [pow_succ, pow_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
    omega
  have hsz2Cnt : ratSize (2 * (cntT : ℚ)) ≤ 2 * m0 + 22 := by
    have h1 := ratSize_le_ratMaxLog (2 * (cntT : ℚ))
    have h2 := ratMaxLog_mul_le 2 (cntT : ℚ)
    have h3 : ratMaxLog (2 : ℚ) ≤ 4 := by
      have := ratMaxLog_two_pow_le 1; simpa using this
    have h4 : ratMaxLog (cntT : ℚ) ≤ ratSize (cntT : ℚ) := ratMaxLog_le_ratSize _
    have h5 := ratMaxLog_nat_cast_le cntT
    have h6 : Nat.log 2 (cntT + 1) ≤ m0 + 1 := by
      have hpos : 1 ≤ 2 ^ m0 := Nat.one_le_pow _ _ (by omega)
      have hlt : cntT + 1 < 2 ^ (m0 + 2) := by rw [pow_succ, pow_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
    omega
  have hpcLe := (primCost_bool_le (.pair (.rat ((2 : ℚ) ^ m0)) (.rat (2 * (cntT : ℚ))))).2.2.2
  have hpcMul : primCost .ratMul (.pair (.rat 2) (.rat (cntT : ℚ))) = ratSize (2 * (cntT : ℚ)) := rfl
  rw [hpcMul]
  simp only [valSize, zerosWord, List.length_replicate, List.length_nil]
  have hK1 : n ^ M.cLog * n ^ M.kTime * n * n * n * n = n ^ K := by
    dsimp only [K]; rw [show M.cLog + M.kTime + 4 = M.cLog + M.kTime + 1 + 1 + 1 + 1 by omega]
    simp only [pow_add, pow_one, mul_assoc]
  have h1c : 1 ≤ M.cLog := M.hcLog
  have h1nK : 1 ≤ n ^ K := Nat.one_le_pow _ _ hn1
  have h2pow : 2 ^ m0 ≤ 2 ^ M.cLog * n ^ M.cLog := h2m0
  have hn_le_n2 : n ≤ n * n := Nat.le_mul_of_pos_right n hn1
  have hlog_le : Nat.log 2 n + 1 ≤ n := by
    rcases Nat.eq_or_lt_of_le hn1 with h1 | hgt
    · rw [← h1]; decide
    · exact Nat.log_lt_self 2 (by omega)
  clear htop hdecEq hle hmul hpow hcnt hrl e3 e2 e1 hmaj
  have hm0_sq : (m0 + 1) * (6 * m0 + 40) ≤ 100 * M.cLog * M.cLog * (n * n) := by
    have h1cn : 1 ≤ M.cLog * n := Nat.mul_le_mul h1c hn1
    have h1 : m0 + 1 ≤ 2 * (M.cLog * n) := by omega
    have h2 : 6 * m0 + 40 ≤ 50 * (M.cLog * n) := by omega
    have h := Nat.mul_le_mul h1 h2
    have heq : 2 * (M.cLog * n) * (50 * (M.cLog * n)) = 100 * M.cLog * M.cLog * (n * n) := by
      rw [show 2 * (M.cLog * n) * (50 * (M.cLog * n)) = (2 * 50) * M.cLog * M.cLog * (n * n) by ac_rfl,
        show 2 * 50 = 100 by decide]
    exact heq ▸ h
  have hlog_sq : (x.length + 1) * (4 * x.length + 30) ≤ 34 * (n * n) := by
    have h1 : 4 * x.length + 30 ≤ 34 * n := by omega
    exact le_of_le_of_eq (Nat.mul_le_mul (le_refl n) h1) (by ac_rfl)
  have hmul_sq : (M.cLog + 1) * (4 * M.cLog * (Nat.log 2 (x.length + 1) + 1) +
      4 * (Nat.log 2 (x.length + 1) + 1) + 30) ≤ 80 * (M.cLog + 1) * (M.cLog + 1) * n := by
    have h1 : 4 * M.cLog * (Nat.log 2 n + 1) + 4 * (Nat.log 2 n + 1) + 30 ≤ 40 * (M.cLog + 1) * n := by
      have ha : 4 * M.cLog * (Nat.log 2 n + 1) ≤ 4 * M.cLog * n := Nat.mul_le_mul_left _ hlog_le
      have hb : 4 * (Nat.log 2 n + 1) ≤ 4 * n := Nat.mul_le_mul_left 4 hlog_le
      have hc : 30 ≤ 30 * n := by omega
      have hle := Nat.mul_le_mul_right n (show 4 * M.cLog + 34 ≤ 40 * (M.cLog + 1) by omega)
      rw [Nat.add_mul, show 34 * n = 4 * n + 30 * n by omega, ← Nat.add_assoc] at hle
      exact le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) hle
    have h2 := Nat.mul_le_mul_left (M.cLog + 1) h1
    have hEq1 : (M.cLog + 1) * (40 * (M.cLog + 1) * n) = 40 * ((M.cLog + 1) * (M.cLog + 1) * n) := by ac_rfl
    have hEq2 : 80 * (M.cLog + 1) * (M.cLog + 1) * n = 80 * ((M.cLog + 1) * (M.cLog + 1) * n) := by ac_rfl
    have h3 : (M.cLog + 1) * (40 * (M.cLog + 1) * n) ≤ 80 * (M.cLog + 1) * (M.cLog + 1) * n := by
      rw [hEq1, hEq2]; exact Nat.mul_le_mul_right _ (by decide)
    exact le_trans h2 h3
  have h2_term : 2 ^ m0 * (M.cTime * n ^ M.kTime + 24 * (x.length + 0 + m0 + 10)) ≤
      2 ^ M.cLog * (M.cTime + 100 * M.cLog + 300) * n ^ K := by
    have hA : M.cTime * n ^ M.kTime + 24 * (x.length + 0 + m0 + 10) ≤
        (M.cTime + 100 * M.cLog + 300) * (n ^ M.kTime * n) := by
      have h1 : 1 ≤ n ^ M.kTime := Nat.one_le_pow _ _ hn1
      have h2 : M.cTime * n ^ M.kTime ≤ M.cTime * (n ^ M.kTime * n) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hn1)
      have h3 : n ≤ n ^ M.kTime * n := Nat.le_mul_of_pos_left n h1
      have h4 : 24 * (x.length + 0 + m0 + 10) ≤ (100 * M.cLog + 300) * n := by
        have h4a : 24 * m0 ≤ 24 * (M.cLog * n) := Nat.mul_le_mul_left 24 hm0_le
        have h4b : 24 * (M.cLog * n) + 300 * n ≤ (100 * M.cLog + 300) * n := by
          rw [Nat.add_mul, Nat.mul_assoc]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right (M.cLog * n) (by decide : 24 ≤ 100)) (300 * n)
        have hxn : 24 * x.length + 240 ≤ 300 * n :=
          le_trans (Nat.add_le_add (Nat.mul_le_mul_left 24 (Nat.le_succ x.length))
            (Nat.le_mul_of_pos_right 240 hn1))
            (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right n (by decide))
        have h4c : 24 * (x.length + 0 + m0 + 10) ≤ 24 * m0 + 300 * n := by
          have : 24 * (x.length + 0 + m0 + 10) = 24 * m0 + (24 * x.length + 240) := by clear * -; omega
          rw [this]; exact Nat.add_le_add_left hxn (24 * m0)
        exact le_trans h4c (le_trans (Nat.add_le_add_right h4a _) h4b)
      have h5 : (100 * M.cLog + 300) * n ≤ (100 * M.cLog + 300) * (n ^ M.kTime * n) :=
        Nat.mul_le_mul_left _ h3
      have h6 : M.cTime * (n ^ M.kTime * n) + (100 * M.cLog + 300) * (n ^ M.kTime * n) =
          (M.cTime + 100 * M.cLog + 300) * (n ^ M.kTime * n) := by
        rw [← Nat.add_mul, Nat.add_assoc]
      exact le_trans (Nat.add_le_add h2 (le_trans h4 h5)) (le_of_eq h6)
    have hP : n ^ M.cLog * (n ^ M.kTime * n) ≤ n ^ K := by
      rw [← hK1]
      have : 1 ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn1 hn1) hn1
      have h := Nat.mul_le_mul_left (n ^ M.cLog * (n ^ M.kTime * n)) this
      have hEq : n ^ M.cLog * (n ^ M.kTime * n) * (n * n * n) = n ^ M.cLog * n ^ M.kTime * n * n * n * n := by ac_rfl
      rw [Nat.mul_one, hEq] at h; exact h
    have hmul := Nat.mul_le_mul h2pow hA
    have hEq1 : 2 ^ M.cLog * n ^ M.cLog * ((M.cTime + 100 * M.cLog + 300) * (n ^ M.kTime * n)) =
        2 ^ M.cLog * (M.cTime + 100 * M.cLog + 300) * (n ^ M.cLog * (n ^ M.kTime * n)) := by ac_rfl
    rw [hEq1] at hmul
    exact le_trans hmul (Nat.mul_le_mul_left _ hP)
  have hpow_term : (m0 + 1) * (6 * 2 ^ m0 + 15) ≤ 2 ^ M.cLog * (100 * M.cLog + 200) * n ^ K := by
    have h1cn : 1 ≤ M.cLog * n := Nat.mul_le_mul h1c hn1
    have hA : m0 + 1 ≤ 2 * (M.cLog * n) := by omega
    have hB : 6 * 2 ^ m0 + 15 ≤ 21 * (2 ^ M.cLog * n ^ M.cLog) := by
      have : 1 ≤ 2 ^ M.cLog * n ^ M.cLog := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hn1)
      omega
    have hP : n * n ^ M.cLog ≤ n ^ K := by
      rw [← hK1]
      have : 1 ≤ n ^ M.kTime * n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hn1) hn1) hn1) hn1
      have h := Nat.mul_le_mul_left (n ^ M.cLog * n) this
      have hEq : n ^ M.cLog * n * (n ^ M.kTime * n * n * n) = n ^ M.cLog * n ^ M.kTime * n * n * n * n := by ac_rfl
      rw [Nat.mul_one, hEq] at h; rwa [Nat.mul_comm n (n ^ M.cLog)]
    have h1 := Nat.mul_le_mul hA hB
    have heq : 2 * (M.cLog * n) * (21 * (2 ^ M.cLog * n ^ M.cLog)) =
        2 ^ M.cLog * (42 * M.cLog) * (n * n ^ M.cLog) := by
      rw [show 2 * (M.cLog * n) * (21 * (2 ^ M.cLog * n ^ M.cLog)) =
        2 ^ M.cLog * (2 * 21 * M.cLog) * (n * n ^ M.cLog) by ac_rfl, show 2 * 21 = 42 by decide]
    exact le_trans (heq ▸ h1) (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hP)
  have hn2_nK : n * n ≤ n ^ K := by
    rw [← hK1]
    have h1 : 1 ≤ n ^ M.cLog * n ^ M.kTime * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hn1) (Nat.one_le_pow _ _ hn1)) hn1) hn1
    have h := Nat.mul_le_mul_right (n * n) h1
    simpa only [Nat.one_mul, Nat.mul_assoc] using h
  have hn_nK : n ≤ n ^ K := le_trans hn_le_n2 hn2_nK
  have h1_c1 : M.cLog * M.cLog ≤ (M.cLog + 1) * (M.cLog + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hsq1 : 100 * M.cLog * M.cLog * (n * n) ≤ 100 * (M.cLog + 1) * (M.cLog + 1) * n ^ K := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1_c1) hn2_nK
    simpa only [Nat.mul_assoc] using h
  have hsq2 : 80 * (M.cLog + 1) * (M.cLog + 1) * n ≤ 80 * (M.cLog + 1) * (M.cLog + 1) * n ^ K :=
    Nat.mul_le_mul_left _ hn_nK
  have hm0_nK : m0 ≤ (M.cLog + 1) * (M.cLog + 1) * n ^ K := by
    exact le_trans hm0_le (Nat.mul_le_mul (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))) hn_nK)
  have hC_split : C * n ^ K =
      2 ^ M.cLog * (M.cTime + 300 * M.cLog + 2000) * n ^ K +
      10000 * (M.cLog + 1) * (M.cLog + 1) * n ^ K + 10000 * n ^ K := by
    dsimp only [C]; simp only [Nat.add_mul]
  have h2_big : 2 ^ M.cLog * (M.cTime + 100 * M.cLog + 300) * n ^ K +
      2 ^ M.cLog * (100 * M.cLog + 200) * n ^ K ≤
      2 ^ M.cLog * (M.cTime + 300 * M.cLog + 2000) * n ^ K := by
    have h1 : (M.cTime + 100 * M.cLog + 300) + (100 * M.cLog + 200) ≤
        M.cTime + 300 * M.cLog + 2000 := by omega
    have h := Nat.mul_le_mul_right (n ^ K) (Nat.mul_le_mul_left (2 ^ M.cLog) h1)
    rwa [Nat.mul_add, Nat.add_mul] at h
  have hlen_x : x.length ≤ n := by omega
  have h1_cSq : 1 ≤ (M.cLog + 1) * (M.cLog + 1) * n ^ K :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ M.cLog + 1) (by omega : 1 ≤ M.cLog + 1)) h1nK
  have h34 : 34 * (n * n) ≤ 34 * n ^ K := Nat.mul_le_mul_left 34 hn2_nK
  have hsq_sum : 100 * (M.cLog + 1) * (M.cLog + 1) * n ^ K +
      80 * (M.cLog + 1) * (M.cLog + 1) * n ^ K + 100 * ((M.cLog + 1) * (M.cLog + 1) * n ^ K) ≤
      10000 * (M.cLog + 1) * (M.cLog + 1) * n ^ K := by
    simp only [Nat.mul_assoc]
    omega
  omega

/-- Every `LogBPP` language has `P`-measure-zero bad oracle set (since `LogBPP ⊆ P`). -/
theorem hasPMeasureZero_badOracles_logBPP {L : Lang} (hL : InLogBPP L) :
    HasPMeasureZero {A : Oracle | ¬ InPA A L} :=
  (hasPMeasureZero_badOracles_iff_inP L).mpr (inLogBPP_subset_inP hL)

/-- Inner loop step of `bppTrialMartProg`: scans bit `j` of trial `τ`, querying `bppAddr` iff it
strictly precedes `q`. -/
def bppTrialScanStep : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .snd (.prim .snd (.var 2)))
        (.letIn (.prim .concatWord (.mkPair (.var 7)
            (.prim .concatWord (.mkPair (.var 2) (.prim .consTrue (.var 8))))))
          (.mkPair (.prim .consFalse (.var 3))
            (.ite (.prim .ltWord (.mkPair (.var 0) (.var 10)))
              (.letIn (.query (.var 0))
                (.mkPair (.prim .concatWord (.mkPair (.var 3)
                    (.ite (.var 0) (.constVal (.word [true])) (.constVal (.word [false])))))
                  (.prim .tailWord (.var 2))))
              (.mkPair (.var 2) (.var 1)))))))

/-- `WordProg` computing `bppTrialMart out e pad m₀ x τ (charPrefix A (wordToNat q))` under the
valid-error guard `3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀`. Input:
`[.pair (.word q) (.pair (.word x) (.pair (.word pref1) (.pair (.word (zerosWord m₀))
(.pair (boolVal majBit) (.rat pAll)))))]`. -/
def bppTrialMartProg (evalOut : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .fst (.prim .snd (.prim .snd (.var 2))))
        (.letIn (.prim .fst (.prim .snd (.prim .snd (.prim .snd (.var 3)))))
          (.letIn (.prim .fst (.prim .snd (.prim .snd (.prim .snd (.prim .snd (.var 4))))))
            (.letIn (.prim .snd (.prim .snd (.prim .snd (.prim .snd (.prim .snd (.var 5))))))
              (.letIn (.prim .snd (.repeatW
                  (.mkPair (.var 2) (.mkPair (.constVal (.word [])) (.mkPair (.constVal (.word [])) (.var 2))))
                  bppTrialScanStep))
                (.letIn (.call (.mkPair (.var 5) (.var 0)) (countTrueProg evalOut))
                  (.letIn (.call (.prim .snd (.var 1)) pow2RatProg)
                    (.letIn (.ite (.var 4) (.prim .ratSub (.mkPair (.var 0) (.var 1))) (.var 1))
                      (.prim .ratAdd (.mkPair (.constVal (.rat 1))
                        (.prim .ratMul (.mkPair (.constVal (.rat (3 / 4)))
                          (.prim .ratSub (.mkPair (.prim .ratDiv (.mkPair (.var 0) (.var 1)))
                            (.var 4))))))))))))))))

/-- Correctness, query discipline, and fuel bound for `bppTrialMartProg`. -/
theorem runsIn_bppTrialMartProg (A : Oracle) (evalOut : WordProg) (out : Word → Word → Bool)
    (e pad m₀ τ B_out : ℕ) (q x : Word)
    (hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀)
    (heval : ∀ r : Word, r.length = m₀ →
      RunsIn A [.pair (.word x) (.word r)] evalOut B_out (boolVal (out x r)) []) :
    ∃ tr, RunsIn A
        [.pair (.word q) (.pair (.word x) (.pair
          (.word (zerosWord pad ++ [true] ++ zerosWord e ++ [true] ++ zerosWord τ ++ [true]))
          (.pair (.word (zerosWord m₀))
            (.pair (boolVal (bppMajBit out m₀ x))
              (.rat ((bppCntBadAll out m₀ x : ℚ) / (2 ^ m₀ : ℚ)))))))]
        (bppTrialMartProg evalOut)
        (2 ^ m₀ * (B_out + 24 * (x.length + m₀ + m₀ + 10)) +
          (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + τ + x.length + m₀ + q.length + 20)) +
          250 * (pad + e + τ + x.length + m₀ + q.length + 20))
        (.rat (bppTrialMart out e pad m₀ x τ (charPrefix A (wordToNat q)))) tr ∧
      ∀ y ∈ tr, (∃ j < m₀, y = bppAddr e pad x τ j) ∧ wordToNat y < wordToNat q := by
  set pref1 := zerosWord pad ++ [true] ++ zerosWord e ++ [true] ++ zerosWord τ ++ [true]
  set maj := bppMajBit out m₀ x
  set cntAll := bppCntBadAll out m₀ x
  set pAll : ℚ := (cntAll : ℚ) / (2 ^ m₀ : ℚ)
  set arg := Val.pair (.word q) (.pair (.word x) (.pair (.word pref1)
    (.pair (.word (zerosWord m₀)) (.pair (boolVal maj) (.rat pAll)))))
  have hpref1_len : pref1.length = pad + e + τ + 3 := by
    simp only [pref1, zerosWord, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hcntAll_le : cntAll ≤ 2 ^ m₀ := by
    dsimp only [cntAll, bppCntBadAll]
    have h1 : ((wordsOfLen m₀).filter (fun r => out x r)).length ≤ 2 ^ m₀ :=
      le_trans (List.length_filter_le _ _) (by simp)
    split_ifs <;> omega
  have hlogPow : ∀ a b, a ≤ 2 ^ b → Nat.log 2 (a + 1) ≤ b + 1 := fun a b hab => by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    have hlt : a + 1 < 2 ^ (b + 2) := by rw [pow_succ, pow_succ]; omega
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
  have hmlPAll : ratMaxLog pAll ≤ 2 * m₀ + 8 := by
    have h1 := ratMaxLog_div_le (cntAll : ℚ) ((2 : ℚ) ^ m₀)
    have h2 := ratMaxLog_nat_cast_le cntAll
    have h3 := ratMaxLog_two_pow_le m₀
    have h4 := hlogPow cntAll m₀ hcntAll_le
    dsimp only [pAll]; omega
  have hszPAll : ratSize pAll ≤ 4 * m₀ + 18 :=
    le_trans (ratSize_le_ratMaxLog pAll) (by omega)
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  have hsz34 : ratSize (3 / 4 : ℚ) ≤ 10 := by
    have hq : (3 / 4 : ℚ) = Rat.divInt 3 4 := by rw [Rat.divInt_eq_div]; rfl
    have hnum : (3 / 4 : ℚ).num = 3 := by rw [hq]; decide
    have hden : (3 / 4 : ℚ).den = 4 := by rw [hq]; decide
    have hml : ratMaxLog (3 / 4 : ℚ) ≤ 4 := by unfold ratMaxLog; rw [hnum, hden]; decide
    exact le_trans (ratSize_le_ratMaxLog _) (by omega)
  -- Unpack the 6-tuple argument
  have hqR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl)
  simp only [evalPrim, arg] at hqR
  set e1 : List Val := [.word q, arg]
  have hxR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
  simp only [evalPrim, arg] at hxR
  set e2 : List Val := [.word x, .word q, arg]
  have hprR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 2) (v := arg) rfl)))
  simp only [evalPrim, arg] at hprR
  set e3 : List Val := [.word pref1, .word x, .word q, arg]
  have hmR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e3) (i := 3) (v := arg) rfl))))
  simp only [evalPrim, arg] at hmR
  set e4 : List Val := [.word (zerosWord m₀), .word pref1, .word x, .word q, arg]
  have hmajR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
      (runsIn_var_eq (A := A) (env := e4) (i := 4) (v := arg) rfl)))))
  simp only [evalPrim, arg] at hmajR
  set e5 : List Val := [boolVal maj, .word (zerosWord m₀), .word pref1, .word x, .word q, arg]
  have hpR := runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
      (runsIn_var_eq (A := A) (env := e5) (i := 5) (v := arg) rfl)))))
  simp only [evalPrim, arg] at hpR
  set e6 : List Val := [.rat pAll, boolVal maj, .word (zerosWord m₀), .word pref1, .word x, .word q, arg]
  -- Scan loop over j = 0 .. m₀ - 1
  set k := bppTrialPrefixLen e pad m₀ x τ (wordToNat q)
  have hk_props := bppTrialPrefixLen_props e pad m₀ x τ (wordToNat q)
  let uAt : ℕ → Word := fun j => (List.range (min j k)).map (fun i => A (bppAddr e pad x τ i))
  have huAt_len : ∀ j, (uAt j).length = min j k := fun j => by simp [uAt]
  have hcntScan := runsIn_mkPair
    (runsIn_var_eq (A := A) (env := e6) (i := 2) (v := .word (zerosWord m₀)) rfl)
    (runsIn_mkPair (runsIn_const A e6 (.word []))
      (runsIn_mkPair (runsIn_const A e6 (.word []))
        (runsIn_var_eq (A := A) (env := e6) (i := 2) (v := .word (zerosWord m₀)) rfl)))
  simp only [List.append_nil] at hcntScan
  set Bscan := 24 * (pad + e + τ + x.length + m₀ + q.length) + 180
  have hstepScan : ∀ j acc, j < (zerosWord m₀).length →
      acc = .pair (.word (zerosWord j)) (.pair (.word (uAt j)) (.word (zerosWord (m₀ - min j k)))) →
      ∃ acc' tr', RunsIn A (acc :: e6) bppTrialScanStep Bscan acc' tr' ∧
        acc' = .pair (.word (zerosWord (j + 1)))
          (.pair (.word (uAt (j + 1))) (.word (zerosWord (m₀ - min (j + 1) k)))) ∧
        ∀ y ∈ tr', (∃ i < m₀, y = bppAddr e pad x τ i) ∧ wordToNat y < wordToNat q := by
    intro j acc hj hacc; subst hacc
    have hjm : j < m₀ := by simpa [zerosWord] using hj
    set s0 : List Val := .pair (.word (zerosWord j))
      (.pair (.word (uAt j)) (.word (zerosWord (m₀ - min j k)))) :: e6
    have hjR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s0) (i := 0)
      (v := .pair (.word (zerosWord j))
        (.pair (.word (uAt j)) (.word (zerosWord (m₀ - min j k))))) rfl)
    simp only [evalPrim] at hjR
    set s1 : List Val := .word (zerosWord j) :: s0
    have huR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
      (runsIn_var_eq (A := A) (env := s1) (i := 1)
        (v := .pair (.word (zerosWord j))
          (.pair (.word (uAt j)) (.word (zerosWord (m₀ - min j k))))) rfl))
    simp only [evalPrim] at huR
    set s2 : List Val := .word (uAt j) :: s1
    have hremR := runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
      (runsIn_var_eq (A := A) (env := s2) (i := 2)
        (v := .pair (.word (zerosWord j))
          (.pair (.word (uAt j)) (.word (zerosWord (m₀ - min j k))))) rfl))
    simp only [evalPrim] at hremR
    set s3 : List Val := .word (zerosWord (m₀ - min j k)) :: s2
    set addr := bppAddr e pad x τ j
    have haddr_eq : pref1 ++ (zerosWord j ++ (true :: x)) = addr := by
      simp [addr, bppAddr, pref1, List.append_assoc]
    have haddrR := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s3) (i := 7) (v := .word pref1) rfl)
        (runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s3) (i := 2) (v := .word (zerosWord j)) rfl)
            (runsIn_prim (op := .consTrue)
              (runsIn_var_eq (A := A) (env := s3) (i := 8) (v := .word x) rfl)))))
    simp only [evalPrim, valToWord, List.append_nil, haddr_eq] at haddrR
    set s4 : List Val := .word addr :: s3
    have hcf := runsIn_prim (op := .consFalse)
      (runsIn_var_eq (A := A) (env := s4) (i := 3) (v := .word (zerosWord j)) rfl)
    have hzwJ : false :: zerosWord j = zerosWord (j + 1) := rfl
    simp only [evalPrim, valToWord, hzwJ] at hcf
    have hlt := runsIn_prim (op := .ltWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s4) (i := 0) (v := .word addr) rfl)
        (runsIn_var_eq (A := A) (env := s4) (i := 10) (v := .word q) rfl))
    have hltEq : evalPrim .ltWord (.pair (.word addr) (.word q)) =
        boolVal (decide (wordToNat addr < wordToNat q)) := rfl
    simp only [List.append_nil] at hlt
    rw [hltEq] at hlt
    have hpcLt := (primCost_bool_le (.pair (.word addr) (.word q))).1
    have hbranch : ∃ trB, RunsIn A s4
        (.ite (.prim .ltWord (.mkPair (.var 0) (.var 10)))
          (.letIn (.query (.var 0))
            (.mkPair (.prim .concatWord (.mkPair (.var 3)
                (.ite (.var 0) (.constVal (.word [true])) (.constVal (.word [false])))))
              (.prim .tailWord (.var 2))))
          (.mkPair (.var 2) (.var 1)))
        (8 * (pad + e + τ + x.length + m₀ + q.length) + 80)
        (.pair (.word (uAt (j + 1))) (.word (zerosWord (m₀ - min (j + 1) k)))) trB ∧
        ∀ y ∈ trB, (∃ i < m₀, y = bppAddr e pad x τ i) ∧ wordToNat y < wordToNat q := by
      by_cases hltq : wordToNat addr < wordToNat q
      · have hjk : j < k := (hk_props.2 j hjm).mpr hltq
        have hmin1 : min j k = j := Nat.min_eq_left (by omega)
        have hmin2 : min (j + 1) k = j + 1 := Nat.min_eq_left (by omega)
        have huNext : uAt j ++ [A addr] = uAt (j + 1) := by
          simp only [uAt, hmin1, hmin2, List.range_succ, List.map_append, List.map_cons,
            List.map_nil, addr]
        have htail : (zerosWord (m₀ - min j k)).tail = zerosWord (m₀ - min (j + 1) k) := by
          rw [hmin1, hmin2, show m₀ - j = (m₀ - (j + 1)) + 1 by omega]
          simp [zerosWord, List.replicate_succ]
        have hqry := runsIn_query (runsIn_var_eq (A := A) (env := s4) (i := 0) (v := .word addr) rfl)
        simp only [valToWord] at hqry
        set s5 : List Val := boolVal (A addr) :: s4
        have hbit := runsIn_ite (runsIn_var_eq (A := A) (env := s5) (i := 0) (v := boolVal (A addr)) rfl) (by
          show RunsIn A s5
            (if valIsTrue (boolVal (A addr)) then .constVal (.word [true]) else .constVal (.word [false]))
            4 (.word [A addr]) []
          cases A addr
          · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
            exact runsIn_mono (runsIn_const A s5 (.word [false])) (by simp [valSize])
          · simp only [valIsTrue_boolVal, ↓reduceIte]
            exact runsIn_mono (runsIn_const A s5 (.word [true])) (by simp [valSize]))
        simp only [List.nil_append] at hbit
        have hcat := runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s5) (i := 3) (v := .word (uAt j)) rfl) hbit)
        simp only [evalPrim, valToWord, List.nil_append, huNext] at hcat
        have htl := runsIn_prim (op := .tailWord)
          (runsIn_var_eq (A := A) (env := s5) (i := 2) (v := .word (zerosWord (m₀ - min j k))) rfl)
        simp only [evalPrim, valToWord, htail] at htl
        have hpr := runsIn_mkPair hcat htl
        have hlet := runsIn_letIn hqry hpr
        simp only [List.append_nil] at hlet
        have hite := runsIn_ite (e := .mkPair (.var 2) (.var 1)) hlt (by
          rw [valIsTrue_boolVal, decide_eq_true hltq]; exact hlet)
        simp only [List.nil_append] at hite
        refine ⟨[addr], runsIn_mono hite ?_, fun y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact ⟨⟨j, hjm, rfl⟩, hltq⟩⟩
        have haddrLen : addr.length = pad + e + τ + j + x.length + 4 := bppAddr_length e pad x τ j
        have hpcCat : primCost .concatWord (.pair (.word (uAt j)) (.word [A addr])) = (uAt j).length + 2 := by
          simp [primCost, evalPrim, valToWord, valSize]
        have hpcTl : primCost .tailWord (.word (zerosWord (m₀ - min j k))) = m₀ - min (j + 1) k + 1 := by
          simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_tail,
            List.length_replicate, hmin1, hmin2]; omega
        rw [hpcCat, hpcTl]
        simp only [valSize, zerosWord, List.length_replicate, List.length_singleton, huAt_len, haddrLen,
          hmin1, hmin2]
        omega
      · have hjge : k ≤ j := by
          by_contra hlt'; push Not at hlt'; exact hltq ((hk_props.2 j hjm).mp hlt')
        have hmin1 : min j k = k := Nat.min_eq_right hjge
        have hmin2 : min (j + 1) k = k := Nat.min_eq_right (by omega)
        have huEq : uAt (j + 1) = uAt j := by simp only [uAt, hmin1, hmin2]
        have hpr := runsIn_mkPair
          (runsIn_var_eq (A := A) (env := s4) (i := 2) (v := .word (uAt j)) rfl)
          (runsIn_var_eq (A := A) (env := s4) (i := 1) (v := .word (zerosWord (m₀ - min j k))) rfl)
        simp only [List.append_nil] at hpr
        rw [← huEq, hmin1, ← hmin2] at hpr
        have hite := runsIn_ite (t := .letIn (.query (.var 0))
            (.mkPair (.prim .concatWord (.mkPair (.var 3)
                (.ite (.var 0) (.constVal (.word [true])) (.constVal (.word [false])))))
              (.prim .tailWord (.var 2)))) hlt (by
          rw [valIsTrue_boolVal, decide_eq_false hltq]; exact hpr)
        simp only [List.nil_append] at hite
        refine ⟨[], runsIn_mono hite ?_, fun _ h => by cases h⟩
        have haddrLen : addr.length = pad + e + τ + j + x.length + 4 := bppAddr_length e pad x τ j
        simp only [valSize, zerosWord, List.length_replicate, huAt_len, haddrLen, hmin2]
        omega
    rcases hbranch with ⟨trB, hbrRun, htrB⟩
    have hpairS := runsIn_mkPair hcf hbrRun
    have hfullS := runsIn_letIn hjR (runsIn_letIn huR (runsIn_letIn hremR (runsIn_letIn haddrR hpairS)))
    simp only [List.nil_append] at hfullS
    refine ⟨_, trB, runsIn_mono hfullS ?_, rfl, htrB⟩
    simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate,
      List.length_cons, List.length_append, huAt_len, hpref1_len, Bscan]
    omega
  have hinitS : Val.pair (.word []) (.pair (.word []) (.word (zerosWord m₀))) =
      Val.pair (.word (zerosWord 0)) (.pair (.word (uAt 0)) (.word (zerosWord (m₀ - min 0 k)))) := by
    simp [zerosWord, uAt]
  rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (zerosWord j)) (.pair (.word (uAt j)) (.word (zerosWord (m₀ - min j k)))))
      (fun y => (∃ i < m₀, y = bppAddr e pad x τ i) ∧ wordToNat y < wordToNat q)
      hcntScan hinitS hstepScan with ⟨accS, trS, hrepS, haccS, htrS⟩
  subst haccS
  simp only [zerosWord, List.length_replicate, List.nil_append] at hrepS
  have hminEnd : min m₀ k = k := Nat.min_eq_right hk_props.1
  have huEnd : uAt m₀ = (List.range k).map
      (fun j => (charPrefix A (wordToNat q)).getD (wordToNat (bppAddr e pad x τ j)) false) := by
    simp only [uAt, hminEnd]
    refine List.map_congr_left fun j hj => ?_
    have hjk : j < k := List.mem_range.mp hj
    have hltq : wordToNat (bppAddr e pad x τ j) < wordToNat q := (hk_props.2 j (lt_of_lt_of_le hjk hk_props.1)).mp hjk
    have hlen : wordToNat (bppAddr e pad x τ j) < (charPrefix A (wordToNat q)).length := by
      rw [charPrefix_length]; exact hltq
    simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      charPrefix_getElem, natToWord_wordToNat]
  rw [hminEnd] at hrepS
  have hsndS := runsIn_prim (op := .snd) hrepS
  simp only [evalPrim] at hsndS
  set uFinal := uAt m₀
  have huFinal_len : uFinal.length = k := by simp [uFinal, uAt, hminEnd]
  set e7 : List Val := Val.pair (.word uFinal) (.word (zerosWord (m₀ - k))) :: e6
  -- Count accepting extensions v of length m₀ - k
  have hcntU := runsIn_call
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e7) (i := 5) (v := .word x) rfl)
      (runsIn_var_eq (A := A) (env := e7) (i := 0)
        (v := .pair (.word uFinal) (.word (zerosWord (m₀ - k)))) rfl))
    (runsIn_countTrueProg A evalOut out x uFinal (m₀ - k) B_out fun v hv =>
      heval (uFinal ++ v) (by simp only [List.length_append, huFinal_len, hv]; have := hk_props.1; omega))
  simp only [List.append_nil] at hcntU
  set cntU := ((wordsOfLen (m₀ - k)).filter (fun v => out x (uFinal ++ v))).length
  set e8 : List Val := .rat (cntU : ℚ) :: e7
  have hpowRem := runsIn_call
    (runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e8) (i := 1)
      (v := .pair (.word uFinal) (.word (zerosWord (m₀ - k)))) rfl))
    (runsIn_pow2RatProg A (m₀ - k))
  simp only [List.append_nil] at hpowRem
  set e9 : List Val := .rat ((2 : ℚ) ^ (m₀ - k)) :: e8
  set cntBadU := if maj then 2 ^ (m₀ - k) - cntU else cntU
  have hcntU_le : cntU ≤ 2 ^ (m₀ - k) := le_trans (List.length_filter_le _ _) (by simp)
  have hszCntU : ratSize (cntU : ℚ) ≤ 2 * m₀ + 10 := by
    have h1 := ratSize_le_ratMaxLog (cntU : ℚ)
    have h2 := ratMaxLog_nat_cast_le cntU
    have h3 := hlogPow cntU (m₀ - k) hcntU_le
    omega
  have hszPowRem : ratSize ((2 : ℚ) ^ (m₀ - k)) ≤ 2 * m₀ + 8 :=
    le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_two_pow_le (m₀ - k); omega)
  have hszBadU : ratSize (cntBadU : ℚ) ≤ 2 * m₀ + 10 := by
    have hle : cntBadU ≤ 2 ^ (m₀ - k) := by dsimp only [cntBadU]; split_ifs <;> omega
    have h1 := ratSize_le_ratMaxLog (cntBadU : ℚ)
    have h2 := ratMaxLog_nat_cast_le cntBadU
    have h3 := hlogPow cntBadU (m₀ - k) hle
    omega
  have hbadU := runsIn_ite (runsIn_var_eq (A := A) (env := e9) (i := 4) (v := boolVal maj) rfl) (by
    show RunsIn A e9 (if valIsTrue (boolVal maj) then .prim .ratSub (.mkPair (.var 0) (.var 1)) else .var 1)
      (8 * m₀ + 40) (.rat (cntBadU : ℚ)) []
    cases hmaj : maj
    · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte, cntBadU, hmaj]
      exact runsIn_mono (runsIn_var_eq (A := A) (env := e9) (i := 1) (v := .rat (cntU : ℚ)) rfl) (by omega)
    · simp only [valIsTrue_boolVal, ↓reduceIte]
      have hsub := runsIn_prim (op := .ratSub)
        (runsIn_mkPair (runsIn_var_eq (A := A) (env := e9) (i := 0) (v := .rat ((2 : ℚ) ^ (m₀ - k))) rfl)
          (runsIn_var_eq (A := A) (env := e9) (i := 1) (v := .rat (cntU : ℚ)) rfl))
      have hEq : (2 : ℚ) ^ (m₀ - k) - (cntU : ℚ) = (cntBadU : ℚ) := by
        simp only [cntBadU, hmaj, ↓reduceIte, Nat.cast_sub hcntU_le, Nat.cast_pow, Nat.cast_ofNat]
      simp only [evalPrim, valToRat, List.append_nil, hEq] at hsub
      refine runsIn_mono hsub ?_
      simp only [primCost, evalPrim, valToRat, valSize, hEq]; omega)
  simp only [List.nil_append] at hbadU
  set e10 : List Val := .rat (cntBadU : ℚ) :: e9
  have hdiv := runsIn_prim (op := .ratDiv)
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e10) (i := 0) (v := .rat (cntBadU : ℚ)) rfl)
      (runsIn_var_eq (A := A) (env := e10) (i := 1) (v := .rat ((2 : ℚ) ^ (m₀ - k))) rfl))
  simp only [evalPrim, valToRat, List.append_nil] at hdiv
  have hsubP := runsIn_prim (op := .ratSub)
    (runsIn_mkPair hdiv (runsIn_var_eq (A := A) (env := e10) (i := 4) (v := .rat pAll) rfl))
  simp only [evalPrim, valToRat, List.append_nil] at hsubP
  have hmul34 := runsIn_prim (op := .ratMul) (runsIn_mkPair (runsIn_const A e10 (.rat (3 / 4))) hsubP)
  simp only [evalPrim, valToRat, List.append_nil] at hmul34
  have hadd1 := runsIn_prim (op := .ratAdd) (runsIn_mkPair (runsIn_const A e10 (.rat 1)) hmul34)
  have hresEq : (1 : ℚ) + (3 / 4 : ℚ) * ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll) =
      bppTrialMart out e pad m₀ x τ (charPrefix A (wordToNat q)) := by
    simp only [bppTrialMart, hguard, ↓reduceIte, charPrefix_length, k, uFinal, huEnd, cntU,
      cntBadU, maj, pAll, cntAll]
  simp only [evalPrim, valToRat, List.append_nil, hresEq] at hadd1
  have htop := runsIn_letIn hqR (runsIn_letIn hxR (runsIn_letIn hprR (runsIn_letIn hmR
    (runsIn_letIn hmajR (runsIn_letIn hpR (runsIn_letIn hsndS
      (runsIn_letIn hcntU (runsIn_letIn hpowRem (runsIn_letIn hbadU hadd1)))))))))
  simp only [List.nil_append, List.append_nil] at htop
  refine ⟨trS, runsIn_mono htop ?_, htrS⟩
  have hmlDiv : ratMaxLog ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k)) ≤ 2 * m₀ + 10 := by
    have hle : cntBadU ≤ 2 ^ (m₀ - k) := by dsimp only [cntBadU]; split_ifs <;> omega
    have h2 := ratMaxLog_div_le (cntBadU : ℚ) ((2 : ℚ) ^ (m₀ - k))
    have h3 := ratMaxLog_nat_cast_le cntBadU
    have h4 := ratMaxLog_two_pow_le (m₀ - k)
    have h5 := hlogPow cntBadU (m₀ - k) hle
    omega
  have hszDiv : ratSize ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k)) ≤ 4 * m₀ + 22 :=
    le_trans (ratSize_le_ratMaxLog _) (by omega)
  have hmlSub : ratMaxLog ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll) ≤ 4 * m₀ + 21 := by
    have h2 : ratMaxLog ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll) ≤
        ratMaxLog ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k)) + ratMaxLog pAll + 3 := by
      rw [sub_eq_add_neg]; simpa [ratMaxLog] using ratMaxLog_add_le ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k)) (-pAll)
    omega
  have hszSub : ratSize ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll) ≤ 8 * m₀ + 44 :=
    le_trans (ratSize_le_ratMaxLog _) (by omega)
  have hszMul : ratSize ((3 / 4 : ℚ) * ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll)) ≤ 8 * m₀ + 68 := by
    have h1 := ratSize_le_ratMaxLog ((3 / 4 : ℚ) * ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll))
    have h2 := ratMaxLog_mul_le (3 / 4 : ℚ) ((cntBadU : ℚ) / (2 : ℚ) ^ (m₀ - k) - pAll)
    have h3 := ratMaxLog_le_ratSize (3 / 4 : ℚ)
    omega
  have hszRes : ratSize (bppTrialMart out e pad m₀ x τ (charPrefix A (wordToNat q))) ≤ 8 * m₀ + 76 :=
    le_trans (ratSize_le_ratMaxLog _)
      (by have := ratMaxLog_bppTrialMart_le out e pad m₀ x τ (charPrefix A (wordToNat q)); omega)
  have h2le : 2 ^ (m₀ - k) ≤ 2 ^ m₀ := Nat.pow_le_pow_right (by omega) (Nat.sub_le m₀ k)
  have hterm1 : 2 ^ (m₀ - k) * (B_out + 24 * (x.length + k + (m₀ - k) + 10)) ≤
      2 ^ m₀ * (B_out + 24 * (x.length + m₀ + m₀ + 10)) := by
    refine Nat.mul_le_mul h2le ?_
    have := hk_props.1; omega
  have hterm2 : (m₀ - k + 1) * (6 * 2 ^ (m₀ - k) + 15) ≤ (m₀ + 1) * (6 * 2 ^ m₀ + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hterm3 : (m₀ - k + 1) * (6 * (m₀ - k) + 40) ≤ (m₀ + 1) * (6 * m₀ + 40) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hterm4 : m₀ * (Bscan + 1) ≤ (m₀ + 1) * (24 * (pad + e + τ + x.length + m₀ + q.length) + 190) :=
    Nat.mul_le_mul (by omega) (by dsimp only [Bscan]; omega)
  have hsumM : (m₀ + 1) * (6 * 2 ^ m₀ + 15) + (m₀ + 1) * (6 * m₀ + 40) +
      (m₀ + 1) * (24 * (pad + e + τ + x.length + m₀ + q.length) + 190) ≤
      (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + τ + x.length + m₀ + q.length + 20)) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left (m₀ + 1) (by omega)
  have hszMaj : valSize (boolVal maj) ≤ 2 := valSize_boolVal_le maj
  simp only [primCost, evalPrim, valToRat, valSize, zerosWord, List.length_replicate,
    List.length_nil, hpref1_len, huFinal_len, hresEq]
  omega

/-- Trial-product loop step of `bppWordMartProg`. -/
def bppWordStep (evalOut : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.letIn (.prim .concatWord (.mkPair (.var 10)
          (.prim .concatWord (.mkPair (.var 1) (.constVal (.word [true]))))))
        (.letIn (.call (.mkPair (.var 13) (.mkPair (.var 12) (.mkPair (.var 0)
            (.mkPair (.var 10) (.mkPair (.var 7) (.var 5)))))) (bppTrialMartProg evalOut))
          (.mkPair (.prim .consFalse (.var 3))
            (.prim .ratMul (.mkPair (.var 2) (.var 0)))))))

/-- `WordProg` computing `bppWordMart out e pad m₀ x (charPrefix A (wordToNat q))` on input
`[.pair (.word q) (.pair (.word x) (.pair (.word (zerosWord pad ++ [true] ++ zerosWord e ++ [true]))
(.word (zerosWord m₀))))]`. -/
def bppWordMartProg (evalOut : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .fst (.prim .snd (.prim .snd (.var 2))))
        (.letIn (.prim .snd (.prim .snd (.prim .snd (.var 3))))
          (.letIn (.call (.mkPair (.var 2) (.mkPair (.constVal (.word [])) (.var 0))) (countTrueProg evalOut))
            (.letIn (.call (.var 1) pow2RatProg)
              (.letIn (.prim .ratLe (.mkPair (.var 0) (.prim .ratMul (.mkPair (.constVal (.rat 2)) (.var 1)))))
                (.letIn (.ite (.var 0) (.prim .ratSub (.mkPair (.var 1) (.var 2))) (.var 2))
                  (.ite (.prim .ratLe (.mkPair (.prim .ratMul (.mkPair (.constVal (.rat 3)) (.var 0))) (.var 2)))
                    (.letIn (.prim .ratDiv (.mkPair (.var 0) (.var 2)))
                      (.letIn (.call (.var 7) bppNumTrialsUnaryProg)
                        (.prim .snd (.repeatW
                          (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
                          (bppWordStep evalOut)))))
                    (.constVal (.rat 1))))))))))

/-- Correctness, query discipline, and fuel bound for `bppWordMartProg`. -/
theorem runsIn_bppWordMartProg (A : Oracle) (evalOut : WordProg) (out : Word → Word → Bool)
    (e pad m₀ B_out : ℕ) (q x : Word)
    (heval : ∀ r : Word, r.length = m₀ →
      RunsIn A [.pair (.word x) (.word r)] evalOut B_out (boolVal (out x r)) []) :
    ∃ tr, RunsIn A
        [.pair (.word q) (.pair (.word x) (.pair
          (.word (zerosWord pad ++ [true] ++ zerosWord e ++ [true]))
          (.word (zerosWord m₀))))]
        (bppWordMartProg evalOut)
        ((bppNumTrials x.length + 2) *
          (2 ^ m₀ * (B_out + 24 * (x.length + m₀ + m₀ + 10)) +
            (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + bppNumTrials x.length + x.length + m₀ + q.length + 20)) +
            360 * (pad + e + bppNumTrials x.length + x.length + m₀ + q.length + 20) +
            16 * bppNumTrials x.length * (4 * m₀ + 40)) +
          6000 * (x.length + 1) + 8000)
        (.rat (bppWordMart out e pad m₀ x (charPrefix A (wordToNat q)))) tr ∧
      ∀ y ∈ tr, (∃ τ < bppNumTrials x.length, ∃ j < m₀, y = bppAddr e pad x τ j) ∧
        wordToNat y < wordToNat q := by
  set T := bppNumTrials x.length
  set pref0 := zerosWord pad ++ [true] ++ zerosWord e ++ [true]
  set arg := Val.pair (.word q) (.pair (.word x) (.pair (.word pref0) (.word (zerosWord m₀))))
  have hpref0_len : pref0.length = pad + e + 2 := by
    simp only [pref0, zerosWord, List.length_append, List.length_replicate, List.length_singleton]; omega
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  have hsz2 : ratSize 2 ≤ 4 := le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
  have hsz3 : ratSize 3 ≤ 6 := by
    have h1 := ratSize_le_ratMaxLog (3 : ℚ)
    have h2 : ratMaxLog (3 : ℚ) ≤ 2 := by
      have hn : (3 : ℚ).num = 3 := rfl
      have hd : (3 : ℚ).den = 1 := rfl
      unfold ratMaxLog; rw [hn, hd]; decide
    omega
  -- Unpack 4-tuple
  have hqR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl)
  simp only [evalPrim, arg] at hqR
  set e1 : List Val := [.word q, arg]
  have hxR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
  simp only [evalPrim, arg] at hxR
  set e2 : List Val := [.word x, .word q, arg]
  have hprR := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 2) (v := arg) rfl)))
  simp only [evalPrim, arg] at hprR
  set e3 : List Val := [.word pref0, .word x, .word q, arg]
  have hmR := runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e3) (i := 3) (v := arg) rfl)))
  simp only [evalPrim, arg] at hmR
  set e4 : List Val := [.word (zerosWord m₀), .word pref0, .word x, .word q, arg]
  -- Count accepting tapes of length m₀
  have hcntAll := runsIn_call
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e4) (i := 2) (v := .word x) rfl)
      (runsIn_mkPair (runsIn_const A e4 (.word []))
        (runsIn_var_eq (A := A) (env := e4) (i := 0) (v := .word (zerosWord m₀)) rfl)))
    (runsIn_countTrueProg A evalOut out x [] m₀ B_out fun v hv => by
      simpa using heval v hv)
  simp only [List.nil_append, List.append_nil] at hcntAll
  set cntT := ((wordsOfLen m₀).filter (fun v => out x v)).length
  set e5 : List Val := .rat (cntT : ℚ) :: e4
  have hpowM := runsIn_call
    (runsIn_var_eq (A := A) (env := e5) (i := 1) (v := .word (zerosWord m₀)) rfl)
    (runsIn_pow2RatProg A m₀)
  simp only [List.append_nil] at hpowM
  set e6 : List Val := .rat ((2 : ℚ) ^ m₀) :: e5
  set maj := bppMajBit out m₀ x
  have hmul2 := runsIn_prim (op := .ratMul)
    (runsIn_mkPair (runsIn_const A e6 (.rat 2))
      (runsIn_var_eq (A := A) (env := e6) (i := 1) (v := .rat (cntT : ℚ)) rfl))
  simp only [evalPrim, valToRat, List.append_nil] at hmul2
  have hmajR := runsIn_prim (op := .ratLe)
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := e6) (i := 0) (v := .rat ((2 : ℚ) ^ m₀)) rfl) hmul2)
  have hmajEq : evalPrim .ratLe (.pair (.rat ((2 : ℚ) ^ m₀)) (.rat (2 * (cntT : ℚ)))) = boolVal maj := by
    simp only [evalPrim, valToRat, maj, bppMajBit]; congr 1
    exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
  simp only [List.nil_append] at hmajR
  rw [hmajEq] at hmajR
  set e7 : List Val := boolVal maj :: e6
  set cntBad := bppCntBadAll out m₀ x
  have hcntT_le : cntT ≤ 2 ^ m₀ := le_trans (List.length_filter_le _ _) (by simp)
  have hcntBad_le : cntBad ≤ 2 ^ m₀ := by dsimp only [cntBad, bppCntBadAll]; split_ifs <;> omega
  have hlogPow : ∀ a b, a ≤ 2 ^ b → Nat.log 2 (a + 1) ≤ b + 1 := fun a b hab => by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    have hlt : a + 1 < 2 ^ (b + 2) := by rw [pow_succ, pow_succ]; omega
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
  have hszCntT : ratSize (cntT : ℚ) ≤ 2 * m₀ + 10 := by
    have h1 := ratSize_le_ratMaxLog (cntT : ℚ)
    have h2 := ratMaxLog_nat_cast_le cntT
    have h3 := hlogPow cntT m₀ hcntT_le; omega
  have hszPowM : ratSize ((2 : ℚ) ^ m₀) ≤ 2 * m₀ + 8 :=
    le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_two_pow_le m₀; omega)
  have hszBad : ratSize (cntBad : ℚ) ≤ 2 * m₀ + 10 := by
    have h1 := ratSize_le_ratMaxLog (cntBad : ℚ)
    have h2 := ratMaxLog_nat_cast_le cntBad
    have h3 := hlogPow cntBad m₀ hcntBad_le; omega
  have hsz2CntT : ratSize (2 * (cntT : ℚ)) ≤ 2 * m₀ + 22 := by
    have h1 := ratSize_le_ratMaxLog (2 * (cntT : ℚ))
    have h2 := ratMaxLog_mul_le 2 (cntT : ℚ)
    have h3 : ratMaxLog (2 : ℚ) ≤ 4 := by have := ratMaxLog_two_pow_le 1; simpa using this
    have h4 := ratMaxLog_nat_cast_le cntT
    have h5 := hlogPow cntT m₀ hcntT_le; omega
  have hsz3Bad : ratSize (3 * (cntBad : ℚ)) ≤ 2 * m₀ + 24 := by
    have h1 := ratSize_le_ratMaxLog (3 * (cntBad : ℚ))
    have h2 := ratMaxLog_mul_le 3 (cntBad : ℚ)
    have h3 := ratMaxLog_le_ratSize (3 : ℚ)
    have h4 := ratMaxLog_nat_cast_le cntBad
    have h5 := hlogPow cntBad m₀ hcntBad_le; omega
  have hbadR := runsIn_ite (runsIn_var_eq (A := A) (env := e7) (i := 0) (v := boolVal maj) rfl) (by
    show RunsIn A e7 (if valIsTrue (boolVal maj) then .prim .ratSub (.mkPair (.var 1) (.var 2)) else .var 2)
      (8 * m₀ + 40) (.rat (cntBad : ℚ)) []
    cases hmaj : maj
    · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte, cntBad, bppCntBadAll,
        show bppMajBit out m₀ x = false from hmaj]
      exact runsIn_mono (runsIn_var_eq (A := A) (env := e7) (i := 2) (v := .rat (cntT : ℚ)) rfl) (by omega)
    · simp only [valIsTrue_boolVal, ↓reduceIte]
      have hsub := runsIn_prim (op := .ratSub)
        (runsIn_mkPair (runsIn_var_eq (A := A) (env := e7) (i := 1) (v := .rat ((2 : ℚ) ^ m₀)) rfl)
          (runsIn_var_eq (A := A) (env := e7) (i := 2) (v := .rat (cntT : ℚ)) rfl))
      have hEq : (2 : ℚ) ^ m₀ - (cntT : ℚ) = (cntBad : ℚ) := by
        simp only [cntBad, bppCntBadAll, show bppMajBit out m₀ x = true from hmaj, ↓reduceIte]
        rw [Nat.cast_sub hcntT_le]; push_cast; rfl
      simp only [evalPrim, valToRat, List.append_nil, hEq] at hsub
      refine runsIn_mono hsub ?_
      simp only [primCost, evalPrim, valToRat, valSize, hEq]; omega)
  simp only [List.nil_append] at hbadR
  set e8 : List Val := .rat (cntBad : ℚ) :: e7
  have hmul3 := runsIn_prim (op := .ratMul)
    (runsIn_mkPair (runsIn_const A e8 (.rat 3))
      (runsIn_var_eq (A := A) (env := e8) (i := 0) (v := .rat (cntBad : ℚ)) rfl))
  simp only [evalPrim, valToRat, List.append_nil] at hmul3
  have hguardCmp := runsIn_prim (op := .ratLe)
    (runsIn_mkPair hmul3 (runsIn_var_eq (A := A) (env := e8) (i := 2) (v := .rat ((2 : ℚ) ^ m₀)) rfl))
  have hguardEq : evalPrim .ratLe (.pair (.rat (3 * (cntBad : ℚ))) (.rat ((2 : ℚ) ^ m₀))) =
      boolVal (decide (3 * cntBad ≤ 2 ^ m₀)) := by
    simp only [evalPrim, valToRat]; congr 1
    exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
  simp only [List.append_nil] at hguardCmp
  rw [hguardEq] at hguardCmp
  set Btrial := 2 ^ m₀ * (B_out + 24 * (x.length + m₀ + m₀ + 10)) +
    (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + T + x.length + m₀ + q.length + 20)) +
    340 * (pad + e + T + x.length + m₀ + q.length + 20) +
    16 * T * (4 * m₀ + 40)
  have hiteRes : ∃ trR, RunsIn A e8
      (.ite (.prim .ratLe (.mkPair (.prim .ratMul (.mkPair (.constVal (.rat 3)) (.var 0))) (.var 2)))
        (.letIn (.prim .ratDiv (.mkPair (.var 0) (.var 2)))
          (.letIn (.call (.var 7) bppNumTrialsUnaryProg)
            (.prim .snd (.repeatW
              (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
              (bppWordStep evalOut)))))
        (.constVal (.rat 1)))
      (T * (Btrial + 1) + 5000 * (x.length + 1) + 16 * T * (4 * m₀ + 40) + 20 * (m₀ + T) + 6500)
      (.rat (bppWordMart out e pad m₀ x (charPrefix A (wordToNat q)))) trR ∧
      ∀ y ∈ trR, (∃ τ < T, ∃ j < m₀, y = bppAddr e pad x τ j) ∧ wordToNat y < wordToNat q := by
    have hpcGuard := (primCost_bool_le (.pair (.rat (3 * (cntBad : ℚ))) (.rat ((2 : ℚ) ^ m₀)))).2.2.2
    by_cases hguard : 3 * cntBad ≤ 2 ^ m₀
    · set pAll : ℚ := (cntBad : ℚ) / (2 : ℚ) ^ m₀
      have hszPAll : ratSize pAll ≤ 4 * m₀ + 20 := by
        have h1 := ratSize_le_ratMaxLog pAll
        have h2 := ratMaxLog_div_le (cntBad : ℚ) ((2 : ℚ) ^ m₀)
        have h3 := ratMaxLog_nat_cast_le cntBad
        have h4 := ratMaxLog_two_pow_le m₀
        have h5 := hlogPow cntBad m₀ hcntBad_le
        dsimp only [pAll] at h1 ⊢; omega
      have hdivP := runsIn_prim (op := .ratDiv)
        (runsIn_mkPair (runsIn_var_eq (A := A) (env := e8) (i := 0) (v := .rat (cntBad : ℚ)) rfl)
          (runsIn_var_eq (A := A) (env := e8) (i := 2) (v := .rat ((2 : ℚ) ^ m₀)) rfl))
      simp only [evalPrim, valToRat, List.append_nil] at hdivP
      set e9 : List Val := .rat pAll :: e8
      have htrials := runsIn_call (runsIn_var_eq (A := A) (env := e9) (i := 7) (v := .word x) rfl)
        (runsIn_bppNumTrialsUnaryProg A x)
      simp only [List.append_nil] at htrials
      set e10 : List Val := .word (zerosWord T) :: e9
      have hcntW := runsIn_mkPair
        (runsIn_var_eq (A := A) (env := e10) (i := 0) (v := .word (zerosWord T)) rfl)
        (runsIn_mkPair (runsIn_const A e10 (.word [])) (runsIn_const A e10 (.rat 1)))
      simp only [List.append_nil] at hcntW
      let prodAt : ℕ → ℚ := fun t =>
        ∏ τ ∈ Finset.range t, bppTrialMart out e pad m₀ x τ (charPrefix A (wordToNat q))
      have hszProd : ∀ t ≤ T, ratSize (prodAt t) ≤ 2 * (T * (4 * m₀ + 38) + 4) + 2 := by
        intro t ht
        have hml : ∀ s, ratMaxLog (prodAt s) ≤ s * (4 * m₀ + 38) + 4 := by
          intro s; induction s with
          | zero => simp [prodAt, ratMaxLog]; decide
          | succ s ih =>
              have hpr : prodAt (s + 1) = prodAt s *
                  bppTrialMart out e pad m₀ x s (charPrefix A (wordToNat q)) := by
                simp [prodAt, Finset.prod_range_succ]
              rw [hpr]
              have hm := ratMaxLog_mul_le (prodAt s) (bppTrialMart out e pad m₀ x s (charPrefix A (wordToNat q)))
              have ht' := ratMaxLog_bppTrialMart_le out e pad m₀ x s (charPrefix A (wordToNat q))
              have hexp : (s + 1) * (4 * m₀ + 38) = s * (4 * m₀ + 38) + (4 * m₀ + 38) :=
                Nat.succ_mul s (4 * m₀ + 38)
              omega
        have h1 := ratSize_le_ratMaxLog (prodAt t)
        have h2 := hml t
        have h3 : t * (4 * m₀ + 38) ≤ T * (4 * m₀ + 38) := Nat.mul_le_mul_right _ ht
        omega
      have hstepW : ∀ τ acc, τ < (zerosWord T).length →
          acc = .pair (.word (zerosWord τ)) (.rat (prodAt τ)) →
          ∃ acc' tr', RunsIn A (acc :: e10) (bppWordStep evalOut) Btrial acc' tr' ∧
            acc' = .pair (.word (zerosWord (τ + 1))) (.rat (prodAt (τ + 1))) ∧
            ∀ y ∈ tr', (∃ τ' < T, ∃ j < m₀, y = bppAddr e pad x τ' j) ∧ wordToNat y < wordToNat q := by
        intro τ acc hτ hacc; subst hacc
        have hτT : τ < T := by simpa [zerosWord] using hτ
        set w0 : List Val := .pair (.word (zerosWord τ)) (.rat (prodAt τ)) :: e10
        have htauR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := w0) (i := 0)
          (v := .pair (.word (zerosWord τ)) (.rat (prodAt τ))) rfl)
        simp only [evalPrim] at htauR
        set w1 : List Val := .word (zerosWord τ) :: w0
        have hprW := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := w1) (i := 1)
          (v := .pair (.word (zerosWord τ)) (.rat (prodAt τ))) rfl)
        simp only [evalPrim] at hprW
        set w2 : List Val := .rat (prodAt τ) :: w1
        set pref1 := pref0 ++ zerosWord τ ++ [true]
        have hpref1_eq : pref0 ++ (zerosWord τ ++ [true]) = pref1 := by simp [pref1, List.append_assoc]
        have hpref1_len : pref1.length = pad + e + τ + 3 := by
          simp only [pref1, hpref0_len, zerosWord, List.length_append, List.length_replicate,
            List.length_singleton]; omega
        have hpref1R := runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := w2) (i := 10) (v := .word pref0) rfl)
            (runsIn_prim (op := .concatWord)
              (runsIn_mkPair (runsIn_var_eq (A := A) (env := w2) (i := 1) (v := .word (zerosWord τ)) rfl)
                (runsIn_const A w2 (.word [true])))))
        simp only [evalPrim, valToWord, List.append_nil, hpref1_eq] at hpref1R
        set w3 : List Val := .word pref1 :: w2
        rcases runsIn_bppTrialMartProg A evalOut out e pad m₀ τ B_out q x hguard heval with ⟨trT, htrRun, htrQ⟩
        have htCall := runsIn_call
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := w3) (i := 13) (v := .word q) rfl)
            (runsIn_mkPair (runsIn_var_eq (A := A) (env := w3) (i := 12) (v := .word x) rfl)
              (runsIn_mkPair (runsIn_var_eq (A := A) (env := w3) (i := 0) (v := .word pref1) rfl)
                (runsIn_mkPair (runsIn_var_eq (A := A) (env := w3) (i := 10) (v := .word (zerosWord m₀)) rfl)
                  (runsIn_mkPair (runsIn_var_eq (A := A) (env := w3) (i := 7) (v := boolVal maj) rfl)
                    (runsIn_var_eq (A := A) (env := w3) (i := 5) (v := .rat pAll) rfl))))))
          htrRun
        simp only [List.nil_append] at htCall
        set tVal := bppTrialMart out e pad m₀ x τ (charPrefix A (wordToNat q))
        set w4 : List Val := .rat tVal :: w3
        have hcfW := runsIn_prim (op := .consFalse)
          (runsIn_var_eq (A := A) (env := w4) (i := 3) (v := .word (zerosWord τ)) rfl)
        have hzwT : false :: zerosWord τ = zerosWord (τ + 1) := rfl
        simp only [evalPrim, valToWord, hzwT] at hcfW
        have hmulP := runsIn_prim (op := .ratMul)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := w4) (i := 2) (v := .rat (prodAt τ)) rfl)
            (runsIn_var_eq (A := A) (env := w4) (i := 0) (v := .rat tVal) rfl))
        have hprodNext : prodAt τ * tVal = prodAt (τ + 1) := by
          simp [prodAt, tVal, Finset.prod_range_succ]
        simp only [evalPrim, valToRat, List.append_nil, hprodNext] at hmulP
        have hpairW := runsIn_mkPair hcfW hmulP
        have hfullW := runsIn_letIn htauR (runsIn_letIn hprW (runsIn_letIn hpref1R (runsIn_letIn htCall hpairW)))
        simp only [List.nil_append, List.append_nil] at hfullW
        refine ⟨_, trT, runsIn_mono hfullW ?_, rfl, fun y hy => ?_⟩
        · have hszP0 := hszProd τ (by omega)
          have hszP1 := hszProd (τ + 1) (by omega)
          have hszTVal : ratSize tVal ≤ 8 * m₀ + 76 :=
            le_trans (ratSize_le_ratMaxLog _) (by
              have := ratMaxLog_bppTrialMart_le out e pad m₀ x τ (charPrefix A (wordToNat q))
              dsimp only [tVal]; omega)
          have hszMaj : valSize (boolVal maj) ≤ 2 := valSize_boolVal_le maj
          have hmt : (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + τ + x.length + m₀ + q.length + 20)) ≤
              (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + T + x.length + m₀ + q.length + 20)) :=
            Nat.mul_le_mul_left _ (by omega)
          have hTmul : T * (4 * m₀ + 38) ≤ T * (4 * m₀ + 40) := Nat.mul_le_mul_left T (by omega)
          have h16T : 16 * T * (4 * m₀ + 40) = 16 * (T * (4 * m₀ + 40)) := Nat.mul_assoc 16 T _
          simp only [primCost, evalPrim, valToWord, valToRat, valSize, zerosWord, List.length_replicate,
            List.length_cons, List.length_append, List.length_nil, hpref0_len, hpref1_len,
            hprodNext, Btrial]
          omega
        · rcases htrQ y hy with ⟨⟨j, hj, rfl⟩, hltq⟩
          exact ⟨⟨τ, hτT, j, hj, rfl⟩, hltq⟩
      rcases runsIn_repeatW (fun τ acc => acc = .pair (.word (zerosWord τ)) (.rat (prodAt τ)))
          (fun y => (∃ τ' < T, ∃ j < m₀, y = bppAddr e pad x τ' j) ∧ wordToNat y < wordToNat q)
          hcntW (by simp [prodAt, zerosWord]) hstepW with ⟨accW, trW, hrepW, haccW, htrW⟩
      subst haccW
      simp only [zerosWord, List.length_replicate, List.nil_append] at hrepW
      have hprodEnd : prodAt T = bppWordMart out e pad m₀ x (charPrefix A (wordToNat q)) := rfl
      rw [hprodEnd] at hrepW
      have hsndW := runsIn_prim (op := .snd) hrepW
      simp only [evalPrim] at hsndW
      have htrueBr := runsIn_letIn hdivP (runsIn_letIn htrials hsndW)
      simp only [List.nil_append] at htrueBr
      have hite := runsIn_ite (e := .constVal (.rat 1)) hguardCmp (by
        simp only [decide_eq_true hguard, valIsTrue_boolVal, ↓reduceIte]; exact htrueBr)
      simp only [List.nil_append] at hite
      refine ⟨trW, runsIn_mono hite ?_, htrW⟩
      have hszEnd : ratSize (bppWordMart out e pad m₀ x (charPrefix A (wordToNat q))) ≤
          2 * (T * (4 * m₀ + 38) + 4) + 2 := hszProd T (le_refl T)
      have hTmul : T * (4 * m₀ + 38) ≤ T * (4 * m₀ + 40) := Nat.mul_le_mul_left T (by omega)
      have hT1 : 1 ≤ T := by unfold T bppNumTrials; omega
      have h1T : T * (4 * m₀ + 40) ≤ T * (Btrial + 1) :=
        Nat.mul_le_mul_left T (by dsimp only [Btrial]; omega)
      have hpcDiv : primCost .ratDiv (.pair (.rat (cntBad : ℚ)) (.rat ((2 : ℚ) ^ m₀))) = ratSize pAll := rfl
      have hpcMul3 : primCost .ratMul (.pair (.rat 3) (.rat (cntBad : ℚ))) = ratSize (3 * (cntBad : ℚ)) := rfl
      have hpcSnd : primCost .snd (.pair (.word (List.replicate T false))
          (.rat (bppWordMart out e pad m₀ x (charPrefix A (wordToNat q))))) =
          ratSize (bppWordMart out e pad m₀ x (charPrefix A (wordToNat q))) := rfl
      have h16T : 16 * T * (4 * m₀ + 40) = 16 * (T * (4 * m₀ + 40)) := Nat.mul_assoc 16 T _
      rw [hpcDiv, hpcMul3, hpcSnd]
      simp only [valSize, List.length_replicate, List.length_nil]
      omega
    · have hwm1 : bppWordMart out e pad m₀ x (charPrefix A (wordToNat q)) = 1 := by
        unfold bppWordMart
        refine Finset.prod_eq_one fun τ _ => ?_
        have hng : ¬ 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀ := hguard
        simp [bppTrialMart, hng]
      have hconst1 : RunsIn A e8 (.constVal (.rat 1)) (valSize (.rat 1) + 1)
          (.rat (bppWordMart out e pad m₀ x (charPrefix A (wordToNat q)))) [] := by
        rw [hwm1]; exact runsIn_const A e8 (.rat 1)
      have hite := runsIn_ite
        (t := .letIn (.prim .ratDiv (.mkPair (.var 0) (.var 2)))
          (.letIn (.call (.var 7) bppNumTrialsUnaryProg)
            (.prim .snd (.repeatW
              (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
              (bppWordStep evalOut))))) hguardCmp (by
        simp only [decide_eq_false hguard, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
        exact hconst1)
      simp only [List.nil_append] at hite
      refine ⟨[], runsIn_mono hite ?_, fun _ h => by cases h⟩
      have hpcMul3 : primCost .ratMul (.pair (.rat 3) (.rat (cntBad : ℚ))) = ratSize (3 * (cntBad : ℚ)) := rfl
      rw [hpcMul3]; simp only [valSize]; omega
  rcases hiteRes with ⟨trR, hiteRun, htrR⟩
  have htop := runsIn_letIn hqR (runsIn_letIn hxR (runsIn_letIn hprR (runsIn_letIn hmR
    (runsIn_letIn hcntAll (runsIn_letIn hpowM (runsIn_letIn hmajR (runsIn_letIn hbadR hiteRun)))))))
  simp only [List.nil_append] at htop
  refine ⟨trR, runsIn_mono htop ?_, htrR⟩
  have hpcMaj := (primCost_bool_le (.pair (.rat ((2 : ℚ) ^ m₀)) (.rat (2 * (cntT : ℚ))))).2.2.2
  have hpcMul2 : primCost .ratMul (.pair (.rat 2) (.rat (cntT : ℚ))) = ratSize (2 * (cntT : ℚ)) := rfl
  rw [hpcMul2]
  have hszMaj : valSize (boolVal maj) ≤ 2 := valSize_boolVal_le maj
  have hszMaj2 : valSize (boolVal (decide (valToRat (Val.rat ((2 : ℚ) ^ m₀)) ≤
      valToRat (Val.rat (2 * (cntT : ℚ)))))) ≤ 2 := valSize_boolVal_le _
  set U := 2 ^ m₀ * (B_out + 24 * (x.length + m₀ + m₀ + 10)) +
    (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + T + x.length + m₀ + q.length + 20)) +
    360 * (pad + e + T + x.length + m₀ + q.length + 20) +
    16 * T * (4 * m₀ + 40)
  have hB1 : T * (Btrial + 1) ≤ T * U :=
    Nat.mul_le_mul_left T (by dsimp only [Btrial, U]; omega)
  have hU_split : (T + 2) * U = T * U + U + U := by rw [Nat.add_mul, Nat.two_mul, ← Nat.add_assoc]
  have h2cnt : 2 ^ m₀ * (B_out + 24 * (x.length + 0 + m₀ + 10)) ≤
      2 ^ m₀ * (B_out + 24 * (x.length + m₀ + m₀ + 10)) := Nat.mul_le_mul_left _ (by omega)
  have hpowM1 : (m₀ + 1) * (6 * 2 ^ m₀ + 15) + (m₀ + 1) * (6 * m₀ + 40) ≤
      (m₀ + 1) * (6 * 2 ^ m₀ + 32 * (pad + e + T + x.length + m₀ + q.length + 20)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate, List.length_nil, hpref0_len]
  omega

/-- Decodes `bppAddr 0 pad x 0 0 = zerosWord pad ++ [true, true, true, true] ++ x` back to `some (pad, x)`. -/
def decodeBppAddr0 : Word → Option (ℕ × Word)
  | false :: rest => (decodeBppAddr0 rest).map (fun p => (p.1 + 1, p.2))
  | true :: true :: true :: true :: x => some (0, x)
  | _ => none

/-- Round-trip: `decodeBppAddr0 (bppAddr 0 pad x 0 0) = some (pad, x)`. -/
theorem decodeBppAddr0_bppAddr (pad : ℕ) (x : Word) :
    decodeBppAddr0 (bppAddr 0 pad x 0 0) = some (pad, x) := by
  induction pad with
  | zero => simp [bppAddr, zerosWord, decodeBppAddr0]
  | succ p ih =>
      have h : bppAddr 0 (p + 1) x 0 0 = false :: bppAddr 0 p x 0 0 := by
        simp [bppAddr, zerosWord, List.replicate_succ]
      rw [h, decodeBppAddr0, ih]; rfl

/-- Soundness: if `decodeBppAddr0 w = some (pad, x)`, then `w = bppAddr 0 pad x 0 0`. -/
theorem eq_bppAddr_of_decodeBppAddr0 : ∀ {w : Word} {pad : ℕ} {x : Word},
    decodeBppAddr0 w = some (pad, x) → w = bppAddr 0 pad x 0 0 := by
  intro w; induction w with
  | nil => intro _ _ h; simp [decodeBppAddr0] at h
  | cons b rest ih =>
      intro pad x h
      cases b
      · simp only [decodeBppAddr0, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨p, x'⟩, hp, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        rw [ih hp]; simp [bppAddr, zerosWord, List.replicate_succ]
      · cases rest with
        | nil => simp [decodeBppAddr0] at h
        | cons b1 r1 =>
            cases b1; simp [decodeBppAddr0] at h
            cases r1 with
            | nil => simp [decodeBppAddr0] at h
            | cons b2 r2 =>
                cases b2; simp [decodeBppAddr0] at h
                cases r2 with
                | nil => simp [decodeBppAddr0] at h
                | cons b3 x' =>
                    cases b3; simp [decodeBppAddr0] at h
                    simp only [decodeBppAddr0, Option.some.injEq] at h
                    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                    simp [bppAddr, zerosWord]

/-- Constructive weight `(1 / 2) ^ (2 * |x| + 2)` placed at index `wordToNat (bppAddr 0 (padFn x) x 0 0)`. -/
def wordBppWt (padFn : Word → ℕ) (i : ℕ) : ℚ :=
  match decodeBppAddr0 (natToWord i) with
  | some (p, x) => if p = padFn x then (1 / 2 : ℚ) ^ (2 * x.length + 2) else 0
  | none => 0

/-- Constructive component martingale `bppWordMart out 0 (padFn x) (rLenFn x) x`
at `wordToNat (bppAddr 0 (padFn x) x 0 0)`. -/
def wordBppComp (out : Word → Word → Bool) (padFn rLenFn : Word → ℕ) (i : ℕ) : RatMartingale :=
  match decodeBppAddr0 (natToWord i) with
  | some (p, x) => if p = padFn x then bppWordMart out 0 p (rLenFn x) x else fun _ => 1
  | none => fun _ => 1

private lemma one_le_two_q : (1 : ℚ) ≤ 2 := by exact_mod_cast (by decide : 1 ≤ 2)
private lemma half_nonneg : (0 : ℚ) ≤ 1 / 2 :=
  div_nonneg zero_le_one (by exact_mod_cast (by decide : 0 ≤ 2))
private lemma half_le_one : (1 / 2 : ℚ) ≤ 1 :=
  div_le_one_of_le₀ one_le_two_q (by exact_mod_cast (by decide : 0 ≤ 2))
private lemma half_mul_two : (1 / 2 : ℚ) * 2 = 1 := by rw [one_div, inv_mul_cancel₀ two_ne_zero]
private lemma half_add_half : (1 / 2 : ℚ) + 1 / 2 = 1 := add_halves 1

/-- `wordBppWt` is non-negative everywhere. -/
theorem wordBppWt_nonneg (padFn : Word → ℕ) (i : ℕ) : 0 ≤ wordBppWt padFn i := by
  unfold wordBppWt
  cases decodeBppAddr0 (natToWord i) with
  | none => exact le_refl 0
  | some px => dsimp only; split_ifs; exact pow_nonneg half_nonneg _; exact le_refl 0

/-- Boolean predicate identifying active `decodeBppAddr0` indices for `padFn`. -/
def isWordBppActive (padFn : Word → ℕ) (i : ℕ) : Bool :=
  match decodeBppAddr0 (natToWord i) with
  | some (p, x) => decide (p = padFn x)
  | none => false

/-- Every finite partial sum of `wordBppWt padFn` is at most `1`. -/
theorem wordBppWt_sum_le_one (padFn : Word → ℕ) (M : ℕ) :
    (∑ i ∈ Finset.range M, wordBppWt padFn i) ≤ 1 := by
  have hsum_len : ∀ n : ℕ, ∑ i ∈ (Finset.range (2 ^ (n + 1) - 1)).filter
      (fun j => (natToWord j).length = n), (1 / 2 : ℚ) ^ (2 * n + 2) ≤ (1 / 2 : ℚ) ^ (n + 2) := by
    intro n
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range (2 ^ (n + 1) - 1)).filter (fun j => (natToWord j).length = n)).card ≤ 2 ^ n := by
      have hsub : (Finset.range (2 ^ (n + 1) - 1)).filter (fun j => (natToWord j).length = n) ⊆
          (Finset.range (2 ^ n)).image (fun j => 2 ^ n - 1 + j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have hge := (natToWord_length_ge_iff j n).mp (le_of_eq hj.2.symm)
        have hle := (natToWord_length_le_iff j n).mp (le_of_eq hj.2)
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
        refine Finset.mem_image.mpr ⟨j - (2 ^ n - 1), Finset.mem_range.mpr ?_, by omega⟩
        rw [pow_succ] at hle; omega
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hcardQ : (((Finset.range (2 ^ (n + 1) - 1)).filter
        (fun j => (natToWord j).length = n)).card : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast hcard
    have hEq : (2 : ℚ) ^ n * (1 / 2 : ℚ) ^ (2 * n + 2) = (1 / 2 : ℚ) ^ (n + 2) := by
      rw [show 2 * n + 2 = n + (n + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_comm (2 : ℚ) _, half_mul_two, one_pow, one_mul]
    exact hEq ▸ mul_le_mul_of_nonneg_right hcardQ (pow_nonneg half_nonneg _)
  have hgeom : ∀ K : ℕ, (∑ n ∈ Finset.range K, (1 / 2 : ℚ) ^ (n + 2)) ≤ 1 := by
    intro K
    have hclosed : ∀ m : ℕ, ∑ n ∈ Finset.range m, (1 / 2 : ℚ) ^ (n + 2) = (1 / 2 : ℚ) - (1 / 2 : ℚ) ^ (m + 1) := by
      intro m; induction m with
      | zero => simp [sub_self]
      | succ m ihm =>
          have hsub : (1 / 2 : ℚ) ^ (m + 1) - (1 / 2 : ℚ) ^ (m + 1) * (1 / 2) =
              (1 / 2 : ℚ) ^ (m + 1) * (1 / 2) := by
            rw [sub_eq_iff_eq_add, ← mul_add, half_add_half, mul_one]
          rw [Finset.sum_range_succ, ihm, pow_succ _ (m + 1), sub_add, hsub]
    rw [hclosed K]
    exact le_trans (sub_le_self _ (pow_nonneg half_nonneg _)) half_le_one
  let active := (Finset.range M).filter (fun i => isWordBppActive padFn i = true)
  have hsum_act : ∑ i ∈ Finset.range M, wordBppWt padFn i =
      ∑ i ∈ active, (1 / 2 : ℚ) ^ (2 * (match decodeBppAddr0 (natToWord i) with
        | some (_, x) => x.length | none => 0) + 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => isWordBppActive padFn i = true)]
    have hzero : ∑ i ∈ (Finset.range M).filter (fun i => ¬ isWordBppActive padFn i = true),
        wordBppWt padFn i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi2 : ¬ isWordBppActive padFn i = true := (Finset.mem_filter.mp hi).2
      unfold isWordBppActive at hi2
      unfold wordBppWt
      cases hd : decodeBppAddr0 (natToWord i) with
      | none => rfl
      | some px =>
          rw [hd] at hi2
          have hne : px.1 ≠ padFn px.2 := by simpa using hi2
          simp [hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : isWordBppActive padFn i = true := (Finset.mem_filter.mp hi).2
    unfold isWordBppActive at hi2
    unfold wordBppWt
    cases hd : decodeBppAddr0 (natToWord i) with
    | none => rw [hd] at hi2; simp at hi2
    | some px =>
        rw [hd] at hi2
        have hp : px.1 = padFn px.2 := by simpa using hi2
        simp [hp]
  rw [hsum_act]
  let f : ℕ → ℕ := fun i => match decodeBppAddr0 (natToWord i) with | some (_, x) => wordToNat x | none => 0
  have hf_inj : Set.InjOn f (active : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1a : isWordBppActive padFn i₁ = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have h2a : isWordBppActive padFn i₂ = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    unfold isWordBppActive at h1a h2a
    cases h1 : decodeBppAddr0 (natToWord i₁) with
    | none => rw [h1] at h1a; simp at h1a
    | some px1 =>
      cases h2 : decodeBppAddr0 (natToWord i₂) with
      | none => rw [h2] at h2a; simp at h2a
      | some px2 =>
        rw [h1] at h1a; rw [h2] at h2a
        have hx : px1.2 = px2.2 := wordToNat_injective (by simpa [f, h1, h2] using heq)
        have hp : px1.1 = px2.1 := by
          have hp1 : px1.1 = padFn px1.2 := by simpa using h1a
          have hp2 : px2.1 = padFn px2.2 := by simpa using h2a
          rw [hp1, hp2, hx]
        have hw1 := eq_bppAddr_of_decodeBppAddr0 h1
        have hw2 := eq_bppAddr_of_decodeBppAddr0 h2
        have hnw : natToWord i₁ = natToWord i₂ := by rw [hw1, hw2, hp, hx]
        exact natToWord_injective hnw
  have hle_img : ∑ i ∈ active, (1 / 2 : ℚ) ^ (2 * (match decodeBppAddr0 (natToWord i) with
      | some (_, x) => x.length | none => 0) + 2) ≤
      ∑ j ∈ Finset.range (2 ^ (M + 1) - 1), (1 / 2 : ℚ) ^ (2 * (natToWord j).length + 2) := by
    have hrew : ∑ i ∈ active, (1 / 2 : ℚ) ^ (2 * (match decodeBppAddr0 (natToWord i) with
        | some (_, x) => x.length | none => 0) + 2) =
        ∑ j ∈ active.image f, (1 / 2 : ℚ) ^ (2 * (natToWord j).length + 2) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : isWordBppActive padFn i = true := (Finset.mem_filter.mp hi).2
      unfold isWordBppActive at hi2
      cases h1 : decodeBppAddr0 (natToWord i) with
      | none => rw [h1] at hi2; simp at hi2
      | some px => simp [f, h1, natToWord_wordToNat]
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg half_nonneg _)
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi1 : i < M := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi2 : isWordBppActive padFn i = true := (Finset.mem_filter.mp hi).2
    unfold isWordBppActive at hi2
    cases h1 : decodeBppAddr0 (natToWord i) with
    | none => rw [h1] at hi2; simp at hi2
    | some px =>
        simp only [f, h1, Finset.mem_range]
        have hw := eq_bppAddr_of_decodeBppAddr0 h1
        have hlt : px.2.length < (natToWord i).length := by rw [hw, bppAddr_length]; omega
        have hwi : wordToNat px.2 < i := by
          have := wordToNat_length_lt hlt; rwa [wordToNat_natToWord] at this
        have hMlt : M ≤ 2 ^ (M + 1) - 1 := by
          have h1' := nat_le_two_pow M; have h2' : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ]; omega
        omega
  have hpart : ∑ j ∈ Finset.range (2 ^ (M + 1) - 1), (1 / 2 : ℚ) ^ (2 * (natToWord j).length + 2) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ (Finset.range (2 ^ (M + 1) - 1)).filter
        (fun j => (natToWord j).length = n), (1 / 2 : ℚ) ^ (2 * n + 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => (natToWord j).length) (t := Finset.range (M + 1))]
    · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      have := (natToWord_length_le_iff j M).mpr hj
      omega
  have hbound : ∑ n ∈ Finset.range (M + 1), ∑ j ∈ (Finset.range (2 ^ (M + 1) - 1)).filter
      (fun j => (natToWord j).length = n), (1 / 2 : ℚ) ^ (2 * n + 2) ≤
      ∑ n ∈ Finset.range (M + 1), (1 / 2 : ℚ) ^ (n + 2) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : (Finset.range (2 ^ (M + 1) - 1)).filter (fun j => (natToWord j).length = n) ⊆
        (Finset.range (2 ^ (n + 1) - 1)).filter (fun j => (natToWord j).length = n) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨(natToWord_length_le_iff j n).mp (le_of_eq hj.2), hj.2⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg half_nonneg _)) (hsum_len n)
  exact le_trans hle_img (by rw [hpart]; exact le_trans hbound (hgeom (M + 1)))

/-- `sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn)` is an exact rational martingale. -/
theorem isMartingale_sparseSumMart_wordBpp (out : Word → Word → Bool) (padFn rLenFn : Word → ℕ) :
    IsMartingale (sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn)) := by
  refine isMartingale_sparseSumMart (wordBppWt_nonneg padFn) (wordBppWt_sum_le_one padFn)
    (fun i => ?_) (fun i w hle => ?_)
  · unfold wordBppComp
    cases decodeBppAddr0 (natToWord i) with
    | none => exact isMartingale_const zero_le_one
    | some px =>
        dsimp only; split_ifs
        · exact isMartingale_bppWordMart out 0 px.1 (rLenFn px.2) px.2
        · exact isMartingale_const zero_le_one
  · unfold wordBppComp
    cases hd : decodeBppAddr0 (natToWord i) with
    | none => rfl
    | some px =>
        dsimp only; split_ifs with hp
        · have hw := eq_bppAddr_of_decodeBppAddr0 hd
          have hiEq : wordToNat (bppAddr 0 px.1 px.2 0 0) = i := by rw [← hw, wordToNat_natToWord]
          exact bppWordMart_eq_one_of_le out 0 px.1 (rLenFn px.2) px.2 w (by omega)
        · rfl

/-- Evaluates `sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn)` at `charPrefix A (wordToNat q)`
as a finite loop over `x = natToWord 0, ..., natToWord (K - 1)` whenever all active `x` satisfy `wordToNat x < K`. -/
theorem sparseSumMart_wordBpp_eq_sum_range (out : Word → Word → Bool) (padFn rLenFn : Word → ℕ)
    (A : Oracle) (q : Word) (K : ℕ)
    (hK : ∀ x : Word, wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q → wordToNat x < K) :
    sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn) (charPrefix A (wordToNat q)) =
      1 + ∑ j ∈ Finset.range K,
        if wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q then
          (1 / 2 : ℚ) ^ (2 * (natToWord j).length + 2) *
            (bppWordMart out 0 (padFn (natToWord j)) (rLenFn (natToWord j)) (natToWord j)
              (charPrefix A (wordToNat q)) - 1)
        else 0 := by
  unfold sparseSumMart
  rw [charPrefix_length]
  congr 1
  let g : ℕ → ℕ := fun j => wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0)
  have hg_inj : Function.Injective g := fun j₁ j₂ h => by
    have := (bppAddr_injective (wordToNat_injective h)).2.2.2.2
    exact natToWord_injective this
  let S := (Finset.range K).filter (fun j => g j < wordToNat q)
  rw [← Finset.sum_filter (s := Finset.range K) (p := fun j => g j < wordToNat q)]
  have himg : S.image g = (Finset.range (wordToNat q)).filter (fun i => isWordBppActive padFn i = true) := by
    ext i; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, hlt⟩, rfl⟩
      refine ⟨hlt, ?_⟩
      unfold isWordBppActive
      simp only [g, natToWord_wordToNat, decodeBppAddr0_bppAddr, decide_true]
    · rintro ⟨hlt, hdec⟩
      unfold isWordBppActive at hdec
      cases hd : decodeBppAddr0 (natToWord i) with
      | none => rw [hd] at hdec; simp at hdec
      | some px =>
          rw [hd] at hdec
          have hp : px.1 = padFn px.2 := by simpa using hdec
          have hw := eq_bppAddr_of_decodeBppAddr0 hd
          have hi : i = wordToNat (bppAddr 0 (padFn px.2) px.2 0 0) := by
            rw [← hp, ← hw, wordToNat_natToWord]
          refine ⟨wordToNat px.2, ⟨hK px.2 (hi ▸ hlt), ?_⟩, ?_⟩
          · simpa [g, natToWord_wordToNat, ← hi] using hlt
          · simp [g, natToWord_wordToNat, ← hi]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (wordToNat q)) (fun i => isWordBppActive padFn i = true)]
  have hzero : ∑ i ∈ (Finset.range (wordToNat q)).filter (fun i => ¬ isWordBppActive padFn i = true),
      wordBppWt padFn i * (wordBppComp out padFn rLenFn i (charPrefix A (wordToNat q)) - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi2 : ¬ isWordBppActive padFn i = true := (Finset.mem_filter.mp hi).2
    unfold isWordBppActive at hi2
    unfold wordBppWt
    cases hd : decodeBppAddr0 (natToWord i) with
    | none => simp
    | some px =>
        rw [hd] at hi2
        have hne : px.1 ≠ padFn px.2 := by simpa using hi2
        simp [hne]
  rw [hzero, add_zero, ← himg, Finset.sum_image (fun a _ b _ h => hg_inj h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wordBppWt, wordBppComp, g, natToWord_wordToNat, decodeBppAddr0_bppAddr, ↓reduceIte]

/-- Generic loop step evaluating `wordBppSumProg` over words `x = natToWord 0, ..., natToWord (K - 1)`. -/
def wordBppSumStep (evalOut pPad pRLen : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.letIn (.call (.mkPair (.var 4) (.var 1)) pPad)
        (.letIn (.prim .concatWord (.mkPair (.var 0) (.constVal (.word [true, true]))))
          (.letIn (.prim .concatWord (.mkPair (.var 0)
              (.prim .concatWord (.mkPair (.constVal (.word [true, true])) (.var 3)))))
            (.mkPair (.prim .nextW (.var 4))
              (.ite (.prim .ltWord (.mkPair (.var 0) (.var 7)))
                (.letIn (.call (.mkPair (.var 7) (.var 4)) pRLen)
                  (.letIn (.call (.mkPair (.var 8) (.mkPair (.var 5) (.mkPair (.var 2) (.var 0))))
                      (bppWordMartProg evalOut))
                    (.letIn (.call (.prim .consFalse (.prim .consFalse
                        (.prim .doubleBits (.prim .wordLenUnary (.var 6)))))
                        halfPowRatProg)
                      (.prim .ratAdd (.mkPair (.var 6)
                        (.prim .ratMul (.mkPair (.var 0) (.prim .ratSub (.mkPair (.var 1) (.constVal (.rat 1)))))))))))
                (.var 3)))))))

/-- Generic `WordProg` computing `sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn)` on `[.word q]`. -/
def wordBppSumProg (evalOut pPad pRLen pCount : WordProg) : WordProg :=
  .letIn pCount
    (.prim .snd (.repeatW (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
      (wordBppSumStep evalOut pPad pRLen)))

/-- Reusable correctness, query discipline, and fuel theorem for `wordBppSumProg`. -/
theorem runsIn_wordBppSumProg (A : Oracle) (evalOut pPad pRLen pCount : WordProg)
    (out : Word → Word → Bool) (padFn rLenFn : Word → ℕ) (padEff : Word → ℕ)
    (q : Word) (K L M_r P_max B_out B_pad B_rlen B_cnt : ℕ)
    (hK : ∀ x : Word, wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q → wordToNat x < K)
    (hL : ∀ j < K, (natToWord j).length ≤ L)
    (hPadEff : ∀ j < K,
      let x := natToWord j
      padEff x ≤ P_max ∧
      (wordToNat (bppAddr 0 (padEff x) x 0 0) < wordToNat q ↔ wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q) ∧
      (wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q → padEff x = padFn x ∧ rLenFn x ≤ M_r))
    (hpCnt : RunsIn A [.word q] pCount B_cnt (.word (zerosWord K)) [])
    (hpPad : ∀ j < K, RunsIn A [.pair (.word q) (.word (natToWord j))] pPad B_pad
      (.word (zerosWord (padEff (natToWord j)))) [])
    (hpRLen : ∀ j < K, wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q →
      RunsIn A [.pair (.word q) (.word (natToWord j))] pRLen B_rlen
        (.word (zerosWord (rLenFn (natToWord j)))) [])
    (heval : ∀ j < K, wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q →
      ∀ r : Word, r.length = rLenFn (natToWord j) →
        RunsIn A [.pair (.word (natToWord j)) (.word r)] evalOut B_out (boolVal (out (natToWord j) r)) []) :
    ∃ tr, RunsIn A [.word q] (wordBppSumProg evalOut pPad pRLen pCount)
        (B_cnt + K * (B_pad + B_rlen +
          (bppNumTrials L + 2) *
            (2 ^ M_r * (B_out + 24 * (L + M_r + M_r + 10)) +
              (M_r + 1) * (6 * 2 ^ M_r + 32 * (P_max + bppNumTrials L + L + M_r + q.length + 20)) +
              360 * (P_max + bppNumTrials L + L + M_r + q.length + 20) +
              16 * bppNumTrials L * (4 * M_r + 40)) +
          24 * K * (bppNumTrials L * (4 * M_r + 38) + 2 * L + 24) +
          (2 * L + 3) * (6 * (2 * L + 2) + 40) +
          6000 * (L + 1) + 60 * (P_max + L + q.length) + 12000) +
          4 * K * (bppNumTrials L * (4 * M_r + 38) + 2 * L + 24) + 200)
        (.rat (sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn) (charPrefix A (wordToNat q)))) tr ∧
      ∀ y ∈ tr, wordToNat y < wordToNat q := by
  set T := bppNumTrials L
  set D_term := T * (4 * M_r + 38) + 2 * L + 24
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  let termAt : ℕ → ℚ := fun j =>
    if wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q then
      (1 / 2 : ℚ) ^ (2 * (natToWord j).length + 2) *
        (bppWordMart out 0 (padFn (natToWord j)) (rLenFn (natToWord j)) (natToWord j)
          (charPrefix A (wordToNat q)) - 1)
    else 0
  let sumAt : ℕ → ℚ := fun j => 1 + ∑ i ∈ Finset.range j, termAt i
  have hmlTerm : ∀ j < K, ratMaxLog (termAt j) ≤ D_term - 4 := by
    intro j hj
    by_cases hact : wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q
    · simp only [termAt, hact, ↓reduceIte]
      have hxL := hL j hj
      have hMr := ((hPadEff j hj).2.2 hact).2
      have hTle : bppNumTrials (natToWord j).length ≤ T := by unfold T bppNumTrials; omega
      have hmlW := ratMaxLog_bppWordMart_le out 0 (padFn (natToWord j)) (rLenFn (natToWord j))
        (natToWord j) (charPrefix A (wordToNat q))
      have hmlW' : ratMaxLog (bppWordMart out 0 (padFn (natToWord j)) (rLenFn (natToWord j))
          (natToWord j) (charPrefix A (wordToNat q))) ≤ T * (4 * M_r + 38) + 4 := by
        have h1 : bppNumTrials (natToWord j).length * (4 * rLenFn (natToWord j) + 38) ≤ T * (4 * M_r + 38) :=
          Nat.mul_le_mul hTle (by omega)
        omega
      have hmlSub : ratMaxLog (bppWordMart out 0 (padFn (natToWord j)) (rLenFn (natToWord j))
          (natToWord j) (charPrefix A (wordToNat q)) - 1) ≤ T * (4 * M_r + 38) + 11 := by
        rw [sub_eq_add_neg]
        have h1 := ratMaxLog_add_le (bppWordMart out 0 (padFn (natToWord j)) (rLenFn (natToWord j))
          (natToWord j) (charPrefix A (wordToNat q))) (-1)
        have h2 : ratMaxLog (-1 : ℚ) ≤ 4 := by simp [ratMaxLog]; decide
        omega
      have hmlH := ratMaxLog_half_pow (2 * (natToWord j).length + 2)
      have hmlM := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (2 * (natToWord j).length + 2))
        (bppWordMart out 0 (padFn (natToWord j)) (rLenFn (natToWord j)) (natToWord j)
          (charPrefix A (wordToNat q)) - 1)
      dsimp only [D_term]; omega
    · have h0 : ratMaxLog 0 ≤ 2 := by simp [ratMaxLog]; decide
      simp only [termAt, hact, ↓reduceIte]; dsimp only [D_term]; omega
  have hmlSum : ∀ j ≤ K, ratMaxLog (sumAt j) ≤ j * D_term + 4 := by
    intro j; induction j with
    | zero => intro _; simp [sumAt, ratMaxLog]; decide
    | succ j ih =>
        intro hj
        have hEq : sumAt (j + 1) = sumAt j + termAt j := by
          simp only [sumAt, Finset.sum_range_succ, add_assoc]
        rw [hEq]
        have h1 := ratMaxLog_add_le (sumAt j) (termAt j)
        have h2 := ih (by omega)
        have h3 := hmlTerm j (by omega)
        have h4 : (j + 1) * D_term = j * D_term + D_term := Nat.succ_mul j D_term
        omega
  have hszSum : ∀ j ≤ K, ratSize (sumAt j) ≤ 2 * (K * D_term) + 12 := by
    intro j hj
    have h1 := ratSize_le_ratMaxLog (sumAt j)
    have h2 := hmlSum j hj
    have h3 : j * D_term ≤ K * D_term := Nat.mul_le_mul_right D_term hj
    omega
  set e1 : List Val := [.word (zerosWord K), .word q]
  have hcntR := runsIn_mkPair (runsIn_var_eq (A := A) (env := e1) (i := 0) (v := .word (zerosWord K)) rfl)
    (runsIn_mkPair (runsIn_const A e1 (.word [])) (runsIn_const A e1 (.rat 1)))
  simp only [List.append_nil] at hcntR
  set Bwm := (T + 2) *
    (2 ^ M_r * (B_out + 24 * (L + M_r + M_r + 10)) +
      (M_r + 1) * (6 * 2 ^ M_r + 32 * (P_max + T + L + M_r + q.length + 20)) +
      360 * (P_max + T + L + M_r + q.length + 20) +
      16 * T * (4 * M_r + 40)) +
    6000 * (L + 1) + 8000
  set Bstep := B_pad + B_rlen + Bwm + 24 * K * D_term +
    (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 2000
  have hstep : ∀ j acc, j < (zerosWord K).length →
      acc = .pair (.word (natToWord j)) (.rat (sumAt j)) →
      ∃ acc' tr', RunsIn A (acc :: e1) (wordBppSumStep evalOut pPad pRLen) Bstep acc' tr' ∧
        acc' = .pair (.word (natToWord (j + 1))) (.rat (sumAt (j + 1))) ∧
        ∀ y ∈ tr', wordToNat y < wordToNat q := by
    intro j acc hj hacc; subst hacc
    have hjK : j < K := by simpa [zerosWord] using hj
    set x := natToWord j
    have hxL : x.length ≤ L := hL j hjK
    have hnxL : (natToWord (j + 1)).length ≤ L + 1 := by
      have h1 : nextWord x = natToWord (j + 1) := by simp [nextWord, x, wordToNat_natToWord]
      rw [← h1]; exact le_trans (nextWord_length_le x) (by omega)
    have hpe := hPadEff j hjK
    set p0 := padEff x
    have hp0_le : p0 ≤ P_max := hpe.1
    set s0 : List Val := .pair (.word x) (.rat (sumAt j)) :: e1
    have hxR := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s0) (i := 0)
      (v := .pair (.word x) (.rat (sumAt j))) rfl)
    simp only [evalPrim] at hxR
    set s1 : List Val := .word x :: s0
    have htotR := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := s1) (i := 1)
      (v := .pair (.word x) (.rat (sumAt j))) rfl)
    simp only [evalPrim] at htotR
    set s2 : List Val := .rat (sumAt j) :: s1
    have hpadR := runsIn_call
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s2) (i := 4) (v := .word q) rfl)
        (runsIn_var_eq (A := A) (env := s2) (i := 1) (v := .word x) rfl))
      (hpPad j hjK)
    simp only [List.append_nil] at hpadR
    set s3 : List Val := .word (zerosWord p0) :: s2
    set pref0 := zerosWord p0 ++ [true, true]
    have hpref0_eq : zerosWord p0 ++ [true] ++ zerosWord 0 ++ [true] = pref0 := by simp [pref0, zerosWord]
    have hpref0_len : pref0.length = p0 + 2 := by simp [pref0, zerosWord]
    have hpref0R := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s3) (i := 0) (v := .word (zerosWord p0)) rfl)
        (runsIn_const A s3 (.word [true, true])))
    simp only [evalPrim, valToWord, List.append_nil] at hpref0R
    set s4 : List Val := .word pref0 :: s3
    set addr0 := bppAddr 0 p0 x 0 0
    have haddr0_eq : pref0 ++ ([true, true] ++ x) = addr0 := by simp [addr0, bppAddr, pref0, zerosWord]
    have haddr0_len : addr0.length = p0 + x.length + 4 := by simp [addr0, bppAddr_length]
    have haddr0R := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s4) (i := 0) (v := .word pref0) rfl)
        (runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_const A s4 (.word [true, true]))
            (runsIn_var_eq (A := A) (env := s4) (i := 3) (v := .word x) rfl))))
    simp only [evalPrim, valToWord, List.append_nil, haddr0_eq] at haddr0R
    set s5 : List Val := .word addr0 :: s4
    have hnxR := runsIn_prim (op := .nextW) (runsIn_var_eq (A := A) (env := s5) (i := 4) (v := .word x) rfl)
    have hnxEq : nextWord x = natToWord (j + 1) := by simp [nextWord, x, wordToNat_natToWord]
    simp only [evalPrim, valToWord, hnxEq] at hnxR
    have hlt := runsIn_prim (op := .ltWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s5) (i := 0) (v := .word addr0) rfl)
        (runsIn_var_eq (A := A) (env := s5) (i := 7) (v := .word q) rfl))
    have hltEq : evalPrim .ltWord (.pair (.word addr0) (.word q)) =
        boolVal (decide (wordToNat addr0 < wordToNat q)) := rfl
    simp only [List.append_nil] at hlt
    rw [hltEq] at hlt
    have hpcLt := (primCost_bool_le (.pair (.word addr0) (.word q))).1
    have hbranch : ∃ trB, RunsIn A s5
        (.ite (.prim .ltWord (.mkPair (.var 0) (.var 7)))
          (.letIn (.call (.mkPair (.var 7) (.var 4)) pRLen)
            (.letIn (.call (.mkPair (.var 8) (.mkPair (.var 5) (.mkPair (.var 2) (.var 0)))) (bppWordMartProg evalOut))
              (.letIn (.call (.prim .consFalse (.prim .consFalse (.prim .doubleBits (.prim .wordLenUnary (.var 6)))))
                  halfPowRatProg)
                (.prim .ratAdd (.mkPair (.var 6)
                  (.prim .ratMul (.mkPair (.var 0) (.prim .ratSub (.mkPair (.var 1) (.constVal (.rat 1)))))))))))
          (.var 3))
        (B_rlen + Bwm + 18 * K * D_term + (2 * L + 3) * (6 * (2 * L + 2) + 40) + 24 * (P_max + L + q.length) + 600)
        (.rat (sumAt (j + 1))) trB ∧
        ∀ y ∈ trB, wordToNat y < wordToNat q := by
      by_cases hact : wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q
      · have hactEff : wordToNat addr0 < wordToNat q := hpe.2.1.mpr hact
        have hpEq : p0 = padFn x := (hpe.2.2 hact).1
        have hMr : rLenFn x ≤ M_r := (hpe.2.2 hact).2
        have hrlR := runsIn_call
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s5) (i := 7) (v := .word q) rfl)
            (runsIn_var_eq (A := A) (env := s5) (i := 4) (v := .word x) rfl))
          (hpRLen j hjK hact)
        simp only [List.append_nil] at hrlR
        set m0 := rLenFn x
        set s6 : List Val := .word (zerosWord m0) :: s5
        rcases runsIn_bppWordMartProg A evalOut out 0 p0 m0 B_out q x (heval j hjK hact) with ⟨trW, hwmRun, htrW⟩
        rw [hpref0_eq] at hwmRun
        have hwmCall := runsIn_call
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s6) (i := 8) (v := .word q) rfl)
            (runsIn_mkPair (runsIn_var_eq (A := A) (env := s6) (i := 5) (v := .word x) rfl)
              (runsIn_mkPair (runsIn_var_eq (A := A) (env := s6) (i := 2) (v := .word pref0) rfl)
                (runsIn_var_eq (A := A) (env := s6) (i := 0) (v := .word (zerosWord m0)) rfl))))
          hwmRun
        simp only [List.nil_append] at hwmCall
        set wVal := bppWordMart out 0 p0 m0 x (charPrefix A (wordToNat q))
        set s7 : List Val := .rat wVal :: s6
        have hwlX := runsIn_prim (op := .wordLenUnary) (runsIn_var_eq (A := A) (env := s7) (i := 6) (v := .word x) rfl)
        simp only [evalPrim, valToWord] at hwlX
        have hdbl := runsIn_prim (op := .doubleBits) hwlX
        simp only [evalPrim, valToWord, doubleWordBits_zerosWord] at hdbl
        have hcf1 := runsIn_prim (op := .consFalse) hdbl
        have hzw1 : false :: zerosWord (2 * x.length) = zerosWord (2 * x.length + 1) := rfl
        simp only [evalPrim, valToWord, hzw1] at hcf1
        have hcf2 := runsIn_prim (op := .consFalse) hcf1
        have hzw2 : false :: zerosWord (2 * x.length + 1) = zerosWord (2 * x.length + 2) := rfl
        simp only [evalPrim, valToWord, hzw2] at hcf2
        have hwtCall := runsIn_call hcf2 (runsIn_halfPowRatProg A (2 * x.length + 2))
        simp only [List.append_nil] at hwtCall
        set s8 : List Val := .rat ((1 / 2 : ℚ) ^ (2 * x.length + 2)) :: s7
        have hsub1 := runsIn_prim (op := .ratSub)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s8) (i := 1) (v := .rat wVal) rfl)
            (runsIn_const A s8 (.rat 1)))
        simp only [evalPrim, valToRat, List.append_nil] at hsub1
        have hmulW := runsIn_prim (op := .ratMul)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s8) (i := 0)
            (v := .rat ((1 / 2 : ℚ) ^ (2 * x.length + 2))) rfl) hsub1)
        simp only [evalPrim, valToRat, List.append_nil] at hmulW
        have haddS := runsIn_prim (op := .ratAdd)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s8) (i := 6) (v := .rat (sumAt j)) rfl) hmulW)
        have hsumNext : sumAt j + (1 / 2 : ℚ) ^ (2 * x.length + 2) * (wVal - 1) = sumAt (j + 1) := by
          simp only [sumAt, Finset.sum_range_succ, termAt, hact, ↓reduceIte, wVal, hpEq, x, m0, add_assoc]
        simp only [evalPrim, valToRat, List.append_nil, hsumNext] at haddS
        have htrueBr := runsIn_letIn hrlR (runsIn_letIn hwmCall (runsIn_letIn hwtCall haddS))
        simp only [List.nil_append, List.append_nil] at htrueBr
        have hite := runsIn_ite (e := .var 3) hlt (by
          rw [valIsTrue_boolVal, decide_eq_true hactEff]; exact htrueBr)
        simp only [List.nil_append] at hite
        refine ⟨trW, runsIn_mono hite ?_, fun y hy => (htrW y hy).2⟩
        have hszW : ratSize wVal ≤ 2 * D_term := by
          have h1 := ratSize_le_ratMaxLog wVal
          have h2 := ratMaxLog_bppWordMart_le out 0 p0 m0 x (charPrefix A (wordToNat q))
          have h3 : bppNumTrials x.length * (4 * m0 + 38) ≤ T * (4 * M_r + 38) :=
            Nat.mul_le_mul (by unfold T bppNumTrials; omega) (by omega)
          dsimp only [wVal, D_term] at h1 ⊢; omega
        have hszSub : ratSize (wVal - 1) ≤ 2 * D_term := by
          have h1 := ratSize_le_ratMaxLog (wVal - 1)
          have h2 := ratMaxLog_add_le wVal (-1)
          have h3 : ratMaxLog (-1 : ℚ) ≤ 4 := by simp [ratMaxLog]; decide
          have h4 := ratMaxLog_bppWordMart_le out 0 p0 m0 x (charPrefix A (wordToNat q))
          have h5 : bppNumTrials x.length * (4 * m0 + 38) ≤ T * (4 * M_r + 38) :=
            Nat.mul_le_mul (by unfold T bppNumTrials; omega) (by omega)
          rw [sub_eq_add_neg] at h1 ⊢; dsimp only [wVal, D_term] at h1 h2 ⊢; omega
        have hszWt : ratSize ((1 / 2 : ℚ) ^ (2 * x.length + 2)) ≤ 4 * L + 8 :=
          le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow (2 * x.length + 2); omega)
        have hszTm : ratSize ((1 / 2 : ℚ) ^ (2 * x.length + 2) * (wVal - 1)) ≤ 2 * D_term := by
          have hEq : (1 / 2 : ℚ) ^ (2 * x.length + 2) * (wVal - 1) = termAt j := by
            simp only [termAt, hact, ↓reduceIte, wVal, hpEq, x, m0]
          rw [hEq]; exact le_trans (ratSize_le_ratMaxLog _) (by have := hmlTerm j hjK; omega)
        have hszS0 := hszSum j (by omega)
        have hszS1 := hszSum (j + 1) (by omega)
        have hD_KD : D_term ≤ K * D_term := Nat.le_mul_of_pos_left D_term (by omega)
        have hT_le : bppNumTrials x.length ≤ T := by unfold T bppNumTrials; omega
        have hBwm_le : (bppNumTrials x.length + 2) *
            (2 ^ m0 * (B_out + 24 * (x.length + m0 + m0 + 10)) +
              (m0 + 1) * (6 * 2 ^ m0 + 32 * (p0 + 0 + bppNumTrials x.length + x.length + m0 + q.length + 20)) +
              360 * (p0 + 0 + bppNumTrials x.length + x.length + m0 + q.length + 20) +
              16 * bppNumTrials x.length * (4 * m0 + 40)) +
            6000 * (x.length + 1) + 8000 ≤ Bwm := by
          dsimp only [Bwm]
          have h2m : 2 ^ m0 ≤ 2 ^ M_r := Nat.pow_le_pow_right (by omega) hMr
          have ha : 2 ^ m0 * (B_out + 24 * (x.length + m0 + m0 + 10)) ≤
              2 ^ M_r * (B_out + 24 * (L + M_r + M_r + 10)) := Nat.mul_le_mul h2m (by omega)
          have hb : (m0 + 1) * (6 * 2 ^ m0 + 32 * (p0 + 0 + bppNumTrials x.length + x.length + m0 + q.length + 20)) ≤
              (M_r + 1) * (6 * 2 ^ M_r + 32 * (P_max + T + L + M_r + q.length + 20)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hc : 16 * bppNumTrials x.length * (4 * m0 + 40) ≤ 16 * T * (4 * M_r + 40) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hlin : 360 * (p0 + 0 + bppNumTrials x.length + x.length + m0 + q.length + 20) ≤
              360 * (P_max + T + L + M_r + q.length + 20) := Nat.mul_le_mul_left 360 (by omega)
          have hsum4 : 2 ^ m0 * (B_out + 24 * (x.length + m0 + m0 + 10)) +
              (m0 + 1) * (6 * 2 ^ m0 + 32 * (p0 + 0 + bppNumTrials x.length + x.length + m0 + q.length + 20)) +
              360 * (p0 + 0 + bppNumTrials x.length + x.length + m0 + q.length + 20) +
              16 * bppNumTrials x.length * (4 * m0 + 40) ≤
            2 ^ M_r * (B_out + 24 * (L + M_r + M_r + 10)) +
              (M_r + 1) * (6 * 2 ^ M_r + 32 * (P_max + T + L + M_r + q.length + 20)) +
              360 * (P_max + T + L + M_r + q.length + 20) +
              16 * T * (4 * M_r + 40) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hlin) hc
          have hd := Nat.mul_le_mul (show bppNumTrials x.length + 2 ≤ T + 2 by omega) hsum4
          exact Nat.add_le_add (Nat.add_le_add hd (Nat.mul_le_mul_left 6000 (by omega))) (le_refl 8000)
        have hhalf_le : (2 * x.length + 2 + 1) * (6 * (2 * x.length + 2) + 40) ≤
            (2 * L + 3) * (6 * (2 * L + 2) + 40) := Nat.mul_le_mul (by omega) (by omega)
        have h18K : 18 * K * D_term = 18 * (K * D_term) := Nat.mul_assoc 18 K D_term
        have hpcWL : primCost .wordLenUnary (.word x) = x.length + 1 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        have hpcDbl : primCost .doubleBits (.word (zerosWord x.length)) = 2 * x.length + 1 := by
          simp only [primCost, evalPrim, valToWord, valSize]; rw [doubleWordBits_zerosWord]; simp [zerosWord]
        have hpcCF1 : primCost .consFalse (.word (zerosWord (2 * x.length))) = 2 * x.length + 2 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        have hpcCF2 : primCost .consFalse (.word (zerosWord (2 * x.length + 1))) = 2 * x.length + 3 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        have hpcSub : primCost .ratSub (.pair (.rat wVal) (.rat 1)) = ratSize (wVal - 1) := rfl
        have hpcMul : primCost .ratMul (.pair (.rat ((1 / 2 : ℚ) ^ (2 * x.length + 2))) (.rat (wVal - 1))) =
            ratSize ((1 / 2 : ℚ) ^ (2 * x.length + 2) * (wVal - 1)) := rfl
        have hpcAdd : primCost .ratAdd (.pair (.rat (sumAt j))
            (.rat ((1 / 2 : ℚ) ^ (2 * x.length + 2) * (wVal - 1)))) = ratSize (sumAt (j + 1)) := by
          simp only [primCost, evalPrim, valToRat, valSize]; rw [hsumNext]
        rw [hpcWL, hpcDbl, hpcCF1, hpcCF2, hpcSub, hpcMul, hpcAdd]
        simp only [valSize, zerosWord, List.length_replicate, hpref0_len, haddr0_len]
        have hm0_le_D : m0 ≤ D_term := by
          have : 1 ≤ T := by unfold T bppNumTrials; omega
          have : 4 * M_r + 38 ≤ T * (4 * M_r + 38) := Nat.le_mul_of_pos_left _ this
          dsimp only [D_term]; omega
        omega
      · have hactEff : ¬ wordToNat addr0 < wordToNat q := fun h => hact (hpe.2.1.mp h)
        have hsumEq : sumAt (j + 1) = sumAt j := by
          dsimp only [sumAt, termAt]
          rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h => False.elim (hact h)), add_zero]
        have hvar := runsIn_var_eq (A := A) (env := s5) (i := 3) (v := .rat (sumAt j)) rfl
        rw [← hsumEq] at hvar
        have hite := runsIn_ite (t := .letIn (.call (.mkPair (.var 7) (.var 4)) pRLen)
            (.letIn (.call (.mkPair (.var 8) (.mkPair (.var 5) (.mkPair (.var 2) (.var 0)))) (bppWordMartProg evalOut))
              (.letIn (.call (.prim .consFalse (.prim .consFalse (.prim .doubleBits (.prim .wordLenUnary (.var 6)))))
                  halfPowRatProg)
                (.prim .ratAdd (.mkPair (.var 6)
                  (.prim .ratMul (.mkPair (.var 0) (.prim .ratSub (.mkPair (.var 1) (.constVal (.rat 1)))))))))))
          hlt (by rw [valIsTrue_boolVal, decide_eq_false hactEff]; exact hvar)
        simp only [List.nil_append] at hite
        refine ⟨[], runsIn_mono hite ?_, fun _ h => by cases h⟩
        simp only [valSize, haddr0_len]; omega
    rcases hbranch with ⟨trB, hbrRun, htrB⟩
    have hpairS := runsIn_mkPair hnxR hbrRun
    have hfullS := runsIn_letIn hxR (runsIn_letIn htotR (runsIn_letIn hpadR
      (runsIn_letIn hpref0R (runsIn_letIn haddr0R hpairS))))
    simp only [List.nil_append] at hfullS
    refine ⟨_, trB, runsIn_mono hfullS ?_, rfl, htrB⟩
    have hszS0 := hszSum j (by omega)
    have hszS1 := hszSum (j + 1) (by omega)
    have h18K : 18 * K * D_term = 18 * (K * D_term) := Nat.mul_assoc 18 K D_term
    have h24K : 24 * K * D_term = 24 * (K * D_term) := Nat.mul_assoc 24 K D_term
    simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate,
      List.length_cons, List.length_append, List.length_nil, hpref0_len, hnxEq, Bstep]
    omega
  rcases runsIn_repeatW (fun j acc => acc = .pair (.word (natToWord j)) (.rat (sumAt j)))
      (fun y => wordToNat y < wordToNat q) hcntR (by simp [sumAt]) hstep with ⟨acc, tr, hrep, hacc, htr⟩
  subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have hsumEnd : sumAt K =
      sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn) (charPrefix A (wordToNat q)) :=
    (sparseSumMart_wordBpp_eq_sum_range out padFn rLenFn A q K hK).symm
  rw [hsumEnd] at hrep
  have hsnd := runsIn_prim (op := .snd) hrep
  simp only [evalPrim] at hsnd
  have htop := runsIn_letIn hpCnt hsnd
  simp only [List.nil_append] at htop
  refine ⟨tr, runsIn_mono htop ?_, htr⟩
  have hszEnd : ratSize (sparseSumMart (wordBppWt padFn) (wordBppComp out padFn rLenFn)
      (charPrefix A (wordToNat q))) ≤ 2 * (K * D_term) + 12 := by
    rw [← hsumEnd]; exact hszSum K (le_refl K)
  have h1 : K * (Bstep + 1) ≤ K * (B_pad + B_rlen + Bwm + 24 * K * D_term +
      (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 4000 - 10) :=
    Nat.mul_le_mul_left K (by dsimp only [Bstep]; omega)
  have h2 : K * (B_pad + B_rlen + Bwm + 24 * K * D_term +
      (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 4000) =
      K * (B_pad + B_rlen + Bwm + 24 * K * D_term +
      (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 4000 - 10) + 10 * K := by
    have : (B_pad + B_rlen + Bwm + 24 * K * D_term +
      (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 4000 - 10) + 10 =
      B_pad + B_rlen + Bwm + 24 * K * D_term +
      (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 4000 := by omega
    conv_lhs => rw [← this]
    rw [Nat.mul_add, Nat.mul_comm K 10]
  have hK4 : 4 * K * D_term = 4 * (K * D_term) := Nat.mul_assoc 4 K D_term
  have hBwm_eq : B_pad + B_rlen +
      (T + 2) * (2 ^ M_r * (B_out + 24 * (L + M_r + M_r + 10)) +
        (M_r + 1) * (6 * 2 ^ M_r + 32 * (P_max + T + L + M_r + q.length + 20)) +
        360 * (P_max + T + L + M_r + q.length + 20) +
        16 * T * (4 * M_r + 40)) +
      24 * K * D_term + (2 * L + 3) * (6 * (2 * L + 2) + 40) +
      6000 * (L + 1) + 60 * (P_max + L + q.length) + 12000 =
      B_pad + B_rlen + Bwm + 24 * K * D_term +
      (2 * L + 3) * (6 * (2 * L + 2) + 40) + 60 * (P_max + L + q.length) + 4000 := by
    dsimp only [Bwm]; rw [show (12000 : ℕ) = 8000 + 4000 by decide]; ac_rfl
  rw [hBwm_eq]
  simp only [primCost, evalPrim, valSize, List.length_replicate, List.length_nil]
  clear htop hsnd hrep hstep hcntR e1 hsumEnd hszSum hmlSum hmlTerm sumAt termAt
  omega

private lemma rat_lt_natAbs_add_one (B : ℚ) : B < ((B.num.natAbs + 1 : ℕ) : ℚ) := by
  have h1 : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
  have h2 : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
    have hi : B.num ≤ Int.ofNat B.num.natAbs := Int.le_natAbs
    have hq : (B.num : ℚ) ≤ ((Int.ofNat B.num.natAbs : ℤ) : ℚ) := by exact_mod_cast hi
    simpa using hq
  have hden : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.pos
  have hmul : (B.num.natAbs : ℚ) ≤ (B.num.natAbs : ℚ) * (B.den : ℚ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hden
  have h3' : (B.num : ℚ) / (B.den : ℚ) ≤ (B.num.natAbs : ℚ) :=
    (div_le_iff₀ (by exact_mod_cast B.pos)).mpr (le_trans h2 hmul)
  have h3 : B ≤ (B.num.natAbs : ℚ) := by rwa [← h1] at h3'
  push_cast; exact lt_of_le_of_lt h3 (lt_add_one _)

/-- **Allender–Strauss Subexponential `E_{1/r}`-Measure Theorem for `BPP` (`hasEepsMeasureZero_badOracles_bpp`):**
For every `r ≥ 1` and every `L ∈ InBPP`, the set `{A : Oracle | ¬ InPA A L}` of oracles failing to
put `L` in `P^A` has `E_{1/r}`-measure zero (`HasEepsMeasureZero r`). -/
theorem hasEepsMeasureZero_badOracles_bpp {r : ℕ} (hr : 1 ≤ r) {L : Lang} (hL : InBPP L) :
    HasEepsMeasureZero r {A : Oracle | ¬ InPA A L} := by
  rcases hL with ⟨M⟩
  let C_p := (M.cRand + 2) ^ r
  let K_p := r * (M.kRand + 1)
  let pad : ℕ → ℕ := fun n => C_p * (n + 2) ^ K_p
  let padFn : Word → ℕ := fun x => pad x.length
  let rLenFn : Word → ℕ := fun x => M.rLen x.length
  let pPad : WordProg := .call (.prim .snd (.var 0)) (unaryPowProg C_p K_p)
  let pRLen : WordProg := .call (.prim .snd (.var 0)) (unaryPowProg M.cRand M.kRand)
  let pCount : WordProg := .call (rootCeilProg r) pow2WordProg
  let progE := wordBppSumProg M.prog pPad pRLen pCount
  let C_exp := 80 + 24 * (C_p + K_p + M.cTime + M.kTime + M.cRand + M.kRand + r + 10)
  refine ⟨⟨sparseSumMart (wordBppWt padFn) (wordBppComp M.out padFn rLenFn),
    isMartingale_sparseSumMart_wordBpp M.out padFn rLenFn, progE, C_exp, fun A q => ?_⟩, fun A hnot B => ?_⟩
  · set rt := natRootCeil r (q.length + 1)
    set rt2 := max 2 rt
    set K := 2 ^ rt2
    set P_max := C_p * (rt2 + 2) ^ K_p
    have hrt_le : rt ≤ q.length + 1 := natRootCeil_le r (q.length + 1)
    have hrt_ge1 : 1 ≤ rt := by
      by_contra h0; push Not at h0
      have hrt0 : rt = 0 := by omega
      have hpow := le_pow_natRootCeil hr (q.length + 1)
      rw [show natRootCeil r (q.length + 1) = 0 from hrt0, zero_pow (by omega)] at hpow; omega
    have hrt2_ge : 2 ≤ rt2 := le_max_left 2 rt
    have hrt2_le : rt2 ≤ rt + 1 := by dsimp only [rt2]; omega
    have hq_le_rt : q.length + 1 ≤ rt ^ r := le_pow_natRootCeil hr (q.length + 1)
    have hact_lt : ∀ x : Word, wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q →
        M.rLen x.length + x.length + 2 ≤ rt := by
      intro x hlt
      have hlen : padFn x + x.length + 4 ≤ q.length := by
        have h1 := length_le_of_wordToNat_le (Nat.le_of_lt hlt)
        simp only [bppAddr_length] at h1; omega
      have hpow_le : (M.rLen x.length + x.length + 2) ^ r ≤ padFn x := by
        have h1 : M.rLen x.length + x.length + 2 ≤ (M.cRand + 2) * (x.length + 2) ^ (M.kRand + 1) := by
          unfold BPPProg.rLen
          have h2 : (x.length + 2) ^ M.kRand ≤ (x.length + 2) ^ (M.kRand + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : x.length + 2 ≤ (x.length + 2) ^ (M.kRand + 1) := by
            simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 2) (by omega : 1 ≤ M.kRand + 1)
          have h4 : M.cRand * (x.length + 2) ^ M.kRand ≤ M.cRand * (x.length + 2) ^ (M.kRand + 1) :=
            Nat.mul_le_mul_left _ h2
          have h5 : (M.cRand + 2) * (x.length + 2) ^ (M.kRand + 1) =
              M.cRand * (x.length + 2) ^ (M.kRand + 1) + 2 * (x.length + 2) ^ (M.kRand + 1) :=
            Nat.add_mul _ _ _
          omega
        exact le_trans (Nat.pow_le_pow_left h1 r)
          (by rw [mul_pow, ← pow_mul, Nat.mul_comm (M.kRand + 1) r])
      have hlt_rt : (M.rLen x.length + x.length + 2) ^ r < rt ^ r := lt_of_le_of_lt hpow_le (by omega)
      by_contra hgt; push Not at hgt
      have := Nat.pow_le_pow_left (Nat.le_of_lt hgt) r; omega
    have hK_act : ∀ x : Word, wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q → wordToNat x < K := by
      intro x hlt
      have h1 := hact_lt x hlt
      have h2 := (wordToNat_bounds x).2
      have h3 : 2 ^ (x.length + 1) ≤ 2 ^ rt2 := Nat.pow_le_pow_right (by omega) (by dsimp only [rt2]; omega)
      dsimp only [K]; omega
    have hL_j : ∀ j < K, (natToWord j).length ≤ rt2 := fun j hj => by
      have hpos : 1 ≤ 2 ^ rt2 := Nat.one_le_pow _ _ (by omega)
      exact (natToWord_length_le_iff j rt2).mpr (by rw [pow_succ]; dsimp only [K] at hj; omega)
    have hPadEff : ∀ j < K,
        let x := natToWord j
        padFn x ≤ P_max ∧
        (wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q ↔ wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q) ∧
        (wordToNat (bppAddr 0 (padFn x) x 0 0) < wordToNat q → padFn x = padFn x ∧ rLenFn x ≤ rt2) := by
      intro j hj; dsimp only
      refine ⟨Nat.mul_le_mul_left C_p (Nat.pow_le_pow_left (by have := hL_j j hj; omega) K_p), Iff.rfl,
        fun hlt => ⟨rfl,
          le_trans (by have := hact_lt (natToWord j) hlt; dsimp only [rLenFn]; omega) (le_max_right 2 rt)⟩⟩
    set B_cnt := (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140) + 100 +
      ((rt2 + 1) * (6 * 2 ^ rt2 + 15) + 20) + 1
    have hpCnt : RunsIn A [.word q] pCount B_cnt (.word (zerosWord K)) [] := by
      have h1 := runsIn_call (runsIn_rootCeilProg A hr q) (runsIn_pow2WordProg A (zerosWord rt2))
      simp only [zerosWord, List.length_replicate, List.append_nil] at h1
      exact h1
    set B_pad := (C_p + 1) * (40 * (K_p + 1)) * (rt2 + 2) ^ (K_p + 1) + rt2 + 30
    have hpPad : ∀ j < K, RunsIn A [.pair (.word q) (.word (natToWord j))] pPad B_pad
        (.word (zerosWord (padFn (natToWord j)))) [] := by
      intro j hj
      have hjL := hL_j j hj
      rcases runsIn_unaryPowProg C_p K_p (natToWord j) with ⟨Bu, hBu, hrunU⟩
      have hrunU' : RunsIn A [.word (natToWord j)] (unaryPowProg C_p K_p) Bu
          (.word (zerosWord (padFn (natToWord j)))) [] := fun F hF => by
        rcases hrunU F hF with ⟨rem, hrem, hge⟩
        exact ⟨rem, evalProg_oracleFree_indep (unaryPowProg_isOracleFree C_p K_p) emptyOracle A F _ hrem, hge⟩
      have hcall := runsIn_call
        (runsIn_prim (op := .snd) (runsIn_var_eq (A := A)
          (env := [.pair (.word q) (.word (natToWord j))]) (i := 0)
          (v := .pair (.word q) (.word (natToWord j))) rfl)) hrunU'
      simp only [List.append_nil] at hcall
      refine runsIn_mono hcall ?_
      have hpow : ((natToWord j).length + 2) ^ (K_p + 1) ≤ (rt2 + 2) ^ (K_p + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hmul := Nat.mul_le_mul_left ((C_p + 1) * (40 * (K_p + 1))) hpow
      have hpcS : primCost .snd (.pair (.word q) (.word (natToWord j))) = (natToWord j).length + 1 := rfl
      rw [hpcS]; dsimp only [B_pad]; omega
    set B_rlen := (M.cRand + 1) * (40 * (M.kRand + 1)) * (rt2 + 2) ^ (M.kRand + 1) + rt2 + 30
    have hpRLen : ∀ j < K, wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q →
        RunsIn A [.pair (.word q) (.word (natToWord j))] pRLen B_rlen
          (.word (zerosWord (rLenFn (natToWord j)))) [] := by
      intro j hj _
      have hjL := hL_j j hj
      rcases runsIn_unaryPowProg M.cRand M.kRand (natToWord j) with ⟨Bu, hBu, hrunU⟩
      have hrunU' : RunsIn A [.word (natToWord j)] (unaryPowProg M.cRand M.kRand) Bu
          (.word (zerosWord (rLenFn (natToWord j)))) [] := fun F hF => by
        rcases hrunU F hF with ⟨rem, hrem, hge⟩
        exact ⟨rem, evalProg_oracleFree_indep (unaryPowProg_isOracleFree M.cRand M.kRand) emptyOracle A F _ hrem, hge⟩
      have hcall := runsIn_call
        (runsIn_prim (op := .snd) (runsIn_var_eq (A := A)
          (env := [.pair (.word q) (.word (natToWord j))]) (i := 0)
          (v := .pair (.word q) (.word (natToWord j))) rfl)) hrunU'
      simp only [List.append_nil] at hcall
      refine runsIn_mono hcall ?_
      have hpow : ((natToWord j).length + 2) ^ (M.kRand + 1) ≤ (rt2 + 2) ^ (M.kRand + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hmul := Nat.mul_le_mul_left ((M.cRand + 1) * (40 * (M.kRand + 1))) hpow
      have hpcS : primCost .snd (.pair (.word q) (.word (natToWord j))) = (natToWord j).length + 1 := rfl
      rw [hpcS]; dsimp only [B_rlen]; omega
    set B_out := M.cTime * (rt2 + 1) ^ M.kTime
    have heval : ∀ j < K, wordToNat (bppAddr 0 (padFn (natToWord j)) (natToWord j) 0 0) < wordToNat q →
        ∀ rW : Word, rW.length = rLenFn (natToWord j) →
          RunsIn A [.pair (.word (natToWord j)) (.word rW)] M.prog B_out (boolVal (M.out (natToWord j) rW)) [] := by
      intro j hj _ rW hrW
      rcases M.eval_spec (natToWord j) rW hrW with ⟨rem, hrem⟩
      have hrem' := evalProg_oracleFree_indep M.isOF emptyOracle A _ _ hrem
      exact runsIn_mono (runsIn_of_eval hrem')
        (Nat.mul_le_mul_left M.cTime (Nat.pow_le_pow_left (by have := hL_j j hj; omega) M.kTime))
    rcases runsIn_wordBppSumProg A M.prog pPad pRLen pCount M.out padFn rLenFn padFn
        q K rt2 rt2 P_max B_out B_pad B_rlen B_cnt hK_act hL_j hPadEff hpCnt hpPad hpRLen heval with
      ⟨tr, hrun, htr⟩
    -- Bound total fuel by `2 ^ (C_exp * (rt + 1))`
    have hfuel : B_cnt + K * (B_pad + B_rlen +
        (bppNumTrials rt2 + 2) *
          (2 ^ rt2 * (B_out + 24 * (rt2 + rt2 + rt2 + 10)) +
            (rt2 + 1) * (6 * 2 ^ rt2 + 32 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20)) +
            360 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20) +
            16 * bppNumTrials rt2 * (4 * rt2 + 40)) +
        24 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) +
        (2 * rt2 + 3) * (6 * (2 * rt2 + 2) + 40) +
        6000 * (rt2 + 1) + 60 * (P_max + rt2 + q.length) + 12000) +
        4 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) + 200 ≤
        2 ^ (C_exp * (rt + 1)) := by
      clear hrun htr heval hpRLen hpPad hpCnt hPadEff hL_j hK_act hact_lt
      set s := rt + 1
      set E0 := C_p + K_p + M.cTime + M.kTime + M.cRand + M.kRand + r + 10
      have hs2 : 2 ≤ s := by omega
      have hrt2_s : rt2 ≤ s := by dsimp only [rt2, s]; omega
      have hK_le : K ≤ 2 ^ (1 * s) := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hrt2_s
      have hconst_le : ∀ m : ℕ, m ≤ 2 ^ (m * s) := fun m =>
        le_trans (nat_le_two_pow m) (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right m (by omega)))
      have hs4_le : s + 4 ≤ 2 ^ (3 * s) := by
        have h1 : s ≤ 2 ^ s := nat_le_two_pow s
        have h2 : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hs2)
        have h3 := add_le_pow_two_max_succ h1 h2
        rw [max_self] at h3
        exact le_trans h3 (Nat.pow_le_pow_right (by omega) (by omega))
      have hpow_le : ∀ c k : ℕ, c * (s + 4) ^ k ≤ 2 ^ ((c + 3 * k) * s) := fun c k => by
        have h1 : (s + 4) ^ k ≤ 2 ^ (3 * k * s) := by
          have h := Nat.pow_le_pow_left hs4_le k
          rwa [← pow_mul, Nat.mul_right_comm] at h
        have h2 := mul_le_pow_two_add (hconst_le c) h1
        simpa [Nat.add_mul] using h2
      have hmono : ∀ {a e₁ e₂ : ℕ}, a ≤ 2 ^ (e₁ * s) → e₁ ≤ e₂ → a ≤ 2 ^ (e₂ * s) := fun h he =>
        le_trans h (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right s he))
      have hadd_e : ∀ {a b e₁ e₂ : ℕ}, a ≤ 2 ^ (e₁ * s) → b ≤ 2 ^ (e₂ * s) → a + b ≤ 2 ^ ((max e₁ e₂ + 1) * s) :=
        fun {a b e₁ e₂} ha hb => le_trans (add_le_pow_two_max_succ ha hb)
          (Nat.pow_le_pow_right (by omega) (by
            have : max (e₁ * s) (e₂ * s) = max e₁ e₂ * s := by
              rcases le_total e₁ e₂ with h | h
              · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right s h)]
              · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right s h)]
            rw [this, Nat.add_mul, one_mul]; omega))
      have hmul_e : ∀ {a b e₁ e₂ : ℕ}, a ≤ 2 ^ (e₁ * s) → b ≤ 2 ^ (e₂ * s) → a * b ≤ 2 ^ ((e₁ + e₂) * s) :=
        fun ha hb => by simpa [Nat.add_mul] using mul_le_pow_two_add ha hb
      have hs4_pow : ∀ k : ℕ, (s + 4) ^ k ≤ 2 ^ ((1 + 3 * k) * s) := fun k => by
        have h := hpow_le 1 k; rwa [one_mul] at h
      have hq_le : q.length + 1 ≤ 2 ^ (r * s) := by
        have h1 : rt ^ r ≤ (2 ^ s) ^ r := Nat.pow_le_pow_left (le_trans (nat_le_two_pow rt)
          (Nat.pow_le_pow_right (by omega) (by omega))) r
        rw [← pow_mul, Nat.mul_comm] at h1
        exact le_trans hq_le_rt h1
      have hPmax : P_max ≤ 2 ^ (4 * E0 * s) :=
        hmono (le_trans (Nat.mul_le_mul_left C_p (Nat.pow_le_pow_left (by omega) K_p)) (hpow_le C_p K_p))
          (by dsimp only [E0]; omega)
      have hBout : B_out ≤ 2 ^ (4 * E0 * s) :=
        hmono (le_trans (Nat.mul_le_mul_left M.cTime (Nat.pow_le_pow_left (by omega) M.kTime))
          (hpow_le M.cTime M.kTime))
          (by dsimp only [E0]; omega)
      have h40 : 40 ≤ 2 ^ (3 * s) := le_trans (by decide : 40 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
      have h100 : 100 ≤ 2 ^ (4 * s) := le_trans (by decide : 100 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
      have hBpad : B_pad ≤ 2 ^ (6 * E0 * s) := by
        have h1 : (C_p + 1) * (40 * (K_p + 1)) * (rt2 + 2) ^ (K_p + 1) ≤ 2 ^ ((C_p + 4 * K_p + 12) * s) :=
          hmono (hmul_e (hmul_e (hconst_le (C_p + 1)) (hmul_e h40 (hconst_le (K_p + 1))))
            (le_trans (Nat.pow_le_pow_left (by omega : rt2 + 2 ≤ s + 4) (K_p + 1)) (hs4_pow (K_p + 1)))) (by omega)
        have h2 : rt2 + 30 ≤ 2 ^ (10 * s) :=
          hmono (hadd_e (le_trans (by omega : rt2 ≤ s + 4) hs4_le) (le_trans (by omega : 30 ≤ 40) h40)) (by omega)
        exact hmono (by simpa [B_pad, Nat.add_assoc] using hadd_e h1 h2) (by dsimp only [E0]; omega)
      have hBrlen : B_rlen ≤ 2 ^ (6 * E0 * s) := by
        have h1 : (M.cRand + 1) * (40 * (M.kRand + 1)) * (rt2 + 2) ^ (M.kRand + 1) ≤
            2 ^ ((M.cRand + 4 * M.kRand + 12) * s) :=
          hmono (hmul_e (hmul_e (hconst_le (M.cRand + 1)) (hmul_e h40 (hconst_le (M.kRand + 1))))
            (le_trans (Nat.pow_le_pow_left (by omega : rt2 + 2 ≤ s + 4) (M.kRand + 1))
              (hs4_pow (M.kRand + 1)))) (by omega)
        have h2 : rt2 + 30 ≤ 2 ^ (10 * s) :=
          hmono (hadd_e (le_trans (by omega : rt2 ≤ s + 4) hs4_le) (le_trans (by omega : 30 ≤ 40) h40)) (by omega)
        exact hmono (by simpa [B_rlen, Nat.add_assoc] using hadd_e h1 h2) (by dsimp only [E0]; omega)
      have hBcnt : B_cnt ≤ 2 ^ (8 * E0 * s) := by
        have h1 : 100 * (r + 1) * (rt + 4) ^ (r + 1) ≤ 2 ^ ((4 * r + 12) * s) :=
          hmono (hmul_e (hmul_e h100 (hconst_le (r + 1)))
            (le_trans (Nat.pow_le_pow_left (by omega : rt + 4 ≤ s + 4) (r + 1)) (hs4_pow (r + 1)))) (by omega)
        have h2 : 10 * q.length + 140 ≤ 2 ^ ((r + 10) * s) :=
          hmono (hadd_e (hmul_e (le_trans (by omega : 10 ≤ 40) h40)
              (le_trans (by omega : q.length ≤ q.length + 1) hq_le))
            (le_trans (by decide : 140 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ 4 * s)))) (by omega)
        have h3 : (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140) ≤
            2 ^ ((6 * r + 15) * s) := by
          have h12 : 100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 ≤ 2 ^ ((4 * r + 13) * s) := by
            rw [Nat.add_assoc]; exact hmono (hadd_e h1 h2) (by omega)
          exact hmono (hmul_e hq_le h12) (by omega)
        have h4 : (rt2 + 1) * (6 * 2 ^ rt2 + 15) + 20 ≤ 2 ^ (14 * s) := by
          have ha : rt2 + 1 ≤ 2 ^ (3 * s) := le_trans (by omega : rt2 + 1 ≤ s + 4) hs4_le
          have hb : 6 * 2 ^ rt2 + 15 ≤ 2 ^ (6 * s) :=
            hmono (hadd_e (hmul_e (le_trans (by omega : 6 ≤ 40) h40) hK_le)
              (le_trans (by omega : 15 ≤ 40) h40)) (by omega)
          exact hmono (hadd_e (hmul_e ha hb) (le_trans (by omega : 20 ≤ 40) h40)) (by omega)
        have h5 : (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140) + 100 ≤
            2 ^ ((6 * r + 16) * s) := hmono (hadd_e h3 h100) (by omega)
        have h6 : ((rt2 + 1) * (6 * 2 ^ rt2 + 15) + 20) + 1 ≤ 2 ^ (15 * s) :=
          hmono (hadd_e h4 (le_trans (by omega : 1 ≤ 40) h40)) (by omega)
        exact hmono (by simpa [B_cnt, Nat.add_assoc] using hadd_e h5 h6) (by dsimp only [E0]; omega)
      -- Bound the inner loop body by `2 ^ (12 * E0 * s)`
      have hTrt : bppNumTrials rt2 + 2 ≤ 2 ^ (8 * s) := by
        have : bppNumTrials rt2 + 2 ≤ 50 * (s + 4) := by unfold bppNumTrials; omega
        exact hmono (le_trans this (hmul_e (le_trans (by omega : 50 ≤ 100) h100) hs4_le)) (by omega)
      have hBig : P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20 ≤ 2 ^ ((4 * E0 + 10) * s) := by
        have h1 : bppNumTrials rt2 + rt2 + rt2 + q.length + 20 ≤ 2 ^ ((r + 12) * s) := by
          have ha : bppNumTrials rt2 + rt2 + rt2 + 20 ≤ 2 ^ (10 * s) := by
            have : bppNumTrials rt2 + rt2 + rt2 + 20 ≤ 100 * (s + 4) := by unfold bppNumTrials; omega
            exact hmono (le_trans this (hmul_e h100 hs4_le)) (by omega)
          have hb : q.length ≤ 2 ^ (r * s) := le_trans (by omega) hq_le
          have hrew : bppNumTrials rt2 + rt2 + rt2 + q.length + 20 =
              (bppNumTrials rt2 + rt2 + rt2 + 20) + q.length := by omega
          rw [hrew]; exact hmono (hadd_e ha hb) (by omega)
        have hrew : P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20 =
            P_max + (bppNumTrials rt2 + rt2 + rt2 + q.length + 20) := by omega
        rw [hrew]; exact hmono (hadd_e hPmax h1) (by dsimp only [E0]; omega)
      have hInner1 : (bppNumTrials rt2 + 2) *
          (2 ^ rt2 * (B_out + 24 * (rt2 + rt2 + rt2 + 10)) +
            (rt2 + 1) * (6 * 2 ^ rt2 + 32 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20)) +
            360 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20) +
            16 * bppNumTrials rt2 * (4 * rt2 + 40)) ≤ 2 ^ ((4 * E0 + 36) * s) := by
        have hA : 2 ^ rt2 * (B_out + 24 * (rt2 + rt2 + rt2 + 10)) ≤ 2 ^ ((4 * E0 + 12) * s) := by
          have h24 : 24 * (rt2 + rt2 + rt2 + 10) ≤ 2 ^ (10 * s) := by
            have : 24 * (rt2 + rt2 + rt2 + 10) ≤ 100 * (s + 4) := by omega
            exact hmono (le_trans this (hmul_e h100 hs4_le)) (by omega)
          exact hmono (hmul_e hK_le (hadd_e hBout h24)) (by omega)
        have hB : (rt2 + 1) * (6 * 2 ^ rt2 + 32 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20)) ≤
            2 ^ ((4 * E0 + 20) * s) := by
          have h1 := hadd_e (hmul_e (le_trans (by omega : 6 ≤ 40) h40) hK_le)
            (hmul_e (le_trans (by omega : 32 ≤ 40) h40) hBig)
          exact hmono (hmul_e (le_trans (by omega : rt2 + 1 ≤ s + 4) hs4_le) h1) (by omega)
        have hC : 360 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20) ≤ 2 ^ ((4 * E0 + 20) * s) :=
          hmono (hmul_e (le_trans (by decide : 360 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ 5 * s)))
            hBig) (by omega)
        have hD : 16 * bppNumTrials rt2 * (4 * rt2 + 40) ≤ 2 ^ (20 * s) := by
          have h1 : 16 * bppNumTrials rt2 ≤ 2 ^ (12 * s) :=
            hmono (hmul_e (le_trans (by omega : 16 ≤ 40) h40) (le_trans (by omega) hTrt)) (by omega)
          have h2 : 4 * rt2 + 40 ≤ 2 ^ (7 * s) :=
            hmono (le_trans (by omega : 4 * rt2 + 40 ≤ 40 * (s + 4)) (hmul_e h40 hs4_le)) (by omega)
          exact hmono (hmul_e h1 h2) (by omega)
        have hSum := hadd_e (hadd_e (hadd_e hA hB) hC) hD
        exact hmono (hmul_e hTrt hSum) (by omega)
      have hInner2 : 24 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) ≤ 2 ^ (24 * s) := by
        have h1 : bppNumTrials rt2 * (4 * rt2 + 38) ≤ 2 ^ (16 * s) :=
          hmono (hmul_e (le_trans (by omega : bppNumTrials rt2 ≤ bppNumTrials rt2 + 2) hTrt)
            (hmono (le_trans (by omega : 4 * rt2 + 38 ≤ 40 * (s + 4)) (hmul_e h40 hs4_le)) (by omega : 3 + 3 ≤ 8)))
            (by omega)
        have h2 : 2 * rt2 + 24 ≤ 2 ^ (10 * s) :=
          hmono (le_trans (by omega : 2 * rt2 + 24 ≤ 40 * (s + 4)) (hmul_e h40 hs4_le)) (by omega)
        have h3 : bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24 ≤ 2 ^ (17 * s) := by
          rw [Nat.add_assoc]; exact hmono (hadd_e h1 h2) (by omega)
        exact hmono (hmul_e (hmul_e (le_trans (by omega : 24 ≤ 40) h40) hK_le) h3) (by omega)
      have hInner3 : (2 * rt2 + 3) * (6 * (2 * rt2 + 2) + 40) + 6000 * (rt2 + 1) +
          60 * (P_max + rt2 + q.length) + 12000 ≤ 2 ^ ((4 * E0 + 25) * s) := by
        have h1 : (2 * rt2 + 3) * (6 * (2 * rt2 + 2) + 40) ≤ 2 ^ (16 * s) := by
          have ha : 2 * rt2 + 3 ≤ 2 ^ (6 * s) :=
            hmono (le_trans (by omega : 2 * rt2 + 3 ≤ 40 * (s + 4)) (hmul_e h40 hs4_le)) (by omega)
          have hb : 6 * (2 * rt2 + 2) + 40 ≤ 2 ^ (8 * s) :=
            hmono (le_trans (by omega : 6 * (2 * rt2 + 2) + 40 ≤ 40 * (s + 4)) (hmul_e h40 hs4_le)) (by omega)
          exact hmono (hmul_e ha hb) (by omega)
        have h2 : 6000 * (rt2 + 1) ≤ 2 ^ (16 * s) :=
          hmono (hmul_e (le_trans (by decide : 6000 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by omega) (by omega : 13 ≤ 7 * s)))
            (le_trans (by omega : rt2 + 1 ≤ s + 4) hs4_le)) (by omega)
        have h3 : 60 * (P_max + rt2 + q.length) ≤ 2 ^ ((4 * E0 + 16) * s) :=
          hmono (hmul_e (le_trans (by omega : 60 ≤ 100) h100) (le_trans (by omega) hBig)) (by omega)
        have h4 : 12000 ≤ 2 ^ (10 * s) :=
          le_trans (by decide : 12000 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by omega) (by omega : 14 ≤ 10 * s))
        exact hmono (hadd_e (hadd_e (hadd_e h1 h2) h3) h4) (by omega)
      have hBody : B_pad + B_rlen +
          (bppNumTrials rt2 + 2) *
            (2 ^ rt2 * (B_out + 24 * (rt2 + rt2 + rt2 + 10)) +
              (rt2 + 1) * (6 * 2 ^ rt2 + 32 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20)) +
              360 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20) +
              16 * bppNumTrials rt2 * (4 * rt2 + 40)) +
          24 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) +
          (2 * rt2 + 3) * (6 * (2 * rt2 + 2) + 40) +
          6000 * (rt2 + 1) + 60 * (P_max + rt2 + q.length) + 12000 ≤
          2 ^ ((6 * E0 + 44) * s) := by
        have hrew : B_pad + B_rlen +
            (bppNumTrials rt2 + 2) *
              (2 ^ rt2 * (B_out + 24 * (rt2 + rt2 + rt2 + 10)) +
                (rt2 + 1) * (6 * 2 ^ rt2 + 32 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20)) +
                360 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20) +
                16 * bppNumTrials rt2 * (4 * rt2 + 40)) +
            24 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) +
            (2 * rt2 + 3) * (6 * (2 * rt2 + 2) + 40) +
            6000 * (rt2 + 1) + 60 * (P_max + rt2 + q.length) + 12000 =
            (((B_pad + B_rlen) +
              (bppNumTrials rt2 + 2) *
                (2 ^ rt2 * (B_out + 24 * (rt2 + rt2 + rt2 + 10)) +
                  (rt2 + 1) * (6 * 2 ^ rt2 + 32 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20)) +
                  360 * (P_max + bppNumTrials rt2 + rt2 + rt2 + q.length + 20) +
                  16 * bppNumTrials rt2 * (4 * rt2 + 40))) +
              24 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24)) +
              ((2 * rt2 + 3) * (6 * (2 * rt2 + 2) + 40) + 6000 * (rt2 + 1) +
                60 * (P_max + rt2 + q.length) + 12000) := by omega
        rw [hrew]
        exact hmono (hadd_e (hadd_e (hadd_e (hadd_e hBpad hBrlen) hInner1) hInner2) hInner3) (by omega)
      have hTail : 4 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) + 200 ≤ 2 ^ (26 * s) := by
        have h1 : 4 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) ≤
            24 * K * (bppNumTrials rt2 * (4 * rt2 + 38) + 2 * rt2 + 24) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (by decide))
        exact hmono (hadd_e (le_trans h1 hInner2)
          (le_trans (by decide : 200 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ 4 * s)))) (by omega)
      have hAll := hadd_e (hadd_e hBcnt (hmul_e hK_le hBody)) hTail
      rw [Nat.add_assoc] at hAll ⊢
      exact hmono (by simpa [Nat.add_assoc] using hAll) (by dsimp only [C_exp, E0]; omega)
    rcases (runsIn_mono hrun hfuel).eval with ⟨rem, hrem⟩
    exact ⟨tr, rem, hrem, htr⟩
  · -- Succeeds on every oracle A with ¬ InPA A L
    have hderand : InPA A (bppDerandLang M.out M.rLen pad 0 A) := by
      refine inPA_bppDerand M.prog (unaryPowProg M.cRand M.kRand) (unaryPowProg C_p K_p) M.isOF M.out
        M.rLen pad 0 M.cTime M.kTime ((M.cRand + 1) * (40 * (M.kRand + 1)) * 2 ^ (M.kRand + 1) + 20) (M.kRand + 1)
        ((C_p + 1) * (40 * (K_p + 1)) * 2 ^ (K_p + 1) + 20) (K_p + 1) M.eval_spec ?_ ?_ ?_ ?_ A
      · intro B' x
        rcases runsIn_unaryPowProg M.cRand M.kRand x with ⟨Bu, hBu, hrunU⟩
        have hrunU' : RunsIn B' [.word x] (unaryPowProg M.cRand M.kRand) Bu (.word (zerosWord (M.rLen x.length))) [] :=
          fun F hF => by
            rcases hrunU F hF with ⟨rem, hrem, hge⟩
            exact ⟨rem, evalProg_oracleFree_indep
              (unaryPowProg_isOracleFree M.cRand M.kRand) emptyOracle B' F _ hrem, hge⟩
        refine runsIn_mono hrunU' ?_
        have h1 := mul_add_two_pow_le ((M.cRand + 1) * (40 * (M.kRand + 1))) (M.kRand + 1) x.length
        have h2 : 1 ≤ (x.length + 1) ^ (M.kRand + 1) := Nat.one_le_pow _ _ (by omega)
        have h3 : 20 ≤ 20 * (x.length + 1) ^ (M.kRand + 1) := Nat.le_mul_of_pos_right 20 h2
        rw [Nat.add_mul]; omega
      · intro B' x
        rcases runsIn_unaryPowProg C_p K_p x with ⟨Bu, hBu, hrunU⟩
        have hrunU' : RunsIn B' [.word x] (unaryPowProg C_p K_p) Bu (.word (zerosWord (pad x.length))) [] :=
          fun F hF => by
            rcases hrunU F hF with ⟨rem, hrem, hge⟩
            exact ⟨rem, evalProg_oracleFree_indep (unaryPowProg_isOracleFree C_p K_p) emptyOracle B' F _ hrem, hge⟩
        refine runsIn_mono hrunU' ?_
        have h1 := mul_add_two_pow_le ((C_p + 1) * (40 * (K_p + 1))) (K_p + 1) x.length
        have h2 : 1 ≤ (x.length + 1) ^ (K_p + 1) := Nat.one_le_pow _ _ (by omega)
        have h3 : 20 ≤ 20 * (x.length + 1) ^ (K_p + 1) := Nat.le_mul_of_pos_right 20 h2
        rw [Nat.add_mul]; omega
      · intro n
        have h1 := mul_add_two_pow_le M.cRand M.kRand n
        have h2 : (n + 1) ^ M.kRand ≤ (n + 1) ^ (M.kRand + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : M.cRand * 2 ^ M.kRand ≤ (M.cRand + 1) * (40 * (M.kRand + 1)) * 2 ^ (M.kRand + 1) + 20 := by
          have ha : 2 ^ M.kRand ≤ 2 ^ (M.kRand + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hb : M.cRand ≤ (M.cRand + 1) * (40 * (M.kRand + 1)) :=
            le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
          exact le_trans (Nat.mul_le_mul hb ha) (by omega)
        exact le_trans h1 (Nat.mul_le_mul h3 h2)
      · intro n
        have h1 := mul_add_two_pow_le C_p K_p n
        have h2 : (n + 1) ^ K_p ≤ (n + 1) ^ (K_p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : C_p * 2 ^ K_p ≤ (C_p + 1) * (40 * (K_p + 1)) * 2 ^ (K_p + 1) + 20 := by
          have ha : 2 ^ K_p ≤ 2 ^ (K_p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hb : C_p ≤ (C_p + 1) * (40 * (K_p + 1)) :=
            le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
          exact le_trans (Nat.mul_le_mul hb ha) (by omega)
        exact le_trans h1 (Nat.mul_le_mul h3 h2)
    have hinf : ∀ N : ℕ, ∃ x : Word, N ≤ wordToNat x ∧ bppDerandLang M.out M.rLen pad 0 A x ≠ L x := by
      intro N; by_contra hall; push Not at hall
      exact hnot (inPA_of_eventually_eq hderand ⟨N, hall⟩)
    let k0 : ℕ := B.num.natAbs + 1
    have hk0 : B < (k0 : ℚ) := rat_lt_natAbs_add_one B
    rcases hinf (2 ^ k0 - 1) with ⟨x, hxN, hne⟩
    have hxk : k0 ≤ x.length := by
      have := (natToWord_length_ge_iff (wordToNat x) k0).mpr hxN
      rwa [natToWord_wordToNat] at this
    set N_end := wordToNat (bppAddr 0 (pad x.length) x (bppNumTrials x.length) (M.rLen x.length)) + 1
    refine ⟨N_end, ?_⟩
    have hi0 : wordToNat (bppAddr 0 (pad x.length) x 0 0) < (charPrefix A N_end).length := by
      rw [charPrefix_length]
      have h1 : wordToNat (bppAddr 0 (pad x.length) x 0 0) <
          wordToNat (bppAddr 0 (pad x.length) x (bppNumTrials x.length) (M.rLen x.length)) :=
        wordToNat_length_lt (by simp only [bppAddr_length, bppNumTrials]; omega)
      omega
    have hge := sparseSumMart_ge_term (wt := wordBppWt padFn) (G := wordBppComp M.out padFn rLenFn)
      (wordBppWt_nonneg padFn) (wordBppWt_sum_le_one padFn)
      (fun i w => by
        unfold wordBppComp
        cases decodeBppAddr0 (natToWord i) with
        | none => exact zero_le_one
        | some px =>
            dsimp only; split_ifs
            exact bppWordMart_nonneg M.out 0 px.1 (rLenFn px.2) px.2 w
            exact zero_le_one)
      hi0
    have hwtEq : wordBppWt padFn (wordToNat (bppAddr 0 (pad x.length) x 0 0)) =
        (1 / 2 : ℚ) ^ (2 * x.length + 2) := by
      simp [wordBppWt, natToWord_wordToNat, decodeBppAddr0_bppAddr, padFn]
    have hcompEq : wordBppComp M.out padFn rLenFn (wordToNat (bppAddr 0 (pad x.length) x 0 0))
        (charPrefix A N_end) =
        bppWordMart M.out 0 (pad x.length) (M.rLen x.length) x (charPrefix A N_end) := by
      simp [wordBppComp, natToWord_wordToNat, decodeBppAddr0_bppAddr, padFn, rLenFn]
    rw [hwtEq, hcompEq] at hge
    have hmaj := bppMajBit_eq_of_err_bound M.out (M.rLen x.length) x (L x) (M.err_bound x)
    have hhalf := bppDerandLang_ne_imp_half_bad M.out M.rLen pad 0 A x (L x) hne
    rw [← hmaj.1] at hhalf
    have hrev : ∀ τ < bppNumTrials x.length, ∀ j < M.rLen x.length,
        wordToNat (bppAddr 0 (pad x.length) x τ j) < N_end := fun τ hτ j hj => by
      have h1 : wordToNat (bppAddr 0 (pad x.length) x τ j) <
          wordToNat (bppAddr 0 (pad x.length) x (bppNumTrials x.length) (M.rLen x.length)) :=
        wordToNat_length_lt (by simp only [bppAddr_length]; omega)
      omega
    have hwm := bppWordMart_ge_pow_two_of_maj_err M.out 0 (pad x.length) (M.rLen x.length) x A N_end
      hmaj.2 hrev hhalf
    have hmul : (2 : ℚ) ^ (x.length + 2) ≤
        (1 / 2 : ℚ) ^ (2 * x.length + 2) *
          bppWordMart M.out 0 (pad x.length) (M.rLen x.length) x (charPrefix A N_end) := by
      have hEq : (2 : ℚ) ^ (x.length + 2) = (1 / 2 : ℚ) ^ (2 * x.length + 2) * (2 : ℚ) ^ (3 * x.length + 4) := by
        have hp : (2 : ℚ) ^ (3 * x.length + 4) = (2 : ℚ) ^ (2 * x.length + 2) * (2 : ℚ) ^ (x.length + 2) :=
          pow_add (2 : ℚ) _ _ ▸ congrArg ((2 : ℚ) ^ ·) (by clear * -; omega)
        rw [hp, ← mul_assoc, ← mul_pow, half_mul_two, one_pow, one_mul]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hwm (pow_nonneg half_nonneg _)
    have hB : B < (2 : ℚ) ^ (x.length + 2) := by
      have h1 : (k0 : ℚ) ≤ (2 : ℚ) ^ k0 := by exact_mod_cast nat_le_two_pow k0
      have h2 : (2 : ℚ) ^ k0 ≤ (2 : ℚ) ^ (x.length + 2) := pow_le_pow_right₀ one_le_two_q (by omega)
      exact lt_of_lt_of_le hk0 (le_trans h1 h2)
    exact le_of_lt (lt_of_lt_of_le hB (le_trans hmul hge))

/-- Every `L ∈ InBPP` has Lutz `E`-measure-zero bad oracle set (`HasEMeasureZero {A | ¬ InPA A L}`). -/
theorem hasEMeasureZero_badOracles_bpp {L : Lang} (hL : InBPP L) :
    HasEMeasureZero {A : Oracle | ¬ InPA A L} :=
  hasEepsMeasureZero_imp_hasEMeasureZero (hasEepsMeasureZero_badOracles_bpp (le_refl 1) hL)

/-- Pure arithmetic helper: `max a b + 1 ≤ c` from `a + 1 ≤ c` and `b + 1 ≤ c`. -/
private lemma max_succ_le {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : max a b + 1 ≤ c := by omega

/-- Pure arithmetic fuel bound for `wordBppSumProg` on the universal `BPP` martingale at query length `ql`. -/
private lemma univ_bpp_fuel_le (ql : ℕ) :
    let K := 2 ^ ql
    let B_cnt := (ql + 1) * (6 * 2 ^ ql + 15) + 20
    let B_pad := 200 * (ql + ql + 10) ^ 3 + 2000
    let B_out := (ql + 1) * (100 * ql + 700) + (ql + 1) * (6 * 2 ^ ql + 15) +
      8 * 2 ^ ql + 30 * (ql + ql) + 800
    B_cnt + K * (B_pad + B_pad +
        (bppNumTrials ql + 2) *
          (2 ^ ql * (B_out + 24 * (ql + ql + ql + 10)) +
            (ql + 1) * (6 * 2 ^ ql +
              32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20)) +
            360 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) +
            16 * bppNumTrials ql * (4 * ql + 40)) +
        24 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) +
        (2 * ql + 3) * (6 * (2 * ql + 2) + 40) +
        6000 * (ql + 1) + 60 * (ql + 1 + ql + ql) + 12000) +
        4 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) + 200 ≤
        2 ^ (40 * (ql + 1)) := by
  intro K B_cnt B_pad B_out
  set n := ql + 1 with hn_def
  have h1_n : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le ql)
  have hql_le : ql ≤ n := Nat.le_succ ql
  have h2n : n ≤ 2 ^ n := nat_le_two_pow n
  have h2q : 2 ^ ql ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hql_le
  have h1_2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  have h1_n2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ h1_n
  have h1_n3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ h1_n
  have hn_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left n h1_n
  have hn2 : n ^ 2 ≤ 2 ^ (2 * n) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2n 2
  have hn3 : n ^ 3 ≤ 2 ^ (3 * n) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2n 3
  set M := n ^ 2 * 2 ^ n
  have h1M : 1 ≤ M := Nat.mul_le_mul h1_n2 h1_2n
  have hnM : n ≤ M := le_trans hn_n2 (Nat.le_mul_of_pos_right _ h1_2n)
  have hn2M : n ^ 2 ≤ M := Nat.le_mul_of_pos_right _ h1_2n
  have h2qM : 2 ^ ql ≤ M := le_trans h2q (Nat.le_mul_of_pos_left _ h1_n2)
  have hpowC2 : ∀ c e : ℕ, c ≤ 2 ^ e → c * M ≤ 2 ^ (e + 3 * n) := fun c e hc => by
    have h1 : M ≤ 2 ^ (3 * n) := by
      have hm := Nat.mul_le_mul_right (2 ^ n) hn2
      rwa [← pow_add, show 2 * n + n = 3 * n by omega] at hm
    have h2 := Nat.mul_le_mul hc h1
    rwa [← pow_add] at h2
  have hBp : B_pad ≤ 2 ^ (25 * n) := by
    have h1 : (ql + ql + 10) ^ 3 ≤ (10 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (10 * n) ^ 3 = 1000 * n ^ 3 := by rw [Nat.mul_pow, show 10 ^ 3 = 1000 by decide]
    have h4 : B_pad ≤ 202000 * n ^ 3 := by
      change 200 * (ql + ql + 10) ^ 3 + 2000 ≤ 202000 * n ^ 3
      have h5 := Nat.mul_le_mul_left 200 h1
      rw [h2, ← Nat.mul_assoc, show 200 * 1000 = 200000 by decide] at h5
      have h6 : 2000 ≤ 2000 * n ^ 3 := Nat.le_mul_of_pos_right 2000 h1_n3
      exact le_trans (Nat.add_le_add h5 h6) (by rw [← Nat.add_mul])
    exact le_trans h4 (le_trans (Nat.mul_le_mul (by decide : 202000 ≤ 2 ^ 18) hn3)
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  have hBo : B_out ≤ 2 ^ (20 * n) := by
    have h1 : n * (100 * ql + 700) ≤ 800 * n ^ 2 := by
      have hb := Nat.mul_le_mul_left n (show 100 * ql + 700 ≤ 800 * n by omega)
      rwa [Nat.mul_left_comm, ← sq] at hb
    have h2 : n * (6 * 2 ^ ql + 15) ≤ 21 * M := by
      have hb := Nat.mul_le_mul_left n (show 6 * 2 ^ ql + 15 ≤ 21 * 2 ^ n by omega)
      rw [Nat.mul_left_comm] at hb
      exact le_trans hb (Nat.mul_le_mul_left 21 (Nat.mul_le_mul_right _ hn_n2))
    have htot : B_out ≤ 2000 * M := by
      have h3 : 8 * 2 ^ ql + 30 * (ql + ql) + 800 ≤ 1000 * M := by
        have ha : 8 * 2 ^ ql ≤ 8 * M := Nat.mul_le_mul_left 8 h2qM
        have hb : 30 * (ql + ql) ≤ 60 * M := le_trans (by omega : 30 * (ql + ql) ≤ 60 * n) (Nat.mul_le_mul_left 60 hnM)
        have hc : 800 ≤ 800 * M := Nat.le_mul_of_pos_right 800 h1M
        have hd := Nat.add_le_add (Nat.add_le_add ha hb) hc
        exact le_trans hd (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by decide))
      have h1' : n * (100 * ql + 700) ≤ 800 * M := le_trans h1 (Nat.mul_le_mul_left 800 hn2M)
      change n * (100 * ql + 700) + n * (6 * 2 ^ ql + 15) + 8 * 2 ^ ql + 30 * (ql + ql) + 800 ≤ 2000 * M
      rw [Nat.add_assoc _ (8 * 2 ^ ql), Nat.add_assoc _ (8 * 2 ^ ql + _)]
      exact le_trans (Nat.add_le_add (Nat.add_le_add h1' h2) h3)
        (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by decide))
    exact le_trans htot (le_trans (hpowC2 2000 11 (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hTlin : bppNumTrials ql ≤ 48 * n := by unfold bppNumTrials; omega
  have hT : bppNumTrials ql + 2 ≤ 2 ^ (6 + n) := by
    rw [pow_add]; exact le_trans (by omega : bppNumTrials ql + 2 ≤ 64 * n) (Nat.mul_le_mul (by decide) h2n)
  have hIn1 : 2 ^ ql * (B_out + 24 * (ql + ql + ql + 10)) ≤ 2 ^ (22 * n) := by
    have hlin2 : 24 * (ql + ql + ql + 10) ≤ 2 ^ (9 + n) := by
      rw [pow_add]; exact le_trans (by omega : _ ≤ 512 * n) (Nat.mul_le_mul (by decide) h2n)
    have h1 : B_out + 24 * (ql + ql + ql + 10) ≤ 2 ^ (21 * n) :=
      le_trans (add_le_pow_two_max_succ hBo hlin2)
        (Nat.pow_le_pow_right (by decide) (max_succ_le (by omega) (by omega)))
    exact le_trans (mul_le_pow_two_add h2q h1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hIn2 : n * (6 * 2 ^ ql + 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20)) +
      360 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) +
      16 * bppNumTrials ql * (4 * ql + 40) ≤ 2 ^ (22 * n) := by
    have hS : ql + 1 + bppNumTrials ql + ql + ql + ql + 20 ≤ 75 * n := by omega
    have hB : n * (6 * 2 ^ ql + 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20)) ≤ 2406 * M := by
      have hx : n ≤ n * 2 ^ n := Nat.le_mul_of_pos_right n h1_2n
      have hy : 2 ^ ql ≤ n * 2 ^ n := le_trans h2q (Nat.le_mul_of_pos_left _ h1_n)
      have hA : 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) ≤ 2400 * (n * 2 ^ n) :=
        le_trans (Nat.mul_le_mul_left 32 hS)
          (by rw [← Nat.mul_assoc, show 32 * 75 = 2400 by decide]; exact Nat.mul_le_mul_left 2400 hx)
      have ha : 6 * 2 ^ ql + 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) ≤ 2406 * (n * 2 ^ n) :=
        le_trans (Nat.add_le_add (Nat.mul_le_mul_left 6 hy) hA) (by rw [← Nat.add_mul])
      have hb := Nat.mul_le_mul_left n ha
      rwa [Nat.mul_left_comm, ← Nat.mul_assoc n n, ← sq] at hb
    have hC : 360 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) ≤ 27000 * M :=
      le_trans (Nat.mul_le_mul_left 360 hS) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 27000 hnM)
    have hD : 16 * bppNumTrials ql * (4 * ql + 40) ≤ 34000 * M := by
      have hc := Nat.mul_le_mul (show 16 * bppNumTrials ql ≤ 768 * n by omega)
        (show 4 * ql + 40 ≤ 44 * n by omega)
      rw [show 768 * n * (44 * n) = (768 * 44) * (n * n) by ac_rfl, show 768 * 44 = 33792 by decide, ← sq] at hc
      exact le_trans hc (Nat.mul_le_mul (by decide : 33792 ≤ 34000) hn2M)
    have hsum : n * (6 * 2 ^ ql + 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20)) +
        360 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) +
        16 * bppNumTrials ql * (4 * ql + 40) ≤ 131072 * M := by
      have hd := Nat.add_le_add (Nat.add_le_add hB hC) hD
      exact le_trans hd (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by decide))
    exact le_trans hsum (le_trans (hpowC2 131072 17 (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
  set sIn := 2 ^ ql * (B_out + 24 * (ql + ql + ql + 10)) +
    (ql + 1) * (6 * 2 ^ ql + 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20)) +
    360 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) +
    16 * bppNumTrials ql * (4 * ql + 40)
  have hmax : ∀ {a b c e₁ e₂ : ℕ}, a ≤ 2 ^ (e₁ * n) → b ≤ 2 ^ (e₂ * n) →
      e₁ + 1 ≤ c → e₂ + 1 ≤ c → a + b ≤ 2 ^ (c * n) := fun {a b c e₁ e₂} ha hb h1 h2 =>
    le_trans (add_le_pow_two_max_succ ha hb) (Nat.pow_le_pow_right (by decide)
      (max_succ_le (le_trans (Nat.add_le_add_left h1_n _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n h1))
        (le_trans (Nat.add_le_add_left h1_n _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n h2))))
  have hIn : sIn ≤ 2 ^ (24 * n) := by
    have hSplit : sIn = 2 ^ ql * (B_out + 24 * (ql + ql + ql + 10)) +
        (n * (6 * 2 ^ ql + 32 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20)) +
        360 * (ql + 1 + bppNumTrials ql + ql + ql + ql + 20) +
        16 * bppNumTrials ql * (4 * ql + 40)) := by dsimp only [sIn]; rw [← hn_def]; ac_rfl
    exact hSplit ▸ hmax hIn1 hIn2 (by decide) (by decide)
  have hQprod : bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24 ≤ 2160 * n ^ 2 := by
    have ha := Nat.mul_le_mul hTlin (show 4 * ql + 38 ≤ 44 * n by omega)
    rw [show 48 * n * (44 * n) = (48 * 44) * (n * n) by ac_rfl, show 48 * 44 = 2112 by decide, ← sq] at ha
    have hb : 2 * ql + 24 ≤ 48 * n ^ 2 := le_trans (by omega : 2 * ql + 24 ≤ 48 * n) (Nat.mul_le_mul_left 48 hn_n2)
    rw [Nat.add_assoc]; exact le_trans (Nat.add_le_add ha hb) (by rw [← Nat.add_mul])
  set sMid := 24 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) +
    (2 * ql + 3) * (6 * (2 * ql + 2) + 40) +
    6000 * (ql + 1) + 60 * (ql + 1 + ql + ql) + 12000
  have hMid : sMid ≤ 2 ^ (25 * n) := by
    have h2 : 24 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) ≤ 52000 * M := by
      have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 24 h2q) hQprod
      change 24 * 2 ^ ql * _ ≤ _
      rw [show (24 * 2 ^ n) * (2160 * n ^ 2) = (24 * 2160) * M by dsimp only [M]; ac_rfl,
        show 24 * 2160 = 51840 by decide] at hb
      exact le_trans hb (Nat.mul_le_mul_right M (by decide))
    have h3 : (2 * ql + 3) * (6 * (2 * ql + 2) + 40) ≤ 200 * M := by
      have ha := Nat.mul_le_mul (show 2 * ql + 3 ≤ 3 * n by omega) (show 6 * (2 * ql + 2) + 40 ≤ 60 * n by omega)
      rw [show 3 * n * (60 * n) = (3 * 60) * (n * n) by ac_rfl, show 3 * 60 = 180 by decide, ← sq] at ha
      exact le_trans ha (Nat.mul_le_mul (by decide : 180 ≤ 200) hn2M)
    have h4a : 6000 * (ql + 1) ≤ 6000 * M := Nat.mul_le_mul_left 6000 (by rw [← hn_def]; exact hnM)
    have h4b : 60 * (ql + 1 + ql + ql) ≤ 180 * M :=
      le_trans (by clear * - hn_def hql_le; omega : _ ≤ 180 * n) (Nat.mul_le_mul_left 180 hnM)
    have h4c : 12000 ≤ 12000 * M := Nat.le_mul_of_pos_right 12000 h1M
    have hsum : sMid ≤ 131072 * M := by
      change 24 * K * _ + (2 * ql + 3) * _ + 6000 * _ + 60 * _ + 12000 ≤ _
      have hd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h3) h4a) h4b) h4c
      have hsumM : 52000 * M + 200 * M + 6000 * M + 180 * M + 12000 * M ≤ 131072 * M := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right M (by decide)
      exact le_trans hd hsumM
    exact le_trans hsum (le_trans (hpowC2 131072 17 (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
  set sBody := (B_pad + B_pad) + (bppNumTrials ql + 2) * sIn + sMid
  have hStep : sBody ≤ 2 ^ (34 * n) := by
    have hA : B_pad + B_pad ≤ 2 ^ (26 * n) := hmax hBp hBp (by decide) (by decide)
    have hB : (bppNumTrials ql + 2) * sIn ≤ 2 ^ (32 * n) :=
      le_trans (mul_le_pow_two_add hT hIn) (Nat.pow_le_pow_right (by decide) (by omega))
    have hAB' : (B_pad + B_pad) + (bppNumTrials ql + 2) * sIn ≤ 2 ^ (33 * n) :=
      hmax hA hB (by decide) (by decide)
    exact hmax hAB' hMid (by decide) (by decide)
  have hKstep : K * sBody ≤ 2 ^ (35 * n) :=
    le_trans (mul_le_pow_two_add h2q hStep) (Nat.pow_le_pow_right (by decide) (by omega))
  set sRest := B_cnt + 4 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) + 200
  have hRest : sRest ≤ 2 ^ (25 * n) := by
    have h1 : B_cnt ≤ 50 * M := by
      have hb := Nat.mul_le_mul_left n (show 6 * 2 ^ ql + 15 ≤ 21 * 2 ^ n by omega)
      rw [Nat.mul_left_comm] at hb
      have hb' : n * (6 * 2 ^ ql + 15) ≤ 21 * M :=
        le_trans hb (Nat.mul_le_mul_left 21 (Nat.mul_le_mul_right _ hn_n2))
      change n * (6 * 2 ^ ql + 15) + 20 ≤ 50 * M
      have hsumM : 21 * M + 20 * M ≤ 50 * M := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right M (by decide)
      exact le_trans (Nat.add_le_add hb' (Nat.le_mul_of_pos_right 20 h1M)) hsumM
    have h2 : 4 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) ≤ 10000 * M := by
      have hc := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2q) hQprod
      change 4 * 2 ^ ql * _ ≤ _
      rw [show (4 * 2 ^ n) * (2160 * n ^ 2) = (4 * 2160) * M by dsimp only [M]; ac_rfl,
        show 4 * 2160 = 8640 by decide] at hc
      exact le_trans hc (Nat.mul_le_mul_right M (by decide))
    have hsum : sRest ≤ 16384 * M := by
      change B_cnt + _ + 200 ≤ _
      have hsumM : (50 * M + 10000 * M) + 200 * M ≤ 16384 * M := by
        rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right M (by decide)
      exact le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_mul_of_pos_right 200 h1M)) hsumM
    exact le_trans hsum (le_trans (hpowC2 16384 14 (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hEq : B_cnt + K * (B_pad + B_pad + (bppNumTrials ql + 2) * sIn +
      24 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) +
      (2 * ql + 3) * (6 * (2 * ql + 2) + 40) +
      6000 * (ql + 1) + 60 * (ql + 1 + ql + ql) + 12000) +
      4 * K * (bppNumTrials ql * (4 * ql + 38) + 2 * ql + 24) + 200 =
      K * sBody + sRest := by
    dsimp only [sBody, sMid, sRest]; ac_rfl
  rw [hEq]; exact hmax hKstep hRest (by decide) (by decide)

/-- **Allender–Strauss Simultaneous Universal `E`-Measure Theorem for `BPP`
(`hasEMeasureZero_not_bpp_subset_PA`):**
A single constructive `E`-time martingale succeeds on EVERY oracle `A` for which `BPP ⊈ P^A`.
Equivalently, `{A : Oracle | ∀ L, InBPP L → InPA A L}` has Lutz `E`-measure `1`. -/
theorem hasEMeasureZero_not_bpp_subset_PA :
    HasEMeasureZero {A : Oracle | ¬ ∀ L : Lang, InBPP L → InPA A L} := by
  let progE : WordProg := wordBppSumProg simOutUnivProg univPadProg univPadProg pow2WordProg
  refine ⟨⟨sparseSumMart (wordBppWt rLenUniv) (wordBppComp simOutUniv rLenUniv rLenUniv),
    isMartingale_sparseSumMart_wordBpp simOutUniv rLenUniv rLenUniv, progE, 40, fun A q => ?_⟩, ?_⟩
  · set K := 2 ^ q.length
    have hK : ∀ z : Word, wordToNat (bppAddr 0 (rLenUniv z) z 0 0) < wordToNat q → wordToNat z < K := fun z hz => by
      have hlen := length_le_of_wordToNat_le (Nat.le_of_lt hz)
      rw [bppAddr_length] at hlen
      have hb := wordToNat_bounds z
      have hp : 2 ^ (z.length + 1) ≤ 2 ^ q.length := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [K]; omega
    have hL : ∀ j < K, (natToWord j).length ≤ q.length := fun j hj =>
      (natToWord_length_le_iff j q.length).mpr (by
        have hpos : 1 ≤ 2 ^ q.length := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]; dsimp only [K] at hj; omega)
    let padEff : Word → ℕ := fun z => min (rLenUniv z) (q.length + 1)
    have hPadEff : ∀ j < K, let z := natToWord j; padEff z ≤ q.length + 1 ∧
        (wordToNat (bppAddr 0 (padEff z) z 0 0) < wordToNat q ↔
          wordToNat (bppAddr 0 (rLenUniv z) z 0 0) < wordToNat q) ∧
        (wordToNat (bppAddr 0 (rLenUniv z) z 0 0) < wordToNat q → padEff z = rLenUniv z ∧ rLenUniv z ≤ q.length) := by
      intro j _
      set z := natToWord j
      have hmin : padEff z ≤ q.length + 1 := min_le_right _ _
      by_cases hle : rLenUniv z ≤ q.length
      · have heq : padEff z = rLenUniv z := min_eq_left (by omega)
        exact ⟨hmin, by rw [heq], fun _ => ⟨heq, hle⟩⟩
      · have hgt : q.length + 1 ≤ rLenUniv z := by omega
        have heq : padEff z = q.length + 1 := min_eq_right hgt
        have hno1 : ¬ wordToNat (bppAddr 0 (padEff z) z 0 0) < wordToNat q := fun h => by
          have := length_le_of_wordToNat_le (Nat.le_of_lt h); rw [bppAddr_length, heq] at this; omega
        have hno2 : ¬ wordToNat (bppAddr 0 (rLenUniv z) z 0 0) < wordToNat q := fun h => by
          have := length_le_of_wordToNat_le (Nat.le_of_lt h); rw [bppAddr_length] at this; omega
        exact ⟨hmin, ⟨fun h => False.elim (hno1 h), fun h => False.elim (hno2 h)⟩, fun h => False.elim (hno2 h)⟩
    set B_cnt := (q.length + 1) * (6 * 2 ^ q.length + 15) + 20
    set B_pad := 200 * (q.length + q.length + 10) ^ 3 + 2000
    set B_out := (q.length + 1) * (100 * q.length + 700) + (q.length + 1) * (6 * 2 ^ q.length + 15) +
      8 * 2 ^ q.length + 30 * (q.length + q.length) + 800
    rcases runsIn_wordBppSumProg A simOutUnivProg univPadProg univPadProg pow2WordProg
        simOutUniv rLenUniv rLenUniv padEff q K q.length q.length (q.length + 1)
        B_out B_pad B_pad B_cnt
        hK hL hPadEff (runsIn_pow2WordProg A q)
        (fun j hj => runsIn_mono (runsIn_univPadProg A q (natToWord j)) (by
          have := hL j hj; dsimp only [B_pad]; gcongr))
        (fun j hj hact => by
          have hEq := (hPadEff j hj).2.2 hact
          rw [← hEq.1]
          exact runsIn_mono (runsIn_univPadProg A q (natToWord j)) (by
            have := hL j hj; dsimp only [B_pad]; gcongr))
        (fun j hj hact r hr => runsIn_mono (runsIn_simOutUnivProg A (natToWord j) r) (by
          have hzL := hL j hj; have hrL : r.length ≤ q.length := by rw [hr]; exact ((hPadEff j hj).2.2 hact).2
          have h2z : 2 ^ (natToWord j).length ≤ 2 ^ q.length := Nat.pow_le_pow_right (by omega) hzL
          have ha : ((natToWord j).length + 1) * (100 * (natToWord j).length + 700) ≤
              (q.length + 1) * (100 * q.length + 700) := Nat.mul_le_mul (by omega) (by omega)
          have hb : ((natToWord j).length + 1) * (6 * 2 ^ (natToWord j).length + 15) ≤
              (q.length + 1) * (6 * 2 ^ q.length + 15) := Nat.mul_le_mul (by omega) (by omega)
          dsimp only [B_out]; omega)) with ⟨tr, hrun, htr⟩
    rcases (runsIn_mono hrun (univ_bpp_fuel_le q.length)).eval with ⟨rem, hrem⟩
    exact ⟨tr, rem, hrem, htr⟩
  · intro A hnot B
    change ¬ ∀ L : Lang, InBPP L → InPA A L at hnot; push Not at hnot
    rcases hnot with ⟨L, ⟨M⟩, hnotIn⟩
    set e := encodeWordProg M.prog
    set pref := makeTagPrefix e M.cRand M.kRand
    set P_len := pref.length
    let out' : Word → Word → Bool := fun z r => M.out (z.drop P_len) r
    let rLen' : ℕ → ℕ := fun m => M.rLen (m - P_len)
    let evalOut' : WordProg :=
      .call (.mkPair (.call (.prim .fst (.var 0)) (dropNProg P_len)) (.prim .snd (.var 0))) M.prog
    let pRLen' : WordProg := .call (dropNProg P_len) (unaryPowProg M.cRand M.kRand)
    have hof' : evalOut'.isOracleFree = true := by
      simp [evalOut', WordProg.isOracleFree, dropNProg_isOracleFree, M.isOF]
    set C_r := (M.cRand + 1) * (40 * (M.kRand + 1)) * 2 ^ (M.kRand + 1) + 2 * P_len + 40
    have hpRLenRun : ∀ (O : Oracle) (z : Word),
        RunsIn O [.word z] pRLen' (C_r * (z.length + 1) ^ (M.kRand + 2))
          (.word (zerosWord (rLen' z.length))) [] := fun O z => by
      rcases runsIn_unaryPowProg M.cRand M.kRand (z.drop P_len) with ⟨Bu, hBu, hrunU⟩
      have hrunU' : RunsIn O [.word (z.drop P_len)] (unaryPowProg M.cRand M.kRand) Bu
          (.word (zerosWord (rLen' z.length))) [] := fun F hF => by
        rcases hrunU F hF with ⟨rem, hrem, hge⟩
        have hrem' := evalProg_oracleFree_indep (unaryPowProg_isOracleFree M.cRand M.kRand)
          emptyOracle O F _ hrem
        rw [List.length_drop] at hrem'
        exact ⟨rem, hrem', hge⟩
      have hcall := runsIn_call (runsIn_dropNProg O z P_len) hrunU'
      simp only [List.append_nil] at hcall
      refine runsIn_mono hcall ?_
      set n := z.length + 1
      have hdl : (z.drop P_len).length ≤ z.length := by simp
      have h1 : ((z.drop P_len).length + 2) ^ (M.kRand + 1) ≤
          2 ^ (M.kRand + 1) * n ^ (M.kRand + 1) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have h2 : n ^ (M.kRand + 1) ≤ n ^ (M.kRand + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hn1 : n ≤ n ^ (M.kRand + 2) := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ M.kRand + 2)
      have h4 : P_len * (z.length + 2) ≤ (2 * P_len) * n ^ (M.kRand + 2) := by
        have h4a := Nat.mul_le_mul_left P_len (by omega : z.length + 2 ≤ 2 * n)
        rw [Nat.mul_left_comm, ← Nat.mul_assoc] at h4a
        exact le_trans h4a (Nat.mul_le_mul_left _ hn1)
      have h5 : Bu ≤ (M.cRand + 1) * (40 * (M.kRand + 1)) * 2 ^ (M.kRand + 1) *
          n ^ (M.kRand + 2) + 20 := by
        have ha := Nat.mul_le_mul_left ((M.cRand + 1) * (40 * (M.kRand + 1)))
          (le_trans h1 (Nat.mul_le_mul_left _ h2))
        exact le_trans hBu (Nat.add_le_add_right (le_of_le_of_eq ha (by ac_rfl)) 20)
      have h6 : 1 ≤ n ^ (M.kRand + 2) := Nat.one_le_pow _ _ (by omega)
      have hexp : C_r * n ^ (M.kRand + 2) =
          (M.cRand + 1) * (40 * (M.kRand + 1)) * 2 ^ (M.kRand + 1) * n ^ (M.kRand + 2) +
          (2 * P_len) * n ^ (M.kRand + 2) + 40 * n ^ (M.kRand + 2) := by
        dsimp only [C_r]; simp only [Nat.add_mul]
      omega
    have hrLenBd : ∀ m, rLen' m ≤ C_r * (m + 1) ^ (M.kRand + 2) := fun m => by
      have h1 : M.rLen (m - P_len) ≤ M.rLen m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have h2 := mul_add_two_pow_le M.cRand M.kRand m
      have h3 : (m + 1) ^ M.kRand ≤ (m + 1) ^ (M.kRand + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : M.cRand * 2 ^ M.kRand ≤ C_r := by
        have ha : 2 ^ M.kRand ≤ 2 ^ (M.kRand + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : M.cRand ≤ (M.cRand + 1) * (40 * (M.kRand + 1)) :=
          le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
        have hc := Nat.mul_le_mul hb ha
        dsimp only [C_r]; omega
      exact le_trans h1 (le_trans h2 (Nat.mul_le_mul h4 h3))
    have hderandZ : InPA A (bppDerandLang out' rLen' rLen' 0 A) := by
      set kOut := max M.kTime (M.kRand + 2) + 2
      refine inPA_bppDerand evalOut' pRLen' pRLen' hof' out' rLen' rLen' 0
        (M.cTime + 2 * P_len + 4 * C_r + 30) kOut
        C_r (M.kRand + 2) C_r (M.kRand + 2)
        ?_ hpRLenRun hpRLenRun hrLenBd hrLenBd A
      intro z r hr
      have hdrop := runsIn_call (runsIn_prim (op := .fst)
          (runsIn_var_eq (A := emptyOracle) (env := [.pair (.word z) (.word r)]) (i := 0)
            (v := .pair (.word z) (.word r)) rfl))
        (by simp only [evalPrim]; exact runsIn_dropNProg emptyOracle z P_len)
      have hsnd := runsIn_prim (op := .snd)
        (runsIn_var_eq (A := emptyOracle) (env := [.pair (.word z) (.word r)]) (i := 0)
          (v := .pair (.word z) (.word r)) rfl)
      simp only [evalPrim, List.append_nil] at hdrop hsnd
      have hhr : r.length = M.rLen (z.drop P_len).length := by simp [rLen', hr]
      rcases M.eval_spec (z.drop P_len) r hhr with ⟨rem, hrem⟩
      have hcall := runsIn_call (runsIn_mkPair hdrop hsnd) (runsIn_of_eval hrem)
      simp only [List.append_nil] at hcall
      refine (runsIn_mono hcall ?_).eval
      set n := z.length + 1 with hn_def
      have h1n : 1 ≤ n := by omega
      have hdl : (z.drop P_len).length ≤ z.length := by simp
      have h1 : M.cTime * ((z.drop P_len).length + 1) ^ M.kTime ≤ M.cTime * n ^ kOut :=
        Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right h1n (by dsimp only [kOut]; omega)))
      have h2 : n ≤ n ^ kOut := by
        simpa [pow_one] using Nat.pow_le_pow_right h1n (by dsimp only [kOut]; omega : 1 ≤ kOut)
      have h1k : 1 ≤ n ^ kOut := Nat.one_le_pow _ _ h1n
      have hrle : r.length ≤ C_r * n ^ kOut := by
        have ha : r.length ≤ C_r * n ^ (M.kRand + 2) := by rw [hr]; exact hrLenBd z.length
        exact le_trans ha (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right h1n (by dsimp only [kOut]; omega)))
      have h5 : (M.cTime + 2 * P_len + 4 * C_r + 30) * n ^ kOut =
          M.cTime * n ^ kOut + (2 * P_len) * n ^ kOut + 4 * (C_r * n ^ kOut) + 30 * n ^ kOut := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have h6 : P_len * (z.length + 2) ≤ (2 * P_len) * n ^ kOut := by
        have h6a := Nat.mul_le_mul_left P_len (by omega : z.length + 2 ≤ 2 * n)
        rw [Nat.mul_left_comm, ← Nat.mul_assoc] at h6a
        exact le_trans h6a (Nat.mul_le_mul_left _ h2)
      simp only [primCost, evalPrim, valSize]
      omega
    have hderandX : InPA A (fun x => bppDerandLang out' rLen' rLen' 0 A (pref ++ x)) :=
      inPA_comp_prefix pref hderandZ
    have hinf : ∀ N : ℕ, ∃ x : Word, N ≤ wordToNat x ∧ bppDerandLang out' rLen' rLen' 0 A (pref ++ x) ≠ L x := by
      intro N; by_contra hall; push Not at hall
      exact hnotIn (inPA_of_eventually_eq hderandX ⟨N, hall⟩)
    rcases poly_eventually_le_two_pow M.cTime M.kTime with ⟨N0, hN0⟩
    let k0 : ℕ := max N0 (B.num.natAbs + 1)
    have hk0 : B < (k0 : ℚ) :=
      lt_of_lt_of_le (rat_lt_natAbs_add_one B) (by exact_mod_cast (le_max_right N0 (B.num.natAbs + 1)))
    rcases hinf (2 ^ k0 - 1) with ⟨x, hxN, hne⟩
    have hxk : k0 ≤ x.length := by
      have := (natToWord_length_ge_iff (wordToNat x) k0).mpr hxN
      rwa [natToWord_wordToNat] at this
    set z := pref ++ x
    have hparseZ : parseTagWord z = (e, M.cRand, M.kRand, x) := parseTagWord_makeTagPrefix e M.cRand M.kRand x
    have hrlenZ : rLenUniv z = M.rLen x.length := by simp [rLenUniv, hparseZ, BPPProg.rLen]
    have hrlenZ' : rLen' z.length = M.rLen x.length := by simp [rLen', z, P_len]
    have hsimAgree : ∀ r : Word, r.length = M.rLen x.length → simOutUniv z r = M.out x r := fun r hr => by
      rcases M.eval_spec x r hr with ⟨rem, hrem⟩
      have hle : M.cTime * (x.length + 1) ^ M.kTime ≤ 2 ^ z.length :=
        le_trans (hN0 x.length (le_trans (le_max_left _ _) hxk))
          (Nat.pow_le_pow_right (by omega) (by simp [z]))
      rcases evalProg_mono hle hrem with ⟨rem', hrem', _⟩
      simp only [simOutUniv, hparseZ, e, decodeWordProg_encodeWordProg, hrem', valIsTrue_boolVal]
    have hout'Agree : ∀ r : Word, out' z r = M.out x r := fun r => by simp [out', z, P_len]
    set N_end := wordToNat (bppAddr 0 (rLenUniv z) z (bppNumTrials z.length) (rLenUniv z)) + 1
    refine ⟨N_end, ?_⟩
    have hi0 : wordToNat (bppAddr 0 (rLenUniv z) z 0 0) < (charPrefix A N_end).length := by
      rw [charPrefix_length]
      have h1 : wordToNat (bppAddr 0 (rLenUniv z) z 0 0) <
          wordToNat (bppAddr 0 (rLenUniv z) z (bppNumTrials z.length) (rLenUniv z)) :=
        wordToNat_length_lt (by simp only [bppAddr_length, bppNumTrials]; omega)
      omega
    have hge := sparseSumMart_ge_term (wt := wordBppWt rLenUniv) (G := wordBppComp simOutUniv rLenUniv rLenUniv)
      (wordBppWt_nonneg rLenUniv) (wordBppWt_sum_le_one rLenUniv)
      (fun i w => by
        unfold wordBppComp
        cases decodeBppAddr0 (natToWord i) with
        | none => exact zero_le_one
        | some px =>
            dsimp only; split_ifs
            exact bppWordMart_nonneg simOutUniv 0 px.1 (rLenUniv px.2) px.2 w; exact zero_le_one) hi0
    have hwtEq : wordBppWt rLenUniv (wordToNat (bppAddr 0 (rLenUniv z) z 0 0)) = (1 / 2 : ℚ) ^ (2 * z.length + 2) := by
      simp [wordBppWt, natToWord_wordToNat, decodeBppAddr0_bppAddr]
    have hcompEq : wordBppComp simOutUniv rLenUniv rLenUniv (wordToNat (bppAddr 0 (rLenUniv z) z 0 0))
        (charPrefix A N_end) = bppWordMart simOutUniv 0 (rLenUniv z) (rLenUniv z) z (charPrefix A N_end) := by
      simp [wordBppComp, natToWord_wordToNat, decodeBppAddr0_bppAddr]
    rw [hwtEq, hcompEq] at hge
    have herrZ : 3 * ((wordsOfLen (rLenUniv z)).filter (fun r => decide (simOutUniv z r ≠ L x))).length ≤
        2 ^ (rLenUniv z) := by
      rw [hrlenZ]
      have hfilt : (wordsOfLen (M.rLen x.length)).filter (fun r => decide (simOutUniv z r ≠ L x)) =
          (wordsOfLen (M.rLen x.length)).filter (fun r => decide (M.out x r ≠ L x)) :=
        List.filter_congr fun r hr => by rw [hsimAgree r ((mem_wordsOfLen_iff _ _).mp hr)]
      rw [hfilt]; exact M.err_bound x
    have hmaj := bppMajBit_eq_of_err_bound simOutUniv (rLenUniv z) z (L x) herrZ
    have hneSim : bppDerandLang simOutUniv (fun _ => rLenUniv z) (fun _ => rLenUniv z) 0 A z ≠ L x := by
      have hscEq : bppDerandScore simOutUniv A 0 (rLenUniv z) z (rLenUniv z) =
          bppDerandScore out' A 0 (rLen' z.length) z (rLen' z.length) := by
        rw [hrlenZ, hrlenZ']; unfold bppDerandScore
        exact congrArg List.sum (List.map_congr_left fun τ _ => by
          rw [hsimAgree _ (by simp [oracleRandWord]), hout'Agree])
      simpa [bppDerandLang, hscEq] using hne
    have hhalf := bppDerandLang_ne_imp_half_bad simOutUniv
      (fun _ => rLenUniv z) (fun _ => rLenUniv z) 0 A z (L x) hneSim
    rw [← hmaj.1] at hhalf
    have hrev : ∀ τ < bppNumTrials z.length, ∀ j < rLenUniv z,
        wordToNat (bppAddr 0 (rLenUniv z) z τ j) < N_end := fun τ hτ j hj => by
      have h1 : wordToNat (bppAddr 0 (rLenUniv z) z τ j) <
          wordToNat (bppAddr 0 (rLenUniv z) z (bppNumTrials z.length) (rLenUniv z)) :=
        wordToNat_length_lt (by simp only [bppAddr_length]; omega)
      omega
    have hwm := bppWordMart_ge_pow_two_of_maj_err simOutUniv 0 (rLenUniv z) (rLenUniv z) z A N_end
      hmaj.2 hrev hhalf
    have hmul : (2 : ℚ) ^ (z.length + 2) ≤
        (1 / 2 : ℚ) ^ (2 * z.length + 2) *
          bppWordMart simOutUniv 0 (rLenUniv z) (rLenUniv z) z (charPrefix A N_end) := by
      have hEq : (2 : ℚ) ^ (z.length + 2) = (1 / 2 : ℚ) ^ (2 * z.length + 2) * (2 : ℚ) ^ (3 * z.length + 4) := by
        have hp : (2 : ℚ) ^ (3 * z.length + 4) = (2 : ℚ) ^ (2 * z.length + 2) * (2 : ℚ) ^ (z.length + 2) :=
          pow_add (2 : ℚ) _ _ ▸ congrArg ((2 : ℚ) ^ ·) (by clear * -; omega)
        rw [hp, ← mul_assoc, ← mul_pow, half_mul_two, one_pow, one_mul]
      rw [hEq]; exact mul_le_mul_of_nonneg_left hwm (pow_nonneg half_nonneg _)
    have hB : B < (2 : ℚ) ^ (z.length + 2) := by
      have h1 : (k0 : ℚ) ≤ (2 : ℚ) ^ k0 := by exact_mod_cast nat_le_two_pow k0
      have h2 : (2 : ℚ) ^ k0 ≤ (2 : ℚ) ^ (z.length + 2) :=
        pow_le_pow_right₀ one_le_two_q (by simp only [z, List.length_append]; omega)
      exact lt_of_lt_of_le hk0 (le_trans h1 h2)
    exact le_of_lt (lt_of_lt_of_le hB (le_trans hmul hge))


/-! ## Section 3: Random Oracles, Dependency Sharpness, and Lutz Strict Separation -/

/-- A language/oracle `A` is **`P`-random** iff no `P`-time martingale succeeds on `A`. -/
def IsPRandom (A : Oracle) : Prop := ∀ M : PTimeMartingale, ¬ Succeeds M.d A

/-- A language/oracle `A` is **`E_{1/r}`-random** iff no `E_{1/r}`-time martingale succeeds on `A`. -/
def IsEepsRandom (r : ℕ) (A : Oracle) : Prop := ∀ M : EepsMartingale r, ¬ Succeeds M.d A

/-- A language/oracle `A` is **`E`-random** iff no Lutz `E`-time martingale succeeds on `A`. -/
def IsERandom (A : Oracle) : Prop := ∀ M : EMeasureMartingale, ¬ Succeeds M.d A

/-- Every `E`-random oracle is `E_{1/r}`-random. -/
theorem isERandom_imp_isEepsRandom {r : ℕ} {A : Oracle} (hA : IsERandom A) : IsEepsRandom r A := by
  intro M hS
  rcases hasEepsMeasureZero_imp_hasEMeasureZero (X := {A}) ⟨M, fun _ h => h ▸ hS⟩ with ⟨M', hM'⟩
  exact hA M' (hM' A rfl)

/-- Every `E_{1/r}`-random oracle (`r ≥ 1`) is `P`-random. -/
theorem isEepsRandom_imp_isPRandom {r : ℕ} (hr : 1 ≤ r) {A : Oracle} (hA : IsEepsRandom r A) :
    IsPRandom A := by
  intro M hS
  rcases hasPMeasureZero_imp_hasEepsMeasureZero hr (X := {A}) ⟨M, fun _ h => h ▸ hS⟩ with ⟨M', hM'⟩
  exact hA M' (hM' A rfl)

/-- Every `E`-random oracle is `P`-random. -/
theorem isERandom_imp_isPRandom {A : Oracle} (hA : IsERandom A) : IsPRandom A :=
  isEepsRandom_imp_isPRandom (le_refl 1) (isERandom_imp_isEepsRandom hA)

/-- **Allender–Strauss Random-Oracle Derandomization (`E_{1/r}`-random):**
For every `r ≥ 1`, every `E_{1/r}`-random oracle `A` satisfies `BPP ⊆ P^A`. -/
theorem bpp_subset_PA_of_isEepsRandom {r : ℕ} (hr : 1 ≤ r) {A : Oracle} (hA : IsEepsRandom r A) :
    ∀ L : Lang, InBPP L → InPA A L := fun L hL => by
  by_contra hnot
  rcases hasEepsMeasureZero_badOracles_bpp hr hL with ⟨M, hM⟩
  exact hA M (hM A hnot)

/-- **Allender–Strauss Random-Oracle Derandomization (`E`-random):**
Every `E`-random oracle `A` satisfies `BPP ⊆ P^A`. -/
theorem bpp_subset_PA_of_isERandom {A : Oracle} (hA : IsERandom A) :
    ∀ L : Lang, InBPP L → InPA A L :=
  bpp_subset_PA_of_isEepsRandom (le_refl 1) (isERandom_imp_isEepsRandom hA)

/-- No `E`-random oracle is polynomially sparse (`SPARSE` has `E`-measure zero). -/
theorem not_isPolySparse_of_isERandom {A : Oracle} (hA : IsERandom A) : ¬ IsPolySparse A := fun hS => by
  rcases hasEMeasureZero_polySparse with ⟨M, hM⟩
  exact hA M (hM A hS)

/-- No `P`-random oracle is tally (`TALLY` has `P`-measure zero). -/
theorem not_isTally_of_isPRandom {A : Oracle} (hA : IsPRandom A) : ¬ IsTally A := fun hT => by
  rcases hasPMeasureZero_tally with ⟨M, hM⟩
  exact hA M (hM A hT)

/-- No `E`-random oracle belongs to `P` (`P` has `E`-measure zero). -/
theorem not_inP_of_isERandom {A : Oracle} (hA : IsERandom A) : ¬ InP A := fun hP => by
  rcases hasEMeasureZero_inP with ⟨M, hM⟩
  exact hA M (hM A hP)

/-- Every `P`-time martingale fails on some language in `InP` (`diagLang M.d`). -/
theorem exists_inP_not_succeeds (M : PTimeMartingale) : ∃ L : Lang, InP L ∧ ¬ Succeeds M.d L :=
  ⟨diagLang M.d, diagLang_inP M, diagLang_not_succeeds M.isMart⟩

/-- **Order-Dependence / Exponential Prefix Size (`standard_lex_prefix_exp_size`):**
No polynomial-time `WordProg` can query all `wordToNat y < wordToNat x` predecessors on every input `x`:
beyond a threshold `N`, the query trace has strictly fewer than `2 ^ |x| - 1` entries, so some
strictly earlier string `y` is necessarily omitted from the trace. -/
theorem standard_lex_prefix_exp_size (p : WordProg) (c k : ℕ) :
    ∃ x : Word, ∀ (A : Oracle) (v : Val) (tr : List Word) (r : ℕ),
      evalProg A (c * (x.length + 1) ^ k) [.word x] p = some (v, tr, r) →
      ∃ y : Word, wordToNat y < wordToNat x ∧ y ∉ tr := by
  rcases poly_eventually_le_two_pow (c + 2) k with ⟨N, hN⟩
  let m := max N 2
  refine ⟨zerosWord m, fun A v tr r hev => ?_⟩
  have hqb := (evalProg_query_bounds hev).1
  have hlenZ : (zerosWord m).length = m := List.length_replicate
  have htr_lt : tr.length < 2 ^ m - 1 := by
    have h1 := hN m (le_max_left N 2)
    have h2 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h3 : c * (m + 1) ^ k + 2 ≤ (c + 2) * (m + 1) ^ k := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (by omega : 2 ≤ 2 * (m + 1) ^ k) _
    rw [hlenZ] at hqb; omega
  by_contra hall; push Not at hall
  have hsub : ∀ i ∈ List.range (2 ^ m - 1), natToWord i ∈ tr := fun i hi => by
    have hlt : i < 2 ^ m - 1 := List.mem_range.mp hi
    exact hall (natToWord i) (by rw [wordToNat_natToWord, wordToNat_zerosWord]; exact hlt)
  have hnd : ((List.range (2 ^ m - 1)).map natToWord).Nodup :=
    List.nodup_range.map natToWord_injective
  have hcard : 2 ^ m - 1 ≤ tr.length := by
    have hsub' : ∀ w ∈ (List.range (2 ^ m - 1)).map natToWord, w ∈ tr := fun w hw => by
      rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩; exact hsub i hi
    have hc1 : ((List.range (2 ^ m - 1)).map natToWord).toFinset.card ≤ tr.toFinset.card :=
      Finset.card_le_card fun w hw => List.mem_toFinset.mpr (hsub' w (List.mem_toFinset.mp hw))
    have hc2 : ((List.range (2 ^ m - 1)).map natToWord).toFinset.card =
        ((List.range (2 ^ m - 1)).map natToWord).length := List.toFinset_card_of_nodup hnd
    have hc3 : tr.toFinset.card ≤ tr.length := List.toFinset_card_le tr
    simp only [List.length_map, List.length_range] at hc2
    omega
  omega

/-- **Dependency-Set Forcing Lemma (`bet_bit_forces_dep_mem`):**
If a `PTimeMartingale` `M` places a non-trivial bet on string `y` along a prefix `w` of length
`wordToNat y` (`M.d (w ++ [false]) ≠ M.d (w ++ [true])`), then `y` MUST lie in `M.dep (nextWord y)`. -/
theorem bet_bit_forces_dep_mem (M : PTimeMartingale) (y : Word) (w : List Bool)
    (hw : w.length = wordToNat y) (hbet : M.d (w ++ [false]) ≠ M.d (w ++ [true])) :
    y ∈ M.dep (nextWord y) := by
  let L0 : Lang := fun q => if q = y then false else prefixLang w q
  let L1 : Lang := fun q => if q = y then true else prefixLang w q
  have hcp0 : charPrefix L0 (wordToNat (nextWord y)) = w ++ [false] := by
    rw [nextWord, wordToNat_natToWord, charPrefix_succ, natToWord_wordToNat, ← hw]
    have hpref : charPrefix L0 w.length = w := by
      conv_rhs => rw [← charPrefix_prefixLang w]
      exact charPrefix_congr fun q hq => by
        have hne : q ≠ y := fun h => by subst h; omega
        simp [L0, hne]
    rw [hpref]; simp [L0]
  have hcp1 : charPrefix L1 (wordToNat (nextWord y)) = w ++ [true] := by
    rw [nextWord, wordToNat_natToWord, charPrefix_succ, natToWord_wordToNat, ← hw]
    have hpref : charPrefix L1 w.length = w := by
      conv_rhs => rw [← charPrefix_prefixLang w]
      exact charPrefix_congr fun q hq => by
        have hne : q ≠ y := fun h => by subst h; omega
        simp [L1, hne]
    rw [hpref]; simp [L1]
  by_contra hnot
  rcases M.spec L0 (nextWord y) with ⟨tr0, r0, hev0, htr0⟩
  rcases M.spec L1 (nextWord y) with ⟨tr1, r1, hev1, _⟩
  have hcongr : evalProg L1 (M.c * ((nextWord y).length + 1) ^ M.k) [.word (nextWord y)] M.prog =
      some (.rat (M.d (charPrefix L0 (wordToNat (nextWord y)))), tr0, r0) :=
    evalProg_oracle_congr hev0 fun q hq => by
      have hne : q ≠ y := fun h => hnot (h ▸ htr0 q hq)
      simp [L0, L1, hne]
  rw [hev1] at hcongr
  simp only [Option.some.injEq, Prod.mk.injEq, Val.rat.injEq] at hcongr
  rw [hcp0, hcp1] at hcongr
  exact hbet hcongr.1.symm

/-- **Polynomial Dependency-Set Sharpness (`not_hasPMeasureZero_polySparse`):**
Whereas every fixed-polynomial slice `IsSparseWith (fun n => c * (n + 1) ^ k)` has `P`-measure
zero (`hasPMeasureZero_sparseWith`) and the full class `SPARSE` has `E`-measure zero
(`hasEMeasureZero_polySparse`), the full class `SPARSE = {L | IsPolySparse L}` does NOT have
`P`-measure zero under polynomial-sized dependency sets (`¬ HasPMeasureZero {L | IsPolySparse L}`). -/
theorem not_hasPMeasureZero_polySparse : ¬ HasPMeasureZero {L : Lang | IsPolySparse L} := by
  rintro ⟨M, hM⟩
  let step : List Bool → Bool := fun w =>
    let y := natToWord w.length
    if y ∈ M.dep (zerosWord (y.length + 2)) then
      decide (M.d (w ++ [true]) < M.d (w ++ [false]))
    else false
  let pref : ℕ → List Bool := fun m => Nat.rec [] (fun _ w => w ++ [step w]) m
  have hprefLen : ∀ m : ℕ, (pref m).length = m := fun m => by
    induction m with | zero => rfl | succ m ih => simp [pref, ih]
  let L : Lang := fun x => step (pref (wordToNat x))
  have hcp : ∀ m : ℕ, charPrefix L m = pref m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [charPrefix_succ, ih]; change pref m ++ [step (pref (wordToNat (natToWord m)))] = pref m ++ [step (pref m)]
        rw [wordToNat_natToWord]
  have hle : ∀ m : ℕ, M.d (charPrefix L m) ≤ M.d [] := fun m => by
    induction m with
    | zero => exact le_refl _
    | succ m ih =>
        rw [charPrefix_succ, hcp m]
        rw [hcp m] at ih
        set w := pref m; set y := natToWord m
        have hwl : w.length = wordToNat y := by rw [hprefLen, wordToNat_natToWord]
        have havg := M.isMart.2 w
        have hLy : L y = step w := by simp [L, y, wordToNat_natToWord, w]
        rw [hLy]; dsimp only [step]
        have hwy : natToWord w.length = y := by rw [hprefLen]
        rw [hwy]
        by_cases hmem : y ∈ M.dep (zerosWord (y.length + 2))
        · simp only [hmem, ↓reduceIte]
          by_cases hlt : M.d (w ++ [true]) < M.d (w ++ [false])
          · rw [decide_eq_true hlt]
            have hle2 : 2 * M.d (w ++ [true]) ≤ 2 * M.d w := by
              rw [havg, two_mul]; exact add_le_add (le_of_lt hlt) (le_refl _)
            exact le_trans (le_of_mul_le_mul_left hle2 (by exact_mod_cast (by decide : 0 < 2))) ih
          · rw [decide_eq_false hlt]
            have hle2 : 2 * M.d (w ++ [false]) ≤ 2 * M.d w := by
              rw [havg, two_mul]; exact add_le_add (le_refl _) (not_lt.mp hlt)
            exact le_trans (le_of_mul_le_mul_left hle2 (by exact_mod_cast (by decide : 0 < 2))) ih
        · simp only [hmem, ↓reduceIte]
          have hnotNext : y ∉ M.dep (nextWord y) := fun h => hmem (M.validDep.prefix_mono
            (zerosWord (y.length + 2)) (nextWord y)
            (Nat.le_of_lt (wordToNat_length_lt (by
              have := nextWord_length_le y; simp only [zerosWord, List.length_replicate]; omega))) y h)
          have heq : M.d (w ++ [false]) = M.d (w ++ [true]) := by
            by_contra hne; exact hnotNext (bet_bit_forces_dep_mem M y w hwl hne)
          have hle2 : 2 * M.d (w ++ [false]) ≤ 2 * M.d w := by rw [havg, two_mul, heq]
          exact le_trans (le_of_mul_le_mul_left hle2 (by exact_mod_cast (by decide : 0 < 2))) ih
  have hsparse : IsPolySparse L := by
    rcases M.validDep.poly_card with ⟨c, k, hcard⟩
    refine ⟨c * 3 ^ k, k, fun n => ?_⟩
    set xs := (wordsOfLen n).filter (fun x => L x)
    have hsub : ∀ x ∈ xs, x ∈ M.dep (zerosWord (n + 2)) := fun x hx => by
      rw [List.mem_filter, mem_wordsOfLen_iff] at hx
      have hLx : step (pref (wordToNat x)) = true := hx.2
      dsimp only [step] at hLx
      rw [hprefLen, natToWord_wordToNat, hx.1] at hLx
      by_contra hnot; simp [hnot] at hLx
    have hnd : xs.Nodup := (wordsOfLen_nodup n).filter _
    have hc1 : xs.toFinset.card ≤ (M.dep (zerosWord (n + 2))).toFinset.card :=
      Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    have hc2 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnd
    have hc3 : (M.dep (zerosWord (n + 2))).toFinset.card ≤ (M.dep (zerosWord (n + 2))).length :=
      List.toFinset_card_le _
    have hc4 := hcard (zerosWord (n + 2))
    have hzl : (zerosWord (n + 2)).length = n + 2 := List.length_replicate
    rw [hzl] at hc4
    have hpow : (n + 2 + 1) ^ k ≤ 3 ^ k * (n + 1) ^ k := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
    have hc5 : c * (n + 2 + 1) ^ k ≤ c * 3 ^ k * (n + 1) ^ k :=
      Nat.mul_assoc c (3 ^ k) ((n + 1) ^ k) ▸ Nat.mul_le_mul_left c hpow
    change xs.length ≤ c * 3 ^ k * (n + 1) ^ k
    omega
  rcases hM L hsparse (M.d [] + 1) with ⟨m, hm⟩
  exact absurd (lt_of_lt_of_le (lt_add_one (M.d [])) (le_trans hm (hle m))) (lt_irrefl _)

/-- **Lutz's Unconditional Strict Separation (`lutz_strict_separation_P_vs_E`):**
Every `P`-measure-zero class has `E`-measure zero, yet `InP` itself has `E`-measure zero
(`HasEMeasureZero InP`) while NOT having `P`-measure zero (`¬ HasPMeasureZero InP`), and likewise
`SPARSE` has `E`-measure zero while NOT having `P`-measure zero. -/
theorem lutz_strict_separation_P_vs_E :
    (∀ X : Set Lang, HasPMeasureZero X → HasEMeasureZero X) ∧
    (¬ HasPMeasureZero InP ∧ HasEMeasureZero InP) ∧
    (¬ HasPMeasureZero {L : Lang | IsPolySparse L} ∧ HasEMeasureZero {L : Lang | IsPolySparse L}) :=
  ⟨fun _ h => hasPMeasureZero_imp_hasEMeasureZero h,
   ⟨not_hasPMeasureZero_inP, hasEMeasureZero_inP⟩,
   ⟨not_hasPMeasureZero_polySparse, hasEMeasureZero_polySparse⟩⟩

/-- **Unified Allender–Strauss Dependency-Order Sharpness & Lutz Separation Theorem:** -/
theorem as94_dependency_sharpness_and_lutz_separation :
    (∀ (p : WordProg) (c k : ℕ), ∃ x : Word, ∀ (A : Oracle) (v : Val) (tr : List Word) (r : ℕ),
      evalProg A (c * (x.length + 1) ^ k) [.word x] p = some (v, tr, r) →
      ∃ y : Word, wordToNat y < wordToNat x ∧ y ∉ tr) ∧
    (∀ (M : PTimeMartingale) (y : Word) (w : List Bool),
      w.length = wordToNat y → M.d (w ++ [false]) ≠ M.d (w ++ [true]) → y ∈ M.dep (nextWord y)) ∧
    (¬ HasPMeasureZero InP ∧ HasEMeasureZero InP) ∧
    ((∀ c k : ℕ, HasPMeasureZero {L : Lang | IsSparseWith (fun n => c * (n + 1) ^ k) L}) ∧
      ¬ HasPMeasureZero {L : Lang | IsPolySparse L} ∧ HasEMeasureZero {L : Lang | IsPolySparse L}) ∧
    (∀ L : Lang, HasPMeasureZero {A : Oracle | ¬ InPA A L} ↔ InP L) ∧
    ((∀ {r : ℕ}, 1 ≤ r → ∀ {L : Lang}, InBPP L → HasEepsMeasureZero r {A : Oracle | ¬ InPA A L}) ∧
      HasEMeasureZero {A : Oracle | ¬ ∀ L : Lang, InBPP L → InPA A L}) :=
  ⟨standard_lex_prefix_exp_size, bet_bit_forces_dep_mem,
   ⟨not_hasPMeasureZero_inP, hasEMeasureZero_inP⟩,
   ⟨hasPMeasureZero_sparseWith, not_hasPMeasureZero_polySparse, hasEMeasureZero_polySparse⟩,
   hasPMeasureZero_badOracles_iff_inP,
   ⟨fun hr _ hL => hasEepsMeasureZero_badOracles_bpp hr hL, hasEMeasureZero_not_bpp_subset_PA⟩⟩


/-! ## Section 4: Executable Kernel-Checked Witnesses (`decide`) -/

/-- Exact dyadic numerator of the `(3/2, 1/2)` sparse-betting martingale
(`witSparseMart w = witSparseNum w / 2^|w|`). -/
def witSparseNum : Word → ℕ
  | [] => 1
  | false :: rest => 3 * witSparseNum rest
  | true :: rest => witSparseNum rest

/-- Exact dyadic numerator of the complementary `(1/2, 3/2)` martingale (`witDualMart w = witDualNum w / 2^|w|`). -/
def witDualNum : Word → ℕ
  | [] => 1
  | false :: rest => witDualNum rest
  | true :: rest => 3 * witDualNum rest

/-- Rational martingale corresponding to `witSparseNum`. -/
def witSparseMart (w : Word) : ℚ := (witSparseNum w : ℚ) / (2 ^ w.length : ℚ)

/-- Greedy 1-step diagonalization prefix builder over exact dyadic numerators. -/
def witDiagPrefix (num : Word → ℕ) : ℕ → List Bool
  | 0 => []
  | m + 1 =>
      let w := witDiagPrefix num m
      w ++ [decide (num (w ++ [true]) < num (w ++ [false]))]

/-- **Witness 1 (`decide`):** Exact 3-bit Kraft conservation `∑_{x ∈ {0,1}³} 8·d(x) = 8·8·d(ε)` and
Ville's inequality `|{x ∈ {0,1}³ : d(x) ≥ 2}| ≤ 4` on the `(3/2, 1/2)` sparse-betting martingale. -/
theorem witness_kraft_conservation_and_ville_3bit :
    ((wordsOfLen 3).map witSparseNum).sum = 8 * 8 * witSparseNum [] ∧
    ((wordsOfLen 3).filter (fun w => decide (16 ≤ witSparseNum w))).length ≤ 4 := by
  decide

/-- **Witness 2 (`decide`):** Explicit 4-bit greedy diagonalization trace `witDiagPrefix witSparseNum 4`
stays monotonically non-increasing (`d(prefix_i) ≤ d(ε) = 1`, i.e., `witSparseNum (prefix_i) ≤ 2^i`). -/
theorem witness_monotone_diagBit_4bit :
    witDiagPrefix witSparseNum 4 = [true, true, true, true] ∧
    witSparseNum (witDiagPrefix witSparseNum 1) ≤ 2 ^ 1 ∧
    witSparseNum (witDiagPrefix witSparseNum 2) ≤ 2 ^ 2 ∧
    witSparseNum (witDiagPrefix witSparseNum 3) ≤ 2 ^ 3 ∧
    witSparseNum (witDiagPrefix witSparseNum 4) ≤ 2 ^ 4 := by
  decide

/-- **Witness 3 (`decide`):** On the empty 3-bit block `[false, false, false]`, the `(3/2, 1/2)`
sparse-betting martingale reaches exact dyadic capital `27 / 8` (`witSparseNum = 27`, denominator `8`). -/
theorem witness_sparse_betting_hits_27_8 :
    witSparseNum [false, false, false] = 27 ∧ 2 ^ ([false, false, false] : Word).length = 8 := by
  decide

/-- Exact `ℚ` companion of Witness 3: `witSparseMart [false, false, false] = 27 / 8`. -/
theorem witSparseMart_three_false_eq : witSparseMart [false, false, false] = 27 / 8 := by
  simp only [witSparseMart, witSparseNum, List.length_cons, List.length_nil]
  rw [show (2 : ℚ) ^ (0 + 1 + 1 + 1) = 8 by exact_mod_cast (by decide : 2 ^ 3 = 8)]
  push_cast; rfl

/-- **Witness 4 (`decide`):** Exact 2-machine convex combination `d(w) = (1/2) d₁(w) + (1/2) d₂(w)`
(numerator `witSparseNum w + witDualNum w` over `16`) conserves total capital on `{0,1}³` and exceeds
`3 / 2` (`24 / 16`) simultaneously on `[false, false, false]` and `[true, true, true]`. -/
theorem witness_convex_combination_2machine :
    let combNum : Word → ℕ := fun w => witSparseNum w + witDualNum w
    ((wordsOfLen 3).map combNum).sum = 8 * 16 ∧
    24 ≤ combNum [false, false, false] ∧
    24 ≤ combNum [true, true, true] := by
  decide

/-- **Witness 5 (`decide`):** Exact pure-`ℚ` majority-vote error amplification for a `1 / 3`-error
predicate over `{false, false, true}`: 3-fold majority reduces error from `1 / 3` to `7 / 27`, and
5-fold majority reduces error further to `51 / 243` (`< 1 / 4`). -/
theorem witness_bpp_majority_amplification :
    let base : List Bool := [false, false, true]
    let bad3 := (List.flatMap (fun a => List.flatMap (fun b => base.map (fun c => [a, b, c])) base) base).filter
      (fun t => decide (2 ≤ (t.filter id).length))
    let bad5 := (List.flatMap (fun a => List.flatMap (fun b => List.flatMap (fun c =>
      List.flatMap (fun d => base.map (fun e => [a, b, c, d, e])) base) base) base) base).filter
      (fun t => decide (3 ≤ (t.filter id).length))
    bad3.length = 7 ∧ bad5.length = 51 ∧ 4 * bad5.length < 3 ^ 5 := by
  decide

end PNP.AS94DependencyOrderAndSharpnessTheorem
