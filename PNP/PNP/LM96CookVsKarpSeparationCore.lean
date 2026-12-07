/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LM96ResourceMeasureAndMartingaleCore

/-!
# Lutz–Mayordomo (1996): Separating Cook and Karp–Levin Completeness When `NP` Is Not Small

This module formalizes the core separation theorem of Jack H. Lutz and Elvira Mayordomo (1996),
*"Cook versus Karp–Levin: Separating completeness notions if `NP` is not small"*,
*Theoretical Computer Science* **164**(1–2):141–163 (`doi:10.1016/0304-3975(95)00189-1`).

## Architecture
1. **Completeness Hierarchy & Canonical `NP`-Complete Language (`npUnivLang`):**
   Proves `PolyTTRed_implies_PolyTuringRed`, defines many-one (`IsNPManyOneComplete`), truth-table
   (`IsNPTruthTableComplete`), and Cook/Turing (`IsNPCookComplete`) completeness for `NP`, and
   constructs a canonical `≤_m^p`-complete language `npUnivLang ∈ InNP ∩ InE` together with a
   polynomial-time bounded evaluator `evalNPUnivBounded`.
2. **Lutz–Mayordomo Probe-Disjunction Construction (`lmSet X S`):**
   Defines injective length-expanding probe strings `probeStr x i := pairWord x (unary i)`
   (`i < 2 * |x| + 2`) and the tagged language
   `lmSet X S := {false :: z | z ∈ X} ∪ {true :: probeStr x i | probeStr x i ∈ X ∨ x ∈ S}`.
   Proves `lmSet_inNP`, `lmSet_tt_hard_of_non_all_in` (via `4|x| + 4` non-adaptive queries),
   and `probe_all_in_has_p_measure_zero` (via `hasPMeasureZero_borelCantelli`).
3. **Non-`≤_m^p`-Completeness & Main Separation Theorem (`lm96_cook_ne_karp_under_np_not_small`):**
   Using the paired-AND test language `pairAndLang X x := X (x ++ [false]) && X (x ++ [true])`,
   classifies every candidate `≤_m^p`-reduction `f_e` from `pairAndLang X` to `lmSet X npUnivLang`
   into five mutually exclusive buckets and kills every bucket with an explicit uniform family of
   `p`-computable martingales (`M_0`, `M_1`, `M_2`, `M_3`, `M_4a`, `M_4b`), establishing:
   `¬ HasPMeasureZero InNP → ∃ H, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
     ¬ IsNPManyOneComplete H`.
-/

namespace PNP.LM96CookVsKarpSeparationCore

open PNP.LM96ResourceMeasureAndMartingaleCore

/-! ## Section 1: Completeness Hierarchy and Canonical `NP`-Complete Language (`npUnivLang`) -/

/-- Every `≤_{tt}^p` reduction is a `≤_T^p` (Cook) reduction. -/
theorem PolyTTRed_implies_PolyTuringRed {A B : Lang} (h : PolyTTRed A B) : PolyTuringRed A B := by
  rcases h with ⟨cnt, qfn, ev, hcnt, hqfn, hev, hAB⟩
  have hevB : PolyFn (fun y => [isTrueHead (ev y)]) :=
    (PolyFn.ite hev (PolyFn.const [true]) (PolyFn.const [false])).congr fun y => by
      cases isTrueHead (ev y) <;> rfl
  obtain ⟨lc, klc, hlc⟩ := hcnt.length_bound
  obtain ⟨lq, klq, hlq⟩ := hqfn.length_bound
  rcases hcnt with ⟨pc, cc, kc, hofc, hclc, hrunc⟩
  rcases hqfn with ⟨pq, cq, kq, hofq, hclq, hrunq⟩
  rcases hevB with ⟨pe, ce, ke, hofe, hcle, hrune⟩
  let qStep : WordProg :=
    .binary .appendW (.var 1) (.oracleQuery (.letE (.binary .pairW (.var 2) (.var 0)) pq))
  let ansProg : WordProg := .loopCount pc (.const []) qStep
  let mainProg : WordProg := .letE (.binary .pairW (.var 0) ansProg) pe
  let LqArg := 2 + lc + 2
  let KqArg := max 1 klc
  let LqOut := lq * (LqArg + 1) ^ klq
  let Cstep := 10 + 2 * LqArg + lc + LqOut + cq * (LqArg + 1) ^ kq
  let Kstep := max (max KqArg (max klc (KqArg * klq))) (KqArg * kq)
  let Lpair := 2 + lc + 2
  let Kpair := max 1 klc
  let K := max (max kc (klc + Kstep)) (max Kpair (Kpair * ke))
  refine ⟨mainProg, 10 + cc + lc * (Cstep + 1) + Lpair + ce * (Lpair + 1) ^ ke, K,
    by simp [mainProg, ansProg, qStep, ClosedAt, hclc,
      ClosedAt_mono (by omega : 1 ≤ 4) pq hclq, ClosedAt_mono (by omega : 1 ≤ 2) pe hcle], fun x => ?_⟩
  let ans (k : Nat) : Word := (List.range k).map fun i => B (qfn (pairWord x (natToBits i)))
  have hstep_run : ∀ i < (cnt x).length,
      RunsIn qStep B (natToBits i :: ans i :: [x]) (Cstep * (x.length + 1) ^ Kstep) (ans (i + 1)) := by
    intro i hi
    let qarg := pairWord x (natToBits i)
    have hqRun : RunsIn (.letE (.binary .pairW (.var 2) (.var 0)) pq) B (natToBits i :: ans i :: [x])
        ((1 + 1 + binOpCost .pairW x (natToBits i) + 1) + cq * (qarg.length + 1) ^ kq + 1) (qfn qarg) :=
      RunsIn.letE (RunsIn.binary .pairW (RunsIn.var _ _ 2) (RunsIn.var _ _ 0))
        (by rcases hrunq qarg with ⟨r, hr⟩
            exact ⟨r, by rw [evalProg_closedAt1 hclq, evalProg_oracleFree (O₂ := emptyOracle) hofq]; exact hr⟩)
    have hr := RunsIn.binary .appendW (RunsIn.var B (natToBits i :: ans i :: [x]) 1)
      (RunsIn.oracleQuery hqRun)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hr
    have hansEq : evalBinOp .appendW (ans i) [B (qfn qarg)] = ans (i + 1) := by
      simp [evalBinOp, ans, List.range_succ, qarg]
    rw [hansEq] at hr
    refine hr.mono ?_
    have hpS : ∀ j ≤ Kstep, (x.length + 1) ^ j ≤ (x.length + 1) ^ Kstep := fun j hj =>
      Nat.pow_le_pow_right (by omega) hj
    have hqarg_len : qarg.length ≤ LqArg * (x.length + 1) ^ KqArg := by
      have hx : x.length + 1 ≤ (x.length + 1) ^ KqArg := by
        simpa using Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left 1 klc)
      have hiL : (natToBits i).length ≤ lc * (x.length + 1) ^ KqArg :=
        le_trans (natToBits_length_le i) (le_trans (Nat.le_of_lt hi)
          (le_trans (hlc x) (Nat.mul_le_mul_left lc (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))))
      have hpow : 1 ≤ (x.length + 1) ^ KqArg := Nat.one_le_pow _ _ (by omega)
      have heq : LqArg * (x.length + 1) ^ KqArg = 2 * (x.length + 1) ^ KqArg +
          lc * (x.length + 1) ^ KqArg + 2 * (x.length + 1) ^ KqArg := by dsimp only [LqArg]; ring
      simp only [qarg, pairWord_length]; omega
    have hqoutS : (qfn qarg).length ≤ LqOut * (x.length + 1) ^ Kstep :=
      le_trans (le_trans (le_trans (hlq qarg) (Nat.mul_le_mul_left lq
        (Nat.pow_le_pow_left (Nat.add_le_add_right hqarg_len 1) klq)))
        (poly_comp_dom lq klq LqArg KqArg x.length))
        (Nat.mul_le_mul_left _ (hpS (KqArg * klq) (by omega)))
    have hqfuel : cq * (qarg.length + 1) ^ kq ≤ (cq * (LqArg + 1) ^ kq) * (x.length + 1) ^ Kstep :=
      le_trans (le_trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (Nat.add_le_add_right hqarg_len 1) kq))
        (poly_comp_dom cq kq LqArg KqArg x.length))
        (Nat.mul_le_mul_left _ (hpS (KqArg * kq) (by omega)))
    have hqargS : qarg.length ≤ LqArg * (x.length + 1) ^ Kstep :=
      le_trans hqarg_len (Nat.mul_le_mul_left LqArg (hpS KqArg (by omega)))
    have hansS : (ans i).length ≤ lc * (x.length + 1) ^ Kstep := by
      have : (ans i).length = i := by simp [ans]
      exact le_trans (by omega : (ans i).length ≤ (cnt x).length)
        (le_trans (hlc x) (Nat.mul_le_mul_left lc (hpS klc (by omega))))
    have hpowS : 1 ≤ (x.length + 1) ^ Kstep := Nat.one_le_pow _ _ (by omega)
    have hCeq : Cstep * (x.length + 1) ^ Kstep = 10 * (x.length + 1) ^ Kstep +
        2 * (LqArg * (x.length + 1) ^ Kstep) + lc * (x.length + 1) ^ Kstep +
        LqOut * (x.length + 1) ^ Kstep + (cq * (LqArg + 1) ^ kq) * (x.length + 1) ^ Kstep := by
      dsimp only [Cstep]; ring
    simp only [binOpCost, qarg, pairWord_length, List.length_singleton] at *; omega
  have hAns : RunsIn ansProg B [x]
      (cc * (x.length + 1) ^ kc + 1 + (cnt x).length * (Cstep * (x.length + 1) ^ Kstep + 1) + 1)
      (ans (cnt x).length) :=
    RunsIn.loopCount ans
      (by rcases hrunc x with ⟨r, hr⟩; exact ⟨r, by rw [evalProg_oracleFree (O₂ := emptyOracle) hofc]; exact hr⟩)
      (RunsIn.const B [x] []) rfl hstep_run
  let earg := pairWord x (ans (cnt x).length)
  have hMain : RunsIn mainProg B [x]
      ((1 + (cc * (x.length + 1) ^ kc + 1 + (cnt x).length * (Cstep * (x.length + 1) ^ Kstep + 1) + 1) +
        binOpCost .pairW x (ans (cnt x).length) + 1) + ce * (earg.length + 1) ^ ke + 1) [A x] := by
    rw [hAB x]
    exact RunsIn.letE (RunsIn.binary .pairW (RunsIn.var B [x] 0) hAns)
      (by rcases hrune earg with ⟨r, hr⟩
          exact ⟨r, by rw [evalProg_closedAt1 hcle, evalProg_oracleFree (O₂ := emptyOracle) hofe]; exact hr⟩)
  refine hMain.mono ?_
  have hpK : ∀ j ≤ K, (x.length + 1) ^ j ≤ (x.length + 1) ^ K := fun j hj =>
    Nat.pow_le_pow_right (by omega) hj
  have hearg_len : earg.length ≤ Lpair * (x.length + 1) ^ Kpair := by
    have hx : x.length + 1 ≤ (x.length + 1) ^ Kpair := by
      simpa using Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left 1 klc)
    have hcl : (cnt x).length ≤ lc * (x.length + 1) ^ Kpair :=
      le_trans (hlc x) (Nat.mul_le_mul_left lc (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    have hpow : 1 ≤ (x.length + 1) ^ Kpair := Nat.one_le_pow _ _ (by omega)
    have heq : Lpair * (x.length + 1) ^ Kpair = 2 * (x.length + 1) ^ Kpair +
        lc * (x.length + 1) ^ Kpair + 2 * (x.length + 1) ^ Kpair := by dsimp only [Lpair]; ring
    simp only [earg, ans, pairWord_length, List.length_map, List.length_range]; omega
  have h1 := Nat.mul_le_mul_left cc (hpK kc (by omega))
  have h2 : (cnt x).length * (Cstep * (x.length + 1) ^ Kstep + 1) ≤ (lc * (Cstep + 1)) * (x.length + 1) ^ K := by
    have hst : Cstep * (x.length + 1) ^ Kstep + 1 ≤ (Cstep + 1) * (x.length + 1) ^ Kstep := by
      have : 1 ≤ (x.length + 1) ^ Kstep := Nat.one_le_pow _ _ (by omega)
      have : (Cstep + 1) * (x.length + 1) ^ Kstep =
          Cstep * (x.length + 1) ^ Kstep + (x.length + 1) ^ Kstep := by ring
      omega
    calc (cnt x).length * (Cstep * (x.length + 1) ^ Kstep + 1)
        ≤ (lc * (x.length + 1) ^ klc) * ((Cstep + 1) * (x.length + 1) ^ Kstep) := Nat.mul_le_mul (hlc x) hst
      _ = (lc * (Cstep + 1)) * (x.length + 1) ^ (klc + Kstep) := by rw [Nat.pow_add]; ring
      _ ≤ (lc * (Cstep + 1)) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ (hpK (klc + Kstep) (by omega))
  have h3 : earg.length ≤ Lpair * (x.length + 1) ^ K :=
    le_trans hearg_len (Nat.mul_le_mul_left Lpair (hpK Kpair (by omega)))
  have h4 : ce * (earg.length + 1) ^ ke ≤ (ce * (Lpair + 1) ^ ke) * (x.length + 1) ^ K :=
    le_trans (le_trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hearg_len 1) ke))
      (poly_comp_dom ce ke Lpair Kpair x.length))
      (Nat.mul_le_mul_left _ (hpK (Kpair * ke) (by omega)))
  have hpowK : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hCeq : (10 + cc + lc * (Cstep + 1) + Lpair + ce * (Lpair + 1) ^ ke) * (x.length + 1) ^ K =
      10 * (x.length + 1) ^ K + cc * (x.length + 1) ^ K + (lc * (Cstep + 1)) * (x.length + 1) ^ K +
      Lpair * (x.length + 1) ^ K + (ce * (Lpair + 1) ^ ke) * (x.length + 1) ^ K := by ring
  simp only [binOpCost, earg, pairWord_length] at *; omega

/-- Many-one (Karp–Levin) hardness for `NP`. -/
def IsNPManyOneHard (H : Lang) : Prop := ∀ L : Lang, InNP L → PolyManyOneRed L H

/-- Many-one (Karp–Levin) completeness for `NP`. -/
def IsNPManyOneComplete (H : Lang) : Prop := InNP H ∧ IsNPManyOneHard H

/-- Truth-table hardness for `NP`. -/
def IsNPTruthTableHard (H : Lang) : Prop := ∀ L : Lang, InNP L → PolyTTRed L H

/-- Truth-table completeness for `NP`. -/
def IsNPTruthTableComplete (H : Lang) : Prop := InNP H ∧ IsNPTruthTableHard H

/-- Turing (Cook) hardness for `NP`. -/
def IsNPCookHard (H : Lang) : Prop := ∀ L : Lang, InNP L → PolyTuringRed L H

/-- Turing (Cook) completeness for `NP`. -/
def IsNPCookComplete (H : Lang) : Prop := InNP H ∧ IsNPCookHard H

/-- Truth-table hardness implies Cook (Turing) hardness. -/
theorem IsNPTruthTableHard.toCook {H : Lang} (h : IsNPTruthTableHard H) : IsNPCookHard H :=
  fun L hL => PolyTTRed_implies_PolyTuringRed (h L hL)

/-- Truth-table completeness implies Cook (Turing) completeness. -/
theorem IsNPTruthTableComplete.toCook {H : Lang} (h : IsNPTruthTableComplete H) :
    IsNPCookComplete H := ⟨h.1, h.2.toCook⟩

/-- Many-one completeness implies truth-table completeness. -/
theorem IsNPManyOneComplete.toTT {H : Lang} (h : IsNPManyOneComplete H) :
    IsNPTruthTableComplete H := ⟨h.1, fun L hL => PolyManyOneRed_implies_PolyTTRed (h.2 L hL)⟩

/-- Verifier predicate for the canonical bounded universal `NP` language `npUnivLang`. -/
def npUnivCheck (u wit : Word) : Bool :=
  let code := fstWord u
  let rest := sndWord u
  let x := fstWord rest
  let pads := sndWord rest
  let witPad := fstWord pads
  let timePad := sndWord pads
  decide (wit.length ≤ witPad.length) && simAccepts code (pairWord x wit) timePad.length

/-- Canonical bounded universal `NP`-complete language: accepts `u` iff there exists a witness
`wit` of length at most `witPad.length` accepted by `decodeProg code` on `pairWord x wit` within
`timePad.length` steps. -/
def npUnivLang (u : Word) : Bool :=
  (wordsOfLenLE (fstWord (sndWord (sndWord u))).length).any fun wit => npUnivCheck u wit

/-- `npUnivCheck` is polynomial-time computable in `(u, wit)`. -/
theorem PolyFn.npUnivCheck :
    PolyFn (fun z => [LM96CookVsKarpSeparationCore.npUnivCheck (fstWord z) (sndWord z)]) := by
  have hu := PolyFn.fst PolyFn.id
  have hwit := PolyFn.snd PolyFn.id
  have hcode := PolyFn.fst hu
  have hrest := PolyFn.snd hu
  have hx := PolyFn.fst hrest
  have hpads := PolyFn.snd hrest
  have hwitPad := PolyFn.fst hpads
  have htimePad := PolyFn.snd hpads
  have hlen := PolyFn.lenLe hwit hwitPad
  have hsim := PolyFn.simProg hcode (PolyFn.pair hx hwit) htimePad
  have hacc := PolyFn.andB hsim (PolyFn.unary .tailW hsim)
  refine (PolyFn.andB hlen hacc).congr fun z => ?_
  simp only [LM96CookVsKarpSeparationCore.npUnivCheck, simAccepts, evalUnaryOp, isTrueHead_singleton]

/-- `npUnivLang` lies in `InNP`. -/
theorem npUnivLang_inNP : InNP npUnivLang := by
  refine ⟨fun z => [npUnivCheck (fstWord z) (sndWord z)], 1, 1, PolyFn.npUnivCheck, fun u => ?_⟩
  simp only [npUnivLang, List.any_eq_true, mem_wordsOfLenLE_iff, fstWord_pairWord, sndWord_pairWord,
    isTrueHead_singleton]
  have hwle : (fstWord (sndWord (sndWord u))).length ≤ u.length :=
    le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
  constructor
  · rintro ⟨wit, hwit, hok⟩
    exact ⟨wit, by simp; omega, hok⟩
  · rintro ⟨wit, _, hok⟩
    simp only [npUnivCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨wit, hok.1, by simp [npUnivCheck, hok.1, hok.2]⟩

/-- Bounded-budget witness-search step for `evalNPUnivBounded`. -/
def npUnivSearchStep (y : Word) : Word :=
  let u := fstWord (fstWord y)
  let j := bitsToNat (fstWord (sndWord y))
  let acc := sndWord (sndWord y)
  [isTrueHead acc || npUnivCheck u (lexWord j)]

/-- Bounded polynomial-time witness search evaluating `npUnivLang u` whenever
`2 ^ (u.length + 1) ≤ bud.length`. -/
def evalNPUnivBounded (u bud : Word) : Bool :=
  isTrueHead (iterLoop npUnivSearchStep (pairWord u bud) bud.length [false])

/-- `evalNPUnivBounded` is polynomial-time computable in `(u, bud)`. -/
theorem PolyFn.evalNPUnivBounded :
    PolyFn (fun p => [LM96CookVsKarpSeparationCore.evalNPUnivBounded (fstWord p) (sndWord p)]) := by
  have hu := PolyFn.fst (PolyFn.fst PolyFn.id)
  have hj := PolyFn.unary .lexWordW (PolyFn.fst (PolyFn.snd PolyFn.id))
  have hacc := PolyFn.snd (PolyFn.snd PolyFn.id)
  have hchk := PolyFn.npUnivCheck.comp (PolyFn.pair hu hj)
  have hstep : PolyFn npUnivSearchStep :=
    (PolyFn.orB hacc hchk).congr fun y => by simp [npUnivSearchStep, evalUnaryOp]
  have hloop := PolyFn.loopNat (PolyFn.snd PolyFn.id) (PolyFn.const [false]) hstep 1 0
    (fun _ _ _ _ => by simp [npUnivSearchStep])
  refine (PolyFn.ite hloop (PolyFn.const [true]) (PolyFn.const [false])).congr fun p => ?_
  have heq : ∀ k, iterLoop npUnivSearchStep p k [false] =
      iterLoop npUnivSearchStep (pairWord (fstWord p) (sndWord p)) k [false] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [iterLoop_succ, iterLoop_succ, ih]; simp [npUnivSearchStep]
  simp only [LM96CookVsKarpSeparationCore.evalNPUnivBounded, ← heq]
  cases isTrueHead (iterLoop npUnivSearchStep p (sndWord p).length [false]) <;> rfl

/-- Exactness of `evalNPUnivBounded` whenever `2 ^ (u.length + 1) ≤ bud.length`. -/
theorem evalNPUnivBounded_eq {u bud : Word} (h : 2 ^ (u.length + 1) ≤ bud.length) :
    evalNPUnivBounded u bud = npUnivLang u := by
  have hloop : ∀ k, isTrueHead (iterLoop npUnivSearchStep (pairWord u bud) k [false]) = true ↔
      ∃ j < k, npUnivCheck u (lexWord j) = true := by
    intro k; induction k with
    | zero => simp [isTrueHead]
    | succ k ih =>
        rw [iterLoop_succ]; simp only [npUnivSearchStep, fstWord_pairWord, sndWord_pairWord,
          bitsToNat_natToBits, isTrueHead_singleton, Bool.or_eq_true, ih]
        constructor
        · rintro (⟨j, hj, hok⟩ | hok)
          · exact ⟨j, by omega, hok⟩
          · exact ⟨k, by omega, hok⟩
        · rintro ⟨j, hj, hok⟩
          by_cases hjk : j < k
          · exact Or.inl ⟨j, hjk, hok⟩
          · have : j = k := by omega
            subst this; exact Or.inr hok
  apply Bool.eq_iff_iff.mpr
  rw [evalNPUnivBounded, hloop, npUnivLang, List.any_eq_true]
  have hwle : (fstWord (sndWord (sndWord u))).length ≤ u.length :=
    le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
  constructor
  · rintro ⟨j, _, hok⟩
    have hlen : (lexWord j).length ≤ (fstWord (sndWord (sndWord u))).length := by
      simp only [npUnivCheck, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    exact ⟨lexWord j, (mem_wordsOfLenLE_iff _ _).mpr hlen, hok⟩
  · rintro ⟨wit, hwit, hok⟩
    have hw1 : wit.length ≤ u.length := le_trans ((mem_wordsOfLenLE_iff _ _).mp hwit) hwle
    have hlt : lexIndex wit < bud.length := by
      have h1 := (lexIndex_bounds wit).2
      have h2 : 2 ^ (wit.length + 1) ≤ 2 ^ (u.length + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨lexIndex wit, hlt, by simpa [lexWord_lexIndex] using hok⟩

/-- `npUnivLang` lies in `InE`. -/
theorem npUnivLang_inE : InE npUnivLang :=
  InE_of_PolyFn_expPad PolyFn.evalNPUnivBounded 1 fun u => by
    simp only [fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton]
    exact (evalNPUnivBounded_eq (by simp)).symm

/-- `npUnivLang` is many-one (Karp–Levin) hard for `NP`. -/
theorem npUnivLang_manyOneHard : IsNPManyOneHard npUnivLang := by
  intro L ⟨V, cv, kv, ⟨pv, cp, kp, hof, hcl, hrun⟩, hLV⟩
  let Lw := 2 + cv + 2
  let Ct := cp * (Lw + 1) ^ kp
  let Kt := max 1 kv * kp
  let f (x : Word) : Word :=
    pairWord (natToBits (encodeProg pv))
      (pairWord x (pairWord (List.replicate (cv * (x.length + 1) ^ kv) true)
        (List.replicate (Ct * (x.length + 1) ^ Kt) true)))
  have hf : PolyFn f :=
    PolyFn.pair (PolyFn.const (natToBits (encodeProg pv)))
      (PolyFn.pair PolyFn.id (PolyFn.pair (PolyFn.polyPad cv kv) (PolyFn.polyPad Ct Kt)))
  refine ⟨f, hf, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hLV x, npUnivLang, List.any_eq_true]
  have htbd : ∀ wit : Word, wit.length ≤ cv * (x.length + 1) ^ kv →
      cp * ((pairWord x wit).length + 1) ^ kp ≤ Ct * (x.length + 1) ^ Kt := by
    intro wit hwit
    have hpw : (pairWord x wit).length ≤ Lw * (x.length + 1) ^ max 1 kv := by
      have hx : x.length + 1 ≤ (x.length + 1) ^ max 1 kv := by
        simpa using Nat.pow_le_pow_right (n := x.length + 1) (by omega) (le_max_left 1 kv)
      have hw : wit.length ≤ cv * (x.length + 1) ^ max 1 kv :=
        le_trans hwit (Nat.mul_le_mul_left cv (Nat.pow_le_pow_right (by omega) (le_max_right 1 kv)))
      have h1 : 1 ≤ (x.length + 1) ^ max 1 kv := Nat.one_le_pow _ _ (by omega)
      have heq : Lw * (x.length + 1) ^ max 1 kv = 2 * (x.length + 1) ^ max 1 kv +
          cv * (x.length + 1) ^ max 1 kv + 2 * (x.length + 1) ^ max 1 kv := by dsimp [Lw]; ring
      simp only [pairWord_length]; omega
    exact le_trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (Nat.add_le_add_right hpw 1) kp))
      (poly_comp_dom cp kp Lw (max 1 kv) x.length)
  constructor
  · rintro ⟨wit, hwit, hok⟩
    refine ⟨wit, (mem_wordsOfLenLE_iff _ _).mpr (by simpa [f] using hwit), ?_⟩
    simp only [npUnivCheck, f, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hwit, ?_⟩
    rw [simAccepts_encodeProg_iff]
    rcases RunsIn.mono (htbd wit hwit) (hrun (pairWord x wit)) with ⟨r, hr⟩
    exact ⟨V (pairWord x wit), r, hr, hok⟩
  · rintro ⟨wit, hwit, hok⟩
    simp only [npUnivCheck, f, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
      Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [simAccepts_encodeProg_iff] at hok
    rcases hok.2 with ⟨v, r, hr, hv⟩
    rcases hrun (pairWord x wit) with ⟨r', hr'⟩
    have hveq : v = V (pairWord x wit) := evalProg_det hr hr'
    exact ⟨wit, hok.1, hveq ▸ hv⟩

/-- `npUnivLang` is many-one (Karp–Levin) complete for `NP`. -/
theorem npUnivLang_manyOneComplete : IsNPManyOneComplete npUnivLang :=
  ⟨npUnivLang_inNP, npUnivLang_manyOneHard⟩

/-! ## Section 2: Lutz–Mayordomo Probe-Disjunction Construction `lmSet X S` -/

/-- Injective, strictly length-expanding probe string `probeStr x i := pairWord x (unary i)`. -/
def probeStr (x : Word) (i : Nat) : Word := pairWord x (unary i)

/-- Exact bit length of `probeStr x i`. -/
@[simp] theorem probeStr_length (x : Word) (i : Nat) :
    (probeStr x i).length = 2 * x.length + i + 2 := by
  simp [probeStr]; omega

/-- Injectivity of `probeStr` in both arguments `(x, i)`. -/
theorem probeStr_inj {x₁ x₂ : Word} {i₁ i₂ : Nat} (h : probeStr x₁ i₁ = probeStr x₂ i₂) :
    x₁ = x₂ ∧ i₁ = i₂ := by
  rcases pairWord_inj h with ⟨rfl, hu⟩
  have := congrArg parseUnary hu
  simp at this
  exact ⟨rfl, this⟩

/-- Every probe string `probeStr x i` strictly follows `x` in lexicographic order. -/
theorem lexIndex_lt_probeStr (x : Word) (i : Nat) : lexIndex x < lexIndex (probeStr x i) :=
  lexIndex_lt_of_length_lt (by simp; omega)

/-- Decidable check testing whether a word `p` has the canonical probe form `probeStr u i` with
`i < 2 * u.length + 2`. -/
def isValidProbe (p : Word) : Bool :=
  match unpairWord p with
  | none => false
  | some (u, tail) =>
      match parseUnary tail with
      | some (i, []) => decide (i < 2 * u.length + 2)
      | _ => false

/-- Characterization of `isValidProbe p = true`. -/
theorem isValidProbe_iff (p : Word) :
    isValidProbe p = true ↔ ∃ u i, p = probeStr u i ∧ i < 2 * u.length + 2 := by
  unfold isValidProbe
  cases hu : unpairWord p with
  | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u i hp; rw [hp, probeStr, unpairWord_pairWord] at hu; simp at hu
  | some pr =>
      rcases pr with ⟨u, tail⟩
      dsimp only
      cases hp : parseUnary tail with
      | none =>
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro u' i hpeq
          rw [hpeq, probeStr, unpairWord_pairWord] at hu
          rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
          simp at hp
      | some q =>
          rcases q with ⟨i, rest⟩
          cases rest with
          | nil =>
              simp only [decide_eq_true_eq]
              constructor
              · intro hlt
                exact ⟨u, i, by rw [unpairWord_sound hu, parseUnary_sound hp]; simp [probeStr], hlt⟩
              · rintro ⟨u', i', hpeq, hlt⟩
                rw [hpeq, probeStr, unpairWord_pairWord] at hu
                rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
                simp at hp; rcases hp with rfl; exact hlt
          | cons b bs =>
              simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
              intro u' i' hpeq
              rw [hpeq, probeStr, unpairWord_pairWord] at hu
              rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
              simp at hp

/-- `isValidProbe` holds on every canonical `probeStr u i` with `i < 2 * u.length + 2`. -/
theorem isValidProbe_probeStr {u : Word} {i : Nat} (hi : i < 2 * u.length + 2) :
    isValidProbe (probeStr u i) = true :=
  (isValidProbe_iff _).mpr ⟨u, i, rfl, hi⟩

/-- `isValidProbe` is polynomial-time computable. -/
theorem PolyFn.isValidProbe :
    PolyFn (fun p => [LM96CookVsKarpSeparationCore.isValidProbe p]) := by
  have hu := PolyFn.fst PolyFn.id
  have ht := PolyFn.snd PolyFn.id
  have hpair := PolyFn.eqW (PolyFn.pair hu ht) PolyFn.id
  have hne := PolyFn.notB (PolyFn.unary .isNil ht)
  have hlast := PolyFn.eqW (PolyFn.unary .lastBit ht) (PolyFn.const [false])
  have hall := PolyFn.unary .isAllTrue (PolyFn.unary .dropLast ht)
  have h2u := PolyFn.binary .addNat (PolyFn.binary .addNat (PolyFn.lenBits hu) (PolyFn.lenBits hu))
    (PolyFn.const (natToBits 2))
  have hlt := PolyFn.binary .ltNat (PolyFn.lenBits (PolyFn.unary .dropLast ht)) h2u
  refine (PolyFn.andB hpair (PolyFn.andB hne (PolyFn.andB hlast (PolyFn.andB hall hlt)))).congr
    fun p => ?_
  have hunary_iff : ∀ tail : Word,
      (!tail.isEmpty && (match tail.getLast? with | none => [] | some b => [b]) == [false] &&
        tail.dropLast.all id) = true ↔ tail = unary tail.dropLast.length := by
    intro tail
    constructor
    · intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
        beq_iff_eq] at h
      rcases h with ⟨⟨hneT, hlastT⟩, hallT⟩
      have hneL : tail ≠ [] := by intro heq; subst heq; simp at hneT
      have hlastEq : tail.getLast? = some false := by
        cases hlg : tail.getLast? with
        | none => simp [hlg] at hlastT
        | some b => simp [hlg] at hlastT; subst hlastT; rfl
      have hdl : tail.dropLast = List.replicate tail.dropLast.length true :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by simpa using (List.all_eq_true.mp hallT) b hb⟩
      have hsp := List.dropLast_append_getLast hneL
      have hgl : tail.getLast hneL = false := by
        rw [List.getLast?_eq_some_getLast hneL] at hlastEq; exact Option.some.inj hlastEq
      calc tail = tail.dropLast ++ [tail.getLast hneL] := hsp.symm
        _ = unary tail.dropLast.length := by rw [hgl, hdl]; simp [unary]
    · intro h
      rw [h]; simp [unary]
  simp only [evalBinOp, evalUnaryOp, isTrueHead_singleton, bitsToNat_natToBits]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [isValidProbe_iff]
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨hp, hneT, hlastT, hallT, hltT⟩
    have htail : sndWord p = unary (sndWord p).dropLast.length :=
      (hunary_iff (sndWord p)).mp (by
        simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hneT, hlastT⟩, hallT⟩)
    refine ⟨fstWord p, (sndWord p).dropLast.length, ?_, by omega⟩
    calc p = pairWord (fstWord p) (sndWord p) := hp.symm
      _ = probeStr (fstWord p) (sndWord p).dropLast.length := by rw [htail]; simp [probeStr, unary]
  · rintro ⟨u, i, rfl, hlt'⟩
    simp [probeStr, unary]; omega

/-- Lutz–Mayordomo probe-disjunction language `lmSet X S`:
- `false :: z` encodes `X z`,
- `true :: probeStr x i` (for `i < 2 * |x| + 2`) encodes `X (probeStr x i) || S x`,
- all other words are rejected (`false`). -/
def lmSet (X S : Lang) : Lang
  | [] => false
  | false :: z => X z
  | true :: p => if isValidProbe p then X p || S (fstWord p) else false

/-- `lmSet X S` on `false`-tagged words equals `X`. -/
@[simp] theorem lmSet_false (X S : Lang) (z : Word) : lmSet X S (false :: z) = X z := rfl

/-- `lmSet X S` on valid `true`-tagged probe strings equals `X (probeStr x i) || S x`. -/
theorem lmSet_true_probe (X S : Lang) (x : Word) {i : Nat} (hi : i < 2 * x.length + 2) :
    lmSet X S (true :: probeStr x i) = (X (probeStr x i) || S x) := by
  simp only [lmSet, isValidProbe_probeStr hi, ↓reduceIte]; simp [probeStr]

/-- `lmSet X S` lies in `InNP` whenever both `X` and `S` lie in `InNP`. -/
theorem lmSet_inNP {X S : Lang} (hX : InNP X) (hS : InNP S) : InNP (lmSet X S) := by
  rcases hX with ⟨VX, cX, kX, hVX, hXspec⟩
  rcases hS with ⟨VS, cS, kS, hVS, hSspec⟩
  let C := cX + cS + 1
  let K := max kX kS
  let checkX (p wit : Word) : Bool :=
    decide (wit.length ≤ cX * (p.length + 1) ^ kX) && isTrueHead (VX (pairWord p wit))
  let checkS (p wit : Word) : Bool :=
    decide (wit.length ≤ cS * ((fstWord p).length + 1) ^ kS) &&
      isTrueHead (VS (pairWord (fstWord p) wit))
  let V (z : Word) : Word :=
    let w := fstWord z; let wit := sndWord z
    if w.isEmpty then [false]
    else if !isTrueHead w then [checkX w.tail wit]
    else if isValidProbe w.tail then
      if wit.isEmpty then [false]
      else if !isTrueHead wit then [checkX w.tail wit.tail]
      else [checkS w.tail wit.tail]
    else [false]
  have hVP : PolyFn V := by
    have hw := PolyFn.fst PolyFn.id
    have hwit := PolyFn.snd PolyFn.id
    have hwt := PolyFn.unary .tailW hw
    have hwitt := PolyFn.unary .tailW hwit
    have hchkX1 : PolyFn (fun z => [checkX (fstWord z).tail (sndWord z)]) :=
      (PolyFn.andB (PolyFn.lenLe hwit ((PolyFn.polyPad cX kX).comp hwt))
        (hVX.comp (PolyFn.pair hwt hwit))).congr fun z => by
          simp [checkX, evalUnaryOp, isTrueHead_singleton, List.length_replicate]
    have hchkX2 : PolyFn (fun z => [checkX (fstWord z).tail (sndWord z).tail]) :=
      (PolyFn.andB (PolyFn.lenLe hwitt ((PolyFn.polyPad cX kX).comp hwt))
        (hVX.comp (PolyFn.pair hwt hwitt))).congr fun z => by
          simp [checkX, evalUnaryOp, isTrueHead_singleton, List.length_replicate]
    have hchkS2 : PolyFn (fun z => [checkS (fstWord z).tail (sndWord z).tail]) :=
      (PolyFn.andB (PolyFn.lenLe hwitt ((PolyFn.polyPad cS kS).comp (PolyFn.fst hwt)))
        (hVS.comp (PolyFn.pair (PolyFn.fst hwt) hwitt))).congr fun z => by
          simp [checkS, evalUnaryOp, isTrueHead_singleton, List.length_replicate]
    refine (PolyFn.ite (PolyFn.unary .isNil hw) (PolyFn.const [false])
      (PolyFn.ite (PolyFn.notB hw) hchkX1
        (PolyFn.ite (PolyFn.isValidProbe.comp hwt)
          (PolyFn.ite (PolyFn.unary .isNil hwit) (PolyFn.const [false])
            (PolyFn.ite (PolyFn.notB hwit) hchkX2 hchkS2))
          (PolyFn.const [false])))).congr fun z => ?_
    simp only [V, evalUnaryOp, isTrueHead_singleton]
  refine ⟨V, C, K, hVP, fun w => ?_⟩
  have hpow : ∀ (a b : Nat), a ≤ w.length → b ≤ K → (a + 1) ^ b ≤ (w.length + 1) ^ K := fun a b ha hb =>
    le_trans (Nat.pow_le_pow_left (by omega) b) (Nat.pow_le_pow_right (by omega) hb)
  have h1K : 1 ≤ (w.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hCeq : C * (w.length + 1) ^ K = cX * (w.length + 1) ^ K + cS * (w.length + 1) ^ K +
      (w.length + 1) ^ K := by dsimp [C]; ring
  cases w with
  | nil => simp [lmSet, V, isTrueHead]
  | cons tag rest =>
      cases tag with
      | false =>
          simp only [lmSet, hXspec rest]
          constructor
          · rintro ⟨wit, hwit, hok⟩
            have hle : wit.length ≤ C * (rest.length + 1 + 1) ^ K := by
              have := Nat.mul_le_mul_left cX (hpow rest.length kX (by simp) (le_max_left _ _))
              simp only [List.length_cons] at this hCeq h1K; omega
            refine ⟨wit, by simpa using hle, ?_⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, checkX, hwit, decide_true, hok,
              Bool.and_self]
            rfl
          · rintro ⟨wit, _, hok⟩
            have htag : isTrueHead (false :: rest) = false := rfl
            simp only [V, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, htag,
              Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.tail_cons, isTrueHead_singleton,
              checkX, Bool.and_eq_true, decide_eq_true_eq] at hok
            exact ⟨wit, hok.1, hok.2⟩
      | true =>
          simp only [lmSet]
          by_cases hp : isValidProbe rest = true
          · simp only [hp, ↓reduceIte, Bool.or_eq_true, hXspec rest, hSspec (fstWord rest)]
            have htag : isTrueHead (true :: rest) = true := rfl
            constructor
            · rintro (⟨wit, hwit, hok⟩ | ⟨wit, hwit, hok⟩)
              · have hle : (false :: wit).length ≤ C * ((true :: rest).length + 1) ^ K := by
                  have := Nat.mul_le_mul_left cX (hpow rest.length kX (by simp) (le_max_left _ _))
                  simp only [List.length_cons] at this hCeq h1K ⊢; omega
                refine ⟨false :: wit, hle, ?_⟩
                have hwt : isTrueHead (false :: wit) = false := rfl
                simp only [V, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, htag, hwt,
                  Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, List.tail_cons, hp,
                  isTrueHead_singleton, checkX, hwit, decide_true, hok, Bool.and_self]
              · have hle : (true :: wit).length ≤ C * ((true :: rest).length + 1) ^ K := by
                  have hf : (fstWord rest).length ≤ (true :: rest).length :=
                    le_trans (fstWord_length_le rest) (by simp)
                  have := Nat.mul_le_mul_left cS (hpow (fstWord rest).length kS hf (le_max_right _ _))
                  simp only [List.length_cons] at this hCeq h1K ⊢; omega
                refine ⟨true :: wit, hle, ?_⟩
                have hwt : isTrueHead (true :: wit) = true := rfl
                simp only [V, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, htag, hwt,
                  Bool.false_eq_true, Bool.not_true, ↓reduceIte, List.tail_cons, hp,
                  isTrueHead_singleton, checkS, hwit, decide_true, hok, Bool.and_self]
            · rintro ⟨wit, _, hok⟩
              cases wit with
              | nil => simp [V, hp, isTrueHead] at hok
              | cons b wt =>
                  cases b with
                  | false =>
                      have hwt : isTrueHead (false :: wt) = false := rfl
                      simp only [V, hp, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                        htag, hwt, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte,
                        List.tail_cons, isTrueHead_singleton, checkX, Bool.and_eq_true,
                        decide_eq_true_eq] at hok
                      exact Or.inl ⟨wt, hok.1, hok.2⟩
                  | true =>
                      have hwt : isTrueHead (true :: wt) = true := rfl
                      simp only [V, hp, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                        htag, hwt, Bool.false_eq_true, Bool.not_true, ↓reduceIte, List.tail_cons,
                        isTrueHead_singleton, checkS, Bool.and_eq_true, decide_eq_true_eq] at hok
                      exact Or.inr ⟨wt, hok.1, hok.2⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte, false_iff, not_exists, not_and]
            intro wit _; simp [V, hp, isTrueHead]

/-- Truth-table reduction from `S` to `lmSet X S` whenever every sufficiently long word `x` has at
least one probe string `probeStr x i` (`i < 2 * |x| + 2`) outside `X`. -/
theorem lmSet_tt_hard_of_non_all_in {X S : Lang}
    (hAvoid : ∃ N₀ : Nat, ∀ x : Word, N₀ ≤ x.length →
      ∃ i < 2 * x.length + 2, X (probeStr x i) = false) :
    PolyTTRed S (lmSet X S) := by
  rcases hAvoid with ⟨N₀, hN₀⟩
  let cnt (x : Word) : Word := List.replicate (4 * x.length + 4) true
  let qfn (z : Word) : Word :=
    let x := fstWord z; let j := bitsToNat (sndWord z); let half := 2 * x.length + 2
    if j < half then false :: probeStr x (min j half)
    else true :: probeStr x (min (j - half) half)
  let tbl : List (Word × Bool) := (wordsOfLenLE N₀).map fun w => (w, S w)
  let smallLookup (x : Word) : Bool :=
    match tbl.find? (fun p => p.1 == x) with | some p => p.2 | none => false
  let scanStep (y : Word) : Word :=
    let x := fstWord (fstWord y); let ans := sndWord (fstWord y)
    let i := bitsToNat (fstWord (sndWord y)); let acc := sndWord (sndWord y)
    let found := isTrueHead acc
    let probeBit := isTrueHead (evalBinOp .nthBit ans (natToBits i))
    let disBit := isTrueHead (evalBinOp .nthBit ans (natToBits (i + (2 * x.length + 2))))
    if found then acc else if !probeBit then [true, disBit] else [false, false]
  let ev (z : Word) : Word :=
    let x := fstWord z
    if x.length < N₀ then [smallLookup x]
    else [(iterLoop scanStep z (2 * x.length + 2) [false, false]).tail.headD false]
  have hcnt : PolyFn cnt :=
    (PolyFn.polyPad 4 1).congr fun x => by simp [cnt]; ring
  have hhalfPad : PolyFn (fun x => List.replicate (2 * x.length + 2) true) :=
    (PolyFn.polyPad 2 1).congr fun x => by simp; ring
  have hqfn : PolyFn qfn := by
    have hx := PolyFn.fst PolyFn.id
    have hj := PolyFn.snd PolyFn.id
    have hpad := hhalfPad.comp hx
    have hhalf := PolyFn.lenBits hpad
    have hcond := PolyFn.binary .ltNat hj hhalf
    have hprobe (jP : Word → Word) (hjP : PolyFn jP) :
        PolyFn (fun z => probeStr (fstWord z) (min (bitsToNat (jP z)) (2 * (fstWord z).length + 2))) :=
      (PolyFn.pair hx (PolyFn.append (PolyFn.binary .takeBits hpad hjP) (PolyFn.const [false]))).congr
        fun z => by simp [probeStr, unary, evalBinOp, List.take_replicate]
    have hsub : PolyFn (fun z => evalBinOp .subNat (sndWord z) (natToBits (2 * (fstWord z).length + 2))) :=
      (PolyFn.binary .subNat hj hhalf).congr fun z => by simp [List.length_replicate]
    refine (PolyFn.ite hcond (PolyFn.cons false (hprobe sndWord hj))
      (PolyFn.cons true (hprobe (fun z => evalBinOp .subNat (sndWord z)
        (natToBits (2 * (fstWord z).length + 2))) hsub))).congr fun z => ?_
    simp only [qfn, evalBinOp, bitsToNat_natToBits, List.length_replicate, isTrueHead_singleton]
    by_cases hlt : bitsToNat (sndWord z) < 2 * (fstWord z).length + 2 <;> simp [hlt]
  have hstepP : PolyFn scanStep := by
    have hx := PolyFn.fst (PolyFn.fst PolyFn.id)
    have hans := PolyFn.snd (PolyFn.fst PolyFn.id)
    have hi := PolyFn.fst (PolyFn.snd PolyFn.id)
    have hacc := PolyFn.snd (PolyFn.snd PolyFn.id)
    have hhalf := PolyFn.lenBits (hhalfPad.comp hx)
    have hprobe := PolyFn.binary .nthBit hans hi
    have hdis := PolyFn.binary .nthBit hans (PolyFn.binary .addNat hi hhalf)
    have hdisB := PolyFn.ite hdis (PolyFn.const [true]) (PolyFn.const [false])
    refine (PolyFn.ite hacc hacc
      (PolyFn.ite (PolyFn.notB hprobe) (PolyFn.cons true hdisB) (PolyFn.const [false, false]))).congr
      fun y => ?_
    simp only [scanStep, evalBinOp, bitsToNat_natToBits, List.length_replicate, isTrueHead_singleton]
    cases isTrueHead (sndWord (sndWord y)) with
    | true => rfl
    | false =>
      cases isTrueHead (match (sndWord (fstWord y))[bitsToNat (fstWord (sndWord y))]? with
          | none => [] | some b => [b]) with
      | true => rfl
      | false =>
          cases isTrueHead (match (sndWord (fstWord y))[bitsToNat (fstWord (sndWord y)) +
              (2 * (fstWord (fstWord y)).length + 2)]? with | none => [] | some b => [b]) <;> rfl
  have hloopP : PolyFn (fun z => iterLoop scanStep z (2 * (fstWord z).length + 2) [false, false]) := by
    refine (PolyFn.loopNat (hhalfPad.comp (PolyFn.fst PolyFn.id)) (PolyFn.const [false, false])
      hstepP 2 0 fun z i acc _ => ?_).congr fun z => by simp
    simp only [scanStep, fstWord_pairWord, sndWord_pairWord, Nat.pow_zero, Nat.mul_one]
    split_ifs <;> simp
  have hev : PolyFn ev := by
    have hx := PolyFn.fst PolyFn.id
    have hsmall := (PolyFn.finiteTable tbl).comp hx
    have hlt := PolyFn.binary .ltNat (PolyFn.lenBits hx) (PolyFn.const (natToBits N₀))
    have hres := PolyFn.ite (PolyFn.unary .tailW hloopP) (PolyFn.const [true]) (PolyFn.const [false])
    refine (PolyFn.ite hlt hsmall hres).congr fun z => ?_
    simp only [ev, smallLookup, evalBinOp, evalUnaryOp, bitsToNat_natToBits, isTrueHead_singleton]
    by_cases h : (fstWord z).length < N₀
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hhead : ∀ w : Word, (if isTrueHead w = true then [true] else [false]) = [w.headD false] :=
        fun w => by cases w with | nil => rfl | cons b _ => cases b <;> rfl
      exact hhead _
  refine ⟨cnt, qfn, ev, hcnt, hqfn, hev, fun x => ?_⟩
  let ans := (List.range (cnt x).length).map fun j => lmSet X S (qfn (pairWord x (natToBits j)))
  have hSmall : ∀ w, w.length ≤ N₀ → smallLookup w = S w := by
    intro w hw
    have hmem : (w, S w) ∈ tbl := List.mem_map.mpr ⟨w, (mem_wordsOfLenLE_iff N₀ w).mpr hw, rfl⟩
    cases hf : tbl.find? (fun p => p.1 == w) with
    | none =>
        have := List.find?_eq_none.mp hf (w, S w) hmem; simp at this
    | some p =>
        have hpm := List.mem_of_find?_eq_some hf
        have hpeq' : (p.1 == w) = true := List.find?_some (p := fun q : Word × Bool => q.1 == w) hf
        have hpeq : p.1 = w := beq_iff_eq.mp hpeq'
        rcases List.mem_map.mp hpm with ⟨u, _, rfl⟩
        dsimp only at hpeq; subst hpeq; simp [smallLookup, hf]
  simp only [ev, fstWord_pairWord]
  by_cases hlt : x.length < N₀
  · simp [hlt, hSmall x (by omega), isTrueHead_singleton]
  · simp only [hlt, ↓reduceIte, isTrueHead_singleton]
    have hansL : ∀ i < 2 * x.length + 2, ans[i]? = some (X (probeStr x i)) := by
      intro i hi
      have hi' : i < (cnt x).length := by simp [cnt]; omega
      simp only [ans, List.getElem?_map, List.getElem?_range hi', Option.map_some]
      simp [qfn, hi, Nat.min_eq_left (Nat.le_of_lt hi)]
    have hansR : ∀ i < 2 * x.length + 2,
        ans[i + (2 * x.length + 2)]? = some (X (probeStr x i) || S x) := by
      intro i hi
      have hi' : i + (2 * x.length + 2) < (cnt x).length := by simp [cnt]; omega
      simp only [ans, List.getElem?_map, List.getElem?_range hi', Option.map_some]
      have hnot : ¬ i + (2 * x.length + 2) < 2 * x.length + 2 := by omega
      have hsub : i + (2 * x.length + 2) - (2 * x.length + 2) = i := by omega
      simp only [qfn, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits, hnot, ↓reduceIte,
        hsub, Nat.min_eq_left (Nat.le_of_lt hi), lmSet_true_probe X S x hi]
    have hinv : ∀ k ≤ 2 * x.length + 2,
        (isTrueHead (iterLoop scanStep (pairWord x ans) k [false, false]) = true →
          iterLoop scanStep (pairWord x ans) k [false, false] = [true, S x]) ∧
        ((∃ i < k, X (probeStr x i) = false) →
          iterLoop scanStep (pairWord x ans) k [false, false] = [true, S x]) := by
      intro k hk; induction k with
      | zero => exact ⟨by simp [isTrueHead], fun ⟨_, hi, _⟩ => by omega⟩
      | succ k ih =>
          rcases ih (by omega) with ⟨hS1, hS2⟩
          rw [iterLoop_succ]
          generalize iterLoop scanStep (pairWord x ans) k [false, false] = acc at hS1 hS2 ⊢
          simp only [scanStep, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits, evalBinOp,
            hansL k (by omega), hansR k (by omega), isTrueHead_singleton]
          cases hf : isTrueHead acc with
          | true => simp [hS1 hf]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hx : X (probeStr x k) = false
              · simp [hx]
              · have hxt : X (probeStr x k) = true := by cases h : X (probeStr x k) <;> simp_all
                simp only [hxt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                refine ⟨by simp [isTrueHead], fun ⟨i, hik, hxi⟩ => ?_⟩
                by_cases hik' : i < k
                · have := hS2 ⟨i, hik', hxi⟩; rw [this] at hf; simp [isTrueHead] at hf
                · have : i = k := by omega
                  subst this; rw [hxt] at hxi; exact absurd hxi (by decide)
    rcases hN₀ x (by omega) with ⟨i, hi, hxi⟩
    have hacc := (hinv (2 * x.length + 2) (le_refl _)).2 ⟨i, hi, hxi⟩
    change S x = ((iterLoop scanStep (pairWord x ans) (2 * x.length + 2) [false, false]).tail.headD false)
    rw [hacc]; rfl

/-- Single-block betting strategy for `probe_all_in_has_p_measure_zero`: doubles on every valid
probe string `probeStr (lexWord n) i` (`i < 2 * |(lexWord n)| + 2`) and abstains elsewhere. -/
def probeBlockStrategy (n : Nat) : Strategy where
  mult := fun σ b =>
    let w := lexWord σ.length
    if isValidProbe w && (fstWord w == lexWord n) then
      if b then ⟨2, 0⟩ else ⟨0, 0⟩
    else ⟨1, 0⟩
  fair := fun σ => by
    dsimp only
    by_cases h : (isValidProbe (lexWord σ.length) && (fstWord (lexWord σ.length) == lexWord n)) = true
    · simp [h, RatCode.val]
    · simp [h, RatCode.val]; norm_num
  num_le := fun σ b => by dsimp only; split_ifs <;> decide
  den_le := fun σ b => by dsimp only; split_ifs <;> decide

private theorem probeBlockStrategy_poly :
    PolyFn (fun y => encodeRatCode
      ((probeBlockStrategy (bitsToNat (fstWord y))).mult (fstWord (sndWord y))
        (isTrueHead (sndWord (sndWord y))))) := by
  have hx := PolyFn.unary .lexWordW (PolyFn.fst PolyFn.id)
  have hw := PolyFn.unary .lexWordW (PolyFn.lenBits (PolyFn.fst (PolyFn.snd PolyFn.id)))
  have hcond := PolyFn.andB (PolyFn.isValidProbe.comp hw) (PolyFn.eqW (PolyFn.fst hw) hx)
  refine (PolyFn.ite hcond
    (PolyFn.ite (PolyFn.snd (PolyFn.snd PolyFn.id))
      (PolyFn.const (encodeRatCode ⟨2, 0⟩)) (PolyFn.const (encodeRatCode ⟨0, 0⟩)))
    (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr fun y => ?_
  simp only [probeBlockStrategy, evalUnaryOp, bitsToNat_natToBits, isTrueHead_singleton]
  by_cases hc : (isValidProbe (lexWord (fstWord (sndWord y)).length) &&
      (fstWord (lexWord (fstWord (sndWord y)).length) == lexWord (bitsToNat (fstWord y)))) = true
  · simp only [hc, ↓reduceIte]
    cases isTrueHead (sndWord (sndWord y)) <;> simp
  · simp [hc]

private theorem telescope_inv_sum (m : Nat) :
    ((List.range m).map fun k => (1 : ℚ) / (((k + 1 : Nat) : ℚ) * ((k + 2 : Nat) : ℚ))).sum =
      1 - 1 / ((m + 1 : Nat) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton]
      have h1 : ((m + 1 : Nat) : ℚ) ≠ 0 := by positivity
      have h2 : ((m + 2 : Nat) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp; ring

/-- The set of languages `X` that contain all `2 * |x| + 2` probe strings `probeStr x i` for
infinitely many words `x` has Lutz `p`-measure zero. -/
theorem probe_all_in_has_p_measure_zero :
    HasPMeasureZero (fun X => ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧
      ∀ i < 2 * x.length + 2, X (probeStr x i) = true) := by
  let e (n : Nat) (σ : Word) : RatCode :=
    divPow2RatCode (strategyRatCode (probeBlockStrategy n) σ) (2 * (lexWord n).length + 2)
  have hm : ∀ n, IsMartingale (fun σ => (e n σ).val) := by
    intro n
    refine ⟨fun σ => (e n σ).val_nonneg, fun σ => ?_⟩
    simp only [e, divPow2RatCode_val, ← add_div]
    have h2 := (isMartingale_martingaleOfStrategy (probeBlockStrategy n)).2 σ
    dsimp only [martingaleOfStrategy] at h2
    rw [h2]; ring
  have hwait : ∀ n σ, σ.length ≤ n → (e n σ).val = (e n []).val := by
    intro n σ hle
    have hstrat : ∀ w : Word, w.length ≤ n → martingaleOfStrategy (probeBlockStrategy n) w = 1 := by
      intro w; induction w using List.reverseRecOn with
      | nil => intro _; simp
      | append_singleton u b ih =>
          intro hlen
          have hu : u.length < n := by simp at hlen; omega
          rw [martingaleOfStrategy_append, ih (by omega), one_mul]
          have hfalse : (isValidProbe (lexWord u.length) &&
              (fstWord (lexWord u.length) == lexWord n)) = false := by
            by_contra hne
            have ht : isValidProbe (lexWord u.length) = true ∧ fstWord (lexWord u.length) = lexWord n := by
              have := Bool.eq_true_of_not_eq_false hne
              simpa [Bool.and_eq_true, beq_iff_eq] using this
            rcases (isValidProbe_iff _).mp ht.1 with ⟨u', i, heq, _⟩
            have hfu : u' = lexWord n := by simpa [heq, probeStr] using ht.2
            subst hfu
            have hlt := lexIndex_lt_probeStr (lexWord n) i
            rw [← heq, lexIndex_lexWord, lexIndex_lexWord] at hlt; omega
          simp only [probeBlockStrategy, hfalse, Bool.false_eq_true, ↓reduceIte, RatCode.val]; norm_num
    have h1 := hstrat σ hle
    simp only [e, divPow2RatCode_val]
    change martingaleOfStrategy (probeBlockStrategy n) σ / _ =
      martingaleOfStrategy (probeBlockStrategy n) [] / _
    rw [h1, martingaleOfStrategy_nil]
  have hsum : ∀ m, ((List.range m).map fun k => (e k []).val).sum ≤ 1 := by
    intro m
    have hle : ((List.range m).map fun k => (e k []).val).sum ≤
        ((List.range m).map fun k => (1 : ℚ) / (((k + 1 : Nat) : ℚ) * ((k + 2 : Nat) : ℚ))).sum := by
      have hterm : ∀ k : Nat, (e k []).val ≤ (1 : ℚ) / (((k + 1 : Nat) : ℚ) * ((k + 2 : Nat) : ℚ)) := by
        intro k
        have hlt := lt_two_pow_lexWord_length_succ k
        have hprod : (k + 1) * (k + 2) ≤ 2 ^ (2 * (lexWord k).length + 2) := by
          calc (k + 1) * (k + 2) ≤ 2 ^ ((lexWord k).length + 1) * 2 ^ ((lexWord k).length + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
            _ = 2 ^ (2 * (lexWord k).length + 2) := by rw [← Nat.pow_add]; congr 1; ring
        have h1 : (e k []).val = 1 / ((2 ^ (2 * (lexWord k).length + 2) : Nat) : ℚ) := by
          simp only [e, divPow2RatCode_val]; simp [strategyRatCode, RatCode.val]
        rw [h1]
        have hp1 : (0 : ℚ) < ((k + 1 : Nat) : ℚ) * ((k + 2 : Nat) : ℚ) := by positivity
        have hp2 : (0 : ℚ) < ((2 ^ (2 * (lexWord k).length + 2) : Nat) : ℚ) := by positivity
        rw [div_le_div_iff₀ hp2 hp1, one_mul, one_mul]
        exact_mod_cast hprod
      clear hwait hm
      induction List.range m with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith [hterm a]
    rw [telescope_inv_sum m] at hle
    have hpos : (0 : ℚ) ≤ 1 / ((m + 1 : Nat) : ℚ) := by positivity
    linarith
  have hpoly : PolyFn (fun y => encodeRatCode (e (bitsToNat (fstWord y)) (sndWord y))) := by
    have hsf := PolyFn.strategyFamily probeBlockStrategy probeBlockStrategy_poly
    have hsh := (PolyFn.polyPad 2 1).comp (PolyFn.unary .lexWordW (PolyFn.fst PolyFn.id))
    refine (PolyFn.divPow2Rat hsf hsh).congr fun y => ?_
    simp only [e, evalUnaryOp, List.length_replicate]
    congr 2; ring
  refine hasPMeasureZero_subset (fun X hX M => ?_) (hasPMeasureZero_borelCantelli hm hwait hsum hpoly)
  rcases hX (M + 1) with ⟨x, hxlen, hall⟩
  let k := lexIndex x
  let m := lexIndex (probeStr x (2 * x.length + 1)) + 1
  have hkM : k ≥ M := by
    have h1 := (lexIndex_bounds x).1; have h2 : x.length < 2 ^ x.length := Nat.lt_two_pow_self; omega
  refine ⟨k, hkM, m, fun m' hm' => ?_⟩
  have hcap : ∀ t, martingaleOfStrategy (probeBlockStrategy k) (charPrefix X t) =
      ((2 ^ ((List.range t).countP fun j =>
        isValidProbe (lexWord j) && (fstWord (lexWord j) == x)) : Nat) : ℚ) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
        rw [charPrefix_succ, martingaleOfStrategy_append, ih, List.range_succ, List.countP_append,
          List.countP_singleton]
        simp only [probeBlockStrategy, charPrefix_length, k, lexWord_lexIndex]
        by_cases hhit : (isValidProbe (lexWord t) && (fstWord (lexWord t) == x)) = true
        · simp only [hhit, ↓reduceIte]
          have hpair : isValidProbe (lexWord t) = true ∧ fstWord (lexWord t) = x := by
            simpa [Bool.and_eq_true, beq_iff_eq] using hhit
          rcases (isValidProbe_iff _).mp hpair.1 with ⟨u, i, heq, hi⟩
          have hux : u = x := by simpa [heq, probeStr] using hpair.2
          subst hux
          have hXt : X (lexWord t) = true := by rw [heq]; exact hall i hi
          simp [hXt, RatCode.val, Nat.pow_add]
        · simp [hhit, RatCode.val]
  have hcnt : 2 * x.length + 2 ≤ (List.range m').countP fun j =>
      isValidProbe (lexWord j) && (fstWord (lexWord j) == x) := by
    let ps := (List.range (2 * x.length + 2)).map fun i => lexIndex (probeStr x i)
    have hnd : ps.Nodup := (List.nodup_range).map fun i₁ i₂ h => (probeStr_inj (lexIndex_injective h)).2
    have hsub : ∀ j ∈ ps, j ∈ (List.range m').filter fun j =>
        isValidProbe (lexWord j) && (fstWord (lexWord j) == x) := by
      intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      have hilt : i < 2 * x.length + 2 := List.mem_range.mp hi
      have hjm : lexIndex (probeStr x i) < m' := by
        by_cases heq : i = 2 * x.length + 1
        · subst heq; omega
        · have hlt := lexIndex_lt_of_length_lt (u := probeStr x i) (v := probeStr x (2 * x.length + 1))
            (by simp; omega)
          omega
      rw [List.mem_filter, List.mem_range]
      refine ⟨hjm, ?_⟩
      simp only [lexWord_lexIndex, isValidProbe_probeStr hilt, Bool.true_and, beq_iff_eq]
      simp [probeStr]
    rw [List.countP_eq_length_filter]
    have hle := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
    simpa [ps] using hle
  simp only [e, divPow2RatCode_val, k, lexWord_lexIndex]
  change (1 : ℚ) ≤ martingaleOfStrategy (probeBlockStrategy k) (charPrefix X m') /
    ((2 ^ (2 * x.length + 2) : Nat) : ℚ)
  rw [hcap m', one_le_div (by positivity)]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hcnt

/-! ## Section 3: Paired-AND Incompressibility and Separating Cook from Karp–Levin Completeness -/

/-- Paired-AND test language: `pairAndLang X x = true` iff both `x ++ [false]` and `x ++ [true]`
belong to `X`. -/
def pairAndLang (X : Lang) : Lang := fun x => X (x ++ [false]) && X (x ++ [true])

/-- `pairAndLang X` belongs to `InNP` whenever `X` belongs to `InNP`. -/
theorem pairAndLang_inNP {X : Lang} (hX : InNP X) : InNP (pairAndLang X) := by
  rcases hX with ⟨VX, cX, kX, hVX, hXspec⟩
  let C := 3 * cX * 2 ^ kX + 1
  let chk (tag : Bool) (x wit : Word) : Bool :=
    decide (wit.length ≤ cX * ((x ++ [tag]).length + 1) ^ kX) &&
      isTrueHead (VX (pairWord (x ++ [tag]) wit))
  let V (z : Word) : Word :=
    [chk false (fstWord z) (fstWord (sndWord z)) && chk true (fstWord z) (sndWord (sndWord z))]
  have hchkP (tag : Bool) (wP : Word → Word) (hwP : PolyFn wP) :
      PolyFn (fun z => [chk tag (fstWord z) (wP z)]) := by
    have hx := PolyFn.append (PolyFn.fst PolyFn.id) (PolyFn.const [tag])
    have hlen := PolyFn.lenLe hwP ((PolyFn.polyPad cX kX).comp hx)
    refine (PolyFn.andB hlen (hVX.comp (PolyFn.pair hx hwP))).congr fun z => ?_
    simp [chk, isTrueHead_singleton, List.length_replicate]
  have hVP : PolyFn V :=
    (PolyFn.andB (hchkP false (fun z => fstWord (sndWord z)) (PolyFn.fst (PolyFn.snd PolyFn.id)))
      (hchkP true (fun z => sndWord (sndWord z)) (PolyFn.snd (PolyFn.snd PolyFn.id)))).congr
      fun z => by simp [V, isTrueHead_singleton]
  refine ⟨V, C, kX, hVP, fun x => ?_⟩
  simp only [pairAndLang, Bool.and_eq_true, hXspec]
  constructor
  · rintro ⟨⟨w₀, hw₀, hok₀⟩, ⟨w₁, hw₁, hok₁⟩⟩
    have hpow : (x.length + 1 + 1) ^ kX ≤ 2 ^ kX * (x.length + 1) ^ kX := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) kX
    have h1 : 1 ≤ (x.length + 1) ^ kX := Nat.one_le_pow _ _ (by omega)
    have hlen : (pairWord w₀ w₁).length ≤ C * (x.length + 1) ^ kX := by
      have hw₀' : w₀.length ≤ cX * (x.length + 1 + 1) ^ kX := by simpa using hw₀
      have hw₁' : w₁.length ≤ cX * (x.length + 1 + 1) ^ kX := by simpa using hw₁
      have hCeq : C * (x.length + 1) ^ kX = 3 * (cX * (2 ^ kX * (x.length + 1) ^ kX)) +
          (x.length + 1) ^ kX := by dsimp [C]; ring
      have hc0 := Nat.mul_le_mul_left cX hpow
      simp only [pairWord_length]; omega
    refine ⟨pairWord w₀ w₁, hlen, ?_⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton, Bool.and_eq_true, chk,
      decide_eq_true_eq]
    exact ⟨⟨hw₀, hok₀⟩, ⟨hw₁, hok₁⟩⟩
  · rintro ⟨wit, _, hok⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton, Bool.and_eq_true, chk,
      decide_eq_true_eq] at hok
    exact ⟨⟨fstWord wit, hok.1.1, hok.1.2⟩, ⟨sndWord wit, hok.2.1, hok.2.2⟩⟩

/-- Product of multipliers of strategy `S` on the adjacent pair `(lexWord (2 * m + 1),
lexWord (2 * m + 2))` along language `A`. -/
def pairProd (S : Strategy) (A : Lang) (m : Nat) : ℚ :=
  (S.mult (charPrefix A (2 * m + 1)) (A (lexWord (2 * m + 1)))).val *
    (S.mult (charPrefix A (2 * m + 2)) (A (lexWord (2 * m + 2)))).val

/-- Paired two-step gain criterion for `Strategy` success: if the initial multiplier at `[]` is
positive, every paired product `pairProd S A m` is positive, all paired products from `M₀` onward
are at least `1`, and infinitely many reach at least `r > 1`, then `martingaleOfStrategy S`
succeeds on `A`. -/
theorem martingaleOfStrategy_succeeds_of_pair_gain {S : Strategy} {A : Lang} {M₀ : Nat} {r : ℚ}
    (hr : 1 < r) (h0 : 0 < (S.mult [] (A [])).val) (hpos : ∀ m, 0 < pairProd S A m)
    (hge : ∀ m ≥ M₀, 1 ≤ pairProd S A m) (hinf : ∀ M, ∃ m ≥ M, r ≤ pairProd S A m) :
    Succeeds (martingaleOfStrategy S) A := by
  have hstep : ∀ m, martingaleOfStrategy S (charPrefix A (2 * (m + 1) + 1)) =
      martingaleOfStrategy S (charPrefix A (2 * m + 1)) * pairProd S A m := by
    intro m
    have h2 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have h1 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    calc martingaleOfStrategy S (charPrefix A (2 * (m + 1) + 1))
        = martingaleOfStrategy S (charPrefix A (2 * m + 2)) *
            (S.mult (charPrefix A (2 * m + 2)) (A (lexWord (2 * m + 2)))).val := by
            rw [h2, charPrefix_succ, martingaleOfStrategy_append]
      _ = martingaleOfStrategy S (charPrefix A (2 * m + 1)) *
            (S.mult (charPrefix A (2 * m + 1)) (A (lexWord (2 * m + 1)))).val *
            (S.mult (charPrefix A (2 * m + 2)) (A (lexWord (2 * m + 2)))).val := by
            congr 1; rw [h1, charPrefix_succ, martingaleOfStrategy_append]
      _ = martingaleOfStrategy S (charPrefix A (2 * m + 1)) * pairProd S A m := by
            unfold pairProd; ring
  have hcapPos : ∀ m, 0 < martingaleOfStrategy S (charPrefix A (2 * m + 1)) := by
    intro m; induction m with
    | zero =>
        rw [show 2 * 0 + 1 = 0 + 1 by omega, charPrefix_succ, martingaleOfStrategy_append]
        simpa [lexWord] using h0
    | succ m ih => rw [hstep m]; exact mul_pos ih (hpos m)
  have hmono : ∀ a b, M₀ ≤ a → a ≤ b →
      martingaleOfStrategy S (charPrefix A (2 * a + 1)) ≤
        martingaleOfStrategy S (charPrefix A (2 * b + 1)) := by
    intro a b ha hab; induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
    | succ b ih =>
        by_cases h : a ≤ b
        · rw [hstep b]
          have h1 := ih h; have h2 := hge b (by omega)
          have hnn : 0 ≤ martingaleOfStrategy S (charPrefix A (2 * b + 1)) :=
            (isMartingale_martingaleOfStrategy S).1 _
          nlinarith
        · have hab' : a = b + 1 := by omega
          rw [hab']
  let nextM (m : Nat) : Nat := Classical.choose (hinf (max M₀ m))
  let seqIdx : Nat → Nat := fun n => Nat.rec M₀ (fun _ prev => nextM prev + 1) n
  let seq : Nat → Nat := fun n => 2 * seqIdx n + 1
  have hseqM0 : ∀ n, M₀ ≤ seqIdx n := by
    intro n; cases n with
    | zero => exact le_refl _
    | succ n =>
        have hspec := (Classical.choose_spec (hinf (max M₀ (seqIdx n)))).1
        exact le_trans (le_max_left _ _) (le_trans hspec (Nat.le_succ _))
  refine succeeds_of_ratio_seq seq hr (hcapPos (seqIdx 0)) fun n => ?_
  have hspec := Classical.choose_spec (hinf (max M₀ (seqIdx n)))
  have hle : seqIdx n ≤ nextM (seqIdx n) := le_trans (le_max_right _ _) hspec.1
  have hm := hmono (seqIdx n) (nextM (seqIdx n)) (hseqM0 n) hle
  show r * martingaleOfStrategy S (charPrefix A (2 * seqIdx n + 1)) ≤
    martingaleOfStrategy S (charPrefix A (2 * (nextM (seqIdx n) + 1) + 1))
  rw [hstep (nextM (seqIdx n))]
  have hnn : 0 ≤ martingaleOfStrategy S (charPrefix A (2 * nextM (seqIdx n) + 1)) :=
    (isMartingale_martingaleOfStrategy S).1 _
  nlinarith [hspec.2]

/-- Six-mode paired multiplier table shared across all paired Lutz–Mayordomo strategies:
- mode `0`: abstain `(1, 1)` on both bits;
- mode `1`: bet `(0, 2)` on both bits (targets `b0 = true ∧ b1 = true`, gain `4`);
- mode `2`: bet `(4/3, 2/3)` then `(2, 0)` if `b0 = true` (targets `b0 && b1 = false`, gain `4/3`);
- mode `3`: bet `(4/3, 2/3)` then `(0, 2)` if `b0 = true` (targets `(b0 && b1) = b0`, gain `4/3`);
- mode `4`: bet `(2/3, 4/3)` then `(2, 0)` if `b0 = false` (targets `(b0 && b1) = b1`, gain `4/3`);
- mode `5`: soft bet `(1/2, 3/2)` on both bits (always `> 0`; gain `9/4` when `b0 && b1 = true`). -/
def pairModeMult (mode : Nat) (isSecond b0 b : Bool) : RatCode :=
  if mode = 1 then if b then ⟨2, 0⟩ else ⟨0, 0⟩
  else if mode = 2 then
    if !isSecond then if b then ⟨2, 2⟩ else ⟨4, 2⟩
    else if b0 then if b then ⟨0, 0⟩ else ⟨2, 0⟩
    else ⟨1, 0⟩
  else if mode = 3 then
    if !isSecond then if b then ⟨2, 2⟩ else ⟨4, 2⟩
    else if b0 then if b then ⟨2, 0⟩ else ⟨0, 0⟩
    else ⟨1, 0⟩
  else if mode = 4 then
    if !isSecond then if b then ⟨4, 2⟩ else ⟨2, 2⟩
    else if !b0 then if b then ⟨0, 0⟩ else ⟨2, 0⟩
    else ⟨1, 0⟩
  else if mode = 5 then if b then ⟨3, 1⟩ else ⟨1, 1⟩
  else ⟨1, 0⟩

private theorem pairModeMult_fair (mode : Nat) (isSecond b0 : Bool) :
    (pairModeMult mode isSecond b0 false).val + (pairModeMult mode isSecond b0 true).val = 2 := by
  by_cases c1 : mode = 1
  · simp [pairModeMult, c1, RatCode.val]
  by_cases c2 : mode = 2
  · cases isSecond <;> cases b0 <;> simp [pairModeMult, c2, RatCode.val] <;> norm_num
  by_cases c3 : mode = 3
  · cases isSecond <;> cases b0 <;> simp [pairModeMult, c3, RatCode.val] <;> norm_num
  by_cases c4 : mode = 4
  · cases isSecond <;> cases b0 <;> simp [pairModeMult, c4, RatCode.val] <;> norm_num
  by_cases c5 : mode = 5
  · simp [pairModeMult, c5, RatCode.val]; norm_num
  · simp [pairModeMult, c1, c2, c3, c4, c5, RatCode.val]; norm_num

private theorem pairModeMult_num_le (mode : Nat) (isSecond b0 b : Bool) :
    (pairModeMult mode isSecond b0 b).num ≤ 4 := by
  unfold pairModeMult; split_ifs <;> decide

private theorem pairModeMult_den_le (mode : Nat) (isSecond b0 b : Bool) :
    (pairModeMult mode isSecond b0 b).denPred ≤ 2 := by
  unfold pairModeMult; split_ifs <;> decide

private theorem pairModeMult_prod_zero (b0' b0 b1 : Bool) :
    (pairModeMult 0 false b0' b0).val * (pairModeMult 0 true b0 b1).val = 1 := by
  simp [pairModeMult, RatCode.val]

private theorem pairModeMult_prod_one {b0' b0 b1 : Bool} (h : (b0 && b1) = true) :
    (pairModeMult 1 false b0' b0).val * (pairModeMult 1 true b0 b1).val = 4 := by
  cases b0 <;> cases b1 <;> (simp [pairModeMult, RatCode.val] at h ⊢; try norm_num)

private theorem pairModeMult_prod_two {b0' b0 b1 : Bool} (h : (b0 && b1) = false) :
    (pairModeMult 2 false b0' b0).val * (pairModeMult 2 true b0 b1).val = 4 / 3 := by
  cases b0 <;> cases b1 <;> (simp [pairModeMult, RatCode.val] at h ⊢; try norm_num)

private theorem pairModeMult_prod_three {b0' b0 b1 : Bool} (h : (b0 && b1) = b0) :
    (pairModeMult 3 false b0' b0).val * (pairModeMult 3 true b0 b1).val = 4 / 3 := by
  cases b0 <;> cases b1 <;> (simp [pairModeMult, RatCode.val] at h ⊢; try norm_num)

private theorem pairModeMult_prod_four {b0' b0 b1 : Bool} (h : (b0 && b1) = b1) :
    (pairModeMult 4 false b0' b0).val * (pairModeMult 4 true b0 b1).val = 4 / 3 := by
  cases b0 <;> cases b1 <;> (simp [pairModeMult, RatCode.val] at h ⊢; try norm_num)

private theorem pairModeMult_prod_five_pos (b0' b0 b1 : Bool) :
    0 < (pairModeMult 5 false b0' b0).val * (pairModeMult 5 true b0 b1).val := by
  cases b0 <;> cases b1 <;> simp [pairModeMult, RatCode.val]

private theorem pairModeMult_prod_five_tt {b0' b0 b1 : Bool} (h : (b0 && b1) = true) :
    (pairModeMult 5 false b0' b0).val * (pairModeMult 5 true b0 b1).val = 9 / 4 := by
  cases b0 <;> cases b1 <;> (simp [pairModeMult, RatCode.val] at h ⊢; try norm_num)

/-- Uniform paired strategy builder lifting a prefix-synchronized mode function
`modeFn : Nat → Word → Nat` into a `Strategy` family. On every non-empty prefix `σ`, both
`x ++ [false]` and `x ++ [true]` invoke `modeFn e` on the identical prefix `charPrefix X (2 * m + 1)`. -/
def mkPairStrategy (modeFn : Nat → Word → Nat) (e : Nat) : Strategy where
  mult := fun σ b =>
    if σ.isEmpty then ⟨1, 0⟩
    else
      let isSecond := isTrueHead (evalUnaryOp .lastBit (lexWord σ.length))
      let bud := if isSecond then σ.dropLast else σ
      let b0 := isTrueHead (evalUnaryOp .lastBit σ)
      pairModeMult (modeFn e bud) isSecond b0 b
  fair := fun σ => by
    dsimp only; by_cases h : σ.isEmpty = true
    · simp [h, RatCode.val]; norm_num
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact pairModeMult_fair _ _ _
  num_le := fun σ b => by
    dsimp only; by_cases h : σ.isEmpty = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact pairModeMult_num_le _ _ _ _
  den_le := fun σ b => by
    dsimp only; by_cases h : σ.isEmpty = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact pairModeMult_den_le _ _ _ _

private theorem encodeRatCode_pairModeMult (mv : Nat) (isSec b0 b : Bool) :
    (if mv = 1 then (if b = true then encodeRatCode ⟨2, 0⟩ else encodeRatCode ⟨0, 0⟩)
     else if mv = 2 then
       (if (!isSec) = true then (if b = true then encodeRatCode ⟨2, 2⟩ else encodeRatCode ⟨4, 2⟩)
        else if b0 = true then (if b = true then encodeRatCode ⟨0, 0⟩ else encodeRatCode ⟨2, 0⟩)
        else encodeRatCode ⟨1, 0⟩)
     else if mv = 3 then
       (if (!isSec) = true then (if b = true then encodeRatCode ⟨2, 2⟩ else encodeRatCode ⟨4, 2⟩)
        else if b0 = true then (if b = true then encodeRatCode ⟨2, 0⟩ else encodeRatCode ⟨0, 0⟩)
        else encodeRatCode ⟨1, 0⟩)
     else if mv = 4 then
       (if (!isSec) = true then (if b = true then encodeRatCode ⟨4, 2⟩ else encodeRatCode ⟨2, 2⟩)
        else if (!b0) = true then (if b = true then encodeRatCode ⟨0, 0⟩ else encodeRatCode ⟨2, 0⟩)
        else encodeRatCode ⟨1, 0⟩)
     else if mv = 5 then (if b = true then encodeRatCode ⟨3, 1⟩ else encodeRatCode ⟨1, 1⟩)
     else encodeRatCode ⟨1, 0⟩) = encodeRatCode (pairModeMult mv isSec b0 b) := by
  by_cases c1 : mv = 1; · cases b <;> simp [pairModeMult, c1]
  by_cases c2 : mv = 2; · cases isSec <;> cases b0 <;> cases b <;> simp [pairModeMult, c2]
  by_cases c3 : mv = 3; · cases isSec <;> cases b0 <;> cases b <;> simp [pairModeMult, c3]
  by_cases c4 : mv = 4; · cases isSec <;> cases b0 <;> cases b <;> simp [pairModeMult, c4]
  by_cases c5 : mv = 5; · cases b <;> simp [pairModeMult, c5]
  simp [pairModeMult, c1, c2, c3, c4, c5]

/-- Any `PolyFn`-computable `modeFn` produces a `PolyFn`-computable `mkPairStrategy` family. -/
theorem PolyFn.mkPairStrategy {modeFn : Nat → Word → Nat}
    (hmode : PolyFn (fun y => natToBits (modeFn (bitsToNat (fstWord y)) (sndWord y)))) :
    PolyFn (fun y => encodeRatCode
      ((LM96CookVsKarpSeparationCore.mkPairStrategy modeFn (bitsToNat (fstWord y))).mult
        (fstWord (sndWord y)) (isTrueHead (sndWord (sndWord y))))) := by
  have he := PolyFn.fst PolyFn.id
  have hσ := PolyFn.fst (PolyFn.snd PolyFn.id)
  have hb := PolyFn.snd (PolyFn.snd PolyFn.id)
  have hisSec := PolyFn.unary .lastBit (PolyFn.unary .lexWordW (PolyFn.lenBits hσ))
  have hbud := PolyFn.ite hisSec (PolyFn.unary .dropLast hσ) hσ
  have hb0 := PolyFn.unary .lastBit hσ
  have hm := hmode.comp (PolyFn.pair he hbud)
  have hrc (n d : Nat) : PolyFn (fun _ : Word => encodeRatCode ⟨n, d⟩) := PolyFn.const _
  have hm1 := PolyFn.ite hb (hrc 2 0) (hrc 0 0)
  have hm2 := PolyFn.ite (PolyFn.notB hisSec) (PolyFn.ite hb (hrc 2 2) (hrc 4 2))
    (PolyFn.ite hb0 (PolyFn.ite hb (hrc 0 0) (hrc 2 0)) (hrc 1 0))
  have hm3 := PolyFn.ite (PolyFn.notB hisSec) (PolyFn.ite hb (hrc 2 2) (hrc 4 2))
    (PolyFn.ite hb0 (PolyFn.ite hb (hrc 2 0) (hrc 0 0)) (hrc 1 0))
  have hm4 := PolyFn.ite (PolyFn.notB hisSec) (PolyFn.ite hb (hrc 4 2) (hrc 2 2))
    (PolyFn.ite (PolyFn.notB hb0) (PolyFn.ite hb (hrc 0 0) (hrc 2 0)) (hrc 1 0))
  have hm5 := PolyFn.ite hb (hrc 3 1) (hrc 1 1)
  have hbody :=
    PolyFn.ite (PolyFn.eqW hm (PolyFn.const (natToBits 1))) hm1
      (PolyFn.ite (PolyFn.eqW hm (PolyFn.const (natToBits 2))) hm2
        (PolyFn.ite (PolyFn.eqW hm (PolyFn.const (natToBits 3))) hm3
          (PolyFn.ite (PolyFn.eqW hm (PolyFn.const (natToBits 4))) hm4
            (PolyFn.ite (PolyFn.eqW hm (PolyFn.const (natToBits 5))) hm5 (hrc 1 0)))))
  refine (PolyFn.ite (PolyFn.unary .isNil hσ) (hrc 1 0) hbody).congr fun y => ?_
  have hnat_eq (a b : Nat) : ([natToBits a == natToBits b] : Word) = [decide (a = b)] := by
    apply congrArg (fun x => [x]); apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by simpa using congrArg bitsToNat h, fun h => by rw [h]⟩
  simp only [LM96CookVsKarpSeparationCore.mkPairStrategy, evalUnaryOp,
    bitsToNat_natToBits, fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton, hnat_eq,
    decide_eq_true_eq]
  cases hnil : (fstWord (sndWord y)).isEmpty with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact encodeRatCode_pairModeMult _ _ _ _

private theorem lexWord_two_mul_add_one (m : Nat) : lexWord (2 * m + 1) = lexWord m ++ [false] := by
  have h := lexWord_lexIndex (lexWord m ++ [false])
  simpa [lexIndex_append_false, lexIndex_lexWord] using h

private theorem lexWord_two_mul_add_two (m : Nat) : lexWord (2 * m + 2) = lexWord m ++ [true] := by
  have h := lexWord_lexIndex (lexWord m ++ [true])
  simpa [lexIndex_append_true, lexIndex_lexWord] using h

private theorem mkPairStrategy_pairProd (modeFn : Nat → Word → Nat) (e : Nat) (X : Lang) (m : Nat) :
    pairProd (mkPairStrategy modeFn e) X m =
      (pairModeMult (modeFn e (charPrefix X (2 * m + 1))) false
        (isTrueHead (evalUnaryOp .lastBit (charPrefix X (2 * m + 1))))
        (X (lexWord m ++ [false]))).val *
      (pairModeMult (modeFn e (charPrefix X (2 * m + 1))) true
        (X (lexWord m ++ [false])) (X (lexWord m ++ [true]))).val := by
  have hne1 : (charPrefix X (2 * m + 1)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem, charPrefix_succ]; exact ⟨X (lexWord (2 * m)), by simp⟩
  have hne2 : (charPrefix X (2 * m + 2)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      charPrefix_succ]; exact ⟨X (lexWord (2 * m + 1)), by simp⟩
  have hdrop : (charPrefix X (2 * m + 2)).dropLast = charPrefix X (2 * m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, charPrefix_succ, List.dropLast_concat]
  have hlast2 : isTrueHead (evalUnaryOp .lastBit (charPrefix X (2 * m + 2))) =
      X (lexWord m ++ [false]) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, charPrefix_succ]
    simp [evalUnaryOp, lexWord_two_mul_add_one]
  have hlastF : (lexWord m ++ [false]).getLast? = some false := by simp
  have hlastT : (lexWord m ++ [true]).getLast? = some true := by simp
  unfold pairProd
  simp only [mkPairStrategy, charPrefix_length, hne1, hne2, Bool.false_eq_true, ↓reduceIte,
    lexWord_two_mul_add_one, lexWord_two_mul_add_two, hlast2]
  simp only [evalUnaryOp, hlastF, hlastT, isTrueHead_singleton, Bool.false_eq_true, ↓reduceIte, hdrop]

/-- Shared mode helper for Buckets 1 and 3: given prefix `bud` of length `2 * m + 1 = lexIndex x0`
and target word `z`, returns the paired-AND bet mode when `lexIndex z ≤ bud.length + 1`, else `0`. -/
def refMode (bud z : Word) : Nat :=
  let zi := lexIndex z
  if zi < bud.length then
    if isTrueHead (evalBinOp .nthBit bud (natToBits zi)) then 1 else 2
  else if zi = bud.length then 3
  else if zi = bud.length + 1 then 4
  else 0

private theorem PolyFn.refMode {bP zP : Word → Word} (hb : PolyFn bP) (hz : PolyFn zP) :
    PolyFn (fun y => natToBits (LM96CookVsKarpSeparationCore.refMode (bP y) (zP y))) := by
  have hzi := PolyFn.unary .lexIndexW hz
  have hlen := PolyFn.lenBits hb
  have hlen1 := PolyFn.unary .incBits hlen
  have hbit := PolyFn.binary .nthBit hb hzi
  refine (PolyFn.ite (PolyFn.binary .ltNat hzi hlen)
    (PolyFn.ite hbit (PolyFn.const (natToBits 1)) (PolyFn.const (natToBits 2)))
    (PolyFn.ite (PolyFn.eqW hzi hlen) (PolyFn.const (natToBits 3))
      (PolyFn.ite (PolyFn.eqW hzi hlen1) (PolyFn.const (natToBits 4))
        (PolyFn.const (natToBits 0))))).congr fun y => ?_
  have hnat_eq (a b : Nat) : ([natToBits a == natToBits b] : Word) = [decide (a = b)] := by
    apply congrArg (fun x => [x]); apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by simpa using congrArg bitsToNat h, fun h => by rw [h]⟩
  simp only [LM96CookVsKarpSeparationCore.refMode, evalUnaryOp, evalBinOp, bitsToNat_natToBits,
    isTrueHead_singleton, hnat_eq]
  by_cases hlt : lexIndex (zP y) < (bP y).length
  · simp only [hlt, decide_true, ↓reduceIte]; split_ifs <;> rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : lexIndex (zP y) = (bP y).length
    · simp [heq]
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases heq1 : lexIndex (zP y) = (bP y).length + 1 <;> simp [heq1]

private theorem refMode_spec {X : Lang} {m : Nat} {z : Word}
    (hred : (X (lexWord m ++ [false]) && X (lexWord m ++ [true])) = X z) :
    let mv := refMode (charPrefix X (2 * m + 1)) z
    (lexIndex z ≤ 2 * m + 2 → (4 : ℚ) / 3 ≤
      (pairModeMult mv false (isTrueHead (evalUnaryOp .lastBit (charPrefix X (2 * m + 1))))
        (X (lexWord m ++ [false]))).val *
      (pairModeMult mv true (X (lexWord m ++ [false])) (X (lexWord m ++ [true]))).val) ∧
    (2 * m + 2 < lexIndex z → mv = 0) := by
  dsimp only [refMode]
  simp only [charPrefix_length]
  by_cases hlt : lexIndex z < 2 * m + 1
  · simp only [hlt, ↓reduceIte]
    have hget : (charPrefix X (2 * m + 1))[lexIndex z]? = some (X z) :=
      charPrefix_getElem?_lexIndex X hlt
    simp only [evalBinOp, bitsToNat_natToBits, hget, isTrueHead_singleton]
    cases hXz : X z with
    | true =>
        simp only [↓reduceIte]; rw [hXz] at hred
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [pairModeMult_prod_one hred]; norm_num
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hXz] at hred
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [pairModeMult_prod_two hred]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : lexIndex z = 2 * m + 1
    · simp only [heq, ↓reduceIte]
      have hz : z = lexWord m ++ [false] := by
        have := congrArg lexWord heq; simpa [lexWord_two_mul_add_one] using this
      rw [hz] at hred
      refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [pairModeMult_prod_three hred]
    · simp only [heq, ↓reduceIte]
      by_cases heq1 : lexIndex z = 2 * m + 2
      · simp only [heq1, ↓reduceIte]
        have hz : z = lexWord m ++ [true] := by
          have := congrArg lexWord heq1; simpa [lexWord_two_mul_add_two] using this
        rw [hz] at hred
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [pairModeMult_prod_four hred]
      · simp only [heq1, ↓reduceIte]
        exact ⟨fun h => by omega, fun _ => trivial⟩

/-- Mode function for Bucket 0 (malformed `lmSet` outputs). -/
def mode0 (e : Nat) (bud : Word) : Nat :=
  let sim := simRun (natToBits e) (lexWord bud.length).dropLast bud.length
  let v := sim.tail
  if isTrueHead sim && (v.isEmpty || (isTrueHead v && !isValidProbe v.tail)) then 2 else 0

/-- Mode function for Bucket 1 (`false :: z` outputs with `lexIndex z ≤ lexIndex x1`). -/
def mode1 (e : Nat) (bud : Word) : Nat :=
  let sim := simRun (natToBits e) (lexWord bud.length).dropLast bud.length
  let v := sim.tail
  if isTrueHead sim && !v.isEmpty && !isTrueHead v then refMode bud v.tail else 0

/-- Mode function for Bucket 3 (`true :: p` valid probe outputs with `lexIndex p ≤ lexIndex x1`). -/
def mode3 (e : Nat) (bud : Word) : Nat :=
  let sim := simRun (natToBits e) (lexWord bud.length).dropLast bud.length
  let v := sim.tail
  if isTrueHead sim && !v.isEmpty && isTrueHead v && isValidProbe v.tail &&
      decide (lexIndex v.tail ≤ bud.length + 1) then
    if evalNPUnivBounded (fstWord v.tail) bud then 1 else refMode bud v.tail
  else 0

/-- Mode function for Bucket 4b (`true :: p` valid probe outputs with `lexIndex x1 < lexIndex p`). -/
def mode4b (e : Nat) (bud : Word) : Nat :=
  let sim := simRun (natToBits e) (lexWord bud.length).dropLast bud.length
  let v := sim.tail
  if isTrueHead sim && !v.isEmpty && isTrueHead v && isValidProbe v.tail &&
      decide (bud.length + 1 < lexIndex v.tail) then 5 else 0

private theorem PolyFn.simAtBud :
    PolyFn (fun y => simRun (natToBits (bitsToNat (fstWord y)))
      (lexWord (sndWord y).length).dropLast (sndWord y).length) := by
  have he := PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst PolyFn.id)
  have hbud := PolyFn.snd PolyFn.id
  have hx := PolyFn.unary .dropLast (PolyFn.unary .lexWordW (PolyFn.lenBits hbud))
  refine (PolyFn.simProg he hx hbud).congr fun y => by simp [evalBinOp, evalUnaryOp, bitsToNat]

private theorem PolyFn.mode0 :
    PolyFn (fun y => natToBits (LM96CookVsKarpSeparationCore.mode0 (bitsToNat (fstWord y)) (sndWord y))) := by
  have hsim := PolyFn.simAtBud
  have hv := PolyFn.unary .tailW hsim
  have hcond := PolyFn.andB hsim
    (PolyFn.orB (PolyFn.unary .isNil hv)
      (PolyFn.andB hv (PolyFn.notB (PolyFn.isValidProbe.comp (PolyFn.unary .tailW hv)))))
  refine (PolyFn.ite hcond (PolyFn.const (natToBits 2)) (PolyFn.const (natToBits 0))).congr fun y => ?_
  simp only [LM96CookVsKarpSeparationCore.mode0, evalUnaryOp, isTrueHead_singleton]
  split_ifs <;> rfl

private theorem PolyFn.mode1 :
    PolyFn (fun y => natToBits (LM96CookVsKarpSeparationCore.mode1 (bitsToNat (fstWord y)) (sndWord y))) := by
  have hsim := PolyFn.simAtBud
  have hv := PolyFn.unary .tailW hsim
  have hcond := PolyFn.andB (PolyFn.andB hsim (PolyFn.notB (PolyFn.unary .isNil hv))) (PolyFn.notB hv)
  have href := PolyFn.refMode (PolyFn.snd PolyFn.id) (PolyFn.unary .tailW hv)
  refine (PolyFn.ite hcond href (PolyFn.const (natToBits 0))).congr fun y => ?_
  simp only [LM96CookVsKarpSeparationCore.mode1, evalUnaryOp, isTrueHead_singleton]
  split_ifs <;> rfl

private theorem PolyFn.mode3 :
    PolyFn (fun y => natToBits (LM96CookVsKarpSeparationCore.mode3 (bitsToNat (fstWord y)) (sndWord y))) := by
  have hsim := PolyFn.simAtBud
  have hbud := PolyFn.snd PolyFn.id
  have hv := PolyFn.unary .tailW hsim
  have hp := PolyFn.unary .tailW hv
  have hle := PolyFn.binary .ltNat (PolyFn.unary .lexIndexW hp)
    (PolyFn.unary .incBits (PolyFn.unary .incBits (PolyFn.lenBits hbud)))
  have hcond := PolyFn.andB (PolyFn.andB (PolyFn.andB (PolyFn.andB hsim
    (PolyFn.notB (PolyFn.unary .isNil hv))) hv) (PolyFn.isValidProbe.comp hp)) hle
  have hnpu := PolyFn.evalNPUnivBounded.comp (PolyFn.pair (PolyFn.fst hp) hbud)
  have href := PolyFn.refMode hbud hp
  refine (PolyFn.ite hcond (PolyFn.ite hnpu (PolyFn.const (natToBits 1)) href)
    (PolyFn.const (natToBits 0))).congr fun y => ?_
  have hlt_iff : ∀ a b : Nat, decide (a < b + 1 + 1) = decide (a ≤ b + 1) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  simp only [LM96CookVsKarpSeparationCore.mode3, evalUnaryOp, evalBinOp, bitsToNat_natToBits,
    fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton, hlt_iff]
  split_ifs <;> rfl

private theorem PolyFn.mode4b :
    PolyFn (fun y => natToBits (LM96CookVsKarpSeparationCore.mode4b (bitsToNat (fstWord y)) (sndWord y))) := by
  have hsim := PolyFn.simAtBud
  have hbud := PolyFn.snd PolyFn.id
  have hv := PolyFn.unary .tailW hsim
  have hp := PolyFn.unary .tailW hv
  have hgt := PolyFn.binary .ltNat (PolyFn.unary .incBits (PolyFn.lenBits hbud))
    (PolyFn.unary .lexIndexW hp)
  have hcond := PolyFn.andB (PolyFn.andB (PolyFn.andB (PolyFn.andB hsim
    (PolyFn.notB (PolyFn.unary .isNil hv))) hv) (PolyFn.isValidProbe.comp hp)) hgt
  refine (PolyFn.ite hcond (PolyFn.const (natToBits 5)) (PolyFn.const (natToBits 0))).congr fun y => ?_
  simp only [LM96CookVsKarpSeparationCore.mode4b, evalUnaryOp, evalBinOp, bitsToNat_natToBits,
    isTrueHead_singleton]
  split_ifs <;> rfl

/-- Single-step scan body for `stratM2` (Bucket 2: forward `false :: z` predictions). -/
def scanM2Step (y : Word) : Word :=
  let e := bitsToNat (fstWord (fstWord y))
  let σ := sndWord (fstWord y)
  let j := bitsToNat (fstWord (sndWord y))
  let acc := sndWord (sndWord y)
  if isTrueHead acc then acc
  else if 2 * j + 2 < σ.length then
    let sim := simRun (natToBits e) (lexWord j) σ.length
    if isTrueHead sim && (sim.tail == false :: lexWord σ.length) then
      let b0 := isTrueHead (evalBinOp .nthBit σ (natToBits (2 * j + 1)))
      let b1 := isTrueHead (evalBinOp .nthBit σ (natToBits (2 * j + 2)))
      [true, b0 && b1]
    else [false, false]
  else [false, false]

/-- Forward-scanning strategy `stratM2 e` for Bucket 2 (`false :: z` with `lexIndex x1 < lexIndex z`). -/
def stratM2 (e : Nat) : Strategy where
  mult := fun σ b =>
    let res := iterLoop scanM2Step (pairWord (natToBits e) σ) σ.length [false, false]
    if isTrueHead res then
      if b == isTrueHead res.tail then ⟨2, 0⟩ else ⟨0, 0⟩
    else ⟨1, 0⟩
  fair := fun σ => by
    dsimp only
    by_cases h : isTrueHead (iterLoop scanM2Step (pairWord (natToBits e) σ) σ.length [false, false]) = true
    · simp only [h, ↓reduceIte]
      cases isTrueHead (iterLoop scanM2Step (pairWord (natToBits e) σ) σ.length [false, false]).tail <;>
        simp [RatCode.val]
    · simp [h, RatCode.val]; norm_num
  num_le := fun σ b => by dsimp only; split_ifs <;> decide
  den_le := fun σ b => by dsimp only; split_ifs <;> decide

private theorem stratM2_poly :
    PolyFn (fun y => encodeRatCode
      ((stratM2 (bitsToNat (fstWord y))).mult (fstWord (sndWord y))
        (isTrueHead (sndWord (sndWord y))))) := by
  have hstepP : PolyFn scanM2Step := by
    have he := PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst (PolyFn.fst PolyFn.id))
    have hσ := PolyFn.snd (PolyFn.fst PolyFn.id)
    have hj := PolyFn.fst (PolyFn.snd PolyFn.id)
    have hacc := PolyFn.snd (PolyFn.snd PolyFn.id)
    have h2j := PolyFn.binary .addNat hj hj
    have h2j1 := PolyFn.unary .incBits h2j
    have h2j2 := PolyFn.unary .incBits h2j1
    have hlt := PolyFn.binary .ltNat h2j2 (PolyFn.lenBits hσ)
    have hsim := PolyFn.simProg he (PolyFn.unary .lexWordW hj) hσ
    have htarget := PolyFn.cons false (PolyFn.unary .lexWordW (PolyFn.lenBits hσ))
    have hhit := PolyFn.andB hsim (PolyFn.eqW (PolyFn.unary .tailW hsim) htarget)
    have hb0 := PolyFn.binary .nthBit hσ h2j1
    have hb1 := PolyFn.binary .nthBit hσ h2j2
    refine (PolyFn.ite hacc hacc (PolyFn.ite hlt (PolyFn.ite hhit
      (PolyFn.cons true (PolyFn.andB hb0 hb1)) (PolyFn.const [false, false]))
      (PolyFn.const [false, false]))).congr fun y => ?_
    have h2eq : ∀ n : Nat, n + n + 1 = 2 * n + 1 ∧ 2 * n + 1 + 1 = 2 * n + 2 := fun _ => ⟨by omega, by omega⟩
    simp only [scanM2Step, evalUnaryOp, evalBinOp, bitsToNat, Nat.zero_add, bitsToNat_natToBits,
      isTrueHead_singleton, (h2eq _).1, (h2eq _).2]
    cases isTrueHead (sndWord (sndWord y)) with
    | true => rfl
    | false =>
        by_cases hlt' : 2 * bitsToNat (fstWord (sndWord y)) + 2 < (sndWord (fstWord y)).length
        · simp only [hlt', decide_true, ↓reduceIte]
        · simp [hlt']
  have hloopP : PolyFn (fun p =>
      iterLoop scanM2Step (pairWord (natToBits (bitsToNat (fstWord p))) (sndWord p))
        (sndWord p).length [false, false]) := by
    have hraw := PolyFn.loopNat (PolyFn.snd PolyFn.id) (PolyFn.const [false, false]) hstepP 2 0
      (fun _ _ _ _ => by
        simp only [scanM2Step, fstWord_pairWord, sndWord_pairWord, Nat.pow_zero, Nat.mul_one]
        split_ifs <;> simp)
    refine (hraw.comp (PolyFn.pair (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst PolyFn.id))
      (PolyFn.snd PolyFn.id))).congr fun p => by simp [evalBinOp, bitsToNat]
  have hres := hloopP.comp (PolyFn.pair (PolyFn.fst PolyFn.id) (PolyFn.fst (PolyFn.snd PolyFn.id)))
  have hbit := PolyFn.ite (PolyFn.snd (PolyFn.snd PolyFn.id)) (PolyFn.const [true]) (PolyFn.const [false])
  have hpred := PolyFn.ite (PolyFn.unary .tailW hres) (PolyFn.const [true]) (PolyFn.const [false])
  refine (PolyFn.ite hres (PolyFn.ite (PolyFn.eqW hbit hpred) (PolyFn.const (encodeRatCode ⟨2, 0⟩))
    (PolyFn.const (encodeRatCode ⟨0, 0⟩))) (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr fun y => ?_
  simp only [stratM2, evalUnaryOp, fstWord_pairWord, sndWord_pairWord, isTrueHead_singleton]
  by_cases hh : isTrueHead (iterLoop scanM2Step (pairWord (natToBits (bitsToNat (fstWord y)))
      (fstWord (sndWord y))) (fstWord (sndWord y)).length [false, false]) = true
  · simp only [hh, ↓reduceIte]
    cases isTrueHead (sndWord (sndWord y)) <;>
      cases isTrueHead (iterLoop scanM2Step (pairWord (natToBits (bitsToNat (fstWord y)))
        (fstWord (sndWord y))) (fstWord (sndWord y)).length [false, false]).tail <;> simp
  · simp [hh]

/-- Single-step scan body for `stratM4a` (Bucket 4a: forward `true :: p` `false`-refutations). -/
def scanM4aStep (y : Word) : Word :=
  let e := bitsToNat (fstWord (fstWord y))
  let σ := sndWord (fstWord y)
  let j := bitsToNat (fstWord (sndWord y))
  let acc := sndWord (sndWord y)
  if isTrueHead acc then acc
  else if 2 * j + 2 < σ.length then
    let sim := simRun (natToBits e) (lexWord j) σ.length
    let b0 := isTrueHead (evalBinOp .nthBit σ (natToBits (2 * j + 1)))
    let b1 := isTrueHead (evalBinOp .nthBit σ (natToBits (2 * j + 2)))
    if isTrueHead sim && (sim.tail == true :: lexWord σ.length) && !(b0 && b1) then [true]
    else [false]
  else [false]

/-- Forward-scanning strategy `stratM4a e` for Bucket 4a (`true :: p` with `pairAndLang X x = false`,
forcing `X p = false`). -/
def stratM4a (e : Nat) : Strategy where
  mult := fun σ b =>
    if isValidProbe (lexWord σ.length) &&
        isTrueHead (iterLoop scanM4aStep (pairWord (natToBits e) σ) σ.length [false]) then
      if b then ⟨0, 0⟩ else ⟨2, 0⟩
    else ⟨1, 0⟩
  fair := fun σ => by
    by_cases h : (isValidProbe (lexWord σ.length) &&
        isTrueHead (iterLoop scanM4aStep (pairWord (natToBits e) σ) σ.length [false])) = true
    · simp [h, RatCode.val]
    · simp [h, RatCode.val]; norm_num
  num_le := fun σ b => by split_ifs <;> decide
  den_le := fun σ b => by split_ifs <;> decide

private theorem stratM4a_poly :
    PolyFn (fun y => encodeRatCode
      ((stratM4a (bitsToNat (fstWord y))).mult (fstWord (sndWord y))
        (isTrueHead (sndWord (sndWord y))))) := by
  have hstepP : PolyFn scanM4aStep := by
    have he := PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst (PolyFn.fst PolyFn.id))
    have hσ := PolyFn.snd (PolyFn.fst PolyFn.id)
    have hj := PolyFn.fst (PolyFn.snd PolyFn.id)
    have hacc := PolyFn.snd (PolyFn.snd PolyFn.id)
    have h2j := PolyFn.binary .addNat hj hj
    have h2j1 := PolyFn.unary .incBits h2j
    have h2j2 := PolyFn.unary .incBits h2j1
    have hlt := PolyFn.binary .ltNat h2j2 (PolyFn.lenBits hσ)
    have hsim := PolyFn.simProg he (PolyFn.unary .lexWordW hj) hσ
    have htarget := PolyFn.cons true (PolyFn.unary .lexWordW (PolyFn.lenBits hσ))
    have hb0 := PolyFn.binary .nthBit hσ h2j1
    have hb1 := PolyFn.binary .nthBit hσ h2j2
    have hhit := PolyFn.andB (PolyFn.andB hsim (PolyFn.eqW (PolyFn.unary .tailW hsim) htarget))
      (PolyFn.notB (PolyFn.andB hb0 hb1))
    refine (PolyFn.ite hacc hacc (PolyFn.ite hlt (PolyFn.ite hhit (PolyFn.const [true])
      (PolyFn.const [false])) (PolyFn.const [false]))).congr fun y => ?_
    have h2eq : ∀ n : Nat, n + n + 1 = 2 * n + 1 ∧ 2 * n + 1 + 1 = 2 * n + 2 := fun _ => ⟨by omega, by omega⟩
    simp only [scanM4aStep, evalUnaryOp, evalBinOp, bitsToNat, Nat.zero_add, bitsToNat_natToBits,
      isTrueHead_singleton, (h2eq _).1, (h2eq _).2]
    cases isTrueHead (sndWord (sndWord y)) with
    | true => rfl
    | false =>
        by_cases hlt' : 2 * bitsToNat (fstWord (sndWord y)) + 2 < (sndWord (fstWord y)).length
        · simp only [hlt', decide_true, ↓reduceIte]
        · simp [hlt']
  have hloopP : PolyFn (fun p =>
      iterLoop scanM4aStep (pairWord (natToBits (bitsToNat (fstWord p))) (sndWord p))
        (sndWord p).length [false]) := by
    have hraw := PolyFn.loopNat (PolyFn.snd PolyFn.id) (PolyFn.const [false]) hstepP 1 0
      (fun _ _ _ _ => by
        simp only [scanM4aStep, fstWord_pairWord, sndWord_pairWord, Nat.pow_zero, Nat.mul_one]
        split_ifs <;> simp)
    refine (hraw.comp (PolyFn.pair (PolyFn.binary .addNat (PolyFn.const []) (PolyFn.fst PolyFn.id))
      (PolyFn.snd PolyFn.id))).congr fun p => by simp [evalBinOp, bitsToNat]
  have hσ := PolyFn.fst (PolyFn.snd PolyFn.id)
  have hvp := PolyFn.isValidProbe.comp (PolyFn.unary .lexWordW (PolyFn.lenBits hσ))
  have hres := hloopP.comp (PolyFn.pair (PolyFn.fst PolyFn.id) hσ)
  refine (PolyFn.ite (PolyFn.andB hvp hres)
    (PolyFn.ite (PolyFn.snd (PolyFn.snd PolyFn.id))
      (PolyFn.const (encodeRatCode ⟨0, 0⟩)) (PolyFn.const (encodeRatCode ⟨2, 0⟩)))
    (PolyFn.const (encodeRatCode ⟨1, 0⟩))).congr fun y => ?_
  simp only [stratM4a, evalUnaryOp, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits,
    isTrueHead_singleton]
  by_cases hh : (isValidProbe (lexWord (fstWord (sndWord y)).length) &&
      isTrueHead (iterLoop scanM4aStep (pairWord (natToBits (bitsToNat (fstWord y)))
        (fstWord (sndWord y))) (fstWord (sndWord y)).length [false])) = true
  · simp only [hh, ↓reduceIte]; cases isTrueHead (sndWord (sndWord y)) <;> simp
  · simp [hh]

/-- Exceptional class `lm96Exceptional` of languages `X` that either fail probe-avoidance infinitely
often or are defeated by one of the six uniform `p`-computable Lutz–Mayordomo martingale families. -/
def lm96Exceptional (X : Lang) : Prop :=
  (∀ N : Nat, ∃ x : Word, N ≤ x.length ∧ ∀ i < 2 * x.length + 2, X (probeStr x i) = true) ∨
  (∃ e : Nat, Succeeds (martingaleOfStrategy (mkPairStrategy mode0 e)) X) ∨
  (∃ e : Nat, Succeeds (martingaleOfStrategy (mkPairStrategy mode1 e)) X) ∨
  (∃ e : Nat, Succeeds (martingaleOfStrategy (stratM2 e)) X) ∨
  (∃ e : Nat, Succeeds (martingaleOfStrategy (mkPairStrategy mode3 e)) X) ∨
  (∃ e : Nat, Succeeds (martingaleOfStrategy (stratM4a e)) X) ∨
  (∃ e : Nat, Succeeds (martingaleOfStrategy (mkPairStrategy mode4b e)) X)

/-- The entire exceptional class `lm96Exceptional` has Lutz `p`-measure zero. -/
theorem hasPMeasureZero_lm96_exceptional : HasPMeasureZero lm96Exceptional := by
  have hU0 := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (mkPairStrategy mode0 e) σ)
    (fun e => isMartingale_martingaleOfStrategy _)
    (PolyFn.strategyFamily _ (PolyFn.mkPairStrategy PolyFn.mode0))
  have hU1 := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (mkPairStrategy mode1 e) σ)
    (fun e => isMartingale_martingaleOfStrategy _)
    (PolyFn.strategyFamily _ (PolyFn.mkPairStrategy PolyFn.mode1))
  have hU2 := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (stratM2 e) σ)
    (fun e => isMartingale_martingaleOfStrategy _)
    (PolyFn.strategyFamily _ stratM2_poly)
  have hU3 := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (mkPairStrategy mode3 e) σ)
    (fun e => isMartingale_martingaleOfStrategy _)
    (PolyFn.strategyFamily _ (PolyFn.mkPairStrategy PolyFn.mode3))
  have hU4a := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (stratM4a e) σ)
    (fun e => isMartingale_martingaleOfStrategy _)
    (PolyFn.strategyFamily _ stratM4a_poly)
  have hU4b := hasPMeasureZero_pUnion (r := fun e σ => strategyRatCode (mkPairStrategy mode4b e) σ)
    (fun e => isMartingale_martingaleOfStrategy _)
    (PolyFn.strategyFamily _ (PolyFn.mkPairStrategy PolyFn.mode4b))
  exact hasPMeasureZero_union probe_all_in_has_p_measure_zero
    (hasPMeasureZero_union hU0 (hasPMeasureZero_union hU1
      (hasPMeasureZero_union hU2 (hasPMeasureZero_union hU3 (hasPMeasureZero_union hU4a hU4b)))))

private theorem five_bucket_unbounded {P0 P1 P2 P3 P4 : Nat → Prop}
    (hcover : ∀ n, P0 n ∨ P1 n ∨ P2 n ∨ P3 n ∨ P4 n) :
    (∀ M, ∃ n ≥ M, P0 n) ∨ (∀ M, ∃ n ≥ M, P1 n) ∨ (∀ M, ∃ n ≥ M, P2 n) ∨
    (∀ M, ∃ n ≥ M, P3 n) ∨ (∀ M, ∃ n ≥ M, P4 n) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨M0, h0⟩, ⟨M1, h1⟩, ⟨M2, h2⟩, ⟨M3, h3⟩, ⟨M4, h4⟩⟩
  let M := max M0 (max M1 (max M2 (max M3 M4)))
  rcases hcover M with p | p | p | p | p
  · exact h0 M (by omega) p
  · exact h1 M (by omega) p
  · exact h2 M (by omega) p
  · exact h3 M (by omega) p
  · exact h4 M (by omega) p

private theorem simRun_eq_of_poly {f : Word → Word} {p : WordProg} {cf kf : Nat}
    (hrun : ∀ x, RunsIn p emptyOracle [x] (cf * (x.length + 1) ^ kf) (f x)) (x : Word) (bud : Nat) :
    isTrueHead (simRun (natToBits (encodeProg p)) x bud) = true →
      (simRun (natToBits (encodeProg p)) x bud).tail = f x := by
  intro hhalted
  unfold simRun at hhalted ⊢
  simp only [bitsToNat_natToBits, decodeProg_encodeProg] at hhalted ⊢
  rcases hev : evalProg bud emptyOracle [x] p with _ | ⟨v, r⟩
  · simp [hev, isTrueHead] at hhalted
  · rcases hrun x with ⟨rf, hrf⟩
    have hv : v = f x := evalProg_det hev hrf
    simp [hv]

/-- Every language `X ∈ InNP` avoiding `lm96Exceptional` yields a set `lmSet X npUnivLang` that is
NOT many-one (Karp–Levin) complete for `NP`. -/
theorem lm96_not_manyOneComplete_of_not_exceptional {X : Lang} (hX : InNP X)
    (hnotE : ¬ lm96Exceptional X) : ¬ IsNPManyOneComplete (lmSet X npUnivLang) := by
  rintro ⟨_, hHard⟩
  rcases hHard (pairAndLang X) (pairAndLang_inNP hX) with ⟨f, ⟨p, cf, kf, hof, hcl, hrun⟩, hred⟩
  let e := encodeProg p
  obtain ⟨n₀, hn₀⟩ := poly_le_two_pow_eventually (cf + 1) kf
  let Nidx := 2 ^ (n₀ + 1)
  have hlen_ge : ∀ m ≥ Nidx, n₀ ≤ (lexWord m).length := by
    intro m hm
    have hlt := lt_two_pow_lexWord_length_succ m
    by_contra hlt'
    have hp : 2 ^ ((lexWord m).length + 1) ≤ Nidx :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hhalt_at : ∀ m ≥ Nidx,
      simRun (natToBits e) (lexWord m) (2 * m + 1) = true :: f (lexWord m) := by
    intro m hm
    have hxlen : n₀ ≤ (lexWord m).length := hlen_ge m hm
    have hbd : cf * ((lexWord m).length + 1) ^ kf ≤ 2 * m + 1 := by
      have h1 := hn₀ (lexWord m).length hxlen
      have h2 := two_pow_lexWord_length_le m
      have h3 : (cf + 1) * ((lexWord m).length + 1) ^ kf =
          cf * ((lexWord m).length + 1) ^ kf + ((lexWord m).length + 1) ^ kf := by ring
      have h4 : 1 ≤ ((lexWord m).length + 1) ^ kf := Nat.one_le_pow _ _ (by omega)
      omega
    rcases RunsIn.mono hbd (hrun (lexWord m)) with ⟨r, hr⟩
    simp [simRun, e, bitsToNat_natToBits, decodeProg_encodeProg, hr]
  have hsim_sound : ∀ x bud, isTrueHead (simRun (natToBits e) x bud) = true →
      (simRun (natToBits e) x bud).tail = f x := simRun_eq_of_poly hrun
  let P0 (m : Nat) : Prop :=
    let v := f (lexWord m); v.isEmpty = true ∨ (isTrueHead v = true ∧ isValidProbe v.tail = false)
  let P1 (m : Nat) : Prop :=
    ∃ z, f (lexWord m) = false :: z ∧ lexIndex z ≤ 2 * m + 2
  let P2 (m : Nat) : Prop :=
    ∃ z, f (lexWord m) = false :: z ∧ 2 * m + 2 < lexIndex z
  let P3 (m : Nat) : Prop :=
    ∃ pr, f (lexWord m) = true :: pr ∧ isValidProbe pr = true ∧ lexIndex pr ≤ 2 * m + 2
  let P4 (m : Nat) : Prop :=
    ∃ pr, f (lexWord m) = true :: pr ∧ isValidProbe pr = true ∧ 2 * m + 2 < lexIndex pr
  have hcover : ∀ m, P0 m ∨ P1 m ∨ P2 m ∨ P3 m ∨ P4 m := by
    intro m; cases hv : f (lexWord m) with
    | nil => exact Or.inl (Or.inl (by simp [hv]))
    | cons b tl =>
        cases b with
        | false =>
            by_cases hle : lexIndex tl ≤ 2 * m + 2
            · exact Or.inr (Or.inl ⟨tl, hv, hle⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨tl, hv, by omega⟩))
        | true =>
            by_cases hvp : isValidProbe tl = true
            · by_cases hle : lexIndex tl ≤ 2 * m + 2
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨tl, hv, hvp, hle⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tl, hv, hvp, by omega⟩)))
            · have hvf : isValidProbe tl = false := by cases h : isValidProbe tl <;> simp_all
              exact Or.inl (Or.inr ⟨by simp [hv, isTrueHead], by simp [hv, hvf]⟩)
  have hdropM : ∀ m, (lexWord (2 * m + 1)).dropLast = lexWord m := fun m => by
    rw [lexWord_two_mul_add_one, List.dropLast_concat]
  rcases five_bucket_unbounded hcover with hB0 | hB1 | hB2 | hB3 | hB4
  · -- Bucket 0: `mkPairStrategy mode0 e` succeeds
    apply hnotE; refine Or.inr (Or.inl ⟨e, ?_⟩)
    have hprod : ∀ m, let mv := mode0 e (charPrefix X (2 * m + 1))
        (mv = 0 → pairProd (mkPairStrategy mode0 e) X m = 1) ∧
        (mv = 2 → pairProd (mkPairStrategy mode0 e) X m = 4 / 3) ∧
        (mv = 0 ∨ mv = 2) := by
      intro m
      rw [mkPairStrategy_pairProd]
      simp only [mode0, charPrefix_length, hdropM]
      by_cases hc : (isTrueHead (simRun (natToBits e) (lexWord m) (2 * m + 1)) &&
          ((simRun (natToBits e) (lexWord m) (2 * m + 1)).tail.isEmpty ||
            (isTrueHead (simRun (natToBits e) (lexWord m) (2 * m + 1)).tail &&
              !isValidProbe (simRun (natToBits e) (lexWord m) (2 * m + 1)).tail.tail))) = true
      · simp only [hc, ↓reduceIte]
        have hhc := Bool.and_eq_true _ _ |>.mp hc
        have hfx := hsim_sound (lexWord m) (2 * m + 1) hhc.1
        have hlmF : lmSet X npUnivLang (f (lexWord m)) = false := by
          have hmal := hhc.2; rw [hfx] at hmal
          cases hv : f (lexWord m) with
          | nil => rfl
          | cons b tl =>
              cases b with
              | false => simp [hv, isTrueHead] at hmal
              | true =>
                  simp only [hv, List.isEmpty_cons, Bool.false_or, isTrueHead, Bool.true_and,
                    List.tail_cons, Bool.not_eq_true'] at hmal
                  simp [lmSet, hmal]
        have hpa : (X (lexWord m ++ [false]) && X (lexWord m ++ [true])) = false := by
          have := hred (lexWord m); rw [hlmF] at this; exact this
        exact ⟨by omega, fun _ => pairModeMult_prod_two hpa, Or.inr trivial⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => pairModeMult_prod_zero _ _ _, by omega, Or.inl trivial⟩
    refine martingaleOfStrategy_succeeds_of_pair_gain (M₀ := 0) (r := 4 / 3) (by norm_num)
      (by simp [mkPairStrategy, RatCode.val])
      (fun m => by
        rcases hprod m with ⟨h0, h2, hm | hm⟩
        · rw [h0 hm]; norm_num
        · rw [h2 hm]; norm_num)
      (fun m _ => by
        rcases hprod m with ⟨h0, h2, hm | hm⟩
        · rw [h0 hm]
        · rw [h2 hm]; norm_num)
      fun M => ?_
    rcases hB0 (max M Nidx) with ⟨m, hm, hp0⟩
    refine ⟨m, by omega, ?_⟩
    have hm2 : mode0 e (charPrefix X (2 * m + 1)) = 2 := by
      have htSim : isTrueHead (true :: f (lexWord m)) = true := rfl
      simp only [mode0, charPrefix_length, hdropM, hhalt_at m (by omega), htSim, List.tail_cons,
        Bool.true_and]
      rcases hp0 with hnil | ⟨ht, hvp⟩
      · simp [hnil]
      · simp [ht, hvp]
    rw [(hprod m).2.1 hm2]
  · -- Bucket 1: `mkPairStrategy mode1 e` succeeds
    apply hnotE; refine Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))
    have hprod : ∀ m, 1 ≤ pairProd (mkPairStrategy mode1 e) X m ∧
        (Nidx ≤ m → P1 m → (4 : ℚ) / 3 ≤ pairProd (mkPairStrategy mode1 e) X m) := by
      intro m
      rw [mkPairStrategy_pairProd]
      simp only [mode1, charPrefix_length, hdropM]
      by_cases hc : (isTrueHead (simRun (natToBits e) (lexWord m) (2 * m + 1)) &&
          !(simRun (natToBits e) (lexWord m) (2 * m + 1)).tail.isEmpty &&
          !isTrueHead (simRun (natToBits e) (lexWord m) (2 * m + 1)).tail) = true
      · simp only [hc, ↓reduceIte]
        have hhc := Bool.and_eq_true _ _ |>.mp hc
        have hhc1 := Bool.and_eq_true _ _ |>.mp hhc.1
        have hfx := hsim_sound (lexWord m) (2 * m + 1) hhc1.1
        rw [hfx]
        have hfz : f (lexWord m) = false :: (f (lexWord m)).tail := by
          cases hv : f (lexWord m) with
          | nil => rw [hfx, hv] at hhc1; simp at hhc1
          | cons b tl =>
              cases b with
              | false => rfl
              | true => rw [hfx, hv] at hhc; simp [isTrueHead] at hhc
        have hpa : (X (lexWord m ++ [false]) && X (lexWord m ++ [true])) = X (f (lexWord m)).tail := by
          have := hred (lexWord m); rw [hfz] at this; exact this
        have href := refMode_spec hpa
        by_cases hle : lexIndex (f (lexWord m)).tail ≤ 2 * m + 2
        · have hge := href.1 hle
          exact ⟨by linarith, fun _ _ => hge⟩
        · have hz0 := href.2 (by omega)
          rw [hz0, pairModeMult_prod_zero]
          refine ⟨le_refl _, fun _ ⟨z, hzeq, hzle⟩ => ?_⟩
          rw [hzeq] at hle; simp at hle; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, pairModeMult_prod_zero]
        refine ⟨le_refl _, fun hN ⟨z, hzeq, _⟩ => ?_⟩
        exfalso; apply hc
        simp [hhalt_at m hN, hzeq, isTrueHead]
    refine martingaleOfStrategy_succeeds_of_pair_gain (M₀ := 0) (r := 4 / 3) (by norm_num)
      (by simp [mkPairStrategy, RatCode.val])
      (fun m => lt_of_lt_of_le (by norm_num) (hprod m).1)
      (fun m _ => (hprod m).1) fun M => ?_
    rcases hB1 (max M Nidx) with ⟨m, hm, hp1⟩
    exact ⟨m, by omega, (hprod m).2 (by omega) hp1⟩
  · -- Bucket 2: `stratM2 e` succeeds
    apply hnotE; refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩)))
    have hscan : ∀ k t, t ≤ k →
        let acc := iterLoop scanM2Step (pairWord (natToBits e) (charPrefix X k)) t [false, false]
        (isTrueHead acc = true → acc = [true, X (lexWord k)]) ∧
        ((∃ j < t, 2 * j + 2 < k ∧
          isTrueHead (simRun (natToBits e) (lexWord j) k) = true ∧
          (simRun (natToBits e) (lexWord j) k).tail = false :: lexWord k) →
          acc = [true, X (lexWord k)]) := by
      intro k t ht; induction t with
      | zero => exact ⟨by simp [isTrueHead], fun ⟨_, hj, _⟩ => by omega⟩
      | succ t ih =>
          rcases ih (by omega) with ⟨hS1, hS2⟩
          rw [iterLoop_succ]
          generalize iterLoop scanM2Step (pairWord (natToBits e) (charPrefix X k)) t [false, false] = acc
            at hS1 hS2 ⊢
          simp only [scanM2Step, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits,
            charPrefix_length]
          cases hf : isTrueHead acc with
          | true => simp [hS1 hf]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hlt : 2 * t + 2 < k
              · simp only [hlt, ↓reduceIte]
                by_cases hhit : (isTrueHead (simRun (natToBits e) (lexWord t) k) &&
                    ((simRun (natToBits e) (lexWord t) k).tail == false :: lexWord k)) = true
                · simp only [hhit, ↓reduceIte]
                  have hh := Bool.and_eq_true _ _ |>.mp hhit
                  have hfx := hsim_sound (lexWord t) k hh.1
                  have hfz : f (lexWord t) = false :: lexWord k := by
                    rw [← hfx]; exact beq_iff_eq.mp hh.2
                  have hpa : (X (lexWord t ++ [false]) && X (lexWord t ++ [true])) = X (lexWord k) := by
                    have := hred (lexWord t); rw [hfz] at this; exact this
                  have hg1 := charPrefix_getElem? X (show 2 * t + 1 < k by omega)
                  have hg2 := charPrefix_getElem? X hlt
                  rw [lexWord_two_mul_add_one] at hg1; rw [lexWord_two_mul_add_two] at hg2
                  simp only [evalBinOp, bitsToNat_natToBits, hg1, hg2, isTrueHead_singleton, hpa]
                  exact ⟨fun _ => trivial, fun _ => trivial⟩
                · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨by simp [isTrueHead], fun ⟨j, hjt, hjlt, hsh, hst⟩ => ?_⟩
                  by_cases hjt' : j < t
                  · have := hS2 ⟨j, hjt', hjlt, hsh, hst⟩; rw [this] at hf; simp [isTrueHead] at hf
                  · have hjeq : j = t := by omega
                    subst hjeq; exfalso; apply hhit; simp [hsh, hst]
              · simp only [hlt, ↓reduceIte]
                refine ⟨by simp [isTrueHead], fun ⟨j, hjt, hjlt, hsh, hst⟩ => ?_⟩
                by_cases hjt' : j < t
                · have := hS2 ⟨j, hjt', hjlt, hsh, hst⟩; rw [this] at hf; simp [isTrueHead] at hf
                · omega
    have hmult : ∀ k, (stratM2 e).mult (charPrefix X k) (X (lexWord k)) =
        if isTrueHead (iterLoop scanM2Step (pairWord (natToBits e) (charPrefix X k)) k [false, false]) then
          ⟨2, 0⟩ else ⟨1, 0⟩ := by
      intro k; simp only [stratM2, charPrefix_length]
      by_cases hh : isTrueHead (iterLoop scanM2Step (pairWord (natToBits e) (charPrefix X k)) k [false, false]) = true
      · simp only [(hscan k k (le_refl _)).1 hh, isTrueHead_singleton, ↓reduceIte, List.tail_cons,
          beq_self_eq_true]
      · simp [hh]
    refine martingaleOfStrategy_succeeds_of_step_gain (N₀ := 0) (r := 2) (by norm_num)
      (fun k => by rw [hmult k]; split_ifs <;> simp [RatCode.val])
      (fun k _ => by rw [hmult k]; split_ifs <;> simp [RatCode.val]) fun M => ?_
    rcases hB2 (max M Nidx) with ⟨m, hm, z, hfz, hzgt⟩
    refine ⟨lexIndex z, by omega, ?_⟩
    rw [hmult (lexIndex z)]
    have hsimM : simRun (natToBits e) (lexWord m) (lexIndex z) = true :: f (lexWord m) := by
      have h1 := hhalt_at m (by omega)
      unfold simRun at h1 ⊢
      simp only [e, bitsToNat_natToBits, decodeProg_encodeProg] at h1 ⊢
      rcases hev : evalProg (2 * m + 1) emptyOracle [lexWord m] p with _ | ⟨v, r⟩
      · simp [hev] at h1
      · simp only [hev, List.cons.injEq, true_and] at h1
        rw [evalProg_fuel_mono (by omega : 2 * m + 1 ≤ lexIndex z) hev, h1]
    have hacc := (hscan (lexIndex z) (lexIndex z) (le_refl _)).2
      ⟨m, by omega, hzgt, by simp [hsimM, isTrueHead], by simp [hsimM, hfz, lexWord_lexIndex]⟩
    rw [hacc]; simp [isTrueHead, RatCode.val]
  · -- Bucket 3: `mkPairStrategy mode3 e` succeeds
    apply hnotE; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩))))
    have hnpu_eq : ∀ m pr, isValidProbe pr = true → lexIndex pr ≤ 2 * m + 2 →
        evalNPUnivBounded (fstWord pr) (charPrefix X (2 * m + 1)) = npUnivLang (fstWord pr) := by
      intro m pr hvp hle
      apply evalNPUnivBounded_eq
      rcases (isValidProbe_iff pr).mp hvp with ⟨u, i, rfl, _⟩
      simp only [probeStr, fstWord_pairWord, charPrefix_length]
      have hlen1 : (pairWord u (unary i)).length ≤ (lexWord m ++ [true]).length :=
        length_le_of_lexIndex_le (by simpa [probeStr, lexIndex_append_true, lexIndex_lexWord] using hle)
      have hu : u.length + 1 ≤ (lexWord m).length := by
        simp only [pairWord_length, unary_length, List.length_append, List.length_singleton] at hlen1
        omega
      have h1 : 2 ^ (u.length + 1) ≤ 2 ^ (lexWord m).length := Nat.pow_le_pow_right (by decide) hu
      have h2 := two_pow_lexWord_length_le m
      omega
    have hprod : ∀ m, 1 ≤ pairProd (mkPairStrategy mode3 e) X m ∧
        (Nidx ≤ m → P3 m → (4 : ℚ) / 3 ≤ pairProd (mkPairStrategy mode3 e) X m) := by
      intro m
      rw [mkPairStrategy_pairProd]
      simp only [mode3, charPrefix_length, hdropM]
      by_cases hc : (isTrueHead (simRun (natToBits e) (lexWord m) (2 * m + 1)) &&
          !(simRun (natToBits e) (lexWord m) (2 * m + 1)).tail.isEmpty &&
          isTrueHead (simRun (natToBits e) (lexWord m) (2 * m + 1)).tail &&
          isValidProbe (simRun (natToBits e) (lexWord m) (2 * m + 1)).tail.tail &&
          decide (lexIndex (simRun (natToBits e) (lexWord m) (2 * m + 1)).tail.tail ≤ 2 * m + 1 + 1)) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨hsh, hne⟩, hth⟩, hvp⟩, hle⟩
        have hfx := hsim_sound (lexWord m) (2 * m + 1) hsh
        rw [hfx] at hne hth hvp hle ⊢
        have hfp : f (lexWord m) = true :: (f (lexWord m)).tail := by
          cases hv : f (lexWord m) with
          | nil => rw [hv] at hne; simp at hne
          | cons b tl =>
              cases b with
              | false => rw [hv] at hth; simp [isTrueHead] at hth
              | true => rfl
        have hpa : (X (lexWord m ++ [false]) && X (lexWord m ++ [true])) =
            (X (f (lexWord m)).tail || npUnivLang (fstWord (f (lexWord m)).tail)) := by
          have := hred (lexWord m); rw [hfp] at this; simpa [pairAndLang, lmSet, hvp] using this
        have hle2 : lexIndex (f (lexWord m)).tail ≤ 2 * m + 2 := by omega
        rw [hnpu_eq m (f (lexWord m)).tail hvp hle2]
        cases hS : npUnivLang (fstWord (f (lexWord m)).tail) with
        | true =>
            simp only [↓reduceIte]; rw [hS, Bool.or_true] at hpa
            rw [pairModeMult_prod_one hpa]; exact ⟨by norm_num, fun _ _ => by norm_num⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [hS, Bool.or_false] at hpa
            have hge := (refMode_spec hpa).1 hle2
            exact ⟨by linarith, fun _ _ => hge⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, pairModeMult_prod_zero]
        refine ⟨le_refl _, fun hN ⟨pr, hpeq, hvp, hle⟩ => ?_⟩
        exfalso; apply hc
        have htSim : isTrueHead (true :: true :: pr) = true := rfl
        have htPr : isTrueHead (true :: pr) = true := rfl
        simp [hhalt_at m hN, hpeq, hvp, htSim, htPr]; omega
    refine martingaleOfStrategy_succeeds_of_pair_gain (M₀ := 0) (r := 4 / 3) (by norm_num)
      (by simp [mkPairStrategy, RatCode.val])
      (fun m => lt_of_lt_of_le (by norm_num) (hprod m).1)
      (fun m _ => (hprod m).1) fun M => ?_
    rcases hB3 (max M Nidx) with ⟨m, hm, hp3⟩
    exact ⟨m, by omega, (hprod m).2 (by omega) hp3⟩
  · -- Bucket 4: split into 4a (infinitely many `pairAndLang X = false`) vs 4b (cofinitely `true`)
    by_cases h4a : ∀ M, ∃ m ≥ M, P4 m ∧ pairAndLang X (lexWord m) = false
    · -- Bucket 4a: `stratM4a e` succeeds
      apply hnotE; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ?_⟩)))))
      have hscan : ∀ k t, t ≤ k → isValidProbe (lexWord k) = true →
          let acc := iterLoop scanM4aStep (pairWord (natToBits e) (charPrefix X k)) t [false]
          (isTrueHead acc = true → X (lexWord k) = false) ∧
          ((∃ j < t, 2 * j + 2 < k ∧
            isTrueHead (simRun (natToBits e) (lexWord j) k) = true ∧
            (simRun (natToBits e) (lexWord j) k).tail = true :: lexWord k ∧
            pairAndLang X (lexWord j) = false) → isTrueHead acc = true) := by
        intro k t ht hvp; induction t with
        | zero => exact ⟨by simp [isTrueHead], fun ⟨_, hj, _⟩ => by omega⟩
        | succ t ih =>
            rcases ih (by omega) with ⟨hS1, hS2⟩
            rw [iterLoop_succ]
            generalize iterLoop scanM4aStep (pairWord (natToBits e) (charPrefix X k)) t [false] = acc
              at hS1 hS2 ⊢
            simp only [scanM4aStep, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits,
              charPrefix_length]
            cases hf : isTrueHead acc with
            | true => exact ⟨fun _ => hS1 hf, fun _ => hf⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hlt : 2 * t + 2 < k
                · simp only [hlt, ↓reduceIte]
                  have hg1 := charPrefix_getElem? X (show 2 * t + 1 < k by omega)
                  have hg2 := charPrefix_getElem? X hlt
                  rw [lexWord_two_mul_add_one] at hg1; rw [lexWord_two_mul_add_two] at hg2
                  simp only [evalBinOp, bitsToNat_natToBits, hg1, hg2, isTrueHead_singleton]
                  by_cases hhit : (isTrueHead (simRun (natToBits e) (lexWord t) k) &&
                      ((simRun (natToBits e) (lexWord t) k).tail == true :: lexWord k) &&
                      !(X (lexWord t ++ [false]) && X (lexWord t ++ [true]))) = true
                  · simp only [hhit, ↓reduceIte, isTrueHead_singleton]
                    refine ⟨fun _ => ?_, fun _ => trivial⟩
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hhit
                    have hfx := hsim_sound (lexWord t) k hhit.1.1
                    have hfp : f (lexWord t) = true :: lexWord k := by rw [← hfx]; exact hhit.1.2
                    have hpa := hred (lexWord t)
                    rw [hfp, pairAndLang, hhit.2] at hpa
                    simp only [lmSet, hvp, ↓reduceIte] at hpa
                    cases hXk : X (lexWord k) <;> simp [hXk] at hpa ⊢
                  · simp only [hhit, Bool.false_eq_true, ↓reduceIte, isTrueHead_singleton]
                    refine ⟨by simp, fun ⟨j, hjt, hjlt, hsh, hst, hpaF⟩ => ?_⟩
                    by_cases hjt' : j < t
                    · have := hS2 ⟨j, hjt', hjlt, hsh, hst, hpaF⟩; rw [hf] at this; exact absurd this (by decide)
                    · have hjeq : j = t := by omega
                      subst hjeq; exfalso; apply hhit
                      simp only [hsh, hst, beq_self_eq_true, Bool.true_and, Bool.not_eq_true']
                      exact hpaF
                · simp only [hlt, ↓reduceIte, isTrueHead_singleton]
                  refine ⟨by simp, fun ⟨j, hjt, hjlt, hsh, hst, hpaF⟩ => ?_⟩
                  by_cases hjt' : j < t
                  · have := hS2 ⟨j, hjt', hjlt, hsh, hst, hpaF⟩; rw [hf] at this; exact absurd this (by decide)
                  · omega
      have hmult : ∀ k, (stratM4a e).mult (charPrefix X k) (X (lexWord k)) =
          if isValidProbe (lexWord k) &&
              isTrueHead (iterLoop scanM4aStep (pairWord (natToBits e) (charPrefix X k)) k [false]) then
            ⟨2, 0⟩ else ⟨1, 0⟩ := by
        intro k; simp only [stratM4a, charPrefix_length]
        by_cases hc : (isValidProbe (lexWord k) &&
            isTrueHead (iterLoop scanM4aStep (pairWord (natToBits e) (charPrefix X k)) k [false])) = true
        · simp only [hc, ↓reduceIte]
          have hhc := Bool.and_eq_true _ _ |>.mp hc
          have hXf := (hscan k k (le_refl _) hhc.1).1 hhc.2
          simp [hXf]
        · simp [hc]
      refine martingaleOfStrategy_succeeds_of_step_gain (N₀ := 0) (r := 2) (by norm_num)
        (fun k => by rw [hmult k]; split_ifs <;> simp [RatCode.val])
        (fun k _ => by rw [hmult k]; split_ifs <;> simp [RatCode.val]) fun M => ?_
      rcases h4a (max M Nidx) with ⟨m, hm, ⟨pr, hfp, hvp, hpgt⟩, hpaF⟩
      refine ⟨lexIndex pr, by omega, ?_⟩
      rw [hmult (lexIndex pr), lexWord_lexIndex]
      have hsimM : simRun (natToBits e) (lexWord m) (lexIndex pr) = true :: f (lexWord m) := by
        have h1 := hhalt_at m (by omega)
        unfold simRun at h1 ⊢
        simp only [e, bitsToNat_natToBits, decodeProg_encodeProg] at h1 ⊢
        rcases hev : evalProg (2 * m + 1) emptyOracle [lexWord m] p with _ | ⟨v, r⟩
        · simp [hev] at h1
        · simp only [hev, List.cons.injEq, true_and] at h1
          rw [evalProg_fuel_mono (by omega : 2 * m + 1 ≤ lexIndex pr) hev, h1]
      have hhit := (hscan (lexIndex pr) (lexIndex pr) (le_refl _) (by simpa using hvp)).2
        ⟨m, by omega, hpgt, by simp [hsimM, isTrueHead], by simp [hsimM, hfp, lexWord_lexIndex], hpaF⟩
      simp [hvp, hhit, RatCode.val]
    · -- Bucket 4b: `mkPairStrategy mode4b e` succeeds
      apply hnotE; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, ?_⟩)))))
      push Not at h4a
      rcases h4a with ⟨M₁, hM₁⟩
      let M₀ := max M₁ Nidx
      have hpos : ∀ m, 0 < pairProd (mkPairStrategy mode4b e) X m := by
        intro m; rw [mkPairStrategy_pairProd]; simp only [mode4b, charPrefix_length, hdropM]
        split_ifs
        · exact pairModeMult_prod_five_pos _ _ _
        · rw [pairModeMult_prod_zero]; norm_num
      have hge : ∀ m ≥ M₀, 1 ≤ pairProd (mkPairStrategy mode4b e) X m ∧
          (P4 m → (9 : ℚ) / 4 ≤ pairProd (mkPairStrategy mode4b e) X m) := by
        intro m hm
        rw [mkPairStrategy_pairProd]; simp only [mode4b, charPrefix_length, hdropM]
        have hsim := hhalt_at m (by omega)
        have htSim : isTrueHead (true :: f (lexWord m)) = true := rfl
        simp only [hsim, htSim, List.tail_cons, Bool.true_and]
        by_cases hc : (!(f (lexWord m)).isEmpty && isTrueHead (f (lexWord m)) &&
            isValidProbe (f (lexWord m)).tail && decide (2 * m + 1 + 1 < lexIndex (f (lexWord m)).tail)) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨hne, hth⟩, hvp⟩, hgt⟩
          have hp4 : P4 m := by
            cases hv : f (lexWord m) with
            | nil => rw [hv] at hne; simp at hne
            | cons b tl =>
                cases b with
                | false => rw [hv] at hth; simp [isTrueHead] at hth
                | true => exact ⟨tl, hv, by simpa [hv] using hvp, by simpa [hv] using hgt⟩
          have hpaT : (X (lexWord m ++ [false]) && X (lexWord m ++ [true])) = true := by
            have := hM₁ m (by omega) hp4
            cases h : pairAndLang X (lexWord m) <;> simp_all [pairAndLang]
          rw [pairModeMult_prod_five_tt hpaT]
          exact ⟨by norm_num, fun _ => le_refl _⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, pairModeMult_prod_zero]
          refine ⟨le_refl _, fun ⟨pr, hpeq, hvp, hgt⟩ => ?_⟩
          exfalso; apply hc; simp [hpeq, hvp, isTrueHead]; omega
      refine martingaleOfStrategy_succeeds_of_pair_gain (M₀ := M₀) (r := 9 / 4) (by norm_num)
        (by simp [mkPairStrategy, RatCode.val]) hpos (fun m hm => (hge m hm).1) fun M => ?_
      rcases hB4 (max M M₀) with ⟨m, hm, hp4⟩
      exact ⟨m, by omega, (hge m (by omega)).2 hp4⟩

/-- **Lutz–Mayordomo (1996) Main Theorem (`μ_p(NP) ≠ 0 ⇒` Cook-complete `≠` Karp–Levin-complete):**
If `NP` does not have Lutz `p`-measure zero (`¬ HasPMeasureZero InNP`), then there exists a
language `H ∈ InNP` that is polynomial-time truth-table complete (hence Cook/Turing complete) for
`NP`, yet NOT polynomial-time many-one (Karp–Levin) complete for `NP`. -/
theorem lm96_cook_ne_karp_under_np_not_small (hNP : ¬ HasPMeasureZero InNP) :
    ∃ H : Lang, InNP H ∧ IsNPTruthTableComplete H ∧ IsNPCookComplete H ∧
      ¬ IsNPManyOneComplete H := by
  have hex : ∃ X : Lang, InNP X ∧ ¬ lm96Exceptional X := by
    by_contra h
    push Not at h
    exact hNP (hasPMeasureZero_subset h hasPMeasureZero_lm96_exceptional)
  rcases hex with ⟨X, hX, hnotE⟩
  have hAvoid : ∃ N₀ : Nat, ∀ x : Word, N₀ ≤ x.length →
      ∃ i < 2 * x.length + 2, X (probeStr x i) = false := by
    have hnotAll : ¬ ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧
        ∀ i < 2 * x.length + 2, X (probeStr x i) = true := fun h => hnotE (Or.inl h)
    push Not at hnotAll
    rcases hnotAll with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun x hx => ?_⟩
    rcases hN₀ x hx with ⟨i, hi, hne⟩
    exact ⟨i, hi, by cases h : X (probeStr x i) <;> simp_all⟩
  have hTT_univ : PolyTTRed npUnivLang (lmSet X npUnivLang) := lmSet_tt_hard_of_non_all_in hAvoid
  have hTT_comp : IsNPTruthTableComplete (lmSet X npUnivLang) :=
    ⟨lmSet_inNP hX npUnivLang_inNP, fun L hL =>
      PolyManyOneRed_trans_PolyTTRed (npUnivLang_manyOneHard L hL) hTT_univ⟩
  exact ⟨lmSet X npUnivLang, hTT_comp.1, hTT_comp, hTT_comp.toCook,
    lm96_not_manyOneComplete_of_not_exceptional hX hnotE⟩

end PNP.LM96CookVsKarpSeparationCore
