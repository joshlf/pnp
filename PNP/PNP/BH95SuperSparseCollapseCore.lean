/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH95LowDensityAndLogAdviceCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Hermo (1995) Collapse Core: `NP ⊆ P / O(log n) ⇒ P = NP` and `DTIME(2^{a(n)} · poly)`

This module formalizes the three flagship collapse theorems of Harry Buhrman and Montserrat Hermo,
*"On the sparse set conjecture for sets with low density"*, *12th Annual Symposium on Theoretical
Aspects of Computer Science (STACS '95)*, LNCS **900**, pp. 609–618, 1995
(`doi:10.1007/3-540-59042-0_109`):

1. **Exact-Length Self-Reducibility & Deterministic Witness Verification (`restrictFormulaWord`,
   `satSearchWithAdvice`, `satVerifyWithAdvice`):**
   - Implements single-pass variable-0 restriction `restrictFormulaWord b` on `encodeFormula f`
     via a 7-state finite-state word transducer (`CorePolyTimeFn`), proving
     `restrictFormulaWord b (encodeFormula f) = encodeFormula (f.restrict b)`.
   - Pads every self-reduction query back to the exact original bit-length `x.length` via
     `YapThirdLevelCollapseCore.padSatFormula`, so one single advice string `a = adv x.length`
     answers all `m` prefix-search queries simultaneously with zero polynomial blowup in the
     advice-length argument.
   - Deterministically verifies the recovered assignment against `evalFormulaWord x σ`, ensuring
     unconditional soundness (zero false positives for any candidate advice) and exact completeness
     under the true advice string.
2. **Scaled Advice Enumeration Engine (`bh95_sat_in_advice_implies_dtime`):**
   - Enumerates all `2^{b(n) + 1} - 1` binary advice strings of length `≤ b(n)` via the
     bijective length-lexicographic successor `nextWordLex` inside a single `WordProg` using
     iterated doubling (`2^{b(n) + 1}` fuel) and polynomial per-candidate verification, proving
     `SAT ∈ P / b(n) ⇒ SAT ∈ DTIME(2^{b(n)} · poly(n))` for every unary-poly-computable `b`.
3. **Flagship Theorem 1 (`bh95_np_in_p_log_implies_p_eq_np`):**
   - Specializes `bh95_sat_in_advice_implies_dtime` to `b(n) = c · log₂(n + 2) + d`, where
     `2^{b(n)} ≤ 2^d · (n + 2)^c` is polynomial, proving `SAT ∈ P / O(log n) ⇒ SAT ∈ P` and
     (via Cook–Levin `inBM_NP_cookLevin_reduction`) `NP ⊆ P / O(log n) ⇒ P = NP`.
4. **Flagship Theorem 2 (`bh95_np_turing_super_sparse_implies_p_eq_np`):**
   - Combines super-sparse table compression (`bh95_super_sparse_turing_to_log_advice`) with
     Flagship Theorem 1: for every doubly-exponential tally set `S ⊆ {1^{2^{2^k}}}`,
     `SAT ≤_T^p S` (and hence `NP ≤_T^p S`, `≤_d^p`, `≤_c^p`, `≤_m^p`) forces `P = NP`.
5. **Flagship Theorem 3 (`bh95_polylog_density_subexp_collapse`):**
   - Establishes the full advice-density time-complexity dichotomy: `O(log n)` advice /
     super-sparse sets yield `P = NP`, `O(log^k n)` advice / `O(log^k n)`-bit-compressible sets
     yield `NP ⊆ DTIME(2^{O(log^k n)})` (quasi-polynomial time), and `O(n^{1/2})` advice yields
     subexponential time `SAT ∈ DTIME(2^{O(n^{1/2})} · poly(n))`.
-/

set_option autoImplicit false

namespace PNP.BH95SuperSparseCollapseCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le
    WordExpr evalExpr evalLoop evalExpr_mono evalExpr_ge_rem evalExpr_length_le
    evalExpr_rem_le evalExpr_closed1 IsClosed isClosed_mono PolyWitness)
open PNP.HeytingFPBinaryBridge
  (IsCoreWordExpr CorePolyWitness CorePolyTimeFn core_id core_const core_comp core_pair
    core_fst core_snd core_fst_of core_snd_of core_ite core_iteBool core_eq core_consBit
    core_consBit_of core_headBit core_tailW core_tailW_of core_isNil core_isNil_of
    core_append core_polyBudget core_loopBits_bounded core_unaryLenMul)
open PNP.PolyTimeTransducerBridge (inBM_NP_cookLevin_reduction)
open PNP.OgiwaraWatanabeLeftSetCore
  (leadingTrues core_leadingTrues bvSucc wordToNat_bvSucc core_bvSucc wordToNat_lt_two_pow)
open PNP.ImpagliazzoFiveWorldsCore
  (dropUnary dropUnary_eq core_dropUnary takeUnary takeUnary_eq core_takeUnary
    unaryLe unaryLe_eq core_unaryLe revWord revWord_eq core_revWord
    core_unaryPolyPlusOne core_unaryId core_zeroRep core_log2)
open PNP.YapThirdLevelCollapseCore
  (wordToNat wordToNat_testBit evalFormulaWord core_evalFormulaWord evalFormulaWord_encodeFormula
    evalFormulaWord_of_satWord_false padSatFormula core_padSatFormula
    padSatFormula_encodeFormula_spec core_headD_false)
open PNP.BH95LowDensityAndLogAdviceCore

/-! ## Section 1: Single-Pass Variable-0 Restriction (`restrictFormulaWord`) -/

/-- State encoding for the 7-state single-pass variable-0 restriction transducer:
`[]` = header (`0`), `[true]` = boundary (`1`), `11` = after `0` (`2`), `111` = after `1` (`3`),
`1^4` = after `11` (`4`), `1^5` = after `111` (`5`), `1^6` = copying shifted variable unary (`6`). -/
def restrictStateStep (b : Bool) (bit : Bool) (acc : Word) : Word :=
  let st := fstWord acc
  let rev := sndWord acc
  if st == [] then
    if bit then pairWord [] (true :: rev)
    else pairWord [true] (false :: rev)
  else if st == [true] then
    if bit then pairWord [true, true, true] rev
    else pairWord [true, true] rev
  else if st == [true, true] then
    if bit then pairWord [true] (true :: false :: rev)
    else pairWord [true] (false :: false :: rev)
  else if st == [true, true, true] then
    if bit then pairWord [true, true, true, true] rev
    else pairWord [true] (false :: true :: rev)
  else if st == [true, true, true, true] then
    if bit then pairWord [true, true, true, true, true] rev
    else pairWord [true] rev
  else if st == [true, true, true, true, true] then
    if bit then pairWord [true, true, true, true, true, true] (true :: true :: true :: rev)
    else if b then pairWord [true] (false :: false :: true :: false :: rev)
    else pairWord [true] (false :: false :: rev)
  else
    if bit then pairWord [true, true, true, true, true, true] (true :: rev)
    else pairWord [true] (false :: rev)

/-- Single-pass word-level variable-0 restriction matching `Formula.restrict b` on
`encodeFormula f` (dropping the leading unary arity `true` bit and restricting every `.var`). -/
def restrictFormulaWord (b : Bool) (φ : Word) : Word :=
  revWord (sndWord (φ.tail.foldl (fun acc bit => restrictStateStep b bit acc) (pairWord [] [])))

private theorem restrict_header_fold (b : Bool) :
    ∀ (n : Nat) (rev : Word),
      (unary n).foldl (fun acc bit => restrictStateStep b bit acc) (pairWord [] rev) =
        pairWord [true] ((unary n).reverse ++ rev)
  | 0, rev => by
      simp [unary, restrictStateStep, fstWord_pairWord, sndWord_pairWord]
  | n + 1, rev => by
      simp only [unary, List.replicate_succ, List.cons_append, List.foldl_cons]
      have h1 : restrictStateStep b true (pairWord [] rev) = pairWord [] (true :: rev) := by
        simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
      rw [h1]
      have ih := restrict_header_fold b n (true :: rev)
      simpa [unary, List.reverse_cons, List.append_assoc] using ih

private theorem restrict_unary_fold (b : Bool) :
    ∀ (j : Nat) (rev : Word),
      (unary j).foldl (fun acc bit => restrictStateStep b bit acc)
        (pairWord [true, true, true, true, true, true] rev) =
        pairWord [true] ((unary j).reverse ++ rev)
  | 0, rev => by
      simp [unary, restrictStateStep, fstWord_pairWord, sndWord_pairWord]
  | j + 1, rev => by
      simp only [unary, List.replicate_succ, List.cons_append, List.foldl_cons]
      have h1 : restrictStateStep b true (pairWord [true, true, true, true, true, true] rev) =
          pairWord [true, true, true, true, true, true] (true :: rev) := by
        simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
      rw [h1]
      have ih := restrict_unary_fold b j (true :: rev)
      simpa [unary, List.reverse_cons, List.append_assoc] using ih

private theorem restrict_body_fold (b : Bool) :
    ∀ {n : Nat} (f : Formula (n + 1)) (rev : Word),
      (encodeBody f).foldl (fun acc bit => restrictStateStep b bit acc) (pairWord [true] rev) =
        pairWord [true] ((encodeBody (f.restrict b)).reverse ++ rev) := by
  intro n f
  induction f with
  | falsum =>
      intro rev
      simp [encodeBody, Formula.restrict, restrictStateStep, fstWord_pairWord, sndWord_pairWord]
  | neg g ih =>
      intro rev
      simp only [encodeBody, Formula.restrict, List.cons_append, List.nil_append, List.foldl_cons]
      have h1 : restrictStateStep b false (pairWord [true] rev) =
          pairWord [true, true] rev := by
        simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
      have h2 : restrictStateStep b true (pairWord [true, true] rev) =
          pairWord [true] (true :: false :: rev) := by
        simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
      rw [h1, h2, ih (true :: false :: rev)]
      simp [List.append_assoc]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rev
      simp only [encodeBody, Formula.restrict, List.cons_append, List.nil_append,
        List.foldl_cons, List.foldl_append]
      have h1 : restrictStateStep b true (pairWord [true] rev) =
          pairWord [true, true, true] rev := by
        simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
      have h2 : restrictStateStep b false (pairWord [true, true, true] rev) =
          pairWord [true] (false :: true :: rev) := by
        simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
      rw [h1, h2, ih₁, ih₂]
      simp [List.reverse_append, List.append_assoc]
  | var i =>
      intro rev
      refine Fin.cases ?_ (fun j => ?_) i
      · cases b <;>
          simp [encodeBody, Formula.restrict, unary, restrictStateStep, fstWord_pairWord,
            sndWord_pairWord]
      · simp only [encodeBody, Formula.restrict, Fin.cases_succ, Fin.val_succ, unary,
          List.replicate_succ, List.cons_append, List.nil_append, List.foldl_cons]
        have h1 : restrictStateStep b true (pairWord [true] rev) =
            pairWord [true, true, true] rev := by
          simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
        have h2 : restrictStateStep b true (pairWord [true, true, true] rev) =
            pairWord [true, true, true, true] rev := by
          simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
        have h3 : restrictStateStep b true (pairWord [true, true, true, true] rev) =
            pairWord [true, true, true, true, true] rev := by
          simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
        have h4 : restrictStateStep b true (pairWord [true, true, true, true, true] rev) =
            pairWord [true, true, true, true, true, true] (true :: true :: true :: rev) := by
          simp [restrictStateStep, fstWord_pairWord, sndWord_pairWord]
        rw [h1, h2, h3, h4]
        have hu := restrict_unary_fold b j.val (true :: true :: true :: rev)
        simpa [unary, List.reverse_append, List.append_assoc] using hu

/-- Exact functional correctness of `restrictFormulaWord`: on any `encodeFormula f` with
`f : Formula (n + 1)`, `restrictFormulaWord b (encodeFormula f) = encodeFormula (f.restrict b)`. -/
theorem restrictFormulaWord_encodeFormula {n : Nat} (f : Formula (n + 1)) (b : Bool) :
    restrictFormulaWord b (encodeFormula f) = encodeFormula (f.restrict b) := by
  unfold restrictFormulaWord encodeFormula
  have htl : (unary (n + 1) ++ encodeBody f).tail = unary n ++ encodeBody f := by
    simp [unary, List.replicate_succ]
  rw [htl, List.foldl_append, restrict_header_fold b n [], List.append_nil,
    restrict_body_fold b f _, sndWord_pairWord, revWord_eq, List.reverse_append,
    List.reverse_reverse, List.reverse_reverse]

/-- `restrictFormulaWord b` lies in `CorePolyTimeFn`. -/
theorem core_restrictFormulaWord (b : Bool) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => restrictFormulaWord b (f u)) := by
  obtain ⟨c, k, hlen⟩ := polyWordFn_length_bound ((polyWordFn_iff_corePolyTimeFn _).mpr hf)
  have hstepC : CorePolyTimeFn (fun p =>
      restrictStateStep b ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hbit := core_headD_false core_fst
    have hacc := core_fst_of core_snd
    have hst := core_fst_of hacc
    have hrev := core_snd_of hacc
    have h0 := core_iteBool hbit
      (core_pair (core_const []) (core_consBit_of hrev true))
      (core_pair (core_const [true]) (core_consBit_of hrev false))
    have h1 := core_iteBool hbit
      (core_pair (core_const [true, true, true]) hrev)
      (core_pair (core_const [true, true]) hrev)
    have h2 := core_iteBool hbit
      (core_pair (core_const [true]) (core_consBit_of (core_consBit_of hrev false) true))
      (core_pair (core_const [true]) (core_consBit_of (core_consBit_of hrev false) false))
    have h3 := core_iteBool hbit
      (core_pair (core_const [true, true, true, true]) hrev)
      (core_pair (core_const [true]) (core_consBit_of (core_consBit_of hrev true) false))
    have h4 := core_iteBool hbit
      (core_pair (core_const [true, true, true, true, true]) hrev)
      (core_pair (core_const [true]) hrev)
    have h5false : CorePolyTimeFn (fun p =>
        if b then pairWord [true] (false :: false :: true :: false :: sndWord (fstWord (sndWord p)))
        else pairWord [true] (false :: false :: sndWord (fstWord (sndWord p)))) := by
      cases b
      · exact core_pair (core_const [true]) (core_consBit_of (core_consBit_of hrev false) false)
      · exact core_pair (core_const [true])
          (core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of hrev false) true)
            false) false)
    have h5 := core_iteBool hbit
      (core_pair (core_const [true, true, true, true, true, true])
        (core_consBit_of (core_consBit_of (core_consBit_of hrev true) true) true))
      h5false
    have h6 := core_iteBool hbit
      (core_pair (core_const [true, true, true, true, true, true]) (core_consBit_of hrev true))
      (core_pair (core_const [true]) (core_consBit_of hrev false))
    exact (core_iteBool (core_eq hst (core_const [])) h0
      (core_iteBool (core_eq hst (core_const [true])) h1
        (core_iteBool (core_eq hst (core_const [true, true])) h2
          (core_iteBool (core_eq hst (core_const [true, true, true])) h3
            (core_iteBool (core_eq hst (core_const [true, true, true, true])) h4
              (core_iteBool (core_eq hst (core_const [true, true, true, true, true])) h5 h6)))))).of_eq
      fun _ => rfl
  -- Track remaining input budget so `acc` length is explicitly bounded by `4 * |(f u).tail|`.
  let step2 (bit : Bool) (acc _ : Word) : Word :=
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (restrictStateStep b bit st)
  have hstep2C : CorePolyTimeFn (fun p =>
      step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hbit := core_fst
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hst := core_snd_of hacc
    have hnext := core_comp hstepC (core_pair hbit (core_pair hst (core_const [])))
    exact (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hnext)).of_eq
      fun p => by
        dsimp only [step2]
        simp only [fstWord_pairWord, sndWord_pairWord]
  have hlenStep : ∀ bit st,
      (fstWord st).length ≤ 6 →
      (fstWord (restrictStateStep b bit st)).length ≤ 6 ∧
      (sndWord (restrictStateStep b bit st)).length ≤ (sndWord st).length + 4 ∧
      restrictStateStep b bit st =
        pairWord (fstWord (restrictStateStep b bit st)) (sndWord (restrictStateStep b bit st)) := by
    intro bit st _
    dsimp only [restrictStateStep]
    split_ifs <;> simp [fstWord_pairWord, sndWord_pairWord]
  have htail := core_tailW_of hf
  have hloop := core_loopBits_bounded htail
    (core_pair htail (core_const (pairWord [] []))) hstep2C
    (fun u acc =>
      (fstWord (sndWord acc)).length ≤ 6 ∧
      4 * (fstWord acc).length + (sndWord (sndWord acc)).length ≤ 4 * (f u).tail.length ∧
      acc = pairWord (fstWord acc)
        (pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc))))
    (12 * c + 24) k
    (fun u => ⟨by simp [fstWord_pairWord, sndWord_pairWord],
      by simp [fstWord_pairWord, sndWord_pairWord],
      by simp [fstWord_pairWord, sndWord_pairWord]⟩)
    (fun u bit acc ⟨hst6, hinv, hEq⟩ => by
      have hlenAcc : acc.length ≤ (12 * c + 24) * (u.length + 1) ^ k := by
        rw [hEq, pairWord_length, pairWord_length]
        have h1 : 1 ≤ (u.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hfu := hlen u
        have ht : (f u).tail.length ≤ (f u).length := by cases f u <;> simp
        nlinarith
      refine ⟨hlenAcc, ?_⟩
      dsimp only [step2]
      split_ifs with he
      · exact ⟨hst6, hinv, hEq⟩
      · have hpos : 0 < (fstWord acc).length := by
          cases h : fstWord acc with
          | nil => simp [h] at he
          | cons _ _ => simp
        obtain ⟨hs1, hs2, hs3⟩ := hlenStep bit (sndWord acc) hst6
        refine ⟨?_, ?_, ?_⟩
        · simpa [fstWord_pairWord, sndWord_pairWord] using hs1
        · simp only [fstWord_pairWord, sndWord_pairWord]
          have htl : (fstWord acc).tail.length + 1 = (fstWord acc).length := by
            cases h : fstWord acc with
            | nil => simp [h] at hpos
            | cons _ _ => simp
          omega
        · simp only [fstWord_pairWord, sndWord_pairWord]
          exact congrArg (pairWord (fstWord acc).tail) hs3)
  have hsim : ∀ (xs rem st u : Word), xs.length = rem.length →
      sndWord (xs.foldl (fun a bit => step2 bit a u) (pairWord rem st)) =
        xs.foldl (fun s bit => restrictStateStep b bit s) st := by
    intro xs; induction xs with
    | nil => intro rem st u _; simp [sndWord_pairWord]
    | cons bit xs ih =>
        intro rem st u hlenEq
        cases rem with
        | nil => simp at hlenEq
        | cons _ rem' =>
            rw [List.foldl_cons, List.foldl_cons]
            dsimp only [step2]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons]
            exact ih rem' _ u (by simp at hlenEq; exact hlenEq)
  exact (core_revWord (core_snd_of (core_snd_of hloop))).of_eq fun u => by
    unfold restrictFormulaWord
    rw [hsim (f u).tail (f u).tail (pairWord [] []) u rfl]

/-! ## Section 2: Prefix-Search SAT Witness Recovery and Verification -/

/-- One prefix-self-reduction step using candidate advice `a` and advice decoder `dec`: pads
`restrictFormulaWord true curφ` to `x.length`, queries `dec`, updates `(curφ, revAssign)`. -/
def satSearchStep (dec : Word → Word) (x a acc : Word) : Word :=
  let cur := fstWord acc
  let rev := sndWord acc
  let rTrue := restrictFormulaWord true cur
  let rFalse := restrictFormulaWord false cur
  let q := padSatFormula rTrue (List.replicate x.length true)
  let ans := dec (pairWord q a) == [true]
  let nxt := if ans then rTrue else rFalse
  if unaryLe nxt x then pairWord nxt (ans :: rev) else pairWord [] (ans :: rev)

/-- Prefix-self-reducible SAT witness search using decoder `dec` and candidate advice `a`: runs
`(leadingTrues x).length` restriction steps and reverses the recovered assignment bits. -/
def satSearchWithAdvice (dec : Word → Word) (x a : Word) : Word :=
  let fin := (leadingTrues x).foldl
    (fun acc _ => satSearchStep dec x a acc) (pairWord x [])
  revWord (sndWord fin)

/-- Deterministic witness-verified SAT decision given decoder `dec` and candidate advice `a`:
runs `satSearchWithAdvice dec x a` and verifies the candidate assignment with `evalFormulaWord`. -/
def satVerifyWithAdvice (dec : Word → Word) (x a : Word) : Bool :=
  evalFormulaWord x (satSearchWithAdvice dec x a) == [true]

/-- **Unconditional Soundness:** for ANY decoder `dec`, ANY word `x`, and ANY candidate advice
string `a` (even adversarial or malformed), `satVerifyWithAdvice dec x a = true` implies
`SATCertificate.satWord x = true`. -/
theorem satVerifyWithAdvice_sound (dec : Word → Word) (x a : Word)
    (h : satVerifyWithAdvice dec x a = true) : SATCertificate.satWord x = true := by
  by_contra hne
  have hF : SATCertificate.satWord x = false := Bool.eq_false_iff.mpr hne
  unfold satVerifyWithAdvice at h
  rw [evalFormulaWord_of_satWord_false hF] at h
  simp at h

private theorem leadingTrues_encodeFormula {n : Nat} (f : Formula n) :
    (leadingTrues (encodeFormula f)).length = n := by
  have aux : ∀ (m : Nat) (rest : Word),
      (leadingTrues (unary m ++ rest)).length = m := by
    intro m; induction m with
    | zero => intro rest; simp [unary, leadingTrues]
    | succ m ih =>
        intro rest
        simp only [unary, List.replicate_succ, List.cons_append, leadingTrues, List.length_cons]
        exact congrArg Nat.succ (ih rest)
  exact aux n (encodeBody f)

private theorem satSearch_inv (dec : Word → Word) (x a : Word)
    (hdec : ∀ ψ : Word, ψ.length = x.length → dec (pairWord ψ a) = [SATCertificate.satWord ψ]) :
    ∀ {k : Nat} (g : Formula k) (rev : Word),
      (encodeFormula g).length ≤ x.length →
      Satisfiable g →
      ∃ (gF : Formula 0) (bits : Word),
        bits.length = k ∧
        (List.replicate k true).foldl (fun acc _ => satSearchStep dec x a acc)
          (pairWord (encodeFormula g) rev) = pairWord (encodeFormula gF) (bits.reverse ++ rev) ∧
        g.eval (fun i => bits.getD i.val false) = true := by
  intro k; induction k with
  | zero =>
      intro g rev _ ⟨α, hα⟩
      refine ⟨g, [], rfl, rfl, ?_⟩
      have heq : (fun i : Fin 0 => ([] : Word).getD i.val false) = α := by
        funext i; exact Fin.elim0 i
      simpa only [heq] using hα
  | succ k ih =>
      intro g rev hlen hsat
      rw [List.replicate_succ, List.foldl_cons]
      have hrt : restrictFormulaWord true (encodeFormula g) = encodeFormula (g.restrict true) :=
        restrictFormulaWord_encodeFormula g true
      have hrf : restrictFormulaWord false (encodeFormula g) = encodeFormula (g.restrict false) :=
        restrictFormulaWord_encodeFormula g false
      have hltT : (encodeFormula (g.restrict true)).length < (encodeFormula g).length :=
        encodeFormula_restrict_length_lt g true
      have hltF : (encodeFormula (g.restrict false)).length < (encodeFormula g).length :=
        encodeFormula_restrict_length_lt g false
      have hleT : (encodeFormula (g.restrict true)).length ≤ x.length := by omega
      have hleF : (encodeFormula (g.restrict false)).length ≤ x.length := by omega
      obtain ⟨_, hpadLen, hpadSat⟩ := padSatFormula_encodeFormula_spec (g.restrict true) x.length hleT
      have hqDec : dec (pairWord (padSatFormula (encodeFormula (g.restrict true))
          (List.replicate x.length true)) a) =
          [SATCertificate.satWord (encodeFormula (g.restrict true))] := by
        rw [hdec _ hpadLen, hpadSat]
      by_cases hsT : Satisfiable (g.restrict true)
      · have hsatT : SATCertificate.satWord (encodeFormula (g.restrict true)) = true :=
          (SATCertificate.satWord_encodeFormula_iff _).mpr hsT
        have hstep : satSearchStep dec x a (pairWord (encodeFormula g) rev) =
            pairWord (encodeFormula (g.restrict true)) (true :: rev) := by
          dsimp only [satSearchStep]
          simp only [fstWord_pairWord, sndWord_pairWord, hrt, hqDec, hsatT,
            beq_self_eq_true, ↓reduceIte, unaryLe_eq, decide_eq_true hleT]
        rw [hstep]
        obtain ⟨gF, bits, hblen, hfold, hev⟩ := ih (g.restrict true) (true :: rev) hleT hsT
        refine ⟨gF, true :: bits, by simp [hblen], by simpa [List.reverse_cons, List.append_assoc] using hfold, ?_⟩
        have hfun : (fun i : Fin (k + 1) => (true :: bits).getD i.val false) =
            extend true (fun i : Fin k => bits.getD i.val false) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · simp [extend]
        rw [hfun, ← Formula.eval_restrict]
        exact hev
      · have hsF : Satisfiable (g.restrict false) :=
          ((satisfiable_restrict_iff g).mp hsat).resolve_right hsT
        have hsatT : SATCertificate.satWord (encodeFormula (g.restrict true)) = false := by
          cases h : SATCertificate.satWord (encodeFormula (g.restrict true)) with
          | false => rfl
          | true => exact False.elim (hsT ((SATCertificate.satWord_encodeFormula_iff _).mp h))
        have hstep : satSearchStep dec x a (pairWord (encodeFormula g) rev) =
            pairWord (encodeFormula (g.restrict false)) (false :: rev) := by
          dsimp only [satSearchStep]
          simp only [fstWord_pairWord, sndWord_pairWord, hrt, hrf, hqDec, hsatT,
            show ([false] == [true]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            unaryLe_eq, decide_eq_true hleF]
        rw [hstep]
        obtain ⟨gF, bits, hblen, hfold, hev⟩ := ih (g.restrict false) (false :: rev) hleF hsF
        refine ⟨gF, false :: bits, by simp [hblen], by simpa [List.reverse_cons, List.append_assoc] using hfold, ?_⟩
        have hfun : (fun i : Fin (k + 1) => (false :: bits).getD i.val false) =
            extend false (fun i : Fin k => bits.getD i.val false) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · simp [extend]
        rw [hfun, ← Formula.eval_restrict]
        exact hev

/-- **Exact Completeness:** whenever `dec (pairWord ψ a) = [SATCertificate.satWord ψ]` for all
formulas `ψ` of bit-length `x.length`, `SATCertificate.satWord x = true` implies
`satVerifyWithAdvice dec x a = true`. -/
theorem satVerifyWithAdvice_complete (dec : Word → Word) (x a : Word)
    (hdec : ∀ ψ : Word, ψ.length = x.length → dec (pairWord ψ a) = [SATCertificate.satWord ψ])
    (hsat : SATCertificate.satWord x = true) :
    satVerifyWithAdvice dec x a = true := by
  have hdecF : (decodeFormula x).isSome = true := by
    cases hd : decodeFormula x with
    | none =>
        unfold SATCertificate.satWord at hsat
        simp [hd] at hsat
    | some _ => rfl
  rcases Option.isSome_iff_exists.mp hdecF with ⟨⟨m, f⟩, hmf⟩
  have hxEq : x = encodeFormula f := decodeFormula_sound hmf
  subst hxEq
  have hfSat : Satisfiable f := (SATCertificate.satWord_encodeFormula_iff f).mp hsat
  obtain ⟨gF, bits, _, hfold, hev⟩ := satSearch_inv dec (encodeFormula f) a hdec f [] le_rfl hfSat
  have hfold_const : ∀ (xs : Word) (init : Word) (step : Word → Word),
      xs.foldl (fun s _ => step s) init = (List.replicate xs.length true).foldl (fun s _ => step s) init := by
    intro xs; induction xs with
    | nil => intro init step; rfl
    | cons _ xs ih => intro init step; simp [List.foldl_cons, List.replicate_succ, ih]
  unfold satVerifyWithAdvice satSearchWithAdvice
  dsimp only
  rw [hfold_const, leadingTrues_encodeFormula, hfold, sndWord_pairWord, List.append_nil,
    revWord_eq, List.reverse_reverse]
  rw [evalFormulaWord_encodeFormula f bits (fun i => bits.getD i.val false) (fun _ => rfl), hev]
  rfl

/-- `satVerifyWithAdvice dec` lies in `CorePolyTimeFn` whenever `PolyWordFn dec`. -/
theorem core_satVerifyWithAdvice {dec : Word → Word} (hdec : PolyWordFn dec) :
    CorePolyTimeFn (fun u => [satVerifyWithAdvice dec (fstWord u) (sndWord u)]) := by
  have hdecC : CorePolyTimeFn dec := (polyWordFn_iff_corePolyTimeFn dec).mp hdec
  -- Track `(rem, pairWord cur rev)` so `rev.length + rem.length ≤ |x|` bounds accumulator length.
  let step2 (_ : Bool) (acc u : Word) : Word :=
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (satSearchStep dec (fstWord u) (sndWord u) st)
  have hstep2C : CorePolyTimeFn (fun p =>
      step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hx := core_fst_of hu
    have ha := core_snd_of hu
    have hrem := core_fst_of hacc
    have hst := core_snd_of hacc
    have hcur := core_fst_of hst
    have hrev := core_snd_of hst
    have hrT := core_restrictFormulaWord true hcur
    have hrF := core_restrictFormulaWord false hcur
    have hq := core_padSatFormula hrT (core_unaryId hx)
    have hans := core_eq (core_comp hdecC (core_pair hq ha)) (core_const [true])
    have hnxt := core_iteBool hans hrT hrF
    have hrev' := core_iteBool hans (core_consBit_of hrev true) (core_consBit_of hrev false)
    have hst' := core_iteBool (core_unaryLe hnxt hx) (core_pair hnxt hrev') (core_pair (core_const []) hrev')
    exact (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hst')).of_eq
      fun p => by
        dsimp only [step2, satSearchStep]
        cases (dec (pairWord (padSatFormula (restrictFormulaWord true (fstWord (sndWord (fstWord (sndWord p)))))
          (List.replicate (fstWord (sndWord (sndWord p))).length true)) (sndWord (sndWord (sndWord p)))) == [true]) <;>
          simp
  have hlt := core_leadingTrues core_fst
  have hinit := core_pair hlt (core_pair core_fst (core_const []))
  have hloop := core_loopBits_bounded hlt hinit hstep2C
    (fun u acc =>
      (fstWord (sndWord acc)).length ≤ (fstWord u).length ∧
      (fstWord acc).length + (sndWord (sndWord acc)).length ≤ (fstWord u).length ∧
      acc = pairWord (fstWord acc)
        (pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc))))
    8 1
    (fun u => by
      have hlt_le : (leadingTrues (fstWord u)).length ≤ (fstWord u).length := by
        have aux : ∀ w : Word, (leadingTrues w).length ≤ w.length := by
          intro w; induction w with
          | nil => exact le_rfl
          | cons b bs ih => cases b <;> (simp [leadingTrues]; try omega)
        exact aux (fstWord u)
      refine ⟨by simp [fstWord_pairWord, sndWord_pairWord],
        by simpa [fstWord_pairWord, sndWord_pairWord] using hlt_le,
        by simp [fstWord_pairWord, sndWord_pairWord]⟩)
    (fun u _ acc ⟨hcur, hsum, hEq⟩ => by
      have hfu : (fstWord u).length ≤ u.length := fstWord_length_le u
      have hlenAcc : acc.length ≤ 8 * (u.length + 1) ^ 1 := by
        rw [hEq, pairWord_length, pairWord_length, Nat.pow_one]
        omega
      refine ⟨hlenAcc, ?_⟩
      dsimp only [step2]
      split_ifs with he
      · exact ⟨hcur, hsum, hEq⟩
      · have hpos : 0 < (fstWord acc).length := by
          cases h : fstWord acc with
          | nil => simp [h] at he
          | cons _ _ => simp
        dsimp only [satSearchStep]
        set nxt := if (dec (pairWord (padSatFormula (restrictFormulaWord true (fstWord (sndWord acc)))
            (List.replicate (fstWord u).length true)) (sndWord u)) == [true])
          then restrictFormulaWord true (fstWord (sndWord acc))
          else restrictFormulaWord false (fstWord (sndWord acc))
        have htl : (fstWord acc).tail.length + 1 = (fstWord acc).length := by
          cases h : fstWord acc with
          | nil => simp [h] at hpos
          | cons _ _ => simp
        by_cases hle : unaryLe nxt (fstWord u) = true
        · simp only [hle, ↓reduceIte]
          rw [unaryLe_eq] at hle
          refine ⟨by simpa [fstWord_pairWord, sndWord_pairWord] using of_decide_eq_true hle,
            by simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons]; omega,
            by simp [fstWord_pairWord, sndWord_pairWord]⟩
        · have hleF : unaryLe nxt (fstWord u) = false := Bool.eq_false_iff.mpr hle
          simp only [hleF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp [fstWord_pairWord, sndWord_pairWord],
            by simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons]; omega,
            by simp [fstWord_pairWord, sndWord_pairWord]⟩)
  have hsim : ∀ (xs rem st u : Word), xs.length = rem.length →
      sndWord (xs.foldl (fun a b => step2 b a u) (pairWord rem st)) =
        xs.foldl (fun s _ => satSearchStep dec (fstWord u) (sndWord u) s) st := by
    intro xs; induction xs with
    | nil => intro rem st u _; simp [sndWord_pairWord]
    | cons _ xs ih =>
        intro rem st u hlenEq
        cases rem with
        | nil => simp at hlenEq
        | cons _ rem' =>
            rw [List.foldl_cons, List.foldl_cons]
            dsimp only [step2]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons]
            exact ih rem' _ u (by simp at hlenEq; exact hlenEq)
  have hsearch : CorePolyTimeFn (fun u => satSearchWithAdvice dec (fstWord u) (sndWord u)) :=
    (core_revWord (core_snd_of (core_snd_of hloop))).of_eq fun u => by
      unfold satSearchWithAdvice
      rw [hsim (leadingTrues (fstWord u)) (leadingTrues (fstWord u)) (pairWord (fstWord u) []) u rfl]
  exact core_eq (core_evalFormulaWord core_fst hsearch) (core_const [true])

/-! ## Section 3: Length-Lexicographic Enumeration and `InDTIME(2^{b(n)} · poly)` Engine -/

/-- Bijective length-lexicographic index on binary words: `bijectiveIndex w = (2^|w| - 1) + wordToNat w`. -/
def bijectiveIndex (w : Word) : Nat :=
  (2 ^ w.length - 1) + wordToNat w

/-- Length-lexicographic successor on binary words: increments `w` as an LSB binary counter,
wrapping `1^m` to `0^{m+1}`. -/
def nextWordLex (w : Word) : Word :=
  if allTrue w then false :: List.replicate w.length false else bvSucc w

private theorem wordToNat_replicate_true (m : Nat) :
    wordToNat (List.replicate m true) + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, wordToNat, ↓reduceIte, Nat.pow_succ]
      omega

private theorem wordToNat_replicate_false (m : Nat) :
    wordToNat (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, wordToNat, ih]

private theorem wordToNat_eq_max_iff_allTrue (w : Word) :
    wordToNat w + 1 = 2 ^ w.length ↔ allTrue w = true := by
  rw [allTrue_iff_eq_replicate]
  constructor
  · intro h
    induction w with
    | nil => rfl
    | cons b bs ih =>
        simp only [wordToNat, List.length_cons, Nat.pow_succ] at h
        have hlt := wordToNat_lt_two_pow bs
        cases b
        · simp at h; omega
        · simp only [↓reduceIte] at h
          have hbs : wordToNat bs + 1 = 2 ^ bs.length := by omega
          simpa [List.replicate_succ] using congrArg (List.cons true) (ih hbs)
  · intro hw
    rw [hw, List.length_replicate]
    exact wordToNat_replicate_true w.length

private theorem bvSucc_length (w : Word) : (bvSucc w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [bvSucc, ih]

/-- `nextWordLex` advances `bijectiveIndex` by exactly `1`. -/
theorem bijectiveIndex_nextWordLex (w : Word) :
    bijectiveIndex (nextWordLex w) = bijectiveIndex w + 1 := by
  unfold nextWordLex bijectiveIndex
  by_cases ha : allTrue w = true
  · simp only [ha, ↓reduceIte, List.length_cons, List.length_replicate]
    have hmax := (wordToNat_eq_max_iff_allTrue w).mpr ha
    have hz : wordToNat (false :: List.replicate w.length false) = 0 := by
      simpa [List.replicate_succ] using wordToNat_replicate_false (w.length + 1)
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by decide)
    rw [hz, Nat.pow_succ]
    omega
  · have haF : allTrue w = false := Bool.eq_false_iff.mpr ha
    simp only [haF, Bool.false_eq_true, ↓reduceIte, bvSucc_length]
    have hlt0 := wordToNat_lt_two_pow w
    have hne : wordToNat w + 1 ≠ 2 ^ w.length := fun h => ha ((wordToNat_eq_max_iff_allTrue w).mp h)
    have hlt : wordToNat w + 1 < 2 ^ w.length := by omega
    rw [wordToNat_bvSucc hlt]
    omega

/-- `bijectiveIndex` is injective on `Word`. -/
theorem bijectiveIndex_injective : Function.Injective bijectiveIndex := by
  intro w₁ w₂ heq
  unfold bijectiveIndex at heq
  have hlen : w₁.length = w₂.length := by
    have h1 := wordToNat_lt_two_pow w₁
    have h2 := wordToNat_lt_two_pow w₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length := Nat.pow_le_pow_right (by decide) hlt
      have hpos : 1 ≤ 2 ^ w₁.length := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ] at hpow; omega
    · have hpow : 2 ^ (w₂.length + 1) ≤ 2 ^ w₁.length := Nat.pow_le_pow_right (by decide) hgt
      have hpos : 1 ≤ 2 ^ w₂.length := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ] at hpow; omega
  have hval : wordToNat w₁ = wordToNat w₂ := by rw [hlen] at heq; omega
  have hw1 := OgiwaraWatanabeLeftSetCore.natToWordLsb_wordToNat w₁
  have hw2 := OgiwaraWatanabeLeftSetCore.natToWordLsb_wordToNat w₂
  rw [← hw1, ← hw2, hlen, hval]

/-- Iterating `nextWordLex` `t` times from `[]` lands on the unique word of `bijectiveIndex = t`. -/
theorem bijectiveIndex_iter (t : Nat) :
    bijectiveIndex (nextWordLex^[t] []) = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', bijectiveIndex_nextWordLex, ih]

/-- Every binary word `w` of length `≤ L` has `bijectiveIndex w < 2 ^ (L + 1) - 1` and is visited
at step `t = bijectiveIndex w` of iterating `nextWordLex` from `[]`. -/
theorem nextWordLex_hits_word {w : Word} {L : Nat} (hw : w.length ≤ L) :
    bijectiveIndex w < 2 ^ (L + 1) ∧ nextWordLex^[bijectiveIndex w] [] = w := by
  constructor
  · unfold bijectiveIndex
    have hlt := wordToNat_lt_two_pow w
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hw 1)
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ] at hpow
    omega
  · exact bijectiveIndex_injective (bijectiveIndex_iter (bijectiveIndex w))

/-- Length bound along the first `2 ^ (L + 1)` steps of `nextWordLex`: every visited word has
length at most `L + 1`. -/
theorem nextWordLex_length_le_of_step {t L : Nat} (ht : t ≤ 2 ^ (L + 1)) :
    (nextWordLex^[t] []).length ≤ L + 1 := by
  by_contra hgt
  have hge : L + 2 ≤ (nextWordLex^[t] []).length := by omega
  have hpow : 2 ^ (L + 2) ≤ 2 ^ (nextWordLex^[t] []).length :=
    Nat.pow_le_pow_right (by decide) hge
  have hidx : bijectiveIndex (nextWordLex^[t] []) = t := bijectiveIndex_iter t
  unfold bijectiveIndex at hidx
  have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- `nextWordLex` lies in `CorePolyTimeFn`. -/
theorem core_nextWordLex {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => nextWordLex (f u)) :=
  core_iteBool (core_allTrue hf) (core_consBit_of (core_zeroRep hf) false) (core_bvSucc hf)

/-- A bound `b : Nat → Nat` is unary polynomial-time computable (`UnaryPolyComputable b`) iff
`x ↦ List.replicate (b x.length) true` lies in `CorePolyTimeFn`. -/
def UnaryPolyComputable (b : Nat → Nat) : Prop :=
  CorePolyTimeFn (fun x : Word => List.replicate (b x.length) true)

/-- Logarithmic bounds `c * Nat.log2 (n + 2) + d` are `UnaryPolyComputable`. -/
theorem unaryPolyComputable_log (c d : Nat) :
    UnaryPolyComputable (fun n => c * Nat.log2 (n + 2) + d) := by
  have hlog : CorePolyTimeFn (fun x : Word => List.replicate (Nat.log2 (x.length + 2)) true) :=
    (core_log2 (core_consBit_of (core_consBit_of core_id true) true)).of_eq fun x => by simp
  have hmul : CorePolyTimeFn (fun x : Word => List.replicate (c * Nat.log2 (x.length + 2)) true) :=
    (core_unaryLenMul (core_const (List.replicate c true)) hlog).of_eq fun x => by simp
  exact (core_append hmul (core_const (List.replicate d true))).of_eq fun x => by
    rw [List.replicate_add]

/-- Polylogarithmic bounds `c * (Nat.log2 (n + 2)) ^ k + d` are `UnaryPolyComputable`. -/
theorem unaryPolyComputable_polylog (c k d : Nat) :
    UnaryPolyComputable (fun n => c * (Nat.log2 (n + 2)) ^ k + d) := by
  have hlog : CorePolyTimeFn (fun x : Word => List.replicate (Nat.log2 (x.length + 2)) true) :=
    (core_log2 (core_consBit_of (core_consBit_of core_id true) true)).of_eq fun x => by simp
  have hpow : ∀ m : Nat,
      CorePolyTimeFn (fun x : Word => List.replicate ((Nat.log2 (x.length + 2)) ^ m) true) := by
    intro m; induction m with
    | zero => exact (core_const [true]).of_eq fun _ => rfl
    | succ m ih =>
        exact (core_unaryLenMul ih hlog).of_eq fun x => by simp [Nat.pow_succ]
  have hmul : CorePolyTimeFn (fun x : Word =>
      List.replicate (c * (Nat.log2 (x.length + 2)) ^ k) true) :=
    (core_unaryLenMul (core_const (List.replicate c true)) (hpow k)).of_eq fun x => by simp
  exact (core_append hmul (core_const (List.replicate d true))).of_eq fun x => by
    rw [List.replicate_add]

/-- Square-root bounds `c * Nat.sqrt n + d` (subexponential `O(n^{1/2})` advice) are
`UnaryPolyComputable`. -/
theorem unaryPolyComputable_sqrt (c d : Nat) :
    UnaryPolyComputable (fun n => c * Nat.sqrt n + d) := by
  -- Track `(cur, sq)` where `cur = 1^i` and `sq = 1^{i*i}`; increment while `(i+1)^2 ≤ |x|`.
  let stepFn (_ : Bool) (acc x : Word) : Word :=
    let cur := fstWord acc
    let sq := sndWord acc
    let nextSq := true :: cur ++ cur ++ sq
    if unaryLe nextSq x then pairWord (true :: cur) nextSq else acc
  have hstepC : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hx := core_snd_of core_snd
    have hcur := core_fst_of hacc
    have hsq := core_snd_of hacc
    have hnext := core_consBit_of (core_append (core_append hcur hcur) hsq) true
    exact (core_iteBool (core_unaryLe hnext hx)
      (core_pair (core_consBit_of hcur true) hnext) hacc).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded core_id (core_const (pairWord [] [])) hstepC
    (fun x acc => ∃ i : Nat,
      acc = pairWord (List.replicate i true) (List.replicate (i * i) true) ∧ i * i ≤ x.length)
    6 1
    (fun _ => ⟨0, rfl, Nat.zero_le _⟩)
    (fun x _ acc ⟨i, hEq, hsq⟩ => by
      have hi : i ≤ x.length := by
        cases i with
        | zero => exact Nat.zero_le _
        | succ m =>
            have : (m + 1) * 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
            omega
      have hlenAcc : acc.length ≤ 6 * (x.length + 1) ^ 1 := by
        rw [hEq, pairWord_length, List.length_replicate, List.length_replicate, Nat.pow_one]
        omega
      refine ⟨hlenAcc, ?_⟩
      dsimp only [stepFn]
      rw [hEq, fstWord_pairWord, sndWord_pairWord]
      have hrep : true :: List.replicate i true ++ List.replicate i true ++
          List.replicate (i * i) true = List.replicate ((i + 1) * (i + 1)) true := by
        have hlen1 : (i + 1) * (i + 1) = 1 + i + i + i * i := by ring
        rw [hlen1]
        simp only [List.replicate_add, List.replicate_one, List.cons_append, List.nil_append,
          List.append_assoc]
      rw [hrep]
      split_ifs with hle
      · rw [unaryLe_eq, List.length_replicate] at hle
        exact ⟨i + 1, by simp [List.replicate_succ], of_decide_eq_true hle⟩
      · exact ⟨i, rfl, hsq⟩)
  have hsqrtLoop : ∀ (x : Word) (m i : Nat),
      i * i ≤ x.length →
      (List.replicate m true).foldl (fun acc _ => stepFn true acc x)
        (pairWord (List.replicate i true) (List.replicate (i * i) true)) =
        pairWord (List.replicate (min (i + m) (Nat.sqrt x.length)) true)
          (List.replicate ((min (i + m) (Nat.sqrt x.length)) *
            (min (i + m) (Nat.sqrt x.length))) true) := by
    intro x m; induction m with
    | zero =>
        intro i hi
        have hle : i ≤ Nat.sqrt x.length := Nat.le_sqrt.mpr hi
        simp [Nat.min_eq_left hle]
    | succ m ih =>
        intro i hi
        rw [List.replicate_succ, List.foldl_cons]
        have hrep : true :: List.replicate i true ++ List.replicate i true ++
            List.replicate (i * i) true = List.replicate ((i + 1) * (i + 1)) true := by
          have hlen1 : (i + 1) * (i + 1) = 1 + i + i + i * i := by ring
          rw [hlen1]
          simp only [List.replicate_add, List.replicate_one, List.cons_append, List.nil_append,
            List.append_assoc]
        dsimp only [stepFn]
        rw [fstWord_pairWord, sndWord_pairWord, hrep, unaryLe_eq, List.length_replicate]
        by_cases h1 : (i + 1) * (i + 1) ≤ x.length
        · simp only [decide_eq_true h1, ↓reduceIte]
          rw [show true :: List.replicate i true = List.replicate (i + 1) true from
            (List.replicate_succ (a := true) (n := i)).symm]
          rw [ih (i + 1) h1]
          have hadd : i + 1 + m = i + (m + 1) := by omega
          rw [hadd]
        · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
          have hEq : i = Nat.sqrt x.length := by
            have hle : i ≤ Nat.sqrt x.length := Nat.le_sqrt.mpr hi
            have hlt : Nat.sqrt x.length < i + 1 := Nat.sqrt_lt.mpr (by omega)
            omega
          rw [ih i hi, hEq]
          simp
  have hsqrtCore : CorePolyTimeFn (fun x : Word => List.replicate (Nat.sqrt x.length) true) := by
    refine (core_fst_of hloop).of_eq fun x => ?_
    have hfold_const : ∀ (xs : Word) (init : Word),
        xs.foldl (fun a b => stepFn b a x) init =
          (List.replicate xs.length true).foldl (fun a _ => stepFn true a x) init := by
      intro xs; induction xs with
      | nil => intro init; rfl
      | cons _ xs ih =>
          intro init
          simp only [List.foldl_cons, List.length_cons, List.replicate_succ]
          exact ih (stepFn true init x)
    have hs0 := hsqrtLoop x x.length 0 (Nat.zero_le _)
    simp only [List.replicate_zero, Nat.mul_zero, Nat.zero_add] at hs0
    rw [hfold_const, hs0, fstWord_pairWord]
    have hle : Nat.sqrt x.length ≤ x.length := Nat.sqrt_le_self x.length
    simp [Nat.min_eq_right hle]
  have hmul : CorePolyTimeFn (fun x : Word => List.replicate (c * Nat.sqrt x.length) true) :=
    (core_unaryLenMul (core_const (List.replicate c true)) hsqrtCore).of_eq fun x => by simp
  exact (core_append hmul (core_const (List.replicate d true))).of_eq fun x => by
    rw [List.replicate_add]

/-- Exact fuel upper bound for doubling a word `m` times via `.appendE (.var 1) (.var 1)`. -/
private theorem evalLoop_double (env : List Word) :
    ∀ (m k fuel : Nat), 1 ≤ k → 10 * k * (2 ^ m - 1) ≤ fuel →
      ∃ r : Nat,
        evalLoop fuel env (List.replicate m true) (List.replicate k true)
          (.appendE (.var 1) (.var 1)) =
          some (List.replicate (k * 2 ^ m) true, r) ∧
        fuel - 10 * k * (2 ^ m - 1) ≤ r := by
  intro m; induction m with
  | zero =>
      intro k fuel _ _
      exact ⟨fuel, by simp [evalLoop], by simp⟩
  | succ m ih =>
      intro k fuel hk hfuel
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      have h10 : 10 * k + 10 * (2 * k) * (2 ^ m - 1) = 10 * k * (2 ^ (m + 1) - 1) := by
        rw [Nat.pow_succ]; zify [h2m, show 1 ≤ 2 ^ m * 2 by omega]; ring
      have hfPos : 10 * k ≤ fuel := by omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
          rw [List.replicate_succ]
          cases fuel' with
          | zero => omega
          | succ fuel'' =>
              have hstep : evalExpr (fuel'' + 1) ([true] :: List.replicate k true :: env)
                  (.appendE (.var 1) (.var 1)) =
                  some (List.replicate (2 * k) true, fuel'' - (4 * k + 3)) := by
                have hvar1 : evalExpr fuel'' ([true] :: List.replicate k true :: env) (.var 1) =
                    some (List.replicate k true, fuel'' - (k + 1)) := by
                  cases fuel'' with
                  | zero => omega
                  | succ f3 =>
                      simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, List.length_replicate, show k ≤ f3 by omega, ↓reduceIte]
                      exact congrArg some (Prod.mk.injEq .. |>.mpr ⟨rfl, by omega⟩)
                have hvar2 : evalExpr (fuel'' - (k + 1)) ([true] :: List.replicate k true :: env) (.var 1) =
                    some (List.replicate k true, fuel'' - (2 * k + 2)) := by
                  cases hf2 : fuel'' - (k + 1) with
                  | zero => omega
                  | succ f4 =>
                      simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, List.length_replicate, show k ≤ f4 by omega, ↓reduceIte]
                      exact congrArg some (Prod.mk.injEq .. |>.mpr ⟨rfl, by omega⟩)
                have hmin : min (fuel'' - (k + 1)) fuel'' = fuel'' - (k + 1) :=
                  Nat.min_eq_left (by omega)
                have hlt : k + k < fuel'' - (2 * k + 2) := by omega
                have hrep : List.replicate k true ++ List.replicate k true =
                    List.replicate (2 * k) true := by
                  rw [← List.replicate_add, show k + k = 2 * k by omega]
                simp only [evalExpr, hvar1, hmin, hvar2, List.length_replicate, hlt, ↓reduceIte, hrep]
                exact congrArg some (Prod.mk.injEq .. |>.mpr ⟨rfl, by omega⟩)
              have hmin2 : min (fuel'' - (4 * k + 3)) (fuel'' + 1) = fuel'' - (4 * k + 3) :=
                Nat.min_eq_left (by omega)
              obtain ⟨r, hr, hrem⟩ := ih (2 * k) (fuel'' - (4 * k + 3)) (by omega) (by omega)
              have hmul : 2 * k * 2 ^ m = k * 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring
              rw [hmul] at hr
              refine ⟨r, ?_, by omega⟩
              simp only [evalLoop, hstep, hmin2, hr]

/-- Exact fuel upper bound for stepping `.letE (.pairE (.var 1) (.var 2)) wstep.prog` along a list
of length `steps` under step-indexed invariant `P` with accumulator length cap `B`. -/
private theorem evalLoop_step_bound {stepFn : Word → Word → Word}
    (wstep : CorePolyWitness (fun p => stepFn (fstWord p) (sndWord p)))
    (x : Word) (P : Nat → Word → Prop) (B : Nat)
    (hPstep : ∀ rem acc, P (rem + 1) acc → acc.length ≤ B ∧ P rem (stepFn acc x)) :
    let S := 4 * B + 3 * x.length + wstep.coeff * (2 * B + x.length + 2) ^ wstep.deg + 16
    ∀ (steps : Nat) (acc : Word) (fuel : Nat),
      P steps acc → steps * (S + 1) ≤ fuel →
      ∃ r : Nat,
        evalLoop fuel [x] (List.replicate steps true) acc
          (.letE (.pairE (.var 1) (.var 2)) wstep.prog) =
          some ((List.replicate steps true).foldl (fun a _ => stepFn a x) acc, r) ∧
        fuel - steps * (S + 1) ≤ r := by
  intro S steps
  induction steps with
  | zero =>
      intro acc fuel _ _
      exact ⟨fuel, by simp [evalLoop], by simp⟩
  | succ steps ih =>
      intro acc fuel hP hfuel
      obtain ⟨haccLen, hPnext⟩ := hPstep steps acc hP
      have hS_le : S + 1 ≤ fuel := by
        have : S + 1 ≤ (steps + 1) * (S + 1) := by
          rw [Nat.succ_mul]; omega
        omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
          rw [List.replicate_succ, List.foldl_cons]
          have hpair : ∃ r₁ : Nat,
              evalExpr (fuel' - 1) ([true] :: acc :: [x]) (.pairE (.var 1) (.var 2)) =
                some (pairWord acc x, r₁) ∧
              fuel' - (4 * B + 3 * x.length + 12) ≤ r₁ := by
            have hf1 : 4 * B + 3 * x.length + 12 ≤ fuel' := by dsimp [S] at hS_le; omega
            cases hf' : fuel' - 1 with
            | zero => omega
            | succ f1 =>
                have hv1 : evalExpr f1 ([true] :: acc :: [x]) (.var 1) =
                    some (acc, f1 - (acc.length + 1)) := by
                  cases f1 with
                  | zero => omega
                  | succ f2 =>
                      simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, show acc.length ≤ f2 by omega, ↓reduceIte]
                      exact congrArg some (Prod.mk.injEq .. |>.mpr ⟨rfl, by omega⟩)
                have hm1 : min (f1 - (acc.length + 1)) f1 = f1 - (acc.length + 1) :=
                  Nat.min_eq_left (by omega)
                have hv2 : evalExpr (f1 - (acc.length + 1)) ([true] :: acc :: [x]) (.var 2) =
                    some (x, f1 - (acc.length + x.length + 2)) := by
                  cases hf2 : f1 - (acc.length + 1) with
                  | zero => omega
                  | succ f3 =>
                      simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, show x.length ≤ f3 by omega, ↓reduceIte]
                      exact congrArg some (Prod.mk.injEq .. |>.mpr ⟨rfl, by omega⟩)
                have hlt : 2 * acc.length + x.length < f1 - (acc.length + x.length + 2) := by omega
                refine ⟨f1 - (acc.length + x.length + 2) - (2 * acc.length + x.length + 1), ?_, by omega⟩
                simp only [evalExpr, hv1, hm1, hv2, hlt, ↓reduceIte]
          have hstepEval : ∃ r₂ : Nat,
              evalExpr fuel' ([true] :: acc :: [x])
                (.letE (.pairE (.var 1) (.var 2)) wstep.prog) =
                some (stepFn acc x, r₂) ∧
              fuel' - S ≤ r₂ := by
            cases fuel' with
            | zero => dsimp [S] at hS_le; omega
            | succ f0 =>
                simp only [Nat.add_sub_cancel] at hpair
                obtain ⟨r₁, hr₁, hrem₁⟩ := hpair
                have hm1 : min r₁ f0 = r₁ := Nat.min_eq_left (evalExpr_rem_le hr₁)
                have hpl : (pairWord acc x).length + 1 ≤ 2 * B + x.length + 2 := by
                  rw [pairWord_length]; omega
                have hneed : wstep.coeff * ((pairWord acc x).length + 1) ^ wstep.deg ≤
                    wstep.coeff * (2 * B + x.length + 2) ^ wstep.deg :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpl _)
                obtain ⟨r0, hr0⟩ := wstep.spec (pairWord acc x)
                have hr₁_ge : wstep.coeff * ((pairWord acc x).length + 1) ^ wstep.deg +
                    (f0 + 1 - S) ≤ r₁ := by
                  dsimp [S] at hS_le ⊢; omega
                obtain ⟨r2, hevW, hrem2, _⟩ := evalExpr_ge_rem hr₁_ge hr0
                have hclosed := evalExpr_closed1 r₁ wstep.prog wstep.closed (pairWord acc x)
                  ([true] :: acc :: [x])
                refine ⟨r2, ?_, hrem2⟩
                simp only [evalExpr, hr₁, hm1, hclosed, hevW, fstWord_pairWord, sndWord_pairWord]
          obtain ⟨r₂, hr₂, hrem₂⟩ := hstepEval
          have hm2 : min r₂ fuel' = r₂ := Nat.min_eq_left (evalExpr_rem_le hr₂)
          have hfNext : steps * (S + 1) ≤ r₂ := by
            rw [Nat.succ_mul] at hfuel; omega
          obtain ⟨rF, hrF, hremF⟩ := ih (stepFn acc x) r₂ hPnext hfNext
          refine ⟨rF, ?_, by rw [Nat.succ_mul] at hfuel ⊢; omega⟩
          simp only [evalLoop, hr₂, hm2, hrF]

/-- **Scaled Advice-Enumeration Time Bound (`bh95_sat_in_advice_implies_dtime`):**
For every `UnaryPolyComputable` advice bound `b : Nat → Nat`, if `SATCertificate.satWord ∈ P / b(n)`,
then `SATCertificate.satWord ∈ DTIME(2^{b(n)} · C · (n + 1)^K)` via a single concrete `WordProg`
enumerating all `2^{b(n) + 1}` length-lexicographic advice candidates and verifying each candidate
witness deterministically. -/
theorem bh95_sat_in_advice_implies_dtime {b : Nat → Nat}
    (hb : UnaryPolyComputable b)
    (hadv : InPAdvice b SATCertificate.satWord) :
    ∃ C K : Nat,
      InDTIME (fun n => 2 ^ (b n) * (C * (n + 1) ^ K)) SATCertificate.satWord := by
  rcases hadv with ⟨dec, adv, hdec, hlenAdv, hspec⟩
  rcases hb with ⟨wb⟩
  have hbPlus1 : CorePolyTimeFn (fun x : Word => List.replicate (b x.length + 1) true) :=
    (core_consBit_of ⟨wb⟩ true).of_eq fun x => by simp [List.replicate_succ]
  rcases hbPlus1 with ⟨wb1⟩
  have hbLen : ∀ x : Word, b x.length ≤ wb.coeff * (x.length + 1) ^ wb.deg := fun x => by
    have := wb.toPolyWitness.len_le x
    simpa [List.length_replicate] using this
  let stepFn (acc x : Word) : Word :=
    let cand := fstWord acc
    let found := (sndWord acc).headD false
    let hit := satVerifyWithAdvice dec x cand
    pairWord (nextWordLex cand) [found || hit]
  have hstepC : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord p)) := by
    have hacc := core_fst
    have hx := core_snd
    have hcand := core_fst_of hacc
    have hfound := core_headD_false (core_snd_of hacc)
    have hhit : CorePolyTimeFn (fun p => [satVerifyWithAdvice dec (sndWord p) (fstWord (fstWord p))]) :=
      (core_comp (core_satVerifyWithAdvice hdec) (core_pair hx hcand)).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord]
    exact core_pair (core_nextWordLex hcand) (core_orBool hfound hhit)
  rcases hstepC with ⟨wstep⟩
  -- Build a single concrete `WordProg` `prog`:
  --   `xs := double(b(n) + 1) = 1^{2^{b(n)+1}}`,
  --   `fin := loopBits xs (pairWord [] [false]) (let p = pair acc x in wstep p)`,
  --   `out := sndE fin`.
  let doubleE : WordExpr := .loopBits wb1.prog (.const [true]) (.appendE (.var 1) (.var 1))
  let initE : WordExpr := .const (pairWord [] [false])
  let stepE : WordExpr := .letE (.pairE (.var 1) (.var 2)) wstep.prog
  let progE : WordExpr := .sndE (.loopBits doubleE initE stepE)
  have hclosedProg : IsClosed 1 progE = true := by
    simp [progE, doubleE, initE, stepE, IsClosed, wb1.closed,
      isClosed_mono (by omega : 1 ≤ 4) wstep.closed]
  have hcoreProg : IsCoreWordExpr progE = true := by
    simp [progE, doubleE, initE, stepE, IsCoreWordExpr, wb1.core, wstep.core]
  let prog : WordProg := ⟨progE, hclosedProg, hcoreProg⟩
  -- Polynomial bound on per-step accumulator size `B(x)` and per-step fuel `S(x)`.
  let cB : Nat := 2 * wb.coeff + 8
  let kB : Nat := max wb.deg 1
  let K0 : Nat := 2 * cB + 4
  let dS : Nat := max kB (kB * wstep.deg)
  let cS : Nat := 4 * cB + 3 + wstep.coeff * K0 ^ wstep.deg + 20
  let K : Nat := max wb1.deg dS
  let C : Nat := wb1.coeff + 4 * cS + 40
  refine ⟨C, K, prog, fun x => ?_⟩
  set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have h1K : 1 ≤ N ^ K := Nat.one_le_pow _ _ hN1
  have h1kB : 1 ≤ N ^ kB := Nat.one_le_pow _ _ hN1
  have h1dS : 1 ≤ N ^ dS := Nat.one_le_pow _ _ hN1
  have h2b : 1 ≤ 2 ^ b x.length := Nat.one_le_pow _ _ (by decide)
  -- Track exact step index invariant `t ≤ 2 ^ (b x.length + 1)` via `pairWord (nextWordLex^[t] []) [found]`.
  let B := cB * N ^ kB
  let S := 4 * B + 3 * x.length + wstep.coeff * (2 * B + x.length + 2) ^ wstep.deg + 16
  have hB_ge : ∀ t : Nat, t ≤ 2 ^ (b x.length + 1) →
      ∀ f : Bool, (pairWord (nextWordLex^[t] []) [f]).length ≤ B := by
    intro t ht f
    have hcl := nextWordLex_length_le_of_step ht
    have hbl : b x.length ≤ wb.coeff * N ^ kB :=
      Nat.le_trans (hbLen x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_left _ _)))
    rw [pairWord_length, List.length_singleton]
    dsimp only [B, cB]
    nlinarith
  have hS_le : S + 1 ≤ cS * N ^ dS := by
    have hN_kB : N ≤ N ^ kB := by
      simpa [Nat.pow_one] using Nat.pow_le_pow_right hN1 (le_max_right wb.deg 1)
    have harg : 2 * B + x.length + 2 ≤ K0 * N ^ kB := by
      have hxN : x.length + 1 = N := rfl
      dsimp only [B, K0]
      nlinarith
    have hpow : (2 * B + x.length + 2) ^ wstep.deg ≤ K0 ^ wstep.deg * N ^ dS := by
      calc (2 * B + x.length + 2) ^ wstep.deg
          ≤ (K0 * N ^ kB) ^ wstep.deg := Nat.pow_le_pow_left harg _
        _ = K0 ^ wstep.deg * (N ^ kB) ^ wstep.deg := Nat.mul_pow _ _ _
        _ = K0 ^ wstep.deg * N ^ (kB * wstep.deg) := by rw [← Nat.pow_mul]
        _ ≤ K0 ^ wstep.deg * N ^ dS :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_right _ _))
    have hkB_dS : N ^ kB ≤ N ^ dS := Nat.pow_le_pow_right hN1 (le_max_left _ _)
    have hB_dS : B ≤ cB * N ^ dS := Nat.mul_le_mul_left cB hkB_dS
    have hx_dS : x.length ≤ N ^ dS := le_trans (by omega) (le_trans hN_kB hkB_dS)
    have hmulW : wstep.coeff * (2 * B + x.length + 2) ^ wstep.deg ≤
        wstep.coeff * K0 ^ wstep.deg * N ^ dS := by
      calc _ ≤ wstep.coeff * (K0 ^ wstep.deg * N ^ dS) := Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
    dsimp only [S, cS]
    nlinarith
  -- Correctness of the fold after `2 ^ (b x.length + 1)` steps.
  have hfold_inv : ∀ (t : Nat),
      (List.replicate t true).foldl (fun a _ => stepFn a x) (pairWord [] [false]) =
        pairWord (nextWordLex^[t] [])
          [(List.range t).any (fun j => satVerifyWithAdvice dec x (nextWordLex^[j] []))] := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
        rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        dsimp only [stepFn]
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons,
          Function.iterate_succ_apply', List.range_succ, List.any_append, List.any_cons,
          List.any_nil, Bool.or_false]
  have hfold_result :
      sndWord ((List.replicate (2 ^ (b x.length + 1)) true).foldl
        (fun a _ => stepFn a x) (pairWord [] [false])) =
      [SATCertificate.satWord x] := by
    rw [hfold_inv, sndWord_pairWord]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j, _, hj⟩
      exact satVerifyWithAdvice_sound dec x (nextWordLex^[j] []) hj
    · intro hsat
      obtain ⟨hidxLt, hidxEq⟩ := nextWordLex_hits_word (hlenAdv x.length)
      refine ⟨bijectiveIndex (adv x.length), List.mem_range.mpr hidxLt, ?_⟩
      rw [hidxEq]
      exact satVerifyWithAdvice_complete dec x (adv x.length)
        (fun ψ hψ => by rw [← hψ]; exact hspec ψ) hsat
  -- Now evaluate `progE` within total fuel `F := 2 ^ (b x.length) * (C * N ^ K)`.
  set F := 2 ^ b x.length * (C * N ^ K)
  have hwb1_le : wb1.coeff * N ^ wb1.deg ≤ wb1.coeff * N ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_left _ _))
  have hdS_le : N ^ dS ≤ N ^ K := Nat.pow_le_pow_right hN1 (le_max_right _ _)
  have hLoopFuel : 2 ^ (b x.length + 1) * (S + 1) ≤ 2 ^ b x.length * (2 * cS * N ^ K) := by
    rw [Nat.pow_succ]
    have h1 : S + 1 ≤ cS * N ^ K := le_trans hS_le (Nat.mul_le_mul_left cS hdS_le)
    calc 2 ^ b x.length * 2 * (S + 1)
        ≤ 2 ^ b x.length * 2 * (cS * N ^ K) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ b x.length * (2 * cS * N ^ K) := by ring
  have hDoubleFuel : 10 * 1 * (2 ^ (b x.length + 1) - 1) ≤ 2 ^ b x.length * 20 := by
    rw [Nat.pow_succ]; omega
  have hFinLen : (pairWord (nextWordLex^[2 ^ (b x.length + 1)] []) [SATCertificate.satWord x]).length ≤
      cS * N ^ K := by
    have h1 := hB_ge (2 ^ (b x.length + 1)) le_rfl (SATCertificate.satWord x)
    have h2 : B ≤ S := by dsimp [S]; omega
    exact le_trans h1 (le_trans (Nat.le_succ_of_le h2) (le_trans hS_le (Nat.mul_le_mul_left cS hdS_le)))
  have hF_big : wb1.coeff * N ^ wb1.deg + 20 * 2 ^ b x.length +
      2 ^ (b x.length + 1) * (S + 1) + cS * N ^ K + 15 ≤ F := by
    have hwb1_2 : wb1.coeff * N ^ wb1.deg ≤ 2 ^ b x.length * (wb1.coeff * N ^ K) :=
      le_trans hwb1_le (Nat.le_mul_of_pos_left _ h2b)
    have hcS_2 : cS * N ^ K ≤ 2 ^ b x.length * (cS * N ^ K) := Nat.le_mul_of_pos_left _ h2b
    have h20 : 20 * 2 ^ b x.length + 15 ≤ 2 ^ b x.length * (40 * N ^ K) := by nlinarith
    have hC_eq : F = 2 ^ b x.length * (wb1.coeff * N ^ K) +
        2 ^ b x.length * (4 * cS * N ^ K) + 2 ^ b x.length * (40 * N ^ K) := by
      dsimp only [F, C]; ring
    nlinarith
  -- Step-by-step evaluation of `progE = .sndE (.loopBits doubleE initE stepE)`.
  have hF_ge3 : 3 ≤ F := by omega
  set F3 := F - 3
  have hF_eq : 2 ^ b x.length * (C * N ^ K) = F3 + 3 := by dsimp [F3, F]; omega
  -- Evaluate `doubleE = .loopBits wb1.prog (.const [true]) (.appendE (.var 1) (.var 1))` at fuel `F3 + 1`.
  have hDoubleEval : ∃ rD : Nat,
      evalExpr (F3 + 1) [x] doubleE = some (List.replicate (2 ^ (b x.length + 1)) true, rD) ∧
      F3 + 1 - (wb1.coeff * N ^ wb1.deg + 20 * 2 ^ b x.length + 5) ≤ rD := by
    obtain ⟨r0, hr0⟩ := wb1.spec x
    have hm1 : wb1.coeff * N ^ wb1.deg + (F3 - wb1.coeff * N ^ wb1.deg) ≤ F3 := by omega
    obtain ⟨rem1, hwb1Ev, hrem1_ge, _⟩ := evalExpr_ge_rem hm1 hr0
    have hmin1 : min rem1 F3 = rem1 := Nat.min_eq_left (evalExpr_rem_le hwb1Ev)
    have hrem1_pos : 20 * 2 ^ b x.length + 4 ≤ rem1 := by omega
    cases hrem1 : rem1 with
    | zero => omega
    | succ rem1' =>
        rw [hrem1] at hrem1_pos hrem1_ge hwb1Ev hmin1
        have hconst1 : evalExpr (rem1' + 1) [x] (.const [true]) = some ([true], rem1' - 1) := by
          simp only [evalExpr, List.length_singleton, show 1 ≤ rem1' by omega, ↓reduceIte]
        have hmin2 : min (rem1' - 1) F3 = rem1' - 1 := by
          have hleF3 : rem1' + 1 ≤ F3 := evalExpr_rem_le hwb1Ev
          omega
        obtain ⟨rD, hrD, hremD⟩ := evalLoop_double [x] (b x.length + 1) 1 (rem1' - 1)
          le_rfl (by omega)
        simp only [Nat.one_mul, List.replicate_one] at hrD
        refine ⟨rD, ?_, by omega⟩
        dsimp only [doubleE]
        simp only [evalExpr, hwb1Ev, hmin1, hconst1, hmin2, hrD]
  obtain ⟨rD, hrD, hremD⟩ := hDoubleEval
  have hInitEval : evalExpr rD [x] initE = some (pairWord [] [false], rD - 3) := by
    cases hrD0 : rD with
    | zero => omega
    | succ rD' =>
        dsimp only [initE]
        have hpl : (pairWord [] [false]).length = 2 := by decide
        simp only [evalExpr, hpl, show 2 ≤ rD' by omega, ↓reduceIte]
        exact congrArg some (Prod.mk.injEq .. |>.mpr ⟨rfl, by omega⟩)
  let Pacc (rem : Nat) (a : Word) : Prop :=
    ∃ t : Nat, t + rem = 2 ^ (b x.length + 1) ∧ ∃ fl : Bool, a = pairWord (nextWordLex^[t] []) [fl]
  have hPstep : ∀ rem a, Pacc (rem + 1) a → a.length ≤ B ∧ Pacc rem (stepFn a x) := by
    rintro rem a ⟨t, ht, fl, rfl⟩
    refine ⟨hB_ge t (by omega) fl, t + 1, by omega,
      fl || satVerifyWithAdvice dec x (nextWordLex^[t] []), ?_⟩
    dsimp only [stepFn]
    simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Function.iterate_succ_apply']
  obtain ⟨rL, hrL, hremL⟩ := evalLoop_step_bound wstep x Pacc B hPstep
    (2 ^ (b x.length + 1)) (pairWord [] [false]) (rD - 3)
    ⟨0, by simp, false, rfl⟩ (show 2 ^ (b x.length + 1) * (S + 1) ≤ rD - 3 by omega)
  have hfinEq : (List.replicate (2 ^ (b x.length + 1)) true).foldl
      (fun a _ => stepFn a x) (pairWord [] [false]) =
      pairWord (nextWordLex^[2 ^ (b x.length + 1)] []) [SATCertificate.satWord x] := by
    rw [hfold_inv]
    have h2 := hfold_result
    rw [hfold_inv, sndWord_pairWord] at h2
    rw [h2]
  have hLoopEval : evalExpr (F3 + 2) [x] (.loopBits doubleE initE stepE) =
      some (pairWord (nextWordLex^[2 ^ (b x.length + 1)] []) [SATCertificate.satWord x], rL) := by
    have hm1 : min rD (F3 + 1) = rD := Nat.min_eq_left (evalExpr_rem_le hrD)
    have hm2 : min (rD - 3) (F3 + 1) = rD - 3 :=
      Nat.min_eq_left (Nat.le_trans (Nat.sub_le rD 3) (evalExpr_rem_le hrD))
    dsimp only [stepE]
    simp only [evalExpr, hrD, hm1, hInitEval, hm2, hrL, hfinEq]
  have hSndEval : evalExpr (F3 + 3) [x] progE =
      some ([SATCertificate.satWord x],
        rL - ((pairWord (nextWordLex^[2 ^ (b x.length + 1)] []) [SATCertificate.satWord x]).length + 1)) := by
    have hltF : (pairWord (nextWordLex^[2 ^ (b x.length + 1)] [])
        [SATCertificate.satWord x]).length < rL := by
      have hremL' : rD - 3 - 2 ^ (b x.length + 1) * (S + 1) ≤ rL := hremL
      omega
    dsimp only [progE]
    simp only [evalExpr, hLoopEval, hltF, ↓reduceIte, sndWord_pairWord]
  unfold evalWordProg
  dsimp only [prog]
  rw [hF_eq, hSndEval]
  rfl

/-- Pullback of `InDTIME` along a polynomial-time many-one reduction `A ≤_m^p B` for any monotone
time bound `T`. -/
theorem inDTIME_of_polyManyOneRed {A B : Lang} {T : Nat → Nat}
    (hmono : ∀ m n, m ≤ n → T m ≤ T n)
    (hred : PolyManyOneRed A B) (hB : InDTIME T B) :
    ∃ cf kf c0 k0 : Nat,
      InDTIME (fun n => c0 * (n + 1) ^ k0 + T (cf * (n + 1) ^ kf) + 10) A := by
  rcases hred with ⟨f, hf, hAB⟩
  rcases (polyWordFn_iff_corePolyTimeFn f).mp hf with ⟨wf⟩
  obtain ⟨cf, kf, hlenf⟩ := polyWordFn_length_bound hf
  rcases hB with ⟨pB, hpB⟩
  let exprA : WordExpr := .letE wf.prog pB.expr
  have hcl : IsClosed 1 exprA = true := by
    simp [exprA, IsClosed, wf.closed, isClosed_mono (by omega : 1 ≤ 2) pB.closed]
  have hco : IsCoreWordExpr exprA = true := by
    simp [exprA, IsCoreWordExpr, wf.core, pB.core]
  refine ⟨cf, kf, wf.coeff, wf.deg, ⟨exprA, hcl, hco⟩, fun x => ?_⟩
  set N := x.length + 1
  set F' := wf.coeff * N ^ wf.deg + T (cf * N ^ kf) + 9
  have hFeq : wf.coeff * (x.length + 1) ^ wf.deg + T (cf * (x.length + 1) ^ kf) + 10 = F' + 1 := by
    dsimp [F', N]
  obtain ⟨r0, hr0⟩ := wf.spec x
  have hm1 : wf.coeff * N ^ wf.deg + (T (cf * N ^ kf) + 5) ≤ F' := by dsimp [F']; omega
  obtain ⟨r1, hevF, hrem1, _⟩ := evalExpr_ge_rem hm1 hr0
  have hBx := hpB (f x)
  unfold evalWordProg at hBx
  rcases Option.map_eq_some_iff.mp hBx with ⟨⟨v, rv⟩, hevB, hvEq⟩
  have hTle : T (f x).length ≤ r1 := by
    have hle1 : (f x).length ≤ cf * N ^ kf := hlenf x
    have hle2 := hmono _ _ hle1
    omega
  have hevB' := evalExpr_mono hTle hevB
  have hclB := evalExpr_closed1 r1 pB.expr pB.closed (f x) [x]
  have hmin1 : min r1 F' = r1 := Nat.min_eq_left (evalExpr_rem_le hevF)
  have hLet : evalExpr (F' + 1) [x] exprA = some (v, rv + (r1 - T (f x).length)) := by
    dsimp only [exprA]
    simp only [evalExpr, hevF, hmin1, hclB, hevB']
  unfold evalWordProg
  dsimp only
  rw [hFeq, hLet]
  simp only [Option.map_some, Option.some.injEq]
  exact hvEq.trans (by rw [hAB x])

/-! ## Section 4: Flagship Theorem 1 — `NP ⊆ P / O(log n) ⇒ P = NP` -/

/-- Power-of-two upper bound for logarithmic advice:
`2 ^ (c * Nat.log2 (n + 2) + d) ≤ 2 ^ d * (n + 2) ^ c`. -/
theorem two_pow_log_advice_le (c d n : Nat) :
    2 ^ (c * Nat.log2 (n + 2) + d) ≤ 2 ^ d * (n + 2) ^ c := by
  rw [Nat.pow_add, Nat.mul_comm c, Nat.pow_mul]
  have hlog : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := (Nat.le_log2 (by omega)).mp le_rfl
  have hpow : (2 ^ Nat.log2 (n + 2)) ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left hlog c
  calc (2 ^ Nat.log2 (n + 2)) ^ c * 2 ^ d
      = 2 ^ d * (2 ^ Nat.log2 (n + 2)) ^ c := by ring
    _ ≤ 2 ^ d * (n + 2) ^ c := Nat.mul_le_mul_left _ hpow

/-- **SAT Collapse under Logarithmic Advice (`bh95_sat_in_p_log_implies_sat_in_p`):**
If `SATCertificate.satWord ∈ P / O(log n)`, then `SATCertificate.satWord ∈ P`. -/
theorem bh95_sat_in_p_log_implies_sat_in_p (h : InPLog SATCertificate.satWord) :
    InP SATCertificate.satWord := by
  rcases h with ⟨c, d, hadv⟩
  obtain ⟨C, K, p, hp⟩ :=
    bh95_sat_in_advice_implies_dtime (unaryPolyComputable_log c d) hadv
  refine ⟨p, 2 ^ d * 2 ^ c * C, c + K, fun x => ?_⟩
  have h1 := two_pow_log_advice_le c d x.length
  have h2 : x.length + 2 ≤ 2 * (x.length + 1) := by omega
  have h3 : (x.length + 2) ^ c ≤ 2 ^ c * (x.length + 1) ^ c := by
    calc (x.length + 2) ^ c ≤ (2 * (x.length + 1)) ^ c := Nat.pow_le_pow_left h2 c
      _ = 2 ^ c * (x.length + 1) ^ c := Nat.mul_pow _ _ _
  have hbd : 2 ^ (c * Nat.log2 (x.length + 2) + d) * (C * (x.length + 1) ^ K) ≤
      2 ^ d * 2 ^ c * C * (x.length + 1) ^ (c + K) := by
    calc 2 ^ (c * Nat.log2 (x.length + 2) + d) * (C * (x.length + 1) ^ K)
        ≤ (2 ^ d * (x.length + 2) ^ c) * (C * (x.length + 1) ^ K) :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (2 ^ d * (2 ^ c * (x.length + 1) ^ c)) * (C * (x.length + 1) ^ K) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      _ = 2 ^ d * 2 ^ c * C * ((x.length + 1) ^ c * (x.length + 1) ^ K) := by ring
      _ = 2 ^ d * 2 ^ c * C * (x.length + 1) ^ (c + K) := by
          rw [← Nat.pow_add (x.length + 1) c K]
  exact evalWordProg_mono hbd (hp x)

/-- Cook–Levin collapse: if `SATCertificate.satWord ∈ P`, then `NP ⊆ P` (`P = NP`). -/
theorem bh95_sat_in_p_implies_p_eq_np (hSAT : InP SATCertificate.satWord) :
    ∀ L : Lang, InNP L → InP L := by
  intro L hL
  obtain ⟨f, hfCore, hspec⟩ := inBM_NP_cookLevin_reduction hL
  exact inP_downward_closed_manyOne
    ⟨f, (polyWordFn_iff_corePolyTimeFn f).mpr hfCore, hspec⟩ hSAT

/-- **Flagship Theorem 1 (Buhrman–Hermo 1995 — `NP ⊆ P / O(log n) ⇒ P = NP`):**
If `SAT ∈ P / O(log n)` (and in particular if `NP ⊆ P / O(log n)`), then `P = NP`
(`∀ L, InNP L ↔ InP L`). -/
theorem bh95_np_in_p_log_implies_p_eq_np
    (hNP : ∀ L : Lang, InNP L → InPLog L) :
    ∀ L : Lang, InNP L ↔ InP L := by
  have hSAT_log : InPLog SATCertificate.satWord := hNP _ UniversalMachineNKt.inBM_NP_satWord
  have hSAT_P : InP SATCertificate.satWord := bh95_sat_in_p_log_implies_sat_in_p hSAT_log
  intro L
  exact ⟨bh95_sat_in_p_implies_p_eq_np hSAT_P L, inP_subset_inNP⟩

/-- Direct SAT-hypothesis form of Flagship Theorem 1: `SAT ∈ P / O(log n) ⇒ P = NP`. -/
theorem bh95_sat_in_p_log_implies_p_eq_np
    (hSAT : InPLog SATCertificate.satWord) :
    ∀ L : Lang, InNP L ↔ InP L := by
  have hP := bh95_sat_in_p_log_implies_sat_in_p hSAT
  intro L
  exact ⟨bh95_sat_in_p_implies_p_eq_np hP L, inP_subset_inNP⟩

/-! ## Section 5: Flagship Theorem 2 — Super-Sparse Turing-Hard Sets Force `P = NP` -/

/-- **Flagship Theorem 2a (SAT-Hard Super-Sparse Collapse):**
If `SATCertificate.satWord ≤_T^p S` for any super-sparse doubly-exponential tally set
`S ⊆ {1^{2^{2^k}}}`, then `SAT ∈ P / O(log n)` and consequently `P = NP`. -/
theorem bh95_sat_turing_super_sparse_implies_p_eq_np {S : Lang}
    (hS : IsSuperSparse S) (hred : PolyTuringRed SATCertificate.satWord S) :
    ∀ L : Lang, InNP L ↔ InP L :=
  bh95_sat_in_p_log_implies_p_eq_np (bh95_super_sparse_turing_to_log_advice hred hS)

/-- **Flagship Theorem 2 (Buhrman–Hermo 1995 — `NP ≤_T^p SuperSparse ⇒ P = NP`):**
If every language in `NP` is adaptive polynomial-time Turing reducible to a super-sparse set `S`,
then `P = NP` (`∀ L, InNP L ↔ InP L`). -/
theorem bh95_np_turing_super_sparse_implies_p_eq_np {S : Lang}
    (hS : IsSuperSparse S) (hhard : ∀ L : Lang, InNP L → PolyTuringRed L S) :
    ∀ L : Lang, InNP L ↔ InP L :=
  bh95_sat_turing_super_sparse_implies_p_eq_np hS (hhard _ UniversalMachineNKt.inBM_NP_satWord)

/-- Corollary for disjunctive reductions (`≤_d^p`) to a super-sparse set. -/
theorem bh95_np_disj_super_sparse_implies_p_eq_np {S : Lang}
    (hS : IsSuperSparse S) (hhard : ∀ L : Lang, InNP L → PolyDisjRed L S) :
    ∀ L : Lang, InNP L ↔ InP L :=
  bh95_np_turing_super_sparse_implies_p_eq_np hS
    (fun L hL => polyDisjRed_implies_polyTuringRed (hhard L hL))

/-- Corollary for conjunctive reductions (`≤_c^p`) to a super-sparse set. -/
theorem bh95_np_conj_super_sparse_implies_p_eq_np {S : Lang}
    (hS : IsSuperSparse S) (hhard : ∀ L : Lang, InNP L → PolyConjRed L S) :
    ∀ L : Lang, InNP L ↔ InP L :=
  bh95_np_turing_super_sparse_implies_p_eq_np hS
    (fun L hL => polyConjRed_implies_polyTuringRed (hhard L hL))

/-- Every finite-density sparse set (`IsFiniteSparse S`) has a finite list of all accepted words
and therefore belongs to `InP`. -/
theorem isFiniteSparse_implies_inP {S : Lang} (hS : IsFiniteSparse S) : InP S := by
  rcases hS with ⟨c, hc⟩
  -- Every finite-census set has a maximum word length `N₀` (otherwise we find `c + 1` distinct words).
  have hbdd : ∃ N₀ : Nat, ∀ w : Word, S w = true → w.length ≤ N₀ := by
    by_contra hno
    push Not at hno
    have hex : ∀ m : Nat, ∃ qs : List Word,
        qs.length = m ∧ qs.Nodup ∧ ∀ w ∈ qs, S w = true := by
      intro m; induction m with
      | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
      | succ m ih =>
          obtain ⟨qs, hlen, hnd, hmem⟩ := ih
          let M := qs.foldl (fun acc w => max acc w.length) 0
          obtain ⟨w, hSw, hwGt⟩ := hno M
          have hnotMem : w ∉ qs := by
            intro hIn
            have hleM : w.length ≤ M := by
              have aux : ∀ (ls : List Word) (init : Nat),
                  (∀ u ∈ ls, u.length ≤ ls.foldl (fun a v => max a v.length) init) ∧
                  init ≤ ls.foldl (fun a v => max a v.length) init := by
                intro ls; induction ls with
                | nil => intro init; exact ⟨by simp, le_rfl⟩
                | cons y ys ihy =>
                    intro init
                    simp only [List.foldl_cons]
                    obtain ⟨h1, h2⟩ := ihy (max init y.length)
                    refine ⟨fun u hu => ?_, le_trans (le_max_left _ _) h2⟩
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact le_trans (le_max_right _ _) h2
                    · exact h1 u hu'
              exact (aux qs 0).1 w hIn
            omega
          refine ⟨w :: qs, by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hSw
          · exact hmem u hu'
    obtain ⟨qs, hlen, hnd, hmem⟩ := hex (c + 1)
    let M := qs.foldl (fun acc w => max acc w.length) 0
    have hleM : ∀ w ∈ qs, w.length ≤ M := by
      have aux : ∀ (ls : List Word) (init : Nat),
          (∀ u ∈ ls, u.length ≤ ls.foldl (fun a v => max a v.length) init) ∧
          init ≤ ls.foldl (fun a v => max a v.length) init := by
        intro ls; induction ls with
        | nil => intro init; exact ⟨by simp, le_rfl⟩
        | cons y ys ihy =>
            intro init
            simp only [List.foldl_cons]
            obtain ⟨h1, h2⟩ := ihy (max init y.length)
            refine ⟨fun u hu => ?_, le_trans (le_max_left _ _) h2⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact le_trans (le_max_right _ _) h2
            · exact h1 u hu'
      exact (aux qs 0).1
    have hleC : qs.length ≤ c := by
      have hsw : OgiwaraWatanabeLeftSetCore.SparseWitness S c 0 := fun n => by
        simpa using hc n
      simpa using OgiwaraWatanabeLeftSetCore.sparseWitness_nodup_length_le hsw hnd
        (fun q hq => ⟨hleM q hq, hmem q hq⟩)
    omega
  obtain ⟨N₀, hN₀⟩ := hbdd
  let ws := (ConstructiveKarpLipton.wordsUpTo N₀).filter S
  have hmemList : ∀ x : Word, S x = ws.any (fun w => w == x) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · intro hSx
      exact ⟨x, List.mem_filter.mpr
        ⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff N₀ x).mpr (hN₀ x hSx), hSx⟩,
        beq_self_eq_true x⟩
    · rintro ⟨w, hw, heq⟩
      have : w = x := beq_iff_eq.mp heq
      subst this
      exact (List.mem_filter.mp hw).2
  have hcoreList : ∀ ls : List Word, CorePolyTimeFn (fun x : Word => [ls.any (fun w => w == x)]) := by
    intro ls; induction ls with
    | nil => exact core_const [false]
    | cons w ls ih =>
        exact (core_orBool (core_eq (core_const w) core_id) ih).of_eq fun x => by
          simp [List.any_cons]
  exact (polyWordFn_iff_corePolyTimeFn _).mpr ((hcoreList ws).of_eq fun x => by rw [hmemList x])

/-- Any `IsFiniteSparse` oracle `S` with `NP ≤_T^p S` forces `P = NP`. -/
theorem bh95_np_turing_finite_sparse_implies_p_eq_np {S : Lang}
    (hS : IsFiniteSparse S) (hhard : ∀ L : Lang, InNP L → PolyTuringRed L S) :
    ∀ L : Lang, InNP L ↔ InP L := by
  have hSP : InP S := isFiniteSparse_implies_inP hS
  intro L
  exact ⟨fun hL => inP_downward_closed_turing (hhard L hL) hSP, inP_subset_inNP⟩

/-! ## Section 6: Flagship Theorem 3 — Advice-Density Dichotomy (`DTIME(2^{a(n)} · poly)`) -/

/-- A set `S` is `b`-bit advice-compressible (`IsAdviceCompressible b S`) iff there is a uniform
polynomial-time oracle simulator `simO` and a table family `adv : Nat → Word` of bit-length
`≤ b m` answering all queries `q` of length `≤ m` correctly. -/
def IsAdviceCompressible (b : Nat → Nat) (S : Lang) : Prop :=
  ∃ (simO : Word → Word → Bool) (adv : Nat → Word),
    CorePolyTimeFn (fun u => [simO (fstWord u) (sndWord u)]) ∧
    (∀ m : Nat, (adv m).length ≤ b m) ∧
    (∀ (m : Nat) (q : Word), q.length ≤ m → simO (adv m) q = S q)

/-- Every super-sparse tally set `S ⊆ {1^{2^{2^k}}}` is `(log₂(log₂(m + 2)) + 1)`-bit
advice-compressible. -/
theorem isSuperSparse_implies_adviceCompressible {S : Lang} (hS : IsSuperSparse S) :
    IsAdviceCompressible (fun m => Nat.log2 (Nat.log2 (m + 2)) + 1) S :=
  ⟨simSuperSparseOracle, superSparseAdvice S, core_simSuperSparseOracle,
    fun m => by simp, fun _ _ hq => simSuperSparseOracle_spec hS hq⟩

/-- Any adaptive Turing reduction `A ≤_T^p S` to a `b`-bit advice-compressible set `S` places `A`
in `P / b(p(n))` for the reduction's polynomial query-length bound `p(n) = cm * (n + 1) ^ km`. -/
theorem bh95_compressible_turing_to_advice {A S : Lang} {b : Nat → Nat}
    (hred : PolyTuringRed A S) (hcomp : IsAdviceCompressible b S) :
    ∃ cm km : Nat, InPAdvice (fun n => b (cm * (n + 1) ^ km)) A := by
  rcases hred with ⟨M, hW, cq, kq, cm, km, cf, kf, hspec⟩
  rcases hcomp with ⟨simO, adv, hsimC, hlen, heq⟩
  exact ⟨cm, km, polyTuringRed_sim_by_coreOracle hW hspec hsimC
    (fun n => hlen (cm * (n + 1) ^ km))
    (fun n q hq => heq (cm * (n + 1) ^ km) q hq)⟩

/-- Polylogarithmic advice bound is preserved under polynomial substitution in `n`:
`c * (Nat.log2 (cm * (n + 1) ^ km + 2)) ^ k + d ≤ c' * (Nat.log2 (n + 2)) ^ k + d'`. -/
theorem polylog_comp_poly_bound (c k d cm km : Nat) :
    ∃ c' d' : Nat, ∀ n : Nat,
      c * (Nat.log2 (cm * (n + 1) ^ km + 2)) ^ k + d ≤
        c' * (Nat.log2 (n + 2)) ^ k + d' := by
  let A := km + 1
  let B := Nat.log2 (cm + 2) + km + 3
  refine ⟨c * (2 * A) ^ k, c * (2 * B) ^ k + d, fun n => ?_⟩
  have hlog := log2_poly_bound cm km n
  have hsum : (A * Nat.log2 (n + 2) + B) ^ k ≤
      (2 * A) ^ k * (Nat.log2 (n + 2)) ^ k + (2 * B) ^ k := by
    by_cases hle : A * Nat.log2 (n + 2) ≤ B
    · have h1 : A * Nat.log2 (n + 2) + B ≤ 2 * B := by omega
      have h2 : (A * Nat.log2 (n + 2) + B) ^ k ≤ (2 * B) ^ k := Nat.pow_le_pow_left h1 k
      omega
    · have h1 : A * Nat.log2 (n + 2) + B ≤ 2 * A * Nat.log2 (n + 2) := by nlinarith
      have h2 : (A * Nat.log2 (n + 2) + B) ^ k ≤ (2 * A * Nat.log2 (n + 2)) ^ k :=
        Nat.pow_le_pow_left h1 k
      rw [Nat.mul_pow] at h2
      omega
  have hpow : (Nat.log2 (cm * (n + 1) ^ km + 2)) ^ k ≤
      (2 * A) ^ k * (Nat.log2 (n + 2)) ^ k + (2 * B) ^ k :=
    le_trans (Nat.pow_le_pow_left hlog k) hsum
  have hmul : c * (Nat.log2 (cm * (n + 1) ^ km + 2)) ^ k ≤
      c * ((2 * A) ^ k * (Nat.log2 (n + 2)) ^ k + (2 * B) ^ k) :=
    Nat.mul_le_mul_left c hpow
  have hring : c * ((2 * A) ^ k * (Nat.log2 (n + 2)) ^ k + (2 * B) ^ k) =
      c * (2 * A) ^ k * (Nat.log2 (n + 2)) ^ k + c * (2 * B) ^ k := by ring
  omega

/-- Monotonicity of `fun n => 2 ^ (b n) * (C * (n + 1) ^ K)` whenever `b` is monotone. -/
private theorem exp_poly_mono {b : Nat → Nat} (hb : ∀ m n, m ≤ n → b m ≤ b n) (C K : Nat) :
    ∀ m n, m ≤ n → 2 ^ b m * (C * (m + 1) ^ K) ≤ 2 ^ b n * (C * (n + 1) ^ K) :=
  fun m n hmn =>
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hb m n hmn))
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hmn 1) K))

/-- Monotonicity of `Nat.log2`. -/
private theorem nat_log2_mono {m n : Nat} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hn : n ≠ 0 := by omega
    rw [Nat.le_log2 hn]
    exact le_trans ((Nat.le_log2 hm).mp le_rfl) h

/-- **Quasi-Polynomial Collapse (`SAT ∈ P / O(log^k n) ⇒ NP ⊆ DTIME(2^{O(log^k n)})`):**
If `SAT` has `O(log^k n)` advice (in particular if `SAT ≤_T^p S` for an `O(log^k n)`-bit-compressible
set `S`), then every `L ∈ NP` is decided in deterministic quasi-polynomial time
`DTIME(2^{c' · log₂^k(n + 2) + d'} · C' · (n + 1)^K')`. -/
theorem bh95_polylog_advice_implies_np_quasipoly {c k d : Nat}
    (hSAT : InPAdvice (fun n => c * (Nat.log2 (n + 2)) ^ k + d) SATCertificate.satWord) :
    ∀ L : Lang, InNP L →
      ∃ c' d' C' K' : Nat,
        InDTIME (fun n => 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (C' * (n + 1) ^ K')) L := by
  obtain ⟨C, K, hDT⟩ :=
    bh95_sat_in_advice_implies_dtime (unaryPolyComputable_polylog c k d) hSAT
  have hmono : ∀ m n, m ≤ n →
      2 ^ (c * (Nat.log2 (m + 2)) ^ k + d) * (C * (m + 1) ^ K) ≤
      2 ^ (c * (Nat.log2 (n + 2)) ^ k + d) * (C * (n + 1) ^ K) :=
    exp_poly_mono (fun m n hmn =>
      Nat.add_le_add_right
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (nat_log2_mono (by omega)) k)) d) C K
  intro L hL
  obtain ⟨f, hfCore, hspec⟩ := inBM_NP_cookLevin_reduction hL
  obtain ⟨cf, kf, c0, k0, hL_DT⟩ :=
    inDTIME_of_polyManyOneRed hmono
      ⟨f, (polyWordFn_iff_corePolyTimeFn f).mpr hfCore, hspec⟩ hDT
  obtain ⟨c', d', hpl⟩ := polylog_comp_poly_bound c k d cf kf
  let K' := max k0 (kf * K)
  let C' := c0 + C * (cf + 1) ^ K + 10
  refine ⟨c', d', C', K', inDTIME_mono (fun n => ?_) hL_DT⟩
  set N := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have h1K' : 1 ≤ N ^ K' := Nat.one_le_pow _ _ hN1
  have h2pow : 2 ^ (c * (Nat.log2 (cf * N ^ kf + 2)) ^ k + d) ≤
      2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') :=
    Nat.pow_le_pow_right (by decide) (hpl n)
  have h2pos : 1 ≤ 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') := Nat.one_le_pow _ _ (by decide)
  have hpoly1 : (cf * N ^ kf + 1) ^ K ≤ (cf + 1) ^ K * N ^ K' := by
    have h1 : 1 ≤ N ^ kf := Nat.one_le_pow _ _ hN1
    have h2 : cf * N ^ kf + 1 ≤ (cf + 1) * N ^ kf := by nlinarith
    calc (cf * N ^ kf + 1) ^ K
        ≤ ((cf + 1) * N ^ kf) ^ K := Nat.pow_le_pow_left h2 K
      _ = (cf + 1) ^ K * (N ^ kf) ^ K := Nat.mul_pow _ _ _
      _ = (cf + 1) ^ K * N ^ (kf * K) := by rw [← Nat.pow_mul]
      _ ≤ (cf + 1) ^ K * N ^ K' :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_right _ _))
  have hc0 : c0 * N ^ k0 ≤ c0 * N ^ K' :=
    Nat.mul_le_mul_left c0 (Nat.pow_le_pow_right hN1 (le_max_left _ _))
  have hterm2 : 2 ^ (c * (Nat.log2 (cf * N ^ kf + 2)) ^ k + d) * (C * (cf * N ^ kf + 1) ^ K) ≤
      2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (C * (cf + 1) ^ K * N ^ K') := by
    calc _ ≤ 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (C * ((cf + 1) ^ K * N ^ K')) :=
          Nat.mul_le_mul h2pow (Nat.mul_le_mul_left C hpoly1)
      _ = _ := by ring
  have hring : 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (C' * N ^ K') =
      2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (c0 * N ^ K') +
      2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (C * (cf + 1) ^ K * N ^ K') +
      2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (10 * N ^ K') := by
    dsimp only [C']; ring
  have hc0' : c0 * N ^ k0 ≤ 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (c0 * N ^ K') :=
    le_trans hc0 (Nat.le_mul_of_pos_left _ h2pos)
  have h10 : 10 ≤ 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (10 * N ^ K') := by nlinarith
  omega

/-- **Flagship Theorem 3 (Buhrman–Hermo 1995 — `DTIME(2^{a(n)} · poly)` Advice & Density Dichotomy):**
Unites the exact scaling of self-reducible advice elimination across all four regimes:
1. **General `UnaryPolyComputable a`:** `SAT ∈ P / a(n) ⇒ SAT ∈ DTIME(2^{a(n)} · poly(n))`;
2. **Logarithmic / Super-Sparse (`≤_T^p`, `≤_d^p`, `≤_c^p`):** `SAT ∈ P / O(log n)` or
   `SAT ≤_T^p SuperSparse` forces **`P = NP`**;
3. **Polylogarithmic (`O(log^k n)`-bit-compressible sets under `≤_T^p`, `≤_d^p`, `≤_c^p`):**
   forces **`NP ⊆ DTIME(2^{O(log^k n)})`** (quasi-polynomial time);
4. **Subexponential (`O(n^{1/2})` advice):** `SAT ∈ P / O(n^{1/2})` forces
   **`SAT ∈ DTIME(2^{O(n^{1/2})} · poly(n))`**. -/
theorem bh95_polylog_density_subexp_collapse :
    -- (1) Exact general advice-enumeration scaling:
    (∀ (a : Nat → Nat), UnaryPolyComputable a →
      InPAdvice a SATCertificate.satWord →
      ∃ C K : Nat,
        InDTIME (fun n => 2 ^ (a n) * (C * (n + 1) ^ K)) SATCertificate.satWord) ∧
    -- (2) Logarithmic advice & super-sparse Turing hardness collapse `NP` to `P`:
    ((InPLog SATCertificate.satWord → ∀ L : Lang, InNP L ↔ InP L) ∧
     (∀ S : Lang, IsSuperSparse S → PolyTuringRed SATCertificate.satWord S →
       ∀ L : Lang, InNP L ↔ InP L)) ∧
    -- (3) `O(log^k n)`-bit-compressible Turing/disjunctive/conjunctive hardness yields quasi-poly NP:
    (∀ (c k d : Nat) (S : Lang),
      IsAdviceCompressible (fun m => c * (Nat.log2 (m + 2)) ^ k + d) S →
      (PolyTuringRed SATCertificate.satWord S ∨
        PolyDisjRed SATCertificate.satWord S ∨
        PolyConjRed SATCertificate.satWord S) →
      ∀ L : Lang, InNP L →
        ∃ c' d' C' K' : Nat,
          InDTIME (fun n => 2 ^ (c' * (Nat.log2 (n + 2)) ^ k + d') * (C' * (n + 1) ^ K')) L) ∧
    -- (4) `O(n^{1/2})` subexponential advice yields subexponential `DTIME(2^{O(n^{1/2})} · poly)`:
    (∀ c d : Nat,
      InPAdvice (fun n => c * Nat.sqrt n + d) SATCertificate.satWord →
      ∃ C K : Nat,
        InDTIME (fun n => 2 ^ (c * Nat.sqrt n + d) * (C * (n + 1) ^ K))
          SATCertificate.satWord) := by
  refine ⟨fun a ha hadv => bh95_sat_in_advice_implies_dtime ha hadv,
    ⟨bh95_sat_in_p_log_implies_p_eq_np, fun _ hS hred =>
      bh95_sat_turing_super_sparse_implies_p_eq_np hS hred⟩,
    fun c k d S hcomp hred => ?_,
    fun c d hadv => bh95_sat_in_advice_implies_dtime (unaryPolyComputable_sqrt c d) hadv⟩
  have hT : PolyTuringRed SATCertificate.satWord S := by
    rcases hred with h1 | h2 | h3
    · exact h1
    · exact polyDisjRed_implies_polyTuringRed h2
    · exact polyConjRed_implies_polyTuringRed h3
  obtain ⟨cm, km, hadv⟩ := bh95_compressible_turing_to_advice hT hcomp
  obtain ⟨c1, d1, hpl⟩ := polylog_comp_poly_bound c k d cm km
  exact bh95_polylog_advice_implies_np_quasipoly (inPAdvice_mono hpl hadv)

end PNP.BH95SuperSparseCollapseCore
