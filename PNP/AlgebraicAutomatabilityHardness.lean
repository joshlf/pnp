/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TreeRefAndBlockDegreeLB
import PNP.ResolutionAutomatabilityHardness

/-!
# `NP`-Hardness of Automating Nullstellensatz and Polynomial Calculus (`NS` & `PCR`)

This module completes the mechanization of Susanna F. de Rezende, Mika Göös, Jakob Nordström,
Toniann Pitassi, Robert Robere, and Dmitry Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2,
*"Automating Algebraic Proof Systems is `NP`-Hard"*) over clocked `BinaryMachine` verifiers
(`SATCertificate.satWord`), unifying algebraic proof-automatability hardness with the Resolution and
Extended Frege automatability landscape.

## Main Constructions and Results

1. **Polynomial-Time Word-Level Compiler (`treeRefCNFW`, `algAutomateReductionW`):**
   - Implements bounded unary subtraction (`unarySubW`), Euclidean division/remainder
     (`unaryDivModW`), general polynomial-bounded `pairListFlatMapW` closure
     (`core_pairListFlatMapW_any`), exact word-level variable and block encoders (`mkTrCtx`,
     `trBlockOfW`), the six clause families of `baseTreeRefCNF` (`baseTreeRefCNFW`), and zero-loop
     width-`≤ 3` block-lifting (`blockLiftClause3W`, `treeRefCNFW`).
   - Proves `core_algAutomateReductionW Cs : CorePolyTimeFn (algAutomateReductionW Cs)`,
     `algAutomateReductionW_spec`, and parameter-uniform output and witness bounds
     (`algAutomateReductionW_universal_bounds`).
2. **`NP`-Hardness of Automating `NS` and `PCR` (`automating_ns_is_np_hard`,
   `automating_pcr_is_np_hard`):**
   - `automating_ns_is_np_hard : Automatable nsF2Verifier → SATCertificate.InP SATCertificate.satWord`
   - `automating_pcr_is_np_hard : Automatable pcrF2Verifier → SATCertificate.InP SATCertificate.satWord`
3. **Arbitrary-Field Gap & Unified Proof-Automatability Atlas
   (`algebraic_automatability_field_gap`, `proof_automatability_unified_atlas`):**
   - Packages the arbitrary-field `[Field K]` degree and monomial-size dichotomy on `treeRefCNF F s`
     together with a unified synthesis spanning `DAGRes` (`dagResVerifier`), Nullstellensatz
     (`nsF2Verifier`), Polynomial Calculus with Resolution (`pcrF2Verifier`), and Extended Frege
     (`SimulatesEF`).

*Historical note:* Revision 1 of `ECCC TR20-064` initially claimed an analogous `NP`-hardness
result for Sherali–Adams (`SA`), which was formally retracted in Revision 2 and the *STOC 2021*
proceedings version. All theorems in this development strictly target Nullstellensatz (`NS`) and
Polynomial Calculus (`PC` / `PCR`).
-/

namespace PNP.AlgebraicAutomatabilityHardness

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.IdealProofSystem
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.RRefReflectionCore (mkPairs)
open PNP.BinarySATToCanonicalCNF
open PNP.ResolutionAutomatabilityHardness
  (liftCNF liftCNF_length encodeCNFW_liftCNF eval_liftCNF_iff unsat_liftCNF_of_not_sat
    automating_resolution_is_np_hard)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.AlgebraicF2PolyWordCore
open PNP.AlgebraicProofVerifiers
open PNP.TreeRefAndBlockDegreeLB

/-! ## Section 1: Word-Level `CorePolyTimeFn` Compiler for `treeRefCNF` -/

section TreeRefWordCompiler

private theorem alg_cons_unary (n : Nat) : true :: unary n = unary (n + 1) := by
  simp [unary, List.replicate_succ]

private theorem alg_unaryPredW_eq (n : Nat) : unaryPredW (unary n) = unary (n - 1) := by
  cases n with
  | zero => rfl
  | succ k => simp [unaryPredW, unary, List.replicate_succ]

private theorem alg_unaryPredW_len_le (w : BWord) : (unaryPredW w).length ≤ max w.length 1 := by
  dsimp only [unaryPredW]
  split_ifs
  · simp
  · simp only [List.length_tail]; omega

private theorem alg_pairWord_isEmpty (a b : BWord) : (pairWord a b).isEmpty = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hnil := List.isEmpty_iff.mp h
  have hlen := congrArg List.length hnil
  rw [pairWord_length, List.length_nil] at hlen
  omega

private theorem alg_beq_unary_iff (a b : Nat) : (unary a == unary b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    exact fun he => h (unary_inj he)

/-- Clamps a unary numeral `sW` to `max s 1` (`[true, false]` when `sW = [false]`). -/
def unaryMax1W (sW : BWord) : BWord :=
  if sW == [false] then [true, false] else sW

/-- Exact specification of `unaryMax1W` on canonical `unary` words. -/
@[simp] theorem unaryMax1W_eq (s : Nat) : unaryMax1W (unary s) = unary (max s 1) := by
  cases s with
  | zero => rfl
  | succ k =>
      have hne : (unary (k + 1) == [false]) = false := by simp [unary, List.replicate_succ]
      simp [unaryMax1W, hne]

/-- `unaryMax1W` preserves `CorePolyTimeFn`. -/
theorem core_unaryMax1W_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryMax1W (f x)) :=
  (core_ite (core_eq hf (core_const [false])) (core_const [true, false]) hf).of_eq fun x => by
    dsimp only [unaryMax1W]; simp only [head?_singleton_eq]

/-- Truncated unary subtraction `a - b` computed by iterating `unaryPredW` over the `true` bits of
`bW`. -/
def unarySubW (aW bW : BWord) : BWord :=
  bW.foldl (fun acc b => if b then unaryPredW acc else acc) aW

/-- Exact specification of `unarySubW` on canonical `unary` numerals. -/
@[simp] theorem unarySubW_eq (a b : Nat) : unarySubW (unary a) (unary b) = unary (a - b) := by
  dsimp only [unarySubW]
  have hrep : ∀ (k x : Nat),
      (List.replicate k true).foldl (fun acc bit => if bit then unaryPredW acc else acc)
        (unary x) = unary (x - k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [List.replicate_succ, List.foldl_cons]
        simp only [↓reduceIte]
        rw [alg_unaryPredW_eq, ih, Nat.sub_sub]
        congr 1; omega
  rw [show unary b = List.replicate b true ++ [false] by simp [unary],
    List.foldl_append, hrep b a]
  rfl

/-- `unarySubW` preserves `CorePolyTimeFn`. -/
theorem core_unarySubW_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => unarySubW (fa u) (fb u)) := by
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound ha
  let stepFn : Bool → BWord → BWord → BWord := fun bit acc _ =>
    if bit then unaryPredW acc else acc
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_bool_of core_fst)
      (core_unaryPred_of (core_fst_of core_snd))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [stepFn]
      cases fstWord p with
      | nil => simp
      | cons b _ => cases b <;> simp
  exact core_loopBits_bounded hb ha hstep
    (fun u acc => acc.length ≤ (fa u).length + 1)
    (Ca + 1) Da
    (fun _ => Nat.le_succ _)
    (fun u bit acc hle => by
      have ha_bd := hCa u
      have h1 : 1 ≤ (u.length + 1) ^ Da := Nat.pow_pos (Nat.succ_pos _)
      refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
      cases bit
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hle
      · simp only [↓reduceIte]
        have hp := alg_unaryPredW_len_le acc
        omega)

private def unaryDivModStep (st dW : BWord) : BWord :=
  match fstWord st with
  | [] => st
  | false :: rest => pairWord rest (sndWord st)
  | true :: rest =>
      let qr := sndWord st
      let r1 := true :: sndWord qr
      if unaryLeW dW r1 then
        pairWord rest (pairWord (true :: fstWord qr) [false])
      else
        pairWord rest (pairWord (fstWord qr) r1)

/-- Simultaneous unary quotient and remainder `pairWord (unary (v / d)) (unary (v % d))` computed by
single-pass stepping over `vW`. -/
def unaryDivModW (vW dW : BWord) : BWord :=
  sndWord (vW.foldl (fun st _ => unaryDivModStep st dW)
    (pairWord vW (pairWord [false] [false])))

/-- Exact specification of `unaryDivModW` on `unary v` and `unary d` when `0 < d`. -/
theorem unaryDivModW_eq (v d : Nat) (hd : 0 < d) :
    unaryDivModW (unary v) (unary d) = pairWord (unary (v / d)) (unary (v % d)) := by
  dsimp only [unaryDivModW]
  have hgen : ∀ (rem : BWord) (q r : Nat), r < d →
      rem.foldl (fun st _ => unaryDivModStep st (unary d))
        (pairWord rem (pairWord (unary q) (unary r))) =
      pairWord []
        (rem.foldl (fun qr b =>
          if b then
            let r1 := true :: sndWord qr
            if unaryLeW (unary d) r1 then pairWord (true :: fstWord qr) [false]
            else pairWord (fstWord qr) r1
          else qr) (pairWord (unary q) (unary r))) := by
    intro rem
    induction rem with
    | nil => intro _ _ _; rfl
    | cons b bs ih =>
        intro q r hr
        rw [List.foldl_cons, List.foldl_cons]
        cases b
        · have hst : unaryDivModStep (pairWord (false :: bs) (pairWord (unary q) (unary r)))
              (unary d) = pairWord bs (pairWord (unary q) (unary r)) := by
            simp [unaryDivModStep, fstWord_pairWord, sndWord_pairWord]
          rw [hst]; simpa using ih q r hr
        · simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          rw [alg_cons_unary, unaryLeW_eq]
          by_cases hle : d ≤ r + 1
          · have hst : unaryDivModStep (pairWord (true :: bs) (pairWord (unary q) (unary r)))
                (unary d) = pairWord bs (pairWord (unary (q + 1)) (unary 0)) := by
              dsimp only [unaryDivModStep]
              rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                alg_cons_unary, unaryLeW_eq]
              simp only [hle, decide_true, ↓reduceIte, alg_cons_unary]
              rfl
            simp only [hle, decide_true, ↓reduceIte]
            rw [hst, alg_cons_unary, show ([false] : BWord) = unary 0 from rfl]
            exact ih (q + 1) 0 hd
          · have hst : unaryDivModStep (pairWord (true :: bs) (pairWord (unary q) (unary r)))
                (unary d) = pairWord bs (pairWord (unary q) (unary (r + 1))) := by
              dsimp only [unaryDivModStep]
              rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                alg_cons_unary, unaryLeW_eq]
              simp [hle]
            simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hst]
            exact ih q (r + 1) (by omega)
  have h0 := hgen (unary v) 0 0 hd
  rw [show ([false] : BWord) = unary 0 from rfl, h0, sndWord_pairWord]
  have hrep : ∀ k : Nat,
      (List.replicate k true).foldl (fun qr b =>
        if b then
          let r1 := true :: sndWord qr
          if unaryLeW (unary d) r1 then pairWord (true :: fstWord qr) [false]
          else pairWord (fstWord qr) r1
        else qr) (pairWord (unary 0) (unary 0)) =
      pairWord (unary (k / d)) (unary (k % d)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord, alg_cons_unary, unaryLeW_eq]
        have hr_lt : k % d < d := Nat.mod_lt k hd
        have hdm : d * (k / d) + k % d = k := Nat.div_add_mod k d
        by_cases hle : d ≤ k % d + 1
        · have hrd : k % d + 1 = d := by omega
          have hk1 : k + 1 = (k / d + 1) * d := by
            calc k + 1 = d * (k / d) + (k % d + 1) := by omega
              _ = d * (k / d) + d := by rw [hrd]
              _ = (k / d + 1) * d := by ring
          simp only [hle, decide_true, ↓reduceIte]
          rw [hk1, Nat.mul_div_cancel _ hd, Nat.mul_mod_left]
          rfl
        · have hr1_lt : k % d + 1 < d := by omega
          have hk1 : k + 1 = (k % d + 1) + d * (k / d) := by omega
          simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hk1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr1_lt, Nat.zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
  rw [show unary v = List.replicate v true ++ [false] by simp [unary],
    List.foldl_append, hrep v]
  rfl

/-- `unaryDivModW` preserves `CorePolyTimeFn`. -/
theorem core_unaryDivModW_of {fv fd : BWord → BWord}
    (hv : CorePolyTimeFn fv) (hd : CorePolyTimeFn fd) :
    CorePolyTimeFn (fun u => unaryDivModW (fv u) (fd u)) := by
  obtain ⟨Cv, Dv, hCv⟩ := core_out_len_bound hv
  let stepFn : Bool → BWord → BWord → BWord := fun _ st u => unaryDivModStep st (fd u)
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_rem := core_fst_of p_st
    let p_qr := core_snd_of p_st
    let p_q := core_fst_of p_qr
    let p_r := core_snd_of p_qr
    let p_r1 := core_consBit_of p_r true
    let p_rest := core_tailW_of p_rem
    refine (core_ite (core_isNil_of p_rem) p_st
      (core_ite (core_headBit_bool_of p_rem)
        (core_ite (core_unaryLeW_of (core_comp hd p_u) p_r1)
          (core_pair p_rest (core_pair (core_consBit_of p_q true) (core_const [false])))
          (core_pair p_rest (core_pair p_q p_r1)))
        (core_pair p_rest p_qr))).of_eq fun p => ?_
    dsimp only [stepFn, unaryDivModStep]
    cases fstWord (fstWord (sndWord p)) with
    | nil => simp
    | cons b _ =>
        cases b
        · simp
        · cases unaryLeW (fd (sndWord (sndWord p)))
            (true :: sndWord (sndWord (fstWord (sndWord p)))) <;> simp
  have hloop := core_loopBits_bounded hv
    (core_pair hv (core_const (pairWord [false] [false]))) hstep
    (fun u st => ∃ rem qW rW, st = pairWord rem (pairWord qW rW) ∧
      1 ≤ rW.length ∧ rem.length + qW.length + rW.length ≤ (fv u).length + 2)
    (4 * Cv + 12) Dv
    (fun u => ⟨fv u, [false], [false], rfl, by simp, by simp⟩)
    (fun u _ st ⟨rem, qW, rW, hst, hr1, hsum⟩ => by
      subst hst
      have hv_bd := hCv u
      have h1 : 1 ≤ (u.length + 1) ^ Dv := Nat.pow_pos (Nat.succ_pos _)
      have hbd : (pairWord rem (pairWord qW rW)).length ≤
          (4 * Cv + 12) * (u.length + 1) ^ Dv := by
        rw [pairWord_length, pairWord_length]
        have hlin : 2 * rem.length + (2 * qW.length + rW.length + 1) + 1 ≤
            4 * (fv u).length + 12 := by omega
        have h4 : 4 * (fv u).length ≤ 4 * Cv * (u.length + 1) ^ Dv := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hv_bd
        rw [Nat.add_mul]; omega
      refine ⟨hbd, ?_⟩
      dsimp only [stepFn, unaryDivModStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], qW, rW, rfl, hr1, hsum⟩
      | cons b rest =>
          cases b
          · exact ⟨rest, qW, rW, rfl, hr1, by simp only [List.length_cons] at hsum; omega⟩
          · rw [fstWord_pairWord, sndWord_pairWord]
            split_ifs
            · exact ⟨rest, true :: qW, [false], rfl, by simp,
                by simp only [List.length_cons, List.length_nil] at hsum ⊢; omega⟩
            · exact ⟨rest, qW, true :: rW, rfl, by simp,
                by simp only [List.length_cons] at hsum ⊢; omega⟩)
  exact core_snd_of hloop

/-- General `CorePolyTimeFn` closure for `pairListFlatMapW g (xsFn v) (uFn v)` without manual
item-length hypotheses, exploiting `2 * item.length + 1 ≤ (xsFn v).length` from
`core_pairListStateFoldl`. -/
theorem core_pairListFlatMapW_any {xsFn uFn : BWord → BWord} {g : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hg : CorePolyTimeFn (fun p => g (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun v => pairListFlatMapW g (xsFn v) (uFn v)) := by
  have hrev := core_pairListReverseW_of hxs
  obtain ⟨Cr, Dr, hCr⟩ := core_out_len_bound hrev
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound hu
  obtain ⟨Cg, Dg, hCg⟩ := core_out_len_bound hg
  let Din := max Dr Du
  let Cin := Cr + Cu + 2
  let Dg_out := Din * Dg
  let Cg_out := Cg * Cin ^ Dg + 1
  let step : BWord → BWord → BWord → BWord := fun item st v => pairListConcatW (g item (uFn v)) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pairListConcatW_of
      (core_comp hg (core_pair core_fst (core_comp hu (core_snd_of core_snd))))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]; simp only [fstWord_pairWord, sndWord_pairWord]
  let W : BWord → Nat := fun v => Cg_out * (v.length + 1) ^ Dg_out
  have hg_item_le : ∀ v item, 2 * item.length + 1 ≤ (pairListReverseW (xsFn v)).length →
      (g item (uFn v)).length ≤ W v := by
    intro v item hitem
    have h1_in : 1 ≤ (v.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
    have hr_v : (pairListReverseW (xsFn v)).length ≤ Cr * (v.length + 1) ^ Din :=
      le_trans (hCr v) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Dr Du)))
    have hu_v : (uFn v).length ≤ Cu * (v.length + 1) ^ Din :=
      le_trans (hCu v) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Dr Du)))
    have hp_len : (pairWord item (uFn v)).length + 1 ≤ Cin * (v.length + 1) ^ Din := by
      rw [pairWord_length]
      have hd : Cin * (v.length + 1) ^ Din =
          Cr * (v.length + 1) ^ Din + Cu * (v.length + 1) ^ Din + 2 * (v.length + 1) ^ Din := by
        dsimp only [Cin]; simp only [Nat.add_mul]
      omega
    have hpow := Nat.pow_le_pow_left hp_len Dg
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hgv := le_trans (hCg (pairWord item (uFn v))) (Nat.mul_le_mul_left Cg hpow)
    rw [fstWord_pairWord, sndWord_pairWord, ← Nat.mul_assoc] at hgv
    dsimp only [W, Cg_out, Dg_out]
    exact le_trans hgv (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hfold := core_pairListStateFoldl hrev (core_const []) hstep
    (fun v st remLen => st.length + W v * remLen ≤ W v * (pairListReverseW (xsFn v)).length)
    (Cg_out * Cr) (Dg_out + Dr)
    (fun _ => by simp)
    (fun v st remLen _ hP => by
      have hr := hCr v
      have hmul : W v * (pairListReverseW (xsFn v)).length ≤
          (Cg_out * Cr) * (v.length + 1) ^ (Dg_out + Dr) := by
        calc W v * (pairListReverseW (xsFn v)).length
            ≤ (Cg_out * (v.length + 1) ^ Dg_out) * (Cr * (v.length + 1) ^ Dr) :=
              Nat.mul_le_mul (le_refl _) hr
          _ = (Cg_out * Cr) * (v.length + 1) ^ (Dg_out + Dr) := by
              rw [Nat.pow_add]; ring
      omega)
    (fun v item st remLen remNext hlt hrem hP => by
      dsimp only [step]
      have hc := pairListConcatW_length_le (g item (uFn v)) st
      have hgi := hg_item_le v item (by omega)
      have hdiff : 1 ≤ remLen - remNext := by omega
      have hsplit : W v * remLen = W v * (remLen - remNext) + W v * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hW1 : W v ≤ W v * (remLen - remNext) := Nat.le_mul_of_pos_right _ hdiff
      omega)
  exact hfold.of_eq fun _ => rfl

/-! ### Packed Context Word `mkTrCtx`, Variable Offsets, and `trBlockOfW` -/

private def tctxN (tctx : BWord) : BWord := fstWord (fstWord tctx)
private def tctxM (tctx : BWord) : BWord := fstWord (sndWord (fstWord tctx))
private def tctxP (tctx : BWord) : BWord := fstWord (sndWord (sndWord (fstWord tctx)))
private def tctxCNF (tctx : BWord) : BWord := sndWord (sndWord (sndWord (fstWord tctx)))
private def tctxCore (tctx : BWord) : BWord := fstWord (sndWord tctx)
private def tctxStride (tctx : BWord) : BWord := fstWord (sndWord (sndWord tctx))
private def tctxBlkStride (tctx : BWord) : BWord := fstWord (sndWord (sndWord (sndWord tctx)))
private def tctxBaseVars (tctx : BWord) : BWord :=
  fstWord (sndWord (sndWord (sndWord (sndWord tctx))))
private def tctxLiftedVars (tctx : BWord) : BWord :=
  sndWord (sndWord (sndWord (sndWord (sndWord tctx))))

/-- Packs `(nW, pW, cnfW)` together with all precomputed unary strides and variable counts for
`treeRefCNF`. -/
def mkTrCtx (nW pW cnfW : BWord) : BWord :=
  let mW := pairListLenW cnfW
  let coreW := true :: unaryAddW nW nW
  let auxTailW := unaryAddW (unaryMulW (unary 6) pW)
    (unaryAddW (unaryAddW mW mW) (unary 4))
  let strideW := unaryAddW coreW auxTailW
  let blkStrideW := true :: auxTailW
  let slotsW := unaryMulW (true :: nW) pW
  let baseVarsW := unaryMulW slotsW strideW
  let blocksW := unaryMulW slotsW blkStrideW
  let liftedVarsW := unaryAddW (unaryAddW baseVarsW baseVarsW) blocksW
  pairWord (pairWord nW (pairWord mW (pairWord pW cnfW)))
    (pairWord coreW (pairWord strideW (pairWord blkStrideW (pairWord baseVarsW liftedVarsW))))

/-- `mkTrCtx` preserves `CorePolyTimeFn`. -/
theorem core_mkTrCtx {fn fp fc : BWord → BWord}
    (hfn : CorePolyTimeFn fn) (hfp : CorePolyTimeFn fp) (hfc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun u => mkTrCtx (fn u) (fp u) (fc u)) := by
  have hm := core_pairListLenW_of hfc
  have hcore := core_consBit_of (core_unaryAdd_of hfn hfn) true
  have haux := core_unaryAdd_of (core_unaryMul_of (core_const (unary 6)) hfp)
    (core_unaryAdd_of (core_unaryAdd_of hm hm) (core_const (unary 4)))
  have hstride := core_unaryAdd_of hcore haux
  have hblkStride := core_consBit_of haux true
  have hslots := core_unaryMul_of (core_consBit_of hfn true) hfp
  have hbase := core_unaryMul_of hslots hstride
  have hblks := core_unaryMul_of hslots hblkStride
  have hlifted := core_unaryAdd_of (core_unaryAdd_of hbase hbase) hblks
  exact core_pair (core_pair hfn (core_pair hm (core_pair hfp hfc)))
    (core_pair hcore (core_pair hstride (core_pair hblkStride (core_pair hbase hlifted))))

private theorem core_tctxN {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxN (ft u)) := core_fst_of (core_fst_of ht)
private theorem core_tctxM {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxM (ft u)) := core_fst_of (core_snd_of (core_fst_of ht))
private theorem core_tctxP {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxP (ft u)) :=
  core_fst_of (core_snd_of (core_snd_of (core_fst_of ht)))
private theorem core_tctxCNF {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxCNF (ft u)) :=
  core_snd_of (core_snd_of (core_snd_of (core_fst_of ht)))
private theorem core_tctxCore {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxCore (ft u)) := core_fst_of (core_snd_of ht)
private theorem core_tctxStride {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxStride (ft u)) := core_fst_of (core_snd_of (core_snd_of ht))
private theorem core_tctxBlkStride {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxBlkStride (ft u)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of ht)))
private theorem core_tctxBaseVars {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxBaseVars (ft u)) :=
  core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of ht))))
private theorem core_tctxLiftedVars {ft : BWord → BWord} (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun u => tctxLiftedVars (ft u)) :=
  core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of ht))))

private structure TrCtxOK {n : Nat} (F : CNF n) (P : Nat) (tctx : BWord) : Prop where
  hN : tctxN tctx = unary n
  hM : tctxM tctx = unary F.length
  hP : tctxP tctx = unary P
  hCNF : tctxCNF tctx = encodeCNFW F
  hCore : tctxCore tctx = unary (1 + 2 * n)
  hStride : tctxStride tctx = unary (treeRefStride n F.length P)
  hBlkStride : tctxBlkStride tctx = unary (treeRefBlockStride F.length P)
  hBaseVars : tctxBaseVars tctx = unary (treeRefBaseVars n F.length P)
  hLiftedVars : tctxLiftedVars tctx = unary (treeRefLiftedVars n F.length P)

private theorem mkTrCtx_ok {n : Nat} (F : CNF n) (P : Nat) :
    TrCtxOK F P (mkTrCtx (unary n) (unary P) (encodeCNFW F)) := by
  have hmW : pairListLenW (encodeCNFW F) = unary F.length := by
    dsimp only [encodeCNFW]
    rw [pairListLenW_encode, List.length_map]
  dsimp only [mkTrCtx]
  rw [hmW]
  simp only [alg_cons_unary, unaryAddW_eq, unaryMulW_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tctxN, fstWord_pairWord]
  · simp [tctxM, fstWord_pairWord, sndWord_pairWord]
  · simp [tctxP, fstWord_pairWord, sndWord_pairWord]
  · simp [tctxCNF, fstWord_pairWord, sndWord_pairWord]
  · simp only [tctxCore, fstWord_pairWord, sndWord_pairWord]
    congr 1; ring
  · simp only [tctxStride, treeRefStride, fstWord_pairWord, sndWord_pairWord]
    congr 1; ring
  · simp only [tctxBlkStride, treeRefBlockStride, fstWord_pairWord, sndWord_pairWord]
    congr 1; ring
  · simp only [tctxBaseVars, treeRefBaseVars, treeRefStride, fstWord_pairWord, sndWord_pairWord]
    congr 1; ring
  · simp only [tctxLiftedVars, treeRefLiftedVars, treeRefBaseVars, treeRefBlocks, treeRefStride,
      treeRefBlockStride, sndWord_pairWord]
    congr 1; ring

/-- Word-level slot-base offset `((ℓ * P + h) * stride) + off` producing `unary (mkTreeRefVar ...)`. -/
def trSlotVarW (tctx ℓW hW offW : BWord) : BWord :=
  let slotW := unaryAddW (unaryMulW ℓW (tctxP tctx)) hW
  unaryAddW (unaryMulW slotW (tctxStride tctx)) offW

private theorem core_trSlotVarW_of {ft fℓ fh fo : BWord → BWord}
    (ht : CorePolyTimeFn ft) (hℓ : CorePolyTimeFn fℓ)
    (hh : CorePolyTimeFn fh) (ho : CorePolyTimeFn fo) :
    CorePolyTimeFn (fun u => trSlotVarW (ft u) (fℓ u) (fh u) (fo u)) :=
  core_unaryAdd_of
    (core_unaryMul_of (core_unaryAdd_of (core_unaryMul_of hℓ (core_tctxP ht)) hh)
      (core_tctxStride ht))
    ho

private theorem trSlotVarW_eq {n P : Nat} {F : CNF n} {tctx : BWord} (hc : TrCtxOK F P tctx)
    (ℓ : Fin (n + 1)) (h : Fin P) (off : Nat) (hoff : off < treeRefStride n F.length P) :
    trSlotVarW tctx (unary ℓ.val) (unary h.val) (unary off) =
      unary (mkTreeRefVar (n := n) (m := F.length) ℓ h off hoff).val := by
  dsimp only [trSlotVarW, mkTreeRefVar, treeRefSlotIdx]
  rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]

/-- Word-level block map `trBlockOfW tctx vW` computing `unary (treeRefBlockOf n m P v).val`. -/
def trBlockOfW (tctx vW : BWord) : BWord :=
  let dm := unaryDivModW vW (tctxStride tctx)
  let sIdxW := fstWord dm
  let offW := sndWord dm
  let baseBlkW := unaryMulW sIdxW (tctxBlkStride tctx)
  if unaryLeW (true :: offW) (tctxCore tctx) then
    baseBlkW
  else
    unaryAddW baseBlkW (true :: unarySubW offW (tctxCore tctx))

private theorem core_trBlockOfW_of {ft fv : BWord → BWord}
    (ht : CorePolyTimeFn ft) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => trBlockOfW (ft u) (fv u)) := by
  have hdm := core_unaryDivModW_of hv (core_tctxStride ht)
  have hsIdx := core_fst_of hdm
  have hoff := core_snd_of hdm
  have hbase := core_unaryMul_of hsIdx (core_tctxBlkStride ht)
  have hcond := core_unaryLeW_of (core_consBit_of hoff true) (core_tctxCore ht)
  have helse := core_unaryAdd_of hbase
    (core_consBit_of (core_unarySubW_of hoff (core_tctxCore ht)) true)
  exact (core_ite hcond hbase helse).of_eq fun u => by
    dsimp only [trBlockOfW]
    cases unaryLeW (true :: sndWord (unaryDivModW (fv u) (tctxStride (ft u))))
      (tctxCore (ft u)) <;> simp

private theorem trBlockOfW_eq {n P : Nat} {F : CNF n} {tctx : BWord} (hc : TrCtxOK F P tctx)
    (v : Fin (treeRefBaseVars n F.length P)) :
    trBlockOfW tctx (unary v.val) = unary (treeRefBlockOf n F.length P v).val := by
  dsimp only [trBlockOfW, treeRefBlockOf, mkTreeRefBlock]
  rw [hc.hStride, hc.hBlkStride, hc.hCore,
    unaryDivModW_eq v.val (treeRefStride n F.length P) (treeRefStride_pos n F.length P),
    fstWord_pairWord, sndWord_pairWord, alg_cons_unary, unaryLeW_eq, unaryMulW_eq]
  by_cases hcore : v.val % treeRefStride n F.length P < 1 + 2 * n
  · have hle : v.val % treeRefStride n F.length P + 1 ≤ 1 + 2 * n := hcore
    simp [hcore, hle]
  · have hnot : ¬ (v.val % treeRefStride n F.length P + 1 ≤ 1 + 2 * n) := hcore
    simp only [hcore, ↓reduceDIte, hnot, decide_false, Bool.false_eq_true, ↓reduceIte,
      unarySubW_eq, alg_cons_unary, unaryAddW_eq]
    congr 1; omega

/-! ### Word-Level Encoders for the Six Clause Families of `baseTreeRefCNF` -/

private def litEncW (sgn : Bool) (vW : BWord) : BWord :=
  pairWord [sgn] vW

private def clause1W (s₀ : Bool) (v₀ : BWord) : BWord :=
  pairWord (litEncW s₀ v₀) []

private def clause2W (s₀ : Bool) (v₀ : BWord) (s₁ : Bool) (v₁ : BWord) : BWord :=
  pairWord (litEncW s₀ v₀) (pairWord (litEncW s₁ v₁) [])

private def clause3W (s₀ : Bool) (v₀ : BWord) (s₁ : Bool) (v₁ : BWord)
    (s₂ : Bool) (v₂ : BWord) : BWord :=
  pairWord (litEncW s₀ v₀) (pairWord (litEncW s₁ v₁) (pairWord (litEncW s₂ v₂) []))

private theorem core_litEncW (sgn : Bool) {fv : BWord → BWord} (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => litEncW sgn (fv u)) :=
  core_pair (core_const [sgn]) hv

private theorem core_clause1W (s₀ : Bool) {fv₀ : BWord → BWord} (hv₀ : CorePolyTimeFn fv₀) :
    CorePolyTimeFn (fun u => clause1W s₀ (fv₀ u)) :=
  core_pair (core_litEncW s₀ hv₀) (core_const [])

private theorem core_clause2W (s₀ : Bool) {fv₀ : BWord → BWord} (hv₀ : CorePolyTimeFn fv₀)
    (s₁ : Bool) {fv₁ : BWord → BWord} (hv₁ : CorePolyTimeFn fv₁) :
    CorePolyTimeFn (fun u => clause2W s₀ (fv₀ u) s₁ (fv₁ u)) :=
  core_pair (core_litEncW s₀ hv₀) (core_pair (core_litEncW s₁ hv₁) (core_const []))

private theorem core_clause3W (s₀ : Bool) {fv₀ : BWord → BWord} (hv₀ : CorePolyTimeFn fv₀)
    (s₁ : Bool) {fv₁ : BWord → BWord} (hv₁ : CorePolyTimeFn fv₁)
    (s₂ : Bool) {fv₂ : BWord → BWord} (hv₂ : CorePolyTimeFn fv₂) :
    CorePolyTimeFn (fun u => clause3W s₀ (fv₀ u) s₁ (fv₁ u) s₂ (fv₂ u)) :=
  core_pair (core_litEncW s₀ hv₀)
    (core_pair (core_litEncW s₁ hv₁) (core_pair (core_litEncW s₂ hv₂) (core_const [])))

private theorem encodeCNFW_append {N : Nat} (A B : CNF N) :
    encodeCNFW (A ++ B) = pairListConcatW (encodeCNFW A) (encodeCNFW B) := by
  simp only [encodeCNFW, List.map_append, pairListConcatW_encode]

private theorem natRangeW_eq_fin (k : Nat) :
    natRangeW (unary k) = encodePairList ((List.finRange k).map fun i => unary i.val) := by
  rw [natRangeW_eq, ← finRange_map_val k, List.map_map]
  rfl

private theorem finRange_flatMap_mkPairs {A B : Nat} {α : Type} (g : Fin A → Fin B → List α) :
    ((List.finRange A).flatMap fun a => (List.finRange B).flatMap fun b => g a b) =
      (mkPairs A B).flatMap fun p => g p.1 p.2 := by
  dsimp only [mkPairs]
  induction List.finRange A with
  | nil => rfl
  | cons a rs ih =>
      simp only [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_map]

private theorem list_flatMap_singleton_eq_map {α β : Type} (xs : List α) (f : α → β) :
    (xs.flatMap fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private def disjointSumQuadW (zcW znW ejW : BWord) : BWord :=
  pairWord (clause2W false zcW false ejW)
    (pairWord (clause2W false zcW true znW)
      (pairWord (clause2W false ejW true znW)
        (pairWord (clause3W false znW true zcW true ejW) [])))

private theorem core_disjointSumQuadW {fzc fzn fej : BWord → BWord}
    (hzc : CorePolyTimeFn fzc) (hzn : CorePolyTimeFn fzn) (hej : CorePolyTimeFn fej) :
    CorePolyTimeFn (fun u => disjointSumQuadW (fzc u) (fzn u) (fej u)) :=
  core_pair (core_clause2W false hzc false hej)
    (core_pair (core_clause2W false hzc true hzn)
      (core_pair (core_clause2W false hej true hzn)
        (core_pair (core_clause3W false znW_fn true hzc true hej) (core_const []))))
where
  znW_fn := hzn

private def disjointSumWrapW (z0W midW zKW totW : BWord) : BWord :=
  pairListConcatW
    (pairListConcatW (pairWord (clause1W false z0W) []) midW)
    (pairWord (clause2W false zKW true totW)
      (pairWord (clause2W false totW true zKW) []))

private theorem core_disjointSumWrapW {fz0 fmid fzK ftot : BWord → BWord}
    (hz0 : CorePolyTimeFn fz0) (hmid : CorePolyTimeFn fmid)
    (hzK : CorePolyTimeFn fzK) (htot : CorePolyTimeFn ftot) :
    CorePolyTimeFn (fun u => disjointSumWrapW (fz0 u) (fmid u) (fzK u) (ftot u)) :=
  core_pairListConcatW_of
    (core_pairListConcatW_of (core_pair (core_clause1W false hz0) (core_const [])) hmid)
    (core_pair (core_clause2W false hzK true htot)
      (core_pair (core_clause2W false htot true hzK) (core_const [])))

private def affineDisjointSumStepW (jW ctx : BWord) : BWord :=
  let baseZW := fstWord ctx
  let baseItemW := sndWord ctx
  disjointSumQuadW
    (unaryAddW baseZW jW)
    (unaryAddW baseZW (true :: jW))
    (unaryAddW baseItemW jW)

private def affineDisjointSumW (kW baseZW baseItemW totW : BWord) : BWord :=
  let midW := pairListFlatMapW affineDisjointSumStepW (natRangeW kW) (pairWord baseZW baseItemW)
  disjointSumWrapW baseZW midW (unaryAddW baseZW kW) totW

private theorem core_affineDisjointSumW_of {fk fbz fbi ftot : BWord → BWord}
    (hk : CorePolyTimeFn fk) (hbz : CorePolyTimeFn fbz)
    (hbi : CorePolyTimeFn fbi) (htot : CorePolyTimeFn ftot) :
    CorePolyTimeFn (fun u => affineDisjointSumW (fk u) (fbz u) (fbi u) (ftot u)) := by
  have hstep : CorePolyTimeFn (fun p => affineDisjointSumStepW (fstWord p) (sndWord p)) :=
    core_disjointSumQuadW
      (core_unaryAdd_of (core_fst_of core_snd) core_fst)
      (core_unaryAdd_of (core_fst_of core_snd) (core_consBit_of core_fst true))
      (core_unaryAdd_of (core_snd_of core_snd) core_fst)
  have hmid := core_pairListFlatMapW_any (core_natRangeW_of hk) (core_pair hbz hbi) hstep
  exact core_disjointSumWrapW hbz hmid (core_unaryAdd_of hbz hk) htot

private theorem affineDisjointSumW_eq {N : Nat} (K : Nat)
    (z : Fin (K + 1) → Fin N) (item : Fin K → Fin N) (tot : Fin N)
    (baseZ baseItem : Nat)
    (hz : ∀ j : Fin (K + 1), (z j).val = baseZ + j.val)
    (hitem : ∀ j : Fin K, (item j).val = baseItem + j.val) :
    affineDisjointSumW (unary K) (unary baseZ) (unary baseItem) (unary tot.val) =
      encodeCNFW (disjointSumClauses K z item tot) := by
  dsimp only [affineDisjointSumW, disjointSumWrapW, disjointSumClauses]
  rw [encodeCNFW_append, encodeCNFW_append]
  refine congrArg₂ pairListConcatW (congrArg₂ pairListConcatW ?_ ?_) ?_
  · have hz0 : baseZ = (z 0).val := by rw [hz 0]; simp
    rw [hz0]; rfl
  · rw [natRangeW_eq_fin K, pairListFlatMapW_encode_at (g := affineDisjointSumStepW)
      (gs := fun jW =>
        let zcW := unaryAddW (unary baseZ) jW
        let znW := unaryAddW (unary baseZ) (true :: jW)
        let ejW := unaryAddW (unary baseItem) jW
        [clause2W false zcW false ejW,
         clause2W false zcW true znW,
         clause2W false ejW true znW,
         clause3W false znW true zcW true ejW])
      (pairWord (unary baseZ) (unary baseItem))
      (fun jW => by
        dsimp only [affineDisjointSumStepW, disjointSumQuadW, encodePairList]
        rw [fstWord_pairWord, sndWord_pairWord])]
    dsimp only [encodeCNFW]
    rw [List.flatMap_map, List.map_flatMap]
    apply congrArg encodePairList
    apply List.flatMap_congr
    intro j _
    rw [alg_cons_unary, unaryAddW_eq, unaryAddW_eq, unaryAddW_eq,
      ← hz ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
      ← hz ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
      ← hitem j]
    rfl
  · rw [unaryAddW_eq, ← hz ⟨K, Nat.lt_succ_self K⟩]
    rfl

/-! #### 1. Root Clauses (`trRootClausesW`) -/

private def trRootStepW (hW tctx : BWord) : BWord :=
  if hW == [false] then []
  else pairWord (clause1W false (trSlotVarW tctx [false] hW [false])) []

private def trRootClausesW (tctx : BWord) : BWord :=
  pairListConcatW
    (pairWord (clause1W true (trSlotVarW tctx [false] [false] [false])) [])
    (pairListFlatMapW trRootStepW (natRangeW (tctxP tctx)) tctx)

private theorem core_trRootClausesW : CorePolyTimeFn trRootClausesW := by
  have hstep : CorePolyTimeFn (fun p => trRootStepW (fstWord p) (sndWord p)) :=
    (core_ite (core_eq core_fst (core_const [false])) (core_const [])
      (core_pair
        (core_clause1W false
          (core_trSlotVarW_of core_snd (core_const [false]) core_fst (core_const [false])))
        (core_const []))).of_eq fun p => by
      dsimp only [trRootStepW]; simp only [head?_singleton_eq]
  exact core_pairListConcatW_of
    (core_pair
      (core_clause1W true
        (core_trSlotVarW_of core_id (core_const [false]) (core_const [false]) (core_const [false])))
      (core_const []))
    (core_pairListFlatMapW_any (core_natRangeW_of (core_tctxP core_id)) core_id hstep)

private theorem trRootClausesW_eq {n P : Nat} (hP : 0 < P) (F : CNF n) {tctx : BWord}
    (hc : TrCtxOK F P tctx) :
    trRootClausesW tctx = encodeCNFW (trRootClauses n F.length P hP) := by
  dsimp only [trRootClausesW, trRootClauses]
  rw [encodeCNFW_append]
  refine congrArg₂ pairListConcatW ?_ ?_
  · have hv0 := trSlotVarW_eq hc (0 : Fin (n + 1)) ⟨0, hP⟩ 0 (treeRefStride_pos n F.length P)
    change pairWord (clause1W true (trSlotVarW tctx (unary (0 : Fin (n + 1)).val)
      (unary (⟨0, hP⟩ : Fin P).val) (unary 0))) [] = _
    rw [hv0]; rfl
  · rw [hc.hP, natRangeW_eq_fin P, pairListFlatMapW_encode_at (g := trRootStepW)
      (gs := fun hW => if hW == [false] then []
        else [clause1W false (trSlotVarW tctx [false] hW [false])])
      tctx (fun hW => by dsimp only [trRootStepW]; split_ifs <;> rfl)]
    have hfm_eq : ∀ xs : List (Fin P),
        (xs.filterMap fun h =>
          if h.val = 0 then none
          else some ([⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, false⟩] :
            Clause (treeRefBaseVars n F.length P))) =
        xs.flatMap fun h =>
          if h.val = 0 then []
          else [[⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) h, false⟩]] := by
      intro xs; induction xs with
      | nil => rfl
      | cons a rs ih => simp only [List.filterMap_cons, List.flatMap_cons, ih]; split_ifs <;> rfl
    rw [hfm_eq]
    dsimp only [encodeCNFW]
    rw [List.flatMap_map, List.map_flatMap]
    apply congrArg encodePairList
    apply List.flatMap_congr
    intro h _
    by_cases hz : h.val = 0
    · simp [hz, unary]
    · have hb : (unary h.val == [false]) = false := by
        cases hv : h.val with
        | zero => exact absurd hv hz
        | succ _ => simp [unary, List.replicate_succ]
      simp only [hz, hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
      have hv := trSlotVarW_eq hc (0 : Fin (n + 1)) h 0 (treeRefStride_pos n F.length P)
      change [clause1W false (trSlotVarW tctx (unary (0 : Fin (n + 1)).val)
        (unary h.val) (unary 0))] = _
      rw [hv]; rfl

/-! #### 2. Consistency Clauses (`trConsistClausesW`) -/

private def trConsistLitStepW (rW q : BWord) : BWord :=
  let tctx := fstWord q
  let ℓhW := sndWord q
  let ℓW := fstWord ℓhW
  let hW := sndWord ℓhW
  let off0 := true :: unaryAddW rW rW
  pairWord
    (clause2W false (trSlotVarW tctx ℓW hW off0) false (trSlotVarW tctx ℓW hW (true :: off0)))
    []

private def trConsistRowW (ℓhW tctx : BWord) : BWord :=
  pairListFlatMapW trConsistLitStepW (natRangeW (tctxN tctx)) (pairWord tctx ℓhW)

private def trConsistClausesW (tctx : BWord) : BWord :=
  pairListFlatMapW trConsistRowW (mkPairsW (true :: tctxN tctx) (tctxP tctx)) tctx

private theorem core_trConsistClausesW : CorePolyTimeFn trConsistClausesW := by
  have hlit : CorePolyTimeFn (fun p => trConsistLitStepW (fstWord p) (sndWord p)) := by
    let p_r := core_fst
    let p_t := core_fst_of core_snd
    let p_ℓ := core_fst_of (core_snd_of core_snd)
    let p_h := core_snd_of (core_snd_of core_snd)
    let p_o0 := core_consBit_of (core_unaryAdd_of p_r p_r) true
    exact core_pair
      (core_clause2W
        false (core_trSlotVarW_of p_t p_ℓ p_h p_o0)
        false (core_trSlotVarW_of p_t p_ℓ p_h (core_consBit_of p_o0 true)))
      (core_const [])
  have hrow : CorePolyTimeFn (fun p => trConsistRowW (fstWord p) (sndWord p)) :=
    core_pairListFlatMapW_any (core_natRangeW_of (core_tctxN core_snd))
      (core_pair core_snd core_fst) hlit
  exact core_pairListFlatMapW_any
    (core_mkPairsW_of (core_consBit_of (core_tctxN core_id) true) (core_tctxP core_id))
    core_id hrow

private theorem trConsistClausesW_eq {n P : Nat} (F : CNF n) {tctx : BWord}
    (hc : TrCtxOK F P tctx) :
    trConsistClausesW tctx = encodeCNFW (trConsistClauses n F.length P) := by
  dsimp only [trConsistClausesW, trConsistClauses]
  have hmap_eq : ∀ (ℓ : Fin (n + 1)) (h : Fin P),
      ((List.finRange n).map fun r =>
        ([⟨trVarD (m := F.length) ℓ h r false, false⟩,
          ⟨trVarD (m := F.length) ℓ h r true, false⟩] :
          Clause (treeRefBaseVars n F.length P))) =
      (List.finRange n).flatMap fun r =>
        [[⟨trVarD (m := F.length) ℓ h r false, false⟩,
          ⟨trVarD (m := F.length) ℓ h r true, false⟩]] := by
    intro ℓ h
    induction List.finRange n with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp_rw [hmap_eq]
  rw [finRange_flatMap_mkPairs, hc.hN, hc.hP, alg_cons_unary, mkPairsW_eq]
  rw [pairListFlatMapW_encode_at (g := trConsistRowW)
    (gs := fun ℓhW => (List.finRange n).map fun r =>
      clause2W false
        (trSlotVarW tctx (fstWord ℓhW) (sndWord ℓhW) (true :: unaryAddW (unary r.val) (unary r.val)))
        false
        (trSlotVarW tctx (fstWord ℓhW) (sndWord ℓhW)
          (true :: true :: unaryAddW (unary r.val) (unary r.val))))
    tctx (fun ℓhW => by
      dsimp only [trConsistRowW]
      rw [hc.hN, natRangeW_eq_fin n, pairListFlatMapW_encode_at (g := trConsistLitStepW)
        (gs := fun rW =>
          [clause2W false (trSlotVarW tctx (fstWord ℓhW) (sndWord ℓhW) (true :: unaryAddW rW rW))
            false (trSlotVarW tctx (fstWord ℓhW) (sndWord ℓhW)
              (true :: true :: unaryAddW rW rW))])
        (pairWord tctx ℓhW)
        (fun rW => by
          dsimp only [trConsistLitStepW, encodePairList]
          rw [fstWord_pairWord, sndWord_pairWord])]
      rw [List.flatMap_map]
      exact congrArg encodePairList (list_flatMap_singleton_eq_map (List.finRange n) _))]
  dsimp only [encodeCNFW]
  rw [List.flatMap_map, List.map_flatMap]
  apply congrArg encodePairList
  apply List.flatMap_congr
  intro ℓh _
  rw [list_flatMap_singleton_eq_map, List.map_map]
  apply List.map_congr_left
  intro r _
  dsimp only [Function.comp_def]
  rw [fstWord_pairWord, sndWord_pairWord, unaryAddW_eq, alg_cons_unary, alg_cons_unary]
  have hd0 := trSlotVarW_eq hc ℓh.1 ℓh.2 (1 + 2 * r.val) (by
    dsimp only [treeRefStride]; have := r.isLt; omega)
  have hd1 := trSlotVarW_eq hc ℓh.1 ℓh.2 (1 + 2 * r.val + 1) (by
    dsimp only [treeRefStride]; have := r.isLt; omega)
  have he0 : r.val + r.val + 1 = 1 + 2 * r.val := by omega
  have he1 : r.val + r.val + 1 + 1 = 1 + 2 * r.val + 1 := by omega
  rw [he1, he0, hd0, hd1]
  rfl

/-! #### 3. Outgoing Disjoint-Sum Chain Clauses (`trOutChainClausesW`) -/

private def trOutChainSlotW (ℓhW tctx : BWord) : BWord :=
  let ℓW := fstWord ℓhW
  let hW := sndWord ℓhW
  let pW := tctxP tctx
  let coreW := tctxCore tctx
  let pActW := trSlotVarW tctx ℓW hW [false]
  let lItem0 := trSlotVarW tctx ℓW hW coreW
  let rItem0 := trSlotVarW tctx ℓW hW (unaryAddW coreW pW)
  let lChain0 := trSlotVarW tctx ℓW hW (unaryAddW coreW (unaryAddW pW pW))
  let rChain0 := trSlotVarW tctx ℓW hW
    (true :: unaryAddW coreW (unaryAddW pW (unaryAddW pW pW)))
  pairListConcatW
    (affineDisjointSumW pW lChain0 lItem0 pActW)
    (affineDisjointSumW pW rChain0 rItem0 pActW)

private def trOutChainClausesW (tctx : BWord) : BWord :=
  pairListFlatMapW trOutChainSlotW (mkPairsW (tctxN tctx) (tctxP tctx)) tctx

private theorem core_trOutChainClausesW : CorePolyTimeFn trOutChainClausesW := by
  have hslot : CorePolyTimeFn (fun p => trOutChainSlotW (fstWord p) (sndWord p)) := by
    let p_ℓ := core_fst_of core_fst
    let p_h := core_snd_of core_fst
    let p_t := core_snd
    let p_P := core_tctxP p_t
    let p_C := core_tctxCore p_t
    let p_act := core_trSlotVarW_of p_t p_ℓ p_h (core_const [false])
    let p_li := core_trSlotVarW_of p_t p_ℓ p_h p_C
    let p_ri := core_trSlotVarW_of p_t p_ℓ p_h (core_unaryAdd_of p_C p_P)
    let p_lc := core_trSlotVarW_of p_t p_ℓ p_h (core_unaryAdd_of p_C (core_unaryAdd_of p_P p_P))
    let p_rc := core_trSlotVarW_of p_t p_ℓ p_h
      (core_consBit_of (core_unaryAdd_of p_C (core_unaryAdd_of p_P (core_unaryAdd_of p_P p_P))) true)
    exact core_pairListConcatW_of
      (core_affineDisjointSumW_of p_P p_lc p_li p_act)
      (core_affineDisjointSumW_of p_P p_rc p_ri p_act)
  exact core_pairListFlatMapW_any
    (core_mkPairsW_of (core_tctxN core_id) (core_tctxP core_id)) core_id hslot

private theorem trOutChainClausesW_eq {n P : Nat} (F : CNF n) {tctx : BWord}
    (hc : TrCtxOK F P tctx) :
    trOutChainClausesW tctx = encodeCNFW (trOutChainClauses n F.length P) := by
  dsimp only [trOutChainClausesW, trOutChainClauses]
  rw [finRange_flatMap_mkPairs, hc.hN, hc.hP, mkPairsW_eq]
  let slotFn : Fin n × Fin P → CNF (treeRefBaseVars n F.length P) := fun ℓh =>
    let ℓc : Fin (n + 1) := ⟨ℓh.1.val, Nat.lt_succ_of_lt ℓh.1.isLt⟩
    disjointSumClauses P (trVarLChain (m := F.length) ℓc ℓh.2)
      (trVarLEdge (m := F.length) ℓc ℓh.2) (trVarPAct (m := F.length) ℓc ℓh.2) ++
    disjointSumClauses P (trVarRChain (m := F.length) ℓc ℓh.2)
      (trVarREdge (m := F.length) ℓc ℓh.2) (trVarPAct (m := F.length) ℓc ℓh.2)
  have hslot_eq : ∀ ℓh : Fin n × Fin P,
      trOutChainSlotW (pairWord (unary ℓh.1.val) (unary ℓh.2.val)) tctx =
        encodeCNFW (slotFn ℓh) := by
    intro ℓh
    let ℓc : Fin (n + 1) := ⟨ℓh.1.val, Nat.lt_succ_of_lt ℓh.1.isLt⟩
    let S_base := (treeRefSlotIdx ℓc ℓh.2).val * treeRefStride n F.length P
    dsimp only [trOutChainSlotW, slotFn]
    rw [fstWord_pairWord, sndWord_pairWord, hc.hP, hc.hCore, encodeCNFW_append]
    simp only [unaryAddW_eq, alg_cons_unary, show ([false] : BWord) = unary 0 from rfl]
    have hpAct : trSlotVarW tctx (unary ℓh.1.val) (unary ℓh.2.val) (unary 0) =
        unary (trVarPAct (m := F.length) ℓc ℓh.2).val :=
      trSlotVarW_eq hc ℓc ℓh.2 0 (treeRefStride_pos n F.length P)
    have hli : trSlotVarW tctx (unary ℓh.1.val) (unary ℓh.2.val) (unary (1 + 2 * n)) =
        unary (S_base + (1 + 2 * n)) := by
      dsimp only [trSlotVarW, S_base, treeRefSlotIdx, ℓc]
      rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
    have hri : trSlotVarW tctx (unary ℓh.1.val) (unary ℓh.2.val) (unary (1 + 2 * n + P)) =
        unary (S_base + (1 + 2 * n + P)) := by
      dsimp only [trSlotVarW, S_base, treeRefSlotIdx, ℓc]
      rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
    have hlc : trSlotVarW tctx (unary ℓh.1.val) (unary ℓh.2.val) (unary (1 + 2 * n + (P + P))) =
        unary (S_base + (1 + 2 * n + 2 * P)) := by
      dsimp only [trSlotVarW, S_base, treeRefSlotIdx, ℓc]
      rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
      congr 1; omega
    have hrc : trSlotVarW tctx (unary ℓh.1.val) (unary ℓh.2.val)
          (unary (1 + 2 * n + (P + (P + P)) + 1)) =
        unary (S_base + (1 + 2 * n + 3 * P + 1)) := by
      dsimp only [trSlotVarW, S_base, treeRefSlotIdx, ℓc]
      rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
      congr 1; omega
    rw [hpAct, hli, hri, hlc, hrc]
    refine congrArg₂ pairListConcatW ?_ ?_
    · exact affineDisjointSumW_eq P
        (trVarLChain (m := F.length) ℓc ℓh.2)
        (trVarLEdge (m := F.length) ℓc ℓh.2)
        (trVarPAct (m := F.length) ℓc ℓh.2)
        (S_base + (1 + 2 * n + 2 * P)) (S_base + (1 + 2 * n))
        (fun j => by dsimp only [trVarLChain, mkTreeRefVar, S_base]; omega)
        (fun j => by dsimp only [trVarLEdge, mkTreeRefVar, S_base]; omega)
    · exact affineDisjointSumW_eq P
        (trVarRChain (m := F.length) ℓc ℓh.2)
        (trVarREdge (m := F.length) ℓc ℓh.2)
        (trVarPAct (m := F.length) ℓc ℓh.2)
        (S_base + (1 + 2 * n + 3 * P + 1)) (S_base + (1 + 2 * n + P))
        (fun j => by dsimp only [trVarRChain, mkTreeRefVar, S_base]; omega)
        (fun j => by dsimp only [trVarREdge, mkTreeRefVar, S_base]; omega)
  have hmem_map : ∀ (xs : List (Fin n × Fin P)),
      pairListFlatMapW trOutChainSlotW
        (encodePairList (xs.map fun p => pairWord (unary p.1.val) (unary p.2.val))) tctx =
      encodeCNFW (xs.flatMap slotFn) := by
    intro xs
    dsimp only [pairListFlatMapW]
    rw [pairListReverseW_encode, pairListStateFoldl_encode]
    have hgen : ∀ (as : List (Fin n × Fin P)) (bs : CNF (treeRefBaseVars n F.length P)),
        (as.map fun p => pairWord (unary p.1.val) (unary p.2.val)).foldl
          (fun st item => pairListConcatW (trOutChainSlotW item tctx) st) (encodeCNFW bs) =
        encodeCNFW (as.reverse.flatMap slotFn ++ bs) := by
      intro as
      induction as with
      | nil => intro bs; rfl
      | cons a rs ih =>
          intro bs
          simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
          rw [hslot_eq a, ← encodeCNFW_append]
          exact ih (slotFn a ++ bs)
    have h0 := hgen xs.reverse []
    simp only [List.map_reverse, List.reverse_reverse, List.append_nil] at h0
    exact h0
  exact hmem_map (mkPairs n P)

/-! #### 4. Incoming Disjoint-Sum Chain Clauses (`trInChainClausesW`) -/

private def trInChainStepW (tW ctx : BWord) : BWord :=
  let tctx := fstWord ctx
  let ℓh'W := sndWord ctx
  let ℓW := fstWord ℓh'W
  let h'W := sndWord ℓh'W
  let pW := tctxP tctx
  let coreW := tctxCore tctx
  let baseZ := trSlotVarW tctx (true :: ℓW) h'W
    (true :: true :: unaryAddW coreW (unaryMulW (unary 4) pW))
  let zcW := unaryAddW baseZ tW
  let znW := unaryAddW baseZ (true :: tW)
  let ejW :=
    if unaryLeW (true :: tW) pW then
      trSlotVarW tctx ℓW tW (unaryAddW coreW h'W)
    else
      trSlotVarW tctx ℓW (unarySubW tW pW) (unaryAddW (unaryAddW coreW pW) h'W)
  disjointSumQuadW zcW znW ejW

private def trInChainSlotW (ℓh'W tctx : BWord) : BWord :=
  let ℓW := fstWord ℓh'W
  let h'W := sndWord ℓh'W
  let pW := tctxP tctx
  let p2W := unaryAddW pW pW
  let coreW := tctxCore tctx
  let baseZ := trSlotVarW tctx (true :: ℓW) h'W
    (true :: true :: unaryAddW coreW (unaryMulW (unary 4) pW))
  let pActW := trSlotVarW tctx (true :: ℓW) h'W [false]
  let midW := pairListFlatMapW trInChainStepW (natRangeW p2W) (pairWord tctx ℓh'W)
  disjointSumWrapW baseZ midW (unaryAddW baseZ p2W) pActW

private def trInChainClausesW (tctx : BWord) : BWord :=
  pairListFlatMapW trInChainSlotW (mkPairsW (tctxN tctx) (tctxP tctx)) tctx

private theorem core_trInChainClausesW : CorePolyTimeFn trInChainClausesW := by
  have hstep : CorePolyTimeFn (fun p => trInChainStepW (fstWord p) (sndWord p)) := by
    let p_t := core_fst
    let p_ctx := core_fst_of core_snd
    let p_ℓ := core_fst_of (core_snd_of core_snd)
    let p_h' := core_snd_of (core_snd_of core_snd)
    let p_P := core_tctxP p_ctx
    let p_C := core_tctxCore p_ctx
    let p_bz := core_trSlotVarW_of p_ctx (core_consBit_of p_ℓ true) p_h'
      (core_consBit_of (core_consBit_of
        (core_unaryAdd_of p_C (core_unaryMul_of (core_const (unary 4)) p_P)) true) true)
    let p_ej : CorePolyTimeFn (fun p =>
        if unaryLeW (true :: fstWord p) (tctxP (fstWord (sndWord p))) then
          trSlotVarW (fstWord (sndWord p)) (fstWord (sndWord (sndWord p))) (fstWord p)
            (unaryAddW (tctxCore (fstWord (sndWord p))) (sndWord (sndWord (sndWord p))))
        else
          trSlotVarW (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
            (unarySubW (fstWord p) (tctxP (fstWord (sndWord p))))
            (unaryAddW (unaryAddW (tctxCore (fstWord (sndWord p)))
              (tctxP (fstWord (sndWord p)))) (sndWord (sndWord (sndWord p))))) :=
      (core_ite (core_unaryLeW_of (core_consBit_of p_t true) p_P)
        (core_trSlotVarW_of p_ctx p_ℓ p_t (core_unaryAdd_of p_C p_h'))
        (core_trSlotVarW_of p_ctx p_ℓ (core_unarySubW_of p_t p_P)
          (core_unaryAdd_of (core_unaryAdd_of p_C p_P) p_h'))).of_eq fun p => by
        cases unaryLeW (true :: fstWord p) (tctxP (fstWord (sndWord p))) <;> simp
    exact core_disjointSumQuadW
      (core_unaryAdd_of p_bz p_t)
      (core_unaryAdd_of p_bz (core_consBit_of p_t true))
      p_ej
  have hslot : CorePolyTimeFn (fun p => trInChainSlotW (fstWord p) (sndWord p)) := by
    let p_ℓ := core_fst_of core_fst
    let p_h' := core_snd_of core_fst
    let p_ctx := core_snd
    let p_P := core_tctxP p_ctx
    let p_2P := core_unaryAdd_of p_P p_P
    let p_C := core_tctxCore p_ctx
    let p_bz := core_trSlotVarW_of p_ctx (core_consBit_of p_ℓ true) p_h'
      (core_consBit_of (core_consBit_of
        (core_unaryAdd_of p_C (core_unaryMul_of (core_const (unary 4)) p_P)) true) true)
    let p_act := core_trSlotVarW_of p_ctx (core_consBit_of p_ℓ true) p_h' (core_const [false])
    let p_mid := core_pairListFlatMapW_any (core_natRangeW_of p_2P)
      (core_pair p_ctx core_fst) hstep
    exact core_disjointSumWrapW p_bz p_mid (core_unaryAdd_of p_bz p_2P) p_act
  exact core_pairListFlatMapW_any
    (core_mkPairsW_of (core_tctxN core_id) (core_tctxP core_id)) core_id hslot

private theorem pairListFlatMapW_encode_typed {α : Type} {N : Nat}
    (g : BWord → BWord → BWord) (enc : α → BWord) (u : BWord)
    (spec : α → CNF N)
    (hg : ∀ x : α, g (enc x) u = encodeCNFW (spec x))
    (xs : List α) :
    pairListFlatMapW g (encodePairList (xs.map enc)) u = encodeCNFW (xs.flatMap spec) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as : List α) (bs : CNF N),
      (as.map enc).foldl (fun st item => pairListConcatW (g item u) st) (encodeCNFW bs) =
        encodeCNFW (as.reverse.flatMap spec ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rs ih =>
        intro bs
        simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [hg a, ← encodeCNFW_append]
        exact ih (spec a ++ bs)
  have h0 := hgen xs.reverse []
  simp only [List.map_reverse, List.reverse_reverse, List.append_nil] at h0
  exact h0

private theorem trInChainClausesW_eq {n P : Nat} (F : CNF n) {tctx : BWord}
    (hc : TrCtxOK F P tctx) :
    trInChainClausesW tctx = encodeCNFW (trInChainClauses n F.length P) := by
  dsimp only [trInChainClausesW, trInChainClauses]
  rw [finRange_flatMap_mkPairs, hc.hN, hc.hP, mkPairsW_eq]
  refine pairListFlatMapW_encode_typed trInChainSlotW
    (fun p : Fin n × Fin P => pairWord (unary p.1.val) (unary p.2.val)) tctx
    (fun p => disjointSumClauses (2 * P)
      (trVarInChain (m := F.length) ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ p.2)
      (trInEdgeVar (m := F.length) p.1 p.2)
      (trVarPAct (m := F.length) ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ p.2))
    (fun ℓh' => ?_) (mkPairs n P)
  let ℓc : Fin (n + 1) := ⟨ℓh'.1.val, Nat.lt_succ_of_lt ℓh'.1.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓh'.1.val + 1, Nat.succ_lt_succ ℓh'.1.isLt⟩
  let S_n := (treeRefSlotIdx ℓn ℓh'.2).val * treeRefStride n F.length P
  dsimp only [trInChainSlotW, disjointSumWrapW, disjointSumClauses]
  rw [fstWord_pairWord, sndWord_pairWord, hc.hP, hc.hCore, unaryAddW_eq,
    show P + P = 2 * P by omega, encodeCNFW_append, encodeCNFW_append]
  have hbz : trSlotVarW tctx (true :: unary ℓh'.1.val) (unary ℓh'.2.val)
      (true :: true :: unaryAddW (unary (1 + 2 * n)) (unaryMulW (unary 4) (unary P))) =
      unary (S_n + (1 + 2 * n + 4 * P + 2)) := by
    simp only [alg_cons_unary, unaryMulW_eq, unaryAddW_eq]
    dsimp only [trSlotVarW, S_n, treeRefSlotIdx, ℓn]
    rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
  have hpAct : trSlotVarW tctx (true :: unary ℓh'.1.val) (unary ℓh'.2.val) [false] =
      unary (trVarPAct (m := F.length) ℓn ℓh'.2).val := by
    rw [alg_cons_unary, show ([false] : BWord) = unary 0 from rfl]
    exact trSlotVarW_eq hc ℓn ℓh'.2 0 (treeRefStride_pos n F.length P)
  rw [hbz, hpAct]
  refine congrArg₂ pairListConcatW (congrArg₂ pairListConcatW ?_ ?_) ?_
  · have hz0 : S_n + (1 + 2 * n + 4 * P + 2) =
        (trVarInChain (m := F.length) ℓn ℓh'.2 0).val := by
      dsimp only [trVarInChain, mkTreeRefVar, S_n]; simp
    rw [hz0]; rfl
  · rw [natRangeW_eq_fin (2 * P)]
    refine pairListFlatMapW_encode_typed trInChainStepW
      (fun t : Fin (2 * P) => unary t.val)
      (pairWord tctx (pairWord (unary ℓh'.1.val) (unary ℓh'.2.val)))
      (fun t =>
        let zc := trVarInChain (m := F.length) ℓn ℓh'.2 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
        let zn := trVarInChain (m := F.length) ℓn ℓh'.2 ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
        let ej := trInEdgeVar (m := F.length) ℓh'.1 ℓh'.2 t
        [[⟨zc, false⟩, ⟨ej, false⟩],
         [⟨zc, false⟩, ⟨zn, true⟩],
         [⟨ej, false⟩, ⟨zn, true⟩],
         [⟨zn, false⟩, ⟨zc, true⟩, ⟨ej, true⟩]])
      (fun t => ?_) (List.finRange (2 * P))
    dsimp only [trInChainStepW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      hc.hP, hc.hCore, hbz, alg_cons_unary, unaryAddW_eq, unaryAddW_eq, unaryLeW_eq]
    have hzc : S_n + (1 + 2 * n + 4 * P + 2) + t.val =
        (trVarInChain (m := F.length) ℓn ℓh'.2 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩).val := by
      dsimp only [trVarInChain, mkTreeRefVar, S_n]; omega
    have hzn : S_n + (1 + 2 * n + 4 * P + 2) + (t.val + 1) =
        (trVarInChain (m := F.length) ℓn ℓh'.2 ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).val := by
      dsimp only [trVarInChain, mkTreeRefVar, S_n]; omega
    have hej : (if decide (t.val + 1 ≤ P) then
          trSlotVarW tctx (unary ℓh'.1.val) (unary t.val)
            (unaryAddW (unary (1 + 2 * n)) (unary ℓh'.2.val))
        else
          trSlotVarW tctx (unary ℓh'.1.val) (unarySubW (unary t.val) (unary P))
            (unaryAddW (unaryAddW (unary (1 + 2 * n)) (unary P)) (unary ℓh'.2.val))) =
        unary (trInEdgeVar (m := F.length) ℓh'.1 ℓh'.2 t).val := by
      dsimp only [trInEdgeVar]
      by_cases ht : t.val < P
      · have hle : t.val + 1 ≤ P := ht
        simp only [ht, ↓reduceDIte, hle, decide_true, ↓reduceIte, unaryAddW_eq]
        exact trSlotVarW_eq hc ℓc ⟨t.val, ht⟩ _ (by
          dsimp only [treeRefStride]; have := ℓh'.2.isLt; omega)
      · have hnot : ¬ (t.val + 1 ≤ P) := ht
        simp only [ht, ↓reduceDIte, hnot, decide_false, Bool.false_eq_true, ↓reduceIte,
          unarySubW_eq, unaryAddW_eq]
        exact trSlotVarW_eq hc ℓc ⟨t.val - P, by omega⟩ _ (by
          dsimp only [treeRefStride]; have := ℓh'.2.isLt; omega)
    rw [hzc, hzn, hej]; rfl
  · rw [unaryAddW_eq]
    have hzK : S_n + (1 + 2 * n + 4 * P + 2) + 2 * P =
        (trVarInChain (m := F.length) ℓn ℓh'.2 ⟨2 * P, Nat.lt_succ_self _⟩).val := by
      dsimp only [trVarInChain, mkTreeRefVar, S_n]; omega
    rw [hzK]; rfl

/-! #### 5. Edge Propagation Clauses (`trEdgePropClausesW`) -/

private def trEdgeBitStepW (rW ctx : BWord) : BWord :=
  let tctx := fstWord ctx
  let rest := sndWord ctx
  let eW := fstWord rest
  let ℓhh' := sndWord rest
  let ℓW := fstWord ℓhh'
  let hh' := sndWord ℓhh'
  let hW := fstWord hh'
  let h'W := sndWord hh'
  let off0 := true :: unaryAddW rW rW
  let off1 := true :: off0
  let dc0 := trSlotVarW tctx ℓW hW off0
  let dn0 := trSlotVarW tctx (true :: ℓW) h'W off0
  let dc1 := trSlotVarW tctx ℓW hW off1
  let dn1 := trSlotVarW tctx (true :: ℓW) h'W off1
  pairWord (clause3W false eW false dc0 true dn0)
    (pairWord (clause3W false eW false dn0 true dc0)
      (pairWord (clause3W false eW false dc1 true dn1)
        (pairWord (clause3W false eW false dn1 true dc1) [])))

private def trOneEdgePropW (bBranch : Bool) (tctx ℓW hW h'W : BWord) : BWord :=
  let coreW := tctxCore tctx
  let pW := tctxP tctx
  let eW :=
    if bBranch then trSlotVarW tctx ℓW hW (unaryAddW (unaryAddW coreW pW) h'W)
    else trSlotVarW tctx ℓW hW (unaryAddW coreW h'W)
  let pAct' := trSlotVarW tctx (true :: ℓW) h'W [false]
  let dSelfOff :=
    if bBranch then true :: true :: unaryAddW ℓW ℓW
    else true :: unaryAddW ℓW ℓW
  let dSelf' := trSlotVarW tctx (true :: ℓW) h'W dSelfOff
  let head2 := pairWord (clause2W false eW true pAct')
    (pairWord (clause2W false eW true dSelf') [])
  let ctx := pairWord tctx (pairWord eW (pairWord ℓW (pairWord hW h'W)))
  pairListConcatW head2 (pairListFlatMapW trEdgeBitStepW (natRangeW ℓW) ctx)

private def trEdgePairSlotW (hh'W q : BWord) : BWord :=
  let tctx := fstWord q
  let ℓW := sndWord q
  let hW := fstWord hh'W
  let h'W := sndWord hh'W
  pairListConcatW
    (trOneEdgePropW false tctx ℓW hW h'W)
    (trOneEdgePropW true tctx ℓW hW h'W)

private def trEdgeLayerW (ℓW tctx : BWord) : BWord :=
  pairListFlatMapW trEdgePairSlotW (mkPairsW (tctxP tctx) (tctxP tctx)) (pairWord tctx ℓW)

private def trEdgePropClausesW (tctx : BWord) : BWord :=
  pairListFlatMapW trEdgeLayerW (natRangeW (tctxN tctx)) tctx

private theorem core_trOneEdgePropW (bBranch : Bool) {ft fℓ fh fh' : BWord → BWord}
    (ht : CorePolyTimeFn ft) (hℓ : CorePolyTimeFn fℓ)
    (hh : CorePolyTimeFn fh) (hh' : CorePolyTimeFn fh') :
    CorePolyTimeFn (fun u => trOneEdgePropW bBranch (ft u) (fℓ u) (fh u) (fh' u)) := by
  have hbit : CorePolyTimeFn (fun p => trEdgeBitStepW (fstWord p) (sndWord p)) := by
    let p_r := core_fst
    let p_t := core_fst_of core_snd
    let p_rest := core_snd_of core_snd
    let p_e := core_fst_of p_rest
    let p_ℓhh' := core_snd_of p_rest
    let p_ℓ := core_fst_of p_ℓhh'
    let p_hh' := core_snd_of p_ℓhh'
    let p_h := core_fst_of p_hh'
    let p_h' := core_snd_of p_hh'
    let p_o0 := core_consBit_of (core_unaryAdd_of p_r p_r) true
    let p_o1 := core_consBit_of p_o0 true
    let p_dc0 := core_trSlotVarW_of p_t p_ℓ p_h p_o0
    let p_dn0 := core_trSlotVarW_of p_t (core_consBit_of p_ℓ true) p_h' p_o0
    let p_dc1 := core_trSlotVarW_of p_t p_ℓ p_h p_o1
    let p_dn1 := core_trSlotVarW_of p_t (core_consBit_of p_ℓ true) p_h' p_o1
    exact core_pair (core_clause3W false p_e false p_dc0 true p_dn0)
      (core_pair (core_clause3W false p_e false p_dn0 true p_dc0)
        (core_pair (core_clause3W false p_e false p_dc1 true p_dn1)
          (core_pair (core_clause3W false p_e false p_dn1 true p_dc1) (core_const []))))
  let p_C := core_tctxCore ht
  let p_P := core_tctxP ht
  have he : CorePolyTimeFn (fun u =>
      if bBranch then trSlotVarW (ft u) (fℓ u) (fh u) (unaryAddW (unaryAddW (tctxCore (ft u))
        (tctxP (ft u))) (fh' u))
      else trSlotVarW (ft u) (fℓ u) (fh u) (unaryAddW (tctxCore (ft u)) (fh' u))) := by
    cases bBranch
    · simpa using core_trSlotVarW_of ht hℓ hh (core_unaryAdd_of p_C hh')
    · simpa using core_trSlotVarW_of ht hℓ hh (core_unaryAdd_of (core_unaryAdd_of p_C p_P) hh')
  have hdOff : CorePolyTimeFn (fun u =>
      if bBranch then true :: true :: unaryAddW (fℓ u) (fℓ u)
      else true :: unaryAddW (fℓ u) (fℓ u)) := by
    cases bBranch
    · simpa using core_consBit_of (core_unaryAdd_of hℓ hℓ) true
    · simpa using core_consBit_of (core_consBit_of (core_unaryAdd_of hℓ hℓ) true) true
  let p_act' := core_trSlotVarW_of ht (core_consBit_of hℓ true) hh' (core_const [false])
  let p_dSelf' := core_trSlotVarW_of ht (core_consBit_of hℓ true) hh' hdOff
  let p_hd2 := core_pair (core_clause2W false he true p_act')
    (core_pair (core_clause2W false he true p_dSelf') (core_const []))
  let p_ctx := core_pair ht (core_pair he (core_pair hℓ (core_pair hh hh')))
  exact core_pairListConcatW_of p_hd2
    (core_pairListFlatMapW_any (core_natRangeW_of hℓ) p_ctx hbit)

private theorem core_trEdgePropClausesW : CorePolyTimeFn trEdgePropClausesW := by
  have hpair : CorePolyTimeFn (fun p => trEdgePairSlotW (fstWord p) (sndWord p)) :=
    core_pairListConcatW_of
      (core_trOneEdgePropW false (core_fst_of core_snd) (core_snd_of core_snd)
        (core_fst_of core_fst) (core_snd_of core_fst))
      (core_trOneEdgePropW true (core_fst_of core_snd) (core_snd_of core_snd)
        (core_fst_of core_fst) (core_snd_of core_fst))
  have hlayer : CorePolyTimeFn (fun p => trEdgeLayerW (fstWord p) (sndWord p)) :=
    core_pairListFlatMapW_any
      (core_mkPairsW_of (core_tctxP core_snd) (core_tctxP core_snd))
      (core_pair core_snd core_fst) hpair
  exact core_pairListFlatMapW_any (core_natRangeW_of (core_tctxN core_id)) core_id hlayer

private theorem trOneEdgePropW_eq {n P : Nat} (F : CNF n) {tctx : BWord} (hc : TrCtxOK F P tctx)
    (ℓ : Fin n) (h h' : Fin P) (bBranch : Bool) :
    trOneEdgePropW bBranch tctx (unary ℓ.val) (unary h.val) (unary h'.val) =
      encodeCNFW (trOneEdgePropClauses (m := F.length) ℓ h h' bBranch) := by
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  let e := if bBranch then trVarREdge (m := F.length) ℓc h h'
    else trVarLEdge (m := F.length) ℓc h h'
  have heW : (if bBranch then
        trSlotVarW tctx (unary ℓ.val) (unary h.val)
          (unaryAddW (unaryAddW (tctxCore tctx) (tctxP tctx)) (unary h'.val))
      else
        trSlotVarW tctx (unary ℓ.val) (unary h.val)
          (unaryAddW (tctxCore tctx) (unary h'.val))) = unary e.val := by
    rw [hc.hCore, hc.hP]
    cases bBranch
    · simp only [Bool.false_eq_true, ↓reduceIte, unaryAddW_eq, e]
      exact trSlotVarW_eq hc ℓc h _ (by dsimp only [treeRefStride]; have := h'.isLt; omega)
    · simp only [↓reduceIte, unaryAddW_eq, e]
      exact trSlotVarW_eq hc ℓc h _ (by dsimp only [treeRefStride]; have := h'.isLt; omega)
  dsimp only [trOneEdgePropW, trOneEdgePropClauses]
  rw [heW, encodeCNFW_append]
  refine congrArg₂ pairListConcatW ?_ ?_
  · have hpAct' : trSlotVarW tctx (true :: unary ℓ.val) (unary h'.val) [false] =
        unary (trVarPAct (m := F.length) ℓn h').val := by
      rw [alg_cons_unary, show ([false] : BWord) = unary 0 from rfl]
      exact trSlotVarW_eq hc ℓn h' 0 (treeRefStride_pos n F.length P)
    have hdSelf' : trSlotVarW tctx (true :: unary ℓ.val) (unary h'.val)
        (if bBranch then true :: true :: unaryAddW (unary ℓ.val) (unary ℓ.val)
         else true :: unaryAddW (unary ℓ.val) (unary ℓ.val)) =
        unary (trVarD (m := F.length) ℓn h' ℓ bBranch).val := by
      rw [alg_cons_unary, unaryAddW_eq]
      cases bBranch
      · simp only [Bool.false_eq_true, ↓reduceIte, alg_cons_unary]
        have heq : ℓ.val + ℓ.val + 1 = 1 + 2 * ℓ.val + 0 := by omega
        rw [heq]
        exact trSlotVarW_eq hc ℓn h' _ (by dsimp only [treeRefStride]; have := ℓ.isLt; omega)
      · simp only [↓reduceIte, alg_cons_unary]
        have heq : ℓ.val + ℓ.val + 1 + 1 = 1 + 2 * ℓ.val + 1 := by omega
        rw [heq]
        exact trSlotVarW_eq hc ℓn h' _ (by dsimp only [treeRefStride]; have := ℓ.isLt; omega)
    rw [hpAct', hdSelf']; rfl
  · rw [natRangeW_eq_fin ℓ.val]
    refine pairListFlatMapW_encode_typed trEdgeBitStepW
      (fun rRaw : Fin ℓ.val => unary rRaw.val)
      (pairWord tctx (pairWord (unary e.val)
        (pairWord (unary ℓ.val) (pairWord (unary h.val) (unary h'.val)))))
      (fun rRaw =>
        let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
        [false, true].flatMap fun b =>
          [[⟨e, false⟩, ⟨trVarD (m := F.length) ℓc h r b, false⟩,
            ⟨trVarD (m := F.length) ℓn h' r b, true⟩],
           [⟨e, false⟩, ⟨trVarD (m := F.length) ℓn h' r b, false⟩,
            ⟨trVarD (m := F.length) ℓc h r b, true⟩]])
      (fun rRaw => ?_) (List.finRange ℓ.val)
    let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
    dsimp only [trEdgeBitStepW]
    simp only [fstWord_pairWord, sndWord_pairWord, unaryAddW_eq, alg_cons_unary]
    have ho0 : rRaw.val + rRaw.val + 1 = 1 + 2 * r.val := by dsimp only [r]; omega
    have ho1 : rRaw.val + rRaw.val + 1 + 1 = 1 + 2 * r.val + 1 := by dsimp only [r]; omega
    rw [ho1, ho0,
      trSlotVarW_eq hc ℓc h (1 + 2 * r.val) (by dsimp only [treeRefStride]; have := r.isLt; omega),
      trSlotVarW_eq hc ℓn h' (1 + 2 * r.val) (by dsimp only [treeRefStride]; have := r.isLt; omega),
      trSlotVarW_eq hc ℓc h (1 + 2 * r.val + 1)
        (by dsimp only [treeRefStride]; have := r.isLt; omega),
      trSlotVarW_eq hc ℓn h' (1 + 2 * r.val + 1)
        (by dsimp only [treeRefStride]; have := r.isLt; omega)]
    rfl

private theorem trEdgePropClausesW_eq {n P : Nat} (F : CNF n) {tctx : BWord}
    (hc : TrCtxOK F P tctx) :
    trEdgePropClausesW tctx = encodeCNFW (trEdgePropClauses n F.length P) := by
  have hlayer_eq : ∀ ℓ : Fin n,
      trEdgeLayerW (unary ℓ.val) tctx =
        encodeCNFW ((mkPairs P P).flatMap fun hh' =>
          trOneEdgePropClauses (m := F.length) ℓ hh'.1 hh'.2 false ++
          trOneEdgePropClauses (m := F.length) ℓ hh'.1 hh'.2 true) := by
    intro ℓ
    have hpair_eq : ∀ hh' : Fin P × Fin P,
        trEdgePairSlotW (pairWord (unary hh'.1.val) (unary hh'.2.val))
          (pairWord tctx (unary ℓ.val)) =
        encodeCNFW (trOneEdgePropClauses (m := F.length) ℓ hh'.1 hh'.2 false ++
          trOneEdgePropClauses (m := F.length) ℓ hh'.1 hh'.2 true) := by
      intro hh'
      dsimp only [trEdgePairSlotW]
      simp only [fstWord_pairWord, sndWord_pairWord]
      rw [trOneEdgePropW_eq F hc ℓ hh'.1 hh'.2 false,
        trOneEdgePropW_eq F hc ℓ hh'.1 hh'.2 true, ← encodeCNFW_append]
    dsimp only [trEdgeLayerW]
    rw [hc.hP, mkPairsW_eq]
    exact pairListFlatMapW_encode_typed trEdgePairSlotW
      (fun hh' : Fin P × Fin P => pairWord (unary hh'.1.val) (unary hh'.2.val))
      (pairWord tctx (unary ℓ.val)) _ hpair_eq (mkPairs P P)
  dsimp only [trEdgePropClausesW, trEdgePropClauses]
  have hinner : ((List.finRange n).flatMap fun ℓ =>
      (List.finRange P).flatMap fun h =>
        (List.finRange P).flatMap fun h' =>
          trOneEdgePropClauses (m := F.length) ℓ h h' false ++
          trOneEdgePropClauses (m := F.length) ℓ h h' true) =
      (List.finRange n).flatMap fun ℓ =>
        (mkPairs P P).flatMap fun hh' =>
          trOneEdgePropClauses (m := F.length) ℓ hh'.1 hh'.2 false ++
          trOneEdgePropClauses (m := F.length) ℓ hh'.1 hh'.2 true :=
    List.flatMap_congr fun _ _ => finRange_flatMap_mkPairs _
  rw [hinner, hc.hN, natRangeW_eq_fin n]
  exact pairListFlatMapW_encode_typed trEdgeLayerW
    (fun ℓ : Fin n => unary ℓ.val) tctx _ hlayer_eq (List.finRange n)

/-! #### 6. Leaf Clauses (`trLeafClausesW`) and Complete `baseTreeRefCNFW` -/

private def trLeafLitStepW (ltW ctx : BWord) : BWord :=
  let tctx := fstWord ctx
  let hk := sndWord ctx
  let hW := fstWord hk
  let cSelW := sndWord hk
  let vW := sndWord ltW
  let dOff :=
    if fstWord ltW == [true] then true :: unaryAddW vW vW
    else true :: true :: unaryAddW vW vW
  pairWord (clause2W false cSelW true (trSlotVarW tctx (tctxN tctx) hW dOff)) []

private def trLeafClauseStepW (kcW q : BWord) : BWord :=
  let tctx := fstWord q
  let hW := sndWord q
  let kW := fstWord kcW
  let clW := sndWord kcW
  let cSelOff0 := unaryAddW (tctxCore tctx)
    (unaryAddW (unaryMulW (unary 6) (tctxP tctx)) (unary 3))
  let cSelW := trSlotVarW tctx (tctxN tctx) hW (unaryAddW cSelOff0 kW)
  pairListFlatMapW trLeafLitStepW clW (pairWord tctx (pairWord hW cSelW))

private def trLeafSlotW (hW tctx : BWord) : BWord :=
  let nW := tctxN tctx
  let mW := tctxM tctx
  let pW := tctxP tctx
  let coreW := tctxCore tctx
  let cSelOff0 := unaryAddW coreW (unaryAddW (unaryMulW (unary 6) pW) (unary 3))
  let cSel0 := trSlotVarW tctx nW hW cSelOff0
  let cChain0 := trSlotVarW tctx nW hW (unaryAddW cSelOff0 mW)
  let pActW := trSlotVarW tctx nW hW [false]
  pairListConcatW
    (affineDisjointSumW mW cChain0 cSel0 pActW)
    (pairListFlatMapW trLeafClauseStepW (pairListZipIdxW (tctxCNF tctx)) (pairWord tctx hW))

private def trLeafClausesW (tctx : BWord) : BWord :=
  pairListFlatMapW trLeafSlotW (natRangeW (tctxP tctx)) tctx

private theorem core_trLeafClausesW : CorePolyTimeFn trLeafClausesW := by
  have hlit : CorePolyTimeFn (fun p => trLeafLitStepW (fstWord p) (sndWord p)) := by
    let p_lt := core_fst
    let p_t := core_fst_of core_snd
    let p_hk := core_snd_of core_snd
    let p_h := core_fst_of p_hk
    let p_csel := core_snd_of p_hk
    let p_v := core_snd_of p_lt
    let p_vv := core_unaryAdd_of p_v p_v
    have hdOff : CorePolyTimeFn (fun p =>
        if fstWord (fstWord p) == [true] then true :: unaryAddW (sndWord (fstWord p)) (sndWord (fstWord p))
        else true :: true :: unaryAddW (sndWord (fstWord p)) (sndWord (fstWord p))) :=
      (core_ite (core_eq (core_fst_of p_lt) (core_const [true]))
        (core_consBit_of p_vv true)
        (core_consBit_of (core_consBit_of p_vv true) true)).of_eq fun p => by
        simp only [head?_singleton_eq]
    exact core_pair
      (core_clause2W false p_csel true (core_trSlotVarW_of p_t (core_tctxN p_t) p_h hdOff))
      (core_const [])
  have hcl : CorePolyTimeFn (fun p => trLeafClauseStepW (fstWord p) (sndWord p)) := by
    let p_kc := core_fst
    let p_t := core_fst_of core_snd
    let p_h := core_snd_of core_snd
    let p_k := core_fst_of p_kc
    let p_cl := core_snd_of p_kc
    let p_off0 := core_unaryAdd_of (core_tctxCore p_t)
      (core_unaryAdd_of (core_unaryMul_of (core_const (unary 6)) (core_tctxP p_t))
        (core_const (unary 3)))
    let p_csel := core_trSlotVarW_of p_t (core_tctxN p_t) p_h (core_unaryAdd_of p_off0 p_k)
    exact core_pairListFlatMapW_any p_cl (core_pair p_t (core_pair p_h p_csel)) hlit
  have hslot : CorePolyTimeFn (fun p => trLeafSlotW (fstWord p) (sndWord p)) := by
    let p_h := core_fst
    let p_t := core_snd
    let p_n := core_tctxN p_t
    let p_m := core_tctxM p_t
    let p_P := core_tctxP p_t
    let p_C := core_tctxCore p_t
    let p_off0 := core_unaryAdd_of p_C
      (core_unaryAdd_of (core_unaryMul_of (core_const (unary 6)) p_P) (core_const (unary 3)))
    let p_cs0 := core_trSlotVarW_of p_t p_n p_h p_off0
    let p_cc0 := core_trSlotVarW_of p_t p_n p_h (core_unaryAdd_of p_off0 p_m)
    let p_act := core_trSlotVarW_of p_t p_n p_h (core_const [false])
    exact core_pairListConcatW_of
      (core_affineDisjointSumW_of p_m p_cc0 p_cs0 p_act)
      (core_pairListFlatMapW_any (core_pairListZipIdxW_of (core_tctxCNF p_t))
        (core_pair p_t p_h) hcl)
  exact core_pairListFlatMapW_any (core_natRangeW_of (core_tctxP core_id)) core_id hslot

private theorem zipIdx_map_eq_finRange {α : Type} (xs : List α) :
    (xs.map fun x => x).zipIdx = (List.finRange xs.length).map fun k => (xs[k.val]'k.isLt, k.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private theorem trLeafClausesW_eq {n P : Nat} (F : CNF n) {tctx : BWord}
    (hc : TrCtxOK F P tctx) :
    trLeafClausesW tctx = encodeCNFW (trLeafClauses F P) := by
  let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  dsimp only [trLeafClausesW, trLeafClauses]
  rw [hc.hP, natRangeW_eq_fin P]
  refine pairListFlatMapW_encode_typed trLeafSlotW
    (fun h : Fin P => unary h.val) tctx
    (fun h =>
      disjointSumClauses F.length (trVarCChain (m := F.length) ℓ_end h)
        (trVarCSel (m := F.length) ℓ_end h) (trVarPAct (m := F.length) ℓ_end h) ++
      ((List.finRange F.length).flatMap fun k =>
        (F[k.val]'k.isLt).map fun lt =>
          [⟨trVarCSel (m := F.length) ℓ_end h k, false⟩,
            ⟨trVarD (m := F.length) ℓ_end h lt.var (!lt.sign), true⟩]))
    (fun h => ?_) (List.finRange P)
  let S_end := (treeRefSlotIdx ℓ_end h).val * treeRefStride n F.length P
  dsimp only [trLeafSlotW]
  rw [hc.hN, hc.hM, hc.hP, hc.hCore, hc.hCNF, encodeCNFW_append]
  simp only [unaryMulW_eq, unaryAddW_eq, show ([false] : BWord) = unary 0 from rfl]
  have hcs0 : trSlotVarW tctx (unary n) (unary h.val) (unary (1 + 2 * n + (6 * P + 3))) =
      unary (S_end + (1 + 2 * n + 6 * P + 3)) := by
    dsimp only [trSlotVarW, S_end, treeRefSlotIdx, ℓ_end]
    rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
    apply congrArg unary; omega
  have hcc0 : trSlotVarW tctx (unary n) (unary h.val)
        (unary (1 + 2 * n + (6 * P + 3) + F.length)) =
      unary (S_end + (1 + 2 * n + 6 * P + 3 + F.length)) := by
    dsimp only [trSlotVarW, S_end, treeRefSlotIdx, ℓ_end]
    rw [hc.hP, hc.hStride, unaryMulW_eq, unaryAddW_eq, unaryMulW_eq, unaryAddW_eq]
    apply congrArg unary; omega
  have hpAct : trSlotVarW tctx (unary n) (unary h.val) (unary 0) =
      unary (trVarPAct (m := F.length) ℓ_end h).val :=
    trSlotVarW_eq hc ℓ_end h 0 (treeRefStride_pos n F.length P)
  refine congrArg₂ pairListConcatW ?_ ?_
  · rw [hcs0, hcc0, hpAct]
    exact affineDisjointSumW_eq F.length
      (trVarCChain (m := F.length) ℓ_end h)
      (trVarCSel (m := F.length) ℓ_end h)
      (trVarPAct (m := F.length) ℓ_end h)
      (S_end + (1 + 2 * n + 6 * P + 3 + F.length))
      (S_end + (1 + 2 * n + 6 * P + 3))
      (fun j => by dsimp only [trVarCChain, mkTreeRefVar, S_end]; omega)
      (fun j => by dsimp only [trVarCSel, mkTreeRefVar, S_end]; omega)
  · have hzip : pairListZipIdxW (encodeCNFW F) =
        encodePairList ((List.finRange F.length).map fun k =>
          pairWord (unary k.val) (encodeClauseW (F[k.val]'k.isLt))) := by
      dsimp only [encodeCNFW]
      rw [pairListZipIdxW_eq]
      apply congrArg encodePairList
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hzip]
    refine pairListFlatMapW_encode_typed trLeafClauseStepW
      (fun k : Fin F.length => pairWord (unary k.val) (encodeClauseW (F[k.val]'k.isLt)))
      (pairWord tctx (unary h.val))
      (fun k => (F[k.val]'k.isLt).map fun lt =>
        [⟨trVarCSel (m := F.length) ℓ_end h k, false⟩,
          ⟨trVarD (m := F.length) ℓ_end h lt.var (!lt.sign), true⟩])
      (fun k => ?_) (List.finRange F.length)
    dsimp only [trLeafClauseStepW, encodeClauseW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      hc.hCore, hc.hP, hc.hN]
    simp only [unaryMulW_eq, unaryAddW_eq]
    have hcs_k : trSlotVarW tctx (unary n) (unary h.val)
          (unary (1 + 2 * n + (6 * P + 3) + k.val)) =
        unary (trVarCSel (m := F.length) ℓ_end h k).val := by
      have heq : 1 + 2 * n + (6 * P + 3) + k.val = (1 + 2 * n + 6 * P + 3) + k.val := by omega
      rw [heq]
      exact trSlotVarW_eq hc ℓ_end h _ (by dsimp only [treeRefStride]; have := k.isLt; omega)
    rw [hcs_k]
    have hmap_flat : ((F[k.val]'k.isLt).map fun lt =>
          ([⟨trVarCSel (m := F.length) ℓ_end h k, false⟩,
            ⟨trVarD (m := F.length) ℓ_end h lt.var (!lt.sign), true⟩] :
            Clause (treeRefBaseVars n F.length P))) =
        (F[k.val]'k.isLt).flatMap fun lt =>
          [[⟨trVarCSel (m := F.length) ℓ_end h k, false⟩,
            ⟨trVarD (m := F.length) ℓ_end h lt.var (!lt.sign), true⟩]] := by
      induction (F[k.val]'k.isLt) with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [hmap_flat]
    refine pairListFlatMapW_encode_typed trLeafLitStepW encodeLitW
      (pairWord tctx (pairWord (unary h.val) (unary (trVarCSel (m := F.length) ℓ_end h k).val)))
      (fun lt =>
        [[⟨trVarCSel (m := F.length) ℓ_end h k, false⟩,
          ⟨trVarD (m := F.length) ℓ_end h lt.var (!lt.sign), true⟩]])
      (fun lt => ?_) (F[k.val]'k.isLt)
    dsimp only [trLeafLitStepW, encodeLitW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      fstWord_pairWord, sndWord_pairWord, hc.hN, unaryAddW_eq]
    cases hsgn : lt.sign
    · simp only [Bool.false_eq_true, Bool.not_false,
        show ([false] == [true]) = false from rfl, ↓reduceIte, alg_cons_unary]
      have ho : lt.var.val + lt.var.val + 1 + 1 = 1 + 2 * lt.var.val + 1 := by omega
      rw [ho, trSlotVarW_eq hc ℓ_end h (1 + 2 * lt.var.val + 1)
        (by dsimp only [treeRefStride]; have := lt.var.isLt; omega)]
      rfl
    · simp only [Bool.not_true, beq_self_eq_true, ↓reduceIte, alg_cons_unary]
      have ho : lt.var.val + lt.var.val + 1 = 1 + 2 * lt.var.val + 0 := by omega
      rw [ho, trSlotVarW_eq hc ℓ_end h (1 + 2 * lt.var.val + 0)
        (by dsimp only [treeRefStride]; have := lt.var.isLt; omega)]
      rfl

/-- Word-level encoder `baseTreeRefCNFW tctx` producing `encodeCNFW (baseTreeRefCNF F s)`. -/
def baseTreeRefCNFW (tctx : BWord) : BWord :=
  pairListConcatW
    (pairListConcatW
      (pairListConcatW
        (pairListConcatW
          (pairListConcatW (trRootClausesW tctx) (trConsistClausesW tctx))
          (trOutChainClausesW tctx))
        (trInChainClausesW tctx))
      (trEdgePropClausesW tctx))
    (trLeafClausesW tctx)

/-- `baseTreeRefCNFW` runs in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_baseTreeRefCNFW : CorePolyTimeFn baseTreeRefCNFW :=
  core_pairListConcatW_of
    (core_pairListConcatW_of
      (core_pairListConcatW_of
        (core_pairListConcatW_of
          (core_pairListConcatW_of core_trRootClausesW core_trConsistClausesW)
          core_trOutChainClausesW)
        core_trInChainClausesW)
      core_trEdgePropClausesW)
    core_trLeafClausesW

/-- Exact functional specification of `baseTreeRefCNFW` against `baseTreeRefCNF F s`. -/
theorem baseTreeRefCNFW_eq {n : Nat} (F : CNF n) (s : Nat) :
    baseTreeRefCNFW (mkTrCtx (unary n) (unary (max s 1)) (encodeCNFW F)) =
      encodeCNFW (baseTreeRefCNF F s) := by
  have hP : 0 < max s 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  have hc := mkTrCtx_ok F (max s 1)
  dsimp only [baseTreeRefCNFW, baseTreeRefCNF]
  rw [trRootClausesW_eq hP F hc, trConsistClausesW_eq F hc, trOutChainClausesW_eq F hc,
    trInChainClausesW_eq F hc, trEdgePropClausesW_eq F hc, trLeafClausesW_eq F hc]
  simp only [← encodeCNFW_append, List.append_assoc]

/-! ### Zero-Loop Width-`≤ 3` Block-Lifting (`blockLiftClause3W` & `treeRefCNFW`) -/

private def evalBlkSigmaW : List (BWord × Bool) → BWord → Bool
  | [], _ => false
  | (bW, val) :: rest, qW => if qW == bW then val else evalBlkSigmaW rest qW

private def liftClauseGoW (nBaseW : BWord) :
    List BWord → List (BWord × BWord) → List BWord → List (BWord × Bool) → BWord
  | [], lts, selAcc, σList =>
      pairWord
        (encodePairList (selAcc.reverse ++ lts.map fun lb =>
          pairWord (fstWord lb.1)
            (if evalBlkSigmaW σList lb.2 then unaryAddW nBaseW (sndWord lb.1)
             else sndWord lb.1)))
        []
  | bW :: rest, lts, selAcc, σList =>
      let selVarW := unaryAddW (unaryAddW nBaseW nBaseW) bW
      pairListConcatW
        (liftClauseGoW nBaseW rest lts (pairWord [true] selVarW :: selAcc)
          ((bW, false) :: σList))
        (liftClauseGoW nBaseW rest lts (pairWord [false] selVarW :: selAcc)
          ((bW, true) :: σList))

private theorem core_encodePairList_static :
    ∀ (fs : List (BWord → BWord)), (∀ f ∈ fs, CorePolyTimeFn f) →
      CorePolyTimeFn (fun u => encodePairList (fs.map fun f => f u))
  | [], _ => core_const []
  | f :: rs, hfs =>
      core_pair (hfs f List.mem_cons_self)
        (core_encodePairList_static rs fun g hg => hfs g (List.mem_cons_of_mem _ hg))

private theorem core_evalBlkSigmaW :
    ∀ (σFns : List ((BWord → BWord) × Bool)) {fq : BWord → BWord},
      (∀ p ∈ σFns, CorePolyTimeFn p.1) → CorePolyTimeFn fq →
      CorePolyTimeFn (fun u => [evalBlkSigmaW (σFns.map fun p => (p.1 u, p.2)) (fq u)])
  | [], _, _, _ => core_const [false]
  | (fb, val) :: rs, fq, hσ, hq =>
      (core_ite (core_eq hq (hσ (fb, val) List.mem_cons_self)) (core_const [val])
        (core_evalBlkSigmaW rs (fun p hp => hσ p (List.mem_cons_of_mem _ hp)) hq)).of_eq fun u => by
        dsimp only [List.map, evalBlkSigmaW]
        by_cases he : fq u = fb u <;> simp [he]

private theorem core_liftClauseGoW {fn : BWord → BWord} (hn : CorePolyTimeFn fn) :
    ∀ (bsFns : List (BWord → BWord))
      (ltsFns : List ((BWord → BWord) × (BWord → BWord)))
      (selFns : List (BWord → BWord))
      (σFns : List ((BWord → BWord) × Bool)),
      (∀ f ∈ bsFns, CorePolyTimeFn f) →
      (∀ p ∈ ltsFns, CorePolyTimeFn p.1 ∧ CorePolyTimeFn p.2) →
      (∀ f ∈ selFns, CorePolyTimeFn f) →
      (∀ p ∈ σFns, CorePolyTimeFn p.1) →
      CorePolyTimeFn (fun u =>
        liftClauseGoW (fn u) (bsFns.map (· u))
          (ltsFns.map fun p => (p.1 u, p.2 u))
          (selFns.map (· u))
          (σFns.map fun p => (p.1 u, p.2)))
  | [], ltsFns, selFns, σFns, _, hlts, hsel, hσ => by
      let mappedFns : List (BWord → BWord) :=
        selFns.reverse ++ ltsFns.map fun p => fun u =>
          pairWord (fstWord (p.1 u))
            (if evalBlkSigmaW (σFns.map fun q => (q.1 u, q.2)) (p.2 u) then
              unaryAddW (fn u) (sndWord (p.1 u))
             else sndWord (p.1 u))
      have hmapped : ∀ g ∈ mappedFns, CorePolyTimeFn g := by
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hsel g (List.mem_reverse.mp h1)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
          obtain ⟨hp1, hp2⟩ := hlts p hp
          exact core_pair (core_fst_of hp1)
            ((core_ite (core_evalBlkSigmaW σFns hσ hp2)
              (core_unaryAdd_of hn (core_snd_of hp1))
              (core_snd_of hp1)).of_eq fun u => by
              cases evalBlkSigmaW (σFns.map fun q => (q.1 u, q.2)) (p.2 u) <;> simp)
      refine (core_pair (core_encodePairList_static mappedFns hmapped)
        (core_const [])).of_eq fun u => ?_
      dsimp only [List.map, liftClauseGoW, mappedFns]
      rw [List.map_append, List.map_reverse, List.map_map, List.map_map]
      rfl
  | fb :: rs, ltsFns, selFns, σFns, hbs, hlts, hsel, hσ => by
      have hfb := hbs fb List.mem_cons_self
      have hrs : ∀ f ∈ rs, CorePolyTimeFn f := fun f hf => hbs f (List.mem_cons_of_mem _ hf)
      have hselVar := core_unaryAdd_of (core_unaryAdd_of hn hn) hfb
      have hsT : CorePolyTimeFn (fun u =>
          pairWord [true] (unaryAddW (unaryAddW (fn u) (fn u)) (fb u))) :=
        core_pair (core_const [true]) hselVar
      have hsF : CorePolyTimeFn (fun u =>
          pairWord [false] (unaryAddW (unaryAddW (fn u) (fn u)) (fb u))) :=
        core_pair (core_const [false]) hselVar
      have ih0 := core_liftClauseGoW hn rs ltsFns
        ((fun u => pairWord [true] (unaryAddW (unaryAddW (fn u) (fn u)) (fb u))) :: selFns)
        ((fb, false) :: σFns) hrs hlts
        (fun g hg => by rcases List.mem_cons.mp hg with rfl | h; exact hsT; exact hsel g h)
        (fun q hq => by rcases List.mem_cons.mp hq with rfl | h; exact hfb; exact hσ q h)
      have ih1 := core_liftClauseGoW hn rs ltsFns
        ((fun u => pairWord [false] (unaryAddW (unaryAddW (fn u) (fn u)) (fb u))) :: selFns)
        ((fb, true) :: σFns) hrs hlts
        (fun g hg => by rcases List.mem_cons.mp hg with rfl | h; exact hsF; exact hsel g h)
        (fun q hq => by rcases List.mem_cons.mp hq with rfl | h; exact hfb; exact hσ q h)
      exact (core_pairListConcatW_of ih0 ih1).of_eq fun _ => rfl

private theorem liftClauseGoW_eq {N B : Nat} (blockOf : Fin N → Fin B)
    (bs : List (Fin B)) (c : Clause N)
    (selAcc : List (Lit (2 * N + B))) (σ : Fin B → Bool)
    (σList : List (BWord × Bool))
    (hσ : ∀ b : Fin B, evalBlkSigmaW σList (unary b.val) = σ b) :
    liftClauseGoW (unary N) (bs.map fun b => unary b.val)
      (c.map fun l => (encodeLitW l, unary (blockOf l.var).val))
      (selAcc.map encodeLitW) σList =
    encodeCNFW (blockLiftClauseGo blockOf bs c selAcc σ) := by
  induction bs generalizing selAcc σ σList with
  | nil =>
      dsimp only [List.map, liftClauseGoW, blockLiftClauseGo, encodeCNFW,
        encodeClauseW, encodePairList]
      apply congrArg (fun w => pairWord w [])
      apply congrArg encodePairList
      rw [List.map_append, List.map_reverse, List.map_map, List.map_map]
      apply congrArg (List.append _)
      apply List.map_congr_left
      intro l _
      dsimp only [Function.comp_def, encodeLitW]
      rw [fstWord_pairWord, sndWord_pairWord, hσ (blockOf l.var)]
      cases σ (blockOf l.var)
      · simp [liftX0]
      · simp [liftX1, unaryAddW_eq]
  | cons b rest ih =>
      dsimp only [List.map, liftClauseGoW, blockLiftClauseGo]
      simp only [encodeCNFW_append, unaryAddW_eq]
      have hsel_eq : N + N + b.val = (liftSel (n := N) b).val := by dsimp only [liftSel]; omega
      rw [hsel_eq]
      have hsT : pairWord [true] (unary (liftSel (n := N) b).val) :: selAcc.map encodeLitW =
          (⟨liftSel b, true⟩ :: selAcc).map encodeLitW := rfl
      have hsF : pairWord [false] (unary (liftSel (n := N) b).val) :: selAcc.map encodeLitW =
          (⟨liftSel b, false⟩ :: selAcc).map encodeLitW := rfl
      rw [hsT, hsF,
        ih (⟨liftSel b, true⟩ :: selAcc) (fun b' => if b' = b then false else σ b')
          ((unary b.val, false) :: σList) (fun b' => by
            dsimp only [evalBlkSigmaW]
            rw [alg_beq_unary_iff, hσ b']
            by_cases hb : b'.val = b.val
            · simp [Fin.ext hb]
            · have hne : b' ≠ b := fun e => hb (congrArg Fin.val e)
              simp [hb, hne]),
        ih (⟨liftSel b, false⟩ :: selAcc) (fun b' => if b' = b then true else σ b')
          ((unary b.val, true) :: σList) (fun b' => by
            dsimp only [evalBlkSigmaW]
            rw [alg_beq_unary_iff, hσ b']
            by_cases hb : b'.val = b.val
            · simp [Fin.ext hb]
            · have hne : b' ≠ b := fun e => hb (congrArg Fin.val e)
              simp [hb, hne])]

/-- Zero-loop word-level block-lifting on clauses `clW` of width `≤ 3`. -/
def blockLiftClause3W (clW tctx : BWord) : BWord :=
  let nBaseW := tctxBaseVars tctx
  if clW.isEmpty then
    liftClauseGoW nBaseW [] [] [] []
  else
    let lt₀ := fstWord clW
    let r₁ := sndWord clW
    let b₀ := trBlockOfW tctx (sndWord lt₀)
    if r₁.isEmpty then
      liftClauseGoW nBaseW [b₀] [(lt₀, b₀)] [] []
    else
      let lt₁ := fstWord r₁
      let r₂ := sndWord r₁
      let b₁ := trBlockOfW tctx (sndWord lt₁)
      if r₂.isEmpty then
        if b₀ == b₁ then
          liftClauseGoW nBaseW [b₁] [(lt₀, b₀), (lt₁, b₁)] [] []
        else
          liftClauseGoW nBaseW [b₀, b₁] [(lt₀, b₀), (lt₁, b₁)] [] []
      else
        let lt₂ := fstWord r₂
        let b₂ := trBlockOfW tctx (sndWord lt₂)
        let lts3 := [(lt₀, b₀), (lt₁, b₁), (lt₂, b₂)]
        if b₁ == b₂ then
          if b₀ == b₂ then liftClauseGoW nBaseW [b₂] lts3 [] []
          else liftClauseGoW nBaseW [b₀, b₂] lts3 [] []
        else
          if b₀ == b₁ then liftClauseGoW nBaseW [b₁, b₂] lts3 [] []
          else if b₀ == b₂ then liftClauseGoW nBaseW [b₁, b₂] lts3 [] []
          else liftClauseGoW nBaseW [b₀, b₁, b₂] lts3 [] []

private theorem core_beq_ite {fa fb ft ff : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb)
    (ht : CorePolyTimeFn ft) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun p => if fa p == fb p then ft p else ff p) :=
  (core_ite (core_eq ha hb) ht hf).of_eq fun _ => by simp only [head?_singleton_eq]

private theorem core_isEmpty_ite {fa ft ff : BWord → BWord}
    (ha : CorePolyTimeFn fa) (ht : CorePolyTimeFn ft) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun p => if (fa p).isEmpty then ft p else ff p) :=
  (core_ite (core_isNil_of ha) ht hf).of_eq fun _ => by simp only [head?_singleton_eq]

private theorem core_hbs_mem {f₀ f₁ f₂ : BWord → BWord}
    (h0 : CorePolyTimeFn f₀) (h1 : CorePolyTimeFn f₁) (h2 : CorePolyTimeFn f₂) :
    (∀ f ∈ ([f₀] : List (BWord → BWord)), CorePolyTimeFn f) ∧
    (∀ f ∈ ([f₀, f₁] : List (BWord → BWord)), CorePolyTimeFn f) ∧
    (∀ f ∈ ([f₀, f₁, f₂] : List (BWord → BWord)), CorePolyTimeFn f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hnil
    · exact h0
    · nomatch hnil
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | htail
    · exact h0
    · rcases List.mem_cons.mp htail with rfl | hnil
      · exact h1
      · nomatch hnil
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | htail
    · exact h0
    · rcases List.mem_cons.mp htail with rfl | htail2
      · exact h1
      · rcases List.mem_cons.mp htail2 with rfl | hnil
        · exact h2
        · nomatch hnil

private theorem core_hlts_mem {g₀ h₀ g₁ h₁ g₂ h₂ : BWord → BWord}
    (pg0 : CorePolyTimeFn g₀) (ph0 : CorePolyTimeFn h₀)
    (pg1 : CorePolyTimeFn g₁) (ph1 : CorePolyTimeFn h₁)
    (pg2 : CorePolyTimeFn g₂) (ph2 : CorePolyTimeFn h₂) :
    (∀ q ∈ ([(g₀, h₀)] : List ((BWord → BWord) × (BWord → BWord))),
      CorePolyTimeFn q.1 ∧ CorePolyTimeFn q.2) ∧
    (∀ q ∈ ([(g₀, h₀), (g₁, h₁)] : List ((BWord → BWord) × (BWord → BWord))),
      CorePolyTimeFn q.1 ∧ CorePolyTimeFn q.2) ∧
    (∀ q ∈ ([(g₀, h₀), (g₁, h₁), (g₂, h₂)] : List ((BWord → BWord) × (BWord → BWord))),
      CorePolyTimeFn q.1 ∧ CorePolyTimeFn q.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hnil
    · exact ⟨pg0, ph0⟩
    · nomatch hnil
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · exact ⟨pg0, ph0⟩
    · rcases List.mem_cons.mp h1 with rfl | hnil
      · exact ⟨pg1, ph1⟩
      · nomatch hnil
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    · exact ⟨pg0, ph0⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨pg1, ph1⟩
      · rcases List.mem_cons.mp h2 with rfl | hnil
        · exact ⟨pg2, ph2⟩
        · nomatch hnil

private theorem core_lift3_branch {fn fl₀ fb₀ fl₁ fb₁ fl₂ fb₂ : BWord → BWord}
    (pn : CorePolyTimeFn fn)
    (pl₀ : CorePolyTimeFn fl₀) (pb₀ : CorePolyTimeFn fb₀)
    (pl₁ : CorePolyTimeFn fl₁) (pb₁ : CorePolyTimeFn fb₁)
    (pl₂ : CorePolyTimeFn fl₂) (pb₂ : CorePolyTimeFn fb₂) :
    CorePolyTimeFn (fun p =>
      let lts3 := [(fl₀ p, fb₀ p), (fl₁ p, fb₁ p), (fl₂ p, fb₂ p)]
      if fb₁ p == fb₂ p then
        if fb₀ p == fb₂ p then liftClauseGoW (fn p) [fb₂ p] lts3 [] []
        else liftClauseGoW (fn p) [fb₀ p, fb₂ p] lts3 [] []
      else
        if fb₀ p == fb₁ p then liftClauseGoW (fn p) [fb₁ p, fb₂ p] lts3 [] []
        else if fb₀ p == fb₂ p then liftClauseGoW (fn p) [fb₁ p, fb₂ p] lts3 [] []
        else liftClauseGoW (fn p) [fb₀ p, fb₁ p, fb₂ p] lts3 [] []) := by
  have hlts3 := (core_hlts_mem pl₀ pb₀ pl₁ pb₁ pl₂ pb₂).2.2
  have hgo : ∀ (bsFns : List (BWord → BWord)),
      (∀ f ∈ bsFns, CorePolyTimeFn f) →
      CorePolyTimeFn (fun p =>
        liftClauseGoW (fn p) (bsFns.map (· p))
          ([(fl₀ p, fb₀ p), (fl₁ p, fb₁ p), (fl₂ p, fb₂ p)]) [] []) :=
    fun bsFns hbs =>
      core_liftClauseGoW pn bsFns [(fl₀, fb₀), (fl₁, fb₁), (fl₂, fb₂)] [] [] hbs hlts3
        (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hb2 := hgo [fb₂] (core_hbs_mem pb₂ pb₂ pb₂).1
  have hb02 := hgo [fb₀, fb₂] (core_hbs_mem pb₀ pb₂ pb₂).2.1
  have hb12 := hgo [fb₁, fb₂] (core_hbs_mem pb₁ pb₂ pb₂).2.1
  have hball := hgo [fb₀, fb₁, fb₂] (core_hbs_mem pb₀ pb₁ pb₂).2.2
  exact core_beq_ite pb₁ pb₂
    (core_beq_ite pb₀ pb₂ hb2 hb02)
    (core_beq_ite pb₀ pb₁ hb12 (core_beq_ite pb₀ pb₂ hb12 hball))

private theorem core_blockLiftClause3W_gen
    {fcl fn fr₁ fr₂ fl₀ fb₀ fl₁ fb₁ fl₂ fb₂ : BWord → BWord}
    (pcl : CorePolyTimeFn fcl) (pn : CorePolyTimeFn fn)
    (pr₁ : CorePolyTimeFn fr₁) (pr₂ : CorePolyTimeFn fr₂)
    (pl₀ : CorePolyTimeFn fl₀) (pb₀ : CorePolyTimeFn fb₀)
    (pl₁ : CorePolyTimeFn fl₁) (pb₁ : CorePolyTimeFn fb₁)
    (pl₂ : CorePolyTimeFn fl₂) (pb₂ : CorePolyTimeFn fb₂) :
    CorePolyTimeFn (fun p =>
      if (fcl p).isEmpty then
        liftClauseGoW (fn p) [] [] [] []
      else if (fr₁ p).isEmpty then
        liftClauseGoW (fn p) [fb₀ p] [(fl₀ p, fb₀ p)] [] []
      else if (fr₂ p).isEmpty then
        if fb₀ p == fb₁ p then
          liftClauseGoW (fn p) [fb₁ p] [(fl₀ p, fb₀ p), (fl₁ p, fb₁ p)] [] []
        else
          liftClauseGoW (fn p) [fb₀ p, fb₁ p] [(fl₀ p, fb₀ p), (fl₁ p, fb₁ p)] [] []
      else
        let lts3 := [(fl₀ p, fb₀ p), (fl₁ p, fb₁ p), (fl₂ p, fb₂ p)]
        if fb₁ p == fb₂ p then
          if fb₀ p == fb₂ p then liftClauseGoW (fn p) [fb₂ p] lts3 [] []
          else liftClauseGoW (fn p) [fb₀ p, fb₂ p] lts3 [] []
        else
          if fb₀ p == fb₁ p then liftClauseGoW (fn p) [fb₁ p, fb₂ p] lts3 [] []
          else if fb₀ p == fb₂ p then liftClauseGoW (fn p) [fb₁ p, fb₂ p] lts3 [] []
          else liftClauseGoW (fn p) [fb₀ p, fb₁ p, fb₂ p] lts3 [] []) := by
  have hlts_all := core_hlts_mem pl₀ pb₀ pl₁ pb₁ pl₂ pb₂
  have hlen0 : CorePolyTimeFn (fun p => liftClauseGoW (fn p) [] [] [] []) :=
    core_liftClauseGoW pn [] [] [] []
      (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hlen1 : CorePolyTimeFn (fun p => liftClauseGoW (fn p) [fb₀ p] [(fl₀ p, fb₀ p)] [] []) :=
    core_liftClauseGoW pn [fb₀] [(fl₀, fb₀)] [] []
      (core_hbs_mem pb₀ pb₀ pb₀).1 hlts_all.1 (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hlen2_eq : CorePolyTimeFn (fun p =>
      liftClauseGoW (fn p) [fb₁ p] [(fl₀ p, fb₀ p), (fl₁ p, fb₁ p)] [] []) :=
    core_liftClauseGoW pn [fb₁] [(fl₀, fb₀), (fl₁, fb₁)] [] []
      (core_hbs_mem pb₁ pb₁ pb₁).1 hlts_all.2.1 (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hlen2_ne : CorePolyTimeFn (fun p =>
      liftClauseGoW (fn p) [fb₀ p, fb₁ p] [(fl₀ p, fb₀ p), (fl₁ p, fb₁ p)] [] []) :=
    core_liftClauseGoW pn [fb₀, fb₁] [(fl₀, fb₀), (fl₁, fb₁)] [] []
      (core_hbs_mem pb₀ pb₁ pb₁).2.1 hlts_all.2.1 (fun _ h => nomatch h) (fun _ h => nomatch h)
  have h3 := core_lift3_branch pn pl₀ pb₀ pl₁ pb₁ pl₂ pb₂
  exact core_isEmpty_ite pcl hlen0
    (core_isEmpty_ite pr₁ hlen1
      (core_isEmpty_ite pr₂ (core_beq_ite pb₀ pb₁ hlen2_eq hlen2_ne) h3))

private theorem core_blockLiftClause3W :
    CorePolyTimeFn (fun p => blockLiftClause3W (fstWord p) (sndWord p)) :=
  let p_cl := core_fst
  let p_t := core_snd
  let p_lt₀ := core_fst_of p_cl
  let p_r₁ := core_snd_of p_cl
  let p_lt₁ := core_fst_of p_r₁
  let p_r₂ := core_snd_of p_r₁
  let p_lt₂ := core_fst_of p_r₂
  core_blockLiftClause3W_gen p_cl (core_tctxBaseVars p_t) p_r₁ p_r₂
    p_lt₀ (core_trBlockOfW_of p_t (core_snd_of p_lt₀))
    p_lt₁ (core_trBlockOfW_of p_t (core_snd_of p_lt₁))
    p_lt₂ (core_trBlockOfW_of p_t (core_snd_of p_lt₂))

private theorem dedup_pair_eq {α : Type} [DecidableEq α] (b₀ b₁ : α) :
    [b₀, b₁].dedup = if decide (b₀ = b₁) = true then [b₁] else [b₀, b₁] := by
  by_cases h : b₀ = b₁ <;> simp [h]

private theorem dedup_triple_eq {α : Type} [DecidableEq α] (b₀ b₁ b₂ : α) :
    [b₀, b₁, b₂].dedup =
      if decide (b₁ = b₂) = true then
        if decide (b₀ = b₂) = true then [b₂] else [b₀, b₂]
      else
        if decide (b₀ = b₁) = true then [b₁, b₂]
        else if decide (b₀ = b₂) = true then [b₁, b₂]
        else [b₀, b₁, b₂] := by
  by_cases h12 : b₁ = b₂
  · subst h12
    by_cases h01 : b₀ = b₁ <;> simp [h01]
  · by_cases h01 : b₀ = b₁
    · subst h01; simp [h12]
    · by_cases h02 : b₀ = b₂
      · subst h02; simp [h12]
      · simp [h12, h01, h02]

private theorem blockLiftClause3W_eq {n P : Nat} (F : CNF n) {tctx : BWord}
    (hc_ok : TrCtxOK F P tctx)
    {c : Clause (treeRefBaseVars n F.length P)} (hlen : c.length ≤ 3) :
    blockLiftClause3W (encodeClauseW c) tctx =
      encodeCNFW (blockLiftClause (treeRefBlockOf n F.length P) c) := by
  let blk := treeRefBlockOf n F.length P
  have hgo_nil : ∀ (c' : Clause (treeRefBaseVars n F.length P))
      (bs : List (Fin (treeRefBlocks n F.length P))),
      liftClauseGoW (unary (treeRefBaseVars n F.length P))
        (bs.map fun b => unary b.val)
        (c'.map fun l => (encodeLitW l, unary (blk l.var).val)) [] [] =
      encodeCNFW (blockLiftClauseGo blk bs c' [] (fun _ => false)) := fun c' bs =>
    liftClauseGoW_eq blk bs c' [] (fun _ => false) [] (fun _ => rfl)
  have hblkW : ∀ l : Lit (treeRefBaseVars n F.length P),
      trBlockOfW tctx (sndWord (encodeLitW l)) = unary (blk l.var).val := fun l => by
    dsimp only [encodeLitW]; rw [sndWord_pairWord]; exact trBlockOfW_eq hc_ok l.var
  have hiff : ∀ a b : Fin (treeRefBlocks n F.length P),
      decide (a.val = b.val) = decide (a = b) := fun a b => by
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun e => h (Fin.ext e)
      simp [h, hv]
  rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, rest⟩⟩⟩⟩
  · have henc : encodeClauseW ([] : Clause (treeRefBaseVars n F.length P)) = [] := rfl
    have hded : ([] : List (Fin (treeRefBlocks n F.length P))).dedup = [] := rfl
    rw [henc]; dsimp only [blockLiftClause, clauseBlocks, List.map]; rw [hded]
    dsimp only [blockLiftClause3W]; rw [hc_ok.hBaseVars, List.isEmpty_nil]
    simp only [↓reduceIte]; exact hgo_nil [] []
  · have henc : encodeClauseW [l₀] = pairWord (encodeLitW l₀) [] := rfl
    have hded : ([blk l₀.var] : List (Fin (treeRefBlocks n F.length P))).dedup =
        [blk l₀.var] := rfl
    rw [henc]; dsimp only [blockLiftClause, clauseBlocks, List.map]; rw [hded]
    dsimp only [blockLiftClause3W]; rw [hc_ok.hBaseVars]
    simp only [alg_pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
      sndWord_pairWord, List.isEmpty_nil, hblkW l₀]
    exact hgo_nil [l₀] [blk l₀.var]
  · have henc : encodeClauseW [l₀, l₁] =
        pairWord (encodeLitW l₀) (pairWord (encodeLitW l₁) []) := rfl
    rw [henc]; dsimp only [blockLiftClause, clauseBlocks, List.map]; rw [dedup_pair_eq]
    dsimp only [blockLiftClause3W]; rw [hc_ok.hBaseVars]
    simp only [alg_pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
      sndWord_pairWord, List.isEmpty_nil, hblkW l₀, hblkW l₁, alg_beq_unary_iff, hiff]
    cases decide (blk l₀.var = blk l₁.var)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hgo_nil [l₀, l₁] [blk l₀.var, blk l₁.var]
    · simp only [↓reduceIte]; exact hgo_nil [l₀, l₁] [blk l₁.var]
  · have henc : encodeClauseW [l₀, l₁, l₂] =
        pairWord (encodeLitW l₀) (pairWord (encodeLitW l₁) (pairWord (encodeLitW l₂) [])) := rfl
    rw [henc]; dsimp only [blockLiftClause, clauseBlocks, List.map]; rw [dedup_triple_eq]
    dsimp only [blockLiftClause3W]; rw [hc_ok.hBaseVars]
    simp only [alg_pairWord_isEmpty, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
      sndWord_pairWord, hblkW l₀, hblkW l₁, hblkW l₂, alg_beq_unary_iff, hiff]
    cases decide (blk l₁.var = blk l₂.var)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases decide (blk l₀.var = blk l₁.var)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases decide (blk l₀.var = blk l₂.var)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hgo_nil [l₀, l₁, l₂] [blk l₀.var, blk l₁.var, blk l₂.var]
        · simp only [↓reduceIte]
          exact hgo_nil [l₀, l₁, l₂] [blk l₁.var, blk l₂.var]
      · simp only [↓reduceIte]
        exact hgo_nil [l₀, l₁, l₂] [blk l₁.var, blk l₂.var]
    · simp only [↓reduceIte]
      cases decide (blk l₀.var = blk l₂.var)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hgo_nil [l₀, l₁, l₂] [blk l₀.var, blk l₂.var]
      · simp only [↓reduceIte]
        exact hgo_nil [l₀, l₁, l₂] [blk l₂.var]
  · simp only [List.length_cons] at hlen; omega

/-- Word-level block-lifted formula compiler `treeRefCNFW tctx` producing
`encodeCNFW (treeRefCNF F s)`. -/
def treeRefCNFW (tctx : BWord) : BWord :=
  pairListFlatMapW blockLiftClause3W (baseTreeRefCNFW tctx) tctx

/-- `treeRefCNFW` runs in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_treeRefCNFW : CorePolyTimeFn treeRefCNFW :=
  core_pairListFlatMapW_any core_baseTreeRefCNFW core_id core_blockLiftClause3W

/-- Exact functional specification of `treeRefCNFW` against `treeRefCNF F s`. -/
theorem treeRefCNFW_eq {n : Nat} (F : CNF n) (s : Nat) :
    treeRefCNFW (mkTrCtx (unary n) (unary (max s 1)) (encodeCNFW F)) =
      encodeCNFW (treeRefCNF F s) := by
  let tctx := mkTrCtx (unary n) (unary (max s 1)) (encodeCNFW F)
  have hc_ok : TrCtxOK F (max s 1) tctx := mkTrCtx_ok F (max s 1)
  dsimp only [treeRefCNFW, treeRefCNF, blockLiftCNF, treeRefLiftedVars]
  rw [show mkTrCtx (unary n) (unary (max s 1)) (encodeCNFW F) = tctx from rfl,
    baseTreeRefCNFW_eq F s]
  dsimp only [pairListFlatMapW]
  rw [show encodeCNFW (baseTreeRefCNF F s) =
      encodePairList ((baseTreeRefCNF F s).map encodeClauseW) from rfl,
    pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as : CNF (treeRefBaseVars n F.length (max s 1)))
      (bs : CNF (2 * treeRefBaseVars n F.length (max s 1) + treeRefBlocks n F.length (max s 1))),
      (∀ c ∈ as, c.length ≤ 3) →
      (as.map encodeClauseW).foldl
        (fun st item => pairListConcatW (blockLiftClause3W item tctx) st)
        (encodeCNFW bs) =
      encodeCNFW
        (as.reverse.flatMap (blockLiftClause (treeRefBlockOf n F.length (max s 1))) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs _; rfl
    | cons a rs ih =>
        intro bs hwidth
        simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [blockLiftClause3W_eq F hc_ok (hwidth a List.mem_cons_self), ← encodeCNFW_append]
        exact ih _ fun d hd => hwidth d (List.mem_cons_of_mem _ hd)
  have h0 := hgen (baseTreeRefCNF F s).reverse [] (fun c hc =>
    baseTreeRefCNF_clause_width_le_three F s c (List.mem_reverse.mp hc))
  simp only [List.map_reverse, List.reverse_reverse, List.append_nil] at h0
  exact h0

end TreeRefWordCompiler

/-! ## Section 2: `algAutomateReductionW`, Correctness, and Universal Bounds -/

section AlgebraicAutomatabilityReduction

private theorem alg_nat_add_one_le_two_pow (x : Nat) : x + 1 ≤ 2 ^ x := by
  induction x with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ']; omega

private theorem alg_exists_pow_two_gt_mul_pow (B D : Nat) :
    ∃ m : Nat, 1 ≤ m ∧ B * m ^ D < 2 ^ m := by
  let k := B + 2 * D + 6
  let m := 2 ^ k
  have hk_lt : 6 * (B + 1) * (D + 1) ^ 2 < m := by
    have h6 : 6 < 2 ^ 6 := by decide
    have hB := alg_nat_add_one_le_two_pow B
    have hD := alg_nat_add_one_le_two_pow D
    have hm_eq : m = 2 ^ 6 * 2 ^ B * 2 ^ D * 2 ^ D := by
      dsimp only [m, k]; simp only [Nat.pow_add]; ring
    rw [hm_eq]
    have hmul : (B + 1) * (D + 1) ^ 2 ≤ 2 ^ B * (2 ^ D * 2 ^ D) := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul hB (Nat.mul_le_mul hD hD)
    rw [Nat.mul_assoc 6, Nat.mul_assoc (2 ^ 6 * 2 ^ B), Nat.mul_assoc (2 ^ 6)]
    have hpos_r : 0 < 2 ^ B * (2 ^ D * 2 ^ D) :=
      Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    exact Nat.mul_lt_mul_of_lt_of_le h6 hmul hpos_r
  have hk_le : k ≤ 6 * (B + 1) * (D + 1) := by
    have h1 : 6 * (B + 1) * (D + 1) = 6 * B * D + 6 * B + 6 * D + 6 := by ring
    dsimp only [k]; omega
  have hsum_lt : B + D * k < m := by
    have hdk : B + D * k ≤ (D + 1) * k := by
      have : B ≤ k := by dsimp only [k]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (D + 1) * k ≤ 6 * (B + 1) * (D + 1) ^ 2 := by
      have : (D + 1) * k ≤ (D + 1) * (6 * (B + 1) * (D + 1)) := Nat.mul_le_mul_left _ hk_le
      have hsq : (D + 1) * (6 * (B + 1) * (D + 1)) = 6 * (B + 1) * (D + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_left_comm (D + 1), Nat.mul_assoc]
      omega
    exact lt_of_le_of_lt (le_trans hdk hle) hk_lt
  have hpow2_pos : ∀ e : Nat, 0 < 2 ^ e := fun e => Nat.pow_pos (by decide : 0 < 2)
  refine ⟨m, hpow2_pos k, ?_⟩
  have hB_lt : B < 2 ^ B := alg_nat_add_one_le_two_pow B
  have hp : m ^ D = 2 ^ (D * k) := by dsimp only [m]; rw [← Nat.pow_mul, Nat.mul_comm]
  have h1 : B * m ^ D < 2 ^ B * 2 ^ (D * k) := by
    rw [← hp]; exact Nat.mul_lt_mul_of_pos_right hB_lt (Nat.pow_pos (hpow2_pos k))
  have hexp : 2 ^ B * 2 ^ (D * k) = 2 ^ (B + D * k) := (Nat.pow_add 2 B (D * k)).symm
  have h2lt : 2 ^ (B + D * k) < 2 ^ m := Nat.pow_lt_pow_right (by decide) hsum_lt
  omega

private theorem list_len_le_encodePairList (xs : List BWord) :
    xs.length ≤ (encodePairList xs).length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons a rs ih => simp only [List.length_cons, encodePairList, pairWord_length]; omega

/-- Polynomial-time algebraic automatability reduction `algAutomateReductionW Cs`: maps any binary
SAT instance `xs : BWord` via `binWordToCNFW` to the canonical formula encoding
`encodeFormula (treeRefCNF F s).toFormula` with `s = (Cs + 4) * kLog` and `n = n₀ + (s + 4)`. -/
def algAutomateReductionW (Cs : Nat) (xs : BWord) : BWord :=
  let bc := binWordToCNFW xs
  let n₀W := fstWord bc
  let cnfW := sndWord bc
  let sW := unaryMulW (unary (Cs + 4)) (clog2BoundW xs)
  let nW := unaryAddW n₀W (unaryAddW sW (unary 4))
  let tctx := mkTrCtx nW (unaryMax1W sW) cnfW
  encodeCanonicalFormulaW (tctxLiftedVars tctx) (treeRefCNFW tctx)

/-- `algAutomateReductionW Cs` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_algAutomateReductionW (Cs : Nat) : CorePolyTimeFn (algAutomateReductionW Cs) := by
  let hn₀ := core_fst_of core_binWordToCNFW
  let hcnf := core_snd_of core_binWordToCNFW
  let hs := core_unaryMul_of (core_const (unary (Cs + 4))) core_clog2BoundW
  let hn := core_unaryAdd_of hn₀ (core_unaryAdd_of hs (core_const (unary 4)))
  let htctx := core_mkTrCtx hn (core_unaryMax1W_of hs) hcnf
  let hv := core_tctxLiftedVars htctx
  let htr := core_comp core_treeRefCNFW htctx
  exact (core_comp core_encodeCanonicalFormulaW (core_pair hv htr)).of_eq fun xs => by
    simp [algAutomateReductionW, fstWord_pairWord, sndWord_pairWord]

/-- Exact functional and satisfiability specification of `algAutomateReductionW`. -/
theorem algAutomateReductionW_spec (Cs : Nat) (xs : BWord) :
    ∃ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
      1 ≤ n₀ ∧ n₀ ≤ xs.length + 1 ∧ F₀.length ≤ xs.length + 2 ∧
      binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) ∧
      (satWordBin xs = true ↔ ∃ α : Fin n₀ → Bool, F₀.eval α = true) ∧
      clog2BoundW xs = unary kLog ∧ 1 ≤ kLog ∧ xs.length + 2 < 2 ^ kLog ∧
      (let s := (Cs + 4) * kLog
       let n := n₀ + (s + 4)
       ∃ hn : n₀ ≤ n,
         let F := liftCNF n hn F₀
         4 ≤ s ∧ max s 1 = s ∧ max s 1 < 2 ^ n ∧
         algAutomateReductionW Cs xs = encodeFormula (treeRefCNF F s).toFormula ∧
         (satWordBin xs = true ↔ ∃ β : Fin n → Bool, F.eval β = true)) := by
  obtain ⟨n₀, F₀, hn₀1, hn₀le, hF₀len, hbc, hsat₀⟩ := binWordToCNFW_spec xs
  obtain ⟨kLog, hkLogW, hkLog1, _, hkLog_pow⟩ := clog2BoundW_spec xs
  let s := (Cs + 4) * kLog
  let n := n₀ + (s + 4)
  have hs4 : 4 ≤ s := by
    calc 4 = 4 * 1 := rfl
      _ ≤ (Cs + 4) * kLog := Nat.mul_le_mul (by omega) hkLog1
  have hs_max : max s 1 = s := Nat.max_eq_left (by omega)
  have hn_le : n₀ ≤ n := by omega
  have hs_lt_pow : max s 1 < 2 ^ n := by
    rw [hs_max]
    have h1 := alg_nat_add_one_le_two_pow s
    have h2 : 2 ^ s ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let F := liftCNF n hn_le F₀
  have hred : algAutomateReductionW Cs xs = encodeFormula (treeRefCNF F s).toFormula := by
    dsimp only [algAutomateReductionW]
    rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, unaryMulW_eq]
    have hnW : unaryAddW (unary n₀) (unaryAddW (unary s) (unary 4)) = unary n := by
      simp only [unaryAddW_eq]; rfl
    rw [hnW, unaryMax1W_eq, ← encodeCNFW_liftCNF hn_le F₀]
    have hc := mkTrCtx_ok F (max s 1)
    rw [hc.hLiftedVars, treeRefCNFW_eq F s, encodeCanonicalFormulaW_eq (treeRefCNF F s)]
  refine ⟨n₀, F₀, kLog, hn₀1, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, hkLog_pow,
    hn_le, hs4, hs_max, hs_lt_pow, hred, ?_⟩
  exact Iff.trans hsat₀ (eval_liftCNF_iff hn_le F₀)

/-- Parameter-uniform polynomial bounds on `(algAutomateReductionW Cs xs).length` and on the
satisfiable-case `nsF2Verifier` and `pcrF2Verifier` witness lengths, with universal constants
`(C_amp, D_amp)` independent of `(Cs, xs)`. -/
theorem algAutomateReductionW_universal_bounds :
    ∃ C_amp D_amp : Nat, 1 ≤ D_amp ∧ ∀ (Cs : Nat) (xs : BWord),
      ∀ (n₀ : Nat) (F₀ : CNF n₀) (kLog : Nat),
        n₀ ≤ xs.length + 1 →
        F₀.length ≤ xs.length + 2 →
        binWordToCNFW xs = pairWord (unary n₀) (encodeCNFW F₀) →
        clog2BoundW xs = unary kLog →
        1 ≤ kLog →
        ∀ (hn : n₀ ≤ n₀ + ((Cs + 4) * kLog + 4)),
          let s := (Cs + 4) * kLog
          let n := n₀ + (s + 4)
          let F := liftCNF n hn F₀
          let P := (xs.length + 2) * (s + 1)
          (algAutomateReductionW Cs xs).length ≤ C_amp * P ^ D_amp ∧
          (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_amp * P ^ D_amp ∧
          ((∃ β : Fin n → Bool, F.eval β = true) →
            (∃ pf : BWord, pf.length ≤ C_amp * P ^ D_amp ∧
              nsF2Verifier.accepts (algAutomateReductionW Cs xs) pf = true) ∧
            (∃ pf : BWord, pf.length ≤ C_amp * P ^ D_amp ∧
              pcrF2Verifier.accepts (algAutomateReductionW Cs xs) pf = true)) := by
  obtain ⟨C_b, D_b, hCb⟩ := core_out_len_bound core_binWordToCNFW
  obtain ⟨C_ctx, D_ctx, hCctx⟩ :=
    core_out_len_bound (core_mkTrCtx core_fst (core_fst_of core_snd) (core_snd_of core_snd))
  obtain ⟨C_tr, D_tr, hCtr⟩ := core_out_len_bound core_treeRefCNFW
  obtain ⟨C_e, D_e, hCe⟩ := core_out_len_bound core_encodeCanonicalFormulaW
  obtain ⟨C_ns, K_ns, h_ns_wit⟩ := treeRef_sat_nsF2_witness
  obtain ⟨C_pcr, K_pcr, h_pcr_wit⟩ := treeRef_sat_pcrF2_witness
  let E_in := max D_b 2
  let D_t := max (E_in * D_ctx) 1
  let D_cnf := max (D_t * D_tr) 4
  let D_amp := D_cnf + D_cnf * D_e + D_cnf * K_ns + D_cnf * K_pcr + 1
  let C_t := (C_ctx + 1) * (40 + C_b) ^ D_ctx
  let C_cnf := (C_tr + 1) * (C_t + 1) ^ D_tr
  let C_base := 8 * C_cnf + 600
  let C_x := (C_e + 1) * (3 * C_base + 10) ^ D_e
  let C_wns := C_ns * C_base ^ K_ns
  let C_wpcr := C_pcr * C_base ^ K_pcr
  let C_amp := C_x + C_base + C_wns + C_wpcr + 1
  refine ⟨C_amp, D_amp, by omega,
    fun Cs xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn => ?_⟩
  let s := (Cs + 4) * kLog
  let n := n₀ + (s + 4)
  let F := liftCNF n hn F₀
  let P := (xs.length + 2) * (s + 1)
  have hs4 : 4 ≤ s :=
    Nat.mul_le_mul (show 4 ≤ Cs + 4 by omega) hkLog1
  have hs_max : max s 1 = s := Nat.max_eq_left (by omega)
  have hP10 : 10 ≤ P :=
    Nat.mul_le_mul (show 2 ≤ xs.length + 2 by omega) (show 5 ≤ s + 1 by omega)
  have hP1 : 1 ≤ P := by omega
  have hP_mono : ∀ {a b : Nat}, a ≤ b → P ^ a ≤ P ^ b :=
    fun hab => Nat.pow_le_pow_right hP1 hab
  have hxs_le : xs.length + 1 ≤ P :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  have hs1_le : s + 1 ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have hn1_le : n + 1 ≤ 7 * P := by dsimp only [n]; omega
  have hm1_le : F.length + 1 ≤ 2 * P := by
    rw [liftCNF_length]
    have : F₀.length ≤ P := le_trans hF₀len (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hlifted_le : treeRefLiftedVars n F.length (max s 1) ≤ 450 * P ^ 3 := by
    rw [hs_max]
    dsimp only [treeRefLiftedVars, treeRefBaseVars, treeRefBlocks, treeRefStride,
      treeRefBlockStride]
    have hstr : 1 + 2 * n + (6 * s + 2 * F.length + 4) ≤ 25 * P := by omega
    have hbst : 1 + (6 * s + 2 * F.length + 4) ≤ 13 * P := by omega
    have hslots : (n + 1) * s ≤ 7 * P ^ 2 := by
      calc (n + 1) * s ≤ (7 * P) * P := Nat.mul_le_mul hn1_le (by omega)
        _ = 7 * P ^ 2 := by rw [Nat.pow_two]; ring
    have hb1 : (n + 1) * s * (1 + 2 * n + (6 * s + 2 * F.length + 4)) ≤ 175 * P ^ 3 := by
      calc _ ≤ (7 * P ^ 2) * (25 * P) := Nat.mul_le_mul hslots hstr
        _ = 175 * P ^ 3 := by rw [Nat.pow_succ]; ring
    have hb2 : (n + 1) * s * (1 + (6 * s + 2 * F.length + 4)) ≤ 91 * P ^ 3 := by
      calc _ ≤ (7 * P ^ 2) * (13 * P) := Nat.mul_le_mul hslots hbst
        _ = 91 * P ^ 3 := by rw [Nat.pow_succ]; ring
    omega
  have hcnf0_le : (encodeCNFW F₀).length ≤ C_b * P ^ D_b := by
    have h1 : (encodeCNFW F₀).length ≤ (binWordToCNFW xs).length := by
      rw [hbc, pairWord_length]; omega
    exact le_trans h1 (le_trans (hCb xs) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxs_le _)))
  let tctx := mkTrCtx (unary n) (unary (max s 1)) (encodeCNFW F)
  have htctx_len : tctx.length ≤ C_t * P ^ D_t := by
    have hF_enc : encodeCNFW F = encodeCNFW F₀ := encodeCNFW_liftCNF hn F₀
    have htctx_eq : tctx = mkTrCtx (unary n) (unary s) (encodeCNFW F₀) := by
      dsimp only [tctx]; rw [hs_max, hF_enc]
    rw [htctx_eq]
    have h1 := hCctx (pairWord (unary n) (pairWord (unary s) (encodeCNFW F₀)))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, unary_length] at h1
    have hPb : P ^ D_b ≤ P ^ E_in := hP_mono (le_max_left _ _)
    have hP2 : P ^ 2 ≤ P ^ E_in := hP_mono (le_max_right _ _)
    have hP1E : P ≤ P ^ E_in := le_trans (Nat.le_self_pow (by decide) P) hP2
    have hPE : 1 ≤ P ^ E_in := Nat.pow_pos hP1
    have harg : 2 * (n + 1) + (2 * (s + 1) + (encodeCNFW F₀).length + 1) + 1 + 1 ≤
        (40 + C_b) * P ^ E_in := by
      have hc_e := le_trans hcnf0_le (Nat.mul_le_mul_left _ hPb)
      have hn_e : n + 1 ≤ 7 * P ^ E_in := le_trans hn1_le (Nat.mul_le_mul_left 7 hP1E)
      have hs_e : s + 1 ≤ P ^ E_in := le_trans hs1_le hP1E
      rw [Nat.add_mul]; omega
    have hpow := Nat.pow_le_pow_left harg D_ctx
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hle1 := le_trans h1 (Nat.mul_le_mul (show C_ctx ≤ C_ctx + 1 by omega) hpow)
    rw [← Nat.mul_assoc] at hle1
    exact le_trans hle1 (Nat.mul_le_mul_left C_t (hP_mono (le_max_left _ _)))
  have htr_len : (encodeCNFW (treeRefCNF F s)).length ≤ C_cnf * P ^ D_cnf := by
    rw [← treeRefCNFW_eq F s, show mkTrCtx (unary n) (unary (max s 1)) (encodeCNFW F) = tctx from rfl]
    have h1 := hCtr tctx
    have hPT : 1 ≤ P ^ D_t := Nat.pow_pos hP1
    have harg : tctx.length + 1 ≤ (C_t + 1) * P ^ D_t := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.pow_le_pow_left harg D_tr
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hle1 := le_trans h1 (Nat.mul_le_mul (show C_tr ≤ C_tr + 1 by omega) hpow)
    rw [← Nat.mul_assoc] at hle1
    exact le_trans hle1 (Nat.mul_le_mul_left C_cnf (hP_mono (le_max_left _ _)))
  have hcnfSize_le : BussFregePHP.cnfSize (treeRefCNF F s) ≤
      7 * (encodeCNFW (treeRefCNF F s)).length := by
    have h1 := BussFregePHP.cnfSize_le 7 (treeRefCNF F s) fun c hc => by
      have hw := treeRefCNF_clause_width_le_six F s c hc; omega
    have h2 : (treeRefCNF F s).length ≤ (encodeCNFW (treeRefCNF F s)).length := by
      simpa [encodeCNFW] using list_len_le_encodePairList ((treeRefCNF F s).map encodeClauseW)
    calc BussFregePHP.cnfSize (treeRefCNF F s)
        ≤ (treeRefCNF F s).length * 7 := h1
      _ ≤ (encodeCNFW (treeRefCNF F s)).length * 7 := Nat.mul_le_mul_right 7 h2
      _ = 7 * (encodeCNFW (treeRefCNF F s)).length := Nat.mul_comm _ 7
  have hFullBase_le : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
      BussFregePHP.cnfSize (treeRefCNF F s) +
      (encodeCNFW (treeRefCNF F s)).length +
      treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_base * P ^ D_cnf := by
    have hms1_le : max s 1 + 1 ≤ P := by rw [hs_max]; exact hs1_le
    have h3_cnf : P ^ 3 ≤ P ^ D_cnf := hP_mono (le_trans (by decide : 3 ≤ 4) (le_max_right _ _))
    have h4_cnf : P ^ 4 ≤ P ^ D_cnf := hP_mono (le_max_right _ _)
    have h1_cnf : 1 ≤ P ^ D_cnf := Nat.pow_pos hP1
    have hns_sq : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 ≤ 49 * P ^ D_cnf := by
      have hp1 : (n + 1) ^ 2 ≤ 49 * P ^ 2 := by
        calc (n + 1) ^ 2 ≤ (7 * P) ^ 2 := Nat.pow_le_pow_left hn1_le 2
          _ = 49 * P ^ 2 := by ring
      have hp2 : (max s 1 + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hms1_le 2
      have hm : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 ≤ 49 * P ^ 4 := by
        calc _ ≤ (49 * P ^ 2) * P ^ 2 := Nat.mul_le_mul hp1 hp2
          _ = 49 * P ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_add]
      exact le_trans hm (Nat.mul_le_mul_left 49 h4_cnf)
    have hsm : (max s 1 + 1) * (F.length + 1) ≤ 2 * P ^ D_cnf := by
      have hm : (max s 1 + 1) * (F.length + 1) ≤ 2 * P ^ 2 := by
        calc _ ≤ P * (2 * P) := Nat.mul_le_mul hms1_le hm1_le
          _ = 2 * P ^ 2 := by rw [Nat.pow_two]; ring
      exact le_trans hm
        (Nat.mul_le_mul_left 2 (hP_mono (le_trans (by decide : 2 ≤ 4) (le_max_right _ _))))
    have h8tr : BussFregePHP.cnfSize (treeRefCNF F s) +
        (encodeCNFW (treeRefCNF F s)).length ≤ 8 * C_cnf * P ^ D_cnf := by
      have h8 : 8 * (encodeCNFW (treeRefCNF F s)).length ≤ 8 * C_cnf * P ^ D_cnf := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 htr_len
      omega
    have hlv := le_trans hlifted_le (Nat.mul_le_mul_left 450 h3_cnf)
    have hd : C_base * P ^ D_cnf = 8 * C_cnf * P ^ D_cnf + 600 * P ^ D_cnf := by
      dsimp only [C_base]; rw [Nat.add_mul]
    rw [hd]; omega
  have hred_canon : algAutomateReductionW Cs xs =
      encodeCanonicalFormulaW (unary (treeRefLiftedVars n F.length (max s 1)))
        (encodeCNFW (treeRefCNF F s)) := by
    dsimp only [algAutomateReductionW]
    rw [hbc, hkLogW, fstWord_pairWord, sndWord_pairWord, unaryMulW_eq]
    have hnW : unaryAddW (unary n₀) (unaryAddW (unary s) (unary 4)) = unary n := by
      simp only [unaryAddW_eq]; rfl
    rw [hnW, unaryMax1W_eq, ← encodeCNFW_liftCNF hn F₀,
      (mkTrCtx_ok F (max s 1)).hLiftedVars, treeRefCNFW_eq F s]
  have hred_eq : algAutomateReductionW Cs xs = encodeFormula (treeRefCNF F s).toFormula := by
    rw [hred_canon, encodeCanonicalFormulaW_eq (treeRefCNF F s)]
  have h1_cnf : 1 ≤ P ^ D_cnf := Nat.pow_pos hP1
  have hred_len : (algAutomateReductionW Cs xs).length ≤ C_amp * P ^ D_amp := by
    rw [hred_canon]
    have h1 := hCe (pairWord (unary (treeRefLiftedVars n F.length (max s 1)))
      (encodeCNFW (treeRefCNF F s)))
    simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, unary_length] at h1
    have harg : 2 * (treeRefLiftedVars n F.length (max s 1) + 1) +
        (encodeCNFW (treeRefCNF F s)).length + 1 + 1 ≤ (3 * C_base + 10) * P ^ D_cnf := by
      have hd : (3 * C_base + 10) * P ^ D_cnf = 3 * (C_base * P ^ D_cnf) + 10 * P ^ D_cnf := by
        ring
      rw [hd]; omega
    have hpow := Nat.pow_le_pow_left harg D_e
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hle1 := le_trans h1 (Nat.mul_le_mul (Nat.le_succ C_e) hpow)
    rw [← Nat.mul_assoc] at hle1
    have hle2 := le_trans hle1 (Nat.mul_le_mul_left C_x (hP_mono (b := D_amp) (by omega)))
    exact le_trans hle2 (Nat.mul_le_mul_right _ (show C_x ≤ C_amp by omega))
  have hmeta_len : (encodeCNFW (treeRefCNF F s)).length +
      treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_amp * P ^ D_amp := by
    have h1 : (encodeCNFW (treeRefCNF F s)).length +
        treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_base * P ^ D_cnf := by omega
    have h2 := le_trans h1 (Nat.mul_le_mul_left C_base (hP_mono (b := D_amp) (by omega)))
    exact le_trans h2 (Nat.mul_le_mul_right _ (show C_base ≤ C_amp by omega))
  refine ⟨hred_len, hmeta_len, fun ⟨β, hβ⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨pf, hpf_len, hpf_acc⟩ := h_ns_wit F s hβ
    have hbase_ns : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
        (encodeCNFW (treeRefCNF F s)).length +
        treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_base * P ^ D_cnf := by omega
    have hp := Nat.pow_le_pow_left hbase_ns K_ns
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hle1 := le_trans hpf_len (Nat.mul_le_mul_left C_ns hp)
    rw [← Nat.mul_assoc] at hle1
    have hle2 := le_trans hle1 (Nat.mul_le_mul_left C_wns (hP_mono (b := D_amp) (by omega)))
    exact ⟨pf, le_trans hle2 (Nat.mul_le_mul_right _ (show C_wns ≤ C_amp by omega)),
      hred_eq ▸ hpf_acc⟩
  · obtain ⟨pf, hpf_len, hpf_acc⟩ := h_pcr_wit F s hβ
    have hp := Nat.pow_le_pow_left hFullBase_le K_pcr
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hle1 := le_trans hpf_len (Nat.mul_le_mul_left C_pcr hp)
    rw [← Nat.mul_assoc] at hle1
    have hle2 := le_trans hle1 (Nat.mul_le_mul_left C_wpcr (hP_mono (b := D_amp) (by omega)))
    exact ⟨pf, le_trans hle2 (Nat.mul_le_mul_right _ (show C_wpcr ≤ C_amp by omega)),
      hred_eq ▸ hpf_acc⟩

end AlgebraicAutomatabilityReduction

/-! ## Section 3: `NP`-Hardness of Automating Nullstellensatz (`NS`) and `PCR` -/

section AlgebraicAutomatabilityNPHardness

private theorem automating_treeRef_verifier_implies_satWordBin_inP
    (V : CookReckhowVerifier) (chk : BWord → BWord → Bool)
    (hcore_chk : CorePolyTimeFn (fun p => [chk (fstWord p) (sndWord p)]))
    (hchk_iff : ∀ {n : Nat} (φ : Formula n) (pf : BWord),
      V.accepts (encodeFormula φ) pf = true ↔ chk (encodeFormula φ) pf = true)
    (hsat_branch : ∀ {B : Nat} {x : BWord},
      ((∃ pf : BWord, pf.length ≤ B ∧ nsF2Verifier.accepts x pf = true) ∧
       (∃ pf : BWord, pf.length ≤ B ∧ pcrF2Verifier.accepts x pf = true)) →
      ∃ pf : BWord, pf.length ≤ B ∧ V.accepts x pf = true)
    (hunsat_lb : ∀ {n : Nat} (F : CNF n), F.Unsatisfiable →
      ∀ {s : Nat}, 4 ≤ s → ∀ {pf : BWord},
        V.accepts (encodeFormula (treeRefCNF F s).toFormula) pf = true →
        2 ^ ((s / 2 - 3) / 3) ≤ 4096 *
          (pf.length + (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ 5)
    (hAuto : Automatable V) :
    SATCertificate.InP satWordBin := by
  obtain ⟨prog, c, k, hauto⟩ := hAuto
  obtain ⟨C_amp, D_amp, hD_pos, h_amp⟩ := algAutomateReductionW_universal_bounds
  let C_tot := c * (2 * C_amp + 1) ^ k + 1
  let D_T := (k + 1) * D_amp
  let D_poly := 5 * D_T
  let C_Z := 2 * C_amp + C_tot + 2
  let K_rhs := 4096 * C_Z ^ 5
  let B_c := (K_rhs + 1) * (12 * D_poly + 19) ^ D_poly
  obtain ⟨m₀, hm₀1, hm₀_pow⟩ := alg_exists_pow_two_gt_mul_pow B_c D_poly
  let M_mult := 2 * D_poly + m₀ + 1
  let Cs := 6 * M_mult - 4
  have hCs_add : Cs + 4 = 6 * M_mult := by dsimp only [Cs, M_mult]; omega
  let bX : BWord → BWord := fun xs => List.replicate (C_tot * ((true :: xs).length + 1) ^ D_T) true
  let hsW : BWord → BWord := fun xs => unaryMulW (unary (Cs + 4)) (clog2BoundW xs)
  let bS : BWord → BWord := fun xs => List.replicate (1 * ((hsW xs).tail.length + 1) ^ D_T) true
  let budW : BWord → BWord := fun xs => List.replicate ((bX xs).length * (bS xs).length) true
  let pfRun : BWord → BWord := fun xs =>
    (evalTransducer prog (algAutomateReductionW Cs xs) ((budW xs).length + 1)).getD []
  let D_alg : BWord → Bool := fun xs => chk (algAutomateReductionW Cs xs) (pfRun xs)
  have hbX : CorePolyTimeFn bX :=
    core_comp (core_polyBudget C_tot D_T) (core_consBit_of core_id true)
  have hhsW : CorePolyTimeFn hsW :=
    core_unaryMul_of (core_const (unary (Cs + 4))) core_clog2BoundW
  have hbS : CorePolyTimeFn bS :=
    core_comp (core_polyBudget 1 D_T) (core_tailW_of hhsW)
  have hbud : CorePolyTimeFn budW := by
    simpa only [budW, List.length_replicate] using core_unaryLenMul hbX hbS
  have hpfRun : CorePolyTimeFn pfRun :=
    core_evalTransducerBounded hbud (core_algAutomateReductionW Cs) prog
  have hD_core : CorePolyTimeFn (fun xs => [D_alg xs]) :=
    (core_comp hcore_chk (core_pair (core_algAutomateReductionW Cs) hpfRun)).of_eq fun xs => by
      simp only [D_alg, fstWord_pairWord, sndWord_pairWord]
  have hD_inP : SATCertificate.InP D_alg := corePolyTimeFn_bool_to_inP hD_core
  suffices heq : D_alg = satWordBin by rwa [← heq]
  funext xs
  obtain ⟨n₀, F₀, kLog, _, hn₀le, hF₀len, hbc, hsat₀, hkLogW, hkLog1, hkLog_pow,
    hn_le, hs4, _, _, hred_eq, hsat_iff⟩ := algAutomateReductionW_spec Cs xs
  let s := (Cs + 4) * kLog
  let n := n₀ + (s + 4)
  let F := liftCNF n hn_le F₀
  let P := (xs.length + 2) * (s + 1)
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨hx_len, hmeta_len, hsat_both⟩ :=
    h_amp Cs xs n₀ F₀ kLog hn₀le hF₀len hbc hkLogW hkLog1 hn_le
  have hbud_len : (budW xs).length = C_tot * P ^ D_T := by
    have hhs_eq : hsW xs = unary s := by
      dsimp only [hsW]; rw [hkLogW, unaryMulW_eq]
    dsimp only [budW, bX, bS]
    rw [List.length_replicate, List.length_replicate, List.length_replicate, hhs_eq,
      unary_tail_length, List.length_cons, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_pow]
  by_cases hsat : satWordBin xs = true
  · rw [hsat]
    obtain ⟨β, hβ⟩ := hsat_iff.mp hsat
    obtain ⟨pf, hpf_len, hpf_acc⟩ := hsat_branch (hsat_both ⟨β, hβ⟩)
    obtain ⟨pf_out, hpf_out_acc, hpf_out_ev⟩ := hauto (algAutomateReductionW Cs xs) pf hpf_acc
    have hP_amp : 1 ≤ P ^ D_amp := Nat.pow_pos hP1
    have hP_T : P ^ (k * D_amp) ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hsum_le : (algAutomateReductionW Cs xs).length + pf.length + 1 ≤
        (2 * C_amp + 1) * P ^ D_amp := by
      rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add hx_len hpf_len) hP_amp
    have hbud_le : c * ((algAutomateReductionW Cs xs).length + pf.length + 1) ^ k ≤
        (budW xs).length + 1 := by
      have hp := Nat.pow_le_pow_left hsum_le k
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left c hp
      have hc1 : c * ((2 * C_amp + 1) ^ k * P ^ (D_amp * k)) ≤ C_tot * P ^ D_T := by
        rw [Nat.mul_comm D_amp k, ← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.le_succ _) hP_T
      rw [hbud_len]; omega
    have hev : evalTransducer prog (algAutomateReductionW Cs xs) ((budW xs).length + 1) =
        some pf_out := by
      rw [evalTransducer_spec] at hpf_out_ev ⊢
      obtain ⟨t, ht, fin, hex, ho⟩ := hpf_out_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    have hrun : pfRun xs = pf_out := by dsimp only [pfRun]; rw [hev]; rfl
    dsimp only [D_alg]
    rw [hrun, hred_eq]
    exact (hchk_iff (treeRefCNF F s).toFormula pf_out).mp (hred_eq ▸ hpf_out_acc)
  · have hnsat : satWordBin xs = false := Bool.eq_false_iff.mpr hsat
    rw [hnsat]
    by_contra hD_true
    have hD_t : D_alg xs = true := Bool.eq_true_of_not_eq_false hD_true
    have hunsat0 : ¬ ∃ α : Fin n₀ → Bool, F₀.eval α = true := by
      intro h; rw [hsat₀.mpr h] at hnsat; cases hnsat
    have hunsat : CNF.Unsatisfiable F := unsat_liftCNF_of_not_sat hn_le hunsat0
    have hchk : chk (encodeFormula (treeRefCNF F s).toFormula) (pfRun xs) = true := by
      simpa [D_alg, hred_eq] using hD_t
    have hacc := (hchk_iff (treeRefCNF F s).toFormula (pfRun xs)).mpr hchk
    have hpf_len : (pfRun xs).length ≤
        (algAutomateReductionW Cs xs).length + ((budW xs).length + 1) + 1 := by
      dsimp only [pfRun]
      cases hev : evalTransducer prog (algAutomateReductionW Cs xs) ((budW xs).length + 1) with
      | none => simp
      | some out => exact evalTransducer_output_length_le hev
    have hP_amp_T : P ^ D_amp ≤ P ^ D_T :=
      Nat.pow_le_pow_right hP1 (Nat.le_mul_of_pos_left D_amp (Nat.succ_pos _))
    have hP_T_pos : 1 ≤ P ^ D_T := Nat.pow_pos hP1
    let Z := (pfRun xs).length + (encodeCNFW (treeRefCNF F s)).length +
      treeRefLiftedVars n F.length (max s 1) + 2
    have hZ_ub : Z ≤ C_Z * P ^ D_T := by
      have hx_T : (algAutomateReductionW Cs xs).length ≤ C_amp * P ^ D_T :=
        le_trans hx_len (Nat.mul_le_mul_left _ hP_amp_T)
      have hm_T : (encodeCNFW (treeRefCNF F s)).length +
          treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_amp * P ^ D_T :=
        le_trans hmeta_len (Nat.mul_le_mul_left _ hP_amp_T)
      rw [hbud_len] at hpf_len
      have hd : C_Z * P ^ D_T =
          C_amp * P ^ D_T + C_amp * P ^ D_T + C_tot * P ^ D_T + 2 * P ^ D_T := by
        dsimp only [C_Z]; ring
      rw [hd]; dsimp only [Z]; omega
    have hrhs_ub : 4096 * Z ^ 5 ≤ K_rhs * P ^ D_poly := by
      have hp := Nat.pow_le_pow_left hZ_ub 5
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D_T 5] at hp
      exact (Nat.mul_le_mul_left 4096 hp).trans_eq (by dsimp only [K_rhs, D_poly]; ring)
    have hX_pow : (xs.length + 2) ^ D_poly ≤ 2 ^ (D_poly * kLog) := by
      have h := Nat.pow_le_pow_left (le_of_lt hkLog_pow) D_poly
      rw [← Nat.pow_mul, Nat.mul_comm] at h; exact h
    have hS_pow : (s + 1) ^ D_poly ≤
        (12 * D_poly + 19) ^ D_poly * m₀ ^ D_poly * 2 ^ (D_poly * kLog) := by
      have hs1_le : s + 1 ≤ ((12 * D_poly + 19) * m₀) * kLog := by
        have h6 : 6 * (2 * D_poly + m₀ + 1) = 12 * D_poly + 6 * m₀ + 6 := by omega
        have hseq : s + 1 = (12 * D_poly + 6 * m₀ + 6) * kLog + 1 := by
          dsimp only [s]; rw [hCs_add]; dsimp only [M_mult]; rw [h6]
        have h12 : 12 * D_poly ≤ 12 * D_poly * m₀ := Nat.le_mul_of_pos_right _ hm₀1
        have h19 : 12 * D_poly * m₀ + 19 * m₀ = (12 * D_poly + 19) * m₀ := by rw [Nat.add_mul]
        have hcoeff : 12 * D_poly + 6 * m₀ + 7 ≤ (12 * D_poly + 19) * m₀ := by omega
        have hadd : (12 * D_poly + 6 * m₀ + 6) * kLog + 1 ≤
            (12 * D_poly + 6 * m₀ + 7) * kLog :=
          le_trans (Nat.add_le_add_left hkLog1 _) (Nat.add_one_mul _ kLog).symm.le
        exact hseq ▸ le_trans hadd (Nat.mul_le_mul_right kLog hcoeff)
      have hk_2 : kLog ≤ 2 ^ kLog := le_trans (Nat.le_succ _) (alg_nat_add_one_le_two_pow kLog)
      have hs_p := Nat.pow_le_pow_left (le_trans hs1_le (Nat.mul_le_mul_left _ hk_2)) D_poly
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kLog D_poly] at hs_p
      exact hs_p
    have hP_pow : P ^ D_poly ≤
        (12 * D_poly + 19) ^ D_poly * m₀ ^ D_poly * 2 ^ (2 * D_poly * kLog) := by
      dsimp only [P]; rw [Nat.mul_pow]
      have h := Nat.mul_le_mul hX_pow hS_pow
      rw [Nat.mul_left_comm (2 ^ (D_poly * kLog)), ← Nat.pow_add, ← Nat.two_mul,
        ← Nat.mul_assoc 2 D_poly kLog] at h
      exact h
    have hub_lt : 4096 * Z ^ 5 < 2 ^ (m₀ + 2 * D_poly * kLog) := by
      have h1 : 4096 * Z ^ 5 ≤ (B_c * m₀ ^ D_poly) * 2 ^ (2 * D_poly * kLog) := by
        have ha := le_trans hrhs_ub (Nat.mul_le_mul (show K_rhs ≤ K_rhs + 1 by omega) hP_pow)
        exact ha.trans_eq (by dsimp only [B_c]; ring)
      have h2 := Nat.mul_lt_mul_of_pos_right (k := 2 ^ (2 * D_poly * kLog)) hm₀_pow
        (Nat.pow_pos (by decide))
      rw [← Nat.pow_add] at h2
      exact lt_of_le_of_lt h1 h2
    have hexp_le : m₀ + 2 * D_poly * kLog ≤ (s / 2 - 3) / 3 := by
      have hs_eq : s = 6 * (M_mult * kLog) := by
        dsimp only [s]; rw [hCs_add, Nat.mul_assoc]
      have hmk : m₀ + 2 * D_poly * kLog + 1 ≤ M_mult * kLog := by
        have hm_k : m₀ ≤ m₀ * kLog := Nat.le_mul_of_pos_right m₀ hkLog1
        have heq : M_mult * kLog = 2 * D_poly * kLog + m₀ * kLog + kLog := by
          dsimp only [M_mult]; ring
        omega
      rw [hs_eq]; omega
    have hpow_le : 2 ^ (m₀ + 2 * D_poly * kLog) ≤ 2 ^ ((s / 2 - 3) / 3) :=
      Nat.pow_le_pow_right (by decide) hexp_le
    have hlb := hunsat_lb F hunsat hs4 hacc
    change 2 ^ ((s / 2 - 3) / 3) ≤ 4096 * Z ^ 5 at hlb
    omega

/-- **de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov (*STOC 2021*) `NP`-Hardness of Automating
Nullstellensatz (`satWordBin` Version):** if `nsF2Verifier` is `Automatable`, then `satWordBin` is
decidable in deterministic polynomial time (`SATCertificate.InP satWordBin`). -/
theorem automating_ns_implies_satWordBin_inP (hAuto : Automatable nsF2Verifier) :
    SATCertificate.InP satWordBin :=
  automating_treeRef_verifier_implies_satWordBin_inP
    nsF2Verifier checkNSProofWord core_checkNSProofWord
    (fun φ pf => nsF2Verifier_accepts_formula_iff φ pf)
    (fun h => h.1)
    (fun {_} F hunsat {s} hs4 {pf} hacc => by
      have hlb := treeRef_unsat_nsF2_exp_lb F hunsat (by omega) hacc
      exact le_trans hlb
        ((Nat.mul_le_mul_left (64 * 2 ^ 6)
          (Nat.pow_le_pow_right (show 1 ≤ pf.length + (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars _ F.length (max s 1) + 2 by omega) (by decide : 4 ≤ 5))).trans_eq
          rfl))
    hAuto

/-- **de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2)
`NP`-Hardness of Automating Nullstellensatz (`automating_ns_is_np_hard`):** if `nsF2Verifier` is
`Automatable`, then `P = NP` (`SATCertificate.InP SATCertificate.satWord`). -/
theorem automating_ns_is_np_hard (hAuto : Automatable nsF2Verifier) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp (automating_ns_implies_satWordBin_inP hAuto)

/-- **de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov (*STOC 2021*) `NP`-Hardness of Automating
Polynomial Calculus with Resolution (`satWordBin` Version):** if `pcrF2Verifier` is `Automatable`,
then `satWordBin` is decidable in deterministic polynomial time (`SATCertificate.InP satWordBin`). -/
theorem automating_pcr_implies_satWordBin_inP (hAuto : Automatable pcrF2Verifier) :
    SATCertificate.InP satWordBin :=
  automating_treeRef_verifier_implies_satWordBin_inP
    pcrF2Verifier checkPCRProofWord core_checkPCRProofWord
    (fun φ pf => pcrF2Verifier_accepts_formula_iff φ pf)
    (fun h => h.2)
    (fun {_} F hunsat {s} hs4 {pf} hacc => by
      have hlb := treeRef_unsat_pcrF2_exp_lb F hunsat hs4 hacc
      have hexp : 2 ^ ((s / 2 - 3) / 3) ≤ 2 ^ ((s / 2 - 1) / 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans hexp (le_trans hlb (Nat.mul_le_mul_right _ (by decide : 64 ≤ 4096))))
    hAuto

/-- **de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2)
`NP`-Hardness of Automating Polynomial Calculus with Resolution (`automating_pcr_is_np_hard`):** if
`pcrF2Verifier` is `Automatable`, then `P = NP` (`SATCertificate.InP SATCertificate.satWord`). -/
theorem automating_pcr_is_np_hard (hAuto : Automatable pcrF2Verifier) :
    SATCertificate.InP SATCertificate.satWord :=
  inP_satWordBin_iff_inP_satWord.mp (automating_pcr_implies_satWordBin_inP hAuto)

end AlgebraicAutomatabilityNPHardness

/-! ## Section 4: Arbitrary-Field Gap Separation and Unified Proof-Automatability Atlas -/

section FieldGapAndUnifiedAtlas

/-- **Arbitrary-Field Algebraic Degree and Monomial-Size Dichotomy (`algebraic_automatability_field_gap`):**
over *every* field `K`:
1. `treeRefCNF F s` is unconditionally unsatisfiable whenever `max s 1 < 2 ^ n`.
2. **Satisfiable case (`F.eval α = true`):** `baseTreeRefCNF F s` admits an `O(1)`-block-degree
   (`≤ 5`) polynomial-size `NS` refutation over `K`, lifting to explicit polynomial-size `NS_K` and
   `PCR_K` refutations of `treeRefCNF F s`.
3. **Unsatisfiable case (`F.Unsatisfiable`, `4 ≤ s`):** *every* `NS_K` refutation of `treeRefCNF F s`
   requires degree `≥ s / 2` and monomial size `≥ 2 ^ ((s / 2 - 3) / 3)`, and *every* `PCR_K`
   refutation requires block-degree and total degree `≥ s / 2 - 1` and monomial size
   `≥ 2 ^ ((s / 2 - 1) / 3)`. -/
theorem algebraic_automatability_field_gap (K : Type) [Field K] :
    (∀ {n : Nat} (F : CNF n) (s : Nat), max s 1 < 2 ^ n → CNF.Unsatisfiable (treeRefCNF F s)) ∧
    (∃ C_pcr K_pcr : Nat, ∀ {n : Nat} (F : CNF n) (s : Nat) {α : Fin n → Bool},
      F.eval α = true →
      (∃ π₀ : AlgNSRefutation K ((baseTreeRefCNF F s).map (clausePoly K)),
        π₀.bdeg (treeRefBlockOf n F.length (max s 1)) ≤ 5 ∧
        π₀.size ≤ 256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)) ∧
      (∃ π_ns : AlgNSRefutation K ((treeRefCNF F s).map (clausePoly K)),
        π_ns.size ≤ 16 * 3 * 4 ^ 3 * 3 ^ 6 *
          (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1))) ∧
      (∃ π_pcr : PCRProof K (treeRefCNF F s),
        π_pcr.size ≤ C_pcr *
          ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
            BussFregePHP.cnfSize (treeRefCNF F s) +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ K_pcr)) ∧
    (∀ {n : Nat} (F : CNF n), F.Unsatisfiable → ∀ {s : Nat}, 4 ≤ s →
      (∀ π_ns : AlgNSRefutation K ((treeRefCNF F s).map (clausePoly K)),
        s / 2 ≤ π_ns.deg ∧ 2 ^ ((s / 2 - 3) / 3) ≤ π_ns.size) ∧
      (∀ π_pcr : PCRProof K (treeRefCNF F s),
        s / 2 - 1 ≤ π_pcr.bdeg (liftedBlockOf (treeRefBlockOf n F.length (max s 1))) ∧
        s / 2 - 1 ≤ π_pcr.deg ∧
        2 ^ ((s / 2 - 1) / 3) ≤ π_pcr.size)) := by
  refine ⟨fun F s hlt => treeRefCNF_unsat F s hlt, ?_, ?_⟩
  · obtain ⟨C_pcr, K_pcr, hpcr⟩ := treeRef_sat_pcr_poly_bound K
    refine ⟨C_pcr, K_pcr, fun {n} F s {α} hsat => ?_⟩
    obtain ⟨π₀, hsz₀, hD_ax, hD_bool⟩ := baseTreeRef_sat_ns_ub K F s hsat
    have hbdeg₀ : π₀.bdeg (treeRefBlockOf n F.length (max s 1)) ≤ 5 := by
      let blk := treeRefBlockOf n F.length (max s 1)
      let baseL := baseTreeRefCNF F s
      let axL := baseL.map (clausePoly K)
      dsimp only [AlgNSRefutation.bdeg]
      apply max_le
      · refine Finset.sup_le fun k _ => ?_
        split_ifs
        · exact Nat.zero_le 5
        · have hk_lt : k.val < baseL.length := by simpa [axL] using k.isLt
          have h1 := hD_ax ⟨k.val, hk_lt⟩
          have hcl_eq : axL[k.val]'k.isLt = clausePoly K (baseL[k.val]'hk_lt) := by
            simp [axL]
          have h2 : polyBdeg blk (clausePoly K (baseL[k.val]'hk_lt)) ≤ 3 :=
            le_trans (polyBdeg_clausePoly_le_blockWidth blk _)
              (baseTreeRefCNF_blockWidth_le_three F s _ (List.getElem_mem hk_lt))
          change polyBdeg blk (π₀.axPolys[k.val]'(by rw [π₀.axLen]; exact k.isLt)) +
            polyBdeg blk (axL[k.val]'k.isLt) ≤ 5
          rw [hcl_eq]
          exact Nat.add_le_add h1 h2
      · refine Finset.sup_le fun v _ => ?_
        split_ifs
        · exact Nat.zero_le 5
        · have hv := hD_bool v
          omega
    exact ⟨⟨π₀, hbdeg₀, hsz₀⟩, treeRef_sat_ns_poly_bound K F s hsat, hpcr F s hsat⟩
  · intro n F hunsat s hs4
    refine ⟨fun π_ns => ⟨(treeRef_unsat_ns_degree_lb K F hunsat (by omega) π_ns).2,
        treeRef_unsat_ns_exp_size_lb K F hunsat (by omega) π_ns⟩,
      fun π_pcr => ?_⟩
    obtain ⟨hb, hd⟩ := treeRef_unsat_pcr_bdeg_lb K F hunsat hs4 π_pcr
    exact ⟨hb, hd, treeRef_unsat_pcr_exp_size_lb K F hunsat hs4 π_pcr⟩

/-- **Unified Proof-Automatability Atlas (`proof_automatability_unified_atlas`):** synthesizes the
mechanized proof-automatability hardness and barrier landscape across propositional, algebraic, and
circuit-based proof systems over clocked `BinaryMachine` (`SATCertificate.satWord`):
1. **Resolution (`DAGRes`):** `Automatable dagResVerifier → InP satWord` (Atserias–Müller 2020).
2. **Nullstellensatz (`NS` over `𝔽₂`):** `Automatable nsF2Verifier → InP satWord`
   (de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov *STOC 2021*).
3. **Polynomial Calculus with Resolution (`PCR` over `𝔽₂`):**
   `Automatable pcrF2Verifier → InP satWord`
   (de Rezende–Göös–Nordström–Pitassi–Robere–Sokolov *STOC 2021*).
4. **Arbitrary-Field Algebraic Dichotomy (`NS_K` & `PCR_K`):** over every field `[Field K]`,
   `treeRefCNF F s` separates `SAT` (polynomial monomial size) from `UNSAT` (`2 ^ Ω(s)` monomial
   size).
5. **Extended Frege (`EF`) Cryptographic Non-Automatability:** any verifier simulating `EF` is
   neither weakly automatable nor automatable under cryptographic commitments
   (Krajíček–Pudlák 1998). -/
theorem proof_automatability_unified_atlas :
    (Automatable dagResVerifier → SATCertificate.InP SATCertificate.satWord) ∧
    (Automatable nsF2Verifier → SATCertificate.InP SATCertificate.satWord) ∧
    (Automatable pcrF2Verifier → SATCertificate.InP SATCertificate.satWord) ∧
    (∀ (K : Type) [Field K] {n : Nat} (F : CNF n) {s : Nat},
      4 ≤ s → max s 1 < 2 ^ n →
      CNF.Unsatisfiable (treeRefCNF F s) ∧
      ((∃ α : Fin n → Bool, F.eval α = true) →
        ∃ π : AlgNSRefutation K ((treeRefCNF F s).map (clausePoly K)),
          π.size ≤ 16 * 3 * 4 ^ 3 * 3 ^ 6 *
            (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1))) ∧
      (F.Unsatisfiable →
        (∀ π : AlgNSRefutation K ((treeRefCNF F s).map (clausePoly K)),
          2 ^ ((s / 2 - 3) / 3) ≤ π.size) ∧
        (∀ π : PCRProof K (treeRefCNF F s),
          2 ^ ((s / 2 - 1) / 3) ≤ π.size))) ∧
    (∀ {V : CookReckhowVerifier}, SimulatesEF V →
      ∀ C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair, ∀ {cRef kRef : Nat},
        (∀ n : Nat,
          ∃ π : PNP.ExtendedFregeTFNPWitnessing.EFProof (C.toDisjointPair.splitCNF n).toCNF,
            π.size + (C.toDisjointPair.splitCNF n).toCNF.length ≤ cRef * (n + 1) ^ kRef) →
        ¬WeaklyAutomatable V ∧ ¬Automatable V) :=
  ⟨automating_resolution_is_np_hard,
   automating_ns_is_np_hard,
   automating_pcr_is_np_hard,
   fun K _ {_} F {_} hs4 hlt =>
     ⟨treeRefCNF_unsat F _ hlt,
      fun ⟨_, hα⟩ => treeRef_sat_ns_poly_bound K F _ hα,
      fun hunsat =>
        ⟨fun π => treeRef_unsat_ns_exp_size_lb K F hunsat (by omega) π,
         fun π => treeRef_unsat_pcr_exp_size_lb K F hunsat hs4 π⟩⟩,
   fun hSim C _ _ hRef => ef_not_weaklyAutomatable_of_crypto_commitment C hRef hSim⟩

end FieldGapAndUnifiedAtlas

end PNP.AlgebraicAutomatabilityHardness
