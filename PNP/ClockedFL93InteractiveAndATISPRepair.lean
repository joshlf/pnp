/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedGZ97AndFL93InteractiveRepair
import PNP.CKSAlternatingTMCore
import PNP.CKSAlternatingTimeVsSpaceCore
import PNP.SHL65OfflineSpaceTMCore
import PNP.UniformCircuitComplexityRuzzo81Atlas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Clocked Merlin-Arthur in `ZPP^{NP}` and Clocked Fortnow-Lund (1993) Interactive-Alternation Repair

This module completes the clocked Goldreich-Zuckerman (1997) `MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`
reduction and builds strictly `Type 0` clocked replacements for the unclocked interactive-proof,
alternating time-space, and `NC` complexity classes of Fortnow and Lund (1993), grounded in
physical `PNP.CKSAlternatingTMCore.TapeATM`, `PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM`, and
`PNP.Ruzzo81UniformCircuitCore` / `PNP.UniformCircuitComplexityRuzzo81Atlas` uniform circuit models.

Primary archival references:
- Oded Goldreich and David Zuckerman, *"Another Proof That `BPP ⊆ PH` (and More)"*, LNCS 6650,
  pp. 40-53, Springer (2011; ECCC TR97-045, 1997), `doi:10.1007/978-3-642-22670-0_6`.
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993), `doi:10.1016/0304-3975(93)90210-k`.
- Walter L. Ruzzo, *"On uniform circuit complexity"*, *J. Comput. System Sci.* **22**(3):365-383
  (1981), `doi:10.1016/0022-0000(81)90038-6`.

## Module Structure

1. **Clocked `MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` (`Section 1`):**
   - Re-anchors `clocked_gz97_ma_subset_zppnp_rate` (`225 / 256`), `clocked_gz97_ma_subset_zppnp`,
     `clocked_gz97_ma_subset_sigma2_inter_pi2`, and `clocked_gz97_anti_collapse`.
2. **Clocked Alternating Time-Space (`InClockedATISP`) & Uniform `NC` (`InClockedNC`, `Section 2A`):**
   - Defines `ClockedTapeATM` (`Type 0`, finite `TapeATM (Fin (q + 1)) (Fin (γ + 1))`),
     `InClockedATISP`, `inClockedATISP_iff_fintype_tapeATM`, `InClockedNC`, and
     `InClockedRuzzoNCk`, with countable anti-collapse (`clocked_fl93_atisp_anti_collapse`,
     `clocked_fl93_nc_anti_collapse`, `clocked_fl93_ruzzo_nc_anti_collapse`).
3. **Track-Encoded Register Compiler to `SHL65.OfflineSpaceTM` (`Section 2B`):**
   - Defines `SRInstr`, canonical `natBitAt` / `encodeRegs`, `srToOfflineTM`, and structured
     `WProg` bytecode (`WProg.toClockedOfflineTM_spec`) with exact physical step and
     `UsesAtMostSpace` work-tape space guarantees, powering `PNP.ClockedFL93PublicCoinIPTheorem`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93InteractiveAndATISPRepair

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_fst core_snd core_fst_of core_snd_of core_pair core_comp core_const
    core_eq core_isNil_of core_iteBool)
open PNP.ImpagliazzoFiveWorldsCore
  (takeUnary takeUnary_eq core_takeUnary dropUnary dropUnary_eq core_dropUnary
    unaryLe unaryLe_eq core_unaryLe)
open PNP.BogdanovTrevisanAMDerandCore
  (btUnaryMul btUnaryMul_len core_btUnaryMul core_andBit core_notBit core_polyUnary)
open PNP.ClockedAlternationCore
  (bmEvaluate bmTuple2 bmTuple3 InBM_NP InBM_Sigma2 InBM_Pi2)
open PNP.GZ97ErrorReductionAndUniversalHashCore
  (xorFin acceptCount errorCount acceptProb errorProb acceptProb_add_errorProb_true
    errorCount_false_eq_acceptCount card_filter_add_card_filter_not)
open PNP.GZ97BPPInSigma2AndMAInZPPNPCore (card_all_pass_eq_pow)
open PNP.ClockedAK06GapPAndSPPLownessRepair (core_headD_false)
open PNP.ClockedGZ97AndFL93InteractiveRepair
  (bmEvaluate_bool_iff_core finToWord finToWord_length padToLen padToLen_length
    padToLen_of_length_eq padToLen_padToLen wordToFin wordToFin_finToWord finToWord_wordToFin
    padToLenW padToLenW_eq core_padToLenW finToWord_finCongr splitFinAdd sliceWordsEquiv
    anyShiftWord anyShiftWord_finToWord core_anyShiftWord_gen xorFin_wordToFin_nil
    kShiftGoodTuples k_shift_good_tuple_fraction_ge no_k_shift_cover_of_mul_lt
    ClockedTwoArgReferee InBM_BPP InBM_MA InBM_MA_Perfect ClockedLasVegasOracleProg
    decodeLasVegasOut InBM_ZPPNP_Rate InBM_ZPPNP inBM_ZPPNP_Rate_mono
    amplifyReferee amplifyReferee_spec clocked_gz97_ma_perfect_completeness
    clocked_gz97_zppnp_subset_sigma2_inter_pi2 clocked_gz97_bpp_subset_sigma2_inter_pi2
    clocked_bm_sigma2_pi2_anti_collapse)

/-! ## Section 1: Re-Anchored Clocked `MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` -/

section ClockedMAInZPPNP
private theorem list_take_succ :
    ∀ (w : Word) (i : ℕ) (hi : i < w.length), w.take (i + 1) = w.take i ++ [w[i]'hi]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | b :: bs, i + 1, hi => by
    rw [List.take_succ_cons, list_take_succ bs i (by simpa using hi)]
    rfl

private def maPrefixStepProg : PNP.Hema87.OracleProg :=
  let cand0 : PNP.Hema87.OracleProg := .append (.snd .id) (.const [false])
  let cand1 : PNP.Hema87.OracleProg := .append (.snd .id) (.const [true])
  .ite (.query (.pair (.const [false]) (.pair (.fst .id) cand0))) cand0
    (.ite (.query (.pair (.const [false]) (.pair (.fst .id) cand1))) cand1 (.snd .id))

private theorem maPrefixStepProg_spec (O : Word → Bool) (z acc : Word) :
    let r := PNP.Hema87.runProg O maPrefixStepProg (pairWord z acc)
    r.val = (if O (pairWord [false] (pairWord z (acc ++ [false]))) then acc ++ [false]
      else if O (pairWord [false] (pairWord z (acc ++ [true]))) then acc ++ [true]
      else acc) ∧
    r.val.length ≤ acc.length + 1 ∧
    r.steps ≤ 95 * (z.length + acc.length + 1) := by
  have hpEq : ∀ u v, PNP.OracleComplexityClasses.pairWord u v = pairWord u v := fun _ _ => rfl
  have hunp : PNP.OracleComplexityClasses.unpairWord (pairWord z acc) = some (z, acc) :=
    PNP.OracleComplexityClasses.unpairWord_pairWord z acc
  dsimp only [maPrefixStepProg, PNP.Hema87.runProg]
  simp only [hunp, hpEq, PNP.Hema87.wordToBool, pairWord_length, List.length_append,
    List.length_cons, List.length_nil]
  cases O (pairWord [false] (pairWord z (acc ++ [false]))) <;>
    cases O (pairWord [false] (pairWord z (acc ++ [true]))) <;>
    (simp; omega)

private theorem maPrefixRepeat_bound (O : Word → Bool) (z : Word) :
    ∀ (t : ℕ) (cur : PNP.Hema87.ProgResult),
      (PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z t cur).val.length ≤
        cur.val.length + t ∧
      (PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z t cur).steps ≤
        cur.steps + t * (100 * (z.length + cur.val.length + t + 1))
  | 0, _ => ⟨by simp [PNP.Hema87.runRepeat], by simp [PNP.Hema87.runRepeat]⟩
  | t + 1, cur => by
    obtain ⟨_, hlen1, hst1⟩ := maPrefixStepProg_spec O z cur.val
    have hpEq : PNP.OracleComplexityClasses.pairWord z cur.val = pairWord z cur.val := rfl
    let r := PNP.Hema87.runProg O maPrefixStepProg (PNP.OracleComplexityClasses.pairWord z cur.val)
    have hlen1' : r.val.length ≤ cur.val.length + 1 := by simpa [r, hpEq] using hlen1
    have hst1' : r.steps ≤ 95 * (z.length + cur.val.length + 1) := by simpa [r, hpEq] using hst1
    let nxt : PNP.Hema87.ProgResult :=
      { val := r.val, steps := cur.steps + r.steps + 2 * z.length + 1,
        queries := cur.queries ++ r.queries }
    obtain ⟨hlenT, hstT⟩ := maPrefixRepeat_bound O z t nxt
    have hrep : PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z (t + 1) cur =
        PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z t nxt := rfl
    rw [hrep]
    have hnxt_len : nxt.val.length ≤ cur.val.length + 1 := hlen1'
    have hnxt_st : nxt.steps = cur.steps + r.steps + 2 * z.length + 1 := rfl
    refine ⟨by omega, ?_⟩
    have hmul : t * (100 * (z.length + nxt.val.length + t + 1)) ≤
        t * (100 * (z.length + cur.val.length + (t + 1) + 1)) :=
      Nat.mul_le_mul_left t (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem maPrefixRepeat_correct (O : Word → Bool) (z : Word) (pLen : ℕ)
    (Pass : Word → Bool)
    (hExt : ∀ cand : Word, O (pairWord [false] (pairWord z cand)) = true ↔
      (cand.length ≤ pLen ∧ ∃ π : Word, π.length = pLen ∧ π.take cand.length = cand ∧
        Pass π = true)) :
    ∀ (t j : ℕ) (cur : PNP.Hema87.ProgResult),
      cur.val.length = min j pLen →
      (∃ π : Word, π.length = pLen ∧ π.take cur.val.length = cur.val ∧ Pass π = true) →
      let out := (PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z t cur).val
      out.length = min (j + t) pLen ∧
      ∃ π : Word, π.length = pLen ∧ π.take out.length = out ∧ Pass π = true
  | 0, j, cur, hlen, hex => by simpa [PNP.Hema87.runRepeat] using ⟨hlen, hex⟩
  | t + 1, j, cur, hlen, ⟨π, hπ_len, htake, hpass⟩ => by
    obtain ⟨hval1, _, _⟩ := maPrefixStepProg_spec O z cur.val
    let r := PNP.Hema87.runProg O maPrefixStepProg (pairWord z cur.val)
    let nxt : PNP.Hema87.ProgResult :=
      { val := r.val, steps := cur.steps + r.steps + 2 * z.length + 1,
        queries := cur.queries ++ r.queries }
    have hnxt : nxt.val.length = min (j + 1) pLen ∧
        ∃ π' : Word, π'.length = pLen ∧ π'.take nxt.val.length = nxt.val ∧ Pass π' = true := by
      dsimp only [nxt]; rw [hval1]
      by_cases hj : j < pLen
      · have hclen : cur.val.length = j := by rw [hlen]; omega
        by_cases h0 : O (pairWord [false] (pairWord z (cur.val ++ [false]))) = true
        · simp only [h0, ↓reduceIte]
          obtain ⟨_, π', hπ'1, hπ'2, hπ'3⟩ := (hExt _).mp h0
          exact ⟨by simp [hclen]; omega, π', hπ'1, hπ'2, hπ'3⟩
        · have h0F : O (pairWord [false] (pairWord z (cur.val ++ [false]))) = false :=
            Bool.eq_false_iff.mpr h0
          let b₀ := π[j]'(by omega)
          have htakej : π.take j = cur.val := by rwa [hclen] at htake
          have hb₀_ext : O (pairWord [false] (pairWord z (cur.val ++ [b₀]))) = true := by
            refine (hExt _).mpr ⟨by simp [hclen]; omega, π, hπ_len, ?_, hpass⟩
            rw [List.length_append, List.length_singleton, hclen,
              list_take_succ π j (by omega), htakej]
          have hb₀T : b₀ = true := by
            cases hb : b₀
            · rw [hb, h0F] at hb₀_ext; cases hb₀_ext
            · rfl
          rw [hb₀T] at hb₀_ext
          simp only [h0F, Bool.false_eq_true, ↓reduceIte, hb₀_ext]
          obtain ⟨_, π', hπ'1, hπ'2, hπ'3⟩ := (hExt _).mp hb₀_ext
          exact ⟨by simp [hclen]; omega, π', hπ'1, hπ'2, hπ'3⟩
      · have hclen : cur.val.length = pLen := by rw [hlen]; omega
        have hF : ∀ b : Bool, O (pairWord [false] (pairWord z (cur.val ++ [b]))) = false := by
          intro b; apply Bool.eq_false_iff.mpr; intro hT
          have hle := ((hExt _).mp hT).1; simp [hclen] at hle
        simp only [hF false, hF true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, π, hπ_len, htake, hpass⟩
    have hrec := maPrefixRepeat_correct O z pLen Pass hExt t (j + 1) nxt hnxt.1 hnxt.2
    dsimp only at hrec ⊢
    rw [show j + 1 + t = j + (t + 1) by omega] at hrec
    exact hrec

private def maZppProg : PNP.Hema87.OracleProg :=
  .ite (.notB (.query (.pair (.const []) .id))) (.const [true, false])
    (.comp
      (.ite (.notB (.query (.pair (.const [true]) .id))) (.const [true, true]) (.const []))
      (.pair .id (.iter (.snd .id) (.const []) maPrefixStepProg)))

private theorem maZppProg_spec (O : Word → Bool) (x s : Word) :
    let z := pairWord x s
    let πStar := (PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z s.length
      ⟨[], (1 + z.length + 1) + 1 + 1, []⟩).val
    (PNP.Hema87.runProg O maZppProg z).steps ≤ 250 * (z.length + 1) ^ 2 ∧
    decodeLasVegasOut (PNP.Hema87.runProg O maZppProg z).val =
      (if O (pairWord [] z) == false then some false
        else if O (pairWord [true] (pairWord z πStar)) == false then some true
        else none) := by
  intro z πStar
  have hpEq : ∀ u v, PNP.OracleComplexityClasses.pairWord u v = pairWord u v := fun _ _ => rfl
  have hunp : PNP.OracleComplexityClasses.unpairWord z = some (x, s) :=
    PNP.OracleComplexityClasses.unpairWord_pairWord x s
  have hslen : s.length ≤ z.length := by simp [z, pairWord_length]; omega
  let repRes := PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z s.length
    ⟨[], (1 + z.length + 1) + 1 + 1, []⟩
  have hrep_val : repRes.val = πStar := rfl
  obtain ⟨hπ_len, hπ_steps⟩ : repRes.val.length ≤ s.length ∧
      repRes.steps ≤ ((1 + z.length + 1) + 1 + 1) +
        s.length * (100 * (z.length + 0 + s.length + 1)) := by
    simpa [repRes] using maPrefixRepeat_bound O z s.length ⟨[], (1 + z.length + 1) + 1 + 1, []⟩
  have hrep_eq : PNP.Hema87.runRepeat (PNP.Hema87.runProg O maPrefixStepProg) z s.length
      { val := [], steps := 1 + z.length + 1 + (0 + 1) + 1, queries := [] } = repRes := rfl
  unfold maZppProg decodeLasVegasOut
  simp only [PNP.Hema87.runProg, hpEq, hunp, PNP.Hema87.wordToBool,
    List.length_nil, List.nil_append]
  rw [hrep_eq]
  rw [hrep_val] at hπ_len ⊢
  have hmul_s : s.length * (100 * (z.length + 0 + s.length + 1)) ≤
      z.length * (200 * (z.length + 1)) :=
    Nat.mul_le_mul hslen (by omega)
  cases h0 : O (pairWord [] z)
  · simp only [Bool.not_false, ↓reduceIte, beq_self_eq_true, pairWord_length,
      List.length_cons, List.length_nil]
    refine ⟨?_, rfl⟩
    nlinarith
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h1 : O (pairWord [true] (pairWord z πStar))
    · simp only [Bool.not_false, ↓reduceIte, beq_self_eq_true, pairWord_length,
        List.length_cons, List.length_nil]
      refine ⟨?_, rfl⟩
      nlinarith
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pairWord_length,
        List.length_cons, List.length_nil]
      refine ⟨?_, rfl⟩
      nlinarith

private theorem anyShiftWord_pad_eq (k m' : ℕ) (pred : Word → Bool) (s₁ s₂ r₁ r₂ : Word)
    (hs : padToLen (k * m') s₁ = padToLen (k * m') s₂)
    (hr : padToLen m' r₁ = padToLen m' r₂) :
    anyShiftWord k m' pred s₁ r₁ = anyShiftWord k m' pred s₂ r₂ := by
  unfold anyShiftWord; dsimp only; rw [hs, hr]

/-- **Re-Anchored Clocked `MA ⊆ ZPP^{NP}` at `225 / 256` Certification Rate
(`clocked_gz97_ma_subset_zppnp_rate`):**
Every genuinely clocked `L ∈ InBM_MA` has an adaptive polynomial-time
`ClockedLasVegasOracleProg` querying a genuinely clocked `A ∈ InBM_NP` with zero error and
certification probability `≥ 225 / 256`. -/
theorem clocked_gz97_ma_subset_zppnp_rate {L : Word → Bool} (hMA : InBM_MA L) :
    InBM_ZPPNP_Rate (225 / 256) L := by
  classical
  obtain ⟨R₁, hR₁⟩ := clocked_gz97_ma_perfect_completeness hMA
  let cp := R₁.c1; let kp := R₁.k1; let cm1 := R₁.c2; let km1 := R₁.k2
  let R₂ := amplifyReferee R₁
  let ck2 : ℕ := 19 * (cm1 + 1)
  let cm2 := R₂.c2; let km2 := R₂.k2
  let ckRep : ℕ := 2 * (cp + 4)
  let krS : ℕ := kp + km1 + km2
  let crS : ℕ := ckRep * cm1 + ck2 * cm2 + cp + 1
  let notR1 (xπ u : Word) : Bool := !R₁.evalWords (fstWord xπ) (sndWord xπ) u
  have hnotR1Core : CorePolyTimeFn (fun z => [notR1 (fstWord z) (sndWord z)]) := by
    refine core_notBit ((core_comp R₁.evalPkt_core
      (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))).of_eq
      fun _ => ?_)
    have hbm3 : ∀ a b c : Word, bmTuple3 a b c = pairWord a (pairWord b c) := fun _ _ _ => rfl
    simp [ClockedTwoArgReferee.evalWords, hbm3]
  let yesR2 (xπ u : Word) : Bool := R₂.evalWords (fstWord xπ) (sndWord xπ) u
  have hyesR2Core : CorePolyTimeFn (fun z => [yesR2 (fstWord z) (sndWord z)]) := by
    refine (core_comp R₂.evalPkt_core
      (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))).of_eq
      fun _ => ?_
    have hbm3 : ∀ a b c : Word, bmTuple3 a b c = pairWord a (pairWord b c) := fun _ _ _ => rfl
    simp [yesR2, ClockedTwoArgReferee.evalWords, hbm3]
  let passFilter (x s πW : Word) : Bool :=
    let pLen := cp * (x.length + 1) ^ kp
    !anyShiftWord (ckRep * (x.length + 1) ^ kp) (cm1 * (x.length + 1) ^ km1)
      (notR1 (pairWord x (padToLen pLen πW))) s []
  have hpassCore : CorePolyTimeFn (fun z =>
      [passFilter (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
    have hx := core_fst
    have hs := core_fst_of core_snd
    have hπ := core_snd_of core_snd
    have hpW := core_polyUnary cp kp hx
    have hctx := core_pair hx (core_padToLenW hpW hπ)
    exact (core_notBit (core_anyShiftWord_gen ckRep kp cm1 km1 hctx hs (core_const [])
      notR1 hnotR1Core)).of_eq fun _ => by simp [passFilter, padToLenW_eq]
  let chkMA (q w : Word) : Bool :=
    let tag := fstWord q
    let pay := sndWord q
    if tag.isEmpty then
      passFilter (fstWord pay) (sndWord pay) w
    else
      let z := fstWord pay
      let aux := sndWord pay
      let x := fstWord z
      let s := sndWord z
      let pLen := cp * (x.length + 1) ^ kp
      if !tag.headD false then
        (unaryLe aux (List.replicate pLen true) && (takeUnary aux (padToLen pLen w) == aux)) &&
          passFilter x s w
      else
        let skip := (ckRep * (x.length + 1) ^ kp) * (cm1 * (x.length + 1) ^ km1)
        let m2 := cm2 * (x.length + 1) ^ km2
        !anyShiftWord (ck2 * (x.length + 1) ^ km1) m2
          (yesR2 (pairWord x (padToLen pLen aux))) (s.drop skip) (padToLen m2 w)
  have hchkCore : CorePolyTimeFn (fun p => [chkMA (fstWord p) (sndWord p)]) := by
    have hq := core_fst; have hw := core_snd
    have htag := core_fst_of hq; have hpay := core_snd_of hq
    have hbr0 : CorePolyTimeFn (fun p =>
        [passFilter (fstWord (sndWord (fstWord p))) (sndWord (sndWord (fstWord p))) (sndWord p)]) :=
      (core_comp hpassCore (core_pair (core_fst_of hpay)
        (core_pair (core_snd_of hpay) hw))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hz := core_fst_of hpay; have haux := core_snd_of hpay
    have hx := core_fst_of hz; have hs := core_snd_of hz
    have hpW := core_polyUnary cp kp hx
    have hpadW_p := core_padToLenW hpW hw
    have hpass1 : CorePolyTimeFn (fun p =>
        [passFilter (fstWord (fstWord (sndWord (fstWord p))))
          (sndWord (fstWord (sndWord (fstWord p)))) (sndWord p)]) :=
      (core_comp hpassCore (core_pair hx (core_pair hs hw))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hprefOk := core_andBit (core_unaryLe haux hpW)
      (core_eq (core_takeUnary haux hpadW_p) haux)
    have hbr1 := core_andBit hprefOk hpass1
    have hskip := core_btUnaryMul (core_polyUnary ckRep kp hx) (core_polyUnary cm1 km1 hx)
    have hm2W := core_polyUnary cm2 km2 hx
    have hany2Base := core_anyShiftWord_gen ck2 km1 cm2 km2
      (core_pair core_fst (core_fst_of core_snd))
      (core_fst_of (core_snd_of core_snd)) (core_snd_of (core_snd_of core_snd))
      yesR2 hyesR2Core
    have hbr2 := core_notBit ((core_comp hany2Base (core_pair hx
      (core_pair (core_padToLenW hpW haux)
        (core_pair (core_dropUnary hskip hs) (core_padToLenW hm2W hw))))).of_eq fun _ => rfl)
    exact (core_iteBool (core_isNil_of htag) hbr0
      (core_iteBool (core_notBit (core_headD_false htag)) hbr1 hbr2)).of_eq fun p => by
      dsimp only [chkMA]
      cases (fstWord (fstWord p)).isEmpty
      · cases (fstWord (fstWord p)).headD false <;>
          simp [padToLenW_eq, dropUnary_eq, btUnaryMul_len, fstWord_pairWord, sndWord_pairWord]
      · rfl
  obtain ⟨pA, ctA, ktA, hpA⟩ := (bmEvaluate_bool_iff_core
    (fun p => chkMA (fstWord p) (sndWord p))).mpr hchkCore
  let cWit : ℕ := cp + cm2
  let kWit : ℕ := max kp km2
  let A : Word → Bool := fun q =>
    decide (∃ w : Word, w.length ≤ cWit * (q.length + 1) ^ kWit ∧
      bmEvaluate pA (bmTuple2 q w) (ctA * ((bmTuple2 q w).length + 2) ^ ktA) = some true)
  have hA_NP : InBM_NP A := ⟨pA, cWit, kWit, ctA, ktA, fun _ => decide_eq_true_iff⟩
  have hA_iff : ∀ q : Word, A q = true ↔
      ∃ w : Word, w.length ≤ cWit * (q.length + 1) ^ kWit ∧ chkMA q w = true := by
    intro q; simp only [A, decide_eq_true_eq]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    have h1 := hpA (bmTuple2 q w)
    have h2 : bmTuple2 q w = pairWord q w := rfl
    rw [h1, h2, fstWord_pairWord, sndWord_pairWord, Option.some_inj]
  let dStep : ℕ := max krS 1
  let M : ClockedLasVegasOracleProg :=
    { cr := crS
      kr := krS
      prog := maZppProg
      cStep := 250 * (crS + 4) ^ 2
      kStep := 2 * dStep
      step_le := fun O x s hs => by
        have hst := (maZppProg_spec O x s).1
        have hp1 : (x.length + 1) ^ krS ≤ (x.length + 1) ^ dStep :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have hp2 : x.length + 1 ≤ (x.length + 1) ^ dStep := by
          calc x.length + 1 = (x.length + 1) ^ 1 := (pow_one _).symm
            _ ≤ (x.length + 1) ^ dStep := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have h1 : 1 ≤ (x.length + 1) ^ dStep := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hz_le : (pairWord x s).length + 1 ≤ (crS + 4) * (x.length + 1) ^ dStep := by
          rw [pairWord_length, hs]
          have := Nat.mul_le_mul_left crS hp1
          nlinarith
        calc (PNP.Hema87.runProg O maZppProg (pairWord x s)).steps
            ≤ 250 * ((pairWord x s).length + 1) ^ 2 := hst
          _ ≤ 250 * ((crS + 4) * (x.length + 1) ^ dStep) ^ 2 :=
              Nat.mul_le_mul_left 250 (Nat.pow_le_pow_left hz_le 2)
          _ = (250 * (crS + 4) ^ 2) * (x.length + 1) ^ (2 * dStep) := by
              rw [mul_pow, ← pow_mul, Nat.mul_comm dStep 2]; ring }
  refine ⟨A, hA_NP, M, fun x => ?_⟩
  set n := x.length
  set pLen := cp * (n + 1) ^ kp
  set m1 := cm1 * (n + 1) ^ km1
  set kRep := ckRep * (n + 1) ^ kp
  set m2 := cm2 * (n + 1) ^ km2
  set k2 := ck2 * (n + 1) ^ km1
  set sLen := crS * (n + 1) ^ krS
  have hp_le_s : pLen ≤ sLen := by
    have hp : (n + 1) ^ kp ≤ (n + 1) ^ krS :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [krS]; omega)
    calc pLen = cp * (n + 1) ^ kp := rfl
      _ ≤ crS * (n + 1) ^ kp := Nat.mul_le_mul_right _ (by dsimp [crS]; omega)
      _ ≤ crS * (n + 1) ^ krS := Nat.mul_le_mul_left _ hp
  have hparts_le_s : kRep * m1 + k2 * m2 ≤ sLen := by
    have hpA : (n + 1) ^ (kp + km1) ≤ (n + 1) ^ krS :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [krS]; omega)
    have hpB : (n + 1) ^ (km1 + km2) ≤ (n + 1) ^ krS :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [krS]; omega)
    have hA : kRep * m1 = (ckRep * cm1) * (n + 1) ^ (kp + km1) := by
      dsimp [kRep, m1]; rw [pow_add]; ring
    have hB : k2 * m2 = (ck2 * cm2) * (n + 1) ^ (km1 + km2) := by
      dsimp [k2, m2]; rw [pow_add]; ring
    rw [hA, hB]
    calc (ckRep * cm1) * (n + 1) ^ (kp + km1) + (ck2 * cm2) * (n + 1) ^ (km1 + km2)
        ≤ (ckRep * cm1) * (n + 1) ^ krS + (ck2 * cm2) * (n + 1) ^ krS :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpA) (Nat.mul_le_mul_left _ hpB)
      _ = (ckRep * cm1 + ck2 * cm2) * (n + 1) ^ krS := (Nat.add_mul _ _ _).symm
      _ ≤ crS * (n + 1) ^ krS := Nat.mul_le_mul_right _ (by dsimp [crS]; omega)
  let padLen : ℕ := sLen - (kRep * m1 + k2 * m2)
  have hs_split : M.rLen n = (kRep * m1) + ((k2 * m2) + padLen) := by
    change sLen = _; dsimp [padLen]; omega
  let unpackS : Fin (2 ^ M.rLen n) ≃
      Fin (2 ^ (kRep * m1)) × Fin (2 ^ (k2 * m2)) × Fin (2 ^ padLen) :=
    (finCongr (congrArg (2 ^ ·) hs_split)).trans
      ((splitFinAdd (kRep * m1) ((k2 * m2) + padLen)).trans
        (Equiv.prodCongr (Equiv.refl _) (splitFinAdd (k2 * m2) padLen)))
  have hunpack_R : ∀ s : Fin (2 ^ M.rLen n),
      padToLen (kRep * m1) (finToWord s) = finToWord (unpackS s).1 := by
    intro s
    have hcast : finToWord (finCongr (congrArg (2 ^ ·) hs_split) s) = finToWord s :=
      finToWord_finCongr hs_split s
    change padToLen (kRep * m1) (finToWord s) =
      finToWord (wordToFin (kRep * m1)
        ((finToWord (finCongr (congrArg (2 ^ ·) hs_split) s)).take (kRep * m1)))
    rw [hcast, finToWord_wordToFin]
    have hsl : (finToWord s).length = sLen := finToWord_length s
    unfold padToLen
    rw [List.take_append_of_le_length (by simp [hsl]; omega),
      List.take_append_of_le_length (by simp [hsl]; omega)]
    simp
  have hunpack_U : ∀ s : Fin (2 ^ M.rLen n),
      padToLen (k2 * m2) ((finToWord s).drop (kRep * m1)) = finToWord (unpackS s).2.1 := by
    intro s
    have hcast : finToWord (finCongr (congrArg (2 ^ ·) hs_split) s) = finToWord s :=
      finToWord_finCongr hs_split s
    change padToLen (k2 * m2) ((finToWord s).drop (kRep * m1)) =
      finToWord (wordToFin (k2 * m2)
        ((finToWord (wordToFin ((k2 * m2) + padLen)
          ((finToWord (finCongr (congrArg (2 ^ ·) hs_split) s)).drop (kRep * m1)))).take
          (k2 * m2)))
    rw [hcast, finToWord_wordToFin, finToWord_wordToFin]
    have hsl : (finToWord s).length = sLen := finToWord_length s
    have hdlen : ((finToWord s).drop (kRep * m1)).length = (k2 * m2) + padLen := by
      simp [hsl]; omega
    rw [padToLen_of_length_eq hdlen]
    unfold padToLen
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    simp
  have hpass_eq : ∀ (s : Fin (2 ^ M.rLen n)) (π : Fin (2 ^ pLen)),
      passFilter x (finToWord s) (finToWord π) =
        decide (∀ i : Fin kRep,
          R₁.evalFin x π (sliceWordsEquiv kRep m1 (unpackS s).1 i) = true) := by
    intro s π
    dsimp only [passFilter]
    change (!anyShiftWord kRep m1 (notR1 (pairWord x (padToLen pLen (finToWord π))))
      (finToWord s) []) = _
    rw [padToLen_of_length_eq (finToWord_length π)]
    have hsh : anyShiftWord kRep m1 (notR1 (pairWord x (finToWord π))) (finToWord s) [] =
        anyShiftWord kRep m1 (notR1 (pairWord x (finToWord π)))
          (finToWord (unpackS s).1) (finToWord (wordToFin m1 [])) :=
      anyShiftWord_pad_eq kRep m1 _ _ _ _ _
        (by rw [hunpack_R s, padToLen_of_length_eq (finToWord_length _)])
        (by rw [finToWord_wordToFin, padToLen_padToLen])
    rw [hsh, anyShiftWord_finToWord]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_exists,
      xorFin_wordToFin_nil, notR1, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true,
      Bool.not_eq_false, ClockedTwoArgReferee.evalFin]
    exact decide_eq_true_iff.symm
  have hWit_p : ∀ q : Word, n ≤ q.length → pLen ≤ cWit * (q.length + 1) ^ kWit := fun q hnq => by
    have hp : (n + 1) ^ kp ≤ (q.length + 1) ^ kWit :=
      le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hnq 1) kp)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    calc pLen = cp * (n + 1) ^ kp := rfl
      _ ≤ cWit * (n + 1) ^ kp := Nat.mul_le_mul_right _ (by dsimp [cWit]; omega)
      _ ≤ cWit * (q.length + 1) ^ kWit := Nat.mul_le_mul_left _ hp
  have hWit_m2 : ∀ q : Word, n ≤ q.length → m2 ≤ cWit * (q.length + 1) ^ kWit := fun q hnq => by
    have hp : (n + 1) ^ km2 ≤ (q.length + 1) ^ kWit :=
      le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hnq 1) km2)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    calc m2 = cm2 * (n + 1) ^ km2 := rfl
      _ ≤ cWit * (n + 1) ^ km2 := Nat.mul_le_mul_right _ (by dsimp [cWit]; omega)
      _ ≤ cWit * (q.length + 1) ^ kWit := Nat.mul_le_mul_left _ hp
  have hTag0 : ∀ s : Fin (2 ^ M.rLen n),
      A (pairWord [] (pairWord x (finToWord s))) = true ↔
        ∃ π : Fin (2 ^ pLen), passFilter x (finToWord s) (finToWord π) = true := by
    intro s; rw [hA_iff]
    have hnq : n ≤ (pairWord [] (pairWord x (finToWord s))).length := by
      simp [pairWord_length, n]; omega
    constructor
    · rintro ⟨w, _, hchk⟩
      dsimp only [chkMA] at hchk
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte] at hchk
      refine ⟨wordToFin pLen w, ?_⟩
      rw [finToWord_wordToFin]
      dsimp only [passFilter] at hchk ⊢
      simpa [pLen, n, padToLen_padToLen] using hchk
    · rintro ⟨π, hpass⟩
      refine ⟨finToWord π, le_trans (by rw [finToWord_length]) (hWit_p _ hnq), ?_⟩
      dsimp only [chkMA]
      simpa [fstWord_pairWord, sndWord_pairWord] using hpass
  have hTagF : ∀ (s : Fin (2 ^ M.rLen n)) (cand : Word),
      A (pairWord [false] (pairWord (pairWord x (finToWord s)) cand)) = true ↔
        (cand.length ≤ pLen ∧ ∃ π : Word, π.length = pLen ∧ π.take cand.length = cand ∧
          passFilter x (finToWord s) π = true) := by
    intro s cand; rw [hA_iff]
    have hnq : n ≤ (pairWord [false] (pairWord (pairWord x (finToWord s)) cand)).length := by
      simp [pairWord_length, n]; omega
    constructor
    · rintro ⟨w, _, hchk⟩
      dsimp only [chkMA] at hchk
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, Bool.not_false, Bool.and_eq_true, unaryLe_eq,
        List.length_replicate, decide_eq_true_eq, takeUnary_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hclen, htake⟩, hpass⟩
      refine ⟨hclen, padToLen pLen w, padToLen_length pLen w, htake, ?_⟩
      dsimp only [passFilter] at hpass ⊢
      simpa [pLen, n, padToLen_padToLen] using hpass
    · rintro ⟨hclen, πW, hπlen, htake, hpass⟩
      refine ⟨πW, le_trans (by rw [hπlen]) (hWit_p _ hnq), ?_⟩
      dsimp only [chkMA]
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, Bool.not_false, Bool.and_eq_true, unaryLe_eq,
        List.length_replicate, decide_eq_true_eq, takeUnary_eq, beq_iff_eq]
      rw [show cp * (x.length + 1) ^ kp = pLen from rfl, padToLen_of_length_eq hπlen]
      exact ⟨⟨hclen, htake⟩, hpass⟩
  have hTagT : ∀ (s : Fin (2 ^ M.rLen n)) (πW : Word),
      A (pairWord [true] (pairWord (pairWord x (finToWord s)) πW)) = false ↔
        ∀ r' : Fin (2 ^ m2), ∃ i : Fin k2,
          R₂.evalFin x (wordToFin pLen πW)
            (xorFin r' (sliceWordsEquiv k2 m2 (unpackS s).2.1 i)) = true := by
    intro s πW
    set q := pairWord [true] (pairWord (pairWord x (finToWord s)) πW)
    have hnq : n ≤ q.length := by simp [q, pairWord_length, n]; omega
    have htrue : A q = true ↔ ∃ r' : Fin (2 ^ m2), ∀ i : Fin k2,
        R₂.evalFin x (wordToFin pLen πW)
          (xorFin r' (sliceWordsEquiv k2 m2 (unpackS s).2.1 i)) = false := by
      rw [hA_iff]
      constructor
      · rintro ⟨w, _, hchk⟩
        dsimp only [chkMA, q] at hchk
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.headD_cons, Bool.not_true, Bool.not_eq_true'] at hchk
        change anyShiftWord k2 m2 (yesR2 (pairWord x (padToLen pLen πW)))
          ((finToWord s).drop (kRep * m1)) (padToLen m2 w) = false at hchk
        let r' := wordToFin m2 w
        have hsh : anyShiftWord k2 m2 (yesR2 (pairWord x (padToLen pLen πW)))
            ((finToWord s).drop (kRep * m1)) (padToLen m2 w) =
            anyShiftWord k2 m2 (yesR2 (pairWord x (finToWord (wordToFin pLen πW))))
              (finToWord (unpackS s).2.1) (finToWord r') := by
          rw [finToWord_wordToFin pLen]
          exact anyShiftWord_pad_eq k2 m2 _ _ _ _ _
            (by rw [hunpack_U s, padToLen_of_length_eq (finToWord_length _)])
            (by dsimp only [r']; rw [finToWord_wordToFin, padToLen_padToLen])
        rw [hsh, anyShiftWord_finToWord, decide_eq_false_iff_not] at hchk
        refine ⟨r', fun i => ?_⟩
        cases h : R₂.evalFin x (wordToFin pLen πW)
            (xorFin r' (sliceWordsEquiv k2 m2 (unpackS s).2.1 i)) with
        | false => rfl
        | true =>
          exfalso
          refine hchk ⟨i, ?_⟩
          dsimp only [yesR2]
          rw [fstWord_pairWord, sndWord_pairWord]
          exact h
      · rintro ⟨r', hall⟩
        refine ⟨finToWord r', le_trans (by rw [finToWord_length]) (hWit_m2 q hnq), ?_⟩
        dsimp only [chkMA, q]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.headD_cons, Bool.not_true, Bool.not_eq_true']
        change anyShiftWord k2 m2 (yesR2 (pairWord x (padToLen pLen πW)))
          ((finToWord s).drop (kRep * m1)) (padToLen m2 (finToWord r')) = false
        have hsh : anyShiftWord k2 m2 (yesR2 (pairWord x (padToLen pLen πW)))
            ((finToWord s).drop (kRep * m1)) (padToLen m2 (finToWord r')) =
            anyShiftWord k2 m2 (yesR2 (pairWord x (finToWord (wordToFin pLen πW))))
              (finToWord (unpackS s).2.1) (finToWord r') := by
          rw [finToWord_wordToFin pLen]
          exact anyShiftWord_pad_eq k2 m2 _ _ _ _ _
            (by rw [hunpack_U s, padToLen_of_length_eq (finToWord_length _)])
            (by rw [padToLen_padToLen])
        rw [hsh, anyShiftWord_finToWord, decide_eq_false_iff_not]
        rintro ⟨i, hi⟩
        have hf := hall i
        dsimp only [yesR2] at hi
        rw [fstWord_pairWord, sndWord_pairWord] at hi
        change R₂.evalFin x (wordToFin pLen πW) _ = true at hi
        rw [hf] at hi; cases hi
    cases hAq : A q with
    | false =>
      simp only [true_iff]; intro r'; by_contra hno
      have hall : ∀ i : Fin k2, R₂.evalFin x (wordToFin pLen πW)
          (xorFin r' (sliceWordsEquiv k2 m2 (unpackS s).2.1 i)) = false := fun i => by
        cases h : R₂.evalFin x (wordToFin pLen πW)
          (xorFin r' (sliceWordsEquiv k2 m2 (unpackS s).2.1 i)) with
        | false => rfl
        | true => exfalso; exact hno ⟨i, h⟩
      have hT := htrue.mpr ⟨r', hall⟩; rw [hAq] at hT; cases hT
    | true =>
      simp only [Bool.true_eq_false, false_iff]; intro hcov
      obtain ⟨r', hall⟩ := htrue.mp hAq
      obtain ⟨i, hi⟩ := hcov r'; rw [hall i] at hi; cases hi
  let πStarOf (s : Fin (2 ^ M.rLen n)) : Word :=
    (PNP.Hema87.runRepeat (PNP.Hema87.runProg A maPrefixStepProg)
      (pairWord x (finToWord s)) (finToWord s).length
      ⟨[], (1 + (pairWord x (finToWord s)).length + 1) + 1 + 1, []⟩).val
  have hMeval : ∀ s : Fin (2 ^ M.rLen n),
      M.eval A x s =
        (if A (pairWord [] (pairWord x (finToWord s))) == false then some false
          else if A (pairWord [true] (pairWord (pairWord x (finToWord s)) (πStarOf s))) == false
          then some true
          else none) := fun s => (maZppProg_spec A x (finToWord s)).2
  refine ⟨fun s b hb => ?_, ?_⟩
  · rw [hMeval s] at hb
    by_cases h0 : A (pairWord [] (pairWord x (finToWord s))) = false
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      cases hLx : L x with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨π₀, hπ₀⟩ := (hR₁ x).1 hLx
        have hpass0 : passFilter x (finToWord s) (finToWord π₀) = true := by
          rw [hpass_eq]; simp [hπ₀]
        have hT := (hTag0 s).mpr ⟨π₀, hpass0⟩
        rw [h0] at hT; cases hT
    · have h0T : (A (pairWord [] (pairWord x (finToWord s))) == false) = false := beq_false_of_ne h0
      simp only [h0T, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases h1 : A (pairWord [true] (pairWord (pairWord x (finToWord s)) (πStarOf s))) = false
      · simp only [h1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        have hcov := (hTagT s (πStarOf s)).mp h1
        cases hLx : L x with
        | true => rfl
        | false =>
          exfalso
          let πS := wordToFin pLen (πStarOf s)
          have hsnd : errorProb (R₁.evalFin x πS) false ≤ 1 / 3 := by
            unfold errorProb; rw [errorCount_false_eq_acceptCount]; exact (hR₁ x).2 hLx πS
          obtain ⟨_, h3k⟩ := amplifyReferee_spec R₁ x πS false hsnd
          rw [errorCount_false_eq_acceptCount] at h3k
          let Aset : Finset (Fin (2 ^ m2)) := Finset.univ.filter fun r' => R₂.evalFin x πS r' = true
          have hkA : k2 * Aset.card < 2 ^ m2 := by
            have h3k' : 3 * (k2 * Aset.card) < 2 ^ m2 := h3k
            omega
          obtain ⟨r', hr'⟩ := no_k_shift_cover_of_mul_lt Aset hkA
            (sliceWordsEquiv k2 m2 (unpackS s).2.1)
          obtain ⟨i, hi⟩ := hcov r'
          exact hr' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · simp [beq_false_of_ne h1] at hb
  · let BadProofs : Finset (Fin (2 ^ pLen)) :=
      Finset.univ.filter fun π => acceptProb (R₁.evalFin x π) < 2 / 3
    let GoodRFin : Finset (Fin (2 ^ (kRep * m1))) :=
      Finset.univ.filter fun rFin =>
        ∀ π ∈ BadProofs,
          decide (∀ i : Fin kRep, R₁.evalFin x π (sliceWordsEquiv kRep m1 rFin i) = true) = false
    have hGoodR_frac : 15 * 2 ^ (kRep * m1) ≤ 16 * GoodRFin.card := by
      let BadRTup : Finset (Fin kRep → Fin (2 ^ m1)) :=
        Finset.univ.filter fun R => ∃ π ∈ BadProofs, ∀ i : Fin kRep, R₁.evalFin x π (R i) = true
      have hbadT_le : 16 * BadRTup.card ≤ (2 ^ m1) ^ kRep := by
        have hsub : BadRTup ⊆ BadProofs.biUnion fun π =>
            Finset.univ.filter fun R : Fin kRep → Fin (2 ^ m1) =>
              ∀ i : Fin kRep, R₁.evalFin x π (R i) = true := by
          intro R hR
          obtain ⟨π, hπ, hall⟩ := (Finset.mem_filter.mp hR).2
          exact Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
        have hq : (BadRTup.card : ℚ) / (((2 ^ m1) ^ kRep : ℕ) : ℚ) ≤ 1 / 16 := by
          calc (BadRTup.card : ℚ) / (((2 ^ m1) ^ kRep : ℕ) : ℚ)
              ≤ (∑ π ∈ BadProofs,
                  ((Finset.univ.filter fun R : Fin kRep → Fin (2 ^ m1) =>
                    ∀ i : Fin kRep, R₁.evalFin x π (R i) = true).card : ℚ)) /
                  (((2 ^ m1) ^ kRep : ℕ) : ℚ) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ = ∑ π ∈ BadProofs,
                  ((Finset.univ.filter fun R : Fin kRep → Fin (2 ^ m1) =>
                    ∀ i : Fin kRep, R₁.evalFin x π (R i) = true).card : ℚ) /
                  (((2 ^ m1) ^ kRep : ℕ) : ℚ) := by rw [Finset.sum_div]
            _ ≤ ∑ _π ∈ BadProofs, (1 / 2 : ℚ) ^ (pLen + 4) := by
                refine Finset.sum_le_sum fun π hπ => ?_
                have hlt : acceptProb (R₁.evalFin x π) < 2 / 3 := (Finset.mem_filter.mp hπ).2
                rw [card_all_pass_eq_pow]
                have heq : (((Finset.univ.filter fun r : Fin (2 ^ m1) =>
                      R₁.evalFin x π r = true).card ^ kRep : ℕ) : ℚ) /
                    (((2 ^ m1) ^ kRep : ℕ) : ℚ) = acceptProb (R₁.evalFin x π) ^ kRep := by
                  unfold acceptProb acceptCount; push_cast; rw [div_pow]
                rw [heq]
                have h49 : (2 / 3 : ℚ) ^ 2 ≤ 1 / 2 := by norm_num
                have hnn : 0 ≤ acceptProb (R₁.evalFin x π) := by unfold acceptProb; positivity
                have hhalf : pLen + 4 ≤ (cp + 4) * (n + 1) ^ kp := by
                  have h1 : 1 ≤ (n + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
                  dsimp [pLen]; nlinarith
                have hkRep_eq : kRep = 2 * ((cp + 4) * (n + 1) ^ kp) := by
                  dsimp [kRep, ckRep]; ring
                calc acceptProb (R₁.evalFin x π) ^ kRep
                    ≤ (2 / 3 : ℚ) ^ kRep := pow_le_pow_left₀ hnn hlt.le _
                  _ = ((2 / 3 : ℚ) ^ 2) ^ ((cp + 4) * (n + 1) ^ kp) := by
                      rw [hkRep_eq, pow_mul]
                  _ ≤ (1 / 2 : ℚ) ^ ((cp + 4) * (n + 1) ^ kp) :=
                      pow_le_pow_left₀ (by positivity) h49 _
                  _ ≤ (1 / 2 : ℚ) ^ (pLen + 4) := by
                      rw [one_div_pow, one_div_pow]
                      exact one_div_le_one_div_of_le (by positivity)
                        (pow_le_pow_right₀ (by norm_num) hhalf)
            _ = (BadProofs.card : ℚ) * (1 / 2 : ℚ) ^ (pLen + 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 ^ pLen : ℚ) * (1 / 2 : ℚ) ^ (pLen + 4) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : BadProofs.card ≤ 2 ^ pLen := by
                  simpa using Finset.card_filter_le
                    (Finset.univ : Finset (Fin (2 ^ pLen)))
                    (fun π => acceptProb (R₁.evalFin x π) < 2 / 3)
                exact_mod_cast hle
            _ = 1 / 16 := by
                rw [pow_add, one_div_pow, one_div_pow]
                have hne : (2 ^ pLen : ℚ) ≠ 0 := by positivity
                field_simp [hne]; norm_num
        have hposN : (0 : ℚ) < (((2 ^ m1) ^ kRep : ℕ) : ℚ) := by positivity
        rw [div_le_div_iff₀ hposN (by norm_num)] at hq
        have hq' : (16 : ℚ) * (BadRTup.card : ℚ) ≤ (((2 ^ m1) ^ kRep : ℕ) : ℚ) := by linarith
        exact_mod_cast hq'
      let BadRFin : Finset (Fin (2 ^ (kRep * m1))) :=
        Finset.univ.filter fun rFin =>
          ¬ (∀ π ∈ BadProofs,
            decide (∀ i : Fin kRep, R₁.evalFin x π (sliceWordsEquiv kRep m1 rFin i) = true) =
              false)
      have hpart : GoodRFin.card + BadRFin.card = 2 ^ (kRep * m1) := by
        simpa [GoodRFin, BadRFin] using card_filter_add_card_filter_not
          (Finset.univ : Finset (Fin (2 ^ (kRep * m1))))
          (fun rFin => ∀ π ∈ BadProofs,
            decide (∀ i : Fin kRep, R₁.evalFin x π (sliceWordsEquiv kRep m1 rFin i) = true) =
              false)
      have hbadF_le : BadRFin.card ≤ BadRTup.card := by
        refine Finset.card_le_card_of_injOn (sliceWordsEquiv kRep m1) ?_
          (fun _ _ _ _ h => (sliceWordsEquiv kRep m1).injective h)
        intro rFin hr
        have hnot := (Finset.mem_filter.mp hr).2
        push Not at hnot
        obtain ⟨π, hπ, hne⟩ := hnot
        have hdecT : decide (∀ i : Fin kRep,
            R₁.evalFin x π (sliceWordsEquiv kRep m1 rFin i) = true) = true := by
          cases hd : decide (∀ i : Fin kRep,
            R₁.evalFin x π (sliceWordsEquiv kRep m1 rFin i) = true)
          · exfalso; exact hne hd
          · rfl
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨π, hπ, of_decide_eq_true hdecT⟩⟩)
      have hpow_km : (2 ^ m1) ^ kRep = 2 ^ (kRep * m1) := by rw [← pow_mul, Nat.mul_comm]
      omega
    have hpowS : 2 ^ M.rLen n = 2 ^ (kRep * m1) * 2 ^ (k2 * m2) * 2 ^ padLen := by
      rw [hs_split, pow_add, pow_add, ← Nat.mul_assoc]
    unfold acceptProb
    change (225 / 256 : ℚ) ≤ (acceptCount (fun s : Fin (2 ^ M.rLen n) =>
      (M.eval A x s).isSome) : ℚ) / (2 : ℚ) ^ M.rLen x.length
    have hposS : (0 : ℚ) < (2 : ℚ) ^ M.rLen x.length := by positivity
    rw [div_le_div_iff₀ (by norm_num) hposS]
    have hpowSQ : (2 : ℚ) ^ M.rLen x.length = ((2 ^ M.rLen n : ℕ) : ℚ) := by push_cast; rfl
    rw [hpowSQ]
    cases hLx : L x with
    | false =>
      have hbad_all : ∀ π : Fin (2 ^ pLen), π ∈ BadProofs := fun π =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt ((hR₁ x).2 hLx π) (by norm_num)⟩
      let GoodSeeds := GoodRFin ×ˢ
        ((Finset.univ : Finset (Fin (2 ^ (k2 * m2)))) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ padLen))))
      have hcard : GoodSeeds.card ≤
          acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) := by
        refine Finset.card_le_card_of_injOn unpackS.symm ?_
          (fun _ _ _ _ h => unpackS.symm.injective h)
        intro ⟨rF, uF, pF⟩ hz
        have hrF : rF ∈ GoodRFin := (Finset.mem_product.mp hz).1
        let s := unpackS.symm (rF, uF, pF)
        have hs_fst : (unpackS s).1 = rF := congrArg Prod.fst (unpackS.apply_symm_apply _)
        have hA0 : A (pairWord [] (pairWord x (finToWord s))) = false := by
          apply Bool.eq_false_iff.mpr; intro hT
          obtain ⟨π, hpass⟩ := (hTag0 s).mp hT
          rw [hpass_eq, hs_fst] at hpass
          have hf := (Finset.mem_filter.mp hrF).2 π (hbad_all π)
          rw [hf] at hpass; cases hpass
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hMeval s]; simp [s, hA0]
      have hGS : GoodSeeds.card = GoodRFin.card * 2 ^ (k2 * m2) * 2 ^ padLen := by
        simp [GoodSeeds, Finset.card_product, Nat.mul_assoc]
      have hnat : 225 * 2 ^ M.rLen n ≤ 256 * GoodSeeds.card := by
        rw [hpowS, hGS]
        have h1 : 225 * 2 ^ (kRep * m1) ≤ 256 * GoodRFin.card := by omega
        have h2 := Nat.mul_le_mul_right (2 ^ (k2 * m2) * 2 ^ padLen) h1
        nlinarith
      have hnat' : 225 * 2 ^ M.rLen n ≤
          256 * acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) :=
        le_trans hnat (Nat.mul_le_mul_left 256 hcard)
      have hq : (225 : ℚ) * ((2 ^ M.rLen n : ℕ) : ℚ) ≤
          (256 : ℚ) * (acceptCount (fun s : Fin (2 ^ M.rLen n) =>
            (M.eval A x s).isSome) : ℚ) := by exact_mod_cast hnat'
      linarith
    | true =>
      obtain ⟨π₀, hπ₀⟩ := (hR₁ x).1 hLx
      let πChoice (rF : Fin (2 ^ (kRep * m1))) : Fin (2 ^ pLen) :=
        wordToFin pLen (πStarOf (unpackS.symm (rF, wordToFin (k2 * m2) [], wordToFin padLen [])))
      have hpass_only_R : ∀ (s₁ s₂ : Fin (2 ^ M.rLen n)) (πW : Word),
          (unpackS s₁).1 = (unpackS s₂).1 →
            passFilter x (finToWord s₁) πW = passFilter x (finToWord s₂) πW := by
        intro s₁ s₂ πW hR_eq
        dsimp only [passFilter]
        congr 1
        exact anyShiftWord_pad_eq kRep m1 _ _ _ _ _
          (by rw [hunpack_R s₁, hunpack_R s₂, hR_eq]) rfl
      have hTagF_only_R : ∀ (s₁ s₂ : Fin (2 ^ M.rLen n)) (cand : Word),
          (unpackS s₁).1 = (unpackS s₂).1 →
            A (pairWord [false] (pairWord (pairWord x (finToWord s₁)) cand)) =
              A (pairWord [false] (pairWord (pairWord x (finToWord s₂)) cand)) := by
        intro s₁ s₂ cand hR_eq
        apply Bool.eq_iff_iff.mpr
        rw [hTagF, hTagF]
        simp_rw [hpass_only_R s₁ s₂ _ hR_eq]
      have hπStar_only_R : ∀ (s₁ s₂ : Fin (2 ^ M.rLen n)),
          (unpackS s₁).1 = (unpackS s₂).1 → πStarOf s₁ = πStarOf s₂ := by
        intro s₁ s₂ hR_eq
        have hrep : ∀ (t : ℕ) (c₁ c₂ : PNP.Hema87.ProgResult), c₁.val = c₂.val →
            (PNP.Hema87.runRepeat (PNP.Hema87.runProg A maPrefixStepProg)
              (pairWord x (finToWord s₁)) t c₁).val =
            (PNP.Hema87.runRepeat (PNP.Hema87.runProg A maPrefixStepProg)
              (pairWord x (finToWord s₂)) t c₂).val := by
          intro t; induction t with
          | zero => intro c₁ c₂ hv; exact hv
          | succ t ih =>
            intro c₁ c₂ hv
            simp only [PNP.Hema87.runRepeat]
            apply ih
            change (PNP.Hema87.runProg A maPrefixStepProg
                (pairWord (pairWord x (finToWord s₁)) c₁.val)).val =
              (PNP.Hema87.runProg A maPrefixStepProg
                (pairWord (pairWord x (finToWord s₂)) c₂.val)).val
            rw [(maPrefixStepProg_spec A (pairWord x (finToWord s₁)) c₁.val).1,
              (maPrefixStepProg_spec A (pairWord x (finToWord s₂)) c₂.val).1, hv,
              hTagF_only_R s₁ s₂ (c₂.val ++ [false]) hR_eq,
              hTagF_only_R s₁ s₂ (c₂.val ++ [true]) hR_eq]
        dsimp only [πStarOf]
        rw [finToWord_length s₁, finToWord_length s₂]
        exact hrep (M.rLen n) _ _ rfl
      let GoodUFor (rF : Fin (2 ^ (kRep * m1))) : Finset (Fin (2 ^ (k2 * m2))) :=
        Finset.univ.filter fun uF =>
          ∀ r' : Fin (2 ^ m2), ∃ i : Fin k2,
            R₂.evalFin x (πChoice rF) (xorFin r' (sliceWordsEquiv k2 m2 uF i)) = true
      have hGoodU_ge : ∀ rF ∈ GoodRFin, 15 * 2 ^ (k2 * m2) ≤ 16 * (GoodUFor rF).card := by
        intro rF hrF
        let s₀ := unpackS.symm (rF, wordToFin (k2 * m2) [], wordToFin padLen [])
        have hs₀_R : (unpackS s₀).1 = rF := congrArg Prod.fst (unpackS.apply_symm_apply _)
        have hpass0 : passFilter x (finToWord s₀) (finToWord π₀) = true := by
          rw [hpass_eq]; simp [hπ₀]
        have hcorr := maPrefixRepeat_correct A (pairWord x (finToWord s₀)) pLen
          (passFilter x (finToWord s₀)) (hTagF s₀) (finToWord s₀).length 0
          ⟨[], (1 + (pairWord x (finToWord s₀)).length + 1) + 1 + 1, []⟩
          (by simp) ⟨finToWord π₀, finToWord_length π₀, by simp, hpass0⟩
        have hs₀_len : (finToWord s₀).length = sLen := finToWord_length s₀
        have hπS_len : (πStarOf s₀).length = pLen := by
          have := hcorr.1
          rw [Nat.zero_add, Nat.min_eq_right (by rw [hs₀_len]; exact hp_le_s)] at this
          exact this
        obtain ⟨πW, hπW_len, htakeW, hpassW⟩ := hcorr.2
        have hπW_eq : πStarOf s₀ = πW := by
          rw [hπS_len, ← hπW_len, List.take_length] at htakeW; exact htakeW.symm
        have hpassChoice : passFilter x (finToWord s₀) (finToWord (πChoice rF)) = true := by
          dsimp only [πChoice]; rw [finToWord_wordToFin, padToLen_of_length_eq hπS_len]
          rw [hπW_eq]; exact hpassW
        have hnotBad : πChoice rF ∉ BadProofs := by
          intro hmem
          rw [hpass_eq, hs₀_R] at hpassChoice
          have hf := (Finset.mem_filter.mp hrF).2 (πChoice rF) hmem
          rw [hf] at hpassChoice; cases hpassChoice
        have hacc_ge : 2 / 3 ≤ acceptProb (R₁.evalFin x (πChoice rF)) := by
          simpa [BadProofs] using hnotBad
        have herr : errorProb (R₁.evalFin x (πChoice rF)) true ≤ 1 / 3 := by
          have := acceptProb_add_errorProb_true (R₁.evalFin x (πChoice rF)); linarith
        obtain ⟨h16, _⟩ := amplifyReferee_spec R₁ x (πChoice rF) true herr
        let B : Finset (Fin (2 ^ m2)) :=
          Finset.univ.filter fun r' => R₂.evalFin x (πChoice rF) r' ≠ true
        have hfrac := k_shift_good_tuple_fraction_ge (k := k2) B h16
        have hcardU : (kShiftGoodTuples (k := k2) B).card ≤ (GoodUFor rF).card := by
          refine Finset.card_le_card_of_injOn (sliceWordsEquiv k2 m2).symm ?_
            (fun _ _ _ _ h => (sliceWordsEquiv k2 m2).symm.injective h)
          intro st hst
          have hgood := (Finset.mem_filter.mp hst).2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r' => ?_⟩)
          rw [(sliceWordsEquiv k2 m2).apply_symm_apply]
          obtain ⟨i, hi⟩ := hgood r'
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact ⟨i, hi⟩
        have hpow2 : (2 ^ m2) ^ k2 = 2 ^ (k2 * m2) := by rw [← pow_mul, Nat.mul_comm]
        rw [hpow2] at hfrac
        exact le_trans hfrac (Nat.mul_le_mul_left 16 hcardU)
      let GoodTriples :=
        (GoodRFin.sigma GoodUFor) ×ˢ (Finset.univ : Finset (Fin (2 ^ padLen)))
      have hcard : GoodTriples.card ≤
          acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) := by
        refine Finset.card_le_card_of_injOn
          (fun t => unpackS.symm (t.1.1, t.1.2, t.2)) ?_ ?_
        · intro ⟨⟨rF, uF⟩, pF⟩ ht
          rcases Finset.mem_sigma.mp (Finset.mem_product.mp ht).1 with ⟨_, huF⟩
          let s := unpackS.symm (rF, uF, pF)
          have hs_R : (unpackS s).1 = rF := congrArg Prod.fst (unpackS.apply_symm_apply _)
          have hs_U : (unpackS s).2.1 = uF :=
            congrArg (fun p => p.2.1) (unpackS.apply_symm_apply _)
          have hπ_eq : wordToFin pLen (πStarOf s) = πChoice rF := by
            dsimp only [πChoice]
            congr 1
            apply hπStar_only_R
            rw [hs_R]
            exact (congrArg Prod.fst
              (unpackS.apply_symm_apply (rF, wordToFin (k2 * m2) [], wordToFin padLen []))).symm
          have hAT : A (pairWord [true] (pairWord (pairWord x (finToWord s)) (πStarOf s))) =
              false := by
            rw [hTagT, hπ_eq, hs_U]
            exact (Finset.mem_filter.mp huF).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hMeval s]
          cases A (pairWord [] (pairWord x (finToWord s))) <;> simp [s, hAT]
        · intro ⟨⟨r1, u1⟩, p1⟩ _ ⟨⟨r2, u2⟩, p2⟩ _ heq
          have h := unpackS.symm.injective heq
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl
      have hGT_eq : GoodTriples.card = (∑ rF ∈ GoodRFin, (GoodUFor rF).card) * 2 ^ padLen := by
        simp [GoodTriples, Finset.card_product, Finset.card_sigma]
      have hsum_ge : 15 * (GoodRFin.card * 2 ^ (k2 * m2)) ≤
          16 * ∑ rF ∈ GoodRFin, (GoodUFor rF).card := by
        rw [Finset.mul_sum]
        calc 15 * (GoodRFin.card * 2 ^ (k2 * m2))
            = ∑ _rF ∈ GoodRFin, 15 * 2 ^ (k2 * m2) := by
                rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ rF ∈ GoodRFin, 16 * (GoodUFor rF).card := Finset.sum_le_sum hGoodU_ge
      have h225 : 225 * 2 ^ M.rLen n ≤ 256 * GoodTriples.card := by
        rw [hpowS, hGT_eq]
        have h1 := Nat.mul_le_mul_left 15 hsum_ge
        have h2 := Nat.mul_le_mul_right (15 * 2 ^ (k2 * m2)) hGoodR_frac
        have h3 : 225 * (2 ^ (kRep * m1) * 2 ^ (k2 * m2)) ≤
            256 * ∑ rF ∈ GoodRFin, (GoodUFor rF).card := by linarith
        have h4 := Nat.mul_le_mul_right (2 ^ padLen) h3
        nlinarith
      have hnat' : 225 * 2 ^ M.rLen n ≤
          256 * acceptCount (fun s : Fin (2 ^ M.rLen n) => (M.eval A x s).isSome) :=
        le_trans h225 (Nat.mul_le_mul_left 256 hcard)
      have hq : (225 : ℚ) * ((2 ^ M.rLen n : ℕ) : ℚ) ≤
          (256 : ℚ) * (acceptCount (fun s : Fin (2 ^ M.rLen n) =>
            (M.eval A x s).isSome) : ℚ) := by exact_mod_cast hnat'
      linarith

/-- **Re-Anchored Clocked `MA ⊆ ZPP^{NP}` (`clocked_gz97_ma_subset_zppnp`):**
Every genuinely clocked `L ∈ InBM_MA` belongs to `InBM_ZPPNP`. -/
theorem clocked_gz97_ma_subset_zppnp {L : Word → Bool} (hMA : InBM_MA L) :
    InBM_ZPPNP L :=
  inBM_ZPPNP_Rate_mono (by norm_num) (clocked_gz97_ma_subset_zppnp_rate hMA)

/-- **Re-Anchored Clocked `MA ⊆ Σ₂^P ∩ Π₂^P` (`clocked_gz97_ma_subset_sigma2_inter_pi2`):**
Every genuinely clocked `L ∈ InBM_MA` belongs simultaneously to
`ClockedAlternationCore.InBM_Sigma2` and `ClockedAlternationCore.InBM_Pi2`. -/
theorem clocked_gz97_ma_subset_sigma2_inter_pi2 {L : Word → Bool} (hMA : InBM_MA L) :
    InBM_Sigma2 L ∧ InBM_Pi2 L :=
  clocked_gz97_zppnp_subset_sigma2_inter_pi2 (clocked_gz97_ma_subset_zppnp hMA)

/-- **Countable Anti-Collapse Across All Clocked `GZ97` Classes (`clocked_gz97_anti_collapse`):**
There exists an explicit Boolean language outside `InBM_Sigma2`, `InBM_Pi2`, `InBM_ZPPNP`,
`InBM_MA`, and `InBM_BPP` simultaneously. -/
theorem clocked_gz97_anti_collapse :
    ∃ L : Word → Bool,
      ¬ InBM_Sigma2 L ∧ ¬ InBM_Pi2 L ∧ ¬ InBM_ZPPNP L ∧ ¬ InBM_MA L ∧ ¬ InBM_BPP L := by
  obtain ⟨L, hS, hP⟩ := clocked_bm_sigma2_pi2_anti_collapse
  refine ⟨L, hS, hP, ?_, ?_, ?_⟩
  · intro hZ; exact hS (clocked_gz97_zppnp_subset_sigma2_inter_pi2 hZ).1
  · intro hM; exact hS (clocked_gz97_ma_subset_sigma2_inter_pi2 hM).1
  · intro hB; exact hS (clocked_gz97_bpp_subset_sigma2_inter_pi2 hB).1

end ClockedMAInZPPNP

/-! ## Section 2A: Clocked Alternating Time-Space (`InClockedATISP`) and Uniform `NC` -/

section ClockedATISPAndNC

open PNP.FL93InteractiveAlternationTheorem (logLen logLen_ge_two clog_two_mono clog_two_mul_le
  clog_two_pow_le clog_two_le_self)

/-- Strictly `Type 0` canonical alternating tape Turing machine (`PNP.CKSAlternatingTMCore.TapeATM`)
over explicit finite state set `Fin (q + 1)` and work-tape alphabet `Fin (γ + 1)` (zero `Type`
fields and zero unclocked `Word → ...` function fields). -/
structure ClockedTapeATM : Type where
  -- State-count parameter (`|Q| = q + 1 ≥ 1`).
  q : ℕ
  -- Work-tape alphabet parameter (`|Γ| = γ + 1 ≥ 1`).
  γ : ℕ
  -- Concrete finite-state alternating Turing machine.
  tm : PNP.CKSAlternatingTMCore.TapeATM (Fin (q + 1)) (Fin (γ + 1))

/-- `M : ClockedTapeATM` decides `L : Word → Bool` simultaneously within alternating time `T(|x|)`
and work-tape space `S(|x|)`. -/
def ClockedTapeATM.DecidesInATISP (M : ClockedTapeATM) (T S : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∀ x : Word,
    (M.tm.toATM x).HaltsIn (T x.length) M.tm.init ∧
    (M.tm.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size (S x.length) M.tm.init ∧
    (M.tm.toATM x).eval (T x.length) M.tm.init = L x

/-- Repaired clocked simultaneous alternating time-space class `ATISP(T, S)`: languages decided by
a **single uniform finite** `ClockedTapeATM` halting in depth `≤ T(|x|)` and work-tape cells
`≤ S(|x|)` on every input `x`. -/
def InClockedATISP (T S : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ M : ClockedTapeATM, M.DecidesInATISP T S L

/-- Monotonicity of `InClockedATISP` in both time and space bounds. -/
theorem inClockedATISP_mono {T T' S S' : ℕ → ℕ} {L : Word → Bool}
    (h : InClockedATISP T S L) (hT : ∀ n, T n ≤ T' n) (hS : ∀ n, S n ≤ S' n) :
    InClockedATISP T' S' L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun x => ?_⟩
  obtain ⟨hH, hB, hE⟩ := hM x
  have hH' := (M.tm.toATM x).haltsIn_mono_le (hT x.length) hH
  have hB' : (M.tm.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size (S' x.length) M.tm.init :=
    fun n d hr => le_trans (hB n d hr) (hS x.length)
  have hE' : (M.tm.toATM x).eval (T' x.length) M.tm.init = L x := by
    apply Bool.eq_iff_iff.mpr
    rw [← (M.tm.toATM x).accepts_iff_eval_of_haltsIn hH',
      (M.tm.toATM x).accepts_iff_eval_of_haltsIn hH, hE]
  exact ⟨hH', hB', hE'⟩

/-- Every `InClockedATISP T S` language lies simultaneously in `CKSAlternatingTMCore.ATIME T` and
`CKSAlternatingTMCore.ASPACE S`. -/
theorem inClockedATISP_to_cks_atime_aspace {T S : ℕ → ℕ} {L : Word → Bool}
    (h : InClockedATISP T S L) :
    PNP.CKSAlternatingTMCore.ATIME T L ∧ PNP.CKSAlternatingTMCore.ASPACE S L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨Fin (M.q + 1), Fin (M.γ + 1), inferInstance, inferInstance, M.tm, fun x =>
      ⟨(hM x).1, (hM x).2.2⟩⟩,
    ⟨Fin (M.q + 1), Fin (M.γ + 1), inferInstance, inferInstance, M.tm, fun x =>
      ⟨⟨T x.length, (hM x).1⟩, (hM x).2.1, ?_⟩⟩⟩
  rw [(M.tm.toATM x).accepts_iff_eval_of_haltsIn (hM x).1, (hM x).2.2]

/-- Transport a `TapeATM Q Γ` across bijections `eQ : Q ≃ Q'` and `eΓ : Γ ≃ Γ'`. -/
def transportTapeATM {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) :
    PNP.CKSAlternatingTMCore.TapeATM Q' Γ' where
  mode q' := M.mode (eQ.symm q')
  start := eQ M.start
  blank := eΓ M.blank
  delta q' a g' :=
    (M.delta (eQ.symm q') a (eΓ.symm g')).map fun tr =>
      (eQ tr.1, eΓ tr.2.1, tr.2.2.1, tr.2.2.2)

/-- Transport a `TCfg Q Γ` across `eQ : Q ≃ Q'` and `eΓ : Γ ≃ Γ'`. -/
def transportTCfg {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) : PNP.CKSAlternatingTMCore.TCfg Q' Γ' :=
  ⟨eQ c.state, c.ihead, c.whead, c.tape.map eΓ⟩

private theorem transportTCfg_inj {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    Function.Injective (transportTCfg eQ eΓ) := by
  intro ⟨q1, i1, w1, t1⟩ ⟨q2, i2, w2, t2⟩ h
  simp only [transportTCfg, PNP.CKSAlternatingTMCore.TCfg.mk.injEq] at h
  obtain ⟨hq, rfl, rfl, ht⟩ := h
  obtain rfl := eQ.injective hq
  obtain rfl := List.map_injective_iff.mpr eΓ.injective ht
  rfl

private theorem transportTCfg_size {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) :
    (transportTCfg eQ eΓ c).size = c.size := by
  simp [transportTCfg, PNP.CKSAlternatingTMCore.TCfg.size]

private theorem writeAt_map {Γ Γ' : Type} (f : Γ → Γ') (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) :
    (PNP.CKSAlternatingTMCore.writeAt blank l i a).map f =
      PNP.CKSAlternatingTMCore.writeAt (f blank) (l.map f) i (f a) := by
  simp [PNP.CKSAlternatingTMCore.writeAt, List.map_set, List.map_append, List.map_replicate]

private theorem getD_map {Γ Γ' : Type} (f : Γ → Γ') (l : List Γ) (i : ℕ) (blank : Γ) :
    (l.map f).getD i (f blank) = f (l.getD i blank) := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem transportTapeATM_next {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : Word)
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) :
    ((transportTapeATM eQ eΓ M).toATM x).next (transportTCfg eQ eΓ c) =
      ((M.toATM x).next c).map (transportTCfg eQ eΓ) := by
  simp only [PNP.CKSAlternatingTMCore.TapeATM.toATM, transportTapeATM, transportTCfg,
    getD_map, Equiv.symm_apply_apply, List.map_map]
  congr 1; funext tr
  simp [PNP.CKSAlternatingTMCore.TapeATM.applyTr, transportTCfg, writeAt_map]

private theorem transportTapeATM_mode {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : Word)
    (c : PNP.CKSAlternatingTMCore.TCfg Q Γ) :
    ((transportTapeATM eQ eΓ M).toATM x).mode (transportTCfg eQ eΓ c) =
      ((M.toATM x).mode c) := by
  simp [PNP.CKSAlternatingTMCore.TapeATM.toATM, transportTapeATM, transportTCfg]

private theorem transportTapeATM_haltsIn {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : Word) :
    ∀ (t : ℕ) (c : PNP.CKSAlternatingTMCore.TCfg Q Γ),
      ((transportTapeATM eQ eΓ M).toATM x).HaltsIn t (transportTCfg eQ eΓ c) ↔
        (M.toATM x).HaltsIn t c
  | 0, c => by simp [PNP.CKSAlternatingTMCore.ATM.HaltsIn, transportTapeATM_mode]
  | t + 1, c => by
    simp only [PNP.CKSAlternatingTMCore.ATM.HaltsIn, transportTapeATM_mode,
      transportTapeATM_next, List.mem_map]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun h d hd => ?_, fun h d' ⟨d, hd, hd'⟩ => ?_⟩)
    · exact (transportTapeATM_haltsIn eQ eΓ M x t d).mp (h _ ⟨d, hd, rfl⟩)
    · subst hd'; exact (transportTapeATM_haltsIn eQ eΓ M x t d).mpr (h d hd)

private theorem transportTapeATM_eval {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : Word) :
    ∀ (t : ℕ) (c : PNP.CKSAlternatingTMCore.TCfg Q Γ),
      ((transportTapeATM eQ eΓ M).toATM x).eval t (transportTCfg eQ eΓ c) =
        (M.toATM x).eval t c
  | 0, c => by simp [PNP.CKSAlternatingTMCore.ATM.eval, transportTapeATM_mode]
  | t + 1, c => by
    simp only [PNP.CKSAlternatingTMCore.ATM.eval, transportTapeATM_mode, transportTapeATM_next]
    cases hm : (M.toATM x).mode c <;> simp only [List.any_map, List.all_map]
    · congr 1; funext d; exact transportTapeATM_eval eQ eΓ M x t d
    · congr 1; funext d; exact transportTapeATM_eval eQ eΓ M x t d

private theorem transportTapeATM_reach {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (x : Word) :
    ∀ {n : ℕ} {c : PNP.CKSAlternatingTMCore.TCfg Q Γ} {d' : PNP.CKSAlternatingTMCore.TCfg Q' Γ'},
      ((transportTapeATM eQ eΓ M).toATM x).Reach n (transportTCfg eQ eΓ c) d' →
      ∃ d, d' = transportTCfg eQ eΓ d ∧ (M.toATM x).Reach n c d := by
  intro n
  induction n with
  | zero =>
    intro c d' hr; cases hr; exact ⟨c, rfl, .refl c⟩
  | succ n ih =>
    intro c d' hr
    cases hr with
    | @step _ mid' _ _ ha hmid hrest =>
      rw [transportTapeATM_mode] at ha
      rw [transportTapeATM_next, List.mem_map] at hmid
      obtain ⟨mid, hmid_mem, rfl⟩ := hmid
      obtain ⟨d, rfl, hrd⟩ := ih hrest
      exact ⟨d, rfl, .step ha hmid_mem hrd⟩

/-- Equivalence between `InClockedATISP T S L` (`Type 0` canonical `ClockedTapeATM`) and existence
of an arbitrary finite-alphabet `CKSAlternatingTMCore.TapeATM Q Γ` deciding `L` in simultaneous
time `T` and work space `S`. -/
theorem inClockedATISP_iff_fintype_tapeATM (T S : ℕ → ℕ) (L : Word → Bool) :
    InClockedATISP T S L ↔
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ),
        ∀ x : Word,
          (M.toATM x).HaltsIn (T x.length) M.init ∧
          (M.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size (S x.length) M.init ∧
          (M.toATM x).eval (T x.length) M.init = L x := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨Fin (M.q + 1), Fin (M.γ + 1), inferInstance, inferInstance, M.tm, hM⟩
  · rintro ⟨Q, Γ, hFQ, hFΓ, M, hM⟩
    have hQpos : 0 < Fintype.card Q := @Fintype.card_pos Q hFQ ⟨M.start⟩
    have hΓpos : 0 < Fintype.card Γ := @Fintype.card_pos Γ hFΓ ⟨M.blank⟩
    let q := Fintype.card Q - 1
    let γ := Fintype.card Γ - 1
    let eQ : Q ≃ Fin (q + 1) :=
      (@Fintype.equivFin Q hFQ).trans (finCongr (by dsimp [q]; omega))
    let eΓ : Γ ≃ Fin (γ + 1) :=
      (@Fintype.equivFin Γ hFΓ).trans (finCongr (by dsimp [γ]; omega))
    refine ⟨⟨q, γ, transportTapeATM eQ eΓ M⟩, fun x => ?_⟩
    obtain ⟨hH, hB, hE⟩ := hM x
    have hinit : (transportTapeATM eQ eΓ M).init = transportTCfg eQ eΓ M.init := rfl
    rw [hinit]
    refine ⟨(transportTapeATM_haltsIn eQ eΓ M x (T x.length) M.init).mpr hH, ?_,
      (transportTapeATM_eval eQ eΓ M x (T x.length) M.init).trans hE⟩
    intro n d' hr'
    obtain ⟨d, rfl, hr⟩ := transportTapeATM_reach eQ eΓ M x hr'
    rw [transportTCfg_size]
    exact hB n d hr

/-- Repaired clocked `NC^k` (`InClockedNC k c L`): languages decided by a single uniform finite
`ClockedTapeATM` in alternating time `c * (logLen |x|) ^ k` and logarithmic work space
`c * logLen |x|` (directly replacing `FL93InteractiveAlternationTheorem.InNC`, which allowed a
distinct circuit per input `x`). -/
def InClockedNC (k c : ℕ) (L : Word → Bool) : Prop :=
  InClockedATISP (fun n => c * (logLen n) ^ k) (fun n => c * logLen n) L

/-- Companion Ruzzo (1981) `U_E^*`-uniform circuit class `InClockedRuzzoNCk k L`
(`U_E^*-NC^k = ATISP((bitWidth n)^k, bitWidth n)` on random-access alternating bit-register
machines `RuzzoATM`). -/
def InClockedRuzzoNCk (k : ℕ) (L : Word → Bool) : Prop :=
  PNP.Ruzzo81UniformNCCharacterizationTheorem.InUniformNCk .uEStar k L

/-- Encode `CKSAlternatingTMCore.Mode` into `Fin 4` for countability of `ClockedTapeATM`. -/
private def modeEquivFin4 : PNP.CKSAlternatingTMCore.Mode ≃ Fin 4 where
  toFun
    | .exist => 0
    | .univ => 1
    | .acc => 2
    | .rej => 3
  invFun
    | ⟨0, _⟩ => .exist
    | ⟨1, _⟩ => .univ
    | ⟨2, _⟩ => .acc
    | ⟨3, _⟩ => .rej
  left_inv m := by cases m <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Encode `CKSAlternatingTMCore.Dir` into `Fin 3` for countability of `ClockedTapeATM`. -/
private def cksDirEquivFin3 : PNP.CKSAlternatingTMCore.Dir ≃ Fin 3 where
  toFun
    | .left => 0
    | .stay => 1
    | .right => 2
  invFun
    | ⟨0, _⟩ => .left
    | ⟨1, _⟩ => .stay
    | ⟨2, _⟩ => .right
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instCountableCKSMode : Countable PNP.CKSAlternatingTMCore.Mode :=
  Countable.of_equiv (Fin 4) modeEquivFin4.symm

instance instCountableCKSDir : Countable PNP.CKSAlternatingTMCore.Dir :=
  Countable.of_equiv (Fin 3) cksDirEquivFin3.symm

/-- Helper: `List.ofFn` on `Fin n → α` is injective. -/
private theorem list_ofFn_injective {n : ℕ} {α : Type} :
    Function.Injective (List.ofFn : (Fin n → α) → List α) := by
  intro f g h
  funext i
  have hi := congrArg (fun l : List α => l[i.val]?) h
  simpa [i.isLt] using hi

/-- `ClockedTapeATM` is countable: every finite-state `TapeATM (Fin (q + 1)) (Fin (γ + 1))` is
uniquely determined by finite lists of its mode and transition tables. -/
instance instCountableClockedTapeATM : Countable ClockedTapeATM := by
  let Tr (q γ : ℕ) :=
    Fin (q + 1) × Fin (γ + 1) ×
      PNP.CKSAlternatingTMCore.Dir × PNP.CKSAlternatingTMCore.Dir
  let Rep := Σ (q γ : ℕ),
    List PNP.CKSAlternatingTMCore.Mode ×
    Fin (q + 1) × Fin (γ + 1) ×
    List (List (List (Tr q γ))) ×
    List (List (List (Tr q γ))) ×
    List (List (List (Tr q γ)))
  let enc (M : ClockedTapeATM) : Rep :=
    ⟨M.q, M.γ,
     List.ofFn M.tm.mode, M.tm.start, M.tm.blank,
     List.ofFn (fun s => List.ofFn (fun g => M.tm.delta s none g)),
     List.ofFn (fun s => List.ofFn (fun g => M.tm.delta s (some false) g)),
     List.ofFn (fun s => List.ofFn (fun g => M.tm.delta s (some true) g))⟩
  have hInj : Function.Injective enc := by
    intro ⟨q1, g1, ⟨m1, s1, b1, d1⟩⟩ ⟨q2, g2, ⟨m2, s2, b2, d2⟩⟩ h
    dsimp only [enc] at h
    rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩
    rw [heq_eq_eq] at h2
    rcases Sigma.mk.inj_iff.mp h2 with ⟨rfl, h3⟩
    rw [heq_eq_eq] at h3
    simp only [Prod.mk.injEq] at h3
    rcases h3 with ⟨hm, rfl, rfl, hdN, hdF, hdT⟩
    obtain rfl := list_ofFn_injective hm
    have hd : d1 = d2 := by
      funext s a g
      have hN := congrFun (list_ofFn_injective hdN) s
      have hF := congrFun (list_ofFn_injective hdF) s
      have hT := congrFun (list_ofFn_injective hdT) s
      cases a with
      | none => exact congrFun (list_ofFn_injective hN) g
      | some b =>
        cases b with
        | false => exact congrFun (list_ofFn_injective hF) g
        | true => exact congrFun (list_ofFn_injective hT) g
    subst hd
    rfl
  exact Function.Injective.countable hInj

/-- Universal countable-class Cantor diagonalization over `Word → Bool`: for any countable witness
family `Code` and any semantic assignment `decides : Code → (Word → Bool) → Prop` where each `c`
decides at most one Boolean language, there exists an explicit language `L : Word → Bool` decided
by no `c : Code`. -/
theorem exists_lang_not_in_countable_family {Code : Type} [Countable Code]
    (evalOf : Code → Word → Bool) :
    ∃ L : Word → Bool, ∀ c : Code, ¬ (∀ x : Word, evalOf c x = L x) := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat Code
  let Ldiag : Word → Bool := fun x =>
    if h : ∃ c : Code, enc c = x.length then
      !(evalOf (Classical.choose h) x)
    else
      false
  refine ⟨Ldiag, fun c hall => ?_⟩
  let x₀ : Word := List.replicate (enc c) false
  have hex : ∃ c' : Code, enc c' = x₀.length := ⟨c, by simp [x₀]⟩
  have hch : Classical.choose hex = c := henc (by
    have hs := Classical.choose_spec hex
    simpa [x₀] using hs)
  have h1 := hall x₀
  dsimp only [Ldiag] at h1
  simp only [hex, ↓reduceDIte, hch] at h1
  cases evalOf c x₀ <;> simp at h1

/-- **Countable Anti-Collapse for `InClockedATISP` (`clocked_fl93_atisp_anti_collapse`):**
For **every** time bound `T : ℕ → ℕ` and space bound `S : ℕ → ℕ`, there exists an explicit Boolean
language `L : Word → Bool` outside `InClockedATISP T S` (directly refuting the unclocked collapse
`fl93_unclocked_inATISP_collapses_all`). -/
theorem clocked_fl93_atisp_anti_collapse (T S : ℕ → ℕ) :
    ∃ L : Word → Bool, ¬ InClockedATISP T S L := by
  obtain ⟨L, hL⟩ := exists_lang_not_in_countable_family
    (fun (M : ClockedTapeATM) (x : Word) => (M.tm.toATM x).eval (T x.length) M.tm.init)
  refine ⟨L, fun ⟨M, hM⟩ => hL M (fun x => (hM x).2.2)⟩

/-- **Countable Anti-Collapse for `InClockedNC` (`clocked_fl93_nc_anti_collapse`):**
Not only does `InClockedNC k c` avoid collapsing for fixed `(k, c)`, there exists an explicit
Boolean language outside the entire countable union `⋃_{k, c} InClockedNC k c` (directly refuting
`fl93_unclocked_inNC_collapses_all`). -/
theorem clocked_fl93_nc_anti_collapse :
    ∃ L : Word → Bool, ∀ k c : ℕ, ¬ InClockedNC k c L := by
  obtain ⟨L, hL⟩ := exists_lang_not_in_countable_family
    (fun (p : ℕ × ℕ × ClockedTapeATM) (x : Word) =>
      (p.2.2.tm.toATM x).eval (p.2.1 * (logLen x.length) ^ p.1) p.2.2.tm.init)
  refine ⟨L, fun k c ⟨M, hM⟩ => hL (k, c, M) (fun x => (hM x).2.2)⟩

/-- Encode `Ruzzo81UniformCircuitCore.Instr R` into a tuple of naturals and Booleans for
countability of `RuzzoATM`. -/
private def encRuzzoInstr (R : ℕ) :
    PNP.Ruzzo81UniformCircuitCore.Instr R → Fin 14 × ℕ × ℕ × ℕ × Bool × Bool
  | .accept => (0, 0, 0, 0, false, false)
  | .reject => (1, 0, 0, 0, false, false)
  | .checkInputBit r b o => (2, r.1, 0, 0, b, o)
  | .branchExist q0 q1 => (3, q0, q1, 0, false, false)
  | .branchUniv q0 q1 => (4, q0, q1, 0, false, false)
  | .goto q => (5, q, 0, 0, false, false)
  | .branchZero r q0 q1 => (6, r.1, q0, q1, false, false)
  | .branchOdd r q0 q1 => (7, r.1, q0, q1, false, false)
  | .setConst d v q => (8, d.1, v, q, false, false)
  | .copy d s q => (9, d.1, s.1, q, false, false)
  | .loadLen d q => (10, d.1, q, 0, false, false)
  | .shlBit d b q => (11, d.1, q, 0, b, false)
  | .shr d q => (12, d.1, q, 0, false, false)
  | .inc d q => (13, d.1, q, 0, true, false)
  | .dec d q => (13, d.1, q, 0, false, false)

private instance instCountableRuzzoInstr (R : ℕ) :
    Countable (PNP.Ruzzo81UniformCircuitCore.Instr R) := by
  refine Function.Injective.countable (f := encRuzzoInstr R) ?_
  intro a b h
  rcases a with _ | _ | ⟨⟨r1, hr1⟩, b1, o1⟩ | ⟨q1, p1⟩ | ⟨q1, p1⟩ | ⟨q1⟩ | ⟨⟨r1, hr1⟩, q1, p1⟩ |
      ⟨⟨r1, hr1⟩, q1, p1⟩ | ⟨⟨d1, hd1⟩, v1, q1⟩ | ⟨⟨d1, hd1⟩, ⟨s1, hs1⟩, q1⟩ | ⟨⟨d1, hd1⟩, q1⟩ |
      ⟨⟨d1, hd1⟩, b1, q1⟩ | ⟨⟨d1, hd1⟩, q1⟩ | ⟨⟨d1, hd1⟩, q1⟩ | ⟨⟨d1, hd1⟩, q1⟩ <;>
    rcases b with _ | _ | ⟨⟨r2, hr2⟩, b2, o2⟩ | ⟨q2, p2⟩ | ⟨q2, p2⟩ | ⟨q2⟩ | ⟨⟨r2, hr2⟩, q2, p2⟩ |
      ⟨⟨r2, hr2⟩, q2, p2⟩ | ⟨⟨d2, hd2⟩, v2, q2⟩ | ⟨⟨d2, hd2⟩, ⟨s2, hs2⟩, q2⟩ | ⟨⟨d2, hd2⟩, q2⟩ |
      ⟨⟨d2, hd2⟩, b2, q2⟩ | ⟨⟨d2, hd2⟩, q2⟩ | ⟨⟨d2, hd2⟩, q2⟩ | ⟨⟨d2, hd2⟩, q2⟩ <;>
    simp [encRuzzoInstr] at h <;> try rfl
  all_goals
    repeat (rcases h with ⟨h1, h⟩; try subst h1)
    try subst h
    rfl

instance instCountableRuzzoATM : Countable PNP.Ruzzo81UniformCircuitCore.RuzzoATM := by
  have hinj : Function.Injective (fun M : PNP.Ruzzo81UniformCircuitCore.RuzzoATM =>
      (⟨M.numRegs, M.prog⟩ : Σ R : ℕ, List (PNP.Ruzzo81UniformCircuitCore.Instr R))) := by
    intro ⟨r1, p1⟩ ⟨r2, p2⟩ h; cases h; rfl
  exact Function.Injective.countable hinj

/-- **Countable Anti-Collapse for Ruzzo Uniform `NC` (`clocked_fl93_ruzzo_nc_anti_collapse`):**
There exists an explicit Boolean language outside `InClockedRuzzoNCk k` for every `k ≥ 1`. -/
theorem clocked_fl93_ruzzo_nc_anti_collapse :
    ∃ L : Word → Bool, ∀ k : ℕ, 1 ≤ k → ¬ InClockedRuzzoNCk k L := by
  obtain ⟨L, hL⟩ := exists_lang_not_in_countable_family
    (fun (p : ℕ × ℕ × ℕ × PNP.Ruzzo81UniformCircuitCore.RuzzoATM) (x : Word) =>
      let ⟨k, cT, dT, M⟩ := p
      M.eval x (cT * (PNP.Ruzzo81UniformCircuitCore.bitWidth x.length) ^ k + dT)
        (PNP.Ruzzo81UniformCircuitCore.initWordCfg M.numRegs))
  refine ⟨L, fun k hk hNC => ?_⟩
  have hAt : PNP.Ruzzo81UniformCircuitCore.InATISP
      (fun n => (PNP.Ruzzo81UniformCircuitCore.bitWidth n) ^ k)
      PNP.Ruzzo81UniformCircuitCore.bitWidth L := by
    by_cases hk1 : k = 1
    · subst hk1
      simpa [PNP.Ruzzo81UniformCircuitCore.InALOGTIME] using
        (PNP.UniformCircuitComplexityRuzzo81Atlas.ruzzo81_uniform_nc1_eq_alogtime L).2.1.mp hNC
    · exact (PNP.UniformCircuitComplexityRuzzo81Atlas.ruzzo81_uniform_nc_k_eq_atisp
        (by omega : 2 ≤ k) L).2.1.mp hNC
  obtain ⟨M, cT, dT, _, _, hdec⟩ := hAt
  exact hL (k, cT, dT, M) (fun x => (hdec x).2.2)

/-- Non-vacuity witness: constant `false` and constant `true` inhabit `InClockedNC 0 1`, and
`parity` (`List.foldl bne false`) inhabits `InClockedATISP (fun n => n + 2) (fun _ => 1)`. -/
theorem clocked_fl93_atisp_nc_inhabited :
    InClockedNC 0 1 (fun _ => false) ∧
    InClockedNC 0 1 (fun _ => true) ∧
    InClockedATISP (fun n => n + 2) (fun _ => 1) (fun x => x.foldl bne false) := by
  have hConst : ∀ b : Bool, InClockedNC 0 1 (fun _ => b) := fun b => by
    let M : ClockedTapeATM :=
      { q := 0
        γ := 0
        tm :=
          { mode := fun _ => if b then .acc else .rej
            start := 0
            blank := 0
            delta := fun _ _ _ => [] } }
    refine ⟨M, fun x => ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · apply (M.tm.toATM x).haltsIn_mono_le (Nat.zero_le _)
      dsimp [M, PNP.CKSAlternatingTMCore.TapeATM.toATM, PNP.CKSAlternatingTMCore.ATM.HaltsIn]
      cases b <;> simp
    · intro n d hr
      cases hr with
      | refl =>
        rw [PNP.CKSAlternatingTMCore.TapeATM.init_size, Nat.one_mul]
        have := logLen_ge_two x.length; omega
      | step ha =>
        dsimp [M, PNP.CKSAlternatingTMCore.TapeATM.toATM,
          PNP.CKSAlternatingTMCore.Mode.IsActive] at ha
        cases b <;> simp at ha
    · have hpos : 1 * (logLen x.length) ^ 0 = 1 := by simp
      rw [hpos]
      cases b <;> rfl
  -- Deterministic 4-state `TapeATM` computing `x.foldl bne false` in `|x| + 1` steps & `1` work cell:
  -- states `0` (even parity, active), `1` (odd parity, active), `2` (acc), `3` (rej).
  let Mpar : ClockedTapeATM :=
    { q := 3
      γ := 0
      tm :=
        { mode := fun s =>
            if s.val = 2 then .acc else if s.val = 3 then .rej else .exist
          start := ⟨0, by decide⟩
          blank := 0
          delta := fun s a _ =>
            if s.val = 0 then
              match a with
              | none => [(⟨3, by decide⟩, 0, .stay, .stay)]
              | some false => [(⟨0, by decide⟩, 0, .right, .stay)]
              | some true => [(⟨1, by decide⟩, 0, .right, .stay)]
            else if s.val = 1 then
              match a with
              | none => [(⟨2, by decide⟩, 0, .stay, .stay)]
              | some false => [(⟨1, by decide⟩, 0, .right, .stay)]
              | some true => [(⟨0, by decide⟩, 0, .right, .stay)]
            else [] } }
  refine ⟨hConst false, hConst true, Mpar, fun x => ?_⟩
  have hrun : ∀ (k : ℕ) (hk : k ≤ x.length) (par : Bool) (tape : List (Fin 1)),
      tape.length ≤ 1 →
      let st : Fin 4 := if par then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let cfg : PNP.CKSAlternatingTMCore.TCfg (Fin 4) (Fin 1) := ⟨st, k, 0, tape⟩
      let rem := x.length - k + 1
      (Mpar.tm.toATM x).HaltsIn rem cfg ∧
      (Mpar.tm.toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size 1 cfg ∧
      (Mpar.tm.toATM x).eval rem cfg = (x.drop k).foldl bne par := by
    intro k
    induction hrem : x.length - k generalizing k with
    | zero =>
      intro hk par tape htl
      have hkeq : k = x.length := by omega
      subst hkeq
      have hnone : x[x.length]? = none := List.getElem?_eq_none (le_refl _)
      let st : Fin 4 := if par then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let stDone : Fin 4 := if par then ⟨2, by decide⟩ else ⟨3, by decide⟩
      have hnext : (Mpar.tm.toATM x).next ⟨st, x.length, 0, tape⟩ =
          [⟨stDone, x.length, 0, PNP.CKSAlternatingTMCore.writeAt 0 tape 0 0⟩] := by
        cases par <;>
          simp [st, stDone, Mpar, PNP.CKSAlternatingTMCore.TapeATM.toATM, hnone,
            PNP.CKSAlternatingTMCore.TapeATM.applyTr, PNP.CKSAlternatingTMCore.Dir.move]
      refine ⟨?_, ?_, ?_⟩
      · unfold PNP.CKSAlternatingTMCore.ATM.HaltsIn
        right; right; intro d hd; rw [hnext, List.mem_singleton] at hd; subst hd
        unfold PNP.CKSAlternatingTMCore.ATM.HaltsIn
        cases par <;> simp [stDone, Mpar, PNP.CKSAlternatingTMCore.TapeATM.toATM]
      · intro n d hr
        cases hr with
        | refl => simp [PNP.CKSAlternatingTMCore.TCfg.size]; omega
        | @step _ mid _ _ _ hmid hrest =>
          rw [hnext, List.mem_singleton] at hmid; subst hmid
          cases hrest with
          | refl =>
            simp [PNP.CKSAlternatingTMCore.TCfg.size,
              PNP.CKSAlternatingTMCore.writeAt_length]; omega
          | step ha2 =>
            cases par <;>
              simp [stDone, Mpar, PNP.CKSAlternatingTMCore.TapeATM.toATM,
                PNP.CKSAlternatingTMCore.Mode.IsActive] at ha2
      · cases par <;>
          simp [st, PNP.CKSAlternatingTMCore.ATM.eval, Mpar,
            PNP.CKSAlternatingTMCore.TapeATM.toATM, hnone,
            PNP.CKSAlternatingTMCore.TapeATM.applyTr]
    | succ m ih =>
      intro hk par tape htl
      have hlt : k < x.length := by omega
      have hsome : x[k]? = some (x[k]'hlt) := List.getElem?_eq_getElem hlt
      let par' := bne par (x[k]'hlt)
      let st : Fin 4 := if par then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let st' : Fin 4 := if par' then ⟨1, by decide⟩ else ⟨0, by decide⟩
      let tape' := PNP.CKSAlternatingTMCore.writeAt (0 : Fin 1) tape 0 0
      have htl' : tape'.length ≤ 1 := by
        simp [tape', PNP.CKSAlternatingTMCore.writeAt_length]; omega
      have hnext : (Mpar.tm.toATM x).next ⟨st, k, 0, tape⟩ = [⟨st', k + 1, 0, tape'⟩] := by
        cases par <;> cases hxk : x[k]'hlt <;>
          simp [st, st', par', tape', Mpar, PNP.CKSAlternatingTMCore.TapeATM.toATM, hsome, hxk,
            PNP.CKSAlternatingTMCore.TapeATM.applyTr, PNP.CKSAlternatingTMCore.Dir.move,
            Nat.min_eq_right (Nat.succ_le_of_lt hlt)]
      obtain ⟨hH, hB, hE⟩ := ih (k := k + 1) (by omega) (by omega) par' tape' htl'
      have hdrop : (x.drop k).foldl bne par = (x.drop (k + 1)).foldl bne par' := by
        rw [List.drop_eq_getElem_cons hlt, List.foldl_cons]
      refine ⟨?_, ?_, ?_⟩
      · change (Mpar.tm.toATM x).HaltsIn ((m + 1) + 1) ⟨st, k, 0, tape⟩
        unfold PNP.CKSAlternatingTMCore.ATM.HaltsIn
        right; right; intro d hd; rw [hnext, List.mem_singleton] at hd; subst hd; exact hH
      · intro n d hr
        cases hr with
        | refl => simp [PNP.CKSAlternatingTMCore.TCfg.size]; omega
        | @step _ mid _ n' _ hmid hrest =>
          rw [hnext, List.mem_singleton] at hmid; subst hmid
          exact hB n' d hrest
      · change (Mpar.tm.toATM x).eval ((m + 1) + 1) ⟨st, k, 0, tape⟩ = _
        have hm : (Mpar.tm.toATM x).mode ⟨st, k, 0, tape⟩ = .exist := by
          cases par <;> rfl
        rw [PNP.CKSAlternatingTMCore.ATM.eval, hm, hnext]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        rw [hE, hdrop]
  obtain ⟨hH, hB, hE⟩ := hrun 0 (Nat.zero_le _) false [] (Nat.zero_le _)
  simp only [Nat.sub_zero, List.drop_zero, Bool.false_eq_true, ↓reduceIte] at hH hB hE
  change (Mpar.tm.toATM x).HaltsIn (x.length + 1) Mpar.tm.init at hH
  change (Mpar.tm.toATM x).SpaceBound _ 1 Mpar.tm.init at hB
  change (Mpar.tm.toATM x).eval (x.length + 1) Mpar.tm.init = x.foldl bne false at hE
  have hH2 := (Mpar.tm.toATM x).haltsIn_mono_le (by omega : x.length + 1 ≤ x.length + 2) hH
  have hE2 : (Mpar.tm.toATM x).eval (x.length + 2) Mpar.tm.init = x.foldl bne false := by
    apply Bool.eq_iff_iff.mpr
    rw [← (Mpar.tm.toATM x).accepts_iff_eval_of_haltsIn hH2,
      (Mpar.tm.toATM x).accepts_iff_eval_of_haltsIn hH]
    exact Bool.eq_iff_iff.mp hE
  exact ⟨hH2, hB, hE2⟩

end ClockedATISPAndNC
/-! ## Section 2B: Track-Encoded Register Machine Compiler to `SHL65.OfflineSpaceTM` -/

section OfflineSpaceTMCompiler

/-- Canonical sparse LSB-first binary track encoding of a natural number `v : ℕ` at work-tape cell
`k : ℕ`: `none` when `v < 2 ^ k` (so `v = 0` is `none` on all cells), and `some (bit_k(v))` when
`2 ^ k ≤ v`. -/
def natBitAt (v k : ℕ) : Option Bool :=
  if v < 2 ^ k then none else some (decide ((v / 2 ^ k) % 2 = 1))

/-- Track bit-length of `v : ℕ` (`0` when `v = 0`, `Nat.log2 v + 1` when `0 < v`), equal to the
exact first cell index `k` where `natBitAt v k = none`. -/
def natTrackLen (v : ℕ) : ℕ :=
  if v = 0 then 0 else Nat.log2 v + 1

/-- Zero has `none` on every binary track cell. -/
@[simp] theorem natBitAt_zero (k : ℕ) : natBitAt 0 k = none := by
  simp [natBitAt]

/-- Track cell `0` is `none` if and only if the encoded value is `0`. -/
theorem natBitAt_zero_cell_eq_none_iff (v : ℕ) : natBitAt v 0 = none ↔ v = 0 := by
  simp only [natBitAt, pow_zero]
  constructor
  · intro h; split_ifs at h with hlt; omega
  · rintro rfl; simp

/-- Every natural number `v` is strictly bounded by `2 ^ natTrackLen v`. -/
theorem two_pow_natTrackLen_gt (v : ℕ) : v < 2 ^ natTrackLen v := by
  unfold natTrackLen
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]; exact Nat.lt_log2_self

/-- Every positive natural number `v` is at least `2 ^ (natTrackLen v - 1)`. -/
theorem le_two_pow_pred_natTrackLen {v : ℕ} (hv : 0 < v) :
    2 ^ (natTrackLen v - 1) ≤ v := by
  have hne : v ≠ 0 := by omega
  unfold natTrackLen
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact (Nat.le_log2 hne).1 (le_refl _)

/-- Track cell `k` of `v` is `none` if and only if `natTrackLen v ≤ k`. -/
theorem natBitAt_eq_none_iff (v k : ℕ) : natBitAt v k = none ↔ natTrackLen v ≤ k := by
  simp only [natBitAt]
  constructor
  · intro h
    split_ifs at h with hlt
    by_cases hv : v = 0
    · subst hv; simp [natTrackLen]
    · have hne : v ≠ 0 := hv
      unfold natTrackLen; simp only [hne, ↓reduceIte]
      have hk : Nat.log2 v < k := (Nat.log2_lt hne).2 hlt
      omega
  · intro hk
    have hlt : v < 2 ^ k :=
      lt_of_lt_of_le (two_pow_natTrackLen_gt v) (Nat.pow_le_pow_right (by decide) hk)
    simp [hlt]

/-- Every positive integer factors uniquely as `2 ^ k₀ * (2 * q + 1)`. -/
theorem exists_two_pow_mul_odd (v : ℕ) (hv : 0 < v) :
    ∃ k₀ q : ℕ, v = 2 ^ k₀ * (2 * q + 1) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases hodd : v % 2 = 1
    · exact ⟨0, v / 2, by simp; omega⟩
    · have hv2_pos : 0 < v / 2 := by omega
      have hv2_lt : v / 2 < v := Nat.div_lt_self hv (by decide)
      obtain ⟨k₀, q, hq⟩ := ih (v / 2) hv2_lt hv2_pos
      refine ⟨k₀ + 1, q, ?_⟩
      have hdiv : v = 2 * (v / 2) := by omega
      rw [hdiv, hq, pow_succ']; ring

/-- Exact cell-by-cell relationship between `u = 2 ^ k₀ * (2 * q + 1)` and `w = u - 1` under
`natBitAt`, simultaneously governing both `inc` (`w ↦ u`) and `dec` (`u ↦ w`). -/
theorem natBitAt_odd_mul_two_pow (k₀ q : ℕ) :
    let u := 2 ^ k₀ * (2 * q + 1)
    let w := u - 1
    k₀ < natTrackLen u ∧
    (∀ j < k₀, natBitAt u j = some false ∧ natBitAt w j = some true) ∧
    natBitAt u k₀ = some true ∧
    natBitAt w k₀ = (if q = 0 then none else some false) ∧
    (natBitAt u (k₀ + 1) = none ↔ q = 0) ∧
    (∀ j, k₀ < j → natBitAt u j = natBitAt w j) := by
  dsimp only
  set u := 2 ^ k₀ * (2 * q + 1) with hu_def
  set w := u - 1 with hw_def
  have hk_pos : 1 ≤ 2 ^ k₀ := Nat.one_le_two_pow
  have hu_ge : 2 ^ k₀ ≤ u := by
    rw [hu_def]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hw_add : w + 1 = u := Nat.sub_add_cancel (by omega)
  have hw_eq : w = 2 ^ k₀ * (2 * q) + (2 ^ k₀ - 1) := by
    have : 2 ^ k₀ * (2 * q + 1) = 2 ^ k₀ * (2 * q) + 2 ^ k₀ := by ring
    omega
  have hk_lt_len : k₀ < natTrackLen u := by
    by_contra hle
    have hnone := (natBitAt_eq_none_iff u k₀).mpr (by omega)
    simp only [natBitAt, show ¬ (u < 2 ^ k₀) by omega, ↓reduceIte, reduceCtorEq] at hnone
  refine ⟨hk_lt_len, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj
    have hpow : 2 ^ k₀ = 2 ^ j * (2 * 2 ^ d) := by
      rw [hd, Nat.add_assoc, pow_add, pow_add, pow_one]; ring
    have hj_pos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hu_not : ¬ (u < 2 ^ j) := by
      have : 2 ^ j ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by decide) (le_of_lt hj); omega
    have hu_div : u / 2 ^ j = 2 * (2 ^ d * (2 * q + 1)) := by
      have hmul : u = 2 ^ j * (2 * (2 ^ d * (2 * q + 1))) := by rw [hu_def, hpow]; ring
      rw [hmul, Nat.mul_div_right _ hj_pos]
    have hw_ge : 2 ^ j ≤ w := by
      have h2j : 2 * 2 ^ j ≤ 2 ^ k₀ := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
        rwa [pow_succ'] at this
      omega
    have hw_div : w / 2 ^ j = 2 * (2 ^ d * (2 * q) + (2 ^ d - 1)) + 1 := by
      have hmul : w = 2 ^ j * (2 * (2 ^ d * (2 * q) + (2 ^ d - 1)) + 1) + (2 ^ j - 1) := by
        have hstep : w + 1 = 2 ^ j * (2 * (2 ^ d * (2 * q) + (2 ^ d - 1)) + 1) + 2 ^ j := by
          rw [hw_add, hu_def, hpow]
          have h2d : 2 * (2 ^ d * (2 * q) + (2 ^ d - 1)) + 1 + 1 = (2 * 2 ^ d) * (2 * q + 1) := by
            have : 2 * 2 ^ d * (2 * q + 1) = 2 * (2 ^ d * (2 * q)) + 2 * 2 ^ d := by ring
            omega
          calc 2 ^ j * (2 * 2 ^ d) * (2 * q + 1)
              = 2 ^ j * ((2 * 2 ^ d) * (2 * q + 1)) := by ring
            _ = 2 ^ j * (2 * (2 ^ d * (2 * q) + (2 ^ d - 1)) + 1 + 1) := by rw [h2d]
            _ = 2 ^ j * (2 * (2 ^ d * (2 * q) + (2 ^ d - 1)) + 1) + 2 ^ j := by ring
        omega
      rw [hmul, Nat.mul_add_div hj_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    exact ⟨by simp [natBitAt, hu_not, hu_div],
      by simp [natBitAt, show ¬ (w < 2 ^ j) by omega, hw_div]⟩
  · have hdiv : u / 2 ^ k₀ = 2 * q + 1 := by rw [hu_def]; exact Nat.mul_div_right _ hk_pos
    simp [natBitAt, show ¬ (u < 2 ^ k₀) by omega, hdiv]
  · by_cases hq : q = 0
    · subst hq; simp [natBitAt, show w < 2 ^ k₀ by omega]
    · have hw_not : ¬ (w < 2 ^ k₀) := by
        have : 2 ^ k₀ * 2 ≤ 2 ^ k₀ * (2 * q) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hdiv : w / 2 ^ k₀ = 2 * q := by
        rw [hw_eq, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      simp [hq, natBitAt, hw_not, hdiv]
  · simp only [natBitAt, pow_succ']
    by_cases hq : q = 0
    · subst hq
      have hlt : u < 2 * 2 ^ k₀ := by
        have : u = 2 ^ k₀ := by rw [hu_def]; ring
        omega
      simp [hlt]
    · have hge : ¬ (u < 2 * 2 ^ k₀) := by
        have : 2 ^ k₀ * 3 ≤ 2 ^ k₀ * (2 * q + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      simp [hq, hge]
  · intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj
    have hpow : 2 ^ j = 2 ^ k₀ * 2 ^ (d + 1) := by
      rw [show j = k₀ + (d + 1) by omega, pow_add]
    have hdiv_u : u / 2 ^ j = (2 * q + 1) / 2 ^ (d + 1) := by
      rw [hu_def, hpow, Nat.mul_div_mul_left _ _ hk_pos]
    have hdiv_w : w / 2 ^ j = (2 * q) / 2 ^ (d + 1) := by
      rw [hw_eq, hpow, ← Nat.div_div_eq_div_mul,
        show (2 ^ k₀ * (2 * q) + (2 ^ k₀ - 1)) / 2 ^ k₀ = 2 * q by
          rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]]
    have hdiv_eq : (2 * q + 1) / 2 ^ (d + 1) = (2 * q) / 2 ^ (d + 1) := by
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ (d + 1) = 2 * (m + 1) := by
        rw [pow_succ']; exact ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
      rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have : (2 * q + 1) / 2 = q := by omega
      have : (2 * q) / 2 = q := by omega
      simp_all
    have hlt_iff : (u < 2 ^ j) ↔ (w < 2 ^ j) := by
      constructor <;> intro h
      · omega
      · have : w / 2 ^ j = 0 := Nat.div_eq_of_lt h
        have hu0 : u / 2 ^ j = 0 := by rw [hdiv_u, hdiv_eq, ← hdiv_w, this]
        exact (Nat.div_eq_zero_iff.mp hu0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos j))
    simp only [natBitAt]
    by_cases hlt : u < 2 ^ j
    · simp [hlt, hlt_iff.mp hlt]
    · simp [hlt, show ¬ (w < 2 ^ j) from mt hlt_iff.mpr hlt, hdiv_u, hdiv_w, hdiv_eq]
/-- Flat register-machine instruction set over `R` natural-number registers and a two-way read-only
binary input tape (`SHL65OfflineSpaceTMCore.Dir`), compiling directly to a single finite
`SHL65OfflineSpaceTMCore.OfflineSpaceTM`. -/
inductive SRInstr (R : ℕ) : Type where
  | accept : SRInstr R
  | reject : SRInstr R
  | moveIn : PNP.SHL65OfflineSpaceTMCore.Dir → ℕ → SRInstr R
  | branchIn : ℕ → ℕ → ℕ → ℕ → SRInstr R
  | setZero : Fin R → ℕ → SRInstr R
  | inc : Fin R → ℕ → SRInstr R
  | decBranch : Fin R → ℕ → ℕ → SRInstr R
  deriving DecidableEq

/-- Instantaneous configuration of a flat `SRInstr` machine: `(pc, inPos, regs)`. -/
structure SRCfg (R : ℕ) : Type where
  -- Program counter.
  pc : ℕ
  -- Two-way read-only input head position in `[0, |w| + 1]`.
  inPos : ℕ
  -- Register file `Fin R → ℕ`.
  regs : Fin R → ℕ

/-- One-step outcome of an `SRInstr` program. -/
inductive SRStepOut (R : ℕ) : Type where
  | acc : SRStepOut R
  | rej : SRStepOut R
  | next : SRCfg R → SRStepOut R

/-- Execute one instruction of `prog : List (SRInstr R)` on input `w : List Bool`. -/
def srStep {R : ℕ} (prog : List (SRInstr R)) (w : List Bool) (c : SRCfg R) : SRStepOut R :=
  match prog[c.pc]? with
  | none => .rej
  | some ins =>
    match ins with
    | .accept => .acc
    | .reject => .rej
    | .moveIn d q =>
      .next ⟨q, PNP.SHL65OfflineSpaceTMCore.moveInput w.length c.inPos d, c.regs⟩
    | .branchIn qL q0 q1 qR =>
      let q := match PNP.SHL65OfflineSpaceTMCore.inputSymAt w c.inPos with
        | .leftEnd => qL
        | .sym false => q0
        | .sym true => q1
        | .rightEnd => qR
      .next ⟨q, c.inPos, c.regs⟩
    | .setZero r q =>
      .next ⟨q, c.inPos, Function.update c.regs r 0⟩
    | .inc r q =>
      .next ⟨q, c.inPos, Function.update c.regs r (c.regs r + 1)⟩
    | .decBranch r qZ qP =>
      if c.regs r = 0 then .next ⟨qZ, c.inPos, c.regs⟩
      else .next ⟨qP, c.inPos, Function.update c.regs r (c.regs r - 1)⟩

/-- Multi-step space-bounded execution `SRRunsTo prog w S t c₁ c₂`: from `c₁`, `prog` executes `t`
active transitions to `c₂` while keeping every register strictly below `2 ^ S` at every step. -/
inductive SRRunsTo {R : ℕ} (prog : List (SRInstr R)) (w : List Bool) (S : ℕ) :
    ℕ → SRCfg R → SRCfg R → Prop where
  | refl (c : SRCfg R) :
      c.inPos ≤ w.length + 1 → (∀ r, c.regs r < 2 ^ S) → SRRunsTo prog w S 0 c c
  | step {t : ℕ} {c₁ c₂ c₃ : SRCfg R} :
      c₁.inPos ≤ w.length + 1 →
      (∀ r, c₁.regs r < 2 ^ S) →
      srStep prog w c₁ = .next c₂ →
      SRRunsTo prog w S t c₂ c₃ →
      SRRunsTo prog w S (t + 1) c₁ c₃

/-- Transitivity of space-bounded multi-step `SRRunsTo` execution. -/
theorem SRRunsTo.trans {R : ℕ} {prog : List (SRInstr R)} {w : List Bool} {S t₁ t₂ : ℕ}
    {c₁ c₂ c₃ : SRCfg R} (h₁ : SRRunsTo prog w S t₁ c₁ c₂) (h₂ : SRRunsTo prog w S t₂ c₂ c₃) :
    SRRunsTo prog w S (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | @step t _ _ _ hin hsp hst _ ih =>
    rw [show t + 1 + t₂ = (t + t₂) + 1 by omega]
    exact .step hin hsp hst (ih h₂)

/-- Parallel-track work-tape alphabet `(isOrigin, trackBit)` for `R` natural-number registers. -/
abbrev TrackSym (R : ℕ) : Type := Bool × (Fin R → Option Bool)

/-- Canonical work-tape contents representing `regs : Fin R → ℕ`: cell `0` carries `isOrigin = true`
and cell `k` carries `natBitAt (regs r) k` on each track `r : Fin R`. -/
def encodeRegs {R : ℕ} (regs : Fin R → ℕ) (k : ℕ) : TrackSym R :=
  (k == 0, fun r => natBitAt (regs r) k)

/-- Overwrite only track `r` of a work-tape symbol, preserving `isOrigin` and all other tracks. -/
def writeTrack {R : ℕ} (sym : TrackSym R) (r : Fin R) (v : Option Bool) : TrackSym R :=
  (sym.1, Function.update sym.2 r v)

/-- Sub-phases for multi-cell binary-track operations in `srToOfflineTM`. -/
inductive SRWorkPhase (R : ℕ) (P : ℕ) : Type where
  | retZero : Fin (P + 1) → SRWorkPhase R P
  | zeroSweep : Fin R → Fin (P + 1) → SRWorkPhase R P
  | incCarry : Fin R → Fin (P + 1) → SRWorkPhase R P
  | decFind : Fin R → Fin (P + 1) → SRWorkPhase R P
  | decPeek : Fin R → Fin (P + 1) → SRWorkPhase R P
  | decWrite : Fin R → Bool → Fin (P + 1) → SRWorkPhase R P
  | decFill : Fin R → Fin (P + 1) → SRWorkPhase R P
  deriving DecidableEq

/-- Control states of `srToOfflineTM`. -/
inductive SRTMState (R P : ℕ) : Type where
  | start : SRTMState R P
  | accept : SRTMState R P
  | reject : SRTMState R P
  | disp : Fin (P + 1) → SRTMState R P
  | work : SRWorkPhase R P → SRTMState R P
  deriving DecidableEq

private instance instFintypeSRWorkPhase (R P : ℕ) : Fintype (SRWorkPhase R P) := by
  let SumT := Fin (P + 1) ⊕ (Fin 5 × Fin R × Fin (P + 1)) ⊕ (Fin R × Bool × Fin (P + 1))
  let e : SRWorkPhase R P ≃ SumT :=
    { toFun
        | .retZero q => .inl q
        | .zeroSweep r q => .inr (.inl (0, r, q))
        | .incCarry r q => .inr (.inl (1, r, q))
        | .decFind r q => .inr (.inl (2, r, q))
        | .decPeek r q => .inr (.inl (3, r, q))
        | .decFill r q => .inr (.inl (4, r, q))
        | .decWrite r b q => .inr (.inr (r, b, q))
      invFun
        | .inl q => .retZero q
        | .inr (.inl (⟨0, _⟩, r, q)) => .zeroSweep r q
        | .inr (.inl (⟨1, _⟩, r, q)) => .incCarry r q
        | .inr (.inl (⟨2, _⟩, r, q)) => .decFind r q
        | .inr (.inl (⟨3, _⟩, r, q)) => .decPeek r q
        | .inr (.inl (⟨4, _⟩, r, q)) => .decFill r q
        | .inr (.inr (r, b, q)) => .decWrite r b q
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun y => by
        rcases y with q | ⟨i, r, q⟩ | ⟨r, b, q⟩
        · rfl
        · fin_cases i <;> rfl
        · rfl }
  exact Fintype.ofEquiv SumT e.symm

private instance instFintypeSRTMState (R P : ℕ) : Fintype (SRTMState R P) := by
  let SumS := Fin 3 ⊕ Fin (P + 1) ⊕ SRWorkPhase R P
  let e : SRTMState R P ≃ SumS :=
    { toFun
        | .start => .inl 0
        | .accept => .inl 1
        | .reject => .inl 2
        | .disp q => .inr (.inl q)
        | .work ph => .inr (.inr ph)
      invFun
        | .inl ⟨0, _⟩ => .start
        | .inl ⟨1, _⟩ => .accept
        | .inl ⟨2, _⟩ => .reject
        | .inr (.inl q) => .disp q
        | .inr (.inr ph) => .work ph
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun y => by
        rcases y with i | q | ph
        · fin_cases i <;> rfl
        · rfl
        · rfl }
  exact Fintype.ofEquiv SumS e.symm

/-- Clamp an arbitrary `ℕ` jump target into `Fin (P + 1)` (`≥ P` maps to out-of-bounds `P`). -/
def clampPC (P q : ℕ) : Fin (P + 1) :=
  if h : q < P then ⟨q, Nat.lt_succ_of_lt h⟩ else ⟨P, Nat.lt_succ_self P⟩

/-- Compile any flat `SRInstr R` program into an algebraic-state `SHL65OfflineSpaceTMCore.OfflineSpaceTM`
over `Bool` input and `TrackSym R` work tape. -/
def srToOfflineTM {R : ℕ} (prog : List (SRInstr R)) :
    PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool
      (SRTMState R prog.length) (TrackSym R) where
  start := .start
  accept := .accept
  reject := .reject
  blank := (false, fun _ => none)
  accept_ne_reject := nofun
  step st inSym wSym :=
    let P := prog.length
    match st with
    | .start => (.disp (clampPC P 0), .stay, (true, fun _ => none), .stay)
    | .accept => (.accept, .stay, wSym, .stay)
    | .reject => (.reject, .stay, wSym, .stay)
    | .disp q =>
      if hq : q.val < P then
        match prog[q.val]'hq with
        | .accept => (.accept, .stay, wSym, .stay)
        | .reject => (.reject, .stay, wSym, .stay)
        | .moveIn d nxt => (.disp (clampPC P nxt), d, wSym, .stay)
        | .branchIn qL q0 q1 qR =>
          let tgt := match inSym with
            | .leftEnd => qL
            | .sym false => q0
            | .sym true => q1
            | .rightEnd => qR
          (.disp (clampPC P tgt), .stay, wSym, .stay)
        | .setZero r nxt => (.work (.zeroSweep r (clampPC P nxt)), .stay, wSym, .stay)
        | .inc r nxt => (.work (.incCarry r (clampPC P nxt)), .stay, wSym, .stay)
        | .decBranch r qZ qP =>
          if wSym.2 r == none then (.disp (clampPC P qZ), .stay, wSym, .stay)
          else (.work (.decFind r (clampPC P qP)), .stay, wSym, .stay)
      else (.reject, .stay, wSym, .stay)
    | .work ph =>
      match ph with
      | .retZero nxt =>
        if wSym.1 then (.disp nxt, .stay, wSym, .stay)
        else (.work (.retZero nxt), .stay, wSym, .left)
      | .zeroSweep r nxt =>
        match wSym.2 r with
        | none => (.work (.retZero nxt), .stay, wSym, .stay)
        | some _ => (.work (.zeroSweep r nxt), .stay, writeTrack wSym r none, .right)
      | .incCarry r nxt =>
        match wSym.2 r with
        | some true => (.work (.incCarry r nxt), .stay, writeTrack wSym r (some false), .right)
        | _ => (.work (.retZero nxt), .stay, writeTrack wSym r (some true), .stay)
      | .decFind r nxt =>
        match wSym.2 r with
        | some false => (.work (.decFind r nxt), .stay, wSym, .right)
        | some true => (.work (.decPeek r nxt), .stay, wSym, .right)
        | none => (.reject, .stay, wSym, .stay)
      | .decPeek r nxt =>
        (.work (.decWrite r (wSym.2 r == none) nxt), .stay, wSym, .left)
      | .decWrite r isNone nxt =>
        let w' := writeTrack wSym r (if isNone then none else some false)
        if wSym.1 then (.disp nxt, .stay, w', .stay)
        else (.work (.decFill r nxt), .stay, w', .left)
      | .decFill r nxt =>
        let w' := writeTrack wSym r (some true)
        if wSym.1 then (.disp nxt, .stay, w', .stay)
        else (.work (.decFill r nxt), .stay, w', .left)
private theorem encodeRegs_origin {R : ℕ} (regs : Fin R → ℕ) (k : ℕ) :
    (encodeRegs regs k).1 = (k == 0) := rfl

private theorem encodeRegs_track {R : ℕ} (regs : Fin R → ℕ) (k : ℕ) (r : Fin R) :
    (encodeRegs regs k).2 r = natBitAt (regs r) k := rfl

private theorem stepCfg_nonhalt {α Q Γ : Type} [DecidableEq Q]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM α Q Γ) (w : List α)
    (cfg : PNP.SHL65OfflineSpaceTMCore.Cfg M) (hnh : ¬ M.isHalting cfg.state) :
    PNP.SHL65OfflineSpaceTMCore.stepCfg M w cfg =
      let res := M.step cfg.state (PNP.SHL65OfflineSpaceTMCore.inputSymAt w cfg.inPos)
        (cfg.tape cfg.workPos)
      { state := res.1
        inPos := PNP.SHL65OfflineSpaceTMCore.moveInput w.length cfg.inPos res.2.1
        workPos := PNP.SHL65OfflineSpaceTMCore.moveWork cfg.workPos res.2.2.2
        tape := Function.update cfg.tape cfg.workPos res.2.2.1 } := by
  simp [PNP.SHL65OfflineSpaceTMCore.stepCfg, hnh]

private def TMReachesIn {Q Γ : Type} [DecidableEq Q]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) (w : List Bool)
    (B T : ℕ) (c₁ c₂ : PNP.SHL65OfflineSpaceTMCore.Cfg M) : Prop :=
  ∃ t ≤ T,
    (PNP.SHL65OfflineSpaceTMCore.stepCfg M w)^[t] c₁ = c₂ ∧
    ∀ i < t, ((PNP.SHL65OfflineSpaceTMCore.stepCfg M w)^[i] c₁).workPos < B

private theorem TMReachesIn.refl {Q Γ : Type} [DecidableEq Q]
    {M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ} {w : List Bool} {B : ℕ}
    (c : PNP.SHL65OfflineSpaceTMCore.Cfg M) : TMReachesIn M w B 0 c c :=
  ⟨0, le_rfl, rfl, fun _ hi => by omega⟩

private theorem TMReachesIn.mono {Q Γ : Type} [DecidableEq Q]
    {M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ} {w : List Bool}
    {B B' T T' : ℕ} {c₁ c₂ : PNP.SHL65OfflineSpaceTMCore.Cfg M}
    (h : TMReachesIn M w B T c₁ c₂) (hB : B ≤ B') (hT : T ≤ T') :
    TMReachesIn M w B' T' c₁ c₂ := by
  obtain ⟨t, ht, heq, hpos⟩ := h
  exact ⟨t, le_trans ht hT, heq, fun i hi => lt_of_lt_of_le (hpos i hi) hB⟩

private theorem TMReachesIn.step {Q Γ : Type} [DecidableEq Q]
    {M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ} {w : List Bool}
    {B T : ℕ} {c₁ c₂ c₃ : PNP.SHL65OfflineSpaceTMCore.Cfg M}
    (hpos : c₁.workPos < B) (hst : PNP.SHL65OfflineSpaceTMCore.stepCfg M w c₁ = c₂)
    (hrest : TMReachesIn M w B T c₂ c₃) :
    TMReachesIn M w B (T + 1) c₁ c₃ := by
  obtain ⟨t, ht, heq, hB⟩ := hrest
  refine ⟨t + 1, Nat.add_le_add_right ht 1, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hst, heq]
  · intro i hi
    cases i with
    | zero => simpa using hpos
    | succ j => rw [Function.iterate_succ_apply, hst]; exact hB j (by omega)

private theorem TMReachesIn.trans {Q Γ : Type} [DecidableEq Q]
    {M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ} {w : List Bool}
    {B T₁ T₂ : ℕ} {c₁ c₂ c₃ : PNP.SHL65OfflineSpaceTMCore.Cfg M}
    (h₁ : TMReachesIn M w B T₁ c₁ c₂) (h₂ : TMReachesIn M w B T₂ c₂ c₃) :
    TMReachesIn M w B (T₁ + T₂) c₁ c₃ := by
  obtain ⟨t₁, ht₁, heq₁, hB₁⟩ := h₁
  obtain ⟨t₂, ht₂, heq₂, hB₂⟩ := h₂
  refine ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, ?_, ?_⟩
  · rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply, heq₁, heq₂]
  · intro i hi
    by_cases hlt : i < t₁
    · exact hB₁ i hlt
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t₁ ≤ i)
      rw [Nat.add_comm t₁ j, Function.iterate_add_apply, heq₁]
      exact hB₂ j (by omega)

private theorem update_self_eq {α β : Type} [DecidableEq α] (f : α → β) (a : α) :
    Function.update f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [Function.update, h]

private theorem retZero_reaches {R : ℕ} (prog : List (SRInstr R)) (w : List Bool)
    (nxt : Fin (prog.length + 1)) (inPos : ℕ) (tape : ℕ → TrackSym R)
    (horig : ∀ k, (tape k).1 = (k == 0)) :
    ∀ k : ℕ,
      TMReachesIn (srToOfflineTM prog) w (k + 1) (k + 1)
        ⟨.work (.retZero nxt), inPos, k, tape⟩
        ⟨.disp nxt, inPos, 0, tape⟩
  | 0 => by
    refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
    rw [stepCfg_nonhalt _ _ _ (by simp [PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting,
      srToOfflineTM])]
    have h0 : (tape 0).1 = true := by simpa using horig 0
    simp [srToOfflineTM, h0, PNP.SHL65OfflineSpaceTMCore.moveInput,
      PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
  | k + 1 => by
    refine (TMReachesIn.step (by dsimp only; omega) ?_
      ((retZero_reaches prog w nxt inPos tape horig k).mono (by omega) le_rfl))
    rw [stepCfg_nonhalt _ _ _ (by simp [PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting,
      srToOfflineTM])]
    have hk : (tape (k + 1)).1 = false := by simpa using horig (k + 1)
    simp [srToOfflineTM, hk, PNP.SHL65OfflineSpaceTMCore.moveInput,
      PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]

private theorem srStep_reaches_next {R : ℕ} (prog : List (SRInstr R)) (w : List Bool)
    {S : ℕ} {c₁ c₂ : SRCfg R}
    (hsp₁ : ∀ r, c₁.regs r < 2 ^ S) (hsp₂ : ∀ r, c₂.regs r < 2 ^ S)
    (hst : srStep prog w c₁ = .next c₂) :
    TMReachesIn (srToOfflineTM prog) w (S + 1) (2 * S + 5)
      ⟨.disp (clampPC prog.length c₁.pc), c₁.inPos, 0, encodeRegs c₁.regs⟩
      ⟨.disp (clampPC prog.length c₂.pc), c₂.inPos, 0, encodeRegs c₂.regs⟩ := by
  let M := srToOfflineTM prog
  unfold srStep at hst
  cases hpc_opt : prog[c₁.pc]? with
  | none => rw [hpc_opt] at hst; cases hst
  | some ins =>
    rw [hpc_opt] at hst
    have hpc : c₁.pc < prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hpc_opt; cases hpc_opt
    have hclamp : clampPC prog.length c₁.pc = ⟨c₁.pc, Nat.lt_succ_of_lt hpc⟩ := by
      simp [clampPC, hpc]
    have hins : prog[c₁.pc]'hpc = ins :=
      Option.some.inj ((List.getElem?_eq_getElem hpc).symm.trans hpc_opt)
    have hnh_disp : ∀ q : Fin (prog.length + 1), ¬ M.isHalting (.disp q) := fun q => by
      simp [M, PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting, srToOfflineTM]
    have hnh_work : ∀ ph : SRWorkPhase R prog.length, ¬ M.isHalting (.work ph) := fun ph => by
      simp [M, PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting, srToOfflineTM]
    cases ins with
    | accept => cases hst
    | reject => cases hst
    | moveIn d nxt =>
      cases hst
      refine (TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)).mono le_rfl
        (by omega)
      rw [stepCfg_nonhalt _ _ _ (hnh_disp _)]
      simp [M, srToOfflineTM, hclamp, hpc, hins, PNP.SHL65OfflineSpaceTMCore.moveWork,
        update_self_eq]
    | branchIn qL q0 q1 qR =>
      cases hst
      refine (TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)).mono le_rfl
        (by omega)
      rw [stepCfg_nonhalt _ _ _ (hnh_disp _)]
      simp [M, srToOfflineTM, hclamp, hpc, hins, PNP.SHL65OfflineSpaceTMCore.moveInput,
        PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
    | setZero r nxt =>
      cases hst
      let nxtC := clampPC prog.length nxt
      have hLS : natTrackLen (c₁.regs r) ≤ S := by
        by_contra hgt
        have hpos_r : 0 < c₁.regs r := by
          by_contra hz
          simp [natTrackLen, show c₁.regs r = 0 by omega] at hgt
        have hge := le_two_pow_pred_natTrackLen hpos_r
        have hpow : 2 ^ S ≤ 2 ^ (natTrackLen (c₁.regs r) - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have := hsp₁ r; omega
      set L := natTrackLen (c₁.regs r) with hL_def
      let tapeAt (j : ℕ) : ℕ → TrackSym R := fun k =>
        if k < j then writeTrack (encodeRegs c₁.regs k) r none else encodeRegs c₁.regs k
      have hsweep : ∀ d j : ℕ, j + d = L →
          TMReachesIn M w (S + 1) (d + 1)
            ⟨.work (.zeroSweep r nxtC), c₁.inPos, j, tapeAt j⟩
            ⟨.work (.retZero nxtC), c₁.inPos, L, tapeAt L⟩ := by
        intro d; induction d with
        | zero =>
          intro j hj
          have hjeq : j = L := by omega
          rw [hjeq]
          refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
          rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
          have hnone : (tapeAt L L).2 r = none := by
            have hn : natBitAt (c₁.regs r) L = none :=
              (natBitAt_eq_none_iff _ _).mpr (by rw [← hL_def])
            simp [tapeAt, encodeRegs_track, hn]
          simp [M, srToOfflineTM, hnone, PNP.SHL65OfflineSpaceTMCore.moveInput,
            PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
        | succ d ih =>
          intro j hj; have hjlt : j < L := by omega
          obtain ⟨b, hb⟩ : ∃ b, natBitAt (c₁.regs r) j = some b := by
            cases h : natBitAt (c₁.regs r) j with
            | none => exfalso; have := (natBitAt_eq_none_iff _ _).mp h; omega
            | some b => exact ⟨b, rfl⟩
          refine TMReachesIn.step (by dsimp only; omega) ?_ (ih (j + 1) (by omega))
          rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
          have hcur : (tapeAt j j).2 r = some b := by simp [tapeAt, encodeRegs_track, hb]
          have htape : Function.update (tapeAt j) j (writeTrack (tapeAt j j) r none) =
              tapeAt (j + 1) := by
            funext k; by_cases hk : k = j
            · subst hk; simp [tapeAt]
            · by_cases hlt : k < j
              · simp [Function.update, hk, tapeAt, hlt, show k < j + 1 by omega]
              · simp [Function.update, hk, tapeAt, hlt, show ¬ (k < j + 1) by omega]
          simp [M, srToOfflineTM, hcur, htape, PNP.SHL65OfflineSpaceTMCore.moveInput,
            PNP.SHL65OfflineSpaceTMCore.moveWork]
      have htapeL : tapeAt L = encodeRegs (Function.update c₁.regs r 0) := by
        funext k; apply Prod.ext
        · by_cases hk : k < L <;> simp [tapeAt, hk, writeTrack, encodeRegs]
        · funext r'; by_cases hr : r' = r
          · subst hr; by_cases hk : k < L
            · simp [tapeAt, hk, writeTrack, encodeRegs]
            · have hn : natBitAt (c₁.regs r') k = none :=
                (natBitAt_eq_none_iff _ _).mpr (by omega)
              simp [tapeAt, hk, encodeRegs, hn]
          · by_cases hk : k < L <;> simp [tapeAt, hk, writeTrack, encodeRegs, Function.update, hr]
      have h1 : TMReachesIn M w (S + 1) 1
          ⟨.disp (clampPC prog.length c₁.pc), c₁.inPos, 0, encodeRegs c₁.regs⟩
          ⟨.work (.zeroSweep r nxtC), c₁.inPos, 0, tapeAt 0⟩ := by
        refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
        rw [stepCfg_nonhalt _ _ _ (hnh_disp _)]
        have ht0 : encodeRegs c₁.regs = tapeAt 0 := by funext k; simp [tapeAt]
        simp [M, nxtC, srToOfflineTM, hclamp, hpc, hins, PNP.SHL65OfflineSpaceTMCore.moveInput,
          PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq, ← ht0]
      have h2 := hsweep L 0 (Nat.zero_add L); rw [htapeL] at h2
      have h3 := (retZero_reaches prog w nxtC c₁.inPos
        (encodeRegs (Function.update c₁.regs r 0)) (fun _ => rfl) L).mono
        (Nat.add_le_add_right hLS 1) le_rfl
      exact ((h1.trans h2).trans h3).mono le_rfl (by omega)
    | inc r nxt =>
      cases hst
      let nxtC := clampPC prog.length nxt
      have hu_lt : c₁.regs r + 1 < 2 ^ S := by simpa using hsp₂ r
      have hu_len : natTrackLen (c₁.regs r + 1) ≤ S := by
        by_contra hgt
        have hpos1 : 0 < c₁.regs r + 1 := by omega
        have hge := le_two_pow_pred_natTrackLen hpos1
        have hpow : 2 ^ S ≤ 2 ^ (natTrackLen (c₁.regs r + 1) - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      set u := c₁.regs r + 1 with hu_def
      obtain ⟨k₀, q, hu_eq⟩ := exists_two_pow_mul_odd u (by omega)
      have hb_props := natBitAt_odd_mul_two_pow k₀ q
      dsimp only at hb_props
      obtain ⟨hk_lt_len, hlow, huk₀, hwk₀, _, hhigh⟩ := hb_props
      rw [← hu_eq] at hk_lt_len
      have hkS : k₀ < S := by omega
      have hw_eq : 2 ^ k₀ * (2 * q + 1) - 1 = c₁.regs r := by omega
      let tapeAt (j : ℕ) : ℕ → TrackSym R := fun k =>
        if k < j then writeTrack (encodeRegs c₁.regs k) r (some false) else encodeRegs c₁.regs k
      have hsweep : ∀ d j : ℕ, j + d = k₀ →
          TMReachesIn M w (S + 1) (d + 1)
            ⟨.work (.incCarry r nxtC), c₁.inPos, j, tapeAt j⟩
            ⟨.work (.retZero nxtC), c₁.inPos, k₀,
              encodeRegs (Function.update c₁.regs r u)⟩ := by
        intro d; induction d with
        | zero =>
          intro j hj
          have hjeq : j = k₀ := by omega
          rw [hjeq]
          refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
          rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
          have hw_cur : (tapeAt k₀ k₀).2 r = (if q = 0 then none else some false) := by
            simp [tapeAt, encodeRegs_track, ← hw_eq, hwk₀]
          have htape_done : Function.update (tapeAt k₀) k₀ (writeTrack (tapeAt k₀ k₀) r (some true)) =
              encodeRegs (Function.update c₁.regs r u) := by
            funext k; apply Prod.ext
            · by_cases hk : k = k₀
              · rw [hk]; simp [tapeAt, writeTrack, encodeRegs]
              · by_cases hlt : k < k₀ <;>
                  simp [Function.update, hk, tapeAt, hlt, writeTrack, encodeRegs]
            · funext r'; by_cases hr : r' = r
              · subst hr; by_cases hk : k = k₀
                · rw [hk]; simp [tapeAt, writeTrack, encodeRegs, hu_eq, huk₀]
                · by_cases hlt : k < k₀
                  · simp [Function.update, hk, tapeAt, hlt, writeTrack, encodeRegs, hu_eq,
                      (hlow k hlt).1]
                  · have hgt : k₀ < k := by omega
                    simp [Function.update, hk, tapeAt, hlt, encodeRegs, hu_eq, ← hw_eq,
                      (hhigh k hgt).symm]
              · by_cases hk : k = k₀
                · rw [hk]; simp [tapeAt, writeTrack, encodeRegs, Function.update, hr]
                · by_cases hlt : k < k₀ <;>
                    simp [Function.update, hk, tapeAt, hlt, writeTrack, encodeRegs, hr]
          by_cases hq : q = 0 <;>
            simp [M, srToOfflineTM, hw_cur, hq, htape_done,
              PNP.SHL65OfflineSpaceTMCore.moveInput, PNP.SHL65OfflineSpaceTMCore.moveWork]
        | succ d ih =>
          intro j hj; have hjlt : j < k₀ := by omega
          refine TMReachesIn.step (by dsimp only; omega) ?_ (ih (j + 1) (by omega))
          rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
          have hcur : (tapeAt j j).2 r = some true := by
            simp [tapeAt, encodeRegs_track, ← hw_eq, (hlow j hjlt).2]
          have htape : Function.update (tapeAt j) j (writeTrack (tapeAt j j) r (some false)) =
              tapeAt (j + 1) := by
            funext k; by_cases hk : k = j
            · subst hk; simp [tapeAt]
            · by_cases hlt : k < j
              · simp [Function.update, hk, tapeAt, hlt, show k < j + 1 by omega]
              · simp [Function.update, hk, tapeAt, hlt, show ¬ (k < j + 1) by omega]
          simp [M, srToOfflineTM, hcur, htape, PNP.SHL65OfflineSpaceTMCore.moveInput,
            PNP.SHL65OfflineSpaceTMCore.moveWork]
      have h1 : TMReachesIn M w (S + 1) 1
          ⟨.disp (clampPC prog.length c₁.pc), c₁.inPos, 0, encodeRegs c₁.regs⟩
          ⟨.work (.incCarry r nxtC), c₁.inPos, 0, tapeAt 0⟩ := by
        refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
        rw [stepCfg_nonhalt _ _ _ (hnh_disp _)]
        have ht0 : encodeRegs c₁.regs = tapeAt 0 := by funext k; simp [tapeAt]
        simp [M, nxtC, srToOfflineTM, hclamp, hpc, hins, PNP.SHL65OfflineSpaceTMCore.moveInput,
          PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq, ← ht0]
      have h2 := hsweep k₀ 0 (Nat.zero_add k₀)
      have h3 := (retZero_reaches prog w nxtC c₁.inPos
        (encodeRegs (Function.update c₁.regs r u)) (fun _ => rfl) k₀).mono
        (show k₀ + 1 ≤ S + 1 by omega) le_rfl
      exact ((h1.trans h2).trans h3).mono le_rfl (by omega)
    | decBranch r qZ qP =>
      by_cases hz : c₁.regs r = 0
      · simp only [hz, ↓reduceIte, SRStepOut.next.injEq] at hst; subst hst
        refine (TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)).mono le_rfl
          (by omega)
        rw [stepCfg_nonhalt _ _ _ (hnh_disp _)]
        have hn : (encodeRegs c₁.regs 0).2 r = none := by simp [encodeRegs_track, hz]
        simp [M, srToOfflineTM, hclamp, hpc, hins, hn, PNP.SHL65OfflineSpaceTMCore.moveInput,
          PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
      · simp only [hz, ↓reduceIte, SRStepOut.next.injEq] at hst; subst hst
        let nxtC := clampPC prog.length qP
        have hu_pos : 0 < c₁.regs r := Nat.pos_of_ne_zero hz
        have hu_len : natTrackLen (c₁.regs r) ≤ S := by
          by_contra hgt
          have hge := le_two_pow_pred_natTrackLen hu_pos
          have hpow : 2 ^ S ≤ 2 ^ (natTrackLen (c₁.regs r) - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have := hsp₁ r; omega
        set u := c₁.regs r with hu_def
        obtain ⟨k₀, q, hu_eq⟩ := exists_two_pow_mul_odd u hu_pos
        have hb_props := natBitAt_odd_mul_two_pow k₀ q
        dsimp only at hb_props
        obtain ⟨hk_lt_len, hlow, huk₀, hwk₀, hpeek_iff, hhigh⟩ := hb_props
        rw [← hu_eq] at hk_lt_len
        have hk1S : k₀ + 1 ≤ S := by omega
        have h1 : TMReachesIn M w (S + 1) 1
            ⟨.disp (clampPC prog.length c₁.pc), c₁.inPos, 0, encodeRegs c₁.regs⟩
            ⟨.work (.decFind r nxtC), c₁.inPos, 0, encodeRegs c₁.regs⟩ := by
          refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
          rw [stepCfg_nonhalt _ _ _ (hnh_disp _)]
          have hnn : (encodeRegs c₁.regs 0).2 r ≠ none :=
            fun h => hz ((natBitAt_zero_cell_eq_none_iff _).mp h)
          simp [M, nxtC, srToOfflineTM, hclamp, hpc, hins, hnn,
            PNP.SHL65OfflineSpaceTMCore.moveInput,
            PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
        have hfind : ∀ d j : ℕ, j + d = k₀ →
            TMReachesIn M w (S + 1) (d + 1)
              ⟨.work (.decFind r nxtC), c₁.inPos, j, encodeRegs c₁.regs⟩
              ⟨.work (.decPeek r nxtC), c₁.inPos, k₀ + 1, encodeRegs c₁.regs⟩ := by
          intro d; induction d with
          | zero =>
            intro j hj
            have hjeq : j = k₀ := by omega
            rw [hjeq]
            refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
            rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
            have hc : (encodeRegs c₁.regs k₀).2 r = some true := by
              change natBitAt (c₁.regs r) k₀ = some true; rw [← hu_def, hu_eq]; exact huk₀
            simp [M, srToOfflineTM, hc, PNP.SHL65OfflineSpaceTMCore.moveInput,
              PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
          | succ d ih =>
            intro j hj; have hjlt : j < k₀ := by omega
            refine TMReachesIn.step (by dsimp only; omega) ?_ (ih (j + 1) (by omega))
            rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
            have hc : (encodeRegs c₁.regs j).2 r = some false := by
              change natBitAt (c₁.regs r) j = some false; rw [← hu_def, hu_eq]; exact (hlow j hjlt).1
            simp [M, srToOfflineTM, hc, PNP.SHL65OfflineSpaceTMCore.moveInput,
              PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
        let isN := decide (q = 0)
        have hpeek : TMReachesIn M w (S + 1) 1
            ⟨.work (.decPeek r nxtC), c₁.inPos, k₀ + 1, encodeRegs c₁.regs⟩
            ⟨.work (.decWrite r isN nxtC), c₁.inPos, k₀, encodeRegs c₁.regs⟩ := by
          refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
          rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
          have hisN : ((encodeRegs c₁.regs (k₀ + 1)).2 r).isNone = isN := by
            apply Bool.eq_iff_iff.mpr
            rw [Option.isNone_iff_eq_none]
            change natBitAt (c₁.regs r) (k₀ + 1) = none ↔ isN = true
            rw [← hu_def, hu_eq, hpeek_iff]
            simp [isN]
          simp [M, srToOfflineTM, hisN, PNP.SHL65OfflineSpaceTMCore.moveInput,
            PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
        let tapeFill (j : ℕ) : ℕ → TrackSym R := fun k =>
          if j ≤ k then encodeRegs (Function.update c₁.regs r (c₁.regs r - 1)) k
          else encodeRegs c₁.regs k
        have htape_k0 : Function.update (encodeRegs c₁.regs) k₀
            (writeTrack (encodeRegs c₁.regs k₀) r (if isN then none else some false)) =
            tapeFill k₀ := by
          funext k; apply Prod.ext
          · by_cases hk : k = k₀
            · rw [hk]; simp [tapeFill, writeTrack, encodeRegs]
            · by_cases hge : k₀ ≤ k <;> simp [Function.update, hk, tapeFill, hge, encodeRegs]
          · funext r'; by_cases hr : r' = r
            · subst hr; by_cases hk : k = k₀
              · rw [hk]
                have hwk : natBitAt (c₁.regs r' - 1) k₀ = (if isN then none else some false) := by
                  rw [← hu_def, hu_eq]; simp [hwk₀, isN]
                simp [tapeFill, writeTrack, encodeRegs, hwk]
              · by_cases hge : k₀ ≤ k
                · have hgt : k₀ < k := by omega
                  have hh : natBitAt (c₁.regs r' - 1) k = natBitAt (c₁.regs r') k := by
                    rw [← hu_def, hu_eq]; exact (hhigh k hgt).symm
                  simp [Function.update, hk, tapeFill, hge, encodeRegs, hh]
                · simp [Function.update, hk, tapeFill, hge, encodeRegs]
            · by_cases hk : k = k₀
              · rw [hk]; simp [tapeFill, writeTrack, encodeRegs, Function.update, hr]
              · by_cases hge : k₀ ≤ k <;>
                  simp [Function.update, hk, tapeFill, hge, encodeRegs, hr]
        have hfill : ∀ j : ℕ, j < k₀ →
            TMReachesIn M w (S + 1) (j + 1)
              ⟨.work (.decFill r nxtC), c₁.inPos, j, tapeFill (j + 1)⟩
              ⟨.disp nxtC, c₁.inPos, 0, tapeFill 0⟩ := by
          intro j; induction j with
          | zero =>
            intro hj
            refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
            rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
            have ht0 : Function.update (tapeFill 1) 0 (writeTrack (tapeFill 1 0) r (some true)) =
                tapeFill 0 := by
              funext k; by_cases hk : k = 0
              · subst hk; apply Prod.ext
                · simp [tapeFill, writeTrack, encodeRegs]
                · funext r'; by_cases hr : r' = r
                  · subst hr
                    have hw0 : natBitAt (c₁.regs r' - 1) 0 = some true := by
                      change natBitAt (u - 1) 0 = some true; rw [hu_eq]; exact (hlow 0 hj).2
                    simp [tapeFill, writeTrack, encodeRegs, hw0]
                  · simp [tapeFill, writeTrack, encodeRegs, Function.update, hr]
              · simp [Function.update, hk, tapeFill, show 1 ≤ k by omega]
            have hor0 : (tapeFill 1 0).1 = true := by simp [tapeFill, encodeRegs]
            simp [M, srToOfflineTM, hor0, ht0, PNP.SHL65OfflineSpaceTMCore.moveInput,
              PNP.SHL65OfflineSpaceTMCore.moveWork]
          | succ j ih =>
            intro hj
            refine TMReachesIn.step (by dsimp only; omega) ?_ (ih (by omega))
            rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
            have ht_step : Function.update (tapeFill (j + 2)) (j + 1)
                (writeTrack (tapeFill (j + 2) (j + 1)) r (some true)) = tapeFill (j + 1) := by
              funext k; by_cases hk : k = j + 1
              · subst hk; apply Prod.ext
                · simp [tapeFill, writeTrack, encodeRegs]
                · funext r'; by_cases hr : r' = r
                  · subst hr
                    have hwj : natBitAt (c₁.regs r' - 1) (j + 1) = some true := by
                      change natBitAt (u - 1) (j + 1) = some true; rw [hu_eq]; exact (hlow (j + 1) hj).2
                    simp [tapeFill, writeTrack, encodeRegs, hwj]
                  · simp [tapeFill, writeTrack, encodeRegs, Function.update, hr]
              · by_cases hge : j + 2 ≤ k
                · simp [Function.update, hk, tapeFill, hge, show j + 1 ≤ k by omega]
                · simp [Function.update, hk, tapeFill, hge, show ¬ (j + 1 ≤ k) by omega]
            have hor : (tapeFill (j + 2) (j + 1)).1 = false := by simp [tapeFill, encodeRegs]
            simp [M, srToOfflineTM, hor, ht_step, PNP.SHL65OfflineSpaceTMCore.moveInput,
              PNP.SHL65OfflineSpaceTMCore.moveWork]
        have htape0 : tapeFill 0 = encodeRegs (Function.update c₁.regs r (c₁.regs r - 1)) := by
          funext k; simp [tapeFill]
        have hwrite : TMReachesIn M w (S + 1) (k₀ + 1)
            ⟨.work (.decWrite r isN nxtC), c₁.inPos, k₀, encodeRegs c₁.regs⟩
            ⟨.disp nxtC, c₁.inPos, 0, encodeRegs (Function.update c₁.regs r (c₁.regs r - 1))⟩ := by
          by_cases hk0 : k₀ = 0
          · subst hk0
            refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
            rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
            simp [M, srToOfflineTM, encodeRegs_origin, htape_k0, htape0,
              PNP.SHL65OfflineSpaceTMCore.moveInput, PNP.SHL65OfflineSpaceTMCore.moveWork]
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have hrest : TMReachesIn M w (S + 1) (k' + 1)
                ⟨.work (.decFill r nxtC), c₁.inPos, k', tapeFill k'.succ⟩
                ⟨.disp nxtC, c₁.inPos, 0,
                  encodeRegs (Function.update c₁.regs r (c₁.regs r - 1))⟩ := by
              rw [← htape0]; exact hfill k' (Nat.lt_succ_self k')
            refine TMReachesIn.step (by dsimp only; omega) ?_ hrest
            rw [stepCfg_nonhalt _ _ _ (hnh_work _)]
            simp [M, srToOfflineTM, encodeRegs_origin, htape_k0,
              PNP.SHL65OfflineSpaceTMCore.moveInput, PNP.SHL65OfflineSpaceTMCore.moveWork]
        exact (((h1.trans (hfind k₀ 0 (Nat.zero_add k₀))).trans hpeek).trans hwrite).mono
          le_rfl (by omega)

private theorem srRunsTo_reaches {R : ℕ} (prog : List (SRInstr R)) (w : List Bool)
    {S t : ℕ} {c₁ c₂ : SRCfg R} (h : SRRunsTo prog w S t c₁ c₂) :
    TMReachesIn (srToOfflineTM prog) w (S + 1) (t * (2 * S + 5))
      ⟨.disp (clampPC prog.length c₁.pc), c₁.inPos, 0, encodeRegs c₁.regs⟩
      ⟨.disp (clampPC prog.length c₂.pc), c₂.inPos, 0, encodeRegs c₂.regs⟩ := by
  induction h with
  | refl => simpa using TMReachesIn.refl _
  | @step t a b _ _ hsp₁ hst hrest ih =>
    have hsp₂ : ∀ r, b.regs r < 2 ^ S := by cases hrest with
      | refl _ _ h => exact h
      | step _ h _ _ => exact h
    have h1 := srStep_reaches_next prog w hsp₁ hsp₂ hst
    simpa [Nat.add_mul, Nat.one_mul, Nat.add_comm (2 * S + 5)] using h1.trans ih

private theorem srStep_halt_reaches {R : ℕ} (prog : List (SRInstr R)) (w : List Bool)
    (S : ℕ) (c : SRCfg R) (acc : Bool)
    (hst : srStep prog w c = if acc then .acc else .rej) :
    TMReachesIn (srToOfflineTM prog) w (S + 1) 1
      ⟨.disp (clampPC prog.length c.pc), c.inPos, 0, encodeRegs c.regs⟩
      ⟨if acc then .accept else .reject, c.inPos, 0, encodeRegs c.regs⟩ := by
  let M := srToOfflineTM prog
  have hnh : ¬ M.isHalting (.disp (clampPC prog.length c.pc)) := by
    simp [M, PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting, srToOfflineTM]
  unfold srStep at hst
  by_cases hpc : c.pc < prog.length
  · have hopt : prog[c.pc]? = some (prog[c.pc]'hpc) := List.getElem?_eq_getElem hpc
    rw [hopt] at hst
    have hcl : clampPC prog.length c.pc = ⟨c.pc, Nat.lt_succ_of_lt hpc⟩ := by simp [clampPC, hpc]
    cases hins : prog[c.pc]'hpc <;> rw [hins] at hst
    · have hacc : acc = true := by (cases acc <;> simp at hst); rfl
      subst hacc
      refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
      rw [stepCfg_nonhalt _ _ _ hnh]
      simp [M, srToOfflineTM, hcl, hpc, hins, PNP.SHL65OfflineSpaceTMCore.moveInput,
        PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
    · have hacc : acc = false := by (cases acc <;> simp at hst); rfl
      subst hacc
      refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
      rw [stepCfg_nonhalt _ _ _ hnh]
      simp [M, srToOfflineTM, hcl, hpc, hins, PNP.SHL65OfflineSpaceTMCore.moveInput,
        PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]
    · cases acc <;> cases hst
    · cases PNP.SHL65OfflineSpaceTMCore.inputSymAt w c.inPos <;> cases acc <;> cases hst
    · cases acc <;> cases hst
    · cases acc <;> cases hst
    · dsimp only at hst; split_ifs at hst
  · rw [List.getElem?_eq_none (by omega)] at hst
    have hacc : acc = false := by (cases acc <;> simp at hst); rfl
    subst hacc
    have hcl : clampPC prog.length c.pc = ⟨prog.length, Nat.lt_succ_self _⟩ := by
      simp [clampPC, hpc]
    refine TMReachesIn.step (by dsimp only; omega) ?_ (TMReachesIn.refl _)
    rw [stepCfg_nonhalt _ _ _ hnh]
    simp [M, srToOfflineTM, hcl, PNP.SHL65OfflineSpaceTMCore.moveInput,
      PNP.SHL65OfflineSpaceTMCore.moveWork, update_self_eq]

/-- End-to-end simulation of `SRRunsTo` + halting instruction on `srToOfflineTM prog`. -/
theorem srToOfflineTM_halts_and_space {R : ℕ} (prog : List (SRInstr R)) (w : List Bool)
    {S t : ℕ} {cEnd : SRCfg R} {acc : Bool}
    (hrun : SRRunsTo prog w S t ⟨0, 0, fun _ => 0⟩ cEnd)
    (hhalt : srStep prog w cEnd = if acc then .acc else .rej) :
    let M := srToOfflineTM prog
    let T_tm := t * (2 * S + 5) + 2
    (PNP.SHL65OfflineSpaceTMCore.runCfg M w T_tm).state = (if acc then M.accept else M.reject) ∧
    PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace M w (S + 1) := by
  intro M T_tm
  have hinit : TMReachesIn M w (S + 1) 1 (PNP.SHL65OfflineSpaceTMCore.initCfg M)
      ⟨.disp (clampPC prog.length 0), 0, 0, encodeRegs (fun _ => 0)⟩ := by
    refine TMReachesIn.step (by simp [PNP.SHL65OfflineSpaceTMCore.initCfg]) ?_ (TMReachesIn.refl _)
    have hnh : ¬ M.isHalting M.start := by
      simp [M, PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting, srToOfflineTM]
    rw [stepCfg_nonhalt _ _ _ (by simpa [PNP.SHL65OfflineSpaceTMCore.initCfg] using hnh)]
    have ht0 : Function.update (fun _ : ℕ => ((false, fun _ => none) : TrackSym R))
        0 (true, fun _ => none) = encodeRegs (fun _ : Fin R => 0) := by
      funext k; by_cases hk : k = 0 <;> simp [Function.update, hk, encodeRegs]
    simp [PNP.SHL65OfflineSpaceTMCore.initCfg, M, srToOfflineTM,
      PNP.SHL65OfflineSpaceTMCore.moveInput, PNP.SHL65OfflineSpaceTMCore.moveWork, ht0]
  have hall := (hinit.trans (srRunsTo_reaches prog w hrun)).trans
    (srStep_halt_reaches prog w S cEnd acc hhalt)
  have hT_eq : 1 + t * (2 * S + 5) + 1 = T_tm := by dsimp [T_tm]; omega
  rw [hT_eq] at hall
  obtain ⟨t₀, ht₀_le, hiter, hpos⟩ := hall
  have hiter_run : (PNP.SHL65OfflineSpaceTMCore.stepCfg M w)^[t₀]
      (PNP.SHL65OfflineSpaceTMCore.initCfg M) = PNP.SHL65OfflineSpaceTMCore.runCfg M w t₀ := by
    simpa using PNP.SHL65OfflineSpaceTMCore.stepCfg_iterate_runCfg M w 0 t₀
  rw [hiter_run] at hiter
  have hishalt : M.isHalting (PNP.SHL65OfflineSpaceTMCore.runCfg M w t₀).state := by
    rw [hiter]
    cases acc <;> simp [M, PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting, srToOfflineTM]
  refine ⟨?_, ?_⟩
  · rw [PNP.SHL65OfflineSpaceTMCore.runCfg_eq_of_isHalting M w hishalt ht₀_le, hiter]
    cases acc <;> rfl
  · intro stepIdx
    by_cases hlt : stepIdx < t₀
    · have h1 := hpos stepIdx hlt
      have h2 := PNP.SHL65OfflineSpaceTMCore.stepCfg_iterate_runCfg M w 0 stepIdx
      simp only [Nat.zero_add] at h2
      change (PNP.SHL65OfflineSpaceTMCore.stepCfg M w)^[stepIdx]
        (PNP.SHL65OfflineSpaceTMCore.initCfg M) = _ at h2
      rw [← h2]; omega
    · rw [PNP.SHL65OfflineSpaceTMCore.runCfg_eq_of_isHalting M w hishalt (by omega), hiter]
      dsimp only; omega
/-- Strictly `Type 0` canonical off-line space-bounded Turing machine
(`PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM`) over `Bool` input, state set `Fin (q + 1)`, and
work-tape alphabet `Fin (γ + 1)`. -/
structure ClockedOfflineSpaceTM : Type where
  -- State-count parameter (`|Q| = q + 1 ≥ 1`).
  q : ℕ
  -- Work-tape alphabet parameter (`|Γ| = γ + 1 ≥ 1`).
  γ : ℕ
  -- Concrete deterministic off-line space-bounded Turing machine.
  tm : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool (Fin (q + 1)) (Fin (γ + 1))

/-- Transport an `OfflineSpaceTM Bool Q Γ` across bijections `eQ : Q ≃ Q'` and `eΓ : Γ ≃ Γ'`. -/
def transportOfflineTM {Q Γ Q' Γ' : Type} (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) :
    PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q' Γ' where
  start := eQ M.start
  accept := eQ M.accept
  reject := eQ M.reject
  blank := eΓ M.blank
  step q' a g' :=
    let res := M.step (eQ.symm q') a (eΓ.symm g')
    (eQ res.1, res.2.1, eΓ res.2.2.1, res.2.2.2)
  accept_ne_reject h := M.accept_ne_reject (eQ.injective h)

private theorem transportOfflineTM_runCfg {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ')
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) (w : List Bool) :
    ∀ t : ℕ,
      PNP.SHL65OfflineSpaceTMCore.runCfg (transportOfflineTM eQ eΓ M) w t =
        { state := eQ (PNP.SHL65OfflineSpaceTMCore.runCfg M w t).state
          inPos := (PNP.SHL65OfflineSpaceTMCore.runCfg M w t).inPos
          workPos := (PNP.SHL65OfflineSpaceTMCore.runCfg M w t).workPos
          tape := fun k => eΓ ((PNP.SHL65OfflineSpaceTMCore.runCfg M w t).tape k) }
  | 0 => rfl
  | t + 1 => by
    have ih := transportOfflineTM_runCfg eQ eΓ M w t
    rw [PNP.SHL65OfflineSpaceTMCore.runCfg_succ, PNP.SHL65OfflineSpaceTMCore.runCfg_succ, ih]
    set c := PNP.SHL65OfflineSpaceTMCore.runCfg M w t
    have hhalt : (transportOfflineTM eQ eΓ M).isHalting (eQ c.state) ↔ M.isHalting c.state := by
      simp [PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM.isHalting, transportOfflineTM,
        eQ.injective.eq_iff]
    by_cases hh : M.isHalting c.state
    · have hh' := hhalt.mpr hh
      simp [PNP.SHL65OfflineSpaceTMCore.stepCfg, hh, hh']
    · have hh' : ¬ (transportOfflineTM eQ eΓ M).isHalting (eQ c.state) := mt hhalt.mp hh
      rw [stepCfg_nonhalt _ _ _ hh', stepCfg_nonhalt _ _ _ hh]
      dsimp only [transportOfflineTM]
      simp only [Equiv.symm_apply_apply]
      congr 1; funext k
      by_cases hk : k = c.workPos <;> simp [Function.update, hk]

/-- Canonicalize any finite-state, finite-alphabet `OfflineSpaceTM Bool Q Γ` into a `Type 0`
`ClockedOfflineSpaceTM` with identical step-by-step accepting, rejecting, and work-space behavior. -/
noncomputable def canonicalizeOfflineTM {Q Γ : Type} [DecidableEq Q] [Fintype Q] [Fintype Γ]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) : ClockedOfflineSpaceTM :=
  let _ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let _ : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨M.blank⟩
  let q := Fintype.card Q - 1
  let γ := Fintype.card Γ - 1
  ⟨q, γ, transportOfflineTM ((Fintype.equivFin Q).trans (finCongr (by omega)))
    ((Fintype.equivFin Γ).trans (finCongr (by omega))) M⟩

/-- `canonicalizeOfflineTM` preserves halting state (`accept` vs `reject`) and work-tape space
bound `UsesAtMostSpace` at every step. -/
theorem canonicalizeOfflineTM_spec {Q Γ : Type} [DecidableEq Q] [Fintype Q] [Fintype Γ]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) (w : List Bool) (T S : ℕ) (acc : Bool)
    (hstate : (PNP.SHL65OfflineSpaceTMCore.runCfg M w T).state =
      (if acc then M.accept else M.reject))
    (hspace : PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace M w S) :
    let Mc := canonicalizeOfflineTM M
    (PNP.SHL65OfflineSpaceTMCore.runCfg Mc.tm w T).state =
      (if acc then Mc.tm.accept else Mc.tm.reject) ∧
    PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace Mc.tm w S := by
  intro Mc
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨M.blank⟩
  let eQ : Q ≃ Fin (Fintype.card Q - 1 + 1) := (Fintype.equivFin Q).trans (finCongr (by omega))
  let eΓ : Γ ≃ Fin (Fintype.card Γ - 1 + 1) := (Fintype.equivFin Γ).trans (finCongr (by omega))
  have hMc : Mc.tm = transportOfflineTM eQ eΓ M := rfl
  refine ⟨?_, fun t => ?_⟩
  · have hr := @transportOfflineTM_runCfg Q Γ (Fin (Fintype.card Q - 1 + 1))
      (Fin (Fintype.card Γ - 1 + 1)) _ inferInstance eQ eΓ M w T
    change (PNP.SHL65OfflineSpaceTMCore.runCfg (transportOfflineTM eQ eΓ M) w T).state = _
    rw [hr]; dsimp only; rw [hstate]; cases acc <;> rfl
  · have hr := @transportOfflineTM_runCfg Q Γ (Fin (Fintype.card Q - 1 + 1))
      (Fin (Fintype.card Γ - 1 + 1)) _ inferInstance eQ eΓ M w t
    change (PNP.SHL65OfflineSpaceTMCore.runCfg (transportOfflineTM eQ eΓ M) w t).workPos < S
    rw [hr]; exact hspace t

/-- Structured total register-and-tape bytecode over `R` natural-number registers, compiling
directly into `List (SRInstr R)` and hence into `ClockedOfflineSpaceTM`. -/
inductive WProg (R : ℕ) : Type where
  | skip : WProg R
  | fail : WProg R
  | seq : WProg R → WProg R → WProg R
  | moveIn : PNP.SHL65OfflineSpaceTMCore.Dir → WProg R
  | ifIn : WProg R → WProg R → WProg R → WProg R → WProg R
  | ifDec : Fin R → WProg R → WProg R → WProg R
  | setZero : Fin R → WProg R
  | inc : Fin R → WProg R
  | loopDec : Fin R → WProg R → WProg R
  deriving DecidableEq

infixr:60 " ;; " => WProg.seq

/-- Syntactic check that `p : WProg R` never modifies register `r`. -/
def WProg.writes {R : ℕ} (r : Fin R) : WProg R → Bool
  | .skip | .fail | .moveIn _ => false
  | .seq p q => p.writes r || q.writes r
  | .ifIn a b c d => a.writes r || b.writes r || c.writes r || d.writes r
  | .ifDec r' a b => (r' == r) || a.writes r || b.writes r
  | .setZero r' | .inc r' => r' == r
  | .loopDec r' body => (r' == r) || body.writes r

/-- Well-formedness of `WProg R`: every `loopDec r body` leaves its loop counter `r` untouched
inside `body` so `loopDec r body` terminates in exactly `regs r` iterations. -/
def WProg.WF {R : ℕ} : WProg R → Bool
  | .skip | .fail | .moveIn _ | .setZero _ | .inc _ => true
  | .seq p q => p.WF && q.WF
  | .ifIn a b c d => a.WF && b.WF && c.WF && d.WF
  | .ifDec _ a b => a.WF && b.WF
  | .loopDec r body => !(body.writes r) && body.WF

/-- Maximum register value in `regs : Fin R → ℕ` (`0` when `R = 0`). -/
def maxRegVal {R : ℕ} (regs : Fin R → ℕ) : ℕ :=
  (List.finRange R).foldl (fun m r => max m (regs r)) 0

/-- Every register value is bounded by `maxRegVal regs`. -/
theorem regs_le_maxRegVal {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    regs r ≤ maxRegVal regs := by
  have haux : ∀ (l : List (Fin R)) (init : ℕ), r ∈ l →
      regs r ≤ l.foldl (fun m x => max m (regs x)) init := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro init hm
      rcases List.mem_cons.mp hm with rfl | hxs
      · have hmono : ∀ (l' : List (Fin R)) (a b : ℕ), a ≤ b →
            a ≤ l'.foldl (fun m y => max m (regs y)) b := by
          intro l'; induction l' with
          | nil => intro a b h; exact h
          | cons _ ys ihy => intro a b h; exact ihy a _ (le_trans h (le_max_left _ _))
        exact hmono xs (regs r) (max init (regs r)) (le_max_right _ _)
      · exact ih _ hxs
  exact haux (List.finRange R) 0 (List.mem_finRange r)

/-- `maxRegVal regs ≤ B` holds if and only if `regs r ≤ B` for every register `r`. -/
theorem maxRegVal_le_iff {R : ℕ} (regs : Fin R → ℕ) (B : ℕ) :
    maxRegVal regs ≤ B ↔ ∀ r, regs r ≤ B := by
  refine ⟨fun h r => le_trans (regs_le_maxRegVal regs r) h, fun h => ?_⟩
  have haux : ∀ (l : List (Fin R)) (init : ℕ), init ≤ B →
      l.foldl (fun m x => max m (regs x)) init ≤ B := by
    intro l; induction l with
    | nil => intro _ hi; exact hi
    | cons x xs ih => intro init hi; exact ih _ (max_le hi (h x))
  exact haux (List.finRange R) 0 (Nat.zero_le B)

/-- Result of evaluating a structured `WProg R`: `(ok, inPos, regs, steps, peakRegVal)`. -/
structure WRes (R : ℕ) : Type where
  -- `true` if normal completion, `false` if `.fail` executed.
  ok : Bool
  -- Final input-tape head position.
  inPos : ℕ
  -- Final register assignment.
  regs : Fin R → ℕ
  -- Abstract `SRInstr` transition count upper bound.
  steps : ℕ
  -- Maximum register value encountered across all visited states.
  peak : ℕ

/-- Helper loop step for `WProg.eval` on `loopDec r body`. -/
def wLoopAux {R : ℕ} (evalBody : ℕ → (Fin R → ℕ) → WRes R) (r : Fin R) :
    ℕ → ℕ → (Fin R → ℕ) → ℕ → ℕ → WRes R
  | 0, curIp, curRegs, st, pk =>
    ⟨true, curIp, curRegs, st + 1, max pk (maxRegVal curRegs)⟩
  | k + 1, curIp, curRegs, st, pk =>
    let regs1 := Function.update curRegs r (curRegs r - 1)
    let pk1 := max pk (max (maxRegVal curRegs) (maxRegVal regs1))
    let rb := evalBody curIp regs1
    if rb.ok then
      wLoopAux evalBody r k rb.inPos rb.regs (st + rb.steps + 2) (max pk1 rb.peak)
    else
      ⟨false, rb.inPos, rb.regs, st + rb.steps + 2, max pk1 rb.peak⟩

/-- Total structural interpreter for `WProg R` on input `w : List Bool`. -/
def WProg.eval {R : ℕ} (w : List Bool) : WProg R → ℕ → (Fin R → ℕ) → WRes R
  | .skip, ip, regs => ⟨true, ip, regs, 0, maxRegVal regs⟩
  | .fail, ip, regs => ⟨false, ip, regs, 0, maxRegVal regs⟩
  | .moveIn d, ip, regs =>
    ⟨true, PNP.SHL65OfflineSpaceTMCore.moveInput w.length ip d, regs, 1, maxRegVal regs⟩
  | .setZero r, ip, regs =>
    let regs' := Function.update regs r 0
    ⟨true, ip, regs', 1, max (maxRegVal regs) (maxRegVal regs')⟩
  | .inc r, ip, regs =>
    let regs' := Function.update regs r (regs r + 1)
    ⟨true, ip, regs', 1, max (maxRegVal regs) (maxRegVal regs')⟩
  | .seq p q, ip, regs =>
    let r1 := p.eval w ip regs
    if r1.ok then
      let r2 := q.eval w r1.inPos r1.regs
      ⟨r2.ok, r2.inPos, r2.regs, r1.steps + r2.steps, max r1.peak r2.peak⟩
    else r1
  | .ifIn pL p0 p1 pR, ip, regs =>
    let br := match PNP.SHL65OfflineSpaceTMCore.inputSymAt w ip with
      | .leftEnd => pL.eval w ip regs
      | .sym false => p0.eval w ip regs
      | .sym true => p1.eval w ip regs
      | .rightEnd => pR.eval w ip regs
    ⟨br.ok, br.inPos, br.regs, br.steps + 2, max (maxRegVal regs) br.peak⟩
  | .ifDec r pZ pP, ip, regs =>
    if regs r = 0 then
      let br := pZ.eval w ip regs
      ⟨br.ok, br.inPos, br.regs, br.steps + 2, max (maxRegVal regs) br.peak⟩
    else
      let regs1 := Function.update regs r (regs r - 1)
      let br := pP.eval w ip regs1
      ⟨br.ok, br.inPos, br.regs, br.steps + 2, max (maxRegVal regs) br.peak⟩
  | .loopDec r body, ip, regs =>
    wLoopAux (body.eval w) r (regs r) ip regs 0 (maxRegVal regs)

private theorem wLoopAux_peak_ge {R : ℕ} (eb : ℕ → (Fin R → ℕ) → WRes R) (r : Fin R) :
    ∀ (k curIp : ℕ) (curRegs : Fin R → ℕ) (st pk : ℕ),
      pk ≤ (wLoopAux eb r k curIp curRegs st pk).peak ∧
      ((wLoopAux eb r k curIp curRegs st pk).ok = true →
        maxRegVal (wLoopAux eb r k curIp curRegs st pk).regs ≤
          (wLoopAux eb r k curIp curRegs st pk).peak)
  | 0, _, _, _, _ => ⟨le_max_left _ _, fun _ => le_max_right _ _⟩
  | k + 1, curIp, curRegs, st, pk => by
    dsimp only [wLoopAux]; split_ifs with hok
    · obtain ⟨h1, h2⟩ := wLoopAux_peak_ge eb r k (eb curIp _).inPos (eb curIp _).regs _ _
      exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1, h2⟩
    · exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), fun h => by cases h⟩

/-- Evaluating any `WProg R` with `p.writes r = false` leaves register `r` unchanged. -/
theorem WProg.eval_preserves_unwritten {R : ℕ} (w : List Bool) (r : Fin R) :
    ∀ (p : WProg R) (ip : ℕ) (regs : Fin R → ℕ),
      p.writes r = false → (p.eval w ip regs).regs r = regs r
  | .skip, _, _, _ | .fail, _, _, _ | .moveIn _, _, _, _ => rfl
  | .setZero r', _, regs, hw | .inc r', _, regs, hw => by
    have hne : r ≠ r' := fun h => by subst h; simp [WProg.writes] at hw
    simp [WProg.eval, Function.update_of_ne hne]
  | .seq p q, ip, regs, hw => by
    simp only [WProg.writes, Bool.or_eq_false_iff] at hw
    dsimp only [WProg.eval]; split_ifs
    · rw [WProg.eval_preserves_unwritten w r q _ _ hw.2,
        WProg.eval_preserves_unwritten w r p _ _ hw.1]
    · exact WProg.eval_preserves_unwritten w r p ip regs hw.1
  | .ifIn a b c d, ip, regs, hw => by
    simp only [WProg.writes, Bool.or_eq_false_iff] at hw
    dsimp only [WProg.eval]
    cases PNP.SHL65OfflineSpaceTMCore.inputSymAt w ip with
    | leftEnd => exact WProg.eval_preserves_unwritten w r a ip regs hw.1.1.1
    | rightEnd => exact WProg.eval_preserves_unwritten w r d ip regs hw.2
    | sym s =>
      cases s
      · exact WProg.eval_preserves_unwritten w r b ip regs hw.1.1.2
      · exact WProg.eval_preserves_unwritten w r c ip regs hw.1.2
  | .ifDec r' a b, ip, regs, hw => by
    simp only [WProg.writes, Bool.or_eq_false_iff] at hw
    have hne : r ≠ r' := fun h => by subst h; simp at hw
    dsimp only [WProg.eval]; split_ifs
    · exact WProg.eval_preserves_unwritten w r a ip regs hw.1.2
    · rw [WProg.eval_preserves_unwritten w r b _ _ hw.2, Function.update_of_ne hne]
  | .loopDec r' body, ip, regs, hw => by
    simp only [WProg.writes, Bool.or_eq_false_iff] at hw
    have hne : r ≠ r' := fun h => by subst h; simp at hw
    have haux : ∀ (k curIp : ℕ) (curRegs : Fin R → ℕ) (st pk : ℕ),
        (wLoopAux (body.eval w) r' k curIp curRegs st pk).regs r = curRegs r := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro curIp curRegs st pk
        dsimp only [wLoopAux]; split_ifs
        · rw [ih, WProg.eval_preserves_unwritten w r body _ _ hw.2, Function.update_of_ne hne]
        · rw [WProg.eval_preserves_unwritten w r body _ _ hw.2, Function.update_of_ne hne]
    exact haux (regs r') ip regs 0 (maxRegVal regs)

/-- `WProg.eval` keeps `inPos` within the endmarked input tape `[0, w.length + 1]`. -/
theorem WProg.eval_inPos_le {R : ℕ} (w : List Bool) :
    ∀ (p : WProg R) (ip : ℕ) (regs : Fin R → ℕ),
      ip ≤ w.length + 1 → (p.eval w ip regs).inPos ≤ w.length + 1
  | .skip, _, _, h | .fail, _, _, h | .setZero _, _, _, h | .inc _, _, _, h => h
  | .moveIn d, ip, _, h => PNP.SHL65OfflineSpaceTMCore.moveInput_le w.length ip d h
  | .seq p q, ip, regs, h => by
    dsimp only [WProg.eval]; split_ifs
    · exact WProg.eval_inPos_le w q _ _ (WProg.eval_inPos_le w p ip regs h)
    · exact WProg.eval_inPos_le w p ip regs h
  | .ifIn a b c d, ip, regs, h => by
    dsimp only [WProg.eval]
    cases PNP.SHL65OfflineSpaceTMCore.inputSymAt w ip with
    | leftEnd => exact WProg.eval_inPos_le w a ip regs h
    | rightEnd => exact WProg.eval_inPos_le w d ip regs h
    | sym s =>
      cases s
      · exact WProg.eval_inPos_le w b ip regs h
      · exact WProg.eval_inPos_le w c ip regs h
  | .ifDec _ a b, ip, regs, h => by
    dsimp only [WProg.eval]; split_ifs
    · exact WProg.eval_inPos_le w a ip regs h
    · exact WProg.eval_inPos_le w b ip _ h
  | .loopDec r body, ip, regs, h => by
    have haux : ∀ (k curIp : ℕ) (curRegs : Fin R → ℕ) (st pk : ℕ),
        curIp ≤ w.length + 1 →
        (wLoopAux (body.eval w) r k curIp curRegs st pk).inPos ≤ w.length + 1 := by
      intro k; induction k with
      | zero => intro _ _ _ _ h1; exact h1
      | succ k ih =>
        intro curIp curRegs st pk h1
        dsimp only [wLoopAux]; split_ifs
        · exact ih _ _ _ _ (WProg.eval_inPos_le w body curIp _ h1)
        · exact WProg.eval_inPos_le w body curIp _ h1
    exact haux (regs r) ip regs 0 (maxRegVal regs) h

/-- `(p.eval w ip regs).peak` dominates both the initial `maxRegVal regs` and, on normal completion,
the final `maxRegVal (p.eval w ip regs).regs`. -/
theorem WProg.eval_peak_bounds {R : ℕ} (w : List Bool) :
    ∀ (p : WProg R) (ip : ℕ) (regs : Fin R → ℕ),
      maxRegVal regs ≤ (p.eval w ip regs).peak ∧
      ((p.eval w ip regs).ok = true → maxRegVal (p.eval w ip regs).regs ≤ (p.eval w ip regs).peak)
  | .skip, _, _ | .moveIn _, _, _ => ⟨le_rfl, fun _ => le_rfl⟩
  | .fail, _, _ => ⟨le_rfl, fun h => by cases h⟩
  | .setZero _, _, _ | .inc _, _, _ => ⟨le_max_left _ _, fun _ => le_max_right _ _⟩
  | .seq p q, ip, regs => by
    obtain ⟨hp1, _⟩ := WProg.eval_peak_bounds w p ip regs
    dsimp only [WProg.eval]; split_ifs with hok
    · obtain ⟨_, hq2⟩ := WProg.eval_peak_bounds w q (p.eval w ip regs).inPos (p.eval w ip regs).regs
      exact ⟨le_trans hp1 (le_max_left _ _), fun h2 => le_trans (hq2 h2) (le_max_right _ _)⟩
    · exact ⟨hp1, fun h => absurd h hok⟩
  | .ifIn a b c d, ip, regs => by
    dsimp only [WProg.eval]
    refine ⟨le_max_left _ _, fun h => ?_⟩
    cases hsym : PNP.SHL65OfflineSpaceTMCore.inputSymAt w ip with
    | leftEnd =>
      simp only [hsym] at h ⊢
      exact le_trans ((WProg.eval_peak_bounds w a ip regs).2 h) (le_max_right _ _)
    | rightEnd =>
      simp only [hsym] at h ⊢
      exact le_trans ((WProg.eval_peak_bounds w d ip regs).2 h) (le_max_right _ _)
    | sym s =>
      cases s
      · simp only [hsym] at h ⊢
        exact le_trans ((WProg.eval_peak_bounds w b ip regs).2 h) (le_max_right _ _)
      · simp only [hsym] at h ⊢
        exact le_trans ((WProg.eval_peak_bounds w c ip regs).2 h) (le_max_right _ _)
  | .ifDec _ a b, ip, regs => by
    dsimp only [WProg.eval]; split_ifs
    · exact ⟨le_max_left _ _, fun h =>
        le_trans ((WProg.eval_peak_bounds w a ip regs).2 h) (le_max_right _ _)⟩
    · exact ⟨le_max_left _ _, fun h =>
        le_trans ((WProg.eval_peak_bounds w b ip _).2 h) (le_max_right _ _)⟩
  | .loopDec r body, ip, regs => wLoopAux_peak_ge (body.eval w) r (regs r) ip regs 0 (maxRegVal regs)

/-- Compile a structured `WProg R` placed at start PC `base` into a flat `List (SRInstr R)`. -/
def WProg.compile {R : ℕ} : WProg R → ℕ → List (SRInstr R)
  | .skip, _ => []
  | .fail, _ => [.reject]
  | .moveIn d, base => [.moveIn d (base + 1)]
  | .setZero r, base => [.setZero r (base + 1)]
  | .inc r, base => [.inc r (base + 1)]
  | .seq p q, base =>
    let cp := p.compile base
    cp ++ q.compile (base + cp.length)
  | .ifIn pL p0 p1 pR, base =>
    let bL := base + 1; let cL := pL.compile bL
    let b0 := bL + cL.length + 1; let c0 := p0.compile b0
    let b1 := b0 + c0.length + 1; let c1 := p1.compile b1
    let bR := b1 + c1.length + 1; let cR := pR.compile bR
    let endPC := bR + cR.length
    [.branchIn bL b0 b1 bR] ++ cL ++ [.moveIn .stay endPC] ++ c0 ++ [.moveIn .stay endPC] ++
      c1 ++ [.moveIn .stay endPC] ++ cR
  | .ifDec r pZ pP, base =>
    let bZ := base + 1; let cZ := pZ.compile bZ
    let bP := bZ + cZ.length + 1; let cP := pP.compile bP
    let endPC := bP + cP.length
    [.decBranch r bZ bP] ++ cZ ++ [.moveIn .stay endPC] ++ cP
  | .loopDec r body, base =>
    let cb := body.compile (base + 1)
    let exitPC := base + 1 + cb.length + 1
    [.decBranch r exitPC (base + 1)] ++ cb ++ [.moveIn .stay base]

private def IsSubProgAt {R : ℕ} (full : List (SRInstr R)) (base : ℕ) (code : List (SRInstr R)) :
    Prop :=
  ∀ i : ℕ, (h : i < code.length) → full[base + i]? = some (code[i]'h)

private theorem isSubProgAt_append_split {R : ℕ} {full a b : List (SRInstr R)} {base : ℕ}
    (h : IsSubProgAt full base (a ++ b)) :
    IsSubProgAt full base a ∧ IsSubProgAt full (base + a.length) b := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h1 := h i (by simp; omega); rwa [List.getElem_append_left hi] at h1
  · have h1 := h (a.length + j) (by simp; omega)
    rw [← Nat.add_assoc] at h1
    simpa [List.getElem_append_right (Nat.le_add_right a.length j)] using h1

private theorem srStep_at_subProg {R : ℕ} {full : List (SRInstr R)} {base : ℕ} {ins : SRInstr R}
    (h : IsSubProgAt full base [ins]) : full[base]? = some ins := by
  simpa using h 0 (Nat.zero_lt_succ 0)

/-- Compilation soundness of `WProg.compile`: every well-formed `p : WProg R` whose `eval` peak
fits below `2 ^ S` either runs to `base + (p.compile base).length` with exact `eval` output state
in `≤ (p.eval w ip regs).steps` macro-steps (`ok = true`), or reaches a rejecting instruction in
`≤ (p.eval w ip regs).steps` macro-steps (`ok = false`). -/
theorem WProg.compile_runs {R : ℕ} (full : List (SRInstr R)) (w : List Bool) (S : ℕ) :
    ∀ (p : WProg R) (base ip : ℕ) (regs : Fin R → ℕ),
      p.WF = true →
      IsSubProgAt full base (p.compile base) →
      ip ≤ w.length + 1 →
      (p.eval w ip regs).peak < 2 ^ S →
      ((p.eval w ip regs).ok = true →
        ∃ t ≤ (p.eval w ip regs).steps,
          SRRunsTo full w S t ⟨base, ip, regs⟩
            ⟨base + (p.compile base).length, (p.eval w ip regs).inPos, (p.eval w ip regs).regs⟩) ∧
      ((p.eval w ip regs).ok = false →
        ∃ t ≤ (p.eval w ip regs).steps, ∃ cEnd : SRCfg R,
          SRRunsTo full w S t ⟨base, ip, regs⟩ cEnd ∧ srStep full w cEnd = .rej) := by
  intro p
  induction p with
  | skip =>
    intro base ip regs _ _ hip hpk
    refine ⟨fun _ => ?_, fun h => by simp [WProg.eval] at h⟩
    dsimp only [WProg.eval, WProg.compile, List.length_nil, Nat.add_zero]
    exact ⟨0, le_rfl, .refl _ hip (fun r => lt_of_le_of_lt (regs_le_maxRegVal regs r) hpk)⟩
  | fail =>
    intro base ip regs _ hsub hip hpk
    refine ⟨fun h => by simp [WProg.eval] at h, fun _ => ?_⟩
    have h0 := srStep_at_subProg hsub
    exact ⟨0, le_rfl, ⟨base, ip, regs⟩,
      .refl _ hip (fun r => lt_of_le_of_lt (regs_le_maxRegVal regs r) hpk),
      by simp [srStep, h0]⟩
  | moveIn d =>
    intro base ip regs _ hsub hip hpk
    refine ⟨fun _ => ?_, fun h => by simp [WProg.eval] at h⟩
    dsimp only [WProg.eval, WProg.compile, List.length_singleton]
    have h0 := srStep_at_subProg hsub
    have hsp : ∀ r, regs r < 2 ^ S := fun r => lt_of_le_of_lt (regs_le_maxRegVal regs r) hpk
    exact ⟨1, le_rfl, .step hip hsp (by simp [srStep, h0])
      (.refl _ (PNP.SHL65OfflineSpaceTMCore.moveInput_le w.length ip d hip) hsp)⟩
  | setZero r =>
    intro base ip regs _ hsub hip hpk
    refine ⟨fun _ => ?_, fun h => by simp [WProg.eval] at h⟩
    dsimp only [WProg.eval, WProg.compile, List.length_singleton]
    have h0 := srStep_at_subProg hsub
    have hsp1 : ∀ r', regs r' < 2 ^ S := fun r' =>
      lt_of_le_of_lt (le_trans (regs_le_maxRegVal regs r') (le_max_left _ _)) hpk
    have hsp2 : ∀ r', Function.update regs r 0 r' < 2 ^ S := fun r' =>
      lt_of_le_of_lt (le_trans (regs_le_maxRegVal _ r') (le_max_right _ _)) hpk
    exact ⟨1, le_rfl, .step hip hsp1 (by simp [srStep, h0]) (.refl _ hip hsp2)⟩
  | inc r =>
    intro base ip regs _ hsub hip hpk
    refine ⟨fun _ => ?_, fun h => by simp [WProg.eval] at h⟩
    dsimp only [WProg.eval, WProg.compile, List.length_singleton]
    have h0 := srStep_at_subProg hsub
    have hsp1 : ∀ r', regs r' < 2 ^ S := fun r' =>
      lt_of_le_of_lt (le_trans (regs_le_maxRegVal regs r') (le_max_left _ _)) hpk
    have hsp2 : ∀ r', Function.update regs r (regs r + 1) r' < 2 ^ S := fun r' =>
      lt_of_le_of_lt (le_trans (regs_le_maxRegVal _ r') (le_max_right _ _)) hpk
    exact ⟨1, le_rfl, .step hip hsp1 (by simp [srStep, h0]) (.refl _ hip hsp2)⟩
  | seq p q ihP ihQ =>
    intro base ip regs hwf hsub hip hpk
    simp only [WProg.WF, Bool.and_eq_true] at hwf
    obtain ⟨hsubP, hsubQ⟩ := isSubProgAt_append_split hsub
    by_cases hok1 : (p.eval w ip regs).ok = true
    · have hpkP : (p.eval w ip regs).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; simp only [hok1, ↓reduceIte] at hpk
        exact lt_of_le_of_lt (le_max_left _ _) hpk
      have hpkQ : (q.eval w (p.eval w ip regs).inPos (p.eval w ip regs).regs).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; simp only [hok1, ↓reduceIte] at hpk
        exact lt_of_le_of_lt (le_max_right _ _) hpk
      obtain ⟨t1, ht1, hrun1⟩ := (ihP base ip regs hwf.1 hsubP hip hpkP).1 hok1
      have hip1 := WProg.eval_inPos_le w p ip regs hip
      have hq := ihQ (base + (p.compile base).length)
        (p.eval w ip regs).inPos (p.eval w ip regs).regs hwf.2 hsubQ hip1 hpkQ
      refine ⟨fun hok => ?_, fun hok => ?_⟩
      · have hok2 : (q.eval w (p.eval w ip regs).inPos (p.eval w ip regs).regs).ok = true := by
          dsimp only [WProg.eval] at hok; simpa [hok1] using hok
        obtain ⟨t2, ht2, hrun2⟩ := hq.1 hok2
        dsimp only [WProg.eval]; simp only [hok1, ↓reduceIte]
        exact ⟨t1 + t2, Nat.add_le_add ht1 ht2,
          by simpa [WProg.compile, List.length_append, Nat.add_assoc] using hrun1.trans hrun2⟩
      · have hok2 : (q.eval w (p.eval w ip regs).inPos (p.eval w ip regs).regs).ok = false := by
          dsimp only [WProg.eval] at hok; simpa [hok1] using hok
        obtain ⟨t2, ht2, cEnd, hrun2, hrej⟩ := hq.2 hok2
        dsimp only [WProg.eval]; simp only [hok1, ↓reduceIte]
        exact ⟨t1 + t2, Nat.add_le_add ht1 ht2, cEnd, hrun1.trans hrun2, hrej⟩
    · have hok1f := Bool.eq_false_iff.mpr hok1
      have hpkP : (p.eval w ip regs).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; simpa [hok1f] using hpk
      refine ⟨fun hok => by dsimp only [WProg.eval] at hok; simp [hok1f] at hok, fun _ => ?_⟩
      dsimp only [WProg.eval]; simp only [hok1f, Bool.false_eq_true, ↓reduceIte]
      exact (ihP base ip regs hwf.1 hsubP hip hpkP).2 hok1f
  | ifIn pL p0 p1 pR ihL ih0 ih1 ihR =>
    intro base ip regs hwf hsub hip hpk
    simp only [WProg.WF, Bool.and_eq_true] at hwf
    let bL := base + 1; let cL := pL.compile bL
    let b0 := bL + cL.length + 1; let c0 := p0.compile b0
    let b1 := b0 + c0.length + 1; let c1 := p1.compile b1
    let bR := b1 + c1.length + 1; let cR := pR.compile bR
    let endPC := bR + cR.length
    have hend : base + ((WProg.ifIn pL p0 p1 pR).compile base).length = endPC := by
      simp [WProg.compile, bL, cL, b0, c0, b1, c1, bR, cR, endPC]; omega
    have hcomp_eq : (WProg.ifIn pL p0 p1 pR).compile base =
        [.branchIn bL b0 b1 bR] ++ (cL ++ ([.moveIn .stay endPC] ++
          (c0 ++ ([.moveIn .stay endPC] ++ (c1 ++ ([.moveIn .stay endPC] ++ cR)))))) := by
      simp [WProg.compile, bL, cL, b0, c0, b1, c1, bR, cR, endPC, List.append_assoc]
    rw [hcomp_eq] at hsub
    obtain ⟨hBr, hs1⟩ := isSubProgAt_append_split hsub
    obtain ⟨hsL, hs2⟩ := isSubProgAt_append_split hs1
    obtain ⟨hjL, hs3⟩ := isSubProgAt_append_split hs2
    obtain ⟨hs0, hs4⟩ := isSubProgAt_append_split hs3
    obtain ⟨hj0, hs5⟩ := isSubProgAt_append_split hs4
    obtain ⟨hs1c, hs6⟩ := isSubProgAt_append_split hs5
    obtain ⟨hj1, hsR⟩ := isSubProgAt_append_split hs6
    have hsp0 : ∀ r, regs r < 2 ^ S := fun r =>
      lt_of_le_of_lt (le_trans (regs_le_maxRegVal regs r) (le_max_left _ _))
        (by dsimp only [WProg.eval] at hpk; exact hpk)
    have h0 := srStep_at_subProg hBr
    have hbranch : ∀ (q : WProg R) (bq : ℕ),
        (((q.eval w ip regs).ok = true →
          ∃ t ≤ (q.eval w ip regs).steps,
            SRRunsTo full w S t ⟨bq, ip, regs⟩
              ⟨bq + (q.compile bq).length, (q.eval w ip regs).inPos, (q.eval w ip regs).regs⟩) ∧
        ((q.eval w ip regs).ok = false →
          ∃ t ≤ (q.eval w ip regs).steps, ∃ cEnd,
            SRRunsTo full w S t ⟨bq, ip, regs⟩ cEnd ∧ srStep full w cEnd = .rej)) →
        (bq + (q.compile bq).length = endPC ∨
          ∃ jIdx, jIdx = bq + (q.compile bq).length ∧
            IsSubProgAt full jIdx [.moveIn .stay endPC]) →
        srStep full w ⟨base, ip, regs⟩ = .next ⟨bq, ip, regs⟩ →
        (q.eval w ip regs).peak < 2 ^ S →
        ((q.eval w ip regs).ok = true →
          ∃ t ≤ (q.eval w ip regs).steps + 2,
            SRRunsTo full w S t ⟨base, ip, regs⟩
              ⟨endPC, (q.eval w ip regs).inPos, (q.eval w ip regs).regs⟩) ∧
        ((q.eval w ip regs).ok = false →
          ∃ t ≤ (q.eval w ip regs).steps + 2, ∃ cEnd,
            SRRunsTo full w S t ⟨base, ip, regs⟩ cEnd ∧ srStep full w cEnd = .rej) := by
      intro q bq hq hjmp hst1 hqpk
      refine ⟨fun hok => ?_, fun hok => ?_⟩
      · obtain ⟨tq, htq, hrq⟩ := hq.1 hok
        have hip' := WProg.eval_inPos_le w q ip regs hip
        have hsp' : ∀ r, (q.eval w ip regs).regs r < 2 ^ S := fun r =>
          lt_of_le_of_lt (le_trans (regs_le_maxRegVal _ r)
            ((WProg.eval_peak_bounds w q ip regs).2 hok)) hqpk
        rcases hjmp with heq | ⟨jIdx, hjEq, hj⟩
        · rw [heq] at hrq; exact ⟨tq + 1, by omega, .step hip hsp0 hst1 hrq⟩
        · have hj_at := srStep_at_subProg hj
          rw [hjEq] at hj_at
          have hr_end : SRRunsTo full w S 1
              ⟨bq + (q.compile bq).length, (q.eval w ip regs).inPos, (q.eval w ip regs).regs⟩
              ⟨endPC, (q.eval w ip regs).inPos, (q.eval w ip regs).regs⟩ :=
            .step hip' hsp' (by simp [srStep, hj_at, PNP.SHL65OfflineSpaceTMCore.moveInput])
              (.refl _ hip' hsp')
          exact ⟨(tq + 1) + 1, by omega, .step hip hsp0 hst1 (hrq.trans hr_end)⟩
      · obtain ⟨tq, htq, cEnd, hrq, hrej⟩ := hq.2 hok
        exact ⟨tq + 1, by omega, cEnd, .step hip hsp0 hst1 hrq, hrej⟩
    rw [hend]
    simp only [List.length_singleton] at hsL hjL hs0 hj0 hs1c hj1 hsR
    have hs0' : IsSubProgAt full b0 (p0.compile b0) := by
      have heq : base + 1 + cL.length + 1 = b0 := by dsimp [bL, b0]
      rwa [heq] at hs0
    have hs1' : IsSubProgAt full b1 (p1.compile b1) := by
      have heq : base + 1 + cL.length + 1 + c0.length + 1 = b1 := by dsimp [bL, b0, b1]
      rwa [heq] at hs1c
    have hsR' : IsSubProgAt full bR (pR.compile bR) := by
      have heq : base + 1 + cL.length + 1 + c0.length + 1 + c1.length + 1 = bR := by
        dsimp [bL, b0, b1, bR]
      rwa [heq] at hsR
    cases hsym : PNP.SHL65OfflineSpaceTMCore.inputSymAt w ip with
    | leftEnd =>
      have hpk' : (pL.eval w ip regs).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; rw [hsym] at hpk
        exact lt_of_le_of_lt (le_max_right _ _) hpk
      dsimp only [WProg.eval]; rw [hsym]
      exact hbranch pL bL (ihL bL ip regs hwf.1.1.1 hsL hip hpk')
        (Or.inr ⟨_, by dsimp [bL, cL], hjL⟩) (by simp [srStep, h0, hsym]) hpk'
    | rightEnd =>
      have hpk' : (pR.eval w ip regs).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; rw [hsym] at hpk
        exact lt_of_le_of_lt (le_max_right _ _) hpk
      dsimp only [WProg.eval]; rw [hsym]
      exact hbranch pR bR (ihR bR ip regs hwf.2 hsR' hip hpk')
        (Or.inl rfl) (by simp [srStep, h0, hsym]) hpk'
    | sym s =>
      cases s
      · have hpk' : (p0.eval w ip regs).peak < 2 ^ S := by
          dsimp only [WProg.eval] at hpk; rw [hsym] at hpk
          exact lt_of_le_of_lt (le_max_right _ _) hpk
        dsimp only [WProg.eval]; rw [hsym]
        exact hbranch p0 b0 (ih0 b0 ip regs hwf.1.1.2 hs0' hip hpk')
          (Or.inr ⟨_, by dsimp [bL, b0, c0], hj0⟩) (by simp [srStep, h0, hsym]) hpk'
      · have hpk' : (p1.eval w ip regs).peak < 2 ^ S := by
          dsimp only [WProg.eval] at hpk; rw [hsym] at hpk
          exact lt_of_le_of_lt (le_max_right _ _) hpk
        dsimp only [WProg.eval]; rw [hsym]
        exact hbranch p1 b1 (ih1 b1 ip regs hwf.1.2 hs1' hip hpk')
          (Or.inr ⟨_, by dsimp [bL, b0, b1, c1], hj1⟩) (by simp [srStep, h0, hsym]) hpk'
  | ifDec r pZ pP ihZ ihP =>
    intro base ip regs hwf hsub hip hpk
    simp only [WProg.WF, Bool.and_eq_true] at hwf
    let bZ := base + 1; let cZ := pZ.compile bZ
    let bP := bZ + cZ.length + 1; let cP := pP.compile bP
    let endPC := bP + cP.length
    have hend : base + ((WProg.ifDec r pZ pP).compile base).length = endPC := by
      simp [WProg.compile, bZ, cZ, bP, cP, endPC]; omega
    have hcomp_eq : (WProg.ifDec r pZ pP).compile base =
        [.decBranch r bZ bP] ++ (cZ ++ ([.moveIn .stay endPC] ++ cP)) := by
      simp [WProg.compile, bZ, cZ, bP, cP, endPC, List.append_assoc]
    rw [hcomp_eq] at hsub
    obtain ⟨hBr, hs1⟩ := isSubProgAt_append_split hsub
    obtain ⟨hsZ, hs2⟩ := isSubProgAt_append_split hs1
    obtain ⟨hjZ, hsP⟩ := isSubProgAt_append_split hs2
    simp only [List.length_singleton] at hsZ hjZ hsP
    have h0 := srStep_at_subProg hBr
    rw [hend]
    by_cases hz : regs r = 0
    · have hpkZ : (pZ.eval w ip regs).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; simp only [hz, ↓reduceIte] at hpk
        exact lt_of_le_of_lt (le_max_right _ _) hpk
      have hsp0 : ∀ r', regs r' < 2 ^ S := fun r' =>
        lt_of_le_of_lt (regs_le_maxRegVal regs r')
          (by dsimp only [WProg.eval] at hpk; simp only [hz, ↓reduceIte] at hpk
              exact lt_of_le_of_lt (le_max_left _ _) hpk)
      have hZ := ihZ bZ ip regs hwf.1 hsZ hip hpkZ
      have hst1 : srStep full w ⟨base, ip, regs⟩ = .next ⟨bZ, ip, regs⟩ := by
        simp [srStep, h0, hz]
      dsimp only [WProg.eval]; simp only [hz, ↓reduceIte]
      refine ⟨fun hok => ?_, fun hok => ?_⟩
      · obtain ⟨tZ, htZ, hrZ⟩ := hZ.1 hok
        have hip' := WProg.eval_inPos_le w pZ ip regs hip
        have hsp' : ∀ r', (pZ.eval w ip regs).regs r' < 2 ^ S := fun r' =>
          lt_of_le_of_lt (le_trans (regs_le_maxRegVal _ r')
            ((WProg.eval_peak_bounds w pZ ip regs).2 hok)) hpkZ
        have hj_at := srStep_at_subProg hjZ
        have hr_end : SRRunsTo full w S 1
            ⟨bZ + cZ.length, (pZ.eval w ip regs).inPos, (pZ.eval w ip regs).regs⟩
            ⟨endPC, (pZ.eval w ip regs).inPos, (pZ.eval w ip regs).regs⟩ :=
          .step hip' hsp' (by simp [srStep, bZ, hj_at, PNP.SHL65OfflineSpaceTMCore.moveInput])
            (.refl _ hip' hsp')
        exact ⟨(tZ + 1) + 1, by omega, .step hip hsp0 hst1 (hrZ.trans hr_end)⟩
      · obtain ⟨tZ, htZ, cEnd, hrZ, hrej⟩ := hZ.2 hok
        exact ⟨tZ + 1, by omega, cEnd, .step hip hsp0 hst1 hrZ, hrej⟩
    · have hpkP : (pP.eval w ip (Function.update regs r (regs r - 1))).peak < 2 ^ S := by
        dsimp only [WProg.eval] at hpk; simp only [hz, ↓reduceIte] at hpk
        exact lt_of_le_of_lt (le_max_right _ _) hpk
      have hsp0 : ∀ r', regs r' < 2 ^ S := fun r' =>
        lt_of_le_of_lt (regs_le_maxRegVal regs r')
          (by dsimp only [WProg.eval] at hpk; simp only [hz, ↓reduceIte] at hpk
              exact lt_of_le_of_lt (le_max_left _ _) hpk)
      have hsP' : IsSubProgAt full bP (pP.compile bP) := hsP
      have hP := ihP bP ip (Function.update regs r (regs r - 1)) hwf.2 hsP' hip hpkP
      have hst1 : srStep full w ⟨base, ip, regs⟩ =
          .next ⟨bP, ip, Function.update regs r (regs r - 1)⟩ := by
        simp [srStep, h0, hz]
      dsimp only [WProg.eval]; simp only [hz, ↓reduceIte]
      refine ⟨fun hok => ?_, fun hok => ?_⟩
      · obtain ⟨tP, htP, hrP⟩ := hP.1 hok
        exact ⟨tP + 1, by omega, .step hip hsp0 hst1 hrP⟩
      · obtain ⟨tP, htP, cEnd, hrP, hrej⟩ := hP.2 hok
        exact ⟨tP + 1, by omega, cEnd, .step hip hsp0 hst1 hrP, hrej⟩
  | loopDec r body ihB =>
    intro base ip regs hwf hsub hip hpk
    simp only [WProg.WF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
    let cb := body.compile (base + 1)
    let exitPC := base + 1 + cb.length + 1
    have hend : base + ((WProg.loopDec r body).compile base).length = exitPC := by
      simp [WProg.compile, cb, exitPC]; omega
    have hcomp_eq : (WProg.loopDec r body).compile base =
        [.decBranch r exitPC (base + 1)] ++ (cb ++ [.moveIn .stay base]) := by
      simp [WProg.compile, cb, exitPC, List.append_assoc]
    rw [hcomp_eq] at hsub
    obtain ⟨hDec, hs1⟩ := isSubProgAt_append_split hsub
    obtain ⟨hsB, hjBack⟩ := isSubProgAt_append_split hs1
    simp only [List.length_singleton] at hsB hjBack
    have h0 := srStep_at_subProg hDec
    have hj_at := srStep_at_subProg hjBack
    rw [hend]
    have haux : ∀ (k curIp : ℕ) (curRegs : Fin R → ℕ) (st pk : ℕ),
        curRegs r = k → curIp ≤ w.length + 1 →
        (wLoopAux (body.eval w) r k curIp curRegs st pk).peak < 2 ^ S →
        ((wLoopAux (body.eval w) r k curIp curRegs st pk).ok = true →
          ∃ t, st + t ≤ (wLoopAux (body.eval w) r k curIp curRegs st pk).steps ∧
            SRRunsTo full w S t ⟨base, curIp, curRegs⟩
              ⟨exitPC, (wLoopAux (body.eval w) r k curIp curRegs st pk).inPos,
                (wLoopAux (body.eval w) r k curIp curRegs st pk).regs⟩) ∧
        ((wLoopAux (body.eval w) r k curIp curRegs st pk).ok = false →
          ∃ t, st + t ≤ (wLoopAux (body.eval w) r k curIp curRegs st pk).steps ∧ ∃ cEnd,
            SRRunsTo full w S t ⟨base, curIp, curRegs⟩ cEnd ∧ srStep full w cEnd = .rej) := by
      intro k; induction k with
      | zero =>
        intro curIp curRegs st pk hr0 hcip hpk0
        refine ⟨fun _ => ?_, fun h => by simp [wLoopAux] at h⟩
        dsimp only [wLoopAux] at hpk0 ⊢
        have hsp : ∀ r', curRegs r' < 2 ^ S := fun r' =>
          lt_of_le_of_lt (le_trans (regs_le_maxRegVal curRegs r') (le_max_right _ _)) hpk0
        exact ⟨1, le_rfl, .step hcip hsp (by simp [srStep, h0, hr0]) (.refl _ hcip hsp)⟩
      | succ k ih =>
        intro curIp curRegs st pk hrk hcip hpk0
        have hpk_sub : max (max pk (max (maxRegVal curRegs)
              (maxRegVal (Function.update curRegs r (curRegs r - 1)))))
            (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).peak ≤
            (wLoopAux (body.eval w) r (k + 1) curIp curRegs st pk).peak := by
          dsimp only [wLoopAux]
          split_ifs
          · exact (wLoopAux_peak_ge (body.eval w) r k _ _ _ _).1
          · exact le_rfl
        have hpk_max := lt_of_le_of_lt hpk_sub hpk0
        have hsp_cur : ∀ r', curRegs r' < 2 ^ S := fun r' =>
          lt_of_le_of_lt (regs_le_maxRegVal curRegs r')
            (lt_of_le_of_lt (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _))) hpk_max)
        have hB := ihB (base + 1) curIp (Function.update curRegs r (curRegs r - 1)) hwf.2 hsB hcip
          (lt_of_le_of_lt (le_max_right _ _) hpk_max)
        have hne0 : curRegs r ≠ 0 := by omega
        have hst1 : srStep full w ⟨base, curIp, curRegs⟩ =
            .next ⟨base + 1, curIp, Function.update curRegs r (curRegs r - 1)⟩ := by
          simp [srStep, h0, hne0]
        by_cases hokB : (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).ok = true
        · obtain ⟨tB, htB, hrB⟩ := hB.1 hokB
          have hipB := WProg.eval_inPos_le w body curIp
            (Function.update curRegs r (curRegs r - 1)) hcip
          have hspB : ∀ r',
              (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs r' < 2 ^ S :=
            fun r' => lt_of_le_of_lt (le_trans (regs_le_maxRegVal _ r')
              ((WProg.eval_peak_bounds w body curIp
                (Function.update curRegs r (curRegs r - 1))).2 hokB))
              (lt_of_le_of_lt (le_max_right _ _) hpk_max)
          have hrB_r : (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs r = k := by
            rw [WProg.eval_preserves_unwritten w r body curIp
              (Function.update curRegs r (curRegs r - 1)) hwf.1]
            simp [hrk]
          have hr_back : SRRunsTo full w S 1
              ⟨base + 1 + cb.length,
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).inPos,
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs⟩
              ⟨base,
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).inPos,
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs⟩ :=
            .step hipB hspB (by simp [srStep, hj_at, PNP.SHL65OfflineSpaceTMCore.moveInput])
              (.refl _ hipB hspB)
          have hpk_rec :
              (wLoopAux (body.eval w) r k
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).inPos
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs
                (st + (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).steps + 2)
                (max (max pk (max (maxRegVal curRegs)
                  (maxRegVal (Function.update curRegs r (curRegs r - 1)))))
                  (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).peak)).peak <
                2 ^ S := by
            dsimp only [wLoopAux] at hpk0; simpa [hokB] using hpk0
          have hnext := ih _ _ _ _ hrB_r hipB hpk_rec
          refine ⟨fun hok => ?_, fun hok => ?_⟩
          · have hokK : (wLoopAux (body.eval w) r k
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).inPos
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs
                (st + (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).steps + 2)
                (max (max pk (max (maxRegVal curRegs)
                  (maxRegVal (Function.update curRegs r (curRegs r - 1)))))
                  (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).peak)).ok = true := by
              dsimp only [wLoopAux] at hok; simpa [hokB] using hok
            obtain ⟨tK, htK, hrK⟩ := hnext.1 hokK
            dsimp only [wLoopAux]; simp only [hokB, ↓reduceIte]
            refine ⟨1 + (tB + 1 + tK), by omega, ?_⟩
            rw [show 1 + (tB + 1 + tK) = ((tB + 1) + tK) + 1 by omega]
            exact .step hcip hsp_cur hst1 ((hrB.trans hr_back).trans hrK)
          · have hokK : (wLoopAux (body.eval w) r k
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).inPos
                (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).regs
                (st + (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).steps + 2)
                (max (max pk (max (maxRegVal curRegs)
                  (maxRegVal (Function.update curRegs r (curRegs r - 1)))))
                  (body.eval w curIp (Function.update curRegs r (curRegs r - 1))).peak)).ok = false := by
              dsimp only [wLoopAux] at hok; simpa [hokB] using hok
            obtain ⟨tK, htK, cEnd, hrK, hrej⟩ := hnext.2 hokK
            dsimp only [wLoopAux]; simp only [hokB, ↓reduceIte]
            refine ⟨1 + (tB + 1 + tK), by omega, cEnd, ?_, hrej⟩
            rw [show 1 + (tB + 1 + tK) = ((tB + 1) + tK) + 1 by omega]
            exact .step hcip hsp_cur hst1 ((hrB.trans hr_back).trans hrK)
        · have hokBf := Bool.eq_false_iff.mpr hokB
          refine ⟨fun hok => by dsimp only [wLoopAux] at hok; simp [hokBf] at hok, fun _ => ?_⟩
          obtain ⟨tB, htB, cEnd, hrB, hrej⟩ := hB.2 hokBf
          dsimp only [wLoopAux]; simp only [hokBf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨tB + 1, by omega, cEnd, .step hcip hsp_cur hst1 hrB, hrej⟩
    have h0_res := haux (regs r) ip regs 0 (maxRegVal regs) rfl hip hpk
    dsimp only [WProg.eval]
    exact ⟨fun hok => by obtain ⟨t, ht, hr⟩ := h0_res.1 hok; exact ⟨t, by omega, hr⟩,
      fun hok => by obtain ⟨t, ht, cEnd, hr, hrej⟩ := h0_res.2 hok; exact ⟨t, by omega, cEnd, hr, hrej⟩⟩

/-- Compile a top-level `WProg R` into a `Type 0` `ClockedOfflineSpaceTM` by appending `[.accept]`. -/
noncomputable def WProg.toClockedOfflineTM {R : ℕ} (p : WProg R) : ClockedOfflineSpaceTM :=
  canonicalizeOfflineTM (srToOfflineTM (p.compile 0 ++ [.accept]))

/-- **Master `WProg` → `SHL65.OfflineSpaceTM` Compilation Theorem (`WProg.toClockedOfflineTM_spec`):**
For any well-formed `p : WProg R`, input `w : List Bool`, and space parameter `S : ℕ` such that
`(p.eval w 0 (fun _ => 0)).peak < 2 ^ S`, the compiled `M := p.toClockedOfflineTM` halts in
`M.tm.accept` (when `ok = true`) or `M.tm.reject` (when `ok = false`) within `T` steps for every
`T ≥ (p.eval w 0 (fun _ => 0)).steps * (2 * S + 5) + 2`, while visiting at most `S + 1` work-tape
cells (`UsesAtMostSpace M.tm w (S + 1)`). -/
theorem WProg.toClockedOfflineTM_spec {R : ℕ} (p : WProg R) (hwf : p.WF = true)
    (w : List Bool) (S T : ℕ)
    (hpk : (p.eval w 0 (fun _ => 0)).peak < 2 ^ S)
    (hT : (p.eval w 0 (fun _ => 0)).steps * (2 * S + 5) + 2 ≤ T) :
    let M := p.toClockedOfflineTM
    let ok := (p.eval w 0 (fun _ => 0)).ok
    (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w T).state =
      (if ok then M.tm.accept else M.tm.reject) ∧
    PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace M.tm w (S + 1) := by
  intro M ok
  let full := p.compile 0 ++ [.accept]
  have hsub : IsSubProgAt full 0 (p.compile 0) := fun i hi => by
    simp only [Nat.zero_add, full, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hruns := WProg.compile_runs full w S p 0 0 (fun _ => 0) hwf hsub (Nat.zero_le _) hpk
  cases hok : (p.eval w 0 (fun _ => 0)).ok with
  | true =>
    obtain ⟨t, ht, hrun⟩ := hruns.1 hok
    have hacc : srStep full w
        ⟨0 + (p.compile 0).length, (p.eval w 0 (fun _ => 0)).inPos,
          (p.eval w 0 (fun _ => 0)).regs⟩ = .acc := by
      have hat : full[(p.compile 0).length]? = some .accept := by simp [full]
      simp [srStep, hat]
    obtain ⟨hst_t, hsp⟩ := srToOfflineTM_halts_and_space full w (acc := true) hrun hacc
    obtain ⟨hst_c, hsp_c⟩ := canonicalizeOfflineTM_spec (srToOfflineTM full) w
      (t * (2 * S + 5) + 2) (S + 1) true hst_t hsp
    have htle : t * (2 * S + 5) + 2 ≤ T :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) 2) hT
    have hhalt : M.tm.isHalting
        (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w (t * (2 * S + 5) + 2)).state :=
      Or.inl hst_c
    rw [PNP.SHL65OfflineSpaceTMCore.runCfg_eq_of_isHalting M.tm w hhalt htle]
    simpa [ok, hok] using ⟨hst_c, hsp_c⟩
  | false =>
    obtain ⟨t, ht, cEnd, hrun, hrej⟩ := hruns.2 hok
    obtain ⟨hst_t, hsp⟩ := srToOfflineTM_halts_and_space full w (acc := false) hrun hrej
    obtain ⟨hst_c, hsp_c⟩ := canonicalizeOfflineTM_spec (srToOfflineTM full) w
      (t * (2 * S + 5) + 2) (S + 1) false hst_t hsp
    have htle : t * (2 * S + 5) + 2 ≤ T :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) 2) hT
    have hhalt : M.tm.isHalting
        (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w (t * (2 * S + 5) + 2)).state :=
      Or.inr hst_c
    rw [PNP.SHL65OfflineSpaceTMCore.runCfg_eq_of_isHalting M.tm w hhalt htle]
    simpa [ok, hok] using ⟨hst_c, hsp_c⟩

end OfflineSpaceTMCompiler

end PNP.ClockedFL93InteractiveAndATISPRepair
