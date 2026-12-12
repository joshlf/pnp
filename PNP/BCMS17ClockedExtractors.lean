/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS17ClockedVerifierCore

/-!
# Clocked `LQU+-Res` Verifier & `Type 0` `BMPolyTimeFn` Interpolant Extractors (`PNP.BCMS17ClockedExtractors`)

Completes the concrete `Type 0` clocked `BinaryMachine` infrastructure for Beyersdorff, Chew,
Mahajan, and Shukla, *"Feasible Interpolation for QBF Resolution Calculi"*
(LMCS 13(2:7), 2017, `https://doi.org/10.23638/LMCS-13(2:7)2017` ; ICALP 2015,
`https://doi.org/10.1007/978-3-662-47672-7_15` ; arXiv:1611.01328; ECCC TR15-059):

1. **Clocked `LQU+-Res` QBF Proof System (`lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord`):**
   - Step-by-step `CorePolyTimeFn` verifier `checkLQUPlusProofW` over canonical `PCNF` and
     `LQUPlusProof` binary words, lifted via `corePolyTimeFn_bool_to_inP` to a genuine clocked
     `BinaryMachine` verifier `lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord`.
   - Proves exact soundness (`lquPlusQBFVerifier_accepts_sound`), unconditional completeness
     (`lquPlusQBFVerifier_complete_lquPlus`, via `lquPlus_complete`), polynomial bit-length upper
     bound on `encodePCNFW (cliqueCoCliquePCNF n k)`, exponential proof-word lower bound
     `2 ^ t ≤ 2 * pf.length`, and `lquPlusQBFVerifier_not_polyBounded : ¬ PolyBoundedFor lquPlusQBFVerifier`.
2. **Clocked `Type 0` `BMPolyTimeFn` Circuit Extractors (`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`):**
   - Binary word codecs for `InterpCircuit`, `MonotoneCircuit`, `LQUSplitSpec`, `IRSplitSpec`, and
     `IRMCalcProof`, together with clocked `BMPolyTimeFn` extractors agreeing bit-for-bit with
     `extractLQUPlusSpecInterpolant`, `extractLQUPlusSpecMonoInterpolant`,
     `extractIRMSpecInterpolant`, and `extractIRMSpecMonoInterpolant` (covering both `SplitPCNF`
     and selector `F^b` instances).
-/

namespace PNP.BCMS17ClockedExtractors

open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.BCMS17LQUPlusAndSubsumptionCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BCMS16QBFCPMonotoneInterpolation
open PNP.BCMS17QBFResFeasibleInterpolation
open PNP.BCMS17IRMCalcInterpolationAndDuality
open PNP.BCMS17CliqueCoCliqueAndStrategyInterp
open PNP.BCMS17ClockedVerifierCore
open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.DAGResolutionWordCore

/-! ## Section 1: Clocked `LQU+-Res` Verifier (`ClockedVerifierFor falsePCNFWord`) & `¬ PolyBoundedFor` -/

/-- Extract the encoded derived `LDClause` from an encoded `LDStep`. -/
def ldStepClauseW (stW : BWord) : BWord :=
  let tag := fstWord stW
  if tag == [false] then normLDClauseW (ldClauseFromQClauseW (sndWord stW))
  else if tag == [true, false] then sndWord (sndWord (sndWord stW))
  else sndWord (sndWord (sndWord (sndWord stW)))

/-- Exact agreement of `ldStepClauseW` with `encodeLDClauseW s.clause`. -/
theorem ldStepClauseW_encode (s : LDStep) :
    ldStepClauseW (encodeLDStepW s) = encodeLDClauseW s.clause := by
  cases s with
  | axiomClause c =>
      simp only [ldStepClauseW, encodeLDStepW, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, LDStep.clause, ldClauseFromQClauseW_encode,
        normLDClauseW_encode]
  | univRed u idx c =>
      simp only [ldStepClauseW, encodeLDStepW, fstWord_pairWord, sndWord_pairWord, LDStep.clause]
      rfl
  | ldResolve piv iL iR c =>
      simp only [ldStepClauseW, encodeLDStepW, fstWord_pairWord, sndWord_pairWord, LDStep.clause]
      rfl

/-- Linear bit-length bound for `ldStepClauseW` on arbitrary words. -/
theorem ldStepClauseW_length_le (stW : BWord) : (ldStepClauseW stW).length ≤ 98 * stW.length := by
  dsimp only [ldStepClauseW]
  split
  · have h1 := normLDClauseW_length_le (ldClauseFromQClauseW (sndWord stW))
    have h2 := ldClauseFromQClauseW_length_le (sndWord stW)
    have h3 := sndWord_length_le stW
    omega
  · split
    · have h1 := sndWord_length_le (sndWord (sndWord stW))
      have h2 := sndWord_length_le (sndWord stW)
      have h3 := sndWord_length_le stW
      omega
    · have h1 := sndWord_length_le (sndWord (sndWord (sndWord stW)))
      have h2 := sndWord_length_le (sndWord (sndWord stW))
      have h3 := sndWord_length_le (sndWord stW)
      have h4 := sndWord_length_le stW
      omega

/-- `ldStepClauseW` preserves `CorePolyTimeFn`. -/
theorem core_ldStepClauseW {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => ldStepClauseW (f u)) :=
  core_iteBool (core_eq (core_fst_of hf) (core_const [false]))
    (core_normLDClauseW (core_ldClauseFromQClauseW (core_snd_of hf)))
    (core_iteBool (core_eq (core_fst_of hf) (core_const [true, false]))
      (core_snd_of (core_snd_of (core_snd_of hf)))
      (core_snd_of (core_snd_of (core_snd_of (core_snd_of hf)))))

private def univRedLitOKW (lW p_u : BWord) : Bool :=
  let prW := fstWord p_u
  let uW := sndWord p_u
  !isExistVarW prW (sndWord lW) ||
  (isUnaryWordBool (levelOfW prW (sndWord lW)) &&
   isUnaryWordBool (levelOfW prW uW) &&
   decide ((levelOfW prW (sndWord lW)).length < (levelOfW prW uW).length))

private theorem core_univRedLitOKW :
    CorePolyTimeFn (fun q => [univRedLitOKW (fstWord q) (sndWord q)]) :=
  core_orW
    (core_notW (core_isExistVarW (core_fst_of core_snd) (core_snd_of core_fst)))
    (core_unaryLT_of
      (core_levelOfW (core_fst_of core_snd) (core_snd_of core_fst))
      (core_levelOfW (core_fst_of core_snd) (core_snd_of core_snd)))

/-- Word-level checker for `.axiomClause`. -/
def checkLDAxiomW (mW stW : BWord) : Bool :=
  (unpairWord stW).isSome && pairListMemW (sndWord stW) mW && isNonTautW (sndWord stW)

private theorem core_checkLDAxiomW {mFn stFn : BWord → BWord}
    (hm : CorePolyTimeFn mFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => [checkLDAxiomW (mFn u) (stFn u)]) :=
  core_andW (core_andW (core_unpair_isSome_of hst) (core_pairListMemW (core_snd_of hst) hm))
    (core_isNonTautW (core_snd_of hst))

/-- Word-level checker for `.univRed`. -/
def checkLDUnivRedW (pW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let uW := fstWord body
  let rest1 := sndWord body
  let idxW := fstWord rest1
  let cW := sndWord rest1
  let c0W := getRevWord prevLen prevRev idxW
  (unpairWord stW).isSome && (unpairWord body).isSome && (unpairWord rest1).isSome &&
  isUnaryWordBool uW &&
  (isUnaryWordBool idxW && isUnaryWordBool prevLen && decide (idxW.length < prevLen.length)) &&
  isUnivVarW pW uW &&
  pairListAllW univRedLitOKW c0W (pairWord pW uW) &&
  (cW == pairListFilterW (fun lW vW => sndWord lW != vW) c0W uW)

private theorem core_pairListAllW_ctx {xsFn ctxFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => [pairListAllW p (xsFn u) (ctxFn u)]) := by
  have hall := core_pairListAllW (p := fun item u => p item (sndWord u)) core_fst
    ((core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      rw [fstWord_pairWord, sndWord_pairWord])
  exact (core_comp hall (core_pair hxs hctx)).of_eq fun u => by
    rw [fstWord_pairWord]
    congr 1; dsimp only [pairListAllW]
    exact congrArg (· == [true]) (pairListFoldlW_congr fun _ _ => by rw [sndWord_pairWord])

private theorem core_pairListFilterW_ctx {xsFn ctxFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => pairListFilterW p (xsFn u) (ctxFn u)) := by
  have hfilt := core_pairListFilterW (p := fun item u => p item (sndWord u)) core_fst
    ((core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      rw [fstWord_pairWord, sndWord_pairWord])
  exact (core_comp hfilt (core_pair hxs hctx)).of_eq fun u => by
    dsimp only [pairListFilterW]
    rw [fstWord_pairWord]; congr 1
    exact pairListFoldlW_congr fun _ _ => by simp only [sndWord_pairWord]

private theorem core_checkLDUnivRedW {pFn plFn prFn stFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hpl : CorePolyTimeFn plFn)
    (hpr : CorePolyTimeFn prFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => [checkLDUnivRedW (pFn u) (plFn u) (prFn u) (stFn u)]) := by
  let fBody := core_snd_of hst
  let fU := core_fst_of fBody
  let fR1 := core_snd_of fBody
  let fIdx := core_fst_of fR1
  let fC := core_snd_of fR1
  let fC0 := core_getRevWord_of hpl hpr fIdx
  have hall := core_pairListAllW_ctx fC0 (core_pair hp fU) core_univRedLitOKW
  have hp_filt : CorePolyTimeFn (fun q => [sndWord (fstWord q) != sndWord q]) :=
    (core_notW (core_eq (core_snd_of core_fst) core_snd)).of_eq fun _ => by simp [bne]
  have hfilt := core_pairListFilterW_ctx (p := fun lW vW => sndWord lW != vW) fC0 fU hp_filt
  exact core_andW
    (core_andW
      (core_andW
        (core_andW
          (core_andW
            (core_andW
              (core_andW (core_unpair_isSome_of hst) (core_unpair_isSome_of fBody))
              (core_unpair_isSome_of fR1))
            (core_comp core_isUnaryWordBool fU))
          (core_unaryLT_of fIdx hpl))
        (core_isUnivVarW hp fU))
      hall)
    (core_eq fC hfilt)

/-- Word-level checker for `.ldResolve` (both existential and universal pivots in `LQU+-Res`). -/
def checkLDResolveW (pW prevLen prevRev stW : BWord) : Bool :=
  let body := sndWord stW
  let pivW := fstWord body
  let r1 := sndWord body
  let iLW := fstWord r1
  let r2 := sndWord r1
  let iRW := fstWord r2
  let cW := sndWord r2
  let cLW := getRevWord prevLen prevRev iLW
  let cRW := getRevWord prevLen prevRev iRW
  (unpairWord stW).isSome && (unpairWord body).isSome && (unpairWord r1).isSome &&
  (unpairWord r2).isSome &&
  isUnaryWordBool pivW &&
  (isUnaryWordBool iLW && isUnaryWordBool prevLen && decide (iLW.length < prevLen.length)) &&
  (isUnaryWordBool iRW && isUnaryWordBool prevLen && decide (iRW.length < prevLen.length)) &&
  isVarInPrefixW pW pivW &&
  pairListMemW (pairWord [false] pivW) cLW &&
  pairListMemW (pairWord [true] pivW) cRW &&
  pairListAllW (fun lW pv => sndWord lW != pv || fstWord lW == [false]) cLW pivW &&
  pairListAllW (fun lW pv => sndWord lW != pv || fstWord lW == [true]) cRW pivW &&
  ldResolveCompatW pW pivW cLW cRW &&
  (cW == ldMergeClausesW cLW cRW pivW)

private theorem core_checkLDResolveW {pFn plFn prFn stFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hpl : CorePolyTimeFn plFn)
    (hpr : CorePolyTimeFn prFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => [checkLDResolveW (pFn u) (plFn u) (prFn u) (stFn u)]) := by
  let fBody := core_snd_of hst
  let fPiv := core_fst_of fBody
  let fR1 := core_snd_of fBody
  let fIL := core_fst_of fR1
  let fR2 := core_snd_of fR1
  let fIR := core_fst_of fR2
  let fC := core_snd_of fR2
  let fCL := core_getRevWord_of hpl hpr fIL
  let fCR := core_getRevWord_of hpl hpr fIR
  have hpL_p : CorePolyTimeFn (fun q =>
      [sndWord (fstWord q) != sndWord q || fstWord (fstWord q) == [false]]) :=
    core_orW
      ((core_notW (core_eq (core_snd_of core_fst) core_snd)).of_eq fun _ => by simp [bne])
      (core_eq (core_fst_of core_fst) (core_const [false]))
  have hpR_p : CorePolyTimeFn (fun q =>
      [sndWord (fstWord q) != sndWord q || fstWord (fstWord q) == [true]]) :=
    core_orW
      ((core_notW (core_eq (core_snd_of core_fst) core_snd)).of_eq fun _ => by simp [bne])
      (core_eq (core_fst_of core_fst) (core_const [true]))
  have hallL := core_pairListAllW_ctx (p := fun lW pv => sndWord lW != pv || fstWord lW == [false])
    fCL fPiv hpL_p
  have hallR := core_pairListAllW_ctx (p := fun lW pv => sndWord lW != pv || fstWord lW == [true])
    fCR fPiv hpR_p
  exact core_andW
    (core_andW
      (core_andW
        (core_andW
          (core_andW
            (core_andW
              (core_andW
                (core_andW
                  (core_andW
                    (core_andW
                      (core_andW
                        (core_andW
                          (core_andW (core_unpair_isSome_of hst) (core_unpair_isSome_of fBody))
                          (core_unpair_isSome_of fR1))
                        (core_unpair_isSome_of fR2))
                      (core_comp core_isUnaryWordBool fPiv))
                    (core_unaryLT_of fIL hpl))
                  (core_unaryLT_of fIR hpl))
                (core_isVarInPrefixW hp fPiv))
              (core_pairListMemW (core_pair (core_const [false]) fPiv) fCL))
            (core_pairListMemW (core_pair (core_const [true]) fPiv) fCR))
          hallL)
        hallR)
      (core_ldResolveCompatW hp fPiv fCL fCR))
    (core_eq fC (core_ldMergeClausesW fCL fCR fPiv))

/-- Unified single-step `LQU+-Res` word checker. -/
def checkOneLDStepW (pW mW prevLen prevRev stW : BWord) : Bool :=
  let tag := fstWord stW
  if tag == [false] then checkLDAxiomW mW stW
  else if tag == [true, false] then checkLDUnivRedW pW prevLen prevRev stW
  else if tag == [true, true] then checkLDResolveW pW prevLen prevRev stW
  else false

private theorem core_checkOneLDStepW {pFn mFn plFn prFn stFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hm : CorePolyTimeFn mFn) (hpl : CorePolyTimeFn plFn)
    (hpr : CorePolyTimeFn prFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => [checkOneLDStepW (pFn u) (mFn u) (plFn u) (prFn u) (stFn u)]) :=
  core_iteBoolW (core_eq (core_fst_of hst) (core_const [false]))
    (core_checkLDAxiomW hm hst)
    (core_iteBoolW (core_eq (core_fst_of hst) (core_const [true, false]))
      (core_checkLDUnivRedW hp hpl hpr hst)
      (core_iteBoolW (core_eq (core_fst_of hst) (core_const [true, true]))
        (core_checkLDResolveW hp hpl hpr hst)
        (core_const [false])))

private theorem checkOneLDStepW_sound (Φ : PCNF) (prev : List LDClause) (stW : BWord)
    (h : checkOneLDStepW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
      (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse) stW = true) :
    ∃ s : LDStep, lquPlusStepValid Φ prev s = true ∧ ldStepClauseW stW = encodeLDClauseW s.clause := by
  dsimp only [checkOneLDStepW] at h
  by_cases ht1 : (fstWord stW == [false]) = true
  · simp only [ht1, ↓reduceIte, checkLDAxiomW, Bool.and_eq_true] at h
    rcases h with ⟨⟨hu, hmem⟩, hnt⟩
    dsimp only [encodeMatrixW] at hmem
    rw [pairListMemW_encode, decide_eq_true_eq] at hmem
    obtain ⟨c, hc_in, hc_eq⟩ := List.mem_map.mp hmem
    have hsnd : sndWord stW = encodeQClauseW c := hc_eq.symm
    rw [hsnd, isNonTautW_encode] at hnt
    refine ⟨.axiomClause c, by simp [lquPlusStepValid, hc_in, hnt], ?_⟩
    dsimp only [ldStepClauseW]
    rw [ht1]; simp only [↓reduceIte, hsnd, LDStep.clause, ldClauseFromQClauseW_encode,
      normLDClauseW_encode]
  · simp only [Bool.eq_false_of_ne_true ht1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ht2 : (fstWord stW == [true, false]) = true
    · simp only [ht2, ↓reduceIte, checkLDUnivRedW, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hu_un⟩, ⟨⟨hidx_un, _⟩, hidx_lt⟩⟩, hu_univ⟩, hall⟩, hc_eq⟩
      obtain ⟨u, huW⟩ := (isUnaryWordBool_iff _).mp hu_un
      obtain ⟨idx, hidxW⟩ := (isUnaryWordBool_iff _).mp hidx_un
      rw [hidxW, unary_length, unary_length, decide_eq_true_eq] at hidx_lt
      have hidx_lt' : idx < prev.length := by omega
      have hprev_len : prev.length = (prev.map encodeLDClauseW).length := by simp
      have hgetW : getRevWord (unary prev.length)
          (encodePairList (prev.map encodeLDClauseW).reverse) (unary idx) =
          encodeLDClauseW (prev[idx]'hidx_lt') := by
        rw [hprev_len, getRevWord_eq (by rw [← hprev_len]; exact hidx_lt'), List.getElem_map]
      rw [huW, isUnivVarW_encode] at hu_univ
      rw [huW, hidxW, hgetW] at hall hc_eq
      let c₀ := prev[idx]'hidx_lt'
      have hfilt : pairListFilterW (fun lW vW => sndWord lW != vW) (encodeLDClauseW c₀) (unary u) =
          encodeLDClauseW (c₀.filter fun l => l.var != u) := by
        dsimp only [encodeLDClauseW]; rw [pairListFilterW_encode]; congr 1
        induction c₀ with
        | nil => rfl
        | cons l rest ih =>
            simp only [List.map_cons, List.filter_cons, encodeLDLitW, sndWord_pairWord]
            by_cases hv : l.var = u
            · simp [hv, ih]
            · have hne : (unary l.var != unary u) = true :=
                bne_iff_ne.mpr fun he => hv (by
                  have hl := congrArg List.length he; simp only [unary_length] at hl; omega)
              have hne' : (l.var != u) = true := bne_iff_ne.mpr hv
              simp [hne, hne', ih, encodeLDLitW]
      rw [hfilt] at hc_eq
      dsimp only [encodeLDClauseW] at hall
      rw [pairListAllW_encode, List.all_map, List.all_eq_true] at hall
      refine ⟨.univRed u idx (c₀.filter fun l => l.var != u), ?_, ?_⟩
      · dsimp only [lquPlusStepValid]
        rw [List.getElem?_eq_getElem hidx_lt']
        simp only [hu_univ, Bool.true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]
        refine ⟨fun l hl => ?_, rfl⟩
        have hl_ok := hall l hl
        simp only [Function.comp_apply, univRedLitOKW, fstWord_pairWord, sndWord_pairWord,
          encodeLDLitW, isExistVarW_encode, levelOfW_encode, Bool.or_eq_true, Bool.and_eq_true,
          unary_length, decide_eq_true_eq] at hl_ok
        exact hl_ok.elim Or.inl (fun hlt => Or.inr (by omega))
      · dsimp only [ldStepClauseW]
        simp only [Bool.eq_false_of_ne_true ht1, Bool.false_eq_true, ht2, ↓reduceIte, LDStep.clause]
        exact hc_eq
    · simp only [Bool.eq_false_of_ne_true ht2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht3 : (fstWord stW == [true, true]) = true
      · simp only [ht3, ↓reduceIte, checkLDResolveW, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hpiv_un⟩, ⟨⟨hiL_un, _⟩, hiL_lt⟩⟩,
          ⟨⟨hiR_un, _⟩, hiR_lt⟩⟩, hpiv_in⟩, hmemL⟩, hmemR⟩, hallL⟩, hallR⟩, hcomp⟩, hc_eq⟩
        obtain ⟨piv, hpivW⟩ := (isUnaryWordBool_iff _).mp hpiv_un
        obtain ⟨iL, hiLW⟩ := (isUnaryWordBool_iff _).mp hiL_un
        obtain ⟨iR, hiRW⟩ := (isUnaryWordBool_iff _).mp hiR_un
        rw [hiLW, unary_length, unary_length, decide_eq_true_eq] at hiL_lt
        rw [hiRW, unary_length, unary_length, decide_eq_true_eq] at hiR_lt
        have hiL_lt' : iL < prev.length := by omega
        have hiR_lt' : iR < prev.length := by omega
        have hprev_len : prev.length = (prev.map encodeLDClauseW).length := by simp
        have hgetL : getRevWord (unary prev.length)
            (encodePairList (prev.map encodeLDClauseW).reverse) (unary iL) =
            encodeLDClauseW (prev[iL]'hiL_lt') := by
          rw [hprev_len, getRevWord_eq (by rw [← hprev_len]; exact hiL_lt'), List.getElem_map]
        have hgetR : getRevWord (unary prev.length)
            (encodePairList (prev.map encodeLDClauseW).reverse) (unary iR) =
            encodeLDClauseW (prev[iR]'hiR_lt') := by
          rw [hprev_len, getRevWord_eq (by rw [← hprev_len]; exact hiR_lt'), List.getElem_map]
        rw [hpivW, isVarInPrefixW_encode, decide_eq_true_eq] at hpiv_in
        rw [hpivW] at hmemL hmemR hallL hallR hcomp hc_eq
        rw [hiLW, hgetL] at hmemL hallL hcomp hc_eq
        rw [hiRW, hgetR] at hmemR hallR hcomp hc_eq
        rw [ldResolveCompatW_encode] at hcomp
        rw [ldMergeClausesW_encode] at hc_eq
        let cL := prev[iL]'hiL_lt'
        let cR := prev[iR]'hiR_lt'
        have hmL' : (⟨piv, .pos⟩ : LDLit) ∈ cL := by
          dsimp only [encodeLDClauseW] at hmemL
          rw [pairListMemW_encode, decide_eq_true_eq] at hmemL
          obtain ⟨l, hl, heq⟩ := List.mem_map.mp hmemL
          have hdec := congrArg decodeLDLitW heq
          have henc : pairWord [false] (unary piv) = encodeLDLitW ⟨piv, .pos⟩ := rfl
          rw [henc, decodeLDLitW_encode, decodeLDLitW_encode, Option.some.injEq] at hdec
          subst hdec; exact hl
        have hmR' : (⟨piv, .neg⟩ : LDLit) ∈ cR := by
          dsimp only [encodeLDClauseW] at hmemR
          rw [pairListMemW_encode, decide_eq_true_eq] at hmemR
          obtain ⟨l, hl, heq⟩ := List.mem_map.mp hmemR
          have hdec := congrArg decodeLDLitW heq
          have henc : pairWord [true] (unary piv) = encodeLDLitW ⟨piv, .neg⟩ := rfl
          rw [henc, decodeLDLitW_encode, decodeLDLitW_encode, Option.some.injEq] at hdec
          subst hdec; exact hl
        have hallL' : cL.all (fun l => l.var != piv || l.pol == .pos) = true := by
          dsimp only [encodeLDClauseW] at hallL
          rw [pairListAllW_encode, List.all_map, List.all_eq_true] at hallL
          rw [List.all_eq_true]
          intro l hl
          have h1 := hallL l hl
          simp only [Function.comp_apply, encodeLDLitW, fstWord_pairWord, sndWord_pairWord,
            Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
          rcases h1 with hne | hpol
          · exact Or.inl fun hv => hne (by rw [hv])
          · exact Or.inr (by cases hp : l.pol <;> simp only [hp, encodeLDPolW] at hpol ⊢ <;> first | rfl | cases hpol)
        have hallR' : cR.all (fun l => l.var != piv || l.pol == .neg) = true := by
          dsimp only [encodeLDClauseW] at hallR
          rw [pairListAllW_encode, List.all_map, List.all_eq_true] at hallR
          rw [List.all_eq_true]
          intro l hl
          have h1 := hallR l hl
          simp only [Function.comp_apply, encodeLDLitW, fstWord_pairWord, sndWord_pairWord,
            Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
          rcases h1 with hne | hpol
          · exact Or.inl fun hv => hne (by rw [hv])
          · exact Or.inr (by cases hp : l.pol <;> simp only [hp, encodeLDPolW] at hpol ⊢ <;> first | rfl | cases hpol)
        refine ⟨.ldResolve piv iL iR (ldMergeClauses cL cR piv), ?_, ?_⟩
        · dsimp only [lquPlusStepValid]
          rw [List.getElem?_eq_getElem hiL_lt', List.getElem?_eq_getElem hiR_lt']
          dsimp only [cL, cR] at hmL' hmR' hallL' hallR' hcomp ⊢
          simp [hpiv_in, hmL', hmR', hallL', hallR', hcomp]
        · dsimp only [ldStepClauseW]
          simp only [Bool.eq_false_of_ne_true ht1, Bool.eq_false_of_ne_true ht2,
            Bool.false_eq_true, ↓reduceIte, LDStep.clause]
          exact hc_eq
      · simp only [Bool.eq_false_of_ne_true ht3, Bool.false_eq_true, ↓reduceIte] at h

private theorem checkOneLDStepW_complete (Φ : PCNF) (prev : List LDClause) (s : LDStep)
    (h : lquPlusStepValid Φ prev s = true) :
    checkOneLDStepW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
      (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse)
      (encodeLDStepW s) = true := by
  cases s with
  | axiomClause c =>
      simp only [lquPlusStepValid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [checkOneLDStepW, encodeLDStepW, fstWord_pairWord, beq_self_eq_true, ↓reduceIte,
        checkLDAxiomW, unpairWord_pairWord, Option.isSome_some, sndWord_pairWord, encodeMatrixW,
        pairListMemW_encode, isNonTautW_encode, h.2, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      exact List.mem_map_of_mem h.1
  | univRed u idx c =>
      dsimp only [lquPlusStepValid] at h
      cases hget : prev[idx]? with
      | none => rw [hget] at h; cases h
      | some c₀ =>
          have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
          have hc₀ : prev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
          rw [hget] at h
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨hu_univ, hall⟩, rfl⟩
          have hprev_len : prev.length = (prev.map encodeLDClauseW).length := by simp
          have hgetW : getRevWord (unary prev.length)
              (encodePairList (prev.map encodeLDClauseW).reverse) (unary idx) =
              encodeLDClauseW c₀ := by
            rw [hprev_len, getRevWord_eq (by rw [← hprev_len]; exact hidx_lt), List.getElem_map, hc₀]
          have hfilt_gen : ∀ c : LDClause,
              pairListFilterW (fun lW vW => sndWord lW != vW) (encodeLDClauseW c) (unary u) =
              encodeLDClauseW (c.filter fun l => l.var != u) := by
            intro c
            dsimp only [encodeLDClauseW]; rw [pairListFilterW_encode]; congr 1
            induction c with
            | nil => rfl
            | cons l rest ih =>
                simp only [List.map_cons, List.filter_cons, encodeLDLitW, sndWord_pairWord]
                by_cases hv : l.var = u
                · simp [hv, ih]
                · have hne : (unary l.var != unary u) = true :=
                    bne_iff_ne.mpr fun he => hv (by
                      have hl := congrArg List.length he; simp only [unary_length] at hl; omega)
                  have hne' : (l.var != u) = true := bne_iff_ne.mpr hv
                  simp [hne, hne', ih, encodeLDLitW]
          have hfilt := hfilt_gen c₀
          have hu1 := (isUnaryWordBool_iff (unary u)).mpr ⟨u, rfl⟩
          have hu2 := (isUnaryWordBool_iff (unary idx)).mpr ⟨idx, rfl⟩
          have hu3 := (isUnaryWordBool_iff (unary prev.length)).mpr ⟨prev.length, rfl⟩
          have hbf : (([true, false] : BWord) == [false]) = false := rfl
          simp only [checkOneLDStepW, encodeLDStepW, fstWord_pairWord, hbf, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte, checkLDUnivRedW, sndWord_pairWord, unpairWord_pairWord,
            Option.isSome_some, hu1, hu2, hu3, unary_length, hgetW, isUnivVarW_encode, hu_univ,
            hfilt, Bool.true_and, Bool.and_true]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          dsimp only [encodeLDClauseW]
          rw [pairListAllW_encode, List.all_map, List.all_eq_true]
          intro l hl
          simp only [Function.comp_apply, univRedLitOKW, fstWord_pairWord, sndWord_pairWord,
            encodeLDLitW, isExistVarW_encode, levelOfW_encode, Bool.or_eq_true, Bool.and_eq_true,
            unary_length, decide_eq_true_eq]
          rcases hall l hl with hne | hlt
          · exact Or.inl hne
          · exact Or.inr ⟨⟨(isUnaryWordBool_iff _).mpr ⟨_, rfl⟩,
              (isUnaryWordBool_iff _).mpr ⟨_, rfl⟩⟩, by omega⟩
  | ldResolve piv iL iR c =>
      dsimp only [lquPlusStepValid] at h
      cases hL : prev[iL]? with
      | none => rw [hL] at h; cases h
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at h; cases h
          | some cR =>
              have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
              have hcL : prev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
              have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
              have hcR : prev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
              rw [hL, hR] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
              rcases h with ⟨⟨⟨⟨⟨⟨hpiv_in, hmL⟩, hmR⟩, hallL⟩, hallR⟩, hcomp⟩, rfl⟩
              have hprev_len : prev.length = (prev.map encodeLDClauseW).length := by simp
              have hgetL : getRevWord (unary prev.length)
                  (encodePairList (prev.map encodeLDClauseW).reverse) (unary iL) =
                  encodeLDClauseW cL := by
                rw [hprev_len, getRevWord_eq (by rw [← hprev_len]; exact hiL_lt), List.getElem_map, hcL]
              have hgetR : getRevWord (unary prev.length)
                  (encodePairList (prev.map encodeLDClauseW).reverse) (unary iR) =
                  encodeLDClauseW cR := by
                rw [hprev_len, getRevWord_eq (by rw [← hprev_len]; exact hiR_lt), List.getElem_map, hcR]
              have huP := (isUnaryWordBool_iff (unary piv)).mpr ⟨piv, rfl⟩
              have huL := (isUnaryWordBool_iff (unary iL)).mpr ⟨iL, rfl⟩
              have huR := (isUnaryWordBool_iff (unary iR)).mpr ⟨iR, rfl⟩
              have huN := (isUnaryWordBool_iff (unary prev.length)).mpr ⟨prev.length, rfl⟩
              have hbf1 : (([true, true] : BWord) == [false]) = false := rfl
              have hbf2 : (([true, true] : BWord) == [true, false]) = false := rfl
              simp only [checkOneLDStepW, encodeLDStepW, fstWord_pairWord, hbf1, hbf2,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, checkLDResolveW, sndWord_pairWord,
                unpairWord_pairWord, Option.isSome_some, huP, huL, huR, huN, unary_length,
                hgetL, hgetR, isVarInPrefixW_encode, ldResolveCompatW_encode, ldMergeClausesW_encode,
                hcomp, Bool.true_and, Bool.and_true]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hpiv_in⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
              · dsimp only [encodeLDClauseW]; rw [pairListMemW_encode, decide_eq_true_eq]
                exact List.mem_map.mpr ⟨⟨piv, .pos⟩, hmL, rfl⟩
              · dsimp only [encodeLDClauseW]; rw [pairListMemW_encode, decide_eq_true_eq]
                exact List.mem_map.mpr ⟨⟨piv, .neg⟩, hmR, rfl⟩
              · dsimp only [encodeLDClauseW]; rw [pairListAllW_encode, List.all_map, List.all_eq_true]
                intro l hl
                have h1 := hallL l hl
                simp only [Function.comp_apply, encodeLDLitW, fstWord_pairWord, sndWord_pairWord,
                  Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
                rcases h1 with hne | hpol
                · exact Or.inl fun he => hne (by
                    have hl' := congrArg List.length he; simp only [unary_length] at hl'; omega)
                · exact Or.inr (by rw [hpol]; rfl)
              · dsimp only [encodeLDClauseW]; rw [pairListAllW_encode, List.all_map, List.all_eq_true]
                intro l hl
                have h1 := hallR l hl
                simp only [Function.comp_apply, encodeLDLitW, fstWord_pairWord, sndWord_pairWord,
                  Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
                rcases h1 with hne | hpol
                · exact Or.inl fun he => hne (by
                    have hl' := congrArg List.length he; simp only [unary_length] at hl'; omega)
                · exact Or.inr (by rw [hpol]; rfl)

private def lquStepsFoldItem (stW accW ctxW : BWord) : BWord :=
  let flags := fstWord accW
  let ok := fstWord flags
  let prevs := sndWord accW
  let prevLen := fstWord prevs
  let prevRev := sndWord prevs
  let pW := fstWord ctxW
  let mW := sndWord ctxW
  let cW := ldStepClauseW stW
  let stepOk := ok == [true] && checkOneLDStepW pW mW prevLen prevRev stW
  pairWord (pairWord [stepOk] [cW.isEmpty]) (pairWord (true :: prevLen) (pairWord cW prevRev))

/-- Computable step-list verifier for `LQU+-Res` over binary words. -/
def checkLQUPlusStepsW (pW mW stepsW : BWord) : Bool :=
  !stepsW.isEmpty && (decodePairList stepsW).isSome &&
    let init := pairWord (pairWord [true] [false]) (pairWord [false] [])
    let res := pairListFoldlW lquStepsFoldItem stepsW init (pairWord pW mW)
    let flags := fstWord res
    fstWord flags == [true] && sndWord flags == [true]

/-- `checkLQUPlusStepsW` preserves `CorePolyTimeFn`. -/
theorem core_checkLQUPlusStepsW {pFn mFn sFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hm : CorePolyTimeFn mFn) (hs : CorePolyTimeFn sFn) :
    CorePolyTimeFn (fun u => [checkLQUPlusStepsW (pFn u) (mFn u) (sFn u)]) := by
  let q_st := core_fst
  let q_acc := core_fst_of core_snd
  let q_ctx := core_snd_of core_snd
  let q_ok := core_fst_of (core_fst_of q_acc)
  let q_prevs := core_snd_of q_acc
  let q_plen := core_fst_of q_prevs
  let q_prev := core_snd_of q_prevs
  let q_p := core_fst_of q_ctx
  let q_m := core_snd_of q_ctx
  let q_c := core_ldStepClauseW q_st
  have hstepOk := core_andW (core_eq q_ok (core_const [true]))
    (core_checkOneLDStepW q_p q_m q_plen q_prev q_st)
  have hstep : CorePolyTimeFn (fun q =>
      lquStepsFoldItem (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    core_pair (core_pair hstepOk (core_isNil_of q_c))
      (core_pair (core_consBit_of q_plen true) (core_pair q_c q_prev))
  have hfold := core_pairListFoldlW_linear
    (xsFn := fun u => fstWord u)
    (initFn := fun _ => pairWord (pairWord [true] [false]) (pairWord [false] []))
    (itemStep := fun stW accW u => lquStepsFoldItem stW accW (sndWord u))
    core_fst (core_const _)
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_snd_of (core_snd_of core_snd))))).of_eq fun q => by
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord])
    196 20 0
    (fun _ item st _ => by
      dsimp only [lquStepsFoldItem]
      have hc := ldStepClauseW_length_le item
      have hpr := sndWord_length_le st
      have hplen := fstWord_length_le (sndWord st)
      have hprev := sndWord_length_le (sndWord st)
      have hpr_sum : 2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length ≤
          (sndWord st).length := by
        cases sndWord st with
        | nil => simp [fstWord, sndWord, unpairWord, parseUnary]
        | cons b bs => have := fst_snd_length_lt (List.cons_ne_nil b bs); omega
      simp only [pairWord_length, List.length_cons, List.length_nil, Nat.pow_zero, Nat.mul_one]
      omega)
  have hres : CorePolyTimeFn (fun u =>
      pairListFoldlW lquStepsFoldItem (sFn u)
        (pairWord (pairWord [true] [false]) (pairWord [false] [])) (pairWord (pFn u) (mFn u))) :=
    (core_comp hfold (core_pair hs (core_pair hp hm))).of_eq fun u => by
      rw [fstWord_pairWord]
      exact pairListFoldlW_congr fun _ _ => by rw [sndWord_pairWord]
  have hisPL : CorePolyTimeFn (fun u => [(decodePairList (sFn u)).isSome]) :=
    (core_isPairList_of hs).of_eq fun _ => by simp
  exact core_andW
    (core_andW (core_notW (core_isNil_of hs)) hisPL)
    (core_andW (core_eq (core_fst_of (core_fst_of hres)) (core_const [true]))
      (core_eq (core_snd_of (core_fst_of hres)) (core_const [true])))

/-- Soundness of `checkLQUPlusStepsW`: every accepted step word yields an actual `LQUPlusProof Φ`
with `π.size ≤ pf.length`. -/
theorem checkLQUPlusStepsW_sound (Φ : PCNF) (pf : BWord)
    (h : checkLQUPlusStepsW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix) pf = true) :
    ∃ π : LQUPlusProof Φ, π.size ≤ pf.length := by
  dsimp only [checkLQUPlusStepsW] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨hne, hpl⟩, ⟨hok, hnil⟩⟩
  cases hd : decodePairList pf with
  | none => rw [hd] at hpl; cases hpl
  | some stWs =>
      have hpf_eq := decodePairList_sound hd
      have hstWs_ne : stWs ≠ [] := by
        intro he; subst he; simp [encodePairList] at hpf_eq; rw [hpf_eq] at hne; cases hne
      rw [hpf_eq, pairListFoldlW_encode] at hok hnil
      have hgen : ∀ (ws : List BWord) (prev : List LDClause) (ok0 last0 : Bool),
          let res := ws.foldl (fun acc stW => lquStepsFoldItem stW acc
            (pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)))
            (pairWord (pairWord [ok0] [last0])
              (pairWord (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse)))
          fstWord (fstWord res) = [true] → sndWord (fstWord res) = [true] →
          ok0 = true ∧ ∃ ss : List LDStep, ∃ hlenW : ss.length = ws.length,
            lquPlusStepsValid Φ prev ss = true ∧
            (∀ (hneW : ws ≠ []),
              (ss.getLast (fun he =>
                hneW (List.eq_nil_of_length_eq_zero (by rw [← hlenW, he]; rfl)))).clause = []) := by
        intro ws
        induction ws with
        | nil =>
            intro prev ok0 last0
            dsimp only
            intro h1 h2
            simp only [List.foldl_nil, fstWord_pairWord, List.cons.injEq, and_true] at h1
            exact ⟨h1, [], rfl, rfl, fun h => False.elim (h rfl)⟩
        | cons stW rest ih =>
            intro prev ok0 last0
            dsimp only
            intro h1 h2
            have hstep_head : lquStepsFoldItem stW
                (pairWord (pairWord [ok0] [last0])
                  (pairWord (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse)))
                (pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)) =
                pairWord (pairWord [([ok0] : BWord) == [true] &&
                  checkOneLDStepW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
                    (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse) stW]
                  [(ldStepClauseW stW).isEmpty])
                  (pairWord (true :: unary prev.length)
                    (pairWord (ldStepClauseW stW) (encodePairList (prev.map encodeLDClauseW).reverse))) := by
              simp only [lquStepsFoldItem, fstWord_pairWord, sndWord_pairWord]
            rw [List.foldl_cons, hstep_head] at h1 h2
            have hstep_ok_true :
                (ok0 == true && checkOneLDStepW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
                  (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse) stW) = true := by
              by_contra hbad
              have hbf : (([ok0] : BWord) == [true] &&
                  checkOneLDStepW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
                    (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse) stW) = false := by
                have hbeq : (([ok0] : BWord) == [true]) = (ok0 == true) := by cases ok0 <;> rfl
                rw [hbeq]; exact Bool.eq_false_of_ne_true hbad
              have hstay : ∀ (zs : List BWord) (l0 : Bool) (pl pr : BWord),
                  fstWord (fstWord (zs.foldl (fun acc w => lquStepsFoldItem w acc
                    (pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)))
                    (pairWord (pairWord [false] [l0]) (pairWord pl pr)))) = [false] := by
                intro zs
                induction zs with
                | nil => intro _ _ _; simp
                | cons w zs' ihz =>
                    intro l0 pl pr
                    have hstep_f : lquStepsFoldItem w
                        (pairWord (pairWord [false] [l0]) (pairWord pl pr))
                        (pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)) =
                        pairWord (pairWord [false] [(ldStepClauseW w).isEmpty])
                          (pairWord (true :: pl) (pairWord (ldStepClauseW w) pr)) := by
                      simp only [lquStepsFoldItem, fstWord_pairWord, sndWord_pairWord]
                      have hf0 : (([false] : BWord) == [true]) = false := rfl
                      simp only [hf0, Bool.false_and]
                    rw [List.foldl_cons, hstep_f]
                    exact ihz _ _ _
              rw [hbf] at h1
              have hf := hstay rest (ldStepClauseW stW).isEmpty (true :: unary prev.length)
                (pairWord (ldStepClauseW stW) (encodePairList (prev.map encodeLDClauseW).reverse))
              rw [hf] at h1; cases h1
            simp only [Bool.and_eq_true, beq_iff_eq] at hstep_ok_true
            obtain ⟨rfl, hstep_v⟩ := hstep_ok_true
            obtain ⟨s, hs_val, hs_cl⟩ := checkOneLDStepW_sound Φ prev stW hstep_v
            have hpl_succ : true :: unary prev.length = unary (prev ++ [s.clause]).length := by
              simp [unary, List.replicate_succ]
            have hpr_succ : pairWord (ldStepClauseW stW)
                (encodePairList (prev.map encodeLDClauseW).reverse) =
                encodePairList ((prev ++ [s.clause]).map encodeLDClauseW).reverse := by
              rw [hs_cl, List.map_append, List.map_singleton, List.reverse_append,
                List.reverse_singleton, List.singleton_append]; rfl
            have hstep_b : (([true] : BWord) == [true] &&
                checkOneLDStepW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
                  (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse) stW) = true := by
              simp [hstep_v]
            rw [hstep_b, hpl_succ, hpr_succ] at h1 h2
            obtain ⟨_, ssRest, hlenR, hvalR, hlastR⟩ :=
              ih (prev ++ [s.clause]) true (ldStepClauseW stW).isEmpty h1 h2
            refine ⟨rfl, s :: ssRest, by simp [hlenR], by simp [lquPlusStepsValid, hs_val, hvalR], fun _ => ?_⟩
            cases rest with
            | nil =>
                have hnilR : ssRest = [] := List.eq_nil_of_length_eq_zero hlenR
                subst hnilR
                simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord,
                  List.cons.injEq, and_true] at h2
                rw [hs_cl] at h2
                cases hcl : s.clause with
                | nil => simp [hcl]
                | cons l ls =>
                    rw [hcl] at h2
                    simp only [encodeLDClauseW, List.map_cons, encodePairList] at h2
                    have hne_p : (pairWord (encodeLDLitW l) (encodePairList (ls.map encodeLDLitW))).length > 0 := by
                      rw [pairWord_length]; omega
                    cases hp : pairWord (encodeLDLitW l) (encodePairList (ls.map encodeLDLitW)) with
                    | nil => rw [hp] at hne_p; cases hne_p
                    | cons _ _ => rw [hp] at h2; cases h2
            | cons r rs =>
                have hneR : r :: rs ≠ [] := List.cons_ne_nil _ _
                have hneSS : ssRest ≠ [] := fun he => by rw [he] at hlenR; cases hlenR
                simpa [List.getLast_cons hneSS] using hlastR hneR
      obtain ⟨_, ss, hlen, hval, hlast⟩ := hgen stWs [] true false hok hnil
      have hneSS : ss ≠ [] := fun he => hstWs_ne (List.eq_nil_of_length_eq_zero (by rw [← hlen, he]; rfl))
      refine ⟨⟨ss, hneSS, hval, hlast hstWs_ne⟩, ?_⟩
      dsimp only [LQUPlusProof.size]
      rw [hlen, hpf_eq]
      exact encodePairList_length_ge stWs

/-- Completeness of `checkLQUPlusStepsW`: every `LQUPlusProof Φ` is accepted at `encodeLQUPlusStepsW π.steps`. -/
theorem checkLQUPlusStepsW_complete (Φ : PCNF) (π : LQUPlusProof Φ) :
    checkLQUPlusStepsW (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)
      (encodeLQUPlusStepsW π.steps) = true := by
  dsimp only [checkLQUPlusStepsW, encodeLQUPlusStepsW]
  have hne : (encodePairList (π.steps.map encodeLDStepW)).isEmpty = false := by
    cases hst : π.steps with
    | nil => exact False.elim (π.nonempty hst)
    | cons s rs =>
        simp only [List.map_cons, encodePairList]
        have hpos : 0 < (pairWord (encodeLDStepW s) (encodePairList (rs.map encodeLDStepW))).length := by
          rw [pairWord_length]; omega
        cases hw : pairWord (encodeLDStepW s) (encodePairList (rs.map encodeLDStepW)) with
        | nil => rw [hw] at hpos; cases hpos
        | cons _ _ => rfl
  rw [hne, decodePairList_encode, pairListFoldlW_encode]
  simp only [Bool.not_false, Option.isSome_some, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have hgen : ∀ (ss : List LDStep) (prev : List LDClause) (last0 : Bool),
      lquPlusStepsValid Φ prev ss = true →
      let res := (ss.map encodeLDStepW).foldl (fun acc stW => lquStepsFoldItem stW acc
        (pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)))
        (pairWord (pairWord [true] [last0])
          (pairWord (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse)))
      fstWord (fstWord res) = [true] ∧
      (∀ (hneS : ss ≠ []), (ss.getLast hneS).clause = [] → sndWord (fstWord res) = [true]) := by
    intro ss
    induction ss with
    | nil => intro _ _ _; exact ⟨by simp, fun h => False.elim (h rfl)⟩
    | cons s rest ih =>
        intro prev last0 hval
        simp only [lquPlusStepsValid, Bool.and_eq_true] at hval
        have hpl_succ : true :: unary prev.length = unary (prev ++ [s.clause]).length := by
          simp [unary, List.replicate_succ]
        have hpr_succ : pairWord (encodeLDClauseW s.clause)
            (encodePairList (prev.map encodeLDClauseW).reverse) =
            encodePairList ((prev ++ [s.clause]).map encodeLDClauseW).reverse := by
          rw [List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append]; rfl
        have hstep_eq : lquStepsFoldItem (encodeLDStepW s)
            (pairWord (pairWord [true] [last0])
              (pairWord (unary prev.length) (encodePairList (prev.map encodeLDClauseW).reverse)))
            (pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)) =
            pairWord (pairWord [true] [(encodeLDClauseW s.clause).isEmpty])
              (pairWord (unary (prev ++ [s.clause]).length)
                (encodePairList ((prev ++ [s.clause]).map encodeLDClauseW).reverse)) := by
          dsimp only [lquStepsFoldItem]
          rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
            sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            checkOneLDStepW_complete Φ prev s hval.1, ldStepClauseW_encode, hpl_succ, hpr_succ]
          simp
        dsimp only
        rw [List.map_cons, List.foldl_cons, hstep_eq]
        obtain ⟨h1, h2⟩ := ih (prev ++ [s.clause]) (encodeLDClauseW s.clause).isEmpty hval.2
        refine ⟨h1, fun _ hlast => ?_⟩
        cases rest with
        | nil =>
            simp only [List.getLast_singleton] at hlast
            simp [hlast, encodeLDClauseW, encodePairList]
        | cons r rs =>
            exact h2 (List.cons_ne_nil r rs) (by simpa [List.getLast_cons (List.cons_ne_nil r rs)] using hlast)
  obtain ⟨h1, h2⟩ := hgen π.steps [] false π.valid
  exact ⟨h1, h2 π.nonempty π.concludes_empty⟩

/-- Complete computable `LQU+-Res` proof-word verifier `checkLQUPlusProofW x pf`. -/
def checkLQUPlusProofW (x pf : BWord) : Bool :=
  checkPCNFW x && checkLQUPlusStepsW (fstWord x) (sndWord x) pf

/-- `checkLQUPlusProofW` is `CorePolyTimeFn`. -/
theorem core_checkLQUPlusProofW :
    CorePolyTimeFn (fun z => [checkLQUPlusProofW (fstWord z) (sndWord z)]) :=
  core_andW (core_comp core_checkPCNFW core_fst)
    (core_checkLQUPlusStepsW (core_fst_of core_fst) (core_snd_of core_fst) core_snd)

private theorem core_packCheckLQUPlusProofW :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkLQUPlusProofW p.1 p.2]) :=
  (core_iteBool (core_unpackPair_ok core_id)
    (core_comp core_checkLQUPlusProofW
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => rfl
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- **Clocked `BinaryMachine` Verifier for `LQU+-Res` (`lquPlusQBFVerifier`):**
Concrete `Type 0` `ClockedVerifierFor falsePCNFWord` built directly from `core_checkLQUPlusProofW`
via `corePolyTimeFn_bool_to_inP`, proved sound via `lquPlus_sound` and complete via `lquPlus_complete`. -/
noncomputable def lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckLQUPlusProofW
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      rw [hev] at hacc
      have hchk := Option.some.inj hacc
      dsimp only [checkLQUPlusProofW] at hchk
      simp only [Bool.and_eq_true] at hchk
      have hdec := (checkPCNFW_iff x).mp hchk.1
      cases hd : decodePCNFW x with
      | none => rw [hd] at hdec; cases hdec
      | some Φ =>
          have hx := decodePCNFW_sound hd
          rw [hx] at hchk
          dsimp only [encodePCNFW] at hchk
          rw [fstWord_pairWord, sndWord_pairWord] at hchk
          obtain ⟨π, _⟩ := checkLQUPlusStepsW_sound Φ pf hchk.2
          have hf := lquPlus_sound π
          rw [hx, falsePCNFWord_encode, hf]; rfl
    complete := fun x hx => by
      dsimp only [falsePCNFWord] at hx
      cases hd : decodePCNFW x with
      | none => rw [hd] at hx; cases hx
      | some Φ =>
          rw [hd] at hx
          dsimp only at hx
          have hF : evalPCNF Φ = false := by
            cases h : evalPCNF Φ
            · rfl
            · rw [h] at hx; cases hx
          obtain ⟨π⟩ := lquPlus_complete Φ hF
          have hx_eq := decodePCNFW_sound hd
          refine ⟨encodeLQUPlusStepsW π.steps, ?_⟩
          have hev := hP.choose_spec.choose_spec.choose_spec
            (pairProof x (encodeLQUPlusStepsW π.steps))
          dsimp only at hev
          rw [unpackPairProof_pairProof] at hev
          dsimp only at hev
          have hchk_t : checkLQUPlusProofW x (encodeLQUPlusStepsW π.steps) = true := by
            dsimp only [checkLQUPlusProofW]
            have hpc : checkPCNFW x = true := (checkPCNFW_iff x).mpr (by rw [hd]; rfl)
            rw [hpc, hx_eq]
            dsimp only [encodePCNFW]
            rw [fstWord_pairWord, sndWord_pairWord, checkLQUPlusStepsW_complete Φ π]
            rfl
          rw [hchk_t] at hev
          exact hev }

/-- Exact equivalence between `lquPlusQBFVerifier.accepts x pf` and `checkLQUPlusProofW x pf`. -/
theorem lquPlusQBFVerifier_accepts_iff (x pf : BWord) :
    lquPlusQBFVerifier.accepts x pf = true ↔ checkLQUPlusProofW x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [lquPlusQBFVerifier]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckLQUPlusProofW).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev, Option.some.injEq]

/-- Every proof word accepted by `lquPlusQBFVerifier` on `encodePCNFW Φ` yields an actual
`LQUPlusProof Φ` with `π.size ≤ pf.length`. -/
theorem lquPlusQBFVerifier_accepts_sound (Φ : PCNF) (pf : BWord)
    (h : lquPlusQBFVerifier.accepts (encodePCNFW Φ) pf = true) :
    ∃ π : LQUPlusProof Φ, π.size ≤ pf.length := by
  rw [lquPlusQBFVerifier_accepts_iff] at h
  dsimp only [checkLQUPlusProofW, encodePCNFW] at h
  simp only [Bool.and_eq_true, fstWord_pairWord, sndWord_pairWord] at h
  exact checkLQUPlusStepsW_sound Φ pf h.2

/-- Every `LQUPlusProof Φ` is accepted by `lquPlusQBFVerifier` at `encodeLQUPlusStepsW π.steps`. -/
theorem lquPlusQBFVerifier_complete_lquPlus (Φ : PCNF) (π : LQUPlusProof Φ) :
    lquPlusQBFVerifier.accepts (encodePCNFW Φ) (encodeLQUPlusStepsW π.steps) = true := by
  rw [lquPlusQBFVerifier_accepts_iff]
  dsimp only [checkLQUPlusProofW]
  have hpc : checkPCNFW (encodePCNFW Φ) = true := (checkPCNFW_iff _).mpr (by simp)
  rw [hpc, Bool.true_and]
  dsimp only [encodePCNFW]
  rw [fstWord_pairWord, sndWord_pairWord]
  exact checkLQUPlusStepsW_complete Φ π

/-! ### Polynomial Encoding Length of `cliqueCoCliquePCNF` & `¬ PolyBoundedFor lquPlusQBFVerifier` -/

private theorem sum_map_le_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := h x List.mem_cons_self
      have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega

private theorem encodePairList_length_le_uniform (xs : List BWord) (B : Nat)
    (h : ∀ w ∈ xs, w.length ≤ B) :
    (encodePairList xs).length ≤ xs.length * (3 * B + 1) := by
  have h1 := encodePairList_length_le xs
  have h2 := sum_map_le_mul xs List.length B h
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm xs.length 3, Nat.mul_assoc]
  omega

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := h x List.mem_cons_self
      have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega

/-- Explicit polynomial upper bound on `(encodePCNFW (cliqueCoCliquePCNF n k)).length`. -/
theorem encodePCNFW_cliqueCoClique_poly_len (n k : Nat) :
    (encodePCNFW (cliqueCoCliquePCNF n k)).length ≤ 2000 * (n + k + 2) ^ 12 := by
  let M := n + k + 2
  have hM2 : 2 ≤ M := by omega
  have hnM : n ≤ M := by omega
  have hkM : k ≤ M := by omega
  have hM2_le : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hnn : n * n ≤ M ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul hnM hnM
  have hkn : k * n ≤ M ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul hkM hnM
  have hkkn : k * n * k ≤ M ^ 3 := by
    calc k * n * k ≤ M ^ 2 * M := Nat.mul_le_mul hkn hkM
      _ = M ^ 3 := (Nat.pow_succ M 2).symm
  have hkn2 : (k * n) * (k * n) ≤ M ^ 4 := by
    calc (k * n) * (k * n) ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul hkn hkn
      _ = M ^ 4 := by rw [← Nat.pow_add]
  have hnumW : ccNumW n k ≤ 3 * M ^ 4 := by
    dsimp only [ccNumW]
    have h1 : k ≤ M ^ 4 := Nat.le_trans hkM (Nat.le_self_pow (by omega) M)
    have h2 : k * n * k ≤ M ^ 4 := Nat.le_trans hkkn (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have htot : ccTotalQBFVars n k ≤ 6 * M ^ 4 := by
    dsimp only [ccTotalQBFVars, ccPrivCount]
    have h1 : n * n ≤ M ^ 4 := Nat.le_trans hnn hM2_le
    have h2 : k * n ≤ M ^ 4 := Nat.le_trans hkn hM2_le
    omega
  have h1M4 : 1 ≤ M ^ 4 := Nat.pow_pos (by omega)
  have hpref : (encodePrefixW (cliqueCoCliquePCNF n k).qprefix).length ≤ 126 * M ^ 8 := by
    dsimp only [encodePrefixW]
    have hlen : ((cliqueCoCliquePCNF n k).qprefix.map encodeQEntryW).length ≤ 6 * M ^ 4 := by
      simp only [List.length_map, cliqueCoCliquePCNF, indexedCNFToPCNF, List.length_finRange]
      exact htot
    have hbd := encodePairList_length_le_uniform
      ((cliqueCoCliquePCNF n k).qprefix.map encodeQEntryW) (6 * M ^ 4 + 4) (fun w hw => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        dsimp only [cliqueCoCliquePCNF, indexedCNFToPCNF] at he
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        simp only [encodeQEntryW, pairWord_length, List.length_singleton, unary_length]
        have hv_lt : v.val < ccTotalQBFVars n k := v.isLt
        omega)
    have hmul : (6 * M ^ 4) * (3 * (6 * M ^ 4 + 4) + 1) ≤ 126 * M ^ 8 := by
      have h3 : 3 * (6 * M ^ 4 + 4) + 1 ≤ 21 * M ^ 4 := by
        have : 16 ≤ M ^ 4 := by
          calc 16 = 2 ^ 4 := rfl
            _ ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
        omega
      calc (6 * M ^ 4) * (3 * (6 * M ^ 4 + 4) + 1)
          ≤ (6 * M ^ 4) * (21 * M ^ 4) := Nat.mul_le_mul_left _ h3
        _ = (6 * 21) * (M ^ 4 * M ^ 4) := Nat.mul_mul_mul_comm 6 (M ^ 4) 21 (M ^ 4)
        _ = 126 * M ^ 8 := by rw [← Nat.pow_add]
    exact Nat.le_trans hbd (Nat.le_trans (Nat.mul_le_mul_right _ hlen) hmul)
  have hcl_A_len : (ccQBFClausesA n k).length ≤ 3 * M ^ 4 := by
    dsimp only [ccQBFClausesA]
    simp only [List.length_append, List.length_map, List.length_finRange]
    have h1 : k ≤ M ^ 4 := Nat.le_trans hkM (Nat.le_self_pow (by omega) M)
    have h2 : ((List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
        if i ≠ j then (List.finRange n).map fun u =>
          ([⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j u, false⟩] :
            PigeonholeTreeResolution.Clause (ccTotalQBFVars n k)) else []).length ≤ M ^ 4 := by
      refine Nat.le_trans (length_flatMap_le _ _ (k * n) fun i _ => ?_) ?_
      · refine Nat.le_trans (length_flatMap_le _ _ n fun j _ => ?_) (by simp)
        split <;> simp
      · simp only [List.length_finRange]
        have hkk : k * (k * n) = k * n * k := Nat.mul_comm k (k * n)
        rw [hkk]; exact Nat.le_trans hkkn (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : ((List.finRange k).flatMap fun i => (List.finRange k).flatMap fun j =>
        if i ≠ j then (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
          if u ≠ v then [([⟨ccQBFVarQ n k i u, false⟩, ⟨ccQBFVarQ n k j v, false⟩,
            ⟨ccQBFVarP n k u v, true⟩] : PigeonholeTreeResolution.Clause (ccTotalQBFVars n k))]
          else [] else []).length ≤ M ^ 4 := by
      refine Nat.le_trans (length_flatMap_le _ _ (k * (n * n)) fun i _ => ?_) ?_
      · refine Nat.le_trans (length_flatMap_le _ _ (n * n) fun j _ => ?_) (by simp)
        split
        · refine Nat.le_trans (length_flatMap_le _ _ n fun u _ => ?_) (by simp)
          refine Nat.le_trans (length_flatMap_le _ _ 1 fun v _ => ?_) (by simp)
          split <;> simp
        · simp
      · simp only [List.length_finRange]
        have heq : k * (k * (n * n)) = (k * n) * (k * n) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [heq]; exact hkn2
    omega
  have hcl_B_len : (ccQBFClausesB n k).length ≤ 7 * M ^ 4 := by
    dsimp only [ccQBFClausesB]
    simp only [List.length_append, List.length_singleton]
    refine Nat.le_trans (m := M ^ 4 + 2 * M ^ 4 + 3 * M ^ 4 + 1)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) (Nat.le_refl 1)) ?_
    · refine Nat.le_trans (length_flatMap_le _ _ n fun _ _ => by simp) ?_
      simp only [List.length_finRange]; exact Nat.le_trans hkn hM2_le
    · refine Nat.le_trans (length_flatMap_le _ _ (k * (n * 2)) fun i _ => ?_) ?_
      · refine Nat.le_trans (length_flatMap_le _ _ (n * 2) fun j _ => ?_) (by simp)
        refine Nat.le_trans (length_flatMap_le _ _ 2 fun u _ => ?_) (by simp)
        split <;> simp
      · simp only [List.length_finRange]
        have heq : k * (k * (n * 2)) = 2 * (k * n * k) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [heq]
        exact Nat.mul_le_mul_left 2 (Nat.le_trans hkkn (Nat.pow_le_pow_right (by omega) (by omega)))
    · refine Nat.le_trans (length_flatMap_le _ _ (k * (n * (n * 3))) fun i _ => ?_) ?_
      · refine Nat.le_trans (length_flatMap_le _ _ (n * (n * 3)) fun j _ => ?_) (by simp)
        refine Nat.le_trans (length_flatMap_le _ _ (n * 3) fun u _ => ?_) (by simp)
        refine Nat.le_trans (length_flatMap_le _ _ 3 fun v _ => ?_) (by simp)
        split <;> simp
      · simp only [List.length_finRange]
        have heq : k * (k * (n * (n * 3))) = 3 * ((k * n) * (k * n)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [heq]; exact Nat.mul_le_mul_left 3 hkn2
    · omega
  have hcl_width : ∀ c ∈ (cliqueCoCliquePCNF n k).matrix, c.length ≤ 3 * M ^ 4 := by
    intro qc hqc
    dsimp only [cliqueCoCliquePCNF, indexedCNFToPCNF] at hqc
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqc
    simp only [clauseToQClause, List.length_map]
    rcases List.mem_append.mp hc with hA | hB
    · dsimp only [ccQBFClausesA] at hA
      rcases List.mem_append.mp hA with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
          simp only [List.length_map, List.length_finRange]
          have : n ≤ M ^ 4 := Nat.le_trans hnM (Nat.le_self_pow (by omega) M); omega
        · simp only [List.mem_flatMap] at h2
          obtain ⟨_, _, _, _, hm⟩ := h2
          split at hm
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp; omega
          · cases hm
      · simp only [List.mem_flatMap] at h3
        obtain ⟨_, _, _, _, hm⟩ := h3
        split at hm
        · simp only [List.mem_flatMap] at hm
          obtain ⟨_, _, _, _, hmuv⟩ := hm
          split at hmuv
          · simp only [List.mem_singleton] at hmuv; subst hmuv; simp; omega
          · cases hmuv
        · cases hm
    · dsimp only [ccQBFClausesB] at hB
      rcases List.mem_append.mp hB with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · simp only [List.mem_flatMap] at h1
            obtain ⟨_, _, hm⟩ := h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp; omega
          · simp only [List.mem_flatMap] at h2
            obtain ⟨_, _, _, _, _, _, hm⟩ := h2
            split at hm
            · simp only [List.mem_singleton] at hm; subst hm; simp; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> (simp; omega)
        · simp only [List.mem_flatMap] at h3
          obtain ⟨_, _, _, _, _, _, _, _, hm⟩ := h3
          split at hm
          · simp only [List.mem_singleton] at hm; subst hm; simp; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> (simp; omega)
      · simp only [List.mem_singleton] at h4; subst h4
        simp only [List.length_map, List.length_finRange]; exact hnumW
  have hmat_len : ((cliqueCoCliquePCNF n k).matrix.map encodeQClauseW).length ≤ 10 * M ^ 4 := by
    simp only [List.length_map, cliqueCoCliquePCNF, indexedCNFToPCNF, List.length_append]
    omega
  have hmat : (encodeMatrixW (cliqueCoCliquePCNF n k).matrix).length ≤ 1900 * M ^ 12 := by
    dsimp only [encodeMatrixW]
    have hcw : ∀ w ∈ (cliqueCoCliquePCNF n k).matrix.map encodeQClauseW,
        w.length ≤ 63 * M ^ 8 := by
      intro w hw
      obtain ⟨qc, hqc, rfl⟩ := List.mem_map.mp hw
      have hlen_qc := hcl_width qc hqc
      dsimp only [encodeQClauseW]
      have hbd := encodePairList_length_le_uniform (qc.map encodeQLitW) (6 * M ^ 4 + 4) (fun lw hlw => by
        obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hlw
        have hv_in := (cliqueCoCliquePCNF n k).wf_matrix qc hqc ql hql
        dsimp only [cliqueCoCliquePCNF, indexedCNFToPCNF, prefixVars] at hv_in
        rw [List.map_map] at hv_in
        obtain ⟨v, _, hv_eq⟩ := List.mem_map.mp hv_in
        simp only [Function.comp_apply] at hv_eq
        simp only [encodeQLitW, pairWord_length, List.length_singleton, unary_length]
        have hv_lt : v.val < ccTotalQBFVars n k := v.isLt
        omega)
      have h3 : 3 * (6 * M ^ 4 + 4) + 1 ≤ 21 * M ^ 4 := by
        have : 16 ≤ M ^ 4 := by
          calc 16 = 2 ^ 4 := rfl
            _ ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
        omega
      calc (encodePairList (qc.map encodeQLitW)).length
          ≤ (qc.map encodeQLitW).length * (3 * (6 * M ^ 4 + 4) + 1) := hbd
        _ ≤ (3 * M ^ 4) * (21 * M ^ 4) := Nat.mul_le_mul (by simpa using hlen_qc) h3
        _ = (3 * 21) * (M ^ 4 * M ^ 4) := Nat.mul_mul_mul_comm 3 (M ^ 4) 21 (M ^ 4)
        _ = 63 * M ^ 8 := by rw [← Nat.pow_add]
    have hbdM := encodePairList_length_le_uniform _ (63 * M ^ 8) hcw
    have h3m : 3 * (63 * M ^ 8) + 1 ≤ 190 * M ^ 8 := by
      have : 1 ≤ M ^ 8 := Nat.pow_pos (by omega); omega
    calc (encodePairList ((cliqueCoCliquePCNF n k).matrix.map encodeQClauseW)).length
        ≤ ((cliqueCoCliquePCNF n k).matrix.map encodeQClauseW).length * (3 * (63 * M ^ 8) + 1) := hbdM
      _ ≤ (10 * M ^ 4) * (190 * M ^ 8) := Nat.mul_le_mul hmat_len h3m
      _ = (10 * 190) * (M ^ 4 * M ^ 8) := Nat.mul_mul_mul_comm 10 (M ^ 4) 190 (M ^ 8)
      _ = 1900 * M ^ 12 := by rw [← Nat.pow_add]
  dsimp only [encodePCNFW]
  rw [pairWord_length]
  have h16_le : 16 ≤ M ^ 4 := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
  have hM12_ge : 16 * M ^ 8 ≤ M ^ 12 := by
    calc 16 * M ^ 8 ≤ M ^ 4 * M ^ 8 := Nat.mul_le_mul_right _ h16_le
      _ = M ^ 12 := by rw [← Nat.pow_add]
  have h1M12 : 1 ≤ M ^ 12 := Nat.pow_pos (by omega)
  dsimp only [M] at hpref hmat hM12_ge h1M12
  omega

/-- **Exponential Proof-Word Bit-Length Lower Bound for `lquPlusQBFVerifier`:**
For every `t ≥ 2` and `n ≥ 256 * t ^ 8`, any proof word accepted by `lquPlusQBFVerifier` on
`encodePCNFW (cliqueCoCliquePCNF n (t ^ 2 + 1))` has bit-length `2 ^ t ≤ 2 * pf.length`. -/
theorem lquPlusQBFVerifier_cliqueCoClique_bitlen_lb {t n : Nat} (ht : 2 ≤ t)
    (hn : 256 * t ^ 8 ≤ n) {pf : BWord}
    (hacc : lquPlusQBFVerifier.accepts (encodePCNFW (cliqueCoCliquePCNF n (t ^ 2 + 1))) pf = true) :
    2 ^ t ≤ 2 * pf.length := by
  obtain ⟨π, hsz⟩ := lquPlusQBFVerifier_accepts_sound (cliqueCoCliquePCNF n (t ^ 2 + 1)) pf hacc
  have hlb := lquPlus_cliqueCoClique_exp_lb ht hn π
  omega

private theorem sq_le_two_pow (m : Nat) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 3
      · subst hk; decide
      · have hk4 : 4 ≤ k := by omega
        have h1 := ih hk4
        have h2 : 2 * k + 1 ≤ k * k := by
          have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
          omega
        have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
        rw [hsq, Nat.pow_succ]
        omega

private theorem exists_exp_gt_poly (A e : Nat) : ∃ t : Nat, 2 ≤ t ∧ A * (t + 2) ^ e < 2 ^ t := by
  let m := 2 * e + A + 6
  let t := 2 ^ m
  have hm4 : 4 ≤ m := by omega
  have ht2 : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [t] using this
  have ht_add : t + 2 ≤ 2 ^ (m + 1) := by
    rw [Nat.pow_succ]; omega
  have hpow : (t + 2) ^ e ≤ 2 ^ ((m + 1) * e) := by
    calc (t + 2) ^ e ≤ (2 ^ (m + 1)) ^ e := Nat.pow_le_pow_left ht_add e
      _ = 2 ^ ((m + 1) * e) := (Nat.pow_mul 2 (m + 1) e).symm
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  have hprod : A * (t + 2) ^ e < 2 ^ (A + (m + 1) * e) := by
    have hpos : 0 < 2 ^ ((m + 1) * e) := Nat.pow_pos (by omega)
    calc A * (t + 2) ^ e ≤ A * 2 ^ ((m + 1) * e) := Nat.mul_le_mul_left A hpow
      _ < 2 ^ A * 2 ^ ((m + 1) * e) := Nat.mul_lt_mul_of_pos_right hA hpos
      _ = 2 ^ (A + (m + 1) * e) := (Nat.pow_add 2 A ((m + 1) * e)).symm
  have hexp_le : A + (m + 1) * e ≤ m * m := by
    have h1 : (m + 1) * e ≤ m * (2 * e) := by
      have h2e : m * (2 * e) = 2 * (m * e) := by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul, h2e]
      have : e ≤ m * e := Nat.le_mul_of_pos_left e (by omega)
      omega
    have h2 : A + m * (2 * e) ≤ m * m := by
      have hm_eq : m * m = m * (2 * e) + m * A + m * 6 := by
        dsimp only [m]; rw [Nat.mul_add, Nat.mul_add]
      have hA_le : A ≤ m * A := Nat.le_mul_of_pos_left A (by omega)
      omega
    omega
  have hexp_t : A + (m + 1) * e ≤ t := Nat.le_trans hexp_le (sq_le_two_pow m hm4)
  exact ⟨t, ht2, Nat.lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hexp_t)⟩

private theorem evalPrefixAux_subset_matrix {P : Prefix} {m₁ m₂ : List QClause} {a : QAssign}
    (hsub : ∀ c ∈ m₁, c ∈ m₂) (h : evalPrefixAux P m₂ a = true) : evalPrefixAux P m₁ a = true := by
  induction P generalizing a with
  | nil =>
      simp only [evalPrefixAux, evalMatrix, List.all_eq_true] at h ⊢
      exact fun c hc => h c (hsub c hc)
  | cons e rest ih =>
      rcases e with ⟨q, v⟩
      cases q with
      | exist =>
          simp only [evalPrefixAux, Bool.or_eq_true] at h ⊢
          exact h.elim (fun h0 => Or.inl (ih h0)) (fun h1 => Or.inr (ih h1))
      | univ =>
          simp only [evalPrefixAux, Bool.and_eq_true] at h ⊢
          exact ⟨ih h.1, ih h.2⟩

/-- **Unconditional Super-Polynomial Lower Bound for Clocked `LQU+-Res` (`lquPlusQBFVerifier_not_polyBounded`):**
The genuine clocked `BinaryMachine` QBF proof verifier `lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord`
is **not** polynomially bounded (`¬ PolyBoundedFor lquPlusQBFVerifier`). -/
theorem lquPlusQBFVerifier_not_polyBounded : ¬ PolyBoundedFor lquPlusQBFVerifier := by
  rintro ⟨cp, kp, hbd⟩
  let A := 2 * cp * (2001 * 260 ^ 12) ^ kp + 1
  obtain ⟨t, ht2, hgt⟩ := exists_exp_gt_poly A (96 * kp)
  let n := 256 * t ^ 8
  let k := t ^ 2 + 1
  let Φ := cliqueCoCliquePCNF n k
  have hfalse : evalPCNF Φ = false := by
    dsimp only [Φ]
    rw [← cliqueCoCliqueSplitPCNF_toPCNF_eq n k]
    by_contra htrue
    have ht' : evalPCNF (cliqueCoCliqueSplitPCNF n k).toPCNF = true := by
      cases h : evalPCNF (cliqueCoCliqueSplitPCNF n k).toPCNF
      · exact False.elim (htrue h)
      · rfl
    obtain ⟨p, hp⟩ := (evalPrefixAux_pPrefix_eq_true_iff _ _ _
      (cliqueCoCliqueSplitPCNF n k).priv_ge _).mp ht'
    have hL : evalPCNF ((cliqueCoCliqueSplitPCNF n k).leftPCNF p) = true := by
      dsimp only [evalPCNF, SplitPCNF.leftPCNF]
      rw [evalPrefixAux_restrictClauseP p _ (cliqueCoCliqueSplitPCNF n k).priv_ge]
      exact evalPrefixAux_subset_matrix (fun c hc => List.mem_append_left _ hc) hp
    have hR : evalPCNF ((cliqueCoCliqueSplitPCNF n k).rightPCNF p) = true := by
      dsimp only [evalPCNF, SplitPCNF.rightPCNF]
      rw [evalPrefixAux_restrictClauseP p _ (cliqueCoCliqueSplitPCNF n k).priv_ge]
      exact evalPrefixAux_subset_matrix (fun c hc => List.mem_append_right _ hc) hp
    exact ((evalPCNF_cliqueCoClique_right_iff n k p).mp hR)
      ((evalPCNF_cliqueCoClique_left_iff n k p).mp hL)
  have hL_in : falsePCNFWord (encodePCNFW Φ) = true := by
    rw [falsePCNFWord_encode, hfalse]; rfl
  obtain ⟨pf, hpf_len, hacc⟩ := hbd (encodePCNFW Φ) hL_in
  have hlb : 2 ^ t ≤ 2 * pf.length := lquPlusQBFVerifier_cliqueCoClique_bitlen_lb ht2 (Nat.le_refl n) hacc
  have hnk : n + k + 2 ≤ 260 * (t + 2) ^ 8 := by
    have ht1 : 1 ≤ (t + 2) ^ 8 := Nat.pow_pos (by omega)
    have ht8 : t ^ 8 ≤ (t + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have ht2' : t ^ 2 ≤ (t + 2) ^ 8 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ht8
    dsimp only [n, k]; omega
  have henc : (encodePCNFW Φ).length + 1 ≤ (2001 * 260 ^ 12) * (t + 2) ^ 96 := by
    have h1 := encodePCNFW_cliqueCoClique_poly_len n k
    have h2 : (n + k + 2) ^ 12 ≤ 260 ^ 12 * (t + 2) ^ 96 := by
      calc (n + k + 2) ^ 12 ≤ (260 * (t + 2) ^ 8) ^ 12 := Nat.pow_le_pow_left hnk 12
        _ = 260 ^ 12 * ((t + 2) ^ 8) ^ 12 := Nat.mul_pow 260 _ 12
        _ = 260 ^ 12 * (t + 2) ^ 96 := by rw [← Nat.pow_mul]
    have hpos : 1 ≤ 260 ^ 12 * (t + 2) ^ 96 :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc (encodePCNFW Φ).length + 1
        ≤ 2000 * (n + k + 2) ^ 12 + 1 := Nat.succ_le_succ h1
      _ ≤ 2000 * (260 ^ 12 * (t + 2) ^ 96) + 260 ^ 12 * (t + 2) ^ 96 :=
            Nat.add_le_add (Nat.mul_le_mul_left 2000 h2) hpos
      _ = (2001 * 260 ^ 12) * (t + 2) ^ 96 := by
            rw [Nat.mul_assoc]; omega
  have hup : 2 * pf.length ≤ A * (t + 2) ^ (96 * kp) := by
    have hpow_le : ((encodePCNFW Φ).length + 1) ^ kp ≤
        (2001 * 260 ^ 12) ^ kp * (t + 2) ^ (96 * kp) := by
      calc ((encodePCNFW Φ).length + 1) ^ kp
          ≤ ((2001 * 260 ^ 12) * (t + 2) ^ 96) ^ kp := Nat.pow_le_pow_left henc kp
        _ = (2001 * 260 ^ 12) ^ kp * ((t + 2) ^ 96) ^ kp := Nat.mul_pow _ _ kp
        _ = (2001 * 260 ^ 12) ^ kp * (t + 2) ^ (96 * kp) := by rw [← Nat.pow_mul]
    calc 2 * pf.length
        ≤ 2 * (cp * ((encodePCNFW Φ).length + 1) ^ kp) := Nat.mul_le_mul_left 2 hpf_len
      _ = 2 * cp * ((encodePCNFW Φ).length + 1) ^ kp := (Nat.mul_assoc 2 cp _).symm
      _ ≤ 2 * cp * ((2001 * 260 ^ 12) ^ kp * (t + 2) ^ (96 * kp)) := Nat.mul_le_mul_left _ hpow_le
      _ = (2 * cp * (2001 * 260 ^ 12) ^ kp) * (t + 2) ^ (96 * kp) := (Nat.mul_assoc _ _ _).symm
      _ ≤ A * (t + 2) ^ (96 * kp) := Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
  omega

/-! ## Section 2: `Type 0` Clocked `BMPolyTimeFn` Feasible-Interpolation Circuit Extractors -/

private theorem unary_inj_ext {a b : Nat} (h : unary a = unary b) : a = b := by
  have hl := congrArg List.length h
  simp only [unary_length] at hl
  omega

private theorem encodePairList_inj_ext {xs ys : List BWord}
    (h : encodePairList xs = encodePairList ys) : xs = ys := by
  have hd := congrArg decodePairList h
  rw [decodePairList_encode, decodePairList_encode, Option.some.injEq] at hd
  exact hd

/-- Canonical binary word encoding of `InterpWire n`. -/
def encodeInterpWireW {n : Nat} : InterpWire n → BWord
  | .const b => pairWord [false] [b]
  | .lit v sign => pairWord [true, false] (pairWord (unary v.val) [sign])
  | .gate idx => pairWord [true, true] (unary idx)

/-- Injectivity of `encodeInterpWireW`. -/
theorem encodeInterpWireW_inj {n : Nat} {w₁ w₂ : InterpWire n}
    (h : encodeInterpWireW w₁ = encodeInterpWireW w₂) : w₁ = w₂ := by
  cases w₁ <;> cases w₂ <;> simp only [encodeInterpWireW, pairWord_inj] at h
  · injection h.2 with hb; subst hb; rfl
  · cases h.1
  · cases h.1
  · cases h.1
  · rcases h with ⟨_, hv, hs⟩
    have hv' := Fin.ext (unary_inj_ext hv)
    injection hs with hs'; subst hv'; subst hs'; rfl
  · cases h.1
  · cases h.1
  · cases h.1
  · rw [unary_inj_ext h.2]

/-- Canonical binary word encoding of `InterpGate n`. -/
def encodeInterpGateW {n : Nat} : InterpGate n → BWord
  | .not w => pairWord [false] (encodeInterpWireW w)
  | .and l r => pairWord [true, false] (pairWord (encodeInterpWireW l) (encodeInterpWireW r))
  | .or l r => pairWord [true, true] (pairWord (encodeInterpWireW l) (encodeInterpWireW r))

/-- Injectivity of `encodeInterpGateW`. -/
theorem encodeInterpGateW_inj {n : Nat} {g₁ g₂ : InterpGate n}
    (h : encodeInterpGateW g₁ = encodeInterpGateW g₂) : g₁ = g₂ := by
  cases g₁ <;> cases g₂ <;> simp only [encodeInterpGateW, pairWord_inj] at h
  · rw [encodeInterpWireW_inj h.2]
  · cases h.1
  · cases h.1
  · cases h.1
  · rw [encodeInterpWireW_inj h.2.1, encodeInterpWireW_inj h.2.2]
  · cases h.1
  · cases h.1
  · cases h.1
  · rw [encodeInterpWireW_inj h.2.1, encodeInterpWireW_inj h.2.2]

/-- Canonical binary word encoding of `InterpCircuit n`. -/
def encodeInterpCircuitW {n : Nat} (C : InterpCircuit n) : BWord :=
  pairWord (encodePairList (C.gates.map encodeInterpGateW)) (encodeInterpWireW C.output)

/-- Injectivity of `encodeInterpCircuitW`. -/
theorem encodeInterpCircuitW_inj {n : Nat} {C₁ C₂ : InterpCircuit n}
    (h : encodeInterpCircuitW C₁ = encodeInterpCircuitW C₂) : C₁ = C₂ := by
  dsimp only [encodeInterpCircuitW] at h
  obtain ⟨hg, ho⟩ := pairWord_inj.mp h
  have hg' : C₁.gates = C₂.gates :=
    List.map_injective_iff.mpr (fun _ _ he => encodeInterpGateW_inj he) (encodePairList_inj_ext hg)
  have ho' : C₁.output = C₂.output := encodeInterpWireW_inj ho
  cases C₁; cases C₂; simp only at hg' ho'; subst hg'; subst ho'; rfl

/-- Canonical binary word encoding of `MonoWire n`. -/
def encodeMonoWireW {n : Nat} : MonoWire n → BWord
  | .const b => pairWord [false] [b]
  | .var v => pairWord [true, false] (unary v.val)
  | .gate idx => pairWord [true, true] (unary idx)

/-- Injectivity of `encodeMonoWireW`. -/
theorem encodeMonoWireW_inj {n : Nat} {w₁ w₂ : MonoWire n}
    (h : encodeMonoWireW w₁ = encodeMonoWireW w₂) : w₁ = w₂ := by
  cases w₁ <;> cases w₂ <;> simp only [encodeMonoWireW, pairWord_inj] at h
  · injection h.2 with hb; subst hb; rfl
  · cases h.1
  · cases h.1
  · cases h.1
  · rw [Fin.ext (unary_inj_ext h.2)]
  · cases h.1
  · cases h.1
  · cases h.1
  · rw [unary_inj_ext h.2]

/-- Canonical binary word encoding of `MonoGate n`. -/
def encodeMonoGateW {n : Nat} : MonoGate n → BWord
  | .and l r => pairWord [false] (pairWord (encodeMonoWireW l) (encodeMonoWireW r))
  | .or l r => pairWord [true] (pairWord (encodeMonoWireW l) (encodeMonoWireW r))

/-- Injectivity of `encodeMonoGateW`. -/
theorem encodeMonoGateW_inj {n : Nat} {g₁ g₂ : MonoGate n}
    (h : encodeMonoGateW g₁ = encodeMonoGateW g₂) : g₁ = g₂ := by
  cases g₁ <;> cases g₂ <;> simp only [encodeMonoGateW, pairWord_inj] at h
  · rw [encodeMonoWireW_inj h.2.1, encodeMonoWireW_inj h.2.2]
  · cases h.1
  · cases h.1
  · rw [encodeMonoWireW_inj h.2.1, encodeMonoWireW_inj h.2.2]

/-- Canonical binary word encoding of `MonotoneCircuit n`. -/
def encodeMonoCircuitW {n : Nat} (C : MonotoneCircuit n) : BWord :=
  pairWord (encodePairList (C.gates.map encodeMonoGateW)) (encodeMonoWireW C.output)

/-- Injectivity of `encodeMonoCircuitW`. -/
theorem encodeMonoCircuitW_inj {n : Nat} {C₁ C₂ : MonotoneCircuit n}
    (h : encodeMonoCircuitW C₁ = encodeMonoCircuitW C₂) : C₁ = C₂ := by
  dsimp only [encodeMonoCircuitW] at h
  obtain ⟨hg, ho⟩ := pairWord_inj.mp h
  have hg' : C₁.gates = C₂.gates :=
    List.map_injective_iff.mpr (fun _ _ he => encodeMonoGateW_inj he) (encodePairList_inj_ext hg)
  have ho' : C₁.output = C₂.output := encodeMonoWireW_inj ho
  cases C₁; cases C₂; simp only at hg' ho'; subst hg'; subst ho'; rfl

/-- Canonical binary word encoding of a Boolean universal annotation `List (Nat × Bool)`. -/
def encodeBoolAnnotW (ξ : List (Nat × Bool)) : BWord :=
  encodePairList (ξ.map fun p => pairWord (unary p.1) [p.2])

/-- Canonical binary word encoding of an `IR(M)` annotation `List (Nat × LDPol)`. -/
def encodeLDAnnotW (σ : List (Nat × LDPol)) : BWord :=
  encodePairList (σ.map fun p => pairWord (unary p.1) (encodeLDPolW p.2))

/-- Canonical binary word encoding of an `IRMLit`. -/
def encodeIRMLitW (l : IRMLit) : BWord :=
  pairWord [l.sign] (pairWord (unary l.var) (encodeLDAnnotW l.annot))

/-- Canonical binary word encoding of an `IRMClause`. -/
def encodeIRMClauseW (c : IRMClause) : BWord :=
  encodePairList (c.map encodeIRMLitW)

/-- Canonical binary word encoding of an `IRMStep` aligned with `encodeLDStepW` on tags `[false]`
(axiom) and `[true, true]` (resolution). -/
def encodeIRMStepW : IRMStep → BWord
  | .axiomClause raw c =>
      pairWord [false] (pairWord (encodeQClauseW raw) (encodeIRMClauseW c))
  | .inst idx ξ c =>
      pairWord [true, false] (pairWord (unary idx) (pairWord (encodeBoolAnnotW ξ) (encodeIRMClauseW c)))
  | .merge idx v s τ₁ τ₂ c =>
      pairWord [true, false, false]
        (pairWord (unary idx)
          (pairWord (unary v)
            (pairWord [s]
              (pairWord (encodeLDAnnotW τ₁)
                (pairWord (encodeLDAnnotW τ₂) (encodeIRMClauseW c))))))
  | .resolve v τ ξ σ iL iR c =>
      pairWord [true, true]
        (pairWord (unary v)
          (pairWord (unary iL)
            (pairWord (unary iR)
              (pairWord (encodeBoolAnnotW τ)
                (pairWord (encodeLDAnnotW ξ)
                  (pairWord (encodeLDAnnotW σ) (encodeIRMClauseW c)))))))

/-- Canonical binary word encoding of an `IRMCalcProof` step sequence. -/
def encodeIRMCalcStepsW (steps : List IRMStep) : BWord :=
  encodePairList (steps.map encodeIRMStepW)

/-- Canonical binary word encoding of an optional selector variable `Option Nat`. -/
def encodeOptVarW : Option Nat → BWord
  | none => [false]
  | some b => pairWord [true] (unary b)

/-- Canonical binary word encoding of an `LQUSplitSpec` (supporting both `SplitPCNF` and `F^b`). -/
def encodeLQUSplitSpecW (S : LQUSplitSpec) : BWord :=
  pairWord (unary S.nP)
    (pairWord (encodeMatrixW S.matrixA)
      (pairWord (encodeOptVarW S.optB)
        (encodePairList (((prefixVars S.privPrefix).filter S.isR).map unary))))

/-- Canonical binary word encoding of an `IRSplitSpec` (supporting both `SplitPCNF` and `F^b`). -/
def encodeIRSplitSpecW (S : IRSplitSpec) : BWord :=
  pairWord (unary S.nP)
    (pairWord (encodeMatrixW S.matrixA)
      (pairWord [false]
        (encodePairList (((prefixVars S.privPrefix).filter S.isR).map unary))))

/-! ### Bounded-Length Word Primitives & Unified Clocked Circuit Extractor -/

private def constFalseW : BWord := pairWord [false] [false]
private def constTrueW : BWord := pairWord [false] [true]

private def clampBoundW (uW : BWord) : BWord :=
  List.replicate (uW.length * 3) true ++ List.replicate 14 true

private theorem clampBoundW_length (uW : BWord) :
    (clampBoundW uW).length = 3 * uW.length + 14 := by
  simp only [clampBoundW, List.length_append, List.length_replicate]; omega

private theorem core_clampBoundW {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => clampBoundW (f u)) :=
  (core_append (core_unaryLenMul hf (core_const [true, true, true]))
    (core_const (List.replicate 14 true))).of_eq fun _ => by simp [clampBoundW]

private def clampWordLenW (w bound fallback : BWord) : BWord :=
  if decide (w.length < bound.length) then w else fallback

private theorem clampWordLenW_length_le (w bound fallback : BWord) :
    (clampWordLenW w bound fallback).length ≤ max bound.length fallback.length := by
  dsimp only [clampWordLenW]
  split
  · rename_i h; rw [decide_eq_true_eq] at h; omega
  · omega

private theorem core_clampWordLenW {fw fb ff : BWord → BWord}
    (hw : CorePolyTimeFn fw) (hb : CorePolyTimeFn fb) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun u => clampWordLenW (fw u) (fb u) (ff u)) := by
  have huW : CorePolyTimeFn (fun u => unary (fw u).length) :=
    (core_append (core_unaryLenMul hw (core_const [true])) (core_const [false])).of_eq fun _ => by
      simp [unary]
  have huB : CorePolyTimeFn (fun u => unary (fb u).length) :=
    (core_append (core_unaryLenMul hb (core_const [true])) (core_const [false])).of_eq fun _ => by
      simp [unary]
  have hlt : CorePolyTimeFn (fun u => [decide ((fw u).length < (fb u).length)]) :=
    (core_unaryLT_of huW huB).of_eq fun u => by
      have h1 := (isUnaryWordBool_iff (unary (fw u).length)).mpr ⟨(fw u).length, rfl⟩
      have h2 := (isUnaryWordBool_iff (unary (fb u).length)).mpr ⟨(fb u).length, rfl⟩
      simp only [h1, h2, unary_length, Bool.true_and, Nat.add_lt_add_iff_right]
  exact core_iteBool hlt hw hf

private def getWireOrConstFalseW (wLen wiresRev idxW : BWord) : BWord :=
  if isUnaryWordBool idxW && isUnaryWordBool wLen && decide (idxW.length < wLen.length) then
    getRevWord wLen wiresRev idxW
  else constFalseW

private theorem core_getWireOrConstFalseW {wlFn wrFn idxFn : BWord → BWord}
    (hwl : CorePolyTimeFn wlFn) (hwr : CorePolyTimeFn wrFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => getWireOrConstFalseW (wlFn u) (wrFn u) (idxFn u)) :=
  core_iteBool (core_unaryLT_of hidx hwl) (core_getRevWord_of hwl hwr hidx) (core_const constFalseW)

private theorem getWireOrConstFalseW_eq {xs : List BWord} {idx : Nat} :
    getWireOrConstFalseW (unary xs.length) (encodePairList xs.reverse) (unary idx) =
      xs.getD idx constFalseW := by
  dsimp only [getWireOrConstFalseW]
  have h1 := (isUnaryWordBool_iff (unary idx)).mpr ⟨idx, rfl⟩
  have h2 := (isUnaryWordBool_iff (unary xs.length)).mpr ⟨xs.length, rfl⟩
  simp only [h1, h2, unary_length, Bool.true_and, Nat.add_lt_add_iff_right]
  by_cases hlt : idx < xs.length
  · simp only [hlt, decide_true, ↓reduceIte, getRevWord_eq hlt, List.getD_eq_getElem _ _ hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

private def safeWireW (uW wLen wiresRev idxW : BWord) : BWord :=
  clampWordLenW (getWireOrConstFalseW wLen wiresRev idxW) (clampBoundW uW) constFalseW

private theorem safeWireW_length_le (uW wLen wiresRev idxW : BWord) :
    (safeWireW uW wLen wiresRev idxW).length ≤ 3 * uW.length + 14 := by
  dsimp only [safeWireW]
  have h1 := clampWordLenW_length_le (getWireOrConstFalseW wLen wiresRev idxW)
    (clampBoundW uW) constFalseW
  have h2 := clampBoundW_length uW
  have h3 : constFalseW.length = 4 := rfl
  omega

private theorem core_safeWireW {uFn wlFn wrFn idxFn : BWord → BWord}
    (hu : CorePolyTimeFn uFn) (hwl : CorePolyTimeFn wlFn)
    (hwr : CorePolyTimeFn wrFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun q => safeWireW (uFn q) (wlFn q) (wrFn q) (idxFn q)) :=
  core_clampWordLenW (core_getWireOrConstFalseW hwl hwr hidx)
    (core_clampBoundW hu) (core_const constFalseW)

/-- Single-step word-level interpolant circuit builder unified across `LQU+-Res` (`isIRM = false`)
and `IR(M)-calc` (`isIRM = true`), in general (`mono = false`) and monotone (`mono = true`) modes. -/
def extractCircuitStepW (mono isIRM : Bool) (stW accW uW : BWord) : BWord :=
  let specW := fstWord uW
  let nPW := fstWord specW
  let s1 := sndWord specW
  let matAW := fstWord s1
  let s2 := sndWord s1
  let optBW := fstWord s2
  let rVarsW := sndWord s2
  let gPart := fstWord accW
  let gLen := fstWord gPart
  let gatesRev := sndWord gPart
  let wPart := sndWord accW
  let wLen := fstWord wPart
  let wiresRev := sndWord wPart
  let tag := fstWord stW
  let body := sndWord stW
  if tag == [false] then
    let rawW := if isIRM then fstWord body else body
    let w := if pairListMemW rawW matAW then constFalseW else constTrueW
    pairWord (pairWord gLen gatesRev) (pairWord (true :: wLen) (pairWord w wiresRev))
  else if tag == [true, true] then
    let pivW := fstWord body
    let r1 := sndWord body
    let iLW := fstWord r1
    let iRW := fstWord (sndWord r1)
    let wL := safeWireW uW wLen wiresRev iLW
    let wR := safeWireW uW wLen wiresRev iRW
    let kW := clampWordLenW gLen (clampBoundW uW) [false]
    if isUnaryWordBool pivW && isUnaryWordBool nPW && decide (pivW.length < nPW.length) then
      if mono then
        let g0 := pairWord [true] (pairWord (pairWord [true, false] pivW) wL)
        let g1 := pairWord [false] (pairWord (pairWord [true, true] kW) wR)
        let newW := pairWord [true, true] (true :: kW)
        pairWord (pairWord (true :: true :: gLen) (pairWord g1 (pairWord g0 gatesRev)))
          (pairWord (true :: wLen) (pairWord newW wiresRev))
      else
        let g0 := pairWord [true, false] (pairWord (pairWord [true, false] (pairWord pivW [true])) wR)
        let g1 := pairWord [true, false] (pairWord (pairWord [true, false] (pairWord pivW [false])) wL)
        let g2 := pairWord [true, true]
          (pairWord (pairWord [true, true] kW) (pairWord [true, true] (true :: kW)))
        let newW := pairWord [true, true] (true :: true :: kW)
        pairWord
          (pairWord (true :: true :: true :: gLen)
            (pairWord g2 (pairWord g1 (pairWord g0 gatesRev))))
          (pairWord (true :: wLen) (pairWord newW wiresRev))
    else if optBW == pairWord [true] pivW then
      pairWord (pairWord gLen gatesRev) (pairWord (true :: wLen) (pairWord wL wiresRev))
    else if pairListMemW pivW rVarsW then
      let g0 := pairWord (if mono then [false] else [true, false]) (pairWord wL wR)
      let newW := pairWord [true, true] kW
      pairWord (pairWord (true :: gLen) (pairWord g0 gatesRev))
        (pairWord (true :: wLen) (pairWord newW wiresRev))
    else
      let g0 := pairWord (if mono then [true] else [true, true]) (pairWord wL wR)
      let newW := pairWord [true, true] kW
      pairWord (pairWord (true :: gLen) (pairWord g0 gatesRev))
        (pairWord (true :: wLen) (pairWord newW wiresRev))
  else
    let idxW := if isIRM then fstWord body else fstWord (sndWord body)
    let w := safeWireW uW wLen wiresRev idxW
    pairWord (pairWord gLen gatesRev) (pairWord (true :: wLen) (pairWord w wiresRev))

private theorem core_extractCircuitStepW (mono isIRM : Bool) :
    CorePolyTimeFn (fun q =>
      extractCircuitStepW mono isIRM (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  let fSt := core_fst
  let fAcc := core_fst_of core_snd
  let fU := core_snd_of core_snd
  let fSpec := core_fst_of fU
  let fNP := core_fst_of fSpec
  let fS1 := core_snd_of fSpec
  let fMatA := core_fst_of fS1
  let fS2 := core_snd_of fS1
  let fOptB := core_fst_of fS2
  let fRVars := core_snd_of fS2
  let fGPart := core_fst_of fAcc
  let fGLen := core_fst_of fGPart
  let fGRev := core_snd_of fGPart
  let fWPart := core_snd_of fAcc
  let fWLen := core_fst_of fWPart
  let fWRev := core_snd_of fWPart
  let fTag := core_fst_of fSt
  let fBody := core_snd_of fSt
  have fRaw : CorePolyTimeFn (fun q =>
      if isIRM then fstWord (sndWord (fstWord q)) else sndWord (fstWord q)) := by
    cases isIRM
    · exact fBody
    · exact core_fst_of fBody
  have fAxW := core_iteBool (core_pairListMemW fRaw fMatA)
    (core_const constFalseW) (core_const constTrueW)
  have fAxRes := core_pair (core_pair fGLen fGRev)
    (core_pair (core_consBit_of fWLen true) (core_pair fAxW fWRev))
  let fPiv := core_fst_of fBody
  let fR1 := core_snd_of fBody
  let fIL := core_fst_of fR1
  let fIR := core_fst_of (core_snd_of fR1)
  have fWL := core_safeWireW fU fWLen fWRev fIL
  have fWR := core_safeWireW fU fWLen fWRev fIR
  have fK := core_clampWordLenW fGLen (core_clampBoundW fU) (core_const [false])
  have fSharedRes : CorePolyTimeFn (fun q =>
      let stW := fstWord q
      let accW := fstWord (sndWord q)
      let uW := sndWord (sndWord q)
      let gLen := fstWord (fstWord accW)
      let gatesRev := sndWord (fstWord accW)
      let wLen := fstWord (sndWord accW)
      let wiresRev := sndWord (sndWord accW)
      let pivW := fstWord (sndWord stW)
      let iLW := fstWord (sndWord (sndWord stW))
      let iRW := fstWord (sndWord (sndWord (sndWord stW)))
      let wL := safeWireW uW wLen wiresRev iLW
      let wR := safeWireW uW wLen wiresRev iRW
      let kW := clampWordLenW gLen (clampBoundW uW) [false]
      if mono then
        let g0 := pairWord [true] (pairWord (pairWord [true, false] pivW) wL)
        let g1 := pairWord [false] (pairWord (pairWord [true, true] kW) wR)
        let newW := pairWord [true, true] (true :: kW)
        pairWord (pairWord (true :: true :: gLen) (pairWord g1 (pairWord g0 gatesRev)))
          (pairWord (true :: wLen) (pairWord newW wiresRev))
      else
        let g0 := pairWord [true, false] (pairWord (pairWord [true, false] (pairWord pivW [true])) wR)
        let g1 := pairWord [true, false] (pairWord (pairWord [true, false] (pairWord pivW [false])) wL)
        let g2 := pairWord [true, true]
          (pairWord (pairWord [true, true] kW) (pairWord [true, true] (true :: kW)))
        let newW := pairWord [true, true] (true :: true :: kW)
        pairWord
          (pairWord (true :: true :: true :: gLen)
            (pairWord g2 (pairWord g1 (pairWord g0 gatesRev))))
          (pairWord (true :: wLen) (pairWord newW wiresRev))) := by
    cases mono
    · have fG0 := core_pair (core_const [true, false])
        (core_pair (core_pair (core_const [true, false]) (core_pair fPiv (core_const [true]))) fWR)
      have fG1 := core_pair (core_const [true, false])
        (core_pair (core_pair (core_const [true, false]) (core_pair fPiv (core_const [false]))) fWL)
      have fG2 := core_pair (core_const [true, true])
        (core_pair (core_pair (core_const [true, true]) fK)
          (core_pair (core_const [true, true]) (core_consBit_of fK true)))
      have fNW := core_pair (core_const [true, true])
        (core_consBit_of (core_consBit_of fK true) true)
      exact core_pair
        (core_pair (core_consBit_of (core_consBit_of (core_consBit_of fGLen true) true) true)
          (core_pair fG2 (core_pair fG1 (core_pair fG0 fGRev))))
        (core_pair (core_consBit_of fWLen true) (core_pair fNW fWRev))
    · have fG0 := core_pair (core_const [true])
        (core_pair (core_pair (core_const [true, false]) fPiv) fWL)
      have fG1 := core_pair (core_const [false])
        (core_pair (core_pair (core_const [true, true]) fK) fWR)
      have fNW := core_pair (core_const [true, true]) (core_consBit_of fK true)
      exact core_pair
        (core_pair (core_consBit_of (core_consBit_of fGLen true) true)
          (core_pair fG1 (core_pair fG0 fGRev)))
        (core_pair (core_consBit_of fWLen true) (core_pair fNW fWRev))
  have fOptBRes := core_pair (core_pair fGLen fGRev)
    (core_pair (core_consBit_of fWLen true) (core_pair fWL fWRev))
  have fAndRes :=
    let fG0 := core_pair (core_const (if mono then [false] else [true, false])) (core_pair fWL fWR)
    let fNW := core_pair (core_const [true, true]) fK
    core_pair (core_pair (core_consBit_of fGLen true) (core_pair fG0 fGRev))
      (core_pair (core_consBit_of fWLen true) (core_pair fNW fWRev))
  have fOrRes :=
    let fG0 := core_pair (core_const (if mono then [true] else [true, true])) (core_pair fWL fWR)
    let fNW := core_pair (core_const [true, true]) fK
    core_pair (core_pair (core_consBit_of fGLen true) (core_pair fG0 fGRev))
      (core_pair (core_consBit_of fWLen true) (core_pair fNW fWRev))
  have fResBranch := core_iteBool (core_unaryLT_of fPiv fNP) fSharedRes
    (core_iteBool (core_eq fOptB (core_pair (core_const [true]) fPiv)) fOptBRes
      (core_iteBool (core_pairListMemW fPiv fRVars) fAndRes fOrRes))
  have fIdx : CorePolyTimeFn (fun q =>
      if isIRM then fstWord (sndWord (fstWord q)) else fstWord (sndWord (sndWord (fstWord q)))) := by
    cases isIRM
    · exact core_fst_of (core_snd_of fBody)
    · exact core_fst_of fBody
  have fCopyW := core_safeWireW fU fWLen fWRev fIdx
  have fCopyRes := core_pair (core_pair fGLen fGRev)
    (core_pair (core_consBit_of fWLen true) (core_pair fCopyW fWRev))
  exact core_iteBool (core_eq fTag (core_const [false])) fAxRes
    (core_iteBool (core_eq fTag (core_const [true, true])) fResBranch fCopyRes)

private theorem fst_snd_weighted_sum_le (w : BWord) :
    2 * (fstWord w).length + (sndWord w).length ≤ w.length := by
  cases w with
  | nil => simp [fstWord, sndWord, unpairWord, parseUnary]
  | cons b bs => have := fst_snd_length_lt (List.cons_ne_nil b bs); omega

private theorem extractCircuitStepW_length_le (mono isIRM : Bool) (stW accW uW : BWord) :
    (extractCircuitStepW mono isIRM stW accW uW).length ≤
      accW.length + 32 * stW.length + 600 * (uW.length + 1) ^ 1 := by
  have hacc := fst_snd_weighted_sum_le accW
  have hg := fst_snd_weighted_sum_le (fstWord accW)
  have hw := fst_snd_weighted_sum_le (sndWord accW)
  have hpiv : (fstWord (sndWord stW)).length ≤ stW.length :=
    Nat.le_trans (fstWord_length_le _) (sndWord_length_le _)
  have hk : (clampWordLenW (fstWord (fstWord accW)) (clampBoundW uW) [false]).length ≤
      3 * uW.length + 14 := by
    have h1 := clampWordLenW_length_le (fstWord (fstWord accW)) (clampBoundW uW) [false]
    have h2 := clampBoundW_length uW
    simp only [List.length_cons, List.length_nil] at h1
    omega
  have hwL := safeWireW_length_le uW (fstWord (sndWord accW)) (sndWord (sndWord accW))
    (fstWord (sndWord (sndWord stW)))
  have hwR := safeWireW_length_le uW (fstWord (sndWord accW)) (sndWord (sndWord accW))
    (fstWord (sndWord (sndWord (sndWord stW))))
  have hwC1 := safeWireW_length_le uW (fstWord (sndWord accW)) (sndWord (sndWord accW))
    (fstWord (sndWord stW))
  have hwC2 := safeWireW_length_le uW (fstWord (sndWord accW)) (sndWord (sndWord accW))
    (fstWord (sndWord (sndWord stW)))
  dsimp only [extractCircuitStepW]
  split
  · have hw_ax : ∀ b : Bool, (if b = true then constFalseW else constTrueW).length = 4 :=
      fun b => by cases b <;> simp [constFalseW, constTrueW]
    simp only [pairWord_length, List.length_cons, hw_ax, Nat.pow_one]
    omega
  · split
    · split
      · cases mono
        · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_cons,
            List.length_nil, Nat.pow_one]
          omega
        · simp only [↓reduceIte, pairWord_length, List.length_cons, List.length_nil, Nat.pow_one]
          omega
      · split
        · simp only [pairWord_length, List.length_cons, Nat.pow_one]
          omega
        · split <;> cases mono <;> (
            simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_cons,
              List.length_nil, Nat.pow_one]
            omega)
    · cases isIRM
      · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_cons, Nat.pow_one]
        omega
      · simp only [↓reduceIte, pairWord_length, List.length_cons, Nat.pow_one]
        omega

/-- Unified word-level circuit extractor taking `uW = pairWord specW stepsW` and returning an
encoded `InterpCircuit` (`mono = false`) or `MonotoneCircuit` (`mono = true`). -/
def extractCircuitW (mono isIRM : Bool) (uW : BWord) : BWord :=
  let init := pairWord (pairWord [false] []) (pairWord [false] [])
  let res := pairListFoldlW (extractCircuitStepW mono isIRM) (sndWord uW) init uW
  let gatesRev := sndWord (fstWord res)
  let wiresRev := sndWord (sndWord res)
  pairWord (pairListRevW gatesRev) (if wiresRev.isEmpty then constFalseW else fstWord wiresRev)

/-- `extractCircuitW` is in `CorePolyTimeFn` for all `(mono, isIRM)`. -/
theorem core_extractCircuitW (mono isIRM : Bool) :
    CorePolyTimeFn (extractCircuitW mono isIRM) := by
  have hfold := core_pairListFoldlW_linear
    (xsFn := sndWord)
    (initFn := fun _ => pairWord (pairWord [false] []) (pairWord [false] []))
    (itemStep := extractCircuitStepW mono isIRM)
    core_snd (core_const _) (core_extractCircuitStepW mono isIRM) 32 600 1
    (fun u item st _ => extractCircuitStepW_length_le mono isIRM item st u)
  let fGRev := core_snd_of (core_fst_of hfold)
  let fWRev := core_snd_of (core_snd_of hfold)
  exact core_pair (core_pairListRevW fGRev)
    (core_iteBool (core_isNil_of fWRev) (core_const constFalseW) (core_fst_of fWRev))

/-- Clocked general interpolant extractor for `LQU+-Res` (covers both `SplitPCNF` and `F^b`). -/
def extractLQUPlusInterpW : BWord → BWord := extractCircuitW false false

/-- Clocked monotone interpolant extractor for `LQU+-Res` (covers both `SplitPCNF` and `F^b`). -/
def extractLQUPlusMonoW : BWord → BWord := extractCircuitW true false

/-- Clocked general interpolant extractor for `IR(M)-calc` (covers both `SplitPCNF` and `F^b`). -/
def extractIRMInterpW : BWord → BWord := extractCircuitW false true

/-- Clocked monotone interpolant extractor for `IR(M)-calc` (covers both `SplitPCNF` and `F^b`). -/
def extractIRMMonoW : BWord → BWord := extractCircuitW true true

/-- **`LQU+-Res` General Circuit Extractor is a Clocked `BMPolyTimeFn`:**
lifted via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` to a concrete clocked
`BinaryMachine` transducer. -/
theorem extractLQUPlusInterpW_bmPolyTime : BMPolyTimeFn extractLQUPlusInterpW :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_extractCircuitW false false)

/-- **`LQU+-Res` Monotone Circuit Extractor is a Clocked `BMPolyTimeFn`:**
lifted via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` to a concrete clocked
`BinaryMachine` transducer. -/
theorem extractLQUPlusMonoW_bmPolyTime : BMPolyTimeFn extractLQUPlusMonoW :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_extractCircuitW true false)

/-- **`IR(M)-calc` General Circuit Extractor is a Clocked `BMPolyTimeFn`:**
lifted via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` to a concrete clocked
`BinaryMachine` transducer. -/
theorem extractIRMInterpW_bmPolyTime : BMPolyTimeFn extractIRMInterpW :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_extractCircuitW false true)

/-- **`IR(M)-calc` Monotone Circuit Extractor is a Clocked `BMPolyTimeFn`:**
lifted via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` to a concrete clocked
`BinaryMachine` transducer. -/
theorem extractIRMMonoW_bmPolyTime : BMPolyTimeFn extractIRMMonoW :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_extractCircuitW true true)

/-! ### Bit-for-Bit Agreement with `extractLQUPlusSpec*` & `extractIRMSpec*` -/

private theorem mem_privPrefix_of_mem_toPCNF {nP : Nat} {P : Prefix} {v : Nat}
    (hv : v ∈ prefixVars (pPrefix nP ++ P)) (hge : ¬(v < nP)) : v ∈ prefixVars P := by
  dsimp only [prefixVars] at hv ⊢
  rw [List.map_append, List.mem_append] at hv
  rcases hv with hL | hR
  · have hr := prefixVars_pPrefix nP
    dsimp only [prefixVars] at hr
    rw [hr, List.mem_range] at hL
    exact False.elim (hge hL)
  · exact hR

private theorem pairListMemW_rVars_eq {P : Prefix} {isR : Nat → Bool} {v : Nat}
    (hv : v ∈ prefixVars P) :
    pairListMemW (unary v) (encodePairList (((prefixVars P).filter isR).map unary)) = isR v := by
  rw [pairListMemW_encode]
  cases h : isR v
  · rw [decide_eq_false_iff_not]
    intro hm
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
    rw [unary_inj_ext heq] at hw
    have hf := (List.mem_filter.mp hw).2
    rw [h] at hf; cases hf
  · rw [decide_eq_true_iff]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hv, h⟩)

private theorem encodeOptVarW_beq_eq (o : Option Nat) (v : Nat) :
    (encodeOptVarW o == pairWord [true] (unary v)) = (o == some v) := by
  cases o with
  | none =>
      dsimp only [encodeOptVarW]
      have hne : ([false] : BWord) ≠ pairWord [true] (unary v) := fun he => by
        have hl := congrArg List.length he
        rw [pairWord_length] at hl
        simp only [List.length_cons, List.length_nil] at hl; omega
      simp [hne]
  | some b =>
      dsimp only [encodeOptVarW]
      by_cases hbv : b = v
      · subst hbv; simp
      · have hne : pairWord [true] (unary b) ≠ pairWord [true] (unary v) := fun he =>
          hbv (unary_inj_ext (pairWord_inj.mp he).2)
        simp [hbv, hne]

private theorem pairListMemW_matrixA_eq (matA : List QClause) (raw : QClause) :
    pairListMemW (encodeQClauseW raw) (encodeMatrixW matA) = decide (raw ∈ matA) := by
  dsimp only [encodeMatrixW]
  rw [pairListMemW_encode]
  by_cases hm : raw ∈ matA
  · simp [hm, List.mem_map_of_mem hm]
  · simp only [hm, decide_false, decide_eq_false_iff_not]
    intro h
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp h
    have hd := congrArg decodeQClauseW heq
    rw [decodeQClauseW_encode, decodeQClauseW_encode, Option.some.injEq] at hd
    exact hm (hd ▸ hc)

private theorem unaryLT_unary_eq (a b : Nat) :
    (isUnaryWordBool (unary a) && isUnaryWordBool (unary b) &&
      decide ((unary a).length < (unary b).length)) = decide (a < b) := by
  have h1 := (isUnaryWordBool_iff (unary a)).mpr ⟨a, rfl⟩
  have h2 := (isUnaryWordBool_iff (unary b)).mpr ⟨b, rfl⟩
  simp only [h1, h2, unary_length, Bool.true_and, Nat.add_lt_add_iff_right]

private theorem getD_last_wire_word {α : Type} (enc : α → BWord) (d : α) (xs : List α)
    (hne : xs ≠ []) :
    (if (encodePairList (xs.map enc).reverse).isEmpty then constFalseW
     else fstWord (encodePairList (xs.map enc).reverse)) =
      enc (xs.getD (xs.length - 1) d) := by
  have hlt : xs.length - 1 < xs.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  rw [List.getD_eq_getElem _ _ hlt, ← List.getLast_eq_getElem hne]
  have hrne : xs.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  cases hr : xs.reverse with
  | nil => exact False.elim (hrne hr)
  | cons hd tl =>
      have hhd : hd = xs.getLast hne := by
        have h := List.head_reverse hrne
        rw [List.head_eq_iff_head?_eq_some] at h
        rw [hr] at h; injection h
      rw [← List.map_reverse, hr, List.map_cons, encodePairList]
      have hne_p : (pairWord (enc hd) (encodePairList (tl.map enc))).isEmpty = false := by
        cases hp : pairWord (enc hd) (encodePairList (tl.map enc)) with
        | nil =>
            have hlen := congrArg List.length hp
            rw [pairWord_length] at hlen; simp at hlen
        | cons _ _ => rfl
      simp only [hne_p, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord]
      exact congrArg enc hhd

private theorem lquInterpStep_wires_len (S : LQUSplitSpec) :
    ∀ (ss : List LDStep) (gs : List (InterpGate S.nP)) (ws : List (InterpWire S.nP)),
      (ss.foldl (lquInterpStep S) (gs, ws)).2.length = ws.length + ss.length := by
  intro ss; induction ss with
  | nil => intro _ _; simp
  | cons s rest ih =>
      intro gs ws
      have hl : (lquInterpStep S (gs, ws) s).2.length = ws.length + 1 := by
        cases s with
        | axiomClause _ => simp [lquInterpStep]
        | univRed _ _ _ => simp [lquInterpStep]
        | ldResolve piv iL iR _ =>
            dsimp only [lquInterpStep]
            by_cases h1 : piv < S.nP
            · simp [h1]
            · by_cases h2 : (S.optB == some piv) = true
              · simp [h1, h2]
              · have h2f : (S.optB == some piv) = false := Bool.eq_false_of_ne_true h2
                cases h3 : S.isR piv <;> simp [h1, h2f]
      rw [List.foldl_cons, ih, hl]; simp only [List.length_cons]; omega

private theorem lquMonoStep_wires_len (S : LQUSplitSpec) :
    ∀ (ss : List LDStep) (gs : List (MonoGate S.nP)) (ws : List (MonoWire S.nP)),
      (ss.foldl (lquMonoStep S) (gs, ws)).2.length = ws.length + ss.length := by
  intro ss; induction ss with
  | nil => intro _ _; simp
  | cons s rest ih =>
      intro gs ws
      have hl : (lquMonoStep S (gs, ws) s).2.length = ws.length + 1 := by
        cases s with
        | axiomClause _ => simp [lquMonoStep]
        | univRed _ _ _ => simp [lquMonoStep]
        | ldResolve piv iL iR _ =>
            dsimp only [lquMonoStep]
            by_cases h1 : piv < S.nP
            · simp [h1]
            · by_cases h2 : (S.optB == some piv) = true
              · simp [h1, h2]
              · have h2f : (S.optB == some piv) = false := Bool.eq_false_of_ne_true h2
                cases h3 : S.isR piv <;> simp [h1, h2f]
      rw [List.foldl_cons, ih, hl]; simp only [List.length_cons]; omega

private theorem irmInterpStep_wires_len (S : IRSplitSpec) :
    ∀ (ss : List IRMStep) (gs : List (InterpGate S.nP)) (ws : List (InterpWire S.nP)),
      (ss.foldl (irmInterpStep S) (gs, ws)).2.length = ws.length + ss.length := by
  intro ss; induction ss with
  | nil => intro _ _; simp
  | cons s rest ih =>
      intro gs ws
      have hl : (irmInterpStep S (gs, ws) s).2.length = ws.length + 1 := by
        cases s with
        | axiomClause _ _ => simp [irmInterpStep]
        | inst _ _ _ => simp [irmInterpStep]
        | merge _ _ _ _ _ _ => simp [irmInterpStep]
        | resolve v _ _ _ _ _ _ =>
            dsimp only [irmInterpStep]
            by_cases h1 : v < S.nP
            · simp [h1]
            · cases S.isR v <;> simp [h1]
      rw [List.foldl_cons, ih, hl]; simp only [List.length_cons]; omega

private theorem irmMonoStep_wires_len (S : IRSplitSpec) :
    ∀ (ss : List IRMStep) (gs : List (MonoGate S.nP)) (ws : List (MonoWire S.nP)),
      (ss.foldl (irmMonoStep S) (gs, ws)).2.length = ws.length + ss.length := by
  intro ss; induction ss with
  | nil => intro _ _; simp
  | cons s rest ih =>
      intro gs ws
      have hl : (irmMonoStep S (gs, ws) s).2.length = ws.length + 1 := by
        cases s with
        | axiomClause _ _ => simp [irmMonoStep]
        | inst _ _ _ => simp [irmMonoStep]
        | merge _ _ _ _ _ _ => simp [irmMonoStep]
        | resolve v _ _ _ _ _ _ =>
            dsimp only [irmMonoStep]
            by_cases h1 : v < S.nP
            · simp [h1]
            · cases S.isR v <;> simp [h1]
      rw [List.foldl_cons, ih, hl]; simp only [List.length_cons]; omega

private theorem safeWireW_encode_interp {n : Nat} {uW : BWord} {ws : List (InterpWire n)}
    (hws : ∀ w ∈ ws, (encodeInterpWireW w).length < 3 * uW.length + 14) (idx : Nat) :
    safeWireW uW (unary ws.length) (encodePairList (ws.map encodeInterpWireW).reverse) (unary idx) =
      encodeInterpWireW (ws.getD idx (.const false)) := by
  dsimp only [safeWireW, clampWordLenW]
  have hlen : ws.length = (ws.map encodeInterpWireW).length := by simp
  rw [hlen, getWireOrConstFalseW_eq, clampBoundW_length]
  have hget : (ws.map encodeInterpWireW).getD idx constFalseW =
      encodeInterpWireW (ws.getD idx (.const false)) := by
    by_cases hlt : idx < ws.length
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getD_eq_getElem _ _ hlt]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      rfl
  rw [hget]
  have hlt_w : (encodeInterpWireW (ws.getD idx (.const false))).length < 3 * uW.length + 14 := by
    by_cases hlt : idx < ws.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hws _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil]; omega
  simp only [hlt_w, decide_true, ↓reduceIte]

private theorem safeWireW_encode_mono {n : Nat} {uW : BWord} {ws : List (MonoWire n)}
    (hws : ∀ w ∈ ws, (encodeMonoWireW w).length < 3 * uW.length + 14) (idx : Nat) :
    safeWireW uW (unary ws.length) (encodePairList (ws.map encodeMonoWireW).reverse) (unary idx) =
      encodeMonoWireW (ws.getD idx (.const false)) := by
  dsimp only [safeWireW, clampWordLenW]
  have hlen : ws.length = (ws.map encodeMonoWireW).length := by simp
  rw [hlen, getWireOrConstFalseW_eq, clampBoundW_length]
  have hget : (ws.map encodeMonoWireW).getD idx constFalseW =
      encodeMonoWireW (ws.getD idx (.const false)) := by
    by_cases hlt : idx < ws.length
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getD_eq_getElem _ _ hlt]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      rfl
  rw [hget]
  have hlt_w : (encodeMonoWireW (ws.getD idx (.const false))).length < 3 * uW.length + 14 := by
    by_cases hlt : idx < ws.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hws _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil]; omega
  simp only [hlt_w, decide_true, ↓reduceIte]

private theorem clamp_unary_eq {k : Nat} {uW : BWord} (hk : k + 1 < 3 * uW.length + 14) :
    clampWordLenW (unary k) (clampBoundW uW) [false] = unary k := by
  simp only [clampWordLenW, unary_length, clampBoundW_length, hk, decide_true, ↓reduceIte]

private theorem extractLQUPlusInterpW_fold (S : LQUSplitSpec) (uW : BWord)
    (hspec : fstWord uW = encodeLQUSplitSpecW S) :
    ∀ (ss : List LDStep) (prev : List LDClause)
      (gs : List (InterpGate S.nP)) (ws : List (InterpWire S.nP)),
      lquPlusStepsValid S.toPCNF prev ss = true →
      gs.length + 3 * ss.length ≤ 3 * uW.length →
      (∀ w ∈ ws, (encodeInterpWireW w).length < 3 * uW.length + 14) →
      (ss.map encodeLDStepW).foldl (fun acc stW => extractCircuitStepW false false stW acc uW)
        (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeInterpGateW).reverse))
          (pairWord (unary ws.length) (encodePairList (ws.map encodeInterpWireW).reverse))) =
        let res := ss.foldl (lquInterpStep S) (gs, ws)
        pairWord (pairWord (unary res.1.length) (encodePairList (res.1.map encodeInterpGateW).reverse))
          (pairWord (unary res.2.length) (encodePairList (res.2.map encodeInterpWireW).reverse)) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _; rfl
  | cons s rest ih =>
      intro prev gs ws hval hgb hwb
      simp only [lquPlusStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hs_val, hrest_val⟩
      have hstep_match :
          (extractCircuitStepW false false (encodeLDStepW s)
            (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeInterpGateW).reverse))
              (pairWord (unary ws.length) (encodePairList (ws.map encodeInterpWireW).reverse))) uW =
            pairWord
              (pairWord (unary (lquInterpStep S (gs, ws) s).1.length)
                (encodePairList ((lquInterpStep S (gs, ws) s).1.map encodeInterpGateW).reverse))
              (pairWord (unary (lquInterpStep S (gs, ws) s).2.length)
                (encodePairList ((lquInterpStep S (gs, ws) s).2.map encodeInterpWireW).reverse))) ∧
          (lquInterpStep S (gs, ws) s).1.length ≤ gs.length + 3 ∧
          ∀ w ∈ (lquInterpStep S (gs, ws) s).2, (encodeInterpWireW w).length < 3 * uW.length + 14 := by
        have hsucc_w : true :: unary ws.length = unary (ws.length + 1) := by
          simp [unary, List.replicate_succ]
        cases s with
        | axiomClause raw =>
            dsimp only [extractCircuitStepW, encodeLDStepW, lquInterpStep]
            rw [hspec]
            simp only [encodeLQUSplitSpecW, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte, pairListMemW_matrixA_eq, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨?_, by omega, ?_⟩
            · by_cases hm : raw ∈ S.matrixA
              · simp only [hm, decide_true, ↓reduceIte]; rfl
              · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
            · intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                split <;> (simp only [encodeInterpWireW, pairWord_length, List.length_cons,
                  List.length_nil]; omega)
        | univRed u idx c =>
            have hbf1 : (([true, false] : BWord) == [false]) = false := rfl
            have hbf2 : (([true, false] : BWord) == [true, true]) = false := rfl
            dsimp only [extractCircuitStepW, encodeLDStepW, lquInterpStep]
            rw [hspec]
            simp only [fstWord_pairWord, sndWord_pairWord, hbf1, hbf2,
              Bool.false_eq_true, ↓reduceIte, safeWireW_encode_interp hwb idx, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨rfl, by omega, ?_⟩
            intro w hw
            rcases List.mem_append.mp hw with hw' | hw'
            · exact hwb w hw'
            · simp only [List.mem_singleton] at hw'; subst hw'
              by_cases hlt : idx < ws.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hwb _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil]; omega
        | ldResolve piv iL iR c =>
            have hbf1 : (([true, true] : BWord) == [false]) = false := rfl
            have hk_lt : gs.length + 1 < 3 * uW.length + 14 := by simp at hgb; omega
            have hsucc_u : ∀ k, true :: unary k = unary (k + 1) := fun k => by
              simp [unary, List.replicate_succ]
            dsimp only [extractCircuitStepW, encodeLDStepW, lquInterpStep]
            rw [hspec]
            simp only [encodeLQUSplitSpecW, fstWord_pairWord, sndWord_pairWord, hbf1,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, safeWireW_encode_interp hwb iL,
              safeWireW_encode_interp hwb iR, clamp_unary_eq hk_lt, unaryLT_unary_eq,
              encodeOptVarW_beq_eq, hsucc_w]
            by_cases hlt : piv < S.nP
            · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, hsucc_u,
                List.length_append, List.length_cons, List.length_nil, List.map_append,
                List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
                List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append]
              refine ⟨rfl, by omega, ?_⟩
              intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil,
                  unary_length]
                simp at hgb; omega
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
              by_cases hopt : (S.optB == some piv) = true
              · simp only [hopt, ↓reduceIte, List.length_append, List.length_singleton,
                  List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
                  List.singleton_append]
                refine ⟨rfl, by omega, ?_⟩
                intro w hw
                rcases List.mem_append.mp hw with hw' | hw'
                · exact hwb w hw'
                · simp only [List.mem_singleton] at hw'; subst hw'
                  by_cases hi : iL < ws.length
                  · rw [List.getD_eq_getElem _ _ hi]; exact hwb _ (List.getElem_mem hi)
                  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
                    simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil]
                    omega
              · have hopt_f : (S.optB == some piv) = false := Bool.eq_false_of_ne_true hopt
                have hpiv_in : piv ∈ prefixVars S.privPrefix := by
                  dsimp only [lquPlusStepValid] at hs_val
                  cases hL : prev[iL]? with
                  | none => rw [hL] at hs_val; cases hs_val
                  | some cL =>
                      cases hR : prev[iR]? with
                      | none => rw [hL, hR] at hs_val; cases hs_val
                      | some cR =>
                          rw [hL, hR] at hs_val
                          cases hdec : decide (piv ∈ prefixVars S.toPCNF.qprefix)
                          · rw [hdec] at hs_val; simp at hs_val
                          · exact mem_privPrefix_of_mem_toPCNF (of_decide_eq_true hdec) hlt
                simp only [hopt_f, Bool.false_eq_true, ↓reduceIte, pairListMemW_rVars_eq hpiv_in]
                cases S.isR piv <;> (
                  simp only [Bool.false_eq_true, ↓reduceIte, hsucc_u, List.length_append,
                    List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
                    List.reverse_singleton, List.singleton_append]
                  refine ⟨rfl, by omega, ?_⟩
                  intro w hw
                  rcases List.mem_append.mp hw with hw' | hw'
                  · exact hwb w hw'
                  · simp only [List.mem_singleton] at hw'; subst hw'
                    simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil,
                      unary_length]
                    simp at hgb; omega)
      rw [List.map_cons, List.foldl_cons, hstep_match.1, List.foldl_cons]
      exact ih (prev ++ [s.clause]) (lquInterpStep S (gs, ws) s).1 (lquInterpStep S (gs, ws) s).2
        hrest_val (by simp only [List.length_cons] at hgb; omega) hstep_match.2.2

/-- Exact bit-for-bit agreement of the clocked `BMPolyTimeFn` extractor `extractLQUPlusInterpW`
with `encodeInterpCircuitW (extractLQUPlusSpecInterpolant S π)`. -/
theorem extractLQUPlusInterpW_eq (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF) :
    extractLQUPlusInterpW (pairWord (encodeLQUSplitSpecW S) (encodeLQUPlusStepsW π.steps)) =
      encodeInterpCircuitW (extractLQUPlusSpecInterpolant S π) := by
  let uW := pairWord (encodeLQUSplitSpecW S) (encodeLQUPlusStepsW π.steps)
  have hlen : 3 * π.steps.length ≤ 3 * uW.length := by
    have h1 := encodePairList_length_ge (π.steps.map encodeLDStepW)
    have h2 : (encodeLQUPlusStepsW π.steps).length ≤ uW.length := by
      dsimp only [uW]; rw [pairWord_length]; omega
    simp only [List.length_map] at h1
    dsimp only [encodeLQUPlusStepsW] at h2
    omega
  dsimp only [extractLQUPlusInterpW, extractCircuitW, extractLQUPlusSpecInterpolant,
    encodeInterpCircuitW, encodeLQUPlusStepsW]
  rw [sndWord_pairWord, pairListFoldlW_encode]
  have hfold := extractLQUPlusInterpW_fold S uW (fstWord_pairWord _ _) π.steps [] [] []
    π.valid (by simpa using hlen) (fun _ h => by cases h)
  simp only [uW, encodeLQUPlusStepsW, unary, List.replicate, List.nil_append, List.map_nil,
    List.reverse_nil, encodePairList, List.length_nil] at hfold
  rw [hfold]
  simp only [fstWord_pairWord, sndWord_pairWord, pairListRevW_encode, List.reverse_reverse]
  have hwlen : (π.steps.foldl (lquInterpStep S) ([], [])).2.length = π.steps.length := by
    simpa using lquInterpStep_wires_len S π.steps [] []
  have hwne : (π.steps.foldl (lquInterpStep S) ([], [])).2 ≠ [] := fun he =>
    π.nonempty (List.eq_nil_of_length_eq_zero (by rw [← hwlen, he]; rfl))
  rw [getD_last_wire_word encodeInterpWireW (.const false) _ hwne, hwlen]

private theorem extractLQUPlusMonoW_fold (S : LQUSplitSpec) (uW : BWord)
    (hspec : fstWord uW = encodeLQUSplitSpecW S) :
    ∀ (ss : List LDStep) (prev : List LDClause)
      (gs : List (MonoGate S.nP)) (ws : List (MonoWire S.nP)),
      lquPlusStepsValid S.toPCNF prev ss = true →
      gs.length + 3 * ss.length ≤ 3 * uW.length →
      (∀ w ∈ ws, (encodeMonoWireW w).length < 3 * uW.length + 14) →
      (ss.map encodeLDStepW).foldl (fun acc stW => extractCircuitStepW true false stW acc uW)
        (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeMonoGateW).reverse))
          (pairWord (unary ws.length) (encodePairList (ws.map encodeMonoWireW).reverse))) =
        let res := ss.foldl (lquMonoStep S) (gs, ws)
        pairWord (pairWord (unary res.1.length) (encodePairList (res.1.map encodeMonoGateW).reverse))
          (pairWord (unary res.2.length) (encodePairList (res.2.map encodeMonoWireW).reverse)) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _; rfl
  | cons s rest ih =>
      intro prev gs ws hval hgb hwb
      simp only [lquPlusStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hs_val, hrest_val⟩
      have hstep_match :
          (extractCircuitStepW true false (encodeLDStepW s)
            (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeMonoGateW).reverse))
              (pairWord (unary ws.length) (encodePairList (ws.map encodeMonoWireW).reverse))) uW =
            pairWord
              (pairWord (unary (lquMonoStep S (gs, ws) s).1.length)
                (encodePairList ((lquMonoStep S (gs, ws) s).1.map encodeMonoGateW).reverse))
              (pairWord (unary (lquMonoStep S (gs, ws) s).2.length)
                (encodePairList ((lquMonoStep S (gs, ws) s).2.map encodeMonoWireW).reverse))) ∧
          (lquMonoStep S (gs, ws) s).1.length ≤ gs.length + 3 ∧
          ∀ w ∈ (lquMonoStep S (gs, ws) s).2, (encodeMonoWireW w).length < 3 * uW.length + 14 := by
        have hsucc_w : true :: unary ws.length = unary (ws.length + 1) := by
          simp [unary, List.replicate_succ]
        cases s with
        | axiomClause raw =>
            dsimp only [extractCircuitStepW, encodeLDStepW, lquMonoStep]
            rw [hspec]
            simp only [encodeLQUSplitSpecW, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte, pairListMemW_matrixA_eq, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨?_, by omega, ?_⟩
            · by_cases hm : raw ∈ S.matrixA
              · simp only [hm, decide_true, ↓reduceIte]; rfl
              · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
            · intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                split <;> (simp only [encodeMonoWireW, pairWord_length, List.length_cons,
                  List.length_nil]; omega)
        | univRed u idx c =>
            have hbf1 : (([true, false] : BWord) == [false]) = false := rfl
            have hbf2 : (([true, false] : BWord) == [true, true]) = false := rfl
            dsimp only [extractCircuitStepW, encodeLDStepW, lquMonoStep]
            rw [hspec]
            simp only [fstWord_pairWord, sndWord_pairWord, hbf1, hbf2,
              Bool.false_eq_true, ↓reduceIte, safeWireW_encode_mono hwb idx, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨rfl, by omega, ?_⟩
            intro w hw
            rcases List.mem_append.mp hw with hw' | hw'
            · exact hwb w hw'
            · simp only [List.mem_singleton] at hw'; subst hw'
              by_cases hlt : idx < ws.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hwb _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil]; omega
        | ldResolve piv iL iR c =>
            have hbf1 : (([true, true] : BWord) == [false]) = false := rfl
            have hk_lt : gs.length + 1 < 3 * uW.length + 14 := by simp at hgb; omega
            have hsucc_u : ∀ k, true :: unary k = unary (k + 1) := fun k => by
              simp [unary, List.replicate_succ]
            dsimp only [extractCircuitStepW, encodeLDStepW, lquMonoStep]
            rw [hspec]
            simp only [encodeLQUSplitSpecW, fstWord_pairWord, sndWord_pairWord, hbf1,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, safeWireW_encode_mono hwb iL,
              safeWireW_encode_mono hwb iR, clamp_unary_eq hk_lt, unaryLT_unary_eq,
              encodeOptVarW_beq_eq, hsucc_w]
            by_cases hlt : piv < S.nP
            · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, hsucc_u,
                List.length_append, List.length_cons, List.length_nil, List.map_append,
                List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
                List.reverse_nil, List.nil_append, List.singleton_append]
              refine ⟨rfl, by omega, ?_⟩
              intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil,
                  unary_length]
                simp at hgb; omega
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
              by_cases hopt : (S.optB == some piv) = true
              · simp only [hopt, ↓reduceIte, List.length_append, List.length_singleton,
                  List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
                  List.singleton_append]
                refine ⟨rfl, by omega, ?_⟩
                intro w hw
                rcases List.mem_append.mp hw with hw' | hw'
                · exact hwb w hw'
                · simp only [List.mem_singleton] at hw'; subst hw'
                  by_cases hi : iL < ws.length
                  · rw [List.getD_eq_getElem _ _ hi]; exact hwb _ (List.getElem_mem hi)
                  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
                    simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil]
                    omega
              · have hopt_f : (S.optB == some piv) = false := Bool.eq_false_of_ne_true hopt
                have hpiv_in : piv ∈ prefixVars S.privPrefix := by
                  dsimp only [lquPlusStepValid] at hs_val
                  cases hL : prev[iL]? with
                  | none => rw [hL] at hs_val; cases hs_val
                  | some cL =>
                      cases hR : prev[iR]? with
                      | none => rw [hL, hR] at hs_val; cases hs_val
                      | some cR =>
                          rw [hL, hR] at hs_val
                          cases hdec : decide (piv ∈ prefixVars S.toPCNF.qprefix)
                          · rw [hdec] at hs_val; simp at hs_val
                          · exact mem_privPrefix_of_mem_toPCNF (of_decide_eq_true hdec) hlt
                simp only [hopt_f, Bool.false_eq_true, ↓reduceIte, pairListMemW_rVars_eq hpiv_in]
                cases S.isR piv <;> (
                  simp only [Bool.false_eq_true, ↓reduceIte, hsucc_u, List.length_append,
                    List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
                    List.reverse_singleton, List.singleton_append]
                  refine ⟨rfl, by omega, ?_⟩
                  intro w hw
                  rcases List.mem_append.mp hw with hw' | hw'
                  · exact hwb w hw'
                  · simp only [List.mem_singleton] at hw'; subst hw'
                    simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil,
                      unary_length]
                    simp at hgb; omega)
      rw [List.map_cons, List.foldl_cons, hstep_match.1, List.foldl_cons]
      exact ih (prev ++ [s.clause]) (lquMonoStep S (gs, ws) s).1 (lquMonoStep S (gs, ws) s).2
        hrest_val (by simp only [List.length_cons] at hgb; omega) hstep_match.2.2

/-- Exact bit-for-bit agreement of the clocked `BMPolyTimeFn` extractor `extractLQUPlusMonoW`
with `encodeMonoCircuitW (extractLQUPlusSpecMonoInterpolant S π)`. -/
theorem extractLQUPlusMonoW_eq (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF) :
    extractLQUPlusMonoW (pairWord (encodeLQUSplitSpecW S) (encodeLQUPlusStepsW π.steps)) =
      encodeMonoCircuitW (extractLQUPlusSpecMonoInterpolant S π) := by
  let uW := pairWord (encodeLQUSplitSpecW S) (encodeLQUPlusStepsW π.steps)
  have hlen : 3 * π.steps.length ≤ 3 * uW.length := by
    have h1 := encodePairList_length_ge (π.steps.map encodeLDStepW)
    have h2 : (encodeLQUPlusStepsW π.steps).length ≤ uW.length := by
      dsimp only [uW]; rw [pairWord_length]; omega
    simp only [List.length_map] at h1
    dsimp only [encodeLQUPlusStepsW] at h2
    omega
  dsimp only [extractLQUPlusMonoW, extractCircuitW, extractLQUPlusSpecMonoInterpolant,
    encodeMonoCircuitW, encodeLQUPlusStepsW]
  rw [sndWord_pairWord, pairListFoldlW_encode]
  have hfold := extractLQUPlusMonoW_fold S uW (fstWord_pairWord _ _) π.steps [] [] []
    π.valid (by simpa using hlen) (fun _ h => by cases h)
  simp only [uW, encodeLQUPlusStepsW, unary, List.replicate, List.nil_append, List.map_nil,
    List.reverse_nil, encodePairList, List.length_nil] at hfold
  rw [hfold]
  simp only [fstWord_pairWord, sndWord_pairWord, pairListRevW_encode, List.reverse_reverse]
  have hwlen : (π.steps.foldl (lquMonoStep S) ([], [])).2.length = π.steps.length := by
    simpa using lquMonoStep_wires_len S π.steps [] []
  have hwne : (π.steps.foldl (lquMonoStep S) ([], [])).2 ≠ [] := fun he =>
    π.nonempty (List.eq_nil_of_length_eq_zero (by rw [← hwlen, he]; rfl))
  rw [getD_last_wire_word encodeMonoWireW (.const false) _ hwne, hwlen]

private theorem mem_prefixVars_of_isExistVar {P : Prefix} {v : Nat}
    (h : isExistVar P v = true) : v ∈ prefixVars P := by
  induction P with
  | nil => simp [isExistVar, quantOf] at h
  | cons e rest ih =>
      rcases e with ⟨qe, ve⟩
      by_cases hve : v = ve
      · subst hve; exact List.mem_cons_self
      · simp only [isExistVar, quantOf, hve, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem extractIRMInterpW_fold (S : IRSplitSpec) (uW : BWord)
    (hspec : fstWord uW = encodeIRSplitSpecW S) :
    ∀ (ss : List IRMStep) (prev : List IRMClause)
      (gs : List (InterpGate S.nP)) (ws : List (InterpWire S.nP)),
      irmStepsValid S.toPCNF prev ss = true →
      gs.length + 3 * ss.length ≤ 3 * uW.length →
      (∀ w ∈ ws, (encodeInterpWireW w).length < 3 * uW.length + 14) →
      (ss.map encodeIRMStepW).foldl (fun acc stW => extractCircuitStepW false true stW acc uW)
        (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeInterpGateW).reverse))
          (pairWord (unary ws.length) (encodePairList (ws.map encodeInterpWireW).reverse))) =
        let res := ss.foldl (irmInterpStep S) (gs, ws)
        pairWord (pairWord (unary res.1.length) (encodePairList (res.1.map encodeInterpGateW).reverse))
          (pairWord (unary res.2.length) (encodePairList (res.2.map encodeInterpWireW).reverse)) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _; rfl
  | cons s rest ih =>
      intro prev gs ws hval hgb hwb
      simp only [irmStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hs_val, hrest_val⟩
      have hstep_match :
          (extractCircuitStepW false true (encodeIRMStepW s)
            (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeInterpGateW).reverse))
              (pairWord (unary ws.length) (encodePairList (ws.map encodeInterpWireW).reverse))) uW =
            pairWord
              (pairWord (unary (irmInterpStep S (gs, ws) s).1.length)
                (encodePairList ((irmInterpStep S (gs, ws) s).1.map encodeInterpGateW).reverse))
              (pairWord (unary (irmInterpStep S (gs, ws) s).2.length)
                (encodePairList ((irmInterpStep S (gs, ws) s).2.map encodeInterpWireW).reverse))) ∧
          (irmInterpStep S (gs, ws) s).1.length ≤ gs.length + 3 ∧
          ∀ w ∈ (irmInterpStep S (gs, ws) s).2, (encodeInterpWireW w).length < 3 * uW.length + 14 := by
        have hsucc_w : true :: unary ws.length = unary (ws.length + 1) := by
          simp [unary, List.replicate_succ]
        cases s with
        | axiomClause raw c =>
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmInterpStep]
            rw [hspec]
            simp only [encodeIRSplitSpecW, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
              ↓reduceIte, pairListMemW_matrixA_eq, List.length_append, List.length_singleton,
              List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append, hsucc_w]
            refine ⟨?_, by omega, ?_⟩
            · by_cases hm : raw ∈ S.matrixA
              · simp only [hm, decide_true, ↓reduceIte]; rfl
              · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
            · intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                split <;> (simp only [encodeInterpWireW, pairWord_length, List.length_cons,
                  List.length_nil]; omega)
        | inst idx ξ c =>
            have hbf1 : (([true, false] : BWord) == [false]) = false := rfl
            have hbf2 : (([true, false] : BWord) == [true, true]) = false := rfl
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmInterpStep]
            rw [hspec]
            simp only [fstWord_pairWord, sndWord_pairWord, hbf1, hbf2,
              Bool.false_eq_true, ↓reduceIte, safeWireW_encode_interp hwb idx, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨rfl, by omega, ?_⟩
            intro w hw
            rcases List.mem_append.mp hw with hw' | hw'
            · exact hwb w hw'
            · simp only [List.mem_singleton] at hw'; subst hw'
              by_cases hlt : idx < ws.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hwb _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil]; omega
        | merge idx v b τ₁ τ₂ c =>
            have hbf1 : (([true, false, false] : BWord) == [false]) = false := rfl
            have hbf2 : (([true, false, false] : BWord) == [true, true]) = false := rfl
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmInterpStep]
            rw [hspec]
            simp only [fstWord_pairWord, sndWord_pairWord, hbf1, hbf2,
              Bool.false_eq_true, ↓reduceIte, safeWireW_encode_interp hwb idx, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨rfl, by omega, ?_⟩
            intro w hw
            rcases List.mem_append.mp hw with hw' | hw'
            · exact hwb w hw'
            · simp only [List.mem_singleton] at hw'; subst hw'
              by_cases hlt : idx < ws.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hwb _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil]; omega
        | resolve v τ ξ σ iL iR c =>
            have hbf1 : (([true, true] : BWord) == [false]) = false := rfl
            have hopt_f : (([false] : BWord) == pairWord [true] (unary v)) = false := by
              have := encodeOptVarW_beq_eq none v; simpa [encodeOptVarW] using this
            have hk_lt : gs.length + 1 < 3 * uW.length + 14 := by simp at hgb; omega
            have hsucc_u : ∀ k, true :: unary k = unary (k + 1) := fun k => by
              simp [unary, List.replicate_succ]
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmInterpStep]
            rw [hspec]
            simp only [encodeIRSplitSpecW, fstWord_pairWord, sndWord_pairWord, hbf1,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, safeWireW_encode_interp hwb iL,
              safeWireW_encode_interp hwb iR, clamp_unary_eq hk_lt, unaryLT_unary_eq,
              hopt_f, hsucc_w]
            by_cases hlt : v < S.nP
            · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, hsucc_u,
                List.length_append, List.length_cons, List.length_nil, List.map_append,
                List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
                List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append]
              refine ⟨rfl, by omega, ?_⟩
              intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil,
                  unary_length]
                simp at hgb; omega
            · have hv_in : v ∈ prefixVars S.privPrefix := by
                dsimp only [IRMStep.isValid] at hs_val
                have h1 : isExistVar S.toPCNF.qprefix v = true := by
                  cases hv : isExistVar S.toPCNF.qprefix v
                  · rw [hv] at hs_val; cases hs_val
                  · rfl
                exact mem_privPrefix_of_mem_toPCNF (mem_prefixVars_of_isExistVar h1) hlt
              simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
                pairListMemW_rVars_eq hv_in]
              cases S.isR v <;> (
                simp only [Bool.false_eq_true, ↓reduceIte, hsucc_u, List.length_append,
                  List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
                  List.reverse_singleton, List.singleton_append]
                refine ⟨rfl, by omega, ?_⟩
                intro w hw
                rcases List.mem_append.mp hw with hw' | hw'
                · exact hwb w hw'
                · simp only [List.mem_singleton] at hw'; subst hw'
                  simp only [encodeInterpWireW, pairWord_length, List.length_cons, List.length_nil,
                    unary_length]
                  simp at hgb; omega)
      rw [List.map_cons, List.foldl_cons, hstep_match.1, List.foldl_cons]
      exact ih (prev ++ [s.clause]) (irmInterpStep S (gs, ws) s).1 (irmInterpStep S (gs, ws) s).2
        hrest_val (by simp only [List.length_cons] at hgb; omega) hstep_match.2.2

/-- Exact bit-for-bit agreement of the clocked `BMPolyTimeFn` extractor `extractIRMInterpW`
with `encodeInterpCircuitW (extractIRMSpecInterpolant S π)`. -/
theorem extractIRMInterpW_eq (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF) :
    extractIRMInterpW (pairWord (encodeIRSplitSpecW S) (encodeIRMCalcStepsW π.steps)) =
      encodeInterpCircuitW (extractIRMSpecInterpolant S π) := by
  let uW := pairWord (encodeIRSplitSpecW S) (encodeIRMCalcStepsW π.steps)
  have hlen : 3 * π.steps.length ≤ 3 * uW.length := by
    have h1 := encodePairList_length_ge (π.steps.map encodeIRMStepW)
    have h2 : (encodeIRMCalcStepsW π.steps).length ≤ uW.length := by
      dsimp only [uW]; rw [pairWord_length]; omega
    simp only [List.length_map] at h1
    dsimp only [encodeIRMCalcStepsW] at h2
    omega
  dsimp only [extractIRMInterpW, extractCircuitW, extractIRMSpecInterpolant,
    encodeInterpCircuitW, encodeIRMCalcStepsW]
  rw [sndWord_pairWord, pairListFoldlW_encode]
  have hfold := extractIRMInterpW_fold S uW (fstWord_pairWord _ _) π.steps [] [] []
    π.valid (by simpa using hlen) (fun _ h => by cases h)
  simp only [uW, encodeIRMCalcStepsW, unary, List.replicate, List.nil_append, List.map_nil,
    List.reverse_nil, encodePairList, List.length_nil] at hfold
  rw [hfold]
  simp only [fstWord_pairWord, sndWord_pairWord, pairListRevW_encode, List.reverse_reverse]
  have hwlen : (π.steps.foldl (irmInterpStep S) ([], [])).2.length = π.steps.length := by
    simpa using irmInterpStep_wires_len S π.steps [] []
  have hwne : (π.steps.foldl (irmInterpStep S) ([], [])).2 ≠ [] := fun he =>
    π.nonempty (List.eq_nil_of_length_eq_zero (by rw [← hwlen, he]; rfl))
  rw [getD_last_wire_word encodeInterpWireW (.const false) _ hwne, hwlen]

private theorem extractIRMMonoW_fold (S : IRSplitSpec) (uW : BWord)
    (hspec : fstWord uW = encodeIRSplitSpecW S) :
    ∀ (ss : List IRMStep) (prev : List IRMClause)
      (gs : List (MonoGate S.nP)) (ws : List (MonoWire S.nP)),
      irmStepsValid S.toPCNF prev ss = true →
      gs.length + 3 * ss.length ≤ 3 * uW.length →
      (∀ w ∈ ws, (encodeMonoWireW w).length < 3 * uW.length + 14) →
      (ss.map encodeIRMStepW).foldl (fun acc stW => extractCircuitStepW true true stW acc uW)
        (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeMonoGateW).reverse))
          (pairWord (unary ws.length) (encodePairList (ws.map encodeMonoWireW).reverse))) =
        let res := ss.foldl (irmMonoStep S) (gs, ws)
        pairWord (pairWord (unary res.1.length) (encodePairList (res.1.map encodeMonoGateW).reverse))
          (pairWord (unary res.2.length) (encodePairList (res.2.map encodeMonoWireW).reverse)) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _ _; rfl
  | cons s rest ih =>
      intro prev gs ws hval hgb hwb
      simp only [irmStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hs_val, hrest_val⟩
      have hstep_match :
          (extractCircuitStepW true true (encodeIRMStepW s)
            (pairWord (pairWord (unary gs.length) (encodePairList (gs.map encodeMonoGateW).reverse))
              (pairWord (unary ws.length) (encodePairList (ws.map encodeMonoWireW).reverse))) uW =
            pairWord
              (pairWord (unary (irmMonoStep S (gs, ws) s).1.length)
                (encodePairList ((irmMonoStep S (gs, ws) s).1.map encodeMonoGateW).reverse))
              (pairWord (unary (irmMonoStep S (gs, ws) s).2.length)
                (encodePairList ((irmMonoStep S (gs, ws) s).2.map encodeMonoWireW).reverse))) ∧
          (irmMonoStep S (gs, ws) s).1.length ≤ gs.length + 3 ∧
          ∀ w ∈ (irmMonoStep S (gs, ws) s).2, (encodeMonoWireW w).length < 3 * uW.length + 14 := by
        have hsucc_w : true :: unary ws.length = unary (ws.length + 1) := by
          simp [unary, List.replicate_succ]
        cases s with
        | axiomClause raw c =>
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmMonoStep]
            rw [hspec]
            simp only [encodeIRSplitSpecW, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
              ↓reduceIte, pairListMemW_matrixA_eq, List.length_append, List.length_singleton,
              List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append, hsucc_w]
            refine ⟨?_, by omega, ?_⟩
            · by_cases hm : raw ∈ S.matrixA
              · simp only [hm, decide_true, ↓reduceIte]; rfl
              · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
            · intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                split <;> (simp only [encodeMonoWireW, pairWord_length, List.length_cons,
                  List.length_nil]; omega)
        | inst idx ξ c =>
            have hbf1 : (([true, false] : BWord) == [false]) = false := rfl
            have hbf2 : (([true, false] : BWord) == [true, true]) = false := rfl
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmMonoStep]
            rw [hspec]
            simp only [fstWord_pairWord, sndWord_pairWord, hbf1, hbf2,
              Bool.false_eq_true, ↓reduceIte, safeWireW_encode_mono hwb idx, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨rfl, by omega, ?_⟩
            intro w hw
            rcases List.mem_append.mp hw with hw' | hw'
            · exact hwb w hw'
            · simp only [List.mem_singleton] at hw'; subst hw'
              by_cases hlt : idx < ws.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hwb _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil]; omega
        | merge idx v b τ₁ τ₂ c =>
            have hbf1 : (([true, false, false] : BWord) == [false]) = false := rfl
            have hbf2 : (([true, false, false] : BWord) == [true, true]) = false := rfl
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmMonoStep]
            rw [hspec]
            simp only [fstWord_pairWord, sndWord_pairWord, hbf1, hbf2,
              Bool.false_eq_true, ↓reduceIte, safeWireW_encode_mono hwb idx, List.length_append,
              List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append, hsucc_w]
            refine ⟨rfl, by omega, ?_⟩
            intro w hw
            rcases List.mem_append.mp hw with hw' | hw'
            · exact hwb w hw'
            · simp only [List.mem_singleton] at hw'; subst hw'
              by_cases hlt : idx < ws.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hwb _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil]; omega
        | resolve v τ ξ σ iL iR c =>
            have hbf1 : (([true, true] : BWord) == [false]) = false := rfl
            have hopt_f : (([false] : BWord) == pairWord [true] (unary v)) = false := by
              have := encodeOptVarW_beq_eq none v; simpa [encodeOptVarW] using this
            have hk_lt : gs.length + 1 < 3 * uW.length + 14 := by simp at hgb; omega
            have hsucc_u : ∀ k, true :: unary k = unary (k + 1) := fun k => by
              simp [unary, List.replicate_succ]
            dsimp only [extractCircuitStepW, encodeIRMStepW, irmMonoStep]
            rw [hspec]
            simp only [encodeIRSplitSpecW, fstWord_pairWord, sndWord_pairWord, hbf1,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, safeWireW_encode_mono hwb iL,
              safeWireW_encode_mono hwb iR, clamp_unary_eq hk_lt, unaryLT_unary_eq,
              hopt_f, hsucc_w]
            by_cases hlt : v < S.nP
            · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, hsucc_u,
                List.length_append, List.length_cons, List.length_nil, List.map_append,
                List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
                List.reverse_nil, List.nil_append, List.singleton_append]
              refine ⟨rfl, by omega, ?_⟩
              intro w hw
              rcases List.mem_append.mp hw with hw' | hw'
              · exact hwb w hw'
              · simp only [List.mem_singleton] at hw'; subst hw'
                simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil,
                  unary_length]
                simp at hgb; omega
            · have hv_in : v ∈ prefixVars S.privPrefix := by
                dsimp only [IRMStep.isValid] at hs_val
                have h1 : isExistVar S.toPCNF.qprefix v = true := by
                  cases hv : isExistVar S.toPCNF.qprefix v
                  · rw [hv] at hs_val; cases hs_val
                  · rfl
                exact mem_privPrefix_of_mem_toPCNF (mem_prefixVars_of_isExistVar h1) hlt
              simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
                pairListMemW_rVars_eq hv_in]
              cases S.isR v <;> (
                simp only [Bool.false_eq_true, ↓reduceIte, hsucc_u, List.length_append,
                  List.length_singleton, List.map_append, List.map_singleton, List.reverse_append,
                  List.reverse_singleton, List.singleton_append]
                refine ⟨rfl, by omega, ?_⟩
                intro w hw
                rcases List.mem_append.mp hw with hw' | hw'
                · exact hwb w hw'
                · simp only [List.mem_singleton] at hw'; subst hw'
                  simp only [encodeMonoWireW, pairWord_length, List.length_cons, List.length_nil,
                    unary_length]
                  simp at hgb; omega)
      rw [List.map_cons, List.foldl_cons, hstep_match.1, List.foldl_cons]
      exact ih (prev ++ [s.clause]) (irmMonoStep S (gs, ws) s).1 (irmMonoStep S (gs, ws) s).2
        hrest_val (by simp only [List.length_cons] at hgb; omega) hstep_match.2.2

/-- Exact bit-for-bit agreement of the clocked `BMPolyTimeFn` extractor `extractIRMMonoW`
with `encodeMonoCircuitW (extractIRMSpecMonoInterpolant S π)`. -/
theorem extractIRMMonoW_eq (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF) :
    extractIRMMonoW (pairWord (encodeIRSplitSpecW S) (encodeIRMCalcStepsW π.steps)) =
      encodeMonoCircuitW (extractIRMSpecMonoInterpolant S π) := by
  let uW := pairWord (encodeIRSplitSpecW S) (encodeIRMCalcStepsW π.steps)
  have hlen : 3 * π.steps.length ≤ 3 * uW.length := by
    have h1 := encodePairList_length_ge (π.steps.map encodeIRMStepW)
    have h2 : (encodeIRMCalcStepsW π.steps).length ≤ uW.length := by
      dsimp only [uW]; rw [pairWord_length]; omega
    simp only [List.length_map] at h1
    dsimp only [encodeIRMCalcStepsW] at h2
    omega
  dsimp only [extractIRMMonoW, extractCircuitW, extractIRMSpecMonoInterpolant,
    encodeMonoCircuitW, encodeIRMCalcStepsW]
  rw [sndWord_pairWord, pairListFoldlW_encode]
  have hfold := extractIRMMonoW_fold S uW (fstWord_pairWord _ _) π.steps [] [] []
    π.valid (by simpa using hlen) (fun _ h => by cases h)
  simp only [uW, encodeIRMCalcStepsW, unary, List.replicate, List.nil_append, List.map_nil,
    List.reverse_nil, encodePairList, List.length_nil] at hfold
  rw [hfold]
  simp only [fstWord_pairWord, sndWord_pairWord, pairListRevW_encode, List.reverse_reverse]
  have hwlen : (π.steps.foldl (irmMonoStep S) ([], [])).2.length = π.steps.length := by
    simpa using irmMonoStep_wires_len S π.steps [] []
  have hwne : (π.steps.foldl (irmMonoStep S) ([], [])).2 ≠ [] := fun he =>
    π.nonempty (List.eq_nil_of_length_eq_zero (by rw [← hwlen, he]; rfl))
  rw [getD_last_wire_word encodeMonoWireW (.const false) _ hwne, hwlen]

/-- **Clocked `Type 0` BCMS17 Verifier & `BMPolyTimeFn` Extractor Synthesis:**
Bundles the clocked `BinaryMachine` proof verifier `lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord`
(sound, complete, unconditionally non-polynomially-bounded) together with all four clocked
`BMPolyTimeFn` interpolant circuit extractors (`LQU+-Res` and `IR(M)-calc`, general and monotone,
covering both `SplitPCNF` and selector `F^b`) and their exact bit-for-bit agreement theorems. -/
theorem bcms17_clocked_verifier_and_bm_extractors_synthesis :
    (∀ (Φ : PCNF) (pf : BWord), lquPlusQBFVerifier.accepts (encodePCNFW Φ) pf = true →
      ∃ π : LQUPlusProof Φ, π.size ≤ pf.length) ∧
    (∀ (Φ : PCNF) (π : LQUPlusProof Φ),
      lquPlusQBFVerifier.accepts (encodePCNFW Φ) (encodeLQUPlusStepsW π.steps) = true) ∧
    (¬ PolyBoundedFor lquPlusQBFVerifier) ∧
    BMPolyTimeFn extractLQUPlusInterpW ∧
    BMPolyTimeFn extractLQUPlusMonoW ∧
    BMPolyTimeFn extractIRMInterpW ∧
    BMPolyTimeFn extractIRMMonoW ∧
    (∀ (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF),
      extractLQUPlusInterpW (pairWord (encodeLQUSplitSpecW S) (encodeLQUPlusStepsW π.steps)) =
        encodeInterpCircuitW (extractLQUPlusSpecInterpolant S π)) ∧
    (∀ (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF),
      extractLQUPlusMonoW (pairWord (encodeLQUSplitSpecW S) (encodeLQUPlusStepsW π.steps)) =
        encodeMonoCircuitW (extractLQUPlusSpecMonoInterpolant S π)) ∧
    (∀ (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF),
      extractIRMInterpW (pairWord (encodeIRSplitSpecW S) (encodeIRMCalcStepsW π.steps)) =
        encodeInterpCircuitW (extractIRMSpecInterpolant S π)) ∧
    (∀ (S : IRSplitSpec) (π : IRMCalcProof S.toPCNF),
      extractIRMMonoW (pairWord (encodeIRSplitSpecW S) (encodeIRMCalcStepsW π.steps)) =
        encodeMonoCircuitW (extractIRMSpecMonoInterpolant S π)) :=
  ⟨lquPlusQBFVerifier_accepts_sound,
   lquPlusQBFVerifier_complete_lquPlus,
   lquPlusQBFVerifier_not_polyBounded,
   extractLQUPlusInterpW_bmPolyTime,
   extractLQUPlusMonoW_bmPolyTime,
   extractIRMInterpW_bmPolyTime,
   extractIRMMonoW_bmPolyTime,
   extractLQUPlusInterpW_eq,
   extractLQUPlusMonoW_eq,
   extractIRMInterpW_eq,
   extractIRMMonoW_eq⟩

end PNP.BCMS17ClockedExtractors
