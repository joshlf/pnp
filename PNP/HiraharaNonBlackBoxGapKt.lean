/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.HiraharaRSHadamardCodec
import PNP.HiraharaUnivInterpCore

/-!
# Hirahara (2018) Non-Black-Box `GapBMKt` Worst-Case-to-Average-Case Reduction

This module builds on `PNP.UniversalMachineNKt`, `PNP.HardnessVsRandomnessNW`,
`PNP.YaoXORAndImpagliazzoHardcore`, `PNP.HiraharaRSHadamardCodec`, and
`PNP.ImpagliazzoLevinFiveWorlds` to mechanize the white-box `GapBMKt` worst-case-to-average-case
reduction of Hirahara (*FOCS* 2018, "Non-Black-Box Worst-Case to Average-Case Reductions within
NP"; cf. *FOCS* 2020; *STOC* 2021) over physical clocked `BinaryMachine` Levin complexity `bmKt`.

Note on prior art: `cslib-frontier` (`Computability/Kolmogorov/AverageCase.lean`,
`Computability/MCSP/ZeroErrorAverageCase.lean`) formalizes basic Kolmogorov average-case coding
and zero-error `MCSP` bounds; here we connect universal clocked `BinaryMachine` Levin complexity
(`HasBMKtBound`, `bm_univ_invariance`), Nisan–Wigderson circuit reconstruction, Yao's XOR lemma,
and Reed–Solomon + Walsh–Hadamard unique decoding (`reconstructWordFromCircuitW_spec_agree`).

## Main Results

1. **Gap `bmKt` Promise, Errorless `AvgP`, & Binary-to-Unary Prefix Expander (Section 1):**
   - Formalizes errorless average-case polynomial-time `GapBMKt` solvers
     (`IsAvgPGapBMKtSolver`, subsuming `InAvgP` on exact `BMKt` problems via
     `inAvgP_bmKt_implies_gapBMKtSolver`), and worst-case `prBPP` promise decidability
     (`WorstCaseApproxGapBMKtInBPP`).
   - Builds `expandPrefixS` (`SProg 6`) expanding `encodeNatPF t ++ rest` into
     `HeytingRefutationLattice.pairWord (List.replicate t true) rest` and proves
     `chainProgram_evalTransducer` and `expandPrefixBlock_chain_evalTransducer`.
2. **Universal `univRun` Composition (`hasBMKtBound_comp_bmPoly`, Section 2):**
   - Implements a `CorePolyTimeFn` universal stack interpreter for `UnivProg` (both `raw` and
     `pairSeq` nodes) taking unary step fuel `1^t`, chains `expandPrefixS` in front of it, and
     applies `bm_univ_invariance` to prove `HasBMKtBound (F (pairWord x z)) (O(s) + |z| + O(log ...))`
     for every `BMPolyTimeFn F` whenever `HasBMKtBound x s`.
3. **Constructive `NW_{S, XOR(Enc₀(x))}` Generator & `bmKt` Compression (Section 3):**
   - Evaluates `nwGen (polyNWDesign q L 2) (xorFold (enc0WordTT x)) z` uniformly via
     `CorePolyTimeFn` and proves `hasBMKtBound_nwGen_of_hasBMKtBound`:
     every `HasBMKtBound x s` string induces generator outputs of `bmKt` at most `m_out / 4`.
4. **White-Box Reconstruction & Pessiland Exclusion (Section 4):**
   - Compiles `D₁` (`solve = some true`) and `D₂` (`solve = none`) from `solve`'s finite
     `BinaryMachine.Program` via `tableauToB2`, proves `uniform_acceptCount_gapBMKt_le` (`≤ 2^m / 8`),
     and applies `nw_distinguisher_yields_small_circuit` + `yao_xor_lemma` +
     `reconstructWordFromCircuitW_spec_agree` to prove `avgP_gapBMKt_implies_worstCase_approxGapBMKt`
     and `pessiland_excluded_under_gapBMKt_owf_bridge`.
-/

namespace PNP.HiraharaNonBlackBoxGapKt

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.BinaryBlock (Block Installed entry entry_of_pos exits1 exits2 constRow execComp)
open PNP.BinarySubroutineComposition (linked shiftConfig executes_linked lookup_linked
  lookup_label_lt)
open PNP.ClockedSearch (Executes)
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord fstWord_length_le
  sndWord_length_le encodeWordList encodeWordList_length_le nat_pow_pos)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn BMTransducerWitness CorePolyWitness
  BMDeciderWitness BMDecidableInP
  corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp
  bmPolyTimeFn_pair bmPolyTimeFn_append bmPolyTimeFn_eq bmPolyTimeFn_ite bmPolyTimeFn_iteBool
  bmPolyTimeFn_fst bmPolyTimeFn_snd bmPolyTimeFn_tailW bmPolyTimeFn_consBit bmPolyTimeFn_headBit
  bmPolyTimeFn_isNil bmPolyTimeFn_polyBudget core_id core_const core_consBit core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool core_loopBits_bounded
  evalTransducer evalTransducer_spec haltWordOutput isHaltConfig haltWordOutput_of_toConfig_eq
  readTapePrefix tapeWord SProg SState SRuns SRun totalLen totalLen_supd supd initSState
  compileSProg compileSProg_exec stoList warena wslot blanks rView
  encSym encSymList encSymList_length encCfg leftTapeW rightTapeW writeTapeW readPrefixStep
  foldl_readPrefixStep_enc core_extractTapeWord core_leftTapeW core_rightTapeW core_writeTapeW
  core_initCfgW encBMCell encBMRow encBMProg lookupBMRowW lookupBMCellW univTickW tick_fst_indep
  leftTapeW_enc rightTapeW_enc writeTapeW_enc popSymW)
open PNP.UniversalMachineNKt (HasBMKtBound HasCondBMKtBound UnivProg encodeUnivProg parseUnivProgAux
  decodeUnivProg decodeUnivProg_encodeUnivProg univRun univRun_mono univRun_output_length_le
  runBMOutput bmBoundedRun_eq_boundedRun bmLookup_eq_lookup haltTapeOutput readTapeWord
  readTapeRight encodeBM parseBM parseNatPF parseNatPF_append parseNatPF_sound
  bm_generator_logarithmic_kt_bound bm_univ_invariance firstBMKtIncompressibleWord
  exists_bmKt_incompressible_word bitWidth encodeNatBits decodeNatBits decodeNatBits_encodeNatBits
  encodeNatBits_length lt_two_pow_bitWidth two_pow_log2_le bitWidth_mono allWordsUpTo
  bmKtCoveredWords mem_bmKtCoveredWords_of_bound)
open PNP.NearMaxCircuitAndLinearBounds (B2Op B2Out B2Gate B2Circuit)
open PNP.HardnessVsRandomnessNW (nwGen polyNWDesign polyNWDesign_isNWDesign IsNWDesign
  DistinguishesWithInvAdv FoolsB2Circuits IsAvgCaseHardB2 agreeCount acceptCount genAcceptCount
  distinguishGap nw_distinguisher_yields_small_circuit allFinVecs allFinVecs_length
  evalB2Fin finVecToWord wordToFinVec finVecToWord_length lookup_finVecToWord
  finVecToWord_wordToFinVec)
open PNP.ImpagliazzoHardcoreCore (vecCons allTuples concatVecs countTuples countVecs allVecs
  allVecs_length evalB2Vec majorityCircuitSizeBound IsMildlyHardB2 impagliazzoRounds
  impagliazzoRounds_spec)
open PNP.YaoXORAndImpagliazzoHardcore (xorFold yao_xor_lemma)
open PNP.HiraharaBerlekampWelchCore (tableauToB2 tableauToB2_spec encB2CircuitW encB2CircuitW_length_le
  evalB2CircuitW core_evalB2CircuitW evalB2CircuitW_spec wlGetW wlGetW_spec core_wlGetW
  wlBuildRange core_wlBuildRange wlRevW wlRevW_spec core_wlRevW core_headBitBool)
open PNP.HiraharaRSHadamardCodec (rsPrime rsPrimeW rsPrime_spec rsPrime_ge_nine rsPrimeW_eq_replicate
  core_rsPrimeW twoPowAndBitWidthW twoPowAndBitWidthW_eq core_twoPowAndBitWidthW
  unaryToBinW unaryToBinW_eq unaryToBinW_eq_lengths core_unaryToBinW binToUnaryClampedW
  binToUnaryClampedW_eq core_binToUnaryClampedW enc0InputLen enc0WordTT enc0WordTTParam
  reconstructWordFromCircuitW bmPolyTimeFn_reconstructWordFromCircuitW
  reconstructWordFromCircuitW_spec_agree)
open PNP.ImpagliazzoFiveWorldsCore (DistProblem InDistNP InAvgP InHeurP InHeurBPP ExistsOWF
  decodeOptBool uniformSampler uniformSampler_sample core_boundedIndexFold unaryLe unaryLe_eq
  core_unaryLe takeUnary dropUnary takeUnary_eq dropUnary_eq core_takeUnary core_dropUnary)
open PNP.ImpagliazzoLevinFiveWorlds (Algorithmica Heuristica Pessiland Minicrypt Cryptomania
  pessiland_characterization owf_excludes_algorithmica_and_heuristica five_worlds_partition_universe)
open PNP.SecondOrderBoundedArith (bmPolyTimeFn_singleton_iff_inBM_P)

open PNP.HiraharaUnivInterpCore (evalTransducer_eq_runBMOutput chainProgram_evalTransducer
  expandPrefixBlock expandPrefixBlock_chain_evalTransducer hasBMKtBound_comp_bmPoly)

/-- Canonical binary word type (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: `GapBMKt` Promise, Uniform Errorless `AvgP`, & Prefix Expander -/

/-- Uniform `GapBMKt` promise decidability under `InAvgP`-style errorless bounded abstention on
`wordsOfLen m` (`uniformSampler`):
- Zero false negatives on YES instances (`HasBMKtBound y (sYes |y|) → solve ≠ some false`),
- Zero false positives on NO instances (`¬ HasBMKtBound y (sNo |y|) → solve ≠ some true`),
- Abstention rate at most `1 / accM` on uniform `y ∈ wordsOfLen m` for every `1 ≤ accM`. -/
def IsAvgPGapBMKtSolver (sYes sNo : Nat → Nat) (solve : Word → Word) : Prop :=
  BMPolyTimeFn solve ∧
  (∀ accM y b, 1 ≤ accM →
    decodeOptBool (solve (HeytingRefutationLattice.pairWord (List.replicate accM true) y)) = some b →
      (b = true → HasBMKtBound y (sNo y.length)) ∧
      (b = false → ¬ HasBMKtBound y (sYes y.length))) ∧
  (∀ m accM : Nat, 1 ≤ accM →
    accM * ((wordsOfLen m).filter fun y =>
      decide (decodeOptBool
        (solve (HeytingRefutationLattice.pairWord (List.replicate accM true) y)) = none)).length ≤
      2 ^ m)

/-- Every uniform `InAvgP` solver for exact `BMKt` threshold `θ : Nat → Nat` (`HasBMKtBound y (θ |y|)`)
yields an `IsAvgPGapBMKtSolver θ θ` witness directly. -/
theorem inAvgP_bmKt_implies_gapBMKtSolver (θ : Nat → Nat) (L : Word → Bool)
    (hL : ∀ y : Word, L y = true ↔ HasBMKtBound y (θ y.length))
    (hAvg : InAvgP ⟨L, uniformSampler⟩) :
    ∃ solve : Word → Word, IsAvgPGapBMKtSolver θ θ solve := by
  rcases hAvg with ⟨solve, hpoly, herr, hrate⟩
  refine ⟨solve, hpoly, fun accM y b hm hsol => ?_, fun m accM hm => ?_⟩
  · have heq := herr accM y b hm hsol
    dsimp only at heq
    constructor
    · intro hb; subst hb; exact (hL y).mp heq.symm
    · intro hb hkt; subst hb
      have htrue : L y = true := (hL y).mpr hkt
      rw [htrue] at heq; cases heq
  · have hflt : ((wordsOfLen m).filter fun y =>
        decide (decodeOptBool (solve (pairWord (List.replicate accM true) y)) = none)) =
        (wordsOfLen m).filter (fun r =>
          (decodeOptBool (solve (pairWord (List.replicate accM true) r))).isNone) := by
      refine List.filter_congr fun r _ => ?_
      cases decodeOptBool (solve (pairWord (List.replicate accM true) r)) <;> rfl
    rw [hflt]
    have hhr := hrate m accM hm
    simp only [uniformSampler_sample] at hhr
    exact hhr

/-- Worst-case promise-`BPP` (`prBPP`) decidability for approximate `GapBMKt` (`(sYes, sNo)`):
a single polynomial-time clocked `BinaryMachine.Program` `prog` taking `(1^s, x, r)` with seed
length `rLen = cSeed * (n + 1) ^ kSeed` such that YES instances (`HasBMKtBound x s`) accept on
`≥ 7/8` of random seeds `r` and NO instances (`¬ HasBMKtBound x (sNo n s)`) accept on `≤ 1/8` of
random seeds `r`. -/
def WorstCaseApproxGapBMKtInBPP (sNo : Nat → Nat → Nat) : Prop :=
  ∃ (prog : BinaryMachine.Program) (cSeed kSeed ct kt : Nat),
    ∀ (n s : Nat) (x : Word), x.length = n → s ≤ n →
      let rLen := cSeed * (n + 1) ^ kSeed
      (HasBMKtBound x s →
        7 * 2 ^ rLen ≤ 8 * ((wordsOfLen rLen).filter fun r =>
          decide (BinaryMachine.evaluate prog
            (HeytingRefutationLattice.pairWord (List.replicate s true)
              (HeytingRefutationLattice.pairWord x r))
            (ct * (n + rLen + 2) ^ kt) = some true)).length) ∧
      (¬ HasBMKtBound x (sNo n s) →
        8 * ((wordsOfLen rLen).filter fun r =>
          decide (BinaryMachine.evaluate prog
            (HeytingRefutationLattice.pairWord (List.replicate s true)
              (HeytingRefutationLattice.pairWord x r))
            (ct * (n + rLen + 2) ^ kt) = some true)).length ≤ 2 ^ rLen)

/-! ## Section 3: Constructive `NW_{S, XOR(Enc₀(x))}` Generator & `bmKt` Compression -/

/-- Inverse of `concatVecs` splitting `Fin (k * ℓ) → Bool` into `k` consecutive `ℓ`-bit blocks. -/
def splitVecs {k ℓ : Nat} (v : Fin (k * ℓ) → Bool) : Fin k → Fin ℓ → Bool :=
  fun r j => v ⟨r.val * ℓ + j.val, by
    have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hr : r.val + 1 ≤ k := r.isLt
    calc r.val * ℓ + j.val < r.val * ℓ + ℓ := Nat.add_lt_add_left j.isLt _
      _ = (r.val + 1) * ℓ := (Nat.succ_mul _ _).symm
      _ ≤ k * ℓ := Nat.mul_le_mul_right _ hr⟩

/-- `splitVecs (concatVecs xs) = xs` for all `xs : Fin k → Fin ℓ → Bool`. -/
theorem splitVecs_concatVecs {k ℓ : Nat} (xs : Fin k → Fin ℓ → Bool) :
    splitVecs (concatVecs xs) = xs := by
  funext r j
  have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dsimp only [splitVecs, concatVecs]
  have hdiv : (r.val * ℓ + j.val) / ℓ = r.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt j.isLt,
      Nat.zero_add]
  have hmod : (r.val * ℓ + j.val) % ℓ = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- `concatVecs (splitVecs v) = v` for all `v : Fin (k * ℓ) → Bool`. -/
theorem concatVecs_splitVecs {k ℓ : Nat} (v : Fin (k * ℓ) → Bool) :
    concatVecs (splitVecs v) = v := by
  funext i
  have hℓ : 0 < ℓ := by
    cases ℓ with
    | zero => exact absurd i.isLt (by simp)
    | succ m => exact Nat.succ_pos m
  dsimp only [concatVecs, splitVecs]
  congr 1
  exact Fin.ext (by
    change (i.val / ℓ) * ℓ + i.val % ℓ = i.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i.val ℓ)

private def nwGraphPoint (q ℓ a : Nat) (hq : ℓ ≤ q) (hqPos : 0 < q)
    (idx : Fin (q ^ (a + 1))) (x : Fin ℓ) : Fin (q ^ 2) :=
  have : NeZero q := ⟨Nat.ne_of_gt hqPos⟩
  let p := HardnessVsRandomnessNW.polyCoeffsOfNat q (a + 1) idx.val
  let xFin : Fin q := ⟨x.val, Nat.lt_of_lt_of_le x.isLt hq⟩
  let yVal : ZMod q := HardnessVsRandomnessNW.evalZModPoly p (x.val : ZMod q)
  HardnessVsRandomnessNW.pairToFinSq xFin ⟨yVal.val, ZMod.val_lt yVal⟩

private theorem finsetElems_polyNWDesign (q ℓ a : Nat) (hq : ℓ ≤ q) (hqPos : 0 < q)
    (idx : Fin (q ^ (a + 1))) :
    HardnessVsRandomnessNW.finsetElems (polyNWDesign q ℓ a hq hqPos idx) =
      (List.finRange ℓ).map (nwGraphPoint q ℓ a hq hqPos idx) := by
  have hfin : ∀ m : Nat, (List.finRange m).Pairwise (· < ·) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.finRange_succ, List.pairwise_cons]
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact Fin.succ_pos y
        · rw [List.pairwise_map]; exact ih.imp fun h => Fin.succ_lt_succ_iff.mpr h
  have hp_lhs : (HardnessVsRandomnessNW.finsetElems
      (polyNWDesign q ℓ a hq hqPos idx)).Pairwise (· < ·) :=
    (hfin (q ^ 2)).filter _
  have hp_rhs : ((List.finRange ℓ).map (nwGraphPoint q ℓ a hq hqPos idx)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (hfin ℓ).imp ?_
    intro x₁ x₂ hlt
    change (nwGraphPoint q ℓ a hq hqPos idx x₁).val < (nwGraphPoint q ℓ a hq hqPos idx x₂).val
    dsimp only [nwGraphPoint, HardnessVsRandomnessNW.pairToFinSq]
    have hy1 : (HardnessVsRandomnessNW.evalZModPoly
        (HardnessVsRandomnessNW.polyCoeffsOfNat q (a + 1) idx.val) (x₁.val : ZMod q)).val < q :=
      @ZMod.val_lt q ⟨Nat.ne_of_gt hqPos⟩ _
    have h1 : x₁.val + 1 ≤ x₂.val := hlt
    have hm : (x₁.val + 1) * q ≤ x₂.val * q := Nat.mul_le_mul_right q h1
    rw [Nat.succ_mul] at hm
    omega
  have hmem : ∀ u : Fin (q ^ 2),
      u ∈ HardnessVsRandomnessNW.finsetElems (polyNWDesign q ℓ a hq hqPos idx) ↔
      u ∈ (List.finRange ℓ).map (nwGraphPoint q ℓ a hq hqPos idx) := by
    intro u
    rw [HardnessVsRandomnessNW.mem_finsetElems]
    simp only [polyNWDesign, HardnessVsRandomnessNW.mem_finsetOfNodupList, List.mem_map,
      List.mem_finRange, true_and]
    rfl
  have heq_of_pw : ∀ l₁ l₂ : List (Fin (q ^ 2)),
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hm
        cases l₂ with
        | nil => rfl
        | cons y _ => exact absurd ((hm y).mpr List.mem_cons_self) (by simp)
    | cons x xs ih =>
        intro l₂ hp1 hp2 hm
        cases l₂ with
        | nil => exact absurd ((hm x).mp List.mem_cons_self) (by simp)
        | cons y ys =>
            rcases List.pairwise_cons.mp hp1 with ⟨hx_xs, hxs⟩
            rcases List.pairwise_cons.mp hp2 with ⟨hy_ys, hys⟩
            have hxy : x = y := by
              by_contra hne
              have hx_mem : x ∈ ys := by
                rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with h | h
                · exact absurd h hne
                · exact h
              have hy_mem : y ∈ xs := by
                rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with h | h
                · exact absurd h.symm hne
                · exact h
              exact lt_asymm (hx_xs y hy_mem) (hy_ys x hx_mem)
            subst hxy
            congr 1
            refine ih ys hxs hys fun a => ⟨fun ha => ?_, fun ha => ?_⟩
            · have hne : a ≠ x := ne_of_gt (hx_xs a ha)
              rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_of_mem x ha)) with h | h
              · exact absurd h hne
              · exact h
            · have hne : a ≠ x := ne_of_gt (hy_ys a ha)
              rcases List.mem_cons.mp ((hm a).mpr (List.mem_cons_of_mem x ha)) with h | h
              · exact absurd h hne
              · exact h
  exact heq_of_pw _ _ hp_lhs hp_rhs hmem

private theorem restrictBit_polyNWDesign (q ℓ a : Nat) (hq : ℓ ≤ q) (hqPos : 0 < q)
    (idx : Fin (q ^ (a + 1))) (z : Fin (q ^ 2) → Bool) (j : Fin ℓ) :
    HardnessVsRandomnessNW.restrictBit (polyNWDesign q ℓ a hq hqPos idx) z j =
      z (nwGraphPoint q ℓ a hq hqPos idx j) := by
  unfold HardnessVsRandomnessNW.restrictBit
  rw [finsetElems_polyNWDesign, List.getElem?_map, List.getElem?_eq_getElem (by simp),
    List.getElem_finRange]
  simp

private def nwInnerBlockStep (_x qU c0U c1U c2U st : Word) : Word :=
  let xPosU := fstWord st
  let zSlice := fstWord (sndWord st)
  let blkWord := sndWord (sndWord st)
  let xF := takeUnary qU xPosU
  let p1 := PNP.HiraharaRSHadamardCodec.fAddW qU c1U
    (PNP.HiraharaRSHadamardCodec.fMulW qU xF c2U)
  let yF := PNP.HiraharaRSHadamardCodec.fAddW qU c0U
    (PNP.HiraharaRSHadamardCodec.fMulW qU xF p1)
  let remZ := dropUnary yF zSlice
  let bitW := if remZ.isEmpty then [false] else [remZ.headD false]
  let xPosNext := if unaryLe xPosU qU then true :: xPosU else qU
  pairWord xPosNext (pairWord (dropUnary qU zSlice) (blkWord ++ bitW))

private theorem core_nwInnerBlockStep {fx fq fc0 fc1 fc2 fst : Word → Word}
    (hx : CorePolyTimeFn fx) (hq : CorePolyTimeFn fq) (hc0 : CorePolyTimeFn fc0)
    (hc1 : CorePolyTimeFn fc1) (hc2 : CorePolyTimeFn fc2) (hst : CorePolyTimeFn fst) :
    CorePolyTimeFn (fun u => nwInnerBlockStep (fx u) (fq u) (fc0 u) (fc1 u) (fc2 u) (fst u)) := by
  let hp_fn : CorePolyTimeFn (fun p =>
      let qU := fstWord (sndWord p)
      let c0U := fstWord (sndWord (sndWord p))
      let c1U := fstWord (sndWord (sndWord (sndWord p)))
      let c2U := fstWord (sndWord (sndWord (sndWord (sndWord p))))
      let st := sndWord (sndWord (sndWord (sndWord (sndWord p))))
      nwInnerBlockStep (fstWord p) qU c0U c1U c2U st) := by
    have hqU := core_fst_of core_snd
    have hc0U := core_fst_of (core_snd_of core_snd)
    have hc1U := core_fst_of (core_snd_of (core_snd_of core_snd))
    have hc2U := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    have hst0 := core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    have hxPos := core_fst_of hst0
    have hzSl := core_fst_of (core_snd_of hst0)
    have hblk := core_snd_of (core_snd_of hst0)
    have hxF := core_takeUnary hqU hxPos
    have hp1 := PNP.HiraharaRSHadamardCodec.core_fAddW hqU hc1U
      (PNP.HiraharaRSHadamardCodec.core_fMulW hqU hxF hc2U)
    have hyF := PNP.HiraharaRSHadamardCodec.core_fAddW hqU hc0U
      (PNP.HiraharaRSHadamardCodec.core_fMulW hqU hxF hp1)
    have hremZ := core_dropUnary hyF hzSl
    have hbit := core_iteBool (core_isNil_of hremZ) (core_const [false])
      (core_comp core_headBit hremZ)
    have hxNext := core_iteBool (core_unaryLe hxPos hqU) (core_consBit_of hxPos true) hqU
    exact (core_pair hxNext (core_pair (core_dropUnary hqU hzSl)
      (core_append hblk hbit))).of_eq fun p => by
      dsimp only [nwInnerBlockStep]
      cases dropUnary
          (PNP.HiraharaRSHadamardCodec.fAddW (fstWord (sndWord p))
            (fstWord (sndWord (sndWord p)))
            (PNP.HiraharaRSHadamardCodec.fMulW (fstWord (sndWord p))
              (takeUnary (fstWord (sndWord p))
                (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))))
              (PNP.HiraharaRSHadamardCodec.fAddW (fstWord (sndWord p))
                (fstWord (sndWord (sndWord (sndWord p))))
                (PNP.HiraharaRSHadamardCodec.fMulW (fstWord (sndWord p))
                  (takeUnary (fstWord (sndWord p))
                    (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))))
                  (fstWord (sndWord (sndWord (sndWord (sndWord p)))))))))
          (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  exact (core_comp hp_fn (core_pair hx (core_pair hq (core_pair hc0
    (core_pair hc1 (core_pair hc2 hst)))))).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]

private def nwInnerBlockW (x qU c0U c1U c2U ℓU xPosU zSlice : Word) : Word :=
  (List.range ℓU.length).foldl (fun st _ => nwInnerBlockStep x qU c0U c1U c2U st)
    (pairWord xPosU (pairWord zSlice []))

private theorem core_nwInnerBlockW {fx fq fc0 fc1 fc2 fℓ fxPos fzSl : Word → Word}
    (hx : CorePolyTimeFn fx) (hq : CorePolyTimeFn fq) (hc0 : CorePolyTimeFn fc0)
    (hc1 : CorePolyTimeFn fc1) (hc2 : CorePolyTimeFn fc2) (hℓ : CorePolyTimeFn fℓ)
    (hxPos : CorePolyTimeFn fxPos) (hzSl : CorePolyTimeFn fzSl) :
    CorePolyTimeFn (fun u =>
      nwInnerBlockW (fx u) (fq u) (fc0 u) (fc1 u) (fc2 u) (fℓ u) (fxPos u) (fzSl u)) := by
  let pIn : Word → Word := fun u =>
    pairWord (fx u) (pairWord (fq u) (pairWord (fc0 u) (pairWord (fc1 u)
      (pairWord (fc2 u) (pairWord (fℓ u) (pairWord (fxPos u) (fzSl u)))))))
  have hp_in : CorePolyTimeFn pIn :=
    core_pair hx (core_pair hq (core_pair hc0 (core_pair hc1
      (core_pair hc2 (core_pair hℓ (core_pair hxPos hzSl))))))
  let hp_fn : CorePolyTimeFn (fun p =>
      let qU := fstWord (sndWord p)
      let c0U := fstWord (sndWord (sndWord p))
      let c1U := fstWord (sndWord (sndWord (sndWord p)))
      let c2U := fstWord (sndWord (sndWord (sndWord (sndWord p))))
      let ℓU := fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))
      let xPosU := fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
      let zSl := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
      nwInnerBlockW (fstWord p) qU c0U c1U c2U ℓU xPosU zSl) := by
    have hqU := core_fst_of core_snd
    have hc0U := core_fst_of (core_snd_of core_snd)
    have hc1U := core_fst_of (core_snd_of (core_snd_of core_snd))
    have hc2U := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    have hℓU := core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd))))
    have hxP := core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))))
    have hzS := core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))))
    let stepFn : Word → Word → Word → Word := fun p _ st =>
      nwInnerBlockStep (fstWord p) (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
        (fstWord (sndWord (sndWord (sndWord p))))
        (fstWord (sndWord (sndWord (sndWord (sndWord p))))) st
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
      core_nwInnerBlockStep (core_fst_of core_fst)
        (core_fst_of (core_snd_of core_fst))
        (core_fst_of (core_snd_of (core_snd_of core_fst)))
        (core_fst_of (core_snd_of (core_snd_of (core_snd_of core_fst))))
        (core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_fst)))))
        (core_snd_of core_snd)
    let Inv : Word → Nat → Word → Prop := fun p k st =>
      ∃ xP zS blk, st = pairWord xP (pairWord zS blk) ∧
        xP.length ≤ p.length + 1 ∧ zS.length ≤ p.length ∧ blk.length ≤ k ∧ k ≤ p.length
    have hfold := core_boundedIndexFold hℓU (core_pair hxP (core_pair hzS (core_const [])))
      hstep Inv 20 1
      (fun p => ⟨_, _, [], rfl,
        by have := fstWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))));
           have := sndWord_length_le p; have := sndWord_length_le (sndWord p);
           have := sndWord_length_le (sndWord (sndWord p));
           have := sndWord_length_le (sndWord (sndWord (sndWord p)));
           have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord p))));
           have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord p))))); omega,
        by have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))));
           have := sndWord_length_le p; have := sndWord_length_le (sndWord p);
           have := sndWord_length_le (sndWord (sndWord p));
           have := sndWord_length_le (sndWord (sndWord (sndWord p)));
           have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord p))));
           have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord p))))); omega,
        Nat.zero_le _, Nat.zero_le _⟩)
      (fun p k st hk ⟨xP, zS, blk, hst, hxP_le, hzS_le, hblk, _⟩ => by
        have hk' : k < (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))).length := hk
        subst hst; dsimp only [stepFn, nwInnerBlockStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hq_le : (fstWord (sndWord p)).length ≤ p.length :=
          le_trans (fstWord_length_le _) (sndWord_length_le _)
        have hxNext_le : (if unaryLe xP (fstWord (sndWord p)) then true :: xP else fstWord (sndWord p)).length ≤
            p.length + 1 := by
          split_ifs with hle
          · simp only [unaryLe_eq, decide_eq_true_eq] at hle
            simp only [List.length_cons]; omega
          · omega
        have hzNext_le : (dropUnary (fstWord (sndWord p)) zS).length ≤ p.length := by
          rw [dropUnary_eq, List.length_drop]; omega
        have hℓ_le : (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))).length ≤ p.length := by
          have := fstWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord p)))))
          have := sndWord_length_le p; have := sndWord_length_le (sndWord p)
          have := sndWord_length_le (sndWord (sndWord p))
          have := sndWord_length_le (sndWord (sndWord (sndWord p)))
          have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord p)))); omega
        refine ⟨_, _, _, rfl, hxNext_le, hzNext_le, ?_, by omega⟩
        rw [List.length_append]
        split_ifs <;> simp only [List.length_singleton] <;> omega)
      (fun p k st ⟨xP, zS, blk, hst, hxP_le, hzS_le, hblk, hk_le⟩ => by
        subst hst; simp only [pairWord_length, Nat.pow_one]; omega)
    exact hfold.of_eq fun _ => rfl
  exact (core_comp hp_fn hp_in).of_eq fun _ => by
    simp only [pIn, fstWord_pairWord, sndWord_pairWord]

private theorem finRange_succ_last (m : Nat) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem (by simp) fun i h1 _ => by
    simp only [List.getElem_finRange]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [hi])]; simp [Fin.castSucc]
    · have him : i = m := by simp at h1; omega
      subst him
      rw [List.getElem_append_right (by simp)]
      simp [Fin.last]

private theorem nwInnerBlockW_eq {q ℓ c₀ c₁ c₂ base : Nat} (hq : 0 < q)
    (hc0 : c₀ < q) (hc1 : c₁ < q) (hc2 : c₂ < q) (hlim : base + ℓ ≤ q)
    (x : Word) (z : Fin (q ^ 2) → Bool) (_hx : base * q ≤ (finVecToWord z).length) :
    let zW := finVecToWord z
    let res := nwInnerBlockW x (List.replicate q true) (List.replicate c₀ true)
      (List.replicate c₁ true) (List.replicate c₂ true) (List.replicate ℓ true)
      (List.replicate base true) (zW.drop (base * q))
    res = pairWord (List.replicate (base + ℓ) true) (pairWord (zW.drop ((base + ℓ) * q))
      ((List.finRange ℓ).map fun j : Fin ℓ =>
        have : NeZero q := ⟨Nat.ne_of_gt hq⟩
        let xF : Fin q := ⟨base + j.val, by have := j.isLt; omega⟩
        let yF : ZMod q := HardnessVsRandomnessNW.evalZModPoly
          [(c₀ : ZMod q), (c₁ : ZMod q), (c₂ : ZMod q)] (xF.val : ZMod q)
        z (HardnessVsRandomnessNW.pairToFinSq xF ⟨yF.val, ZMod.val_lt yF⟩))) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let zW := finVecToWord z
  let qU := List.replicate q true
  let c0U := List.replicate c₀ true
  let c1U := List.replicate c₁ true
  let c2U := List.replicate c₂ true
  have hinv : ∀ (m : Nat) (_hm : m ≤ ℓ),
      (List.range m).foldl (fun st _ => nwInnerBlockStep x qU c0U c1U c2U st)
        (pairWord (List.replicate base true) (pairWord (zW.drop (base * q)) [])) =
      pairWord (List.replicate (base + m) true) (pairWord (zW.drop ((base + m) * q))
        ((List.finRange m).map fun j : Fin m =>
          let xF : Fin q := ⟨base + j.val, by have := j.isLt; omega⟩
          let yF : ZMod q := HardnessVsRandomnessNW.evalZModPoly
            [(c₀ : ZMod q), (c₁ : ZMod q), (c₂ : ZMod q)] (xF.val : ZMod q)
          z (HardnessVsRandomnessNW.pairToFinSq xF ⟨yF.val, ZMod.val_lt yF⟩))) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm)]
        dsimp only [nwInnerBlockStep]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have hbm : base + m < q := by omega
        have htake : takeUnary qU (List.replicate (base + m) true) = List.replicate (base + m) true := by
          rw [takeUnary_eq, List.length_replicate, List.take_of_length_le (by simp; omega)]
        have hc0v : ((c₀ : ZMod q)).val = c₀ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc0]
        have hc1v : ((c₁ : ZMod q)).val = c₁ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc1]
        have hc2v : ((c₂ : ZMod q)).val = c₂ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc2]
        have hbmv : (((base + m : Nat) : ZMod q)).val = base + m := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hbm]
        have hy_eq : PNP.HiraharaRSHadamardCodec.fAddW qU c0U
            (PNP.HiraharaRSHadamardCodec.fMulW qU (takeUnary qU (List.replicate (base + m) true))
              (PNP.HiraharaRSHadamardCodec.fAddW qU c1U
                (PNP.HiraharaRSHadamardCodec.fMulW qU (takeUnary qU (List.replicate (base + m) true))
                  c2U))) =
            List.replicate (HardnessVsRandomnessNW.evalZModPoly
              [(c₀ : ZMod q), (c₁ : ZMod q), (c₂ : ZMod q)] ((base + m : Nat) : ZMod q)).val true := by
          rw [htake]
          dsimp only [qU, c0U, c1U, c2U]
          rw [← hbmv, ← hc2v, ← hc1v, ← hc0v,
            PNP.HiraharaRSHadamardCodec.zmod_fMulW_eq hq,
            PNP.HiraharaRSHadamardCodec.zmod_fAddW_eq hq,
            PNP.HiraharaRSHadamardCodec.zmod_fMulW_eq hq,
            PNP.HiraharaRSHadamardCodec.zmod_fAddW_eq hq]
          simp [HardnessVsRandomnessNW.evalZModPoly]
        rw [hy_eq]
        set yF := HardnessVsRandomnessNW.evalZModPoly
          [(c₀ : ZMod q), (c₁ : ZMod q), (c₂ : ZMod q)] ((base + m : Nat) : ZMod q)
        have hlt_sq : (base + m) * q + yF.val < q ^ 2 :=
          (HardnessVsRandomnessNW.pairToFinSq ⟨base + m, hbm⟩ ⟨yF.val, ZMod.val_lt yF⟩).isLt
        have hdrop_y : dropUnary (List.replicate yF.val true) (zW.drop ((base + m) * q)) =
            zW.drop ((base + m) * q + yF.val) := by
          rw [dropUnary_eq, List.length_replicate, List.drop_drop, Nat.add_comm]
        have hle_x : unaryLe (List.replicate (base + m) true) qU = true := by
          rw [unaryLe_eq]; dsimp only [qU]; rw [List.length_replicate, List.length_replicate]
          exact decide_eq_true (Nat.le_of_lt hbm)
        have hdrop_q : dropUnary qU (zW.drop ((base + m) * q)) = zW.drop ((base + (m + 1)) * q) := by
          rw [dropUnary_eq]; dsimp only [qU]; rw [List.length_replicate, List.drop_drop]
          congr 1; ring
        rw [hdrop_y]
        cases hdl : zW.drop ((base + m) * q + yF.val) with
        | nil =>
            rw [List.drop_eq_nil_iff, finVecToWord_length] at hdl
            omega
        | cons b bs =>
            have hge : (base + m) * q + yF.val < zW.length := by rw [finVecToWord_length]; exact hlt_sq
            let dr := zW.drop ((base + m) * q + yF.val)
            have hg0 : dr[0]? = some b := by dsimp only [dr]; rw [hdl]; rfl
            have hg1 : zW[(base + m) * q + yF.val]? = some b := by
              dsimp only [dr] at hg0
              rwa [List.getElem?_drop, Nat.add_zero] at hg0
            rw [List.getElem?_eq_getElem hge, Option.some.injEq] at hg1
            have hl : zW[(base + m) * q + yF.val]'hge =
                z (HardnessVsRandomnessNW.pairToFinSq ⟨base + m, hbm⟩ ⟨yF.val, ZMod.val_lt yF⟩) := by
              simp only [zW, finVecToWord, List.getElem_map, List.getElem_finRange]
              rfl
            have hb_eq : b = z (HardnessVsRandomnessNW.pairToFinSq ⟨base + m, hbm⟩ ⟨yF.val, ZMod.val_lt yF⟩) := by
              rw [← hg1, hl]
            rw [hle_x, hdrop_q, hb_eq]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
              ← List.replicate_succ, Nat.add_assoc]
            congr 2
            rw [finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
            rfl
  simpa [nwInnerBlockW, List.length_replicate] using hinv ℓ le_rfl

private def nwXorBlocksW (x qU c0U c1U c2U kU ℓU zW : Word) : Word :=
  sndWord (sndWord ((List.range kU.length).foldl (fun st _ =>
    let xPosU := fstWord st
    let zSl := fstWord (sndWord st)
    let xBit := sndWord (sndWord st)
    let blkRes := nwInnerBlockW x qU c0U c1U c2U ℓU xPosU zSl
    let xPos' := fstWord blkRes
    let zSl' := fstWord (sndWord blkRes)
    let blkW := sndWord (sndWord blkRes)
    let b := PNP.HiraharaRSHadamardCodec.enc0EvalW x blkW
    let xBit' := [xor (xBit == [true]) b]
    pairWord xPos' (pairWord zSl' xBit')) (pairWord [] (pairWord zW [false]))))

private theorem core_nwXorBlocksW {fx fq fc0 fc1 fc2 fk fℓ fzW : Word → Word}
    (hx : CorePolyTimeFn fx) (hq : CorePolyTimeFn fq) (hc0 : CorePolyTimeFn fc0)
    (hc1 : CorePolyTimeFn fc1) (hc2 : CorePolyTimeFn fc2) (hk : CorePolyTimeFn fk)
    (hℓ : CorePolyTimeFn fℓ) (hzW : CorePolyTimeFn fzW) :
    CorePolyTimeFn (fun u =>
      nwXorBlocksW (fx u) (fq u) (fc0 u) (fc1 u) (fc2 u) (fk u) (fℓ u) (fzW u)) := by
  let pIn : Word → Word := fun u =>
    pairWord (fx u) (pairWord (fq u) (pairWord (fc0 u) (pairWord (fc1 u)
      (pairWord (fc2 u) (pairWord (fk u) (pairWord (fℓ u) (fzW u)))))))
  have hp_in : CorePolyTimeFn pIn :=
    core_pair hx (core_pair hq (core_pair hc0 (core_pair hc1
      (core_pair hc2 (core_pair hk (core_pair hℓ hzW))))))
  let hp_fn : CorePolyTimeFn (fun p =>
      let qU := fstWord (sndWord p)
      let c0U := fstWord (sndWord (sndWord p))
      let c1U := fstWord (sndWord (sndWord (sndWord p)))
      let c2U := fstWord (sndWord (sndWord (sndWord (sndWord p))))
      let kU := fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))
      let ℓU := fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
      let zW := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
      nwXorBlocksW (fstWord p) qU c0U c1U c2U kU ℓU zW) := by
    have hx0 := core_fst
    have hqU := core_fst_of core_snd
    have hc0U := core_fst_of (core_snd_of core_snd)
    have hc1U := core_fst_of (core_snd_of (core_snd_of core_snd))
    have hc2U := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    have hkU := core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd))))
    have hℓU := core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))))
    have hzW := core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))))
    let stepFn : Word → Word → Word → Word := fun p _ st =>
      let qU := fstWord (sndWord p)
      let c0U := fstWord (sndWord (sndWord p))
      let c1U := fstWord (sndWord (sndWord (sndWord p)))
      let c2U := fstWord (sndWord (sndWord (sndWord (sndWord p))))
      let ℓU := fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
      let blkRes := nwInnerBlockW (fstWord p) qU c0U c1U c2U ℓU
        (fstWord st) (fstWord (sndWord st))
      let b := PNP.HiraharaRSHadamardCodec.enc0EvalW (fstWord p) (sndWord (sndWord blkRes))
      pairWord (fstWord blkRes)
        (pairWord (fstWord (sndWord blkRes)) [xor (sndWord (sndWord st) == [true]) b])
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
      have hp := core_fst
      have hst := core_snd_of core_snd
      have hblkRes := core_nwInnerBlockW (core_comp hx0 hp) (core_comp hqU hp)
        (core_comp hc0U hp) (core_comp hc1U hp) (core_comp hc2U hp) (core_comp hℓU hp)
        (core_fst_of hst) (core_fst_of (core_snd_of hst))
      have hb := core_comp PNP.HiraharaRSHadamardCodec.core_enc0EvalW
        (core_pair (core_comp hx0 hp) (core_snd_of (core_snd_of hblkRes)))
      have hxb := core_eq (core_snd_of (core_snd_of hst)) (core_const [true])
      have hnotb := core_iteBool hb (core_const [false]) (core_const [true])
      have hxbit := core_iteBool hxb hnotb hb
      exact (core_pair (core_fst_of hblkRes)
        (core_pair (core_fst_of (core_snd_of hblkRes)) hxbit)).of_eq fun q => by
          dsimp only [stepFn]
          simp only [fstWord_pairWord, sndWord_pairWord]
          cases (sndWord (sndWord (sndWord (sndWord q))) == [true]) <;>
            cases PNP.HiraharaRSHadamardCodec.enc0EvalW (fstWord (fstWord q))
              (sndWord (sndWord (nwInnerBlockW _ _ _ _ _ _ _ _))) <;> rfl
    have hblk_inv : ∀ (x qU c0U c1U c2U ℓU xP zS : Word),
        xP.length ≤ qU.length + 1 →
        (fstWord (nwInnerBlockW x qU c0U c1U c2U ℓU xP zS)).length ≤ qU.length + 1 ∧
        (fstWord (sndWord (nwInnerBlockW x qU c0U c1U c2U ℓU xP zS))).length ≤ zS.length := by
      intro x qU c0U c1U c2U ℓU xP zS hxP
      have hgen : ∀ (L : List Nat) (st : Word),
          (fstWord st).length ≤ qU.length + 1 ∧ (fstWord (sndWord st)).length ≤ zS.length →
          (fstWord (L.foldl (fun st _ => nwInnerBlockStep x qU c0U c1U c2U st) st)).length ≤
            qU.length + 1 ∧
          (fstWord (sndWord (L.foldl (fun st _ => nwInnerBlockStep x qU c0U c1U c2U st) st))).length ≤
            zS.length := by
        intro L; induction L with
        | nil => intro _ h; exact h
        | cons _ L ih =>
            intro st ⟨h1, h2⟩; rw [List.foldl_cons]; apply ih
            dsimp only [nwInnerBlockStep]
            simp only [fstWord_pairWord, sndWord_pairWord]
            refine ⟨?_, by rw [dropUnary_eq, List.length_drop]; omega⟩
            split_ifs with hle
            · simp only [unaryLe_eq, decide_eq_true_eq] at hle
              simp only [List.length_cons]; omega
            · omega
      exact hgen _ _ (by simp only [fstWord_pairWord, sndWord_pairWord]; exact ⟨hxP, le_rfl⟩)
    let Inv : Word → Nat → Word → Prop := fun p _ st =>
      ∃ xP zS xB, st = pairWord xP (pairWord zS xB) ∧
        xP.length ≤ (fstWord (sndWord p)).length + 1 ∧ zS.length ≤ p.length ∧ xB.length ≤ 1
    have hfold := core_boundedIndexFold hkU
      (core_pair (core_const []) (core_pair hzW (core_const [false]))) hstep Inv 10 1
      (fun p => ⟨[], _, [false], rfl, Nat.zero_le _,
        by have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))));
           have := sndWord_length_le p; have := sndWord_length_le (sndWord p);
           have := sndWord_length_le (sndWord (sndWord p));
           have := sndWord_length_le (sndWord (sndWord (sndWord p)));
           have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord p))));
           have := sndWord_length_le (sndWord (sndWord (sndWord (sndWord (sndWord p))))); omega,
        by simp⟩)
      (fun p _ st _ ⟨xP, zS, xB, hst, hxP, hzS, hxB⟩ => by
        subst hst; dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
        have hb := hblk_inv (fstWord p) (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
          (fstWord (sndWord (sndWord (sndWord p))))
          (fstWord (sndWord (sndWord (sndWord (sndWord p)))))
          (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))))
          xP zS hxP
        exact ⟨_, _, _, rfl, hb.1, le_trans hb.2 hzS, by simp⟩)
      (fun p _ st ⟨xP, zS, xB, hst, hxP, hzS, hxB⟩ => by
        subst hst
        have hq_le : (fstWord (sndWord p)).length ≤ p.length :=
          le_trans (fstWord_length_le _) (sndWord_length_le _)
        simp only [pairWord_length, Nat.pow_one]; omega)
    exact (core_snd_of (core_snd_of hfold)).of_eq fun _ => rfl
  exact (core_comp hp_fn hp_in).of_eq fun _ => by
    simp only [pIn, fstWord_pairWord, sndWord_pairWord]

private theorem nwXorBlocksW_eq {q k c₀ c₁ c₂ : Nat} (hq : 0 < q)
    (hc0 : c₀ < q) (hc1 : c₁ < q) (hc2 : c₂ < q) (x : Word)
    (hkl : k * enc0InputLen x.length ≤ q) (z : Fin (q ^ 2) → Bool) :
    let ℓ := enc0InputLen x.length
    let idx : Fin (q ^ 3) := ⟨(c₂ * q + c₁) * q + c₀, by
      have h2 : c₂ * q + c₁ < q ^ 2 := by
        rw [Nat.pow_two]; nlinarith
      rw [show q ^ 3 = q ^ 2 * q by ring]; nlinarith [h2]⟩
    nwXorBlocksW x (List.replicate q true) (List.replicate c₀ true) (List.replicate c₁ true)
      (List.replicate c₂ true) (List.replicate k true) (List.replicate ℓ true) (finVecToWord z) =
      [xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ)
        (HardnessVsRandomnessNW.restrictBit (polyNWDesign q (k * ℓ) 2 hkl hq idx) z))] := by
  intro ℓ idx
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hpoly : HardnessVsRandomnessNW.polyCoeffsOfNat q 3 idx.val =
      [(c₀ : ZMod q), (c₁ : ZMod q), (c₂ : ZMod q)] := by
    dsimp only [idx, HardnessVsRandomnessNW.polyCoeffsOfNat]
    have hm0 : ((c₂ * q + c₁) * q + c₀) % q = c₀ := by
      rw [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt hc0]
    have hd0 : ((c₂ * q + c₁) * q + c₀) / q = c₂ * q + c₁ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hc0, Nat.zero_add]
    have hm1 : (c₂ * q + c₁) % q = c₁ := by
      rw [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
    have hd1 : (c₂ * q + c₁) / q = c₂ := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hc1, Nat.zero_add]
    rw [hm0, hd0, hm1, hd1, Nat.mod_eq_of_lt hc2]
  have hfold : ∀ (m : Nat) (hm : m ≤ k),
      (List.range m).foldl (fun st _ =>
        let xPosU := fstWord st
        let zSl := fstWord (sndWord st)
        let xBit := sndWord (sndWord st)
        let blkRes := nwInnerBlockW x (List.replicate q true) (List.replicate c₀ true)
          (List.replicate c₁ true) (List.replicate c₂ true) (List.replicate ℓ true) xPosU zSl
        let xPos' := fstWord blkRes
        let zSl' := fstWord (sndWord blkRes)
        let blkW := sndWord (sndWord blkRes)
        let b := PNP.HiraharaRSHadamardCodec.enc0EvalW x blkW
        let xBit' := [xor (xBit == [true]) b]
        pairWord xPos' (pairWord zSl' xBit')) (pairWord [] (pairWord (finVecToWord z) [false])) =
      pairWord (List.replicate (m * ℓ) true) (pairWord ((finVecToWord z).drop (m * ℓ * q))
        [(List.finRange m).foldl (fun acc r => xor acc (enc0WordTT x (splitVecs (k := k) (ℓ := ℓ)
          (HardnessVsRandomnessNW.restrictBit (polyNWDesign q (k * ℓ) 2 hkl hq idx) z)
          ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩))) false]) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm)]
        dsimp only
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have hlim : m * ℓ + ℓ ≤ q := by
          have : (m + 1) * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hm
          have hkl' : k * ℓ ≤ q := hkl
          rw [Nat.succ_mul] at this; omega
        have hxlen : m * ℓ * q ≤ (finVecToWord z).length := by
          rw [finVecToWord_length, Nat.pow_two]
          have : m * ℓ ≤ q := by omega
          exact Nat.mul_le_mul_right q this
        have hblk := nwInnerBlockW_eq hq hc0 hc1 hc2 hlim x z hxlen
        dsimp only at hblk
        rw [hblk, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have hvec_eq : ((List.finRange ℓ).map fun j : Fin ℓ =>
            let xF : Fin q := ⟨m * ℓ + j.val, by omega⟩
            let yF : ZMod q := HardnessVsRandomnessNW.evalZModPoly
              [(c₀ : ZMod q), (c₁ : ZMod q), (c₂ : ZMod q)] (xF.val : ZMod q)
            z (HardnessVsRandomnessNW.pairToFinSq xF ⟨yF.val, ZMod.val_lt yF⟩)) =
            finVecToWord (splitVecs (k := k) (ℓ := ℓ) (HardnessVsRandomnessNW.restrictBit
              (polyNWDesign q (k * ℓ) 2 hkl hq idx) z) ⟨m, hm⟩) := by
          dsimp only [finVecToWord]; apply List.map_congr_left
          intro j _
          dsimp only [splitVecs]
          rw [restrictBit_polyNWDesign, nwGraphPoint, hpoly]
        rw [hvec_eq, PNP.HiraharaRSHadamardCodec.enc0EvalW_eq, Nat.succ_mul]
        congr 1; congr 1
        rw [finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [List.foldl_map]
        have hbool : ∀ b : Bool, ([b] == [true]) = b := fun b => by cases b <;> rfl
        rw [hbool]
        rfl
  unfold nwXorBlocksW
  rw [List.length_replicate, hfold k le_rfl, sndWord_pairWord, sndWord_pairWord]
  rfl

private theorem nwXorBlocksW_length_le (x qU c0U c1U c2U kU ℓU zW : Word) :
    (nwXorBlocksW x qU c0U c1U c2U kU ℓU zW).length ≤ 1 := by
  have hstep : ∀ (L : List Nat) (st : Word),
      (sndWord (sndWord st)).length ≤ 1 →
      (sndWord (sndWord (L.foldl (fun st _ =>
        let blkRes := nwInnerBlockW x qU c0U c1U c2U ℓU (fstWord st) (fstWord (sndWord st))
        let b := PNP.HiraharaRSHadamardCodec.enc0EvalW x (sndWord (sndWord blkRes))
        pairWord (fstWord blkRes)
          (pairWord (fstWord (sndWord blkRes)) [xor (sndWord (sndWord st) == [true]) b])) st))).length ≤ 1 := by
    intro L; induction L with
    | nil => intro _ h; exact h
    | cons _ L ih =>
        intro st _; rw [List.foldl_cons]; apply ih
        simp only [sndWord_pairWord, List.length_singleton, le_rfl]
  unfold nwXorBlocksW
  exact hstep _ _ (by simp only [sndWord_pairWord, List.length_singleton, le_rfl])

private def nwLoopC0 (x qU kU ℓU zW c2U c1U : Word) : Word :=
  sndWord ((List.range qU.length).foldl (fun st _ =>
    let c0U := fstWord st
    let out := sndWord st
    pairWord (true :: c0U) (out ++ nwXorBlocksW x qU c0U c1U c2U kU ℓU zW))
    (pairWord [] []))

private theorem nwLoopC0_len (x qU kU ℓU zW c2U c1U : Word) :
    (nwLoopC0 x qU kU ℓU zW c2U c1U).length ≤ qU.length := by
  have hgen : ∀ (m : Nat) (st : Word),
      (sndWord st).length ≤ (sndWord st).length →
      (sndWord ((List.range m).foldl (fun st _ =>
        pairWord (true :: fstWord st)
          (sndWord st ++ nwXorBlocksW x qU (fstWord st) c1U c2U kU ℓU zW)) st)).length ≤
        (sndWord st).length + m := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
        intro st _
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 := ih st le_rfl
        simp only [sndWord_pairWord, List.length_append]
        have hx := nwXorBlocksW_length_le x qU
          (fstWord ((List.range m).foldl (fun st _ =>
            pairWord (true :: fstWord st) (sndWord st ++ nwXorBlocksW x qU
              (fstWord st) c1U c2U kU ℓU zW)) st)) c1U c2U kU ℓU zW
        omega
  simpa [nwLoopC0, sndWord_pairWord] using hgen qU.length (pairWord [] []) le_rfl

private theorem core_nwLoopC0 {fx fq fk fℓ fzW fc2 fc1 : Word → Word}
    (hx : CorePolyTimeFn fx) (hq : CorePolyTimeFn fq) (hk : CorePolyTimeFn fk)
    (hℓ : CorePolyTimeFn fℓ) (hzW : CorePolyTimeFn fzW)
    (hc2 : CorePolyTimeFn fc2) (hc1 : CorePolyTimeFn fc1) :
    CorePolyTimeFn (fun u => nwLoopC0 (fx u) (fq u) (fk u) (fℓ u) (fzW u) (fc2 u) (fc1 u)) := by
  let pIn : Word → Word := fun u =>
    pairWord (fx u) (pairWord (fq u) (pairWord (fk u) (pairWord (fℓ u)
      (pairWord (fzW u) (pairWord (fc2 u) (fc1 u))))))
  have hp_in : CorePolyTimeFn pIn :=
    core_pair hx (core_pair hq (core_pair hk (core_pair hℓ (core_pair hzW (core_pair hc2 hc1)))))
  have hp_fn : CorePolyTimeFn (fun p =>
      nwLoopC0 (fstWord p) (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
        (fstWord (sndWord (sndWord (sndWord p))))
        (fstWord (sndWord (sndWord (sndWord (sndWord p)))))
        (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
        (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))) := by
    have hx0 := core_fst
    have hqU := core_fst_of core_snd
    have hkU := core_fst_of (core_snd_of core_snd)
    have hℓU := core_fst_of (core_snd_of (core_snd_of core_snd))
    have hzW := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    have hc2U := core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd))))
    have hc1U := core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd))))
    let stepFn : Word → Word → Word → Word := fun p _ st =>
      let qU := fstWord (sndWord p)
      let kU := fstWord (sndWord (sndWord p))
      let ℓU := fstWord (sndWord (sndWord (sndWord p)))
      let zW := fstWord (sndWord (sndWord (sndWord (sndWord p))))
      let c2U := fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))
      let c1U := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p)))))
      pairWord (true :: fstWord st)
        (sndWord st ++ nwXorBlocksW (fstWord p) qU (fstWord st) c1U c2U kU ℓU zW)
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
      have hp := core_fst
      have hst := core_snd_of core_snd
      have hxb := core_nwXorBlocksW (core_comp hx0 hp) (core_comp hqU hp)
        (core_fst_of hst) (core_comp hc1U hp) (core_comp hc2U hp)
        (core_comp hkU hp) (core_comp hℓU hp) (core_comp hzW hp)
      exact (core_pair (core_consBit_of (core_fst_of hst) true)
        (core_append (core_snd_of hst) hxb)).of_eq fun _ => rfl
    let Inv : Word → Nat → Word → Prop := fun p k st =>
      ∃ c0U out, st = pairWord c0U out ∧ c0U.length ≤ k ∧ out.length ≤ k ∧ k ≤ p.length
    have hfold := core_boundedIndexFold hqU (core_pair (core_const []) (core_const []))
      hstep Inv 10 1
      (fun _ => ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
      (fun p k st hk ⟨c0U, out, hst, hc0, hout, _⟩ => by
        subst hst; dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
        have hq_le : (fstWord (sndWord p)).length ≤ p.length :=
          le_trans (fstWord_length_le _) (sndWord_length_le _)
        have hxb := nwXorBlocksW_length_le (fstWord p) (fstWord (sndWord p)) c0U
          (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
          (fstWord (sndWord (sndWord (sndWord (sndWord (sndWord p))))))
          (fstWord (sndWord (sndWord p))) (fstWord (sndWord (sndWord (sndWord p))))
          (fstWord (sndWord (sndWord (sndWord (sndWord p)))))
        exact ⟨true :: c0U, out ++ _, rfl, by simp; omega,
          by rw [List.length_append]; omega, by omega⟩)
      (fun p k st ⟨c0U, out, hst, hc0, hout, hk_le⟩ => by
        subst hst; simp only [pairWord_length, Nat.pow_one]; omega)
    exact (core_snd_of hfold).of_eq fun _ => rfl
  exact (core_comp hp_fn hp_in).of_eq fun _ => by
    simp only [pIn, fstWord_pairWord, sndWord_pairWord]

private def nwLoopC1 (x qU kU ℓU zW c2U : Word) : Word :=
  sndWord ((List.range qU.length).foldl (fun st _ =>
    let c1U := fstWord st
    let out := sndWord st
    pairWord (true :: c1U) (out ++ nwLoopC0 x qU kU ℓU zW c2U c1U))
    (pairWord [] []))

private theorem nwLoopC1_len (x qU kU ℓU zW c2U : Word) :
    (nwLoopC1 x qU kU ℓU zW c2U).length ≤ qU.length ^ 2 := by
  have hgen : ∀ (m : Nat) (st : Word),
      (sndWord ((List.range m).foldl (fun st _ =>
        pairWord (true :: fstWord st)
          (sndWord st ++ nwLoopC0 x qU kU ℓU zW c2U (fstWord st))) st)).length ≤
        (sndWord st).length + m * qU.length := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro st
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 := ih st
        simp only [sndWord_pairWord, List.length_append]
        have hsum := Nat.add_le_add h1 (nwLoopC0_len x qU kU ℓU zW c2U
          (fstWord ((List.range m).foldl (fun st _ =>
            pairWord (true :: fstWord st)
              (sndWord st ++ nwLoopC0 x qU kU ℓU zW c2U (fstWord st))) st)))
        rw [Nat.succ_mul]; omega
  have h := hgen qU.length (pairWord [] [])
  simp only [sndWord_pairWord, List.length_nil, Nat.zero_add, ← Nat.pow_two] at h
  exact h

private theorem core_nwLoopC1 {fx fq fk fℓ fzW fc2 : Word → Word}
    (hx : CorePolyTimeFn fx) (hq : CorePolyTimeFn fq) (hk : CorePolyTimeFn fk)
    (hℓ : CorePolyTimeFn fℓ) (hzW : CorePolyTimeFn fzW) (hc2 : CorePolyTimeFn fc2) :
    CorePolyTimeFn (fun u => nwLoopC1 (fx u) (fq u) (fk u) (fℓ u) (fzW u) (fc2 u)) := by
  let pIn : Word → Word := fun u =>
    pairWord (fx u) (pairWord (fq u) (pairWord (fk u) (pairWord (fℓ u) (pairWord (fzW u) (fc2 u)))))
  have hp_in : CorePolyTimeFn pIn :=
    core_pair hx (core_pair hq (core_pair hk (core_pair hℓ (core_pair hzW hc2))))
  have hp_fn : CorePolyTimeFn (fun p =>
      nwLoopC1 (fstWord p) (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
        (fstWord (sndWord (sndWord (sndWord p))))
        (fstWord (sndWord (sndWord (sndWord (sndWord p)))))
        (sndWord (sndWord (sndWord (sndWord (sndWord p)))))) := by
    have hx0 := core_fst
    have hqU := core_fst_of core_snd
    have hkU := core_fst_of (core_snd_of core_snd)
    have hℓU := core_fst_of (core_snd_of (core_snd_of core_snd))
    have hzW := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    have hc2U := core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
    let stepFn : Word → Word → Word → Word := fun p _ st =>
      let qU := fstWord (sndWord p)
      let kU := fstWord (sndWord (sndWord p))
      let ℓU := fstWord (sndWord (sndWord (sndWord p)))
      let zW := fstWord (sndWord (sndWord (sndWord (sndWord p))))
      let c2U := sndWord (sndWord (sndWord (sndWord (sndWord p))))
      pairWord (true :: fstWord st)
        (sndWord st ++ nwLoopC0 (fstWord p) qU kU ℓU zW c2U (fstWord st))
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
      have hp := core_fst
      have hst := core_snd_of core_snd
      have hc0 := core_nwLoopC0 (core_comp hx0 hp) (core_comp hqU hp) (core_comp hkU hp)
        (core_comp hℓU hp) (core_comp hzW hp) (core_comp hc2U hp) (core_fst_of hst)
      exact (core_pair (core_consBit_of (core_fst_of hst) true)
        (core_append (core_snd_of hst) hc0)).of_eq fun _ => rfl
    let Inv : Word → Nat → Word → Prop := fun p k st =>
      ∃ c1U out, st = pairWord c1U out ∧ c1U.length ≤ k ∧ out.length ≤ k * p.length ∧ k ≤ p.length
    have hfold := core_boundedIndexFold hqU (core_pair (core_const []) (core_const []))
      hstep Inv 10 2
      (fun _ => ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
      (fun p k st hk ⟨c1U, out, hst, hc1, hout, _⟩ => by
        subst hst; dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
        have hq_le : (fstWord (sndWord p)).length ≤ p.length :=
          le_trans (fstWord_length_le _) (sndWord_length_le _)
        have hc0 := nwLoopC0_len (fstWord p) (fstWord (sndWord p))
          (fstWord (sndWord (sndWord p))) (fstWord (sndWord (sndWord (sndWord p))))
          (fstWord (sndWord (sndWord (sndWord (sndWord p)))))
          (sndWord (sndWord (sndWord (sndWord (sndWord p))))) c1U
        have hadd : k * p.length + p.length = (k + 1) * p.length := by rw [Nat.add_mul, Nat.one_mul]
        refine ⟨true :: c1U, out ++ _, rfl, by simp; omega, ?_, by omega⟩
        rw [List.length_append]; omega)
      (fun p k st ⟨c1U, out, hst, hc1, hout, hk_le⟩ => by
        subst hst; simp only [pairWord_length]
        have hsq : k * p.length ≤ (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        have hp1 : p.length + 1 ≤ (p.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        omega)
    exact (core_snd_of hfold).of_eq fun _ => rfl
  exact (core_comp hp_fn hp_in).of_eq fun _ => by
    simp only [pIn, fstWord_pairWord, sndWord_pairWord]

private def nwGenLoopsW (x qU kU ℓU zW : Word) : Word :=
  sndWord ((List.range qU.length).foldl (fun st _ =>
    let c2U := fstWord st
    let out := sndWord st
    pairWord (true :: c2U) (out ++ nwLoopC1 x qU kU ℓU zW c2U))
    (pairWord [] []))

private theorem core_nwGenLoopsW {fx fq fk fℓ fzW : Word → Word}
    (hx : CorePolyTimeFn fx) (hq : CorePolyTimeFn fq) (hk : CorePolyTimeFn fk)
    (hℓ : CorePolyTimeFn fℓ) (hzW : CorePolyTimeFn fzW) :
    CorePolyTimeFn (fun u => nwGenLoopsW (fx u) (fq u) (fk u) (fℓ u) (fzW u)) := by
  let pIn : Word → Word := fun u =>
    pairWord (fx u) (pairWord (fq u) (pairWord (fk u) (pairWord (fℓ u) (fzW u))))
  have hp_in : CorePolyTimeFn pIn :=
    core_pair hx (core_pair hq (core_pair hk (core_pair hℓ hzW)))
  have hp_fn : CorePolyTimeFn (fun p =>
      nwGenLoopsW (fstWord p) (fstWord (sndWord p)) (fstWord (sndWord (sndWord p)))
        (fstWord (sndWord (sndWord (sndWord p))))
        (sndWord (sndWord (sndWord (sndWord p))))) := by
    have hx0 := core_fst
    have hqU := core_fst_of core_snd
    have hkU := core_fst_of (core_snd_of core_snd)
    have hℓU := core_fst_of (core_snd_of (core_snd_of core_snd))
    have hzW := core_snd_of (core_snd_of (core_snd_of core_snd))
    let stepFn : Word → Word → Word → Word := fun p _ st =>
      let qU := fstWord (sndWord p)
      let kU := fstWord (sndWord (sndWord p))
      let ℓU := fstWord (sndWord (sndWord (sndWord p)))
      let zW := sndWord (sndWord (sndWord (sndWord p)))
      pairWord (true :: fstWord st)
        (sndWord st ++ nwLoopC1 (fstWord p) qU kU ℓU zW (fstWord st))
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
      have hp := core_fst
      have hst := core_snd_of core_snd
      have hc1 := core_nwLoopC1 (core_comp hx0 hp) (core_comp hqU hp) (core_comp hkU hp)
        (core_comp hℓU hp) (core_comp hzW hp) (core_fst_of hst)
      exact (core_pair (core_consBit_of (core_fst_of hst) true)
        (core_append (core_snd_of hst) hc1)).of_eq fun _ => rfl
    let Inv : Word → Nat → Word → Prop := fun p k st =>
      ∃ c2U out, st = pairWord c2U out ∧ c2U.length ≤ k ∧ out.length ≤ k * p.length ^ 2 ∧ k ≤ p.length
    have hfold := core_boundedIndexFold hqU (core_pair (core_const []) (core_const []))
      hstep Inv 10 3
      (fun _ => ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
      (fun p k st hk ⟨c2U, out, hst, hc2, hout, _⟩ => by
        subst hst; dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
        have hq_le : (fstWord (sndWord p)).length ≤ p.length :=
          le_trans (fstWord_length_le _) (sndWord_length_le _)
        have hc1 := nwLoopC1_len (fstWord p) (fstWord (sndWord p))
          (fstWord (sndWord (sndWord p))) (fstWord (sndWord (sndWord (sndWord p))))
          (sndWord (sndWord (sndWord (sndWord p)))) c2U
        have hc1_le : (nwLoopC1 _ _ _ _ _ c2U).length ≤ p.length ^ 2 :=
          le_trans hc1 (Nat.pow_le_pow_left hq_le 2)
        have hadd : k * p.length ^ 2 + p.length ^ 2 = (k + 1) * p.length ^ 2 := by
          rw [Nat.add_mul, Nat.one_mul]
        refine ⟨true :: c2U, out ++ _, rfl, by simp; omega, ?_, by omega⟩
        rw [List.length_append]; omega)
      (fun p k st ⟨c2U, out, hst, hc2, hout, hk_le⟩ => by
        subst hst; simp only [pairWord_length]
        have hcb : k * p.length ^ 2 ≤ (p.length + 1) ^ 3 := by
          rw [show (p.length + 1) ^ 3 = (p.length + 1) * (p.length + 1) ^ 2 by ring]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        have hp1 : p.length + 1 ≤ (p.length + 1) ^ 3 :=
          Nat.le_self_pow (by decide : 3 ≠ 0) (p.length + 1)
        omega)
    exact (core_snd_of hfold).of_eq fun _ => rfl
  exact (core_comp hp_fn hp_in).of_eq fun _ => by
    simp only [pIn, fstWord_pairWord, sndWord_pairWord]

private theorem range_mul_eq_flatMap (a q : Nat) :
    List.range (a * q) = (List.range a).flatMap (fun u => (List.range q).map (fun v => u * q + v)) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_mul, List.range_add, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]

private theorem nwGenLoopsW_eq {q k : Nat} (hq : 0 < q) (x : Word)
    (hkl : k * enc0InputLen x.length ≤ q) (z : Fin (q ^ 2) → Bool) :
    let ℓ := enc0InputLen x.length
    nwGenLoopsW x (List.replicate q true) (List.replicate k true) (List.replicate ℓ true)
      (finVecToWord z) =
      finVecToWord (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z) := by
  intro ℓ
  let evalIdx := fun idxVal : Nat =>
    if hlt : idxVal < q ^ 3 then
      xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) (HardnessVsRandomnessNW.restrictBit
        (polyNWDesign q (k * ℓ) 2 hkl hq ⟨idxVal, hlt⟩) z))
    else false
  have hC0 : ∀ c₂ c₁ : Nat, c₂ < q → c₁ < q →
      nwLoopC0 x (List.replicate q true) (List.replicate k true) (List.replicate ℓ true)
        (finVecToWord z) (List.replicate c₂ true) (List.replicate c₁ true) =
        (List.range q).map (fun c₀ => evalIdx ((c₂ * q + c₁) * q + c₀)) := by
    intro c₂ c₁ hc2 hc1
    have hfold : ∀ m ≤ q,
        (List.range m).foldl (fun st _ =>
          pairWord (true :: fstWord st) (sndWord st ++ nwXorBlocksW x (List.replicate q true)
            (fstWord st) (List.replicate c₁ true) (List.replicate c₂ true)
            (List.replicate k true) (List.replicate ℓ true) (finVecToWord z)))
          (pairWord [] []) =
        pairWord (List.replicate m true)
          ((List.range m).map (fun c₀ => evalIdx ((c₂ * q + c₁) * q + c₀))) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih (Nat.le_of_succ_le hm), fstWord_pairWord, sndWord_pairWord, List.map_append,
            List.map_singleton]
          have hmlt : m < q := hm
          have hidx_lt : (c₂ * q + c₁) * q + m < q ^ 3 := by
            have h2 : c₂ * q + c₁ < q ^ 2 := by rw [Nat.pow_two]; nlinarith
            rw [show q ^ 3 = q ^ 2 * q by ring]; nlinarith
          have hxb := nwXorBlocksW_eq hq hmlt hc1 hc2 x hkl z
          dsimp only at hxb
          have hev : [xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := enc0InputLen x.length)
              (HardnessVsRandomnessNW.restrictBit
                (polyNWDesign q (k * enc0InputLen x.length) 2 hkl hq
                  ⟨(c₂ * q + c₁) * q + m, hidx_lt⟩) z))] =
              [evalIdx ((c₂ * q + c₁) * q + m)] := by
            dsimp only [evalIdx, ℓ]; rw [dite_eq_left_of_eq_true (eq_true hidx_lt)]
          rw [hxb, hev, ← List.replicate_succ]
    simpa [nwLoopC0, List.length_replicate] using congrArg sndWord (hfold q le_rfl)
  have hC1 : ∀ c₂ : Nat, c₂ < q →
      nwLoopC1 x (List.replicate q true) (List.replicate k true) (List.replicate ℓ true)
        (finVecToWord z) (List.replicate c₂ true) =
        (List.range q).flatMap (fun c₁ =>
          (List.range q).map (fun c₀ => evalIdx ((c₂ * q + c₁) * q + c₀))) := by
    intro c₂ hc2
    have hfold : ∀ m ≤ q,
        (List.range m).foldl (fun st _ =>
          pairWord (true :: fstWord st) (sndWord st ++ nwLoopC0 x (List.replicate q true)
            (List.replicate k true) (List.replicate ℓ true) (finVecToWord z)
            (List.replicate c₂ true) (fstWord st)))
          (pairWord [] []) =
        pairWord (List.replicate m true)
          ((List.range m).flatMap (fun c₁ =>
            (List.range q).map (fun c₀ => evalIdx ((c₂ * q + c₁) * q + c₀)))) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih (Nat.le_of_succ_le hm), fstWord_pairWord, sndWord_pairWord,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hC0 c₂ m hc2 hm, ← List.replicate_succ]
    simpa [nwLoopC1, List.length_replicate] using congrArg sndWord (hfold q le_rfl)
  have hC2 : ∀ m ≤ q,
      (List.range m).foldl (fun st _ =>
        pairWord (true :: fstWord st) (sndWord st ++ nwLoopC1 x (List.replicate q true)
          (List.replicate k true) (List.replicate ℓ true) (finVecToWord z) (fstWord st)))
        (pairWord [] []) =
      pairWord (List.replicate m true)
        ((List.range m).flatMap (fun c₂ =>
          (List.range q).flatMap (fun c₁ =>
            (List.range q).map (fun c₀ => evalIdx ((c₂ * q + c₁) * q + c₀))))) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm), fstWord_pairWord, sndWord_pairWord,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hC1 m hm, ← List.replicate_succ]
  have hflat : (List.range q).flatMap (fun c₂ => (List.range q).flatMap (fun c₁ =>
      (List.range q).map (fun c₀ => evalIdx ((c₂ * q + c₁) * q + c₀)))) =
      (List.range (q ^ 3)).map evalIdx := by
    rw [show q ^ 3 = (q * q) * q by ring, range_mul_eq_flatMap (q * q) q,
      range_mul_eq_flatMap q q]
    simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map,
      Function.comp_def]
  have hfin : (List.range (q ^ 3)).map evalIdx =
      finVecToWord (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z) := by
    apply List.ext_getElem
    · simp [finVecToWord]
    · intro i hi1 _
      have hi : i < q ^ 3 := by simp at hi1; exact hi1
      simp only [finVecToWord, nwGen, List.getElem_map, List.getElem_range, List.getElem_finRange]
      simp only [evalIdx, Fin.cast_mk]
      rw [dite_eq_left_of_eq_true (eq_true hi)]
  simpa [nwGenLoopsW, List.length_replicate, hflat, hfin] using congrArg sndWord (hC2 q le_rfl)

/-- Constructive `BMPolyTimeFn` Nisan–Wigderson XOR-amplified Reed–Solomon/Hadamard evaluator
mapping `pairWord x (pairWord qU (pairWord kU zW))` to `NW_{S, XOR_k(Enc₀(x))}(z)`. -/
def nwAmpCoreW (inp : Word) : Word :=
  let x := fstWord inp
  let rest := sndWord inp
  let qU := fstWord rest
  let kU := fstWord (sndWord rest)
  let zW := sndWord (sndWord rest)
  let wU := sndWord (twoPowAndBitWidthW (rsPrimeW (List.replicate x.length true)))
  let ℓU := wU ++ wU
  nwGenLoopsW x qU kU ℓU zW

/-- `nwAmpCoreW` belongs to `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_nwAmpCoreW : BMPolyTimeFn nwAmpCoreW := by
  apply (corePolyTimeFn_iff_bmPolyTimeFn nwAmpCoreW).mp
  have hx := core_fst
  have hqU := core_fst_of core_snd
  have hkU := core_fst_of (core_snd_of core_snd)
  have hzW := core_snd_of (core_snd_of core_snd)
  have hwU := core_snd_of (core_twoPowAndBitWidthW
    (core_rsPrimeW (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hx)))
  have hℓU := core_append hwU hwU
  exact (core_nwGenLoopsW hx hqU hkU hℓU hzW).of_eq fun _ => rfl

/-- Exact evaluation theorem for `nwAmpCoreW`. -/
theorem nwAmpCoreW_eq {q k : Nat} (hq : 0 < q) (x : Word)
    (hkl : k * enc0InputLen x.length ≤ q) (z : Fin (q ^ 2) → Bool) :
    nwAmpCoreW (pairWord x (pairWord (List.replicate q true)
      (pairWord (List.replicate k true) (finVecToWord z)))) =
      finVecToWord (nwGen (polyNWDesign q (k * enc0InputLen x.length) 2 hkl hq)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := enc0InputLen x.length) v)) z) := by
  dsimp only [nwAmpCoreW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, rsPrimeW_eq_replicate, List.length_replicate,
    twoPowAndBitWidthW_eq (by simp; have := rsPrime_ge_nine x.length; omega),
    sndWord_pairWord, List.length_replicate, ← List.replicate_add]
  have hℓ2 : bitWidth (rsPrime x.length) + bitWidth (rsPrime x.length) = enc0InputLen x.length := by
    dsimp only [enc0InputLen]; omega
  rw [hℓ2]
  exact nwGenLoopsW_eq hq x hkl z

private noncomputable def nwAmpConst : Nat :=
  Classical.choose (hasBMKtBound_comp_bmPoly bmPolyTimeFn_nwAmpCoreW)

private theorem nwAmpConst_spec (x z : Word) (s : Nat) (hx : HasBMKtBound x s) :
    HasBMKtBound (nwAmpCoreW (pairWord x z))
      (z.length + nwAmpConst * (s + bitWidth (z.length + 2) + 1)) :=
  Classical.choose_spec (hasBMKtBound_comp_bmPoly bmPolyTimeFn_nwAmpCoreW) x z s hx

/-- Explicit base size parameter `N(n, s)` for choosing the NW prime field `q = rsPrime (nwAmpN n s)`. -/
noncomputable def nwAmpN (n s : Nat) : Nat :=
  nwAmpConst * s + (264 * enc0InputLen n + 10) ^ 2 + 100 * nwAmpConst + 1000

/-- Prime field order `q = rsPrime (nwAmpN n s)` for Hirahara's non-black-box NW generator. -/
noncomputable def nwAmpPrime (n s : Nat) : Nat :=
  rsPrime (nwAmpN n s)

/-- XOR repetition count `k = 66 * (bitWidth q + 6)` giving `k * ℓ ≤ q` and `(31/32)^k < 1/(32 * q^3)`. -/
noncomputable def nwAmpK (n s : Nat) : Nat :=
  66 * (bitWidth (nwAmpPrime n s) + 6)

private theorem bitWidth_sq_le_add_36 (q : Nat) : bitWidth q ^ 2 ≤ q + 36 := by
  have hpow : ∀ m : Nat, 7 ≤ m → m ^ 2 ≤ 2 ^ (m - 1) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have hk3 : 2 * k + 1 ≤ k ^ 2 := by rw [Nat.pow_two]; nlinarith
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ 2 (k - 1)]
        rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]
        omega
  by_cases hm : bitWidth q ≤ 6
  · have : bitWidth q ^ 2 ≤ 36 := by nlinarith
    omega
  · have hm7 : 7 ≤ bitWidth q := by omega
    have h1 := hpow (bitWidth q) hm7
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp [bitWidth] at hm
      | succ _ => exact Nat.succ_pos _
    have h2 := UniversalMachineNKt.two_pow_log2_le q hq1
    have hbw : bitWidth q - 1 = Nat.log2 q := by dsimp only [bitWidth]; omega
    rw [hbw] at h1
    omega

/-- `nwAmpK n s * enc0InputLen n < nwAmpPrime n s` holds for all `n, s`. -/
theorem nwAmpK_mul_le (n s : Nat) :
    nwAmpK n s * enc0InputLen n ≤ nwAmpPrime n s := by
  let q := nwAmpPrime n s
  let ℓ := enc0InputLen n
  let N := nwAmpN n s
  have hspec := rsPrime_spec N
  change Nat.Prime q ∧ 8 * (N + 1) < q ∧ q ≤ 16 * (N + 1) at hspec
  have hbw_sq := bitWidth_sq_le_add_36 q
  have h2ab : 2 * bitWidth q * (264 * ℓ) ≤ bitWidth q ^ 2 + (264 * ℓ) ^ 2 := by
    nlinarith [sq_nonneg ((bitWidth q : Int) - 264 * ℓ)]
  have hN_ge : (264 * ℓ) ^ 2 + 3168 * ℓ + 36 ≤ N := by
    dsimp only [N, nwAmpN, ℓ]
    have hexp : (264 * enc0InputLen n + 10) ^ 2 =
        (264 * enc0InputLen n) ^ 2 + 5280 * enc0InputLen n + 100 := by ring
    omega
  have h8 : 8 * (nwAmpK n s * ℓ) ≤ q + N := by
    have hkl : 8 * (nwAmpK n s * ℓ) = 2 * bitWidth q * (264 * ℓ) + 3168 * ℓ := by
      dsimp only [nwAmpK]; ring
    omega
  have hqN : N < q := by dsimp only [q, N]; omega
  change nwAmpK n s * ℓ ≤ q
  dsimp only [q] at h8 ⊢
  omega

/-- **Hirahara NW Generator `bmKt` Compression Theorem (`hasBMKtBound_nwGen_of_hasBMKtBound`):**
Whenever `HasBMKtBound x s` (`|x| = n`), every output of `NW_{S, XOR_k(Enc₀(x))}(z)` has
`bmKt` complexity at most `m_out / 4` where `m_out = (nwAmpPrime n s) ^ 3`. -/
theorem hasBMKtBound_nwGen_of_hasBMKtBound {n s : Nat} {x : Word} (hx : x.length = n)
    (hkt : HasBMKtBound x s) (z : Fin ((nwAmpPrime n s) ^ 2) → Bool) :
    let q := nwAmpPrime n s
    let k := nwAmpK n s
    let ℓ := enc0InputLen x.length
    let hq := (rsPrime_spec (nwAmpN n s)).1
    let hkl : k * ℓ ≤ q := by dsimp only [k, ℓ, q]; rw [hx]; exact nwAmpK_mul_le n s
    HasBMKtBound
      (finVecToWord (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq.pos)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z))
      (q ^ 3 / 4) := by
  intro q k ℓ hq hkl
  let zAux := pairWord (List.replicate q true) (pairWord (List.replicate k true) (finVecToWord z))
  have heq := nwAmpCoreW_eq hq.pos x hkl z
  have hcomp := nwAmpConst_spec x zAux s hkt
  have heq' : nwAmpCoreW (pairWord x zAux) =
      finVecToWord (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq.pos)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z) := by
    dsimp only [q, ℓ] at heq ⊢
    exact heq
  rw [← heq']
  refine UniversalMachineNKt.hasBMKtBound_mono ?_ hcomp
  have hspec := rsPrime_spec (nwAmpN n s)
  change Nat.Prime q ∧ 8 * (nwAmpN n s + 1) < q ∧ q ≤ 16 * (nwAmpN n s + 1) at hspec
  have hq_ge : 8000 < q := by
    have : 1000 ≤ nwAmpN n s := by dsimp only [nwAmpN]; omega
    omega
  have hk_le_q : k ≤ q := by
    have hℓ_pos : 1 ≤ ℓ := by dsimp only [ℓ, enc0InputLen, bitWidth]; omega
    exact le_trans (Nat.le_mul_of_pos_right k hℓ_pos) hkl
  have hz_len : zAux.length ≤ q ^ 2 + 4 * q + 2 := by
    have hzf : (finVecToWord z).length = q ^ 2 := finVecToWord_length z
    simp only [zAux, pairWord_length, List.length_replicate, hzf]
    omega
  have hbw_z : bitWidth (zAux.length + 2) ≤ 2 * q + 4 := by
    have hle1 : zAux.length + 2 ≤ q ^ 2 + 4 * q + 4 := by omega
    have hle2 : q ^ 2 + 4 * q + 4 ≤ 4 * q ^ 2 := by
      have : 4 * q + 4 ≤ 3 * q ^ 2 := by rw [Nat.pow_two]; nlinarith
      omega
    have hlt_q : q < 2 ^ bitWidth q := lt_two_pow_bitWidth q
    have hlt_sq : 4 * q ^ 2 < 2 ^ (2 * bitWidth q + 2) := by
      have hsq : q ^ 2 < (2 ^ bitWidth q) ^ 2 := Nat.pow_lt_pow_left hlt_q (by decide : 2 ≠ 0)
      rw [Nat.pow_add, Nat.mul_comm 2 (bitWidth q), Nat.pow_mul]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]; nlinarith
    have hbw_le : bitWidth (zAux.length + 2) ≤ 2 * bitWidth q + 2 := by
      have hlt_pow : zAux.length + 2 < 2 ^ ((2 * bitWidth q + 1) + 1) := by
        rw [show (2 * bitWidth q + 1) + 1 = 2 * bitWidth q + 2 by omega]
        exact lt_of_le_of_lt (le_trans hle1 hle2) hlt_sq
      have hlog := UniversalMachineNKt.log2_le_of_lt_two_pow (zAux.length + 2)
        (2 * bitWidth q + 1) hlt_pow
      dsimp only [bitWidth] at hlog ⊢
      omega
    have hbw_q := UniversalMachineNKt.bitWidth_le_succ q
    omega
  have hc_s : nwAmpConst * s < q := by
    have : nwAmpConst * s ≤ nwAmpN n s := by dsimp only [nwAmpN]; omega
    omega
  have hc_800 : 800 * nwAmpConst < q := by
    have : 100 * nwAmpConst ≤ nwAmpN n s := by dsimp only [nwAmpN]; omega
    omega
  have hterm1 : nwAmpConst * (2 * q + 5) ≤ 3 * q ^ 2 := by
    have h1 : 800 * (nwAmpConst * (2 * q + 5)) = (800 * nwAmpConst) * (2 * q + 5) := by ring
    have h2 : (800 * nwAmpConst) * (2 * q + 5) ≤ q * (2 * q + 5) :=
      Nat.mul_le_mul_right _ (le_of_lt hc_800)
    have h3 : q * (2 * q + 5) ≤ 800 * (3 * q ^ 2) := by
      rw [Nat.pow_two]; nlinarith
    omega
  have hmul_c : nwAmpConst * (s + bitWidth (zAux.length + 2) + 1) ≤ q + 3 * q ^ 2 := by
    calc nwAmpConst * (s + bitWidth (zAux.length + 2) + 1)
        = nwAmpConst * s + nwAmpConst * (bitWidth (zAux.length + 2) + 1) := by ring
      _ ≤ nwAmpConst * s + nwAmpConst * (2 * q + 5) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ ≤ q + 3 * q ^ 2 := by omega
  have htot : zAux.length + nwAmpConst * (s + bitWidth (zAux.length + 2) + 1) ≤ 5 * q ^ 2 := by
    have hq_sq : 5 * q + 2 ≤ q ^ 2 := by rw [Nat.pow_two]; nlinarith
    omega
  have hdiv : 4 * (5 * q ^ 2) ≤ q ^ 3 := by
    have h20 : 20 ≤ q := by omega
    calc 4 * (5 * q ^ 2) = 20 * q ^ 2 := by ring
      _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ h20
      _ = q ^ 3 := by ring
  omega

/-! ## Section 4: Uniform Counting, Hirahara's Non-Black-Box `prBPP` Reduction & Pessiland Exclusion -/

private theorem binaryMachine_evaluate_mono {p : BinaryMachine.Program} {x : Word} {t₁ t₂ : Nat}
    {b : Bool} (hle : t₁ ≤ t₂) (h : BinaryMachine.evaluate p x t₁ = some b) :
    BinaryMachine.evaluate p x t₂ = some b := by
  obtain ⟨t, ht, final, he, ho⟩ := (BinaryMachine.evaluate_spec p x t₁ b).mp h
  exact (BinaryMachine.evaluate_spec p x t₂ b).mpr ⟨t, le_trans ht hle, final, he, ho⟩

private theorem wordsOfLen_take_filter (a b : Nat) (P : Word → Bool) :
    ((wordsOfLen (a + b)).filter fun w => P (w.take a)).length =
      2 ^ b * ((wordsOfLen a).filter P).length := by
  rw [PNP.ImpagliazzoFiveWorldsCore.count_wordsOfLen_add]
  dsimp only [PNP.ImpagliazzoFiveWorldsCore.countPairs]
  have hmap : ∀ xs : List Word, (∀ u ∈ xs, u.length = a) →
      (xs.map fun u => ((wordsOfLen b).filter fun v => P ((u ++ v).take a)).length).sum =
        2 ^ b * (xs.filter P).length := by
    intro xs hlen
    induction xs with
    | nil => simp
    | cons u us ih =>
        have hu : u.length = a := hlen u List.mem_cons_self
        have htake : ∀ v : Word, (u ++ v).take a = u := fun v => List.take_left' hu
        have ih' := ih fun x hx => hlen x (List.mem_cons_of_mem u hx)
        simp only [List.map_cons, List.sum_cons, htake]
        cases hPu : P u
        · simp [hPu, ih']
        · have hft : (wordsOfLen b).filter (fun _ => true) = wordsOfLen b :=
            List.filter_eq_self.mpr fun _ _ => rfl
          simp only [List.filter_cons, hPu, ↓reduceIte, List.length_cons, hft,
            wordsOfLen_length, ih']
          ring
  exact hmap (wordsOfLen a) fun u hu => (mem_wordsOfLen_iff a u).mp hu

private theorem bitWidth_rsPrime_le (n : Nat) : bitWidth (rsPrime n) ≤ bitWidth n + 5 := by
  have hspec := (rsPrime_spec n).2.2
  have hlt_n : n < 2 ^ bitWidth n := lt_two_pow_bitWidth n
  have hp : 1 ≤ 2 ^ bitWidth n := Nat.one_le_two_pow
  have h16 : 16 * (n + 1) < 2 ^ (bitWidth n + 5) := by
    rw [Nat.pow_add]; have h25 : 2 ^ 5 = 32 := by decide
    omega
  have hl := UniversalMachineNKt.log2_le_of_lt_two_pow (rsPrime n) (bitWidth n + 4) (by
    rw [show bitWidth n + 4 + 1 = bitWidth n + 5 by omega]
    exact lt_of_le_of_lt hspec h16)
  unfold bitWidth at hl ⊢
  omega

private theorem hasBMKtBound_replicate_unary :
    ∃ cU : Nat, ∀ n : Nat,
      HasBMKtBound (List.replicate n true) (cU * (bitWidth n + 1)) := by
  obtain ⟨wFst⟩ := (corePolyTimeFn_iff_bmPolyTimeFn fstWord).mp core_fst
  let U := expandPrefixBlock.chainProgram wFst.prog
  let D := wFst.deg + 3
  let C := 10000 + wFst.coeff * 5 ^ wFst.deg + 2
  let cU := (encodeBM U).length + D + bitWidth C + 40
  refine ⟨cU, fun n => ?_⟩
  let d := UniversalMachineNKt.encodeNatPF n
  let tTail := wFst.coeff * ((pairWord (List.replicate n true) []).length + 1) ^ wFst.deg
  let tSim := 16 * (7 * n + (5 * n + 11) * bitWidth n + 10) *
    (2 * n + 3 * bitWidth n + 13) + tTail
  have htail : HeytingFPBinaryBridge.evalTransducer wFst.prog
      (pairWord (List.replicate n true) []) tTail = some (List.replicate n true) := by
    simpa [tTail] using wFst.spec (pairWord (List.replicate n true) [])
  have hev : HeytingFPBinaryBridge.evalTransducer U d tSim = some (List.replicate n true) := by
    simpa [d, tSim] using
      expandPrefixBlock_chain_evalTransducer wFst.prog n [] (List.replicate n true) tTail htail
  rw [evalTransducer_eq_runBMOutput] at hev
  have hkt := UniversalMachineNKt.bm_univ_invariance U d (List.replicate n true) tSim hev
  refine UniversalMachineNKt.hasBMKtBound_mono ?_ hkt
  have hbw_n : bitWidth n ≤ n + 1 := UniversalMachineNKt.bitWidth_le_succ n
  have hn1 : n + 1 ≤ 2 ^ bitWidth n := Nat.succ_le_of_lt (lt_two_pow_bitWidth n)
  have hpair_le : (pairWord (List.replicate n true) []).length + 1 ≤ 5 * (n + 1) := by
    rw [pairWord_length, List.length_replicate, List.length_nil]
    omega
  have ht1 : 16 * (7 * n + (5 * n + 11) * bitWidth n + 10) *
      (2 * n + 3 * bitWidth n + 13) ≤ 10000 * (n + 1) ^ 3 := by
    have hsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (n + 1)
    have ha : 7 * n + (5 * n + 11) * bitWidth n + 10 ≤ 28 * (n + 1) ^ 2 := by
      have hm : (5 * n + 11) * bitWidth n ≤ 11 * (n + 1) * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_assoc 11] at hm
      rw [Nat.pow_two] at hsq ⊢; omega
    have hb : 2 * n + 3 * bitWidth n + 13 ≤ 18 * (n + 1) := by omega
    have hmul : 16 * (7 * n + (5 * n + 11) * bitWidth n + 10) * (2 * n + 3 * bitWidth n + 13) ≤
        16 * (28 * (n + 1) ^ 2) * (18 * (n + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 ha) hb
    have hcube : 16 * (28 * (n + 1) ^ 2) * (18 * (n + 1)) = 8064 * (n + 1) ^ 3 := by ring
    have hpos3 : 0 ≤ (n + 1) ^ 3 := Nat.zero_le _
    omega
  have ht2 : tTail ≤ wFst.coeff * 5 ^ wFst.deg * (n + 1) ^ wFst.deg := by
    dsimp only [tTail]
    have hp := Nat.pow_le_pow_left hpair_le wFst.deg
    rw [Nat.mul_pow] at hp
    calc wFst.coeff * ((pairWord (List.replicate n true) []).length + 1) ^ wFst.deg
        ≤ wFst.coeff * (5 ^ wFst.deg * (n + 1) ^ wFst.deg) := Nat.mul_le_mul_left _ hp
      _ = wFst.coeff * 5 ^ wFst.deg * (n + 1) ^ wFst.deg := by ring
  have hn_d1 : (n + 1) ^ 3 ≤ (n + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [D]; omega)
  have hn_d2 : (n + 1) ^ wFst.deg ≤ (n + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [D]; omega)
  have htsim_le : tSim + 1 ≤ C * (n + 1) ^ D := by
    have hp1 : 10000 * (n + 1) ^ 3 ≤ 10000 * (n + 1) ^ D := Nat.mul_le_mul_left _ hn_d1
    have hp2 : wFst.coeff * 5 ^ wFst.deg * (n + 1) ^ wFst.deg ≤
        (wFst.coeff * 5 ^ wFst.deg) * (n + 1) ^ D := Nat.mul_le_mul_left _ hn_d2
    have hp3 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [tSim, C]
    have hsum : 16 * (7 * n + (5 * n + 11) * bitWidth n + 10) * (2 * n + 3 * bitWidth n + 13) +
        tTail + 1 ≤ 10000 * (n + 1) ^ D + wFst.coeff * 5 ^ wFst.deg * (n + 1) ^ D +
          2 * (n + 1) ^ D := by omega
    have hring : 10000 * (n + 1) ^ D + wFst.coeff * 5 ^ wFst.deg * (n + 1) ^ D + 2 * (n + 1) ^ D =
        (10000 + wFst.coeff * 5 ^ wFst.deg + 2) * (n + 1) ^ D := by ring
    omega
  have hC_lt : C < 2 ^ bitWidth C := lt_two_pow_bitWidth C
  have hpow_n : (n + 1) ^ D ≤ 2 ^ (D * bitWidth n) := by
    calc (n + 1) ^ D ≤ (2 ^ bitWidth n) ^ D := Nat.pow_le_pow_left hn1 D
      _ = 2 ^ (bitWidth n * D) := (Nat.pow_mul 2 _ D).symm
      _ = 2 ^ (D * bitWidth n) := by rw [Nat.mul_comm]
  have hlog_tsim : Nat.log2 (tSim + 1) ≤ bitWidth C + D * bitWidth n := by
    have hlt : tSim + 1 < 2 ^ (bitWidth C + D * bitWidth n) := by
      have hp := Nat.one_le_pow (D * bitWidth n) 2 (by decide)
      calc tSim + 1 ≤ C * (n + 1) ^ D := htsim_le
        _ ≤ C * 2 ^ (D * bitWidth n) := Nat.mul_le_mul_left _ hpow_n
        _ < 2 ^ bitWidth C * 2 ^ (D * bitWidth n) := Nat.mul_lt_mul_of_pos_right hC_lt hp
        _ = 2 ^ (bitWidth C + D * bitWidth n) := (Nat.pow_add ..).symm
    have hlt1 : tSim + 1 < 2 ^ (bitWidth C + D * bitWidth n + 1) :=
      lt_trans hlt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    exact UniversalMachineNKt.log2_le_of_lt_two_pow (tSim + 1) (bitWidth C + D * bitWidth n) hlt1
  have hlog_d : Nat.log2 d.length ≤ d.length := by
    have hb := UniversalMachineNKt.bitWidth_le_succ d.length
    dsimp only [bitWidth] at hb; omega
  have hd_len : d.length = 2 * bitWidth n + 1 := UniversalMachineNKt.encodeNatPF_length n
  have hmul : D * bitWidth n ≤ D * (bitWidth n + 1) := Nat.mul_le_mul_left D (Nat.le_succ _)
  dsimp only [cU]
  nlinarith

private def unaryMulW (a b : Word) : Word :=
  (List.range a.length).foldl (fun acc _ => acc ++ b) []

private theorem unaryMulW_length (a b : Word) :
    (unaryMulW a b).length = a.length * b.length := by
  dsimp only [unaryMulW]
  have hgen : ∀ (m : Nat) (st : Word),
      ((List.range m).foldl (fun acc _ => acc ++ b) st).length = st.length + m * b.length := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro st
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.length_append, ih, Nat.succ_mul]
        omega
  have hres := hgen a.length []
  simp only [List.length_nil, Nat.zero_add] at hres
  exact hres

private theorem unaryMulW_eq_replicate (a b : Nat) :
    unaryMulW (List.replicate a true) (List.replicate b true) = List.replicate (a * b) true := by
  dsimp only [unaryMulW]; rw [List.length_replicate]
  have hgen : ∀ m : Nat,
      (List.range m).foldl (fun acc _ => acc ++ List.replicate b true) [] =
        List.replicate (m * b) true := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          ← List.replicate_add, Nat.succ_mul]
  exact hgen a

private theorem core_unaryMulW {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => unaryMulW (fa u) (fb u)) := by
  let pIn : Word → Word := fun u => pairWord (fa u) (fb u)
  have hp_in : CorePolyTimeFn pIn := core_pair ha hb
  have hp_fn : CorePolyTimeFn (fun p => unaryMulW (fstWord p) (sndWord p)) := by
    let stepFn : Word → Word → Word → Word := fun p _ st => st ++ sndWord p
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
      (core_append (core_snd_of core_snd) (core_snd_of core_fst)).of_eq fun _ => rfl
    let Inv : Word → Nat → Word → Prop := fun p k st => st.length ≤ k * p.length ∧ k ≤ p.length
    have hfold := core_boundedIndexFold core_fst (core_const []) hstep Inv 10 2
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun p k st hk ⟨hs, _⟩ => by
        dsimp only [stepFn]
        have hf_le : (fstWord p).length ≤ p.length := fstWord_length_le p
        have hb_le : (sndWord p).length ≤ p.length := sndWord_length_le p
        have hadd : k * p.length + p.length = (k + 1) * p.length := by rw [Nat.add_mul, Nat.one_mul]
        refine ⟨?_, by omega⟩
        rw [List.length_append]; omega)
      (fun p k st ⟨hs, hk_le⟩ => by
        have hsq : k * p.length ≤ (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        have hm : (p.length + 1) ^ 2 ≤ 10 * (p.length + 1) ^ 2 := by nlinarith
        omega)
    exact hfold.of_eq fun _ => rfl
  exact (core_comp hp_fn hp_in).of_eq fun _ => by
    simp only [pIn, fstWord_pairWord, sndWord_pairWord]

private def nwAmpNW (nwC : Nat) (sU x : Word) : Word :=
  let wU := sndWord (twoPowAndBitWidthW (rsPrimeW (List.replicate x.length true)))
  let ℓU := wU ++ wU
  let tU := unaryMulW (List.replicate 264 true) ℓU ++ List.replicate 10 true
  let sqU := unaryMulW tU tU
  let csU := unaryMulW (List.replicate nwC true) (List.replicate sU.length true)
  csU ++ sqU ++ List.replicate (100 * nwC + 1000) true

private theorem nwAmpNW_eq (s : Nat) (x : Word) :
    nwAmpNW nwAmpConst (List.replicate s true) x =
      List.replicate (nwAmpN x.length s) true := by
  dsimp only [nwAmpNW, nwAmpN]
  have hxlen : (List.replicate x.length true).length = x.length := List.length_replicate
  have hge9 : 1 ≤ (rsPrimeW (List.replicate x.length true)).length := by
    rw [rsPrimeW_eq_replicate, List.length_replicate, hxlen]
    have := rsPrime_ge_nine x.length; omega
  have hw := twoPowAndBitWidthW_eq hge9
  simp only [rsPrimeW_eq_replicate, List.length_replicate] at hw ⊢
  rw [hw, sndWord_pairWord, ← List.replicate_add]
  have hℓ : bitWidth (rsPrime x.length) + bitWidth (rsPrime x.length) = enc0InputLen x.length := by
    dsimp only [enc0InputLen]; omega
  rw [hℓ]
  rw [unaryMulW_eq_replicate, unaryMulW_eq_replicate, ← List.replicate_add, unaryMulW_eq_replicate,
    ← List.replicate_add, ← List.replicate_add]
  apply congrArg (fun m => List.replicate m true)
  set encLen := enc0InputLen x.length
  ring

private theorem core_nwAmpNW (nwC : Nat) {fs fx : Word → Word}
    (hs : CorePolyTimeFn fs) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => nwAmpNW nwC (fs u) (fx u)) := by
  have hwU := core_snd_of (core_twoPowAndBitWidthW
    (core_rsPrimeW (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hx)))
  have hℓU := core_append hwU hwU
  have htU := core_append (core_unaryMulW (core_const (List.replicate 264 true)) hℓU)
    (core_const (List.replicate 10 true))
  have hsqU := core_unaryMulW htU htU
  have hcsU := core_unaryMulW (core_const (List.replicate nwC true))
    (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hs)
  exact (core_append (core_append hcsU hsqU)
    (core_const (List.replicate (100 * nwC + 1000) true))).of_eq fun _ => rfl

private def nwDecideCoreW (nwC : Nat) (solve : Word → Word) (pkt : Word) : Word :=
  let sU := fstWord pkt
  let xr := sndWord pkt
  let x := fstWord xr
  let r := sndWord xr
  let nAmpU := nwAmpNW nwC sU x
  let qU := rsPrimeW nAmpU
  let bwQ := sndWord (twoPowAndBitWidthW qU)
  let kU := unaryMulW (List.replicate 66 true) (bwQ ++ List.replicate 6 true)
  let qSqU := unaryMulW qU qU
  let zW := takeUnary qSqU r
  let y := nwAmpCoreW (pairWord x (pairWord qU (pairWord kU zW)))
  let ans := solve (pairWord (List.replicate 64 true) y)
  [!(ans == [true, false])]

private theorem core_nwDecideCoreW (nwC : Nat) {solve : Word → Word}
    (hs : CorePolyTimeFn solve) :
    CorePolyTimeFn (nwDecideCoreW nwC solve) := by
  have hsU := core_fst
  have hxr := core_snd
  have hx := core_fst_of hxr
  have hr := core_snd_of hxr
  have hnAmp := core_nwAmpNW nwC hsU hx
  have hqU := core_rsPrimeW hnAmp
  have hbwQ := core_snd_of (core_twoPowAndBitWidthW hqU)
  have hkU := core_unaryMulW (core_const (List.replicate 66 true))
    (core_append hbwQ (core_const (List.replicate 6 true)))
  have hqSqU := core_unaryMulW hqU hqU
  have hzW := core_takeUnary hqSqU hr
  have hampCore := (corePolyTimeFn_iff_bmPolyTimeFn nwAmpCoreW).mpr bmPolyTimeFn_nwAmpCoreW
  have hy := core_comp hampCore (core_pair hx (core_pair hqU (core_pair hkU hzW)))
  have hans := core_comp hs (core_pair (core_const (List.replicate 64 true)) hy)
  have hcond := core_eq hans (core_const [true, false])
  exact (core_iteBool hcond (core_const [false]) (core_const [true])).of_eq fun inp => by
    dsimp only [nwDecideCoreW]
    cases (solve (pairWord (List.replicate 64 true) (nwAmpCoreW _)) == [true, false]) <;> rfl

private theorem nwDecideCoreW_eq (solve : Word → Word) {n s : Nat} {x r : Word}
    (hx : x.length = n) (hr : (nwAmpPrime n s) ^ 2 ≤ r.length) :
    let q := nwAmpPrime n s
    let k := nwAmpK n s
    let ℓ := enc0InputLen x.length
    let hq := (rsPrime_spec (nwAmpN n s)).1
    let hkl : k * ℓ ≤ q := by dsimp only [k, ℓ, q]; rw [hx]; exact nwAmpK_mul_le n s
    let z : Fin (q ^ 2) → Bool := HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2))
    let y := finVecToWord (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq.pos)
      (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z)
    nwDecideCoreW nwAmpConst solve (pairWord (List.replicate s true) (pairWord x r)) =
      [!(solve (pairWord (List.replicate 64 true) y) == [true, false])] := by
  intro q k ℓ hq hkl z y
  dsimp only [nwDecideCoreW]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  rw [nwAmpNW_eq, hx, rsPrimeW_eq_replicate, List.length_replicate]
  have hq_pos : 0 < q := hq.pos
  have hq1 : 1 ≤ (List.replicate q true).length := by rw [List.length_replicate]; exact hq_pos
  have htp : twoPowAndBitWidthW (List.replicate q true) =
      pairWord (List.replicate (2 ^ bitWidth q) true) (List.replicate (bitWidth q) true) := by
    simpa [List.length_replicate] using twoPowAndBitWidthW_eq hq1
  rw [show rsPrime (nwAmpN n s) = q from rfl, htp, sndWord_pairWord, ← List.replicate_add,
    unaryMulW_eq_replicate]
  have hk_eq : 66 * (bitWidth q + 6) = k := rfl
  rw [hk_eq, unaryMulW_eq_replicate, takeUnary_eq, List.length_replicate]
  have htake_len : (r.take (q ^ 2)).length = q ^ 2 :=
    List.length_take_of_le hr
  have hz_eq : r.take (q ^ 2) = finVecToWord z :=
    (HardnessVsRandomnessNW.finVecToWord_wordToFinVec htake_len).symm
  rw [← Nat.pow_two, hz_eq, nwAmpCoreW_eq hq_pos x hkl z]

/-- **Uniform Counting Bound for Errorless `AvgP` `GapBMKt` Solvers (`uniform_acceptCount_gapBMKt_le`):**
for every length `m ≥ 14`, at most a `1 / 32` fraction of uniform `m`-bit strings `y` can
avoid `solve (1^64, y) = some false`, combining `< 2^{m/2+1} ≤ 2^m / 64` low-complexity
strings (`bmKtCoveredWords`) with `≤ 2^m / 64` abstentions (`none`). -/
theorem uniform_acceptCount_gapBMKt_le {solve : Word → Word}
    (hsolve : IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve)
    {m : Nat} (hm : 14 ≤ m) :
    32 * ((wordsOfLen m).filter fun y =>
      !(solve (pairWord (List.replicate 64 true) y) == [true, false])).length ≤ 2 ^ m := by
  let accW : Word := List.replicate 64 true
  let P_true : Word → Bool := fun y => decide (decodeOptBool (solve (pairWord accW y)) = some true)
  let P_none : Word → Bool := fun y => decide (decodeOptBool (solve (pairWord accW y)) = none)
  let P_nf : Word → Bool := fun y => !(solve (pairWord accW y) == [true, false])
  have hsub : ((wordsOfLen m).filter P_nf).length ≤
      ((wordsOfLen m).filter P_true).length + ((wordsOfLen m).filter P_none).length := by
    have hgen : ∀ L : List Word,
        (L.filter P_nf).length ≤ (L.filter P_true).length + (L.filter P_none).length := by
      intro L; induction L with
      | nil => simp
      | cons w ws ih =>
          simp only [List.filter_cons]
          by_cases hnf : P_nf w = true
          · have hor : P_true w = true ∨ P_none w = true := by
              dsimp only [P_nf, P_true, P_none] at hnf ⊢
              cases hw : solve (pairWord accW w) with
              | nil => right; simp [decodeOptBool]
              | cons b bs =>
                  cases b with
                  | false => right; simp [decodeOptBool]
                  | true =>
                      cases bs with
                      | nil => right; simp [decodeOptBool]
                      | cons b2 bs2 =>
                          cases bs2 with
                          | cons _ _ => right; simp [decodeOptBool]
                          | nil =>
                              cases b2 with
                              | false => simp [hw] at hnf
                              | true => left; simp [decodeOptBool]
            rcases hor with ht | hn
            · simp only [hnf, ht, ↓reduceIte, List.length_cons]
              cases P_none w <;> simp <;> omega
            · simp only [hnf, hn, ↓reduceIte, List.length_cons]
              cases P_true w <;> simp <;> omega
          · have hnf_f : P_nf w = false := Bool.eq_false_iff.mpr hnf
            simp only [hnf_f, Bool.false_eq_true, ↓reduceIte]
            cases P_true w <;> cases P_none w <;> simp <;> omega
    exact hgen (wordsOfLen m)
  have hnone : 64 * ((wordsOfLen m).filter P_none).length ≤ 2 ^ m :=
    hsolve.2.2 m 64 (by decide)
  have htrue_cov : ((wordsOfLen m).filter P_true).length ≤
      (UniversalMachineNKt.bmKtCoveredWords [] (m / 2)).length := by
    apply HardnessVsRandomnessNW.nodup_length_le_of_inj_maps id
      ((ConstructiveKarpLipton.wordsOfLen_nodup m).filter P_true)
    · intro y hy
      obtain ⟨hy_mem, hy_pt⟩ := List.mem_filter.mp hy
      have hy_len : y.length = m := (mem_wordsOfLen_iff m y).mp hy_mem
      have hy_some : decodeOptBool (solve (pairWord accW y)) = some true :=
        decide_eq_true_eq.mp hy_pt
      have hkt := (hsolve.2.1 64 y true (by decide) hy_some).1 rfl
      rw [hy_len] at hkt
      exact UniversalMachineNKt.mem_bmKtCoveredWords_of_bound hkt
    · intro a _ b _ hab; exact hab
  have hcov_len : (UniversalMachineNKt.bmKtCoveredWords [] (m / 2)).length ≤ 2 ^ (m / 2 + 1) := by
    dsimp only [UniversalMachineNKt.bmKtCoveredWords]
    calc ((UniversalMachineNKt.allWordsUpTo (m / 2)).filterMap _).length
        ≤ (UniversalMachineNKt.allWordsUpTo (m / 2)).length := List.length_filterMap_le ..
      _ = 2 ^ (m / 2 + 1) - 1 := UniversalMachineNKt.allWordsUpTo_length (m / 2)
      _ ≤ 2 ^ (m / 2 + 1) := Nat.sub_le _ _
  have hpow_le : 64 * 2 ^ (m / 2 + 1) ≤ 2 ^ m := by
    have h64 : 64 = 2 ^ 6 := by decide
    rw [h64, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have htrue : 64 * ((wordsOfLen m).filter P_true).length ≤ 2 ^ m :=
    le_trans (Nat.mul_le_mul_left 64 (le_trans htrue_cov hcov_len)) hpow_le
  change 32 * ((wordsOfLen m).filter P_nf).length ≤ 2 ^ m
  omega

private theorem finVecToWord_eq_vecToWord {n : Nat} (v : Fin n → Bool) :
    finVecToWord v = ImpagliazzoHardcoreCore.vecToWord v := by
  apply List.ext_getElem
  · simp [finVecToWord_length, ImpagliazzoHardcoreCore.vecToWord_length]
  · intro i h1 h2
    simp [finVecToWord, ImpagliazzoHardcoreCore.vecToWord]

private theorem countVecs_eq_agreeCount (ℓ : Nat) (C : B2Circuit) (f : (Fin ℓ → Bool) → Bool) :
    countVecs ℓ (fun z => decide (evalB2Vec C z = f z)) =
      HardnessVsRandomnessNW.agreeCount ℓ (HardnessVsRandomnessNW.evalB2Fin C) f := by
  dsimp only [countVecs, HardnessVsRandomnessNW.agreeCount]
  apply Nat.le_antisymm
  · apply HardnessVsRandomnessNW.nodup_length_le_of_inj_maps id
      ((ImpagliazzoHardcoreCore.allVecs_nodup ℓ).filter _)
    · intro z hz
      obtain ⟨_, hp⟩ := List.mem_filter.mp hz
      refine List.mem_filter.mpr ⟨HardnessVsRandomnessNW.mem_allFinVecs ℓ z, ?_⟩
      simp only [decide_eq_true_eq] at hp
      simp only [HardnessVsRandomnessNW.evalB2Fin, finVecToWord_eq_vecToWord]
      exact beq_iff_eq.mpr hp
    · intro a _ b _ hab; exact hab
  · apply HardnessVsRandomnessNW.nodup_length_le_of_inj_maps id
      ((HardnessVsRandomnessNW.allFinVecs_nodup ℓ).filter _)
    · intro z hz
      obtain ⟨_, hp⟩ := List.mem_filter.mp hz
      refine List.mem_filter.mpr ⟨ImpagliazzoHardcoreCore.mem_allVecs z, ?_⟩
      simp only [beq_iff_eq, HardnessVsRandomnessNW.evalB2Fin, finVecToWord_eq_vecToWord] at hp
      exact decide_eq_true hp
    · intro a _ b _ hab; exact hab

private theorem agreeCount_xor_eq_countTuples (k ℓ : Nat) (C : B2Circuit)
    (f : (Fin ℓ → Bool) → Bool) :
    HardnessVsRandomnessNW.agreeCount (k * ℓ) (HardnessVsRandomnessNW.evalB2Fin C)
        (fun v => xorFold f (splitVecs v)) =
      countTuples k ℓ (fun xs => decide (evalB2Vec C (concatVecs xs) = xorFold f xs)) := by
  dsimp only [HardnessVsRandomnessNW.agreeCount, countTuples]
  apply Nat.le_antisymm
  · apply HardnessVsRandomnessNW.nodup_length_le_of_inj_maps splitVecs
      ((HardnessVsRandomnessNW.allFinVecs_nodup (k * ℓ)).filter _)
    · intro v hv
      obtain ⟨_, hp⟩ := List.mem_filter.mp hv
      refine List.mem_filter.mpr ⟨ImpagliazzoHardcoreCore.mem_allTuples (splitVecs v), ?_⟩
      simp only [beq_iff_eq, HardnessVsRandomnessNW.evalB2Fin, finVecToWord_eq_vecToWord] at hp
      rw [concatVecs_splitVecs]
      exact decide_eq_true hp
    · intro a _ b _ hab
      have h := congrArg concatVecs hab
      rwa [concatVecs_splitVecs, concatVecs_splitVecs] at h
  · apply HardnessVsRandomnessNW.nodup_length_le_of_inj_maps concatVecs
      ((ImpagliazzoHardcoreCore.allTuples_nodup k ℓ).filter _)
    · intro xs hxs
      obtain ⟨_, hp⟩ := List.mem_filter.mp hxs
      refine List.mem_filter.mpr ⟨HardnessVsRandomnessNW.mem_allFinVecs (k * ℓ) (concatVecs xs), ?_⟩
      simp only [decide_eq_true_eq] at hp
      simp only [HardnessVsRandomnessNW.evalB2Fin, finVecToWord_eq_vecToWord,
        splitVecs_concatVecs]
      exact beq_iff_eq.mpr hp
    · intro a _ b _ hab
      have h := congrArg splitVecs hab
      rwa [splitVecs_concatVecs, splitVecs_concatVecs] at h

private theorem pow_31_div_32_amp_le (q : Nat) (hq : 1 ≤ q) :
    ((31 / 32 : ℚ)) ^ (66 * (bitWidth q + 6)) ≤ 1 / (64 * ((q ^ 3 : Nat) : ℚ)) := by
  have h22 : ((31 / 32 : ℚ)) ^ 22 ≤ 1 / 2 := by norm_num
  have h66 : ((31 / 32 : ℚ)) ^ 66 ≤ 1 / 8 := by
    calc ((31 / 32 : ℚ)) ^ 66 = (((31 / 32 : ℚ)) ^ 22) ^ 3 := by ring
      _ ≤ (1 / 2 : ℚ) ^ 3 := pow_le_pow_left₀ (by positivity) h22 3
      _ = 1 / 8 := by norm_num
  have hq_lt : (q : ℚ) < ((2 ^ bitWidth q : Nat) : ℚ) := by
    exact_mod_cast lt_two_pow_bitWidth q
  have hq3_lt : ((q ^ 3 : Nat) : ℚ) < ((8 ^ bitWidth q : Nat) : ℚ) := by
    have h8 : 8 ^ bitWidth q = (2 ^ bitWidth q) ^ 3 := by
      rw [show 8 = 2 ^ 3 by decide, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    rw [h8]
    exact_mod_cast Nat.pow_lt_pow_left (lt_two_pow_bitWidth q) (by decide : 3 ≠ 0)
  have hpow_le : ((31 / 32 : ℚ)) ^ (66 * (bitWidth q + 6)) ≤
      (1 / 8 : ℚ) ^ (bitWidth q + 6) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h66 (bitWidth q + 6)
  have h86 : (1 / 8 : ℚ) ^ (bitWidth q + 6) =
      1 / ((8 ^ 6 : ℚ) * ((8 ^ bitWidth q : Nat) : ℚ)) := by
    have h18 : (1 / 8 : ℚ) = 8⁻¹ := by norm_num
    have h8n : ((8 ^ bitWidth q : Nat) : ℚ) = (8 : ℚ) ^ bitWidth q := by push_cast; rfl
    rw [pow_add, h18, h8n, inv_pow]
    norm_num
  have hq3_pos : (0 : ℚ) < ((q ^ 3 : Nat) : ℚ) := by
    have : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq
    exact_mod_cast this
  have hden : 64 * ((q ^ 3 : Nat) : ℚ) ≤ (8 ^ 6 : ℚ) * ((8 ^ bitWidth q : Nat) : ℚ) := by
    have h64 : (64 : ℚ) ≤ (8 ^ 6 : ℚ) := by norm_num
    nlinarith [hq3_lt, h64]
  calc ((31 / 32 : ℚ)) ^ (66 * (bitWidth q + 6))
      ≤ (1 / 8 : ℚ) ^ (bitWidth q + 6) := hpow_le
    _ = 1 / ((8 ^ 6 : ℚ) * ((8 ^ bitWidth q : Nat) : ℚ)) := h86
    _ ≤ 1 / (64 * ((q ^ 3 : Nat) : ℚ)) := one_div_le_one_div_of_le (by positivity) hden

private theorem nw_q_le_n_poly (nwC : Nat) :
    ∃ cSeed : Nat, ∀ n s q enc : Nat, s ≤ n → enc ≤ 12 * (n + 1) →
      q ≤ 16 * (nwC * s + (264 * enc + 10) ^ 2 + 100 * nwC + 1000 + 1) →
      q ^ 2 ≤ cSeed * (n + 1) ^ 4 := by
  let cQ := 16 * (101 * nwC + 3178 ^ 2 + 1001)
  refine ⟨cQ ^ 2, fun n s q enc hsn henc hq => ?_⟩
  have hp1 : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
  have hp2 : s ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) (n + 1))
  have h1 : nwC * s ≤ nwC * (n + 1) ^ 2 := Nat.mul_le_mul_left nwC hp2
  have h2 : (264 * enc + 10) ^ 2 ≤ 3178 ^ 2 * (n + 1) ^ 2 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) 2
  have h3 : 100 * nwC + 1001 ≤ (100 * nwC + 1001) * (n + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ hp1
  have hsum : nwC * s + (264 * enc + 10) ^ 2 + 100 * nwC + 1000 + 1 ≤
      (101 * nwC + 3178 ^ 2 + 1001) * (n + 1) ^ 2 := by
    calc nwC * s + (264 * enc + 10) ^ 2 + 100 * nwC + 1000 + 1
        = nwC * s + (264 * enc + 10) ^ 2 + (100 * nwC + 1001) := by ring
      _ ≤ nwC * (n + 1) ^ 2 + 3178 ^ 2 * (n + 1) ^ 2 + (100 * nwC + 1001) * (n + 1) ^ 2 :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = (101 * nwC + 3178 ^ 2 + 1001) * (n + 1) ^ 2 := by ring
  have hq_le : q ≤ cQ * (n + 1) ^ 2 := by
    calc q ≤ 16 * (nwC * s + (264 * enc + 10) ^ 2 + 100 * nwC + 1000 + 1) := hq
      _ ≤ 16 * ((101 * nwC + 3178 ^ 2 + 1001) * (n + 1) ^ 2) := Nat.mul_le_mul_left 16 hsum
      _ = cQ * (n + 1) ^ 2 := by dsimp only [cQ]; ring
  have hp := Nat.pow_le_pow_left hq_le 2
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  exact hp

private theorem nw_no_bound_m (nwC cQ cM s ℓ L q m : Nat)
    (hsL : s ≤ L) (hL1 : 1 ≤ L) (hℓ : ℓ ≤ 10 * L)
    (hq : q ≤ 16 * (nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 + 1))
    (hm : m ≤ q ^ 3)
    (hcQ : cQ = 16 * (101 * nwC + 2650 ^ 2 + 1001)) (hcM : cM = cQ ^ 3) :
    m ≤ cM * L ^ 6 := by
  have hN_L : nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 ≤
      (101 * nwC + 2650 ^ 2 + 1000) * L ^ 2 := by
    have h1 : nwC * s ≤ nwC * L ^ 2 :=
      Nat.mul_le_mul_left _ (le_trans hsL (Nat.le_self_pow (by decide : 2 ≠ 0) L))
    have h2 : (264 * ℓ + 10) ^ 2 ≤ 2650 ^ 2 * L ^ 2 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) 2
    have h3 : 100 * nwC + 1000 ≤ (100 * nwC + 1000) * L ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos hL1)
    have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    have hring : nwC * L ^ 2 + 2650 ^ 2 * L ^ 2 + (100 * nwC + 1000) * L ^ 2 =
        (101 * nwC + 2650 ^ 2 + 1000) * L ^ 2 := by ring
    have hassoc : nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 =
        nwC * s + (264 * ℓ + 10) ^ 2 + (100 * nwC + 1000) := Nat.add_assoc _ _ _
    rw [hassoc]
    exact Nat.le_trans hsum (le_of_eq hring)
  have hq_L : q ≤ cQ * L ^ 2 := by
    have hp2 : 1 ≤ L ^ 2 := Nat.pow_pos hL1
    have hadd : nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 + 1 ≤
        (101 * nwC + 2650 ^ 2 + 1001) * L ^ 2 := by
      calc nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 + 1
          ≤ (101 * nwC + 2650 ^ 2 + 1000) * L ^ 2 + L ^ 2 := Nat.add_le_add hN_L hp2
        _ = (101 * nwC + 2650 ^ 2 + 1001) * L ^ 2 := by ring
    calc q ≤ 16 * (nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 + 1) := hq
      _ ≤ 16 * ((101 * nwC + 2650 ^ 2 + 1001) * L ^ 2) := Nat.mul_le_mul_left 16 hadd
      _ = cQ * L ^ 2 := by rw [hcQ]; ring
  have hp := Nat.pow_le_pow_left hq_L 3
  rw [Nat.mul_pow, ← Nat.pow_mul, ← hcM] at hp
  exact le_trans hm hp

private theorem nw_no_bound_circ (pSlen prefLen cS kS cM cT kD cD cC cImp kCirc cCirc
    m T_D D_sz C_sz T_imp Cr_sz L : Nat)
    (hL1 : 1 ≤ L) (hm_L : m ≤ cM * L ^ 6)
    (hTD : T_D ≤ cS * (prefLen + m + 2) ^ kS)
    (hD : D_sz ≤ 1320 * (pSlen + prefLen + m + T_D + 1) ^ 3)
    (hC : C_sz ≤ D_sz + 12 * m) (hTimp : T_imp ≤ 262144 * m ^ 2 + 1)
    (hCr : Cr_sz ≤ T_imp * C_sz + T_imp * (T_imp + 2)) (hcM1 : 1 ≤ cM)
    (hcT : cT = cS * (prefLen + cM + 2) ^ kS) (hkD : kD = 18 * (kS + 1))
    (hcD : cD = 1320 * (pSlen + prefLen + cM + cT + 1) ^ 3) (hcC : cC = cD + 12 * cM)
    (hcImp : cImp = 262145 * cM ^ 2) (hkCirc : kCirc = kD + 12)
    (hcCirc : cCirc = cImp * cC + cImp * (cImp + 2)) :
    Cr_sz ≤ cCirc * L ^ kCirc := by
  have hTD_L : T_D ≤ cT * L ^ (6 * kS) := by
    have h1 : prefLen + m + 2 ≤ (prefLen + cM + 2) * L ^ 6 := by
      have hp : 1 ≤ L ^ 6 := Nat.pow_pos hL1
      have ha : prefLen + 2 ≤ (prefLen + 2) * L ^ 6 := Nat.le_mul_of_pos_right _ hp
      calc prefLen + m + 2 = (prefLen + 2) + m := by ring
        _ ≤ (prefLen + 2) * L ^ 6 + cM * L ^ 6 := Nat.add_le_add ha hm_L
        _ = (prefLen + cM + 2) * L ^ 6 := by ring
    have hp := Nat.pow_le_pow_left h1 kS
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    calc T_D ≤ cS * (prefLen + m + 2) ^ kS := hTD
      _ ≤ cS * ((prefLen + cM + 2) ^ kS * L ^ (6 * kS)) := Nat.mul_le_mul_left cS hp
      _ = cT * L ^ (6 * kS) := by rw [hcT]; ring
  have hD_L : D_sz ≤ cD * L ^ kD := by
    have hsum : pSlen + prefLen + m + T_D + 1 ≤
        (pSlen + prefLen + cM + cT + 1) * L ^ (6 * kS + 6) := by
      have hp : 1 ≤ L ^ (6 * kS + 6) := Nat.pow_pos hL1
      have hm_pow : L ^ 6 ≤ L ^ (6 * kS + 6) := Nat.pow_le_pow_right hL1 (by omega)
      have ht_pow : L ^ (6 * kS) ≤ L ^ (6 * kS + 6) := Nat.pow_le_pow_right hL1 (by omega)
      have h1 : pSlen + prefLen + 1 ≤ (pSlen + prefLen + 1) * L ^ (6 * kS + 6) :=
        Nat.le_mul_of_pos_right _ hp
      have h2 : m ≤ cM * L ^ (6 * kS + 6) := le_trans hm_L (Nat.mul_le_mul_left _ hm_pow)
      have h3 : T_D ≤ cT * L ^ (6 * kS + 6) := le_trans hTD_L (Nat.mul_le_mul_left _ ht_pow)
      calc pSlen + prefLen + m + T_D + 1
          = (pSlen + prefLen + 1) + m + T_D := by ring
        _ ≤ (pSlen + prefLen + 1) * L ^ (6 * kS + 6) +
              cM * L ^ (6 * kS + 6) + cT * L ^ (6 * kS + 6) :=
            Nat.add_le_add (Nat.add_le_add h1 h2) h3
        _ = (pSlen + prefLen + cM + cT + 1) * L ^ (6 * kS + 6) := by ring
    have hp := Nat.pow_le_pow_left hsum 3
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hk_eq : (6 * kS + 6) * 3 = 18 * (kS + 1) := by ring
    rw [hk_eq] at hp
    calc D_sz ≤ 1320 * (pSlen + prefLen + m + T_D + 1) ^ 3 := hD
      _ ≤ 1320 * ((pSlen + prefLen + cM + cT + 1) ^ 3 * L ^ (18 * (kS + 1))) :=
          Nat.mul_le_mul_left 1320 hp
      _ = cD * L ^ kD := by rw [hcD, hkD]; ring
  have hC_L : C_sz ≤ cC * L ^ kD := by
    have hm_pow : L ^ 6 ≤ L ^ kD := Nat.pow_le_pow_right hL1 (by rw [hkD]; omega)
    have hm_d : m ≤ cM * L ^ kD := le_trans hm_L (Nat.mul_le_mul_left _ hm_pow)
    calc C_sz ≤ D_sz + 12 * m := hC
      _ ≤ cD * L ^ kD + 12 * (cM * L ^ kD) := Nat.add_le_add hD_L (Nat.mul_le_mul_left 12 hm_d)
      _ = cC * L ^ kD := by rw [hcC]; ring
  have hTimp_L : T_imp ≤ cImp * L ^ 12 := by
    have hm2 : m ^ 2 ≤ cM ^ 2 * L ^ 12 := by
      have hp := Nat.pow_le_pow_left hm_L 2
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp; exact hp
    have hp12 : 1 ≤ L ^ 12 := Nat.pow_pos hL1
    have hL12_le : L ^ 12 ≤ cM ^ 2 * L ^ 12 :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos hcM1)
    calc T_imp ≤ 262144 * m ^ 2 + 1 := hTimp
      _ ≤ 262144 * (cM ^ 2 * L ^ 12) + L ^ 12 :=
          Nat.add_le_add (Nat.mul_le_mul_left 262144 hm2) hp12
      _ ≤ 262144 * (cM ^ 2 * L ^ 12) + cM ^ 2 * L ^ 12 := Nat.add_le_add_left hL12_le _
      _ = cImp * L ^ 12 := by rw [hcImp]; ring
  have hp12 : 1 ≤ L ^ 12 := Nat.pow_pos hL1
  have h1 : T_imp * C_sz ≤ (cImp * cC) * L ^ kCirc := by
    calc T_imp * C_sz ≤ (cImp * L ^ 12) * (cC * L ^ kD) := Nat.mul_le_mul hTimp_L hC_L
      _ = (cImp * cC) * (L ^ 12 * L ^ kD) := by ring
      _ = (cImp * cC) * L ^ kCirc := by rw [← Nat.pow_add, hkCirc, Nat.add_comm]
  have h2 : T_imp * (T_imp + 2) ≤ (cImp * (cImp + 2)) * L ^ kCirc := by
    have hk24 : 24 ≤ kCirc := by rw [hkCirc, hkD]; omega
    have hp24 : L ^ 24 ≤ L ^ kCirc := Nat.pow_le_pow_right hL1 hk24
    have htp2 : T_imp + 2 ≤ (cImp + 2) * L ^ 12 := by
      calc T_imp + 2 ≤ cImp * L ^ 12 + 2 * L ^ 12 :=
            Nat.add_le_add hTimp_L (Nat.le_mul_of_pos_right 2 hp12)
        _ = (cImp + 2) * L ^ 12 := by ring
    calc T_imp * (T_imp + 2) ≤ (cImp * L ^ 12) * ((cImp + 2) * L ^ 12) :=
          Nat.mul_le_mul hTimp_L htp2
      _ = (cImp * (cImp + 2)) * L ^ 24 := by rw [show 24 = 12 + 12 by decide, Nat.pow_add]; ring
      _ ≤ (cImp * (cImp + 2)) * L ^ kCirc := Nat.mul_le_mul_left _ hp24
  rw [hcCirc, Nat.add_mul]
  exact le_trans hCr (Nat.add_le_add h1 h2)

private theorem nw_no_bound_final (cU cRec cCirc kCirc kEnc cEnc kNo cNo
    ℓ Cr_sz encLen bwN bwE L : Nat)
    (hL1 : 1 ≤ L) (hℓ : ℓ ≤ 10 * L) (hCr_L : Cr_sz ≤ cCirc * L ^ kCirc)
    (henc : encLen ≤ 50 * (ℓ + Cr_sz + 2) ^ 2) (hk24 : 24 ≤ kCirc)
    (hbwN : bwN + 1 ≤ L) (hbwE : bwE ≤ encLen + 3)
    (hkEnc : kEnc = 2 * kCirc) (hcEnc : cEnc = 50 * (10 + cCirc + 2) ^ 2)
    (hkNo : kNo = kEnc + 1) (hcNo : cNo = cEnc + cRec * (cU + cEnc + 10) + 10) :
    encLen + cRec * (cU * (bwN + 1) + bwE + 1) ≤ cNo * L ^ kNo := by
  have hEnc_L : encLen ≤ cEnc * L ^ kEnc := by
    have h1 : ℓ + Cr_sz + 2 ≤ (10 + cCirc + 2) * L ^ kCirc := by
      have hkc : 1 ≤ L ^ kCirc := Nat.pow_pos hL1
      have hℓ_p : ℓ ≤ 10 * L ^ kCirc := le_trans hℓ
        (Nat.mul_le_mul_left 10 (Nat.le_self_pow (by omega : kCirc ≠ 0) L))
      have h2p : 2 ≤ 2 * L ^ kCirc := Nat.le_mul_of_pos_right 2 hkc
      calc ℓ + Cr_sz + 2 ≤ 10 * L ^ kCirc + cCirc * L ^ kCirc + 2 * L ^ kCirc :=
            Nat.add_le_add (Nat.add_le_add hℓ_p hCr_L) h2p
        _ = (10 + cCirc + 2) * L ^ kCirc := by ring
    have hp := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kCirc 2] at hp
    calc encLen ≤ 50 * (ℓ + Cr_sz + 2) ^ 2 := henc
      _ ≤ 50 * ((10 + cCirc + 2) ^ 2 * L ^ (2 * kCirc)) := Nat.mul_le_mul_left 50 hp
      _ = cEnc * L ^ kEnc := by rw [hcEnc, hkEnc]; ring
  have hbw_enc : bwE ≤ (cEnc + 2) * L ^ kEnc + 1 := by
    have h2p : 2 ≤ 2 * L ^ kEnc := Nat.le_mul_of_pos_right 2 (Nat.pow_pos hL1)
    calc bwE ≤ encLen + 3 := hbwE
      _ = (encLen + 2) + 1 := by ring
      _ ≤ cEnc * L ^ kEnc + 2 * L ^ kEnc + 1 :=
          Nat.add_le_add_right (Nat.add_le_add hEnc_L h2p) 1
      _ = (cEnc + 2) * L ^ kEnc + 1 := by ring
  have hk_mono : L ^ kEnc ≤ L ^ kNo := Nat.pow_le_pow_right hL1 (by rw [hkNo]; omega)
  have h1_L : L ≤ L ^ kNo := Nat.le_self_pow (by rw [hkNo]; omega) L
  have hc1 : encLen ≤ cEnc * L ^ kNo := le_trans hEnc_L (Nat.mul_le_mul_left _ hk_mono)
  have hc2 : cRec * (cU * (bwN + 1) + bwE + 1) ≤ cRec * (cU + cEnc + 10) * L ^ kNo := by
    have ha : cU * (bwN + 1) ≤ cU * L ^ kNo :=
      Nat.mul_le_mul_left _ (le_trans hbwN h1_L)
    have hb : bwE + 1 ≤ (cEnc + 10) * L ^ kNo := by
      have hp : 1 ≤ L ^ kNo := Nat.pow_pos hL1
      have h2_8 : 2 ≤ 8 * L ^ kNo := Nat.le_trans (by decide : 2 ≤ 8) (Nat.le_mul_of_pos_right 8 hp)
      calc bwE + 1 ≤ (cEnc + 2) * L ^ kEnc + 2 := Nat.add_le_add_right hbw_enc 1
        _ ≤ (cEnc + 2) * L ^ kNo + 8 * L ^ kNo :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hk_mono) h2_8
        _ = (cEnc + 10) * L ^ kNo := by ring
    have hs : cU * (bwN + 1) + bwE + 1 ≤ (cU + cEnc + 10) * L ^ kNo := by
      calc cU * (bwN + 1) + bwE + 1 = cU * (bwN + 1) + (bwE + 1) := Nat.add_assoc _ _ _
        _ ≤ cU * L ^ kNo + (cEnc + 10) * L ^ kNo := Nat.add_le_add ha hb
        _ = (cU + cEnc + 10) * L ^ kNo := by ring
    calc cRec * (cU * (bwN + 1) + bwE + 1)
        ≤ cRec * ((cU + cEnc + 10) * L ^ kNo) := Nat.mul_le_mul_left _ hs
      _ = cRec * (cU + cEnc + 10) * L ^ kNo := by ring
  rw [hcNo]
  calc encLen + cRec * (cU * (bwN + 1) + bwE + 1)
      ≤ cEnc * L ^ kNo + cRec * (cU + cEnc + 10) * L ^ kNo := Nat.add_le_add hc1 hc2
    _ = (cEnc + cRec * (cU + cEnc + 10)) * L ^ kNo := by ring
    _ ≤ (cEnc + cRec * (cU + cEnc + 10) + 10) * L ^ kNo :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ 10)

private theorem nw_no_bound_poly (nwC cU cRec pSlen prefLen cS kS : Nat) :
    ∃ cNo kNo : Nat, ∀ n s q m ℓ T_D D_sz C_sz T_imp Cr_sz encLen : Nat,
      let L := s + bitWidth n + 2
      ℓ ≤ 10 * L →
      q ≤ 16 * (nwC * s + (264 * ℓ + 10) ^ 2 + 100 * nwC + 1000 + 1) →
      m ≤ q ^ 3 →
      T_D ≤ cS * (prefLen + m + 2) ^ kS →
      D_sz ≤ 1320 * (pSlen + prefLen + m + T_D + 1) ^ 3 →
      C_sz ≤ D_sz + 12 * m →
      T_imp ≤ 262144 * m ^ 2 + 1 →
      Cr_sz ≤ T_imp * C_sz + T_imp * (T_imp + 2) →
      encLen ≤ 50 * (ℓ + Cr_sz + 2) ^ 2 →
      encLen + cRec * (cU * (bitWidth n + 1) + bitWidth (encLen + 2) + 1) ≤ cNo * L ^ kNo := by
  let cQ := 16 * (101 * nwC + 2650 ^ 2 + 1001)
  let cM := cQ ^ 3
  let cT := cS * (prefLen + cM + 2) ^ kS
  let kD := 18 * (kS + 1)
  let cD := 1320 * (pSlen + prefLen + cM + cT + 1) ^ 3
  let cC := cD + 12 * cM
  let cImp := 262145 * cM ^ 2
  let kCirc := kD + 12
  let cCirc := cImp * cC + cImp * (cImp + 2)
  let kEnc := 2 * kCirc
  let cEnc := 50 * (10 + cCirc + 2) ^ 2
  let kNo := kEnc + 1
  let cNo := cEnc + cRec * (cU + cEnc + 10) + 10
  refine ⟨cNo, kNo, fun n s q m ℓ T_D D_sz C_sz T_imp Cr_sz encLen
      hℓ hq hm hTD hD hC hTimp hCr henc => ?_⟩
  set L := s + bitWidth n + 2
  have hm_L := nw_no_bound_m nwC cQ cM s ℓ L q m (by dsimp only [L]; omega)
    (by dsimp only [L]; omega) hℓ hq hm rfl rfl
  have hCr_L := nw_no_bound_circ pSlen prefLen cS kS cM cT kD cD cC cImp kCirc cCirc
    m T_D D_sz C_sz T_imp Cr_sz L (by dsimp only [L]; omega) hm_L hTD hD hC hTimp hCr
    (Nat.one_le_pow 3 cQ (by dsimp only [cQ]; omega)) rfl rfl rfl rfl rfl rfl rfl
  exact nw_no_bound_final cU cRec cCirc kCirc kEnc cEnc kNo cNo ℓ Cr_sz encLen
    (bitWidth n) (bitWidth (encLen + 2)) L (by dsimp only [L]; omega) hℓ hCr_L henc
    (by dsimp only [kCirc, kD]; omega) (by dsimp only [L]; omega)
    (UniversalMachineNKt.bitWidth_le_succ (encLen + 2)) rfl rfl rfl rfl

private theorem acceptCount_of_eq_neg_solve {m : Nat} (D : B2Circuit) (solve : Word → Word)
    (hD_eval : ∀ y : Fin m → Bool, HardnessVsRandomnessNW.evalB2Fin D y =
      !(solve (pairWord (List.replicate 64 true) (finVecToWord y)) == [true, false])) :
    HardnessVsRandomnessNW.acceptCount m (HardnessVsRandomnessNW.evalB2Fin D) =
      ((wordsOfLen m).filter fun w =>
        !(solve (pairWord (List.replicate 64 true) w) == [true, false])).length := by
  rw [← HardnessVsRandomnessNW.acceptCount_eq_wordsOfLen_filter]
  congr 1; funext y; exact hD_eval y

private theorem nw_seed_distinguish_yields_circuit
    {q k ℓ rLen : Nat} (hq : Nat.Prime q) (hq_ge : 8000 < q)
    (hk_eq : k = 66 * (bitWidth q + 6)) (hkl : k * ℓ ≤ q) (hq2_le_rLen : q ^ 2 ≤ rLen)
    (f : (Fin ℓ → Bool) → Bool) {solve : Word → Word} {D : B2Circuit}
    (hD_wf : D.WellFormed) (hD_vc : D.varCount = q ^ 3)
    (hD_eval : ∀ y : Fin (q ^ 3) → Bool, HardnessVsRandomnessNW.evalB2Fin D y =
      !(solve (pairWord (List.replicate 64 true) (finVecToWord y)) == [true, false]))
    (hacc_D : 32 * HardnessVsRandomnessNW.acceptCount (q ^ 3)
      (HardnessVsRandomnessNW.evalB2Fin D) ≤ 2 ^ (q ^ 3))
    {P_r : Word → Bool}
    (hP_eval : ∀ r : Word, r.length = rLen →
      P_r r = !(solve (pairWord (List.replicate 64 true) (finVecToWord (nwGen
        (polyNWDesign q (k * ℓ) 2 hkl hq.pos)
        (fun v => xorFold f (splitVecs (k := k) (ℓ := ℓ) v))
        (HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2)))))) == [true, false]))
    (hgt' : 2 ^ rLen < 8 * ((wordsOfLen rLen).filter P_r).length) :
    ∃ (C C_rec : B2Circuit) (T_imp : Nat),
      C.size ≤ D.size + 12 * q ^ 3 ∧
      T_imp ≤ 262144 * (q ^ 3) ^ 2 + 1 ∧
      C_rec.WellFormed ∧ C_rec.varCount = ℓ ∧
      C_rec.size ≤ ImpagliazzoHardcoreCore.majorityCircuitSizeBound T_imp C.size ∧
      31 * 2 ^ ℓ ≤ 32 * HardnessVsRandomnessNW.agreeCount ℓ
        (HardnessVsRandomnessNW.evalB2Fin C_rec) f := by
  let m := q ^ 3
  let d := q ^ 2
  let S := polyNWDesign q (k * ℓ) 2 hkl hq.pos
  let gXor : (Fin (k * ℓ) → Bool) → Bool := fun v => xorFold f (splitVecs (k := k) (ℓ := ℓ) v)
  let G := nwGen S gXor
  let P_seed : Word → Bool := fun zW =>
    !(solve (pairWord (List.replicate 64 true)
      (finVecToWord (G (HardnessVsRandomnessNW.wordToFinVec d zW)))) == [true, false])
  have hfilter_eq : ((wordsOfLen rLen).filter P_r).length =
      ((wordsOfLen rLen).filter fun r => P_seed (r.take d)).length := by
    congr 1; apply List.filter_congr; intro r hr_mem
    have hr_len : r.length = rLen := (mem_wordsOfLen_iff rLen r).mp hr_mem
    exact hP_eval r hr_len
  have htake_eq : ((wordsOfLen rLen).filter fun r => P_seed (r.take d)).length =
      2 ^ (rLen - d) * ((wordsOfLen d).filter P_seed).length := by
    have hsp : rLen = d + (rLen - d) := (Nat.add_sub_of_le hq2_le_rLen).symm
    conv_lhs => rw [hsp]
    exact wordsOfLen_take_filter d (rLen - d) P_seed
  have hgen_eq : ((wordsOfLen d).filter P_seed).length =
      HardnessVsRandomnessNW.genAcceptCount d m G (HardnessVsRandomnessNW.evalB2Fin D) := by
    dsimp only [HardnessVsRandomnessNW.genAcceptCount]
    rw [← HardnessVsRandomnessNW.acceptCount_eq_wordsOfLen_filter]
    dsimp only [HardnessVsRandomnessNW.acceptCount]
    congr 1; apply List.filter_congr; intro z _
    dsimp only [P_seed]
    rw [HardnessVsRandomnessNW.wordToFinVec_finVecToWord]
    exact (hD_eval (G z)).symm
  have hgen_gt : 2 ^ d <
      8 * HardnessVsRandomnessNW.genAcceptCount d m G (HardnessVsRandomnessNW.evalB2Fin D) := by
    rw [hfilter_eq, htake_eq, hgen_eq] at hgt'
    have hsp : 2 ^ rLen = 2 ^ (rLen - d) * 2 ^ d := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hq2_le_rLen]
    rw [hsp] at hgt'
    have hpow_pos : 0 < 2 ^ (rLen - d) := Nat.pow_pos (by decide : 0 < 2)
    nlinarith
  have hDist : HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G
      (HardnessVsRandomnessNW.evalB2Fin D) 16 := by
    dsimp only [HardnessVsRandomnessNW.DistinguishesWithInvAdv, HardnessVsRandomnessNW.distinguishGap]
    set gCnt := HardnessVsRandomnessNW.genAcceptCount d m G (HardnessVsRandomnessNW.evalB2Fin D)
    set aCnt := HardnessVsRandomnessNW.acceptCount m (HardnessVsRandomnessNW.evalB2Fin D)
    have h1 : 2 ^ d * 2 ^ m < 8 * gCnt * 2 ^ m := Nat.mul_lt_mul_of_pos_right hgen_gt
      (Nat.pow_pos (by decide : 0 < 2))
    have h2 : 32 * (aCnt * 2 ^ d) ≤ 2 ^ d * 2 ^ m := by
      calc 32 * (aCnt * 2 ^ d) = (32 * aCnt) * 2 ^ d := by ring
        _ ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ hacc_D
        _ = 2 ^ d * 2 ^ m := by ring
    have hge_mul : aCnt * 2 ^ d ≤ gCnt * 2 ^ m := by nlinarith
    simp only [hge_mul, ↓reduceIte]
    have h32 : 2 * (2 ^ d * 2 ^ m) ≤ 32 * (gCnt * 2 ^ m - aCnt * 2 ^ d) := by
      have h4 : 4 * (2 ^ d * 2 ^ m) ≤ 32 * (gCnt * 2 ^ m) := by nlinarith
      omega
    omega
  have hm1 : 1 ≤ m := by
    have : 8000 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (le_of_lt hq_ge) 3
    dsimp only [m]; omega
  have hDes : IsNWDesign m d (k * ℓ) 2 S :=
    polyNWDesign_isNWDesign hq hkl
  obtain ⟨C, hC_wf, hC_vc, hC_sz, hC_agree⟩ :=
    HardnessVsRandomnessNW.nw_distinguisher_yields_small_circuit
      hm1 hDes gXor hD_wf hD_vc hDist
  let ε : ℚ := 1 / (64 * (m : ℚ))
  let δ : ℚ := 1 / 32
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; norm_num
  let T_imp := ImpagliazzoHardcoreCore.impagliazzoRounds ε δ
  have hnot_mild : ¬ ImpagliazzoHardcoreCore.IsMildlyHardB2 f
      (ImpagliazzoHardcoreCore.majorityCircuitSizeBound T_imp C.size) δ := by
    intro hmild
    have hyao := yao_xor_lemma hδ0 hδ1 hε0 hmild hC_wf hC_vc (le_refl C.size)
    rw [← agreeCount_xor_eq_countTuples] at hyao
    have hpow_rat : (((2 ^ ℓ) ^ k : Nat) : ℚ) = ((2 ^ (k * ℓ) : Nat) : ℚ) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hpow_rat] at hyao
    have hagree_q : ((16 * m + 2 : Nat) : ℚ) * ((2 ^ (k * ℓ) : Nat) : ℚ) ≤
        ((32 * m : Nat) : ℚ) * (HardnessVsRandomnessNW.agreeCount (k * ℓ)
          (HardnessVsRandomnessNW.evalB2Fin C) gXor : ℚ) := by
      exact_mod_cast (by
        calc (16 * m + 2) * 2 ^ (k * ℓ)
            = (16 * m) * 2 ^ (k * ℓ) + 2 * 2 ^ (k * ℓ) := by ring
          _ ≤ 2 * (16 * m) * HardnessVsRandomnessNW.agreeCount (k * ℓ)
                (HardnessVsRandomnessNW.evalB2Fin C) gXor := hC_agree
          _ = (32 * m) * HardnessVsRandomnessNW.agreeCount (k * ℓ)
                (HardnessVsRandomnessNW.evalB2Fin C) gXor := by ring)
    have h1_d : (1 - δ) ^ k ≤ ε := by
      have h31 : 1 - δ = (31 / 32 : ℚ) := by dsimp only [δ]; norm_num
      rw [h31, hk_eq]
      dsimp only [ε, m]
      exact pow_31_div_32_amp_le q hq.pos
    have h2kl_pos : (0 : ℚ) < ((2 ^ (k * ℓ) : Nat) : ℚ) := by
      exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
    have h32m_pos : (0 : ℚ) < ((32 * m : Nat) : ℚ) := by positivity
    have hcomb : ((16 * m + 2 : Nat) : ℚ) * ((2 ^ (k * ℓ) : Nat) : ℚ) ≤
        ((32 * m : Nat) : ℚ) * ((1 / 2 + ε + ε) * ((2 ^ (k * ℓ) : Nat) : ℚ)) := by
      have h1 : (HardnessVsRandomnessNW.agreeCount (k * ℓ)
          (HardnessVsRandomnessNW.evalB2Fin C) gXor : ℚ) ≤
          (1 / 2 + ε + ε) * ((2 ^ (k * ℓ) : Nat) : ℚ) := by
        have h2 := mul_le_mul_of_nonneg_right
          (add_le_add (add_le_add le_rfl h1_d) le_rfl :
            1 / 2 + (1 - δ) ^ k + ε ≤ 1 / 2 + ε + ε) (le_of_lt h2kl_pos)
        exact le_trans hyao h2
      exact le_trans hagree_q (mul_le_mul_of_nonneg_left h1 (le_of_lt h32m_pos))
    have hdiv_kl : ((16 * m + 2 : Nat) : ℚ) ≤
        ((32 * m : Nat) : ℚ) * (1 / 2 + ε + ε) := by
      rw [← mul_assoc] at hcomb
      exact (mul_le_mul_iff_left₀ h2kl_pos).mp hcomb
    have heps_simp : ((32 * m : Nat) : ℚ) * (1 / 2 + ε + ε) = 16 * (m : ℚ) + 1 := by
      dsimp only [ε]; push_cast; field_simp; ring
    rw [heps_simp] at hdiv_kl
    push_cast at hdiv_kl
    linarith
  dsimp only [ImpagliazzoHardcoreCore.IsMildlyHardB2] at hnot_mild
  push Not at hnot_mild
  obtain ⟨C_rec, hCr_wf, hCr_vc, hCr_sz, hCr_agree⟩ := hnot_mild
  have hagree_int : 31 * 2 ^ ℓ ≤ 32 * HardnessVsRandomnessNW.agreeCount ℓ
      (HardnessVsRandomnessNW.evalB2Fin C_rec) f := by
    rw [← countVecs_eq_agreeCount]
    have h1d : (1 - δ) = 31 / 32 := by dsimp only [δ]; norm_num
    rw [h1d] at hCr_agree
    have hmul32 : (31 : ℚ) * ((2 ^ ℓ : Nat) : ℚ) ≤
        32 * (countVecs ℓ (fun z => decide (evalB2Vec C_rec z = f z)) : ℚ) := by
      linarith
    exact_mod_cast hmul32
  have hTimp_le : (T_imp : ℚ) ≤ 262144 * (m : ℚ) ^ 2 + 1 := by
    have hl := ImpagliazzoHardcoreCore.impagliazzoRounds_le hε0 hδ0
    have hsq : ε * ε * δ = 1 / (131072 * (m : ℚ) ^ 2) := by dsimp only [ε, δ]; ring
    rw [hsq] at hl
    have h2 : (2 : ℚ) / (1 / (131072 * (m : ℚ) ^ 2)) + 1 = 262144 * (m : ℚ) ^ 2 + 1 := by
      field_simp; ring
    linarith
  have hTimp_nat : T_imp ≤ 262144 * m ^ 2 + 1 := by exact_mod_cast hTimp_le
  have hC_sz' : C.size ≤ D.size + 12 * q ^ 3 := by dsimp only [m] at hC_sz; omega
  exact ⟨C, C_rec, T_imp, hC_sz', hTimp_nat, hCr_wf, hCr_vc, hCr_sz, hagree_int⟩

/-- **Hirahara (*FOCS* 2018) Non-Black-Box Worst-Case-to-Average-Case Reduction for `GapBMKt`
(`avgP_gapBMKt_implies_worstCase_approxGapBMKt`):**
if some polynomial-time solver `solve` decides `GapBMKt[m / 4, m / 2]` in errorless average-case
`AvgP` over uniform `m`-bit strings, then for fixed constants `cNo, kNo : Nat` (depending only on
`solve`), `GapBMKt[s, cNo * (s + bitWidth n + 2) ^ kNo]` lies in worst-case `prBPP`
(`WorstCaseApproxGapBMKtInBPP`).

Proof chain:
1. Compile `y ↦ nwGen (polyNWDesign q (k*ℓ) 2) (XOR_k(Enc₀(x))) z` into `nwAmpCoreW` inside
   `nwDecideCoreW` and feed its output to `!(solve (1^64, ·) == [true, false])`.
2. YES instances (`HasBMKtBound x s`) compress every NW output below `q^3 / 4`
   (`hasBMKtBound_nwGen_of_hasBMKtBound`), so errorless `solve` never returns `some false` (`8/8`).
3. Uniform acceptance of `D` is `≤ 1/32` (`uniform_acceptCount_gapBMKt_le`). If a NO instance had
   seed acceptance `> 1/8`, then `DistinguishesWithInvAdv d m G D 16` yields a small circuit via
   `nw_distinguisher_yields_small_circuit`, Yao's XOR lemma (`yao_xor_lemma`) contradicts
   `IsMildlyHardB2`, and Goldreich–Levin + Berlekamp–Welch (`reconstructWordFromCircuitW_spec_agree`)
   + `hasBMKtBound_comp_bmPoly` yields `HasBMKtBound x (cNo * (s + bitWidth n + 2) ^ kNo)`. -/
theorem avgP_gapBMKt_implies_worstCase_approxGapBMKt {solve : Word → Word}
    (hsolve : IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve) :
    ∃ cNo kNo : Nat,
      WorstCaseApproxGapBMKtInBPP (fun n s => cNo * (s + bitWidth n + 2) ^ kNo) := by
  have hsolve_core : CorePolyTimeFn solve := (corePolyTimeFn_iff_bmPolyTimeFn solve).mpr hsolve.1
  have hnotFalse_bm : BMPolyTimeFn (fun u => [!(solve u == [true, false])]) := by
    apply (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    exact (core_iteBool (core_eq hsolve_core (core_const [true, false]))
      (core_const [false]) (core_const [true])).of_eq fun u => by
        cases (solve u == [true, false]) <;> rfl
  obtain ⟨pSolve, cS, kS, hpSolve⟩ :=
    (PNP.ImpagliazzoFiveWorldsCore.satInP_iff_inP _).mpr
      (PNP.ImpagliazzoFiveWorldsCore.bmPolyTimeBool_implies_inP hnotFalse_bm)
  have hdec_bm : BMPolyTimeFn (nwDecideCoreW nwAmpConst solve) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_nwDecideCoreW nwAmpConst hsolve_core)
  obtain ⟨prog, cDec, kDec, hprog⟩ :=
    (PNP.ImpagliazzoFiveWorldsCore.satInP_iff_inP _).mpr
      (PNP.ImpagliazzoFiveWorldsCore.bmPolyTimeBool_implies_inP
        (L := fun pkt => (nwDecideCoreW nwAmpConst solve pkt).headD false)
        (hdec_bm.of_eq fun pkt => by dsimp only [nwDecideCoreW]; rfl))
  obtain ⟨cU, hcU⟩ := hasBMKtBound_replicate_unary
  let cRec := Classical.choose (hasBMKtBound_comp_bmPoly bmPolyTimeFn_reconstructWordFromCircuitW)
  have hcRec := Classical.choose_spec
    (hasBMKtBound_comp_bmPoly bmPolyTimeFn_reconstructWordFromCircuitW)
  obtain ⟨cSeed, hcSeed⟩ := nw_q_le_n_poly nwAmpConst
  let kSeed := 4
  let ct := cDec * 6 ^ kDec
  let kt := kDec
  let prefLen := (SATCertificate.unary 64).length + 64
  obtain ⟨cNo, kNo, hcNo⟩ := nw_no_bound_poly nwAmpConst cU cRec pSolve.length prefLen cS kS
  refine ⟨cNo, kNo, prog, cSeed, kSeed, ct, kt, fun n s x hx hsn => ?_⟩
  let rLen := cSeed * (n + 1) ^ kSeed
  let q := nwAmpPrime n s
  let k := nwAmpK n s
  let ℓ := enc0InputLen x.length
  have hspec := rsPrime_spec (nwAmpN n s)
  change Nat.Prime q ∧ 8 * (nwAmpN n s + 1) < q ∧ q ≤ 16 * (nwAmpN n s + 1) at hspec
  have hq : Nat.Prime q := hspec.1
  have hq_pos : 0 < q := hq.pos
  have hq_ge : 8000 < q := by
    have : 1000 ≤ nwAmpN n s := by dsimp only [nwAmpN]; omega
    omega
  have hkl : k * ℓ ≤ q := by dsimp only [k, ℓ, q]; rw [hx]; exact nwAmpK_mul_le n s
  have hℓ_le_n : enc0InputLen n ≤ 12 * (n + 1) := by
    have hbw := UniversalMachineNKt.bitWidth_le_succ n
    have hrs := bitWidth_rsPrime_le n
    dsimp only [enc0InputLen]; omega
  have hq2_le_rLen : q ^ 2 ≤ rLen :=
    hcSeed n s q (enc0InputLen n) hsn hℓ_le_n (by dsimp only [nwAmpN] at hspec; exact hspec.2.2)
  have hpkt_run : ∀ r : Word, r.length = rLen →
      BinaryMachine.evaluate prog (pairWord (List.replicate s true) (pairWord x r))
        (ct * (n + rLen + 2) ^ kt) =
      some ((nwDecideCoreW nwAmpConst solve
        (pairWord (List.replicate s true) (pairWord x r))).headD false) := by
    intro r hr_len
    let pkt := pairWord (List.replicate s true) (pairWord x r)
    have hpkt_len : pkt.length + 1 ≤ 6 * (n + rLen + 2) := by
      have hb_s := UniversalMachineNKt.bitWidth_le_succ s
      have hb_n := UniversalMachineNKt.bitWidth_le_succ n
      simp only [pkt, pairWord_length, List.length_replicate, hx, hr_len]
      omega
    have hfuel : cDec * (pkt.length + 1) ^ kDec ≤ ct * (n + rLen + 2) ^ kt := by
      dsimp only [ct, kt]
      have hp := Nat.pow_le_pow_left hpkt_len kDec
      rw [Nat.mul_pow] at hp
      calc cDec * (pkt.length + 1) ^ kDec ≤ cDec * (6 ^ kDec * (n + rLen + 2) ^ kDec) :=
            Nat.mul_le_mul_left cDec hp
        _ = cDec * 6 ^ kDec * (n + rLen + 2) ^ kDec := by ring
    exact binaryMachine_evaluate_mono hfuel (hprog pkt)
  have hP_eval : ∀ r : Word, r.length = rLen →
      BinaryMachine.evaluate prog (pairWord (List.replicate s true) (pairWord x r))
        (ct * (n + rLen + 2) ^ kt) =
      some (!(solve (pairWord (List.replicate 64 true) (finVecToWord (nwGen
        (polyNWDesign q (k * ℓ) 2 hkl hq_pos)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v))
        (HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2)))))) == [true, false])) := by
    intro r hr_len
    rw [hpkt_run r hr_len, nwDecideCoreW_eq solve hx (hr_len.symm ▸ hq2_le_rLen)]
    simp only [List.headD_cons]
    dsimp only [q, k, ℓ]
  constructor
  · intro hkt
    have hall : ((wordsOfLen rLen).filter fun r =>
        decide (BinaryMachine.evaluate prog
          (pairWord (List.replicate s true) (pairWord x r))
          (ct * (n + rLen + 2) ^ kt) = some true)).length = (wordsOfLen rLen).length := by
      rw [List.filter_eq_self.mpr]
      intro r hr_mem
      have hr_len : r.length = rLen := (mem_wordsOfLen_iff rLen r).mp hr_mem
      rw [decide_eq_true_eq, hP_eval r hr_len, Option.some.injEq]
      let z := HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2))
      have hy_kt := hasBMKtBound_nwGen_of_hasBMKtBound hx hkt z
      by_cases heq : solve (pairWord (List.replicate 64 true) (finVecToWord
          (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq_pos)
            (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z))) = [true, false]
      · have hdec : decodeOptBool (solve (pairWord (List.replicate 64 true) (finVecToWord
            (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq_pos)
              (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v)) z)))) =
            some false := by rw [heq]; rfl
        have hnot := (hsolve.2.1 64 _ false (by decide) hdec).2 rfl
        rw [finVecToWord_length] at hnot
        exact absurd hy_kt hnot
      · cases hbe : (solve (pairWord (List.replicate 64 true) (finVecToWord
            (nwGen (polyNWDesign q (k * ℓ) 2 hkl hq_pos)
              (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v))
              (HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2)))))) == [true, false])
        · rfl
        · dsimp only [z] at heq
          exact absurd (beq_iff_eq.mp hbe) heq
    rw [hall, wordsOfLen_length]; dsimp only [rLen]; omega
  · intro hnot_no
    by_contra hgt
    have hgt' : 2 ^ rLen < 8 * ((wordsOfLen rLen).filter fun r =>
        decide (BinaryMachine.evaluate prog
          (pairWord (List.replicate s true) (pairWord x r))
          (ct * (n + rLen + 2) ^ kt) = some true)).length := by
      dsimp only [rLen] at hgt ⊢; omega
    let m := q ^ 3
    let d := q ^ 2
    have hm14 : 14 ≤ m := by
      dsimp only [m]; have : 8000 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (le_of_lt hq_ge) 3; omega
    let prefD := SATCertificate.unary 64 ++ List.replicate 64 true
    have hpref_len : prefD.length = prefLen := rfl
    have hpref_app : ∀ y : Fin m → Bool,
        prefD ++ finVecToWord y = pairWord (List.replicate 64 true) (finVecToWord y) := by
      intro y; simp [prefD, pairWord, List.append_assoc]
    let T_D := cS * (prefD.length + m + 1) ^ kS
    have hm0 : 0 < m := by omega
    set D := tableauToB2 pSolve prefD m T_D
    obtain ⟨hD_wf, hD_vc, hD_sz, hD_eval_iff⟩ := tableauToB2_spec pSolve prefD hm0 T_D
    have hD_eval : ∀ y : Fin m → Bool, HardnessVsRandomnessNW.evalB2Fin D y =
        !(solve (pairWord (List.replicate 64 true) (finVecToWord y)) == [true, false]) := by
      intro y
      apply Bool.eq_iff_iff.mpr
      rw [hD_eval_iff y, hpref_app y]
      have hlen_y : (pairWord (List.replicate 64 true) (finVecToWord y)).length =
          prefD.length + m := by
        simp [prefD, pairWord, List.append_assoc, finVecToWord_length]; omega
      have hpkt_s := hpSolve (pairWord (List.replicate 64 true) (finVecToWord y))
      rw [hlen_y] at hpkt_s
      rw [hpkt_s]
      simp
    have hacc_D : 32 * HardnessVsRandomnessNW.acceptCount m (HardnessVsRandomnessNW.evalB2Fin D) ≤
        2 ^ m := by
      rw [acceptCount_of_eq_neg_solve D solve hD_eval]
      exact uniform_acceptCount_gapBMKt_le hsolve hm14
    let P_r : Word → Bool := fun r => decide (BinaryMachine.evaluate prog
      (pairWord (List.replicate s true) (pairWord x r)) (ct * (n + rLen + 2) ^ kt) = some true)
    have hP_eval' : ∀ r : Word, r.length = rLen →
        P_r r = !(solve (pairWord (List.replicate 64 true) (finVecToWord (nwGen
          (polyNWDesign q (k * ℓ) 2 hkl hq_pos)
          (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v))
          (HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2)))))) ==
          [true, false]) := by
      intro r hr_len
      dsimp only [P_r]
      rw [hP_eval r hr_len]
      cases !(solve (pairWord (List.replicate 64 true) (finVecToWord (nwGen
        (polyNWDesign q (k * ℓ) 2 hkl hq_pos)
        (fun v => xorFold (enc0WordTT x) (splitVecs (k := k) (ℓ := ℓ) v))
        (HardnessVsRandomnessNW.wordToFinVec (q ^ 2) (r.take (q ^ 2)))))) == [true, false]) <;> rfl
    obtain ⟨C, C_rec, T_imp, hC_sz, hTimp_nat, hCr_wf, hCr_vc, hCr_sz, hagree_int⟩ :=
      nw_seed_distinguish_yields_circuit hq hq_ge rfl hkl hq2_le_rLen (enc0WordTT x)
        hD_wf hD_vc hD_eval hacc_D hP_eval' hgt'
    have hrec_eq : reconstructWordFromCircuitW (List.replicate n true)
        (encB2CircuitW C_rec) = x := by
      rw [← hx]
      exact reconstructWordFromCircuitW_spec_agree x C_rec hagree_int
    have hkt_x : HasBMKtBound x
        ((encB2CircuitW C_rec).length + cRec * (cU * (bitWidth n + 1) +
          bitWidth ((encB2CircuitW C_rec).length + 2) + 1)) := by
      have hcomp := hcRec (List.replicate n true) (encB2CircuitW C_rec) (cU * (bitWidth n + 1)) (hcU n)
      rwa [fstWord_pairWord, sndWord_pairWord, hrec_eq] at hcomp
    refine absurd (UniversalMachineNKt.hasBMKtBound_mono ?_ hkt_x) hnot_no
    have hbw_rs : ℓ ≤ 10 * (s + bitWidth n + 2) := by
      have hrs := bitWidth_rsPrime_le n
      dsimp only [ℓ, enc0InputLen]; rw [hx]; omega
    have hq_bd : q ≤ 16 * (nwAmpConst * s + (264 * ℓ + 10) ^ 2 + 100 * nwAmpConst + 1000 + 1) := by
      dsimp only [nwAmpN, ℓ] at hspec ⊢; rw [hx]; exact hspec.2.2
    have hTD_le : T_D ≤ cS * (prefLen + m + 2) ^ kS := by
      dsimp only [T_D]; rw [hpref_len]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) kS)
    have hEnc_bd : (encB2CircuitW C_rec).length ≤ 50 * (ℓ + C_rec.size + 2) ^ 2 := by
      have hlen := encB2CircuitW_length_le hCr_wf
      have hgate : C_rec.gates.length = C_rec.size := rfl
      rwa [hCr_vc, hgate] at hlen
    exact hcNo n s q m ℓ T_D D.size C.size T_imp C_rec.size (encB2CircuitW C_rec).length
      hbw_rs hq_bd le_rfl hTD_le hD_sz hC_sz hTimp_nat hCr_sz hEnc_bd

/-- **Hirahara (*FOCS* 2018, Corollary 1.2) Pessiland Exclusion (`pessiland_excluded_under_gapBMKt_owf_bridge`):**
if `GapBMKt[m / 4, m / 2]` has an errorless `AvgP` solver and worst-case `prBPP` decidability of
`GapBMKt[s, O((s + log n)^{kNo})]` implies either `AllDistNPInHeurBPP` or `ExistsOWF` (e.g., via
the Liu–Pass / Hirahara pseudoentropy-to-OWF/DistNP bridge), then Impagliazzo's `Pessiland` world
is ruled out (`¬ Pessiland`). -/
theorem pessiland_excluded_under_gapBMKt_owf_bridge {solve : Word → Word}
    (hsolve : IsAvgPGapBMKtSolver (fun m => m / 4) (fun m => m / 2) solve)
    (hBridge : ∀ cNo kNo : Nat,
      WorstCaseApproxGapBMKtInBPP (fun n s => cNo * (s + bitWidth n + 2) ^ kNo) →
        PNP.ImpagliazzoLevinFiveWorlds.AllDistNPInHeurBPP ∨ ExistsOWF) :
    ¬ Pessiland := by
  obtain ⟨cNo, kNo, hwc⟩ := avgP_gapBMKt_implies_worstCase_approxGapBMKt hsolve
  intro hPess
  have hchar := PNP.ImpagliazzoLevinFiveWorlds.pessiland_characterization.mp hPess
  rcases hBridge cNo kNo hwc with hBPP | hOWF
  · exact hPess.1 hBPP
  · exact hchar.2.2 hOWF

/-- Equivalent five-worlds formulation: excluding `Pessiland` confines the universe to
`Algorithmica ∨ Heuristica ∨ Minicrypt ∨ Cryptomania`. -/
theorem pessiland_excluded_implies_other_worlds (hNotPess : ¬ Pessiland) :
    Algorithmica ∨ Heuristica ∨ Minicrypt ∨ Cryptomania := by
  rcases PNP.ImpagliazzoLevinFiveWorlds.five_worlds_partition_universe.1 with
    hA | hH | hP | hM | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl hH)
  · exact absurd hP hNotPess
  · exact Or.inr (Or.inr (Or.inl hM))
  · exact Or.inr (Or.inr (Or.inr hC))

end PNP.HiraharaNonBlackBoxGapKt
