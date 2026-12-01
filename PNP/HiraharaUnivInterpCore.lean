/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.HiraharaRSHadamardCodec

/-!
# Universal `UnivProg` Stack Interpreter & `bmKt` Transducer Composition Core

This core module provides the polynomial-time universal `BinaryMachine` infrastructure needed
by `PNP.HiraharaNonBlackBoxGapKt`:

1. **Binary-to-Unary Prefix Expander (`expandPrefixS`, `expandPrefixBlock`):**
   - Translates prefix-free binary budgets `encodeNatPF t ++ rest` into unary-paired inputs
     `pairWord (List.replicate t true) rest` on a 1-tape `BinaryMachine` via
     `expandPrefixBlock_chain_evalTransducer`.
2. **Polynomial-Time Clocked `UnivProg` Stack Interpreter (`hasBMKtBound_comp_bmPoly`):**
   - Evaluates arbitrary `UnivProg` programs (both `.raw` and `.pairSeq`) in `CorePolyTimeFn`,
     chains `expandPrefixBlock` ahead of the compiled interpreter, and applies
     `bm_univ_invariance` to prove `hasBMKtBound_comp_bmPoly`: every `BMPolyTimeFn F` preserves
     `bmKt` complexity up to `|z| + O(s + bitWidth (|z| + 2) + 1)`.
-/

namespace PNP.HiraharaUnivInterpCore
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

/-- Canonical binary word type (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: `GapBMKt` Promise, Uniform Errorless `AvgP`, & Prefix Expander -/

/-- Exact equivalence between `evalTransducer` and `UniversalMachineNKt.runBMOutput`. -/
theorem evalTransducer_eq_runBMOutput (p : BinaryMachine.Program) (input : Word) (fuel : Nat) :
    evalTransducer p input fuel = runBMOutput p input fuel := by
  have hrt : ∀ (hd : BinaryMachine.Symbol) (r : List BinaryMachine.Symbol),
      readTapePrefix (hd :: r) = readTapeWord hd r := by
    intro hd r
    cases hd with
    | none => rfl
    | some b =>
        change b :: readTapePrefix r = b :: readTapeRight r
        congr 1
        induction r with
        | nil => rfl
        | cons s rs ih => cases s with | none => rfl | some c => exact congrArg (c :: ·) ih
  unfold evalTransducer runBMOutput haltWordOutput haltTapeOutput isHaltConfig
  rw [bmBoundedRun_eq_boundedRun, bmLookup_eq_lookup]
  set cfg := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial input)).1
  cases hl : BinaryMachine.lookup p cfg.1 cfg.2.2.1 with
  | none => rfl
  | some ins =>
      simp only [Option.bind_some]
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        exact hrt cfg.2.2.1 cfg.2.2.2
      · simp [h0]

/-- Link a `Block 1` prefix transducer `B` in front of an arbitrary `BinaryMachine.Program`
transducer `tail`: whenever `B` moves `(entry B 0 ..., initial x)` to a configuration tape-congruent
to `shiftConfig (B.len + 2) (initial y)` in `t₀` steps and `tail` outputs `some w` on `y` in `t₁`
steps, `B.chainProgram tail` outputs `some w` on `x` in `t₀ + t₁` steps. -/
theorem chainProgram_evalTransducer {B : Block 1} {tail : BinaryMachine.Program}
    {x y w : Word} {t₀ t₁ fuel : Nat} {c₀ : BinaryMachine.Config} (ht : t₀ + t₁ ≤ fuel)
    (he₀ : Executes (BinaryMachine.step (B.chainProgram tail)) (BinaryMachine.initial x) t₀ c₀)
    (hcfg : BinaryMachine.toConfig c₀ =
      BinaryMachine.toConfig (shiftConfig (B.len + 2) (BinaryMachine.initial y)))
    (hev : evalTransducer tail y t₁ = some w) :
    evalTransducer (B.chainProgram tail) x fuel = some w := by
  obtain ⟨t₂, ht₂, fin, hex, hhalt⟩ := (evalTransducer_spec tail y t₁ w).mp hev
  let pre := (B.retarget (fun _ => 0)).rows 0 (exits2 (B.len + 2) B.len) ++
    (Block.haltBool false).rows B.len Fin.elim0
  have hpre : pre.length = B.len + 2 := by
    simp only [pre, List.length_append, Block.rows_length, Block.retarget_len]
    rfl
  have hp_eq : B.chainProgram tail = linked pre tail [constRow 0 6] := rfl
  have hex_link := hp_eq.symm ▸ hpre ▸ executes_linked pre [constRow 0 6] hex
  obtain ⟨d, hd, hcd⟩ := BinaryTapeCongruence.executes (B.chainProgram tail) hex_link hcfg.symm
  have hobs : haltWordOutput (B.chainProgram tail) (shiftConfig (B.len + 2) fin) = some w := by
    unfold haltWordOutput isHaltConfig at hhalt ⊢
    cases hl : BinaryMachine.lookup tail fin.1 fin.2.2.1 with
    | none => simp [hl] at hhalt
    | some ins =>
        have hq := lookup_label_lt hl
        have hll := lookup_linked pre tail [constRow 0 6] fin.1 fin.2.2.1 hq
        rw [hp_eq, shiftConfig, ← hpre, hll, hl, Option.map_some]
        simp only [hl] at hhalt
        simpa [BinarySubroutineComposition.relocateInstruction, shiftConfig] using hhalt
  refine (evalTransducer_spec (B.chainProgram tail) x fuel w).mpr
    ⟨t₀ + t₂, by omega, d, execComp he₀ hd, (haltWordOutput_of_toConfig_eq _ hcd).symm.trans hobs⟩
/-- Stack aliases on `Fin 6` for `expandPrefixS`. -/
private def es0 : Fin 6 := 0
private def es1 : Fin 6 := 1
private def es2 : Fin 6 := 2
private def es3 : Fin 6 := 3
private def es4 : Fin 6 := 4
private def es5 : Fin 6 := 5

private def state6 (a b c d e f : Word) : SState 6 :=
  fun i => match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private theorem totalLen_state6 (a b c d e f : Word) :
    totalLen (state6 a b c d e f) =
      a.length + b.length + c.length + d.length + e.length + f.length := by
  simp only [totalLen, stoList, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_succ, state6]
  omega

private theorem supd_state6_0 (a b c d e f x : Word) :
    supd (state6 a b c d e f) es0 x = state6 x b c d e f := by
  funext i; rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
    simp [supd, state6, es0, Fin.ext_iff]

private theorem supd_state6_1 (a b c d e f x : Word) :
    supd (state6 a b c d e f) es1 x = state6 a x c d e f := by
  funext i; rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
    simp [supd, state6, es1, Fin.ext_iff]

private theorem supd_state6_2 (a b c d e f x : Word) :
    supd (state6 a b c d e f) es2 x = state6 a b x d e f := by
  funext i; rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
    simp [supd, state6, es2, Fin.ext_iff]

private theorem supd_state6_3 (a b c d e f x : Word) :
    supd (state6 a b c d e f) es3 x = state6 a b c x e f := by
  funext i; rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
    simp [supd, state6, es3, Fin.ext_iff]

private theorem supd_state6_4 (a b c d e f x : Word) :
    supd (state6 a b c d e f) es4 x = state6 a b c d x f := by
  funext i; rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
    simp [supd, state6, es4, Fin.ext_iff]

private theorem supd_state6_5 (a b c d e f x : Word) :
    supd (state6 a b c d e f) es5 x = state6 a b c d e x := by
  funext i
  (rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> simp [supd, state6, es5, Fin.ext_iff])
  omega

private theorem sRun_push {k : Nat} (j : Fin k) (b : Bool) (s : SState k) :
    SRun (.push j b) s (supd s j (b :: s j)) 1 (totalLen s + 1) :=
  ⟨1, totalLen s + 1, le_rfl, le_rfl, SRuns.push j b s⟩

private theorem sRun_push_0 (b : Bool) (a c d e f x : Word) :
    SRun (.push es0 b) (state6 a c d e f x) (state6 (b :: a) c d e f x) 1
      (a.length + c.length + d.length + e.length + f.length + x.length + 1) := by
  have h := sRun_push es0 b (state6 a c d e f x)
  rw [supd_state6_0, totalLen_state6] at h
  exact h

private theorem sRun_push_2 (b : Bool) (a c d e f x : Word) :
    SRun (.push es2 b) (state6 a c d e f x) (state6 a c (b :: d) e f x) 1
      (a.length + c.length + d.length + e.length + f.length + x.length + 1) := by
  have h := sRun_push es2 b (state6 a c d e f x)
  rw [supd_state6_2, totalLen_state6] at h
  exact h

private theorem sRun_push_3 (b : Bool) (a c d e f x : Word) :
    SRun (.push es3 b) (state6 a c d e f x) (state6 a c d (b :: e) f x) 1
      (a.length + c.length + d.length + e.length + f.length + x.length + 1) := by
  have h := sRun_push es3 b (state6 a c d e f x)
  rw [supd_state6_3, totalLen_state6] at h
  exact h

private theorem sRun_push_4 (b : Bool) (a c d e f x : Word) :
    SRun (.push es4 b) (state6 a c d e f x) (state6 a c d e (b :: f) x) 1
      (a.length + c.length + d.length + e.length + f.length + x.length + 1) := by
  have h := sRun_push es4 b (state6 a c d e f x)
  rw [supd_state6_4, totalLen_state6] at h
  exact h

private theorem sRun_whileNil {k : Nat} {j : Fin k} {p0 p1 : SProg k} {s : SState k}
    (hj : s j = []) : SRun (.whilePop j p0 p1) s s 1 (totalLen s) :=
  ⟨1, totalLen s, le_rfl, le_rfl, SRuns.whileNil hj⟩

private theorem sRun_whileCons {k : Nat} {j : Fin k} {p0 p1 : SProg k} {b : Bool} {bs : Word}
    {s s1 s2 : SState k} {T1 T2 M1 M2 : Nat} (hj : s j = b :: bs)
    (hb : SRun (if b then p1 else p0) (supd s j bs) s1 T1 M1)
    (hrest : SRun (.whilePop j p0 p1) s1 s2 T2 M2) :
    SRun (.whilePop j p0 p1) s s2 (T1 + T2 + 1) (max (totalLen s) (max M1 M2)) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := hb; let ⟨t2, m2, ht2, hm2, hr2⟩ := hrest
  ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2), by omega,
    max_le_max le_rfl (max_le_max hm1 hm2), SRuns.whileCons hj hr1 hr2⟩

private theorem sRun_popCons {k : Nat} {j : Fin k} {pN p0 p1 : SProg k} {b : Bool} {bs : Word}
    {s s' : SState k} {T M : Nat} (hj : s j = b :: bs)
    (hb : SRun (if b then p1 else p0) (supd s j bs) s' T M) :
    SRun (.pop j pN p0 p1) s s' (T + 1) (max (totalLen s) M) :=
  let ⟨t, m, ht, hm, hr⟩ := hb
  ⟨t + 1, max (totalLen s) m, by omega, max_le_max le_rfl hm, SRuns.popCons hj hr⟩

private theorem sRun_nop {k : Nat} (s : SState k) : SRun .nop s s 0 (totalLen s) :=
  ⟨0, totalLen s, le_rfl, le_rfl, SRuns.nop s⟩

/-- `SProg 6` program expanding a prefix `encodeNatPF t ++ rest` into
`HeytingRefutationLattice.pairWord (List.replicate t true) rest` in `es0`, clearing `es1..es5`. -/
def expandPrefixS : SProg 6 :=
  let readUnaryW : SProg 6 :=
    .seq (.push es5 true)
      (.whilePop es5 .nop (.pop es0 .nop .nop (.seq (.push es1 true) (.push es5 true))))
  let readBits : SProg 6 :=
    .whilePop es1 (.pop es0 .nop (.push es2 false) (.push es2 true))
      (.pop es0 .nop (.push es2 false) (.push es2 true))
  let dblEs4 : SProg 6 :=
    .seq (.whilePop es4 (.push es3 false) (.push es3 true))
      (.whilePop es3 .nop (.seq (.push es4 true) (.push es4 true)))
  let buildUnary : SProg 6 :=
    .whilePop es2 dblEs4 (.seq dblEs4 (.push es4 true))
  let copyAndPack : SProg 6 :=
    .seq (.whilePop es4 (.push es3 false) (.push es3 true)) <|
    .seq (.whilePop es3 .nop (.seq (.push es0 true) (.push es4 true))) <|
    .seq (.push es0 false)
      (.whilePop es4 .nop (.push es0 true))
  .seq readUnaryW (.seq readBits (.seq buildUnary copyAndPack))

private theorem expandPrefixS_readUnary (w : Nat) (rest : Word) :
    SRun (.seq (.push es5 true)
        (.whilePop es5 .nop (.pop es0 .nop .nop (.seq (.push es1 true) (.push es5 true)))))
      (state6 (List.replicate w true ++ [false] ++ rest) [] [] [] [] [])
      (state6 rest (List.replicate w true) [] [] [] [])
      (4 * w + 4) (rest.length + 2 * w + 2) := by
  have h1 := sRun_push es5 true (state6 (List.replicate w true ++ [false] ++ rest) [] [] [] [] [])
  rw [supd_state6_5] at h1
  have hloop : ∀ (k : Nat) (acc : Word),
      SRun (.whilePop es5 .nop (.pop es0 .nop .nop (.seq (.push es1 true) (.push es5 true))))
        (state6 (List.replicate k true ++ [false] ++ rest) acc [] [] [] [true])
        (state6 rest (List.replicate k true ++ acc) [] [] [] [])
        (4 * k + 3) (rest.length + acc.length + 2 * k + 2) := by
    intro k; induction k with
    | zero =>
        intro acc; simp only [List.replicate_zero, List.nil_append, List.cons_append]
        have hpop : SRun (.pop es0 .nop .nop (.seq (.push es1 true) (.push es5 true)))
            (state6 (false :: rest) acc [] [] [] [])
            (state6 rest acc [] [] [] []) 1 (rest.length + acc.length + 1) :=
          (sRun_popCons rfl (by rw [supd_state6_0]; exact sRun_nop _)).mono
            (by omega) (by simp only [totalLen_state6, List.length_cons, List.length_nil]; omega)
        exact (sRun_whileCons (by rfl : state6 (false :: rest) acc [] [] [] [true] es5 = [true])
          (by rw [supd_state6_5]; exact hpop) (sRun_whileNil rfl)).mono
          (by omega) (by simp only [totalLen_state6, List.length_cons, List.length_nil]; omega)
    | succ k ih =>
        intro acc; simp only [List.replicate_succ, List.cons_append]
        have hb : SRun (.pop es0 .nop .nop (.seq (.push es1 true) (.push es5 true)))
            (state6 (true :: (List.replicate k true ++ [false] ++ rest)) acc [] [] [] [])
            (state6 (List.replicate k true ++ [false] ++ rest) (true :: acc) [] [] [] [true])
            3 (rest.length + acc.length + 2 * (k + 1) + 2) := by
          have ha := sRun_push es1 true (state6 (List.replicate k true ++ [false] ++ rest) acc [] [] [] [])
          rw [supd_state6_1] at ha
          have hc := sRun_push es5 true (state6 (List.replicate k true ++ [false] ++ rest) (true :: acc) [] [] [] [])
          rw [supd_state6_5] at hc
          have hin : SRun (.seq (.push es1 true) (.push es5 true))
              (state6 (List.replicate k true ++ [false] ++ rest) acc [] [] [] [])
              (state6 (List.replicate k true ++ [false] ++ rest) (true :: acc) [] [] [] [true])
              2 (rest.length + acc.length + 2 * (k + 1) + 2) :=
            (ha.seq hc).mono (by omega)
              (by simp only [totalLen_state6, List.length_append, List.length_replicate,
                    List.length_cons, List.length_nil]; omega)
          exact (sRun_popCons rfl (by rw [supd_state6_0]; exact hin)).mono
            (by omega)
            (by simp only [totalLen_state6, List.length_append, List.length_replicate,
                  List.length_cons, List.length_nil]; omega)
        have hstep := sRun_whileCons (by rfl : state6 _ acc [] [] [] [true] es5 = [true])
          (by rw [supd_state6_5]; exact hb) (ih (true :: acc))
        have hrep : List.replicate k true ++ true :: acc = List.replicate (k + 1) true ++ acc := by
          clear * -; induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
        rw [hrep] at hstep
        exact hstep.mono (by omega)
          (by simp only [totalLen_state6, List.length_append, List.length_replicate,
                List.length_cons, List.length_nil]; omega)
  have hres := h1.seq (hloop w [])
  rw [List.append_nil] at hres
  exact hres.mono (by omega)
    (by simp only [totalLen_state6, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil]; omega)

private theorem expandPrefixS_readBits (bits rest acc : Word) :
    ∀ k : Nat, bits.length = k →
    SRun (.whilePop es1 (.pop es0 .nop (.push es2 false) (.push es2 true))
        (.pop es0 .nop (.push es2 false) (.push es2 true)))
      (state6 (bits ++ rest) (List.replicate k true) acc [] [] [])
      (state6 rest [] (bits.reverse ++ acc) [] [] [])
      (3 * k + 1) (bits.length + rest.length + acc.length + k + 2) := by
  intro k hk; induction k generalizing bits acc with
  | zero =>
      have hnil := List.eq_nil_of_length_eq_zero hk; subst hnil
      simp only [List.nil_append, List.reverse_nil, List.replicate_zero]
      exact (sRun_whileNil rfl).mono (by omega)
        (by simp only [totalLen_state6, List.length_nil]; omega)
  | succ k ih =>
      cases bits with
      | nil => simp at hk
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hk
          simp only [List.cons_append, List.replicate_succ, List.reverse_cons, List.append_assoc]
          have hb : SRun (.pop es0 .nop (.push es2 false) (.push es2 true))
              (state6 (b :: (bs ++ rest)) (List.replicate k true) acc [] [] [])
              (state6 (bs ++ rest) (List.replicate k true) (b :: acc) [] [] [])
              2 (bs.length + rest.length + acc.length + k + 4) := by
            have hin : SRun (if b then .push es2 true else .push es2 false)
                (state6 (bs ++ rest) (List.replicate k true) acc [] [] [])
                (state6 (bs ++ rest) (List.replicate k true) (b :: acc) [] [] [])
                1 (bs.length + rest.length + acc.length + k + 3) := by
              cases b
              · exact (sRun_push_2 false (bs ++ rest) (List.replicate k true) acc [] [] []).mono
                  (by omega) (by simp only [List.length_append, List.length_replicate,
                    List.length_nil]; omega)
              · exact (sRun_push_2 true (bs ++ rest) (List.replicate k true) acc [] [] []).mono
                  (by omega) (by simp only [List.length_append, List.length_replicate,
                    List.length_nil]; omega)
            exact (sRun_popCons rfl (by rw [supd_state6_0]; exact hin)).mono
              (by omega) (by simp only [totalLen_state6, List.length_append, List.length_replicate,
                    List.length_cons, List.length_nil]; omega)
          exact (sRun_whileCons (by rfl : state6 _ (true :: _) acc [] [] [] es1 = true :: _)
            (by rw [supd_state6_1]; exact hb) (ih bs (b :: acc) hk)).mono
            (by omega) (by simp only [totalLen_state6, List.length_append, List.length_replicate,
                  List.length_cons, List.length_nil]; omega)

private theorem expandPrefixS_revMove43 (rest bs : Word) :
    ∀ (k m : Nat),
    SRun (.whilePop es4 (.push es3 false) (.push es3 true))
      (state6 rest [] bs (List.replicate m true) (List.replicate k true) [])
      (state6 rest [] bs (List.replicate (k + m) true) [] [])
      (2 * k + 1) (rest.length + bs.length + k + m + 2) := by
  intro k; induction k with
  | zero =>
      intro m; simp only [List.replicate_zero, Nat.zero_add]
      exact (sRun_whileNil rfl).mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_replicate, List.length_nil]; omega)
  | succ k ih =>
      intro m
      have hb : SRun (.push es3 true)
          (state6 rest [] bs (List.replicate m true) (List.replicate k true) [])
          (state6 rest [] bs (List.replicate (m + 1) true) (List.replicate k true) [])
          1 (rest.length + bs.length + k + m + 2) := by
        have h := sRun_push_3 true rest [] bs (List.replicate m true) (List.replicate k true) []
        rw [← List.replicate_succ] at h
        exact h.mono (by omega) (by simp only [List.length_replicate, List.length_nil]; omega)
      have hst := sRun_whileCons (by rfl : state6 _ _ _ _ (true :: _) _ es4 = true :: _)
        (by rw [supd_state6_4]; exact hb) (ih (m + 1))
      rw [show k + (m + 1) = k + 1 + m by omega] at hst
      exact hst.mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_replicate, List.length_cons, List.length_nil]; omega)

private theorem expandPrefixS_dbl34 (rest bs : Word) :
    ∀ (k m : Nat),
    SRun (.whilePop es3 .nop (.seq (.push es4 true) (.push es4 true)))
      (state6 rest [] bs (List.replicate k true) (List.replicate m true) [])
      (state6 rest [] bs [] (List.replicate (2 * k + m) true) [])
      (3 * k + 1) (rest.length + bs.length + 2 * k + m + 2) := by
  intro k; induction k with
  | zero =>
      intro m; simp only [List.replicate_zero, Nat.mul_zero, Nat.zero_add]
      exact (sRun_whileNil rfl).mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_replicate, List.length_nil]; omega)
  | succ k ih =>
      intro m
      have hb : SRun (.seq (.push es4 true) (.push es4 true))
          (state6 rest [] bs (List.replicate k true) (List.replicate m true) [])
          (state6 rest [] bs (List.replicate k true) (List.replicate (m + 2) true) [])
          2 (rest.length + bs.length + k + m + 2) := by
        have h1 := sRun_push_4 true rest [] bs (List.replicate k true) (List.replicate m true) []
        have h2 := sRun_push_4 true rest [] bs (List.replicate k true) (true :: List.replicate m true) []
        rw [← List.replicate_succ, ← List.replicate_succ] at h2
        exact (h1.seq h2).mono (by omega)
          (by simp only [List.length_replicate, List.length_nil]; omega)
      have hst := sRun_whileCons (by rfl : state6 _ _ _ (true :: _) _ _ es3 = true :: _)
        (by rw [supd_state6_3]; exact hb) (ih (m + 2))
      rw [show 2 * k + (m + 2) = 2 * (k + 1) + m by omega] at hst
      exact hst.mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_replicate, List.length_cons, List.length_nil]; omega)

private theorem expandPrefixS_buildUnary (rest : Word) :
    ∀ (msb : Word) (accVal : Nat),
      let dbl := .seq (.whilePop es4 (.push es3 false) (.push es3 true))
        (.whilePop es3 .nop (.seq (.push es4 true) (.push es4 true)))
      let final := msb.foldl (fun a b => 2 * a + if b then 1 else 0) accVal
      SRun (.whilePop es2 dbl (.seq dbl (.push es4 true)))
        (state6 rest [] msb [] (List.replicate accVal true) [])
        (state6 rest [] [] [] (List.replicate final true) [])
        ((5 * final + 4) * msb.length + 1)
        (rest.length + msb.length + 2 * final + 3) := by
  intro msb; induction msb with
  | nil =>
      intro accVal; simp only [List.foldl_nil, List.length_nil]
      exact (sRun_whileNil rfl).mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_replicate, List.length_nil]; omega)
  | cons b bs ih =>
      intro accVal
      let nextVal := 2 * accVal + if b then 1 else 0
      let final := (b :: bs).foldl (fun a b => 2 * a + if b then 1 else 0) accVal
      have hmono : ∀ (l : Word) (v : Nat), v ≤ l.foldl (fun a c => 2 * a + if c then 1 else 0) v := by
        intro l; induction l with
        | nil => intro _; exact le_rfl
        | cons c cs ihc => intro v; simp only [List.foldl_cons]; exact le_trans (by omega) (ihc _)
      have hnv_le : nextVal ≤ final := hmono bs nextVal
      have hav_le : accVal ≤ nextVal := by dsimp [nextVal]; omega
      let dbl : SProg 6 := .seq (.whilePop es4 (.push es3 false) (.push es3 true))
        (.whilePop es3 .nop (.seq (.push es4 true) (.push es4 true)))
      have hd1 := expandPrefixS_revMove43 rest bs accVal 0; rw [Nat.add_zero] at hd1
      have hd2 := expandPrefixS_dbl34 rest bs accVal 0; rw [Nat.add_zero] at hd2
      have hdbl := hd1.seq hd2
      have hb : SRun (if b then .seq dbl (.push es4 true) else dbl)
          (state6 rest [] bs [] (List.replicate accVal true) [])
          (state6 rest [] bs [] (List.replicate nextVal true) [])
          (5 * accVal + 3) (rest.length + bs.length + 2 * nextVal + 2) := by
        cases b
        · simp only [nextVal, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hdbl.mono (by omega) (by omega)
        · simp only [nextVal, ↓reduceIte]
          have hp := sRun_push_4 true rest [] bs [] (List.replicate (2 * accVal) true) []
          rw [← List.replicate_succ] at hp
          exact (hdbl.seq hp).mono (by omega)
            (by simp only [List.length_replicate, List.length_nil]; omega)
      have hst := sRun_whileCons (by rfl : state6 _ _ (b :: bs) _ _ _ es2 = b :: bs)
        (by rw [supd_state6_2]; exact hb) (ih nextVal)
      have hfin : bs.foldl (fun a c => 2 * a + if c then 1 else 0) nextVal = final := rfl
      rw [hfin] at hst
      change SRun _ _ _ ((5 * final + 4) * (bs.length + 1) + 1) _
      refine hst.mono ?_ (by rw [totalLen_state6]; simp only [List.length_cons, List.length_nil,
        List.length_replicate]; omega)
      have hmul : (5 * final + 4) * bs.length + (5 * accVal + 3) + 1 ≤
          (5 * final + 4) * (bs.length + 1) := by
        rw [Nat.mul_succ]; omega
      omega

private theorem expandPrefixS_copy3 (rest : Word) :
    ∀ (k p q : Nat),
    SRun (.whilePop es3 .nop (.seq (.push es0 true) (.push es4 true)))
      (state6 (List.replicate p true ++ rest) [] [] (List.replicate k true) (List.replicate q true) [])
      (state6 (List.replicate (k + p) true ++ rest) [] [] [] (List.replicate (k + q) true) [])
      (3 * k + 1) (rest.length + 2 * k + p + q + 2) := by
  intro k; induction k with
  | zero =>
      intro p q; simp only [List.replicate_zero, Nat.zero_add]
      exact (sRun_whileNil rfl).mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_append, List.length_replicate,
              List.length_nil]; omega)
  | succ k ih =>
      intro p q
      have hb : SRun (.seq (.push es0 true) (.push es4 true))
          (state6 (List.replicate p true ++ rest) [] [] (List.replicate k true) (List.replicate q true) [])
          (state6 (List.replicate (p + 1) true ++ rest) [] [] (List.replicate k true) (List.replicate (q + 1) true) [])
          2 (rest.length + k + p + q + 2) := by
        have h1 := sRun_push_0 true (List.replicate p true ++ rest) [] [] (List.replicate k true)
          (List.replicate q true) []
        rw [← List.cons_append, ← List.replicate_succ] at h1
        have h2 := sRun_push_4 true (List.replicate (p + 1) true ++ rest) [] [] (List.replicate k true)
          (List.replicate q true) []
        rw [← List.replicate_succ] at h2
        exact (h1.seq h2).mono (by omega)
          (by simp only [List.length_append, List.length_replicate, List.length_nil]; omega)
      have hst := sRun_whileCons (by rfl : state6 _ _ _ (true :: _) _ _ es3 = true :: _)
        (by rw [supd_state6_3]; exact hb) (ih (p + 1) (q + 1))
      rw [show k + (p + 1) = k + 1 + p by omega, show k + (q + 1) = k + 1 + q by omega] at hst
      exact hst.mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_append, List.length_replicate,
              List.length_cons, List.length_nil]; omega)

private theorem expandPrefixS_move40 (rest : Word) :
    ∀ (k p : Nat),
    SRun (.whilePop es4 .nop (.push es0 true))
      (state6 (List.replicate p true ++ rest) [] [] [] (List.replicate k true) [])
      (state6 (List.replicate (k + p) true ++ rest) [] [] [] [] [])
      (2 * k + 1) (rest.length + k + p + 1) := by
  intro k; induction k with
  | zero =>
      intro p; simp only [List.replicate_zero, Nat.zero_add]
      exact (sRun_whileNil rfl).mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_append, List.length_replicate,
              List.length_nil]; omega)
  | succ k ih =>
      intro p
      have hb : SRun (.push es0 true)
          (state6 (List.replicate p true ++ rest) [] [] [] (List.replicate k true) [])
          (state6 (List.replicate (p + 1) true ++ rest) [] [] [] (List.replicate k true) [])
          1 (rest.length + k + p + 1) := by
        have h := sRun_push_0 true (List.replicate p true ++ rest) [] [] [] (List.replicate k true) []
        rw [← List.cons_append, ← List.replicate_succ] at h
        exact h.mono (by omega)
          (by simp only [List.length_append, List.length_replicate, List.length_nil]; omega)
      have hst := sRun_whileCons (by rfl : state6 _ _ _ _ (true :: _) _ es4 = true :: _)
        (by rw [supd_state6_4]; exact hb) (ih (p + 1))
      rw [show k + (p + 1) = k + 1 + p by omega] at hst
      exact hst.mono (by omega)
        (by rw [totalLen_state6]; simp only [List.length_append, List.length_replicate,
              List.length_cons, List.length_nil]; omega)

private theorem foldl_msb_rev_encodeNatBits :
    ∀ (w n acc : Nat),
      ((encodeNatBits w n).reverse).foldl (fun a b => 2 * a + if b then 1 else 0) acc =
        acc * 2 ^ w + n % 2 ^ w := by
  intro w; induction w with
  | zero => intro n acc; simp [encodeNatBits, Nat.mod_one]
  | succ w ih =>
      intro n acc
      have hdiv : n % 2 ^ (w + 1) = n % 2 + 2 * ((n / 2) % 2 ^ w) := by
        let m := 2 ^ w
        have hq : n = 2 * m * (n / 2 / m) + (n % 2 + 2 * ((n / 2) % m)) := by
          have h1 := Nat.div_add_mod n 2
          have h2 := Nat.div_add_mod (n / 2) m
          rw [Nat.mul_assoc]; omega
        have hlt : n % 2 + 2 * ((n / 2) % m) < 2 * m := by
          have hm : 0 < m := Nat.pow_pos Nat.zero_lt_two
          have h1 := Nat.mod_lt n (by decide : 0 < 2)
          have h2 := Nat.mod_lt (n / 2) hm
          omega
        conv_lhs => rw [Nat.pow_succ', hq]
        rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hdec : decide (n % 2 = 1) = false := by rw [hm]; rfl
        simp only [encodeNatBits, hdec, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (n / 2) acc]
        rw [hdiv, hm, Nat.pow_succ]; ring
      · have hdec : decide (n % 2 = 1) = true := by rw [hm]; rfl
        simp only [encodeNatBits, hdec, ↓reduceIte, List.reverse_cons,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (n / 2) acc]
        rw [hdiv, hm, Nat.pow_succ]; ring

private theorem expandPrefixS_spec (t : Nat) (rest : Word) :
    SRun expandPrefixS
      (initSState 5 (UniversalMachineNKt.encodeNatPF t ++ rest))
      (initSState 5 (HeytingRefutationLattice.pairWord (List.replicate t true) rest))
      (7 * t + (5 * t + 11) * bitWidth t + 10)
      (rest.length + 2 * t + 3 * bitWidth t + 6) := by
  let w := bitWidth t
  have hi0 : initSState 5 (UniversalMachineNKt.encodeNatPF t ++ rest) =
      state6 (List.replicate w true ++ [false] ++ (encodeNatBits w t ++ rest)) [] [] [] [] [] := by
    funext i; simp only [UniversalMachineNKt.encodeNatPF, SATCertificate.unary, List.append_assoc, w]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> simp [initSState, state6]
  have hf0 : initSState 5 (HeytingRefutationLattice.pairWord (List.replicate t true) rest) =
      state6 (List.replicate t true ++ (false :: (List.replicate t true ++ rest))) [] [] [] [] [] := by
    funext i; simp only [HeytingRefutationLattice.pairWord, SATCertificate.unary, List.append_assoc]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> simp [initSState, state6]
  rw [hi0, hf0]
  have h1 := expandPrefixS_readUnary w (encodeNatBits w t ++ rest)
  have h2 := expandPrefixS_readBits (encodeNatBits w t) rest [] w (encodeNatBits_length w t)
  rw [List.append_nil] at h2
  have h3 := expandPrefixS_buildUnary rest (encodeNatBits w t).reverse 0
  rw [foldl_msb_rev_encodeNatBits w t 0, Nat.zero_mul, Nat.zero_add,
    Nat.mod_eq_of_lt (lt_two_pow_bitWidth t)] at h3
  have h4a := expandPrefixS_revMove43 rest [] t 0; rw [Nat.add_zero] at h4a
  have h4b := expandPrefixS_copy3 rest t 0 0
  simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at h4b
  have h4c := sRun_push_0 false (List.replicate t true ++ rest) [] [] [] (List.replicate t true) []
  have h4d := expandPrefixS_move40 (false :: (List.replicate t true ++ rest)) t 0
  simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at h4d
  have hall := h1.seq (h2.seq (h3.seq (h4a.seq (h4b.seq (h4c.seq h4d)))))
  have hw_le : (encodeNatBits w t).reverse.length = w := by simp
  refine hall.mono ?_ ?_
  · simp only [hw_le]
    have hmul : 7 * w + (5 * t + 4) * w = (5 * t + 11) * w := by ring
    change 4 * w + 4 + (3 * w + 1 + ((5 * t + 4) * w + 1 +
      (2 * t + 1 + (3 * t + 1 + (1 + (2 * t + 1)))))) ≤ 7 * t + (5 * t + 11) * w + 10
    omega
  · simp only [encodeNatBits_length, hw_le, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
    omega

/-- Standalone 1-exit `BinaryBlock.Block 1` expanding `encodeNatPF t ++ rest` into
`HeytingRefutationLattice.pairWord (List.replicate t true) rest`. -/
def expandPrefixBlock : Block 1 :=
  compileSProg expandPrefixS

/-- Execution lemma for linking `expandPrefixBlock` in front of an arbitrary `BinaryMachine.Program`
transducer `tail`: preserves `evalTransducer tail` output on `pairWord (1^t) rest` within
`O((t + w * (t + 1)) * (|rest| + t + w + 1) + T_tail)` steps. -/
theorem expandPrefixBlock_chain_evalTransducer (tail : BinaryMachine.Program)
    (t : Nat) (rest out : Word) (T_tail : Nat)
    (htail : evalTransducer tail
      (HeytingRefutationLattice.pairWord (List.replicate t true) rest) T_tail = some out) :
    let B := expandPrefixBlock
    let inp := UniversalMachineNKt.encodeNatPF t ++ rest
    evalTransducer (B.chainProgram tail) inp
      (16 * (7 * t + (5 * t + 11) * bitWidth t + 10) *
        (rest.length + 2 * t + 3 * bitWidth t + 13) + T_tail) =
      some out := by
  intro B inp
  obtain ⟨t_s, m_s, ht_s, hm_s, hr_s⟩ := expandPrefixS_spec t rest
  let prog := B.chainProgram tail
  have hinst : Installed B prog 0 (exits1 (B.len + 2)) := PNP.BinaryBlock.chainProgram_installed B tail
  obtain ⟨T_bm, nl', nr', hT_bm, hex_bm⟩ := compileSProg_exec hr_s hinst 0 0
  have hsto_init : ∀ (k : Nat) (x : Word), stoList (initSState k x) = x :: List.replicate k [] := by
    intro k x; apply List.ext_getElem (by simp [stoList])
    intro i _ _; simp only [stoList, List.getElem_map, List.getElem_finRange, initSState]
    cases i with | zero => rfl | succ _ => simp
  have hwar_nil : ∀ k : Nat, warena (List.replicate k []) = blanks k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, warena, ih, wslot]
        simp only [blanks, List.map_nil, List.nil_append, List.singleton_append, List.replicate_succ]
  let outIn := HeytingRefutationLattice.pairWord (List.replicate t true) rest
  have hstart_cfg : BinaryMachine.toConfig (entry B 0 (exits1 (B.len + 2)),
      rView (blanks 0) (warena (stoList (initSState 5 inp)) ++ blanks 1)) =
      BinaryMachine.toConfig (BinaryMachine.initial inp) := by
    have hseq_pos : ∀ {k : Nat} (a b : SProg k),
        0 < (compileSProg a).len → 0 < (compileSProg (.seq a b)).len :=
      fun _ _ ha => Nat.add_pos_left ha _
    have hpos : 0 < B.len :=
      hseq_pos _ _ (hseq_pos _ _ (by decide : 0 < (compileSProg (.push es5 true)).len))
    have hent : entry B 0 (exits1 (B.len + 2)) = 0 := entry_of_pos hpos 0 _
    rw [hent, hsto_init, warena, wslot, hwar_nil, List.append_assoc, List.append_assoc,
      show [none] ++ (blanks 5 ++ blanks 1) = List.replicate 7 none by
        simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]]
    cases inp with
    | nil =>
        rw [show ([].map some ++ List.replicate 7 none : List BinaryMachine.Symbol) =
            none :: List.replicate 6 none by simp]
        simpa [rView, blanks, BinaryMachine.initial] using BinaryTapeCongruence.padding 0 [] [] none 0 6
    | cons b xs =>
        simpa [rView, blanks, BinaryMachine.initial] using
          BinaryTapeCongruence.padding 0 [] (xs.map some) (some b) 0 7
  have hend_cfg : BinaryMachine.toConfig (B.len + 2,
      rView (blanks nl') (warena (stoList (initSState 5 outIn)) ++ blanks (nr' + 1))) =
      BinaryMachine.toConfig (shiftConfig (B.len + 2) (BinaryMachine.initial outIn)) := by
    rw [hsto_init, warena, wslot, hwar_nil, List.append_assoc, List.append_assoc,
      show [none] ++ (blanks 5 ++ blanks (nr' + 1)) = List.replicate (nr' + 7) none by
        simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]
        congr 1; omega]
    cases outIn with
    | nil =>
        rw [show ([].map some ++ List.replicate (nr' + 7) none : List BinaryMachine.Symbol) =
            none :: List.replicate (nr' + 6) none by
          rw [List.map_nil, List.nil_append, show nr' + 7 = (nr' + 6) + 1 by omega,
            List.replicate_succ]]
        simpa [rView, blanks, BinaryMachine.initial, shiftConfig] using
          BinaryTapeCongruence.padding (B.len + 2) [] [] none nl' (nr' + 6)
    | cons b xs =>
        simpa [rView, blanks, BinaryMachine.initial, shiftConfig] using
          BinaryTapeCongruence.padding (B.len + 2) [] (xs.map some) (some b) nl' (nr' + 7)
  obtain ⟨c₀, hc₀_ex, hc₀_cfg⟩ := BinaryTapeCongruence.executes prog hex_bm hstart_cfg
  have hT_tot : T_bm ≤ 16 * (7 * t + (5 * t + 11) * bitWidth t + 10) *
      (rest.length + 2 * t + 3 * bitWidth t + 13) := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht_s) (by omega : m_s + 6 + 1 ≤
      rest.length + 2 * t + 3 * bitWidth t + 13)
    exact le_trans hT_bm hmul
  exact chainProgram_evalTransducer (by omega) hc₀_ex (hc₀_cfg.symm.trans hend_cfg) htail

/-! ## Section 2: Universal `univRun` Composition (`hasBMKtBound_comp_bmPoly`) -/

private theorem core_lookupBMRowW :
    CorePolyTimeFn (fun z => lookupBMRowW (fstWord z) (sndWord z)) :=
  (core_wlGetW core_snd core_fst).of_eq fun z => by
    simp only [lookupBMRowW, wlGetW]

private theorem core_lookupBMCellW :
    CorePolyTimeFn (fun z => lookupBMCellW (fstWord z) (sndWord z)) := by
  have hrow := core_comp core_lookupBMRowW (core_pair (core_fst_of core_fst) core_snd)
  have hhd := core_fst_of (core_snd_of (core_snd_of core_fst))
  exact (core_iteBool (core_eq hhd (core_const (encSym none))) (core_fst_of hrow)
    (core_iteBool (core_eq hhd (core_const (encSym (some false))))
      (core_fst_of (core_snd_of hrow))
      (core_iteBool (core_eq hhd (core_const (encSym (some true))))
        (core_snd_of (core_snd_of hrow)) (core_const [])))).of_eq fun z => by
    simp [lookupBMCellW]

private theorem core_univTickW :
    CorePolyTimeFn (fun z => univTickW (fstWord z) (sndWord z)) := by
  have hcell := core_lookupBMCellW
  have hbody := core_tailW_of hcell
  have hq' := core_fst_of hbody
  have hop := core_snd_of hbody
  have htW := core_snd_of core_fst
  exact core_ite hcell
    (core_iteBool (core_eq hop (core_const [true])) (core_pair hq' (core_comp core_leftTapeW htW))
      (core_iteBool (core_eq hop (core_const [true, true]))
        (core_pair hq' (core_comp core_rightTapeW htW))
        (core_iteBool (core_eq hop (core_const [true, true, true]))
          (core_pair hq' (core_comp (core_writeTapeW none) htW))
          (core_iteBool (core_eq hop (core_const [true, true, true, true]))
            (core_pair hq' (core_comp (core_writeTapeW (some false)) htW))
            (core_iteBool (core_eq hop (core_const [true, true, true, true, true]))
              (core_pair hq' (core_comp (core_writeTapeW (some true)) htW)) core_fst)))))
    core_fst

private theorem lookupBMRowW_enc_opt (p : BinaryMachine.Program) (q : Nat) :
    lookupBMRowW (List.replicate q true) (encBMProg p) =
      match p[q]? with | none => [] | some row => encBMRow p.length row := by
  have hspec := wlGetW_spec (p.map (encBMRow p.length)) q
  change lookupBMRowW (List.replicate q true) (encBMProg p) = _
  rw [show lookupBMRowW (List.replicate q true) (encBMProg p) =
      wlGetW (encodeWordList (p.map (encBMRow p.length))) (List.replicate q true) from rfl,
    hspec, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[q]? <;> rfl

private theorem lookupBMCellW_enc_opt (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    lookupBMCellW (encCfg c) (encBMProg p) =
      encBMCell p.length (BinaryMachine.lookup p c.1 c.2.2.1) := by
  unfold lookupBMCellW BinaryMachine.lookup
  simp only [encCfg, fstWord_pairWord, sndWord_pairWord, lookupBMRowW_enc_opt]
  cases p[c.1]? with
  | none =>
      cases c.2.2.1 with
      | none => rfl
      | some b => cases b <;> rfl
  | some row =>
      cases c.2.2.1 with
      | none => simp [encSym, encBMRow]
      | some b => cases b <;> simp [encSym, encBMRow]

private theorem univTickW_enc_opt (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    univTickW (encCfg c) (encBMProg p) = encCfg (BinaryMachine.tick p (c, 0)).1 := by
  unfold univTickW; rw [lookupBMCellW_enc_opt]; unfold BinaryMachine.tick BinaryMachine.step
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [encBMCell]
  | some ins =>
      rcases ins with ⟨q', op⟩; simp only [Option.bind_some, encBMCell]
      by_cases h0 : op = 0
      · subst h0; simp [BinaryMachine.action]
      · simp only [h0, ↓reduceIte]
        by_cases hv : q' < p.length ∧ 1 ≤ op ∧ op ≤ 5
        · simp only [hv, and_self, ↓reduceIte, List.head?_cons, beq_self_eq_true,
            List.tail_cons, fstWord_pairWord, sndWord_pairWord, encCfg]
          have h1 : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
          rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
            simp [BinaryMachine.action, leftTapeW_enc, rightTapeW_enc, writeTapeW_enc]
        · simp only [hv, ↓reduceIte, List.head?_nil, show (none == some true) = false by rfl,
            Bool.false_eq_true]
          by_cases hlt : q' < p.length
          · have hne : op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 := by omega
            have hact : BinaryMachine.action op c.2 = none := by simp [BinaryMachine.action, hne]
            simp [hlt, hact]
          · simp [hlt]

private theorem lookupBMCellW_len_le (cfgW code : Word) :
    (lookupBMCellW cfgW code).length ≤ code.length := by
  have hfold : ∀ (xs acc : Word), (xs.foldl (fun rem _ => sndWord rem) acc).length ≤ acc.length := by
    intro xs; induction xs with
    | nil => intro acc; exact le_rfl
    | cons _ xs ih => intro acc; exact le_trans (ih _) (sndWord_length_le acc)
  have hrow : (lookupBMRowW (fstWord cfgW) code).length ≤ code.length :=
    le_trans (fstWord_length_le _) (hfold _ _)
  unfold lookupBMCellW; dsimp only; split_ifs
  · exact le_trans (fstWord_length_le _) hrow
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) hrow)
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) hrow)
  · exact Nat.zero_le _

private theorem popSymW_len_le (w : Word) :
    (popSymW w).1.length = 2 ∧ (popSymW w).2.length ≤ w.length := by
  unfold popSymW; split_ifs
  · exact ⟨rfl, Nat.zero_le _⟩
  · refine ⟨rfl, ?_⟩
    cases w with
    | nil => rfl
    | cons _ r =>
        cases r with
        | nil => simp
        | cons _ _ => simp; omega

private theorem univTickW_shape_le (qW l h r code : Word) (hq : qW.length ≤ code.length) :
    ∃ q'W l' h' r',
      univTickW (pairWord qW (pairWord l (pairWord h r))) code =
        pairWord q'W (pairWord l' (pairWord h' r')) ∧
      q'W.length ≤ code.length ∧
      l'.length + h'.length + r'.length ≤ l.length + h.length + r.length + 2 := by
  unfold univTickW; simp only [sndWord_pairWord]
  set cell := lookupBMCellW (pairWord qW (pairWord l (pairWord h r))) code
  have hcl : cell.length ≤ code.length := lookupBMCellW_len_le _ _
  have hq' : (fstWord cell.tail).length ≤ code.length :=
    le_trans (fstWord_length_le _)
      (le_trans (by cases cell <;> simp) hcl)
  have hwr (sym : BinaryMachine.Symbol) :
      ∃ q'W l' h' r',
        pairWord (fstWord cell.tail) (writeTapeW sym (pairWord l (pairWord h r))) =
          pairWord q'W (pairWord l' (pairWord h' r')) ∧ q'W.length ≤ code.length ∧
        l'.length + h'.length + r'.length ≤ l.length + h.length + r.length + 2 :=
    ⟨fstWord cell.tail, l, encSym sym, r,
      by simp only [writeTapeW, fstWord_pairWord, sndWord_pairWord], hq',
      by rcases sym with _ | (_ | _) <;> (simp [encSym]; omega)⟩
  split_ifs
  · refine ⟨fstWord cell.tail, (popSymW l).2, (popSymW l).1, h ++ r,
      by simp only [leftTapeW, fstWord_pairWord, sndWord_pairWord], hq',
      by have := popSymW_len_le l; simp only [List.length_append]; omega⟩
  · refine ⟨fstWord cell.tail, h ++ l, (popSymW r).1, (popSymW r).2,
      by simp only [rightTapeW, fstWord_pairWord, sndWord_pairWord], hq',
      by have := popSymW_len_le r; simp only [List.length_append]; omega⟩
  · exact hwr none
  · exact hwr (some false)
  · exact hwr (some true)
  · exact ⟨qW, l, h, r, rfl, hq, Nat.le_add_right _ 2⟩
  · exact ⟨qW, l, h, r, rfl, hq, Nat.le_add_right _ 2⟩

private def stepTickOpt (_ : Bool) (acc code : Word) : Word :=
  let rem := fstWord acc; let cfgW := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (univTickW cfgW code)

/-- Tagged universal bounded `BinaryMachine` transducer evaluator: returns `true :: out` if
`M` halts on `arg` within `|tU|` steps with output `out`, and `[]` otherwise. -/
def evalBMBoundedOptW (tU code arg : Word) : Word :=
  let cfgW := sndWord (tU.foldl (fun acc b => stepTickOpt b acc code)
    (pairWord tU (encCfg (BinaryMachine.initial arg))))
  if lookupBMCellW cfgW code == [false] then
    let hr := fstWord (sndWord (sndWord cfgW)) ++ sndWord (sndWord (sndWord cfgW))
    true :: (sndWord (hr.foldl (fun a b => readPrefixStep b a hr) (pairWord hr []))).reverse
  else []

/-- Exact correspondence between `evalBMBoundedOptW` and `runBMOutput`. -/
theorem evalBMBoundedOptW_eq (p : BinaryMachine.Program) (arg : Word) (t : Nat) :
    evalBMBoundedOptW (List.replicate t true) (encBMProg p) arg =
      match runBMOutput p arg t with
      | some out => true :: out
      | none => [] := by
  have hfold : ∀ (k m : Nat),
      (List.replicate k true).foldl (fun acc b => stepTickOpt b acc (encBMProg p))
        (pairWord (List.replicate k true)
          (encCfg (BinaryMachine.boundedRun p m (BinaryMachine.initial arg)).1)) =
      pairWord []
        (encCfg (BinaryMachine.boundedRun p (m + k) (BinaryMachine.initial arg)).1) := by
    intro k; induction k with
    | zero => intro m; rfl
    | succ k ih =>
        intro m; rw [List.replicate_succ, List.foldl_cons]
        have hst : stepTickOpt true (pairWord (true :: List.replicate k true)
            (encCfg (BinaryMachine.boundedRun p m (BinaryMachine.initial arg)).1))
            (encBMProg p) =
            pairWord (List.replicate k true)
              (encCfg (BinaryMachine.boundedRun p (m + 1) (BinaryMachine.initial arg)).1) := by
          simp only [stepTickOpt, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, univTickW_enc_opt]
          rw [← tick_fst_indep p _ (BinaryMachine.boundedRun p m (BinaryMachine.initial arg)).2,
            ← BinaryMachine.boundedRun_succ]
        rw [hst]; simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (m + 1)
  rw [← evalTransducer_eq_runBMOutput]
  unfold evalBMBoundedOptW evalTransducer haltWordOutput
  dsimp only
  have hf := hfold t 0
  have h0 : (BinaryMachine.boundedRun p 0 (BinaryMachine.initial arg)).1 =
      BinaryMachine.initial arg := rfl
  rw [h0, Nat.zero_add] at hf
  rw [hf, sndWord_pairWord, lookupBMCellW_enc_opt]
  set final := (BinaryMachine.boundedRun p t (BinaryMachine.initial arg)).1
  have hcell : (encBMCell p.length (BinaryMachine.lookup p final.1 final.2.2.1) == [false]) =
      isHaltConfig p final := by
    unfold isHaltConfig; cases BinaryMachine.lookup p final.1 final.2.2.1 with
    | none => rfl
    | some ins =>
        rcases ins with ⟨q', op⟩; unfold encBMCell
        by_cases h0 : op = 0
        · subst h0; simp
        · simp only [h0, ↓reduceIte, beq_false_of_ne h0]; split_ifs <;> rfl
  rw [hcell]
  cases isHaltConfig p final with
  | false => simp
  | true =>
      simp only [↓reduceIte]
      have hst : fstWord (sndWord (sndWord (encCfg final))) ++
          sndWord (sndWord (sndWord (encCfg final))) =
          encSymList (final.2.2.1 :: final.2.2.2) := by simp [encCfg, encSymList]
      rw [hst, foldl_readPrefixStep_enc (final.2.2.1 :: final.2.2.2) _ [] _
        (by rw [encSymList_length]; omega)]
      simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse]; rfl

private theorem core_evalBMBoundedOptW {ft fc fa : Word → Word}
    (ht : CorePolyTimeFn ft) (hc : CorePolyTimeFn fc) (ha : CorePolyTimeFn fa) :
    CorePolyTimeFn (fun x => evalBMBoundedOptW (ft x) (fc x) (fa x)) := by
  rcases ht with ⟨wt⟩; rcases hc with ⟨wc⟩; rcases ha with ⟨wa⟩
  have ht' : CorePolyTimeFn ft := ⟨wt⟩
  have hc' : CorePolyTimeFn fc := ⟨wc⟩
  have ha' : CorePolyTimeFn fa := ⟨wa⟩
  have hstep : CorePolyTimeFn (fun p =>
      stepTickOpt ((fstWord p).headD false) (fstWord (sndWord p)) (fc (sndWord (sndWord p)))) := by
    have hacc := core_fst_of core_snd; have hx := core_snd_of core_snd
    exact (core_iteBool (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_comp core_univTickW (core_pair (core_snd_of hacc) (core_comp hc' hx))))).of_eq
      fun p => by simp [stepTickOpt]
  let kB := max (max wt.deg wc.deg) wa.deg
  let cB := 10 * wt.coeff + 2 * wc.coeff + 8 * wa.coeff + 20
  let Inv : Word → Word → Prop := fun x acc =>
    ∃ m rem qW l h r, m ≤ (ft x).length ∧ rem.length = (ft x).length - m ∧
      acc = pairWord rem (pairWord qW (pairWord l (pairWord h r))) ∧
      qW.length ≤ (fc x).length ∧ l.length + h.length + r.length ≤ 2 * (fa x).length + 2 + 2 * m
  have hinit := core_pair ht' (core_comp core_initCfgW ha')
  have hloop : CorePolyTimeFn (fun x =>
      (ft x).foldl (fun acc b => stepTickOpt b acc (fc x))
        (pairWord (ft x) (encCfg (BinaryMachine.initial (fa x))))) := by
    refine core_loopBits_bounded ht' hinit hstep Inv cB kB ?_ ?_
    · intro x
      refine ⟨0, ft x, [], [], encSym ((fa x).map some |>.head?.getD none),
        encSymList ((fa x).map some |>.tail), Nat.zero_le _, by simp, rfl, Nat.zero_le _, ?_⟩
      cases fa x with
      | nil => simp [encSym, encSymList_length]
      | cons b _ => cases b <;> (simp [encSym, encSymList_length]; omega)
    · intro x _ acc ⟨m, rem, qW, l, h, r, hm, hrem, hacc, hq, hlhr⟩; subst hacc; constructor
      · have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hft : (ft x).length ≤ wt.coeff * (x.length + 1) ^ kB :=
          (wt.toPolyWitness.len_le x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_left _ _))))
        have hfc : (fc x).length ≤ wc.coeff * (x.length + 1) ^ kB :=
          (wc.toPolyWitness.len_le x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_left _ _))))
        have hfa : (fa x).length ≤ wa.coeff * (x.length + 1) ^ kB :=
          (wa.toPolyWitness.len_le x).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hn (le_max_right _ _)))
        have h1kB := nat_pow_pos hn kB
        simp only [pairWord_length]; dsimp only [cB]
        simp only [Nat.add_mul, Nat.mul_assoc]; omega
      · cases rem with
        | nil =>
            refine ⟨m, [], qW, l, h, r, hm, hrem, ?_, hq, hlhr⟩
            simp only [stepTickOpt, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        | cons _ rs =>
            obtain ⟨q'W, l', h', r', hut, hq', hl'⟩ := univTickW_shape_le qW l h r (fc x) hq
            simp only [List.length_cons] at hrem
            refine ⟨m + 1, rs, q'W, l', h', r', by omega, by omega, ?_, hq', by omega⟩
            simp only [stepTickOpt, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, hut]
  have hcfg := core_snd_of hloop
  have hcond := core_eq (core_comp core_lookupBMCellW (core_pair hcfg hc')) (core_const [false])
  have hhr := core_append (core_fst_of (core_snd_of (core_snd_of hcfg)))
    (core_snd_of (core_snd_of (core_snd_of hcfg)))
  exact (core_iteBool hcond (core_consBit_of (core_comp core_extractTapeWord hhr) true)
    (core_const [])).of_eq fun x => by
    unfold evalBMBoundedOptW; simp only [fstWord_pairWord, sndWord_pairWord]

private theorem evalBMBoundedOptW_head_length_le (tU code arg out : Word)
    (h : evalBMBoundedOptW tU code arg = true :: out) :
    out.length ≤ 2 * arg.length + 2 * tU.length + 2 := by
  have hrev_le : ∀ (xs rem acc u : Word),
      (sndWord (xs.foldl (fun a b => readPrefixStep b a u) (pairWord rem acc))).length ≤
        rem.length + acc.length := by
    intro xs; induction xs with
    | nil => intro rem acc _; simp [sndWord_pairWord]
    | cons b₀ xs ih =>
        intro rem acc u; rw [List.foldl_cons]
        cases rem with
        | nil =>
            rw [show readPrefixStep b₀ (pairWord [] acc) u = pairWord [] acc by
              simp [readPrefixStep]]
            simpa using ih [] acc u
        | cons b bs =>
            cases b
            · rw [show readPrefixStep b₀ (pairWord (false :: bs) acc) u = pairWord [] acc by
                simp [readPrefixStep]]
              have := ih [] acc u
              simp only [List.length_nil, Nat.zero_add, List.length_cons] at this ⊢
              omega
            · rw [show readPrefixStep b₀ (pairWord (true :: bs) acc) u =
                  pairWord bs.tail (bs.headD false :: acc) by simp [readPrefixStep]]
              have := ih bs.tail (bs.headD false :: acc) u
              cases bs <;> simp only [List.tail_nil, List.tail_cons, List.headD_nil,
                List.headD_cons, List.length_nil, List.length_cons] at this ⊢ <;> omega
  have hfold_shape : ∀ (xs : Word) (qW l h r : Word), qW.length ≤ code.length →
      ∃ q'W l' h' r',
        sndWord (xs.foldl (fun acc b => stepTickOpt b acc code)
          (pairWord xs (pairWord qW (pairWord l (pairWord h r))))) =
          pairWord q'W (pairWord l' (pairWord h' r')) ∧
        l'.length + h'.length + r'.length ≤ l.length + h.length + r.length + 2 * xs.length := by
    intro xs; induction xs with
    | nil =>
        intro qW l h r _; exact ⟨qW, l, h, r, by simp [sndWord_pairWord], by omega⟩
    | cons b xs ih =>
        intro qW l h r hq
        rw [List.foldl_cons]
        simp only [stepTickOpt, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        obtain ⟨q1, l1, h1, r1, hut, hq1, hl1⟩ := univTickW_shape_le qW l h r code hq
        rw [hut]
        obtain ⟨q2, l2, h2, r2, hst, hl2⟩ := ih q1 l1 h1 r1 hq1
        exact ⟨q2, l2, h2, r2, hst, by simp only [List.length_cons]; omega⟩
  have hinit_le : (encSym ((arg.map some).head?.getD none)).length +
      (encSymList (arg.map some).tail).length ≤ 2 * arg.length + 2 := by
    cases arg with
    | nil => simp [encSym, encSymList_length]
    | cons hd tl => cases hd <;> simp [encSym, encSymList_length] <;> omega
  have hinit_eq : encCfg (BinaryMachine.initial arg) =
      pairWord [] (pairWord [] (pairWord (encSym ((arg.map some).head?.getD none))
        (encSymList (arg.map some).tail))) := rfl
  obtain ⟨q', l', h', r', hcfg, hl'⟩ := hfold_shape tU [] []
    (encSym ((arg.map some).head?.getD none)) (encSymList (arg.map some).tail) (Nat.zero_le _)
  unfold evalBMBoundedOptW at h; rw [← hinit_eq] at hcfg; rw [hcfg] at h
  dsimp only at h; split at h
  · cases Option.some.inj (congrArg List.tail? h)
    simp only [List.length_reverse, fstWord_pairWord, sndWord_pairWord]
    have hr := hrev_le (h' ++ r') (h' ++ r') [] (h' ++ r')
    simp only [List.length_nil, Nat.add_zero, List.length_append] at hr
    simp only [List.length_nil, Nat.zero_add] at hl'
    omega
  · cases h

/-! ### Subsection 2B: Polynomial-Time `parseNatPF` and `parseBM` Evaluators -/

private def parseUnaryStep (st : Word) (_ : Nat) : Word :=
  let mode := fstWord st; let wU := fstWord (sndWord st); let rem := sndWord (sndWord st)
  if mode == [true] then
    if rem.isEmpty then pairWord [] (pairWord [] [])
    else if rem.headD false then pairWord [true] (pairWord (true :: wU) rem.tail)
    else pairWord [false] (pairWord wU rem.tail)
  else st

private def parseUnaryW (xs : Word) : Word :=
  let res := (List.range xs.length).foldl parseUnaryStep (pairWord [true] (pairWord [] xs))
  if fstWord res == [false] then pairWord [true] (sndWord res)
  else pairWord [] (pairWord [] [])

private theorem parseUnaryStep_append (w : Nat) (rest : Word) (k : Nat) :
    (List.range k).foldl parseUnaryStep
      (pairWord [true] (pairWord [] (List.replicate w true ++ [false] ++ rest))) =
      if k ≤ w then
        pairWord [true] (pairWord (List.replicate k true)
          (List.replicate (w - k) true ++ [false] ++ rest))
      else
        pairWord [false] (pairWord (List.replicate w true) rest) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hkw : k ≤ w
      · simp only [hkw, ↓reduceIte]
        by_cases hlt : k < w
        · have hk1 : k + 1 ≤ w := hlt
          have hsub : w - k = (w - (k + 1)) + 1 := by omega
          rw [hsub, List.replicate_succ, List.cons_append, List.cons_append]
          simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
            ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, List.headD_cons,
            List.tail_cons, hk1]
          rw [← List.replicate_succ]
        · have hkeq : k = w := by omega
          subst hkeq; simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.cons_append]
          have hk1 : ¬ (k + 1 ≤ k) := by omega
          simp only [parseUnaryStep, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
            ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, List.headD_cons,
            Bool.false_eq_true, List.tail_cons, hk1]
      · have hk1 : ¬ (k + 1 ≤ w) := by omega
        simp only [hkw, hk1, ↓reduceIte, parseUnaryStep, fstWord_pairWord,
          show ([false] == [true]) = false by rfl, Bool.false_eq_true]

private theorem parseUnaryW_append (w : Nat) (rest : Word) :
    parseUnaryW (SATCertificate.unary w ++ rest) =
      pairWord [true] (pairWord (List.replicate w true) rest) := by
  unfold parseUnaryW SATCertificate.unary
  have hf := parseUnaryStep_append w rest (List.replicate w true ++ [false] ++ rest).length
  have hnot : ¬ ((List.replicate w true ++ [false] ++ rest).length ≤ w) := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  rw [hf]; simp

private theorem core_parseUnaryW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => parseUnaryW (f u)) := by
  let stepFn : Word → Word → Word → Word := fun _ _ st => parseUnaryStep st 0
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_snd_of core_snd
    have hmode := core_fst_of hst
    have hwU := core_fst_of (core_snd_of hst)
    have hrem := core_snd_of (core_snd_of hst)
    exact (core_iteBool (core_eq hmode (core_const [true]))
      (core_iteBool (core_isNil_of hrem)
        (core_const (pairWord [] (pairWord [] [])))
        (core_iteBool (core_headBitBool hrem)
          (core_pair (core_const [true]) (core_pair (core_consBit_of hwU true) (core_tailW_of hrem)))
          (core_pair (core_const [false]) (core_pair hwU (core_tailW_of hrem)))))
      hst).of_eq fun p => by
        dsimp only [stepFn, parseUnaryStep]
        by_cases hm : fstWord (sndWord (sndWord p)) == [true]
        · simp only [hm, ↓reduceIte]
          cases sndWord (sndWord (sndWord (sndWord p))) with
          | nil => simp
          | cons b tl =>
              cases b <;> simp [PNP.HiraharaBerlekampWelchCore.headBitBool]
        · simp [hm]
  rcases hf with ⟨wf⟩; have hf' : CorePolyTimeFn f := ⟨wf⟩
  let Inv : Word → Nat → Word → Prop := fun u _ st =>
    ∃ mode wU rem, st = pairWord mode (pairWord wU rem) ∧
      mode.length ≤ 1 ∧ wU.length + rem.length ≤ (f u).length
  have hfold := PNP.ImpagliazzoFiveWorldsCore.core_boundedIndexFold hf'
    (core_pair (core_const [true]) (core_pair (core_const []) hf'))
    hstep Inv (3 * wf.coeff + 4) wf.deg
    (fun u => ⟨[true], [], f u, rfl, by simp, by simp⟩)
    (fun u k st _ ⟨mode, wU, rem, hst, hm, hlen⟩ => by
      subst hst; dsimp only [stepFn, parseUnaryStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hmode : mode == [true]
      · simp only [hmode, ↓reduceIte]
        cases rem with
        | nil => exact ⟨[], [], [], rfl, by simp, by simp⟩
        | cons b tl =>
            cases b
            · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons]
              exact ⟨[false], wU, tl, rfl, by simp, by simp only [List.length_cons] at hlen; omega⟩
            · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons]
              exact ⟨[true], true :: wU, tl, rfl, by simp,
                by simp only [List.length_cons] at hlen ⊢; omega⟩
      · simp only [hmode, Bool.false_eq_true, ↓reduceIte]
        exact ⟨mode, wU, rem, rfl, hm, hlen⟩)
    (fun u _ st ⟨mode, wU, rem, hst, hm, hlen⟩ => by
      subst hst
      have h1 := nat_pow_pos (show 0 < u.length + 1 from Nat.succ_pos _) wf.deg
      have hfu := wf.toPolyWitness.len_le u
      simp only [pairWord_length]; rw [Nat.add_mul, Nat.mul_assoc]; omega)
  have heq_f : ∀ u, (List.range (f u).length).foldl
      (fun st k => stepFn u (List.replicate k true) st)
      (pairWord [true] (pairWord [] (f u))) =
      (List.range (f u).length).foldl parseUnaryStep (pairWord [true] (pairWord [] (f u))) := by
    intro u
    refine congrArg (fun fn => (List.range (f u).length).foldl fn _) ?_
    funext st k; rfl
  exact (core_iteBool (core_eq (core_fst_of hfold) (core_const [false]))
    (core_pair (core_const [true]) (core_snd_of hfold))
    (core_const (pairWord [] (pairWord [] [])))).of_eq fun u => by
    dsimp only [parseUnaryW]; rw [heq_f]

private def parseNatPFClampedW (capU xs : Word) : Word :=
  let u := parseUnaryW xs
  let ok₁ := fstWord u
  let wU := fstWord (sndWord u)
  let tail₁ := sndWord (sndWord u)
  if ok₁ == [true] && unaryLe wU (List.replicate tail₁.length true) then
    pairWord [true] (pairWord (binToUnaryClampedW capU wU tail₁) (dropUnary wU tail₁))
  else pairWord [] (pairWord [] [])

private theorem binToUnaryClampedW_length_le (capU wU bW : Word) :
    (binToUnaryClampedW capU wU bW).length ≤ capU.length := by
  dsimp only [binToUnaryClampedW]
  have hgen : ∀ (L : List Nat) (acc : Word), acc.length ≤ capU.length →
      (L.foldl (fun acc j =>
        let remW := dropUnary (List.replicate (j + 1) true) wU
        let bit := (dropUnary remW bW).headD false
        let nxt := if bit then acc ++ acc ++ [true] else acc ++ acc
        if unaryLe nxt capU then nxt else capU) acc).length ≤ capU.length := by
    intro L; induction L with
    | nil => intro acc hacc; exact hacc
    | cons j L ih =>
        intro acc _; rw [List.foldl_cons]; apply ih
        dsimp only
        cases hbit : (dropUnary (dropUnary (List.replicate (j + 1) true) wU) bW).headD false
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hle
          · simp only [unaryLe_eq, decide_eq_true_eq] at hle; exact hle
          · exact le_rfl
        · simp only [↓reduceIte]
          split_ifs with hle
          · simp only [unaryLe_eq, decide_eq_true_eq] at hle; exact hle
          · exact le_rfl
  exact hgen _ [] (Nat.zero_le _)

private theorem binToUnaryClampedW_replicate_eq {C : Nat} (hC : 1 ≤ C) {wU bW : Word}
    (hw : wU.length ≤ bW.length) :
    binToUnaryClampedW (List.replicate C true) wU bW =
      List.replicate (min C (decodeNatBits (bW.take wU.length))) true := by
  let capU := List.replicate C true
  let w := wU.length
  let step := fun (acc : Word) (j : Nat) =>
    let remW := dropUnary (List.replicate (j + 1) true) wU
    let bit := (dropUnary remW bW).headD false
    let nxt := if bit then acc ++ acc ++ [true] else acc ++ acc
    if unaryLe nxt capU then nxt else capU
  have hinv : ∀ m ≤ w,
      (List.range m).foldl step [] =
        List.replicate (min C (decodeNatBits ((bW.take w).drop (w - m)))) true := by
    intro m hm; induction m with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
        have hlen : (bW.take w).length = w := List.length_take_of_le hw
        rw [List.drop_eq_nil_of_le (by omega)]
        simp [decodeNatBits]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm)]
        dsimp only [step]
        have hrem_len : (dropUnary (List.replicate (m + 1) true) wU).length = w - (m + 1) := by
          rw [dropUnary_eq, List.length_replicate, List.length_drop]
        have hdrop_eq : dropUnary (dropUnary (List.replicate (m + 1) true) wU) bW =
            bW.drop (w - (m + 1)) := by rw [dropUnary_eq, hrem_len]
        have hidx_lt : w - (m + 1) < bW.length := by omega
        have hidx_take : w - (m + 1) < (bW.take w).length := by
          rw [List.length_take_of_le hw]; omega
        rw [hdrop_eq, List.drop_eq_getElem_cons hidx_lt, List.headD_cons]
        have htake_drop : (bW.take w).drop (w - (m + 1)) =
            bW[w - (m + 1)] :: (bW.take w).drop (w - m) := by
          have h1 := List.drop_eq_getElem_cons hidx_take
          rw [List.getElem_take, show w - (m + 1) + 1 = w - m by omega] at h1
          exact h1
        rw [htake_drop]
        let v := decodeNatBits ((bW.take w).drop (w - m))
        let b := bW[w - (m + 1)]
        let v' := 2 * v + if b then 1 else 0
        have hv' : decodeNatBits (b :: (bW.take w).drop (w - m)) = v' := by
          dsimp only [v', v, decodeNatBits]
          cases b with
          | false => simp
          | true => simp; omega
        rw [hv']
        have hnxt : (if b = true then List.replicate (min C v) true ++ List.replicate (min C v) true ++ [true]
            else List.replicate (min C v) true ++ List.replicate (min C v) true) =
            List.replicate (2 * min C v + if b then 1 else 0) true := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, show [true] = List.replicate 1 true from rfl,
            ← List.replicate_add] <;> congr 1 <;> omega
        rw [hnxt, unaryLe_eq, List.length_replicate, List.length_replicate]
        by_cases hC_le : C ≤ v
        · have hm1 : min C v = C := Nat.min_eq_left hC_le
          have hm2 : min C v' = C := Nat.min_eq_left (by dsimp [v']; omega)
          have hnot : ¬ (2 * min C v + (if b then 1 else 0) ≤ C) := by
            rw [hm1]; cases b <;> simp <;> omega
          simp [hnot, hm2, capU]
        · have hlt : v < C := Nat.lt_of_not_ge hC_le
          have hm1 : min C v = v := Nat.min_eq_right (Nat.le_of_lt hlt)
          rw [hm1]
          by_cases hv'_le : v' ≤ C
          · have hm2 : min C v' = v' := Nat.min_eq_right hv'_le
            rw [hm2]; simp [v', hv'_le]
          · have hm2 : min C v' = C := Nat.min_eq_left (Nat.le_of_not_ge hv'_le)
            have hnot : ¬ (2 * v + (if b then 1 else 0) ≤ C) := by
              dsimp only [v'] at hv'_le; exact hv'_le
            rw [hm2]; simp [hnot, capU]
  simpa [binToUnaryClampedW, step, w, capU] using hinv w (Nat.le_refl w)

private theorem parseNatPFClampedW_append {C : Nat} (hC : 1 ≤ C) (n : Nat) (rest : Word) :
    parseNatPFClampedW (List.replicate C true) (UniversalMachineNKt.encodeNatPF n ++ rest) =
      pairWord [true] (pairWord (List.replicate (min C n) true) rest) := by
  unfold parseNatPFClampedW UniversalMachineNKt.encodeNatPF
  rw [List.append_assoc, parseUnaryW_append]
  dsimp only
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have hw_le : (List.replicate (bitWidth n) true).length ≤ (encodeNatBits (bitWidth n) n ++ rest).length := by
    simp [encodeNatBits_length]
  have hle_b : unaryLe (List.replicate (bitWidth n) true)
      (List.replicate (encodeNatBits (bitWidth n) n ++ rest).length true) = true := by
    rw [unaryLe_eq, List.length_replicate, List.length_replicate]
    simpa only [List.length_replicate] using decide_eq_true hw_le
  simp only [beq_self_eq_true, hle_b, Bool.true_and, ↓reduceIte]
  rw [binToUnaryClampedW_replicate_eq hC hw_le, dropUnary_eq, List.length_replicate,
    List.take_append_of_le_length (by rw [encodeNatBits_length]),
    List.take_of_length_le (by rw [encodeNatBits_length]),
    decodeNatBits_encodeNatBits, Nat.mod_eq_of_lt (lt_two_pow_bitWidth n),
    List.drop_append_of_le_length (by rw [encodeNatBits_length]),
    List.drop_of_length_le (by rw [encodeNatBits_length]), List.nil_append]

private theorem parseNatPFClampedW_len_le (capU xs : Word) :
    let res := parseNatPFClampedW capU xs
    (fstWord (sndWord res)).length ≤ capU.length ∧ (sndWord (sndWord res)).length ≤ xs.length := by
  have hpu_rem : (sndWord (sndWord (parseUnaryW xs))).length ≤ xs.length := by
    have hinv : ∀ (L : List Nat) (st : Word),
        (sndWord (sndWord st)).length ≤ xs.length →
        (sndWord (sndWord (L.foldl parseUnaryStep st))).length ≤ xs.length := by
      intro L; induction L with
      | nil => intro _ h; exact h
      | cons _ L ih =>
          intro st h; rw [List.foldl_cons]; apply ih
          dsimp only [parseUnaryStep]; split_ifs
          · simp [sndWord_pairWord]
          · cases hrem : sndWord (sndWord st) with
            | nil => simp_all
            | cons _ tl => simp_all [sndWord_pairWord]; omega
          · cases hrem : sndWord (sndWord st) with
            | nil => simp_all
            | cons _ tl => simp_all [sndWord_pairWord]; omega
          · exact h
    unfold parseUnaryW; dsimp only; split_ifs
    · simp only [sndWord_pairWord]
      exact hinv _ (pairWord [true] (pairWord [] xs)) (by simp [sndWord_pairWord])
    · simp [sndWord_pairWord]
  unfold parseNatPFClampedW; dsimp only; split_ifs
  · refine ⟨by simp [fstWord_pairWord, sndWord_pairWord, binToUnaryClampedW_length_le],
      by simp [sndWord_pairWord, dropUnary_eq, List.length_drop]; omega⟩
  · simp [fstWord_pairWord, sndWord_pairWord]

private theorem core_parseNatPFClampedW {fc fx : Word → Word}
    (hc : CorePolyTimeFn fc) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => parseNatPFClampedW (fc u) (fx u)) := by
  have hu := core_parseUnaryW hx
  have hok₁ := core_fst_of hu
  have hwU := core_fst_of (core_snd_of hu)
  have htail₁ := core_snd_of (core_snd_of hu)
  have hcond1 := core_eq hok₁ (core_const [true])
  have hcond2 := core_unaryLe hwU (PNP.ImpagliazzoFiveWorldsCore.core_unaryId htail₁)
  have hcond : CorePolyTimeFn (fun u =>
      [(fstWord (parseUnaryW (fx u)) == [true]) &&
        unaryLe (fstWord (sndWord (parseUnaryW (fx u))))
          (List.replicate (sndWord (sndWord (parseUnaryW (fx u)))).length true)]) :=
    (core_iteBool hcond1 hcond2 (core_const [false])).of_eq fun u => by
      cases fstWord (parseUnaryW (fx u)) == [true] <;> rfl
  have hval := core_binToUnaryClampedW hc hwU htail₁
  have htail₂ := PNP.ImpagliazzoFiveWorldsCore.core_dropUnary hwU htail₁
  exact (core_iteBool hcond
    (core_pair (core_const [true]) (core_pair hval htail₂))
    (core_const (pairWord [] (pairWord [] [])))).of_eq fun u => by
    dsimp only [parseNatPFClampedW]

private theorem encodeInstruction_length_ge_six (ins : BinaryMachine.Instruction) :
    6 ≤ (UniversalMachineNKt.encodeInstruction ins).length := by
  have h1 := UniversalMachineNKt.encodeNatPF_length_ge_three ins.1
  have h2 := UniversalMachineNKt.encodeNatPF_length_ge_three ins.2
  simp only [UniversalMachineNKt.encodeInstruction, List.length_append]; omega

private theorem encodeInstructionList_length_ge (row : List BinaryMachine.Instruction) :
    row.length ≤ (UniversalMachineNKt.encodeInstructionList row).length := by
  induction row with
  | nil => rfl
  | cons ins rs ih =>
      simp only [UniversalMachineNKt.encodeInstructionList, List.flatMap_cons,
        List.length_append, List.length_cons]
      have := encodeInstruction_length_ge_six ins
      dsimp only [UniversalMachineNKt.encodeInstructionList] at ih
      omega

private theorem encodeRow_length_ge_three (row : List BinaryMachine.Instruction) :
    3 ≤ (UniversalMachineNKt.encodeRow row).length := by
  have h := UniversalMachineNKt.encodeNatPF_length_ge_three row.length
  simp only [UniversalMachineNKt.encodeRow, List.length_append]; omega

private theorem encodeRowList_length_ge (M : BinaryMachine.Program) :
    M.length ≤ (UniversalMachineNKt.encodeRowList M).length := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
      simp only [UniversalMachineNKt.encodeRowList, List.flatMap_cons,
        List.length_append, List.length_cons]
      have := encodeRow_length_ge_three r
      dsimp only [UniversalMachineNKt.encodeRowList] at ih
      omega

private def encBMCellU (capRowsU q'U opU : Word) : Word :=
  if opU.isEmpty then [false]
  else if unaryLe (true :: q'U) capRowsU.tail then
    if opU == [true, true, true, true, true, true] then []
    else true :: pairWord q'U opU
  else []

private theorem encBMCellU_eq {n q' op : Nat} :
    encBMCellU (List.replicate (n + 1) true) (List.replicate (min (n + 1) q') true)
      (List.replicate (min 6 op) true) = encBMCell n (some (q', op)) := by
  unfold encBMCellU encBMCell
  simp only [List.tail_replicate, List.isEmpty_replicate, Nat.min_eq_zero_iff,
    decide_eq_true_iff, unaryLe_eq, List.length_cons, List.length_replicate]
  by_cases h0 : op = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases hv : q' < n ∧ 1 ≤ op ∧ op ≤ 5
    · have hmq : min (n + 1) q' = q' := Nat.min_eq_right (by omega)
      have hmo : min 6 op = op := Nat.min_eq_right (by omega)
      have hq'n : q' + 1 ≤ n := by omega
      have hne6 : ¬ (List.replicate op true == [true, true, true, true, true, true]) := by
        intro heq
        have := congrArg List.length (eq_of_beq heq)
        simp at this; omega
      simp [hv, hmq, hmo, hq'n, hne6]
    · simp only [hv, ↓reduceIte]
      by_cases hqn : q' + 1 ≤ n
      · have hmq : min (n + 1) q' = q' := Nat.min_eq_right (by omega)
        have hop6 : 6 ≤ op := by omega
        have hmo : min 6 op = 6 := Nat.min_eq_left hop6
        have hrep6 : List.replicate 6 true = [true, true, true, true, true, true] := rfl
        simp [hmq, hmo, hqn, hrep6]
      · have hnot : ¬ (min (n + 1) q' + 1 ≤ n) := by omega
        simp [hnot]

private def parseRowStep (capRowsU st : Word) : Word :=
  let ok := fstWord st
  let cntU := fstWord (sndWord st)
  let c3 := fstWord (sndWord (sndWord st))
  let stream := sndWord (sndWord (sndWord st))
  if ok == [true] then
    let rq := parseNatPFClampedW capRowsU stream
    if fstWord rq == [true] then
      let q'U := fstWord (sndWord rq)
      let s₁ := sndWord (sndWord rq)
      let ro := parseNatPFClampedW [true, true, true, true, true, true] s₁
      if fstWord ro == [true] then
        let opU := fstWord (sndWord ro)
        let s₂ := sndWord (sndWord ro)
        let cell := encBMCellU capRowsU q'U opU
        let c0 := fstWord c3; let c1 := fstWord (sndWord c3); let c2 := sndWord (sndWord c3)
        let c3' := if cntU.isEmpty then pairWord cell (pairWord c1 c2)
          else if cntU == [true] then pairWord c0 (pairWord cell c2)
          else if cntU == [true, true] then pairWord c0 (pairWord c1 cell)
          else c3
        let cntU' := if unaryLe (true :: cntU) [true, true, true] then true :: cntU else cntU
        pairWord [true] (pairWord cntU' (pairWord c3' s₂))
      else pairWord [] (pairWord [] (pairWord (pairWord [] (pairWord [] [])) []))
    else pairWord [] (pairWord [] (pairWord (pairWord [] (pairWord [] [])) []))
  else st

private def parseRowW (capRowsU xs : Word) : Word :=
  let rn := parseNatPFClampedW (List.replicate xs.length true) xs
  if fstWord rn == [true] then
    let lenU := fstWord (sndWord rn)
    let s₀ := sndWord (sndWord rn)
    let init := pairWord [true] (pairWord [] (pairWord (pairWord [] (pairWord [] [])) s₀))
    let res := (List.range lenU.length).foldl (fun st _ => parseRowStep capRowsU st) init
    if fstWord res == [true] then
      pairWord [true] (pairWord (fstWord (sndWord (sndWord res)))
        (sndWord (sndWord (sndWord res))))
    else pairWord [] (pairWord [] [])
  else pairWord [] (pairWord [] [])

private theorem parseRowStep_bounds_step (capRowsU xs st : Word)
    (hinv : ∃ ok cnt c0 c1 c2 str,
      st = pairWord ok (pairWord cnt (pairWord (pairWord c0 (pairWord c1 c2)) str)) ∧
      ok.length ≤ 1 ∧ cnt.length ≤ 3 ∧
      c0.length ≤ 2 * capRowsU.length + 14 ∧
      c1.length ≤ 2 * capRowsU.length + 14 ∧
      c2.length ≤ 2 * capRowsU.length + 14 ∧
      str.length ≤ xs.length) :
    ∃ ok' cnt' c0' c1' c2' str',
      parseRowStep capRowsU st =
        pairWord ok' (pairWord cnt' (pairWord (pairWord c0' (pairWord c1' c2')) str')) ∧
      ok'.length ≤ 1 ∧ cnt'.length ≤ 3 ∧
      c0'.length ≤ 2 * capRowsU.length + 14 ∧
      c1'.length ≤ 2 * capRowsU.length + 14 ∧
      c2'.length ≤ 2 * capRowsU.length + 14 ∧
      str'.length ≤ xs.length := by
  rcases hinv with ⟨ok, cnt, c0, c1, c2, str, hst, hok, hcnt, hc0, hc1, hc2, hstr⟩
  subst hst; unfold parseRowStep; simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases hok1 : ok == [true]
  · simp only [hok1, ↓reduceIte]
    have hql := (parseNatPFClampedW_len_le capRowsU str).1
    have hqsl := (parseNatPFClampedW_len_le capRowsU str).2
    generalize parseNatPFClampedW capRowsU str = rq at hql hqsl ⊢
    by_cases hrq1 : fstWord rq == [true]
    · simp only [hrq1, ↓reduceIte]
      have hol := (parseNatPFClampedW_len_le [true, true, true, true, true, true]
        (sndWord (sndWord rq))).1
      have hosl := (parseNatPFClampedW_len_le [true, true, true, true, true, true]
        (sndWord (sndWord rq))).2
      generalize parseNatPFClampedW [true, true, true, true, true, true]
        (sndWord (sndWord rq)) = ro at hol hosl ⊢
      by_cases hro1 : fstWord ro == [true]
      · simp only [hro1, ↓reduceIte]
        have hcell : (encBMCellU capRowsU (fstWord (sndWord rq)) (fstWord (sndWord ro))).length ≤
            2 * capRowsU.length + 14 := by
          unfold encBMCellU; split_ifs
          · simp
          · simp
          · simp only [List.length_cons, List.length_nil] at hol
            simp only [List.length_cons, pairWord_length]; omega
          · simp
        let cell := encBMCellU capRowsU (fstWord (sndWord rq)) (fstWord (sndWord ro))
        let cnt' := if unaryLe (true :: cnt) [true, true, true] then true :: cnt else cnt
        have hcnt' : cnt'.length ≤ 3 := by
          dsimp only [cnt']; split_ifs with hcu
          · simp only [unaryLe_eq, List.length_cons, decide_eq_true_eq] at hcu; exact hcu
          · exact hcnt
        by_cases h0 : cnt.isEmpty
        · simp only [h0, ↓reduceIte]
          exact ⟨[true], cnt', cell, c1, c2, sndWord (sndWord ro), rfl, by simp, hcnt',
            hcell, hc1, hc2, by omega⟩
        · by_cases h1 : cnt == [true]
          · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1]
            exact ⟨[true], cnt', c0, cell, c2, sndWord (sndWord ro), rfl, by simp, hcnt',
              hc0, hcell, hc2, by omega⟩
          · by_cases h2 : cnt == [true, true]
            · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1, h2]
              exact ⟨[true], cnt', c0, c1, cell, sndWord (sndWord ro), rfl, by simp, hcnt',
                hc0, hc1, hcell, by omega⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1, h2]
              exact ⟨[true], cnt', c0, c1, c2, sndWord (sndWord ro), rfl, by simp, hcnt',
                hc0, hc1, hc2, by omega⟩
      · simp only [hro1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨[], [], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · simp only [hrq1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], [], [], [], [], [], rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · simp only [hok1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ok, cnt, c0, c1, c2, str, rfl, hok, hcnt, hc0, hc1, hc2, hstr⟩

private theorem core_encBMCellU {fc fq fop : Word → Word}
    (hc : CorePolyTimeFn fc) (hq : CorePolyTimeFn fq) (hop : CorePolyTimeFn fop) :
    CorePolyTimeFn (fun u => encBMCellU (fc u) (fq u) (fop u)) := by
  have h1 := core_isNil_of hop
  have h2 := core_unaryLe (core_consBit_of hq true) (core_tailW_of hc)
  have h3 := core_eq hop (core_const [true, true, true, true, true, true])
  exact (core_iteBool h1 (core_const [false])
    (core_iteBool h2
      (core_iteBool h3 (core_const []) (core_consBit_of (core_pair hq hop) true))
      (core_const []))).of_eq fun u => by dsimp only [encBMCellU]

private theorem core_parseRowStep :
    CorePolyTimeFn (fun q => parseRowStep (fstWord q) (sndWord q)) := by
  let errSt : Word := pairWord [] (pairWord [] (pairWord (pairWord [] (pairWord [] [])) []))
  have hcap := core_fst
  have hst := core_snd
  have hok := core_fst_of hst
  have hcnt := core_fst_of (core_snd_of hst)
  have hc3 := core_fst_of (core_snd_of (core_snd_of hst))
  have hstr := core_snd_of (core_snd_of (core_snd_of hst))
  have hrq := core_parseNatPFClampedW hcap hstr
  have hq' := core_fst_of (core_snd_of hrq)
  have hs1 := core_snd_of (core_snd_of hrq)
  have hro := core_parseNatPFClampedW (core_const [true, true, true, true, true, true]) hs1
  have hop := core_fst_of (core_snd_of hro)
  have hs2 := core_snd_of (core_snd_of hro)
  have hcell := core_encBMCellU hcap hq' hop
  have hc0 := core_fst_of hc3
  have hc1 := core_fst_of (core_snd_of hc3)
  have hc2 := core_snd_of (core_snd_of hc3)
  have hc3' := core_iteBool (core_isNil_of hcnt) (core_pair hcell (core_pair hc1 hc2))
    (core_iteBool (core_eq hcnt (core_const [true])) (core_pair hc0 (core_pair hcell hc2))
      (core_iteBool (core_eq hcnt (core_const [true, true])) (core_pair hc0 (core_pair hc1 hcell))
        hc3))
  have hcnt' := core_iteBool
    (core_unaryLe (core_consBit_of hcnt true) (core_const [true, true, true]))
    (core_consBit_of hcnt true) hcnt
  have hbody := core_iteBool (core_eq (core_fst_of hrq) (core_const [true]))
    (core_iteBool (core_eq (core_fst_of hro) (core_const [true]))
      (core_pair (core_const [true]) (core_pair hcnt' (core_pair hc3' hs2)))
      (core_const errSt))
    (core_const errSt)
  exact (core_iteBool (core_eq hok (core_const [true])) hbody hst).of_eq fun _ => rfl

private theorem core_parseRowW {fc fx : Word → Word}
    (hc : CorePolyTimeFn fc) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => parseRowW (fc u) (fx u)) := by
  let stepFn : Word → Word → Word → Word := fun u _ st => parseRowStep (fstWord u) st
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_parseRowStep (core_pair (core_fst_of core_fst) (core_snd_of core_snd))).of_eq
      fun p => by simp only [stepFn, fstWord_pairWord, sndWord_pairWord]
  have hp_in : CorePolyTimeFn (fun u => pairWord (fc u) (fx u)) := core_pair hc hx
  have hp_fn : CorePolyTimeFn (fun p => parseRowW (fstWord p) (sndWord p)) := by
    have hsndU : CorePolyTimeFn (fun p => List.replicate (sndWord p).length true) :=
      PNP.ImpagliazzoFiveWorldsCore.core_unaryId core_snd
    have hrn := core_parseNatPFClampedW hsndU core_snd
    have hlen := core_fst_of (core_snd_of hrn)
    have hs0 := core_snd_of (core_snd_of hrn)
    have hinit := core_pair (core_const [true])
      (core_pair (core_const []) (core_pair (core_const (pairWord [] (pairWord [] []))) hs0))
    let Inv : Word → Nat → Word → Prop := fun p _ st =>
      ∃ ok cnt c0 c1 c2 str,
        st = pairWord ok (pairWord cnt (pairWord (pairWord c0 (pairWord c1 c2)) str)) ∧
        ok.length ≤ 1 ∧ cnt.length ≤ 3 ∧
        c0.length ≤ 2 * (fstWord p).length + 14 ∧
        c1.length ≤ 2 * (fstWord p).length + 14 ∧
        c2.length ≤ 2 * (fstWord p).length + 14 ∧
        str.length ≤ (sndWord p).length
    have hfold := PNP.ImpagliazzoFiveWorldsCore.core_boundedIndexFold hlen hinit hstep Inv 200 1
      (fun p => ⟨[true], [], [], [], [],
        sndWord (sndWord (parseNatPFClampedW (List.replicate (sndWord p).length true) (sndWord p))),
        rfl, by simp, by simp, by simp, by simp, by simp,
        (parseNatPFClampedW_len_le (List.replicate (sndWord p).length true) (sndWord p)).2⟩)
      (fun p _ st _ hinv => parseRowStep_bounds_step (fstWord p) (sndWord p) st hinv)
      (fun p _ st ⟨ok, cnt, c0, c1, c2, str, hst, hok, hcnt, hc0, hc1, hc2, hstr⟩ => by
        subst hst
        have h1 := fstWord_length_le p
        have h2 := sndWord_length_le p
        simp only [pairWord_length, Nat.pow_one]
        omega)
    exact (core_iteBool (core_eq (core_fst_of hrn) (core_const [true]))
      (core_iteBool (core_eq (core_fst_of hfold) (core_const [true]))
        (core_pair (core_const [true]) (core_pair (core_fst_of (core_snd_of (core_snd_of hfold)))
          (core_snd_of (core_snd_of (core_snd_of hfold)))))
        (core_const (pairWord [] (pairWord [] []))))
      (core_const (pairWord [] (pairWord [] [])))).of_eq fun p => rfl
  exact (core_comp hp_fn hp_in).of_eq fun u => by simp [fstWord_pairWord, sndWord_pairWord]

private theorem parseRowW_bounds (capRowsU xs : Word) :
    let res := parseRowW capRowsU xs
    (fstWord (sndWord res)).length ≤ 16 * capRowsU.length + 120 ∧
      (sndWord (sndWord res)).length ≤ xs.length ∧
      (fstWord res).length ≤ 1 := by
  have hstep_inv : ∀ (L : List Nat) (st : Word),
      (∃ ok cnt c0 c1 c2 str,
        st = pairWord ok (pairWord cnt (pairWord (pairWord c0 (pairWord c1 c2)) str)) ∧
        ok.length ≤ 1 ∧ cnt.length ≤ 3 ∧
        c0.length ≤ 2 * capRowsU.length + 14 ∧
        c1.length ≤ 2 * capRowsU.length + 14 ∧
        c2.length ≤ 2 * capRowsU.length + 14 ∧
        str.length ≤ xs.length) →
      (fstWord (sndWord (sndWord (L.foldl (fun st _ => parseRowStep capRowsU st) st)))).length ≤
        16 * capRowsU.length + 120 ∧
      (sndWord (sndWord (sndWord (L.foldl (fun st _ => parseRowStep capRowsU st) st)))).length ≤
        xs.length := by
    intro L; induction L with
    | nil =>
        intro st ⟨ok, cnt, c0, c1, c2, str, hst, _, _, hc0, hc1, hc2, hstr⟩
        subst hst
        simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, pairWord_length]
        omega
    | cons _ L ih =>
        intro st hinv
        rw [List.foldl_cons]
        exact ih _ (parseRowStep_bounds_step capRowsU xs st hinv)
  unfold parseRowW; dsimp only; split_ifs
  · have hrn := (parseNatPFClampedW_len_le (List.replicate xs.length true) xs).2
    have hi := hstep_inv (List.range (fstWord (sndWord (parseNatPFClampedW
        (List.replicate xs.length true) xs))).length)
      (pairWord [true] (pairWord [] (pairWord (pairWord [] (pairWord [] []))
        (sndWord (sndWord (parseNatPFClampedW (List.replicate xs.length true) xs))))))
      ⟨[true], [], [], [], [], _, rfl, by simp, by simp, by simp, by simp, by simp, hrn⟩
    exact ⟨by simp [sndWord_pairWord]; exact hi.1,
      by simp [sndWord_pairWord]; exact hi.2, by simp [fstWord_pairWord]⟩
  · simp [fstWord_pairWord, sndWord_pairWord]
  · simp [fstWord_pairWord, sndWord_pairWord]

private theorem parseRowStep_append (n : Nat) :
    ∀ (rs : List BinaryMachine.Instruction) (idx : Nat) (c0 c1 c2 rest : Word),
      (List.range rs.length).foldl (fun st _ => parseRowStep (List.replicate (n + 1) true) st)
        (pairWord [true] (pairWord (List.replicate (min 3 idx) true)
          (pairWord (pairWord c0 (pairWord c1 c2))
            (UniversalMachineNKt.encodeInstructionList rs ++ rest)))) =
      pairWord [true] (pairWord (List.replicate (min 3 (idx + rs.length)) true)
        (pairWord (pairWord
          (if idx = 0 then (rs[0]?.map (fun ins => encBMCell n (some ins))).getD c0 else c0)
          (pairWord
            (if idx ≤ 1 then (rs[1 - idx]?.map (fun ins => encBMCell n (some ins))).getD c1 else c1)
            (if idx ≤ 2 then (rs[2 - idx]?.map (fun ins => encBMCell n (some ins))).getD c2 else c2)))
        rest)) := by
  intro rs; induction rs with
  | nil =>
      intro idx c0 c1 c2 rest
      simp only [List.length_nil, List.range_zero, List.foldl_nil, Nat.add_zero,
        UniversalMachineNKt.encodeInstructionList, List.flatMap_nil, List.nil_append,
        List.getElem?_nil, Option.map_none, Option.getD_none, ite_self]
  | cons ins rs ih =>
      intro idx c0 c1 c2 rest
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have hst : parseRowStep (List.replicate (n + 1) true)
          (pairWord [true] (pairWord (List.replicate (min 3 idx) true)
            (pairWord (pairWord c0 (pairWord c1 c2))
              (UniversalMachineNKt.encodeInstructionList (ins :: rs) ++ rest)))) =
          pairWord [true] (pairWord (List.replicate (min 3 (idx + 1)) true)
            (pairWord (pairWord
              (if idx = 0 then encBMCell n (some ins) else c0)
              (pairWord
                (if idx = 1 then encBMCell n (some ins) else c1)
                (if idx = 2 then encBMCell n (some ins) else c2)))
              (UniversalMachineNKt.encodeInstructionList rs ++ rest))) := by
        unfold parseRowStep UniversalMachineNKt.encodeInstructionList
        rw [List.flatMap_cons, List.append_assoc, UniversalMachineNKt.encodeInstruction,
          List.append_assoc, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
          sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [parseNatPFClampedW_append (by omega : 1 ≤ n + 1), fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [show [true, true, true, true, true, true] = List.replicate 6 true from rfl,
          parseNatPFClampedW_append (by decide : 1 ≤ 6), fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord]
        simp only [beq_self_eq_true, ↓reduceIte, encBMCellU_eq, fstWord_pairWord, sndWord_pairWord]
        rcases idx with _ | _ | _ | k
        · simp [unaryLe_eq]
        · simp [unaryLe_eq]
        · simp [unaryLe_eq]
        · simp [unaryLe_eq, show [true, true, true].isEmpty = false from rfl]
      rw [hst, ih (idx + 1)]
      apply congrArg (pairWord [true])
      apply congrArg₂ pairWord
      · rw [Nat.add_assoc, Nat.add_comm 1 rs.length]
      · apply congrArg₂ pairWord _ rfl
        apply congrArg₂ pairWord
        · rcases idx with _ | _ | _ | k <;> simp [Option.getD]
        · apply congrArg₂ pairWord
          · rcases idx with _ | _ | _ | k <;> simp [Option.getD]
          · rcases idx with _ | _ | _ | k <;> simp [Option.getD]

private theorem parseRowW_append (n : Nat) (row : List BinaryMachine.Instruction) (rest : Word) :
    parseRowW (List.replicate (n + 1) true) (UniversalMachineNKt.encodeRow row ++ rest) =
      pairWord [true] (pairWord (encBMRow n row) rest) := by
  unfold parseRowW UniversalMachineNKt.encodeRow
  rw [List.append_assoc]
  have hcap : row.length ≤ (UniversalMachineNKt.encodeInstructionList row ++ rest).length := by
    have := encodeInstructionList_length_ge row; simp only [List.length_append]; omega
  have h1 : 1 ≤ (UniversalMachineNKt.encodeNatPF row.length ++
      (UniversalMachineNKt.encodeInstructionList row ++ rest)).length := by
    have := UniversalMachineNKt.encodeNatPF_length_ge_three row.length
    simp only [List.length_append]; omega
  rw [parseNatPFClampedW_append h1 row.length (UniversalMachineNKt.encodeInstructionList row ++ rest),
    Nat.min_eq_right (le_trans hcap (by simp))]
  dsimp only
  simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte, List.length_replicate]
  have hf := parseRowStep_append n row 0 [] [] [] rest
  simp only [Nat.min_zero, List.replicate_zero, Nat.zero_add, ↓reduceIte, Nat.sub_zero] at hf
  simp only [hf, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte]
  congr 2; congr 1
  · cases row[0]? <;> simp [Option.getD, encBMCell]
  · congr 1
    · cases row[1]? <;> simp [Option.getD, encBMCell]
    · cases row[2]? <;> simp [Option.getD, encBMCell]

private def parseBMStep (capRowsU st : Word) : Word :=
  let ok := fstWord st
  let revRows := fstWord (sndWord st)
  let stream := sndWord (sndWord st)
  if ok == [true] then
    let rr := parseRowW capRowsU stream
    if fstWord rr == [true] then
      pairWord [true] (pairWord (pairWord (fstWord (sndWord rr)) revRows) (sndWord (sndWord rr)))
    else pairWord [] (pairWord [] [])
  else st

private def parseBMW (xs : Word) : Word :=
  let rn := parseNatPFClampedW (List.replicate xs.length true) xs
  if fstWord rn == [true] then
    let numRowsU := fstWord (sndWord rn)
    let capRowsU := true :: numRowsU
    let s₀ := sndWord (sndWord rn)
    let res := (List.range numRowsU.length).foldl
      (fun st _ => parseBMStep capRowsU st) (pairWord [true] (pairWord [] s₀))
    if fstWord res == [true] then
      pairWord [true] (pairWord (wlRevW (fstWord (sndWord res))) (sndWord (sndWord res)))
    else pairWord [] (pairWord [] [])
  else pairWord [] (pairWord [] [])

private theorem core_parseBMW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => parseBMW (f u)) := by
  let stepFn : Word → Word → Word → Word := fun x _ st =>
    parseBMStep (true :: fstWord (sndWord (parseNatPFClampedW (List.replicate x.length true) x))) st
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hx := core_fst
    have hrn := core_parseNatPFClampedW (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hx) hx
    have hcap := core_consBit_of (core_fst_of (core_snd_of hrn)) true
    have hst := core_snd_of core_snd
    have hok := core_fst_of hst
    have hrev := core_fst_of (core_snd_of hst)
    have hstr := core_snd_of (core_snd_of hst)
    have hrr := core_parseRowW hcap hstr
    have hbody := core_iteBool (core_eq (core_fst_of hrr) (core_const [true]))
      (core_pair (core_const [true])
        (core_pair (core_pair (core_fst_of (core_snd_of hrr)) hrev) (core_snd_of (core_snd_of hrr))))
      (core_const (pairWord [] (pairWord [] [])))
    exact (core_iteBool (core_eq hok (core_const [true])) hbody hst).of_eq fun _ => rfl
  have hid : CorePolyTimeFn parseBMW := by
    have hxU := PNP.ImpagliazzoFiveWorldsCore.core_unaryId core_id
    have hrn := core_parseNatPFClampedW hxU core_id
    have hnum := core_fst_of (core_snd_of hrn)
    have hs₀ := core_snd_of (core_snd_of hrn)
    have hinit := core_pair (core_const [true]) (core_pair (core_const []) hs₀)
    let Inv : Word → Nat → Word → Prop := fun x k st =>
      ∃ ok revRows str, st = pairWord ok (pairWord revRows str) ∧
        ok.length ≤ 1 ∧ k ≤ x.length ∧
        revRows.length ≤ k * (32 * (x.length + 1) + 250) ∧
        str.length ≤ x.length
    have hfold := PNP.ImpagliazzoFiveWorldsCore.core_boundedIndexFold hnum hinit hstep Inv 600 2
      (fun x => ⟨[true], [], sndWord (sndWord (parseNatPFClampedW (List.replicate x.length true) x)),
        rfl, by simp, Nat.zero_le _, by simp,
        (parseNatPFClampedW_len_le (List.replicate x.length true) x).2⟩)
      (fun x k st hk ⟨ok, revRows, str, hst, hok, _, hrev, hstr⟩ => by
        subst hst; dsimp only [stepFn]; unfold parseBMStep
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hlen_le := (parseNatPFClampedW_len_le (List.replicate x.length true) x).1
        simp only [List.length_replicate] at hlen_le
        have hk1 : k + 1 ≤ x.length := Nat.le_trans hk hlen_le
        by_cases hok1 : ok == [true]
        · simp only [hok1, ↓reduceIte]
          have hcap_le : (true :: fstWord (sndWord (parseNatPFClampedW
              (List.replicate x.length true) x))).length ≤ x.length + 1 := by
            simp only [List.length_cons]; omega
          set cap := true :: fstWord (sndWord (parseNatPFClampedW (List.replicate x.length true) x))
          have hb := parseRowW_bounds cap str
          generalize parseRowW cap str = rr at hb
          by_cases hrr1 : fstWord rr == [true]
          · simp only [hrr1, ↓reduceIte]
            have hadd : k * (32 * (x.length + 1) + 250) + (32 * (x.length + 1) + 250) =
                (k + 1) * (32 * (x.length + 1) + 250) := by rw [Nat.add_mul, Nat.one_mul]
            have hb1 : (fstWord (sndWord rr)).length ≤ 16 * (x.length + 1) + 120 :=
              le_trans hb.1 (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hcap_le) 120)
            have hb2 : (sndWord (sndWord rr)).length ≤ x.length := le_trans hb.2.1 hstr
            have hrev' : (pairWord (fstWord (sndWord rr)) revRows).length ≤
                (k + 1) * (32 * (x.length + 1) + 250) := by
              have hpair := pairWord_length (fstWord (sndWord rr)) revRows
              have h2 : 2 * (fstWord (sndWord rr)).length ≤ 2 * (16 * (x.length + 1) + 120) :=
                Nat.mul_le_mul_left 2 hb1
              have h2b : 2 * (16 * (x.length + 1) + 120) + 1 ≤ 32 * (x.length + 1) + 250 := by omega
              calc (pairWord (fstWord (sndWord rr)) revRows).length
                  = 2 * (fstWord (sndWord rr)).length + revRows.length + 1 := hpair
                _ ≤ revRows.length + (32 * (x.length + 1) + 250) := by
                      have := Nat.add_le_add_right h2 1; omega
                _ ≤ k * (32 * (x.length + 1) + 250) + (32 * (x.length + 1) + 250) :=
                      Nat.add_le_add_right hrev _
                _ = (k + 1) * (32 * (x.length + 1) + 250) := hadd
            exact ⟨[true], pairWord (fstWord (sndWord rr)) revRows, sndWord (sndWord rr),
              rfl, by simp, hk1, hrev', hb2⟩
          · simp only [hrr1, Bool.false_eq_true, ↓reduceIte]
            exact ⟨[], [], [], rfl, by simp, hk1, by simp, by simp⟩
        · simp only [hok1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ok, revRows, str, rfl, hok, hk1,
            le_trans hrev (Nat.mul_le_mul_right _ (Nat.le_succ k)), hstr⟩)
      (fun x k st ⟨ok, revRows, str, hst, hok, hk_le, hrev, hstr⟩ => by
        subst hst
        have hmul : k * (32 * (x.length + 1) + 250) ≤ x.length * (32 * (x.length + 1) + 250) :=
          Nat.mul_le_mul_right _ hk_le
        have hlin : 32 * (x.length + 1) + 250 ≤ 282 * (x.length + 1) := by omega
        have hsq : x.length * (282 * (x.length + 1)) ≤ 282 * (x.length + 1) ^ 2 := by
          rw [Nat.pow_two]; nlinarith
        have hmul2 : x.length * (32 * (x.length + 1) + 250) ≤ 282 * (x.length + 1) ^ 2 :=
          le_trans (Nat.mul_le_mul_left _ hlin) hsq
        have h1 : 1 ≤ (x.length + 1) ^ 2 := nat_pow_pos (show 0 < x.length + 1 from Nat.succ_pos _) 2
        have h1x : x.length + 1 ≤ (x.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        simp only [pairWord_length]; omega)
    exact (core_iteBool (core_eq (core_fst_of hrn) (core_const [true]))
      (core_iteBool (core_eq (core_fst_of hfold) (core_const [true]))
        (core_pair (core_const [true])
          (core_pair (core_wlRevW (core_fst_of (core_snd_of hfold)))
            (core_snd_of (core_snd_of hfold))))
        (core_const (pairWord [] (pairWord [] []))))
      (core_const (pairWord [] (pairWord [] [])))).of_eq fun _ => rfl
  exact core_comp hid hf

private theorem parseBMW_append (M : BinaryMachine.Program) (rest : Word) :
    parseBMW (UniversalMachineNKt.encodeBM M ++ rest) =
      pairWord [true] (pairWord (encBMProg M) rest) := by
  have hfold : ∀ (rows : BinaryMachine.Program) (acc : List Word) (r : Word),
      (List.range rows.length).foldl (fun st _ => parseBMStep (List.replicate (M.length + 1) true) st)
        (pairWord [true] (pairWord (encodeWordList acc)
          (UniversalMachineNKt.encodeRowList rows ++ r))) =
        pairWord [true] (pairWord
          (encodeWordList ((rows.map (encBMRow M.length)).reverse ++ acc)) r) := by
    intro rows; induction rows with
    | nil => intro acc r; simp [UniversalMachineNKt.encodeRowList]
    | cons row rows ih =>
        intro acc r
        rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hstep : parseBMStep (List.replicate (M.length + 1) true)
            (pairWord [true] (pairWord (encodeWordList acc)
              (UniversalMachineNKt.encodeRowList (row :: rows) ++ r))) =
            pairWord [true] (pairWord (encodeWordList (encBMRow M.length row :: acc))
              (UniversalMachineNKt.encodeRowList rows ++ r)) := by
          unfold parseBMStep UniversalMachineNKt.encodeRowList
          rw [List.flatMap_cons, List.append_assoc, fstWord_pairWord, sndWord_pairWord,
            fstWord_pairWord, sndWord_pairWord]
          simp only [beq_self_eq_true, ↓reduceIte, parseRowW_append, fstWord_pairWord,
            sndWord_pairWord]
          rfl
        rw [hstep, ih (encBMRow M.length row :: acc) r, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
  unfold parseBMW UniversalMachineNKt.encodeBM
  rw [List.append_assoc]
  have hcap : M.length ≤ (UniversalMachineNKt.encodeRowList M ++ rest).length := by
    have := encodeRowList_length_ge M; simp only [List.length_append]; omega
  have h1 : 1 ≤ (UniversalMachineNKt.encodeNatPF M.length ++
      (UniversalMachineNKt.encodeRowList M ++ rest)).length := by
    have := UniversalMachineNKt.encodeNatPF_length_ge_three M.length
    simp only [List.length_append]; omega
  rw [parseNatPFClampedW_append h1 M.length (UniversalMachineNKt.encodeRowList M ++ rest),
    Nat.min_eq_right (le_trans hcap (by simp))]
  dsimp only
  simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
    List.length_replicate, ← List.replicate_succ]
  have hf := hfold M [] rest
  change (List.range M.length).foldl (fun st _ => parseBMStep (List.replicate (M.length + 1) true) st)
      (pairWord [true] (pairWord [] (UniversalMachineNKt.encodeRowList M ++ rest))) =
      pairWord [true] (pairWord (encodeWordList ((M.map (encBMRow M.length)).reverse ++ [])) rest) at hf
  simp only [hf, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
    List.append_nil, wlRevW_spec, List.reverse_reverse]
  rfl

/-! ### Subsection 2C: Universal `UnivProg` Stack Interpreter & `hasBMKtBound_comp_bmPoly` -/

private theorem fst_snd_length_le (w : Word) :
    2 * (fstWord w).length + (sndWord w).length ≤ w.length := by
  by_cases h : isPairWord w = true
  · have heq : pairWord (fstWord w) (sndWord w) = w := beq_iff_eq.mp (by simpa [isPairWord] using h)
    conv_rhs => rw [← heq]
    rw [pairWord_length]; omega
  · have hun : unpairWord w = none := by
      cases hu : unpairWord w with
      | none => rfl
      | some ab => exact absurd (PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨ab.1, ab.2, hu⟩) h
    simp [fstWord, sndWord, hun]

private theorem parseBMW_snd_le (xs : Word) :
    (sndWord (sndWord (parseBMW xs))).length ≤ xs.length := by
  have hstep : ∀ (L : List Nat) (capRowsU st : Word),
      (sndWord (sndWord st)).length ≤ xs.length →
      (sndWord (sndWord (L.foldl (fun st _ => parseBMStep capRowsU st) st))).length ≤ xs.length := by
    intro L capRowsU; induction L with
    | nil => intro _ h; exact h
    | cons _ L ih =>
        intro st h; rw [List.foldl_cons]; apply ih
        unfold parseBMStep
        by_cases h1 : fstWord st == [true]
        · simp only [h1, ↓reduceIte]
          generalize hrr : parseRowW capRowsU (sndWord (sndWord st)) = rr
          have hb := parseRowW_bounds capRowsU (sndWord (sndWord st))
          rw [hrr] at hb
          by_cases h2 : fstWord rr == [true]
          · simp only [h2, ↓reduceIte, sndWord_pairWord]; exact le_trans hb.2.1 h
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]; exact Nat.zero_le _
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact h
  unfold parseBMW
  set rn := parseNatPFClampedW (List.replicate xs.length true) xs
  have hrn : (sndWord (sndWord rn)).length ≤ xs.length :=
    (parseNatPFClampedW_len_le (List.replicate xs.length true) xs).2
  by_cases h1 : fstWord rn == [true]
  · simp only [h1, ↓reduceIte]
    generalize hfold : (List.range (fstWord (sndWord rn)).length).foldl
      (fun st _ => parseBMStep (true :: fstWord (sndWord rn)) st)
      (pairWord [true] (pairWord [] (sndWord (sndWord rn)))) = res
    have hres : (sndWord (sndWord res)).length ≤ xs.length := by
      rw [← hfold]
      exact hstep _ _ _ (by simp only [sndWord_pairWord]; exact hrn)
    by_cases h2 : fstWord res == [true]
    · simp only [h2, ↓reduceIte, sndWord_pairWord]; exact hres
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]; exact Nat.zero_le _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]; exact Nat.zero_le _

private def univPairW (a b : Word) : Word :=
  if a.isEmpty then [true, false, false] ++ b
  else
    let aU := List.replicate a.length true
    let wU := sndWord (twoPowAndBitWidthW aU)
    wU ++ [false] ++ unaryToBinW wU aU ++ a ++ b

private theorem univPairW_eq (a b : Word) :
    univPairW a b = UniversalMachineNKt.pairWord a b := by
  unfold univPairW UniversalMachineNKt.pairWord UniversalMachineNKt.encodeNatPF SATCertificate.unary
  cases a with
  | nil => rfl
  | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have h1 : 1 ≤ (List.replicate (tl.length + 1) true).length := by simp
      rw [twoPowAndBitWidthW_eq h1, sndWord_pairWord, unaryToBinW_eq_lengths]
      simp only [List.length_replicate, List.append_assoc, List.cons_append, List.nil_append]

private theorem core_univPairW {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => univPairW (fa u) (fb u)) := by
  have haU := PNP.ImpagliazzoFiveWorldsCore.core_unaryId ha
  have hwU := core_snd_of (core_twoPowAndBitWidthW haU)
  have hbits := core_unaryToBinW hwU haU
  have hbr := core_append (core_append (core_append (core_append hwU (core_const [false])) hbits) ha) hb
  exact (core_iteBool (core_isNil_of ha) (core_append (core_const [true, false, false]) hb) hbr).of_eq
    fun _ => rfl

private theorem isEmpty_pairWord (x y : Word) : (pairWord x y).isEmpty = false := by
  cases x <;> rfl

private def rawAfterEvalW (capOutU tail3 restStk res : Word) : Word :=
  if res.head? == some true then
    if unaryLe (List.replicate res.tail.length true) capOutU then
      pairWord [true] (pairWord tail3 (pairWord res.tail restStk))
    else pairWord [] (pairWord [] (pairWord [] []))
  else pairWord [] (pairWord [] (pairWord [] []))

private def rawAfterLenW (tU capOutU aux restStk bm prLen : Word) : Word :=
  let errSt := pairWord [] (pairWord [] (pairWord [] []))
  if fstWord prLen == [true] then
    let dLenU := fstWord (sndWord prLen)
    let tail2 := sndWord (sndWord prLen)
    if unaryLe dLenU (List.replicate tail2.length true) then
      let d := takeUnary dLenU tail2
      let tail3 := dropUnary dLenU tail2
      let arg := if aux.isEmpty then d else univPairW aux d
      rawAfterEvalW capOutU tail3 restStk (evalBMBoundedOptW tU bm arg)
    else errSt
  else errSt

private def rawAfterMW (tU capOutU aux restStk prM : Word) : Word :=
  if fstWord prM == [true] then
    let bm := fstWord (sndWord prM)
    let tail1 := sndWord (sndWord prM)
    rawAfterLenW tU capOutU aux restStk bm
      (parseNatPFClampedW (List.replicate tail1.length true) tail1)
  else pairWord [] (pairWord [] (pairWord [] []))

private def univRunStepW (tU capOutU st : Word) : Word :=
  let ok := fstWord st
  let rem := fstWord (sndWord st)
  let val := fstWord (sndWord (sndWord st))
  let stk := sndWord (sndWord (sndWord st))
  let errSt := pairWord [] (pairWord [] (pairWord [] []))
  if ok == [true] then
    if stk.isEmpty then st
    else
      let top := fstWord stk
      let restStk := sndWord stk
      if top.isEmpty then errSt
      else if top.head? == some true then
        let tag2 := top.tail
        if tag2.isEmpty then errSt
        else if tag2.head? == some true then
          let x := tag2.tail
          if unaryLe (List.replicate x.length true ++ List.replicate val.length true) tU then
            let xy := univPairW x val
            if unaryLe (List.replicate xy.length true) capOutU then
              pairWord [true] (pairWord rem (pairWord xy restStk))
            else errSt
          else errSt
        else
          let s1 := pairWord ([true, true] ++ val) restStk
          let s2 := pairWord (false :: val) s1
          pairWord [true] (pairWord rem (pairWord val s2))
      else
        let aux := top.tail
        if rem.isEmpty then errSt
        else if rem.head? == some true then
          let s1 := pairWord [true, false] restStk
          let s2 := pairWord (false :: aux) s1
          pairWord [true] (pairWord rem.tail (pairWord val s2))
        else
          rawAfterMW tU capOutU aux restStk (parseBMW rem.tail)
  else st

private theorem core_univRunStepW {ftU fcap fst : Word → Word}
    (htU : CorePolyTimeFn ftU) (hcap : CorePolyTimeFn fcap) (hst : CorePolyTimeFn fst) :
    CorePolyTimeFn (fun u => univRunStepW (ftU u) (fcap u) (fst u)) := by
  let hp_fn : CorePolyTimeFn (fun p =>
      univRunStepW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have ht := core_fst
    have hc := core_fst_of core_snd
    have hs := core_snd_of core_snd
    have hok := core_fst_of hs
    have hrem := core_fst_of (core_snd_of hs)
    have hval := core_fst_of (core_snd_of (core_snd_of hs))
    have hstk := core_snd_of (core_snd_of (core_snd_of hs))
    have htop := core_fst_of hstk
    have hrest := core_snd_of hstk
    have herr := core_const (pairWord [] (pairWord [] (pairWord [] [])))
    have htag2 := core_tailW_of htop
    have hx := core_tailW_of htag2
    have hxy := core_univPairW hx hval
    have hwaitLen := core_unaryLe
      (core_append (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hx)
        (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hval)) ht
    have hwaitCap := core_unaryLe (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hxy) hc
    have hwaitBranch := core_iteBool hwaitLen
      (core_iteBool hwaitCap
        (core_pair (core_const [true]) (core_pair hrem (core_pair hxy hrest))) herr) herr
    have hmidS1 := core_pair (core_append (core_const [true, true]) hval) hrest
    have hmidS2 := core_pair (core_consBit_of hval false) hmidS1
    have hmidBranch := core_pair (core_const [true]) (core_pair hrem (core_pair hval hmidS2))
    have htopTrue := core_iteBool (core_isNil_of htag2) herr
      (core_ite htag2 hwaitBranch hmidBranch)
    have haux := core_tailW_of htop
    have hpairS1 := core_pair (core_const [true, false]) hrest
    have hpairS2 := core_pair (core_consBit_of haux false) hpairS1
    have hpairBranch := core_pair (core_const [true])
      (core_pair (core_tailW_of hrem) (core_pair hval hpairS2))
    have hrem1 := core_tailW_of hrem
    have hprM := core_parseBMW hrem1
    have hbm := core_fst_of (core_snd_of hprM)
    have htail1 := core_snd_of (core_snd_of hprM)
    have hprLen := core_parseNatPFClampedW (PNP.ImpagliazzoFiveWorldsCore.core_unaryId htail1) htail1
    have hdLenU := core_fst_of (core_snd_of hprLen)
    have htail2 := core_snd_of (core_snd_of hprLen)
    have hd := core_takeUnary hdLenU htail2
    have htail3 := core_dropUnary hdLenU htail2
    have harg := core_iteBool (core_isNil_of haux) hd (core_univPairW haux hd)
    have hres := core_evalBMBoundedOptW ht hbm harg
    have hout := core_tailW_of hres
    have hrawOut := core_iteBool
      (core_unaryLe (PNP.ImpagliazzoFiveWorldsCore.core_unaryId hout) hc)
      (core_pair (core_const [true]) (core_pair htail3 (core_pair hout hrest))) herr
    have hrawLen := core_iteBool (core_eq (core_fst_of hprLen) (core_const [true]))
      (core_iteBool (core_unaryLe hdLenU (PNP.ImpagliazzoFiveWorldsCore.core_unaryId htail2))
        (core_ite hres hrawOut herr) herr) herr
    have hrawBranch := core_iteBool (core_eq (core_fst_of hprM) (core_const [true])) hrawLen herr
    have htopFalse := core_iteBool (core_isNil_of hrem) herr
      (core_ite hrem hpairBranch hrawBranch)
    have hactive := core_iteBool (core_isNil_of htop) herr
      (core_ite htop htopTrue htopFalse)
    have hbody := core_iteBool (core_isNil_of hstk) hs hactive
    exact (core_iteBool (core_eq hok (core_const [true])) hbody hs).of_eq fun _ => rfl
  exact (core_comp hp_fn (core_pair htU (core_pair hcap hst))).of_eq fun u => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem univRunStepW_bounds (Ucap : Nat) (tU capOutU st : Word) :
    ∀ {k : Nat},
      (∃ ok rem val stk,
        st = pairWord ok (pairWord rem (pairWord val stk)) ∧
        ok.length ≤ 1 ∧ rem.length ≤ Ucap ∧ val.length ≤ capOutU.length ∧
        stk.length ≤ (k + 1) * (4 * capOutU.length + 10)) →
      ∃ ok' rem' val' stk',
        univRunStepW tU capOutU st = pairWord ok' (pairWord rem' (pairWord val' stk')) ∧
        ok'.length ≤ 1 ∧ rem'.length ≤ Ucap ∧ val'.length ≤ capOutU.length ∧
        stk'.length ≤ (k + 2) * (4 * capOutU.length + 10) := by
  intro k ⟨ok, rem, val, stk, hst, hok, hrem, hval, hstk⟩
  subst hst
  have hmul_step : (k + 1) * (4 * capOutU.length + 10) + (4 * capOutU.length + 10) =
      (k + 2) * (4 * capOutU.length + 10) := by
    have h := Nat.add_mul (k + 1) 1 (4 * capOutU.length + 10)
    rw [Nat.one_mul, Nat.add_assoc] at h; exact h.symm
  have hstk_succ : stk.length ≤ (k + 2) * (4 * capOutU.length + 10) := by
    rw [← hmul_step]; exact le_trans hstk (Nat.le_add_right _ _)
  have hstk_add : stk.length + (4 * capOutU.length + 10) ≤ (k + 2) * (4 * capOutU.length + 10) := by
    rw [← hmul_step]; exact Nat.add_le_add_right hstk _
  have hfst_snd := fst_snd_length_le stk
  unfold univRunStepW
  simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases hok1 : ok == [true]
  · simp only [hok1, ↓reduceIte]
    by_cases hstk_e : stk.isEmpty
    · simp only [hstk_e, ↓reduceIte]
      refine ⟨ok, rem, val, stk, rfl, hok, hrem, hval, hstk_succ⟩
    · simp only [hstk_e, Bool.false_eq_true, ↓reduceIte]
      by_cases htop_e : (fstWord stk).isEmpty
      · simp only [htop_e, ↓reduceIte]
        exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
      · simp only [htop_e, Bool.false_eq_true, ↓reduceIte]
        by_cases htop_h : (fstWord stk).head? == some true
        · simp only [htop_h, ↓reduceIte]
          by_cases htag2_e : (fstWord stk).tail.isEmpty
          · simp only [htag2_e, ↓reduceIte]
            exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
          · simp only [htag2_e, Bool.false_eq_true, ↓reduceIte]
            by_cases htag2_h : (fstWord stk).tail.head? == some true
            · simp only [htag2_h, ↓reduceIte]
              split_ifs with h1 h2
              · simp only [unaryLe_eq, decide_eq_true_eq, List.length_replicate] at h2
                exact ⟨[true], rem, univPairW (fstWord stk).tail.tail val, sndWord stk,
                  rfl, by simp, hrem, h2, le_trans (by omega) hstk_succ⟩
              · exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
              · exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
            · simp only [htag2_h, Bool.false_eq_true, ↓reduceIte]
              have hs_len : (pairWord (false :: val)
                  (pairWord ([true, true] ++ val) (sndWord stk))).length ≤
                  (k + 2) * (4 * capOutU.length + 10) := by
                simp only [pairWord_length, List.length_cons, List.length_append, List.length_nil]
                exact le_trans (by omega) hstk_add
              exact ⟨[true], rem, val, _, rfl, by simp, hrem, hval, hs_len⟩
        · simp only [htop_h, Bool.false_eq_true, ↓reduceIte]
          by_cases hrem_e : rem.isEmpty
          · simp only [hrem_e, ↓reduceIte]
            exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
          · simp only [hrem_e, Bool.false_eq_true, ↓reduceIte]
            by_cases hrem_h : rem.head? == some true
            · simp only [hrem_h, ↓reduceIte]
              have htop_len : (false :: (fstWord stk).tail).length = (fstWord stk).length := by
                cases hf : fstWord stk with
                | nil => simp [hf] at htop_e
                | cons b bs => simp
              have hs_len : (pairWord (false :: (fstWord stk).tail)
                  (pairWord [true, false] (sndWord stk))).length ≤
                  (k + 2) * (4 * capOutU.length + 10) := by
                simp only [pairWord_length, htop_len, List.length_cons, List.length_nil]
                exact le_trans (by omega) hstk_add
              exact ⟨[true], rem.tail, val, _, rfl, by simp,
                (by cases rem with | nil => simp_all | cons _ _ => simp_all; omega), hval, hs_len⟩
            · simp only [hrem_h, Bool.false_eq_true, ↓reduceIte]
              dsimp only [rawAfterMW, rawAfterLenW, rawAfterEvalW]
              set prM := parseBMW rem.tail
              have hpm_le : (sndWord (sndWord prM)).length ≤ rem.tail.length := parseBMW_snd_le _
              by_cases hprM1 : fstWord prM == [true]
              · simp only [hprM1, ↓reduceIte]
                set prLen := parseNatPFClampedW
                  (List.replicate (sndWord (sndWord prM)).length true) (sndWord (sndWord prM))
                have hpl_le := (parseNatPFClampedW_len_le
                  (List.replicate (sndWord (sndWord prM)).length true) (sndWord (sndWord prM))).2
                by_cases hprLen1 : fstWord prLen == [true]
                · simp only [hprLen1, ↓reduceIte]
                  by_cases hdl : unaryLe (fstWord (sndWord prLen))
                      (List.replicate (sndWord (sndWord prLen)).length true)
                  · simp only [hdl, ↓reduceIte]
                    set ev := evalBMBoundedOptW tU (fstWord (sndWord prM))
                      (if (fstWord stk).tail.isEmpty then
                        takeUnary (fstWord (sndWord prLen)) (sndWord (sndWord prLen))
                      else univPairW (fstWord stk).tail
                        (takeUnary (fstWord (sndWord prLen)) (sndWord (sndWord prLen))))
                    by_cases hres : ev.head? == some true
                    · simp only [hres, ↓reduceIte]
                      by_cases hcap : unaryLe (List.replicate ev.tail.length true) capOutU
                      · simp only [hcap, ↓reduceIte]
                        simp only [unaryLe_eq, decide_eq_true_eq, List.length_replicate] at hcap
                        have hdrop_le : (dropUnary (fstWord (sndWord prLen))
                            (sndWord (sndWord prLen))).length ≤ Ucap := by
                          rw [dropUnary_eq, List.length_drop]
                          have hr1 : rem.tail.length ≤ Ucap := by
                            cases rem with | nil => simp_all | cons _ _ => simp_all; omega
                          exact le_trans (Nat.sub_le _ _) (le_trans hpl_le (le_trans hpm_le hr1))
                        exact ⟨[true], _, _, sndWord stk, rfl, by simp, hdrop_le, hcap,
                          le_trans (by omega) hstk_succ⟩
                      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
                    · simp only [hres, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
                  · simp only [hdl, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
                · simp only [hprLen1, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
              · simp only [hprM1, Bool.false_eq_true, ↓reduceIte]
                exact ⟨[], [], [], [], rfl, by simp, by simp, by simp, by simp⟩
  · simp only [hok1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ok, rem, val, stk, rfl, hok, hrem, hval, hstk_succ⟩

private def univRunOptW (tU u : Word) : Word :=
  let capOutU := u ++ tU ++ tU ++ tU ++ tU ++ tU ++ tU ++ [true, true, true, true]
  let initSt := pairWord [true] (pairWord u (pairWord [] (pairWord [false] [])))
  let res := (List.range u.length).foldl (fun st _ => univRunStepW tU capOutU st) initSt
  if fstWord res == [true] then true :: fstWord (sndWord (sndWord res)) else []

private theorem core_univRunOptW {ftU fu : Word → Word}
    (htU : CorePolyTimeFn ftU) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun x => univRunOptW (ftU x) (fu x)) := by
  let hp_fn : CorePolyTimeFn (fun p => univRunOptW (fstWord p) (sndWord p)) := by
    let capFn : Word → Word := fun p =>
      sndWord p ++ fstWord p ++ fstWord p ++ fstWord p ++ fstWord p ++ fstWord p ++ fstWord p ++
        [true, true, true, true]
    have ht := core_fst
    have hu0 := core_snd
    have hcap : CorePolyTimeFn capFn :=
      core_append (core_append (core_append (core_append (core_append (core_append
        (core_append hu0 ht) ht) ht) ht) ht) ht) (core_const [true, true, true, true])
    let stepFn : Word → Word → Word → Word := fun p _ st =>
      univRunStepW (fstWord p) (capFn p) st
    have hstep : CorePolyTimeFn (fun q =>
        stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
      (core_univRunStepW (core_comp ht core_fst) (core_comp hcap core_fst)
        (core_snd_of core_snd)).of_eq fun _ => rfl
    have hinit := core_pair (core_const [true])
      (core_pair hu0 (core_pair (core_const []) (core_const (pairWord [false] []))))
    let Inv : Word → Nat → Word → Prop := fun p k st =>
      ∃ ok rem val stk,
        st = pairWord ok (pairWord rem (pairWord val stk)) ∧
        ok.length ≤ 1 ∧ k ≤ (sndWord p).length ∧ rem.length ≤ (sndWord p).length ∧
        val.length ≤ (capFn p).length ∧
        stk.length ≤ (k + 1) * (4 * (capFn p).length + 10)
    have hfold := PNP.ImpagliazzoFiveWorldsCore.core_boundedIndexFold hu0 hinit hstep Inv 600 2
      (fun p => ⟨[true], sndWord p, [], pairWord [false] [], rfl, by simp, Nat.zero_le _, le_rfl,
        by simp, by
          simp only [pairWord_length, List.length_singleton, List.length_nil, Nat.zero_add,
            Nat.one_mul]
          omega⟩)
      (fun p k st hk ⟨ok, rem, val, stk, hst, hok, _, hrem, hval, hstk⟩ => by
        obtain ⟨ok', rem', val', stk', heq, hok', hrem', hval', hstk'⟩ :=
          univRunStepW_bounds (sndWord p).length (fstWord p) (capFn p) st
            ⟨ok, rem, val, stk, hst, hok, hrem, hval, hstk⟩
        exact ⟨ok', rem', val', stk', heq, hok', hk, hrem', hval', hstk'⟩)
      (fun p k st ⟨ok, rem, val, stk, hst, hok, hk_le, hrem, hval, hstk⟩ => by
        subst hst
        have hcap_le : (capFn p).length ≤ 7 * p.length + 4 := by
          have h1 := fstWord_length_le p; have h2 := sndWord_length_le p
          simp only [capFn, List.length_append, List.length_cons, List.length_nil]; omega
        have h1 : 1 ≤ (p.length + 1) ^ 2 := nat_pow_pos (Nat.succ_pos _) 2
        have hp1 : p.length + 1 ≤ (p.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
        have hmul1 : (k + 1) * (4 * (capFn p).length + 10) ≤
            (p.length + 1) * (28 * (p.length + 1) + 10) := by
          have hk1 : k + 1 ≤ p.length + 1 := by
            have := sndWord_length_le p; omega
          exact Nat.mul_le_mul hk1 (by omega)
        have hmul2 : (p.length + 1) * (28 * (p.length + 1) + 10) ≤ 38 * (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; nlinarith
        have h2 : (sndWord p).length ≤ p.length := sndWord_length_le p
        simp only [pairWord_length]; omega)
    exact (core_iteBool (core_eq (core_fst_of hfold) (core_const [true]))
      (core_consBit_of (core_fst_of (core_snd_of (core_snd_of hfold))) true)
      (core_const [])).of_eq fun _ => rfl
  exact (core_comp hp_fn (core_pair htU hu)).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private def univSteps : UnivProg → Nat
  | .raw _ _ => 1
  | .pairSeq p₁ p₂ => 3 + univSteps p₁ + univSteps p₂

private theorem univSteps_add_six_le : ∀ p : UnivProg,
    univSteps p + 6 ≤ (encodeUnivProg p).length
  | .raw M d => by
      have h := UniversalMachineNKt.encodeUnivProg_length_ge_seven (.raw M d)
      dsimp only [univSteps]; omega
  | .pairSeq p₁ p₂ => by
      have h1 := univSteps_add_six_le p₁
      have h2 := univSteps_add_six_le p₂
      simp only [univSteps, encodeUnivProg, List.length_cons, List.length_append]
      omega

private theorem nat_le_two_pow_self (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem bitWidth_le_add_one (n : Nat) : bitWidth n ≤ n + 1 := by
  dsimp only [bitWidth]
  cases n with
  | zero => simp
  | succ m =>
      have hle1 := UniversalMachineNKt.two_pow_log2_le (m + 1) (by omega)
      have hle2 := nat_le_two_pow_self (Nat.log2 (m + 1))
      omega

private theorem univRun_output_bound_of_aux_le : ∀ (q : UnivProg) (aux : Word) (t : Nat) (out : Word),
    aux.length ≤ t → univRun q aux t = some out →
    out.length ≤ (encodeUnivProg q).length + 6 * t + 4
  | .raw M d, aux, t, out, haux, hr => by
      have hb := univRun_output_length_le (.raw M d) aux out t hr
      omega
  | .pairSeq p₁ p₂, aux, t, out, _, hr => by
      simp only [univRun] at hr
      cases h1 : univRun p₁ aux t with
      | none => simp [h1] at hr
      | some x =>
          simp only [h1] at hr
          cases h2 : univRun p₂ x t with
          | none => simp [h2] at hr
          | some y =>
              simp only [h2] at hr
              split_ifs at hr with hxy
              · cases hr
                have hp : (UniversalMachineNKt.pairWord x y).length =
                    x.length + y.length + 2 * bitWidth x.length + 1 :=
                  UniversalMachineNKt.pairWord_length x y
                have hbw : bitWidth x.length ≤ x.length + 1 := bitWidth_le_add_one x.length
                simp only [encodeUnivProg, List.length_cons, List.length_append]
                omega

private theorem univRunOptW_encodeUnivProg (p : UnivProg) (t : Nat) (out : Word)
    (hrun : univRun p [] t = some out) :
    univRunOptW (List.replicate t true) (encodeUnivProg p) = true :: out := by
  let tU := List.replicate t true
  let capOutU := encodeUnivProg p ++ tU ++ tU ++ tU ++ tU ++ tU ++ tU ++ [true, true, true, true]
  have hcap_len : capOutU.length = (encodeUnivProg p).length + 6 * t + 4 := by
    simp [capOutU, tU, List.length_append, List.length_replicate]; omega
  have hrun_q : ∀ (q : UnivProg) (aux rest val0 restStk : Word) (qout : Word),
      aux.length ≤ t → (encodeUnivProg q).length ≤ (encodeUnivProg p).length →
      univRun q aux t = some qout →
      (List.range (univSteps q)).foldl (fun st _ => univRunStepW tU capOutU st)
        (pairWord [true] (pairWord (encodeUnivProg q ++ rest)
          (pairWord val0 (pairWord (false :: aux) restStk)))) =
        pairWord [true] (pairWord rest (pairWord qout restStk)) := by
    intro q; induction q with
    | raw M d =>
        intro aux rest val0 restStk qout haux hqlen hq
        have hbm_run : runBMOutput M (if aux.isEmpty then d else univPairW aux d) t = some qout := by
          rw [univPairW_eq]
          simpa [univRun, UniversalMachineNKt.condInput] using hq
        have hq_len : qout.length ≤ capOutU.length := by
          have hb := univRun_output_bound_of_aux_le (.raw M d) aux t qout haux hq
          omega
        simp only [univSteps, List.range_one, List.foldl_cons, List.foldl_nil]
        dsimp only [univRunStepW, encodeUnivProg]
        rw [List.cons_append, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
          sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        simp only [beq_self_eq_true, ↓reduceIte, isEmpty_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, List.head?_cons, List.tail_cons,
          show (some false == some true) = false from rfl]
        rw [List.append_assoc, List.append_assoc, parseBMW_append]
        dsimp only [rawAfterMW]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hcap_d : d.length ≤ (d ++ rest).length := by simp
        have h1_d : 1 ≤ (UniversalMachineNKt.encodeNatPF d.length ++ (d ++ rest)).length := by
          have := UniversalMachineNKt.encodeNatPF_length_ge_three d.length
          simp only [List.length_append]; omega
        rw [parseNatPFClampedW_append h1_d d.length (d ++ rest), Nat.min_eq_right (le_trans hcap_d (by simp))]
        dsimp only [rawAfterLenW]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have hle_d : unaryLe (List.replicate d.length true)
            (List.replicate (d ++ rest).length true) = true := by
          rw [unaryLe_eq, List.length_replicate, List.length_replicate]
          exact decide_eq_true (by simp)
        simp only [beq_self_eq_true, ↓reduceIte, hle_d]
        rw [takeUnary_eq, dropUnary_eq, List.length_replicate,
          List.take_append_of_le_length le_rfl, List.take_length,
          List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
        have hev := evalBMBoundedOptW_eq M (if aux.isEmpty then d else univPairW aux d) t
        dsimp only [tU]; rw [hev, hbm_run]
        dsimp only [rawAfterEvalW]
        simp only [List.head?_cons, List.tail_cons]
        have hle_out : unaryLe (List.replicate qout.length true) capOutU = true := by
          rw [unaryLe_eq, List.length_replicate]; exact decide_eq_true hq_len
        simp only [beq_self_eq_true, hle_out, ↓reduceIte]
    | pairSeq p₁ p₂ ih1 ih2 =>
        intro aux rest val0 restStk qout haux hqlen hq
        simp only [univRun] at hq
        cases h1 : univRun p₁ aux t with
        | none => simp [h1] at hq
        | some x =>
            simp only [h1] at hq
            cases h2 : univRun p₂ x t with
            | none => simp [h2] at hq
            | some y =>
                simp only [h2] at hq
                split_ifs at hq with hxy
                · cases hq
                  have hqlen1 : (encodeUnivProg p₁).length ≤ (encodeUnivProg p).length := by
                    simp only [encodeUnivProg, List.length_cons, List.length_append] at hqlen
                    omega
                  have hqlen2 : (encodeUnivProg p₂).length ≤ (encodeUnivProg p).length := by
                    simp only [encodeUnivProg, List.length_cons, List.length_append] at hqlen
                    omega
                  have h1_step : univRunStepW tU capOutU
                      (pairWord [true] (pairWord (encodeUnivProg (.pairSeq p₁ p₂) ++ rest)
                        (pairWord val0 (pairWord (false :: aux) restStk)))) =
                      pairWord [true] (pairWord (encodeUnivProg p₁ ++ (encodeUnivProg p₂ ++ rest))
                        (pairWord val0 (pairWord (false :: aux) (pairWord [true, false] restStk)))) := by
                    dsimp only [univRunStepW, encodeUnivProg]
                    rw [List.cons_append, List.append_assoc, fstWord_pairWord, sndWord_pairWord,
                      fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                      fstWord_pairWord, sndWord_pairWord]
                    simp [isEmpty_pairWord]
                  have h2_step : univRunStepW tU capOutU
                      (pairWord [true] (pairWord (encodeUnivProg p₂ ++ rest)
                        (pairWord x (pairWord [true, false] restStk)))) =
                      pairWord [true] (pairWord (encodeUnivProg p₂ ++ rest)
                        (pairWord x (pairWord (false :: x) (pairWord ([true, true] ++ x) restStk)))) := by
                    dsimp only [univRunStepW]
                    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                      fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
                    simp [isEmpty_pairWord]
                  have hbw_x : bitWidth x.length ≤ x.length + 1 := bitWidth_le_add_one x.length
                  have hxy_cap : (univPairW x y).length ≤ capOutU.length := by
                    rw [univPairW_eq, UniversalMachineNKt.pairWord_length, hcap_len]; omega
                  have h3_step : univRunStepW tU capOutU
                      (pairWord [true] (pairWord rest
                        (pairWord y (pairWord ([true, true] ++ x) restStk)))) =
                      pairWord [true] (pairWord rest (pairWord (UniversalMachineNKt.pairWord x y) restStk)) := by
                    dsimp only [univRunStepW]
                    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                      fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                      show [true, true] ++ x = true :: true :: x from rfl]
                    have hle1 : unaryLe (List.replicate x.length true ++ List.replicate y.length true)
                        tU = true := by
                      rw [unaryLe_eq, List.length_append, List.length_replicate, List.length_replicate]
                      dsimp only [tU]; rw [List.length_replicate]; exact decide_eq_true hxy
                    have hle2 : unaryLe (List.replicate (univPairW x y).length true) capOutU = true := by
                      rw [unaryLe_eq, List.length_replicate]; exact decide_eq_true hxy_cap
                    simp only [beq_self_eq_true, ↓reduceIte, isEmpty_pairWord, List.isEmpty_cons,
                      Bool.false_eq_true, List.head?_cons, List.tail_cons, hle1]
                    simp only [hle2, ↓reduceIte]
                    rw [univPairW_eq]
                  have hsplit : univSteps (.pairSeq p₁ p₂) =
                      1 + (univSteps p₁ + (1 + (univSteps p₂ + 1))) := by
                    dsimp only [univSteps]; omega
                  rw [hsplit, List.range_add, List.foldl_append, List.foldl_map, List.range_one,
                    List.foldl_cons, List.foldl_nil, h1_step]
                  rw [List.range_add, List.foldl_append, List.foldl_map,
                    ih1 aux (encodeUnivProg p₂ ++ rest) val0 (pairWord [true, false] restStk) x
                      haux hqlen1 h1]
                  rw [List.range_add, List.foldl_append, List.foldl_map, List.range_one,
                    List.foldl_cons, List.foldl_nil, h2_step]
                  rw [List.range_add, List.foldl_append, List.foldl_map,
                    ih2 x rest x (pairWord ([true, true] ++ x) restStk) y (by omega) hqlen2 h2]
                  rw [List.range_one, List.foldl_cons, List.foldl_nil, h3_step]
  have hidle : ∀ (k : Nat) (ok rem val : Word),
      (List.range k).foldl (fun st _ => univRunStepW tU capOutU st)
        (pairWord ok (pairWord rem (pairWord val []))) =
      pairWord ok (pairWord rem (pairWord val [])) := by
    intro k; induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
        intro ok rem val
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [univRunStepW]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord]
        by_cases hok1 : ok == [true]
        · simp [hok1]
        · simp [hok1]
  have hsteps_le : univSteps p ≤ (encodeUnivProg p).length := by
    have := univSteps_add_six_le p; omega
  have hlen_eq : (encodeUnivProg p).length =
      univSteps p + ((encodeUnivProg p).length - univSteps p) := by omega
  unfold univRunOptW; dsimp only
  have hcap_eq : encodeUnivProg p ++ List.replicate t true ++ List.replicate t true ++
      List.replicate t true ++ List.replicate t true ++ List.replicate t true ++
      List.replicate t true ++ [true, true, true, true] = capOutU := rfl
  rw [hcap_eq, hlen_eq, List.range_add, List.foldl_append, List.foldl_map]
  have h1 := hrun_q p [] [] [] [] out (Nat.zero_le t) le_rfl hrun
  rw [List.append_nil] at h1
  rw [h1]
  have h2 := hidle ((encodeUnivProg p).length - univSteps p) [true] [] out
  rw [h2, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, fstWord_pairWord]
  simp

private theorem bitWidth_le_log2_succ_add_one (t : Nat) :
    bitWidth t ≤ Nat.log2 (t + 1) + 1 := by
  dsimp only [bitWidth]
  exact Nat.succ_le_succ (UniversalMachineNKt.log2_mono (Nat.le_succ t))

/-- **White-Box Universal `UnivProg` Composition (`hasBMKtBound_comp_bmPoly`):**
Every `BMPolyTimeFn F` preserves `bmKt` complexity up to `|z| + O(s + bitWidth |z| + 1)`. -/
theorem hasBMKtBound_comp_bmPoly {F : Word → Word} (hF : BMPolyTimeFn F) :
    ∃ cF : Nat, ∀ (x z : Word) (s : Nat),
      HasBMKtBound x s →
      HasBMKtBound (F (pairWord x z)) (z.length + cF * (s + bitWidth (z.length + 2) + 1)) := by
  have hF_core : CorePolyTimeFn F := (corePolyTimeFn_iff_bmPolyTimeFn F).mpr hF
  let G : Word → Word := fun inp =>
    let tU := fstWord inp
    let pz := sndWord inp
    let res := univRunOptW tU (fstWord pz)
    if res.head? == some true then F (pairWord res.tail (sndWord pz)) else []
  have hG_core : CorePolyTimeFn G := by
    have hres := core_univRunOptW core_fst (core_fst_of core_snd)
    have hFapp := core_comp hF_core (core_pair (core_tailW_of hres) (core_snd_of core_snd))
    exact (core_ite hres hFapp (core_const [])).of_eq fun _ => rfl
  obtain ⟨wG⟩ := (corePolyTimeFn_iff_bmPolyTimeFn G).mp hG_core
  let U := expandPrefixBlock.chainProgram wG.prog
  let cF := (wG.deg + 12) * 6 + Nat.log2 (wG.coeff + 1) + (encodeBM U).length + 40
  refine ⟨cF, fun x z s hx => ?_⟩
  rcases hx with ⟨p, t, hpt, hr⟩
  let d := UniversalMachineNKt.encodeNatPF t ++ pairWord (encodeUnivProg p) z
  let t_sim :=
    16 * (7 * t + (5 * t + 11) * bitWidth t + 10) *
      ((pairWord (encodeUnivProg p) z).length + 2 * t + 3 * bitWidth t + 13) +
    wG.coeff *
      ((pairWord (List.replicate t true) (pairWord (encodeUnivProg p) z)).length + 1) ^ wG.deg
  have htail : evalTransducer wG.prog
      (pairWord (List.replicate t true) (pairWord (encodeUnivProg p) z))
      (wG.coeff * ((pairWord (List.replicate t true)
        (pairWord (encodeUnivProg p) z)).length + 1) ^ wG.deg) =
      some (F (pairWord x z)) := by
    have hs := wG.spec (pairWord (List.replicate t true) (pairWord (encodeUnivProg p) z))
    have hG_eq : G (pairWord (List.replicate t true) (pairWord (encodeUnivProg p) z)) =
        F (pairWord x z) := by
      dsimp only [G]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        univRunOptW_encodeUnivProg p t x hr]
      rfl
    rwa [hG_eq] at hs
  have hev : evalTransducer U d t_sim = some (F (pairWord x z)) :=
    expandPrefixBlock_chain_evalTransducer wG.prog t (pairWord (encodeUnivProg p) z)
      (F (pairWord x z)) _ htail
  rw [evalTransducer_eq_runBMOutput] at hev
  have hkt := bm_univ_invariance U d (F (pairWord x z)) t_sim hev
  refine UniversalMachineNKt.hasBMKtBound_mono ?_ hkt
  -- Now bound `d.length`, `Nat.log2 (t_sim + 1)`, and `Nat.log2 d.length`.
  have hbw_t : bitWidth t ≤ Nat.log2 (t + 1) + 1 := bitWidth_le_log2_succ_add_one t
  have ht_lt : t < 2 ^ (Nat.log2 (t + 1) + 1) := by
    have := UniversalMachineNKt.lt_two_pow_log2_succ (t + 1)
    omega
  have ha_le : (encodeUnivProg p).length ≤ s := by omega
  have hb_le : Nat.log2 (t + 1) ≤ s := by omega
  have hd_len : d.length ≤ 2 * s + z.length + 5 := by
    have hpf : (UniversalMachineNKt.encodeNatPF t).length = 2 * bitWidth t + 1 :=
      UniversalMachineNKt.encodeNatPF_length t
    simp only [d, List.length_append, hpf, pairWord_length]
    omega
  have hlog_d : Nat.log2 d.length ≤ s + bitWidth (z.length + 2) + 4 := by
    have h2s : 2 * s + 5 ≤ 2 ^ (s + 3) := by
      have h1 := nat_le_two_pow_self s
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [Nat.pow_add]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have hz_lt : z.length + 2 < 2 ^ bitWidth (z.length + 2) := lt_two_pow_bitWidth (z.length + 2)
    have hsum_lt : d.length < 2 ^ (s + bitWidth (z.length + 2) + 4 + 1) := by
      have hp1 : 1 ≤ 2 ^ (s + 3) := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ bitWidth (z.length + 2) := Nat.one_le_two_pow
      have hmul : 2 ^ (s + 3) * 2 ^ bitWidth (z.length + 2) =
          2 ^ (s + 3 + bitWidth (z.length + 2)) := (Nat.pow_add ..).symm
      have hexp : s + 3 + bitWidth (z.length + 2) ≤ s + bitWidth (z.length + 2) + 4 + 1 := by omega
      have hpow_le : 2 ^ (s + 3 + bitWidth (z.length + 2)) ≤
          2 ^ (s + bitWidth (z.length + 2) + 4 + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
      nlinarith
    exact UniversalMachineNKt.log2_le_of_lt_two_pow d.length _ hsum_lt
  have ht_le_pow : t + 1 ≤ 2 ^ (s + 1) :=
    le_trans (Nat.le_of_lt (UniversalMachineNKt.lt_two_pow_log2_succ (t + 1)))
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have hs_pow : s ≤ 2 ^ s := nat_le_two_pow_self s
  have hz_lt : z.length + 2 < 2 ^ bitWidth (z.length + 2) := lt_two_pow_bitWidth (z.length + 2)
  have hE1 : 16 * (7 * t + (5 * t + 11) * bitWidth t + 10) ≤ 2 ^ (2 * s + 14) := by
    have hmul : bitWidth t ≤ s + 2 := by omega
    have h2 : s + 2 ≤ 2 ^ (s + 2) := nat_le_two_pow_self (s + 2)
    have hprod : (5 * t + 11) * bitWidth t ≤ 2 ^ (s + 4) * 2 ^ (s + 2) := by
      apply Nat.mul_le_mul
      · have hp1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
        rw [show s + 4 = (s + 1) + 3 by omega, Nat.pow_add]
        simp only [Nat.pow_succ, Nat.pow_zero]; omega
      · exact le_trans hmul h2
    have hpow_add : 2 ^ (s + 4) * 2 ^ (s + 2) = 2 ^ (2 * s + 6) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow_add] at hprod
    have hp6 : 64 ≤ 2 ^ (2 * s + 6) :=
      le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have h7 : 7 * t + 10 ≤ 2 ^ (2 * s + 6) * 8 := by
      have : 2 ^ (s + 1) ≤ 2 ^ (2 * s + 6) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have h9 : 7 * t + (5 * t + 11) * bitWidth t + 10 ≤ 16 * 2 ^ (2 * s + 6) := by omega
    calc 16 * (7 * t + (5 * t + 11) * bitWidth t + 10)
        ≤ 16 * (16 * 2 ^ (2 * s + 6)) := Nat.mul_le_mul_left 16 h9
      _ = 2 ^ (2 * s + 14) := by
          rw [show 2 * s + 14 = (2 * s + 6) + 8 by omega, Nat.pow_add]; ring
  have hE2 : (pairWord (encodeUnivProg p) z).length + 2 * t + 3 * bitWidth t + 13 ≤
      2 ^ (s + bitWidth (z.length + 2) + 5) := by
    have hpair : (pairWord (encodeUnivProg p) z).length = 2 * (encodeUnivProg p).length + z.length + 1 :=
      pairWord_length _ _
    have h1 := Nat.one_le_two_pow (n := s + 5)
    have h2 := Nat.one_le_two_pow (n := bitWidth (z.length + 2))
    have h3 : 2 * s + 2 * t + 3 * bitWidth t + 14 ≤ 2 ^ (s + 5) := by
      have hp1 : 2 ≤ 2 ^ (s + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := s); omega
      rw [show s + 5 = (s + 1) + 4 by omega, Nat.pow_add]; simp only [Nat.pow_succ, Nat.pow_zero]
      have : s ≤ 2 ^ (s + 1) := le_trans hs_pow (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      omega
    have hm : 2 ^ (s + 5) * 2 ^ bitWidth (z.length + 2) =
        2 ^ (s + bitWidth (z.length + 2) + 5) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul : 2 ^ (s + 5) + 2 ^ bitWidth (z.length + 2) ≤
        2 ^ (s + 5) * 2 ^ bitWidth (z.length + 2) + 1 := by
      obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le' h1
      obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_le' h2
      rw [hA, hB]; nlinarith
    rw [hm] at hmul
    omega
  have hE3 : (pairWord (List.replicate t true) (pairWord (encodeUnivProg p) z)).length + 1 ≤
      2 ^ (s + bitWidth (z.length + 2) + 5) := by
    simp only [pairWord_length, List.length_replicate]
    have h1 := Nat.one_le_two_pow (n := s + 5)
    have h2 := Nat.one_le_two_pow (n := bitWidth (z.length + 2))
    have h3 : 2 * t + 2 * (encodeUnivProg p).length + 2 ≤ 2 ^ (s + 5) := by
      have hp1 : 2 ≤ 2 ^ (s + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := s); omega
      rw [show s + 5 = (s + 1) + 4 by omega, Nat.pow_add]; simp only [Nat.pow_succ, Nat.pow_zero]
      have : s ≤ 2 ^ (s + 1) := le_trans hs_pow (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      omega
    have hm : 2 ^ (s + 5) * 2 ^ bitWidth (z.length + 2) =
        2 ^ (s + bitWidth (z.length + 2) + 5) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul : 2 ^ (s + 5) + 2 ^ bitWidth (z.length + 2) ≤
        2 ^ (s + 5) * 2 ^ bitWidth (z.length + 2) + 1 := by
      obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le' h1
      obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_le' h2
      rw [hA, hB]; nlinarith
    rw [hm] at hmul
    omega
  have ht_sim_le : t_sim + 1 ≤
      (wG.coeff + 1) * (2 ^ (s + bitWidth (z.length + 2) + 5)) ^ (wG.deg + 4) + 1 := by
    have hA : 16 * (7 * t + (5 * t + 11) * bitWidth t + 10) *
        ((pairWord (encodeUnivProg p) z).length + 2 * t + 3 * bitWidth t + 13) ≤
        2 ^ (2 * s + 14) * 2 ^ (s + bitWidth (z.length + 2) + 5) :=
      Nat.mul_le_mul hE1 hE2
    have hA2 : 2 ^ (2 * s + 14) * 2 ^ (s + bitWidth (z.length + 2) + 5) ≤
        (2 ^ (s + bitWidth (z.length + 2) + 5)) ^ (wG.deg + 4) := by
      have hsub1 : 2 ^ (2 * s + 14) * 2 ^ (s + bitWidth (z.length + 2) + 5) =
          2 ^ (2 * s + 14 + (s + bitWidth (z.length + 2) + 5)) := (Nat.pow_add ..).symm
      have hsub2 : (2 ^ (s + bitWidth (z.length + 2) + 5)) ^ (wG.deg + 4) =
          2 ^ ((s + bitWidth (z.length + 2) + 5) * (wG.deg + 4)) := (Nat.pow_mul ..).symm
      rw [hsub1, hsub2]
      apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      have hbw1 : 1 ≤ bitWidth (z.length + 2) := by dsimp only [bitWidth]; omega
      have h4m : (s + bitWidth (z.length + 2) + 5) * 4 ≤
          (s + bitWidth (z.length + 2) + 5) * (wG.deg + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hB : wG.coeff * ((pairWord (List.replicate t true)
        (pairWord (encodeUnivProg p) z)).length + 1) ^ wG.deg ≤
        wG.coeff * (2 ^ (s + bitWidth (z.length + 2) + 5)) ^ (wG.deg + 4) := by
      apply Nat.mul_le_mul_left
      exact le_trans (Nat.pow_le_pow_left hE3 wG.deg)
        (Nat.pow_le_pow_right (Nat.one_le_two_pow) (by omega))
    dsimp only [t_sim]
    rw [Nat.add_mul wG.coeff 1 _, Nat.one_mul]
    have h1 := le_trans hA hA2
    omega
  have hlog_sim : Nat.log2 (t_sim + 1) ≤
      Nat.log2 (wG.coeff + 1 + 1) +
        (wG.deg + 4) * (s + bitWidth (z.length + 2) + 5) + (wG.deg + 4) + 2 := by
    have hm1 := UniversalMachineNKt.log2_mono ht_sim_le
    have hm2 := UniversalMachineNKt.log2_mul_pow_add_one_le
      (wG.coeff + 1) (2 ^ (s + bitWidth (z.length + 2) + 5)) (wG.deg + 4)
    rw [UniversalMachineNKt.log2_two_pow] at hm2
    exact le_trans hm1 hm2
  have hc_log : Nat.log2 (wG.coeff + 1 + 1) ≤ Nat.log2 (wG.coeff + 1) + 1 := by
    have hlt := UniversalMachineNKt.lt_two_pow_log2_succ (wG.coeff + 1)
    have hp : wG.coeff + 1 + 1 < 2 ^ ((Nat.log2 (wG.coeff + 1) + 1) + 1) := by
      rw [Nat.pow_succ]; omega
    exact UniversalMachineNKt.log2_le_of_lt_two_pow _ _ hp
  have hmul_cF :
      (wG.deg + 4) * (s + bitWidth (z.length + 2) + 5) ≤
        ((wG.deg + 4) * 5) * (s + bitWidth (z.length + 2) + 1) := by
    have h1 : s + bitWidth (z.length + 2) + 5 ≤ 5 * (s + bitWidth (z.length + 2) + 1) := by omega
    calc (wG.deg + 4) * (s + bitWidth (z.length + 2) + 5)
        ≤ (wG.deg + 4) * (5 * (s + bitWidth (z.length + 2) + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = ((wG.deg + 4) * 5) * (s + bitWidth (z.length + 2) + 1) := (Nat.mul_assoc ..).symm
  have h4_mul : 5 * (s + bitWidth (z.length + 2) + 1) +
      ((wG.deg + 4) * 5) * (s + bitWidth (z.length + 2) + 1) =
      ((wG.deg + 5) * 5) * (s + bitWidth (z.length + 2) + 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  have hrest_mul : (Nat.log2 (wG.coeff + 1) + wG.deg + (encodeBM U).length + 26) ≤
      (Nat.log2 (wG.coeff + 1) + wG.deg + (encodeBM U).length + 40) *
        (s + bitWidth (z.length + 2) + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ s + bitWidth (z.length + 2) + 1))
  have hcF_eq : cF = (wG.deg + 12) * 6 + Nat.log2 (wG.coeff + 1) + (encodeBM U).length + 40 := rfl
  have hcomb : ((wG.deg + 5) * 5 +
      (Nat.log2 (wG.coeff + 1) + wG.deg + (encodeBM U).length + 40)) *
      (s + bitWidth (z.length + 2) + 1) ≤ cF * (s + bitWidth (z.length + 2) + 1) := by
    apply Nat.mul_le_mul_right
    have h54 : (wG.deg + 5) * 5 + wG.deg ≤ (wG.deg + 12) * 6 := by omega
    omega
  rw [Nat.add_mul] at hcomb
  omega

end PNP.HiraharaUnivInterpCore
