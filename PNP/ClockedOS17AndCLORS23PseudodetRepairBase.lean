/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.OS17PseudodeterministicModelCore
import PNP.OS17PSPACEWinWinAndNWGeneratorCore
import PNP.OS17SubexpConstructionsAndSharpnessTheorem
import PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
import PNP.HeytingFPBinaryBridge
import PNP.CuttingPlanesWordArith
import PNP.ClockedAlternationCore
import PNP.ImpagliazzoFiveWorldsCore
import PNP.HiraharaBerlekampWelchCore
import PNP.BFTNonrelativizingMAExpCore
import PNP.HardnessVsRandomnessNW

/-!
# Clocked Repair Base of Pseudodeterministic Search & Oracle Classes (`OS '17` & `CLORS '23`)

This additive base module (Part 1 of 2, paired with `PNP.ClockedOS17AndCLORS23PseudodetRepairCore`)
documents and repairs the unclocked collapse in the legacy
Oliveira–Santhanam (*STOC '17*, `doi:10.1145/3055399.3055500`) and
Chen–Lu–Oliveira–Ren–Santhanam (*FOCS '23*, `doi:10.1109/FOCS57990.2023.00074`)
pseudodeterministic search, hitting-set, bit-oracle, and generator formalizations without
modifying any upstream file:

1. **Legacy Refutations (`Section 2`):**
   - `refute_os17_all_search_and_oracle_classes_collapse`: proves that unclocked
     `DetSearchProg`, `RandSearchProg`, `HittingSetGen`, `TwoSidedRandBitOracle`, and
     `ZeroErrorRandBitOracle` collapse at `timeBound = 0, randBits = 0`, rendering
     `UniformPSPACECollapseBridge F k c` vacuously true for every `F, k, c` (even
     `F := fun _ _ => false`).
   - `refute_clors23_ae_io_polyPseudodet_collapse`: proves that unclocked `AEPolyPseudodet Q`
     and `IOPolyPseudodet Q` hold for every eventually-nonempty predicate `Q` at `randLen = 0,
     timeC = 0, timeK = 0`, and that `DensePProperty` imposes zero decidability constraint on
     its predicate `Q` (`timeC = 0, timeK = 0`).
2. **Clocked `Type 0` Carriers (`Section 3`):**
   - Replaces unclocked function-valued fields with `BinaryMachine.Program`, `BMPolyTimeFn`,
     and `BMDecidableInP` witnesses in `ClockedDetSearchProg`, `ClockedRandSearchProg`,
     `ClockedHittingSetGen`, `ClockedZeroErrorRandBitOracle`, `ClockedDensePProperty`,
     `ClockedPolyPseudodetGenerator`, `ClockedIOPolyPseudodet`, and `ClockedAEPolyPseudodet`.
3. **Anti-Collapse & Concrete Inhabitedness (`Section 4`):**
   - Proves `T = 0` blindness on `ClockedDetSearchProg`, `ClockedRandSearchProg`,
     `ClockedHittingSetGen`, and `ClockedZeroErrorRandBitOracle` via prefix tag protection.
   - Proves Cantor diagonalization over countable `BinaryMachine.Program` pairs (`∃ Q`
     eventually-nonempty outside `ClockedIOPolyPseudodet` and outside all clocked OS17 search
     and hitting-set classes).
   - Exhibits concrete inhabitedness witnesses for `allOnes` and the `n = 4` primes `{11, 13}`
     (`isNBitPrime` count `2 / 16 = 1 / 8 ≥ 1 / 125`).
4. **Re-Anchored `OS '17` Base (`Section 5A`):**
   - Compiles `clockedAssembleFromZeroError` (`CorePolyTimeFn` + `evalBMCodeBounded`) and proves
     `clocked_zppBitOracle_to_zeroErrorPseudoDet`.
   - `PNP.ClockedOS17AndCLORS23PseudodetRepairCore` builds `clockedOS17NWSearchProg` and the
     remaining re-anchored `OS '17` and `CLORS '23` theorems on top of this module.
-/

set_option autoImplicit false

namespace PNP.ClockedOS17AndCLORS23PseudodetRepairBase

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel bmTuple2 bmTuple3)
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
   fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec haltWordOutput isHaltConfig tapeWord readTapePrefix
   BMTransducerWitness BMPolyTimeFn BMPolyTimeFn.of_eq BMDeciderWitness BMDecidableInP
   CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_comp core_pair
   core_append core_eq core_ite core_iteBool core_fst core_snd core_tailW core_consBit
   core_headBit core_isNil core_loopBits_bounded core_polyBudget_of
   bmDecider_to_coreWordExpr_polyTimeFn bmPolyTimeFn_evalBMCodeBounded
   core_evalBMCodeBounded evalBMCodeBounded evalBMCodeBounded_eq encBMProg
   SProg SState SRuns SRun compileSProg compileSProg_exec
   RProg RState RRuns RRun compileRProg compileRProg_runs initSState initRState rtotalLen
   shiftBMRow stoList warena wslot blanks rView supd totalLen)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB
   isCanonNatB isCanonNatB_encodeNatB trimZerosW trimZerosW_spec
   core_trimZerosW_of core_isCanonNatB_of addNatB addNatB_spec core_addNatB_of
   subNatB subNatB_spec core_subNatB_of ltNatB ltNatB_iff core_ltNatB_of
   mulNatB mulNatB_spec core_mulNatB_of core_fst_of core_snd_of core_tailW_of
   core_isNil_of core_consBit_of core_headBool_of core_notW core_orW core_xorW core_revW_of)
open PNP.OS17PseudodeterministicModelCore
open PNP.OS17PSPACEWinWinAndNWGeneratorCore
open PNP.OS17SubexpConstructionsAndSharpnessTheorem
open PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
open PNP.BFTNonrelativizingMAExpCore
  (setR6 rtotalLen_setR6 makePairR makePairR_run filter_length_le_of_imp_local)
open PNP.ImpagliazzoFiveWorldsCore (core_boundedIndexFold unaryLe unaryLe_eq core_unaryLe)
open PNP.HiraharaBerlekampWelchCore
  (uDivMod uDivMod_eq core_uDivMod uAddMod zmod_uAddMod_eq core_uAddMod
   uMulMod zmod_uMulMod_eq core_uMulMod tableauToB2 tableauToB2_spec)
open PNP.Nisan91AC0DesignCore (polyCoeff evalPolyAt pairToFinSq polyGraphSet polyDesignFull)
open PNP.HardnessVsRandomnessNW
  (finsetElems mem_finsetElems finsetElems_nodup restrictBit nwGen evalB2Fin finVecToWord
   finVecToWord_length)
open PNP.NearMaxCircuitAndLinearBounds (wordToNat)

/-! ## Section 1: Packet Encodings, Output Decoders, Determinism, and `composeSProgBM` -/

section PacketPrimitives

/-- Canonical search input packet encoding `(1^n, r)` behind two leading `false` guard bits so
every `T = 0` machine is unable to emit a tagged `true :: _` witness. -/
def encodeSearchInput (n : Nat) (r : Word) : Word :=
  false :: false :: bmTuple2 (List.replicate n true) r

/-- Canonical bit-oracle query packet encoding `(1^n, 1^i, r)` behind two leading `false` guard
bits. -/
def encodeBitQueryInput (n i : Nat) (r : Word) : Word :=
  false :: false :: bmTuple3 (List.replicate n true) (List.replicate i true) r

/-- Tag-checked witness decoder for clocked search programs: requires leading tag bit `true`. -/
def decodeSearchOutput : Word → Option Word
  | true :: y => some y
  | _ => none

/-- Tag-checked zero-error bit-oracle decoder: `true :: true :: b :: _` yields `some b`; all other
halted outputs (including `true :: false :: _` or guard-failing `false :: _`) abstain as `none`. -/
def decodeBitAnswer : Word → Option Bool
  | true :: true :: b :: _ => some b
  | _ => none

/-- Definitional bridge between `bmTuple2` and `pairWord`. -/
theorem bmTuple2_eq_pairWord (x u : Word) : bmTuple2 x u = pairWord x u := rfl

/-- Definitional bridge between `bmTuple3` and nested `pairWord`. -/
theorem bmTuple3_eq_pairWord (x u v : Word) :
    bmTuple3 x u v = pairWord x (pairWord u v) := rfl

/-- Fuel monotonicity for `evalTransducer`: a halted output persists at all larger fuel values. -/
theorem evalTransducer_mono_fuel {p : PNP.BinaryMachine.Program} {x w : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : evalTransducer p x t₁ = some w) :
    evalTransducer p x t₂ = some w := by
  rw [evalTransducer_spec] at h ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := h
  exact ⟨t, le_trans ht hle, fin, hex, ho⟩

/-- Output uniqueness for `evalTransducer`: two halting runs on the same `(p, x)` must agree. -/
theorem evalTransducer_unique {p : PNP.BinaryMachine.Program} {x w₁ w₂ : Word} {t₁ t₂ : Nat}
    (h1 : evalTransducer p x t₁ = some w₁) (h2 : evalTransducer p x t₂ = some w₂) :
    w₁ = w₂ := by
  have h1' := evalTransducer_mono_fuel (Nat.le_max_left t₁ t₂) h1
  have h2' := evalTransducer_mono_fuel (Nat.le_max_right t₁ t₂) h2
  rw [h1'] at h2'
  exact Option.some.inj h2'

/-- Any `BinaryMachine.Program` reaching a halted `evalTransducer` output has non-empty table. -/
theorem prog_ne_nil_of_evalTransducer_some {p : PNP.BinaryMachine.Program} {x w : Word} {t : Nat}
    (h : evalTransducer p x t = some w) : p ≠ [] := by
  intro he
  rw [he] at h
  simp [evalTransducer, haltWordOutput, isHaltConfig, PNP.BinaryMachine.lookup] at h

private theorem readTapePrefix_map_some_eq : ∀ pkt : Word, readTapePrefix (pkt.map some) = pkt
  | [] => rfl
  | b :: bs => congrArg (b :: ·) (readTapePrefix_map_some_eq bs)

private theorem evalTransducer_zero_of_false_cons (p : PNP.BinaryMachine.Program) (pkt : Word) :
    evalTransducer p (false :: pkt) 0 = none ∨ evalTransducer p (false :: pkt) 0 = some (false :: pkt) := by
  unfold evalTransducer haltWordOutput isHaltConfig
  have hinit : (PNP.BinaryMachine.boundedRun p 0 (PNP.BinaryMachine.initial (false :: pkt))).1 =
      (0, ([], some false, pkt.map some)) := rfl
  rw [hinit]
  cases hlk : PNP.BinaryMachine.lookup p 0 (some false) with
  | none => exact Or.inl rfl
  | some ins =>
      by_cases h0 : ins.2 = 0
      · right; simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        unfold tapeWord; simp only [readTapePrefix, readTapePrefix_map_some_eq]
      · left; simp [h0]

/-- Exact `T = 0` blindness under `decodeSearchOutput`: no `BinaryMachine.Program` can emit a
tagged witness in zero transitions on any `false :: false :: pkt` packet. -/
theorem evalTransducer_zero_bind_decodeSearchOutput (p : PNP.BinaryMachine.Program) (pkt : Word) :
    (evalTransducer p (false :: false :: pkt) 0).bind decodeSearchOutput = none := by
  rcases evalTransducer_zero_of_false_cons p (false :: pkt) with h | h <;> simp [h, decodeSearchOutput]

/-- Exact `T = 0` blindness under `decodeBitAnswer`: no `BinaryMachine.Program` can answer a bit
query in zero transitions on any `false :: false :: pkt` packet. -/
theorem evalTransducer_zero_bind_decodeBitAnswer (p : PNP.BinaryMachine.Program) (pkt : Word) :
    (evalTransducer p (false :: false :: pkt) 0).bind decodeBitAnswer = none := by
  rcases evalTransducer_zero_of_false_cons p (false :: pkt) with h | h <;> simp [h, decodeBitAnswer]

private theorem installed_compileSProg_prefix {k : Nat} (P : SProg (k + 1))
    (post : PNP.BinaryMachine.Program) (hpost : 0 < post.length) :
    PNP.BinaryBlock.Installed (compileSProg P)
      ((compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len) ++ post)
      0 (PNP.BinaryBlock.exits1 (compileSProg P).len) := by
  have hlen : ((compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len)).length =
      (compileSProg P).len := (compileSProg P).rows_length _ _
  refine ⟨fun _ => ?_, ?_, fun j hj => ?_⟩
  · simp [PNP.BinaryBlock.exits1, hlen]; omega
  · simp [hlen]
  · rw [Nat.zero_add, List.getElem?_append_left (by omega)]

private theorem shift_lookup_local (pre p : PNP.BinaryMachine.Program) (q : Nat)
    (a : PNP.BinaryMachine.Symbol) :
    PNP.BinaryMachine.lookup (pre ++ p.map (shiftBMRow pre.length)) (q + pre.length) a =
      (PNP.BinaryMachine.lookup p q a).map (fun ins => (ins.1 + pre.length, ins.2)) := by
  unfold PNP.BinaryMachine.lookup
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getElem?_map]
  cases hq : p[q]? with
  | none => rfl
  | some row =>
      simp only [Option.map_some, Option.bind_some, shiftBMRow, List.getElem?_map]
      cases row[Encodable.encode a]? <;> rfl

private theorem shift_executes_local (pre p : PNP.BinaryMachine.Program)
    {c c' : PNP.BinaryMachine.Config} {t : Nat}
    (he : PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p) c t c') :
    PNP.ClockedSearch.Executes (PNP.BinaryMachine.step (pre ++ p.map (shiftBMRow pre.length)))
      (c.1 + pre.length, c.2) t (c'.1 + pre.length, c'.2) := by
  induction he with
  | refl c => exact PNP.ClockedSearch.Executes.refl _
  | @next c₁ c₂ cf t hs _ ih =>
      refine PNP.ClockedSearch.Executes.next ?_ ih; unfold PNP.BinaryMachine.step at hs ⊢; rw [shift_lookup_local]
      cases hl : PNP.BinaryMachine.lookup p c₁.1 c₁.2.2.1 with
      | none => simp [hl] at hs
      | some ins =>
          simp only [hl, Option.bind_some, Option.map_some] at hs ⊢
          split_ifs at hs with hlt
          have hlt' : ins.1 + pre.length < (pre ++ p.map (shiftBMRow pre.length)).length := by simp; omega
          simp only [hlt', ↓reduceIte]; obtain ⟨t', ha, hce⟩ := Option.map_eq_some_iff.mp hs
          rw [ha, Option.map_some, ← hce]

private theorem shift_haltWordOutput_local (pre p : PNP.BinaryMachine.Program) (c : PNP.BinaryMachine.Config) :
    haltWordOutput (pre ++ p.map (shiftBMRow pre.length)) (c.1 + pre.length, c.2) = haltWordOutput p c := by
  unfold haltWordOutput isHaltConfig; rw [shift_lookup_local]
  cases PNP.BinaryMachine.lookup p c.1 c.2.2.1 <;> simp

private theorem stoList_eq_of_zero {k : Nat} (s : SState (k + 1)) (y : Word)
    (h0 : s 0 = y) (hrest : ∀ j : Fin (k + 1), j.val ≠ 0 → s j = []) :
    stoList s = y :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList]); intro i hi1 _
  simp only [stoList, List.getElem_map, List.getElem_finRange]
  cases i with
  | zero => exact h0
  | succ i' =>
      have hst : (stoList s).length = k + 1 := by simp [stoList]
      have hlt : i' + 1 < k + 1 := by rw [hst] at hi1; exact hi1
      simpa using hrest ⟨i' + 1, hlt⟩ (Nat.succ_ne_zero i')

private theorem warena_replicate_nil_local (k : Nat) : warena (List.replicate k ([] : Word)) = blanks k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, warena, wslot, List.map_nil, List.nil_append, ih, blanks,
      List.singleton_append]

/-- Sequential composition of an `SProg (k + 1)` stack machine (clearing stacks `1..k`) with
a downstream `BinaryMachine.Program` transducer `p2`. -/
def composeSProgBM {k : Nat} (P : SProg (k + 1)) (p2 : PNP.BinaryMachine.Program) : PNP.BinaryMachine.Program :=
  (compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len) ++ p2.map (shiftBMRow (compileSProg P).len)

/-- Operational correctness of `composeSProgBM`: if `P` maps `x` to `y` in `(t, m)` stack steps
and `p2` maps `y` to `z` in `T2` transitions, then `composeSProgBM P p2` maps `x` to `z` within
`16 * t * (m + (k + 1) + 1) + T2` physical transitions. -/
theorem evalTransducer_composeSProgBM {k : Nat} (P : SProg (k + 1))
    (p2 : PNP.BinaryMachine.Program) {x y z : Word} {t m T2 : Nat} {s' : SState (k + 1)}
    (hruns : SRuns P (initSState k x) t m s') (h0 : s' 0 = y)
    (hrest : ∀ j : Fin (k + 1), j.val ≠ 0 → s' j = []) (hp2 : evalTransducer p2 y T2 = some z) :
    evalTransducer (composeSProgBM P p2) x (16 * t * (m + (k + 1) + 1) + T2) = some z := by
  have hp2_pos : 0 < p2.length := List.length_pos_iff.mpr (prog_ne_nil_of_evalTransducer_some hp2)
  let pre := (compileSProg P).rows 0 (PNP.BinaryBlock.exits1 (compileSProg P).len)
  have hpre_len : pre.length = (compileSProg P).len := (compileSProg P).rows_length _ _
  let prog := composeSProgBM P p2
  have hprog_eq : prog = pre ++ p2.map (shiftBMRow pre.length) := by simp only [prog, composeSProgBM, pre, hpre_len]
  have hinstP := installed_compileSProg_prefix P (p2.map (shiftBMRow (compileSProg P).len)) (by simp [hp2_pos])
  obtain ⟨T1, nl', nr', hT1, hex1⟩ := compileSProg_exec hruns hinstP 0 0
  have hpad : ∀ (q : Nat) (w : Word) (nl nr : Nat),
      PNP.BinaryMachine.toConfig (q, rView (blanks nl) (warena (w :: List.replicate k []) ++ blanks (nr + 1))) =
      PNP.BinaryMachine.toConfig (q, (PNP.BinaryMachine.initial w).2) := by
    intro q w nl nr
    rw [warena, wslot, warena_replicate_nil_local, List.append_assoc, List.append_assoc,
      show [none] ++ (blanks k ++ blanks (nr + 1)) = List.replicate (k + nr + 2) none by
        simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]
        exact congrArg (fun n => List.replicate n none) (by omega)]
    cases w with
    | nil =>
        rw [show ([].map some ++ List.replicate (k + nr + 2) none : List PNP.BinaryMachine.Symbol) =
            none :: List.replicate (k + nr + 1) none by simp [List.replicate_succ]]
        simpa [rView, blanks, PNP.BinaryMachine.initial] using
          PNP.BinaryTapeCongruence.padding q [] [] none nl (k + nr + 1)
    | cons b bs =>
        simpa [rView, blanks, PNP.BinaryMachine.initial] using
          PNP.BinaryTapeCongruence.padding q [] (bs.map some) (some b) nl (k + nr + 2)
  have hinit_list : stoList (initSState k x) = x :: List.replicate k [] :=
    stoList_eq_of_zero (initSState k x) x rfl (fun j hj => by simp [initSState, hj])
  have hent : PNP.BinaryBlock.entry (compileSProg P) 0 (PNP.BinaryBlock.exits1 (compileSProg P).len) = 0 := by
    unfold PNP.BinaryBlock.entry PNP.BinaryBlock.exits1; split_ifs <;> first | assumption | rfl
  rw [hent, hinit_list] at hex1
  obtain ⟨mid, hex1_f, hmid_cfg⟩ := PNP.BinaryTapeCongruence.executes prog hex1 (hpad 0 x 0 0)
  have hmid_y :
      PNP.BinaryMachine.toConfig ((compileSProg P).len, rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))) =
      PNP.BinaryMachine.toConfig (0 + pre.length, (PNP.BinaryMachine.initial y).2) := by
    rw [stoList_eq_of_zero s' y h0 hrest, Nat.zero_add, hpre_len]; exact hpad (compileSProg P).len y nl' nr'
  obtain ⟨t2, ht2, fin2, hex2, hhalt2⟩ := (evalTransducer_spec p2 y T2 z).mp hp2
  have hex2_s := shift_executes_local pre p2 hex2; rw [← hprog_eq] at hex2_s
  obtain ⟨fin, hex2_f, hfin_cfg⟩ := PNP.BinaryTapeCongruence.executes prog hex2_s (hmid_cfg.symm.trans hmid_y).symm
  have hhalt_fin : haltWordOutput prog fin = some z := by
    rw [← PNP.HeytingFPBinaryBridge.haltWordOutput_of_toConfig_eq prog hfin_cfg, hprog_eq,
      shift_haltWordOutput_local, hhalt2]
  exact (evalTransducer_spec prog x _ z).mpr ⟨T1 + t2, by omega, fin, PNP.BinaryBlock.execComp hex1_f hex2_f, hhalt_fin⟩

/-- Compiles a Boolean-guard conditional from `CorePolyTimeFn` branches. -/
theorem core_ite_bool {P : Word → Bool} {t e : Word → Word}
    (hP : CorePolyTimeFn (fun x => [P x])) (ht : CorePolyTimeFn t) (he : CorePolyTimeFn e) :
    CorePolyTimeFn (fun x => if P x then t x else e x) :=
  (core_ite hP ht he).of_eq fun x => by cases P x <;> rfl

private theorem core_and_bool {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_ite ha hb (core_const [false])).of_eq fun x => by cases a x <;> cases b x <;> rfl

/-- Single fold step appending `blk` onto the accumulator while decrementing `rem`. -/
def repeatBlockStep (_ : Bool) (st blk : Word) : Word :=
  if (fstWord st).isEmpty then st else pairWord (fstWord st).tail (sndWord st ++ blk)

/-- Repeats block word `blk` `cnt.length` times. -/
def repeatBlockW (cnt blk : Word) : Word :=
  sndWord (cnt.foldl (fun st b => repeatBlockStep b st blk) (pairWord cnt []))

/-- `repeatBlockW cnt (replicate m b)` equals `replicate (cnt.length * m) b`. -/
theorem repeatBlockW_replicate (cnt : Word) (b : Bool) (m : Nat) :
    repeatBlockW cnt (List.replicate m b) = List.replicate (cnt.length * m) b := by
  have hgen : ∀ (xs rem : Word) (k : Nat), xs.length = rem.length → rem.length + k = cnt.length →
      xs.foldl (fun st bit => repeatBlockStep bit st (List.replicate m b)) (pairWord rem (List.replicate (k * m) b)) =
      pairWord [] (List.replicate (cnt.length * m) b) := by
    intro xs; induction xs with
    | nil =>
        intro rem k hxs hrk; have hnil : rem = [] := List.length_eq_zero_iff.mp (by simpa using hxs.symm)
        subst hnil; simp [show k = cnt.length by simpa using hrk]
    | cons _ tl ih =>
        intro rem k hxs hrk; cases rem with
        | nil => simp at hxs
        | cons _ rt =>
            simp only [List.foldl_cons, repeatBlockStep, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, ← List.replicate_add]
            rw [show k * m + m = (k + 1) * m by ring]
            exact ih rt (k + 1) (by simp only [List.length_cons] at hxs; omega)
              (by simp only [List.length_cons] at hrk; omega)
  have h0 := hgen cnt cnt 0 rfl (by simp)
  simp only [Nat.zero_mul, List.replicate_zero] at h0; simp [repeatBlockW, h0]

/-- Compiles `repeatBlockW` into `CorePolyTimeFn`. -/
theorem core_repeatBlockW {fc fb : Word → Word} (hc : CorePolyTimeFn fc) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => repeatBlockW (fc x) (fb x)) := by
  let Inv : Word → Word → Prop := fun u st => ∃ (rem acc : Word) (k : Nat), st = pairWord rem acc ∧
    rem.length + k = (fstWord u).length ∧ acc.length = k * (sndWord u).length
  have hrem := core_fst_of (core_fst_of core_snd); have hacc := core_snd_of (core_fst_of core_snd)
  have hstep : CorePolyTimeFn (fun p =>
      repeatBlockStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord (sndWord p)))) :=
    core_ite_bool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_pair (core_tailW_of hrem) (core_append hacc (core_snd_of (core_snd_of core_snd))))
  have hloop : CorePolyTimeFn (fun u =>
      (fstWord u).foldl (fun st b => repeatBlockStep b st (sndWord u)) (pairWord (fstWord u) [])) :=
    core_loopBits_bounded (stepFn := fun b st v => repeatBlockStep b st (sndWord v))
      core_fst (core_pair core_fst (core_const [])) hstep Inv 4 2 (fun u => ⟨fstWord u, [], 0, rfl, by simp, by simp⟩)
      (fun u _ st ⟨rem, acc, k, hst, hrk, hakk⟩ => by
        subst hst; have hfu := fstWord_length_le u; have hsu := sndWord_length_le u
        have hksu : k * (sndWord u).length ≤ u.length * u.length := Nat.mul_le_mul (by omega) hsu
        have hu2 : u.length * u.length ≤ (u.length + 1) ^ 2 := by nlinarith
        have hu1 : u.length ≤ (u.length + 1) ^ 2 := by nlinarith
        have h1_le : 1 ≤ (u.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        refine ⟨by rw [pairWord_length]; omega, ?_⟩; dsimp only [repeatBlockStep, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => exact ⟨[], acc, k, rfl, hrk, hakk⟩
        | cons _ rt =>
            refine ⟨rt, acc ++ sndWord u, k + 1, ?_, by simp only [List.length_cons] at hrk ⊢; omega,
              by rw [List.length_append, hakk, Nat.succ_mul]⟩
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.tail_cons])
  exact (core_comp (core_snd_of hloop) (core_pair hc hb)).of_eq fun x => by simp [repeatBlockW]

/-- Single fold step shifting one prefix bit of `rest` into `revChunk`. -/
def splitChunkStep (_ : Bool) (acc : Word) : Word :=
  let revChunk := fstWord acc; let rem := sndWord acc
  if rem.isEmpty then acc else pairWord (rem.headD false :: revChunk) rem.tail

/-- Splits `rest` into its length-`rW.length` prefix and suffix packed via `pairWord`. -/
def splitChunkW (rW rest : Word) : Word :=
  let st := rW.foldl (fun acc b => splitChunkStep b acc) (pairWord [] rest)
  pairWord (fstWord st).reverse (sndWord st)

/-- `splitChunkW rW rest` equals `pairWord (rest.take rW.length) (rest.drop rW.length)`. -/
theorem splitChunkW_eq (rW rest : Word) :
    splitChunkW rW rest = pairWord (rest.take rW.length) (rest.drop rW.length) := by
  have hgen : ∀ (xs revChunk rem : Word),
      let st := xs.foldl (fun acc b => splitChunkStep b acc) (pairWord revChunk rem)
      fstWord st = (rem.take xs.length).reverse ++ revChunk ∧ sndWord st = rem.drop xs.length := by
    intro xs; induction xs with
    | nil => intro revChunk rem; simp
    | cons b tl ih =>
        intro revChunk rem; simp only [List.foldl_cons]; cases rem with
        | nil => rw [show splitChunkStep b (pairWord revChunk []) = pairWord revChunk [] by simp [splitChunkStep]]
                 simpa using ih revChunk []
        | cons r rs =>
            rw [show splitChunkStep b (pairWord revChunk (r :: rs)) = pairWord (r :: revChunk) rs by
              simp [splitChunkStep]]
            obtain ⟨ht, hd⟩ := ih (r :: revChunk) rs; exact ⟨by simp [ht, List.take_succ_cons], hd⟩
  obtain ⟨ht, hd⟩ := hgen rW [] rest; simp only [splitChunkW, ht, List.append_nil, List.reverse_reverse, hd]

private theorem splitChunkW_spec (rW rest : Word) :
    (rW.length ≤ rest.length → splitChunkW rW rest = pairWord (rest.take rW.length) (rest.drop rW.length)) ∧
    (fstWord (splitChunkW rW rest)).length ≤ rest.length ∧ (sndWord (splitChunkW rW rest)).length ≤ rest.length :=
  ⟨fun _ => splitChunkW_eq rW rest, by simp [splitChunkW_eq, List.length_take],
    by simp [splitChunkW_eq, List.length_drop]⟩

/-- Compiles `splitChunkW` into `CorePolyTimeFn`. -/
theorem core_splitChunkW {fr frest : Word → Word} (hr : CorePolyTimeFn fr) (hrest : CorePolyTimeFn frest) :
    CorePolyTimeFn (fun x => splitChunkW (fr x) (frest x)) := by
  have hrev := core_fst_of (core_fst_of core_snd); have hrem := core_snd_of (core_fst_of core_snd)
  have hstep : CorePolyTimeFn (fun p => splitChunkStep ((fstWord p).headD false) (fstWord (sndWord p))) :=
    (core_ite_bool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_pair (core_ite_bool (core_headBool_of hrem) (core_consBit_of hrev true) (core_consBit_of hrev false))
        (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [splitChunkStep]
      cases (sndWord (fstWord (sndWord p))).isEmpty <;> cases (sndWord (fstWord (sndWord p))).headD false <;> rfl
  have hloop : CorePolyTimeFn (fun u =>
      (fstWord u).foldl (fun acc b => splitChunkStep b acc) (pairWord [] (sndWord u))) :=
    core_loopBits_bounded (stepFn := fun b acc _ => splitChunkStep b acc)
      core_fst (core_pair (core_const []) core_snd) hstep
      (fun u acc => ∃ a b : Word, acc = pairWord a b ∧ a.length + b.length ≤ (sndWord u).length) 4 1
      (fun u => ⟨[], sndWord u, rfl, by simp⟩)
      (fun u _ acc ⟨a, b, hacc, hab⟩ => by
        subst hacc; have hlen := sndWord_length_le u
        refine ⟨by rw [pairWord_length, pow_one]; omega, ?_⟩; cases b with
        | nil => exact ⟨a, [], by simp only [splitChunkStep, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte], hab⟩
        | cons bh bt =>
            exact ⟨bh :: a, bt, by simp only [splitChunkStep, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons],
              by simp only [List.length_cons] at hab ⊢; omega⟩)
  exact (core_comp (core_comp (core_pair (core_revW_of core_fst) core_snd) hloop)
    (core_pair hr hrest)).of_eq fun x => by simp only [splitChunkW, fstWord_pairWord, sndWord_pairWord]

end PacketPrimitives

/-! ## Section 2: Legacy Unclocked Refutations (`OS '17` & `CLORS '23`) -/

section LegacyRefutations

/-- **Refutation of All Legacy `OS '17` Unclocked Search, Generator, and Oracle Classes:**
Unclocked `DetSearchProg`, `RandSearchProg`, `HittingSetGen`, `TwoSidedRandBitOracle`, and
`ZeroErrorRandBitOracle` all collapse trivially at `timeBound = 0` and `randBits = 0`, and
`UniformPSPACECollapseBridge F k c` holds unconditionally for EVERY `F, k, c` (including the
identically-`false` family `fun _ _ => false`). -/
theorem refute_os17_all_search_and_oracle_classes_collapse :
    (∀ Q : StringProp, (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Q w = true) →
      ∃ D : DetSearchProg, D.timeBound = (fun _ => 0) ∧
        ∀ n : Nat, ∃ y : List Bool, D.run n = some y ∧ Q y = true ∧ y.length = n) ∧
    (∀ Q : StringProp, (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Q w = true) →
      ∃ A : RandSearchProg, A.randBits = (fun _ => 0) ∧ A.timeBound = (fun _ => 0) ∧
        ∀ n : Nat, ∃ y : List Bool, IsZeroErrorPseudoDetAt A Q n y) ∧
    (∀ Q : StringProp, (∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Q w = true) →
      ∃ G : HittingSetGen, G.seedBits = (fun _ => 0) ∧ G.evalTime = (fun _ => 0) ∧
        ∀ n : Nat, HitsPropertyAt G Q n) ∧
    (∀ target : Nat → Nat → Bool,
      (∃ B : TwoSidedRandBitOracle target,
        B.randBits = (fun _ => 0) ∧ B.timeBound = (fun _ => 0) ∧ B.threshold = 0) ∧
      (∃ Z : ZeroErrorRandBitOracle target,
        Z.randBits = (fun _ => 0) ∧ Z.timeBound = (fun _ => 0) ∧ Z.threshold = 0)) ∧
    (∀ (F : (m : Nat) → (Fin m → Bool) → Bool) (k c : Nat),
      UniformPSPACECollapseBridge F k c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q hne; let D : DetSearchProg := ⟨fun _ => 0, fun n => lexFirstWitness Q n⟩
    exact ⟨D, rfl, fun n => let ⟨y, h1, h2, h3⟩ := lexFirstWitness_of_exists (hne n); ⟨y, h1, h2, h3⟩⟩
  · intro Q hne; let D : DetSearchProg := ⟨fun _ => 0, fun n => lexFirstWitness Q n⟩
    refine ⟨detToRandSearchProg D, rfl, rfl, fun n => ?_⟩
    obtain ⟨y, h1, h2, h3⟩ := lexFirstWitness_of_exists (hne n)
    exact ⟨y, (det_to_zeroErrorPseudoDet D Q n y h1 h2 h3).2⟩
  · intro Q hne
    let G : HittingSetGen :=
      { seedBits := fun _ => 0, evalTime := fun _ => 0
        gen := fun n _ => (lexFirstWitness Q n).getD (List.replicate n false)
        len_eq := fun n _ => by cases h : lexFirstWitness Q n <;> [simp; (simp; exact (lexFirstWitness_sound h).2)] }
    exact ⟨G, rfl, rfl, fun n => let ⟨y, hy_run, hyQ, _⟩ := lexFirstWitness_of_exists (hne n)
      ⟨⟨0, by simp [G]⟩, by simp [G, hy_run, hyQ]⟩⟩
  · intro target
    exact ⟨⟨⟨fun _ => 0, fun _ => 0, 0, fun n i _ => target n i, fun _ _ _ _ => by simp; norm_num⟩, rfl, rfl, rfl⟩,
      ⟨⟨fun _ => 0, fun _ => 0, 0, fun n i _ => some (target n i), fun _ _ _ _ _ _ h => (Option.some.inj h).symm,
        fun _ _ _ _ => by simp; norm_num⟩, rfl, rfl, rfl⟩⟩
  · intro _ _ _ _ Q _ _
    exact ⟨⟨fun _ => 0, fun _ => 0, 0, fun n i _ => some (lexFirstBit Q n i),
        fun _ _ _ _ _ _ h => (Option.some.inj h).symm, fun _ _ _ _ => by simp; norm_num⟩, ⟨0, 0, fun _ => by simp⟩⟩

/-- **Refutation of Legacy `CLORS '23` `AEPolyPseudodet`, `IOPolyPseudodet`, and `DensePProperty`:**
Unclocked `AEPolyPseudodet Q` and `IOPolyPseudodet Q` collapse to every eventually-nonempty
predicate `Q` with `randLen = 0` and dead runtime parameters `timeC = 0, timeK = 0`, and
`DensePProperty` imposes zero computability constraint on `Q`. -/
theorem refute_clors23_ae_io_polyPseudodet_collapse :
    (∀ Q : Word → Bool, (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ w : Word, w.length = n ∧ Q w = true) →
      AEPolyPseudodet Q ∧ IOPolyPseudodet Q) ∧
    (∀ Q : Word → Bool, (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        2 ^ n ≤ 1 * (n + 2) ^ 0 * ((wordsOfLen n).filter Q).length) →
      ∃ P : DensePProperty, P.Q = Q ∧ P.timeC = 0 ∧ P.timeK = 0) := by
  refine ⟨?_, ?_⟩
  · intro Q ⟨n₀, hne⟩
    let G : PolyPseudodetGenerator :=
      { randLen := fun _ => 0, polyC := 0, polyK := 0, randLen_le := fun _ => by simp, timeC := 0, timeK := 0
        gen := fun n _ => ((wordsOfLen n).find? Q).getD (List.replicate n false)
        gen_len := fun n _ => by
          cases hf : (wordsOfLen n).find? Q with
          | none => exact List.length_replicate
          | some w => exact (mem_wordsOfLen_iff n w).mp (List.mem_of_find?_eq_some hf) }
    have hAE : AEPolyPseudodet Q := by
      refine ⟨G, n₀, fun n hn => ?_⟩; obtain ⟨w, hwlen, hwQ⟩ := hne n hn
      have hfind_ne : (wordsOfLen n).find? Q ≠ none := fun hnone =>
        absurd hwQ (by simp [List.find?_eq_none.mp hnone w ((mem_wordsOfLen_iff n w).mpr hwlen)])
      cases hf : (wordsOfLen n).find? Q with
      | none => exact absurd hf hfind_ne
      | some y =>
          exact ⟨y, (mem_wordsOfLen_iff n y).mp (List.mem_of_find?_eq_some hf), List.find?_some hf, by
          have h0 : wordsOfLen 0 = [[]] := by decide
          simp [G, h0, hf]⟩
    exact ⟨hAE, aePolyPseudodet_implies_io hAE⟩
  · intro Q ⟨n₀, hd⟩
    exact ⟨{ Q := Q, timeC := 0, timeK := 0, minLen := n₀, denC := 1, denK := 0, denC_pos := le_rfl, dense := hd },
      rfl, rfl, rfl⟩

end LegacyRefutations

/-! ## Section 3: Clocked `Type 0` Carriers (`OS '17` & `CLORS '23`) -/

section ClockedCarriers

/-- Physical clocked deterministic search program (`ClockedDetSearchProg`) backed by a
`BinaryMachine.Program` running on `encodeSearchInput n []` for `timeBound n` transitions and
checked via `decodeSearchOutput`. -/
structure ClockedDetSearchProg where
  -- Finite 3-symbol single-tape transition table.
  prog : PNP.BinaryMachine.Program
  -- Explicit transition clock as a function of unary input length `n`.
  timeBound : Nat → Nat

/-- Execute `ClockedDetSearchProg` at length `n`. -/
def ClockedDetSearchProg.run (D : ClockedDetSearchProg) (n : Nat) : Option (List Bool) :=
  (evalTransducer D.prog (encodeSearchInput n []) (D.timeBound n)).bind decodeSearchOutput

/-- Forgetful projection from `ClockedDetSearchProg` to legacy `DetSearchProg`. -/
def ClockedDetSearchProg.toLegacy (D : ClockedDetSearchProg) : DetSearchProg where
  timeBound := D.timeBound
  run := D.run

/-- Infinitely-often deterministic search success for a clocked search program. -/
def ClockedSolvesDetIO (D : ClockedDetSearchProg) (Q : StringProp) : Prop :=
  SolvesDetIO D.toLegacy Q

/-- Physical clocked randomized search program (`ClockedRandSearchProg`) whose random-coin
budget `randBits n` is itself computed in unary polynomial time by `randProg` and whose execution
on `(1^n, finToBits (randBits n) ρ)` is clocked by `timeBound n`. -/
structure ClockedRandSearchProg where
  -- Search algorithm transition table.
  prog : PNP.BinaryMachine.Program
  -- Uniform polynomial-time unary coin-length generator.
  randProg : PNP.BinaryMachine.Program
  -- Polynomial coefficient of the coin-length generator clock.
  randCoeff : Nat
  -- Polynomial degree of the coin-length generator clock.
  randDeg : Nat
  -- Coin count `randBits n` on input length `n`.
  randBits : Nat → Nat
  -- Physical `evalTransducer` specification witnessing `randBits x.length`.
  randSpec : ∀ x : List Bool,
    evalTransducer randProg x (randCoeff * (x.length + 1) ^ randDeg) =
      some (List.replicate (randBits x.length) true)
  -- Execution clock on input length `n`.
  timeBound : Nat → Nat

/-- Execute `ClockedRandSearchProg` at length `n` on uniform seed `ρ`. -/
def ClockedRandSearchProg.run (A : ClockedRandSearchProg) (n : Nat)
    (ρ : Fin (2 ^ A.randBits n)) : Option (List Bool) :=
  (evalTransducer A.prog (encodeSearchInput n (finToBits (A.randBits n) ρ))
    (A.timeBound n)).bind decodeSearchOutput

/-- Forgetful projection from `ClockedRandSearchProg` to legacy `RandSearchProg`. -/
def ClockedRandSearchProg.toLegacy (A : ClockedRandSearchProg) : RandSearchProg where
  randBits := A.randBits
  timeBound := A.timeBound
  run := A.run

/-- Infinitely-often zero-error pseudodeterministic success for `ClockedRandSearchProg`. -/
def ClockedSolvesZeroErrorPseudoDetIO (A : ClockedRandSearchProg) (Q : StringProp) : Prop :=
  SolvesZeroErrorPseudoDetIO A.toLegacy Q

/-- Almost-everywhere zero-error pseudodeterministic success for `ClockedRandSearchProg`. -/
def ClockedSolvesZeroErrorPseudoDetAE (A : ClockedRandSearchProg) (Q : StringProp) : Prop :=
  SolvesZeroErrorPseudoDetAE A.toLegacy Q

/-- Canonical zero-randomness transducer outputting `[]` in one step. -/
def zeroCoinsProg : PNP.BinaryMachine.Program :=
  [[(0, 0), (1, 3), (1, 3)], [(0, 0), (1, 1), (1, 1)]]

/-- `zeroCoinsProg` outputs `[]` in at most `2` steps on any input word. -/
theorem evalTransducer_zeroCoinsProg (x : Word) :
    evalTransducer zeroCoinsProg x (1 * (x.length + 1) ^ 0) = some [] := by
  have hspec : ∃ t ≤ 1, ∃ final,
      PNP.ClockedSearch.Executes (PNP.BinaryMachine.step zeroCoinsProg)
        (PNP.BinaryMachine.initial x) t final ∧ haltWordOutput zeroCoinsProg final = some [] := by
    cases x with
    | nil =>
        refine ⟨0, Nat.zero_le 1, PNP.BinaryMachine.initial [],
          PNP.ClockedSearch.Executes.refl _, by decide⟩
    | cons b bs =>
        refine ⟨1, le_rfl, (1, ([], none, bs.map some)), ?_,
          by simp [haltWordOutput, isHaltConfig, PNP.BinaryMachine.lookup, zeroCoinsProg, tapeWord,
            readTapePrefix]⟩
        apply PNP.ClockedSearch.Executes.next
        · cases b <;> rfl
        · exact PNP.ClockedSearch.Executes.refl _
  simpa using (evalTransducer_spec zeroCoinsProg x 1 []).mpr hspec

/-- Embed any `ClockedDetSearchProg` as a zero-coin `ClockedRandSearchProg` with identical
output and identical `timeBound`. -/
def detToClockedRandSearchProg (D : ClockedDetSearchProg) : ClockedRandSearchProg where
  prog := D.prog
  randProg := zeroCoinsProg
  randCoeff := 1
  randDeg := 0
  randBits := fun _ => 0
  randSpec := fun x => by simpa using evalTransducer_zeroCoinsProg x
  timeBound := D.timeBound

/-- Exact definitional agreement between `(detToClockedRandSearchProg D).toLegacy` and
`detToRandSearchProg D.toLegacy`. -/
theorem detToClockedRandSearchProg_toLegacy (D : ClockedDetSearchProg) :
    (detToClockedRandSearchProg D).toLegacy = detToRandSearchProg D.toLegacy := rfl

/-- Physical clocked hitting-set generator (`ClockedHittingSetGen`) whose seed length `seedBits n`
is computed by `seedProg` in `seedTime n` transitions and whose generator table `genProg` outputs
an `n`-bit string within `evalTime n` transitions. -/
structure ClockedHittingSetGen where
  -- Seed-length computation machine.
  seedProg : PNP.BinaryMachine.Program
  -- Clock for seed-length computation.
  seedTime : Nat → Nat
  -- Generator transition table.
  genProg : PNP.BinaryMachine.Program
  -- Per-seed generator evaluation clock.
  evalTime : Nat → Nat
  -- Seed length function `ℓ(n)`.
  seedBits : Nat → Nat
  -- Uniform clocked witness for `List.replicate (seedBits n) true`.
  seedSpec : ∀ n : Nat,
    (evalTransducer seedProg (encodeSearchInput n []) (seedTime n)).bind decodeSearchOutput =
      some (List.replicate (seedBits n) true)
  -- Uniform length-`n` output witness on every seed `z : Fin (2 ^ seedBits n)`.
  len_eq : ∀ (n : Nat) (z : Fin (2 ^ seedBits n)),
    ∃ y : List Bool,
      (evalTransducer genProg (encodeSearchInput n (finToBits (seedBits n) z))
        (evalTime n)).bind decodeSearchOutput = some y ∧ y.length = n

/-- Execute `ClockedHittingSetGen` on seed `z : Fin (2 ^ G.seedBits n)`. -/
def ClockedHittingSetGen.gen (G : ClockedHittingSetGen) (n : Nat)
    (z : Fin (2 ^ G.seedBits n)) : List Bool :=
  ((evalTransducer G.genProg (encodeSearchInput n (finToBits (G.seedBits n) z))
    (G.evalTime n)).bind decodeSearchOutput).getD (List.replicate n false)

/-- Forgetful projection from `ClockedHittingSetGen` to legacy `HittingSetGen`. -/
def ClockedHittingSetGen.toLegacy (G : ClockedHittingSetGen) : HittingSetGen where
  seedBits := G.seedBits
  evalTime := G.evalTime
  gen := G.gen
  len_eq n z := by
    obtain ⟨y, hy, hylen⟩ := G.len_eq n z
    simp [ClockedHittingSetGen.gen, hy, hylen]

/-- Physical clocked zero-error randomized bit-oracle (`ClockedZeroErrorRandBitOracle target`)
backed by a `BinaryMachine.Program` running in `timeC * (n + 1) ^ timeK` transitions with
polynomial-time clocked `randBits`. -/
structure ClockedZeroErrorRandBitOracle (target : Nat → Nat → Bool) where
  -- Bit-query machine.
  prog : PNP.BinaryMachine.Program
  -- Uniform polynomial-time unary coin-length generator.
  randProg : PNP.BinaryMachine.Program
  -- Polynomial coefficient of the coin-length generator clock.
  randCoeff : Nat
  -- Polynomial degree of the coin-length generator clock.
  randDeg : Nat
  -- Coin count `randBits n`.
  randBits : Nat → Nat
  -- Physical `evalTransducer` specification witnessing `randBits x.length`.
  randSpec : ∀ x : List Bool,
    evalTransducer randProg x (randCoeff * (x.length + 1) ^ randDeg) =
      some (List.replicate (randBits x.length) true)
  -- Polynomial time coefficient of `prog`.
  timeC : Nat
  -- Polynomial time degree of `prog`.
  timeK : Nat
  -- Threshold `n₀` from which soundness and completeness hold.
  threshold : Nat
  -- Strict zero-error soundness for `n ≥ threshold` and `i < n`.
  sound : ∀ (n : Nat), threshold ≤ n → ∀ (i : Nat), i < n →
    ∀ (ρ : Fin (2 ^ randBits n)) (b : Bool),
      (evalTransducer prog (encodeBitQueryInput n i (finToBits (randBits n) ρ))
        (timeC * (n + 1) ^ timeK)).bind decodeBitAnswer = some b → b = target n i
  -- Completeness (`≥ 2 / 3` probability of outputting `some (target n i)`).
  complete : ∀ (n : Nat), threshold ≤ n → ∀ (i : Nat), i < n →
    (2 : ℚ) / 3 ≤
      ((Finset.univ.filter (fun ρ : Fin (2 ^ randBits n) =>
        (evalTransducer prog (encodeBitQueryInput n i (finToBits (randBits n) ρ))
          (timeC * (n + 1) ^ timeK)).bind decodeBitAnswer = some (target n i))).card : ℚ) /
        (2 ^ randBits n : ℚ)

/-- Execute a `ClockedZeroErrorRandBitOracle` at `(n, i, ρ)`. -/
def ClockedZeroErrorRandBitOracle.query {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) (n i : Nat) (ρ : Fin (2 ^ B.randBits n)) :
    Option Bool :=
  (evalTransducer B.prog (encodeBitQueryInput n i (finToBits (B.randBits n) ρ))
    (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer

/-- Polynomial time bound function of `ClockedZeroErrorRandBitOracle`. -/
def ClockedZeroErrorRandBitOracle.timeBound {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) (n : Nat) : Nat :=
  B.timeC * (n + 1) ^ B.timeK

/-- Every `ClockedZeroErrorRandBitOracle` has `IsPolyBound timeBound`. -/
theorem ClockedZeroErrorRandBitOracle.timeBound_poly {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) : IsPolyBound B.timeBound :=
  ⟨B.timeC, B.timeK, fun _ => Nat.le_add_right _ _⟩

/-- Forgetful projection from `ClockedZeroErrorRandBitOracle` to legacy
`ZeroErrorRandBitOracle`. -/
def ClockedZeroErrorRandBitOracle.toLegacy {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) : ZeroErrorRandBitOracle target where
  randBits := B.randBits
  timeBound := B.timeBound
  threshold := B.threshold
  query := B.query
  sound := B.sound
  complete := B.complete

/-- Physical clocked `DensePProperty` (`ClockedDensePProperty`): replaces dead runtime fields
with `BMDecidableInP Q` (physical polynomial-time `BinaryMachine` decider witness). -/
structure ClockedDensePProperty where
  -- Dense property predicate `Q : Word → Bool`.
  Q : Word → Bool
  -- Uniform polynomial-time `BinaryMachine` decider witness.
  dec_bm : BMDecidableInP Q
  -- Minimum input length above which the inverse-polynomial density holds.
  minLen : Nat
  -- Inverse-density coefficient (`≥ 1`).
  denC : Nat
  -- Inverse-density exponent.
  denK : Nat
  -- Positivity of `denC`.
  denC_pos : 1 ≤ denC
  -- Explicit density lower bound on `{0, 1}^n` for all `n ≥ minLen`.
  dense : ∀ n : Nat, minLen ≤ n →
    2 ^ n ≤ denC * (n + 2) ^ denK * ((wordsOfLen n).filter Q).length

/-- Physical clocked polynomial-time randomized generator (`ClockedPolyPseudodetGenerator`),
backed by `BMPolyTimeFn` witnesses for both the coin-length unary map and the generator `(1^n, r)
↦ y`. -/
structure ClockedPolyPseudodetGenerator where
  -- Random-coin length `r(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length exponent.
  polyK : Nat
  -- Explicit polynomial coin-length bound.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 2) ^ polyK
  -- Physical `BinaryMachine` transducer computing `1^(randLen |x|)` in polynomial time.
  randLen_bm : BMPolyTimeFn (fun x : Word => List.replicate (randLen x.length) true)
  -- Generator evaluation `(n, coins) ↦ n-bit word`.
  gen : Nat → Word → Word
  -- Physical `BinaryMachine` transducer computing `(1^n, r) ↦ gen n r` in polynomial time.
  gen_bm : BMPolyTimeFn (fun z : Word => gen (fstWord z).length (sndWord z))
  -- Exact output length invariant.
  gen_len : ∀ n : Nat, ∀ r : Word, (gen n r).length = n

/-- Pseudodeterministic success predicate at length `n` for `ClockedPolyPseudodetGenerator`. -/
def ClockedPolyPseudodetGenerator.SucceedsAt (G : ClockedPolyPseudodetGenerator) (Q : Word → Bool)
    (n : Nat) : Prop :=
  ∃ y : Word, y.length = n ∧ Q y = true ∧
    2 * 2 ^ G.randLen n ≤
      3 * ((wordsOfLen (G.randLen n)).filter (fun r => decide (G.gen n r = y))).length

/-- Infinitely-often (`i.o.`) clocked polynomial-time pseudodeterministic construction. -/
def ClockedIOPolyPseudodet (Q : Word → Bool) : Prop :=
  ∃ G : ClockedPolyPseudodetGenerator, ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ G.SucceedsAt Q n

/-- Almost-everywhere (`a.e.`) clocked polynomial-time pseudodeterministic construction. -/
def ClockedAEPolyPseudodet (Q : Word → Bool) : Prop :=
  ∃ (G : ClockedPolyPseudodetGenerator) (n₀ : Nat), ∀ n : Nat, n₀ ≤ n → G.SucceedsAt Q n

/-- Every `ClockedAEPolyPseudodet Q` construction immediately yields `ClockedIOPolyPseudodet Q`. -/
theorem clockedAEPolyPseudodet_implies_io {Q : Word → Bool} (hAE : ClockedAEPolyPseudodet Q) :
    ClockedIOPolyPseudodet Q := by
  rcases hAE with ⟨G, n₀, hG⟩
  exact ⟨G, fun m₀ => ⟨max n₀ m₀, le_max_right _ _, hG _ (le_max_left _ _)⟩⟩

/-- Forgetful projection from `ClockedPolyPseudodetGenerator` to legacy `PolyPseudodetGenerator`. -/
noncomputable def ClockedPolyPseudodetGenerator.toLegacy (G : ClockedPolyPseudodetGenerator) :
    PolyPseudodetGenerator where
  randLen := G.randLen
  polyC := G.polyC
  polyK := G.polyK
  randLen_le := G.randLen_le
  timeC := (Classical.choice G.gen_bm).coeff
  timeK := (Classical.choice G.gen_bm).deg
  gen := G.gen
  gen_len := G.gen_len

/-- Uniform clocked exponential-time computable function family (`ClockedExpFamily F cF`):
backed by a single `BinaryMachine.Program` evaluating `F m v` within `2 ^ (cF * (m + 1))`
transitions on `false :: false :: vecToList v`. -/
structure ClockedExpFamily (F : (m : Nat) → (Fin m → Bool) → Bool) (cF : Nat) where
  -- Finite 3-symbol single-tape transition table computing `F`.
  prog : PNP.BinaryMachine.Program
  -- Exponential-time exact evaluation invariant on `false :: false :: vecToList v`.
  spec : ∀ (m : Nat) (v : Fin m → Bool),
    evalTransducer prog (false :: false :: vecToList v) (2 ^ (cF * (m + 1))) = some [F m v]

/-- Polynomial-adjusted circuit-size threshold `(n + 1) ^ (3 * c + 4) + 3 * n * 2 ^ (4 * k)` matching
`tableauToB2` compilation of `BMDecidableInP` (`w.deg ≤ c`) properties for every `c : Nat`. -/
def clockedOS17HardnessSize (k c n : Nat) : Nat :=
  (n + 1) ^ (3 * c + 4) + 3 * n * 2 ^ (4 * k)

/-- Clocked OS17 average-case hardness of `F` at the Bertrand prime scale `os17PrimeScale k n`
against `clockedOS17HardnessSize k c n`-size `B2Circuit`s. -/
def ClockedIsOS17AvgCaseHardAt (F : (m : Nat) → (Fin m → Bool) → Bool) (k c n : Nat) : Prop :=
  PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 (os17PrimeScale k n)
    (clockedOS17HardnessSize k c n) (os17HardnessInvEps c n) (F (os17PrimeScale k n))

/-- Re-anchored `ClockedUniformPSPACECollapseBridge F k c`: replaces unclocked `IsDTimeCheckable`
and `ZeroErrorRandBitOracle` with `BMDeciderWitness` of degree `≤ c` and
`ClockedZeroErrorRandBitOracle (lexFirstBit Q)`. -/
def ClockedUniformPSPACECollapseBridge (F : (m : Nat) → (Fin m → Bool) → Bool)
    (k c : Nat) : Prop :=
  (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ ClockedIsOS17AvgCaseHardAt F k c n) →
    ∀ Q : StringProp, (∃ w : BMDeciderWitness Q, w.deg ≤ c) → IsInvPolyDense Q c →
      Nonempty (ClockedZeroErrorRandBitOracle (lexFirstBit Q))

/-- Clocked `CLORS '23` win-win window ladder using `ClockedDensePProperty` and
`ClockedPolyPseudodetGenerator`. -/
structure ClockedCLORSWinWinLadder (P : ClockedDensePProperty) where
  -- Number of bootstrap levels `L.depth + 1`.
  depth : Nat
  -- Minimum base window index (`≥ P.minLen`).
  minWin : Nat
  -- Minimum window threshold invariant.
  minWin_ge : P.minLen ≤ minWin
  -- Window upper bound coefficient.
  winC : Nat
  -- Window upper bound exponent.
  winK : Nat
  -- Window length map `(j, n) ↦ length`.
  winLen : Fin (depth + 1) → Nat → Nat
  -- Lower bound `n ≤ winLen j n` for `n ≥ minWin`.
  winLen_ge : ∀ (j : Fin (depth + 1)) (n : Nat), minWin ≤ n → n ≤ winLen j n
  -- Polynomial upper bound `winLen j n ≤ winC * (n + 2) ^ winK`.
  winLen_le : ∀ (j : Fin (depth + 1)) (n : Nat), winLen j n ≤ winC * (n + 2) ^ winK
  -- Clocked polynomial-time pseudodeterministic generator at each level `j`.
  levelGen : Fin (depth + 1) → ClockedPolyPseudodetGenerator
  -- Target incompressible word length `hardLen n ≥ 12`.
  hardLen : Nat → Nat
  -- Minimum length `12 ≤ hardLen n`.
  hardLen_ge : ∀ n : Nat, minWin ≤ n → 12 ≤ hardLen n
  -- Chosen `Kt`-incompressible target word family of length `hardLen n`.
  hardTarget : Nat → Word
  -- Length invariant on `hardTarget n`.
  hardTarget_len : ∀ n : Nat, (hardTarget n).length = hardLen n
  -- Unconditional `Kt`-incompressibility of `hardTarget n`.
  hardTarget_incomp : ∀ n : Nat, minWin ≤ n →
    ¬ PNP.RangeAvoidanceAndNktAsymmetry.HasSmallKt (hardTarget n) (hardLen n - 12)
  -- CLORS win-win compression implication across all levels.
  compress_of_all_fail : ∀ n : Nat, minWin ≤ n →
    (∀ j : Fin (depth + 1), ¬ (levelGen j).SucceedsAt P.Q (winLen j n)) →
    PNP.RangeAvoidanceAndNktAsymmetry.HasSmallKt (hardTarget n) (hardLen n - 12)

end ClockedCarriers

/-! ## Section 4: `T = 0` Blindness, Cantor Diagonalization, and Concrete Inhabitedness -/

section AntiCollapseAndInhabitedness

/-- **`T = 0` Blindness for All Clocked `OS '17` Search, Generator, and Oracle Classes:**
At `timeBound = 0` / `evalTime = 0`, every `ClockedDetSearchProg`, `ClockedRandSearchProg`,
`ClockedHittingSetGen`, and `ClockedZeroErrorRandBitOracle` fails unconditionally on every nonempty
property (`allOnes` suffices at every length `n ≥ 1`). -/
theorem clocked_os17_t0_blindness :
    (∀ D : ClockedDetSearchProg, D.timeBound = (fun _ => 0) →
      ∀ n : Nat, D.run n = none) ∧
    (∀ A : ClockedRandSearchProg, A.timeBound = (fun _ => 0) →
      ∀ (n : Nat) (ρ : Fin (2 ^ A.randBits n)), A.run n ρ = none) ∧
    (∀ G : ClockedHittingSetGen, G.evalTime = (fun _ => 0) → False) ∧
    (∀ G : ClockedHittingSetGen, G.seedTime = (fun _ => 0) → False) ∧
    (∀ (target : Nat → Nat → Bool) (B : ClockedZeroErrorRandBitOracle target),
      B.timeC = 0 → B.threshold = 0 → ∀ n : Nat, 1 ≤ n → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D h0 n; unfold ClockedDetSearchProg.run encodeSearchInput; rw [h0]
    exact evalTransducer_zero_bind_decodeSearchOutput D.prog _
  · intro A h0 n ρ; unfold ClockedRandSearchProg.run encodeSearchInput; rw [h0]
    exact evalTransducer_zero_bind_decodeSearchOutput A.prog _
  · intro G h0; obtain ⟨y, hy, _⟩ := G.len_eq 0 ⟨0, Nat.two_pow_pos _⟩; unfold encodeSearchInput at hy
    rw [h0, evalTransducer_zero_bind_decodeSearchOutput] at hy; cases hy
  · intro G h0; have hspec := G.seedSpec 0; unfold encodeSearchInput at hspec
    rw [h0, evalTransducer_zero_bind_decodeSearchOutput] at hspec; cases hspec
  · intro target B hc ht n hn; have hcomp := B.complete n (by omega) 0 hn
    have hall_zero : (Finset.univ.filter (fun ρ : Fin (2 ^ B.randBits n) =>
        (evalTransducer B.prog (encodeBitQueryInput n 0 (finToBits (B.randBits n) ρ))
          (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some (target n 0))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ρ _ h
      unfold encodeBitQueryInput at h
      rw [hc, Nat.zero_mul, evalTransducer_zero_bind_decodeBitAnswer] at h; cases h
    rw [hall_zero] at hcomp; norm_num at hcomp

private noncomputable def canonDetProgOut (e n : Nat) : Option Word := by
  classical
  exact match Encodable.decode (α := PNP.BinaryMachine.Program) e with
    | none => none
    | some p =>
        if h : ∃ y : Word, y.length = n ∧
            ∃ t : Nat, (evalTransducer p (encodeSearchInput n []) t).bind decodeSearchOutput =
              some y
        then some (Classical.choose h)
        else none

private noncomputable def canonRandProgOut (e n : Nat) : Option Word := by
  classical
  exact match Encodable.decode
      (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e with
    | none => none
    | some (p, rp) =>
        if h : ∃ r : Nat,
            (∃ rt : Nat, evalTransducer rp (List.replicate n true) rt =
              some (List.replicate r true)) ∧
            ∃ y : Word, y.length = n ∧
            ∃ t : Nat,
              2 * 2 ^ r ≤ 3 * ((List.finRange (2 ^ r)).filter (fun ρ =>
                decide ((evalTransducer p
                  (encodeSearchInput n (finToBits r ρ)) t).bind decodeSearchOutput =
                  some y))).length
        then some (Classical.choose (Classical.choose_spec h).2)
        else none

private noncomputable def canonPolyGenOut (e n : Nat) : Option Word := by
  classical
  exact match Encodable.decode
      (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e with
    | none => none
    | some (pg, pr) =>
        if h : ∃ r : Nat,
            (∃ rt : Nat, evalTransducer pr (List.replicate n true) rt =
              some (List.replicate r true)) ∧
            ∃ y : Word, y.length = n ∧
            2 * 2 ^ r ≤ 3 * ((wordsOfLen r).filter (fun w =>
              decide (∃ t : Nat, evalTransducer pg
                (pairWord (List.replicate n true) w) t = some y))).length
        then some (Classical.choose (Classical.choose_spec h).2)
        else none

private noncomputable def canonSubexpHSGHits (e n : Nat) : List Word := by
  classical
  exact match Encodable.decode
      (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e with
    | none => []
    | some (ps, pg) =>
        if h : ∃ (s : Nat), s ≤ n / 2 ∧
            (∃ st : Nat, (evalTransducer ps (encodeSearchInput n []) st).bind
              decodeSearchOutput = some (List.replicate s true))
        then
          let s := Classical.choose h
          (List.finRange (2 ^ s)).filterMap fun z =>
            if hz : ∃ y : Word, y.length = n ∧ ∃ t : Nat,
                (evalTransducer pg (encodeSearchInput n (finToBits s z)) t).bind
                  decodeSearchOutput = some y
            then some (Classical.choose hz)
            else none
        else []

private theorem canonSubexpHSGHits_length_le (e n : Nat) :
    (canonSubexpHSGHits e n).length ≤ 2 ^ (n / 2) := by
  classical
  unfold canonSubexpHSGHits
  cases Encodable.decode (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e with
  | none => simp
  | some p =>
      dsimp only
      split_ifs with h
      · set s := Classical.choose h
        have hs : s ≤ n / 2 := (Classical.choose_spec h).1
        calc ((List.finRange (2 ^ s)).filterMap _).length
            ≤ (List.finRange (2 ^ s)).length := List.length_filterMap_le _ _
          _ = 2 ^ s := List.length_finRange
          _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) hs
      · simp

private theorem lt_two_pow_diag_bound : ∀ n : Nat, 12 ≤ n → 3 * (n + 1) + (n + 1) * 2 ^ (n / 2) < 2 ^ n
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h => absurd h (by omega)
  | 12, _ => by decide | 13, _ => by decide
  | n + 14, _ => by
      have ih := lt_two_pow_diag_bound (n + 12) (by omega)
      have hpow_half : 2 ^ ((n + 14) / 2) = 2 * 2 ^ ((n + 12) / 2) := by
        rw [show (n + 14) / 2 = (n + 12) / 2 + 1 by omega, pow_succ']
      have hpow_full : 2 ^ (n + 14) = 4 * 2 ^ (n + 12) := by
        rw [show n + 14 = (n + 12) + 2 by omega, pow_add]; ring
      have hmul : (n + 15) * (2 * 2 ^ ((n + 12) / 2)) ≤ 4 * ((n + 13) * 2 ^ ((n + 12) / 2)) := by
        nlinarith [Nat.one_le_two_pow (n := (n + 12) / 2)]
      calc 3 * (n + 14 + 1) + (n + 14 + 1) * 2 ^ ((n + 14) / 2)
          = 3 * (n + 14 + 1) + (n + 15) * (2 * 2 ^ ((n + 12) / 2)) := by rw [hpow_half]
        _ ≤ 4 * (3 * (n + 12 + 1)) + 4 * ((n + 13) * 2 ^ ((n + 12) / 2)) := by omega
        _ = 4 * (3 * (n + 12 + 1) + (n + 13) * 2 ^ ((n + 12) / 2)) := by ring
        _ < 4 * 2 ^ (n + 12) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 14) := hpow_full.symm

private noncomputable def avoidedStringAt (n : Nat) : Word := by
  classical
  let forbidden := (List.range (n + 1)).filterMap (canonDetProgOut · n) ++
    (List.range (n + 1)).filterMap (canonRandProgOut · n) ++
    (List.range (n + 1)).filterMap (canonPolyGenOut · n) ++ (List.range (n + 1)).flatMap (canonSubexpHSGHits · n)
  exact (((List.finRange (2 ^ n)).map (finToBits n)).find? (fun w => !decide (w ∈ forbidden))).getD
    (List.replicate n false)

private theorem avoidedStringAt_spec {n : Nat} (hn : 12 ≤ n) :
    (avoidedStringAt n).length = n ∧ (∀ e ≤ n, canonDetProgOut e n ≠ some (avoidedStringAt n)) ∧
    (∀ e ≤ n, canonRandProgOut e n ≠ some (avoidedStringAt n)) ∧
    (∀ e ≤ n, canonPolyGenOut e n ≠ some (avoidedStringAt n)) ∧
    (∀ e ≤ n, avoidedStringAt n ∉ canonSubexpHSGHits e n) := by
  classical
  let l1 := (List.range (n + 1)).filterMap (canonDetProgOut · n)
  let l2 := (List.range (n + 1)).filterMap (canonRandProgOut · n)
  let l3 := (List.range (n + 1)).filterMap (canonPolyGenOut · n)
  let l4 := (List.range (n + 1)).flatMap (canonSubexpHSGHits · n)
  let forbidden := l1 ++ l2 ++ l3 ++ l4; let cands := (List.finRange (2 ^ n)).map (finToBits n)
  have hl1 : l1.length ≤ n + 1 := Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hl2 : l2.length ≤ n + 1 := Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hl3 : l3.length ≤ n + 1 := Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hl4 : l4.length ≤ (n + 1) * 2 ^ (n / 2) := by
    dsimp only [l4]; rw [List.length_flatMap]
    simpa [List.map_const', List.length_range, smul_eq_mul] using
      (List.sum_le_sum fun e _ => canonSubexpHSGHits_length_le e n :
        ((List.range (n + 1)).map (fun e => (canonSubexpHSGHits e n).length)).sum ≤
          ((List.range (n + 1)).map (fun _ => 2 ^ (n / 2))).sum)
  have hcands_nd : cands.Nodup := List.Nodup.map (finToBits_injective n) (List.nodup_finRange (2 ^ n))
  have hlt : forbidden.length < cands.length := by
    have hpow := lt_two_pow_diag_bound n hn
    have : forbidden.length ≤ 3 * (n + 1) + (n + 1) * 2 ^ (n / 2) := by simp only [forbidden, List.length_append]; omega
    simp only [cands, List.length_map, List.length_finRange]; omega
  have hex : ∃ w ∈ cands, (!decide (w ∈ forbidden)) = true := by
    by_contra hnone
    have hall : ∀ w ∈ cands, w ∈ forbidden := fun w hw => by by_contra hnot; exact hnone ⟨w, hw, by simp [hnot]⟩
    have hle : cands.length ≤ forbidden.toFinset.card := by
      rw [← List.toFinset_card_of_nodup hcands_nd]
      exact Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hall x (List.mem_toFinset.mp hx))
    have := List.toFinset_card_le forbidden; omega
  obtain ⟨w0, hw0_mem, hw0_ok⟩ := hex
  have hfind_ne : cands.find? (fun w => !decide (w ∈ forbidden)) ≠ none :=
    fun hno => absurd hw0_ok (by simp [List.find?_eq_none.mp hno w0 hw0_mem])
  cases hf : cands.find? (fun w => !decide (w ∈ forbidden)) with
  | none => exact absurd hf hfind_ne
  | some w =>
      have hw_not_forb : w ∉ forbidden := by simpa using List.find?_some hf
      have hw_len : w.length = n := by
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf); exact finToBits_length n idx
      rw [show avoidedStringAt n = w from by change (cands.find? _).getD _ = w; rw [hf]; rfl]
      refine ⟨hw_len, fun e he h => hw_not_forb ?_, fun e he h => hw_not_forb ?_,
        fun e he h => hw_not_forb ?_, fun e he h => hw_not_forb ?_⟩
      · simp only [forbidden, List.mem_append]; left; left; left
        exact List.mem_filterMap.mpr ⟨e, List.mem_range.mpr (by omega), h⟩
      · simp only [forbidden, List.mem_append]; left; left; right
        exact List.mem_filterMap.mpr ⟨e, List.mem_range.mpr (by omega), h⟩
      · simp only [forbidden, List.mem_append]; left; right
        exact List.mem_filterMap.mpr ⟨e, List.mem_range.mpr (by omega), h⟩
      · simp only [forbidden, List.mem_append]; right
        exact List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), h⟩

/-- Explicit eventually-nonempty Cantor diagonal string property defeating EVERY `ClockedDetSearchProg`,
`ClockedRandSearchProg`, nontrivial `ClockedHittingSetGen` (`seedBits n ≤ n / 2` i.o.),
`ClockedIOPolyPseudodet`, and `ClockedAEPolyPseudodet`. -/
noncomputable def diagNotClockedSearchProp : StringProp :=
  fun w => if 12 ≤ w.length then decide (w = avoidedStringAt w.length) else false

/-- `diagNotClockedSearchProp` is nonempty at every length `n ≥ 12`. -/
theorem diagNotClockedSearchProp_nonempty (n : Nat) (hn : 12 ≤ n) :
    ∃ w : Word, w.length = n ∧ diagNotClockedSearchProp w = true := by
  have ⟨hlen, _⟩ := avoidedStringAt_spec hn
  exact ⟨avoidedStringAt n, hlen, by simp [diagNotClockedSearchProp, hn, hlen]⟩

private theorem list_filter_disjoint_add_le {α : Type} (xs : List α) (P₁ P₂ : α → Bool)
    (hdisj : ∀ a ∈ xs, P₁ a = true → P₂ a = true → False) :
    (xs.filter P₁).length + (xs.filter P₂).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have ih' := ih fun a ha => hdisj a (List.mem_cons_of_mem x ha)
      simp only [List.filter_cons, List.length_cons]
      by_cases h1 : P₁ x = true
      · have h2f : P₂ x = false :=
          Bool.eq_false_iff.mpr fun h2 => hdisj x List.mem_cons_self h1 h2
        simp only [h1, h2f, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have h1f : P₁ x = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        cases P₂ x <;> simp <;> omega

private theorem filter_disjoint_maj_false {α : Type} (xs : List α) (P₁ P₂ : α → Bool)
    (hdisj : ∀ a ∈ xs, P₁ a = true → P₂ a = true → False)
    (h1 : 2 * xs.length ≤ 3 * (xs.filter P₁).length)
    (h2 : 2 * xs.length ≤ 3 * (xs.filter P₂).length) (hpos : 1 ≤ xs.length) : False := by
  have hsum := list_filter_disjoint_add_le xs P₁ P₂ hdisj
  omega

private theorem finToBits_cast {a b : Nat} (h : a = b) (z : Fin (2 ^ a)) :
    finToBits a z = finToBits b ⟨z.val, h ▸ z.isLt⟩ := by
  subst h
  rfl

private theorem evalTransducer_bind_unique {p : PNP.BinaryMachine.Program} {x : Word}
    {t₁ t₂ : Nat} {f : Word → Option Word} {w₁ w₂ : Word}
    (h1 : (evalTransducer p x t₁).bind f = some w₁)
    (h2 : (evalTransducer p x t₂).bind f = some w₂) : w₁ = w₂ := by
  cases ha1 : evalTransducer p x t₁ with
  | none => simp [ha1] at h1
  | some o1 =>
      cases ha2 : evalTransducer p x t₂ with
      | none => simp [ha2] at h2
      | some o2 =>
          rw [ha1] at h1; rw [ha2] at h2
          rw [evalTransducer_unique ha1 ha2, h2] at h1
          exact Option.some.inj h1.symm

private theorem not_clocked_io_polyPseudodet_diag : ¬ ClockedIOPolyPseudodet diagNotClockedSearchProp := by
  classical
  intro ⟨G, hG⟩; rcases G.randLen_bm with ⟨wr⟩; rcases G.gen_bm with ⟨wg⟩
  let e := Encodable.encode (wg.prog, wr.prog)
  obtain ⟨n, hn, y, hylen, hyQ, hmaj⟩ := hG (max e 12)
  have hn12 : 12 ≤ n := le_trans (le_max_right _ _) hn; have hne : e ≤ n := le_trans (le_max_left _ _) hn
  have hy_av : y = avoidedStringAt n := by
    simpa only [diagNotClockedSearchProp, hylen, hn12, ↓reduceIte, decide_eq_true_eq] using hyQ
  have hex : ∃ r : Nat, (∃ rt : Nat, evalTransducer wr.prog (List.replicate n true) rt =
        some (List.replicate r true)) ∧
      ∃ w : Word, w.length = n ∧ 2 * 2 ^ r ≤ 3 * ((wordsOfLen r).filter (fun coin =>
        decide (∃ t : Nat, evalTransducer wg.prog (pairWord (List.replicate n true) coin) t = some w))).length := by
    refine ⟨G.randLen n, ⟨_, by simpa using wr.spec (List.replicate n true)⟩, y, hylen,
      le_trans hmaj (Nat.mul_le_mul_left 3 (filter_length_le_of_imp_local _ _ _ fun coin _ hcoin => ?_))⟩
    simp only [decide_eq_true_eq] at hcoin ⊢
    have hwg := wg.spec (pairWord (List.replicate n true) coin)
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, hcoin] at hwg; exact ⟨_, hwg⟩
  have hr_eq : Classical.choose hex = G.randLen n := by
    obtain ⟨rt', hrt'⟩ := (Classical.choose_spec hex).1
    have hwr := wr.spec (List.replicate n true); simp only [List.length_replicate] at hwr
    simpa using congrArg List.length (evalTransducer_unique hrt' hwr)
  have hex_w := (Classical.choose_spec hex).2; set w' := Classical.choose hex_w
  have hw'_spec := Classical.choose_spec hex_w
  have hpoly_out : canonPolyGenOut e n = some w' := by
    unfold canonPolyGenOut
    rw [show Encodable.decode (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e =
      some (wg.prog, wr.prog) from Encodable.encodek _]; dsimp only; split_ifs; rfl
  have hw_eq_y : w' = y := by
    have hmaj' : 2 * 2 ^ G.randLen n ≤ 3 * ((wordsOfLen (G.randLen n)).filter (fun coin =>
        decide (∃ t : Nat, evalTransducer wg.prog (pairWord (List.replicate n true) coin) t = some w'))).length := by
      rw [← hr_eq]; exact hw'_spec.2
    by_contra hne_wy
    let P1 : Word → Bool := fun coin =>
      decide (∃ t : Nat, evalTransducer wg.prog (pairWord (List.replicate n true) coin) t = some w')
    let P2 : Word → Bool := fun coin => decide (G.gen n coin = y)
    refine filter_disjoint_maj_false (wordsOfLen (G.randLen n)) P1 P2 ?_
      (by rwa [wordsOfLen_length]) (by rwa [wordsOfLen_length]) (by rw [wordsOfLen_length]; exact Nat.one_le_two_pow)
    intro coin _ h1 h2; simp only [P1, P2, decide_eq_true_eq] at h1 h2; obtain ⟨t1, ht1⟩ := h1
    have hwg := wg.spec (pairWord (List.replicate n true) coin)
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, h2] at hwg
    exact hne_wy (evalTransducer_unique ht1 hwg)
  rw [hw_eq_y, hy_av] at hpoly_out; exact (avoidedStringAt_spec hn12).2.2.2.1 e hne hpoly_out

/-- **Cantor Diagonalization Across `ClockedDetSearchProg`, `ClockedRandSearchProg`,
Nontrivial `ClockedHittingSetGen`, and `ClockedIOPolyPseudodet`:**
There exists an eventually-nonempty property `Q` (`diagNotClockedSearchProp`, nonempty for every
`n ≥ 12`) that NO `ClockedDetSearchProg`, NO `ClockedRandSearchProg`, NO `ClockedHittingSetGen`
with nontrivial stretch (`seedBits n ≤ n / 2` eventually), and NO `ClockedPolyPseudodetGenerator`
can solve even infinitely often (`¬ ClockedIOPolyPseudodet Q`, hence `¬ ClockedAEPolyPseudodet Q`). -/
theorem clocked_cantor_diag_anti_collapse :
    ∃ Q : StringProp, (∀ n : Nat, 12 ≤ n → ∃ w : Word, w.length = n ∧ Q w = true) ∧
      (∀ D : ClockedDetSearchProg, ¬ ClockedSolvesDetIO D Q) ∧
      (∀ A : ClockedRandSearchProg, ¬ ClockedSolvesZeroErrorPseudoDetIO A Q) ∧
      (∀ G : ClockedHittingSetGen, (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → G.seedBits n ≤ n / 2) →
        ¬ ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ HitsPropertyAt G.toLegacy Q n) ∧
      ¬ ClockedIOPolyPseudodet Q ∧ ¬ ClockedAEPolyPseudodet Q := by
  classical
  refine ⟨diagNotClockedSearchProp, diagNotClockedSearchProp_nonempty, ?_, ?_, ?_,
    not_clocked_io_polyPseudodet_diag, fun hAE =>
      not_clocked_io_polyPseudodet_diag (clockedAEPolyPseudodet_implies_io hAE)⟩
  · intro D hD; let e := Encodable.encode D.prog; obtain ⟨n, hn, y, hy_run, hyQ, hylen⟩ := hD (max e 12)
    have hn12 : 12 ≤ n := le_trans (le_max_right _ _) hn; have hne : e ≤ n := le_trans (le_max_left _ _) hn
    have hy_av : y = avoidedStringAt n := by
      simpa only [diagNotClockedSearchProp, hylen, hn12, ↓reduceIte, decide_eq_true_eq] using hyQ
    have hex : ∃ w : Word, w.length = n ∧ ∃ t : Nat,
        (evalTransducer D.prog (encodeSearchInput n []) t).bind decodeSearchOutput = some w :=
      ⟨y, hylen, D.timeBound n, hy_run⟩
    set w0 := Classical.choose hex
    have hdet : canonDetProgOut e n = some w0 := by
      unfold canonDetProgOut
      rw [show Encodable.decode (α := PNP.BinaryMachine.Program) e = some D.prog from Encodable.encodek _]
      dsimp only; split_ifs; rfl
    obtain ⟨_, _, hw'⟩ := Classical.choose_spec hex
    have hw_eq_y : w0 = y := by
      unfold ClockedDetSearchProg.toLegacy ClockedDetSearchProg.run at hy_run
      exact evalTransducer_bind_unique hw' hy_run
    rw [hw_eq_y, hy_av] at hdet; exact (avoidedStringAt_spec hn12).2.1 e hne hdet
  · intro A hA; let e := Encodable.encode (A.prog, A.randProg)
    obtain ⟨n, hn, y, ⟨⟨hyQ, hylen, hprob⟩, _⟩⟩ := hA (max e 12)
    have hn12 : 12 ≤ n := le_trans (le_max_right _ _) hn; have hne : e ≤ n := le_trans (le_max_left _ _) hn
    have hy_av : y = avoidedStringAt n := by
      simpa only [diagNotClockedSearchProp, hylen, hn12, ↓reduceIte, decide_eq_true_eq] using hyQ
    have hcnt_maj : 2 * 2 ^ A.randBits n ≤ 3 * ((List.finRange (2 ^ A.randBits n)).filter (fun ρ =>
        decide ((evalTransducer A.prog (encodeSearchInput n (finToBits (A.randBits n) ρ))
          (A.timeBound n)).bind decodeSearchOutput = some y))).length := by
      have hposq : (0 : ℚ) < (2 ^ A.randBits n : ℚ) := by positivity
      have hprob' : (2 : ℚ) / 3 ≤ (outputCount A.toLegacy n y : ℚ) / (2 ^ A.randBits n : ℚ) := hprob
      rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hposq] at hprob'
      have hnat : 2 * 2 ^ A.randBits n ≤ 3 * outputCount A.toLegacy n y := by
        have h : 2 * 2 ^ A.randBits n ≤ outputCount A.toLegacy n y * 3 := by exact_mod_cast hprob'
        omega
      unfold outputCount ClockedRandSearchProg.toLegacy ClockedRandSearchProg.run at hnat
      have hcard_eq : (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) =>
          (evalTransducer A.prog (encodeSearchInput n (finToBits (A.randBits n) ρ)) (A.timeBound n)).bind
            decodeSearchOutput = some y)).card =
          ((List.finRange (2 ^ A.randBits n)).filter (fun ρ =>
            decide ((evalTransducer A.prog (encodeSearchInput n (finToBits (A.randBits n) ρ))
              (A.timeBound n)).bind decodeSearchOutput = some y))).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]; congr 1; ext ρ; simp
      rwa [hcard_eq] at hnat
    have hex : ∃ r : Nat,
        (∃ rt : Nat, evalTransducer A.randProg (List.replicate n true) rt = some (List.replicate r true)) ∧
        ∃ w : Word, w.length = n ∧ ∃ t : Nat,
          2 * 2 ^ r ≤ 3 * ((List.finRange (2 ^ r)).filter (fun ρ =>
            decide ((evalTransducer A.prog (encodeSearchInput n (finToBits r ρ)) t).bind
              decodeSearchOutput = some w))).length :=
      ⟨A.randBits n, ⟨_, by simpa using A.randSpec (List.replicate n true)⟩, y, hylen, A.timeBound n, hcnt_maj⟩
    have hr_eq : Classical.choose hex = A.randBits n := by
      obtain ⟨rt', hrt'⟩ := (Classical.choose_spec hex).1
      have hspecA := A.randSpec (List.replicate n true); simp only [List.length_replicate] at hspecA
      simpa using congrArg List.length (evalTransducer_unique hrt' hspecA)
    have hex_w := (Classical.choose_spec hex).2
    set w' := Classical.choose hex_w; have hw'_spec := Classical.choose_spec hex_w
    have hrand_out : canonRandProgOut e n = some w' := by
      unfold canonRandProgOut
      rw [show Encodable.decode (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e =
        some (A.prog, A.randProg) from Encodable.encodek _]; dsimp only; split_ifs; rfl
    have hw_eq_y : w' = y := by
      let P1 : Fin (2 ^ A.randBits n) → Bool := fun ρ => decide ((evalTransducer A.prog
        (encodeSearchInput n (finToBits (A.randBits n) ρ)) hw'_spec.2.choose).bind decodeSearchOutput = some w')
      let P2 : Fin (2 ^ A.randBits n) → Bool := fun ρ => decide ((evalTransducer A.prog
        (encodeSearchInput n (finToBits (A.randBits n) ρ)) (A.timeBound n)).bind decodeSearchOutput = some y)
      have hcast_maj : ∀ r : Nat, r = A.randBits n → 2 * 2 ^ r ≤ 3 * ((List.finRange (2 ^ r)).filter (fun ρ =>
          decide ((evalTransducer A.prog (encodeSearchInput n (finToBits r ρ)) hw'_spec.2.choose).bind
            decodeSearchOutput = some w'))).length →
          2 * 2 ^ A.randBits n ≤ 3 * ((List.finRange (2 ^ A.randBits n)).filter P1).length := by
        rintro r rfl h; exact h
      have hmaj' := hcast_maj (Classical.choose hex) hr_eq hw'_spec.2.choose_spec
      by_contra hne_wy
      refine filter_disjoint_maj_false (List.finRange (2 ^ A.randBits n)) P1 P2
        (fun _ _ h1 h2 => hne_wy (evalTransducer_bind_unique (by simpa [P1] using h1) (by simpa [P2] using h2)))
        (by rwa [List.length_finRange]) (by rwa [List.length_finRange])
        (by rw [List.length_finRange]; exact Nat.one_le_two_pow)
    rw [hw_eq_y, hy_av] at hrand_out; exact (avoidedStringAt_spec hn12).2.2.1 e hne hrand_out
  · intro G ⟨n₀, hn₀⟩ hG; let e := Encodable.encode (G.seedProg, G.genProg)
    obtain ⟨n, hn, z, hzQ⟩ := hG (max e (max n₀ 12))
    have hne : e ≤ n := le_trans (le_max_left _ _) hn
    have hnn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn12 : 12 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨y, hy_out, hy_len⟩ := G.len_eq n z
    have hy_av : y = avoidedStringAt n := by
      have hzQ' : diagNotClockedSearchProp (G.toLegacy.gen n z) = true := hzQ
      rw [show G.toLegacy.gen n z = y by simp [ClockedHittingSetGen.toLegacy, ClockedHittingSetGen.gen, hy_out]] at hzQ'
      simpa only [diagNotClockedSearchProp, hy_len, hn12, ↓reduceIte, decide_eq_true_eq] using hzQ'
    have hex : ∃ s : Nat, s ≤ n / 2 ∧ ∃ st : Nat,
        (evalTransducer G.seedProg (encodeSearchInput n []) st).bind decodeSearchOutput =
          some (List.replicate s true) :=
      ⟨G.seedBits n, hn₀ n hnn0, G.seedTime n, G.seedSpec n⟩
    set s' := Classical.choose hex
    have hs'_eq : s' = G.seedBits n := by
      obtain ⟨_, _, hst'⟩ := Classical.choose_spec hex
      simpa using congrArg List.length (evalTransducer_bind_unique hst' (G.seedSpec n))
    let z' : Fin (2 ^ s') := ⟨z.val, hs'_eq ▸ z.isLt⟩
    have hz'_eq : finToBits s' z' = finToBits (G.seedBits n) z := by
      have hzEq : (⟨z'.val, hs'_eq ▸ z'.isLt⟩ : Fin (2 ^ G.seedBits n)) = z := Fin.ext rfl
      rw [← hzEq]; exact finToBits_cast hs'_eq z'
    have hex_y : ∃ w : Word, w.length = n ∧ ∃ t : Nat,
        (evalTransducer G.genProg (encodeSearchInput n (finToBits s' z')) t).bind decodeSearchOutput = some w :=
      ⟨y, hy_len, G.evalTime n, hz'_eq ▸ hy_out⟩
    set w_y := Classical.choose hex_y
    have hw_eq_y : w_y = y := by
      obtain ⟨_, _, ht'⟩ := Classical.choose_spec hex_y
      exact evalTransducer_bind_unique (by rw [← hz'_eq]; exact ht') hy_out
    have hmem_hits : avoidedStringAt n ∈ canonSubexpHSGHits e n := by
      unfold canonSubexpHSGHits
      rw [show Encodable.decode (α := PNP.BinaryMachine.Program × PNP.BinaryMachine.Program) e =
        some (G.seedProg, G.genProg) from Encodable.encodek _]; dsimp only; split_ifs
      refine List.mem_filterMap.mpr ⟨z', List.mem_finRange z', ?_⟩
      change (if hz : ∃ w : Word, w.length = n ∧ ∃ t : Nat, (evalTransducer G.genProg
          (encodeSearchInput n (finToBits s' z')) t).bind decodeSearchOutput = some w
        then some (Classical.choose hz) else none) = some (avoidedStringAt n)
      split_ifs; exact congrArg some (hw_eq_y.trans hy_av)
    exact (avoidedStringAt_spec hn12).2.2.2.2 e hne hmem_hits

/-- **Concrete Inhabitedness (`allOnes` & `n = 4` Primes `{11, 13}`):**
1. All eight clocked carriers are constructively inhabited on the `allOnes` dense `P` predicate
   (`fun _ => true`), with `ClockedDetSearchProg`, `ClockedRandSearchProg`, `ClockedHittingSetGen`,
   `ClockedAEPolyPseudodet`, and `ClockedIOPolyPseudodet` witnesses backed by compiled
   `BinaryMachine.Program`s (`CorePolyTimeFn`).
2. At `n = 4`, `isNBitPrime` has exact count `2` (`{11, 13}`, `1/8 ≥ 1/125`) and `primeWordPred`
   accepts `{[true, true, false, true], [true, false, true, true]}`, witnessed by concrete clocked
   `BinaryMachine` generators at `n = 4`. -/
theorem clocked_os17_and_clors23_inhabitedness :
    (BMDecidableInP (fun _ => true) ∧
      Nonempty ClockedDensePProperty ∧
      (∃ D : ClockedDetSearchProg, IsPolyBound D.timeBound ∧
        ClockedSolvesDetIO D (fun _ => true)) ∧
      (∃ A : ClockedRandSearchProg, IsPolyBound A.timeBound ∧
        ClockedSolvesZeroErrorPseudoDetAE A (fun _ => true)) ∧
      (∃ G : ClockedHittingSetGen, ∀ n : Nat,
        HitsPropertyAt G.toLegacy (fun _ => true) n) ∧
      ClockedAEPolyPseudodet (fun _ => true) ∧
      ClockedIOPolyPseudodet (fun _ => true)) ∧
    (countSatisfying isNBitPrime 4 = 2 ∧
      isNBitPrime [true, false, true, true] = true ∧
      isNBitPrime [true, true, false, true] = true ∧
      (1 : ℚ) / 125 ≤ propDensity isNBitPrime 4 ∧
      primeWordPred [true, true, false, true] = true ∧
      primeWordPred [true, false, true, true] = true ∧
      ∃ G : ClockedPolyPseudodetGenerator, G.SucceedsAt isNBitPrime 4 ∧
        G.SucceedsAt primeWordPred 4) := by
  have hBM_ones : BMDecidableInP (fun _ => true) := ⟨{
    prog := PNP.BinaryMachine.writeTrueProgram, coeff := 1, deg := 0
    spec := fun x => by
      rw [Nat.pow_zero, Nat.mul_one]
      cases x with | nil => decide | cons b _ => cases b <;> rfl }⟩
  have hDense_ones : ClockedDensePProperty := {
    Q := fun _ => true, dec_bm := hBM_ones, minLen := 0, denC := 1, denK := 0, denC_pos := le_rfl
    dense := fun n _ => by simp [List.filter_eq_self.mpr (fun _ _ => rfl), wordsOfLen_length] }
  have hCoreOnes : CorePolyTimeFn (fun x : Word => true :: fstWord (x.tail.tail)) :=
    core_consBit_of (core_fst_of (core_tailW_of core_tailW)) true
  obtain ⟨wOnes⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hCoreOnes
  let D_ones : ClockedDetSearchProg :=
    { prog := wOnes.prog, timeBound := fun n => wOnes.coeff * (2 * n + 4) ^ wOnes.deg }
  have hD_ones_run : ∀ n : Nat, D_ones.run n = some (List.replicate n true) := fun n => by
    unfold ClockedDetSearchProg.run D_ones encodeSearchInput
    have hsp := wOnes.spec (false :: false :: bmTuple2 (List.replicate n true) [])
    have hlen : (false :: false :: bmTuple2 (List.replicate n true) []).length + 1 = 2 * n + 4 := by
      simp [bmTuple2_eq_pairWord, pairWord_length]
    rw [hlen] at hsp; simp only [List.tail_cons, bmTuple2_eq_pairWord, fstWord_pairWord] at hsp
    rw [bmTuple2_eq_pairWord, hsp]; rfl
  have hD_poly : IsPolyBound D_ones.timeBound := ⟨wOnes.coeff * 4 ^ wOnes.deg, wOnes.deg, fun n => by
    dsimp only [D_ones]
    have hp := Nat.pow_le_pow_left (by omega : 2 * n + 4 ≤ 4 * (n + 1)) wOnes.deg; rw [Nat.mul_pow] at hp
    calc wOnes.coeff * (2 * n + 4) ^ wOnes.deg
        ≤ wOnes.coeff * (4 ^ wOnes.deg * (n + 1) ^ wOnes.deg) := Nat.mul_le_mul_left _ hp
      _ = wOnes.coeff * 4 ^ wOnes.deg * (n + 1) ^ wOnes.deg := by ring
      _ ≤ _ := Nat.le_add_right _ _⟩
  let A_ones := detToClockedRandSearchProg D_ones
  have hA_ae : ClockedSolvesZeroErrorPseudoDetAE A_ones (fun _ => true) := ⟨0, fun n _ => ⟨List.replicate n true, by
    rw [detToClockedRandSearchProg_toLegacy]
    exact (det_to_zeroErrorPseudoDet D_ones.toLegacy (fun _ => true) n _ (hD_ones_run n) rfl List.length_replicate).2⟩⟩
  obtain ⟨wSeed⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true])
  let G_hsg : ClockedHittingSetGen :=
    { seedProg := wSeed.prog, seedTime := fun n => wSeed.coeff * (2 * n + 4) ^ wSeed.deg
      genProg := wOnes.prog, evalTime := fun n => wOnes.coeff * (2 * n + 4) ^ wOnes.deg, seedBits := fun _ => 0
      seedSpec := fun n => by
        unfold encodeSearchInput
        have hlen : (false :: false :: bmTuple2 (List.replicate n true) []).length + 1 = 2 * n + 4 := by
          simp [bmTuple2_eq_pairWord, pairWord_length]
        have hsp := wSeed.spec (false :: false :: bmTuple2 (List.replicate n true) [])
        rw [hlen] at hsp; rw [hsp]; rfl
      len_eq := fun n z => by
        obtain rfl : z = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (by omega)
        exact ⟨_, hD_ones_run n, List.length_replicate⟩ }
  have hToAllTrue_eq : ∀ w : Word, repeatBlockW w [true] = List.replicate w.length true := fun w => by
    rw [show ([true] : Word) = List.replicate 1 true from rfl, repeatBlockW_replicate, Nat.mul_one]
  have hCoreAllTrue : CorePolyTimeFn (fun z : Word => repeatBlockW (fstWord z) [true]) :=
    core_repeatBlockW core_fst (core_const [true])
  obtain ⟨wGenOnes⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (hCoreAllTrue.of_eq fun z => hToAllTrue_eq (fstWord z))
  let G_ae_ones : ClockedPolyPseudodetGenerator :=
    { randLen := fun _ => 0, polyC := 0, polyK := 0, randLen_le := fun _ => by simp
      randLen_bm := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const []), gen := fun n _ => List.replicate n true
      gen_bm := ⟨wGenOnes⟩, gen_len := fun _ _ => List.length_replicate }
  have hAE_ones : ClockedAEPolyPseudodet (fun _ => true) := ⟨G_ae_ones, 0, fun n _ =>
    ⟨List.replicate n true, List.length_replicate, rfl, by simp [G_ae_ones, show wordsOfLen 0 = [[]] by decide]⟩⟩
  let prime4GenFn : Nat → Word → Word := fun n _ => if n = 4 then [true, false, true, true] else List.replicate n true
  have hPrime4Eq : ∀ z : Word,
      (if repeatBlockW (fstWord z) [true] == [true, true, true, true]
        then [true, false, true, true] else repeatBlockW (fstWord z) [true]) =
      prime4GenFn (fstWord z).length (sndWord z) :=
    fun z => by
      rw [hToAllTrue_eq (fstWord z)]; dsimp only [prime4GenFn]; by_cases h4 : (fstWord z).length = 4
      · simp [h4]
      · have hne : (List.replicate (fstWord z).length true == [true, true, true, true]) = false :=
          beq_eq_false_iff_ne.mpr fun heq => h4 (by simpa using congrArg List.length heq)
        simp [hne, h4]
  obtain ⟨wPrime4⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_iteBool (core_eq hCoreAllTrue (core_const [true, true, true, true]))
      (core_const [true, false, true, true]) hCoreAllTrue).of_eq hPrime4Eq)
  let G_prime4 : ClockedPolyPseudodetGenerator :=
    { randLen := fun _ => 0, polyC := 0, polyK := 0, randLen_le := fun _ => by simp
      randLen_bm := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const []), gen := prime4GenFn, gen_bm := ⟨wPrime4⟩
      gen_len := fun n _ => by by_cases h4 : n = 4 <;> simp [prime4GenFn, h4] }
  have hS4_os17 : G_prime4.SucceedsAt isNBitPrime 4 := ⟨[true, false, true, true], rfl, by decide, by
    simp [G_prime4, prime4GenFn, show wordsOfLen 0 = [[]] by decide]⟩
  have hS4_clors : G_prime4.SucceedsAt primeWordPred 4 := ⟨[true, false, true, true], rfl, by decide, by
    simp [G_prime4, prime4GenFn, show wordsOfLen 0 = [[]] by decide]⟩
  have hDens4 : (1 : ℚ) / 125 ≤ propDensity isNBitPrime 4 := by
    unfold propDensity; rw [witness4_small_nbit_prime_density.1]; norm_num
  refine ⟨⟨hBM_ones, ⟨hDense_ones⟩,
    ⟨D_ones, hD_poly, fun N₀ => ⟨N₀, le_rfl, _, hD_ones_run N₀, rfl, List.length_replicate⟩⟩,
    ⟨A_ones, hD_poly, hA_ae⟩, ⟨G_hsg, fun n => ⟨⟨0, Nat.two_pow_pos _⟩, rfl⟩⟩, hAE_ones,
    clockedAEPolyPseudodet_implies_io hAE_ones⟩,
    witness4_small_nbit_prime_density.1, by decide, by decide, hDens4, by decide, by decide,
    ⟨G_prime4, hS4_os17, hS4_clors⟩⟩

end AntiCollapseAndInhabitedness

/-! ## Section 5: Re-Anchored `OS '17` & `CLORS '23` Theorems -/

section ReAnchoredOS17AndCLORS23

private theorem action_tape_len_le (op : Nat) (t t' : PNP.BinaryMachine.TapeData)
    (h : PNP.BinaryMachine.action op t = some t') :
    t'.1.length + t'.2.2.length ≤ t.1.length + t.2.2.length + 1 := by
  rcases t with ⟨l, a, r⟩
  unfold PNP.BinaryMachine.action at h
  split_ifs at h with h1 h2 h3 h4 h5
  · subst h1; simp only [Option.some.injEq] at h; rw [← h]
    rcases l with _ | _ <;> (simp [PNP.BinaryMachine.left]; try omega)
  · subst h2; simp only [Option.some.injEq] at h; rw [← h]
    rcases r with _ | _ <;> (simp [PNP.BinaryMachine.right]; try omega)
  · subst h3; simp only [Option.some.injEq] at h; rw [← h]; simp [PNP.BinaryMachine.write]
  · subst h4; simp only [Option.some.injEq] at h; rw [← h]; simp [PNP.BinaryMachine.write]
  · subst h5; simp only [Option.some.injEq] at h; rw [← h]; simp [PNP.BinaryMachine.write]

private theorem boundedRun_tape_len_le (p : PNP.BinaryMachine.Program) (x : Word) :
    ∀ t : Nat,
      let c := (PNP.BinaryMachine.boundedRun p t (PNP.BinaryMachine.initial x)).1
      c.2.1.length + c.2.2.2.length ≤ x.length + t
  | 0 => by
      cases x <;> simp [PNP.BinaryMachine.boundedRun, PNP.BinaryMachine.initial]
  | t + 1 => by
      have ih := boundedRun_tape_len_le p x t
      rw [PNP.BinaryMachine.boundedRun_succ]
      unfold PNP.BinaryMachine.tick PNP.BinaryMachine.step
      set c := (PNP.BinaryMachine.boundedRun p t (PNP.BinaryMachine.initial x)).1
      cases hl : PNP.BinaryMachine.lookup p c.1 c.2.2.1 with
      | none => exact le_trans ih (Nat.le_succ _)
      | some ins =>
          simp only [Option.bind_some]
          split_ifs with hlt
          · cases ha : PNP.BinaryMachine.action ins.2 c.2 with
            | none => exact le_trans ih (Nat.le_succ _)
            | some t' =>
                simp only [Option.map_some]
                have hact := action_tape_len_le ins.2 c.2 t' ha
                omega
          · exact le_trans ih (Nat.le_succ _)

private theorem readTapePrefix_length_le :
    ∀ ts : List PNP.BinaryMachine.Symbol, (readTapePrefix ts).length ≤ ts.length
  | [] => by simp [readTapePrefix]
  | none :: _ => by simp [readTapePrefix]
  | some _ :: ts => by
      simp only [readTapePrefix, List.length_cons]
      exact Nat.succ_le_succ (readTapePrefix_length_le ts)

/-- Any halted output of `evalTransducer p x t` has length at most `x.length + t + 1`. -/
theorem evalTransducer_output_length_le {p : PNP.BinaryMachine.Program} {x w : Word} {t : Nat}
    (h : evalTransducer p x t = some w) : w.length ≤ x.length + t + 1 := by
  unfold evalTransducer haltWordOutput at h
  by_cases hh : isHaltConfig p (PNP.BinaryMachine.boundedRun p t (PNP.BinaryMachine.initial x)).1
  · simp only [hh, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    have hr := readTapePrefix_length_le
      ((PNP.BinaryMachine.boundedRun p t (BinaryMachine.initial x)).1.2.2.1 ::
        (PNP.BinaryMachine.boundedRun p t (BinaryMachine.initial x)).1.2.2.2)
    have hb := boundedRun_tape_len_le p x t
    simp only [tapeWord, List.length_cons] at hr ⊢
    omega
  · simp [hh] at h

private theorem core_unaryPowMul (D K : Nat) {fx : Word → Word} (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun x => List.replicate (K * ((fx x).length + 1) ^ D) true) := by
  induction D with
  | zero => exact (core_const (List.replicate K true)).of_eq fun x => by simp
  | succ d ih =>
      refine (core_repeatBlockW (core_consBit_of hfx true) ih).of_eq fun x => ?_
      rw [repeatBlockW_replicate, List.length_cons, pow_succ]
      exact congrArg (fun m => List.replicate m true) (by ring)

private def mkTrialOpt (opt res : Word) : Word :=
  if opt.isEmpty && res.headD false && res.tail.headD false && !res.tail.tail.isEmpty
  then [true, res.tail.tail.headD false] else opt

private theorem mkTrialOpt_len_le {opt res : Word} (h : opt.length ≤ 2) :
    (mkTrialOpt opt res).length ≤ 2 := by
  dsimp only [mkTrialOpt]; split_ifs <;> simp [h]

private theorem core_mkTrialOpt {fopt fres : Word → Word}
    (hopt : CorePolyTimeFn fopt) (hres : CorePolyTimeFn fres) :
    CorePolyTimeFn (fun x => mkTrialOpt (fopt x) (fres x)) := by
  have hok := core_and_bool (core_and_bool (core_and_bool (core_isNil_of hopt) (core_headBool_of hres))
    (core_headBool_of (core_tailW_of hres))) (core_notW (core_isNil_of (core_tailW_of (core_tailW_of hres))))
  have hbit := core_ite_bool (core_headBool_of (core_tailW_of (core_tailW_of hres)))
    (core_const [true, true]) (core_const [true, false])
  exact (core_ite_bool hok hbit hopt).of_eq fun x => by
    dsimp only [mkTrialOpt]
    cases (fopt x).isEmpty <;> cases (fres x).headD false <;> cases (fres x).tail.headD false <;>
      cases (fres x).tail.tail.isEmpty <;> cases (fres x).tail.tail.headD false <;> rfl

private theorem decodeBitAnswer_eq_some_iff (res : Word) (b : Bool) :
    decodeBitAnswer res = some b ↔ res.headD false = true ∧ res.tail.headD false = true ∧
      !res.tail.tail.isEmpty = true ∧ res.tail.tail.headD false = b := by
  rcases res with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, tl⟩⟩⟩ <;> [simp [decodeBitAnswer];
    cases a0 <;> simp [decodeBitAnswer]; cases a0 <;> cases a1 <;> simp [decodeBitAnswer];
    cases a0 <;> cases a1 <;> simp [decodeBitAnswer, eq_comm]]

private theorem mkTrialOpt_spec {opt0 res : Word} :
    mkTrialOpt opt0 res = opt0 ∨
      (opt0.isEmpty = true ∧ ∃ b : Bool, decodeBitAnswer res = some b ∧ mkTrialOpt opt0 res = [true, b]) := by
  dsimp only [mkTrialOpt]; split_ifs with hok
  · right; simp only [Bool.and_eq_true] at hok; rcases hok with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨h0, _, (decodeBitAnswer_eq_some_iff res _).mpr ⟨h1, h2, by simpa using h3, rfl⟩, rfl⟩
  · exact Or.inl rfl

private theorem mkTrialOpt_nonempty_of {opt0 res : Word}
    (h : !opt0.isEmpty = true ∨ ∃ b : Bool, decodeBitAnswer res = some b) : !(mkTrialOpt opt0 res).isEmpty = true := by
  rcases h with hne | ⟨b, hb⟩
  · rcases mkTrialOpt_spec (opt0 := opt0) (res := res) with heq | ⟨_, _, _, heq⟩
    · rw [heq]; exact hne
    · simp [heq]
  · rcases res with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, tl⟩⟩⟩
    · simp [decodeBitAnswer] at hb
    · simp [decodeBitAnswer] at hb
    · simp [decodeBitAnswer] at hb
    · cases a0 <;> cases a1 <;> cases hopt : opt0.isEmpty <;>
        simp [decodeBitAnswer, mkTrialOpt, hopt] at hb ⊢

private def trialStepFn (pProg : PNP.BinaryMachine.Program) (_ : Bool) (st tw : Word) : Word :=
  let sp := splitChunkW (fstWord (sndWord (sndWord (sndWord tw)))) (fstWord st)
  let qPkt := false :: false ::
    pairWord (fstWord (sndWord tw)) (pairWord (fstWord (sndWord (sndWord tw))) (fstWord sp))
  pairWord (sndWord sp) (mkTrialOpt (sndWord st)
    (evalBMCodeBounded (sndWord (sndWord (sndWord (sndWord tw)))).length 0 (encBMProg pProg) qPkt))

private theorem trialStepFn_pair (pProg : PNP.BinaryMachine.Program) (c : Bool) (a b tw : Word)
    (ha : a.length ≤ (fstWord tw).length) (hb : b.length ≤ 2) :
    ∃ a' b' : Word, trialStepFn pProg c (pairWord a b) tw = pairWord a' b' ∧
      a'.length ≤ (fstWord tw).length ∧ b'.length ≤ 2 := by
  let sp := splitChunkW (fstWord (sndWord (sndWord (sndWord tw)))) a
  let qPkt := false :: false ::
    pairWord (fstWord (sndWord tw)) (pairWord (fstWord (sndWord (sndWord tw))) (fstWord sp))
  refine ⟨sndWord sp, mkTrialOpt b
      (evalBMCodeBounded (sndWord (sndWord (sndWord (sndWord tw)))).length 0 (encBMProg pProg) qPkt),
    ?_, le_trans (splitChunkW_spec _ a).2.2 ha, mkTrialOpt_len_le hb⟩
  simp only [trialStepFn, fstWord_pairWord, sndWord_pairWord, sp, qPkt]

private def trialLoopFn (pProg : PNP.BinaryMachine.Program) (tw : Word) : Word :=
  (true :: true :: fstWord (sndWord tw)).foldl (fun st b => trialStepFn pProg b st tw) (pairWord (fstWord tw) [])

private def mkOuterTail (opt revOut okFlag : Word) : Word :=
  pairWord (opt.tail.headD false :: revOut) (if opt.isEmpty then [] else okFlag)

private theorem core_mkOuterTail {fopt frev fok : Word → Word}
    (hopt : CorePolyTimeFn fopt) (hrev : CorePolyTimeFn frev) (hok : CorePolyTimeFn fok) :
    CorePolyTimeFn (fun x => mkOuterTail (fopt x) (frev x) (fok x)) :=
  (core_pair (core_ite_bool (core_headBool_of (core_tailW_of hopt))
      (core_consBit_of hrev true) (core_consBit_of hrev false))
    (core_ite_bool (core_isNil_of hopt) (core_const []) hok)).of_eq fun x => by
    dsimp only [mkOuterTail]; cases (fopt x).tail.headD false <;> cases (fopt x).isEmpty <;> rfl

private def outerStepFn (pProg : PNP.BinaryMachine.Program) (_ : Bool) (outSt u : Word) : Word :=
  let ir := fstWord outSt; let iW := fstWord ir; let rem := sndWord ir; let ro := sndWord outSt
  if rem.isEmpty then outSt else
    let tw := pairWord (fstWord (sndWord u)) (pairWord (fstWord u) (pairWord iW (sndWord (sndWord u))))
    pairWord (pairWord (true :: iW) rem.tail)
      (mkOuterTail (sndWord (trialLoopFn pProg tw)) (fstWord ro) (sndWord ro))

private theorem outerStepFn_pair (pProg : PNP.BinaryMachine.Program) (d : Bool) (a rem b c u : Word)
    (ha : a.length + rem.length ≤ (fstWord u).length)
    (hb : b.length + rem.length ≤ (fstWord u).length) (hc : c.length ≤ 1) :
    ∃ a' rem' b' c' : Word, outerStepFn pProg d (pairWord (pairWord a rem) (pairWord b c)) u =
      pairWord (pairWord a' rem') (pairWord b' c') ∧
      a'.length + rem'.length ≤ (fstWord u).length ∧
      b'.length + rem'.length ≤ (fstWord u).length ∧ c'.length ≤ 1 := by
  cases rem with
  | nil => exact ⟨a, [], b, c, by simp [outerStepFn], ha, hb, hc⟩
  | cons _ rt =>
      let tw := pairWord (fstWord (sndWord u)) (pairWord (fstWord u) (pairWord a (sndWord (sndWord u))))
      let opt := sndWord (trialLoopFn pProg tw)
      refine ⟨true :: a, rt, opt.tail.headD false :: b, if opt.isEmpty then [] else c, ?_,
        by simp at ha ⊢; omega, by simp at hb ⊢; omega, by split_ifs <;> simp [hc]⟩
      simp only [outerStepFn, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, mkOuterTail, opt, tw]

private def assembleBodyFn {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) (inp : Word) : Word :=
  let x0 := fstWord inp.tail.tail; let coins := sndWord inp.tail.tail
  if x0.isEmpty then [true]
  else if B.timeC = 0 then [false]
  else
    let rW := evalBMCodeBounded B.randCoeff B.randDeg (encBMProg B.randProg) x0
    let fuelM1 := (List.replicate (B.timeC * (x0.length + 1) ^ B.timeK) true).tail
    let u := pairWord x0 (pairWord coins (pairWord rW fuelM1))
    let finalSt := x0.foldl (fun st b => outerStepFn B.prog b st u)
      (pairWord (pairWord [] x0) (pairWord [] [true]))
    if sndWord (sndWord finalSt) == [true] then true :: (fstWord (sndWord finalSt)).reverse else [false]

private theorem core_assembleBodyFn {target : Nat → Nat → Bool} (B : ClockedZeroErrorRandBitOracle target) :
    CorePolyTimeFn (assembleBodyFn B) := by
  have hx0 : CorePolyTimeFn (fun inp => fstWord inp.tail.tail) := core_fst_of (core_tailW_of core_tailW)
  have hcoins : CorePolyTimeFn (fun inp => sndWord inp.tail.tail) := core_snd_of (core_tailW_of core_tailW)
  by_cases htc0 : B.timeC = 0
  · refine (core_ite_bool (core_isNil_of hx0) (core_const [true]) (core_const [false])).of_eq fun inp => by
      dsimp only [assembleBodyFn]; cases (fstWord inp.tail.tail).isEmpty <;> simp [htc0]
  · have hrW : CorePolyTimeFn (fun inp =>
        evalBMCodeBounded B.randCoeff B.randDeg (encBMProg B.randProg) (fstWord inp.tail.tail)) :=
      (core_evalBMCodeBounded (core_const (encBMProg B.randProg)) hx0
        (core_const (List.replicate B.randCoeff true)) B.randDeg).of_eq fun _ => by simp
    have hfuelM1 := core_tailW_of (core_unaryPowMul B.timeK B.timeC hx0)
    have hpackIn := core_pair hx0 (core_pair hcoins (core_pair hrW hfuelM1))
    have htrialStep : CorePolyTimeFn (fun p =>
        trialStepFn B.prog ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      let tw := core_snd_of core_snd; let st := core_fst_of core_snd
      let ssp := core_splitChunkW (core_fst_of (core_snd_of (core_snd_of (core_snd_of tw)))) (core_fst_of st)
      let sqPkt := core_consBit_of (core_consBit_of (core_pair (core_fst_of (core_snd_of tw))
        (core_pair (core_fst_of (core_snd_of (core_snd_of tw))) (core_fst_of ssp))) false) false
      (core_pair (core_snd_of ssp) (core_mkTrialOpt (core_snd_of st) (core_evalBMCodeBounded
        (core_const (encBMProg B.prog)) sqPkt (core_snd_of (core_snd_of (core_snd_of (core_snd_of tw)))) 0))).of_eq
        fun _ => rfl
    have htrialLoop : CorePolyTimeFn (trialLoopFn B.prog) :=
      core_loopBits_bounded (core_consBit_of (core_consBit_of (core_fst_of core_snd) true) true)
        (core_pair core_fst (core_const [])) htrialStep
        (fun tw st => ∃ a b : Word, st = pairWord a b ∧ a.length ≤ (fstWord tw).length ∧ b.length ≤ 2) 4 1
        (fun tw => ⟨fstWord tw, [], rfl, le_rfl, by simp⟩)
        (fun tw _ st ⟨a, b, hst, h1, h2⟩ => by
          subst hst; have := fstWord_length_le tw
          exact ⟨by rw [pairWord_length, pow_one]; omega, trialStepFn_pair B.prog _ a b tw h1 h2⟩)
    have houterStep : CorePolyTimeFn (fun p =>
        outerStepFn B.prog ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      let u := core_snd_of core_snd; let outSt := core_fst_of core_snd
      let uir := core_fst_of outSt; let uro := core_snd_of outSt
      let utw := core_pair (core_fst_of (core_snd_of u))
        (core_pair (core_fst_of u) (core_pair (core_fst_of uir) (core_snd_of (core_snd_of u))))
      (core_ite_bool (core_isNil_of (core_snd_of uir)) outSt
        (core_pair (core_pair (core_consBit_of (core_fst_of uir) true) (core_tailW_of (core_snd_of uir)))
          (core_mkOuterTail (core_snd_of (core_comp htrialLoop utw)) (core_fst_of uro) (core_snd_of uro)))).of_eq
        fun _ => rfl
    have houterLoop : CorePolyTimeFn (fun u => (fstWord u).foldl (fun st b => outerStepFn B.prog b st u)
        (pairWord (pairWord [] (fstWord u)) (pairWord [] [true]))) :=
      core_loopBits_bounded core_fst
        (core_pair (core_pair (core_const []) core_fst) (core_const (pairWord [] [true]))) houterStep
        (fun u st => ∃ a rem b c : Word, st = pairWord (pairWord a rem) (pairWord b c) ∧
          a.length + rem.length ≤ (fstWord u).length ∧ b.length + rem.length ≤ (fstWord u).length ∧ c.length ≤ 1)
        8 1 (fun u => ⟨[], fstWord u, [], [true], rfl, by simp, by simp, by simp⟩)
        (fun u _ st ⟨a, rem, b, c, hst, ha, hb, hc⟩ => by
          subst hst; have := fstWord_length_le u
          exact ⟨by rw [pairWord_length, pairWord_length, pairWord_length, pow_one]; omega,
            outerStepFn_pair B.prog _ a rem b c u ha hb hc⟩)
    have hfinish : CorePolyTimeFn (fun st =>
        if sndWord (sndWord st) == [true] then true :: (fstWord (sndWord st)).reverse else [false]) :=
      core_ite_bool (core_eq (core_snd_of core_snd) (core_const [true]))
        (core_consBit_of (core_revW_of (core_fst_of core_snd)) true) (core_const [false])
    exact (core_ite_bool (core_isNil_of hx0) (core_const [true])
      (core_comp hfinish (core_comp houterLoop hpackIn))).of_eq fun inp => by
      dsimp only [assembleBodyFn]; by_cases he : (fstWord inp.tail.tail).isEmpty <;> simp [he, htc0]

/-- Evaluates `evalBMCodeBounded` at degree `0` and fuel `T - 1` (`1 ≤ T`) as `evalTransducer p arg T`. -/
theorem evalBMCodeBounded_d0_eq (p : PNP.BinaryMachine.Program) (arg : Word) {T : Nat}
    (hT : 1 ≤ T) :
    evalBMCodeBounded (T - 1) 0 (encBMProg p) arg = (evalTransducer p arg T).getD [] := by
  rw [evalBMCodeBounded_eq, Nat.pow_zero, Nat.mul_one, Nat.sub_add_cancel hT]

private theorem assembleBodyFn_spec {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) (htc : 1 ≤ B.timeC) (n : Nat) (coins : Word)
    (h0 : 1 ≤ n) (hcoins : coins.length = (n + 2) * B.randBits n) :
    (∀ w : Word, decodeSearchOutput (assembleBodyFn B (encodeSearchInput n coins)) = some w →
      w.length = n ∧
      ∀ (i : Nat) (_hi : i < n),
        ∃ j : Fin (n + 2),
          (evalTransducer B.prog
            (encodeBitQueryInput n i ((coins.drop (j.val * B.randBits n)).take (B.randBits n)))
            (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some (w.getD i false)) ∧
    ((∀ i : Fin n, ∃ (j : Fin (n + 2)) (b : Bool),
        (evalTransducer B.prog
          (encodeBitQueryInput n i.val ((coins.drop (j.val * B.randBits n)).take (B.randBits n)))
          (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some b) →
      ∃ w : Word, decodeSearchOutput (assembleBodyFn B (encodeSearchInput n coins)) = some w) := by
  have hx0_ne : (List.replicate n true).isEmpty = false := by cases n with | zero => omega | succ _ => rfl
  have hrW_eq : evalBMCodeBounded B.randCoeff B.randDeg (encBMProg B.randProg) (List.replicate n true) =
      List.replicate (B.randBits n) true := by
    rw [evalBMCodeBounded_eq]
    have hfuel : B.randCoeff * ((List.replicate n true).length + 1) ^ B.randDeg ≤
        (B.randCoeff + 1) * ((List.replicate n true).length + 1) ^ B.randDeg := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hsp := evalTransducer_mono_fuel hfuel (B.randSpec (List.replicate n true))
    simp only [List.length_replicate] at hsp; simp [hsp]
  have hT_pos : 1 ≤ B.timeC * (n + 1) ^ B.timeK := Nat.mul_pos htc (Nat.one_le_pow _ _ (Nat.succ_pos n))
  set x0 := List.replicate n true; set rW := List.replicate (B.randBits n) true
  set fuelM1 := (List.replicate (B.timeC * (n + 1) ^ B.timeK) true).tail
  have hfuelM1_len : fuelM1.length = B.timeC * (n + 1) ^ B.timeK - 1 := by simp [fuelM1, List.length_replicate]
  let chunkAt : Nat → Word := fun j => (coins.drop (j * B.randBits n)).take (B.randBits n)
  let queryAt : Nat → Nat → Option Bool := fun i j =>
    (evalTransducer B.prog (encodeBitQueryInput n i (chunkAt j)) (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer
  let twAt : Nat → Word := fun i => pairWord coins (pairWord x0 (pairWord (List.replicate i true) (pairWord rW fuelM1)))
  have hunf : assembleBodyFn B (encodeSearchInput n coins) =
      let u := pairWord x0 (pairWord coins (pairWord rW fuelM1))
      let finalSt := x0.foldl (fun st b => outerStepFn B.prog b st u) (pairWord (pairWord [] x0) (pairWord [] [true]))
      if sndWord (sndWord finalSt) == [true] then true :: (fstWord (sndWord finalSt)).reverse else [false] := by
    have hinp_tail : (encodeSearchInput n coins).tail.tail = pairWord (List.replicate n true) coins := rfl
    simp [assembleBodyFn, hinp_tail, fstWord_pairWord, sndWord_pairWord, hx0_ne, show B.timeC ≠ 0 by omega, hrW_eq,
      x0, rW, fuelM1]
  have htrial_inv : ∀ (i k : Nat) (_hk : k ≤ n + 2) (opt0 : Word),
      (opt0 = [] ∨ ∃ b : Bool, opt0 = [true, b] ∧ ∃ j : Fin (n + 2), queryAt i j.val = some b) →
      let fin := (List.replicate k true).foldl (fun st b => trialStepFn B.prog b st (twAt i))
        (pairWord (coins.drop ((n + 2 - k) * B.randBits n)) opt0)
      (sndWord fin = [] ∨ ∃ b : Bool, sndWord fin = [true, b] ∧ ∃ j : Fin (n + 2), queryAt i j.val = some b) ∧
      ((!opt0.isEmpty = true ∨ ∃ t < k, ∃ b : Bool, queryAt i (n + 2 - k + t) = some b) →
        !(sndWord fin).isEmpty = true) := by
    intro i k; induction k with
    | zero =>
        intro _ _ hopt; refine ⟨by simpa using hopt, fun h => ?_⟩
        rcases h with hne | ⟨_, ht, _⟩ <;> [simpa using hne; omega]
    | succ k ih =>
        intro hk opt0 hopt; rw [List.replicate_succ, List.foldl_cons]; let jVal := n + 2 - (k + 1)
        have hj_lt : jVal < n + 2 := by omega
        let rem0 := coins.drop (jVal * B.randBits n)
        have hrem0_len : rW.length ≤ rem0.length := by
          rw [List.length_replicate, List.length_drop, hcoins]
          have hmul : (jVal + 1) * B.randBits n ≤ (n + 2) * B.randBits n := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hmul; omega
        have hsp_eq := (splitChunkW_spec rW rem0).1 hrem0_len
        have hdrop_next : rem0.drop rW.length = coins.drop ((n + 2 - k) * B.randBits n) := by
          dsimp only [rem0]; rw [List.drop_drop, List.length_replicate]; refine congrArg coins.drop ?_
          rw [show n + 2 - k = jVal + 1 by omega, Nat.succ_mul, Nat.add_comm]
        let res := (evalTransducer B.prog (encodeBitQueryInput n i (chunkAt jVal))
          (B.timeC * (n + 1) ^ B.timeK)).getD []
        have hres_eq : evalBMCodeBounded fuelM1.length 0 (encBMProg B.prog)
            (false :: false :: pairWord x0 (pairWord (List.replicate i true)
              (fstWord (splitChunkW rW rem0)))) = res := by
          rw [hsp_eq, fstWord_pairWord, List.length_replicate, hfuelM1_len, evalBMCodeBounded_d0_eq _ _ hT_pos]; rfl
        have hstep_eq : trialStepFn B.prog true (pairWord rem0 opt0) (twAt i) =
            pairWord (coins.drop ((n + 2 - k) * B.randBits n)) (mkTrialOpt opt0 res) := by
          dsimp only [trialStepFn, twAt]; simp only [fstWord_pairWord, sndWord_pairWord]
          rw [hres_eq, hsp_eq, sndWord_pairWord, hdrop_next]
        rw [hstep_eq]
        have hopt1 : mkTrialOpt opt0 res = [] ∨
            ∃ b : Bool, mkTrialOpt opt0 res = [true, b] ∧ ∃ j : Fin (n + 2), queryAt i j.val = some b := by
          rcases mkTrialOpt_spec (opt0 := opt0) (res := res) with heq | ⟨_, b, hdec, heq⟩
          · rw [heq]; exact hopt
          · right; refine ⟨b, heq, ⟨jVal, hj_lt⟩, ?_⟩
            cases htr : evalTransducer B.prog (encodeBitQueryInput n i (chunkAt jVal))
                (B.timeC * (n + 1) ^ B.timeK) with
            | none => simp [res, htr, decodeBitAnswer] at hdec
            | some _ => simpa [res, htr, queryAt] using hdec
        obtain ⟨ih1, ih2⟩ := ih (by omega) (mkTrialOpt opt0 res) hopt1; refine ⟨ih1, fun h => ih2 ?_⟩
        rcases h with hne | ⟨t, ht, b, hqb⟩
        · exact Or.inl (mkTrialOpt_nonempty_of (Or.inl hne))
        · cases t with
          | zero =>
              left; simp only [Nat.add_zero] at hqb; change queryAt i jVal = some b at hqb
              cases htr : evalTransducer B.prog (encodeBitQueryInput n i (chunkAt jVal))
                  (B.timeC * (n + 1) ^ B.timeK) with
              | none => simp [queryAt, htr] at hqb
              | some _ => exact mkTrialOpt_nonempty_of (Or.inr ⟨b, by simpa [res, htr, queryAt] using hqb⟩)
          | succ t' =>
              right
              exact ⟨t', by omega, b, by
                rw [show n + 2 - k + t' = n + 2 - (k + 1) + (t' + 1) by omega]; exact hqb⟩
  let u := pairWord x0 (pairWord coins (pairWord rW fuelM1))
  have houter_inv : ∀ (m : Nat) (_hm : m ≤ n),
      let fin := (List.replicate m true).foldl (fun st b => outerStepFn B.prog b st u)
        (pairWord (pairWord [] x0) (pairWord [] [true]))
      fstWord fin = pairWord (List.replicate m true) (List.replicate (n - m) true) ∧
      (fstWord (sndWord fin)).length = m ∧ (sndWord (sndWord fin) = [true] ∨ sndWord (sndWord fin) = []) ∧
      (sndWord (sndWord fin) = [true] → ∀ (i : Nat) (_hi : i < m), ∃ j : Fin (n + 2),
        queryAt i j.val = some ((fstWord (sndWord fin)).reverse.getD i false)) ∧
      ((∀ i : Fin m, ∃ (j : Fin (n + 2)) (b : Bool), queryAt i.val j.val = some b) →
        sndWord (sndWord fin) = [true]) := by
    intro m; induction m with
    | zero =>
        intro _; refine ⟨by simp [x0], by simp, Or.inl (by simp), ?_, fun _ => by simp⟩
        intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
        intro hm; rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
        set stM := (List.replicate m true).foldl (fun st b => outerStepFn B.prog b st u)
          (pairWord (pairWord [] x0) (pairWord [] [true]))
        obtain ⟨hfstM, hrevLenM, hokDisjM, hsoundM, hcompM⟩ := ih (by omega)
        have htrial_m := htrial_inv m (n + 2) le_rfl [] (Or.inl rfl)
        simp only [Nat.sub_self, Nat.zero_mul, List.drop_zero, List.isEmpty_nil, decide_true,
          Bool.not_true, Bool.false_eq_true, Nat.zero_add, false_or] at htrial_m
        have hrem_split : List.replicate (n - m) true = true :: List.replicate (n - (m + 1)) true := by
          rw [show n - m = (n - (m + 1)) + 1 by omega, List.replicate_succ]
        have hbit_eq : outerStepFn B.prog true stM u =
            let opt := sndWord (trialLoopFn B.prog (twAt m))
            pairWord (pairWord (List.replicate (m + 1) true) (List.replicate (n - (m + 1)) true))
              (pairWord (opt.tail.headD false :: fstWord (sndWord stM))
                (if opt.isEmpty then [] else sndWord (sndWord stM))) := by
          dsimp only [outerStepFn, u, twAt]
          simp only [fstWord_pairWord, sndWord_pairWord, hfstM, hrem_split, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, mkOuterTail, List.replicate_succ]
        dsimp only; rw [hbit_eq]; dsimp only
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        set opt := sndWord (trialLoopFn B.prog (twAt m))
        have hfin_eq : trialLoopFn B.prog (twAt m) = (List.replicate (n + 2) true).foldl
            (fun st b => trialStepFn B.prog b st (twAt m)) (pairWord coins []) := by
          dsimp only [trialLoopFn, twAt]; simp only [fstWord_pairWord, sndWord_pairWord]; rfl
        refine ⟨by rw [← List.replicate_succ', List.replicate_succ], by simp [hrevLenM],
          by split_ifs <;> [exact Or.inr rfl; exact hokDisjM], ?_, ?_⟩
        · intro hok_fin i hi
          have hopt_ne : opt.isEmpty = false := by
            by_contra hnone; simp [Bool.eq_true_of_not_eq_false hnone] at hok_fin
          have hok_prev : sndWord (sndWord stM) = [true] := by simpa [hopt_ne] using hok_fin
          rw [← hfin_eq] at htrial_m; obtain hnil | ⟨b, hopt_eq, j, hqb⟩ := htrial_m.1
          · exact absurd hnil (by intro he; change opt = [] at he; simp [he] at hopt_ne)
          · have hbit_head : opt.tail.headD false = b := by
              change (sndWord (trialLoopFn B.prog (twAt m))).tail.headD false = b; rw [hopt_eq]; rfl
            rw [hbit_head, List.reverse_cons]
            have hlen_rev : (fstWord (sndWord stM)).reverse.length = m := by simp [hrevLenM]
            by_cases hi_lt : i < m
            · have hs' := hsoundM hok_prev i hi_lt
              rw [List.getD_eq_getElem?_getD] at hs'
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen_rev.symm ▸ hi_lt)]
              exact hs'
            · have hi_eq : i = m := by omega
              rw [hi_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right hlen_rev.le, hlen_rev,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              exact ⟨j, hqb⟩
        · intro hall
          have hok_prev : sndWord (sndWord stM) = [true] := hcompM fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          obtain ⟨j, b, hqb⟩ := hall ⟨m, Nat.lt_succ_self m⟩; rw [← hfin_eq] at htrial_m
          have hnot_nil := htrial_m.2 ⟨j.val, j.isLt, b, hqb⟩
          have hopt_ne : opt.isEmpty = false := by
            cases he : opt.isEmpty with | false => rfl | true => rw [he] at hnot_nil; simp at hnot_nil
          simp [hopt_ne, hok_prev]
  obtain ⟨_, hrevLen, _, hsound, hcomp⟩ := houter_inv n le_rfl
  set finalSt := x0.foldl (fun st b => outerStepFn B.prog b st u) (pairWord (pairWord [] x0) (pairWord [] [true]))
  refine ⟨fun w hw => ?_, fun hall => ?_⟩
  · rw [hunf] at hw; change decodeSearchOutput (if sndWord (sndWord finalSt) == [true] then
      true :: (fstWord (sndWord finalSt)).reverse else [false]) = some w at hw
    by_cases hflag : sndWord (sndWord finalSt) == [true]
    · simp only [hflag, ↓reduceIte, decodeSearchOutput, Option.some.injEq] at hw; rw [← hw]
      exact ⟨by simp [hrevLen], fun i hi => hsound (beq_iff_eq.mp hflag) i hi⟩
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte, decodeSearchOutput] at hw; cases hw
  · refine ⟨(fstWord (sndWord finalSt)).reverse, ?_⟩; rw [hunf]
    change decodeSearchOutput (if sndWord (sndWord finalSt) == [true] then
      true :: (fstWord (sndWord finalSt)).reverse else [false]) = _
    simp [hcomp hall, decodeSearchOutput]

/-- Clocked zero-error bit-oracle assembler (`clockedAssembleFromZeroError`): compiles a physical
`ClockedRandSearchProg` using `(n + 2) * B.randBits n` coins, running `B.prog` for exact fuel
`B.timeC * (n + 1) ^ B.timeK` per bit/trial via `CorePolyTimeFn` + `evalBMCodeBounded`. -/
noncomputable def clockedAssembleFromZeroError {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) : ClockedRandSearchProg :=
  let rWordFn : Word → Word := fun x => evalBMCodeBounded B.randCoeff B.randDeg (encBMProg B.randProg) x
  let hRWord : CorePolyTimeFn rWordFn := (core_evalBMCodeBounded (core_const (encBMProg B.randProg)) core_id
    (core_const (List.replicate B.randCoeff true)) B.randDeg).of_eq fun _ => by
    dsimp only [rWordFn]; rw [List.length_replicate]
  let hRepRand := core_repeatBlockW (core_consBit_of (core_consBit_of core_id true) true) hRWord
  let hRepEq : ∀ x : Word, repeatBlockW (true :: true :: x) (rWordFn x) =
      List.replicate ((x.length + 2) * B.randBits x.length) true := fun x => by
    have hr_eq : rWordFn x = List.replicate (B.randBits x.length) true := by
      dsimp only [rWordFn]; rw [evalBMCodeBounded_eq]
      have hfuel : B.randCoeff * (x.length + 1) ^ B.randDeg ≤ (B.randCoeff + 1) * (x.length + 1) ^ B.randDeg :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      simp [evalTransducer_mono_fuel hfuel (B.randSpec x)]
    rw [hr_eq, repeatBlockW_replicate, List.length_cons, List.length_cons]
  let wRand := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (hRepRand.of_eq hRepEq))
  let wBody := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_assembleBodyFn B))
  { prog := wBody.prog, randProg := wRand.prog, randCoeff := wRand.coeff, randDeg := wRand.deg
    randBits := fun n => (n + 2) * B.randBits n, randSpec := wRand.spec
    timeBound := fun n => wBody.coeff * (6 + (B.randCoeff + 2) * 3) ^ wBody.deg *
      (n + 1) ^ ((max B.randDeg 1 + 1) * wBody.deg) }

private theorem clockedAssembleFromZeroError_timeBound_poly {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) : IsPolyBound (clockedAssembleFromZeroError B).timeBound :=
  ⟨_, _, fun _ => Nat.le_add_right _ _⟩

private theorem clockedAssembleFromZeroError_run_eq {target : Nat → Nat → Bool}
    (B : ClockedZeroErrorRandBitOracle target) (n : Nat) (ρ : Fin (2 ^ (clockedAssembleFromZeroError B).randBits n)) :
    (clockedAssembleFromZeroError B).run n ρ = decodeSearchOutput (assembleBodyFn B
      (encodeSearchInput n (finToBits ((clockedAssembleFromZeroError B).randBits n) ρ))) := by
  dsimp only [ClockedRandSearchProg.run, clockedAssembleFromZeroError]
  set wBody := Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_assembleBodyFn B))
  set coins := finToBits ((n + 2) * B.randBits n) ρ; set inp := encodeSearchInput n coins
  have hrand_le : B.randBits n ≤ (B.randCoeff + 2) * (n + 1) ^ max B.randDeg 1 := by
    have hlen := evalTransducer_output_length_le (B.randSpec (List.replicate n true))
    simp only [List.length_replicate] at hlen
    have hpow1 := Nat.pow_le_pow_right (Nat.succ_pos n : 0 < n + 1) (le_max_left B.randDeg 1)
    have hn1 := Nat.le_self_pow (by omega : max B.randDeg 1 ≠ 0) (n + 1)
    have hmul1 : B.randCoeff * (n + 1) ^ B.randDeg ≤ B.randCoeff * (n + 1) ^ max B.randDeg 1 :=
      Nat.mul_le_mul_left _ hpow1
    have hpow_pos : 1 ≤ (n + 1) ^ max B.randDeg 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    calc B.randBits n ≤ n + B.randCoeff * (n + 1) ^ B.randDeg + 1 := hlen
      _ ≤ (n + 1) ^ max B.randDeg 1 + B.randCoeff * (n + 1) ^ max B.randDeg 1 + (n + 1) ^ max B.randDeg 1 := by omega
      _ = (B.randCoeff + 2) * (n + 1) ^ max B.randDeg 1 := by ring
  have hinp_len : inp.length + 1 ≤ (6 + (B.randCoeff + 2) * 3) * (n + 1) ^ (max B.randDeg 1 + 1) := by
    have hc_len : coins.length = (n + 2) * B.randBits n := finToBits_length _ _
    have hinp_eq : inp.length = 2 * n + 3 + (n + 2) * B.randBits n := by
      simp [inp, encodeSearchInput, bmTuple2_eq_pairWord, pairWord_length, hc_len]; omega
    set P := (n + 1) ^ (max B.randDeg 1 + 1); have hpow_ge1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hn1 : n + 1 ≤ P := Nat.le_self_pow (by omega) (n + 1)
    have hmul_c : (n + 2) * B.randBits n ≤ 2 * ((B.randCoeff + 2) * P) := by
      have h1 := Nat.mul_le_mul (by omega : n + 2 ≤ 2 * (n + 1)) hrand_le
      have h2 : 2 * (n + 1) * ((B.randCoeff + 2) * (n + 1) ^ max B.randDeg 1) = 2 * ((B.randCoeff + 2) * P) := by
        dsimp only [P]; rw [pow_succ]; ring
      exact h2 ▸ h1
    set K := (B.randCoeff + 2) * P; have hmul_assoc : (B.randCoeff + 2) * 3 * P = 3 * K := by dsimp only [K]; ring
    rw [hinp_eq, Nat.add_mul 6 ((B.randCoeff + 2) * 3) P, hmul_assoc]; omega
  have hfuel_le : wBody.coeff * (inp.length + 1) ^ wBody.deg ≤
      wBody.coeff * (6 + (B.randCoeff + 2) * 3) ^ wBody.deg * (n + 1) ^ ((max B.randDeg 1 + 1) * wBody.deg) := by
    have h1 := Nat.mul_le_mul_left wBody.coeff (Nat.pow_le_pow_left hinp_len wBody.deg)
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1; simpa [Nat.mul_assoc] using h1
  rw [evalTransducer_mono_fuel hfuel_le (wBody.spec inp)]; rfl

private theorem wordsOfLen_nodup (k : Nat) : (wordsOfLen k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
      simp only [wordsOfLen]
      refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), fun w₁ hw1 w₂ hw2 heq => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw1; obtain ⟨_, _, heq2⟩ := List.mem_map.mp hw2; cases heq ▸ heq2

private theorem finRange_map_finToBits_eq_wordsOfLen_card {m : Nat} (P : Word → Bool) :
    ((Finset.univ : Finset (Fin (2 ^ m))).filter (fun ρ => P (finToBits m ρ))).card =
      ((wordsOfLen m).filter P).length := by
  rw [← List.toFinset_card_of_nodup ((wordsOfLen_nodup m).filter P)]
  refine Finset.card_bij (fun ρ _ => finToBits m ρ) ?_ (fun _ _ _ _ h => finToBits_injective m h) ?_
  · intro ρ hρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rw [List.mem_toFinset, List.mem_filter]; exact ⟨(mem_wordsOfLen_iff m _).mpr (finToBits_length m ρ), hρ⟩
  · intro w hw; rw [List.mem_toFinset, List.mem_filter] at hw
    have hw_len : w.length = m := (mem_wordsOfLen_iff m w).mp hw.1
    refine ⟨bitsToFin m w hw_len, ?_, finToBits_bitsToFin m w hw_len⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa [finToBits_bitsToFin m w hw_len] using hw.2

private theorem filter_wordsOfLen_add_eq (a b : Nat) (P Q : Word → Bool) :
    ((wordsOfLen (a + b)).filter (fun w => P (w.take a) && Q (w.drop a))).length =
      ((wordsOfLen a).filter P).length * ((wordsOfLen b).filter Q).length := by
  induction a generalizing P with
  | zero => simp only [Nat.zero_add, List.take_zero, List.drop_zero, wordsOfLen]; cases hP : P [] <;> simp [hP]
  | succ a ih =>
      rw [Nat.succ_add, wordsOfLen, wordsOfLen, List.filter_append, List.length_append, List.filter_append,
        List.length_append, List.filter_map, List.filter_map, List.filter_map, List.filter_map]
      simp only [List.length_map, Function.comp_def, List.take_succ_cons, List.drop_succ_cons]
      rw [ih (fun u => P (false :: u)), ih (fun u => P (true :: u)), ← Nat.add_mul]

private theorem filter_wordsOfLen_all_chunks_fail_le {r : Nat} (F : Word → Bool)
    (hF : 3 * ((wordsOfLen r).filter F).length ≤ 2 ^ r) : ∀ k : Nat,
      3 ^ k * ((wordsOfLen (k * r)).filter (fun w =>
        (List.finRange k).all (fun j => F ((w.drop (j.val * r)).take r)))).length ≤ 2 ^ (k * r)
  | 0 => by simp
  | k + 1 => by
      have ih := filter_wordsOfLen_all_chunks_fail_le F hF k
      have hk_mul : (k + 1) * r = r + k * r := by rw [Nat.succ_mul, Nat.add_comm]
      have hsplit : (wordsOfLen (r + k * r)).filter (fun w =>
            (List.finRange (k + 1)).all (fun j => F ((w.drop (j.val * r)).take r))) =
          (wordsOfLen (r + k * r)).filter (fun w => F (w.take r) &&
            (List.finRange k).all (fun j => F (((w.drop r).drop (j.val * r)).take r))) := by
        congr 1; funext w; rw [List.finRange_succ, List.all_cons, List.all_map]
        simp [Function.comp_def, List.drop_drop, Nat.succ_mul, Nat.add_comm]
      have hcnt : ((wordsOfLen ((k + 1) * r)).filter (fun w =>
          (List.finRange (k + 1)).all (fun j => F ((w.drop (j.val * r)).take r)))).length =
          ((wordsOfLen r).filter F).length * ((wordsOfLen (k * r)).filter (fun w =>
            (List.finRange k).all (fun j => F ((w.drop (j.val * r)).take r)))).length := by
        rw [hk_mul, hsplit]; simpa using filter_wordsOfLen_add_eq r (k * r) F
          (fun u => (List.finRange k).all (fun j => F ((u.drop (j.val * r)).take r)))
      rw [hcnt, pow_succ, hk_mul, pow_add]
      calc (3 ^ k * 3) * (((wordsOfLen r).filter F).length * _)
          = (3 * ((wordsOfLen r).filter F).length) * (3 ^ k * _) := by ring
        _ ≤ 2 ^ r * 2 ^ (k * r) := Nat.mul_le_mul hF ih

private theorem nat_le_three_pow_succ (n : Nat) : n ≤ 3 ^ (n + 1) := by
  induction n with | zero => decide | succ n ih => have := Nat.one_le_pow (n + 1) 3 (by omega); rw [pow_succ]; omega

private theorem list_filter_any_le {α β : Type} (xs : List α) (is : List β) (P : β → α → Bool) :
    (xs.filter (fun a => is.any (fun i => P i a))).length ≤ (is.map (fun i => (xs.filter (P i)).length)).sum := by
  induction is with
  | nil => simp
  | cons i0 rest ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      have h2 : (xs.filter (fun a => P i0 a || rest.any (fun i => P i a))).length ≤
          (xs.filter (P i0)).length + (xs.filter (fun a => rest.any (fun i => P i a))).length := by
        clear ih; induction xs with
        | nil => simp
        | cons x xs ihx =>
            simp only [List.filter_cons]
            cases P i0 x <;> cases rest.any (fun i => P i x) <;> simp <;> omega
      exact le_trans h2 (Nat.add_le_add_left ih _)

/-- **Re-Anchored Zero-Error Bit-Oracle Assembly Theorem
(`clocked_zppBitOracle_to_zeroErrorPseudoDet`):**
For any dense property `Q` (`IsDensePropertyFrom Q n₀ num den`) and any physical clocked zero-error
randomized bit-oracle `B : ClockedZeroErrorRandBitOracle (lexFirstBit Q)`, the compiled
`ClockedRandSearchProg` `clockedAssembleFromZeroError B` runs in polynomial time (`IsPolyBound`)
and solves `Q` zero-error pseudodeterministically (`lexFirstWitness Q n`) for all `n ≥ max n₀ B.threshold`. -/
theorem clocked_zppBitOracle_to_zeroErrorPseudoDet
    {Q : StringProp} {n₀ : Nat} {num den : Nat → Nat}
    (hDense : IsDensePropertyFrom Q n₀ num den) (hNum : ∀ n, n₀ ≤ n → 0 < num n)
    (B : ClockedZeroErrorRandBitOracle (lexFirstBit Q)) :
    IsPolyBound (clockedAssembleFromZeroError B).timeBound ∧
    ∀ n : Nat, max n₀ B.threshold ≤ n →
      ∃ y : List Bool, lexFirstWitness Q n = some y ∧
        IsZeroErrorPseudoDetAt (clockedAssembleFromZeroError B).toLegacy Q n y := by
  refine ⟨clockedAssembleFromZeroError_timeBound_poly B, fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnb : B.threshold ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨y, hy_lex, hyQ, hylen⟩ := lexFirstWitness_of_dense hDense hn0 (hNum n hn0)
  have hlex_eq : ∀ i : Fin n, y[i.val]'(hylen.symm ▸ i.isLt) = lexFirstBit Q n i.val := by
    intro i
    have hlt : i.val < y.length := hylen.symm ▸ i.isLt
    simp only [lexFirstBit, hy_lex, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
  cases n with
  | zero =>
      obtain rfl : y = [] := List.eq_nil_of_length_eq_zero hylen
      have hrun0 : ∀ ρ : Fin (2 ^ (clockedAssembleFromZeroError B).randBits 0),
          (clockedAssembleFromZeroError B).run 0 ρ = some [] := fun ρ => by
        rw [clockedAssembleFromZeroError_run_eq]
        have hinp : (encodeSearchInput 0 (finToBits ((clockedAssembleFromZeroError B).randBits 0) ρ)).tail.tail =
            pairWord [] (finToBits ((clockedAssembleFromZeroError B).randBits 0) ρ) := rfl
        simp [assembleBodyFn, hinp, decodeSearchOutput]
      refine ⟨[], hy_lex, ⟨hyQ, rfl, ?_⟩, fun ρ z hz => by
        change (clockedAssembleFromZeroError B).run 0 ρ = some z at hz
        rw [hrun0 ρ, Option.some.injEq] at hz; exact hz.symm⟩
      have hcnt : outputCount (clockedAssembleFromZeroError B).toLegacy 0 [] =
          2 ^ (clockedAssembleFromZeroError B).randBits 0 := by
        unfold outputCount ClockedRandSearchProg.toLegacy; simp [hrun0]
      change (2 : ℚ) / 3 ≤ (outputCount (clockedAssembleFromZeroError B).toLegacy 0 [] : ℚ) /
        (2 ^ (clockedAssembleFromZeroError B).toLegacy.randBits 0 : ℚ)
      have hrb : (clockedAssembleFromZeroError B).toLegacy.randBits 0 =
          (clockedAssembleFromZeroError B).randBits 0 := rfl
      have hnum : ((2 ^ (clockedAssembleFromZeroError B).randBits 0 : Nat) : ℚ) =
          (2 : ℚ) ^ (clockedAssembleFromZeroError B).randBits 0 := by push_cast; rfl
      rw [hcnt, hrb, hnum, div_self (by positivity)]; norm_num
  | succ n' =>
      let n := n' + 1; have hn_pos : 1 ≤ n := Nat.succ_pos n'
      have htc : 1 ≤ B.timeC := by
        by_contra h0; have htc0 : B.timeC = 0 := by omega
        have hcomp0 := B.complete n hnb 0 hn_pos
        have hall0 : (Finset.univ.filter (fun ρ : Fin (2 ^ B.randBits n) =>
            (evalTransducer B.prog (encodeBitQueryInput n 0 (finToBits (B.randBits n) ρ))
              (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some (lexFirstBit Q n 0))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ρ _
          have hz := evalTransducer_zero_bind_decodeBitAnswer B.prog
            (bmTuple3 (List.replicate n true) [] (finToBits (B.randBits n) ρ))
          change (evalTransducer B.prog (encodeBitQueryInput n 0 (finToBits (B.randBits n) ρ)) 0).bind
            decodeBitAnswer = none at hz
          rw [htc0, Nat.zero_mul, hz]; simp
        rw [hall0] at hcomp0; norm_num at hcomp0
      let r := B.randBits n; let R := (clockedAssembleFromZeroError B).randBits n
      have hzero_err : ∀ (ρ : Fin (2 ^ R)) (z : Word),
          (clockedAssembleFromZeroError B).toLegacy.run n ρ = some z → z = y := fun ρ z hz => by
        change (clockedAssembleFromZeroError B).run n ρ = some z at hz; rw [clockedAssembleFromZeroError_run_eq] at hz
        have hsp := (assembleBodyFn_spec B htc n (finToBits R ρ) hn_pos
          (by rw [finToBits_length]; rfl)).1 z hz
        obtain ⟨hzlen, hzbits⟩ := hsp
        apply List.ext_getElem (hzlen.trans hylen.symm); intro i hi1 _
        have hi_n : i < n := by omega
        obtain ⟨j, hj⟩ := hzbits i hi_n
        let chunk := ((finToBits R ρ).drop (j.val * r)).take r
        have hchunk_len : chunk.length = r := by
          dsimp only [chunk]; rw [List.length_take, List.length_drop, finToBits_length]
          have hmul : (j.val + 1) * r ≤ (n + 2) * r := Nat.mul_le_mul_right r (by omega)
          change (j.val + 1) * r ≤ R at hmul; rw [Nat.succ_mul] at hmul; omega
        let ρ₀ : Fin (2 ^ r) := bitsToFin r chunk hchunk_len
        have hj' : (evalTransducer B.prog (encodeBitQueryInput n i (finToBits r ρ₀))
            (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some z[i] := by
          rw [show z.getD i false = z[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]] at hj
          simpa [ρ₀, finToBits_bitsToFin, r, chunk] using hj
        exact (B.sound n hnb i hi_n ρ₀ z[i] hj').trans (hlex_eq ⟨i, hi_n⟩).symm
      refine ⟨y, hy_lex, ⟨hyQ, hylen, ?_⟩, hzero_err⟩
      let failPred : Fin n → Word → Bool := fun i c => decide ((evalTransducer B.prog
        (encodeBitQueryInput n i.val c) (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = none)
      have hfail_chunk : ∀ i : Fin n, 3 * ((wordsOfLen r).filter (failPred i)).length ≤ 2 ^ r := fun i => by
        have hcomp_i := B.complete n hnb i.val i.isLt
        rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) (by positivity : (0 : ℚ) < (2 ^ r : ℚ))] at hcomp_i
        set goodCard := (Finset.univ.filter (fun ρ : Fin (2 ^ r) =>
          (evalTransducer B.prog (encodeBitQueryInput n i.val (finToBits r ρ))
            (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some (lexFirstBit Q n i.val))).card
        have hnat : 2 * 2 ^ r ≤ 3 * goodCard := by
          have hcast : 2 * 2 ^ r ≤ goodCard * 3 := by exact_mod_cast hcomp_i
          omega
        have hsum_card : goodCard + ((wordsOfLen r).filter (failPred i)).length ≤ 2 ^ r := by
          rw [← finRange_map_finToBits_eq_wordsOfLen_card (failPred i)]
          let s1 := Finset.univ.filter (fun ρ : Fin (2 ^ r) =>
            (evalTransducer B.prog (encodeBitQueryInput n i.val (finToBits r ρ))
              (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some (lexFirstBit Q n i.val))
          let s2 := Finset.univ.filter (fun ρ : Fin (2 ^ r) => failPred i (finToBits r ρ) = true)
          have hdisj : Disjoint s1 s2 := by
            rw [Finset.disjoint_left]; intro ρ h1 h2
            simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, failPred, decide_eq_true_eq] at h1 h2
            rw [h2] at h1; cases h1
          have hle := Finset.card_le_univ (s := s1 ∪ s2)
          rw [Finset.card_union_of_disjoint hdisj] at hle; simpa [goodCard, s1, s2] using hle
        omega
      let allFail : Fin n → Word → Bool := fun i w =>
        (List.finRange (n + 2)).all fun j => failPred i ((w.drop (j.val * r)).take r)
      let badAllPred : Word → Bool := fun w => (List.finRange n).any fun i => allFail i w
      have hbadAll_count : 3 * ((wordsOfLen R).filter badAllPred).length ≤ 2 ^ R := by
        have hsplit_any : ∀ i : Fin n, 3 ^ (n + 2) * ((wordsOfLen R).filter (allFail i)).length ≤ 2 ^ R :=
          fun i => by
            rw [show R = (n + 2) * r from rfl]
            simpa [allFail] using filter_wordsOfLen_all_chunks_fail_le (failPred i) (hfail_chunk i) (n + 2)
        have hmul_3pow : 3 ^ (n + 2) * ((wordsOfLen R).filter badAllPred).length ≤ n * 2 ^ R := by
          calc 3 ^ (n + 2) * ((wordsOfLen R).filter badAllPred).length
              ≤ 3 ^ (n + 2) * ((List.finRange n).map (fun i => ((wordsOfLen R).filter (allFail i)).length)).sum :=
                Nat.mul_le_mul_left _ (list_filter_any_le (wordsOfLen R) (List.finRange n) allFail)
            _ = ((List.finRange n).map (fun i => 3 ^ (n + 2) * ((wordsOfLen R).filter (allFail i)).length)).sum := by
                clear * -; induction (List.finRange n) with | nil => simp | cons _ _ ih => simp [Nat.mul_add, ih]
            _ ≤ ((List.finRange n).map (fun _ : Fin n => 2 ^ R)).sum := by
                clear * - hsplit_any; induction (List.finRange n) with
                | nil => simp
                | cons a _ ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hsplit_any a) ih
            _ = n * 2 ^ R := by simp
        have hmul_split : 3 ^ (n + 1) * (3 * ((wordsOfLen R).filter badAllPred).length) ≤ 3 ^ (n + 1) * 2 ^ R := by
          rw [← Nat.mul_assoc, show 3 ^ (n + 1) * 3 = 3 ^ (n + 2) from (pow_succ 3 (n + 1)).symm]
          exact le_trans hmul_3pow (Nat.mul_le_mul_right _ (nat_le_three_pow_succ n))
        exact Nat.le_of_mul_le_mul_left hmul_split (Nat.pow_pos (by decide : 0 < 3))
      have hgood_cnt : 2 * 2 ^ R ≤ 3 * outputCount (clockedAssembleFromZeroError B).toLegacy n y := by
        have hdisj : ((wordsOfLen R).filter (fun w => !badAllPred w)).length +
            ((wordsOfLen R).filter badAllPred).length = 2 ^ R := by
          rw [← wordsOfLen_length R]; clear * -; induction (wordsOfLen R) with
          | nil => simp
          | cons w _ ih => simp only [List.filter_cons, List.length_cons]; cases badAllPred w <;> simp <;> omega
        have hsub : ((wordsOfLen R).filter (fun w => !badAllPred w)).length ≤
            outputCount (clockedAssembleFromZeroError B).toLegacy n y := by
          rw [← finRange_map_finToBits_eq_wordsOfLen_card (fun w => !badAllPred w)]
          unfold outputCount ClockedRandSearchProg.toLegacy; refine Finset.card_le_card fun ρ hρ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hρ ⊢
          have hall : ∀ i : Fin n, ∃ (j : Fin (n + 2)) (b : Bool),
              (evalTransducer B.prog (encodeBitQueryInput n i.val (((finToBits R ρ).drop (j.val * r)).take r))
                (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer = some b := fun i => by
            by_contra hnone; push Not at hnone
            have hfail : (List.finRange (n + 2)).all
                (fun j => failPred i (((finToBits R ρ).drop (j.val * r)).take r)) = true := by
              rw [List.all_eq_true]; intro j _; simp only [failPred, decide_eq_true_eq]
              cases hq : (evalTransducer B.prog (encodeBitQueryInput n i.val
                  (((finToBits R ρ).drop (j.val * r)).take r))
                  (B.timeC * (n + 1) ^ B.timeK)).bind decodeBitAnswer with
              | none => rfl
              | some b => exact False.elim (hnone j b hq)
            dsimp only [badAllPred] at hρ
            rw [List.any_eq_true.mpr ⟨i, List.mem_finRange i, hfail⟩] at hρ; cases hρ
          have hsp := (assembleBodyFn_spec B htc n (finToBits R ρ) hn_pos
            (by rw [finToBits_length]; rfl)).2 hall
          obtain ⟨w, hw⟩ := hsp
          have hrun : (clockedAssembleFromZeroError B).toLegacy.run n ρ = some w := by
            change (clockedAssembleFromZeroError B).run n ρ = some w; rwa [clockedAssembleFromZeroError_run_eq]
          rwa [hzero_err ρ w hrun] at hrun
        omega
      change (2 : ℚ) / 3 ≤ (outputCount (clockedAssembleFromZeroError B).toLegacy n y : ℚ) / (2 ^ R : ℚ)
      rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) (by positivity : (0 : ℚ) < (2 ^ R : ℚ))]
      exact_mod_cast (by omega : 2 * 2 ^ R ≤ outputCount (clockedAssembleFromZeroError B).toLegacy n y * 3)

end ReAnchoredOS17AndCLORS23

end PNP.ClockedOS17AndCLORS23PseudodetRepairBase
