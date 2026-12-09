/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ClockedPratt75PrimalityRepair
import PNP.IlangoLiWilliamsPV1SeparationCore
import PNP.AvoidInAMIntersectCoAMTheorem

/-!
# Clocked Complexity Class Soundness Repair: `ILW '23`, `AvoidAM`, and `Pratt '75`

This module provides additive, clean-room refutations and physical clocked `BinaryMachine` repairs
for `ILW '23` and `AvoidAM`, and re-exports the compiled binary `Pratt '75` repair from
`PNP.ClockedPratt75PrimalityRepair`:

1. **Ilango–Li–Williams (*STOC '23*, `doi:10.1145/3564246.3585187`):**
   - Refutes legacy `CoNPInIOAM` (vacuously `True` via unclocked `verify`), its negation hypothesis
     `¬ CoNPInIOAM` (vacuously `False`), and legacy `PV1ProvesDWPHP` (vacuously `True` via a
     1-round unclocked `KPTStudent` selecting `(genAvoidCodes G).min'`).
   - Introduces prefix-free injective codecs (`encodeBoolCircuit`, `encodeMultiBoolCircuit`),
     countable clocked `ClockedAMProtocol`, clocked `ClockedPV1DWPHPSolver`, clocked
     `ClockedIOScheme`, and `ClockedHasIO`.
   - Proves countable diagonalization (`∃ L, ¬ InClockedAMBoolCircuit L`), zero-time impossibility
     for `ClockedPV1DWPHPSolver`, concrete `ClockedAMProtocol` inhabitedness, and re-anchors
     Flagship Theorem 2 (`ClockedHasIO → ¬ ClockedCoNPInIOAM → ¬ ClockedPV1ProvesDWPHP ∧
     APC1ProvesDWPHP`).
2. **`AVOID` in `AM ∩ coAM` & Polynomial Hierarchy Collapse (Goldwasser–Sipser *STOC '86*
   `doi:10.1145/12130.12137`; Babai–Moran *JCSS '88* `doi:10.1016/0022-0000(88)90028-1`;
   Boppana–Håstad–Zachos *IPL '87* `doi:10.1016/0020-0190(87)90232-8`;
   Korten *FOCS '21* `doi:10.1109/focs52979.2021.00051`):**
   - Refutes legacy `AMProto` (`InAM L ∧ InCoAM L` holds for every predicate `L`) and unclocked
     `InNPBounded` / `InSigmaP2Bounded` / `InPiP2Bounded`.
   - Defines `InBM_CoNP`, clocked `ClockedAMProto` / `InClockedAMWith` / `InClockedAM` /
     `InClockedCoAM`, clocked `InClockedSigmaPK` / `InClockedPiPK` aligned on `Word → Bool`,
     `ClockedStrongInnerAMA`, and `ClockedOneQueryAvoidRed` carrying `BMPolyTimeFn` witnesses.
   - Machine-compiles `ClockedStrongInnerAMA ⊆ ClockedAM`, `1`-query `AVOID ∈ ClockedAM ∩
     ClockedCoAM`, `ClockedAM ⊆ InBM_Pi2`, `∃ · ClockedAM ⊆ ClockedAM`, and the full Polynomial
     Hierarchy collapse `InBM_CoNP ⊆ InClockedAM → ClockedPH = InBM_Sigma2 = InBM_Pi2`, alongside
     countable anti-collapse diagonalizations and a concrete `c4Test` (`4 → 5`) witness.
3. **Pratt (*SIAM J. Comput. '75*, `doi:10.1137/0204018`):**
   - Imported cleanly from `PNP.ClockedPratt75PrimalityRepair` (`verifyPrattStreamW`,
     `clocked_pratt75_primes_in_np_inter_conp`, `clocked_pratt75_concrete_witnesses_and_carmichael561`).
-/

namespace PNP.ClockedILW23AvoidAMAndPratt75Repair

open scoped BigOperators
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel bmTuple2 bmTuple3 bmTuple4
   bmTuple2_length bmTuple3_length bmTuple4_length
   InBM_P InBM_NP InBM_Sigma2 InBM_Pi2)
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord unpairWord pairWord_length
   fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec BMTransducerWitness BMPolyTimeFn
   BMDeciderWitness BMDecidableInP CorePolyTimeFn
   core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst core_snd
   core_comp core_pair core_append core_eq core_ite core_loopBits_bounded
   core_polyBudget core_polyBudget_of core_unaryLenMul bmDecider_to_coreWordExpr_polyTimeFn
   corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_comp)
open PNP.DAGResolutionWordCore
  (encodePairList encodePairList_length_le decodePairList decodePairList_encode)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
   core_notW core_orW core_xorW core_out_bound core_revW_of
   encodeNatB decodeNatB decodeNatB_encodeNatB encodeNatB_length_le
   isCanonNatB isCanonNatB_encodeNatB eq_of_isCanonNatB_decode_eq encodeNatB_decodeNatB
   trimZerosW trimZerosW_spec core_isCanonNatB_of core_trimZerosW_of
   addNatB addNatB_spec core_addNatB_of subNatB subNatB_spec core_subNatB_of
   ltNatB ltNatB_iff core_ltNatB_of mulNatB mulNatB_spec core_mulNatB_of)
open PNP.ClockedDerandCRTYAndLiuPassRepair
  (bmTuple2_eq_pairWord bmTuple3_eq_pairWord evalTransducer_mono_fuel
   bmEvaluate_of_evalTransducer_cons)
open PNP.ClockedPratt75PrimalityRepair
  (bmTuple4_eq_pairWord core_andW core_pred_comp core_bmTuple2_of core_bmTuple3_of
   inBM_P_of_corePolyTimeFn inBM_P_to_corePolyTimeFn inBM_NP_of_corePolyTimeFn
   inBM_Sigma2_of_corePolyTimeFn inBM_Pi2_of_corePolyTimeFn
   inBM_P_bmEvaluate_eq_some_true core_bmEvaluate_eq_some_true
   dropPrefixU dropPrefixU_eq_drop core_dropPrefixU_of core_lenLe_of core_lenEq_of)
open PNP.PichWitnessingAndIEFTransfersCore
  (BitWord BoolGate BoolCircuit MultiBoolCircuit KPTStudent KPTWins
   allBitWords mem_allBitWords_iff natToBitWord natToBitWord_length)
open PNP.IlangoLiWilliamsPV1SeparationCore
  (StretchGen InGenRange IsAvoidWitness genAvoidCodes stretchGen_avoid_count_ge_half
   mem_genAvoidCodes_isAvoidWitness stretchGen_has_avoid_witness AvoidKPTPred
   PV1DWPHPSolver PV1ProvesDWPHP APC1ProvesDWPHP apc1_proves_dwphp CircEquiv CircuitUNSAT
   ilwPlantedCircuit ilwPlantedStretch ilwPlantedCircuit_unsat_equiv
   ilwPlantedCircuit_sat_hits_target)
open PNP.AvoidDualGoldwasserSipserAMCore
  (BWord rangeFinset mem_rangeFinset_iff rangeCard rangeCard_le AvoidWitness avoidWitness_iff
   c4Test)
open PNP.AvoidInAMIntersectCoAMTheorem
  (chernoff_majority_general_le chernoff_majority_quarter_le c4Test_oneQuery_cover_decide)

/-! ## Section 0: Word Slicing & Bitwise XOR Primitives (`CorePolyTimeFn`) -/

/-- Take the first `u.length` bits of `xs`, computable in `CorePolyTimeFn`. -/
def takePrefixU (u xs : Word) : Word :=
  (sndWord (u.foldl
    (fun acc _ => if (fstWord acc).isEmpty then acc
      else pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc))
    (pairWord xs []))).reverse

private theorem takePrefixU_eq_take (u xs : Word) : takePrefixU u xs = xs.take u.length := by
  have hgen : ∀ (u rem out : Word),
      u.foldl (fun acc _ => if (fstWord acc).isEmpty then acc
          else pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc))
        (pairWord rem out) =
      pairWord (rem.drop u.length) ((rem.take u.length).reverse ++ out) := by
    intro u; induction u with
    | nil => intro rem out; simp
    | cons _ tl ih =>
      intro rem out
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.length_cons]
      cases rem with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte]; simpa using ih [] out
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.headD_cons, List.drop_succ_cons, List.take_succ_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact ih bs (b :: out)
  simp only [takePrefixU, hgen, sndWord_pairWord, List.append_nil, List.reverse_reverse]

private theorem core_takePrefixU_of {fu fxs : Word → Word}
    (hu : CorePolyTimeFn fu) (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun w => takePrefixU (fu w) (fxs w)) := by
  obtain ⟨Cx, Dx, _, hCx⟩ := core_out_bound hxs
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  let stepT : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc)
  have hstep : CorePolyTimeFn (fun p =>
      stepT ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBool_of hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [stepT]
      cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded (stepFn := stepT) hu (core_pair hxs (core_const [])) hstep
    (fun w acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (fxs w).length)
    (2 * Cx + 2) Dx (fun w => ⟨fxs w, [], rfl, Nat.add_zero _⟩)
    (fun w _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha; have h1 : 1 ≤ (w.length + 1) ^ Dx := Nat.one_le_pow Dx _ (Nat.succ_pos _)
      have hfx := hCx w
      refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [stepT], hl⟩
      | cons b bs =>
        exact ⟨bs, b :: out, by simp [stepT], by simp only [List.length_cons] at hl ⊢; omega⟩)
  exact core_revW_of (core_snd_of hloop)

/-- Bitwise XOR of two words (clipped to `a.length` bits). -/
def xorWordsW (a b : Word) : Word :=
  (sndWord (sndWord (a.foldl
    (fun acc _ =>
      let ra := fstWord acc; let rb := fstWord (sndWord acc); let out := sndWord (sndWord acc)
      if ra.isEmpty then acc
      else pairWord ra.tail (pairWord rb.tail (xor (ra.headD false) (rb.headD false) :: out)))
    (pairWord a (pairWord b []))))).reverse

private theorem xorWordsW_eq_ofFn {m : Nat} (a b : BWord m) :
    xorWordsW (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => xor (a i) (b i)) := by
  have hgen : ∀ (cnt ra rb out : Word), cnt.length = ra.length → ra.length = rb.length →
      (sndWord (sndWord (cnt.foldl
        (fun acc _ =>
          let ra' := fstWord acc; let rb' := fstWord (sndWord acc); let out' := sndWord (sndWord acc)
          if ra'.isEmpty then acc
          else pairWord ra'.tail (pairWord rb'.tail
            (xor (ra'.headD false) (rb'.headD false) :: out')))
        (pairWord ra (pairWord rb out))))).reverse = out.reverse ++ List.zipWith xor ra rb := by
    intro cnt; induction cnt with
    | nil =>
      intro ra rb out h1 h2
      have hra : ra = [] := List.eq_nil_of_length_eq_zero (by simpa using h1.symm)
      have hrb : rb = [] := List.eq_nil_of_length_eq_zero (by rw [← h2, hra]; rfl)
      subst hra hrb; simp
    | cons _ tl ih =>
      intro ra rb out h1 h2
      cases ra with
      | nil => simp at h1
      | cons x xs =>
        cases rb with
        | nil => simp at h2
        | cons y ys =>
          simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          rw [ih xs ys (xor x y :: out) (by simpa using h1) (by simpa using h2)]
          simp [List.zipWith, List.append_assoc]
  have hzip : List.zipWith xor (List.ofFn a) (List.ofFn b) =
      List.ofFn (fun i : Fin m => xor (a i) (b i)) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  simpa [xorWordsW, hzip] using hgen (List.ofFn a) (List.ofFn a) (List.ofFn b) [] rfl (by simp)

private theorem core_xorWordsW_of {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun w => xorWordsW (fa w) (fb w)) := by
  obtain ⟨Ca, Da, _, hCa⟩ := core_out_bound ha
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hb
  let D := max Da Db
  have hacc := core_fst_of core_snd; have hra := core_fst_of hacc
  have hrb := core_fst_of (core_snd_of hacc); have hout := core_snd_of (core_snd_of hacc)
  have hxor := core_xorW (core_headBool_of hra) (core_headBool_of hrb)
  let stepX : Bool → Word → Word → Word := fun _ acc _ =>
    let ra := fstWord acc; let rb := fstWord (sndWord acc); let out := sndWord (sndWord acc)
    if ra.isEmpty then acc
    else pairWord ra.tail (pairWord rb.tail (xor (ra.headD false) (rb.headD false) :: out))
  have hstep : CorePolyTimeFn (fun p =>
      stepX ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hra) hacc (core_pair (core_tailW_of hra)
      (core_pair (core_tailW_of hrb)
        (core_ite hxor (core_consBit_of hout true) (core_consBit_of hout false))))).of_eq fun p => by
      dsimp only [stepX]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons a0 _ =>
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> cases a0 <;> rfl
  have hloop := core_loopBits_bounded (stepFn := stepX) ha
    (core_pair ha (core_pair hb (core_const []))) hstep
    (fun w acc => ∃ ra rb out, acc = pairWord ra (pairWord rb out) ∧
      ra.length + out.length = (fa w).length ∧ rb.length ≤ (fb w).length)
    (2 * Ca + 2 * Cb + 4) D (fun w => ⟨fa w, fb w, [], rfl, Nat.add_zero _, le_rfl⟩)
    (fun w _ acc ⟨ra, rb, out, hEq, hla, hlb⟩ => by
      subst hEq; have h1 : 1 ≤ (w.length + 1) ^ D := Nat.one_le_pow D _ (Nat.succ_pos _)
      have hfa := le_trans (hCa w) (Nat.mul_le_mul_left Ca
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Da Db)))
      have hfb := le_trans (hCb w) (Nat.mul_le_mul_left Cb
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Da Db)))
      refine ⟨by rw [pairWord_length, pairWord_length]; nlinarith, ?_⟩
      cases ra with
      | nil => exact ⟨[], rb, out, by simp [stepX], hla, hlb⟩
      | cons a0 as =>
        exact ⟨as, rb.tail, xor a0 (rb.headD false) :: out, by simp [stepX],
          by simp only [List.length_cons] at hla ⊢; omega, le_trans (by simp) hlb⟩)
  exact core_revW_of (core_snd_of (core_snd_of hloop))

/-! ## Section 1: `ILW '23` Legacy Refutations, Prefix-Free Codecs, & Clocked Repair -/

/-- **Refutation 1 (`ilw23_conp_in_ioam_trivial`):**
Legacy `ILW.CoNPInIOAM` is unconditionally `True` via a `0`-coin, `0`-message unclocked
`AMProtocol` whose `verify` field calls `Classical.decide (CircuitUNSAT φ)` directly. -/
theorem ilw23_conp_in_ioam_trivial : PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM := by
  classical
  refine ⟨{
    coinLen := fun _ => 0, msgLen := fun _ => 0, polyC := 0, polyK := 0
    coinLen_le := fun _ => Nat.zero_le _, msgLen_le := fun _ => Nat.zero_le _
    verify := fun φ _ _ => decide (CircuitUNSAT φ)
  }, fun N₀ => ⟨N₀, le_rfl, fun φ _ => ⟨fun hU => ?_, fun hNU => ?_⟩⟩⟩
  · simp [PNP.IlangoLiWilliamsPV1SeparationCore.amAcceptCount,
      PNP.IlangoLiWilliamsPV1SeparationCore.amAcceptsCoin, allBitWords, hU]
  · simp [PNP.IlangoLiWilliamsPV1SeparationCore.amAcceptCount,
      PNP.IlangoLiWilliamsPV1SeparationCore.amAcceptsCoin, allBitWords, hNU]

/-- **Refutation 2 (`ilw23_not_conp_in_ioam_false`):**
The separation hypothesis `¬ ILW.CoNPInIOAM` of legacy `ilango_li_williams_io_pv1_unprovable_dwphp`
is unconditionally `False`. -/
theorem ilw23_not_conp_in_ioam_false :
    ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM → False :=
  fun h => h ilw23_conp_in_ioam_trivial

/-- **Refutation 3 — P1 Co-Defect (`ilw23_pv1_proves_dwphp_trivial`):**
Legacy `ILW.PV1ProvesDWPHP` ALSO collapses unconditionally to `True` via a `1`-round unclocked
`KPTStudent` selecting `(genAvoidCodes G).min'`, proving that clocking `AMProtocol` alone is
insufficient without ALSO clocking `PV1DWPHPSolver` and `IOScheme`. -/
theorem ilw23_pv1_proves_dwphp_trivial : PV1ProvesDWPHP := by
  refine ⟨{
    rounds := 1, rounds_pos := by decide, timeC := 0, timeD := 0
    student := ⟨fun _ G _ =>
      have hne : (genAvoidCodes G).Nonempty := by
        have hhalf := stretchGen_avoid_count_ge_half G
        have hp : 0 < 2 ^ G.circ.outWires.length := Nat.two_pow_pos _
        exact Finset.card_pos.mp (by omega)
      natToBitWord G.circ.outWires.length ((genAvoidCodes G).min' hne)⟩
    wins_all := fun G zs => by
      refine ⟨⟨0, by decide⟩, ?_⟩
      have hne : (genAvoidCodes G).Nonempty := by
        have hhalf := stretchGen_avoid_count_ge_half G
        have hp : 0 < 2 ^ G.circ.outWires.length := Nat.two_pow_pos _
        exact Finset.card_pos.mp (by omega)
      have haw := mem_genAvoidCodes_isAvoidWitness G (Finset.min'_mem _ hne)
      exact ⟨haw.1, fun hx hev => haw.2 ⟨zs ⟨0, by decide⟩, hx, hev⟩⟩
  }⟩

/-- Prefix-free encoding of a `BoolGate` into `Word` via `pairWord` tags `0..4`. -/
def encodeBoolGate : BoolGate → Word
  | .const b => pairWord (encodeNatB 0) [b]
  | .not i => pairWord (encodeNatB 1) (encodeNatB i)
  | .and i j => pairWord (encodeNatB 2) (pairWord (encodeNatB i) (encodeNatB j))
  | .or i j => pairWord (encodeNatB 3) (pairWord (encodeNatB i) (encodeNatB j))
  | .xor i j => pairWord (encodeNatB 4) (pairWord (encodeNatB i) (encodeNatB j))

/-- Left-inverse decoder for `encodeBoolGate`. -/
def decodeBoolGate (w : Word) : Option BoolGate :=
  match unpairWord w with
  | none => none
  | some (tagW, payload) =>
    match decodeNatB tagW with
    | 0 => match payload with | [b] => some (.const b) | _ => none
    | 1 => some (.not (decodeNatB payload))
    | 2 => match unpairWord payload with
           | some (iw, jw) => some (.and (decodeNatB iw) (decodeNatB jw))
           | none => none
    | 3 => match unpairWord payload with
           | some (iw, jw) => some (.or (decodeNatB iw) (decodeNatB jw))
           | none => none
    | 4 => match unpairWord payload with
           | some (iw, jw) => some (.xor (decodeNatB iw) (decodeNatB jw))
           | none => none
    | _ => none

/-- Exact round-trip decoding of `encodeBoolGate`. -/
theorem decodeBoolGate_encodeBoolGate (g : BoolGate) :
    decodeBoolGate (encodeBoolGate g) = some g := by
  cases g <;> simp [encodeBoolGate, decodeBoolGate, unpairWord_pairWord, decodeNatB_encodeNatB]

/-- Prefix-free injective encoding of `BoolCircuit` into `Word`. -/
def encodeBoolCircuit (C : BoolCircuit) : Word :=
  pairWord (encodeNatB C.inBits)
    (pairWord (encodePairList (C.gates.map encodeBoolGate)) (encodeNatB C.outWire))

/-- Left-inverse decoder for `encodeBoolCircuit`. -/
def decodeBoolCircuit (w : Word) : Option BoolCircuit := do
  let (inW, rest) ← unpairWord w
  let (gsW, outW) ← unpairWord rest
  let gWords ← decodePairList gsW
  let gs ← gWords.mapM decodeBoolGate
  some { inBits := decodeNatB inW, gates := gs, outWire := decodeNatB outW }

/-- Exact round-trip decoding of `encodeBoolCircuit`. -/
theorem decodeBoolCircuit_encodeBoolCircuit (C : BoolCircuit) :
    decodeBoolCircuit (encodeBoolCircuit C) = some C := by
  have hmap : ∀ gs : List BoolGate, (gs.map encodeBoolGate).mapM decodeBoolGate = some gs := by
    intro gs; induction gs with | nil => rfl | cons g tl ih => simp [decodeBoolGate_encodeBoolGate, ih]
  simp [encodeBoolCircuit, decodeBoolCircuit, unpairWord_pairWord, decodePairList_encode,
    decodeNatB_encodeNatB, hmap]

/-- Injectivity of `encodeBoolCircuit`. -/
theorem encodeBoolCircuit_injective : Function.Injective encodeBoolCircuit := by
  intro C₁ C₂ h
  have := congrArg decodeBoolCircuit h
  simpa [decodeBoolCircuit_encodeBoolCircuit] using this

/-- Prefix-free injective encoding of `MultiBoolCircuit` into `Word`. -/
def encodeMultiBoolCircuit (C : MultiBoolCircuit) : Word :=
  pairWord (encodeNatB C.inBits)
    (pairWord (encodePairList (C.gates.map encodeBoolGate))
      (encodePairList (C.outWires.map encodeNatB)))

/-- Left-inverse decoder for `encodeMultiBoolCircuit`. -/
def decodeMultiBoolCircuit (w : Word) : Option MultiBoolCircuit := do
  let (inW, rest) ← unpairWord w
  let (gsW, owsW) ← unpairWord rest
  let gWords ← decodePairList gsW
  let gs ← gWords.mapM decodeBoolGate
  let oWords ← decodePairList owsW
  some { inBits := decodeNatB inW, gates := gs, outWires := oWords.map decodeNatB }

/-- Exact round-trip decoding of `encodeMultiBoolCircuit`. -/
theorem decodeMultiBoolCircuit_encodeMultiBoolCircuit (C : MultiBoolCircuit) :
    decodeMultiBoolCircuit (encodeMultiBoolCircuit C) = some C := by
  have hmap : ∀ gs : List BoolGate, (gs.map encodeBoolGate).mapM decodeBoolGate = some gs := by
    intro gs; induction gs with | nil => rfl | cons g tl ih => simp [decodeBoolGate_encodeBoolGate, ih]
  have hnat : ∀ ns : List Nat, (ns.map encodeNatB).map decodeNatB = ns := by
    intro ns; induction ns with | nil => rfl | cons n tl ih => simp [decodeNatB_encodeNatB, ih]
  simp [encodeMultiBoolCircuit, decodeMultiBoolCircuit, unpairWord_pairWord, decodePairList_encode,
    decodeNatB_encodeNatB, hmap, hnat]

/-- Injectivity of `encodeMultiBoolCircuit`. -/
theorem encodeMultiBoolCircuit_injective : Function.Injective encodeMultiBoolCircuit := by
  intro C₁ C₂ h
  have := congrArg decodeMultiBoolCircuit h
  simpa [decodeMultiBoolCircuit_encodeMultiBoolCircuit] using this

/-- **Repaired Clocked `ILW '23` Arthur–Merlin Protocol (`ClockedAMProtocol`):**
Purely countable (finite `Nat` polynomial parameters + concrete `BinaryMachine.Program`), evaluating
`bmEvaluate verProg (bmTuple3 (encodeBoolCircuit φ) r m) (timeC * (|pkt| + 2) ^ timeK)`. -/
structure ClockedAMProtocol where
  -- Coin-length polynomial coefficient.
  coinC : Nat
  -- Coin-length polynomial degree.
  coinK : Nat
  -- Merlin-message polynomial coefficient.
  msgC : Nat
  -- Merlin-message polynomial degree.
  msgK : Nat
  -- Verifier clock polynomial coefficient.
  timeC : Nat
  -- Verifier clock polynomial degree.
  timeK : Nat
  -- Concrete 3-symbol `BinaryMachine.Program` Arthur verifier.
  verProg : PNP.BinaryMachine.Program

/-- Concrete polynomial coin length of `ClockedAMProtocol` on circuit size `s`. -/
def ClockedAMProtocol.coinLen (P : ClockedAMProtocol) (s : Nat) : Nat := P.coinC * (s + 2) ^ P.coinK

/-- Concrete polynomial message length of `ClockedAMProtocol` on circuit size `s`. -/
def ClockedAMProtocol.msgLen (P : ClockedAMProtocol) (s : Nat) : Nat := P.msgC * (s + 2) ^ P.msgK

/-- Physical clocked Arthur verifier evaluation returning `Bool` (unwrapping `Option Bool`). -/
def clockedAMVerify (P : ClockedAMProtocol) (φ : BoolCircuit) (r m : BitWord) : Bool :=
  let pkt := bmTuple3 (encodeBoolCircuit φ) r m
  (bmEvaluate P.verProg pkt (P.timeC * (pkt.length + 2) ^ P.timeK)).getD false

/-- Decidable check whether Merlin has an accepting proof `m` for Arthur coin string `r`. -/
def clockedAMAcceptsCoin (P : ClockedAMProtocol) (φ : BoolCircuit) (r : BitWord) : Bool :=
  (allBitWords (P.msgLen φ.size)).any (fun m => clockedAMVerify P φ r m)

/-- Exact count of Arthur's coins `r ∈ {0,1}^{coinLen φ.size}` on which Merlin makes `P` accept. -/
def clockedAMAcceptCount (P : ClockedAMProtocol) (φ : BoolCircuit) : Nat :=
  ((allBitWords (P.coinLen φ.size)).filter (clockedAMAcceptsCoin P φ)).length

/-- A `ClockedAMProtocol` decides a circuit language `L : BoolCircuit → Prop` at size slice `N`. -/
def ClockedAMDecidesLangAt (P : ClockedAMProtocol) (L : BoolCircuit → Prop) (N : Nat) : Prop :=
  ∀ φ : BoolCircuit, φ.size = N →
    (L φ → 2 * 2 ^ (P.coinLen N) ≤ 3 * clockedAMAcceptCount P φ) ∧
    (¬ L φ → 3 * clockedAMAcceptCount P φ ≤ 2 ^ (P.coinLen N))

/-- A `ClockedAMProtocol` decides `CircuitUNSAT` at circuit size `N`. -/
def ClockedAMDecidesUNSATAt (P : ClockedAMProtocol) (N : Nat) : Prop :=
  ClockedAMDecidesLangAt P CircuitUNSAT N

/-- Clocked everywhere `AM` membership for a `BoolCircuit` language `L`. -/
def InClockedAMBoolCircuit (L : BoolCircuit → Prop) : Prop :=
  ∃ P : ClockedAMProtocol, ∀ N : Nat, ClockedAMDecidesLangAt P L N

/-- **Repaired Clocked `coNP ⊆ i.o.AM` (`ClockedCoNPInIOAM`):**
Some `ClockedAMProtocol` decides `CircuitUNSAT` on infinitely many circuit sizes `N`. -/
def ClockedCoNPInIOAM : Prop :=
  ∃ P : ClockedAMProtocol, ∀ N₀ : Nat, ∃ N : Nat, N₀ ≤ N ∧ ClockedAMDecidesUNSATAt P N

/-- **Repaired Clocked `coNP ⊆ AM` (`ClockedCoNPInAM`):**
Some `ClockedAMProtocol` decides `CircuitUNSAT` on every circuit size `N`. -/
def ClockedCoNPInAM : Prop :=
  ∃ P : ClockedAMProtocol, ∀ N : Nat, ClockedAMDecidesUNSATAt P N

/-- Everywhere `ClockedCoNPInAM` immediately implies infinitely-often `ClockedCoNPInIOAM`. -/
theorem clockedCoNPInAM_implies_ioam (h : ClockedCoNPInAM) : ClockedCoNPInIOAM := by
  rcases h with ⟨P, hP⟩; exact ⟨P, fun N₀ => ⟨N₀, le_rfl, hP N₀⟩⟩

/-- **Repaired Clocked `PV₁` `dWPHP` Solver (`ClockedPV1DWPHPSolver`, P1 Co-Defect Fix):**
Every KPT student round `r : Fin rounds` is backed by a concrete clocked `BinaryMachine.Program`
running `evalTransducer` within `timeC * (|pkt| + 2) ^ timeD` physical transitions. -/
structure ClockedPV1DWPHPSolver where
  -- Constant KPT round bound `k ≥ 1`.
  rounds : Nat
  -- Round count is strictly positive.
  rounds_pos : 0 < rounds
  -- Physical transition clock coefficient.
  timeC : Nat
  -- Physical transition clock degree.
  timeD : Nat
  -- Concrete clocked `BinaryMachine.Program` for each KPT round `r : Fin rounds`.
  roundProgs : Fin rounds → PNP.BinaryMachine.Program
  -- The clocked student wins `AvoidKPTPred` on every stretching generator `G`.
  wins_all : ∀ G : StretchGen,
    KPTWins AvoidKPTPred
      ⟨fun r G' hist =>
        let pkt := bmTuple2 (encodeMultiBoolCircuit G'.circ) (encodePairList (List.ofFn hist))
        (evalTransducer (roundProgs r) pkt (timeC * (pkt.length + 2) ^ timeD)).getD []⟩ G

/-- Extract the underlying `KPTStudent` of a `ClockedPV1DWPHPSolver`. -/
def ClockedPV1DWPHPSolver.toKPTStudent (S : ClockedPV1DWPHPSolver) :
    KPTStudent StretchGen BitWord BitWord S.rounds :=
  ⟨fun r G hist =>
    let pkt := bmTuple2 (encodeMultiBoolCircuit G.circ) (encodePairList (List.ofFn hist))
    (evalTransducer (S.roundProgs r) pkt (S.timeC * (pkt.length + 2) ^ S.timeD)).getD []⟩

/-- **Repaired Clocked `PV₁ ⊢ dWPHP` (`ClockedPV1ProvesDWPHP`):**
Inhabited iff a clocked physical `BinaryMachine` KPT solver solves `AVOID` on all `StretchGen`. -/
def ClockedPV1ProvesDWPHP : Prop := Nonempty ClockedPV1DWPHPSolver

/-- **Repaired Clocked Indistinguishability Obfuscation (`ClockedIOScheme`, P1 Co-Defect Fix):**
Requires BOTH a physical clocked `BinaryMachine.Program` `obfProg` computing `obf C r` via
`evalTransducer` AND indistinguishability quantified over clocked `BinaryMachine.Program`
distinguishers. -/
structure ClockedIOScheme where
  -- Randomness bit-length for obfuscating a circuit of size `s`.
  randLen : Nat → Nat
  -- Slowdown polynomial coefficient.
  slowC : Nat
  -- Slowdown polynomial exponent.
  slowK : Nat
  -- Obfuscation transducer clock coefficient.
  obfTimeC : Nat
  -- Obfuscation transducer clock degree.
  obfTimeK : Nat
  -- Concrete `BinaryMachine.Program` executing obfuscation.
  obfProg : PNP.BinaryMachine.Program
  -- Obfuscation algorithm `obf C r`.
  obf : MultiBoolCircuit → BitWord → MultiBoolCircuit
  -- Exact physical execution of `obf` by `obfProg` within the polynomial clock.
  obf_clocked : ∀ (C : MultiBoolCircuit) (r : BitWord),
    r.length = randLen C.size →
    let pkt := bmTuple2 (encodeMultiBoolCircuit C) r
    evalTransducer obfProg pkt (obfTimeC * (pkt.length + 2) ^ obfTimeK) =
      some (encodeMultiBoolCircuit (obf C r))
  -- Exact functionality preservation on every obfuscation coin string `r`.
  func_equiv : ∀ (C : MultiBoolCircuit) (r : BitWord),
    r.length = randLen C.size → CircEquiv (obf C r) C
  -- Polynomial circuit-size slowdown.
  poly_slowdown : ∀ (C : MultiBoolCircuit) (r : BitWord),
    r.length = randLen C.size → (obf C r).size ≤ slowC * (C.size + 2) ^ slowK
  -- Inverse advantage denominator as a function of circuit size.
  invAdv : Nat → Nat
  -- Clocked indistinguishability against every polynomial-time `BinaryMachine.Program` distinguisher.
  indist : ∀ (C₁ C₂ : MultiBoolCircuit) (dProg : PNP.BinaryMachine.Program) (dC dK : Nat),
    C₁.size = C₂.size → CircEquiv C₁ C₂ →
    let m := randLen C₁.size
    let evalD (C : MultiBoolCircuit) : Bool :=
      let enc := encodeMultiBoolCircuit C
      (bmEvaluate dProg enc (dC * (enc.length + 2) ^ dK)).getD false
    let cnt₁ := ((allBitWords m).filter (fun r => evalD (obf C₁ r))).length
    let cnt₂ := ((allBitWords m).filter (fun r => evalD (obf C₂ r))).length
    invAdv C₁.size * (cnt₁ - cnt₂) ≤ 2 ^ m ∧ invAdv C₁.size * (cnt₂ - cnt₁) ≤ 2 ^ m

/-- Any `ClockedIOScheme` preserves strict stretching on every `StretchGen`. -/
def ClockedIOScheme.obfStretch (io : ClockedIOScheme) (G : StretchGen) (r : BitWord)
    (hr : r.length = io.randLen G.circ.size) : StretchGen where
  circ := io.obf G.circ r
  stretch := by have heq := io.func_equiv G.circ r hr; rw [heq.1, heq.2.1]; exact G.stretch

/-- Exact range and `AVOID`-witness preservation under `ClockedIOScheme.obfStretch`. -/
theorem ClockedIOScheme.obfStretch_avoid_iff (io : ClockedIOScheme) (G : StretchGen) (r : BitWord)
    (hr : r.length = io.randLen G.circ.size) (y : BitWord) :
    IsAvoidWitness (io.obfStretch G r hr) y ↔ IsAvoidWitness G y := by
  have heq := io.func_equiv G.circ r hr
  simp only [IsAvoidWitness, InGenRange, obfStretch]
  rw [heq.1, heq.2.1]
  constructor
  · rintro ⟨hlen, hno⟩; exact ⟨hlen, fun ⟨x, hx, hev⟩ => hno ⟨x, hx, by rw [heq.2.2 x (hx.trans heq.1.symm), hev]⟩⟩
  · rintro ⟨hlen, hno⟩; exact ⟨hlen, fun ⟨x, hx, hev⟩ => hno ⟨x, hx, by rw [← heq.2.2 x (hx.trans heq.1.symm), hev]⟩⟩

/-- **Repaired Clocked `ILW '23` `iO` Assumption (`ClockedHasIO`):**
Packages a physical `ClockedIOScheme` with the ILW compilation turning any `ClockedPV1DWPHPSolver`
into a `ClockedCoNPInIOAM` protocol. -/
structure ClockedHasIO where
  -- Underlying physical clocked indistinguishability obfuscation scheme.
  scheme : ClockedIOScheme
  -- ILW *STOC '23* compilation from clocked `PV₁` `dWPHP` solver to clocked `coNP ⊆ i.o.AM`.
  ilw_compile_to_io_am : ClockedPV1DWPHPSolver → ClockedCoNPInIOAM

/-- Countability of `ClockedAMProtocol` (used for anti-collapse diagonalization). -/
instance instCountableClockedAMProtocol : Countable ClockedAMProtocol := by
  refine Function.Injective.countable
    (f := fun P : ClockedAMProtocol =>
      (P.coinC, P.coinK, P.msgC, P.msgK, P.timeC, P.timeK, P.verProg)) ?_
  intro P₁ P₂ h; cases P₁; cases P₂
  simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- **Anti-Collapse 1 (`clocked_ilw23_am_countable_diag`):**
There exists a `BoolCircuit` language `L : BoolCircuit → Prop` outside `InClockedAMBoolCircuit`. -/
theorem clocked_ilw23_am_countable_diag :
    ∃ L : BoolCircuit → Prop, ¬ InClockedAMBoolCircuit L := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ClockedAMProtocol
  let diagCirc (n : Nat) : BoolCircuit := { inBits := n, gates := [], outWire := 0 }
  let L : BoolCircuit → Prop := fun φ =>
    ∃ P : ClockedAMProtocol, enc P = φ.inBits ∧
      3 * clockedAMAcceptCount P (diagCirc (enc P)) ≤ 2 ^ (P.coinLen (diagCirc (enc P)).size)
  refine ⟨L, ?_⟩
  rintro ⟨P, hP⟩
  let φ := diagCirc (enc P)
  have hdec := hP φ.size φ rfl
  by_cases hL : L φ
  · have hYes := hdec.1 hL
    rcases hL with ⟨P', hP'eq, hNo⟩
    have hEq : P' = P := henc hP'eq
    rw [hEq] at hNo
    have hpos : 0 < 2 ^ (P.coinLen φ.size) := Nat.two_pow_pos _
    dsimp only [φ] at hYes hpos
    omega
  · exact hL ⟨P, rfl, hdec.2 hL⟩

/-- **Anti-Collapse 2 (`clocked_ilw23_pv1_zero_time_impossible`):**
No `ClockedPV1DWPHPSolver` can succeed with zero transition clock (`timeC = 0`). -/
theorem clocked_ilw23_pv1_zero_time_impossible (S : ClockedPV1DWPHPSolver) : S.timeC ≠ 0 := by
  intro h0
  let G0 : StretchGen := { circ := { inBits := 0, gates := [], outWires := [0] }, stretch := by decide }
  rcases S.wins_all G0 (fun _ => []) with ⟨r, hlen, _⟩
  dsimp only at hlen; rw [h0, Nat.zero_mul] at hlen
  set pkt := bmTuple2 (encodeMultiBoolCircuit G0.circ)
    (encodePairList (List.ofFn fun _ : Fin r.val => ([] : BitWord)))
  have hpkt_ge : 3 ≤ pkt.length := by
    have henc_pos : 1 ≤ (encodeMultiBoolCircuit G0.circ).length := by
      simp [encodeMultiBoolCircuit, pairWord_length]
    simp only [pkt, bmTuple2_length]; omega
  have hout_eq : (evalTransducer (S.roundProgs r) pkt 0).getD [] = [] ∨
      (evalTransducer (S.roundProgs r) pkt 0).getD [] = pkt := by
    unfold evalTransducer PNP.HeytingFPBinaryBridge.haltWordOutput
    simp only [PNP.BinaryMachine.boundedRun]
    by_cases hh : PNP.HeytingFPBinaryBridge.isHaltConfig (S.roundProgs r)
        (PNP.BinaryMachine.initial pkt) = true
    · right
      have hEval : (if PNP.HeytingFPBinaryBridge.isHaltConfig (S.roundProgs r)
            (PNP.BinaryMachine.initial pkt) = true
          then some (PNP.HeytingFPBinaryBridge.tapeWord (PNP.BinaryMachine.initial pkt).2)
          else none).getD [] =
          PNP.HeytingFPBinaryBridge.tapeWord (PNP.BinaryMachine.initial pkt).2 := by
        simp [hh]
      change (if PNP.HeytingFPBinaryBridge.isHaltConfig (S.roundProgs r)
            (PNP.BinaryMachine.initial pkt) = true
          then some (PNP.HeytingFPBinaryBridge.tapeWord (PNP.BinaryMachine.initial pkt).2)
          else none).getD [] = pkt
      rw [hEval]
      cases pkt with
      | nil => simp [PNP.BinaryMachine.initial, PNP.HeytingFPBinaryBridge.tapeWord,
          PNP.HeytingFPBinaryBridge.readTapePrefix]
      | cons b bs =>
        have hr : ∀ ws : Word, PNP.HeytingFPBinaryBridge.readTapePrefix (ws.map some) = ws := by
          intro ws; induction ws with
          | nil => rfl
          | cons x xs ih => simp [PNP.HeytingFPBinaryBridge.readTapePrefix, ih]
        simp [PNP.BinaryMachine.initial, PNP.HeytingFPBinaryBridge.tapeWord,
          PNP.HeytingFPBinaryBridge.readTapePrefix, hr]
    · left
      change (if PNP.HeytingFPBinaryBridge.isHaltConfig (S.roundProgs r)
            (PNP.BinaryMachine.initial pkt) = true
          then some (PNP.HeytingFPBinaryBridge.tapeWord (PNP.BinaryMachine.initial pkt).2)
          else none).getD [] = []
      simp [hh]
  rcases hout_eq with hnil | hself
  · rw [hnil] at hlen; simp [G0] at hlen
  · rw [hself] at hlen; simp [G0] at hlen; omega

/-- **Concrete Inhabitedness Witness (`clocked_ilw23_am_const_true_inhabited`):**
The always-true language `fun _ => True` lies in `InClockedAMBoolCircuit` via a concrete
`CorePolyTimeFn`-compiled `BinaryMachine.Program` verifier. -/
theorem clocked_ilw23_am_const_true_inhabited : InClockedAMBoolCircuit (fun _ => True) := by
  obtain ⟨p, ct, kt, hp⟩ := inBM_P_of_corePolyTimeFn (L := fun _ => true) (core_const [true])
  let P0 : ClockedAMProtocol :=
    { coinC := 0, coinK := 0, msgC := 0, msgK := 0, timeC := ct, timeK := kt, verProg := p }
  refine ⟨P0, fun N φ _ => ⟨fun _ => ?_, fun h => absurd trivial h⟩⟩
  have hv : clockedAMVerify P0 φ [] [] = true := by
    unfold clockedAMVerify; dsimp only [P0]; rw [hp]; rfl
  have hacc : clockedAMAcceptsCoin P0 φ [] = true := by
    unfold clockedAMAcceptsCoin
    simp [P0, ClockedAMProtocol.msgLen, allBitWords, natToBitWord, hv]
  unfold clockedAMAcceptCount
  simp [P0, ClockedAMProtocol.coinLen, allBitWords, natToBitWord, hacc]

/-- **Re-Anchored `ILW '23` Flagship Theorem 2 (`clocked_ilw23_flagship_thm2`):**
Re-anchors the conditional bounded-arithmetic separation
`ClockedHasIO ∧ ¬ ClockedCoNPInIOAM → ¬ ClockedPV1ProvesDWPHP ∧ APC1ProvesDWPHP` onto genuine
clocked `BinaryMachine` classes while preserving the unconditional gate-level planted-target
switch dichotomy and `≥ 1/2` avoidance density. -/
theorem clocked_ilw23_flagship_thm2 :
    (ClockedHasIO → ¬ ClockedCoNPInIOAM → ¬ ClockedPV1ProvesDWPHP ∧ APC1ProvesDWPHP) ∧
    ((∀ (φ : BoolCircuit) (y₁ y₂ : BitWord),
        CircuitUNSAT φ → y₁.length = φ.inBits + 2 → y₂.length = φ.inBits + 2 →
        (ilwPlantedCircuit φ y₁).size = (ilwPlantedCircuit φ y₂).size ∧
        CircEquiv (ilwPlantedCircuit φ y₁) (ilwPlantedCircuit φ y₂)) ∧
     (∀ (φ : BoolCircuit) (yStar : BitWord),
        yStar.length = φ.inBits + 2 →
        (∃ w : BitWord, w.length = φ.inBits ∧ φ.eval w = true) →
        InGenRange (ilwPlantedStretch φ yStar) yStar) ∧
     (∀ (io : ClockedIOScheme) (G : StretchGen) (r : BitWord)
        (hr : r.length = io.randLen G.circ.size) (y : BitWord),
        IsAvoidWitness (io.obfStretch G r hr) y ↔ IsAvoidWitness G y)) ∧
    (∀ G : StretchGen,
      (∃ y : BitWord, IsAvoidWitness G y) ∧
      2 ^ G.circ.outWires.length ≤ 2 * (genAvoidCodes G).card) :=
  ⟨fun hio hnotAM => ⟨fun ⟨solver⟩ => hnotAM (hio.ilw_compile_to_io_am solver), apc1_proves_dwphp⟩,
   ⟨ilwPlantedCircuit_unsat_equiv, ilwPlantedCircuit_sat_hits_target,
    fun io G r hr y => io.obfStretch_avoid_iff G r hr y⟩,
   fun G => ⟨stretchGen_has_avoid_witness G, stretchGen_avoid_count_ge_half G⟩⟩

/-! ## Section 2: `AvoidAM` Legacy Refutations & Clocked `AM` / `PH` Collapse Repair -/

/-- **Refutation 1 (`avoidam_amproto_total_collapse`):**
Legacy `AvoidAM.InAM` and `AvoidAM.InCoAM` collapse completely for EVERY predicate `L : α → Prop`. -/
theorem avoidam_amproto_total_collapse {α : Type} (L : α → Prop) :
    PNP.AvoidInAMIntersectCoAMTheorem.InAM L ∧ PNP.AvoidInAMIntersectCoAMTheorem.InCoAM L := by
  classical
  have hAll : ∀ P : α → Prop, PNP.AvoidInAMIntersectCoAMTheorem.InAM P := fun P =>
    ⟨{ rLen := fun _ => 0, pLen := fun _ => 0, verif := fun x _ _ => decide (P x), c := 1, s := 0
       complete := fun x hx => by
         have : (Finset.univ.filter fun _ : BWord 0 => ∃ _ : BWord 0, decide (P x) = true).card = 1 := by
           simp [hx]
         rw [this]; norm_num
       sound := fun x hnx => by
         have : (Finset.univ.filter fun _ : BWord 0 => ∃ _ : BWord 0, decide (P x) = true).card = 0 := by
           simp [hnx]
         rw [this]; norm_num }, by norm_num, by norm_num⟩
  exact ⟨hAll L, hAll (fun x => ¬ L x)⟩

/-- **Refutation 2 (`avoidam_ph_total_collapse`):**
Legacy `InNPBounded`, `InSigmaP2Bounded`, and `InPiP2Bounded` likewise collapse unconditionally
for EVERY predicate `L : α → Prop`. -/
theorem avoidam_ph_total_collapse {α : Type} (L : α → Prop) :
    PNP.AvoidInAMIntersectCoAMTheorem.InNPBounded L ∧
    PNP.AvoidInAMIntersectCoAMTheorem.InSigmaP2Bounded L ∧
    PNP.AvoidInAMIntersectCoAMTheorem.InPiP2Bounded L := by
  classical
  refine ⟨⟨fun _ => 0, fun x _ => decide (L x), fun x => by simp⟩,
    ⟨fun _ => 0, fun _ => 0, fun x _ _ => decide (L x), fun x => by simp⟩,
    ⟨fun _ => 0, fun _ => 0, fun x _ _ => decide (L x), fun x => by simp⟩⟩

/-- Genuine clocked `BinaryMachine` `coNP` class on `Word → Bool` (`L ∈ coNP ↔ ¬L ∈ NP`). -/
def InBM_CoNP (L : Word → Bool) : Prop := InBM_NP (fun x => !(L x))

/-- **Repaired Clocked Arthur–Merlin Protocol (`ClockedAMProto`) on `Word → Bool`:**
Fixed polynomial coin/proof/clock parameters `(rC, rK, pC, pK, tC, tK)` and a concrete 3-symbol
`BinaryMachine.Program` `verProg` evaluated on `bmTuple3 x (List.ofFn r) (List.ofFn π)`. -/
structure ClockedAMProto (L : Word → Bool) where
  -- Arthur coin-length polynomial coefficient.
  rC : Nat
  -- Arthur coin-length polynomial degree.
  rK : Nat
  -- Merlin proof-length polynomial coefficient.
  pC : Nat
  -- Merlin proof-length polynomial degree.
  pK : Nat
  -- Verifier transition clock coefficient.
  tC : Nat
  -- Verifier transition clock degree.
  tK : Nat
  -- Concrete clocked `BinaryMachine.Program` verifier.
  verProg : PNP.BinaryMachine.Program
  -- Completeness threshold.
  c : ℚ
  -- Soundness threshold.
  s : ℚ
  -- Completeness guarantee on `L x = true`.
  complete : ∀ x : Word, L x = true →
    let rL := rC * (x.length + 1) ^ rK
    let pL := pC * (x.length + 1) ^ pK
    c ≤ ((Finset.univ.filter fun r : BWord rL =>
      ∃ π : BWord pL,
        let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
        bmEvaluate verProg pkt (tC * (pkt.length + 2) ^ tK) = some true).card : ℚ) / (2 ^ rL : ℚ)
  -- Soundness guarantee on `L x = false`.
  sound : ∀ x : Word, L x = false →
    let rL := rC * (x.length + 1) ^ rK
    let pL := pC * (x.length + 1) ^ pK
    ((Finset.univ.filter fun r : BWord rL =>
      ∃ π : BWord pL,
        let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
        bmEvaluate verProg pkt (tC * (pkt.length + 2) ^ tK) = some true).card : ℚ) / (2 ^ rL : ℚ) ≤ s

/-- Concrete Arthur coin length of a `ClockedAMProto`. -/
def ClockedAMProto.rLen {L : Word → Bool} (P : ClockedAMProto L) (x : Word) : Nat :=
  P.rC * (x.length + 1) ^ P.rK

/-- Concrete Merlin proof length of a `ClockedAMProto`. -/
def ClockedAMProto.pLen {L : Word → Bool} (P : ClockedAMProto L) (x : Word) : Nat :=
  P.pC * (x.length + 1) ^ P.pK

/-- Parameterized clocked `AM(c, s)` class on `Word → Bool`. -/
def InClockedAMWith (c s : ℚ) (L : Word → Bool) : Prop :=
  ∃ P : ClockedAMProto L, c ≤ P.c ∧ P.s ≤ s

/-- Standard clocked `AM` class (`c ≥ 3/4`, `s ≤ 1/4`) on `Word → Bool`. -/
def InClockedAM (L : Word → Bool) : Prop := InClockedAMWith (3 / 4) (1 / 4) L

/-- Standard clocked `coAM` class (`¬L ∈ ClockedAM`) on `Word → Bool`. -/
def InClockedCoAM (L : Word → Bool) : Prop := InClockedAM (fun x => !(L x))

/-- Monotonicity of `InClockedAMWith` in `(c, s)`. -/
theorem inClockedAMWith_mono {c₁ c₂ s₁ s₂ : ℚ} {L : Word → Bool}
    (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) (h : InClockedAMWith c₁ s₁ L) : InClockedAMWith c₂ s₂ L := by
  rcases h with ⟨P, hPc, hPs⟩; exact ⟨P, hc.trans hPc, hPs.trans hs⟩

mutual
  /-- Repaired clocked Polynomial Hierarchy existential level `Σ_k^p` on `Word → Bool`. -/
  def InClockedSigmaPK : Nat → (Word → Bool) → Prop
    | 0, L => InBM_P L
    | k + 1, L =>
      ∃ (c₁ k₁ : Nat) (Q : Word → Bool), InClockedPiPK k Q ∧
        ∀ x : Word, L x = true ↔
          ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧ Q (bmTuple2 x u) = true

  /-- Repaired clocked Polynomial Hierarchy universal level `Π_k^p` on `Word → Bool`. -/
  def InClockedPiPK : Nat → (Word → Bool) → Prop
    | 0, L => InBM_P L
    | k + 1, L =>
      ∃ (c₁ k₁ : Nat) (Q : Word → Bool), InClockedSigmaPK k Q ∧
        ∀ x : Word, L x = true ↔
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ → Q (bmTuple2 x u) = true
end

/-- `InBM_P` is closed under Boolean negation. -/
theorem inBM_P_not {L : Word → Bool} (h : InBM_P L) : InBM_P (fun x => !(L x)) :=
  inBM_P_of_corePolyTimeFn (core_notW (inBM_P_to_corePolyTimeFn h))

/-- Exact equivalence `InClockedSigmaPK 1 L ↔ InBM_NP L`. -/
theorem inClockedSigmaPK_one_iff_inBM_NP (L : Word → Bool) :
    InClockedSigmaPK 1 L ↔ InBM_NP L := by
  constructor
  · rintro ⟨c₁, k₁, Q, ⟨p, ct, kt, hp⟩, hspec⟩
    refine ⟨p, c₁, k₁, ct, kt, fun x => ?_⟩
    rw [hspec x]; refine exists_congr fun u => and_congr_right fun _ => by dsimp only; rw [hp]; simp
  · rintro ⟨p, c₁, k₁, ct, kt, hp⟩
    refine ⟨c₁, k₁, fun pkt => decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
      inBM_P_bmEvaluate_eq_some_true p ct kt, fun x => ?_⟩
    rw [hp x]; refine exists_congr fun u => and_congr_right fun _ => by simp

/-- Exact equivalence `InClockedPiPK 1 L ↔ InBM_CoNP L`. -/
theorem inClockedPiPK_one_iff_inBM_CoNP (L : Word → Bool) :
    InClockedPiPK 1 L ↔ InBM_CoNP L := by
  constructor
  · rintro ⟨c₁, k₁, Q, hQ, hspec⟩
    obtain ⟨p, ct, kt, hp⟩ := inBM_P_not hQ
    refine ⟨p, c₁, k₁, ct, kt, fun x => ?_⟩
    have hneg : ((!L x) = true) ↔ ¬ (L x = true) := by cases L x <;> simp
    rw [hneg, hspec x]; push Not
    refine exists_congr fun u => and_congr_right fun _ => ?_
    dsimp only; rw [hp (bmTuple2 x u)]; cases hq : Q (bmTuple2 x u) <;> simp [hq]
  · rintro ⟨p, c₁, k₁, ct, kt, hp⟩
    refine ⟨c₁, k₁, fun pkt => !(decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true)),
      inBM_P_not (inBM_P_bmEvaluate_eq_some_true p ct kt), fun x => ?_⟩
    have hneg : (L x = true) ↔ ¬ ((!L x) = true) := by cases L x <;> simp
    have hpx := hp x; dsimp only at hpx
    rw [hneg, hpx]; push Not
    exact forall_congr' fun u => imp_congr_right fun _ => by simp

/-- Complement duality between `InBM_Sigma2` and `InBM_Pi2`. -/
theorem inBM_Sigma2_not_iff_inBM_Pi2 (L : Word → Bool) :
    InBM_Sigma2 (fun x => !(L x)) ↔ InBM_Pi2 L := by
  constructor
  · rintro ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
    obtain ⟨p', ct', kt', hp'⟩ := inBM_P_not (inBM_P_bmEvaluate_eq_some_true p ct kt)
    refine ⟨p', c₁, k₁, c₂, k₂, ct', kt', fun x => ?_⟩
    have hneg : (L x = true) ↔ ¬ ((!L x) = true) := by cases L x <;> simp
    have hpx := hp x; dsimp only at hpx
    rw [hneg, hpx]; push Not
    exact forall_congr' fun u => imp_congr_right fun _ =>
      exists_congr fun v => and_congr_right fun _ => by dsimp only; rw [hp' (bmTuple3 x u v)]; simp
  · rintro ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
    obtain ⟨p', ct', kt', hp'⟩ := inBM_P_not (inBM_P_bmEvaluate_eq_some_true p ct kt)
    refine ⟨p', c₁, k₁, c₂, k₂, ct', kt', fun x => ?_⟩
    have hneg : ((!L x) = true) ↔ ¬ (L x = true) := by cases L x <;> simp
    rw [hneg, hp x]; push Not
    exact exists_congr fun u => and_congr_right fun _ =>
      forall_congr' fun v => imp_congr_right fun _ => by dsimp only; rw [hp' (bmTuple3 x u v)]; simp

-- Shared `BWord` block-splitting, padding, and complement-fraction helpers (factored once!).

private def bwordSplitPadEquiv {m n : Nat} (h : m ≤ n) : BWord n ≃ BWord m × BWord (n - m) where
  toFun r := (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt h⟩, fun i => r ⟨m + i.val, by omega⟩)
  invFun p idx := if h1 : idx.val < m then p.1 ⟨idx.val, h1⟩ else p.2 ⟨idx.val - m, by omega⟩
  left_inv r := by
    funext idx; dsimp only; split_ifs with h1
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨a, b⟩; ext i
    · simp [i.isLt]
    · have : ¬ (m + i.val < m) := by omega
      simp [this]

private theorem ofFn_bwordSplitPadEquiv {m n : Nat} (h : m ≤ n) (r : BWord n) :
    List.ofFn r = List.ofFn (bwordSplitPadEquiv h r).1 ++ List.ofFn (bwordSplitPadEquiv h r).2 := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp only [List.getElem_ofFn, bwordSplitPadEquiv, Equiv.coe_fn_mk]
  by_cases hlt : i < m
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    simp only [List.length_ofFn]; congr 1; apply Fin.ext; dsimp only; omega

private def bwordSplitBlocksEquiv (t r : Nat) : BWord (t * r) ≃ (Fin t → BWord r) where
  toFun z j i := z ⟨j.val * r + i.val, by
    have hj : j.val + 1 ≤ t := j.isLt; have hi : i.val < r := i.isLt
    have : j.val * r + i.val < (j.val + 1) * r := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hj)⟩
  invFun fs idx :=
    have hr : 0 < r := by
      by_contra h0; let k : Nat := idx.val; have hk : k < t * r := idx.isLt
      have : r = 0 := by omega
      rw [this, mul_zero] at hk; exact Nat.not_lt_zero _ hk
    fs ⟨idx.val / r, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
      ⟨idx.val % r, Nat.mod_lt _ hr⟩
  left_inv z := by
    funext idx; dsimp only
    have hr : 0 < r := by
      by_contra h0; let k : Nat := idx.val; have hk : k < t * r := idx.isLt
      have : r = 0 := by omega
      rw [this, mul_zero] at hk; exact Nat.not_lt_zero _ hk
    congr 1; apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod idx.val r; rw [Nat.mul_comm]; omega
  right_inv fs := by
    funext j i; dsimp only
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hdiv : (j.val * r + i.val) / r = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hmod : (j.val * r + i.val) % r = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]

private theorem flatten_ofFn_length {m b : Nat} (f : Fin m → BWord b) :
    (List.ofFn fun j : Fin m => List.ofFn (f j)).flatten.length = m * b := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; simp

private theorem equiv_cast_bword_apply {a b : Nat} (h : a = b) (w : BWord a) (i : Fin b) :
    Equiv.cast (congrArg BWord h) w i = w ⟨i.val, h ▸ i.isLt⟩ := by subst h; rfl

private theorem ofFn_bwordSplitBlocksEquiv {t r : Nat} (f : Fin t → BWord r) :
    (List.ofFn fun j : Fin t => List.ofFn (f j)).flatten =
      List.ofFn ((bwordSplitBlocksEquiv t r).symm f) := by
  have hlen : (List.ofFn fun j : Fin t => List.ofFn (f j)).flatten.length = t * r := by
    rw [List.length_flatten, List.map_ofFn]; simp [List.sum_ofFn]
  apply List.ext_getElem (by rw [hlen, List.length_ofFn])
  intro idx hi1 hi2
  rw [List.length_ofFn] at hi2
  have hr : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, mul_zero] at hi2; exact Nat.not_lt_zero _ hi2
  have hget : ∀ (k : Nat) (g : Fin k → BWord r) (i : Nat) (hi : i < k * r),
      (List.ofFn fun j : Fin k => List.ofFn (g j)).flatten[i]'(by
        rw [List.length_flatten, List.map_ofFn]; simp [List.sum_ofFn]; exact hi) =
      g ⟨i / r, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)⟩ ⟨i % r, Nat.mod_lt _ hr⟩ := by
    intro k; induction k with
    | zero => intro _ i hi; simp at hi
    | succ k ih =>
      intro g i hi; simp only [List.ofFn_succ, List.flatten_cons]
      by_cases hlt : i < r
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
        congr 1 <;> apply Fin.ext <;> simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn]
        have hi' : i - r < k * r := by rw [Nat.succ_mul] at hi; omega
        rw [ih (fun j => g j.succ) (i - r) hi']
        have hd : (i - r) / r + 1 = i / r := by
          have : i = (i - r) + r := by omega
          conv_rhs => rw [this, Nat.add_div_right _ hr]
        have hm : (i - r) % r = i % r := by
          have : i = (i - r) + r := by omega
          conv_rhs => rw [this, Nat.add_mod_right]
        congr 1 <;> apply Fin.ext <;> simp [hd, hm]
  rw [hget t f idx hi2, List.getElem_ofFn]; rfl

private theorem card_filter_not_bool {α : Type} [Fintype α] [DecidableEq α] (p : α → Bool) :
    (Finset.univ.filter fun a => (!p a) = true).card + (Finset.univ.filter fun a => p a = true).card =
      Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter fun a => (!p a) = true)
      (Finset.univ.filter fun a => p a = true) := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; simp [h2] at h1
  have hun : (Finset.univ.filter fun a => (!p a) = true) ∪ (Finset.univ.filter fun a => p a = true) =
      Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases p a <;> decide
  rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]

private theorem card_filter_add_not {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun a => ¬ P a).card = Fintype.card α := by
  have h := card_filter_not_bool (fun a => decide (P a))
  have h1 : (Finset.univ.filter fun a => (!decide (P a)) = true) =
      (Finset.univ.filter fun a => ¬ P a) := by ext a; simp
  have h2 : (Finset.univ.filter fun a => decide (P a) = true) = Finset.univ.filter P := by
    ext a; simp
  rw [h1, h2] at h; omega

private theorem bword_pad_frac_eq {m n : Nat} (h : m ≤ n) (P : BWord m → Prop)
    [DecidablePred P] :
    ((Finset.univ.filter fun r : BWord n => P (bwordSplitPadEquiv h r).1).card : ℚ) / (2 ^ n : ℚ) =
      ((Finset.univ.filter P).card : ℚ) / (2 ^ m : ℚ) := by
  let e := bwordSplitPadEquiv h
  have h1 : (Finset.univ.filter fun r : BWord n => P (e r).1).card =
      (Finset.univ.filter fun q : BWord m × BWord (n - m) => P q.1).card := by
    refine Finset.card_bij (fun r _ => e r) (fun _ hr => by simpa using hr)
      (fun _ _ _ _ heq => e.injective heq) (fun q hq => ⟨e.symm q, by simpa using hq, e.apply_symm_apply q⟩)
  have h2 : (Finset.univ.filter fun q : BWord m × BWord (n - m) => P q.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (BWord (n - m))) := by ext ⟨a, b⟩; simp
  have hpow : (2 ^ n : ℚ) = (2 ^ m : ℚ) * (2 ^ (n - m) : ℚ) := by
    have : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le h]
    exact_mod_cast this
  rw [h1, h2, Finset.card_product, Finset.card_univ, PNP.AvoidDualGoldwasserSipserAMCore.bword_card,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow,
    mul_div_mul_right _ _ (by positivity : (2 ^ (n - m) : ℚ) ≠ 0)]

private theorem word_to_blocks {m b : Nat} (w : Word) (hw : w.length = m * b) :
    ∃ f : Fin m → BWord b, w = (List.ofFn fun j : Fin m => List.ofFn (f j)).flatten := by
  let z : BWord (m * b) := fun i => w[i.val]'(by omega)
  refine ⟨bwordSplitBlocksEquiv m b z, ?_⟩
  rw [ofFn_bwordSplitBlocksEquiv, Equiv.symm_apply_apply]
  apply List.ext_getElem (by simp [hw])
  intro i _ _; simp [z]

/-- Shared parallel-trial counter in `CorePolyTimeFn`: steps `tU` times slicing `rU`-bit blocks from
`rFlat` and `pU`-bit blocks from `pFlat`, counting how many satisfy `pred ctx rBlk pBlk = true`. -/
private def countPairBlockHits (tU rU pU : Word) (pred : Word → Word → Bool) (rFlat pFlat : Word) : Word :=
  sndWord (sndWord (tU.foldl
    (fun acc _ =>
      let remR := fstWord acc; let remP := fstWord (sndWord acc); let hits := sndWord (sndWord acc)
      pairWord (dropPrefixU rU remR) (pairWord (dropPrefixU pU remP)
        (if pred (takePrefixU rU remR) (takePrefixU pU remP) then true :: hits else hits)))
    (pairWord rFlat (pairWord pFlat []))))

private theorem countPairBlockHits_spec {t r p : Nat} (pred : Word → Word → Bool)
    (rs : Fin t → BWord r) (ps : Fin t → BWord p) (tailR tailP : Word) :
    (countPairBlockHits (List.replicate t true) (List.replicate r true) (List.replicate p true) pred
      ((List.ofFn fun j => List.ofFn (rs j)).flatten ++ tailR)
      ((List.ofFn fun j => List.ofFn (ps j)).flatten ++ tailP)).length =
      (Finset.univ.filter fun j : Fin t => pred (List.ofFn (rs j)) (List.ofFn (ps j)) = true).card := by
  have hgen : ∀ (m : Nat) (rs' : Fin m → BWord r) (ps' : Fin m → BWord p) (hits : Word),
      (sndWord (sndWord ((List.replicate m true).foldl
        (fun acc _ =>
          let remR := fstWord acc; let remP := fstWord (sndWord acc); let hs := sndWord (sndWord acc)
          pairWord (dropPrefixU (List.replicate r true) remR)
            (pairWord (dropPrefixU (List.replicate p true) remP)
              (if pred (takePrefixU (List.replicate r true) remR)
                  (takePrefixU (List.replicate p true) remP) then true :: hs else hs)))
        (pairWord ((List.ofFn fun j => List.ofFn (rs' j)).flatten ++ tailR)
          (pairWord ((List.ofFn fun j => List.ofFn (ps' j)).flatten ++ tailP) hits))))).length =
      hits.length + (Finset.univ.filter fun j : Fin m => pred (List.ofFn (rs' j)) (List.ofFn (ps' j)) = true).card := by
    intro m; induction m with
    | zero => intro _ _ hits; simp
    | succ m ih =>
      intro rs' ps' hits
      rw [List.replicate_succ, List.foldl_cons]
      simp only [fstWord_pairWord, sndWord_pairWord, List.ofFn_succ, List.flatten_cons, List.append_assoc]
      have htkR : takePrefixU (List.replicate r true)
          (List.ofFn (rs' 0) ++ ((List.ofFn fun i : Fin m => List.ofFn (rs' i.succ)).flatten ++ tailR)) =
          List.ofFn (rs' 0) := by
        rw [takePrefixU_eq_take, List.length_replicate, List.take_left' (by simp)]
      have hdrR : dropPrefixU (List.replicate r true)
          (List.ofFn (rs' 0) ++ ((List.ofFn fun i : Fin m => List.ofFn (rs' i.succ)).flatten ++ tailR)) =
          (List.ofFn fun i : Fin m => List.ofFn (rs' i.succ)).flatten ++ tailR := by
        rw [dropPrefixU_eq_drop, List.length_replicate, List.drop_left' (by simp)]
      have htkP : takePrefixU (List.replicate p true)
          (List.ofFn (ps' 0) ++ ((List.ofFn fun i : Fin m => List.ofFn (ps' i.succ)).flatten ++ tailP)) =
          List.ofFn (ps' 0) := by
        rw [takePrefixU_eq_take, List.length_replicate, List.take_left' (by simp)]
      have hdrP : dropPrefixU (List.replicate p true)
          (List.ofFn (ps' 0) ++ ((List.ofFn fun i : Fin m => List.ofFn (ps' i.succ)).flatten ++ tailP)) =
          (List.ofFn fun i : Fin m => List.ofFn (ps' i.succ)).flatten ++ tailP := by
        rw [dropPrefixU_eq_drop, List.length_replicate, List.drop_left' (by simp)]
      rw [htkR, hdrR, htkP, hdrP, ih (fun i => rs' i.succ) (fun i => ps' i.succ), Fin.card_filter_univ_succ]
      cases h : pred (List.ofFn (rs' 0)) (List.ofFn (ps' 0))
      · simp
      · simp; omega
  simpa [countPairBlockHits] using hgen t rs ps []

private theorem core_countPairBlockHits_of {ftU frU fpU frFlat fpFlat : Word → Word}
    (pred : Word → Word → Word → Bool)
    (htU : CorePolyTimeFn ftU) (hrU : CorePolyTimeFn frU) (hpU : CorePolyTimeFn fpU)
    (hrF : CorePolyTimeFn frFlat) (hpF : CorePolyTimeFn fpFlat)
    (hPred : CorePolyTimeFn (fun z => [pred (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))])) :
    CorePolyTimeFn (fun w => countPairBlockHits (ftU w) (frU w) (fpU w) (pred w) (frFlat w) (fpFlat w)) := by
  obtain ⟨Ct, Dt, _, hCt⟩ := core_out_bound htU
  obtain ⟨Cr, Dr, _, hCr⟩ := core_out_bound hrF
  obtain ⟨Cp, Dp, _, hCp⟩ := core_out_bound hpF
  let D := max Dt (max Dr Dp)
  let stepB : Bool → Word → Word → Word := fun _ acc w =>
    let remB := fstWord acc; let remR := fstWord (sndWord acc)
    let remP := fstWord (sndWord (sndWord acc)); let hs := sndWord (sndWord (sndWord acc))
    if remB.isEmpty then acc
    else pairWord remB.tail (pairWord (dropPrefixU (frU w) remR)
      (pairWord (dropPrefixU (fpU w) remP)
        (if pred w (takePrefixU (frU w) remR) (takePrefixU (fpU w) remP) then true :: hs else hs)))
  have hacc := core_fst_of core_snd; have hw := core_snd_of core_snd
  have hremB := core_fst_of hacc; have hremR := core_fst_of (core_snd_of hacc)
  have hremP := core_fst_of (core_snd_of (core_snd_of hacc))
  have hhs := core_snd_of (core_snd_of (core_snd_of hacc))
  have hr0 := core_takePrefixU_of (core_comp hrU hw) hremR
  have hp0 := core_takePrefixU_of (core_comp hpU hw) hremP
  have hEv := core_pred_comp hPred (core_pair hw (core_pair hr0 hp0))
  have hstep : CorePolyTimeFn (fun p =>
      stepB ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hremB) hacc
      (core_pair (core_tailW_of hremB)
        (core_pair (core_dropPrefixU_of (core_comp hrU hw) hremR)
          (core_pair (core_dropPrefixU_of (core_comp hpU hw) hremP)
            (core_ite hEv (core_consBit_of hhs true) hhs))))).of_eq fun p => by
      dsimp only [stepB]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
          sndWord_pairWord, List.head?_cons]
        cases pred (sndWord (sndWord p))
            (takePrefixU (frU (sndWord (sndWord p))) (fstWord (sndWord (fstWord (sndWord p)))))
            (takePrefixU (fpU (sndWord (sndWord p)))
              (fstWord (sndWord (sndWord (fstWord (sndWord p)))))) <;> rfl
  have hloop := core_loopBits_bounded (stepFn := stepB) htU
    (core_pair htU (core_pair hrF (core_pair hpF (core_const [])))) hstep
    (fun w acc => ∃ remB remR remP hs, acc = pairWord remB (pairWord remR (pairWord remP hs)) ∧
      remB.length + hs.length ≤ (ftU w).length ∧ remR.length ≤ (frFlat w).length ∧ remP.length ≤ (fpFlat w).length)
    (2 * Ct + 2 * Cr + 2 * Cp + 8) D
    (fun w => ⟨ftU w, frFlat w, fpFlat w, [], rfl, by simp, le_rfl, le_rfl⟩)
    (fun w _ acc ⟨remB, remR, remP, hs, hEq, hB, hR, hP⟩ => by
      subst hEq
      have h1 : 1 ≤ (w.length + 1) ^ D := Nat.one_le_pow D _ (Nat.succ_pos _)
      have hft := le_trans (hCt w) (Nat.mul_le_mul_left Ct
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Dt (max Dr Dp))))
      have hfr := le_trans (hCr w) (Nat.mul_le_mul_left Cr (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_max_left Dr Dp) (le_max_right Dt (max Dr Dp)))))
      have hfp := le_trans (hCp w) (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_max_right Dr Dp) (le_max_right Dt (max Dr Dp)))))
      refine ⟨by rw [pairWord_length, pairWord_length, pairWord_length]; nlinarith, ?_⟩
      cases remB with
      | nil => exact ⟨[], remR, remP, hs, by simp [stepB], hB, hR, hP⟩
      | cons _ bs =>
        refine ⟨bs, dropPrefixU (frU w) remR, dropPrefixU (fpU w) remP,
          if pred w (takePrefixU (frU w) remR) (takePrefixU (fpU w) remP) then true :: hs else hs,
          by simp [stepB], ?_,
          le_trans (by rw [dropPrefixU_eq_drop]; simp) hR, le_trans (by rw [dropPrefixU_eq_drop]; simp) hP⟩
        split_ifs <;> simp only [List.length_cons] at hB ⊢ <;> omega)
  have hEqFold : ∀ (xs remB remR remP hs w : Word), xs.length = remB.length →
      sndWord (xs.foldl (fun a b => stepB b a w) (pairWord remB (pairWord remR (pairWord remP hs)))) =
      xs.foldl (fun a _ =>
        pairWord (dropPrefixU (frU w) (fstWord a))
          (pairWord (dropPrefixU (fpU w) (fstWord (sndWord a)))
            (if pred w (takePrefixU (frU w) (fstWord a)) (takePrefixU (fpU w) (fstWord (sndWord a)))
             then true :: sndWord (sndWord a) else sndWord (sndWord a))))
        (pairWord remR (pairWord remP hs)) := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ _; simp
    | cons _ tl ih =>
      intro remB remR remP hs w hlen
      cases remB with
      | nil => simp at hlen
      | cons _ bs =>
        simp only [List.foldl_cons, stepB, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        exact ih bs _ _ _ w (by simpa using hlen)
  exact (core_snd_of (core_snd_of (core_snd_of hloop))).of_eq fun w => by
    simp only [countPairBlockHits]; rw [hEqFold (ftU w) (ftU w) (frFlat w) (fpFlat w) [] w rfl]

/-- Merge a leading existential quantifier `∃ w` with an inner `InBM_Sigma2` relation. -/
private theorem exists_inBM_Sigma2_to_inBM_Sigma2 {cW kW : Nat} {Q : Word → Bool}
    (hQ : InBM_Sigma2 Q) :
    InBM_Sigma2 (fun x =>
      letI := Classical.propDecidable
      decide (∃ w : Word, w.length ≤ cW * (x.length + 1) ^ kW ∧ Q (bmTuple2 x w) = true)) := by
  rcases hQ with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  have hSim := core_bmEvaluate_eq_some_true p ct kt
  let cU : Nat := 2 * cW + c₁ * (2 + 2 * cW) ^ k₁ + 6
  let kU : Nat := max kW (max 1 kW * k₁)
  let cV : Nat := c₂ * (2 + 2 * cW) ^ k₂
  let kV : Nat := max 1 kW * k₂
  let cwB (x : Word) : Word := List.replicate (cW * (x.length + 1) ^ kW) true
  let c1B (y : Word) : Word := List.replicate (c₁ * (y.length + 1) ^ k₁) true
  let c2B (y : Word) : Word := List.replicate (c₂ * (y.length + 1) ^ k₂) true
  let V (x wu v : Word) : Bool :=
    let w := fstWord wu; let u := sndWord wu; let y := bmTuple2 x w
    let v' := takePrefixU (c2B y) v
    decide (w.length ≤ cW * (x.length + 1) ^ kW) && decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) &&
    decide (bmEvaluate p (bmTuple3 y u v') (ct * ((bmTuple3 y u v').length + 2) ^ kt) = some true)
  have hVcore : CorePolyTimeFn (fun pkt =>
      [V (fstWord pkt) (fstWord (sndWord pkt)) (sndWord (sndWord pkt))]) := by
    have hx := core_fst; have hwu := core_fst_of core_snd; have hv := core_snd_of core_snd
    have hw := core_fst_of hwu; have hu := core_snd_of hwu; have hy := core_bmTuple2_of hx hw
    have hwLe : CorePolyTimeFn (fun pkt =>
        [decide ((fstWord (fstWord (sndWord pkt))).length ≤ cW * ((fstWord pkt).length + 1) ^ kW)]) :=
      (core_lenLe_of hw (core_comp (core_polyBudget cW kW) hx)).of_eq fun _ => by simp
    have huLe : CorePolyTimeFn (fun pkt =>
        [decide ((sndWord (fstWord (sndWord pkt))).length ≤
          c₁ * ((bmTuple2 (fstWord pkt) (fstWord (fstWord (sndWord pkt)))).length + 1) ^ k₁)]) :=
      (core_lenLe_of hu (core_comp (core_polyBudget c₁ k₁) hy)).of_eq fun _ => by simp
    have hv' := core_takePrefixU_of (core_comp (core_polyBudget c₂ k₂) hy) hv
    exact (core_andW (core_andW hwLe huLe)
      (core_pred_comp hSim (core_bmTuple3_of hy hu hv'))).of_eq fun _ => rfl
  refine inBM_Sigma2_of_corePolyTimeFn (c₁ := cU) (k₁ := kU) (c₂ := cV) (k₂ := kV) hVcore fun x => ?_
  have h1x : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hxm : x.length + 1 ≤ (x.length + 1) ^ max 1 kW :=
    le_trans (by simp) (Nat.pow_le_pow_right h1x (le_max_left 1 kW))
  have hkwm : (x.length + 1) ^ kW ≤ (x.length + 1) ^ max 1 kW :=
    Nat.pow_le_pow_right h1x (le_max_right 1 kW)
  have hylen : ∀ w : Word, w.length ≤ cW * (x.length + 1) ^ kW →
      (bmTuple2 x w).length + 1 ≤ (2 + 2 * cW) * (x.length + 1) ^ max 1 kW := by
    intro w hw; rw [bmTuple2_length]
    have := le_trans hw (Nat.mul_le_mul_left cW hkwm); nlinarith
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, hQw⟩
    obtain ⟨u, hu, huv⟩ := (hp (bmTuple2 x w)).mp hQw
    refine ⟨pairWord w u, ?_, fun v _ => ?_⟩
    · have hupow : ((bmTuple2 x w).length + 1) ^ k₁ ≤ (2 + 2 * cW) ^ k₁ * (x.length + 1) ^ (max 1 kW * k₁) := by
        calc _ ≤ ((2 + 2 * cW) * (x.length + 1) ^ max 1 kW) ^ k₁ := Nat.pow_le_pow_left (hylen w hw) k₁
          _ = (2 + 2 * cW) ^ k₁ * (x.length + 1) ^ (max 1 kW * k₁) := by rw [mul_pow, ← pow_mul]
      have hu_le : u.length ≤ c₁ * (2 + 2 * cW) ^ k₁ * (x.length + 1) ^ kU := by
        calc u.length ≤ c₁ * ((2 + 2 * cW) ^ k₁ * (x.length + 1) ^ (max 1 kW * k₁)) :=
              le_trans hu (Nat.mul_le_mul_left c₁ hupow)
          _ = c₁ * (2 + 2 * cW) ^ k₁ * (x.length + 1) ^ (max 1 kW * k₁) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x (le_max_right _ _))
      have hw_le := le_trans hw (Nat.mul_le_mul_left cW
        (Nat.pow_le_pow_right h1x (le_max_left kW (max 1 kW * k₁))))
      have h2w : 2 * w.length ≤ 2 * cW * (x.length + 1) ^ kU := by linarith
      have h1U : 1 ≤ (x.length + 1) ^ kU := Nat.one_le_pow _ _ h1x
      have hEx : cU * (x.length + 1) ^ kU = 2 * cW * (x.length + 1) ^ kU +
          c₁ * (2 + 2 * cW) ^ k₁ * (x.length + 1) ^ kU + 6 * (x.length + 1) ^ kU := by dsimp only [cU]; ring
      rw [pairWord_length]; omega
    · simp only [V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw, hu⟩, huv _ (by rw [takePrefixU_eq_take]; simp [c2B])⟩
  · rintro ⟨wu, _, hwu⟩
    have h0 := hwu [] (Nat.zero_le _)
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at h0
    refine ⟨fstWord wu, h0.1.1, (hp _).mpr ⟨sndWord wu, h0.1.2, fun v hv => ?_⟩⟩
    have hvpow : ((bmTuple2 x (fstWord wu)).length + 1) ^ k₂ ≤ (2 + 2 * cW) ^ k₂ * (x.length + 1) ^ kV := by
      calc _ ≤ ((2 + 2 * cW) * (x.length + 1) ^ max 1 kW) ^ k₂ := Nat.pow_le_pow_left (hylen _ h0.1.1) k₂
        _ = (2 + 2 * cW) ^ k₂ * (x.length + 1) ^ kV := by rw [mul_pow, ← pow_mul]
    have hvle : v.length ≤ cV * (x.length + 1) ^ kV := by
      calc v.length ≤ c₂ * ((2 + 2 * cW) ^ k₂ * (x.length + 1) ^ kV) := le_trans hv (Nat.mul_le_mul_left c₂ hvpow)
        _ = _ := by dsimp only [cV]; ring
    have hvv := hwu v hvle
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hvv
    have htk : takePrefixU (c2B (bmTuple2 x (fstWord wu))) v = v := by
      rw [takePrefixU_eq_take]; dsimp only [c2B]; rw [List.length_replicate, List.take_of_length_le hv]
    rw [htk] at hvv; exact hvv.2

/-- Merge a leading universal quantifier `∀ w` with an inner `InBM_Pi2` relation. -/
private theorem forall_inBM_Pi2_to_inBM_Pi2 {cW kW : Nat} {Q : Word → Bool} (hQ : InBM_Pi2 Q) :
    InBM_Pi2 (fun x =>
      letI := Classical.propDecidable
      decide (∀ w : Word, w.length ≤ cW * (x.length + 1) ^ kW → Q (bmTuple2 x w) = true)) := by
  have hEx := exists_inBM_Sigma2_to_inBM_Sigma2 (cW := cW) (kW := kW)
    ((inBM_Sigma2_not_iff_inBM_Pi2 Q).mpr hQ)
  refine (inBM_Sigma2_not_iff_inBM_Pi2 _).mp ?_
  have hEq : (fun x : Word => !(letI := Classical.propDecidable
      decide (∀ w : Word, w.length ≤ cW * (x.length + 1) ^ kW → Q (bmTuple2 x w) = true))) =
      (fun x : Word => letI := Classical.propDecidable
        decide (∃ w : Word, w.length ≤ cW * (x.length + 1) ^ kW ∧ (!Q (bmTuple2 x w)) = true)) := by
    funext x; apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push Not
    exact exists_congr fun w => and_congr_right fun _ => by cases Q (bmTuple2 x w) <;> simp
  rwa [hEq]

/-- **Repaired Clocked Three-Round `AMA` Protocol (`ClockedStrongInnerAMA`) on `Word → Bool`:**
Arthur₁ coins `r₁`, Merlin proof `π`, Arthur₂ coins `r₂`, checked by a concrete clocked
`BinaryMachine.Program` `verProg` on `bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)`. -/
structure ClockedStrongInnerAMA (L : Word → Bool) where
  -- Arthur₁ coin polynomial coefficient.
  r1C : Nat
  -- Arthur₁ coin polynomial degree.
  r1K : Nat
  -- Merlin proof polynomial coefficient.
  pC : Nat
  -- Merlin proof polynomial degree.
  pK : Nat
  -- Arthur₂ coin polynomial coefficient.
  r2C : Nat
  -- Arthur₂ coin polynomial degree.
  r2K : Nat
  -- Verifier transition clock coefficient.
  tC : Nat
  -- Verifier transition clock degree.
  tK : Nat
  -- Concrete clocked `BinaryMachine.Program` verifier.
  verProg : PNP.BinaryMachine.Program
  -- Completeness: on `≥ 7/8` of `r₁`, some `π` gives `≥ 7/8` acceptance over `r₂`.
  complete : ∀ x : Word, L x = true →
    let r1L := r1C * (x.length + 1) ^ r1K
    let pL := pC * (x.length + 1) ^ pK
    let r2L := r2C * (x.length + 1) ^ r2K
    let goodR1 := Finset.univ.filter fun r₁ : BWord r1L =>
      ∃ π : BWord pL, (7 / 8 : ℚ) ≤
        ((Finset.univ.filter fun r₂ : BWord r2L =>
          let pkt := bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)
          bmEvaluate verProg pkt (tC * (pkt.length + 2) ^ tK) = some true).card : ℚ) / (2 ^ r2L : ℚ)
    (7 / 8 : ℚ) ≤ (goodR1.card : ℚ) / (2 ^ r1L : ℚ)
  -- Soundness: on `≤ 1/8` of `r₁`, any `π` exceeds `1/8` acceptance over `r₂`.
  sound : ∀ x : Word, L x = false →
    let r1L := r1C * (x.length + 1) ^ r1K
    let pL := pC * (x.length + 1) ^ pK
    let r2L := r2C * (x.length + 1) ^ r2K
    let badR1 := Finset.univ.filter fun r₁ : BWord r1L =>
      ∃ π : BWord pL, (1 / 8 : ℚ) <
        ((Finset.univ.filter fun r₂ : BWord r2L =>
          let pkt := bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)
          bmEvaluate verProg pkt (tC * (pkt.length + 2) ^ tK) = some true).card : ℚ) / (2 ^ r2L : ℚ)
    (badR1.card : ℚ) / (2 ^ r1L : ℚ) ≤ 1 / 8

/-- **Machine-Compiled Babai–Moran Round Reduction (`clocked_strongInnerAMA_to_inClockedAM`):**
Every language with a `ClockedStrongInnerAMA` lies in `InClockedAM`, with the majority-of-`t`
(`t = 3 * pLen x + 6`) inner verifier compiled to a `BinaryMachine.Program` via `CorePolyTimeFn`. -/
theorem clocked_strongInnerAMA_to_inClockedAM {L : Word → Bool}
    (M : ClockedStrongInnerAMA L) : InClockedAM L := by
  let r1L (x : Word) := M.r1C * (x.length + 1) ^ M.r1K
  let pL (x : Word) := M.pC * (x.length + 1) ^ M.pK
  let r2L (x : Word) := M.r2C * (x.length + 1) ^ M.r2K
  let t (x : Word) := 3 * pL x + 6
  let rC' := M.r1C + (3 * M.pC + 6) * M.r2C
  let rK' := max M.r1K (M.pK + M.r2K)
  have hrLe : ∀ x : Word, r1L x + t x * r2L x ≤ rC' * (x.length + 1) ^ rK' := by
    intro x
    have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have htLe : t x ≤ (3 * M.pC + 6) * (x.length + 1) ^ M.pK := by
      have : 1 ≤ (x.length + 1) ^ M.pK := Nat.one_le_pow _ _ h1
      dsimp only [t, pL]; nlinarith
    have htr : t x * r2L x ≤ (3 * M.pC + 6) * M.r2C * (x.length + 1) ^ rK' := by
      calc t x * r2L x ≤ (3 * M.pC + 6) * (x.length + 1) ^ M.pK * (M.r2C * (x.length + 1) ^ M.r2K) :=
            Nat.mul_le_mul_right _ htLe
        _ = (3 * M.pC + 6) * M.r2C * (x.length + 1) ^ (M.pK + M.r2K) := by rw [pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right _ _))
    have hr1 : r1L x ≤ M.r1C * (x.length + 1) ^ rK' :=
      Nat.mul_le_mul_left M.r1C (Nat.pow_le_pow_right h1 (le_max_left M.r1K (M.pK + M.r2K)))
    have hEx : rC' * (x.length + 1) ^ rK' = M.r1C * (x.length + 1) ^ rK' +
        (3 * M.pC + 6) * M.r2C * (x.length + 1) ^ rK' := by dsimp only [rC']; ring
    omega
  let evalInner (x r1 π r2 : Word) : Bool :=
    let pkt := bmTuple4 x r1 π r2
    decide (bmEvaluate M.verProg pkt (M.tC * (pkt.length + 2) ^ M.tK) = some true)
  let r1U (x : Word) := List.replicate (r1L x) true
  let r2U (x : Word) := List.replicate (r2L x) true
  let tU (x : Word) := List.replicate (t x) true
  let Vmaj (pkt : Word) : Bool :=
    let x := fstWord pkt; let rAll := fstWord (sndWord pkt); let π := sndWord (sndWord pkt)
    let r1 := takePrefixU (r1U x) rAll; let r2Flat := dropPrefixU (r1U x) rAll
    let hits := countPairBlockHits (tU x) (r2U x) [] (fun r2 _ => evalInner x r1 π r2) r2Flat []
    decide (t x ≤ 2 * hits.length)
  have hVmajCore : CorePolyTimeFn (fun pkt => [Vmaj pkt]) := by
    have hx := core_fst; have hrAll := core_fst_of core_snd
    have hr1U := core_comp (core_polyBudget M.r1C M.r1K) hx
    have hr2U := core_comp (core_polyBudget M.r2C M.r2K) hx
    have htU : CorePolyTimeFn (fun pkt => tU (fstWord pkt)) := by
      have hp := core_comp (core_polyBudget M.pC M.pK) hx
      exact (core_append (core_append hp (core_append hp hp))
        (core_const (List.replicate 6 true))).of_eq fun pkt => by
        simp only [tU, t, pL, ← List.replicate_add]; congr 1; ring
    have hSim := core_bmEvaluate_eq_some_true M.verProg M.tC M.tK
    let predMaj : Word → Word → Word → Bool := fun pkt r2 _ =>
      evalInner (fstWord pkt) (takePrefixU (r1U (fstWord pkt)) (fstWord (sndWord pkt)))
        (sndWord (sndWord pkt)) r2
    have hPred : CorePolyTimeFn (fun z => [predMaj (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
      have hzp := core_fst; have hzr2 := core_fst_of core_snd
      have hpkt4 := (core_pair (core_fst_of hzp)
        (core_pair (core_takePrefixU_of (core_comp hr1U hzp) (core_fst_of (core_snd_of hzp)))
          (core_pair (core_snd_of (core_snd_of hzp)) hzr2))).of_eq fun _ => (bmTuple4_eq_pairWord _ _ _ _).symm
      exact core_pred_comp hSim hpkt4
    have hHits := core_countPairBlockHits_of predMaj htU hr2U (core_const [])
      (core_dropPrefixU_of hr1U hrAll) (core_const []) hPred
    exact (core_lenLe_of htU (core_append hHits hHits)).of_eq fun pkt => by
      simp [Vmaj, predMaj, tU, r1U, r2U, r1L, r2L, two_mul]
  obtain ⟨pMaj, ctMaj, ktMaj, hpMaj⟩ := inBM_P_of_corePolyTimeFn hVmajCore
  refine ⟨{
    rC := rC', rK := rK', pC := M.pC, pK := M.pK, tC := ctMaj, tK := ktMaj
    verProg := pMaj, c := 3 / 4, s := 1 / 4
    complete := fun x hLx => ?_, sound := fun x hLx => ?_
  }, le_rfl, le_rfl⟩
  all_goals
    classical
    set R := rC' * (x.length + 1) ^ rK'
    set R0 := r1L x + t x * r2L x
    have hRle : R0 ≤ R := hrLe x
    let ePad := bwordSplitPadEquiv hRle
    let e12 := bwordSplitPadEquiv (Nat.le_add_right (r1L x) (t x * r2L x))
    let eBlk := bwordSplitBlocksEquiv (t x) (r2L x)
    let split12 (z : BWord R0) : BWord (r1L x) × (Fin (t x) → BWord (r2L x)) :=
      ((e12 z).1, eBlk (fun i => (e12 z).2 ⟨i.val, by omega⟩))
    have hsplit12_bij : Function.Bijective split12 := by
      let eSub : BWord (R0 - r1L x) ≃ BWord (t x * r2L x) :=
        Equiv.cast (congrArg BWord (Nat.add_sub_cancel_left _ _))
      have hSubEq : ∀ w : BWord (R0 - r1L x), eSub w = fun i => w ⟨i.val, by omega⟩ := by
        intro w; funext i; exact equiv_cast_bword_apply (Nat.add_sub_cancel_left _ _) w i
      have heq : split12 = (Prod.map id (eSub.trans eBlk)) ∘ e12 := by
        funext z; apply Prod.ext
        · rfl
        · dsimp only [split12, Function.comp, Prod.map, Equiv.trans_apply]; rw [hSubEq]
      rw [heq]
      exact (Function.Bijective.prodMap Function.bijective_id (eSub.trans eBlk).bijective).comp e12.bijective
    let e12Full := Equiv.ofBijective split12 hsplit12_bij
    let accPair (p : BWord (r1L x) × (Fin (t x) → BWord (r2L x))) : Prop :=
      ∃ π : BWord (pL x), t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
        evalInner x (List.ofFn p.1) (List.ofFn π) (List.ofFn (p.2 j)) = true).card
    have hMajEq : ∀ (r : BWord R),
        (∃ π : BWord (pL x),
          let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
          bmEvaluate pMaj pkt (ctMaj * (pkt.length + 2) ^ ktMaj) = some true) ↔
        accPair (e12Full (ePad r).1) := by
      intro r
      refine exists_congr fun π => ?_
      dsimp only
      rw [hpMaj, Option.some.injEq]
      simp only [Vmaj, bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
      have hrOf : List.ofFn r = List.ofFn (e12Full (ePad r).1).1 ++
          ((List.ofFn fun j => List.ofFn ((e12Full (ePad r).1).2 j)).flatten ++ List.ofFn (ePad r).2) := by
        rw [ofFn_bwordSplitPadEquiv hRle r, ofFn_bwordSplitPadEquiv (Nat.le_add_right _ _) (ePad r).1,
          List.append_assoc, ofFn_bwordSplitBlocksEquiv]
        refine congrArg (List.ofFn (e12 (ePad r).1).1 ++ ·) (congrArg (· ++ List.ofFn (ePad r).2) ?_)
        apply List.ext_getElem (by simp [R0])
        intro i hi1 hi2
        simp only [List.getElem_ofFn, e12Full, Equiv.ofBijective_apply, split12]
        have hEq := congrFun
          (Equiv.symm_apply_apply eBlk (fun j => (e12 (ePad r).1).2 ⟨j.val, by omega⟩))
          ⟨i, by rw [List.length_ofFn] at hi2; exact hi2⟩
        exact hEq.symm
      have htk : takePrefixU (r1U x) (List.ofFn r) = List.ofFn (e12Full (ePad r).1).1 := by
        rw [hrOf, takePrefixU_eq_take, show (r1U x).length = r1L x by simp [r1U], List.take_left' (by simp)]
      have hdr : dropPrefixU (r1U x) (List.ofFn r) =
          (List.ofFn fun j => List.ofFn ((e12Full (ePad r).1).2 j)).flatten ++ List.ofFn (ePad r).2 := by
        rw [hrOf, dropPrefixU_eq_drop, show (r1U x).length = r1L x by simp [r1U], List.drop_left' (by simp)]
      rw [htk, hdr]
      have hcnt := countPairBlockHits_spec (fun r2 _ => evalInner x (List.ofFn (e12Full (ePad r).1).1) (List.ofFn π) r2)
        (e12Full (ePad r).1).2 (fun _ => Fin.elim0) (List.ofFn (ePad r).2) []
      have hnil : ((List.ofFn fun _ : Fin (t x) => List.ofFn (Fin.elim0 : BWord 0)).flatten ++ []) = [] := by
        simp
      rw [hnil, show List.replicate 0 true = [] from rfl] at hcnt
      dsimp only [tU, r2U]; rw [hcnt]
    have hFracEq :
        ((Finset.univ.filter fun r : BWord R =>
          ∃ π : BWord (pL x), let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
            bmEvaluate pMaj pkt (ctMaj * (pkt.length + 2) ^ ktMaj) = some true).card : ℚ) / (2 ^ R : ℚ) =
        ((Finset.univ.filter accPair).card : ℚ) / ((2 ^ r1L x : ℚ) * (2 ^ r2L x : ℚ) ^ (t x)) := by
      have h1 : (Finset.univ.filter fun r : BWord R =>
            ∃ π : BWord (pL x), let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
              bmEvaluate pMaj pkt (ctMaj * (pkt.length + 2) ^ ktMaj) = some true) =
          (Finset.univ.filter fun r : BWord R => accPair (e12Full (ePad r).1)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hMajEq r
      rw [h1, bword_pad_frac_eq hRle (fun z => accPair (e12Full z))]
      have hbij : (Finset.univ.filter fun z : BWord R0 => accPair (e12Full z)).card =
          (Finset.univ.filter accPair).card :=
        Finset.card_bij (fun z _ => e12Full z) (fun _ hz => by simpa using hz)
          (fun _ _ _ _ h => e12Full.injective h)
          (fun p hp => ⟨e12Full.symm p, by simpa using hp, e12Full.apply_symm_apply p⟩)
      have hpow : (2 ^ R0 : ℚ) = (2 ^ r1L x : ℚ) * (2 ^ r2L x : ℚ) ^ (t x) := by
        have : 2 ^ R0 = 2 ^ r1L x * (2 ^ r2L x) ^ (t x) := by
          dsimp only [R0]; rw [← pow_mul, Nat.mul_comm (r2L x) (t x), ← pow_add]
        exact_mod_cast this
      rw [hbij, hpow]
    dsimp only; rw [hFracEq]
    have hPow11 : (11 / 16 : ℚ) ^ (t x) * (2 ^ pL x : ℚ) ≤ 1 / 8 := by
      have h3 : (11 / 16 : ℚ) ^ 3 * 2 ≤ 1 := by norm_num
      have h6 : (11 / 16 : ℚ) ^ 6 ≤ 1 / 8 := by norm_num
      have hmul : ((11 / 16 : ℚ) ^ 3 * 2) ^ pL x ≤ 1 := by
        calc _ ≤ (1 : ℚ) ^ pL x := pow_le_pow_left₀ (by positivity) h3 _
          _ = 1 := one_pow _
      rw [mul_pow, ← pow_mul] at hmul
      calc _ = (11 / 16 : ℚ) ^ 6 * ((11 / 16 : ℚ) ^ (3 * pL x) * (2 : ℚ) ^ pL x) := by
            dsimp only [t]; rw [pow_add]; ring
        _ ≤ (1 / 8 : ℚ) * 1 := mul_le_mul h6 hmul (by positivity) (by positivity)
        _ = 1 / 8 := mul_one _
    have hcardSplit : (Finset.univ.filter accPair).card =
        ∑ r₁ : BWord (r1L x),
          (Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  · have hGood := M.complete x hLx
    let goodR1 := Finset.univ.filter fun r₁ : BWord (r1L x) =>
      ∃ π : BWord (pL x), (7 / 8 : ℚ) ≤
        ((Finset.univ.filter fun r₂ : BWord (r2L x) =>
          evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂) = true).card : ℚ) / (2 ^ r2L x : ℚ)
    have hGoodEq : goodR1 = Finset.univ.filter (fun r₁ : BWord (r1L x) =>
        ∃ π : BWord (pL x), (7 / 8 : ℚ) ≤
          ((Finset.univ.filter fun r₂ : BWord (r2L x) =>
            let pkt := bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)
            bmEvaluate M.verProg pkt (M.tC * (pkt.length + 2) ^ M.tK) = some true).card : ℚ) / (2 ^ r2L x : ℚ)) := by
      ext r₁; simp only [goodR1, Finset.mem_filter, Finset.mem_univ, true_and]
      refine exists_congr fun π => ?_
      have hF : (Finset.univ.filter fun r₂ : BWord (r2L x) =>
          evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂) = true) =
        (Finset.univ.filter fun r₂ : BWord (r2L x) =>
          let pkt := bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)
          bmEvaluate M.verProg pkt (M.tC * (pkt.length + 2) ^ M.tK) = some true) := by
        ext r₂; simp [evalInner]
      rw [hF]
    have hEach : ∀ r₁ ∈ goodR1, (7 / 8 : ℚ) * (2 ^ r2L x : ℚ) ^ (t x) ≤
        ((Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)).card : ℚ) := by
      intro r₁ hr₁; obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hr₁).2
      let pNeg (r₂ : BWord (r2L x)) : Bool := !(evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂))
      have hNegFrac : ((Finset.univ.filter fun r₂ => pNeg r₂ = true).card : ℚ) / (2 ^ r2L x : ℚ) ≤ 1 / 8 := by
        have hsum := card_filter_not_bool
          (fun r₂ : BWord (r2L x) => evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂))
        rw [PNP.AvoidDualGoldwasserSipserAMCore.bword_card] at hsum
        have hq := congrArg (Nat.cast (R := ℚ)) hsum; push_cast at hq
        have hpos : (0 : ℚ) < (2 ^ r2L x : ℚ) := by positivity
        rw [div_le_iff₀ hpos]; rw [le_div_iff₀ hpos] at hπ; linarith
      have hCh := chernoff_majority_general_le pNeg (by norm_num : (0 : ℚ) ≤ 1 / 8) hNegFrac (t x)
      have h11 : ((1 + 3 * (1 / 8 : ℚ)) / 2) ^ (t x) ≤ 1 / 8 := by
        rw [show (1 + 3 * (1 / 8 : ℚ)) / 2 = 11 / 16 by norm_num]
        have h1p : (1 : ℚ) ≤ (2 ^ pL x : ℚ) := by exact_mod_cast Nat.one_le_two_pow
        nlinarith [show (0 : ℚ) ≤ (11 / 16 : ℚ) ^ (t x) by positivity]
      have hFail : ((Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => ¬ accPair (r₁, r₂s)).card : ℚ) /
          ((2 ^ r2L x : ℚ) ^ (t x)) ≤ 1 / 8 := by
        refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (hCh.trans h11)
        exact_mod_cast Finset.card_le_card fun r₂s hr₂s => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₂s ⊢
          have hnot : ¬ (t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
              evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn (r₂s j)) = true).card) := fun h => hr₂s ⟨π, h⟩
          have hsum := card_filter_not_bool
            (fun j : Fin (t x) => evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn (r₂s j)))
          rw [Fintype.card_fin] at hsum; dsimp only [pNeg]; omega
      have htot := congrArg (Nat.cast (R := ℚ))
        (card_filter_add_not (fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)))
      simp only [Nat.cast_add, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at htot
      have hpos : (0 : ℚ) < (2 ^ r2L x : ℚ) ^ (t x) := by positivity
      rw [div_le_iff₀ hpos] at hFail; linarith
    rw [hcardSplit, Nat.cast_sum]
    have hSum := le_trans (Finset.sum_le_sum hEach) (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul] at hSum
    have hG : (7 / 8 : ℚ) * (2 ^ r1L x : ℚ) ≤ (goodR1.card : ℚ) := by
      rw [hGoodEq]; exact (le_div_iff₀ (by positivity : (0 : ℚ) < (2 ^ r1L x : ℚ))).mp hGood
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 ^ r1L x : ℚ) * (2 ^ r2L x : ℚ) ^ (t x))]
    nlinarith [show (0 : ℚ) ≤ (2 ^ r2L x : ℚ) ^ (t x) by positivity]
  · have hBad := M.sound x hLx
    let badR1 := Finset.univ.filter fun r₁ : BWord (r1L x) =>
      ∃ π : BWord (pL x), (1 / 8 : ℚ) <
        ((Finset.univ.filter fun r₂ : BWord (r2L x) =>
          evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂) = true).card : ℚ) / (2 ^ r2L x : ℚ)
    have hBadEq : badR1 = Finset.univ.filter (fun r₁ : BWord (r1L x) =>
        ∃ π : BWord (pL x), (1 / 8 : ℚ) <
          ((Finset.univ.filter fun r₂ : BWord (r2L x) =>
            let pkt := bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)
            bmEvaluate M.verProg pkt (M.tC * (pkt.length + 2) ^ M.tK) = some true).card : ℚ) / (2 ^ r2L x : ℚ)) := by
      ext r₁; simp only [badR1, Finset.mem_filter, Finset.mem_univ, true_and]
      refine exists_congr fun π => ?_
      have hF : (Finset.univ.filter fun r₂ : BWord (r2L x) =>
          evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂) = true) =
        (Finset.univ.filter fun r₂ : BWord (r2L x) =>
          let pkt := bmTuple4 x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂)
          bmEvaluate M.verProg pkt (M.tC * (pkt.length + 2) ^ M.tK) = some true) := by
        ext r₂; simp [evalInner]
      rw [hF]
    rw [hcardSplit, Nat.cast_sum, ← Finset.sum_add_sum_compl badR1]
    have hBadSum : (∑ r₁ ∈ badR1, ((Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) =>
          accPair (r₁, r₂s)).card : ℚ)) ≤ (badR1.card : ℚ) * (2 ^ r2L x : ℚ) ^ (t x) := by
      calc _ ≤ ∑ _r₁ ∈ badR1, (2 ^ r2L x : ℚ) ^ (t x) := Finset.sum_le_sum fun r₁ _ => by
            have hle : (Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)).card ≤
                (2 ^ r2L x) ^ (t x) := by
              simpa [Fintype.card_fun, PNP.AvoidDualGoldwasserSipserAMCore.bword_card, Fintype.card_fin]
                using Finset.card_filter_le (Finset.univ : Finset (Fin (t x) → BWord (r2L x)))
                  (fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s))
            exact_mod_cast hle
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hGoodSum : (∑ r₁ ∈ badR1ᶜ, ((Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) =>
          accPair (r₁, r₂s)).card : ℚ)) ≤ (badR1ᶜ.card : ℚ) * ((1 / 8 : ℚ) * (2 ^ r2L x : ℚ) ^ (t x)) := by
      calc _ ≤ ∑ _r₁ ∈ badR1ᶜ, ((1 / 8 : ℚ) * (2 ^ r2L x : ℚ) ^ (t x)) := Finset.sum_le_sum fun r₁ hr₁ => by
            have hnotBad : ∀ π : BWord (pL x),
                ((Finset.univ.filter fun r₂ : BWord (r2L x) =>
                  evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂) = true).card : ℚ) /
                (2 ^ r2L x : ℚ) ≤ 1 / 8 := by
              intro π; by_contra hgt
              exact (Finset.mem_compl.mp hr₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, lt_of_not_ge hgt⟩)
            have hUnion : (Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)).card ≤
                ∑ π : BWord (pL x), (Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) =>
                  t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                    evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn (r₂s j)) = true).card).card := by
              refine le_trans (Finset.card_le_card fun r₂s hr₂s => ?_) Finset.card_biUnion_le
              rcases (Finset.mem_filter.mp hr₂s).2 with ⟨π, hπ⟩
              exact Finset.mem_biUnion.mpr ⟨π, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩⟩
            have hUQ : ((Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)).card : ℚ) ≤
                (2 ^ pL x : ℚ) * ((11 / 16 : ℚ) ^ (t x) * (2 ^ r2L x : ℚ) ^ (t x)) := by
              have hUnionQ : ((Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) => accPair (r₁, r₂s)).card : ℚ) ≤
                  ((∑ π : BWord (pL x), (Finset.univ.filter fun r₂s : Fin (t x) → BWord (r2L x) =>
                    t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                      evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn (r₂s j)) = true).card).card : Nat) : ℚ) :=
                Nat.cast_le.mpr hUnion
              refine le_trans hUnionQ ?_
              rw [Nat.cast_sum]
              calc _ ≤ ∑ _π : BWord (pL x), ((11 / 16 : ℚ) ^ (t x) * (2 ^ r2L x : ℚ) ^ (t x)) :=
                    Finset.sum_le_sum fun π _ => by
                      have hCh := chernoff_majority_general_le
                        (fun r₂ : BWord (r2L x) => evalInner x (List.ofFn r₁) (List.ofFn π) (List.ofFn r₂))
                        (by norm_num : (0 : ℚ) ≤ 1 / 8) (hnotBad π) (t x)
                      rw [show (1 + 3 * (1 / 8 : ℚ)) / 2 = 11 / 16 by norm_num] at hCh
                      exact (div_le_iff₀ (by positivity : (0 : ℚ) < (2 ^ r2L x : ℚ) ^ (t x))).mp hCh
                _ = _ := by
                  rw [Finset.sum_const, Finset.card_univ,
                    PNP.AvoidDualGoldwasserSipserAMCore.bword_card, nsmul_eq_mul]; simp
            calc _ ≤ ((11 / 16 : ℚ) ^ (t x) * (2 ^ pL x : ℚ)) * (2 ^ r2L x : ℚ) ^ (t x) := by linarith
              _ ≤ (1 / 8 : ℚ) * (2 ^ r2L x : ℚ) ^ (t x) := mul_le_mul_of_nonneg_right hPow11 (by positivity)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hBc : (badR1ᶜ.card : ℚ) ≤ (2 ^ r1L x : ℚ) := by
      exact_mod_cast (by simpa [PNP.AvoidDualGoldwasserSipserAMCore.bword_card] using Finset.card_le_univ badR1ᶜ)
    have hB1 : (badR1.card : ℚ) ≤ (1 / 8 : ℚ) * (2 ^ r1L x : ℚ) := by
      rw [hBadEq]; exact (div_le_iff₀ (by positivity : (0 : ℚ) < (2 ^ r1L x : ℚ))).mp hBad
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 ^ r1L x : ℚ) * (2 ^ r2L x : ℚ) ^ (t x))]
    nlinarith [show (0 : ℚ) ≤ (2 ^ r2L x : ℚ) ^ (t x) by positivity]

/-- **Repaired Clocked `1`-Query `AVOID` Reduction (`ClockedOneQueryAvoidRed`) on `Word → Bool`:**
Carries genuine `BMPolyTimeFn` witnesses for both the stretching circuit evaluator `circEval(x, w)`
and the deterministic post-processor `dec(x, y)`. -/
structure ClockedOneQueryAvoidRed (L : Word → Bool) where
  -- Input-length polynomial coefficient for the stretching generator on input `x`.
  inC : Nat
  -- Input-length polynomial degree.
  inK : Nat
  -- Stretching circuit evaluator `circEval x w` (`inLen → inLen + 1`).
  circEval : Word → Word → Word
  -- Physical `BMPolyTimeFn` witness for evaluating the stretching circuit.
  circEval_poly : BMPolyTimeFn (fun pkt => circEval (fstWord pkt) (sndWord pkt))
  -- Exact `1`-bit stretch length guarantee.
  circEval_len : ∀ (x : Word) (w : BWord (inC * (x.length + 1) ^ inK)),
    (circEval x (List.ofFn w)).length = inC * (x.length + 1) ^ inK + 1
  -- Deterministic post-processing decision `dec x y`.
  dec : Word → Word → Bool
  -- Physical `BMPolyTimeFn` witness for `dec`.
  dec_poly : BMPolyTimeFn (fun pkt => [dec (fstWord pkt) (sndWord pkt)])
  -- Correctness on every `AVOID` witness `y` outside `Im(circEval x)`.
  correct : ∀ (x : Word) (y : BWord (inC * (x.length + 1) ^ inK + 1)),
    (∀ w : BWord (inC * (x.length + 1) ^ inK), circEval x (List.ofFn w) ≠ List.ofFn y) →
    dec x (List.ofFn y) = L x

/-- **Machine-Compiled `1`-Query `AVOID ∈ ClockedAM ∩ ClockedCoAM`
(`clocked_oneQuery_avoid_in_am_inter_coam`):**
Every `L` with a `ClockedOneQueryAvoidRed` lies in `InClockedAMWith 1 ((1/2)^k)` for every `k`,
hence `InClockedAM L ∧ InClockedCoAM L`, backed by a compiled `BinaryMachine.Program`. -/
theorem clocked_oneQuery_avoid_in_am_inter_coam {L : Word → Bool}
    (R : ClockedOneQueryAvoidRed L) :
    (∀ k : Nat, InClockedAMWith 1 ((1 / 2 : ℚ) ^ k) L) ∧ InClockedAM L ∧ InClockedCoAM L := by
  have hBuild : ∀ (L' : Word → Bool) (R' : ClockedOneQueryAvoidRed L') (k : Nat),
      InClockedAMWith 1 ((1 / 2 : ℚ) ^ k) L' := by
    intro L' R' k
    let inL (x : Word) := R'.inC * (x.length + 1) ^ R'.inK
    let outL (x : Word) := inL x + 1
    let rC' := k * (R'.inC + 1); let pC' := k * R'.inC
    let inU (x : Word) := List.replicate (inL x) true
    let outU (x : Word) := List.replicate (outL x) true
    have hCircCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R'.circEval_poly
    have hDecCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R'.dec_poly
    let Vcov (pkt : Word) : Bool :=
      let x := fstWord pkt; let rAll := fstWord (sndWord pkt); let pAll := sndWord (sndWord pkt)
      let hits := countPairBlockHits (List.replicate k true) (outU x) (inU x)
        (fun y w => R'.dec x y || (R'.circEval x w == y)) rAll pAll
      decide (k ≤ hits.length)
    have hVcovCore : CorePolyTimeFn (fun pkt => [Vcov pkt]) := by
      have hx := core_fst; have hinU := core_comp (core_polyBudget R'.inC R'.inK) hx
      let predCov : Word → Word → Word → Bool := fun pkt y w =>
        R'.dec (fstWord pkt) y || (R'.circEval (fstWord pkt) w == y)
      have hDecApp : CorePolyTimeFn (fun z => [R'.dec (fstWord (fstWord z)) (fstWord (sndWord z))]) :=
        (core_comp hDecCore (core_pair (core_fst_of core_fst) (core_fst_of core_snd))).of_eq fun _ => by
          simp
      have hCircApp : CorePolyTimeFn (fun z => R'.circEval (fstWord (fstWord z)) (sndWord (sndWord z))) :=
        (core_comp hCircCore (core_pair (core_fst_of core_fst) (core_snd_of core_snd))).of_eq fun _ => by
          simp
      have hPred : CorePolyTimeFn (fun z => [predCov (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) :=
        core_orW hDecApp (core_eq hCircApp (core_fst_of core_snd))
      have hHits := core_countPairBlockHits_of predCov (core_const (List.replicate k true))
        (core_consBit_of hinU true) hinU (core_fst_of core_snd) (core_snd_of core_snd) hPred
      exact (core_lenLe_of (core_const (List.replicate k true)) hHits).of_eq fun pkt => by
        simp [Vcov, predCov, outU, outL, inU, inL, List.replicate_succ]
    obtain ⟨pCov, ctCov, ktCov, hpCov⟩ := inBM_P_of_corePolyTimeFn hVcovCore
    refine ⟨{
      rC := rC', rK := R'.inK, pC := pC', pK := R'.inK, tC := ctCov, tK := ktCov
      verProg := pCov, c := 1, s := (1 / 2 : ℚ) ^ k
      complete := fun x hLx => ?_, sound := fun x hLx => ?_
    }, le_rfl, le_rfl⟩
    all_goals
      classical
      set Rtot := rC' * (x.length + 1) ^ R'.inK
      have hRle : k * outL x ≤ Rtot := by
        have h1 : 1 ≤ (x.length + 1) ^ R'.inK := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp only [Rtot, rC', outL, inL]; nlinarith
      have hpEq : pC' * (x.length + 1) ^ R'.inK = k * inL x := by dsimp only [pC', inL]; ring
      let ePad := bwordSplitPadEquiv hRle
      let eY := bwordSplitBlocksEquiv k (outL x)
      let eW : BWord (pC' * (x.length + 1) ^ R'.inK) ≃ (Fin k → BWord (inL x)) :=
        (Equiv.cast (congrArg BWord hpEq)).trans (bwordSplitBlocksEquiv k (inL x))
      have hVcov_iff : ∀ (r : BWord Rtot) (π : BWord (pC' * (x.length + 1) ^ R'.inK)),
          (let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
           bmEvaluate pCov pkt (ctCov * (pkt.length + 2) ^ ktCov) = some true) ↔
          ∀ j : Fin k, R'.dec x (List.ofFn (eY (ePad r).1 j)) = true ∨
            R'.circEval x (List.ofFn (eW π j)) = List.ofFn (eY (ePad r).1 j) := by
        intro r π
        dsimp only
        rw [hpCov, Option.some.injEq]
        simp only [Vcov, bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
        have hrOf : List.ofFn r = (List.ofFn fun j => List.ofFn (eY (ePad r).1 j)).flatten ++ List.ofFn (ePad r).2 := by
          rw [ofFn_bwordSplitPadEquiv hRle r, ofFn_bwordSplitBlocksEquiv, Equiv.symm_apply_apply]
        have hpOf : List.ofFn π = (List.ofFn fun j => List.ofFn (eW π j)).flatten ++ [] := by
          rw [List.append_nil, ofFn_bwordSplitBlocksEquiv]
          apply List.ext_getElem (by simp [hpEq])
          intro i hi1 hi2
          simp only [List.getElem_ofFn, eW, Equiv.trans_apply, Equiv.symm_apply_apply]
          exact (equiv_cast_bword_apply hpEq π ⟨i, by rw [List.length_ofFn] at hi2; exact hi2⟩).symm
        rw [hrOf, hpOf]
        have hcnt := countPairBlockHits_spec (fun y w => R'.dec x y || (R'.circEval x w == y))
          (eY (ePad r).1) (eW π) (List.ofFn (ePad r).2) []
        dsimp only [outU, inU]; rw [hcnt]
        constructor
        · intro hge j
          have hall : (Finset.univ.filter fun j : Fin k =>
              (R'.dec x (List.ofFn (eY (ePad r).1 j)) ||
                (R'.circEval x (List.ofFn (eW π j)) == List.ofFn (eY (ePad r).1 j))) = true) = Finset.univ := by
            refine Finset.eq_univ_of_card _ (le_antisymm ?_ (by simpa [Fintype.card_fin] using hge))
            have hle := Finset.card_filter_le (Finset.univ : Finset (Fin k))
              (fun j : Fin k => (R'.dec x (List.ofFn (eY (ePad r).1 j)) ||
                (R'.circEval x (List.ofFn (eW π j)) == List.ofFn (eY (ePad r).1 j))) = true)
            simpa [Fintype.card_fin] using hle
          have hj : j ∈ _ := hall ▸ Finset.mem_univ j
          simpa [Bool.or_eq_true, beq_iff_eq] using (Finset.mem_filter.mp hj).2
        · intro hall
          have hsub : (Finset.univ.filter fun j : Fin k =>
              (R'.dec x (List.ofFn (eY (ePad r).1 j)) ||
                (R'.circEval x (List.ofFn (eW π j)) == List.ofFn (eY (ePad r).1 j))) = true) = Finset.univ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              Bool.or_eq_true, beq_iff_eq]; exact hall j
          rw [hsub, Finset.card_univ, Fintype.card_fin]
    · have hall : (Finset.univ.filter fun r : BWord Rtot =>
          ∃ π : BWord (pC' * (x.length + 1) ^ R'.inK),
            let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
            bmEvaluate pCov pkt (ctCov * (pkt.length + 2) ^ ktCov) = some true) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hEach : ∀ j : Fin k, ∃ w : BWord (inL x),
            R'.dec x (List.ofFn (eY (ePad r).1 j)) = true ∨
            R'.circEval x (List.ofFn w) = List.ofFn (eY (ePad r).1 j) := by
          intro j
          by_cases hhit : ∃ w : BWord (inL x), R'.circEval x (List.ofFn w) = List.ofFn (eY (ePad r).1 j)
          · rcases hhit with ⟨w, hw⟩; exact ⟨w, Or.inr hw⟩
          · push Not at hhit
            exact ⟨fun _ => false, Or.inl (by rw [R'.correct x (eY (ePad r).1 j) hhit, hLx])⟩
        choose ws hws using hEach
        exact ⟨eW.symm ws, (hVcov_iff r (eW.symm ws)).mpr (by simpa using hws)⟩
      dsimp only
      rw [hall, Finset.card_univ, PNP.AvoidDualGoldwasserSipserAMCore.bword_card,
        Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    · let imSet : Finset (BWord (outL x)) :=
        Finset.univ.filter fun y => ∃ w : BWord (inL x), R'.circEval x (List.ofFn w) = List.ofFn y
      have hImCard : 2 * imSet.card ≤ 2 ^ outL x := by
        let toY (w : BWord (inL x)) : BWord (outL x) := fun i =>
          let out := R'.circEval x (List.ofFn w)
          out[i.val]'(by rw [R'.circEval_len x w]; exact i.isLt)
        have hsub : imSet ⊆ Finset.univ.image toY := fun y hy => by
          rcases (Finset.mem_filter.mp hy).2 with ⟨w, hw⟩
          refine Finset.mem_image.mpr ⟨w, Finset.mem_univ _, funext fun i => ?_⟩
          have hi := congrArg (fun l : Word => l[i.val]?) hw
          have hlen : i.val < (R'.circEval x (List.ofFn w)).length := by
            rw [R'.circEval_len x w]; exact i.isLt
          rw [List.getElem?_eq_getElem hlen, List.getElem?_ofFn] at hi
          simp only [i.isLt, ↓reduceDIte, Option.some.injEq] at hi
          exact hi
        have hle : imSet.card ≤ 2 ^ inL x := le_trans (Finset.card_le_card hsub)
          (le_trans Finset.card_image_le (by simp))
        dsimp only [outL]; rw [pow_succ]; omega
      have hsub : (Finset.univ.filter fun r : BWord Rtot =>
            ∃ π : BWord (pC' * (x.length + 1) ^ R'.inK),
              let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
              bmEvaluate pCov pkt (ctCov * (pkt.length + 2) ^ ktCov) = some true) ⊆
          (Finset.univ.filter fun r : BWord Rtot => ∀ j : Fin k, eY (ePad r).1 j ∈ imSet) := by
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases hr with ⟨π, hπ⟩; have hall := (hVcov_iff r π).mp hπ
        intro j; simp only [imSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnot; push Not at hnot
        rcases hall j with h1 | h2
        · rw [R'.correct x _ hnot, hLx] at h1; simp at h1
        · exact hnot (eW π j) h2
      dsimp only
      have hsubQ : ((Finset.univ.filter fun r : BWord Rtot =>
            ∃ π : BWord (pC' * (x.length + 1) ^ R'.inK),
              let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
              bmEvaluate pCov pkt (ctCov * (pkt.length + 2) ^ ktCov) = some true).card : ℚ) ≤
          ((Finset.univ.filter fun r : BWord Rtot => ∀ j : Fin k, eY (ePad r).1 j ∈ imSet).card : ℚ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      refine le_trans (div_le_div_of_nonneg_right hsubQ (by positivity)) ?_
      rw [bword_pad_frac_eq hRle (fun z => ∀ j : Fin k, eY z j ∈ imSet)]
      have hcard : (Finset.univ.filter fun z : BWord (k * outL x) => ∀ j : Fin k, eY z j ∈ imSet).card =
          imSet.card ^ k := by
        have h1 : (Finset.univ.filter fun z : BWord (k * outL x) => ∀ j : Fin k, eY z j ∈ imSet).card =
            (Fintype.piFinset (fun _ : Fin k => imSet)).card :=
          Finset.card_bij (fun z _ => eY z)
            (fun _ hz => Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hz).2)
            (fun _ _ _ _ h => eY.injective h)
            (fun ys hys => ⟨eY.symm ys, by simpa using Fintype.mem_piFinset.mp hys, eY.apply_symm_apply ys⟩)
        rw [h1, Fintype.card_piFinset]; simp
      have hpow : (2 ^ (k * outL x) : ℚ) = (2 ^ outL x : ℚ) ^ k := by
        have : 2 ^ (k * outL x) = (2 ^ outL x) ^ k := by rw [← pow_mul, Nat.mul_comm]
        exact_mod_cast this
      rw [hcard, Nat.cast_pow, hpow, ← div_pow]
      have hq : (imSet.card : ℚ) / (2 ^ outL x : ℚ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; have : (2 : ℚ) * imSet.card ≤ 2 ^ outL x := by exact_mod_cast hImCard
        linarith
      exact pow_le_pow_left₀ (by positivity) hq k
  let Rneg : ClockedOneQueryAvoidRed (fun x => !(L x)) := {
    inC := R.inC, inK := R.inK, circEval := R.circEval, circEval_poly := R.circEval_poly
    circEval_len := R.circEval_len, dec := fun x y => !(R.dec x y)
    dec_poly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_notW ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.dec_poly))
    correct := fun x y hy => by rw [R.correct x y hy]
  }
  exact ⟨hBuild L R,
    inClockedAMWith_mono (by norm_num) (by norm_num : (1 / 2 : ℚ) ^ 2 ≤ 1 / 4) (hBuild L R 2),
    inClockedAMWith_mono (by norm_num) (by norm_num : (1 / 2 : ℚ) ^ 2 ≤ 1 / 4) (hBuild _ Rneg 2)⟩

/-- Helper arithmetic bound: `((12 * r + 32) * r + 1) * (7 / 8 : ℚ) ^ (12 * r + 32) < 1`
and `(7 / 8 : ℚ) ^ (12 * r + 32) ≤ 1 / 2` for every `r : Nat`. -/
private theorem lautemann_amp_bounds (r : Nat) :
    (((12 * r + 32) * r + 1 : Nat) : ℚ) * (7 / 8 : ℚ) ^ (12 * r + 32) < 1 ∧
    (7 / 8 : ℚ) ^ (12 * r + 32) ≤ 1 / 2 := by
  have h12 : (7 / 8 : ℚ) ^ 12 ≤ 1 / 4 := by norm_num
  have h32 : (7 / 8 : ℚ) ^ 32 < 1 / 64 := by norm_num
  have hpow : (7 / 8 : ℚ) ^ (12 * r + 32) < 1 / (64 * (4 : ℚ) ^ r) := by
    have hmul : (7 / 8 : ℚ) ^ (12 * r) ≤ (1 / 4 : ℚ) ^ r := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h12 r
    rw [pow_add]
    calc (7 / 8 : ℚ) ^ (12 * r) * (7 / 8 : ℚ) ^ 32
        < (7 / 8 : ℚ) ^ (12 * r) * (1 / 64 : ℚ) := mul_lt_mul_of_pos_left h32 (by positivity)
      _ ≤ (1 / 4 : ℚ) ^ r * (1 / 64 : ℚ) := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 1 / (64 * (4 : ℚ) ^ r) := by rw [one_div_pow]; field_simp
  have hKltAll : ∀ n : Nat, (12 * n + 32) * n + 1 ≤ 64 * 4 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ m =>
        have hstep : 4 * ((12 * (m + 1) + 32) * (m + 1) + 1) =
            (12 * (m + 2) + 32) * (m + 2) + 1 + (36 * m * m + 144 * m + 67) := by ring
        have hle : (12 * (m + 2) + 32) * (m + 2) + 1 ≤ 4 * ((12 * (m + 1) + 32) * (m + 1) + 1) := by
          linarith [hstep, Nat.zero_le (36 * m * m + 144 * m + 67)]
        have h1 : 4 * ((12 * (m + 1) + 32) * (m + 1) + 1) ≤ 4 * (64 * 4 ^ (m + 1)) :=
          Nat.mul_le_mul_left 4 ih
        have hpow4 : 64 * 4 ^ (m + 2) = 4 * (64 * 4 ^ (m + 1)) := by rw [pow_succ]; ring
        linarith
  have hKlt : (12 * r + 32) * r + 1 ≤ 64 * 4 ^ r := hKltAll r
  have hKQ : (((12 * r + 32) * r + 1 : Nat) : ℚ) ≤ 64 * (4 : ℚ) ^ r := by exact_mod_cast hKlt
  constructor
  · calc (((12 * r + 32) * r + 1 : Nat) : ℚ) * (7 / 8 : ℚ) ^ (12 * r + 32)
        < (((12 * r + 32) * r + 1 : Nat) : ℚ) * (1 / (64 * (4 : ℚ) ^ r)) := mul_lt_mul_of_pos_left hpow (by positivity)
      _ ≤ (64 * (4 : ℚ) ^ r) * (1 / (64 * (4 : ℚ) ^ r)) := mul_le_mul_of_nonneg_right hKQ (by positivity)
      _ = 1 := by field_simp
  · have h1 : (1 : ℚ) ≤ (4 : ℚ) ^ r := by exact_mod_cast Nat.one_le_pow r 4 (by decide)
    exact le_trans hpow.le (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)

/-- **Machine-Compiled Lautemann / Sipser–Gács Inclusion (`clocked_inAM_subset_inBM_Pi2`):**
Every language in `InClockedAM` lies in `ClockedAlternationCore.InBM_Pi2` (`AM ⊆ Π₂^p`) via
amplification (`t = 12 * rL + 32`) and Lautemann shift-cover (`K = t * rL + 1`) compiled to a
physical clocked `BinaryMachine.Program`. -/
theorem clocked_inAM_subset_inBM_Pi2 {L : Word → Bool} (hAM : InClockedAM L) : InBM_Pi2 L := by
  rcases hAM with ⟨P, hPc, hPs⟩
  let rL (x : Word) := P.rLen x; let pL (x : Word) := P.pLen x
  let t (x : Word) := 12 * rL x + 32; let R (x : Word) := t x * rL x; let K (x : Word) := R x + 1
  let rU (x : Word) := List.replicate (rL x) true; let pU (x : Word) := List.replicate (pL x) true
  let tU (x : Word) := List.replicate (t x) true; let RU (x : Word) := List.replicate (R x) true
  let KU (x : Word) := List.replicate (K x) true; let tpU (x : Word) := List.replicate (t x * pL x) true
  let KR_U (x : Word) := List.replicate (K x * R x) true
  let Ktp_U (x : Word) := List.replicate (K x * (t x * pL x)) true
  let evalP (x r π : Word) : Bool :=
    let pkt := bmTuple3 x r π
    decide (bmEvaluate P.verProg pkt (P.tC * (pkt.length + 2) ^ P.tK) = some true)
  let evalAmp (x rBlk pBlk : Word) : Bool :=
    decide (t x ≤ 2 * (countPairBlockHits (tU x) (rU x) (pU x) (evalP x) rBlk pBlk).length)
  let Vpi2 (x u v : Word) : Bool :=
    let r := fstWord v; let pis := sndWord v
    let hits := countPairBlockHits (KU x) (RU x) (tpU x) (fun s0 pi0 => evalAmp x (xorWordsW r s0) pi0) u pis
    !(decide (u.length = K x * R x)) ||
      (decide (r.length = R x) && decide (pis.length = K x * (t x * pL x)) && decide (K x ≤ hits.length))
  have hSimP := core_bmEvaluate_eq_some_true P.verProg P.tC P.tK
  have hrU_c : CorePolyTimeFn rU := core_polyBudget P.rC P.rK
  have hpU_c : CorePolyTimeFn pU := core_polyBudget P.pC P.pK
  have htU_c : CorePolyTimeFn tU :=
    (core_append (core_polyBudget (12 * P.rC) P.rK) (core_const (List.replicate 32 true))).of_eq fun x => by
      simp only [tU, t, rL, ClockedAMProto.rLen, ← List.replicate_add]; congr 1; ring
  have hRU_c : CorePolyTimeFn RU := (core_unaryLenMul htU_c hrU_c).of_eq fun x => by simp [RU, R, tU, rU]
  have hKU_c : CorePolyTimeFn KU :=
    (core_consBit_of hRU_c true).of_eq fun x => by simp [KU, K, RU, List.replicate_succ]
  have htpU_c : CorePolyTimeFn tpU := (core_unaryLenMul htU_c hpU_c).of_eq fun x => by simp [tpU, tU, pU]
  have hKR_c : CorePolyTimeFn KR_U := (core_unaryLenMul hKU_c hRU_c).of_eq fun x => by simp [KR_U, KU, RU]
  have hKtp_c : CorePolyTimeFn Ktp_U := (core_unaryLenMul hKU_c htpU_c).of_eq fun x => by simp [Ktp_U, KU, tpU]
  have hEvalAmpCore : CorePolyTimeFn (fun z => [evalAmp (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))]) := by
    have hzx := core_fst
    let predP : Word → Word → Word → Bool := fun z r0 p0 => evalP (fstWord z) r0 p0
    have hPred : CorePolyTimeFn (fun q => [predP (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) :=
      core_pred_comp hSimP (core_bmTuple3_of (core_fst_of core_fst) (core_fst_of core_snd) (core_snd_of core_snd))
    have hHits := core_countPairBlockHits_of predP (core_comp htU_c hzx) (core_comp hrU_c hzx)
      (core_comp hpU_c hzx) (core_fst_of core_snd) (core_snd_of core_snd) hPred
    exact (core_lenLe_of (core_comp htU_c hzx) (core_append hHits hHits)).of_eq fun z => by
      simp [evalAmp, predP, tU, two_mul]
  have hVpi2Core : CorePolyTimeFn
      (fun pkt => [Vpi2 (fstWord pkt) (fstWord (sndWord pkt)) (sndWord (sndWord pkt))]) := by
    have hx := core_fst; have hu := core_fst_of core_snd; have hv := core_snd_of core_snd
    have hr := core_fst_of hv; have hpis := core_snd_of hv
    let predShift : Word → Word → Word → Bool := fun pkt s0 pi0 =>
      evalAmp (fstWord pkt) (xorWordsW (fstWord (sndWord (sndWord pkt))) s0) pi0
    have hPred : CorePolyTimeFn (fun q =>
        [predShift (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) :=
      (core_comp hEvalAmpCore (core_pair (core_fst_of core_fst)
        (core_pair (core_xorWordsW_of (core_fst_of (core_snd_of (core_snd_of core_fst))) (core_fst_of core_snd))
          (core_snd_of core_snd)))).of_eq fun q => by
        dsimp only [predShift]; simp only [fstWord_pairWord, sndWord_pairWord]
    have hHits := core_countPairBlockHits_of predShift (core_comp hKU_c hx) (core_comp hRU_c hx)
      (core_comp htpU_c hx) hu hpis hPred
    have hKOk : CorePolyTimeFn (fun pkt =>
        [decide (K (fstWord pkt) ≤ (countPairBlockHits (KU (fstWord pkt)) (RU (fstWord pkt)) (tpU (fstWord pkt))
          (fun s0 pi0 => evalAmp (fstWord pkt) (xorWordsW (fstWord (sndWord (sndWord pkt))) s0) pi0)
          (fstWord (sndWord pkt)) (sndWord (sndWord (sndWord pkt)))).length)]) :=
      (core_lenLe_of (core_comp hKU_c hx) hHits).of_eq fun pkt => by simp [KU, predShift]
    have huEq : CorePolyTimeFn
        (fun pkt => [decide ((fstWord (sndWord pkt)).length = K (fstWord pkt) * R (fstWord pkt))]) :=
      (core_lenEq_of hu (core_comp hKR_c hx)).of_eq fun pkt => by simp [KR_U]
    have hrEq : CorePolyTimeFn (fun pkt => [decide ((fstWord (sndWord (sndWord pkt))).length = R (fstWord pkt))]) :=
      (core_lenEq_of hr (core_comp hRU_c hx)).of_eq fun pkt => by simp [RU]
    have hpEq : CorePolyTimeFn (fun pkt =>
        [decide ((sndWord (sndWord (sndWord pkt))).length = K (fstWord pkt) * (t (fstWord pkt) * pL (fstWord pkt)))]) :=
      (core_lenEq_of hpis (core_comp hKtp_c hx)).of_eq fun pkt => by simp [Ktp_U]
    exact (core_orW (core_notW huEq) (core_andW (core_andW hrEq hpEq) hKOk)).of_eq fun _ => rfl
  let cU := (12 * P.rC + 32) * P.rC * ((12 * P.rC + 32) * P.rC + 1); let kU := 4 * P.rK
  let cV := 2 * ((12 * P.rC + 32) * P.rC) + ((12 * P.rC + 32) * P.rC + 1) * ((12 * P.rC + 32) * P.pC) + 2
  let kV := 3 * P.rK + P.pK
  refine inBM_Pi2_of_corePolyTimeFn (c₁ := cU) (k₁ := kU) (c₂ := cV) (k₂ := kV) hVpi2Core fun x => ?_
  classical
  have h1x : 1 ≤ x.length + 1 := Nat.succ_pos _
  have htLe : t x ≤ (12 * P.rC + 32) * (x.length + 1) ^ P.rK := by
    have : 1 ≤ (x.length + 1) ^ P.rK := Nat.one_le_pow _ _ h1x; dsimp only [t, rL, ClockedAMProto.rLen]; nlinarith
  have hRLe : R x ≤ (12 * P.rC + 32) * P.rC * (x.length + 1) ^ (2 * P.rK) := by
    calc R x ≤ ((12 * P.rC + 32) * (x.length + 1) ^ P.rK) * (P.rC * (x.length + 1) ^ P.rK) :=
          Nat.mul_le_mul_right _ htLe
      _ = _ := by rw [two_mul, pow_add]; ring
  have hKLe : K x ≤ ((12 * P.rC + 32) * P.rC + 1) * (x.length + 1) ^ (2 * P.rK) := by
    have : 1 ≤ (x.length + 1) ^ (2 * P.rK) := Nat.one_le_pow _ _ h1x; dsimp only [K]; nlinarith
  have hKRLe : K x * R x ≤ cU * (x.length + 1) ^ kU := by
    calc _ ≤ _ := Nat.mul_le_mul hKLe hRLe
      _ = _ := by dsimp only [cU, kU]; rw [show 4 * P.rK = 2 * P.rK + 2 * P.rK by omega, pow_add]; ring
  have hKtpLe : 2 * R x + K x * (t x * pL x) + 1 ≤ cV * (x.length + 1) ^ kV := by
    have htp : t x * pL x ≤ (12 * P.rC + 32) * P.pC * (x.length + 1) ^ (P.rK + P.pK) := by
      calc _ ≤ ((12 * P.rC + 32) * (x.length + 1) ^ P.rK) * (P.pC * (x.length + 1) ^ P.pK) :=
            Nat.mul_le_mul_right _ htLe
        _ = _ := by rw [pow_add]; ring
    have hKtp : K x * (t x * pL x) ≤
        ((12 * P.rC + 32) * P.rC + 1) * ((12 * P.rC + 32) * P.pC) * (x.length + 1) ^ kV := by
      calc _ ≤ _ := Nat.mul_le_mul hKLe htp
        _ = _ := by dsimp only [kV]; rw [show 3 * P.rK + P.pK = 2 * P.rK + (P.rK + P.pK) by omega, pow_add]; ring
    have h2R : 2 * R x ≤ 2 * ((12 * P.rC + 32) * P.rC) * (x.length + 1) ^ kV := by
      calc 2 * R x ≤ 2 * ((12 * P.rC + 32) * P.rC * (x.length + 1) ^ (2 * P.rK)) := Nat.mul_le_mul_left 2 hRLe
        _ ≤ 2 * ((12 * P.rC + 32) * P.rC * (x.length + 1) ^ kV) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x (by dsimp only [kV]; omega)))
        _ = _ := by ring
    have h1V : 1 ≤ (x.length + 1) ^ kV := Nat.one_le_pow _ _ h1x
    have hEx : cV * (x.length + 1) ^ kV = 2 * ((12 * P.rC + 32) * P.rC) * (x.length + 1) ^ kV +
        ((12 * P.rC + 32) * P.rC + 1) * ((12 * P.rC + 32) * P.pC) * (x.length + 1) ^ kV +
        2 * (x.length + 1) ^ kV := by dsimp only [cV]; ring
    omega
  let eTR := bwordSplitBlocksEquiv (t x) (rL x)
  let hasWit (r0 : BWord (rL x)) : Bool := decide (∃ π : BWord (pL x), evalP x (List.ofFn r0) (List.ofFn π) = true)
  let inA (z : BWord (R x)) : Prop := t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWit (eTR z j) = true).card
  have hInA_iff : ∀ z : BWord (R x),
      inA z ↔ ∃ pBlk : Word, pBlk.length = t x * pL x ∧ evalAmp x (List.ofFn z) pBlk = true := by
    intro z
    have hzOf : List.ofFn z = (List.ofFn fun j => List.ofFn (eTR z j)).flatten := by
      rw [ofFn_bwordSplitBlocksEquiv, Equiv.symm_apply_apply]
    constructor
    · intro hA
      have hch : ∀ j : Fin (t x), ∃ π : BWord (pL x),
          hasWit (eTR z j) = true → evalP x (List.ofFn (eTR z j)) (List.ofFn π) = true := by
        intro j; by_cases hw : hasWit (eTR z j) = true
        · rcases (decide_eq_true_eq.mp hw) with ⟨π, hπ⟩; exact ⟨π, fun _ => hπ⟩
        · exact ⟨fun _ => false, fun h => absurd h hw⟩
      choose πs hπs using hch
      refine ⟨(List.ofFn fun j => List.ofFn (πs j)).flatten, flatten_ofFn_length πs, ?_⟩
      simp only [evalAmp, decide_eq_true_eq, hzOf]
      have hcnt := countPairBlockHits_spec (evalP x) (eTR z) πs [] []
      simp only [List.append_nil] at hcnt; dsimp only [tU, rU, pU]; rw [hcnt]
      exact le_trans hA (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hπs j hj))
    · rintro ⟨pBlk, hplen, hamp⟩
      obtain ⟨πs, rfl⟩ := word_to_blocks pBlk hplen
      simp only [evalAmp, decide_eq_true_eq, hzOf] at hamp
      have hcnt := countPairBlockHits_spec (evalP x) (eTR z) πs [] []
      simp only [List.append_nil] at hcnt; dsimp only [tU, rU, pU] at hamp; rw [hcnt] at hamp
      exact le_trans hamp (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact decide_eq_true ⟨πs j, hj⟩))
  have hShiftEquiv : ∀ (ss : Fin (K x) → BWord (R x)) (r : BWord (R x)),
      (∀ j : Fin (K x), inA (fun i => xor (r i) (ss j i))) ↔
      ∃ v : Word, v.length ≤ cV * (x.length + 1) ^ kV ∧ fstWord v = List.ofFn r ∧
        Vpi2 x (List.ofFn fun j => List.ofFn (ss j)).flatten v = true := by
    intro ss r
    have huLen : (List.ofFn fun j : Fin (K x) => List.ofFn (ss j)).flatten.length = K x * R x :=
      flatten_ofFn_length ss
    have hHitsAll : ∀ (pis : Fin (K x) → BWord (t x * pL x)),
        K x ≤ (countPairBlockHits (KU x) (RU x) (tpU x) (fun s0 pi0 => evalAmp x (xorWordsW (List.ofFn r) s0) pi0)
          (List.ofFn fun j => List.ofFn (ss j)).flatten (List.ofFn fun j => List.ofFn (pis j)).flatten).length ↔
        ∀ j : Fin (K x), evalAmp x (List.ofFn fun i => xor (r i) (ss j i)) (List.ofFn (pis j)) = true := by
      intro pis
      have hcnt := countPairBlockHits_spec (fun s0 pi0 => evalAmp x (xorWordsW (List.ofFn r) s0) pi0) ss pis [] []
      simp only [List.append_nil] at hcnt; dsimp only [KU, RU, tpU]; rw [hcnt]
      simp_rw [xorWordsW_eq_ofFn]
      constructor
      · intro hge j
        have hall : (Finset.univ.filter fun j : Fin (K x) =>
            evalAmp x (List.ofFn fun i => xor (r i) (ss j i)) (List.ofFn (pis j)) = true) = Finset.univ := by
          refine Finset.eq_univ_of_card _ (le_antisymm ?_ (by simpa [Fintype.card_fin] using hge))
          have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (K x)))
            (fun j : Fin (K x) => evalAmp x (List.ofFn fun i => xor (r i) (ss j i)) (List.ofFn (pis j)) = true)
          simpa [Fintype.card_fin] using hle
        have hj : j ∈ (Finset.univ.filter fun j : Fin (K x) =>
            evalAmp x (List.ofFn fun i => xor (r i) (ss j i)) (List.ofFn (pis j)) = true) := by
          rw [hall]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      · intro hall
        have : (Finset.univ.filter fun j : Fin (K x) =>
            evalAmp x (List.ofFn fun i => xor (r i) (ss j i)) (List.ofFn (pis j)) = true) = Finset.univ := by
          ext j; simp [hall j]
        rw [this, Finset.card_univ, Fintype.card_fin]
    constructor
    · intro hall
      have hch : ∀ j : Fin (K x), ∃ pb : BWord (t x * pL x),
          evalAmp x (List.ofFn fun i => xor (r i) (ss j i)) (List.ofFn pb) = true := by
        intro j; obtain ⟨w, hw, ha⟩ := (hInA_iff _).mp (hall j)
        let pb : BWord (t x * pL x) := fun i => w[i.val]'(by omega)
        have hEq : List.ofFn pb = w := by apply List.ext_getElem (by simp [hw]); intro i _ _; simp [pb]
        exact ⟨pb, hEq.symm ▸ ha⟩
      choose pis hpis using hch
      let pisFlat := (List.ofFn fun j => List.ofFn (pis j)).flatten
      have hpisLen : pisFlat.length = K x * (t x * pL x) := flatten_ofFn_length pis
      refine ⟨pairWord (List.ofFn r) pisFlat, by rw [pairWord_length, List.length_ofFn, hpisLen]; exact hKtpLe,
        fstWord_pairWord _ _, ?_⟩
      simp only [Vpi2, fstWord_pairWord, sndWord_pairWord, huLen, List.length_ofFn, hpisLen,
        decide_true, Bool.not_true, Bool.false_or, Bool.true_and, decide_eq_true_eq]
      exact (hHitsAll pis).mpr hpis
    · rintro ⟨v, _, hrv, hv⟩
      simp only [Vpi2, huLen, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨pis, hpisEq⟩ := word_to_blocks (sndWord v) hv.1.2
      rw [hrv, hpisEq] at hv
      exact fun j => (hInA_iff _).mpr ⟨List.ofFn (pis j), List.length_ofFn, (hHitsAll pis).mp hv.2 j⟩
  have hBnd := lautemann_amp_bounds (rL x)
  constructor
  · intro hLx u _
    by_cases hlen : u.length = K x * R x
    · obtain ⟨ss, rfl⟩ := word_to_blocks u hlen
      have hGoodSingle : (3 / 4 : ℚ) ≤
          ((Finset.univ.filter fun r0 : BWord (rL x) => hasWit r0 = true).card : ℚ) /
          (2 ^ rL x : ℚ) := by
        have hEqF : (Finset.univ.filter fun r0 : BWord (rL x) => hasWit r0 = true) =
            (Finset.univ.filter fun r0 : BWord (rL x) =>
              ∃ π : BWord (pL x), let pkt := bmTuple3 x (List.ofFn r0) (List.ofFn π)
                bmEvaluate P.verProg pkt (P.tC * (pkt.length + 2) ^ P.tK) = some true) := by
          ext r0; simp [hasWit, evalP]
        rw [hEqF]; exact hPc.trans (P.complete x hLx)
      have hBadSingle :
          ((Finset.univ.filter fun r0 : BWord (rL x) => (!hasWit r0) = true).card : ℚ) /
          (2 ^ rL x : ℚ) ≤ 1 / 4 := by
        have hsum := card_filter_not_bool hasWit; rw [PNP.AvoidDualGoldwasserSipserAMCore.bword_card] at hsum
        have hq := congrArg (Nat.cast (R := ℚ)) hsum; push_cast at hq
        rw [div_le_iff₀ (by positivity)]; rw [le_div_iff₀ (by positivity)] at hGoodSingle; linarith
      have hCh := chernoff_majority_quarter_le (fun r0 : BWord (rL x) => !hasWit r0) hBadSingle (t x)
      have hAcLe : ((Finset.univ.filter fun z : BWord (R x) => ¬ inA z).card : ℚ) /
          (2 ^ R x : ℚ) ≤ (7 / 8 : ℚ) ^ (t x) := by
        have hcard : (Finset.univ.filter fun z : BWord (R x) => ¬ inA z).card ≤
            (Finset.univ.filter fun rs : Fin (t x) → BWord (rL x) =>
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => (!hasWit (rs j)) = true).card).card := by
          refine Finset.card_le_card_of_injOn (fun z => eTR z) (fun z hz => ?_) (fun _ _ _ _ h => eTR.injective h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, inA] at hz ⊢
          have hsum := card_filter_not_bool (fun j : Fin (t x) => hasWit (eTR z j))
          rw [Fintype.card_fin] at hsum; omega
        have hpow : (2 ^ R x : ℚ) = (2 ^ rL x : ℚ) ^ (t x) := by
          have : 2 ^ R x = (2 ^ rL x) ^ (t x) := by dsimp only [R]; rw [← pow_mul, Nat.mul_comm]
          exact_mod_cast this
        rw [hpow]; exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) hCh
      let badR := Finset.univ.filter fun r : BWord (R x) => ∃ j : Fin (K x), ¬ inA (fun i => xor (r i) (ss j i))
      have hBadCard : badR.card < 2 ^ R x := by
        have hShiftCard : ∀ j : Fin (K x),
            (Finset.univ.filter fun r : BWord (R x) => ¬ inA (fun i => xor (r i) (ss j i))).card =
            (Finset.univ.filter fun z : BWord (R x) => ¬ inA z).card := fun j =>
          Finset.card_bij (fun r _ i => xor (r i) (ss j i)) (fun _ hr => by simpa using hr)
            (fun r₁ _ r₂ _ h => funext fun i => by
              have hi := congrFun h i
              cases h1 : r₁ i <;> cases h2 : r₂ i <;> cases h3 : ss j i <;> simp [h1, h2, h3] at hi ⊢)
            (fun z hz => ⟨fun i => xor (z i) (ss j i),
              by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have heq : (fun i => xor (xor (z i) (ss j i)) (ss j i)) = z :=
                  funext fun i => by cases z i <;> cases ss j i <;> rfl
                rw [heq]; exact (Finset.mem_filter.mp hz).2,
              funext fun i => by
                change xor (xor (z i) (ss j i)) (ss j i) = z i
                cases z i <;> cases ss j i <;> rfl⟩)
        have hle : badR.card ≤ K x * (Finset.univ.filter fun z : BWord (R x) => ¬ inA z).card := by
          have hsub : badR ⊆ Finset.univ.biUnion (fun j : Fin (K x) =>
              Finset.univ.filter fun r : BWord (R x) => ¬ inA (fun i => xor (r i) (ss j i))) := fun r hr => by
            rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj⟩
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          calc badR.card ≤ ∑ j : Fin (K x), _ := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
            _ = ∑ _j : Fin (K x), _ := Finset.sum_congr rfl fun j _ => hShiftCard j
            _ = _ := by simp [Finset.sum_const, smul_eq_mul]
        have hq : (badR.card : ℚ) < (2 ^ R x : ℚ) := by
          have h1 : ((Finset.univ.filter fun z : BWord (R x) => ¬ inA z).card : ℚ) ≤
              (7 / 8 : ℚ) ^ (t x) * (2 ^ R x : ℚ) := (div_le_iff₀ (by positivity)).mp hAcLe
          have h2 : (badR.card : ℚ) ≤ (K x : ℚ) * ((7 / 8 : ℚ) ^ (t x) * (2 ^ R x : ℚ)) :=
            le_trans (by exact_mod_cast hle) (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          have h3 : (K x : ℚ) * (7 / 8 : ℚ) ^ (t x) < 1 := by simpa [K, R, t] using hBnd.1
          nlinarith [show (0 : ℚ) < (2 ^ R x : ℚ) by positivity]
        exact_mod_cast hq
      have hExR : ∃ r : BWord (R x), r ∉ badR := by
        by_contra hall; push Not at hall
        have := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, PNP.AvoidDualGoldwasserSipserAMCore.bword_card] at hBadCard
        exact lt_irrefl _ hBadCard
      obtain ⟨r, hr⟩ := hExR
      obtain ⟨v, hvlen, _, hv⟩ := (hShiftEquiv ss r).mp fun j => by
        by_contra hnot; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hnot⟩)
      exact ⟨v, hvlen, hv⟩
    · exact ⟨[], Nat.zero_le _, by simp [Vpi2, hlen]⟩
  · intro hall; by_contra hLxT
    have hLx : L x = false := Bool.eq_false_iff.mpr hLxT
    have hBadSingle : ((Finset.univ.filter fun r0 : BWord (rL x) => hasWit r0 = true).card : ℚ) /
        (2 ^ rL x : ℚ) ≤ 1 / 4 := by
      have hEqF : (Finset.univ.filter fun r0 : BWord (rL x) => hasWit r0 = true) =
          (Finset.univ.filter fun r0 : BWord (rL x) =>
            ∃ π : BWord (pL x), let pkt := bmTuple3 x (List.ofFn r0) (List.ofFn π)
              bmEvaluate P.verProg pkt (P.tC * (pkt.length + 2) ^ P.tK) = some true) := by
        ext r0; simp [hasWit, evalP]
      rw [hEqF]; exact (P.sound x hLx).trans hPs
    have hCh := chernoff_majority_quarter_le hasWit hBadSingle (t x)
    let Aset := Finset.univ.filter inA
    have hALe : (Aset.card : ℚ) / (2 ^ R x : ℚ) ≤ (7 / 8 : ℚ) ^ (t x) := by
      have hcard : Aset.card ≤ (Finset.univ.filter fun rs : Fin (t x) → BWord (rL x) =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWit (rs j) = true).card).card :=
        Finset.card_le_card_of_injOn (fun z => eTR z) (fun _ hz => by simpa [Aset, inA] using hz)
          (fun _ _ _ _ h => eTR.injective h)
      have hpow : (2 ^ R x : ℚ) = (2 ^ rL x : ℚ) ^ (t x) := by
        have : 2 ^ R x = (2 ^ rL x) ^ (t x) := by dsimp only [R]; rw [← pow_mul, Nat.mul_comm]
        exact_mod_cast this
      rw [hpow]; exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) hCh
    let coveredSS := Finset.univ.filter fun ss : Fin (K x) → BWord (R x) =>
      ∃ r : BWord (R x), ∀ j : Fin (K x), inA (fun i => xor (r i) (ss j i))
    have hCovCard : coveredSS.card < (2 ^ R x) ^ (K x) := by
      have hFixR : ∀ r : BWord (R x),
          (Finset.univ.filter fun ss : Fin (K x) → BWord (R x) =>
            ∀ j : Fin (K x), inA (fun i => xor (r i) (ss j i))).card = Aset.card ^ K x := fun r => by
        have hbij : (Finset.univ.filter fun ss : Fin (K x) → BWord (R x) =>
              ∀ j : Fin (K x), inA (fun i => xor (r i) (ss j i))).card =
            (Fintype.piFinset (fun _ : Fin (K x) => Aset)).card :=
          Finset.card_bij (fun ss _ j i => xor (r i) (ss j i))
            (fun _ hss => Fintype.mem_piFinset.mpr fun j =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hss).2 j⟩)
            (fun s₁ _ s₂ _ h => funext fun j => funext fun i => by
              have hi := congrFun (congrFun h j) i
              cases h1 : r i <;> cases h2 : s₁ j i <;> cases h3 : s₂ j i <;> simp [h1, h2, h3] at hi ⊢)
            (fun zs hzs => ⟨fun j i => xor (r i) (zs j i),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
                have heq : (fun i => xor (r i) (xor (r i) (zs j i))) = zs j :=
                  funext fun i => by cases r i <;> cases zs j i <;> rfl
                rw [heq]; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzs j)).2⟩,
              funext fun j => funext fun i => by
                change xor (r i) (xor (r i) (zs j i)) = zs j i
                cases r i <;> cases zs j i <;> rfl⟩)
        rw [hbij, Fintype.card_piFinset]; simp
      have hle : coveredSS.card ≤ 2 ^ R x * Aset.card ^ K x := by
        have hsub : coveredSS ⊆ Finset.univ.biUnion (fun r : BWord (R x) =>
            Finset.univ.filter fun ss : Fin (K x) → BWord (R x) =>
              ∀ j : Fin (K x), inA (fun i => xor (r i) (ss j i))) := fun ss hss => by
          rcases (Finset.mem_filter.mp hss).2 with ⟨r, hr⟩
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        calc coveredSS.card ≤ ∑ r : BWord (R x), _ := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ = ∑ _r : BWord (R x), Aset.card ^ K x := Finset.sum_congr rfl fun r _ => hFixR r
          _ = _ := by simp [Finset.sum_const, smul_eq_mul]
      have hq : (coveredSS.card : ℚ) < ((2 ^ R x) ^ (K x) : ℚ) := by
        have hA2 : (Aset.card : ℚ) ≤ (1 / 2 : ℚ) * (2 ^ R x : ℚ) := (div_le_iff₀ (by positivity)).mp (hALe.trans hBnd.2)
        have hApow : (Aset.card : ℚ) ^ K x ≤ (1 / 2 : ℚ) ^ K x * (2 ^ R x : ℚ) ^ K x := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA2 (K x)
        have hHalf : (2 ^ R x : ℚ) * (1 / 2 : ℚ) ^ K x = 1 / 2 := by
          dsimp only [K]; rw [pow_succ, one_div_pow]; field_simp
        have h1 : (coveredSS.card : ℚ) ≤ (2 ^ R x : ℚ) * (Aset.card : ℚ) ^ K x := by exact_mod_cast hle
        have h2 : (2 ^ R x : ℚ) * (Aset.card : ℚ) ^ K x ≤ (1 / 2 : ℚ) * (2 ^ R x : ℚ) ^ K x := by
          calc _ ≤ (2 ^ R x : ℚ) * ((1 / 2 : ℚ) ^ K x * (2 ^ R x : ℚ) ^ K x) :=
                mul_le_mul_of_nonneg_left hApow (by positivity)
            _ = ((2 ^ R x : ℚ) * (1 / 2 : ℚ) ^ K x) * (2 ^ R x : ℚ) ^ K x := by ring
            _ = _ := by rw [hHalf]
        nlinarith [show (0 : ℚ) < (2 ^ R x : ℚ) ^ K x by positivity]
      exact_mod_cast hq
    have hExSS : ∃ ss : Fin (K x) → BWord (R x), ss ∉ coveredSS := by
      by_contra hallCov; push Not at hallCov
      have := Finset.eq_univ_iff_forall.mpr hallCov
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        PNP.AvoidDualGoldwasserSipserAMCore.bword_card] at hCovCard
      exact lt_irrefl _ hCovCard
    obtain ⟨ss, hss⟩ := hExSS
    have huLen : (List.ofFn fun j : Fin (K x) => List.ofFn (ss j)).flatten.length = K x * R x :=
      flatten_ofFn_length ss
    obtain ⟨v, hvlen, hv⟩ := hall _ (by rw [huLen]; exact hKRLe)
    have hrvLen : (fstWord v).length = R x := by
      simp only [Vpi2, huLen, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1
    let fv := fstWord v
    have hfv : fv.length = R x := hrvLen
    let r : BWord (R x) := fun i => fv[i.val]'(by omega)
    have hrEq : fstWord v = List.ofFn r := by
      apply List.ext_getElem (by simp [hrvLen]); intro i _ _; simp [r, fv]
    exact hss (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, (hShiftEquiv ss r).mpr ⟨v, hvlen, hrEq, hv⟩⟩)

/-- **Machine-Compiled `coAM ⊆ Σ₂^p` (`clocked_inCoAM_subset_inBM_Sigma2`):**
Immediate dual of `clocked_inAM_subset_inBM_Pi2`. -/
theorem clocked_inCoAM_subset_inBM_Sigma2 {L : Word → Bool} (hCoAM : InClockedCoAM L) : InBM_Sigma2 L := by
  have hS := (inBM_Sigma2_not_iff_inBM_Pi2 (fun x => !(L x))).mpr (clocked_inAM_subset_inBM_Pi2 hCoAM)
  have hEq : (fun x : Word => !(!(L x))) = L := by funext x; simp
  rwa [hEq] at hS

/-- **Machine-Compiled `∃ · ClockedAM ⊆ ClockedAM` (`clocked_exists_am_to_inClockedAM`):**
Merges a polynomial-length leading existential witness `∃ u` with an inner `InClockedAM` predicate
via `t(x) = 6 * (uLen x + 1) + 16` parallel amplification compiled to a `BinaryMachine.Program`. -/
theorem clocked_exists_am_to_inClockedAM {cU kU : Nat} {Q : Word → Bool} (hQAM : InClockedAM Q) :
    InClockedAM (fun x =>
      letI := Classical.propDecidable
      decide (∃ u : Word, u.length ≤ cU * (x.length + 1) ^ kU ∧ Q (bmTuple2 x u) = true)) := by
  rcases hQAM with ⟨P, hPc, hPs⟩
  let uL (x : Word) := cU * (x.length + 1) ^ kU
  let uPadL (x : Word) := uL x + 1
  let mC := 2 + 2 * cU; let mK := max 1 kU
  let maxRC := P.rC * mC ^ P.rK; let maxRK := mK * P.rK
  let maxPC := P.pC * mC ^ P.pK; let maxPK := mK * P.pK
  let maxR (x : Word) := maxRC * (x.length + 1) ^ maxRK
  let maxP (x : Word) := maxPC * (x.length + 1) ^ maxPK
  let t (x : Word) := 6 * uPadL x + 16
  let rC' := (6 * (cU + 1) + 16) * maxRC; let rK' := kU + maxRK
  let pC' := (cU + 1) + (6 * (cU + 1) + 16) * maxPC; let pK' := max kU (kU + maxPK)
  have hYlen : ∀ (x u : Word), u.length ≤ uL x → (bmTuple2 x u).length + 1 ≤ mC * (x.length + 1) ^ mK := by
    intro x u hu; have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hxLe : x.length + 1 ≤ (x.length + 1) ^ mK := le_trans (by simp) (Nat.pow_le_pow_right h1 (le_max_left 1 kU))
    have hu2 := le_trans hu (Nat.mul_le_mul_left cU (Nat.pow_le_pow_right h1 (le_max_right 1 kU)))
    rw [bmTuple2_length]; dsimp only [mC]; nlinarith
  have hRmax : ∀ (x u : Word), u.length ≤ uL x → P.rLen (bmTuple2 x u) ≤ maxR x := fun x u hu => by
    calc P.rLen (bmTuple2 x u) ≤ P.rC * (mC * (x.length + 1) ^ mK) ^ P.rK :=
          Nat.mul_le_mul_left P.rC (Nat.pow_le_pow_left (hYlen x u hu) P.rK)
      _ = maxR x := by rw [mul_pow, ← pow_mul]; dsimp only [maxR, maxRC, maxRK]; ring
  have hPmax : ∀ (x u : Word), u.length ≤ uL x → P.pLen (bmTuple2 x u) ≤ maxP x := fun x u hu => by
    calc P.pLen (bmTuple2 x u) ≤ P.pC * (mC * (x.length + 1) ^ mK) ^ P.pK :=
          Nat.mul_le_mul_left P.pC (Nat.pow_le_pow_left (hYlen x u hu) P.pK)
      _ = maxP x := by rw [mul_pow, ← pow_mul]; dsimp only [maxP, maxPC, maxPK]; ring
  let unpadU (w : Word) : Word := (trimZerosW w).reverse.tail.reverse
  have hunpad_pad : ∀ (x u : Word) (hu : u.length ≤ uL x),
      let w : BWord (uPadL x) := fun i =>
        if h1 : i.val < u.length then u[i.val]'h1 else if i.val = u.length then true else false
      unpadU (List.ofFn w) = u := by
    intro x u hu w
    have hof : List.ofFn w = u ++ [true] ++ List.replicate (uL x - u.length) false := by
      rw [List.append_assoc, List.singleton_append]
      apply List.ext_getElem (by simp [uPadL]; omega)
      intro i hi1 hi2; rw [List.getElem_ofFn]; dsimp only [w]
      by_cases h1 : i < u.length
      · simp only [h1, ↓reduceDIte]; rw [List.getElem_append_left h1]
      · simp only [h1, ↓reduceDIte]; rw [List.getElem_append_right (by omega)]
        by_cases h2 : i = u.length
        · subst h2; simp
        · simp only [h2, ↓reduceIte]
          have hne0 : i - u.length ≠ 0 := by omega
          simp [List.getElem_cons, hne0, List.getElem_replicate]
    have htrim : trimZerosW (u ++ [true] ++ List.replicate (uL x - u.length) false) = u ++ [true] := by
      have hcanon : isCanonNatB (u ++ [true]) = true := by simp [isCanonNatB]
      have hdec : decodeNatB (u ++ [true] ++ List.replicate (uL x - u.length) false) = decodeNatB (u ++ [true]) := by
        have hz : ∀ (k : Nat) (xs : Word), decodeNatB (xs ++ List.replicate k false) = decodeNatB xs := by
          intro k; induction k with
          | zero => intro xs; simp
          | succ k ih =>
            intro xs; rw [List.replicate_succ', ← List.append_assoc]
            have hl : ∀ ws : Word, decodeNatB (ws ++ [false]) = decodeNatB ws := by
              intro ws; induction ws with
              | nil => rfl
              | cons b bs ihb => simp only [List.cons_append, PNP.CuttingPlanesWordArith.decodeNatB_cons, ihb]
            rw [hl, ih]
        exact hz _ _
      have hs := trimZerosW_spec (u ++ [true] ++ List.replicate (uL x - u.length) false)
      exact eq_of_isCanonNatB_decode_eq hs.1 hcanon (by rw [hs.2.1, hdec])
    dsimp only [unpadU]; rw [hof, htrim]; simp
  have hunpad_len : ∀ (x : Word) (w : BWord (uPadL x)), (unpadU (List.ofFn w)).length ≤ uL x := by
    intro x w
    have hs := trimZerosW_spec (List.ofFn w)
    have htle : (trimZerosW (List.ofFn w)).length ≤ uPadL x := by simpa using hs.2.2
    simp only [unpadU, List.length_reverse, List.length_tail]; dsimp only [uPadL] at htle; omega
  have hSimP := core_bmEvaluate_eq_some_true P.verProg P.tC P.tK
  let uPadU (x : Word) := List.replicate (uPadL x) true
  let tU (x : Word) := List.replicate (t x) true
  let maxRU (x : Word) := List.replicate (maxR x) true
  let maxPU (x : Word) := List.replicate (maxP x) true
  let rLenU (y : Word) := List.replicate (P.rLen y) true
  let pLenU (y : Word) := List.replicate (P.pLen y) true
  let evalP (y r π : Word) : Bool :=
    let pkt := bmTuple3 y r π; decide (bmEvaluate P.verProg pkt (P.tC * (pkt.length + 2) ^ P.tK) = some true)
  let Vex (pkt : Word) : Bool :=
    let x := fstWord pkt; let rAll := fstWord (sndWord pkt); let pAll := sndWord (sndWord pkt)
    let u := unpadU (takePrefixU (uPadU x) pAll); let pTr := dropPrefixU (uPadU x) pAll
    let y := bmTuple2 x u
    let hits := countPairBlockHits (tU x) (maxRU x) (maxPU x)
      (fun rB pB => evalP y (takePrefixU (rLenU y) rB) (takePrefixU (pLenU y) pB)) rAll pTr
    decide (t x ≤ 2 * hits.length)
  have hVexCore : CorePolyTimeFn (fun pkt => [Vex pkt]) := by
    have hx := core_fst; have huPadU := core_consBit_of (core_comp (core_polyBudget cU kU) hx) true
    have huPadU_eq : CorePolyTimeFn (fun pkt => uPadU (fstWord pkt)) :=
      huPadU.of_eq fun pkt => by simp [uPadU, uPadL, uL, List.replicate_succ]
    have htU : CorePolyTimeFn (fun pkt => tU (fstWord pkt)) :=
      (core_append (core_append (core_append huPadU_eq huPadU_eq)
        (core_append (core_append huPadU_eq huPadU_eq) (core_append huPadU_eq huPadU_eq)))
        (core_const (List.replicate 16 true))).of_eq fun pkt => by
        simp only [tU, t, uPadU, ← List.replicate_add]; congr 1; ring
    have huW := core_revW_of (core_tailW_of (core_revW_of (core_trimZerosW_of
      (core_takePrefixU_of huPadU_eq (core_snd_of core_snd)))))
    let predEx : Word → Word → Word → Bool := fun pkt rB pB =>
      let y := bmTuple2 (fstWord pkt) (unpadU (takePrefixU (uPadU (fstWord pkt)) (sndWord (sndWord pkt))))
      evalP y (takePrefixU (rLenU y) rB) (takePrefixU (pLenU y) pB)
    have hPred : CorePolyTimeFn (fun q => [predEx (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) := by
      have hqy := core_bmTuple2_of (core_fst_of core_fst) (core_comp huW core_fst)
      have hr0 := core_takePrefixU_of (core_comp (core_polyBudget P.rC P.rK) hqy) (core_fst_of core_snd)
      have hp0 := core_takePrefixU_of (core_comp (core_polyBudget P.pC P.pK) hqy) (core_snd_of core_snd)
      exact (core_pred_comp hSimP (core_bmTuple3_of hqy hr0 hp0)).of_eq fun _ => rfl
    have hHits := core_countPairBlockHits_of predEx htU (core_comp (core_polyBudget maxRC maxRK) hx)
      (core_comp (core_polyBudget maxPC maxPK) hx) (core_fst_of core_snd)
      (core_dropPrefixU_of huPadU_eq (core_snd_of core_snd)) hPred
    exact (core_lenLe_of htU (core_append hHits hHits)).of_eq fun pkt => by
      simp [Vex, predEx, tU, maxRU, maxPU, maxR, maxP, two_mul]
  obtain ⟨pEx, ctEx, ktEx, hpEx⟩ := inBM_P_of_corePolyTimeFn hVexCore
  refine ⟨{
    rC := rC', rK := rK', pC := pC', pK := pK', tC := ctEx, tK := ktEx
    verProg := pEx, c := 3 / 4, s := 1 / 4
    complete := fun x hLx => ?_, sound := fun x hLx => ?_
  }, le_rfl, le_rfl⟩
  all_goals
    classical
    set Rtot := rC' * (x.length + 1) ^ rK'
    set Ptot := pC' * (x.length + 1) ^ pK'
    have h1x : 1 ≤ x.length + 1 := Nat.succ_pos _
    have htLe : t x ≤ (6 * (cU + 1) + 16) * (x.length + 1) ^ kU := by
      have : 1 ≤ (x.length + 1) ^ kU := Nat.one_le_pow _ _ h1x; dsimp only [t, uPadL, uL]; nlinarith
    have hRle : t x * maxR x ≤ Rtot := by
      calc _ ≤ ((6 * (cU + 1) + 16) * (x.length + 1) ^ kU) * (maxRC * (x.length + 1) ^ maxRK) :=
            Nat.mul_le_mul_right _ htLe
        _ = Rtot := by dsimp only [Rtot, rC', rK']; rw [pow_add]; ring
    have hPle : uPadL x + t x * maxP x ≤ Ptot := by
      have h1u : uPadL x ≤ (cU + 1) * (x.length + 1) ^ pK' := by
        have h1 : 1 ≤ (x.length + 1) ^ kU := Nat.one_le_pow _ _ h1x
        have : uPadL x ≤ (cU + 1) * (x.length + 1) ^ kU := by dsimp only [uPadL, uL]; nlinarith
        exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x (le_max_left _ _)))
      have h2p : t x * maxP x ≤ (6 * (cU + 1) + 16) * maxPC * (x.length + 1) ^ pK' := by
        calc _ ≤ ((6 * (cU + 1) + 16) * (x.length + 1) ^ kU) * (maxPC * (x.length + 1) ^ maxPK) :=
              Nat.mul_le_mul_right _ htLe
          _ = (6 * (cU + 1) + 16) * maxPC * (x.length + 1) ^ (kU + maxPK) := by rw [pow_add]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1x (le_max_right _ _))
      have hEx : Ptot = (cU + 1) * (x.length + 1) ^ pK' + (6 * (cU + 1) + 16) * maxPC * (x.length + 1) ^ pK' := by
        dsimp only [Ptot, pC']; ring
      omega
    let eRPad := bwordSplitPadEquiv hRle
    let eRBlk := bwordSplitBlocksEquiv (t x) (maxR x)
    let ePPad := bwordSplitPadEquiv hPle
    let eP12 := bwordSplitPadEquiv (Nat.le_add_right (uPadL x) (t x * maxP x))
    let ePBlk := bwordSplitBlocksEquiv (t x) (maxP x)
    let getU (π : BWord Ptot) : BWord (uPadL x) := (eP12 (ePPad π).1).1
    let getPs (π : BWord Ptot) : Fin (t x) → BWord (maxP x) :=
      ePBlk (fun i => (eP12 (ePPad π).1).2 ⟨i.val, by omega⟩)
    have hVex_iff : ∀ (r : BWord Rtot) (π : BWord Ptot),
        let u := unpadU (List.ofFn (getU π)); let y := bmTuple2 x u
        (let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
         bmEvaluate pEx pkt (ctEx * (pkt.length + 2) ^ ktEx) = some true) ↔
        t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
          evalP y (takePrefixU (rLenU y) (List.ofFn (eRBlk (eRPad r).1 j)))
            (takePrefixU (pLenU y) (List.ofFn (getPs π j))) = true).card := by
      intro r π u y
      dsimp only
      rw [hpEx, Option.some.injEq]
      simp only [Vex, bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
      have hrOf : List.ofFn r =
          (List.ofFn fun j => List.ofFn (eRBlk (eRPad r).1 j)).flatten ++ List.ofFn (eRPad r).2 := by
        rw [ofFn_bwordSplitPadEquiv hRle r, ofFn_bwordSplitBlocksEquiv, Equiv.symm_apply_apply]
      have hpOf : List.ofFn π = List.ofFn (getU π) ++
          ((List.ofFn fun j => List.ofFn (getPs π j)).flatten ++ List.ofFn (ePPad π).2) := by
        rw [ofFn_bwordSplitPadEquiv hPle π, ofFn_bwordSplitPadEquiv (Nat.le_add_right _ _) (ePPad π).1,
          List.append_assoc, ofFn_bwordSplitBlocksEquiv]
        refine congrArg (List.ofFn (getU π) ++ ·) (congrArg (· ++ List.ofFn (ePPad π).2) ?_)
        apply List.ext_getElem (by simp)
        intro i _ _
        simp only [List.getElem_ofFn, getPs, ePBlk, Equiv.symm_apply_apply]; rfl
      have htkU : takePrefixU (uPadU x) (List.ofFn π) = List.ofFn (getU π) := by
        rw [hpOf, takePrefixU_eq_take, show (uPadU x).length = uPadL x by simp [uPadU],
          List.take_left' (by rw [List.length_ofFn])]
      have hdrU : dropPrefixU (uPadU x) (List.ofFn π) =
          (List.ofFn fun j => List.ofFn (getPs π j)).flatten ++ List.ofFn (ePPad π).2 := by
        rw [hpOf, dropPrefixU_eq_drop, show (uPadU x).length = uPadL x by simp [uPadU],
          List.drop_left' (by rw [List.length_ofFn])]
      rw [hrOf, htkU, hdrU]
      have hcnt := countPairBlockHits_spec
        (fun rB pB => evalP y (takePrefixU (rLenU y) rB) (takePrefixU (pLenU y) pB))
        (eRBlk (eRPad r).1) (getPs π) (List.ofFn (eRPad r).2) (List.ofFn (ePPad π).2)
      dsimp only [tU, maxRU, maxPU]; rw [hcnt]
    let hasWitU (u : Word) (r0 : BWord (maxR x)) : Bool :=
      let y := bmTuple2 x u
      decide (∃ π0 : BWord (maxP x),
        evalP y (takePrefixU (rLenU y) (List.ofFn r0)) (takePrefixU (pLenU y) (List.ofFn π0)) = true)
    have hPadFrac : ∀ (u : Word) (hu : u.length ≤ uL x),
        ((Finset.univ.filter fun r0 : BWord (maxR x) => hasWitU u r0 = true).card : ℚ) / (2 ^ maxR x : ℚ) =
        ((Finset.univ.filter fun r : BWord (P.rLen (bmTuple2 x u)) =>
          ∃ π : BWord (P.pLen (bmTuple2 x u)), evalP (bmTuple2 x u) (List.ofFn r) (List.ofFn π) = true).card : ℚ) /
          (2 ^ P.rLen (bmTuple2 x u) : ℚ) := by
      intro u hu; let y := bmTuple2 x u; have hrLe := hRmax x u hu; have hpLe := hPmax x u hu
      have hEq : (Finset.univ.filter fun r0 : BWord (maxR x) => hasWitU u r0 = true) =
          (Finset.univ.filter fun r0 : BWord (maxR x) =>
            ∃ π : BWord (P.pLen y), evalP y (List.ofFn (bwordSplitPadEquiv hrLe r0).1) (List.ofFn π) = true) := by
        ext r0; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasWitU, decide_eq_true_eq]
        have htkR : takePrefixU (rLenU y) (List.ofFn r0) = List.ofFn (bwordSplitPadEquiv hrLe r0).1 := by
          rw [ofFn_bwordSplitPadEquiv hrLe r0, takePrefixU_eq_take,
            show (rLenU y).length = P.rLen y by simp [rLenU],
            List.take_left' (by rw [List.length_ofFn])]
        rw [htkR]
        constructor
        · rintro ⟨π0, hπ0⟩
          have htkP : takePrefixU (pLenU y) (List.ofFn π0) = List.ofFn (bwordSplitPadEquiv hpLe π0).1 := by
            rw [ofFn_bwordSplitPadEquiv hpLe π0, takePrefixU_eq_take,
              show (pLenU y).length = P.pLen y by simp [pLenU],
              List.take_left' (by rw [List.length_ofFn])]
          exact ⟨(bwordSplitPadEquiv hpLe π0).1, htkP ▸ hπ0⟩
        · rintro ⟨π, hπ⟩
          let π0 := (bwordSplitPadEquiv hpLe).symm (π, fun _ => false)
          have htkP : takePrefixU (pLenU y) (List.ofFn π0) = List.ofFn π := by
            rw [ofFn_bwordSplitPadEquiv hpLe π0, Equiv.apply_symm_apply, takePrefixU_eq_take,
              show (pLenU y).length = P.pLen y by simp [pLenU],
              List.take_left' (by rw [List.length_ofFn])]
          exact ⟨π0, htkP.symm ▸ hπ⟩
      rw [hEq]
      exact bword_pad_frac_eq hrLe (fun r => ∃ π : BWord (P.pLen y), evalP y (List.ofFn r) (List.ofFn π) = true)
    have h78 : (7 / 8 : ℚ) ^ (t x) * (2 ^ uPadL x : ℚ) ≤ 1 / 4 := by
      have h6 : (7 / 8 : ℚ) ^ 6 * 2 ≤ 1 := by norm_num
      have h16 : (7 / 8 : ℚ) ^ 16 ≤ 1 / 4 := by norm_num
      have hpow : ((7 / 8 : ℚ) ^ 6 * 2) ^ uPadL x ≤ 1 := by
        calc _ ≤ (1 : ℚ) ^ uPadL x := pow_le_pow_left₀ (by positivity) h6 _
          _ = 1 := one_pow _
      rw [mul_pow, ← pow_mul] at hpow
      calc _ = (7 / 8 : ℚ) ^ 16 * ((7 / 8 : ℚ) ^ (6 * uPadL x) * (2 : ℚ) ^ uPadL x) := by
            dsimp only [t]; rw [pow_add]; ring
        _ ≤ (1 / 4 : ℚ) * 1 := mul_le_mul h16 hpow (by positivity) (by positivity)
        _ = 1 / 4 := mul_one _
  · simp only [decide_eq_true_eq] at hLx; rcases hLx with ⟨u, hu, hQu⟩
    let wU : BWord (uPadL x) := fun i =>
      if h1 : i.val < u.length then u[i.val]'h1 else if i.val = u.length then true else false
    have huUnpad : unpadU (List.ofFn wU) = u := hunpad_pad x u hu
    have hGood : (3 / 4 : ℚ) ≤
        ((Finset.univ.filter fun r0 : BWord (maxR x) => hasWitU u r0 = true).card : ℚ) /
        (2 ^ maxR x : ℚ) := by
      rw [hPadFrac u hu]
      have hEqF : (Finset.univ.filter fun r : BWord (P.rLen (bmTuple2 x u)) =>
            ∃ π : BWord (P.pLen (bmTuple2 x u)), evalP (bmTuple2 x u) (List.ofFn r) (List.ofFn π) = true) =
          (Finset.univ.filter fun r : BWord (P.rLen (bmTuple2 x u)) =>
            ∃ π : BWord (P.pLen (bmTuple2 x u)),
              let pkt := bmTuple3 (bmTuple2 x u) (List.ofFn r) (List.ofFn π)
              bmEvaluate P.verProg pkt (P.tC * (pkt.length + 2) ^ P.tK) = some true) := by
        ext r; simp [evalP]
      rw [hEqF]; exact hPc.trans (P.complete (bmTuple2 x u) hQu)
    have hBad :
        ((Finset.univ.filter fun r0 : BWord (maxR x) => (!hasWitU u r0) = true).card : ℚ) /
        (2 ^ maxR x : ℚ) ≤ 1 / 4 := by
      have hsum := card_filter_not_bool (hasWitU u); rw [PNP.AvoidDualGoldwasserSipserAMCore.bword_card] at hsum
      have hq := congrArg (Nat.cast (R := ℚ)) hsum; push_cast at hq
      rw [div_le_iff₀ (by positivity)]; rw [le_div_iff₀ (by positivity)] at hGood; linarith
    have hCh := chernoff_majority_quarter_le (fun r0 : BWord (maxR x) => !hasWitU u r0) hBad (t x)
    have hSub : (Finset.univ.filter fun r : BWord Rtot =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWitU u (eRBlk (eRPad r).1 j) = true).card) ⊆
        (Finset.univ.filter fun r : BWord Rtot => ∃ π : BWord Ptot,
          let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
          bmEvaluate pEx pkt (ctEx * (pkt.length + 2) ^ ktEx) = some true) := by
      intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hch : ∀ j : Fin (t x), ∃ π0 : BWord (maxP x),
          hasWitU u (eRBlk (eRPad r).1 j) = true →
          evalP (bmTuple2 x u) (takePrefixU (rLenU (bmTuple2 x u)) (List.ofFn (eRBlk (eRPad r).1 j)))
            (takePrefixU (pLenU (bmTuple2 x u)) (List.ofFn π0)) = true := fun j => by
        by_cases hw : hasWitU u (eRBlk (eRPad r).1 j) = true
        · rcases (decide_eq_true_eq.mp hw) with ⟨π0, hπ0⟩; exact ⟨π0, fun _ => hπ0⟩
        · exact ⟨fun _ => false, fun h => absurd h hw⟩
      choose πs hπs using hch
      let zP : BWord (uPadL x + t x * maxP x) :=
        eP12.symm (wU, fun i => (ePBlk.symm πs) ⟨i.val, by omega⟩)
      let π : BWord Ptot := ePPad.symm (zP, fun _ => false)
      have hgu : getU π = wU := by simp [getU, π, zP, ePPad, eP12]
      have hgp : getPs π = πs := by
        have : (fun i : Fin (t x * maxP x) => (eP12 (ePPad π).1).2 ⟨i.val, by omega⟩) = ePBlk.symm πs := by
          funext i; simp [π, zP, ePPad, eP12]
        simp [getPs, this]
      refine ⟨π, (hVex_iff r π).mpr ?_⟩
      rw [hgu, huUnpad, hgp]
      exact le_trans hr (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hπs j hj))
    have hSubQ : ((Finset.univ.filter fun r : BWord Rtot =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWitU u (eRBlk (eRPad r).1 j) = true).card).card : ℚ) ≤
        ((Finset.univ.filter fun r : BWord Rtot => ∃ π : BWord Ptot,
          let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
          bmEvaluate pEx pkt (ctEx * (pkt.length + 2) ^ ktEx) = some true).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hSub
    dsimp only
    refine le_trans ?_ (div_le_div_of_nonneg_right hSubQ (by positivity))
    rw [bword_pad_frac_eq hRle
      (fun z => t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWitU u (eRBlk z j) = true).card)]
    have hcard : (Finset.univ.filter fun z : BWord (t x * maxR x) =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWitU u (eRBlk z j) = true).card).card =
        (Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWitU u (rs j) = true).card).card :=
      Finset.card_bij (fun z _ => eRBlk z) (fun _ hz => by simpa using hz)
        (fun _ _ _ _ h => eRBlk.injective h)
        (fun rs hrs => ⟨eRBlk.symm rs, by simpa using hrs, eRBlk.apply_symm_apply rs⟩)
    have hpow : (2 ^ (t x * maxR x) : ℚ) = (2 ^ maxR x : ℚ) ^ (t x) := by
      have : 2 ^ (t x * maxR x) = (2 ^ maxR x) ^ (t x) := by rw [← pow_mul, Nat.mul_comm]
      exact_mod_cast this
    rw [hcard, hpow]
    have htot := congrArg (Nat.cast (R := ℚ))
      (card_filter_add_not (fun rs : Fin (t x) → BWord (maxR x) =>
        t x ≤ 2 * (Finset.univ.filter fun j => hasWitU u (rs j) = true).card))
    simp only [Nat.cast_add, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at htot
    have hFail : ((Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
        ¬ (t x ≤ 2 * (Finset.univ.filter fun j => hasWitU u (rs j) = true).card)).card : ℚ) /
        ((2 ^ maxR x : ℚ) ^ (t x)) ≤ 1 / 4 := by
      have h78le : (7 / 8 : ℚ) ^ (t x) ≤ 1 / 4 := by
        have h1 : (1 : ℚ) ≤ (2 ^ uPadL x : ℚ) := by exact_mod_cast Nat.one_le_two_pow
        nlinarith [show (0 : ℚ) ≤ (7 / 8 : ℚ) ^ (t x) by positivity]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (hCh.trans h78le)
      exact_mod_cast Finset.card_le_card fun rs hrs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
        have hsum := card_filter_not_bool (fun j : Fin (t x) => hasWitU u (rs j))
        rw [Fintype.card_fin] at hsum; omega
    have hpos : (0 : ℚ) < (2 ^ maxR x : ℚ) ^ (t x) := by positivity
    rw [div_le_iff₀ hpos] at hFail; rw [le_div_iff₀ hpos]; linarith
  · simp only [decide_eq_false_iff_not] at hLx; push Not at hLx
    have hSub : (Finset.univ.filter fun r : BWord Rtot => ∃ π : BWord Ptot,
          let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
          bmEvaluate pEx pkt (ctEx * (pkt.length + 2) ^ ktEx) = some true) ⊆
        (Finset.univ.filter fun r : BWord Rtot => ∃ wU : BWord (uPadL x),
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            hasWitU (unpadU (List.ofFn wU)) (eRBlk (eRPad r).1 j) = true).card) := by
      intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with ⟨π, hπ⟩; have hmaj := (hVex_iff r π).mp hπ
      refine ⟨getU π, le_trans hmaj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact decide_eq_true ⟨getPs π j, hj⟩
    have hSubQ : ((Finset.univ.filter fun r : BWord Rtot => ∃ π : BWord Ptot,
          let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
          bmEvaluate pEx pkt (ctEx * (pkt.length + 2) ^ ktEx) = some true).card : ℚ) ≤
        ((Finset.univ.filter fun r : BWord Rtot => ∃ wU : BWord (uPadL x),
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            hasWitU (unpadU (List.ofFn wU)) (eRBlk (eRPad r).1 j) = true).card).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hSub
    dsimp only
    refine le_trans (div_le_div_of_nonneg_right hSubQ (by positivity)) ?_
    rw [bword_pad_frac_eq hRle (fun z => ∃ wU : BWord (uPadL x),
      t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => hasWitU (unpadU (List.ofFn wU)) (eRBlk z j) = true).card)]
    have hcard : (Finset.univ.filter fun z : BWord (t x * maxR x) => ∃ wU : BWord (uPadL x),
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            hasWitU (unpadU (List.ofFn wU)) (eRBlk z j) = true).card).card ≤
        ∑ wU : BWord (uPadL x), (Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            hasWitU (unpadU (List.ofFn wU)) (rs j) = true).card).card := by
      have h1 : (Finset.univ.filter fun z : BWord (t x * maxR x) => ∃ wU : BWord (uPadL x),
            t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
              hasWitU (unpadU (List.ofFn wU)) (eRBlk z j) = true).card).card =
          (Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) => ∃ wU : BWord (uPadL x),
            t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
              hasWitU (unpadU (List.ofFn wU)) (rs j) = true).card).card :=
        Finset.card_bij (fun z _ => eRBlk z) (fun _ hz => by simpa using hz)
          (fun _ _ _ _ h => eRBlk.injective h)
          (fun rs hrs => ⟨eRBlk.symm rs, by simpa using hrs, eRBlk.apply_symm_apply rs⟩)
      rw [h1]
      refine le_trans (Finset.card_le_card fun rs hrs => ?_) Finset.card_biUnion_le
      rcases (Finset.mem_filter.mp hrs).2 with ⟨wU, hwU⟩
      exact Finset.mem_biUnion.mpr ⟨wU, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩⟩
    have hpow : (2 ^ (t x * maxR x) : ℚ) = (2 ^ maxR x : ℚ) ^ (t x) := by
      have : 2 ^ (t x * maxR x) = (2 ^ maxR x) ^ (t x) := by rw [← pow_mul, Nat.mul_comm]
      exact_mod_cast this
    rw [hpow, div_le_iff₀ (by positivity)]
    have hcardQ : ((Finset.univ.filter fun z : BWord (t x * maxR x) => ∃ wU : BWord (uPadL x),
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            hasWitU (unpadU (List.ofFn wU)) (eRBlk z j) = true).card).card : ℚ) ≤
        ((∑ wU : BWord (uPadL x), (Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
          t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            hasWitU (unpadU (List.ofFn wU)) (rs j) = true).card).card : Nat) : ℚ) :=
      Nat.cast_le.mpr hcard
    refine le_trans hcardQ ?_
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _wU : BWord (uPadL x), ((7 / 8 : ℚ) ^ (t x) * (2 ^ maxR x : ℚ) ^ (t x)) :=
          Finset.sum_le_sum fun wU _ => by
            have hu := hunpad_len x wU
            have hQf : Q (bmTuple2 x (unpadU (List.ofFn wU))) = false := Bool.eq_false_iff.mpr (hLx _ hu)
            have hBadU : ((Finset.univ.filter fun r0 : BWord (maxR x) =>
                hasWitU (unpadU (List.ofFn wU)) r0 = true).card : ℚ) / (2 ^ maxR x : ℚ) ≤ 1 / 4 := by
              rw [hPadFrac _ hu]
              have hEqF : (Finset.univ.filter fun r : BWord (P.rLen (bmTuple2 x (unpadU (List.ofFn wU)))) =>
                    ∃ π : BWord (P.pLen (bmTuple2 x (unpadU (List.ofFn wU)))),
                      evalP (bmTuple2 x (unpadU (List.ofFn wU))) (List.ofFn r) (List.ofFn π) = true) =
                  (Finset.univ.filter fun r : BWord (P.rLen (bmTuple2 x (unpadU (List.ofFn wU)))) =>
                    ∃ π : BWord (P.pLen (bmTuple2 x (unpadU (List.ofFn wU)))),
                      let pkt := bmTuple3 (bmTuple2 x (unpadU (List.ofFn wU))) (List.ofFn r) (List.ofFn π)
                      bmEvaluate P.verProg pkt (P.tC * (pkt.length + 2) ^ P.tK) = some true) := by
                ext r; simp [evalP]
              rw [hEqF]; exact (P.sound _ hQf).trans hPs
            exact (div_le_iff₀ (by positivity)).mp (chernoff_majority_quarter_le _ hBadU (t x))
      _ = ((7 / 8 : ℚ) ^ (t x) * (2 ^ uPadL x : ℚ)) * (2 ^ maxR x : ℚ) ^ (t x) := by
          rw [Finset.sum_const, Finset.card_univ,
            PNP.AvoidDualGoldwasserSipserAMCore.bword_card, nsmul_eq_mul]; simp; ring
      _ ≤ (1 / 4 : ℚ) * (2 ^ maxR x : ℚ) ^ (t x) := mul_le_mul_of_nonneg_right h78 (by positivity)

/-- **Machine-Compiled Boppana–Håstad–Zachos Theorem (`clocked_coNP_in_am_collapses_sigma2_pi2`):**
If every language in `InBM_CoNP` lies in `InClockedAM`, then `InBM_Sigma2 = InBM_Pi2`. -/
theorem clocked_coNP_in_am_collapses_sigma2_pi2
    (hCoNPInAM : ∀ L : Word → Bool, InBM_CoNP L → InClockedAM L) :
    (∀ L : Word → Bool, InBM_Sigma2 L → InBM_Pi2 L) ∧
    (∀ L : Word → Bool, InBM_Pi2 L → InBM_Sigma2 L) := by
  have hS2P : ∀ L : Word → Bool, InBM_Sigma2 L → InBM_Pi2 L := by
    intro L ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
    let Inner : Word → Bool := fun y =>
      letI := Classical.propDecidable
      decide (∀ v : Word, v.length ≤ c₂ * ((fstWord y).length + 1) ^ k₂ →
        let pkt := bmTuple3 (fstWord y) (sndWord y) v
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true)
    have hInnerCoNP : InBM_CoNP Inner := by
      have hSim := core_bmEvaluate_eq_some_true p ct kt
      let Vnot (y v : Word) : Bool :=
        decide (v.length ≤ c₂ * ((fstWord y).length + 1) ^ k₂) &&
        !(decide (bmEvaluate p (bmTuple3 (fstWord y) (sndWord y) v)
          (ct * ((bmTuple3 (fstWord y) (sndWord y) v).length + 2) ^ kt) = some true))
      have hVcore : CorePolyTimeFn (fun pkt => [Vnot (fstWord pkt) (sndWord pkt)]) := by
        have hy := core_fst; have hv := core_snd
        have hvLe : CorePolyTimeFn (fun pkt =>
            [decide ((sndWord pkt).length ≤ c₂ * ((fstWord (fstWord pkt)).length + 1) ^ k₂)]) :=
          (core_lenLe_of hv (core_comp (core_polyBudget c₂ k₂) (core_fst_of hy))).of_eq fun _ => by simp
        exact (core_andW hvLe (core_notW
          (core_pred_comp hSim (core_bmTuple3_of (core_fst_of hy) (core_snd_of hy) hv)))).of_eq fun _ => rfl
      refine inBM_NP_of_corePolyTimeFn (c₁ := c₂) (k₁ := k₂) hVcore fun y => ?_
      have hle := fstWord_length_le y
      have hneg : ((!Inner y) = true) ↔ ¬ (Inner y = true) := by cases Inner y <;> simp
      rw [hneg]; simp only [Inner, decide_eq_true_eq]; push Not
      constructor
      · rintro ⟨v, hv, hne⟩
        refine ⟨v, le_trans hv (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) k₂)), ?_⟩
        simp only [Vnot, hv, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
        exact hne
      · rintro ⟨v, _, hv⟩
        simp only [Vnot, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hv
        exact ⟨v, hv.1, hv.2⟩
    have hExAM := clocked_exists_am_to_inClockedAM (cU := c₁) (kU := k₁) (hCoNPInAM Inner hInnerCoNP)
    have hEqL : (fun x : Word => letI := Classical.propDecidable
        decide (∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧ Inner (bmTuple2 x u) = true)) = L := by
      funext x; apply Bool.eq_iff_iff.mpr
      classical
      rw [decide_eq_true_eq, hp x]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      simp only [Inner, decide_eq_true_eq, bmTuple2_eq_pairWord, fstWord_pairWord, sndWord_pairWord]
    rw [hEqL] at hExAM; exact clocked_inAM_subset_inBM_Pi2 hExAM
  refine ⟨hS2P, fun L hPi => ?_⟩
  have hS2 := (inBM_Sigma2_not_iff_inBM_Pi2 _).mpr (hS2P _ ((inBM_Sigma2_not_iff_inBM_Pi2 L).mpr hPi))
  have hEq : (fun x : Word => !(!(L x))) = L := by funext x; simp
  rwa [hEq] at hS2

/-- **Machine-Compiled Full Polynomial Hierarchy Collapse (`clocked_coNP_in_am_collapses_ph`):**
If `InBM_CoNP ⊆ InClockedAM`, then EVERY level `k : Nat` of `InClockedSigmaPK k` and
`InClockedPiPK k` collapses into `InBM_Sigma2 ∩ InBM_Pi2`. -/
theorem clocked_coNP_in_am_collapses_ph
    (hCoNPInAM : ∀ L : Word → Bool, InBM_CoNP L → InClockedAM L) :
    ∀ (k : Nat) (L : Word → Bool),
      (InClockedSigmaPK k L ∨ InClockedPiPK k L) → InBM_Sigma2 L ∧ InBM_Pi2 L := by
  have h2 := clocked_coNP_in_am_collapses_sigma2_pi2 hCoNPInAM
  intro k; induction k with
  | zero =>
    intro L hL
    have hS : InBM_Sigma2 L :=
      inBM_Sigma2_of_corePolyTimeFn (c₁ := 0) (k₁ := 0) (c₂ := 0) (k₂ := 0) (V := fun x _ _ => L x)
        (core_comp (inBM_P_to_corePolyTimeFn (hL.elim id id)) core_fst) fun x =>
        ⟨fun h => ⟨[], by simp, fun _ _ => h⟩, fun ⟨_, _, h⟩ => h [] (by simp)⟩
    exact ⟨hS, h2.1 L hS⟩
  | succ k ih =>
    intro L hL
    rcases hL with ⟨c₁, k₁, Q, hQ, hspec⟩ | ⟨c₁, k₁, Q, hQ, hspec⟩
    · have hEx := exists_inBM_Sigma2_to_inBM_Sigma2 (cW := c₁) (kW := k₁) (ih Q (Or.inr hQ)).1
      have hEq : (fun x : Word => letI := Classical.propDecidable
          decide (∃ w : Word, w.length ≤ c₁ * (x.length + 1) ^ k₁ ∧ Q (bmTuple2 x w) = true)) = L := by
        funext x; apply Bool.eq_iff_iff.mpr; simp [hspec x]
      rw [hEq] at hEx; exact ⟨hEx, h2.1 L hEx⟩
    · have hAll := forall_inBM_Pi2_to_inBM_Pi2 (cW := c₁) (kW := k₁) (ih Q (Or.inl hQ)).2
      have hEq : (fun x : Word => letI := Classical.propDecidable
          decide (∀ w : Word, w.length ≤ c₁ * (x.length + 1) ^ k₁ → Q (bmTuple2 x w) = true)) = L := by
        funext x; apply Bool.eq_iff_iff.mpr; simp [hspec x]
      rw [hEq] at hAll; exact ⟨h2.2 L hAll, hAll⟩

/-- **Anti-Collapse 1 (`clocked_avoidam_am_countable_diag`):**
There exists a language `L : Word → Bool` outside `InClockedAM`. -/
theorem clocked_avoidam_am_countable_diag : ∃ L : Word → Bool, ¬ InClockedAM L := by
  classical
  let ProtoData := Nat × Nat × Nat × Nat × Nat × Nat × PNP.BinaryMachine.Program
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ProtoData
  let acceptFrac (d : ProtoData) (x : Word) : ℚ :=
    let (rC, rK, pC, pK, tC, tK, prog) := d
    let rL := rC * (x.length + 1) ^ rK; let pL := pC * (x.length + 1) ^ pK
    ((Finset.univ.filter fun r : BWord rL => ∃ π : BWord pL,
      let pkt := bmTuple3 x (List.ofFn r) (List.ofFn π)
      bmEvaluate prog pkt (tC * (pkt.length + 2) ^ tK) = some true).card : ℚ) / (2 ^ rL : ℚ)
  let L : Word → Bool := fun x => decide (∃ d : ProtoData, enc d = x.length ∧ acceptFrac d x ≤ 1 / 4)
  refine ⟨L, ?_⟩
  rintro ⟨P, hPc, hPs⟩
  let d : ProtoData := (P.rC, P.rK, P.pC, P.pK, P.tC, P.tK, P.verProg)
  let x : Word := List.replicate (enc d) true
  have hxlen : x.length = enc d := List.length_replicate
  cases hLx : L x with
  | true =>
    have hComp : (3 / 4 : ℚ) ≤ acceptFrac d x := hPc.trans (P.complete x hLx)
    simp only [L, decide_eq_true_eq] at hLx
    rcases hLx with ⟨d', hd'eq, hLe⟩; have hdEq : d' = d := henc (hd'eq.trans hxlen); subst hdEq; linarith
  | false =>
    have hSnd : acceptFrac d x ≤ 1 / 4 := (P.sound x hLx).trans hPs
    have hT : L x = true := by simp only [L, decide_eq_true_eq]; exact ⟨d, hxlen.symm, hSnd⟩
    rw [hLx] at hT; simp at hT

/-- **Anti-Collapse 2 (`clocked_avoidam_ph_countable_diag`):**
For EVERY level `k : Nat`, there exists a language `L : Word → Bool` outside BOTH
`InClockedSigmaPK k` and `InClockedPiPK k`. -/
theorem clocked_avoidam_ph_countable_diag (k : Nat) :
    ∃ L : Word → Bool, ¬ InClockedSigmaPK k L ∧ ¬ InClockedPiPK k L := by
  classical
  have hCount : ∀ m : Nat,
      Countable { L : Word → Bool // InClockedSigmaPK m L } ∧
      Countable { L : Word → Bool // InClockedPiPK m L } := by
    intro m; induction m with
    | zero =>
      have hP : Countable { L : Word → Bool // InBM_P L } := by
        let f : { L : Word → Bool // InBM_P L } → PNP.BinaryMachine.Program × Nat × Nat := fun s =>
          (Classical.choose s.2, Classical.choose (Classical.choose_spec s.2),
           Classical.choose (Classical.choose_spec (Classical.choose_spec s.2)))
        refine Function.Injective.countable (f := f) fun s₁ s₂ h => ?_
        have h1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s₁.2))
        have h2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s₂.2))
        simp only [f, Prod.mk.injEq] at h; rcases h with ⟨hp, hct, hkt⟩
        apply Subtype.ext; funext x
        have e1 := h1 x; have e2 := h2 x
        have hEqBM : bmEvaluate (Classical.choose s₁.2) x
              (Classical.choose (Classical.choose_spec s₁.2) * (x.length + 2) ^
                Classical.choose (Classical.choose_spec (Classical.choose_spec s₁.2))) =
            bmEvaluate (Classical.choose s₂.2) x
              (Classical.choose (Classical.choose_spec s₂.2) * (x.length + 2) ^
                Classical.choose (Classical.choose_spec (Classical.choose_spec s₂.2))) := by
          exact congrArg₂ (fun prog fuel => bmEvaluate prog x fuel) hp
            (congrArg₂ (· * (x.length + 2) ^ ·) hct hkt)
        exact Option.some.inj (e1.symm.trans (hEqBM.trans e2))
      exact ⟨hP, hP⟩
    | succ m ih =>
      have := ih.2; have := ih.1
      have hS : Countable { L : Word → Bool // InClockedSigmaPK (m + 1) L } := by
        let f : { L : Word → Bool // InClockedSigmaPK (m + 1) L } →
            Nat × Nat × { Q : Word → Bool // InClockedPiPK m Q } := fun s =>
          (Classical.choose s.2, Classical.choose (Classical.choose_spec s.2),
           ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec s.2)),
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s.2))).1⟩)
        refine Function.Injective.countable (f := f) fun s₁ s₂ h => ?_
        have h1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s₁.2))).2
        have h2 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s₂.2))).2
        simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h; rcases h with ⟨hc, hk, hQ⟩
        apply Subtype.ext; funext x; apply Bool.eq_iff_iff.mpr; rw [h1 x, h2 x]
        refine exists_congr fun u => and_congr ?_ (by rw [hQ])
        exact Iff.of_eq (by congr 1; exact congrArg₂ (· * (x.length + 1) ^ ·) hc hk)
      have hP : Countable { L : Word → Bool // InClockedPiPK (m + 1) L } := by
        let f : { L : Word → Bool // InClockedPiPK (m + 1) L } →
            Nat × Nat × { Q : Word → Bool // InClockedSigmaPK m Q } := fun s =>
          (Classical.choose s.2, Classical.choose (Classical.choose_spec s.2),
           ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec s.2)),
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s.2))).1⟩)
        refine Function.Injective.countable (f := f) fun s₁ s₂ h => ?_
        have h1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s₁.2))).2
        have h2 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s₂.2))).2
        simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h; rcases h with ⟨hc, hk, hQ⟩
        apply Subtype.ext; funext x; apply Bool.eq_iff_iff.mpr; rw [h1 x, h2 x]
        refine forall_congr' fun u => imp_congr ?_ (by rw [hQ])
        exact Iff.of_eq (by congr 1; exact congrArg₂ (· * (x.length + 1) ^ ·) hc hk)
      exact ⟨hS, hP⟩
  have := (hCount k).1; have := (hCount k).2
  let U := { L : Word → Bool // InClockedSigmaPK k L } ⊕ { L : Word → Bool // InClockedPiPK k L }
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat U
  let evalU : U → Word → Bool | Sum.inl s => s.1 | Sum.inr s => s.1
  let Ldiag : Word → Bool := fun x =>
    if h : ∃ u : U, enc u = x.length then !(evalU (Classical.choose h) x) else false
  refine ⟨Ldiag, fun hS => ?_, fun hP => ?_⟩
  · let u : U := Sum.inl ⟨Ldiag, hS⟩; let x : Word := List.replicate (enc u) true
    have hex : ∃ u' : U, enc u' = x.length := ⟨u, List.length_replicate.symm⟩
    have hch : Classical.choose hex = u := henc ((Classical.choose_spec hex).trans List.length_replicate)
    have hEq : Ldiag x = !(Ldiag x) := by
      change (if h : ∃ u' : U, enc u' = x.length then !(evalU (Classical.choose h) x) else false) = _
      simp only [hex, ↓reduceDIte, hch]; rfl
    cases h : Ldiag x <;> simp [h] at hEq
  · let u : U := Sum.inr ⟨Ldiag, hP⟩; let x : Word := List.replicate (enc u) true
    have hex : ∃ u' : U, enc u' = x.length := ⟨u, List.length_replicate.symm⟩
    have hch : Classical.choose hex = u := henc ((Classical.choose_spec hex).trans List.length_replicate)
    have hEq : Ldiag x = !(Ldiag x) := by
      change (if h : ∃ u' : U, enc u' = x.length then !(evalU (Classical.choose h) x) else false) = _
      simp only [hex, ↓reduceDIte, hch]; rfl
    cases h : Ldiag x <;> simp [h] at hEq

/-- **Concrete `c4Test` (`4 → 5`) Clocked `AM` Witness (`clocked_c4Test_avoid_am_witness`):**
Compiles `c4Test : BWord 4 → BWord 5` into a concrete `ClockedOneQueryAvoidRed` for the non-empty
word language `L_nonempty x = !x.isEmpty`, yielding a genuine `ClockedAMProto` with `k = 4`
(`16/32` avoiding strings, soundness error `1 / 16 < 1 / 3`) alongside `c4Test_oneQuery_cover_decide`. -/
theorem clocked_c4Test_avoid_am_witness :
    InClockedAMWith 1 (1 / 16) (fun x : Word => !x.isEmpty) ∧
    (Finset.univ.filter fun y : BWord 5 => AvoidWitness c4Test y).card = 16 ∧
    (Finset.univ.filter fun y : BWord 5 =>
      y ∈ rangeFinset c4Test ∨ AvoidWitness c4Test y).card = 32 := by
  let c4Word (w : Word) : Word :=
    let b0 := w.headD false; let b1 := w.tail.headD false
    let b2 := w.tail.tail.headD false; let b3 := w.tail.tail.tail.headD false
    [b0, b1, b2, b3, xor (xor b0 b1) (xor b2 b3)]
  have hc4Core : CorePolyTimeFn (fun pkt => c4Word (sndWord pkt)) := by
    have hw := core_snd
    have hb0 := core_headBool_of hw; have hb1 := core_headBool_of (core_tailW_of hw)
    have hb2 := core_headBool_of (core_tailW_of (core_tailW_of hw))
    have hb3 := core_headBool_of (core_tailW_of (core_tailW_of (core_tailW_of hw)))
    have hpar := core_xorW (core_xorW hb0 hb1) (core_xorW hb2 hb3)
    exact (core_append hb0 (core_append hb1 (core_append hb2 (core_append hb3 hpar)))).of_eq fun _ => by
      simp [c4Word]
  let R4 : ClockedOneQueryAvoidRed (fun x : Word => !x.isEmpty) := {
    inC := 4, inK := 0, circEval := fun _ w => c4Word w
    circEval_poly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hc4Core
    circEval_len := fun _ _ => by simp [c4Word]
    dec := fun x _ => !x.isEmpty
    dec_poly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_notW (core_isNil_of core_fst))
    correct := fun _ _ _ => rfl
  }
  have hAM := (clocked_oneQuery_avoid_in_am_inter_coam R4).1 4
  rw [show (1 / 2 : ℚ) ^ 4 = 1 / 16 by norm_num] at hAM
  exact ⟨hAM, by decide, c4Test_oneQuery_cover_decide⟩


end PNP.ClockedILW23AvoidAMAndPratt75Repair
