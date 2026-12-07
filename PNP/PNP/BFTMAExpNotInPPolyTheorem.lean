/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFTHierarchyAndCheckableExpCore
import PNP.KabanetsImpagliazzoShamirQBF
/-!
# Unconditional `MA_EXP ⊄ P/poly` Theorem (Buhrman–Fortnow–Thierauf 1998)
Formalizes the unconditional `MA_EXP ⊄ P/poly` separation over clocked `BinaryMachine`s
(only a deterministic relativized collapse oracle, not an `MA_EXP^B` one, is in `PNP.NonrelativizingSepBFT98Atlas`):
1. `tvQBF_inBM_PSPACE`: CESK evaluator in `RProg 14` via `ValPolyComp` (`tvQbfStepVal`), proving `tvQBF ∈ PSPACE`.
2. `bmPSpaceWitness_reduces_to_tvQBF` & `pspace_subset_ppoly_implies_pspace_subset_ma`: Savitch QBF reduction proving
   `PSPACE ⊆ P/poly → PSPACE ⊆ MA`.
3. `bft_1998_maexp_not_subset_ppoly` & `bft_1998_maexp_not_subset_fixed_poly_size`: unconditional `MA_EXP ⊄ P/poly`.
-/
set_option autoImplicit false
namespace PNP.BFTMAExpNotInPPolyTheorem
open PNP.BFTNonrelativizingMAExpCore PNP.BFTHierarchyAndCheckableExpCore PNP.BinaryBlock PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge PNP.UniformEPrMANearMaxCore PNP.UniformEPrMANearMaxCheck
open PNP.UniformEPrMANearMaxKannan PNP.UniformEPrMANearMaxSynth
open PNP.UniformEPrMANearMaxShamir hiding valTrue
open PNP.BinaryMachine hiding Word
open PNP.SATTimeSpaceTradeoff hiding Word
open PNP.LeivantMarionTieredPSpace hiding Word
open PNP.SanthanamMA1LowerBound hiding Word InFixedPolySize
open PNP.KabanetsImpagliazzoShamirQBF
  (valGFPolyXor vp_valGFPolyXor valGFPolyXor_nat valGFPolyScale vp_valGFPolyScale valGFPolyScale_nat
   valGFPolyMul vp_valGFPolyMul valGFPolyMul_nat valArithPoly vp_valArithPoly valArithPoly_formula)
/-! ## Section 1B: Unconditional `tvQBF ∈ PSPACE` via Stackless-Copy CESK Evaluation -/
section TvQbfInPSpace
private theorem unary_oracle_eq_sat (n : Nat) : OracleCircuit.unary n = SATCertificate.unary n := by
  induction n with
  | zero => rfl | succ n ih => simp only [OracleCircuit.unary, SATCertificate.unary, List.replicate_succ] at ih ⊢
private theorem pairWord_eq_frameWord (a b : Word) : pairWord a b = frameWord a ++ b := by
  simp only [pairWord, frameWord, unary_oracle_eq_sat]
private def valPairWord (a b : Val) : Val := valAppend (valFrameWord a) b
private theorem valPairWord_word (a b : Word) : valPairWord (wordToVal a) (wordToVal b) = wordToVal (pairWord a b) := by
  dsimp only [valPairWord]; rw [valFrameWord_word, valAppend_word, pairWord_eq_frameWord]
private theorem vp_valPairWord {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => valPairWord (f a) (g a)) := vp_map2 vp_valAppend (vp_comp vp_valFrameWord hf) hg
private def valOpVar (op : Val) : Val := match valFst op with | .nil => valSnd op | .cons _ _ => valSnd (valSnd op)
private theorem valOpVar_eq (op : ShamirOp) : valOpVar (shamirOpToVal op) = natToVal op.var := by cases op <;> rfl
private theorem vp_valOpVar : ValPolyComp valOpVar := vp_ite vp_fst (vp_sndOf vp_snd) vp_snd
private structure CeskItem where
  tag : Nat
  pos : Nat
  xs : List Nat
  poly : List Nat
deriving DecidableEq
private def ceskEncodePoly (wLen : Nat) (poly : List Nat) : Word :=
  frameWord (List.replicate poly.length false) ++ encodeNatVec wLen poly
private def encodeCeskItem (stepPosW wLen : Nat) (it : CeskItem) : Word :=
  natToWord 5 it.tag ++ natToWord stepPosW it.pos ++ encodeNatVec wLen it.xs ++ ceskEncodePoly wLen it.poly
private def decodeCeskItem (stepPosW n wLen : Nat) (st : Word) : Option (CeskItem × Word) :=
  match takeNatField 5 st with
  | none => none
  | some (tag, r1) => match takeNatField stepPosW r1 with
    | none => none
    | some (pos, r2) => match decodeNatVec n wLen r2 with
      | none => none
      | some (xs, r3) => match unframeWord r3 with
        | none => none
        | some (lenBits, r4) => match decodeNatVec lenBits.length wLen r4 with
          | none => none
          | some (poly, rest) => some (⟨tag, pos, xs, poly⟩, rest)
private theorem decodeCeskItem_encodeCeskItem {stepPosW n wLen : Nat} {it : CeskItem}
    (htag : it.tag < 32) (hpos : it.pos < 2 ^ stepPosW) (hxs : it.xs.length = n)
    (hxb : ∀ x ∈ it.xs, x < 2 ^ wLen) (hpb : ∀ c ∈ it.poly, c < 2 ^ wLen) (tail : Word) :
    decodeCeskItem stepPosW n wLen (encodeCeskItem stepPosW wLen it ++ tail) = some (it, tail) := by
  rcases it with ⟨tag, pos, xs, poly⟩; simp only [encodeCeskItem, ceskEncodePoly, List.append_assoc, decodeCeskItem]
  rw [takeNatField_encode (by omega : tag < 2 ^ 5)]; simp only; rw [takeNatField_encode hpos]; simp only
  rw [decodeNatVec_encode_of_len n wLen xs hxs hxb]; simp only
  rw [unframeWord_frameWord]; simp only [List.length_replicate]; rw [decodeNatVec_encode wLen poly hpb]
private def valEncodeCeskItem (stepPosU wLenU it : Val) : Val :=
  let r1 := valSnd it; let r2 := valSnd r1; let poly := valSnd r2
  valAppend (valNatToWordBy (unaryVal 5) (valFst it)) (valAppend (valNatToWordBy stepPosU (valFst r1))
    (valAppend (valEncodeNatVecBy wLenU (valFst r2)) (valAppend (valFrameWord (valReplicateBy poly .nil))
        (valEncodeNatVecBy wLenU poly))))
private theorem valEncodeCeskItem_eq {stepPosW wLen : Nat} (stepPosU wLenU : Val)
    (hsU : valSpineLen stepPosU = stepPosW) (hwU : valSpineLen wLenU = wLen) (it : CeskItem) :
    valEncodeCeskItem stepPosU wLenU (.cons (natToVal it.tag) (.cons (natToVal it.pos)
        (.cons (listToVal natToVal it.xs) (listToVal natToVal it.poly)))) =
      wordToVal (encodeCeskItem stepPosW wLen it) := by
  dsimp only [valEncodeCeskItem, valFst, valSnd, encodeCeskItem, ceskEncodePoly]
  have hp_len : valSpineLen (listToVal natToVal it.poly) = it.poly.length := by rw [valSpineLen_listToVal]
  have hrep : valReplicateBy (listToVal natToVal it.poly) .nil = wordToVal (List.replicate it.poly.length false) :=
    by simpa [hp_len, boolToVal] using valReplicateBy_bool (listToVal natToVal it.poly) false
  rw [hrep, valFrameWord_word, valNatToWordBy_nat, valSpineLen_unaryVal, valNatToWordBy_nat, hsU,
    valEncodeNatVecBy_list, hwU, valEncodeNatVecBy_list, hwU, valAppend_word, valAppend_word, valAppend_word,
    valAppend_word]
  simp only [List.append_assoc]
private theorem vp_valEncodeCeskItem {stepPosU wLenU it : Val → Val}
    (hs : ValPolyComp stepPosU) (hw : ValPolyComp wLenU) (hit : ValPolyComp it) :
    ValPolyComp (fun a => valEncodeCeskItem (stepPosU a) (wLenU a) (it a)) :=
  vp_let (vp_comp vp_valFrameWord (vp_map2 vp_valReplicateBy (vp_sndOf (vp_sndOf (vp_sndOf hit))) (vp_const .nil)))
    (vp_map2 vp_valAppend (vp_map2 vp_valNatToWordBy (vp_const (unaryVal 5)) (vp_fstOf (vp_comp hit vp_snd)))
      (vp_map2 vp_valAppend (vp_map2 vp_valNatToWordBy (vp_comp hs vp_snd) (vp_fstOf (vp_sndOf (vp_comp hit vp_snd))))
        (vp_map2 vp_valAppend (vp_map2 vp_valEncodeNatVecBy (vp_comp hw vp_snd)
            (vp_fstOf (vp_sndOf (vp_sndOf (vp_comp hit vp_snd)))))
          (vp_map2 vp_valAppend vp_fst (vp_map2 vp_valEncodeNatVecBy (vp_comp hw vp_snd)
            (vp_sndOf (vp_sndOf (vp_sndOf (vp_comp hit vp_snd)))))))))
private def valDecodeCeskItem (stepPosU qs wLenU st : Val) : Val :=
  match valTakeNatFieldBy (unaryVal 5) st with
  | .nil => .nil
  | .cons _ p1 => match valTakeNatFieldBy stepPosU (valSnd p1) with
    | .nil => .nil
    | .cons _ p2 => match valDecodeNatVecBy qs wLenU (valSnd p2) with
      | .nil => .nil
      | .cons _ p3 => match valUnframeWord (valSnd p3) with
        | .nil => .nil
        | .cons _ p4 => match valDecodeNatVecBy (valFst p4) wLenU (valSnd p4) with
          | .nil => .nil
          | .cons _ p5 => .cons .nil (.cons (valFst p1) (.cons (valFst p2) (.cons (valFst p3)
              (.cons (valFst p5) (valSnd p5)))))
private theorem valDecodeCeskItem_word {stepPosW wLen : Nat} (stepPosU wLenU : Val)
    (hsU : valSpineLen stepPosU = stepPosW) (hwU : valSpineLen wLenU = wLen) (qs : List Bool) (st : Word) :
    valDecodeCeskItem stepPosU (wordToVal qs) wLenU (wordToVal st) =
      optToVal (fun p : CeskItem × Word => .cons (natToVal p.1.tag) (.cons (natToVal p.1.pos)
          (.cons (listToVal natToVal p.1.xs) (.cons (listToVal natToVal p.1.poly) (wordToVal p.2)))))
        (decodeCeskItem stepPosW qs.length wLen st) := by
  have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl; have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
  dsimp only [valDecodeCeskItem, decodeCeskItem]; rw [valTakeNatFieldBy_word, valSpineLen_unaryVal]
  cases takeNatField 5 st with | none => rfl | some p1 =>
  rcases p1 with ⟨tag, r1⟩; simp only [optToVal, hF, hS]; rw [valTakeNatFieldBy_word, hsU]
  cases takeNatField stepPosW r1 with | none => rfl | some p2 =>
  rcases p2 with ⟨pos, r2⟩; simp only [optToVal, hF, hS]; rw [valDecodeNatVecBy_word, valSpineLen_wordToVal, hwU]
  cases decodeNatVec qs.length wLen r2 with | none => rfl | some p3 =>
  rcases p3 with ⟨xs, r3⟩; simp only [optToVal, hF, hS]; rw [valUnframeWord_word]
  cases unframeWord r3 with | none => rfl | some p4 =>
  rcases p4 with ⟨lenBits, r4⟩; simp only [optToVal, hF, hS]; rw [valDecodeNatVecBy_word, valSpineLen_wordToVal, hwU]
  cases decodeNatVec lenBits.length wLen r4 with | none => rfl | some p5 => rcases p5 with ⟨poly, rest⟩; rfl
private theorem vp_valDecodeCeskItem {stepPosU qs wLenU st : Val → Val}
    (hs : ValPolyComp stepPosU) (hqs : ValPolyComp qs) (hw : ValPolyComp wLenU) (hst : ValPolyComp st) :
    ValPolyComp (fun a => valDecodeCeskItem (stepPosU a) (qs a) (wLenU a) (st a)) := by
  have hcomp := vp_opt_bind (vp_map2 vp_valTakeNatFieldBy (vp_const (unaryVal 5)) hst)
    (vp_opt_bind (vp_map2 vp_valTakeNatFieldBy (vp_comp hs vp_snd) (vp_sndOf vp_fst))
      (vp_opt_bind (vp_map3 vp_valDecodeNatVecBy (vp_comp hqs vp_t2) (vp_comp hw vp_t2) (vp_sndOf vp_fst))
        (vp_opt_bind (vp_comp vp_valUnframeWord (vp_sndOf vp_fst))
          (vp_opt_bind (vp_map3 vp_valDecodeNatVecBy (vp_fstOf vp_fst) (vp_comp hw vp_t4) (vp_sndOf vp_fst))
            (vp_pair (vp_const .nil) (vp_pair (vp_fstOf (vp_fstOf vp_t4))
              (vp_pair (vp_fstOf vp_p4) (vp_pair (vp_fstOf vp_p3) (vp_pair (vp_fstOf vp_fst) (vp_sndOf vp_fst))))))))))
  exact valPolyComp_congr (fun a => by
    dsimp only [valDecodeCeskItem, valFst, valSnd]; cases valTakeNatFieldBy (unaryVal 5) (st a) with
    | nil => rfl | cons _ p1 => cases valTakeNatFieldBy (stepPosU a) (valSnd p1) with
      | nil => rfl | cons _ p2 => cases valDecodeNatVecBy (qs a) (wLenU a) (valSnd p2) with
        | nil => rfl | cons _ p3 => cases valUnframeWord (valSnd p3) with
          | nil => rfl | cons _ p4 => cases valDecodeNatVecBy (valFst p4) (wLenU a) (valSnd p4) <;> rfl) hcomp
-- `qenv = ((qs, (f, (ops, wLenU))), ((m, (stepPosU, targetV)), (coeffIdx, bitIdx)))`.
private abbrev qQs (qe : Val) : Val := valFst (valFst qe)
private abbrev qF (qe : Val) : Val := valFst (valSnd (valFst qe))
private abbrev qOps (qe : Val) : Val := valFst (valSnd (valSnd (valFst qe)))
private abbrev qWLenU (qe : Val) : Val := valSnd (valSnd (valSnd (valFst qe)))
private abbrev qM (qe : Val) : Val := valFst (valFst (valSnd qe))
private abbrev qStepPosU (qe : Val) : Val := valFst (valSnd (valFst (valSnd qe)))
private abbrev qTargetV (qe : Val) : Val := valSnd (valSnd (valFst (valSnd qe)))
private abbrev qCoeffIdx (qe : Val) : Val := valFst (valSnd (valSnd qe))
private abbrev qBitIdx (qe : Val) : Val := valSnd (valSnd (valSnd qe))
private theorem vp_qQs : ValPolyComp qQs := vp_fstOf vp_fst
private theorem vp_qF : ValPolyComp qF := vp_fstOf (vp_sndOf vp_fst)
private theorem vp_qOps : ValPolyComp qOps := vp_fstOf (vp_sndOf (vp_sndOf vp_fst))
private theorem vp_qWLenU : ValPolyComp qWLenU := vp_sndOf (vp_sndOf (vp_sndOf vp_fst))
private theorem vp_qM : ValPolyComp qM := vp_fstOf (vp_fstOf vp_snd)
private theorem vp_qStepPosU : ValPolyComp qStepPosU := vp_fstOf (vp_sndOf (vp_fstOf vp_snd))
private theorem vp_qTargetV : ValPolyComp qTargetV := vp_sndOf (vp_sndOf (vp_fstOf vp_snd))
private theorem vp_qCoeffIdx : ValPolyComp qCoeffIdx := vp_fstOf (vp_sndOf vp_snd)
private theorem vp_qBitIdx : ValPolyComp qBitIdx := vp_sndOf (vp_sndOf vp_snd)
private def mkQEnvVal (qs f ops wLenU m targetV coeffIdx bitIdx : Val) : Val :=
  .cons (.cons qs (.cons f (.cons ops wLenU))) (.cons (.cons m (.cons (.cons .nil (valListLen ops)) targetV))
      (.cons coeffIdx bitIdx))
private theorem vp_mkQEnvVal {qs f ops wLenU m tv ci bi : Val → Val}
    (hqs : ValPolyComp qs) (hf : ValPolyComp f) (ho : ValPolyComp ops) (hw : ValPolyComp wLenU)
    (hm : ValPolyComp m) (htv : ValPolyComp tv) (hci : ValPolyComp ci) (hbi : ValPolyComp bi) :
    ValPolyComp (fun a => mkQEnvVal (qs a) (f a) (ops a) (wLenU a) (m a) (tv a) (ci a) (bi a)) :=
  vp_pair (vp_pair hqs (vp_pair hf (vp_pair ho hw)))
    (vp_pair (vp_pair hm (vp_pair (vp_pair (vp_const .nil) (vp_comp vp_valListLen ho)) htv)) (vp_pair hci hbi))
private abbrev ceskPackRes (r : Bool × Word) : Word := if r.1 then pairWord r.2 [] else pairWord [] r.2
private def ceskEvOpsStep (Q : ShamirQuery) (pos : Nat) (xs : List Nat) (rest : Word) : Bool × Word :=
  let ops := shamirOps Q.qs; let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let e := shamirExp Q.f
  if _ : pos < ops.length then
    let cTag := match ops[pos] with | .quant false _ => 4 | .quant true _ => 6 | .lin _ => 8
    (false, encodeCeskItem sp wl ⟨0, pos + 1, listUpd xs ops[pos].var 0, []⟩ ++
      encodeCeskItem sp wl ⟨cTag, pos, xs, []⟩ ++ rest)
  else (false, encodeCeskItem sp wl ⟨2, 0, xs, [arithEval e Q.f (listToFinFun xs)]⟩ ++ rest)
private def ceskEvPolyStep (Q : ShamirQuery) (pos : Nat) (xs : List Nat) (rest : Word) : Bool × Word :=
  let ops := shamirOps Q.qs; let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let e := shamirExp Q.f
  let tv := (ops.getD Q.stepIdx (.lin 0)).var; if _ : pos < ops.length then match ops[pos] with
    | .quant isEx j => if j = tv then
        (false, encodeCeskItem sp wl ⟨0, pos, xs, []⟩ ++ encodeCeskItem sp wl ⟨10, pos, xs, []⟩ ++ rest)
      else (false, encodeCeskItem sp wl ⟨1, pos + 1, listUpd xs j 0, []⟩ ++
        encodeCeskItem sp wl ⟨if !isEx then 11 else 13, pos, xs, []⟩ ++ rest)
    | .lin j => if j = tv then
        (false, encodeCeskItem sp wl ⟨0, pos + 1, listUpd xs j 0, []⟩ ++ encodeCeskItem sp wl ⟨15, pos, xs, []⟩ ++ rest)
      else (false, encodeCeskItem sp wl ⟨1, pos + 1, listUpd xs j 0, []⟩ ++
        encodeCeskItem sp wl ⟨17, pos, xs, []⟩ ++ rest)
  else (false, encodeCeskItem sp wl ⟨3, pos, xs, arithPoly e Q.f (listToFinFun xs) tv⟩ ++ rest)
private def ceskRetNatStep (Q : ShamirQuery) (poly : List Nat) (rest : Word) : Bool × Word :=
  let ops := shamirOps Q.qs; let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let e := shamirExp Q.f
  let v1 := poly.getD 0 0; match rest with
  | [] => (true, [decide (v1 = 1)])
  | _ :: _ => match decodeCeskItem sp Q.qs.length wl rest with
    | none => (true, [false])
    | some (c, r2) => let op := ops.getD c.pos (.lin 0); let c0 := c.poly.getD 0 0
      if c.tag = 4 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨5, c.pos, c.xs, [v1]⟩ ++ r2)
      else if c.tag = 5 then (false, encodeCeskItem sp wl ⟨2, 0, c.xs, [gfMul e c0 v1]⟩ ++ r2)
      else if c.tag = 6 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨7, c.pos, c.xs, [v1]⟩ ++ r2)
      else if c.tag = 7 then (false, encodeCeskItem sp wl ⟨2, 0, c.xs, [1 ^^^ gfMul e (1 ^^^ c0) (1 ^^^ v1)]⟩ ++ r2)
      else if c.tag = 8 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨9, c.pos, c.xs, [v1]⟩ ++ r2)
      else if c.tag = 9 then let xj := gfReduce e (c.xs.getD op.var 0)
        (false, encodeCeskItem sp wl ⟨2, 0, c.xs, [gfMul e (1 ^^^ xj) c0 ^^^ gfMul e xj v1]⟩ ++ r2)
      else if c.tag = 10 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, [v1]⟩ ++ r2)
      else if c.tag = 15 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨16, c.pos, c.xs, [v1]⟩ ++ r2)
      else if c.tag = 16 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, [c0, c0 ^^^ v1]⟩ ++ r2)
      else (true, [false])
private def ceskRetPolyStep (Q : ShamirQuery) (poly : List Nat) (rest : Word) : Bool × Word :=
  let ops := shamirOps Q.qs; let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let e := shamirExp Q.f
  match rest with
  | [] => (true, [(poly.getD Q.coeffIdx 0).testBit Q.bitIdx])
  | _ :: _ => match decodeCeskItem sp Q.qs.length wl rest with
    | none => (true, [false])
    | some (c, r2) => let op := ops.getD c.pos (.lin 0)
      if c.tag = 11 then (false, encodeCeskItem sp wl ⟨1, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨12, c.pos, c.xs, poly⟩ ++ r2)
      else if c.tag = 12 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, gfPolyMul e c.poly poly⟩ ++ r2)
      else if c.tag = 13 then (false, encodeCeskItem sp wl ⟨1, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨14, c.pos, c.xs, poly⟩ ++ r2)
      else if c.tag = 14 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, gfPolyXor [1]
          (gfPolyMul e (gfPolyXor [1] c.poly) (gfPolyXor [1] poly))⟩ ++ r2)
      else if c.tag = 17 then (false, encodeCeskItem sp wl ⟨1, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
          encodeCeskItem sp wl ⟨18, c.pos, c.xs, poly⟩ ++ r2)
      else if c.tag = 18 then let xj := gfReduce e (c.xs.getD op.var 0)
        (false, encodeCeskItem sp wl ⟨3, 0, c.xs,
          gfPolyXor (gfPolyScale e (1 ^^^ xj) c.poly) (gfPolyScale e xj poly)⟩ ++ r2)
      else (true, [false])
private def ceskStepQ (Q : ShamirQuery) (st : Word) : Bool × Word :=
  match decodeCeskItem (shamirStepBits Q.qs + 1) Q.qs.length (shamirWordBits Q.f) st with
  | none => (true, [false])
  | some (it, rest) => if it.tag = 0 then ceskEvOpsStep Q it.pos it.xs rest
    else if it.tag = 1 then ceskEvPolyStep Q it.pos it.xs rest
    else if it.tag = 2 then ceskRetNatStep Q it.poly rest
    else if it.tag = 3 then ceskRetPolyStep Q it.poly rest else (true, [false])
private def tvQbfStepWord (z : Word) : Word :=
  match unpairWord z with | none => pairWord [false] [] | some (y, st) => match decodeShamirQuery y with
    | none => pairWord [false] []
    | some Q => let res := ceskStepQ Q st; if res.1 then pairWord res.2 [] else pairWord [] res.2
private def ceskInitWord (Q : ShamirQuery) : Word := let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f
  if !Q.isPoly then encodeCeskItem sp wl ⟨0, 0, List.replicate Q.qs.length 0, []⟩
  else encodeCeskItem sp wl ⟨1, Q.stepIdx + 1, Q.xs, []⟩
private def tvQbfSetupWord (y : Word) : Word := let ctr := List.replicate ((y.length + 1) ^ 2 + 4) false
  match decodeShamirQuery y with | none => pairWord [] ctr | some Q => pairWord (ceskInitWord Q) ctr
private def valPush1 (qe it rest : Val) : Val := valAppend (valEncodeCeskItem (qStepPosU qe) (qWLenU qe) it) rest
private def valPush2 (qe it1 it2 rest : Val) : Val := valAppend (valEncodeCeskItem (qStepPosU qe) (qWLenU qe) it1)
    (valAppend (valEncodeCeskItem (qStepPosU qe) (qWLenU qe) it2) rest)
private theorem vp_valPush1 {qe it rest : Val → Val}
    (hq : ValPolyComp qe) (h1 : ValPolyComp it) (hr : ValPolyComp rest) :
    ValPolyComp (fun a => valPush1 (qe a) (it a) (rest a)) :=
  vp_map2 vp_valAppend (vp_valEncodeCeskItem (vp_comp vp_qStepPosU hq) (vp_comp vp_qWLenU hq) h1) hr
private theorem vp_valPush2 {qe it1 it2 rest : Val → Val}
    (hq : ValPolyComp qe) (h1 : ValPolyComp it1) (h2 : ValPolyComp it2) (hr : ValPolyComp rest) :
    ValPolyComp (fun a => valPush2 (qe a) (it1 a) (it2 a) (rest a)) :=
  vp_map2 vp_valAppend (vp_valEncodeCeskItem (vp_comp vp_qStepPosU hq) (vp_comp vp_qWLenU hq) h1)
    (vp_map2 vp_valAppend (vp_valEncodeCeskItem (vp_comp vp_qStepPosU hq) (vp_comp vp_qWLenU hq) h2) hr)
private def valCeskItem (tag pos xs poly : Val) : Val := .cons tag (.cons pos (.cons xs poly))
private theorem vp_valCeskItem {t p x y : Val → Val}
    (ht : ValPolyComp t) (hp : ValPolyComp p) (hx : ValPolyComp x) (hy : ValPolyComp y) :
    ValPolyComp (fun a => valCeskItem (t a) (p a) (x a) (y a)) := vp_pair ht (vp_pair hp (vp_pair hx hy))
private def valEqC (k : Nat) (x : Val) : Val := valNatEq (.cons x (natToVal k))
private theorem valEqC_nat (k n : Nat) : valEqC k (natToVal n) = boolToVal (decide (n = k)) := by
  dsimp only [valEqC]; rw [valNatEq_nat]
private theorem vp_valEqC (k : Nat) {x : Val → Val} (hx : ValPolyComp x) : ValPolyComp (fun a => valEqC k (x a)) :=
  vp_map2 vp_valNatEq hx (vp_const (natToVal k))
private def valRetCont (st : Val) : Val := valPairWord .nil st
private def valRetDone (b : Val) : Val := valPairWord (.cons b .nil) .nil
private def valCeskEvOps (qe pos xs rest : Val) : Val := let ops := qOps qe
  match valNatLt (.cons pos (valListLen ops)) with
  | .cons _ _ =>
    let op := valListGetDN ops pos (.cons .nil .nil); let ct := match valFst op with
    | .nil => natToVal 8 | .cons _ _ => match valFst (valSnd op) with | .nil => natToVal 4 | .cons _ _ => natToVal 6
    valRetCont (valPush2 qe (valCeskItem (natToVal 0) (valNatSucc pos) (valListUpdN xs (valOpVar op) (natToVal 0))
      (listToVal natToVal [])) (valCeskItem ct pos xs (listToVal natToVal [])) rest)
  | .nil =>
    valRetCont (valPush1 qe (valCeskItem (natToVal 2) (natToVal 0) xs (.cons (valArithEval (qM qe) xs (qF qe)) .nil))
      rest)
private def valCeskEvPoly (qe pos xs rest : Val) : Val := let ops := qOps qe; let tv := qTargetV qe
  match valNatLt (.cons pos (valListLen ops)) with
  | .cons _ _ =>
    let op := valListGetDN ops pos (.cons .nil .nil); let j := valOpVar op
    let pos1 := valNatSucc pos; let xs0 := valListUpdN xs j (natToVal 0); match valFst op with
    | .cons _ _ => match valNatEq (.cons j tv) with
      | .cons _ _ => valRetCont (valPush2 qe (valCeskItem (natToVal 0) pos xs (listToVal natToVal []))
          (valCeskItem (natToVal 10) pos xs (listToVal natToVal [])) rest)
      | .nil => valRetCont (valPush2 qe (valCeskItem (natToVal 1) pos1 xs0 (listToVal natToVal []))
          (valCeskItem (match valFst (valSnd op) with | .nil => natToVal 11 | .cons _ _ => natToVal 13) pos xs
            (listToVal natToVal [])) rest)
    | .nil => match valNatEq (.cons j tv) with
      | .cons _ _ => valRetCont (valPush2 qe (valCeskItem (natToVal 0) pos1 xs0 (listToVal natToVal []))
          (valCeskItem (natToVal 15) pos xs (listToVal natToVal [])) rest)
      | .nil => valRetCont (valPush2 qe (valCeskItem (natToVal 1) pos1 xs0 (listToVal natToVal []))
          (valCeskItem (natToVal 17) pos xs (listToVal natToVal [])) rest)
  | .nil => valRetCont (valPush1 qe (valCeskItem (natToVal 3) pos xs (valArithPoly (qM qe) xs (qF qe) tv)) rest)
private def valCeskRetNat (qe poly rest : Val) : Val := let m := qM qe; let v1 := valListGetDN poly .nil .nil
  match rest with
  | .nil => valRetDone (valEqC 1 v1)
  | .cons _ _ => match valDecodeCeskItem (qStepPosU qe) (qQs qe) (qWLenU qe) rest with
    | .nil => valRetDone .nil
    | .cons _ cAll =>
      let cTag := valFst cAll; let r1 := valSnd cAll; let cPos := valFst r1; let r2 := valSnd r1
      let cXs := valFst r2; let r3 := valSnd r2; let cPoly := valFst r3; let rest2 := valSnd r3
      let j := valOpVar (valListGetDN (qOps qe) cPos (.cons .nil .nil)); let c0 := valListGetDN cPoly .nil .nil
      let pushSnd (nTag : Val) : Val := valRetCont (valPush2 qe (valCeskItem (natToVal 0) (valNatSucc cPos)
        (valListUpdN cXs j (natToVal 1)) (listToVal natToVal []))
        (valCeskItem nTag cPos cXs (.cons v1 .nil)) rest2)
      let ret2 (ans : Val) : Val := valRetCont (valPush1 qe (valCeskItem (natToVal 2) (natToVal 0) cXs
        (.cons ans .nil)) rest2)
      let br (k : Nat) (t e : Val) : Val := match valEqC k cTag with | .cons _ _ => t | .nil => e
      br 4 (pushSnd (natToVal 5)) <| br 5 (ret2 (valGFMulM m c0 v1)) <| br 6 (pushSnd (natToVal 7)) <|
      br 7 (ret2 (valNatXor (.cons (natToVal 1) (valGFMulM m (valNatXor (.cons (natToVal 1) c0))
        (valNatXor (.cons (natToVal 1) v1)))))) <| br 8 (pushSnd (natToVal 9)) <|
      br 9 (let xj := valF2Mod (.cons (valListGetDN cXs j .nil) m)
        ret2 (valNatXor (.cons (valGFMulM m (valNatXor (.cons (natToVal 1) xj)) c0) (valGFMulM m xj v1)))) <|
      br 10 (valRetCont (valPush1 qe (valCeskItem (natToVal 3) (natToVal 0) cXs (.cons v1 .nil)) rest2)) <|
      br 15 (pushSnd (natToVal 16)) <| br 16 (valRetCont (valPush1 qe (valCeskItem (natToVal 3) (natToVal 0)
        cXs (.cons c0 (.cons (valNatXor (.cons c0 v1)) .nil))) rest2)) (valRetDone .nil)
private def valCeskRetPoly (qe poly rest : Val) : Val := let m := qM qe
  match rest with
  | .nil => valRetDone (valListGetDN (valListGetDN poly (qCoeffIdx qe) .nil) (qBitIdx qe) .nil)
  | .cons _ _ => match valDecodeCeskItem (qStepPosU qe) (qQs qe) (qWLenU qe) rest with
    | .nil => valRetDone .nil
    | .cons _ cAll =>
      let cTag := valFst cAll; let r1 := valSnd cAll; let cPos := valFst r1; let r2 := valSnd r1
      let cXs := valFst r2; let r3 := valSnd r2; let cPoly := valFst r3; let rest2 := valSnd r3
      let j := valOpVar (valListGetDN (qOps qe) cPos (.cons .nil .nil))
      let pushSnd (nTag : Val) : Val := valRetCont (valPush2 qe (valCeskItem (natToVal 1) (valNatSucc cPos)
        (valListUpdN cXs j (natToVal 1)) (listToVal natToVal [])) (valCeskItem nTag cPos cXs poly) rest2)
      let ret3 (ans : Val) : Val := valRetCont (valPush1 qe (valCeskItem (natToVal 3) (natToVal 0) cXs ans) rest2)
      let br (k : Nat) (t e : Val) : Val := match valEqC k cTag with | .cons _ _ => t | .nil => e
      let oneP := .cons (natToVal 1) .nil
      br 11 (pushSnd (natToVal 12)) <| br 12 (ret3 (valGFPolyMul m cPoly poly)) <| br 13 (pushSnd (natToVal 14)) <|
      br 14 (ret3 (valGFPolyXor m oneP (valGFPolyMul m (valGFPolyXor m oneP cPoly) (valGFPolyXor m oneP poly)))) <|
      br 17 (pushSnd (natToVal 18)) <| br 18 (let xj := valF2Mod (.cons (valListGetDN cXs j .nil) m)
        ret3 (valGFPolyXor m (valGFPolyScale m (valNatXor (.cons (natToVal 1) xj)) cPoly)
          (valGFPolyScale m xj poly))) (valRetDone .nil)
private def tvQbfStepVal (z : Val) : Val := match valUnframeWord z with
  | .nil => valRetDone .nil
  | .cons _ p => match valDecodeShamirQuery (valFst p) with
    | .nil => valRetDone .nil
    | .cons _ dec =>
      let hdr := valFst dec; let fields := valSnd dec; let qs := valFst (valSnd hdr)
      let par := valSnd (valSnd (valSnd hdr)); let ops := valFst par; let wLenU := valFst (valSnd (valSnd par))
      let qe := mkQEnvVal qs (valFst (valSnd (valSnd hdr))) ops wLenU (valSnd (valSnd (valSnd par)))
        (valOpVar (valListGetDN ops (valFst (valSnd fields)) (.cons .nil .nil)))
        (valFst (valSnd (valSnd (valSnd fields)))) (valSnd (valSnd (valSnd (valSnd fields))))
      match valDecodeCeskItem (qStepPosU qe) qs wLenU (valSnd p) with
      | .nil => valRetDone .nil
      | .cons _ itAll =>
        let tag := valFst itAll; let r1 := valSnd itAll; let r2 := valSnd r1; let r3 := valSnd r2
        let br (k : Nat) (t e : Val) : Val := match valEqC k tag with | .cons _ _ => t | .nil => e
        br 0 (valCeskEvOps qe (valFst r1) (valFst r2) (valSnd r3)) <|
        br 1 (valCeskEvPoly qe (valFst r1) (valFst r2) (valSnd r3)) <|
        br 2 (valCeskRetNat qe (valFst r3) (valSnd r3)) <|
        br 3 (valCeskRetPoly qe (valFst r3) (valSnd r3)) (valRetDone .nil)
private def tvQbfSetupVal (y : Val) : Val := let y1 := valReplicateBy (.cons .nil y) .nil
  let ctr := valReplicateBy (.cons .nil (.cons .nil (.cons .nil (.cons .nil (valUnaryProd y1 y1))))) .nil
  match valDecodeShamirQuery y with
  | .nil => valPairWord .nil ctr
  | .cons _ dec =>
    let hdr := valFst dec; let fields := valSnd dec; let par := valSnd (valSnd (valSnd hdr))
    let ops := valFst par; let wLenU := valFst (valSnd (valSnd par)); let initIt := match valFst fields with
      | .nil => valCeskItem (natToVal 0) (natToVal 0) (valReplicateBy (valFst (valSnd hdr)) .nil)
          (listToVal natToVal [])
      | .cons _ _ => valCeskItem (natToVal 1) (valNatSucc (valFst (valSnd fields))) (valFst (valSnd (valSnd fields)))
          (listToVal natToVal [])
    valPairWord (valEncodeCeskItem (.cons .nil (valListLen ops)) wLenU initIt) ctr
private def mkQEnvOfQuery (Q : ShamirQuery) : Val :=
  let ops := shamirOps Q.qs; mkQEnvVal (wordToVal Q.qs) (formulaToVal Q.f) (listToVal shamirOpToVal ops)
    (unaryVal (shamirWordBits Q.f)) (natToVal (serretPoly (shamirExp Q.f)))
    (natToVal (ops.getD Q.stepIdx (.lin 0)).var) (natToVal Q.coeffIdx) (natToVal Q.bitIdx)
private theorem qEnv_fields (Q : ShamirQuery) : let qe := mkQEnvOfQuery Q
    qQs qe = wordToVal Q.qs ∧ qF qe = formulaToVal Q.f ∧ qOps qe = listToVal shamirOpToVal (shamirOps Q.qs) ∧
    qWLenU qe = unaryVal (shamirWordBits Q.f) ∧ qM qe = natToVal (serretPoly (shamirExp Q.f)) ∧
    valSpineLen (qStepPosU qe) = shamirStepBits Q.qs + 1 ∧
    qTargetV qe = natToVal ((shamirOps Q.qs).getD Q.stepIdx (.lin 0)).var ∧
    qCoeffIdx qe = natToVal Q.coeffIdx ∧ qBitIdx qe = natToVal Q.bitIdx := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩; dsimp only [mkQEnvOfQuery, mkQEnvVal, qStepPosU, valFst, valSnd]
  rw [valListLen_list, valSpineLen, natToVal, valSpineLen_wordToVal, natBits_length]
  change 1 + shamirStepBits Q.qs = _; omega
private theorem valRetCont_word (st : Word) : valRetCont (wordToVal st) = wordToVal (pairWord [] st) := by
  simpa [valRetCont, wordToVal] using valPairWord_word [] st
private theorem valRetDone_word (b : Bool) : valRetDone (boolToVal b) = wordToVal (pairWord [b] []) := by
  simpa [valRetDone, wordToVal] using valPairWord_word [b] []
private theorem retCont_push1_eq (Q : ShamirQuery) (t p : Nat) (xs poly : List Nat) (rest : Word) :
    valRetCont (valPush1 (mkQEnvOfQuery Q) (valCeskItem (natToVal t) (natToVal p) (listToVal natToVal xs)
        (listToVal natToVal poly)) (wordToVal rest)) =
      wordToVal (pairWord [] (encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨t, p, xs, poly⟩ ++
          rest)) := by
  obtain ⟨_, _, _, hW, _, hSP, _, _, _⟩ := qEnv_fields Q
  have hwU : valSpineLen (qWLenU (mkQEnvOfQuery Q)) = shamirWordBits Q.f := by rw [hW, valSpineLen_unaryVal]
  dsimp only [valPush1, valCeskItem]
  rw [valEncodeCeskItem_eq _ _ hSP hwU ⟨t, p, xs, poly⟩, valAppend_word, valRetCont_word]
private theorem retCont_push2_eq (Q : ShamirQuery) (t1 p1 : Nat) (xs1 poly1 : List Nat) (t2 p2 : Nat) (xs2 poly2 :
    List Nat) (rest : Word) :
    valRetCont (valPush2 (mkQEnvOfQuery Q) (valCeskItem (natToVal t1) (natToVal p1) (listToVal natToVal xs1)
        (listToVal natToVal poly1))
      (valCeskItem (natToVal t2) (natToVal p2) (listToVal natToVal xs2) (listToVal natToVal poly2)) (wordToVal rest)) =
      wordToVal (pairWord [] (encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨t1, p1, xs1, poly1⟩ ++
        encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨t2, p2, xs2, poly2⟩ ++ rest)) := by
  obtain ⟨_, _, _, hW, _, hSP, _, _, _⟩ := qEnv_fields Q
  have hwU : valSpineLen (qWLenU (mkQEnvOfQuery Q)) = shamirWordBits Q.f := by rw [hW, valSpineLen_unaryVal]
  dsimp only [valPush2, valCeskItem]
  rw [valEncodeCeskItem_eq _ _ hSP hwU ⟨t1, p1, xs1, poly1⟩, valEncodeCeskItem_eq _ _ hSP hwU ⟨t2, p2, xs2, poly2⟩,
    valAppend_word, valAppend_word, valRetCont_word]; simp only [List.append_assoc]
private theorem valCeskEvOps_word (Q : ShamirQuery) (pos : Nat) (xs : List Nat) (rest : Word) :
    valCeskEvOps (mkQEnvOfQuery Q) (natToVal pos) (listToVal natToVal xs) (wordToVal rest) =
      wordToVal (ceskPackRes (ceskEvOpsStep Q pos xs rest)) := by
  obtain ⟨_, hF, hOps, _, hM, _, _, _, _⟩ := qEnv_fields Q; dsimp only [valCeskEvOps, ceskEvOpsStep, ceskPackRes]
  rw [hOps, valListLen_list, valNatLt_nat]; set ops := shamirOps Q.qs
  have hlin0 : shamirOpToVal (.lin 0) = .cons .nil .nil := by simp [shamirOpToVal, natToVal_zero]
  by_cases hpos : pos < ops.length
  · simp only [hpos, decide_true, boolToVal, ↓reduceDIte]
    have hget :
        valListGetDN (listToVal shamirOpToVal ops) (natToVal pos) (.cons .nil .nil) = shamirOpToVal ops[pos] := by
      have hg := valListGetDN_list shamirOpToVal ops pos (.lin 0); rw [hlin0] at hg
      simpa [List.getD_eq_getElem?_getD, hpos] using hg
    rw [hget, valOpVar_eq, valNatSucc_nat, valListUpdN_list]; have hct : (match valFst (shamirOpToVal ops[pos]) with
        | .nil => natToVal 8 | .cons _ _ => match valFst (valSnd (shamirOpToVal ops[pos])) with
          | .nil => natToVal 4 | .cons _ _ => natToVal 6) =
        natToVal (match ops[pos] with | .quant false _ => 4 | .quant true _ => 6 | .lin _ => 8) := by
      cases ops[pos] with | lin _ => rfl | quant q _ => cases q <;> rfl
    rw [hct]; have := retCont_push2_eq Q 0 (pos + 1) (listUpd xs ops[pos].var 0) []
      (match ops[pos] with | .quant false _ => 4 | .quant true _ => 6 | .lin _ => 8) pos xs [] rest
    cases hop : ops[pos] with
    | quant q _ => cases q <;> simpa [hop] using this | lin _ => simpa [hop] using this
  · simp only [hpos, decide_false, boolToVal, ↓reduceDIte]; rw [hM, hF, valArithEval_formula]
    exact retCont_push1_eq Q 2 0 xs [arithEval _ Q.f _] rest
private theorem valCeskEvPoly_word (Q : ShamirQuery) (pos : Nat) (xs : List Nat) (rest : Word) :
    valCeskEvPoly (mkQEnvOfQuery Q) (natToVal pos) (listToVal natToVal xs) (wordToVal rest) =
      wordToVal (ceskPackRes (ceskEvPolyStep Q pos xs rest)) := by
  obtain ⟨_, hF, hOps, _, hM, _, hTV, _, _⟩ := qEnv_fields Q; dsimp only [valCeskEvPoly, ceskEvPolyStep, ceskPackRes]
  rw [hOps, valListLen_list, valNatLt_nat]; set ops := shamirOps Q.qs
  have hTV' : qTargetV (mkQEnvOfQuery Q) = natToVal (ops.getD Q.stepIdx (.lin 0)).var := hTV
  have hlin0 : shamirOpToVal (.lin 0) = .cons .nil .nil := by simp [shamirOpToVal, natToVal_zero]
  by_cases hpos : pos < ops.length
  · simp only [hpos, decide_true, boolToVal, ↓reduceDIte]
    have hget :
        valListGetDN (listToVal shamirOpToVal ops) (natToVal pos) (.cons .nil .nil) = shamirOpToVal ops[pos] := by
      have hg := valListGetDN_list shamirOpToVal ops pos (.lin 0); rw [hlin0] at hg
      simpa [List.getD_eq_getElem?_getD, hpos] using hg
    rw [hget, valOpVar_eq, valNatSucc_nat, valListUpdN_list, hTV']; cases hop : ops[pos] with
    | quant isEx j =>
      simp only [shamirOpToVal, UniformEPrMANearMaxShamir.valTrue, boolToVal, valFst, valSnd,
        show (ShamirOp.quant isEx j).var = j from rfl, valNatEq_nat]
      by_cases hj : j = (ops.getD Q.stepIdx (.lin 0)).var
      · rw [decide_eq_true hj]; dsimp only; simp only [hj, ↓reduceIte]
        exact retCont_push2_eq Q 0 pos xs [] 10 pos xs [] rest
      · rw [decide_eq_false hj]; dsimp only; simp only [hj, ↓reduceIte]; cases isEx
        · exact retCont_push2_eq Q 1 (pos + 1) _ [] 11 pos xs [] rest
        · exact retCont_push2_eq Q 1 (pos + 1) _ [] 13 pos xs [] rest
    | lin j =>
      simp only [shamirOpToVal, boolToVal, valFst, show (ShamirOp.lin j).var = j from rfl, valNatEq_nat]
      by_cases hj : j = (ops.getD Q.stepIdx (.lin 0)).var
      · rw [decide_eq_true hj]; dsimp only; simp only [hj, ↓reduceIte]
        exact retCont_push2_eq Q 0 (pos + 1) _ [] 15 pos xs [] rest
      · rw [decide_eq_false hj]; dsimp only; simp only [hj, ↓reduceIte]
        exact retCont_push2_eq Q 1 (pos + 1) _ [] 17 pos xs [] rest
  · simp only [hpos, decide_false, boolToVal, ↓reduceDIte]
    rw [hM, hF, hTV, valArithPoly_formula]; exact retCont_push1_eq Q 3 pos xs _ rest
private theorem valCeskRetNat_word (Q : ShamirQuery) (poly : List Nat) (rest : Word) :
    valCeskRetNat (mkQEnvOfQuery Q) (listToVal natToVal poly) (wordToVal rest) =
      wordToVal (ceskPackRes (ceskRetNatStep Q poly rest)) := by
  obtain ⟨hQs, _, hOps, hW, hM, hSP, _, _, _⟩ := qEnv_fields Q
  have hwU : valSpineLen (qWLenU (mkQEnvOfQuery Q)) = shamirWordBits Q.f := by rw [hW, valSpineLen_unaryVal]
  dsimp only [valCeskRetNat, ceskRetNatStep, ceskPackRes]
  rw [show valListGetDN (listToVal natToVal poly) .nil .nil = natToVal (poly.getD 0 0) from
    by simpa [natToVal_zero] using valListGetDN_list natToVal poly 0 0]
  cases rest with | nil => simp only [wordToVal, valEqC_nat, valRetDone_word]; rfl | cons b rb =>
    dsimp only [wordToVal]; rw [show Val.cons (boolToVal b) (wordToVal rb) = wordToVal (b :: rb) from rfl, hQs,
      valDecodeCeskItem_word _ _ hSP hwU]
    cases hd : decodeCeskItem (shamirStepBits Q.qs + 1) Q.qs.length (shamirWordBits Q.f) (b :: rb) with
    | none => simpa [optToVal, boolToVal] using valRetDone_word false
    | some cr =>
      rcases cr with ⟨c, r2⟩; simp only [optToVal, valFst, valSnd, hOps, hM]
      have hlin0 : (.cons .nil .nil : Val) = shamirOpToVal (.lin 0) := by simp [shamirOpToVal, natToVal_zero]
      have hc0 : valListGetDN (listToVal natToVal c.poly) .nil .nil = natToVal (c.poly.getD 0 0) := by
        simpa [natToVal_zero] using valListGetDN_list natToVal c.poly 0 0
      rw [hlin0, valListGetDN_list shamirOpToVal _ c.pos (.lin 0), valOpVar_eq, valNatSucc_nat, valListUpdN_list, hc0]
      simp only [valEqC_nat, boolToVal]; have mkP := fun nTag => retCont_push2_eq Q 0 (c.pos + 1)
        (listUpd c.xs ((shamirOps Q.qs).getD c.pos (.lin 0)).var 1) [] nTag c.pos c.xs [poly.getD 0 0] r2
      by_cases h4 : c.tag = 4; · simp only [h4, decide_true, ↓reduceIte]; exact mkP 5
      simp only [h4, decide_false]; by_cases h5 : c.tag = 5
      · simp only [h5, decide_true, ↓reduceIte]; rw [valGFMulM_nat]; exact retCont_push1_eq Q 2 0 c.xs [_] r2
      simp only [h5, decide_false]; by_cases h6 : c.tag = 6; · simp only [h6, decide_true, ↓reduceIte]; exact mkP 7
      simp only [h6, decide_false]; by_cases h7 : c.tag = 7
      · simp only [h7, decide_true, ↓reduceIte]; rw [valNatXor_nat, valNatXor_nat, valGFMulM_nat, valNatXor_nat]
        exact retCont_push1_eq Q 2 0 c.xs [_] r2
      simp only [h7, decide_false]; by_cases h8 : c.tag = 8; · simp only [h8, decide_true, ↓reduceIte]; exact mkP 9
      simp only [h8, decide_false]; by_cases h9 : c.tag = 9
      · simp only [h9, decide_true, ↓reduceIte]
        have hxj : valListGetDN (listToVal natToVal c.xs) (natToVal ((shamirOps Q.qs).getD c.pos (.lin 0)).var)
            .nil = natToVal (c.xs.getD ((shamirOps Q.qs).getD c.pos (.lin 0)).var 0) :=
          by simpa [natToVal_zero] using valListGetDN_list natToVal c.xs _ 0
        rw [hxj, valF2Mod_nat (serretPoly_pos _), valNatXor_nat, valGFMulM_nat, valGFMulM_nat, valNatXor_nat]
        exact retCont_push1_eq Q 2 0 c.xs [_] r2
      simp only [h9, decide_false]; by_cases h10 : c.tag = 10
      · simp only [h10, decide_true, ↓reduceIte]; exact retCont_push1_eq Q 3 0 c.xs [_] r2
      simp only [h10, decide_false]; by_cases h15 : c.tag = 15; · simp only [h15, decide_true, ↓reduceIte]; exact mkP 16
      simp only [h15, decide_false]; by_cases h16 : c.tag = 16
      · simp only [h16, decide_true, ↓reduceIte]; rw [valNatXor_nat]; exact retCont_push1_eq Q 3 0 c.xs [_, _] r2
      simp only [h16, decide_false]; exact valRetDone_word false
private theorem decodeCeskItem_poly_lt {stepPosW n wLen : Nat} {st : Word} {it : CeskItem} {tail : Word}
    (h : decodeCeskItem stepPosW n wLen st = some (it, tail)) : ∀ v ∈ it.poly, v < 2 ^ wLen := by
  dsimp only [decodeCeskItem] at h; cases h1 : takeNatField 5 st with | none => simp [h1] at h | some p1 =>
  cases h2 : takeNatField stepPosW p1.2 with | none => simp [h1, h2] at h | some p2 =>
  cases h3 : decodeNatVec n wLen p2.2 with | none => simp [h1, h2, h3] at h | some p3 =>
  cases h4 : unframeWord p3.2 with | none => simp [h1, h2, h3, h4] at h | some p4 =>
  cases h5 : decodeNatVec p4.1.length wLen p4.2 with | none => simp [h1, h2, h3, h4, h5] at h | some p5 =>
  simp only [h1, h2, h3, h4, h5, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
  exact (decodeNatVec_sound _ wLen _ _ _ h5).2.2
private theorem gfPolyXor_mem_lt' (e : Nat) : ∀ (u v : List Nat), (∀ c ∈ u, c < 2 ^ serretDeg e) →
    (∀ c ∈ v, c < 2 ^ serretDeg e) → ∀ r ∈ gfPolyXor u v, r < 2 ^ serretDeg e
  | [], _, _, hv, r, hr => by simpa [gfPolyXor] using hv r hr
  | _ :: _, [], hu, _, r, hr => by simpa [gfPolyXor] using hu r hr
  | a :: as, b :: bs, hu, hv, r, hr => by
      simp only [gfPolyXor, List.mem_cons] at hr; rcases hr with rfl | hr
      · exact Nat.xor_lt_two_pow (hu a List.mem_cons_self) (hv b List.mem_cons_self)
      · exact gfPolyXor_mem_lt' e as bs (fun c hc => hu c (List.mem_cons_of_mem _ hc))
          (fun c hc => hv c (List.mem_cons_of_mem _ hc)) r hr
private theorem valCeskRetPoly_word (Q : ShamirQuery) (poly : List Nat)
    (hpoly : ∀ v ∈ poly, v < 2 ^ shamirWordBits Q.f) (rest : Word) :
    valCeskRetPoly (mkQEnvOfQuery Q) (listToVal natToVal poly) (wordToVal rest) =
      wordToVal (ceskPackRes (ceskRetPolyStep Q poly rest)) := by
  obtain ⟨hQs, _, hOps, hW, hM, hSP, _, hCI, hBI⟩ := qEnv_fields Q
  have hwU : valSpineLen (qWLenU (mkQEnvOfQuery Q)) = shamirWordBits Q.f := by rw [hW, valSpineLen_unaryVal]
  dsimp only [valCeskRetPoly, ceskRetPolyStep, ceskPackRes]; cases rest with
  | nil =>
    dsimp only [wordToVal]
    have hget : valListGetDN (listToVal natToVal poly) (natToVal Q.coeffIdx) .nil = natToVal (poly.getD Q.coeffIdx 0) :=
      by simpa [natToVal_zero] using valListGetDN_list natToVal poly Q.coeffIdx 0
    rw [hCI, hBI, hget, valListGetDN_natToVal_testBit, valRetDone_word]; rfl
  | cons b rb =>
    dsimp only [wordToVal]; rw [show Val.cons (boolToVal b) (wordToVal rb) = wordToVal (b :: rb) from rfl, hQs,
      valDecodeCeskItem_word _ _ hSP hwU]
    cases hd : decodeCeskItem (shamirStepBits Q.qs + 1) Q.qs.length (shamirWordBits Q.f) (b :: rb) with
    | none => simpa [optToVal, boolToVal] using valRetDone_word false
    | some cr =>
      rcases cr with ⟨c, r2⟩; have hc_lt := decodeCeskItem_poly_lt hd; simp only [optToVal, valFst, valSnd, hOps, hM]
      have hlin0 : (.cons .nil .nil : Val) = shamirOpToVal (.lin 0) := by simp [shamirOpToVal, natToVal_zero]
      rw [hlin0, valListGetDN_list shamirOpToVal _ c.pos (.lin 0), valOpVar_eq, valNatSucc_nat, valListUpdN_list]
      simp only [valEqC_nat, boolToVal]; have mkP := fun nTag => retCont_push2_eq Q 1 (c.pos + 1)
        (listUpd c.xs ((shamirOps Q.qs).getD c.pos (.lin 0)).var 1) [] nTag c.pos c.xs poly r2
      have h1_lt : ∀ v ∈ [1], v < 2 ^ serretDeg (shamirExp Q.f) := fun v hv => by
        rcases List.mem_singleton.mp hv with rfl; exact one_lt_serretPow _
      by_cases h11 : c.tag = 11; · simp only [h11, decide_true, ↓reduceIte]; exact mkP 12
      simp only [h11, decide_false]; by_cases h12 : c.tag = 12
      · simp only [h12, decide_true, ↓reduceIte]; rw [valGFPolyMul_nat _ _ _ hpoly]
        exact retCont_push1_eq Q 3 0 c.xs _ r2
      simp only [h12, decide_false]; by_cases h13 : c.tag = 13; · simp only [h13, decide_true, ↓reduceIte]; exact mkP 14
      simp only [h13, decide_false]; by_cases h14 : c.tag = 14
      · simp only [h14, decide_true, ↓reduceIte, show Val.cons (natToVal 1) .nil = listToVal natToVal [1] from rfl]
        rw [valGFPolyXor_nat _ [1] _ h1_lt hc_lt, valGFPolyXor_nat _ [1] _ h1_lt hpoly,
          valGFPolyMul_nat _ _ _ (gfPolyXor_mem_lt' _ [1] poly h1_lt hpoly),
          valGFPolyXor_nat _ [1] _ h1_lt (gfPolyMul_mem_lt _ _ _)]; exact retCont_push1_eq Q 3 0 c.xs _ r2
      simp only [h14, decide_false]; by_cases h17 : c.tag = 17; · simp only [h17, decide_true, ↓reduceIte]; exact mkP 18
      simp only [h17, decide_false]; by_cases h18 : c.tag = 18
      · simp only [h18, decide_true, ↓reduceIte]
        rw [show valListGetDN (listToVal natToVal c.xs) (natToVal ((shamirOps Q.qs).getD c.pos (.lin 0)).var) .nil =
          natToVal (c.xs.getD ((shamirOps Q.qs).getD c.pos (.lin 0)).var 0) from by
          simpa [natToVal_zero] using valListGetDN_list natToVal c.xs _ 0, valF2Mod_nat (serretPoly_pos _),
          valNatXor_nat, valGFPolyScale_nat, valGFPolyScale_nat, valGFPolyXor_nat _ _ _
            (fun _ hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact gfMul_lt _ _ _)
            (fun _ hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact gfMul_lt _ _ _)]
        exact retCont_push1_eq Q 3 0 c.xs _ r2
      simp only [h18, decide_false]; exact valRetDone_word false
private theorem vp_valRetCont {st : Val → Val} (hst : ValPolyComp st) : ValPolyComp (fun a => valRetCont (st a)) :=
  vp_valPairWord (vp_const .nil) hst
private theorem vp_valRetDone {b : Val → Val} (hb : ValPolyComp b) : ValPolyComp (fun a => valRetDone (b a)) :=
  vp_valPairWord (vp_pair hb (vp_const .nil)) (vp_const .nil)
private theorem vp_if_cons {p t e : Val → Val} (hp : ValPolyComp p) (ht : ValPolyComp t) (he : ValPolyComp e) :
    ValPolyComp (fun a => match p a with | .cons _ _ => t a | .nil => e a) :=
  valPolyComp_congr (fun a => by cases p a <;> rfl) (vp_ite hp ht he)
private theorem vp_valCeskEvOps {qe pos xs rest : Val → Val}
    (hq : ValPolyComp qe) (hp : ValPolyComp pos) (hx : ValPolyComp xs) (hr : ValPolyComp rest) :
    ValPolyComp (fun a => valCeskEvOps (qe a) (pos a) (xs a) (rest a)) := by
  have hops := vp_comp vp_qOps hq; have hop := vp_map3 vp_valListGetDN hops hp (vp_const (.cons .nil .nil))
  have hT := vp_valRetCont (vp_valPush2 hq (vp_valCeskItem (vp_const (natToVal 0)) (vp_comp vp_valNatSucc hp)
    (vp_map3 vp_valListUpdN hx (vp_comp vp_valOpVar hop) (vp_const (natToVal 0))) (vp_const (listToVal natToVal [])))
    (vp_valCeskItem (vp_ite (vp_fstOf hop) (vp_ite (vp_fstOf (vp_sndOf hop)) (vp_const (natToVal 6))
      (vp_const (natToVal 4))) (vp_const (natToVal 8))) hp hx (vp_const (listToVal natToVal []))) hr)
  have hE := vp_valRetCont (vp_valPush1 hq (vp_valCeskItem (vp_const (natToVal 2)) (vp_const (natToVal 0)) hx
    (vp_pair (vp_comp vp_valArithEval (vp_pair (vp_comp vp_qM hq) (vp_pair hx (vp_comp vp_qF hq))))
      (vp_const .nil))) hr)
  exact valPolyComp_congr (fun _ => by dsimp only [valCeskEvOps, valFst, valSnd]; rfl)
    (vp_if_cons (vp_map2 vp_valNatLt hp (vp_comp vp_valListLen hops)) hT hE)
private theorem vp_valCeskEvPoly {qe pos xs rest : Val → Val}
    (hq : ValPolyComp qe) (hp : ValPolyComp pos) (hx : ValPolyComp xs) (hr : ValPolyComp rest) :
    ValPolyComp (fun a => valCeskEvPoly (qe a) (pos a) (xs a) (rest a)) := by
  have hops := vp_comp vp_qOps hq; have htv := vp_comp vp_qTargetV hq
  have hop := vp_map3 vp_valListGetDN hops hp (vp_const (.cons .nil .nil)); have hj := vp_comp vp_valOpVar hop
  have hpos1 := vp_comp vp_valNatSucc hp; have hxs0 := vp_map3 vp_valListUpdN hx hj (vp_const (natToVal 0))
  have hEq := vp_map2 vp_valNatEq hj htv; have hN := vp_const (listToVal natToVal [])
  have hQ := vp_if_cons hEq (vp_valRetCont (vp_valPush2 hq (vp_valCeskItem (vp_const (natToVal 0)) hp hx hN)
    (vp_valCeskItem (vp_const (natToVal 10)) hp hx hN) hr)) (vp_valRetCont (vp_valPush2 hq
    (vp_valCeskItem (vp_const (natToVal 1)) hpos1 hxs0 hN) (vp_valCeskItem (vp_ite (vp_fstOf (vp_sndOf hop))
      (vp_const (natToVal 13)) (vp_const (natToVal 11))) hp hx hN) hr))
  have hL := vp_if_cons hEq (vp_valRetCont (vp_valPush2 hq (vp_valCeskItem (vp_const (natToVal 0)) hpos1 hxs0 hN)
    (vp_valCeskItem (vp_const (natToVal 15)) hp hx hN) hr)) (vp_valRetCont (vp_valPush2 hq
    (vp_valCeskItem (vp_const (natToVal 1)) hpos1 hxs0 hN) (vp_valCeskItem (vp_const (natToVal 17)) hp hx hN) hr))
  have hE := vp_valRetCont (vp_valPush1 hq (vp_valCeskItem (vp_const (natToVal 3)) hp hx
    (vp_valArithPoly (vp_comp vp_qM hq) hx (vp_comp vp_qF hq) htv)) hr)
  exact valPolyComp_congr (fun _ => by dsimp only [valCeskEvPoly, valFst, valSnd]; rfl)
    (vp_if_cons (vp_map2 vp_valNatLt hp (vp_comp vp_valListLen hops)) (vp_if_cons (vp_fstOf hop) hQ hL) hE)
private theorem vp_matchOptWith {s onNil body : Val → Val}
    (hs : ValPolyComp s) (hn : ValPolyComp onNil) (hb : ValPolyComp body) :
    ValPolyComp (fun a => match s a with | .nil => onNil a | .cons _ y => body (.cons y a)) :=
  valPolyComp_congr (fun a => by cases s a <;> rfl) (valPolyComp_match hs hn (vp_comp hb (vp_pair vp_p2 vp_t2)))
private theorem vp_valCeskRetNat {qe poly rest : Val → Val}
    (hq : ValPolyComp qe) (hpoly : ValPolyComp poly) (hr : ValPolyComp rest) :
    ValPolyComp (fun a => valCeskRetNat (qe a) (poly a) (rest a)) := by
  have hv1 := vp_map3 vp_valListGetDN hpoly (vp_const .nil) (vp_const .nil)
  have hdec := vp_valDecodeCeskItem (vp_comp vp_qStepPosU hq) (vp_comp vp_qQs hq) (vp_comp vp_qWLenU hq) hr
  have hcAll := vp_fst; have hqa := vp_comp hq vp_snd; have hm := vp_comp vp_qM hqa; have hv1a := vp_comp hv1 vp_snd
  have hcTag := vp_fstOf hcAll; have hcPos := vp_fstOf (vp_sndOf hcAll)
  have hcXs := vp_fstOf (vp_sndOf (vp_sndOf hcAll)); have hcPoly := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hcAll)))
  have hrest2 := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hcAll)))
  have hj := vp_comp vp_valOpVar (vp_map3 vp_valListGetDN (vp_comp vp_qOps hqa) hcPos (vp_const (.cons .nil .nil)))
  have hc0 := vp_map3 vp_valListGetDN hcPoly (vp_const .nil) (vp_const .nil); let pushSnd (n : Nat) :=
    vp_valRetCont (vp_valPush2 hqa (vp_valCeskItem (vp_const (natToVal 0)) (vp_comp vp_valNatSucc hcPos)
      (vp_map3 vp_valListUpdN hcXs hj (vp_const (natToVal 1))) (vp_const (listToVal natToVal [])))
      (vp_valCeskItem (vp_const (natToVal n)) hcPos hcXs (vp_pair hv1a (vp_const .nil))) hrest2)
  let ret2 {ans : Val → Val} (hans : ValPolyComp ans) := vp_valRetCont (vp_valPush1 hqa
    (vp_valCeskItem (vp_const (natToVal 2)) (vp_const (natToVal 0)) hcXs (vp_pair hans (vp_const .nil))) hrest2)
  have h16 := vp_if_cons (vp_valEqC 16 hcTag) (vp_valRetCont (vp_valPush1 hqa (vp_valCeskItem (vp_const (natToVal 3))
    (vp_const (natToVal 0)) hcXs (vp_pair hc0 (vp_pair (vp_map2 vp_valNatXor hc0 hv1a) (vp_const .nil)))) hrest2))
    (vp_valRetDone (vp_const .nil))
  have h10 := vp_if_cons (vp_valEqC 10 hcTag) (vp_valRetCont (vp_valPush1 hqa (vp_valCeskItem (vp_const (natToVal 3))
    (vp_const (natToVal 0)) hcXs (vp_pair hv1a (vp_const .nil))) hrest2)) (vp_if_cons (vp_valEqC 15 hcTag)
      (pushSnd 16) h16)
  have hxj := vp_map2 vp_valF2Mod (vp_map3 vp_valListGetDN hcXs hj (vp_const .nil)) hm
  have h8 := vp_if_cons (vp_valEqC 8 hcTag) (pushSnd 9) (vp_if_cons (vp_valEqC 9 hcTag) (ret2 (vp_map2 vp_valNatXor
    (vp_map3 vp_valGFMulM hm (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hxj) hc0)
    (vp_map3 vp_valGFMulM hm hxj hv1a))) h10)
  have h6 := vp_if_cons (vp_valEqC 6 hcTag) (pushSnd 7) (vp_if_cons (vp_valEqC 7 hcTag) (ret2 (vp_map2 vp_valNatXor
    (vp_const (natToVal 1)) (vp_map3 vp_valGFMulM hm (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hc0)
      (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hv1a)))) h8)
  have h5 := vp_if_cons (vp_valEqC 5 hcTag) (ret2 (vp_map3 vp_valGFMulM hm hc0 hv1a)) h6
  exact valPolyComp_congr (fun _ => by dsimp only [valCeskRetNat, valFst, valSnd]; rfl) (vp_ite hr
    (vp_matchOptWith hdec (vp_valRetDone (vp_const .nil)) (vp_if_cons (vp_valEqC 4 hcTag) (pushSnd 5) h5))
    (vp_valRetDone (vp_valEqC 1 hv1)))
private theorem vp_valCeskRetPoly {qe poly rest : Val → Val}
    (hq : ValPolyComp qe) (hpoly : ValPolyComp poly) (hr : ValPolyComp rest) :
    ValPolyComp (fun a => valCeskRetPoly (qe a) (poly a) (rest a)) := by
  have hdone := vp_valRetDone (vp_map3 vp_valListGetDN (vp_map3 vp_valListGetDN hpoly (vp_comp vp_qCoeffIdx hq)
    (vp_const .nil)) (vp_comp vp_qBitIdx hq) (vp_const .nil))
  have hdec := vp_valDecodeCeskItem (vp_comp vp_qStepPosU hq) (vp_comp vp_qQs hq) (vp_comp vp_qWLenU hq) hr
  have hqa := vp_comp hq vp_snd; have hm := vp_comp vp_qM hqa; have hpolya := vp_comp hpoly vp_snd
  have hcTag := vp_fstOf vp_fst; have hcPos := vp_fstOf (vp_sndOf vp_fst)
  have hcXs := vp_fstOf (vp_sndOf (vp_sndOf vp_fst)); have hcPoly := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_fst)))
  have hrest2 := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_fst)))
  have hj := vp_comp vp_valOpVar (vp_map3 vp_valListGetDN (vp_comp vp_qOps hqa) hcPos (vp_const (.cons .nil .nil)))
  let pushSnd (n : Nat) := vp_valRetCont (vp_valPush2 hqa (vp_valCeskItem (vp_const (natToVal 1))
    (vp_comp vp_valNatSucc hcPos) (vp_map3 vp_valListUpdN hcXs hj (vp_const (natToVal 1)))
    (vp_const (listToVal natToVal []))) (vp_valCeskItem (vp_const (natToVal n)) hcPos hcXs hpolya) hrest2)
  let ret3 {ans : Val → Val} (hans : ValPolyComp ans) := vp_valRetCont (vp_valPush1 hqa
    (vp_valCeskItem (vp_const (natToVal 3)) (vp_const (natToVal 0)) hcXs hans) hrest2)
  have hxj := vp_map2 vp_valF2Mod (vp_map3 vp_valListGetDN hcXs hj (vp_const .nil)) hm
  have h17 := vp_if_cons (vp_valEqC 17 hcTag) (pushSnd 18) (vp_if_cons (vp_valEqC 18 hcTag) (ret3 (vp_valGFPolyXor hm
    (vp_valGFPolyScale hm (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hxj) hcPoly)
    (vp_valGFPolyScale hm hxj hpolya))) (vp_valRetDone (vp_const .nil)))
  have hone := vp_const (.cons (natToVal 1) .nil)
  have h13 := vp_if_cons (vp_valEqC 13 hcTag) (pushSnd 14) (vp_if_cons (vp_valEqC 14 hcTag) (ret3 (vp_valGFPolyXor hm
    hone (vp_valGFPolyMul hm (vp_valGFPolyXor hm hone hcPoly) (vp_valGFPolyXor hm hone hpolya)))) h17)
  exact valPolyComp_congr (fun _ => by dsimp only [valCeskRetPoly, valFst, valSnd]; rfl) (vp_ite hr (vp_matchOptWith
    hdec (vp_valRetDone (vp_const .nil)) (vp_if_cons (vp_valEqC 11 hcTag) (pushSnd 12)
      (vp_if_cons (vp_valEqC 12 hcTag) (ret3 (vp_valGFPolyMul hm hcPoly hpolya)) h13))) hdone)
private theorem vp_tvQbfStepVal : ValPolyComp tvQbfStepVal := by
  have hhdr := vp_fstOf vp_fst; have hfields := vp_sndOf vp_fst; have hqs := vp_fstOf (vp_sndOf hhdr)
  have hpar := vp_sndOf (vp_sndOf (vp_sndOf hhdr)); have hops := vp_fstOf hpar
  have hw := vp_fstOf (vp_sndOf (vp_sndOf hpar)); have htv := vp_comp vp_valOpVar
    (vp_map3 vp_valListGetDN hops (vp_fstOf (vp_sndOf hfields)) (vp_const (.cons .nil .nil)))
  have hqe := vp_mkQEnvVal hqs (vp_fstOf (vp_sndOf (vp_sndOf hhdr))) hops hw (vp_sndOf (vp_sndOf (vp_sndOf hpar))) htv
    (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hfields)))) (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hfields))))
  have hqe' := vp_comp hqe vp_snd; have htag := vp_fstOf vp_fst; have hr1 := vp_sndOf vp_fst
  have hr2 := vp_sndOf hr1; have hr3 := vp_sndOf hr2
  have hc3 := vp_matchOptWith (vp_valDecodeCeskItem (vp_comp vp_qStepPosU hqe) hqs hw (vp_sndOf (vp_fstOf vp_snd)))
    (vp_valRetDone (vp_const .nil))
    (vp_if_cons (vp_valEqC 0 htag) (vp_valCeskEvOps hqe' (vp_fstOf hr1) (vp_fstOf hr2) (vp_sndOf hr3))
      (vp_if_cons (vp_valEqC 1 htag) (vp_valCeskEvPoly hqe' (vp_fstOf hr1) (vp_fstOf hr2) (vp_sndOf hr3))
        (vp_if_cons (vp_valEqC 2 htag) (vp_valCeskRetNat hqe' (vp_fstOf hr3) (vp_sndOf hr3))
          (vp_if_cons (vp_valEqC 3 htag) (vp_valCeskRetPoly hqe' (vp_fstOf hr3) (vp_sndOf hr3))
            (vp_valRetDone (vp_const .nil))))))
  exact valPolyComp_congr (fun _ => by dsimp only [tvQbfStepVal, valFst, valSnd]) (vp_matchOptWith vp_valUnframeWord
    (vp_valRetDone (vp_const .nil)) (vp_matchOptWith (vp_comp vp_valDecodeShamirQuery (vp_fstOf vp_fst))
      (vp_valRetDone (vp_const .nil)) hc3))
private theorem vp_tvQbfSetupVal : ValPolyComp tvQbfSetupVal := by
  have hy1 := vp_map2 vp_valReplicateBy (vp_pair (vp_const .nil) vp_id) (vp_const .nil)
  have hctr := vp_map2 vp_valReplicateBy (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) (vp_pair (vp_const .nil)
    (vp_pair (vp_const .nil) (vp_map2 vp_valUnaryProd hy1 hy1))))) (vp_const .nil)
  have hhdr := vp_fstOf vp_fst; have hfields := vp_sndOf vp_fst; have hqs := vp_fstOf (vp_sndOf hhdr)
  have hpar := vp_sndOf (vp_sndOf (vp_sndOf hhdr)); have hinit := vp_ite (vp_fstOf hfields)
    (vp_valCeskItem (vp_const (natToVal 1)) (vp_comp vp_valNatSucc (vp_fstOf (vp_sndOf hfields)))
      (vp_fstOf (vp_sndOf (vp_sndOf hfields))) (vp_const (listToVal natToVal [])))
    (vp_valCeskItem (vp_const (natToVal 0)) (vp_const (natToVal 0)) (vp_map2 vp_valReplicateBy hqs (vp_const .nil))
      (vp_const (listToVal natToVal [])))
  refine valPolyComp_congr (fun a => by
    dsimp only [tvQbfSetupVal, valFst, valSnd]; cases valDecodeShamirQuery a <;> rfl)
    (vp_matchOptWith vp_valDecodeShamirQuery (vp_valPairWord (vp_const .nil) hctr)
      (vp_valPairWord (vp_valEncodeCeskItem (vp_pair (vp_const .nil) (vp_comp vp_valListLen (vp_fstOf hpar)))
        (vp_fstOf (vp_sndOf (vp_sndOf hpar))) hinit) (vp_comp hctr vp_snd)))
private theorem tvQbfStepVal_word (z : Word) : tvQbfStepVal (wordToVal z) = wordToVal (tvQbfStepWord z) := by
  dsimp only [tvQbfStepVal, tvQbfStepWord]; rw [valUnframeWord_word, unframeWord_eq_unpairWord]
  cases hu : unpairWord z with | none => simpa [optToVal, boolToVal] using valRetDone_word false | some p =>
  rcases p with ⟨y, st⟩; simp only [optToVal, valFst, valSnd]; rw [valDecodeShamirQuery_word]
  cases hd : decodeShamirQuery y with | none => simpa [optToVal, boolToVal] using valRetDone_word false | some Q =>
  simp only [optToVal, shamirDecodedToVal]; rw [valShamirParams_eq]
  have hlin0 : (.cons .nil .nil : Val) = shamirOpToVal (.lin 0) := by simp [shamirOpToVal, natToVal_zero]
  have hqe : mkQEnvVal (wordToVal Q.qs) (formulaToVal Q.f) (listToVal shamirOpToVal (shamirOps Q.qs))
      (unaryVal (shamirWordBits Q.f)) (natToVal (serretPoly (shamirExp Q.f)))
      (valOpVar (valListGetDN (listToVal shamirOpToVal (shamirOps Q.qs)) (natToVal Q.stepIdx) (.cons .nil .nil)))
      (natToVal Q.coeffIdx) (natToVal Q.bitIdx) = mkQEnvOfQuery Q := by
    dsimp only [mkQEnvOfQuery]; rw [hlin0, valListGetDN_list shamirOpToVal _ Q.stepIdx (.lin 0), valOpVar_eq]
  dsimp only [valFst, valSnd]; rw [hqe]; obtain ⟨_, _, _, hW, _, hSP, _, _, _⟩ := qEnv_fields Q
  have hwU : valSpineLen (qWLenU (mkQEnvOfQuery Q)) = shamirWordBits Q.f := by rw [hW, valSpineLen_unaryVal]
  rw [← hW, valDecodeCeskItem_word _ _ hSP hwU]
  cases hdec : decodeCeskItem (shamirStepBits Q.qs + 1) Q.qs.length (shamirWordBits Q.f) st with
  | none => simp only [ceskStepQ, hdec, optToVal]; exact valRetDone_word false
  | some cr =>
    rcases cr with ⟨it, rest⟩; simp only [ceskStepQ, hdec, optToVal, valEqC_nat, boolToVal]
    by_cases h0 : it.tag = 0; · simp [h0, valCeskEvOps_word]
    by_cases h1 : it.tag = 1; · simp [h1, valCeskEvPoly_word]
    by_cases h2 : it.tag = 2; · simp [h2, valCeskRetNat_word]
    by_cases h3 : it.tag = 3; · simp [h3, valCeskRetPoly_word _ _ (decodeCeskItem_poly_lt hdec)]
    · simp only [h0, h1, h2, h3, decide_false]; exact valRetDone_word false
private theorem tvQbfSetupVal_word (y : Word) : tvQbfSetupVal (wordToVal y) = wordToVal (tvQbfSetupWord y) := by
  dsimp only [tvQbfSetupVal, tvQbfSetupWord]
  have hy : valReplicateBy (.cons .nil (wordToVal y)) .nil = unaryVal (y.length + 1) := by
    rw [valReplicateBy_nil, valSpineLen, valSpineLen_wordToVal]; congr 1; omega
  have hsp : valSpineLen (.cons .nil (.cons .nil (.cons .nil (.cons .nil
      (unaryVal ((y.length + 1) * (y.length + 1))))))) = (y.length + 1) ^ 2 + 4 := by
    simp only [valSpineLen, valSpineLen_unaryVal, Nat.pow_two]; omega
  have hctr : valReplicateBy (.cons .nil (.cons .nil (.cons .nil (.cons .nil (valUnaryProd
      (valReplicateBy (.cons .nil (wordToVal y)) .nil) (valReplicateBy (.cons .nil (wordToVal y)) .nil)))))) .nil =
      wordToVal (List.replicate ((y.length + 1) ^ 2 + 4) false) := by
    rw [hy, valUnaryProd_unary]; have hb := valReplicateBy_bool (.cons .nil (.cons .nil (.cons .nil (.cons .nil
      (unaryVal ((y.length + 1) * (y.length + 1))))))) false
    rw [hsp] at hb; simpa only [← Nat.pow_two, boolToVal] using hb
  rw [hctr, valDecodeShamirQuery_word]; cases decodeShamirQuery y with
  | none => simpa [optToVal, wordToVal] using valPairWord_word [] _
  | some Q =>
    simp only [optToVal, shamirDecodedToVal, valFst, valSnd]; rw [valShamirParams_eq]
    dsimp only [valFst, valSnd, ceskInitWord]
    have hspQ : valSpineLen (.cons .nil (valListLen (listToVal shamirOpToVal (shamirOps Q.qs)))) =
        shamirStepBits Q.qs + 1 := by
      dsimp only [shamirStepBits]
      rw [valSpineLen, valListLen_list, natToVal, valSpineLen_wordToVal, natBits_length]; omega
    have hwU : valSpineLen (unaryVal (shamirWordBits Q.f)) = shamirWordBits Q.f := valSpineLen_unaryVal _
    have hxsZ : valReplicateBy (wordToVal Q.qs) .nil = listToVal natToVal (List.replicate Q.qs.length 0) := by
      rw [valReplicateBy_nil, valSpineLen_wordToVal]; induction Q.qs.length with | zero => rfl | succ _ ih =>
        simp only [unaryVal, List.replicate_succ, listToVal, natToVal_zero]; exact congrArg (Val.cons .nil) ih
    rw [valNatSucc_nat]; cases Q.isPoly
    · dsimp only [boolToVal, valCeskItem]; simp only [Bool.not_false, ↓reduceIte]
      have hs := valEncodeCeskItem_eq _ _ hspQ hwU ⟨0, 0, List.replicate Q.qs.length 0, []⟩
      dsimp only at hs; rw [← hxsZ] at hs; exact (congrArg (fun u => valPairWord u _) hs).trans (valPairWord_word _ _)
    · dsimp only [boolToVal, valCeskItem]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (congrArg (fun u => valPairWord u _)
        (valEncodeCeskItem_eq _ _ hspQ hwU ⟨1, Q.stepIdx + 1, Q.xs, []⟩)).trans (valPairWord_word _ _)
private theorem encodeBody_mass_le {n : Nat} :
    ∀ f : FiniteSearch.Formula n, f.mass ≤ (SATCertificate.encodeBody f).length
  | .var _ => by simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody, SATCertificate.unary_length]
  | .falsum => by simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody]
  | .conj a b => by have := encodeBody_mass_le a; have := encodeBody_mass_le b
                    simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody]; omega
  | .neg a => by have := encodeBody_mass_le a; simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody]; omega
private theorem shamir_query_params_le {y : Word} {Q : ShamirQuery} (h : decodeShamirQuery y = some Q) :
    Q.qs.length ≤ y.length ∧ Q.f.mass ≤ y.length ∧ (shamirOps Q.qs).length ≤ y.length * (y.length + 1) ∧
      shamirStepBits Q.qs + 1 ≤ y.length + 1 ∧
      1 ≤ shamirWordBits Q.f ∧ shamirWordBits Q.f ≤ 729 * (y.length + 1) ^ 9 + 4 := by
  obtain ⟨_, hhdr, _⟩ := decodeShamirQuery_sound h
  have hlen_qbf : (SelfReduciblePSPACE.encodeQBF Q.qs Q.f).length ≤ y.length := by
    have hf := frameWord_length (SelfReduciblePSPACE.encodeQBF Q.qs Q.f); simp only [shamirHdrLen] at hhdr; omega
  have hlen' := hlen_qbf; simp only [SelfReduciblePSPACE.encodeQBF, List.length_append,
    SATCertificate.unary_length] at hlen'
  have hqs_le : Q.qs.length ≤ y.length := by omega
  have hmass_le : Q.f.mass ≤ y.length := by have := encodeBody_mass_le Q.f; omega
  have hops_le : (shamirOps Q.qs).length ≤ y.length * (y.length + 1) :=
    le_trans (shamirOpsFrom_length 0 Q.qs) (Nat.mul_le_mul hqs_le (by omega : 0 + Q.qs.length + 1 ≤ y.length + 1))
  have hsb_le : shamirStepBits Q.qs + 1 ≤ y.length + 1 := by simp only [shamirHdrLen] at hhdr; omega
  have hw_pos : 1 ≤ shamirWordBits Q.f := by
    have := serretDeg_ge_two (shamirExp Q.f); dsimp only [shamirWordBits]; omega
  have hw_le : shamirWordBits Q.f ≤ 729 * (y.length + 1) ^ 9 + 4 := by
    let B := 3 * ((shamirOps Q.qs).length * max 2 Q.f.mass + 1); have hB : B ≤ 9 * (y.length + 1) ^ 3 := by
      have hm2 : max 2 Q.f.mass ≤ 2 * (y.length + 1) := by omega
      have ho2 : (shamirOps Q.qs).length ≤ (y.length + 1) ^ 2 :=
        le_trans hops_le (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.pow_two _).symm.le)
      calc B ≤ 3 * ((y.length + 1) ^ 2 * (2 * (y.length + 1)) + 1) := by dsimp only [B]; gcongr
        _ ≤ 3 * (2 * (y.length + 1) ^ 3 + (y.length + 1) ^ 3) := by
          have h1p : 1 ≤ (y.length + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have h2p : (y.length + 1) ^ 2 * (2 * (y.length + 1)) = 2 * (y.length + 1) ^ 3 := (by ring); omega
        _ = 9 * (y.length + 1) ^ 3 := by ring
    have hub := serretExpFor_ub B; have hdl : shamirWordBits Q.f ≤ 2 ^ shamirWordBits Q.f := Nat.lt_two_pow_self.le
    have hpow : B ^ 3 ≤ 729 * (y.length + 1) ^ 9 := (Nat.pow_le_pow_left hB 3).trans_eq (by ring)
    change serretDeg (serretExpFor B) ≤ 2 ^ serretDeg (serretExpFor B) at hdl
    change serretDeg (serretExpFor B) ≤ 729 * (y.length + 1) ^ 9 + 4; omega
  exact ⟨hqs_le, hmass_le, hops_le, hsb_le, hw_pos, hw_le⟩
private def ceskFrameBound (Q : ShamirQuery) : Nat := 5 + (shamirStepBits Q.qs + 1) +
  Q.qs.length * shamirWordBits Q.f + 2 * (max 2 Q.f.mass + 1) + 1 + (max 2 Q.f.mass + 1) * shamirWordBits Q.f
private theorem encodeCeskItem_length_le (Q : ShamirQuery) (it : CeskItem)
    (hxs : it.xs.length = Q.qs.length) (hp : it.poly.length ≤ max 2 Q.f.mass + 1) :
    (encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) it).length ≤ ceskFrameBound Q := by
  simp only [encodeCeskItem, ceskEncodePoly, frameWord_length, natToWord_length, encodeNatVec_length,
    List.length_append, List.length_replicate, ceskFrameBound, hxs]
  have hm := Nat.mul_le_mul_right (shamirWordBits Q.f) hp; omega
private def ceskSteps (Q : ShamirQuery) : Nat → Word → Bool × Word
  | 0, st => (false, st) | k + 1, st => let r := ceskStepQ Q st; if r.1 then (true, r.2) else ceskSteps Q k r.2
private theorem ceskSteps_add (Q : ShamirQuery) (a b : Nat) (st st' : Word) (ha : ceskSteps Q a st = (false, st')) :
    ∀ i ≤ b, ceskSteps Q (a + i) st = ceskSteps Q i st' := by
  induction a generalizing st with
  | zero => intro i _; simp only [ceskSteps, Prod.mk.injEq] at ha; rcases ha with ⟨_, rfl⟩; simp
  | succ a ih =>
    intro i hi; simp only [ceskSteps, Nat.succ_add] at ha ⊢; cases h1 : (ceskStepQ Q st).1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ha ⊢; exact ih (ceskStepQ Q st).2 ha i hi
    · simp only [h1, ↓reduceIte, Prod.mk.injEq, Bool.true_eq_false] at ha; exact absurd ha.1 False.elim
private theorem ceskStep_pos_lt {qs : List Bool} {pos : Nat} (hp : pos ≤ (shamirOps qs).length) :
    pos < 2 ^ (shamirStepBits qs + 1) := by
  have h1 := lt_two_pow_bitLen (shamirOps qs).length
  have h2 : 2 ^ shamirStepBits qs ≤ 2 ^ (shamirStepBits qs + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  dsimp only [shamirStepBits] at h2 ⊢; omega
private theorem zero_lt_wordPow (Q : ShamirQuery) : 0 < 2 ^ shamirWordBits Q.f ∧ 1 < 2 ^ shamirWordBits Q.f := by
  have h := one_lt_serretPow (shamirExp Q.f); dsimp only [shamirWordBits]; exact ⟨by omega, h⟩
private theorem encCesk_append_ne_nil (sp wl : Nat) (it : CeskItem) (tail : Word) :
    encodeCeskItem sp wl it ++ tail ≠ [] := fun h => by
  have := congrArg List.length h; simp [encodeCeskItem, natToWord_length] at this
private theorem ceskStepQ_pair2 (Q : ShamirQuery) (it c : CeskItem) (rest : Word)
    (ht : it.tag = 2) (hp : it.pos < 2 ^ (shamirStepBits Q.qs + 1)) (hx : it.xs.length = Q.qs.length)
    (hxb : ∀ x ∈ it.xs, x < 2 ^ shamirWordBits Q.f) (hpb : ∀ v ∈ it.poly, v < 2 ^ shamirWordBits Q.f)
    (hc : c.tag < 32) (hpc : c.pos < 2 ^ (shamirStepBits Q.qs + 1)) (hxc : c.xs.length = Q.qs.length)
    (hxbc : ∀ x ∈ c.xs, x < 2 ^ shamirWordBits Q.f) (hpbc : ∀ v ∈ c.poly, v < 2 ^ shamirWordBits Q.f) :
    let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let e := shamirExp Q.f
    let v1 := it.poly.getD 0 0; let op := (shamirOps Q.qs).getD c.pos (.lin 0)
    ceskStepQ Q (encodeCeskItem sp wl it ++ (encodeCeskItem sp wl c ++ rest)) =
      if c.tag = 4 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨5, c.pos, c.xs, [v1]⟩ ++ rest)
      else if c.tag = 5 then (false, encodeCeskItem sp wl ⟨2, 0, c.xs, [gfMul e (c.poly.getD 0 0) v1]⟩ ++ rest)
      else if c.tag = 6 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨7, c.pos, c.xs, [v1]⟩ ++ rest)
      else if c.tag = 7 then (false, encodeCeskItem sp wl
        ⟨2, 0, c.xs, [1 ^^^ gfMul e (1 ^^^ c.poly.getD 0 0) (1 ^^^ v1)]⟩ ++ rest)
      else if c.tag = 8 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨9, c.pos, c.xs, [v1]⟩ ++ rest)
      else if c.tag = 9 then let xj := gfReduce e (c.xs.getD op.var 0)
        (false, encodeCeskItem sp wl ⟨2, 0, c.xs, [gfMul e (1 ^^^ xj) (c.poly.getD 0 0) ^^^ gfMul e xj v1]⟩ ++ rest)
      else if c.tag = 10 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, [v1]⟩ ++ rest)
      else if c.tag = 15 then (false, encodeCeskItem sp wl ⟨0, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨16, c.pos, c.xs, [v1]⟩ ++ rest)
      else if c.tag = 16 then
        (false, encodeCeskItem sp wl ⟨3, 0, c.xs, [c.poly.getD 0 0, c.poly.getD 0 0 ^^^ v1]⟩ ++ rest)
      else (true, [false]) := by
  let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f
  have hd1 := decodeCeskItem_encodeCeskItem (stepPosW := sp) (n := Q.qs.length) (wLen := wl) (it := it)
    (by omega) hp hx hxb hpb (encodeCeskItem sp wl c ++ rest)
  have hd2 := decodeCeskItem_encodeCeskItem (stepPosW := sp) (n := Q.qs.length) (wLen := wl)
    (it := c) hc hpc hxc hxbc hpbc rest
  dsimp only [ceskStepQ, ceskRetNatStep]; rw [hd1]; cases hfr : encodeCeskItem _ _ c ++ rest with
  | nil => exact absurd hfr (encCesk_append_ne_nil _ _ c rest)
  | cons _ _ => dsimp only; rw [← hfr, hd2]; simp only [ht, Nat.reduceEqDiff, ↓reduceIte]
private theorem ceskStepQ_pair3 (Q : ShamirQuery) (it c : CeskItem) (rest : Word)
    (ht : it.tag = 3) (hp : it.pos < 2 ^ (shamirStepBits Q.qs + 1)) (hx : it.xs.length = Q.qs.length)
    (hxb : ∀ x ∈ it.xs, x < 2 ^ shamirWordBits Q.f) (hpb : ∀ v ∈ it.poly, v < 2 ^ shamirWordBits Q.f)
    (hc : c.tag < 32) (hpc : c.pos < 2 ^ (shamirStepBits Q.qs + 1)) (hxc : c.xs.length = Q.qs.length)
    (hxbc : ∀ x ∈ c.xs, x < 2 ^ shamirWordBits Q.f) (hpbc : ∀ v ∈ c.poly, v < 2 ^ shamirWordBits Q.f) :
    let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let e := shamirExp Q.f
    let op := (shamirOps Q.qs).getD c.pos (.lin 0)
    ceskStepQ Q (encodeCeskItem sp wl it ++ (encodeCeskItem sp wl c ++ rest)) =
      if c.tag = 11 then (false, encodeCeskItem sp wl ⟨1, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨12, c.pos, c.xs, it.poly⟩ ++ rest)
      else if c.tag = 12 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, gfPolyMul e c.poly it.poly⟩ ++ rest)
      else if c.tag = 13 then (false, encodeCeskItem sp wl ⟨1, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨14, c.pos, c.xs, it.poly⟩ ++ rest)
      else if c.tag = 14 then (false, encodeCeskItem sp wl ⟨3, 0, c.xs, gfPolyXor [1]
        (gfPolyMul e (gfPolyXor [1] c.poly) (gfPolyXor [1] it.poly))⟩ ++ rest)
      else if c.tag = 17 then (false, encodeCeskItem sp wl ⟨1, c.pos + 1, listUpd c.xs op.var 1, []⟩ ++
        encodeCeskItem sp wl ⟨18, c.pos, c.xs, it.poly⟩ ++ rest)
      else if c.tag = 18 then let xj := gfReduce e (c.xs.getD op.var 0)
        (false, encodeCeskItem sp wl ⟨3, 0, c.xs, gfPolyXor (gfPolyScale e (1 ^^^ xj) c.poly)
          (gfPolyScale e xj it.poly)⟩ ++ rest)
      else (true, [false]) := by
  let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f
  have hd1 := decodeCeskItem_encodeCeskItem (stepPosW := sp) (n := Q.qs.length) (wLen := wl) (it := it)
    (by omega) hp hx hxb hpb (encodeCeskItem sp wl c ++ rest)
  have hd2 := decodeCeskItem_encodeCeskItem (stepPosW := sp) (n := Q.qs.length) (wLen := wl)
    (it := c) hc hpc hxc hxbc hpbc rest
  dsimp only [ceskStepQ, ceskRetPolyStep]; rw [hd1]; cases hfr : encodeCeskItem _ _ c ++ rest with
  | nil => exact absurd hfr (encCesk_append_ne_nil _ _ c rest)
  | cons _ _ => dsimp only; rw [← hfr, hd2]; simp only [ht, Nat.reduceEqDiff, ↓reduceIte]
private theorem cesk_eval_combine_two (Q : ShamirQuery) (B : Nat)
    (st0 st1 st1End st2 st2End stFin : Word) (k1 k2 maxInv1 maxInv2 : Nat)
    (h1 : ceskStepQ Q st0 = (false, st1)) (_ : 1 ≤ k1) (hk1_end : ceskSteps Q k1 st1 = (false, st1End))
    (hk1_inv : ∀ i < k1, (ceskSteps Q i st1).1 = false ∧ (ceskSteps Q i st1).2.length ≤ maxInv1)
    (h1End : ceskStepQ Q st1End = (false, st2)) (_ : 1 ≤ k2) (hk2_end : ceskSteps Q k2 st2 = (false, st2End))
    (hk2_inv : ∀ i < k2, (ceskSteps Q i st2).1 = false ∧ (ceskSteps Q i st2).2.length ≤ maxInv2)
    (h2End : ceskStepQ Q st2End = (false, stFin)) (hB0 : st0.length ≤ B) (hB1 : maxInv1 ≤ B)
    (hB1E : st1End.length ≤ B) (hB2 : maxInv2 ≤ B) (hB2E : st2End.length ≤ B) :
    (∀ i < 1 + k1 + 1 + k2 + 1, (ceskSteps Q i st0).1 = false ∧ (ceskSteps Q i st0).2.length ≤ B) ∧
    ceskSteps Q (1 + k1 + 1 + k2 + 1) st0 = (false, stFin) := by
  have hs1 : ceskSteps Q 1 st0 = (false, st1) := by simp [ceskSteps, h1]
  have hr1 : ceskSteps Q (1 + k1) st0 = (false, st1End) := by rw [ceskSteps_add Q 1 k1 _ _ hs1 k1 le_rfl]; exact hk1_end
  have hs2 : ceskSteps Q (1 + k1 + 1) st0 = (false, st2) := by
    rw [ceskSteps_add Q (1 + k1) 1 _ _ hr1 1 le_rfl]; simp [ceskSteps, h1End]
  have hr2 : ceskSteps Q (1 + k1 + 1 + k2) st0 = (false, st2End) := by
    rw [ceskSteps_add Q (1 + k1 + 1) k2 _ _ hs2 k2 le_rfl]; exact hk2_end
  have hfin : ceskSteps Q (1 + k1 + 1 + k2 + 1) st0 = (false, stFin) := by
    rw [ceskSteps_add Q (1 + k1 + 1 + k2) 1 _ _ hr2 1 le_rfl]; simp [ceskSteps, h2End]
  refine ⟨fun i hi => ?_, hfin⟩
  by_cases hi0 : i = 0; · subst hi0; exact ⟨rfl, hB0⟩
  by_cases hi1 : i < 1 + k1
  · rw [show i = 1 + (i - 1) by omega, ceskSteps_add Q 1 (i - 1) st0 st1 hs1 (i - 1) le_rfl]
    exact ⟨(hk1_inv (i - 1) (by omega)).1, le_trans (hk1_inv (i - 1) (by omega)).2 hB1⟩
  by_cases hi2 : i = 1 + k1; · subst hi2; rw [hr1]; exact ⟨rfl, hB1E⟩
  by_cases hi3 : i < 1 + k1 + 1 + k2
  · rw [show i = (1 + k1 + 1) + (i - (1 + k1 + 1)) by omega,
      ceskSteps_add Q (1 + k1 + 1) (i - (1 + k1 + 1)) st0 st2 hs2 _ le_rfl]
    exact ⟨(hk2_inv (i - (1 + k1 + 1)) (by omega)).1, le_trans (hk2_inv (i - (1 + k1 + 1)) (by omega)).2 hB2⟩
  · rw [show i = 1 + k1 + 1 + k2 by omega, hr2]; exact ⟨rfl, hB2E⟩
private theorem cesk_len_push2_le (F k R a : Nat) (ha : a ≤ F) :
    F * (2 * k + 4) + (a + R) ≤ F * (2 * (k + 1) + 4) + R := by
  have : F * (2 * (k + 1) + 4) = F * (2 * k + 4) + 2 * F := (by ring); omega
private theorem cesk_len_mid_le (F k R a b : Nat) (ha : a ≤ F) (hb : b ≤ F) :
    a + (b + R) ≤ F * (2 * (k + 1) + 4) + R := by
  have : F * 6 ≤ F * (2 * (k + 1) + 4) := Nat.mul_le_mul_left F (by omega); omega
private theorem cesk_len_ops_le (F n R a : Nat) (ha : a ≤ F) :
    F * (2 * n + 2) + (a + R) ≤ F * (2 * (n + 1) + 2) + R := by
  have : F * (2 * (n + 1) + 2) = F * (2 * n + 2) + 2 * F := (by ring); omega
private theorem cesk_xs_upd {Q : ShamirQuery} {xsL : List Nat} (hxl : xsL.length = Q.qs.length)
    (hxb : ∀ x ∈ xsL, x < 2 ^ shamirWordBits Q.f) (j v : Nat) (hv : v < 2 ^ shamirWordBits Q.f) :
    (listUpd xsL j v).length = Q.qs.length ∧ (∀ x ∈ listUpd xsL j v, x < 2 ^ shamirWordBits Q.f) ∧
      @Eq (Fin Q.qs.length → Nat) (listToFinFun (listUpd xsL j v)) (finUpd (listToFinFun xsL) j v) :=
  ⟨by rw [listUpd_length, hxl], listUpd_mem_lt hxb hv j, listToFinFun_listUpd hxl j v⟩
private theorem cesk_lin_var_ge {Q : ShamirQuery} {xsL : List Nat} (hxl : xsL.length = Q.qs.length) {j : Nat}
    (hj : ¬ j < Q.qs.length) : gfReduce (shamirExp Q.f) (xsL.getD j 0) = 0 := by
  have hxsj : xsL.getD j 0 = 0 := List.getD_eq_default _ _ (by omega)
  rw [hxsj]; exact f2Mod_eq_self (by rw [serretPoly_deg]; simp)
private theorem cesk_evalOps_correct (Q : ShamirQuery) : ∀ (n pos : Nat) (_xs rest : Word) (xsL : List Nat),
      n = (shamirOps Q.qs).length - pos → pos ≤ (shamirOps Q.qs).length →
      xsL.length = Q.qs.length → (∀ x ∈ xsL, x < 2 ^ shamirWordBits Q.f) → rest = rest →
      ∃ k, 1 ≤ k ∧ k ≤ 4 * 2 ^ n - 3 ∧ (∀ i < k, (ceskSteps Q i (encodeCeskItem (shamirStepBits Q.qs + 1)
            (shamirWordBits Q.f) ⟨0, pos, xsL, []⟩ ++ rest)).1 = false ∧
          (ceskSteps Q i (encodeCeskItem (shamirStepBits Q.qs + 1)
            (shamirWordBits Q.f) ⟨0, pos, xsL, []⟩ ++ rest)).2.length ≤
            ceskFrameBound Q * (2 * n + 2) + rest.length) ∧
        ceskSteps Q k (encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨0, pos, xsL, []⟩ ++ rest) =
          (false, encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨2, 0, xsL, [evalOps (shamirExp Q.f)
                ((shamirOps Q.qs).drop pos) Q.f (listToFinFun xsL)]⟩ ++ rest) := fun n => by
  let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; induction n with
  | zero =>
    intro pos _ rest xsL hn hpos hxl hxb _; have hlen : pos = (shamirOps Q.qs).length := (by omega); subst hlen
    have hdec := decodeCeskItem_encodeCeskItem (n := Q.qs.length) (it := ⟨0, (shamirOps Q.qs).length, xsL, []⟩)
      (by decide : 0 < 32) (ceskStep_pos_lt le_rfl) hxl hxb (fun _ h => absurd h List.not_mem_nil) rest
    have hst : ceskStepQ Q (encodeCeskItem sp wl ⟨0, (shamirOps Q.qs).length, xsL, []⟩ ++ rest) =
        (false, encodeCeskItem sp wl ⟨2, 0, xsL, [arithEval (shamirExp Q.f) Q.f (listToFinFun xsL)]⟩ ++ rest) := by
      dsimp only [ceskStepQ, ceskEvOpsStep, sp, wl]; rw [hdec]; simp only [↓reduceIte, Nat.lt_irrefl, ↓reduceDIte]
    dsimp only [sp, wl] at hst; refine ⟨1, by decide, by decide, fun i hi => ?_,
      by dsimp only [ceskSteps]; rw [hst]; simp only [List.drop_length, evalOps]; rfl⟩
    rw [show i = 0 by omega]; have hfb := encodeCeskItem_length_le Q ⟨0, (shamirOps Q.qs).length, xsL, []⟩ hxl (by simp)
    exact ⟨rfl, by dsimp only [ceskSteps]; rw [List.length_append]; omega⟩
  | succ n ih =>
    intro pos _ rest xsL hn hpos hxl hxb _; set ops := shamirOps Q.qs; have hlt : pos < ops.length := by omega
    have hdrop : ops.drop pos = ops[pos] :: ops.drop (pos + 1) := List.drop_eq_getElem_cons hlt
    have hdec0 := decodeCeskItem_encodeCeskItem (n := Q.qs.length) (it := ⟨0, pos, xsL, []⟩)
      (by decide : 0 < 32) (ceskStep_pos_lt hpos) hxl hxb (fun _ h => absurd h List.not_mem_nil) rest
    let op := ops[pos]; let cTag : Nat := match op with | .quant false _ => 4 | .quant true _ => 6 | .lin _ => 8
    let xs0 := listUpd xsL op.var 0; let xs1 := listUpd xsL op.var 1
    obtain ⟨hxs0_len, hxs0_b, hfin1⟩ := cesk_xs_upd hxl hxb op.var 0 (zero_lt_wordPow Q).1
    obtain ⟨hxs1_len, hxs1_b, hfin2⟩ := cesk_xs_upd hxl hxb op.var 1 (zero_lt_wordPow Q).2
    let frame1 := encodeCeskItem sp wl ⟨cTag, pos, xsL, []⟩
    have hfr1_le := encodeCeskItem_length_le Q ⟨cTag, pos, xsL, []⟩ hxl (by simp)
    have hst1 : ceskStepQ Q (encodeCeskItem sp wl ⟨0, pos, xsL, []⟩ ++ rest) =
        (false, encodeCeskItem sp wl ⟨0, pos + 1, xs0, []⟩ ++ (frame1 ++ rest)) := by
      dsimp only [ceskStepQ]; rw [hdec0]
      simp only [↓reduceIte, ceskEvOpsStep, hlt, ↓reduceDIte, show shamirOps Q.qs = ops from rfl, List.append_assoc]
      cases hop : ops[pos] with
      | quant q j =>
        have h_op : op = .quant q j := hop; cases q <;> simp [sp, wl, h_op, xs0, frame1, cTag, ShamirOp.var]
      | lin j => have h_op : op = .lin j := hop; simp [sp, wl, h_op, xs0, frame1, cTag, ShamirOp.var]
    obtain ⟨k1, _, _, hk1_inv, hk1_end⟩ := ih (pos + 1) [] (frame1 ++ rest) xs0 (by omega) hlt hxs0_len hxs0_b rfl
    let v0 := evalOps (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs0)
    have hv0_lt := evalOps_lt (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs0)
    let mid1 := encodeCeskItem sp wl ⟨2, 0, xs0, [v0]⟩ ++ (frame1 ++ rest)
    have hcTag_le : cTag ≤ 8 := by dsimp only [cTag]; rcases op with ⟨_ | _, _⟩ | _ <;> dsimp only <;> decide
    let frame2 := encodeCeskItem sp wl ⟨cTag + 1, pos, xsL, [v0]⟩
    have hfr2_le := encodeCeskItem_length_le Q ⟨cTag + 1, pos, xsL, [v0]⟩ hxl (by simp)
    have hget_op : ops.getD pos (.lin 0) = op := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have hst_mid1 : ceskStepQ Q mid1 = (false, encodeCeskItem sp wl ⟨0, pos + 1, xs1, []⟩ ++ (frame2 ++ rest)) := by
      rw [show mid1 = _ from rfl, ceskStepQ_pair2 Q ⟨2, 0, xs0, [v0]⟩ ⟨cTag, pos, xsL, []⟩ rest rfl
        (ceskStep_pos_lt (Nat.zero_le _)) hxs0_len hxs0_b (by simpa [shamirWordBits] using hv0_lt)
        (Nat.lt_of_le_of_lt hcTag_le (by decide)) (ceskStep_pos_lt hpos) hxl hxb
        (fun _ h => absurd h List.not_mem_nil), hget_op]
      simp only [List.getD_cons_zero]; cases hop : ops[pos] with
      | quant q j =>
        have h_op : op = .quant q j := hop; cases q <;> simp [sp, wl, h_op, cTag, frame2, xs1, ShamirOp.var]
      | lin j => have h_op : op = .lin j := hop; simp [sp, wl, h_op, cTag, frame2, xs1, ShamirOp.var]
    obtain ⟨k2, _, _, hk2_inv, hk2_end⟩ := ih (pos + 1) [] (frame2 ++ rest) xs1 (by omega) hlt hxs1_len hxs1_b rfl
    let v1 := evalOps (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs1)
    have hv1_lt := evalOps_lt (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs1)
    let mid2 := encodeCeskItem sp wl ⟨2, 0, xs1, [v1]⟩ ++ (frame2 ++ rest)
    have hst_mid2 : ceskStepQ Q mid2 = (false, encodeCeskItem sp wl
        ⟨2, 0, xsL, [evalOps (shamirExp Q.f) (ops.drop pos) Q.f (listToFinFun xsL)]⟩ ++ rest) := by
      rw [show mid2 = _ from rfl, ceskStepQ_pair2 Q ⟨2, 0, xs1, [v1]⟩ ⟨cTag + 1, pos, xsL, [v0]⟩ rest rfl
        (ceskStep_pos_lt (Nat.zero_le _)) hxs1_len hxs1_b (by simpa [shamirWordBits] using hv1_lt)
        (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hcTag_le (by decide))) (ceskStep_pos_lt hpos) hxl hxb
        (by simpa [shamirWordBits] using hv0_lt), hget_op, hdrop]
      simp only [List.getD_cons_zero]; cases hop : ops[pos] with
      | quant q j =>
        have h_op : op = .quant q j := hop; rw [h_op] at hfin1 hfin2; dsimp only [ShamirOp.var] at hfin1 hfin2
        cases q <;> simp [sp, wl, h_op, cTag, evalOps, ShamirOp.var, xs0, xs1, v0, v1, hfin1, hfin2]
      | lin j =>
        have h_op : op = .lin j := hop; rw [h_op] at hfin1 hfin2; dsimp only [ShamirOp.var] at hfin1 hfin2
        simp only [sp, wl, h_op, cTag, evalOps, finGet, listToFinFun, xs0, xs1, v0, v1, hfin1, hfin2, ShamirOp.var]
        by_cases hj : j < Q.qs.length; · simp [hj, List.getD_eq_getElem?_getD]
        · have := cesk_lin_var_ge hxl hj; simp only [List.getD_eq_getElem?_getD] at this ⊢; simp [hj, this]
    let st0 := encodeCeskItem sp wl ⟨0, pos, xsL, []⟩ ++ rest
    have hfb0 := encodeCeskItem_length_le Q ⟨0, pos, xsL, []⟩ hxl (by simp)
    have hfb_m1 := encodeCeskItem_length_le Q ⟨2, 0, xs0, [v0]⟩ hxs0_len (by simp)
    have hfb_m2 := encodeCeskItem_length_le Q ⟨2, 0, xs1, [v1]⟩ hxs1_len (by simp)
    have hmul4 : 2 * ceskFrameBound Q ≤ ceskFrameBound Q * (2 * (n + 1) + 2) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 4 ≤ 2 * (n + 1) + 2))
    have hcomb := cesk_eval_combine_two Q (ceskFrameBound Q * (2 * (n + 1) + 2) + rest.length)
      st0 _ mid1 _ mid2 _ k1 k2 _ _ hst1 (by omega) hk1_end hk1_inv hst_mid1 (by omega) hk2_end hk2_inv hst_mid2
      (by dsimp only [st0, sp, wl]; rw [List.length_append]; nlinarith)
      (by dsimp only [frame1, sp, wl]; rw [List.length_append]; exact cesk_len_ops_le _ n rest.length _ hfr1_le)
      (by dsimp only [mid1, frame1, sp, wl]; rw [List.length_append, List.length_append]; omega)
      (by dsimp only [frame2, sp, wl]; rw [List.length_append]; exact cesk_len_ops_le _ n rest.length _ hfr2_le)
      (by dsimp only [mid2, frame2, sp, wl]; rw [List.length_append, List.length_append]; omega)
    exact ⟨1 + k1 + 1 + k2 + 1, by omega, by have := @Nat.one_le_two_pow n; rw [Nat.pow_succ]; omega, hcomb.1, hcomb.2⟩
private def CeskPolyPost (Q : ShamirQuery) (n pos : Nat) (rest : Word) (xsL : List Nat) : Prop :=
  ∃ k retPos, 1 ≤ k ∧ k ≤ 6 * 2 ^ n - 3 ∧ retPos ≤ (shamirOps Q.qs).length ∧
    (∀ i < k, (ceskSteps Q i (encodeCeskItem (shamirStepBits Q.qs + 1)
        (shamirWordBits Q.f) ⟨1, pos, xsL, []⟩ ++ rest)).1 = false ∧
      (ceskSteps Q i (encodeCeskItem (shamirStepBits Q.qs + 1)
        (shamirWordBits Q.f) ⟨1, pos, xsL, []⟩ ++ rest)).2.length ≤
        ceskFrameBound Q * (2 * n + 4) + rest.length) ∧
    ceskSteps Q k (encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨1, pos, xsL, []⟩ ++ rest) =
      (false, encodeCeskItem (shamirStepBits Q.qs + 1) (shamirWordBits Q.f) ⟨3, retPos, xsL,
          evalOpsGFPoly (shamirExp Q.f) ((shamirOps Q.qs).drop pos) Q.f (listToFinFun xsL)
            ((shamirOps Q.qs).getD Q.stepIdx (.lin 0)).var⟩ ++ rest)
private theorem cesk_evalPoly_step1_eq (Q : ShamirQuery) (pos : Nat) (xsL : List Nat)
    (rest : Word) (hlt : pos < (shamirOps Q.qs).length) (hxl : xsL.length = Q.qs.length)
    (hxb : ∀ x ∈ xsL, x < 2 ^ shamirWordBits Q.f) :
    let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; let ops := shamirOps Q.qs
    let tv := (ops.getD Q.stepIdx (.lin 0)).var; let st0 := encodeCeskItem sp wl ⟨1, pos, xsL, []⟩ ++ rest
    match ops[pos]'hlt with
    | .quant isEx j => ceskStepQ Q st0 = if j = tv then
        (false, encodeCeskItem sp wl ⟨0, pos, xsL, []⟩ ++ (encodeCeskItem sp wl ⟨10, pos, xsL, []⟩ ++ rest))
      else (false, encodeCeskItem sp wl ⟨1, pos + 1, listUpd xsL j 0, []⟩ ++
        (encodeCeskItem sp wl ⟨if !isEx then 11 else 13, pos, xsL, []⟩ ++ rest))
    | .lin j => ceskStepQ Q st0 = if j = tv then (false, encodeCeskItem sp wl ⟨0, pos + 1, listUpd xsL j 0, []⟩ ++
          (encodeCeskItem sp wl ⟨15, pos, xsL, []⟩ ++ rest))
      else (false, encodeCeskItem sp wl ⟨1, pos + 1, listUpd xsL j 0, []⟩ ++
        (encodeCeskItem sp wl ⟨17, pos, xsL, []⟩ ++ rest)) := by
  have hdec := decodeCeskItem_encodeCeskItem (n := Q.qs.length) (it := ⟨1, pos, xsL, []⟩)
    (by decide : 1 < 32) (ceskStep_pos_lt hlt.le) hxl hxb (fun _ h => absurd h List.not_mem_nil) rest
  dsimp only [ceskStepQ, ceskEvPolyStep]; rw [hdec]
  simp only [Nat.reduceEqDiff, ↓reduceIte, hlt, ↓reduceDIte, List.append_assoc]
  set ops_q := shamirOps Q.qs; change match ops_q[pos]'hlt with | .quant isEx j => _ | .lin j => _
  generalize ops_q[pos]'hlt = op0; cases op0 with
  | quant isEx _ => cases isEx <;> simp | lin _ => dsimp only
private theorem cesk_evalPoly_correct (Q : ShamirQuery) : ∀ (n pos : Nat) (rest : Word) (xsL : List Nat),
      n = (shamirOps Q.qs).length - pos → pos ≤ (shamirOps Q.qs).length →
      xsL.length = Q.qs.length → (∀ x ∈ xsL, x < 2 ^ shamirWordBits Q.f) →
      opDegBound ((shamirOps Q.qs).drop pos) Q.f ((shamirOps Q.qs).getD Q.stepIdx (.lin 0)).var ≤ max 2 Q.f.mass →
      CeskPolyPost Q n pos rest xsL := fun n => by
  let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f; induction n with
  | zero =>
    intro pos rest xsL hn hpos hxl hxb _; have hlen : pos = (shamirOps Q.qs).length := (by omega); subst hlen
    have hdec := decodeCeskItem_encodeCeskItem (n := Q.qs.length) (it := ⟨1, (shamirOps Q.qs).length, xsL, []⟩)
      (by decide : 1 < 32) (ceskStep_pos_lt le_rfl) hxl hxb (fun _ h => absurd h List.not_mem_nil) rest
    have hst : ceskStepQ Q (encodeCeskItem sp wl ⟨1, (shamirOps Q.qs).length, xsL, []⟩ ++ rest) =
        (false, encodeCeskItem sp wl ⟨3, (shamirOps Q.qs).length, xsL,
          arithPoly (shamirExp Q.f) Q.f (listToFinFun xsL)
            ((shamirOps Q.qs).getD Q.stepIdx (.lin 0)).var⟩ ++ rest) := by
      dsimp only [ceskStepQ, ceskEvPolyStep, sp, wl]; rw [hdec]
      simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte]
    refine ⟨1, (shamirOps Q.qs).length, by decide, by decide, le_rfl, fun i hi => ?_,
      by dsimp only [ceskSteps]; rw [hst]; simp only [List.drop_length, evalOpsGFPoly]; rfl⟩
    rw [show i = 0 by omega]; have hfb := encodeCeskItem_length_le Q ⟨1, (shamirOps Q.qs).length, xsL, []⟩ hxl (by simp)
    have : ceskFrameBound Q ≤ ceskFrameBound Q * (2 * 0 + 4) := Nat.le_mul_of_pos_right _ (by decide)
    exact ⟨rfl, by dsimp only [ceskSteps]; rw [List.length_append]; omega⟩
  | succ n ih =>
    intro pos rest xsL hn hpos hxl hxb hdeg; have hlt : pos < (shamirOps Q.qs).length := by omega
    have hn_sub : n = (shamirOps Q.qs).length - (pos + 1) := by omega
    set ops := shamirOps Q.qs; set tv := (ops.getD Q.stepIdx (.lin 0)).var
    have hdrop : ops.drop pos = ops[pos] :: ops.drop (pos + 1) := List.drop_eq_getElem_cons hlt
    have hget_op : ops.getD pos (.lin 0) = ops[pos] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    let st0 := encodeCeskItem sp wl ⟨1, pos, xsL, []⟩ ++ rest
    have hst0_le : st0.length ≤ ceskFrameBound Q * (2 * (n + 1) + 4) + rest.length := by
      have hfb := encodeCeskItem_length_le Q ⟨1, pos, xsL, []⟩ hxl (by simp); dsimp only [st0, sp, wl]
      rw [List.length_append]; have := cesk_len_mid_le (ceskFrameBound Q) n rest.length _ 0 hfb (Nat.zero_le _); omega
    have hstep1 := cesk_evalPoly_step1_eq Q pos xsL rest hlt hxl hxb
    let B := ceskFrameBound Q * (2 * (n + 1) + 4) + rest.length
    have mkFin3 : ∀ (cTag j : Nat) (hct : (∃ isEx, ops[pos] = .quant isEx j ∧ cTag = if !isEx then 11 else 13) ∨
          (ops[pos] = .lin j ∧ cTag = 17)),
        j ≠ tv → opDegBound (ops.drop (pos + 1)) Q.f tv ≤ max 2 Q.f.mass → CeskPolyPost Q (n + 1) pos rest xsL := by
      intro cTag j hct hj hdeg_next; let xs0 := listUpd xsL j 0; let xs1 := listUpd xsL j 1
      obtain ⟨hxs0_len, hxs0_b, hfin1⟩ := cesk_xs_upd hxl hxb j 0 (zero_lt_wordPow Q).1
      obtain ⟨hxs1_len, hxs1_b, hfin2⟩ := cesk_xs_upd hxl hxb j 1 (zero_lt_wordPow Q).2
      let frame1 := encodeCeskItem sp wl ⟨cTag, pos, xsL, []⟩
      have hfr1_le := encodeCeskItem_length_le Q ⟨cTag, pos, xsL, []⟩ hxl (by simp)
      have hst1 : ceskStepQ Q st0 = (false, encodeCeskItem sp wl ⟨1, pos + 1, xs0, []⟩ ++ (frame1 ++ rest)) := by
        have hs1 := hstep1; have hj' := hj; dsimp only [tv, ops] at hj'; simp only [List.getD_eq_getElem?_getD] at hj'
        rcases hct with ⟨isEx, hop, rfl⟩ | ⟨hop, rfl⟩ <;> (
          have hop' := hop; dsimp only [ops] at hop'; simp only [hop'] at hs1
          simpa [hj', tv, ops, st0, xs0, frame1] using hs1)
      obtain ⟨k1, rp1, hk1_1, _, hrp1_le, hk1_inv, hk1_end⟩ :=
        ih (pos + 1) (frame1 ++ rest) xs0 hn_sub hlt hxs0_len hxs0_b hdeg_next
      let v0 := evalOpsGFPoly (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs0) tv
      have hv0_len : v0.length ≤ max 2 Q.f.mass + 1 := le_trans (evalOpsGFPoly_length_le _ _ _ _ _) (by omega)
      have hv0_b := evalOpsGFPoly_mem_lt (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs0) tv
      let mid1 := encodeCeskItem sp wl ⟨3, rp1, xs0, v0⟩ ++ (frame1 ++ rest)
      let frame2 := encodeCeskItem sp wl ⟨cTag + 1, pos, xsL, v0⟩
      have hfr2_le := encodeCeskItem_length_le Q ⟨cTag + 1, pos, xsL, v0⟩ hxl hv0_len
      have hct_lt : cTag + 1 < 32 := by rcases hct with ⟨isEx, _, rfl⟩ | ⟨_, rfl⟩ <;> [cases isEx <;> decide; decide]
      have hst_mid1 : ceskStepQ Q mid1 = (false, encodeCeskItem sp wl ⟨1, pos + 1, xs1, []⟩ ++ (frame2 ++ rest)) := by
        rw [show mid1 = _ from rfl, ceskStepQ_pair3 Q ⟨3, rp1, xs0, v0⟩ ⟨cTag, pos, xsL, []⟩ rest rfl
          (ceskStep_pos_lt hrp1_le) hxs0_len hxs0_b hv0_b (Nat.lt_of_succ_lt hct_lt) (ceskStep_pos_lt hpos)
          hxl hxb (fun _ h => absurd h List.not_mem_nil)]
        rcases hct with ⟨isEx, hop, rfl⟩ | ⟨hop, rfl⟩
        · have hgo := hget_op.trans hop; dsimp only [ops] at hgo
          rw [hgo]; cases isEx <;> simp [sp, wl, xs1, frame2, ShamirOp.var, List.append_assoc]
        · have hgo := hget_op.trans hop; dsimp only [ops] at hgo
          rw [hgo]; simp [sp, wl, xs1, frame2, ShamirOp.var, List.append_assoc]
      obtain ⟨k2, rp2, hk2_1, _, hrp2_le, hk2_inv, hk2_end⟩ :=
        ih (pos + 1) (frame2 ++ rest) xs1 hn_sub hlt hxs1_len hxs1_b hdeg_next
      let v1 := evalOpsGFPoly (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs1) tv
      have hv1_len : v1.length ≤ max 2 Q.f.mass + 1 := le_trans (evalOpsGFPoly_length_le _ _ _ _ _) (by omega)
      have hv1_b := evalOpsGFPoly_mem_lt (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs1) tv
      let mid2 := encodeCeskItem sp wl ⟨3, rp2, xs1, v1⟩ ++ (frame2 ++ rest)
      have hst_mid2 : ceskStepQ Q mid2 = (false, encodeCeskItem sp wl
          ⟨3, 0, xsL, evalOpsGFPoly (shamirExp Q.f) (ops.drop pos) Q.f (listToFinFun xsL) tv⟩ ++ rest) := by
        rw [show mid2 = _ from rfl, ceskStepQ_pair3 Q ⟨3, rp2, xs1, v1⟩ ⟨cTag + 1, pos, xsL, v0⟩ rest rfl
          (ceskStep_pos_lt hrp2_le) hxs1_len hxs1_b hv1_b hct_lt (ceskStep_pos_lt hpos) hxl hxb hv0_b]
        have hv0' : v0 = evalOpsGFPoly (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (finUpd (listToFinFun xsL) j 0) tv :=
          by dsimp only [v0]; rw [hfin1]
        have hv1' : v1 = evalOpsGFPoly (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (finUpd (listToFinFun xsL) j 1) tv :=
          by dsimp only [v1]; rw [hfin2]
        rcases hct with ⟨isEx, hop, rfl⟩ | ⟨hop, rfl⟩
        · rw [show ops.drop pos = .quant isEx j :: ops.drop (pos + 1) from by rw [hdrop, hop]]
          cases isEx <;> simp [sp, wl, evalOpsGFPoly, hj, ← hv0', ← hv1']
        · have hgo := hget_op.trans hop; dsimp only [ops] at hgo
          simp only [sp, wl, hgo, show ops.drop pos = .lin j :: ops.drop (pos + 1) from by rw [hdrop, hop],
            evalOpsGFPoly, hj, ↓reduceIte, ← hv0', ← hv1', finGet, listToFinFun, ShamirOp.var]
          by_cases hjl : j < Q.qs.length; · simp [hjl, List.getD_eq_getElem?_getD]
          · have := cesk_lin_var_ge hxl hjl; simp only [List.getD_eq_getElem?_getD] at this ⊢; simp [hjl, this]
      have hfb_m1 := encodeCeskItem_length_le Q ⟨3, rp1, xs0, v0⟩ hxs0_len hv0_len
      have hfb_m2 := encodeCeskItem_length_le Q ⟨3, rp2, xs1, v1⟩ hxs1_len hv1_len
      have hcomb := cesk_eval_combine_two Q B st0 _ mid1 _ mid2 _ k1 k2 _ _ hst1 hk1_1 hk1_end hk1_inv hst_mid1
        hk2_1 hk2_end hk2_inv hst_mid2 hst0_le
        (by rw [List.length_append]; exact cesk_len_push2_le _ n rest.length _ hfr1_le)
        (by dsimp only [mid1]; rw [List.length_append, List.length_append]
            exact cesk_len_mid_le _ n rest.length _ _ hfb_m1 hfr1_le)
        (by rw [List.length_append]; exact cesk_len_push2_le _ n rest.length _ hfr2_le)
        (by dsimp only [mid2]; rw [List.length_append, List.length_append]
            exact cesk_len_mid_le _ n rest.length _ _ hfb_m2 hfr2_le)
      exact ⟨1 + k1 + 1 + k2 + 1, 0, by omega, by have := @Nat.one_le_two_pow n; rw [Nat.pow_succ]; omega,
        Nat.zero_le _, hcomb.1, hcomb.2⟩
    cases hop : ops[pos] with
    | quant isEx j =>
      by_cases hj : j = tv
      · let frame1 := encodeCeskItem sp wl ⟨10, pos, xsL, []⟩
        have hfr1_le := encodeCeskItem_length_le Q ⟨10, pos, xsL, []⟩ hxl (by simp)
        have hst1 : ceskStepQ Q st0 = (false, encodeCeskItem sp wl ⟨0, pos, xsL, []⟩ ++ (frame1 ++ rest)) := by
          have hop' : ops[pos] = .quant isEx j := hop; dsimp only [ops] at hop'
          have hs1 := hstep1; simp only [hop'] at hs1; simpa [hj, tv, ops, st0, frame1] using hs1
        obtain ⟨k1, hk1_1, hk1_le, hk1_inv, hk1_end⟩ :=
          cesk_evalOps_correct Q (n + 1) pos [] (frame1 ++ rest) xsL hn hpos hxl hxb rfl
        let v0 := evalOps (shamirExp Q.f) (ops.drop pos) Q.f (listToFinFun xsL)
        have hv0_lt := evalOps_lt (shamirExp Q.f) (ops.drop pos) Q.f (listToFinFun xsL)
        let mid1 := encodeCeskItem sp wl ⟨2, 0, xsL, [v0]⟩ ++ (frame1 ++ rest)
        have hst_mid1 : ceskStepQ Q mid1 = (false, encodeCeskItem sp wl ⟨3, 0, xsL, [v0]⟩ ++ rest) := by
          rw [show mid1 = _ from rfl, ceskStepQ_pair2 Q ⟨2, 0, xsL, [v0]⟩ ⟨10, pos, xsL, []⟩ rest rfl
            (ceskStep_pos_lt (Nat.zero_le _)) hxl hxb (by simpa [shamirWordBits] using hv0_lt) (by decide : 10 < 32)
            (ceskStep_pos_lt hpos) hxl hxb (fun _ h => absurd h List.not_mem_nil)]; simp [sp, wl]
        have hs1 : ceskSteps Q 1 st0 = (false, encodeCeskItem sp wl ⟨0, pos, xsL, []⟩ ++ (frame1 ++ rest)) := by
          dsimp only [ceskSteps]; rw [hst1]; rfl
        have hr1 : ceskSteps Q (1 + k1) st0 = (false, mid1) := by
          rw [ceskSteps_add Q 1 k1 st0 _ hs1 k1 le_rfl]; exact hk1_end
        have h2pow : 2 ≤ 2 ^ (n + 1) := by have := @Nat.one_le_two_pow n; rw [Nat.pow_succ]; omega
        have hpowS : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        refine ⟨1 + k1 + 1, 0, by omega, by omega, Nat.zero_le _, fun i hi => ?_, by
          rw [ceskSteps_add Q (1 + k1) 1 st0 mid1 hr1 1 le_rfl]
          simp only [ceskSteps, hst_mid1, ↓reduceIte, Bool.false_eq_true]
          have hd' : (shamirOps Q.qs).drop pos = .quant isEx j :: ops.drop (pos + 1) := by
            change ops.drop pos = _; rw [hdrop, hop]
          have hv_eq : [v0] = [evalOps (shamirExp Q.f) (.quant isEx j :: ops.drop (pos + 1)) Q.f
              (listToFinFun xsL)] := by dsimp only [v0]; rw [hdrop, hop]
          rw [hd', hv_eq]; dsimp only [tv, ops] at hj ⊢; cases isEx <;> simp [sp, wl, evalOpsGFPoly, hj]⟩
        by_cases hi0 : i = 0; · subst hi0; exact ⟨rfl, hst0_le⟩
        by_cases hi1 : i < 1 + k1
        · rw [show i = 1 + (i - 1) by omega, ceskSteps_add Q 1 (i - 1) st0 _ hs1 (i - 1) le_rfl]
          have hs := hk1_inv (i - 1) (by omega); have hs2 := hs.2; dsimp only [sp, wl] at hs2 ⊢
          rw [List.length_append] at hs2; have hfr1' : frame1.length ≤ ceskFrameBound Q := hfr1_le
          have hfb_eq : ceskFrameBound Q * (2 * (n + 1) + 4) =
              ceskFrameBound Q * (2 * (n + 1) + 2) + 2 * ceskFrameBound Q := by ring
          exact ⟨hs.1, by omega⟩
        · rw [show i = 1 + k1 by omega, hr1]; have hfb := encodeCeskItem_length_le Q ⟨2, 0, xsL, [v0]⟩ hxl (by simp)
          refine ⟨rfl, ?_⟩; dsimp only [mid1]; rw [List.length_append, List.length_append]
          exact cesk_len_mid_le _ n rest.length _ _ hfb hfr1_le
      · refine mkFin3 (if !isEx then 11 else 13) j (Or.inl ⟨isEx, hop, rfl⟩) hj ?_
        have : opDegBound (ops.drop pos) Q.f tv = 2 * opDegBound (ops.drop (pos + 1)) Q.f tv := by
          rw [hdrop, hop]; simp [opDegBound, hj]
        omega
    | lin j =>
      by_cases hj : j = tv
      · let xs0 := listUpd xsL j 0; let xs1 := listUpd xsL j 1
        obtain ⟨hxs0_len, hxs0_b, hfin1⟩ := cesk_xs_upd hxl hxb j 0 (zero_lt_wordPow Q).1
        obtain ⟨hxs1_len, hxs1_b, hfin2⟩ := cesk_xs_upd hxl hxb j 1 (zero_lt_wordPow Q).2
        let frame1 := encodeCeskItem sp wl ⟨15, pos, xsL, []⟩
        have hfr1_le := encodeCeskItem_length_le Q ⟨15, pos, xsL, []⟩ hxl (by simp)
        have hst1 : ceskStepQ Q st0 = (false, encodeCeskItem sp wl ⟨0, pos + 1, xs0, []⟩ ++ (frame1 ++ rest)) := by
          have hop' : ops[pos] = .lin j := hop; dsimp only [ops] at hop'
          have hs1 := hstep1; simp only [hop'] at hs1; simpa [hj, tv, ops, st0, xs0, frame1] using hs1
        obtain ⟨k1, hk1_1, _, hk1_inv, hk1_end⟩ :=
          cesk_evalOps_correct Q n (pos + 1) [] (frame1 ++ rest) xs0 hn_sub hlt hxs0_len hxs0_b rfl
        let v0 := evalOps (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs0)
        have hv0_lt := evalOps_lt (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs0)
        let mid1 := encodeCeskItem sp wl ⟨2, 0, xs0, [v0]⟩ ++ (frame1 ++ rest)
        let frame2 := encodeCeskItem sp wl ⟨16, pos, xsL, [v0]⟩
        have hfr2_le := encodeCeskItem_length_le Q ⟨16, pos, xsL, [v0]⟩ hxl (by simp)
        have hst_mid1 : ceskStepQ Q mid1 = (false, encodeCeskItem sp wl ⟨0, pos + 1, xs1, []⟩ ++ (frame2 ++ rest)) := by
          rw [show mid1 = _ from rfl, ceskStepQ_pair2 Q ⟨2, 0, xs0, [v0]⟩ ⟨15, pos, xsL, []⟩ rest rfl
            (ceskStep_pos_lt (Nat.zero_le _)) hxs0_len hxs0_b (by simpa [shamirWordBits] using hv0_lt)
            (by decide : 15 < 32) (ceskStep_pos_lt hpos) hxl hxb (fun _ h => absurd h List.not_mem_nil)]
          have hgo := hget_op.trans hop; dsimp only [ops] at hgo
          rw [hgo]; simp [sp, wl, xs1, frame2, ShamirOp.var, List.append_assoc]
        obtain ⟨k2, hk2_1, _, hk2_inv, hk2_end⟩ :=
          cesk_evalOps_correct Q n (pos + 1) [] (frame2 ++ rest) xs1 hn_sub hlt hxs1_len hxs1_b rfl
        let v1 := evalOps (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs1)
        have hv1_lt := evalOps_lt (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (listToFinFun xs1)
        let mid2 := encodeCeskItem sp wl ⟨2, 0, xs1, [v1]⟩ ++ (frame2 ++ rest)
        have hst_mid2 : ceskStepQ Q mid2 = (false, encodeCeskItem sp wl
            ⟨3, 0, xsL, evalOpsGFPoly (shamirExp Q.f) (ops.drop pos) Q.f (listToFinFun xsL) tv⟩ ++ rest) := by
          rw [show mid2 = _ from rfl, ceskStepQ_pair2 Q ⟨2, 0, xs1, [v1]⟩ ⟨16, pos, xsL, [v0]⟩ rest rfl
            (ceskStep_pos_lt (Nat.zero_le _)) hxs1_len hxs1_b (by simpa [shamirWordBits] using hv1_lt)
            (by decide : 16 < 32) (ceskStep_pos_lt hpos) hxl hxb (by simpa [shamirWordBits] using hv0_lt)]
          have hv0' : v0 = evalOps (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (finUpd (listToFinFun xsL) j 0) := by
            dsimp only [v0]; rw [hfin1]
          have hv1' : v1 = evalOps (shamirExp Q.f) (ops.drop (pos + 1)) Q.f (finUpd (listToFinFun xsL) j 1) := by
            dsimp only [v1]; rw [hfin2]
          rw [hj] at hv0' hv1'; simp only [sp, wl,
            show ops.drop pos = .lin j :: ops.drop (pos + 1) from by rw [hdrop, hop],
            evalOpsGFPoly, hj, Nat.reduceEqDiff, ↓reduceIte, ← hv0', ← hv1', List.getD_cons_zero]
        have hcomb := cesk_eval_combine_two Q B st0 _ mid1 _ mid2 _ k1 k2 _ _ hst1 hk1_1 hk1_end hk1_inv
          hst_mid1 hk2_1 hk2_end hk2_inv hst_mid2 hst0_le
          (by rw [List.length_append]; exact le_trans (cesk_len_ops_le _ n rest.length _ hfr1_le)
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
          (by dsimp only [mid1]; rw [List.length_append, List.length_append]
              exact cesk_len_mid_le _ n rest.length _ _
                (encodeCeskItem_length_le Q ⟨2, 0, xs0, [v0]⟩ hxs0_len (by simp)) hfr1_le)
          (by rw [List.length_append]; exact le_trans (cesk_len_ops_le _ n rest.length _ hfr2_le)
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
          (by dsimp only [mid2]; rw [List.length_append, List.length_append]
              exact cesk_len_mid_le _ n rest.length _ _
                (encodeCeskItem_length_le Q ⟨2, 0, xs1, [v1]⟩ hxs1_len (by simp)) hfr2_le)
        exact ⟨1 + k1 + 1 + k2 + 1, 0, by omega, by have := @Nat.one_le_two_pow n; rw [Nat.pow_succ]; omega,
          Nat.zero_le _, hcomb.1, hcomb.2⟩
      · refine mkFin3 17 j (Or.inr ⟨hop, rfl⟩) hj ?_
        have : opDegBound (ops.drop pos) Q.f tv = opDegBound (ops.drop (pos + 1)) Q.f tv := by
          rw [hdrop, hop]; simp [opDegBound, hj]
        omega
private def tvQbfCeskStep (y st : Word) : Bool × Word :=
  match decodeShamirQuery y with | none => (true, [false]) | some Q => ceskStepQ Q st
private def tvQbfInitSt (y : Word) : Word := match decodeShamirQuery y with | none => [] | some Q => ceskInitWord Q
private theorem tvQbfStepWord_pair (y st : Word) : tvQbfStepWord (pairWord y st) =
      if (tvQbfCeskStep y st).1 then pairWord (tvQbfCeskStep y st).2 []
      else pairWord [] (tvQbfCeskStep y st).2 := by
  dsimp only [tvQbfStepWord, tvQbfCeskStep]; rw [unpairWord_pairWord]; dsimp only
  by_cases hnone : decodeShamirQuery y = none; · simp [hnone]
  · obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp hnone; simp [hQ]
private theorem tvQbfSetupWord_eq (y : Word) :
    tvQbfSetupWord y = pairWord (tvQbfInitSt y) (List.replicate ((y.length + 1) ^ 2 + 4) false) := by
  dsimp only [tvQbfSetupWord, tvQbfInitSt]; cases decodeShamirQuery y <;> rfl
private theorem ceskSteps_step_eq (Q : ShamirQuery) (st : Word) (i : Nat) (hi : (ceskSteps Q i st).1 = false) :
    ceskStepQ Q (ceskSteps Q i st).2 = ((ceskSteps Q (i + 1) st).1, (ceskSteps Q (i + 1) st).2) := by
  induction i generalizing st with
  | zero => simp only [ceskSteps]; cases h : (ceskStepQ Q st).1 <;>
      [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;> exact Prod.ext h rfl
  | succ i ih => simp only [ceskSteps] at hi ⊢; cases h : (ceskStepQ Q st).1 with
    | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hi ⊢; exact ih (ceskStepQ Q st).2 hi
    | true => simp only [h, ↓reduceIte] at hi; exact absurd hi (by decide)
private theorem ceskFrameBound_le {y : Word} {Q : ShamirQuery} (hdec : decodeShamirQuery y = some Q) :
    ceskFrameBound Q ≤ 2945 * (y.length + 1) ^ 10 ∧ (shamirOps Q.qs).length ≤ (y.length + 1) ^ 2 := by
  obtain ⟨hqs, hmass, hops, hsb, _, hw⟩ := shamir_query_params_le hdec; have hN : 1 ≤ y.length + 1 := Nat.succ_pos _
  have hops2 : (shamirOps Q.qs).length ≤ (y.length + 1) ^ 2 :=
    hops.trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_eq (Nat.pow_two _).symm)
  have hw' : shamirWordBits Q.f ≤ 733 * (y.length + 1) ^ 9 := by
    have h1 : 1 ≤ (y.length + 1) ^ 9 := Nat.one_le_pow _ _ hN; omega
  have hqm : Q.qs.length * shamirWordBits Q.f ≤ 733 * (y.length + 1) ^ 10 :=
    (Nat.mul_le_mul (by omega : Q.qs.length ≤ y.length + 1) hw').trans_eq (by ring)
  have hmm : (max 2 Q.f.mass + 1) * shamirWordBits Q.f ≤ 2199 * (y.length + 1) ^ 10 :=
    (Nat.mul_le_mul (by omega : max 2 Q.f.mass + 1 ≤ 3 * (y.length + 1)) hw').trans_eq (by ring)
  have h10 : 1 ≤ (y.length + 1) ^ 10 := Nat.one_le_pow _ _ hN
  have h1_10 : y.length + 1 ≤ (y.length + 1) ^ 10 := Nat.le_self_pow (by decide) _
  dsimp only [ceskFrameBound]; exact ⟨by omega, hops2⟩
private theorem cesk_trace_finish (Q : ShamirQuery) (y : Word) (hdec : decodeShamirQuery y = some Q) (k : Nat)
    (st0 : Word) (hinit : tvQbfInitSt y = st0) (hk_inv : ∀ i < k, (ceskSteps Q i st0).1 = false)
    (hk_end_false : (ceskSteps Q k st0).1 = false) (hk_halt : ceskStepQ Q (ceskSteps Q k st0).2 = (true, [tvQBF y])) :
    (∀ i < k, tvQbfCeskStep y (ceskSteps Q i (tvQbfInitSt y)).2 = (false, (ceskSteps Q (i + 1) (tvQbfInitSt y)).2)) ∧
    tvQbfCeskStep y (ceskSteps Q k (tvQbfInitSt y)).2 = (true, [tvQBF y]) := by
  refine ⟨fun i hi => ?_, by rw [hinit]; simp only [tvQbfCeskStep, hdec]; exact hk_halt⟩
  rw [hinit]; have hs := ceskSteps_step_eq Q st0 i (hk_inv i hi)
  have hfl : (ceskSteps Q (i + 1) st0).1 = false :=
    if h1 : i + 1 < k then hk_inv _ h1 else by rw [show i + 1 = k by omega]; exact hk_end_false
  simp only [tvQbfCeskStep, hdec]; rw [hs, hfl]
private theorem tvQBF_cesk_run (y : Word) : ∃ k : Nat, k < 2 ^ ((y.length + 1) ^ 2 + 4) ∧ ∃ trace : Nat → Word,
      trace 0 = tvQbfInitSt y ∧ (∀ i < k, tvQbfCeskStep y (trace i) = (false, trace (i + 1))) ∧
      (∀ i ≤ k, (trace i).length ≤ 17670 * (y.length + 1) ^ 12) ∧ tvQbfCeskStep y (trace k) = (true, [tvQBF y]) := by
  cases hdec : decodeShamirQuery y with
  | none => exact ⟨0, Nat.pow_pos (by decide), fun _ => [], by simp [tvQbfInitSt, hdec],
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => by simp, by simp [tvQbfCeskStep, tvQBF, hdec]⟩
  | some Q =>
    obtain ⟨_, _, hvalid⟩ := decodeShamirQuery_sound hdec; obtain ⟨hfb_le, hops2⟩ := ceskFrameBound_le hdec
    have hst_bound : ∀ n ≤ (y.length + 1) ^ 2, ceskFrameBound Q * (2 * n + 4) ≤ 17670 * (y.length + 1) ^ 12 :=
      fun n hn => have : 1 ≤ (y.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        (Nat.mul_le_mul hfb_le (by omega : 2 * n + 4 ≤ 6 * (y.length + 1) ^ 2)).trans_eq (by ring)
    have hfb12 : ceskFrameBound Q ≤ 17670 * (y.length + 1) ^ 12 :=
      le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)) (hst_bound 0 (Nat.zero_le _))
    have hpow_lt : ∀ m ≤ (y.length + 1) ^ 2, 6 * 2 ^ m < 2 ^ ((y.length + 1) ^ 2 + 4) := fun m hm => by
      have := @Nat.one_le_two_pow m
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m + 3 ≤ (y.length + 1) ^ 2 + 4)
      rw [Nat.pow_add] at h3; change 2 ^ m * 8 ≤ _ at h3; omega
    let sp := shamirStepBits Q.qs + 1; let wl := shamirWordBits Q.f
    rcases hvalid with ⟨hxs_len, hxs_lt, hrest_v⟩; cases hP : Q.isPoly with
    | false =>
      let xsZ := List.replicate Q.qs.length 0; have hxz_len : xsZ.length = Q.qs.length := List.length_replicate
      have hxz_b : ∀ x ∈ xsZ, x < 2 ^ wl :=
        fun _ hx => by rw [(List.mem_replicate.mp hx).2]; exact (zero_lt_wordPow Q).1
      obtain ⟨k, _, hk_le, hk_inv, hk_end⟩ := cesk_evalOps_correct Q
        (shamirOps Q.qs).length 0 [] [] xsZ (Nat.sub_zero _).symm (Nat.zero_le _) hxz_len hxz_b rfl
      have hinit : tvQbfInitSt y = encodeCeskItem sp wl ⟨0, 0, xsZ, []⟩ ++ [] := by
        simp [tvQbfInitSt, hdec, ceskInitWord, hP, xsZ, sp, wl]
      have hh := cesk_trace_finish Q y hdec k _ hinit (fun i hi => (hk_inv i hi).1) (by rw [hk_end]) (by
        rw [hk_end]; simp only [List.append_nil, tvQBF, hdec, hP, Bool.not_false, ↓reduceIte]
        have hv_lt := evalOps_lt (shamirExp Q.f) ((shamirOps Q.qs).drop 0) Q.f (listToFinFun xsZ)
        have hdec_end := decodeCeskItem_encodeCeskItem (n := Q.qs.length)
          (it := ⟨2, 0, xsZ, [evalOps (shamirExp Q.f) ((shamirOps Q.qs).drop 0) Q.f (listToFinFun xsZ)]⟩)
          (by decide : 2 < 32) (ceskStep_pos_lt (qs := Q.qs) (Nat.zero_le _)) hxz_len hxz_b
          (by simpa [shamirWordBits, wl] using hv_lt) []
        simp only [List.append_nil] at hdec_end; dsimp only [ceskStepQ, ceskRetNatStep]; rw [hdec_end]
        simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero]
        have hfx : listToFinFun xsZ = fun _ : Fin Q.qs.length => 0 := by funext j; simp [listToFinFun, xsZ]
        rw [List.drop_zero, hfx, evalOps_shamirOps_eq_evalQBF]; cases SelfReduciblePSPACE.evalQBF Q.qs Q.f <;> rfl)
      refine ⟨k, lt_of_le_of_lt (by omega) (hpow_lt _ hops2), fun i => (ceskSteps Q i (tvQbfInitSt y)).2,
        rfl, hh.1, fun i hi => ?_, hh.2⟩
      rw [hinit]; by_cases hik : i < k
      · exact (hk_inv i hik).2.trans (by simp only [List.length_nil, Nat.add_zero]; exact (Nat.mul_le_mul_left _
          (by omega : 2 * (shamirOps Q.qs).length + 2 ≤ 2 * (shamirOps Q.qs).length + 4)).trans (hst_bound _ hops2))
      · rw [show i = k by omega]; dsimp only; rw [hk_end, List.append_nil]
        exact (encodeCeskItem_length_le Q ⟨2, 0, xsZ, _⟩ hxz_len (by simp)).trans hfb12
    | true =>
      simp only [hP, ↓reduceIte] at hrest_v; rcases hrest_v with ⟨hstep_lt, _, _⟩
      have hdeg := shamirOps_deg_le Q.qs Q.f Q.stepIdx hstep_lt; dsimp only at hdeg
      have hget_v : ((shamirOps Q.qs).getD Q.stepIdx (.lin 0)).var =
          let ops_q := shamirOps Q.qs; (ops_q[Q.stepIdx]'hstep_lt).var := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep_lt]; rfl
      rw [← hget_v] at hdeg; obtain ⟨k, retPos, _, hk_le, hrp_le, hk_inv, hk_end⟩ := cesk_evalPoly_correct Q
        ((shamirOps Q.qs).length - (Q.stepIdx + 1)) (Q.stepIdx + 1) [] Q.xs rfl hstep_lt hxs_len hxs_lt hdeg
      have hinit : tvQbfInitSt y = encodeCeskItem sp wl ⟨1, Q.stepIdx + 1, Q.xs, []⟩ ++ [] := by
        simp [tvQbfInitSt, hdec, ceskInitWord, hP, sp, wl]
      have hk_lt : k < 2 ^ ((y.length + 1) ^ 2 + 4) := by
        have := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (Nat.sub_le (shamirOps Q.qs).length (Q.stepIdx + 1)))
        exact lt_of_le_of_lt (by omega) (hpow_lt _ hops2)
      have hh := cesk_trace_finish Q y hdec k _ hinit (fun i hi => (hk_inv i hi).1) (by rw [hk_end]) (by
        rw [hk_end]; simp only [List.append_nil, tvQBF, hdec, hP]
        have hdec_end := decodeCeskItem_encodeCeskItem (n := Q.qs.length)
          (it := ⟨3, retPos, Q.xs, evalOpsGFPoly (shamirExp Q.f) ((shamirOps Q.qs).drop (Q.stepIdx + 1)) Q.f
            (listToFinFun Q.xs) ((shamirOps Q.qs).getD Q.stepIdx (.lin 0)).var⟩)
          (by decide : 3 < 32) (ceskStep_pos_lt hrp_le) hxs_len hxs_lt (evalOpsGFPoly_mem_lt _ _ _ _ _) []
        simp only [List.append_nil] at hdec_end; dsimp only [ceskStepQ, ceskRetPolyStep]; rw [hdec_end]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rfl)
      refine ⟨k, hk_lt, fun i => (ceskSteps Q i (tvQbfInitSt y)).2, rfl, hh.1, fun i hi => ?_, hh.2⟩
      rw [hinit]; by_cases hik : i < k
      · exact (hk_inv i hik).2.trans
          (by simp only [List.length_nil, Nat.add_zero]; exact hst_bound _ (le_trans (Nat.sub_le _ _) hops2))
      · rw [show i = k by omega]; dsimp only; rw [hk_end, List.append_nil]
        exact (encodeCeskItem_length_le Q ⟨3, retPos, Q.xs, _⟩ hxs_len
          (le_trans (evalOpsGFPoly_length_le _ _ _ _ _) (by omega))).trans hfb12
private abbrev ir14_0 : Fin 14 := 0  private abbrev ir14_1 : Fin 14 := 1
private abbrev ir14_2 : Fin 14 := 2  private abbrev ir14_3 : Fin 14 := 3
private abbrev ir14_10 : Fin 14 := 10  private abbrev ir14_11 : Fin 14 := 11
private abbrev ir14_12 : Fin 14 := 12  private abbrev ir14_13 : Fin 14 := 13
private def setR14 (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 : Word) : RState 14 := fun i => match i.val with
  | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | 5 => r5 | 6 => r6
  | 7 => r7 | 8 => r8 | 9 => r9 | 10 => r10 | 11 => r11 | 12 => r12 | _ => r13
private abbrev lift6to14 (P : RProg 6) : RProg 14 := liftRProg (offsetEmbed 0 (by omega)) P
private abbrev lift10to14 (P : RProg 10) : RProg 14 := liftRProg (offsetEmbed 0 (by omega)) P
private abbrev s14 (a b c d y st ctr fl : Word) : RState 14 := setR14 a b c d [] [] [] [] [] [] y st ctr fl
private theorem s14_0 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_0 = a := rfl
private theorem s14_1 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_1 = b := rfl
private theorem s14_2 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_2 = c := rfl
private theorem s14_3 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_3 = d := rfl
private theorem s14_10 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_10 = y := rfl
private theorem s14_11 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_11 = st := rfl
private theorem s14_12 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_12 = ctr := rfl
private theorem s14_13 (a b c d y st ctr fl : Word) : s14 a b c d y st ctr fl ir14_13 = fl := rfl
private theorem supd_s14_0 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_0 x = s14 x b c d y s k f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_1 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_1 x = s14 a x c d y s k f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_2 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_2 x = s14 a b x d y s k f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_3 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_3 x = s14 a b c x y s k f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_10 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_10 x = s14 a b c d x s k f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_11 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_11 x = s14 a b c d y x k f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_12 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_12 x = s14 a b c d y s x f := by funext i; fin_cases i <;> rfl
private theorem supd_s14_13 (a b c d y s k f x : Word) :
    supd (s14 a b c d y s k f) ir14_13 x = s14 a b c d y s k x := by funext i; fin_cases i <;> rfl
private theorem rtotalLen_s14 (a b c d y st ctr fl : Word) : rtotalLen (s14 a b c d y st ctr fl) =
    a.length + b.length + c.length + d.length + y.length + st.length + ctr.length + fl.length := by
  unfold rtotalLen totalLen stoList
  change (List.map List.length [a, b, c, d, [], [], [], [], [], [], y, st, ctr, fl]).sum = _; simp [Nat.add_assoc]
private theorem pop0_push2_14 (b0 : Bool) (xs b acc y : Word) :
    RRun (.popBit ir14_0 .nop (.pushBit ir14_2 false) (.pushBit ir14_2 true))
      (s14 (b0 :: (xs ++ b)) (List.replicate xs.length false) acc [] y [] [] [])
      (s14 (xs ++ b) (List.replicate xs.length false) (b0 :: acc) [] y [] [] [])
      2 (2 * xs.length + b.length + acc.length + y.length + 2) := by
  have hp : RRun (if b0 then .pushBit ir14_2 true else .pushBit ir14_2 false)
      (s14 (xs ++ b) (List.replicate xs.length false) acc [] y [] [] [])
      (s14 (xs ++ b) (List.replicate xs.length false) (b0 :: acc) [] y [] [] [])
      1 (xs.length + b.length + xs.length + acc.length + y.length + 1) := by
    cases b0 <;> simpa [s14_2, supd_s14_2, rtotalLen_s14] using
      RRun.pushBit ir14_2 _ (s14 (xs ++ b) (List.replicate xs.length false) acc [] y [] [] [])
  have hpc := RRun.popBitCons (s14_0 (b0 :: (xs ++ b)) (List.replicate xs.length false) acc [] y [] [] [])
    (pN := .nop) (p0 := .pushBit ir14_2 false) (p1 := .pushBit ir14_2 true) (by rw [supd_s14_0]; exact hp)
  rw [rtotalLen_s14] at hpc; simp only [List.length_nil, List.length_cons, List.length_replicate,
    List.length_append] at hpc; exact hpc.mono le_rfl (max_le (by omega) (by omega))
private theorem pop0_self_14 (b0 : Bool) (y st ctr : Word) :
    RRun (.popBit ir14_0 .nop (.pushBit ir14_0 false) (.pushBit ir14_0 true))
      (s14 [b0] [] [] [] y st ctr []) (s14 [b0] [] [] [] y st ctr []) 2 (y.length + st.length + ctr.length + 1) := by
  have hp : RRun (if b0 then .pushBit ir14_0 true else .pushBit ir14_0 false) (s14 [] [] [] [] y st ctr [])
      (s14 [b0] [] [] [] y st ctr []) 1 (y.length + st.length + ctr.length + 1) := by
    cases b0 <;> simpa [s14_0, supd_s14_0, rtotalLen_s14] using RRun.pushBit ir14_0 _ (s14 [] [] [] [] y st ctr [])
  have hpc := RRun.popBitCons (s14_0 [b0] [] [] [] y st ctr []) (pN := .nop) (p0 := .pushBit ir14_0 false)
    (p1 := .pushBit ir14_0 true) (by rw [supd_s14_0]; exact hp)
  rw [rtotalLen_s14] at hpc; simp only [List.length_nil, List.length_cons] at hpc
  exact hpc.mono le_rfl (max_le (by omega) (by omega))
private theorem lift6to14_run {P : RProg 6} {a b c d e f a' b' c' d' e' f' w10 w11 w12 w13 : Word} {T M : Nat}
    (hr : RRun P (setR6 a b c d e f) (setR6 a' b' c' d' e' f') T M) :
    RRun (lift6to14 P) (setR14 a b c d e f [] [] [] [] w10 w11 w12 w13)
      (setR14 a' b' c' d' e' f' [] [] [] [] w10 w11 w12 w13)
      T (M + (w10.length + w11.length + w12.length + w13.length)) := by
  have hL : combineRState (offsetInv 6 14 0) (s14 [] [] [] [] w10 w11 w12 w13) (setR6 a b c d e f) =
      setR14 a b c d e f [] [] [] [] w10 w11 w12 w13 := by funext i; fin_cases i <;> rfl
  have hR : combineRState (offsetInv 6 14 0) (s14 [] [] [] [] w10 w11 w12 w13) (setR6 a' b' c' d' e' f') =
      setR14 a' b' c' d' e' f' [] [] [] [] w10 w11 w12 w13 := by funext i; fin_cases i <;> rfl
  have hO : offsetOuterLen (m := 6) 0 (s14 [] [] [] [] w10 w11 w12 w13) =
      w10.length + w11.length + w12.length + w13.length := by
    unfold offsetOuterLen; simp [List.finRange, List.ofFn, Fin.foldr_succ, setR14]; omega
  simpa [hL, hR, hO] using liftRProg_offset_run 0 (by omega : 0 + 6 ≤ 14) (s14 [] [] [] [] w10 w11 w12 w13) hr
private theorem lift10to14_run {P : RProg 10} {w0 w0' w10 w11 w12 w13 : Word} {T M : Nat}
    (hr : RRun P (setR10 w0 [] [] [] [] [] [] [] [] []) (setR10 w0' [] [] [] [] [] [] [] [] []) T M) :
    RRun (lift10to14 P) (s14 w0 [] [] [] w10 w11 w12 w13) (s14 w0' [] [] [] w10 w11 w12 w13)
      T (M + (w10.length + w11.length + w12.length + w13.length)) := by
  have hL : combineRState (offsetInv 10 14 0) (s14 [] [] [] [] w10 w11 w12 w13)
      (setR10 w0 [] [] [] [] [] [] [] [] []) = s14 w0 [] [] [] w10 w11 w12 w13 := by funext i; fin_cases i <;> rfl
  have hR : combineRState (offsetInv 10 14 0) (s14 [] [] [] [] w10 w11 w12 w13)
      (setR10 w0' [] [] [] [] [] [] [] [] []) = s14 w0' [] [] [] w10 w11 w12 w13 := by funext i; fin_cases i <;> rfl
  have hO : offsetOuterLen (m := 10) 0 (s14 [] [] [] [] w10 w11 w12 w13) =
      w10.length + w11.length + w12.length + w13.length := by
    unfold offsetOuterLen; simp [List.finRange, List.ofFn, Fin.foldr_succ, setR14]; omega
  simpa [hL, hR, hO] using liftRProg_offset_run 0 (by omega : 0 + 10 ≤ 14) (s14 [] [] [] [] w10 w11 w12 w13) hr
private def unpairU14Body : RProg 14 := .popBit ir14_0 .nop .nop (.seq (.pushBit ir14_1 false) (.pushBit ir14_3 true))
private def unpairSetup14 : RProg 14 := .seq (.pushBit ir14_3 true) <| .seq (.whilePop ir14_3 .nop unpairU14Body) <|
  .seq (.whilePop ir14_1 (.popBit ir14_0 .nop (.pushBit ir14_2 false) (.pushBit ir14_2 true)) .nop) <|
  .seq (.revMove ir14_2 ir14_11) <| .seq (.revMove ir14_0 ir14_2) (.revMove ir14_2 ir14_12)
private theorem unpairU14_run : ∀ (n : Nat) (acc r0rest y : Word), RRun (.whilePop ir14_3 .nop unpairU14Body)
      (s14 (List.replicate n true ++ false :: r0rest) acc [] [true] y [] [] [])
      (s14 r0rest (List.replicate n false ++ acc) [] [] y [] [] [])
      (4 * n + 4) (n + 1 + r0rest.length + acc.length + y.length + 2)
  | 0, acc, r0rest, y => by
    have hnop := RRun.nop (s14 r0rest acc [] [] y [] [] []); rw [rtotalLen_s14] at hnop
    have hpop := RRun.popBitCons (s14_0 (false :: r0rest) acc [] [] y [] [] []) (pN := .nop) (p0 := .nop)
      (p1 := .seq (.pushBit ir14_1 false) (.pushBit ir14_3 true)) (by rw [supd_s14_0]; exact hnop)
    have hw := RRun.whileCons (s14_3 (false :: r0rest) acc [] [true] y [] [] []) (by rw [supd_s14_3]; exact hpop)
      (RRun.whileNil (p0 := .nop) (p1 := unpairU14Body) (s14_3 r0rest acc [] [] y [] [] []))
    simp only [rtotalLen_s14] at hpop hw
    simp only [List.length_nil, List.length_cons, List.replicate, List.nil_append] at hw ⊢
    exact hw.mono (by omega) (max_le (by omega) (by omega))
  | n + 1, acc, r0rest, y => by
    have hp1 := RRun.pushBit ir14_1 false (s14 (List.replicate n true ++ false :: r0rest) acc [] [] y [] [] [])
    have hp2 := RRun.pushBit ir14_3 true
      (s14 (List.replicate n true ++ false :: r0rest) (false :: acc) [] [] y [] [] [])
    rw [s14_1, supd_s14_1, rtotalLen_s14] at hp1; rw [s14_3, supd_s14_3, rtotalLen_s14] at hp2
    have hbody := RRun.popBitCons (s14_0 (true :: (List.replicate n true ++ false :: r0rest)) acc [] [] y [] [] [])
      (pN := .nop) (p0 := .nop) (p1 := .seq (.pushBit ir14_1 false) (.pushBit ir14_3 true))
      (by rw [supd_s14_0]; exact hp1.seq hp2)
    have hw := RRun.whileCons (s14_3 (true :: (List.replicate n true ++ false :: r0rest)) acc [] [true] y [] [] [])
      (by rw [supd_s14_3]; exact hbody) (unpairU14_run n (false :: acc) r0rest y)
    simp only [rtotalLen_s14] at hbody hw
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil] at hw
    rw [show List.replicate n false ++ false :: acc = List.replicate (n + 1) false ++ acc from by
      rw [List.replicate_succ', List.append_assoc]; rfl] at hw
    exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
private theorem unpairRead14_run : ∀ (a b acc y : Word),
    RRun (.whilePop ir14_1 (.popBit ir14_0 .nop (.pushBit ir14_2 false) (.pushBit ir14_2 true)) .nop)
      (s14 (a ++ b) (List.replicate a.length false) acc [] y [] [] [])
      (s14 b [] (a.reverse ++ acc) [] y [] [] [])
      (3 * a.length + 1) (2 * a.length + b.length + acc.length + y.length + 1)
  | [], b, acc, y => by simpa [rtotalLen_s14] using
      (RRun.whileNil (s14_1 b [] acc [] y [] [] [])).mono le_rfl (by rw [rtotalLen_s14]; simp)
  | x :: xs, b, acc, y => by
    have hw := RRun.whileCons (s14_1 (x :: (xs ++ b)) (false :: List.replicate xs.length false) acc [] y [] [] [])
      (by rw [supd_s14_1]; exact pop0_push2_14 x xs b acc y) (unpairRead14_run xs b (x :: acc) y)
    rw [rtotalLen_s14] at hw; simp only [List.length_cons, List.length_append, List.length_replicate,
      List.length_nil] at hw ⊢; rw [List.reverse_cons, List.append_assoc]
    exact hw.mono (by omega) (max_le (by omega) (by omega))
private theorem unpairSetup14_run (a b y : Word) :
    RRun unpairSetup14 (s14 (pairWord a b) [] [] [] y [] [] []) (s14 [] [] [] [] y a b [])
      (9 * a.length + 2 * b.length + 14) ((pairWord a b).length + y.length + 2) := by
  have h1 := RRun.pushBit ir14_3 true (s14 (pairWord a b) [] [] [] y [] [] [])
  have h2 := unpairU14_run a.length [] (a ++ b) y
  rw [← show pairWord a b = List.replicate a.length true ++ false :: (a ++ b) from by
    simp only [pairWord_eq_frameWord, frameWord, SATCertificate.unary, List.append_assoc,
      List.cons_append, List.nil_append]] at h2
  have h3 := unpairRead14_run a b [] y
  have h4 := RRun.revMove (by decide : ir14_2 ≠ ir14_11) (s14 b [] a.reverse [] y [] [] [])
  have h5 := RRun.revMove (by decide : ir14_0 ≠ ir14_2) (s14 b [] [] [] y a [] [])
  have h6 := RRun.revMove (by decide : ir14_2 ≠ ir14_12) (s14 [] [] b.reverse [] y a [] [])
  rw [s14_3, supd_s14_3, rtotalLen_s14] at h1
  rw [s14_2, s14_11, supd_s14_11, supd_s14_2, List.reverse_reverse, List.append_nil, rtotalLen_s14] at h4
  rw [s14_0, s14_2, supd_s14_2, supd_s14_0, List.append_nil, rtotalLen_s14] at h5
  rw [s14_2, s14_12, supd_s14_12, supd_s14_2, List.reverse_reverse, List.append_nil, rtotalLen_s14] at h6
  simp only [List.length_nil, List.append_nil, List.length_append, List.length_reverse,
    pairWord_length] at h1 h2 h3 h4 h5 h6 ⊢
  refine (h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq h6).mono (by omega) ?_; repeat' apply max_le; all_goals omega
private def incStepBits : Bool → Word → Bool × Word
  | false, bs => (false, bs) | true, [] => (true, [])
  | true, false :: bs => (false, true :: bs) | true, true :: bs => let r := incStepBits true bs; (r.1, false :: r.2)
private def natBitsLSB : Word → Nat | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * natBitsLSB bs
private theorem incStepBits_len (c : Bool) (bs : Word) : (incStepBits c bs).2.length = bs.length := by
  induction bs generalizing c with
  | nil => cases c <;> rfl | cons b _ ih => cases c <;> [rfl; cases b <;> [rfl; simp [incStepBits, ih true]]]
private theorem incStepBits_nat : ∀ bs,
    (if (incStepBits true bs).1 then 2 ^ bs.length else 0) + natBitsLSB (incStepBits true bs).2 = natBitsLSB bs + 1
  | [] => rfl | false :: _ => by simp [incStepBits, natBitsLSB]; omega
  | true :: bs => by
    have ih := incStepBits_nat bs; dsimp only [incStepBits, natBitsLSB]
    by_cases h : (incStepBits true bs).1 = true <;> simp [h] at ih ⊢ <;> (try rw [Nat.pow_succ]) <;> omega
private theorem natBitsLSB_repl_false : ∀ k, natBitsLSB (List.replicate k false) = 0
  | 0 => rfl | k + 1 => by simp [List.replicate_succ, natBitsLSB, natBitsLSB_repl_false k]
private def incCtrBody14 : RProg 14 :=
  .whilePop ir14_12 (.popBit ir14_0 (.pushBit ir14_1 false) (.pushBit ir14_1 true) (.pushBit ir14_1 true))
    (.popBit ir14_0 (.pushBit ir14_1 true) (.seq (.pushBit ir14_1 false) (.pushBit ir14_0 true))
      (.seq (.pushBit ir14_1 false) (.pushBit ir14_0 true)))
private def incCtr14 : RProg 14 := .seq (.pushBit ir14_0 true) (.seq incCtrBody14 (.revMove ir14_1 ir14_12))
private theorem incCtrBody14_run : ∀ (bs : Word) (c : Bool) (acc y st : Word), RRun incCtrBody14
      (s14 (if c then [true] else []) acc [] [] y st bs [])
      (s14 (if (incStepBits c bs).1 then [true] else []) ((incStepBits c bs).2.reverse ++ acc) [] [] y st [] [])
      (4 * bs.length + 1) (bs.length + acc.length + y.length + st.length + 2)
  | [], c, acc, y, st => by
    have hw := RRun.whileNil (s14_12 (if c then [true] else []) acc [] [] y st [] [])
      (p0 := .popBit ir14_0 (.pushBit ir14_1 false) (.pushBit ir14_1 true) (.pushBit ir14_1 true))
      (p1 := .popBit ir14_0 (.pushBit ir14_1 true) (.seq (.pushBit ir14_1 false) (.pushBit ir14_0 true))
        (.seq (.pushBit ir14_1 false) (.pushBit ir14_0 true)))
    rw [rtotalLen_s14] at hw
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, incStepBits, List.nil_append, List.reverse_nil] at hw ⊢ <;>
      exact hw.mono le_rfl (by simp only [List.length_nil, List.length_singleton]; omega)
  | false :: bs, c, acc, y, st => by
    have hp := RRun.pushBit ir14_1 c (s14 [] acc [] [] y st bs []); rw [s14_1, supd_s14_1, rtotalLen_s14] at hp
    have hbody : RRun (.popBit ir14_0 (.pushBit ir14_1 false) (.pushBit ir14_1 true) (.pushBit ir14_1 true))
        (s14 (if c then [true] else []) acc [] [] y st bs []) (s14 [] (c :: acc) [] [] y st bs [])
        2 (bs.length + acc.length + y.length + st.length + 2) := by
      cases c
      · have hpop := RRun.popBitNil (p0 := .pushBit ir14_1 true) (p1 := .pushBit ir14_1 true)
          (s14_0 [] acc [] [] y st bs []) hp
        rw [rtotalLen_s14] at hpop; exact hpop.mono le_rfl (by simp only [List.length_nil] at hpop ⊢; omega)
      · have hpop := RRun.popBitCons (s14_0 [true] acc [] [] y st bs []) (pN := .pushBit ir14_1 false)
          (p0 := .pushBit ir14_1 true) (p1 := .pushBit ir14_1 true) (by rw [supd_s14_0]; exact hp)
        rw [rtotalLen_s14] at hpop
        exact hpop.mono le_rfl (by simp only [List.length_nil, List.length_cons] at hpop ⊢; omega)
    have hw := RRun.whileCons (s14_12 (if c then [true] else []) acc [] [] y st (false :: bs) [])
      (by rw [supd_s14_12]; exact hbody) (incCtrBody14_run bs false (c :: acc) y st)
    rw [rtotalLen_s14] at hw; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, incStepBits, List.reverse_cons,
      List.append_assoc, List.length_cons, List.length_nil] at hw ⊢ <;>
      exact hw.mono (by omega) (max_le (by omega) (by omega))
  | true :: bs, c, acc, y, st => by
    have hbody : RRun (.popBit ir14_0 (.pushBit ir14_1 true) (.seq (.pushBit ir14_1 false) (.pushBit ir14_0 true))
          (.seq (.pushBit ir14_1 false) (.pushBit ir14_0 true)))
        (s14 (if c then [true] else []) acc [] [] y st bs [])
        (s14 (if c then [true] else []) ((!c) :: acc) [] [] y st bs [])
        3 (bs.length + acc.length + y.length + st.length + 2) := by
      cases c
      · have hp := RRun.pushBit ir14_1 true (s14 [] acc [] [] y st bs []); rw [s14_1, supd_s14_1, rtotalLen_s14] at hp
        have hpop := RRun.popBitNil (p0 := .seq (.pushBit ir14_1 false) (.pushBit ir14_0 true))
          (p1 := .seq (.pushBit ir14_1 false) (.pushBit ir14_0 true)) (s14_0 [] acc [] [] y st bs []) hp
        rw [rtotalLen_s14] at hpop; exact hpop.mono (by omega) (by simp only [List.length_nil] at hpop ⊢; omega)
      · have hp1 := RRun.pushBit ir14_1 false (s14 [] acc [] [] y st bs [])
        have hp2 := RRun.pushBit ir14_0 true (s14 [] (false :: acc) [] [] y st bs [])
        rw [s14_1, supd_s14_1, rtotalLen_s14] at hp1; rw [s14_0, supd_s14_0, rtotalLen_s14] at hp2
        have hpop := RRun.popBitCons (s14_0 [true] acc [] [] y st bs []) (pN := .pushBit ir14_1 true)
          (p0 := .seq (.pushBit ir14_1 false) (.pushBit ir14_0 true))
          (p1 := .seq (.pushBit ir14_1 false) (.pushBit ir14_0 true)) (by rw [supd_s14_0]; exact hp1.seq hp2)
        rw [rtotalLen_s14] at hpop
        exact hpop.mono (by omega) (by simp only [List.length_nil, List.length_cons] at hpop ⊢; omega)
    have hw := RRun.whileCons (s14_12 (if c then [true] else []) acc [] [] y st (true :: bs) [])
      (by rw [supd_s14_12]; exact hbody) (incCtrBody14_run bs c ((!c) :: acc) y st)
    rw [rtotalLen_s14] at hw; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, incStepBits, Bool.not_false,
      Bool.not_true, List.reverse_cons, List.append_assoc, List.length_cons, List.length_nil] at hw ⊢ <;>
      exact hw.mono (by omega) (max_le (by omega) (by omega))
private theorem incCtr14_run (bs y st : Word) : RRun incCtr14 (s14 [] [] [] [] y st bs [])
      (s14 (if (incStepBits true bs).1 then [true] else []) [] [] [] y st (incStepBits true bs).2 [])
      (5 * bs.length + 4) (bs.length + y.length + st.length + 2) := by
  have h1 := RRun.pushBit ir14_0 true (s14 [] [] [] [] y st bs [])
  have h3 := RRun.revMove (by decide : ir14_1 ≠ ir14_12)
    (s14 (if (incStepBits true bs).1 then [true] else []) ((incStepBits true bs).2.reverse ++ []) [] [] y st [] [])
  rw [s14_0, supd_s14_0, rtotalLen_s14] at h1; rw [s14_1, s14_12, supd_s14_12, supd_s14_1, rtotalLen_s14] at h3
  have hall := h1.seq ((incCtrBody14_run bs true [] y st).seq h3)
  simp only [List.append_nil, List.reverse_reverse, List.length_nil, List.length_reverse, incStepBits_len] at hall
  have hif : (if (incStepBits true bs).1 then [true] else ([] : Word)).length ≤ 1 := by
    cases (incStepBits true bs).1 <;> simp
  exact hall.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
private def stepLoopBody14 (pStep : RProg 10) : RProg 14 :=
  .seq (.copyTo ir14_10 ir14_0) <| .seq (.copyTo ir14_11 ir14_1) <| .seq (lift6to14 makePairR) <|
  .seq (lift10to14 pStep) <| .popBit ir14_0 (.pushBit ir14_0 false)
    (.seq (.clear ir14_11) <| .seq (.revMove ir14_0 ir14_1) <| .seq (.revMove ir14_1 ir14_11) <| .seq incCtr14
      (.popBit ir14_0 (.pushBit ir14_13 true) (.pushBit ir14_0 false) (.pushBit ir14_0 false)))
    (.popBit ir14_0 .nop (.popBit ir14_0 .nop (.pushBit ir14_0 false) (.pushBit ir14_0 true)) .nop)
private def tvQbfPSpaceProg (pSetup pStep : RProg 10) : RProg 14 :=
  .seq (.copyTo ir14_0 ir14_10) <| .seq (lift10to14 pSetup) <| .seq unpairSetup14 <|
  .seq (.pushBit ir14_13 true) <| .whilePop ir14_13 (stepLoopBody14 pStep) (stepLoopBody14 pStep)
private theorem bft_poly_exp_aux (A B cM TstepC cSt cSm dM : Nat) (hB : B ≤ dM)
    (hA : A ≤ cM + 2 * TstepC + 2 * cSt + 20) (hdM : 12 ≤ dM) (hcM : 1 ≤ cM) (hcSm : 1 ≤ cSm) :
    A + B ≤ (2 * TstepC + 2 * cSt + cSm + dM + 15) * (cM + 1) := by
  have h1 : 5 ≤ 2 * TstepC + 2 * cSt + cSm + dM + 15 := Nat.le_trans (by omega : 5 ≤ dM) (by omega)
  have h2 : 5 * cM ≤ (2 * TstepC + 2 * cSt + cSm + dM + 15) * cM := Nat.mul_le_mul_right cM h1
  have h3 : (2 * TstepC + 2 * cSt + cSm + dM + 15) * (cM + 1) =
      (2 * TstepC + 2 * cSt + cSm + dM + 15) * cM + (2 * TstepC + 2 * cSt + cSm + dM + 15) := (by ring); omega
/-- **Unconditional `tvQBF ∈ PSPACE` (`tvQBF_inBM_PSPACE`):**
Compiles the stackless-copy CESK evaluator `tvQbfPSpaceProg` (bounded by a binary counter of width
`(|y| + 1)^2 + 4` in register `12`) into a `BMPSpaceWitness` via `bmPSpaceWitness_of_rprog`. -/
theorem tvQBF_inBM_PSPACE : BFTNonrelativizingMAExpCore.InBM_PSPACE tvQBF := by
  obtain ⟨pSetup, cSt, kSt, cSm, kSm, _, hSm1, hSetup⟩ := rprog_of_valPolyComp_word vp_tvQbfSetupVal tvQbfSetupVal_word
  obtain ⟨pStep, dSt, kdSt, dSm, kdSm, _, _, hStep⟩ := rprog_of_valPolyComp_word vp_tvQbfStepVal tvQbfStepVal_word
  let dM := max (max kSt kSm) (max 12 (max (12 * kdSt) (12 * kdSm))) + 1; let B0 := 17674
  let cM := 2 * cSm * B0 ^ kSm + 2 * dSm * B0 ^ kdSm + 12 * B0 + 20; let TstepC := 2 * dSt * B0 ^ kdSt + 20 * B0 + 20
  let timeC := 2 * TstepC + 2 * cSt + cSm + dM + 20
  refine bmPSpaceWitness_of_rprog (n := 13) (tvQbfPSpaceProg pSetup pStep) cM dM timeC fun y => ?_
  have hN1 : 1 ≤ y.length + 1 := Nat.succ_pos _
  have h1y : y.length + 1 ≤ (y.length + 1) ^ dM := Nat.le_self_pow (by dsimp only [dM]; omega) (y.length + 1)
  let S_bnd := cM * (y.length + 1) ^ dM + y.length + 1
  have hS_pos : 1 ≤ S_bnd := by have := Nat.one_le_pow dM _ hN1; dsimp only [S_bnd, cM]; omega
  have hpair_len : ∀ st : Word, st.length ≤ 17670 * (y.length + 1) ^ 12 →
      (pairWord y st).length + 1 ≤ B0 * (y.length + 1) ^ 12 := fun st hst => by
    rw [pairWord_length]; set P12 := (y.length + 1) ^ 12; have h1P : 1 ≤ P12 := Nat.one_le_pow 12 _ hN1
    have hyP : y.length + 1 ≤ P12 := Nat.le_self_pow (by decide : 12 ≠ 0) (y.length + 1); dsimp only [B0]; linarith
  have hpoly_dM : ∀ A B : Nat, B ≤ dM → A ≤ cM + 2 * TstepC + 2 * cSt + 20 →
      A * (y.length + 1) ^ B ≤ 2 ^ ((2 * TstepC + 2 * cSt + cSm + dM + 15) * S_bnd) := fun A B hB hA => by
    have h1 := bft_poly_exp_aux A B cM TstepC cSt cSm dM hB hA (by dsimp only [dM]; omega)
      (by dsimp only [cM]; omega) hSm1
    have h2 : (cM + 1) * (y.length + 1) ≤ S_bnd := by
      have hm1 := Nat.mul_le_mul_left cM h1y
      have heq1 : (cM + 1) * (y.length + 1) = cM * (y.length + 1) + (y.length + 1) := (by ring)
      exact le_trans (le_of_eq heq1) (by dsimp only [S_bnd]; rw [Nat.add_assoc]; exact Nat.add_le_add_right hm1 _)
    have h3 : (A + B) * (y.length + 1) ≤ (2 * TstepC + 2 * cSt + cSm + dM + 15) * S_bnd :=
      (Nat.mul_le_mul_right _ h1).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2)
    exact le_trans (BFTNonrelativizingMAExpCore.poly_le_two_pow A B y.length) (Nat.pow_le_pow_right (by decide) h3)
  obtain ⟨k, hk_lt, trace, htr0, htr_step, htr_len, htr_halt⟩ := tvQBF_cesk_run y; let ctrLen := (y.length + 1) ^ 2 + 4
  have hctr_len : ctrLen ≤ 5 * (y.length + 1) ^ 12 := by
    have := Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 12); have := Nat.one_le_pow 12 _ hN1; dsimp only [ctrLen]; omega
  let A_1 := (y.length + 1) ^ dM
  have hpowM : ∀ e ≤ dM, (y.length + 1) ^ e ≤ A_1 := fun _ he => Nat.pow_le_pow_right hN1 he
  have hpow12 : (y.length + 1) ^ 12 ≤ A_1 := hpowM 12 (by dsimp only [dM]; omega)
  let Tbody := TstepC * A_1; let Mbody := cM * A_1; let A_dSt := dSt * B0 ^ kdSt * A_1
  let A_cSm := cSm * B0 ^ kSm * A_1; let A_dSm := dSm * B0 ^ kdSm * A_1; let A_B0 := B0 * A_1
  have hT_eq : Tbody = 2 * A_dSt + 20 * A_B0 + 20 * A_1 := (by dsimp only [Tbody, TstepC, A_dSt, A_B0, A_1]; ring)
  have hM_eq : Mbody = 2 * A_cSm + 2 * A_dSm + 12 * A_B0 + 20 * A_1 :=
    (by dsimp only [Mbody, cM, A_cSm, A_dSm, A_B0, A_1]; ring)
  have h1_A : 1 ≤ A_1 := Nat.one_le_pow _ _ hN1; have hy_A : y.length ≤ A_B0 :=
    le_trans (by have := Nat.le_self_pow (by decide : 12 ≠ 0) (y.length + 1); dsimp only [B0]; omega)
      (Nat.mul_le_mul_left B0 hpow12)
  have hc_A : ctrLen ≤ 5 * A_1 := le_trans hctr_len (Nat.mul_le_mul_left 5 hpow12)
  have h5_AB0 : 5 * A_1 ≤ A_B0 := Nat.mul_le_mul_right _ (by decide : 5 ≤ B0)
  have htr_A : ∀ i ≤ k, (trace i).length ≤ A_B0 := fun i hi =>
    le_trans (htr_len i hi) (le_trans (Nat.mul_le_mul_right _ (by decide : 17670 ≤ B0)) (Nat.mul_le_mul_left B0 hpow12))
  let iterCtr : Nat → Word := fun m => Nat.iterate (fun bs => (incStepBits true bs).2) m (List.replicate ctrLen false)
  have hit_succ : ∀ (n : Nat) (x : Word), Nat.iterate (fun bs => (incStepBits true bs).2) (n + 1) x =
      (incStepBits true (Nat.iterate (fun bs => (incStepBits true bs).2) n x)).2 :=
    fun n => by induction n with | zero => intro _; rfl | succ _ ihn => intro _; exact ihn _
  have hctr_spec : ∀ m, (iterCtr m).length = ctrLen ∧ (m < 2 ^ ctrLen → natBitsLSB (iterCtr m) = m) := fun m => by
    induction m with
    | zero => exact ⟨List.length_replicate, fun _ => natBitsLSB_repl_false ctrLen⟩
    | succ m ih =>
      have hit := hit_succ m (List.replicate ctrLen false)
      refine ⟨by rw [show iterCtr (m + 1) = _ from hit, incStepBits_len, ih.1], fun hm => ?_⟩
      have hnat := incStepBits_nat (iterCtr m); rw [ih.1, ih.2 (Nat.lt_of_succ_lt hm)] at hnat
      cases hcb : (incStepBits true (iterCtr m)).1
      · rw [show iterCtr (m + 1) = _ from hit]; simpa [hcb] using hnat
      · simp only [hcb, ↓reduceIte] at hnat; omega
  have hinc_ok : ∀ i < k,
      (incStepBits true (iterCtr i)).1 = false ∧ (incStepBits true (iterCtr i)).2 = iterCtr (i + 1) := fun i hi => by
    have hik : i + 1 < 2 ^ ctrLen := by dsimp only [ctrLen]; omega
    have hnat := incStepBits_nat (iterCtr i); rw [(hctr_spec i).1, (hctr_spec i).2 (by omega)] at hnat
    cases hcb : (incStepBits true (iterCtr i)).1
    · exact ⟨rfl, (hit_succ i _).symm⟩
    · simp only [hcb, ↓reduceIte] at hnat; omega
  have hbody_step : ∀ i ≤ k, ∃ st' ctr' r0' fl',
      (if i < k then st' = trace (i + 1) ∧ ctr' = iterCtr (i + 1) ∧ r0' = [] ∧ fl' = [true]
       else st' = trace i ∧ ctr' = iterCtr i ∧ r0' = [tvQBF y] ∧ fl' = []) ∧
      RRun (stepLoopBody14 pStep) (s14 [] [] [] [] y (trace i) (iterCtr i) [])
        (s14 r0' [] [] [] y st' ctr' fl') Tbody Mbody := fun i hi => by
    let st := trace i; let ctr := iterCtr i; have hst_len := htr_len i hi; have hst_A : st.length ≤ A_B0 := htr_A i hi
    have hcl_len : ctr.length = ctrLen := (hctr_spec i).1; let z := pairWord y st; have hz_len := hpair_len st hst_len
    have hcopy1 := RRun.copyTo (by decide : ir14_10 ≠ ir14_0) (s14 [] [] [] [] y st ctr [])
    have hcopy2 := RRun.copyTo (by decide : ir14_11 ≠ ir14_1) (s14 y [] [] [] y st ctr [])
    rw [s14_10, supd_s14_0, rtotalLen_s14] at hcopy1; rw [s14_11, supd_s14_1, rtotalLen_s14] at hcopy2
    have hmp := lift6to14_run (w10 := y) (w11 := st) (w12 := ctr) (w13 := []) (makePairR_run y st [] [])
    have hstp := lift10to14_run (w10 := y) (w11 := st) (w12 := ctr) (w13 := []) (hStep z)
    rw [tvQbfStepWord_pair y st] at hstp
    have hpowZ d m (hm : 12 * m ≤ dM) : d * (z.length + 1) ^ m ≤ d * B0 ^ m * A_1 :=
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz_len _)).trans_eq (by rw [Nat.mul_pow, ← Nat.pow_mul]; ring)).trans
        (Nat.mul_le_mul_left _ (hpowM (12 * m) hm))
    have hzT : dSt * (z.length + 1) ^ kdSt ≤ A_dSt := hpowZ dSt kdSt (by dsimp only [dM]; omega)
    have hzM : dSm * (z.length + 1) ^ kdSm ≤ A_dSm := hpowZ dSm kdSm (by dsimp only [dM]; omega)
    let bP0 : RProg 14 := .seq (.clear ir14_11) <| .seq (.revMove ir14_0 ir14_1) <| .seq (.revMove ir14_1 ir14_11) <|
      .seq incCtr14 (.popBit ir14_0 (.pushBit ir14_13 true) (.pushBit ir14_0 false) (.pushBit ir14_0 false))
    let bP1 : RProg 14 := .popBit ir14_0 .nop (.popBit ir14_0 .nop (.pushBit ir14_0 false) (.pushBit ir14_0 true)) .nop
    by_cases hik : i < k
    · have hst' := htr_step i hik; rw [hst'] at hstp; dsimp only at hstp
      rw [show pairWord [] (trace (i + 1)) = false :: trace (i + 1) from rfl] at hstp
      have hst'_A := htr_A (i + 1) (by omega); have hcl1 : (iterCtr (i + 1)).length = ctrLen := (hctr_spec (i + 1)).1
      have hclr := RRun.clear ir14_11 (s14 (trace (i + 1)) [] [] [] y st ctr [])
      have hrv1 := RRun.revMove (by decide : ir14_0 ≠ ir14_1) (s14 (trace (i + 1)) [] [] [] y [] ctr [])
      have hrv2 := RRun.revMove (by decide : ir14_1 ≠ ir14_11) (s14 [] (trace (i + 1)).reverse [] [] y [] ctr [])
      rw [supd_s14_11, rtotalLen_s14] at hclr
      rw [s14_0, s14_1, supd_s14_1, supd_s14_0, List.append_nil, rtotalLen_s14] at hrv1
      rw [s14_1, s14_11, supd_s14_11, supd_s14_1, List.reverse_reverse, List.append_nil, rtotalLen_s14] at hrv2
      have hinc := incCtr14_run ctr y (trace (i + 1)); rw [(hinc_ok i hik).1, (hinc_ok i hik).2] at hinc
      simp only [Bool.false_eq_true, ↓reduceIte] at hinc
      have hpopC := RRun.popBitNil (p0 := .pushBit ir14_0 false) (p1 := .pushBit ir14_0 false)
        (s14_0 [] [] [] [] y (trace (i + 1)) (iterCtr (i + 1)) []) (by
          have hp13 := RRun.pushBit ir14_13 true (s14 [] [] [] [] y (trace (i + 1)) (iterCtr (i + 1)) [])
          rw [s14_13, supd_s14_13, rtotalLen_s14] at hp13; exact hp13); rw [rtotalLen_s14] at hpopC
      have hpop0 := RRun.popBitCons (s14_0 (false :: trace (i + 1)) [] [] [] y st ctr []) (pN := .pushBit ir14_0 false)
        (p0 := bP0) (p1 := bP1) (by rw [supd_s14_0]; exact hclr.seq <| hrv1.seq <| hrv2.seq <| hinc.seq hpopC)
      rw [rtotalLen_s14] at hpop0; have hall := hcopy1.seq <| hcopy2.seq <| hmp.seq <| hstp.seq hpop0
      simp only [List.length_nil, List.length_cons, List.length_reverse, hcl_len, hcl1] at hall
      refine ⟨trace (i + 1), iterCtr (i + 1), [], [true], by simp [hik], hall.mono (by omega) ?_⟩
      repeat' (first | apply max_le | omega)
    · have heq : i = k := (by omega); let ans := tvQBF y
      have hst_h : tvQbfCeskStep y st = (true, [ans]) := by dsimp only [st]; rw [heq]; exact htr_halt
      rw [hst_h] at hstp; dsimp only at hstp; rw [show pairWord [ans] [] = [true, false, ans] from rfl] at hstp
      have hp1 := RRun.popBitCons (s14_0 [false, ans] [] [] [] y st ctr []) (pN := .nop)
        (p0 := .popBit ir14_0 .nop (.pushBit ir14_0 false) (.pushBit ir14_0 true)) (p1 := .nop)
        (by rw [supd_s14_0]; exact (pop0_self_14 ans y st ctr).mono le_rfl (by rw [hcl_len])); rw [rtotalLen_s14] at hp1
      have hp0 := RRun.popBitCons (s14_0 [true, false, ans] [] [] [] y st ctr []) (pN := .pushBit ir14_0 false)
        (p0 := bP0) (p1 := bP1) (by rw [supd_s14_0]; exact hp1); rw [rtotalLen_s14] at hp0
      have hall := hcopy1.seq <| hcopy2.seq <| hmp.seq <| hstp.seq hp0
      simp only [List.length_nil, List.length_cons, hcl_len] at hall
      refine ⟨st, ctr, [ans], [], by simp [heq, st, ctr, ans], hall.mono (by omega) ?_⟩
      repeat' (first | apply max_le | omega)
  have hloop : ∀ (n i : Nat), i + n = k → RRun (.whilePop ir14_13 (stepLoopBody14 pStep) (stepLoopBody14 pStep))
      (s14 [] [] [] [] y (trace i) (iterCtr i) [true]) (s14 [tvQBF y] [] [] [] y (trace k) (iterCtr k) [])
      ((n + 1) * (Tbody + 1) + 1) Mbody := fun n => by
    induction n with
    | zero =>
      intro i hi; obtain ⟨_, _, _, _, hcond, hb⟩ := hbody_step k le_rfl
      simp only [lt_irrefl, ↓reduceIte] at hcond; rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
      have hwc := RRun.whileCons (s14_13 [] [] [] [] y (trace k) (iterCtr k) [true])
        (by rw [supd_s14_13]; exact hb) (RRun.whileNil (p0 := stepLoopBody14 pStep) (p1 := stepLoopBody14 pStep)
          (s14_13 [tvQBF y] [] [] [] y (trace k) (iterCtr k) []))
      simp only [rtotalLen_s14, List.length_nil, List.length_cons] at hwc
      have hk_A := htr_A k le_rfl; have := (hctr_spec k).1; rw [show i = k by omega]
      exact hwc.mono (by simp only [Nat.zero_add, Nat.one_mul]; omega)
        (max_le (by simp; omega) (max_le le_rfl (by omega)))
    | succ n ih =>
      intro i hi; have hik : i < k := by omega
      obtain ⟨_, _, _, _, hcond, hb⟩ := hbody_step i (by omega); simp only [hik, ↓reduceIte] at hcond
      rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
      have hwc := RRun.whileCons (s14_13 [] [] [] [] y (trace i) (iterCtr i) [true])
        (by rw [supd_s14_13]; exact hb) (ih (i + 1) (by omega))
      simp only [rtotalLen_s14, List.length_nil, List.length_cons] at hwc
      have hi_A := htr_A i (by omega); have := (hctr_spec i).1
      have : (n + 1 + 1) * (Tbody + 1) = (n + 1) * (Tbody + 1) + (Tbody + 1) := by ring
      exact hwc.mono (by omega) (max_le (by simp; omega) (max_le le_rfl le_rfl))
  have hcp0 := RRun.copyTo (by decide : ir14_0 ≠ ir14_10) (s14 y [] [] [] [] [] [] [])
  have hsu := lift10to14_run (w10 := y) (w11 := []) (w12 := []) (w13 := []) (hSetup y)
  have hpush := RRun.pushBit ir14_13 true (s14 [] [] [] [] y (tvQbfInitSt y) (List.replicate ctrLen false) [])
  rw [s14_0, supd_s14_10, rtotalLen_s14] at hcp0; rw [tvQbfSetupWord_eq] at hsu
  rw [s14_13, supd_s14_13, rtotalLen_s14] at hpush; have hmain := hloop k 0 (Nat.zero_add k); rw [htr0] at hmain
  have hall := hcp0.seq <| hsu.seq <| (unpairSetup14_run (tvQbfInitSt y) (List.replicate ctrLen false) y).seq <|
    hpush.seq hmain
  simp only [List.length_nil, List.length_replicate, pairWord_length] at hall; obtain ⟨t, m, ht, hm, hrr⟩ := hall
  have hinit_A : (tvQbfInitSt y).length ≤ A_B0 := htr0 ▸ htr_A 0 (Nat.zero_le _)
  have hcSm_le : cSm * (y.length + 1) ^ kSm ≤ A_cSm :=
    (Nat.mul_le_mul_left _ (hpowM kSm (by dsimp only [dM]; omega))).trans (by
      dsimp only [A_cSm]; rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
  have hm_le : m ≤ Mbody := by refine le_trans hm ?_; repeat' apply max_le; all_goals omega
  have hcSt_A : cSt * (y.length + 1) ^ kSt ≤ cSt * A_1 := Nat.mul_le_mul_left _ (hpowM kSt (by dsimp only [dM]; omega))
  have ht_le : t ≤ 2 ^ (ctrLen + 1) * (Tbody + 2 * (cSt + 10 * B0 + 20) * A_1) := by
    let P := 2 ^ ctrLen; let X := 2 * (cSt + 10 * B0 + 20) * A_1
    have hP1 : 1 ≤ P := Nat.one_le_two_pow; have hX2 : 2 ≤ X := Nat.mul_le_mul (by omega : 2 ≤ _) h1_A
    have : X = 2 * (cSt * A_1) + 20 * A_B0 + 40 * A_1 := (by dsimp only [X, A_B0, A_1]; ring)
    have ht2 : (k + 1) * (Tbody + 1) + 1 ≤ P * (Tbody + 2) :=
      (Nat.add_le_add (Nat.mul_le_mul_right _ (hk_lt : k + 1 ≤ P)) hP1).trans_eq (by ring)
    have hp1 : P * (Tbody + 2) + X ≤ P * Tbody + P * X + P * X := by
      have := Nat.mul_le_mul_left P hX2; have := Nat.le_mul_of_pos_left X hP1
      have : P * (Tbody + 2) = P * Tbody + P * 2 := (by ring); omega
    have hp2 : P * Tbody + P * X + P * X ≤ (2 * P) * (Tbody + X) := by
      have : (2 * P) * (Tbody + X) = P * Tbody + P * Tbody + P * X + P * X := (by ring); omega
    rw [show 2 ^ (ctrLen + 1) = 2 * P from by dsimp only [P]; rw [Nat.pow_succ 2 ctrLen, Nat.mul_comm]]
    exact le_trans (by omega) (le_trans (Nat.add_le_add_right ht2 _) (le_trans hp1 hp2))
  have hexp_le : (ctrLen + 1) + (2 * TstepC + 2 * cSt + cSm + dM + 15) * S_bnd ≤ timeC * S_bnd := by
    have h20 : 20 ≤ cM * A_1 := Nat.mul_le_mul (by dsimp only [cM]; omega : 20 ≤ cM) h1_A
    have h2A : (y.length + 1) ^ 2 ≤ cM * A_1 :=
      le_trans (hpowM 2 (by dsimp only [dM]; omega)) (Nat.le_mul_of_pos_left _ (by dsimp only [cM]; omega))
    have hc1 : ctrLen + 1 = (y.length + 1) ^ 2 + 5 := rfl; have hSb : S_bnd = cM * A_1 + y.length + 1 := rfl
    have : ctrLen + 1 ≤ 5 * S_bnd := by omega
    exact (Nat.add_le_add_right this _).trans_eq (by dsimp only [timeC]; ring)
  have ht_exp : t ≤ 2 ^ (timeC * S_bnd) := by
    have h1 : (TstepC + 2 * (cSt + 10 * B0 + 20)) * A_1 = Tbody + 2 * (cSt + 10 * B0 + 20) * A_1 :=
      (by dsimp only [Tbody, A_1]; ring)
    rw [← h1] at ht_le
    exact le_trans ht_le (le_trans (Nat.mul_le_mul_left _ (hpoly_dM (TstepC + 2 * (cSt + 10 * B0 + 20)) dM
      le_rfl (by dsimp only [TstepC, cM]; omega)))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hexp_le))
  refine ⟨t, m, s14 [tvQBF y] [] [] [] y (trace k) (iterCtr k) [], ht_exp, hm_le, ?_, by simp [setR14]⟩
  rw [show initRState 13 y = s14 y [] [] [] [] [] [] [] by
    funext i; fin_cases i <;> simp [initRState, initSState, setR14]]; exact hrr
end TvQbfInPSpace
/-! ## Section 2: Savitch QBF Reduction from `BMPSpaceWitness` to `tvQBF` & `PSPACE ⊆ P/poly → PSPACE ⊆ MA` -/
section PSpaceToTvQbfAndCollapse
private def trimNone : List BinaryMachine.Symbol → List BinaryMachine.Symbol
  | [] => [] | s :: ss => match s, trimNone ss with | none, [] => [] | _, r => s :: r
private theorem trimNone_tail_allNone : ∀ xs : List BinaryMachine.Symbol, trimNone xs = [] → ∀ s ∈ xs, s = none
  | [], _, _, hs => by cases hs
  | none :: ss, ht, a, ha => by
    dsimp only [trimNone] at ht; cases h : trimNone ss with
    | nil => rcases List.mem_cons.mp ha with rfl | hm <;> [rfl; exact trimNone_tail_allNone ss h a hm]
    | cons _ _ => simp [h] at ht
  | some _ :: ss, ht, _, _ => by dsimp only [trimNone] at ht; cases h : trimNone ss <;> simp [h] at ht
private theorem trimNone_head?_tail : ∀ xs : List BinaryMachine.Symbol,
    (trimNone xs).head?.getD none = xs.head?.getD none ∧ trimNone xs.tail = (trimNone xs).tail
  | [] => ⟨rfl, rfl⟩
  | s :: ss => by
    dsimp only [trimNone, List.tail_cons]; cases s <;> (cases h : trimNone ss <;> exact ⟨rfl, rfl⟩)
private theorem trimNone_cons_eq (s : BinaryMachine.Symbol) (xs ys : List BinaryMachine.Symbol)
    (h : trimNone xs = trimNone ys) : trimNone (s :: xs) = trimNone (s :: ys) := by dsimp only [trimNone]; rw [h]
private theorem trimNone_drop1_app (xs : List BinaryMachine.Symbol) (hne : xs ≠ []) :
    trimNone (xs.drop 1 ++ [none]) = trimNone xs.tail := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ ss =>
    clear hne; simp only [List.drop_succ_cons, List.drop_zero, List.tail_cons]
    induction ss with | nil => rfl | cons _ _ ih => dsimp only [List.cons_append, trimNone]; rw [ih]
private theorem trimNone_cons_take_last (a : BinaryMachine.Symbol) (xs : List BinaryMachine.Symbol)
    (hlast : xs ≠ [] → xs.getLastD none = none) : trimNone (a :: xs.take (xs.length - 1)) = trimNone (a :: xs) := by
  apply trimNone_cons_eq; cases xs with
  | nil => rfl
  | cons b bs =>
    have hl : (b :: bs).getLastD none = none := hlast (by simp); clear hlast; induction bs generalizing b with
    | nil => simp [List.getLastD] at hl; simp [hl, trimNone]
    | cons c cs ih =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons]
      have hl' : (c :: cs).getLastD none = none := hl; exact trimNone_cons_eq b _ _ (ih c hl')
private theorem trimNone_map_getD (xs : List BinaryMachine.Symbol) (S : Nat) (hxs : xs.length ≤ S) :
    trimNone ((List.range S).map fun i => xs.getD i none) = trimNone xs := by
  induction S generalizing xs with
  | zero => cases xs with | nil => rfl | cons _ _ => simp at hxs
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; cases xs with
    | nil => have h0 := ih [] (Nat.zero_le _); simp only [List.getD_nil] at h0 ⊢; exact trimNone_cons_eq none _ _ h0
    | cons a as =>
      simp only [List.length_cons] at hxs; have hsub := ih as (by omega)
      simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]; exact trimNone_cons_eq a _ _ hsub
private def TapeEquiv (c₁ c₂ : BinaryMachine.Config) : Prop :=
  c₁.1 = c₂.1 ∧ trimNone c₁.2.1 = trimNone c₂.2.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧ trimNone c₁.2.2.2 = trimNone c₂.2.2.2
private theorem tapeEquiv_symm {c₁ c₂ : BinaryMachine.Config} (h : TapeEquiv c₁ c₂) : TapeEquiv c₂ c₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
private theorem tapeEquiv_halt {p : BinaryMachine.Program} {c₁ c₂ : BinaryMachine.Config} (h : TapeEquiv c₁ c₂) :
    BinaryMachine.haltOutput p c₁ = BinaryMachine.haltOutput p c₂ := by
  simp only [BinaryMachine.haltOutput, h.1, h.2.2.1]
private theorem tapeEquiv_step {p : BinaryMachine.Program} {c₁ c₂ c₁' : BinaryMachine.Config} (heq : TapeEquiv c₁ c₂)
    (hst : BinaryMachine.step p c₁ = some c₁') : ∃ c₂', BinaryMachine.step p c₂ = some c₂' ∧ TapeEquiv c₁' c₂' := by
  rcases heq with ⟨hq, hL, hh, hR⟩; simp only [BinaryMachine.step, hq, hh] at hst ⊢
  cases hl : BinaryMachine.lookup p c₂.1 c₂.2.2.1 with | none => simp [hl] at hst | some ins =>
  simp only [hl, Option.bind_some] at hst ⊢; split_ifs at hst ⊢ with hins
  obtain ⟨t', ha', rfl⟩ := Option.map_eq_some_iff.mp hst
  have htL := trimNone_head?_tail c₁.2.1; have htL2 := trimNone_head?_tail c₂.2.1
  have htR := trimNone_head?_tail c₁.2.2.2; have htR2 := trimNone_head?_tail c₂.2.2.2
  unfold BinaryMachine.action at ha' ⊢
  split_ifs at ha' ⊢ <;> obtain ⟨rfl⟩ := Option.some.inj ha' <;> try exact ⟨_, rfl, rfl, hL, rfl, hR⟩
  · exact ⟨(ins.1, BinaryMachine.left c₂.2), rfl, rfl, by dsimp [BinaryMachine.left]; rw [htL.2, htL2.2, hL],
      by dsimp [BinaryMachine.left]; rw [← htL.1, ← htL2.1, hL],
      by dsimp [BinaryMachine.left]; rw [hh]; exact trimNone_cons_eq c₂.2.2.1 _ _ hR⟩
  · exact ⟨(ins.1, BinaryMachine.right c₂.2), rfl, rfl,
      by dsimp [BinaryMachine.right]; rw [hh]; exact trimNone_cons_eq c₂.2.2.1 _ _ hL,
      by dsimp [BinaryMachine.right]; rw [← htR.1, ← htR2.1, hR],
      by dsimp [BinaryMachine.right]; rw [htR.2, htR2.2, hR]⟩
private theorem executes_tapeEquiv {p : BinaryMachine.Program} : ∀ {t : Nat} {c₁ c₂ c₁' : BinaryMachine.Config},
    TapeEquiv c₁ c₂ → Executes (BinaryMachine.step p) c₁ t c₁' →
      ∃ c₂', Executes (BinaryMachine.step p) c₂ t c₂' ∧ TapeEquiv c₁' c₂'
  | 0, _, c₂, _, heq, .refl _ => ⟨c₂, .refl c₂, heq⟩
  | _ + 1, _, _, _, heq, .next hs hrest => by
    obtain ⟨c₂m, hs2, heqm⟩ := tapeEquiv_step heq hs; obtain ⟨c₂', hr2, heqf⟩ := executes_tapeEquiv heqm hrest
    exact ⟨c₂', .next hs2 hr2, heqf⟩
private theorem executes_haltOutput_unique {p : BinaryMachine.Program} {c₀ c₁ c₂ : BinaryMachine.Config}
    {t₁ t₂ : Nat} {b₁ b₂ : Bool} (he1 : Executes (BinaryMachine.step p) c₀ t₁ c₁)
    (hh1 : BinaryMachine.haltOutput p c₁ = some b₁) (he2 : Executes (BinaryMachine.step p) c₀ t₂ c₂)
    (hh2 : BinaryMachine.haltOutput p c₂ = some b₂) : b₁ = b₂ := by
  have stepOut : ∀ {a b : BinaryMachine.Config} {ta tb : Nat} {ba : Bool},
      ta < tb → Executes (BinaryMachine.step p) c₀ ta a → BinaryMachine.haltOutput p a = some ba →
      Executes (BinaryMachine.step p) c₀ tb b → False := fun {_ _ ta tb _} hlt ha hha hb => by
    rw [show tb = ta + ((tb - ta - 1) + 1) by omega] at hb; obtain ⟨_, hm1, hm2⟩ := executes_add_split hb
    rw [executes_det ha hm1] at hha
    cases hm2 with | next hs _ => rw [BinaryMachine.haltOutput_halts p _ hha] at hs; cases hs
  by_cases h12 : t₁ = t₂; · subst h12; rw [executes_det he1 he2, hh2] at hh1; exact Option.some.inj hh1.symm
  · rcases Nat.lt_or_gt_of_ne h12 with h | h; exact absurd h (fun h => stepOut h he1 hh1 he2)
    exact absurd h (fun h => stepOut h he2 hh2 he1)
private def symOfTag : Nat → BinaryMachine.Symbol | 0 => none | 1 => some false | _ => some true
private def progRules (p : BinaryMachine.Program) : List (Nat × Nat × Nat × Nat) :=
  (List.range p.length).flatMap fun q => [0, 1, 2].flatMap fun sTag =>
    match BinaryMachine.lookup p q (symOfTag sTag) with
    | some ins => if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then [(q, sTag, ins.1, ins.2)] else [] | none => []
private def haltingStates (p : BinaryMachine.Program) : List Nat := (List.range p.length).filter fun q =>
    match BinaryMachine.lookup p q (some true) with | some ins => decide (ins.2 = 0) | none => false
private def cfgSymOfBits (a b : Bool) : BinaryMachine.Symbol := if a then some true else if b then some false else none
private def decSymSeq (n : Nat) (α : Nat → Bool) (off : Nat) : List BinaryMachine.Symbol :=
  (List.range n).map fun i => cfgSymOfBits (α (off + 2 * i)) (α (off + 2 * i + 1))
private def cfgStateIdx (Q : Nat) (α : Nat → Bool) (off : Nat) : Nat :=
  ((List.range Q).find? fun q => α (off + q)).getD 0
private def decCfg (Q S : Nat) (α : Nat → Bool) (off : Nat) : BinaryMachine.Config :=
  (cfgStateIdx Q α off, (decSymSeq S α (off + Q + 2), cfgSymOfBits (α (off + Q)) (α (off + Q + 1)),
    decSymSeq S α (off + Q + 2 + 2 * S)))
private def ValidCfgPred (Q S : Nat) (α : Nat → Bool) (off : Nat) : Prop :=
  (∃ q, q < Q ∧ ∀ q' < Q, α (off + q') = decide (q' = q)) ∧
  (∀ i < 2 * S + 1, ¬(α (off + Q + 2 * i) = true ∧ α (off + Q + 2 * i + 1) = true))
private def fSymEq (V off sTag : Nat) : FiniteSearch.Formula V := let a := fVarSafe V off; let b := fVarSafe V (off + 1)
  match sTag with | 0 => .conj (.neg a) (.neg b) | 1 => .conj (.neg a) b | _ => .conj a (.neg b)
private def fCellEq (V b1 b2 : Nat) : FiniteSearch.Formula V :=
  .conj (fIff (fVarSafe V b2) (fVarSafe V b1)) (fIff (fVarSafe V (b2 + 1)) (fVarSafe V (b1 + 1)))
private def fValidCfg (V Q S off : Nat) : FiniteSearch.Formula V :=
  fAndList [fExactOne Q (fun q => fVarSafe V (off + q)), fAndList ((List.range (2 * S + 1)).map fun i =>
    .neg (.conj (fVarSafe V (off + Q + 2 * i)) (fVarSafe V (off + Q + 2 * i + 1))))]
private def fCfgEq (V Wcfg uOff vOff : Nat) : FiniteSearch.Formula V :=
  fAndList ((List.range Wcfg).map fun k => fIff (fVarSafe V (uOff + k)) (fVarSafe V (vOff + k)))
private def fRuleForm (V Q S uOff vOff : Nat) (r : Nat × Nat × Nat × Nat) : FiniteSearch.Formula V :=
  let (q, sTag, q', op) := r; let uh := uOff + Q; let vh := vOff + Q
  let uL := uh + 2; let uR := uL + 2 * S; let vL := vh + 2; let vR := vL + 2 * S
  let st := .conj (fVarSafe V (uOff + q)) (.conj (fVarSafe V (vOff + q')) (fSymEq V uh sTag))
  let act :=
    if op = 1 then fAndList [fSymEq V (uR + 2 * (S - 1)) 0, fSymEq V (vL + 2 * (S - 1)) 0,
      fCellEq V uL vh, fCellEq V uh vR,
      fAndList ((List.range (S - 1)).map fun i => fCellEq V (uL + 2 * (i + 1)) (vL + 2 * i)),
      fAndList ((List.range (S - 1)).map fun i => fCellEq V (uR + 2 * i) (vR + 2 * (i + 1)))]
    else if op = 2 then fAndList [fSymEq V (uL + 2 * (S - 1)) 0, fSymEq V (vR + 2 * (S - 1)) 0,
      fCellEq V uR vh, fCellEq V uh vL,
      fAndList ((List.range (S - 1)).map fun i => fCellEq V (uR + 2 * (i + 1)) (vR + 2 * i)),
      fAndList ((List.range (S - 1)).map fun i => fCellEq V (uL + 2 * i) (vL + 2 * (i + 1)))]
    else .conj (fSymEq V vh (if op = 3 then 0 else if op = 4 then 1 else 2))
      (fAndList ((List.range (2 * S)).map fun i => fCellEq V (uL + 2 * i) (vL + 2 * i)))
  .conj st (.conj act (fValidCfg V Q S vOff))
private def fBaseReach (p : BinaryMachine.Program) (V S uOff vOff : Nat) : FiniteSearch.Formula V :=
  let Q := p.length + 1
  fDisj (fCfgEq V (Q + 2 + 4 * S) uOff vOff) (fOrList ((progRules p).map (fRuleForm V Q S uOff vOff)))
private def fInitCfg (V Q S : Nat) (x : Word) : FiniteSearch.Formula V :=
  let hTag := match x[0]? with | none => 0 | some false => 1 | some true => 2
  fAndList [fAndList ((List.range Q).map fun q => if q = 0 then fVarSafe V 0 else .neg (fVarSafe V q)),
    fSymEq V Q hTag, fAndList ((List.range S).map fun i => fSymEq V (Q + 2 + 2 * i) 0),
    fAndList ((List.range S).map fun i =>
      fSymEq V (Q + 2 + 2 * S + 2 * i) (match x[i + 1]? with | none => 0 | some false => 1 | some true => 2))]
private def fAcceptCfg (p : BinaryMachine.Program) (V _S vOff : Nat) : FiniteSearch.Formula V :=
  .conj (fOrList ((haltingStates p).map fun q => fVarSafe V (vOff + q))) (fSymEq V (vOff + (p.length + 1)) 2)
private def roundPair (Wcfg s : Nat) : Nat × Nat :=
  if s = 0 then (0, Wcfg) else let b := 2 * Wcfg + (s - 1) * (3 * Wcfg + 1) + Wcfg + 1; (b, b + Wcfg)
private def fMuxRound (V Q S s : Nat) : FiniteSearch.Formula V :=
  let Wcfg := Q + 2 + 4 * S; let (u, v) := roundPair Wcfg s
  let mOff := 2 * Wcfg + s * (3 * Wcfg + 1); let sel := fVarSafe V (mOff + Wcfg)
  let u' := mOff + Wcfg + 1; let v' := u' + Wcfg
  fAndList [fValidCfg V Q S mOff, fImpl (.neg sel) (.conj (fCfgEq V Wcfg u' u) (fCfgEq V Wcfg v' mOff)),
    fImpl sel (.conj (fCfgEq V Wcfg u' mOff) (fCfgEq V Wcfg v' v))]
private def savitchPrefix (Wcfg D : Nat) : List Bool := List.replicate (2 * Wcfg) true ++
    (List.range D).flatMap (fun _ => List.replicate Wcfg true ++ [false] ++ List.replicate (2 * Wcfg) true)
private def savitchQBF (p : BinaryMachine.Program) (cS dS tC : Nat) (x : Word) :
    (qs : List Bool) × FiniteSearch.Formula qs.length :=
  let Q := p.length + 1; let S := cS * (x.length + 1) ^ dS + x.length + 1
  let D := tC * S; let Wcfg := Q + 2 + 4 * S; let qs := savitchPrefix Wcfg D; let (uf, vf) := roundPair Wcfg D
  ⟨qs, fAndList [fInitCfg qs.length Q S x, fValidCfg qs.length Q S Wcfg, fAcceptCfg p qs.length S Wcfg,
    fAndList ((List.range D).map (fMuxRound qs.length Q S)), fBaseReach p qs.length S uf vf]⟩
private def extNat {V : Nat} (α : Fin V → Bool) (i : Nat) : Bool := if h : i < V then α ⟨i, h⟩ else false
@[simp] private theorem eval_fVarSafe_lt {V i : Nat} (hi : i < V) (α : Fin V → Bool) :
    (fVarSafe V i).eval α = α ⟨i, hi⟩ := by simp [fVarSafe, hi, FiniteSearch.Formula.eval]
private theorem eval_fSymEq {V off sTag : Nat} (hi : off + 1 < V) (α : Fin V → Bool)
    (hv : ¬(extNat α off = true ∧ extNat α (off + 1) = true)) :
    (fSymEq V off sTag).eval α = true ↔ cfgSymOfBits (extNat α off) (extNat α (off + 1)) = symOfTag sTag := by
  have h0 : off < V := (by omega); dsimp only [extNat, cfgSymOfBits] at hv ⊢; simp only [h0, hi, ↓reduceDIte] at hv ⊢
  rcases sTag with _ | _ | _ <;>
    (simp only [fSymEq, symOfTag, FiniteSearch.Formula.eval, Bool.and_eq_true,
      Bool.not_eq_true', eval_fVarSafe_lt h0, eval_fVarSafe_lt hi]
     cases hb0 : α ⟨off, h0⟩ <;> cases hb1 : α ⟨off + 1, hi⟩ <;> simp_all)
private theorem eval_fCellEq {V b1 b2 : Nat} (h1 : b1 + 1 < V) (h2 : b2 + 1 < V) (α : Fin V → Bool) :
    (fCellEq V b1 b2).eval α = true ↔ (extNat α b2 = extNat α b1 ∧ extNat α (b2 + 1) = extNat α (b1 + 1)) := by
  have h10 : b1 < V := (by omega); have h20 : b2 < V := by omega
  simp only [fCellEq, FiniteSearch.Formula.eval, Bool.and_eq_true, eval_fIff, beq_iff_eq, eval_fVarSafe_lt h10,
    eval_fVarSafe_lt h1, eval_fVarSafe_lt h20, eval_fVarSafe_lt h2, extNat, h10, h1, h20, h2, ↓reduceDIte]
private theorem eval_fValidCfg {V Q S off : Nat} (hb : off + (Q + 2 + 4 * S) ≤ V) (α : Fin V → Bool) :
    (fValidCfg V Q S off).eval α = true ↔ ValidCfgPred Q S (extNat α) off := by
  dsimp only [fValidCfg, ValidCfgPred]; rw [eval_fAndList]; simp only [List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]; rw [eval_fExactOne, eval_fAndList]; simp only [List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, FiniteSearch.Formula.eval, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor <;> rintro ⟨⟨q, hq, hun⟩, hsym⟩ <;> refine ⟨⟨q, hq, fun q' hq' => ?_⟩, fun i hi => ?_⟩
  · have h1 := hun q' hq'; rw [eval_fVarSafe_lt (by omega)] at h1; simpa [extNat, show off + q' < V by omega] using h1
  · intro ⟨ha, hb'⟩; rcases hsym i hi with h | h <;> rw [eval_fVarSafe_lt (by omega)] at h
    · simp [extNat, show off + Q + 2 * i < V by omega, h] at ha
    · simp [extNat, show off + Q + 2 * i + 1 < V by omega, h] at hb'
  · rw [eval_fVarSafe_lt (by omega)]; have := hun q' hq'; simpa [extNat, show off + q' < V by omega] using this
  · have := hsym i hi; simp only [extNat, show off + Q + 2 * i < V by omega, show off + Q + 2 * i + 1 < V by omega,
      ↓reduceDIte] at this
    rw [eval_fVarSafe_lt (by omega), eval_fVarSafe_lt (by omega)]
    cases ha : α ⟨off + Q + 2 * i, by omega⟩ <;> simp [ha] at this ⊢; exact this
private theorem eval_fCfgEq {V Wcfg uOff vOff : Nat} (hu : uOff + Wcfg ≤ V) (hv : vOff + Wcfg ≤ V) (α : Fin V → Bool) :
    (fCfgEq V Wcfg uOff vOff).eval α = true ↔ ∀ k < Wcfg, extNat α (uOff + k) = extNat α (vOff + k) := by
  dsimp only [fCfgEq]; rw [eval_fAndList]; simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_fIff, beq_iff_eq]
  constructor <;> intro h k hk
  · have h' := h k hk; rw [eval_fVarSafe_lt (by omega), eval_fVarSafe_lt (by omega)] at h'
    simpa [extNat, show uOff + k < V by omega, show vOff + k < V by omega] using h'
  · rw [eval_fVarSafe_lt (by omega), eval_fVarSafe_lt (by omega)]; have h' := h k hk
    simpa [extNat, show uOff + k < V by omega, show vOff + k < V by omega] using h'
private theorem list_find?_congr_mem : ∀ (l : List Nat) (p q : Nat → Bool), (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _, _, _ => rfl
  | x :: xs, p, q, h => by simp only [List.find?_cons, h x List.mem_cons_self]; cases q x <;>
    [exact list_find?_congr_mem xs p q fun a ha => h a (List.mem_cons_of_mem x ha); rfl]
private theorem decCfg_ext_congr {Q S uOff vOff : Nat} {α β : Nat → Bool}
    (h : ∀ k < Q + 2 + 4 * S, α (uOff + k) = β (vOff + k)) : decCfg Q S α uOff = decCfg Q S β vOff := by
  have hL : ∀ b1 b2, b1 + 2 * S ≤ Q + 2 + 4 * S → b2 + 2 * S ≤ Q + 2 + 4 * S →
      (∀ i < S, α (uOff + b1 + 2 * i) = β (vOff + b2 + 2 * i) ∧ α (uOff + b1 + 2 * i + 1) = β (vOff + b2 + 2 * i + 1)) →
      decSymSeq S α (uOff + b1) = decSymSeq S β (vOff + b2) := fun _ _ _ _ hs => List.map_congr_left fun i hi => by
    obtain ⟨e1, e2⟩ := hs i (List.mem_range.mp hi); rw [e1, e2]
  have e0 := h Q (by omega); have e1 := h (Q + 1) (by omega); dsimp only [decCfg]; congr 1
  · dsimp only [cfgStateIdx]; congr 1
    exact list_find?_congr_mem (List.range Q) _ _ fun q hq => h q (by simp only [List.mem_range] at hq; omega)
  · refine Prod.ext (hL (Q + 2) (Q + 2) (by omega) (by omega) fun i hi => by
      simpa only [Nat.add_assoc] using ⟨h _ (by omega), h _ (by omega)⟩) (Prod.ext ?_ ?_)
    · simp only [Nat.add_assoc, e0, e1]
    · simpa only [Nat.add_assoc] using hL (Q + 2 + 2 * S) (Q + 2 + 2 * S) (by omega) (by omega) fun i hi => by
        simpa only [Nat.add_assoc] using ⟨h _ (by omega), h _ (by omega)⟩
private theorem list_range_split (q b : Nat) :
    List.range (q + 1 + b) = List.range q ++ q :: (List.range b).map (· + (q + 1)) := by
  induction b with | zero => simp [List.range_succ] | succ k ih =>
    rw [show q + 1 + (k + 1) = (q + 1 + k) + 1 by omega, List.range_succ, ih, List.range_succ]
    simp only [List.map_append, List.map_singleton, List.append_assoc, List.cons_append]; rw [Nat.add_comm k (q + 1)]
private theorem cfgStateIdx_unique {Q : Nat} {α : Nat → Bool} {off q : Nat}
    (hq : q < Q) (hun : ∀ q' < Q, α (off + q') = decide (q' = q)) : cfgStateIdx Q α off = q := by
  have hsp : List.range Q = List.range q ++ q :: (List.range (Q - q - 1)).map (· + (q + 1)) := by
    have := list_range_split q (Q - q - 1); rwa [show q + 1 + (Q - q - 1) = Q by omega] at this
  have hf : (List.range Q).find? (fun i => α (off + i)) = some q := List.find?_eq_some_iff_append.mpr
    ⟨by simp [hun q hq], List.range q, (List.range (Q - q - 1)).map (· + (q + 1)), hsp, fun b hb => by
      simp only [List.mem_range] at hb; simp [hun b (by omega), show b ≠ q by omega]⟩
  simp [cfgStateIdx, hf]
private theorem decSymSeq_getLastD {S : Nat} (hS : 0 < S) (β : Nat → Bool) (b : Nat) :
    (decSymSeq S β b).getLastD none = cfgSymOfBits (β (b + 2 * (S - 1))) (β (b + 2 * (S - 1) + 1)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS); subst hk
  simp only [decSymSeq, List.range_succ, List.map_append, List.map_singleton]
  induction (List.map (fun i => cfgSymOfBits (β (b + 2 * i)) (β (b + 2 * i + 1))) (List.range k)) with
  | nil => rfl | cons a as ih => cases as <;> simp [List.getLastD]
private theorem decSymSeq_head?_getD {S : Nat} (hS : 0 < S) (β : Nat → Bool) (b : Nat) :
    (decSymSeq S β b).head?.getD none = cfgSymOfBits (β b) (β (b + 1)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS); subst hk; simp [decSymSeq, List.range_succ_eq_map]
private theorem validCfg_pair_not_both {Q S : Nat} {α : Nat → Bool} {off : Nat}
    (hv : ValidCfgPred Q S α off) (i : Nat) (hi : i < 2 * S + 1) (k : Nat) (hk : k = off + Q + 2 * i) :
    ¬(α k = true ∧ α (k + 1) = true) := by subst hk; exact hv.2 i hi
private theorem fRuleForm_sound {p : BinaryMachine.Program} {V S uOff vOff : Nat}
    (hS : 0 < S) (hu : uOff + (p.length + 1 + 2 + 4 * S) ≤ V) (hv : vOff + (p.length + 1 + 2 + 4 * S) ≤ V)
    (α : Fin V → Bool) (hvu : ValidCfgPred (p.length + 1) S (extNat α) uOff) {r : Nat × Nat × Nat × Nat}
    (hr : r ∈ progRules p) (heval : (fRuleForm V (p.length + 1) S uOff vOff r).eval α = true) :
    ∃ c', BinaryMachine.step p (decCfg (p.length + 1) S (extNat α) uOff) = some c' ∧
      TapeEquiv c' (decCfg (p.length + 1) S (extNat α) vOff) := by
  rcases r with ⟨q, sTag, q', op⟩
  simp only [progRules, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨q0, hq0, st0, _, hm⟩ := hr; cases hl : BinaryMachine.lookup p q0 (symOfTag st0) with
  | none => simp [hl] at hm
  | some ins =>
    simp only [hl] at hm; split_ifs at hm with hins
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl, rfl⟩
      let Q := p.length + 1; let β := extNat α
      simp only [fRuleForm, FiniteSearch.Formula.eval, Bool.and_eq_true] at heval
      have hvv : ValidCfgPred Q S β vOff := (eval_fValidCfg hv α).mp heval.2.2
      rcases heval with ⟨⟨huq, hvq', hus⟩, hact, _⟩; rw [eval_fVarSafe_lt (by omega)] at huq hvq'
      obtain ⟨qu, hqu_lt, hqu_un⟩ := hvu.1; obtain ⟨qv, hqv_lt, hqv_un⟩ := hvv.1
      have hqu : qu = q := Eq.symm (decide_eq_true_eq.mp (by
        simpa [β, extNat, show uOff + q < V by omega, huq] using (hqu_un q (by omega)).symm))
      have hqv : qv = ins.1 := Eq.symm (decide_eq_true_eq.mp (by
        simpa [β, extNat, show vOff + ins.1 < V by omega, hvq'] using (hqv_un ins.1 (by omega)).symm))
      have hqu_id := cfgStateIdx_unique (hqu ▸ hqu_lt) (hqu ▸ hqu_un)
      have hqv_id := cfgStateIdx_unique (hqv ▸ hqv_lt) (hqv ▸ hqv_un)
      have hsym_u : (decCfg Q S β uOff).2.2.1 = symOfTag sTag := (eval_fSymEq (by omega) α (hvu.2 0 (by omega))).mp hus
      have hst : BinaryMachine.step p (decCfg Q S β uOff) =
          (BinaryMachine.action ins.2 (decCfg Q S β uOff).2).map (ins.1, ·) := by
        dsimp only [BinaryMachine.step]; rw [show (decCfg Q S β uOff).1 = q from hqu_id, hsym_u, hl, Option.bind_some]
        simp only [hins.1, ↓reduceIte]
      have hseq_eq : ∀ b1 b2, (∀ i < S, β (b2 + 2 * i) = β (b1 + 2 * i) ∧ β (b2 + 2 * i + 1) = β (b1 + 2 * i + 1)) →
          decSymSeq S β b2 = decSymSeq S β b1 := fun _ _ he => List.map_congr_left fun i hi => by
        obtain ⟨h1, h2⟩ := he i (List.mem_range.mp hi); rw [h1, h2]
      have hseq_drop : ∀ b1 b2, (∀ i < S - 1, β (b2 + 2 * i) = β (b1 + 2 * (i + 1)) ∧
            β (b2 + 2 * i + 1) = β (b1 + 2 * (i + 1) + 1)) →
          cfgSymOfBits (β (b2 + 2 * (S - 1))) (β (b2 + 2 * (S - 1) + 1)) = none →
          decSymSeq S β b2 = (decSymSeq S β b1).drop 1 ++ [none] := fun b1 b2 hi hl0 => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hS)
        rw [decSymSeq, List.range_succ, List.map_append, List.map_singleton,
          show cfgSymOfBits (β (b2 + 2 * k)) (β (b2 + 2 * k + 1)) = none from hl0, decSymSeq,
          List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map]; congr 1
        exact List.map_congr_left fun i hi' => by
          obtain ⟨h1, h2⟩ := hi i (List.mem_range.mp hi'); simp only [Function.comp_def, Nat.succ_eq_add_one, h1, h2]
      have hseq_push : ∀ b1 b2 hd1 hd2, (∀ i < S - 1, β (b2 + 2 * (i + 1)) = β (b1 + 2 * i) ∧
            β (b2 + 2 * (i + 1) + 1) = β (b1 + 2 * i + 1)) →
          cfgSymOfBits (β b2) (β (b2 + 1)) = cfgSymOfBits hd1 hd2 →
          decSymSeq S β b2 = cfgSymOfBits hd1 hd2 :: (decSymSeq S β b1).take (S - 1) := fun b1 b2 _ _ hi hh0 => by
        refine List.ext_getElem (by simp [decSymSeq]; omega) fun i hi1 _ => ?_
        simp only [decSymSeq, List.length_map, List.length_range] at hi1; cases i with
        | zero => simpa [decSymSeq] using hh0
        | succ k => obtain ⟨h1, h2⟩ := hi k (by omega); simp [decSymSeq, List.getElem_take, h1, h2]
      have hlen_dec : ∀ b, (decSymSeq S β b).length - 1 = S - 1 := fun _ => by simp [decSymSeq]
      dsimp only [Q, β] at *; by_cases hop1 : ins.2 = 1
      · simp only [hop1, ↓reduceIte, eval_fAndList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hact
        rcases hact with ⟨hru, hvl, hcvh, hcvr, hshL, hshR⟩; rw [hop1] at hst
        have hur :=
          (eval_fSymEq (by omega) α (validCfg_pair_not_both hvu (1 + S + (S - 1)) (by omega) _ (by omega))).mp hru
        have hvll :=
          (eval_fSymEq (by omega) α (validCfg_pair_not_both hvv (1 + (S - 1)) (by omega) _ (by omega))).mp hvl
        have hvh' := (eval_fCellEq (by omega) (by omega) α).mp hcvh
        have hvr' := (eval_fCellEq (by omega) (by omega) α).mp hcvr
        refine ⟨(ins.1, BinaryMachine.left (decCfg _ S _ uOff).2), hst, hqv_id.symm, ?_, ?_, ?_⟩ <;>
          dsimp [BinaryMachine.left, decCfg]
        · rw [hseq_drop _ _ (fun i hi => (eval_fCellEq (by omega) (by omega) α).mp (hshL i hi)) hvll]
          exact (trimNone_drop1_app _ (by simp [decSymSeq]; omega)).symm
        · rw [decSymSeq_head?_getD hS]; exact congrArg₂ cfgSymOfBits hvh'.1.symm hvh'.2.symm
        · rw [hseq_push _ _ (extNat α (uOff + (p.length + 1))) (extNat α (uOff + (p.length + 1) + 1))
            (fun i hi => (eval_fCellEq (by omega) (by omega) α).mp (hshR i hi))
            (congrArg₂ cfgSymOfBits hvr'.1 hvr'.2), ← hlen_dec (uOff + (p.length + 1) + 2 + 2 * S)]
          exact (trimNone_cons_take_last _ _ (fun _ => by rw [decSymSeq_getLastD hS]; exact hur)).symm
      · by_cases hop2 : ins.2 = 2
        · simp only [hop2, Nat.reduceEqDiff, ↓reduceIte, eval_fAndList, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, List.mem_map, List.mem_range, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂] at hact
          rcases hact with ⟨hlu, hvr, hcvh, hcvl, hshR, hshL⟩; rw [hop2] at hst
          have hul :=
            (eval_fSymEq (by omega) α (validCfg_pair_not_both hvu (1 + (S - 1)) (by omega) _ (by omega))).mp hlu
          have hvrl :=
            (eval_fSymEq (by omega) α (validCfg_pair_not_both hvv (1 + S + (S - 1)) (by omega) _ (by omega))).mp hvr
          have hvh' := (eval_fCellEq (by omega) (by omega) α).mp hcvh
          have hvl' := (eval_fCellEq (by omega) (by omega) α).mp hcvl
          refine ⟨(ins.1, BinaryMachine.right (decCfg _ S _ uOff).2), hst, hqv_id.symm, ?_, ?_, ?_⟩ <;>
            dsimp [BinaryMachine.right, decCfg]
          · rw [hseq_push _ _ (extNat α (uOff + (p.length + 1))) (extNat α (uOff + (p.length + 1) + 1))
              (fun i hi => (eval_fCellEq (by omega) (by omega) α).mp (hshL i hi))
              (congrArg₂ cfgSymOfBits hvl'.1 hvl'.2), ← hlen_dec (uOff + (p.length + 1) + 2)]
            exact (trimNone_cons_take_last _ _ (fun _ => by rw [decSymSeq_getLastD hS]; exact hul)).symm
          · rw [decSymSeq_head?_getD hS]; exact congrArg₂ cfgSymOfBits hvh'.1.symm hvh'.2.symm
          · rw [hseq_drop _ _ (fun i hi => (eval_fCellEq (by omega) (by omega) α).mp (hshR i hi)) hvrl]
            exact (trimNone_drop1_app _ (by simp [decSymSeq]; omega)).symm
        · simp only [hop1, hop2, ↓reduceIte, FiniteSearch.Formula.eval, Bool.and_eq_true] at hact
          have hce := (eval_fAndList _ _).mp hact.2
          simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hce
          have hact_wr : BinaryMachine.action ins.2 (decCfg (p.length + 1) S (extNat α) uOff).2 =
              some (BinaryMachine.write (symOfTag (if ins.2 = 3 then 0 else if ins.2 = 4 then 1 else 2))
                (decCfg (p.length + 1) S (extNat α) uOff).2) := by
            unfold BinaryMachine.action
            rcases (show ins.2 = 3 ∨ ins.2 = 4 ∨ ins.2 = 5 by omega) with h3 | h4 | h5 <;> simp [*, symOfTag]
          rw [hact_wr, Option.map_some] at hst
          refine ⟨(ins.1, BinaryMachine.write _ (decCfg (p.length + 1) S (extNat α) uOff).2), hst, hqv_id.symm, ?_,
            ((eval_fSymEq (by omega) α (hvv.2 0 (by omega))).mp hact.1).symm, ?_⟩ <;>
            dsimp only [BinaryMachine.write, decCfg]
          · rw [hseq_eq (uOff + (p.length + 1) + 2) (vOff + (p.length + 1) + 2) fun i hi =>
              (eval_fCellEq (by omega) (by omega) α).mp (hce i (by omega))]
          · rw [hseq_eq (uOff + (p.length + 1) + 2 + 2 * S) (vOff + (p.length + 1) + 2 + 2 * S) fun i hi => by
              simpa [Nat.mul_add, Nat.add_assoc] using
                (eval_fCellEq (by omega) (by omega) α).mp (hce (S + i) (by omega))]
    · cases hm
private theorem evalQBFPred_imp_exists : ∀ (qs : List Bool) (P : (Fin qs.length → Bool) → Bool),
    evalQBFPred qs P = true → ∃ α, P α = true
  | [], _, h => ⟨Fin.elim0, h⟩
  | true :: qs, P, h => by
    dsimp only [evalQBFPred] at h; rcases Bool.or_eq_true _ _ |>.mp h with h0 | h1
    · obtain ⟨α, hα⟩ := evalQBFPred_imp_exists qs _ h0; exact ⟨FiniteSearch.extend false α, hα⟩
    · obtain ⟨α, hα⟩ := evalQBFPred_imp_exists qs _ h1; exact ⟨FiniteSearch.extend true α, hα⟩
  | false :: qs, P, h => by
    dsimp only [evalQBFPred] at h; obtain ⟨α, hα⟩ := evalQBFPred_imp_exists qs _ (Bool.and_eq_true _ _ |>.mp h).1
    exact ⟨FiniteSearch.extend false α, hα⟩
private def savitchRoundPrefix (Wcfg : Nat) : List Bool :=
  List.replicate Wcfg true ++ [false] ++ List.replicate (2 * Wcfg) true
private def savitchTail (Wcfg r : Nat) : List Bool := (List.range r).flatMap (fun _ => savitchRoundPrefix Wcfg)
private def savitchVars (s Wcfg : Nat) : Nat := 2 * Wcfg + s * (3 * Wcfg + 1)
private theorem savitchTail_succ (Wcfg r : Nat) :
    savitchTail Wcfg (r + 1) = savitchRoundPrefix Wcfg ++ savitchTail Wcfg r := by
  simp only [savitchTail, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
private theorem savitchTail_length (Wcfg r : Nat) : (savitchTail Wcfg r).length = r * (3 * Wcfg + 1) := by
  induction r with | zero => simp [savitchTail] | succ _ ih =>
    rw [savitchTail_succ, List.length_append, ih, savitchRoundPrefix]; simp; ring
private theorem savitchPrefix_length (Wcfg D : Nat) : (savitchPrefix Wcfg D).length = savitchVars D Wcfg := by
  change (List.replicate (2 * Wcfg) true ++ savitchTail Wcfg D).length = _
  rw [List.length_append, List.length_replicate, savitchTail_length]; rfl
private theorem roundPair_bound {Wcfg s : Nat} :
    (roundPair Wcfg s).1 + Wcfg ≤ savitchVars s Wcfg ∧ (roundPair Wcfg s).2 + Wcfg ≤ savitchVars s Wcfg ∧
    (roundPair Wcfg s).2 = (roundPair Wcfg s).1 + Wcfg := by
  cases s <;> dsimp only [roundPair, savitchVars] <;> simp <;> ring_nf <;> omega
private def UsesBelow {V : Nat} (k : Nat) : FiniteSearch.Formula V → Prop
  | .var i => i.val < k | .falsum => True | .conj a b => UsesBelow k a ∧ UsesBelow k b | .neg a => UsesBelow k a
private theorem formula_usesBelow_congr {V k : Nat} {α β : Fin V → Bool}
    (h : ∀ i (hi : i < V), i < k → α ⟨i, hi⟩ = β ⟨i, hi⟩) :
    ∀ {f : FiniteSearch.Formula V}, UsesBelow k f → f.eval α = f.eval β
  | .var i, hi => h i.val i.isLt hi | .falsum, _ => rfl
  | .conj _ _, ⟨ha, hb⟩ => congrArg₂ Bool.and (formula_usesBelow_congr h ha) (formula_usesBelow_congr h hb)
  | .neg _, ha => congrArg Bool.not (formula_usesBelow_congr h ha)
private theorem usesBelow_fVarSafe {V k i : Nat} (hi : i < k) : UsesBelow k (fVarSafe V i) := by
  dsimp only [fVarSafe]; split_ifs <;> simp [UsesBelow, hi]
private theorem usesBelow_fAndList {V k : Nat} : ∀ {fs : List (FiniteSearch.Formula V)},
    (∀ f ∈ fs, UsesBelow k f) → UsesBelow k (fAndList fs)
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, usesBelow_fAndList fun f hf => h f (List.mem_cons_of_mem a hf)⟩
private theorem usesBelow_fOrList {V k : Nat} : ∀ {fs : List (FiniteSearch.Formula V)},
    (∀ f ∈ fs, UsesBelow k f) → UsesBelow k (fOrList fs)
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, usesBelow_fOrList fun f hf => h f (List.mem_cons_of_mem a hf)⟩
private theorem usesBelow_fSymEq {V k off sTag : Nat} (ho : off + 2 ≤ k) : UsesBelow k (fSymEq V off sTag) := by
  rcases sTag with _ | _ | _ <;> exact ⟨usesBelow_fVarSafe (by omega), usesBelow_fVarSafe (by omega)⟩
private theorem usesBelow_fExactOne {V k w : Nat} {x : Nat → FiniteSearch.Formula V}
    (hx : ∀ q < w, UsesBelow k (x q)) : UsesBelow k (fExactOne w x) :=
  ⟨usesBelow_fOrList fun _ hf => by rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩; exact hx q (List.mem_range.mp hq),
   usesBelow_fAndList fun _ hf => by
     rcases List.mem_flatMap.mp hf with ⟨i, hi, hg⟩; rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
     exact ⟨hx j (Nat.lt_trans (List.mem_range.mp hj) (List.mem_range.mp hi)), hx i (List.mem_range.mp hi)⟩⟩
private theorem usesBelow_fValidCfg {V k Q S off : Nat} (ho : off + (Q + 2 + 4 * S) ≤ k) :
    UsesBelow k (fValidCfg V Q S off) := usesBelow_fAndList fun _ hf => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl
  · exact usesBelow_fExactOne fun _ _ => usesBelow_fVarSafe (by omega)
  · exact usesBelow_fAndList fun _ hg => by
      rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩; simp only [List.mem_range] at hi
      exact ⟨usesBelow_fVarSafe (by omega), usesBelow_fVarSafe (by omega)⟩
private theorem usesBelow_fCfgEq {V k Wcfg u v : Nat} (hu : u + Wcfg ≤ k) (hv : v + Wcfg ≤ k) :
    UsesBelow k (fCfgEq V Wcfg u v) := usesBelow_fAndList fun _ hf => by
  rcases List.mem_map.mp hf with ⟨i, hi, rfl⟩; simp only [List.mem_range] at hi
  exact ⟨⟨usesBelow_fVarSafe (by omega), usesBelow_fVarSafe (by omega)⟩,
    ⟨usesBelow_fVarSafe (by omega), usesBelow_fVarSafe (by omega)⟩⟩
private theorem usesBelow_fInitCfg {V Q S : Nat} (x : Word) : UsesBelow (Q + 2 + 4 * S) (fInitCfg V Q S x) :=
  usesBelow_fAndList fun _ hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl
    · exact usesBelow_fAndList fun _ hg => by
        rcases List.mem_map.mp hg with ⟨_, hq, rfl⟩; simp only [List.mem_range] at hq
        split_ifs <;> exact usesBelow_fVarSafe (by omega)
    · exact usesBelow_fSymEq (by omega)
    · exact usesBelow_fAndList fun _ hg => by
        rcases List.mem_map.mp hg with ⟨_, hi, rfl⟩; simp only [List.mem_range] at hi; exact usesBelow_fSymEq (by omega)
    · exact usesBelow_fAndList fun _ hg => by
        rcases List.mem_map.mp hg with ⟨_, hi, rfl⟩; simp only [List.mem_range] at hi; exact usesBelow_fSymEq (by omega)
private theorem usesBelow_fAcceptCfg {p : BinaryMachine.Program} {V S vOff : Nat} :
    UsesBelow (vOff + (p.length + 1 + 2 + 4 * S)) (fAcceptCfg p V S vOff) :=
  ⟨usesBelow_fOrList fun _ hf => by
     rcases List.mem_map.mp hf with ⟨_, hq, rfl⟩
     simp only [haltingStates, List.mem_filter, List.mem_range] at hq; exact usesBelow_fVarSafe (by omega),
   usesBelow_fSymEq (by omega)⟩
private theorem usesBelow_fMuxRound {V Q S s : Nat} :
    UsesBelow (savitchVars (s + 1) (Q + 2 + 4 * S)) (fMuxRound V Q S s) := by
  have ⟨hb1, hb2, _⟩ := roundPair_bound (Wcfg := Q + 2 + 4 * S) (s := s)
  dsimp only [savitchVars] at hb1 hb2; dsimp only [fMuxRound, savitchVars]
  rw [Nat.add_mul, Nat.one_mul]; set e := s * (3 * (Q + 2 + 4 * S) + 1)
  refine usesBelow_fAndList fun _ hf => ?_; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact usesBelow_fValidCfg (by omega)
  · exact ⟨usesBelow_fVarSafe (by omega), usesBelow_fCfgEq (by omega) (by omega),
      usesBelow_fCfgEq (by omega) (by omega)⟩
  · exact ⟨usesBelow_fVarSafe (by omega), usesBelow_fCfgEq (by omega) (by omega),
      usesBelow_fCfgEq (by omega) (by omega)⟩
private def encCfgBit (Q S : Nat) (c : BinaryMachine.Config) (k : Nat) : Bool := if k < Q then decide (k = c.1)
  else if k < Q + 2 then if k = Q then decide (c.2.2.1 = some true) else decide (c.2.2.1 = some false)
  else if k < Q + 2 + 2 * S then let i := (k - (Q + 2)) / 2; let s := c.2.1.getD i none
    if (k - (Q + 2)) % 2 = 0 then decide (s = some true) else decide (s = some false)
  else let i := (k - (Q + 2 + 2 * S)) / 2; let s := c.2.2.2.getD i none
    if (k - (Q + 2 + 2 * S)) % 2 = 0 then decide (s = some true) else decide (s = some false)
private theorem cfgSymOfBits_enc : ∀ s : BinaryMachine.Symbol,
    cfgSymOfBits (decide (s = some true)) (decide (s = some false)) = s
  | none => rfl | some b => by cases b <;> rfl
private theorem encCfgBit_q {Q S : Nat} (c : BinaryMachine.Config) {q : Nat} (hq : q < Q) :
    encCfgBit Q S c q = decide (q = c.1) := by simp only [encCfgBit, hq, ↓reduceIte]
private theorem encCfgBit_h {Q S : Nat} (c : BinaryMachine.Config) :
    encCfgBit Q S c Q = decide (c.2.2.1 = some true) ∧ encCfgBit Q S c (Q + 1) = decide (c.2.2.1 = some false) := by
  simp only [encCfgBit, Nat.lt_irrefl, ↓reduceIte, show ¬(Q + 1 < Q) by omega, show Q < Q + 2 by omega,
    show Q + 1 < Q + 2 by omega, show ¬(Q + 1 = Q) by omega, and_self]
private theorem encCfgBit_L {Q S : Nat} (c : BinaryMachine.Config) {i : Nat} (hi : i < S) :
    encCfgBit Q S c (Q + 2 + 2 * i) = decide (c.2.1.getD i none = some true) ∧
      encCfgBit Q S c (Q + 2 + 2 * i + 1) = decide (c.2.1.getD i none = some false) :=
  ⟨by simp only [encCfgBit, show ¬(Q + 2 + 2 * i < Q) by omega, ↓reduceIte,
      show ¬(Q + 2 + 2 * i < Q + 2) by omega, show Q + 2 + 2 * i < Q + 2 + 2 * S by omega,
      show (Q + 2 + 2 * i - (Q + 2)) / 2 = i by omega, show (Q + 2 + 2 * i - (Q + 2)) % 2 = 0 by omega],
   by simp only [encCfgBit, show ¬(Q + 2 + 2 * i + 1 < Q) by omega, ↓reduceIte,
      show ¬(Q + 2 + 2 * i + 1 < Q + 2) by omega, show Q + 2 + 2 * i + 1 < Q + 2 + 2 * S by omega,
      show (Q + 2 + 2 * i + 1 - (Q + 2)) / 2 = i by omega, show ¬((Q + 2 + 2 * i + 1 - (Q + 2)) % 2 = 0) by omega]⟩
private theorem encCfgBit_R {Q S : Nat} (c : BinaryMachine.Config) {i : Nat} (hi : i < S) :
    encCfgBit Q S c (Q + 2 + 2 * S + 2 * i) = decide (c.2.2.2.getD i none = some true) ∧
      encCfgBit Q S c (Q + 2 + 2 * S + 2 * i + 1) = decide (c.2.2.2.getD i none = some false) :=
  ⟨by have _ := hi; simp only [encCfgBit, show ¬(Q + 2 + 2 * S + 2 * i < Q) by omega, ↓reduceIte,
      show ¬(Q + 2 + 2 * S + 2 * i < Q + 2) by omega, show ¬(Q + 2 + 2 * S + 2 * i < Q + 2 + 2 * S) by omega,
      show (Q + 2 + 2 * S + 2 * i - (Q + 2 + 2 * S)) / 2 = i by omega,
      show (Q + 2 + 2 * S + 2 * i - (Q + 2 + 2 * S)) % 2 = 0 by omega],
   by simp only [encCfgBit, show ¬(Q + 2 + 2 * S + 2 * i + 1 < Q) by omega, ↓reduceIte,
      show ¬(Q + 2 + 2 * S + 2 * i + 1 < Q + 2) by omega,
      show ¬(Q + 2 + 2 * S + 2 * i + 1 < Q + 2 + 2 * S) by omega,
      show (Q + 2 + 2 * S + 2 * i + 1 - (Q + 2 + 2 * S)) / 2 = i by omega,
      show ¬((Q + 2 + 2 * S + 2 * i + 1 - (Q + 2 + 2 * S)) % 2 = 0) by omega]⟩
private theorem decide_sym_not_both (s : BinaryMachine.Symbol) :
    ¬(decide (s = some true) = true ∧ decide (s = some false) = true) := by
  cases s with | none => simp | some b => cases b <;> simp
private theorem encCfgBit_valid {Q S : Nat} {c : BinaryMachine.Config} (hc : c.1 < Q) :
    ValidCfgPred Q S (encCfgBit Q S c) 0 := by
  refine ⟨⟨c.1, hc, fun q' hq' => by simp only [Nat.zero_add, encCfgBit_q c hq']⟩, fun i hi => ?_⟩
  simp only [Nat.zero_add]; by_cases hi0 : i = 0
  · subst hi0; obtain ⟨e0, e1⟩ := encCfgBit_h (Q := Q) (S := S) c
    rw [show Q + 2 * 0 = Q by omega, show Q + 2 * 0 + 1 = Q + 1 by omega, e0, e1]; exact decide_sym_not_both _
  · by_cases hiS : i ≤ S
    · obtain ⟨e0, e1⟩ := encCfgBit_L (Q := Q) (S := S) c (i := i - 1) (by omega)
      rw [show Q + 2 * i = Q + 2 + 2 * (i - 1) by omega, e0, e1]; exact decide_sym_not_both _
    · obtain ⟨e0, e1⟩ := encCfgBit_R (Q := Q) (S := S) c (i := i - 1 - S) (by omega)
      rw [show Q + 2 * i = Q + 2 + 2 * S + 2 * (i - 1 - S) by omega, e0, e1]; exact decide_sym_not_both _
private def tagOfSym : BinaryMachine.Symbol → Nat | none => 0 | some false => 1 | some true => 2
private theorem symOfTag_tagOfSym (s : BinaryMachine.Symbol) : symOfTag (tagOfSym s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl
private theorem enc_sym_eval {V off : Nat} {α : Fin V → Bool} {s t : BinaryMachine.Symbol} (hV : off + 1 < V)
    (he0 : extNat α off = decide (s = some true)) (he1 : extNat α (off + 1) = decide (s = some false))
    (hs : s = t) : (fSymEq V off (tagOfSym t)).eval α = true := by
  have hv : ¬(extNat α off = true ∧ extNat α (off + 1) = true) := by rw [he0, he1]; exact decide_sym_not_both _
  rw [eval_fSymEq hV α hv, he0, he1, cfgSymOfBits_enc, symOfTag_tagOfSym, hs]
private theorem enc_cell_eval {V b1 b2 : Nat} {α : Fin V → Bool} {s1 s2 : BinaryMachine.Symbol}
    (h1 : b1 + 1 < V) (h2 : b2 + 1 < V) (ha0 : extNat α b1 = decide (s1 = some true))
    (ha1 : extNat α (b1 + 1) = decide (s1 = some false)) (hb0 : extNat α b2 = decide (s2 = some true))
    (hb1 : extNat α (b2 + 1) = decide (s2 = some false)) (hs : s2 = s1) : (fCellEq V b1 b2).eval α = true := by
  rw [eval_fCellEq h1 h2, ha0, ha1, hb0, hb1, hs]; exact ⟨rfl, rfl⟩
private theorem fRuleForm_complete {p : BinaryMachine.Program} {V S uOff vOff : Nat}
    (hS : 0 < S) (hu : uOff + (p.length + 1 + 2 + 4 * S) ≤ V) (hv : vOff + (p.length + 1 + 2 + 4 * S) ≤ V)
    (α : Fin V → Bool) {c₁ c₂ : BinaryMachine.Config}
    (hbu : ∀ k < p.length + 1 + 2 + 4 * S, extNat α (uOff + k) = encCfgBit (p.length + 1) S c₁ k)
    (hbv : ∀ k < p.length + 1 + 2 + 4 * S, extNat α (vOff + k) = encCfgBit (p.length + 1) S c₂ k)
    (hs1 : SpaceBounded S c₁) (hs2 : SpaceBounded S c₂) (hstep : BinaryMachine.step p c₁ = some c₂) :
    ∃ r ∈ progRules p, (fRuleForm V (p.length + 1) S uOff vOff r).eval α = true := by
  let Q := p.length + 1; dsimp only [BinaryMachine.step] at hstep; cases hl : BinaryMachine.lookup p c₁.1 c₁.2.2.1 with
  | none => simp [hl] at hstep
  | some ins =>
    simp only [hl, Option.bind_some] at hstep; split_ifs at hstep with hins1
    obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hc1q : c₁.1 < p.length := by unfold BinaryMachine.lookup at hl; cases hp : p[c₁.1]? with
      | none => simp [hp] at hl | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
    have hopb : 1 ≤ ins.2 ∧ ins.2 ≤ 5 := by unfold BinaryMachine.action at ha; split_ifs at ha <;> simp_all
    have hmem : (c₁.1, tagOfSym c₁.2.2.1, ins.1, ins.2) ∈ progRules p := by
      simp only [progRules, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨c₁.1, hc1q, tagOfSym c₁.2.2.1, ?_, ?_⟩
      · cases c₁.2.2.1 with | none => simp [tagOfSym] | some b => cases b <;> simp [tagOfSym]
      · simp [symOfTag_tagOfSym, hl, hins1, hopb]
    refine ⟨_, hmem, ?_⟩; simp only [fRuleForm, FiniteSearch.Formula.eval, Bool.and_eq_true]
    have hq1 : (fVarSafe V (uOff + c₁.1)).eval α = true := by
      rw [eval_fVarSafe_lt (by omega)]; have h1 := hbu c₁.1 (by omega)
      rw [encCfgBit_q c₁ (by omega : c₁.1 < p.length + 1)] at h1; simpa [extNat, show uOff + c₁.1 < V by omega] using h1
    have hq2 : (fVarSafe V (vOff + ins.1)).eval α = true := by
      rw [eval_fVarSafe_lt (by omega)]; have h1 := hbv ins.1 (by omega)
      rw [encCfgBit_q (ins.1, t') (by omega : ins.1 < p.length + 1)] at h1
      simpa [extNat, show vOff + ins.1 < V by omega] using h1
    have mkH (off : Nat) c (hb : ∀ k < Q + 2 + 4 * S, extNat α (off + k) = encCfgBit Q S c k) :=
      And.intro ((hb Q (by omega)).trans (encCfgBit_h (Q := Q) (S := S) c).1)
        (by simpa only [← Nat.add_assoc] using (hb (Q + 1) (by omega)).trans (encCfgBit_h (Q := Q) (S := S) c).2)
    have mkL (off : Nat) c (hb : ∀ k < Q + 2 + 4 * S, extNat α (off + k) = encCfgBit Q S c k) i (hi : i < S) :=
      And.intro (by simpa only [← Nat.add_assoc] using (hb (Q + 2 + 2 * i) (by omega)).trans (encCfgBit_L c hi).1)
        (by simpa only [← Nat.add_assoc] using (hb (Q + 2 + 2 * i + 1) (by omega)).trans (encCfgBit_L c hi).2)
    have mkR (off : Nat) c (hb : ∀ k < Q + 2 + 4 * S, extNat α (off + k) = encCfgBit Q S c k) i (hi : i < S) :=
      And.intro
        (by simpa only [← Nat.add_assoc] using (hb (Q + 2 + 2 * S + 2 * i) (by omega)).trans (encCfgBit_R c hi).1)
        (by simpa only [← Nat.add_assoc] using (hb (Q + 2 + 2 * S + 2 * i + 1) (by omega)).trans (encCfgBit_R c hi).2)
    obtain ⟨uH0, uH1⟩ := mkH uOff c₁ hbu; obtain ⟨vH0, vH1⟩ := mkH vOff (ins.1, t') hbv
    have uL := mkL uOff c₁ hbu; have uR := mkR uOff c₁ hbu
    have vL := mkL vOff (ins.1, t') hbv; have vR := mkR vOff (ins.1, t') hbv
    have hh1 : (fSymEq V (uOff + Q) (tagOfSym c₁.2.2.1)).eval α = true := enc_sym_eval (by omega) uH0 uH1 rfl
    have hvv : (fValidCfg V (p.length + 1) S vOff).eval α = true := (eval_fValidCfg hv α).mpr (by
      refine ⟨⟨ins.1, by omega, fun q' hq' => by rw [hbv q' (by omega), encCfgBit_q (ins.1, t') hq']⟩, fun i hi => ?_⟩
      rw [show vOff + (p.length + 1) + 2 * i = vOff + (Q + 2 * i) by omega,
        show vOff + (Q + 2 * i) + 1 = vOff + (Q + 2 * i + 1) by omega,
        hbv (Q + 2 * i) (by omega), hbv (Q + 2 * i + 1) (by omega)]
      simpa only [Nat.zero_add] using (encCfgBit_valid (Q := Q) (S := S) (c := (ins.1, t')) (by omega)).2 i hi)
    refine ⟨⟨hq1, hq2, hh1⟩, ?_, hvv⟩; dsimp only [SpaceBounded] at hs1 hs2
    have hget_lt : ∀ (l : List BinaryMachine.Symbol) k, l.length ≤ k → l.getD k none = none := fun l k hk => by
      simp [List.getD, List.getElem?_eq_none hk]
    have hget0 : ∀ l : List BinaryMachine.Symbol, l.head?.getD none = l.getD 0 none := fun l => by cases l <;> rfl
    have hget_tail : ∀ (l : List BinaryMachine.Symbol) i, l.tail.getD i none = l.getD (i + 1) none := fun l i => by
      cases l <;> simp
    by_cases hop1 : ins.2 = 1
    · rw [hop1, BinaryMachine.action] at ha; simp only [↓reduceIte] at ha; obtain ⟨rfl⟩ := Option.some.inj ha
      simp only [hop1, ↓reduceIte, eval_fAndList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨enc_sym_eval (by omega) (uR (S - 1) (by omega)).1 (uR (S - 1) (by omega)).2 (hget_lt _ _ (by omega)),
        enc_sym_eval (by omega) (vL (S - 1) (by omega)).1 (vL (S - 1) (by omega)).2
          (hget_lt _ _ (by simp [BinaryMachine.left]; omega)),
        enc_cell_eval (by omega) (by omega) (uL 0 hS).1 (uL 0 hS).2 vH0 vH1
          (by simpa [BinaryMachine.left] using hget0 c₁.2.1),
        enc_cell_eval (by omega) (by omega) uH0 uH1 (vR 0 hS).1 (vR 0 hS).2 (by simp [BinaryMachine.left]),
        fun i hi => enc_cell_eval (by omega) (by omega) (uL (i + 1) (by omega)).1 (uL (i + 1) (by omega)).2
          (vL i (by omega)).1 (vL i (by omega)).2 (hget_tail _ i),
        fun i hi => enc_cell_eval (by omega) (by omega) (uR i (by omega)).1 (uR i (by omega)).2
          (vR (i + 1) (by omega)).1 (vR (i + 1) (by omega)).2 (by simp [BinaryMachine.left])⟩
    · by_cases hop2 : ins.2 = 2
      · rw [hop2, BinaryMachine.action] at ha; simp only [↓reduceIte] at ha; obtain ⟨rfl⟩ := Option.some.inj ha
        simp only [hop2, Nat.reduceEqDiff, ↓reduceIte, eval_fAndList, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        refine ⟨enc_sym_eval (by omega) (uL (S - 1) (by omega)).1 (uL (S - 1) (by omega)).2 (hget_lt _ _ (by omega)),
          enc_sym_eval (by omega) (vR (S - 1) (by omega)).1 (vR (S - 1) (by omega)).2
            (hget_lt _ _ (by simp [BinaryMachine.right]; omega)),
          enc_cell_eval (by omega) (by omega) (uR 0 hS).1 (uR 0 hS).2 vH0 vH1
            (by simpa [BinaryMachine.right] using hget0 c₁.2.2.2),
          enc_cell_eval (by omega) (by omega) uH0 uH1 (vL 0 hS).1 (vL 0 hS).2 (by simp [BinaryMachine.right]),
          fun i hi => enc_cell_eval (by omega) (by omega) (uR (i + 1) (by omega)).1 (uR (i + 1) (by omega)).2
            (vR i (by omega)).1 (vR i (by omega)).2 (hget_tail _ i),
          fun i hi => enc_cell_eval (by omega) (by omega) (uL i (by omega)).1 (uL i (by omega)).2
            (vL (i + 1) (by omega)).1 (vL (i + 1) (by omega)).2 (by simp [BinaryMachine.right])⟩
      · let s0 : BinaryMachine.Symbol := if ins.2 = 3 then none else if ins.2 = 4 then some false else some true
        have hs0 : BinaryMachine.action ins.2 c₁.2 = some (BinaryMachine.write s0 c₁.2) := by
          unfold BinaryMachine.action
          rcases show ins.2 = 3 ∨ ins.2 = 4 ∨ ins.2 = 5 by omega with h3 | h4 | h5 <;> simp [s0, *]
        rw [hs0] at ha; obtain ⟨rfl⟩ := Option.some.inj ha
        have htag : (if ins.2 = 3 then 0 else if ins.2 = 4 then 1 else 2) = tagOfSym s0 := by
          rcases show ins.2 = 3 ∨ ins.2 = 4 ∨ ins.2 = 5 by omega with h3 | h4 | h5 <;> simp [s0, *, tagOfSym]
        simp only [hop1, hop2, ↓reduceIte, FiniteSearch.Formula.eval, Bool.and_eq_true, eval_fAndList,
          List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, htag]
        refine ⟨enc_sym_eval (by omega) vH0 vH1 rfl, fun i hi => ?_⟩; by_cases hiS : i < S
        · exact enc_cell_eval (by omega) (by omega) (uL i hiS).1 (uL i hiS).2 (vL i hiS).1 (vL i hiS).2
            (by simp [BinaryMachine.write])
        · rw [show uOff + Q + 2 + 2 * i = uOff + Q + 2 + 2 * S + 2 * (i - S) by omega,
            show vOff + Q + 2 + 2 * i = vOff + Q + 2 + 2 * S + 2 * (i - S) by omega]
          exact enc_cell_eval (by omega) (by omega) (uR (i - S) (by omega)).1 (uR (i - S) (by omega)).2
            (vR (i - S) (by omega)).1 (vR (i - S) (by omega)).2 (by simp [BinaryMachine.write])
/-! ## Section 2C: `savitchQBF_eval_eq` (Soundness & Completeness of the Savitch QBF Reduction) -/
private def evalQBFAt (P : (Nat → Bool) → Bool) (α : Nat → Bool) (off : Nat) : List Bool → Bool
  | [] => P α
  | true :: qs => evalQBFAt P (Function.update α off false) (off + 1) qs ||
      evalQBFAt P (Function.update α off true) (off + 1) qs
  | false :: qs => evalQBFAt P (Function.update α off false) (off + 1) qs &&
      evalQBFAt P (Function.update α off true) (off + 1) qs
private theorem evalQBFAt_append (P : (Nat → Bool) → Bool) : ∀ (bs₁ bs₂ : List Bool) (α : Nat → Bool) (off : Nat),
    evalQBFAt P α off (bs₁ ++ bs₂) = evalQBFAt (fun γ => evalQBFAt P γ (off + bs₁.length) bs₂) α off bs₁
  | [], _, _, _ => rfl
  | q :: bs₁, bs₂, α, off => by
    have ih0 := evalQBFAt_append P bs₁ bs₂ (Function.update α off false) (off + 1)
    have ih1 := evalQBFAt_append P bs₁ bs₂ (Function.update α off true) (off + 1)
    cases q <;> simp only [List.cons_append, evalQBFAt, List.length_cons,
      show off + 1 + bs₁.length = off + (bs₁.length + 1) by omega] at ih0 ih1 ⊢ <;> rw [ih0, ih1]
private def spliceAt (α₀ : Nat → Bool) (off : Nat) {m : Nat} (β : Fin m → Bool) (i : Nat) : Bool :=
  if i < off then α₀ i else if hm : i - off < m then β ⟨i - off, hm⟩ else α₀ i
private theorem spliceAt_update_extend (α₀ : Nat → Bool) (off : Nat) {m : Nat} (b : Bool) (β : Fin m → Bool) :
    spliceAt (Function.update α₀ off b) (off + 1) β = spliceAt α₀ off (FiniteSearch.extend b β) := by
  funext i; dsimp only [spliceAt]; by_cases hi : i < off
  · simp only [hi, show i < off + 1 by omega, ↓reduceIte, ↓reduceDIte, Function.update, show i ≠ off by omega]
  · by_cases heq : i = off
    · subst heq; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, ↓reduceDIte, Function.update, Nat.sub_self]
      split_ifs with h0 <;> [rfl; exact absurd (Nat.zero_lt_succ m) h0]
    · simp only [hi, show ¬(i < off + 1) by omega, ↓reduceIte]
      have hd : i - off = (i - (off + 1)) + 1 := (by omega)
      split_ifs with hm1 hm2
      · rw [show (⟨i - off, hm2⟩ : Fin (m + 1)) = ⟨(i - (off + 1)) + 1, by omega⟩ from Fin.ext hd]; rfl
      all_goals first | omega | exact Function.update_of_ne heq b α₀
private theorem evalQBFAt_eq_evalQBFPred (Q : (Nat → Bool) → Bool) : ∀ (qs : List Bool) (off : Nat) (α₀ : Nat → Bool),
    evalQBFAt Q α₀ off qs = evalQBFPred qs fun β => Q (spliceAt α₀ off β)
  | [], off, α₀ => by
    dsimp only [evalQBFAt, evalQBFPred]; congr 1; funext i; dsimp only [spliceAt, List.length]
    split_ifs <;> first | rfl | omega
  | q :: qs, off, α₀ => by
    have ih0 := evalQBFAt_eq_evalQBFPred Q qs (off + 1) (Function.update α₀ off false)
    have ih1 := evalQBFAt_eq_evalQBFPred Q qs (off + 1) (Function.update α₀ off true)
    simp only [spliceAt_update_extend] at ih0 ih1; cases q <;> dsimp only [evalQBFAt, evalQBFPred] <;> rw [ih0, ih1]
private theorem evalQBF_eq_evalQBFAt (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    SelfReduciblePSPACE.evalQBF qs f = evalQBFAt (fun α => f.eval fun j => α j.val) (fun _ => false) 0 qs := by
  rw [evalQBF_eq_evalQBFPred, evalQBFAt_eq_evalQBFPred]
  exact evalQBFPred_congr fun β => congrArg f.eval (funext fun j => by simp [spliceAt, j.isLt])
private theorem evalQBFAt_imp_exists : ∀ (tail : List Bool) (P : (Nat → Bool) → Bool) (α : Nat → Bool)
    (off : Nat), evalQBFAt P α off tail = true → ∃ γ : Nat → Bool, (∀ i < off, γ i = α i) ∧ P γ = true
  | [], _, α, _, h => ⟨α, fun _ _ => rfl, h⟩ | true :: ts, P, α, off, h => by
    dsimp only [evalQBFAt] at h; rcases Bool.or_eq_true _ _ |>.mp h with h0 | h1
    · obtain ⟨γ, hg, hp⟩ := evalQBFAt_imp_exists ts P _ (off + 1) h0
      exact ⟨γ, fun i hi => (hg i (by omega)).trans (Function.update_of_ne (by omega) _ _), hp⟩
    · obtain ⟨γ, hg, hp⟩ := evalQBFAt_imp_exists ts P _ (off + 1) h1
      exact ⟨γ, fun i hi => (hg i (by omega)).trans (Function.update_of_ne (by omega) _ _), hp⟩
  | false :: ts, P, α, off, h => by
    dsimp only [evalQBFAt] at h
    obtain ⟨γ, hg, hp⟩ := evalQBFAt_imp_exists ts P _ (off + 1) (Bool.and_eq_true _ _ |>.mp h).1
    exact ⟨γ, fun i hi => (hg i (by omega)).trans (Function.update_of_ne (by omega) _ _), hp⟩
private theorem evalQBFAt_repl_true_iff : ∀ (k : Nat) (P : (Nat → Bool) → Bool) (α : Nat → Bool) (off : Nat),
    evalQBFAt P α off (List.replicate k true) = true ↔
      ∃ w : Nat → Bool, (∀ i, i < off ∨ off + k ≤ i → w i = α i) ∧ P w = true
  | 0, _, α, off => by simp only [List.replicate, evalQBFAt]; exact ⟨fun h => ⟨α, fun _ _ => rfl, h⟩,
      fun ⟨w, hw, hp⟩ => by rwa [show w = α from funext fun i => hw i (Nat.lt_or_ge i off)] at hp⟩
  | k + 1, P, α, off => by
    dsimp only [List.replicate, evalQBFAt]; simp only [Bool.or_eq_true, evalQBFAt_repl_true_iff]; constructor
    · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩) <;> exact ⟨w, fun i hi => by
        rcases hi with h1 | h2 <;> [exact (hw i (Or.inl (by omega))).trans (Function.update_of_ne (by omega) _ _);
          exact (hw i (Or.inr (by omega))).trans (Function.update_of_ne (by omega) _ _)], hp⟩
    · rintro ⟨w, hw, hp⟩
      have mk (b : Bool) (hb : w off = b) :
          ∃ w', (∀ i, i < off + 1 ∨ off + 1 + k ≤ i → w' i = Function.update α off b i) ∧ P w' = true :=
        ⟨w, fun i hi => by
          by_cases ho : i = off; · subst ho; simp [Function.update, hb]
          · exact (hw i (by rcases hi with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
              (Function.update_of_ne ho _ _).symm, hp⟩
      cases hb : w off <;> [exact Or.inl (mk false hb); exact Or.inr (mk true hb)]
private theorem tapeEquiv_trans {c₁ c₂ c₃ : BinaryMachine.Config} (h1 : TapeEquiv c₁ c₂) (h2 : TapeEquiv c₂ c₃) :
    TapeEquiv c₁ c₃ := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
private theorem usesBelow_mono {V k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {f : FiniteSearch.Formula V} (h : UsesBelow k₁ f) :
    UsesBelow k₂ f := by
  induction f with
  | var _ => exact lt_of_lt_of_le h hle | falsum => exact trivial
  | conj _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩ | neg _ ih => exact ih h
private theorem executes_trans {C : Type} {f : C → Option C} : ∀ {a b c : C} {t₁ t₂ : Nat},
    Executes f a t₁ b → Executes f b t₂ c → Executes f a (t₁ + t₂) c
  | _, _, _, 0, _, .refl _, h2 => by simpa using h2
  | _, _, _, _ + 1, _, .next hs h1, h2 => by rw [Nat.succ_add]; exact .next hs (executes_trans h1 h2)
private theorem executes_state_lt {p : BinaryMachine.Program} : ∀ {t : Nat} {c₁ c₂ : BinaryMachine.Config},
    c₁.1 < p.length + 1 → Executes (BinaryMachine.step p) c₁ t c₂ → c₂.1 < p.length + 1
  | 0, _, _, h1, .refl _ => h1
  | _ + 1, c₁, _, _, .next hs hrest => by
    dsimp only [BinaryMachine.step] at hs
    cases hl : BinaryMachine.lookup p c₁.1 c₁.2.2.1 with | none => rw [hl] at hs; cases hs | some _ =>
      rw [hl] at hs; simp only [Option.bind_some] at hs; split_ifs at hs with hins
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs; exact executes_state_lt (Nat.lt_succ_of_lt hins) hrest
private theorem trimNone_replicate_none : ∀ k : Nat, trimNone (List.replicate k none) = []
  | 0 => rfl | k + 1 => by simp [List.replicate_succ, trimNone, trimNone_replicate_none k]
private def BoundedReach (p : BinaryMachine.Program) (S : Nat) (c₁ c₂ : BinaryMachine.Config) (t : Nat) : Prop :=
  Executes (BinaryMachine.step p) c₁ t c₂ ∧
    ∀ k ≤ t, ∀ mid : BinaryMachine.Config, Executes (BinaryMachine.step p) c₁ k mid →
      SpaceBounded S mid ∧ mid.1 < p.length + 1
private theorem fSymEq_eval_sound {V off sTag : Nat} (hi : off + 1 < V) (α : Fin V → Bool)
    (h : (fSymEq V off sTag).eval α = true) : ¬(extNat α off = true ∧ extNat α (off + 1) = true) ∧
      cfgSymOfBits (extNat α off) (extNat α (off + 1)) = symOfTag sTag :=
  have hv : ¬(extNat α off = true ∧ extNat α (off + 1) = true) := by
    have h0 : off < V := (by omega); dsimp only [extNat]; simp only [h0, hi, ↓reduceDIte]
    rcases sTag with _ | _ | _ <;> simp only [fSymEq, FiniteSearch.Formula.eval, Bool.and_eq_true,
      Bool.not_eq_true', eval_fVarSafe_lt h0, eval_fVarSafe_lt hi] at h <;> intro ⟨ha, hb⟩ <;> simp_all
  ⟨hv, (eval_fSymEq hi α hv).mp h⟩
private theorem tail_map_some_getD (x : Word) (i : Nat) : ((x.map some).tail).getD i none = x[i + 1]? := by
  cases x with | nil => simp | cons _ bs =>
    simp only [List.map_cons, List.tail_cons, List.getElem?_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases bs[i]? <;> rfl
private theorem head?_map_some_getD (x : Word) : (x.map some).head?.getD none = x[0]? := by cases x <;> rfl
private theorem fInitCfg_sound {V Q S : Nat} {x : Word} (hQ : 0 < Q) (hx : x.length < S)
    (hV : Q + 2 + 4 * S ≤ V) (α : Fin V → Bool) (h : (fInitCfg V Q S x).eval α = true) :
    ValidCfgPred Q S (extNat α) 0 ∧ TapeEquiv (decCfg Q S (extNat α) 0) (BinaryMachine.initial x) := by
  dsimp only [fInitCfg] at h; rw [eval_fAndList] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨hq, hh, hL, hR⟩; rw [eval_fAndList] at hq hL hR
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hq hL hR
  have hqu : ∀ q' < Q, extNat α (0 + q') = decide (q' = 0) := fun q' hq' => by
    have h1 := hq q' hq'; by_cases h0 : q' = 0
    · subst h0; simp only [↓reduceIte, eval_fVarSafe_lt (by omega : 0 < V)] at h1
      simpa [extNat, show 0 < V by omega] using h1
    · simp only [h0, ↓reduceIte, FiniteSearch.Formula.eval, Bool.not_eq_true',
        eval_fVarSafe_lt (by omega : q' < V)] at h1; simp [extNat, show q' < V by omega, h0, h1]
  have hh' := fSymEq_eval_sound (by omega : Q + 1 < V) α hh
  have hL' : ∀ i < S, _ := fun i hi => fSymEq_eval_sound (by omega : Q + 2 + 2 * i + 1 < V) α (hL i hi)
  have hR' : ∀ i < S, ¬(extNat α (Q + 2 + 2 * S + 2 * i) = true ∧ extNat α (Q + 2 + 2 * S + 2 * i + 1) = true) ∧
      cfgSymOfBits (extNat α (Q + 2 + 2 * S + 2 * i)) (extNat α (Q + 2 + 2 * S + 2 * i + 1)) = x[i + 1]? := fun i hi =>
    have hs := fSymEq_eval_sound (by omega) α (hR i hi)
    ⟨hs.1, hs.2.trans (by cases x[i + 1]? with | none => rfl | some b => cases b <;> rfl)⟩
  refine ⟨⟨⟨0, hQ, hqu⟩, fun i hi => ?_⟩, cfgStateIdx_unique hQ hqu, ?_, ?_, ?_⟩
  · simp only [Nat.zero_add]; by_cases hi0 : i = 0; · subst hi0; simpa using hh'.1
    by_cases hiS : i ≤ S
    · rw [show Q + 2 * i = Q + 2 + 2 * (i - 1) by omega]; exact (hL' (i - 1) (by omega)).1
    · rw [show Q + 2 * i = Q + 2 + 2 * S + 2 * (i - 1 - S) by omega]; exact (hR' (i - 1 - S) (by omega)).1
  · dsimp only [decCfg, BinaryMachine.initial]
    rw [show decSymSeq S (extNat α) (0 + Q + 2) = List.replicate S none from List.ext_getElem (by simp [decSymSeq])
      fun i hi _ => by
        simp only [decSymSeq, List.getElem_map, List.getElem_range, List.getElem_replicate, Nat.zero_add]
        exact (hL' i (by simpa [decSymSeq] using hi)).2, trimNone_replicate_none S]; rfl
  · dsimp only [decCfg, BinaryMachine.initial]; rw [Nat.zero_add, hh'.2, head?_map_some_getD]
    cases x[0]? with | none => rfl | some b => cases b <;> rfl
  · dsimp only [decCfg, BinaryMachine.initial]
    rw [show decSymSeq S (extNat α) (0 + Q + 2 + 2 * S) = (List.range S).map fun i => ((x.map some).tail).getD i none
      from List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi; rw [Nat.zero_add, tail_map_some_getD]; exact (hR' i hi).2]
    exact trimNone_map_getD _ S (by simp; omega)
private theorem fInitCfg_complete {V Q S : Nat} {x : Word} (hV : Q + 2 + 4 * S ≤ V) (α : Fin V → Bool)
    (hα : ∀ k < Q + 2 + 4 * S, extNat α k = encCfgBit Q S (BinaryMachine.initial x) k) :
    (fInitCfg V Q S x).eval α = true := by
  dsimp only [fInitCfg]; rw [eval_fAndList]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> try (rw [eval_fAndList]; simp only [List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂])
  · intro q hq; have h1 := hα q (by omega); rw [encCfgBit_q _ hq] at h1; by_cases h0 : q = 0
    · subst h0; simp only [↓reduceIte, eval_fVarSafe_lt (by omega : 0 < V)]
      simpa [extNat, show 0 < V by omega, BinaryMachine.initial] using h1
    · simp only [h0, ↓reduceIte, FiniteSearch.Formula.eval, Bool.not_eq_true', eval_fVarSafe_lt (by omega : q < V)]
      simpa [extNat, show q < V by omega, BinaryMachine.initial, h0] using h1
  · refine enc_sym_eval (by omega) ((hα Q (by omega)).trans (encCfgBit_h (Q := Q) (S := S) _).1)
      ((hα (Q + 1) (by omega)).trans (encCfgBit_h (Q := Q) (S := S) _).2) ?_
    rw [BinaryMachine.initial, head?_map_some_getD]
  · intro i hi; exact enc_sym_eval (by omega)
      ((hα (Q + 2 + 2 * i) (by omega)).trans (encCfgBit_L (Q := Q) (S := S) _ hi).1)
      ((hα (Q + 2 + 2 * i + 1) (by omega)).trans (encCfgBit_L (Q := Q) (S := S) _ hi).2)
      (by simp [BinaryMachine.initial]; rfl)
  · intro i hi; refine enc_sym_eval (by omega)
      ((hα (Q + 2 + 2 * S + 2 * i) (by omega)).trans (encCfgBit_R (Q := Q) (S := S) _ hi).1)
      ((hα (Q + 2 + 2 * S + 2 * i + 1) (by omega)).trans (encCfgBit_R (Q := Q) (S := S) _ hi).2) ?_
    simp only [BinaryMachine.initial, tail_map_some_getD]
private theorem fAcceptCfg_sound {p : BinaryMachine.Program} {V S vOff : Nat}
    (hv : vOff + (p.length + 1 + 2 + 4 * S) ≤ V) (α : Fin V → Bool)
    (hvv : ValidCfgPred (p.length + 1) S (extNat α) vOff) (ha : (fAcceptCfg p V S vOff).eval α = true) :
    BinaryMachine.haltOutput p (decCfg (p.length + 1) S (extNat α) vOff) = some true := by
  simp only [fAcceptCfg, FiniteSearch.Formula.eval, Bool.and_eq_true] at ha; rcases ha with ⟨hor, hsym⟩
  rw [eval_fOrList] at hor; rcases hor with ⟨_, hf, hfe⟩; rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
  simp only [haltingStates, List.mem_filter, List.mem_range] at hq; rcases hq with ⟨_, hlook⟩
  cases hl : BinaryMachine.lookup p q (some true) with | none => simp [hl] at hlook | some _ =>
    simp only [hl, decide_eq_true_eq] at hlook; rw [eval_fVarSafe_lt (by omega)] at hfe
    obtain ⟨qv, hqv_lt, hqv_un⟩ := hvv.1; have hqv : qv = q := Eq.symm (decide_eq_true_eq.mp
      (by simpa [extNat, show vOff + q < V by omega, hfe] using (hqv_un q (by omega)).symm))
    dsimp only [BinaryMachine.haltOutput, decCfg]; rw [show (cfgStateIdx (p.length + 1) (extNat α) vOff) = q from
        cfgStateIdx_unique (hqv ▸ hqv_lt) (hqv ▸ hqv_un),
      (eval_fSymEq (by omega) α (by simpa only [Nat.mul_zero, Nat.add_zero] using hvv.2 0 (by omega))).mp hsym,
      show symOfTag 2 = some true from rfl, hl, Option.bind_some]; simp [hlook]
private theorem fAcceptCfg_complete {p : BinaryMachine.Program} {V S vOff : Nat}
    (hv : vOff + (p.length + 1 + 2 + 4 * S) ≤ V) (α : Fin V → Bool) {fin : BinaryMachine.Config}
    (hfin : BinaryMachine.haltOutput p fin = some true)
    (hα : ∀ k < p.length + 1 + 2 + 4 * S, extNat α (vOff + k) = encCfgBit (p.length + 1) S fin k) :
    (fAcceptCfg p V S vOff).eval α = true := by
  dsimp only [BinaryMachine.haltOutput] at hfin; cases hl : BinaryMachine.lookup p fin.1 fin.2.2.1 with
  | none => simp [hl] at hfin | some _ =>
    simp only [hl, Option.bind_some] at hfin; split_ifs at hfin with hins
    have hs : fin.2.2.1 = some true := hfin; rw [hs] at hl
    have hq_lt : fin.1 < p.length := by unfold BinaryMachine.lookup at hl; cases hp : p[fin.1]? with
      | none => simp [hp] at hl | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
    simp only [fAcceptCfg, FiniteSearch.Formula.eval, Bool.and_eq_true]; rw [eval_fOrList]
    refine ⟨⟨fVarSafe V (vOff + fin.1), List.mem_map.mpr ⟨fin.1, by
      simp only [haltingStates, List.mem_filter, List.mem_range, hl, hins, decide_true, hq_lt, and_self], rfl⟩, ?_⟩, ?_⟩
    · rw [eval_fVarSafe_lt (by omega)]; simpa [extNat, show vOff + fin.1 < V by omega,
        encCfgBit_q fin (by omega : fin.1 < p.length + 1)] using hα fin.1 (by omega)
    · have h0 := (hα (p.length + 1) (by omega)).trans (encCfgBit_h (Q := p.length + 1) (S := S) fin).1
      have h1 := (hα (p.length + 1 + 1) (by omega)).trans (encCfgBit_h (Q := p.length + 1) (S := S) fin).2
      rw [← Nat.add_assoc vOff (p.length + 1) 1] at h1; exact enc_sym_eval (by omega) h0 h1 (by rw [hs])
private theorem validCfg_copy {Q S : Nat} {α β : Nat → Bool} {off₁ off₂ : Nat}
    (hv : ValidCfgPred Q S α off₂) (he : ∀ k < Q + 2 + 4 * S, β (off₁ + k) = α (off₂ + k)) :
    ValidCfgPred Q S β off₁ :=
  ⟨let ⟨q, hq1, hq2⟩ := hv.1; ⟨q, hq1, fun q' hq' => (he q' (by omega)).trans (hq2 q' hq')⟩, fun i hi => by
    rw [show off₁ + Q + 2 * i = off₁ + (Q + 2 * i) by omega,
      show off₁ + (Q + 2 * i) + 1 = off₁ + (Q + 2 * i + 1) by omega, he _ (by omega), he _ (by omega)]
    simpa only [← Nat.add_assoc] using hv.2 i hi⟩
private theorem validCfg_of_extNat {Q S V off : Nat} {α : Nat → Bool} (hoff : off + (Q + 2 + 4 * S) ≤ V)
    (hv : ValidCfgPred Q S α off) : ValidCfgPred Q S (extNat (fun j : Fin V => α j.val)) off :=
  validCfg_copy hv fun k hk => by simp [extNat, show off + k < V by omega]
private theorem savitch_sound (p : BinaryMachine.Program) (cS dS tC : Nat) (x : Word) :
    let Q := p.length + 1; let S := cS * (x.length + 1) ^ dS + x.length + 1
    let D := tC * S; let Wcfg := Q + 2 + 4 * S; let f := (savitchQBF p cS dS tC x).2
    ∀ (r s : Nat) (α : Nat → Bool), s + r = D →
      evalQBFAt (fun γ => f.eval fun j => γ j.val) α (savitchVars s Wcfg) (savitchTail Wcfg r) = true →
      ValidCfgPred Q S α (roundPair Wcfg s).1 → ValidCfgPred Q S α (roundPair Wcfg s).2 →
      (fInitCfg (savitchPrefix Wcfg D).length Q S x).eval (fun j => α j.val) = true →
      (fAcceptCfg p (savitchPrefix Wcfg D).length S Wcfg).eval (fun j => α j.val) = true →
      ∃ t mid, Executes (BinaryMachine.step p) (decCfg Q S α (roundPair Wcfg s).1) t mid ∧
        TapeEquiv mid (decCfg Q S α (roundPair Wcfg s).2) := by
  intro Q S D Wcfg f r; let V := (savitchPrefix Wcfg D).length; have hS : 0 < S := (by dsimp [S]; omega)
  have hdec_ext : ∀ (α : Nat → Bool) (u : Nat), u + Wcfg ≤ V → decCfg Q S (extNat (fun j : Fin V => α j.val)) u =
      decCfg Q S α u := fun α u hu => decCfg_ext_congr fun k hk => by simp [extNat, show u + k < V by omega]
  induction r with
  | zero =>
    intro s α hsr hq hvu _ _ _; have hsD : s = D := (by omega); subst hsD
    dsimp only [f, savitchQBF] at hq; rw [show savitchTail Wcfg 0 = [] from rfl] at hq
    dsimp only [evalQBFAt] at hq; rw [eval_fAndList] at hq
    have hbr := hq (fBaseReach p V S (roundPair Wcfg D).1 (roundPair Wcfg D).2) (by dsimp only [V, Q, S, D, Wcfg]; simp)
    have ⟨hbu, hbv, _⟩ := roundPair_bound (Wcfg := Wcfg) (s := D); rw [← savitchPrefix_length Wcfg D] at hbu hbv
    dsimp only [fBaseReach] at hbr; rw [eval_fDisj, Bool.or_eq_true] at hbr; rcases hbr with heq | hrules
    · have hceq := (eval_fCfgEq hbu hbv _).mp heq; refine ⟨0, decCfg Q S α (roundPair Wcfg D).1, .refl _, ?_⟩
      rw [decCfg_ext_congr (uOff := (roundPair Wcfg D).1) (vOff := (roundPair Wcfg D).2) fun k hk => by
        have h1 := hceq k hk
        simp only [extNat, show (roundPair Wcfg D).1 + k < (savitchPrefix Wcfg D).length by omega,
          show (roundPair Wcfg D).2 + k < (savitchPrefix Wcfg D).length by omega, ↓reduceDIte] at h1
        exact h1]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [eval_fOrList] at hrules; rcases hrules with ⟨g, hg, hge⟩; rcases List.mem_map.mp hg with ⟨rule, hr_mem, rfl⟩
      obtain ⟨c', hc', hteq⟩ := fRuleForm_sound hS hbu hbv _ (validCfg_of_extNat hbu hvu) hr_mem hge
      dsimp only [Q] at hdec_ext; rw [hdec_ext α _ (by exact hbu)] at hc'; rw [hdec_ext α _ (by exact hbv)] at hteq
      exact ⟨1, c', .next hc' (.refl _), hteq⟩
  | succ r ih =>
    intro s α hsr hq hvu hvv hinit hacc
    rw [savitchTail_succ, evalQBFAt_append] at hq; dsimp only [savitchRoundPrefix] at hq
    rw [List.append_assoc, evalQBFAt_append] at hq; dsimp only [List.cons_append, List.nil_append] at hq
    obtain ⟨α₁, hα₁_out, hq₁⟩ := (evalQBFAt_repl_true_iff Wcfg _ α (savitchVars s Wcfg)).mp hq
    rw [List.length_replicate] at hq₁; dsimp only [evalQBFAt] at hq₁
    rcases Bool.and_eq_true _ _ |>.mp hq₁ with ⟨hqF, hqT⟩; have hsv_lt : savitchVars (s + 1) Wcfg ≤ V := by
      dsimp only [V]; rw [savitchPrefix_length]; dsimp [savitchVars]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have hmOff_le : savitchVars s Wcfg + Wcfg ≤ V := by dsimp [savitchVars] at hsv_lt ⊢; nlinarith
    have hsv_step : savitchVars (s + 1) Wcfg = savitchVars s Wcfg + Wcfg + 1 + 2 * Wcfg := by
      dsimp [savitchVars]; ring
    have hsv_le2 : savitchVars s Wcfg + Wcfg + 1 + 2 * Wcfg ≤ V := hsv_step ▸ hsv_lt
    have hsv_rep : savitchVars s Wcfg + (List.replicate Wcfg true ++ false :: List.replicate (2 * Wcfg) true).length =
        savitchVars (s + 1) Wcfg := by
      rw [List.length_append, List.length_cons, List.length_replicate, List.length_replicate]
      dsimp [savitchVars]; ring
    rw [hsv_rep] at hqF hqT
    have hstep (selVal : Bool) (hqB : evalQBFAt (fun γ => evalQBFAt (fun γ => f.eval fun j => γ j.val) γ
          (savitchVars (s + 1) Wcfg) (savitchTail Wcfg r))
        (Function.update α₁ (savitchVars s Wcfg + Wcfg) selVal)
        (savitchVars s Wcfg + Wcfg + 1) (List.replicate (2 * Wcfg) true) = true) :
        ∃ α' : Nat → Bool, (∀ i < savitchVars s Wcfg, α' i = α i) ∧
          evalQBFAt (fun γ => f.eval fun j => γ j.val) α' (savitchVars (s + 1) Wcfg) (savitchTail Wcfg r) = true ∧
          ValidCfgPred Q S α' (roundPair Wcfg (s + 1)).1 ∧ ValidCfgPred Q S α' (roundPair Wcfg (s + 1)).2 ∧
          (if selVal then decCfg Q S α' (roundPair Wcfg (s + 1)).1 = decCfg Q S α₁ (savitchVars s Wcfg) ∧
              decCfg Q S α' (roundPair Wcfg (s + 1)).2 = decCfg Q S α (roundPair Wcfg s).2
            else decCfg Q S α' (roundPair Wcfg (s + 1)).1 = decCfg Q S α (roundPair Wcfg s).1 ∧
              decCfg Q S α' (roundPair Wcfg (s + 1)).2 = decCfg Q S α₁ (savitchVars s Wcfg)) := by
      rw [← show (savitchVars s Wcfg + Wcfg + 1) + (List.replicate (2 * Wcfg) true).length =
        savitchVars (s + 1) Wcfg by rw [List.length_replicate]; exact hsv_step.symm] at hqB
      obtain ⟨α', hα'_out, hq_tail⟩ := (evalQBFAt_repl_true_iff (2 * Wcfg) _ _ _).mp hqB
      rw [List.length_replicate, ← hsv_step] at hq_tail
      have hα'1 : ∀ i < savitchVars s Wcfg + Wcfg, α' i = α₁ i :=
        fun i hi => by rw [hα'_out i (Or.inl (by omega)), Function.update_of_ne (by omega)]
      have hα'α : ∀ i < savitchVars s Wcfg, α' i = α i := fun i hi => (hα'1 i (by omega)).trans (hα₁_out i (Or.inl hi))
      have hsel' : α' (savitchVars s Wcfg + Wcfg) = selVal := by
        rw [hα'_out _ (Or.inl (by omega))]; simp [Function.update]
      obtain ⟨γ, hγ_ag, hfγ⟩ := evalQBFAt_imp_exists _ _ _ _ hq_tail
      dsimp only [f, savitchQBF] at hfγ; rw [eval_fAndList] at hfγ
      have hmuxAll := hfγ (fAndList ((List.range D).map (fMuxRound V Q S))) (by dsimp only [V, Q, S, D, Wcfg]; simp)
      rw [eval_fAndList] at hmuxAll
      have hmux : (fMuxRound V Q S s).eval (fun j => α' j.val) = true :=
        (formula_usesBelow_congr (V := V) (k := savitchVars (s + 1) Wcfg) (α := fun j => α' j.val)
          (β := fun j => γ j.val) (fun i _ hi => (hγ_ag i hi).symm)
          (usesBelow_fMuxRound (V := V) (Q := Q) (S := S) (s := s))).trans
          (hmuxAll (fMuxRound V Q S s) (List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩))
      dsimp only [fMuxRound] at hmux; rw [eval_fAndList] at hmux
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmux
      rcases hmux with ⟨hmv, hnf, htf⟩
      have hV1 : ValidCfgPred Q S α₁ (savitchVars s Wcfg) := validCfg_copy ((eval_fValidCfg hmOff_le _).mp hmv)
        fun k hk => by simp [extNat, show savitchVars s Wcfg + k < V by omega,
          (hα'1 (savitchVars s Wcfg + k) (by omega)).symm]
      have hu'v' : roundPair Wcfg (s + 1) =
          (savitchVars s Wcfg + Wcfg + 1, savitchVars s Wcfg + Wcfg + 1 + Wcfg) := by dsimp [roundPair, savitchVars]
      have hselV : (fVarSafe V (savitchVars s Wcfg + Wcfg)).eval (fun j => α' j.val) = selVal := by
        rw [eval_fVarSafe_lt (by omega)]; exact hsel'
      have ⟨hb'1, hb'2, _⟩ := roundPair_bound (Wcfg := Wcfg) (s := s)
      have mkOut uT vT β₁ β₂ (hvu' : ValidCfgPred Q S β₁ uT) (hvv' : ValidCfgPred Q S β₂ vT)
          (h1 : (fCfgEq V Wcfg (savitchVars s Wcfg + Wcfg + 1) uT).eval (fun j => α' j.val) = true)
          (h2 : (fCfgEq V Wcfg (savitchVars s Wcfg + Wcfg + 1 + Wcfg) vT).eval (fun j => α' j.val) = true)
          (huT : uT + Wcfg ≤ V) (hvT : vT + Wcfg ≤ V)
          (hb1 : ∀ k < Wcfg, α' (uT + k) = β₁ (uT + k)) (hb2 : ∀ k < Wcfg, α' (vT + k) = β₂ (vT + k)) :
          ValidCfgPred Q S α' (roundPair Wcfg (s + 1)).1 ∧ ValidCfgPred Q S α' (roundPair Wcfg (s + 1)).2 ∧
            decCfg Q S α' (roundPair Wcfg (s + 1)).1 = decCfg Q S β₁ uT ∧
            decCfg Q S α' (roundPair Wcfg (s + 1)).2 = decCfg Q S β₂ vT := by
        have e1 : ∀ k < Wcfg, α' (savitchVars s Wcfg + Wcfg + 1 + k) = β₁ (uT + k) := fun k hk => by
          simpa [extNat, show savitchVars s Wcfg + Wcfg + 1 + k < V by omega, show uT + k < V by omega, hb1 k hk] using
            (eval_fCfgEq (by omega) huT _).mp h1 k hk
        have e2 : ∀ k < Wcfg, α' (savitchVars s Wcfg + Wcfg + 1 + Wcfg + k) = β₂ (vT + k) := fun k hk => by
          simpa [extNat, show savitchVars s Wcfg + Wcfg + 1 + Wcfg + k < V by omega, show vT + k < V by omega,
            hb2 k hk] using (eval_fCfgEq (by omega) hvT _).mp h2 k hk
        rw [hu'v']; exact ⟨validCfg_copy hvu' e1, validCfg_copy hvv' e2, decCfg_ext_congr e1, decCfg_ext_congr e2⟩
      have hselV' : (fVarSafe V (2 * (Q + 2 + 4 * S) + s * (3 * (Q + 2 + 4 * S) + 1) +
          (Q + 2 + 4 * S))).eval (fun j => α' j.val) = selVal := hselV
      cases selVal
      · simp only [eval_fImpl, FiniteSearch.Formula.eval, hselV', Bool.not_false, Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at hnf
        obtain ⟨va, vb, da, db⟩ := mkOut _ _ α α₁ hvu hV1 hnf.1 hnf.2 (le_trans hb'1 (by omega))
          hmOff_le (fun _ hk => hα'α _ (by omega)) (fun _ hk => hα'1 _ (by omega))
        exact ⟨α', hα'α, hq_tail, va, vb, by simp [da, db]⟩
      · simp only [eval_fImpl, FiniteSearch.Formula.eval, hselV', Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at htf
        obtain ⟨va, vb, da, db⟩ := mkOut _ _ α₁ α hV1 hvv htf.1 htf.2 hmOff_le (le_trans hb'2 (by omega))
          (fun _ hk => hα'1 _ (by omega)) (fun _ hk => hα'α _ (by omega))
        exact ⟨α', hα'α, hq_tail, va, vb, by simp [da, db]⟩
    obtain ⟨αF, hαF, htailF, hvFu, hvFv, hFeq⟩ := hstep false hqF
    obtain ⟨αT, hαT, htailT, hvTu, hvTv, hTeq⟩ := hstep true hqT
    simp only [Bool.false_eq_true, ↓reduceIte] at hFeq hTeq
    have hf0 {β : Nat → Bool} (hβ : ∀ i < savitchVars s Wcfg, β i = α i) :
        (fInitCfg V Q S x).eval (fun j => β j.val) = true ∧
        (fAcceptCfg p V S Wcfg).eval (fun j => β j.val) = true :=
      have hb0 : 2 * Wcfg ≤ savitchVars s Wcfg := by dsimp [savitchVars]; omega
      ⟨(formula_usesBelow_congr (V := V) (k := savitchVars s Wcfg) (α := fun j => β j.val)
        (β := fun j => α j.val) (fun i _ hi => hβ i hi)
        (usesBelow_mono (by dsimp [Wcfg] at hb0 ⊢; omega) (usesBelow_fInitCfg (V := V) (Q := Q) (S := S) x))).trans
          hinit,
       (formula_usesBelow_congr (V := V) (k := savitchVars s Wcfg) (α := fun j => β j.val)
        (β := fun j => α j.val) (fun i _ hi => hβ i hi)
        (usesBelow_mono (by dsimp [Wcfg, Q] at hb0 ⊢; omega)
          (usesBelow_fAcceptCfg (p := p) (V := V) (S := S) (vOff := Wcfg)))).trans hacc⟩
    obtain ⟨t1, m1, hex1, hte1⟩ := ih (s + 1) αF (by omega) htailF hvFu hvFv (hf0 hαF).1 (hf0 hαF).2
    obtain ⟨t2, m2, hex2, hte2⟩ := ih (s + 1) αT (by omega) htailT hvTu hvTv (hf0 hαT).1 (hf0 hαT).2
    rw [hFeq.1] at hex1; rw [hFeq.2] at hte1; rw [hTeq.1] at hex2; rw [hTeq.2] at hte2
    obtain ⟨m2', hex2', hte2'⟩ := executes_tapeEquiv (tapeEquiv_symm hte1) hex2
    exact ⟨t1 + t2, m2', executes_trans hex1 hex2', tapeEquiv_trans (tapeEquiv_symm hte2') hte2⟩
private theorem savitch_complete_aux {p : BinaryMachine.Program} {cS dS tC : Nat} {x : Word} (r s : Nat) :
    let Q := p.length + 1; let S := cS * (x.length + 1) ^ dS + x.length + 1
    let D := tC * S; let Wcfg := Q + 2 + 4 * S; let V := (savitchPrefix Wcfg D).length
    let f := (savitchQBF p cS dS tC x).2
    s + r = D → ∀ (α : Nat → Bool) (u v : BinaryMachine.Config),
      (∀ k < Wcfg, α ((roundPair Wcfg s).1 + k) = encCfgBit Q S u k) →
      (∀ k < Wcfg, α ((roundPair Wcfg s).2 + k) = encCfgBit Q S v k) →
      u.1 < Q → v.1 < Q → SpaceBounded S u → SpaceBounded S v → (∃ t ≤ 2 ^ r, BoundedReach p S u v t) →
      (fInitCfg V Q S x).eval (fun j => α j.val) = true → (fValidCfg V Q S Wcfg).eval (fun j => α j.val) = true →
      (fAcceptCfg p V S Wcfg).eval (fun j => α j.val) = true →
      (∀ s' < s, (fMuxRound V Q S s').eval (fun j => α j.val) = true) →
      evalQBFAt (fun γ => f.eval fun j => γ j.val) α (savitchVars s Wcfg) (savitchTail Wcfg r) = true := by
  intro Q S D Wcfg V f; have hS : 0 < S := (by dsimp [S]; omega); induction r generalizing s with
  | zero =>
    intro hsr α u v hbu hbv huq hvq hus hvs ⟨t, ht, hex, _⟩ hinit hvc hacc hmux
    have hsD : s = D := (by omega); subst hsD
    dsimp only [f, savitchQBF]; rw [show savitchTail Wcfg 0 = [] from rfl]; dsimp only [evalQBFAt]; rw [eval_fAndList]
    have hm1 : ∀ g ∈ ((List.range D).map (fMuxRound V Q S)), g.eval (fun j => α j.val) = true :=
      fun _ hg => by rcases List.mem_map.mp hg with ⟨s', hs', rfl⟩; exact hmux s' (List.mem_range.mp hs')
    have hbr : (fBaseReach p V S (roundPair Wcfg D).1 (roundPair Wcfg D).2).eval (fun j => α j.val) = true := by
      have ⟨hbd1, hbd2, _⟩ := roundPair_bound (Wcfg := Wcfg) (s := D); rw [← savitchPrefix_length Wcfg D] at hbd1 hbd2
      change (roundPair Wcfg D).1 + Wcfg ≤ V at hbd1; change (roundPair Wcfg D).2 + Wcfg ≤ V at hbd2
      dsimp only [fBaseReach]; rw [eval_fDisj, Bool.or_eq_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht : t ≤ 1) with rfl | rfl
      · cases hex; refine Or.inl ((eval_fCfgEq hbd1 hbd2 _).mpr fun k hk => ?_)
        have hk1 : (roundPair Wcfg D).1 + k < V := by dsimp only [V] at hbd1 ⊢; omega
        have hk2 : (roundPair Wcfg D).2 + k < V := by dsimp only [V] at hbd2 ⊢; omega
        simp only [extNat, hk1, hk2, ↓reduceDIte, hbu k hk, hbv k hk]
      · cases hex with
        | next hs hex' =>
          cases hex'; refine Or.inr ?_; rw [eval_fOrList]
          obtain ⟨rule, hrm, hev⟩ := fRuleForm_complete hS hbd1 hbd2 (fun j => α j.val)
            (fun k hk => by simp only [extNat, show (roundPair Wcfg D).1 + k < V by omega, ↓reduceDIte]; exact hbu k hk)
            (fun k hk => by simp only [extNat, show (roundPair Wcfg D).2 + k < V by omega, ↓reduceDIte]; exact hbv k hk)
            hus hvs hs
          exact ⟨_, List.mem_map.mpr ⟨rule, hrm, rfl⟩, hev⟩
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl; exacts [hinit, hvc, hacc, (eval_fAndList _ _).mpr hm1, hbr]
  | succ r ih =>
    intro hsr α u v hbu hbv huq hvq hus hvs ⟨t, ht, hex, hmid⟩ hinit hvc hacc hmux
    rw [savitchTail_succ, evalQBFAt_append]; dsimp only [savitchRoundPrefix]
    rw [List.append_assoc, evalQBFAt_append]; dsimp only [List.cons_append, List.nil_append]
    let t₁ := min t (2 ^ r); let t₂ := t - t₁; have ht1 : t₁ ≤ 2 ^ r := Nat.min_le_right _ _
    have ht2 : t₂ ≤ 2 ^ r := by rw [Nat.pow_succ] at ht; dsimp [t₁, t₂]; omega
    rw [show t = t₁ + t₂ by dsimp [t₁, t₂]; omega] at hex; obtain ⟨m, hm1, hm2⟩ := executes_add_split hex
    have hms := hmid t₁ (by omega) m hm1
    have hbr1 : BoundedReach p S u m t₁ := ⟨hm1, fun k hk mid hmk => hmid k (by omega) mid hmk⟩
    have hbr2 : BoundedReach p S m v t₂ :=
      ⟨hm2, fun k hk mid hmk => hmid (t₁ + k) (by omega) mid (executes_trans hm1 hmk)⟩
    let mOff := savitchVars s Wcfg; let α₁ : Nat → Bool := fun i =>
      if i < mOff then α i else if i < mOff + Wcfg then encCfgBit Q S m (i - mOff) else α i
    refine (evalQBFAt_repl_true_iff Wcfg _ α mOff).mpr ⟨α₁, fun i hi => by rcases hi with h1 | h2 <;> simp [α₁, *], ?_⟩
    rw [List.length_replicate]; dsimp only [evalQBFAt]; rw [Bool.and_eq_true]
    rw [List.length_append, List.length_cons, List.length_replicate, List.length_replicate,
      show mOff + (Wcfg + (2 * Wcfg + 1)) = savitchVars (s + 1) Wcfg by dsimp [mOff, savitchVars]; ring]
    have hsv_lt : savitchVars (s + 1) Wcfg ≤ V := by
      dsimp only [V]; rw [savitchPrefix_length]; dsimp [savitchVars]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have hsv_step : savitchVars (s + 1) Wcfg = mOff + Wcfg + 1 + Wcfg + Wcfg := by dsimp [mOff, savitchVars]; ring
    have mkBranch (selVal : Bool) : evalQBFAt (fun γ => evalQBFAt (fun γ => f.eval fun j => γ j.val) γ
          (savitchVars (s + 1) Wcfg) (savitchTail Wcfg r))
        (Function.update α₁ (mOff + Wcfg) selVal) (mOff + Wcfg + 1) (List.replicate (2 * Wcfg) true) = true := by
      rw [← show (mOff + Wcfg + 1) + (List.replicate (2 * Wcfg) true).length = savitchVars (s + 1) Wcfg by
        rw [List.length_replicate]; dsimp [mOff, savitchVars]; ring]
      refine (evalQBFAt_repl_true_iff (2 * Wcfg) _ _ _).mpr ?_; let u' := mOff + Wcfg + 1; let v' := u' + Wcfg
      let cA := if selVal then m else u; let cB := if selVal then v else m
      let w : Nat → Bool := fun i => if i < u' then Function.update α₁ (mOff + Wcfg) selVal i
        else if i < v' then encCfgBit Q S cA (i - u') else if i < savitchVars (s + 1) Wcfg then
          encCfgBit Q S cB (i - v') else Function.update α₁ (mOff + Wcfg) selVal i
      refine ⟨w, fun i hi => ?_, ?_⟩
      · rcases hi with h1 | h2
        · dsimp only [w, u']; simp only [h1, ↓reduceIte]
        · have h2' : v' ≤ i := by dsimp [u', v', savitchVars, mOff] at h2 ⊢; omega
          simp [w, show ¬(i < u') by dsimp [u', mOff] at h2 ⊢; omega, show ¬(i < v') by omega,
            show ¬(i < savitchVars (s + 1) Wcfg) by omega]
      · rw [List.length_replicate, show mOff + Wcfg + 1 + 2 * Wcfg = savitchVars (s + 1) Wcfg by
          dsimp [mOff, savitchVars]; ring]
        have hw_ag_α : ∀ i < mOff, w i = α i := fun i hi => by
          simp [w, show i < u' by omega, Function.update_of_ne (by omega : i ≠ mOff + Wcfg), α₁, hi]
        have hw_m : ∀ k < Wcfg, w (mOff + k) = encCfgBit Q S m k := fun k hk => by
          simp [w, show mOff + k < u' by omega, Function.update_of_ne (by omega : mOff + k ≠ mOff + Wcfg),
            α₁, show ¬(mOff + k < mOff) by omega, hk]
        have hwu' : ∀ k < Wcfg, w (u' + k) = encCfgBit Q S cA k :=
          fun k _ => by simp [w, show ¬(u' + k < u') by omega, show u' + k < v' by dsimp [v']; omega]
        have hwv' : ∀ k < Wcfg, w (v' + k) = encCfgBit Q S cB k := fun k hk => by
          have hsv_eq : savitchVars (s + 1) Wcfg = v' + Wcfg := by dsimp [u', v', mOff, savitchVars]; ring
          simp [w, show ¬(v' + k < u') by dsimp [u'] at *; omega, show ¬(v' + k < v') by omega, hsv_eq, hk]
        have hpair : roundPair Wcfg (s + 1) = (u', v') := by dsimp [roundPair, savitchVars, u', v', mOff]
        have ⟨hrb1, hrb2, _⟩ := roundPair_bound (Wcfg := Wcfg) (s := s)
        have hCon := fun {g : FiniteSearch.Formula V} (hu : UsesBelow mOff g) (hg : g.eval (fun j => α j.val) = true) =>
          (formula_usesBelow_congr (V := V) (k := mOff) (α := fun j => w j.val) (β := fun j => α j.val)
            (fun i _ hi => hw_ag_α i hi) hu).trans hg
        have hb0 : 2 * Wcfg ≤ mOff := (by dsimp [mOff, savitchVars]; omega)
        have hmux_lt : ∀ s' < s, (fMuxRound V Q S s').eval (fun j => w j.val) = true := fun s' hs' =>
          have hml : savitchVars (s' + 1) Wcfg ≤ mOff := by
            dsimp [mOff, savitchVars]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs') _
          hCon (usesBelow_mono hml usesBelow_fMuxRound) (hmux s' hs')
        have hmux_s : (fMuxRound V Q S s).eval (fun j => w j.val) = true := by
          dsimp only [fMuxRound]; rw [eval_fAndList]
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          have hmValid : (fValidCfg V Q S mOff).eval (fun j => w j.val) = true := (eval_fValidCfg (by omega) _).mpr
            (validCfg_copy (encCfgBit_valid hms.2) fun k hk => by simp [extNat, show mOff + k < V by omega, hw_m k hk])
          have hselV : (fVarSafe V (mOff + Wcfg)).eval (fun j => w j.val) = selVal := by
            rw [eval_fVarSafe_lt (by omega)]; simp [w, show mOff + Wcfg < u' by omega, Function.update]
          have hce (src dst : Nat) (hsd : src + Wcfg ≤ V) (hdv : dst + Wcfg ≤ V)
              (h : ∀ k < Wcfg, w (src + k) = w (dst + k)) :
              (fCfgEq V (Q + 2 + 4 * S) src dst).eval (fun j => w j.val) = true := (eval_fCfgEq hsd hdv _).mpr
            fun k hk => by simp [extNat, show src + k < V by omega, show dst + k < V by omega, h k hk]
          have hstep_sv : savitchVars s Wcfg + Wcfg ≤ savitchVars (s + 1) Wcfg := by dsimp [savitchVars]; nlinarith
          have huM : (roundPair (Q + 2 + 4 * S) s).1 + Wcfg ≤ mOff := hrb1
          have hvM : (roundPair (Q + 2 + 4 * S) s).2 + Wcfg ≤ mOff := hrb2
          have huV : (roundPair Wcfg s).1 + Wcfg ≤ V := by omega
          have hvV : (roundPair Wcfg s).2 + Wcfg ≤ V := by omega
          rw [show 2 * (Q + 2 + 4 * S) + s * (3 * (Q + 2 + 4 * S) + 1) = mOff from rfl]
          have hselV' : ((fVarSafe V (mOff + (Q + 2 + 4 * S))).eval fun j => w j.val) = selVal := hselV
          refine ⟨hmValid, ?_, ?_⟩
          · rw [eval_fImpl, Bool.or_eq_true]; cases selVal
            · refine Or.inr ?_; simp only [FiniteSearch.Formula.eval, Bool.and_eq_true]
              exact ⟨hce _ _ (by dsimp [u'] at *; omega) huV fun k hk => by
                  rw [hwu' k hk, hw_ag_α _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) huM), hbu k hk]; rfl,
                hce _ _ (by dsimp [v', u'] at *; omega) (by omega) fun k hk => by rw [hwv' k hk, hw_m k hk]; rfl⟩
            · exact Or.inl (by simp [FiniteSearch.Formula.eval, hselV'])
          · rw [eval_fImpl, Bool.or_eq_true]; cases selVal
            · exact Or.inl (by simp [hselV'])
            · refine Or.inr ?_; simp only [FiniteSearch.Formula.eval, Bool.and_eq_true]
              exact ⟨hce _ _ (by dsimp [u'] at *; omega) (by omega) fun k hk => by rw [hwu' k hk, hw_m k hk]; rfl,
                hce _ _ (by dsimp [v', u'] at *; omega) hvV fun k hk => by
                  rw [hwv' k hk, hw_ag_α _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hvM), hbv k hk]; rfl⟩
        have hmux_all : ∀ s' < s + 1, (fMuxRound V Q S s').eval (fun j => w j.val) = true := fun s' hs' =>
          if hlt : s' < s then hmux_lt s' hlt else by rw [show s' = s by omega]; exact hmux_s
        have hi_init := hCon (usesBelow_mono (by dsimp [Wcfg] at hb0 ⊢; omega)
          (usesBelow_fInitCfg (V := V) (Q := Q) (S := S) x)) hinit
        have hi_vc := hCon (usesBelow_mono hb0
          (usesBelow_fValidCfg (V := V) (Q := Q) (S := S) (off := Wcfg) (by dsimp [Wcfg]; omega))) hvc
        have hi_acc := hCon (usesBelow_mono (by dsimp [Wcfg, Q] at hb0 ⊢; omega)
          (usesBelow_fAcceptCfg (p := p) (V := V) (S := S) (vOff := Wcfg))) hacc
        cases selVal <;> dsimp only [cA, cB, Bool.false_eq_true, ite_false, ite_true] at hwu' hwv'
        · exact ih (s + 1) (by omega) w u m (hpair ▸ hwu') (hpair ▸ hwv') huq hms.2 hus hms.1
            ⟨t₁, ht1, hbr1⟩ hi_init hi_vc hi_acc hmux_all
        · exact ih (s + 1) (by omega) w m v (hpair ▸ hwu') (hpair ▸ hwv') hms.2 hvq hms.1 hvs
            ⟨t₂, ht2, hbr2⟩ hi_init hi_vc hi_acc hmux_all
    exact ⟨mkBranch false, mkBranch true⟩
private theorem haltOutput_state_lt {p : BinaryMachine.Program} {c : BinaryMachine.Config} {b : Bool}
    (h : BinaryMachine.haltOutput p c = some b) : c.1 < p.length + 1 := by
  dsimp only [BinaryMachine.haltOutput] at h
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some _ => unfold BinaryMachine.lookup at hl; cases hp : p[c.1]? with
      | none => simp [hp] at hl | some _ => exact Nat.lt_succ_of_lt (List.getElem?_eq_some_iff.mp hp).1
private theorem savitchQBF_eval_eq (p : BinaryMachine.Program) (cS dS tC : Nat) (x : Word) (ans : Bool)
    (hspec : let S := cS * (x.length + 1) ^ dS + x.length + 1
      ∃ t ≤ 2 ^ (tC * S), ∃ final : BinaryMachine.Config,
        Executes (BinaryMachine.step p) (BinaryMachine.initial x) t final ∧
        (∀ k ≤ t, ∀ mid : BinaryMachine.Config, Executes (BinaryMachine.step p) (BinaryMachine.initial x) k mid →
          SpaceBounded S mid) ∧ BinaryMachine.haltOutput p final = some ans) :
    SelfReduciblePSPACE.evalQBF (savitchQBF p cS dS tC x).1 (savitchQBF p cS dS tC x).2 = ans := by
  let Q := p.length + 1; let S := cS * (x.length + 1) ^ dS + x.length + 1
  let D := tC * S; let Wcfg := Q + 2 + 4 * S; let V := (savitchPrefix Wcfg D).length
  have hS : 0 < S := (by dsimp [S]; omega); have hxS : x.length < S := (by dsimp [S]; omega)
  have hdec_ext : ∀ (α : Nat → Bool) (u : Nat), u + Wcfg ≤ V → decCfg Q S (extNat (fun j : Fin V => α j.val)) u =
      decCfg Q S α u := fun α u hu => decCfg_ext_congr fun k hk => by simp [extNat, show u + k < V by omega]
  dsimp only [savitchQBF]; rw [evalQBF_eq_evalQBFAt]
  change evalQBFAt _ (fun _ => false) 0 (List.replicate (2 * Wcfg) true ++ savitchTail Wcfg D) = ans
  rw [evalQBFAt_append, List.length_replicate, Nat.zero_add]; obtain ⟨t, ht, fin, hex, hmid, hh⟩ := hspec
  have h0_lt : 2 * Wcfg ≤ V := by dsimp [V]; rw [savitchPrefix_length]; dsimp [savitchVars]; omega
  have heq : evalQBFAt (fun γ => evalQBFAt (fun γ => (savitchQBF p cS dS tC x).2.eval fun j => γ j.val)
      γ (2 * Wcfg) (savitchTail Wcfg D)) (fun _ => false) 0 (List.replicate (2 * Wcfg) true) = true ↔ ans = true := by
    rw [evalQBFAt_repl_true_iff]; constructor
    · rintro ⟨α, _, hq⟩; obtain ⟨γ, hγ_ag, hfγ⟩ := evalQBFAt_imp_exists _ _ _ _ hq
      dsimp only [savitchQBF] at hfγ; rw [eval_fAndList] at hfγ
      have hCon := fun {g : FiniteSearch.Formula V} (hu : UsesBelow (2 * Wcfg) g)
          (hg : g.eval (fun j => γ j.val) = true) =>
        (formula_usesBelow_congr (V := V) (k := 2 * Wcfg) (α := fun j => α j.val) (β := fun j => γ j.val)
          (fun i _ hi => (hγ_ag i hi).symm) hu).trans hg
      have hf_init : (fInitCfg V Q S x).eval (fun j => γ j.val) = true := hfγ _ (by dsimp [V, Q, S, D, Wcfg]; simp)
      have hf_vc : (fValidCfg V Q S Wcfg).eval (fun j => γ j.val) = true := hfγ _ (by dsimp [V, Q, S, D, Wcfg]; simp)
      have hf_acc : (fAcceptCfg p V S Wcfg).eval (fun j => γ j.val) = true := hfγ _ (by dsimp [V, Q, S, D, Wcfg]; simp)
      have hinit := hCon (usesBelow_mono (by dsimp [Wcfg] at h0_lt ⊢; omega : Q + 2 + 4 * S ≤ 2 * Wcfg)
        (usesBelow_fInitCfg (V := V) (Q := Q) (S := S) x)) hf_init
      have hvc := hCon (usesBelow_fValidCfg (V := V) (Q := Q) (S := S) (off := Wcfg) (by dsimp [Wcfg]; omega)) hf_vc
      have hacc := hCon (usesBelow_mono (by dsimp [Wcfg, Q]; omega)
        (usesBelow_fAcceptCfg (p := p) (V := V) (S := S) (vOff := Wcfg))) hf_acc
      obtain ⟨hvu, hinit_te⟩ := fInitCfg_sound (by omega : 0 < Q) hxS (by omega) _ hinit
      have hvv := (eval_fValidCfg (by omega) _).mp hvc
      have hvu' : ValidCfgPred Q S α (roundPair Wcfg 0).1 :=
        validCfg_copy hvu fun k hk => by simp [extNat, show k < V by omega, roundPair]
      have hvv' : ValidCfgPred Q S α (roundPair Wcfg 0).2 :=
        validCfg_copy hvv fun k hk => by simp [extNat, show Wcfg + k < V by omega, roundPair]
      have hinit_te' : TapeEquiv (decCfg Q S α 0) (BinaryMachine.initial x) := by
        rw [← hdec_ext α 0 (by omega)]; exact hinit_te
      obtain ⟨t', mid, hex', hte'⟩ := savitch_sound p cS dS tC x D 0 α (Nat.zero_add D)
        (by simpa [savitchVars] using hq) hvu' hvv' hinit hacc
      rw [show roundPair Wcfg 0 = (0, Wcfg) from rfl] at hex' hte'
      obtain ⟨mid', hex'', hte''⟩ := executes_tapeEquiv hinit_te' hex'
      have hha : BinaryMachine.haltOutput p mid' = some true := by
        have hha0 := fAcceptCfg_sound (by omega) _ hvv hacc; dsimp only [Q] at hdec_ext
        rw [hdec_ext α Wcfg (by omega)] at hha0; rwa [tapeEquiv_halt (tapeEquiv_trans (tapeEquiv_symm hte'') hte')]
      exact executes_haltOutput_unique hex hh hex'' hha
    · intro hans; subst hans
      let α₀ : Nat → Bool := fun i => if i < Wcfg then encCfgBit Q S (BinaryMachine.initial x) i
        else if i < 2 * Wcfg then encCfgBit Q S fin (i - Wcfg) else false
      refine ⟨α₀, fun i hi => by
        rcases hi with h1 | h2 <;> simp [α₀, show ¬(i < Wcfg) by omega, show ¬(i < 2 * Wcfg) by omega], ?_⟩
      have hinit0 : (fInitCfg V Q S x).eval (fun j => α₀ j.val) = true := fInitCfg_complete (by omega) _
        fun k hk => by simp [extNat, show k < V by omega, α₀, show k < Wcfg by omega]
      have hfq : fin.1 < Q := haltOutput_state_lt hh
      have hvc0 : (fValidCfg V Q S Wcfg).eval (fun j => α₀ j.val) = true := (eval_fValidCfg (by omega) _).mpr
        (validCfg_copy (encCfgBit_valid hfq) fun k hk => by simp [extNat, show Wcfg + k < V by omega,
          α₀, show ¬(Wcfg + k < Wcfg) by omega, show Wcfg + k < 2 * Wcfg by omega])
      have hacc0 : (fAcceptCfg p V S Wcfg).eval (fun j => α₀ j.val) = true := fAcceptCfg_complete (by omega) _ hh
        fun k hk => by simp [extNat, show Wcfg + k < V by omega, α₀, show ¬(Wcfg + k < Wcfg) by omega,
          show Wcfg + k < 2 * Wcfg by omega]; rfl
      simpa [savitchVars] using savitch_complete_aux D 0 (Nat.zero_add D) α₀ (BinaryMachine.initial x) fin
        (fun k (hk : k < Wcfg) => by change α₀ (0 + k) = _; simp only [Nat.zero_add, α₀, hk, ↓reduceIte]; rfl)
        (fun k (hk : k < Wcfg) => by change α₀ (Wcfg + k) = _; simp only [α₀, show ¬(Wcfg + k < Wcfg) by omega,
          ↓reduceIte, show Wcfg + k < 2 * Wcfg by omega, show Wcfg + k - Wcfg = k by omega]; rfl)
        (Nat.succ_pos _) hfq (by simp [BinaryMachine.initial, SpaceBounded]; omega) (hmid t le_rfl fin hex)
        ⟨t, ht, hex, fun k hk mid hmk => ⟨hmid k hk mid hmk, executes_state_lt (Nat.succ_pos _) hmk⟩⟩
        hinit0 hvc0 hacc0 fun _ hs => absurd hs (Nat.not_lt_zero _)
  dsimp only [savitchQBF] at heq
  cases h_lhs : evalQBFAt _ _ 0 (List.replicate (2 * Wcfg) true) <;> cases ans <;> simp_all
/-! ## Section 2D: `ValPolyComp` Savitch Reduction & `PSPACE ⊆ P/poly → PSPACE ⊆ MA` -/
private def valFSymEq (sTag : Nat) (V off : Val) : Val :=
  let a := valFVarSafe V off; let b := valFVarSafe V (valNatSucc off)
  match sTag with | 0 => valFConj (valFNeg a) (valFNeg b) | 1 => valFConj (valFNeg a) b | _ => valFConj a (valFNeg b)
private theorem valFSymEq_eq (sTag V off : Nat) :
    valFSymEq sTag (natToVal V) (natToVal off) = formulaToVal (fSymEq V off sTag) := by
  dsimp only [valFSymEq, fSymEq]; rw [valNatSucc_nat, valFVarSafe_nat, valFVarSafe_nat]
  rcases sTag with _ | _ | _ <;> rfl
private theorem vp_valFSymEq (sTag : Nat) {V off : Val → Val} (hV : ValPolyComp V) (ho : ValPolyComp off) :
    ValPolyComp (fun a => valFSymEq sTag (V a) (off a)) := by
  have ha := vp_map2 vp_valFVarSafe hV ho; have hb := vp_map2 vp_valFVarSafe hV (vp_comp vp_valNatSucc ho)
  rcases sTag with _ | _ | _; exacts [vp_map2 vp_valFConj (vp_comp vp_valFNeg ha) (vp_comp vp_valFNeg hb),
    vp_map2 vp_valFConj (vp_comp vp_valFNeg ha) hb, vp_map2 vp_valFConj ha (vp_comp vp_valFNeg hb)]
private def valFCellEq (V b1 b2 : Val) : Val := valFConj (valFIff (valFVarSafe V b2) (valFVarSafe V b1))
  (valFIff (valFVarSafe V (valNatSucc b2)) (valFVarSafe V (valNatSucc b1)))
private theorem valFCellEq_eq (V b1 b2 : Nat) : valFCellEq (natToVal V) (natToVal b1) (natToVal b2) =
    formulaToVal (fCellEq V b1 b2) := by simp only [valFCellEq, fCellEq, valNatSucc_nat, valFVarSafe_nat]; rfl
private theorem vp_valFCellEq {V b1 b2 : Val → Val} (hV : ValPolyComp V) (h1 : ValPolyComp b1) (h2 : ValPolyComp b2) :
    ValPolyComp (fun a => valFCellEq (V a) (b1 a) (b2 a)) :=
  vp_map2 vp_valFConj (vp_map2 vp_valFIff (vp_map2 vp_valFVarSafe hV h2) (vp_map2 vp_valFVarSafe hV h1))
    (vp_map2 vp_valFIff (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd h2 (vp_const (natToVal 1))))
      (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd h1 (vp_const (natToVal 1)))))
private def valCellRange (V src dst nU : Val) : Val :=
  valFAndList (valRangeMap (fun z => let i2 := valNatMul (.cons (natToVal 2) (valFst z)); let c := valSnd z
    valFCellEq (valFst c) (valNatAdd (.cons (valFst (valSnd c)) i2)) (valNatAdd (.cons (valSnd (valSnd c)) i2)))
    nU (.cons V (.cons src dst)))
private theorem valCellRange_eq (V src dst n : Nat) (nU : Val) (hn : valSpineLen nU = n) :
    valCellRange (natToVal V) (natToVal src) (natToVal dst) nU =
      formulaToVal (fAndList ((List.range n).map fun i => fCellEq V (src + 2 * i) (dst + 2 * i))) := by
  dsimp only [valCellRange]; rw [valRangeMap_eq formulaToVal _ (fun i => fCellEq V (src + 2 * i) (dst + 2 * i)) nU _
    (fun i => by dsimp [valFst, valSnd]; rw [valNatMul_nat, valNatAdd_nat, valNatAdd_nat, valFCellEq_eq]),
    hn, valFAndList_list]
private theorem vp_valCellRange {V src dst nU : Val → Val}
    (hV : ValPolyComp V) (h1 : ValPolyComp src) (h2 : ValPolyComp dst) (hn : ValPolyComp nU) :
    ValPolyComp (fun a => valCellRange (V a) (src a) (dst a) (nU a)) :=
  vp_comp vp_valFAndList (vp_valRangeMap (vp_valFCellEq (vp_fstOf vp_snd)
    (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_snd)) (vp_map2 vp_valNatMul (vp_const (natToVal 2)) vp_fst))
    (vp_map2 vp_valNatAdd (vp_sndOf (vp_sndOf vp_snd)) (vp_map2 vp_valNatMul (vp_const (natToVal 2)) vp_fst)))
    hn (vp_pair hV (vp_pair h1 h2)))
private def valFAndVec : List Val → Val | [] => valFTrue | f :: fs => valFConj f (valFAndVec fs)
private theorem valFAndVec_eq {V : Nat} : ∀ (vs : List Val) (fs : List (FiniteSearch.Formula V)),
    vs = fs.map formulaToVal → valFAndVec vs = formulaToVal (fAndList fs)
  | [], [], _ => rfl | _ :: _, _ :: fs, h => by
      simp only [List.map_cons, List.cons.injEq] at h; rw [valFAndVec, h.1, valFAndVec_eq _ fs h.2]; rfl
private def valFValidCfg (Q : Nat) (V s2p1U off : Val) : Val :=
  let p1 := valFExactOneStride V off (natToVal 1) (unaryVal Q)
  let p2 := valFAndList (valRangeMap (fun z => let c := valSnd z
    let b := valNatAdd (.cons (valNatAdd (.cons (valSnd c) (natToVal Q))) (valNatMul (.cons (natToVal 2) (valFst z))))
    valFNeg (valFConj (valFVarSafe (valFst c) b) (valFVarSafe (valFst c) (valNatSucc b)))) s2p1U (.cons V off))
  valFConj p1 (valFConj p2 valFTrue)
private theorem valFValidCfg_eq (Q V S off : Nat) :
    valFValidCfg Q (natToVal V) (unaryVal (2 * S + 1)) (natToVal off) = formulaToVal (fValidCfg V Q S off) := by
  dsimp only [valFValidCfg, fValidCfg, fAndList]; congr 1
  · rw [valFExactOneStride_eq]; congr 2; simp only [Nat.mul_one]
  · congr 1; rw [valRangeMap_eq formulaToVal _
      (fun i => .neg (.conj (fVarSafe V (off + Q + 2 * i)) (fVarSafe V (off + Q + 2 * i + 1)))) _ _ (fun i => by
        dsimp [valFst, valSnd]; rw [valNatMul_nat, valNatAdd_nat, valNatAdd_nat, valNatSucc_nat,
          valFVarSafe_nat, valFVarSafe_nat]; rfl), valSpineLen_unaryVal, valFAndList_list]
private theorem vp_valFValidCfg (Q : Nat) {V s2p1U off : Val → Val}
    (hV : ValPolyComp V) (hs : ValPolyComp s2p1U) (ho : ValPolyComp off) :
    ValPolyComp (fun a => valFValidCfg Q (V a) (s2p1U a) (off a)) :=
  vp_map2 vp_valFConj (vp_map4 vp_valFExactOneStride hV ho (vp_const (natToVal 1)) (vp_const (unaryVal Q)))
    (vp_map2 vp_valFConj (vp_comp vp_valFAndList (vp_valRangeMap
      (let b : Val → Val := fun z => valNatAdd (.cons (valNatAdd (.cons (valSnd (valSnd z)) (natToVal Q)))
        (valNatMul (.cons (natToVal 2) (valFst z))))
       have hb : ValPolyComp b := vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_sndOf vp_snd)
         (vp_const (natToVal Q))) (vp_map2 vp_valNatMul (vp_const (natToVal 2)) vp_fst)
       vp_comp vp_valFNeg (vp_map2 vp_valFConj (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) hb)
         (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd hb (vp_const (natToVal 1))))))
      hs (vp_pair hV ho))) (vp_const valFTrue))
private def valFCfgEq (V wCfgU uOff vOff : Val) : Val :=
  valFAndList (valRangeMap (fun z => let i := valFst z; let c := valSnd z; let VV := valFst c
    valFIff (valFVarSafe VV (valNatAdd (.cons (valFst (valSnd c)) i)))
      (valFVarSafe VV (valNatAdd (.cons (valSnd (valSnd c)) i)))) wCfgU (.cons V (.cons uOff vOff)))
private theorem valFCfgEq_eq (V Wcfg uOff vOff : Nat) :
    valFCfgEq (natToVal V) (unaryVal Wcfg) (natToVal uOff) (natToVal vOff) =
      formulaToVal (fCfgEq V Wcfg uOff vOff) := by
  dsimp only [valFCfgEq, fCfgEq]; rw [valRangeMap_eq formulaToVal _
    (fun k => fIff (fVarSafe V (uOff + k)) (fVarSafe V (vOff + k))) (unaryVal Wcfg) _ (fun k => by
      dsimp [valFst, valSnd]; rw [valNatAdd_nat, valNatAdd_nat, valFVarSafe_nat, valFVarSafe_nat]; rfl),
    valSpineLen_unaryVal, valFAndList_list]
private theorem vp_valFCfgEq {V wCfgU uOff vOff : Val → Val}
    (hV : ValPolyComp V) (hw : ValPolyComp wCfgU) (hu : ValPolyComp uOff) (hv : ValPolyComp vOff) :
    ValPolyComp (fun a => valFCfgEq (V a) (wCfgU a) (uOff a) (vOff a)) :=
  vp_comp vp_valFAndList (vp_valRangeMap (vp_map2 vp_valFIff
    (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_snd)) vp_fst))
    (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd (vp_sndOf (vp_sndOf vp_snd)) vp_fst)))
    hw (vp_pair hV (vp_pair hu hv)))
private def valRuleForm (Q : Nat) (r : Nat × Nat × Nat × Nat) (V s2U s2p1U sM1U sN uOff vOff : Val) : Val :=
  let (q, sTag, q', op) := r; let uh := valNatAdd (.cons uOff (natToVal Q))
  let vh := valNatAdd (.cons vOff (natToVal Q))
  let uL := valNatAdd (.cons uh (natToVal 2)); let uR := valNatAdd (.cons uL (valNatMul (.cons (natToVal 2) sN)))
  let vL := valNatAdd (.cons vh (natToVal 2)); let vR := valNatAdd (.cons vL (valNatMul (.cons (natToVal 2) sN)))
  let sm1 := valNatMul (.cons (natToVal 2) (valNatPred sN))
  let st := valFConj (valFVarSafe V (valNatAdd (.cons uOff (natToVal q))))
    (valFConj (valFVarSafe V (valNatAdd (.cons vOff (natToVal q')))) (valFSymEq sTag V uh))
  let act := if op = 1 ∨ op = 2 then
      let aL := if op = 1 then uL else uR; let aR := if op = 1 then uR else uL
      let bL := if op = 1 then vL else vR; let bR := if op = 1 then vR else vL
      valFAndVec [valFSymEq 0 V (valNatAdd (.cons aR sm1)), valFSymEq 0 V (valNatAdd (.cons bL sm1)),
        valFCellEq V aL vh, valFCellEq V uh bR, valCellRange V (valNatAdd (.cons aL (natToVal 2))) bL sM1U,
        valCellRange V aR (valNatAdd (.cons bR (natToVal 2))) sM1U]
    else valFConj (valFSymEq (if op = 3 then 0 else if op = 4 then 1 else 2) V vh) (valCellRange V uL vL s2U)
  valFConj st (valFConj act (valFValidCfg Q V s2p1U vOff))
private theorem valRuleForm_eq (Q : Nat) (r : Nat × Nat × Nat × Nat) {V S uOff vOff : Nat} :
    valRuleForm Q r (natToVal V) (unaryVal (2 * S)) (unaryVal (2 * S + 1)) (unaryVal (S - 1)) (natToVal S)
      (natToVal uOff) (natToVal vOff) = formulaToVal (fRuleForm V Q S uOff vOff r) := by
  rcases r with ⟨q, sTag, q', op⟩; dsimp only [valRuleForm, fRuleForm]
  simp only [valNatAdd_nat, valNatMul_nat, valNatPred_nat]
  rw [valFVarSafe_nat, valFVarSafe_nat, valFSymEq_eq, valFValidCfg_eq]; congr 1; congr 1; have mkShift (a b : Nat) :
      ((List.range (S - 1)).map fun i => fCellEq V (a + 2 + 2 * i) (b + 2 * i)) =
        ((List.range (S - 1)).map fun i => fCellEq V (a + 2 * (i + 1)) (b + 2 * i)) ∧
      ((List.range (S - 1)).map fun i => fCellEq V (a + 2 * i) (b + 2 + 2 * i)) =
        ((List.range (S - 1)).map fun i => fCellEq V (a + 2 * i) (b + 2 * (i + 1))) :=
    ⟨List.map_congr_left fun i _ => congrArg₂ (fCellEq V) (by omega) rfl,
     List.map_congr_left fun i _ => congrArg (fCellEq V _) (by omega)⟩
  by_cases hop : op = 1 ∨ op = 2
  · rcases hop with rfl | rfl <;> simp only [↓reduceIte, Nat.reduceEqDiff] <;> apply valFAndVec_eq <;>
      simp only [List.map_cons, List.map_nil] <;> rw [valNatAdd_nat, valNatAdd_nat, valNatAdd_nat, valNatAdd_nat,
        valFSymEq_eq, valFSymEq_eq, valFCellEq_eq, valFCellEq_eq,
        valCellRange_eq _ _ _ (S - 1) _ (valSpineLen_unaryVal _),
        valCellRange_eq _ _ _ (S - 1) _ (valSpineLen_unaryVal _)]
    · rw [(mkShift (uOff + Q + 2) _).1, (mkShift _ (vOff + Q + 2 + 2 * S)).2]
    · rw [(mkShift (uOff + Q + 2 + 2 * S) _).1, (mkShift _ (vOff + Q + 2)).2]
  · have h1 : op ≠ 1 := fun h => hop (Or.inl h); have h2 : op ≠ 2 := fun h => hop (Or.inr h)
    simp only [h1, h2, ↓reduceIte, valFSymEq_eq, valCellRange_eq _ _ _ (2 * S) _ (valSpineLen_unaryVal _)]; rfl
private theorem vp_valRuleForm (Q : Nat) (r : Nat × Nat × Nat × Nat) {V s2U s2p1U sM1U sN uOff vOff : Val → Val}
    (hV : ValPolyComp V) (h2U : ValPolyComp s2U) (h2p1U : ValPolyComp s2p1U) (hmU : ValPolyComp sM1U)
    (hsN : ValPolyComp sN) (hu : ValPolyComp uOff) (hv : ValPolyComp vOff) :
    ValPolyComp (fun a => valRuleForm Q r (V a) (s2U a) (s2p1U a) (sM1U a) (sN a) (uOff a) (vOff a)) := by
  rcases r with ⟨q, sTag, q', op⟩; dsimp only [valRuleForm]; have huh := vp_map2 vp_valNatAdd hu (vp_const (natToVal Q))
  have hvh := vp_map2 vp_valNatAdd hv (vp_const (natToVal Q))
  have huL := vp_map2 vp_valNatAdd huh (vp_const (natToVal 2))
  have hvL := vp_map2 vp_valNatAdd hvh (vp_const (natToVal 2))
  have hs2 := vp_map2 vp_valNatMul (vp_const (natToVal 2)) hsN
  have huR := vp_map2 vp_valNatAdd huL hs2; have hvR := vp_map2 vp_valNatAdd hvL hs2
  have hsm1 := vp_map2 vp_valNatMul (vp_const (natToVal 2)) (vp_comp vp_valNatPred hsN)
  have hst := vp_map2 vp_valFConj (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hu (vp_const (natToVal q))))
    (vp_map2 vp_valFConj (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hv (vp_const (natToVal q'))))
      (vp_valFSymEq sTag hV huh))
  have hvc := vp_valFValidCfg Q hV h2p1U hv
  let mkAct (aL aR bL bR : Val → Val) (haL : ValPolyComp aL) (haR : ValPolyComp aR)
      (hbL : ValPolyComp bL) (hbR : ValPolyComp bR) :=
    vp_map2 vp_valFConj hst (vp_map2 vp_valFConj (vp_map2 vp_valFConj
      (vp_valFSymEq 0 hV (vp_map2 vp_valNatAdd haR hsm1)) (vp_map2 vp_valFConj
      (vp_valFSymEq 0 hV (vp_map2 vp_valNatAdd hbL hsm1)) (vp_map2 vp_valFConj (vp_valFCellEq hV haL hvh)
      (vp_map2 vp_valFConj (vp_valFCellEq hV huh hbR) (vp_map2 vp_valFConj
      (vp_valCellRange hV (vp_map2 vp_valNatAdd haL (vp_const (natToVal 2))) hbL hmU)
      (vp_map2 vp_valFConj (vp_valCellRange hV haR (vp_map2 vp_valNatAdd hbR (vp_const (natToVal 2))) hmU)
      (vp_const valFTrue))))))) hvc)
  by_cases hop1 : op = 1
  · simp only [hop1, true_or, ↓reduceIte]; exact mkAct _ _ _ _ huL huR hvL hvR
  · by_cases hop2 : op = 2
    · subst hop2; simp only [Nat.reduceEqDiff, or_true, ↓reduceIte]; exact mkAct _ _ _ _ huR huL hvR hvL
    · simp only [hop1, hop2, or_self, ↓reduceIte]; exact vp_map2 vp_valFConj hst (vp_map2 vp_valFConj
        (vp_map2 vp_valFConj (vp_valFSymEq (if op = 3 then 0 else if op = 4 then 1 else 2) hV hvh)
          (vp_valCellRange hV huL hvL h2U)) hvc)
private def valRulesOf (Q : Nat) (V s2U s2p1U sM1U sN uOff vOff : Val) : List (Nat × Nat × Nat × Nat) → Val
  | [] => .nil | r :: rs => valFDisj (valRuleForm Q r V s2U s2p1U sM1U sN uOff vOff)
      (valRulesOf Q V s2U s2p1U sM1U sN uOff vOff rs)
private def valSavitchBase (p : BinaryMachine.Program) (V s2U s2p1U sM1U sN wCfgU uOff vOff : Val) : Val :=
  valFDisj (valFCfgEq V wCfgU uOff vOff) (valRulesOf (p.length + 1) V s2U s2p1U sM1U sN uOff vOff (progRules p))
private def valAcceptVars (V vOff : Val) : List Nat → Val
  | [] => .nil | q :: qs => valFDisj (valFVarSafe V (valNatAdd (.cons vOff (natToVal q)))) (valAcceptVars V vOff qs)
private def valInitQList (V : Val) : List Nat → Val
  | [] => valFTrue | q :: qs =>
    valFConj (if q = 0 then valFVarSafe V (natToVal 0) else valFNeg (valFVarSafe V (natToVal q))) (valInitQList V qs)
private def valInitCfg (Q : Nat) (V sU sN xVal : Val) : Val := let p1 := valInitQList V (List.range Q)
  let p2 := match xVal with
    | .nil => valFSymEq 0 V (natToVal Q)
    | .cons h _ => match h with | .nil => valFSymEq 1 V (natToVal Q) | .cons _ _ => valFSymEq 2 V (natToVal Q)
  let p3 := valFAndList (valRangeMap (fun z => valFSymEq 0 (valSnd z)
    (valNatAdd (.cons (natToVal (Q + 2)) (valNatMul (.cons (natToVal 2) (valFst z)))))) sU V)
  let p4 := valFAndList (valRangeMap (fun z => let c := valSnd z
    let off := valNatAdd (.cons (natToVal (Q + 2)) (valNatAdd (.cons
      (valNatMul (.cons (natToVal 2) (valFst (valSnd c)))) (valNatMul (.cons (natToVal 2) (valFst z))))))
    let res := valListGetDN (valSnd (valSnd c)) (valFst z) (.cons .nil (.cons .nil .nil))
    match valSnd res with
    | .cons _ _ => valFSymEq 0 (valFst c) off
    | .nil => match res with | .nil => valFSymEq 1 (valFst c) off | .cons _ _ => valFSymEq 2 (valFst c) off)
    sU (.cons V (.cons sN (valSnd xVal))))
  valFAndVec [p1, p2, p3, p4]
private def valRP1 (wCfgN sN : Val) : Val := match sN with
  | .nil => .nil
  | .cons _ _ => valNatSucc (valNatAdd (.cons (valNatAdd (.cons (valNatMul (.cons (natToVal 2) wCfgN))
      (valNatMul (.cons (valNatPred sN) (valNatAdd (.cons (valNatMul (.cons (natToVal 3) wCfgN))
        (natToVal 1))))))) wCfgN))
private def valRP2 (wCfgN sN : Val) : Val := match sN with
  | .nil => wCfgN | .cons _ _ => valNatAdd (.cons (valRP1 wCfgN sN) wCfgN)
private theorem valRP_nat (Wcfg u : Nat) : valRP1 (natToVal Wcfg) (natToVal u) = natToVal (roundPair Wcfg u).1 ∧
    valRP2 (natToVal Wcfg) (natToVal u) = natToVal (roundPair Wcfg u).2 := by
  cases u with | zero => simp [valRP1, valRP2, natToVal_zero, roundPair] | succ u' =>
    have hnn : natToVal (u' + 1) ≠ .nil := by dsimp [natToVal]; rw [natBits_pos (Nat.succ_pos _)]; simp [wordToVal]
    cases hm : natToVal (u' + 1) with | nil => exact absurd hm hnn | cons hd tl =>
      have h1 : valRP1 (natToVal Wcfg) (.cons hd tl) = natToVal (roundPair Wcfg (u' + 1)).1 := by
        dsimp only [valRP1]; rw [← hm]; simp [valNatPred_nat, valNatMul_nat, valNatAdd_nat, valNatSucc_nat, roundPair]
      dsimp only [valRP2]; rw [h1, valNatAdd_nat]; exact ⟨rfl, by simp [roundPair]⟩
private theorem vp_valRP {wCfgN sN : Val → Val} (hw : ValPolyComp wCfgN) (hs : ValPolyComp sN) :
    ValPolyComp (fun a => valRP1 (wCfgN a) (sN a)) ∧ ValPolyComp (fun a => valRP2 (wCfgN a) (sN a)) :=
  let h1 : ValPolyComp (fun a => valRP1 (wCfgN a) (sN a)) := valPolyComp_congr
    (fun a => by dsimp [valRP1]; cases sN a <;> rfl) (vp_ite hs (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd
      (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 2)) hw) (vp_map2 vp_valNatMul
        (vp_comp vp_valNatPred hs) (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 3)) hw)
          (vp_const (natToVal 1))))) hw) (vp_const (natToVal 1))) (vp_const .nil))
  ⟨h1, valPolyComp_congr (fun a => by dsimp [valRP2]; cases sN a <;> rfl) (vp_ite hs (vp_map2 vp_valNatAdd h1 hw) hw)⟩
private def valMuxRound (Q : Nat) (z : Val) : Val := let sN := valFst z; let c := valSnd z; let V := valFst c
  let s2p1U := valFst (valSnd c); let wCfgU := valFst (valSnd (valSnd c)); let wCfgN := valSnd (valSnd (valSnd c))
  let mOff := valNatAdd (.cons (valNatMul (.cons (natToVal 2) wCfgN))
    (valNatMul (.cons sN (valNatAdd (.cons (valNatMul (.cons (natToVal 3) wCfgN)) (natToVal 1))))))
  let u := valRP1 wCfgN sN; let v := valRP2 wCfgN sN; let sel := valFVarSafe V (valNatAdd (.cons mOff wCfgN))
  let u' := valNatSucc (valNatAdd (.cons mOff wCfgN)); let v' := valNatAdd (.cons u' wCfgN)
  valFAndVec [valFValidCfg Q V s2p1U mOff, valFImpl (valFNeg sel) (valFConj (valFCfgEq V wCfgU u' u)
    (valFCfgEq V wCfgU v' mOff)), valFImpl sel (valFConj (valFCfgEq V wCfgU u' mOff) (valFCfgEq V wCfgU v' v))]
private def valSavitchQuery (p : BinaryMachine.Program) (cS dS tC : Nat) (xVal : Val) : Val :=
  let Q := p.length + 1; let x1U := .cons .nil (valReplicateBy xVal .nil)
  let sU := valAppend (valUnaryProd (unaryVal cS) (valUnaryPow dS x1U)) x1U
  let sN := valListLen sU; let dU := valUnaryProd (unaryVal tC) sU; let dN := valListLen dU
  let wCfgU := valAppend (unaryVal (Q + 2)) (valUnaryProd (unaryVal 4) sU); let wCfgN := valListLen wCfgU
  let s2U := valAppend sU sU; let s2p1U := .cons .nil s2U; let sM1U := valSnd sU; let w2U := valAppend wCfgU wCfgU
  let rp := valAppend (valAppend (valReplicateBy wCfgU UniformEPrMANearMaxShamir.valTrue) (.cons .nil .nil))
    (valReplicateBy w2U UniformEPrMANearMaxShamir.valTrue)
  let qs := valAppend (valReplicateBy w2U UniformEPrMANearMaxShamir.valTrue)
    (valFlatten (valRangeMap (fun a => valSnd a) dU rp))
  let V := valListLen qs; let uf := valRP1 wCfgN dN; let vf := valRP2 wCfgN dN
  let acc := valFConj (valAcceptVars V wCfgN (haltingStates p)) (valFSymEq 2 V (valNatAdd (.cons wCfgN (natToVal Q))))
  let mux := valFAndList (valRangeMap (valMuxRound Q) dU (.cons V (.cons s2p1U (.cons wCfgU wCfgN))))
  let f := valFAndVec [valInitCfg Q V sU sN xVal, valFValidCfg Q V s2p1U wCfgN, acc, mux,
    valSavitchBase p V s2U s2p1U sM1U sN wCfgU uf vf]
  let e1U := .cons .nil (valReplicateBy (valEncodeQBF qs f) .nil)
  valQbfRootQuery (valUnaryProd (unaryVal 30) (valUnaryProd e1U e1U)) qs f
private def valEncOpt : Option Bool → Val | none => .cons .nil (.cons .nil .nil) | some b => boolToVal b
private theorem valSnd_wordToVal_eq : ∀ x : Word, valSnd (wordToVal x) = listToVal valEncOpt (x.tail.map some)
  | [] => rfl | _ :: ts => by induction ts with | nil => rfl | cons _ _ ih => exact congrArg (Val.cons _) ih
private theorem initRState9_eq_setR10 (x : Word) :
    initRState 9 x = setR10 x [] [] [] [] [] [] [] [] [] := by funext i; fin_cases i <;> rfl
private theorem valSavitchQuery_eq (p : BinaryMachine.Program) (cS dS tC : Nat) (x : Word) :
    let q := savitchQBF p cS dS tC x; valSavitchQuery p cS dS tC (wordToVal x) =
      wordToVal (qbfRootQuery (30 * ((SelfReduciblePSPACE.encodeQBF q.1 q.2).length + 1) ^ 2) q.1 q.2) := by
  let Q := p.length + 1; let S := cS * (x.length + 1) ^ dS + x.length + 1
  let D := tC * S; let Wcfg := Q + 2 + 4 * S; let V := (savitchPrefix Wcfg D).length; have hS : 0 < S := by omega
  have hx1U : Val.cons .nil (valReplicateBy (wordToVal x) .nil) = unaryVal (x.length + 1) := by
    rw [valReplicateBy_nil, valSpineLen_wordToVal]; rfl
  have hsU : valAppend (valUnaryProd (unaryVal cS) (valUnaryPow dS (unaryVal (x.length + 1))))
      (unaryVal (x.length + 1)) = unaryVal S := by rw [valUnaryPow_unary, valUnaryProd_unary, valAppend_unary]; rfl
  have hdU : valUnaryProd (unaryVal tC) (unaryVal S) = unaryVal D := valUnaryProd_unary tC S
  have hwU : valAppend (unaryVal (Q + 2)) (valUnaryProd (unaryVal 4) (unaryVal S)) = unaryVal Wcfg := by
    rw [valUnaryProd_unary, valAppend_unary]
  have hrp : valAppend (valAppend (valReplicateBy (unaryVal Wcfg) UniformEPrMANearMaxShamir.valTrue)
      (.cons .nil .nil)) (valReplicateBy (unaryVal (2 * Wcfg)) UniformEPrMANearMaxShamir.valTrue) =
      wordToVal (savitchRoundPrefix Wcfg) := by
    rw [show UniformEPrMANearMaxShamir.valTrue = boolToVal true from rfl, valReplicateBy_bool _ true,
      valReplicateBy_bool _ true, valSpineLen_unaryVal, valSpineLen_unaryVal]
    change valAppend (valAppend (wordToVal (List.replicate Wcfg true)) (wordToVal [false]))
      (wordToVal (List.replicate (2 * Wcfg) true)) = _; rw [valAppend_word, valAppend_word]; rfl
  have hqs : valAppend (valReplicateBy (unaryVal (2 * Wcfg)) UniformEPrMANearMaxShamir.valTrue)
      (valFlatten (valRangeMap (fun a => valSnd a) (unaryVal D) (wordToVal (savitchRoundPrefix Wcfg)))) =
      wordToVal (savitchPrefix Wcfg D) := by
    have hb : ∀ w : Word, wordToVal w = listToVal boolToVal w := fun w => by
      induction w with | nil => rfl | cons b bs ih => simp [wordToVal, listToVal, ih]
    have hw_eq : ∀ ws : List Word, listToVal wordToVal ws = listToVal (listToVal boolToVal) ws := fun ws => by
      induction ws with | nil => rfl | cons w ws ih => simp [listToVal, hb, ih]
    rw [show UniformEPrMANearMaxShamir.valTrue = boolToVal true from rfl, valReplicateBy_bool _ true,
      valSpineLen_unaryVal, valRangeMap_eq wordToVal _ (fun _ => savitchRoundPrefix Wcfg) _ _ (fun _ => rfl),
      valSpineLen_unaryVal, hw_eq _, valFlatten_list, ← hb _, valAppend_word]
    exact congrArg wordToVal (by dsimp [savitchPrefix, savitchRoundPrefix]; rw [← List.flatMap_def])
  have hsM1U : valSnd (unaryVal S) = unaryVal (S - 1) := by simp only [S, Nat.add_sub_cancel]; rfl
  have hInit : valInitCfg Q (natToVal V) (unaryVal S) (natToVal S) (wordToVal x) = formulaToVal (fInitCfg V Q S x) := by
    dsimp only [valInitCfg, fInitCfg]; apply valFAndVec_eq; simp only [List.map_cons, List.map_nil]; congr 1
    · induction (List.range Q) with | nil => rfl | cons q _ ih =>
        rw [valInitQList, fAndList.eq_def, List.map_cons]; dsimp only; rw [ih, formulaToVal]; congr 1
        split_ifs <;> [exact valFVarSafe_nat V 0; (rw [valFVarSafe_nat]; rfl)]
    · congr 1
      · cases x with
      | nil => simp [wordToVal, valFSymEq_eq]
      | cons b _ => cases b <;> simp [wordToVal, boolToVal, valFSymEq_eq]
      · congr 1
        · rw [valRangeMap_eq formulaToVal _ (fun i => fSymEq V (Q + 2 + 2 * i) 0) _ _
            (fun _ => by dsimp [valFst, valSnd]; rw [valNatMul_nat, valNatAdd_nat, valFSymEq_eq]),
            valSpineLen_unaryVal, valFAndList_list]
        · rw [valRangeMap_eq formulaToVal _ (fun i => fSymEq V (Q + 2 + 2 * S + 2 * i)
              (match x[i + 1]? with | none => 0 | some false => 1 | some true => 2)) _ _ (fun i => by
            have hdn : valListGetDN (valSnd (wordToVal x)) (natToVal i) (.cons .nil (.cons .nil .nil)) =
                valEncOpt (x[i + 1]?) := by
              rw [valSnd_wordToVal_eq]; convert valListGetDN_list valEncOpt (x.tail.map some) i none using 2
              · rfl
              · rw [List.getD_eq_getElem?_getD, List.getElem?_map]
                cases x with | nil => rfl | cons _ ts => cases hti : ts[i]? <;> simp [List.getElem?_cons_succ, hti]
            dsimp only [valFst, valSnd] at hdn ⊢; rw [hdn]
            rw [show valNatAdd (.cons (natToVal (Q + 2)) (valNatAdd (.cons (valNatMul (.cons (natToVal 2) (natToVal S)))
              (valNatMul (.cons (natToVal 2) (natToVal i)))))) = natToVal (Q + 2 + 2 * S + 2 * i) by
                rw [valNatMul_nat, valNatMul_nat, valNatAdd_nat, valNatAdd_nat, ← Nat.add_assoc]]
            cases x[i + 1]? with
            | none => simp [valEncOpt, valFSymEq_eq]
            | some b => cases b <;> simp [valEncOpt, boolToVal, valFSymEq_eq]), valSpineLen_unaryVal, valFAndList_list]
  have hAcc : valFConj (valAcceptVars (natToVal V) (natToVal Wcfg) (haltingStates p))
      (valFSymEq 2 (natToVal V) (valNatAdd (.cons (natToVal Wcfg) (natToVal Q)))) =
      formulaToVal (fAcceptCfg p V S Wcfg) := by
    dsimp only [fAcceptCfg]; rw [valNatAdd_nat, valFSymEq_eq, formulaToVal]; congr 1
    induction (haltingStates p) with | nil => rfl | cons _ _ ih =>
      rw [valAcceptVars, List.map_cons, fOrList]; rw [valNatAdd_nat, valFVarSafe_nat, ih]; rfl
  have hMux : valFAndList (valRangeMap (valMuxRound Q) (unaryVal D)
      (.cons (natToVal V) (.cons (unaryVal (2 * S + 1)) (.cons (unaryVal Wcfg) (natToVal Wcfg))))) =
      formulaToVal (fAndList ((List.range D).map (fMuxRound V Q S))) := by
    rw [valRangeMap_eq formulaToVal _ (fMuxRound V Q S) _ _ (fun s => by
      dsimp only [valMuxRound, valFst, valSnd]
      simp only [valNatMul_nat, valNatAdd_nat, valNatSucc_nat, (valRP_nat Wcfg s).1, (valRP_nat Wcfg s).2,
        valFVarSafe_nat]
      apply valFAndVec_eq; simp only [List.map_cons, List.map_nil]
      rw [valFValidCfg_eq, valFCfgEq_eq, valFCfgEq_eq, valFCfgEq_eq, valFCfgEq_eq]; rfl),
      valSpineLen_unaryVal, valFAndList_list]
  have hBase : valSavitchBase p (natToVal V) (unaryVal (2 * S)) (unaryVal (2 * S + 1)) (unaryVal (S - 1))
      (natToVal S) (unaryVal Wcfg) (natToVal (roundPair Wcfg D).1) (natToVal (roundPair Wcfg D).2) =
      formulaToVal (fBaseReach p V S (roundPair Wcfg D).1 (roundPair Wcfg D).2) := by
    dsimp only [valSavitchBase, fBaseReach]; rw [valFCfgEq_eq]; congr 1
    induction (progRules p) with | nil => rfl | cons r _ ih =>
      rw [valRulesOf, List.map_cons, fOrList]; rw [valRuleForm_eq Q r, ih]; rfl
  dsimp only [valSavitchQuery]; rw [hx1U, hsU, hdU, hwU, valAppend_unary, hsM1U, valAppend_unary,
    show S + S = 2 * S by ring, show Val.nil.cons (unaryVal (2 * S)) = unaryVal (2 * S + 1) from rfl,
    show unaryVal (Wcfg + Wcfg) = unaryVal (2 * Wcfg) from by rw [show Wcfg + Wcfg = 2 * Wcfg by ring],
    hrp, hqs, valListLen_word, valListLen_eq, valSpineLen_unaryVal, valListLen_eq, valSpineLen_unaryVal,
    valListLen_eq, valSpineLen_unaryVal, (valRP_nat Wcfg D).1, (valRP_nat Wcfg D).2]
  rw [hInit, valFValidCfg_eq, hAcc, hMux, hBase]
  have hf_eq : valFAndVec ([fInitCfg V Q S x, fValidCfg V Q S Wcfg, fAcceptCfg p V S Wcfg,
      fAndList ((List.range D).map (fMuxRound V Q S)),
      fBaseReach p V S (roundPair Wcfg D).1 (roundPair Wcfg D).2].map formulaToVal) =
      formulaToVal (savitchQBF p cS dS tC x).2 := by
    rw [valFAndVec_eq _ _ rfl]; rfl
  simp only [List.map_cons, List.map_nil] at hf_eq
  have hq1 : savitchPrefix Wcfg D = (savitchQBF p cS dS tC x).1 := rfl
  set E := (SelfReduciblePSPACE.encodeQBF (savitchQBF p cS dS tC x).1 (savitchQBF p cS dS tC x).2).length
  rw [hf_eq, hq1, valEncodeQBF_eq (savitchQBF p cS dS tC x).1 (savitchQBF p cS dS tC x).2, valReplicateBy_nil,
    valSpineLen_wordToVal, show Val.cons .nil (unaryVal E) = unaryVal (E + 1) from rfl, valUnaryProd_unary,
    valUnaryProd_unary, show 30 * ((E + 1) * (E + 1)) = 30 * (E + 1) ^ 2 by ring]
  exact valQbfRootQuery_eq (shamirHdrLen_le _)
private theorem vp_valUnaryProdOf {u v : Val → Val} (hu : ValPolyComp u) (hv : ValPolyComp v) :
    ValPolyComp (fun a => valUnaryProd (u a) (v a)) := vp_map2 vp_valUnaryProd hu hv
private theorem vp_valFConjOf {u v : Val → Val} (hu : ValPolyComp u) (hv : ValPolyComp v) :
    ValPolyComp (fun a => valFConj (u a) (v a)) := vp_pair (vp_pair (vp_const UniformEPrMANearMaxShamir.valTrue) hu) hv
private theorem vp_valFDisjOf {u v : Val → Val} (hu : ValPolyComp u) (hv : ValPolyComp v) :
    ValPolyComp (fun a => valFDisj (u a) (v a)) :=
  vp_comp vp_valFNeg (vp_valFConjOf (vp_comp vp_valFNeg hu) (vp_comp vp_valFNeg hv))
private theorem vp_valInitCfg (Q : Nat) {V sU sN : Val → Val}
    (hV : ValPolyComp V) (hsU : ValPolyComp sU) (hsN : ValPolyComp sN) :
    ValPolyComp (fun a => valInitCfg Q (V a) (sU a) (sN a) a) := by
  have hp1 : ValPolyComp (fun a => valInitQList (V a) (List.range Q)) := by
    induction (List.range Q) with | nil => exact vp_const valFTrue | cons q _ ih =>
      dsimp only [valInitQList]; by_cases h : q = 0 <;> simp only [h, ↓reduceIte]
      · exact vp_valFConjOf (vp_map2 vp_valFVarSafe hV (vp_const (natToVal 0))) ih
      · exact vp_valFConjOf (vp_comp vp_valFNeg (vp_map2 vp_valFVarSafe hV (vp_const (natToVal q)))) ih
  let mkQ (k : Nat) := vp_valFSymEq k hV (vp_const (natToVal Q))
  have hp2_cons : ValPolyComp (fun a => match valFst a with
      | .nil => valFSymEq 1 (V a) (natToVal Q) | .cons _ _ => valFSymEq 2 (V a) (natToVal Q)) :=
    vp_ite vp_fst (mkQ 2) (mkQ 1)
  have hp2 : ValPolyComp (fun a => match a with
      | .nil => valFSymEq 0 (V a) (natToVal Q) | .cons h _ => match h with
        | .nil => valFSymEq 1 (V a) (natToVal Q) | .cons _ _ => valFSymEq 2 (V a) (natToVal Q)) :=
    valPolyComp_congr (fun a => by cases a with | nil => rfl | cons h _ => cases h <;> rfl)
      (vp_ite vp_id hp2_cons (mkQ 0))
  have hp3 := vp_comp vp_valFAndList (vp_valRangeMap (vp_valFSymEq 0 vp_snd (vp_map2 vp_valNatAdd
    (vp_const (natToVal (Q + 2))) (vp_map2 vp_valNatMul (vp_const (natToVal 2)) vp_fst))) hsU hV)
  have hp4_item : ValPolyComp (fun z => let c := valSnd z; let off := valNatAdd (.cons (natToVal (Q + 2))
      (valNatAdd (.cons (valNatMul (.cons (natToVal 2) (valFst (valSnd c))))
        (valNatMul (.cons (natToVal 2) (valFst z))))))
      let res := valListGetDN (valSnd (valSnd c)) (valFst z) (.cons .nil (.cons .nil .nil))
      match valSnd res with
      | .cons _ _ => valFSymEq 0 (valFst c) off
      | .nil => match res with | .nil => valFSymEq 1 (valFst c) off | .cons _ _ => valFSymEq 2 (valFst c) off) := by
    let off : Val → Val := fun z => valNatAdd (.cons (natToVal (Q + 2)) (valNatAdd (.cons (valNatMul (.cons
      (natToVal 2) (valFst (valSnd (valSnd z))))) (valNatMul (.cons (natToVal 2) (valFst z))))))
    have hoff : ValPolyComp off := vp_map2 vp_valNatAdd (vp_const (natToVal (Q + 2)))
      (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 2)) (vp_fstOf vp_t2))
        (vp_map2 vp_valNatMul (vp_const (natToVal 2)) vp_fst))
    have hres : ValPolyComp (fun z => valListGetDN (valSnd (valSnd (valSnd z))) (valFst z)
        (.cons .nil (.cons .nil .nil))) := valPolyComp_congr (fun _ => rfl)
      (vp_map3 vp_valListGetDN (vp_sndOf vp_t2) vp_fst (vp_const (.cons .nil (.cons .nil .nil))))
    have hnil : ValPolyComp (fun z => match valListGetDN (valSnd (valSnd (valSnd z))) (valFst z)
        (.cons .nil (.cons .nil .nil)) with
        | .nil => valFSymEq 1 (valFst (valSnd z)) (off z) | .cons _ _ => valFSymEq 2 (valFst (valSnd z)) (off z)) :=
      vp_ite hres (vp_valFSymEq 2 (vp_fstOf vp_snd) hoff) (vp_valFSymEq 1 (vp_fstOf vp_snd) hoff)
    exact valPolyComp_congr (fun z => by
        dsimp only [off]; cases valListGetDN (valSnd (valSnd (valSnd z))) (valFst z) (.cons .nil (.cons .nil .nil)) with
        | nil => rfl | cons _ tl => cases tl <;> rfl)
      (vp_ite (vp_sndOf hres) (vp_valFSymEq 0 (vp_fstOf vp_snd) hoff) hnil)
  have hp4 := vp_comp vp_valFAndList (vp_valRangeMap hp4_item hsU (vp_pair hV (vp_pair hsN vp_snd)))
  exact vp_valFConjOf hp1 (vp_valFConjOf hp2 (vp_valFConjOf hp3 (vp_valFConjOf hp4 (vp_const valFTrue))))
private theorem vp_valMuxRound (Q : Nat) : ValPolyComp (valMuxRound Q) := by
  have hsN' := vp_fst; have hVV := vp_fstOf vp_snd; have hs2 := vp_fstOf vp_t2
  have hwu := vp_fstOf (vp_sndOf vp_t2); have hwn := vp_sndOf (vp_sndOf vp_t2)
  have hmOff := vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 2)) hwn) (vp_map2 vp_valNatMul hsN'
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 3)) hwn) (vp_const (natToVal 1))))
  have hsel := vp_map2 vp_valFVarSafe hVV (vp_map2 vp_valNatAdd hmOff hwn)
  have hu' := vp_comp vp_valNatSucc (vp_map2 vp_valNatAdd hmOff hwn); have hv' := vp_map2 vp_valNatAdd hu' hwn
  let eqCfg {u v : Val → Val} := vp_valFCfgEq hVV hwu (uOff := u) (vOff := v)
  let fImpl {u v : Val → Val} (hu : ValPolyComp u) (hv : ValPolyComp v) := vp_valFDisjOf (vp_comp vp_valFNeg hu) hv
  exact vp_valFConjOf (vp_valFValidCfg Q hVV hs2 hmOff) (vp_valFConjOf
    (fImpl (vp_comp vp_valFNeg hsel) (vp_valFConjOf (eqCfg hu' (vp_valRP hwn hsN').1) (eqCfg hv' hmOff)))
    (vp_valFConjOf (fImpl hsel (vp_valFConjOf (eqCfg hu' hmOff) (eqCfg hv' (vp_valRP hwn hsN').2)))
      (vp_const valFTrue)))
private theorem vp_valQbfPack {qs f : Val → Val} (hqs : ValPolyComp qs) (hf : ValPolyComp f) :
    ValPolyComp (fun a => let e1U := .cons .nil (valReplicateBy (valEncodeQBF (qs a) (f a)) .nil)
      valQbfRootQuery (valUnaryProd (unaryVal 30) (valUnaryProd e1U e1U)) (qs a) (f a)) := by
  have he1U := vp_pair (vp_const .nil) (vp_map2 vp_valReplicateBy (vp_map2 vp_valEncodeQBF hqs hf) (vp_const .nil))
  exact vp_map3 vp_valQbfRootQuery (vp_valUnaryProdOf (vp_const (unaryVal 30)) (vp_valUnaryProdOf he1U he1U)) hqs hf
private theorem vp_valSavitchQuery (p : BinaryMachine.Program) (cS dS tC : Nat) :
    ValPolyComp (valSavitchQuery p cS dS tC) := by
  let Q := p.length + 1; let fx1U (a : Val) := Val.cons .nil (valReplicateBy a .nil)
  let fsU (a : Val) := valAppend (valUnaryProd (unaryVal cS) (valUnaryPow dS (fx1U a))) (fx1U a)
  let fsN (a : Val) := valListLen (fsU a); let fdU (a : Val) := valUnaryProd (unaryVal tC) (fsU a)
  let fdN (a : Val) := valListLen (fdU a); let fs2U (a : Val) := valAppend (fsU a) (fsU a)
  let fwU (a : Val) := valAppend (unaryVal (Q + 2)) (valUnaryProd (unaryVal 4) (fsU a))
  let fwN (a : Val) := valListLen (fwU a); let fs2p1U (a : Val) := Val.cons .nil (fs2U a)
  let fsM1U (a : Val) := valSnd (fsU a); let fw2U (a : Val) := valAppend (fwU a) (fwU a)
  let frp (a : Val) := valAppend (valAppend (valReplicateBy (fwU a) UniformEPrMANearMaxShamir.valTrue)
    (.cons .nil .nil)) (valReplicateBy (fw2U a) UniformEPrMANearMaxShamir.valTrue)
  let fqs (a : Val) := valAppend (valReplicateBy (fw2U a) UniformEPrMANearMaxShamir.valTrue)
    (valFlatten (valRangeMap (fun z => valSnd z) (fdU a) (frp a)))
  let fV (a : Val) := valListLen (fqs a); let fuf (a : Val) := valRP1 (fwN a) (fdN a)
  let fvf (a : Val) := valRP2 (fwN a) (fdN a)
  have hx1U : ValPolyComp fx1U := vp_pair (vp_const .nil) (vp_map2 vp_valReplicateBy vp_id (vp_const .nil))
  have hsU : ValPolyComp fsU := vp_map2 vp_valAppend
    (vp_valUnaryProdOf (vp_const (unaryVal cS)) (vp_comp (vp_valUnaryPow dS) hx1U)) hx1U
  have hdU : ValPolyComp fdU := vp_valUnaryProdOf (vp_const (unaryVal tC)) hsU
  have hdN : ValPolyComp fdN := vp_comp vp_valListLen hdU; have hs2U : ValPolyComp fs2U := vp_map2 vp_valAppend hsU hsU
  have hwU : ValPolyComp fwU := vp_map2 vp_valAppend (vp_const (unaryVal (Q + 2)))
    (vp_valUnaryProdOf (vp_const (unaryVal 4)) hsU)
  have hsN : ValPolyComp fsN := vp_comp vp_valListLen hsU; have hwN : ValPolyComp fwN := vp_comp vp_valListLen hwU
  have hs2p1U : ValPolyComp fs2p1U := vp_pair (vp_const .nil) hs2U
  have hsM1U : ValPolyComp fsM1U := vp_sndOf hsU; have hw2U : ValPolyComp fw2U := vp_map2 vp_valAppend hwU hwU
  have hrp : ValPolyComp frp := vp_map2 vp_valAppend
    (vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy hwU (vp_const UniformEPrMANearMaxShamir.valTrue))
      (vp_const (.cons .nil .nil))) (vp_map2 vp_valReplicateBy hw2U (vp_const UniformEPrMANearMaxShamir.valTrue))
  have hqs : ValPolyComp fqs := vp_map2 vp_valAppend
    (vp_map2 vp_valReplicateBy hw2U (vp_const UniformEPrMANearMaxShamir.valTrue))
    (vp_comp vp_valFlatten (vp_valRangeMap vp_snd hdU hrp))
  have hV : ValPolyComp fV := vp_comp vp_valListLen hqs; have huf : ValPolyComp fuf := (vp_valRP hwN hdN).1
  have hvf : ValPolyComp fvf := (vp_valRP hwN hdN).2
  have hinit := vp_valInitCfg Q hV hsU hsN
  have hav : ValPolyComp (fun a => valAcceptVars (fV a) (fwN a) (haltingStates p)) := by
    induction (haltingStates p) with | nil => exact vp_const .nil | cons q _ ih =>
      dsimp only [valAcceptVars]
      exact vp_valFDisjOf (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hwN (vp_const (natToVal q)))) ih
  have hacc := vp_valFConjOf hav (vp_valFSymEq 2 hV (vp_map2 vp_valNatAdd hwN (vp_const (natToVal Q))))
  have hmux := vp_comp vp_valFAndList
    (vp_valRangeMap (vp_valMuxRound Q) hdU (vp_pair hV (vp_pair hs2p1U (vp_pair hwU hwN))))
  have hrl : ValPolyComp (fun a => valRulesOf Q (fV a) (fs2U a) (fs2p1U a) (fsM1U a) (fsN a) (fuf a) (fvf a)
      (progRules p)) := by
    induction (progRules p) with | nil => exact vp_const .nil | cons r _ ih =>
      dsimp only [valRulesOf]; exact vp_valFDisjOf (vp_valRuleForm Q r hV hs2U hs2p1U hsM1U hsN huf hvf) ih
  have hbase := vp_valFDisjOf (vp_valFCfgEq hV hwU huf hvf) hrl
  have hf := vp_valFConjOf hinit (vp_valFConjOf (vp_valFValidCfg Q hV hs2p1U hwN)
    (vp_valFConjOf hacc (vp_valFConjOf hmux (vp_valFConjOf hbase (vp_const valFTrue)))))
  exact vp_valQbfPack hqs hf
/-- Every physical `BMPSpaceWitness L` reduces via a `CorePolyTimeFn` Savitch-QBF reduction to `tvQBF`. -/
theorem bmPSpaceWitness_reduces_to_tvQBF {L : Word → Bool} (w : BMPSpaceWitness L) :
    ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, L x = tvQBF (f x) := by
  let f : Word → Word := fun x => let q := savitchQBF w.prog w.spaceCoeff w.spaceDeg w.timeCoeff x
    qbfRootQuery (30 * ((SelfReduciblePSPACE.encodeQBF q.1 q.2).length + 1) ^ 2) q.1 q.2
  refine ⟨f, (corePolyTimeFn_iff_bmPolyTimeFn f).mpr ?_, fun x => ?_⟩
  · obtain ⟨P, Ct, Kt, Cm, Km, _, _, hP⟩ := rprog_of_valPolyComp_word
      (vp_valSavitchQuery w.prog w.spaceCoeff w.spaceDeg w.timeCoeff)
      (valSavitchQuery_eq w.prog w.spaceCoeff w.spaceDeg w.timeCoeff)
    refine bmPolyTimeFn_of_rprog P Ct Kt Cm Km fun x => ?_; obtain ⟨t, m, ht, hm, hrr⟩ := hP x
    rw [← initRState9_eq_setR10 x] at hrr; exact ⟨t, m, _, ht, hm, hrr, rfl⟩
  · rw [tvQBF_qbfRootQuery_eq (shamirHdrLen_le _)]; obtain ⟨t, ht, fin, hex, _, hmid, hh⟩ := w.spec x
    exact (savitchQBF_eval_eq w.prog w.spaceCoeff w.spaceDeg w.timeCoeff x (L x) ⟨t, ht, fin, hex, hmid, hh⟩).symm
/-- **Checkable `PSPACE` Collapse (`BFT 1998`):** if `tvQBF ∈ P/poly`, then `PSPACE ⊆ MA`. -/
theorem pspace_subset_ppoly_implies_pspace_subset_ma (hP : InPPoly tvQBF) :
    ∀ L : Word → Bool, BFTNonrelativizingMAExpCore.InBM_PSPACE L → BFTNonrelativizingMAExpCore.InBM_MA L := fun _ ⟨w⟩ =>
  let ⟨_, hf, hred⟩ := bmPSpaceWitness_reduces_to_tvQBF w
  PNP.MerlinArthurProofSystems.maProofSystem_precomp_corePolyTimeFn hf hred (tvQBF_inBM_MA_of_inPPoly hP)
end PSpaceToTvQbfAndCollapse
/-! ## Section 3: Main Buhrman–Fortnow–Thierauf (`1998`) Theorems -/
/-- **Main BFT (`1998`) Theorem (`MA_EXP ⊄ P/poly`, `0` hypotheses):** ∃ `L ∈ InBM_MAExp`, `¬ InPPoly L`. -/
theorem bft_1998_maexp_not_subset_ppoly : ∃ L : Word → Bool, InBM_MAExp L ∧ ¬ InPPoly L :=
  letI := Classical.propDecidable (InPPoly tvQBF)
  if h : InPPoly tvQBF then
    let ⟨L, hExp, hnotP⟩ := expspace_not_subset_ppoly
    ⟨L, padding_pspace_subset_ma_implies_expspace_subset_maexp
      (pspace_subset_ppoly_implies_pspace_subset_ma h) L hExp, hnotP⟩
  else ⟨tvQBF, pspace_subset_maexp tvQBF_inBM_PSPACE, h⟩
/-- **Fixed-Polynomial BFT (`1998`) Theorem:** every degree `k` fails for some `L ∈ InBM_MAExp`. -/
theorem bft_1998_maexp_not_subset_fixed_poly_size (k : Nat) : ∃ L : Word → Bool, InBM_MAExp L ∧ ¬ InFixedPolySize L k :=
  let ⟨L, hMA, hnotP⟩ := bft_1998_maexp_not_subset_ppoly
  ⟨L, hMA, fun hk => hnotP ((inPPoly_iff_exists_inFixedPolySize L).mpr ⟨k, hk⟩)⟩
end PNP.BFTMAExpNotInPPolyTheorem
