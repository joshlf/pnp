import PNP.UniformOUHLooseCertCompile

/-!
# Loose `prOUH` Tower Verification Compiler and Shared Stack-Block Helpers

This module compiles the loose `OptP` verification tower `optVerifyTowerFn` of Edward A. Hirsch
(*A note on input-oblivious unambiguous hierarchies*, `ECCC TR26-352`, Nov 22, 2026) into a
uniform clocked `BinaryMachine.Program` (`compileOptVerifyTower`) and exports the shared
46-register `StackBlock` slot-unpacking and zip-append subroutines used by
`PNP.UniformOUHLooseDecide`.
-/

namespace PNP.UniformOUHLooseMain

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy
open PNP.UniformOUP
open PNP.UniformOUHHierarchy
open PNP.UniformOUHCollapse
open PNP.UniformOUHMainTheorems
open PNP.UniformOUHTallyCollapse
open PNP.UniformOUHTallyClosure
open PNP.UniformOUHCanonicalCollapse
open PNP.UniformOUHCanonicalOptP
open PNP.UniformOUHCanonicalEquiv
open PNP.UniformOUHLooseOptP
open PNP.UniformOUHLooseOptPSound
open PNP.UniformOUHLooseCollapse
open PNP.UniformOUHLooseEvaluators
open PNP.UniformOUHLooseTreeExtract
open PNP.UniformOUHLooseEvalTrees
open PNP.UniformOUHLooseCertStep
open PNP.UniformOUHLooseCertCompile

/-! ## Section 1: Compiled `optVerifyTower` and Shared Stack-Block Subroutines -/

section CompileOptVerifyTower

/-- Length of an all-empty encoded tower slice. -/
lemma encTowerEmpty_len :
    ∀ m : Nat, (encTowerS (List.replicate m [])).length = m
  | 0 => rfl
  | m + 1 => by
      simp only [List.replicate_succ, encTowerS, pairPacket_length, List.length_nil]
      have ih := encTowerEmpty_len m
      omega

private lemma appendEncWordList_len_le :
    ∀ (bd : Nat) (d s : Word), d.length ≤ bd →
      (appendEncWordList d s).length ≤ d.length + s.length
  | 0, d, s, hd => by
      have hnil : d = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hf : (unpackPairProof []).isSome = false := by
        simp [unpackPairProof, SATCertificate.parseUnary]
      rw [appendEncWordList]
      simp [hf]
  | bd + 1, d, s, hd => by
      cases hu : unpackPairProof d with
      | none =>
          rw [appendEncWordList]
          simp [hu]
      | some pr =>
          rcases pr with ⟨h, t⟩
          have his : (unpackPairProof d).isSome = true := by simp [hu]
          have hget : (unpackPairProof d).get his = (h, t) := (Option.eq_some_iff_get_eq.mp hu).2
          have heq := unpackPairProof_eq_pair' hu
          have htl : t.length ≤ bd := by rw [heq, pairPacket_length] at hd; omega
          have hrec := appendEncWordList_len_le bd t s htl
          rw [appendEncWordList]
          simp only [his, ↓reduceDIte, hget, pairPacket_length]
          rw [heq, pairPacket_length]
          omega

/-- Length bound for `encZipAppend` over encoded tower slices. -/
lemma encZipAppend_len_le :
    ∀ (m : Nat) (dEnc sEnc : Word),
      (encZipAppend m dEnc sEnc).length ≤ dEnc.length + sEnc.length
  | 0, _, _ => by simp [encZipAppend]
  | m + 1, dEnc, sEnc => by
      dsimp only [encZipAppend]
      cases hud : unpackPairProof dEnc with
      | none => simp
      | some prd =>
          rcases prd with ⟨dHd, dTl⟩
          cases hus : unpackPairProof sEnc with
          | none => simp
          | some prs =>
              rcases prs with ⟨sHd, sTl⟩
              have heqd := unpackPairProof_eq_pair' hud
              have heqs := unpackPairProof_eq_pair' hus
              have happ := appendEncWordList_len_le dHd.length dHd sHd le_rfl
              have hrec := encZipAppend_len_le m dTl sTl
              rw [pairPacket_length, heqd, heqs, pairPacket_length, pairPacket_length]
              omega

/-- Length bound for extracted left/right certificate trees inside a slot body. -/
lemma tree1_tree2_len_le {slotBody payload pad x p1 cert1 p2 cert2 p3 tree1 tree2 : Word}
    (h1 : unpackPairProof slotBody = some (payload, pad))
    (h2 : unpackPairProof payload = some (x, p1))
    (h3 : unpackPairProof p1 = some (cert1, p2))
    (h4 : unpackPairProof p2 = some (cert2, p3))
    (h5 : unpackPairProof p3 = some (tree1, tree2)) :
    tree1.length + tree2.length ≤ slotBody.length := by
  have e1 := unpackPairProof_eq_pair' h1
  have e2 := unpackPairProof_eq_pair' h2
  have e3 := unpackPairProof_eq_pair' h3
  have e4 := unpackPairProof_eq_pair' h4
  have e5 := unpackPairProof_eq_pair' h5
  rw [e1, pairPacket_length, e2, pairPacket_length, e3, pairPacket_length,
    e4, pairPacket_length, e5, pairPacket_length]
  omega

/-- Length bound on all unpacked components of a round slot body. -/
lemma slotBody_all_parts_len_le {slotBody payload pad x p1 cert1 p2 cert2 p3 tree1 tree2 : Word}
    (h1 : unpackPairProof slotBody = some (payload, pad))
    (h2 : unpackPairProof payload = some (x, p1))
    (h3 : unpackPairProof p1 = some (cert1, p2))
    (h4 : unpackPairProof p2 = some (cert2, p3))
    (h5 : unpackPairProof p3 = some (tree1, tree2)) :
    x.length + cert1.length + cert2.length + tree1.length + tree2.length ≤ slotBody.length := by
  have e1 := unpackPairProof_eq_pair' h1
  have e2 := unpackPairProof_eq_pair' h2
  have e3 := unpackPairProof_eq_pair' h3
  have e4 := unpackPairProof_eq_pair' h4
  have e5 := unpackPairProof_eq_pair' h5
  rw [e1, pairPacket_length, e2, pairPacket_length, e3, pairPacket_length,
    e4, pairPacket_length, e5, pairPacket_length]
  omega

private lemma wordLexLt_irrefl' : ∀ w : Word, wordLexLt w w = false
  | [] => rfl
  | b :: ws => by cases b <;> simp [wordLexLt, wordLexLt_irrefl' ws]

/-- Every nonempty fixed-length Boolean predicate admits a lexicographically maximal accepting word. -/
lemma exists_lexMax_accepted' (len : Nat) (P : Word → Bool)
    (hnonempty : ∃ a₀ : Word, a₀.length = len ∧ P a₀ = true) :
    ∃ a : Word, a.length = len ∧ P a = true ∧
      ∀ b : Word, b.length = len → wordLexLt a b = true → P b = false := by
  have hL : ∀ {xs : List Word}, xs ≠ [] → (∀ y ∈ xs, y.length = len ∧ P y = true) →
      ∃ a ∈ xs, ∀ b ∈ xs, wordLexLt a b = false := by
    intro xs hne hvalid
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons hd tl ih =>
        cases tl with
        | nil =>
            refine ⟨hd, List.mem_cons_self, fun b hb => ?_⟩
            simp only [List.mem_singleton] at hb
            rw [hb]; exact wordLexLt_irrefl' hd
        | cons y tl' =>
            obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
              (fun z hz => hvalid z (List.mem_cons_of_mem _ hz))
            by_cases hlt : wordLexLt m hd = true
            · refine ⟨hd, List.mem_cons_self, fun b hb => ?_⟩
              rcases List.mem_cons.mp hb with hbh | hbtl
              · rw [hbh]; exact wordLexLt_irrefl' hd
              · by_contra hxb
                have hxb' : wordLexLt hd b = true := by cases h : wordLexLt hd b <;> simp_all
                have hmb := wordLexLt_trans hlt hxb'
                have hmbF := hm_max b hbtl
                rw [hmb] at hmbF; cases hmbF
            · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun b hb => ?_⟩
              rcases List.mem_cons.mp hb with hbh | hbtl
              · rw [hbh]; cases h : wordLexLt m hd <;> simp_all
              · exact hm_max b hbtl
  let L := (wordsOfLen len).filter P
  have hLne : L ≠ [] := by
    intro heq
    rcases hnonempty with ⟨a₀, hl0, hP0⟩
    have hm : a₀ ∈ L := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff len a₀).mpr hl0, hP0⟩
    rw [heq] at hm; cases hm
  obtain ⟨a, ha_mem, ha_max⟩ := hL hLne (fun y hy => by
    have hf := List.mem_filter.mp hy
    exact ⟨(mem_wordsOfLen_iff len y).mp hf.1, hf.2⟩)
  have ha_f := List.mem_filter.mp ha_mem
  refine ⟨a, (mem_wordsOfLen_iff len a).mp ha_f.1, ha_f.2, fun b hbl hlt => ?_⟩
  cases hPb : P b with
  | false => rfl
  | true =>
      have hb_mem : b ∈ L := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff len b).mpr hbl, hPb⟩
      have hF := ha_max b hb_mem
      rw [hlt] at hF; cases hF

/-- Register `vtZ` in the 46-register tower compiler state. -/
abbrev vtZ      : Fin 46 := ⟨12, by omega⟩
/-- Register `vtAcc` in the 46-register tower compiler state. -/
abbrev vtAcc    : Fin 46 := ⟨13, by omega⟩
/-- Register `vtS` in the 46-register tower compiler state. -/
abbrev vtS      : Fin 46 := ⟨14, by omega⟩
/-- Register `vtRem` in the 46-register tower compiler state. -/
abbrev vtRem    : Fin 46 := ⟨15, by omega⟩
/-- Register `vtRCtr` in the 46-register tower compiler state. -/
abbrev vtRCtr   : Fin 46 := ⟨16, by omega⟩
/-- Register `vtSlotW` in the 46-register tower compiler state. -/
abbrev vtSlotW  : Fin 46 := ⟨17, by omega⟩
/-- Register `vtSlot` in the 46-register tower compiler state. -/
abbrev vtSlot   : Fin 46 := ⟨18, by omega⟩
/-- Register `vtPay` in the 46-register tower compiler state. -/
abbrev vtPay    : Fin 46 := ⟨19, by omega⟩
/-- Register `vtPad` in the 46-register tower compiler state. -/
abbrev vtPad    : Fin 46 := ⟨20, by omega⟩
/-- Register `vtX` in the 46-register tower compiler state. -/
abbrev vtX      : Fin 46 := ⟨21, by omega⟩
/-- Register `vtC1` in the 46-register tower compiler state. -/
abbrev vtC1     : Fin 46 := ⟨22, by omega⟩
/-- Register `vtC2` in the 46-register tower compiler state. -/
abbrev vtC2     : Fin 46 := ⟨23, by omega⟩
/-- Register `vtT1` in the 46-register tower compiler state. -/
abbrev vtT1     : Fin 46 := ⟨24, by omega⟩
/-- Register `vtT2` in the 46-register tower compiler state. -/
abbrev vtT2     : Fin 46 := ⟨25, by omega⟩
/-- Register `vtD` in the 46-register tower compiler state. -/
abbrev vtD      : Fin 46 := ⟨26, by omega⟩
/-- Register `vtCT` in the 46-register tower compiler state. -/
abbrev vtCT     : Fin 46 := ⟨27, by omega⟩
/-- Register `vtBC` in the 46-register tower compiler state. -/
abbrev vtBC     : Fin 46 := ⟨28, by omega⟩
/-- Register `vtXBC` in the 46-register tower compiler state. -/
abbrev vtXBC    : Fin 46 := ⟨29, by omega⟩
/-- Register `vtSD` in the 46-register tower compiler state. -/
abbrev vtSD     : Fin 46 := ⟨30, by omega⟩
/-- Register `vtArg` in the 46-register tower compiler state. -/
abbrev vtArg    : Fin 46 := ⟨31, by omega⟩
/-- Register `vtOut` in the 46-register tower compiler state. -/
abbrev vtOut    : Fin 46 := ⟨32, by omega⟩
/-- Register `vtIdx` in the 46-register tower compiler state. -/
abbrev vtIdx    : Fin 46 := ⟨33, by omega⟩
/-- Register `vtWTmp` in the 46-register tower compiler state. -/
abbrev vtWTmp   : Fin 46 := ⟨34, by omega⟩
/-- Register `vtWCall` in the 46-register tower compiler state. -/
abbrev vtWCall  : Fin 46 := ⟨35, by omega⟩
/-- Register `vtScr` in the 46-register tower compiler state. -/
abbrev vtScr    : Fin 46 := ⟨36, by omega⟩
/-- Register `vtScr2` in the 46-register tower compiler state. -/
abbrev vtScr2   : Fin 46 := ⟨37, by omega⟩
/-- Register `vtBase` in the 46-register tower compiler state. -/
abbrev vtBase   : Fin 46 := ⟨38, by omega⟩
/-- Register `vtPow` in the 46-register tower compiler state. -/
abbrev vtPow    : Fin 46 := ⟨39, by omega⟩
/-- Register `vtOut1` in the 46-register tower compiler state. -/
abbrev vtOut1   : Fin 46 := ⟨40, by omega⟩
/-- Register `vtOut2` in the 46-register tower compiler state. -/
abbrev vtOut2   : Fin 46 := ⟨41, by omega⟩
/-- Register `vtTmpRev` in the 46-register tower compiler state. -/
abbrev vtTmpRev : Fin 46 := ⟨42, by omega⟩
/-- Register `vtFlag` in the 46-register tower compiler state. -/
abbrev vtFlag   : Fin 46 := ⟨43, by omega⟩
/-- Register `vtCnt` in the 46-register tower compiler state. -/
abbrev vtCnt    : Fin 46 := ⟨44, by omega⟩
/-- Register `vtBool` in the 46-register tower compiler state. -/
abbrev vtBool   : Fin 46 := ⟨45, by omega⟩

/-- Cleanliness invariant on the 46-register tower stack-block state. -/
def VTClean (z sEnc rem rCtr slotW : Word) (st : SBState 46) : Prop :=
  st vtZ = z ∧ st vtS = sEnc ∧ st vtRem = rem ∧ st vtRCtr = rCtr ∧ st vtSlotW = slotW ∧
  ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW → st r = []

/-- Under `VTClean`, all low scratch registers below index 12 are empty. -/
lemma vtClean_lt12 {z sEnc rem rCtr slotW : Word} {st : SBState 46}
    (h : VTClean z sEnc rem rCtr slotW st) : ∀ r : Fin 46, r.val < 12 → st r = [] :=
  fun r hr => h.2.2.2.2.2 r (by simp [vtZ]; omega) (by simp [vtS]; omega)
    (by simp [vtRem]; omega) (by simp [vtRCtr]; omega) (by simp [vtSlotW]; omega)

/-- Distinctness between registers below index 12 and workspace registers at index 12 or above. -/
lemma vt_lt12_ne {r x : Fin 46} (hr : r.val < 12) (hx : 12 ≤ x.val) : r ≠ x :=
  fun h => by rw [h] at hr; omega

/-- Value distinctness between registers below index 12 and index 12 or above. -/
lemma vt_lt12_val_ne {r x : Fin 46} (hr : r.val < 12) (hx : 12 ≤ x.val) : r.val ≠ x.val :=
  fun h => by omega

/-- Under `VTClean`, every register outside the 5 live loop registers is empty. -/
lemma vtClean_other {z sEnc rem rCtr slotW : Word} {st : SBState 46}
    (h : VTClean z sEnc rem rCtr slotW st) {r : Fin 46}
    (h1 : r.val ≠ 12) (h2 : r.val ≠ 14) (h3 : r.val ≠ 15) (h4 : r.val ≠ 16) (h5 : r.val ≠ 17) :
    st r = [] :=
  h.2.2.2.2.2 r (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e))
    (fun e => h3 (congrArg Fin.val e)) (fun e => h4 (congrArg Fin.val e))
    (fun e => h5 (congrArg Fin.val e))

private def vtUnpackSlotTail (checkX : Bool) : StackBlock 46 2 :=
  let chkX : StackBlock 46 2 :=
    if checkX then
      sbSeq1 (sbPushLenOnes 46 vtZ vtOut1 vtScr)
        (sbSeq1 (sbPushLenOnes 46 vtX vtOut2 vtScr) (sbUnaryEqClean 46 vtOut1 vtOut2 vtScr))
    else sbRet 0
  let unpackRest : StackBlock 46 2 :=
    sbSeq2 (sbUnpackPairTotal 46 vtSlot vtC1 vtPay vtScr)
      (sbSeq2 (sbUnpackPairTotal 46 vtPay vtC2 vtSlot vtScr)
        (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtT1 vtT2 vtScr) (sbRet 0) (sbRet 1))
        (sbRet 1))
      (sbRet 1)
  sbSeq2 (sbUnpackPairTotal 46 vtPay vtX vtSlot vtScr)
    (sbSeq2 chkX (if checkX then unpackRest else sbSeq1 (sbClear 46 vtX) unpackRest) (sbRet 1))
    (sbRet 1)

/-- Unpacks one round slot from `vtRem` into payload/certificate/tree registers. -/
def vtUnpackSlot (checkPad checkX : Bool) : StackBlock 46 2 :=
  let chkPad : StackBlock 46 2 :=
    if checkPad then sbAllFalseDestr 46 vtPad vtFlag
    else sbSeq1 (sbClear 46 vtPad) (sbRet 0)
  sbSeq1 (sbCopyWord 46 vtSlotW vtCnt vtScr)
    (sbSeq2 (sbPopBits 46 vtCnt vtRem vtTmpRev vtScr)
      (sbSeq1 (sbRevInto 46 vtTmpRev vtSlot)
        (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtPay vtPad vtScr)
          (sbSeq2 chkPad (vtUnpackSlotTail checkX) (sbRet 1))
          (sbRet 1)))
      (sbRet 1))

private lemma vtUnpackSlotTail_spec (checkX : Bool)
    (st : SBState 46) (z payload : Word)
    (hZ : st vtZ = z) (hPay : st vtPay = payload)
    (hZero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
      r ≠ vtPay → st r = []) :
    let okCond :=
      match unpackPairProof payload with
      | none => none
      | some (x, p1) =>
          if checkX && x.length != z.length then none
          else match unpackPairProof p1 with
            | none => none
            | some (cert1, p2) =>
                match unpackPairProof p2 with
                | none => none
                | some (cert2, p3) =>
                    match unpackPairProof p3 with
                    | none => none
                    | some (tree1, tree2) => some (x, cert1, cert2, tree1, tree2)
    match okCond with
    | none =>
        ∃ st', SB (vtUnpackSlotTail checkX) st 1 st' (80 * (payload.length + z.length + 2)) ∧
          st' vtZ = z ∧ st' vtS = st vtS ∧ st' vtAcc = st vtAcc ∧
          st' vtArg = st vtArg ∧ st' vtScr = st vtScr ∧
          ∀ r : Fin 46, r.val < 12 → st' r = []
    | some (x, cert1, cert2, tree1, tree2) =>
        ∃ st', SB (vtUnpackSlotTail checkX) st 0 st' (80 * (payload.length + z.length + 2)) ∧
          st' vtZ = z ∧ st' vtS = st vtS ∧ st' vtRem = st vtRem ∧
          st' vtRCtr = st vtRCtr ∧ st' vtSlotW = st vtSlotW ∧
          st' vtX = (if checkX then x else []) ∧
          st' vtC1 = cert1 ∧ st' vtC2 = cert2 ∧ st' vtT1 = tree1 ∧ st' vtT2 = tree2 ∧
          ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
            r ≠ vtX → r ≠ vtC1 → r ≠ vtC2 → r ≠ vtT1 → r ≠ vtT2 → st' r = [] := by
  have hArg0 : st vtArg = [] :=
    hZero vtArg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hScr0 : st vtScr = [] :=
    hZero vtScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz0 : ∀ r : Fin 46, r.val ≠ 12 → r.val ≠ 14 → r.val ≠ 15 → r.val ≠ 16 → r.val ≠ 17 →
      r.val ≠ 19 → st r = [] := fun r h1 h2 h3 h4 h5 h6 =>
    hZero r (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e))
      (fun e => h3 (congrArg Fin.val e)) (fun e => h4 (congrArg Fin.val e))
      (fun e => h5 (congrArg Fin.val e)) (fun e => h6 (congrArg Fin.val e))
  have e1 := sb_unpackPairTotal (k := 46) (pkt := vtPay) (rU := vtX) (rV := vtSlot) (rScr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
    (hz0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hz0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hz0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hPay] at e1
  rcases e1 with ⟨s1, hs1, h1s, h1n⟩
  cases huP : unpackPairProof payload with
  | none =>
      rw [huP] at hs1; dsimp only at hs1
      have hs1_eq := h1n huP; subst hs1_eq
      refine ⟨sbUpd st vtPay [], sb_weaken (sb_seq2_1 hs1 (sb_ret 1 _)) (by omega),
        by rw [sbUpd_val_ne _ _ (by decide), hZ], by rw [sbUpd_val_ne _ _ (by decide)],
        by rw [sbUpd_val_ne _ _ (by decide)],
        by rw [sbUpd_val_ne _ _ (by decide)],
        by rw [sbUpd_val_ne _ _ (by decide)],
        fun r hr => by
          rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide))]
          exact hZero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
            (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
            (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))⟩
  | some pP =>
      rcases pP with ⟨x, p1⟩
      have hx_len := unpackPairProof_len_le' huP
      rw [huP] at hs1
      have hs1_eq := h1s x p1 huP; subst hs1_eq
      let s1v := sbUpd (sbUpd (sbUpd st vtPay []) vtX x) vtSlot p1
      have hs1v_z : s1v vtZ = z := by
        dsimp [s1v]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hZ]
      have hs1v_x : s1v vtX = x := by
        dsimp [s1v]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1v_sl : s1v vtSlot = p1 := by dsimp [s1v]; rw [sbUpd_self]
      have hs1v_zero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
          r ≠ vtX → r ≠ vtSlot → s1v r = [] := fun r a b c d e f g => by
        dsimp [s1v]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne g), sbUpd_val_ne _ _ (Fin.val_ne_of_ne f)]
        by_cases hp : r = vtPay
        · rw [hp, sbUpd_self]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp)]; exact hZero r a b c d e hp
      have hs1v_s : s1v vtS = st vtS := by
        dsimp [s1v]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]
      have hs1v_acc : s1v vtAcc = st vtAcc := by
        dsimp [s1v]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]
      have hchk : ∃ qChk sChk,
          qChk = (if checkX && (x.length != z.length) then (1 : Fin 2) else 0) ∧
          SB (if checkX then
                sbSeq1 (sbPushLenOnes 46 vtZ vtOut1 vtScr)
                  (sbSeq1 (sbPushLenOnes 46 vtX vtOut2 vtScr) (sbUnaryEqClean 46 vtOut1 vtOut2 vtScr))
              else sbRet 0) s1v qChk sChk (14 * z.length + 14 * x.length + 30) ∧
          sChk vtZ = z ∧ sChk vtS = st vtS ∧ sChk vtRem = st vtRem ∧
          sChk vtRCtr = st vtRCtr ∧ sChk vtSlotW = st vtSlotW ∧
          sChk vtX = x ∧ sChk vtSlot = p1 ∧ sChk vtAcc = st vtAcc ∧
          ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
            r ≠ vtX → r ≠ vtSlot → sChk r = [] := by
        cases checkX with
        | false =>
            refine ⟨0, s1v, rfl, sb_weaken (sb_ret 0 s1v) (by omega), hs1v_z, hs1v_s, ?_, ?_, ?_,
              hs1v_x, hs1v_sl, hs1v_acc, hs1v_zero⟩
            all_goals simp [s1v]
        | true =>
            have hsc1 : s1v vtScr = [] := hs1v_zero _ (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
            have ep1 := sb_pushLenOnes (k := 46) (src := vtZ) (dst := vtOut1) (scr := vtScr)
              (by decide) (by decide) (by decide) s1v hsc1
            rw [hs1v_z, hs1v_zero _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), List.append_nil] at ep1
            let s2 := sbUpd s1v vtOut1 (List.replicate z.length true)
            have ep2 := sb_pushLenOnes (k := 46) (src := vtX) (dst := vtOut2) (scr := vtScr)
              (by decide) (by decide) (by decide) s2 (by simp [s2, hsc1])
            have hs2_x : s2 vtX = x := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1v_x]
            have hs2_o2 : s2 vtOut2 = [] := by
              dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide)]
              exact hs1v_zero _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            rw [hs2_x, hs2_o2, List.append_nil] at ep2
            let s3 := sbUpd s2 vtOut2 (List.replicate x.length true)
            have eqc := sb_unaryEqClean (k := 46) (rA := vtOut1) (rB := vtOut2) (rScr := vtScr)
              (by decide) (by decide) (by decide) s3 (by simp [s3, s2, hsc1])
            have hs3_o1 : s3 vtOut1 = List.replicate z.length true := by
              dsimp [s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
            have hs3_o2 : s3 vtOut2 = List.replicate x.length true := by
              dsimp [s3]; rw [sbUpd_self]
            rw [hs3_o1, hs3_o2, List.length_replicate, List.length_replicate] at eqc
            let s4 := sbUpd (sbUpd s3 vtOut1 []) vtOut2 []
            have hs4_eq : s4 = s1v := by
              funext r; dsimp [s4, s3, s2]
              by_cases h41 : r = vtOut2
              · rw [h41, sbUpd_self]; exact (hs1v_zero _ (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)).symm
              · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h41)]
                by_cases h40 : r = vtOut1
                · rw [h40, sbUpd_self]; exact (hs1v_zero _ (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide)).symm
                · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h40), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h41),
                    sbUpd_val_ne _ _ (Fin.val_ne_of_ne h40)]
            change SB (sbUnaryEqClean 46 vtOut1 vtOut2 vtScr) s3
              (if z.length == x.length then 0 else 1) s4 (6 * z.length + 4 * x.length + 14) at eqc
            have hs4_q : (if z.length == x.length then (0 : Fin 2) else 1) =
                (if true && (x.length != z.length) then 1 else 0) := by
              by_cases hzx : z.length = x.length
              · simp [hzx]
              · have hxz : x.length ≠ z.length := fun h => hzx h.symm
                simp [hzx, hxz]
            rw [hs4_q, hs4_eq] at eqc
            refine ⟨_, s1v, rfl, sb_weaken (sb_seq1 ep1 (sb_seq1 ep2 eqc)) (by omega),
              hs1v_z, hs1v_s, ?_, ?_, ?_, hs1v_x, hs1v_sl, hs1v_acc, hs1v_zero⟩
            all_goals simp [s1v]
      rcases hchk with ⟨qChk, sChk, hqChk, eChk, hCZ, hCS, hCR, hCRC, hCSW, hCX, hCSl, hCAcc, hCzero⟩
      by_cases hbad : (checkX && (x.length != z.length)) = true
      · simp only [hbad, ↓reduceIte] at hqChk ⊢; subst hqChk
        exact ⟨sChk, sb_weaken (sb_seq2_0 hs1 (sb_seq2_1 eChk (sb_ret 1 sChk))) (by omega),
          hCZ, hCS, hCAcc,
          by
            rw [hArg0]
            exact hCzero vtArg (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide),
          by
            rw [hScr0]
            exact hCzero vtScr (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide),
          fun r hr => hCzero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
            (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
            (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))⟩
      · have hbf : (checkX && (x.length != z.length)) = false := by
          cases h : checkX && (x.length != z.length) <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hqChk ⊢; subst hqChk
        have hclr : ∃ sA, sA = (if checkX then sChk else sbUpd sChk vtX []) ∧
            sA vtZ = z ∧ sA vtS = st vtS ∧ sA vtRem = st vtRem ∧
            sA vtRCtr = st vtRCtr ∧ sA vtSlotW = st vtSlotW ∧
            sA vtX = (if checkX then x else []) ∧ sA vtSlot = p1 ∧ sA vtAcc = st vtAcc ∧
            ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
              r ≠ vtX → r ≠ vtSlot → sA r = [] := by
          cases checkX with
          | true =>
              exact ⟨sChk, rfl, hCZ, hCS, hCR, hCRC, hCSW, hCX, hCSl, hCAcc, hCzero⟩
          | false =>
              let sA := sbUpd sChk vtX []
              refine ⟨sA, rfl, ?_, ?_, ?_, ?_, ?_, by simp [sA], ?_, ?_, ?_⟩
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCZ]
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCS]
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCR]
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCRC]
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCSW]
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCSl]
              · dsimp [sA]; rw [sbUpd_val_ne _ _ (by decide), hCAcc]
              · intro r a b c d e f g; dsimp [sA]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne f)]
                exact hCzero r a b c d e f g
        rcases hclr with ⟨sA, hsAeq, hAZ, hAS, hAR, hARC, hASW, hAX, hASl, hAAcc, hAzero⟩
        have eu1 := sb_unpackPairTotal (k := 46) (pkt := vtSlot) (rU := vtC1) (rV := vtPay)
          (rScr := vtScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          sA (hAzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hAzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hAzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        rw [hASl] at eu1
        rcases eu1 with ⟨su1, hsu1, hu1s, hu1n⟩
        have hwrap : ∀ {sF : SBState 46} {qF : Fin 2} {Bd : Nat},
            SB (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtC1 vtPay vtScr)
              (sbSeq2 (sbUnpackPairTotal 46 vtPay vtC2 vtSlot vtScr)
                (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtT1 vtT2 vtScr) (sbRet 0) (sbRet 1))
                (sbRet 1))
              (sbRet 1)) sA qF sF Bd →
            SB (vtUnpackSlotTail checkX) st qF sF (20 * payload.length + 30 +
              ((14 * z.length + 14 * x.length + 30) + ((2 * x.length + 3) + Bd))) := by
          intro sF qF Bd hRest
          have hTail : SB (sbSeq2
              (if checkX then
                sbSeq1 (sbPushLenOnes 46 vtZ vtOut1 vtScr)
                  (sbSeq1 (sbPushLenOnes 46 vtX vtOut2 vtScr) (sbUnaryEqClean 46 vtOut1 vtOut2 vtScr))
              else sbRet 0)
              (if checkX then
                sbSeq2 (sbUnpackPairTotal 46 vtSlot vtC1 vtPay vtScr)
                  (sbSeq2 (sbUnpackPairTotal 46 vtPay vtC2 vtSlot vtScr)
                    (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtT1 vtT2 vtScr) (sbRet 0) (sbRet 1))
                    (sbRet 1))
                  (sbRet 1)
              else
                sbSeq1 (sbClear 46 vtX)
                  (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtC1 vtPay vtScr)
                    (sbSeq2 (sbUnpackPairTotal 46 vtPay vtC2 vtSlot vtScr)
                      (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtT1 vtT2 vtScr) (sbRet 0) (sbRet 1))
                      (sbRet 1))
                    (sbRet 1)))
              (sbRet 1)) s1v qF sF ((14 * z.length + 14 * x.length + 30) + ((2 * x.length + 3) + Bd)) := by
            cases checkX with
            | true =>
                simp only [↓reduceIte] at hsAeq
                rw [← hsAeq] at eChk
                exact sb_weaken (sb_seq2_0 eChk hRest) (by omega)
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hsAeq
                have ecl' : SB (sbClear 46 vtX) sChk 0 sA (2 * x.length + 2) := by
                  have := sb_clear vtX sChk; rw [hCX, ← hsAeq] at this; exact this
                exact sb_weaken (sb_seq2_0 eChk (sb_seq1 ecl' hRest)) (by omega)
          exact sb_weaken (sb_seq2_0 hs1 hTail) (by omega)
        cases huC1 : unpackPairProof p1 with
        | none =>
            rw [huC1] at hsu1
            have hu1n' := hu1n huC1; subst hu1n'
            refine ⟨sbUpd sA vtSlot [], sb_weaken (hwrap (sb_seq2_1 hsu1 (sb_ret 1 _))) (by omega),
              by rw [sbUpd_val_ne _ _ (by decide), hAZ], by rw [sbUpd_val_ne _ _ (by decide), hAS],
              by rw [sbUpd_val_ne _ _ (by decide), hAAcc],
              by
                rw [sbUpd_val_ne _ _ (by decide), hArg0]
                exact hAzero vtArg (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide),
              by
                rw [sbUpd_val_ne _ _ (by decide), hScr0]
                exact hAzero vtScr (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide),
              fun r hr => by
                rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide))]
                exact hAzero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                  (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                  (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                  (vt_lt12_ne hr (by decide))⟩
        | some pC1 =>
            rcases pC1 with ⟨cert1, p2⟩
            have hp2_len := unpackPairProof_len_le' huC1
            rw [huC1] at hsu1
            have hs2 := hu1s cert1 p2 huC1; subst hs2
            dsimp only
            let sB := sbUpd (sbUpd (sbUpd sA vtSlot []) vtC1 cert1) vtPay p2
            have hsB_zero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
                r ≠ vtX → r ≠ vtC1 → r ≠ vtPay → sB r = [] := fun r a b c d e f g h => by
              dsimp [sB]
              rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h), sbUpd_val_ne _ _ (Fin.val_ne_of_ne g)]
              by_cases hsl : r = vtSlot
              · rw [hsl, sbUpd_self]
              · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hsl)]; exact hAzero r a b c d e f hsl
            have hBZ : sB vtZ = z := by
              dsimp [sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hAZ]
            have hBS : sB vtS = st vtS := by
              dsimp [sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hAS]
            have hBAcc : sB vtAcc = st vtAcc := by
              dsimp [sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hAAcc]
            have eu2 := sb_unpackPairTotal (k := 46) (pkt := vtPay) (rU := vtC2) (rV := vtSlot)
              (rScr := vtScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              sB (hsB_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide))
              (hsB_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide))
              (hsB_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide))
            have hBP : sB vtPay = p2 := by dsimp [sB]; rw [sbUpd_self]
            rw [hBP] at eu2
            rcases eu2 with ⟨su2, hsu2, hu2s, hu2n⟩
            cases huC2 : unpackPairProof p2 with
            | none =>
                rw [huC2] at hsu2; dsimp only
                have hu2n' := hu2n huC2; subst hu2n'
                exact ⟨sbUpd sB vtPay [],
                  sb_weaken (hwrap (sb_seq2_0 hsu1 (sb_seq2_1 hsu2 (sb_ret 1 _)))) (by omega),
                  by rw [sbUpd_val_ne _ _ (by decide), hBZ],
                  by rw [sbUpd_val_ne _ _ (by decide), hBS],
                  by rw [sbUpd_val_ne _ _ (by decide), hBAcc],
                  by
                    rw [sbUpd_val_ne _ _ (by decide), hArg0]
                    exact hsB_zero vtArg (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide),
                  by
                    rw [sbUpd_val_ne _ _ (by decide), hScr0]
                    exact hsB_zero vtScr (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide),
                  fun r hr => by
                    rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide))]
                    exact hsB_zero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                      (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                      (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                      (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))⟩
            | some pC2 =>
                rcases pC2 with ⟨cert2, p3⟩
                have hp3_len := unpackPairProof_len_le' huC2
                rw [huC2] at hsu2
                have hs3 := hu2s cert2 p3 huC2; subst hs3
                dsimp only
                let sC := sbUpd (sbUpd (sbUpd sB vtPay []) vtC2 cert2) vtSlot p3
                have hsC_zero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
                    r ≠ vtX → r ≠ vtC1 → r ≠ vtC2 → r ≠ vtSlot → sC r = [] := fun r a b c d e f g h i => by
                  dsimp [sC]
                  rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne i), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h)]
                  by_cases hp : r = vtPay
                  · rw [hp, sbUpd_self]
                  · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hp)]; exact hsB_zero r a b c d e f g hp
                have hCZ' : sC vtZ = z := by
                  dsimp [sC]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), hBZ]
                have hCS' : sC vtS = st vtS := by
                  dsimp [sC]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), hBS]
                have hCAcc' : sC vtAcc = st vtAcc := by
                  dsimp [sC]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                    sbUpd_val_ne _ _ (by decide), hBAcc]
                have eu3 := sb_unpackPairTotal (k := 46) (pkt := vtSlot) (rU := vtT1) (rV := vtT2)
                  (rScr := vtScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  sC (hsC_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide))
                  (hsC_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide))
                  (hsC_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide))
                have hCSl3 : sC vtSlot = p3 := by dsimp [sC]; rw [sbUpd_self]
                rw [hCSl3] at eu3
                rcases eu3 with ⟨su3, hsu3, hu3s, hu3n⟩
                cases huC3 : unpackPairProof p3 with
                | none =>
                    rw [huC3] at hsu3; dsimp only
                    have hu3n' := hu3n huC3; subst hu3n'
                    exact ⟨sbUpd sC vtSlot [], sb_weaken (hwrap (sb_seq2_0 hsu1 (sb_seq2_0 hsu2
                      (sb_seq2_1 hsu3 (sb_ret 1 _))))) (by omega),
                      by rw [sbUpd_val_ne _ _ (by decide), hCZ'],
                      by rw [sbUpd_val_ne _ _ (by decide), hCS'],
                      by rw [sbUpd_val_ne _ _ (by decide), hCAcc'],
                      by
                        rw [sbUpd_val_ne _ _ (by decide), hArg0]
                        exact hsC_zero vtArg (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide),
                      by
                        rw [sbUpd_val_ne _ _ (by decide), hScr0]
                        exact hsC_zero vtScr (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide) (by decide),
                      fun r hr => by
                        rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide))]
                        exact hsC_zero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                          (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                          (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                          (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
                          (vt_lt12_ne hr (by decide))⟩
                | some pC3 =>
                    rcases pC3 with ⟨tree1, tree2⟩
                    rw [huC3] at hsu3
                    have hs4 := hu3s tree1 tree2 huC3; subst hs4
                    dsimp only
                    let sD := sbUpd (sbUpd (sbUpd sC vtSlot []) vtT1 tree1) vtT2 tree2
                    refine ⟨sD, sb_weaken (hwrap (sb_seq2_0 hsu1 (sb_seq2_0 hsu2
                      (sb_seq2_0 hsu3 (sb_ret 0 sD))))) (by omega), ?_, ?_, ?_, ?_, ?_,
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hCZ']
                    · dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hCS']
                    · dsimp [sD, sC, sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hAR]
                    · dsimp [sD, sC, sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hARC]
                    · dsimp [sD, sC, sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hASW]
                    · dsimp [sD, sC, sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hAX]
                    · dsimp [sD, sC]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide)]
                      dsimp [sB]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
                    · dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide)]
                      dsimp [sC]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
                    · dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
                    · dsimp [sD]; rw [sbUpd_self]
                    · intro r a b c d e f g h i j
                      dsimp [sD]
                      rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne j), sbUpd_val_ne _ _ (Fin.val_ne_of_ne i)]
                      by_cases hsl : r = vtSlot
                      · rw [hsl, sbUpd_self]
                      · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hsl)]
                        exact hsC_zero r a b c d e f g h hsl

/-- Functional and cost specification for `vtUnpackSlot`. -/
lemma vtUnpackSlot_spec (checkPad checkX : Bool)
    (st : SBState 46) (z sEnc rem rCtr : Word) (slotW : Nat)
    (hClean : VTClean z sEnc rem rCtr (List.replicate slotW true) st) :
    let okCond :=
      if rem.length < slotW then none
      else match unpackPairProof (rem.take slotW) with
        | none => none
        | some (payload, pad) =>
            if checkPad && (pad != List.replicate pad.length false) then none
            else match unpackPairProof payload with
              | none => none
              | some (x, p1) =>
                  if checkX && x.length != z.length then none
                  else match unpackPairProof p1 with
                    | none => none
                    | some (cert1, p2) =>
                        match unpackPairProof p2 with
                        | none => none
                        | some (cert2, p3) =>
                            match unpackPairProof p3 with
                            | none => none
                            | some (tree1, tree2) => some (x, cert1, cert2, tree1, tree2)
    match okCond with
    | none =>
        ∃ st', SB (vtUnpackSlot checkPad checkX) st 1 st' (150 * (slotW + z.length + 2)) ∧
          st' vtZ = z ∧ st' vtS = sEnc ∧ st' vtAcc = [] ∧
          st' vtArg = [] ∧ st' vtScr = [] ∧ ∀ r : Fin 46, r.val < 12 → st' r = []
    | some (x, cert1, cert2, tree1, tree2) =>
        ∃ st', SB (vtUnpackSlot checkPad checkX) st 0 st' (150 * (slotW + z.length + 2)) ∧
          st' vtZ = z ∧ st' vtS = sEnc ∧ st' vtRem = rem.drop slotW ∧
          st' vtRCtr = rCtr ∧ st' vtSlotW = List.replicate slotW true ∧
          st' vtX = (if checkX then x else []) ∧
          st' vtC1 = cert1 ∧ st' vtC2 = cert2 ∧ st' vtT1 = tree1 ∧ st' vtT2 = tree2 ∧
          ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
            r ≠ vtX → r ≠ vtC1 → r ≠ vtC2 → r ≠ vtT1 → r ≠ vtT2 → st' r = [] := by
  have ec := sb_copyWord (k := 46) (src := vtSlotW) (dst := vtCnt) (scr := vtScr)
    (by decide) (by decide) (by decide) st (vtClean_other hClean (by decide) (by decide) (by decide)
      (by decide) (by decide))
  rw [hClean.2.2.2.2.1, vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide),
    List.append_nil, List.length_replicate] at ec
  let s1 := sbUpd st vtCnt (List.replicate slotW true)
  have hs1_scr : s1 vtScr = [] := by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]
    exact vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide)
  have ep := sb_popBits (k := 46) (rCnt := vtCnt) (rSrc := vtRem) (rDstRev := vtTmpRev) (rScr := vtScr)
    (by decide) s1 hs1_scr
  have hs1_cnt : s1 vtCnt = List.replicate slotW true := by dsimp [s1]; rw [sbUpd_self]
  have hs1_rem : s1 vtRem = rem := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hClean.2.2.1]
  have hs1_rev : s1 vtTmpRev = [] := by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide),
      vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [hs1_cnt, hs1_rem, hs1_rev, List.length_replicate, List.append_nil] at ep
  by_cases hlt : rem.length < slotW
  · have hns : ¬ slotW ≤ rem.length := by omega
    simp only [hlt, ↓reduceIte, hns] at ep ⊢
    let sBad := sbUpd (sbUpd (sbUpd s1 vtCnt []) vtRem []) vtTmpRev rem.reverse
    have eStep : SB (sbSeq1 (sbCopyWord 46 vtSlotW vtCnt vtScr)
        (sbSeq2 (sbPopBits 46 vtCnt vtRem vtTmpRev vtScr)
          (sbSeq1 (sbRevInto 46 vtTmpRev vtSlot)
            (sbSeq2 (sbUnpackPairTotal 46 vtSlot vtPay vtPad vtScr)
              (sbSeq2 (if checkPad then sbAllFalseDestr 46 vtPad vtFlag
                else sbSeq1 (sbClear 46 vtPad) (sbRet 0))
                (vtUnpackSlotTail checkX) (sbRet 1))
              (sbRet 1)))
          (sbRet 1))) st 1 sBad (150 * (slotW + z.length + 2)) :=
      sb_weaken (sb_seq1 ec (sb_seq2_1 ep (sb_ret 1 sBad))) (by omega)
    refine ⟨sBad, eStep,
      by dsimp [sBad, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hClean.1],
      by dsimp [sBad, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hClean.2.1],
      by
        dsimp [sBad, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        exact vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide),
      by
        dsimp [sBad, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        exact vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide),
      by
        dsimp [sBad, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        exact vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide),
      fun r hr => by
        dsimp [sBad, s1]; rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide)),
          sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide)),
          sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide)),
          sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide))]
        exact vtClean_lt12 hClean r hr⟩
  · have hle : slotW ≤ rem.length := by omega
    simp only [hlt, ↓reduceIte, hle] at ep ⊢
    simp only [List.append_nil] at ep
    let s2 := sbUpd (sbUpd (sbUpd s1 vtCnt []) vtRem (rem.drop slotW)) vtTmpRev (rem.take slotW).reverse
    have erv := sb_revInto (k := 46) (src := vtTmpRev) (dst := vtSlot) (by decide) s2
    have hs2_rev : s2 vtTmpRev = (rem.take slotW).reverse := by dsimp [s2]; rw [sbUpd_self]
    have hs2_sl : s2 vtSlot = [] := by
      dsimp [s2, s1]
      rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide)]
      exact vtClean_other hClean (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hs2_rev, hs2_sl, List.reverse_reverse, List.append_nil, List.length_reverse,
      List.length_take_of_le hle] at erv
    let s3 := sbUpd (sbUpd s2 vtTmpRev []) vtSlot (rem.take slotW)
    have hs3_zero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
        r ≠ vtSlot → s3 r = [] := fun r a b c d e f => by
      dsimp [s3]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne f)]
      by_cases htr : r = vtTmpRev
      · rw [htr, sbUpd_self]
      · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne htr)]
        dsimp [s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne htr), sbUpd_val_ne _ _ (Fin.val_ne_of_ne c)]
        by_cases hcn : r = vtCnt
        · rw [hcn, sbUpd_self]
        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hcn)]
          dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hcn)]
          exact hClean.2.2.2.2.2 r a b c d e
    have hs3_z : s3 vtZ = z := by
      dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), hClean.1]
    have hs3_s : s3 vtS = sEnc := by
      dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), hClean.2.1]
    have hs3_acc : s3 vtAcc = [] := hs3_zero _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have eu := sb_unpackPairTotal (k := 46) (pkt := vtSlot) (rU := vtPay) (rV := vtPad)
      (rScr := vtScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s3
      (hs3_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs3_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs3_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hs3_sl : s3 vtSlot = rem.take slotW := by dsimp [s3]; rw [sbUpd_self]
    rw [hs3_sl] at eu
    rcases eu with ⟨su, hsu, hus, hun⟩
    have htake_len : (rem.take slotW).length = slotW := List.length_take_of_le hle
    cases huB : unpackPairProof (rem.take slotW) with
    | none =>
        rw [huB] at hsu
        have hun' := hun huB; subst hun'
        exact ⟨sbUpd s3 vtSlot [],
          sb_weaken (sb_seq1 ec (sb_seq2_0 ep (sb_seq1 erv (sb_seq2_1 hsu (sb_ret 1 _)))))
            (by rw [htake_len]; omega),
          by rw [sbUpd_val_ne _ _ (by decide), hs3_z],
          by rw [sbUpd_val_ne _ _ (by decide), hs3_s],
          by rw [sbUpd_val_ne _ _ (by decide), hs3_acc],
          by
            rw [sbUpd_val_ne _ _ (by decide)]
            exact hs3_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          by
            rw [sbUpd_val_ne _ _ (by decide)]
            exact hs3_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          fun r hr => by
            rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr (by decide))]
            exact hs3_zero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
              (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
              (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))⟩
    | some pB =>
        rcases pB with ⟨payload, pad⟩
        have hpay_len : payload.length + pad.length ≤ slotW := by
          have := unpackPairProof_len_le' huB; omega
        rw [huB] at hsu
        have hsu_eq := hus payload pad huB; subst hsu_eq
        let s4 := sbUpd (sbUpd (sbUpd s3 vtSlot []) vtPay payload) vtPad pad
        have hs4_zero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
            r ≠ vtPay → r ≠ vtPad → s4 r = [] := fun r a b c d e f g => by
          dsimp [s4]
          rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne g), sbUpd_val_ne _ _ (Fin.val_ne_of_ne f)]
          by_cases hsl : r = vtSlot
          · rw [hsl, sbUpd_self]
          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hsl)]; exact hs3_zero r a b c d e hsl
        have hs4_z : s4 vtZ = z := by
          dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), hs3_z]
        have hs4_s : s4 vtS = sEnc := by
          dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), hs3_s]
        have hs4_rem : s4 vtRem = rem.drop slotW := by
          dsimp [s4, s3, s2]
          rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_self]
        have hs4_rctr : s4 vtRCtr = rCtr := by
          dsimp [s4, s3, s2, s1]
          rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            hClean.2.2.2.1]
        have hs4_sw : s4 vtSlotW = List.replicate slotW true := by
          dsimp [s4, s3, s2, s1]
          rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            hClean.2.2.2.2.1]
        have hs4_pay : s4 vtPay = payload := by
          dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
        have hs4_pad : s4 vtPad = pad := by dsimp [s4]; rw [sbUpd_self]
        have hpad_chk : ∃ qPad s5,
            qPad = (if checkPad && (pad != List.replicate pad.length false) then (1 : Fin 2) else 0) ∧
            SB (if checkPad then sbAllFalseDestr 46 vtPad vtFlag
                else sbSeq1 (sbClear 46 vtPad) (sbRet 0)) s4 qPad s5 (3 * pad.length + 5) ∧
            s5 vtZ = z ∧ s5 vtS = sEnc ∧ s5 vtRem = rem.drop slotW ∧
            s5 vtRCtr = rCtr ∧ s5 vtSlotW = List.replicate slotW true ∧
            s5 vtPay = payload ∧
            ∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
              r ≠ vtPay → s5 r = [] := by
          cases checkPad with
          | false =>
              have ecl := sb_clear vtPad s4
              rw [hs4_pad] at ecl
              let s5 := sbUpd s4 vtPad []
              refine ⟨0, s5, rfl, sb_weaken (sb_seq1 ecl (sb_ret 0 s5)) (by omega), ?_, ?_, ?_, ?_, ?_,
                ?_, ?_⟩
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_z]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_s]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_rem]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_rctr]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_sw]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_pay]
              · intro r a b c d e f
                by_cases hpd : r = vtPad
                · rw [hpd]; simp [s5]
                · dsimp [s5]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hpd)]; exact hs4_zero r a b c d e f hpd
          | true =>
              have eaf := sb_allFalseDestr (k := 46) (rIn := vtPad) (rFlag := vtFlag) (by decide) s4
                (hs4_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide))
              rw [hs4_pad] at eaf
              let s5 := sbUpd s4 vtPad []
              have hq : (if decide (pad = List.replicate pad.length false) then (0 : Fin 2) else 1) =
                  (if true && (pad != List.replicate pad.length false) then 1 else 0) := by
                by_cases hp : pad = List.replicate pad.length false
                · have hb : (pad == List.replicate pad.length false) = true := beq_iff_eq.mpr hp
                  have hne : (pad != List.replicate pad.length false) = false := by simp [bne, hb]
                  simp only [decide_eq_true hp, hne, Bool.and_false, ↓reduceIte]; rfl
                · have hb : (pad != List.replicate pad.length false) = true := bne_iff_ne.mpr hp
                  simp only [decide_eq_false hp, hb, Bool.and_true, ↓reduceIte]; rfl
              rw [hq] at eaf
              refine ⟨_, s5, rfl, eaf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_z]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_s]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_rem]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_rctr]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_sw]
              · dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_pay]
              · intro r a b c d e f
                by_cases hpd : r = vtPad
                · rw [hpd]; simp [s5]
                · dsimp [s5]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hpd)]; exact hs4_zero r a b c d e f hpd
        rcases hpad_chk with ⟨qPad, s5, hqPad, ePad, h5Z, h5S, h5R, h5RC, h5SW, h5P, h5zero⟩
        have h5Acc : s5 vtAcc = [] := h5zero _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
        by_cases hpbad : (checkPad && (pad != List.replicate pad.length false)) = true
        · simp only [hpbad, ↓reduceIte] at hqPad ⊢; subst hqPad
          exact ⟨s5, sb_weaken (sb_seq1 ec (sb_seq2_0 ep (sb_seq1 erv (sb_seq2_0 hsu
            (sb_seq2_1 ePad (sb_ret 1 s5)))))) (by rw [htake_len]; omega),
            h5Z, h5S, h5Acc,
            h5zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h5zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            fun r hr => h5zero r (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
              (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))
              (vt_lt12_ne hr (by decide)) (vt_lt12_ne hr (by decide))⟩
        · have hpf : (checkPad && (pad != List.replicate pad.length false)) = false := by
            cases h : checkPad && (pad != List.replicate pad.length false)
            · rfl
            · exact False.elim (hpbad h)
          simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hqPad ⊢; subst hqPad
          have htl := vtUnpackSlotTail_spec checkX s5 z payload h5Z h5P h5zero
          dsimp only at htl
          cases hOK : match unpackPairProof payload with
            | none => none
            | some (x, p1) =>
                if checkX && x.length != z.length then none
                else match unpackPairProof p1 with
                  | none => none
                  | some (cert1, p2) =>
                      match unpackPairProof p2 with
                      | none => none
                      | some (cert2, p3) =>
                          match unpackPairProof p3 with
                          | none => none
                          | some (tree1, tree2) => some (x, cert1, cert2, tree1, tree2) with
          | none =>
              rw [hOK] at htl
              rcases htl with ⟨st', hst', hZ', hS', hAcc', hArg', hScr', hLt'⟩
              exact ⟨st', sb_weaken (sb_seq1 ec (sb_seq2_0 ep (sb_seq1 erv (sb_seq2_0 hsu
                (sb_seq2_0 ePad hst'))))) (by rw [htake_len]; omega),
                hZ', by simpa [h5S] using hS', by simpa [h5Acc] using hAcc',
                by
                  rw [hArg']
                  exact h5zero vtArg (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide),
                by
                  rw [hScr']
                  exact h5zero vtScr (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide),
                hLt'⟩
          | some res =>
              rcases res with ⟨x, cert1, cert2, tree1, tree2⟩
              rw [hOK] at htl
              rcases htl with ⟨st', hst', hZ', hS', hR', hRC', hSW', hX', hC1', hC2', hT1', hT2', hZero'⟩
              refine ⟨st', sb_weaken (sb_seq1 ec (sb_seq2_0 ep (sb_seq1 erv (sb_seq2_0 hsu
                (sb_seq2_0 ePad hst'))))) (by rw [htake_len]; omega),
                hZ', by simpa [h5S] using hS', by simpa [h5R] using hR',
                by simpa [h5RC] using hRC', by simpa [h5SW] using hSW',
                hX', hC1', hC2', hT1', hT2', hZero'⟩

private def vtBuildEvalArg (b : Bool) (rC rT : Fin 46) (clrX : Bool) : StackBlock 46 1 :=
  let clrRest : StackBlock 46 1 :=
    sbSeq1 (sbClear 46 vtCT)
      (sbSeq1 (sbClear 46 vtBool)
        (sbSeq1 (sbClear 46 vtBC)
          (sbSeq1 (sbClear 46 vtXBC)
            (sbSeq1 (sbClear 46 vtSD)
              (sbSeq1 (sbClear 46 vtD)
                (sbSeq1 (sbClear 46 rC)
                  (sbSeq1 (sbClear 46 rT)
                    (if clrX then sbClear 46 vtX else .nop))))))))
  sbSeq1 (sbPackPair 46 rC rT vtCT vtScr)
    (sbSeq1 (sbPushWord 46 vtBool [b])
      (sbSeq1 (sbPackPair 46 vtBool vtCT vtBC vtScr)
        (sbSeq1 (sbPackPair 46 vtX vtBC vtXBC vtScr)
          (sbSeq1 (sbPackPair 46 vtS vtD vtSD vtScr)
            (sbSeq1 (sbPackPair 46 vtSD vtXBC vtArg vtScr) clrRest)))))

private lemma vtBuildEvalArg_spec (b : Bool) {rC rT : Fin 46} (clrX : Bool)
    (h1 : rC = vtC1 ∨ rC = vtC2) (h2 : rT = vtT1 ∨ rT = vtT2)
    (st : SBState 46) (sEnc dEnc x cert tree : Word)
    (hS : st vtS = sEnc) (hD : st vtD = dEnc) (hX : st vtX = x)
    (hC : st rC = cert) (hT : st rT = tree)
    (hEmpty : st vtCT = [] ∧ st vtBool = [] ∧ st vtBC = [] ∧ st vtXBC = [] ∧
      st vtSD = [] ∧ st vtArg = [] ∧ st vtScr = []) :
    ∃ st', SB (vtBuildEvalArg b rC rT clrX) st 0 st'
      (100 * (sEnc.length + dEnc.length + x.length + cert.length + tree.length + 3)) ∧
      st' vtArg = pairPacket (pairPacket sEnc dEnc)
        (pairPacket x (pairPacket [b] (pairPacket cert tree))) ∧
      st' vtS = sEnc ∧ st' vtZ = st vtZ ∧ st' vtRem = st vtRem ∧
      st' vtRCtr = st vtRCtr ∧ st' vtSlotW = st vtSlotW ∧
      st' vtX = (if clrX then [] else x) ∧
      st' vtD = [] ∧ st' rC = [] ∧ st' rT = [] ∧
      st' vtCT = [] ∧ st' vtBool = [] ∧ st' vtBC = [] ∧ st' vtXBC = [] ∧
      st' vtSD = [] ∧ st' vtScr = [] ∧
      (∀ r : Fin 46, r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr → r ≠ vtSlotW →
        r ≠ vtX → r ≠ vtD → r ≠ rC → r ≠ rT → r ≠ vtArg → st' r = st r) := by
  have hrc1 : rC ≠ vtCT ∧ rC ≠ vtScr ∧ rC ≠ vtBool ∧ rC ≠ vtBC ∧ rC ≠ vtXBC ∧ rC ≠ vtSD ∧
      rC ≠ vtArg ∧ rC ≠ vtD ∧ rC ≠ vtX ∧ rC ≠ vtS ∧ rC ≠ vtZ ∧ rC ≠ vtRem ∧ rC ≠ vtRCtr ∧ rC ≠ vtSlotW := by
    rcases h1 with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hrt1 : rT ≠ vtCT ∧ rT ≠ vtScr ∧ rT ≠ vtBool ∧ rT ≠ vtBC ∧ rT ≠ vtXBC ∧ rT ≠ vtSD ∧
      rT ≠ vtArg ∧ rT ≠ vtD ∧ rT ≠ vtX ∧ rT ≠ vtS ∧ rT ≠ vtZ ∧ rT ≠ vtRem ∧ rT ≠ vtRCtr ∧ rT ≠ vtSlotW := by
    rcases h2 with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hrct : rC ≠ rT := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
  have hrc_ct := hrc1.1
  have hrc_scr := hrc1.2.1
  have hrc_bl := hrc1.2.2.1
  have hrc_bc := hrc1.2.2.2.1
  have hrc_xbc := hrc1.2.2.2.2.1
  have hrc_sd := hrc1.2.2.2.2.2.1
  have hrc_arg := hrc1.2.2.2.2.2.2.1
  have hrc_d := hrc1.2.2.2.2.2.2.2.1
  have hrc_x := hrc1.2.2.2.2.2.2.2.2.1
  have hrc_s := hrc1.2.2.2.2.2.2.2.2.2.1
  have hrc_z := hrc1.2.2.2.2.2.2.2.2.2.2.1
  have hrc_rem := hrc1.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_rc := hrc1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc_sw := hrc1.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrt_ct := hrt1.1
  have hrt_scr := hrt1.2.1
  have hrt_bl := hrt1.2.2.1
  have hrt_bc := hrt1.2.2.2.1
  have hrt_xbc := hrt1.2.2.2.2.1
  have hrt_sd := hrt1.2.2.2.2.2.1
  have hrt_arg := hrt1.2.2.2.2.2.2.1
  have hrt_d := hrt1.2.2.2.2.2.2.2.1
  have hrt_x := hrt1.2.2.2.2.2.2.2.2.1
  have hrt_s := hrt1.2.2.2.2.2.2.2.2.2.1
  have hrt_z := hrt1.2.2.2.2.2.2.2.2.2.2.1
  have hrt_rem := hrt1.2.2.2.2.2.2.2.2.2.2.2.1
  have hrt_rc := hrt1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrt_sw := hrt1.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases hEmpty with ⟨hCT, hBl, hBC, hXBC, hSD, hArg, hScr⟩
  have e1 := sb_packPair hrc_ct hrc_scr hrt_ct hrt_scr (by decide) st hScr
  rw [hC, hT, hCT, List.append_nil] at e1
  let s1 := sbUpd st vtCT (pairPacket cert tree)
  have e2 := sb_pushWord (k := 46) vtBool [b] s1
  have hs1_bl : s1 vtBool = [] := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hBl]
  rw [hs1_bl, List.append_nil] at e2
  let s2 := sbUpd s1 vtBool [b]
  have e3 := sb_packPair (k := 46) (u := vtBool) (r_v := vtCT) (out := vtBC) (scr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s2
    (by dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hScr])
  have hs2_bl : s2 vtBool = [b] := by dsimp [s2]; rw [sbUpd_self]
  have hs2_ct : s2 vtCT = pairPacket cert tree := by
    dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
  have hs2_bc : s2 vtBC = [] := by
    dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hBC]
  rw [hs2_bl, hs2_ct, hs2_bc, List.append_nil] at e3
  let s3 := sbUpd s2 vtBC (pairPacket [b] (pairPacket cert tree))
  have e4 := sb_packPair (k := 46) (u := vtX) (r_v := vtBC) (out := vtXBC) (scr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s3
    (by dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), hScr])
  have hs3_x : s3 vtX = x := by
    dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), hX]
  have hs3_bc : s3 vtBC = pairPacket [b] (pairPacket cert tree) := by dsimp [s3]; rw [sbUpd_self]
  have hs3_xbc : s3 vtXBC = [] := by
    dsimp [s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), hXBC]
  rw [hs3_x, hs3_bc, hs3_xbc, List.append_nil] at e4
  let s4 := sbUpd s3 vtXBC (pairPacket x (pairPacket [b] (pairPacket cert tree)))
  have e5 := sb_packPair (k := 46) (u := vtS) (r_v := vtD) (out := vtSD) (scr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s4
    (by dsimp [s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hScr])
  have hs4_s : s4 vtS = sEnc := by
    dsimp [s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hS]
  have hs4_d : s4 vtD = dEnc := by
    dsimp [s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hD]
  have hs4_sd : s4 vtSD = [] := by
    dsimp [s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hSD]
  rw [hs4_s, hs4_d, hs4_sd, List.append_nil] at e5
  let s5 := sbUpd s4 vtSD (pairPacket sEnc dEnc)
  have e6 := sb_packPair (k := 46) (u := vtSD) (r_v := vtXBC) (out := vtArg) (scr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s5
    (by dsimp [s5, s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hScr])
  have hs5_sd : s5 vtSD = pairPacket sEnc dEnc := by dsimp [s5]; rw [sbUpd_self]
  have hs5_xbc : s5 vtXBC = pairPacket x (pairPacket [b] (pairPacket cert tree)) := by
    dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide)]
    dsimp [s4]; rw [sbUpd_self]
  have hs5_arg : s5 vtArg = [] := by
    dsimp [s5, s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hArg]
  rw [hs5_sd, hs5_xbc, hs5_arg, List.append_nil] at e6
  let s6 := sbUpd s5 vtArg (pairPacket (pairPacket sEnc dEnc)
    (pairPacket x (pairPacket [b] (pairPacket cert tree))))
  have c1 := sb_clear vtCT s6
  let sc1 := sbUpd s6 vtCT []
  have c2 := sb_clear vtBool sc1
  let sc2 := sbUpd sc1 vtBool []
  have c3 := sb_clear vtBC sc2
  let sc3 := sbUpd sc2 vtBC []
  have c4 := sb_clear vtXBC sc3
  let sc4 := sbUpd sc3 vtXBC []
  have c5 := sb_clear vtSD sc4
  let sc5 := sbUpd sc4 vtSD []
  have c6 := sb_clear vtD sc5
  let sc6 := sbUpd sc5 vtD []
  have c7 := sb_clear rC sc6
  let sc7 := sbUpd sc6 rC []
  have c8 := sb_clear rT sc7
  let sc8 := sbUpd sc7 rT []
  have hlen_ct : (s6 vtCT).length = (pairPacket cert tree).length := by
    dsimp [s6, s5, s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_ct]
  have hlen_bl : (sc1 vtBool).length = 1 := by
    dsimp [sc1, s6, s5, s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_bl]
    rfl
  have hlen_bc : (sc2 vtBC).length = (pairPacket [b] (pairPacket cert tree)).length := by
    dsimp [sc2, sc1, s6, s5, s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs3_bc]
  have hlen_xbc : (sc3 vtXBC).length = (pairPacket x (pairPacket [b] (pairPacket cert tree))).length := by
    dsimp [sc3, sc2, sc1, s6]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs5_xbc]
  have hlen_sd : (sc4 vtSD).length = (pairPacket sEnc dEnc).length := by
    dsimp [sc4, sc3, sc2, sc1, s6]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs5_sd]
  have hlen_d : (sc5 vtD).length = dEnc.length := by
    dsimp [sc5, sc4, sc3, sc2, sc1, s6, s5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs4_d]
  have hlen_c : (sc6 rC).length = cert.length := by
    dsimp [sc6, sc5, sc4, sc3, sc2, sc1, s6, s5, s4, s3, s2, s1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_d), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_sd),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_xbc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bc),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bl), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_ct),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_arg), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_sd),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_xbc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bc),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bl), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_ct), hC]
  have hlen_t : (sc7 rT).length = tree.length := by
    dsimp [sc7, sc6, sc5, sc4, sc3, sc2, sc1, s6, s5, s4, s3, s2, s1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrct.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_d), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_sd),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_xbc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bc),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bl), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_ct),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_arg), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_sd),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_xbc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bc),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bl), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_ct), hT]
  have hsc8_x : sc8 vtX = x := by
    dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1, s6, s5, s4]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_x.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_x.symm),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs3_x]
  have eFin : ∃ st', SB (if clrX then sbClear 46 vtX else .nop) sc8 0 st' (2 * x.length + 2) ∧
      st' vtX = (if clrX then [] else x) ∧
      (∀ r : Fin 46, r ≠ vtX → st' r = sc8 r) := by
    cases clrX with
    | false => exact ⟨sc8, sb_weaken (sb_nop sc8) (by omega), hsc8_x, fun _ _ => rfl⟩
    | true =>
        have cx := sb_clear vtX sc8
        rw [hsc8_x] at cx
        exact ⟨sbUpd sc8 vtX [], sb_weaken cx (by omega), by simp,
          fun r hr => by simp [sbUpd, hr]⟩
  rcases eFin with ⟨st', eX, hX', hOtherX⟩
  have h_all : SB (vtBuildEvalArg b rC rT clrX) st 0 st'
      (100 * (sEnc.length + dEnc.length + x.length + cert.length + tree.length + 3)) := by
    have hcomb := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6
      (sb_seq1 c1 (sb_seq1 c2 (sb_seq1 c3 (sb_seq1 c4 (sb_seq1 c5 (sb_seq1 c6
        (sb_seq1 c7 (sb_seq1 c8 eX)))))))))))))
    rw [hlen_ct, hlen_bl, hlen_bc, hlen_xbc, hlen_sd, hlen_d, hlen_c, hlen_t] at hcomb
    simp only [pairPacket_length, List.length_singleton] at hcomb
    exact sb_weaken hcomb (by omega)
  have hsc8_keep : ∀ r : Fin 46, r ≠ vtD → r ≠ rC → r ≠ rT → r ≠ vtCT → r ≠ vtBool →
      r ≠ vtBC → r ≠ vtXBC → r ≠ vtSD → r ≠ vtArg → sc8 r = st r := by
    intro r ha hb hc hd he hf hg hh hi
    dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1, s6, s5, s4, s3, s2, s1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hb),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hh),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hg), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hf),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne he), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hd),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hi), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hh),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hg), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hf),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne he), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hd)]
  have hsc8_arg : sc8 vtArg = pairPacket (pairPacket sEnc dEnc)
      (pairPacket x (pairPacket [b] (pairPacket cert tree))) := by
    dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1, s6]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_arg.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_arg.symm),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_self]
  refine ⟨st', h_all, ?_, ?_, ?_, ?_, ?_, ?_, hX', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hOtherX vtArg (by decide), hsc8_arg]
  · rw [hOtherX vtS (by decide), hsc8_keep vtS (by decide) hrc_s.symm
      hrt_s.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS]
  · rw [hOtherX vtZ (by decide), hsc8_keep vtZ (by decide) hrc_z.symm
      hrt_z.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hOtherX vtRem (by decide), hsc8_keep vtRem (by decide) hrc_rem.symm
      hrt_rem.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hOtherX vtRCtr (by decide), hsc8_keep vtRCtr (by decide) hrc_rc.symm
      hrt_rc.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hOtherX vtSlotW (by decide), hsc8_keep vtSlotW (by decide) hrc_sw.symm
      hrt_sw.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hOtherX vtD (by decide)]; dsimp [sc8, sc7, sc6]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_d.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_d.symm), sbUpd_self]
  · rw [hOtherX rC hrc_x]; dsimp [sc8, sc7]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrct), sbUpd_self]
  · rw [hOtherX rT hrt_x]; dsimp [sc8]; rw [sbUpd_self]
  · rw [hOtherX vtCT (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_ct.symm), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_ct.symm),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · rw [hOtherX vtBool (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bl.symm), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bl.symm),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · rw [hOtherX vtBC (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4, sc3]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bc.symm), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bc.symm),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · rw [hOtherX vtXBC (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_xbc.symm), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_xbc.symm),
      sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · rw [hOtherX vtSD (by decide)]; dsimp [sc8, sc7, sc6, sc5]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_sd.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_sd.symm), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · rw [hOtherX vtScr (by decide), hsc8_keep vtScr (by decide) hrc_scr.symm hrt_scr.symm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hScr]
  · intro r ha hb hc hd he hf hg hh hi hj
    by_cases hct : r = vtCT
    · rw [hct, hCT, hOtherX vtCT (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1]
      rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_ct.symm),
        sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_ct.symm), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
        sbUpd_val_ne _ _ (by decide), sbUpd_self]
    · by_cases hbl : r = vtBool
      · rw [hbl, hBl, hOtherX vtBool (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4, sc3, sc2]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bl.symm),
          sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bl.symm), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_self]
      · by_cases hbc : r = vtBC
        · rw [hbc, hBC, hOtherX vtBC (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4, sc3]
          rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_bc.symm),
            sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_bc.symm), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
        · by_cases hxbc : r = vtXBC
          · rw [hxbc, hXBC, hOtherX vtXBC (by decide)]; dsimp [sc8, sc7, sc6, sc5, sc4]
            rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_xbc.symm),
              sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_xbc.symm), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), sbUpd_self]
          · by_cases hsd : r = vtSD
            · rw [hsd, hSD, hOtherX vtSD (by decide)]; dsimp [sc8, sc7, sc6, sc5]
              rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt_sd.symm),
                sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc_sd.symm), sbUpd_val_ne _ _ (by decide),
                sbUpd_self]
            · rw [hOtherX r hf]
              exact hsc8_keep r hg hh hi hct hbl hbc hxbc hsd hj

/-- Moves the evaluator output word into `vtD` and clears `vtArg`. -/
def vtMoveClearArg : StackBlock 46 1 :=
  sbSeq1 (sbMoveWord 46 vtOut vtD vtScr) (sbClear 46 vtArg)

/-- Functional and cost specification for `vtMoveClearArg`. -/
lemma vtMoveClearArg_spec (st : SBState 46) (dEnc arg : Word)
    (hOut : st vtOut = dEnc) (hArg : st vtArg = arg)
    (hD : st vtD = []) (hScr : st vtScr = []) :
    ∃ st', SB vtMoveClearArg st 0 st' (6 * dEnc.length + 2 * arg.length + 8) ∧
      st' vtD = dEnc ∧ st' vtOut = [] ∧ st' vtArg = [] ∧
      ∀ r : Fin 46, r ≠ vtOut → r ≠ vtD → r ≠ vtArg → st' r = st r := by
  have e1 := sb_moveWord (k := 46) (src := vtOut) (dst := vtD) (scr := vtScr)
    (by decide) (by decide) (by decide) st hD hScr
  rw [hOut] at e1
  let s1 := sbUpd (sbUpd st vtOut []) vtD dEnc
  have e2 := sb_clear vtArg s1
  have hs1_arg : s1 vtArg = arg := by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hArg]
  rw [hs1_arg] at e2
  let s2 := sbUpd s1 vtArg []
  refine ⟨s2, sb_weaken (sb_seq1 e1 e2) (by omega), ?_, ?_, by simp [s2], fun r h1 h2 h3 => ?_⟩
  · dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h3),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h2), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]

/-- Packs `(vtOut, vtS)` into `vtArg` before invoking the zip-append subroutine. -/
def vtPrepZipArg : StackBlock 46 1 :=
  sbSeq1 (sbClear 46 vtArg)
    (sbSeq1 (sbPackPair 46 vtOut vtS vtArg vtScr)
      (sbSeq1 (sbClear 46 vtOut) (sbClear 46 vtS)))

/-- Functional and cost specification for `vtPrepZipArg`. -/
lemma vtPrepZipArg_spec (st : SBState 46) (d2Enc sEnc arg : Word)
    (hOut : st vtOut = d2Enc) (hS : st vtS = sEnc) (hArg : st vtArg = arg) (hScr : st vtScr = []) :
    ∃ st', SB vtPrepZipArg st 0 st' (20 * d2Enc.length + 12 * sEnc.length + 2 * arg.length + 30) ∧
      st' vtArg = pairPacket d2Enc sEnc ∧ st' vtOut = [] ∧ st' vtS = [] ∧
      ∀ r : Fin 46, r ≠ vtOut → r ≠ vtS → r ≠ vtArg → st' r = st r := by
  have e1 := sb_clear vtArg st
  rw [hArg] at e1
  let s1 := sbUpd st vtArg []
  have e2 := sb_packPair (k := 46) (u := vtOut) (r_v := vtS) (out := vtArg) (scr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s1
    (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hScr])
  have hs1_out : s1 vtOut = d2Enc := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hOut]
  have hs1_s : s1 vtS = sEnc := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hS]
  have hs1_arg : s1 vtArg = [] := by dsimp [s1]; rw [sbUpd_self]
  rw [hs1_out, hs1_s, hs1_arg, List.append_nil] at e2
  let s2 := sbUpd s1 vtArg (pairPacket d2Enc sEnc)
  have e3 := sb_clear vtOut s2
  have hs2_out : s2 vtOut = d2Enc := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_out]
  rw [hs2_out] at e3
  let s3 := sbUpd s2 vtOut []
  have e4 := sb_clear vtS s3
  have hs3_s : s3 vtS = sEnc := by
    dsimp [s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_s]
  rw [hs3_s] at e4
  let s4 := sbUpd s3 vtS []
  refine ⟨s4, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 e4))) (by omega), ?_, ?_, by simp [s4],
    fun r h1 h2 h3 => ?_⟩
  · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [s4, s3, s2, s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h2),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h3),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h3)]

/-- Moves the updated tower state from `vtOut` back into `vtS` and clears `vtArg`. -/
def vtFinishZip : StackBlock 46 1 :=
  sbSeq1 (sbMoveWord 46 vtOut vtS vtScr) (sbClear 46 vtArg)

/-- Functional and cost specification for `vtFinishZip`. -/
lemma vtFinishZip_spec (st : SBState 46) (sNext arg : Word)
    (hOut : st vtOut = sNext) (hArg : st vtArg = arg)
    (hS : st vtS = []) (hScr : st vtScr = []) :
    ∃ st', SB vtFinishZip st 0 st' (6 * sNext.length + 2 * arg.length + 8) ∧
      st' vtS = sNext ∧ st' vtOut = [] ∧ st' vtArg = [] ∧
      ∀ r : Fin 46, r ≠ vtOut → r ≠ vtS → r ≠ vtArg → st' r = st r := by
  have e1 := sb_moveWord (k := 46) (src := vtOut) (dst := vtS) (scr := vtScr)
    (by decide) (by decide) (by decide) st hS hScr
  rw [hOut] at e1
  let s1 := sbUpd (sbUpd st vtOut []) vtS sNext
  have e2 := sb_clear vtArg s1
  have hs1_arg : s1 vtArg = arg := by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hArg]
  rw [hs1_arg] at e2
  let s2 := sbUpd s1 vtArg []
  refine ⟨s2, sb_weaken (sb_seq1 e1 e2) (by omega), ?_, ?_, by simp [s2], fun r h1 h2 h3 => ?_⟩
  · dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h3),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne h2), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]

private def vtRunEvalRoundStep (pE : BinaryMachine.Program) (cE kE : Nat)
    (pZ : BinaryMachine.Program) (cZ kZ towerLen : Nat) : StackBlock 46 2 :=
  let callE := sbCallWordFn 34 pE cE kE vtArg vtOut vtIdx vtWTmp vtWCall vtScr
  let callZ := sbCallWordFn 34 pZ cZ kZ vtArg vtOut vtIdx vtWTmp vtWCall vtScr
  let onTrue : StackBlock 46 2 :=
    sbSeq1 vtMoveClearArg
      (sbSeq1 (vtBuildEvalArg false vtC2 vtT2 true)
        (sbSeq2 callE
          (sbSeq1 vtPrepZipArg
            (sbSeq2 callZ (sbSeq1 vtFinishZip (sbRet 1)) (sbRet 0)))
          (sbRet 0)))
  let checkRem : StackBlock 46 2 :=
    sbIfPop vtRem (sbRet 0)
      (sbSeq2 (sbAllFalseDestr 46 vtRem vtFlag) (sbSeq1 (sbPushWord 46 vtAcc [true]) (sbRet 0)) (sbRet 0))
      (sbSeq2 (vtUnpackSlot true true)
        (sbSeq1 (sbPushWord 46 vtD (encTowerS (List.replicate towerLen [])))
          (sbSeq1 (vtBuildEvalArg true vtC1 vtT1 false)
            (sbSeq2 callE onTrue (sbRet 0))))
        (sbRet 0))
  sbIfPop vtRCtr
    (sbSeq2 (sbAllFalseDestr 46 vtRem vtFlag) (sbSeq1 (sbPushWord 46 vtAcc [true]) (sbRet 0)) (sbRet 0))
    (sbRet 0)
    checkRem

private def vtVerifyMain (pE : BinaryMachine.Program) (cE kE : Nat)
    (pZ : BinaryMachine.Program) (cZ kZ : Nat)
    (cR kR cSlot kSlot cwOpt kwOpt towerLen : Nat) : StackBlock 46 2 :=
  sbSeq1 (sbMoveWord 46 vtAcc vtRem vtScr)
    (sbSeq2 (sbCheckPolyLen false 46 cwOpt kwOpt vtZ vtRem vtOut1 vtOut2 vtBase vtPow vtScr vtScr2)
      (sbSeq1 (sbPolyP 46 cR kR 1 vtZ vtRCtr vtBase vtPow vtScr vtScr2)
        (sbSeq1 (sbPolyP 46 cSlot kSlot 1 vtZ vtSlotW vtBase vtPow vtScr vtScr2)
          (sbSeq1 (sbPushWord 46 vtS (encTowerS (List.replicate towerLen [])))
            (sbSeq1 (.loop (vtRunEvalRoundStep pE cE kE pZ cZ kZ towerLen))
              (sbIfPop vtAcc (sbRet 0) (sbRet 0) (sbRet 1))))))
      (sbRet 0))

/-- Polynomial time-bound lift for unary-bounded `StackBlock` call arguments. -/
lemma vtArg_poly_cost (C D len maxArg cArg kArg M : Nat)
    (hlen : len + 2 ≤ maxArg) (hmax : maxArg ≤ cArg * M ^ kArg) (_hM : 1 ≤ M) :
    C * (len + 2) ^ D ≤ C * cArg ^ D * M ^ (D * kArg) := by
  have h1 : len + 2 ≤ cArg * M ^ kArg := le_trans hlen hmax
  have h2 := Nat.pow_le_pow_left h1 D
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  calc C * (len + 2) ^ D ≤ C * (cArg ^ D * M ^ (kArg * D)) := Nat.mul_le_mul_left _ h2
    _ = C * cArg ^ D * M ^ (D * kArg) := by rw [Nat.mul_comm kArg D, Nat.mul_assoc]

/-- Inductive loop invariant for `vtRunEvalRoundStep` over `R` rounds inside `compileOptVerifyTower`. -/
private lemma vtVerifyLoop_spec (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel)
    (pE : BinaryMachine.Program) (cE kE CE DE : Nat)
    (hCallE : ∀ st : SBState (34 + 12), (∀ r : Fin (34 + 12), r.val < 12 → st r = []) →
      st vtOut = [] → st vtIdx = [] → st vtWTmp = [] → st vtWCall = [] → st vtScr = [] →
      match evalCertTreeFn p₀ ct₀ kt₀ M_top tower (st vtArg) with
      | none => SB (sbCallWordFn 34 pE cE kE vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 1 st
          (CE * ((st vtArg).length + 2) ^ DE)
      | some w => SB (sbCallWordFn 34 pE cE kE vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 0
          (sbUpd st vtOut w) (CE * ((st vtArg).length + 2) ^ DE))
    (pZ : BinaryMachine.Program) (cZ kZ CZ DZ : Nat)
    (hCallZ : ∀ st : SBState (34 + 12), (∀ r : Fin (34 + 12), r.val < 12 → st r = []) →
      st vtOut = [] → st vtIdx = [] → st vtWTmp = [] → st vtWCall = [] → st vtScr = [] →
      match zipAppendTowerFn tower.length (st vtArg) with
      | none => SB (sbCallWordFn 34 pZ cZ kZ vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 1 st
          (CZ * ((st vtArg).length + 2) ^ DZ)
      | some w => SB (sbCallWordFn 34 pZ cZ kZ vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 0
          (sbUpd st vtOut w) (CZ * ((st vtArg).length + 2) ^ DZ))
    (cR kR cSlot kSlot cwOpt kwOpt : Nat)
    (z a : Word) (haLen : a.length = cwOpt * (z.length + 1) ^ kwOpt) :
    let n := z.length
    let R := cR * (n + 1) ^ kR
    let slotW := cSlot * (n + 1) ^ kSlot
    let M := z.length + a.length + 2
    let cCap : Nat := 10 * (cR + 1) * (2 * tower.length + cSlot + 10) + 50
    let kCap : Nat := kR + kSlot + 1
    let cArgMax : Nat := 50 * cCap + 50 * cwOpt + 100
    let kArgMax : Nat := max kCap kwOpt
    let D_step : Nat := max (max DE DZ) 1 * max kArgMax 1
    let C_step : Nat := (2 * CE + CZ) * cArgMax ^ max DE DZ + 2000 * cArgMax + 500
    ∀ (r : Nat) (Slist : List Word) (rem : Word) (sa : SBState 46),
      r ≤ R → Slist.length = tower.length → rem.length ≤ a.length →
      (encTowerS Slist).length ≤ (R - r + 1) * (2 * tower.length + slotW) →
      VTClean z (encTowerS Slist) rem (List.replicate r true) (List.replicate slotW true) sa →
      ∃ sf, SB (.loop (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length)) sa 0 sf
          ((r + 1) * (C_step * M ^ D_step) + 2) ∧
        sf vtAcc = (if verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW r Slist rem
                      then [true] else []) := by
  intro n R slotW M cCap kCap cArgMax kArgMax D_step C_step r
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  induction r with
      | zero =>
          intro Slist rem sa _ _ hrem _ hCl
          have eaf := sb_allFalseDestr (k := 46) (rIn := vtRem) (rFlag := vtFlag) (by decide) sa
            (vtClean_other hCl (by decide) (by decide) (by decide) (by decide) (by decide))
          rw [hCl.2.2.1] at eaf
          cases haf : decide (rem = List.replicate rem.length false) with
          | false =>
              have hvr : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW 0 Slist rem = false := by
                simp only [verifyTowerRounds]
                simpa [decide_eq_false_iff_not] using haf
              rw [hvr]
              rw [haf] at eaf
              have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                  (sbUpd sa vtRem []) (3 * rem.length + 7) :=
                sb_weaken (sb_ifPop_empty hCl.2.2.2.1 (sb_seq2_1 eaf (sb_ret 0 _))) (by omega)
              refine ⟨sbUpd sa vtRem [], sb_weaken (sb_loop_exit eStep) ?_, ?_⟩
              · have h2M : 3 * rem.length + 7 ≤ 10 * M := by dsimp [M]; omega
                have hM_D : M ≤ M ^ D_step :=
                  calc M = M ^ 1 := (Nat.pow_one M).symm
                    _ ≤ M ^ D_step := Nat.pow_le_pow_right hM1
                        (by dsimp [D_step]; exact Nat.mul_pos (by omega) (by omega))
                have h100 : 10 ≤ C_step := by dsimp [C_step]; omega
                have hmul : C_step * M ^ D_step ≤ (0 + 1) * (C_step * M ^ D_step) + 2 := by omega
                nlinarith only [h2M, hM_D, h100, hmul]
              · rw [sbUpd_val_ne _ _ (by decide)]
                exact vtClean_other hCl (by decide) (by decide) (by decide) (by decide) (by decide)
          | true =>
              have hvr : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW 0 Slist rem = true := by
                simp only [verifyTowerRounds]
                exact beq_iff_eq.mpr (decide_eq_true_eq.mp haf)
              rw [hvr]
              rw [haf] at eaf
              let sb1 := sbUpd sa vtRem []
              have epw := sb_pushWord (k := 46) vtAcc [true] sb1
              have hsb1_acc : sb1 vtAcc = [] := by
                dsimp [sb1]; rw [sbUpd_val_ne _ _ (by decide)]
                exact vtClean_other hCl (by decide) (by decide) (by decide) (by decide) (by decide)
              rw [hsb1_acc, List.append_nil] at epw
              simp only [List.length_singleton] at epw
              have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                  (sbUpd sb1 vtAcc [true]) (3 * rem.length + 12) :=
                sb_weaken (sb_ifPop_empty hCl.2.2.2.1 (sb_seq2_0 eaf (sb_seq1 epw (sb_ret 0 _))))
                  (by omega)
              refine ⟨sbUpd sb1 vtAcc [true], sb_weaken (sb_loop_exit eStep) ?_, ?_⟩
              · have h2M : 3 * rem.length + 12 ≤ 10 * M := by dsimp [M]; omega
                have hM_D : M ≤ M ^ D_step :=
                  calc M = M ^ 1 := (Nat.pow_one M).symm
                    _ ≤ M ^ D_step := Nat.pow_le_pow_right hM1
                        (by dsimp [D_step]; exact Nat.mul_pos (by omega) (by omega))
                have h100 : 10 ≤ C_step := by dsimp [C_step]; omega
                have hmul : C_step * M ^ D_step ≤ (0 + 1) * (C_step * M ^ D_step) + 2 := by omega
                nlinarith only [h2M, hM_D, h100, hmul]
              · simp
      | succ r ih =>
          intro Slist rem sa hr hSlen hrem hSbd hCl
          have h1M : 1 ≤ M ^ D_step := Nat.one_le_pow D_step M hM1
          have hM_D : M ≤ M ^ D_step :=
            calc M = M ^ 1 := (Nat.pow_one M).symm
              _ ≤ M ^ D_step := Nat.pow_le_pow_right hM1
                  (by dsimp [D_step]; exact Nat.mul_pos (by omega) (by omega))
          have hrctr : sa vtRCtr = true :: List.replicate r true := by
            simpa [List.replicate_succ] using hCl.2.2.2.1
          let sa1 := sbUpd sa vtRCtr (List.replicate r true)
          have hsa1_clean : VTClean z (encTowerS Slist) rem (List.replicate r true)
              (List.replicate slotW true) sa1 := by
            refine ⟨?_, ?_, ?_, by simp [sa1], ?_, ?_⟩
            · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.1]
            · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.2.1]
            · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.2.2.1]
            · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.2.2.2.2.1]
            · intro r' a' b' c' d' e'
              dsimp [sa1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne d')]
              exact hCl.2.2.2.2.2 r' a' b' c' d' e'
          cases rem with
          | nil =>
              have hvr : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW (r + 1) Slist [] = false := by
                simp [verifyTowerRounds]
              rw [hvr]
              have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0 sa1 4 :=
                sb_weaken (sb_ifPop_true hrctr (sb_ifPop_empty hsa1_clean.2.2.1 (sb_ret 0 sa1)))
                  (by omega)
              refine ⟨sa1, sb_weaken (sb_loop_exit eStep) ?_, ?_⟩
              · have h10 : 10 ≤ C_step := by dsimp [C_step]; omega
                have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
                  le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
                nlinarith only [h10, h1M, hmul]
              · exact vtClean_other hsa1_clean (by decide) (by decide) (by decide) (by decide) (by decide)
          | cons b remRest =>
              cases b with
              | false =>
                  let sa2 := sbUpd sa1 vtRem remRest
                  have eaf := sb_allFalseDestr (k := 46) (rIn := vtRem) (rFlag := vtFlag)
                    (by decide) sa2 (by
                      dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide)]
                      exact vtClean_other hsa1_clean (by decide) (by decide) (by decide) (by decide)
                        (by decide))
                  have hsa2_rem : sa2 vtRem = remRest := by dsimp [sa2]; rw [sbUpd_self]
                  rw [hsa2_rem] at eaf
                  cases haf : decide (remRest = List.replicate remRest.length false) with
                  | false =>
                      have hvr : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW
                          (r + 1) Slist (false :: remRest) = false := by
                        simp only [verifyTowerRounds]
                        simpa [beq_iff_eq, decide_eq_false_iff_not] using haf
                      rw [hvr]
                      rw [haf] at eaf
                      have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                          (sbUpd sa2 vtRem []) (3 * remRest.length + 10) :=
                        sb_weaken (sb_ifPop_true hrctr (sb_ifPop_false hsa1_clean.2.2.1
                          (sb_seq2_1 eaf (sb_ret 0 _)))) (by omega)
                      refine ⟨sbUpd sa2 vtRem [], sb_weaken (sb_loop_exit eStep) ?_, ?_⟩
                      · have h2M : 3 * remRest.length + 10 ≤ 10 * M := by
                          simp only [List.length_cons] at hrem; dsimp [M]; omega
                        have h100 : 10 ≤ C_step := by dsimp [C_step]; omega
                        have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
                          le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
                        nlinarith only [h2M, hM_D, h100, hmul]
                      · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                        exact vtClean_other hsa1_clean (by decide) (by decide) (by decide)
                          (by decide) (by decide)
                  | true =>
                      have hvr : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW
                          (r + 1) Slist (false :: remRest) = true := by
                        simp only [verifyTowerRounds]
                        exact beq_iff_eq.mpr (decide_eq_true_eq.mp haf)
                      rw [hvr]
                      rw [haf] at eaf
                      let sa3 := sbUpd sa2 vtRem []
                      have epw := sb_pushWord (k := 46) vtAcc [true] sa3
                      have hsa3_acc : sa3 vtAcc = [] := by
                        dsimp [sa3, sa2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                        exact vtClean_other hsa1_clean (by decide) (by decide) (by decide)
                          (by decide) (by decide)
                      rw [hsa3_acc, List.append_nil] at epw
                      simp only [List.length_singleton] at epw
                      have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                          (sbUpd sa3 vtAcc [true]) (3 * remRest.length + 14) :=
                        sb_weaken (sb_ifPop_true hrctr (sb_ifPop_false hsa1_clean.2.2.1
                          (sb_seq2_0 eaf (sb_seq1 epw (sb_ret 0 _))))) (by omega)
                      refine ⟨sbUpd sa3 vtAcc [true], sb_weaken (sb_loop_exit eStep) ?_, ?_⟩
                      · have h2M : 3 * remRest.length + 14 ≤ 10 * M := by
                          simp only [List.length_cons] at hrem; dsimp [M]; omega
                        have h100 : 10 ≤ C_step := by dsimp [C_step]; omega
                        have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
                          le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
                        nlinarith only [h2M, hM_D, h100, hmul]
                      · simp
              | true =>
                  let sa2 := sbUpd sa1 vtRem remRest
                  have hsa2_clean : VTClean z (encTowerS Slist) remRest (List.replicate r true)
                      (List.replicate slotW true) sa2 := by
                    refine ⟨?_, ?_, by simp [sa2], ?_, ?_, ?_⟩
                    · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.1]
                    · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.1]
                    · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.2.2.1]
                    · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.2.2.2.1]
                    · intro r' a' b' c' d' e'
                      dsimp [sa2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne c')]
                      exact hsa1_clean.2.2.2.2.2 r' a' b' c' d' e'
                  have hM_S : (encTowerS Slist).length ≤ cCap * (n + 1) ^ kCap := by
                    have hRr : R - (r + 1) + 1 ≤ R + 1 := by omega
                    have hR1 : R + 1 ≤ (cR + 1) * (n + 1) ^ kR := by
                      have : 1 ≤ (n + 1) ^ kR := Nat.one_le_pow _ _ (Nat.succ_pos n)
                      have hadd : (cR + 1) * (n + 1) ^ kR = cR * (n + 1) ^ kR + (n + 1) ^ kR := by ring
                      dsimp [R]; omega
                    have hm1 := Nat.mul_le_mul (le_trans hRr hR1)
                      (show 2 * tower.length + slotW ≤ (2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot by
                        have h1s : 1 ≤ (n + 1) ^ kSlot := Nat.one_le_pow _ _ (Nat.succ_pos n)
                        have hadd : (2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot =
                            (2 * tower.length + 2) * (n + 1) ^ kSlot + cSlot * (n + 1) ^ kSlot := by ring
                        have htw : 2 * tower.length ≤ (2 * tower.length + 2) * (n + 1) ^ kSlot := by
                          nlinarith only [h1s]
                        dsimp [slotW]; omega)
                    have hpow : (n + 1) ^ kR * (n + 1) ^ kSlot ≤ (n + 1) ^ kCap := by
                      rw [← Nat.pow_add]
                      exact Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [kCap]; omega)
                    have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
                    calc (encTowerS Slist).length
                        ≤ (R - (r + 1) + 1) * (2 * tower.length + slotW) := hSbd
                      _ ≤ ((cR + 1) * (n + 1) ^ kR) *
                            ((2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot) := hm1
                      _ = (cR + 1) * (2 * tower.length + cSlot + 2) *
                            ((n + 1) ^ kR * (n + 1) ^ kSlot) := by ring
                      _ ≤ cCap * (n + 1) ^ kCap := Nat.mul_le_mul (by dsimp [cCap]; nlinarith only) hpow
                  have hM_sw : slotW ≤ cCap * (n + 1) ^ kCap := by
                    have h1 : (n + 1) ^ kSlot ≤ (n + 1) ^ kCap :=
                      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [kCap]; omega)
                    have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
                    have h2 : cSlot ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
                    exact Nat.mul_le_mul h2 h1
                  have hM_tw : 2 * tower.length ≤ cCap * M ^ kArgMax := by
                    have h1K : 1 ≤ M ^ kArgMax := Nat.one_le_pow _ _ hM1
                    have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
                    have hc : 2 * tower.length ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
                    nlinarith only [hc, h1K]
                  have hM_arg_le : ∀ w0 : Word,
                      w0.length ≤ 10 * (encTowerS Slist).length + 10 * tower.length +
                          10 * slotW + 10 * z.length + 50 →
                      w0.length + 2 ≤ cArgMax * M ^ kArgMax := by
                    intro w0 hw0
                    have hnM : n + 1 ≤ M := by dsimp [M, n]; omega
                    have hzM : z.length ≤ cCap * M ^ kArgMax := by
                      have h1K : 1 ≤ M ^ kArgMax := Nat.one_le_pow _ _ hM1
                      have hlin : M ≤ M ^ kArgMax :=
                        calc M = M ^ 1 := (Nat.pow_one M).symm
                          _ ≤ M ^ kArgMax := Nat.pow_le_pow_right hM1 (by dsimp [kArgMax, kCap]; omega)
                      have hc : 1 ≤ cCap := by dsimp [cCap]; omega
                      nlinarith only [hnM, hlin, hc, h1K]
                    have hS_M : (encTowerS Slist).length ≤ cCap * M ^ kArgMax :=
                      le_trans hM_S (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hnM _)
                        (Nat.pow_le_pow_right hM1 (by dsimp [kArgMax]; omega))))
                    have hW_M : slotW ≤ cCap * M ^ kArgMax :=
                      le_trans hM_sw (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hnM _)
                        (Nat.pow_le_pow_right hM1 (by dsimp [kArgMax]; omega))))
                    have h1K : 1 ≤ M ^ kArgMax := Nat.one_le_pow _ _ hM1
                    have hc_le : 35 * cCap + 52 ≤ cArgMax := by dsimp [cArgMax, cCap]; omega
                    have hsum : (35 * cCap + 52) * M ^ kArgMax ≤ cArgMax * M ^ kArgMax :=
                      Nat.mul_le_mul_right _ hc_le
                    nlinarith only [hw0, hzM, hS_M, hW_M, hM_tw, h1K, hsum]
                  have hLin_le : ∀ L : Nat,
                      L ≤ 500 * ((encTowerS Slist).length + 2 * tower.length + slotW + z.length + 2) →
                      L ≤ 500 * cArgMax * M ^ D_step := by
                    intro L hL
                    have hb := hM_arg_le (List.replicate
                      ((encTowerS Slist).length + 2 * tower.length + slotW + z.length) false)
                      (by simp; omega)
                    simp only [List.length_replicate] at hb
                    have hMD : M ^ kArgMax ≤ M ^ D_step :=
                      Nat.pow_le_pow_right hM1
                        (le_trans (le_max_left kArgMax 1) (Nat.le_mul_of_pos_left _ (by omega)))
                    have : (encTowerS Slist).length + 2 * tower.length + slotW + z.length + 2 ≤
                        cArgMax * M ^ D_step :=
                      le_trans hb (Nat.mul_le_mul_left _ hMD)
                    nlinarith only [hL, this]
                  have hu := vtUnpackSlot_spec true true sa2 z (encTowerS Slist) remRest
                    (List.replicate r true) slotW hsa2_clean
                  dsimp only at hu
                  cases hOK : (if remRest.length < slotW then none
                    else match unpackPairProof (remRest.take slotW) with
                      | none => none
                      | some (payload, pad) =>
                          if true && (pad != List.replicate pad.length false) then none
                          else match unpackPairProof payload with
                            | none => none
                            | some (x, p1) =>
                                if true && x.length != z.length then none
                                else match unpackPairProof p1 with
                                  | none => none
                                  | some (cert1, p2) =>
                                      match unpackPairProof p2 with
                                      | none => none
                                      | some (cert2, p3) =>
                                          match unpackPairProof p3 with
                                          | none => none
                                          | some (tree1, tree2) => some (x, cert1, cert2, tree1, tree2)) with
                  | none =>
                      rw [hOK] at hu
                      rcases hu with ⟨su, hsu, _, _, hsu_acc, _⟩
                      have hvr : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW
                          (r + 1) Slist (true :: remRest) = false := by
                        by_cases hlen : remRest.length < slotW
                        · simp [verifyTowerRounds, hlen]
                        · simp only [verifyTowerRounds, hlen, ↓reduceIte] at hOK ⊢
                          cases huB : unpackPairProof (remRest.take slotW) with
                          | none => simp
                          | some pB =>
                              rcases pB with ⟨payload, pad⟩
                              rw [huB] at hOK; dsimp only at hOK ⊢
                              by_cases hpad : pad != List.replicate pad.length false
                              · simp [hpad]
                              · simp only [Bool.true_and, hpad, Bool.false_eq_true, ↓reduceIte] at hOK ⊢
                                cases huP : unpackPairProof payload with
                                | none => simp
                                | some pX =>
                                    rcases pX with ⟨x, p1⟩
                                    rw [huP] at hOK; dsimp only at hOK ⊢
                                    by_cases hxn : x.length != n
                                    · simp [hxn, n]
                                    · have hxz : (x.length != z.length) = false := by simpa [n] using hxn
                                      simp only [hxz, Bool.false_eq_true, ↓reduceIte] at hOK ⊢
                                      simp only [hxn, Bool.false_eq_true, ↓reduceIte]
                                      cases hu1 : unpackPairProof p1 with
                                      | none => simp
                                      | some pC1 =>
                                          rcases pC1 with ⟨cert1, p2⟩
                                          rw [hu1] at hOK; dsimp only at hOK ⊢
                                          cases hu2 : unpackPairProof p2 with
                                          | none => simp
                                          | some pC2 =>
                                              rcases pC2 with ⟨cert2, p3⟩
                                              rw [hu2] at hOK; dsimp only at hOK ⊢
                                              cases hu3 : unpackPairProof p3 with
                                              | none => simp
                                              | some pT =>
                                                  rcases pT with ⟨tree1, tree2⟩
                                                  rw [hu3] at hOK; simp at hOK
                      rw [hvr]
                      have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                          su (150 * (slotW + z.length + 2) + 4) :=
                        sb_weaken (sb_ifPop_true hrctr (sb_ifPop_true hsa1_clean.2.2.1
                          (sb_seq2_1 hsu (sb_ret 0 su)))) (by omega)
                      refine ⟨su, sb_weaken (sb_loop_exit eStep) ?_, hsu_acc⟩
                      have hbd := hLin_le (150 * (slotW + z.length + 2) + 10) (by omega)
                      have h500 : 500 * cArgMax ≤ C_step := by dsimp [C_step]; omega
                      have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
                        le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
                      nlinarith only [hbd, h500, h1M, hmul]
                  | some res =>
                      rcases res with ⟨x, cert1, cert2, tree1, tree2⟩
                      rw [hOK] at hu
                      rcases hu with ⟨su, hsu, hsuZ, hsuS, hsuR, hsuRC, hsuSW, hsuX,
                        hsuC1, hsuC2, hsuT1, hsuT2, hsuZero⟩
                      have hnotlt : ¬ remRest.length < slotW := by
                        intro hc; simp [hc] at hOK
                      simp only [hnotlt, ↓reduceIte] at hOK
                      cases huB : unpackPairProof (remRest.take slotW) with
                      | none => rw [huB] at hOK; cases hOK
                      | some pB =>
                          rcases pB with ⟨payload, pad⟩
                          rw [huB] at hOK; dsimp only at hOK
                          have hpad : (pad != List.replicate pad.length false) = false := by
                            cases h : pad != List.replicate pad.length false
                            · rfl
                            · simp [h] at hOK
                          simp only [Bool.true_and, hpad, Bool.false_eq_true, ↓reduceIte] at hOK
                          cases huP : unpackPairProof payload with
                          | none => rw [huP] at hOK; cases hOK
                          | some pX =>
                              rcases pX with ⟨x', p1⟩
                              rw [huP] at hOK; dsimp only at hOK
                              have hxn : (x'.length != z.length) = false := by
                                cases h : x'.length != z.length
                                · rfl
                                · simp [h] at hOK
                              simp only [hxn, Bool.false_eq_true, ↓reduceIte] at hOK
                              cases hu1 : unpackPairProof p1 with
                              | none => rw [hu1] at hOK; cases hOK
                              | some pC1 =>
                                  rcases pC1 with ⟨c1', p2⟩
                                  rw [hu1] at hOK; dsimp only at hOK
                                  cases hu2 : unpackPairProof p2 with
                                  | none => rw [hu2] at hOK; cases hOK
                                  | some pC2 =>
                                      rcases pC2 with ⟨c2', p3⟩
                                      rw [hu2] at hOK; dsimp only at hOK
                                      cases hu3 : unpackPairProof p3 with
                                      | none => rw [hu3] at hOK; cases hOK
                                      | some pT =>
                                          rcases pT with ⟨t1', t2'⟩
                                          rw [hu3] at hOK
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hOK
                                          rcases hOK with ⟨hxeq, hc1eq, hc2eq, ht1eq, ht2eq⟩
                                          have huP' : unpackPairProof payload = some (x, p1) := by
                                            simpa [hxeq] using huP
                                          have hu1' : unpackPairProof p1 = some (cert1, p2) := by
                                            simpa [hc1eq] using hu1
                                          have hu2' : unpackPairProof p2 = some (cert2, p3) := by
                                            simpa [hc2eq] using hu2
                                          have hu3' : unpackPairProof p3 = some (tree1, tree2) := by
                                            simpa [ht1eq, ht2eq] using hu3
                                          have hvr_eq :
                                              verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW
                                                (r + 1) Slist (true :: remRest) =
                                              match evalCertTree p₀ ct₀ kt₀ M_top tower Slist
                                                  (List.replicate tower.length []) x true cert1 tree1 with
                                              | none => false
                                              | some d1 =>
                                                  match evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1
                                                      x false cert2 tree2 with
                                                  | none => false
                                                  | some d2 =>
                                                      verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW r
                                                        (List.zipWith appendEncWordList d2 Slist)
                                                        (remRest.drop slotW) := by
                                            have hx_n : (x.length != n) = false := by simpa [n, hxeq] using hxn
                                            simp only [verifyTowerRounds, hnotlt, ↓reduceIte, huB, hpad, huP', hx_n,
                                              hu1', hu2', hu3', Bool.false_eq_true]
                                            rfl
                                          rw [hvr_eq]
                                          have hsw_parts := slotBody_all_parts_len_le huB huP' hu1' hu2' hu3'
                                          have ht12 := tree1_tree2_len_le huB huP' hu1' hu2' hu3'
                                          have htake_bd : (remRest.take slotW).length ≤ slotW :=
                                            List.length_take_le slotW remRest
                                          have hparts : x.length + cert1.length + cert2.length +
                                              tree1.length + tree2.length ≤ slotW := le_trans hsw_parts htake_bd
                                          have ht12_sw : tree1.length + tree2.length ≤ slotW :=
                                            le_trans ht12 htake_bd
                                          have h_emp_len : (encTowerS (List.replicate tower.length [])).length =
                                              tower.length := encTowerEmpty_len tower.length
                                          have ePushD := sb_pushWord (k := 46) vtD
                                            (encTowerS (List.replicate tower.length [])) su
                                          have hsuD : su vtD = [] := hsuZero _ (by decide) (by decide)
                                            (by decide) (by decide) (by decide) (by decide) (by decide)
                                            (by decide) (by decide) (by decide)
                                          rw [hsuD, List.append_nil] at ePushD
                                          let sD := sbUpd su vtD (encTowerS (List.replicate tower.length []))
                                          have eBA1 := vtBuildEvalArg_spec true false (Or.inl rfl) (Or.inl rfl)
                                            sD (encTowerS Slist) (encTowerS (List.replicate tower.length []))
                                            x cert1 tree1 (by dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuS])
                                            (by dsimp [sD]; rw [sbUpd_self])
                                            (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide), hsuX]
                                              simp only [↓reduceIte])
                                            (by dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuC1])
                                            (by dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuT1])
                                            ⟨(by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)),
                                             (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  (by decide)),
                                             (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  (by decide)),
                                             (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  (by decide)),
                                             (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  (by decide)),
                                             (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  (by decide)),
                                             (by
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  (by decide))⟩
                                          rcases eBA1 with ⟨sBA1, hBA1, hsBA1_arg, hsBA1_S, hsBA1_Z, hsBA1_Rem,
                                            hsBA1_RC, hsBA1_SW, hsBA1_X, hsBA1_D, hsBA1_C1, hsBA1_T1,
                                            hsBA1_CT, hsBA1_Bl, hsBA1_BC, hsBA1_XBC, hsBA1_SD, hsBA1_Scr, hsBA1_other⟩
                                          have hE1 := hCallE sBA1
                                            (fun r' hr' => by
                                              rw [hsBA1_other r' (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide))]
                                              dsimp [sD]; rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr' (by decide))]
                                              exact hsuZero r' (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                (vt_lt12_ne hr' (by decide)))
                                            (by
                                              rw [hsBA1_other vtOut (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide)]
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide))
                                            (by
                                              rw [hsBA1_other vtIdx (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide)]
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide))
                                            (by
                                              rw [hsBA1_other vtWTmp (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide)]
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide))
                                            (by
                                              rw [hsBA1_other vtWCall (by decide) (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide)]
                                              dsimp [sD]
                                              rw [sbUpd_val_ne _ _ (by decide)]
                                              exact hsuZero _ (by decide) (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                (by decide))
                                            hsBA1_Scr
                                          rw [hsBA1_arg] at hE1
                                          rw [evalCertTreeFn_eq p₀ ct₀ kt₀ tower M_top Slist
                                            (List.replicate tower.length []) x true cert1 tree1 hSlen
                                              List.length_replicate] at hE1
                                          have hE1_cost : CE * ((pairPacket (pairPacket (encTowerS Slist)
                                              (encTowerS (List.replicate tower.length [])))
                                              (pairPacket x (pairPacket [true] (pairPacket cert1 tree1)))).length +
                                                2) ^ DE ≤
                                              CE * cArgMax ^ max DE DZ * M ^ D_step := by
                                            have hlen1 : (pairPacket (pairPacket (encTowerS Slist)
                                                (encTowerS (List.replicate tower.length [])))
                                                (pairPacket x (pairPacket [true] (pairPacket cert1 tree1)))).length +
                                                  2 ≤
                                                cArgMax * M ^ kArgMax := by
                                              apply hM_arg_le
                                              simp only [pairPacket_length, h_emp_len, List.length_singleton]
                                              omega
                                            have h1a := vtArg_poly_cost CE DE _
                                              (cArgMax * M ^ kArgMax) cArgMax kArgMax M hlen1 le_rfl hM1
                                            have hD1 : M ^ (DE * kArgMax) ≤ M ^ D_step := by
                                              apply Nat.pow_le_pow_right hM1
                                              dsimp [D_step]
                                              exact Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
                                                (le_max_left _ _)
                                            have hC1 : cArgMax ^ DE ≤ cArgMax ^ max DE DZ :=
                                              Nat.pow_le_pow_right (by dsimp [cArgMax]; omega) (le_max_left _ _)
                                            calc CE * ((pairPacket (pairPacket (encTowerS Slist)
                                                    (encTowerS (List.replicate tower.length [])))
                                                    (pairPacket x (pairPacket [true]
                                                      (pairPacket cert1 tree1)))).length + 2) ^ DE
                                                ≤ CE * cArgMax ^ DE * M ^ (DE * kArgMax) := h1a
                                              _ = CE * (cArgMax ^ DE * M ^ (DE * kArgMax)) := by ring
                                              _ ≤ CE * (cArgMax ^ max DE DZ * M ^ D_step) :=
                                                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hC1 hD1)
                                              _ = CE * cArgMax ^ max DE DZ * M ^ D_step := by ring
                                          have hPre1_cost : 150 * (slotW + z.length + 2) +
                                              (2 * (encTowerS (List.replicate tower.length [])).length + 2 +
                                                100 * ((encTowerS Slist).length +
                                                  (encTowerS (List.replicate tower.length [])).length +
                                                  x.length + cert1.length + tree1.length + 3)) + 10 ≤
                                              500 * cArgMax * M ^ D_step := by
                                            apply hLin_le
                                            rw [h_emp_len]
                                            omega
                                          have hsBA1_acc : sBA1 vtAcc = [] := by
                                            rw [hsBA1_other vtAcc (by decide) (by decide) (by decide) (by decide)
                                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
                                            dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide)]
                                            exact hsuZero _ (by decide) (by decide) (by decide) (by decide)
                                              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          cases he1 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist
                                              (List.replicate tower.length []) x true cert1 tree1 with
                                          | none =>
                                              rw [he1] at hE1; simp only [Option.map_none] at hE1
                                              have eStep : SB (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                                                  sBA1 (C_step * M ^ D_step) := by
                                                refine sb_weaken (sb_ifPop_true hrctr (sb_ifPop_true hsa1_clean.2.2.1
                                                  (sb_seq2_0 hsu (sb_seq1 ePushD (sb_seq1 hBA1 (sb_seq2_1 hE1
                                                    (sb_ret 0 sBA1))))))) ?_
                                                have hcst : CE * cArgMax ^ max DE DZ + 500 * cArgMax ≤ C_step := by
                                                  have hmul1 : CE * cArgMax ^ max DE DZ ≤
                                                      (2 * CE + CZ) * cArgMax ^ max DE DZ :=
                                                    Nat.mul_le_mul_right _ (by linarith only)
                                                  dsimp [C_step]; linarith only [hmul1]
                                                have h1D : 1 ≤ cArgMax ^ max DE DZ :=
                                                  Nat.one_le_pow _ _ (by dsimp [cArgMax]; omega)
                                                nlinarith only [hE1_cost, hPre1_cost, hcst, h1D, h1M]
                                              have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) +
                                                2 :=
                                                le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r +
                                                  1))) (Nat.le_add_right _ 2)
                                              exact ⟨sBA1, sb_weaken (sb_loop_exit eStep) hmul, hsBA1_acc⟩
                                          | some d1 =>
                                              dsimp only
                                              rw [he1] at hE1; simp only [Option.map_some] at hE1
                                              have hd1_len : d1.length = tower.length := by
                                                have := evalCertTree_length_eq p₀ ct₀ kt₀ tower M_top Slist
                                                  (List.replicate tower.length []) x true cert1 tree1 d1 he1
                                                simpa using this
                                              have hd1_bd : (encTowerS d1).length ≤ 2 * tower.length +
                                                tree1.length := by
                                                have := (evalCertTree_out_length_le p₀ ct₀ kt₀ tower M_top Slist
                                                  (List.replicate tower.length []) x true cert1 tree1 d1 he1).2
                                                rw [h_emp_len] at this; omega
                                              let sE1 := sbUpd sBA1 vtOut (encTowerS d1)
                                              have hsBA1_arg_eq : sBA1 vtArg = pairPacket (pairPacket (encTowerS Slist)
                                                  (encTowerS (List.replicate tower.length [])))
                                                  (pairPacket x (pairPacket [true]
                                                    (pairPacket cert1 tree1))) := hsBA1_arg
                                              have hsE1_arg : sE1 vtArg = pairPacket (pairPacket (encTowerS Slist)
                                                  (encTowerS (List.replicate tower.length [])))
                                                  (pairPacket x (pairPacket [true] (pairPacket cert1 tree1))) := by
                                                dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide), hsBA1_arg_eq]
                                              have eMc1 := vtMoveClearArg_spec sE1 (encTowerS d1) (sBA1 vtArg)
                                                (by simp [sE1]) (by dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide)])
                                                (by dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide), hsBA1_D])
                                                (by dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide), hsBA1_Scr])
                                              rcases eMc1 with ⟨sM1, hM1_sb, hsM1_D, hsM1_Out, hsM1_Arg, hsM1_other⟩
                                              have hsM1_keep : ∀ r : Fin 46, r ≠ vtOut → r ≠ vtD → r ≠ vtArg →
                                                  sM1 r = sBA1 r := fun r h1 h2 h3 => by
                                                rw [hsM1_other r h1 h2 h3]
                                                dsimp [sE1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
                                              have eBA2 := vtBuildEvalArg_spec false true (Or.inr rfl) (Or.inr rfl)
                                                sM1 (encTowerS Slist) (encTowerS d1) x cert2 tree2
                                                (by rw [hsM1_keep vtS (by decide) (by decide) (by decide), hsBA1_S])
                                                hsM1_D
                                                (by
                                                  rw [hsM1_keep vtX (by decide) (by decide) (by decide), hsBA1_X]
                                                  simp only [Bool.false_eq_true, ↓reduceIte])
                                                (by rw [hsM1_keep vtC2 (by decide) (by decide) (by decide),
                                                        hsBA1_other vtC2 (by decide) (by decide) (by decide)
                                                          (by decide) (by decide) (by decide) (by decide) (by decide)
                                                          (by decide) (by decide)]
                                                    dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuC2])
                                                (by rw [hsM1_keep vtT2 (by decide) (by decide) (by decide),
                                                        hsBA1_other vtT2 (by decide) (by decide) (by decide)
                                                          (by decide) (by decide) (by decide) (by decide) (by decide)
                                                          (by decide) (by decide)]
                                                    dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuT2])
                                                ⟨by rw [hsM1_keep vtCT (by decide) (by decide) (by decide), hsBA1_CT],
                                                 by rw [hsM1_keep vtBool (by decide) (by decide) (by decide), hsBA1_Bl],
                                                 by rw [hsM1_keep vtBC (by decide) (by decide) (by decide), hsBA1_BC],
                                                 by rw [hsM1_keep vtXBC (by decide) (by decide) (by decide), hsBA1_XBC],
                                                 by rw [hsM1_keep vtSD (by decide) (by decide) (by decide), hsBA1_SD],
                                                 hsM1_Arg,
                                                 by rw [hsM1_keep vtScr (by decide) (by decide) (by decide), hsBA1_Scr]⟩
                                              rcases eBA2 with ⟨sBA2, hBA2, hsBA2_arg, hsBA2_S, hsBA2_Z, hsBA2_Rem,
                                                hsBA2_RC, hsBA2_SW, hsBA2_X, hsBA2_D, hsBA2_C2, hsBA2_T2,
                                                hsBA2_CT, hsBA2_Bl, hsBA2_BC, hsBA2_XBC, hsBA2_SD, hsBA2_Scr,
                                                  hsBA2_other⟩
                                              have hsBA2_orig : ∀ r : Fin 46,
                                                r ≠ vtZ → r ≠ vtS → r ≠ vtRem → r ≠ vtRCtr →
                                                  r ≠ vtSlotW → r ≠ vtArg → sBA2 r = [] := fun r a b c d e f => by
                                                by_cases hX : r = vtX; · rw [hX, hsBA2_X]; simp
                                                by_cases hD : r = vtD; · rw [hD, hsBA2_D]
                                                by_cases hC2 : r = vtC2; · rw [hC2, hsBA2_C2]
                                                by_cases hT2 : r = vtT2; · rw [hT2, hsBA2_T2]
                                                rw [hsBA2_other r a b c d e hX hD hC2 hT2 f]
                                                by_cases hOut : r = vtOut
                                                · rw [hOut, hsM1_Out]
                                                rw [hsM1_keep r hOut hD f]
                                                by_cases hC1 : r = vtC1; · rw [hC1, hsBA1_C1]
                                                by_cases hT1 : r = vtT1; · rw [hT1, hsBA1_T1]
                                                rw [hsBA1_other r a b c d e hX hD hC1 hT1 f]
                                                dsimp [sD]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hD)]
                                                exact hsuZero r a b c d e hX hC1 hC2 hT1 hT2
                                              have hE2 := hCallE sBA2
                                                (fun r' hr' => hsBA2_orig r' (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)))
                                                (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide) (by decide))
                                                (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide) (by decide))
                                                (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide) (by decide))
                                                (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide) (by decide))
                                                hsBA2_Scr
                                              rw [hsBA2_arg] at hE2
                                              rw [evalCertTreeFn_eq p₀ ct₀ kt₀ tower M_top Slist d1 x false cert2 tree2
                                                hSlen hd1_len] at hE2
                                              have hE2_cost : CE * ((pairPacket (pairPacket (encTowerS Slist)
                                                (encTowerS d1))
                                                  (pairPacket x (pairPacket [false] (pairPacket cert2 tree2)))).length +
                                                    2) ^ DE ≤
                                                  CE * cArgMax ^ max DE DZ * M ^ D_step := by
                                                have hlen2 : (pairPacket (pairPacket (encTowerS Slist) (encTowerS d1))
                                                    (pairPacket x (pairPacket [false]
                                                      (pairPacket cert2 tree2)))).length + 2 ≤
                                                    cArgMax * M ^ kArgMax := by
                                                  apply hM_arg_le
                                                  simp only [pairPacket_length, List.length_singleton]
                                                  omega
                                                have h2a := vtArg_poly_cost CE DE _
                                                  (cArgMax * M ^ kArgMax) cArgMax kArgMax M hlen2 le_rfl hM1
                                                have hD2 : M ^ (DE * kArgMax) ≤ M ^ D_step := by
                                                  apply Nat.pow_le_pow_right hM1
                                                  dsimp [D_step]
                                                  exact Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
                                                    (le_max_left _ _)
                                                have hC2 : cArgMax ^ DE ≤ cArgMax ^ max DE DZ :=
                                                  Nat.pow_le_pow_right (by dsimp [cArgMax]; omega) (le_max_left _ _)
                                                calc CE * ((pairPacket (pairPacket (encTowerS Slist) (encTowerS d1))
                                                        (pairPacket x (pairPacket [false]
                                                          (pairPacket cert2 tree2)))).length + 2) ^ DE
                                                    ≤ CE * cArgMax ^ DE * M ^ (DE * kArgMax) := h2a
                                                  _ = CE * (cArgMax ^ DE * M ^ (DE * kArgMax)) := by ring
                                                  _ ≤ CE * (cArgMax ^ max DE DZ * M ^ D_step) :=
                                                      Nat.mul_le_mul_left _ (Nat.mul_le_mul hC2 hD2)
                                                  _ = CE * cArgMax ^ max DE DZ * M ^ D_step := by ring
                                              have hMid_cost : 6 * (encTowerS d1).length + 2 * (sBA1 vtArg).length + 8 +
                                                  100 * ((encTowerS Slist).length + (encTowerS d1).length + x.length +
                                                    cert2.length + tree2.length + 3) ≤
                                                  500 * cArgMax * M ^ D_step := by
                                                apply hLin_le
                                                rw [hsBA1_arg_eq]
                                                simp only [pairPacket_length, h_emp_len, List.length_singleton]
                                                linarith only [hd1_bd, hparts]
                                              have hsBA2_acc : sBA2 vtAcc = [] := hsBA2_orig _ (by decide) (by decide)
                                                (by decide) (by decide) (by decide) (by decide)
                                              rcases (⟨_, rfl⟩ : ∃ o2, evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1 x
                                                false cert2 tree2 = o2) with ⟨o2, he2⟩
                                              cases o2 with
                                              | none =>
                                                  simp only [he2, Option.map_none] at hE2 ⊢
                                                  have eStep : SB
                                                    (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 0
                                                      sBA2 (C_step * M ^ D_step) := by
                                                    refine sb_weaken (sb_ifPop_true hrctr
                                                      (sb_ifPop_true hsa1_clean.2.2.1
                                                        (sb_seq2_0 hsu (sb_seq1 ePushD (sb_seq1 hBA1 (sb_seq2_0 hE1
                                                          (sb_seq1 hM1_sb (sb_seq1 hBA2 (sb_seq2_1 hE2
                                                            (sb_ret 0 sBA2)))))))))) ?_
                                                    have hcst : 2 * CE * cArgMax ^ max DE DZ + 1000 * cArgMax +
                                                      20 ≤ C_step := by
                                                      have hmul1 : 2 * CE * cArgMax ^ max DE DZ ≤
                                                          (2 * CE + CZ) * cArgMax ^ max DE DZ :=
                                                        Nat.mul_le_mul_right _ (by linarith only)
                                                      dsimp [C_step]; linarith only [hmul1]
                                                    have h1D : 1 ≤ cArgMax ^ max DE DZ :=
                                                      Nat.one_le_pow _ _ (by dsimp [cArgMax]; omega)
                                                    nlinarith only [hE1_cost, hPre1_cost, hE2_cost, hMid_cost, hcst,
                                                      h1D, h1M]
                                                  have hmul : C_step * M ^ D_step ≤ (r + 1 +
                                                    1) * (C_step * M ^ D_step) + 2 :=
                                                    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r +
                                                      1))) (Nat.le_add_right _ 2)
                                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                                  exact ⟨sBA2, sb_weaken (sb_loop_exit eStep) hmul, hsBA2_acc⟩
                                              | some d2 =>
                                                  simp only [he2, Option.map_some] at hE2 ⊢
                                                  have hd2_len : d2.length = tower.length := by
                                                    have := evalCertTree_length_eq p₀ ct₀ kt₀ tower M_top Slist d1 x
                                                      false cert2 tree2 d2 he2
                                                    omega
                                                  have hd2_bd : (encTowerS d2).length ≤ 2 * tower.length + slotW := by
                                                    have :=
                                                      (evalCertTree_out_length_le p₀ ct₀ kt₀ tower M_top Slist d1 x
                                                      false cert2 tree2 d2 he2).2
                                                    omega
                                                  let sE2 := sbUpd sBA2 vtOut (encTowerS d2)
                                                  have hsE2_arg : sE2 vtArg = sBA2 vtArg := by
                                                    dsimp [sE2]; rw [sbUpd_val_ne _ _ (by decide)]
                                                  have ePz := vtPrepZipArg_spec sE2 (encTowerS d2) (encTowerS Slist)
                                                    (sBA2 vtArg)
                                                    (by simp [sE2]) (by dsimp [sE2]; rw [sbUpd_val_ne _ _ (by decide),
                                                      hsBA2_S])
                                                    hsE2_arg (by dsimp [sE2]; rw [sbUpd_val_ne _ _ (by decide),
                                                      hsBA2_Scr])
                                                  rcases ePz with ⟨sZIn, hZIn, hsZIn_arg, hsZIn_out, hsZIn_S,
                                                    hsZIn_other⟩
                                                  have hsZIn_orig : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtRem → r ≠ vtRCtr →
                                                      r ≠ vtSlotW → r ≠ vtArg → sZIn r = [] := fun r a b c d e => by
                                                    by_cases hOut : r = vtOut; · rw [hOut, hsZIn_out]
                                                    by_cases hS : r = vtS; · rw [hS, hsZIn_S]
                                                    rw [hsZIn_other r hOut hS e]
                                                    dsimp [sE2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hOut)]
                                                    exact hsBA2_orig r a hS b c d e
                                                  have hZ_call := hCallZ sZIn
                                                    (fun r' hr' => hsZIn_orig r' (vt_lt12_ne hr' (by decide))
                                                      (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                      (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide)))
                                                    (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                      (by decide))
                                                    (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                      (by decide))
                                                    (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                      (by decide))
                                                    (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                      (by decide))
                                                    (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                      (by decide))
                                                  rw [hsZIn_arg] at hZ_call
                                                  simp only [zipAppendTowerFn, unpackPairProof_pairProof] at hZ_call
                                                  have hzip :=
                                                    encZipAppend_encTowerS tower.length d2 Slist hd2_len hSlen
                                                  rw [hzip] at hZ_call
                                                  let Snext := List.zipWith appendEncWordList d2 Slist
                                                  have hSn_len : Snext.length = tower.length := by
                                                    simp [Snext, hd2_len, hSlen]
                                                  have hSn_bd : (encTowerS Snext).length ≤ (R - r +
                                                    1) * (2 * tower.length + slotW) := by
                                                    rw [← encZipAppend_encTowerS tower.length d2 Slist hd2_len hSlen]
                                                    have hl := encZipAppend_len_le tower.length (encTowerS d2)
                                                      (encTowerS Slist)
                                                    have hRstep : (R - (r + 1) + 1) * (2 * tower.length + slotW) +
                                                      (2 * tower.length + slotW) =
                                                        (R - r + 1) * (2 * tower.length + slotW) := by
                                                      have h1r : R - (r + 1) + 2 = R - r + 1 := by omega
                                                      calc (R - (r + 1) + 1) * (2 * tower.length + slotW) +
                                                        (2 * tower.length + slotW)
                                                          = (R - (r + 1) + 2) * (2 * tower.length + slotW) := by ring
                                                        _ = (R - r + 1) * (2 * tower.length + slotW) := by rw [h1r]
                                                    omega
                                                  let sZOut := sbUpd sZIn vtOut (encTowerS Snext)
                                                  have eFz := vtFinishZip_spec sZOut (encTowerS Snext) (pairPacket
                                                    (encTowerS d2) (encTowerS Slist))
                                                    (by simp [sZOut])
                                                    (by
                                                      dsimp [sZOut]
                                                      rw [sbUpd_val_ne _ _ (by decide), hsZIn_arg])
                                                    (by
                                                      dsimp [sZOut]
                                                      rw [sbUpd_val_ne _ _ (by decide), hsZIn_S])
                                                    (by
                                                      dsimp [sZOut]
                                                      rw [sbUpd_val_ne _ _ (by decide)]
                                                      exact hsZIn_orig _ (by decide) (by decide)
                                                        (by decide) (by decide) (by decide))
                                                  rcases eFz with ⟨sNext, hFz, hsN_S, hsN_out, hsN_arg, hsN_other⟩
                                                  have hsN_clean : VTClean z (encTowerS Snext) (remRest.drop slotW)
                                                      (List.replicate r true) (List.replicate slotW true) sNext := by
                                                    have hsN_keep : ∀ r' : Fin 46, r' ≠ vtOut → r' ≠ vtS → r' ≠ vtArg →
                                                        sNext r' = sZIn r' := fun r' h1 h2 h3 => by
                                                      rw [hsN_other r' h1 h2 h3]
                                                      dsimp [sZOut]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
                                                    have hsZIn_keep : ∀ r' : Fin 46,
                                                      r' ≠ vtOut → r' ≠ vtS → r' ≠ vtArg →
                                                        sZIn r' = sBA2 r' := fun r' h1 h2 h3 => by
                                                      rw [hsZIn_other r' h1 h2 h3]
                                                      dsimp [sE2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
                                                    refine ⟨?_, hsN_S, ?_, ?_, ?_, fun r' a' b' c' d' e' => ?_⟩
                                                    · rw [hsN_keep vtZ (by decide) (by decide) (by decide),
                                                          hsZIn_keep vtZ (by decide) (by decide) (by decide), hsBA2_Z,
                                                          hsM1_keep vtZ (by decide) (by decide) (by decide), hsBA1_Z]
                                                      dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuZ]
                                                    · rw [hsN_keep vtRem (by decide) (by decide) (by decide),
                                                          hsZIn_keep vtRem (by decide) (by decide) (by decide),
                                                          hsBA2_Rem, hsM1_keep vtRem (by decide) (by decide)
                                                          (by decide), hsBA1_Rem]
                                                      dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuR]
                                                    · rw [hsN_keep vtRCtr (by decide) (by decide) (by decide),
                                                          hsZIn_keep vtRCtr (by decide) (by decide) (by decide),
                                                          hsBA2_RC, hsM1_keep vtRCtr (by decide) (by decide)
                                                          (by decide), hsBA1_RC]
                                                      dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuRC]
                                                    · rw [hsN_keep vtSlotW (by decide) (by decide) (by decide),
                                                          hsZIn_keep vtSlotW (by decide) (by decide) (by decide),
                                                          hsBA2_SW, hsM1_keep vtSlotW (by decide) (by decide)
                                                          (by decide), hsBA1_SW]
                                                      dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuSW]
                                                    · by_cases hOut : r' = vtOut; · rw [hOut, hsN_out]
                                                      by_cases hArg : r' = vtArg; · rw [hArg, hsN_arg]
                                                      rw [hsN_keep r' hOut b' hArg]
                                                      exact hsZIn_orig r' a' c' d' e' hArg
                                                  have hZ_cost : CZ * ((pairPacket (encTowerS d2)
                                                    (encTowerS Slist)).length + 2) ^ DZ ≤
                                                      CZ * cArgMax ^ max DE DZ * M ^ D_step := by
                                                    have hlenZ : (pairPacket (encTowerS d2) (encTowerS Slist)).length +
                                                      2 ≤
                                                        cArgMax * M ^ kArgMax := by
                                                      apply hM_arg_le
                                                      simp only [pairPacket_length]
                                                      omega
                                                    have hZa := vtArg_poly_cost CZ DZ _
                                                      (cArgMax * M ^ kArgMax) cArgMax kArgMax M hlenZ le_rfl hM1
                                                    have hDZ : M ^ (DZ * kArgMax) ≤ M ^ D_step := by
                                                      apply Nat.pow_le_pow_right hM1
                                                      dsimp [D_step]
                                                      exact Nat.mul_le_mul (le_trans (le_max_right _ _)
                                                        (le_max_left _ _)) (le_max_left _ _)
                                                    have hCZ : cArgMax ^ DZ ≤ cArgMax ^ max DE DZ :=
                                                      Nat.pow_le_pow_right (by dsimp [cArgMax]; omega)
                                                        (le_max_right _ _)
                                                    calc CZ * ((pairPacket (encTowerS d2) (encTowerS Slist)).length +
                                                      2) ^ DZ
                                                        ≤ CZ * cArgMax ^ DZ * M ^ (DZ * kArgMax) := hZa
                                                      _ = CZ * (cArgMax ^ DZ * M ^ (DZ * kArgMax)) := by ring
                                                      _ ≤ CZ * (cArgMax ^ max DE DZ * M ^ D_step) :=
                                                          Nat.mul_le_mul_left _ (Nat.mul_le_mul hCZ hDZ)
                                                      _ = CZ * cArgMax ^ max DE DZ * M ^ D_step := by ring
                                                  have hTail_cost : (20 * (encTowerS d2).length +
                                                    12 * (encTowerS Slist).length +
                                                      2 * (sBA2 vtArg).length + 30) +
                                                      (6 * (encTowerS Snext).length +
                                                        2 * (pairPacket (encTowerS d2) (encTowerS Slist)).length + 8) ≤
                                                      500 * cArgMax * M ^ D_step := by
                                                    apply hLin_le
                                                    rw [hsBA2_arg]
                                                    simp only [pairPacket_length, List.length_singleton]
                                                    have hSn_bd2 : (encTowerS Snext).length ≤ (encTowerS d2).length +
                                                      (encTowerS Slist).length := by
                                                      rw [← encZipAppend_encTowerS tower.length d2 Slist hd2_len hSlen]
                                                      exact encZipAppend_len_le tower.length (encTowerS d2)
                                                        (encTowerS Slist)
                                                    omega
                                                  have hStep1 : SB
                                                    (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length) sa 1
                                                      sNext (C_step * M ^ D_step) := by
                                                    refine sb_weaken (sb_ifPop_true hrctr
                                                      (sb_ifPop_true hsa1_clean.2.2.1
                                                      (sb_seq2_0 hsu (sb_seq1 ePushD (sb_seq1 hBA1 (sb_seq2_0 hE1
                                                        (sb_seq1 hM1_sb (sb_seq1 hBA2 (sb_seq2_0 hE2
                                                          (sb_seq1 hZIn (sb_seq2_0 hZ_call (sb_seq1 hFz
                                                            (sb_ret 1 sNext))))))))))))) ?_
                                                    have hcst : (2 * CE + CZ) * cArgMax ^ max DE DZ + 1500 * cArgMax +
                                                        50 ≤ C_step := by
                                                      dsimp [C_step]; linarith only
                                                    have hPowSum :
                                                        CE * cArgMax ^ max DE DZ * M ^ D_step +
                                                          CE * cArgMax ^ max DE DZ * M ^ D_step +
                                                          CZ * cArgMax ^ max DE DZ * M ^ D_step =
                                                        (2 * CE + CZ) * cArgMax ^ max DE DZ * M ^ D_step := by ring
                                                    have hLinSum :
                                                        500 * cArgMax * M ^ D_step + 500 * cArgMax * M ^ D_step +
                                                          500 * cArgMax * M ^ D_step =
                                                        1500 * cArgMax * M ^ D_step := by ring
                                                    have h50 : 50 ≤ 50 * M ^ D_step :=
                                                      Nat.le_mul_of_pos_right 50 h1M
                                                    have hCmul :
                                                        ((2 * CE + CZ) * cArgMax ^ max DE DZ + 1500 * cArgMax + 50) *
                                                          M ^ D_step ≤ C_step * M ^ D_step :=
                                                      Nat.mul_le_mul_right _ hcst
                                                    have hCMulExp :
                                                        ((2 * CE + CZ) * cArgMax ^ max DE DZ + 1500 * cArgMax + 50) *
                                                          M ^ D_step =
                                                        (2 * CE + CZ) * cArgMax ^ max DE DZ * M ^ D_step +
                                                          1500 * cArgMax * M ^ D_step + 50 * M ^ D_step := by ring
                                                    linarith only [hE1_cost, hPre1_cost, hE2_cost, hMid_cost, hZ_cost,
                                                      hTail_cost, hPowSum, hLinSum, h50, hCmul, hCMulExp]
                                                  have hrem_drop : (remRest.drop slotW).length ≤ a.length := by
                                                    simp only [List.length_cons] at hrem
                                                    rw [List.length_drop]; omega
                                                  obtain ⟨sf, hrec, hsf_acc⟩ := ih Snext (remRest.drop slotW) sNext
                                                    (by omega) hSn_len hrem_drop hSn_bd hsN_clean
                                                  have hsum : C_step * M ^ D_step + ((r + 1) * (C_step * M ^ D_step) +
                                                    2) =
                                                      (r + 1 + 1) * (C_step * M ^ D_step) + 2 := by ring
                                                  exact ⟨sf, sb_weaken (sb_loop_step hStep1 hrec) hsum.le, hsf_acc⟩

/-- Compiles `optVerifyTowerFn p₀ ct₀ kt₀ M_top tower` into a single deterministic polynomial-time
clocked `BinaryMachine.Program` over `(z, a)` pairs. -/
theorem compileOptVerifyTower (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) :
    ∃ (p : BinaryMachine.Program) (ct kt : Nat), ∀ (z a : Word),
      BinaryMachine.evaluate p (pairPacket z a) (bmClock ct kt (pairPacket z a)) =
        some (optVerifyTowerFn p₀ ct₀ kt₀ M_top tower z a) := by
  obtain ⟨pE, cE, kE, hE⟩ := compileEvalCertTree p₀ ct₀ kt₀ tower M_top
  obtain ⟨pZ, cZ, kZ, cZout, kZout, hZ⟩ := compileZipAppendTower tower.length
  obtain ⟨CE, DE, hCallE⟩ := sb_callWordFn 34 (evalCertTreeFn p₀ ct₀ kt₀ M_top tower)
    pE cE kE 1 1 hE (rArg := vtArg) (rOut := vtOut) (rIdx := vtIdx) (rTmp := vtWTmp)
    (rCall := vtWCall) (rScr := vtScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CZ, DZ, hCallZ⟩ := sb_callWordFn 34 (zipAppendTowerFn tower.length)
    pZ cZ kZ cZout kZout hZ (rArg := vtArg) (rOut := vtOut) (rIdx := vtIdx) (rTmp := vtWTmp)
    (rCall := vtWCall) (rScr := vtScr) (by decide) (by decide) (by decide) (by decide)
  let tp := towerOptParams M_top tower
  let cR := tp.1; let kR := tp.2.1
  let cSlot := tp.2.2.1; let kSlot := tp.2.2.2.1
  let cwOpt := tp.2.2.2.2.1; let kwOpt := tp.2.2.2.2.2
  obtain ⟨Cchk, Dchk, hChk⟩ := sb_checkPolyLen false 46 cwOpt kwOpt
    (rX := vtZ) (rW := vtRem) (rOut1 := vtOut1) (rOut2 := vtOut2)
    (rBase := vtBase) (rPow := vtPow) (rScr1 := vtScr) (rScr2 := vtScr2) (by decide)
  obtain ⟨CRp, DRp, hRp⟩ := sb_polyP_poly (k := 46) cR kR 1 (by omega)
    (rX := vtZ) (rOut := vtRCtr) (rBase := vtBase) (rPow := vtPow) (rScr1 := vtScr) (rScr2 := vtScr2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CSp, DSp, hSp⟩ := sb_polyP_poly (k := 46) cSlot kSlot 1 (by omega)
    (rX := vtZ) (rOut := vtSlotW) (rBase := vtBase) (rPow := vtPow) (rScr1 := vtScr) (rScr2 := vtScr2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let cCap : Nat := 10 * (cR + 1) * (2 * tower.length + cSlot + 10) + 50
  let kCap : Nat := kR + kSlot + 1
  let cArgMax : Nat := 50 * cCap + 50 * cwOpt + 100
  let kArgMax : Nat := max kCap kwOpt
  let D_step : Nat := max (max DE DZ) 1 * max kArgMax 1
  let C_step : Nat := (2 * CE + CZ) * cArgMax ^ max DE DZ + 2000 * cArgMax + 500
  let D_tot : Nat := max (max Dchk (max DRp DSp)) (max kR 1 + D_step) + 1
  let C_tot : Nat := Cchk + CRp + CSp + (cR + 2) * C_step + 4 * tower.length + 50
  refine sbCompilePairDecider 31 (vtVerifyMain pE cE kE pZ cZ kZ cR kR cSlot kSlot cwOpt kwOpt tower.length)
    (optVerifyTowerFn p₀ ct₀ kt₀ M_top tower) C_tot D_tot (fun z a => ?_)
  let n := z.length
  let R := cR * (n + 1) ^ kR
  let slotW := cSlot * (n + 1) ^ kSlot
  let M := z.length + a.length + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  let init : SBState 46 := fun i => if i.val = 12 then z else if i.val = 13 then a else []
  have h12 : init vtZ = z := rfl
  have h13 : init vtAcc = a := rfl
  have hInitZero : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtAcc → init r = [] := fun r h1 h2 => by
    dsimp [init]; simp [Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2]
  have eMv := sb_moveWord (k := 46) (src := vtAcc) (dst := vtRem) (scr := vtScr)
    (by decide) (by decide) (by decide) init (hInitZero _ (by decide) (by decide))
    (hInitZero _ (by decide) (by decide))
  rw [h13] at eMv
  let s1 := sbUpd (sbUpd init vtAcc []) vtRem a
  have hs1_z : s1 vtZ = z := by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), h12]
  have hs1_rem : s1 vtRem = a := by dsimp [s1]; rw [sbUpd_self]
  have hs1_other : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtRem → s1 r = [] := fun r hz hr => by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hr)]
    by_cases ha : r = vtAcc
    · rw [ha, sbUpd_self]
    · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha)]; exact hInitZero r hz ha
  have eChk := hChk s1 (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
    (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
    (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
  rw [hs1_z, hs1_rem] at eChk
  by_cases haLen : a.length = cwOpt * (n + 1) ^ kwOpt
  · have hneq : (a.length != cwOpt * (n + 1) ^ kwOpt) = false := by simp [haLen]
    have hchk0 :
        (if (if false = true then decide (a.length ≤ cwOpt * (z.length + 1) ^ kwOpt)
          else decide (a.length = cwOpt * (z.length + 1) ^ kwOpt)) = true then (0 : Fin 2) else 1) = 0 := by
      simp [haLen, n]
    rw [hchk0] at eChk
    have eRp := hRp s1 (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
      (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
      (hs1_other _ (by decide) (by decide))
    rw [hs1_z] at eRp
    let s2 := sbUpd s1 vtRCtr (List.replicate R true)
    have hs2_z : s2 vtZ = z := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_z]
    have hs2_other : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtRem → r ≠ vtRCtr → s2 r = [] := fun r a b c => by
      dsimp [s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne c)]; exact hs1_other r a b
    have eSp := hSp s2 (hs2_other _ (by decide) (by decide) (by decide))
      (hs2_other _ (by decide) (by decide) (by decide)) (hs2_other _ (by decide) (by decide) (by decide))
      (hs2_other _ (by decide) (by decide) (by decide)) (hs2_other _ (by decide) (by decide) (by decide))
    rw [hs2_z] at eSp
    let s3 := sbUpd s2 vtSlotW (List.replicate slotW true)
    have eSw := sb_pushWord (k := 46) vtS (encTowerS (List.replicate tower.length [])) s3
    have hs3_s : s3 vtS = [] := by
      dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs2_other _ (by decide) (by decide) (by decide)
    rw [hs3_s, List.append_nil] at eSw
    let s4 := sbUpd s3 vtS (encTowerS (List.replicate tower.length []))
    have hs4_clean : VTClean z (encTowerS (List.replicate tower.length [])) a
        (List.replicate R true) (List.replicate slotW true) s4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hs1_z]
      · dsimp [s4]; rw [sbUpd_self]
      · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hs1_rem]
      · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
      · dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
      · intro r ha hb hc hd he
        dsimp [s4, s3]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hb), sbUpd_val_ne _ _ (Fin.val_ne_of_ne he)]
        exact hs2_other r ha hc hd
    have hS0_bd : (encTowerS (List.replicate tower.length [])).length ≤
        (R - R + 1) * (2 * tower.length + slotW) := by
      rw [encTowerEmpty_len, Nat.sub_self, Nat.zero_add, Nat.one_mul]; omega
    obtain ⟨sf, hloop_sb, hsf_acc⟩ := vtVerifyLoop_spec p₀ ct₀ kt₀ M_top tower
      pE cE kE CE DE hCallE pZ cZ kZ CZ DZ hCallZ cR kR cSlot kSlot cwOpt kwOpt
      z a haLen R (List.replicate tower.length []) a s4 (le_refl R) List.length_replicate
      (le_refl a.length) hS0_bd hs4_clean
    change SB (.loop (vtRunEvalRoundStep pE cE kE pZ cZ kZ tower.length)) s4 0 sf
      ((R + 1) * (C_step * M ^ D_step) + 2) at hloop_sb
    rw [encTowerEmpty_len] at eSw
    have hopt_eq : optVerifyTowerFn p₀ ct₀ kt₀ M_top tower z a =
        verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R (List.replicate tower.length []) a := by
      simp [optVerifyTowerFn, tp, cR, kR, cSlot, kSlot, cwOpt, kwOpt, n, R, slotW, haLen]
    rw [hopt_eq]
    have hpop_acc : ∃ st',
        SB (sbIfPop vtAcc (sbRet (0 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (1 : Fin 2))) sf
          (if verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R (List.replicate tower.length []) a
            then 1 else 0) st' 2 := by
      cases hv : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R (List.replicate tower.length []) a with
      | false =>
          rw [hv] at hsf_acc
          exact ⟨sf, sb_ifPop_empty hsf_acc (sb_ret (0 : Fin 2) sf)⟩
      | true =>
          rw [hv] at hsf_acc
          exact ⟨sbUpd sf vtAcc [], sb_ifPop_true hsf_acc (sb_ret (1 : Fin 2) _)⟩
    rcases hpop_acc with ⟨st', hpop_sb⟩
    refine ⟨st', sb_weaken (sb_seq1 eMv (sb_seq2_0 eChk (sb_seq1 eRp (sb_seq1 eSp
      (sb_seq1 eSw (sb_seq1 hloop_sb hpop_sb)))))) ?_⟩
    have hMn : n + 1 ≤ M := by dsimp [M, n]; omega
    have hMa : z.length + a.length + 2 = M := rfl
    have hChk_bd : Cchk * (z.length + a.length + 2) ^ Dchk ≤ Cchk * M ^ D_tot :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega))
    have hRp_bd : CRp * (z.length + 1) ^ DRp ≤ CRp * M ^ D_tot :=
      Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hMn _)
        (Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)))
    have hSp_bd : CSp * (z.length + 1) ^ DSp ≤ CSp * M ^ D_tot :=
      Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hMn _)
        (Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)))
    have hR1_bd : R + 1 ≤ (cR + 1) * M ^ max kR 1 := by
      have h1K : 1 ≤ M ^ max kR 1 := Nat.one_le_pow _ _ hM1
      have hkR_bd : (n + 1) ^ kR ≤ M ^ max kR 1 :=
        le_trans (Nat.pow_le_pow_left hMn _) (Nat.pow_le_pow_right hM1 (le_max_left _ _))
      have hRc : cR * (n + 1) ^ kR ≤ cR * M ^ max kR 1 := Nat.mul_le_mul_left _ hkR_bd
      have hadd : (cR + 1) * M ^ max kR 1 = cR * M ^ max kR 1 + M ^ max kR 1 := by ring
      dsimp [R]; omega
    have hLoop_bd : (R + 1) * (C_step * M ^ D_step) ≤ (cR + 1) * C_step * M ^ D_tot := by
      have h1 := Nat.mul_le_mul_right (C_step * M ^ D_step) hR1_bd
      have hpow : M ^ max kR 1 * M ^ D_step ≤ M ^ D_tot := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)
      calc (R + 1) * (C_step * M ^ D_step)
          ≤ ((cR + 1) * M ^ max kR 1) * (C_step * M ^ D_step) := h1
        _ = (cR + 1) * C_step * (M ^ max kR 1 * M ^ D_step) := by ring
        _ ≤ (cR + 1) * C_step * M ^ D_tot := Nat.mul_le_mul_left _ hpow
    have hLinM : 6 * a.length + 4 + (2 * tower.length + 2) + 4 ≤ 12 * M + 2 * tower.length := by
      dsimp [M]; omega
    have h1D : 1 ≤ M ^ D_tot := Nat.one_le_pow _ _ hM1
    have hMD : M ≤ M ^ D_tot :=
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ D_tot := Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)
    have hCsum : Cchk + CRp + CSp + (cR + 1) * C_step + 2 * tower.length + 12 ≤ C_tot := by
      have hcs : (cR + 1) * C_step ≤ (cR + 2) * C_step := Nat.mul_le_mul_right _ (by linarith only)
      dsimp [C_tot]; linarith only [hcs]
    have hCmul : (Cchk + CRp + CSp + (cR + 1) * C_step + 2 * tower.length + 12) * M ^ D_tot =
        Cchk * M ^ D_tot + CRp * M ^ D_tot + CSp * M ^ D_tot +
          (cR + 1) * C_step * M ^ D_tot + 2 * tower.length * M ^ D_tot + 12 * M ^ D_tot := by ring
    have hCbd : (Cchk + CRp + CSp + (cR + 1) * C_step + 2 * tower.length + 12) * M ^ D_tot ≤
        C_tot * M ^ D_tot := Nat.mul_le_mul_right _ hCsum
    have h2t : 2 * tower.length ≤ 2 * tower.length * M ^ D_tot := Nat.le_mul_of_pos_right _ h1D
    rw [hMa] at hChk_bd ⊢
    nlinarith only [hChk_bd, hRp_bd, hSp_bd, hLoop_bd, hLinM, h1D, hMD, h2t, hCmul, hCbd]
  · have hneq : (a.length != cwOpt * (n + 1) ^ kwOpt) = true := by simp [haLen]
    have hchk1 :
        (if (if false = true then decide (a.length ≤ cwOpt * (z.length + 1) ^ kwOpt)
          else decide (a.length = cwOpt * (z.length + 1) ^ kwOpt)) = true then (0 : Fin 2) else 1) = 1 := by
      simp [haLen, n]
    rw [hchk1] at eChk
    have hopt_f : optVerifyTowerFn p₀ ct₀ kt₀ M_top tower z a = false := by
      simp [optVerifyTowerFn, tp, cwOpt, kwOpt, n, hneq]
    simp only [hopt_f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, sb_weaken (sb_seq1 eMv (sb_seq2_1 eChk (sb_ret 0 _))) ?_⟩
    have hMa : z.length + a.length + 2 = M := rfl
    have hChk_bd : Cchk * M ^ Dchk ≤ Cchk * M ^ D_tot := by
      rw [← hMa]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega))
    have h1D : 1 ≤ M ^ D_tot := Nat.one_le_pow _ _ hM1
    have hMD : M ≤ M ^ D_tot :=
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ D_tot := Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)
    have h6a : 6 * a.length + 5 ≤ 10 * M ^ D_tot := by
      have : 6 * a.length + 5 ≤ 10 * M := by dsimp [M]; omega
      nlinarith only [this, hMD]
    have hC : Cchk + 10 ≤ C_tot := by dsimp [C_tot]; omega
    have hCmul : (Cchk + 10) * M ^ D_tot = Cchk * M ^ D_tot + 10 * M ^ D_tot := by ring
    have hCmul2 : (Cchk + 10) * M ^ D_tot ≤ C_tot * M ^ D_tot := Nat.mul_le_mul_right _ hC
    rw [hMa] at eChk ⊢
    nlinarith only [hChk_bd, h6a, hCmul, hCmul2]

end CompileOptVerifyTower

end PNP.UniformOUHLooseMain
