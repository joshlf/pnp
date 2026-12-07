import PNP.UniformOUHLooseCollapse

/-!
# Uniform Clocked Base Evaluators and `extractNegTrees` (`§5`)

This module extends `PNP.UniformOUHLooseCollapse` with uniform clocked `BinaryMachine.Program`
compilers for the base utilities used across `extractTreeS` and `evalCertTree`:

1. **Base StackBlock & Query Utilities:** `sb_reg_len_le`, `sbIsNil`, `sbEqSingleton`,
   `sbEqWordsKeep`, `checkSeenQBFn` / `compileCheckSeenQB`, `buildQueryFn` /
   `compileBuildQuery`, and `decTowerS` / `isTowerSFn` / `compileIsTowerS`.
2. **Negative-Tree Loop Extractor (`compileExtractNegFn`):** Compiles `extractNegFn`
   backing `extractNegTrees` to a polynomial-time clocked `BinaryMachine.Program`.
-/
namespace PNP.UniformOUHLooseEvaluators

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

/-! ## Section 1: Base StackBlock Helpers, `checkSeenQB`, and `buildQuery` -/

section BaseHelpers

private lemma stackExec_reg_len_le {k m : Nat} {B : StackBlock k m}
    {regs : List Word} {q : Fin m} {regs' : List Word} {s pk : Nat}
    (h : StackExec k B regs q regs' s pk) (hlen : regs.length = k) :
    regs'.length = k ∧ ∀ i : Nat, i < k →
      (regs'[i]?.getD []).length ≤ (regs[i]?.getD []).length + s := by
  induction h with
  | nop regs => exact ⟨hlen, fun _ _ => Nat.le_add_right _ _⟩
  | push r b regs hlen =>
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      by_cases hir : i = r.val
      · subst hir
        rw [List.getElem?_set_self (by simp [hlen, r.isLt]),
          List.getElem?_eq_getElem (hlen.symm ▸ r.isLt)]
        simp
      · rw [List.getElem?_set_ne (by omega)]
        exact Nat.le_add_right _ _
  | pop_empty r regs hlen _ => exact ⟨hlen, fun _ _ => Nat.le_add_right _ _⟩
  | pop_cons r regs hlen c tl hcons =>
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      by_cases hir : i = r.val
      · subst hir
        rw [List.getElem?_set_self (by simp [hlen, r.isLt]),
          List.getElem?_eq_getElem (hlen.symm ▸ r.isLt)]
        have hc : (regs[r.val]'(hlen.symm ▸ r.isLt)).length = tl.length + 1 := by
          rw [hcons, List.length_cons]
        simp only [Option.getD_some]
        omega
      · rw [List.getElem?_set_ne (by omega)]
        exact Nat.le_add_right _ _
  | retarget _ _ _ _ _ _ _ _ ih => exact ih hlen
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      obtain ⟨h1, hg1⟩ := ih1 hlen
      obtain ⟨h2, hg2⟩ := ih2 h1
      exact ⟨h2, fun i hi => le_trans (hg2 i hi) (by have := hg1 i hi; omega)⟩
  | loop_exit _ _ _ _ _ _ ih => exact ih hlen
  | loop_step _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      obtain ⟨h1, hg1⟩ := ih1 hlen
      obtain ⟨h2, hg2⟩ := ih2 h1
      exact ⟨h2, fun i hi => le_trans (hg2 i hi) (by have := hg1 i hi; omega)⟩

/-- Any `SB` execution increases the length of any register `r` by at most its step bound `bd`. -/
theorem sb_reg_len_le {k m : Nat} {B : StackBlock k m} {st st' : SBState k} {q : Fin m}
    {bd : Nat} (h : SB B st q st' bd) (r : Fin k) :
    (st' r).length ≤ (st r).length + bd := by
  obtain ⟨s, _, hs, hex⟩ := h
  obtain ⟨_, hg⟩ := stackExec_reg_len_le hex List.length_ofFn
  have h1 := hg r.val r.isLt
  simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.getD_some, Fin.eta] at h1
  omega

/-- Tests whether register `r` is empty (`[]`), restoring `st` unchanged (`0` iff `st r = []`). -/
def sbIsNil (k : Nat) (r : Fin k) : StackBlock k 2 :=
  sbIfPop r (sbRet 0) (sbSeq1 (.push r false) (sbRet 1)) (sbSeq1 (.push r true) (sbRet 1))

/-- `SB` specification for `sbIsNil`: returns `0` iff `st r == []`, preserving `st` in `3` steps. -/
theorem sb_isNil {k : Nat} (r : Fin k) (st : SBState k) :
    SB (sbIsNil k r) st (if st r == [] then 0 else 1) st 3 := by
  cases h : st r with
  | nil => simpa [sbIsNil, h] using sb_weaken (sb_ifPop_empty h (sb_ret (0 : Fin 2) st)) (by omega)
  | cons b tl =>
      have heq : sbUpd (sbUpd st r tl) r (b :: tl) = st := by
        funext i; by_cases hi : i = r <;> simp [sbUpd, hi, h]
      cases b
      · have hp := sb_push r false (sbUpd st r tl)
        rw [sbUpd_self, heq] at hp
        simpa [sbIsNil, h] using sb_ifPop_false h (sb_seq1 hp (sb_ret (1 : Fin 2) st))
      · have hp := sb_push r true (sbUpd st r tl)
        rw [sbUpd_self, heq] at hp
        simpa [sbIsNil, h] using sb_ifPop_true h (sb_seq1 hp (sb_ret (1 : Fin 2) st))

/-- Tests whether register `r` equals singleton `[b]`, restoring `st` (`0` iff `st r = [b]`). -/
def sbEqSingleton (k : Nat) (r : Fin k) (b : Bool) : StackBlock k 2 :=
  let pushBack : StackBlock k 2 := sbSeq1 (.push r b) (sbRet (0 : Fin 2))
  sbIfPop r (sbRet (1 : Fin 2))
    (if b then sbSeq1 (.push r false) (sbRet (1 : Fin 2))
     else sbIfPop r pushBack
       (sbSeq1 (.push r false) (sbSeq1 (.push r false) (sbRet (1 : Fin 2))))
       (sbSeq1 (.push r true) (sbSeq1 (.push r false) (sbRet (1 : Fin 2)))))
    (if !b then sbSeq1 (.push r true) (sbRet (1 : Fin 2))
     else sbIfPop r pushBack
       (sbSeq1 (.push r false) (sbSeq1 (.push r true) (sbRet (1 : Fin 2))))
       (sbSeq1 (.push r true) (sbSeq1 (.push r true) (sbRet (1 : Fin 2)))))

/-- `SB` specification for `sbEqSingleton`: returns `0` iff `st r == [b]`, preserving `st`. -/
theorem sb_eqSingleton {k : Nat} (r : Fin k) (b : Bool) (st : SBState k) :
    SB (sbEqSingleton k r b) st (if st r == [b] then 0 else 1) st 5 := by
  cases h : st r with
  | nil =>
      simpa [sbEqSingleton, h] using
        sb_weaken (b₂ := 5) (sb_ifPop_empty h (sb_ret (1 : Fin 2) st)) (by omega)
  | cons c tl =>
      have hback : sbUpd (sbUpd st r tl) r (c :: tl) = st := by
        funext i; by_cases hi : i = r <;> simp [sbUpd, hi, h]
      cases b <;> cases c
      · cases tl with
        | nil =>
            have hp := sb_push r false (sbUpd st r [])
            rw [sbUpd_self] at hp
            rw [hback] at hp
            have res : SB (sbEqSingleton k r false) st 0 st 5 :=
              sb_weaken (b₂ := 5)
                (sb_ifPop_false h (sb_ifPop_empty (sbUpd_self st r [])
                  (sb_seq1 hp (sb_ret (0 : Fin 2) st))))
                (by omega)
            simpa [h] using res
        | cons d ts =>
            let s1 := sbUpd st r (d :: ts)
            have hs1_r : s1 r = d :: ts := sbUpd_self st r (d :: ts)
            let s2 := sbUpd s1 r ts
            have hs2_r : s2 r = ts := sbUpd_self s1 r ts
            have hp1 := sb_push r d s2
            rw [hs2_r] at hp1
            have hs1_back : sbUpd s2 r (d :: ts) = s1 := by
              funext i; by_cases hi : i = r <;> simp [s2, s1, sbUpd, hi]
            rw [hs1_back] at hp1
            have hp2 := sb_push r false s1
            rw [hs1_r] at hp2
            have hs_back : sbUpd s1 r (false :: d :: ts) = st := by
              funext i; by_cases hi : i = r <;> simp [s1, sbUpd, hi, h]
            rw [hs_back] at hp2
            cases d
            · have res : SB (sbEqSingleton k r false) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_false h (sb_ifPop_false hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res
            · have res : SB (sbEqSingleton k r false) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_false h (sb_ifPop_true hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res
      · have hp := sb_push r true (sbUpd st r tl)
        rw [sbUpd_self, hback] at hp
        have res : SB (sbEqSingleton k r false) st 1 st 5 :=
          sb_weaken (b₂ := 5) (sb_ifPop_true h (sb_seq1 hp (sb_ret (1 : Fin 2) st))) (by omega)
        simpa [h] using res
      · have hp := sb_push r false (sbUpd st r tl)
        rw [sbUpd_self, hback] at hp
        have res : SB (sbEqSingleton k r true) st 1 st 5 :=
          sb_weaken (b₂ := 5) (sb_ifPop_false h (sb_seq1 hp (sb_ret (1 : Fin 2) st))) (by omega)
        simpa [h] using res
      · cases tl with
        | nil =>
            have hp := sb_push r true (sbUpd st r [])
            rw [sbUpd_self] at hp
            rw [hback] at hp
            have res : SB (sbEqSingleton k r true) st 0 st 5 :=
              sb_weaken (b₂ := 5)
                (sb_ifPop_true h (sb_ifPop_empty (sbUpd_self st r [])
                  (sb_seq1 hp (sb_ret (0 : Fin 2) st))))
                (by omega)
            simpa [h] using res
        | cons d ts =>
            let s1 := sbUpd st r (d :: ts)
            have hs1_r : s1 r = d :: ts := sbUpd_self st r (d :: ts)
            let s2 := sbUpd s1 r ts
            have hs2_r : s2 r = ts := sbUpd_self s1 r ts
            have hp1 := sb_push r d s2
            rw [hs2_r] at hp1
            have hs1_back : sbUpd s2 r (d :: ts) = s1 := by
              funext i; by_cases hi : i = r <;> simp [s2, s1, sbUpd, hi]
            rw [hs1_back] at hp1
            have hp2 := sb_push r true s1
            rw [hs1_r] at hp2
            have hs_back : sbUpd s1 r (true :: d :: ts) = st := by
              funext i; by_cases hi : i = r <;> simp [s1, sbUpd, hi, h]
            rw [hs_back] at hp2
            cases d
            · have res : SB (sbEqSingleton k r true) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_true h (sb_ifPop_false hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res
            · have res : SB (sbEqSingleton k r true) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_true h (sb_ifPop_true hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res

/-- Non-destructively compares `st a` and `st b` using empty scratch `tmp1, tmp2, scr`:
returns `0` iff `st a == st b` and `1` otherwise, restoring `st` completely. -/
def sbEqWordsKeep (k : Nat) (a b tmp1 tmp2 scr : Fin k) : StackBlock k 2 :=
  sbSeq1 (sbCopyWord k a tmp1 scr)
    (sbSeq1 (sbCopyWord k b tmp2 scr)
      (sbSeq3 (sbCmpWords k tmp1 tmp2 scr)
        (sbSeq1 (sbClear k tmp1) (sbSeq1 (sbClear k tmp2) (sbSeq1 (sbClear k scr) (sbRet 0))))
        (sbSeq1 (sbClear k tmp1) (sbSeq1 (sbClear k tmp2) (sbSeq1 (sbClear k scr) (sbRet 1))))
        (sbSeq1 (sbClear k tmp1) (sbSeq1 (sbClear k tmp2) (sbSeq1 (sbClear k scr) (sbRet 1))))))

/-- `SB` specification for `sbEqWordsKeep`: returns `0` iff `st a == st b`, restoring `st`. -/
theorem sb_eqWordsKeep {k : Nat} {a b tmp1 tmp2 scr : Fin k}
    (ha1 : a ≠ tmp1) (ha2 : a ≠ tmp2) (ha3 : a ≠ scr)
    (hb1 : b ≠ tmp1) (hb2 : b ≠ tmp2) (hb3 : b ≠ scr)
    (h12 : tmp1 ≠ tmp2) (h13 : tmp1 ≠ scr) (h23 : tmp2 ≠ scr)
    (st : SBState k) (ht1 : st tmp1 = []) (ht2 : st tmp2 = []) (hsc : st scr = []) :
    SB (sbEqWordsKeep k a b tmp1 tmp2 scr) st (if st a == st b then 0 else 1) st
      (45 * ((st a).length + (st b).length) + 80) := by
  have ec1 := sb_copyWord (k := k) (src := a) (dst := tmp1) (scr := scr) ha1 ha3 h13 st hsc
  rw [ht1, List.append_nil] at ec1
  let s1 := sbUpd st tmp1 (st a)
  have hs1_b : s1 b = st b := by simp [s1, hb1]
  have hs1_t2 : s1 tmp2 = [] := by simp [s1, h12.symm, ht2]
  have hs1_sc : s1 scr = [] := by simp [s1, h13.symm, hsc]
  have ec2 := sb_copyWord (k := k) (src := b) (dst := tmp2) (scr := scr) hb2 hb3 h23 s1 hs1_sc
  rw [hs1_b, hs1_t2, List.append_nil] at ec2
  let s2 := sbUpd s1 tmp2 (st b)
  have hs2_t1 : s2 tmp1 = st a := by simp [s2, s1, sbUpd, h12]
  have hs2_t2 : s2 tmp2 = st b := by simp [s2]
  have hs2_sc : s2 scr = [] := by simp [s2, s1, sbUpd, h23.symm, h13.symm, hsc]
  obtain ⟨s3, ecmp, hpres⟩ := sb_cmpWords h12 h13 h23 s2 hs2_sc
  rw [hs2_t1, hs2_t2] at ecmp
  have hlen1 : (s3 tmp1).length ≤ (st a).length + (4 * (st a).length + 7) := by
    have h := sb_reg_len_le ecmp tmp1; rw [hs2_t1] at h; exact h
  have hlen2 : (s3 tmp2).length ≤ (st b).length + (4 * (st a).length + 7) := by
    have h := sb_reg_len_le ecmp tmp2; rw [hs2_t2] at h; exact h
  have hlen3 : (s3 scr).length ≤ 4 * (st a).length + 7 := by
    have h := sb_reg_len_le ecmp scr; rw [hs2_sc, List.length_nil, Nat.zero_add] at h; exact h
  have hcl1 := sb_clear tmp1 s3
  let s4 := sbUpd s3 tmp1 []
  have hcl2 := sb_clear tmp2 s4
  let s5 := sbUpd s4 tmp2 []
  have hcl3 := sb_clear scr s5
  let s6 := sbUpd s5 scr []
  have hs4_t2 : (s4 tmp2).length = (s3 tmp2).length := by simp [s4, h12.symm]
  have hs5_sc : (s5 scr).length = (s3 scr).length := by simp [s5, s4, sbUpd, h23.symm, h13.symm]
  rw [hs4_t2] at hcl2
  rw [hs5_sc] at hcl3
  have hs6_eq : s6 = st := by
    funext r
    by_cases r1 : r = tmp1; · subst r1; simp [s6, s5, s4, sbUpd, h13, h12, ht1]
    by_cases r2 : r = tmp2; · subst r2; simp [s6, s5, s4, sbUpd, h23, ht2]
    by_cases r3 : r = scr; · subst r3; simp [s6, hsc]
    have h3 := hpres r r1 r2 r3
    simpa [s6, s5, s4, s2, s1, sbUpd, r1, r2, r3] using h3
  change SB (sbClear k scr) s5 0 s6 (2 * (s3 scr).length + 2) at hcl3
  rw [hs6_eq] at hcl3
  have hcost : 7 * (st a).length + 5 + (7 * (st b).length + 5 + (4 * (st a).length + 7 +
      (2 * (s3 tmp1).length + 2 + (2 * (s3 tmp2).length + 2 + (2 * (s3 scr).length + 2 + 1))))) ≤
      45 * ((st a).length + (st b).length) + 80 := by omega
  by_cases heq : st a == st b
  · simp only [heq, ↓reduceIte] at ecmp ⊢
    exact sb_weaken (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq3_0 ecmp
      (sb_seq1 hcl1 (sb_seq1 hcl2 (sb_seq1 hcl3 (sb_ret (0 : Fin 2) st))))))) hcost
  · have hne : (st a == st b) = false := Bool.eq_false_iff.mpr heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at ecmp ⊢
    by_cases hlt : wordLexLt (st a) (st b) = true
    · simp only [hlt, ↓reduceIte] at ecmp
      exact sb_weaken (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq3_1 ecmp
        (sb_seq1 hcl1 (sb_seq1 hcl2 (sb_seq1 hcl3 (sb_ret (1 : Fin 2) st))))))) hcost
    · have hltf : wordLexLt (st a) (st b) = false := Bool.eq_false_iff.mpr hlt
      simp only [hltf, Bool.false_eq_true, ↓reduceIte] at ecmp
      exact sb_weaken (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq3_2 ecmp
        (sb_seq1 hcl1 (sb_seq1 hcl2 (sb_seq1 hcl3 (sb_ret (1 : Fin 2) st))))))) hcost

/-- Partial word function backing `checkSeenQB`: on `pairPacket (pairPacket q bW) seenQB`,
returns `some []` iff `bW = [b]` and `checkSeenQB q b seenQB = true`. -/
def checkSeenQBFn (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (qb, seenQB) =>
      match unpackPairProof qb with
      | some (q, bW) =>
          if bW == [true] then if checkSeenQB q true seenQB then some [] else none
          else if bW == [false] then if checkSeenQB q false seenQB then some [] else none
          else none
      | none => none
  | none => none

private abbrev csArg  : Fin 26 := ⟨12, by omega⟩
private abbrev csOut  : Fin 26 := ⟨13, by omega⟩
private abbrev csQB   : Fin 26 := ⟨14, by omega⟩
private abbrev csSeen : Fin 26 := ⟨15, by omega⟩
private abbrev csQ    : Fin 26 := ⟨16, by omega⟩
private abbrev csBW   : Fin 26 := ⟨17, by omega⟩
private abbrev csHd   : Fin 26 := ⟨18, by omega⟩
private abbrev csTl   : Fin 26 := ⟨19, by omega⟩
private abbrev csQp   : Fin 26 := ⟨20, by omega⟩
private abbrev csBWp  : Fin 26 := ⟨21, by omega⟩
private abbrev csTmp1 : Fin 26 := ⟨22, by omega⟩
private abbrev csTmp2 : Fin 26 := ⟨23, by omega⟩
private abbrev csScr  : Fin 26 := ⟨24, by omega⟩
private abbrev csFlag : Fin 26 := ⟨25, by omega⟩

private def checkSeenStepSB : StackBlock 26 2 :=
  let rej : StackBlock 26 2 := sbSeq1 (.push csFlag true) (sbRet 0)
  let advance : StackBlock 26 2 :=
    sbSeq1 (sbClear 26 csQp)
      (sbSeq1 (sbClear 26 csBWp)
        (sbSeq1 (sbMoveWord 26 csTl csSeen csScr) (sbRet 1)))
  sbSeq2 (sbIsNil 26 csSeen)
    (sbRet 0)
    (sbSeq2 (sbUnpackPairTotal 26 csSeen csHd csTl csScr)
      (sbSeq2 (sbUnpackPairTotal 26 csHd csQp csBWp csScr)
        (sbSeq2 (sbEqWordsKeep 26 csQp csQ csTmp1 csTmp2 csScr)
          (sbSeq2 (sbEqWordsKeep 26 csBWp csBW csTmp1 csTmp2 csScr) advance rej)
          advance)
        rej)
      rej)

private def checkSeenQBSB : StackBlock 26 2 :=
  let runCheck : StackBlock 26 2 :=
    sbSeq1 (.loop checkSeenStepSB)
      (sbIfPop csFlag (sbRet 0) (sbRet 1) (sbRet 1))
  sbSeq2 (sbUnpackPairTotal 26 csArg csQB csSeen csScr)
    (sbSeq2 (sbUnpackPairTotal 26 csQB csQ csBW csScr)
      (sbSeq2 (sbEqSingleton 26 csBW true)
        runCheck
        (sbSeq2 (sbEqSingleton 26 csBW false) runCheck (sbRet 1)))
      (sbRet 1))
    (sbRet 1)

private lemma checkSeen_loop_spec (arg q bW : Word) (b : Bool) (hbW : bW = [b]) :
    ∀ (nLen : Nat) (seenC : Word) (sa : SBState 26),
      seenC.length ≤ nLen → seenC.length ≤ arg.length → q.length ≤ arg.length →
      sa csSeen = seenC → sa csQ = q → sa csBW = bW →
      sa csOut = [] → sa csHd = [] → sa csTl = [] → sa csQp = [] → sa csBWp = [] →
      sa csTmp1 = [] → sa csTmp2 = [] → sa csScr = [] → sa csFlag = [] →
      ∃ sf, sf csOut = [] ∧
        sf csFlag = (if checkSeenQB q b seenC then [] else [true]) ∧
        SB (.loop checkSeenStepSB) sa 0 sf ((seenC.length + 1) * (150 * (arg.length + 2))) := by
  intro nLen
  induction nLen with
  | zero =>
      intro seenC sa hlen _ _ hSn _ _ hO _ _ _ _ _ _ _ hFl
      have hnil : seenC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have e0 := sb_isNil csSeen sa
      rw [hSn] at e0
      have hchk : checkSeenQB q b [] = true := by
        rw [checkSeenQB_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])]; simp
      refine ⟨sa, hO, by rw [hchk, hFl]; rfl, ?_⟩
      exact sb_weaken (sb_loop_exit (sb_seq2_0 e0 (sb_ret (0 : Fin 2) sa))) (by simp; omega)
  | succ nLen ih =>
      intro seenC sa hlen harg hq hSn hQ hBW hO hHd hTl hQp hBWp hT1 hT2 hSc hFl
      by_cases hnil : seenC = []
      · subst hnil
        have e0 := sb_isNil csSeen sa
        rw [hSn] at e0
        have hchk : checkSeenQB q b [] = true := by
          rw [checkSeenQB_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])]; simp
        refine ⟨sa, hO, by rw [hchk, hFl]; rfl, ?_⟩
        exact sb_weaken (sb_loop_exit (sb_seq2_0 e0 (sb_ret (0 : Fin 2) sa))) (by simp; omega)
      · have e0 := sb_isNil csSeen sa
        have hne : (sa csSeen == []) = false := by simp [hSn, hnil]
        rw [hne] at e0
        obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 26) (pkt := csSeen)
          (rU := csHd) (rV := csTl) (rScr := csScr)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          sa hHd hTl hSc
        rw [hSn] at e1 h1s h1n
        cases hus : unpackPairProof seenC with
        | none =>
            rw [hus] at e1
            rw [h1n hus] at e1
            let s1' := sbUpd sa csSeen []
            have ep := sb_push csFlag true s1'
            rw [show sbUpd s1' csFlag (true :: s1' csFlag) = sbUpd s1' csFlag [true] by
              simp [s1', hFl]] at ep
            have hchk : checkSeenQB q b seenC = false := by
              rw [checkSeenQB_of_none hus]; simpa using hnil
            refine ⟨sbUpd s1' csFlag [true], by simp [s1', hO], by simp [hchk], ?_⟩
            refine sb_weaken (sb_loop_exit (sb_seq2_1 e0 (sb_seq2_1 e1 (sb_seq1 ep
                (sb_ret (0 : Fin 2) _))))) ?_
            have : 1 ≤ seenC.length + 1 := by omega
            have hm := Nat.mul_le_mul_right (150 * (arg.length + 2)) this
            rw [Nat.one_mul] at hm
            omega
        | some pr =>
            rcases pr with ⟨hd, tl⟩
            have heqs := unpackPairProof_eq_pair' hus
            have hlt : tl.length ≤ nLen := by rw [heqs, pairPacket_length] at hlen; omega
            have hhd_le : hd.length ≤ arg.length := by rw [heqs, pairPacket_length] at harg; omega
            rw [hus] at e1
            rw [h1s hd tl hus] at e1
            let s1' := sbUpd (sbUpd (sbUpd sa csSeen []) csHd hd) csTl tl
            obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 26) (pkt := csHd)
              (rU := csQp) (rV := csBWp) (rScr := csScr)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              s1' (by simp [s1', sbUpd, hQp]) (by simp [s1', sbUpd, hBWp]) (by simp [s1', sbUpd, hSc])
            rw [show s1' csHd = hd by simp [s1', sbUpd]] at e2 h2s h2n
            cases huh : unpackPairProof hd with
            | none =>
                rw [huh] at e2
                rw [h2n huh] at e2
                let s2' := sbUpd s1' csHd []
                have ep := sb_push csFlag true s2'
                have hs2f : s2' csFlag = [] := by simp [s2', s1', sbUpd, hFl]
                rw [hs2f] at ep
                have hchk : checkSeenQB q b seenC = false := by
                  rw [checkSeenQB_of_some hus]; simp [huh]
                refine ⟨sbUpd s2' csFlag [true], by simp [s2', s1', sbUpd, hO], by simp [hchk], ?_⟩
                refine sb_weaken (sb_loop_exit (sb_seq2_1 e0 (sb_seq2_0 e1 (sb_seq2_1 e2
                  (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))) ?_
                have : 1 ≤ seenC.length + 1 := by omega
                have hm := Nat.mul_le_mul_right (150 * (arg.length + 2)) this
                rw [Nat.one_mul] at hm; omega
            | some prh =>
                rcases prh with ⟨q', bW'⟩
                have heqh := unpackPairProof_eq_pair' huh
                have hq'_le : q'.length ≤ arg.length := by rw [heqh, pairPacket_length] at hhd_le; omega
                have hbw'_le : bW'.length ≤ arg.length := by rw [heqh, pairPacket_length] at hhd_le; omega
                rw [huh] at e2
                rw [h2s q' bW' huh] at e2
                let s2' := sbUpd (sbUpd (sbUpd s1' csHd []) csQp q') csBWp bW'
                have eq1 := sb_eqWordsKeep (k := 26) (a := csQp) (b := csQ) (tmp1 := csTmp1)
                  (tmp2 := csTmp2) (scr := csScr) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  s2' (by simp [s2', s1', sbUpd, hT1]) (by simp [s2', s1', sbUpd, hT2])
                  (by simp [s2', s1', sbUpd, hSc])
                have hs2'_qp : s2' csQp = q' := by simp [s2', sbUpd]
                have hs2'_q : s2' csQ = q := by simp [s2', s1', sbUpd, hQ]
                rw [hs2'_qp, hs2'_q] at eq1
                have hstep_cost : 3 + (20 * seenC.length + 30 + (20 * hd.length + 30 +
                    (45 * (q'.length + q.length) + 80 + (45 * (bW'.length + bW.length) + 80 +
                      (2 * q'.length + 2 + (2 * bW'.length + 2 + (6 * tl.length + 4 + 1))))))) ≤
                    (seenC.length - tl.length) * (150 * (arg.length + 2)) := by
                  have hsub : seenC.length - tl.length = 2 * hd.length + 1 := by
                    rw [heqs, pairPacket_length]; omega
                  have h1 : 150 * (arg.length + 2) ≤ (seenC.length - tl.length) * (150 * (arg.length + 2)) := by
                    have hmul := Nat.mul_le_mul_right (150 * (arg.length + 2))
                      (show 1 ≤ seenC.length - tl.length by omega)
                    rwa [Nat.one_mul] at hmul
                  have hhd_sum : 2 * q'.length + bW'.length + 1 = hd.length := by
                    rw [heqh, pairPacket_length]
                  have hsc_sum : 2 * hd.length + tl.length + 1 = seenC.length := by
                    rw [heqs, pairPacket_length]
                  have htl_le : tl.length ≤ arg.length := by
                    rw [heqs, pairPacket_length] at harg; omega
                  have hhd_le' : hd.length ≤ arg.length := hhd_le
                  have hbW_le : bW.length ≤ arg.length + 2 := by subst hbW; simp
                  have hseen_le : seenC.length ≤ arg.length := harg
                  omega
                have advance_fn :
                    ∃ sNext, sNext csSeen = tl ∧ sNext csQ = q ∧ sNext csBW = bW ∧ sNext csOut = [] ∧
                      sNext csHd = [] ∧ sNext csTl = [] ∧ sNext csQp = [] ∧ sNext csBWp = [] ∧
                      sNext csTmp1 = [] ∧ sNext csTmp2 = [] ∧ sNext csScr = [] ∧ sNext csFlag = [] ∧
                      SB (sbSeq1 (sbClear 26 csQp) (sbSeq1 (sbClear 26 csBWp)
                        (sbSeq1 (sbMoveWord 26 csTl csSeen csScr) (sbRet (1 : Fin 2))))) s2' 1 sNext
                        (2 * q'.length + 2 + (2 * bW'.length + 2 + (6 * tl.length + 4 + 1))) := by
                  have c1 := sb_clear csQp s2'
                  let s3 := sbUpd s2' csQp []
                  have c2 := sb_clear csBWp s3
                  let s4 := sbUpd s3 csBWp []
                  have mv := sb_moveWord (k := 26) (src := csTl) (dst := csSeen) (scr := csScr)
                    (by decide) (by decide) (by decide) s4 (by simp [s4, s3, s2', s1', sbUpd])
                    (by simp [s4, s3, s2', s1', sbUpd, hSc])
                  let s5 := sbUpd (sbUpd s4 csTl []) csSeen (s4 csTl)
                  have hs3_bw : (s3 csBWp).length = bW'.length := by simp [s3, s2', sbUpd]
                  have hs4_tl : (s4 csTl).length = tl.length := by simp [s4, s3, s2', s1', sbUpd]
                  rw [hs2'_qp] at c1; rw [hs3_bw] at c2; rw [hs4_tl] at mv
                  refine ⟨s5, by simp [s5, s4, s3, s2', s1', sbUpd],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hQ],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hBW],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hO],
                    by simp [s5, s4, s3, s2', s1', sbUpd],
                    by simp [s5, s4, s3, s2', s1', sbUpd],
                    by simp [s5, s4, s3, s2', s1', sbUpd],
                    by simp [s5, s4, s3, s2', s1', sbUpd],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hT1],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hT2],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hSc],
                    by simp [s5, s4, s3, s2', s1', sbUpd, hFl],
                    sb_seq1 c1 (sb_seq1 c2 (sb_seq1 mv (sb_ret (1 : Fin 2) s5)))⟩
                by_cases hqq : q' = q
                · subst hqq
                  simp only [beq_self_eq_true, ↓reduceIte] at eq1
                  have eq2 := sb_eqWordsKeep (k := 26) (a := csBWp) (b := csBW) (tmp1 := csTmp1)
                    (tmp2 := csTmp2) (scr := csScr) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    s2' (by simp [s2', s1', sbUpd, hT1]) (by simp [s2', s1', sbUpd, hT2])
                    (by simp [s2', s1', sbUpd, hSc])
                  have hs2'_bwp : s2' csBWp = bW' := by simp [s2']
                  have hs2'_bw : s2' csBW = bW := by simp [s2', s1', sbUpd, hBW]
                  rw [hs2'_bwp, hs2'_bw] at eq2
                  by_cases hbb : bW' = bW
                  · subst hbb
                    simp only [beq_self_eq_true, ↓reduceIte] at eq2
                    obtain ⟨sNext, hSn', hQ', hBW', hO', hHd', hTl', hQp', hBWp', hT1', hT2', hSc', hFl', eAdv⟩ :=
                      advance_fn
                    have htl_arg : tl.length ≤ arg.length := by rw [heqs, pairPacket_length] at harg; omega
                    obtain ⟨sf, hsfO, hsfFl, erec⟩ := ih tl sNext hlt htl_arg hq hSn' hQ' hBW'
                      hO' hHd' hTl' hQp' hBWp' hT1' hT2' hSc' hFl'
                    have hchk : checkSeenQB q' b seenC = checkSeenQB q' b tl := by
                      rw [checkSeenQB_of_some hus]; simp [huh, hbW]
                    have heq_mul : (seenC.length - tl.length) * (150 * (arg.length + 2)) +
                        (tl.length + 1) * (150 * (arg.length + 2)) =
                        (seenC.length + 1) * (150 * (arg.length + 2)) := by
                      have htl_d : tl.length ≤ seenC.length := by rw [heqs, pairPacket_length]; omega
                      rw [← Nat.add_mul, show seenC.length - tl.length + (tl.length + 1) = seenC.length + 1 by omega]
                    refine ⟨sf, hsfO, by rw [hchk]; exact hsfFl, ?_⟩
                    exact sb_weaken (sb_loop_step (sb_weaken (sb_seq2_1 e0 (sb_seq2_0 e1
                      (sb_seq2_0 e2 (sb_seq2_0 eq1 (sb_seq2_0 eq2 eAdv))))) hstep_cost) erec)
                      (by omega)
                  · have hbbf : (bW' == bW) = false := beq_false_of_ne hbb
                    simp only [hbbf, Bool.false_eq_true, ↓reduceIte] at eq2
                    have ep := sb_push csFlag true s2'
                    have hs2f : s2' csFlag = [] := by simp [s2', s1', sbUpd, hFl]
                    rw [hs2f] at ep
                    have hchk : checkSeenQB q' b seenC = false := by
                      rw [checkSeenQB_of_some hus]
                      simp only [huh, beq_self_eq_true, ↓reduceIte]
                      have : (bW' == [b]) = false := by rwa [← hbW]
                      simp [this]
                    refine ⟨sbUpd s2' csFlag [true], by simp [s2', s1', sbUpd, hO], by simp [hchk], ?_⟩
                    refine sb_weaken (sb_loop_exit (sb_seq2_1 e0 (sb_seq2_0 e1 (sb_seq2_0 e2
                      (sb_seq2_0 eq1 (sb_seq2_1 eq2 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))))) ?_
                    have h1 : 1 ≤ seenC.length + 1 := by omega
                    have hm := Nat.mul_le_mul_right (150 * (arg.length + 2)) h1
                    rw [Nat.one_mul] at hm
                    have hhd_sum : 2 * q'.length + bW'.length + 1 = hd.length := by
                      rw [heqh, pairPacket_length]
                    have hbW_le : bW.length ≤ arg.length + 2 := by subst hbW; simp
                    omega
                · have hqqf : (q' == q) = false := beq_false_of_ne hqq
                  simp only [hqqf, Bool.false_eq_true, ↓reduceIte] at eq1
                  obtain ⟨sNext, hSn', hQ', hBW', hO', hHd', hTl', hQp', hBWp', hT1', hT2', hSc', hFl', eAdv⟩ :=
                    advance_fn
                  have htl_arg : tl.length ≤ arg.length := by rw [heqs, pairPacket_length] at harg; omega
                  obtain ⟨sf, hsfO, hsfFl, erec⟩ := ih tl sNext hlt htl_arg hq hSn' hQ' hBW'
                    hO' hHd' hTl' hQp' hBWp' hT1' hT2' hSc' hFl'
                  have hchk : checkSeenQB q b seenC = checkSeenQB q b tl := by
                    rw [checkSeenQB_of_some hus]; simp [huh, hqqf]
                  have heq_mul : (seenC.length - tl.length) * (150 * (arg.length + 2)) +
                      (tl.length + 1) * (150 * (arg.length + 2)) =
                      (seenC.length + 1) * (150 * (arg.length + 2)) := by
                    have htl_d : tl.length ≤ seenC.length := by rw [heqs, pairPacket_length]; omega
                    rw [← Nat.add_mul, show seenC.length - tl.length + (tl.length + 1) = seenC.length + 1 by omega]
                  have hstep2 : SB checkSeenStepSB sa 1 sNext
                      ((seenC.length - tl.length) * (150 * (arg.length + 2))) :=
                    sb_weaken (sb_seq2_1 e0 (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 eq1 eAdv))))
                      (by omega)
                  refine ⟨sf, hsfO, by rw [hchk]; exact hsfFl, ?_⟩
                  exact sb_weaken (sb_loop_step hstep2 erec) (by omega)

/-- Compiles `checkSeenQBFn` to a polynomial-time word oracle `BinaryMachine.Program`. -/
theorem compileCheckSeenQB :
    ∃ p c kB, IsWordOracleProg checkSeenQBFn p c kB 1 0 := by
  have hB : ∀ arg : Word, ∃ st',
      SB checkSeenQBSB (fun i : Fin 26 => if i.val = 12 then arg else [])
        (if (checkSeenQBFn arg).isSome then 0 else 1) st'
        (200 * (arg.length + 2) ^ 2) ∧
      (∀ w, checkSeenQBFn arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let st0 : SBState 26 := fun i => if i.val = 12 then arg else []
    have hlin : arg.length + 2 ≤ (arg.length + 2) ^ 2 := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ arg.length + 2 by omega) (show 1 ≤ 2 by omega)
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := csArg) (rU := csQB)
      (rV := csSeen) (rScr := csScr) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu : unpackPairProof arg with
    | none =>
        rw [show st0 csArg = arg from rfl, hu] at e1
        refine ⟨s1, ?_, fun w hw => by simp [checkSeenQBFn, hu] at hw⟩
        simpa [checkSeenQBSB, checkSeenQBFn, hu] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by omega)
    | some pr =>
        rcases pr with ⟨qb, seenQB⟩
        have heqa := unpackPairProof_eq_pair' hu
        have hqb_le : qb.length + seenQB.length ≤ arg.length := by rw [heqa, pairPacket_length]; omega
        rw [show st0 csArg = arg from rfl, hu] at e1
        rw [h1s qb seenQB hu] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 csArg []) csQB qb) csSeen seenQB
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := csQB) (rU := csQ)
          (rV := csBW) (rScr := csScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s1' (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0])
          (by simp [s1', sbUpd, st0])
        rw [show s1' csQB = qb by simp [s1', sbUpd]] at e2 h2s
        cases huq : unpackPairProof qb with
        | none =>
            rw [huq] at e2
            refine ⟨s2, ?_, fun w hw => by simp [checkSeenQBFn, hu, huq] at hw⟩
            simpa [checkSeenQBSB, checkSeenQBFn, hu, huq] using
              sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2))) (by
                have h20a : 20 * (st0 csArg).length + 30 + (20 * (s1' csQB).length + 30 + 1) ≤
                    200 * (arg.length + 2) ^ 2 := by
                  change 20 * arg.length + 30 + (20 * qb.length + 30 + 1) ≤ _
                  omega
                exact h20a)
        | some prq =>
            rcases prq with ⟨q, bW⟩
            have heqq := unpackPairProof_eq_pair' huq
            have hq_le : q.length ≤ arg.length := by rw [heqq, pairPacket_length] at hqb_le; omega
            rw [huq] at e2
            rw [h2s q bW huq] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' csQB []) csQ q) csBW bW
            have esT := sb_eqSingleton csBW true s2'
            have hs2_bw : s2' csBW = bW := by simp [s2']
            rw [hs2_bw] at esT
            have runB : ∀ (b : Bool) (hbW : bW = [b]), ∃ st',
                SB (sbSeq1 (.loop checkSeenStepSB) (sbIfPop csFlag (sbRet 0) (sbRet 1) (sbRet 1)))
                  s2' (if checkSeenQB q b seenQB then 0 else 1) st'
                  ((seenQB.length + 1) * (150 * (arg.length + 2)) + 2) ∧
                st' csOut = [] := fun b hbW => by
              obtain ⟨sf, hsfO, hsfFl, eloop⟩ := checkSeen_loop_spec arg q bW b hbW
                seenQB.length seenQB s2' le_rfl (by omega) hq_le
                (by simp [s2', s1', sbUpd]) (by simp [s2', s1', sbUpd])
                hs2_bw (by simp [s2', s1', sbUpd, st0])
                (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
                (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
                (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
                (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              · by_cases hchk : checkSeenQB q b seenQB = true
                · simp only [hchk, ↓reduceIte] at hsfFl ⊢
                  exact ⟨sf, sb_seq1 eloop (sb_ifPop_empty hsfFl (sb_ret (0 : Fin 2) sf)), hsfO⟩
                · have hchkf : checkSeenQB q b seenQB = false := Bool.eq_false_iff.mpr hchk
                  simp only [hchkf, Bool.false_eq_true, ↓reduceIte] at hsfFl ⊢
                  have epop := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbRet (1 : Fin 2))
                    hsfFl (sb_ret (1 : Fin 2) (sbUpd sf csFlag []))
                  exact ⟨sbUpd sf csFlag [], sb_seq1 eloop epop, by simp [sbUpd, hsfO]⟩
            by_cases hbT : bW = [true]
            · obtain ⟨st', eRun, hO⟩ := runB true hbT
              simp only [hbT, beq_self_eq_true, ↓reduceIte] at esT
              refine ⟨st', ?_, fun w hw => by
                simp only [checkSeenQBFn, hu, huq, hbT, beq_self_eq_true, ↓reduceIte] at hw
                split_ifs at hw; cases hw; exact hO⟩
              have hcost : 20 * (st0 csArg).length + 30 + (20 * (s1' csQB).length + 30 +
                  (5 + ((seenQB.length + 1) * (150 * (arg.length + 2)) + 2))) ≤
                  200 * (arg.length + 2) ^ 2 := by
                have l0 : (st0 csArg).length = arg.length := rfl
                have l1 : (s1' csQB).length = qb.length := by simp [s1', sbUpd]
                have hm1 : seenQB.length + 1 ≤ arg.length + 2 := by omega
                have h150 : (seenQB.length + 1) * (150 * (arg.length + 2)) ≤ 150 * (arg.length + 2) ^ 2 := by
                  have hm := Nat.mul_le_mul_right (150 * (arg.length + 2)) hm1
                  calc (seenQB.length + 1) * (150 * (arg.length + 2))
                      ≤ (arg.length + 2) * (150 * (arg.length + 2)) := hm
                    _ = 150 * (arg.length + 2) ^ 2 := by ring
                rw [l0, l1]; omega
              simpa [checkSeenQBSB, checkSeenQBFn, hu, huq, hbT] using
                sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 esT eRun))) hcost
            · have hbTf : (bW == [true]) = false := beq_false_of_ne hbT
              simp only [hbTf, Bool.false_eq_true, ↓reduceIte] at esT
              have esF := sb_eqSingleton csBW false s2'
              rw [hs2_bw] at esF
              by_cases hbF : bW = [false]
              · obtain ⟨st', eRun, hO⟩ := runB false hbF
                simp only [hbF, beq_self_eq_true, ↓reduceIte] at esF
                refine ⟨st', ?_, fun w hw => by
                  simp only [checkSeenQBFn, hu, huq, ↓reduceIte, hbF, beq_self_eq_true] at hw
                  split_ifs at hw <;> cases hw <;> exact hO⟩
                have hcost : 20 * (st0 csArg).length + 30 + (20 * (s1' csQB).length + 30 +
                    (5 + (5 + ((seenQB.length + 1) * (150 * (arg.length + 2)) + 2)))) ≤
                    200 * (arg.length + 2) ^ 2 := by
                  have l0 : (st0 csArg).length = arg.length := rfl
                  have l1 : (s1' csQB).length = qb.length := by simp [s1', sbUpd]
                  have hm1 : seenQB.length + 1 ≤ arg.length + 2 := by omega
                  have h150 : (seenQB.length + 1) * (150 * (arg.length + 2)) ≤ 150 * (arg.length + 2) ^ 2 := by
                    have hm := Nat.mul_le_mul_right (150 * (arg.length + 2)) hm1
                    calc (seenQB.length + 1) * (150 * (arg.length + 2))
                        ≤ (arg.length + 2) * (150 * (arg.length + 2)) := hm
                      _ = 150 * (arg.length + 2) ^ 2 := by ring
                  rw [l0, l1]; omega
                simpa [checkSeenQBSB, checkSeenQBFn, hu, huq, hbTf, hbF] using
                  sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 esT (sb_seq2_0 esF eRun)))) hcost
              · have hbFf : (bW == [false]) = false := beq_false_of_ne hbF
                simp only [hbFf, Bool.false_eq_true, ↓reduceIte] at esF
                refine ⟨s2', ?_, fun w hw => by simp [checkSeenQBFn, hu, huq, hbTf, hbFf] at hw⟩
                have hcost : 20 * (st0 csArg).length + 30 + (20 * (s1' csQB).length + 30 + (5 + (5 + 1))) ≤
                    200 * (arg.length + 2) ^ 2 := by
                  have l0 : (st0 csArg).length = arg.length := rfl
                  have l1 : (s1' csQB).length = qb.length := by simp [s1', sbUpd]
                  rw [l0, l1]; omega
                simpa [checkSeenQBSB, checkSeenQBFn, hu, huq, hbTf, hbFf] using
                  sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 esT (sb_seq2_1 esF (sb_ret (1 : Fin 2) s2')))))
                    hcost
  obtain ⟨p, c, kB, hspec⟩ := compileWordFn 11 checkSeenQBFn checkSeenQBSB 200 2 1 0 hB (fun arg w hw => by
    simp only [checkSeenQBFn] at hw
    cases hu : unpackPairProof arg with
    | none => simp [hu] at hw
    | some pr =>
        rcases pr with ⟨qb, s⟩
        cases huq : unpackPairProof qb with
        | none => simp [hu, huq] at hw
        | some prq =>
            rcases prq with ⟨q, bW⟩
            simp only [hu, huq] at hw
            split_ifs at hw <;> cases hw <;> simp)
  exact ⟨p, c, kB, hspec⟩

/-- Partial word function backing `bmBuildQuery` for `M` on `pairPacket pkt ansFwd`. -/
def buildQueryFn (M : ClockedOracleMachine) (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (pkt, ansFwd) =>
      some (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd)
  | none => none

private abbrev bqArg12 : Fin 23 := ⟨12, by omega⟩
private abbrev bqOut13 : Fin 23 := ⟨13, by omega⟩
private abbrev bqQry14 : Fin 23 := ⟨14, by omega⟩
private abbrev bqTmp15 : Fin 23 := ⟨15, by omega⟩
private abbrev bqTmp16 : Fin 23 := ⟨16, by omega⟩
private abbrev bqScr20 : Fin 23 := ⟨20, by omega⟩

private def buildQuerySB (M : ClockedOracleMachine) : StackBlock 23 2 :=
  sbSeq2 (sbUnpackPairTotal 23 bqArg12 bqTmp15 bqTmp16 bqScr20)
    (sbSeq1 (sbMoveWord 23 bqTmp15 bqArg12 bqScr20)
      (sbSeq1 (sbRevInto 23 bqTmp16 bqOut13)
        (sbSeq1 (sbBuildQuery M 0)
          (sbSeq1 (sbClear 23 bqArg12)
            (sbSeq1 (sbClear 23 bqOut13)
              (sbSeq1 (sbMoveWord 23 bqQry14 bqOut13 bqScr20) (sbRet 0)))))))
    (sbRet 1)

/-- Compiles `buildQueryFn M` to a polynomial-time word oracle `BinaryMachine.Program`. -/
theorem compileBuildQuery (M : ClockedOracleMachine) :
    ∃ p c kB, IsWordOracleProg (buildQueryFn M) p c kB M.cL M.kL := by
  obtain ⟨CBQ, DBQ, hBQ⟩ := sb_buildQuery M 0
  let Dtot := max DBQ (max M.kL 1)
  let Ctot := CBQ + 40 * M.cL + 100
  have hB : ∀ arg : Word, ∃ st',
      SB (buildQuerySB M) (fun i : Fin 23 => if i.val = 12 then arg else [])
        (if (buildQueryFn M arg).isSome then 0 else 1) st'
        (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, buildQueryFn M arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let m := arg.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_D : m ≤ m ^ Dtot := by
      simpa using Nat.pow_le_pow_right hm1 (le_trans (le_max_right M.kL 1) (le_max_right DBQ _))
    have h1_D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm1
    let st0 : SBState 23 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 23) (pkt := bqArg12) (rU := bqTmp15)
      (rV := bqTmp16) (rScr := bqScr20) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu : unpackPairProof arg with
    | none =>
        rw [show st0 bqArg12 = arg from rfl, hu] at e1
        refine ⟨s1, ?_, fun w hw => by simp [buildQueryFn, hu] at hw⟩
        have h20 : 20 * arg.length + 30 + 1 ≤ Ctot * m ^ Dtot := by
          have h1 : 20 * m ≤ Ctot * m ^ Dtot :=
            Nat.mul_le_mul (by dsimp [Ctot]; omega) hm_D
          dsimp only [m] at h1 ⊢; omega
        simpa [buildQuerySB, buildQueryFn, hu, st0] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) h20
    | some pr =>
        rcases pr with ⟨pkt, ansFwd⟩
        have heq := unpackPairProof_eq_pair' hu
        have hlen : pkt.length + ansFwd.length ≤ arg.length := by rw [heq, pairPacket_length]; omega
        rw [show st0 bqArg12 = arg from rfl, hu] at e1
        rw [h1s pkt ansFwd hu] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 bqArg12 []) bqTmp15 pkt) bqTmp16 ansFwd
        have em1 := sb_moveWord (k := 23) (src := bqTmp15) (dst := bqArg12) (scr := bqScr20)
          (by decide) (by decide) (by decide) s1' (by simp [s1', sbUpd, st0])
          (by simp [s1', sbUpd, st0])
        rw [show s1' bqTmp15 = pkt by simp [s1', sbUpd]] at em1
        let s2 := sbUpd (sbUpd s1' bqTmp15 []) bqArg12 pkt
        have erev := sb_revInto (k := 23) (src := bqTmp16) (dst := bqOut13) (by decide) s2
        rw [show s2 bqTmp16 = ansFwd by simp [s2, s1', sbUpd],
          show s2 bqOut13 = [] by simp [s2, s1', sbUpd, st0], List.append_nil] at erev
        let s3 := sbUpd (sbUpd s2 bqTmp16 []) bqOut13 ansFwd.reverse
        have hs3_eq : s3 = fun r : Fin 23 =>
            if r = bqOut13 then ansFwd.reverse else if r = bqArg12 then pkt else [] := by
          funext r
          by_cases h1 : r = bqOut13; · subst h1; simp [s3]
          by_cases h2 : r = bqTmp16; · subst h2; simp [s3, sbUpd, h1]
          by_cases h3 : r = bqArg12; · subst h3; simp [s3, s2, sbUpd, h1, h2]
          by_cases h4 : r = bqTmp15; · subst h4; simp [s3, s2, sbUpd, h1, h2, h3]
          simp only [s3, s2, s1', sbUpd_ne _ h1, sbUpd_ne _ h2, sbUpd_ne _ h3, sbUpd_ne _ h4]
          simp [st0, h1, h3, show r.val ≠ 12 from fun h12 => h3 (Fin.ext h12)]
        have ebq := hBQ s3 ansFwd (by rw [hs3_eq]; simp [bqOut13])
          (fun r hr => by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff,
            show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
          (by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff])
        have hs3_pkt : s3 ⟨12, by omega⟩ = pkt := by rw [hs3_eq]; simp [bqOut13, bqArg12, Fin.ext_iff]
        rw [hs3_pkt] at ebq
        let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansFwd
        let s4 := sbUpd s3 bqQry14 q
        have ec1 := sb_clear bqArg12 s4
        let s5 := sbUpd s4 bqArg12 []
        have ec2 := sb_clear bqOut13 s5
        let s6 := sbUpd s5 bqOut13 []
        have em2 := sb_moveWord (k := 23) (src := bqQry14) (dst := bqOut13) (scr := bqScr20)
          (by decide) (by decide) (by decide) s6 (by simp [s6])
          (by simp [s6, s5, s4, s3, s2, s1', sbUpd, st0])
        let s7 := sbUpd (sbUpd s6 bqQry14 []) bqOut13 (s6 bqQry14)
        have hs4_12 : (s4 bqArg12).length = pkt.length := by simp [s4, hs3_pkt]
        have hs5_13 : (s5 bqOut13).length = ansFwd.length := by
          simp [s5, s4, s3, sbUpd]
        have hs6_14 : (s6 bqQry14).length = q.length := by simp [s6, s5, s4, sbUpd]
        rw [hs4_12] at ec1; rw [hs5_13] at ec2; rw [hs6_14] at em2
        have hq_len : q.length ≤ M.maxQueryLen pkt := UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _
        have hmax_bd : M.maxQueryLen pkt ≤ M.cL * m ^ Dtot := by
          have hp : pkt.length + 1 ≤ m := by dsimp [m]; omega
          exact Nat.mul_le_mul_left M.cL (le_trans (Nat.pow_le_pow_left hp M.kL)
            (Nat.pow_le_pow_right hm1 (le_trans (le_max_left M.kL 1) (le_max_right DBQ _))))
        have hcbq_bd : CBQ * (pkt.length + ansFwd.length + 2) ^ DBQ ≤ CBQ * m ^ Dtot := by
          have hp : pkt.length + ansFwd.length + 2 ≤ m := by dsimp [m]; omega
          exact Nat.mul_le_mul_left CBQ (le_trans (Nat.pow_le_pow_left hp DBQ)
            (Nat.pow_le_pow_right hm1 (le_max_left _ _)))
        have hcost : 20 * arg.length + 30 + (6 * pkt.length + 4 + (3 * ansFwd.length + 2 +
            (CBQ * (pkt.length + ansFwd.length + 2) ^ DBQ + (2 * pkt.length + 2 +
              (2 * ansFwd.length + 2 + (6 * q.length + 4 + 1)))))) ≤ Ctot * m ^ Dtot := by
          have hC : Ctot * m ^ Dtot = CBQ * m ^ Dtot + 40 * M.cL * m ^ Dtot + 100 * m ^ Dtot := by
            dsimp [Ctot]; ring
          have hm_arg : arg.length ≤ m ^ Dtot := le_trans (by dsimp [m]; omega) hm_D
          have h40q : 6 * q.length ≤ 40 * M.cL * m ^ Dtot := by
            calc 6 * q.length ≤ 6 * (M.cL * m ^ Dtot) := Nat.mul_le_mul_left 6 (le_trans hq_len hmax_bd)
              _ ≤ 40 * (M.cL * m ^ Dtot) := Nat.mul_le_mul_right _ (by omega)
              _ = 40 * M.cL * m ^ Dtot := by ring
          rw [hC]; omega
        refine ⟨s7, ?_, ?_⟩
        · simpa [buildQuerySB, buildQueryFn, hu, q, ClockedOracleMachine.maxQueryLen] using
            sb_weaken (sb_seq2_0 e1 (sb_seq1 em1 (sb_seq1 erev (sb_seq1 ebq
              (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 em2 (sb_ret (0 : Fin 2) s7))))))))
              (by simpa [m, st0] using hcost)
        · intro w hw
          simp only [buildQueryFn, hu, Option.some.injEq] at hw
          subst hw
          change s7 bqOut13 = q
          simp [s7, s6, s5, s4, sbUpd, q, ClockedOracleMachine.maxQueryLen]
  exact compileWordFn 8 (buildQueryFn M) (buildQuerySB M) Ctot Dtot M.cL M.kL hB (fun arg w hw => by
    cases hu : unpackPairProof arg with
    | none => simp [buildQueryFn, hu] at hw
    | some pr =>
        rcases pr with ⟨pkt, ansFwd⟩
        simp only [buildQueryFn, hu, Option.some.injEq] at hw
        subst hw
        have heq := unpackPairProof_eq_pair' hu
        have hlen : pkt.length + 1 ≤ arg.length + 1 := by rw [heq, pairPacket_length]; omega
        exact le_trans (UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _)
          (Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_left hlen M.kL)))

/-- Decodes a fixed-depth `encTowerS` list of `m` words from a word `w`. -/
def decTowerS : Nat → Word → Option (List Word)
  | 0, w => if w == [] then some [] else none
  | m + 1, w =>
      match unpackPairProof w with
      | some (hd, tl) => (decTowerS m tl).map (hd :: ·)
      | none => none

/-- Decoding `encTowerS ws` at depth `ws.length` recovers `some ws`. -/
theorem decTowerS_encTowerS : ∀ ws : List Word, decTowerS ws.length (encTowerS ws) = some ws
  | [] => rfl
  | w :: ws => by simp [decTowerS, encTowerS, unpackPairProof_pairProof, decTowerS_encTowerS ws]

/-- Successful `decTowerS m w = some ws` ensures `ws.length = m`. -/
theorem decTowerS_length : ∀ {m : Nat} {w : Word} {ws : List Word},
    decTowerS m w = some ws → ws.length = m
  | 0, w, ws, h => by simp only [decTowerS] at h; split_ifs at h; cases h; rfl
  | m + 1, w, ws, h => by
      simp only [decTowerS] at h
      cases hu : unpackPairProof w with
      | none => simp [hu] at h
      | some pr =>
          rcases pr with ⟨hd, tl⟩
          simp only [hu, Option.map_eq_some_iff] at h
          rcases h with ⟨tlWs, htl, rfl⟩
          simp [decTowerS_length htl]

/-- Partial word check deciding `(decTowerS m arg).isSome`: returns `some []` iff valid. -/
def isTowerSFn (m : Nat) (arg : Word) : Option Word :=
  if (decTowerS m arg).isSome then some [] else none

private abbrev itArg : Fin 20 := ⟨12, by omega⟩
private abbrev itHd  : Fin 20 := ⟨14, by omega⟩
private abbrev itTl  : Fin 20 := ⟨15, by omega⟩
private abbrev itScr : Fin 20 := ⟨16, by omega⟩
private abbrev itIdx : Fin 20 := ⟨17, by omega⟩
private abbrev itTmp : Fin 20 := ⟨18, by omega⟩
private abbrev itCall : Fin 20 := ⟨19, by omega⟩

/-- Compiles `isTowerSFn m` to a polynomial-time word oracle `BinaryMachine.Program`. -/
theorem compileIsTowerS (m : Nat) :
    ∃ p c kB, IsWordOracleProg (isTowerSFn m) p c kB 1 0 := by
  induction m with
  | zero =>
      let B0 : StackBlock 20 2 := sbSeq2 (sbIsNil 20 itArg) (sbRet 0) (sbRet 1)
      have hB0 : ∀ arg : Word, ∃ st',
          SB B0 (fun i : Fin 20 => if i.val = 12 then arg else [])
            (if (isTowerSFn 0 arg).isSome then 0 else 1) st' (10 * (arg.length + 2) ^ 1) ∧
          (∀ w, isTowerSFn 0 arg = some w → st' ⟨13, by omega⟩ = w) := fun arg => by
        let st0 : SBState 20 := fun i => if i.val = 12 then arg else []
        have e := sb_isNil itArg st0
        by_cases hnil : arg = []
        · subst hnil
          refine ⟨st0, ?_, fun w hw => by simp [isTowerSFn, decTowerS] at hw; subst hw; rfl⟩
          simpa [B0, isTowerSFn, decTowerS, st0] using sb_weaken (sb_seq2_0 e (sb_ret 0 st0)) (by omega)
        · have hne : (st0 itArg == []) = false := by simp [st0, hnil]
          rw [hne] at e
          refine ⟨st0, ?_, fun w hw => by simp [isTowerSFn, decTowerS, hnil] at hw⟩
          simpa [B0, isTowerSFn, decTowerS, hnil, st0] using sb_weaken (sb_seq2_1 e (sb_ret 1 st0)) (by omega)
      exact compileWordFn 5 (isTowerSFn 0) B0 10 1 1 0 hB0 (fun arg w hw => by
        simp only [isTowerSFn] at hw; split_ifs at hw; cases hw; simp)
  | succ m ih =>
      obtain ⟨pSub, cSub, kSub, hSub⟩ := ih
      let callSub := sbCallWordFn 8 pSub cSub kSub itTl itArg itIdx itTmp itCall itScr
      let B : StackBlock 20 2 :=
        sbSeq2 (sbUnpackPairTotal 20 itArg itHd itTl itScr)
          (sbSeq1 (sbClear 20 itHd)
            (sbSeq2 callSub
              (sbSeq1 (sbClear 20 itTl) (sbRet 0))
              (sbSeq1 (sbClear 20 itTl) (sbRet 1))))
          (sbRet 1)
      obtain ⟨C, D, hCall⟩ := sb_callWordFn 8 (isTowerSFn m) pSub cSub kSub 1 0 hSub
        (rArg := itTl) (rOut := itArg) (rIdx := itIdx) (rTmp := itTmp) (rCall := itCall) (rScr := itScr)
        (by decide) (by decide) (by decide) (by decide)
      let Dtot := max D 1
      let Ctot := C + 50
      have hB : ∀ arg : Word, ∃ st',
          SB B (fun i : Fin 20 => if i.val = 12 then arg else [])
            (if (isTowerSFn (m + 1) arg).isSome then 0 else 1) st' (Ctot * (arg.length + 2) ^ Dtot) ∧
          (∀ w, isTowerSFn (m + 1) arg = some w → st' ⟨13, by omega⟩ = w) := fun arg => by
        let M := arg.length + 2
        have hM1 : 1 ≤ M := by dsimp [M]; omega
        have hM_D : m ^ 0 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
        have hM_lin : M ≤ M ^ Dtot := by simpa using Nat.pow_le_pow_right hM1 (le_max_right D 1)
        let st0 : SBState 20 := fun i => if i.val = 12 then arg else []
        obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 20) (pkt := itArg) (rU := itHd)
          (rV := itTl) (rScr := itScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) st0 rfl rfl rfl
        change SB _ st0 _ s1 _ at e1
        cases hu : unpackPairProof arg with
        | none =>
            rw [show st0 itArg = arg from rfl, hu] at e1
            refine ⟨s1, ?_, fun w hw => by simp [isTowerSFn, decTowerS, hu] at hw⟩
            have hc : 20 * arg.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
              have h1 : 20 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hM_lin
              dsimp only [M] at h1 ⊢; omega
            simpa [B, isTowerSFn, decTowerS, hu, st0] using
              sb_weaken (sb_seq2_1 e1 (sb_ret 1 s1)) hc
        | some pr =>
            rcases pr with ⟨hd, tl⟩
            have heq := unpackPairProof_eq_pair' hu
            have hlen : 2 * hd.length + tl.length + 1 = arg.length := by rw [heq, pairPacket_length]
            rw [show st0 itArg = arg from rfl, hu] at e1
            rw [h1s hd tl hu] at e1
            let s1' := sbUpd (sbUpd (sbUpd st0 itArg []) itHd hd) itTl tl
            have ec := sb_clear itHd s1'
            rw [show s1' itHd = hd by simp [s1', sbUpd]] at ec
            let s2 := sbUpd s1' itHd []
            have ecall := hCall s2 (fun r hr => by
                simp [s2, s1', st0, sbUpd, itArg, itHd, itTl, Fin.ext_iff,
                  show r.val ≠ 12 by omega, show r.val ≠ 14 by omega, show r.val ≠ 15 by omega])
              (by simp [s2, s1', sbUpd, st0]) (by simp [s2, s1', sbUpd, st0])
              (by simp [s2, s1', sbUpd, st0]) (by simp [s2, s1', sbUpd, st0])
              (by simp [s2, s1', sbUpd, st0])
            have hs2_tl : s2 itTl = tl := by simp [s2, s1', sbUpd]
            rw [hs2_tl] at ecall
            have hC_bd : C * (tl.length + 2) ^ D ≤ C * M ^ Dtot := by
              have hp : tl.length + 2 ≤ M := by dsimp [M]; omega
              exact Nat.mul_le_mul_left C (le_trans (Nat.pow_le_pow_left hp D)
                (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
            have hcost : 20 * arg.length + 30 + (2 * hd.length + 2 +
                (C * (tl.length + 2) ^ D + (2 * tl.length + 2 + 1))) ≤ Ctot * M ^ Dtot := by
              have hC : Ctot * M ^ Dtot = C * M ^ Dtot + 50 * M ^ Dtot := by dsimp [Ctot]; ring
              have ha_M : arg.length ≤ M ^ Dtot := le_trans (by dsimp [M]; omega) hM_lin
              rw [hC]; omega
            cases hsub_r : decTowerS m tl with
            | none =>
                have hfn : isTowerSFn m tl = none := by simp [isTowerSFn, hsub_r]
                rw [hfn] at ecall
                have ec2 := sb_clear itTl s2
                rw [hs2_tl] at ec2
                refine ⟨sbUpd s2 itTl [], ?_, fun w hw => by simp [isTowerSFn, decTowerS, hu, hsub_r] at hw⟩
                simpa [B, isTowerSFn, decTowerS, hu, hsub_r, st0] using
                  sb_weaken (sb_seq2_0 e1 (sb_seq1 ec (sb_seq2_1 ecall (sb_seq1 ec2 (sb_ret 1 _)))))
                    (by simpa [M] using hcost)
            | some ws =>
                have hfn : isTowerSFn m tl = some [] := by simp [isTowerSFn, hsub_r]
                rw [hfn] at ecall
                have ec2 := sb_clear itTl (sbUpd s2 itArg [])
                have hs3_tl : (sbUpd s2 itArg [] itTl).length = tl.length := by simp [s2, s1', sbUpd]
                rw [hs3_tl] at ec2
                refine ⟨sbUpd (sbUpd s2 itArg []) itTl [], ?_, fun w hw => by
                  simp [isTowerSFn, decTowerS, hu, hsub_r] at hw; subst hw
                  change sbUpd (sbUpd s2 itArg []) itTl [] ⟨13, by omega⟩ = []
                  simp [s2, s1', sbUpd, st0, itArg, itTl, itHd, Fin.ext_iff]⟩
                have hs2_arg : sbUpd s2 itArg [] = s2 := by
                  funext r; by_cases hr : r = itArg <;> simp [s2, s1', sbUpd, st0, hr]
                simpa [B, isTowerSFn, decTowerS, hu, hsub_r, st0] using
                  sb_weaken (sb_seq2_0 e1 (sb_seq1 ec (sb_seq2_0 ecall (sb_seq1 ec2 (sb_ret 0 _)))))
                    (by simpa [M, hs2_arg] using hcost)
      exact compileWordFn 5 (isTowerSFn (m + 1)) B Ctot Dtot 1 0 hB (fun arg w hw => by
        simp only [isTowerSFn] at hw; split_ifs at hw; cases hw; simp)

end BaseHelpers

/-! ## Section 2: `extractNegTrees` and `extractTreeS` Word Compilers -/

section ExtractTreeSCompiler

/-- Decoding via `decTowerS m w = some ws` ensures `encTowerS ws = w`. -/
theorem encTowerS_decTowerS : ∀ {m : Nat} {w : Word} {ws : List Word},
    decTowerS m w = some ws → encTowerS ws = w
  | 0, w, ws, h => by
      simp only [decTowerS] at h; split_ifs at h with hnil
      cases h; simp only [beq_iff_eq] at hnil; exact hnil.symm
  | m + 1, w, ws, h => by
      simp only [decTowerS] at h
      cases hu : unpackPairProof w with
      | none => simp [hu] at h
      | some pr =>
          rcases pr with ⟨hd, tl⟩
          simp only [hu, Option.map_eq_some_iff] at h
          rcases h with ⟨tlWs, htl, rfl⟩
          rw [encTowerS, encTowerS_decTowerS htl, ← unpackPairProof_eq_pair' hu]

/-- Guarantees that `subFn (pairPacket d (pairPacket c t)) = some w` satisfies `|w| ≤ |d| + |t|`. -/
def SubResBounded (subFn : Word → Option Word) : Prop :=
  ∀ d c t w, subFn (pairPacket d (pairPacket c t)) = some w → w.length ≤ d.length + t.length

/-- Word-level loop backing `extractNegTrees subExtract`. -/
def extractNegWordLoop (subFn : Word → Option Word) : Word → Word → Word → Option Word
  | dRestEnc, payC, negT =>
      if hP : (unpackPairProof payC).isSome then
        let prP := (unpackPairProof payC).get hP
        have _hlt : prP.2.length < payC.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hP, rfl⟩)
          change payC = pairPacket prP.1 prP.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof negT with
        | some (nt, negT') =>
            match subFn (pairPacket dRestEnc (pairPacket prP.1 nt)) with
            | none => none
            | some nextRestEnc => extractNegWordLoop subFn nextRestEnc prP.2 negT'
        | none => none
      else
        if payC == [] && negT == [] then some dRestEnc else none
termination_by _ payC _ => payC.length

/-- Equivalence between `extractNegWordLoop` and `extractNegTrees` when `subFn` refines `subExtract`. -/
theorem extractNegWordLoop_eq
    (m : Nat)
    (subFn : Word → Option Word)
    (subExtract : List Word → Word → Word → Option (List Word))
    (hspec : ∀ d c t, d.length = m → subFn (pairPacket (encTowerS d) (pairPacket c t)) =
      (subExtract d c t).map encTowerS)
    (hlen_pres : ∀ d c t res, subExtract d c t = some res → res.length = d.length) :
    ∀ (payC negT : Word) (dRest : List Word), dRest.length = m →
      extractNegWordLoop subFn (encTowerS dRest) payC negT =
        (extractNegTrees subExtract payC negT dRest).map encTowerS := by
  intro payC
  suffices h : ∀ n payC negT dRest, payC.length ≤ n → dRest.length = m →
      extractNegWordLoop subFn (encTowerS dRest) payC negT =
        (extractNegTrees subExtract payC negT dRest).map encTowerS from
    fun negT dRest hd => h payC.length payC negT dRest le_rfl hd
  intro n
  induction n with
  | zero =>
      intro payC negT dRest hlen _
      have hnil : payC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractNegWordLoop, extractNegTrees]
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
      split_ifs <;> rfl
  | succ n ih =>
      intro payC negT dRest hlen hd
      rw [extractNegWordLoop, extractNegTrees]
      by_cases hP : (unpackPairProof payC).isSome
      · simp only [hP, ↓reduceDIte]
        obtain ⟨⟨hdP, tlP⟩, hP_some⟩ := Option.isSome_iff_exists.mp hP
        have hP_get : (unpackPairProof payC).get hP = (hdP, tlP) :=
          (Option.eq_some_iff_get_eq.mp hP_some).2
        have hP_eq := unpackPairProof_eq_pair' hP_some
        rw [hP_get]; dsimp only
        have htl : tlP.length ≤ n := by rw [hP_eq, pairPacket_length] at hlen; omega
        cases hN : unpackPairProof negT with
        | none => simp
        | some prN =>
            rcases prN with ⟨nt, negT'⟩
            simp only
            rw [hspec dRest hdP nt hd]
            cases hsub : subExtract dRest hdP nt with
            | none => simp
            | some nextRest =>
                simp only [Option.map_some]
                exact ih tlP negT' nextRest htl ((hlen_pres _ _ _ _ hsub).trans hd)
      · simp only [hP, Bool.false_eq_true, ↓reduceDIte]
        split_ifs <;> rfl

/-- Output length bound for `extractNegWordLoop` under `SubResBounded subFn`. -/
theorem extractNegWordLoop_len_le
    {subFn : Word → Option Word} (hBd : SubResBounded subFn) :
    ∀ (payC negT dRestEnc w : Word),
      extractNegWordLoop subFn dRestEnc payC negT = some w →
      w.length ≤ dRestEnc.length + negT.length := by
  intro payC
  suffices h : ∀ n payC negT dRestEnc w, payC.length ≤ n →
      extractNegWordLoop subFn dRestEnc payC negT = some w →
      w.length ≤ dRestEnc.length + negT.length from
    fun negT dRestEnc w hw => h payC.length payC negT dRestEnc w le_rfl hw
  intro n
  induction n with
  | zero =>
      intro payC negT dRestEnc w hlen hw
      have hnil : payC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractNegWordLoop] at hw
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hw
      split_ifs at hw; cases hw; omega
  | succ n ih =>
      intro payC negT dRestEnc w hlen hw
      rw [extractNegWordLoop] at hw
      by_cases hP : (unpackPairProof payC).isSome
      · simp only [hP, ↓reduceDIte] at hw
        obtain ⟨⟨hdP, tlP⟩, hP_some⟩ := Option.isSome_iff_exists.mp hP
        have hP_get : (unpackPairProof payC).get hP = (hdP, tlP) :=
          (Option.eq_some_iff_get_eq.mp hP_some).2
        have hP_eq := unpackPairProof_eq_pair' hP_some
        rw [hP_get] at hw; dsimp only at hw
        have htl : tlP.length ≤ n := by rw [hP_eq, pairPacket_length] at hlen; omega
        cases hN : unpackPairProof negT with
        | none => simp [hN] at hw
        | some prN =>
            rcases prN with ⟨nt, negT'⟩
            have hN_eq := unpackPairProof_eq_pair' hN
            simp only [hN] at hw
            cases hs : subFn (pairPacket dRestEnc (pairPacket hdP nt)) with
            | none => simp [hs] at hw
            | some nextRest =>
                simp only [hs] at hw
                have hbd1 := hBd dRestEnc hdP nt nextRest hs
                have hbd2 := ih tlP negT' nextRest w htl hw
                rw [hN_eq, pairPacket_length]
                omega
      · simp only [hP, Bool.false_eq_true, ↓reduceDIte] at hw
        split_ifs at hw; cases hw; omega

/-- Word-level partial function computing `extractNegWordLoop` on
`pairPacket dRestEnc (pairPacket payC negT)`. -/
def extractNegFn (subFn : Word → Option Word) (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (dRestEnc, pn) =>
      match unpackPairProof pn with
      | some (payC, negT) => extractNegWordLoop subFn dRestEnc payC negT
      | none => none
  | none => none

private abbrev enArg    : Fin 29 := ⟨12, by omega⟩
private abbrev enOut    : Fin 29 := ⟨13, by omega⟩
private abbrev enD      : Fin 29 := ⟨14, by omega⟩
private abbrev enPN     : Fin 29 := ⟨15, by omega⟩
private abbrev enPay    : Fin 29 := ⟨16, by omega⟩
private abbrev enNeg    : Fin 29 := ⟨17, by omega⟩
private abbrev enHdP    : Fin 29 := ⟨18, by omega⟩
private abbrev enTlP    : Fin 29 := ⟨19, by omega⟩
private abbrev enNt     : Fin 29 := ⟨20, by omega⟩
private abbrev enNegTl  : Fin 29 := ⟨21, by omega⟩
private abbrev enSubArg : Fin 29 := ⟨22, by omega⟩
private abbrev enNext   : Fin 29 := ⟨23, by omega⟩
private abbrev enIdx    : Fin 29 := ⟨24, by omega⟩
private abbrev enTmp    : Fin 29 := ⟨25, by omega⟩
private abbrev enCall   : Fin 29 := ⟨26, by omega⟩
private abbrev enScr    : Fin 29 := ⟨27, by omega⟩
private abbrev enFail   : Fin 29 := ⟨28, by omega⟩

private def extractNegStepSB (pSub : BinaryMachine.Program) (cSub kSub : Nat) : StackBlock 29 2 :=
  let callSub := sbCallWordFn 17 pSub cSub kSub enSubArg enNext enIdx enTmp enCall enScr
  let setFail : StackBlock 29 2 := sbSeq1 (.push enFail true) (sbRet 0)
  sbSeq2 (sbIsNil 29 enPay)
    (sbSeq2 (sbIsNil 29 enNeg) (sbRet 0) setFail)
    (sbSeq2 (sbUnpackPairTotal 29 enPay enHdP enTlP enScr)
      (sbSeq2 (sbUnpackPairTotal 29 enNeg enNt enNegTl enScr)
        (sbSeq1 (sbPackPair 29 enHdP enNt enTmp enScr)
          (sbSeq1 (sbClear 29 enHdP)
            (sbSeq1 (sbClear 29 enNt)
              (sbSeq1 (sbPackPair 29 enD enTmp enSubArg enScr)
                (sbSeq1 (sbClear 29 enTmp)
                  (sbSeq1 (sbClear 29 enD)
                    (sbSeq2 callSub
                      (sbSeq1 (sbClear 29 enSubArg)
                        (sbSeq1 (sbMoveWord 29 enNext enD enScr)
                          (sbSeq1 (sbMoveWord 29 enTlP enPay enScr)
                            (sbSeq1 (sbMoveWord 29 enNegTl enNeg enScr) (sbRet 1)))))
                      (sbSeq1 (sbClear 29 enSubArg) setFail))))))))
        setFail)
      setFail)

private def extractNegSB (pSub : BinaryMachine.Program) (cSub kSub : Nat) : StackBlock 29 2 :=
  sbSeq2 (sbUnpackPairTotal 29 enArg enD enPN enScr)
    (sbSeq2 (sbUnpackPairTotal 29 enPN enPay enNeg enScr)
      (sbSeq1 (.loop (extractNegStepSB pSub cSub kSub))
        (sbIfPop enFail
          (sbSeq1 (sbMoveWord 29 enD enOut enScr) (sbRet 0))
          (sbRet 1)
          (sbRet 1)))
      (sbRet 1))
    (sbRet 1)

private def extractNegStepK (C D argL : Nat) : Nat :=
  C * 4 ^ D * (argL + 2) ^ D + 140 * (argL + 2)

private lemma extractNeg_step_cost
    (C D argL payL negL hdL tlL ntL negTlL dL nextL callBd : Nat)
    (hcall : callBd ≤ C * 4 ^ D * (argL + 2) ^ D)
    (hpay : payL ≤ argL) (hdn : dL + negL ≤ argL)
    (hP : 2 * hdL + tlL + 1 = payL) (hN : 2 * ntL + negTlL + 1 = negL)
    (hbd : nextL ≤ dL + ntL) :
    3 + (20 * payL + 30 + (20 * negL + 30 +
      (14 * hdL + 7 * ntL + 20 + (2 * hdL + 2 +
        (2 * ntL + 2 + (14 * dL + 7 * (2 * hdL + ntL + 1) + 20 +
          (2 * (2 * hdL + ntL + 1) + 2 + (2 * dL + 2 +
            (callBd + (2 * (2 * dL + (2 * hdL + ntL + 1) + 1) + 2 +
              (6 * nextL + 4 + (6 * tlL + 4 + (6 * negTlL + 4 + 1))))))))))))) ≤
    (payL - tlL) * extractNegStepK C D argL := by
  have hsub : payL - tlL = 2 * hdL + 1 := by omega
  have hge1 : 140 * (argL + 2) + callBd ≤ (payL - tlL) * extractNegStepK C D argL := by
    have hmul := Nat.mul_le_mul_right (extractNegStepK C D argL) (show 1 ≤ payL - tlL by omega)
    rw [Nat.one_mul] at hmul
    have hdef : extractNegStepK C D argL = C * 4 ^ D * (argL + 2) ^ D + 140 * (argL + 2) := rfl
    omega
  omega

private lemma extractNeg_exit_cost
    (C D argL payL negL hdL tlL ntL negTlL dL callBd : Nat)
    (hcall : callBd ≤ C * 4 ^ D * (argL + 2) ^ D)
    (hpay : payL ≤ argL) (hdn : dL + negL ≤ argL)
    (hP : 2 * hdL + tlL + 1 = payL) (hN : 2 * ntL + negTlL + 1 = negL) :
    3 + (20 * payL + 30 + (20 * negL + 30 +
      (14 * hdL + 7 * ntL + 20 + (2 * hdL + 2 +
        (2 * ntL + 2 + (14 * dL + 7 * (2 * hdL + ntL + 1) + 20 +
          (2 * (2 * hdL + ntL + 1) + 2 + (2 * dL + 2 +
            (callBd + (2 * (2 * dL + (2 * hdL + ntL + 1) + 1) + 2 + 1 + 1)))))))))) ≤
    (payL + 1) * extractNegStepK C D argL + 2 := by
  have hmul := Nat.mul_le_mul_right (extractNegStepK C D argL) (show 1 ≤ payL + 1 by omega)
  rw [Nat.one_mul] at hmul
  have hdef : extractNegStepK C D argL = C * 4 ^ D * (argL + 2) ^ D + 140 * (argL + 2) := rfl
  omega

private lemma extractNeg_loop_spec
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (C D : Nat)
    (hBd : SubResBounded subFn)
    (hCall : ∀ (st : SBState 29),
      (∀ r : Fin 29, r.val < 12 → st r = []) →
      st enNext = [] → st enIdx = [] → st enTmp = [] → st enCall = [] → st enScr = [] →
      match subFn (st enSubArg) with
      | none => SB (sbCallWordFn 17 pSub cSub kSub enSubArg enNext enIdx enTmp enCall enScr) st 1 st
          (C * ((st enSubArg).length + 2) ^ D)
      | some w => SB (sbCallWordFn 17 pSub cSub kSub enSubArg enNext enIdx enTmp enCall enScr) st 0
          (sbUpd st enNext w) (C * ((st enSubArg).length + 2) ^ D))
    (arg : Word) :
    ∀ (nLen : Nat) (dC payC negC : Word) (sa : SBState 29),
      payC.length ≤ nLen → payC.length ≤ arg.length → dC.length + negC.length ≤ arg.length →
      (∀ r : Fin 29, r.val < 12 → sa r = []) →
      sa enArg = [] → sa enOut = [] → sa enD = dC → sa enPN = [] → sa enPay = payC →
      sa enNeg = negC → sa enHdP = [] → sa enTlP = [] → sa enNt = [] → sa enNegTl = [] →
      sa enSubArg = [] → sa enNext = [] → sa enIdx = [] → sa enTmp = [] →
      sa enCall = [] → sa enScr = [] → sa enFail = [] →
      ∃ sf, sf enOut = [] ∧ sf enScr = [] ∧
        (match extractNegWordLoop subFn dC payC negC with
         | some res => sf enD = res ∧ sf enFail = []
         | none => sf enFail = [true]) ∧
        SB (.loop (extractNegStepSB pSub cSub kSub)) sa 0 sf
          ((payC.length + 1) * extractNegStepK C D arg.length + 2) := by
  intro nLen
  induction nLen with
  | zero =>
      intro dC payC negC sa hlen _ hdn _ _ hO hD _ hP hN _ _ _ _ _ _ _ _ _ _ hFl
      have hnil : payC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hnone : unpackPairProof [] = none := by simp [unpackPairProof, SATCertificate.parseUnary]
      have ei1 := sb_isNil enPay sa
      rw [hP] at ei1
      have ei2 := sb_isNil enNeg sa
      rw [hN] at ei2
      rw [extractNegWordLoop]
      have hnis : (unpackPairProof ([] : Word)).isSome = false := by simp [hnone]
      simp only [hnis, Bool.false_eq_true, ↓reduceDIte]
      by_cases hNnil : negC = []
      · subst hNnil
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        refine ⟨sa, hO, ‹_›, ⟨hD, hFl⟩, ?_⟩
        exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_ret 0 sa))))
          (by simp [extractNegStepK]; omega)
      · have hNne : (negC == []) = false := by simp [hNnil]
        simp only [beq_self_eq_true, hNne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hNne] at ei2
        have ep := sb_push enFail true sa
        rw [hFl] at ep
        refine ⟨sbUpd sa enFail [true], by simp [sbUpd, hO], by simp [sbUpd, ‹sa enScr = []›],
          by simp [sbUpd], ?_⟩
        exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_1 ei2
          (sb_seq1 ep (sb_ret 0 _))))) (by simp [extractNegStepK]; omega)
  | succ nLen ih =>
      intro dC payC negC sa hlen hargP hdn h0 hArg hO hD hPN hP hN hHP hTP hNt hNTl
        hSA hNx hI hTm hC hSc hFl
      rw [extractNegWordLoop]
      by_cases hP_is : (unpackPairProof payC).isSome
      · simp only [hP_is, ↓reduceDIte]
        obtain ⟨⟨hdP, tlP⟩, huP⟩ := Option.isSome_iff_exists.mp hP_is
        have hP_get : (unpackPairProof payC).get hP_is = (hdP, tlP) :=
          (Option.eq_some_iff_get_eq.mp huP).2
        have heqP := unpackPairProof_eq_pair' huP
        rw [hP_get]; dsimp only
        have hltP : tlP.length ≤ nLen := by rw [heqP, pairPacket_length] at hlen; omega
        have hP_sum : 2 * hdP.length + tlP.length + 1 = payC.length := by rw [heqP, pairPacket_length]
        have hP_ne : (payC == []) = false := by
          have : payC ≠ [] := fun h => by
            rw [h] at heqP
            have hlenP := congrArg List.length heqP
            rw [pairPacket_length] at hlenP
            simp at hlenP
          simp [this]
        have ei0 := sb_isNil enPay sa
        rw [hP, hP_ne] at ei0
        obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 29) (pkt := enPay)
          (rU := enHdP) (rV := enTlP) (rScr := enScr)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          sa hHP hTP hSc
        rw [hP] at e1 h1s
        rw [huP] at e1
        rw [h1s hdP tlP huP] at e1
        let s1' := sbUpd (sbUpd (sbUpd sa enPay []) enHdP hdP) enTlP tlP
        obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 29) (pkt := enNeg)
          (rU := enNt) (rV := enNegTl) (rScr := enScr)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          s1' (by simp [s1', sbUpd, hNt]) (by simp [s1', sbUpd, hNTl]) (by simp [s1', sbUpd, hSc])
        rw [show s1' enNeg = negC by simp [s1', sbUpd, hN]] at e2 h2s h2n
        cases huN : unpackPairProof negC with
        | none =>
            rw [huN] at e2
            rw [h2n huN] at e2
            let s2' := sbUpd s1' enNeg []
            have ep := sb_push enFail true s2'
            rw [show s2' enFail = [] by simp [s2', s1', sbUpd, hFl]] at ep
            refine ⟨sbUpd s2' enFail [true], by simp [s2', s1', sbUpd, hO],
              by simp [s2', s1', sbUpd, hSc], by simp [sbUpd], ?_⟩
            have hc1 : 1 ≤ payC.length + 1 := by omega
            have hm1 : extractNegStepK C D arg.length ≤
                (payC.length + 1) * extractNegStepK C D arg.length := by
              have := Nat.mul_le_mul_right (extractNegStepK C D arg.length) hc1
              rwa [Nat.one_mul] at this
            have h1_step : 3 + (20 * payC.length + 30 + (20 * negC.length + 30 + 1 + 1)) ≤
                extractNegStepK C D arg.length := by
              dsimp [extractNegStepK]; omega
            exact sb_weaken (sb_loop_exit (sb_seq2_1 ei0
              (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_seq1 ep (sb_ret 0 _)))))) (by omega)
        | some prN =>
            rcases prN with ⟨nt, negTl⟩
            have heqN := unpackPairProof_eq_pair' huN
            have hN_sum : 2 * nt.length + negTl.length + 1 = negC.length := by rw [heqN, pairPacket_length]
            rw [huN] at e2
            rw [h2s nt negTl huN] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' enNeg []) enNt nt) enNegTl negTl
            have ep1 := sb_packPair (k := 29) (u := enHdP) (r_v := enNt) (out := enTmp) (scr := enScr)
              (by decide) (by decide) (by decide) (by decide) (by decide) s2'
              (by simp [s2', s1', sbUpd, hSc])
            rw [show s2' enHdP = hdP by simp [s2', s1', sbUpd],
              show s2' enNt = nt by simp [s2', sbUpd],
              show s2' enTmp = [] by simp [s2', s1', sbUpd, hTm], List.append_nil] at ep1
            let s3 := sbUpd s2' enTmp (pairProof hdP nt)
            have ec1 := sb_clear enHdP s3
            let s4 := sbUpd s3 enHdP []
            have ec2 := sb_clear enNt s4
            let s5 := sbUpd s4 enNt []
            have ep2 := sb_packPair (k := 29) (u := enD) (r_v := enTmp) (out := enSubArg) (scr := enScr)
              (by decide) (by decide) (by decide) (by decide) (by decide) s5
              (by simp [s5, s4, s3, s2', s1', sbUpd, hSc])
            rw [show s5 enD = dC by simp [s5, s4, s3, s2', s1', sbUpd, hD],
              show s5 enTmp = pairProof hdP nt by simp [s5, s4, s3, sbUpd],
              show s5 enSubArg = [] by simp [s5, s4, s3, s2', s1', sbUpd, hSA], List.append_nil] at ep2
            let s6 := sbUpd s5 enSubArg (pairProof dC (pairProof hdP nt))
            have ec3 := sb_clear enTmp s6
            let s7 := sbUpd s6 enTmp []
            have ec4 := sb_clear enD s7
            let s8 := sbUpd s7 enD []
            have hs8_eq : s8 = fun r : Fin 29 =>
                if r = enSubArg then pairPacket dC (pairPacket hdP nt)
                else if r = enTlP then tlP
                else if r = enNegTl then negTl
                else [] := by
              funext r
              by_cases r1 : r = enD
              · subst r1; simp [s8, enD, enSubArg, enTlP, enNegTl]
              by_cases r2 : r = enTmp
              · subst r2; simp [s8, s7, sbUpd, enD, enTmp, enSubArg, enTlP, enNegTl]
              by_cases r3 : r = enSubArg
              · subst r3; simp [s8, s7, s6, sbUpd, enD, enTmp, enSubArg, pairPacket]
              by_cases r4 : r = enNt
              · subst r4; simp [s8, s7, s6, s5, sbUpd, enD, enTmp, enSubArg, enNt, enTlP, enNegTl]
              by_cases r5 : r = enHdP
              · subst r5; simp [s8, s7, s6, s5, s4, sbUpd, enD, enTmp, enSubArg, enNt, enHdP, enTlP, enNegTl]
              by_cases r6 : r = enNegTl
              · subst r6; simp [s8, s7, s6, s5, s4, s3, s2', sbUpd, enD, enTmp, enSubArg, enNt, enHdP,
                  enNegTl, enTlP]
              by_cases r7 : r = enNeg
              · subst r7; simp [s8, s7, s6, s5, s4, s3, s2', sbUpd, enD, enTmp, enSubArg, enNt, enHdP,
                  enNegTl, enNeg, enTlP]
              by_cases r8 : r = enTlP
              · subst r8; simp [s8, s7, s6, s5, s4, s3, s2', s1', sbUpd, enD, enTmp, enSubArg, enNt, enHdP,
                  enNegTl, enNeg, enTlP]
              by_cases r9 : r = enPay
              · subst r9; simp [s8, s7, s6, s5, s4, s3, s2', s1', sbUpd,
                  enD, enTmp, enSubArg, enNt, enHdP, enNegTl, enNeg, enTlP, enPay]
              have hrest : s8 r = sa r := by
                simp [s8, s7, s6, s5, s4, s3, s2', s1', sbUpd_ne _ r1, sbUpd_ne _ r2,
                  sbUpd_ne _ r3, sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7,
                  sbUpd_ne _ r8, sbUpd_ne _ r9]
              rw [hrest]
              simp only [r3, r8, r6, ↓reduceIte]
              by_cases hr12 : r.val < 12
              · exact h0 r hr12
              · have hne : r.val ≠ 14 ∧ r.val ≠ 25 ∧ r.val ≠ 22 ∧ r.val ≠ 20 ∧ r.val ≠ 18 ∧
                    r.val ≠ 21 ∧ r.val ≠ 17 ∧ r.val ≠ 19 ∧ r.val ≠ 16 :=
                  ⟨fun h => r1 (Fin.ext h), fun h => r2 (Fin.ext h), fun h => r3 (Fin.ext h),
                   fun h => r4 (Fin.ext h), fun h => r5 (Fin.ext h), fun h => r6 (Fin.ext h),
                   fun h => r7 (Fin.ext h), fun h => r8 (Fin.ext h), fun h => r9 (Fin.ext h)⟩
                have hlt29 := r.isLt
                have hcases : r.val = 12 ∨ r.val = 13 ∨ r.val = 15 ∨ r.val = 23 ∨
                    r.val = 24 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 28 := by omega
                rcases hcases with hv | hv | hv | hv | hv | hv | hv | hv
                · rw [show r = enArg from Fin.ext hv]; exact hArg
                · rw [show r = enOut from Fin.ext hv]; exact hO
                · rw [show r = enPN from Fin.ext hv]; exact hPN
                · rw [show r = enNext from Fin.ext hv]; exact hNx
                · rw [show r = enIdx from Fin.ext hv]; exact hI
                · rw [show r = enCall from Fin.ext hv]; exact hC
                · rw [show r = enScr from Fin.ext hv]; exact hSc
                · rw [show r = enFail from Fin.ext hv]; exact hFl
            have ecall := hCall s8 (fun r hr => by
                rw [hs8_eq]
                simp [enSubArg, enTlP, enNegTl, Fin.ext_iff,
                  show r.val ≠ 22 by omega, show r.val ≠ 19 by omega, show r.val ≠ 21 by omega])
              (by rw [hs8_eq]; simp [enNext, enSubArg, enTlP, enNegTl])
              (by rw [hs8_eq]; simp [enIdx, enSubArg, enTlP, enNegTl])
              (by rw [hs8_eq]; simp [enTmp, enSubArg, enTlP, enNegTl])
              (by rw [hs8_eq]; simp [enCall, enSubArg, enTlP, enNegTl])
              (by rw [hs8_eq]; simp [enScr, enSubArg, enTlP, enNegTl])
            have hs8_arg : s8 enSubArg = pairPacket dC (pairPacket hdP nt) := by rw [hs8_eq]; simp
            rw [hs8_arg] at ecall
            have harg_bd : (pairPacket dC (pairPacket hdP nt)).length + 2 ≤ 4 * (arg.length + 2) := by
              rw [pairPacket_length, pairPacket_length]; omega
            have hcall_bd : C * ((pairPacket dC (pairPacket hdP nt)).length + 2) ^ D ≤
                C * 4 ^ D * (arg.length + 2) ^ D := by
              have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left harg_bd D)
              rw [Nat.mul_pow] at h1
              simpa [Nat.mul_assoc] using h1
            have hs3_hp : (s3 enHdP).length = hdP.length := by simp [s3, s2', s1', sbUpd]
            have hs4_nt : (s4 enNt).length = nt.length := by simp [s4, s3, s2', sbUpd]
            have hs6_tm : (s6 enTmp).length = (pairProof hdP nt).length := by simp [s6, s5, s4, s3, sbUpd]
            have hs7_d : (s7 enD).length = dC.length := by simp [s7, s6, s5, s4, s3, s2', s1', sbUpd, hD]
            rw [hs3_hp] at ec1; rw [hs4_nt] at ec2; rw [hs6_tm] at ec3; rw [hs7_d] at ec4
            cases hs_res : subFn (pairPacket dC (pairPacket hdP nt)) with
            | none =>
                rw [hs_res] at ecall
                have ec5 := sb_clear enSubArg s8
                rw [hs8_arg] at ec5
                let s9 := sbUpd s8 enSubArg []
                have epf := sb_push enFail true s9
                have hs9_fl : s9 enFail = [] := by
                  simp [s9, hs8_eq]
                rw [hs9_fl] at epf
                refine ⟨sbUpd s9 enFail [true],
                  by simp [s9, hs8_eq],
                  by simp [s9, hs8_eq],
                  by simp [hs_res, sbUpd], ?_⟩
                have hcost := extractNeg_exit_cost C D arg.length payC.length negC.length
                  hdP.length tlP.length nt.length negTl.length dC.length
                  (C * ((pairPacket dC (pairPacket hdP nt)).length + 2) ^ D)
                  hcall_bd hargP hdn hP_sum hN_sum
                have hpp1 : (pairProof hdP nt).length = 2 * hdP.length + nt.length + 1 :=
                  pairProof_length hdP nt
                have hpp2 : (pairPacket dC (pairPacket hdP nt)).length =
                    2 * dC.length + (2 * hdP.length + nt.length + 1) + 1 := by
                  rw [pairPacket_length, pairPacket_length]
                exact sb_weaken (sb_loop_exit (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ep1
                  (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3 (sb_seq1 ec4
                    (sb_seq2_1 ecall (sb_seq1 ec5 (sb_seq1 epf (sb_ret 0 _))))))))))))))
                  (by exact le_trans (by omega) hcost)
            | some nextRest =>
                rw [hs_res] at ecall
                let s9 := sbUpd s8 enNext nextRest
                have ec5 := sb_clear enSubArg s9
                rw [show s9 enSubArg = pairPacket dC (pairPacket hdP nt) by simp [s9, hs8_arg]] at ec5
                let s10 := sbUpd s9 enSubArg []
                have em1 := sb_moveWord (k := 29) (src := enNext) (dst := enD) (scr := enScr)
                  (by decide) (by decide) (by decide) s10
                  (by simp [s10, s9, sbUpd, hs8_eq]) (by simp [s10, s9, sbUpd, hs8_eq])
                rw [show s10 enNext = nextRest by simp [s10, s9]] at em1
                let s11 := sbUpd (sbUpd s10 enNext []) enD nextRest
                have em2 := sb_moveWord (k := 29) (src := enTlP) (dst := enPay) (scr := enScr)
                  (by decide) (by decide) (by decide) s11
                  (by simp [s11, s10, s9, sbUpd, hs8_eq]) (by simp [s11, s10, s9, sbUpd, hs8_eq])
                rw [show s11 enTlP = tlP by simp [s11, s10, s9, sbUpd, hs8_eq]] at em2
                let s12 := sbUpd (sbUpd s11 enTlP []) enPay tlP
                have em3 := sb_moveWord (k := 29) (src := enNegTl) (dst := enNeg) (scr := enScr)
                  (by decide) (by decide) (by decide) s12
                  (by simp [s12, s11, s10, s9, sbUpd, hs8_eq]) (by simp [s12, s11, s10, s9, sbUpd, hs8_eq])
                rw [show s12 enNegTl = negTl by simp [s12, s11, s10, s9, sbUpd, hs8_eq]] at em3
                let s13 := sbUpd (sbUpd s12 enNegTl []) enNeg negTl
                have hs13_eq : s13 = fun r : Fin 29 =>
                    if r = enD then nextRest
                    else if r = enPay then tlP
                    else if r = enNeg then negTl
                    else [] := by
                  funext r
                  by_cases r1 : r = enNeg; · subst r1; simp [s13, enNeg, enD, enPay]
                  by_cases r2 : r = enNegTl; · subst r2; simp [s13, s12, sbUpd, enNegTl, enD, enPay, enNeg]
                  by_cases r3 : r = enPay; · subst r3; simp [s13, s12, sbUpd, enPay, enD, enNeg, enNegTl]
                  by_cases r4 : r = enTlP
                  · subst r4; simp [s13, s12, s11, sbUpd, enTlP, enD, enPay, enNeg, enNegTl]
                  by_cases r5 : r = enD
                  · subst r5; simp [s13, s12, s11, sbUpd, enD, enPay, enNeg, enNegTl, enTlP]
                  by_cases r6 : r = enNext
                  · subst r6; simp [s13, s12, s11, sbUpd, enNext, enD, enPay, enNeg, enNegTl, enTlP]
                  by_cases r7 : r = enSubArg
                  · subst r7
                    simp [s13, s12, s11, s10, sbUpd, enSubArg, enD, enPay, enNeg, enNegTl, enTlP, enNext]
                  have hrest : s13 r = s8 r := by
                    simp [s13, s12, s11, s10, s9, sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3,
                      sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7]
                  rw [hrest, hs8_eq]
                  simp [r1, r2, r3, r4, r5, r7]
                have hbd1 := hBd dC hdP nt nextRest hs_res
                have hdn' : nextRest.length + negTl.length ≤ arg.length := by omega
                obtain ⟨sf, hfO, hfSc, hfRes, erec⟩ := ih nextRest tlP negTl s13 hltP
                  (by omega) hdn'
                  (fun r hr => by
                    rw [hs13_eq]
                    simp [enD, enPay, enNeg, Fin.ext_iff,
                      show r.val ≠ 14 by omega, show r.val ≠ 16 by omega, show r.val ≠ 17 by omega])
                  (by rw [hs13_eq]; simp [enArg, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enOut, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp)
                  (by rw [hs13_eq]; simp [enPN, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enPay, enD])
                  (by rw [hs13_eq]; simp [enNeg, enD, enPay])
                  (by rw [hs13_eq]; simp [enHdP, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enTlP, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enNt, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enNegTl, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enSubArg, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enNext, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enIdx, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enTmp, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enCall, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enScr, enD, enPay, enNeg])
                  (by rw [hs13_eq]; simp [enFail, enD, enPay, enNeg])
                have hstep_bd := extractNeg_step_cost C D arg.length payC.length negC.length
                  hdP.length tlP.length nt.length negTl.length dC.length nextRest.length
                  (C * ((pairPacket dC (pairPacket hdP nt)).length + 2) ^ D)
                  hcall_bd hargP hdn hP_sum hN_sum hbd1
                have hpp1 : (pairProof hdP nt).length = 2 * hdP.length + nt.length + 1 :=
                  pairProof_length hdP nt
                have hpp2 : (pairPacket dC (pairPacket hdP nt)).length =
                    2 * dC.length + (2 * hdP.length + nt.length + 1) + 1 := by
                  rw [pairPacket_length, pairPacket_length]
                rw [hpp1] at ep2 ec3
                rw [hpp2] at ec5
                have hstep : SB (extractNegStepSB pSub cSub kSub) sa 1 s13
                    ((payC.length - tlP.length) * extractNegStepK C D arg.length) :=
                  sb_weaken (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ep1 (sb_seq1 ec1
                    (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq2_0 ecall
                      (sb_seq1 ec5 (sb_seq1 em1 (sb_seq1 em2 (sb_seq1 em3
                        (sb_ret (1 : Fin 2) s13)))))))))))))))
                    hstep_bd
                have heq_m : (payC.length - tlP.length) * extractNegStepK C D arg.length +
                    ((tlP.length + 1) * extractNegStepK C D arg.length + 2) =
                    (payC.length + 1) * extractNegStepK C D arg.length + 2 := by
                  have hle : tlP.length ≤ payC.length := by omega
                  rw [← Nat.add_assoc, ← Nat.add_mul,
                    show payC.length - tlP.length + (tlP.length + 1) = payC.length + 1 by omega]
                refine ⟨sf, hfO, hfSc, (by dsimp only; rw [hs_res]; exact hfRes),
                  sb_weaken (sb_loop_step hstep erec) (by omega)⟩
      · simp only [hP_is, Bool.false_eq_true, ↓reduceDIte]
        have ei1 := sb_isNil enPay sa
        rw [hP] at ei1
        by_cases hPnil : payC = []
        · subst hPnil
          have ei2 := sb_isNil enNeg sa
          rw [hN] at ei2
          by_cases hNnil : negC = []
          · subst hNnil
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            refine ⟨sa, hO, hSc, ⟨hD, hFl⟩, ?_⟩
            exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_ret 0 sa))))
              (by simp [extractNegStepK]; omega)
          · have hNne : (negC == []) = false := by simp [hNnil]
            simp only [beq_self_eq_true, hNne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hNne] at ei2
            have ep := sb_push enFail true sa
            rw [hFl] at ep
            refine ⟨sbUpd sa enFail [true], by simp [sbUpd, hO], by simp [sbUpd, hSc],
              by simp [sbUpd], ?_⟩
            exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_1 ei2
              (sb_seq1 ep (sb_ret 0 _))))) (by simp [extractNegStepK]; omega)
        · have hpf : (payC == []) = false := by simp [hPnil]
          rw [hpf] at ei1
          simp only [hpf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s1, e1, _, h1n⟩ := sb_unpackPairTotal (k := 29) (pkt := enPay)
            (rU := enHdP) (rV := enTlP) (rScr := enScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            sa hHP hTP hSc
          have hnone : unpackPairProof payC = none := Option.not_isSome_iff_eq_none.mp hP_is
          rw [hP, hnone] at e1 h1n
          rw [h1n rfl] at e1
          let s1' := sbUpd sa enPay []
          have ep := sb_push enFail true s1'
          rw [show s1' enFail = [] by simp [s1', hFl]] at ep
          refine ⟨sbUpd s1' enFail [true], by simp [s1', hO], by simp [s1', hSc],
            by simp, ?_⟩
          have hc1 : 1 ≤ payC.length + 1 := by omega
          have hm1 : extractNegStepK C D arg.length ≤
              (payC.length + 1) * extractNegStepK C D arg.length := by
            have := Nat.mul_le_mul_right (extractNegStepK C D arg.length) hc1
            rwa [Nat.one_mul] at this
          have hcost : 3 + (20 * payC.length + 30 + (1 + 1)) ≤
              (payC.length + 1) * extractNegStepK C D arg.length + 2 := by
            have h140 : 140 * (arg.length + 2) ≤ extractNegStepK C D arg.length := by
              dsimp [extractNegStepK]; omega
            omega
          exact sb_weaken (sb_loop_exit (sb_seq2_1 ei1 (sb_seq2_1 e1 (sb_seq1 ep (sb_ret 0 _)))))
            hcost

/-- Compiles `extractNegFn subFn` to a polynomial-time word oracle `BinaryMachine.Program`
given a compiled polynomial-time `subFn` satisfying `SubResBounded subFn`. -/
theorem compileExtractNegFn
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (hSub : IsWordOracleProg subFn pSub cSub kSub 1 1)
    (hBd : SubResBounded subFn) :
    ∃ p c kB, IsWordOracleProg (extractNegFn subFn) p c kB 1 1 := by
  obtain ⟨C, D, hCall⟩ := sb_callWordFn 17 subFn pSub cSub kSub 1 1 hSub
    (rArg := enSubArg) (rOut := enNext) (rIdx := enIdx) (rTmp := enTmp) (rCall := enCall)
    (rScr := enScr) (by decide) (by decide) (by decide) (by decide)
  let Dtot := max D 1 + 1
  let Ctot := C * 4 ^ D + 220
  have hB : ∀ arg : Word, ∃ st',
      SB (extractNegSB pSub cSub kSub) (fun i : Fin 29 => if i.val = 12 then arg else [])
        (if (extractNegFn subFn arg).isSome then 0 else 1) st'
        (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, extractNegFn subFn arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let M := arg.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hMD : M ≤ M ^ Dtot := by
      simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
    let st0 : SBState 29 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 29) (pkt := enArg) (rU := enD)
      (rV := enPN) (rScr := enScr) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu1 : unpackPairProof arg with
    | none =>
        rw [show st0 enArg = arg from rfl, hu1] at e1
        refine ⟨s1, ?_, fun w hw => by simp [extractNegFn, hu1] at hw⟩
        have hc : 20 * arg.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
          have : 20 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
          dsimp only [M] at this ⊢; omega
        simpa [extractNegSB, extractNegFn, hu1] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by dsimp [M] at hc; exact hc)
    | some pr1 =>
        rcases pr1 with ⟨dEnc, pn⟩
        have heq1 := unpackPairProof_eq_pair' hu1
        have hlen1 : dEnc.length + pn.length ≤ arg.length := by rw [heq1, pairPacket_length]; omega
        rw [show st0 enArg = arg from rfl, hu1] at e1
        rw [h1s dEnc pn hu1] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 enArg []) enD dEnc) enPN pn
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 29) (pkt := enPN) (rU := enPay)
          (rV := enNeg) (rScr := enScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s1' (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0])
          (by simp [s1', sbUpd, st0])
        rw [show s1' enPN = pn by simp [s1']] at e2 h2s
        cases hu2 : unpackPairProof pn with
        | none =>
            rw [hu2] at e2
            refine ⟨s2, ?_, fun w hw => by simp [extractNegFn, hu1, hu2] at hw⟩
            have hc : 20 * (st0 enArg).length + 30 + (20 * (s1' enPN).length + 30 + 1) ≤
                Ctot * M ^ Dtot := by
              change 20 * arg.length + 30 + (20 * pn.length + 30 + 1) ≤ _
              have : 60 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
              dsimp only [M] at this ⊢; omega
            simpa [extractNegSB, extractNegFn, hu1, hu2] using
              sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2))) (by dsimp [M] at hc; exact hc)
        | some pr2 =>
            rcases pr2 with ⟨payC, negT⟩
            have heq2 := unpackPairProof_eq_pair' hu2
            have hlen2 : payC.length + negT.length ≤ pn.length := by rw [heq2, pairPacket_length]; omega
            rw [hu2] at e2
            rw [h2s payC negT hu2] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' enPN []) enPay payC) enNeg negT
            obtain ⟨sf, hfO, hfSc, hfRes, eloop⟩ := extractNeg_loop_spec subFn pSub cSub kSub C D hBd
              hCall arg payC.length dEnc payC negT s2' le_rfl (by omega) (by omega)
              (fun r hr => by simp [s2', s1', sbUpd, st0, enPN, enPay, enNeg, enD, enArg, Fin.ext_iff,
                show r.val ≠ 12 by omega, show r.val ≠ 14 by omega, show r.val ≠ 15 by omega,
                show r.val ≠ 16 by omega, show r.val ≠ 17 by omega])
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd]) (by simp [s2', s1', sbUpd])
              (by simp [s2', s1', sbUpd]) (by simp [s2'])
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd, st0])
            have hloop_bd : (payC.length + 1) * extractNegStepK C D arg.length ≤
                (C * 4 ^ D + 140) * M ^ Dtot := by
              have hp1 : payC.length + 1 ≤ M := by dsimp [M]; omega
              have hMD_D : M ^ D ≤ M ^ (max D 1) := Nat.pow_le_pow_right hM1 (le_max_left _ _)
              have hM_D : M ≤ M ^ (max D 1) := by simpa using Nat.pow_le_pow_right hM1 (le_max_right D 1)
              have hstep_bd : extractNegStepK C D arg.length ≤ (C * 4 ^ D + 140) * M ^ (max D 1) := by
                change C * 4 ^ D * M ^ D + 140 * M ≤ (C * 4 ^ D + 140) * M ^ (max D 1)
                calc C * 4 ^ D * M ^ D + 140 * M
                    ≤ C * 4 ^ D * M ^ (max D 1) + 140 * M ^ (max D 1) :=
                      Nat.add_le_add (Nat.mul_le_mul_left _ hMD_D) (Nat.mul_le_mul_left _ hM_D)
                  _ = (C * 4 ^ D + 140) * M ^ (max D 1) := by ring
              have hmul := Nat.mul_le_mul hp1 hstep_bd
              have heq_pow : M * M ^ (max D 1) = M ^ Dtot := by
                dsimp [Dtot]; rw [Nat.pow_succ, Nat.mul_comm]
              calc (payC.length + 1) * extractNegStepK C D arg.length
                  ≤ M * ((C * 4 ^ D + 140) * M ^ (max D 1)) := hmul
                _ = (C * 4 ^ D + 140) * (M * M ^ (max D 1)) := by ring
                _ = (C * 4 ^ D + 140) * M ^ Dtot := by rw [heq_pow]
            cases hres : extractNegWordLoop subFn dEnc payC negT with
            | none =>
                rw [hres] at hfRes
                have epop := sb_ifPop_true
                  (B0 := sbSeq1 (sbMoveWord 29 enD enOut enScr) (sbRet (0 : Fin 2)))
                  (Bf := sbRet (1 : Fin 2)) hfRes (sb_ret (1 : Fin 2) (sbUpd sf enFail []))
                refine ⟨sbUpd sf enFail [], ?_, fun w hw => by simp [extractNegFn, hu1, hu2, hres] at hw⟩
                have hc : 20 * arg.length + 30 + (20 * pn.length + 30 +
                    ((payC.length + 1) * extractNegStepK C D arg.length + 2 + (1 + 1))) ≤
                    Ctot * (arg.length + 2) ^ Dtot := by
                  have hC : Ctot * M ^ Dtot = (C * 4 ^ D + 140) * M ^ Dtot + 80 * M ^ Dtot := by
                    dsimp [Ctot]; ring
                  dsimp only [M] at hC hMD h1D hloop_bd
                  omega
                rw [show (if (extractNegFn subFn arg).isSome = true then (0 : Fin 2) else 1) = 1 by
                  simp [extractNegFn, hu1, hu2, hres]]
                exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 eloop epop))) hc
            | some w =>
                rw [hres] at hfRes
                obtain ⟨hfD, hfFl⟩ := hfRes
                have emv := sb_moveWord (k := 29) (src := enD) (dst := enOut) (scr := enScr)
                  (by decide) (by decide) (by decide) sf hfO hfSc
                rw [hfD] at emv
                have hw_bd : w.length ≤ dEnc.length + negT.length :=
                  extractNegWordLoop_len_le hBd payC negT dEnc w hres
                refine ⟨sbUpd (sbUpd sf enD []) enOut w, ?_, fun w' hw' => by
                  simp only [extractNegFn, hu1, hu2, hres, Option.some.injEq] at hw'
                  subst hw'; simp [sbUpd, enOut]⟩
                have hc : 20 * arg.length + 30 + (20 * pn.length + 30 +
                    ((payC.length + 1) * extractNegStepK C D arg.length + 2 +
                      (1 + (6 * w.length + 4 + 1)))) ≤
                    Ctot * (arg.length + 2) ^ Dtot := by
                  have hC : Ctot * M ^ Dtot = (C * 4 ^ D + 140) * M ^ Dtot + 80 * M ^ Dtot := by
                    dsimp [Ctot]; ring
                  dsimp only [M] at hC hMD h1D hloop_bd
                  omega
                rw [show (if (extractNegFn subFn arg).isSome = true then (0 : Fin 2) else 1) = 0 by
                  simp [extractNegFn, hu1, hu2, hres]]
                exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 eloop
                    (sb_ifPop_empty hfFl (sb_seq1 emv (sb_ret (0 : Fin 2) _))))))
                    hc
  exact compileWordFn 14 (extractNegFn subFn) (extractNegSB pSub cSub kSub) Ctot Dtot 1 1 hB
    (fun arg w hw => by
      cases hu1 : unpackPairProof arg with
      | none => simp [extractNegFn, hu1] at hw
      | some pr1 =>
          rcases pr1 with ⟨dEnc, pn⟩
          cases hu2 : unpackPairProof pn with
          | none => simp [extractNegFn, hu1, hu2] at hw
          | some pr2 =>
              rcases pr2 with ⟨payC, negT⟩
              simp only [extractNegFn, hu1, hu2] at hw
              have heq1 := unpackPairProof_eq_pair' hu1
              have heq2 := unpackPairProof_eq_pair' hu2
              have hbd := extractNegWordLoop_len_le hBd payC negT dEnc w hw
              rw [heq1, pairPacket_length, heq2, pairPacket_length]
              rw [Nat.pow_one]; omega)

end ExtractTreeSCompiler

end PNP.UniformOUHLooseEvaluators
