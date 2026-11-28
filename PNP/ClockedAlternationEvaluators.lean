import PNP.ClockedAlternationHierarchy

/-!
# Clocked Binary Machine SAT and Truth-Table Evaluators

This module instantiates genuine polynomial-time clocked `BinaryMachine.Program` verifiers
(built cleanly over `StackBlock` and `ClockedAlternationCore`) for two foundational
decision predicates needed by alternation-based circuit lower bounds:

1. **Formula satisfiability (`satWord_inBM_NP`, `satWord_inBM_S2P`, `satWord_inBM_Sigma2`)**:
   Using linear-time RPN tokenization (`sbSatTok`) and evaluation (`sbRpnEval`), every
   satisfying assignment is checked within an explicit polynomial transition clock,
   with zero classical choice (`[propext, Quot.sound]`).
2. **Unary arithmetic helpers and truth-table evaluation (`evalTable_inBM_P`)**:
   Includes reusable clocked `StackBlock` primitives (`sbParseUnary`, `sbPushBottom`,
   `sbGetNth`, `sbDoubleUnary`, `sbHalveUnary`, `sbCheckPow2`, `sbEqLen`, `sbLtLen`) and
   a quadratic-time Horner index accumulator proving `InBM_P evalTablePacket`.

Splitting these clocked evaluators out of `ClockedAlternationKannan` keeps every file
in the module chain compact and readable while sharing all low-level primitives.
-/

namespace PNP.ClockedAlternationEvaluators

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.ClockedSearch
open PNP.BinaryBlock
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton hiding Word
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word InBM_S2P
open PNP.ObliviousSymmetricKannan hiding Word InBM_O2P InBM_O2P_Advice1 InBM_S2P_Advice1 InBM_NP_Advice1
open PNP.NearMaxCircuitAndLinearBounds hiding Word InBM_MA_Advice1
open PNP.SanthanamMA1LowerBound hiding Word
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy

export PNP.ClockedAlternationHierarchy (
  bmInvertRow bmInvertProgram bmEvaluate_bmInvertProgram
  inBM_P_complement inBM_O2P_implies_inBM_S2P inBM_S2P_simultaneous_iff
  inBM_S2P_implies_inBM_Sigma2 inBM_O2P_implies_inBM_Sigma2
  inBM_O2P_Advice1_implies_inBM_S2P_Advice1
  sbClockedSim sb_clockedSim sb_unpackPair_none
  inBM_O2P_complement inBM_S2P_complement
  inBM_S2P_implies_inBM_Pi2 inBM_O2P_implies_inBM_Pi2
  inBM_P_implies_inBM_NP inBM_NP_implies_inBM_S2P inBM_NP_implies_inBM_Sigma2
  inBM_P_implies_inBM_O2P inBM_NP_Advice1_implies_inBM_S2P_Advice1
  inBM_NP_Advice1_implies_inBM_MA_Advice1 inBM_Sigma2_implies_inBM_Sigma3
  inBM_O2P_implies_inPPoly inBM_O2P_Advice1_implies_inPPoly
  inP_iff_inBM_P nearMax_inBM_MA_Advice1_implies_inBM_MA_Advice1
)

/-! ## Section 4 (Part 1): Clocked `BinaryMachine` SAT and Truth-Table Evaluators

To ground alternation lower bounds in genuine polynomial-time clocked `BinaryMachine.Program`s,
this module implements reusable `StackBlock` primitives and two foundational evaluators:
- `sbParseUnary`, `sbPushBottom`, `sbGetNth`: self-delimiting unary decoding and indexed reads;
- `satWord_inBM_NP`: tokenized reverse-Polish evaluator verifying `SATCertificate.satWord`
  in quadratic time (`Section 4A`);
- `sbDoubleUnary`, `sbHalveUnary`, `sbCheckPow2`, `sbEqLen`, `sbLtLen`, and `evalTable_inBM_P`:
  unary arithmetic, power-of-two checks, length comparisons, and polynomial-time truth-table
  evaluation via bounded Horner indexing (`Section 4B`, continued in `ClockedAlternationKannan`).
-/

/-! ### 4A. Unary/Indexed Stack Primitives & Clocked `SAT` (`satWord_inBM_NP`) -/

/-- Parse a self-delimiting `unary n` prefix from `rIn`, pushing `n` ones onto `rOut`
(leaving the suffix in `rIn`, using scratch `rErr = []`). Exit `0` on success, `1` if `rIn`
contains no terminating `false` bit. -/
def sbParseUnary (k : Nat) (rIn rOut rErr : Fin k) : StackBlock k 2 :=
  let body : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 0) (sbSeq1 (.push rOut true) (sbRet 1))
  sbSeq1 (.loop body) (sbIfPop rErr (sbRet 0) (sbRet 1) (sbRet 1))

/-- Success case for `sbParseUnary`: when `st rIn = unary m ++ rest`, reads `unary m` onto
`st rOut` in `4 * m + 5` stack steps (`rErr = []`). -/
theorem sb_parseUnary_some {k : Nat} {rIn rOut rErr : Fin k}
    (h12 : rIn ≠ rOut) (h13 : rIn ≠ rErr) (h23 : rOut ≠ rErr)
    {m : Nat} {rest : Word} (st : SBState k)
    (hin : st rIn = SATCertificate.unary m ++ rest) (herr : st rErr = []) :
    SB (sbParseUnary k rIn rOut rErr) st 0
      (sbUpd (sbUpd st rIn rest) rOut (List.replicate m true ++ st rOut))
      (4 * m + 5) := by
  let body : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 0) (sbSeq1 (.push rOut true) (sbRet 1))
  have hloop : ∀ (n : Nat) (s0 : SBState k), s0 rIn = SATCertificate.unary n ++ rest → s0 rErr = [] →
      SB (.loop body) s0 0 (sbUpd (sbUpd s0 rIn rest) rOut (List.replicate n true ++ s0 rOut))
        (4 * n + 2) := by
    intro n; induction n with
    | zero =>
        intro s0 hs0 _
        have hs0' : s0 rIn = false :: rest := by simpa [SATCertificate.unary] using hs0
        have heq : sbUpd s0 rIn rest = sbUpd (sbUpd s0 rIn rest) rOut (List.replicate 0 true ++ s0 rOut) := by
          funext i; by_cases ho : i = rOut
          · rw [ho]; simp [sbUpd, h12.symm]
          · simp [sbUpd, ho]
        rw [← heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_false hs0' (sb_ret (0 : Fin 2) _))) (by omega)
    | succ n ih =>
        intro s0 hs0 hse
        have hs0' : s0 rIn = true :: (SATCertificate.unary n ++ rest) := by
          simpa [SATCertificate.unary, List.replicate_succ] using hs0
        let s1 := sbUpd s0 rIn (SATCertificate.unary n ++ rest)
        let s2 := sbUpd s1 rOut (true :: s1 rOut)
        have hs2_in : s2 rIn = SATCertificate.unary n ++ rest := by simp [s2, s1, h12.symm]
        have hs2_err : s2 rErr = [] := by simp [s2, s1, h23.symm, h13.symm, hse]
        have hih := ih s2 hs2_in hs2_err
        have heq : sbUpd (sbUpd s2 rIn rest) rOut (List.replicate n true ++ s2 rOut) =
            sbUpd (sbUpd s0 rIn rest) rOut (List.replicate (n + 1) true ++ s0 rOut) := by
          funext i; by_cases ho : i = rOut
          · rw [ho]
            simp only [sbUpd_self, s2, s1, sbUpd_ne _ h12.symm]
            rw [List.replicate_succ', List.append_assoc]; rfl
          · by_cases hi : i = rIn
            · rw [hi]; simp [sbUpd, h12]
            · simp [sbUpd, s2, s1, ho, hi]
        rw [heq] at hih
        have hstep := sb_ifPop_true (B0 := sbSeq1 (.push rErr true) (sbRet 0)) (Bf := sbRet 0)
          hs0' (sb_seq1 (sb_push rOut true s1) (sb_ret (1 : Fin 2) s2))
        exact sb_weaken (sb_loop_step hstep hih) (by omega)
  have e1 := hloop m st hin herr
  let s1 := sbUpd (sbUpd st rIn rest) rOut (List.replicate m true ++ st rOut)
  have hs1_err : s1 rErr = [] := by simp [s1, h23.symm, h13.symm, herr]
  exact sb_weaken (sb_seq1 e1 (sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1)
    hs1_err (sb_ret (0 : Fin 2) s1))) (by omega)

/-- Failure case for `sbParseUnary`: whenever `parseUnary (st rIn) = none`, consumes `rIn`
with no error invariant leak (`rErr = []` restored) and takes exit `1`. -/
theorem sb_parseUnary_none {k : Nat} {rIn rOut rErr : Fin k}
    (h12 : rIn ≠ rOut) (h13 : rIn ≠ rErr) (h23 : rOut ≠ rErr)
    (st : SBState k) (hnone : SATCertificate.parseUnary (st rIn) = none) (herr : st rErr = []) :
    ∃ st', SB (sbParseUnary k rIn rOut rErr) st 1 st' (4 * (st rIn).length + 5) ∧
      ∀ r, r ≠ rIn → r ≠ rOut → r ≠ rErr → st' r = st r := by
  let body : StackBlock k 2 :=
    sbIfPop rIn (sbSeq1 (.push rErr true) (sbRet 0)) (sbRet 0) (sbSeq1 (.push rOut true) (sbRet 1))
  have hloop : ∀ (w : Word) (s0 : SBState k), s0 rIn = w → s0 rErr = [] →
      SATCertificate.parseUnary w = none →
      ∃ s1, SB (.loop body) s0 0 s1 (4 * w.length + 3) ∧ s1 rErr = [true] ∧
        ∀ r, r ≠ rIn → r ≠ rOut → r ≠ rErr → s1 r = s0 r := by
    intro w; induction w with
    | nil =>
        intro s0 hs0 hse _
        refine ⟨sbUpd s0 rErr [true], ?_, by simp, fun r _ _ hr3 => by simp [sbUpd, hr3]⟩
        have hstep : SB body s0 0 (sbUpd s0 rErr [true]) 3 := by
          have hs := sb_ifPop_empty (Bf := sbRet 0) (Bt := sbSeq1 (.push rOut true) (sbRet 1))
            hs0 (sb_seq1 (sb_push rErr true s0) (sb_ret (0 : Fin 2) _))
          simpa [hse] using hs
        exact sb_weaken (sb_loop_exit hstep) (by omega)
    | cons b tl ih =>
        intro s0 hs0 hse hn
        cases b with
        | false => simp [SATCertificate.parseUnary] at hn
        | true =>
            have htl : SATCertificate.parseUnary tl = none := by
              cases hp : SATCertificate.parseUnary tl with
              | none => rfl
              | some p => simp [SATCertificate.parseUnary, hp] at hn
            let s1 := sbUpd s0 rIn tl
            let s2 := sbUpd s1 rOut (true :: s1 rOut)
            obtain ⟨sf, hsf, hsfe, hpres⟩ := ih s2 (by simp [s2, s1, h12.symm])
              (by simp [s2, s1, h23.symm, h13.symm, hse]) htl
            refine ⟨sf, ?_, hsfe, fun r hr1 hr2 hr3 => ?_⟩
            · have hstep := sb_ifPop_true (B0 := sbSeq1 (.push rErr true) (sbRet 0)) (Bf := sbRet 0)
                hs0 (sb_seq1 (sb_push rOut true s1) (sb_ret (1 : Fin 2) s2))
              exact sb_weaken (sb_loop_step hstep hsf) (by simp only [List.length_cons]; omega)
            · rw [hpres r hr1 hr2 hr3]; simp [s2, s1, hr1, hr2]
  obtain ⟨s1, hs1, hs1_err, hpres⟩ := hloop (st rIn) st rfl herr hnone
  refine ⟨sbUpd s1 rErr [], sb_weaken (sb_seq1 hs1 (sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 1)
    hs1_err (sb_ret (1 : Fin 2) _))) (by omega),
    fun r hr1 hr2 hr3 => by simp [sbUpd, hr3, hpres r hr1 hr2 hr3]⟩

/-- Push bit `b` onto the bottom (right end) of `rDst` using scratch `scr = []` (`6 * |rDst| + 7` steps). -/
def sbPushBottom (k : Nat) (rDst scr : Fin k) (b : Bool) : StackBlock k 1 :=
  sbSeq1 (sbRevInto k rDst scr) (sbSeq1 (.push rDst b) (sbRevInto k scr rDst))

/-- `SB` specification for `sbPushBottom`: appends `[b]` to `st rDst` (`scr = []`). -/
theorem sb_pushBottom {k : Nat} {rDst scr : Fin k} (hne : rDst ≠ scr) (b : Bool)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbPushBottom k rDst scr b) st 0 (sbUpd st rDst (st rDst ++ [b]))
      (6 * (st rDst).length + 7) := by
  have e1 := sb_revInto hne st
  let s1 := sbUpd (sbUpd st rDst []) scr ((st rDst).reverse ++ st scr)
  have e2 := sb_push rDst b s1
  let s2 := sbUpd s1 rDst (b :: s1 rDst)
  have e3 := sb_revInto hne.symm s2
  let s3 := sbUpd (sbUpd s2 scr []) rDst ((s2 scr).reverse ++ s2 rDst)
  have heq : s3 = sbUpd st rDst (st rDst ++ [b]) := by
    funext i; by_cases hd : i = rDst
    · rw [hd]; simp [s3, s2, s1, hne.symm, hscr, List.reverse_reverse]
    · by_cases hs : i = scr
      · rw [hs]; simp [s3, s2, hne, hscr]
      · simp [s3, s2, s1, hd, hs]
  have hs1len : (s2 scr).length = (st rDst).length := by simp [s2, s1, hne.symm, hscr]
  rw [← heq]
  exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 e3)) (by rw [hs1len]; omega)

/-- Read the `|rIdx|`-th bit (`0`-indexed) of `rList` onto `rOut`, preserving `rList`, clearing
`rIdx`, and restoring `scr = rFlag = []`. Exit `0` when `|rIdx| < |rList|`, else exit `1`. -/
def sbGetNth (k : Nat) (rList rIdx rOut scr rFlag : Fin k) : StackBlock k 2 :=
  let body : StackBlock k 2 :=
    sbIfPop rIdx
      (sbIfPop rList (sbSeq1 (.push rFlag true) (sbRet 0))
        (sbSeq1 (.push rList false) (sbSeq1 (.push rOut false) (sbRet 0)))
        (sbSeq1 (.push rList true) (sbSeq1 (.push rOut true) (sbRet 0))))
      (sbIfPop rList (sbSeq1 (sbClear k rIdx) (sbSeq1 (.push rFlag true) (sbRet 0)))
        (sbSeq1 (.push scr false) (sbRet 1))
        (sbSeq1 (.push scr true) (sbRet 1)))
      (sbIfPop rList (sbSeq1 (sbClear k rIdx) (sbSeq1 (.push rFlag true) (sbRet 0)))
        (sbSeq1 (.push scr false) (sbRet 1))
        (sbSeq1 (.push scr true) (sbRet 1)))
  sbSeq1 (.loop body) (sbSeq1 (sbRevInto k scr rList) (sbIfPop rFlag (sbRet 0) (sbRet 1) (sbRet 1)))

local macro "sb_rw" : tactic =>
  `(tactic| repeat (first
    | rw [sbUpd_self]
    | rw [sbUpd_ne _ (by assumption)]
    | rw [sbUpd_ne _ (Ne.symm (by assumption))]))

private theorem sbGetNth_loop {k : Nat} {rList rIdx rOut scr rFlag : Fin k}
    (h12 : rList ≠ rIdx) (h13 : rList ≠ rOut) (h14 : rList ≠ scr) (h15 : rList ≠ rFlag)
    (h23 : rIdx ≠ rOut) (h24 : rIdx ≠ scr) (h25 : rIdx ≠ rFlag)
    (h34 : rOut ≠ scr) (_h35 : rOut ≠ rFlag) (h45 : scr ≠ rFlag) :
    ∀ (idx xs rev : Word) (s0 : SBState k),
      s0 rIdx = idx → s0 rList = xs → s0 scr = rev → s0 rFlag = [] →
      SB (.loop (sbIfPop rIdx
          (sbIfPop rList (sbSeq1 (.push rFlag true) (sbRet 0))
            (sbSeq1 (.push rList false) (sbSeq1 (.push rOut false) (sbRet 0)))
            (sbSeq1 (.push rList true) (sbSeq1 (.push rOut true) (sbRet 0))))
          (sbIfPop rList (sbSeq1 (sbClear k rIdx) (sbSeq1 (.push rFlag true) (sbRet 0)))
            (sbSeq1 (.push scr false) (sbRet 1))
            (sbSeq1 (.push scr true) (sbRet 1)))
          (sbIfPop rList (sbSeq1 (sbClear k rIdx) (sbSeq1 (.push rFlag true) (sbRet 0)))
            (sbSeq1 (.push scr false) (sbRet 1))
            (sbSeq1 (.push scr true) (sbRet 1))))) s0 0
        (if idx.length < xs.length then
            sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rList (xs.drop idx.length)) rOut
              (xs.getD idx.length false :: s0 rOut)) scr
              ((xs.take idx.length).reverse ++ rev)
          else
            sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rFlag [true]) rList []) scr (xs.reverse ++ rev))
        (5 * idx.length + 8) := by
  intro idx; induction idx with
  | nil =>
      intro xs rev s0 hi hx hr hf
      cases xs with
      | nil =>
          have h0 : ¬ (0 < 0) := Nat.not_lt_zero 0
          have heq : sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rFlag [true]) rList []) scr
              ([].reverse ++ rev) = sbUpd s0 rFlag [true] := by
            funext i
            by_cases hfl : i = rFlag
            · rw [hfl]; sb_rw
            · by_cases hsc : i = scr
              · rw [hsc]; sb_rw; simp only [List.reverse_nil, List.nil_append, hr]
              · by_cases hl : i = rList
                · rw [hl]; sb_rw; exact hx.symm
                · by_cases hix : i = rIdx
                  · rw [hix]; sb_rw; exact hi.symm
                  · sb_rw
          simp only [List.length_nil, h0, ↓reduceIte, heq]
          refine sb_weaken (b₁ := 4) (sb_loop_exit ?_) (by omega)
          simpa [hf] using sb_ifPop_empty hi (sb_ifPop_empty hx (sb_seq1 (sb_push rFlag true s0) (sb_ret (0 : Fin 2) _)))
      | cons b tl =>
          have hlt : ([] : Word).length < (b :: tl).length := by simp
          have heq : sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rList ((b :: tl).drop 0)) rOut
              ((b :: tl).getD 0 false :: s0 rOut)) scr (((b :: tl).take 0).reverse ++ rev) =
              sbUpd s0 rOut (b :: s0 rOut) := by
            funext i
            by_cases hsc : i = scr
            · rw [hsc]; sb_rw; simp only [List.take_zero, List.reverse_nil, List.nil_append, hr]
            · by_cases ho : i = rOut
              · rw [ho]; sb_rw; rfl
              · by_cases hl : i = rList
                · rw [hl]; sb_rw; simp only [List.drop_zero, hx]
                · by_cases hix : i = rIdx
                  · rw [hix]; sb_rw; exact hi.symm
                  · sb_rw
          simp only [List.length_nil, heq]
          cases b
          · have hrest : sbUpd (sbUpd s0 rList tl) rList (false :: sbUpd s0 rList tl rList) = s0 := by
              funext i; by_cases hl : i = rList
              · rw [hl]; sb_rw; exact hx.symm
              · sb_rw
            have hout : sbUpd (sbUpd (sbUpd s0 rList tl) rList (false :: sbUpd s0 rList tl rList))
                rOut (false :: sbUpd (sbUpd s0 rList tl) rList (false :: sbUpd s0 rList tl rList) rOut) =
                sbUpd s0 rOut (false :: s0 rOut) := by rw [hrest]
            refine sb_weaken (b₁ := 5) (sb_loop_exit ?_) (by omega)
            rw [← hout]
            exact sb_ifPop_empty hi (sb_ifPop_false hx
              (sb_seq1 (sb_push rList false (sbUpd s0 rList tl))
                (sb_seq1 (sb_push rOut false _) (sb_ret (0 : Fin 2) _))))
          · have hrest : sbUpd (sbUpd s0 rList tl) rList (true :: sbUpd s0 rList tl rList) = s0 := by
              funext i; by_cases hl : i = rList
              · rw [hl]; sb_rw; exact hx.symm
              · sb_rw
            have hout : sbUpd (sbUpd (sbUpd s0 rList tl) rList (true :: sbUpd s0 rList tl rList))
                rOut (true :: sbUpd (sbUpd s0 rList tl) rList (true :: sbUpd s0 rList tl rList) rOut) =
                sbUpd s0 rOut (true :: s0 rOut) := by rw [hrest]
            refine sb_weaken (b₁ := 5) (sb_loop_exit ?_) (by omega)
            rw [← hout]
            exact sb_ifPop_empty hi (sb_ifPop_true hx
              (sb_seq1 (sb_push rList true (sbUpd s0 rList tl))
                (sb_seq1 (sb_push rOut true _) (sb_ret (0 : Fin 2) _))))
  | cons ci tidx ih =>
      intro xs rev s0 hi hx hr hf
      cases xs with
      | nil =>
          have hnl : ¬ ((ci :: tidx).length < ([] : Word).length) := by simp
          let s1 := sbUpd s0 rIdx tidx
          have e_clr := sb_clear rIdx s1
          let s2 := sbUpd s1 rIdx []
          have e_fl := sb_push rFlag true s2
          let s3 := sbUpd s2 rFlag (true :: s2 rFlag)
          have heq : sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rFlag [true]) rList []) scr
              ([].reverse ++ rev) = s3 := by
            funext i
            by_cases hfl : i = rFlag
            · rw [hfl]; dsimp only [s3, s2, s1]; sb_rw; simp only [hf]
            · by_cases hsc : i = scr
              · rw [hsc]; dsimp only [s3, s2, s1]; sb_rw; simp only [List.reverse_nil, List.nil_append, hr]
              · by_cases hl : i = rList
                · rw [hl]; dsimp only [s3, s2, s1]; sb_rw; exact hx.symm
                · by_cases hix : i = rIdx
                  · rw [hix]; dsimp only [s3, s2, s1]; sb_rw
                  · dsimp only [s3, s2, s1]; sb_rw
          simp only [hnl, ↓reduceIte, heq]
          have hpop := sb_ifPop_empty (r := rList)
            (B0 := sbSeq1 (sbClear k rIdx) (sbSeq1 (.push rFlag true) (sbRet (0 : Fin 2))))
            (Bf := sbSeq1 (.push scr false) (sbRet (1 : Fin 2)))
            (Bt := sbSeq1 (.push scr true) (sbRet (1 : Fin 2)))
            (by simp [s1, h12.symm, hx]) (sb_seq1 e_clr (sb_seq1 e_fl (sb_ret (0 : Fin 2) s3)))
          have hs1_idx : (s1 rIdx).length = tidx.length := by
            dsimp only [s1]; rw [sbUpd_self]
          refine sb_weaken (b₁ := 1 + (1 + (2 * (s1 rIdx).length + 2 + (1 + 1))))
            (sb_loop_exit ?_) (by simp only [List.length_cons, hs1_idx]; omega)
          cases ci
          · exact sb_ifPop_false hi hpop
          · exact sb_ifPop_true hi hpop
      | cons bx tl =>
          let s1 := sbUpd s0 rIdx tidx
          let s2 := sbUpd s1 rList tl
          let s3 := sbUpd s2 scr (bx :: s2 scr)
          have hs3_idx : s3 rIdx = tidx := by
            dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h24, sbUpd_ne _ h12.symm, sbUpd_self]
          have hs3_lst : s3 rList = tl := by
            dsimp only [s3, s2]; rw [sbUpd_ne _ h14, sbUpd_self]
          have hs3_scr : s3 scr = bx :: rev := by
            dsimp only [s3, s2, s1]; rw [sbUpd_self, sbUpd_ne _ h14.symm, sbUpd_ne _ h24.symm, hr]
          have hs3_fl : s3 rFlag = [] := by
            dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h45.symm, sbUpd_ne _ h15.symm, sbUpd_ne _ h25.symm, hf]
          have hih := ih tl (bx :: rev) s3 hs3_idx hs3_lst hs3_scr hs3_fl
          have hlt_iff : (ci :: tidx).length < (bx :: tl).length ↔ tidx.length < tl.length := by
            simp only [List.length_cons, Nat.add_lt_add_iff_right]
          have hre_if : (if (ci :: tidx).length < (bx :: tl).length then
                sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rList ((bx :: tl).drop (ci :: tidx).length)) rOut
                  ((bx :: tl).getD (ci :: tidx).length false :: s0 rOut)) scr
                  (((bx :: tl).take (ci :: tidx).length).reverse ++ rev)
              else sbUpd (sbUpd (sbUpd (sbUpd s0 rIdx []) rFlag [true]) rList []) scr
                ((bx :: tl).reverse ++ rev)) =
              (if tidx.length < tl.length then
                sbUpd (sbUpd (sbUpd (sbUpd s3 rIdx []) rList (tl.drop tidx.length)) rOut
                  (tl.getD tidx.length false :: s3 rOut)) scr
                  ((tl.take tidx.length).reverse ++ (bx :: rev))
              else sbUpd (sbUpd (sbUpd (sbUpd s3 rIdx []) rFlag [true]) rList []) scr
                (tl.reverse ++ (bx :: rev))) := by
            simp only [hlt_iff]; split_ifs with hlt
            · funext i
              by_cases hsc : i = scr
              · rw [hsc]; dsimp only [s3, s2, s1]; sb_rw
                simp only [List.length_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
                  List.cons_append, List.nil_append]
              · by_cases ho : i = rOut
                · rw [ho]; dsimp only [s3, s2, s1]; sb_rw; rfl
                · by_cases hl : i = rList
                  · rw [hl]; dsimp only [s3, s2, s1]; sb_rw
                    simp only [List.length_cons, List.drop_succ_cons]
                  · by_cases hix : i = rIdx
                    · rw [hix]; dsimp only [s3, s2, s1]; sb_rw
                    · dsimp only [s3, s2, s1]; sb_rw
            · funext i
              by_cases hsc : i = scr
              · rw [hsc]; dsimp only [s3, s2, s1]; sb_rw
                simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
              · by_cases hfl : i = rFlag
                · rw [hfl]; dsimp only [s3, s2, s1]; sb_rw
                · by_cases hl : i = rList
                  · rw [hl]; dsimp only [s3, s2, s1]; sb_rw
                  · by_cases hix : i = rIdx
                    · rw [hix]; dsimp only [s3, s2, s1]; sb_rw
                    · dsimp only [s3, s2, s1]; sb_rw
          rw [hre_if]
          have hs1_l : s1 rList = bx :: tl := by dsimp only [s1]; sb_rw; exact hx
          refine sb_weaken (b₁ := 4 + (5 * tidx.length + 8))
            (sb_loop_step ?_ hih) (by simp only [List.length_cons]; omega)
          cases bx
          · cases ci
            · exact sb_weaken (sb_ifPop_false hi
                (sb_ifPop_false hs1_l (sb_seq1 (sb_push scr false s2) (sb_ret (1 : Fin 2) s3)))) (by omega)
            · exact sb_weaken (sb_ifPop_true hi
                (sb_ifPop_false hs1_l (sb_seq1 (sb_push scr false s2) (sb_ret (1 : Fin 2) s3)))) (by omega)
          · cases ci
            · exact sb_weaken (sb_ifPop_false hi
                (sb_ifPop_true hs1_l (sb_seq1 (sb_push scr true s2) (sb_ret (1 : Fin 2) s3)))) (by omega)
            · exact sb_weaken (sb_ifPop_true hi
                (sb_ifPop_true hs1_l (sb_seq1 (sb_push scr true s2) (sb_ret (1 : Fin 2) s3)))) (by omega)

/-- `SB` specification for `sbGetNth`: preserves `st rList` and restores `scr = rFlag = []`,
clearing `rIdx`. Takes exit `0` pushing `(st rList).getD |st rIdx| false` onto `rOut` when in bounds,
or exit `1` preserving `rOut` when out of bounds (`5 * |rIdx| + 3 * |rList| + 15` steps). -/
theorem sb_getNth {k : Nat} {rList rIdx rOut scr rFlag : Fin k}
    (h12 : rList ≠ rIdx) (h13 : rList ≠ rOut) (h14 : rList ≠ scr) (h15 : rList ≠ rFlag)
    (h23 : rIdx ≠ rOut) (h24 : rIdx ≠ scr) (h25 : rIdx ≠ rFlag)
    (h34 : rOut ≠ scr) (h35 : rOut ≠ rFlag) (h45 : scr ≠ rFlag)
    (st : SBState k) (hscr : st scr = []) (hfl : st rFlag = []) :
    SB (sbGetNth k rList rIdx rOut scr rFlag) st
      (if (st rIdx).length < (st rList).length then 0 else 1)
      (if (st rIdx).length < (st rList).length then
        sbUpd (sbUpd st rIdx []) rOut ((st rList).getD (st rIdx).length false :: st rOut)
      else sbUpd st rIdx [])
      (5 * (st rIdx).length + 3 * (st rList).length + 15) := by
  have e1 := sbGetNth_loop h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 (st rIdx) (st rList) [] st rfl rfl hscr hfl
  refine if hlt : (st rIdx).length < (st rList).length then ?_ else ?_
  · simp only [hlt, ↓reduceIte, List.append_nil] at e1 ⊢
    let s1 := sbUpd (sbUpd (sbUpd (sbUpd st rIdx []) rList ((st rList).drop (st rIdx).length)) rOut
      ((st rList).getD (st rIdx).length false :: st rOut)) scr ((st rList).take (st rIdx).length).reverse
    have e2 := sb_revInto h14.symm s1
    let s2 := sbUpd (sbUpd s1 scr []) rList ((s1 scr).reverse ++ s1 rList)
    have hs2_fl : s2 rFlag = [] := by
      dsimp only [s2, s1]
      rw [sbUpd_ne _ h15.symm, sbUpd_ne _ h45.symm, sbUpd_ne _ h45.symm, sbUpd_ne _ h35.symm,
        sbUpd_ne _ h15.symm, sbUpd_ne _ h25.symm, hfl]
    have e3 := sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1) hs2_fl (sb_ret (0 : Fin 2) s2)
    have hs2_eq : s2 = sbUpd (sbUpd st rIdx []) rOut
        ((st rList).getD (st rIdx).length false :: st rOut) := by
      funext i
      by_cases hl : i = rList
      · rw [hl]; dsimp only [s2, s1]; sb_rw
        simp only [List.reverse_reverse, List.take_append_drop]
      · by_cases hsc : i = scr
        · rw [hsc]; dsimp only [s2, s1]; sb_rw; exact hscr.symm
        · by_cases ho : i = rOut
          · rw [ho]; dsimp only [s2, s1]; sb_rw
          · by_cases hix : i = rIdx
            · rw [hix]; dsimp only [s2, s1]; sb_rw
            · dsimp only [s2, s1]; sb_rw
    have hs1_scr_le : (s1 scr).length ≤ (st rList).length := by
      simp only [s1, sbUpd_self, List.length_reverse, List.length_take]; omega
    have e23 := sb_seq1 e2 e3
    rw [hs2_eq] at e23
    exact sb_weaken (sb_seq1 e1 e23) (by omega)
  · simp only [hlt, ↓reduceIte, List.append_nil] at e1 ⊢
    let s1 := sbUpd (sbUpd (sbUpd (sbUpd st rIdx []) rFlag [true]) rList []) scr (st rList).reverse
    have e2 := sb_revInto h14.symm s1
    let s2 := sbUpd (sbUpd s1 scr []) rList ((s1 scr).reverse ++ s1 rList)
    have hs2_fl : s2 rFlag = [true] := by dsimp only [s2, s1]; sb_rw
    have e3 := sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 1) hs2_fl (sb_ret (1 : Fin 2) (sbUpd s2 rFlag []))
    have hs2_eq : sbUpd s2 rFlag [] = sbUpd st rIdx [] := by
      funext i
      by_cases hfl' : i = rFlag
      · rw [hfl']; sb_rw; exact hfl.symm
      · by_cases hl : i = rList
        · rw [hl]; dsimp only [s2, s1]; sb_rw; simp only [List.reverse_reverse, List.append_nil]
        · by_cases hsc : i = scr
          · rw [hsc]; dsimp only [s2, s1]; sb_rw; exact hscr.symm
          · by_cases hix : i = rIdx
            · rw [hix]; dsimp only [s2, s1]; sb_rw
            · dsimp only [s2, s1]; sb_rw
    have hs1_scr_len : (s1 scr).length = (st rList).length := by
      dsimp only [s1]; rw [sbUpd_self, List.length_reverse]
    have e23 := sb_seq1 e2 e3
    rw [hs2_eq] at e23
    exact sb_weaken (sb_seq1 e1 e23) (by rw [hs1_scr_len]; omega)

private theorem unpackPairProof_sound {z x u : Word}
    (h : unpackPairProof z = some (x, u)) : z = pairProof x u := by
  simp only [unpackPairProof, bind, Option.bind] at h
  cases hp : SATCertificate.parseUnary z with
  | none => simp [hp] at h
  | some p =>
      obtain ⟨n, rest⟩ := p
      simp only [hp] at h
      split_ifs at h with hle
      cases h
      have hz := SATCertificate.parseUnary_sound hp
      have htake : (rest.take n).length = n := List.length_take_of_le hle
      simp only [pairProof, htake, List.append_assoc, List.take_append_drop]
      exact hz

private inductive SatToken : Type where
  | falsum | neg | conj | var (i : Nat)
  deriving DecidableEq

private def satTokenEncode : SatToken → Word
  | .falsum => [false, false]
  | .neg => [false, true]
  | .conj => [true, false]
  | .var i => [true, true, true] ++ SATCertificate.unary i

private def satTokBits (w : Word) : SatToken → Word
  | .falsum => [false, false]
  | .neg => [true, false]
  | .conj => [true, true]
  | .var i => [false, w.getD i false]

private def lexSatOne : Word → Option (SatToken × Word)
  | false :: false :: xs => some (.falsum, xs)
  | false :: true :: xs => some (.neg, xs)
  | true :: false :: xs => some (.conj, xs)
  | true :: true :: true :: xs => (SATCertificate.parseUnary xs).map fun p => (.var p.1, p.2)
  | _ => none

private theorem lexSatOne_sound {xs rest : Word} {t : SatToken}
    (h : lexSatOne xs = some (t, rest)) :
    xs = satTokenEncode t ++ rest ∧ rest.length + 2 ≤ xs.length := by
  match xs with
  | false :: false :: tail =>
      cases h; exact ⟨rfl, by simp [List.length_cons]⟩
  | false :: true :: tail =>
      cases h; exact ⟨rfl, by simp [List.length_cons]⟩
  | true :: false :: tail =>
      cases h; exact ⟨rfl, by simp [List.length_cons]⟩
  | true :: true :: true :: tail =>
      dsimp only [lexSatOne] at h
      cases hp : SATCertificate.parseUnary tail with
      | none => simp [hp] at h
      | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have htail := SATCertificate.parseUnary_sound hp
          refine ⟨?_, ?_⟩
          · simp only [satTokenEncode, List.cons_append, List.nil_append, htail]
          · have hlen := congrArg List.length htail
            simp only [List.length_append, List.length_cons] at hlen ⊢
            omega
  | [] | [false] | [true] | true :: true :: [] | true :: true :: false :: _ =>
      simp [lexSatOne] at h

private def lexSatTokensAux (nw : Nat) : Nat → Word → Option (List SatToken)
  | 0, _ => none
  | _ + 1, [] => some []
  | k + 1, b :: bs =>
      match lexSatOne (b :: bs) with
      | none => none
      | some (.var i, rest) =>
          if i < nw then (lexSatTokensAux nw k rest).map (.var i :: ·) else none
      | some (t, rest) => (lexSatTokensAux nw k rest).map (t :: ·)

private theorem lexSatTokensAux_agree (nw : Nat) :
    ∀ (k₁ k₂ : Nat) (xs : Word), xs.length < k₁ → xs.length < k₂ →
      lexSatTokensAux nw k₁ xs = lexSatTokensAux nw k₂ xs := by
  intro k₁; induction k₁ with
  | zero => intro _ _ _ h; omega
  | succ k₁ ih =>
      intro k₂ xs hk₁ hk₂
      cases k₂ with
      | zero => omega
      | succ k₂ =>
          cases xs with
          | nil => rfl
          | cons b bs =>
              dsimp only [lexSatTokensAux]
              cases ho : lexSatOne (b :: bs) with
              | none => rfl
              | some p =>
                  obtain ⟨t, rest⟩ := p
                  have hlt := (lexSatOne_sound ho).2
                  cases t with
                  | var i =>
                      dsimp only
                      split_ifs
                      · rw [ih k₂ rest (by omega) (by omega)]
                      · rfl
                  | falsum | neg | conj =>
                      dsimp only
                      rw [ih k₂ rest (by omega) (by omega)]

private def lexSatTokens (nw : Nat) (xs : Word) : Option (List SatToken) :=
  lexSatTokensAux nw (xs.length + 1) xs

private theorem lexSatTokens_nil (nw : Nat) : lexSatTokens nw [] = some [] := rfl

private theorem lexSatTokens_cons (nw : Nat) (b : Bool) (bs : Word) :
    lexSatTokens nw (b :: bs) =
      match lexSatOne (b :: bs) with
      | none => none
      | some (.var i, rest) => if i < nw then (lexSatTokens nw rest).map (.var i :: ·) else none
      | some (t, rest) => (lexSatTokens nw rest).map (t :: ·) := by
  dsimp only [lexSatTokens]
  rw [lexSatTokensAux]
  cases ho : lexSatOne (b :: bs) with
  | none => rfl
  | some p =>
      obtain ⟨t, rest⟩ := p
      have hlt := (lexSatOne_sound ho).2
      have hk : rest.length < (b :: bs).length := by omega
      cases t with
      | var i =>
          dsimp only
          split_ifs
          · rw [lexSatTokensAux_agree nw (b :: bs).length (rest.length + 1) rest hk (Nat.lt_succ_self _)]
          · rfl
      | falsum | neg | conj =>
          dsimp only
          rw [lexSatTokensAux_agree nw (b :: bs).length (rest.length + 1) rest hk (Nat.lt_succ_self _)]

private def satTokWf (nw : Nat) (ts : List SatToken) : Prop :=
  ∀ t ∈ ts, match t with | .var i => i < nw | _ => True

private theorem lexSatTokens_sound (nw : Nat) :
    ∀ (N : Nat) (xs : Word) (ts : List SatToken),
      xs.length ≤ N → lexSatTokens nw xs = some ts →
      xs = ts.flatMap satTokenEncode ∧ satTokWf nw ts := by
  intro N; induction N with
  | zero =>
      intro xs ts hlen hlex
      cases xs with
      | nil => simp [lexSatTokens_nil] at hlex; subst hlex; exact ⟨rfl, fun _ hm => nomatch hm⟩
      | cons _ _ => simp at hlen
  | succ N ih =>
      intro xs ts hlen hlex
      cases xs with
      | nil => simp [lexSatTokens_nil] at hlex; subst hlex; exact ⟨rfl, fun _ hm => nomatch hm⟩
      | cons b bs =>
          rw [lexSatTokens_cons] at hlex
          cases ho : lexSatOne (b :: bs) with
          | none => simp [ho] at hlex
          | some p =>
              obtain ⟨t, rest⟩ := p
              obtain ⟨hw, hrest⟩ := lexSatOne_sound ho
              have hrestN : rest.length ≤ N := by change (b :: bs).length ≤ N + 1 at hlen; omega
              cases t with
              | var i =>
                  simp only [ho] at hlex
                  split_ifs at hlex with hi
                  cases hl : lexSatTokens nw rest with
                  | none => simp [hl] at hlex
                  | some ts' =>
                      simp only [hl, Option.map_some, Option.some.injEq] at hlex
                      subst hlex
                      obtain ⟨hr_eq, hr_wf⟩ := ih rest ts' hrestN hl
                      refine ⟨?_, ?_⟩
                      · rw [hw, hr_eq]; rfl
                      · intro t ht; cases ht with
                        | head => exact hi
                        | tail _ hm => exact hr_wf t hm
              | falsum | neg | conj =>
                  simp only [ho] at hlex
                  cases hl : lexSatTokens nw rest with
                  | none => simp [hl] at hlex
                  | some ts' =>
                      simp only [hl, Option.map_some, Option.some.injEq] at hlex
                      subst hlex
                      obtain ⟨hr_eq, hr_wf⟩ := ih rest ts' hrestN hl
                      refine ⟨?_, ?_⟩
                      · rw [hw, hr_eq]; rfl
                      · intro t' ht; cases ht with
                        | head => trivial
                        | tail _ hm => exact hr_wf t' hm

private def tokensOf {n : Nat} : Formula n → List SatToken
  | .falsum => [.falsum]
  | .neg g => .neg :: tokensOf g
  | .conj g₁ g₂ => .conj :: tokensOf g₁ ++ tokensOf g₂
  | .var i => [.var i.val]

private theorem lexSatTokens_encodeBody {n : Nat} (f : Formula n) (rest : Word) :
    lexSatTokens n (encodeBody f ++ rest) = (lexSatTokens n rest).map (tokensOf f ++ ·) := by
  induction f generalizing rest with
      | falsum =>
          change lexSatTokens n (false :: false :: rest) = _
          rw [lexSatTokens_cons]
          simp only [lexSatOne, tokensOf, List.cons_append, List.nil_append]
      | neg g ih =>
          change lexSatTokens n (false :: true :: (encodeBody g ++ rest)) = _
          rw [lexSatTokens_cons]
          simp only [lexSatOne, ih rest, Option.map_map, tokensOf, List.cons_append]
          rfl
      | conj g₁ g₂ ih₁ ih₂ =>
          change lexSatTokens n (true :: false :: (encodeBody g₁ ++ encodeBody g₂ ++ rest)) = _
          rw [lexSatTokens_cons]
          simp only [lexSatOne, List.append_assoc, ih₁ (encodeBody g₂ ++ rest), ih₂ rest,
            Option.map_map, tokensOf, List.cons_append]
          rfl
      | var i =>
          change lexSatTokens n (true :: true :: true :: (SATCertificate.unary i.val ++ rest)) = _
          rw [lexSatTokens_cons]
          simp only [lexSatOne, SATCertificate.parseUnary_append, Option.map_some, i.isLt, ↓reduceIte,
            tokensOf, List.cons_append, List.nil_append]

private def rpnEval : Word → List Bool → Option (List Bool)
  | [], stk => some stk
  | false :: b :: rest, stk => rpnEval rest (b :: stk)
  | true :: false :: rest, b :: stk => rpnEval rest ((!b) :: stk)
  | true :: true :: rest, b₁ :: b₂ :: stk => rpnEval rest ((b₁ && b₂) :: stk)
  | _, _ => none

private def rpnBuild (n : Nat) : List SatToken → List (Formula n) → Option (List (Formula n))
  | [], fstk => some fstk
  | .falsum :: ts, fstk => rpnBuild n ts (.falsum :: fstk)
  | .var i :: ts, fstk => if h : i < n then rpnBuild n ts (.var ⟨i, h⟩ :: fstk) else none
  | .neg :: ts, g :: fstk => rpnBuild n ts (.neg g :: fstk)
  | .conj :: ts, g₁ :: g₂ :: fstk => rpnBuild n ts (.conj g₁ g₂ :: fstk)
  | _, _ => none

private theorem rpnEval_iff_rpnBuild (w : Word) :
    ∀ (revTs : List SatToken) (fstk : List (Formula w.length)),
      satTokWf w.length revTs →
      rpnEval (revTs.flatMap (satTokBits w))
          (fstk.map (fun f => Formula.eval f (fun (i : Fin w.length) => w.getD i.val false))) =
        (rpnBuild w.length revTs fstk).map
          (List.map (fun f => Formula.eval f (fun (i : Fin w.length) => w.getD i.val false))) := by
  intro revTs
  induction revTs with
  | nil => intro fstk _; rfl
  | cons t ts ih =>
      intro fstk hwf
      have hwf' : satTokWf w.length ts := fun x hx => hwf x (List.mem_cons_of_mem t hx)
      cases t with
      | falsum =>
          simpa [satTokBits, rpnEval, rpnBuild, Formula.eval] using ih (.falsum :: fstk) hwf'
      | var i =>
          have hi : i < w.length := hwf (.var i) List.mem_cons_self
          simpa [satTokBits, rpnEval, rpnBuild, hi, Formula.eval] using ih (.var ⟨i, hi⟩ :: fstk) hwf'
      | neg =>
          cases fstk with
          | nil => rfl
          | cons g tl =>
              simpa [satTokBits, rpnEval, rpnBuild, Formula.eval] using ih (.neg g :: tl) hwf'
      | conj =>
          cases fstk with
          | nil => rfl
          | cons g₁ tl =>
              cases tl with
              | nil => rfl
              | cons g₂ tl2 =>
                  simpa [satTokBits, rpnEval, rpnBuild, Formula.eval] using ih (.conj g₁ g₂ :: tl2) hwf'

private theorem rpnBuild_encodeTokens {n : Nat} :
    ∀ (revTs : List SatToken) (fstk fstk' : List (Formula n)),
      rpnBuild n revTs fstk = some fstk' →
      revTs.reverse.flatMap satTokenEncode ++ fstk.flatMap encodeBody = fstk'.flatMap encodeBody := by
  intro revTs
  induction revTs with
  | nil =>
      intro fstk fstk' h
      simp [rpnBuild] at h; subst h; rfl
  | cons t ts ih =>
      intro fstk fstk' h
      cases t with
      | falsum =>
          have hs := ih (.falsum :: fstk) fstk' h
          simpa [satTokenEncode, encodeBody, List.reverse_cons, List.flatMap_append, List.append_assoc] using hs
      | var i =>
          dsimp only [rpnBuild] at h
          split_ifs at h with hi
          have hs := ih (.var ⟨i, hi⟩ :: fstk) fstk' h
          simpa [satTokenEncode, encodeBody, List.reverse_cons, List.flatMap_append, List.append_assoc] using hs
      | neg =>
          cases fstk with
          | nil => simp [rpnBuild] at h
          | cons g tl =>
              have hs := ih (.neg g :: tl) fstk' h
              simpa [satTokenEncode, encodeBody, List.reverse_cons, List.flatMap_append, List.append_assoc] using hs
      | conj =>
          cases fstk with
          | nil => simp [rpnBuild] at h
          | cons g₁ tl =>
              cases tl with
              | nil => simp [rpnBuild] at h
              | cons g₂ tl2 =>
                  have hs := ih (.conj g₁ g₂ :: tl2) fstk' h
                  simpa [satTokenEncode, encodeBody, List.reverse_cons, List.flatMap_append, List.append_assoc] using hs

private theorem rpnBuild_tokensOf {n : Nat} (f : Formula n) :
    ∀ (rest : List SatToken) (fstk : List (Formula n)),
      rpnBuild n ((tokensOf f).reverse ++ rest) fstk = rpnBuild n rest (f :: fstk) := by
  induction f with
  | falsum => intro rest fstk; rfl
  | neg g ih =>
      intro rest fstk
      simp only [tokensOf, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [ih (.neg :: rest) fstk]; rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      intro rest fstk
      simp only [tokensOf, List.reverse_cons, List.reverse_append, List.append_assoc,
        List.cons_append, List.nil_append]
      rw [ih₂ ((tokensOf g₁).reverse ++ .conj :: rest) fstk]
      rw [ih₁ (.conj :: rest) (g₂ :: fstk)]; rfl
  | var i =>
      intro rest fstk
      simp only [tokensOf, List.reverse_singleton, List.cons_append, List.nil_append,
        rpnBuild, i.isLt, ↓reduceDIte]

private theorem satTokWf_tokensOf {n : Nat} (f : Formula n) :
    satTokWf n (tokensOf f).reverse := by
  intro t ht
  have ht' := List.mem_reverse.mp ht
  clear ht
  induction f with
  | falsum => simp [tokensOf] at ht'; subst ht'; trivial
  | neg g ih =>
      simp only [tokensOf, List.mem_cons] at ht'
      rcases ht' with rfl | hg
      · trivial
      · exact ih hg
  | conj g₁ g₂ ih₁ ih₂ =>
      rcases List.mem_append.mp ht' with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · trivial
        · exact ih₁ h1'
      · exact ih₂ h2
  | var i => simp [tokensOf] at ht'; subst ht'; exact i.isLt

private theorem satPair_iff_formula_aux (xs w : Word) :
    (match lexSatTokens w.length xs with
     | none => false
     | some ts => rpnEval (ts.reverse.flatMap (satTokBits w)) [] == some [true]) = true ↔
      ∃ f : Formula w.length, xs = encodeBody f ∧ f.eval (fun i => w.getD i.val false) = true := by
  constructor
  · intro h
    cases hl : lexSatTokens w.length xs with
    | none => simp [hl] at h
    | some ts =>
        simp only [hl, beq_iff_eq] at h
        obtain ⟨hxs, hwf⟩ := lexSatTokens_sound w.length xs.length xs ts (Nat.le_refl _) hl
        have hwf_rev : satTokWf w.length ts.reverse := fun t ht =>
          hwf t (List.mem_reverse.mp ht)
        have hrel := rpnEval_iff_rpnBuild w ts.reverse [] hwf_rev
        rw [List.map_nil, h] at hrel
        cases hb : rpnBuild w.length ts.reverse [] with
        | none => simp [hb] at hrel
        | some fs =>
            simp only [hb, Option.map_some, Option.some.injEq] at hrel
            cases fs with
            | nil => simp at hrel
            | cons f tl =>
                cases tl with
                | cons _ _ => simp at hrel
                | nil =>
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrel
                    have henc := rpnBuild_encodeTokens ts.reverse [] [f] hb
                    simp only [List.reverse_reverse, List.flatMap_nil, List.append_nil, List.flatMap_cons] at henc
                    refine ⟨f, ?_, hrel.symm⟩
                    rw [hxs, henc]
  · rintro ⟨f, rfl, hf⟩
    have hl : lexSatTokens w.length (encodeBody f) = some (tokensOf f) := by
      simpa [lexSatTokens_nil, List.append_nil] using lexSatTokens_encodeBody f []
    simp only [hl, beq_iff_eq]
    have hrel := rpnEval_iff_rpnBuild w (tokensOf f).reverse [] (satTokWf_tokensOf f)
    have hbuild : rpnBuild w.length (tokensOf f).reverse [] = some [f] := by
      rw [← List.append_nil (tokensOf f).reverse, rpnBuild_tokensOf f [] []]; rfl
    change rpnEval (List.flatMap (satTokBits w) (tokensOf f).reverse)
      (([] : List (Formula w.length)).map
        (fun g => Formula.eval g (fun (i : Fin w.length) => w.getD i.val false))) = _
    rw [hrel, hbuild]
    simp only [List.map_cons, List.map_nil, Option.map_some, hf]

private theorem satPair_iff_formula (n : Nat) (xs w : Word) (hw : w.length = n) :
    (match lexSatTokens n xs with
     | none => false
     | some ts => rpnEval (ts.reverse.flatMap (satTokBits w)) [] == some [true]) = true ↔
      ∃ f : Formula n, xs = encodeBody f ∧ f.eval (fun i => w.getD i.val false) = true := by
  subst hw
  exact satPair_iff_formula_aux xs w

private theorem sbUpd_upd {k : Nat} (st : SBState k) (r : Fin k) (a b : Word) :
    sbUpd (sbUpd st r a) r b = sbUpd st r b := by
  funext i; by_cases h : i = r <;> simp [sbUpd, h]

private def sbRetLit (k : Nat) (rTok : Fin k) (b1 b2 : Bool) : StackBlock k 2 :=
  sbSeq1 (.push rTok b2) (sbSeq1 (.push rTok b1) (sbRet 1))

private theorem sb_retLit {k : Nat} (rTok : Fin k) (b1 b2 : Bool) (st : SBState k) :
    SB (sbRetLit k rTok b1 b2) st 1 (sbUpd st rTok (b1 :: b2 :: st rTok)) 3 := by
  have e1 := sb_push rTok b2 st
  have e2 := sb_push rTok b1 (sbUpd st rTok (b2 :: st rTok))
  have e3 := sb_ret (1 : Fin 2)
    (sbUpd (sbUpd st rTok (b2 :: st rTok)) rTok (b1 :: sbUpd st rTok (b2 :: st rTok) rTok))
  simpa only [sbRetLit, sbUpd_self, sbUpd_upd] using sb_seq1 e1 (sb_seq1 e2 e3)

private def sbSatTok (k : Nat) (rXs rW rTok rI rOut rScr rFlag : Fin k) : StackBlock k 2 :=
  let fail : StackBlock k 2 := sbSeq1 (.push rFlag true) (sbRet 0)
  let varBranch : StackBlock k 2 :=
    sbSeq2 (sbParseUnary k rXs rI rFlag)
      (sbSeq2 (sbGetNth k rW rI rOut rScr rFlag)
        (sbIfPop rOut fail (sbRetLit k rTok false false) (sbRetLit k rTok false true))
        fail)
      fail
  let body : StackBlock k 2 :=
    sbIfPop rXs (sbRet 0)
      (sbIfPop rXs fail (sbRetLit k rTok false false) (sbRetLit k rTok true false))
      (sbIfPop rXs fail (sbRetLit k rTok true true) (sbIfPop rXs fail fail varBranch))
  sbSeq1 (.loop body) (sbIfPop rFlag (sbRet 0) (sbRet 1) (sbRet 1))

private theorem sb_satTok {k : Nat} {rXs rW rTok rI rOut rScr rFlag : Fin k}
    (h12 : rXs ≠ rW) (h13 : rXs ≠ rTok) (h14 : rXs ≠ rI) (h15 : rXs ≠ rOut) (h16 : rXs ≠ rScr) (h17 : rXs ≠ rFlag)
    (h23 : rW ≠ rTok) (h24 : rW ≠ rI) (h25 : rW ≠ rOut) (h26 : rW ≠ rScr) (h27 : rW ≠ rFlag)
    (h34 : rTok ≠ rI) (h35 : rTok ≠ rOut) (h36 : rTok ≠ rScr) (h37 : rTok ≠ rFlag)
    (h45 : rI ≠ rOut) (h46 : rI ≠ rScr) (h47 : rI ≠ rFlag)
    (h56 : rOut ≠ rScr) (h57 : rOut ≠ rFlag) (h67 : rScr ≠ rFlag)
    (st : SBState k) (hi : st rI = []) (ho : st rOut = []) (hscr : st rScr = []) (hfl : st rFlag = []) :
    match lexSatTokens (st rW).length (st rXs) with
    | some ts =>
        SB (sbSatTok k rXs rW rTok rI rOut rScr rFlag) st 0
          (sbUpd (sbUpd st rXs []) rTok (ts.reverse.flatMap (satTokBits (st rW)) ++ st rTok))
          ((9 * (st rXs).length + 3 * (st rW).length + 32) * (st rXs).length + 4)
    | none =>
        ∃ st', SB (sbSatTok k rXs rW rTok rI rOut rScr rFlag) st 1 st'
          ((9 * (st rXs).length + 3 * (st rW).length + 32) * (st rXs).length + 4) := by
  let fail : StackBlock k 2 := sbSeq1 (.push rFlag true) (sbRet 0)
  let varBranch : StackBlock k 2 :=
    sbSeq2 (sbParseUnary k rXs rI rFlag)
      (sbSeq2 (sbGetNth k rW rI rOut rScr rFlag)
        (sbIfPop rOut fail (sbRetLit k rTok false false) (sbRetLit k rTok false true))
        fail)
      fail
  let body : StackBlock k 2 :=
    sbIfPop rXs (sbRet 0)
      (sbIfPop rXs fail (sbRetLit k rTok false false) (sbRetLit k rTok true false))
      (sbIfPop rXs fail (sbRetLit k rTok true true) (sbIfPop rXs fail fail varBranch))
  have hloop : ∀ (N : Nat) (xs revTok : Word) (s0 : SBState k),
      xs.length ≤ N → s0 rXs = xs → s0 rTok = revTok →
      s0 rI = [] → s0 rOut = [] → s0 rScr = [] → s0 rFlag = [] →
      match lexSatTokens (s0 rW).length xs with
      | some ts =>
          SB (.loop body) s0 0
            (sbUpd (sbUpd s0 rXs []) rTok (ts.reverse.flatMap (satTokBits (s0 rW)) ++ revTok))
            ((9 * xs.length + 3 * (s0 rW).length + 32) * xs.length + 2)
      | none =>
          ∃ st', SB (.loop body) s0 0 st'
            ((9 * xs.length + 3 * (s0 rW).length + 32) * xs.length + 2) ∧ ∃ tl, st' rFlag = true :: tl := by
    intro N; induction N with
    | zero =>
        intro xs revTok s0 hlen hxs htok _ _ _ _
        cases xs with
        | nil =>
            have heq : s0 = sbUpd (sbUpd s0 rXs []) rTok (([] : List SatToken).reverse.flatMap (satTokBits (s0 rW)) ++ revTok) := by
              funext i; by_cases ht : i = rTok
              · rw [ht]; sb_rw; exact htok
              · by_cases hx : i = rXs
                · rw [hx]; sb_rw; exact hxs
                · sb_rw
            rw [lexSatTokens_nil]; dsimp only
            rw [← heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty hxs (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons _ _ => simp at hlen
    | succ N ih =>
        intro xs revTok s0 hlen hxs htok hsi hso hssc hsf
        cases xs with
        | nil =>
            have heq : s0 = sbUpd (sbUpd s0 rXs []) rTok (([] : List SatToken).reverse.flatMap (satTokBits (s0 rW)) ++ revTok) := by
              funext i; by_cases ht : i = rTok
              · rw [ht]; sb_rw; exact htok
              · by_cases hx : i = rXs
                · rw [hx]; sb_rw; exact hxs
                · sb_rw
            rw [lexSatTokens_nil]; dsimp only
            rw [← heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty hxs (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons b0 rest0 =>
            let s1 := sbUpd s0 rXs rest0
            cases rest0 with
            | nil =>
                have hnone : lexSatTokens (s0 rW).length [b0] = none := by
                  cases b0 <;> simp [lexSatTokens_cons, lexSatOne]
                rw [hnone]; dsimp only
                let sf := sbUpd s1 rFlag [true]
                have hf_eq : sbUpd s1 rFlag (true :: s1 rFlag) = sf := by
                  dsimp only [sf, s1]; sb_rw; rw [hsf]
                have efail : SB fail s1 0 sf 2 := by
                  rw [← hf_eq]; exact sb_seq1 (sb_push rFlag true s1) (sb_ret (0 : Fin 2) _)
                have hloop_ex : SB (.loop body) s0 0 sf 4 := by
                  cases b0
                  · exact sb_loop_exit (sb_ifPop_false hxs (sb_ifPop_empty (by sb_rw) efail))
                  · exact sb_loop_exit (sb_ifPop_true hxs (sb_ifPop_empty (by sb_rw) efail))
                exact ⟨sf, sb_weaken hloop_ex (by simp only [List.length_cons, List.length_nil]; nlinarith),
                  [], by simp [sf]⟩
            | cons b1 rest1 =>
                let s2 := sbUpd s1 rXs rest1
                have hs2_eq : s2 = sbUpd s0 rXs rest1 := by dsimp only [s2, s1]; rw [sbUpd_upd]
                have step_rec : ∀ (tok : SatToken) (hlex1 : lexSatTokens (s0 rW).length (b0 :: b1 :: rest1) =
                    (lexSatTokens (s0 rW).length rest1).map (tok :: ·))
                    (hstep : SB body s0 1 (sbUpd s2 rTok (satTokBits (s0 rW) tok ++ revTok)) 5),
                    match lexSatTokens (s0 rW).length (b0 :: b1 :: rest1) with
                    | some ts =>
                        SB (.loop body) s0 0
                          (sbUpd (sbUpd s0 rXs []) rTok (ts.reverse.flatMap (satTokBits (s0 rW)) ++ revTok))
                          ((9 * (b0 :: b1 :: rest1).length + 3 * (s0 rW).length + 32) * (b0 :: b1 :: rest1).length + 2)
                    | none =>
                        ∃ st', SB (.loop body) s0 0 st'
                          ((9 * (b0 :: b1 :: rest1).length + 3 * (s0 rW).length + 32) * (b0 :: b1 :: rest1).length + 2) ∧
                          ∃ tl, st' rFlag = true :: tl := by
                  intro tok hlex1 hstep
                  let s3 := sbUpd s2 rTok (satTokBits (s0 rW) tok ++ revTok)
                  have hih := ih rest1 (satTokBits (s0 rW) tok ++ revTok) s3
                    (by simp only [List.length_cons] at hlen ⊢; omega)
                    (by dsimp only [s3]; rw [hs2_eq]; sb_rw)
                    (by dsimp only [s3]; sb_rw)
                    (by dsimp only [s3]; rw [hs2_eq]; sb_rw; exact hsi)
                    (by dsimp only [s3]; rw [hs2_eq]; sb_rw; exact hso)
                    (by dsimp only [s3]; rw [hs2_eq]; sb_rw; exact hssc)
                    (by dsimp only [s3]; rw [hs2_eq]; sb_rw; exact hsf)
                  have hw_eq : s3 rW = s0 rW := by dsimp only [s3]; rw [hs2_eq]; sb_rw
                  rw [hw_eq] at hih
                  rw [hlex1]
                  cases hl : lexSatTokens (s0 rW).length rest1 with
                  | none =>
                      simp only [hl, Option.map_none] at hih ⊢
                      obtain ⟨st', hst', hfl'⟩ := hih
                      refine ⟨st', sb_weaken (sb_loop_step hstep hst') ?_, hfl'⟩
                      simp only [List.length_cons]
                      nlinarith
                  | some ts =>
                      simp only [hl, Option.map_some] at hih ⊢
                      have heq_f : sbUpd (sbUpd s3 rXs []) rTok (ts.reverse.flatMap (satTokBits (s0 rW)) ++ (satTokBits (s0 rW) tok ++ revTok)) =
                          sbUpd (sbUpd s0 rXs []) rTok ((tok :: ts).reverse.flatMap (satTokBits (s0 rW)) ++ revTok) := by
                        funext i; by_cases ht : i = rTok
                        · rw [ht]; sb_rw; simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
                        · by_cases hx : i = rXs
                          · rw [hx]; sb_rw
                          · dsimp only [s3]; rw [hs2_eq]; sb_rw
                      rw [heq_f] at hih
                      refine sb_weaken (sb_loop_step hstep hih) ?_
                      simp only [List.length_cons]
                      nlinarith
                cases b0 with
                | false =>
                    cases b1 with
                    | false =>
                        have hlex1 : lexSatTokens (s0 rW).length (false :: false :: rest1) =
                            (lexSatTokens (s0 rW).length rest1).map (.falsum :: ·) := by
                          rw [lexSatTokens_cons]; rfl
                        have hstep : SB body s0 1 (sbUpd s2 rTok (satTokBits (s0 rW) .falsum ++ revTok)) 5 := by
                          have e := sb_retLit rTok false false s2
                          rw [show s2 rTok = revTok from by rw [hs2_eq]; sb_rw; exact htok] at e
                          exact sb_weaken (sb_ifPop_false hxs (sb_ifPop_false (by sb_rw) e)) (by omega)
                        exact step_rec .falsum hlex1 hstep
                    | true =>
                        have hlex1 : lexSatTokens (s0 rW).length (false :: true :: rest1) =
                            (lexSatTokens (s0 rW).length rest1).map (.neg :: ·) := by
                          rw [lexSatTokens_cons]; rfl
                        have hstep : SB body s0 1 (sbUpd s2 rTok (satTokBits (s0 rW) .neg ++ revTok)) 5 := by
                          have e := sb_retLit rTok true false s2
                          rw [show s2 rTok = revTok from by rw [hs2_eq]; sb_rw; exact htok] at e
                          exact sb_weaken (sb_ifPop_false hxs (sb_ifPop_true (by sb_rw) e)) (by omega)
                        exact step_rec .neg hlex1 hstep
                | true =>
                    cases b1 with
                    | false =>
                        have hlex1 : lexSatTokens (s0 rW).length (true :: false :: rest1) =
                            (lexSatTokens (s0 rW).length rest1).map (.conj :: ·) := by
                          rw [lexSatTokens_cons]; rfl
                        have hstep : SB body s0 1 (sbUpd s2 rTok (satTokBits (s0 rW) .conj ++ revTok)) 5 := by
                          have e := sb_retLit rTok true true s2
                          rw [show s2 rTok = revTok from by rw [hs2_eq]; sb_rw; exact htok] at e
                          exact sb_weaken (sb_ifPop_true hxs (sb_ifPop_false (by sb_rw) e)) (by omega)
                        exact step_rec .conj hlex1 hstep
                    | true =>
                        cases rest1 with
                        | nil =>
                            have hnone : lexSatTokens (s0 rW).length [true, true] = none := by
                              rw [lexSatTokens_cons]; rfl
                            rw [hnone]; dsimp only
                            let sf := sbUpd s2 rFlag [true]
                            have hf_eq : sbUpd s2 rFlag (true :: s2 rFlag) = sf := by
                              dsimp only [sf]; rw [hs2_eq]; sb_rw; rw [hsf]
                            have efail : SB fail s2 0 sf 2 := by
                              rw [← hf_eq]; exact sb_seq1 (sb_push rFlag true s2) (sb_ret (0 : Fin 2) _)
                            have hloop_ex : SB (.loop body) s0 0 sf 5 :=
                              sb_loop_exit (sb_ifPop_true hxs (sb_ifPop_true (by sb_rw) (sb_ifPop_empty (by sb_rw) efail)))
                            exact ⟨sf, sb_weaken hloop_ex (by simp [List.length_cons]; nlinarith), [], by simp [sf]⟩
                        | cons b2 rest2 =>
                            let s3 := sbUpd s2 rXs rest2
                            have hs3_eq : s3 = sbUpd s0 rXs rest2 := by dsimp only [s3]; rw [hs2_eq, sbUpd_upd]
                            cases b2 with
                            | false =>
                                have hnone : lexSatTokens (s0 rW).length (true :: true :: false :: rest2) = none := by
                                  rw [lexSatTokens_cons]; rfl
                                rw [hnone]; dsimp only
                                let sf := sbUpd s3 rFlag [true]
                                have hf_eq : sbUpd s3 rFlag (true :: s3 rFlag) = sf := by
                                  dsimp only [sf]; rw [hs3_eq]; sb_rw; rw [hsf]
                                have efail : SB fail s3 0 sf 2 := by
                                  rw [← hf_eq]; exact sb_seq1 (sb_push rFlag true s3) (sb_ret (0 : Fin 2) _)
                                have hloop_ex : SB (.loop body) s0 0 sf 5 :=
                                  sb_loop_exit (sb_ifPop_true hxs (sb_ifPop_true (by sb_rw) (sb_ifPop_false (by sb_rw) efail)))
                                exact ⟨sf, sb_weaken hloop_ex (by simp [List.length_cons]; nlinarith), [], by simp [sf]⟩
                            | true =>
                                have hs3_xs : s3 rXs = rest2 := by dsimp only [s3]; sb_rw
                                have hs3_fl : s3 rFlag = [] := by rw [hs3_eq]; sb_rw; exact hsf
                                cases hp : SATCertificate.parseUnary rest2 with
                                | none =>
                                    have hnone : lexSatTokens (s0 rW).length (true :: true :: true :: rest2) = none := by
                                      rw [lexSatTokens_cons]; simp [lexSatOne, hp]
                                    rw [hnone]; dsimp only
                                    obtain ⟨su, hsu, _⟩ := sb_parseUnary_none h14 h17 h47 s3
                                      (by rw [hs3_xs]; exact hp) hs3_fl
                                    let sf := sbUpd su rFlag (true :: su rFlag)
                                    have efail : SB fail su 0 sf 2 :=
                                      sb_seq1 (sb_push rFlag true su) (sb_ret (0 : Fin 2) sf)
                                    have evb : SB varBranch s3 0 sf (4 * rest2.length + 5 + 2) := by
                                      rw [← hs3_xs]
                                      exact sb_seq2_1 hsu efail
                                    have hloop_ex : SB (.loop body) s0 0 sf (4 * rest2.length + 10) :=
                                      sb_weaken (sb_loop_exit (sb_ifPop_true hxs (sb_ifPop_true (by sb_rw)
                                        (sb_ifPop_true (by sb_rw) evb)))) (by omega)
                                    refine ⟨sf, sb_weaken hloop_ex ?_, su rFlag, by dsimp only [sf]; sb_rw⟩
                                    simp only [List.length_cons]; nlinarith
                                | some p =>
                                    obtain ⟨idx, tl⟩ := p
                                    have hrest2_eq : rest2 = SATCertificate.unary idx ++ tl := SATCertificate.parseUnary_sound hp
                                    have epu := sb_parseUnary_some h14 h17 h47 s3 (by rw [hs3_xs, hrest2_eq]) hs3_fl
                                    let s4 := sbUpd (sbUpd s3 rXs tl) rI (List.replicate idx true ++ s3 rI)
                                    have hs4_i : s4 rI = List.replicate idx true := by
                                      dsimp only [s4]; rw [hs3_eq]; sb_rw; simp [hsi]
                                    have hs4_w : s4 rW = s0 rW := by dsimp only [s4]; rw [hs3_eq]; sb_rw
                                    have hs4_xs : s4 rXs = tl := by dsimp only [s4]; rw [hs3_eq]; sb_rw
                                    have hs4_tok : s4 rTok = revTok := by dsimp only [s4]; rw [hs3_eq]; sb_rw; exact htok
                                    have hs4_out : s4 rOut = [] := by dsimp only [s4]; rw [hs3_eq]; sb_rw; exact hso
                                    have hs4_scr : s4 rScr = [] := by dsimp only [s4]; rw [hs3_eq]; sb_rw; exact hssc
                                    have hs4_fl : s4 rFlag = [] := by dsimp only [s4]; rw [hs3_eq]; sb_rw; exact hsf
                                    have egn := sb_getNth h24 h25 h26 h27 h45 h46 h47 h56 h57 h67 s4 hs4_scr hs4_fl
                                    have hlen_i : (s4 rI).length = idx := by rw [hs4_i, List.length_replicate]
                                    rw [hlen_i, hs4_w] at egn
                                    have hidx_le : idx + tl.length ≤ rest2.length := by
                                      have := congrArg List.length hrest2_eq
                                      simp only [List.length_append, SATCertificate.unary_length] at this
                                      omega
                                    by_cases hlt : idx < (s0 rW).length
                                    · simp only [hlt, ↓reduceIte] at egn
                                      let s5 := sbUpd (sbUpd s4 rI []) rOut ((s0 rW).getD idx false :: s4 rOut)
                                      let bit := (s0 rW).getD idx false
                                      have hs5_out : s5 rOut = bit :: [] := by dsimp only [s5, bit]; sb_rw; rw [hs4_out]
                                      let s6 := sbUpd s5 rOut []
                                      have hs6_eq : s6 = sbUpd (sbUpd s0 rXs tl) rI [] := by
                                        funext i
                                        by_cases ho' : i = rOut
                                        · rw [ho']; dsimp only [s6]; sb_rw; exact hso.symm
                                        · by_cases hi' : i = rI
                                          · rw [hi']; dsimp only [s6, s5]; sb_rw
                                          · by_cases hx' : i = rXs
                                            · rw [hx']; dsimp only [s6, s5, s4]; rw [hs3_eq]; sb_rw
                                            · dsimp only [s6, s5, s4]; rw [hs3_eq]; sb_rw
                                      have hs6_tok : s6 rTok = revTok := by rw [hs6_eq]; sb_rw; exact htok
                                      let s7 := sbUpd s6 rTok (satTokBits (s0 rW) (.var idx) ++ revTok)
                                      have hstep : SB body s0 1 s7 (9 * idx + 3 * (s0 rW).length + 28) := by
                                        have e_lit : SB (sbIfPop rOut fail (sbRetLit k rTok false false) (sbRetLit k rTok false true))
                                            s5 1 s7 4 := by
                                          cases hb : bit with
                                          | false =>
                                              have hs5_f : s5 rOut = false :: [] := by rw [hs5_out, hb]
                                              have hbits : satTokBits (s0 rW) (.var idx) = [false, false] := by
                                                dsimp only [satTokBits, bit] at hb ⊢; rw [hb]
                                              have er := sb_retLit rTok false false s6
                                              rw [hs6_tok] at er
                                              refine sb_ifPop_false (b := 3) (B0 := fail)
                                                (Bt := sbRetLit k rTok false true) hs5_f ?_
                                              simpa only [s7, hbits, s6, List.cons_append, List.nil_append] using er
                                          | true =>
                                              have hs5_t : s5 rOut = true :: [] := by rw [hs5_out, hb]
                                              have hbits : satTokBits (s0 rW) (.var idx) = [false, true] := by
                                                dsimp only [satTokBits, bit] at hb ⊢; rw [hb]
                                              have er := sb_retLit rTok false true s6
                                              rw [hs6_tok] at er
                                              refine sb_ifPop_true (b := 3) (B0 := fail)
                                                (Bf := sbRetLit k rTok false false) hs5_t ?_
                                              simpa only [s7, hbits, s6, List.cons_append, List.nil_append] using er
                                        have evb : SB varBranch s3 1 s7 (4 * idx + 5 + (5 * idx + 3 * (s0 rW).length + 15 + 4)) :=
                                          sb_seq2_0 epu (sb_seq2_0 egn e_lit)
                                        exact sb_weaken (sb_ifPop_true hxs (sb_ifPop_true (by sb_rw) (sb_ifPop_true (by sb_rw) evb)))
                                          (by omega)
                                      have hlex1 : lexSatTokens (s0 rW).length (true :: true :: true :: rest2) =
                                          (lexSatTokens (s0 rW).length tl).map (.var idx :: ·) := by
                                        rw [lexSatTokens_cons]; simp [lexSatOne, hp, hlt]
                                      have hih := ih tl (satTokBits (s0 rW) (.var idx) ++ revTok) s7
                                        (by simp only [List.length_cons] at hlen ⊢; omega)
                                        (by dsimp only [s7]; rw [hs6_eq]; sb_rw)
                                        (by dsimp only [s7]; sb_rw)
                                        (by dsimp only [s7]; rw [hs6_eq]; sb_rw)
                                        (by dsimp only [s7]; rw [hs6_eq]; sb_rw; exact hso)
                                        (by dsimp only [s7]; rw [hs6_eq]; sb_rw; exact hssc)
                                        (by dsimp only [s7]; rw [hs6_eq]; sb_rw; exact hsf)
                                      have hs7_w : s7 rW = s0 rW := by dsimp only [s7]; rw [hs6_eq]; sb_rw
                                      rw [hs7_w] at hih
                                      rw [hlex1]
                                      cases hltl : lexSatTokens (s0 rW).length tl with
                                      | none =>
                                          simp only [hltl, Option.map_none] at hih ⊢
                                          obtain ⟨st', hst', hfl'⟩ := hih
                                          refine ⟨st', sb_weaken (sb_loop_step hstep hst') ?_, hfl'⟩
                                          simp only [List.length_cons]
                                          nlinarith
                                      | some ts =>
                                          simp only [hltl, Option.map_some] at hih ⊢
                                          have heq_f : sbUpd (sbUpd s7 rXs []) rTok
                                              (ts.reverse.flatMap (satTokBits (s0 rW)) ++ (satTokBits (s0 rW) (.var idx) ++ revTok)) =
                                              sbUpd (sbUpd s0 rXs []) rTok
                                                ((SatToken.var idx :: ts).reverse.flatMap (satTokBits (s0 rW)) ++ revTok) := by
                                            funext i; by_cases ht : i = rTok
                                            · rw [ht]; sb_rw
                                              simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons,
                                                List.flatMap_nil, List.append_nil, List.append_assoc]
                                            · by_cases hx : i = rXs
                                              · rw [hx]; sb_rw
                                              · by_cases hi' : i = rI
                                                · rw [hi']; dsimp only [s7]; rw [hs6_eq]; sb_rw; exact hsi.symm
                                                · dsimp only [s7]; rw [hs6_eq]; sb_rw
                                          rw [heq_f] at hih
                                          refine sb_weaken (sb_loop_step hstep hih) ?_
                                          simp only [List.length_cons]
                                          nlinarith
                                    · simp only [hlt, ↓reduceIte] at egn
                                      have hnone : lexSatTokens (s0 rW).length (true :: true :: true :: rest2) = none := by
                                        rw [lexSatTokens_cons]; simp [lexSatOne, hp, hlt]
                                      rw [hnone]; dsimp only
                                      let s5 := sbUpd s4 rI []
                                      have hs5_fl : s5 rFlag = [] := by dsimp only [s5]; sb_rw; exact hs4_fl
                                      let sf := sbUpd s5 rFlag [true]
                                      have efail : SB fail s5 0 sf 2 := by
                                        have ep := sb_push rFlag true s5
                                        rw [hs5_fl] at ep
                                        exact sb_seq1 ep (sb_ret (0 : Fin 2) sf)
                                      have evb : SB varBranch s3 0 sf (4 * idx + 5 + (5 * idx + 3 * (s0 rW).length + 15 + 2)) :=
                                        sb_seq2_0 epu (sb_seq2_1 egn efail)
                                      have hloop_ex : SB (.loop body) s0 0 sf (9 * idx + 3 * (s0 rW).length + 25) :=
                                        sb_weaken (sb_loop_exit (sb_ifPop_true hxs (sb_ifPop_true (by sb_rw) (sb_ifPop_true (by sb_rw) evb)))) (by omega)
                                      refine ⟨sf, sb_weaken hloop_ex ?_, [], by simp [sf]⟩
                                      simp only [List.length_cons]; nlinarith
  have e_loop := hloop (st rXs).length (st rXs) (st rTok) st (Nat.le_refl _) rfl rfl hi ho hscr hfl
  cases hl : lexSatTokens (st rW).length (st rXs) with
  | none =>
      simp only [hl] at e_loop ⊢
      obtain ⟨st', hst', tl, htl⟩ := e_loop
      exact ⟨sbUpd st' rFlag tl, sb_weaken (sb_seq1 hst'
        (sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 1) htl (sb_ret (1 : Fin 2) _))) (by omega)⟩
  | some ts =>
      simp only [hl] at e_loop ⊢
      have hs1_fl : sbUpd (sbUpd st rXs []) rTok (ts.reverse.flatMap (satTokBits (st rW)) ++ st rTok) rFlag = [] := by
        sb_rw; exact hfl
      exact sb_weaken (sb_seq1 e_loop (sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1) hs1_fl
        (sb_ret (0 : Fin 2) _))) (by omega)

private def sbRpnEval (k : Nat) (rTok rStk rFlag : Fin k) : StackBlock k 2 :=
  let fail : StackBlock k 2 := sbSeq1 (.push rFlag true) (sbRet 0)
  let body : StackBlock k 2 :=
    sbIfPop rTok (sbRet 0)
      (sbIfPop rTok fail
        (sbSeq1 (.push rStk false) (sbRet 1))
        (sbSeq1 (.push rStk true) (sbRet 1)))
      (sbIfPop rTok fail
        (sbIfPop rStk fail
          (sbSeq1 (.push rStk true) (sbRet 1))
          (sbSeq1 (.push rStk false) (sbRet 1)))
        (sbIfPop rStk fail
          (sbIfPop rStk fail
            (sbSeq1 (.push rStk false) (sbRet 1))
            (sbSeq1 (.push rStk false) (sbRet 1)))
          (sbIfPop rStk fail
            (sbSeq1 (.push rStk false) (sbRet 1))
            (sbSeq1 (.push rStk true) (sbRet 1)))))
  sbSeq1 (.loop body)
    (sbIfPop rFlag
      (sbIfPop rStk (sbRet 0) (sbRet 0)
        (sbIfPop rStk (sbRet 1) (sbRet 0) (sbRet 0)))
      (sbRet 0) (sbRet 0))

private theorem sb_rpnEval {k : Nat} {rTok rStk rFlag : Fin k}
    (h12 : rTok ≠ rStk) (h13 : rTok ≠ rFlag) (h23 : rStk ≠ rFlag)
    (st : SBState k) (hfl : st rFlag = []) :
    ∃ st', SB (sbRpnEval k rTok rStk rFlag) st
      (if rpnEval (st rTok) (st rStk) == some [true] then 1 else 0)
      st' (4 * (st rTok).length + 6) := by
  let fail : StackBlock k 2 := sbSeq1 (.push rFlag true) (sbRet 0)
  let body : StackBlock k 2 :=
    sbIfPop rTok (sbRet 0)
      (sbIfPop rTok fail
        (sbSeq1 (.push rStk false) (sbRet 1))
        (sbSeq1 (.push rStk true) (sbRet 1)))
      (sbIfPop rTok fail
        (sbIfPop rStk fail
          (sbSeq1 (.push rStk true) (sbRet 1))
          (sbSeq1 (.push rStk false) (sbRet 1)))
        (sbIfPop rStk fail
          (sbIfPop rStk fail
            (sbSeq1 (.push rStk false) (sbRet 1))
            (sbSeq1 (.push rStk false) (sbRet 1)))
          (sbIfPop rStk fail
            (sbSeq1 (.push rStk false) (sbRet 1))
            (sbSeq1 (.push rStk true) (sbRet 1)))))
  have hloop : ∀ (N : Nat) (tok stk : Word) (s0 : SBState k),
      tok.length ≤ N → s0 rTok = tok → s0 rStk = stk → s0 rFlag = [] →
      match rpnEval tok stk with
      | some res =>
          SB (.loop body) s0 0 (sbUpd (sbUpd s0 rTok []) rStk res) (4 * tok.length + 2)
      | none =>
          ∃ st', SB (.loop body) s0 0 st' (4 * tok.length + 2) ∧ ∃ tl, st' rFlag = true :: tl := by
    intro N; induction N with
    | zero =>
        intro tok stk s0 hlen htok hstk _
        cases tok with
        | nil =>
            have heq : sbUpd (sbUpd s0 rTok []) rStk stk = s0 := by
              funext i; by_cases hs : i = rStk
              · rw [hs]; sb_rw; exact hstk.symm
              · by_cases ht : i = rTok
                · rw [ht]; sb_rw; exact htok.symm
                · sb_rw
            rw [rpnEval]; dsimp only; rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty htok (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons _ _ => simp at hlen
    | succ N ih =>
        intro tok stk s0 hlen htok hstk hsf
        cases tok with
        | nil =>
            have heq : sbUpd (sbUpd s0 rTok []) rStk stk = s0 := by
              funext i; by_cases hs : i = rStk
              · rw [hs]; sb_rw; exact hstk.symm
              · by_cases ht : i = rTok
                · rw [ht]; sb_rw; exact htok.symm
                · sb_rw
            rw [rpnEval]; dsimp only; rw [heq]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty htok (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons b0 rest0 =>
            let s1 := sbUpd s0 rTok rest0
            cases rest0 with
            | nil =>
                have hn : rpnEval [b0] stk = none := by cases b0 <;> rfl
                rw [hn]; dsimp only
                let sf := sbUpd s1 rFlag [true]
                have efail : SB fail s1 0 sf 2 := by
                  have ep := sb_push rFlag true s1
                  rw [show s1 rFlag = [] from by dsimp only [s1]; sb_rw; exact hsf] at ep
                  exact sb_seq1 ep (sb_ret (0 : Fin 2) sf)
                have hloop_ex : SB (.loop body) s0 0 sf 4 := by
                  cases b0
                  · exact sb_loop_exit (sb_ifPop_false htok (sb_ifPop_empty (by sb_rw) efail))
                  · exact sb_loop_exit (sb_ifPop_true htok (sb_ifPop_empty (by sb_rw) efail))
                exact ⟨sf, sb_weaken hloop_ex (by simp only [List.length_cons, List.length_nil]; nlinarith),
                  [], by simp [sf]⟩
            | cons b1 rest1 =>
                let s2 := sbUpd s1 rTok rest1
                have hs2_eq : s2 = sbUpd s0 rTok rest1 := by dsimp only [s2, s1]; rw [sbUpd_upd]
                have hs2_fl : s2 rFlag = [] := by rw [hs2_eq]; sb_rw; exact hsf
                have hs2_stk : s2 rStk = stk := by rw [hs2_eq]; sb_rw; exact hstk
                have hs2_tok : s2 rTok = rest1 := by rw [hs2_eq]; sb_rw
                have rec_step : ∀ (stk' : Word) (hstp : SB body s0 1 (sbUpd s2 rStk stk') 7),
                    match rpnEval rest1 stk' with
                    | some res => SB (.loop body) s0 0 (sbUpd (sbUpd s0 rTok []) rStk res) (4 * (b0 :: b1 :: rest1).length + 2)
                    | none => ∃ st', SB (.loop body) s0 0 st' (4 * (b0 :: b1 :: rest1).length + 2) ∧ ∃ tl, st' rFlag = true :: tl := by
                  intro stk' hstp
                  let s3 := sbUpd s2 rStk stk'
                  have hih := ih rest1 stk' s3 (by simp only [List.length_cons] at hlen ⊢; omega)
                    (by dsimp only [s3]; sb_rw; exact hs2_tok)
                    (by dsimp only [s3]; sb_rw)
                    (by dsimp only [s3]; sb_rw; exact hs2_fl)
                  cases hr : rpnEval rest1 stk' with
                  | none =>
                      simp only [hr] at hih ⊢
                      obtain ⟨st', hst', hfl'⟩ := hih
                      exact ⟨st', sb_weaken (sb_loop_step hstp hst') (by simp only [List.length_cons]; omega), hfl'⟩
                  | some res =>
                      simp only [hr] at hih ⊢
                      have heq : sbUpd (sbUpd s3 rTok []) rStk res = sbUpd (sbUpd s0 rTok []) rStk res := by
                        funext i; by_cases hs : i = rStk
                        · rw [hs]; sb_rw
                        · by_cases ht : i = rTok
                          · rw [ht]; sb_rw
                          · dsimp only [s3]; rw [hs2_eq]; sb_rw
                      rw [heq] at hih
                      exact sb_weaken (sb_loop_step hstp hih) (by simp only [List.length_cons]; omega)
                cases b0 with
                | false =>
                    rw [rpnEval]
                    have e := sb_seq1 (sb_push rStk b1 s2) (sb_ret (1 : Fin 2) _)
                    rw [hs2_stk] at e
                    have hstp : SB body s0 1 (sbUpd s2 rStk (b1 :: stk)) 7 := by
                      cases b1
                      · exact sb_weaken (sb_ifPop_false htok (sb_ifPop_false (by sb_rw) e)) (by omega)
                      · exact sb_weaken (sb_ifPop_false htok (sb_ifPop_true (by sb_rw) e)) (by omega)
                    exact rec_step (b1 :: stk) hstp
                | true =>
                    cases b1 with
                    | false =>
                        cases stk with
                        | nil =>
                            have hr : rpnEval (true :: false :: rest1) [] = none := rfl
                            rw [hr]; dsimp only
                            let sf := sbUpd s2 rFlag [true]
                            have efail : SB fail s2 0 sf 2 := by
                              have ep := sb_push rFlag true s2; rw [hs2_fl] at ep
                              exact sb_seq1 ep (sb_ret (0 : Fin 2) sf)
                            exact ⟨sf, sb_weaken (sb_loop_exit (sb_ifPop_true htok
                              (sb_ifPop_false (by sb_rw) (sb_ifPop_empty hs2_stk efail))))
                              (by simp [List.length_cons]; omega), [], by simp [sf]⟩
                        | cons sv tl =>
                            rw [rpnEval]
                            let s3 := sbUpd s2 rStk tl
                            have hstp : SB body s0 1 (sbUpd s2 rStk ((!sv) :: tl)) 7 := by
                              have ep := sb_push rStk (!sv) s3
                              have heq3 : sbUpd s3 rStk ((!sv) :: s3 rStk) = sbUpd s2 rStk ((!sv) :: tl) := by
                                dsimp only [s3]; rw [sbUpd_self, sbUpd_upd]
                              rw [heq3] at ep
                              cases sv
                              · exact sb_weaken (sb_ifPop_true htok (sb_ifPop_false (by sb_rw)
                                  (sb_ifPop_false hs2_stk (sb_seq1 ep (sb_ret (1 : Fin 2) _))))) (by omega)
                              · exact sb_weaken (sb_ifPop_true htok (sb_ifPop_false (by sb_rw)
                                  (sb_ifPop_true hs2_stk (sb_seq1 ep (sb_ret (1 : Fin 2) _))))) (by omega)
                            exact rec_step ((!sv) :: tl) hstp
                    | true =>
                        cases stk with
                        | nil =>
                            have hr : rpnEval (true :: true :: rest1) [] = none := rfl
                            rw [hr]; dsimp only
                            let sf := sbUpd s2 rFlag [true]
                            have efail : SB fail s2 0 sf 2 := by
                              have ep := sb_push rFlag true s2; rw [hs2_fl] at ep
                              exact sb_seq1 ep (sb_ret (0 : Fin 2) sf)
                            exact ⟨sf, sb_weaken (sb_loop_exit (sb_ifPop_true htok
                              (sb_ifPop_true (by sb_rw) (sb_ifPop_empty hs2_stk efail))))
                              (by simp [List.length_cons]; omega), [], by simp [sf]⟩
                        | cons s1v tl1 =>
                            cases tl1 with
                            | nil =>
                                have hr : rpnEval (true :: true :: rest1) [s1v] = none := rfl
                                rw [hr]; dsimp only
                                let s3 := sbUpd s2 rStk []
                                have hs3_fl : s3 rFlag = [] := by dsimp only [s3]; sb_rw; exact hs2_fl
                                have hs3_stk : s3 rStk = [] := by dsimp only [s3]; sb_rw
                                let sf := sbUpd s3 rFlag [true]
                                have efail : SB fail s3 0 sf 2 := by
                                  have ep := sb_push rFlag true s3; rw [hs3_fl] at ep
                                  exact sb_seq1 ep (sb_ret (0 : Fin 2) sf)
                                have hloop_ex : SB (.loop body) s0 0 sf 6 := by
                                  cases s1v
                                  · exact sb_loop_exit (sb_ifPop_true htok (sb_ifPop_true (by sb_rw) (sb_ifPop_false hs2_stk (sb_ifPop_empty hs3_stk efail))))
                                  · exact sb_loop_exit (sb_ifPop_true htok (sb_ifPop_true (by sb_rw) (sb_ifPop_true hs2_stk (sb_ifPop_empty hs3_stk efail))))
                                exact ⟨sf, sb_weaken hloop_ex (by simp only [List.length_cons]; nlinarith),
                                  [], by simp [sf]⟩
                            | cons s2v tl2 =>
                                rw [rpnEval]
                                let s3 := sbUpd s2 rStk (s2v :: tl2)
                                let s4 := sbUpd s3 rStk tl2
                                have hs3_stk : s3 rStk = s2v :: tl2 := by dsimp only [s3]; sb_rw
                                have ep := sb_push rStk (s1v && s2v) s4
                                have heq4 : sbUpd s4 rStk ((s1v && s2v) :: s4 rStk) = sbUpd s2 rStk ((s1v && s2v) :: tl2) := by
                                  dsimp only [s4, s3]; rw [sbUpd_self, sbUpd_upd, sbUpd_upd]
                                rw [heq4] at ep
                                have e_fin := sb_seq1 ep (sb_ret (1 : Fin 2) _)
                                have hstp : SB body s0 1 (sbUpd s2 rStk ((s1v && s2v) :: tl2)) 7 := by
                                  cases s1v <;> cases s2v
                                  · exact sb_weaken (sb_ifPop_true htok (sb_ifPop_true (by sb_rw) (sb_ifPop_false hs2_stk (sb_ifPop_false hs3_stk e_fin)))) (by omega)
                                  · exact sb_weaken (sb_ifPop_true htok (sb_ifPop_true (by sb_rw) (sb_ifPop_false hs2_stk (sb_ifPop_true hs3_stk e_fin)))) (by omega)
                                  · exact sb_weaken (sb_ifPop_true htok (sb_ifPop_true (by sb_rw) (sb_ifPop_true hs2_stk (sb_ifPop_false hs3_stk e_fin)))) (by omega)
                                  · exact sb_weaken (sb_ifPop_true htok (sb_ifPop_true (by sb_rw) (sb_ifPop_true hs2_stk (sb_ifPop_true hs3_stk e_fin)))) (by omega)
                                exact rec_step ((s1v && s2v) :: tl2) hstp
  have e_loop := hloop (st rTok).length (st rTok) (st rStk) st (Nat.le_refl _) rfl rfl hfl
  cases hr : rpnEval (st rTok) (st rStk) with
  | none =>
      simp only [hr] at e_loop ⊢
      obtain ⟨st', hst', tl, htl⟩ := e_loop
      exact ⟨sbUpd st' rFlag tl, sb_weaken (sb_seq1 hst'
        (sb_ifPop_true (B0 := sbIfPop rStk (sbRet 0) (sbRet 0) (sbIfPop rStk (sbRet 1) (sbRet 0) (sbRet 0)))
          (Bf := sbRet 0) htl (sb_ret (0 : Fin 2) _))) (by omega)⟩
  | some res =>
      simp only [hr] at e_loop ⊢
      let s1 := sbUpd (sbUpd st rTok []) rStk res
      have hs1_fl : s1 rFlag = [] := by dsimp only [s1]; sb_rw; exact hfl
      cases res with
      | nil =>
          exact ⟨s1, sb_weaken (sb_seq1 e_loop (sb_ifPop_empty hs1_fl
            (sb_ifPop_empty (show s1 rStk = [] by dsimp only [s1]; sb_rw) (sb_ret (0 : Fin 2) s1)))) (by omega)⟩
      | cons b tl =>
          let s2 := sbUpd s1 rStk tl
          cases b with
          | false =>
              exact ⟨s2, sb_weaken (sb_seq1 e_loop (sb_ifPop_empty hs1_fl
                (sb_ifPop_false (show s1 rStk = false :: tl by dsimp only [s1]; sb_rw)
                  (sb_ret (0 : Fin 2) s2)))) (by omega)⟩
          | true =>
              cases tl with
              | nil =>
                  exact ⟨s2, sb_weaken (sb_seq1 e_loop (sb_ifPop_empty hs1_fl
                    (sb_ifPop_true (show s1 rStk = [true] by dsimp only [s1]; sb_rw)
                      (sb_ifPop_empty (show s2 rStk = [] by dsimp only [s2]; sb_rw)
                        (sb_ret (1 : Fin 2) s2))))) (by omega)⟩
              | cons b2 tl2 =>
                  let s3 := sbUpd s2 rStk tl2
                  cases b2
                  · exact ⟨s3, sb_weaken (sb_seq1 e_loop (sb_ifPop_empty hs1_fl
                      (sb_ifPop_true (show s1 rStk = true :: false :: tl2 by dsimp only [s1]; sb_rw)
                        (sb_ifPop_false (show s2 rStk = false :: tl2 by dsimp only [s2]; sb_rw)
                          (sb_ret (0 : Fin 2) s3))))) (by omega)⟩
                  · exact ⟨s3, sb_weaken (sb_seq1 e_loop (sb_ifPop_empty hs1_fl
                      (sb_ifPop_true (show s1 rStk = true :: true :: tl2 by dsimp only [s1]; sb_rw)
                        (sb_ifPop_true (show s2 rStk = true :: tl2 by dsimp only [s2]; sb_rw)
                          (sb_ret (0 : Fin 2) s3))))) (by omega)⟩

private def sbSatWord : StackBlock 12 2 :=
  sbSeq2 (sbUnpackPair 12 0 1 2 10)
    (sbSeq2 (sbParseUnary 12 1 3 9)
      (sbSeq1 (sbPushLenOnes 12 2 4 10)
        (sbSeq3 (sbCmpWords 12 3 4 11)
          (sbSeq2 (sbSatTok 12 1 2 5 7 8 10 9)
            (sbRpnEval 12 5 6 9)
            (sbRet 0))
          (sbRet 0) (sbRet 0)))
      (sbRet 0))
    (sbRet 0)

private def satWordPacketAns (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (x, w) =>
      match SATCertificate.parseUnary x with
      | none => false
      | some (n, body) =>
          if w.length == n then
            match lexSatTokens n body with
            | none => false
            | some ts => rpnEval (ts.reverse.flatMap (satTokBits w)) [] == some [true]
          else false

/-- Genuine uniform clocked-`BinaryMachine` `NP` membership of `SATCertificate.satWord`
(verified via tokenized RPN formula evaluation in quadratic time, choice-free). -/
theorem satWord_inBM_NP : InBM_NP SATCertificate.satWord := by
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ pkt : Word, bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (satWordPacketAns pkt) := by
    refine sb_poly (by omega : 0 < 12) sbSatWord satWordPacketAns 80 2 fun pkt => ?_
    let st0 : SBState 12 := fun i => if i.val = 0 then pkt else []
    have hst0 : ∀ i : Fin 12, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    cases hunp : unpackPairProof pkt with
    | none =>
        simp only [satWordPacketAns, hunp, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨st1, hsb1, _⟩ := @sb_unpackPair_none 12 0 1 2 10 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) pkt st0 rfl (hst0 1 (by decide)) (hst0 2 (by decide))
          (hst0 10 (by decide)) hunp
        exact ⟨st1, sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) (by nlinarith)⟩
    | some p =>
        obtain ⟨x, w⟩ := p
        have hpkt_eq : pkt = pairProof x w := unpackPairProof_sound hunp
        have hlen_sum : x.length + w.length ≤ pkt.length := by
          rw [hpkt_eq]; simp only [pairProof, List.length_append, SATCertificate.unary_length]; omega
        have e1 := @sb_unpackPair_some 12 0 1 2 10 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) x w st0 hpkt_eq (hst0 1 (by decide)) (hst0 2 (by decide))
          (hst0 10 (by decide))
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 1 x) 2 w
        have hs1 : ∀ i : Fin 12, i.val ≥ 3 → s1 i = [] := by
          intro i hi; dsimp only [s1]
          rw [sbUpd_ne _ (Fin.ne_of_val_ne (by omega)), sbUpd_ne _ (Fin.ne_of_val_ne (by omega)),
            sbUpd_ne _ (Fin.ne_of_val_ne (by omega))]
          exact hst0 i (by omega)
        cases hpu : SATCertificate.parseUnary x with
        | none =>
            simp only [satWordPacketAns, hunp, hpu, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s2, hs2, _⟩ := @sb_parseUnary_none 12 1 3 9 (by decide) (by decide) (by decide) s1
              (by simpa [s1] using hpu) (hs1 9 (by decide))
            have hs1_1 : (s1 1).length = x.length := by simp [s1]
            exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hs2 (sb_ret (0 : Fin 2) s2)))
              (by simp only [← hpkt_eq, hs1_1]; nlinarith)⟩
        | some np =>
            obtain ⟨n, body⟩ := np
            have hx_eq : x = SATCertificate.unary n ++ body := SATCertificate.parseUnary_sound hpu
            have hlen_n_body : n + body.length ≤ x.length := by
              have := congrArg List.length hx_eq
              simp only [List.length_append, SATCertificate.unary_length] at this; omega
            have e2 := @sb_parseUnary_some 12 1 3 9 (by decide) (by decide) (by decide) n body s1
              (by simp [s1, hx_eq]) (hs1 9 (by decide))
            let s2 := sbUpd (sbUpd s1 1 body) 3 (List.replicate n true ++ s1 3)
            have e3 := @sb_pushLenOnes 12 2 4 10 (by decide) (by decide) (by decide) s2
              (by simp [s2, hs1 10 (by decide)])
            let s3 := sbUpd s2 4 (List.replicate (s2 2).length true ++ s2 4)
            have hs3_3 : s3 3 = List.replicate n true := by simp [s3, s2, hs1 3 (by decide)]
            have hs3_4 : s3 4 = List.replicate w.length true := by simp [s3, s2, s1, hst0 4 (by decide)]
            have hs2_2 : (s2 2).length = w.length := by simp [s2, s1]
            have hle_w : w.length ≤ pkt.length := by omega
            have hle_b : body.length ≤ pkt.length := by omega
            have hle_n : n ≤ pkt.length := by omega
            obtain ⟨s4, e4, hpres4⟩ := @sb_cmpWords 12 3 4 11 (by decide) (by decide) (by decide) s3
              (by simp [s3, s2, hs1 11 (by decide)])
            rw [hs3_3, hs3_4] at e4
            have hcmp_iff : (List.replicate n true == List.replicate w.length true) = (w.length == n) := by
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
              exact ⟨fun h => by simpa using (congrArg List.length h).symm, fun h => by subst h; rfl⟩
            rw [hcmp_iff] at e4
            by_cases hwn : w.length = n
            · have hwn_b : (w.length == n) = true := beq_iff_eq.mpr hwn
              simp only [satWordPacketAns, hunp, hpu, hwn_b, ↓reduceIte]
              simp only [hwn_b, ↓reduceIte] at e4
              have hs4_xs : s4 1 = body := by rw [hpres4 1 (by decide) (by decide) (by decide)]; simp [s3, s2]
              have hs4_w : s4 2 = w := by rw [hpres4 2 (by decide) (by decide) (by decide)]; simp [s3, s2, s1]
              have hs4_tok : s4 5 = [] := by rw [hpres4 5 (by decide) (by decide) (by decide)]; simp [s3, s2, hs1 5 (by decide)]
              have hs4_stk : s4 6 = [] := by rw [hpres4 6 (by decide) (by decide) (by decide)]; simp [s3, s2, hs1 6 (by decide)]
              have hs4_i : s4 7 = [] := by rw [hpres4 7 (by decide) (by decide) (by decide)]; simp [s3, s2, hs1 7 (by decide)]
              have hs4_out : s4 8 = [] := by rw [hpres4 8 (by decide) (by decide) (by decide)]; simp [s3, s2, hs1 8 (by decide)]
              have hs4_scr : s4 10 = [] := by rw [hpres4 10 (by decide) (by decide) (by decide)]; simp [s3, s2, hs1 10 (by decide)]
              have hs4_fl : s4 9 = [] := by rw [hpres4 9 (by decide) (by decide) (by decide)]; simp [s3, s2, hs1 9 (by decide)]
              have e5 := @sb_satTok 12 1 2 5 7 8 10 9 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                s4 hs4_i hs4_out hs4_scr hs4_fl
              rw [hs4_xs, hs4_w, hs4_tok, hwn] at e5
              cases hlex : lexSatTokens n body with
              | none =>
                  simp only [hlex, Bool.false_eq_true, ↓reduceIte] at e5 ⊢
                  obtain ⟨s5, hs5⟩ := e5
                  exact ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq3_0 e4 (sb_seq2_1 hs5 (sb_ret (0 : Fin 2) s5))))))
                    (by simp only [← hpkt_eq, hs2_2, List.length_replicate]; nlinarith)⟩
              | some ts =>
                  simp only [hlex] at e5 ⊢
                  let s5 := sbUpd (sbUpd s4 1 []) 5 (ts.reverse.flatMap (satTokBits w))
                  have e5' : SB (sbSatTok 12 1 2 5 7 8 10 9) s4 0 s5
                      ((9 * body.length + 3 * w.length + 32) * body.length + 4) := by
                    simpa [s5, hwn] using e5
                  obtain ⟨s6, e6⟩ := @sb_rpnEval 12 5 6 9 (by decide) (by decide) (by decide) s5
                    (by simp [s5, hs4_fl])
                  have hs5_tok : s5 5 = ts.reverse.flatMap (satTokBits w) := by simp [s5]
                  have hs5_stk : s5 6 = [] := by simp [s5, hs4_stk]
                  rw [hs5_tok, hs5_stk] at e6
                  have htok_le : (ts.reverse.flatMap (satTokBits w)).length ≤ body.length := by
                    obtain ⟨hbody_eq, _⟩ := lexSatTokens_sound n body.length body ts (Nat.le_refl _) hlex
                    have hsum : ∀ l : List SatToken,
                        (l.flatMap (satTokBits w)).length ≤ (l.flatMap satTokenEncode).length := by
                      intro l; induction l with
                      | nil => simp
                      | cons t rest ih =>
                          have h1 : (satTokBits w t).length ≤ (satTokenEncode t).length := by
                            cases t <;> simp [satTokBits, satTokenEncode]
                          simp only [List.flatMap_cons, List.length_append]
                          exact Nat.add_le_add h1 ih
                    calc (ts.reverse.flatMap (satTokBits w)).length
                        = (ts.flatMap (satTokBits w)).length := by simp [List.length_flatMap, List.map_reverse, List.sum_reverse]
                      _ ≤ (ts.flatMap satTokenEncode).length := hsum ts
                      _ = body.length := by rw [← hbody_eq]
                  exact ⟨s6, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq3_0 e4 (sb_seq2_0 e5' e6)))))
                    (by simp only [← hpkt_eq, hs2_2, List.length_replicate]; nlinarith)⟩
            · have hwn_b : (w.length == n) = false := beq_false_of_ne hwn
              simp only [satWordPacketAns, hunp, hpu, hwn_b, Bool.false_eq_true, ↓reduceIte]
              simp only [hwn_b, Bool.false_eq_true, ↓reduceIte] at e4
              have hs2_2' : s2 2 = w := by simp [s2, s1]
              rcases Bool.dichotomy (wordLexLt (List.replicate n true) (List.replicate w.length true)) with hl | hl <;>
                simp only [hl, Bool.false_eq_true, ↓reduceIte] at e4
              · exact ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq3_2 e4 (sb_ret (0 : Fin 2) s4)))))
                  (by simp only [← hpkt_eq, hs2_2', List.length_replicate]; nlinarith)⟩
              · exact ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq3_1 e4 (sb_ret (0 : Fin 2) s4)))))
                  (by simp only [← hpkt_eq, hs2_2', List.length_replicate]; nlinarith)⟩
  obtain ⟨p, ct, kt, hp_ev⟩ := hp
  refine ⟨p, 1, 1, ct, kt, fun x => ?_⟩
  constructor
  · intro hsat
    cases hd : SATCertificate.decodeFormula x with
    | none => simp [SATCertificate.satWord, hd] at hsat
    | some nf =>
        obtain ⟨n, f⟩ := nf
        have hx := SATCertificate.decodeFormula_sound hd
        simp only [SATCertificate.satWord, hd, FiniteSearch.sat_iff_satisfiable] at hsat
        obtain ⟨ρ, hρ⟩ := hsat
        let w : Word := List.ofFn ρ
        have hw_len : w.length = n := List.length_ofFn
        have hget : ∀ i : Fin n, w.getD i.val false = ρ i := by
          intro i
          simp only [w, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
        refine ⟨w, ?_, ?_⟩
        · have hx_len : n ≤ x.length := by
            rw [hx]; simp [SATCertificate.encodeFormula, SATCertificate.unary_length]; omega
          rw [Nat.pow_one]; omega
        · dsimp only
          rw [hp_ev (bmTuple2 x w)]
          have hpair : unpackPairProof (bmTuple2 x w) = some (x, w) := unpackPairProof_bmTuple2 x w
          have hpu : SATCertificate.parseUnary x = some (n, SATCertificate.encodeBody f) := by
            rw [hx]; exact SATCertificate.parseUnary_append n (SATCertificate.encodeBody f)
          have hwn : (w.length == n) = true := beq_iff_eq.mpr hw_len
          have hf' : f.eval (fun i => w.getD i.val false) = true := by
            simpa only [funext hget] using hρ
          have hsat_p := (satPair_iff_formula n (SATCertificate.encodeBody f) w hw_len).mpr ⟨f, rfl, hf'⟩
          simpa [satWordPacketAns, hpair, hpu, hwn] using hsat_p
  · rintro ⟨w, _, hev⟩
    dsimp only at hev
    rw [hp_ev (bmTuple2 x w)] at hev
    simp only [Option.some.injEq, satWordPacketAns, unpackPairProof_bmTuple2] at hev
    cases hpu : SATCertificate.parseUnary x with
    | none => simp [hpu] at hev
    | some np =>
        obtain ⟨n, body⟩ := np
        simp only [hpu] at hev
        by_cases hwn : w.length = n
        · have hwn_b : (w.length == n) = true := beq_iff_eq.mpr hwn
          simp only [hwn_b, ↓reduceIte] at hev
          obtain ⟨f, hbody, hf⟩ := (satPair_iff_formula n body w hwn).mp hev
          have hx : x = SATCertificate.encodeFormula f := by
            rw [SATCertificate.parseUnary_sound hpu, hbody]; rfl
          have hdec : SATCertificate.decodeFormula x = some ⟨n, f⟩ := by
            rw [hx]; exact SATCertificate.decodeFormula_encodeFormula f
          simp only [SATCertificate.satWord, hdec, FiniteSearch.sat_iff_satisfiable]
          exact ⟨fun i => w.getD i.val false, hf⟩
        · have hwn_b : (w.length == n) = false := beq_false_of_ne hwn
          simp [hwn_b] at hev

/-- `SATCertificate.satWord` belongs to `InBM_S2P` via `inBM_NP_implies_inBM_S2P` (choice-free). -/
theorem satWord_inBM_S2P : InBM_S2P SATCertificate.satWord :=
  inBM_NP_implies_inBM_S2P satWord_inBM_NP

/-- `SATCertificate.satWord` belongs to `InBM_Sigma2` via `inBM_NP_implies_inBM_Sigma2` (choice-free). -/
theorem satWord_inBM_Sigma2 : InBM_Sigma2 SATCertificate.satWord :=
  inBM_NP_implies_inBM_Sigma2 satWord_inBM_NP

/-! ### 4B. Clocked `BinaryMachine` Circuit & Truth-Table Evaluators -/

private theorem sbUpd_comm {k : Nat} (st : SBState k) {a b : Fin k} (hne : a ≠ b) (va vb : Word) :
    sbUpd (sbUpd st a va) b vb = sbUpd (sbUpd st b vb) a va := by
  funext i; by_cases ha : i = a
  · rw [ha, sbUpd_ne _ hne, sbUpd_self, sbUpd_self]
  · by_cases hb : i = b
    · rw [hb, sbUpd_self, sbUpd_ne _ hne.symm, sbUpd_self]
    · simp only [sbUpd, ha, hb, ↓reduceIte]

/-- Double a unary register length `rN` in place using scratch register `scr`. -/
def sbDoubleUnary (k : Nat) (rN scr : Fin k) : StackBlock k 1 :=
  sbSeq1 (.loop (sbIfPop rN (sbRet 0)
    (sbSeq1 (.push scr true) (sbSeq1 (.push scr true) (sbRet 1)))
    (sbSeq1 (.push scr true) (sbSeq1 (.push scr true) (sbRet 1)))))
    (sbRevInto k scr rN)

/-- Clocked specification of `sbDoubleUnary`: doubles `|(st rN)|` in `10 * |(st rN)| + 4` steps. -/
theorem sb_doubleUnary {k : Nat} {rN scr : Fin k} (hne : rN ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbDoubleUnary k rN scr) st 0 (sbUpd st rN (List.replicate (2 * (st rN).length) true))
      (10 * (st rN).length + 4) := by
  let body : StackBlock k 2 :=
    sbIfPop rN (sbRet 0)
      (sbSeq1 (.push scr true) (sbSeq1 (.push scr true) (sbRet 1)))
      (sbSeq1 (.push scr true) (sbSeq1 (.push scr true) (sbRet 1)))
  have hloop : ∀ (u acc : Word) (s0 : SBState k), s0 rN = u → s0 scr = acc →
      SB (.loop body) s0 0 (sbUpd (sbUpd s0 rN []) scr (List.replicate (2 * u.length) true ++ acc))
        (4 * u.length + 2) := by
    intro u; induction u with
    | nil =>
        intro acc s0 hr hs
        have heq : sbUpd (sbUpd s0 rN []) scr (List.replicate 0 true ++ acc) = s0 := by
          funext i; by_cases hs' : i = scr
          · rw [hs']; sb_rw; exact hs.symm
          · by_cases hr' : i = rN
            · rw [hr']; sb_rw; exact hr.symm
            · sb_rw
        rw [List.length_nil, Nat.mul_zero, heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hr (sb_ret (0 : Fin 2) s0))) (by omega)
    | cons b tl ih =>
        intro acc s0 hr hs
        let s1 := sbUpd s0 rN tl
        let s1a := sbUpd s1 scr (true :: acc)
        let s2 := sbUpd s1 scr (true :: true :: acc)
        have hs1_scr : s1 scr = acc := by dsimp only [s1]; sb_rw; exact hs
        have ep1 : SB (.push scr true) s1 0 s1a 1 := by
          have h := sb_push scr true s1; rw [hs1_scr] at h; exact h
        have ep2 : SB (.push scr true) s1a 0 s2 1 := by
          have h := sb_push scr true s1a
          have hs1a_scr : s1a scr = true :: acc := by dsimp only [s1a]; sb_rw
          rw [hs1a_scr] at h
          have heq_s2 : sbUpd s1a scr (true :: true :: acc) = s2 := by
            dsimp only [s2, s1a]; rw [sbUpd_upd]
          rwa [heq_s2] at h
        have e_push := sb_seq1 ep1 (sb_seq1 ep2 (sb_ret (1 : Fin 2) s2))
        have hstep : SB body s0 1 s2 4 := by
          cases b
          · exact sb_weaken (sb_ifPop_false hr e_push) (by omega)
          · exact sb_weaken (sb_ifPop_true hr e_push) (by omega)
        have hih := ih (true :: true :: acc) s2 (by dsimp only [s2, s1]; sb_rw) (by dsimp only [s2]; sb_rw)
        have heq_f : sbUpd (sbUpd s2 rN []) scr (List.replicate (2 * tl.length) true ++ true :: true :: acc) =
            sbUpd (sbUpd s0 rN []) scr (List.replicate (2 * (b :: tl).length) true ++ acc) := by
          funext i; by_cases hs' : i = scr
          · rw [hs']; sb_rw
            simp only [List.length_cons, Nat.mul_add, List.replicate_add, List.append_assoc]
            rfl
          · by_cases hr' : i = rN
            · rw [hr']; sb_rw
            · dsimp only [s2, s1]; sb_rw
        rw [heq_f] at hih
        exact sb_weaken (sb_loop_step hstep hih) (by simp only [List.length_cons]; omega)
  have e1 := hloop (st rN) [] st rfl hscr
  let s1 := sbUpd (sbUpd st rN []) scr (List.replicate (2 * (st rN).length) true ++ [])
  have e2 := sb_revInto hne.symm s1
  have heq_f : sbUpd (sbUpd s1 scr []) rN ((s1 scr).reverse ++ s1 rN) =
      sbUpd st rN (List.replicate (2 * (st rN).length) true) := by
    funext i; by_cases hr' : i = rN
    · rw [hr']; dsimp only [s1]; sb_rw; simp only [List.append_nil, List.reverse_replicate]
    · by_cases hs' : i = scr
      · rw [hs']; sb_rw; exact hscr.symm
      · dsimp only [s1]; sb_rw
  rw [heq_f] at e2
  have hs1_len : (s1 scr).length = 2 * (st rN).length := by
    simp only [s1, sbUpd_self, List.append_nil, List.length_replicate]
  exact sb_weaken (sb_seq1 e1 e2) (by rw [hs1_len]; omega)

/-- Halve a unary register length `rN` in place, exiting `0` iff even and `1` iff odd. -/
def sbHalveUnary (k : Nat) (rN scr rErr : Fin k) : StackBlock k 2 :=
  let body : StackBlock k 2 :=
    sbIfPop rN (sbRet 0)
      (sbIfPop rN (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push scr true) (sbRet 1)) (sbSeq1 (.push scr true) (sbRet 1)))
      (sbIfPop rN (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push scr true) (sbRet 1)) (sbSeq1 (.push scr true) (sbRet 1)))
  sbSeq1 (.loop body) (sbIfPop rErr (sbSeq1 (sbRevInto k scr rN) (sbRet 0))
    (sbSeq1 (sbClear k scr) (sbRet 1)) (sbSeq1 (sbClear k scr) (sbRet 1)))

/-- Clocked specification of `sbHalveUnary`. -/
theorem sb_halveUnary {k : Nat} {rN scr rErr : Fin k}
    (h12 : rN ≠ scr) (h13 : rN ≠ rErr) (h23 : scr ≠ rErr)
    (st : SBState k) (hscr : st scr = []) (herr : st rErr = []) :
    SB (sbHalveUnary k rN scr rErr) st (if (st rN).length % 2 = 0 then 0 else 1)
      (if (st rN).length % 2 = 0 then sbUpd st rN (List.replicate ((st rN).length / 2) true)
       else sbUpd st rN [])
      (7 * (st rN).length + 9) := by
  let body : StackBlock k 2 :=
    sbIfPop rN (sbRet 0)
      (sbIfPop rN (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push scr true) (sbRet 1)) (sbSeq1 (.push scr true) (sbRet 1)))
      (sbIfPop rN (sbSeq1 (.push rErr true) (sbRet 0))
        (sbSeq1 (.push scr true) (sbRet 1)) (sbSeq1 (.push scr true) (sbRet 1)))
  have hloop : ∀ (N : Nat) (u acc : Word) (s0 : SBState k),
      u.length ≤ N → s0 rN = u → s0 scr = acc → s0 rErr = [] →
      SB (.loop body) s0 0
        (if u.length % 2 = 0 then sbUpd (sbUpd s0 rN []) scr (List.replicate (u.length / 2) true ++ acc)
         else sbUpd (sbUpd (sbUpd s0 rN []) scr (List.replicate (u.length / 2) true ++ acc)) rErr [true])
        (4 * u.length + 2) := by
    intro N; induction N with
    | zero =>
        intro u acc s0 hu hr hs _
        cases u with
        | nil =>
            have heq : sbUpd (sbUpd s0 rN []) scr (List.replicate 0 true ++ acc) = s0 := by
              funext i; by_cases hs' : i = scr
              · rw [hs']; sb_rw; exact hs.symm
              · by_cases hr' : i = rN
                · rw [hr']; sb_rw; exact hr.symm
                · sb_rw
            simpa only [List.length_nil, Nat.zero_mod, ↓reduceIte, Nat.zero_div, heq] using
              sb_weaken (sb_loop_exit (sb_ifPop_empty hr (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons _ _ => simp at hu
    | succ N ih =>
        intro u acc s0 hu hr hs hse
        cases u with
        | nil =>
            have heq : sbUpd (sbUpd s0 rN []) scr (List.replicate 0 true ++ acc) = s0 := by
              funext i; by_cases hs' : i = scr
              · rw [hs']; sb_rw; exact hs.symm
              · by_cases hr' : i = rN
                · rw [hr']; sb_rw; exact hr.symm
                · sb_rw
            simpa only [List.length_nil, Nat.zero_mod, ↓reduceIte, Nat.zero_div, heq] using
              sb_weaken (sb_loop_exit (sb_ifPop_empty hr (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons b0 rest =>
            let s1 := sbUpd s0 rN rest
            cases rest with
            | nil =>
                have hmod : ([b0]).length % 2 ≠ 0 := by simp
                simp only [hmod, ↓reduceIte]
                have e_err : SB (sbSeq1 (.push rErr true) (sbRet (0 : Fin 2))) s1 0 (sbUpd s1 rErr [true]) 2 := by
                  have ep := sb_push rErr true s1
                  rw [show s1 rErr = [] from by dsimp only [s1]; sb_rw; exact hse] at ep
                  exact sb_seq1 ep (sb_ret (0 : Fin 2) _)
                have heq : sbUpd s1 rErr [true] =
                    sbUpd (sbUpd (sbUpd s0 rN []) scr (List.replicate (([b0]).length / 2) true ++ acc)) rErr [true] := by
                  funext i; by_cases he' : i = rErr
                  · rw [he']; sb_rw
                  · by_cases hs' : i = scr
                    · rw [hs']; dsimp only [s1]; sb_rw; simp [hs]
                    · by_cases hr' : i = rN
                      · rw [hr']; dsimp only [s1]; sb_rw
                      · dsimp only [s1]; sb_rw
                rw [heq] at e_err
                have hloop_ex : SB (.loop body) s0 0
                    (sbUpd (sbUpd (sbUpd s0 rN []) scr (List.replicate ([b0].length / 2) true ++ acc)) rErr [true])
                    4 := by
                  cases b0
                  · exact sb_loop_exit (sb_ifPop_false hr (sb_ifPop_empty (by sb_rw) e_err))
                  · exact sb_loop_exit (sb_ifPop_true hr (sb_ifPop_empty (by sb_rw) e_err))
                exact sb_weaken hloop_ex (by simp only [List.length_cons]; omega)
            | cons b1 tl =>
                let s2 := sbUpd s1 rN tl
                have hs2_eq : s2 = sbUpd s0 rN tl := by dsimp only [s2, s1]; rw [sbUpd_upd]
                let s3 := sbUpd s2 scr (true :: acc)
                have e_push : SB (sbSeq1 (.push scr true) (sbRet (1 : Fin 2))) s2 1 s3 2 := by
                  have ep := sb_push scr true s2
                  rw [show s2 scr = acc from by rw [hs2_eq]; sb_rw; exact hs] at ep
                  exact sb_seq1 ep (sb_ret (1 : Fin 2) s3)
                have hstep : SB body s0 1 s3 4 := by
                  cases b0 <;> cases b1
                  · exact sb_weaken (sb_ifPop_false hr (sb_ifPop_false (by sb_rw) e_push)) (by omega)
                  · exact sb_weaken (sb_ifPop_false hr (sb_ifPop_true (by sb_rw) e_push)) (by omega)
                  · exact sb_weaken (sb_ifPop_true hr (sb_ifPop_false (by sb_rw) e_push)) (by omega)
                  · exact sb_weaken (sb_ifPop_true hr (sb_ifPop_true (by sb_rw) e_push)) (by omega)
                have hih := ih tl (true :: acc) s3 (by simp only [List.length_cons] at hu ⊢; omega)
                  (by dsimp only [s3]; rw [hs2_eq]; sb_rw)
                  (by dsimp only [s3]; sb_rw)
                  (by dsimp only [s3]; rw [hs2_eq]; sb_rw; exact hse)
                have hmod : (b0 :: b1 :: tl).length % 2 = tl.length % 2 := by
                  simp only [List.length_cons]; omega
                have hdiv : (b0 :: b1 :: tl).length / 2 = tl.length / 2 + 1 := by
                  simp only [List.length_cons]; omega
                rw [hmod]
                by_cases heven : tl.length % 2 = 0
                · simp only [heven, ↓reduceIte] at hih ⊢
                  have heq_f : sbUpd (sbUpd s3 rN []) scr (List.replicate (tl.length / 2) true ++ true :: acc) =
                      sbUpd (sbUpd s0 rN []) scr (List.replicate ((b0 :: b1 :: tl).length / 2) true ++ acc) := by
                    funext i; by_cases hs' : i = scr
                    · rw [hs']; sb_rw; rw [hdiv, List.replicate_succ', List.append_assoc]; rfl
                    · by_cases hr' : i = rN
                      · rw [hr']; sb_rw
                      · dsimp only [s3]; rw [hs2_eq]; sb_rw
                  rw [heq_f] at hih
                  exact sb_weaken (sb_loop_step hstep hih) (by simp only [List.length_cons]; omega)
                · simp only [heven, ↓reduceIte] at hih ⊢
                  have heq_f : sbUpd (sbUpd (sbUpd s3 rN []) scr (List.replicate (tl.length / 2) true ++ true :: acc)) rErr [true] =
                      sbUpd (sbUpd (sbUpd s0 rN []) scr (List.replicate ((b0 :: b1 :: tl).length / 2) true ++ acc)) rErr [true] := by
                    funext i; by_cases he' : i = rErr
                    · rw [he']; sb_rw
                    · by_cases hs' : i = scr
                      · rw [hs']; sb_rw; rw [hdiv, List.replicate_succ', List.append_assoc]; rfl
                      · by_cases hr' : i = rN
                        · rw [hr']; sb_rw
                        · dsimp only [s3]; rw [hs2_eq]; sb_rw
                  rw [heq_f] at hih
                  exact sb_weaken (sb_loop_step hstep hih) (by simp only [List.length_cons]; omega)
  have e1 := hloop (st rN).length (st rN) [] st (Nat.le_refl _) rfl hscr herr
  by_cases heven : (st rN).length % 2 = 0
  · simp only [heven, ↓reduceIte] at e1 ⊢
    let s1 := sbUpd (sbUpd st rN []) scr (List.replicate ((st rN).length / 2) true ++ [])
    have hs1_err : s1 rErr = [] := by dsimp only [s1]; sb_rw; exact herr
    have e2 := sb_revInto h12.symm s1
    have heq : sbUpd (sbUpd s1 scr []) rN ((s1 scr).reverse ++ s1 rN) =
        sbUpd st rN (List.replicate ((st rN).length / 2) true) := by
      funext i; by_cases hr' : i = rN
      · rw [hr']; dsimp only [s1]; sb_rw; simp only [List.append_nil, List.reverse_replicate]
      · by_cases hs' : i = scr
        · rw [hs']; sb_rw; exact hscr.symm
        · dsimp only [s1]; sb_rw
    rw [heq] at e2
    have e2' := sb_ifPop_empty (Bf := sbSeq1 (sbClear k scr) (sbRet 1)) (Bt := sbSeq1 (sbClear k scr) (sbRet 1))
      hs1_err (sb_seq1 e2 (sb_ret (0 : Fin 2) _))
    have hs1_len : (s1 scr).length = (st rN).length / 2 := by
      simp only [s1, sbUpd_self, List.append_nil, List.length_replicate]
    exact sb_weaken (sb_seq1 e1 e2') (by rw [hs1_len]; omega)
  · simp only [heven, ↓reduceIte] at e1 ⊢
    let s1 := sbUpd (sbUpd (sbUpd st rN []) scr (List.replicate ((st rN).length / 2) true ++ [])) rErr [true]
    let s2 := sbUpd s1 rErr []
    have e2 := sb_clear scr s2
    have heq : sbUpd s2 scr [] = sbUpd st rN [] := by
      funext i; by_cases hr' : i = rN
      · rw [hr']; dsimp only [s2, s1]; sb_rw
      · by_cases hs' : i = scr
        · rw [hs']; dsimp only [s2, s1]; sb_rw; exact hscr.symm
        · by_cases he' : i = rErr
          · rw [he']; dsimp only [s2, s1]; sb_rw; exact herr.symm
          · dsimp only [s2, s1]; sb_rw
    rw [heq] at e2
    have hs2_len : (s2 scr).length = (st rN).length / 2 := by
      dsimp only [s2, s1]; sb_rw; simp only [List.append_nil, List.length_replicate]
    have e2' := sb_ifPop_true (B0 := sbSeq1 (sbRevInto k scr rN) (sbRet 0))
      (Bf := sbSeq1 (sbClear k scr) (sbRet 1)) (by dsimp only [s1]; sb_rw) (sb_seq1 e2 (sb_ret (1 : Fin 2) _))
    exact sb_weaken (sb_seq1 e1 e2') (by rw [hs2_len]; omega)

/-- Test whether `|(st rLen)| = 2 ^ |(st rM)|`, clearing `{rM, rLen, scr, rErr}` and exiting `0` iff equal. -/
def sbCheckPow2 (k : Nat) (rM rLen scr rErr : Fin k) : StackBlock k 2 :=
  let fail : StackBlock k 2 := sbSeq1 (.push rErr true) (sbRet 0)
  let body : StackBlock k 2 :=
    sbIfPop rM (sbRet 0)
      (sbSeq2 (sbHalveUnary k rLen scr rErr) (sbRet 1) fail)
      (sbSeq2 (sbHalveUnary k rLen scr rErr) (sbRet 1) fail)
  let checkLenOne : StackBlock k 2 :=
    sbIfPop rLen (sbRet 0) (sbSeq1 (sbClear k rLen) (sbRet 1)) (sbSeq1 (sbClear k rLen) (sbRet 1))
  let failPost : StackBlock k 2 :=
    sbSeq1 (sbClear k rM) (sbSeq1 (sbClear k rLen) (sbSeq1 (sbClear k rErr) (sbRet 1)))
  let post : StackBlock k 2 :=
    sbIfPop rErr
      (sbIfPop rLen (sbRet 1) checkLenOne checkLenOne)
      failPost failPost
  sbSeq1 (.loop body) post

/-- Clocked specification of `sbCheckPow2`: runs in polynomial time `(|rM|+1) * (9 * |rLen| + 24)`. -/
theorem sb_checkPow2 {k : Nat} {rM rLen scr rErr : Fin k}
    (h12 : rM ≠ rLen) (h13 : rM ≠ scr) (h14 : rM ≠ rErr)
    (h23 : rLen ≠ scr) (h24 : rLen ≠ rErr) (h34 : scr ≠ rErr)
    (st : SBState k) (hscr : st scr = []) (herr : st rErr = []) :
    ∃ st', SB (sbCheckPow2 k rM rLen scr rErr) st (if (st rLen).length = 2 ^ (st rM).length then 0 else 1)
      st' (((st rM).length + 1) * (9 * (st rLen).length + 24)) ∧
      st' rM = [] ∧ st' rLen = [] ∧ st' scr = [] ∧ st' rErr = [] ∧
      ∀ r, r ≠ rM → r ≠ rLen → r ≠ scr → r ≠ rErr → st' r = st r := by
  let fail : StackBlock k 2 := sbSeq1 (.push rErr true) (sbRet 0)
  let body : StackBlock k 2 :=
    sbIfPop rM (sbRet 0)
      (sbSeq2 (sbHalveUnary k rLen scr rErr) (sbRet 1) fail)
      (sbSeq2 (sbHalveUnary k rLen scr rErr) (sbRet 1) fail)
  let checkLenOne : StackBlock k 2 :=
    sbIfPop rLen (sbRet 0) (sbSeq1 (sbClear k rLen) (sbRet 1)) (sbSeq1 (sbClear k rLen) (sbRet 1))
  let failPost : StackBlock k 2 :=
    sbSeq1 (sbClear k rM) (sbSeq1 (sbClear k rLen) (sbSeq1 (sbClear k rErr) (sbRet 1)))
  let post : StackBlock k 2 :=
    sbIfPop rErr
      (sbIfPop rLen (sbRet 1) checkLenOne checkLenOne)
      failPost failPost
  have hloop : ∀ (N : Nat) (um lenW : Word) (s0 : SBState k),
      um.length ≤ N → s0 rM = um → s0 rLen = lenW → s0 scr = [] → s0 rErr = [] →
      ∃ s1, SB (.loop body) s0 0 s1 ((um.length + 1) * (7 * lenW.length + 13)) ∧
        s1 scr = [] ∧
        (if lenW.length % (2 ^ um.length) = 0 then
          s1 rM = [] ∧ s1 rErr = [] ∧ (s1 rLen).length = lenW.length / (2 ^ um.length)
         else (s1 rM).length ≤ um.length ∧ s1 rErr = [true] ∧ s1 rLen = []) ∧
        ∀ r, r ≠ rM → r ≠ rLen → r ≠ scr → r ≠ rErr → s1 r = s0 r := by
    intro N; induction N with
    | zero =>
        intro um lenW s0 hu hm hl hs he
        cases um with
        | nil =>
            refine ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty hm (sb_ret (0 : Fin 2) s0)))
                (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega),
              hs, ?_, fun _ _ _ _ _ => rfl⟩
            simp only [List.length_nil, Nat.pow_zero, Nat.mod_one, ↓reduceIte, Nat.div_one]
            exact ⟨hm, he, hl ▸ rfl⟩
        | cons _ _ => simp at hu
    | succ N ih =>
        intro um lenW s0 hu hm hl hs he
        cases um with
        | nil =>
            refine ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty hm (sb_ret (0 : Fin 2) s0)))
                (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega),
              hs, ?_, fun _ _ _ _ _ => rfl⟩
            simp only [List.length_nil, Nat.pow_zero, Nat.mod_one, ↓reduceIte, Nat.div_one]
            exact ⟨hm, he, hl ▸ rfl⟩
        | cons bm um' =>
            let s1 := sbUpd s0 rM um'
            have hs1_scr : s1 scr = [] := by dsimp only [s1]; sb_rw; exact hs
            have hs1_err : s1 rErr = [] := by dsimp only [s1]; sb_rw; exact he
            have hs1_len : s1 rLen = lenW := by dsimp only [s1]; sb_rw; exact hl
            have eh := sb_halveUnary h23 h24 h34 s1 hs1_scr hs1_err
            rw [hs1_len] at eh
            by_cases hmod2 : lenW.length % 2 = 0
            · simp only [hmod2, ↓reduceIte] at eh
              let s2 := sbUpd s1 rLen (List.replicate (lenW.length / 2) true)
              have e_step : SB body s0 1 s2 (7 * lenW.length + 11) := by
                have e_seq : SB (sbSeq2 (sbHalveUnary k rLen scr rErr) (sbRet 1) fail) s1 1 s2
                    (7 * lenW.length + 10) :=
                  sb_weaken (sb_seq2_0 eh (sb_ret (1 : Fin 2) s2)) (by omega)
                cases bm
                · exact sb_weaken (sb_ifPop_false hm e_seq) (by omega)
                · exact sb_weaken (sb_ifPop_true hm e_seq) (by omega)
              obtain ⟨sf, hsf, hfs, hprop, hpres⟩ := ih um' (List.replicate (lenW.length / 2) true) s2
                (by simp only [List.length_cons] at hu ⊢; omega)
                (by dsimp only [s2, s1]; sb_rw)
                (by dsimp only [s2]; sb_rw)
                (by dsimp only [s2]; sb_rw; exact hs1_scr)
                (by dsimp only [s2]; sb_rw; exact hs1_err)
              have hdiv_pow : (lenW.length / 2) % 2 ^ um'.length = 0 ↔ lenW.length % 2 ^ (bm :: um').length = 0 := by
                have h2 : lenW.length = 2 * (lenW.length / 2) := by omega
                conv_rhs => rw [h2, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_mod_mul_left]
                omega
              have hdiv_eq : (lenW.length / 2) / 2 ^ um'.length = lenW.length / 2 ^ (bm :: um').length := by
                simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.div_div_eq_div_mul]
              refine ⟨sf, sb_weaken (sb_loop_step e_step hsf) ?_, hfs, ?_, fun r h1 h2 h3 h4 => ?_⟩
              · simp only [List.length_cons, List.length_replicate]
                have hdiv_le : lenW.length / 2 ≤ lenW.length := Nat.div_le_self _ _
                nlinarith
              · simp only [List.length_replicate] at hprop
                by_cases hpow : lenW.length % 2 ^ (bm :: um').length = 0
                · have hpow' : (lenW.length / 2) % 2 ^ um'.length = 0 := hdiv_pow.mpr hpow
                  simp only [hpow, hpow', ↓reduceIte, hdiv_eq] at hprop ⊢
                  exact hprop
                · have hpow' : ¬ ((lenW.length / 2) % 2 ^ um'.length = 0) := fun h => hpow (hdiv_pow.mp h)
                  simp only [hpow, hpow', ↓reduceIte] at hprop ⊢
                  exact ⟨Nat.le_trans hprop.1 (by simp only [List.length_cons]; omega), hprop.2⟩
              · rw [hpres r h1 h2 h3 h4]; dsimp only [s2, s1]; sb_rw
            · simp only [hmod2, ↓reduceIte] at eh
              have hnotpow : ¬ (lenW.length % 2 ^ (bm :: um').length = 0) := by
                simp only [List.length_cons, Nat.pow_succ]
                intro hd; exact hmod2 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2 ^ um'.length, by omega⟩
                  (Nat.dvd_of_mod_eq_zero hd)))
              let s2 := sbUpd s1 rLen []
              let sf := sbUpd s2 rErr [true]
              have efail : SB fail s2 0 sf 2 := by
                have ep := sb_push rErr true s2
                rw [show s2 rErr = [] from by dsimp only [s2]; sb_rw; exact hs1_err] at ep
                exact sb_seq1 ep (sb_ret (0 : Fin 2) sf)
              have e_step : SB body s0 0 sf (7 * lenW.length + 12) := by
                have e_seq := sb_seq2_1 (B₀ := sbRet 1) eh efail
                cases bm
                · exact sb_weaken (sb_ifPop_false hm e_seq) (by omega)
                · exact sb_weaken (sb_ifPop_true hm e_seq) (by omega)
              refine ⟨sf, sb_weaken (sb_loop_exit e_step) (by simp only [List.length_cons]; nlinarith),
                by dsimp only [sf, s2, s1]; sb_rw; exact hs,
                ?_, fun r h1 h2 h3 h4 => by dsimp only [sf, s2, s1]; sb_rw⟩
              simp only [hnotpow, ↓reduceIte]
              exact ⟨by dsimp only [sf, s2, s1]; sb_rw; simp only [List.length_cons]; omega,
                by dsimp only [sf, s2]; sb_rw, by dsimp only [sf, s2]; sb_rw⟩
  obtain ⟨s1, hs1, h1s, hprop, hpres⟩ := hloop (st rM).length (st rM) (st rLen) st
    (Nat.le_refl _) rfl rfl hscr herr
  by_cases hpow_eq : (st rLen).length = 2 ^ (st rM).length
  · simp only [hpow_eq, ↓reduceIte]
    have hmod : (st rLen).length % 2 ^ (st rM).length = 0 := by rw [hpow_eq, Nat.mod_self]
    have hdiv : (st rLen).length / 2 ^ (st rM).length = 1 := by
      rw [hpow_eq, Nat.div_self (Nat.pow_pos (by omega))]
    simp only [hmod, ↓reduceIte, hdiv] at hprop
    obtain ⟨h1m, h1e, h1len⟩ := hprop
    rcases h1len' : s1 rLen with _ | ⟨b0, tl0⟩
    · simp [h1len'] at h1len
    · have htl0_len : tl0.length = 0 := by rw [h1len', List.length_cons] at h1len; omega
      have htl0 : tl0 = [] := List.length_eq_zero_iff.mp htl0_len
      subst htl0
      let s2 := sbUpd s1 rLen []
      have hchk : SB checkLenOne (sbUpd s1 rLen []) 0 s2 2 :=
        sb_ifPop_empty (show (sbUpd s1 rLen []) rLen = [] by sb_rw) (sb_ret (0 : Fin 2) s2)
      have hpost : SB post s1 0 s2 4 := by
        have inner : SB (sbIfPop rLen (sbRet 1) checkLenOne checkLenOne) s1 0 s2 3 := by
          cases b0
          · exact sb_ifPop_false h1len' hchk
          · exact sb_ifPop_true h1len' hchk
        exact sb_ifPop_empty h1e inner
      refine ⟨s2, sb_weaken (sb_seq1 hs1 hpost) (by nlinarith),
        by dsimp only [s2]; sb_rw; exact h1m,
        by dsimp only [s2]; sb_rw,
        by dsimp only [s2]; sb_rw; exact h1s,
        by dsimp only [s2]; sb_rw; exact h1e,
        fun r h1 h2 h3 h4 => by rw [← hpres r h1 h2 h3 h4]; dsimp only [s2]; sb_rw⟩
  · simp only [hpow_eq, ↓reduceIte]
    by_cases hmod : (st rLen).length % 2 ^ (st rM).length = 0
    · simp only [hmod, ↓reduceIte] at hprop
      obtain ⟨h1m, h1e, h1len⟩ := hprop
      have hnot1 : (s1 rLen).length ≠ 1 := by
        intro h1
        have := Nat.div_add_mod (st rLen).length (2 ^ (st rM).length)
        rw [← h1len, h1, hmod, Nat.mul_one, Nat.add_zero] at this
        exact hpow_eq this.symm
      have hle_len : (s1 rLen).length ≤ (st rLen).length := by
        rw [h1len]; exact Nat.div_le_self _ _
      rcases h1len' : s1 rLen with _ | ⟨b0, _ | ⟨b1, tl1⟩⟩
      · have hpost : SB post s1 1 s1 3 :=
          sb_ifPop_empty h1e (sb_ifPop_empty h1len' (sb_ret (1 : Fin 2) s1))
        refine ⟨s1, sb_weaken (sb_seq1 hs1 hpost) (by nlinarith), h1m, h1len', h1s, h1e, hpres⟩
      · exfalso; apply hnot1; simp [h1len']
      · let s2 := sbUpd (sbUpd s1 rLen (b1 :: tl1)) rLen tl1
        have hs2_eq : s2 = sbUpd s1 rLen tl1 := by dsimp only [s2]; rw [sbUpd_upd]
        let s3 := sbUpd s2 rLen []
        have hs3_eq : s3 = sbUpd s1 rLen [] := by dsimp only [s3]; rw [hs2_eq, sbUpd_upd]
        have ec := sb_clear rLen s2
        have htl_len : (s2 rLen).length ≤ (st rLen).length := by
          rw [hs2_eq]; sb_rw; rw [h1len'] at hle_len; simp only [List.length_cons] at hle_len; omega
        have e_chk : SB checkLenOne (sbUpd s1 rLen (b1 :: tl1)) 1 s3 (2 * (s2 rLen).length + 4) := by
          have e_seq := sb_seq1 ec (sb_ret (1 : Fin 2) s3)
          cases b1
          · exact sb_weaken (sb_ifPop_false (by sb_rw) e_seq) (by omega)
          · exact sb_weaken (sb_ifPop_true (by sb_rw) e_seq) (by omega)
        have hpost : SB post s1 1 s3 (2 * (st rLen).length + 6) := by
          have e_mid : SB (sbIfPop rLen (sbRet 1) checkLenOne checkLenOne) s1 1 s3 (2 * (s2 rLen).length + 5) := by
            cases b0
            · exact sb_weaken (sb_ifPop_false h1len' e_chk) (by omega)
            · exact sb_weaken (sb_ifPop_true h1len' e_chk) (by omega)
          exact sb_weaken (sb_ifPop_empty h1e e_mid) (by omega)
        refine ⟨s3, sb_weaken (sb_seq1 hs1 hpost) (by nlinarith),
          by rw [hs3_eq]; sb_rw; exact h1m,
          by rw [hs3_eq]; sb_rw,
          by rw [hs3_eq]; sb_rw; exact h1s,
          by rw [hs3_eq]; sb_rw; exact h1e,
          fun r h1 h2 h3 h4 => by rw [hs3_eq]; sb_rw; exact hpres r h1 h2 h3 h4⟩
    · simp only [hmod, ↓reduceIte] at hprop
      obtain ⟨h1m_le, h1e, h1len⟩ := hprop
      let s2 := sbUpd s1 rErr []
      let s3 := sbUpd s2 rM []
      let s4 := sbUpd s3 rLen []
      let s5 := sbUpd s4 rErr []
      have hs5_eq : s5 = sbUpd s2 rM [] := by
        funext i; by_cases hm' : i = rM
        · rw [hm']; dsimp only [s5, s4, s3]; sb_rw
        · by_cases he' : i = rErr
          · rw [he']; dsimp only [s5, s4, s3, s2]; sb_rw
          · by_cases hl' : i = rLen
            · rw [hl']; dsimp only [s5, s4, s3, s2]; sb_rw; exact h1len.symm
            · dsimp only [s5, s4, s3, s2]; sb_rw
      have ecm := sb_clear rM s2
      have ec1 := sb_clear rLen s3
      have ec2 := sb_clear rErr s4
      have hm2_le : (s2 rM).length ≤ (st rM).length := by dsimp only [s2]; sb_rw; exact h1m_le
      have hlen3 : (s3 rLen).length = 0 := by dsimp only [s3, s2]; sb_rw; rw [h1len]; rfl
      have herr4 : (s4 rErr).length = 0 := by dsimp only [s4, s3, s2]; sb_rw; rfl
      have e_seq : SB failPost s2 1 s5 (2 * (st rM).length + 7) := by
        have h := sb_seq1 ecm (sb_seq1 ec1 (sb_seq1 ec2 (sb_ret (1 : Fin 2) s5)))
        rw [hlen3, herr4] at h
        exact sb_weaken h (by omega)
      have hpost : SB post s1 1 s5 (2 * (st rM).length + 8) :=
        sb_weaken (sb_ifPop_true h1e e_seq) (by omega)
      refine ⟨s5, sb_weaken (sb_seq1 hs1 hpost) (by nlinarith),
        by rw [hs5_eq]; sb_rw,
        by rw [hs5_eq]; dsimp only [s2]; sb_rw; exact h1len,
        by rw [hs5_eq]; dsimp only [s2]; sb_rw; exact h1s,
        by rw [hs5_eq]; dsimp only [s2]; sb_rw,
        fun r h1 h2 h3 h4 => by rw [hs5_eq]; dsimp only [s2]; sb_rw; exact hpres r h1 h2 h3 h4⟩

/-! ### Unary Length Comparisons (`=`, `<`) and Clocked `evalTable` -/

private def sbCmpLenCore (k : Nat) (rA rB rErr : Fin k) : StackBlock k 1 :=
  let onAEmpty : StackBlock k 2 :=
    sbIfPop rB (sbRet 0)
      (sbSeq1 (sbClear k rB) (sbSeq1 (.push rErr false) (sbRet 0)))
      (sbSeq1 (sbClear k rB) (sbSeq1 (.push rErr false) (sbRet 0)))
  let onANonEmpty : StackBlock k 2 :=
    sbIfPop rB (sbSeq1 (sbClear k rA) (sbSeq1 (.push rErr true) (sbRet 0))) (sbRet 1) (sbRet 1)
  .loop (sbIfPop rA onAEmpty onANonEmpty onANonEmpty)

private theorem sb_cmpLenCore {k : Nat} {rA rB rErr : Fin k}
    (h12 : rA ≠ rB) (h13 : rA ≠ rErr) (h23 : rB ≠ rErr)
    (st : SBState k) (herr : st rErr = []) :
    SB (sbCmpLenCore k rA rB rErr) st 0
      (sbUpd (sbUpd (sbUpd st rA []) rB []) rErr
        (if (st rA).length = (st rB).length then []
         else if (st rA).length < (st rB).length then [false] else [true]))
      (2 * ((st rA).length + (st rB).length) + 6) := by
  let onAEmpty : StackBlock k 2 :=
    sbIfPop rB (sbRet 0)
      (sbSeq1 (sbClear k rB) (sbSeq1 (.push rErr false) (sbRet 0)))
      (sbSeq1 (sbClear k rB) (sbSeq1 (.push rErr false) (sbRet 0)))
  let onANonEmpty : StackBlock k 2 :=
    sbIfPop rB (sbSeq1 (sbClear k rA) (sbSeq1 (.push rErr true) (sbRet 0))) (sbRet 1) (sbRet 1)
  let body : StackBlock k 2 := sbIfPop rA onAEmpty onANonEmpty onANonEmpty
  have hgen : ∀ (N : Nat) (wa wb : Word) (s0 : SBState k),
      wa.length ≤ N → s0 rA = wa → s0 rB = wb → s0 rErr = [] →
      SB (.loop body) s0 0
        (sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr
          (if wa.length = wb.length then []
           else if wa.length < wb.length then [false] else [true]))
        (2 * (wa.length + wb.length) + 6) := by
    intro N; induction N with
    | zero =>
        intro wa wb s0 hlen ha hb he
        cases wa with
        | cons _ _ => simp at hlen
        | nil =>
            cases wb with
            | nil =>
                have heq : sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr [] = s0 := by
                  funext i; by_cases he' : i = rErr
                  · rw [he']; sb_rw; exact he.symm
                  · by_cases hb' : i = rB
                    · rw [hb']; sb_rw; exact hb.symm
                    · by_cases ha' : i = rA
                      · rw [ha']; sb_rw; exact ha.symm
                      · sb_rw
                simpa only [List.length_nil, ↓reduceIte, heq] using
                  sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ifPop_empty hb (sb_ret (0 : Fin 2) s0))))
                    (by omega)
            | cons b0 bs =>
                let s1 := sbUpd s0 rB bs
                let s2 := sbUpd s1 rB []
                have hs2_eq : s2 = sbUpd s0 rB [] := by dsimp only [s2, s1]; rw [sbUpd_upd]
                let s3 := sbUpd s2 rErr [false]
                have hs3_eq : s3 = sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr [false] := by
                  funext i; by_cases he' : i = rErr
                  · rw [he']; dsimp only [s3]; sb_rw
                  · by_cases hb' : i = rB
                    · rw [hb']; dsimp only [s3]; rw [hs2_eq]; sb_rw
                    · by_cases ha' : i = rA
                      · rw [ha']; dsimp only [s3]; rw [hs2_eq]; sb_rw; exact ha
                      · dsimp only [s3]; rw [hs2_eq]; sb_rw
                have eclr := sb_clear rB s1
                have ep : SB (.push rErr false) s2 0 s3 1 := by
                  have h := sb_push rErr false s2
                  have hse : s2 rErr = [] := by rw [hs2_eq]; sb_rw; exact he
                  rwa [hse] at h
                have eseq := sb_seq1 eclr (sb_seq1 ep (sb_ret (0 : Fin 2) s3))
                have hs1_len : (s1 rB).length = bs.length := by dsimp only [s1]; sb_rw
                have eon : SB onAEmpty s0 0 s3 (2 * bs.length + 5) := by
                  cases b0
                  · exact sb_weaken (sb_ifPop_false hb eseq) (by rw [hs1_len]; omega)
                  · exact sb_weaken (sb_ifPop_true hb eseq) (by rw [hs1_len]; omega)
                have hne_eq : ¬ (([] : Word).length = (b0 :: bs).length) := by simp
                have hlt : ([] : Word).length < (b0 :: bs).length := by simp
                simpa only [hne_eq, hlt, ↓reduceIte, hs3_eq] using
                  sb_weaken (sb_loop_exit (sb_ifPop_empty ha eon)) (by simp only [List.length_nil, List.length_cons]; omega)
    | succ N ih =>
        intro wa wb s0 hlen ha hb he
        cases wa with
        | nil =>
            cases wb with
            | nil =>
                have heq : sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr [] = s0 := by
                  funext i; by_cases he' : i = rErr
                  · rw [he']; sb_rw; exact he.symm
                  · by_cases hb' : i = rB
                    · rw [hb']; sb_rw; exact hb.symm
                    · by_cases ha' : i = rA
                      · rw [ha']; sb_rw; exact ha.symm
                      · sb_rw
                simpa only [List.length_nil, ↓reduceIte, heq] using
                  sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ifPop_empty hb (sb_ret (0 : Fin 2) s0))))
                    (by omega)
            | cons b0 bs =>
                let s1 := sbUpd s0 rB bs
                let s2 := sbUpd s1 rB []
                have hs2_eq : s2 = sbUpd s0 rB [] := by dsimp only [s2, s1]; rw [sbUpd_upd]
                let s3 := sbUpd s2 rErr [false]
                have hs3_eq : s3 = sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr [false] := by
                  funext i; by_cases he' : i = rErr
                  · rw [he']; dsimp only [s3]; sb_rw
                  · by_cases hb' : i = rB
                    · rw [hb']; dsimp only [s3]; rw [hs2_eq]; sb_rw
                    · by_cases ha' : i = rA
                      · rw [ha']; dsimp only [s3]; rw [hs2_eq]; sb_rw; exact ha
                      · dsimp only [s3]; rw [hs2_eq]; sb_rw
                have eclr := sb_clear rB s1
                have ep : SB (.push rErr false) s2 0 s3 1 := by
                  have h := sb_push rErr false s2
                  have hse : s2 rErr = [] := by rw [hs2_eq]; sb_rw; exact he
                  rwa [hse] at h
                have eseq := sb_seq1 eclr (sb_seq1 ep (sb_ret (0 : Fin 2) s3))
                have hs1_len : (s1 rB).length = bs.length := by dsimp only [s1]; sb_rw
                have eon : SB onAEmpty s0 0 s3 (2 * bs.length + 5) := by
                  cases b0
                  · exact sb_weaken (sb_ifPop_false hb eseq) (by rw [hs1_len]; omega)
                  · exact sb_weaken (sb_ifPop_true hb eseq) (by rw [hs1_len]; omega)
                have hne_eq : ¬ (([] : Word).length = (b0 :: bs).length) := by simp
                have hlt : ([] : Word).length < (b0 :: bs).length := by simp
                simpa only [hne_eq, hlt, ↓reduceIte, hs3_eq] using
                  sb_weaken (sb_loop_exit (sb_ifPop_empty ha eon)) (by simp only [List.length_nil, List.length_cons]; omega)
        | cons a0 as =>
            let s1 := sbUpd s0 rA as
            cases wb with
            | nil =>
                let s2 := sbUpd s1 rA []
                have hs2_eq : s2 = sbUpd s0 rA [] := by dsimp only [s2, s1]; rw [sbUpd_upd]
                let s3 := sbUpd s2 rErr [true]
                have hs3_eq : s3 = sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr [true] := by
                  funext i; by_cases he' : i = rErr
                  · rw [he']; dsimp only [s3]; sb_rw
                  · by_cases hb' : i = rB
                    · rw [hb']; dsimp only [s3]; rw [hs2_eq]; sb_rw; exact hb
                    · by_cases ha' : i = rA
                      · rw [ha']; dsimp only [s3]; rw [hs2_eq]; sb_rw
                      · dsimp only [s3]; rw [hs2_eq]; sb_rw
                have eclr := sb_clear rA s1
                have ep : SB (.push rErr true) s2 0 s3 1 := by
                  have h := sb_push rErr true s2
                  have hse : s2 rErr = [] := by rw [hs2_eq]; sb_rw; exact he
                  rwa [hse] at h
                have eseq := sb_seq1 eclr (sb_seq1 ep (sb_ret (0 : Fin 2) s3))
                have hs1_len : (s1 rA).length = as.length := by dsimp only [s1]; sb_rw
                have eon : SB onANonEmpty s1 0 s3 (2 * as.length + 5) :=
                  sb_weaken (sb_ifPop_empty (show s1 rB = [] by dsimp only [s1]; sb_rw; exact hb) eseq)
                    (by rw [hs1_len]; omega)
                have ebody : SB body s0 0 s3 (2 * as.length + 6) := by
                  cases a0
                  · exact sb_weaken (sb_ifPop_false ha eon) (by omega)
                  · exact sb_weaken (sb_ifPop_true ha eon) (by omega)
                have hne_eq : ¬ ((a0 :: as).length = ([] : Word).length) := by simp
                have hnlt : ¬ ((a0 :: as).length < ([] : Word).length) := by simp
                simpa only [hne_eq, hnlt, ↓reduceIte, hs3_eq] using
                  sb_weaken (sb_loop_exit ebody) (by simp only [List.length_cons, List.length_nil]; omega)
            | cons b0 bs =>
                let s2 := sbUpd s1 rB bs
                have hs1_b : s1 rB = b0 :: bs := by dsimp only [s1]; sb_rw; exact hb
                have ebody : SB body s0 1 s2 3 := by
                  have e2 : SB onANonEmpty s1 1 s2 2 := by
                    cases b0
                    · exact sb_ifPop_false hs1_b (sb_ret (1 : Fin 2) s2)
                    · exact sb_ifPop_true hs1_b (sb_ret (1 : Fin 2) s2)
                  cases a0
                  · exact sb_ifPop_false ha e2
                  · exact sb_ifPop_true ha e2
                have eih := ih as bs s2 (by simp only [List.length_cons] at hlen; omega)
                  (by dsimp only [s2, s1]; sb_rw) (by dsimp only [s2]; sb_rw)
                  (by dsimp only [s2, s1]; sb_rw; exact he)
                have heq_f : sbUpd (sbUpd (sbUpd s2 rA []) rB []) rErr
                    (if as.length = bs.length then [] else if as.length < bs.length then [false] else [true]) =
                    sbUpd (sbUpd (sbUpd s0 rA []) rB []) rErr
                    (if (a0 :: as).length = (b0 :: bs).length then []
                     else if (a0 :: as).length < (b0 :: bs).length then [false] else [true]) := by
                  have hc1 : (as.length = bs.length) ↔ ((a0 :: as).length = (b0 :: bs).length) := by
                    simp only [List.length_cons]; omega
                  have hc2 : (as.length < bs.length) ↔ ((a0 :: as).length < (b0 :: bs).length) := by
                    simp only [List.length_cons]; omega
                  simp only [hc1, hc2]
                  funext i; by_cases he' : i = rErr
                  · rw [he']; sb_rw
                  · by_cases hb' : i = rB
                    · rw [hb']; sb_rw
                    · by_cases ha' : i = rA
                      · rw [ha']; sb_rw
                      · dsimp only [s2, s1]; sb_rw
                rw [heq_f] at eih
                exact sb_weaken (sb_loop_step ebody eih) (by simp only [List.length_cons]; omega)
  exact hgen (st rA).length (st rA) (st rB) st (Nat.le_refl _) rfl rfl herr

/-- Destructive length equality test on `rA` and `rB`, clearing `{rA, rB, rErr}` and exiting `0` iff equal. -/
def sbEqLen (k : Nat) (rA rB rErr : Fin k) : StackBlock k 2 :=
  sbSeq1 (sbCmpLenCore k rA rB rErr) (sbIfPop rErr (sbRet 0) (sbRet 1) (sbRet 1))

/-- Clocked specification of `sbEqLen`: tests `|(st rA)| = |(st rB)|` in `2 * (|rA| + |rB|) + 8` steps. -/
theorem sb_eqLen {k : Nat} {rA rB rErr : Fin k}
    (h12 : rA ≠ rB) (h13 : rA ≠ rErr) (h23 : rB ≠ rErr)
    (st : SBState k) (herr : st rErr = []) :
    SB (sbEqLen k rA rB rErr) st (if (st rA).length = (st rB).length then 0 else 1)
      (sbUpd (sbUpd (sbUpd st rA []) rB []) rErr [])
      (2 * ((st rA).length + (st rB).length) + 8) := by
  have ec := sb_cmpLenCore h12 h13 h23 st herr
  let sBase := sbUpd (sbUpd st rA []) rB []
  by_cases heq : (st rA).length = (st rB).length
  · simp only [heq, ↓reduceIte] at ec ⊢
    let s1 := sbUpd sBase rErr []
    have hs1 : s1 rErr = [] := by dsimp only [s1]; sb_rw
    exact sb_weaken (sb_seq1 ec (sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1) hs1 (sb_ret (0 : Fin 2) s1))) (by omega)
  · simp only [heq, ↓reduceIte] at ec ⊢
    by_cases hlt : (st rA).length < (st rB).length
    · simp only [hlt, ↓reduceIte] at ec
      let s1 := sbUpd sBase rErr [false]
      have hs1 : s1 rErr = [false] := by dsimp only [s1]; sb_rw
      have hpost := sb_ifPop_false (B0 := sbRet 0) (Bt := sbRet 1) hs1 (sb_ret (1 : Fin 2) (sbUpd s1 rErr []))
      dsimp only [s1] at hpost; rw [sbUpd_upd] at hpost
      exact sb_weaken (sb_seq1 ec hpost) (by omega)
    · simp only [hlt, ↓reduceIte] at ec
      let s1 := sbUpd sBase rErr [true]
      have hs1 : s1 rErr = [true] := by dsimp only [s1]; sb_rw
      have hpost := sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 1) hs1 (sb_ret (1 : Fin 2) (sbUpd s1 rErr []))
      dsimp only [s1] at hpost; rw [sbUpd_upd] at hpost
      exact sb_weaken (sb_seq1 ec hpost) (by omega)

/-- Destructive strict length comparison `|(st rA)| < |(st rB)|`, exiting `0` iff strictly shorter. -/
def sbLtLen (k : Nat) (rA rB rErr : Fin k) : StackBlock k 2 :=
  sbSeq1 (sbCmpLenCore k rA rB rErr) (sbIfPop rErr (sbRet 1) (sbRet 0) (sbRet 1))

/-- Clocked specification of `sbLtLen`: tests `|(st rA)| < |(st rB)|` in `2 * (|rA| + |rB|) + 8` steps. -/
theorem sb_ltLen {k : Nat} {rA rB rErr : Fin k}
    (h12 : rA ≠ rB) (h13 : rA ≠ rErr) (h23 : rB ≠ rErr)
    (st : SBState k) (herr : st rErr = []) :
    SB (sbLtLen k rA rB rErr) st (if (st rA).length < (st rB).length then 0 else 1)
      (sbUpd (sbUpd (sbUpd st rA []) rB []) rErr [])
      (2 * ((st rA).length + (st rB).length) + 8) := by
  have ec := sb_cmpLenCore h12 h13 h23 st herr
  let sBase := sbUpd (sbUpd st rA []) rB []
  by_cases hlt : (st rA).length < (st rB).length
  · have hne : (st rA).length ≠ (st rB).length := by omega
    simp only [hne, hlt, ↓reduceIte] at ec ⊢
    let s1 := sbUpd sBase rErr [false]
    have hs1 : s1 rErr = [false] := by dsimp only [s1]; sb_rw
    have hpost := sb_ifPop_false (B0 := sbRet 1) (Bt := sbRet 1) hs1 (sb_ret (0 : Fin 2) (sbUpd s1 rErr []))
    dsimp only [s1] at hpost; rw [sbUpd_upd] at hpost
    exact sb_weaken (sb_seq1 ec hpost) (by omega)
  · simp only [hlt, ↓reduceIte] at ec ⊢
    by_cases heq : (st rA).length = (st rB).length
    · simp only [heq, ↓reduceIte] at ec
      let s1 := sbUpd sBase rErr []
      have hs1 : s1 rErr = [] := by dsimp only [s1]; sb_rw
      exact sb_weaken (sb_seq1 ec (sb_ifPop_empty (Bf := sbRet 0) (Bt := sbRet 1) hs1 (sb_ret (1 : Fin 2) s1))) (by omega)
    · simp only [heq, ↓reduceIte] at ec
      let s1 := sbUpd sBase rErr [true]
      have hs1 : s1 rErr = [true] := by dsimp only [s1]; sb_rw
      have hpost := sb_ifPop_true (B0 := sbRet 1) (Bf := sbRet 0) hs1 (sb_ret (1 : Fin 2) (sbUpd s1 rErr []))
      dsimp only [s1] at hpost; rw [sbUpd_upd] at hpost
      exact sb_weaken (sb_seq1 ec hpost) (by omega)

private def hornerIdx : Nat → Word → Nat
  | acc, [] => acc
  | acc, b :: bs => hornerIdx (2 * acc + if b then 1 else 0) bs

private theorem wordPos_append (ws1 ws2 : List Word) (z : Word) :
    wordPos (ws1 ++ ws2) z = if z ∈ ws1 then wordPos ws1 z else ws1.length + wordPos ws2 z := by
  induction ws1 with
  | nil => simp
  | cons w ws ih =>
      simp only [List.cons_append, List.mem_cons, List.length_cons, wordPos]
      by_cases hzw : z = w
      · simp [hzw]
      · simp only [hzw, false_or, ↓reduceIte, ih]
        split <;> omega

private theorem wordPos_map {f : Word → Word} (hf : ∀ a b, f a = f b → a = b)
    (ws : List Word) (z : Word) : wordPos (ws.map f) (f z) = wordPos ws z := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.map_cons, wordPos]
      by_cases h : z = w
      · simp [h]
      · have hne : f z ≠ f w := fun hfw => h (hf z w hfw)
        simp [h, hne, ih]

private theorem hornerIdx_eq (acc : Nat) (z : Word) :
    hornerIdx acc z = acc * 2 ^ z.length + ConstructiveKarpLipton.wordIndex z.length z := by
  induction z generalizing acc with
  | nil => simp [hornerIdx, ConstructiveKarpLipton.wordIndex, ConstructiveKarpLipton.wordsOfLen,
      ConstructiveKarpLipton.wordPos]
  | cons b bs ih =>
      simp only [hornerIdx, ih, List.length_cons]
      have hmem : bs ∈ ConstructiveKarpLipton.wordsOfLen bs.length :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff bs.length bs).mpr rfl
      cases b with
      | false =>
          have hmf : (false :: bs) ∈ (ConstructiveKarpLipton.wordsOfLen bs.length).map (false :: ·) :=
            List.mem_map_of_mem hmem
          have hwi : ConstructiveKarpLipton.wordIndex (bs.length + 1) (false :: bs) =
              ConstructiveKarpLipton.wordIndex bs.length bs := by
            simp only [ConstructiveKarpLipton.wordIndex, ConstructiveKarpLipton.wordsOfLen,
              wordPos_append, hmf, ↓reduceIte]
            exact wordPos_map (fun _ _ h => List.cons.inj h |>.2) _ _
          rw [hwi]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.pow_succ]; ring
      | true =>
          have hnot : (true :: bs) ∉ (ConstructiveKarpLipton.wordsOfLen bs.length).map (false :: ·) := by
            simp [List.mem_map]
          have hwi : ConstructiveKarpLipton.wordIndex (bs.length + 1) (true :: bs) =
              2 ^ bs.length + ConstructiveKarpLipton.wordIndex bs.length bs := by
            simp only [ConstructiveKarpLipton.wordIndex, ConstructiveKarpLipton.wordsOfLen,
              wordPos_append, hnot, ↓reduceIte, List.length_map, ConstructiveKarpLipton.wordsOfLen_length]
            rw [wordPos_map (fun _ _ h => List.cons.inj h |>.2)]
          rw [hwi]; simp only [↓reduceIte, Nat.pow_succ]; ring

private theorem hornerIdx_ge_self (acc : Nat) (z : Word) : acc ≤ hornerIdx acc z := by
  induction z generalizing acc with
  | nil => simp [hornerIdx]
  | cons b bs ih =>
      simp only [hornerIdx]
      exact Nat.le_trans (by omega) (ih _)

/-- Canonical packet encoding `(n, T, z)` for `ConstructiveKarpLipton.evalTable`:
returns `evalTable n T z` on `bmTuple3 (SATCertificate.unary n) T z`, and
`false` on malformed packets. -/
def evalTablePacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (nu, tz) =>
      match SATCertificate.parseUnary nu with
      | some (n, []) =>
          match unpackPairProof tz with
          | none => false
          | some (T, z) => ConstructiveKarpLipton.evalTable n T z
      | _ => false

/-- On well-formed `bmTuple3 (unary n) T z` packets, `evalTablePacket` agrees
with `ConstructiveKarpLipton.evalTable n T z`. -/
@[simp] theorem evalTablePacket_bmTuple3 (n : Nat) (T z : Word) :
    evalTablePacket (bmTuple3 (SATCertificate.unary n) T z) =
      ConstructiveKarpLipton.evalTable n T z := by
  simp only [evalTablePacket, bmTuple3, unpackPairProof_pairProof]
  have hp : SATCertificate.parseUnary (SATCertificate.unary n ++ []) = some (n, []) :=
    SATCertificate.parseUnary_append n []
  rw [List.append_nil] at hp
  simp [hp]

private def sbEvalTableCore (k : Nat) (rT rZ rAcc rOut rTmpA rTmpB rScr rErr : Fin k) :
    StackBlock k 2 :=
  let stepTail : StackBlock k 2 :=
    sbSeq1 (sbCopyWord k rAcc rTmpA rScr)
      (sbSeq1 (sbPushLenOnes k rT rTmpB rScr)
        (sbSeq2 (sbLtLen k rTmpA rTmpB rErr)
          (sbRet 1)
          (sbSeq1 (sbClear k rZ) (sbSeq1 (sbClear k rAcc) (sbSeq1 (.push rErr true) (sbRet 0))))))
  let body : StackBlock k 2 :=
    sbIfPop rZ (sbRet 0)
      (sbSeq1 (sbDoubleUnary k rAcc rScr) stepTail)
      (sbSeq1 (sbDoubleUnary k rAcc rScr) (sbSeq1 (.push rAcc true) stepTail))
  sbSeq1 (.loop body)
    (sbIfPop rErr
      (sbSeq2 (sbGetNth k rT rAcc rOut rScr rErr)
        (sbIfPop rOut (sbRet 0) (sbRet 0) (sbRet 1))
        (sbRet 0))
      (sbRet 0)
      (sbRet 0))

private theorem sb_evalTableCore {k : Nat} {rT rZ rAcc rOut rTmpA rTmpB rScr rErr : Fin k}
    (h12 : rT ≠ rZ) (h13 : rT ≠ rAcc) (h14 : rT ≠ rOut) (h15 : rT ≠ rTmpA)
    (h16 : rT ≠ rTmpB) (h17 : rT ≠ rScr) (h18 : rT ≠ rErr)
    (h23 : rZ ≠ rAcc) (h25 : rZ ≠ rTmpA) (h26 : rZ ≠ rTmpB)
    (h27 : rZ ≠ rScr) (h28 : rZ ≠ rErr)
    (h34 : rAcc ≠ rOut) (h35 : rAcc ≠ rTmpA) (h36 : rAcc ≠ rTmpB) (h37 : rAcc ≠ rScr)
    (h38 : rAcc ≠ rErr)
    (h47 : rOut ≠ rScr) (h48 : rOut ≠ rErr)
    (h56 : rTmpA ≠ rTmpB) (h57 : rTmpA ≠ rScr) (h58 : rTmpA ≠ rErr)
    (h67 : rTmpB ≠ rScr) (h68 : rTmpB ≠ rErr) (h78 : rScr ≠ rErr)
    (T z : Word) (st : SBState k)
    (ht : st rT = T) (hz : st rZ = z) (hacc : st rAcc = [])
    (ha : st rTmpA = []) (hb : st rTmpB = []) (hs : st rScr = []) (he : st rErr = []) :
    ∃ st', SB (sbEvalTableCore k rT rZ rAcc rOut rTmpA rTmpB rScr rErr) st
      (if OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex z.length z) then 1 else 0)
      st' (56 * (z.length + 1) * (T.length + 1) + 2 * (z.length + 1) ^ 2 + 65) := by
  let stepTail : StackBlock k 2 :=
    sbSeq1 (sbCopyWord k rAcc rTmpA rScr)
      (sbSeq1 (sbPushLenOnes k rT rTmpB rScr)
        (sbSeq2 (sbLtLen k rTmpA rTmpB rErr)
          (sbRet 1)
          (sbSeq1 (sbClear k rZ) (sbSeq1 (sbClear k rAcc) (sbSeq1 (.push rErr true) (sbRet 0))))))
  let body : StackBlock k 2 :=
    sbIfPop rZ (sbRet 0)
      (sbSeq1 (sbDoubleUnary k rAcc rScr) stepTail)
      (sbSeq1 (sbDoubleUnary k rAcc rScr) (sbSeq1 (.push rAcc true) stepTail))
  have htail : ∀ (zs : Word) (accNew : Nat) (s0 : SBState k),
      s0 rT = T → s0 rZ = zs → s0 rAcc = List.replicate accNew true →
      accNew ≤ 2 * T.length + 1 →
      s0 rTmpA = [] → s0 rTmpB = [] → s0 rScr = [] → s0 rErr = [] →
      SB stepTail s0 (if accNew < T.length then 1 else 0)
        (if accNew < T.length then s0
         else sbUpd (sbUpd (sbUpd s0 rZ []) rAcc []) rErr [true])
        (33 * T.length + 2 * zs.length + 40) := by
    intro zs accNew s0 h0t h0z h0acc h0le h0a h0b h0s h0e
    have e1 := sb_copyWord h35 h37 h57 s0 h0s
    let s1 := sbUpd s0 rTmpA (s0 rAcc ++ s0 rTmpA)
    have hs1_t : s1 rT = T := by dsimp only [s1]; sb_rw; exact h0t
    have hs1_s : s1 rScr = [] := by dsimp only [s1]; sb_rw; exact h0s
    have e2 := sb_pushLenOnes h16 h17 h67 s1 hs1_s
    let s2 := sbUpd s1 rTmpB (List.replicate (s1 rT).length true ++ s1 rTmpB)
    have hs2_e : s2 rErr = [] := by dsimp only [s2, s1]; sb_rw; exact h0e
    have e3 := sb_ltLen h56 h58 h68 s2 hs2_e
    have hs2_a : (s2 rTmpA).length = accNew := by
      dsimp only [s2, s1]; sb_rw; rw [h0acc, h0a, List.append_nil, List.length_replicate]
    have hs2_b : (s2 rTmpB).length = T.length := by
      dsimp only [s2]; sb_rw; rw [hs1_t]
      have hs1_b : s1 rTmpB = [] := by dsimp only [s1]; sb_rw; exact h0b
      rw [hs1_b, List.append_nil, List.length_replicate]
    rw [hs2_a, hs2_b] at e3
    have hs3_eq : sbUpd (sbUpd (sbUpd s2 rTmpA []) rTmpB []) rErr [] = s0 := by
      funext i; by_cases he' : i = rErr
      · rw [he']; sb_rw; exact h0e.symm
      · by_cases hb' : i = rTmpB
        · rw [hb']; sb_rw; exact h0b.symm
        · by_cases ha' : i = rTmpA
          · rw [ha']; sb_rw; exact h0a.symm
          · dsimp only [s2, s1]; sb_rw
    rw [hs3_eq] at e3
    by_cases hlt : accNew < T.length
    · simp only [hlt, ↓reduceIte] at e3 ⊢
      have hc1 : (s0 rAcc).length ≤ 2 * T.length + 1 := by rw [h0acc, List.length_replicate]; exact h0le
      have hc2 : (s1 rT).length = T.length := by rw [hs1_t]
      exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 e3 (sb_ret (1 : Fin 2) s0)))) (by omega)
    · simp only [hlt, ↓reduceIte] at e3 ⊢
      let s4 := sbUpd s0 rZ []
      let s5 := sbUpd s4 rAcc []
      let s6 := sbUpd s5 rErr [true]
      have ec1 := sb_clear rZ s0
      have ec2 := sb_clear rAcc s4
      have ep : SB (.push rErr true) s5 0 s6 1 := by
        have h := sb_push rErr true s5
        have hse : s5 rErr = [] := by dsimp only [s5, s4]; sb_rw; exact h0e
        rwa [hse] at h
      have ebreak := sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep (sb_ret (0 : Fin 2) s6)))
      have hc1 : (s0 rAcc).length ≤ 2 * T.length + 1 := by rw [h0acc, List.length_replicate]; exact h0le
      have hc2 : (s1 rT).length = T.length := by rw [hs1_t]
      have hcz : (s0 rZ).length = zs.length := by rw [h0z]
      have hcacc : (s4 rAcc).length ≤ 2 * T.length + 1 := by
        dsimp only [s4]; sb_rw; rw [h0acc, List.length_replicate]; exact h0le
      exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 e3 ebreak))) (by omega)
  have hloop : ∀ (N : Nat) (zs : Word) (acc : Nat) (s0 : SBState k),
      zs.length ≤ N → (acc < T.length ∨ acc = 0) →
      s0 rT = T → s0 rZ = zs → s0 rAcc = List.replicate acc true →
      s0 rTmpA = [] → s0 rTmpB = [] → s0 rScr = [] → s0 rErr = [] →
      SB (.loop body) s0 0
        (if hornerIdx acc zs < T.length ∨ (zs = [] ∧ acc = 0) then
          sbUpd (sbUpd s0 rZ []) rAcc (List.replicate (hornerIdx acc zs) true)
         else sbUpd (sbUpd (sbUpd s0 rZ []) rAcc []) rErr [true])
        ((zs.length + 1) * (44 * T.length + 2 * zs.length + 48)) := by
    intro N; induction N with
    | zero =>
        intro zs acc s0 hzle hinv h0t h0z h0acc _ _ _ _
        cases zs with
        | cons _ _ => simp at hzle
        | nil =>
            have heq : sbUpd (sbUpd s0 rZ []) rAcc (List.replicate acc true) = s0 := by
              funext i; by_cases ha' : i = rAcc
              · rw [ha']; sb_rw; exact h0acc.symm
              · by_cases hz' : i = rZ
                · rw [hz']; sb_rw; exact h0z.symm
                · sb_rw
            by_cases hlt : acc < T.length
            · simp only [hornerIdx, hlt, true_or, ↓reduceIte, heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_empty h0z (sb_ret (0 : Fin 2) s0)))
                (by simp only [List.length_nil]; nlinarith)
            · have ha0 : acc = 0 := hinv.resolve_left hlt
              rw [ha0] at heq
              simp only [hornerIdx, ha0, and_self, or_true, ↓reduceIte, heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_empty h0z (sb_ret (0 : Fin 2) s0)))
                (by simp only [List.length_nil]; nlinarith)
    | succ N ih =>
        intro zs acc s0 hzle hinv h0t h0z h0acc h0a h0b h0s h0e
        cases zs with
        | nil =>
            have heq : sbUpd (sbUpd s0 rZ []) rAcc (List.replicate acc true) = s0 := by
              funext i; by_cases ha' : i = rAcc
              · rw [ha']; sb_rw; exact h0acc.symm
              · by_cases hz' : i = rZ
                · rw [hz']; sb_rw; exact h0z.symm
                · sb_rw
            by_cases hlt : acc < T.length
            · simp only [hornerIdx, hlt, true_or, ↓reduceIte, heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_empty h0z (sb_ret (0 : Fin 2) s0)))
                (by simp only [List.length_nil]; nlinarith)
            · have ha0 : acc = 0 := hinv.resolve_left hlt
              rw [ha0] at heq
              simp only [hornerIdx, ha0, and_self, or_true, ↓reduceIte, heq]
              exact sb_weaken (sb_loop_exit (sb_ifPop_empty h0z (sb_ret (0 : Fin 2) s0)))
                (by simp only [List.length_nil]; nlinarith)
        | cons b bs =>
            let s1 := sbUpd s0 rZ bs
            have hs1_acc : s1 rAcc = List.replicate acc true := by dsimp only [s1]; sb_rw; exact h0acc
            have hs1_scr : s1 rScr = [] := by dsimp only [s1]; sb_rw; exact h0s
            have edbl := sb_doubleUnary h37 s1 hs1_scr
            rw [hs1_acc, List.length_replicate] at edbl
            let accNew := 2 * acc + if b then 1 else 0
            let s2 := sbUpd s1 rAcc (List.replicate accNew true)
            have hle_t : acc ≤ T.length := by rcases hinv with h | h <;> omega
            have hle_new : accNew ≤ 2 * T.length + 1 := by
              dsimp only [accNew]; cases b <;> simp <;> omega
            have hs2_t : s2 rT = T := by dsimp only [s2, s1]; sb_rw; exact h0t
            have hs2_z : s2 rZ = bs := by dsimp only [s2, s1]; sb_rw
            have hs2_acc : s2 rAcc = List.replicate accNew true := by dsimp only [s2]; sb_rw
            have hs2_a : s2 rTmpA = [] := by dsimp only [s2, s1]; sb_rw; exact h0a
            have hs2_b : s2 rTmpB = [] := by dsimp only [s2, s1]; sb_rw; exact h0b
            have hs2_s : s2 rScr = [] := by dsimp only [s2, s1]; sb_rw; exact h0s
            have hs2_e : s2 rErr = [] := by dsimp only [s2, s1]; sb_rw; exact h0e
            have et := htail bs accNew s2 hs2_t hs2_z hs2_acc hle_new hs2_a hs2_b hs2_s hs2_e
            have e_body : SB body s0 (if accNew < T.length then 1 else 0)
                (if accNew < T.length then s2 else sbUpd (sbUpd (sbUpd s2 rZ []) rAcc []) rErr [true])
                (44 * T.length + 2 * bs.length + 47) := by
              cases b
              · have hs2_eq : sbUpd s1 rAcc (List.replicate (2 * acc) true) = s2 := by
                  dsimp only [s2, accNew]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                rw [hs2_eq] at edbl
                have e_seq := sb_seq1 edbl et
                exact sb_weaken (sb_ifPop_false h0z e_seq) (by omega)
              · let s1d := sbUpd s1 rAcc (List.replicate (2 * acc) true)
                have ep : SB (.push rAcc true) s1d 0 s2 1 := by
                  have h := sb_push rAcc true s1d
                  have h_eq : sbUpd s1d rAcc (true :: s1d rAcc) = s2 := by
                    dsimp only [s1d, s2, accNew]; rw [sbUpd_self, sbUpd_upd]; rfl
                  rwa [h_eq] at h
                have e_seq := sb_seq1 edbl (sb_seq1 ep et)
                exact sb_weaken (sb_ifPop_true h0z e_seq) (by omega)
            by_cases hlt : accNew < T.length
            · simp only [hlt, ↓reduceIte] at e_body
              have eih := ih bs accNew s2 (by simp only [List.length_cons] at hzle; omega) (Or.inl hlt)
                hs2_t hs2_z hs2_acc hs2_a hs2_b hs2_s hs2_e
              have hhor : hornerIdx acc (b :: bs) = hornerIdx accNew bs := rfl
              have heq_t : sbUpd (sbUpd s2 rZ []) rAcc (List.replicate (hornerIdx accNew bs) true) =
                  sbUpd (sbUpd s0 rZ []) rAcc (List.replicate (hornerIdx acc (b :: bs)) true) := by
                rw [hhor]; funext i; by_cases ha' : i = rAcc
                · rw [ha']; sb_rw
                · by_cases hz' : i = rZ
                  · rw [hz']; sb_rw
                  · dsimp only [s2, s1]; sb_rw
              have heq_f : sbUpd (sbUpd (sbUpd s2 rZ []) rAcc []) rErr [true] =
                  sbUpd (sbUpd (sbUpd s0 rZ []) rAcc []) rErr [true] := by
                funext i; by_cases he' : i = rErr
                · rw [he']; sb_rw
                · by_cases ha' : i = rAcc
                  · rw [ha']; sb_rw
                  · by_cases hz' : i = rZ
                    · rw [hz']; sb_rw
                    · dsimp only [s2, s1]; sb_rw
              have hcond : (hornerIdx accNew bs < T.length ∨ (bs = [] ∧ accNew = 0)) ↔
                  (hornerIdx acc (b :: bs) < T.length ∨ (b :: bs = [] ∧ acc = 0)) := by
                by_cases hb0 : bs = []
                · subst hb0
                  change (accNew < T.length ∨ ([] = [] ∧ accNew = 0)) ↔ (accNew < T.length ∨ (b :: [] = [] ∧ acc = 0))
                  simp [hlt]
                · simp [hhor, hb0]
              simp only [hcond, heq_t, heq_f] at eih
              exact sb_weaken (sb_loop_step e_body eih) (by simp only [List.length_cons]; nlinarith)
            · simp only [hlt, ↓reduceIte] at e_body
              have hge_hor : ¬ (hornerIdx acc (b :: bs) < T.length) := by
                have h1 := hornerIdx_ge_self accNew bs
                change accNew ≤ hornerIdx acc (b :: bs) at h1
                omega
              have heq_f : sbUpd (sbUpd (sbUpd s2 rZ []) rAcc []) rErr [true] =
                  sbUpd (sbUpd (sbUpd s0 rZ []) rAcc []) rErr [true] := by
                funext i; by_cases he' : i = rErr
                · rw [he']; sb_rw
                · by_cases ha' : i = rAcc
                  · rw [ha']; sb_rw
                  · by_cases hz' : i = rZ
                    · rw [hz']; sb_rw
                    · dsimp only [s2, s1]; sb_rw
              have hcond_f : ¬ (hornerIdx acc (b :: bs) < T.length ∨ (b :: bs = [] ∧ acc = 0)) := by
                simp [hge_hor]
              simp only [hcond_f, ↓reduceIte, ← heq_f]
              exact sb_weaken (sb_loop_exit e_body) (by simp only [List.length_cons]; nlinarith)
  have e1 := hloop z.length z 0 st (Nat.le_refl _) (Or.inr rfl) ht hz
    (by rw [hacc]; rfl) ha hb hs he
  by_cases hlt : hornerIdx 0 z < T.length
  · simp only [hlt, true_or, ↓reduceIte] at e1
    let s1 := sbUpd (sbUpd st rZ []) rAcc (List.replicate (hornerIdx 0 z) true)
    have hs1_t : s1 rT = T := by dsimp only [s1]; sb_rw; exact ht
    have hs1_acc : (s1 rAcc).length = hornerIdx 0 z := by
      dsimp only [s1]; sb_rw; rw [List.length_replicate]
    have hs1_scr : s1 rScr = [] := by dsimp only [s1]; sb_rw; exact hs
    have hs1_err : s1 rErr = [] := by dsimp only [s1]; sb_rw; exact he
    have eg := sb_getNth h13 h14 h17 h18 h34 h37 h38 h47 h48 h78 s1 hs1_scr hs1_err
    have hlt_s1 : (s1 rAcc).length < (s1 rT).length := by rw [hs1_acc, hs1_t]; exact hlt
    simp only [hlt_s1, ↓reduceIte] at eg
    let bit := (s1 rT).getD (s1 rAcc).length false
    have hbit_eq : bit = OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex z.length z) := by
      dsimp only [bit]
      rw [hs1_t, hs1_acc, hornerIdx_eq, Nat.zero_mul, Nat.zero_add, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
    let s2 := sbUpd (sbUpd s1 rAcc []) rOut (bit :: s1 rOut)
    let s3 := sbUpd s2 rOut (s1 rOut)
    have ebit : SB (sbIfPop rOut (sbRet (0 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (1 : Fin 2))) s2
        (if bit then 1 else 0) s3 2 := by
      cases hbit : bit
      · have hs2_out : s2 rOut = false :: s1 rOut := by dsimp only [s2]; sb_rw; rw [hbit]
        exact sb_weaken (sb_ifPop_false hs2_out (sb_ret (0 : Fin 2) s3)) (by omega)
      · have hs2_out : s2 rOut = true :: s1 rOut := by dsimp only [s2]; sb_rw; rw [hbit]
        exact sb_weaken (sb_ifPop_true hs2_out (sb_ret (1 : Fin 2) s3)) (by omega)
    have h1a : (s1 rAcc).length ≤ T.length := by rw [hs1_acc]; omega
    have h1t : (s1 rT).length = T.length := by rw [hs1_t]
    rw [← hbit_eq]
    exact ⟨s3, sb_weaken (sb_seq1 e1 (sb_ifPop_empty hs1_err (sb_seq2_0 eg ebit))) (by nlinarith)⟩
  · by_cases hz0 : z = []
    · subst hz0
      have hT0 : T = [] := by
        simp only [hornerIdx] at hlt
        exact List.length_eq_zero_iff.mp (by omega)
      subst hT0
      simp only [or_true, and_self, ↓reduceIte] at e1
      let s1 := sbUpd (sbUpd st rZ []) rAcc (List.replicate (hornerIdx 0 []) true)
      have hs1_scr : s1 rScr = [] := by dsimp only [s1]; sb_rw; exact hs
      have hs1_err : s1 rErr = [] := by dsimp only [s1]; sb_rw; exact he
      have eg := sb_getNth h13 h14 h17 h18 h34 h37 h38 h47 h48 h78 s1 hs1_scr hs1_err
      have hnlt : ¬ ((s1 rAcc).length < (s1 rT).length) := by
        dsimp only [s1]; sb_rw; simp [ht]
      simp only [hnlt, ↓reduceIte] at eg
      have hlook : OracleCircuit.lookup [] (ConstructiveKarpLipton.wordIndex ([] : Word).length []) = false := rfl
      rw [hlook]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1len : (s1 rAcc).length = 0 := by dsimp only [s1]; sb_rw; rfl
      have h2len : (s1 rT).length = 0 := by dsimp only [s1]; sb_rw; rw [ht]; rfl
      exact ⟨_, sb_weaken (sb_seq1 e1 (sb_ifPop_empty hs1_err
        (sb_seq2_1 (B₀ := sbIfPop rOut (sbRet 0) (sbRet 0) (sbRet 1)) eg
          (sb_ret (0 : Fin 2) (sbUpd s1 rAcc [])))))
        (by rw [h1len, h2len]; simp only [List.length_nil]; omega)⟩
    · simp only [hlt, hz0, false_and, or_self, ↓reduceIte] at e1
      have hge : T.length ≤ ConstructiveKarpLipton.wordIndex z.length z := by
        have h := hornerIdx_eq 0 z
        rw [Nat.zero_mul, Nat.zero_add] at h
        omega
      have hlook : OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex z.length z) = false := by
        simp only [OracleCircuit.lookup, List.getElem?_eq_none hge, Option.getD_none]
      rw [hlook]; simp only [Bool.false_eq_true, ↓reduceIte]
      let s1 := sbUpd (sbUpd (sbUpd st rZ []) rAcc []) rErr [true]
      have hs1_err : s1 rErr = [true] := by dsimp only [s1]; sb_rw
      exact ⟨sbUpd s1 rErr [], sb_weaken (sb_seq1 e1 (sb_ifPop_true hs1_err
        (sb_ret (0 : Fin 2) (sbUpd s1 rErr [])))) (by nlinarith)⟩

private def sbEvalTableTail : StackBlock 10 2 :=
  sbSeq1 (sbPushLenOnes 10 1 6 8)
    (sbSeq2 (sbEqLen 10 6 4 9)
      (sbEvalTableCore 10 3 1 5 4 6 7 8 9)
      (sbRet 0))

private theorem sb_evalTableTail (n : Nat) (T z : Word) (st : SBState 10)
    (h1 : st 1 = z) (h3 : st 3 = T) (h4 : st 4 = List.replicate n true)
    (h5 : st 5 = []) (h6 : st 6 = []) (h7 : st 7 = []) (h8 : st 8 = []) (h9 : st 9 = []) :
    ∃ st', SB sbEvalTableTail st (if ConstructiveKarpLipton.evalTable n T z then 1 else 0) st'
      (56 * ((n + 1) * (T.length + 1)) + 2 * (n + 1) ^ 2 + 12 * z.length + 6 * n + 85) := by
  have e4 := @sb_pushLenOnes 10 1 6 8 (by decide) (by decide) (by decide) st h8
  let s4 := sbUpd st 6 (List.replicate (st 1).length true ++ st 6)
  have hs4_1 : s4 1 = z := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h1
  have hs4_3 : s4 3 = T := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h3
  have hs4_4 : s4 4 = List.replicate n true := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h4
  have hs4_5 : s4 5 = [] := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h5
  have hs4_6 : (s4 6).length = z.length := by
    dsimp only [s4]; rw [sbUpd_self, h6, List.append_nil, List.length_replicate, h1]
  have hs4_7 : s4 7 = [] := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h7
  have hs4_8 : s4 8 = [] := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h8
  have hs4_9 : s4 9 = [] := by dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact h9
  have e5 := @sb_eqLen 10 6 4 9 (by decide) (by decide) (by decide) s4 hs4_9
  rw [hs4_6, hs4_4, List.length_replicate] at e5
  let s5 := sbUpd (sbUpd (sbUpd s4 6 []) 4 []) 9 []
  have hs5_3 : s5 3 = T := by
    dsimp only [s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs4_3
  have hs5_1 : s5 1 = z := by
    dsimp only [s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs4_1
  have hs5_5 : s5 5 = [] := by
    dsimp only [s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs4_5
  have hs5_6 : s5 6 = [] := by
    dsimp only [s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
  have hs5_7 : s5 7 = [] := by
    dsimp only [s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs4_7
  have hs5_8 : s5 8 = [] := by
    dsimp only [s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs4_8
  have hs5_9 : s5 9 = [] := by
    dsimp only [s5]; rw [sbUpd_self]
  have h31 : (st 1).length = z.length := by rw [h1]
  have h44 : (s4 4).length = n := by rw [hs4_4, List.length_replicate]
  by_cases hzn : z.length = n
  · simp only [ConstructiveKarpLipton.evalTable, hzn, ↓reduceIte]
    simp only [hzn, ↓reduceIte] at e5
    obtain ⟨st6, hsb6⟩ := @sb_evalTableCore 10 3 1 5 4 6 7 8 9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      T z s5 hs5_3 hs5_1 hs5_5 hs5_6 hs5_7 hs5_8 hs5_9
    rw [hzn] at hsb6
    refine ⟨st6, sb_weaken (sb_seq1 e4 (sb_seq2_0 e5 hsb6)) ?_⟩
    rw [h31, Nat.mul_assoc 56 (n + 1) (T.length + 1)]
    omega
  · simp only [ConstructiveKarpLipton.evalTable, hzn, ↓reduceIte, Bool.false_eq_true]
    simp only [hzn, ↓reduceIte] at e5
    refine ⟨s5, sb_weaken (sb_seq1 e4 (sb_seq2_1 e5 (sb_ret (0 : Fin 2) s5))) ?_⟩
    rw [h31]
    have hsq : 0 ≤ 2 * (n + 1) ^ 2 := Nat.zero_le _
    omega

private def sbEvalTable : StackBlock 10 2 :=
  sbSeq2 (sbUnpackPair 10 0 1 2 8)
    (sbSeq2 (sbParseUnary 10 1 4 9)
      (sbIfPop 1
        (sbSeq2 (sbUnpackPair 10 2 3 1 8) sbEvalTableTail (sbRet 0))
        (sbRet 0) (sbRet 0))
      (sbRet 0))
    (sbRet 0)

/-- `evalTablePacket` lies in genuine clocked polynomial time `InBM_P`. -/
theorem evalTable_inBM_P : InBM_P evalTablePacket := by
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ pkt : Word, bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (evalTablePacket pkt) := by
    refine sb_poly (by omega : 0 < 10) sbEvalTable evalTablePacket 120 2 fun pkt => ?_
    let st0 : SBState 10 := fun i => if i.val = 0 then pkt else []
    have hst0 : ∀ i : Fin 10, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    cases hunp1 : unpackPairProof pkt with
    | none =>
        simp only [evalTablePacket, hunp1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨st1, hsb1, _⟩ := @sb_unpackPair_none 10 0 1 2 8 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) pkt st0 rfl (hst0 1 (by decide)) (hst0 2 (by decide))
          (hst0 8 (by decide)) hunp1
        exact ⟨st1, sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) (by nlinarith)⟩
    | some p1 =>
        obtain ⟨nu, tz⟩ := p1
        have hpkt_eq : pkt = pairProof nu tz := unpackPairProof_sound hunp1
        have hlen1 : nu.length + tz.length ≤ pkt.length := by
          rw [hpkt_eq]; simp only [pairProof, List.length_append, SATCertificate.unary_length]; omega
        have e1 := @sb_unpackPair_some 10 0 1 2 8 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) nu tz st0 hpkt_eq (hst0 1 (by decide)) (hst0 2 (by decide))
          (hst0 8 (by decide))
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 1 nu) 2 tz
        cases hpu : SATCertificate.parseUnary nu with
        | none =>
            simp only [evalTablePacket, hunp1, hpu, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨st2, hsb2, _⟩ := @sb_parseUnary_none 10 1 4 9 (by decide) (by decide) (by decide) s1
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]; exact hpu)
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hst0 9 (by decide))
            have hb_len : (s1 1).length = nu.length := by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]
            refine ⟨st2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hsb2 (sb_ret (0 : Fin 2) st2))) ?_⟩
            rw [← hpkt_eq, hb_len]; nlinarith
        | some pr =>
            obtain ⟨n, rest⟩ := pr
            have hnu_eq : nu = SATCertificate.unary n ++ rest := SATCertificate.parseUnary_sound hpu
            have hn_le : n ≤ nu.length := by
              rw [hnu_eq, List.length_append, SATCertificate.unary_length]; omega
            have e2 := @sb_parseUnary_some 10 1 4 9 (by decide) (by decide) (by decide) n rest s1
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]; exact hnu_eq)
              (by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hst0 9 (by decide))
            let s2 := sbUpd (sbUpd s1 1 rest) 4 (List.replicate n true ++ s1 4)
            have hs2_1 : s2 1 = rest := by dsimp only [s2]; rw [sbUpd_ne _ (by decide), sbUpd_self]
            have hs2_2 : s2 2 = tz := by
              dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
            have hs2_4 : s2 4 = List.replicate n true := by
              dsimp only [s2, s1]; rw [sbUpd_self, sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                hst0 4 (by decide), List.append_nil]
            cases rest with
            | cons b0 rtail =>
                simp only [evalTablePacket, hunp1, hpu, Bool.false_eq_true, ↓reduceIte]
                let s3 := sbUpd s2 1 rtail
                have e_pop : SB (sbIfPop 1 (sbSeq2 (sbUnpackPair 10 2 3 1 8) sbEvalTableTail (sbRet 0))
                    (sbRet 0) (sbRet 0)) s2 0 s3 2 := by
                  cases b0
                  · exact sb_ifPop_false hs2_1 (sb_ret (0 : Fin 2) s3)
                  · exact sb_ifPop_true hs2_1 (sb_ret (0 : Fin 2) s3)
                refine ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 e_pop)) ?_⟩
                rw [← hpkt_eq]; nlinarith
            | nil =>
                cases hunp2 : unpackPairProof tz with
                | none =>
                    simp only [evalTablePacket, hunp1, hpu, hunp2, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨st3, hsb3, _⟩ := @sb_unpackPair_none 10 2 3 1 8 (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) tz s2 hs2_2
                      (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hst0 3 (by decide))
                      hs2_1
                      (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hst0 8 (by decide))
                      hunp2
                    refine ⟨st3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_ifPop_empty hs2_1
                      (sb_seq2_1 hsb3 (sb_ret (0 : Fin 2) st3))))) ?_⟩
                    rw [← hpkt_eq]; nlinarith
                | some p2 =>
                    obtain ⟨T, z⟩ := p2
                    have htz_eq : tz = pairProof T z := unpackPairProof_sound hunp2
                    have hlen2 : T.length + z.length ≤ tz.length := by
                      rw [htz_eq]; simp only [pairProof, List.length_append, SATCertificate.unary_length]; omega
                    have e3 := @sb_unpackPair_some 10 2 3 1 8 (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) T z s2
                      (by rw [hs2_2]; exact htz_eq)
                      (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hst0 3 (by decide))
                      hs2_1
                      (by dsimp only [s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hst0 8 (by decide))
                    let s3 := sbUpd (sbUpd (sbUpd s2 2 []) 3 T) 1 z
                    have hs3_1 : s3 1 = z := by dsimp only [s3]; rw [sbUpd_self]
                    have hs3_3 : s3 3 = T := by dsimp only [s3]; rw [sbUpd_ne _ (by decide), sbUpd_self]
                    have hs3_4 : s3 4 = List.replicate n true := by
                      dsimp only [s3]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs2_4
                    have hs3_5 : s3 5 = [] := by
                      dsimp only [s3, s2, s1]; iterate 7 (rw [sbUpd_ne _ (by decide)])
                      exact hst0 5 (by decide)
                    have hs3_6 : s3 6 = [] := by
                      dsimp only [s3, s2, s1]; iterate 7 (rw [sbUpd_ne _ (by decide)])
                      exact hst0 6 (by decide)
                    have hs3_7 : s3 7 = [] := by
                      dsimp only [s3, s2, s1]; iterate 7 (rw [sbUpd_ne _ (by decide)])
                      exact hst0 7 (by decide)
                    have hs3_8 : s3 8 = [] := by
                      dsimp only [s3, s2, s1]; iterate 7 (rw [sbUpd_ne _ (by decide)])
                      exact hst0 8 (by decide)
                    have hs3_9 : s3 9 = [] := by
                      dsimp only [s3, s2, s1]; iterate 7 (rw [sbUpd_ne _ (by decide)])
                      exact hst0 9 (by decide)
                    obtain ⟨st4, hsb4⟩ := sb_evalTableTail n T z s3 hs3_1 hs3_3 hs3_4 hs3_5 hs3_6 hs3_7 hs3_8 hs3_9
                    have hprod : (n + 1) * (T.length + 1) ≤ (pkt.length + 2) ^ 2 := by
                      have hnp : n ≤ pkt.length := by omega
                      have hTp : T.length ≤ pkt.length := by omega
                      nlinarith
                    have hsq2 : (n + 1) ^ 2 ≤ (pkt.length + 2) ^ 2 := by nlinarith
                    have hsq : pkt.length ≤ (pkt.length + 2) ^ 2 := by nlinarith
                    have hg4 : 4 ≤ (pkt.length + 2) ^ 2 := by nlinarith
                    simp only [evalTablePacket, hunp1, hpu, hunp2]
                    refine ⟨st4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_ifPop_empty hs2_1
                      (sb_seq2_0 e3 hsb4)))) ?_⟩
                    rw [← hpkt_eq, ← htz_eq]
                    omega
  rcases hp with ⟨p, ct, kt, hp⟩
  exact ⟨p, ct, kt, fun pkt => hp pkt⟩

/-- `OracleCircuit.parseUnary` and `SATCertificate.parseUnary` are definitionally equal decoders. -/
@[simp] theorem parseUnary_oracle_eq_sat (xs : Word) :
    OracleCircuit.parseUnary xs = SATCertificate.parseUnary xs := by
  induction xs with
  | nil => rfl
  | cons b tl ih =>
      cases b
      · rfl
      · simp [OracleCircuit.parseUnary, SATCertificate.parseUnary, ih]

end PNP.ClockedAlternationEvaluators
