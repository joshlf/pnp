import PNP.UniformOUHCollapse

/-!
# Input-Oblivious Unambiguous Hierarchies: `SOUP` Lowness (`TR26-352` Proposition 6.6)

This module establishes `SOUP` self-lowness (Edward A. Hirsch, *A note on input-oblivious
unambiguous hierarchies*, ECCC TR26-352, Proposition 6.6(2)) and reusable bounded-query
`StackBlock` simulation bridges directly on uniform clocked `BinaryMachine.Program`s and
`ClockedOracleMachine`s:

1. **Bounded-Query Oracle & Lift Wrappers:**
   - `sb_lift_apply` and `sb_evalOracle_bounded` exposing query-length and transcript-length
     invariants for nested `StackBlock` oracle composition.
2. **`SOUP` Lowness (`TR26-352` Proposition 6.6(2)):**
   - Verified `SOUP` witness-table pre-checker (`sbVerifySOUPTable`) and adaptive `SOUP` oracle
     simulation (`inBM_OUP_SOUP_subset_OUP`, `inBM_P_SOUP_subset_OUP`, `inBM_P_SOUP_subset_SOUP`).
   - Exact self-lowness collapses `OUP^{SOUP} = OUP` (`inBM_OUP_SOUP_eq_OUP`) and
     `SOUP^{SOUP} = SOUP` (`inBM_SOUP_SOUP_eq_SOUP`).

The tally `NP` and `OUH` collapse theorems (`§2.4`, `§4`) continue in
`PNP.UniformOUHTallyCollapse`.
-/

namespace PNP.UniformOUHMainTheorems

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

/-! ## Section 1: `SOUP` Lowness (`P^{SOUP} ⊆ SOUP`, `OUP^{SOUP} = OUP`, `SOUP^{SOUP} = SOUP`) -/

section SOUPLowness

/-- Inequality of `Fin` indices from inequality of underlying natural values. -/
theorem fin_ne_of_val' {k : Nat} {a b : Fin k} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-- Inequality of literal `Fin` elements from inequality of natural values. -/
theorem mkFin_ne' {k a b : Nat} {ha : a < k} {hb : b < k} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Monotonicity of `bmClock` in both coefficient and degree. -/
theorem bmClock_mono' {ct₁ kt₁ ct₂ kt₂ : Nat} (h1 : ct₁ ≤ ct₂) (h2 : kt₁ ≤ kt₂)
    (z : Word) : bmClock ct₁ kt₁ z ≤ bmClock ct₂ kt₂ z := by
  simp only [bmClock]
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) h2)

private theorem parseUnary_len_le' :
    ∀ {w r : Word} {n : Nat}, SATCertificate.parseUnary w = some (n, r) →
      n + r.length + 1 = w.length
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: t, _, _, h => by
      simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | true :: t, _, _, h => by
      simp only [SATCertificate.parseUnary] at h
      cases htl : SATCertificate.parseUnary t with
      | none => simp [htl] at h
      | some pr =>
          rcases pr with ⟨m, r'⟩
          simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; have := parseUnary_len_le' htl; simp; omega

private theorem parseUnary_eq' :
    ∀ {w r : Word} {n : Nat}, SATCertificate.parseUnary w = some (n, r) →
      w = List.replicate n true ++ false :: r
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: t, _, _, h => by
      simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | true :: t, _, _, h => by
      simp only [SATCertificate.parseUnary] at h
      cases htl : SATCertificate.parseUnary t with
      | none => simp [htl] at h
      | some pr =>
          rcases pr with ⟨m, r'⟩
          simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp [List.replicate_succ, parseUnary_eq' htl]

/-- Extracting a pair via `unpackPairProof` determines the `pairPacket` word. -/
theorem unpackPairProof_eq_pair' {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : pkt = pairPacket a b := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hpw := parseUnary_eq' hpu
        have hn : (rest.take n).length = n := List.length_take_of_le (by omega)
        simp only [pairPacket, pairProof, SATCertificate.unary, hn]
        rw [hpw]; simp [List.append_assoc, List.take_append_drop]
      · simp at h

/-- Components extracted via `unpackPairProof` fit within the input packet length. -/
theorem unpackPairProof_len_le' {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : a.length + b.length ≤ pkt.length := by
  have heq := unpackPairProof_eq_pair' h
  subst heq
  rw [pairPacket_length]
  omega

private theorem eval_eq_of_agree_len (M : ClockedOracleMachine) (O₁ O₂ : Word → Bool)
    (x : Word) (h : ∀ q : Word, q.length ≤ M.maxQueryLen x → O₁ q = O₂ q) :
    M.eval O₁ x = M.eval O₂ x := by
  have hans : ∀ r : Nat,
      bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen x) O₁ x r =
      bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen x) O₂ x r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        simp only [bmOracleAnswers, ih]
        rw [h _ (bmBuildQuery_length_le _ _ _ _ _ _ _)]
  simp only [ClockedOracleMachine.eval, bmOracleEval, hans]

/-- Same-witness relativized `SOUP^A`: `L` and `!L` admit `OUP^A` verifiers sharing the exact same
slice-wide oblivious witness `w_n` against every realization consistent with `A`. -/
def InBM_SOUP_Lang (A L : Word → Bool) : Prop :=
  ∃ (M_Y M_Z : ClockedOracleMachine) (cw kw : Nat),
    ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid A (fun q => !A q) O →
        (L x = true →
          M_Y.eval O (pairPacket x w) = some true ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M_Y.eval O (pairPacket x w') = some false) ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            M_Z.eval O (pairPacket x w') = some false)) ∧
        (L x = false →
          M_Z.eval O (pairPacket x w) = some true ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M_Z.eval O (pairPacket x w') = some false) ∧
          (∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            M_Y.eval O (pairPacket x w') = some false))

private def checkSOUPTableFrom (p_AY p_AZ : BinaryMachine.Program) (cA kA ctA ktA : Nat)
    (m : Nat) : Nat → Word → Bool
  | 0, cur => decide (cur = [])
  | rem + 1, cur =>
      match unpackPairProof cur with
      | none => false
      | some (v, tail) =>
          let q0 := List.replicate m false
          decide (v.length ≤ cA * (m + 1) ^ kA) &&
            (decide (BinaryMachine.evaluate p_AY (pairPacket q0 v)
                (bmClock ctA ktA (pairPacket q0 v)) = some true) ||
             decide (BinaryMachine.evaluate p_AZ (pairPacket q0 v)
                (bmClock ctA ktA (pairPacket q0 v)) = some true)) &&
            checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA (m + 1) rem tail

private theorem checkSOUPTableFrom_iff {A : Word → Bool}
    (p_AY p_AZ : BinaryMachine.Program) (cA kA ctA ktA : Nat)
    (u : Nat → Word)
    (hu : ∀ m : Nat, (u m).length ≤ cA * (m + 1) ^ kA ∧
      ∀ q : Word, q.length = m →
        (A q = true →
          BinaryMachine.evaluate p_AY (pairPacket q (u m))
            (bmClock ctA ktA (pairPacket q (u m))) = some true ∧
          (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA → v' ≠ u m →
            BinaryMachine.evaluate p_AY (pairPacket q v')
              (bmClock ctA ktA (pairPacket q v')) = some false) ∧
          (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA →
            BinaryMachine.evaluate p_AZ (pairPacket q v')
              (bmClock ctA ktA (pairPacket q v')) = some false)) ∧
        (A q = false →
          BinaryMachine.evaluate p_AZ (pairPacket q (u m))
            (bmClock ctA ktA (pairPacket q (u m))) = some true ∧
          (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA → v' ≠ u m →
            BinaryMachine.evaluate p_AZ (pairPacket q v')
              (bmClock ctA ktA (pairPacket q v')) = some false) ∧
          (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA →
            BinaryMachine.evaluate p_AY (pairPacket q v')
              (bmClock ctA ktA (pairPacket q v')) = some false))) :
    ∀ (rem m : Nat) (cur : Word),
      checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA m rem cur = true ↔
        cur = encList ((List.range rem).map fun j => u (m + j)) := by
  intro rem
  induction rem with
  | zero =>
      intro m cur
      simp [checkSOUPTableFrom, encList]
  | succ rem ih =>
      intro m cur
      have hrange : ((List.range (rem + 1)).map fun j => u (m + j)) =
          u m :: (List.range rem).map fun j => u (m + 1 + j) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]
      rw [hrange]
      simp only [checkSOUPTableFrom]
      constructor
      · intro hchk
        cases hup : unpackPairProof cur with
        | none => simp [hup] at hchk
        | some pr =>
            rcases pr with ⟨v, tail⟩
            simp only [hup, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨⟨hvlen, hor⟩, htail⟩
            have htail_eq := (ih (m + 1) tail).mp htail
            have hm_q : (List.replicate m false).length = m := List.length_replicate
            have hspec := (hu m).2 (List.replicate m false) hm_q
            have hv_eq : v = u m := by
              by_contra hne
              cases hA0 : A (List.replicate m false) with
              | true =>
                  have hs := hspec.1 hA0
                  rcases hor with hy | hz
                  · rw [hs.2.1 v hvlen hne] at hy; cases hy
                  · rw [hs.2.2 v hvlen] at hz; cases hz
              | false =>
                  have hs := hspec.2 hA0
                  rcases hor with hy | hz
                  · rw [hs.2.2 v hvlen] at hy; cases hy
                  · rw [hs.2.1 v hvlen hne] at hz; cases hz
            subst hv_eq
            have hcur_eq := unpackPairProof_eq_pair' hup
            rw [hcur_eq, htail_eq]
            rfl
      · intro hcur
        rw [hcur]
        change (match unpackPairProof (pairProof (u m)
            (encList ((List.range rem).map fun j => u (m + 1 + j)))) with
          | none => false
          | some (v, tail) =>
              decide (v.length ≤ cA * (m + 1) ^ kA) &&
              (decide (BinaryMachine.evaluate p_AY (pairPacket (List.replicate m false) v)
                  (bmClock ctA ktA (pairPacket (List.replicate m false) v)) = some true) ||
               decide (BinaryMachine.evaluate p_AZ (pairPacket (List.replicate m false) v)
                  (bmClock ctA ktA (pairPacket (List.replicate m false) v)) = some true)) &&
              checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA (m + 1) rem tail) = true
        rw [unpackPairProof_pairProof]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨(hu m).1, ?_⟩, (ih (m + 1) _).mpr rfl⟩
        have hspec := (hu m).2 (List.replicate m false) List.length_replicate
        cases hA0 : A (List.replicate m false)
        · exact Or.inr (hspec.2 hA0).1
        · exact Or.inl (hspec.1 hA0).1

private def sbVerifySOUPTable (p_AY p_AZ : BinaryMachine.Program)
    (cA kA ctA ktA cH kH : Nat) : StackBlock 36 2 :=
  let rX : Fin 36 := ⟨12, by omega⟩
  let rTbl : Fin 36 := ⟨13, by omega⟩
  let rCur : Fin 36 := ⟨14, by omega⟩
  let rIdx : Fin 36 := ⟨15, by omega⟩
  let rBound : Fin 36 := ⟨16, by omega⟩
  let rQ0 : Fin 36 := ⟨17, by omega⟩
  let rV : Fin 36 := ⟨18, by omega⟩
  let rTail : Fin 36 := ⟨19, by omega⟩
  let rArg : Fin 36 := ⟨20, by omega⟩
  let rO1 : Fin 36 := ⟨21, by omega⟩
  let rO2 : Fin 36 := ⟨22, by omega⟩
  let rBa : Fin 36 := ⟨23, by omega⟩
  let rPw : Fin 36 := ⟨24, by omega⟩
  let rS1 : Fin 36 := ⟨25, by omega⟩
  let rS2 : Fin 36 := ⟨26, by omega⟩
  let failBody : StackBlock 36 2 :=
    sbSeq1 (sbClear 36 rBound)
      (sbSeq1 (sbClear 36 rV)
        (sbSeq1 (sbClear 36 rTail)
          (sbSeq1 (sbClear 36 rQ0)
            (sbSeq1 (sbClear 36 rCur) (sbSeq1 (.push rCur false) (sbRet 0))))))
  let checkWitness : StackBlock 36 2 :=
    sbSeq2 (sbCheckPolyLen true 36 cA kA rQ0 rV rO1 rO2 rBa rPw rS1 rS2)
      (sbSeq2 (sbCallPairBM p_AY ctA ktA 24 rQ0 rV rArg rS1)
        (sbSeq1 (sbClear 36 rQ0)
          (sbSeq1 (sbClear 36 rV) (sbSeq1 (.push rIdx true) (sbRet 1))))
        (sbSeq2 (sbCallPairBM p_AZ ctA ktA 24 rQ0 rV rArg rS1)
          (sbSeq1 (sbClear 36 rQ0)
            (sbSeq1 (sbClear 36 rV) (sbSeq1 (.push rIdx true) (sbRet 1))))
          failBody))
      failBody
  let stepBody : StackBlock 36 2 :=
    sbSeq2 (sbUnpackPairTotal 36 rCur rV rTail rS1)
      (sbSeq1 (sbCopyWord 36 rTail rCur rS1)
        (sbSeq1 (sbClear 36 rTail)
          (sbSeq1 (sbPushLenZeros 36 rIdx rQ0 rS1) checkWitness)))
      failBody
  sbSeq1 (sbCopyWord 36 rTbl rCur rS1)
    (sbSeq1 (sbPolyP 36 cH kH 1 rX rBound rBa rPw rS1 rS2)
      (sbSeq1 (.push rBound true)
        (sbSeq1 (.loop (sbIfPop rBound (sbRet 0) stepBody stepBody))
          (sbSeq1 (sbClear 36 rIdx)
            (sbIfPop rCur (sbRet 0)
              (sbSeq1 (sbClear 36 rCur) (sbRet 1))
              (sbSeq1 (sbClear 36 rCur) (sbRet 1)))))))

private theorem sb_verifySOUPTable (p_AY p_AZ : BinaryMachine.Program)
    (cA kA ctA ktA cH kH : Nat) :
    ∃ C D : Nat, ∀ (st : SBState 36),
      (∀ r : Fin 36, r.val < 12 → st r = []) →
      (∀ r : Fin 36, 14 ≤ r.val → st r = []) →
      SB (sbVerifySOUPTable p_AY p_AZ cA kA ctA ktA cH kH) st
        (if checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0
              (cH * ((st ⟨12, by omega⟩).length + 1) ^ kH + 1) (st ⟨13, by omega⟩)
         then 0 else 1)
        st (C * ((st ⟨12, by omega⟩).length + (st ⟨13, by omega⟩).length + 2) ^ D) := by
  let rX : Fin 36 := ⟨12, by omega⟩
  let rTbl : Fin 36 := ⟨13, by omega⟩
  let rCur : Fin 36 := ⟨14, by omega⟩
  let rIdx : Fin 36 := ⟨15, by omega⟩
  let rBound : Fin 36 := ⟨16, by omega⟩
  let rQ0 : Fin 36 := ⟨17, by omega⟩
  let rV : Fin 36 := ⟨18, by omega⟩
  let rTail : Fin 36 := ⟨19, by omega⟩
  let rArg : Fin 36 := ⟨20, by omega⟩
  let rO1 : Fin 36 := ⟨21, by omega⟩
  let rO2 : Fin 36 := ⟨22, by omega⟩
  let rBa : Fin 36 := ⟨23, by omega⟩
  let rPw : Fin 36 := ⟨24, by omega⟩
  let rS1 : Fin 36 := ⟨25, by omega⟩
  let rS2 : Fin 36 := ⟨26, by omega⟩
  let failBody : StackBlock 36 2 :=
    sbSeq1 (sbClear 36 rBound)
      (sbSeq1 (sbClear 36 rV)
        (sbSeq1 (sbClear 36 rTail)
          (sbSeq1 (sbClear 36 rQ0)
            (sbSeq1 (sbClear 36 rCur) (sbSeq1 (.push rCur false) (sbRet 0))))))
  let checkWitness : StackBlock 36 2 :=
    sbSeq2 (sbCheckPolyLen true 36 cA kA rQ0 rV rO1 rO2 rBa rPw rS1 rS2)
      (sbSeq2 (sbCallPairBM p_AY ctA ktA 24 rQ0 rV rArg rS1)
        (sbSeq1 (sbClear 36 rQ0)
          (sbSeq1 (sbClear 36 rV) (sbSeq1 (.push rIdx true) (sbRet 1))))
        (sbSeq2 (sbCallPairBM p_AZ ctA ktA 24 rQ0 rV rArg rS1)
          (sbSeq1 (sbClear 36 rQ0)
            (sbSeq1 (sbClear 36 rV) (sbSeq1 (.push rIdx true) (sbRet 1))))
          failBody))
      failBody
  let stepBody : StackBlock 36 2 :=
    sbSeq2 (sbUnpackPairTotal 36 rCur rV rTail rS1)
      (sbSeq1 (sbCopyWord 36 rTail rCur rS1)
        (sbSeq1 (sbClear 36 rTail)
          (sbSeq1 (sbPushLenZeros 36 rIdx rQ0 rS1) checkWitness)))
      failBody
  let loopBlk : StackBlock 36 1 := .loop (sbIfPop rBound (sbRet 0) stepBody stepBody)
  obtain ⟨CH, DH, hPH⟩ := sb_polyP_poly (k := 36) cH kH 1 (by omega)
    (rX := rX) (rOut := rBound) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CL, DL, hLen⟩ := sb_checkPolyLen true 36 cA kA
    (rX := rQ0) (rW := rV) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
    (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CY, DY, hY⟩ := sb_callPairBM p_AY ctA ktA 24
    (rA := rQ0) (rB := rV) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
  obtain ⟨CZ, DZ, hZ⟩ := sb_callPairBM p_AZ ctA ktA 24
    (rA := rQ0) (rB := rV) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
  let D_step := max (max DL DY) (max DZ 1)
  let C_step := CL + CY + CZ + 60
  let KH := max kH 1
  let D_tot := max (DH + 1) (KH * (D_step + 1))
  let C_tot := CH + (cH + 2) * C_step * (cH + 3) ^ D_step + (2 * cH + 40)
  refine ⟨C_tot, D_tot, fun st h0 h14 => ?_⟩
  let x := st rX
  let tbl := st rTbl
  let H1 := cH * (x.length + 1) ^ kH + 1
  let m := x.length + tbl.length + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h1_KH : 1 ≤ m ^ KH := Nat.one_le_pow _ _ hm
  have hm_KH : m ≤ m ^ KH := by
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ KH by dsimp [KH]; omega)
  have hH1_le : H1 ≤ (cH + 1) * m ^ KH := by
    have hp : (x.length + 1) ^ kH ≤ m ^ KH :=
      le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) kH)
        (Nat.pow_le_pow_right hm (le_max_left kH 1))
    have hc : cH * (x.length + 1) ^ kH ≤ cH * m ^ KH := Nat.mul_le_mul_left cH hp
    rw [Nat.add_mul, Nat.one_mul]; dsimp [H1]; omega
  have hM_le : H1 + tbl.length + 2 ≤ (cH + 3) * m ^ KH := by
    have ht : tbl.length + 2 ≤ 2 * m ^ KH := by
      have : tbl.length + 2 ≤ 2 * m := by dsimp [m]; omega
      omega
    have hsplit : (cH + 3) * m ^ KH = (cH + 1) * m ^ KH + 2 * m ^ KH := by ring
    rw [hsplit]; omega
  have hfail_spec : ∀ (rem : Nat) (cur v tl q0 : Word) (idx : Word) (sa : SBState 36),
      (∀ r : Fin 36, r.val < 12 → sa r = []) →
      sa rX = x → sa rTbl = tbl → sa rCur = cur → sa rIdx = idx →
      sa rBound = List.replicate rem true → sa rQ0 = q0 → sa rV = v → sa rTail = tl →
      (∀ r : Fin 36, 20 ≤ r.val → sa r = []) →
      SB failBody sa 0 (sbUpd (sbUpd st rIdx idx) rCur [false])
        (2 * rem + 2 * v.length + 2 * tl.length + 2 * q0.length + 2 * cur.length + 12) := by
    intro rem cur v tl q0 idx sa ha0 haX haT haC haI haB haQ haV haTl ha20
    have e1 := sb_clear rBound sa
    let s1 := sbUpd sa rBound []
    have e2 := sb_clear rV s1
    let s2 := sbUpd s1 rV []
    have e3 := sb_clear rTail s2
    let s3 := sbUpd s2 rTail []
    have e4 := sb_clear rQ0 s3
    let s4 := sbUpd s3 rQ0 []
    have e5 := sb_clear rCur s4
    let s5 := sbUpd s4 rCur []
    have e6 := sb_push rCur false s5
    have hs5_eq : sbUpd s5 rCur [false] = sbUpd (sbUpd st rIdx idx) rCur [false] := by
      funext r
      by_cases hrc : r = rCur
      · subst hrc; simp [sbUpd]
      · rw [sbUpd_ne _ hrc]; dsimp only [s5]; rw [sbUpd_ne _ hrc]
        by_cases hri : r = rIdx
        · subst hri; dsimp only [s4, s3, s2, s1]
          rw [sbUpd_ne _ hrc, sbUpd_self]
          rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rQ0])),
            sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rTail])),
            sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rV])),
            sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rBound])), haI]
        · rw [sbUpd_ne _ hrc, sbUpd_ne _ hri]
          by_cases h16 : r = rBound
          · subst h16; simp [s4, s3, s2, s1, sbUpd, (h14 rBound (by dsimp [rBound]; omega)).symm]
          · by_cases h18 : r = rV
            · subst h18; simp [s4, s3, s2, sbUpd, (h14 rV (by dsimp [rV]; omega)).symm]
            · by_cases h19 : r = rTail
              · subst h19; simp [s4, s3, sbUpd, (h14 rTail (by dsimp [rTail]; omega)).symm]
              · by_cases h17 : r = rQ0
                · subst h17; simp [s4, (h14 rQ0 (by dsimp [rQ0]; omega)).symm]
                · simp only [s4, s3, s2, s1]
                  rw [sbUpd_ne _ h17, sbUpd_ne _ h19, sbUpd_ne _ h18, sbUpd_ne _ h16]
                  by_cases hl : r.val < 12
                  · rw [ha0 r hl, h0 r hl]
                  · by_cases h12 : r = rX
                    · subst h12; exact haX
                    · by_cases h13 : r = rTbl
                      · subst h13; exact haT
                      · have hr20 : 20 ≤ r.val := by
                          have hv12 : r.val ≠ 12 := fun hh => h12 (Fin.ext hh)
                          have hv13 : r.val ≠ 13 := fun hh => h13 (Fin.ext hh)
                          have hv14 : r.val ≠ 14 := fun hh => hrc (Fin.ext hh)
                          have hv15 : r.val ≠ 15 := fun hh => hri (Fin.ext hh)
                          have hv16 : r.val ≠ 16 := fun hh => h16 (Fin.ext hh)
                          have hv17 : r.val ≠ 17 := fun hh => h17 (Fin.ext hh)
                          have hv18 : r.val ≠ 18 := fun hh => h18 (Fin.ext hh)
                          have hv19 : r.val ≠ 19 := fun hh => h19 (Fin.ext hh)
                          omega
                        rw [ha20 r hr20, h14 r (by omega)]
    have hs5c : s5 rCur = [] := by simp [s5]
    have hlB : (sa rBound).length = rem := by rw [haB, List.length_replicate]
    have hlV : (s1 rV).length = v.length := by
      dsimp only [s1]; rw [sbUpd_ne _ (fin_ne_of_val' (show 18 ≠ 16 by omega)), haV]
    have hlTl : (s2 rTail).length = tl.length := by
      dsimp only [s2, s1]
      rw [sbUpd_ne _ (fin_ne_of_val' (show 19 ≠ 18 by omega)),
        sbUpd_ne _ (fin_ne_of_val' (show 19 ≠ 16 by omega)), haTl]
    have hlQ : (s3 rQ0).length = q0.length := by
      dsimp only [s3, s2, s1]
      rw [sbUpd_ne _ (fin_ne_of_val' (show 17 ≠ 19 by omega)),
        sbUpd_ne _ (fin_ne_of_val' (show 17 ≠ 18 by omega)),
        sbUpd_ne _ (fin_ne_of_val' (show 17 ≠ 16 by omega)), haQ]
    have hlC : (s4 rCur).length = cur.length := by
      dsimp only [s4, s3, s2, s1]
      rw [sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 17 by omega)),
        sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 19 by omega)),
        sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 18 by omega)),
        sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 16 by omega)), haC]
    rw [hs5c] at e6; rw [hs5_eq] at e6
    have hc := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6
      (sb_ret (0 : Fin 2) _))))))
    rw [hlB, hlV, hlTl, hlQ, hlC] at hc
    exact sb_weaken hc (by omega)
  have hloop : ∀ (rem idxLen : Nat) (cur : Word),
      idxLen + rem = H1 → cur.length ≤ tbl.length →
      ∀ (sa : SBState 36),
        (∀ r : Fin 36, r.val < 12 → sa r = []) →
        sa rX = x → sa rTbl = tbl → sa rCur = cur →
        sa rIdx = List.replicate idxLen true →
        sa rBound = List.replicate rem true →
        (∀ r : Fin 36, 17 ≤ r.val → sa r = []) →
        ∃ idx' cur' : Word,
          idx'.length ≤ H1 ∧ cur'.length ≤ tbl.length + 1 ∧
          (if checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA idxLen rem cur then cur' = [] else cur' ≠ []) ∧
          SB loopBlk sa 0 (sbUpd (sbUpd st rIdx idx') rCur cur')
            ((rem + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) + 3) := by
    intro rem
    induction rem with
    | zero =>
        intro idxLen cur hsum hcur sa ha0 haX haT haC haI haB ha17
        have hif := sb_loop_exit (sb_ifPop_empty (B0 := sbRet 0) (Bf := stepBody) (Bt := stepBody)
          haB (sb_ret (0 : Fin 2) sa))
        have hsa_eq : sa = sbUpd (sbUpd st rIdx (List.replicate idxLen true)) rCur cur := by
          funext r
          by_cases hrc : r = rCur
          · subst hrc; simp [sbUpd, haC]
          · rw [sbUpd_ne _ hrc]
            by_cases hri : r = rIdx
            · subst hri; simp [sbUpd, haI]
            · rw [sbUpd_ne _ hri]
              by_cases hl : r.val < 12
              · rw [ha0 r hl, h0 r hl]
              · by_cases h12 : r = rX
                · subst h12; exact haX
                · by_cases h13 : r = rTbl
                  · subst h13; exact haT
                  · by_cases h16 : r = rBound
                    · subst h16; rw [haB, List.replicate_zero, h14 rBound (by dsimp [rBound]; omega)]
                    · have hr17 : 17 ≤ r.val := by
                        have hv12 : r.val ≠ 12 := fun hh => h12 (Fin.ext hh)
                        have hv13 : r.val ≠ 13 := fun hh => h13 (Fin.ext hh)
                        have hv14 : r.val ≠ 14 := fun hh => hrc (Fin.ext hh)
                        have hv15 : r.val ≠ 15 := fun hh => hri (Fin.ext hh)
                        have hv16 : r.val ≠ 16 := fun hh => h16 (Fin.ext hh)
                        omega
                      rw [ha17 r hr17, h14 r (by omega)]
        nth_rw 2 [hsa_eq] at hif
        refine ⟨List.replicate idxLen true, cur, by simp; omega, by omega, ?_, ?_⟩
        · cases cur with
          | nil => simp [checkSOUPTableFrom]
          | cons b tl => simp [checkSOUPTableFrom]
        · exact sb_weaken (by simpa [loopBlk] using hif) (by
            have : 1 ≤ (H1 + tbl.length + 2) ^ D_step := Nat.one_le_pow _ _ (by omega)
            dsimp [C_step]; omega)
    | succ rem ih =>
        intro idxLen cur hsum hcur sa ha0 haX haT haC haI haB ha17
        let sb0 := sbUpd sa rBound (List.replicate rem true)
        have hsb0_0 : ∀ r : Fin 36, r.val < 12 → sb0 r = [] := fun r hr => by
          dsimp only [sb0]; rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rBound]; omega))]; exact ha0 r hr
        have hsb0_X : sb0 rX = x := by
          dsimp only [sb0]; rw [sbUpd_ne _ (by decide), haX]
        have hsb0_T : sb0 rTbl = tbl := by
          dsimp only [sb0]; rw [sbUpd_ne _ (by decide), haT]
        have hsb0_C : sb0 rCur = cur := by
          dsimp only [sb0]; rw [sbUpd_ne _ (by decide), haC]
        have hsb0_I : sb0 rIdx = List.replicate idxLen true := by
          dsimp only [sb0]; rw [sbUpd_ne _ (by decide), haI]
        have hsb0_B : sb0 rBound = List.replicate rem true := by simp [sb0]
        have hsb0_17 : ∀ r : Fin 36, 17 ≤ r.val → sb0 r = [] := fun r hr => by
          dsimp only [sb0]; rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rBound]; omega))]; exact ha17 r hr
        have hsb0_18 : sb0 rV = [] := hsb0_17 rV (by dsimp [rV]; omega)
        have hsb0_19 : sb0 rTail = [] := hsb0_17 rTail (by dsimp [rTail]; omega)
        have hsb0_25 : sb0 rS1 = [] := hsb0_17 rS1 (by dsimp [rS1]; omega)
        obtain ⟨s1, eu, hsome, hnone⟩ := sb_unpackPairTotal (k := 36) (pkt := rCur) (rU := rV) (rV := rTail)
          (rScr := rS1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          sb0 hsb0_18 hsb0_19 hsb0_25
        rw [hsb0_C] at eu
        have hM_step : C_step * (H1 + tbl.length + 2) ^ D_step =
            CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
            CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step := by
          dsimp [C_step]; ring
        have h1_D : 1 ≤ (H1 + tbl.length + 2) ^ D_step := Nat.one_le_pow _ _ (by omega)
        have hM_D : H1 + tbl.length + 2 ≤ (H1 + tbl.length + 2) ^ D_step := by
          simpa using Nat.pow_le_pow_right (by omega) (show 1 ≤ D_step by dsimp [D_step]; omega)
        cases hup : unpackPairProof cur with
        | none =>
            rw [hup] at eu
            have hs1_eq : s1 = sbUpd sb0 rCur [] := hnone (by rw [hsb0_C]; exact hup)
            subst hs1_eq
            have hs1_0 : ∀ r : Fin 36, r.val < 12 → (sbUpd sb0 rCur []) r = [] := fun r hr => by
              rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega))]; exact hsb0_0 r hr
            have hs1_20 : ∀ r : Fin 36, 20 ≤ r.val → (sbUpd sb0 rCur []) r = [] := fun r hr => by
              rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega))]; exact hsb0_17 r (by omega)
            have efail := hfail_spec rem [] [] [] [] (List.replicate idxLen true) (sbUpd sb0 rCur [])
              hs1_0 (by rw [sbUpd_ne _ (by decide)]; exact hsb0_X)
              (by rw [sbUpd_ne _ (by decide)]; exact hsb0_T)
              rfl
              (by rw [sbUpd_ne _ (by decide)]; exact hsb0_I)
              (by rw [sbUpd_ne _ (by decide)]; exact hsb0_B)
              (by rw [sbUpd_ne _ (by decide)]; exact hsb0_17 _ (by dsimp [rQ0]; omega))
              (by rw [sbUpd_ne _ (by decide)]; exact hsb0_18)
              (by rw [sbUpd_ne _ (by decide)]; exact hsb0_19)
              hs1_20
            have hstep : SB stepBody sb0 0 (sbUpd (sbUpd st rIdx (List.replicate idxLen true)) rCur [false])
                (20 * cur.length + 30 + (2 * rem + 12)) := by
              have hc := sb_seq2_1 (B₀ := sbSeq1 (sbCopyWord 36 rTail rCur rS1)
                (sbSeq1 (sbClear 36 rTail) (sbSeq1 (sbPushLenZeros 36 rIdx rQ0 rS1) checkWitness))) eu efail
              simpa [stepBody, List.length_nil] using hc
            have hif := sb_loop_exit
              (sb_ifPop_true (B0 := sbRet 0) (Bf := stepBody) (by rw [haB, List.replicate_succ]) hstep)
            refine ⟨List.replicate idxLen true, [false], by simp; omega, by simp, ?_, ?_⟩
            · simp [checkSOUPTableFrom, hup]
            · refine sb_weaken (by simpa [loopBlk] using hif) ?_
              rw [hM_step]
              have h60 : 1 + (20 * cur.length + 30 + (2 * rem + 12)) ≤
                  60 * (H1 + tbl.length + 2) ^ D_step := by omega
              have hle1 : 60 * (H1 + tbl.length + 2) ^ D_step ≤
                  CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
                  CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step :=
                Nat.le_add_left _ _
              have hle2 := Nat.le_mul_of_pos_left
                (CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
                  CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step)
                (show 0 < rem + 1 + 1 by omega)
              omega
        | some pr =>
            rcases pr with ⟨v, tl⟩
            have hlen_pr := unpackPairProof_len_le' hup
            rw [hup] at eu
            have hs1_eq : s1 = sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl :=
              hsome v tl (by rw [hsb0_C]; exact hup)
            subst hs1_eq
            have ecopy := sb_copyWord (src := rTail) (dst := rCur) (scr := rS1)
              (by decide) (by decide) (by decide)
              (sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl)
              (by rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rTail])),
                    sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rV])),
                    sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rCur]))]; exact hsb0_25)
            have hs1_tl : (sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl) rTail = tl := by simp
            have hs1_cur : (sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl) rCur = [] := by
              rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rCur, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rCur, rV])), sbUpd_self]
            let s2 := sbUpd (sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl) rCur tl
            have hecopy : sbUpd (sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl) rCur
                (sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl rTail ++
                  sbUpd (sbUpd (sbUpd sb0 rCur []) rV v) rTail tl rCur) = s2 := by
              rw [hs1_tl, hs1_cur, List.append_nil]
            rw [hecopy, hs1_tl] at ecopy
            have eclrTl := sb_clear rTail s2
            have hs2_tl : (s2 rTail).length = tl.length := by
              dsimp only [s2]; rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rTail, rCur])), hs1_tl]
            rw [hs2_tl] at eclrTl
            let s3 := sbUpd s2 rTail []
            have hs3_s1 : s3 rS1 = [] := by
              dsimp only [s3, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rCur])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rV])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rS1, rCur]))]; exact hsb0_25
            have epushZ := sb_pushLenZeros (k := 36) (src := rIdx) (dst := rQ0) (scr := rS1)
              (by decide) (by decide) (by decide) s3 hs3_s1
            have hs3_idx : s3 rIdx = List.replicate idxLen true := by
              dsimp only [s3, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rCur])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rV])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rIdx, rCur]))]; exact hsb0_I
            have hs3_q0 : s3 rQ0 = [] := by
              dsimp only [s3, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by simp [rQ0, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rQ0, rCur])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rQ0, rTail])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rQ0, rV])),
                sbUpd_ne _ (fin_ne_of_val' (by simp [rQ0, rCur]))]; exact hsb0_17 _ (by dsimp [rQ0]; omega)
            let q0 := List.replicate idxLen false
            let s4 := sbUpd s3 rQ0 q0
            have hepushZ : sbUpd s3 rQ0 (List.replicate (s3 rIdx).length false ++ s3 rQ0) = s4 := by
              rw [hs3_idx, hs3_q0, List.length_replicate, List.append_nil]
            rw [hepushZ, hs3_idx, List.length_replicate] at epushZ
            have hs4_C : s4 rCur = tl := by
              dsimp only [s4, s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
            have hs4_I : s4 rIdx = List.replicate idxLen true := by
              dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; exact hs3_idx
            have hs4_B : s4 rBound = List.replicate rem true := by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hsb0_B
            have hs4_Q0 : s4 rQ0 = q0 := by simp [s4]
            have hs4_V : s4 rV = v := by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), sbUpd_self]
            have hs4_Tl : s4 rTail = [] := by
              dsimp only [s4]; rw [sbUpd_ne _ (by decide)]; simp [s3]
            have hs4_X : s4 rX = x := by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hsb0_X
            have hs4_T : s4 rTbl = tbl := by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hsb0_T
            have hs4_0 : ∀ r : Fin 36, r.val < 12 → s4 r = [] := fun r hr => by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rQ0]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTail]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTail]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rV]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega))]
              exact hsb0_0 r hr
            have hs4_20 : ∀ r : Fin 36, 20 ≤ r.val → s4 r = [] := fun r hr => by
              dsimp only [s4, s3, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rQ0]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTail]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTail]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rV]; omega)),
                sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega))]
              exact hsb0_17 r (by omega)
            have eL := hLen s4 (hs4_20 _ (by dsimp [rO1]; omega)) (hs4_20 _ (by dsimp [rO2]; omega))
              (hs4_20 _ (by dsimp [rBa]; omega)) (hs4_20 _ (by dsimp [rPw]; omega))
              (hs4_20 _ (by dsimp [rS1]; omega)) (hs4_20 _ (by dsimp [rS2]; omega))
            rw [hs4_Q0, hs4_V] at eL
            have hq0_len : q0.length = idxLen := List.length_replicate
            have hidx_le : idxLen ≤ H1 := by omega
            have harg_bd : q0.length + v.length + 2 ≤ H1 + tbl.length + 2 := by
              rw [hq0_len]; omega
            have eL_bd : CL * (q0.length + v.length + 2) ^ DL ≤ CL * (H1 + tbl.length + 2) ^ D_step :=
              Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left harg_bd DL)
                (Nat.pow_le_pow_right (by omega) (by dsimp [D_step]; omega)))
            have eY_bd : CY * (q0.length + v.length + 2) ^ DY ≤ CY * (H1 + tbl.length + 2) ^ D_step :=
              Nat.mul_le_mul_left CY (le_trans (Nat.pow_le_pow_left harg_bd DY)
                (Nat.pow_le_pow_right (by omega) (by dsimp [D_step]; omega)))
            have eZ_bd : CZ * (q0.length + v.length + 2) ^ DZ ≤ CZ * (H1 + tbl.length + 2) ^ D_step :=
              Nat.mul_le_mul_left CZ (le_trans (Nat.pow_le_pow_left harg_bd DZ)
                (Nat.pow_le_pow_right (by omega) (by dsimp [D_step]; omega)))
            have hfail4 := hfail_spec rem tl v [] q0 (List.replicate idxLen true) s4
              hs4_0 hs4_X hs4_T hs4_C hs4_I hs4_B hs4_Q0 hs4_V hs4_Tl hs4_20
            by_cases hvl : v.length ≤ cA * (idxLen + 1) ^ kA
            · simp only [hq0_len, hvl, decide_true, ↓reduceIte] at eL
              have eY := hY s4 hs4_0 (hs4_20 _ (by dsimp [rArg]; omega)) (hs4_20 _ (by dsimp [rS1]; omega))
              rw [hs4_Q0, hs4_V] at eY
              have hcont_fn : SB (sbSeq1 (sbClear 36 rQ0) (sbSeq1 (sbClear 36 rV)
                  (sbSeq1 (.push rIdx true) (sbRet (1 : Fin 2))))) s4 1
                  (sbUpd (sbUpd (sbUpd s4 rQ0 []) rV []) rIdx (true :: List.replicate idxLen true))
                  (2 * q0.length + 2 + (2 * v.length + 2 + (1 + 1))) := by
                have ecQ := sb_clear rQ0 s4
                have hs5_v : (sbUpd s4 rQ0 [] rV).length = v.length := by
                  rw [sbUpd_ne _ (fin_ne_of_val' (show 18 ≠ 17 by omega)), hs4_V]
                have ecV := sb_clear rV (sbUpd s4 rQ0 [])
                rw [hs5_v] at ecV
                have epI := sb_push rIdx true (sbUpd (sbUpd s4 rQ0 []) rV [])
                have hs6_i : sbUpd (sbUpd s4 rQ0 []) rV [] rIdx = List.replicate idxLen true := by
                  rw [sbUpd_ne _ (fin_ne_of_val' (show 15 ≠ 18 by omega)),
                    sbUpd_ne _ (fin_ne_of_val' (show 15 ≠ 17 by omega)), hs4_I]
                rw [hs6_i] at epI
                rw [hs4_Q0] at ecQ
                exact sb_seq1 ecQ (sb_seq1 ecV (sb_seq1 epI (sb_ret (1 : Fin 2) _)))
              let s_next := sbUpd (sbUpd (sbUpd s4 rQ0 []) rV []) rIdx (true :: List.replicate idxLen true)
              have hs_next_0 : ∀ r : Fin 36, r.val < 12 → s_next r = [] := fun r hr => by
                dsimp only [s_next]
                rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rIdx]; omega)),
                  sbUpd_ne _ (fin_ne_of_val' (by dsimp [rV]; omega)),
                  sbUpd_ne _ (fin_ne_of_val' (by dsimp [rQ0]; omega))]
                exact hs4_0 r hr
              have hs_next_X : s_next rX = x := by
                dsimp only [s_next]; rw [sbUpd_ne _ (fin_ne_of_val' (show 12 ≠ 15 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 12 ≠ 18 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 12 ≠ 17 by omega)), hs4_X]
              have hs_next_T : s_next rTbl = tbl := by
                dsimp only [s_next]; rw [sbUpd_ne _ (fin_ne_of_val' (show 13 ≠ 15 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 13 ≠ 18 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 13 ≠ 17 by omega)), hs4_T]
              have hs_next_C : s_next rCur = tl := by
                dsimp only [s_next]; rw [sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 15 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 18 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 17 by omega)), hs4_C]
              have hs_next_I : s_next rIdx = List.replicate (idxLen + 1) true := by
                simp [s_next, List.replicate_succ]
              have hs_next_B : s_next rBound = List.replicate rem true := by
                dsimp only [s_next]; rw [sbUpd_ne _ (fin_ne_of_val' (show 16 ≠ 15 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 16 ≠ 18 by omega)),
                  sbUpd_ne _ (fin_ne_of_val' (show 16 ≠ 17 by omega)), hs4_B]
              have hs_next_17 : ∀ r : Fin 36, 17 ≤ r.val → s_next r = [] := fun r hr => by
                dsimp only [s_next]
                rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rIdx]; omega))]
                by_cases h18 : r = rV
                · subst h18; simp [sbUpd]
                · rw [sbUpd_ne _ h18]
                  by_cases h17 : r = rQ0
                  · subst h17; simp [sbUpd]
                  · rw [sbUpd_ne _ h17]
                    by_cases h19 : r = rTail
                    · subst h19; exact hs4_Tl
                    · exact hs4_20 r (by
                        have hv17 : r.val ≠ 17 := fun hh => h17 (Fin.ext hh)
                        have hv18 : r.val ≠ 18 := fun hh => h18 (Fin.ext hh)
                        have hv19 : r.val ≠ 19 := fun hh => h19 (Fin.ext hh)
                        omega)
              by_cases hAy :
                  BinaryMachine.evaluate p_AY (pairPacket q0 v) (bmClock ctA ktA (pairPacket q0 v)) =
                    some true
              · simp only [hAy, decide_true, ↓reduceIte] at eY
                have hchk : SB checkWitness s4 1 s_next _ :=
                  sb_seq2_0 eL (sb_seq2_0 eY hcont_fn)
                have hif := sb_ifPop_true (B0 := sbRet 0) (Bf := stepBody) (Bt := stepBody)
                  (by rw [haB, List.replicate_succ])
                  (sb_seq2_0 (B₁ := failBody) eu (sb_seq1 ecopy (sb_seq1 eclrTl (sb_seq1 epushZ hchk))))
                obtain ⟨idx', cur', hidx', hcur', hif_res, eloop'⟩ := ih (idxLen + 1) tl (by omega)
                  (by omega) s_next hs_next_0 hs_next_X hs_next_T hs_next_C hs_next_I hs_next_B hs_next_17
                refine ⟨idx', cur', hidx', hcur', ?_, ?_⟩
                · simpa [checkSOUPTableFrom, hup, hvl, hAy, q0] using hif_res
                · refine sb_weaken (sb_loop_step hif eloop') ?_
                  simp only [hq0_len] at eL_bd eY_bd ⊢
                  have hmul_rhs : (rem + 1 + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) =
                      (rem + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) +
                        C_step * (H1 + tbl.length + 2) ^ D_step := by ring
                  rw [hmul_rhs, hM_step]
                  have h60 : 1 + (20 * cur.length + 30 + (7 * tl.length + 5 + (2 * tl.length + 2 +
                      (7 * idxLen + 7 + (2 * idxLen + 2 + (2 * v.length + 2 + (1 + 1))))))) ≤
                      60 * (H1 + tbl.length + 2) ^ D_step := by omega
                  have hcz0 : 0 ≤ CZ * (H1 + tbl.length + 2) ^ D_step := Nat.zero_le _
                  linarith only [eL_bd, eY_bd, h60, hcz0]
              · simp only [hAy, decide_false, Bool.false_eq_true, ↓reduceIte] at eY
                have eZ := hZ s4 hs4_0 (hs4_20 _ (by dsimp [rArg]; omega)) (hs4_20 _ (by dsimp [rS1]; omega))
                rw [hs4_Q0, hs4_V] at eZ
                by_cases hAz :
                    BinaryMachine.evaluate p_AZ (pairPacket q0 v) (bmClock ctA ktA (pairPacket q0 v)) =
                      some true
                · simp only [hAz, decide_true, ↓reduceIte] at eZ
                  have hchk : SB checkWitness s4 1 s_next _ :=
                    sb_seq2_0 eL (sb_seq2_1 eY (sb_seq2_0 eZ hcont_fn))
                  have hif := sb_ifPop_true (B0 := sbRet 0) (Bf := stepBody) (Bt := stepBody)
                    (by rw [haB, List.replicate_succ])
                    (sb_seq2_0 (B₁ := failBody) eu (sb_seq1 ecopy (sb_seq1 eclrTl (sb_seq1 epushZ hchk))))
                  obtain ⟨idx', cur', hidx', hcur', hif_res, eloop'⟩ := ih (idxLen + 1) tl (by omega)
                    (by omega) s_next hs_next_0 hs_next_X hs_next_T hs_next_C hs_next_I hs_next_B hs_next_17
                  refine ⟨idx', cur', hidx', hcur', ?_, ?_⟩
                  · simpa [checkSOUPTableFrom, hup, hvl, hAy, hAz, q0] using hif_res
                  · refine sb_weaken (sb_loop_step hif eloop') ?_
                    simp only [hq0_len] at eL_bd eY_bd eZ_bd ⊢
                    have hmul_rhs : (rem + 1 + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) =
                        (rem + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) +
                          C_step * (H1 + tbl.length + 2) ^ D_step := by ring
                    rw [hmul_rhs, hM_step]
                    have h60 : 1 + (20 * cur.length + 30 + (7 * tl.length + 5 + (2 * tl.length + 2 +
                        (7 * idxLen + 7 + (2 * idxLen + 2 + (2 * v.length + 2 + (1 + 1))))))) ≤
                        60 * (H1 + tbl.length + 2) ^ D_step := by omega
                    linarith only [eL_bd, eY_bd, eZ_bd, h60]
                · simp only [hAz, decide_false, Bool.false_eq_true, ↓reduceIte] at eZ
                  have hchk : SB checkWitness s4 0
                      (sbUpd (sbUpd st rIdx (List.replicate idxLen true)) rCur [false]) _ :=
                    sb_seq2_0 eL (sb_seq2_1 eY (sb_seq2_1 eZ hfail4))
                  have hif := sb_loop_exit
                    (sb_ifPop_true (B0 := sbRet 0) (Bf := stepBody) (by rw [haB, List.replicate_succ])
                      (sb_seq2_0 (B₁ := failBody) eu (sb_seq1 ecopy (sb_seq1 eclrTl (sb_seq1 epushZ hchk)))))
                  refine ⟨List.replicate idxLen true, [false], by simp; omega, by simp, ?_, ?_⟩
                  · simp [checkSOUPTableFrom, hup, hvl, hAy, hAz, q0]
                  · refine sb_weaken hif ?_
                    simp only [hq0_len] at eL_bd eY_bd eZ_bd ⊢
                    rw [hM_step]
                    have h60 : 1 + (20 * cur.length + 30 + (7 * tl.length + 5 + (2 * tl.length + 2 +
                        (7 * idxLen + 7 + (2 * rem + 2 * v.length + 2 * ([] : Word).length +
                          2 * idxLen + 2 * tl.length + 12))))) ≤
                        60 * (H1 + tbl.length + 2) ^ D_step := by simp; omega
                    have hstep_le :
                        1 + (20 * cur.length + 30 + (7 * tl.length + 5 + (2 * tl.length + 2 +
                          (7 * idxLen + 7 + (CL * (idxLen + v.length + 2) ^ DL +
                            (CY * (idxLen + v.length + 2) ^ DY + (CZ * (idxLen + v.length + 2) ^ DZ +
                              (2 * rem + 2 * v.length + 2 * ([] : Word).length +
                                2 * idxLen + 2 * tl.length + 12)))))))) ≤
                        CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
                          CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step := by
                      linarith only [eL_bd, eY_bd, eZ_bd, h60]
                    have hmul := Nat.le_mul_of_pos_left
                      (CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
                        CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step)
                      (show 0 < rem + 1 + 1 by omega)
                    linarith only [hstep_le, hmul]
            · simp only [hq0_len, hvl, decide_false, Bool.false_eq_true, ↓reduceIte] at eL
              have hchk : SB checkWitness s4 0 (sbUpd (sbUpd st rIdx (List.replicate idxLen true)) rCur [false]) _ :=
                sb_seq2_1 eL hfail4
              have hif := sb_loop_exit
                (sb_ifPop_true (B0 := sbRet 0) (Bf := stepBody) (by rw [haB, List.replicate_succ])
                  (sb_seq2_0 (B₁ := failBody) eu (sb_seq1 ecopy (sb_seq1 eclrTl (sb_seq1 epushZ hchk)))))
              refine ⟨List.replicate idxLen true, [false], by simp; omega, by simp, ?_, ?_⟩
              · simp [checkSOUPTableFrom, hup, hvl]
              · refine sb_weaken hif ?_
                simp only [hq0_len] at eL_bd ⊢
                rw [hM_step]
                have h60 : 1 + (20 * cur.length + 30 + (7 * tl.length + 5 + (2 * tl.length + 2 +
                    (7 * idxLen + 7 + (2 * rem + 2 * v.length + 2 * ([] : Word).length +
                      2 * idxLen + 2 * tl.length + 12))))) ≤
                    60 * (H1 + tbl.length + 2) ^ D_step := by simp; omega
                have hcy0 : 0 ≤ CY * (H1 + tbl.length + 2) ^ D_step := Nat.zero_le _
                have hcz0 : 0 ≤ CZ * (H1 + tbl.length + 2) ^ D_step := Nat.zero_le _
                have hstep_le :
                    1 + (20 * cur.length + 30 + (7 * tl.length + 5 + (2 * tl.length + 2 +
                      (7 * idxLen + 7 + (CL * (idxLen + v.length + 2) ^ DL +
                        (2 * rem + 2 * v.length + 2 * ([] : Word).length +
                          2 * idxLen + 2 * tl.length + 12)))))) ≤
                    CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
                      CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step := by
                  linarith only [eL_bd, h60, hcy0, hcz0]
                have hmul := Nat.le_mul_of_pos_left
                  (CL * (H1 + tbl.length + 2) ^ D_step + CY * (H1 + tbl.length + 2) ^ D_step +
                    CZ * (H1 + tbl.length + 2) ^ D_step + 60 * (H1 + tbl.length + 2) ^ D_step)
                  (show 0 < rem + 1 + 1 by omega)
                linarith only [hstep_le, hmul]
  have e_copy := sb_copyWord (src := rTbl) (dst := rCur) (scr := rS1) (by decide) (by decide) (by decide)
    st (h14 rS1 (by dsimp [rS1]; omega))
  let s1 := sbUpd st rCur tbl
  have he_copy : sbUpd st rCur (st rTbl ++ st rCur) = s1 := by
    rw [h14 rCur (by dsimp [rCur]; omega), List.append_nil]
  rw [he_copy] at e_copy
  have e_poly := hPH s1
    (by dsimp only [s1]; rw [sbUpd_ne _ (by decide)]; exact h14 _ (by dsimp [rBound]; omega))
    (by dsimp only [s1]; rw [sbUpd_ne _ (by decide)]; exact h14 _ (by dsimp [rBa]; omega))
    (by dsimp only [s1]; rw [sbUpd_ne _ (by decide)]; exact h14 _ (by dsimp [rPw]; omega))
    (by dsimp only [s1]; rw [sbUpd_ne _ (by decide)]; exact h14 _ (by dsimp [rS1]; omega))
    (by dsimp only [s1]; rw [sbUpd_ne _ (by decide)]; exact h14 _ (by dsimp [rS2]; omega))
  have hs1_x : s1 rX = x := by dsimp only [s1]; rw [sbUpd_ne _ (by decide)]
  rw [hs1_x] at e_poly
  let s2 := sbUpd s1 rBound (List.replicate (cH * (x.length + 1) ^ kH) true)
  have e_push := sb_push rBound true s2
  let s3 := sbUpd s2 rBound (List.replicate H1 true)
  have he_push : sbUpd s2 rBound (true :: s2 rBound) = s3 := by
    have : true :: List.replicate (cH * (x.length + 1) ^ kH) true = List.replicate H1 true := by
      dsimp [H1]; rw [List.replicate_succ]
    change sbUpd s2 rBound (true :: List.replicate (cH * (x.length + 1) ^ kH) true) = s3
    rw [this]
  rw [he_push] at e_push
  have hs3_0 : ∀ r : Fin 36, r.val < 12 → s3 r = [] := fun r hr => by
    dsimp only [s3, s2, s1]
    rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rBound]; omega)),
      sbUpd_ne _ (fin_ne_of_val' (by dsimp [rBound]; omega)),
      sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega))]; exact h0 r hr
  have hs3_X : s3 rX = x := by
    dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]
  have hs3_T : s3 rTbl = tbl := by
    dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]
  have hs3_C : s3 rCur = tbl := by
    dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
  have hs3_I : s3 rIdx = List.replicate 0 true := by
    dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]
    exact h14 _ (by dsimp [rIdx]; omega)
  have hs3_B : s3 rBound = List.replicate H1 true := by simp [s3]
  have hs3_17 : ∀ r : Fin 36, 17 ≤ r.val → s3 r = [] := fun r hr => by
    dsimp only [s3, s2, s1]
    rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rBound]; omega)),
      sbUpd_ne _ (fin_ne_of_val' (by dsimp [rBound]; omega)),
      sbUpd_ne _ (fin_ne_of_val' (by dsimp [rCur]; omega))]; exact h14 r (by omega)
  obtain ⟨idx', cur', hidx', hcur', hchk_out, eloop⟩ := hloop H1 0 tbl (by omega) le_rfl s3
    hs3_0 hs3_X hs3_T hs3_C hs3_I hs3_B hs3_17
  let s4 := sbUpd (sbUpd st rIdx idx') rCur cur'
  have eclrI := sb_clear rIdx s4
  have hs4_i : s4 rIdx = idx' := by
    dsimp only [s4]; rw [sbUpd_ne _ (fin_ne_of_val' (show 15 ≠ 14 by omega)), sbUpd_self]
  rw [hs4_i] at eclrI
  let s5 := sbUpd s4 rIdx []
  have hs5_cur : s5 rCur = cur' := by
    dsimp only [s5, s4]; rw [sbUpd_ne _ (fin_ne_of_val' (show 14 ≠ 15 by omega)), sbUpd_self]
  have hs5_eq : sbUpd s5 rCur [] = st := by
    funext r
    by_cases hrc : r = rCur
    · subst hrc; simp [sbUpd, (h14 rCur (by dsimp [rCur]; omega)).symm]
    · rw [sbUpd_ne _ hrc]; dsimp only [s5, s4]
      by_cases hri : r = rIdx
      · subst hri; simp [sbUpd, (h14 rIdx (by dsimp [rIdx]; omega)).symm]
      · rw [sbUpd_ne _ hri, sbUpd_ne _ hrc, sbUpd_ne _ hri]
  have h1_Dtot : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm
  have hm_Dtot : m ≤ m ^ D_tot := by
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ D_tot by dsimp [D_tot]; omega)
  have h_poly_bd : CH * (x.length + 1) ^ DH ≤ CH * m ^ D_tot :=
    Nat.mul_le_mul_left CH (le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) DH)
      (Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)))
  have h_loop_bd : (H1 + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) ≤
      (cH + 2) * C_step * (cH + 3) ^ D_step * m ^ D_tot := by
    have hH2 : H1 + 1 ≤ (cH + 2) * m ^ KH := by
      have hsp : (cH + 2) * m ^ KH = (cH + 1) * m ^ KH + m ^ KH := by ring
      rw [hsp]; omega
    have hpow := Nat.pow_le_pow_left hM_le D_step
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hK_bd : KH + KH * D_step ≤ D_tot := by
      have hmul : KH + KH * D_step = KH * (D_step + 1) := by ring
      rw [hmul]; dsimp [D_tot]; omega
    calc (H1 + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step)
      _ ≤ (cH + 2) * m ^ KH * (C_step * ((cH + 3) ^ D_step * m ^ (KH * D_step))) :=
          Nat.mul_le_mul hH2 (Nat.mul_le_mul_left C_step hpow)
      _ = (cH + 2) * C_step * (cH + 3) ^ D_step * (m ^ KH * m ^ (KH * D_step)) := by ring
      _ = (cH + 2) * C_step * (cH + 3) ^ D_step * m ^ (KH + KH * D_step) := by rw [← Nat.pow_add]
      _ ≤ (cH + 2) * C_step * (cH + 3) ^ D_step * m ^ D_tot :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hK_bd)
  have hH1_Dtot : H1 ≤ (cH + 1) * m ^ D_tot := by
    have hKH_le : KH ≤ D_tot := by
      have hD1 : 1 ≤ D_step + 1 := by omega
      have : KH ≤ KH * (D_step + 1) := Nat.le_mul_of_pos_right KH hD1
      dsimp [D_tot]; omega
    exact le_trans hH1_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hKH_le))
  have hCtot_eq : C_tot * m ^ D_tot =
      CH * m ^ D_tot + (cH + 2) * C_step * (cH + 3) ^ D_step * m ^ D_tot + (2 * cH + 40) * m ^ D_tot := by
    dsimp [C_tot]; ring
  have e_all_exit : ∀ (exitCode : Fin 2) (hcheck : Bool),
      checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 H1 tbl = hcheck →
      (hcheck = true → exitCode = 0) →
      (hcheck = false → exitCode = 1) →
      SB (sbIfPop rCur (sbRet 0) (sbSeq1 (sbClear 36 rCur) (sbRet 1))
          (sbSeq1 (sbClear 36 rCur) (sbRet 1))) s5 exitCode st
        (2 * tbl.length + 6) := by
    intro exitCode hcheck heq ht hf
    cases hcheck
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hchk_out
      obtain rfl := hf rfl
      cases cur' with
      | nil => exact absurd rfl hchk_out
      | cons b tl =>
          have eclrC := sb_clear rCur (sbUpd s5 rCur tl)
          have hsc : sbUpd (sbUpd s5 rCur tl) rCur [] = st := by
            rw [← hs5_eq]
            funext r; by_cases hrc : r = rCur
            · subst hrc; simp [sbUpd]
            · simp [sbUpd, hrc]
          rw [hsc] at eclrC
          have hs5_tll : (sbUpd s5 rCur tl rCur).length = tl.length := by simp
          rw [hs5_tll] at eclrC
          have e_pop : SB (sbIfPop rCur (sbRet (0 : Fin 2)) (sbSeq1 (sbClear 36 rCur) (sbRet 1))
              (sbSeq1 (sbClear 36 rCur) (sbRet 1))) s5 1 st (1 + (2 * tl.length + 2 + 1)) := by
            cases b
            · exact sb_ifPop_false hs5_cur (sb_seq1 eclrC (sb_ret (1 : Fin 2) st))
            · exact sb_ifPop_true hs5_cur (sb_seq1 eclrC (sb_ret (1 : Fin 2) st))
          have htl_len : tl.length ≤ tbl.length := by simp at hcur'; omega
          exact sb_weaken e_pop (by omega)
    · simp only [heq, ↓reduceIte] at hchk_out
      obtain rfl := ht rfl
      have h5st : s5 = st := by
        rw [← hs5_eq]
        funext r; by_cases hrc : r = rCur
        · subst hrc; rw [sbUpd_self, hs5_cur, hchk_out]
        · rw [sbUpd_ne _ hrc]
      have e_pop := sb_ifPop_empty (B0 := sbRet 0)
        (Bf := sbSeq1 (sbClear 36 rCur) (sbRet 1))
        (Bt := sbSeq1 (sbClear 36 rCur) (sbRet 1)) (hs5_cur.trans hchk_out) (sb_ret (0 : Fin 2) s5)
      refine Eq.ndrec (motive := fun y => SB (sbIfPop rCur (sbRet 0) (sbSeq1 (sbClear 36 rCur) (sbRet 1))
          (sbSeq1 (sbClear 36 rCur) (sbRet 1))) s5 0 y (2 * tbl.length + 6))
        (sb_weaken e_pop (by omega)) h5st
  have hfin_bd :
      7 * (st rTbl).length + 5 +
        (CH * (x.length + 1) ^ DH +
          (1 +
            ((H1 + 1) * (C_step * (H1 + tbl.length + 2) ^ D_step) + 3 +
              (2 * idx'.length + 2 + (2 * tbl.length + 6))))) ≤
      C_tot * m ^ D_tot := by
    rw [hCtot_eq]
    have ht_m : tbl.length ≤ m ^ D_tot := le_trans (by dsimp [m]; omega) hm_Dtot
    have hi_le : idx'.length ≤ (cH + 1) * m ^ D_tot := le_trans hidx' hH1_Dtot
    have h2_1 : 2 * ((cH + 1) * m ^ D_tot) = 2 * (cH * m ^ D_tot) + 2 * m ^ D_tot := by ring
    have h2i : 2 * idx'.length ≤ 2 * (cH * m ^ D_tot) + 2 * m ^ D_tot := by
      have hmul := Nat.mul_le_mul_left 2 hi_le; rw [h2_1] at hmul; exact hmul
    have h2ch : (2 * cH + 40) * m ^ D_tot = 2 * (cH * m ^ D_tot) + 40 * m ^ D_tot := by ring
    change 7 * tbl.length + 5 + _ ≤ _
    rw [h2ch]
    omega
  cases hcf : checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 H1 tbl with
  | true =>
      have e_post := e_all_exit 0 true hcf (fun _ => rfl) (fun h => by cases h)
      have e_tot := sb_seq1 e_copy (sb_seq1 e_poly (sb_seq1 e_push
        (sb_seq1 eloop (sb_seq1 eclrI e_post))))
      exact sb_weaken (by
        dsimp [sbVerifySOUPTable, loopBlk, stepBody, checkWitness, failBody,
          rX, rTbl, rCur, rIdx, rBound, rQ0, rV, rTail, rArg, rO1, rO2, rBa, rPw, rS1, rS2] at e_tot ⊢
        simpa using e_tot) hfin_bd
  | false =>
      have e_post := e_all_exit 1 false hcf (fun h => by cases h) (fun _ => rfl)
      have e_tot := sb_seq1 e_copy (sb_seq1 e_poly (sb_seq1 e_push
        (sb_seq1 eloop (sb_seq1 eclrI e_post))))
      exact sb_weaken (by
        dsimp [sbVerifySOUPTable, loopBlk, stepBody, checkWitness, failBody,
          rX, rTbl, rCur, rIdx, rBound, rQ0, rV, rTail, rArg, rO1, rO2, rBa, rPw, rS1, rS2] at e_tot ⊢
        simpa using e_tot) hfin_bd

/-- Register-preserving application wrapper for `sb_lift`. -/
theorem sb_lift_apply {k k' m : Nat} (hle : k ≤ k') {B : StackBlock k m}
    {st st' : SBState k} {q : Fin m} {bd : Nat} (hB : SB B st q st' bd)
    (s0 : SBState k') (hs0 : ∀ r : Fin k, s0 ⟨r.val, by omega⟩ = st r) :
    SB (sbLift hle B) s0 q (fun i : Fin k' => if h : i.val < k then st' ⟨i.val, h⟩ else s0 i) bd := by
  have h := sb_lift hle hB s0
  have hpre : (fun i : Fin k' => if h : i.val < k then st ⟨i.val, h⟩ else s0 i) = s0 := by
    funext i; split_ifs with hi
    · exact (hs0 ⟨i.val, hi⟩).symm
    · rfl
  change SB (sbLift hle B)
      (fun i : Fin k' => if h : i.val < k then st ⟨i.val, h⟩ else s0 i) q
      (fun i : Fin k' => if h : i.val < k then st' ⟨i.val, h⟩ else s0 i) bd at h
  rw [hpre] at h
  exact h

private theorem encListNth_length_le :
    ∀ (idx : Nat) (tbl w : Word), encListNth tbl idx = some w → w.length ≤ tbl.length
  | 0, tbl, w, h => by
      simp only [encListNth] at h
      cases hup : unpackPairProof tbl with
      | none => simp [hup] at h
      | some pr =>
          rcases pr with ⟨a, b⟩
          simp only [hup, Option.map_some, Option.some.injEq] at h
          subst h
          exact le_trans (Nat.le_add_right _ _) (unpackPairProof_len_le' hup)
  | idx + 1, tbl, w, h => by
      simp only [encListNth] at h
      cases hup : unpackPairProof tbl with
      | none => simp [hup] at h
      | some pr =>
          rcases pr with ⟨a, b⟩
          simp only [hup] at h
          exact le_trans (encListNth_length_le idx b w h)
            (le_trans (Nat.le_add_left _ _) (unpackPairProof_len_le' hup))

/-- `bmOracleAnswers` after `r` steps has length `r`. -/
theorem bmOracleAnswers_length_eq (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (O : Word → Bool) (pkt : Word) (r : Nat) :
    (bmOracleAnswers p_qcont p_qbit cq kq L_q O pkt r).length = r := by
  induction r with
  | zero => simp [bmOracleAnswers.eq_1]
  | succ r ih => simp [bmOracleAnswers.eq_2, ih]

/-- Bounded-query variant of `sb_evalOracle` exposing query-length and transcript-length
invariants to `oracleB`. -/
theorem sb_evalOracle_bounded (M : ClockedOracleMachine) (k : Nat)
    (oracleB : StackBlock (k + 25) 2) (Co Do : Nat) :
    ∃ C D : Nat, ∀ (O : Word → Bool) (st : SBState (k + 25)) (auxLen : Nat),
      (∀ r : Fin (k + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (k + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      (∀ (sa : SBState (k + 25)),
        (∀ r : Fin (k + 25), r.val < 12 → sa r = []) →
        (∀ r : Fin (k + 25), 15 ≤ r.val → r.val < 23 → sa r = []) →
        (∀ r : Fin (k + 25), 24 ≤ r.val → sa r = st r) →
        (sa ⟨14, by omega⟩).length ≤ M.maxQueryLen (st ⟨12, by omega⟩) →
        (sa ⟨13, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) →
        (sa ⟨23, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) →
        sa ⟨12, by omega⟩ = st ⟨12, by omega⟩ →
        SB oracleB sa (if O (sa ⟨14, by omega⟩) then 0 else 1) sa
          (Co * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + auxLen + 2) ^ Do)) →
      SB (sbEvalOracle M k oracleB) st
        (if decide (M.eval O (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (C * ((st ⟨12, by omega⟩).length + auxLen + 2) ^ D) := by
  let rPkt : Fin (k + 25) := ⟨12, by omega⟩
  let rAns : Fin (k + 25) := ⟨13, by omega⟩
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rArg : Fin (k + 25) := ⟨15, by omega⟩
  let rTmp : Fin (k + 25) := ⟨19, by omega⟩
  let rScr1 : Fin (k + 25) := ⟨20, by omega⟩
  let rScr2 : Fin (k + 25) := ⟨21, by omega⟩
  let rRoundCtr : Fin (k + 25) := ⟨23, by omega⟩
  let buildQ : StackBlock (k + 25) 1 := sbBuildQuery M (k + 2)
  let decBM : StackBlock (k + 25) 3 := sbRunClockedBM M.p_dec M.cd M.kd (k + 13) rArg
  let stepBody : StackBlock (k + 25) 2 :=
    sbSeq1 buildQ
      (sbSeq1 (sbSeq2 oracleB (.push rAns true) (.push rAns false))
        (sbSeq1 (sbClear (k + 25) rQuery) (sbRet 1)))
  let loopBlk : StackBlock (k + 25) 1 :=
    .loop (sbIfPop rRoundCtr (sbRet 0) stepBody stepBody)
  obtain ⟨C1, D1, hP1⟩ := sb_polyP_poly (k := k + 25) M.cQ M.kQ 1 (by omega)
    (rX := rPkt) (rOut := rRoundCtr) (rBase := rArg) (rPow := rTmp) (rScr1 := rScr1) (rScr2 := rScr2)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
  obtain ⟨Cq, Dq, hBQ⟩ := sb_buildQuery M (k + 2)
  obtain ⟨Cd, Dd, hDec⟩ := sb_runClockedBM_poly M.p_dec M.cd M.kd (k + 13) rArg (by simp [rArg])
  let KQ := max M.kQ 1
  let KL := max M.kL 1
  let C_qarg := M.cQ + 2
  let C_qlen := M.cL + 2
  let D_step := max (KQ * Dq + KQ) (KL * Do + KL)
  let C_step := Cq * C_qarg ^ Dq + Co * C_qlen ^ Do + 2 * M.cL + 8
  let C_dec_arg := 2 + M.cQ + 2
  let D_tot := max D1 (max (D_step + KQ) (KQ * Dd + KQ)) + 1
  let C_tot := C1 + (M.cQ + 2) * C_step + Cd * C_dec_arg ^ Dd + 25 * M.cQ + 60
  refine ⟨C_tot, D_tot, fun O st auxLen hclean0 hcleanM horacle => ?_⟩
  set pkt := st rPkt
  set Q := M.cQ * (pkt.length + 1) ^ M.kQ
  set L := M.cL * (pkt.length + 1) ^ M.kL
  set m := pkt.length + auxLen + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hS_Q : Q ≤ M.cQ * m ^ KQ := by
    have h1 : (pkt.length + 1) ^ M.kQ ≤ m ^ M.kQ := Nat.pow_le_pow_left (by dsimp [m]; omega) _
    have h2 : m ^ M.kQ ≤ m ^ KQ := Nat.pow_le_pow_right hm (le_max_left _ _)
    exact Nat.mul_le_mul_left M.cQ (le_trans h1 h2)
  have hS_L : L ≤ M.cL * m ^ KL := by
    have h1 : (pkt.length + 1) ^ M.kL ≤ m ^ M.kL := Nat.pow_le_pow_left (by dsimp [m]; omega) _
    have h2 : m ^ M.kL ≤ m ^ KL := Nat.pow_le_pow_right hm (le_max_left _ _)
    exact Nat.mul_le_mul_left M.cL (le_trans h1 h2)
  have hrAns : st rAns = [] := hcleanM rAns (by simp [rAns]) (by simp [rAns])
  have hrQuery : st rQuery = [] := hcleanM rQuery (by simp [rQuery]) (by simp [rQuery])
  have hrArg : st rArg = [] := hcleanM rArg (by simp [rArg]) (by simp [rArg])
  have hrTmp : st rTmp = [] := hcleanM rTmp (by simp [rTmp]) (by simp [rTmp])
  have hrScr1 : st rScr1 = [] := hcleanM rScr1 (by simp [rScr1]) (by simp [rScr1])
  have hrScr2 : st rScr2 = [] := hcleanM rScr2 (by simp [rScr2]) (by simp [rScr2])
  have hrRound : st rRoundCtr = [] := hcleanM rRoundCtr (by simp [rRoundCtr]) (by simp [rRoundCtr])
  have ep1 := hP1 st hrRound hrArg hrTmp hrScr1 hrScr2
  let s1 := sbUpd st rRoundCtr (List.replicate Q true)
  have hloop : ∀ (rem r : Nat) (sa : SBState (k + 25)),
      rem + r = Q →
      sa = sbUpd (sbUpd st rRoundCtr (List.replicate rem true)) rAns
        (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt r).reverse →
      SB loopBlk sa 0
        (sbUpd st rAns (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt Q).reverse)
        ((rem + 1) * (C_step * m ^ D_step) + 2) := by
    intro rem
    induction rem with
    | zero =>
        intro r sa hrem hsa
        have hr : r = Q := by omega
        have hjc : sa rRoundCtr = [] := by simp [hsa, rRoundCtr, rAns]
        have hs_eq : sa = sbUpd st rAns
            (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt Q).reverse := by
          funext i
          by_cases hi1 : i = rAns; · subst hi1; simp [hsa, hr, rAns, rRoundCtr]
          by_cases hi2 : i = rRoundCtr
          · subst hi2; simp [hsa, hrRound, rRoundCtr, rAns]
          simp [hsa, sbUpd, hi1, hi2]
        rw [← hs_eq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty (Bf := stepBody) (Bt := stepBody)
          hjc (sb_ret (0 : Fin 2) sa))) (by omega)
    | succ rem ih =>
        intro r sa hrem hsa
        set ansF := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt r
        let sb0 := sbUpd sa rRoundCtr (List.replicate rem true)
        have hsb0_0 : ∀ i : Fin (k + 25), i.val < 12 → sb0 i = [] := by
          intro i hi; simp [sb0, hsa, (show i ≠ rRoundCtr from fin_ne_of_val' (by dsimp [rRoundCtr]; omega)),
            (show i ≠ rAns from fin_ne_of_val' (by dsimp [rAns]; omega)), hclean0 i hi]
        have hsb0_clean : ∀ i : Fin (k + 25), 14 ≤ i.val → i.val < 22 → sb0 i = [] := by
          intro i hi1 hi2
          simp [sb0, hsa, (show i ≠ rRoundCtr from fin_ne_of_val' (by dsimp [rRoundCtr]; omega)),
            (show i ≠ rAns from fin_ne_of_val' (by dsimp [rAns]; omega)), hcleanM i (by omega) (by omega)]
        have ebq := hBQ sb0 ansF
          (by simp [sb0, hsa, rAns, rRoundCtr])
          hsb0_0 (hsb0_clean ⟨14, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨15, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨17, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨18, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨19, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨20, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨21, by omega⟩ (by simp) (by simp))
        have ebq' : SB buildQ sb0 0 (sbUpd sb0 rQuery
            (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansF))
            (Cq * (pkt.length + ansF.length + 2) ^ Dq) := by
          have hpkt0 : sb0 ⟨12, by omega⟩ = pkt := by
            simp [sb0, hsa, rPkt, rAns, rRoundCtr, pkt]
          simpa [buildQ, L, hpkt0] using ebq
        let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansF
        let sb1 := sbUpd sb0 rQuery q
        have hsb1_0 : ∀ i : Fin (k + 25), i.val < 12 → sb1 i = [] := by
          intro i hi; simp [sb1, (show i ≠ rQuery from fin_ne_of_val' (by dsimp [rQuery]; omega)), hsb0_0 i hi]
        have hsb1_m : ∀ i : Fin (k + 25), 15 ≤ i.val → i.val < 23 → sb1 i = [] := by
          intro i hi1 hi2
          simp [sb1, sb0, hsa, (show i ≠ rQuery from fin_ne_of_val' (by dsimp [rQuery]; omega)),
            (show i ≠ rRoundCtr from fin_ne_of_val' (by dsimp [rRoundCtr]; omega)),
            (show i ≠ rAns from fin_ne_of_val' (by dsimp [rAns]; omega)), hcleanM i (by omega) (by omega)]
        have hsb1_t : ∀ i : Fin (k + 25), 24 ≤ i.val → sb1 i = st i := by
          intro i hi1
          simp [sb1, sb0, hsa, (show i ≠ rQuery from fin_ne_of_val' (by dsimp [rQuery]; omega)),
            (show i ≠ rRoundCtr from fin_ne_of_val' (by dsimp [rRoundCtr]; omega)),
            (show i ≠ rAns from fin_ne_of_val' (by dsimp [rAns]; omega))]
        have h_q_len : q.length ≤ L := bmBuildQuery_length_le _ _ _ _ _ _ _
        have h_ql : (sb1 ⟨14, by omega⟩).length ≤ M.maxQueryLen (st ⟨12, by omega⟩) := by
          change (sb1 rQuery).length ≤ L
          simpa [sb1, rQuery] using h_q_len
        have h_al : (sb1 ⟨13, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) := by
          have h13 : sb1 ⟨13, by omega⟩ = ansF.reverse := by
            simp [sb1, sb0, hsa, rAns, rQuery, rRoundCtr]
          rw [h13, List.length_reverse]
          dsimp [ansF]
          rw [bmOracleAnswers_length_eq]
          change r ≤ Q
          omega
        have h_cl : (sb1 ⟨23, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) := by
          have h23 : sb1 ⟨23, by omega⟩ = List.replicate rem true := by
            simp [sb1, sb0, rRoundCtr, rQuery]
          rw [h23, List.length_replicate]
          change rem ≤ Q
          omega
        have hsb1_p : sb1 ⟨12, by omega⟩ = pkt := by
          simp [sb1, sb0, hsa, rPkt, rQuery, rAns, rRoundCtr, pkt]
        have eor := horacle sb1 hsb1_0 hsb1_m hsb1_t h_ql h_al h_cl hsb1_p
        have hsb1_q : sb1 ⟨14, by omega⟩ = q := by simp [sb1, rQuery]
        rw [hsb1_q, hsb1_p] at eor
        let sb2 := sbUpd sb1 rAns (O q :: sb1 rAns)
        have epush : SB (sbSeq2 oracleB (.push rAns true) (.push rAns false)) sb1 0 sb2
            (Co * (q.length + pkt.length + auxLen + 2) ^ Do + 1) := by
          cases hOq : O q with
          | true =>
              rw [hOq] at eor
              simpa [sb2, hOq] using sb_seq2_0 eor (sb_push rAns true sb1)
          | false =>
              rw [hOq] at eor
              simpa [sb2, hOq] using sb_seq2_1 eor (sb_push rAns false sb1)
        have eclr := sb_clear rQuery sb2
        let sb3 := sbUpd sb2 rQuery []
        have hsb2_q : (sb2 rQuery).length = q.length := by simp [sb2, sb1, rQuery, rAns]
        have hstep_body := sb_seq1 ebq' (sb_seq1 epush (sb_seq1 eclr (sb_ret (1 : Fin 2) sb3)))
        have hstep_if : SB (sbIfPop rRoundCtr (sbRet 0) stepBody stepBody) sa 1 sb3 _ :=
          sb_ifPop_true (by simp [hsa, rRoundCtr, rAns, List.replicate_succ]) hstep_body
        have hsb3_eq : sb3 = sbUpd (sbUpd st rRoundCtr (List.replicate rem true)) rAns
            (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt (r + 1)).reverse := by
          funext i
          by_cases h_q : i = rQuery
          · subst h_q; simp [sb3, sb2, sb1, sb0, hsa, hrQuery, rQuery, rAns, rRoundCtr]
          by_cases h_a : i = rAns
          · subst h_a; simp [sb3, sb2, sb1, sb0, hsa, rQuery, rAns, rRoundCtr, bmOracleAnswers, q, ansF]
          by_cases h_c : i = rRoundCtr
          · subst h_c; simp [sb3, sb2, sb1, sb0, hsa, rQuery, rAns, rRoundCtr]
          simp [sb3, sb2, sb1, sb0, hsa, h_q, h_a, h_c]
        have hsf := ih (r + 1) sb3 (by omega) hsb3_eq
        have h_ans_len : ansF.length = r := bmOracleAnswers_length _ _ _ _ _ _ _ _
        have hr_le : r ≤ M.cQ * m ^ KQ := le_trans (by omega : r ≤ Q) hS_Q
        have h1_KQ : 1 ≤ m ^ KQ := Nat.one_le_pow _ _ hm
        have h1_KL : 1 ≤ m ^ KL := Nat.one_le_pow _ _ hm
        have hm_KQ : m ≤ m ^ KQ := by
          simpa using Nat.pow_le_pow_right hm (show 1 ≤ KQ by dsimp [KQ]; omega)
        have harg_q : pkt.length + ansF.length + 2 ≤ C_qarg * m ^ KQ := by
          have : C_qarg * m ^ KQ = M.cQ * m ^ KQ + 2 * m ^ KQ := by dsimp [C_qarg]; ring
          rw [this, h_ans_len]
          have : pkt.length + 2 ≤ m := by dsimp [m]; omega
          omega
        have harg_o : q.length + pkt.length + auxLen + 2 ≤ C_qlen * m ^ KL := by
          have : C_qlen * m ^ KL = M.cL * m ^ KL + 2 * m ^ KL := by dsimp [C_qlen]; ring
          rw [this]
          have hm_KL : m ≤ m ^ KL := by
            simpa using Nat.pow_le_pow_right hm (show 1 ≤ KL by dsimp [KL]; omega)
          omega
        have hbd_q : Cq * (pkt.length + ansF.length + 2) ^ Dq ≤ Cq * C_qarg ^ Dq * m ^ D_step := by
          have hp1 : (pkt.length + ansF.length + 2) ^ Dq ≤ (C_qarg * m ^ KQ) ^ Dq :=
            Nat.pow_le_pow_left harg_q Dq
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hp2 : m ^ (KQ * Dq) ≤ m ^ D_step :=
            Nat.pow_le_pow_right hm (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Cq (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
        have hbd_o : Co * (q.length + pkt.length + auxLen + 2) ^ Do ≤ Co * C_qlen ^ Do * m ^ D_step := by
          have hp1 : (q.length + pkt.length + auxLen + 2) ^ Do ≤ (C_qlen * m ^ KL) ^ Do :=
            Nat.pow_le_pow_left harg_o Do
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hp2 : m ^ (KL * Do) ≤ m ^ D_step :=
            Nat.pow_le_pow_right hm (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Co (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
        have h_1D : 1 ≤ m ^ D_step := Nat.one_le_pow _ _ hm
        have h_L_D : L ≤ M.cL * m ^ D_step := by
          have : m ^ KL ≤ m ^ D_step :=
            Nat.pow_le_pow_right hm (le_trans (Nat.le_add_left KL _) (le_max_right _ _))
          exact le_trans hS_L (Nat.mul_le_mul_left M.cL this)
        have hstep_bd : 1 + (Cq * (pkt.length + ansF.length + 2) ^ Dq +
            (Co * (q.length + pkt.length + auxLen + 2) ^ Do + 1 + ((2 * (sb2 rQuery).length + 2) + 1))) ≤
            C_step * m ^ D_step := by
          rw [hsb2_q]
          have hC : C_step * m ^ D_step =
              Cq * C_qarg ^ Dq * m ^ D_step + Co * C_qlen ^ Do * m ^ D_step +
                2 * (M.cL * m ^ D_step) + 8 * m ^ D_step := by
            dsimp [C_step]; ring
          rw [hC]; omega
        refine sb_weaken (sb_loop_step hstep_if hsf) ?_
        have hmul : (rem + 1 + 1) * (C_step * m ^ D_step) + 2 =
            C_step * m ^ D_step + ((rem + 1) * (C_step * m ^ D_step) + 2) := by ring
        omega
  have eloop := hloop Q 0 s1 (by omega) (by
    funext i
    by_cases hi1 : i = rAns; · subst hi1; simp [s1, sbUpd, hrAns, rAns, rRoundCtr, bmOracleAnswers]
    by_cases hi2 : i = rRoundCtr; · subst hi2; simp [s1, sbUpd, rAns, rRoundCtr]
    simp [s1, sbUpd, hi1, hi2])
  set ans := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt Q
  let s2 := sbUpd st rAns ans.reverse
  have erev := sb_revInto (src := rAns) (dst := rTmp) (mkFin_ne' (by decide)) s2
  let s3 := sbUpd (sbUpd s2 rAns []) rTmp ((s2 rAns).reverse ++ s2 rTmp)
  have epack := sb_packPair (u := rPkt) (r_v := rTmp) (out := rArg) (scr := rScr1)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    s3 (by simp [s3, s2, sbUpd, hrScr1, rScr1, rTmp, rAns])
  let s4 := sbUpd s3 rArg (pairProof (s3 rPkt) (s3 rTmp) ++ s3 rArg)
  have eclTmp := sb_clear rTmp s4
  let s5 := sbUpd s4 rTmp []
  have hs5_eq : s5 = sbUpd st rArg (pairPacket pkt ans) := by
    funext i
    by_cases hi1 : i = rArg
    · subst hi1; simp [s5, s4, s3, s2, sbUpd, hrArg, hrTmp, rArg, rTmp, rAns, rPkt, pairPacket, pkt]
    by_cases hi2 : i = rTmp
    · subst hi2; simp [s5, s4, s3, s2, sbUpd, hrTmp, rTmp, rAns, rArg]
    by_cases hi3 : i = rAns
    · subst hi3; simp [s5, s4, s3, s2, sbUpd, hrAns, rAns, rTmp, rArg]
    simp [s5, s4, s3, s2, sbUpd, hi1, hi2, hi3]
  have hs5_clean : ∀ i : Fin (k + 13 + 12), i.val < 12 → s5 i = [] := by
    intro i hi
    have hi' : (⟨i.val, by omega⟩ : Fin (k + 25)) ≠ rTmp := fin_ne_of_val' (by dsimp [rTmp]; omega)
    have hi'' : (⟨i.val, by omega⟩ : Fin (k + 25)) ≠ rArg := fin_ne_of_val' (by dsimp [rArg]; omega)
    have hi''' : (⟨i.val, by omega⟩ : Fin (k + 25)) ≠ rAns := fin_ne_of_val' (by dsimp [rAns]; omega)
    simp [s5, s4, s3, s2, sbUpd, hi', hi'', hi''', hclean0 ⟨i.val, by omega⟩ hi]
  have edec := hDec s5 hs5_clean
  have hs5_arg : s5 rArg = pairPacket pkt ans := by simp [hs5_eq, rArg]
  rw [hs5_arg] at edec
  have eclArg := sb_clear rArg s5
  have hs_arg_clr : sbUpd s5 rArg [] = st := by
    funext i
    by_cases hi : i = rArg
    · subst hi; simp [sbUpd, hrArg]
    · simp [hs5_eq, sbUpd, hi]
  rw [hs_arg_clr] at eclArg
  have hs_eval : M.eval O (st ⟨12, by omega⟩) =
      BinaryMachine.evaluate M.p_dec (pairPacket pkt ans) (bmClock M.cd M.kd (pairPacket pkt ans)) := rfl
  have hans_len_Q : ans.length = Q := bmOracleAnswers_length _ _ _ _ _ _ _ _
  have h1_Dtot : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm
  have h_ep1 : C1 * (pkt.length + 1) ^ D1 ≤ C1 * m ^ D_tot := by
    have hp1 : (pkt.length + 1) ^ D1 ≤ m ^ D1 := Nat.pow_le_pow_left (by dsimp [m]; omega) _
    have hp2 : m ^ D1 ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    exact Nat.mul_le_mul_left C1 (le_trans hp1 hp2)
  have h_loop_bd : (Q + 1) * (C_step * m ^ D_step) ≤ (M.cQ + 2) * C_step * m ^ D_tot := by
    have h1_KQ : 1 ≤ m ^ KQ := Nat.one_le_pow _ _ hm
    have hQS : Q + 1 ≤ (M.cQ + 1) * m ^ KQ := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul := Nat.mul_le_mul_right (C_step * m ^ D_step) hQS
    have hrw : (M.cQ + 1) * m ^ KQ * (C_step * m ^ D_step) =
        (M.cQ + 1) * C_step * m ^ (D_step + KQ) := by
      calc (M.cQ + 1) * m ^ KQ * (C_step * m ^ D_step)
        _ = (M.cQ + 1) * C_step * (m ^ D_step * m ^ KQ) := by ring
        _ = (M.cQ + 1) * C_step * m ^ (D_step + KQ) := by rw [← Nat.pow_add]
    have hpow : m ^ (D_step + KQ) ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    calc (Q + 1) * (C_step * m ^ D_step)
      _ ≤ (M.cQ + 1) * C_step * m ^ (D_step + KQ) := by rw [← hrw]; exact hmul
      _ ≤ (M.cQ + 1) * C_step * m ^ D_tot := Nat.mul_le_mul_left _ hpow
      _ ≤ (M.cQ + 2) * C_step * m ^ D_tot := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have h_dec_bd : Cd * ((pairPacket pkt ans).length + 2) ^ Dd ≤ Cd * C_dec_arg ^ Dd * m ^ D_tot := by
    have h1_KQ : 1 ≤ m ^ KQ := Nat.one_le_pow _ _ hm
    have hm_KQ : m ≤ m ^ KQ := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ KQ by dsimp [KQ]; omega)
    have hpp : (pairPacket pkt ans).length + 2 ≤ C_dec_arg * m ^ KQ := by
      rw [pairPacket_length, hans_len_Q]
      have : C_dec_arg * m ^ KQ = 2 * m ^ KQ + M.cQ * m ^ KQ + 2 * m ^ KQ := by
        dsimp [C_dec_arg]; ring
      rw [this]
      have : pkt.length ≤ m ^ KQ := le_trans (by dsimp [m]; omega) hm_KQ
      omega
    have hp1 : ((pairPacket pkt ans).length + 2) ^ Dd ≤ (C_dec_arg * m ^ KQ) ^ Dd :=
      Nat.pow_le_pow_left hpp Dd
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
    have hp2 : m ^ (KQ * Dd) ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left Cd (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
  have hm_Dtot : m ≤ m ^ D_tot := by
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ D_tot by dsimp [D_tot]; omega)
  have hQ_Dtot : Q ≤ M.cQ * m ^ D_tot := by
    have : m ^ KQ ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    exact le_trans hS_Q (Nat.mul_le_mul_left M.cQ this)
  have hpkt_Dtot : pkt.length ≤ m ^ D_tot := le_trans (by dsimp [m]; omega) hm_Dtot
  have l_s2 : (s2 rAns).length = Q := by simp [s2, rAns, hans_len_Q]
  have l_s3_p : (s3 rPkt).length = pkt.length := by simp [s3, s2, sbUpd, rPkt, rTmp, rAns, pkt]
  have l_s3_t : (s3 rTmp).length = Q := by simp [s3, s2, hrTmp, rTmp, rAns, hans_len_Q]
  have l_s4_t : (s4 rTmp).length = Q := by simp [s4, rTmp, rArg, l_s3_t]
  have l_s5_a : (s5 rArg).length = 2 * pkt.length + Q + 1 := by
    rw [hs5_arg, pairPacket_length, hans_len_Q]
  have hCtot : C_tot * m ^ D_tot =
      C1 * m ^ D_tot + (M.cQ + 2) * C_step * m ^ D_tot +
        Cd * C_dec_arg ^ Dd * m ^ D_tot + (25 * M.cQ + 60) * m ^ D_tot := by
    dsimp [C_tot]; ring
  have htail_bd : 2 + (3 * (s2 rAns).length + 2) + (14 * (s3 rPkt).length + 7 * (s3 rTmp).length + 20) +
      (2 * (s4 rTmp).length + 2) + ((2 * (s5 rArg).length + 2) + 1) ≤
      (25 * M.cQ + 60) * m ^ D_tot := by
    rw [l_s2, l_s3_p, l_s3_t, l_s4_t, l_s5_a]
    have h25 : (25 * M.cQ + 60) * m ^ D_tot = 25 * (M.cQ * m ^ D_tot) + 60 * m ^ D_tot := by ring
    rw [h25]; omega
  have htot_bd :
      C1 * ((st rPkt).length + 1) ^ D1 +
        (((Q + 1) * (C_step * m ^ D_step) + 2) +
          (3 * (s2 rAns).length + 2 +
            (14 * (s3 rPkt).length + 7 * (s3 rTmp).length + 20 +
              (2 * (s4 rTmp).length + 2 +
                (Cd * ((pairPacket pkt ans).length + 2) ^ Dd + (2 * (s5 rArg).length + 2 + 1)))))) ≤
      C_tot * m ^ D_tot := by
    change C1 * (pkt.length + 1) ^ D1 + _ ≤ _
    rw [hCtot]; omega
  unfold sbEvalOracle
  rw [hs_eval]
  cases hev : BinaryMachine.evaluate M.p_dec (pairPacket pkt ans) (bmClock M.cd M.kd (pairPacket pkt ans)) with
  | none =>
      rw [hev] at edec
      have htot := sb_seq1 ep1 (sb_seq1 eloop (sb_seq1 erev (sb_seq1 epack (sb_seq1 eclTmp
        (sb_seq3_2 (B₀ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 0))
          (B₁ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)) edec
          (sb_seq1 eclArg (sb_ret (1 : Fin 2) st)))))))
      simpa [bmClock] using sb_weaken htot htot_bd
  | some b =>
      cases b
      · rw [hev] at edec
        have htot := sb_seq1 ep1 (sb_seq1 eloop (sb_seq1 erev (sb_seq1 epack (sb_seq1 eclTmp
          (sb_seq3_1 (B₀ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 0))
            (B₂ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)) edec
            (sb_seq1 eclArg (sb_ret (1 : Fin 2) st)))))))
        simpa [bmClock] using sb_weaken htot htot_bd
      · rw [hev] at edec
        have htot := sb_seq1 ep1 (sb_seq1 eloop (sb_seq1 erev (sb_seq1 epack (sb_seq1 eclTmp
          (sb_seq3_0 (B₁ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1))
            (B₂ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)) edec
            (sb_seq1 eclArg (sb_ret (0 : Fin 2) st)))))))
        simpa [bmClock] using sb_weaken htot htot_bd

private def sbEvalSOUPOracle (p_AY : BinaryMachine.Program) (ctA ktA k : Nat) :
    StackBlock (k + 25) 2 :=
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rCur : Fin (k + 25) := ⟨15, by omega⟩
  let rIdx : Fin (k + 25) := ⟨16, by omega⟩
  let rOut : Fin (k + 25) := ⟨17, by omega⟩
  let rTail : Fin (k + 25) := ⟨18, by omega⟩
  let rArg : Fin (k + 25) := ⟨19, by omega⟩
  let rScr : Fin (k + 25) := ⟨20, by omega⟩
  let rTbl : Fin (k + 25) := ⟨24, by omega⟩
  sbSeq1 (sbCopyWord (k + 25) rTbl rCur rScr)
    (sbSeq1 (sbPushLenZeros (k + 25) rQuery rIdx rScr)
      (sbSeq2 (sbEncListNth (k + 25) rCur rIdx rOut rTail rScr)
        (sbSeq2 (sbCallPairBM p_AY ctA ktA (k + 13) rQuery rOut rArg rScr)
          (sbSeq1 (sbClear (k + 25) rOut) (sbRet 0))
          (sbSeq1 (sbClear (k + 25) rOut) (sbRet 1)))
        (sbRet 1)))

private theorem sb_evalSOUPOracle (p_AY p_AZ : BinaryMachine.Program)
    (cA kA ctA ktA k : Nat) :
    ∃ Co Do : Nat, ∀ (A : Word → Bool) (u : Nat → Word),
      (∀ m : Nat, (u m).length ≤ cA * (m + 1) ^ kA ∧
        ∀ q : Word, q.length = m →
          (A q = true →
            BinaryMachine.evaluate p_AY (pairPacket q (u m))
              (bmClock ctA ktA (pairPacket q (u m))) = some true ∧
            (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA → v' ≠ u m →
              BinaryMachine.evaluate p_AY (pairPacket q v')
                (bmClock ctA ktA (pairPacket q v')) = some false) ∧
            (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA →
              BinaryMachine.evaluate p_AZ (pairPacket q v')
                (bmClock ctA ktA (pairPacket q v')) = some false)) ∧
          (A q = false →
            BinaryMachine.evaluate p_AZ (pairPacket q (u m))
              (bmClock ctA ktA (pairPacket q (u m))) = some true ∧
            (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA → v' ≠ u m →
              BinaryMachine.evaluate p_AZ (pairPacket q v')
                (bmClock ctA ktA (pairPacket q v')) = some false) ∧
            (∀ v' : Word, v'.length ≤ cA * (m + 1) ^ kA →
              BinaryMachine.evaluate p_AY (pairPacket q v')
                (bmClock ctA ktA (pairPacket q v')) = some false))) →
      ∀ (H : Nat) (tbl : Word) (sa : SBState (k + 25)),
        checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (H + 1) tbl = true →
        (∀ r : Fin (k + 25), r.val < 12 → sa r = []) →
        (∀ r : Fin (k + 25), 15 ≤ r.val → r.val < 23 → sa r = []) →
        sa ⟨24, by omega⟩ = tbl →
        (sa ⟨14, by omega⟩).length ≤ H →
        SB (sbEvalSOUPOracle p_AY ctA ktA k) sa (if A (sa ⟨14, by omega⟩) then 0 else 1) sa
          (Co * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + tbl.length + 2) ^ Do) := by
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rCur : Fin (k + 25) := ⟨15, by omega⟩
  let rIdx : Fin (k + 25) := ⟨16, by omega⟩
  let rOut : Fin (k + 25) := ⟨17, by omega⟩
  let rTail : Fin (k + 25) := ⟨18, by omega⟩
  let rArg : Fin (k + 25) := ⟨19, by omega⟩
  let rScr : Fin (k + 25) := ⟨20, by omega⟩
  let rTbl : Fin (k + 25) := ⟨24, by omega⟩
  obtain ⟨CY, DY, hY⟩ := sb_callPairBM p_AY ctA ktA (k + 13)
    (rA := rQuery) (rB := rOut) (rArg := rArg) (rScr := rScr)
    (by simp [rArg]) (by simp [rQuery, rOut, rArg, rScr])
  refine ⟨CY + 65, max DY 2, fun A u hu H tbl sa htbl h0 hm hT hq => ?_⟩
  have htbl_eq := (checkSOUPTableFrom_iff p_AY p_AZ cA kA ctA ktA u hu (H + 1) 0 tbl).mp htbl
  set q := sa rQuery
  set m := q.length + (sa ⟨12, by omega⟩).length + tbl.length + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hq_lt : q.length < ((List.range (H + 1)).map fun j => u (0 + j)).length := by
    simp; omega
  have henc_raw := encListNth_encList ((List.range (H + 1)).map fun j => u (0 + j)) q.length hq_lt
  have henc : encListNth tbl q.length = some (u q.length) := by
    rw [htbl_eq]
    simpa using henc_raw
  have huv_len : (u q.length).length ≤ tbl.length := encListNth_length_le q.length tbl (u q.length) henc
  have ec := sb_copyWord (src := rTbl) (dst := rCur) (scr := rScr)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    sa (hm rScr (by simp [rScr]) (by simp [rScr]))
  let s1 := sbUpd sa rCur tbl
  have hs1_eq : sbUpd sa rCur (sa rTbl ++ sa rCur) = s1 := by
    rw [hT, hm rCur (by simp [rCur]) (by simp [rCur]), List.append_nil]
  rw [hs1_eq] at ec
  have ep := sb_pushLenZeros (src := rQuery) (dst := rIdx) (scr := rScr)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) s1
    (by dsimp only [s1, rScr, rCur]
        rw [sbUpd_ne _ (mkFin_ne' (by decide))]
        exact hm rScr (by simp [rScr]) (by simp [rScr]))
  let s2 := sbUpd s1 rIdx (List.replicate q.length false)
  have hs2_eq : sbUpd s1 rIdx (List.replicate (s1 rQuery).length false ++ s1 rIdx) = s2 := by
    have hq1 : s1 rQuery = q := by
      dsimp only [s1, rQuery, rCur]
      rw [sbUpd_ne _ (mkFin_ne' (by decide))]
    have hi1 : s1 rIdx = [] := by
      dsimp only [s1, rIdx, rCur]
      rw [sbUpd_ne _ (mkFin_ne' (by decide))]
      exact hm rIdx (by simp [rIdx]) (by simp [rIdx])
    rw [hq1, hi1, List.append_nil]
  rw [hs2_eq] at ep
  have hs2_len : (s2 rIdx).length = q.length := by simp [s2]
  have eenc := sb_encListNth (k := k + 25) (rCur := rCur) (rIdx := rIdx) (rOut := rOut)
    (rTail := rTail) (rScr := rScr) (by simp [rCur, rIdx, rOut, rTail, rScr])
    (List.replicate q.length false) tbl s2
    (by dsimp only [s2, s1, rCur, rIdx]; rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_self]) rfl
    (by dsimp only [s2, s1, rOut, rIdx, rCur]
        rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
        exact hm rOut (by simp [rOut]) (by simp [rOut]))
    (by dsimp only [s2, s1, rTail, rIdx, rCur]
        rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
        exact hm rTail (by simp [rTail]) (by simp [rTail]))
    (by dsimp only [s2, s1, rScr, rIdx, rCur]
        rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide))]
        exact hm rScr (by simp [rScr]) (by simp [rScr]))
  rw [List.length_replicate, henc, Option.isSome_some, Option.getD_some] at eenc
  let s3 := sbUpd sa rOut (u q.length)
  have hs3_eq : sbUpd (sbUpd (sbUpd s2 rCur []) rIdx []) rOut (u q.length) = s3 := by
    funext r
    by_cases hro : r = rOut; · subst hro; simp [sbUpd, s3]
    by_cases hri : r = rIdx
    · subst hri
      dsimp only [s3, rIdx, rOut]
      rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_self,
        sbUpd_ne _ (mkFin_ne' (by decide))]
      exact (hm rIdx (by simp [rIdx]) (by simp [rIdx])).symm
    by_cases hrc : r = rCur
    · subst hrc
      dsimp only [s3, rCur, rOut, rIdx]
      rw [sbUpd_ne _ (mkFin_ne' (by decide)), sbUpd_ne _ (mkFin_ne' (by decide)),
        sbUpd_self, sbUpd_ne _ (mkFin_ne' (by decide))]
      exact (hm rCur (by simp [rCur]) (by simp [rCur])).symm
    simp [sbUpd, s3, s2, s1, hro, hri, hrc]
  rw [hs3_eq] at eenc
  have hs3_0 : ∀ r : Fin (k + 25), r.val < 12 → s3 r = [] := fun r hr => by
    dsimp only [s3]
    rw [sbUpd_ne _ (show r ≠ rOut from fin_ne_of_val' (by dsimp [rOut]; omega))]
    exact h0 r hr
  have ebm := hY s3 (by intro r hr; exact hs3_0 ⟨r.val, by omega⟩ hr)
    (by dsimp only [s3, rArg, rOut]
        rw [sbUpd_ne _ (mkFin_ne' (by decide))]
        exact hm rArg (by simp [rArg]) (by simp [rArg]))
    (by dsimp only [s3, rScr, rOut]
        rw [sbUpd_ne _ (mkFin_ne' (by decide))]
        exact hm rScr (by simp [rScr]) (by simp [rScr]))
  have hs3_q : s3 rQuery = q := by
    dsimp only [s3, rQuery, rOut]
    rw [sbUpd_ne _ (mkFin_ne' (by decide))]
  have hs3_o : s3 rOut = u q.length := by simp [s3]
  rw [hs3_q, hs3_o] at ebm
  have eclr := sb_clear rOut s3
  have hs3_clr : sbUpd s3 rOut [] = sa := by
    funext r; by_cases hro : r = rOut
    · subst hro; simp [sbUpd, hm rOut (by simp [rOut]) (by simp [rOut])]
    · simp [s3, sbUpd, hro]
  rw [hs3_clr] at eclr
  have hspec := (hu q.length).2 q rfl
  have h_bd : 7 * (sa rTbl).length + 5 +
      (7 * (s1 rQuery).length + 7 +
        (40 * (q.length + 1) * (tbl.length + 2) +
          (CY * (q.length + (u q.length).length + 2) ^ DY +
            (2 * (s3 rOut).length + 2 + 1)))) ≤
      (CY + 65) * m ^ max DY 2 := by
    have hst : (sa rTbl).length = tbl.length := by rw [hT]
    have hsq : (s1 rQuery).length = q.length := by
      dsimp only [s1, rQuery, rCur]
      rw [sbUpd_ne _ (mkFin_ne' (by decide))]
    have hso : (s3 rOut).length = (u q.length).length := by simp [s3]
    rw [hst, hsq, hso]
    have hm_le : m ≤ m ^ max DY 2 :=
      by simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ max DY 2 by omega)
    have h2_le : m ^ 2 ≤ m ^ max DY 2 := Nat.pow_le_pow_right hm1 (le_max_right _ _)
    have hprod : (q.length + 1) * (tbl.length + 2) ≤ m ^ 2 := by
      have hm2 : m * m = m ^ 2 := by ring
      rw [← hm2]
      exact Nat.mul_le_mul (by dsimp [m]; omega) (by dsimp [m]; omega)
    have h40 : 40 * ((q.length + 1) * (tbl.length + 2)) ≤ 40 * m ^ max DY 2 :=
      Nat.mul_le_mul_left 40 (le_trans hprod h2_le)
    have hcy : CY * (q.length + (u q.length).length + 2) ^ DY ≤ CY * m ^ max DY 2 := by
      have hp1 : (q.length + (u q.length).length + 2) ^ DY ≤ m ^ DY :=
        Nat.pow_le_pow_left (by dsimp [m]; omega) DY
      have hp2 : m ^ DY ≤ m ^ max DY 2 := Nat.pow_le_pow_right hm1 (le_max_left _ _)
      exact Nat.mul_le_mul_left CY (le_trans hp1 hp2)
    have h65 : (CY + 65) * m ^ max DY 2 = CY * m ^ max DY 2 + 65 * m ^ max DY 2 := by ring
    rw [h65]
    have hlin : 7 * tbl.length + 5 + (7 * q.length + 7 + (2 * (u q.length).length + 2 + 1)) ≤
        25 * m ^ max DY 2 := by
      have h25_1 : 7 * tbl.length + 5 + (7 * q.length + 7 + (2 * (u q.length).length + 2 + 1)) ≤
          25 * m := by dsimp [m]; omega
      exact le_trans h25_1 (Nat.mul_le_mul_left 25 hm_le)
    have hmul_assoc : 40 * (q.length + 1) * (tbl.length + 2) =
        40 * ((q.length + 1) * (tbl.length + 2)) := by ring
    rw [hmul_assoc]
    omega
  cases hAq : A q with
  | true =>
      have hev := (hspec.1 hAq).1
      rw [hev] at ebm
      have ecomb := sb_seq1 ec (sb_seq1 ep (sb_seq2_0 (B₁ := sbRet 1) eenc
        (sb_seq2_0 (B₁ := sbSeq1 (sbClear (k + 25) rOut) (sbRet 1)) ebm
          (sb_seq1 eclr (sb_ret (0 : Fin 2) sa)))))
      dsimp [sbEvalSOUPOracle, rQuery, rCur, rIdx, rOut, rTail, rArg, rScr, rTbl] at ecomb ⊢
      simpa [q, m] using sb_weaken ecomb h_bd
  | false =>
      have hev := (hspec.2 hAq).2.2 (u q.length) (hu q.length).1
      rw [hev] at ebm
      have ecomb := sb_seq1 ec (sb_seq1 ep (sb_seq2_0 (B₁ := sbRet 1) eenc
        (sb_seq2_1 (B₀ := sbSeq1 (sbClear (k + 25) rOut) (sbRet 0)) ebm
          (sb_seq1 eclr (sb_ret (1 : Fin 2) sa)))))
      dsimp [sbEvalSOUPOracle, rQuery, rCur, rIdx, rOut, rTail, rArg, rScr, rTbl] at ecomb ⊢
      simpa [q, m] using sb_weaken ecomb h_bd

/-- Closure of `P^A` under complementation. -/
theorem inBM_P_Lang_not {A L : Word → Bool} (h : InBM_P_Lang A L) :
    InBM_P_Lang A (fun x => !L x) := by
  rcases h with ⟨M, hM⟩
  let dec : StackBlock 15 2 :=
    sbSeq3 (sbRunClockedBM M.p_dec M.cd M.kd 3 ⟨12, by omega⟩) (sbRet 0) (sbRet 1) (sbRet 0)
  obtain ⟨Cd, Dd, hBM⟩ := sb_runClockedBM_poly M.p_dec M.cd M.kd 3 ⟨12, by omega⟩ (by simp)
  obtain ⟨p', ct', kt', hp'⟩ := sbCompileDecider 0 dec
      (fun pkt => decide (BinaryMachine.evaluate M.p_dec pkt (bmClock M.cd M.kd pkt) = some false))
      (Cd + 2) (max Dd 1) (fun pkt => by
    let st0 : SBState 15 := fun i => if i.val = 12 then pkt else []
    have ebm := hBM st0 (fun r hr => by dsimp [st0]; simp [show r.val ≠ 12 by omega])
    have h1 : 1 ≤ (pkt.length + 2) ^ max Dd 1 := Nat.one_le_pow _ _ (by omega)
    have hc : Cd * (pkt.length + 2) ^ Dd ≤ Cd * (pkt.length + 2) ^ max Dd 1 :=
      Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hadd : (Cd + 2) * (pkt.length + 2) ^ max Dd 1 =
        Cd * (pkt.length + 2) ^ max Dd 1 + 2 * (pkt.length + 2) ^ max Dd 1 := by ring
    have hst12 : st0 ⟨12, by omega⟩ = pkt := rfl
    rw [hst12] at ebm
    cases hev : BinaryMachine.evaluate M.p_dec pkt (bmClock M.cd M.kd pkt) with
    | none =>
        rw [hev] at ebm
        exact ⟨st0, sb_weaken (sb_seq3_2 ebm (sb_ret 0 st0)) (by rw [hadd]; omega)⟩
    | some b =>
        cases b
        · rw [hev] at ebm
          exact ⟨st0, sb_weaken (sb_seq3_1 ebm (sb_ret 1 st0)) (by rw [hadd]; omega)⟩
        · rw [hev] at ebm
          exact ⟨st0, sb_weaken (sb_seq3_0 ebm (sb_ret 0 st0)) (by rw [hadd]; omega)⟩)
  refine ⟨{ M with p_dec := p', cd := ct', kd := kt' }, fun O hO x => ?_⟩
  have h1 := hM O hO x
  simp only [ClockedOracleMachine.eval, bmOracleEval,
    ClockedOracleMachine.maxQueryLen, ClockedOracleMachine.queryCount] at h1 ⊢
  rw [hp', h1]
  cases L x <;> simp

/-- Wraps a clocked `BinaryMachine.Program` into an oracle-ignoring `ClockedOracleMachine`. -/
theorem clockedProgramToIgnoreOracle (p : BinaryMachine.Program) (ct kt : Nat) :
    ∃ M : ClockedOracleMachine, ∀ O pkt,
      M.eval O pkt = some (decide (BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true)) := by
  let dec' : StackBlock 16 2 :=
    sbSeq2 (sbUnpackPairTotal 16 ⟨12, by omega⟩ ⟨14, by omega⟩ ⟨15, by omega⟩ ⟨13, by omega⟩)
      (sbSeq3 (sbRunClockedBM p ct kt 4 ⟨14, by omega⟩) (sbRet 1) (sbRet 0) (sbRet 0))
      (sbRet 0)
  obtain ⟨Cd, Dd, hBM⟩ := sb_runClockedBM_poly p ct kt 4 ⟨14, by omega⟩ (by simp)
  let fn : Word → Bool := fun pkt =>
    match unpackPairProof pkt with
    | some (a, _) => decide (BinaryMachine.evaluate p a (bmClock ct kt a) = some true)
    | none => false
  obtain ⟨p_dec, cd, kd, hpdec⟩ := sbCompileDecider 1 dec' fn (Cd + 40) (max Dd 1) (fun pkt => by
    let st0 : SBState 16 := fun i => if i.val = 12 then pkt else []
    obtain ⟨s1, eu, hsome, _⟩ := sb_unpackPairTotal (k := 16)
      (pkt := ⟨12, by omega⟩) (rU := ⟨14, by omega⟩) (rV := ⟨15, by omega⟩) (rScr := ⟨13, by omega⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st0 rfl rfl rfl
    have hp12 : st0 ⟨12, by omega⟩ = pkt := rfl
    have h1 : 1 ≤ (pkt.length + 2) ^ max Dd 1 := Nat.one_le_pow _ _ (by omega)
    have hm : pkt.length + 2 ≤ (pkt.length + 2) ^ max Dd 1 := by
      simpa using Nat.pow_le_pow_right (by omega) (le_max_right Dd 1)
    have hadd : (Cd + 40) * (pkt.length + 2) ^ max Dd 1 =
        Cd * (pkt.length + 2) ^ max Dd 1 + 40 * (pkt.length + 2) ^ max Dd 1 := by ring
    cases hup : unpackPairProof pkt with
    | none =>
        rw [hp12, hup] at eu
        have hfn_f : fn pkt = false := by dsimp only [fn]; rw [hup]
        rw [hfn_f]
        exact ⟨s1, sb_weaken (sb_seq2_1 eu (sb_ret 0 s1)) (by rw [hadd]; omega)⟩
    | some pr =>
        rcases pr with ⟨a, b⟩
        have hlen := unpackPairProof_len_le' hup
        rw [hp12, hup] at eu
        have hs1 : s1 = sbUpd (sbUpd (sbUpd st0 ⟨12, by omega⟩ []) ⟨14, by omega⟩ a) ⟨15, by omega⟩ b :=
          hsome a b (by rw [hp12]; exact hup)
        subst hs1
        have h0 : ∀ r : Fin 16, r.val < 12 →
            sbUpd (sbUpd (sbUpd st0 ⟨12, by omega⟩ []) ⟨14, by omega⟩ a) ⟨15, by omega⟩ b r = [] := fun r hr => by
          rw [sbUpd_ne _ (fin_ne_of_val' (by simp; omega) : r ≠ ⟨15, by omega⟩),
            sbUpd_ne _ (fin_ne_of_val' (by simp; omega) : r ≠ ⟨14, by omega⟩),
            sbUpd_ne _ (fin_ne_of_val' (by simp; omega) : r ≠ ⟨12, by omega⟩)]
          dsimp [st0]; simp [show r.val ≠ 12 by omega]
        have ebm := hBM _ h0
        have ha14 : (sbUpd (sbUpd (sbUpd st0 ⟨12, by omega⟩ []) ⟨14, by omega⟩ a)
            ⟨15, by omega⟩ b) ⟨14, by omega⟩ = a := by simp [sbUpd]
        rw [ha14] at ebm
        have hcd : Cd * (a.length + 2) ^ Dd ≤ Cd * (pkt.length + 2) ^ max Dd 1 :=
          Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left (by omega) Dd)
            (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
        have hfn : fn pkt = decide (BinaryMachine.evaluate p a (bmClock ct kt a) = some true) := by
          dsimp only [fn]; rw [hup]
        rw [hfn]
        cases hev : BinaryMachine.evaluate p a (bmClock ct kt a) with
        | none =>
            rw [hev] at ebm
            exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq3_2 ebm (sb_ret 0 _))) (by rw [hadd]; omega)⟩
        | some bv =>
            cases bv
            · rw [hev] at ebm
              exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq3_1 ebm (sb_ret 0 _))) (by rw [hadd]; omega)⟩
            · rw [hev] at ebm
              exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq3_0 ebm (sb_ret 1 _))) (by rw [hadd]; omega)⟩)
  let pF : BinaryMachine.Program := []
  refine ⟨⟨pF, pF, p_dec, 0, 0, 0, 0, 1, 0, cd, kd⟩, fun O pkt => ?_⟩
  change BinaryMachine.evaluate p_dec (pairPacket pkt []) (bmClock cd kd (pairPacket pkt [])) =
    some (decide (BinaryMachine.evaluate p pkt (bmClock ct kt pkt) = some true))
  rw [hpdec]
  simp [fn, pairPacket]

private theorem inBM_OUP_implies_inBM_OUP_Lang_false {L : Word → Bool} (h : InBM_OUP L) :
    InBM_OUP_Lang (fun _ => false) L := by
  rcases h with ⟨p, cw, kw, ct, kt, hspec⟩
  obtain ⟨M, hM⟩ := clockedProgramToIgnoreOracle p ct kt
  refine ⟨fun _ h => by simp at h, M, cw, kw, fun n => ?_⟩
  obtain ⟨w, hw, hwn⟩ := hspec n
  refine ⟨w, hw, fun x hx O _ => ⟨fun hLx => ⟨?_, fun w' hw' hne => ?_⟩, fun hLf w' hw' => ?_⟩⟩
  · rw [hM, (hwn x hx).1 hLx |>.1]; rfl
  · rw [hM, (hwn x hx).1 hLx |>.2 w' hw' hne]; rfl
  · have hLf' : L x = false := by cases hL : L x <;> simp_all
    rw [hM, (hwn x hx).2 hLf' w' hw']; rfl

/-- `OUP^{SOUP} ⊆ OUP` (`TR26-352` Proposition 6.6(2)): any oracle machine with loose `OUP`
acceptance over a `SOUP` oracle `A` collapses to `InBM_OUP`. -/
theorem inBM_OUP_SOUP_subset_OUP {A L : Word → Bool}
    (hA : InBM_SOUP A) (hL : InBM_OUP_Lang A L) : InBM_OUP L := by
  rcases hA with ⟨p_AY, p_AZ, cA, kA, ctA, ktA, hu_ex⟩
  choose u hu using hu_ex
  rcases hL with ⟨_, M, cwM, kwM, hM⟩
  let K_arg := max kwM 1
  let cH := M.cL * (cwM + 4) ^ M.kL
  let kH := K_arg * M.kL
  let rX : Fin 40 := ⟨12, by omega⟩
  let rW : Fin 40 := ⟨13, by omega⟩
  let rTmp : Fin 40 := ⟨14, by omega⟩
  let rScr : Fin 40 := ⟨15, by omega⟩
  let rO1 : Fin 40 := ⟨16, by omega⟩
  let rO2 : Fin 40 := ⟨17, by omega⟩
  let rBa : Fin 40 := ⟨18, by omega⟩
  let rPw : Fin 40 := ⟨19, by omega⟩
  let rS1 : Fin 40 := ⟨20, by omega⟩
  let rS2 : Fin 40 := ⟨21, by omega⟩
  let rTbl24 : Fin 40 := ⟨24, by omega⟩
  let rV : Fin 40 := ⟨36, by omega⟩
  let rTbl : Fin 40 := ⟨37, by omega⟩
  let oracleB := sbEvalSOUPOracle p_AY ctA ktA 15
  let verB : StackBlock 36 2 := sbVerifySOUPTable p_AY p_AZ cA kA ctA ktA cH kH
  let B : StackBlock 40 2 :=
    sbSeq2 (sbUnpackPairTotal 40 rW rV rTbl rTmp)
      (sbSeq2 (sbCheckPolyLen true 40 cwM kwM rX rV rO1 rO2 rBa rPw rS1 rS2)
        (sbSeq1 (sbCopyWord 40 rTbl rW rTmp)
          (sbSeq2 (sbLift (k := 36) (k' := 40) (by omega) verB)
            (sbSeq1 (sbClear 40 rW)
              (sbSeq1 (sbMoveWord 40 rTbl rTbl24 rTmp)
                (sbSeq1 (sbPackPair 40 rX rV rTmp rScr)
                  (sbSeq1 (sbClear 40 rX)
                    (sbSeq1 (sbClear 40 rV)
                      (sbSeq1 (sbMoveWord 40 rTmp rX rScr)
                        (sbSeq2 (sbEvalOracle M 15 oracleB) (sbRet 1) (sbRet 0))))))))
            (sbRet 0)))
        (sbRet 0))
      (sbRet 0)
  obtain ⟨CL, DL, hLen⟩ := sb_checkPolyLen true 40 cwM kwM
    (rX := rX) (rW := rV) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CV, DV, hVer⟩ := sb_verifySOUPTable p_AY p_AZ cA kA ctA ktA cH kH
  obtain ⟨Co, Do, hOr⟩ := sb_evalSOUPOracle p_AY p_AZ cA kA ctA ktA 15
  obtain ⟨CE, DE, hEv⟩ := sb_evalOracle_bounded M 15 oracleB Co Do
  let fn : Word → Word → Bool := fun x w =>
    match unpackPairProof w with
    | some (v, tbl) =>
        decide (v.length ≤ cwM * (x.length + 1) ^ kwM) &&
        checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (cH * (x.length + 1) ^ kH + 1) tbl &&
        decide (M.eval A (pairPacket x v) = some true)
    | none => false
  let D_tot := max DL (max DV DE) + 2
  let C_tot := CL + CV + CE * 2 ^ DE + 100
  have hB : ∀ x w : Word, ∃ st',
      SB B (fun i : Fin 40 => if i.val = 12 then x else if i.val = 13 then w else [])
        (if fn x w then 1 else 0) st' (C_tot * (x.length + w.length + 2) ^ D_tot) := by
    intro x w
    let st0 : SBState 40 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
    set m := x.length + w.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    obtain ⟨s1_raw, eu, hsome, _⟩ := sb_unpackPairTotal (k := 40) (pkt := rW) (rU := rV) (rV := rTbl)
      (rScr := rTmp) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st0 rfl rfl rfl
    cases hup : unpackPairProof w with
    | none =>
        have hw13 : st0 rW = w := rfl
        rw [hw13, hup] at eu
        have hbd : 20 * w.length + 30 + 1 ≤ C_tot * m ^ D_tot := by
          have hmD : m ≤ m ^ D_tot := by
            simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
          have h100 : 100 * m ≤ C_tot * m ^ D_tot := by
            have hc : 100 ≤ C_tot := by dsimp [C_tot]; omega
            exact le_trans (Nat.mul_le_mul_right m hc) (Nat.mul_le_mul_left C_tot hmD)
          dsimp [m] at h100 ⊢; omega
        have hfn_f : fn x w = false := by dsimp only [fn]; rw [hup]
        rw [hfn_f]
        exact ⟨s1_raw, sb_weaken (sb_seq2_1 eu (sb_ret 0 s1_raw)) hbd⟩
    | some pr =>
        rcases pr with ⟨v, tbl⟩
        have hlen_vt := unpackPairProof_len_le' hup
        have hw13 : st0 rW = w := rfl
        rw [hw13, hup] at eu
        let s1 := sbUpd (sbUpd (sbUpd st0 rW []) rV v) rTbl tbl
        have hs1_eq : s1_raw = s1 := hsome v tbl hup
        rw [hs1_eq] at eu
        have hs1_clean : ∀ r : Fin 40, r.val ≠ 12 → r.val ≠ 36 → r.val ≠ 37 → s1 r = [] := fun r h12 h36 h37 => by
          dsimp only [s1, st0]
          rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; exact h37)),
            sbUpd_ne _ (fin_ne_of_val' (by dsimp [rV]; exact h36))]
          by_cases h13 : r = rW
          · subst h13; simp [sbUpd]
          · rw [sbUpd_ne _ h13]; simp [h12, show r.val ≠ 13 from fun hh => h13 (Fin.ext hh)]
        have eL := hLen s1 (hs1_clean _ (by decide) (by decide) (by decide))
          (hs1_clean _ (by decide) (by decide) (by decide))
          (hs1_clean _ (by decide) (by decide) (by decide))
          (hs1_clean _ (by decide) (by decide) (by decide))
          (hs1_clean _ (by decide) (by decide) (by decide))
          (hs1_clean _ (by decide) (by decide) (by decide))
        have hs1_x : s1 rX = x := by simp [s1, st0, rX, rW, rV, rTbl, sbUpd]
        have hs1_v : s1 rV = v := by simp [s1, rV, rTbl, sbUpd]
        rw [hs1_x, hs1_v] at eL
        have hbdL : CL * (x.length + v.length + 2) ^ DL ≤ CL * m ^ D_tot :=
          Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) DL)
            (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)))
        by_cases hvl : v.length ≤ cwM * (x.length + 1) ^ kwM
        · simp only [hvl, decide_true, ↓reduceIte] at eL
          have ecopy := sb_copyWord (src := rTbl) (dst := rW) (scr := rTmp)
            (by decide) (by decide) (by decide) s1 (hs1_clean _ (by decide) (by decide) (by decide))
          let s2 := sbUpd s1 rW tbl
          have hs2_eq : sbUpd s1 rW (s1 rTbl ++ s1 rW) = s2 := by
            have ht : s1 rTbl = tbl := by simp [s1, rTbl]
            have hw : s1 rW = [] := hs1_clean _ (by decide) (by decide) (by decide)
            rw [ht, hw, List.append_nil]
          rw [hs2_eq] at ecopy
          let s2_36 : SBState 36 := fun r => s2 ⟨r.val, by omega⟩
          have eV := hVer s2_36
            (fun r hr => by
              dsimp [s2_36, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rW]; omega))]
              exact hs1_clean _ (by simp; omega) (by simp; omega) (by simp; omega))
            (fun r hr => by
              dsimp [s2_36, s2]
              rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rW]; omega))]
              exact hs1_clean _ (by simp; omega) (by simp; omega) (by simp; omega))
          have eVl := sb_lift_apply (k := 36) (k' := 40) (by omega) eV s2 (fun _ => rfl)
          have hlift_id : (fun i : Fin 40 => if h : i.val < 36 then s2_36 ⟨i.val, h⟩ else s2 i) = s2 := by
            funext i; split_ifs with hi <;> rfl
          rw [hlift_id] at eVl
          have hs2_12 : s2_36 ⟨12, by omega⟩ = x := by
            dsimp [s2_36, s2]; rw [sbUpd_ne _ (by decide)]; exact hs1_x
          have hs2_13 : s2_36 ⟨13, by omega⟩ = tbl := by simp [s2_36, s2, rW]
          rw [hs2_12, hs2_13] at eVl
          have hbdV : CV * (x.length + tbl.length + 2) ^ DV ≤ CV * m ^ D_tot :=
            Nat.mul_le_mul_left CV (le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) DV)
              (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)))
          cases hcf : checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (cH * (x.length + 1) ^ kH + 1) tbl with
          | false =>
              simp only [hcf, Bool.false_eq_true, ↓reduceIte] at eVl
              have hfin : 20 * w.length + 30 + (CL * (x.length + v.length + 2) ^ DL +
                  (7 * (s1 rTbl).length + 5 + (CV * (x.length + tbl.length + 2) ^ DV + 1))) ≤
                  C_tot * m ^ D_tot := by
                have ht1 : (s1 rTbl).length = tbl.length := by simp [s1, rTbl]
                rw [ht1]
                have hmD : m ≤ m ^ D_tot := by
                  simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
                have hCeq : C_tot * m ^ D_tot = CL * m ^ D_tot + CV * m ^ D_tot +
                    CE * 2 ^ DE * m ^ D_tot + 100 * m ^ D_tot := by dsimp [C_tot]; ring
                rw [hCeq]
                have h100 : 20 * w.length + 30 + (7 * tbl.length + 5 + (CV * (x.length + tbl.length + 2) ^ DV + 1)) -
                    CV * (x.length + tbl.length + 2) ^ DV ≤ 100 * m ^ D_tot := by omega
                have h100' : 20 * w.length + 30 + (7 * tbl.length + 5 + 1) ≤ 100 * m ^ D_tot := by
                  have hlin : 20 * w.length + 30 + (7 * tbl.length + 5 + 1) ≤ 100 * m := by dsimp [m]; omega
                  exact le_trans hlin (Nat.mul_le_mul_left 100 hmD)
                have hce0 : 0 ≤ CE * 2 ^ DE * m ^ D_tot := Nat.zero_le _
                linarith only [hbdL, hbdV, h100', hce0]
              have hfn_f : fn x w = false := by
                dsimp only [fn]; rw [hup]; simp [hvl, hcf]
              rw [hfn_f]
              exact ⟨s2, sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL (sb_seq1 ecopy (sb_seq2_1 eVl (sb_ret 0 s2))))) hfin⟩
          | true =>
              simp only [hcf, ↓reduceIte] at eVl
              have eclW := sb_clear rW s2
              let s3 := sbUpd s2 rW []
              have hs1_14 : s1 rTmp = [] := hs1_clean rTmp (by decide) (by decide) (by decide)
              have hs1_15 : s1 rScr = [] := hs1_clean rScr (by decide) (by decide) (by decide)
              have hs1_24 : s1 rTbl24 = [] := hs1_clean rTbl24 (by decide) (by decide) (by decide)
              have emvT := sb_moveWord (src := rTbl) (dst := rTbl24) (scr := rTmp)
                (by decide) (by decide) (by decide) s3
                (by dsimp only [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs1_24)
                (by dsimp only [s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs1_14)
              let s4 := sbUpd (sbUpd s3 rTbl []) rTbl24 (s3 rTbl)
              have epk := sb_packPair (u := rX) (r_v := rV) (out := rTmp) (scr := rScr)
                (by decide) (by decide) (by decide) (by decide) (by decide) s4
                (by dsimp only [s4, s3, s2]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                      sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; exact hs1_15)
              let s5 := sbUpd s4 rTmp (pairProof (s4 rX) (s4 rV) ++ s4 rTmp)
              have eclX := sb_clear rX s5
              let s6 := sbUpd s5 rX []
              have eclV := sb_clear rV s6
              let s7 := sbUpd s6 rV []
              have emvP := sb_moveWord (src := rTmp) (dst := rX) (scr := rScr)
                (by decide) (by decide) (by decide) s7
                (by dsimp only [s7, s6]; rw [sbUpd_ne _ (by decide), sbUpd_self])
                (by dsimp only [s7, s6, s5, s4, s3, s2]
                    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                      sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                      sbUpd_ne _ (by decide)]
                    exact hs1_15)
              let s8 := sbUpd (sbUpd s7 rTmp []) rX (s7 rTmp)
              have hs8_eq : s8 = fun r : Fin 40 =>
                  if r.val = 12 then pairPacket x v else if r.val = 24 then tbl else [] := by
                funext r
                by_cases h12 : r.val = 12
                · have hr : r = rX := Fin.ext h12
                  subst hr
                  dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, st0]
                  rw [sbUpd_self]
                  simp [rTmp, rV, rX, rTbl24, rTbl, rW, pairPacket]
                · by_cases h24 : r.val = 24
                  · have hr : r = rTbl24 := Fin.ext h24
                    subst hr
                    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
                    simp [rTbl24, rTmp, rV, rX, rTbl, rW]
                  · simp only [h12, h24, ↓reduceIte]
                    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, st0]
                    rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rX]; omega))]
                    by_cases h14 : r = rTmp
                    · subst h14; simp [sbUpd]
                    · rw [sbUpd_ne _ h14]
                      by_cases h36 : r = rV
                      · subst h36; simp [sbUpd]
                      · rw [sbUpd_ne _ h36, sbUpd_ne _ (fin_ne_of_val' (by dsimp [rX]; omega)),
                          sbUpd_ne _ h14, sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega))]
                        by_cases h37 : r = rTbl
                        · subst h37; simp [sbUpd]
                        · rw [sbUpd_ne _ h37]
                          by_cases h13 : r = rW
                          · subst h13; simp [sbUpd]
                          · rw [sbUpd_ne _ h13, sbUpd_ne _ h13, sbUpd_ne _ h37, sbUpd_ne _ h36,
                              sbUpd_ne _ h13]
                            simp [show r.val ≠ 12 by exact h12,
                              show r.val ≠ 13 by exact fun hh => h13 (Fin.ext hh)]
              have hor : ∀ (sa : SBState 40),
                  (∀ r : Fin 40, r.val < 12 → sa r = []) →
                  (∀ r : Fin 40, 15 ≤ r.val → r.val < 23 → sa r = []) →
                  (∀ r : Fin 40, 24 ≤ r.val → sa r = s8 r) →
                  (sa ⟨14, by omega⟩).length ≤ M.maxQueryLen (s8 ⟨12, by omega⟩) →
                  (sa ⟨13, by omega⟩).length ≤ M.queryCount (s8 ⟨12, by omega⟩) →
                  (sa ⟨23, by omega⟩).length ≤ M.queryCount (s8 ⟨12, by omega⟩) →
                  sa ⟨12, by omega⟩ = s8 ⟨12, by omega⟩ →
                  SB oracleB sa (if A (sa ⟨14, by omega⟩) then 0 else 1) sa
                    (Co * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + tbl.length + 2) ^ Do) := by
                intro sa h0 hm ht hql _ _ _
                have hq_bd : (sa ⟨14, by omega⟩).length ≤ cH * (x.length + 1) ^ kH := by
                  have hpkt_len : (s8 ⟨12, by omega⟩).length ≤ 2 * x.length + v.length + 1 := by
                    simp [hs8_eq]
                  have hmaxq : M.maxQueryLen (s8 ⟨12, by omega⟩) ≤ cH * (x.length + 1) ^ kH := by
                    simp only [ClockedOracleMachine.maxQueryLen]
                    have h1k : 1 ≤ (x.length + 1) ^ K_arg := Nat.one_le_pow _ _ (by omega)
                    have hxk : x.length + 1 ≤ (x.length + 1) ^ K_arg :=
                      Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
                        (Nat.pow_le_pow_right (Nat.succ_pos _) (show 1 ≤ K_arg by dsimp [K_arg]; omega))
                    have hvk : v.length ≤ cwM * (x.length + 1) ^ K_arg :=
                      le_trans hvl (Nat.mul_le_mul_left cwM (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
                    have harg : (s8 ⟨12, by omega⟩).length + 1 ≤ (cwM + 4) * (x.length + 1) ^ K_arg := by
                      have : (cwM + 4) * (x.length + 1) ^ K_arg =
                          cwM * (x.length + 1) ^ K_arg + 4 * (x.length + 1) ^ K_arg := by ring
                      omega
                    have hp := Nat.pow_le_pow_left harg M.kL
                    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
                    simpa [cH, kH, Nat.mul_assoc] using Nat.mul_le_mul_left M.cL hp
                  exact le_trans hql hmaxq
                have hsa24 : sa ⟨24, by omega⟩ = tbl := by rw [ht ⟨24, by omega⟩ (by simp), hs8_eq]; rfl
                exact hOr A u hu (cH * (x.length + 1) ^ kH) tbl sa hcf h0 hm hsa24 hq_bd
              have ee := hEv A s8 tbl.length
                (fun r hr => by rw [hs8_eq]; simp [show r.val ≠ 12 by omega, show r.val ≠ 24 by omega])
                (fun r hr1 hr2 => by rw [hs8_eq]; simp [show r.val ≠ 12 by omega, show r.val ≠ 24 by omega])
                hor
              have hs8_12 : s8 ⟨12, by omega⟩ = pairPacket x v := by simp [hs8_eq]
              rw [hs8_12] at ee
              have hbdE : CE * ((pairPacket x v).length + tbl.length + 2) ^ DE ≤ CE * 2 ^ DE * m ^ D_tot := by
                have hpl : (pairPacket x v).length + tbl.length + 2 ≤ 2 * m := by
                  rw [pairPacket_length]; dsimp [m]; omega
                have hp := Nat.pow_le_pow_left hpl DE
                rw [Nat.mul_pow] at hp
                have hp2 : m ^ DE ≤ m ^ D_tot := Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)
                have hp3 := Nat.mul_le_mul_left CE (le_trans hp (Nat.mul_le_mul_left _ hp2))
                simpa [Nat.mul_assoc] using hp3
              have hfin : 20 * w.length + 30 + (CL * (x.length + v.length + 2) ^ DL +
                  (7 * (s1 rTbl).length + 5 + (CV * (x.length + tbl.length + 2) ^ DV +
                    (2 * (s2 rW).length + 2 + (6 * (s3 rTbl).length + 4 +
                      (14 * (s4 rX).length + 7 * (s4 rV).length + 20 +
                        (2 * (s5 rX).length + 2 + (2 * (s6 rV).length + 2 +
                          (6 * (s7 rTmp).length + 4 +
                            (CE * ((pairPacket x v).length + tbl.length + 2) ^ DE + 1)))))))))) ≤
                  C_tot * m ^ D_tot := by
                have l1 : (s1 rTbl).length = tbl.length := by simp [s1, rTbl]
                have l2 : (s2 rW).length = tbl.length := by simp [s2, rW]
                have l3 : (s3 rTbl).length = tbl.length := by
                  dsimp only [s3, s2, s1]
                  rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                have l4x : (s4 rX).length = x.length := by
                  dsimp only [s4, s3, s2, s1, st0]
                  rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]
                  rfl
                have l4v : (s4 rV).length = v.length := by
                  dsimp only [s4, s3, s2, s1]
                  rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                    sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
                have l5x : (s5 rX).length = x.length := by dsimp only [s5]; rw [sbUpd_ne _ (by decide), l4x]
                have l6v : (s6 rV).length = v.length := by
                  dsimp only [s6, s5]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), l4v]
                have l7t : (s7 rTmp).length = 2 * x.length + v.length + 1 := by
                  have hs4_14 : s4 rTmp = [] := by
                    dsimp only [s4, s3, s2, s1]
                    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                      sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]
                    exact hs1_14
                  dsimp only [s7, s6, s5]
                  rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self, hs4_14, List.append_nil]
                  simp [pairProof, SATCertificate.unary, l4x, l4v]
                  omega
                rw [l1, l2, l3, l4x, l4v, l5x, l6v, l7t]
                have hmD : m ≤ m ^ D_tot := by
                  simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
                have hCeq : C_tot * m ^ D_tot = CL * m ^ D_tot + CV * m ^ D_tot +
                    CE * 2 ^ DE * m ^ D_tot + 100 * m ^ D_tot := by dsimp [C_tot]; ring
                rw [hCeq]
                have h100 : 20 * w.length + 30 + (7 * tbl.length + 5 + (2 * tbl.length + 2 +
                    (6 * tbl.length + 4 + (14 * x.length + 7 * v.length + 20 +
                      (2 * x.length + 2 + (2 * v.length + 2 + (6 * (2 * x.length + v.length + 1) + 4 + 1))))))) ≤
                    100 * m ^ D_tot := by
                  have hlin : 20 * w.length + 30 + (7 * tbl.length + 5 + (2 * tbl.length + 2 +
                      (6 * tbl.length + 4 + (14 * x.length + 7 * v.length + 20 +
                        (2 * x.length + 2 + (2 * v.length + 2 + (6 * (2 * x.length + v.length + 1) + 4 + 1))))))) ≤
                      100 * m := by dsimp [m]; omega
                  exact le_trans hlin (Nat.mul_le_mul_left 100 hmD)
                linarith only [hbdL, hbdV, hbdE, h100]
              have hcomb_fn : fn x w = decide (M.eval A (pairPacket x v) = some true) := by
                simp [fn, hup, hvl, hcf]
              rw [hcomb_fn]
              cases heval : decide (M.eval A (pairPacket x v) = some true) with
              | false =>
                  rw [heval] at ee
                  have e_p3 := sb_seq1 eclX (sb_seq1 eclV (sb_seq1 emvP
                    (sb_seq2_1 (B₀ := sbRet (1 : Fin 2)) ee (sb_ret (0 : Fin 2) s8))))
                  have e_p2 := sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) eVl
                    (sb_seq1 eclW (sb_seq1 emvT (sb_seq1 epk e_p3)))
                  exact ⟨s8, sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL (sb_seq1 ecopy e_p2))) hfin⟩
              | true =>
                  rw [heval] at ee
                  have e_p3 := sb_seq1 eclX (sb_seq1 eclV (sb_seq1 emvP
                    (sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) ee (sb_ret (1 : Fin 2) s8))))
                  have e_p2 := sb_seq2_0 (B₁ := sbRet (0 : Fin 2)) eVl
                    (sb_seq1 eclW (sb_seq1 emvT (sb_seq1 epk e_p3)))
                  exact ⟨s8, sb_weaken (sb_seq2_0 eu (sb_seq2_0 eL (sb_seq1 ecopy e_p2))) hfin⟩
        · simp only [hvl, decide_false, Bool.false_eq_true, ↓reduceIte] at eL
          have hfin : 20 * w.length + 30 + (CL * (x.length + v.length + 2) ^ DL + 1) ≤
              C_tot * m ^ D_tot := by
            have hmD : m ≤ m ^ D_tot := by
              simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
            have hCeq : C_tot * m ^ D_tot = CL * m ^ D_tot + CV * m ^ D_tot +
                CE * 2 ^ DE * m ^ D_tot + 100 * m ^ D_tot := by dsimp [C_tot]; ring
            rw [hCeq]
            have h100 : 20 * w.length + 31 ≤ 100 * m ^ D_tot := by
              have : 20 * w.length + 31 ≤ 100 * m := by dsimp [m]; omega
              exact le_trans this (Nat.mul_le_mul_left 100 hmD)
            have hcv0 : 0 ≤ CV * m ^ D_tot := Nat.zero_le _
            have hce0 : 0 ≤ CE * 2 ^ DE * m ^ D_tot := Nat.zero_le _
            linarith only [hbdL, h100, hcv0, hce0]
          have hfn_f : fn x w = false := by
            dsimp only [fn]; rw [hup]; simp [hvl]
          rw [hfn_f]
          exact ⟨s1, sb_weaken (sb_seq2_0 eu (sb_seq2_1 eL (sb_ret 0 s1))) hfin⟩
  obtain ⟨p_out, ct_out, kt_out, hp_out⟩ := sbCompilePairDecider 25 B fn C_tot D_tot hB
  let kw_tot := max kwM 1 + max (kH * (kA + 1)) 1
  let cw_tot := 2 * cwM + 2 * ((cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1)) + 2
  refine ⟨p_out, cw_tot, kw_tot, ct_out, kt_out, fun n => ?_⟩
  obtain ⟨vn, hvn_len, hvn_spec⟩ := hM n
  set Hn := cH * (n + 1) ^ kH
  let tbln := encList ((List.range (Hn + 1)).map u)
  let wn := pairPacket vn tbln
  have htbln_len : tbln.length ≤ ((cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1)) * (n + 1) ^ (kH * (kA + 1)) := by
    have hmem : ∀ w ∈ (List.range (Hn + 1)).map u, w.length ≤ cA * (cH + 1) ^ kA * (n + 1) ^ (kH * kA) := by
      intro w hw
      simp only [List.mem_map, List.mem_range] at hw
      rcases hw with ⟨j, hj, rfl⟩
      have hj_le : j + 1 ≤ (cH + 1) * (n + 1) ^ kH := by
        have h1n : 1 ≤ (n + 1) ^ kH := Nat.one_le_pow _ _ (by omega)
        have : (cH + 1) * (n + 1) ^ kH = Hn + (n + 1) ^ kH := by dsimp [Hn]; ring
        omega
      have hp := Nat.pow_le_pow_left hj_le kA
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      exact le_trans (hu j).1 (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left cA hp)
    have hraw := encList_length_le ((List.range (Hn + 1)).map u) _ hmem
    simp only [List.length_map, List.length_range] at hraw
    have hH1 : Hn + 1 ≤ (cH + 1) * (n + 1) ^ kH := by
      have h1n : 1 ≤ (n + 1) ^ kH := Nat.one_le_pow _ _ (by omega)
      have : (cH + 1) * (n + 1) ^ kH = Hn + (n + 1) ^ kH := by dsimp [Hn]; ring
      omega
    have h1n : 1 ≤ (n + 1) ^ (kH * kA) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 * (cA * (cH + 1) ^ kA * (n + 1) ^ (kH * kA)) + 1 ≤
        (2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH * kA) := by
      have hm1 : 2 * (cA * (cH + 1) ^ kA * (n + 1) ^ (kH * kA)) =
          2 * (cA * (cH + 1) ^ kA) * (n + 1) ^ (kH * kA) := by ring
      have hm2 : (2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH * kA) =
          2 * (cA * (cH + 1) ^ kA) * (n + 1) ^ (kH * kA) + (n + 1) ^ (kH * kA) := by ring
      rw [hm1, hm2]; omega
    have hmul := Nat.mul_le_mul hH1 h2
    have hrw : (cH + 1) * (n + 1) ^ kH * ((2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH * kA)) =
        (cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH * (kA + 1)) := by
      have hk : kH + kH * kA = kH * (kA + 1) := by ring
      calc (cH + 1) * (n + 1) ^ kH * ((2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH * kA))
        _ = (cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1) * ((n + 1) ^ kH * (n + 1) ^ (kH * kA)) := by ring
        _ = (cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH + kH * kA) := by rw [← Nat.pow_add]
        _ = (cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1) * (n + 1) ^ (kH * (kA + 1)) := by rw [hk]
    exact le_trans hraw (hrw ▸ hmul)
  have hwn_len : wn.length ≤ cw_tot * (n + 1) ^ kw_tot := by
    dsimp [wn]
    rw [pairPacket_length]
    have h1n : 1 ≤ (n + 1) ^ kw_tot := Nat.one_le_pow _ _ (by omega)
    have hvp : vn.length ≤ cwM * (n + 1) ^ kw_tot :=
      le_trans hvn_len (Nat.mul_le_mul_left cwM (Nat.pow_le_pow_right (by omega) (by dsimp [kw_tot]; omega)))
    have htp : tbln.length ≤ ((cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1)) * (n + 1) ^ kw_tot :=
      le_trans htbln_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [kw_tot]; omega)))
    have hcw : cw_tot * (n + 1) ^ kw_tot = 2 * (cwM * (n + 1) ^ kw_tot) +
        2 * (((cH + 1) * (2 * (cA * (cH + 1) ^ kA) + 1)) * (n + 1) ^ kw_tot) + 2 * (n + 1) ^ kw_tot := by
      dsimp [cw_tot]; ring
    omega
  have hPV : PromiseValid A (fun q => !A q) A := fun q => ⟨id, fun h => by simpa using h⟩
  have hcf_n : checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (Hn + 1) tbln = true :=
    (checkSOUPTableFrom_iff p_AY p_AZ cA kA ctA ktA u hu (Hn + 1) 0 tbln).mpr (by
      dsimp only [tbln]; simp only [Nat.zero_add])
  refine ⟨wn, hwn_len, fun x hx => ?_⟩
  have heval_iff : ∀ w' : Word,
      BinaryMachine.evaluate p_out (pairPacket x w') (bmClock ct_out kt_out (pairPacket x w')) = some true ↔
        (∃ v' : Word, w' = pairPacket v' tbln ∧ v'.length ≤ cwM * (n + 1) ^ kwM ∧
          M.eval A (pairPacket x v') = some true) := by
    intro w'
    rw [hp_out]
    cases hup' : unpackPairProof w' with
    | none =>
        simp only [fn, hup', Option.some.injEq, Bool.false_eq_true, false_iff]
        rintro ⟨v', hw', _, _⟩
        have hcon := congrArg unpackPairProof hw'
        simp [pairPacket, unpackPairProof_pairProof, hup'] at hcon
    | some pr' =>
        rcases pr' with ⟨v', tbl'⟩
        simp only [fn, hup', Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq]
        rw [hx]
        have hcf_iff := checkSOUPTableFrom_iff p_AY p_AZ cA kA ctA ktA u hu (Hn + 1) 0 tbl'
        constructor
        · rintro ⟨⟨hv', hcf'⟩, hmev⟩
          refine ⟨v', ?_, hv', hmev⟩
          have hw'_eq := unpackPairProof_eq_pair' hup'
          have htbl'_eq : tbl' = tbln := by
            have := hcf_iff.mp hcf'
            dsimp only [tbln]; simp only [Nat.zero_add] at this; exact this
          rw [hw'_eq, htbl'_eq]
        · rintro ⟨v'', hw'', hv'', hmev⟩
          have hw'_eq := unpackPairProof_eq_pair' hup'
          rw [hw'_eq] at hw''
          have hinj : pairPacket v' tbl' = pairPacket v'' tbln := hw''
          have hpr_eq : unpackPairProof (pairPacket v' tbl') = unpackPairProof (pairPacket v'' tbln) :=
            congrArg unpackPairProof hinj
          simp only [pairPacket, unpackPairProof_pairProof, Option.some.injEq, Prod.mk.injEq] at hpr_eq
          rcases hpr_eq with ⟨rfl, rfl⟩
          exact ⟨⟨hv'', hcf_n⟩, hmev⟩
  have heval_bool : ∀ w' : Word,
      BinaryMachine.evaluate p_out (pairPacket x w') (bmClock ct_out kt_out (pairPacket x w')) =
        some (fn x w') := hp_out x
  constructor
  · intro hLx
    have hvn := ((hvn_spec x hx A hPV).1 hLx)
    constructor
    · exact (heval_iff wn).mpr ⟨vn, rfl, hvn_len, hvn.1⟩
    · intro w' _ hne
      rw [heval_bool]
      by_contra hnt
      have hfnt : fn x w' = true := by
        cases hfn : fn x w'
        · exfalso; exact hnt (by simp [hfn])
        · rfl
      have htrue : BinaryMachine.evaluate p_out (pairPacket x w')
          (bmClock ct_out kt_out (pairPacket x w')) = some true := by rw [heval_bool, hfnt]
      obtain ⟨v', hw', hv'l, hmev⟩ := (heval_iff w').mp htrue
      by_cases hv_eq : v' = vn
      · subst hv_eq; exact hne hw'
      · rw [hvn.2 v' hv'l hv_eq] at hmev; cases hmev
  · intro hLf w' _
    have hLf' : (!L x) = true := by simp [hLf]
    rw [heval_bool]
    by_contra hnt
    have hfnt : fn x w' = true := by
      cases hfn : fn x w'
      · exfalso; exact hnt (by simp [hfn])
      · rfl
    have htrue : BinaryMachine.evaluate p_out (pairPacket x w')
        (bmClock ct_out kt_out (pairPacket x w')) = some true := by rw [heval_bool, hfnt]
    obtain ⟨v', _, hv'l, hmev⟩ := (heval_iff w').mp htrue
    rw [(hvn_spec x hx A hPV).2 hLf' v' hv'l] at hmev; cases hmev

/-- `P^{SOUP} ⊆ OUP` (`TR26-352` Proposition 6.6(2)). -/
theorem inBM_P_SOUP_subset_OUP {A L : Word → Bool}
    (hA : InBM_SOUP A) (hL : InBM_P_Lang A L) : InBM_OUP L := by
  rcases hA with ⟨p_AY, p_AZ, cA, kA, ctA, ktA, hu_ex⟩
  choose u hu using hu_ex
  rcases hL with ⟨M, hM⟩
  let rX : Fin 36 := ⟨12, by omega⟩
  let rTbl : Fin 36 := ⟨13, by omega⟩
  let rScr : Fin 36 := ⟨14, by omega⟩
  let rTbl24 : Fin 36 := ⟨24, by omega⟩
  let oracleB := sbEvalSOUPOracle p_AY ctA ktA 1
  let verB : StackBlock 36 2 := sbVerifySOUPTable p_AY p_AZ cA kA ctA ktA M.cL M.kL
  let B : StackBlock 36 2 :=
    sbSeq2 verB
      (sbSeq1 (sbMoveWord 36 rTbl rTbl24 rScr)
        (sbSeq2 (sbLift (k := 26) (k' := 36) (by omega) (sbEvalOracle M 1 oracleB))
          (sbRet 1) (sbRet 0)))
      (sbRet 0)
  obtain ⟨CV, DV, hVer⟩ := sb_verifySOUPTable p_AY p_AZ cA kA ctA ktA M.cL M.kL
  obtain ⟨Co, Do, hOr⟩ := sb_evalSOUPOracle p_AY p_AZ cA kA ctA ktA 1
  obtain ⟨CE, DE, hEv⟩ := sb_evalOracle_bounded M 1 oracleB Co Do
  let fn : Word → Word → Bool := fun x tbl =>
    checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (M.cL * (x.length + 1) ^ M.kL + 1) tbl &&
    decide (M.eval A x = some true)
  let D_tot := max DV DE + 1
  let C_tot := CV + CE + 20
  have hB : ∀ x tbl : Word, ∃ st',
      SB B (fun i : Fin 36 => if i.val = 12 then x else if i.val = 13 then tbl else [])
        (if fn x tbl then 1 else 0) st' (C_tot * (x.length + tbl.length + 2) ^ D_tot) := by
    intro x tbl
    let st0 : SBState 36 := fun i => if i.val = 12 then x else if i.val = 13 then tbl else []
    set m := x.length + tbl.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmD : m ≤ m ^ D_tot := by
      simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
    have eV := hVer st0 (fun r hr => by dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
      (fun r hr => by dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
    have hs12 : st0 ⟨12, by omega⟩ = x := rfl
    have hs13 : st0 ⟨13, by omega⟩ = tbl := rfl
    rw [hs12, hs13] at eV
    have hbdV : CV * (x.length + tbl.length + 2) ^ DV ≤ CV * m ^ D_tot :=
      Nat.mul_le_mul_left CV (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega))
    cases hcf : checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (M.cL * (x.length + 1) ^ M.kL + 1) tbl with
    | false =>
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at eV
        have hfin : CV * m ^ DV + 1 ≤ C_tot * m ^ D_tot := by
          have : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm1
          have hC : C_tot * m ^ D_tot = CV * m ^ D_tot + CE * m ^ D_tot + 20 * m ^ D_tot := by
            dsimp [C_tot]; ring
          have hce0 : 0 ≤ CE * m ^ D_tot := Nat.zero_le _
          have hm_eq : m = x.length + tbl.length + 2 := rfl
          rw [← hm_eq] at hbdV
          linarith only [hbdV, this, hC, hce0]
        have hfn_f : fn x tbl = false := by dsimp only [fn]; rw [hcf]; rfl
        rw [hfn_f]
        exact ⟨st0, sb_weaken (sb_seq2_1 eV (sb_ret 0 st0)) hfin⟩
    | true =>
        simp only [hcf, ↓reduceIte] at eV
        have emv := sb_moveWord (src := rTbl) (dst := rTbl24) (scr := rScr)
          (by decide) (by decide) (by decide) st0 rfl rfl
        let s1 := sbUpd (sbUpd st0 rTbl []) rTbl24 tbl
        have hs1_eq : sbUpd (sbUpd st0 rTbl []) rTbl24 (st0 rTbl) = s1 := rfl
        rw [hs1_eq] at emv
        let s1_26 : SBState 26 := fun r => s1 ⟨r.val, by omega⟩
        have hor : ∀ (sa : SBState 26),
            (∀ r : Fin 26, r.val < 12 → sa r = []) →
            (∀ r : Fin 26, 15 ≤ r.val → r.val < 23 → sa r = []) →
            (∀ r : Fin 26, 24 ≤ r.val → sa r = s1_26 r) →
            (sa ⟨14, by omega⟩).length ≤ M.maxQueryLen (s1_26 ⟨12, by omega⟩) →
            (sa ⟨13, by omega⟩).length ≤ M.queryCount (s1_26 ⟨12, by omega⟩) →
            (sa ⟨23, by omega⟩).length ≤ M.queryCount (s1_26 ⟨12, by omega⟩) →
            sa ⟨12, by omega⟩ = s1_26 ⟨12, by omega⟩ →
            SB oracleB sa (if A (sa ⟨14, by omega⟩) then 0 else 1) sa
              (Co * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + tbl.length + 2) ^ Do) := by
          intro sa h0 hm ht hql _ _ _
          have hs1_12 : s1_26 ⟨12, by omega⟩ = x := rfl
          rw [hs1_12] at hql
          have hsa24 : sa ⟨24, by omega⟩ = tbl := by rw [ht ⟨24, by omega⟩ (by simp)]; rfl
          exact hOr A u hu (M.cL * (x.length + 1) ^ M.kL) tbl sa hcf h0 hm hsa24 hql
        have ee := hEv A s1_26 tbl.length
          (fun r hr => by
            dsimp [s1_26, s1, st0]
            rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega)),
              sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
            simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
          (fun r hr1 hr2 => by
            dsimp [s1_26, s1, st0]
            rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega))]
            by_cases h13 : r.val = 13
            · rw [show (⟨r.val, by omega⟩ : Fin 36) = rTbl from Fin.ext (by simp [rTbl, h13]), sbUpd_self]
            · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
              simp [show r.val ≠ 12 by omega, h13])
          hor
        have ee_lift := sb_lift_apply (k := 26) (k' := 36) (by omega) ee s1 (fun _ => rfl)
        have hs1_12 : s1_26 ⟨12, by omega⟩ = x := rfl
        rw [hs1_12] at ee_lift
        have hbdE : CE * (x.length + tbl.length + 2) ^ DE ≤ CE * m ^ D_tot :=
          Nat.mul_le_mul_left CE (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega))
        have hfin : CV * (x.length + tbl.length + 2) ^ DV +
            (6 * (st0 rTbl).length + 4 + (CE * (x.length + tbl.length + 2) ^ DE + 1)) ≤
            C_tot * m ^ D_tot := by
          have hst13 : (st0 rTbl).length = tbl.length := rfl
          rw [hst13]
          have hm_eq : m = x.length + tbl.length + 2 := rfl
          have hC : C_tot * m ^ D_tot = CV * m ^ D_tot + CE * m ^ D_tot + 20 * m ^ D_tot := by
            dsimp [C_tot]; ring
          have h20 : 6 * tbl.length + 4 + 1 ≤ 20 * m ^ D_tot := by
            have : 6 * tbl.length + 5 ≤ 20 * m := by dsimp [m]; omega
            exact le_trans this (Nat.mul_le_mul_left 20 hmD)
          rw [← hm_eq] at hbdV hbdE ⊢
          linarith only [hbdV, hbdE, h20, hC]
        have hfn : fn x tbl = decide (M.eval A x = some true) := by
          dsimp only [fn]; rw [hcf]; rfl
        rw [hfn]
        cases heval : decide (M.eval A x = some true) with
        | false =>
            rw [heval] at ee_lift
            exact ⟨_, sb_weaken (sb_seq2_0 eV (sb_seq1 emv (sb_seq2_1 ee_lift (sb_ret 0 _)))) hfin⟩
        | true =>
            rw [heval] at ee_lift
            exact ⟨_, sb_weaken (sb_seq2_0 eV (sb_seq1 emv (sb_seq2_0 ee_lift (sb_ret 1 _)))) hfin⟩
  obtain ⟨p_out, ct_out, kt_out, hp_out⟩ := sbCompilePairDecider 21 B fn C_tot D_tot hB
  let cw_tot := (M.cL + 1) * (2 * (cA * (M.cL + 1) ^ kA) + 1)
  let kw_tot := M.kL * (kA + 1)
  refine ⟨p_out, cw_tot, kw_tot, ct_out, kt_out, fun n => ?_⟩
  set Hn := M.cL * (n + 1) ^ M.kL
  let tbln := encList ((List.range (Hn + 1)).map u)
  have htbln_len : tbln.length ≤ cw_tot * (n + 1) ^ kw_tot := by
    have hmem : ∀ w ∈ (List.range (Hn + 1)).map u, w.length ≤ cA * (M.cL + 1) ^ kA * (n + 1) ^ (M.kL * kA) := by
      intro w hw
      simp only [List.mem_map, List.mem_range] at hw
      rcases hw with ⟨j, hj, rfl⟩
      have hj_le : j + 1 ≤ (M.cL + 1) * (n + 1) ^ M.kL := by
        have h1n : 1 ≤ (n + 1) ^ M.kL := Nat.one_le_pow _ _ (by omega)
        have : (M.cL + 1) * (n + 1) ^ M.kL = Hn + (n + 1) ^ M.kL := by dsimp [Hn]; ring
        omega
      have hp := Nat.pow_le_pow_left hj_le kA
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      exact le_trans (hu j).1 (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left cA hp)
    have hraw := encList_length_le ((List.range (Hn + 1)).map u) _ hmem
    simp only [List.length_map, List.length_range] at hraw
    have hH1 : Hn + 1 ≤ (M.cL + 1) * (n + 1) ^ M.kL := by
      have h1n : 1 ≤ (n + 1) ^ M.kL := Nat.one_le_pow _ _ (by omega)
      have : (M.cL + 1) * (n + 1) ^ M.kL = Hn + (n + 1) ^ M.kL := by dsimp [Hn]; ring
      omega
    have h1n : 1 ≤ (n + 1) ^ (M.kL * kA) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 * (cA * (M.cL + 1) ^ kA * (n + 1) ^ (M.kL * kA)) + 1 ≤
        (2 * (cA * (M.cL + 1) ^ kA) + 1) * (n + 1) ^ (M.kL * kA) := by
      have hm1 : 2 * (cA * (M.cL + 1) ^ kA * (n + 1) ^ (M.kL * kA)) =
          2 * (cA * (M.cL + 1) ^ kA) * (n + 1) ^ (M.kL * kA) := by ring
      have hm2 : (2 * (cA * (M.cL + 1) ^ kA) + 1) * (n + 1) ^ (M.kL * kA) =
          2 * (cA * (M.cL + 1) ^ kA) * (n + 1) ^ (M.kL * kA) + (n + 1) ^ (M.kL * kA) := by ring
      rw [hm1, hm2]; omega
    have hmul := Nat.mul_le_mul hH1 h2
    have hrw : (M.cL + 1) * (n + 1) ^ M.kL * ((2 * (cA * (M.cL + 1) ^ kA) + 1) * (n + 1) ^ (M.kL * kA)) =
        cw_tot * (n + 1) ^ kw_tot := by
      have hk : M.kL + M.kL * kA = kw_tot := by dsimp [kw_tot]; ring
      calc (M.cL + 1) * (n + 1) ^ M.kL * ((2 * (cA * (M.cL + 1) ^ kA) + 1) * (n + 1) ^ (M.kL * kA))
        _ = cw_tot * ((n + 1) ^ M.kL * (n + 1) ^ (M.kL * kA)) := by dsimp [cw_tot]; ring
        _ = cw_tot * (n + 1) ^ (M.kL + M.kL * kA) := by rw [← Nat.pow_add]
        _ = cw_tot * (n + 1) ^ kw_tot := by rw [hk]
    exact le_trans hraw (hrw ▸ hmul)
  have hPV : PromiseValid A (fun q => !A q) A := fun q => ⟨id, fun h => by simpa using h⟩
  have hcf_n : checkSOUPTableFrom p_AY p_AZ cA kA ctA ktA 0 (Hn + 1) tbln = true :=
    (checkSOUPTableFrom_iff p_AY p_AZ cA kA ctA ktA u hu (Hn + 1) 0 tbln).mpr (by
      dsimp only [tbln]; simp only [Nat.zero_add])
  refine ⟨tbln, htbln_len, fun x hx => ?_⟩
  have hMx := hM A hPV x
  have hev_eq : ∀ tbl', BinaryMachine.evaluate p_out (pairPacket x tbl')
      (bmClock ct_out kt_out (pairPacket x tbl')) = some (fn x tbl') := hp_out x
  constructor
  · intro hLx
    constructor
    · have hfn_true : fn x tbln = true := by
        dsimp only [fn]; rw [hx, hMx, hLx]; simp only [decide_true, Bool.and_true]; exact hcf_n
      rw [hev_eq, hfn_true]
    · intro tbl' _ hne
      rw [hev_eq]
      by_contra hnt
      have hfn : fn x tbl' = true := by
        cases h : fn x tbl'
        · exfalso; exact hnt (by simp [h])
        · rfl
      simp only [fn, hx, Bool.and_eq_true, decide_eq_true_eq] at hfn
      have htbl' := (checkSOUPTableFrom_iff p_AY p_AZ cA kA ctA ktA u hu (Hn + 1) 0 tbl').mp hfn.1
      dsimp only [tbln] at hne; simp only [Nat.zero_add] at htbl'
      exact hne htbl'
  · intro hLf tbl' _
    rw [hev_eq]
    have hm_f : M.eval A x = some false := by rw [hMx, hLf]
    simp [fn, hm_f]

/-- `P^{SOUP} ⊆ SOUP` (`TR26-352` Proposition 6.6(2)): both `L` and `!L` belong to `OUP`, so
`P^{SOUP}` collapses into `SOUP`. -/
theorem inBM_P_SOUP_subset_SOUP {A L : Word → Bool}
    (hA : InBM_SOUP A) (hL : InBM_P_Lang A L) : InBM_SOUP L :=
  (inBM_SOUP_iff_inBM_OUP_and_coOUP L).mpr
    ⟨inBM_P_SOUP_subset_OUP hA hL, inBM_P_SOUP_subset_OUP hA (inBM_P_Lang_not hL)⟩

private theorem false_inBM_SOUP : InBM_SOUP (fun _ => false) := by
  obtain ⟨pF, ctF, ktF, hpF⟩ := sbCompileDecider 0 (sbRet (0 : Fin 2)) (fun _ => false) 1 0
    (fun x => ⟨_, sb_weaken (sb_ret (0 : Fin 2) _) (by simp)⟩)
  exact (inBM_SOUP_iff_inBM_OUP_and_coOUP _).mpr
    ⟨inBM_P_Clocked_implies_inBM_OUP ⟨pF, ctF, ktF, hpF⟩,
     inBM_P_Clocked_implies_inBM_OUP (inBM_P_Clocked_not ⟨pF, ctF, ktF, hpF⟩)⟩

/-- Collapse equivalence `OUP^{SOUP} = OUP` (`TR26-352` Proposition 6.6(2)). -/
theorem inBM_OUP_SOUP_eq_OUP (L : Word → Bool) :
    (∃ A : Word → Bool, InBM_SOUP A ∧ InBM_OUP_Lang A L) ↔ InBM_OUP L := by
  constructor
  · rintro ⟨A, hA, hL⟩
    exact inBM_OUP_SOUP_subset_OUP hA hL
  · intro hL
    exact ⟨fun _ => false, false_inBM_SOUP, inBM_OUP_implies_inBM_OUP_Lang_false hL⟩

/-- `SOUP^{SOUP} ⊆ SOUP` (`TR26-352` Proposition 6.6(2)). -/
theorem inBM_SOUP_SOUP_subset_SOUP {A L : Word → Bool}
    (hA : InBM_SOUP A) (hL : InBM_SOUP_Lang A L) : InBM_SOUP L := by
  rcases hL with ⟨M_Y, M_Z, cw, kw, hspec⟩
  have hY : InBM_OUP_Lang A L := by
    refine ⟨fun _ h => by simp at h, M_Y, cw, kw, fun n => ?_⟩
    obtain ⟨w, hw, hwn⟩ := hspec n
    refine ⟨w, hw, fun x hx O hO => ⟨fun hLx => ⟨(hwn x hx O hO).1 hLx |>.1,
        (hwn x hx O hO).1 hLx |>.2.1⟩, fun hLf w' hw' => ?_⟩⟩
    have hLf' : L x = false := by cases h : L x <;> simp_all
    exact (hwn x hx O hO).2 hLf' |>.2.2 w' hw'
  have hZ : InBM_OUP_Lang A (fun x => !L x) := by
    refine ⟨fun _ h => by simp at h, M_Z, cw, kw, fun n => ?_⟩
    obtain ⟨w, hw, hwn⟩ := hspec n
    refine ⟨w, hw, fun x hx O hO => ⟨fun hLc => ?_, fun hLf w' hw' => ?_⟩⟩
    · have hLf : L x = false := by cases h : L x <;> simp_all
      exact ⟨(hwn x hx O hO).2 hLf |>.1, (hwn x hx O hO).2 hLf |>.2.1⟩
    · have hLx : L x = true := by cases h : L x <;> simp_all
      exact (hwn x hx O hO).1 hLx |>.2.2 w' hw'
  exact (inBM_SOUP_iff_inBM_OUP_and_coOUP L).mpr
    ⟨inBM_OUP_SOUP_subset_OUP hA hY, inBM_OUP_SOUP_subset_OUP hA hZ⟩

/-- Full self-lowness collapse `SOUP^{SOUP} = SOUP` (`TR26-352` Proposition 6.6(2)). -/
theorem inBM_SOUP_SOUP_eq_SOUP (L : Word → Bool) :
    (∃ A : Word → Bool, InBM_SOUP A ∧ InBM_SOUP_Lang A L) ↔ InBM_SOUP L := by
  constructor
  · rintro ⟨A, hA, hL⟩
    exact inBM_SOUP_SOUP_subset_SOUP hA hL
  · intro hL
    rcases hL with ⟨p_Y, p_Z, cw, kw, ct, kt, hS⟩
    obtain ⟨M_Y, hMY⟩ := clockedProgramToIgnoreOracle p_Y ct kt
    obtain ⟨M_Z, hMZ⟩ := clockedProgramToIgnoreOracle p_Z ct kt
    refine ⟨fun _ => false, false_inBM_SOUP, M_Y, M_Z, cw, kw, fun n => ?_⟩
    obtain ⟨w, hw, hwn⟩ := hS n
    refine ⟨w, hw, fun x hx O _ => ⟨fun hLx => ?_, fun hLf => ?_⟩⟩
    · have hs := (hwn x hx).1 hLx
      refine ⟨?_, fun w' hw' hne => ?_, fun w' hw' => ?_⟩
      · rw [hMY, hs.1]; rfl
      · rw [hMY, hs.2.1 w' hw' hne]; rfl
      · rw [hMZ, hs.2.2 w' hw']; rfl
    · have hs := (hwn x hx).2 hLf
      refine ⟨?_, fun w' hw' hne => ?_, fun w' hw' => ?_⟩
      · rw [hMZ, hs.1]; rfl
      · rw [hMZ, hs.2.1 w' hw' hne]; rfl
      · rw [hMY, hs.2.2 w' hw']; rfl

end SOUPLowness


section SharedTallyPackHelpers

/-- Monotonicity of `BinaryMachine.evaluate` with respect to fuel. -/
theorem evaluate_mono' {p : BinaryMachine.Program} {x : Word} {f₁ f₂ : Nat} {b : Bool}
    (hle : f₁ ≤ f₂) (hev : BinaryMachine.evaluate p x f₁ = some b) :
    BinaryMachine.evaluate p x f₂ = some b := by
  obtain ⟨t, ht, final, hex, hh⟩ := (BinaryMachine.evaluate_spec p x f₁ b).mp hev
  exact (BinaryMachine.evaluate_spec p x f₂ b).mpr ⟨t, le_trans ht hle, final, hex, hh⟩

/-- Every bit of `w` is `true` iff `w = List.replicate w.length true`. -/
theorem allTrue_iff_replicate (w : Word) :
    (∀ b ∈ w, b = true) ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp
  | cons b tl ih =>
      cases b with
      | false => simp [List.replicate_succ]
      | true =>
          constructor
          · intro h
            simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
            exact ih.mp (fun c hc => h c (by simp [hc]))
          · intro h c hc
            simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at h
            rcases List.mem_cons.mp hc with rfl | hc'
            · rfl
            · exact ih.mpr h c hc'

/-- Injectively encodes a pair of naturals `(m, c)` as `(m + c)^2 + c`. -/
def pack2 (m c : Nat) : Nat := (m + c) * (m + c) + c

/-- Injectivity of `pack2`. -/
theorem pack2_inj {m₁ c₁ m₂ c₂ : Nat} (h : pack2 m₁ c₁ = pack2 m₂ c₂) :
    m₁ = m₂ ∧ c₁ = c₂ := by
  dsimp [pack2] at h
  have hs : m₁ + c₁ = m₂ + c₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
  have hc : c₁ = c₂ := by nlinarith
  exact ⟨by omega, hc⟩

/-- First projection bound for `pack2`. -/
theorem pack2_le_left (m c : Nat) : m ≤ pack2 m c := by
  dsimp [pack2]; nlinarith

/-- Second projection bound for `pack2`. -/
theorem pack2_le_right (m c : Nat) : c ≤ pack2 m c := by
  dsimp [pack2]; omega

/-- Destructive `StackBlock` test that every bit in `rIn` is `true`, using `rFlag` (`[]` before/after). -/
def sbAllTrueDestr (k : Nat) (rIn rFlag : Fin k) : StackBlock k 2 :=
  let loopBody : StackBlock k 2 :=
    sbIfPop rIn
      (sbRet 0)
      (sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0)))
      (sbRet 1)
  sbSeq1 (.loop loopBody) (sbIfPop rFlag (sbRet 0) (sbRet 1) (sbRet 1))

/-- `SB` specification for `sbAllTrueDestr`. -/
theorem sb_allTrueDestr {k : Nat} {rIn rFlag : Fin k} (hne : rIn ≠ rFlag)
    (st : SBState k) (hrf : st rFlag = []) :
    SB (sbAllTrueDestr k rIn rFlag) st
      (if decide (st rIn = List.replicate (st rIn).length true) then 0 else 1)
      (sbUpd st rIn []) (3 * (st rIn).length + 5) := by
  let loopBody : StackBlock k 2 :=
    sbIfPop rIn
      (sbRet 0)
      (sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0)))
      (sbRet 1)
  have hloop : ∀ (w : Word) (sa : SBState k), sa rIn = w → sa rFlag = [] →
      SB (.loop loopBody) sa 0
        (sbUpd (sbUpd sa rIn []) rFlag (if decide (w = List.replicate w.length true) then [] else [true]))
        (3 * w.length + 3) := by
    intro w
    induction w with
    | nil =>
        intro sa hr1 hrf1
        have hst : sbUpd (sbUpd sa rIn []) rFlag [] = sa := by
          funext r
          by_cases h1 : r = rFlag; · subst h1; simp [sbUpd, hrf1]
          by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1, hr1]
          simp [sbUpd, h1, h2]
        simp only [List.length_nil, List.replicate_zero, decide_true, ↓reduceIte]
        rw [hst]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty
          (Bf := sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0)))
          (Bt := sbRet 1) hr1 (sb_ret (0 : Fin 2) sa))) (by omega)
    | cons b tl ih =>
        intro sa hr1 hrf1
        cases b with
        | false =>
            have hc := sb_clear rIn (sbUpd sa rIn tl)
            have hp := sb_push rFlag true (sbUpd (sbUpd sa rIn tl) rIn [])
            have hr := sb_ret (0 : Fin 2)
              (sbUpd (sbUpd (sbUpd sa rIn tl) rIn []) rFlag
                (true :: sbUpd (sbUpd sa rIn tl) rIn [] rFlag))
            have hbody := sb_ifPop_false (B0 := sbRet 0) (Bt := sbRet 1) hr1
              (sb_seq1 hc (sb_seq1 hp hr))
            have hst : sbUpd (sbUpd (sbUpd sa rIn tl) rIn []) rFlag
                (true :: sbUpd (sbUpd sa rIn tl) rIn [] rFlag) =
                sbUpd (sbUpd sa rIn []) rFlag [true] := by
              funext r
              by_cases h1 : r = rFlag; · subst h1; simp [sbUpd, hne.symm, hrf1]
              by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1]
              simp [sbUpd, h1, h2]
            have hne_rep : false :: tl ≠ List.replicate (false :: tl).length true := by
              intro h; simp [List.replicate_succ] at h
            simp only [hne_rep, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hst] at hbody
            have hstep := sb_loop_exit hbody
            have hlen : (sbUpd sa rIn tl rIn).length = tl.length := by simp [sbUpd]
            rw [hlen] at hstep
            exact sb_weaken hstep (by simp; omega)
        | true =>
            have hs := ih (sbUpd sa rIn tl) (by simp [sbUpd]) (by simp [sbUpd, hne.symm, hrf1])
            have hbody := sb_ifPop_true (B0 := sbRet 0)
              (Bf := sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0))) hr1
              (sb_ret (1 : Fin 2) (sbUpd sa rIn tl))
            have hstep := sb_loop_step hbody hs
            have hst : sbUpd (sbUpd (sbUpd sa rIn tl) rIn []) rFlag
                (if decide (tl = List.replicate tl.length true) then [] else [true]) =
                sbUpd (sbUpd sa rIn []) rFlag
                  (if decide (true :: tl = List.replicate (true :: tl).length true) then [] else [true]) := by
              have heq : (decide (tl = List.replicate tl.length true)) =
                  (decide (true :: tl = List.replicate (true :: tl).length true)) := by
                simp [List.replicate_succ]
              rw [heq]
              funext r
              by_cases h1 : r = rFlag; · subst h1; simp [sbUpd]
              by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1]
              simp [sbUpd, h1, h2]
            rw [hst] at hstep
            exact sb_weaken hstep (by simp; omega)
  have hl := hloop (st rIn) st rfl hrf
  by_cases hrep : st rIn = List.replicate (st rIn).length true
  · have hdec : decide (st rIn = List.replicate (st rIn).length true) = true := decide_eq_true hrep
    rw [hdec] at hl ⊢
    simp only [↓reduceIte] at hl ⊢
    have hfl : sbUpd (sbUpd st rIn []) rFlag [] rFlag = [] := by simp [sbUpd]
    have hfin := sb_seq1 hl (sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1) hfl (sb_ret (0 : Fin 2) _))
    have hst : sbUpd (sbUpd st rIn []) rFlag [] = sbUpd st rIn [] := by
      funext r
      by_cases h1 : r = rFlag; · subst h1; simp [sbUpd, hne.symm, hrf]
      by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1]
      simp [sbUpd, h1, h2]
    rw [hst] at hfin
    exact sb_weaken hfin (by omega)
  · have hdec : decide (st rIn = List.replicate (st rIn).length true) = false := decide_eq_false hrep
    rw [hdec] at hl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
    have hfl : sbUpd (sbUpd st rIn []) rFlag [true] rFlag = [true] := by simp [sbUpd]
    have hfin := sb_seq1 hl (sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 1) hfl (sb_ret (1 : Fin 2) _))
    have hst : sbUpd (sbUpd (sbUpd st rIn []) rFlag [true]) rFlag [] = sbUpd st rIn [] := by
      funext r
      by_cases h1 : r = rFlag
      · subst h1; rw [sbUpd_self, sbUpd_ne _ hne.symm, hrf]
      · rw [sbUpd_ne _ h1, sbUpd_ne _ h1]
    rw [hst] at hfin
    exact sb_weaken hfin (by omega)

/-- Lookup update equivalence for `sbUpd` on register indices. -/
theorem sbUpd_eq_ite {k : Nat} (st : SBState k) (a b : Fin k) (w : Word) :
    sbUpd st a w b = if b.val = a.val then w else st b := by
  simp [sbUpd, Fin.ext_iff]

/-- Converts a clocked `pairPacket (1^n) w` verifier for a tally language `T` (accepting bounded
witnesses `|w| ≤ cw * (n + 1)^kw`) into an exact-width concatenated `SATCertificate.InNP T` witness. -/
theorem inNP_tally_of_pairVerifier {T : Word → Bool}
    (hTally : InBM_Tally T) (p : BinaryMachine.Program) (cw kw ct kt : Nat)
    (hT : ∀ n : Nat, T (List.replicate n true) = true ↔
      ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
        BinaryMachine.evaluate p (pairPacket (List.replicate n true) w)
          (bmClock ct kt (pairPacket (List.replicate n true) w)) = some true) :
    SATCertificate.InNP T := by
  let cwPad := 2 * cw + 4
  let kwPad := max kw 1
  let rU : Fin 30 := ⟨12, by omega⟩
  let rX : Fin 30 := ⟨13, by omega⟩
  let rPkt : Fin 30 := ⟨14, by omega⟩
  let rScr : Fin 30 := ⟨15, by omega⟩
  let rFlag : Fin 30 := ⟨16, by omega⟩
  let rXCopy : Fin 30 := ⟨17, by omega⟩
  let rRest : Fin 30 := ⟨18, by omega⟩
  let rO1 : Fin 30 := ⟨19, by omega⟩
  let rO2 : Fin 30 := ⟨20, by omega⟩
  let rBa : Fin 30 := ⟨21, by omega⟩
  let rPw : Fin 30 := ⟨22, by omega⟩
  let rS1 : Fin 30 := ⟨23, by omega⟩
  let rS2 : Fin 30 := ⟨24, by omega⟩
  let rW : Fin 30 := ⟨25, by omega⟩
  let rPad : Fin 30 := ⟨26, by omega⟩
  let rArg : Fin 30 := ⟨27, by omega⟩
  let B : StackBlock 30 2 :=
    sbSeq2 (sbUnpackPairTotal 30 rU rX rPkt rScr)
      (sbSeq1 (sbCopyWord 30 rX rXCopy rScr)
        (sbSeq2 (sbAllTrueDestr 30 rXCopy rFlag)
          (sbSeq1 (sbCopyWord 30 rX rRest rScr)
            (sbSeq1 (sbCopyWord 30 rPkt rRest rScr)
              (sbSeq1 (.push rRest true)
                (sbSeq2 (sbCheckPolyLen false 30 cwPad kwPad rX rRest rO1 rO2 rBa rPw rS1 rS2)
                  (sbSeq2 (sbUnpackPairTotal 30 rPkt rW rPad rScr)
                    (sbSeq2 (sbCheckPolyLen true 30 cw kw rX rW rO1 rO2 rBa rPw rS1 rS2)
                      (sbSeq2 (sbCallPairBM p ct kt 18 rX rW rArg rScr) (sbRet 1) (sbRet 0))
                      (sbRet 0))
                    (sbRet 0))
                  (sbRet 0)))))
          (sbRet 0)))
      (sbRet 0)
  obtain ⟨CL1, DL1, hL1⟩ := sb_checkPolyLen false 30 cwPad kwPad
    (rX := rX) (rW := rRest) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CL2, DL2, hL2⟩ := sb_checkPolyLen true 30 cw kw
    (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CB, DB, hBM⟩ := sb_callPairBM p ct kt 18
    (rA := rX) (rB := rW) (rArg := rArg) (rScr := rScr) (by simp [rArg]) (by decide)
  let fn : Word → Bool := fun u =>
    match unpackPairProof u with
    | some (x, pkt) =>
        decide (x = List.replicate x.length true) &&
        decide (x.length + pkt.length + 1 = cwPad * (x.length + 1) ^ kwPad) &&
        match unpackPairProof pkt with
        | some (w, _) =>
            decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
            decide (BinaryMachine.evaluate p (pairPacket x w)
              (bmClock ct kt (pairPacket x w)) = some true)
        | none => false
    | none => false
  let D_tot := max DL1 (max DL2 DB) + 1
  let C_tot := CL1 + CL2 + CB + 100
  obtain ⟨p_out, co, ko, hp_out⟩ := sbCompileDecider 15 B fn C_tot D_tot (fun u => by
    let st0 : SBState 30 := fun i => if i.val = 12 then u else []
    set m := u.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmD : m ≤ m ^ D_tot := by
      simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
    have hCeq : C_tot * m ^ D_tot = CL1 * m ^ D_tot + CL2 * m ^ D_tot + CB * m ^ D_tot + 100 * m ^ D_tot := by
      dsimp [C_tot]; ring
    obtain ⟨s1_raw, eu1, hs1_some, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rU)
      (rU := rX) (rV := rPkt) (rScr := rScr)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st0 rfl rfl rfl
    have hst0_u : st0 rU = u := rfl
    rw [hst0_u] at eu1
    cases hup1 : unpackPairProof u with
    | none =>
        rw [hup1] at eu1
        simp only [fn, hup1, Bool.false_eq_true, ↓reduceIte]
        have hbd : 20 * u.length + 30 + 1 ≤ C_tot * (u.length + 2) ^ D_tot := by
          change _ ≤ C_tot * m ^ D_tot
          rw [hCeq]
          have h100 : 20 * u.length + 30 + 1 ≤ 100 * m ^ D_tot :=
            le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 100 hmD)
          omega
        exact ⟨s1_raw, sb_weaken (sb_seq2_1 eu1 (sb_ret (0 : Fin 2) s1_raw)) hbd⟩
    | some pr1 =>
        rcases pr1 with ⟨x, pkt⟩
        have hu_eq1 := unpackPairProof_eq_pair' hup1
        have hlen1 : u.length = 2 * x.length + pkt.length + 1 := by rw [hu_eq1, pairPacket_length]
        rw [hup1] at eu1
        let s1 := sbUpd (sbUpd (sbUpd st0 rU []) rX x) rPkt pkt
        rw [hs1_some x pkt hup1] at eu1
        have ec := sb_copyWord (k := 30) (src := rX) (dst := rXCopy) (scr := rScr)
          (by decide) (by decide) (by decide) s1
          (by dsimp only [s1, rU, rX, rPkt, rScr]; simp [st0])
        let s2 := sbUpd s1 rXCopy x
        have hs2_eq : sbUpd s1 rXCopy (s1 rX ++ s1 rXCopy) = s2 := by
          dsimp only [s2, s1, rU, rX, rPkt, rXCopy]; simp [st0]
        rw [hs2_eq] at ec
        have eat := sb_allTrueDestr (k := 30) (rIn := rXCopy) (rFlag := rFlag) (by decide) s2
          (by dsimp only [s2, s1, rU, rX, rPkt, rXCopy, rFlag]; simp [st0])
        have hs2_xc : s2 rXCopy = x := by simp [s2]
        rw [hs2_xc] at eat
        let s3 := sbUpd s2 rXCopy []
        change SB (sbAllTrueDestr 30 rXCopy rFlag) s2 _ s3 _ at eat
        by_cases hx_all : x = List.replicate x.length true
        · have hx_dec : decide (x = List.replicate x.length true) = true := decide_eq_true hx_all
          rw [hx_dec] at eat
          have er1 := sb_copyWord (k := 30) (src := rX) (dst := rRest) (scr := rScr)
            (by decide) (by decide) (by decide) s3
            (by dsimp only [s3, s2, s1, rU, rX, rPkt, rXCopy, rScr]; simp [st0])
          let s4 := sbUpd s3 rRest x
          have hs4_eq : sbUpd s3 rRest (s3 rX ++ s3 rRest) = s4 := by
            dsimp only [s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest]; simp [st0]
          rw [hs4_eq] at er1
          have er2 := sb_copyWord (k := 30) (src := rPkt) (dst := rRest) (scr := rScr)
            (by decide) (by decide) (by decide) s4
            (by dsimp only [s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rScr]; simp [st0])
          let s5 := sbUpd s4 rRest (pkt ++ x)
          have hs5_eq : sbUpd s4 rRest (s4 rPkt ++ s4 rRest) = s5 := by
            dsimp only [s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest]; simp
          rw [hs5_eq] at er2
          have ep := sb_push rRest true s5
          let s6 := sbUpd s5 rRest (true :: (pkt ++ x))
          have hs6_eq : sbUpd s5 rRest (true :: s5 rRest) = s6 := by simp [s6, s5]
          rw [hs6_eq] at ep
          have eL1 := hL1 s6
            (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rO1]; simp [st0])
            (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rO2]; simp [st0])
            (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rBa]; simp [st0])
            (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rPw]; simp [st0])
            (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rS1]; simp [st0])
            (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rS2]; simp [st0])
          have hs6_x : s6 rX = x := by
            dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest]; simp
          have hs6_r : (s6 rRest).length = x.length + pkt.length + 1 := by
            dsimp only [s6, rRest]; simp; omega
          simp only [Bool.false_eq_true, ↓reduceIte] at eL1
          rw [hs6_x, hs6_r] at eL1
          have hbd1 : CL1 * (x.length + (x.length + pkt.length + 1) + 2) ^ DL1 ≤ CL1 * m ^ D_tot := by
            have hl : x.length + (x.length + pkt.length + 1) + 2 ≤ m := by dsimp [m]; omega
            exact Nat.mul_le_mul_left CL1 (le_trans (Nat.pow_le_pow_left hl DL1)
              (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)))
          by_cases hlen_eq : x.length + pkt.length + 1 = cwPad * (x.length + 1) ^ kwPad
          · have hdec_eq : decide (x.length + pkt.length + 1 = cwPad * (x.length + 1) ^ kwPad) = true :=
              decide_eq_true hlen_eq
            rw [hdec_eq] at eL1
            obtain ⟨s7_raw, eu2, hs7_some, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rPkt)
              (rU := rW) (rV := rPad) (rScr := rScr)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s6
              (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW]; simp [st0])
              (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rPad]; simp [st0])
              (by dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rScr]; simp [st0])
            have hs6_pkt : s6 rPkt = pkt := by
              dsimp only [s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest]; simp
            rw [hs6_pkt] at eu2
            cases hup2 : unpackPairProof pkt with
            | none =>
                rw [hup2] at eu2
                simp only [fn, hup1, hup2, hx_dec, hlen_eq, decide_true, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte]
                have hbd : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                    (7 * x.length + 5 + (7 * pkt.length + 5 + (1 +
                      (CL1 * (x.length + (x.length + pkt.length + 1) + 2) ^ DL1 +
                        (20 * pkt.length + 30 + 1))))))) ≤ C_tot * (u.length + 2) ^ D_tot := by
                  change _ ≤ C_tot * m ^ D_tot
                  rw [hCeq]
                  have h100 : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                      (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + (20 * pkt.length + 30 + 1)))))) ≤
                      100 * m ^ D_tot := by
                    have hl : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                        (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + (20 * pkt.length + 30 + 1)))))) ≤
                        100 * m := by dsimp [m]; omega
                    exact le_trans hl (Nat.mul_le_mul_left 100 hmD)
                  calc _ ≤ CL1 * m ^ D_tot + 100 * m ^ D_tot := by omega
                    _ ≤ _ := by omega
                exact ⟨s7_raw, sb_weaken (sb_seq2_0 eu1 (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 er1
                  (sb_seq1 er2 (sb_seq1 ep (sb_seq2_0 eL1 (sb_seq2_1 eu2
                    (sb_ret (0 : Fin 2) s7_raw))))))))) hbd⟩
            | some pr2 =>
                rcases pr2 with ⟨w, pad⟩
                have hlen2 := unpackPairProof_len_le' hup2
                rw [hup2] at eu2
                let s7 := sbUpd (sbUpd (sbUpd s6 rPkt []) rW w) rPad pad
                rw [hs7_some w pad hup2] at eu2
                have eL2 := hL2 s7
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rO1]
                      simp [st0])
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rO2]
                      simp [st0])
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rBa]
                      simp [st0])
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rPw]
                      simp [st0])
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rS1]
                      simp [st0])
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rS2]
                      simp [st0])
                have hs7_x : s7 rX = x := by
                  dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad]; simp
                have hs7_w : s7 rW = w := by
                  dsimp only [s7, rPkt, rW, rPad]; simp
                simp only [↓reduceIte] at eL2
                rw [hs7_x, hs7_w] at eL2
                have hbd2 : CL2 * (x.length + w.length + 2) ^ DL2 ≤ CL2 * m ^ D_tot := by
                  have hl : x.length + w.length + 2 ≤ m := by dsimp [m]; omega
                  exact Nat.mul_le_mul_left CL2 (le_trans (Nat.pow_le_pow_left hl DL2)
                    (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)))
                by_cases hwl : w.length ≤ cw * (x.length + 1) ^ kw
                · have hdec_wl : decide (w.length ≤ cw * (x.length + 1) ^ kw) = true := decide_eq_true hwl
                  rw [hdec_wl] at eL2
                  have ebm := hBM s7 (fun r hr => by
                    dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad]
                    simp only [sbUpd_eq_ite]
                    have hr12 : r.val ≠ 12 := by omega
                    have hr13 : r.val ≠ 13 := by omega
                    have hr14 : r.val ≠ 14 := by omega
                    have hr17 : r.val ≠ 17 := by omega
                    have hr18 : r.val ≠ 18 := by omega
                    have hr25 : r.val ≠ 25 := by omega
                    have hr26 : r.val ≠ 26 := by omega
                    simp [hr12, hr13, hr14, hr17, hr18, hr25, hr26, st0])
                    (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rArg]
                        simp [st0])
                    (by dsimp only [s7, s6, s5, s4, s3, s2, s1, rU, rX, rPkt, rXCopy, rRest, rW, rPad, rScr]
                        simp [st0])
                  rw [hs7_x, hs7_w] at ebm
                  have hbdB : CB * (x.length + w.length + 2) ^ DB ≤ CB * m ^ D_tot := by
                    have hl : x.length + w.length + 2 ≤ m := by dsimp [m]; omega
                    exact Nat.mul_le_mul_left CB (le_trans (Nat.pow_le_pow_left hl DB)
                      (Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)))
                  have hbd : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                      (7 * x.length + 5 + (7 * pkt.length + 5 + (1 +
                        (CL1 * (x.length + (x.length + pkt.length + 1) + 2) ^ DL1 +
                          (20 * pkt.length + 30 + (CL2 * (x.length + w.length + 2) ^ DL2 +
                            (CB * (x.length + w.length + 2) ^ DB + 1))))))))) ≤ C_tot * (u.length + 2) ^ D_tot := by
                    change _ ≤ C_tot * m ^ D_tot
                    rw [hCeq]
                    have h100 : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                        (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + (20 * pkt.length + 30 + 1)))))) ≤
                        100 * m ^ D_tot := by
                      have hl : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                          (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + (20 * pkt.length + 30 + 1)))))) ≤
                          100 * m := by dsimp [m]; omega
                      exact le_trans hl (Nat.mul_le_mul_left 100 hmD)
                    linarith only [hbd1, hbd2, hbdB, h100]
                  have hfn_eq : fn u = decide (BinaryMachine.evaluate p (pairPacket x w)
                      (bmClock ct kt (pairPacket x w)) = some true) := by
                    simp [fn, hup1, hup2, hx_dec, hdec_eq, hdec_wl]
                  rw [hfn_eq]
                  by_cases hev_b : BinaryMachine.evaluate p (pairPacket x w)
                      (bmClock ct kt (pairPacket x w)) = some true
                  · simp only [hev_b, decide_true, ↓reduceIte] at ebm ⊢
                    exact ⟨s7, sb_weaken (sb_seq2_0 eu1 (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 er1
                      (sb_seq1 er2 (sb_seq1 ep (sb_seq2_0 eL1 (sb_seq2_0 eu2 (sb_seq2_0 eL2
                        (sb_seq2_0 ebm (sb_ret (1 : Fin 2) s7))))))))))) hbd⟩
                  · simp only [hev_b, decide_false, Bool.false_eq_true, ↓reduceIte] at ebm ⊢
                    exact ⟨s7, sb_weaken (sb_seq2_0 eu1 (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 er1
                      (sb_seq1 er2 (sb_seq1 ep (sb_seq2_0 eL1 (sb_seq2_0 eu2 (sb_seq2_0 eL2
                        (sb_seq2_1 ebm (sb_ret (0 : Fin 2) s7))))))))))) hbd⟩
                · have hdec_wl : decide (w.length ≤ cw * (x.length + 1) ^ kw) = false := decide_eq_false hwl
                  rw [hdec_wl] at eL2
                  have hfn_f : fn u = false := by simp [fn, hup1, hup2, hdec_wl]
                  rw [hfn_f]
                  have hbd : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                      (7 * x.length + 5 + (7 * pkt.length + 5 + (1 +
                        (CL1 * (x.length + (x.length + pkt.length + 1) + 2) ^ DL1 +
                          (20 * pkt.length + 30 + (CL2 * (x.length + w.length + 2) ^ DL2 + 1)))))))) ≤
                      C_tot * (u.length + 2) ^ D_tot := by
                    change _ ≤ C_tot * m ^ D_tot
                    rw [hCeq]
                    have h100 : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                        (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + (20 * pkt.length + 30 + 1)))))) ≤
                        100 * m ^ D_tot := by
                      have hl : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                          (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + (20 * pkt.length + 30 + 1)))))) ≤
                          100 * m := by dsimp [m]; omega
                      exact le_trans hl (Nat.mul_le_mul_left 100 hmD)
                    omega
                  exact ⟨s7, sb_weaken (sb_seq2_0 eu1 (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 er1
                    (sb_seq1 er2 (sb_seq1 ep (sb_seq2_0 eL1 (sb_seq2_0 eu2 (sb_seq2_1 eL2
                      (sb_ret (0 : Fin 2) s7)))))))))) hbd⟩
          · have hdec_eq : decide (x.length + pkt.length + 1 = cwPad * (x.length + 1) ^ kwPad) = false :=
              decide_eq_false hlen_eq
            rw [hdec_eq] at eL1
            have hfn_f : fn u = false := by simp [fn, hup1, hdec_eq]
            rw [hfn_f]
            have hbd : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                (7 * x.length + 5 + (7 * pkt.length + 5 + (1 +
                  (CL1 * (x.length + (x.length + pkt.length + 1) + 2) ^ DL1 + 1)))))) ≤
                C_tot * (u.length + 2) ^ D_tot := by
              change _ ≤ C_tot * m ^ D_tot
              rw [hCeq]
              have h100 : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                  (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + 1))))) ≤ 100 * m ^ D_tot := by
                have hl : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 +
                    (7 * x.length + 5 + (7 * pkt.length + 5 + (1 + 1))))) ≤ 100 * m := by
                  dsimp [m]; omega
                exact le_trans hl (Nat.mul_le_mul_left 100 hmD)
              omega
            exact ⟨s6, sb_weaken (sb_seq2_0 eu1 (sb_seq1 ec (sb_seq2_0 eat (sb_seq1 er1
              (sb_seq1 er2 (sb_seq1 ep (sb_seq2_1 eL1 (sb_ret (0 : Fin 2) s6)))))))) hbd⟩
        · have hx_dec : decide (x = List.replicate x.length true) = false := decide_eq_false hx_all
          rw [hx_dec] at eat
          have hfn_f : fn u = false := by simp [fn, hup1, hx_dec]
          rw [hfn_f]
          have hbd : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 + 1)) ≤
              C_tot * (u.length + 2) ^ D_tot := by
            change _ ≤ C_tot * m ^ D_tot
            rw [hCeq]
            have h100 : 20 * u.length + 30 + (7 * x.length + 5 + (3 * x.length + 5 + 1)) ≤
                100 * m ^ D_tot :=
              le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 100 hmD)
            omega
          exact ⟨s3, sb_weaken (sb_seq2_0 eu1 (sb_seq1 ec (sb_seq2_1 eat (sb_ret (0 : Fin 2) s3)))) hbd⟩)
  let ctOut := co * (cwPad + 3) ^ ko + 1
  let ktOut := kwPad * ko
  refine ⟨p_out, cwPad, kwPad, ctOut, ktOut, fun z => ⟨fun hTz => ?_, fun hEx => ?_⟩⟩
  · obtain ⟨n, rfl⟩ := hTally z hTz
    obtain ⟨w, hw, hev⟩ := (hT n).mp hTz
    have hpow : (n + 1) ^ kw ≤ (n + 1) ^ kwPad := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h1pow : 1 ≤ (n + 1) ^ kwPad := Nat.one_le_pow _ _ (by omega)
    have hnpow : n + 1 ≤ (n + 1) ^ kwPad := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ n + 1 by omega) (show 1 ≤ kwPad by dsimp [kwPad]; omega)
    have hw_bd : n + 2 * w.length + 2 ≤ cwPad * (n + 1) ^ kwPad := by
      have h1 : n + 2 ≤ 2 * (n + 1) ^ kwPad := by omega
      have h2 : 2 * w.length ≤ 2 * cw * (n + 1) ^ kwPad := by
        have := Nat.mul_le_mul_left 2 (le_trans hw (Nat.mul_le_mul_left cw hpow))
        simpa [Nat.mul_assoc] using this
      have h3 : (2 * cw + 2) * (n + 1) ^ kwPad = 2 * cw * (n + 1) ^ kwPad + 2 * (n + 1) ^ kwPad := by ring
      have h4 : cwPad * (n + 1) ^ kwPad = (2 * cw + 4) * (n + 1) ^ kwPad := rfl
      have h5 : (2 * cw + 2) * (n + 1) ^ kwPad ≤ (2 * cw + 4) * (n + 1) ^ kwPad :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    let pad := List.replicate (cwPad * (n + 1) ^ kwPad - (n + 2 * w.length + 2)) false
    let wPad := [false] ++ List.replicate n true ++ pairPacket w pad
    have hwPad_len : wPad.length = cwPad * ((List.replicate n true).length + 1) ^ kwPad := by
      simp only [wPad, pad, pairPacket, pairProof_length, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      omega
    refine ⟨wPad, by simpa [Nat.succ_eq_add_one] using hwPad_len, ?_⟩
    have hu_eq : List.replicate n true ++ wPad = pairPacket (List.replicate n true) (pairPacket w pad) := by
      simp only [wPad, pairPacket, pairProof, SATCertificate.unary, List.length_replicate,
        List.append_assoc]
    have hclk : bmClock co ko (List.replicate n true ++ wPad) ≤ ctOut * (n + 1) ^ ktOut := by
      simp only [bmClock, List.length_append, hwPad_len, List.length_replicate]
      have hlen : n + cwPad * (n + 1) ^ kwPad + 2 ≤ (cwPad + 3) * (n + 1) ^ kwPad := by
        have : (cwPad + 3) * (n + 1) ^ kwPad = cwPad * (n + 1) ^ kwPad + 3 * (n + 1) ^ kwPad := by ring
        omega
      have hp := Nat.pow_le_pow_left hlen ko
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left co hp
      have hpow1 : 1 ≤ (n + 1) ^ (kwPad * ko) := Nat.one_le_pow _ _ (by omega)
      have hct : ctOut * (n + 1) ^ ktOut = co * ((cwPad + 3) ^ ko * (n + 1) ^ (kwPad * ko)) +
          (n + 1) ^ (kwPad * ko) := by dsimp [ctOut, ktOut]; ring
      omega
    have hev_out := evaluate_mono' hclk (hp_out (List.replicate n true ++ wPad))
    have hfn_t : fn (List.replicate n true ++ wPad) = true := by
      rw [hu_eq]
      simp only [fn, pairPacket, unpackPairProof_pairProof, List.length_replicate, decide_true,
        Bool.true_and, pairProof_length]
      have hpkt_len : n + (2 * w.length + pad.length + 1) + 1 = cwPad * (n + 1) ^ kwPad := by
        simp only [pad, List.length_replicate]; omega
      simp [hpkt_len, hw, hev]
    rw [hfn_t] at hev_out
    simpa [List.length_replicate] using hev_out
  · rcases hEx with ⟨wPad, hwPad_len, hev⟩
    have hclk : bmClock co ko (z ++ wPad) ≤ ctOut * (z.length + 1) ^ ktOut := by
      simp only [bmClock, List.length_append, hwPad_len]
      have h1 : 1 ≤ (z.length + 1) ^ kwPad := Nat.one_le_pow _ _ (by omega)
      have hz : z.length + 1 ≤ (z.length + 1) ^ kwPad := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ z.length + 1 by omega)
          (show 1 ≤ kwPad by dsimp [kwPad]; omega)
      have hlen : z.length + cwPad * (z.length + 1) ^ kwPad + 2 ≤ (cwPad + 3) * (z.length + 1) ^ kwPad := by
        have : (cwPad + 3) * (z.length + 1) ^ kwPad =
            cwPad * (z.length + 1) ^ kwPad + 3 * (z.length + 1) ^ kwPad := by ring
        omega
      have hp := Nat.pow_le_pow_left hlen ko
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left co hp
      have hpow1 : 1 ≤ (z.length + 1) ^ (kwPad * ko) := Nat.one_le_pow _ _ (by omega)
      have hct : ctOut * (z.length + 1) ^ ktOut = co * ((cwPad + 3) ^ ko * (z.length + 1) ^ (kwPad * ko)) +
          (z.length + 1) ^ (kwPad * ko) := by dsimp [ctOut, ktOut]; ring
      omega
    have hev_out := evaluate_mono' hclk (hp_out (z ++ wPad))
    rw [hev] at hev_out
    have hfn_t : fn (z ++ wPad) = true := by simpa [Option.some.injEq] using hev_out.symm
    cases hup1 : unpackPairProof (z ++ wPad) with
    | none => simp [fn, hup1] at hfn_t
    | some pr1 =>
        rcases pr1 with ⟨x, pkt⟩
        simp only [fn, hup1, Bool.and_eq_true, decide_eq_true_eq] at hfn_t
        have hu_eq := unpackPairProof_eq_pair' hup1
        have hu_len : (z ++ wPad).length = 2 * x.length + pkt.length + 1 := by
          rw [hu_eq, pairPacket_length]
        cases hup2 : unpackPairProof pkt with
        | none => simp [hup2] at hfn_t
        | some pr2 =>
            rcases pr2 with ⟨w, pad⟩
            simp only [hup2, Bool.and_eq_true, decide_eq_true_eq] at hfn_t
            rcases hfn_t with ⟨⟨hx_all, hlen_x⟩, hw_le, hev_p⟩
            have hsum_eq : x.length + cwPad * (x.length + 1) ^ kwPad =
                z.length + cwPad * (z.length + 1) ^ kwPad := by
              have hl : (z ++ wPad).length = z.length + wPad.length := List.length_append
              omega
            have hxz : x.length = z.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have hp := Nat.pow_le_pow_left (show x.length + 1 ≤ z.length + 1 by omega) kwPad
                have hm := Nat.mul_le_mul_left cwPad hp
                omega
              · have hp := Nat.pow_le_pow_left (show z.length + 1 ≤ x.length + 1 by omega) kwPad
                have hm := Nat.mul_le_mul_left cwPad hp
                omega
            have htake1 : (z ++ wPad).take x.length = z := by
              rw [hxz, List.take_left]
            have htake2 : (z ++ wPad).take x.length = List.replicate x.length true := by
              rw [hu_eq]
              simp only [pairPacket, pairProof, SATCertificate.unary, List.append_assoc]
              exact List.take_left' (by simp : (List.replicate x.length true).length = x.length)
            have hz_rep : z = List.replicate x.length true := htake1.symm.trans htake2
            rw [hz_rep]
            rw [hx_all] at hev_p
            exact (hT x.length).mpr ⟨w, hw_le, hev_p⟩

/-- Destructive parity-and-halving `StackBlock`: pops bits two at a time from `rIn`, appends
`1^(|rIn| / 2)` onto `rHalf`, clears `rIn`, preserves `rFlag = []`, and returns `|rIn| % 2`. -/
def sbHalveParity (k : Nat) (rIn rHalf rFlag : Fin k) : StackBlock k 2 :=
  let pushHalf : StackBlock k 2 := sbSeq1 (.push rHalf true) (sbRet 1)
  let oddExit : StackBlock k 2 := sbSeq1 (.push rFlag true) (sbRet 0)
  let step : StackBlock k 2 :=
    sbIfPop rIn (sbRet 0)
      (sbIfPop rIn oddExit pushHalf pushHalf)
      (sbIfPop rIn oddExit pushHalf pushHalf)
  sbSeq1 (.loop step) (sbIfPop rFlag (sbRet 0) (sbRet 1) (sbRet 1))

/-- `SB` specification for `sbHalveParity`. -/
theorem sb_halveParity {k : Nat} {rIn rHalf rFlag : Fin k}
    (h12 : rIn ≠ rHalf) (h13 : rIn ≠ rFlag) (h23 : rHalf ≠ rFlag)
    (st : SBState k) (hflag : st rFlag = []) :
    SB (sbHalveParity k rIn rHalf rFlag) st
      (if (st rIn).length % 2 = 0 then (0 : Fin 2) else 1)
      (sbUpd (sbUpd st rIn []) rHalf (List.replicate ((st rIn).length / 2) true ++ st rHalf))
      (4 * (st rIn).length + 6) := by
  let pushHalf : StackBlock k 2 := sbSeq1 (.push rHalf true) (sbRet 1)
  let oddExit : StackBlock k 2 := sbSeq1 (.push rFlag true) (sbRet 0)
  let step : StackBlock k 2 :=
    sbIfPop rIn (sbRet 0)
      (sbIfPop rIn oddExit pushHalf pushHalf)
      (sbIfPop rIn oddExit pushHalf pushHalf)
  have hloop : ∀ (n : Nat) (u : Word) (s0 : SBState k),
      u.length = n → s0 rIn = u → s0 rFlag = [] →
      SB (.loop step) s0 0
        (sbUpd (sbUpd (sbUpd s0 rIn []) rHalf (List.replicate (u.length / 2) true ++ s0 rHalf))
          rFlag (if u.length % 2 = 0 then [] else [true]))
        (4 * u.length + 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro u s0 hlen hu hsf
        cases u with
        | nil =>
            have hst : sbUpd (sbUpd (sbUpd s0 rIn []) rHalf (List.replicate 0 true ++ s0 rHalf))
                rFlag [] = s0 := by
              funext r
              by_cases hr3 : r = rFlag; · subst hr3; simp [sbUpd, hsf]
              by_cases hr2 : r = rHalf; · subst hr2; simp [sbUpd, hr3]
              by_cases hr1 : r = rIn; · subst hr1; simp [sbUpd, hr3, hr2, hu]
              simp [sbUpd, hr1, hr2, hr3]
            simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
            rw [hst]
            exact sb_weaken (sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) s0))) (by omega)
        | cons a tl =>
            cases tl with
            | nil =>
                let s1 := sbUpd s0 rIn []
                have hs1_in : s1 rIn = [] := by simp [s1]
                have hop := sb_ifPop_empty (B0 := oddExit) (Bf := pushHalf) (Bt := pushHalf)
                  hs1_in
                  (sb_seq1 (sb_push rFlag true s1)
                    (sb_ret (0 : Fin 2) (sbUpd s1 rFlag (true :: s1 rFlag))))
                have hstep_st : sbUpd s1 rFlag (true :: s1 rFlag) = sbUpd (sbUpd s0 rIn []) rFlag [true] := by
                  simp [s1, h13.symm, hsf]
                rw [hstep_st] at hop
                have hstep : SB step s0 0 (sbUpd (sbUpd s0 rIn []) rFlag [true]) 4 := by
                  cases a with
                  | false => exact sb_ifPop_false hu hop
                  | true => exact sb_ifPop_true hu hop
                have hst : sbUpd (sbUpd (sbUpd s0 rIn []) rHalf (List.replicate 0 true ++ s0 rHalf))
                    rFlag [true] = sbUpd (sbUpd s0 rIn []) rFlag [true] := by
                  funext r
                  by_cases hr3 : r = rFlag; · subst hr3; simp [sbUpd]
                  by_cases hr2 : r = rHalf; · subst hr2; simp [sbUpd, hr3, h12.symm]
                  simp [sbUpd, hr2, hr3]
                simp only [List.length_singleton, Nat.reduceDiv, Nat.reduceMod,
                  show (1 = 0) ↔ False by decide, ↓reduceIte]
                rw [hst]
                exact sb_weaken (sb_loop_exit hstep) (by omega)
            | cons b rest =>
                let s1 := sbUpd s0 rIn (b :: rest)
                let s2 := sbUpd s1 rIn rest
                have hs2_eq : s2 = sbUpd s0 rIn rest := by
                  funext r; by_cases hr : r = rIn <;> simp [s2, s1, sbUpd, hr]
                have hp := sb_seq1 (sb_push rHalf true s2)
                  (sb_ret (1 : Fin 2) (sbUpd s2 rHalf (true :: s2 rHalf)))
                have hp_eq : sbUpd s2 rHalf (true :: s2 rHalf) =
                    sbUpd (sbUpd s0 rIn rest) rHalf (true :: s0 rHalf) := by
                  simp [s2, hs2_eq, h12.symm]
                rw [hp_eq] at hp
                have hop : SB (sbIfPop rIn oddExit pushHalf pushHalf) s1 1
                    (sbUpd (sbUpd s0 rIn rest) rHalf (true :: s0 rHalf)) 3 := by
                  cases b with
                  | false => exact sb_ifPop_false (st := s1) (by simp [s1]) hp
                  | true => exact sb_ifPop_true (st := s1) (by simp [s1]) hp
                have hstep : SB step s0 1 (sbUpd (sbUpd s0 rIn rest) rHalf (true :: s0 rHalf)) 4 := by
                  cases a with
                  | false => exact sb_ifPop_false hu hop
                  | true => exact sb_ifPop_true hu hop
                let s_next := sbUpd (sbUpd s0 rIn rest) rHalf (true :: s0 rHalf)
                have hlt : rest.length < n := by simp only [List.length_cons] at hlen; omega
                have hrec := ih rest.length hlt rest s_next rfl
                  (by simp [s_next, sbUpd, h12]) (by simp [s_next, sbUpd, h13.symm, h23.symm, hsf])
                have hst_eq : sbUpd (sbUpd (sbUpd s_next rIn []) rHalf
                      (List.replicate (rest.length / 2) true ++ s_next rHalf))
                      rFlag (if rest.length % 2 = 0 then [] else [true]) =
                    sbUpd (sbUpd (sbUpd s0 rIn []) rHalf
                      (List.replicate ((rest.length + 2) / 2) true ++ s0 rHalf))
                      rFlag (if (rest.length + 2) % 2 = 0 then [] else [true]) := by
                  have hdiv : (rest.length + 2) / 2 = rest.length / 2 + 1 := by omega
                  have hmod : (rest.length + 2) % 2 = rest.length % 2 := by omega
                  rw [hdiv, hmod]
                  have hrep : List.replicate (rest.length / 2) true ++ true :: s0 rHalf =
                      List.replicate (rest.length / 2 + 1) true ++ s0 rHalf := by
                    rw [List.replicate_add]; simp
                  funext r
                  by_cases hr3 : r = rFlag; · subst hr3; simp [sbUpd]
                  by_cases hr2 : r = rHalf
                  · subst hr2; simp [sbUpd, hr3, s_next, hrep]
                  by_cases hr1 : r = rIn; · subst hr1; simp [sbUpd, hr3, hr2]
                  simp [sbUpd, hr1, hr2, hr3, s_next]
                simp only [List.length_cons]
                rw [← hst_eq]
                exact sb_weaken (sb_loop_step hstep hrec) (by omega)
  have e1 := hloop (st rIn).length (st rIn) st rfl rfl hflag
  by_cases hmod : (st rIn).length % 2 = 0
  · simp only [hmod, ↓reduceIte] at e1 ⊢
    let s1 := sbUpd (sbUpd (sbUpd st rIn []) rHalf (List.replicate ((st rIn).length / 2) true ++ st rHalf))
      rFlag []
    have hst : sbUpd (sbUpd st rIn []) rHalf (List.replicate ((st rIn).length / 2) true ++ st rHalf) = s1 := by
      funext r
      by_cases hr3 : r = rFlag; · subst hr3; simp [s1, sbUpd, h13.symm, h23.symm, hflag]
      simp [s1, sbUpd, hr3]
    have ep := sb_seq1 e1 (sb_ifPop_empty (Bf := sbRet 1) (Bt := sbRet 1) (r := rFlag)
      (by simp) (sb_ret (0 : Fin 2) s1))
    rw [← hst] at ep
    exact sb_weaken ep (by omega)
  · simp only [hmod, ↓reduceIte] at e1 ⊢
    let s1 := sbUpd (sbUpd (sbUpd st rIn []) rHalf (List.replicate ((st rIn).length / 2) true ++ st rHalf))
      rFlag [true]
    let s2 := sbUpd s1 rFlag []
    have hst : sbUpd (sbUpd st rIn []) rHalf (List.replicate ((st rIn).length / 2) true ++ st rHalf) = s2 := by
      funext r
      by_cases hr3 : r = rFlag; · subst hr3; simp [s2, s1, sbUpd, h13.symm, h23.symm, hflag]
      simp [s2, s1, sbUpd, hr3]
    have ep := sb_ifPop_true (st := s1) (B0 := sbRet 0) (Bf := sbRet 1) (Bt := sbRet 1)
      (by simp [s1]) (sb_ret (1 : Fin 2) s2)
    have hcomb := sb_seq1 e1 ep
    rw [← hst] at hcomb
    exact sb_weaken hcomb (by omega)

/-- Computes `1^(pack2 |rM| |rC|)` into `rOut` (`rOut, rTmp1, rTmp2, rScr = []`), preserving `rM`
and `rC`. -/
def sbPack2Len (k : Nat) (rM rC rOut rTmp1 rTmp2 rScr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbCopyWord k rM rTmp1 rScr)
    (sbSeq1 (sbCopyWord k rC rTmp1 rScr)
      (sbSeq1 (sbCopyWord k rTmp1 rTmp2 rScr)
        (sbSeq1 (sbUnaryMul k rTmp1 rTmp2 rOut rScr)
          (sbSeq1 (sbClear k rTmp2)
            (sbCopyWord k rC rOut rScr)))))

/-- `SB` specification for `sbPack2Len`. -/
theorem sb_pack2Len {k : Nat} {rM rC rOut rTmp1 rTmp2 rScr : Fin k}
    (hnodup : ([rM, rC, rOut, rTmp1, rTmp2, rScr].map Fin.val).Nodup)
    (st : SBState k) (ho : st rOut = []) (ht1 : st rTmp1 = []) (ht2 : st rTmp2 = []) (hs : st rScr = []) :
    ∃ s', SB (sbPack2Len k rM rC rOut rTmp1 rTmp2 rScr) st 0 s'
        (20 * ((st rM).length + (st rC).length + 2) ^ 2) ∧
      (s' rOut).length = pack2 (st rM).length (st rC).length ∧
      (∀ r : Fin k, r ≠ rOut → s' r = st r) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hMC, hMO, hMT1, hMT2, hMS⟩, ⟨hCO, hCT1, hCT2, hCS⟩,
    ⟨hOT1, hOT2, hOS⟩, ⟨hT1T2, hT1S⟩, hT2S⟩
  have hmc : rM ≠ rC := fin_ne_of_val' hMC
  have hmo : rM ≠ rOut := fin_ne_of_val' hMO
  have hmt1 : rM ≠ rTmp1 := fin_ne_of_val' hMT1
  have hmt2 : rM ≠ rTmp2 := fin_ne_of_val' hMT2
  have hms : rM ≠ rScr := fin_ne_of_val' hMS
  have hco : rC ≠ rOut := fin_ne_of_val' hCO
  have hct1 : rC ≠ rTmp1 := fin_ne_of_val' hCT1
  have hct2 : rC ≠ rTmp2 := fin_ne_of_val' hCT2
  have hcs : rC ≠ rScr := fin_ne_of_val' hCS
  have hot1 : rOut ≠ rTmp1 := fin_ne_of_val' hOT1
  have hot2 : rOut ≠ rTmp2 := fin_ne_of_val' hOT2
  have hos : rOut ≠ rScr := fin_ne_of_val' hOS
  have ht1t2 : rTmp1 ≠ rTmp2 := fin_ne_of_val' hT1T2
  have ht1s : rTmp1 ≠ rScr := fin_ne_of_val' hT1S
  have ht2s : rTmp2 ≠ rScr := fin_ne_of_val' hT2S
  let m := st rM
  let c := st rC
  have e1 := sb_copyWord hmt1 hms ht1s st hs
  let s1 := sbUpd st rTmp1 (st rM ++ st rTmp1)
  have e2 := sb_copyWord hct1 hcs ht1s s1 (by simp [s1, ht1s.symm, hs])
  let s2 := sbUpd s1 rTmp1 (s1 rC ++ s1 rTmp1)
  have hs2_t1 : (s2 rTmp1).length = m.length + c.length := by
    simp [s2, s1, hct1.symm, ht1, m, c]; omega
  have e3 := sb_copyWord ht1t2 ht1s ht2s s2 (by simp [s2, s1, ht1s.symm, hs])
  let s3 := sbUpd s2 rTmp2 (s2 rTmp1 ++ s2 rTmp2)
  have hs3_t1 : s3 rTmp1 = s2 rTmp1 := by simp [s3, ht1t2]
  have hs3_t2 : (s3 rTmp2).length = m.length + c.length := by
    have hs2_t2 : s2 rTmp2 = [] := by simp [s2, s1, ht1t2.symm, ht2]
    have h3 : s3 rTmp2 = s2 rTmp1 ++ s2 rTmp2 := by simp [s3]
    rw [h3, hs2_t2, List.append_nil, hs2_t1]
  have e4 := sb_unaryMul ht1t2 hot1.symm ht1s hot2.symm ht2s hos s3
    (by simp [s3, s2, s1, ht2s.symm, ht1s.symm, hs])
  let s4 := sbUpd (sbUpd s3 rTmp1 []) rOut (List.replicate ((s3 rTmp1).length * (s3 rTmp2).length) true ++ s3 rOut)
  have hs4_len : (s4 rOut).length = (m.length + c.length) * (m.length + c.length) := by
    have h3o : s3 rOut = [] := by simp [s3, s2, s1, hot2.symm, hot1.symm, ho]
    have h4o : s4 rOut = List.replicate ((s3 rTmp1).length * (s3 rTmp2).length) true ++ s3 rOut := by
      simp [s4]
    rw [h4o, h3o, List.append_nil, List.length_replicate, hs3_t1, hs2_t1, hs3_t2]
  have e5 := sb_clear rTmp2 s4
  let s5 := sbUpd s4 rTmp2 []
  have e6 := sb_copyWord hco hcs hos s5 (by simp [s5, s4, s3, s2, s1, ht2s.symm, hos.symm, ht1s.symm, hs])
  let s6 := sbUpd s5 rOut (s5 rC ++ s5 rOut)
  have hs6_C : s5 rC = c := by simp [s5, s4, s3, s2, s1, hct2.symm, hco, hct1.symm, c]
  have hs6_len : (s6 rOut).length = pack2 m.length c.length := by
    have h5o : s5 rOut = s4 rOut := by simp [s5, hot2.symm]
    have h6o : s6 rOut = s5 rC ++ s5 rOut := by simp [s6]
    rw [h6o, hs6_C, h5o, List.length_append, hs4_len, pack2]; omega
  have hpre : ∀ r : Fin k, r ≠ rOut → s6 r = st r := by
    intro r hr
    by_cases h1 : r = rTmp1; · subst h1; simp [s6, s5, s4, hr, ht1t2, ht1]
    by_cases h2 : r = rTmp2; · subst h2; simp [s6, s5, hr, ht2]
    simp [s6, s5, s4, s3, s2, s1, hr, h1, h2]
  have hbd : 7 * (st rM).length + 5 + (7 * (s1 rC).length + 5 + (7 * (s2 rTmp1).length + 5 +
      ((s3 rTmp1).length * (7 * (s3 rTmp2).length + 10) + 2 + (2 * (s4 rTmp2).length + 2 +
        (7 * (s5 rC).length + 5))))) ≤ 20 * ((st rM).length + (st rC).length + 2) ^ 2 := by
    have l1c : (s1 rC).length = c.length := by simp [s1, hct1.symm, c]
    have l31 : (s3 rTmp1).length = m.length + c.length := by rw [hs3_t1, hs2_t1]
    have l42 : (s4 rTmp2).length = m.length + c.length := by
      simp [s4, hot2.symm, ht1t2.symm]; exact hs3_t2
    have l5c : (s5 rC).length = c.length := by rw [hs6_C]
    rw [l1c, hs2_t1, l31, hs3_t2, l42, l5c]
    change _ ≤ 20 * (m.length + c.length + 2) ^ 2
    nlinarith only
  exact ⟨s6, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 e6))))) hbd,
    hs6_len, hpre⟩

end SharedTallyPackHelpers

end PNP.UniformOUHMainTheorems
