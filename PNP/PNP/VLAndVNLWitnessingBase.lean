/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLAndVNLMachineOracles

/-!
# Cook–Nguyen Ch. IX Witnessing Base: Immerman–Szelepcsényi (`NL = co-NL`) & `nlReachFilterOracle`

This module formalizes Immerman–Szelepcsényi inductive reachability counting over nondeterministic
`O(log n)`-space register machines (`NLMachine`) in namespace `PNP.VLVNLSecondOrder`:

- Inductive layer reachability counting (`nlScanReachFilterBlock`, `nlReachCountBlock`) and
  existential reachability filtering (`nlReachExistsBlock`, `nlReachFilterOracle`).
- Bit-oracle negation (`nlFlipBitBlock`, `nlBitOracleNeg`), effective `NLMachine` complementation
  (`complementNL`, `complementNL_wf`, `complementNL_accepts_iff`), and `inNL_eq_coNL :
  ∀ L, InNL L ↔ InNL (fun x => !L x)`.

The `CONN` evaluator (`nlEvalConnOracle`), `NC²` Savitch simulation (`NL ⊆ NC²`), choice-free
unified witness extraction (`extractSOWitnessCN`), and the `VL`/`VNL`/`VNC²` witnessing and
characterization theorems are built atop this module in `PNP.VLAndVNLSavitchNC2` and
`PNP.VLAndVNLWitnessingCore`.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Immerman–Szelepcsényi (`NL = co-NL`) & `nlEvalConnOracle` -/

/-- Verification-and-counting branch inside `nlScanReachFilterBody`: verifies reachability of `rU`,
queries `qOracle`, increments `rCnt` iff `rBit = 1`, and increments `rSeen`. -/
def nlScanYesBranch {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    (base rSrc rLen rCnt : Nat) : List NLInstr :=
  let rU := base; let rSeen := base + 1; let rBit := base + 2; let rOne := base + 3
  let subBase := base + 4
  nlSeq (nlVerifyReachBlock eOracle subBase rSrc rU rLen rV)
    (nlSeq (qOracle.build subBase rU rBit)
      (nlSeq (nlIfEq rBit rOne [.det (.inc rCnt 1)] []) [.det (.inc rSeen 1)]))

/-- Length of `nlScanYesBranch`. -/
theorem nlScanYesBranch_length {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    (base rSrc rLen rCnt : Nat) :
    (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length =
      (nlVerifyReachBlock eOracle (base + 4) rSrc base rLen rV).length +
        (qOracle.build (base + 4) base (base + 2)).length + 4 := by
  simp only [nlScanYesBranch, nlSeq_length, nlIfEq_length, List.length_singleton, List.length_nil]
  omega

/-- Structural validity of `nlScanYesBranch`. -/
theorem nlScanYesBranch_valid {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rCnt : Nat} (hmin : minBase ≤ base + 4) (hs : rSrc < base)
    (hl : rLen < base) (hv : rV < base) (hc : rCnt < base) :
    NLBlockValid (base + 4 + max (6 + eOracle.scratch) qOracle.scratch) 0
      (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt) := by
  let R := base + 4 + max (6 + eOracle.scratch) qOracle.scratch; have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hVR : NLBlockValid R 0 (nlVerifyReachBlock eOracle (base + 4) rSrc base rLen rV) :=
    nlBlockValid_mono (r₁ := base + 4 + 6 + eOracle.scratch) (r₂ := R) (b₁ := 0) (b₂ := 0)
      (by omega) (Nat.le_refl 0)
      (nlVerifyReachBlock_valid eOracle (base := base + 4) (by omega) (by omega) (by omega) (by omega))
  have hQ : NLBlockValid R 0 (qOracle.build (base + 4) base (base + 2)) :=
    nlBlockValid_mono (r₁ := base + 4 + qOracle.scratch) (r₂ := R) (b₁ := 0) (b₂ := 0)
      (by omega) (Nat.le_refl 0)
      (qOracle.valid (base + 4) base (base + 2) hmin (by omega) (by omega))
  exact nlBlockValid_seq hVR (nlBlockValid_seq hQ (nlBlockValid_seq
    (nlBlockValid_ifEq hR1 (by omega) (by omega)
      (h1 _ (by simp [LSInstr.valid, R]; try omega) rfl (by simp [LSInstr.preservesBelow]))
      (fun _ h => by cases h))
    (h1 _ (by simp [LSInstr.valid, R]; try omega) rfl (by simp [LSInstr.preservesBelow]))))

/-- Body of one iteration of `nlScanReachFilterBlock` at candidate vertex `rU`. -/
def nlScanReachFilterBody {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    (base rSrc rLen rCnt : Nat) : List NLInstr :=
  nlSeq (nlChoice (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt) []) [.det (.inc base 1)]

/-- Length of `nlScanReachFilterBody`. -/
theorem nlScanReachFilterBody_length {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    (base rSrc rLen rCnt : Nat) :
    (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length =
      (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length + 3 := by
  simp only [nlScanReachFilterBody, nlSeq_length, nlChoice_length,
    List.length_singleton, List.length_nil]
  omega

/-- Structural validity of `nlScanReachFilterBody`. -/
theorem nlScanReachFilterBody_valid {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rCnt : Nat} (hmin : minBase ≤ base + 4) (hs : rSrc < base)
    (hl : rLen < base) (hv : rV < base) (hc : rCnt < base) :
    NLBlockValid (base + 4 + max (6 + eOracle.scratch) qOracle.scratch) 0
      (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt) := by
  let R := base + 4 + max (6 + eOracle.scratch) qOracle.scratch; have hR1 : 1 ≤ R := by omega
  exact nlBlockValid_seq
    (nlBlockValid_choice hR1 (nlScanYesBranch_valid eOracle qOracle hmin hs hl hv hc) (fun _ h => by cases h))
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))

/-- Reachability-and-filter scanner block (Immerman–Szelepcsényi): given `rKnown` counting vertices
reachable in `≤ rLen` steps, scans `0 .. rV - 1`, resets `rCnt`, accumulates vertices reachable in
`≤ rLen` steps satisfying `qPred`, and aborts unless `rSeen = rKnown`. -/
def nlScanReachFilterBlock {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    (base rSrc rLen rKnown rCnt : Nat) : List NLInstr :=
  let rU := base; let rSeen := base + 1; let rOne := base + 3
  nlSeq [.det (.setConst rU 0 1)]
    (nlSeq [.det (.setConst rSeen 0 1)]
      (nlSeq [.det (.setConst rOne 1 1)]
        (nlSeq [.det (.setConst rCnt 0 1)]
          (nlSeq (nlWhileLt rU rV (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt))
            (nlIfEq rSeen rKnown [] nlAbort)))))

/-- Length of `nlScanReachFilterBlock`. -/
theorem nlScanReachFilterBlock_length {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    (base rSrc rLen rKnown rCnt : Nat) :
    (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length =
      9 + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length := by
  simp only [nlScanReachFilterBlock, nlSeq_length, nlWhileLt_length, nlIfEq_length,
    nlAbort, List.length_singleton, List.length_nil]
  omega

/-- Structural validity of `nlScanReachFilterBlock`. -/
theorem nlScanReachFilterBlock_valid {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rKnown rCnt : Nat} (hmin : minBase ≤ base + 4) (hs : rSrc < base)
    (hl : rLen < base) (hv : rV < base) (hk : rKnown < base) (hc : rCnt < base) :
    NLBlockValid (base + 4 + max (6 + eOracle.scratch) qOracle.scratch) 0
      (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt) := by
  let R := base + 4 + max (6 + eOracle.scratch) qOracle.scratch; have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hBody := nlScanReachFilterBody_valid eOracle qOracle hmin hs hl hv hc
  exact nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
          (nlBlockValid_seq (nlBlockValid_whileLt hR1 (by omega) (by omega) hBody)
            (nlBlockValid_ifEq hR1 (by omega) (by omega)
              (fun _ h => by cases h) (nlBlockValid_abort hR1))))))

private theorem nlScanYesBranch_sound {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rKnown rCnt r B : Nat} {x : Word} {edge : Nat → Nat → Bool} {q : Nat → Bool}
    {P : List NLInstr} {off k : Nat} {regs regs0 : Nat → Nat} {cOut : Nat}
    (hmin : minBase ≤ base + 4) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hc : rCnt < base) (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV) (_hcK : rCnt ≠ rKnown)
    (hr : base + 4 + max (6 + eOracle.scratch) qOracle.scratch ≤ r)
    (hB_e : lsRegBound eOracle.minExp x.length ≤ B) (hB_q : lsRegBound qOracle.minExp x.length ≤ B)
    (hB2 : 2 ≤ B) (hvr : ValidRegs B r regs)
    (hBel : ∀ j < base, j ≠ rCnt → regs j = regs0 j)
    (hSrcLt : regs0 rSrc < regs0 rV) (hULt : regs base < regs0 rV) (hVSq : regs0 rV * regs0 rV < B)
    (hSeenLt : regs (base + 1) + 1 < B) (hCntLt : regs rCnt + 1 < B) (hOne : regs (base + 3) = 1)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → idx < regs0 rV * regs0 rV →
      ePred x rg idx = edge (idx / regs0 rV) (idx % regs0 rV))
    (hqAgree : ∀ rg u, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → u < regs0 rV →
      qPred x rg u = q u)
    (hAt : NLBlockAt P off (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt))
    (hEx : off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length < P.length)
    (hSteps : NLBlockSteps P r B x off
      (off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length) :
    let rg' := decodeRegs B r cOut
    GraphReachIn edge (regs0 rV) (regs0 rLen) (regs0 rSrc) (regs base) ∧
    (∀ j < base, j ≠ rCnt → rg' j = regs0 j) ∧
    rg' base = regs base ∧
    rg' (base + 3) = 1 ∧
    rg' (base + 1) = regs (base + 1) + 1 ∧
    rg' rCnt = regs rCnt + (if q (regs base) then 1 else 0) := by
  have hB0 : 0 < B := by omega
  let rU := base; let rSeen := base + 1; let rBit := base + 2; let rOne := base + 3
  let subBase := base + 4
  let bVR := nlVerifyReachBlock eOracle subBase rSrc rU rLen rV
  let bQ := qOracle.build subBase rU rBit
  let bIf := nlIfEq rBit rOne [.det (.inc rCnt 1)] []
  have hVVR : NLBlockValid r 0 bVR := nlBlockValid_mono (by omega) (Nat.le_refl 0)
    (nlVerifyReachBlock_valid eOracle (by omega) (by omega) (by omega) (by omega))
  have hVQ : NLBlockValid r 0 bQ := nlBlockValid_mono (by omega) (Nat.le_refl 0)
    (qOracle.valid subBase rU rBit hmin (by omega) (by omega))
  have hVIf : NLBlockValid r 0 bIf := nlBlockValid_ifEq (by omega) (by omega) (by omega)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (fun _ h => by cases h)
  have hpc' : pcOf B r cOut = off + (bVR.length + (bQ.length + (bIf.length + 1))) := by
    rw [hpcOut, nlScanYesBranch_length]; dsimp only [bVR, bQ, bIf, subBase, rU, rBit, rOne]
    rw [nlIfEq_length, List.length_singleton, List.length_nil]; omega
  obtain ⟨_, kAfterVR, cAfterVR, _, hsVR, hpcVR, hsAfterVR⟩ := nlBlockSteps_seq_split hB0 x hVVR
    (nlBlockValid_seq hVQ (nlBlockValid_seq hVIf
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))))
    hAt (by simpa only [nlScanYesBranch, nlSeq_length, Nat.add_assoc] using hSteps)
    (pcOf_encodeCfg hB0 r _ _) (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hpc')
  have hVReq : regs rV = regs0 rV := hBel rV hv hcV.symm
  have hLeneq : regs rLen = regs0 rLen := hBel rLen hl hcL.symm
  have hSrceq : regs rSrc = regs0 rSrc := hBel rSrc hs hcS.symm
  obtain ⟨hReachU, hPresVR⟩ := nlVerifyReachBlock_sound eOracle (base := subBase) (rSrc := rSrc)
    (rTgt := rU) (rLen := rLen) (rV := rV) (by omega) (by omega) (by omega) (by omega)
    (by omega) hB_e hB2 hvr (by rw [hSrceq, hVReq]; exact hSrcLt) (by rw [hVReq]; exact hVSq)
    (fun rg idx hrg hidx => by
      rw [hVReq]
      exact heAgree rg idx (fun j hj hne => by rw [hrg j (by omega), hBel j hj hne])
        (by rw [← hVReq]; exact hidx))
    (nlBlockAt_seq_left hAt) hsVR hpcVR
  rw [hVReq, hLeneq, hSrceq] at hReachU
  let rg1 := decodeRegs B r cAfterVR
  have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r cAfterVR
  have hcVR_eq : cAfterVR = encodeCfg B r (off + bVR.length) rg1 := by
    dsimp only [rg1]; rw [← hpcVR]; exact (encodeCfg_decode hB0 r cAfterVR).symm
  have hA1 : NLBlockAt P (off + bVR.length) (nlSeq bQ (nlSeq bIf [.det (.inc rSeen 1)])) :=
    nlBlockAt_seq_right hAt
  rw [hcVR_eq] at hsAfterVR
  obtain ⟨_, kAfterQ, cAfterQ, _, hsQ, hpcQ, hsAfterQ⟩ := nlBlockSteps_seq_split hB0 x hVQ
    (nlBlockValid_seq hVIf
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
    hA1 (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hsAfterVR)
    (pcOf_encodeCfg hB0 r _ _) (by rw [hpc']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  obtain ⟨⟨rgQ, hEqQ, hBitQ⟩, hPresQ⟩ := qOracle.sound subBase rU rBit r B x P _ _ rg1 cAfterQ
    hmin (by omega) (by omega) (by omega) hB_q hvr1
    (by dsimp only [rg1]; rw [hPresVR rU (by omega), hPresVR rV (by omega), hVReq]; exact hULt)
    (by dsimp only [rg1]; rw [hPresVR rV (by omega), hVReq]; exact hVSq)
    (nlBlockAt_seq_left hA1) hsQ hpcQ
  have hr4 : base + 4 ≤ r := Nat.le_trans (Nat.le_add_right _ _) hr
  clear hr
  have hrgQ_agree : ∀ j < base, j ≠ rCnt → rgQ j = regs0 j := fun j hj hne => by
    dsimp only [rg1] at hEqQ; rw [hEqQ j (by omega), hPresVR j (by omega), hBel j hj hne]
  have hRU1 : rg1 rU = regs rU := hPresVR rU (by omega)
  have hBitQ' : decodeRegs B r cAfterQ rBit = (if q (regs rU) then 1 else 0) := by
    simp only [hBitQ, hRU1, hqAgree rgQ (regs rU) hrgQ_agree hULt]
  let rg2 := decodeRegs B r cAfterQ
  have hvr2 : ValidRegs B r rg2 := validRegs_decodeRegs hB0 r cAfterQ
  have hcQ_eq : cAfterQ = encodeCfg B r (off + bVR.length + bQ.length) rg2 := by
    dsimp only [rg2]; rw [← hpcQ]; exact (encodeCfg_decode hB0 r cAfterQ).symm
  have hA2 : NLBlockAt P (off + bVR.length + bQ.length) (nlSeq bIf [.det (.inc rSeen 1)]) :=
    nlBlockAt_seq_right hA1
  rw [hcQ_eq] at hsAfterQ
  obtain ⟨_, kAfterIf, cAfterIf, _, hsIf, hpcIf, hsSeen⟩ := nlBlockSteps_seq_split hB0 x hVIf
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    hA2 hsAfterQ (pcOf_encodeCfg hB0 r _ _)
    (by rw [hpc']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  have hrg2_base : ∀ j < base + 2, rg2 j = regs j := fun j hj => by
    dsimp only [rg2]; rw [hPresQ j (by omega) (by omega)]; dsimp only [rg1]; rw [hPresVR j (by omega)]
  have hrg2_one : rg2 rOne = 1 := by
    dsimp only [rg2]; rw [hPresQ rOne (by omega) (by omega)]; dsimp only [rg1]; rw [hPresVR rOne (by omega), hOne]
  have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (fun _ h => by cases h) (nlBlockAt_seq_left hA2) hvr2 hsIf hpcIf
  have hrgAfterIf : decodeRegs B r cAfterIf =
      updateReg r B rg2 rCnt (rg2 rCnt + if q (regs rU) then 1 else 0) := by
    rcases Bool.dichotomy (q (regs rU)) with hqF | hqT
    · have hne : rg2 rBit ≠ rg2 rOne := by
        rw [show rg2 rBit = decodeRegs B r cAfterQ rBit from rfl, hBitQ', hqF, hrg2_one]; simp
      obtain ⟨kE, hsE⟩ := hIf.2 hne
      have heq_end : (off + bVR.length + bQ.length + 1 +
          ([.det (.inc rCnt 1)] : List NLInstr).length + 1) + ([] : List NLInstr).length =
          off + bVR.length + bQ.length + (nlIfEq rBit rOne [.det (.inc rCnt 1)] []).length := by
        rw [nlIfEq_length, List.length_singleton, List.length_nil]
      have hsE' : NLBlockSteps P r B x
          (off + bVR.length + bQ.length + 1 + ([.det (.inc rCnt 1)] : List NLInstr).length + 1)
          ((off + bVR.length + bQ.length + 1 + ([.det (.inc rCnt 1)] : List NLInstr).length + 1) +
            ([] : List NLInstr).length) kE
          (encodeCfg B r
            (off + bVR.length + bQ.length + 1 + ([.det (.inc rCnt 1)] : List NLInstr).length + 1) rg2)
          cAfterIf := by
        rw [heq_end]; exact hsE
      have hsE0 := nlBlockSteps_preservesBelow (base := r) hB0 x (fun _ h => by cases h)
        (nlBlockAt_branch2_right (nlBlockAt_seq_left hA2)) hsE'
      funext j; rw [hqF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases Decidable.em (j < r) with hjr | hjr
      · rw [hsE0 j hjr, decodeRegs_encodeCfg hB0 r _ hvr2]
        by_cases hjc : j = rCnt
        · rw [hjc, updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr2 rCnt).1 (by omega))]
        · rw [updateReg_ne hjc]
      · exact ((validRegs_decodeRegs hB0 r cAfterIf j).2 (Nat.le_of_not_lt hjr)).trans
          ((validRegs_updateReg hB0 hvr2 rCnt (rg2 rCnt) j).2 (Nat.le_of_not_lt hjr)).symm
    · have heq : rg2 rBit = rg2 rOne := by
        rw [show rg2 rBit = decodeRegs B r cAfterQ rBit from rfl, hBitQ', hqT, hrg2_one]; simp
      obtain ⟨_, cM, hsM, hpcM, hEqM⟩ := hIf.1 heq
      have hrgM := nlBlockSteps_inc_sound hB0 (by omega) hvr2 (nlBlockAt_branch2_left (nlBlockAt_seq_left hA2))
        (by rw [nlScanYesBranch_length] at hEx; dsimp only [bVR, bQ, bIf, subBase, rU, rBit, rOne]; omega)
        hsM (by simpa only [List.length_singleton] using hpcM)
      rw [hEqM, hrgM, hqT]; rfl
  let rg3 := decodeRegs B r cAfterIf
  have hvr3 : ValidRegs B r rg3 := validRegs_decodeRegs hB0 r cAfterIf
  have hcIf_eq : cAfterIf = encodeCfg B r (off + bVR.length + bQ.length + bIf.length) rg3 := by
    dsimp only [rg3]; rw [← hpcIf]; exact (encodeCfg_decode hB0 r cAfterIf).symm
  have hA3 : NLBlockAt P (off + bVR.length + bQ.length + bIf.length) [.det (.inc rSeen 1)] :=
    nlBlockAt_seq_right hA2
  rw [hcIf_eq] at hsSeen
  have hpcYes_len : (off + bVR.length + bQ.length + bIf.length) + 1 =
      off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length := by
    rw [nlScanYesBranch_length]; dsimp only [bVR, bQ, bIf, subBase, rU, rBit, rOne]
    rw [nlIfEq_length]; simp; omega
  have hrgSeen := nlBlockSteps_inc_sound hB0 (by omega) hvr3 hA3
    (by rw [← hpcYes_len] at hEx; omega)
    (by simpa only [List.length_singleton, hpcYes_len] using hsSeen)
    (by rw [hpcOut, ← hpcYes_len])
  rw [hrgSeen]
  have hrCnt3 : rg3 rCnt = regs rCnt + (if q (regs rU) then 1 else 0) := by
    dsimp only [rg3]; rw [hrgAfterIf, updateReg_same (by omega), hrg2_base rCnt (by omega)]
    exact Nat.mod_eq_of_lt (by cases q (regs rU) <;> simp <;> omega)
  have hrSeen3 : rg3 rSeen = regs rSeen := by
    dsimp only [rg3]; rw [hrgAfterIf, updateReg_ne (by omega), hrg2_base rSeen (by omega)]
  refine ⟨hReachU, fun j hj hne => ?_, ?_, ?_, ?_, ?_⟩
  · rw [updateReg_ne (by omega)]; dsimp only [rg3]
    rw [hrgAfterIf, updateReg_ne hne, hrg2_base j (by omega), hBel j hj hne]
  · rw [updateReg_ne (by omega)]; dsimp only [rg3]
    rw [hrgAfterIf, updateReg_ne (by omega), hrg2_base rU (by omega)]
  · rw [updateReg_ne (by omega)]; dsimp only [rg3]
    rw [hrgAfterIf, updateReg_ne (by omega), hrg2_one]
  · rw [updateReg_same (by omega), hrSeen3, Nat.mod_eq_of_lt hSeenLt]
  · rw [updateReg_ne (by omega), hrCnt3]

private theorem nlScanReachFilterBody_sound {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rKnown rCnt r B : Nat} {x : Word} {edge : Nat → Nat → Bool} {q : Nat → Bool}
    {P : List NLInstr} {off k : Nat} {regs regs0 : Nat → Nat} {cOut : Nat}
    (hmin : minBase ≤ base + 4) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hc : rCnt < base) (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV) (hcK : rCnt ≠ rKnown)
    (hr : base + 4 + max (6 + eOracle.scratch) qOracle.scratch ≤ r)
    (hB_e : lsRegBound eOracle.minExp x.length ≤ B) (hB_q : lsRegBound qOracle.minExp x.length ≤ B)
    (hB2 : 2 ≤ B) (hvr : ValidRegs B r regs)
    (hBel : ∀ j < base, j ≠ rCnt → regs j = regs0 j)
    (hSrcLt : regs0 rSrc < regs0 rV) (hULt : regs base < regs0 rV) (hVSq : regs0 rV * regs0 rV < B)
    (hSeenLe : regs (base + 1) ≤ regs base) (hCntLe : regs rCnt ≤ regs base)
    (hOne : regs (base + 3) = 1)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → idx < regs0 rV * regs0 rV →
      ePred x rg idx = edge (idx / regs0 rV) (idx % regs0 rV))
    (hqAgree : ∀ rg u, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → u < regs0 rV →
      qPred x rg u = q u)
    (hedge : ∀ u v, u < regs0 rV → edge u v = true → v < regs0 rV)
    (hAt : NLBlockAt P off (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt))
    (hEx : off + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length < P.length)
    (hSteps : NLBlockSteps P r B x off
      (off + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length) :
    let rg' := decodeRegs B r cOut
    let reachU := graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) (regs base)
    (∀ j < base, j ≠ rCnt → rg' j = regs0 j) ∧
    rg' (base + 3) = 1 ∧
    rg' base = regs base + 1 ∧
    (∃ dSeen dCnt : Nat, dSeen ≤ (if reachU then 1 else 0) ∧
      dCnt ≤ (if reachU && q (regs base) then 1 else 0) ∧
      (dSeen = (if reachU then 1 else 0) → dCnt = (if reachU && q (regs base) then 1 else 0)) ∧
      rg' (base + 1) = regs (base + 1) + dSeen ∧
      rg' rCnt = regs rCnt + dCnt) := by
  have hB0 : 0 < B := by omega
  let rU := base; let rSeen := base + 1
  let bYes := nlScanYesBranch eOracle qOracle base rSrc rLen rCnt
  have hVYes : NLBlockValid r 0 bYes := nlBlockValid_mono
    (r₁ := base + 4 + max (6 + eOracle.scratch) qOracle.scratch) (r₂ := r)
    (b₁ := 0) (b₂ := 0) hr (Nat.le_refl 0) (nlScanYesBranch_valid eOracle qOracle hmin hs hl hv hc)
  have hVChoice : NLBlockValid r 0 (nlChoice bYes []) :=
    nlBlockValid_choice (by omega) hVYes (fun _ h => by cases h)
  have hpcOut' : pcOf B r cOut = off + ((nlChoice bYes []).length + 1) := by
    rw [hpcOut, nlScanReachFilterBody_length]; dsimp only [bYes]; rw [nlChoice_length, List.length_nil]; omega
  obtain ⟨_, kInc, cMid, _, hsCh, hpcCh, hsInc⟩ := nlBlockSteps_seq_split hB0 x hVChoice
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    hAt (by simpa only [nlScanReachFilterBody, nlSeq_length] using hSteps)
    (pcOf_encodeCfg hB0 r _ _) (by simpa only [nlSeq_length, List.length_singleton] using hpcOut')
  have hExCh : off + (nlChoice bYes []).length < P.length := by
    dsimp only [bYes]; rw [nlScanReachFilterBody_length] at hEx; rw [nlChoice_length, List.length_nil]; omega
  have hACh : NLBlockAt P off (nlChoice bYes []) := nlBlockAt_seq_left hAt
  have hrV_lt_B : regs0 rV < B := by
    have hVltB := (hvr rV).1 (by omega); rwa [hBel rV hv hcV.symm] at hVltB
  have hU_succ_lt_B : regs rU + 1 < B := Nat.lt_of_le_of_lt hULt hrV_lt_B
  have hSeen_succ_lt_B : regs rSeen + 1 < B :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ hSeenLe) hULt) hrV_lt_B
  have hCnt_succ_lt_B : regs rCnt + 1 < B :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ hCntLe) hULt) hrV_lt_B
  rcases nlBlockSteps_choice_sound hB0 x hVYes (fun _ h => by cases h) hACh hvr hsCh hpcCh with
    ⟨kYes, cYes, hsYes, hpcYes, hEqCh⟩ | ⟨kNo, hsNo⟩
  · obtain ⟨hReachU, hBelY, hUY, hOneY, hSeenY, hCntY⟩ := nlScanYesBranch_sound eOracle qOracle
      hmin hs hl hv hc hcS hcL hcV hcK hr hB_e hB_q hB2 hvr hBel hSrcLt hULt hVSq
      hSeen_succ_lt_B hCnt_succ_lt_B hOne heAgree hqAgree (nlBlockAt_branch2_left hACh)
      (by dsimp only [bYes] at hExCh; rw [nlChoice_length] at hExCh; omega) hsYes hpcYes
    have hEqMid : decodeRegs B r cMid = decodeRegs B r cYes := hEqCh
    have hvrMid := validRegs_decodeRegs hB0 r cMid
    have hcMid_enc : cMid = encodeCfg B r (off + (nlChoice bYes []).length) (decodeRegs B r cMid) := by
      rw [← hpcCh]; exact (encodeCfg_decode hB0 r cMid).symm
    have hAInc := nlBlockAt_seq_right hAt
    rw [hcMid_enc] at hsInc
    have hrgOut := nlBlockSteps_inc_sound hB0 (by omega) hvrMid hAInc
      (by rw [nlScanReachFilterBody_length] at hEx; rw [nlChoice_length, List.length_nil]; omega)
      (by simpa only [List.length_singleton, Nat.add_assoc] using hsInc)
      (by rw [hpcOut, nlScanReachFilterBody_length]; rw [nlChoice_length, List.length_nil]; omega)
    rw [hrgOut, hEqMid]
    have hR_true : graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) (regs base) = true :=
      (graphReachBool_eq_true_iff edge (regs0 rV) hedge (regs0 rSrc) (regs0 rLen) (regs base)).mpr hReachU
    refine ⟨fun j hj hne => by rw [updateReg_ne (by omega), hBelY j hj hne],
      by rw [updateReg_ne (by omega), hOneY],
      by rw [updateReg_same (by omega), hUY, Nat.mod_eq_of_lt hU_succ_lt_B],
      1, (if q (regs base) then 1 else 0), ?_⟩
    rw [hR_true]; simp only [↓reduceIte, Bool.true_and]
    exact ⟨Nat.le_refl 1, Nat.le_refl _, fun _ => trivial,
      by rw [updateReg_ne (by omega), hSeenY], by rw [updateReg_ne (by omega), hCntY]⟩
  · have hCh_len : (off + 1 + bYes.length + 1) + ([] : List NLInstr).length =
        off + (nlChoice bYes []).length := by
      rw [nlChoice_length, List.length_nil]; omega
    have hsNo' : NLBlockSteps P r B x (off + 1 + bYes.length + 1)
        ((off + 1 + bYes.length + 1) + ([] : List NLInstr).length) kNo
        (encodeCfg B r (off + 1 + bYes.length + 1) regs) cMid := by
      rwa [hCh_len]
    have hNoPres : ∀ j < r, decodeRegs B r cMid j = regs j := fun j hj => by
      rw [nlBlockSteps_preservesBelow (base := r) hB0 x (fun _ h => by cases h)
        (nlBlockAt_branch2_right hACh) hsNo' j hj, decodeRegs_encodeCfg hB0 r _ hvr]
    have hcMid_enc : cMid = encodeCfg B r (off + (nlChoice bYes []).length) (decodeRegs B r cMid) := by
      rw [← hpcCh]; exact (encodeCfg_decode hB0 r cMid).symm
    have hvrMid := validRegs_decodeRegs hB0 r cMid
    have hAInc := nlBlockAt_seq_right hAt
    rw [hcMid_enc] at hsInc
    have hrgOut := nlBlockSteps_inc_sound hB0 (by omega) hvrMid hAInc
      (by rw [nlScanReachFilterBody_length] at hEx; rw [nlChoice_length, List.length_nil]; omega)
      (by simpa only [List.length_singleton, Nat.add_assoc] using hsInc)
      (by rw [hpcOut, nlScanReachFilterBody_length]; rw [nlChoice_length, List.length_nil]; omega)
    rw [hrgOut]
    refine ⟨fun j hj hne => ?_, ?_, ?_, 0, 0, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_⟩
    · rw [updateReg_ne (by omega), hNoPres j (by omega), hBel j hj hne]
    · rw [updateReg_ne (by omega), hNoPres (base + 3) (by omega), hOne]
    · rw [updateReg_same (by omega), hNoPres rU (by omega), Nat.mod_eq_of_lt hU_succ_lt_B]
    · intro h0; cases hR : graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) (regs base)
      · simp
      · simp [hR] at h0
    · rw [updateReg_ne (by omega), hNoPres rSeen (by omega), Nat.add_zero]
    · rw [updateReg_ne (by omega), hNoPres rCnt (by omega), Nat.add_zero]

/-- Soundness of `nlScanReachFilterBlock`: if an exiting trace terminates when `regs[rKnown]`
equals the exact number of vertices reachable in `≤ regs[rLen]` steps, then `regs'[rCnt]` equals
`countNatLt (fun u => graphReachBool edge V len src u && q u) V` while preserving `< base` (`≠ rCnt`). -/
theorem nlScanReachFilterBlock_sound {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rKnown rCnt r B : Nat} {x : Word} {edge : Nat → Nat → Bool} {q : Nat → Bool}
    {P : List NLInstr} {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hmin : minBase ≤ base + 4) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hk : rKnown < base) (hc : rCnt < base)
    (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV) (hcK : rCnt ≠ rKnown)
    (hr : base + 4 + max (6 + eOracle.scratch) qOracle.scratch ≤ r)
    (hB_e : lsRegBound eOracle.minExp x.length ≤ B) (hB_q : lsRegBound qOracle.minExp x.length ≤ B)
    (hB2 : 2 ≤ B) (hvr : ValidRegs B r regs) (hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (hqAgree : ∀ rg u, (∀ j < base, j ≠ rCnt → rg j = regs j) → u < regs rV →
      qPred x rg u = q u)
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hKnown : regs rKnown = countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u) (regs rV))
    (hAt : NLBlockAt P off (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt))
    (hSteps : NLBlockSteps P r B x off
      (off + (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length) :
    let rg' := decodeRegs B r cOut
    rg' rCnt = countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u && q u) (regs rV) ∧
    ∀ j < base, j ≠ rCnt → rg' j = regs j := by
  have hB0 : 0 < B := by omega
  have hExit : off + (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length < P.length := by
    have hlt := nlBlockSteps_dst_lt hSteps
    have hpcLt : pcOf B r cOut < P.length := by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rwa [hpcOut] at hpcLt
  let rU := base; let rSeen := base + 1; let rOne := base + 3
  let bBody := nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt
  have hVBody : NLBlockValid (base + 4 + max (6 + eOracle.scratch) qOracle.scratch) 0 bBody :=
    nlScanReachFilterBody_valid eOracle qOracle hmin hs hl hv hc
  have hVWhile : NLBlockValid r 0 (nlWhileLt rU rV bBody) :=
    nlBlockValid_whileLt (by omega) (by omega) (by omega) (nlBlockValid_mono hr (Nat.le_refl 0) hVBody)
  have hVEnd : NLBlockValid r 0 (nlIfEq rSeen rKnown [] nlAbort) :=
    nlBlockValid_ifEq (by omega) (by omega) (by omega) (fun _ h => by cases h) (nlBlockValid_abort (by omega))
  have hpcOut' : pcOf B r cOut = off + (1 + (1 + (1 + (1 + ((nlWhileLt rU rV bBody).length +
      (nlIfEq rSeen rKnown [] nlAbort).length))))) := by
    rw [hpcOut, nlScanReachFilterBlock_length]; dsimp only [bBody]
    simp only [nlWhileLt_length, nlIfEq_length, nlAbort, List.length_singleton, List.length_nil]
    omega
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid r 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  obtain ⟨_, k1, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
          (nlBlockValid_seq hVWhile hVEnd))))
    hAt hSteps (pcOf_encodeCfg hB0 r _ _) (by simpa only [nlSeq_length, List.length_singleton] using hpcOut')
  have hrg1 := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlScanReachFilterBlock_length] at hExit; omega) hs1 hpc1
  let rg1 := updateReg r B regs rU 0; have hvr1 := validRegs_updateReg hB0 hvr rU 0
  have hc1Eq : c1 = encodeCfg B r (off + 1) rg1 := by
    dsimp only [rg1]; rw [← hrg1]; simp only [List.length_singleton] at hpc1; rw [← hpc1]
    exact (encodeCfg_decode hB0 r c1).symm
  have hA1 := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hA1; rw [hc1Eq] at hrest1
  obtain ⟨_, k2, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq hVWhile hVEnd)))
    hA1 hrest1 (pcOf_encodeCfg hB0 r _ _)
    (by simp only [nlSeq_length, List.length_singleton, Nat.add_assoc] at hpcOut' ⊢; exact hpcOut')
  have hrg2 := nlBlockSteps_setConst_sound hB0 (by omega) hvr1 (nlBlockAt_seq_left hA1)
    (by rw [nlScanReachFilterBlock_length] at hExit; omega) hs2 hpc2
  let rg2 := updateReg r B rg1 rSeen 0; have hvr2 := validRegs_updateReg hB0 hvr1 rSeen 0
  have hc2Eq : c2 = encodeCfg B r (off + 1 + 1) rg2 := by
    dsimp only [rg2]; rw [← hrg2]; simp only [List.length_singleton] at hpc2; rw [← hpc2]
    exact (encodeCfg_decode hB0 r c2).symm
  have hA2 := nlBlockAt_seq_right hA1; rw [List.length_singleton] at hA2; rw [hc2Eq] at hrest2
  obtain ⟨_, k3, c3, _, hs3, hpc3, hrest3⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq hVWhile hVEnd))
    hA2 (by rw [List.length_singleton] at hrest2; exact hrest2) (pcOf_encodeCfg hB0 r _ _)
    (by simp only [nlSeq_length, List.length_singleton, Nat.add_assoc] at hpcOut' ⊢; exact hpcOut')
  have hrg3 := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlScanReachFilterBlock_length] at hExit; omega) hs3 hpc3
  let rg3 := updateReg r B rg2 rOne 1; have hvr3 := validRegs_updateReg hB0 hvr2 rOne 1
  have hc3Eq : c3 = encodeCfg B r (off + 1 + 1 + 1) rg3 := by
    dsimp only [rg3]; rw [← hrg3]; simp only [List.length_singleton] at hpc3; rw [← hpc3]
    exact (encodeCfg_decode hB0 r c3).symm
  have hA3 := nlBlockAt_seq_right hA2; rw [List.length_singleton] at hA3; rw [hc3Eq] at hrest3
  obtain ⟨_, k4, c4, _, hs4, hpc4, hrest4⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq hVWhile hVEnd)
    hA3 (by rw [List.length_singleton] at hrest3; exact hrest3) (pcOf_encodeCfg hB0 r _ _)
    (by simp only [nlSeq_length, List.length_singleton, Nat.add_assoc] at hpcOut' ⊢; exact hpcOut')
  have hrg4 := nlBlockSteps_setConst_sound hB0 (by omega) hvr3 (nlBlockAt_seq_left hA3)
    (by rw [nlScanReachFilterBlock_length] at hExit; omega) hs4 hpc4
  let rg4 := updateReg r B rg3 rCnt 0; have hvr4 := validRegs_updateReg hB0 hvr3 rCnt 0
  have hc4Eq : c4 = encodeCfg B r (off + 1 + 1 + 1 + 1) rg4 := by
    dsimp only [rg4]; rw [← hrg4]; simp only [List.length_singleton] at hpc4; rw [← hpc4]
    exact (encodeCfg_decode hB0 r c4).symm
  have hA4 := nlBlockAt_seq_right hA3; rw [List.length_singleton] at hA4; rw [hc4Eq] at hrest4
  let offW := off + 1 + 1 + 1 + 1
  obtain ⟨k5, _, c5, _, hs5, hpc5, hrest5⟩ := nlBlockSteps_seq_split hB0 x hVWhile hVEnd
    hA4 (by rw [List.length_singleton] at hrest4; exact hrest4) (pcOf_encodeCfg hB0 r _ _)
    (by simp only [nlSeq_length, Nat.add_assoc] at hpcOut' ⊢; exact hpcOut')
  let reachP : Nat → Bool := fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u
  let Inv (rg : Nat → Nat) : Prop :=
    (∀ j < base, j ≠ rCnt → rg j = regs j) ∧ rg rOne = 1 ∧ rg rU ≤ regs rV ∧
    rg rSeen ≤ countNatLt reachP (rg rU) ∧
    rg rCnt ≤ countNatLt (fun u => reachP u && q u) (rg rU) ∧
    (rg rSeen = countNatLt reachP (rg rU) →
      rg rCnt = countNatLt (fun u => reachP u && q u) (rg rU))
  have hInv4 : Inv rg4 := by
    have hU4 : rg4 rU = 0 := by
      dsimp [rg4, rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hSeen4 : rg4 rSeen = 0 := by
      dsimp [rg4, rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_same (by omega), Nat.zero_mod]
    have hOne4 : rg4 rOne = 1 := by
      dsimp [rg4, rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega),
        Nat.mod_eq_of_lt hB2]
    have hCnt4 : rg4 rCnt = 0 := by dsimp [rg4]; rw [updateReg_same (by omega), Nat.zero_mod]
    refine ⟨fun j hj hne => by
      dsimp [rg4, rg3, rg2, rg1]; rw [updateReg_ne hne, updateReg_ne (by omega),
        updateReg_ne (by omega), updateReg_ne (by omega)],
      hOne4, by rw [hU4]; exact Nat.zero_le _, by rw [hU4, hSeen4]; exact Nat.zero_le _,
      by rw [hU4, hCnt4]; exact Nat.zero_le _, fun _ => by rw [hU4, hCnt4]; rfl⟩
  have hExW : offW + (nlWhileLt rU rV bBody).length < P.length := by
    rw [nlScanReachFilterBlock_length] at hExit
    dsimp only [offW, bBody]; simp only [nlWhileLt_length] at hExit ⊢; omega
  obtain ⟨hInv5, hge5⟩ := nlBlockSteps_whileLt_sound hB0 x (nlBlockValid_mono hr (Nat.le_refl _) hVBody)
    (nlBlockAt_seq_left hA4) hExW Inv (fun rg _ cMid hvrg hI hlt hsB hpcB => by
      obtain ⟨hBel, hOne, hULe, hSeenLe, hCntLe, hSeenEq⟩ := hI
      have hULt : rg rU < regs rV := by rwa [← hBel rV hv hcV.symm]
      have hSeenLeU : rg rSeen ≤ rg rU := Nat.le_trans hSeenLe (countNatLt_le _ _)
      have hCntLeU : rg rCnt ≤ rg rU := Nat.le_trans hCntLe (countNatLt_le _ _)
      obtain ⟨hBel', hOne', hU', dSeen, dCnt, hds, hdc, hdEq, hSeen', hCnt'⟩ :=
        nlScanReachFilterBody_sound eOracle qOracle hmin hs hl hv hc hcS hcL hcV hcK hr
          hB_e hB_q hB2 hvrg hBel hSrcLt hULt hVSq hSeenLeU hCntLeU hOne heAgree hqAgree hedge
          (nlBlockAt_whileLt_body (nlBlockAt_seq_left hA4))
          (by dsimp only [bBody] at hExW ⊢; rw [nlWhileLt_length] at hExW; omega) hsB hpcB
      have hr4 : base + 4 ≤ r := Nat.le_trans (Nat.le_add_right _ _) hr
      clear hr
      dsimp only [rU, rSeen, reachP] at hSeenLe hCntLe
      refine ⟨hBel', hOne', by dsimp only [rU] at hULt ⊢; rw [hU']; omega, ?_, ?_, ?_⟩
      · rw [hU', hSeen']; dsimp only [rU, countNatLt, reachP]
        rcases Bool.dichotomy (graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (rg base)) with hP | hP <;>
          simp only [hP, ↓reduceIte, Bool.false_eq_true] at hds ⊢ <;> omega
      · rw [hU', hCnt']; dsimp only [rU, countNatLt, reachP]
        rcases Bool.dichotomy (graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (rg base) && q (rg base))
            with hPQ | hPQ <;>
          simp only [hPQ, ↓reduceIte, Bool.false_eq_true] at hdc ⊢ <;> omega
      · intro hEq'
        rw [hU'] at hEq' ⊢
        rw [hSeen'] at hEq'; rw [hCnt']
        dsimp only [countNatLt, reachP] at hEq' ⊢
        dsimp only [rU, rSeen, reachP] at hSeenLe hSeenEq ⊢
        have h1 : rg (base + 1) =
            countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u) (rg base) := by
          omega
        have h2 : dSeen =
            (if graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (rg base) = true then 1 else 0) := by
          omega
        rw [hSeenEq h1, hdEq h2]) k5 rg4 c5 hvr4 hInv4 hs5 hpc5
  have hr4 : base + 4 ≤ r := Nat.le_trans (Nat.le_add_right _ _) hr
  clear hr
  obtain ⟨hBel5, _, hULe5, hSeenLe5, _, hSeenEq5⟩ := hInv5
  have hU5 : decodeRegs B r c5 rU = regs rV := by
    rw [hBel5 rV hv hcV.symm] at hge5; exact Nat.le_antisymm hULe5 (Nat.not_lt.mp hge5)
  have hc5_eq : c5 = encodeCfg B r (offW + (nlWhileLt rU rV bBody).length) (decodeRegs B r c5) := by
    rw [← hpc5]; exact (encodeCfg_decode hB0 r c5).symm
  have hAEnd : NLBlockAt P (offW + (nlWhileLt rU rV bBody).length) (nlIfEq rSeen rKnown [] nlAbort) :=
    nlBlockAt_seq_right hA4
  rw [hc5_eq] at hrest5
  have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x (fun _ h => by cases h) (nlBlockValid_abort (by omega))
    hAEnd (validRegs_decodeRegs hB0 r c5) hrest5
    (by rw [hpcOut']; dsimp only [offW]; omega)
  rcases Decidable.em (decodeRegs B r c5 rSeen = decodeRegs B r c5 rKnown) with heq | hne
  · obtain ⟨_, cM, hsM, hpcM, hEqM⟩ := hIf.1 heq
    have hsEmpty := nlBlockSteps_preservesBelow (base := r) hB0 x (fun _ h => by cases h)
      (nlBlockAt_branch2_left hAEnd) hsM
    have hSeen_final : decodeRegs B r c5 rSeen = countNatLt reachP (regs rV) := by
      rw [heq, hBel5 rKnown hk hcK.symm, hKnown]
    have hCnt_final := hSeenEq5 (by rw [← hU5] at hSeen_final; exact hSeen_final)
    rw [hU5] at hCnt_final
    have hvr5 := validRegs_decodeRegs hB0 r c5
    refine ⟨?_, fun j hj hne => ?_⟩
    · rw [hEqM, hsEmpty rCnt (by omega), decodeRegs_encodeCfg hB0 r _ hvr5]; exact hCnt_final
    · rw [hEqM, hsEmpty j (by omega), decodeRegs_encodeCfg hB0 r _ hvr5, hBel5 j hj hne]
  · obtain ⟨kE, hsE⟩ := hIf.2 hne
    have hEndAb : (offW + (nlWhileLt rU rV bBody).length + 1 + ([] : List NLInstr).length + 1) + nlAbort.length =
        offW + (nlWhileLt rU rV bBody).length + (nlIfEq rSeen rKnown [] nlAbort).length := by
      rw [nlIfEq_length, List.length_nil]; omega
    have hsE' : NLBlockSteps P r B x
        (offW + (nlWhileLt rU rV bBody).length + 1 + ([] : List NLInstr).length + 1)
        ((offW + (nlWhileLt rU rV bBody).length + 1 + ([] : List NLInstr).length + 1) + nlAbort.length)
        kE (encodeCfg B r (offW + (nlWhileLt rU rV bBody).length + 1 + ([] : List NLInstr).length + 1)
          (decodeRegs B r c5)) cOut := by
      rw [hEndAb]; exact hsE
    exact False.elim (nlBlockSteps_abort_false hB0 x (nlBlockAt_branch2_right hAEnd) hsE'
      (pcOf_encodeCfg hB0 r _ _)
      (by rw [hpcOut', hEndAb]; dsimp only [offW, nlIfEq]; rw [nlBranch2_length, List.length_nil]; omega))

private theorem nlScanYesBranch_complete {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rCnt r B : Nat} {x : Word} {edge : Nat → Nat → Bool} {q : Nat → Bool}
    {P : List NLInstr} {off : Nat} {regs regs0 : Nat → Nat}
    (hmin : minBase ≤ base + 4) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hc : rCnt < base) (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV)
    (hr : base + 4 + max (6 + eOracle.scratch) qOracle.scratch ≤ r)
    (hB_e : lsRegBound eOracle.minExp x.length ≤ B) (hB_q : lsRegBound qOracle.minExp x.length ≤ B)
    (hB2 : 2 ≤ B) (hvr : ValidRegs B r regs)
    (hBel : ∀ j < base, j ≠ rCnt → regs j = regs0 j)
    (hULt : regs base < regs0 rV) (hVSq : regs0 rV * regs0 rV < B)
    (hSeenLt : regs (base + 1) + 1 < B) (hCntLt : regs rCnt + 1 < B) (hOne : regs (base + 3) = 1)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → idx < regs0 rV * regs0 rV →
      ePred x rg idx = edge (idx / regs0 rV) (idx % regs0 rV))
    (hqAgree : ∀ rg u, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → u < regs0 rV →
      qPred x rg u = q u)
    (hedge : ∀ u v, u < regs0 rV → edge u v = true → v < regs0 rV)
    (hReach : GraphReachIn edge (regs0 rV) (regs0 rLen) (regs0 rSrc) (regs base))
    (hAt : NLBlockAt P off (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt))
    (hEx : off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length) rg') ∧
      ValidRegs B r rg' ∧
      (∀ j < base, j ≠ rCnt → rg' j = regs0 j) ∧
      rg' base = regs base ∧ rg' (base + 3) = 1 ∧
      rg' (base + 1) = regs (base + 1) + 1 ∧
      rg' rCnt = regs rCnt + (if q (regs base) then 1 else 0) := by
  have hB0 : 0 < B := by omega
  let rU := base; let rSeen := base + 1; let rBit := base + 2; let rOne := base + 3
  let subBase := base + 4
  let bVR := nlVerifyReachBlock eOracle subBase rSrc rU rLen rV
  let bQ := qOracle.build subBase rU rBit
  let bIf := nlIfEq rBit rOne [.det (.inc rCnt 1)] []
  have hVReq : regs rV = regs0 rV := hBel rV hv hcV.symm
  have hLeneq : regs rLen = regs0 rLen := hBel rLen hl hcL.symm
  have hSrceq : regs rSrc = regs0 rSrc := hBel rSrc hs hcS.symm
  obtain ⟨kVR, rg1', hsVR, hvr1', hBel1'⟩ := nlVerifyReachBlock_complete eOracle (base := subBase)
    (rSrc := rSrc) (rTgt := rU) (rLen := rLen) (rV := rV) (by omega) (by omega) (by omega) (by omega)
    (by omega) hB_e hB2 hvr (by rw [hVReq]; exact hVSq)
    (fun rg0 idx hrg0 hidx => by
      rw [hVReq]
      exact heAgree rg0 idx (fun j hj hne => by rw [hrg0 j (by omega), hBel j hj hne])
        (by rw [← hVReq]; exact hidx))
    (fun u v hu huv => by rw [hVReq] at hu ⊢; exact hedge u v hu huv)
    (nlBlockAt_seq_left hAt)
    (by rw [nlScanYesBranch_length] at hEx; dsimp only [bVR, subBase, rU]; omega)
    (by rw [hVReq, hLeneq, hSrceq]; exact hReach)
  have hA1' : NLBlockAt P (off + bVR.length) (nlSeq bQ (nlSeq bIf [.det (.inc rSeen 1)])) :=
    nlBlockAt_seq_right hAt
  obtain ⟨kQ, rg2', hsQ, hvr2', ⟨rgQ, hEqQ, hBitQ⟩, hPresQ⟩ := qOracle.complete subBase rU rBit r B x P _ rg1'
    hmin (by omega) (by omega) (by omega) hB_q hvr1'
    (by rw [hBel1' rU (by omega), hBel1' rV (by omega), hVReq]; exact hULt)
    (by rw [hBel1' rV (by omega), hVReq]; exact hVSq)
    (nlBlockAt_seq_left hA1')
    (by rw [nlScanYesBranch_length] at hEx; dsimp only [bVR, subBase, rU, rBit]; omega)
  have hrgQ_agree : ∀ j < base, j ≠ rCnt → rgQ j = regs0 j := fun j hj hne => by
    rw [hEqQ j (by omega), hBel1' j (by omega), hBel j hj hne]
  have hBitQ' : rg2' rBit = (if q (regs rU) then 1 else 0) := by
    rw [hBitQ, hBel1' rU (by omega), hqAgree rgQ (regs rU) hrgQ_agree hULt]
  have hrg2_base : ∀ j < base + 2, rg2' j = regs j := fun j hj => by
    rw [hPresQ j (by omega) (by omega), hBel1' j (by omega)]
  have hrg2_one : rg2' rOne = 1 := by
    rw [hPresQ rOne (by omega) (by omega), hBel1' rOne (by omega), hOne]
  have hA2' : NLBlockAt P (off + bVR.length + bQ.length) (nlSeq bIf [.det (.inc rSeen 1)]) :=
    nlBlockAt_seq_right hA1'
  have hEx2' : off + bVR.length + bQ.length + bIf.length < P.length := by
    rw [nlScanYesBranch_length] at hEx; dsimp only [bVR, bQ, bIf, subBase, rU, rBit, rOne]
    rw [nlIfEq_length]; simp; omega
  obtain ⟨kIf, rg3', hsIf, hvr3', hrg3'_spec⟩ :
      ∃ kIf rg3', NLBlockSteps P r B x (off + bVR.length + bQ.length)
        (off + bVR.length + bQ.length + bIf.length) kIf
        (encodeCfg B r (off + bVR.length + bQ.length) rg2')
        (encodeCfg B r (off + bVR.length + bQ.length + bIf.length) rg3') ∧
      ValidRegs B r rg3' ∧
      (rg3' rCnt = regs rCnt + (if q (regs rU) then 1 else 0) ∧
       rg3' rSeen = regs rSeen ∧ rg3' rU = regs rU ∧ rg3' rOne = 1 ∧
       ∀ j < base, j ≠ rCnt → rg3' j = regs0 j) := by
    rcases Bool.dichotomy (q (regs rU)) with hqF | hqT
    · have hne : rg2' rBit ≠ rg2' rOne := by rw [hBitQ', hqF, hrg2_one]; simp
      have hEmpty : NLBlockSteps P r B x (off + bVR.length + bQ.length + 1 + 1 + 1)
          (off + bVR.length + bQ.length + bIf.length) 0
          (encodeCfg B r (off + bVR.length + bQ.length + 1 + 1 + 1) rg2')
          (encodeCfg B r (off + bVR.length + bQ.length + bIf.length) rg2') := by
        have he : off + bVR.length + bQ.length + 1 + 1 + 1 =
            off + bVR.length + bQ.length + bIf.length := by
          dsimp only [bIf]; rw [nlIfEq_length, List.length_singleton, List.length_nil]
        rw [he]; exact .refl (encodeCfg_lt hB0 (by rw [← he]; omega) rg2')
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr2' (nlBlockAt_seq_left hA2') hEx2' hne
        (by simpa only [List.length_singleton] using hEmpty)
      refine ⟨kIf, rg2', hsIf, hvr2', ?_, hrg2_base rSeen (by omega), hrg2_base rU (by omega), hrg2_one,
        fun j hj hne => by rw [hrg2_base j (by omega), hBel j hj hne]⟩
      rw [hqF, hrg2_base rCnt (by omega)]; simp
    · have heq : rg2' rBit = rg2' rOne := by rw [hBitQ', hqT, hrg2_one]; simp
      obtain ⟨kInc, hsInc⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvr2'
        (nlBlockAt_branch2_left (nlBlockAt_seq_left hA2'))
        (by dsimp only [bIf, rBit, rOne] at hEx2'
            rw [nlIfEq_length, List.length_singleton, List.length_nil] at hEx2'; omega)
      let rg3' := updateReg r B rg2' rCnt (rg2' rCnt + 1)
      have hvr3' := validRegs_updateReg hB0 hvr2' rCnt (rg2' rCnt + 1)
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr2' (nlBlockAt_seq_left hA2') hEx2' heq
        (by simpa only [List.length_singleton] using hsInc) (pcOf_encodeCfg hB0 r _ _)
      rw [decodeRegs_encodeCfg hB0 r _ hvr3'] at hsIf
      refine ⟨kIf, rg3', hsIf, hvr3', ?_, ?_, ?_, ?_, fun j hj hne => ?_⟩
      · dsimp [rg3']; rw [updateReg_same (by omega), hrg2_base rCnt (by omega), hqT]
        simp only [↓reduceIte]; exact Nat.mod_eq_of_lt hCntLt
      · dsimp [rg3']; rw [updateReg_ne (by omega), hrg2_base rSeen (by omega)]
      · dsimp [rg3']; rw [updateReg_ne (by omega), hrg2_base rU (by omega)]
      · dsimp [rg3']; rw [updateReg_ne (by omega), hrg2_one]
      · dsimp [rg3']; rw [updateReg_ne hne, hrg2_base j (by omega), hBel j hj hne]
  have hA3' : NLBlockAt P (off + bVR.length + bQ.length + bIf.length) [.det (.inc rSeen 1)] :=
    nlBlockAt_seq_right hA2'
  obtain ⟨kSeen, hsSeen⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvr3' hA3'
    (by rw [nlScanYesBranch_length] at hEx; dsimp only [bVR, bQ, bIf, subBase, rU, rBit, rOne]
        rw [nlIfEq_length]; simp; omega)
  let rg4' := updateReg r B rg3' rSeen (rg3' rSeen + 1)
  have hvr4' := validRegs_updateReg hB0 hvr3' rSeen (rg3' rSeen + 1)
  have hsYes := nlBlockSteps_seq (b₁ := bVR) (b₂ := nlSeq bQ (nlSeq bIf [.det (.inc rSeen 1)]))
    hsVR (nlBlockSteps_seq (b₁ := bQ) (b₂ := nlSeq bIf [.det (.inc rSeen 1)])
      hsQ (nlBlockSteps_seq (b₁ := bIf) (b₂ := [.det (.inc rSeen 1)]) hsIf hsSeen))
  have hEndY : off + (bVR.length + (bQ.length + (bIf.length + 1))) =
      off + (nlScanYesBranch eOracle qOracle base rSrc rLen rCnt).length := by
    rw [nlScanYesBranch_length]; dsimp only [bVR, bQ, bIf, subBase, rU, rBit, rOne]
    rw [nlIfEq_length]; simp; omega
  rw [show off + bVR.length + bQ.length + bIf.length + 1 =
      off + (bVR.length + (bQ.length + (bIf.length + 1))) by omega] at hsYes
  rw [hEndY] at hsYes
  refine ⟨_, rg4', by simpa only [nlScanYesBranch, nlSeq_length, Nat.add_assoc] using hsYes, hvr4',
    fun j hj hne => by dsimp [rg4']; rw [updateReg_ne (by omega)]; exact hrg3'_spec.2.2.2.2 j hj hne,
    by dsimp [rg4']; rw [updateReg_ne (by omega), hrg3'_spec.2.2.1],
    by dsimp [rg4']; rw [updateReg_ne (by omega), hrg3'_spec.2.2.2.1],
    by dsimp [rg4']; rw [updateReg_same (by omega), hrg3'_spec.2.1, Nat.mod_eq_of_lt hSeenLt],
    by dsimp [rg4']; rw [updateReg_ne (by omega), hrg3'_spec.1]⟩

private theorem nlScanReachFilterBody_complete {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rCnt r B : Nat} {x : Word} {edge : Nat → Nat → Bool} {q : Nat → Bool}
    {P : List NLInstr} {offB : Nat} {rg regs0 : Nat → Nat}
    (hmin : minBase ≤ base + 4) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hc : rCnt < base) (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV)
    (hr : base + 4 + max (6 + eOracle.scratch) qOracle.scratch ≤ r)
    (hB_e : lsRegBound eOracle.minExp x.length ≤ B) (hB_q : lsRegBound qOracle.minExp x.length ≤ B)
    (hB2 : 2 ≤ B) (hvrg : ValidRegs B r rg)
    (hBel : ∀ j < base, j ≠ rCnt → rg j = regs0 j)
    (hULt : rg base < regs0 rV) (hVSq : regs0 rV * regs0 rV < B)
    (hSeenLtB : rg (base + 1) + 1 < B) (hCntLtB : rg rCnt + 1 < B) (hOne : rg (base + 3) = 1)
    (hSeenEq : rg (base + 1) =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) u) (rg base))
    (hCntEq : rg rCnt =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) u && q u) (rg base))
    (hULtB : rg base + 1 < B)
    (heAgree : ∀ rg' idx, (∀ j < base, j ≠ rCnt → rg' j = regs0 j) → idx < regs0 rV * regs0 rV →
      ePred x rg' idx = edge (idx / regs0 rV) (idx % regs0 rV))
    (hqAgree : ∀ rg' u, (∀ j < base, j ≠ rCnt → rg' j = regs0 j) → u < regs0 rV →
      qPred x rg' u = q u)
    (hedge : ∀ u v, u < regs0 rV → edge u v = true → v < regs0 rV)
    (hAB : NLBlockAt P offB (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt))
    (hExB : offB + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x offB
        (offB + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length) k
        (encodeCfg B r offB rg)
        (encodeCfg B r (offB + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length) rg') ∧
      ValidRegs B r rg' ∧
      (∀ j < base, j ≠ rCnt → rg' j = regs0 j) ∧
      rg' (base + 3) = 1 ∧
      rg' base = rg base + 1 ∧
      rg' (base + 1) =
        countNatLt (fun u => graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) u) (rg base + 1) ∧
      rg' rCnt =
        countNatLt (fun u => graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) u && q u)
          (rg base + 1) := by
  have hB0 : 0 < B := by omega
  let rU := base; let rSeen := base + 1; let rOne := base + 3
  let bYes := nlScanYesBranch eOracle qOracle base rSrc rLen rCnt
  let bBody := nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt
  let reachP : Nat → Bool := fun u => graphReachBool edge (regs0 rV) (regs0 rLen) (regs0 rSrc) u
  have hACh : NLBlockAt P offB (nlChoice bYes []) := nlBlockAt_seq_left hAB
  have hExCh : offB + (nlChoice bYes []).length < P.length := by
    dsimp only [bYes]; rw [nlScanReachFilterBody_length] at hExB; rw [nlChoice_length, List.length_nil]; omega
  rcases Bool.dichotomy (reachP (rg rU)) with hRF | hRT
  · obtain ⟨kCh, hsCh⟩ : ∃ kCh, NLBlockSteps P r B x offB (offB + (nlChoice bYes []).length) kCh
        (encodeCfg B r offB rg) (encodeCfg B r (offB + (nlChoice bYes []).length) rg) := by
      have hEnd0 : offB + 1 + bYes.length + 1 = offB + (nlChoice bYes []).length := by
        rw [nlChoice_length, List.length_nil]; omega
      have hRfl : NLBlockSteps P r B x (offB + 1 + bYes.length + 1) (offB + (nlChoice bYes []).length) 0
          (encodeCfg B r (offB + 1 + bYes.length + 1) rg)
          (encodeCfg B r (offB + (nlChoice bYes []).length) rg) := by
        rw [← hEnd0]; exact .refl (encodeCfg_lt hB0 (by rw [hEnd0]; exact hExCh) rg)
      exact nlBlockSteps_choice_complete_right hB0 hvrg hACh hExCh hRfl
    have hAInc := nlBlockAt_seq_right hAB
    obtain ⟨kI, hsI⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvrg hAInc
      (by rw [nlScanReachFilterBody_length] at hExB; rw [nlChoice_length, List.length_nil]; omega)
    have hsAll := nlBlockSteps_seq (b₁ := nlChoice bYes []) (b₂ := [.det (.inc rU 1)]) hsCh hsI
    let rg' := updateReg r B rg rU (rg rU + 1); have hvr' := validRegs_updateReg hB0 hvrg rU (rg rU + 1)
    have hU' : rg' rU = rg rU + 1 := by dsimp [rg']; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hULtB]
    have hEndB : offB + (nlChoice bYes []).length + 1 = offB + bBody.length := by
      dsimp only [bBody, bYes]; rw [nlScanReachFilterBody, nlSeq_length, List.length_singleton]; omega
    rw [hEndB] at hsAll
    refine ⟨kCh + kI, rg', hsAll, hvr',
      fun j hj hne => by dsimp [rg']; rw [updateReg_ne (by omega), hBel j hj hne],
      by dsimp [rg']; rw [updateReg_ne (by omega), hOne], hU', ?_, ?_⟩
    · dsimp only [rg']; rw [updateReg_ne (by omega), hSeenEq]
      dsimp only [rU, countNatLt, reachP] at hRF ⊢; simp only [hRF]; rfl
    · dsimp only [rg']; rw [updateReg_ne (by omega), hCntEq]
      dsimp only [rU, countNatLt, reachP] at hRF ⊢; simp only [hRF, Bool.false_and]; rfl
  · have hReachU : GraphReachIn edge (regs0 rV) (regs0 rLen) (regs0 rSrc) (rg rU) :=
      (graphReachBool_eq_true_iff edge (regs0 rV) hedge (regs0 rSrc) (regs0 rLen) (rg rU)).mp hRT
    obtain ⟨kYes, rg4', hsYes, hvr4', hBelY, hUY, hOneY, hSeenY, hCntY⟩ :=
      nlScanYesBranch_complete (eOracle := eOracle) (qOracle := qOracle)
        hmin hs hl hv hc hcS hcL hcV hr hB_e hB_q hB2
        hvrg hBel hULt hVSq hSeenLtB hCntLtB hOne heAgree hqAgree hedge hReachU
        (nlBlockAt_branch2_left hACh) (by dsimp only [bYes] at hExCh; rw [nlChoice_length] at hExCh; omega)
    have hpcYes : pcOf B r (encodeCfg B r (offB + 1 + bYes.length) rg4') = offB + 1 + bYes.length :=
      pcOf_encodeCfg hB0 r _ _
    obtain ⟨kCh, hsCh⟩ := nlBlockSteps_choice_complete_left hB0 hvrg hACh hExCh hsYes hpcYes
    rw [decodeRegs_encodeCfg hB0 r _ hvr4'] at hsCh
    have hAInc : NLBlockAt P (offB + (nlChoice bYes []).length) [.det (.inc rU 1)] :=
      nlBlockAt_seq_right hAB
    obtain ⟨kU, hsU⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvr4' hAInc
      (by rw [nlScanReachFilterBody_length] at hExB; dsimp only [bYes]; rw [nlChoice_length, List.length_nil]; omega)
    let rg5' := updateReg r B rg4' rU (rg4' rU + 1)
    have hvr5' := validRegs_updateReg hB0 hvr4' rU (rg4' rU + 1)
    have hsAll := nlBlockSteps_seq (b₁ := nlChoice bYes []) (b₂ := [.det (.inc rU 1)]) hsCh hsU
    have hU' : rg5' rU = rg rU + 1 := by
      dsimp [rg5']; rw [updateReg_same (by omega), hUY, Nat.mod_eq_of_lt hULtB]
    have hEndB : offB + (nlChoice bYes []).length + 1 = offB + bBody.length := by
      dsimp only [bBody, bYes]; rw [nlScanReachFilterBody, nlSeq_length, List.length_singleton]; omega
    rw [hEndB] at hsAll
    refine ⟨kCh + kU, rg5', hsAll, hvr5',
      fun j hj hne => by dsimp [rg5']; rw [updateReg_ne (by omega)]; exact hBelY j hj hne,
      by dsimp [rg5']; rw [updateReg_ne (by omega), hOneY], hU', ?_, ?_⟩
    · dsimp only [rg5']; rw [updateReg_ne (by omega), hSeenY, hSeenEq]
      dsimp only [rU, countNatLt, reachP] at hRT ⊢; simp only [hRT]; rfl
    · dsimp only [rg5']; rw [updateReg_ne (by omega), hCntY, hCntEq]
      dsimp only [rU, countNatLt, reachP] at hRT ⊢; simp only [hRT, Bool.true_and]

private theorem nlScanReachFilterShell_complete {P : List NLInstr} {r base rV rKnown rCnt B off : Nat}
    {x : Word} {body : List NLInstr}
    (hv : rV < base) (hk : rKnown < base) (hc : rCnt < base)
    (hcV : rCnt ≠ rV) (hcK : rCnt ≠ rKnown) (hr : base + 4 ≤ r) (hB2 : 2 ≤ B)
    {regs : Nat → Nat} (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off
      (nlSeq [.det (.setConst base 0 1)]
        (nlSeq [.det (.setConst (base + 1) 0 1)]
          (nlSeq [.det (.setConst (base + 3) 1 1)]
            (nlSeq [.det (.setConst rCnt 0 1)]
              (nlSeq (nlWhileLt base rV body) (nlIfEq (base + 1) rKnown [] nlAbort)))))))
    (hEx : off + (9 + body.length) < P.length)
    (Inv : (Nat → Nat) → Prop)
    (hInv0 : Inv (updateReg r B (updateReg r B (updateReg r B (updateReg r B regs base 0)
      (base + 1) 0) (base + 3) 1) rCnt 0))
    (hStep : ∀ rg, ValidRegs B r rg → Inv rg → rg base < rg rV →
      ∃ k1 rg', NLBlockSteps P r B x (off + 4 + 1) (off + 4 + 1 + body.length) k1
        (encodeCfg B r (off + 4 + 1) rg) (encodeCfg B r (off + 4 + 1 + body.length) rg') ∧
        ValidRegs B r rg' ∧ Inv rg' ∧ rg' rV - rg' base < rg rV - rg base)
    (hEndVr : ∀ rg, Inv rg → ValidRegs B r rg)
    (hEndBel : ∀ rg, Inv rg → ∀ j < base, j ≠ rCnt → rg j = regs j)
    (hEndULe : ∀ rg, Inv rg → rg base ≤ regs rV)
    (hEndSeen : ∀ rg, Inv rg → rg base = regs rV → rg (base + 1) = regs rKnown) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (9 + body.length)) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (9 + body.length)) rg') ∧
      ValidRegs B r rg' ∧ Inv rg' ∧ rg' base = regs rV := by
  have hB0 : 0 < B := by omega
  let rU := base; let rSeen := base + 1; let rOne := base + 3
  have hBlockLen :
      (nlSeq [.det (.setConst rU 0 1)]
        (nlSeq [.det (.setConst rSeen 0 1)]
          (nlSeq [.det (.setConst rOne 1 1)]
            (nlSeq [.det (.setConst rCnt 0 1)]
              (nlSeq (nlWhileLt rU rV body) (nlIfEq rSeen rKnown [] nlAbort)))))).length =
      9 + body.length := by
    rw [nlSeq_length, nlSeq_length, nlSeq_length, nlSeq_length, nlSeq_length,
      nlWhileLt_length, nlIfEq_length, nlAbort]
    simp only [List.length_singleton, List.length_nil]; omega
  obtain ⟨k1, hs1⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_seq_left hAt) (by omega)
  let rg1 := updateReg r B regs rU 0; have hvr1 := validRegs_updateReg hB0 hvr rU 0
  have hA1 := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
  obtain ⟨k2, hs2⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr1 (nlBlockAt_seq_left hA1) (by omega)
  let rg2 := updateReg r B rg1 rSeen 0; have hvr2 := validRegs_updateReg hB0 hvr1 rSeen 0
  have hA2 := nlBlockAt_seq_right hA1; rw [List.length_singleton] at hA2
  obtain ⟨k3, hs3⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2) (by omega)
  let rg3 := updateReg r B rg2 rOne 1; have hvr3 := validRegs_updateReg hB0 hvr2 rOne 1
  have hA3 := nlBlockAt_seq_right hA2; rw [List.length_singleton] at hA3
  obtain ⟨k4, hs4⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr3 (nlBlockAt_seq_left hA3) (by omega)
  let rg4 := updateReg r B rg3 rCnt 0; have hvr4 := validRegs_updateReg hB0 hvr3 rCnt 0
  have hA4 := nlBlockAt_seq_right hA3; rw [List.length_singleton] at hA4
  let offW := off + 1 + 1 + 1 + 1
  have hExW : offW + (nlWhileLt rU rV body).length < P.length := by
    dsimp only [offW]; rw [nlWhileLt_length]; omega
  have hA4' : NLBlockAt P offW (nlWhileLt rU rV body) := nlBlockAt_seq_left hA4
  obtain ⟨kW, rg5, hsW, hInv5, hge5⟩ := nlBlockSteps_whileLt_complete hB0 x hA4' hExW Inv
    (fun rg _ hI hlt => hStep rg ‹_› hI hlt) rg4 hvr4 hInv0
  have hvr5 := hEndVr rg5 hInv5
  have hBel5 := hEndBel rg5 hInv5
  have hULe5 := hEndULe rg5 hInv5
  have hU5 : rg5 rU = regs rV :=
    Nat.le_antisymm hULe5 (Nat.not_lt.mp (by rwa [hBel5 rV hv hcV.symm] at hge5))
  have hAEnd : NLBlockAt P (offW + (nlWhileLt rU rV body).length) (nlIfEq rSeen rKnown [] nlAbort) :=
    nlBlockAt_seq_right hA4
  have hExEnd : (offW + (nlWhileLt rU rV body).length) + (nlIfEq rSeen rKnown [] nlAbort).length < P.length := by
    dsimp only [offW, rU]; rw [nlWhileLt_length, nlIfEq_length, nlAbort, List.length_singleton, List.length_nil]
    omega
  have hSeenKnown : rg5 rSeen = rg5 rKnown := by
    rw [hEndSeen rg5 hInv5 hU5, hBel5 rKnown hk hcK.symm]
  obtain ⟨kEnd, hsEnd⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr5 hAEnd hExEnd hSeenKnown
    (.refl (encodeCfg_lt hB0
      (by rw [nlIfEq_length, nlAbort, List.length_singleton, List.length_nil] at hExEnd; omega) rg5))
    (pcOf_encodeCfg hB0 r _ _)
  rw [decodeRegs_encodeCfg hB0 r _ hvr5] at hsEnd
  have hsWE := nlBlockSteps_seq (b₁ := nlWhileLt rU rV body) (b₂ := nlIfEq rSeen rKnown [] nlAbort) hsW hsEnd
  have hs4WE := nlBlockSteps_seq (b₁ := [.det (.setConst rCnt 0 1)])
    (b₂ := nlSeq (nlWhileLt rU rV body) (nlIfEq rSeen rKnown [] nlAbort)) hs4 hsWE
  have hs34WE := nlBlockSteps_seq (b₁ := [.det (.setConst rOne 1 1)])
    (b₂ := nlSeq [.det (.setConst rCnt 0 1)] (nlSeq (nlWhileLt rU rV body) (nlIfEq rSeen rKnown [] nlAbort)))
    hs3 hs4WE
  have hs234WE := nlBlockSteps_seq (b₁ := [.det (.setConst rSeen 0 1)])
    (b₂ := nlSeq [.det (.setConst rOne 1 1)] (nlSeq [.det (.setConst rCnt 0 1)]
      (nlSeq (nlWhileLt rU rV body) (nlIfEq rSeen rKnown [] nlAbort)))) hs2 hs34WE
  have hsAll := nlBlockSteps_seq (b₁ := [.det (.setConst rU 0 1)])
    (b₂ := nlSeq [.det (.setConst rSeen 0 1)] (nlSeq [.det (.setConst rOne 1 1)]
      (nlSeq [.det (.setConst rCnt 0 1)] (nlSeq (nlWhileLt rU rV body) (nlIfEq rSeen rKnown [] nlAbort)))))
    hs1 hs234WE
  have hEndEq : offW + (nlWhileLt rU rV body).length + (nlIfEq rSeen rKnown [] nlAbort).length =
      off + (9 + body.length) := by
    dsimp only [offW, rU]; rw [nlWhileLt_length, nlIfEq_length, nlAbort, List.length_singleton, List.length_nil]
    omega
  rw [hBlockLen, hEndEq] at hsAll
  exact ⟨_, rg5, hsAll, hvr5, hInv5, hU5⟩

/-- Completeness of `nlScanReachFilterBlock`. -/
theorem nlScanReachFilterBlock_complete {ePred qPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (qOracle : NLVertexOracle minBase rV qPred)
    {base rSrc rLen rKnown rCnt r B : Nat} {x : Word} {edge : Nat → Nat → Bool} {q : Nat → Bool}
    {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hmin : minBase ≤ base + 4) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hk : rKnown < base) (hc : rCnt < base)
    (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV) (hcK : rCnt ≠ rKnown)
    (hr : base + 4 + max (6 + eOracle.scratch) qOracle.scratch ≤ r)
    (hB_e : lsRegBound eOracle.minExp x.length ≤ B) (hB_q : lsRegBound qOracle.minExp x.length ≤ B)
    (hB2 : 2 ≤ B) (hvr : ValidRegs B r regs) (_hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (hqAgree : ∀ rg u, (∀ j < base, j ≠ rCnt → rg j = regs j) → u < regs rV →
      qPred x rg u = q u)
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hKnown : regs rKnown = countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u) (regs rV))
    (hAt : NLBlockAt P off (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt))
    (hEx : off + (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off
        (off + (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlScanReachFilterBlock eOracle qOracle base rSrc rLen rKnown rCnt).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' rCnt = countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u && q u) (regs rV) ∧
      ∀ j < base, j ≠ rCnt → rg' j = regs j := by
  have hB0 : 0 < B := by omega
  let rU := base; let rSeen := base + 1; let rOne := base + 3
  let reachP : Nat → Bool := fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u
  let Inv (rg : Nat → Nat) : Prop :=
    ValidRegs B r rg ∧ (∀ j < base, j ≠ rCnt → rg j = regs j) ∧ rg rOne = 1 ∧ rg rU ≤ regs rV ∧
    rg rSeen = countNatLt reachP (rg rU) ∧
    rg rCnt = countNatLt (fun u => reachP u && q u) (rg rU)
  have hEx' : off + (9 + (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt).length) < P.length := by
    rwa [← nlScanReachFilterBlock_length]
  have hInv0 : Inv (updateReg r B (updateReg r B (updateReg r B (updateReg r B regs base 0)
      (base + 1) 0) (base + 3) 1) rCnt 0) := by
    have hr1 : base + 4 ≤ r := Nat.le_trans (Nat.le_add_right _ _) hr
    have hvr1 := validRegs_updateReg hB0 hvr base 0
    have hvr2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hvr3 := validRegs_updateReg hB0 hvr2 (base + 3) 1
    have hvr4 := validRegs_updateReg hB0 hvr3 rCnt 0
    have hU4 : updateReg r B (updateReg r B (updateReg r B (updateReg r B regs base 0)
        (base + 1) 0) (base + 3) 1) rCnt 0 rU = 0 := by
      dsimp [rU]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hSeen4 : updateReg r B (updateReg r B (updateReg r B (updateReg r B regs base 0)
        (base + 1) 0) (base + 3) 1) rCnt 0 rSeen = 0 := by
      dsimp [rSeen]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_same (by omega), Nat.zero_mod]
    have hOne4 : updateReg r B (updateReg r B (updateReg r B (updateReg r B regs base 0)
        (base + 1) 0) (base + 3) 1) rCnt 0 rOne = 1 := by
      dsimp [rOne]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
    have hCnt4 : updateReg r B (updateReg r B (updateReg r B (updateReg r B regs base 0)
        (base + 1) 0) (base + 3) 1) rCnt 0 rCnt = 0 := by
      rw [updateReg_same (by omega), Nat.zero_mod]
    exact ⟨hvr4, fun j hj hne => by
        rw [updateReg_ne hne, updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)],
      hOne4, by rw [hU4]; exact Nat.zero_le _, by rw [hU4, hSeen4]; rfl, by rw [hU4, hCnt4]; rfl⟩
  obtain ⟨k, rg5, hs, hvr5, hInv5, hU5⟩ := nlScanReachFilterShell_complete
    (body := nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt)
    hv hk hc hcV hcK (Nat.le_trans (Nat.le_add_right _ _) hr) hB2 hvr hAt hEx' Inv hInv0
    (fun rg hvrg hI hlt => by
      obtain ⟨_, hBel, hOne, hULe, hSeenEq, hCntEq⟩ := hI
      have hULt : rg base < regs rV := by rwa [← hBel rV hv hcV.symm]
      have hSeenLtB : rg (base + 1) + 1 < B := by
        have := countNatLt_le reachP (rg base); dsimp only [rSeen, rU] at hSeenEq; rw [← hSeenEq] at this
        have := (hvr rV).1 (by omega); omega
      have hCntLtB : rg rCnt + 1 < B := by
        have := countNatLt_le (fun u => reachP u && q u) (rg base); dsimp only [rU] at hCntEq; rw [← hCntEq] at this
        have := (hvr rV).1 (by omega); omega
      have hULtB : rg base + 1 < B := by have := (hvr rV).1 (by omega); omega
      have hAB : NLBlockAt P (off + 4 + 1) (nlScanReachFilterBody eOracle qOracle base rSrc rLen rCnt) := by
        have h := nlBlockAt_whileLt_body (nlBlockAt_seq_left (nlBlockAt_seq_right (nlBlockAt_seq_right
          (nlBlockAt_seq_right (nlBlockAt_seq_right hAt)))))
        rw [List.length_singleton, List.length_singleton, List.length_singleton, List.length_singleton] at h
        rwa [show off + 1 + 1 + 1 + 1 + 1 = off + 4 + 1 by omega] at h
      obtain ⟨kB, rg', hsB, hvr', hBel', hOne', hU', hSeen', hCnt'⟩ :=
        nlScanReachFilterBody_complete (eOracle := eOracle) (qOracle := qOracle)
          hmin hs hl hv hc hcS hcL hcV hr hB_e hB_q hB2 hvrg hBel hULt hVSq
          hSeenLtB hCntLtB hOne hSeenEq hCntEq hULtB heAgree hqAgree hedge hAB (by clear hr; omega)
      have hV' : rg' rV = regs rV := hBel' rV hv hcV.symm
      refine ⟨kB, rg', hsB, hvr', ⟨hvr', hBel', hOne', by rw [hU']; exact hULt, by rw [hU']; exact hSeen',
        by rw [hU']; exact hCnt'⟩, ?_⟩
      rw [hV', hBel rV hv hcV.symm, hU']; exact Nat.sub_lt_sub_left hULt (Nat.lt_succ_self (rg base)))
    (fun _ hI => hI.1) (fun _ hI => hI.2.1) (fun _ hI => hI.2.2.2.1)
    (fun rg hI hU => by rw [hI.2.2.2.2.1, show rg rU = regs rV from hU, hKnown])
  rw [← nlScanReachFilterBlock_length] at hs
  exact ⟨k, rg5, hs, hvr5, by rw [hInv5.2.2.2.2.2, show rg5 rU = regs rV from hU5], hInv5.2.1⟩

/-- Inner candidate-vertex loop body of `nlReachCountBlock`: scans vertices reachable in `d` steps
with `nlStepFilterOracle eOracle rV rW`, and increments `rNextCnt` whenever at least one
predecessor exists. -/
def nlReachCountInner {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    (base rSrc rV rCnt : Nat) : List NLInstr :=
  let rD := base; let rW := base + 1; let rNextCnt := base + 2; let rHitCnt := base + 3
  let rZero := base + 4; let scanBase := base + 5
  nlSeq (nlScanReachFilterBlock eOracle (nlStepFilterOracle eOracle rV rW) scanBase rSrc rD rCnt rHitCnt)
    (nlSeq (nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]) [.det (.inc rW 1)])

/-- Length of `nlReachCountInner`. -/
theorem nlReachCountInner_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base rSrc rV rCnt : Nat) :
    (nlReachCountInner eOracle base rSrc rV rCnt).length =
      (nlScanReachFilterBlock eOracle (nlStepFilterOracle eOracle rV (base + 1))
        (base + 5) rSrc base rCnt (base + 3)).length + 4 := by
  simp only [nlReachCountInner, nlSeq_length, nlIfEq_length, List.length_singleton, List.length_nil]

/-- Iterative inductive-counting block (`nlReachCountBlock`): computes into `rCnt` the exact number
`countNatLt (fun v => graphReachBool edge V len src v) V` in `NL`. -/
def nlReachCountBlock {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    (base rSrc rLen rV rCnt : Nat) : List NLInstr :=
  let rD := base; let rW := base + 1; let rNextCnt := base + 2; let rZero := base + 4
  let bInner := nlReachCountInner eOracle base rSrc rV rCnt
  let bOuter := nlSeq [.det (.setConst rNextCnt 0 1)]
    (nlSeq [.det (.setConst rW 0 1)]
      (nlSeq (nlWhileLt rW rV bInner)
        (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)])))
  nlSeq [.det (.setConst rZero 0 1)]
    (nlSeq [.det (.setConst rD 0 1)]
      (nlSeq [.det (.setConst rCnt 1 1)]
        (nlWhileLt rD rLen bOuter)))

/-- Scratch register requirement of `nlReachCountBlock` above `base`. -/
def nlReachCountScratch {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred) : Nat :=
  9 + max (6 + eOracle.scratch) (1 + eOracle.scratch)

/-- Length of `nlReachCountBlock`. -/
theorem nlReachCountBlock_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base rSrc rLen rV rCnt : Nat) :
    (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length =
      11 + (nlReachCountInner eOracle base rSrc rV rCnt).length := by
  simp only [nlReachCountBlock, nlSeq_length, nlWhileLt_length, List.length_singleton]; omega

/-- Structural validity of `nlReachCountBlock`. -/
theorem nlReachCountBlock_valid {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rSrc rLen rV rCnt : Nat} (hs : rSrc < base) (hl : rLen < base) (hv : rV < base)
    (hc : rCnt < base) :
    NLBlockValid (base + nlReachCountScratch eOracle) 0
      (nlReachCountBlock eOracle base rSrc rLen rV rCnt) := by
  let R := base + nlReachCountScratch eOracle
  have hR1 : 1 ≤ R := by dsimp [R, nlReachCountScratch]; omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hScan : NLBlockValid R 0
      (nlScanReachFilterBlock eOracle (nlStepFilterOracle eOracle rV (base + 1))
        (base + 5) rSrc base rCnt (base + 3)) :=
    nlBlockValid_mono (r₁ := base + 5 + 4 + max (6 + eOracle.scratch) (1 + eOracle.scratch))
      (r₂ := R) (b₁ := 0) (b₂ := 0) (by dsimp [R, nlReachCountScratch]; omega) (Nat.le_refl 0)
      (nlScanReachFilterBlock_valid eOracle (nlStepFilterOracle eOracle rV (base + 1))
        (base := base + 5) (rSrc := rSrc) (rLen := base) (rKnown := rCnt) (rCnt := base + 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hInner : NLBlockValid R 0 (nlReachCountInner eOracle base rSrc rV rCnt) :=
    nlBlockValid_seq hScan (nlBlockValid_seq
      (nlBlockValid_ifEq hR1 (by dsimp [R, nlReachCountScratch]; omega)
        (by dsimp [R, nlReachCountScratch]; omega)
        (fun _ h => by cases h)
        (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl (by simp [LSInstr.preservesBelow])))
      (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl (by simp [LSInstr.preservesBelow])))
  have hOuter : NLBlockValid R 0 (nlSeq [.det (.setConst (base + 2) 0 1)]
      (nlSeq [.det (.setConst (base + 1) 0 1)]
        (nlSeq (nlWhileLt (base + 1) rV (nlReachCountInner eOracle base rSrc rV rCnt))
          (nlSeq [.det (.copy rCnt (base + 2) 1)] [.det (.inc base 1)])))) :=
    nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
        (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
          (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (nlBlockValid_whileLt hR1 (by dsimp [R, nlReachCountScratch]; omega)
            (by omega) hInner)
          (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
              (by simp [LSInstr.preservesBelow]))
            (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
              (by simp [LSInstr.preservesBelow])))))
  exact nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
      (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
        (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R, nlReachCountScratch]; try omega) rfl
          (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_whileLt hR1 (by dsimp [R, nlReachCountScratch]; omega) (by omega) hOuter)))

private theorem countNatLt_graphReach_zero {edge : Nat → Nat → Bool} {V src : Nat}
    (hedge : ∀ u v, u < V → edge u v = true → v < V) (hSrc : src < V) :
    countNatLt (fun u => graphReachBool edge V 0 src u) V = 1 := by
  have heq : ∀ u < V, graphReachBool edge V 0 src u = decide (u = src) := fun u _ => by
    apply Bool.eq_iff_iff.mpr
    rw [graphReachBool_eq_true_iff edge V hedge src 0 u, decide_eq_true_eq]
    exact ⟨fun h => h.2.symm, fun h => ⟨hSrc, h.symm⟩⟩
  rw [countNatLt_congr heq]
  clear heq hedge
  induction V with
  | zero => omega
  | succ V ih =>
      dsimp only [countNatLt]
      rcases Decidable.em (src = V) with rfl | hne
      · have hz : ∀ m ≤ src, countNatLt (fun u => decide (u = src)) m = 0 := fun m hm => by
          induction m with
          | zero => rfl
          | succ m ihm =>
              simp only [countNatLt, show decide (m = src) = false by rw [decide_eq_false (by omega)]]
              exact ihm (by omega)
        rw [hz src (Nat.le_refl _)]; simp
      · rw [ih (by omega)]; simp only [decide_eq_false (Ne.symm hne)]; rfl

private theorem countNatLt_pos_iff_exists (p : Nat → Bool) :
    ∀ m : Nat, 0 < countNatLt p m ↔ ∃ u < m, p u = true
  | 0 => by simp [countNatLt]
  | m + 1 => by
      dsimp only [countNatLt]
      rcases Bool.dichotomy (p m) with hm | hm
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, countNatLt_pos_iff_exists p m]
        exact ⟨fun ⟨u, hu, h⟩ => ⟨u, Nat.lt_succ_of_lt hu, h⟩,
          fun ⟨u, hu, h⟩ => match Nat.lt_succ_iff_lt_or_eq.mp hu with
            | Or.inl hlt => ⟨u, hlt, h⟩
            | Or.inr rfl => by rw [hm] at h; cases h⟩
      · simp only [hm, ↓reduceIte]; exact ⟨fun _ => ⟨m, Nat.lt_succ_self m, hm⟩, fun _ => Nat.succ_pos _⟩

private theorem countNatLt_stepPred_pos_iff {edge : Nat → Nat → Bool} {V d src w : Nat}
    (hedge : ∀ u v, u < V → edge u v = true → v < V) (hw : w < V) :
    0 < countNatLt (fun u => graphReachBool edge V d src u && (decide (u = w) || edge u w)) V ↔
      graphReachBool edge V (d + 1) src w = true := by
  rw [countNatLt_pos_iff_exists, graphReachBool_succ_iff hedge hw]
  constructor
  · rintro ⟨u, hu, h⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨u, hu, h.1, h.2⟩
  · rintro ⟨u, hu, hru, hstep⟩
    refine ⟨u, hu, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨hru, hstep⟩

private theorem nlStepFilter_index_lt {u w V : Nat} (hu : u < V) (hw : w < V) :
    u * V + w < V * V := by
  have h1 : u * V + w < u * V + V := Nat.add_lt_add_left hw _
  rw [← Nat.succ_mul] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right V hu)

private theorem nlReachCountInner_sound {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base rSrc rV rCnt r B : Nat} {x : Word}
    {edge : Nat → Nat → Bool} {P : List NLInstr} {off k : Nat} {regs regs0 : Nat → Nat} {cOut : Nat}
    (hs : rSrc < base) (hv : rV < base) (hc : rCnt < base)
    (hcS : rCnt ≠ rSrc) (hcV : rCnt ≠ rV) (hr : base + nlReachCountScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B) (hvr : ValidRegs B r regs)
    (hBel : ∀ j < base, j ≠ rCnt → regs j = regs0 j)
    (hSrcLt : regs0 rSrc < regs0 rV) (hWLt : regs (base + 1) < regs0 rV)
    (hVSq : regs0 rV * regs0 rV < B) (hZero : regs (base + 4) = 0)
    (hKnown : regs rCnt =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs base) (regs0 rSrc) u) (regs0 rV))
    (hNextEq : regs (base + 2) =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs base + 1) (regs0 rSrc) u)
        (regs (base + 1)))
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → idx < regs0 rV * regs0 rV →
      ePred x rg idx = edge (idx / regs0 rV) (idx % regs0 rV))
    (hedge : ∀ u v, u < regs0 rV → edge u v = true → v < regs0 rV)
    (hAt : NLBlockAt P off (nlReachCountInner eOracle base rSrc rV rCnt))
    (hSteps : NLBlockSteps P r B x off (off + (nlReachCountInner eOracle base rSrc rV rCnt).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlReachCountInner eOracle base rSrc rV rCnt).length) :
    let rg' := decodeRegs B r cOut
    (∀ j < base, j ≠ rCnt → rg' j = regs0 j) ∧ rg' rCnt = regs rCnt ∧
    rg' base = regs base ∧ rg' (base + 4) = 0 ∧
    rg' (base + 1) = regs (base + 1) + 1 ∧
    rg' (base + 2) =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs base + 1) (regs0 rSrc) u)
        (regs (base + 1) + 1) := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 eOracle.minExp) x.length) hB_e)
  have hB_orc : lsRegBound eOracle.minExp x.length ≤ B :=
    Nat.le_trans (lsRegBound_mono (le_max_right 1 _) x.length) hB_e
  let rD := base; let rW := base + 1; let rNextCnt := base + 2; let rHitCnt := base + 3
  let rZero := base + 4; let scanBase := base + 5
  let qOrc := nlStepFilterOracle eOracle rV rW
  let bScan := nlScanReachFilterBlock eOracle qOrc scanBase rSrc rD rCnt rHitCnt
  let bIf := nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]
  have hR1 : 1 ≤ r := by dsimp [nlReachCountScratch] at hr; omega
  have hr9 : base + 9 ≤ r := by dsimp [nlReachCountScratch] at hr; omega
  have hVScan : NLBlockValid r 0 bScan := nlBlockValid_mono
    (r₁ := scanBase + 4 + max (6 + eOracle.scratch) qOrc.scratch) (r₂ := r)
    (by dsimp [scanBase, qOrc, nlStepFilterOracle, nlReachCountScratch] at hr ⊢; omega) (Nat.le_refl 0)
    (nlScanReachFilterBlock_valid eOracle qOrc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hVIf : NLBlockValid r 0 bIf := nlBlockValid_ifEq hR1 (by omega) (by omega) (fun _ h => by cases h)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
  have hVInc : NLBlockValid r 0 [.det (.inc rW 1)] :=
    nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])
  have hExit : off + (nlReachCountInner eOracle base rSrc rV rCnt).length < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  have hpc' : pcOf B r cOut = off + (bScan.length + (bIf.length + 1)) := by
    rw [hpcOut, nlReachCountInner_length]; dsimp only [bScan, qOrc, scanBase, rD, rHitCnt, rW, bIf]
    rw [nlIfEq_length, List.length_singleton, List.length_nil]
  obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x hVScan
    (nlBlockValid_seq hVIf hVInc) hAt
    (by simpa only [nlReachCountInner, nlSeq_length, Nat.add_assoc] using hSteps)
    (pcOf_encodeCfg hB0 r _ _) (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hpc')
  have hVReq : regs rV = regs0 rV := hBel rV hv hcV.symm
  have hSrceq : regs rSrc = regs0 rSrc := hBel rSrc hs hcS.symm
  have hr_scan : scanBase + 4 + max (6 + eOracle.scratch) qOrc.scratch ≤ r := by
    dsimp [scanBase, qOrc, nlStepFilterOracle, nlReachCountScratch] at hr ⊢; omega
  obtain ⟨hHit1, hBel1⟩ := nlScanReachFilterBlock_sound eOracle qOrc (base := scanBase)
    (rSrc := rSrc) (rLen := rD) (rKnown := rCnt) (rCnt := rHitCnt)
    (by dsimp [scanBase, qOrc, nlStepFilterOracle]; omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hr_scan hB_orc hB_e hB2 hvr
    (by rw [hSrceq, hVReq]; exact hSrcLt) (by rw [hVReq]; exact hVSq)
    (fun rg idx hrg hidx => by
      rw [hVReq]; exact heAgree rg idx (fun j hj hne => by rw [hrg j (by omega) (by omega), hBel j hj hne])
        (by rw [← hVReq]; exact hidx))
    (fun rg u hrg hu => by
      have hrgW : rg rW = regs rW := hrg rW (by omega) (by omega)
      have hrgV : rg rV = regs0 rV := by rw [hrg rV (by omega) (by omega), hVReq]
      have hu' : u < regs0 rV := by rwa [← hVReq]
      have he := heAgree rg (u * regs0 rV + regs rW)
        (fun j hj hne => by rw [hrg j (by omega) (by omega), hBel j hj hne])
        (nlStepFilter_index_lt hu' hWLt)
      have hVpos : 0 < regs0 rV := Nat.lt_of_le_of_lt (Nat.zero_le _) hWLt
      have hDiv : (u * regs0 rV + regs rW) / regs0 rV = u := by
        rw [Nat.mul_comm u, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hWLt, Nat.add_zero]
      have hMod : (u * regs0 rV + regs rW) % regs0 rV = regs rW := by
        rw [Nat.mul_comm u, Nat.mul_add_mod, Nat.mod_eq_of_lt hWLt]
      show (decide (u = rg rW) || decide (rg rW < rg rV) && ePred x rg (u * rg rV + rg rW)) =
        (decide (u = regs rW) || edge u (regs rW))
      rw [hrgW, hrgV, decide_eq_true hWLt, Bool.true_and, he, hDiv, hMod])
    (fun u v hu huv => by rw [hVReq] at hu ⊢; exact hedge u v hu huv)
    (by rw [hVReq, hSrceq]; exact hKnown) (nlBlockAt_seq_left hAt) hs1 hpc1
  rw [hVReq, hSrceq] at hHit1
  let rg1 := decodeRegs B r c1; have hvr1 := validRegs_decodeRegs hB0 r c1
  have hc1Eq : c1 = encodeCfg B r (off + bScan.length) rg1 := by
    dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
  have hA1 : NLBlockAt P (off + bScan.length) (nlSeq bIf [.det (.inc rW 1)]) := nlBlockAt_seq_right hAt
  rw [hc1Eq] at hrest1
  obtain ⟨_, _, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB0 x hVIf hVInc hA1
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hrest1)
    (pcOf_encodeCfg hB0 r _ _) (by rw [hpc']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  have hPres1 : ∀ j < scanBase, j ≠ rHitCnt → rg1 j = regs j := fun j hj hne => hBel1 j hj hne
  have hIf2 := nlBlockSteps_ifEq_sound (base := 0) hB0 x (fun _ h => by cases h)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockAt_seq_left hA1) hvr1 hs2 hpc2
  have hHit_pos : 0 < rg1 rHitCnt ↔ graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW) = true := by
    dsimp only [rg1]; rw [hHit1]; exact countNatLt_stepPred_pos_iff hedge hWLt
  have hrZero1 : rg1 rZero = 0 := by rw [hPres1 rZero (by omega) (by omega), hZero]
  have hrNext1 : rg1 rNextCnt = regs rNextCnt := hPres1 rNextCnt (by omega) (by omega)
  have hrNextLtB : rg1 rNextCnt + 1 < B := by
    rw [hrNext1, hNextEq]
    have hle := countNatLt_le (fun u => graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) u) (regs rW)
    have hVLtB : regs0 rV < B := by have hv0 := (hvr rV).1 (by omega); rwa [hBel rV hv hcV.symm] at hv0
    have hWLt' : regs rW < regs0 rV := hWLt
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hWLt')) hVLtB
  have hrg2 : decodeRegs B r c2 = updateReg r B rg1 rNextCnt
      (rg1 rNextCnt + if graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW) then 1 else 0) := by
    rcases Bool.dichotomy (graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW)) with hRF | hRT
    · have h0 : rg1 rHitCnt = 0 := Nat.eq_zero_of_not_pos (fun h => by rw [hHit_pos.mp h] at hRF; cases hRF)
      obtain ⟨_, cM, hsM, _, hEqM⟩ := hIf2.1 (by show rg1 rHitCnt = rg1 rZero; rw [h0, hrZero1])
      have hsEmpty := nlBlockSteps_preservesBelow (base := r) hB0 x (fun _ h => by cases h)
        (nlBlockAt_branch2_left (nlBlockAt_seq_left hA1)) hsM
      funext j; rw [hRF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases Decidable.em (j < r) with hjr | hjr
      · rw [hEqM, hsEmpty j hjr, decodeRegs_encodeCfg hB0 r _ hvr1]
        by_cases hjn : j = rNextCnt
        · rw [hjn, updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr1 rNextCnt).1 (by omega))]
        · rw [updateReg_ne hjn]
      · exact ((validRegs_decodeRegs hB0 r c2 j).2 (Nat.le_of_not_lt hjr)).trans
          ((validRegs_updateReg hB0 hvr1 rNextCnt (rg1 rNextCnt) j).2 (Nat.le_of_not_lt hjr)).symm
    · have hpos : 0 < rg1 rHitCnt := hHit_pos.mpr hRT
      obtain ⟨kE, hsE⟩ := hIf2.2 (by show rg1 rHitCnt ≠ rg1 rZero; rw [hrZero1]; omega)
      have hIfL : bIf.length = 3 := by
        dsimp only [bIf]; rw [nlIfEq_length, List.length_nil, List.length_singleton]
      have hExit2 : off + bScan.length + 2 + 1 < P.length := by
        rw [nlReachCountInner_length] at hExit
        have hlenEq : (nlScanReachFilterBlock eOracle (nlStepFilterOracle eOracle rV rW)
            scanBase rSrc rD rCnt rHitCnt).length + (bIf.length + 1) = bScan.length + 4 := by
          rw [hIfL]
        dsimp only [bScan, qOrc, scanBase, rD, rHitCnt, rW] at hlenEq ⊢
        omega
      have hsE' : NLBlockSteps P r B x (off + bScan.length + 2) (off + bScan.length + 2 + 1) kE
          (encodeCfg B r (off + bScan.length + 2) rg1) c2 := by
        have hOffL : off + bScan.length + 1 + ([] : List NLInstr).length + 1 = off + bScan.length + 2 := by
          rw [List.length_nil]
        have hEndL : off + bScan.length + (nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]).length =
            off + bScan.length + 2 + 1 := by
          rw [nlIfEq_length, List.length_nil, List.length_singleton]
        rwa [hOffL, hEndL] at hsE
      have hpc2' : pcOf B r c2 = off + bScan.length + 2 + 1 := by
        rw [hpc2, hIfL]
      have hAtInc : NLBlockAt P (off + bScan.length + 2) [.det (.inc rNextCnt 1)] := by
        have h := nlBlockAt_branch2_right (nlBlockAt_seq_left hA1)
        rwa [List.length_nil] at h
      have hrgE := nlBlockSteps_inc_sound hB0 (by omega) hvr1 hAtInc hExit2 hsE' hpc2'
      rw [hrgE, hRT]; rfl
  let rg2 := decodeRegs B r c2
  have hvr2 : ValidRegs B r rg2 := validRegs_decodeRegs hB0 r c2
  have hc2Eq : c2 = encodeCfg B r (off + bScan.length + bIf.length) rg2 := by
    dsimp only [rg2]; rw [← hpc2]; exact (encodeCfg_decode hB0 r c2).symm
  have hA2 : NLBlockAt P (off + bScan.length + bIf.length) [.det (.inc rW 1)] := nlBlockAt_seq_right hA1
  rw [hc2Eq] at hrest2
  have hpcInner : (off + bScan.length + bIf.length) + 1 =
      off + (nlReachCountInner eOracle base rSrc rV rCnt).length := by
    rw [nlReachCountInner_length]
    have hIfL : bIf.length = 3 := by dsimp only [bIf]; rw [nlIfEq_length, List.length_nil, List.length_singleton]
    have hEqS : bScan.length =
        (nlScanReachFilterBlock eOracle (nlStepFilterOracle eOracle rV rW) scanBase rSrc rD rCnt rHitCnt).length := rfl
    rw [hIfL, ← hEqS]; omega
  have hrg3 := nlBlockSteps_inc_sound hB0 (by omega) hvr2 hA2
    (by rw [← hpcInner] at hExit; omega)
    (by simpa only [List.length_singleton, hpcInner] using hrest2) (by rw [hpcOut, ← hpcInner])
  rw [hrg3]
  have hWLtB : regs rW + 1 < B := by
    have hWLt' : regs rW < regs0 rV := hWLt
    have hVLtB := (hvr rV).1 (by omega); rw [hBel rV hv hcV.symm] at hVLtB; omega
  have hBel2 : ∀ j < scanBase, j ≠ rHitCnt → j ≠ rNextCnt → rg2 j = regs j := fun j hj h1 h2 => by
    dsimp only [rg2]; rw [hrg2, updateReg_ne h2, hPres1 j hj h1]
  refine ⟨fun j hj hne => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [updateReg_ne (by omega), hBel2 j (by omega) (by omega) (by omega), hBel j hj hne]
  · rw [updateReg_ne (by omega), hBel2 rCnt (by omega) (by omega) (by omega)]
  · rw [updateReg_ne (by omega), hBel2 rD (by omega) (by omega) (by omega)]
  · rw [updateReg_ne (by omega), hBel2 rZero (by omega) (by omega) (by omega), hZero]
  · rw [updateReg_same (by omega), hBel2 rW (by omega) (by omega) (by omega), Nat.mod_eq_of_lt hWLtB]
  · rw [updateReg_ne (by omega)]
    have hModLt : regs rNextCnt +
        (if graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW) = true then 1 else 0) < B := by
      rw [← hrNext1]
      split_ifs
      · exact hrNextLtB
      · omega
    dsimp only [rg2]; rw [hrg2, updateReg_same (by omega), hrNext1, Nat.mod_eq_of_lt hModLt, hNextEq]
    dsimp only [rD, rW]; rfl

private theorem nlReachCountInner_seq_complete {P : List NLInstr} {r B off k1 k2 k3 : Nat} {x : Word}
    (bScan bIf : List NLInstr) (rW : Nat) {regs rg1 rg2 rg3 : Nat → Nat}
    (hs1 : NLBlockSteps P r B x off (off + bScan.length) k1 (encodeCfg B r off regs)
      (encodeCfg B r (off + bScan.length) rg1))
    (hs2 : NLBlockSteps P r B x (off + bScan.length) (off + bScan.length + bIf.length) k2
      (encodeCfg B r (off + bScan.length) rg1) (encodeCfg B r (off + bScan.length + bIf.length) rg2))
    (hs3 : NLBlockSteps P r B x (off + bScan.length + bIf.length) (off + bScan.length + bIf.length + 1) k3
      (encodeCfg B r (off + bScan.length + bIf.length) rg2)
      (encodeCfg B r (off + bScan.length + bIf.length + 1) rg3)) :
    NLBlockSteps P r B x off (off + (nlSeq bScan (nlSeq bIf [.det (.inc rW 1)])).length)
      (k1 + (k2 + k3)) (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlSeq bScan (nlSeq bIf [.det (.inc rW 1)])).length) rg3) := by
  have hs23 := nlBlockSteps_seq (b₁ := bIf) (b₂ := [.det (.inc rW 1)]) hs2
    (by simpa only [List.length_singleton] using hs3)
  have hsAll := nlBlockSteps_seq (b₁ := bScan) (b₂ := nlSeq bIf [.det (.inc rW 1)]) hs1
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs23)
  simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hsAll

private theorem nlReachCountInner_if_complete {P : List NLInstr} {r B offHit rHitCnt rZero rNextCnt : Nat}
    {x : Word} (b : Bool) (rg1 : Nat → Nat)
    (hB0 : 0 < B) (hvr1 : ValidRegs B r rg1) (hrNext : rNextCnt < r)
    (hAt : NLBlockAt P offHit (nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]))
    (hEx : offHit + (nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]).length < P.length)
    (hZero : rg1 rZero = 0) (hIff : 0 < rg1 rHitCnt ↔ b = true) :
    ∃ k2 rg2,
      NLBlockSteps P r B x offHit (offHit + (nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]).length) k2
        (encodeCfg B r offHit rg1)
        (encodeCfg B r (offHit + (nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]).length) rg2) ∧
      ValidRegs B r rg2 ∧
      rg2 = updateReg r B rg1 rNextCnt (rg1 rNextCnt + if b then 1 else 0) := by
  let bIf := nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]
  have hEx3 : offHit + 3 < P.length := by
    rw [nlIfEq_length, List.length_nil, List.length_singleton] at hEx; exact hEx
  rcases Bool.dichotomy b with hF | hT
  · have h0 : rg1 rHitCnt = 0 := Nat.eq_zero_of_not_pos (fun h => by rw [hIff.mp h] at hF; cases hF)
    obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr1 hAt hEx
      (by rw [h0, hZero]) (.refl (encodeCfg_lt hB0 (by omega) rg1)) (pcOf_encodeCfg hB0 r _ _)
    rw [decodeRegs_encodeCfg hB0 r _ hvr1] at hsIf
    refine ⟨kIf, rg1, hsIf, hvr1, ?_⟩
    funext j; rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hjn : j = rNextCnt
    · rw [hjn, updateReg_same hrNext, Nat.mod_eq_of_lt ((hvr1 rNextCnt).1 hrNext)]
    · rw [updateReg_ne hjn]
  · have hpos : 0 < rg1 rHitCnt := hIff.mpr hT
    have hne : rg1 rHitCnt ≠ rg1 rZero := by rw [hZero]; omega
    obtain ⟨kI, hsI⟩ := nlBlockSteps_inc_complete x hB0 hrNext hvr1 (nlBlockAt_branch2_right hAt)
      (by rw [List.length_nil]; omega)
    have hEnd : offHit + 1 + ([] : List NLInstr).length + 1 + 1 = offHit + bIf.length := by
      dsimp only [bIf]; rw [nlIfEq_length, List.length_nil, List.length_singleton]
    rw [hEnd] at hsI
    obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr1 hAt hEx hne
      (by simpa only [List.length_nil, Nat.add_assoc] using hsI)
    refine ⟨kIf, updateReg r B rg1 rNextCnt (rg1 rNextCnt + 1), hsIf,
      validRegs_updateReg hB0 hvr1 rNextCnt (rg1 rNextCnt + 1), ?_⟩
    rw [hT]; rfl

private theorem nlReachCountInner_complete {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base rSrc rV rCnt r B : Nat} {x : Word}
    {edge : Nat → Nat → Bool} {P : List NLInstr} {off : Nat} {regs regs0 : Nat → Nat}
    (hs : rSrc < base) (hv : rV < base) (hc : rCnt < base)
    (hcS : rCnt ≠ rSrc) (hcV : rCnt ≠ rV) (hr : base + nlReachCountScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B) (hvr : ValidRegs B r regs)
    (hBel : ∀ j < base, j ≠ rCnt → regs j = regs0 j)
    (hSrcLt : regs0 rSrc < regs0 rV) (hWLt : regs (base + 1) < regs0 rV)
    (hVSq : regs0 rV * regs0 rV < B) (hZero : regs (base + 4) = 0)
    (hKnown : regs rCnt =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs base) (regs0 rSrc) u) (regs0 rV))
    (hNextEq : regs (base + 2) =
      countNatLt (fun u => graphReachBool edge (regs0 rV) (regs base + 1) (regs0 rSrc) u)
        (regs (base + 1)))
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs0 j) → idx < regs0 rV * regs0 rV →
      ePred x rg idx = edge (idx / regs0 rV) (idx % regs0 rV))
    (hedge : ∀ u v, u < regs0 rV → edge u v = true → v < regs0 rV)
    (hAt : NLBlockAt P off (nlReachCountInner eOracle base rSrc rV rCnt))
    (hEx : off + (nlReachCountInner eOracle base rSrc rV rCnt).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlReachCountInner eOracle base rSrc rV rCnt).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlReachCountInner eOracle base rSrc rV rCnt).length) rg') ∧
      ValidRegs B r rg' ∧
      (∀ j < base, j ≠ rCnt → rg' j = regs0 j) ∧ rg' rCnt = regs rCnt ∧
      rg' base = regs base ∧ rg' (base + 4) = 0 ∧
      rg' (base + 1) = regs (base + 1) + 1 ∧
      rg' (base + 2) =
        countNatLt (fun u => graphReachBool edge (regs0 rV) (regs base + 1) (regs0 rSrc) u)
          (regs (base + 1) + 1) := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 eOracle.minExp) x.length) hB_e)
  have hB_orc : lsRegBound eOracle.minExp x.length ≤ B :=
    Nat.le_trans (lsRegBound_mono (le_max_right 1 _) x.length) hB_e
  let rD := base; let rW := base + 1; let rNextCnt := base + 2; let rHitCnt := base + 3
  let rZero := base + 4; let scanBase := base + 5
  let qOrc := nlStepFilterOracle eOracle rV rW
  let bScan := nlScanReachFilterBlock eOracle qOrc scanBase rSrc rD rCnt rHitCnt
  let bIf := nlIfEq rHitCnt rZero [] [.det (.inc rNextCnt 1)]
  have hVReq : regs rV = regs0 rV := hBel rV hv hcV.symm
  have hSrceq : regs rSrc = regs0 rSrc := hBel rSrc hs hcS.symm
  have hr_scan : scanBase + 4 + max (6 + eOracle.scratch) qOrc.scratch ≤ r := by
    dsimp [scanBase, qOrc, nlStepFilterOracle, nlReachCountScratch] at hr ⊢; omega
  obtain ⟨k1, rg1, hs1, hvr1, hHit1, hBel1⟩ := nlScanReachFilterBlock_complete eOracle qOrc (base := scanBase)
    (rSrc := rSrc) (rLen := rD) (rKnown := rCnt) (rCnt := rHitCnt)
    (by dsimp [scanBase, qOrc, nlStepFilterOracle]; omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hr_scan hB_orc hB_e hB2 hvr
    (by rw [hSrceq, hVReq]; exact hSrcLt) (by rw [hVReq]; exact hVSq)
    (fun rg idx hrg hidx => by
      rw [hVReq]; exact heAgree rg idx (fun j hj hne => by rw [hrg j (by omega) (by omega), hBel j hj hne])
        (by rw [← hVReq]; exact hidx))
    (fun rg u hrg hu => by
      have hrgW : rg rW = regs rW := hrg rW (by omega) (by omega)
      have hrgV : rg rV = regs0 rV := by rw [hrg rV (by omega) (by omega), hVReq]
      have hu' : u < regs0 rV := by rwa [← hVReq]
      have he := heAgree rg (u * regs0 rV + regs rW)
        (fun j hj hne => by rw [hrg j (by omega) (by omega), hBel j hj hne])
        (nlStepFilter_index_lt hu' hWLt)
      have hVpos : 0 < regs0 rV := Nat.lt_of_le_of_lt (Nat.zero_le _) hWLt
      have hDiv : (u * regs0 rV + regs rW) / regs0 rV = u := by
        rw [Nat.mul_comm u, Nat.mul_add_div hVpos, Nat.div_eq_of_lt hWLt, Nat.add_zero]
      have hMod : (u * regs0 rV + regs rW) % regs0 rV = regs rW := by
        rw [Nat.mul_comm u, Nat.mul_add_mod, Nat.mod_eq_of_lt hWLt]
      show (decide (u = rg rW) || decide (rg rW < rg rV) && ePred x rg (u * rg rV + rg rW)) =
        (decide (u = regs rW) || edge u (regs rW))
      rw [hrgW, hrgV, decide_eq_true hWLt, Bool.true_and, he, hDiv, hMod])
    (fun u v hu huv => by rw [hVReq] at hu ⊢; exact hedge u v hu huv)
    (by rw [hVReq, hSrceq]; exact hKnown) (nlBlockAt_seq_left hAt)
    (by rw [nlReachCountInner_length] at hEx; dsimp only [bScan, qOrc, scanBase, rD, rHitCnt, rW]; omega)
  rw [hVReq, hSrceq] at hHit1
  have hHit_pos : 0 < rg1 rHitCnt ↔ graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW) = true := by
    rw [hHit1]; exact countNatLt_stepPred_pos_iff hedge hWLt
  have hA1 : NLBlockAt P (off + bScan.length) (nlSeq bIf [.det (.inc rW 1)]) := nlBlockAt_seq_right hAt
  have hEx1 : off + bScan.length + bIf.length < P.length := by
    rw [nlReachCountInner_length] at hEx; dsimp only [bScan, qOrc, scanBase, rD, rHitCnt, rW, bIf]
    rw [nlIfEq_length, List.length_singleton, List.length_nil]; omega
  have hrZero1 : rg1 rZero = 0 := by rw [hBel1 rZero (by omega) (by omega), hZero]
  have hrNext1 : rg1 rNextCnt = regs rNextCnt := hBel1 rNextCnt (by omega) (by omega)
  have hrNextLtB : rg1 rNextCnt + 1 < B := by
    rw [hrNext1, hNextEq]
    have hle := countNatLt_le (fun u => graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) u) (regs rW)
    have hVLtB : regs0 rV < B := by have hv0 := (hvr rV).1 (by omega); rwa [hBel rV hv hcV.symm] at hv0
    have hWLt' : regs rW < regs0 rV := hWLt
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hWLt')) hVLtB
  obtain ⟨k2, rg2, hs2, hvr2, hrg2⟩ := nlReachCountInner_if_complete
    (graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW)) rg1
    hB0 hvr1 (by omega) (nlBlockAt_seq_left hA1) hEx1 hrZero1 hHit_pos
  have hA2 : NLBlockAt P (off + bScan.length + bIf.length) [.det (.inc rW 1)] := nlBlockAt_seq_right hA1
  obtain ⟨k3, hs3⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvr2 hA2
    (by rw [nlReachCountInner_length] at hEx; dsimp only [bScan, qOrc, scanBase, rD, rHitCnt, rW, bIf]
        rw [nlIfEq_length, List.length_singleton, List.length_nil]; omega)
  let rg3 := updateReg r B rg2 rW (rg2 rW + 1); have hvr3 := validRegs_updateReg hB0 hvr2 rW (rg2 rW + 1)
  have hBody : nlReachCountInner eOracle base rSrc rV rCnt = nlSeq bScan (nlSeq bIf [.det (.inc rW 1)]) := rfl
  have hsAll := nlReachCountInner_seq_complete bScan bIf rW hs1 hs2 hs3
  rw [← hBody] at hsAll
  have hWLtB : regs rW + 1 < B := by
    have hWLt' : regs rW < regs0 rV := hWLt
    have hVLtB := (hvr rV).1 (by omega); rw [hBel rV hv hcV.symm] at hVLtB; omega
  have hBel2 : ∀ j < scanBase, j ≠ rHitCnt → j ≠ rNextCnt → rg2 j = regs j := fun j hj h1 h2 => by
    rw [hrg2, updateReg_ne h2, hBel1 j hj h1]
  refine ⟨_, rg3, hsAll, hvr3, fun j hj hne => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [rg3]; rw [updateReg_ne (by omega), hBel2 j (by omega) (by omega) (by omega), hBel j hj hne]
  · dsimp [rg3]; rw [updateReg_ne (by omega), hBel2 rCnt (by omega) (by omega) (by omega)]
  · dsimp [rg3]; rw [updateReg_ne (by omega), hBel2 rD (by omega) (by omega) (by omega)]
  · dsimp [rg3]; rw [updateReg_ne (by omega), hBel2 rZero (by omega) (by omega) (by omega), hZero]
  · dsimp [rg3]; rw [updateReg_same (by omega), hBel2 rW (by omega) (by omega) (by omega), Nat.mod_eq_of_lt hWLtB]
  · dsimp [rg3]
    have hModLt : regs rNextCnt +
        (if graphReachBool edge (regs0 rV) (regs rD + 1) (regs0 rSrc) (regs rW) = true then 1 else 0) < B := by
      rw [← hrNext1]; split_ifs
      · exact hrNextLtB
      · omega
    rw [updateReg_ne (by omega), hrg2, updateReg_same (by omega), hrNext1,
      Nat.mod_eq_of_lt hModLt, hNextEq]; dsimp only [rD, rW]; rfl

/-- Soundness of `nlReachCountBlock`: any exiting trace leaves `regs'[rCnt]` equal to the exact
number of vertices reachable from `regs[rSrc]` within `regs[rLen]` steps, preserving `< base` (`≠ rCnt`). -/
theorem nlReachCountBlock_sound {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base rSrc rLen rV rCnt r B : Nat} {x : Word}
    {edge : Nat → Nat → Bool} {P : List NLInstr} {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hs : rSrc < base) (hl : rLen < base) (hv : rV < base) (hc : rCnt < base)
    (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV)
    (hr : base + nlReachCountScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B) (hvr : ValidRegs B r regs)
    (hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hAt : NLBlockAt P off (nlReachCountBlock eOracle base rSrc rLen rV rCnt))
    (hSteps : NLBlockSteps P r B x off
      (off + (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length) :
    let rg' := decodeRegs B r cOut
    rg' rCnt = countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u) (regs rV) ∧
    ∀ j < base, j ≠ rCnt → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 eOracle.minExp) x.length) hB_e)
  have hExit : off + (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  let rD := base; let rW := base + 1; let rNextCnt := base + 2; let rZero := base + 4
  let bInner := nlReachCountInner eOracle base rSrc rV rCnt
  let bOuter := nlSeq [.det (.setConst rNextCnt 0 1)]
    (nlSeq [.det (.setConst rW 0 1)] (nlSeq (nlWhileLt rW rV bInner)
      (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)])))
  have hR1 : 1 ≤ r := by dsimp [nlReachCountScratch] at hr; omega
  have hr9 : base + 9 ≤ r := by dsimp [nlReachCountScratch] at hr; omega
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid r 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hVInner : NLBlockValid r 0 bInner := by
    have hScan := nlBlockValid_mono (r₁ := base + 5 + 4 + max (6 + eOracle.scratch) (1 + eOracle.scratch))
      (r₂ := r) (by dsimp [nlReachCountScratch] at hr; omega) (Nat.le_refl 0)
      (nlScanReachFilterBlock_valid eOracle (nlStepFilterOracle eOracle rV rW)
        (base := base + 5) (rSrc := rSrc) (rLen := base) (rKnown := rCnt) (rCnt := base + 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact nlBlockValid_seq hScan (nlBlockValid_seq
      (nlBlockValid_ifEq hR1 (by omega) (by omega) (fun _ h => by cases h)
        (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])))
      (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])))
  have hVOuter : NLBlockValid r 0 bOuter := nlBlockValid_seq
    (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (nlBlockValid_whileLt hR1 (by omega) (by omega) hVInner)
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
          (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])))))
  have hVWhileD : NLBlockValid r 0 (nlWhileLt rD rLen bOuter) :=
    nlBlockValid_whileLt hR1 (by omega) (by omega) hVOuter
  have hpc' : pcOf B r cOut = off + (1 + (1 + (1 + (nlWhileLt rD rLen bOuter).length))) := by
    rw [hpcOut, nlReachCountBlock_length]; dsimp only [bOuter, bInner]
    simp only [nlWhileLt_length, nlSeq_length, List.length_singleton]; omega
  obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
        hVWhileD))
    hAt hSteps (pcOf_encodeCfg hB0 r _ _) (by simpa only [nlSeq_length, List.length_singleton] using hpc')
  have hrg1 := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlReachCountBlock_length] at hExit; omega) hs1 hpc1
  let rg1 := updateReg r B regs rZero 0; have hvr1 := validRegs_updateReg hB0 hvr rZero 0
  have hc1Eq : c1 = encodeCfg B r (off + 1) rg1 := by
    dsimp only [rg1]; rw [← hrg1]; simp only [List.length_singleton] at hpc1; rw [← hpc1]
    exact (encodeCfg_decode hB0 r c1).symm
  have hA1 := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hA1; rw [hc1Eq] at hrest1
  obtain ⟨_, _, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
      hVWhileD)
    hA1 hrest1 (pcOf_encodeCfg hB0 r _ _) (by rw [hpc']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  have hrg2 := nlBlockSteps_setConst_sound hB0 (by omega) hvr1 (nlBlockAt_seq_left hA1)
    (by rw [nlReachCountBlock_length] at hExit; omega) hs2 hpc2
  let rg2 := updateReg r B rg1 rD 0; have hvr2 := validRegs_updateReg hB0 hvr1 rD 0
  have hc2Eq : c2 = encodeCfg B r (off + 1 + 1) rg2 := by
    dsimp only [rg2]; rw [← hrg2]; simp only [List.length_singleton] at hpc2; rw [← hpc2]
    exact (encodeCfg_decode hB0 r c2).symm
  have hA2 := nlBlockAt_seq_right hA1; rw [List.length_singleton] at hA2; rw [hc2Eq] at hrest2
  obtain ⟨k3, _, c3, _, hs3, hpc3, hrest3⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    hVWhileD hA2 (by rw [List.length_singleton] at hrest2; exact hrest2)
    (pcOf_encodeCfg hB0 r _ _) (by rw [hpc']; simp only [nlSeq_length, List.length_singleton]; omega)
  simp only [List.length_singleton] at hpc3
  have hrg3 := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlReachCountBlock_length] at hExit; omega) hs3 hpc3
  let rg3 := updateReg r B rg2 rCnt 1; have hvr3 := validRegs_updateReg hB0 hvr2 rCnt 1
  have hc3Eq : c3 = encodeCfg B r (off + 1 + 1 + 1) rg3 := by
    dsimp only [rg3]; rw [← hrg3]; rw [← hpc3]; exact (encodeCfg_decode hB0 r c3).symm
  have hA3 : NLBlockAt P (off + 1 + 1 + 1) (nlWhileLt rD rLen bOuter) := by
    have := nlBlockAt_seq_right hA2; rw [List.length_singleton] at this; exact this
  rw [hc3Eq] at hrest3
  let offW := off + 1 + 1 + 1
  have hExW : offW + (nlWhileLt rD rLen bOuter).length < P.length := by
    rw [nlReachCountBlock_length] at hExit; dsimp only [offW, bOuter, bInner]
    rw [nlWhileLt_length, nlSeq_length, nlSeq_length, nlSeq_length, nlSeq_length]; simp; omega
  let OutInv (rg : Nat → Nat) : Prop :=
    (∀ j < base, j ≠ rCnt → rg j = regs j) ∧ rg rZero = 0 ∧ rg rD ≤ regs rLen ∧
    rg rCnt = countNatLt (fun u => graphReachBool edge (regs rV) (rg rD) (regs rSrc) u) (regs rV)
  have hOutInv3 : OutInv rg3 := by
    have hZero3 : rg3 rZero = 0 := by
      dsimp [rg3, rg2, rg1]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hD3 : rg3 rD = 0 := by
      dsimp [rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hCnt3 : rg3 rCnt = 1 := by dsimp [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
    exact ⟨fun j hj hne => by
        dsimp [rg3, rg2, rg1]; rw [updateReg_ne hne, updateReg_ne (by omega), updateReg_ne (by omega)],
      hZero3, by rw [hD3]; exact Nat.zero_le _, by rw [hD3, hCnt3, countNatLt_graphReach_zero hedge hSrcLt]⟩
  obtain ⟨hInvOut, hgeOut⟩ := nlBlockSteps_whileLt_sound hB0 x hVOuter hA3 hExW OutInv
    (fun rg _ cMid hvrg hOI _ hsB hpcB => by
      obtain ⟨hBel, hZ, _, hCntEq⟩ := hOI
      have hDLtLen : rg rD < regs rLen := by rwa [← hBel rLen hl hcL.symm]
      let offB := offW + 1
      have hAB : NLBlockAt P offB bOuter := nlBlockAt_whileLt_body hA3
      have hExB : offB + bOuter.length < P.length := by dsimp only [offB]; rw [nlWhileLt_length] at hExW; omega
      have hpcB' : pcOf B r cMid = offB + (1 + (1 + ((nlWhileLt rW rV bInner).length + (1 + 1)))) := by
        rw [hpcB]; dsimp only [offB, bOuter, bInner]; simp only [nlSeq_length, List.length_singleton]; omega
      obtain ⟨_, _, cB1, _, hsB1, hpcB1, hrB1⟩ := nlBlockSteps_seq_split hB0 x
        (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
          (nlBlockValid_seq (nlBlockValid_whileLt hR1 (by omega) (by omega) hVInner)
            (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
              (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])))))
        hAB hsB (pcOf_encodeCfg hB0 r _ _)
        (by simpa only [bOuter, nlSeq_length, List.length_singleton, Nat.add_assoc] using hpcB')
      have hrgB1 := nlBlockSteps_setConst_sound hB0 (by omega) hvrg (nlBlockAt_seq_left hAB) (by omega) hsB1 hpcB1
      let rgB1 := updateReg r B rg rNextCnt 0; have hvrB1 := validRegs_updateReg hB0 hvrg rNextCnt 0
      have hcB1 : cB1 = encodeCfg B r (offB + 1) rgB1 := by
        dsimp only [rgB1]; rw [← hrgB1]; simp only [List.length_singleton] at hpcB1; rw [← hpcB1]
        exact (encodeCfg_decode hB0 r cB1).symm
      have hAB1 := nlBlockAt_seq_right hAB; rw [List.length_singleton] at hAB1; rw [hcB1] at hrB1
      obtain ⟨_, _, cB2, _, hsB2, hpcB2, hrB2⟩ := nlBlockSteps_seq_split hB0 x
        (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (nlBlockValid_whileLt hR1 (by omega) (by omega) hVInner)
          (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
            (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))))
        hAB1 hrB1 (pcOf_encodeCfg hB0 r _ _)
        (by rw [hpcB']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
      have hrgB2 := nlBlockSteps_setConst_sound hB0 (by omega) hvrB1 (nlBlockAt_seq_left hAB1) (by omega) hsB2 hpcB2
      let rgB2 := updateReg r B rgB1 rW 0; have hvrB2 := validRegs_updateReg hB0 hvrB1 rW 0
      have hcB2 : cB2 = encodeCfg B r (offB + 1 + 1) rgB2 := by
        dsimp only [rgB2]; rw [← hrgB2]; simp only [List.length_singleton] at hpcB2; rw [← hpcB2]
        exact (encodeCfg_decode hB0 r cB2).symm
      have hAB2 := nlBlockAt_seq_right hAB1; rw [List.length_singleton] at hAB2; rw [hcB2] at hrB2
      obtain ⟨kBW, _, cBW, _, hsBW, hpcBW, hrBW⟩ := nlBlockSteps_seq_split hB0 x
        (nlBlockValid_whileLt hR1 (by omega) (by omega) hVInner)
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
          (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])))
        hAB2 hrB2 (pcOf_encodeCfg hB0 r _ _) (by rw [hpcB']; simp only [nlSeq_length, List.length_singleton]; omega)
      let offIn := offB + 1 + 1
      have hExIn : offIn + (nlWhileLt rW rV bInner).length < P.length := by
        dsimp only [offIn]; rw [nlWhileLt_length]
        dsimp only [bOuter] at hExB; simp only [nlSeq_length, List.length_singleton, nlWhileLt_length] at hExB; omega
      let InInv (rg' : Nat → Nat) : Prop :=
        (∀ j < base, j ≠ rCnt → rg' j = regs j) ∧ rg' rCnt = rg rCnt ∧ rg' rD = rg rD ∧
        rg' rZero = 0 ∧ rg' rW ≤ regs rV ∧
        rg' rNextCnt = countNatLt (fun u => graphReachBool edge (regs rV) (rg rD + 1) (regs rSrc) u) (rg' rW)
      have hInInv0 : InInv rgB2 := by
        have hW0 : rgB2 rW = 0 := by dsimp [rgB2]; rw [updateReg_same (by omega), Nat.zero_mod]
        have hN0 : rgB2 rNextCnt = 0 := by
          dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
        exact ⟨fun j hj hne => by
            dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBel j hj hne],
          by dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)],
          by dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)],
          by dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hZ],
          by rw [hW0]; exact Nat.zero_le _, by rw [hW0, hN0]; rfl⟩
      obtain ⟨hInvInEnd, hgeIn⟩ := nlBlockSteps_whileLt_sound hB0 x hVInner (nlBlockAt_seq_left hAB2) hExIn InInv
        (fun rgI _ cIM hvrgI hII _ hsI hpcI => by
          obtain ⟨hBI, hCI, hDI, hZI, _, hNI⟩ := hII
          have hWLt' : rgI (base + 1) < regs rV := by dsimp only [rW] at *; rwa [← hBI rV hv hcV.symm]
          obtain ⟨hB', hC', hD', hZ', hW', hN'⟩ := nlReachCountInner_sound eOracle hs hv hc hcS hcV hr hB_e hvrgI hBI
            hSrcLt hWLt' hVSq hZI (by rw [hCI, hDI]; exact hCntEq) (by rw [hDI]; exact hNI) heAgree hedge
            (nlBlockAt_whileLt_body (nlBlockAt_seq_left hAB2)) hsI hpcI
          exact ⟨hB', hC'.trans hCI, hD'.trans hDI, hZ', by dsimp only [rW]; rw [hW']; exact hWLt',
            by dsimp only [rNextCnt, rW]; rw [hN', hW', hDI]⟩)
        kBW rgB2 cBW hvrB2 hInInv0 hsBW hpcBW
      obtain ⟨hBE, _, hDE, hZE, hWLeE, hNE⟩ := hInvInEnd
      have hWE : decodeRegs B r cBW rW = regs rV := by
        rw [hBE rV hv hcV.symm] at hgeIn; exact Nat.le_antisymm hWLeE (Nat.not_lt.mp hgeIn)
      rw [hWE] at hNE
      have hvrBW := validRegs_decodeRegs hB0 r cBW
      have hcBW_eq : cBW = encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length) (decodeRegs B r cBW) := by
        rw [← hpcBW]; exact (encodeCfg_decode hB0 r cBW).symm
      have hAB3 := nlBlockAt_seq_right hAB2; rw [hcBW_eq] at hrBW
      obtain ⟨_, _, cB4, _, hsB4, hpcB4, hrB4⟩ := nlBlockSteps_seq_split hB0 x
        (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
        (h1 _ (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
        hAB3 hrBW (pcOf_encodeCfg hB0 r _ _) (by rw [hpcB']; simp only [nlSeq_length, List.length_singleton]; omega)
      have hrgB4 := nlBlockSteps_copy_sound hB0 (by omega) (by omega) hvrBW (nlBlockAt_seq_left hAB3)
        (by dsimp only [bOuter] at hExB; simp only [nlSeq_length, List.length_singleton] at hExB; omega)
        hsB4 (by simpa only [List.length_singleton] using hpcB4)
      let rgB4 := updateReg r B (decodeRegs B r cBW) rCnt (decodeRegs B r cBW rNextCnt)
      have hvrB4 := validRegs_updateReg hB0 hvrBW rCnt (decodeRegs B r cBW rNextCnt)
      have hcB4 : cB4 = encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1) rgB4 := by
        dsimp only [rgB4]; rw [← hrgB4]; simp only [List.length_singleton] at hpcB4; rw [← hpcB4]
        exact (encodeCfg_decode hB0 r cB4).symm
      have hAB4 := nlBlockAt_seq_right hAB3; rw [List.length_singleton] at hAB4; rw [hcB4] at hrB4
      have hpcB_end : offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1 + 1 = offB + bOuter.length := by
        dsimp only [bOuter, bInner]; simp only [nlSeq_length, List.length_singleton]; omega
      have hrgOut := nlBlockSteps_inc_sound hB0 (by omega) hvrB4 hAB4 (by rw [hpcB_end]; exact hExB)
        (by simpa only [List.length_singleton, hpcB_end] using hrB4) (by rw [hpcB, hpcB_end])
      rw [hrgOut]
      have hDLtB : rg rD + 1 < B := by have := (hvr rLen).1 (by omega); omega
      refine ⟨fun j hj hne => ?_, ?_, ?_, ?_⟩
      · rw [updateReg_ne (by omega), updateReg_ne hne, hBE j hj hne]
      · rw [updateReg_ne (by omega), updateReg_ne (by omega), hZE]
      · rw [updateReg_same (by omega), updateReg_ne (by omega), hDE, Nat.mod_eq_of_lt hDLtB]
        exact hDLtLen
      · rw [updateReg_ne (by omega), updateReg_same (by omega), updateReg_same (by omega),
          updateReg_ne (by omega), hDE, Nat.mod_eq_of_lt hDLtB,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by rw [hNE]; exact countNatLt_le _ _) ((hvr rV).1 (by omega))), hNE])
    _ rg3 cOut hvr3 hOutInv3 (by simpa only [offW, List.length_singleton, Nat.add_assoc] using hrest3)
    (by rw [hpcOut, nlReachCountBlock_length]; dsimp only [offW, bOuter, bInner]
        simp only [nlWhileLt_length, nlSeq_length, List.length_singleton]; omega)
  obtain ⟨hBelF, _, hDLeF, hCntF⟩ := hInvOut
  have hDF : decodeRegs B r cOut rD = regs rLen := by
    rw [hBelF rLen hl hcL.symm] at hgeOut; exact Nat.le_antisymm hDLeF (Nat.not_lt.mp hgeOut)
  rw [hDF] at hCntF; exact ⟨hCntF, hBelF⟩

private theorem nlReachCountOuter_seq_complete {P : List NLInstr} {r B offB : Nat}
    (rNextCnt rW rV rCnt rD : Nat) {x : Word} (bInner : List NLInstr) {k1 k2 kBW k4 k5 : Nat}
    {rg rgB1 rgB2 rgBW rgB4 rgB5 : Nat → Nat}
    (hsB1 : NLBlockSteps P r B x offB (offB + 1) k1 (encodeCfg B r offB rg) (encodeCfg B r (offB + 1) rgB1))
    (hsB2 : NLBlockSteps P r B x (offB + 1) (offB + 1 + 1) k2
      (encodeCfg B r (offB + 1) rgB1) (encodeCfg B r (offB + 1 + 1) rgB2))
    (hsBW : NLBlockSteps P r B x (offB + 1 + 1) (offB + 1 + 1 + (nlWhileLt rW rV bInner).length) kBW
      (encodeCfg B r (offB + 1 + 1) rgB2)
      (encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length) rgBW))
    (hsB4 : NLBlockSteps P r B x (offB + 1 + 1 + (nlWhileLt rW rV bInner).length)
      (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1) k4
      (encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length) rgBW)
      (encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1) rgB4))
    (hsB5 : NLBlockSteps P r B x (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1)
      (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1 + 1) k5
      (encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1) rgB4)
      (encodeCfg B r (offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1 + 1) rgB5)) :
    let bOuter := nlSeq [.det (.setConst rNextCnt 0 1)]
      (nlSeq [.det (.setConst rW 0 1)] (nlSeq (nlWhileLt rW rV bInner)
        (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)])))
    NLBlockSteps P r B x offB (offB + bOuter.length) (k1 + (k2 + (kBW + (k4 + k5))))
      (encodeCfg B r offB rg) (encodeCfg B r (offB + bOuter.length) rgB5) := by
  intro bOuter
  have hs45 := nlBlockSteps_seq (b₁ := [.det (.copy rCnt rNextCnt 1)]) (b₂ := [.det (.inc rD 1)]) hsB4
    (by simpa only [List.length_singleton] using hsB5)
  have hsW45 := nlBlockSteps_seq (b₁ := nlWhileLt rW rV bInner)
    (b₂ := nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)]) hsBW
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs45)
  have hs2W := nlBlockSteps_seq (b₁ := [.det (.setConst rW 0 1)])
    (b₂ := nlSeq (nlWhileLt rW rV bInner) (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)])) hsB2
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hsW45)
  have hsAll := nlBlockSteps_seq (b₁ := [.det (.setConst rNextCnt 0 1)])
    (b₂ := nlSeq [.det (.setConst rW 0 1)] (nlSeq (nlWhileLt rW rV bInner)
      (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)]))) hsB1
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs2W)
  have hL : (nlSeq [.det (.setConst rNextCnt 0 1)]
      (nlSeq [.det (.setConst rW 0 1)] (nlSeq (nlWhileLt rW rV bInner)
        (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)])))).length =
      1 + (1 + ((nlWhileLt rW rV bInner).length + (1 + 1))) := by
    simp only [nlSeq_length, List.length_singleton]
  have h1 : offB + (1 + (1 + ((nlWhileLt rW rV bInner).length + (1 + 1)))) =
      offB + 1 + 1 + (nlWhileLt rW rV bInner).length + 1 + 1 := by omega
  change NLBlockSteps P r B x offB (offB + (nlSeq _ _).length) _ _ _
  simpa only [bOuter, nlSeq_length, List.length_singleton, Nat.add_assoc] using hsAll

private theorem nlReachCountBlock_seq_complete {P : List NLInstr} {r B off : Nat}
    (rZero rD rCnt rLen : Nat) {x : Word} (bOuter : List NLInstr)
    {k1 k2 k3 kW : Nat} {regs rg1 rg2 rg3 rgOut : Nat → Nat}
    (hs1 : NLBlockSteps P r B x off (off + 1) k1 (encodeCfg B r off regs) (encodeCfg B r (off + 1) rg1))
    (hs2 : NLBlockSteps P r B x (off + 1) (off + 1 + 1) k2
      (encodeCfg B r (off + 1) rg1) (encodeCfg B r (off + 1 + 1) rg2))
    (hs3 : NLBlockSteps P r B x (off + 1 + 1) (off + 1 + 1 + 1) k3
      (encodeCfg B r (off + 1 + 1) rg2) (encodeCfg B r (off + 1 + 1 + 1) rg3))
    (hsW : NLBlockSteps P r B x (off + 1 + 1 + 1) (off + 1 + 1 + 1 + (nlWhileLt rD rLen bOuter).length) kW
      (encodeCfg B r (off + 1 + 1 + 1) rg3)
      (encodeCfg B r (off + 1 + 1 + 1 + (nlWhileLt rD rLen bOuter).length) rgOut)) :
    let blk := nlSeq [.det (.setConst rZero 0 1)]
      (nlSeq [.det (.setConst rD 0 1)] (nlSeq [.det (.setConst rCnt 1 1)] (nlWhileLt rD rLen bOuter)))
    NLBlockSteps P r B x off (off + blk.length) (k1 + (k2 + (k3 + kW)))
      (encodeCfg B r off regs) (encodeCfg B r (off + blk.length) rgOut) := by
  intro blk
  have hs3W := nlBlockSteps_seq (b₁ := [.det (.setConst rCnt 1 1)]) (b₂ := nlWhileLt rD rLen bOuter) hs3
    (by simpa only [List.length_singleton] using hsW)
  have hs23W := nlBlockSteps_seq (b₁ := [.det (.setConst rD 0 1)])
    (b₂ := nlSeq [.det (.setConst rCnt 1 1)] (nlWhileLt rD rLen bOuter)) hs2
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs3W)
  have hsAll := nlBlockSteps_seq (b₁ := [.det (.setConst rZero 0 1)])
    (b₂ := nlSeq [.det (.setConst rD 0 1)] (nlSeq [.det (.setConst rCnt 1 1)] (nlWhileLt rD rLen bOuter))) hs1
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs23W)
  have hL : blk.length = 1 + (1 + (1 + (nlWhileLt rD rLen bOuter).length)) := by
    dsimp only [blk]; simp only [nlSeq_length, List.length_singleton]
  have h1 : off + (1 + (1 + (1 + (nlWhileLt rD rLen bOuter).length))) =
      off + 1 + 1 + 1 + (nlWhileLt rD rLen bOuter).length := by omega
  change NLBlockSteps P r B x off (off + blk.length) _ _ _
  simpa only [blk, nlSeq_length, List.length_singleton, Nat.add_assoc] using hsAll

/-- Completeness of `nlReachCountBlock`: whenever `regs[rSrc] < regs[rV]` and `regs[rV]^2 < B`,
there exists an exiting trace computing the exact reachability count in `rCnt` and preserving `< base` (`≠ rCnt`). -/
theorem nlReachCountBlock_complete {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {base rSrc rLen rV rCnt r B : Nat} {x : Word}
    {edge : Nat → Nat → Bool} {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hs : rSrc < base) (hl : rLen < base) (hv : rV < base) (hc : rCnt < base)
    (hcS : rCnt ≠ rSrc) (hcL : rCnt ≠ rLen) (hcV : rCnt ≠ rV)
    (hr : base + nlReachCountScratch eOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B) (hvr : ValidRegs B r regs)
    (hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ rCnt → rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hAt : NLBlockAt P off (nlReachCountBlock eOracle base rSrc rLen rV rCnt))
    (hEx : off + (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off
        (off + (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlReachCountBlock eOracle base rSrc rLen rV rCnt).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' rCnt = countNatLt (fun u => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) u) (regs rV) ∧
      ∀ j < base, j ≠ rCnt → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 eOracle.minExp) x.length) hB_e)
  let rD := base; let rW := base + 1; let rNextCnt := base + 2; let rZero := base + 4
  let bInner := nlReachCountInner eOracle base rSrc rV rCnt
  let bOuter := nlSeq [.det (.setConst rNextCnt 0 1)]
    (nlSeq [.det (.setConst rW 0 1)] (nlSeq (nlWhileLt rW rV bInner)
      (nlSeq [.det (.copy rCnt rNextCnt 1)] [.det (.inc rD 1)])))
  have hr9 : base + 9 ≤ r := by dsimp [nlReachCountScratch] at hr; omega
  obtain ⟨k1, hs1⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlReachCountBlock_length] at hEx; omega)
  let rg1 := updateReg r B regs rZero 0; have hvr1 := validRegs_updateReg hB0 hvr rZero 0
  have hA1 := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
  obtain ⟨k2, hs2⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr1 (nlBlockAt_seq_left hA1)
    (by rw [nlReachCountBlock_length] at hEx; omega)
  let rg2 := updateReg r B rg1 rD 0; have hvr2 := validRegs_updateReg hB0 hvr1 rD 0
  have hA2 := nlBlockAt_seq_right hA1; rw [List.length_singleton] at hA2
  obtain ⟨k3, hs3⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlReachCountBlock_length] at hEx; omega)
  let rg3 := updateReg r B rg2 rCnt 1; have hvr3 := validRegs_updateReg hB0 hvr2 rCnt 1
  have hA3 : NLBlockAt P (off + 1 + 1 + 1) (nlWhileLt rD rLen bOuter) := by
    have := nlBlockAt_seq_right hA2; rw [List.length_singleton] at this; exact this
  let offW := off + 1 + 1 + 1
  have hExW : offW + (nlWhileLt rD rLen bOuter).length < P.length := by
    rw [nlReachCountBlock_length] at hEx; dsimp only [offW, bOuter, bInner]
    rw [nlWhileLt_length, nlSeq_length, nlSeq_length, nlSeq_length, nlSeq_length]; simp; omega
  let OutInv (rg : Nat → Nat) : Prop :=
    ValidRegs B r rg ∧ (∀ j < base, j ≠ rCnt → rg j = regs j) ∧ rg rZero = 0 ∧ rg rD ≤ regs rLen ∧
    rg rCnt = countNatLt (fun u => graphReachBool edge (regs rV) (rg rD) (regs rSrc) u) (regs rV)
  have hOutInv3 : OutInv rg3 := by
    have hZero3 : rg3 rZero = 0 := by
      dsimp [rg3, rg2, rg1]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hD3 : rg3 rD = 0 := by
      dsimp [rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hCnt3 : rg3 rCnt = 1 := by dsimp [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
    exact ⟨hvr3, fun j hj hne => by
        dsimp [rg3, rg2, rg1]; rw [updateReg_ne hne, updateReg_ne (by omega), updateReg_ne (by omega)],
      hZero3, by rw [hD3]; exact Nat.zero_le _, by rw [hD3, hCnt3, countNatLt_graphReach_zero hedge hSrcLt]⟩
  obtain ⟨kW, rgOut, hsW, hInvOut, hgeOut⟩ := nlBlockSteps_whileLt_complete hB0 x hA3 hExW OutInv
    (fun rg hvrg hOI _ => by
      obtain ⟨_, hBel, hZ, _, hCntEq⟩ := hOI
      have hDLtLen : rg rD < regs rLen := by rwa [← hBel rLen hl hcL.symm]
      let offB := offW + 1
      have hAB : NLBlockAt P offB bOuter := nlBlockAt_whileLt_body hA3
      have hExB : offB + bOuter.length < P.length := by dsimp only [offB]; rw [nlWhileLt_length] at hExW; omega
      have hBOutLen : bOuter.length = 1 + (1 + ((nlWhileLt rW rV bInner).length + (1 + 1))) := by
        dsimp only [bOuter]; simp only [nlSeq_length, List.length_singleton]
      obtain ⟨kB1, hsB1⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvrg (nlBlockAt_seq_left hAB)
        (by rw [hBOutLen] at hExB; omega)
      let rgB1 := updateReg r B rg rNextCnt 0; have hvrB1 := validRegs_updateReg hB0 hvrg rNextCnt 0
      have hAB1 := nlBlockAt_seq_right hAB; rw [List.length_singleton] at hAB1
      obtain ⟨kB2, hsB2⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvrB1 (nlBlockAt_seq_left hAB1)
        (by rw [hBOutLen] at hExB; omega)
      let rgB2 := updateReg r B rgB1 rW 0; have hvrB2 := validRegs_updateReg hB0 hvrB1 rW 0
      have hAB2 := nlBlockAt_seq_right hAB1; rw [List.length_singleton] at hAB2
      let offIn := offB + 1 + 1
      have hExIn : offIn + (nlWhileLt rW rV bInner).length < P.length := by
        rw [hBOutLen] at hExB; dsimp only [offIn]; omega
      let InInv (rg' : Nat → Nat) : Prop :=
        ValidRegs B r rg' ∧ (∀ j < base, j ≠ rCnt → rg' j = regs j) ∧ rg' rCnt = rg rCnt ∧
        rg' rD = rg rD ∧ rg' rZero = 0 ∧ rg' rW ≤ regs rV ∧
        rg' rNextCnt = countNatLt (fun u => graphReachBool edge (regs rV) (rg rD + 1) (regs rSrc) u) (rg' rW)
      have hInInv0 : InInv rgB2 := by
        have hW0 : rgB2 rW = 0 := by dsimp [rgB2]; rw [updateReg_same (by omega), Nat.zero_mod]
        have hN0 : rgB2 rNextCnt = 0 := by
          dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
        exact ⟨hvrB2, fun j hj hne => by
            dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBel j hj hne],
          by dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)],
          by dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)],
          by dsimp [rgB2, rgB1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hZ],
          by rw [hW0]; exact Nat.zero_le _, by rw [hW0, hN0]; rfl⟩
      obtain ⟨kBW, rgBW, hsBW, hInvInEnd, hgeIn⟩ := nlBlockSteps_whileLt_complete hB0 x
        (nlBlockAt_seq_left hAB2) hExIn InInv
        (fun rgI hvrgI hII _ => by
          obtain ⟨_, hBI, hCI, hDI, hZI, _, hNI⟩ := hII
          have hWLt' : rgI (base + 1) < regs rV := by dsimp only [rW] at *; rwa [← hBI rV hv hcV.symm]
          have hExI : offIn + 1 + bInner.length < P.length := by
            have hW := nlWhileLt_length rW rV bInner
            rw [hW] at hExIn
            have hEq : offIn + (1 + bInner.length + 1) = offIn + 1 + bInner.length + 1 := by omega
            rw [hEq] at hExIn
            exact Nat.lt_trans (Nat.lt_succ_self _) hExIn
          obtain ⟨kI, rgI', hsI, hvrI', hB', hC', hD', hZ', hW', hN'⟩ := nlReachCountInner_complete eOracle
            hs hv hc hcS hcV hr hB_e hvrgI hBI hSrcLt hWLt' hVSq hZI (by rw [hCI, hDI]; exact hCntEq)
            (by rw [hDI]; exact hNI) heAgree hedge (nlBlockAt_whileLt_body (nlBlockAt_seq_left hAB2)) hExI
          have hV' : rgI' rV = regs rV := hB' rV hv hcV.symm
          refine ⟨kI, rgI', hsI, hvrI', ⟨hvrI', hB', hC'.trans hCI, hD'.trans hDI, hZ',
            by dsimp only [rW]; rw [hW']; exact hWLt', by dsimp only [rNextCnt, rW]; rw [hN', hW', hDI]⟩, ?_⟩
          dsimp only [rW]; rw [hV', hBI rV hv hcV.symm, hW']; exact Nat.sub_lt_sub_left hWLt' (Nat.lt_succ_self _))
        rgB2 hvrB2 hInInv0
      obtain ⟨hvrBW, hBE, _, hDE, hZE, hWLeE, hNE⟩ := hInvInEnd
      have hWE : rgBW rW = regs rV := by
        rw [hBE rV hv hcV.symm] at hgeIn; exact Nat.le_antisymm hWLeE (Nat.not_lt.mp hgeIn)
      rw [hWE] at hNE
      have hAB3 := nlBlockAt_seq_right hAB2
      obtain ⟨kB4, hsB4⟩ := nlBlockSteps_copy_complete x hB0 (by omega) (by omega) hvrBW (nlBlockAt_seq_left hAB3)
        (by rw [hBOutLen] at hExB; omega)
      let rgB4 := updateReg r B rgBW rCnt (rgBW rNextCnt)
      have hvrB4 := validRegs_updateReg hB0 hvrBW rCnt (rgBW rNextCnt)
      have hAB4 := nlBlockAt_seq_right hAB3; rw [List.length_singleton] at hAB4
      obtain ⟨kB5, hsB5⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvrB4 hAB4
        (by rw [hBOutLen] at hExB; omega)
      let rgB5 := updateReg r B rgB4 rD (rgB4 rD + 1); have hvrB5 := validRegs_updateReg hB0 hvrB4 rD (rgB4 rD + 1)
      have hsAll := nlReachCountOuter_seq_complete rNextCnt rW rV rCnt rD bInner hsB1 hsB2 hsBW hsB4
        (by simpa only [List.length_singleton, Nat.add_assoc] using hsB5)
      have hDLtB : rg rD + 1 < B := by have := (hvr rLen).1 (by omega); omega
      have hLen' : rgB5 rLen = regs rLen := by
        dsimp [rgB5, rgB4]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBE rLen hl hcL.symm]
      refine ⟨_, rgB5, hsAll, hvrB5, ⟨hvrB5,
        fun j hj hne => by dsimp [rgB5, rgB4]; rw [updateReg_ne (by omega), updateReg_ne hne, hBE j hj hne],
        by dsimp [rgB5, rgB4]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hZE],
        by dsimp [rgB5, rgB4]
           rw [updateReg_same (by omega), updateReg_ne (by omega), hDE, Nat.mod_eq_of_lt hDLtB]
           exact hDLtLen,
        by dsimp [rgB5, rgB4]; rw [updateReg_ne (by omega), updateReg_same (by omega), updateReg_same (by omega),
            updateReg_ne (by omega), hDE, Nat.mod_eq_of_lt hDLtB,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by rw [hNE]; exact countNatLt_le _ _)
              ((hvr rV).1 (by omega))), hNE]⟩, ?_⟩
      rw [hLen', hBel rLen hl hcL.symm]
      dsimp only [rgB5, rgB4]
      rw [updateReg_same (by omega), updateReg_ne (by omega), hDE, Nat.mod_eq_of_lt hDLtB]
      exact Nat.sub_lt_sub_left hDLtLen (Nat.lt_succ_self _))
    rg3 hvr3 hOutInv3
  obtain ⟨hvrF, hBelF, _, hDLeF, hCntF⟩ := hInvOut
  have hDF : rgOut rD = regs rLen := by
    rw [hBelF rLen hl hcL.symm] at hgeOut; exact Nat.le_antisymm hDLeF (Nat.not_lt.mp hgeOut)
  rw [hDF] at hCntF
  have hBlock : nlReachCountBlock eOracle base rSrc rLen rV rCnt =
      nlSeq [.det (.setConst rZero 0 1)]
        (nlSeq [.det (.setConst rD 0 1)] (nlSeq [.det (.setConst rCnt 1 1)] (nlWhileLt rD rLen bOuter))) := rfl
  have hsAll := nlReachCountBlock_seq_complete rZero rD rCnt rLen bOuter
    (by simpa only [List.length_singleton] using hs1)
    (by simpa only [List.length_singleton] using hs2)
    (by simpa only [List.length_singleton] using hs3)
    (by simpa only [offW] using hsW)
  rw [← hBlock] at hsAll
  exact ⟨_, rgOut, hsAll, hvrF, hCntF, hBelF⟩

/-- Parameterized reachability-existence block (`nlReachExistsBlock`): writes `1` to `outReg` iff
there exists `t < regs[rV]` reachable from `regs[rSrc]` within `regs[rLen]` steps satisfying `accOracle`. -/
def nlReachExistsBlock {ePred accPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (accOracle : NLVertexOracle minBase rV accPred)
    (base rSrc rLen outReg : Nat) : List NLInstr :=
  let rCnt := base; let rHit := base + 1; let rZero := base + 2; let subBase := base + 3
  nlSeq (nlReachCountBlock eOracle subBase rSrc rLen rV rCnt)
    (nlSeq (nlScanReachFilterBlock eOracle accOracle subBase rSrc rLen rCnt rHit)
      (nlSeq [.det (.setConst rZero 0 1)]
        (nlIfEq rHit rZero [.det (.setConst outReg 0 1)] [.det (.setConst outReg 1 1)])))

/-- Scratch register requirement of `nlReachExistsBlock` above `base`. -/
def nlReachExistsScratch {ePred accPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (accOracle : NLVertexOracle minBase rV accPred) : Nat :=
  3 + max (nlReachCountScratch eOracle) (4 + max (6 + eOracle.scratch) accOracle.scratch)

/-- Length of `nlReachExistsBlock`. -/
theorem nlReachExistsBlock_length {ePred accPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (accOracle : NLVertexOracle minBase rV accPred)
    (base rSrc rLen outReg : Nat) :
    (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length =
      (nlReachCountBlock eOracle (base + 3) rSrc rLen rV base).length +
        (nlScanReachFilterBlock eOracle accOracle (base + 3) rSrc rLen base (base + 1)).length + 5 := by
  simp only [nlReachExistsBlock, nlSeq_length, nlIfEq_length, List.length_singleton]; omega

/-- Structural validity of `nlReachExistsBlock`. -/
theorem nlReachExistsBlock_valid {ePred accPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (accOracle : NLVertexOracle minBase rV accPred)
    {base rSrc rLen outReg : Nat} (hmin : minBase ≤ base + 7)
    (hs : rSrc < base) (hl : rLen < base) (hv : rV < base) (ho : outReg < base) :
    NLBlockValid (base + nlReachExistsScratch eOracle accOracle) 0
      (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg) := by
  let R := base + nlReachExistsScratch eOracle accOracle
  have hr3 : base + 3 ≤ R := by dsimp [R, nlReachExistsScratch, nlReachCountScratch]; omega
  have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hRC := nlBlockValid_mono (r₁ := base + 3 + nlReachCountScratch eOracle) (r₂ := R)
    (b₁ := 0) (b₂ := 0) (by dsimp [R, nlReachExistsScratch]; omega) (Nat.le_refl 0)
    (nlReachCountBlock_valid eOracle (base := base + 3) (rSrc := rSrc) (rLen := rLen) (rV := rV) (rCnt := base)
      (by omega) (by omega) (by omega) (by omega))
  have hSF := nlBlockValid_mono (r₁ := base + 3 + 4 + max (6 + eOracle.scratch) accOracle.scratch) (r₂ := R)
    (b₁ := 0) (b₂ := 0) (by dsimp [R, nlReachExistsScratch]; omega) (Nat.le_refl 0)
    (nlScanReachFilterBlock_valid eOracle accOracle (base := base + 3) (rSrc := rSrc) (rLen := rLen)
      (rKnown := base) (rCnt := base + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact nlBlockValid_seq hRC (nlBlockValid_seq hSF (nlBlockValid_seq
    (h1 _ (by simp [LSInstr.valid, R, nlReachExistsScratch]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_ifEq hR1 (by omega) (by omega)
      (h1 _ (by simp [LSInstr.valid, R]; try omega) rfl (by simp [LSInstr.preservesBelow]))
      (h1 _ (by simp [LSInstr.valid, R]; try omega) rfl (by simp [LSInstr.preservesBelow])))))

/-- Soundness of `nlReachExistsBlock`: any exiting trace writes `1` to `outReg` iff some `t < V`
reachable from `src` in `≤ len` steps satisfies `acc`, preserving `< base` (`≠ outReg`). -/
theorem nlReachExistsBlock_sound {ePred accPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (accOracle : NLVertexOracle minBase rV accPred)
    {base rSrc rLen outReg r B : Nat} {x : Word}
    {edge : Nat → Nat → Bool} {acc : Nat → Bool}
    {P : List NLInstr} {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hmin : minBase ≤ base + 7) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base) (ho : outReg < base)
    (_hoS : outReg ≠ rSrc) (_hoL : outReg ≠ rLen) (_hoV : outReg ≠ rV)
    (hr : base + nlReachExistsScratch eOracle accOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B)
    (hB_a : lsRegBound accOracle.minExp x.length ≤ B)
    (hvr : ValidRegs B r regs) (hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ outReg → rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (haAgree : ∀ rg u, (∀ j < base, j ≠ outReg → rg j = regs j) → u < regs rV →
      accPred x rg u = acc u)
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hAt : NLBlockAt P off (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg))
    (hSteps : NLBlockSteps P r B x off
      (off + (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length) :
    let rg' := decodeRegs B r cOut
    rg' outReg =
      (if 0 < countNatLt (fun t => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) t && acc t) (regs rV)
        then 1 else 0) ∧
    ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 eOracle.minExp) x.length) hB_e)
  have hB_orc : lsRegBound eOracle.minExp x.length ≤ B :=
    Nat.le_trans (lsRegBound_mono (le_max_right 1 _) x.length) hB_e
  have hExit : off + (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  let rCnt := base; let rHit := base + 1; let rZero := base + 2; let subBase := base + 3
  let bRC := nlReachCountBlock eOracle subBase rSrc rLen rV rCnt
  let bSF := nlScanReachFilterBlock eOracle accOracle subBase rSrc rLen rCnt rHit
  let bIf := nlIfEq rHit rZero [.det (.setConst outReg 0 1)] [.det (.setConst outReg 1 1)]
  have hVRC : NLBlockValid r 0 bRC := nlBlockValid_mono
    (by dsimp [subBase, nlReachExistsScratch] at hr ⊢; omega) (Nat.le_refl 0)
    (nlReachCountBlock_valid eOracle (by omega) (by omega) (by omega) (by omega))
  have hVSF : NLBlockValid r 0 bSF := nlBlockValid_mono
    (by dsimp [subBase, nlReachExistsScratch] at hr ⊢; omega) (Nat.le_refl 0)
    (nlScanReachFilterBlock_valid eOracle accOracle (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hR1 : 1 ≤ r := by dsimp [nlReachExistsScratch, nlReachCountScratch] at hr; omega
  have hr3 : base + 3 ≤ r := by dsimp [nlReachExistsScratch, nlReachCountScratch] at hr; omega
  have hVIf : NLBlockValid r 0 bIf := nlBlockValid_ifEq hR1 (by omega) (by omega)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
  have hbIfL : bIf.length = 4 := by simp only [bIf, nlIfEq_length, List.length_singleton]
  have hpc' : pcOf B r cOut = off + (bRC.length + (bSF.length + (1 + bIf.length))) := by
    rw [hpcOut, nlReachExistsBlock_length, hbIfL]; dsimp only [bRC, bSF, subBase, rCnt, rHit]; omega
  obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x hVRC
    (nlBlockValid_seq hVSF (nlBlockValid_seq
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])) hVIf))
    hAt (by simpa only [nlReachExistsBlock, nlSeq_length, Nat.add_assoc] using hSteps)
    (pcOf_encodeCfg hB0 r _ _) (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hpc')
  obtain ⟨hCnt1, hBel1⟩ := nlReachCountBlock_sound eOracle (base := subBase) (rSrc := rSrc)
    (rLen := rLen) (rV := rV) (rCnt := rCnt) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by dsimp [subBase, nlReachExistsScratch] at hr ⊢; omega)
    hB_e hvr hSrcLt hVSq
    (fun rg idx hrg hidx => heAgree rg idx (fun j hj _ => hrg j (by omega) (by omega)) hidx)
    hedge (nlBlockAt_seq_left hAt) hs1 hpc1
  let rg1 := decodeRegs B r c1
  have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
  have hc1Eq : c1 = encodeCfg B r (off + bRC.length) rg1 := by
    dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
  have hA1 : NLBlockAt P (off + bRC.length) (nlSeq bSF (nlSeq [.det (.setConst rZero 0 1)] bIf)) :=
    nlBlockAt_seq_right hAt
  rw [hc1Eq] at hrest1
  obtain ⟨_, _, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB0 x hVSF
    (nlBlockValid_seq
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])) hVIf)
    hA1 (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hrest1)
    (pcOf_encodeCfg hB0 r _ _) (by rw [hpc']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  have hSrceq : rg1 rSrc = regs rSrc := hBel1 rSrc (by omega) (by omega)
  have hLeneq : rg1 rLen = regs rLen := hBel1 rLen (by omega) (by omega)
  have hVReq : rg1 rV = regs rV := hBel1 rV (by omega) (by omega)
  obtain ⟨hHit2, hBel2⟩ := nlScanReachFilterBlock_sound eOracle accOracle (base := subBase)
    (rSrc := rSrc) (rLen := rLen) (rKnown := rCnt) (rCnt := rHit) (regs := rg1)
    (by dsimp [subBase]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by dsimp [subBase, nlReachExistsScratch] at hr ⊢; omega)
    hB_orc hB_a hB2 hvr1 (by rw [hSrceq, hVReq]; exact hSrcLt) (by rw [hVReq]; exact hVSq)
    (fun rg idx hrg hidx => by
      rw [hVReq]
      exact heAgree rg idx (fun j hj _ =>
        (hrg j (by omega) (by omega)).trans (hBel1 j (by omega) (by omega)))
        (by rw [← hVReq]; exact hidx))
    (fun rg u hrg hu => haAgree rg u (fun j hj _ =>
        (hrg j (by omega) (by omega)).trans (hBel1 j (by omega) (by omega)))
        (by rw [← hVReq]; exact hu))
    (fun u v hu huv => by rw [hVReq] at hu ⊢; exact hedge u v hu huv)
    (by rw [hVReq, hLeneq, hSrceq]; exact hCnt1) (nlBlockAt_seq_left hA1) hs2 hpc2
  rw [hVReq, hLeneq, hSrceq] at hHit2
  let rg2 := decodeRegs B r c2
  change rg2 rHit = _ at hHit2
  have hvr2 : ValidRegs B r rg2 := validRegs_decodeRegs hB0 r c2
  have hc2Eq : c2 = encodeCfg B r (off + bRC.length + bSF.length) rg2 := by
    dsimp only [rg2]; rw [← hpc2]; exact (encodeCfg_decode hB0 r c2).symm
  have hA2 : NLBlockAt P (off + bRC.length + bSF.length) (nlSeq [.det (.setConst rZero 0 1)] bIf) :=
    nlBlockAt_seq_right hA1
  rw [hc2Eq] at hrest2
  obtain ⟨_, _, c3, _, hs3, hpc3, hrest3⟩ := nlBlockSteps_seq_split hB0 x
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])) hVIf
    hA2 hrest2 (pcOf_encodeCfg hB0 r _ _) (by rw [hpc']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  have hrg3 := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlReachExistsBlock_length] at hExit; dsimp only [bRC, bSF, subBase, rCnt, rHit] at ⊢; omega)
    hs3 (by simpa only [List.length_singleton] using hpc3)
  let rg3 := updateReg r B rg2 rZero 0
  have hvr3 : ValidRegs B r rg3 := validRegs_updateReg hB0 hvr2 rZero 0
  have hc3Eq : c3 = encodeCfg B r (off + bRC.length + bSF.length + 1) rg3 := by
    dsimp only [rg3]; rw [← hrg3]; simp only [List.length_singleton] at hpc3; rw [← hpc3]
    exact (encodeCfg_decode hB0 r c3).symm
  have hA3 : NLBlockAt P (off + bRC.length + bSF.length + 1) bIf := by
    have := nlBlockAt_seq_right hA2; rw [List.length_singleton] at this; exact this
  rw [hc3Eq] at hrest3
  have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
    hA3 hvr3
    (by simp only [List.length_singleton, Nat.add_assoc] at hrest3 ⊢; exact hrest3)
    (by rw [hpcOut, nlReachExistsBlock_length, hbIfL]; dsimp only [bRC, bSF, subBase, rCnt, rHit]; omega)
  have hHit3 : rg3 rHit = rg2 rHit := by dsimp [rg3]; rw [updateReg_ne (by omega)]
  have hZero3 : rg3 rZero = 0 := by dsimp [rg3]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hPres3 : ∀ j < base, rg3 j = regs j := fun j hj => by
    have h1 : rg3 j = rg2 j := by dsimp [rg3]; rw [updateReg_ne (by omega)]
    exact h1.trans ((hBel2 j (by omega) (by omega)).trans (hBel1 j (by omega) (by omega)))
  have hL : (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length = bRC.length + bSF.length + 5 :=
    nlReachExistsBlock_length eOracle accOracle base rSrc rLen outReg
  rcases Nat.eq_zero_or_pos (rg2 rHit) with h0 | hpos
  · obtain ⟨_, cM, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hHit3, hZero3, h0])
    have hrgM := nlBlockSteps_setConst_sound hB0 (by omega) hvr3 (nlBlockAt_branch2_left hA3)
      (by rw [hL] at hExit; omega)
      hsM (by simpa only [List.length_singleton] using hpcM)
    rw [hEqM, hrgM, ← hHit2, h0]
    exact ⟨by rw [updateReg_same (by omega), Nat.zero_mod]; rfl,
      fun j hj hjne => by rw [updateReg_ne hjne, hPres3 j hj]⟩
  · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hHit3, hZero3]; omega)
    have hrgE := nlBlockSteps_setConst_sound hB0 (by omega) hvr3 (nlBlockAt_branch2_right hA3)
      (by rw [hL] at hExit; simp only [List.length_singleton]; omega)
      (by simp only [nlIfEq_length, List.length_singleton] at hsE ⊢; exact hsE)
      (by rw [hpcOut, hL]; simp only [List.length_singleton]; omega)
    rw [hrgE, ← hHit2]
    refine ⟨by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega : 1 < B)]
               split_ifs with h; rfl; exact absurd hpos h,
      fun j hj hjne => by rw [updateReg_ne hjne, hPres3 j hj]⟩

private theorem nlReachExistsBlock_seq_complete {P : List NLInstr} {r B off : Nat} (rZero : Nat) {x : Word}
    (bRC bSF bIf : List NLInstr) {k1 k2 k3 k4 : Nat} {regs rg1 rg2 rg3 rg4 : Nat → Nat}
    (hs1 : NLBlockSteps P r B x off (off + bRC.length) k1
      (encodeCfg B r off regs) (encodeCfg B r (off + bRC.length) rg1))
    (hs2 : NLBlockSteps P r B x (off + bRC.length) (off + bRC.length + bSF.length) k2
      (encodeCfg B r (off + bRC.length) rg1) (encodeCfg B r (off + bRC.length + bSF.length) rg2))
    (hs3 : NLBlockSteps P r B x (off + bRC.length + bSF.length) (off + bRC.length + bSF.length + 1) k3
      (encodeCfg B r (off + bRC.length + bSF.length) rg2) (encodeCfg B r (off + bRC.length + bSF.length + 1) rg3))
    (hs4 : NLBlockSteps P r B x (off + bRC.length + bSF.length + 1) (off + bRC.length + bSF.length + 1 + bIf.length) k4
      (encodeCfg B r (off + bRC.length + bSF.length + 1) rg3)
      (encodeCfg B r (off + bRC.length + bSF.length + 1 + bIf.length) rg4)) :
    let blk := nlSeq bRC (nlSeq bSF (nlSeq [.det (.setConst rZero 0 1)] bIf))
    NLBlockSteps P r B x off (off + blk.length) (k1 + (k2 + (k3 + k4)))
      (encodeCfg B r off regs) (encodeCfg B r (off + blk.length) rg4) := by
  intro blk
  have hL : blk.length = bRC.length + (bSF.length + (1 + bIf.length)) := by
    dsimp only [blk]; simp only [nlSeq_length, List.length_singleton]
  have hEq : off + blk.length = off + (bRC.length + (bSF.length + (1 + bIf.length))) := by rw [hL]
  have hs34 := nlBlockSteps_seq (b₁ := [.det (.setConst rZero 0 1)]) (b₂ := bIf)
    (by simpa only [List.length_singleton] using hs3) (by simpa only [List.length_singleton] using hs4)
  have hs234 := nlBlockSteps_seq (b₁ := bSF) (b₂ := nlSeq [.det (.setConst rZero 0 1)] bIf) hs2
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs34)
  have hsAll := nlBlockSteps_seq (b₁ := bRC) (b₂ := nlSeq bSF (nlSeq [.det (.setConst rZero 0 1)] bIf)) hs1
    (by simpa only [nlSeq_length, List.length_singleton, Nat.add_assoc] using hs234)
  change NLBlockSteps P r B x off (off + blk.length) _ _ _
  rwa [← hEq] at hsAll

/-- Completeness of `nlReachExistsBlock`. -/
theorem nlReachExistsBlock_complete {ePred accPred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {minBase rV : Nat} (accOracle : NLVertexOracle minBase rV accPred)
    {base rSrc rLen outReg r B : Nat} {x : Word}
    {edge : Nat → Nat → Bool} {acc : Nat → Bool}
    {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hmin : minBase ≤ base + 7) (hs : rSrc < base) (hl : rLen < base) (hv : rV < base) (ho : outReg < base)
    (_hoS : outReg ≠ rSrc) (_hoL : outReg ≠ rLen) (_hoV : outReg ≠ rV)
    (hr : base + nlReachExistsScratch eOracle accOracle ≤ r)
    (hB_e : lsRegBound (max 1 eOracle.minExp) x.length ≤ B)
    (hB_a : lsRegBound accOracle.minExp x.length ≤ B)
    (hvr : ValidRegs B r regs) (hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ rg idx, (∀ j < base, j ≠ outReg → rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (haAgree : ∀ rg u, (∀ j < base, j ≠ outReg → rg j = regs j) → u < regs rV →
      accPred x rg u = acc u)
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hAt : NLBlockAt P off (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg))
    (hEx : off + (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off
        (off + (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlReachExistsBlock eOracle accOracle base rSrc rLen outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg =
        (if 0 < countNatLt (fun t => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) t && acc t) (regs rV)
          then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB_e
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 eOracle.minExp) x.length) hB_e)
  have hB_orc : lsRegBound eOracle.minExp x.length ≤ B :=
    Nat.le_trans (lsRegBound_mono (le_max_right 1 _) x.length) hB_e
  let rCnt := base; let rHit := base + 1; let rZero := base + 2; let subBase := base + 3
  let bRC := nlReachCountBlock eOracle subBase rSrc rLen rV rCnt
  let bSF := nlScanReachFilterBlock eOracle accOracle subBase rSrc rLen rCnt rHit
  let bIf := nlIfEq rHit rZero [.det (.setConst outReg 0 1)] [.det (.setConst outReg 1 1)]
  obtain ⟨k1, rg1, hs1, hvr1, hCnt1, hBel1⟩ := nlReachCountBlock_complete eOracle (base := subBase)
    (rSrc := rSrc) (rLen := rLen) (rV := rV) (rCnt := rCnt) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by dsimp [subBase, nlReachExistsScratch] at hr ⊢; omega)
    hB_e hvr hSrcLt hVSq
    (fun rg idx hrg hidx => heAgree rg idx (fun j hj _ => hrg j (by omega) (by omega)) hidx)
    hedge (nlBlockAt_seq_left hAt)
    (by rw [nlReachExistsBlock_length] at hEx; dsimp only [bRC, subBase, rCnt]; omega)
  have hA1 : NLBlockAt P (off + bRC.length) (nlSeq bSF (nlSeq [.det (.setConst rZero 0 1)] bIf)) :=
    nlBlockAt_seq_right hAt
  have hSrceq : rg1 rSrc = regs rSrc := hBel1 rSrc (by omega) (by omega)
  have hLeneq : rg1 rLen = regs rLen := hBel1 rLen (by omega) (by omega)
  have hVReq : rg1 rV = regs rV := hBel1 rV (by omega) (by omega)
  obtain ⟨k2, rg2, hs2, hvr2, hHit2, hBel2⟩ := nlScanReachFilterBlock_complete eOracle accOracle (base := subBase)
    (rSrc := rSrc) (rLen := rLen) (rKnown := rCnt) (rCnt := rHit)
    (by dsimp [subBase]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by dsimp [subBase, nlReachExistsScratch] at hr ⊢; omega)
    hB_orc hB_a hB2 hvr1 (by rw [hSrceq, hVReq]; exact hSrcLt) (by rw [hVReq]; exact hVSq)
    (fun rg idx hrg hidx => by
      rw [hVReq]
      exact heAgree rg idx (fun j hj _ => by rw [hrg j (by omega) (by omega), hBel1 j (by omega) (by omega)])
        (by rw [← hVReq]; exact hidx))
    (fun rg u hrg hu => haAgree rg u (fun j hj _ => by
      rw [hrg j (by omega) (by omega), hBel1 j (by omega) (by omega)]) (by rw [← hVReq]; exact hu))
    (fun u v hu huv => by rw [hVReq] at hu ⊢; exact hedge u v hu huv)
    (by rw [hVReq, hLeneq, hSrceq]; exact hCnt1) (nlBlockAt_seq_left hA1)
    (by rw [nlReachExistsBlock_length] at hEx; dsimp only [bRC, bSF, subBase, rCnt, rHit] at hEx ⊢; omega)
  rw [hVReq, hLeneq, hSrceq] at hHit2
  have hr3 : base + 3 ≤ r := by dsimp only [nlReachExistsScratch] at hr; omega
  have hA2 : NLBlockAt P (off + bRC.length + bSF.length) (nlSeq [.det (.setConst rZero 0 1)] bIf) :=
    nlBlockAt_seq_right hA1
  obtain ⟨k3, hs3⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlReachExistsBlock_length] at hEx; dsimp only [bRC, bSF, subBase, rCnt, rHit, rZero] at hEx ⊢; omega)
  let rg3 := updateReg r B rg2 rZero 0
  have hvr3 : ValidRegs B r rg3 := validRegs_updateReg hB0 hvr2 rZero 0
  have hA3 : NLBlockAt P (off + bRC.length + bSF.length + 1) bIf := by
    have := nlBlockAt_seq_right hA2; rw [List.length_singleton] at this; exact this
  have hExIf : (off + bRC.length + bSF.length + 1) + bIf.length < P.length := by
    rw [nlReachExistsBlock_length] at hEx
    dsimp only [bRC, bSF, bIf, subBase, rCnt, rHit, rZero] at hEx ⊢
    simp only [nlIfEq_length, List.length_singleton]; omega
  have hHit3 : rg3 rHit = rg2 rHit := by dsimp [rg3]; rw [updateReg_ne (by omega)]
  have hZero3 : rg3 rZero = 0 := by dsimp [rg3]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hPres3 : ∀ j < base, rg3 j = regs j := fun j hj => by
    have h1 : rg3 j = rg2 j := by dsimp [rg3]; rw [updateReg_ne (by omega)]
    exact h1.trans ((hBel2 j (by omega) (by omega)).trans (hBel1 j (by omega) (by omega)))
  obtain ⟨k4, rg4, hs4, hvr4, hrg4⟩ : ∃ k4 rg4,
      NLBlockSteps P r B x (off + bRC.length + bSF.length + 1)
        (off + bRC.length + bSF.length + 1 + bIf.length) k4
        (encodeCfg B r (off + bRC.length + bSF.length + 1) rg3)
        (encodeCfg B r (off + bRC.length + bSF.length + 1 + bIf.length) rg4) ∧
      ValidRegs B r rg4 ∧
      rg4 outReg =
        (if 0 < countNatLt (fun t => graphReachBool edge (regs rV) (regs rLen) (regs rSrc) t && acc t) (regs rV)
          then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg4 j = regs j := by
    rcases Nat.eq_zero_or_pos (rg2 rHit) with h0 | hpos
    · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr3 (nlBlockAt_branch2_left hA3)
        (by simp only [bIf, nlIfEq_length, List.length_singleton] at hExIf ⊢; omega)
      let rg4 := updateReg r B rg3 outReg 0; have hvr4 := validRegs_updateReg hB0 hvr3 outReg 0
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr3 hA3 hExIf (by rw [hHit3, hZero3, h0])
        (by simpa only [List.length_singleton] using hsT) (pcOf_encodeCfg hB0 r _ _)
      rw [decodeRegs_encodeCfg hB0 r _ hvr4] at hsIf
      refine ⟨kIf, rg4, hsIf, hvr4, ?_, ?_⟩
      · dsimp [rg4]; rw [updateReg_same (by omega), Nat.zero_mod, ← hHit2, h0]; rfl
      · intro j hj hjne; dsimp [rg4]; rw [updateReg_ne hjne, hPres3 j hj]
    · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr3 (nlBlockAt_branch2_right hA3)
        (by dsimp only [bIf] at hExIf ⊢; simp only [nlIfEq_length, List.length_singleton] at hExIf ⊢; omega)
      have hEnd : off + bRC.length + bSF.length + 1 + 1 + [NLInstr.det (.setConst outReg 0 1)].length + 1 + 1 =
          off + bRC.length + bSF.length + 1 + bIf.length := by
        dsimp only [bIf]; simp only [nlIfEq_length, List.length_singleton]
      rw [hEnd] at hsE
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr3 hA3 hExIf (by rw [hHit3, hZero3]; omega) hsE
      let rg4 := updateReg r B rg3 outReg 1
      refine ⟨kIf, rg4, hsIf, validRegs_updateReg hB0 hvr3 outReg 1, ?_, ?_⟩
      · dsimp [rg4]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega : 1 < B), ← hHit2]
        split_ifs with h; rfl; exact absurd hpos h
      · intro j hj hjne; dsimp [rg4]; rw [updateReg_ne hjne, hPres3 j hj]
  have hBlk : nlReachExistsBlock eOracle accOracle base rSrc rLen outReg =
      nlSeq bRC (nlSeq bSF (nlSeq [.det (.setConst rZero 0 1)] bIf)) := rfl
  have hsAll := nlReachExistsBlock_seq_complete rZero bRC bSF bIf hs1 hs2 hs3 hs4
  rw [← hBlk] at hsAll
  exact ⟨_, rg4, hsAll, hvr4, hrg4.1, hrg4.2⟩

/-- Completeness helper lifting an `LSBlock` execution (`LSReaches`) into `NLBlockSteps`. -/
theorem nlBlockSteps_det_block_complete {P : List NLInstr} {r B off : Nat} {x : Word} {blk : List LSInstr}
    {regs regs' : Nat → Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hVal : LSBlockValid r 0 blk) (hAt : NLBlockAt P off (blk.map NLInstr.det))
    (hEx : off + (blk.map NLInstr.det).length < P.length)
    (hReach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length regs') :
    ∃ k, NLBlockSteps P r B x off (off + (blk.map NLInstr.det).length) k
      (encodeCfg B r off regs) (encodeCfg B r (off + (blk.map NLInstr.det).length) regs') := by
  rw [List.length_map] at hEx ⊢
  exact lsReaches_haltTail_to_nlBlockSteps hB x hVal hAt hEx hvr hReach

/-- Soundness helper lifting an `NLBlockSteps` trace through a `.det`-mapped `LSBlock`. -/
theorem nlBlockSteps_det_block_sound {P : List NLInstr} {r B off k : Nat} {x : Word} {blk : List LSInstr}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hVal : LSBlockValid r 0 blk) (hAt : NLBlockAt P off (blk.map NLInstr.det))
    (hEx : off + (blk.map NLInstr.det).length < P.length)
    (hSteps : NLBlockSteps P r B x off (off + (blk.map NLInstr.det).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (blk.map NLInstr.det).length)
    {regs' : Nat → Nat} (hReach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length regs') :
    decodeRegs B r cOut = regs' := by
  rw [List.length_map] at hEx hSteps hpcOut
  obtain ⟨t0, ht0⟩ := hReach
  obtain ⟨t1, ht1⟩ := nlBlockSteps_det_to_lsRunState hB x hVal hAt hEx (Nat.zero_le _) hvr hSteps hpcOut
  have h1 : lsRunState (blk ++ [.halt false]) r B x (0, regs) (t0 + t1) = (blk.length, regs') := by
    rw [lsRunState_add, ht0, lsRunState_haltTail_stable]
  have h2 : lsRunState (blk ++ [.halt false]) r B x (0, regs) (t1 + t0) =
      (blk.length, decodeRegs B r cOut) := by
    rw [lsRunState_add, ht1, lsRunState_haltTail_stable]
  rw [Nat.add_comm] at h1; rw [h1] at h2
  exact ((Prod.mk.injEq ..).mp h2).2.symm

/-- Soundness for `.divMod` lifted into an `NLBlock`. -/
theorem nlBlockSteps_divMod_sound {P : List NLInstr} {r B off qDst remDst a b k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hq : qDst < r) (hrem : remDst < r)
    (ha : a < r) (hb : b < r) (hbnz : regs b ≠ 0) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.divMod qDst remDst a b 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut =
      updateReg r B (updateReg r B regs qDst (regs a / regs b)) remDst (regs a % regs b) :=
  nlBlockSteps_det_block_sound (blk := [.divMod qDst remDst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hq, hrem, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_divMod (lsBlockAt_haltTail [.divMod qDst remDst a b 1]) (by simp) hbnz)

/-- Completeness for `.divMod` lifted into an `NLBlock`. -/
theorem nlBlockSteps_divMod_complete {P : List NLInstr} {r B off qDst remDst a b : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hq : qDst < r) (hrem : remDst < r)
    (ha : a < r) (hb : b < r) (hbnz : regs b ≠ 0) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.divMod qDst remDst a b 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1)
        (updateReg r B (updateReg r B regs qDst (regs a / regs b)) remDst (regs a % regs b))) :=
  nlBlockSteps_det_block_complete (blk := [.divMod qDst remDst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hq, hrem, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_divMod (lsBlockAt_haltTail [.divMod qDst remDst a b 1]) (by simp) hbnz)

private theorem graphReachIn_src_lt {edge : Nat → Nat → Bool} {V : Nat} :
    ∀ {k u v : Nat}, GraphReachIn edge V k u v → u < V
  | 0, _, _, h => h.1
  | _ + 1, _, _, .inl h => graphReachIn_src_lt h
  | _ + 1, _, _, .inr ⟨_, _, h, _⟩ => graphReachIn_src_lt h

/-- Scratch register count required by `nlReachFilterOracle`. -/
def nlReachFilterScratch {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) : Nat :=
  2 + nlReachExistsScratch eOracle (nlEqRegOracle 0 0)

private theorem nlReachFilter_pos_complete {P : List NLInstr} {r B off i o rT rRes rSrc rV k2 : Nat}
    {x : Word} {regs rg2 : Nat → Nat} (bReach : List NLInstr)
    (hB0 : 0 < B) (hvr : ValidRegs B r regs) (hvr2 : ValidRegs B r rg2)
    (hrT : rT < r) (hrRes : rRes < r) (hi : i < r) (ho : o < r) (hSLt : regs rSrc < regs rV)
    (hAt : NLBlockAt P off (nlIfLt rSrc rV (nlSeq [.det (.copy rT i 1)] (nlSeq bReach [.det (.copy o rRes 1)]))
      [.det (.setConst o 0 1)]))
    (hEx : off + (nlIfLt rSrc rV (nlSeq [.det (.copy rT i 1)] (nlSeq bReach [.det (.copy o rRes 1)]))
      [.det (.setConst o 0 1)]).length < P.length)
    (hs2 : NLBlockSteps P r B x (off + 1 + 1) (off + 1 + 1 + bReach.length) k2
      (encodeCfg B r (off + 1 + 1) (updateReg r B regs rT (regs i)))
      (encodeCfg B r (off + 1 + 1 + bReach.length) rg2)) :
    ∃ k', NLBlockSteps P r B x off
      (off + (nlIfLt rSrc rV (nlSeq [.det (.copy rT i 1)] (nlSeq bReach [.det (.copy o rRes 1)]))
        [.det (.setConst o 0 1)]).length) k'
      (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlIfLt rSrc rV (nlSeq [.det (.copy rT i 1)] (nlSeq bReach [.det (.copy o rRes 1)]))
        [.det (.setConst o 0 1)]).length) (updateReg r B rg2 o (rg2 rRes))) := by
  let bTail := nlSeq bReach [.det (.copy o rRes 1)]
  let bT := nlSeq [.det (.copy rT i 1)] bTail
  have hAT : NLBlockAt P (off + 1) bT := nlBlockAt_branch2_left hAt
  have hExT : (off + 1) + bT.length < P.length := by
    rw [nlIfLt_length, List.length_singleton] at hEx
    change off + (1 + bT.length + 1 + 1) < P.length at hEx; omega
  obtain ⟨k1, hs1⟩ := nlBlockSteps_copy_complete x hB0 hrT hi hvr (nlBlockAt_seq_left hAT)
    (by dsimp only [bT] at hExT; rw [nlSeq_length, List.length_singleton] at hExT; omega)
  have hA1 : NLBlockAt P (off + 1 + 1) bTail := by
    have := nlBlockAt_seq_right hAT; rw [List.length_singleton] at this; exact this
  have hA2 : NLBlockAt P (off + 1 + 1 + bReach.length) [.det (.copy o rRes 1)] := nlBlockAt_seq_right hA1
  have hExC2 : (off + 1 + 1 + bReach.length) + 1 < P.length := by
    dsimp only [bT, bTail] at hExT; simp only [nlSeq_length, List.length_singleton] at hExT; omega
  obtain ⟨k3, hs3⟩ := nlBlockSteps_copy_complete x hB0 ho hrRes hvr2 hA2 hExC2
  let rg3 := updateReg r B rg2 o (rg2 rRes); have hvr3 := validRegs_updateReg hB0 hvr2 o (rg2 rRes)
  have hs23 : NLBlockSteps P r B x (off + 1 + 1) (off + 1 + 1 + bTail.length) (k2 + k3)
      (encodeCfg B r (off + 1 + 1) (updateReg r B regs rT (regs i)))
      (encodeCfg B r (off + 1 + 1 + bTail.length) rg3) := by
    have hs3' : NLBlockSteps P r B x (off + 1 + 1 + bReach.length)
        (off + 1 + 1 + bReach.length + [NLInstr.det (.copy o rRes 1)].length) k3
        (encodeCfg B r (off + 1 + 1 + bReach.length) rg2)
        (encodeCfg B r (off + 1 + 1 + bReach.length + [NLInstr.det (.copy o rRes 1)].length) rg3) := by
      rw [List.length_singleton]; exact hs3
    have hc := nlBlockSteps_seq hs2 hs3'
    have hL : (nlSeq bReach [.det (.copy o rRes 1)]).length = bTail.length := rfl
    have hEqE : off + 1 + 1 + bReach.length + [NLInstr.det (.copy o rRes 1)].length = off + 1 + 1 + bTail.length := by
      dsimp only [bTail]; rw [nlSeq_length, List.length_singleton]; omega
    rw [hL, hEqE] at hc; exact hc
  have hsT : NLBlockSteps P r B x (off + 1) (off + 1 + bT.length) (k1 + (k2 + k3))
      (encodeCfg B r (off + 1) regs) (encodeCfg B r (off + 1 + bT.length) rg3) := by
    have hEndT : off + 1 + ([NLInstr.det (.copy rT i 1)]).length + bTail.length = off + 1 + bT.length := by
      change off + 1 + ([NLInstr.det (.copy rT i 1)]).length + bTail.length =
        off + 1 + (nlSeq [.det (.copy rT i 1)] bTail).length
      rw [nlSeq_length [.det (.copy rT i 1)] bTail, List.length_singleton]; omega
    have hs1' : NLBlockSteps P r B x (off + 1) (off + 1 + ([NLInstr.det (.copy rT i 1)]).length) k1
        (encodeCfg B r (off + 1) regs)
        (encodeCfg B r (off + 1 + ([NLInstr.det (.copy rT i 1)]).length) (updateReg r B regs rT (regs i))) := by
      simpa only [List.length_singleton] using hs1
    have hs23' : NLBlockSteps P r B x (off + 1 + ([NLInstr.det (.copy rT i 1)]).length)
        (off + 1 + ([NLInstr.det (.copy rT i 1)]).length + bTail.length) (k2 + k3)
        (encodeCfg B r (off + 1 + ([NLInstr.det (.copy rT i 1)]).length) (updateReg r B regs rT (regs i)))
        (encodeCfg B r (off + 1 + ([NLInstr.det (.copy rT i 1)]).length + bTail.length) rg3) := by
      rw [List.length_singleton]; exact hs23
    have hsT0 := nlBlockSteps_seq hs1' hs23'
    have hLT : (nlSeq [.det (.copy rT i 1)] bTail).length = bT.length := rfl
    rw [hLT, hEndT] at hsT0; exact hsT0
  obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifLt_complete_pos hB0 hvr hAt hEx hSLt hsT (pcOf_encodeCfg hB0 r _ _)
  rw [decodeRegs_encodeCfg hB0 r _ hvr3] at hsIf
  exact ⟨kIf, hsIf⟩

private theorem nlReachFilter_neg_complete {P : List NLInstr} {r B off o rSrc rV : Nat}
    {x : Word} {regs : Nat → Nat} (bT : List NLInstr)
    (hB0 : 0 < B) (hvr : ValidRegs B r regs) (ho : o < r) (hSGe : ¬ regs rSrc < regs rV)
    (hAt : NLBlockAt P off (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]))
    (hEx : off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length < P.length) :
    ∃ k', NLBlockSteps P r B x off (off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length) k'
      (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length) (updateReg r B regs o 0)) := by
  have hExE : (off + 1 + bT.length + 1) + 1 < P.length := by
    rw [nlIfLt_length, List.length_singleton] at hEx; omega
  obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 ho hvr (nlBlockAt_branch2_right hAt) hExE
  have hEnd : (off + 1 + bT.length + 1) + 1 = off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length := by
    rw [nlIfLt_length, List.length_singleton]; omega
  rw [hEnd] at hsE
  exact nlBlockSteps_ifLt_complete_neg hB0 hvr hAt hEx hSGe hsE

/-- `NLVertexOracle` deciding `graphReachBool` from `regs[rSrc]` to `u` within `regs[rLen]` steps,
using `nlReachExistsBlock` and `nlEqRegOracle` (self-certifying in `NL` via Immerman–Szelepcsényi). -/
def nlReachFilterOracle {ePred : Word → Nat → Bool}
    (eOracle : NLBitOracle (fun x _ idx => ePred x idx))
    (rSrc rLen rV : Nat) :
    NLVertexOracle (max (max rSrc rLen) rV + 1) rV
      (fun x rg u => graphReachBool
        (fun a b => decide (a < rg rV ∧ b < rg rV) && ePred x (a * rg rV + b))
        (rg rV) (rg rLen) (rg rSrc) u) where
  scratch := nlReachFilterScratch eOracle
  minExp := max 1 eOracle.minExp
  build := fun base idxReg outReg =>
    let rT := base; let rRes := base + 1
    nlIfLt rSrc rV
      (nlSeq [.det (.copy rT idxReg 1)]
        (nlSeq (nlReachExistsBlock eOracle (nlEqRegOracle rV rT) (base + 2) rSrc rLen rRes)
          [.det (.copy outReg rRes 1)]))
      [.det (.setConst outReg 0 1)]
  valid := fun base idxReg outReg hm hi ho => by
    let R := base + nlReachFilterScratch eOracle
    have hSc : 2 ≤ nlReachFilterScratch eOracle := by
      dsimp [nlReachFilterScratch, nlReachExistsScratch, nlReachCountScratch]; omega
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    refine nlBlockValid_ifLt hR1 (by omega) (by omega) ?_
      (nlBlockValid_singleton_det (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
    refine nlBlockValid_seq (nlBlockValid_singleton_det (by simp [LSInstr.valid, R]; omega) rfl
      (by simp [LSInstr.preservesBelow])) ?_
    refine nlBlockValid_seq ?_ (nlBlockValid_singleton_det (by simp [LSInstr.valid, R]; omega) rfl
      (by simp [LSInstr.preservesBelow]))
    exact nlBlockValid_mono (r₁ := (base + 2) + nlReachExistsScratch eOracle (nlEqRegOracle rV base))
      (r₂ := R) (b₁ := 0) (b₂ := 0)
      (by dsimp [R, nlReachFilterScratch, nlReachExistsScratch, nlEqRegOracle]; omega) (Nat.le_refl 0)
      (nlReachExistsBlock_valid eOracle (nlEqRegOracle rV base)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  sound := fun b i o r B x P off k regs cOut hm hi ho hr hB hvr hiLt hVSq hAt hSteps hpc => by
    have hrSrc_b : rSrc < b := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hm
    have hrLen_b : rLen < b := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hm
    have hrV_b : rV < b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm
    clear hm
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 _) x.length) hB)
    have hB1 : lsRegBound 1 x.length ≤ B := Nat.le_trans (lsRegBound_mono (le_max_left 1 _) x.length) hB
    let rT := b; let rRes := b + 1
    let bReach := nlReachExistsBlock eOracle (nlEqRegOracle rV rT) (b + 2) rSrc rLen rRes
    let bTail := nlSeq bReach [.det (.copy o rRes 1)]
    let bT := nlSeq [.det (.copy rT i 1)] bTail
    have hr_sub : (b + 2) + nlReachExistsScratch eOracle (nlEqRegOracle rV rT) ≤ r := by
      dsimp only [nlReachFilterScratch, nlReachExistsScratch, nlEqRegOracle] at hr ⊢; omega
    have hR1 : 1 ≤ r := by dsimp only [nlReachExistsScratch, nlReachCountScratch] at hr_sub; omega
    have hVReach : NLBlockValid r 0 bReach := nlBlockValid_mono hr_sub (Nat.le_refl 0)
      (nlReachExistsBlock_valid eOracle (nlEqRegOracle rV rT)
        (by omega) (by omega) (by omega) (by omega) (by omega))
    have hVCopy : NLBlockValid r 0 [.det (.copy o rRes 1)] :=
      nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])
    have hVTail : NLBlockValid r 0 bTail := nlBlockValid_seq hVReach hVCopy
    have hVT : NLBlockValid r 0 bT := nlBlockValid_seq
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow])) hVTail
    have hExit : off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      rwa [hpc] at hpcLt
    have hIf := nlBlockSteps_ifLt_sound hB0 x hVT
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
      hAt hvr hSteps hpc
    let edge : Nat → Nat → Bool := fun a b' => decide (a < regs rV ∧ b' < regs rV) && ePred x (a * regs rV + b')
    rcases Decidable.em (regs rSrc < regs rV) with hSLt | hSGe
    · obtain ⟨_, cM, hsM, hpcM, hEqM⟩ := hIf.1 hSLt
      have hAT : NLBlockAt P (off + 1) bT := nlBlockAt_branch2_left hAt
      have hExT : (off + 1) + bT.length < P.length := by rw [nlIfLt_length] at hExit; omega
      obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x
        (nlBlockValid_singleton_det (by simp [LSInstr.valid]; try omega) rfl (by simp [LSInstr.preservesBelow]))
        hVTail hAT hsM (pcOf_encodeCfg hB0 r _ _) hpcM
      have hrg1 := nlBlockSteps_copy_sound hB0 (by omega) (by omega) hvr (nlBlockAt_seq_left hAT)
        (by dsimp only [bT] at hExT; rw [nlSeq_length, List.length_singleton] at hExT; omega)
        hs1 (by simpa only [List.length_singleton] using hpc1)
      let rg1 := updateReg r B regs rT (regs i); have hvr1 := validRegs_updateReg hB0 hvr rT (regs i)
      have hc1Eq : c1 = encodeCfg B r (off + 1 + 1) rg1 := by
        dsimp only [rg1]; rw [← hrg1]; simp only [List.length_singleton] at hpc1; rw [← hpc1]
        exact (encodeCfg_decode hB0 r c1).symm
      have hA1 : NLBlockAt P (off + 1 + 1) bTail := by
        have := nlBlockAt_seq_right hAT; rw [List.length_singleton] at this; exact this
      have hExTail : (off + 1 + 1) + bTail.length < P.length := by
        dsimp only [bT] at hExT; rw [nlSeq_length, List.length_singleton] at hExT; omega
      rw [hc1Eq] at hrest1
      obtain ⟨_, _, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB0 x hVReach hVCopy hA1
        hrest1 (pcOf_encodeCfg hB0 r _ _) (by
          rw [hpcM]; dsimp only [bT, bTail]; simp only [nlSeq_length, List.length_singleton]; omega)
      have hV1 : updateReg r B regs rT (regs i) rV = regs rV := by rw [updateReg_ne (by omega)]
      have hS1 : updateReg r B regs rT (regs i) rSrc = regs rSrc := by rw [updateReg_ne (by omega)]
      have hL1 : updateReg r B regs rT (regs i) rLen = regs rLen := by rw [updateReg_ne (by omega)]
      have hedge_w : ∀ u v, u < rg1 rV → edge u v = true → v < rg1 rV := fun u v _ huv => by
        dsimp only [edge] at huv; rw [Bool.and_eq_true, decide_eq_true_eq] at huv
        rw [show rg1 rV = regs rV from hV1]; exact huv.1.2
      obtain ⟨hHit2, hBel2⟩ := nlReachExistsBlock_sound eOracle (nlEqRegOracle rV rT)
        (edge := edge) (acc := fun t => decide (t = regs i))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hr_sub hB hB1 hvr1 (by rw [hS1, hV1]; exact hSLt) (by rw [hV1]; exact hVSq)
        (fun rg idx _ hidx => by
          rw [hV1] at hidx ⊢
          have hq : idx / regs rV < regs rV := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr' : idx % regs rV < regs rV := Nat.mod_lt _ (by omega)
          dsimp only [edge]; rw [decide_eq_true ⟨hq, hr'⟩, Bool.true_and, Nat.div_add_mod'])
        (fun rg u hrg _ => by
          rw [hrg rT (by omega) (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr i).1 (by omega))])
        hedge_w (nlBlockAt_seq_left hA1) hs2 hpc2
      let rg2 := decodeRegs B r c2; have hvr2 := validRegs_decodeRegs hB0 r c2
      have hc2Eq : c2 = encodeCfg B r (off + 1 + 1 + bReach.length) rg2 := by
        dsimp only [rg2]; rw [← hpc2]; exact (encodeCfg_decode hB0 r c2).symm
      have hA2 : NLBlockAt P (off + 1 + 1 + bReach.length) [.det (.copy o rRes 1)] :=
        nlBlockAt_seq_right hA1
      have hExC2 : (off + 1 + 1 + bReach.length) + 1 < P.length := by
        dsimp only [bTail] at hExTail; rw [nlSeq_length, List.length_singleton] at hExTail; omega
      have hpcC2 : pcOf B r cM = off + 1 + 1 + bReach.length + 1 := by
        rw [hpcM]
        dsimp only [bT, bTail]; simp only [nlSeq_length, List.length_singleton]; omega
      rw [hc2Eq] at hrest2
      have hrg3 := nlBlockSteps_copy_sound hB0 (by omega) (by omega) hvr2 hA2 hExC2 hrest2 hpcC2
      rw [hEqM, hrg3]
      have hEx_iff : (0 < countNatLt (fun t => graphReachBool edge (rg1 rV) (rg1 rLen) (rg1 rSrc) t &&
            decide (t = regs i)) (rg1 rV)) ↔
          graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (regs i) = true := by
        rw [countNatLt_pos_iff_exists, show rg1 rV = regs rV from hV1,
          show rg1 rLen = regs rLen from hL1, show rg1 rSrc = regs rSrc from hS1]
        constructor
        · rintro ⟨t, _, ht⟩; rcases (Bool.and_eq_true _ _).mp ht with ⟨hG, hteq⟩
          rw [decide_eq_true_eq] at hteq; subst hteq; exact hG
        · intro hG; exact ⟨regs i, hiLt, by rw [hG, decide_eq_true rfl]; rfl⟩
      have hResLt : rg2 rRes < B := (hvr2 rRes).1 (by omega)
      refine ⟨⟨regs, fun _ _ => rfl, ?_⟩, fun j hj hjne => ?_⟩
      · rw [updateReg_same (by omega), Nat.mod_eq_of_lt hResLt]; dsimp only [rg2]; rw [hHit2]
        rcases Bool.dichotomy (graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (regs i)) with hF | hT
        · rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hPos
          · rw [hEx_iff, hF] at hPos; cases hPos
          · rfl
        · rw [hT]; simp only [↓reduceIte]
          split_ifs with hPos
          · rfl
          · rw [hEx_iff] at hPos; exact absurd hT hPos
      · rw [updateReg_ne hjne, hBel2 j (by omega) (by omega), updateReg_ne (by omega)]
    · obtain ⟨_, hsE⟩ := hIf.2 hSGe
      have hExE : (off + 1 + bT.length + 1) + 1 < P.length := by
        rw [nlIfLt_length] at hExit; simp only [List.length_singleton] at hExit; omega
      have hpcE : pcOf B r cOut = off + 1 + bT.length + 1 + 1 := by
        change pcOf B r cOut = off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length at hpc
        rw [hpc, nlIfLt_length, List.length_singleton]; omega
      have hrg := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_branch2_right hAt) hExE
        (by simpa only [nlIfLt_length, List.length_singleton, Nat.add_assoc] using hsE) hpcE
      rw [hrg]
      have hedge0 : ∀ u v, u < regs rV → edge u v = true → v < regs rV := fun u v _ huv => by
        dsimp only [edge] at huv; rw [Bool.and_eq_true, decide_eq_true_eq] at huv; exact huv.1.2
      have hGF : graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (regs i) = false :=
        Bool.eq_false_iff.mpr fun h =>
          hSGe (graphReachIn_src_lt ((graphReachBool_eq_true_iff edge (regs rV) hedge0 _ _ _).mp h))
      refine ⟨⟨regs, fun _ _ => rfl, ?_⟩, fun j _ hjne => updateReg_ne hjne regs⟩
      rw [updateReg_same (by omega), Nat.zero_mod, hGF]; rfl
  complete := fun b i o r B x P off regs hm hi ho hr hB hvr hiLt hVSq hAt hEx => by
    have hrSrc_b : rSrc < b := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hm
    have hrLen_b : rLen < b := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hm
    have hrV_b : rV < b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm
    clear hm
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (Nat.le_trans (lsRegBound_ge_add_two (le_max_left 1 _) x.length) hB)
    have hB1 : lsRegBound 1 x.length ≤ B := Nat.le_trans (lsRegBound_mono (le_max_left 1 _) x.length) hB
    let rT := b; let rRes := b + 1
    let bReach := nlReachExistsBlock eOracle (nlEqRegOracle rV rT) (b + 2) rSrc rLen rRes
    let bTail := nlSeq bReach [.det (.copy o rRes 1)]
    let bT := nlSeq [.det (.copy rT i 1)] bTail
    let edge : Nat → Nat → Bool := fun a b' => decide (a < regs rV ∧ b' < regs rV) && ePred x (a * regs rV + b')
    rcases Decidable.em (regs rSrc < regs rV) with hSLt | hSGe
    · have hAT : NLBlockAt P (off + 1) bT := nlBlockAt_branch2_left hAt
      have hExT : (off + 1) + bT.length < P.length := by
        change off + (nlIfLt rSrc rV bT [.det (.setConst o 0 1)]).length < P.length at hEx
        rw [nlIfLt_length, List.length_singleton] at hEx; omega
      let rg1 := updateReg r B regs rT (regs i); have hvr1 := validRegs_updateReg hB0 hvr rT (regs i)
      have hA1 : NLBlockAt P (off + 1 + 1) bTail := by
        have := nlBlockAt_seq_right hAT; rw [List.length_singleton] at this; exact this
      have hExTail : (off + 1 + 1) + bTail.length < P.length := by
        dsimp only [bT] at hExT; rw [nlSeq_length, List.length_singleton] at hExT; omega
      have hV1 : updateReg r B regs rT (regs i) rV = regs rV := by rw [updateReg_ne (by omega)]
      have hS1 : updateReg r B regs rT (regs i) rSrc = regs rSrc := by rw [updateReg_ne (by omega)]
      have hL1 : updateReg r B regs rT (regs i) rLen = regs rLen := by rw [updateReg_ne (by omega)]
      have hr_sub : (b + 2) + nlReachExistsScratch eOracle (nlEqRegOracle rV rT) ≤ r := by
        dsimp only [nlReachFilterScratch, nlReachExistsScratch, nlEqRegOracle] at hr ⊢; omega
      have hedge_w : ∀ u v, u < rg1 rV → edge u v = true → v < rg1 rV := fun u v _ huv => by
        dsimp only [edge] at huv; rw [Bool.and_eq_true, decide_eq_true_eq] at huv
        rw [show rg1 rV = regs rV from hV1]; exact huv.1.2
      have hBReach : bReach = nlReachExistsBlock eOracle (nlEqRegOracle rV rT) (b + 2) rSrc rLen rRes := rfl
      obtain ⟨k2, rg2, hs2, hvr2, hHit2, hBel2⟩ := nlReachExistsBlock_complete eOracle (nlEqRegOracle rV rT)
        (edge := edge) (acc := fun t => decide (t = regs i))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hr_sub hB hB1 hvr1 (by rw [hS1, hV1]; exact hSLt)
        (by rw [hV1]; exact hVSq)
        (fun rg idx _ hidx => by
          rw [hV1] at hidx ⊢
          have hq : idx / regs rV < regs rV := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr' : idx % regs rV < regs rV := Nat.mod_lt _ (by omega)
          dsimp only [edge]; rw [decide_eq_true ⟨hq, hr'⟩, Bool.true_and, Nat.div_add_mod'])
        (fun rg u hrg _ => by
          rw [hrg rT (by omega) (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr i).1 (by omega))])
        hedge_w (nlBlockAt_seq_left hA1)
        (by rw [← hBReach]; dsimp only [bTail] at hExTail; rw [nlSeq_length, List.length_singleton] at hExTail; omega)
      let rg3 := updateReg r B rg2 o (rg2 rRes); have hvr3 := validRegs_updateReg hB0 hvr2 o (rg2 rRes)
      obtain ⟨kIf, hsIf⟩ := nlReachFilter_pos_complete bReach hB0 hvr hvr2 (by omega) (by omega) (by omega) (by omega)
        hSLt hAt hEx hs2
      have hEx_iff : (0 < countNatLt (fun t => graphReachBool edge (rg1 rV) (rg1 rLen) (rg1 rSrc) t &&
            decide (t = regs i)) (rg1 rV)) ↔
          graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (regs i) = true := by
        rw [countNatLt_pos_iff_exists, show rg1 rV = regs rV from hV1,
          show rg1 rLen = regs rLen from hL1, show rg1 rSrc = regs rSrc from hS1]
        constructor
        · rintro ⟨t, _, ht⟩; rcases (Bool.and_eq_true _ _).mp ht with ⟨hG, hteq⟩
          rw [decide_eq_true_eq] at hteq; subst hteq; exact hG
        · intro hG; exact ⟨regs i, hiLt, by rw [hG, decide_eq_true rfl]; rfl⟩
      refine ⟨kIf, rg3, hsIf, hvr3, ⟨regs, fun _ _ => rfl, ?_⟩, fun j hj hjne => ?_⟩
      · dsimp [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr2 rRes).1 (by omega)), hHit2]
        rcases Bool.dichotomy (graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (regs i)) with hF | hT
        · rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right_iff]
          intro h; rw [hEx_iff, hF] at h; cases h
        · rw [hT]; simp only [↓reduceIte]; rw [ite_eq_left_iff]
          intro hn; rw [hEx_iff] at hn; exact absurd hT hn
      · rw [show rg3 j = updateReg r B rg2 o (rg2 rRes) j from rfl, updateReg_ne hjne,
          hBel2 j (by omega) (by omega), updateReg_ne (by omega)]
    · let rg' := updateReg r B regs o 0; have hvr' := validRegs_updateReg hB0 hvr o 0
      obtain ⟨kIf, hsIf⟩ := nlReachFilter_neg_complete bT hB0 hvr (by omega) hSGe hAt hEx
      have hedge0 : ∀ u v, u < regs rV → edge u v = true → v < regs rV := fun u v _ huv => by
        dsimp only [edge] at huv; rw [Bool.and_eq_true, decide_eq_true_eq] at huv; exact huv.1.2
      have hGF : graphReachBool edge (regs rV) (regs rLen) (regs rSrc) (regs i) = false :=
        Bool.eq_false_iff.mpr fun h =>
          hSGe (graphReachIn_src_lt ((graphReachBool_eq_true_iff edge (regs rV) hedge0 _ _ _).mp h))
      refine ⟨kIf, rg', hsIf, hvr', ⟨regs, fun _ _ => rfl, ?_⟩, fun j _ hjne => updateReg_ne hjne regs⟩
      dsimp [rg']; rw [updateReg_same (by omega), Nat.zero_mod, hGF]; rfl

/-! ### 1b: Bit-Oracle Negation & Immerman–Szelepcsényi (`NL = co-NL`) -/

private theorem nlBitOracle_complete_cfg_base {ePred : Word → (Nat → Nat) → Nat → Bool}
    (O : NLBitOracle ePred) {base idxReg outReg r B : Nat} {x : Word} {P : List NLInstr}
    {off : Nat} {regs : Nat → Nat}
    (hi : idxReg < base) (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (O.build base idxReg outReg))
    (hEx : off + (O.build base idxReg outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (O.build base idxReg outReg).length) k
        (encodeCfg B r off regs) (encodeCfg B r (off + (O.build base idxReg outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if ePred x regs (regs idxReg) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
  obtain ⟨k, cOut, hSteps, hpcOut⟩ := O.complete base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx
  obtain ⟨h1, h2⟩ := O.sound base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpcOut
  have hcEq : cOut = encodeCfg B r (off + (O.build base idxReg outReg).length) (decodeRegs B r cOut) := by
    rw [← hpcOut]; exact (encodeCfg_decode hB0 r cOut).symm
  exact ⟨k, decodeRegs B r cOut, hcEq ▸ hSteps, validRegs_decodeRegs hB0 r cOut, h1, h2⟩

/-- Bit-negation gadget `0 ↔ 1` on `outReg` using scratch register `rZero`. -/
def nlFlipBitBlock (outReg rZero : Nat) : List NLInstr :=
  nlSeq [.det (.setConst rZero 0 1)]
    (nlIfEq outReg rZero [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)])

/-- Length of `nlFlipBitBlock`. -/
@[simp] theorem nlFlipBitBlock_length (outReg rZero : Nat) : (nlFlipBitBlock outReg rZero).length = 5 := by
  simp only [nlFlipBitBlock, nlSeq_length, nlIfEq_length, List.length_singleton]

/-- Structural validity of `nlFlipBitBlock`: requires `outReg < r` and `rZero < r`. -/
theorem nlFlipBitBlock_valid {r outReg rZero : Nat} (hR : 1 ≤ r)
    (hout : outReg < r) (hz : rZero < r) :
    NLBlockValid r 0 (nlFlipBitBlock outReg rZero) := by
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid r 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  exact nlBlockValid_seq
    (h1 _ (by simp [LSInstr.valid, hz]) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_ifEq hR hout hz
      (h1 _ (by simp [LSInstr.valid, hout]) rfl (by simp [LSInstr.preservesBelow]))
      (h1 _ (by simp [LSInstr.valid, hout]) rfl (by simp [LSInstr.preservesBelow])))

private theorem nlFlipBitBlock_sound {P : List NLInstr} {r B off outReg rZero k cOut : Nat} {x : Word}
    {regs : Nat → Nat} (hB : 0 < B) (hB2 : 2 ≤ B) (hout : outReg < r) (hz : rZero < r) (hne : outReg ≠ rZero)
    (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlFlipBitBlock outReg rZero))
    (hSteps : NLBlockSteps P r B x off (off + 5) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 5) :
    let rg' := decodeRegs B r cOut
    rg' outReg = (if regs outReg = 0 then 1 else 0) ∧ ∀ j < r, j ≠ outReg → j ≠ rZero → rg' j = regs j := by
  have hExit : off + 5 < P.length := by
    have hpcLt : pcOf B r cOut < P.length := by
      dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpcLt
  let bIf := nlIfEq outReg rZero [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]
  have hbIfL : bIf.length = 4 := by dsimp only [bIf]; simp only [nlIfEq_length, List.length_singleton]
  have hR1 : 1 ≤ r := by omega
  have hVIf : NLBlockValid r 0 bIf := nlBlockValid_ifEq hR1 hout hz
    (nlBlockValid_singleton_det (base := 0) (by simp [LSInstr.valid, hout]) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_singleton_det (base := 0) (by simp [LSInstr.valid, hout]) rfl (by simp [LSInstr.preservesBelow]))
  have hL : (nlSeq [.det (.setConst rZero 0 1)] bIf).length = 5 := by
    rw [nlSeq_length, List.length_singleton, hbIfL]
  obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB x
    (nlBlockValid_singleton_det (base := 0) (by simp [LSInstr.valid, hz]) rfl (by simp [LSInstr.preservesBelow]))
    hVIf hAt (by simpa only [nlFlipBitBlock, hL] using hSteps) (pcOf_encodeCfg hB r _ _)
    (by rw [hpcOut, hL])
  have hrg1 := nlBlockSteps_setConst_sound hB hz hvr (nlBlockAt_seq_left hAt) (by omega) hs1
    (by simpa only [List.length_singleton] using hpc1)
  let rg1 := updateReg r B regs rZero 0
  have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB hvr rZero 0
  have hc1Eq : c1 = encodeCfg B r (off + 1) rg1 := by
    dsimp only [rg1]; rw [← hrg1]; simp only [List.length_singleton] at hpc1; rw [← hpc1]
    exact (encodeCfg_decode hB r c1).symm
  have hA1 : NLBlockAt P (off + 1) bIf := by
    have := nlBlockAt_seq_right hAt; rw [List.length_singleton] at this; exact this
  rw [hc1Eq] at hrest1
  have hIf := nlBlockSteps_ifEq_sound (base := 0) hB x
    (nlBlockValid_singleton_det (base := 0) (by simp [LSInstr.valid, hout]) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_singleton_det (base := 0) (by simp [LSInstr.valid, hout]) rfl (by simp [LSInstr.preservesBelow]))
    hA1 hvr1 hrest1 (by rw [hpcOut, hbIfL])
  have hZ1 : rg1 rZero = 0 := by dsimp [rg1]; rw [updateReg_same hz, Nat.zero_mod]
  have hO1 : rg1 outReg = regs outReg := by dsimp [rg1]; rw [updateReg_ne hne]
  have hBel1 : ∀ j, j ≠ rZero → rg1 j = regs j := fun j hj => by dsimp [rg1]; rw [updateReg_ne hj]
  rcases Nat.eq_zero_or_pos (regs outReg) with h0 | hpos
  · obtain ⟨_, _, hsM, hpcM, hEqM⟩ := hIf.1 (by rw [hO1, hZ1, h0])
    have hrgM := nlBlockSteps_setConst_sound hB hout hvr1 (nlBlockAt_branch2_left hA1) (by omega)
      hsM (by simpa only [List.length_singleton] using hpcM)
    rw [hEqM, hrgM]
    exact ⟨by rw [updateReg_same hout, Nat.mod_eq_of_lt (by omega : 1 < B),
        ite_eq_left_iff.mpr (fun hn => absurd h0 hn)],
      fun j _ hjO hjZ => by rw [updateReg_ne hjO, hBel1 j hjZ]⟩
  · obtain ⟨_, hsE⟩ := hIf.2 (by rw [hO1, hZ1]; omega)
    have hrgE := nlBlockSteps_setConst_sound hB hout hvr1 (nlBlockAt_branch2_right hA1)
      (by simp only [List.length_singleton]; omega)
      (by simp only [nlIfEq_length, List.length_singleton] at hsE ⊢; exact hsE)
      (by rw [hpcOut]; simp only [List.length_singleton])
    rw [hrgE]
    exact ⟨by rw [updateReg_same hout, Nat.zero_mod, ite_eq_right_iff.mpr (fun heq => by omega)],
      fun j _ hjO hjZ => by rw [updateReg_ne hjO, hBel1 j hjZ]⟩

private theorem nlFlipBitBlock_complete {P : List NLInstr} {r B off outReg rZero : Nat} {x : Word}
    {regs : Nat → Nat} (hB : 0 < B) (hB2 : 2 ≤ B) (hout : outReg < r) (hz : rZero < r) (hne : outReg ≠ rZero)
    (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlFlipBitBlock outReg rZero)) (hEx : off + 5 < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + 5) k (encodeCfg B r off regs) (encodeCfg B r (off + 5) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if regs outReg = 0 then 1 else 0) ∧
      ∀ j < r, j ≠ outReg → j ≠ rZero → rg' j = regs j := by
  let bIf := nlIfEq outReg rZero [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]
  have hbIfL : bIf.length = 4 := by dsimp only [bIf]; simp only [nlIfEq_length, List.length_singleton]
  obtain ⟨k1, hs1⟩ := nlBlockSteps_setConst_complete x hB hz hvr (nlBlockAt_seq_left hAt) (by omega)
  let rg1 := updateReg r B regs rZero 0
  have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB hvr rZero 0
  have hA1 : NLBlockAt P (off + 1) bIf := by
    have := nlBlockAt_seq_right hAt; rw [List.length_singleton] at this; exact this
  have hZ1 : rg1 rZero = 0 := by dsimp [rg1]; rw [updateReg_same hz, Nat.zero_mod]
  have hO1 : rg1 outReg = regs outReg := by dsimp [rg1]; rw [updateReg_ne hne]
  have hBel1 : ∀ j, j ≠ rZero → rg1 j = regs j := fun j hj => by dsimp [rg1]; rw [updateReg_ne hj]
  obtain ⟨k2, rg2, hs2, hvr2, hO2, hBel2⟩ : ∃ k2 rg2,
      NLBlockSteps P r B x (off + 1) (off + 1 + bIf.length) k2
        (encodeCfg B r (off + 1) rg1) (encodeCfg B r (off + 1 + bIf.length) rg2) ∧
      ValidRegs B r rg2 ∧ rg2 outReg = (if regs outReg = 0 then 1 else 0) ∧
      ∀ j < r, j ≠ outReg → j ≠ rZero → rg2 j = regs j := by
    rcases Nat.eq_zero_or_pos (regs outReg) with h0 | hpos
    · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB hout hvr1 (nlBlockAt_branch2_left hA1) (by omega)
      let rg2 := updateReg r B rg1 outReg 1
      have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB hvr1 outReg 1
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB hvr1 hA1 (by rw [hbIfL]; omega)
        (by rw [hO1, hZ1, h0]) (by simpa only [List.length_singleton] using hsT) (pcOf_encodeCfg hB r _ _)
      rw [decodeRegs_encodeCfg hB r _ hvr2, hbIfL] at hsIf
      refine ⟨kIf, rg2, hsIf, hvr2,
        by dsimp [rg2]; rw [updateReg_same hout, Nat.mod_eq_of_lt (by omega : 1 < B),
            ite_eq_left_iff.mpr (fun hn => absurd h0 hn)],
        fun j _ hjO hjZ => by dsimp [rg2]; rw [updateReg_ne hjO, hBel1 j hjZ]⟩
    · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB hout hvr1 (nlBlockAt_branch2_right hA1) (by omega)
      have hEnd : off + 1 + 1 + 1 + 1 + 1 = off + 1 + bIf.length := by rw [hbIfL]
      simp only [List.length_singleton] at hsE; rw [hEnd] at hsE
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB hvr1 hA1 (by rw [hbIfL]; omega)
        (by rw [hO1, hZ1]; omega) hsE
      let rg2 := updateReg r B rg1 outReg 0
      have hvr2 : ValidRegs B r rg2 := validRegs_updateReg hB hvr1 outReg 0
      refine ⟨kIf, rg2, hsIf, hvr2,
        by dsimp [rg2]; rw [updateReg_same hout, Nat.zero_mod, ite_eq_right_iff.mpr (fun heq => by omega)],
        fun j _ hjO hjZ => by dsimp [rg2]; rw [updateReg_ne hjO, hBel1 j hjZ]⟩
  have hs1' : NLBlockSteps P r B x off (off + [NLInstr.det (.setConst rZero 0 1)].length) k1
      (encodeCfg B r off regs) (encodeCfg B r (off + [NLInstr.det (.setConst rZero 0 1)].length) rg1) := by
    rw [List.length_singleton]; exact hs1
  have hs2' : NLBlockSteps P r B x (off + [NLInstr.det (.setConst rZero 0 1)].length)
      (off + [NLInstr.det (.setConst rZero 0 1)].length + bIf.length) k2
      (encodeCfg B r (off + [NLInstr.det (.setConst rZero 0 1)].length) rg1)
      (encodeCfg B r (off + [NLInstr.det (.setConst rZero 0 1)].length + bIf.length) rg2) := by
    rw [List.length_singleton]; exact hs2
  have hsAll := nlBlockSteps_seq hs1' hs2'
  have hEnd : off + [NLInstr.det (.setConst rZero 0 1)].length + bIf.length = off + 5 := by
    rw [List.length_singleton, hbIfL]
  rw [hEnd] at hsAll
  exact ⟨k1 + k2, rg2, hsAll, hvr2, hO2, hBel2⟩

/-- Negates any `NLBitOracle pred` into an `NLBitOracle` for `fun x rg idx => !pred x rg idx`. -/
def nlBitOracleNeg {pred : Word → (Nat → Nat) → Nat → Bool}
    (O : NLBitOracle pred) : NLBitOracle (fun x rg idx => !pred x rg idx) where
  scratch := max 1 O.scratch
  minExp := max 1 O.minExp
  build := fun base idxReg outReg => nlSeq (O.build base idxReg outReg) (nlFlipBitBlock outReg base)
  valid := fun base idxReg outReg hi ho =>
    nlBlockValid_seq
      (nlBlockValid_mono (by omega) (Nat.le_refl 0) (O.valid base idxReg outReg hi ho))
      (nlBlockValid_mono (Nat.le_refl _) (Nat.le_refl 0)
        (nlFlipBitBlock_valid (by omega) (by omega) (by omega)))
  sound := fun b i o r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpc => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (lsRegBound_ge_add_two (le_max_left 1 O.minExp) x.length |>.trans hB)
    have hB_O : lsRegBound O.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_right 1 O.minExp) x.length) hB
    have hV1 : NLBlockValid r 0 (O.build b i o) := nlBlockValid_mono (by omega) (Nat.le_refl 0) (O.valid b i o hi ho)
    have hV2 : NLBlockValid r 0 (nlFlipBitBlock o b) :=
      nlFlipBitBlock_valid (by omega) (by omega) (by omega)
    have hL : (nlSeq (O.build b i o) (nlFlipBitBlock o b)).length = (O.build b i o).length + 5 := by
      simp only [nlSeq_length, nlFlipBitBlock_length]
    obtain ⟨_, _, c1, _, hs1, hpc1, hrest⟩ := nlBlockSteps_seq_split hB0 x hV1 hV2 hAt
      hSteps (pcOf_encodeCfg hB0 r _ _) hpc
    obtain ⟨hOut1, hBel1⟩ := O.sound b i o r B x P off _ regs c1 hi ho (by omega) hB_O hvr
      (nlBlockAt_seq_left hAt) hs1 hpc1
    let rg1 := decodeRegs B r c1
    have hvr1 : ValidRegs B r rg1 := validRegs_decodeRegs hB0 r c1
    have hc1Eq : c1 = encodeCfg B r (off + (O.build b i o).length) rg1 := by
      dsimp only [rg1]; rw [← hpc1]; exact (encodeCfg_decode hB0 r c1).symm
    rw [hc1Eq] at hrest
    obtain ⟨hOut2, hBel2⟩ := nlFlipBitBlock_sound hB0 hB2 (by omega) (by omega) (by omega) hvr1
      (nlBlockAt_seq_right hAt) (by simpa only [nlFlipBitBlock_length] using hrest)
      (by rw [hpc, hL, Nat.add_assoc])
    refine ⟨?_, fun j hj hjne => (hBel2 j (by omega) hjne (by omega)).trans (hBel1 j hj hjne)⟩
    have hEqOut : rg1 o = if pred x regs (regs i) then 1 else 0 := hOut1
    rw [hOut2, hEqOut]
    cases pred x regs (regs i) <;> rfl
  complete := fun b i o r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (lsRegBound_ge_add_two (le_max_left 1 O.minExp) x.length |>.trans hB)
    have hB_O : lsRegBound O.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_right 1 O.minExp) x.length) hB
    have hEx' : off + ((O.build b i o).length + 5) < P.length := by
      simpa only [nlSeq_length, nlFlipBitBlock_length] using hEx
    obtain ⟨k1, rg1, hs1, hvr1, _, _⟩ := nlBitOracle_complete_cfg_base O hi ho (by omega) hB_O hvr
      (nlBlockAt_seq_left hAt) (by omega)
    obtain ⟨k2, rg2, hs2, _, _, _⟩ := nlFlipBitBlock_complete hB0 hB2 (by omega) (by omega) (by omega) hvr1
      (nlBlockAt_seq_right hAt) (by omega)
    have hs2' : NLBlockSteps P r B x (off + (O.build b i o).length)
        (off + (O.build b i o).length + (nlFlipBitBlock o b).length) k2
        (encodeCfg B r (off + (O.build b i o).length) rg1)
        (encodeCfg B r (off + (O.build b i o).length + (nlFlipBitBlock o b).length) rg2) := by
      rw [nlFlipBitBlock_length]; exact hs2
    have hsAll := nlBlockSteps_seq hs1 hs2'
    have hEqEnd : off + (O.build b i o).length + (nlFlipBitBlock o b).length =
        off + (nlSeq (O.build b i o) (nlFlipBitBlock o b)).length := by
      rw [nlSeq_length]; omega
    rw [hEqEnd] at hsAll
    exact ⟨k1 + k2, _, hsAll, by rw [pcOf_encodeCfg hB0]⟩

/-- Minimum space exponent for `complementNL M`. -/
def nlComplementExp (M : NLMachine) : Nat :=
  max (max 2 (nlStepExp M))
    (max (lsAcceptExp M) (2 * (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 1)))

/-- Deterministic `LSBlock` prelude initializing `reg[0] := 0`, `reg[1] := V`, and `reg[2] := V`
where `V = M.configCount x.length`, using registers `5` and `6` as scratch. -/
def nlComplementPrelude (M : NLMachine) : List LSInstr :=
  lsSeq [.setConst 0 0 1]
    (lsSeq (lsPowNBlock 5 6 M.spaceExp)
      (lsSeq [.setConst 2 M.prog.length 1]
        (lsSeq (lsMulPowAux 2 5 M.numRegs)
          [.copy 1 2 1])))

/-- Length of `nlComplementPrelude M`. -/
@[simp] theorem nlComplementPrelude_length (M : NLMachine) :
    (nlComplementPrelude M).length = 7 + M.spaceExp + M.numRegs := by
  simp only [nlComplementPrelude, lsSeq_length, lsPowNBlock_length, lsMulPowAux_length, List.length_singleton]
  omega

/-- Structural validity of `nlComplementPrelude M` for `7 ≤ r`. -/
theorem nlComplementPrelude_valid (M : NLMachine) {r : Nat} (hr : 7 ≤ r) :
    LSBlockValid r 0 (nlComplementPrelude M) := by
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → LSBlockValid r 0 [ins] := fun ins a b c _ hm => by
    rcases List.mem_singleton.mp hm with rfl; exact ⟨a, b, c⟩
  exact lsBlockValid_seq
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (lsBlockValid_seq (lsBlockValid_powN (by omega) (by omega) (by omega) (by omega))
      (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (lsBlockValid_seq (lsBlockValid_mulPowAux (by omega) (by omega) (by omega) M.numRegs)
          (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))))

private theorem nlComplementExp_bounds (M : NLMachine) (hM : M.WellFormed) (x : Word) :
    let B := lsRegBound (nlComplementExp M) x.length
    let V := M.configCount x.length
    2 ≤ B ∧ x.length + 2 < B ∧ M.prog.length < B ∧ lsRegBound M.spaceExp x.length < B ∧
    0 < V ∧ V * V < B ∧
    lsRegBound (max 1 (nlStepExp M)) x.length ≤ B ∧ lsRegBound (lsAcceptExp M) x.length ≤ B := by
  intro B V
  have h2le : 2 ≤ nlComplementExp M := le_trans (le_max_left 2 _) (le_max_left _ _)
  have hStepLe : nlStepExp M ≤ nlComplementExp M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAccLe : lsAcceptExp M ≤ nlComplementExp M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSqLe : 2 * (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 1) ≤ nlComplementExp M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hB2 : 2 ≤ B := Nat.le_trans (by omega)
    (lsRegBound_ge_add_two (k := nlComplementExp M) (by omega) x.length)
  have hN2 : x.length + 2 < B := by
    have h1 : x.length + 2 < (x.length + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2le)
  have hProgLt : M.prog.length < B := by
    have h1 : M.prog.length < (x.length + 2) ^ (Nat.log2 M.prog.length + 1) :=
      lt_base_pow_succ_log2 M.prog.length x.length
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hBsimLt : lsRegBound M.spaceExp x.length < B := by
    have h1 : lsRegBound M.spaceExp x.length < (x.length + 2) ^ (M.spaceExp + 1) := by
      dsimp [lsRegBound]; rw [Nat.pow_succ]
      exact Nat.lt_of_lt_of_le
        (by have : 0 < (x.length + 2) ^ M.spaceExp := Nat.pow_pos (by omega); omega)
        (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
    have hS1 : M.spaceExp + 1 ≤ nlComplementExp M :=
      Nat.le_trans (by dsimp [lsAcceptExp]; exact le_max_left _ _) hAccLe
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hS1)
  have hVpos : 0 < V := by
    dsimp [V, NLMachine.configCount, lsConfigCount]
    exact Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
  have hVLtPow : V < (x.length + 2) ^ (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 1) := by
    dsimp [V, NLMachine.configCount, lsConfigCount, lsRegBound]
    rw [← Nat.pow_mul, show M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 1 =
        (Nat.log2 M.prog.length + 1) + M.spaceExp * M.numRegs by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_base_pow_succ_log2 _ _) (Nat.pow_pos (by omega))
  have hVSq : V * V < B := by
    have hmul : V * V < ((x.length + 2) ^ (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 1)) *
        ((x.length + 2) ^ (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 1)) :=
      Nat.mul_lt_mul_of_lt_of_lt hVLtPow hVLtPow
    rw [← Nat.pow_add, ← Nat.two_mul] at hmul
    exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hSqLe)
  have hStepB : lsRegBound (max 1 (nlStepExp M)) x.length ≤ B :=
    lsRegBound_mono (by omega) x.length
  have hAccB : lsRegBound (lsAcceptExp M) x.length ≤ B := lsRegBound_mono hAccLe x.length
  exact ⟨hB2, hN2, hProgLt, hBsimLt, hVpos, hVSq, hStepB, hAccB⟩

private theorem lsReaches_nlComplementPrelude (M : NLMachine) (hM : M.WellFormed)
    {r : Nat} (hr : 7 ≤ r) (x : Word) :
    let B := lsRegBound (nlComplementExp M) x.length
    let V := M.configCount x.length
    ∃ rgPre,
      LSReaches (nlComplementPrelude M ++ [.halt false]) r B x 0 zeroRegs
        (nlComplementPrelude M).length rgPre ∧
      ValidRegs B r rgPre ∧ rgPre 0 = 0 ∧ rgPre 1 = V ∧ rgPre 2 = V := by
  intro B V
  obtain ⟨hB2, hN2, hProgLt, hBsimLt, hVpos, hVSq, _, _⟩ := nlComplementExp_bounds M hM x
  have hB0 : 0 < B := by omega
  have hV_ltB : V < B := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right V hVpos) hVSq
  let P := nlComplementPrelude M ++ [.halt false]
  have hAt : LSBlockAt P 0 (nlComplementPrelude M) := lsBlockAt_haltTail _
  have hEx : 0 + (nlComplementPrelude M).length < P.length := by simp [P]
  have hvr0 : ValidRegs B r zeroRegs := validRegs_zeroRegs hB0
  have hs1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := zeroRegs)
    (lsBlockAt_seq_left hAt) (by rw [nlComplementPrelude_length] at hEx; omega)
  let rg1 := updateReg r B zeroRegs 0 0
  have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr0 0 0
  have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton, Nat.zero_add] at hA1
  obtain ⟨rg2, hs2, hvr2, hrg2_5, hBel2⟩ := lsReaches_powN hB0 (base := 5) (by omega) (by omega)
    (by omega) (by omega) (by omega) hBsimLt hN2 hvr1 (lsBlockAt_seq_left hA1)
    (by rw [nlComplementPrelude_length] at hEx; omega)
  have hA2 := lsBlockAt_seq_right hA1; rw [lsPowNBlock_length] at hA2
  have hs3 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg2)
    (lsBlockAt_seq_left hA2) (by rw [nlComplementPrelude_length] at hEx; omega)
  let rg3 := updateReg r B rg2 2 M.prog.length
  have hvr3 : ValidRegs B r rg3 := validRegs_updateReg hB0 hvr2 2 M.prog.length
  have hA3 := lsBlockAt_seq_right hA2; rw [List.length_singleton] at hA3
  have hrg3_2 : rg3 2 = M.prog.length := by dsimp [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hProgLt]
  have hrg3_5 : rg3 5 = lsRegBound M.spaceExp x.length := by dsimp [rg3]; rw [updateReg_ne (by omega), hrg2_5]
  have hMulLt : rg3 2 * (rg3 5) ^ M.numRegs < B := by
    rw [hrg3_2, hrg3_5]; exact hV_ltB
  have hs4 := lsReaches_mulPowAux (r := r) (B := B) (x := x) hB0 (by omega) (by omega) M.numRegs
    hvr3 hMulLt (lsBlockAt_seq_left hA3) (by rw [nlComplementPrelude_length] at hEx; omega)
  let rg4 := updateReg r B rg3 2 (rg3 2 * (rg3 5) ^ M.numRegs)
  have hvr4 : ValidRegs B r rg4 := validRegs_updateReg hB0 hvr3 2 _
  have hA4 := lsBlockAt_seq_right hA3; rw [lsMulPowAux_length] at hA4
  have hs5 := lsReaches_copy (r := r) (B := B) (x := x) (regs := rg4)
    (by simpa only [Nat.add_assoc] using hA4) (by rw [nlComplementPrelude_length] at hEx; omega)
  let rg5 := updateReg r B rg4 1 (rg4 2)
  have hvr5 : ValidRegs B r rg5 := validRegs_updateReg hB0 hvr4 1 (rg4 2)
  have h4_2 : rg4 2 = V := by
    have hV_mul : M.prog.length * lsRegBound M.spaceExp x.length ^ M.numRegs < B := hV_ltB
    dsimp [rg4, V, NLMachine.configCount, lsConfigCount]
    rw [updateReg_same (by omega), hrg3_2, hrg3_5, Nat.mod_eq_of_lt hV_mul]
  have h4_0 : rg4 0 = 0 := by
    dsimp [rg4, rg3]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBel2 0 (by omega)]
    dsimp [rg1]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hs2' : LSReaches P r B x (0 + 1) rg1 (1 + (4 + M.spaceExp)) rg2 :=
    lsReaches_congr hs2 rfl (by omega)
  have hs3' : LSReaches P r B x (1 + (4 + M.spaceExp)) rg2 (1 + (4 + M.spaceExp) + 1) rg3 := hs3
  have hs4' : LSReaches P r B x (1 + (4 + M.spaceExp) + 1) rg3 (1 + (4 + M.spaceExp) + 1 + M.numRegs) rg4 := hs4
  have hs5' : LSReaches P r B x (1 + (4 + M.spaceExp) + 1 + M.numRegs) rg4
      (1 + (4 + M.spaceExp) + 1 + M.numRegs + 1) rg5 :=
    lsReaches_congr hs5 (by omega) (by omega)
  have hsAll := lsReaches_trans hs1 (lsReaches_trans hs2' (lsReaches_trans hs3' (lsReaches_trans hs4' hs5')))
  refine ⟨rg5, lsReaches_congr hsAll rfl (by rw [nlComplementPrelude_length]; omega), hvr5, ?_, ?_, ?_⟩
  · dsimp [rg5]; rw [updateReg_ne (by omega), h4_0]
  · dsimp [rg5]; rw [updateReg_same (by omega), h4_2, Nat.mod_eq_of_lt hV_ltB]
  · dsimp [rg5]; rw [updateReg_ne (by omega), h4_2]

/-- Scratch register count for `complementNL M hM`. -/
def nlComplementScratch (M : NLMachine) (hM : M.WellFormed) : Nat :=
  5 + nlReachExistsScratch (nlBitOracle_of_ls (lsNLStepOracle M hM))
    (nlVertexOracle_of_nl (minBase := 0) (rV := 2) (nlBitOracle_of_ls (lsAcceptCfgOracle M hM)))

/-- Immerman–Szelepcsényi reachability sub-block inside `complementNLBlock`. -/
def nlComplementReach (M : NLMachine) (hM : M.WellFormed) : List NLInstr :=
  nlReachExistsBlock (nlBitOracle_of_ls (lsNLStepOracle M hM))
    (nlVertexOracle_of_nl (minBase := 0) (rV := 2) (nlBitOracle_of_ls (lsAcceptCfgOracle M hM))) 5 0 1 3

/-- Single-exit `NLBlock` computing `!(nlAcceptsFrom M x 0)` into register `3` from `zeroRegs`. -/
def complementNLBlock (M : NLMachine) (hM : M.WellFormed) : List NLInstr :=
  nlSeq ((nlComplementPrelude M).map NLInstr.det)
    (nlSeq (nlComplementReach M hM) (nlFlipBitBlock 3 4))

/-- Structural validity of `complementNLBlock M hM`. -/
theorem complementNLBlock_valid (M : NLMachine) (hM : M.WellFormed) :
    NLBlockValid (nlComplementScratch M hM) 0 (complementNLBlock M hM) := by
  have hSc : 17 ≤ nlComplementScratch M hM := by
    dsimp [nlComplementScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  refine nlBlockValid_seq (nlBlockValid_of_ls (nlComplementPrelude_valid M (by omega)))
    (nlBlockValid_seq ?_ (nlFlipBitBlock_valid (by omega) (by omega) (by omega)))
  exact nlReachExistsBlock_valid _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Effective `O(log n)`-space machine complementation `complementNL` (Immerman–Szelepcsényi). -/
def complementNL (M : NLMachine) (hM : M.WellFormed) : NLMachine :=
  nlBlockToMachine (nlComplementScratch M hM) (nlComplementExp M) 3 4 (complementNLBlock M hM)

/-- `complementNL M hM` is always a well-formed `NLMachine`. -/
theorem complementNL_wf (M : NLMachine) (hM : M.WellFormed) : (complementNL M hM).WellFormed := by
  have hSc : 17 ≤ nlComplementScratch M hM := by
    dsimp [nlComplementScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  have hExp : 1 ≤ nlComplementExp M :=
    Nat.le_trans (by decide) (le_trans (le_max_left 2 _) (le_max_left _ _))
  exact nlBlockToMachine_wf hExp (by omega) (by omega) (complementNLBlock_valid M hM)

private theorem complementNL_seq_split {P : List NLInstr} {r B k cOut : Nat} {x : Word}
    (bPre bReach bFlip : List NLInstr) {regs : Nat → Nat} (hB : 0 < B)
    (hVPre : NLBlockValid r 0 bPre) (hVReach : NLBlockValid r 0 bReach) (hVFlip : NLBlockValid r 0 bFlip)
    (hAt : NLBlockAt P 0 (nlSeq bPre (nlSeq bReach bFlip)))
    (hSteps : NLBlockSteps P r B x 0 (nlSeq bPre (nlSeq bReach bFlip)).length k (encodeCfg B r 0 regs) cOut)
    (hpc : pcOf B r cOut = (nlSeq bPre (nlSeq bReach bFlip)).length) :
    ∃ k1 k2 k3 c1 c2,
      NLBlockSteps P r B x 0 (0 + bPre.length) k1 (encodeCfg B r 0 regs) c1 ∧
      pcOf B r c1 = 0 + bPre.length ∧
      NLBlockSteps P r B x (0 + bPre.length) (0 + bPre.length + bReach.length) k2
        (encodeCfg B r (0 + bPre.length) (decodeRegs B r c1)) c2 ∧
      pcOf B r c2 = 0 + bPre.length + bReach.length ∧
      NLBlockSteps P r B x (0 + bPre.length + bReach.length)
        (0 + bPre.length + bReach.length + bFlip.length) k3
        (encodeCfg B r (0 + bPre.length + bReach.length) (decodeRegs B r c2)) cOut := by
  have hL : (nlSeq bPre (nlSeq bReach bFlip)).length = bPre.length + (bReach.length + bFlip.length) := by
    simp only [nlSeq_length]
  obtain ⟨k1, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB x hVPre
    (nlBlockValid_seq hVReach hVFlip) hAt
    (by rw [Nat.zero_add]; exact hSteps) (pcOf_encodeCfg hB r _ _) (by rw [Nat.zero_add]; exact hpc)
  have hc1Eq : c1 = encodeCfg B r (0 + bPre.length) (decodeRegs B r c1) := by
    rw [← hpc1]; exact (encodeCfg_decode hB r c1).symm
  have hA1 : NLBlockAt P (0 + bPre.length) (nlSeq bReach bFlip) := nlBlockAt_seq_right hAt
  rw [hc1Eq] at hrest1
  have hpc'' : pcOf B r cOut = (0 + bPre.length) + (nlSeq bReach bFlip).length := by
    rw [hpc, nlSeq_length, Nat.zero_add]
  obtain ⟨k2, k3, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB x hVReach hVFlip hA1
    hrest1 (pcOf_encodeCfg hB r _ _) hpc''
  have hc2Eq : c2 = encodeCfg B r (0 + bPre.length + bReach.length) (decodeRegs B r c2) := by
    rw [← hpc2]; exact (encodeCfg_decode hB r c2).symm
  rw [hc2Eq] at hrest2
  exact ⟨k1, k2, k3, c1, c2, hs1, hpc1, hs2, hpc2, hrest2⟩

private theorem complementNL_seq_complete {P : List NLInstr} {r B k1 k2 k3 : Nat} {x : Word}
    (bPre bReach bFlip : List NLInstr) {rg0 rg1 rg2 rg3 : Nat → Nat}
    (hs1 : NLBlockSteps P r B x 0 (0 + bPre.length) k1
      (encodeCfg B r 0 rg0) (encodeCfg B r (0 + bPre.length) rg1))
    (hs2 : NLBlockSteps P r B x (0 + bPre.length) (0 + bPre.length + bReach.length) k2
      (encodeCfg B r (0 + bPre.length) rg1) (encodeCfg B r (0 + bPre.length + bReach.length) rg2))
    (hs3 : NLBlockSteps P r B x (0 + bPre.length + bReach.length)
      (0 + bPre.length + bReach.length + bFlip.length) k3
      (encodeCfg B r (0 + bPre.length + bReach.length) rg2)
      (encodeCfg B r (0 + bPre.length + bReach.length + bFlip.length) rg3)) :
    NLBlockSteps P r B x 0 (nlSeq bPre (nlSeq bReach bFlip)).length (k1 + (k2 + k3))
      (encodeCfg B r 0 rg0) (encodeCfg B r (nlSeq bPre (nlSeq bReach bFlip)).length rg3) := by
  have hs23 := nlBlockSteps_seq (b₁ := bReach) (b₂ := bFlip) hs2 hs3
  have hsAll := nlBlockSteps_seq (b₁ := bPre) (b₂ := nlSeq bReach bFlip) hs1 hs23
  have hL : (nlSeq bPre (nlSeq bReach bFlip)).length = bPre.length + (bReach.length + bFlip.length) := by
    simp only [nlSeq_length]
  have hEq1 : 0 + (nlSeq bPre (nlSeq bReach bFlip)).length = (nlSeq bPre (nlSeq bReach bFlip)).length := by omega
  have hEq2 : 0 + bPre.length + bReach.length + bFlip.length =
      (nlSeq bPre (nlSeq bReach bFlip)).length := by rw [hL]; omega
  rw [hEq1, hEq2] at hsAll
  exact hsAll

/-- Exact correctness of `complementNL`: `complementNL M hM` accepts `x` from configuration `0` iff
`M` does not accept `x` from configuration `0`. -/
theorem complementNL_accepts_iff (M : NLMachine) (hM : M.WellFormed) (x : Word) :
    nlAcceptsFrom (complementNL M hM) x 0 ↔ ¬ nlAcceptsFrom M x 0 := by
  let r := nlComplementScratch M hM
  let B := lsRegBound (nlComplementExp M) x.length
  let V := M.configCount x.length
  let blk := complementNLBlock M hM
  let bPre := (nlComplementPrelude M).map NLInstr.det
  let bReach := nlComplementReach M hM
  let bFlip := nlFlipBitBlock 3 4
  have hSc : 17 ≤ r := by dsimp [r, nlComplementScratch, nlReachExistsScratch, nlReachCountScratch]; omega
  have hExp : 1 ≤ nlComplementExp M :=
    Nat.le_trans (by decide) (le_trans (le_max_left 2 _) (le_max_left _ _))
  obtain ⟨hB2, _, _, _, hVpos, hVSq, hStepB, hAccB⟩ := nlComplementExp_bounds M hM x
  have hB0 : 0 < B := by omega
  have hvr0 : ValidRegs B r zeroRegs := validRegs_zeroRegs hB0
  have hReg0 : reg0Init 0 = zeroRegs := by
    funext j; dsimp [reg0Init, zeroRegs]; split_ifs <;> rfl
  have hCfg0 : encodeCfg B r 0 zeroRegs = 0 := by
    rw [← hReg0]; exact encodeCfg_reg0Init (by omega) hB0
  have hAccIff := nlBlockToMachine_acceptsFrom_iff (r := r) (spaceExp := nlComplementExp M)
    (outReg := 3) (tmpReg := 4) hExp (by omega) (by omega) (by omega) (complementNLBlock_valid M hM) x hvr0
  change nlAcceptsFrom (complementNL M hM) x (encodeCfg B r 0 zeroRegs) ↔
      ∃ k cOut, NLBlockSteps (complementNL M hM).prog r B x 0 blk.length k
        (encodeCfg B r 0 zeroRegs) cOut ∧ pcOf B r cOut = blk.length ∧ decodeRegs B r cOut 3 = 1 at hAccIff
  rw [hCfg0] at hAccIff
  let eOracle := nlBitOracle_of_ls (lsNLStepOracle M hM)
  let accOracle := nlVertexOracle_of_nl (minBase := 0) (rV := 2) (nlBitOracle_of_ls (lsAcceptCfgOracle M hM))
  let edge : Nat → Nat → Bool := fun u v => nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x u v
  let cnt := countNatLt (fun t => graphReachBool edge V V 0 t && M.isAcceptCfg x.length t) V
  have hedge : ∀ u v, u < V → edge u v = true → v < V := fun _ _ _ huv => (nlStep_lt _ _ _ _ huv).2
  have hCntIff : cnt = 0 ↔ ¬ nlAcceptsFrom M x 0 := by
    have hpos_iff : 0 < cnt ↔ nlAcceptsFrom M x 0 := by
      dsimp only [cnt, nlAcceptsFrom, NLReachIn]
      rw [countNatLt_pos_iff_exists]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      rw [Bool.and_eq_true, graphReachBool_eq_true_iff edge V hedge 0 V t]
    constructor
    · intro h0 hacc; have hp := hpos_iff.mpr hacc; omega
    · intro hno; exact Nat.eq_zero_of_not_pos (fun hp => hno (hpos_iff.mp hp))
  let P := (complementNL M hM).prog
  have hAt : NLBlockAt P 0 blk := nlBlockAt_toMachine r (nlComplementExp M) 3 4 blk
  have hEx : 0 + blk.length < P.length := by simp [P, blk, complementNL, nlBlockToMachine]
  have hVPre : NLBlockValid r 0 bPre := nlBlockValid_of_ls (nlComplementPrelude_valid M (by omega))
  have hVReach : NLBlockValid r 0 bReach :=
    nlReachExistsBlock_valid eOracle accOracle (by omega) (by omega) (by omega) (by omega) (by omega)
  have hVFlip : NLBlockValid r 0 bFlip := nlFlipBitBlock_valid (by omega) (by omega) (by omega)
  obtain ⟨rgPre, hPreR, hvrPre, hP0, hP1, hP2⟩ := lsReaches_nlComplementPrelude M hM (r := r) (by omega) x
  have hBlkEq : blk = nlSeq bPre (nlSeq bReach bFlip) := rfl
  have hLenBlk : blk.length = bPre.length + (bReach.length + 5) := by
    simp [blk, complementNLBlock, bPre, bReach, nlSeq_length, nlFlipBitBlock_length]
  rw [hAccIff, ← hCntIff]
  constructor
  · rintro ⟨k, cOut, hSteps, hpcOut, hc3⟩
    have hSteps' : NLBlockSteps P r B x 0 (nlSeq bPre (nlSeq bReach bFlip)).length k
        (encodeCfg B r 0 zeroRegs) cOut := by
      rw [hCfg0]; exact hSteps
    obtain ⟨_, _, _, c1, c2, hs1, hpc1, hs2, hpc2, hrest2⟩ :=
      complementNL_seq_split bPre bReach bFlip hB0 hVPre hVReach hVFlip hAt hSteps' hpcOut
    have hrg1 := nlBlockSteps_det_block_sound hB0 hvr0 (nlComplementPrelude_valid M (by omega))
      (nlBlockAt_seq_left hAt) (by change 0 + bPre.length < P.length; rw [hLenBlk] at hEx; omega) hs1 hpc1 hPreR
    rw [hrg1] at hs2
    have hA1 : NLBlockAt P (0 + bPre.length) (nlSeq bReach bFlip) := nlBlockAt_seq_right hAt
    obtain ⟨hOut2, _⟩ := nlReachExistsBlock_sound eOracle accOracle
      (base := 5) (rSrc := 0) (rLen := 1) (outReg := 3) (regs := rgPre)
      (edge := edge) (acc := fun t => M.isAcceptCfg x.length t)
      (by dsimp [accOracle, nlVertexOracle_of_nl]; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (Nat.le_refl _) hStepB hAccB hvrPre
      (by rw [hP0, hP2]; exact hVpos) (by rw [hP2]; exact hVSq)
      (fun _ idx _ _ => by rw [hP2]; rfl) (fun _ u _ _ => rfl)
      (by rw [hP2]; exact hedge) (nlBlockAt_seq_left hA1) hs2 hpc2
    let rg2 := decodeRegs B r c2
    have hvr2 : ValidRegs B r rg2 := validRegs_decodeRegs hB0 r c2
    have hA2 : NLBlockAt P (0 + bPre.length + bReach.length) bFlip := nlBlockAt_seq_right hA1
    have hFlipL : bFlip.length = 5 := nlFlipBitBlock_length 3 4
    obtain ⟨hOut3, _⟩ := nlFlipBitBlock_sound hB0 hB2 (by omega) (by omega) (by omega) hvr2 hA2
      (by rw [hFlipL] at hrest2; exact hrest2)
      (by rw [hpcOut, hLenBlk]; omega)
    have hEq23 : rg2 3 = if 0 < countNatLt (fun t =>
        graphReachBool edge (rgPre 2) (rgPre 1) (rgPre 0) t && M.isAcceptCfg x.length t) (rgPre 2)
        then 1 else 0 := hOut2
    rw [hOut3, hEq23, hP0, hP1, hP2] at hc3
    dsimp only [cnt]
    by_contra hnz
    have hpos : 0 < countNatLt (fun t => graphReachBool edge V V 0 t && M.isAcceptCfg x.length t) V :=
      Nat.pos_of_ne_zero hnz
    have h1 : (if 0 < countNatLt (fun t => graphReachBool edge V V 0 t && M.isAcceptCfg x.length t) V
        then 1 else 0) = 1 := ite_eq_left_iff.mpr (fun h => absurd hpos h)
    rw [h1] at hc3
    simp at hc3
  · intro hCnt0
    obtain ⟨k1, hs1⟩ := nlBlockSteps_det_block_complete hB0 hvr0 (nlComplementPrelude_valid M (by omega))
      (nlBlockAt_seq_left hAt) (by change 0 + bPre.length < P.length; rw [hLenBlk] at hEx; omega) hPreR
    have hA1 : NLBlockAt P (0 + bPre.length) (nlSeq bReach bFlip) := nlBlockAt_seq_right hAt
    have hExReach : (0 + bPre.length) + bReach.length < P.length := by rw [hLenBlk] at hEx; omega
    obtain ⟨k2, rg2, hs2, hvr2, hOut2, _⟩ := nlReachExistsBlock_complete eOracle accOracle
      (base := 5) (rSrc := 0) (rLen := 1) (outReg := 3) (regs := rgPre)
      (edge := edge) (acc := fun t => M.isAcceptCfg x.length t)
      (by dsimp [accOracle, nlVertexOracle_of_nl]; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (Nat.le_refl _) hStepB hAccB hvrPre
      (by rw [hP0, hP2]; exact hVpos) (by rw [hP2]; exact hVSq)
      (fun _ idx _ _ => by rw [hP2]; rfl) (fun _ u _ _ => rfl)
      (by rw [hP2]; exact hedge) (nlBlockAt_seq_left hA1) hExReach
    have hA2 : NLBlockAt P (0 + bPre.length + bReach.length) bFlip := nlBlockAt_seq_right hA1
    have hExFlip : (0 + bPre.length + bReach.length) + 5 < P.length := by rw [hLenBlk] at hEx; omega
    obtain ⟨k3, rg3, hs3, hvr3, hOut3, _⟩ := nlFlipBitBlock_complete hB0 hB2 (by omega) (by omega) (by omega)
      hvr2 hA2 hExFlip
    have hs1' : NLBlockSteps P r B x 0 (0 + bPre.length) k1
        (encodeCfg B r 0 zeroRegs) (encodeCfg B r (0 + bPre.length) rgPre) := by
      simpa only [Nat.zero_add] using hs1
    have hs3' : NLBlockSteps P r B x (0 + bPre.length + bReach.length)
        (0 + bPre.length + bReach.length + bFlip.length) k3
        (encodeCfg B r (0 + bPre.length + bReach.length) rg2)
        (encodeCfg B r (0 + bPre.length + bReach.length + bFlip.length) rg3) := by
      rw [show bFlip.length = 5 from nlFlipBitBlock_length 3 4]; exact hs3
    have hsAll := complementNL_seq_complete bPre bReach bFlip hs1' hs2 hs3'
    rw [← hBlkEq, hCfg0] at hsAll
    refine ⟨k1 + (k2 + k3), encodeCfg B r blk.length rg3, hsAll, pcOf_encodeCfg hB0 r _ _, ?_⟩
    rw [decodeRegs_encodeCfg hB0 r _ hvr3, hOut3, hOut2, hP0, hP1, hP2]
    dsimp only [cnt] at hCnt0
    have hEq0 : (if 0 < countNatLt (fun t => graphReachBool edge V V 0 t && M.isAcceptCfg x.length t) V
        then 1 else 0) = 0 := ite_eq_right_iff.mpr (fun h => by omega)
    rw [hEq0]; rfl

/-- **Immerman–Szelepcsényi Theorem (`NL = co-NL`)**: `InNL` is closed under Boolean
complementation. -/
theorem inNL_eq_coNL : ∀ L : Word → Bool, InNL L ↔ InNL (fun x => !L x) := by
  have hCompl : ∀ L : Word → Bool, InNL L → InNL (fun x => !L x) := by
    rintro L ⟨M, hM, hAcc⟩
    refine ⟨complementNL M hM, complementNL_wf M hM, fun x => ?_⟩
    rw [complementNL_accepts_iff M hM x, ← hAcc x]
    rcases Bool.dichotomy (L x) with hF | hT
    · simp [hF]
    · simp [hT]
  intro L
  constructor
  · exact hCompl L
  · intro hNot
    have hDbl := hCompl (fun x => !L x) hNot
    simpa [Bool.not_not] using hDbl

end PNP.VLVNLSecondOrder
