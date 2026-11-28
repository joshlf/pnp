import PNP.ClockedAlternationSelfReduce

/-!
# Clocked Word-Level SAT Self-Reduction, Packet Certification, and `Σ₃^p` Kannan Lower Bound

This module builds on `PNP.ClockedAlternationSelfReduce` to establish three foundational uniform
clocked `BinaryMachine` results powering `PNP.ClockedAlternationKannan`:

1. **Word-Level Downward SAT Self-Reduction (`bmSelfReduceEval`, `bmSelfReduceEval_sound_raw`,
   `bmSelfReduceEval_complete`, `bmSelfReduceEval_inBM_P`):** Executes circuit-guided downward
   self-reduction directly on encoded formulas using `sbWordRestrictBody`, `sbRawPacketLookup`,
   `sbCleanSim` on `evalPure_inBM_P`, and `sbEvalFormula0`.
2. **Pairwise Circuit-Packet Certification (`bmCheckPacketPair`, `bmCheckPacketCertifiedBool`,
   `bmCheckPacketPair_inBM_P`):** Verifies raw circuit packets against `(f_raw, z_wit)` witnesses
   in `InBM_P`, avoiding any need for a syntactic `decodeFormula` machine.
3. **Unconditional Choice-Free Clocked `Σ₃^p` Kannan Lower Bound (`sbTakePrefix`,
   `kannanHardLang_inBM_Sigma3`, `inBM_sigma3_circuit_lower_bound`):** Proves unconditionally over
   `[propext, Quot.sound]` that `KannanTheorem.kannanHardLang c k ∈ InBM_Sigma3` and fails
   `SIZE(c * (n + 1) ^ k)` for all `n ≥ 2 ^ (c + k + 5)`.
-/

namespace PNP.ClockedAlternationSigma3

open PNP.BinaryMachine (Program)
open PNP.OptimalProofSystems (pairProof unpackPairProof)
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationEvaluators
open PNP.ClockedAlternationPureTables
open PNP.ClockedAlternationCookLevin
open PNP.ClockedAlternationCookLevinCompiler
open PNP.ClockedAlternationSelfReduce

export PNP.ClockedAlternationCore (
  Word bmEvaluate bmEvaluate_eq_evaluate bmTuple2 bmTuple3 bmTuple4
  InBM_P InBM_NP InBM_NP_Advice1 InBM_Sigma2 InBM_Pi2
  InBM_S2P InBM_S2P_Advice1 InBM_O2P InBM_O2P_Advice1 InBM_Sigma3 InBM_MA_Advice1
)

export PNP.ClockedAlternationHierarchy (
  inP_iff_inBM_P inBM_P_implies_inBM_NP inBM_NP_implies_inBM_Sigma2
  inBM_P_implies_inBM_O2P
  inBM_O2P_implies_inBM_S2P inBM_S2P_implies_inBM_Sigma2 inBM_S2P_implies_inBM_Pi2
  inBM_Sigma2_implies_inBM_Sigma3 inBM_O2P_implies_inPPoly
  inBM_O2P_Advice1_implies_inPPoly
  inBM_NP_Advice1_implies_inBM_S2P_Advice1 inBM_NP_Advice1_implies_inBM_MA_Advice1
)

export PNP.ClockedAlternationEvaluators (
  satWord_inBM_NP satWord_inBM_S2P satWord_inBM_Sigma2 evalTablePacket evalTable_inBM_P
)

export PNP.ClockedAlternationPureTables (
  evalPurePacket evalPure_inBM_P computesTableBoolPacket computesTableBool_inBM_P
)

export PNP.ClockedAlternationCookLevin (
  bmTableauFormula bmTableauWord satisfiable_bmTableauFormula_iff bmTableauWord_eq
  bmTableauWord_length_le
)

export PNP.ClockedAlternationSelfReduce (
  sbCompileTableau sb_compileTableau bmTableauCompileBound_poly
  bmRawPacketLookup bmRawPacketEval bmEvalRawFormula bmEvalRawFormulaPacket
  bmEvalRawFormula_encodeFormula bmEvalRawFormula_eq_true_imp_exists bmEvalRawFormula_inBM_P
)

/-! ## Section 1: Clocked Word-Level Downward SAT Self-Reduction and Packet Certification -/

/-- Iterative downward self-reduction loop guided by raw circuit packet `pkt`: at step `n + 1`,
queries `bmRawPacketEval pkt` on the `false`-restricted subformula `unary n ++ b0`, branching to
`b0` if accepted and otherwise restricting by `true`. -/
def bmSelfReduceLoop (pkt : Word) : Nat → Word → Bool
  | 0, cur => evalFormula0Body cur
  | n + 1, cur =>
      match wordRestrictBody false cur with
      | none => false
      | some b0 =>
          if bmRawPacketEval pkt (SATCertificate.unary n ++ b0) then
            bmSelfReduceLoop pkt n b0
          else
            match wordRestrictBody true cur with
            | none => false
            | some b1 => bmSelfReduceLoop pkt n b1

/-- Raw-word downward self-reduction verifier guided by raw circuit packet `pkt`. -/
def bmSelfReduceEval (pkt f_raw : Word) : Bool :=
  match SATCertificate.parseUnary f_raw with
  | none => false
  | some (n, body) => bmSelfReduceLoop pkt n body

/-- Single-word packet encoding `(cPkt, f_raw)` for `bmSelfReduceEval`. -/
def bmSelfReduceEvalPacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (cPkt, f_raw) => bmSelfReduceEval cPkt f_raw

private def bmSelfReduceWitness (pkt : Word) : Nat → Word → Word
  | 0, _ => []
  | n + 1, cur =>
      match wordRestrictBody false cur with
      | none => []
      | some b0 =>
          if bmRawPacketEval pkt (SATCertificate.unary n ++ b0) then
            false :: bmSelfReduceWitness pkt n b0
          else
            match wordRestrictBody true cur with
            | none => []
            | some b1 => true :: bmSelfReduceWitness pkt n b1

private theorem bmSelfReduceLoop_eq_evalRaw (pkt : Word) :
    ∀ (n : Nat) (cur : Word),
      bmSelfReduceLoop pkt n cur = true →
        bmEvalRawLoop n (bmSelfReduceWitness pkt n cur) cur = true := by
  intro n; induction n with
  | zero => intro cur h; exact h
  | succ n ih =>
      intro cur h
      simp only [bmSelfReduceLoop] at h
      cases h0 : wordRestrictBody false cur with
      | none => simp [h0] at h
      | some b0 =>
          simp only [h0] at h
          cases hq : bmRawPacketEval pkt (SATCertificate.unary n ++ b0) with
          | true =>
              simp only [hq, ↓reduceIte] at h
              simp only [bmSelfReduceWitness, h0, hq, ↓reduceIte, bmEvalRawLoop]
              exact ih b0 h
          | false =>
              simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
              cases h1 : wordRestrictBody true cur with
              | none => simp [h1] at h
              | some b1 =>
                  simp only [h1] at h
                  simp only [bmSelfReduceWitness, h0, hq, Bool.false_eq_true, ↓reduceIte,
                    h1, bmEvalRawLoop]
                  exact ih b1 h

/-- **Unconditional Raw Soundness of `bmSelfReduceEval`:** For *any* raw packet `pkt` and *any*
raw bitstring `f_raw`, if `bmSelfReduceEval pkt f_raw = true`, then `f_raw` is the canonical
encoding of a satisfiable formula `ψ` (so `SATCertificate.satWord f_raw = true`). -/
theorem bmSelfReduceEval_sound_raw (pkt f_raw : Word) (h : bmSelfReduceEval pkt f_raw = true) :
    ∃ (n : Nat) (ψ : FiniteSearch.Formula n),
      f_raw = SATCertificate.encodeFormula ψ ∧ FiniteSearch.Satisfiable ψ := by
  unfold bmSelfReduceEval at h
  cases hp : SATCertificate.parseUnary f_raw with
  | none => simp [hp] at h
  | some nb =>
      rcases nb with ⟨n, body⟩
      simp only [hp] at h
      have hraw : bmEvalRawFormula f_raw (bmSelfReduceWitness pkt n body) = true := by
        simp only [bmEvalRawFormula, hp]
        exact bmSelfReduceLoop_eq_evalRaw pkt n body h
      obtain ⟨m, ψ, hf, hev⟩ := bmEvalRawFormula_eq_true_imp_exists hraw
      exact ⟨m, ψ, hf, _, hev⟩

/-- **Unconditional Soundness of `bmSelfReduceEval` on Encoded Formulas:** For *any* raw circuit
packet `pkt` and any formula `f`, `bmSelfReduceEval pkt (encodeFormula f) = true` implies
`FiniteSearch.Satisfiable f`. -/
theorem bmSelfReduceEval_sound (pkt : Word) {n : Nat} (f : FiniteSearch.Formula n)
    (h : bmSelfReduceEval pkt (SATCertificate.encodeFormula f) = true) :
    FiniteSearch.Satisfiable f := by
  unfold bmSelfReduceEval SATCertificate.encodeFormula at h
  rw [SATCertificate.parseUnary_append] at h
  have hraw : bmEvalRawFormula (SATCertificate.encodeFormula f)
      (bmSelfReduceWitness pkt n (SATCertificate.encodeBody f)) = true := by
    simp only [bmEvalRawFormula, SATCertificate.encodeFormula, SATCertificate.parseUnary_append]
    exact bmSelfReduceLoop_eq_evalRaw pkt n (SATCertificate.encodeBody f) h
  rw [bmEvalRawFormula_encodeFormula] at hraw
  exact ⟨_, hraw⟩

/-- **Completeness of `bmSelfReduceEval`:** If `Cs` solves `SATCertificate.satWord` at every
slice `l < |encodeFormula f|` and `f` is satisfiable, then `bmSelfReduceEval` guided by
`encodeCircuitPacket Cs` accepts `encodeFormula f`. -/
theorem bmSelfReduceEval_complete (Cs : List OracleCircuit.Circuit) {n : Nat}
    (f : FiniteSearch.Formula n)
    (hCs : ∀ l : Nat, l < (SATCertificate.encodeFormula f).length →
      ∃ C, Cs[l]? = some C ∧ ConstructiveKarpLipton.ComputesSlice C SATCertificate.satWord l)
    (hf : FiniteSearch.Satisfiable f) :
    bmSelfReduceEval (ConstructiveKarpLipton.encodeCircuitPacket Cs)
      (SATCertificate.encodeFormula f) = true := by
  have hloop : ∀ (m : Nat) (g : FiniteSearch.Formula m),
      (∀ l : Nat, l < (SATCertificate.encodeFormula g).length →
        ∃ C, Cs[l]? = some C ∧ ConstructiveKarpLipton.ComputesSlice C SATCertificate.satWord l) →
      FiniteSearch.sat g = true →
      bmSelfReduceLoop (ConstructiveKarpLipton.encodeCircuitPacket Cs) m
        (SATCertificate.encodeBody g) = true := by
    intro m; induction m with
    | zero =>
        intro g _ hsat
        simp only [bmSelfReduceLoop, evalFormula0Body_encodeBody]
        exact hsat
    | succ m ih =>
        intro g hC hsat
        have hwr0 : wordRestrictBody false (SATCertificate.encodeBody g) =
            some (SATCertificate.encodeBody (g.restrict false)) := by
          simpa [wordRestrictBody] using wordRestrictBody_encodeBody g false []
        have hwr1 : wordRestrictBody true (SATCertificate.encodeBody g) =
            some (SATCertificate.encodeBody (g.restrict true)) := by
          simpa [wordRestrictBody] using wordRestrictBody_encodeBody g true []
        have hlt0 := SATCertificate.encodeFormula_restrict_length_lt g false
        have hlt1 := SATCertificate.encodeFormula_restrict_length_lt g true
        let w0 := SATCertificate.encodeFormula (g.restrict false)
        obtain ⟨C0, hget0, hwf0, _, hev0⟩ := hC w0.length hlt0
        have hw0_lt : w0.length < Cs.length := by
          by_cases h : w0.length < Cs.length
          · exact h
          · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget0
        have hCs0 : Cs[w0.length] = C0 := by
          rw [List.getElem?_eq_getElem hw0_lt] at hget0; exact Option.some.inj hget0
        have hq : bmRawPacketEval (ConstructiveKarpLipton.encodeCircuitPacket Cs) w0 =
            FiniteSearch.sat (g.restrict false) := by
          rw [bmRawPacketEval_encodeCircuitPacket Cs w0 hw0_lt (hCs0 ▸ hwf0), hCs0,
            hev0 w0 rfl, SATCertificate.satWord_encodeFormula]
        simp only [bmSelfReduceLoop, hwr0]
        change (if bmRawPacketEval (ConstructiveKarpLipton.encodeCircuitPacket Cs) w0 = true then
          bmSelfReduceLoop (ConstructiveKarpLipton.encodeCircuitPacket Cs) m
            (SATCertificate.encodeBody (g.restrict false))
          else match wordRestrictBody true (SATCertificate.encodeBody g) with
            | none => false
            | some b1 => bmSelfReduceLoop (ConstructiveKarpLipton.encodeCircuitPacket Cs) m b1) = true
        rw [hq]
        cases hs0 : FiniteSearch.sat (g.restrict false) with
        | true =>
            simp only [↓reduceIte]
            exact ih (g.restrict false) (fun l hl => hC l (Nat.lt_trans hl hlt0)) hs0
        | false =>
            have hs1 : FiniteSearch.sat (g.restrict true) = true := by
              simpa only [FiniteSearch.sat, hs0, Bool.false_or] using hsat
            simp only [Bool.false_eq_true, ↓reduceIte, hwr1]
            exact ih (g.restrict true) (fun l hl => hC l (Nat.lt_trans hl hlt1)) hs1
  unfold bmSelfReduceEval SATCertificate.encodeFormula
  rw [SATCertificate.parseUnary_append]
  exact hloop n f hCs ((FiniteSearch.sat_iff_satisfiable f).mpr hf)

private def bmSelfReduceStep (pkt : Word) : Nat → Word → Option Word
  | 0, cur => some cur
  | n + 1, cur =>
      match wordRestrictBody false cur with
      | none => none
      | some b0 =>
          if bmRawPacketEval pkt (SATCertificate.unary n ++ b0) then
            bmSelfReduceStep pkt n b0
          else
            match wordRestrictBody true cur with
            | none => none
            | some b1 => bmSelfReduceStep pkt n b1

private theorem bmSelfReduceLoop_eq_step (pkt : Word) (n : Nat) (cur : Word) :
    bmSelfReduceLoop pkt n cur =
      match bmSelfReduceStep pkt n cur with
      | none => false
      | some curEnd => evalFormula0Body curEnd := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
      simp only [bmSelfReduceLoop, bmSelfReduceStep]
      cases wordRestrictBody false cur with
      | none => rfl
      | some b0 =>
          by_cases hq : bmRawPacketEval pkt (SATCertificate.unary n ++ b0) = true
          · simp only [hq, ↓reduceIte]; exact ih b0
          · simp only [hq]
            cases wordRestrictBody true cur with
            | none => rfl
            | some b1 => exact ih b1

private theorem bmSelfReduceStep_length_le (pkt : Word) (n : Nat) (cur curEnd : Word)
    (h : bmSelfReduceStep pkt n cur = some curEnd) : curEnd.length ≤ cur.length := by
  induction n generalizing cur with
  | zero => cases h; exact le_rfl
  | succ n ih =>
      simp only [bmSelfReduceStep] at h
      cases h0 : wordRestrictBody false cur with
      | none => simp [h0] at h
      | some b0 =>
          simp only [h0] at h
          by_cases hq : bmRawPacketEval pkt (SATCertificate.unary n ++ b0) = true
          · simp only [hq, ↓reduceIte] at h
            exact le_trans (ih b0 h) (wordRestrictBody_length_le false cur b0 h0)
          · simp only [hq] at h
            cases h1 : wordRestrictBody true cur with
            | none => simp [h1] at h
            | some b1 =>
                simp only [h1] at h
                exact le_trans (ih b1 h) (wordRestrictBody_length_le true cur b1 h1)

private def sbSelfReduceEval (p_ep : Program) (c_ep k_ep : Nat) : StackBlock 20 2 :=
  let takeTrue : StackBlock 20 2 :=
    sbSeq2 (sbWordRestrictBody 20 true 12 14 16 17)
      (sbSeq1 (.push 15 true) (sbRet 0))
      (sbSeq1 (sbRevInto 20 14 16) (sbSeq1 (sbRevInto 20 16 12) (sbRet 1)))
  let takeFalse : StackBlock 20 2 :=
    sbSeq1 (sbClear 20 12)
      (sbSeq1 (sbRevInto 20 14 16) (sbSeq1 (sbRevInto 20 16 12) (sbRet 1)))
  let buildQuery : StackBlock 20 1 :=
    sbSeq1 (sbCopyWord 20 14 16 17)
      (sbSeq1 (.push 16 false)
        (sbSeq1 (sbCopyWord 20 13 17 18) (sbRevInto 20 17 16)))
  let runQuery : StackBlock 20 2 :=
    sbSeq1 buildQuery
      (sbSeq1 (sbCopyWord 20 11 17 18)
        (sbSeq1 (sbCopyWord 20 16 18 19)
          (sbSeq2 (sbRawPacketLookup 20 17 18 19 1 2)
            (sbSeq1 (sbClear 20 16) (sbSeq1 (sbClear 20 14) takeTrue))
            (sbSeq1 (sbPackPair 20 19 16 0 1)
              (sbSeq1 (sbClear 20 19)
                (sbSeq1 (sbClear 20 16)
                  (sbSeq2 (sbCleanSim p_ep c_ep k_ep 9 false)
                    (sbSeq1 (sbClear 20 14) takeTrue)
                    takeFalse)))))))
  let oneIter : StackBlock 20 2 :=
    sbSeq1 (sbCopyWord 20 12 16 17)
      (sbSeq2 (sbWordRestrictBody 20 false 16 14 17 18)
        (sbSeq1 (.push 15 true) (sbRet 0))
        runQuery)
  let loopBody : StackBlock 20 2 := sbIfPop 13 (sbRet 0) oneIter oneIter
  sbSeq2 (sbUnpackPair 20 0 11 12 16)
    (sbSeq2 (sbParseUnary 20 12 13 16)
      (sbSeq1 (.loop loopBody)
        (sbIfPop 15 (sbEvalFormula0 20 12 16 17 18) (sbRet 0) (sbRet 0)))
      (sbRet 0))
    (sbRet 0)

/-- Clocked uniform decidability of `bmSelfReduceEvalPacket` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem bmSelfReduceEval_inBM_P : InBM_P bmSelfReduceEvalPacket := by
  obtain ⟨p_ep, c_ep, k_ep, hp_ep⟩ := evalPure_inBM_P
  let Csim := cleanSimConst p_ep c_ep k_ep
  let Citer := Csim * 3 ^ (k_ep + 1) + 900
  let Ctot := Citer + 200
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ pkt : Word,
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (bmSelfReduceEvalPacket pkt) := by
    refine sb_poly (by omega : 0 < 20) (sbSelfReduceEval p_ep c_ep k_ep)
      bmSelfReduceEvalPacket Ctot (k_ep + 2) fun pkt => ?_
    let st0 : SBState 20 := fun i => if i.val = 0 then pkt else []
    have hst0 : ∀ i : Fin 20, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    let takeTrue : StackBlock 20 2 :=
      sbSeq2 (sbWordRestrictBody 20 true 12 14 16 17)
        (sbSeq1 (.push 15 true) (sbRet 0))
        (sbSeq1 (sbRevInto 20 14 16) (sbSeq1 (sbRevInto 20 16 12) (sbRet 1)))
    let takeFalse : StackBlock 20 2 :=
      sbSeq1 (sbClear 20 12)
        (sbSeq1 (sbRevInto 20 14 16) (sbSeq1 (sbRevInto 20 16 12) (sbRet 1)))
    let buildQuery : StackBlock 20 1 :=
      sbSeq1 (sbCopyWord 20 14 16 17)
        (sbSeq1 (.push 16 false)
          (sbSeq1 (sbCopyWord 20 13 17 18) (sbRevInto 20 17 16)))
    let runQuery : StackBlock 20 2 :=
      sbSeq1 buildQuery
        (sbSeq1 (sbCopyWord 20 11 17 18)
          (sbSeq1 (sbCopyWord 20 16 18 19)
            (sbSeq2 (sbRawPacketLookup 20 17 18 19 1 2)
              (sbSeq1 (sbClear 20 16) (sbSeq1 (sbClear 20 14) takeTrue))
              (sbSeq1 (sbPackPair 20 19 16 0 1)
                (sbSeq1 (sbClear 20 19)
                  (sbSeq1 (sbClear 20 16)
                    (sbSeq2 (sbCleanSim p_ep c_ep k_ep 9 false)
                      (sbSeq1 (sbClear 20 14) takeTrue)
                      takeFalse)))))))
    let oneIter : StackBlock 20 2 :=
      sbSeq1 (sbCopyWord 20 12 16 17)
        (sbSeq2 (sbWordRestrictBody 20 false 16 14 17 18)
          (sbSeq1 (.push 15 true) (sbRet 0))
          runQuery)
    let loopBody : StackBlock 20 2 := sbIfPop 13 (sbRet 0) oneIter oneIter
    have hpow_ge : pkt.length + 2 ≤ (pkt.length + 2) ^ (k_ep + 1) := by
      have h1 : 1 ≤ (pkt.length + 2) ^ k_ep := Nat.one_le_pow k_ep _ (by omega)
      rw [Nat.pow_succ]; exact le_trans (by rw [Nat.one_mul]) (Nat.mul_le_mul_right _ h1)
    have hpow_ge2 : (pkt.length + 2) ^ 2 ≤ (pkt.length + 2) ^ (k_ep + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_step : (pkt.length + 2) * (pkt.length + 2) ^ (k_ep + 1) =
        (pkt.length + 2) ^ (k_ep + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ring
    cases hunp : unpackPairProof pkt with
    | none =>
        simp only [bmSelfReduceEvalPacket, hunp, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨st1, hsb1, _⟩ := @sb_unpackPair_none 20 0 11 12 16
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pkt st0 rfl (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 16 (by decide)) hunp
        refine ⟨st1, sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) ?_⟩
        have h1 : 6 * pkt.length + 20 ≤ 200 * (pkt.length + 2) ^ (k_ep + 2) := by
          have : 1 ≤ (pkt.length + 2) ^ (k_ep + 1) := by omega
          nlinarith
        have h2 : 200 * (pkt.length + 2) ^ (k_ep + 2) ≤ Ctot * (pkt.length + 2) ^ (k_ep + 2) :=
          Nat.mul_le_mul_right _ (by dsimp only [Ctot]; omega)
        omega
    | some pf =>
        rcases pf with ⟨cPkt, f_raw⟩
        have hpkt_eq : pkt = pairProof cPkt f_raw := unpackPairProof_sound hunp
        have hlen_pkt : pkt.length = 2 * cPkt.length + f_raw.length + 1 := by
          rw [hpkt_eq]; simp [pairProof, SATCertificate.unary_length]; omega
        simp only [bmSelfReduceEvalPacket, hunp, bmSelfReduceEval]
        have eUnp := @sb_unpackPair_some 20 0 11 12 16
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          cPkt f_raw st0 hpkt_eq (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 16 (by decide))
        rw [← hpkt_eq] at eUnp
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 cPkt) 12 f_raw
        cases hpu : SATCertificate.parseUnary f_raw with
        | none =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s2, ep, _⟩ := @sb_parseUnary_none 20 12 13 16 (by decide) (by decide) (by decide)
              s1 (by simp only [s1, sbUpd_self]; exact hpu) (by simp [s1, hst0 16 (by decide)])
            rw [show s1 12 = f_raw by simp [s1]] at ep
            refine ⟨s2, sb_weaken (sb_seq2_0 eUnp (sb_seq2_1 ep (sb_ret (0 : Fin 2) s2))) ?_⟩
            have h1 : 6 * pkt.length + 10 + (4 * f_raw.length + 5 + 1) ≤
                200 * (pkt.length + 2) ^ (k_ep + 2) := by
              have : 1 ≤ (pkt.length + 2) ^ (k_ep + 1) := by omega
              nlinarith
            have h2 : 200 * (pkt.length + 2) ^ (k_ep + 2) ≤ Ctot * (pkt.length + 2) ^ (k_ep + 2) :=
              Nat.mul_le_mul_right _ (by dsimp only [Ctot]; omega)
            omega
        | some nb =>
            rcases nb with ⟨n, body⟩
            have hfraw := SATCertificate.parseUnary_sound hpu
            have hlen_f : f_raw.length = n + 1 + body.length := by
              have := congrArg List.length hfraw; simp [SATCertificate.unary] at this; omega
            have ep := @sb_parseUnary_some 20 12 13 16 (by decide) (by decide) (by decide) n body s1
              (by simp [s1, hfraw]) (by simp [s1, hst0 16 (by decide)])
            rw [show s1 13 = [] by simp [s1, hst0 13 (by decide)], List.append_nil] at ep
            let s2 := sbUpd (sbUpd s1 12 body) 13 (List.replicate n true)
            let Bstep : Nat := Citer * (pkt.length + 2) ^ (k_ep + 1)
            have h1_Bstep : 900 * (pkt.length + 2) ≤ Bstep := by
              dsimp only [Bstep, Citer]
              have h1 := Nat.mul_le_mul_left 900 hpow_ge
              rw [Nat.add_mul]; omega
            -- Loop invariant for `.loop loopBody` matching `bmSelfReduceStep cPkt`.
            have hLoop : ∀ (m : Nat) (cur : Word) (s : SBState 20),
                m ≤ n → cur.length ≤ body.length →
                (∀ i : Fin 20, i.val ≤ 10 → s i = []) →
                s 11 = cPkt → s 12 = cur → s 13 = List.replicate m true →
                s 14 = [] → s 15 = [] → s 16 = [] → s 17 = [] → s 18 = [] → s 19 = [] →
                match bmSelfReduceStep cPkt m cur with
                | none =>
                    ∃ sEnd, SB (.loop loopBody) s 0 sEnd (m * Bstep + Bstep) ∧ sEnd 15 = [true]
                | some curEnd =>
                    ∃ sEnd, SB (.loop loopBody) s 0 sEnd (m * Bstep + 3) ∧
                      sEnd 12 = curEnd ∧ curEnd.length ≤ cur.length ∧
                      sEnd 15 = [] ∧ sEnd 16 = [] ∧ sEnd 17 = [] ∧ sEnd 18 = [] := by
              intro m; induction m with
              | zero =>
                  intro cur s _ _ _ _ h12 h13 _ h15 h16 h17 h18 _
                  exact ⟨s, sb_weaken (sb_loop_exit (sb_ifPop_empty h13 (sb_ret (0 : Fin 2) s)))
                    (by omega), h12, le_rfl, h15, h16, h17, h18⟩
              | succ m ih =>
                  intro cur s hm hcur hlo h11 h12 h13 h14 h15 h16 h17 h18 h19
                  have h13' : s 13 = true :: List.replicate m true := by
                    simpa [List.replicate_succ] using h13
                  let sA := sbUpd s 13 (List.replicate m true)
                  have hsA_lo : ∀ i : Fin 20, i.val ≤ 10 → sA i = [] := fun i hi => by
                    dsimp only [sA]; rw [sbUpd_ne _ (by intro h; subst h; omega), hlo i hi]
                  -- Copy `cur` (12) to 16 using 17, then run `sbWordRestrictBody false`.
                  have eCpCur := @sb_copyWord 20 12 16 17 (by decide) (by decide) (by decide) sA
                    (by simp [sA, h17])
                  rw [show sA 12 = cur by simp [sA, h12],
                    show sA 16 = [] by simp [sA, h16], List.append_nil] at eCpCur
                  let sB := sbUpd sA 16 cur
                  have eWr0 := @sb_wordRestrictBody 20 false 16 14 17 18
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sB
                    (by simp [sB, sA, sbUpd, h14]) (by simp [sB, sA, sbUpd, h17])
                    (by simp [sB, sA, sbUpd, h18])
                  rw [show sB 16 = cur from sbUpd_self _ _ _] at eWr0
                  simp only [bmSelfReduceStep]
                  cases hwr0 : wordRestrictBody false cur with
                  | none =>
                      simp only [hwr0] at eWr0 ⊢
                      let sC := sbUpd (sbUpd (sbUpd (sbUpd sB 16 []) 14 []) 17 []) 18 []
                      have ePush := sb_push 15 true sC
                      rw [show sC 15 = [] by simp [sC, sB, sA, sbUpd, h15]] at ePush
                      have eOne : SB oneIter sA 0 (sbUpd sC 15 [true]) (21 * cur.length + 28) :=
                        sb_weaken (sb_seq1 eCpCur (sb_seq2_0 eWr0 (sb_seq1 ePush (sb_ret (0 : Fin 2) _))))
                          (by omega)
                      refine ⟨sbUpd sC 15 [true],
                        sb_weaken (sb_loop_exit (sb_ifPop_true h13' eOne)) ?_, sbUpd_self _ _ _⟩
                      omega
                  | some b0 =>
                      simp only [hwr0] at eWr0 ⊢
                      have hb0_le := wordRestrictBody_length_le false cur b0 hwr0
                      let sC := sbUpd (sbUpd (sbUpd (sbUpd sB 16 []) 14 b0) 17 []) 18 []
                      -- Reusable helper for `takeTrue` from state `sT` with `14..19 = []`, `0..10 = []`.
                      have hTakeTrue : ∀ (sT : SBState 20),
                          (∀ i : Fin 20, i.val ≤ 10 → sT i = []) →
                          sT 11 = cPkt → sT 12 = cur → sT 13 = List.replicate m true →
                          sT 14 = [] → sT 15 = [] → sT 16 = [] → sT 17 = [] →
                          sT 18 = [] → sT 19 = [] →
                          match wordRestrictBody true cur with
                          | none =>
                              ∃ sT', SB takeTrue sT 0 sT' (14 * cur.length + 25) ∧ sT' 15 = [true]
                          | some b1 =>
                              ∃ sT', SB takeTrue sT 1 sT' (24 * cur.length + 35) ∧
                                (∀ i : Fin 20, i.val ≤ 10 → sT' i = []) ∧
                                sT' 11 = cPkt ∧ sT' 12 = b1 ∧ sT' 13 = List.replicate m true ∧
                                sT' 14 = [] ∧ sT' 15 = [] ∧ sT' 16 = [] ∧ sT' 17 = [] ∧
                                sT' 18 = [] ∧ sT' 19 = [] := by
                        intro sT tLo t11 t12 t13 t14 t15 t16 t17 t18 t19
                        have eWr1 := @sb_wordRestrictBody 20 true 12 14 16 17
                          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sT
                          t14 t16 t17
                        rw [t12] at eWr1
                        cases hwr1 : wordRestrictBody true cur with
                        | none =>
                            simp only [hwr1] at eWr1 ⊢
                            let sU := sbUpd (sbUpd (sbUpd (sbUpd sT 12 []) 14 []) 16 []) 17 []
                            have eP := sb_push 15 true sU
                            rw [show sU 15 = [] by simp [sU, sbUpd, t15]] at eP
                            exact ⟨sbUpd sU 15 [true],
                              sb_weaken (sb_seq2_0 eWr1 (sb_seq1 eP (sb_ret (0 : Fin 2) _))) (by omega),
                              sbUpd_self _ _ _⟩
                        | some b1 =>
                            simp only [hwr1] at eWr1 ⊢
                            have hb1_le := wordRestrictBody_length_le true cur b1 hwr1
                            let sU := sbUpd (sbUpd (sbUpd (sbUpd sT 12 []) 14 b1) 16 []) 17 []
                            have eR1 := sb_revInto (by decide : (14 : Fin 20) ≠ 16) sU
                            rw [show sU 14 = b1 by simp [sU, sbUpd],
                              show sU 16 = [] by simp [sU, sbUpd], List.append_nil] at eR1
                            let sV := sbUpd (sbUpd sU 14 []) 16 b1.reverse
                            have eR2 := sb_revInto (by decide : (16 : Fin 20) ≠ 12) sV
                            rw [show sV 16 = b1.reverse from sbUpd_self _ _ _,
                              show sV 12 = [] by simp [sV, sU, sbUpd],
                              List.reverse_reverse, List.length_reverse, List.append_nil] at eR2
                            let sW := sbUpd (sbUpd sV 16 []) 12 b1
                            refine ⟨sW,
                              sb_weaken (sb_seq2_1 eWr1 (sb_seq1 eR1 (sb_seq1 eR2 (sb_ret (1 : Fin 2) sW))))
                                (by omega),
                              fun i hi => by
                                dsimp only [sW, sV, sU]
                                repeat rw [sbUpd_ne _ (by intro h; subst h; omega)]
                                exact tLo i hi,
                              by simp [sW, sV, sU, sbUpd, t11], sbUpd_self _ _ _,
                              by simp [sW, sV, sU, sbUpd, t13], by simp [sW, sV, sbUpd],
                              by simp [sW, sV, sU, sbUpd, t15], by simp [sW, sbUpd],
                              by simp [sW, sV, sU, sbUpd], by simp [sW, sV, sU, sbUpd, t18],
                              by simp [sW, sV, sU, sbUpd, t19]⟩
                      -- Build query `w0 = unary m ++ b0` in reg 16.
                      let w0 := SATCertificate.unary m ++ b0
                      have hw0_len : w0.length = m + 1 + b0.length := by
                        simp [w0, SATCertificate.unary_length]
                      have eQ1 := @sb_copyWord 20 14 16 17 (by decide) (by decide) (by decide) sC
                        (by simp [sC, sbUpd])
                      rw [show sC 14 = b0 by simp [sC, sbUpd], show sC 16 = [] by simp [sC, sbUpd],
                        List.append_nil] at eQ1
                      let sQ1 := sbUpd sC 16 b0
                      have eQ2 := sb_push 16 false sQ1
                      rw [show sQ1 16 = b0 from sbUpd_self _ _ _] at eQ2
                      let sQ2 := sbUpd sQ1 16 (false :: b0)
                      have eQ3 := @sb_copyWord 20 13 17 18 (by decide) (by decide) (by decide) sQ2
                        (by simp [sQ2, sQ1, sC, sbUpd])
                      rw [show sQ2 13 = List.replicate m true by simp [sQ2, sQ1, sC, sB, sA, sbUpd],
                        show sQ2 17 = [] by simp [sQ2, sQ1, sC, sbUpd],
                        List.length_replicate, List.append_nil] at eQ3
                      let sQ3 := sbUpd sQ2 17 (List.replicate m true)
                      have eQ4 := sb_revInto (by decide : (17 : Fin 20) ≠ 16) sQ3
                      rw [show sQ3 17 = List.replicate m true from sbUpd_self _ _ _,
                        show sQ3 16 = false :: b0 by simp [sQ3, sQ2, sbUpd],
                        List.reverse_replicate, List.length_replicate,
                        show List.replicate m true ++ false :: b0 = w0 by
                          simp [w0, SATCertificate.unary, List.append_assoc]] at eQ4
                      let sQ4 := sbUpd (sbUpd sQ3 17 []) 16 w0
                      have eBQ : SB buildQuery sC 0 sQ4 (7 * b0.length + 10 * m + 16) :=
                        sb_weaken (sb_seq1 eQ1 (sb_seq1 eQ2 (sb_seq1 eQ3 eQ4))) (by omega)
                      -- Copy `cPkt` (11) to 17 and `w0` (16) to 18, then run `sbRawPacketLookup`.
                      have eCpP := @sb_copyWord 20 11 17 18 (by decide) (by decide) (by decide) sQ4
                        (by simp [sQ4, sQ3, sQ2, sQ1, sC, sbUpd])
                      rw [show sQ4 11 = cPkt by simp [sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h11],
                        show sQ4 17 = [] by simp [sQ4, sbUpd], List.append_nil] at eCpP
                      let sL1 := sbUpd sQ4 17 cPkt
                      have eCpW := @sb_copyWord 20 16 18 19 (by decide) (by decide) (by decide) sL1
                        (by simp [sL1, sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h19])
                      rw [show sL1 16 = w0 by simp [sL1, sQ4, sbUpd],
                        show sL1 18 = [] by simp [sL1, sQ4, sQ3, sQ2, sQ1, sC, sbUpd],
                        List.append_nil] at eCpW
                      let sL2 := sbUpd sL1 18 w0
                      have hsL2_lo : ∀ i : Fin 20, i.val ≤ 10 → sL2 i = [] := fun i hi => by
                        dsimp only [sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sB]
                        repeat rw [sbUpd_ne _ (by intro h; subst h; omega)]
                        exact hsA_lo i hi
                      have eLk := @sb_rawPacketLookup 20 17 18 19 1 2
                        (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) sL2
                        (by simp [sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h19])
                        (hsL2_lo 1 (by decide)) (hsL2_lo 2 (by decide))
                      rw [show sL2 17 = cPkt by simp [sL2, sL1, sbUpd],
                        show sL2 18 = w0 from sbUpd_self _ _ _] at eLk
                      let sLk0 := sbUpd (sbUpd (sbUpd (sbUpd (sbUpd sL2 17 []) 18 []) 19 []) 1 []) 2 []
                      -- Handle the two lookup outcomes (`none` vs `some cWord`).
                      have hStepTrueBranch : ∀ (sT : SBState 20) (bPre : Nat),
                          bPre + (24 * cur.length + 40) ≤ Bstep →
                          (∀ i : Fin 20, i.val ≤ 10 → sT i = []) →
                          sT 11 = cPkt → sT 12 = cur → sT 13 = List.replicate m true →
                          sT 14 = [] → sT 15 = [] → sT 16 = [] → sT 17 = [] →
                          sT 18 = [] → sT 19 = [] →
                          (∀ {q : Fin 2} {sOut : SBState 20} {bd : Nat},
                            SB takeTrue sT q sOut bd → SB oneIter sA q sOut (bPre + bd)) →
                          match (match wordRestrictBody true cur with
                                 | none => none
                                 | some b1 => bmSelfReduceStep cPkt m b1) with
                          | none =>
                              ∃ sEnd, SB (.loop loopBody) s 0 sEnd ((m + 1) * Bstep + Bstep) ∧
                                sEnd 15 = [true]
                          | some curEnd =>
                              ∃ sEnd, SB (.loop loopBody) s 0 sEnd ((m + 1) * Bstep + 3) ∧
                                sEnd 12 = curEnd ∧ curEnd.length ≤ cur.length ∧
                                sEnd 15 = [] ∧ sEnd 16 = [] ∧ sEnd 17 = [] ∧ sEnd 18 = [] := by
                        intro sT bPre hbPre tLo t11 t12 t13 t14 t15 t16 t17 t18 t19 hWrap
                        have hTT := hTakeTrue sT tLo t11 t12 t13 t14 t15 t16 t17 t18 t19
                        cases hwr1 : wordRestrictBody true cur with
                        | none =>
                            simp only [hwr1] at hTT ⊢
                            obtain ⟨sT', eTT, h15T⟩ := hTT
                            refine ⟨sT', sb_weaken (sb_loop_exit (sb_ifPop_true h13' (hWrap eTT))) ?_, h15T⟩
                            rw [Nat.add_mul, Nat.one_mul]; omega
                        | some b1 =>
                            simp only [hwr1] at hTT ⊢
                            have hb1_le := wordRestrictBody_length_le true cur b1 hwr1
                            obtain ⟨sT', eTT, lo', t11', t12', t13', t14', t15', t16', t17', t18', t19'⟩ := hTT
                            have hrec := ih b1 sT' (by omega) (le_trans hb1_le hcur)
                              lo' t11' t12' t13' t14' t15' t16' t17' t18' t19'
                            cases hst : bmSelfReduceStep cPkt m b1 with
                            | none =>
                                simp only [hst] at hrec ⊢
                                obtain ⟨sEnd, eRec, h15E⟩ := hrec
                                refine ⟨sEnd, sb_weaken (sb_loop_step (sb_ifPop_true h13' (hWrap eTT)) eRec)
                                  ?_, h15E⟩
                                rw [Nat.add_mul, Nat.one_mul]; omega
                            | some curEnd =>
                                simp only [hst] at hrec ⊢
                                obtain ⟨sEnd, eRec, h12E, hlE, h15E, h16E, h17E, h18E⟩ := hrec
                                refine ⟨sEnd, sb_weaken (sb_loop_step (sb_ifPop_true h13' (hWrap eTT)) eRec)
                                  ?_, h12E, le_trans hlE hb1_le, h15E, h16E, h17E, h18E⟩
                                rw [Nat.add_mul, Nat.one_mul]; omega
                      cases hlk : bmRawPacketLookup cPkt w0.length with
                      | none =>
                          simp only [hlk] at eLk
                          have hrawF : bmRawPacketEval cPkt w0 = false := by
                            simp [bmRawPacketEval, hlk]
                          simp only [show bmRawPacketEval cPkt (SATCertificate.unary m ++ b0) = false
                            from hrawF, Bool.false_eq_true, ↓reduceIte]
                          have eCl16 := sb_clear 16 sLk0
                          rw [show sLk0 16 = w0 by simp [sLk0, sL2, sL1, sQ4, sbUpd]] at eCl16
                          let sT0 := sbUpd sLk0 16 []
                          have eCl14 := sb_clear 14 sT0
                          rw [show sT0 14 = b0 by
                            simp [sT0, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sbUpd]] at eCl14
                          let sT := sbUpd sT0 14 []
                          refine hStepTrueBranch sT
                            (7 * cur.length + 5 + (14 * cur.length + 20) +
                              (7 * b0.length + 10 * m + 16 + (7 * cPkt.length + 5 + (7 * w0.length + 5 +
                              (150 * cPkt.length + 200 * w0.length + 300 +
                              (2 * w0.length + 2 + (2 * b0.length + 2))))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                          · dsimp only [Bstep, Citer]
                            have : 900 * (pkt.length + 2) ≤ 900 * (pkt.length + 2) ^ (k_ep + 1) :=
                              Nat.mul_le_mul_left 900 hpow_ge
                            have : 0 ≤ Csim * 3 ^ (k_ep + 1) * (pkt.length + 2) ^ (k_ep + 1) := Nat.zero_le _
                            rw [Nat.add_mul]
                            omega
                          · intro i hi; dsimp only [sT, sT0, sLk0]
                            by_cases h2 : i = 2; · subst h2; simp [sbUpd]
                            by_cases h1 : i = 1; · subst h1; simp [sbUpd]
                            repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                            exact hsL2_lo i hi
                          · simp [sT, sT0, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h11]
                          · simp [sT, sT0, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h12]
                          · simp [sT, sT0, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd]
                          · exact sbUpd_self _ _ _
                          · simp [sT, sT0, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h15]
                          · simp [sT, sT0, sbUpd]
                          · simp [sT, sT0, sLk0, sbUpd]
                          · simp [sT, sT0, sLk0, sbUpd]
                          · simp [sT, sT0, sLk0, sbUpd]
                          · intro q sOut bd hTT
                            exact sb_weaken (sb_seq1 eCpCur (sb_seq2_1 eWr0 (sb_seq1 eBQ (sb_seq1 eCpP
                              (sb_seq1 eCpW (sb_seq2_0 eLk (sb_seq1 eCl16 (sb_seq1 eCl14 hTT))))))))
                              (by omega)
                      | some cWord =>
                          simp only [hlk] at eLk
                          have hcW_le := bmRawPacketLookup_length_le hlk
                          let sLk1 := sbUpd sLk0 19 cWord
                          have ePk := @sb_packPair 20 19 16 0 1
                            (by decide) (by decide) (by decide) (by decide) (by decide) sLk1
                            (by simp [sLk1, sLk0, sbUpd])
                          have hsLk1_0 : sLk1 0 = [] := by
                            dsimp only [sLk1, sLk0]; repeat rw [sbUpd_ne _ (by decide)]
                            exact hsL2_lo 0 (by decide)
                          have hsLk1_16 : sLk1 16 = w0 := by
                            simp [sLk1, sLk0, sL2, sL1, sQ4, sbUpd]
                          rw [show sLk1 19 = cWord from sbUpd_self _ _ _, hsLk1_16, hsLk1_0,
                            List.append_nil] at ePk
                          let pktEP := pairProof cWord w0
                          let sP1 := sbUpd sLk1 0 pktEP
                          have eCl19 := sb_clear 19 sP1
                          rw [show sP1 19 = cWord by simp [sP1, sLk1, sbUpd]] at eCl19
                          let sP2 := sbUpd sP1 19 []
                          have eCl16 := sb_clear 16 sP2
                          rw [show sP2 16 = w0 by simp [sP2, sP1, hsLk1_16, sbUpd]] at eCl16
                          let sP3 := sbUpd sP2 16 []
                          have hsP3_lo : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 10 → sP3 i = [] := by
                            intro i h1i h10
                            dsimp only [sP3, sP2, sP1, sLk1, sLk0]
                            by_cases h2 : i = 2; · subst h2; simp [sbUpd]
                            by_cases h1 : i = 1; · subst h1; simp [sbUpd]
                            have h0i : i ≠ 0 := by intro h; subst h; omega
                            rw [sbUpd_ne _ (by intro h; subst h; omega),
                              sbUpd_ne _ (by intro h; subst h; omega),
                              sbUpd_ne _ h0i, sbUpd_ne _ (by intro h; subst h; omega),
                              sbUpd_ne _ h2, sbUpd_ne _ h1,
                              sbUpd_ne _ (by intro h; subst h; omega),
                              sbUpd_ne _ (by intro h; subst h; omega),
                              sbUpd_ne _ (by intro h; subst h; omega)]
                            exact hsL2_lo i h10
                          have eSim := @sb_cleanSim p_ep c_ep k_ep 9 false pktEP sP3
                            (by simp [sP3, sP2, sP1, sbUpd]) hsP3_lo
                          dsimp only at eSim
                          have hevEP : bmEvaluate p_ep pktEP (c_ep * (pktEP.length + 2) ^ k_ep) =
                              some (evalPurePacket pktEP) := hp_ep pktEP
                          rw [hevEP] at eSim
                          have hbeq : ((some (evalPurePacket pktEP) == some true) ^^ false) =
                              evalPurePacket pktEP := by cases evalPurePacket pktEP <;> rfl
                          rw [hbeq] at eSim
                          let sSim := fun i : Fin 20 => if i.val ≤ 10 then [] else sP3 i
                          have hpktEP_le : pktEP.length + 2 ≤ 3 * (pkt.length + 2) := by
                            have : pktEP.length = 2 * cWord.length + w0.length + 1 := by
                              simp [pktEP, pairProof, SATCertificate.unary_length]; omega
                            omega
                          have hsim_bd : cleanSimConst p_ep c_ep k_ep * (pktEP.length + 2) ^ (k_ep + 1) ≤
                              Csim * 3 ^ (k_ep + 1) * (pkt.length + 2) ^ (k_ep + 1) := by
                            have hp := Nat.pow_le_pow_left hpktEP_le (k_ep + 1)
                            rw [Nat.mul_pow] at hp
                            have := Nat.mul_le_mul_left Csim hp
                            rw [← Nat.mul_assoc] at this; exact this
                          have eSim' := sb_weaken eSim hsim_bd
                          have hrawEq : bmRawPacketEval cPkt (SATCertificate.unary m ++ b0) =
                              evalPurePacket pktEP := by
                            dsimp only [bmRawPacketEval]
                            rw [show (SATCertificate.unary m ++ b0).length = w0.length from rfl, hlk]
                            rfl
                          rw [hrawEq]
                          cases hevB : evalPurePacket pktEP with
                          | false =>
                              simp only [hevB, Bool.false_eq_true, ↓reduceIte] at eSim' ⊢
                              have eCl14 := sb_clear 14 sSim
                              rw [show sSim 14 = b0 by
                                dsimp only [sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1,
                                  sQ4, sQ3, sQ2, sQ1, sC, sbUpd]] at eCl14
                              let sT := sbUpd sSim 14 []
                              refine hStepTrueBranch sT
                                (7 * cur.length + 5 + (14 * cur.length + 20) +
                                  (7 * b0.length + 10 * m + 16 + (7 * cPkt.length + 5 + (7 * w0.length + 5 +
                                  (150 * cPkt.length + 200 * w0.length + 300 +
                                  (14 * cWord.length + 7 * w0.length + 20 +
                                  (2 * cWord.length + 2 + (2 * w0.length + 2 +
                                  (Csim * 3 ^ (k_ep + 1) * (pkt.length + 2) ^ (k_ep + 1) +
                                  (2 * b0.length + 2)))))))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                              · dsimp only [Bstep, Citer]
                                have : 900 * (pkt.length + 2) ≤ 900 * (pkt.length + 2) ^ (k_ep + 1) :=
                                  Nat.mul_le_mul_left 900 hpow_ge
                                rw [Nat.add_mul]; omega
                              · intro i hi; dsimp only [sT, sSim]
                                rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                                simp [hi]
                              · dsimp only [sT, sSim]
                                simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                  sC, sB, sA, sbUpd, h11]
                              · dsimp only [sT, sSim]
                                simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                  sC, sB, sA, sbUpd, h12]
                              · dsimp only [sT, sSim]
                                simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                  sC, sB, sA, sbUpd]
                              · exact sbUpd_self _ _ _
                              · dsimp only [sT, sSim]
                                simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                  sC, sB, sA, sbUpd, h15]
                              · dsimp only [sT, sSim]; simp [sP3, sbUpd]
                              · dsimp only [sT, sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sbUpd]
                              · dsimp only [sT, sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sbUpd]
                              · dsimp only [sT, sSim]; simp [sP3, sP2, sbUpd]
                              · intro q sOut bd hTT
                                exact sb_weaken (sb_seq1 eCpCur (sb_seq2_1 eWr0 (sb_seq1 eBQ (sb_seq1 eCpP
                                  (sb_seq1 eCpW (sb_seq2_1 eLk (sb_seq1 ePk (sb_seq1 eCl19
                                    (sb_seq1 eCl16 (sb_seq2_0 eSim' (sb_seq1 eCl14 hTT)))))))))))
                                  (by omega)
                          | true =>
                              simp only [hevB, ↓reduceIte] at eSim' ⊢
                              have eCl12 := sb_clear 12 sSim
                              rw [show sSim 12 = cur by
                                dsimp only [sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1,
                                  sQ4, sQ3, sQ2, sQ1, sC, sB, sA, sbUpd, h12]] at eCl12
                              let sF1 := sbUpd sSim 12 []
                              have eR1 := sb_revInto (by decide : (14 : Fin 20) ≠ 16) sF1
                              rw [show sF1 14 = b0 by
                                dsimp only [sF1, sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1,
                                  sQ4, sQ3, sQ2, sQ1, sC, sbUpd],
                                show sF1 16 = [] by dsimp only [sF1, sSim]; simp [sP3, sbUpd],
                                List.append_nil] at eR1
                              let sF2 := sbUpd (sbUpd sF1 14 []) 16 b0.reverse
                              have eR2 := sb_revInto (by decide : (16 : Fin 20) ≠ 12) sF2
                              rw [show sF2 16 = b0.reverse from sbUpd_self _ _ _,
                                show sF2 12 = [] by simp [sF2, sF1, sbUpd],
                                List.reverse_reverse, List.length_reverse, List.append_nil] at eR2
                              let sF3 := sbUpd (sbUpd sF2 16 []) 12 b0
                              have eOne : SB oneIter sA 1 sF3 (Bstep - 1) := by
                                refine sb_weaken (sb_seq1 eCpCur (sb_seq2_1 eWr0 (sb_seq1 eBQ
                                  (sb_seq1 eCpP (sb_seq1 eCpW (sb_seq2_1 eLk (sb_seq1 ePk
                                    (sb_seq1 eCl19 (sb_seq1 eCl16 (sb_seq2_1 eSim'
                                      (sb_seq1 eCl12 (sb_seq1 eR1 (sb_seq1 eR2
                                        (sb_ret (1 : Fin 2) sF3)))))))))))))) ?_
                                dsimp only [Bstep, Citer]
                                have : 900 * (pkt.length + 2) ≤ 900 * (pkt.length + 2) ^ (k_ep + 1) :=
                                  Nat.mul_le_mul_left 900 hpow_ge
                                rw [Nat.add_mul]; omega
                              have hrec := ih b0 sF3 (by omega) (le_trans hb0_le hcur)
                                (fun i hi => by
                                  dsimp only [sF3, sF2, sF1, sSim]
                                  repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                                  simp [hi])
                                (by dsimp only [sF3, sF2, sF1, sSim]
                                    simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                      sC, sB, sA, sbUpd, h11])
                                (sbUpd_self _ _ _)
                                (by dsimp only [sF3, sF2, sF1, sSim]
                                    simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                      sC, sB, sA, sbUpd])
                                (by simp [sF3, sF2, sbUpd])
                                (by dsimp only [sF3, sF2, sF1, sSim]
                                    simp [sP3, sP2, sP1, sLk1, sLk0, sL2, sL1, sQ4, sQ3, sQ2, sQ1,
                                      sC, sB, sA, sbUpd, h15])
                                (by simp [sF3, sbUpd])
                                (by dsimp only [sF3, sF2, sF1, sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sbUpd])
                                (by dsimp only [sF3, sF2, sF1, sSim]; simp [sP3, sP2, sP1, sLk1, sLk0, sbUpd])
                                (by dsimp only [sF3, sF2, sF1, sSim]; simp [sP3, sP2, sbUpd])
                              cases hst : bmSelfReduceStep cPkt m b0 with
                              | none =>
                                  simp only [hst] at hrec ⊢
                                  obtain ⟨sEnd, eRec, h15E⟩ := hrec
                                  refine ⟨sEnd, sb_weaken (sb_loop_step (sb_ifPop_true h13' eOne) eRec)
                                    ?_, h15E⟩
                                  rw [Nat.add_mul, Nat.one_mul]; omega
                              | some curEnd =>
                                  simp only [hst] at hrec ⊢
                                  obtain ⟨sEnd, eRec, h12E, hlE, h15E, h16E, h17E, h18E⟩ := hrec
                                  refine ⟨sEnd, sb_weaken (sb_loop_step (sb_ifPop_true h13' eOne) eRec)
                                    ?_, h12E, le_trans hlE hb0_le, h15E, h16E, h17E, h18E⟩
                                  rw [Nat.add_mul, Nat.one_mul]; omega
            dsimp only
            simp only [bmSelfReduceLoop_eq_step]
            have hL := hLoop n body s2 le_rfl le_rfl
              (fun i hi => by
                dsimp only [s2, s1]
                by_cases h0i : i = 0
                · subst h0i; simp [sbUpd]
                · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hst0 i (fun h => h0i (Fin.ext h)))
              (by simp [s2, s1, sbUpd]) (by simp [s2, sbUpd]) (sbUpd_self _ _ _)
              (by simp [s2, s1, sbUpd, hst0 14 (by decide)])
              (by simp [s2, s1, sbUpd, hst0 15 (by decide)])
              (by simp [s2, s1, sbUpd, hst0 16 (by decide)])
              (by simp [s2, s1, sbUpd, hst0 17 (by decide)])
              (by simp [s2, s1, sbUpd, hst0 18 (by decide)])
              (by simp [s2, s1, sbUpd, hst0 19 (by decide)])
            have hnB : (n + 1) * Bstep ≤ Citer * (pkt.length + 2) ^ (k_ep + 2) := by
              calc (n + 1) * Bstep ≤ (pkt.length + 2) * Bstep := Nat.mul_le_mul_right _ (by omega)
                _ = Citer * ((pkt.length + 2) * (pkt.length + 2) ^ (k_ep + 1)) := by
                    dsimp only [Bstep]; ring
                _ = Citer * (pkt.length + 2) ^ (k_ep + 2) := by rw [hpow_step]
            have h200 : 200 * (pkt.length + 2) ≤ 200 * (pkt.length + 2) ^ (k_ep + 2) :=
              Nat.mul_le_mul_left 200 (le_trans hpow_ge (Nat.pow_le_pow_right (by omega) (by omega)))
            have hCtot_eq : Ctot * (pkt.length + 2) ^ (k_ep + 2) =
                Citer * (pkt.length + 2) ^ (k_ep + 2) + 200 * (pkt.length + 2) ^ (k_ep + 2) := by
              dsimp only [Ctot]; rw [Nat.add_mul]
            cases hst : bmSelfReduceStep cPkt n body with
            | none =>
                simp only [hst, Bool.false_eq_true, ↓reduceIte] at hL ⊢
                obtain ⟨sEnd, eL, h15E⟩ := hL
                refine ⟨_, sb_weaken (sb_seq2_0 eUnp (sb_seq2_0 ep
                  (sb_seq1 eL (sb_ifPop_true h15E (sb_ret (0 : Fin 2) _))))) ?_⟩
                rw [Nat.add_mul, Nat.one_mul] at hnB; omega
            | some curEnd =>
                simp only [hst] at hL ⊢
                obtain ⟨sEnd, eL, h12E, hlE, h15E, h16E, h17E, h18E⟩ := hL
                have eEv := @sb_evalFormula0 20 12 16 17 18
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  sEnd h16E h17E h18E
                rw [h12E] at eEv
                refine ⟨_, sb_weaken (sb_seq2_0 eUnp (sb_seq2_0 ep
                  (sb_seq1 eL (sb_ifPop_empty h15E eEv)))) ?_⟩
                have : n * Bstep ≤ Citer * (pkt.length + 2) ^ (k_ep + 2) := by
                  rw [Nat.add_mul, Nat.one_mul] at hnB; omega
                omega
  rcases hp with ⟨p, ct, kt, hp⟩
  exact ⟨p, ct, kt, hp⟩

/-! ### Pairwise Packet Certification (`bmCheckPacketPair`, `bmCheckPacketPair_inBM_P`) -/

/-- Pointwise clocked self-reduction soundness check on `(pkt, f_raw, z_wit)`: whenever
`bmEvalRawFormula f_raw z_wit = true`, the circuit packet `pkt` must satisfy
`bmSelfReduceEval pkt f_raw = true`. -/
def bmCheckPacketPair (pkt f_raw z_wit : Word) : Bool :=
  !bmEvalRawFormula f_raw z_wit || bmSelfReduceEval pkt f_raw

/-- Executable `Π₁` certification of raw circuit packet `pkt` across all words of length `≤ M`. -/
def bmCheckPacketCertifiedBool (M : Nat) (pkt : Word) : Bool :=
  (ConstructiveKarpLipton.wordsUpTo M).all fun f_raw =>
    (ConstructiveKarpLipton.wordsUpTo M).all fun z_wit =>
      bmCheckPacketPair pkt f_raw z_wit

/-- Exact universal characterization of `bmCheckPacketCertifiedBool M pkt = true`. -/
theorem bmCheckPacketCertifiedBool_eq_true_iff (M : Nat) (pkt : Word) :
    bmCheckPacketCertifiedBool M pkt = true ↔
      ∀ (f_raw z_wit : Word), f_raw.length ≤ M → z_wit.length ≤ M →
        bmCheckPacketPair pkt f_raw z_wit = true := by
  simp only [bmCheckPacketCertifiedBool, List.all_eq_true, ConstructiveKarpLipton.mem_wordsUpTo_iff]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

/-- **Certified Packet Soundness & Completeness:** Any raw packet `pkt` certified up to `M`
decides exact satisfiability of every formula `ψ` with `|encodeFormula ψ| ≤ M` via
`bmSelfReduceEval pkt`. -/
theorem bmCheckPacketCertified_satisfiable_iff {M : Nat} {pkt : Word}
    (hcert : ∀ (f_raw z_wit : Word), f_raw.length ≤ M → z_wit.length ≤ M →
      bmCheckPacketPair pkt f_raw z_wit = true)
    {v : Nat} (ψ : FiniteSearch.Formula v)
    (hlen : (SATCertificate.encodeFormula ψ).length ≤ M) :
    bmSelfReduceEval pkt (SATCertificate.encodeFormula ψ) = true ↔
      FiniteSearch.Satisfiable ψ := by
  constructor
  · exact bmSelfReduceEval_sound pkt ψ
  · rintro ⟨σ, hσ⟩
    have hv_le : v ≤ M := by
      simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length] at hlen
      omega
    let z_wit : Word := (List.range v).map fun i => if h : i < v then σ ⟨i, h⟩ else false
    have hz_len : z_wit.length ≤ M := by simp only [z_wit, List.length_map, List.length_range]; exact hv_le
    have hz_eq : ConstructiveKarpLipton.wordAssignment z_wit = σ := by
      funext ⟨i, hi⟩
      have hi_z : i < z_wit.length := by simp only [z_wit, List.length_map, List.length_range]; exact hi
      simp only [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup,
        List.getElem?_eq_getElem hi_z, Option.getD_some, z_wit, List.getElem_map,
        List.getElem_range, hi, ↓reduceDIte]
    have hchk := hcert (SATCertificate.encodeFormula ψ) z_wit hlen hz_len
    simp only [bmCheckPacketPair, bmEvalRawFormula_encodeFormula, hz_eq, hσ,
      Bool.not_true, Bool.false_or] at hchk
    exact hchk

/-- **Completeness of Honest Circuit Packets:** Any `encodeCircuitPacket Cs` solving `satWord`
on all slices `0 .. M` passes `bmCheckPacketPair` on every `(f_raw, z_wit)` of length `≤ M`. -/
theorem encodeCircuitPacket_bmCertified {M : Nat} {Cs : List OracleCircuit.Circuit}
    (hlen : Cs.length = M + 1)
    (hCs : ∀ (r : Nat) (hr : r < Cs.length),
      ConstructiveKarpLipton.ComputesSlice Cs[r] SATCertificate.satWord r) :
    ∀ (f_raw z_wit : Word), f_raw.length ≤ M → z_wit.length ≤ M →
      bmCheckPacketPair (ConstructiveKarpLipton.encodeCircuitPacket Cs) f_raw z_wit = true := by
  intro f_raw z_wit hf_le _
  dsimp only [bmCheckPacketPair]
  cases hev : bmEvalRawFormula f_raw z_wit with
  | false => rfl
  | true =>
      simp only [Bool.not_true, Bool.false_or]
      obtain ⟨n, ψ, rfl, hsat⟩ := bmEvalRawFormula_eq_true_imp_exists hev
      refine bmSelfReduceEval_complete Cs ψ (fun l hl => ?_) ⟨_, hsat⟩
      have hl_lt : l < Cs.length := by omega
      exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, hCs l hl_lt⟩

/-- Single-word packet encoding `bmTuple3 pkt f_raw z_wit` for `bmCheckPacketPair`. -/
def bmCheckPacketPairPacket (w : Word) : Bool :=
  match unpackPairProof w with
  | none => false
  | some (pkt, fz) =>
      match unpackPairProof fz with
      | none => false
      | some (f_raw, z_wit) => bmCheckPacketPair pkt f_raw z_wit

private def sbCheckPacketPair (p1 : Program) (c1 k1 : Nat) (p2 : Program) (c2 k2 : Nat) :
    StackBlock 16 2 :=
  sbSeq2 (sbUnpackPair 16 0 11 12 15)
    (sbSeq2 (sbUnpackPair 16 12 13 14 15)
      (sbSeq1 (sbPackPair 16 13 14 0 15)
        (sbSeq2 (sbCleanSim p1 c1 k1 5 false)
          (sbRet 1)
          (sbSeq1 (sbPackPair 16 11 13 0 15)
            (sbCleanSim p2 c2 k2 5 false))))
      (sbRet 0))
    (sbRet 0)

/-- Clocked uniform decidability of `bmCheckPacketPairPacket` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem bmCheckPacketPair_inBM_P : InBM_P bmCheckPacketPairPacket := by
  obtain ⟨p1, c1, k1, hp1⟩ := bmEvalRawFormula_inBM_P
  obtain ⟨p2, c2, k2, hp2⟩ := bmSelfReduceEval_inBM_P
  let K := max k1 k2 + 1
  let C := cleanSimConst p1 c1 k1 * 2 ^ K + cleanSimConst p2 c2 k2 * 2 ^ K + 100
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ w : Word, bmEvaluate p w (ct * (w.length + 2) ^ kt) = some (bmCheckPacketPairPacket w) := by
    refine sb_poly (by omega : 0 < 16) (sbCheckPacketPair p1 c1 k1 p2 c2 k2)
      bmCheckPacketPairPacket C K fun w => ?_
    let st0 : SBState 16 := fun i => if i.val = 0 then w else []
    have hst0 : ∀ i : Fin 16, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    have hK_ge1 : 1 ≤ K := by dsimp only [K]; omega
    have hpow1 : w.length + 2 ≤ (w.length + 2) ^ K := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ w.length + 2) hK_ge1
      rwa [Nat.pow_one] at this
    cases hu1 : unpackPairProof w with
    | none =>
        simp only [bmCheckPacketPairPacket, hu1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 16 0 11 12 15
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          w st0 rfl (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 15 (by decide)) hu1
        refine ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) ?_⟩
        have : 100 * (w.length + 2) ^ K ≤ C * (w.length + 2) ^ K :=
          Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
        omega
    | some pfz =>
        rcases pfz with ⟨pkt, fz⟩
        have hw_eq : w = pairProof pkt fz := unpackPairProof_sound hu1
        have hw_len : w.length = 2 * pkt.length + fz.length + 1 := by
          rw [hw_eq]; simp [pairProof, SATCertificate.unary_length]; omega
        have e1 := @sb_unpackPair_some 16 0 11 12 15
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pkt fz st0 hw_eq (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 15 (by decide))
        rw [← hw_eq] at e1
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 pkt) 12 fz
        cases hu2 : unpackPairProof fz with
        | none =>
            simp only [bmCheckPacketPairPacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 16 12 13 14 15
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              fz s1 (by simp [s1]) (by simp [s1, sbUpd, hst0 13 (by decide)])
              (by simp [s1, sbUpd, hst0 14 (by decide)]) (by simp [s1, sbUpd, hst0 15 (by decide)]) hu2
            refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) ?_⟩
            have : 100 * (w.length + 2) ^ K ≤ C * (w.length + 2) ^ K :=
              Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
            omega
        | some fw =>
            rcases fw with ⟨f_raw, z_wit⟩
            have hfz_eq : fz = pairProof f_raw z_wit := unpackPairProof_sound hu2
            have hfz_len : fz.length = 2 * f_raw.length + z_wit.length + 1 := by
              rw [hfz_eq]; simp [pairProof, SATCertificate.unary_length]; omega
            simp only [bmCheckPacketPairPacket, hu1, hu2, bmCheckPacketPair]
            have e2 := @sb_unpackPair_some 16 12 13 14 15
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              f_raw z_wit s1 (by simp [s1, hfz_eq]) (by simp [s1, sbUpd, hst0 13 (by decide)])
              (by simp [s1, sbUpd, hst0 14 (by decide)]) (by simp [s1, sbUpd, hst0 15 (by decide)])
            rw [← hfz_eq] at e2
            let s2 := sbUpd (sbUpd (sbUpd s1 12 []) 13 f_raw) 14 z_wit
            have ePk1 := @sb_packPair 16 13 14 0 15 (by decide) (by decide) (by decide)
              (by decide) (by decide) s2 (by simp [s2, s1, sbUpd, hst0 15 (by decide)])
            rw [show s2 13 = f_raw by simp [s2, sbUpd], show s2 14 = z_wit from sbUpd_self _ _ _,
              show s2 0 = [] by simp [s2, s1, sbUpd], List.append_nil] at ePk1
            let s3 := sbUpd s2 0 (pairProof f_raw z_wit)
            have eSim1 := @sb_cleanSim p1 c1 k1 5 false (pairProof f_raw z_wit) s3
              (sbUpd_self _ _ _) (fun i h1i h10 => by
                dsimp only [s3, s2, s1]
                have h0i : i ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [sbUpd_ne _ h0i]
                repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                exact hst0 i (fun h => h0i (Fin.ext h)))
            dsimp only at eSim1
            rw [hp1 (pairProof f_raw z_wit)] at eSim1
            have hb1 : bmEvalRawFormulaPacket (pairProof f_raw z_wit) = bmEvalRawFormula f_raw z_wit := by
              simp [bmEvalRawFormulaPacket, OptimalProofSystems.unpackPairProof_pairProof]
            rw [hb1] at eSim1
            have hxor1 : ((some (bmEvalRawFormula f_raw z_wit) == some true) ^^ false) =
                bmEvalRawFormula f_raw z_wit := by cases bmEvalRawFormula f_raw z_wit <;> rfl
            rw [hxor1] at eSim1
            have hlen1 : (pairProof f_raw z_wit).length + 2 ≤ 2 * (w.length + 2) := by
              rw [← hfz_eq]; omega
            have hbd1 : cleanSimConst p1 c1 k1 * ((pairProof f_raw z_wit).length + 2) ^ (k1 + 1) ≤
                cleanSimConst p1 c1 k1 * 2 ^ K * (w.length + 2) ^ K := by
              have h1 := Nat.pow_le_pow_left hlen1 (k1 + 1)
              have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2 * (w.length + 2))
                (show k1 + 1 ≤ K by dsimp only [K]; omega)
              have h3 := le_trans h1 h2
              rw [Nat.mul_pow] at h3
              have := Nat.mul_le_mul_left (cleanSimConst p1 c1 k1) h3
              rwa [← Nat.mul_assoc] at this
            cases hev1 : bmEvalRawFormula f_raw z_wit with
            | false =>
                simp only [hev1, Bool.false_eq_true, Bool.not_false, Bool.true_or, ↓reduceIte] at eSim1 ⊢
                refine ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ePk1
                  (sb_seq2_0 eSim1 (sb_ret (1 : Fin 2) _))))) ?_⟩
                have hCeq : C * (w.length + 2) ^ K =
                    cleanSimConst p1 c1 k1 * 2 ^ K * (w.length + 2) ^ K +
                    cleanSimConst p2 c2 k2 * 2 ^ K * (w.length + 2) ^ K +
                    100 * (w.length + 2) ^ K := by dsimp only [C]; ring
                omega
            | true =>
                simp only [hev1, Bool.not_true, Bool.false_or, ↓reduceIte] at eSim1 ⊢
                let s4 := fun i : Fin 16 => if i.val ≤ 10 then [] else s3 i
                have ePk2 := @sb_packPair 16 11 13 0 15 (by decide) (by decide) (by decide)
                  (by decide) (by decide) s4
                  (by dsimp only [s4]; simp [s3, s2, s1, sbUpd, hst0 15 (by decide)])
                rw [show s4 11 = pkt by dsimp only [s4]; simp [s3, s2, s1, sbUpd],
                  show s4 13 = f_raw by dsimp only [s4]; simp [s3, s2, sbUpd],
                  show s4 0 = [] by dsimp only [s4]; simp, List.append_nil] at ePk2
                let s5 := sbUpd s4 0 (pairProof pkt f_raw)
                have eSim2 := @sb_cleanSim p2 c2 k2 5 false (pairProof pkt f_raw) s5
                  (sbUpd_self _ _ _) (fun i h1i h10 => by
                    dsimp only [s5, s4]
                    rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                    simp [h10])
                dsimp only at eSim2
                rw [hp2 (pairProof pkt f_raw)] at eSim2
                have hb2 : bmSelfReduceEvalPacket (pairProof pkt f_raw) = bmSelfReduceEval pkt f_raw := by
                  simp [bmSelfReduceEvalPacket, OptimalProofSystems.unpackPairProof_pairProof]
                rw [hb2] at eSim2
                have hxor2 : ((some (bmSelfReduceEval pkt f_raw) == some true) ^^ false) =
                    bmSelfReduceEval pkt f_raw := by cases bmSelfReduceEval pkt f_raw <;> rfl
                rw [hxor2] at eSim2
                have hlen2 : (pairProof pkt f_raw).length + 2 ≤ 2 * (w.length + 2) := by
                  have : (pairProof pkt f_raw).length = 2 * pkt.length + f_raw.length + 1 := by
                    simp [pairProof, SATCertificate.unary_length]; omega
                  omega
                have hbd2 : cleanSimConst p2 c2 k2 * ((pairProof pkt f_raw).length + 2) ^ (k2 + 1) ≤
                    cleanSimConst p2 c2 k2 * 2 ^ K * (w.length + 2) ^ K := by
                  have h1 := Nat.pow_le_pow_left hlen2 (k2 + 1)
                  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2 * (w.length + 2))
                    (show k2 + 1 ≤ K by dsimp only [K]; omega)
                  have h3 := le_trans h1 h2
                  rw [Nat.mul_pow] at h3
                  have := Nat.mul_le_mul_left (cleanSimConst p2 c2 k2) h3
                  rwa [← Nat.mul_assoc] at this
                refine ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ePk1
                  (sb_seq2_1 eSim1 (sb_seq1 ePk2 eSim2))))) ?_⟩
                have hCeq : C * (w.length + 2) ^ K =
                    cleanSimConst p1 c1 k1 * 2 ^ K * (w.length + 2) ^ K +
                    cleanSimConst p2 c2 k2 * 2 ^ K * (w.length + 2) ^ K +
                    100 * (w.length + 2) ^ K := by dsimp only [C]; ring
                omega
  rcases hp with ⟨p, ct, kt, hp⟩
  exact ⟨p, ct, kt, hp⟩

/-! ## Section 2: Unconditional Choice-Free Clocked `Σ₃^p` Kannan Lower Bound -/

/-- Non-destructive prefix extractor `StackBlock`: given `st rSrc = x`, `st rN = u` (length `m`),
`st rDst = []`, and `st rScr = []`, writes `x.take m` into `rDst`, preserves `rSrc = x`,
and clears `rN` and `rScr` to `[]` in linear steps. -/
def sbTakePrefix (k : Nat) (rSrc rN rDst rScr : Fin k) : StackBlock k 1 :=
  let popPhase : StackBlock k 1 :=
    .loop (sbIfPop rN (sbRet 0)
      (sbIfPop rSrc (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1)) (sbSeq1 (.push rScr true) (sbRet 1)))
      (sbIfPop rSrc (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1)) (sbSeq1 (.push rScr true) (sbRet 1))))
  let restorePhase : StackBlock k 1 :=
    .loop (sbIfPop rScr (sbRet 0)
      (sbSeq1 (.push rSrc false) (sbSeq1 (.push rDst false) (sbRet 1)))
      (sbSeq1 (.push rSrc true) (sbSeq1 (.push rDst true) (sbRet 1))))
  sbSeq1 popPhase (sbSeq1 restorePhase (sbClear k rN))

/-- Linear-time specification for `sbTakePrefix`. -/
theorem sb_takePrefix {k : Nat} {rSrc rN rDst rScr : Fin k}
    (h12 : rSrc ≠ rN) (h13 : rSrc ≠ rDst) (h14 : rSrc ≠ rScr)
    (h23 : rN ≠ rDst) (h24 : rN ≠ rScr) (h34 : rDst ≠ rScr)
    (st : SBState k) (hdst : st rDst = []) (hscr : st rScr = []) :
    SB (sbTakePrefix k rSrc rN rDst rScr) st 0
      (sbUpd (sbUpd (sbUpd st rN []) rDst ((st rSrc).take (st rN).length)) rScr [])
      (8 * (st rSrc).length + 6 * (st rN).length + 12) := by
  let popPhase : StackBlock k 1 :=
    .loop (sbIfPop rN (sbRet 0)
      (sbIfPop rSrc (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1)) (sbSeq1 (.push rScr true) (sbRet 1)))
      (sbIfPop rSrc (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1)) (sbSeq1 (.push rScr true) (sbRet 1))))
  let restorePhase : StackBlock k 1 :=
    .loop (sbIfPop rScr (sbRet 0)
      (sbSeq1 (.push rSrc false) (sbSeq1 (.push rDst false) (sbRet 1)))
      (sbSeq1 (.push rSrc true) (sbSeq1 (.push rDst true) (sbRet 1))))
  have hPop : ∀ (u x acc : Word) (s : SBState k),
      s rN = u → s rSrc = x → s rScr = acc →
      ∃ u', u'.length ≤ u.length ∧
        SB popPhase s 0 (sbUpd (sbUpd (sbUpd s rN u') rSrc (x.drop u.length)) rScr
          ((x.take u.length).reverse ++ acc)) (4 * u.length + 3) := by
    intro u; induction u with
    | nil =>
        intro x acc s hu hx ha
        refine ⟨[], le_rfl, ?_⟩
        have heq : sbUpd (sbUpd (sbUpd s rN []) rSrc x) rScr acc = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rScr; · subst h1; simp [ha]
          by_cases h2 : r = rSrc; · subst h2; simp [h1, hx]
          by_cases h3 : r = rN; · subst h3; simp [h1, h2, hu]
          simp [h1, h2, h3]
        simp only [List.length_nil, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) s))) (by omega)
    | cons bit utl ih =>
        intro x acc s hu hx ha
        let s1 := sbUpd s rN utl
        have hs1x : s1 rSrc = x := by dsimp only [s1]; rw [sbUpd_ne _ h12, hx]
        have hs1a : s1 rScr = acc := by dsimp only [s1]; rw [sbUpd_ne _ h24.symm, ha]
        cases x with
        | nil =>
            refine ⟨utl, by simp, ?_⟩
            have heq : sbUpd (sbUpd (sbUpd s rN utl) rSrc []) rScr acc = s1 := by
              funext r; dsimp only [s1, sbUpd]
              by_cases h1 : r = rScr; · subst h1; simp [h24.symm, ha]
              by_cases h2 : r = rSrc; · subst h2; simp [h1, h12, hx]
              by_cases h3 : r = rN; · subst h3; simp [h1, h2]
              simp [h1, h2, h3]
            simp only [List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append, heq]
            cases bit
            · exact sb_weaken (sb_loop_exit (sb_ifPop_false hu (sb_ifPop_empty hs1x (sb_ret (0 : Fin 2) s1))))
                (by simp)
            · exact sb_weaken (sb_loop_exit (sb_ifPop_true hu (sb_ifPop_empty hs1x (sb_ret (0 : Fin 2) s1))))
                (by simp)
        | cons bx xtl =>
            let s2 := sbUpd s1 rSrc xtl
            let s3 := sbUpd s2 rScr (bx :: acc)
            have hstep : SB (sbIfPop rN (sbRet (0 : Fin 2))
                (sbIfPop rSrc (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1))
                  (sbSeq1 (.push rScr true) (sbRet 1)))
                (sbIfPop rSrc (sbRet 0) (sbSeq1 (.push rScr false) (sbRet 1))
                  (sbSeq1 (.push rScr true) (sbRet 1)))) s 1 s3 4 := by
              have ep := sb_push rScr bx s2
              rw [show s2 rScr = acc by dsimp only [s2]; rw [sbUpd_ne _ h14.symm, hs1a]] at ep
              cases bit <;> cases bx
              · exact sb_ifPop_false hu (sb_ifPop_false hs1x (sb_seq1 ep (sb_ret (1 : Fin 2) s3)))
              · exact sb_ifPop_false hu (sb_ifPop_true hs1x (sb_seq1 ep (sb_ret (1 : Fin 2) s3)))
              · exact sb_ifPop_true hu (sb_ifPop_false hs1x (sb_seq1 ep (sb_ret (1 : Fin 2) s3)))
              · exact sb_ifPop_true hu (sb_ifPop_true hs1x (sb_seq1 ep (sb_ret (1 : Fin 2) s3)))
            obtain ⟨u', hu', hrec⟩ := ih xtl (bx :: acc) s3
              (by dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h24, sbUpd_ne _ h12.symm, sbUpd_self])
              (by dsimp only [s3, s2]; rw [sbUpd_ne _ h14, sbUpd_self])
              (sbUpd_self _ _ _)
            refine ⟨u', by simp; omega, ?_⟩
            have heq : sbUpd (sbUpd (sbUpd s3 rN u') rSrc (xtl.drop utl.length)) rScr
                  ((xtl.take utl.length).reverse ++ (bx :: acc)) =
                sbUpd (sbUpd (sbUpd s rN u') rSrc ((bx :: xtl).drop (bit :: utl).length)) rScr
                  (((bx :: xtl).take (bit :: utl).length).reverse ++ acc) := by
              funext r; dsimp only [s3, s2, s1, sbUpd]
              by_cases h1 : r = rScr; · subst h1; simp [List.reverse_cons, List.append_assoc]
              by_cases h2 : r = rSrc; · subst h2; simp [h1]
              by_cases h3 : r = rN; · subst h3; simp [h1, h2]
              simp [h1, h2, h3]
            rw [heq] at hrec
            exact sb_weaken (sb_loop_step hstep hrec) (by simp; omega)
  have hRes : ∀ (w rx rd : Word) (s : SBState k),
      s rScr = w → s rSrc = rx → s rDst = rd →
      SB restorePhase s 0
        (sbUpd (sbUpd (sbUpd s rScr []) rSrc (w.reverse ++ rx)) rDst (w.reverse ++ rd))
        (4 * w.length + 2) := by
    intro w; induction w with
    | nil =>
        intro rx rd s hw hx hd
        have heq : sbUpd (sbUpd (sbUpd s rScr []) rSrc rx) rDst rd = s := by
          funext r; dsimp only [sbUpd]
          by_cases h1 : r = rDst; · subst h1; simp [hd]
          by_cases h2 : r = rSrc; · subst h2; simp [h1, hx]
          by_cases h3 : r = rScr; · subst h3; simp [h1, h2, hw]
          simp [h1, h2, h3]
        simp only [List.reverse_nil, List.nil_append, heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hw (sb_ret (0 : Fin 2) s))) (by omega)
    | cons b tl ih =>
        intro rx rd s hw hx hd
        let s1 := sbUpd s rScr tl
        let s2 := sbUpd s1 rSrc (b :: rx)
        let s3 := sbUpd s2 rDst (b :: rd)
        have hstep : SB (sbIfPop rScr (sbRet (0 : Fin 2))
            (sbSeq1 (.push rSrc false) (sbSeq1 (.push rDst false) (sbRet 1)))
            (sbSeq1 (.push rSrc true) (sbSeq1 (.push rDst true) (sbRet 1)))) s 1 s3 4 := by
          have ep1 := sb_push rSrc b s1
          rw [show s1 rSrc = rx by dsimp only [s1]; rw [sbUpd_ne _ h14, hx]] at ep1
          have ep2 := sb_push rDst b s2
          rw [show s2 rDst = rd by dsimp only [s2, s1]; rw [sbUpd_ne _ h13.symm, sbUpd_ne _ h34, hd]] at ep2
          cases b
          · exact sb_ifPop_false hw (sb_seq1 ep1 (sb_seq1 ep2 (sb_ret (1 : Fin 2) s3)))
          · exact sb_ifPop_true hw (sb_seq1 ep1 (sb_seq1 ep2 (sb_ret (1 : Fin 2) s3)))
        have hrec := ih (b :: rx) (b :: rd) s3
          (by dsimp only [s3, s2, s1]; rw [sbUpd_ne _ h34.symm, sbUpd_ne _ h14.symm, sbUpd_self])
          (by dsimp only [s3, s2]; rw [sbUpd_ne _ h13, sbUpd_self])
          (sbUpd_self _ _ _)
        have heq : sbUpd (sbUpd (sbUpd s3 rScr []) rSrc (tl.reverse ++ (b :: rx))) rDst
              (tl.reverse ++ (b :: rd)) =
            sbUpd (sbUpd (sbUpd s rScr []) rSrc ((b :: tl).reverse ++ rx)) rDst
              ((b :: tl).reverse ++ rd) := by
          funext r; dsimp only [s3, s2, s1, sbUpd]
          by_cases h1 : r = rDst; · subst h1; simp [List.reverse_cons, List.append_assoc]
          by_cases h2 : r = rSrc; · subst h2; simp [h1, List.reverse_cons, List.append_assoc]
          by_cases h3 : r = rScr; · subst h3; simp [h1, h2]
          simp [h1, h2, h3]
        rw [heq] at hrec
        exact sb_weaken (sb_loop_step hstep hrec) (by simp; omega)
  obtain ⟨u', hu', e1⟩ := hPop (st rN) (st rSrc) [] st rfl rfl hscr
  rw [List.append_nil] at e1
  let s1 := sbUpd (sbUpd (sbUpd st rN u') rSrc ((st rSrc).drop (st rN).length)) rScr
    ((st rSrc).take (st rN).length).reverse
  have e2 := hRes ((st rSrc).take (st rN).length).reverse ((st rSrc).drop (st rN).length) [] s1
    (sbUpd_self _ _ _) (by dsimp only [s1]; rw [sbUpd_ne _ h14, sbUpd_self])
    (by dsimp only [s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h13.symm, sbUpd_ne _ h23.symm, hdst])
  rw [List.reverse_reverse, List.take_append_drop, List.append_nil, List.length_reverse] at e2
  let s2 := sbUpd (sbUpd (sbUpd s1 rScr []) rSrc (st rSrc)) rDst ((st rSrc).take (st rN).length)
  have e3 := sb_clear rN s2
  rw [show s2 rN = u' by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ h23, sbUpd_ne _ h12.symm, sbUpd_ne _ h24, sbUpd_ne _ h24, sbUpd_ne _ h12.symm,
      sbUpd_self]] at e3
  have hfin : sbUpd s2 rN [] =
      sbUpd (sbUpd (sbUpd st rN []) rDst ((st rSrc).take (st rN).length)) rScr [] := by
    funext r; dsimp only [s2, s1, sbUpd]
    by_cases h1 : r = rScr; · subst h1; simp [h34.symm, h14.symm, h24.symm]
    by_cases h2 : r = rDst; · subst h2; simp [h1, h23.symm]
    by_cases h3 : r = rN; · subst h3; simp [h1, h2]
    by_cases h4 : r = rSrc; · subst h4; simp [h1, h2, h3]
    simp [h1, h2, h3, h4]
  rw [hfin] at e3
  have htk_le : ((st rSrc).take (st rN).length).length ≤ (st rSrc).length := by simp
  exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 e3)) (by omega)

/-- Canonical `bmTuple4 x T v w` packet predicate for `KannanTheorem.kannanHardLang c k` in `Σ₃^p`. -/
def kannanSigma3Packet (c k : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (x, tvw) =>
      match unpackPairProof tvw with
      | none => false
      | some (T, vw) =>
          match unpackPairProof vw with
          | none => false
          | some (v, w) =>
              let S := c * (x.length + 1) ^ k
              let m := KannanTheorem.prefixVarCount S
              decide (m ≤ x.length) && decide (T.length = 2 ^ m) &&
                ConstructiveKarpLipton.evalTable m T (x.take m) &&
                match v with
                | [] => true
                | false :: xs => !decide (xs.length ≤ S) || !KannanTheorem.computesTableBool m xs T
                | true :: T' =>
                    !(decide (T'.length = 2 ^ m) && KannanTheorem.wordLexLt T' T) ||
                      (decide (w.length ≤ S) && KannanTheorem.computesTableBool m w T')

/-- Reusable 24-register `StackBlock` computing unary `(S, m, 2^m)` in registers `(15, 16, 17)`
from `x` in register `11`, where `S = c * (|x| + 1)^k` and `m = prefixVarCount S`
(preserving `11..14` and `0..10`, clearing scratch `18..21`). -/
def sbKannanParams (c k : Nat) : StackBlock 24 1 :=
  sbSeq1 (sbPushLenOnes 24 11 18 19)
    (sbSeq1 (.push 18 true)
      (sbSeq1 (sbUnaryPowConst 24 k 18 19 20 21)
        (sbSeq1 (sbUnaryScaleConst 24 c 19 15 20)
          (sbSeq1 (sbClear 24 18)
            (sbSeq1 (sbClear 24 19)
              (sbPrefixVarCount 24 15 16 17 18 19 20 21))))))

/-- Exact specification for `sbKannanParams`: populates registers `15 := unary(S)`,
`16 := unary(m)`, `17 := unary(2^m)` while preserving all other registers. -/
theorem sb_kannanParams (c k : Nat) (st : SBState 24)
    (h15 : st 15 = []) (h16 : st 16 = []) (h17 : st 17 = [])
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) :
    let N := (st 11).length + 1
    let S := c * N ^ k
    let m := KannanTheorem.prefixVarCount S
    SB (sbKannanParams c k) st 0
      (sbUpd (sbUpd (sbUpd st 15 (List.replicate S true)) 16 (List.replicate m true))
        17 (List.replicate (2 ^ m) true))
      ((7 * (st 11).length + 7) + 1 + ((k + 1) * (N ^ k * (7 * N + 14) + 5)) +
        (c * (7 * N ^ k + 7) + 1) + (2 * N + 2) + (2 * N ^ k + 2) +
        ((S + 2) * (60 * S + 80) + 10)) := by
  intro N S m
  have ePL := @sb_pushLenOnes 24 11 18 19 (by decide) (by decide) (by decide) st h19
  rw [h18, List.append_nil] at ePL
  let s1 := sbUpd st 18 (List.replicate (st 11).length true)
  have ePush := sb_push 18 true s1
  rw [show s1 18 = List.replicate (st 11).length true from sbUpd_self _ _ _,
    ← List.replicate_succ] at ePush
  let s2 := sbUpd s1 18 (List.replicate N true)
  have ePow := @sb_unaryPowConst 24 k 18 19 20 21
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2
    (by simp [s2, s1, h19]) (by simp [s2, s1, h20]) (by simp [s2, s1, h21])
    (by simp [s2, N])
  rw [show s2 18 = List.replicate N true from sbUpd_self _ _ _, List.length_replicate] at ePow
  let s3 := sbUpd s2 19 (List.replicate (N ^ k) true)
  have eSc := @sb_unaryScaleConst 24 c 19 15 20 (by decide) (by decide) (by decide) s3
    (by simp [s3, s2, s1, h20])
  rw [show s3 19 = List.replicate (N ^ k) true from sbUpd_self _ _ _,
    show s3 15 = [] by simp [s3, s2, s1, h15], List.length_replicate, List.append_nil] at eSc
  let s4 := sbUpd s3 15 (List.replicate S true)
  have eC18 := sb_clear 18 s4
  rw [show s4 18 = List.replicate N true by simp [s4, s3, s2], List.length_replicate] at eC18
  let s5 := sbUpd s4 18 []
  have eC19 := sb_clear 19 s5
  rw [show s5 19 = List.replicate (N ^ k) true by simp [s5, s4, s3], List.length_replicate] at eC19
  let s6 := sbUpd s5 19 []
  have ePVC := @sb_prefixVarCount 24 15 16 17 18 19 20 21
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) S s6
    (by simp [s6, s5, s4]) (by simp [s6, s5, s4, s3, s2, s1, h16])
    (by simp [s6, s5, s4, s3, s2, s1, h17]) (by simp [s6, s5]) (sbUpd_self _ _ _)
    (by simp [s6, s5, s4, s3, s2, s1, h20]) (by simp [s6, s5, s4, s3, s2, s1, h21])
  dsimp only at ePVC
  have hfin : sbUpd (sbUpd s6 16 (List.replicate m true)) 17 (List.replicate (2 ^ m) true) =
      sbUpd (sbUpd (sbUpd st 15 (List.replicate S true)) 16 (List.replicate m true))
        17 (List.replicate (2 ^ m) true) := by
    funext r; dsimp only [s6, s5, s4, s3, s2, s1, sbUpd]
    by_cases h17r : r = 17; · subst h17r; simp
    by_cases h16r : r = 16; · subst h16r; simp [h17r]
    by_cases h15r : r = 15; · subst h15r; simp [h17r, h16r]
    by_cases h19r : r = 19; · subst h19r; simp [h17r, h16r, h15r, h19]
    by_cases h18r : r = 18; · subst h18r; simp [h17r, h16r, h15r, h19r, h18]
    simp [h17r, h16r, h15r, h19r, h18r]
  rw [hfin] at ePVC
  exact sb_weaken (sb_seq1 ePL (sb_seq1 ePush (sb_seq1 ePow (sb_seq1 eSc
    (sb_seq1 eC18 (sb_seq1 eC19 ePVC)))))) (by omega)

/-- Reusable 24-register `StackBlock` invoking a clocked `computesTableBoolPacket` program `p_ct`
on `(m, st rC, st rTab)` (with `16 = replicate m true`, `11 ≤ rC, rTab ≤ 14`, `0..10 = 18..21 = []`),
exiting `1` iff `xor (computesTableBool m (st rC) (st rTab)) flip` and preserving all registers. -/
def sbKannanComputesTable (p_ct : Program) (c_ct k_ct : Nat) (rC rTab : Fin 24) (flip : Bool) :
    StackBlock 24 2 :=
  sbSeq1 (sbPackPair 24 rC rTab 20 21)
    (sbSeq1 (sbCopyWord 24 16 18 19)
      (sbSeq1 (sbPushBottom 24 18 19 false)
        (sbSeq1 (sbPackPair 24 18 20 0 21)
          (sbSeq1 (sbClear 24 18)
            (sbSeq1 (sbClear 24 20) (sbCleanSim p_ct c_ct k_ct 13 flip))))))

/-- Exact deterministic specification for `sbKannanComputesTable`, preserving `st` identically. -/
theorem sb_kannanComputesTable {p_ct : Program} {c_ct k_ct : Nat}
    (hp_ct : ∀ w : Word, bmEvaluate p_ct w (c_ct * (w.length + 2) ^ k_ct) =
      some (computesTableBoolPacket w))
    {rC rTab : Fin 24} (hC1 : 11 ≤ rC.val) (hC2 : rC.val ≤ 14)
    (hT1 : 11 ≤ rTab.val) (hT2 : rTab.val ≤ 14) (flip : Bool)
    (m : Nat) (st : SBState 24)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h16 : st 16 = List.replicate m true)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) :
    let tup := bmTuple3 (SATCertificate.unary m) (st rC) (st rTab)
    SB (sbKannanComputesTable p_ct c_ct k_ct rC rTab flip) st
      (if xor (KannanTheorem.computesTableBool m (st rC) (st rTab)) flip then 1 else 0) st
      (cleanSimConst p_ct c_ct k_ct * (tup.length + 2) ^ (k_ct + 1) +
        60 * (m + (st rC).length + (st rTab).length + 2)) := by
  intro tup
  have hneC : ∀ q : Fin 24, q.val ≤ 10 ∨ 15 ≤ q.val → rC ≠ q := fun q hq h => by subst h; omega
  have hneT : ∀ q : Fin 24, q.val ≤ 10 ∨ 15 ≤ q.val → rTab ≠ q := fun q hq h => by subst h; omega
  have ePk1 := @sb_packPair 24 rC rTab 20 21
    (hneC 20 (by omega)) (hneC 21 (by omega))
    (hneT 20 (by omega)) (hneT 21 (by omega)) (by decide) st h21
  rw [h20, List.append_nil] at ePk1
  let s1 := sbUpd st 20 (pairProof (st rC) (st rTab))
  have eCpM := @sb_copyWord 24 16 18 19 (by decide) (by decide) (by decide) s1 (by simp [s1, h19])
  rw [show s1 16 = List.replicate m true by simp [s1, h16],
    show s1 18 = [] by simp [s1, h18], List.length_replicate, List.append_nil] at eCpM
  let s2 := sbUpd s1 18 (List.replicate m true)
  have ePB := @sb_pushBottom 24 18 19 (by decide) false s2 (by simp [s2, s1, h19])
  rw [show s2 18 = List.replicate m true from sbUpd_self _ _ _, List.length_replicate] at ePB
  let s3 := sbUpd s2 18 (SATCertificate.unary m)
  have ePk2 := @sb_packPair 24 18 20 0 21
    (by decide) (by decide) (by decide) (by decide) (by decide) s3 (by simp [s3, s2, s1, h21])
  have hs3_0 : s3 0 = [] := by
    dsimp only [s3, s2, s1]; repeat rw [sbUpd_ne _ (by decide)]
    exact hlo 0 (by decide)
  rw [show s3 18 = SATCertificate.unary m from sbUpd_self _ _ _,
    show s3 20 = pairProof (st rC) (st rTab) by simp [s3, s2, s1], hs3_0, List.append_nil] at ePk2
  let s4 := sbUpd s3 0 tup
  have eCl18 := sb_clear 18 s4
  rw [show s4 18 = SATCertificate.unary m by simp [s4, s3]] at eCl18
  let s5 := sbUpd s4 18 []
  have eCl20 := sb_clear 20 s5
  rw [show s5 20 = pairProof (st rC) (st rTab) by simp [s5, s4, s3, s2, s1]] at eCl20
  let s6 := sbUpd s5 20 []
  have eSim := @sb_cleanSim p_ct c_ct k_ct 13 flip tup s6 (by simp [s6, s5, s4])
    (fun i h1i h10 => by
      dsimp only [s6, s5, s4, s3, s2, s1]
      repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      exact hlo i h10)
  dsimp only at eSim
  rw [hp_ct tup, computesTableBoolPacket_bmTuple3] at eSim
  have hxor : ((some (KannanTheorem.computesTableBool m (st rC) (st rTab)) == some true) ^^ flip) =
      xor (KannanTheorem.computesTableBool m (st rC) (st rTab)) flip := by
    cases KannanTheorem.computesTableBool m (st rC) (st rTab) <;> cases flip <;> rfl
  rw [hxor] at eSim
  have hfin : (fun i : Fin 24 => if i.val ≤ 10 then [] else s6 i) = st := by
    funext i; by_cases hi : i.val ≤ 10
    · simp only [hi, ↓reduceIte, hlo i hi]
    · simp only [hi, ↓reduceIte]; dsimp only [s6, s5, s4, s3, s2, s1, sbUpd]
      by_cases h20i : i = 20; · subst h20i; simp [h20]
      by_cases h18i : i = 18; · subst h18i; simp [h20i, h18]
      have h0i : i ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [h20i, h18i, h0i]
  rw [hfin] at eSim
  have hplen : (pairProof (st rC) (st rTab)).length = 2 * (st rC).length + (st rTab).length + 1 := by
    simp [pairProof, SATCertificate.unary_length]; omega
  have hul : (SATCertificate.unary m).length = m + 1 := SATCertificate.unary_length m
  exact sb_weaken (sb_seq1 ePk1 (sb_seq1 eCpM (sb_seq1 ePB
    (sb_seq1 ePk2 (sb_seq1 eCl18 (sb_seq1 eCl20 eSim)))))) (by omega)

/-- Reusable 24-register `StackBlock` invoking a clocked `evalTablePacket` program `p_et` on
`(m, st 12, (st 11).take m)` (with `16 = replicate m true`, `0..10 = 18..21 = []`), exiting `1`
iff `evalTable m (st 12) ((st 11).take m) = true` and preserving all registers identically. -/
def sbKannanEvalTable (p_et : Program) (c_et k_et : Nat) : StackBlock 24 2 :=
  sbSeq1 (sbCopyWord 24 16 18 19)
    (sbSeq1 (sbTakePrefix 24 11 18 19 20)
      (sbSeq1 (sbPackPair 24 12 19 20 21)
        (sbSeq1 (sbClear 24 19)
          (sbSeq1 (sbCopyWord 24 16 18 19)
            (sbSeq1 (sbPushBottom 24 18 19 false)
              (sbSeq1 (sbPackPair 24 18 20 0 21)
                (sbSeq1 (sbClear 24 18)
                  (sbSeq1 (sbClear 24 20) (sbCleanSim p_et c_et k_et 13 false)))))))))

/-- Exact deterministic specification for `sbKannanEvalTable`, preserving `st` identically. -/
theorem sb_kannanEvalTable {p_et : Program} {c_et k_et : Nat}
    (hp_et : ∀ w : Word, bmEvaluate p_et w (c_et * (w.length + 2) ^ k_et) =
      some (evalTablePacket w))
    (m : Nat) (st : SBState 24)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h16 : st 16 = List.replicate m true)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) :
    let tup := bmTuple3 (SATCertificate.unary m) (st 12) ((st 11).take m)
    SB (sbKannanEvalTable p_et c_et k_et) st
      (if ConstructiveKarpLipton.evalTable m (st 12) ((st 11).take m) then 1 else 0) st
      (cleanSimConst p_et c_et k_et * (tup.length + 2) ^ (k_et + 1) +
        80 * (m + (st 11).length + (st 12).length + 2)) := by
  intro tup
  have eCpM1 := @sb_copyWord 24 16 18 19 (by decide) (by decide) (by decide) st h19
  rw [h16, h18, List.length_replicate, List.append_nil] at eCpM1
  let s1 := sbUpd st 18 (List.replicate m true)
  have eTk := @sb_takePrefix 24 11 18 19 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s1
    (by simp [s1, h19]) (by simp [s1, h20])
  rw [show s1 11 = st 11 by simp [s1], show s1 18 = List.replicate m true from sbUpd_self _ _ _,
    List.length_replicate] at eTk
  let s2 := sbUpd (sbUpd (sbUpd s1 18 []) 19 ((st 11).take m)) 20 []
  have ePk1 := @sb_packPair 24 12 19 20 21
    (by decide) (by decide) (by decide) (by decide) (by decide) s2 (by simp [s2, s1, h21])
  rw [show s2 12 = st 12 by simp [s2, s1], show s2 19 = (st 11).take m by simp [s2],
    show s2 20 = [] from sbUpd_self _ _ _, List.append_nil] at ePk1
  let s3 := sbUpd s2 20 (pairProof (st 12) ((st 11).take m))
  have eCl19 := sb_clear 19 s3
  rw [show s3 19 = (st 11).take m by simp [s3, s2]] at eCl19
  let s4 := sbUpd s3 19 []
  have eCpM2 := @sb_copyWord 24 16 18 19 (by decide) (by decide) (by decide) s4 (sbUpd_self _ _ _)
  rw [show s4 16 = List.replicate m true by simp [s4, s3, s2, s1, h16],
    show s4 18 = [] by simp [s4, s3, s2], List.length_replicate, List.append_nil] at eCpM2
  let s5 := sbUpd s4 18 (List.replicate m true)
  have ePB := @sb_pushBottom 24 18 19 (by decide) false s5 (by simp [s5, s4])
  rw [show s5 18 = List.replicate m true from sbUpd_self _ _ _, List.length_replicate] at ePB
  let s6 := sbUpd s5 18 (SATCertificate.unary m)
  have ePk2 := @sb_packPair 24 18 20 0 21
    (by decide) (by decide) (by decide) (by decide) (by decide) s6
    (by simp [s6, s5, s4, s3, s2, s1, h21])
  have hs6_0 : s6 0 = [] := by
    dsimp only [s6, s5, s4, s3, s2, s1]; repeat rw [sbUpd_ne _ (by decide)]
    exact hlo 0 (by decide)
  rw [show s6 18 = SATCertificate.unary m from sbUpd_self _ _ _,
    show s6 20 = pairProof (st 12) ((st 11).take m) by simp [s6, s5, s4, s3],
    hs6_0, List.append_nil] at ePk2
  let s7 := sbUpd s6 0 tup
  have eCl18 := sb_clear 18 s7
  rw [show s7 18 = SATCertificate.unary m by simp [s7, s6]] at eCl18
  let s8 := sbUpd s7 18 []
  have eCl20 := sb_clear 20 s8
  rw [show s8 20 = pairProof (st 12) ((st 11).take m) by simp [s8, s7, s6, s5, s4, s3]] at eCl20
  let s9 := sbUpd s8 20 []
  have eSim := @sb_cleanSim p_et c_et k_et 13 false tup s9 (by simp [s9, s8, s7])
    (fun i h1i h10 => by
      dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
      repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      exact hlo i h10)
  dsimp only at eSim
  rw [hp_et tup, evalTablePacket_bmTuple3] at eSim
  have hxor : ((some (ConstructiveKarpLipton.evalTable m (st 12) ((st 11).take m)) == some true) ^^
      false) = ConstructiveKarpLipton.evalTable m (st 12) ((st 11).take m) := by
    cases ConstructiveKarpLipton.evalTable m (st 12) ((st 11).take m) <;> rfl
  rw [hxor] at eSim
  have hfin : (fun i : Fin 24 => if i.val ≤ 10 then [] else s9 i) = st := by
    funext i; by_cases hi : i.val ≤ 10
    · simp only [hi, ↓reduceIte, hlo i hi]
    · simp only [hi, ↓reduceIte]; dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, sbUpd]
      by_cases h20i : i = 20; · subst h20i; simp [h20]
      by_cases h18i : i = 18; · subst h18i; simp [h20i, h18]
      by_cases h19i : i = 19; · subst h19i; simp [h20i, h18i, h19]
      have h0i : i ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [h20i, h18i, h19i, h0i]
  rw [hfin] at eSim
  have htk_le : ((st 11).take m).length ≤ (st 11).length := by simp
  have hplen : (pairProof (st 12) ((st 11).take m)).length =
      2 * (st 12).length + ((st 11).take m).length + 1 := by
    simp [pairProof, SATCertificate.unary_length]; omega
  have hul : (SATCertificate.unary m).length = m + 1 := SATCertificate.unary_length m
  exact sb_weaken (sb_seq1 eCpM1 (sb_seq1 eTk (sb_seq1 ePk1 (sb_seq1 eCl19
    (sb_seq1 eCpM2 (sb_seq1 ePB (sb_seq1 ePk2 (sb_seq1 eCl18 (sb_seq1 eCl20 eSim))))))))) (by omega)

private def sbKS3CheckV (p_ct : Program) (c_ct k_ct : Nat) : StackBlock 24 2 :=
  sbIfPop 13 (sbRet 1)
    (sbSeq1 (sbCopyWord 24 15 18 19)
      (sbSeq1 (sbCopyWord 24 13 19 20)
        (sbSeq2 (sbLtLen 24 18 19 20) (sbRet 1)
          (sbKannanComputesTable p_ct c_ct k_ct 13 12 true))))
    (sbSeq1 (sbCopyWord 24 13 18 19)
      (sbSeq1 (sbCopyWord 24 17 19 20)
        (sbSeq2 (sbEqLen 24 18 19 20)
          (sbSeq1 (sbCopyWord 24 13 18 19)
            (sbSeq1 (sbCopyWord 24 12 19 20)
              (sbSeq2 (sbWordLexLt 24 18 19 20) (sbRet 1)
                (sbSeq1 (sbCopyWord 24 15 18 19)
                  (sbSeq1 (sbCopyWord 24 14 19 20)
                    (sbSeq2 (sbLtLen 24 18 19 20) (sbRet 0)
                      (sbKannanComputesTable p_ct c_ct k_ct 14 13 false)))))))
          (sbRet 1))))

private theorem sb_ks3CheckV {p_ct : Program} {c_ct k_ct : Nat}
    (hp_ct : ∀ w : Word, bmEvaluate p_ct w (c_ct * (w.length + 2) ^ k_ct) =
      some (computesTableBoolPacket w))
    (S m : Nat) (st : SBState 24) (Bsim : Nat)
    (hBsim : ∀ a b : Word, a.length ≤ (st 13).length + (st 14).length →
      b.length ≤ (st 12).length + (st 13).length →
      cleanSimConst p_ct c_ct k_ct * ((bmTuple3 (SATCertificate.unary m) a b).length + 2) ^ (k_ct + 1) ≤ Bsim)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h15 : st 15 = List.replicate S true) (h16 : st 16 = List.replicate m true)
    (h17 : st 17 = List.replicate (2 ^ m) true)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) :
    let res : Bool :=
      match st 13 with
      | [] => true
      | false :: xs => !decide (xs.length ≤ S) || !KannanTheorem.computesTableBool m xs (st 12)
      | true :: T' =>
          !(decide (T'.length = 2 ^ m) && KannanTheorem.wordLexLt T' (st 12)) ||
            (decide ((st 14).length ≤ S) && KannanTheorem.computesTableBool m (st 14) T')
    ∃ sEnd, SB (sbKS3CheckV p_ct c_ct k_ct) st (if res then 1 else 0) sEnd
      (Bsim + 40 * S + 120 * 2 ^ m + 80 * m +
        160 * ((st 12).length + (st 13).length + (st 14).length + 2)) := by
  intro res
  have hRestore : ∀ (s0 : SBState 24) (a b : Word), s0 18 = [] → s0 19 = [] → s0 20 = [] →
      sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s0 18 a) 19 b) 18 []) 19 []) 20 [] = s0 := by
    intro s0 a b ha hb hc; funext r; dsimp only [sbUpd]
    by_cases h20r : r = 20; · subst h20r; simp [hc]
    by_cases h19r : r = 19; · subst h19r; simp [h20r, hb]
    by_cases h18r : r = 18; · subst h18r; simp [h20r, h19r, ha]
    simp [h20r, h19r, h18r]
  cases hv : st 13 with
  | nil =>
      simp only [res, hv, ↓reduceIte]
      refine ⟨st, sb_weaken (sb_ifPop_empty hv (sb_ret (1 : Fin 2) st)) (by omega)⟩
  | cons tag payload =>
      let sQ := sbUpd st 13 payload
      have hsQ_lo : ∀ i : Fin 24, i.val ≤ 10 → sQ i = [] := fun i hi => by
        dsimp only [sQ]; rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        exact hlo i hi
      have hpl_le : payload.length ≤ (st 13).length := by rw [hv]; simp
      cases tag with
      | false =>
          have e1 := @sb_copyWord 24 15 18 19 (by decide) (by decide) (by decide) sQ (by simp [sQ, h19])
          rw [show sQ 15 = List.replicate S true by simp [sQ, h15],
            show sQ 18 = [] by simp [sQ, h18], List.length_replicate, List.append_nil] at e1
          let s1 := sbUpd sQ 18 (List.replicate S true)
          have e2 := @sb_copyWord 24 13 19 20 (by decide) (by decide) (by decide) s1
            (by simp [s1, sQ, h20])
          rw [show s1 13 = payload by simp [s1, sQ], show s1 19 = [] by simp [s1, sQ, h19],
            List.append_nil] at e2
          let s2 := sbUpd s1 19 payload
          have eLt := @sb_ltLen 24 18 19 20 (by decide) (by decide) (by decide) s2
            (by simp [s2, s1, sQ, h20])
          rw [show s2 18 = List.replicate S true by simp [s2, s1], show s2 19 = payload from sbUpd_self _ _ _,
            List.length_replicate, hRestore sQ _ _ (by simp [sQ, h18]) (by simp [sQ, h19])
              (by simp [sQ, h20])] at eLt
          by_cases hSlt : S < payload.length
          · have hnot : ¬(payload.length ≤ S) := by omega
            simp only [res, hv, List.length_cons, hnot, decide_false, Bool.not_false, Bool.true_or,
              ↓reduceIte]
            simp only [hSlt, ↓reduceIte] at eLt
            exact ⟨sQ, sb_weaken (sb_ifPop_false hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eLt
              (sb_ret (1 : Fin 2) sQ))))) (by omega)⟩
          · have hle : payload.length ≤ S := by omega
            simp only [res, hv, List.length_cons, hle, decide_true, Bool.not_true, Bool.false_or]
            simp only [hSlt, ↓reduceIte] at eLt
            have eCT := sb_kannanComputesTable hp_ct (rC := 13) (rTab := 12)
              (by decide) (by decide) (by decide) (by decide) true m sQ hsQ_lo
              (by simp [sQ, h16]) (by simp [sQ, h18]) (by simp [sQ, h19])
              (by simp [sQ, h20]) (by simp [sQ, h21])
            dsimp only at eCT
            rw [show sQ 13 = payload from sbUpd_self _ _ _, show sQ 12 = st 12 by simp [sQ]] at eCT
            have hxorT : ∀ b : Bool, xor b true = !b := fun b => by cases b <;> rfl
            rw [hxorT] at eCT
            have hB := hBsim payload (st 12) (by omega) (by omega)
            exact ⟨sQ, sb_weaken (sb_ifPop_false hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 eLt eCT))))
              (by omega)⟩
      | true =>
          have e1 := @sb_copyWord 24 13 18 19 (by decide) (by decide) (by decide) sQ (by simp [sQ, h19])
          rw [show sQ 13 = payload from sbUpd_self _ _ _, show sQ 18 = [] by simp [sQ, h18],
            List.append_nil] at e1
          let s1 := sbUpd sQ 18 payload
          have e2 := @sb_copyWord 24 17 19 20 (by decide) (by decide) (by decide) s1
            (by simp [s1, sQ, h20])
          rw [show s1 17 = List.replicate (2 ^ m) true by simp [s1, sQ, h17],
            show s1 19 = [] by simp [s1, sQ, h19], List.length_replicate, List.append_nil] at e2
          let s2 := sbUpd s1 19 (List.replicate (2 ^ m) true)
          have eEq := @sb_eqLen 24 18 19 20 (by decide) (by decide) (by decide) s2
            (by simp [s2, s1, sQ, h20])
          rw [show s2 18 = payload by simp [s2, s1],
            show s2 19 = List.replicate (2 ^ m) true from sbUpd_self _ _ _,
            List.length_replicate, hRestore sQ _ _ (by simp [sQ, h18]) (by simp [sQ, h19])
              (by simp [sQ, h20])] at eEq
          by_cases hplen : payload.length = 2 ^ m
          · simp only [res, hv, List.length_cons, hplen, decide_true, Bool.true_and]
            simp only [hplen, ↓reduceIte] at eEq
            have e3 := @sb_copyWord 24 13 18 19 (by decide) (by decide) (by decide) sQ (by simp [sQ, h19])
            rw [show sQ 13 = payload from sbUpd_self _ _ _, show sQ 18 = [] by simp [sQ, h18],
              List.append_nil] at e3
            let s3 := sbUpd sQ 18 payload
            have e4 := @sb_copyWord 24 12 19 20 (by decide) (by decide) (by decide) s3
              (by simp [s3, sQ, h20])
            rw [show s3 12 = st 12 by simp [s3, sQ], show s3 19 = [] by simp [s3, sQ, h19],
              List.append_nil] at e4
            let s4 := sbUpd s3 19 (st 12)
            have eLex := @sb_wordLexLt 24 18 19 20 (by decide) (by decide) (by decide) s4
              (by simp [s4, s3, sQ, h20])
            rw [show s4 18 = payload by simp [s4, s3], show s4 19 = st 12 from sbUpd_self _ _ _,
              hRestore sQ _ _ (by simp [sQ, h18]) (by simp [sQ, h19]) (by simp [sQ, h20])] at eLex
            cases hlex : KannanTheorem.wordLexLt payload (st 12) with
            | false =>
                simp only [hlex, Bool.false_eq_true, Bool.not_false, Bool.true_or, ↓reduceIte] at eLex ⊢
                exact ⟨sQ, sb_weaken (sb_ifPop_true hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eEq
                  (sb_seq1 e3 (sb_seq1 e4 (sb_seq2_0 eLex (sb_ret (1 : Fin 2) sQ)))))))) (by omega)⟩
            | true =>
                simp only [hlex, Bool.not_true, Bool.false_or, ↓reduceIte] at eLex ⊢
                have e5 := @sb_copyWord 24 15 18 19 (by decide) (by decide) (by decide) sQ
                  (by simp [sQ, h19])
                rw [show sQ 15 = List.replicate S true by simp [sQ, h15],
                  show sQ 18 = [] by simp [sQ, h18], List.length_replicate, List.append_nil] at e5
                let s5 := sbUpd sQ 18 (List.replicate S true)
                have e6 := @sb_copyWord 24 14 19 20 (by decide) (by decide) (by decide) s5
                  (by simp [s5, sQ, h20])
                rw [show s5 14 = st 14 by simp [s5, sQ], show s5 19 = [] by simp [s5, sQ, h19],
                  List.append_nil] at e6
                let s6 := sbUpd s5 19 (st 14)
                have eLtW := @sb_ltLen 24 18 19 20 (by decide) (by decide) (by decide) s6
                  (by simp [s6, s5, sQ, h20])
                rw [show s6 18 = List.replicate S true by simp [s6, s5],
                  show s6 19 = st 14 from sbUpd_self _ _ _, List.length_replicate,
                  hRestore sQ _ _ (by simp [sQ, h18]) (by simp [sQ, h19]) (by simp [sQ, h20])] at eLtW
                by_cases hSw : S < (st 14).length
                · have hnot : ¬((st 14).length ≤ S) := by omega
                  simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  simp only [hSw, ↓reduceIte] at eLtW
                  exact ⟨sQ, sb_weaken (sb_ifPop_true hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eEq
                    (sb_seq1 e3 (sb_seq1 e4 (sb_seq2_1 eLex (sb_seq1 e5 (sb_seq1 e6
                      (sb_seq2_0 eLtW (sb_ret (0 : Fin 2) sQ))))))))))) (by omega)⟩
                · have hwle : (st 14).length ≤ S := by omega
                  simp only [hwle, decide_true, Bool.true_and]
                  simp only [hSw, ↓reduceIte] at eLtW
                  have eCT := sb_kannanComputesTable hp_ct (rC := 14) (rTab := 13)
                    (by decide) (by decide) (by decide) (by decide) false m sQ hsQ_lo
                    (by simp [sQ, h16]) (by simp [sQ, h18]) (by simp [sQ, h19])
                    (by simp [sQ, h20]) (by simp [sQ, h21])
                  dsimp only at eCT
                  rw [show sQ 14 = st 14 by simp [sQ], show sQ 13 = payload from sbUpd_self _ _ _] at eCT
                  have hxorF : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
                  rw [hxorF] at eCT
                  have hB := hBsim (st 14) payload (by omega) (by omega)
                  exact ⟨sQ, sb_weaken (sb_ifPop_true hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eEq
                    (sb_seq1 e3 (sb_seq1 e4 (sb_seq2_1 eLex (sb_seq1 e5 (sb_seq1 e6
                      (sb_seq2_1 eLtW eCT)))))))))) (by omega)⟩
          · simp only [res, hv, List.length_cons, hplen, decide_false, Bool.false_and, Bool.not_false,
              Bool.true_or, ↓reduceIte]
            simp only [hplen, ↓reduceIte] at eEq
            exact ⟨sQ, sb_weaken (sb_ifPop_true hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 eEq
              (sb_ret (1 : Fin 2) sQ))))) (by omega)⟩

private def sbKannanSigma3 (c k : Nat) (p_et : Program) (c_et k_et : Nat)
    (p_ct : Program) (c_ct k_ct : Nat) : StackBlock 24 2 :=
  sbSeq2 (sbUnpackPair 24 0 11 18 23)
    (sbSeq2 (sbUnpackPair 24 18 12 19 23)
      (sbSeq2 (sbUnpackPair 24 19 13 14 23)
        (sbSeq1 (sbKannanParams c k)
          (sbSeq1 (sbCopyWord 24 11 18 19)
            (sbSeq1 (sbCopyWord 24 16 19 20)
              (sbSeq2 (sbLtLen 24 18 19 20) (sbRet 0)
                (sbSeq1 (sbCopyWord 24 12 18 19)
                  (sbSeq1 (sbCopyWord 24 17 19 20)
                    (sbSeq2 (sbEqLen 24 18 19 20)
                      (sbSeq2 (sbKannanEvalTable p_et c_et k_et) (sbRet 0)
                        (sbKS3CheckV p_ct c_ct k_ct))
                      (sbRet 0))))))))
        (sbRet 0))
      (sbRet 0))
    (sbRet 0)

private theorem ks3_arith_bounds (c k xLen pktLen : Nat) (hx : xLen ≤ pktLen)
    (Km D : Nat) (hD1 : 2 * k + 2 ≤ D) (hD2 : k * Km + 1 ≤ D) (hD3 : Km + 1 ≤ D) :
    let N := xLen + 1
    let S := c * N ^ k
    let m := KannanTheorem.prefixVarCount S
    let C_S := c + 1
    let A_S := 8 * C_S + 20
    let P := (pktLen + 2) ^ D
    ((7 * xLen + 7) + 1 + ((k + 1) * (N ^ k * (7 * N + 14) + 5)) +
      (c * (7 * N ^ k + 7) + 1) + (2 * N + 2) + (2 * N ^ k + 2) +
      ((S + 2) * (60 * S + 80) + 10) ≤
      (200 * (C_S + 2) ^ 2 + 100 * k + 500) * P) ∧
    (200 * S + 500 * (2 ^ m) + 300 * m ≤ 600 * (C_S + 2) ^ 2 * P + 1000 * P) ∧
    (∀ aLen bLen : Nat, aLen ≤ pktLen → bLen ≤ pktLen →
      (2 * (m + 1) + (2 * aLen + bLen + 1) + 1 + 2) ^ Km ≤ A_S ^ Km * P) := by
  intro N S m C_S A_S P
  have h2m_le : 2 ^ m ≤ 2 * S + 1 := (KannanTheorem.prefixVarCount_spec S).2.1
  have hm_le_2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have h1D : 1 ≤ P := Nat.one_le_pow D _ (by omega)
  have hNk_le : N ^ k ≤ (pktLen + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hS_le : S ≤ C_S * (pktLen + 2) ^ k :=
    Nat.mul_le_mul (by dsimp only [C_S]; omega) hNk_le
  have hS_leD : S ≤ C_S * P :=
    le_trans hS_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hpowD1 : pktLen + 2 ≤ P := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pktLen + 2) (show 1 ≤ D by omega)
    rwa [Nat.pow_one] at this
  have hS_sq : (S + 2) ^ 2 ≤ (C_S + 2) ^ 2 * P := by
    have h1p : 1 ≤ (pktLen + 2) ^ k := Nat.one_le_pow k _ (by omega)
    have h1 : S + 2 ≤ (C_S + 2) * (pktLen + 2) ^ k := by
      rw [Nat.add_mul]; omega
    have h2 := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 2] at h2
    exact le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hCS_sq : (C_S + 2) ^ 2 = C_S * C_S + 4 * C_S + 4 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hNkD : N ^ k * N ≤ P := by
      calc N ^ k * N ≤ (pktLen + 2) ^ k * (pktLen + 2) := Nat.mul_le_mul hNk_le (by omega)
        _ = (pktLen + 2) ^ (k + 1) := (Nat.pow_succ _ _).symm
        _ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have hNk_leD : N ^ k ≤ P := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNkD
    have hPowStep : (k + 1) * (N ^ k * (7 * N + 14) + 5) ≤ (30 * k + 30) * P := by
      have hinner : N ^ k * (7 * N + 14) + 5 ≤ 30 * P := by
        have : N ^ k * (7 * N + 14) = 7 * (N ^ k * N) + 14 * N ^ k := by ring
        omega
      calc (k + 1) * (N ^ k * (7 * N + 14) + 5)
          ≤ (k + 1) * (30 * P) := Nat.mul_le_mul_left _ hinner
        _ = (30 * k + 30) * P := by ring
    have hScStep : c * (7 * N ^ k + 7) ≤ 14 * C_S * P := by
      have h1 : 7 * N ^ k + 7 ≤ 14 * P := by omega
      calc c * (7 * N ^ k + 7) ≤ C_S * (14 * P) := Nat.mul_le_mul (by dsimp only [C_S]; omega) h1
        _ = 14 * C_S * P := by ring
    have hPVC_le : (S + 2) * (60 * S + 80) ≤ 80 * (S + 2) ^ 2 := by
      have h1 : (S + 2) * (60 * S + 80) = 60 * (S * S) + 200 * S + 160 := by ring
      have h2 : 80 * (S + 2) ^ 2 = 80 * (S * S) + 320 * S + 320 := by ring
      omega
    have hPVC_D : 80 * (S + 2) ^ 2 ≤ 80 * (C_S + 2) ^ 2 * P := by
      have := Nat.mul_le_mul_left 80 hS_sq; rwa [← Nat.mul_assoc] at this
    have hCS_D : 14 * C_S * P ≤ 20 * (C_S + 2) ^ 2 * P :=
      Nat.mul_le_mul_right _ (by omega)
    have h200_le : 80 * (C_S + 2) ^ 2 * P + 20 * (C_S + 2) ^ 2 * P ≤ 200 * (C_S + 2) ^ 2 * P := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hExp : (200 * (C_S + 2) ^ 2 + 100 * k + 500) * P =
        200 * (C_S + 2) ^ 2 * P + 100 * k * P + 500 * P := by ring
    have hKstep : (30 * k + 30) * P ≤ 100 * k * P + 30 * P := by
      have := Nat.mul_le_mul_right P (show 30 * k ≤ 100 * k by omega)
      rw [Nat.add_mul]; omega
    omega
  · have h1 : 200 * S + 500 * (2 ^ m) + 300 * m ≤ 1800 * S + 800 := by omega
    have h2 : 1800 * S ≤ 1800 * C_S * P := by
      have := Nat.mul_le_mul_left 1800 hS_leD; rwa [← Nat.mul_assoc 1800 C_S] at this
    have h3 : 1800 * C_S ≤ 600 * (C_S + 2) ^ 2 := by omega
    have h4 : 1800 * C_S * P ≤ 600 * (C_S + 2) ^ 2 * P := Nat.mul_le_mul_right P h3
    omega
  · intro aLen bLen ha hb
    have h1p : 1 ≤ (pktLen + 2) ^ max k 1 := Nat.one_le_pow _ _ (by omega)
    have hpk : (pktLen + 2) ^ k ≤ (pktLen + 2) ^ max k 1 :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp1 : pktLen + 2 ≤ (pktLen + 2) ^ max k 1 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ pktLen + 2) (le_max_right k 1)
      rwa [Nat.pow_one] at this
    have hS_m : S ≤ C_S * (pktLen + 2) ^ max k 1 :=
      le_trans hS_le (Nat.mul_le_mul_left _ hpk)
    have htlen : 2 * (m + 1) + (2 * aLen + bLen + 1) + 1 + 2 ≤ A_S * (pktLen + 2) ^ max k 1 := by
      have hAS_eq : A_S * (pktLen + 2) ^ max k 1 =
          8 * (C_S * (pktLen + 2) ^ max k 1) + 20 * (pktLen + 2) ^ max k 1 := by
        dsimp only [A_S]; ring
      omega
    have h1 := Nat.pow_le_pow_left htlen Km
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    have hExp : max k 1 * Km ≤ D := by
      by_cases hk0 : k = 0
      · subst hk0; simp; omega
      · rw [max_eq_left (by omega)]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hExp))

/-- Clocked uniform decidability of `kannanSigma3Packet c k` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem kannanSigma3Packet_inBM_P (c k : Nat) : InBM_P (kannanSigma3Packet c k) := by
  obtain ⟨p_et, c_et, k_et, hp_et⟩ := evalTable_inBM_P
  obtain ⟨p_ct, c_ct, k_ct, hp_ct⟩ := computesTableBool_inBM_P
  let Km := max k_et k_ct + 1
  let D := max (2 * k + 2) (max (k * Km + 1) (Km + 1))
  let C_S := c + 1
  let A_S := 8 * C_S + 20
  let C_sim := cleanSimConst p_et c_et k_et * A_S ^ Km + cleanSimConst p_ct c_ct k_ct * A_S ^ Km
  let C_tot := C_sim + 800 * (C_S + 2) ^ 2 + 100 * k + 3500
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ pkt : Word,
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (kannanSigma3Packet c k pkt) := by
    refine sb_poly (by omega : 0 < 24) (sbKannanSigma3 c k p_et c_et k_et p_ct c_ct k_ct)
      (kannanSigma3Packet c k) C_tot D fun pkt => ?_
    let st0 : SBState 24 := fun i => if i.val = 0 then pkt else []
    have hst0 : ∀ i : Fin 24, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    have hpowD1 : pkt.length + 2 ≤ (pkt.length + 2) ^ D := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ D by dsimp only [D]; omega)
      rwa [Nat.pow_one] at this
    have hCtot_ge : 2500 * (pkt.length + 2) ^ D ≤ C_tot * (pkt.length + 2) ^ D :=
      Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
    cases hu1 : unpackPairProof pkt with
    | none =>
        simp only [kannanSigma3Packet, hu1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 24 0 11 18 23
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pkt st0 rfl (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide)) hu1
        exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
    | some p1 =>
        rcases p1 with ⟨x, tvw⟩
        have hp1_eq : pkt = pairProof x tvw := unpackPairProof_sound hu1
        have hp1_len : pkt.length = 2 * x.length + tvw.length + 1 := by
          rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
        have e1 := @sb_unpackPair_some 24 0 11 18 23
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          x tvw st0 hp1_eq (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide))
        rw [← hp1_eq] at e1
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 x) 18 tvw
        cases hu2 : unpackPairProof tvw with
        | none =>
            simp only [kannanSigma3Packet, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 24 18 12 19 23
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              tvw s1 (sbUpd_self _ _ _) (by simp [s1, hst0 12 (by decide)])
              (by simp [s1, hst0 19 (by decide)]) (by simp [s1, hst0 23 (by decide)]) hu2
            exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
        | some p2 =>
            rcases p2 with ⟨T, vw⟩
            have hp2_eq : tvw = pairProof T vw := unpackPairProof_sound hu2
            have hp2_len : tvw.length = 2 * T.length + vw.length + 1 := by
              rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
            have e2 := @sb_unpackPair_some 24 18 12 19 23
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              T vw s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 12 (by decide)])
              (by simp [s1, hst0 19 (by decide)]) (by simp [s1, hst0 23 (by decide)])
            rw [← hp2_eq] at e2
            let s2 := sbUpd (sbUpd (sbUpd s1 18 []) 12 T) 19 vw
            cases hu3 : unpackPairProof vw with
            | none =>
                simp only [kannanSigma3Packet, hu1, hu2, hu3, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨s3, e3, _⟩ := @sb_unpackPair_none 24 19 13 14 23
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  vw s2 (sbUpd_self _ _ _) (by simp [s2, s1, hst0 13 (by decide)])
                  (by simp [s2, s1, hst0 14 (by decide)])
                  (by simp [s2, s1, hst0 23 (by decide)]) hu3
                exact ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (0 : Fin 2) s3))))
                  (by omega)⟩
            | some p3 =>
                rcases p3 with ⟨v, w⟩
                have hp3_eq : vw = pairProof v w := unpackPairProof_sound hu3
                have hp3_len : vw.length = 2 * v.length + w.length + 1 := by
                  rw [hp3_eq]; simp [pairProof, SATCertificate.unary_length]; omega
                simp only [kannanSigma3Packet, hu1, hu2, hu3]
                have e3 := @sb_unpackPair_some 24 19 13 14 23
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  v w s2 (by simp [s2, hp3_eq]) (by simp [s2, s1, hst0 13 (by decide)])
                  (by simp [s2, s1, hst0 14 (by decide)])
                  (by simp [s2, s1, hst0 23 (by decide)])
                rw [← hp3_eq] at e3
                let s3 := sbUpd (sbUpd (sbUpd s2 19 []) 13 v) 14 w
                set N := x.length + 1
                set S := c * N ^ k
                set m := KannanTheorem.prefixVarCount S
                obtain ⟨hParamBd, h2m_slack, hSimPow⟩ := ks3_arith_bounds c k x.length pkt.length
                  (by omega) Km D (by dsimp only [D]; omega) (by dsimp only [D]; omega)
                  (by dsimp only [D]; omega)
                change _ ≤ (200 * (C_S + 2) ^ 2 + 100 * k + 500) * (pkt.length + 2) ^ D at hParamBd
                change 200 * S + 500 * (2 ^ m) + 300 * m ≤
                    600 * (C_S + 2) ^ 2 * (pkt.length + 2) ^ D + 1000 * (pkt.length + 2) ^ D at h2m_slack
                -- Run `sbKannanParams`.
                have eParam := sb_kannanParams c k s3
                  (by simp [s3, s2, s1, hst0 15 (by decide)])
                  (by simp [s3, s2, s1, hst0 16 (by decide)])
                  (by simp [s3, s2, s1, hst0 17 (by decide)])
                  (by simp [s3, s2]) (by simp [s3])
                  (by simp [s3, s2, s1, hst0 20 (by decide)])
                  (by simp [s3, s2, s1, hst0 21 (by decide)])
                dsimp only at eParam
                rw [show s3 11 = x by simp [s3, s2, s1]] at eParam
                let sP := sbUpd (sbUpd (sbUpd s3 15 (List.replicate S true))
                  16 (List.replicate m true)) 17 (List.replicate (2 ^ m) true)
                have hsP_lo : ∀ i : Fin 24, i.val ≤ 10 → sP i = [] := fun i hi => by
                  dsimp only [sP, s3, s2, s1]
                  by_cases h0i : i = 0
                  · subst h0i; simp [sbUpd]
                  · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                    exact hst0 i (fun h => h0i (Fin.ext h))
                have eParam' := sb_weaken eParam hParamBd
                have hCtot_split : C_tot * (pkt.length + 2) ^ D =
                    cleanSimConst p_et c_et k_et * A_S ^ Km * (pkt.length + 2) ^ D +
                    cleanSimConst p_ct c_ct k_ct * A_S ^ Km * (pkt.length + 2) ^ D +
                    (200 * (C_S + 2) ^ 2 + 100 * k + 500) * (pkt.length + 2) ^ D +
                    600 * (C_S + 2) ^ 2 * (pkt.length + 2) ^ D +
                    3000 * (pkt.length + 2) ^ D := by dsimp only [C_tot, C_sim]; ring
                have hSimBound : ∀ (a b : Word), a.length ≤ pkt.length → b.length ≤ pkt.length →
                    let tup := bmTuple3 (SATCertificate.unary m) a b
                    (tup.length + 2) ^ (k_et + 1) ≤ A_S ^ Km * (pkt.length + 2) ^ D ∧
                    (tup.length + 2) ^ (k_ct + 1) ≤ A_S ^ Km * (pkt.length + 2) ^ D := by
                  intro a b ha hb tup
                  have hlen : tup.length + 2 = 2 * (m + 1) + (2 * a.length + b.length + 1) + 1 + 2 := by
                    simp [tup, bmTuple3, pairProof, SATCertificate.unary_length]; omega
                  have hK : (tup.length + 2) ^ Km ≤ A_S ^ Km * (pkt.length + 2) ^ D := by
                    rw [hlen]; exact hSimPow a.length b.length ha hb
                  exact ⟨le_trans (Nat.pow_le_pow_right (by omega) (by dsimp only [Km]; omega)) hK,
                    le_trans (Nat.pow_le_pow_right (by omega) (by dsimp only [Km]; omega)) hK⟩
                have hsP11 : sP 11 = x := by simp [sP, s3, s2, s1]
                have hsP12 : sP 12 = T := by simp [sP, s3, s2]
                have hsP13 : sP 13 = v := by simp [sP, s3]
                have hsP14 : sP 14 = w := by simp [sP, s3]
                have hsP15 : sP 15 = List.replicate S true := by simp [sP]
                have hsP16 : sP 16 = List.replicate m true := by simp [sP]
                have hsP17 : sP 17 = List.replicate (2 ^ m) true := sbUpd_self _ _ _
                have hsP18 : sP 18 = [] := by simp [sP, s3, s2]
                have hsP19 : sP 19 = [] := by simp [sP, s3]
                have hsP20 : sP 20 = [] := by simp [sP, s3, s2, s1, hst0 20 (by decide)]
                have hsP21 : sP 21 = [] := by simp [sP, s3, s2, s1, hst0 21 (by decide)]
                have hResP : ∀ a b : Word,
                    sbUpd (sbUpd (sbUpd (sbUpd (sbUpd sP 18 a) 19 b) 18 []) 19 []) 20 [] = sP := by
                  intro a b; funext r; dsimp only [sbUpd]
                  by_cases h20r : r = 20; · subst h20r; simp [hsP20]
                  by_cases h19r : r = 19; · subst h19r; simp [h20r, hsP19]
                  by_cases h18r : r = 18; · subst h18r; simp [h20r, h19r, hsP18]
                  simp [h20r, h19r, h18r]
                -- Check `m ≤ |x|` (`¬(|x| < m)`).
                have eCpX := @sb_copyWord 24 11 18 19 (by decide) (by decide) (by decide) sP hsP19
                rw [hsP11, hsP18, List.append_nil] at eCpX
                let sH1 := sbUpd sP 18 x
                have eCpM1 := @sb_copyWord 24 16 19 20 (by decide) (by decide) (by decide) sH1
                  (by simp [sH1, hsP20])
                rw [show sH1 16 = List.replicate m true by simp [sH1, hsP16],
                  show sH1 19 = [] by simp [sH1, hsP19], List.length_replicate, List.append_nil] at eCpM1
                let sH2 := sbUpd sH1 19 (List.replicate m true)
                have eLt1 := @sb_ltLen 24 18 19 20 (by decide) (by decide) (by decide) sH2
                  (by simp [sH2, sH1, hsP20])
                rw [show sH2 18 = x by simp [sH2, sH1],
                  show sH2 19 = List.replicate m true from sbUpd_self _ _ _,
                  List.length_replicate, hResP] at eLt1
                by_cases hmx : x.length < m
                · have hnot : ¬(m ≤ x.length) := by omega
                  simp only [hmx, ↓reduceIte] at eLt1
                  simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨sP, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eParam'
                    (sb_seq1 eCpX (sb_seq1 eCpM1 (sb_seq2_0 eLt1 (sb_ret (0 : Fin 2) sP))))))))
                    (by omega)⟩
                · have hm_le : m ≤ x.length := by omega
                  simp only [hmx, ↓reduceIte] at eLt1
                  simp only [hm_le, decide_true, Bool.true_and]
                  -- Check `|T| = 2^m`.
                  have eCpT := @sb_copyWord 24 12 18 19 (by decide) (by decide) (by decide) sP hsP19
                  rw [hsP12, hsP18, List.append_nil] at eCpT
                  let sT1 := sbUpd sP 18 T
                  have eCp2m := @sb_copyWord 24 17 19 20 (by decide) (by decide) (by decide) sT1
                    (by simp [sT1, hsP20])
                  rw [show sT1 17 = List.replicate (2 ^ m) true by simp [sT1, hsP17],
                    show sT1 19 = [] by simp [sT1, hsP19], List.length_replicate, List.append_nil] at eCp2m
                  let sT2 := sbUpd sT1 19 (List.replicate (2 ^ m) true)
                  have eEq1 := @sb_eqLen 24 18 19 20 (by decide) (by decide) (by decide) sT2
                    (by simp [sT2, sT1, hsP20])
                  rw [show sT2 18 = T by simp [sT2, sT1],
                    show sT2 19 = List.replicate (2 ^ m) true from sbUpd_self _ _ _,
                    List.length_replicate, hResP] at eEq1
                  by_cases hTlen : T.length = 2 ^ m
                  · simp only [hTlen, ↓reduceIte, decide_true, Bool.true_and] at eEq1 ⊢
                    -- Call `sbKannanEvalTable`.
                    have eET := sb_kannanEvalTable hp_et m sP hsP_lo hsP16 hsP18 hsP19 hsP20 hsP21
                    dsimp only at eET; rw [hsP11, hsP12] at eET
                    have htk_le : (x.take m).length ≤ pkt.length := by simp; omega
                    have hbdET := Nat.mul_le_mul_left (cleanSimConst p_et c_et k_et)
                      (hSimBound T (x.take m) (by omega) htk_le).1
                    rw [← Nat.mul_assoc] at hbdET
                    have eET' := sb_weaken eET (Nat.add_le_add_right hbdET _)
                    cases hev : ConstructiveKarpLipton.evalTable m T (x.take m) with
                    | false =>
                        simp only [hev, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at eET' ⊢
                        exact ⟨sP, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                          (sb_seq1 eParam' (sb_seq1 eCpX (sb_seq1 eCpM1 (sb_seq2_1 eLt1
                            (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_0 eEq1
                              (sb_seq2_0 eET' (sb_ret (0 : Fin 2) sP)))))))))))) (by omega)⟩
                    | true =>
                        simp only [hev, Bool.true_and, ↓reduceIte] at eET' ⊢
                        obtain ⟨sEnd, eV⟩ := sb_ks3CheckV hp_ct S m sP
                          (cleanSimConst p_ct c_ct k_ct * A_S ^ Km * (pkt.length + 2) ^ D)
                          (fun a b ha hb => by
                            rw [hsP13, hsP14] at ha; rw [hsP12, hsP13] at hb
                            have h := Nat.mul_le_mul_left (cleanSimConst p_ct c_ct k_ct)
                              (hSimBound a b (by omega) (by omega)).2
                            rwa [← Nat.mul_assoc] at h)
                          hsP_lo hsP15 hsP16 hsP17 hsP18 hsP19 hsP20 hsP21
                        rw [hsP12, hsP13, hsP14] at eV
                        exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                          (sb_seq1 eParam' (sb_seq1 eCpX (sb_seq1 eCpM1 (sb_seq2_1 eLt1
                            (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_0 eEq1
                              (sb_seq2_1 eET' eV))))))))))) (by omega)⟩
                  · simp only [hTlen, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true] at eEq1 ⊢
                    exact ⟨sP, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                      (sb_seq1 eParam' (sb_seq1 eCpX (sb_seq1 eCpM1 (sb_seq2_1 eLt1
                        (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_1 eEq1 (sb_ret (0 : Fin 2) sP)))))))))))
                      (by omega)⟩
  rcases hp with ⟨p, ct, kt, hp⟩
  exact ⟨p, ct, kt, hp⟩

/-- **Genuine Clocked `Σ₃^p` Membership (`[propext, Quot.sound]`):**
For every `(c, k : Nat)`, `KannanTheorem.kannanHardLang c k` belongs to `InBM_Sigma3`. -/
theorem kannanHardLang_inBM_Sigma3 (c k : Nat) :
    InBM_Sigma3 (KannanTheorem.kannanHardLang c k) := by
  obtain ⟨p, ct, kt, hp⟩ := kannanSigma3Packet_inBM_P c k
  refine ⟨p, 2 * c + 1, k, 2 * c + 2, k, c, k, ct, kt, fun x => ?_⟩
  rw [KannanTheorem.kannanHardLang_sigma3_iff c k x]
  dsimp only
  set N := x.length + 1 with hN_def
  set S := c * N ^ k with hS_def
  set m := KannanTheorem.prefixVarCount S with hm_def
  have h1_Nk : 1 ≤ N ^ k := Nat.one_le_pow k N (by omega)
  have h2m_le : 2 ^ m ≤ 2 * S + 1 := (KannanTheorem.prefixVarCount_spec S).2.1
  have hT_bound : 2 ^ m ≤ (2 * c + 1) * N ^ k := by
    have : (2 * c + 1) * N ^ k = 2 * S + N ^ k := by
      rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  have hv1_bound : S + 1 ≤ (2 * c + 2) * N ^ k := by
    have : (2 * c + 2) * N ^ k = 2 * S + 2 * N ^ k := by
      rw [hS_def]; simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have hv2_bound : 2 ^ m + 1 ≤ (2 * c + 2) * N ^ k := by
    have : (2 * c + 2) * N ^ k = (2 * c + 1) * N ^ k + N ^ k := by
      rw [show 2 * c + 2 = (2 * c + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hEvalEq : ∀ T v w : Word,
      let pkt := bmTuple4 x T v w
      bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (kannanSigma3Packet c k pkt) :=
    fun T v w => hp (bmTuple4 x T v w)
  have hPktSimp : ∀ T v w : Word,
      kannanSigma3Packet c k (bmTuple4 x T v w) =
        (decide (m ≤ x.length) && decide (T.length = 2 ^ m) &&
          ConstructiveKarpLipton.evalTable m T (x.take m) &&
          match v with
          | [] => true
          | false :: xs => !decide (xs.length ≤ S) || !KannanTheorem.computesTableBool m xs T
          | true :: T' =>
              !(decide (T'.length = 2 ^ m) && KannanTheorem.wordLexLt T' T) ||
                (decide (w.length ≤ S) && KannanTheorem.computesTableBool m w T')) := fun T v w => by
    dsimp only [kannanSigma3Packet, bmTuple4]
    simp only [OptimalProofSystems.unpackPairProof_pairProof, hN_def, hS_def, hm_def]
    rfl
  constructor
  · rintro ⟨hm_le, T, hT_len, hev, huncov, hmin⟩
    refine ⟨T, hT_len ▸ hT_bound, fun v _ => ?_⟩
    cases v with
    | nil =>
        refine ⟨[], Nat.zero_le _, ?_⟩
        rw [hEvalEq, hPktSimp]
        simp [hm_le, hT_len, hev]
    | cons b payload =>
        cases b with
        | false =>
            refine ⟨[], Nat.zero_le _, ?_⟩
            rw [hEvalEq, hPktSimp]
            by_cases hxs : payload.length ≤ S
            · simp [hm_le, hT_len, hev, hxs, huncov payload hxs]
            · simp [hm_le, hT_len, hev, hxs]
        | true =>
            by_cases hlt : payload.length = 2 ^ m ∧ KannanTheorem.wordLexLt payload T = true
            · obtain ⟨xs', hxs'_len, hxs'_ok⟩ := hmin payload hlt.1 hlt.2
              refine ⟨xs', hxs'_len, ?_⟩
              rw [hEvalEq, hPktSimp]
              simp [hm_le, hT_len, hev, hxs'_len, hxs'_ok]
            · refine ⟨[], Nat.zero_le _, ?_⟩
              rw [hEvalEq, hPktSimp]
              have hcond : (decide (payload.length = 2 ^ m) &&
                  KannanTheorem.wordLexLt payload T) = false :=
                Bool.eq_false_iff.mpr fun ht => by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hlt ht
              simp [hm_le, hT_len, hev, hcond]
  · rintro ⟨T, _, hall⟩
    obtain ⟨_, _, hnil⟩ := hall [] (Nat.zero_le _)
    rw [hEvalEq, hPktSimp, Option.some.injEq] at hnil
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnil
    obtain ⟨⟨⟨hm_le, hT_len⟩, hev⟩, _⟩ := hnil
    refine ⟨hm_le, T, hT_len, hev, fun xs hxs => ?_, fun T' hT' hlex => ?_⟩
    · obtain ⟨_, _, hfx⟩ := hall (false :: xs) (by simp; omega)
      rw [hEvalEq, hPktSimp, Option.some.injEq] at hfx
      simpa [hm_le, hT_len, hev, hxs] using hfx
    · obtain ⟨w, _, htx⟩ := hall (true :: T') (by simp [hT']; omega)
      rw [hEvalEq, hPktSimp, Option.some.injEq] at htx
      simp only [hm_le, hT_len, hev, hT', hlex, decide_true, Bool.and_self,
        Bool.not_true, Bool.false_or, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at htx
      exact ⟨w, htx.1, htx.2⟩

/-- **Unconditional Choice-Free Clocked `Σ₃^p` Circuit Lower Bound (`[propext, Quot.sound]`):**
For every `(c, k : Nat)`, `KannanTheorem.kannanHardLang c k` is genuinely decided by a clocked
polynomial-time `BinaryMachine` `Σ₃^p` verifier (`InBM_Sigma3`) and has no circuit of encoded
bit-length `≤ c * (n + 1) ^ k` for all `n ≥ 2 ^ (c + k + 5)`. -/
theorem inBM_sigma3_circuit_lower_bound (c k : Nat) :
    InBM_Sigma3 (KannanTheorem.kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5),
        ¬ConstructiveKarpLipton.HasCircuitOfBitSize
          (KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k) :=
  ⟨kannanHardLang_inBM_Sigma3 c k, fun _ hn => KannanTheorem.kannanHardLang_not_size_ae c k hn⟩


/-! ## Section 3: Clocked Cook–Levin Table-Coverage Reduction (`bmCovFormula`, `bmCovSelfReducePacket`) -/

/-- Padded circuit-table coverage packet: unpacks `(A, w)` where `A = pairProof (unary m) T'` and
`w = pairProof xs pad` (ignoring `pad`), and invokes `computesTableBoolPacket (bmTuple3 (unary m) xs T')`.
Fixed-length witness padding `|w| = 2 * S + 2` enforces `|xs| ≤ S` automatically. -/
def bmCovPadPacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (a, w) =>
      match unpackPairProof a with
      | none => false
      | some (uM, T') =>
          match unpackPairProof w with
          | none => false
          | some (xs, _) =>
              computesTableBoolPacket (bmTuple3 uM xs T')

private def sbCovPad (p_ct : Program) (c_ct k_ct : Nat) : StackBlock 18 2 :=
  sbSeq2 (sbUnpackPair 18 0 11 12 17)
    (sbSeq2 (sbUnpackPair 18 11 13 14 17)
      (sbSeq2 (sbUnpackPair 18 12 15 16 17)
        (sbSeq1 (sbPackPair 18 15 14 11 17)
          (sbSeq1 (sbPackPair 18 13 11 0 17)
            (sbCleanSim p_ct c_ct k_ct 7 false)))
        (sbRet 0))
      (sbRet 0))
    (sbRet 0)

/-- Clocked uniform decidability of `bmCovPadPacket` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem bmCovPad_inBM_P : InBM_P bmCovPadPacket := by
  obtain ⟨p_ct, c_ct, k_ct, hp_ct⟩ := computesTableBool_inBM_P
  let K := k_ct + 1
  let C := cleanSimConst p_ct c_ct k_ct * 4 ^ K + 200
  refine sb_poly (by omega : 0 < 18) (sbCovPad p_ct c_ct k_ct) bmCovPadPacket C K fun pkt => ?_
  let st0 : SBState 18 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 18, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ K := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ K by dsimp only [K]; omega)
    rwa [Nat.pow_one] at this
  have hC200 : 200 * (pkt.length + 2) ^ K ≤ C * (pkt.length + 2) ^ K :=
    Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [bmCovPadPacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 18 0 11 12 17
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 17 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨a, w⟩
      have hp1_eq : pkt = pairProof a w := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * a.length + w.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 18 0 11 12 17
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a w st0 hp1_eq (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 17 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 a) 12 w
      cases hu2 : unpackPairProof a with
      | none =>
          simp only [bmCovPadPacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 18 11 13 14 17
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            a s1 (by simp [s1]) (by simp [s1, hst0 13 (by decide)])
            (by simp [s1, hst0 14 (by decide)]) (by simp [s1, hst0 17 (by decide)]) hu2
          exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
      | some p2 =>
          rcases p2 with ⟨uM, T'⟩
          have hp2_eq : a = pairProof uM T' := unpackPairProof_sound hu2
          have hp2_len : a.length = 2 * uM.length + T'.length + 1 := by
            rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          have e2 := @sb_unpackPair_some 18 11 13 14 17
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            uM T' s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 13 (by decide)])
            (by simp [s1, hst0 14 (by decide)]) (by simp [s1, hst0 17 (by decide)])
          rw [← hp2_eq] at e2
          let s2 := sbUpd (sbUpd (sbUpd s1 11 []) 13 uM) 14 T'
          cases hu3 : unpackPairProof w with
          | none =>
              simp only [bmCovPadPacket, hu1, hu2, hu3, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨s3, e3, _⟩ := @sb_unpackPair_none 18 12 15 16 17
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                w s2 (by simp [s2, s1]) (by simp [s2, s1, hst0 15 (by decide)])
                (by simp [s2, s1, hst0 16 (by decide)]) (by simp [s2, s1, hst0 17 (by decide)]) hu3
              exact ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (0 : Fin 2) s3))))
                (by omega)⟩
          | some p3 =>
              rcases p3 with ⟨xs, pad⟩
              have hp3_eq : w = pairProof xs pad := unpackPairProof_sound hu3
              have hp3_len : w.length = 2 * xs.length + pad.length + 1 := by
                rw [hp3_eq]; simp [pairProof, SATCertificate.unary_length]; omega
              simp only [bmCovPadPacket, hu1, hu2, hu3]
              have e3 := @sb_unpackPair_some 18 12 15 16 17
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                xs pad s2 (by simp [s2, s1, hp3_eq]) (by simp [s2, s1, hst0 15 (by decide)])
                (by simp [s2, s1, hst0 16 (by decide)]) (by simp [s2, s1, hst0 17 (by decide)])
              rw [← hp3_eq] at e3
              let s3 := sbUpd (sbUpd (sbUpd s2 12 []) 15 xs) 16 pad
              have ePk1 := @sb_packPair 18 15 14 11 17
                (by decide) (by decide) (by decide) (by decide) (by decide) s3
                (by simp [s3, s2, s1, hst0 17 (by decide)])
              rw [show s3 15 = xs by simp [s3], show s3 14 = T' by simp [s3, s2],
                show s3 11 = [] by simp [s3, s2], List.append_nil] at ePk1
              let s4 := sbUpd s3 11 (pairProof xs T')
              have ePk2 := @sb_packPair 18 13 11 0 17
                (by decide) (by decide) (by decide) (by decide) (by decide) s4
                (by simp [s4, s3, s2, s1, hst0 17 (by decide)])
              rw [show s4 13 = uM by simp [s4, s3, s2],
                show s4 11 = pairProof xs T' from sbUpd_self _ _ _,
                show s4 0 = [] by simp [s4, s3, s2, s1], List.append_nil] at ePk2
              let tup := bmTuple3 uM xs T'
              let s5 := sbUpd s4 0 tup
              have eSim := @sb_cleanSim p_ct c_ct k_ct 7 false tup s5 (sbUpd_self _ _ _)
                (fun i h1i h10 => by
                  dsimp only [s5, s4, s3, s2, s1]
                  repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hst0 i (by omega))
              dsimp only at eSim
              rw [hp_ct tup] at eSim
              have hxor : ((some (computesTableBoolPacket tup) == some true) ^^ false) =
                  computesTableBoolPacket tup := by
                cases computesTableBoolPacket tup <;> rfl
              rw [hxor] at eSim
              have htup_len : tup.length + 2 ≤ 4 * (pkt.length + 2) := by
                have : tup.length = 2 * uM.length + (2 * xs.length + T'.length + 1) + 1 := by
                  simp [tup, bmTuple3, pairProof, SATCertificate.unary_length]; omega
                omega
              have hpowT : (tup.length + 2) ^ K ≤ 4 ^ K * (pkt.length + 2) ^ K := by
                calc (tup.length + 2) ^ K ≤ (4 * (pkt.length + 2)) ^ K := Nat.pow_le_pow_left htup_len K
                  _ = 4 ^ K * (pkt.length + 2) ^ K := Nat.mul_pow _ _ _
              have hSimBd : cleanSimConst p_ct c_ct k_ct * (tup.length + 2) ^ (k_ct + 1) ≤
                  cleanSimConst p_ct c_ct k_ct * 4 ^ K * (pkt.length + 2) ^ K := by
                have := Nat.mul_le_mul_left (cleanSimConst p_ct c_ct k_ct) hpowT
                rwa [← Nat.mul_assoc] at this
              have hCsplit : C * (pkt.length + 2) ^ K =
                  cleanSimConst p_ct c_ct k_ct * 4 ^ K * (pkt.length + 2) ^ K +
                  200 * (pkt.length + 2) ^ K := by dsimp only [C]; ring
              have hplen : (pairProof xs T').length = 2 * xs.length + T'.length + 1 := by
                simp [pairProof, SATCertificate.unary_length]; omega
              exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                (sb_seq1 ePk1 (sb_seq1 ePk2 eSim))))) (by omega)⟩

/-- Fixed input prefix `unary |A| ++ A` where `A = pairProof (unary m) T'`, so appending any
witness `w` produces `pairProof A w` directly. -/
def bmCovInputWord (m : Nat) (T' : Word) : Word :=
  pairProof (pairProof (SATCertificate.unary m) T') []

/-- Exact `pairProof` identity when appending a witness `w` to `bmCovInputWord m T'`. -/
theorem bmCovInputWord_append (m : Nat) (T' w : Word) :
    bmCovInputWord m T' ++ w = pairProof (pairProof (SATCertificate.unary m) T') w := by
  simp [bmCovInputWord, pairProof, List.append_assoc]

/-- Exact bit length of `bmCovInputWord m T'`. -/
theorem bmCovInputWord_length (m : Nat) (T' : Word) :
    (bmCovInputWord m T').length = 4 * m + 2 * T'.length + 7 := by
  simp [bmCovInputWord, pairProof, SATCertificate.unary_length]; omega

/-- Polynomial clock bound `c_cov * (|bmCovInputWord m T'| + (2 * S + 2) + 2) ^ k_cov` for the
Cook–Levin table-coverage tableau. -/
def bmCovClock (c_cov k_cov m S : Nat) (T' : Word) : Nat :=
  c_cov * ((bmCovInputWord m T').length + (2 * S + 2) + 2) ^ k_cov

/-- Exact Cook–Levin propositional formula checking whether truth table `T'` is computed by some
circuit of bit-length `≤ S` on `m` inputs. -/
def bmCovFormula (p_cov : Program) (c_cov k_cov m S : Nat) (T' : Word) :=
  bmTableauFormula p_cov (bmCovInputWord m T') (2 * S + 2) (bmCovClock c_cov k_cov m S T')

/-- Encoded word `bmTableauWord` corresponding bit-for-bit to `bmCovFormula`. -/
def bmCovFormulaWord (p_cov : Program) (c_cov k_cov m S : Nat) (T' : Word) : Word :=
  bmTableauWord p_cov (bmCovInputWord m T') (2 * S + 2) (bmCovClock c_cov k_cov m S T')

/-- Bit-for-bit equality `bmCovFormulaWord = SATCertificate.encodeFormula bmCovFormula`. -/
theorem bmCovFormulaWord_eq (p_cov : Program) (c_cov k_cov m S : Nat) (T' : Word) :
    bmCovFormulaWord p_cov c_cov k_cov m S T' =
      SATCertificate.encodeFormula (bmCovFormula p_cov c_cov k_cov m S T') :=
  bmTableauWord_eq p_cov (bmCovInputWord m T') (2 * S + 2) (bmCovClock c_cov k_cov m S T')

/-- **Exact Soundness and Completeness of `bmCovFormula` (`[propext, Quot.sound]`):**
Whenever `p_cov` decides `bmCovPadPacket` in clock `c_cov * (|w| + 2) ^ k_cov`,
`bmCovFormula p_cov c_cov k_cov m S T'` is satisfiable iff `T' ∈ KannanTheorem.coveredTables m S`. -/
theorem bmCovFormula_satisfiable_iff {p_cov : Program} {c_cov k_cov : Nat}
    (hp_cov : ∀ w : Word, bmEvaluate p_cov w (c_cov * (w.length + 2) ^ k_cov) =
      some (bmCovPadPacket w))
    (m S : Nat) (T' : Word) :
    FiniteSearch.Satisfiable (bmCovFormula p_cov c_cov k_cov m S T') ↔
      T' ∈ ConstructiveKarpLipton.coveredTables m S := by
  rw [bmCovFormula, satisfiable_bmTableauFormula_iff,
    KannanTheorem.mem_coveredTables_iff_computesTableBool]
  constructor
  · rintro ⟨w, hw_len, hev⟩
    rw [← bmEvaluate_eq_evaluate] at hev
    have hclk : bmCovClock c_cov k_cov m S T' =
        c_cov * ((bmCovInputWord m T' ++ w).length + 2) ^ k_cov := by
      simp [bmCovClock, List.length_append, hw_len]
    rw [hclk, hp_cov] at hev
    have hpad : bmCovPadPacket (bmCovInputWord m T' ++ w) = true := Option.some.inj hev
    rw [bmCovInputWord_append] at hpad
    simp only [bmCovPadPacket, OptimalProofSystems.unpackPairProof_pairProof] at hpad
    cases huw : unpackPairProof w with
    | none => simp [huw] at hpad
    | some p =>
        rcases p with ⟨xs, pad⟩
        simp only [huw, computesTableBoolPacket_bmTuple3] at hpad
        have hw_eq : w = pairProof xs pad := unpackPairProof_sound huw
        have hxs_le : xs.length ≤ S := by
          have : w.length = 2 * xs.length + pad.length + 1 := by
            rw [hw_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          omega
        exact ⟨xs, hxs_le, hpad⟩
  · rintro ⟨xs, hxs_le, hct⟩
    let pad := List.replicate (2 * S + 1 - 2 * xs.length) false
    let w := pairProof xs pad
    have hw_len : w.length = 2 * S + 2 := by
      simp [w, pad, pairProof, SATCertificate.unary_length]; omega
    refine ⟨w, hw_len, ?_⟩
    rw [← bmEvaluate_eq_evaluate]
    have hclk : bmCovClock c_cov k_cov m S T' =
        c_cov * ((bmCovInputWord m T' ++ w).length + 2) ^ k_cov := by
      simp [bmCovClock, List.length_append, hw_len]
    rw [hclk, hp_cov, bmCovInputWord_append]
    simp [bmCovPadPacket, w, OptimalProofSystems.unpackPairProof_pairProof,
      computesTableBoolPacket_bmTuple3, hct]

/-- Uniform polynomial constant bounding `|(bmCovFormulaWord p_cov c_cov k_cov m S T')|` as a
function of `(S + 2) ^ (bmCovMaxExp k_cov)` whenever `m ≤ 2 * S + 1` and `|T'| ≤ 2 * S + 1`. -/
def bmCovMaxConst (p_cov : Program) (c_cov k_cov : Nat) : Nat :=
  15000 * (bmTabQ p_cov + 4) ^ 2 * ((c_cov + 1) * 16 ^ k_cov + 16) ^ 4

/-- Uniform polynomial exponent `4 * max k_cov 1` for `bmCovFormulaWord_length_le`. -/
def bmCovMaxExp (k_cov : Nat) : Nat :=
  4 * max k_cov 1

/-- Explicit polynomial length bound on `bmCovFormulaWord` whenever `m ≤ 2 * S + 1` and
`|T'| ≤ 2 * S + 1`. -/
theorem bmCovFormulaWord_length_le (p_cov : Program) (c_cov k_cov m S : Nat) (T' : Word)
    (hm : m ≤ 2 * S + 1) (hT : T'.length ≤ 2 * S + 1) :
    (bmCovFormulaWord p_cov c_cov k_cov m S T').length ≤
      bmCovMaxConst p_cov c_cov k_cov * (S + 2) ^ bmCovMaxExp k_cov := by
  have hin : (bmCovInputWord m T').length + (2 * S + 2) + 2 ≤ 16 * (S + 2) := by
    rw [bmCovInputWord_length]; omega
  have h1p : 1 ≤ (S + 2) ^ max k_cov 1 := Nat.one_le_pow _ _ (by omega)
  have hpk : (S + 2) ^ k_cov ≤ (S + 2) ^ max k_cov 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hp1 : S + 2 ≤ (S + 2) ^ max k_cov 1 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ S + 2) (le_max_right k_cov 1)
    rwa [Nat.pow_one] at this
  have hclk : bmCovClock c_cov k_cov m S T' ≤
      (c_cov + 1) * 16 ^ k_cov * (S + 2) ^ max k_cov 1 := by
    dsimp only [bmCovClock]
    calc c_cov * ((bmCovInputWord m T').length + (2 * S + 2) + 2) ^ k_cov
        ≤ (c_cov + 1) * (16 * (S + 2)) ^ k_cov :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hin k_cov)
      _ = (c_cov + 1) * (16 ^ k_cov * (S + 2) ^ k_cov) := by rw [Nat.mul_pow]
      _ = (c_cov + 1) * 16 ^ k_cov * (S + 2) ^ k_cov := by rw [← Nat.mul_assoc]
      _ ≤ (c_cov + 1) * 16 ^ k_cov * (S + 2) ^ max k_cov 1 := Nat.mul_le_mul_left _ hpk
  have hsum : bmCovClock c_cov k_cov m S T' + (bmCovInputWord m T').length + (2 * S + 2) + 2 ≤
      ((c_cov + 1) * 16 ^ k_cov + 16) * (S + 2) ^ max k_cov 1 := by
    have h16 : 16 * (S + 2) ≤ 16 * (S + 2) ^ max k_cov 1 := Nat.mul_le_mul_left 16 hp1
    rw [Nat.add_mul]; omega
  have hpow4 : (bmCovClock c_cov k_cov m S T' + (bmCovInputWord m T').length + (2 * S + 2) + 2) ^ 4 ≤
      ((c_cov + 1) * 16 ^ k_cov + 16) ^ 4 * (S + 2) ^ bmCovMaxExp k_cov := by
    calc _ ≤ (((c_cov + 1) * 16 ^ k_cov + 16) * (S + 2) ^ max k_cov 1) ^ 4 :=
          Nat.pow_le_pow_left hsum 4
      _ = ((c_cov + 1) * 16 ^ k_cov + 16) ^ 4 * ((S + 2) ^ max k_cov 1) ^ 4 := by rw [Nat.mul_pow]
      _ = ((c_cov + 1) * 16 ^ k_cov + 16) ^ 4 * (S + 2) ^ bmCovMaxExp k_cov := by
          rw [← Nat.pow_mul, bmCovMaxExp, Nat.mul_comm (max k_cov 1) 4]
  calc (bmCovFormulaWord p_cov c_cov k_cov m S T').length
      ≤ 15000 * (bmTabQ p_cov + 4) ^ 2 *
          (bmCovClock c_cov k_cov m S T' + (bmCovInputWord m T').length + (2 * S + 2) + 2) ^ 4 :=
        bmTableauWord_length_le p_cov _ _ _
    _ ≤ 15000 * (bmTabQ p_cov + 4) ^ 2 *
          (((c_cov + 1) * 16 ^ k_cov + 16) ^ 4 * (S + 2) ^ bmCovMaxExp k_cov) :=
        Nat.mul_le_mul_left _ hpow4
    _ = bmCovMaxConst p_cov c_cov k_cov * (S + 2) ^ bmCovMaxExp k_cov := by
        dsimp only [bmCovMaxConst]; rw [← Nat.mul_assoc]

/-- Packet verifier for Cook–Levin table-coverage self-reduction: unpacks `bmTuple4 wM wS T' cPkt`
and evaluates `bmSelfReduceEval cPkt (bmCovFormulaWord p_cov c_cov k_cov wM.length wS.length T')`. -/
def bmCovSelfReducePacket (p_cov : Program) (c_cov k_cov : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (wM, r1) =>
      match unpackPairProof r1 with
      | none => false
      | some (wS, r2) =>
          match unpackPairProof r2 with
          | none => false
          | some (T', cPkt) =>
              bmSelfReduceEval cPkt (bmCovFormulaWord p_cov c_cov k_cov wM.length wS.length T')

/-- Simplification lemma for `bmCovSelfReducePacket` on a well-formed 4-tuple. -/
@[simp] theorem bmCovSelfReducePacket_bmTuple4 (p_cov : Program) (c_cov k_cov : Nat)
    (wM wS T' cPkt : Word) :
    bmCovSelfReducePacket p_cov c_cov k_cov (bmTuple4 wM wS T' cPkt) =
      bmSelfReduceEval cPkt (bmCovFormulaWord p_cov c_cov k_cov wM.length wS.length T') := by
  simp [bmCovSelfReducePacket, bmTuple4, OptimalProofSystems.unpackPairProof_pairProof]

private def sbCovBuildInputs (c_cov k_cov : Nat) : StackBlock 32 1 :=
  -- Pre: r12 = wM, r13 = wS, r14 = T', r15..r23 = [].
  -- Post: r12..r15 = [], r16 = bmCovInputWord |wM| T', r17 = 1^(2*|wS|+2), r18 = 1^T_clock, r19..r23 = [].
  sbSeq1 (sbPushLenOnes 32 12 19 20)
    (sbSeq1 (sbClear 32 12)
      (sbSeq1 (sbPushBottom 32 19 20 false)
        (sbSeq1 (sbPackPair 32 19 14 21 20)
          (sbSeq1 (sbClear 32 19)
            (sbSeq1 (sbClear 32 14)
              (sbSeq1 (sbPackPair 32 21 15 16 20)
                (sbSeq1 (sbClear 32 21)
                  (sbSeq1 (sbPushLenOnes 32 13 17 20)
                    (sbSeq1 (sbPushLenOnes 32 13 17 20)
                      (sbSeq1 (sbClear 32 13)
                        (sbSeq1 (.push 17 true)
                          (sbSeq1 (.push 17 true)
                            (sbSeq1 (sbPushLenOnes 32 16 19 20)
                              (sbSeq1 (sbPushLenOnes 32 17 19 20)
                                (sbSeq1 (.push 19 true)
                                  (sbSeq1 (.push 19 true)
                                    (sbSeq1 (sbUnaryPowConst 32 k_cov 19 21 20 22)
                                      (sbSeq1 (sbUnaryScaleConst 32 c_cov 21 18 20)
                                        (sbSeq1 (sbClear 32 19)
                                          (sbClear 32 21))))))))))))))))))))

private theorem sb_covBuildInputs (c_cov k_cov : Nat) (st : SBState 32)
    (h15 : st 15 = []) (h16 : st 16 = []) (h17 : st 17 = []) (h18 : st 18 = [])
    (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) (h22 : st 22 = []) :
    let m := (st 12).length
    let S := (st 13).length
    let T' := st 14
    let xIn := bmCovInputWord m T'
    let L := xIn.length + (2 * S + 2) + 2
    let Tclk := bmCovClock c_cov k_cov m S T'
    SB (sbCovBuildInputs c_cov k_cov) st 0
      (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 12 []) 13 []) 14 [])
        16 xIn) 17 (List.replicate (2 * S + 2) true)) 18 (List.replicate Tclk true))
      ((k_cov + 1) * (L ^ k_cov * (7 * L + 14) + 5) + c_cov * (7 * L ^ k_cov + 7) +
        2 * L ^ k_cov + 200 * (m + S + T'.length + 2)) := by
  intro m S T' xIn L Tclk
  have e1 := @sb_pushLenOnes 32 12 19 20 (by decide) (by decide) (by decide) st h20
  rw [h19, List.append_nil] at e1
  let s1 := sbUpd st 19 (List.replicate m true)
  have e2 := sb_clear 12 s1
  rw [show s1 12 = st 12 by simp [s1]] at e2
  let s2 := sbUpd s1 12 []
  have e3 := @sb_pushBottom 32 19 20 (by decide) false s2 (by simp [s2, s1, h20])
  rw [show s2 19 = List.replicate m true by simp [s2, s1], List.length_replicate] at e3
  let s3 := sbUpd s2 19 (SATCertificate.unary m)
  have e4 := @sb_packPair 32 19 14 21 20
    (by decide) (by decide) (by decide) (by decide) (by decide) s3 (by simp [s3, s2, s1, h20])
  rw [show s3 19 = SATCertificate.unary m from sbUpd_self _ _ _,
    show s3 14 = T' by simp [s3, s2, s1, T'], show s3 21 = [] by simp [s3, s2, s1, h21],
    List.append_nil] at e4
  let A := pairProof (SATCertificate.unary m) T'
  let s4 := sbUpd s3 21 A
  have e5 := sb_clear 19 s4
  rw [show s4 19 = SATCertificate.unary m by simp [s4, s3]] at e5
  let s5 := sbUpd s4 19 []
  have e6 := sb_clear 14 s5
  rw [show s5 14 = T' by simp [s5, s4, s3, s2, s1, T']] at e6
  let s6 := sbUpd s5 14 []
  have e7 := @sb_packPair 32 21 15 16 20
    (by decide) (by decide) (by decide) (by decide) (by decide) s6
    (by simp [s6, s5, s4, s3, s2, s1, h20])
  rw [show s6 21 = A by simp [s6, s5, s4], show s6 15 = [] by simp [s6, s5, s4, s3, s2, s1, h15],
    show s6 16 = [] by simp [s6, s5, s4, s3, s2, s1, h16], List.length_nil, List.append_nil] at e7
  let s7 := sbUpd s6 16 xIn
  have e8 := sb_clear 21 s7
  rw [show s7 21 = A by simp [s7, s6, s5, s4]] at e8
  let s8 := sbUpd s7 21 []
  have e9 := @sb_pushLenOnes 32 13 17 20 (by decide) (by decide) (by decide) s8
    (by simp [s8, s7, s6, s5, s4, s3, s2, s1, h20])
  rw [show s8 13 = st 13 by simp [s8, s7, s6, s5, s4, s3, s2, s1],
    show s8 17 = [] by simp [s8, s7, s6, s5, s4, s3, s2, s1, h17], List.append_nil] at e9
  let s9 := sbUpd s8 17 (List.replicate S true)
  have e10 := @sb_pushLenOnes 32 13 17 20 (by decide) (by decide) (by decide) s9
    (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, h20])
  rw [show s9 13 = st 13 by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1],
    show s9 17 = List.replicate S true from sbUpd_self _ _ _,
    ← List.replicate_add] at e10
  let s10 := sbUpd s9 17 (List.replicate (S + S) true)
  have e11 := sb_clear 13 s10
  rw [show s10 13 = st 13 by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]] at e11
  let s11 := sbUpd s10 13 []
  have e12 := sb_push (k := 32) 17 true s11
  rw [show s11 17 = List.replicate (S + S) true by simp [s11, s10]] at e12
  let s12 := sbUpd s11 17 (true :: List.replicate (S + S) true)
  have e13 := sb_push (k := 32) 17 true s12
  rw [show s12 17 = true :: List.replicate (S + S) true from sbUpd_self _ _ _,
    show true :: true :: List.replicate (S + S) true = List.replicate (2 * S + 2) true by
      rw [show 2 * S + 2 = (S + S) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]] at e13
  let s13 := sbUpd s12 17 (List.replicate (2 * S + 2) true)
  have e14 := @sb_pushLenOnes 32 16 19 20 (by decide) (by decide) (by decide) s13
    (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h20])
  rw [show s13 16 = xIn by simp [s13, s12, s11, s10, s9, s8, s7],
    show s13 19 = [] by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5], List.append_nil] at e14
  let s14 := sbUpd s13 19 (List.replicate xIn.length true)
  have e15 := @sb_pushLenOnes 32 17 19 20 (by decide) (by decide) (by decide) s14
    (by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h20])
  rw [show s14 17 = List.replicate (2 * S + 2) true by simp [s14, s13],
    show s14 19 = List.replicate xIn.length true from sbUpd_self _ _ _,
    List.length_replicate, ← List.replicate_add] at e15
  let s15 := sbUpd s14 19 (List.replicate ((2 * S + 2) + xIn.length) true)
  have e16 := sb_push (k := 32) 19 true s15
  rw [show s15 19 = List.replicate ((2 * S + 2) + xIn.length) true from sbUpd_self _ _ _] at e16
  let s16 := sbUpd s15 19 (true :: List.replicate ((2 * S + 2) + xIn.length) true)
  have e17 := sb_push (k := 32) 19 true s16
  rw [show s16 19 = true :: List.replicate ((2 * S + 2) + xIn.length) true from sbUpd_self _ _ _,
    show true :: true :: List.replicate ((2 * S + 2) + xIn.length) true = List.replicate L true by
      rw [show L = ((2 * S + 2) + xIn.length) + 1 + 1 by dsimp only [L]; omega,
        List.replicate_succ, List.replicate_succ]] at e17
  let s17 := sbUpd s16 19 (List.replicate L true)
  have e18 := @sb_unaryPowConst 32 k_cov 19 21 20 22
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s17
    (by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8])
    (by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h20])
    (by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h22])
    (by simp [s17, L])
  rw [show s17 19 = List.replicate L true from sbUpd_self _ _ _, List.length_replicate] at e18
  let s18 := sbUpd s17 21 (List.replicate (L ^ k_cov) true)
  have e19 := @sb_unaryScaleConst 32 c_cov 21 18 20
    (by decide) (by decide) (by decide) s18
    (by simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h20])
  rw [show s18 21 = List.replicate (L ^ k_cov) true from sbUpd_self _ _ _, List.length_replicate,
    show s18 18 = [] by
      simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, h18],
    List.append_nil] at e19
  let s19 := sbUpd s18 18 (List.replicate Tclk true)
  have e20 := sb_clear 19 s19
  rw [show s19 19 = List.replicate L true by simp [s19, s18, s17], List.length_replicate] at e20
  let s20 := sbUpd s19 19 []
  have e21 := sb_clear 21 s20
  rw [show s20 21 = List.replicate (L ^ k_cov) true by simp [s20, s19, s18],
    List.length_replicate] at e21
  have hfin : sbUpd s20 21 [] =
      sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 12 []) 13 []) 14 [])
        16 xIn) 17 (List.replicate (2 * S + 2) true)) 18 (List.replicate Tclk true) := by
    funext r; dsimp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5,
      s4, s3, s2, s1, sbUpd]
    by_cases h21r : r = 21; · subst h21r; simp [h21]
    by_cases h19r : r = 19; · subst h19r; simp [h21r, h19]
    by_cases h18r : r = 18; · subst h18r; simp [h21r, h19r]
    by_cases h17r : r = 17; · subst h17r; simp [h21r, h19r, h18r]
    by_cases h16r : r = 16; · subst h16r; simp [h21r, h19r, h18r, h17r]
    by_cases h14r : r = 14; · subst h14r; simp [h21r, h19r, h18r, h17r, h16r]
    by_cases h13r : r = 13; · subst h13r; simp [h21r, h19r, h18r, h17r, h16r, h14r]
    by_cases h12r : r = 12; · subst h12r; simp [h21r, h19r, h18r, h17r, h16r, h14r, h13r]
    simp [h21r, h19r, h18r, h17r, h16r, h14r, h13r, h12r]
  rw [hfin] at e21
  have hAlen : A.length = 2 * (m + 1) + T'.length + 1 := by
    simp [A, pairProof, SATCertificate.unary_length]; omega
  have hxIn_len : xIn.length = 4 * m + 2 * T'.length + 7 := bmCovInputWord_length m T'
  have hul : (SATCertificate.unary m).length = m + 1 := SATCertificate.unary_length m
  exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6
    (sb_seq1 e7 (sb_seq1 e8 (sb_seq1 e9 (sb_seq1 e10 (sb_seq1 e11 (sb_seq1 e12 (sb_seq1 e13
      (sb_seq1 e14 (sb_seq1 e15 (sb_seq1 e16 (sb_seq1 e17 (sb_seq1 e18 (sb_seq1 e19
        (sb_seq1 e20 e21)))))))))))))))))))) (by omega)

private def sbCovSelfReduce (p_cov : Program) (c_cov k_cov : Nat)
    (p_sr : Program) (c_sr k_sr : Nat) : StackBlock 32 2 :=
  sbSeq2 (sbUnpackPair 32 0 12 18 23)
    (sbSeq2 (sbUnpackPair 32 18 13 19 23)
      (sbSeq2 (sbUnpackPair 32 19 14 11 23)
        (sbSeq1 (sbCovBuildInputs c_cov k_cov)
          (sbSeq1 (sbShiftBlock 16 (by decide : 16 + 16 ≤ 32) (sbCompileTableau p_cov))
            (sbSeq1 (sbPackPair 32 11 16 0 17)
              (sbSeq1 (sbClear 32 11)
                (sbSeq1 (sbClear 32 16)
                  (sbCleanSim p_sr c_sr k_sr 21 false))))))
        (sbRet 0))
      (sbRet 0))
    (sbRet 0)

private theorem covSR_arith (p_cov : Program) (c_cov k_cov c_tab : Nat)
    (p_sr : Program) (c_sr k_sr : Nat) (pktLen m S Tlen cLen : Nat)
    (hsum : m + S + Tlen + cLen ≤ pktLen) :
    let xInLen := 4 * m + 2 * Tlen + 7
    let L := xInLen + (2 * S + 2) + 2
    let Tclk := c_cov * L ^ k_cov
    let A := 10 * (c_cov + 1) * 10 ^ k_cov + 40
    let Q := bmTabQ p_cov
    let B_w := 15000 * (Q + 4) ^ 2 * A ^ 4 + 10
    let Km := max (5 * max k_cov 1) (4 * max k_cov 1 * (k_sr + 1)) + 1
    let C_tot := cleanSimConst p_sr c_sr k_sr * B_w ^ (k_sr + 1) +
      c_tab * A ^ 5 + 100 * B_w + (k_cov + 1) * 30 * 10 ^ (k_cov + 1) +
      14 * c_cov * 10 ^ k_cov + 1000
    (k_cov + 1) * (L ^ k_cov * (7 * L + 14) + 5) + c_cov * (7 * L ^ k_cov + 7) +
      2 * L ^ k_cov + 200 * (m + S + Tlen + 2) +
      c_tab * (xInLen + (2 * S + 2) + Tclk + 2) ^ 5 +
      16 * cLen + 10 * (15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4) +
      cleanSimConst p_sr c_sr k_sr *
        (2 * cLen + 15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4 + 3) ^ (k_sr + 1) +
      50 * (pktLen + 2) ≤
      C_tot * (pktLen + 2) ^ Km := by
  intro xInLen L Tclk A Q B_w Km C_tot
  set P := pktLen + 2
  set K1 := max k_cov 1
  have hL_le : L ≤ 10 * P := by dsimp only [L, xInLen, P]; omega
  have h1P : 1 ≤ P ^ K1 := Nat.one_le_pow _ _ (by omega)
  have h1Km : 1 ≤ P ^ Km := Nat.one_le_pow _ _ (by omega)
  have hP_K1 : P ≤ P ^ K1 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ P) (le_max_right k_cov 1)
    rwa [Nat.pow_one] at this
  have hP_Km : P ≤ P ^ Km := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ P) (show 1 ≤ Km by dsimp only [Km]; omega)
    rwa [Nat.pow_one] at this
  have hLk_le : L ^ k_cov ≤ 10 ^ k_cov * P ^ K1 := by
    calc L ^ k_cov ≤ (10 * P) ^ k_cov := Nat.pow_le_pow_left hL_le k_cov
      _ = 10 ^ k_cov * P ^ k_cov := Nat.mul_pow _ _ _
      _ ≤ 10 ^ k_cov * P ^ K1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hLk_Km : L ^ k_cov ≤ 10 ^ k_cov * P ^ Km :=
    le_trans hLk_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by dsimp only [Km, K1]; omega)))
  have hLk1_le : L ^ k_cov * L ≤ 10 ^ (k_cov + 1) * P ^ Km := by
    have hK2 : K1 + 1 ≤ Km := by dsimp only [Km, K1]; omega
    calc L ^ k_cov * L ≤ (10 ^ k_cov * P ^ K1) * (10 * P) := Nat.mul_le_mul hLk_le hL_le
      _ = (10 ^ k_cov * 10) * (P ^ K1 * P) := by ring
      _ = 10 ^ (k_cov + 1) * P ^ (K1 + 1) := by rw [← Nat.pow_succ, ← Nat.pow_succ]
      _ ≤ 10 ^ (k_cov + 1) * P ^ Km := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hK2)
  have h10k : 10 ^ k_cov ≤ 10 ^ (k_cov + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h10k_pos : 1 ≤ 10 ^ (k_cov + 1) := Nat.one_le_pow _ _ (by decide)
  have hPowStep : (k_cov + 1) * (L ^ k_cov * (7 * L + 14) + 5) ≤
      (k_cov + 1) * 30 * 10 ^ (k_cov + 1) * P ^ Km := by
    have hinner : L ^ k_cov * (7 * L + 14) + 5 ≤ 30 * 10 ^ (k_cov + 1) * P ^ Km := by
      have hmul : L ^ k_cov * (7 * L + 14) = 7 * (L ^ k_cov * L) + 14 * L ^ k_cov := by ring
      have h14 : 14 * L ^ k_cov ≤ 14 * 10 ^ (k_cov + 1) * P ^ Km := by
        calc 14 * L ^ k_cov ≤ 14 * (10 ^ k_cov * P ^ Km) := Nat.mul_le_mul_left 14 hLk_Km
          _ = 14 * 10 ^ k_cov * P ^ Km := by rw [← Nat.mul_assoc]
          _ ≤ 14 * 10 ^ (k_cov + 1) * P ^ Km := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 14 h10k)
      have h10P : 1 ≤ 10 ^ (k_cov + 1) * P ^ Km := Nat.mul_le_mul h10k_pos h1Km
      have h30 : 30 * 10 ^ (k_cov + 1) * P ^ Km =
          7 * (10 ^ (k_cov + 1) * P ^ Km) + 14 * 10 ^ (k_cov + 1) * P ^ Km +
          9 * (10 ^ (k_cov + 1) * P ^ Km) := by ring
      omega
    calc (k_cov + 1) * (L ^ k_cov * (7 * L + 14) + 5)
        ≤ (k_cov + 1) * (30 * 10 ^ (k_cov + 1) * P ^ Km) := Nat.mul_le_mul_left _ hinner
      _ = (k_cov + 1) * 30 * 10 ^ (k_cov + 1) * P ^ Km := by ring
  have hScStep : c_cov * (7 * L ^ k_cov + 7) ≤ 14 * c_cov * 10 ^ k_cov * P ^ Km := by
    have h10_pos : 1 ≤ 10 ^ k_cov := Nat.one_le_pow _ _ (by decide)
    have h1 : 7 * L ^ k_cov + 7 ≤ 14 * (10 ^ k_cov * P ^ Km) := by
      have : 1 ≤ 10 ^ k_cov * P ^ Km := Nat.mul_le_mul h10_pos h1Km
      omega
    calc c_cov * (7 * L ^ k_cov + 7) ≤ c_cov * (14 * (10 ^ k_cov * P ^ Km)) := Nat.mul_le_mul_left _ h1
      _ = 14 * c_cov * 10 ^ k_cov * P ^ Km := by ring
  have hTclk_le : Tclk ≤ (c_cov + 1) * 10 ^ k_cov * P ^ K1 := by
    dsimp only [Tclk]
    calc c_cov * L ^ k_cov ≤ (c_cov + 1) * (10 ^ k_cov * P ^ K1) := Nat.mul_le_mul (by omega) hLk_le
      _ = (c_cov + 1) * 10 ^ k_cov * P ^ K1 := by rw [← Nat.mul_assoc]
  have hSbase : xInLen + (2 * S + 2) + Tclk + 2 ≤ A * P ^ K1 := by
    have hA_eq : A * P ^ K1 = 10 * ((c_cov + 1) * 10 ^ k_cov * P ^ K1) + 40 * P ^ K1 := by
      dsimp only [A]; ring
    have h10P : 10 * P ≤ 40 * P ^ K1 := by omega
    dsimp only [L] at hL_le; omega
  have hTab5 : c_tab * (xInLen + (2 * S + 2) + Tclk + 2) ^ 5 ≤ c_tab * A ^ 5 * P ^ Km := by
    have h5 : (xInLen + (2 * S + 2) + Tclk + 2) ^ 5 ≤ A ^ 5 * P ^ Km := by
      calc _ ≤ (A * P ^ K1) ^ 5 := Nat.pow_le_pow_left hSbase 5
        _ = A ^ 5 * (P ^ K1) ^ 5 := Nat.mul_pow _ _ _
        _ = A ^ 5 * P ^ (K1 * 5) := by rw [← Nat.pow_mul]
        _ ≤ A ^ 5 * P ^ Km := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by dsimp only [Km, K1]; omega))
    calc c_tab * (xInLen + (2 * S + 2) + Tclk + 2) ^ 5 ≤ c_tab * (A ^ 5 * P ^ Km) :=
          Nat.mul_le_mul_left _ h5
      _ = c_tab * A ^ 5 * P ^ Km := by rw [← Nat.mul_assoc]
  have hW4 : 15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4 ≤
      15000 * (Q + 4) ^ 2 * A ^ 4 * P ^ (4 * K1) := by
    have hcomm : Tclk + xInLen + (2 * S + 2) + 2 = xInLen + (2 * S + 2) + Tclk + 2 := by omega
    rw [hcomm]
    have h4 : (xInLen + (2 * S + 2) + Tclk + 2) ^ 4 ≤ A ^ 4 * P ^ (4 * K1) := by
      calc _ ≤ (A * P ^ K1) ^ 4 := Nat.pow_le_pow_left hSbase 4
        _ = A ^ 4 * (P ^ K1) ^ 4 := Nat.mul_pow _ _ _
        _ = A ^ 4 * P ^ (4 * K1) := by rw [← Nat.pow_mul, Nat.mul_comm K1 4]
    calc _ ≤ 15000 * (Q + 4) ^ 2 * (A ^ 4 * P ^ (4 * K1)) := Nat.mul_le_mul_left _ h4
      _ = 15000 * (Q + 4) ^ 2 * A ^ 4 * P ^ (4 * K1) := by rw [← Nat.mul_assoc]
  have hP_4K1 : P ≤ P ^ (4 * K1) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ P) (show 1 ≤ 4 * K1 by dsimp only [K1]; omega)
    rwa [Nat.pow_one] at this
  have hArg : 2 * cLen + 15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4 + 3 ≤
      B_w * P ^ (4 * K1) := by
    have hBw : B_w * P ^ (4 * K1) =
        15000 * (Q + 4) ^ 2 * A ^ 4 * P ^ (4 * K1) + 10 * P ^ (4 * K1) := by
      dsimp only [B_w]; ring
    omega
  have hSim : cleanSimConst p_sr c_sr k_sr *
      (2 * cLen + 15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4 + 3) ^ (k_sr + 1) ≤
      cleanSimConst p_sr c_sr k_sr * B_w ^ (k_sr + 1) * P ^ Km := by
    have hp : (2 * cLen + 15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4 + 3) ^
        (k_sr + 1) ≤ B_w ^ (k_sr + 1) * P ^ Km := by
      calc _ ≤ (B_w * P ^ (4 * K1)) ^ (k_sr + 1) := Nat.pow_le_pow_left hArg _
        _ = B_w ^ (k_sr + 1) * (P ^ (4 * K1)) ^ (k_sr + 1) := Nat.mul_pow _ _ _
        _ = B_w ^ (k_sr + 1) * P ^ (4 * K1 * (k_sr + 1)) := by rw [← Nat.pow_mul]
        _ ≤ B_w ^ (k_sr + 1) * P ^ Km := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by dsimp only [Km, K1]; omega))
    calc _ ≤ cleanSimConst p_sr c_sr k_sr * (B_w ^ (k_sr + 1) * P ^ Km) := Nat.mul_le_mul_left _ hp
      _ = cleanSimConst p_sr c_sr k_sr * B_w ^ (k_sr + 1) * P ^ Km := by rw [← Nat.mul_assoc]
  have hW_Km : 15000 * (Q + 4) ^ 2 * (Tclk + xInLen + (2 * S + 2) + 2) ^ 4 ≤ B_w * P ^ Km := by
    have h4K : P ^ (4 * K1) ≤ P ^ Km := Nat.pow_le_pow_right (by omega) (by dsimp only [Km, K1]; omega)
    calc _ ≤ 15000 * (Q + 4) ^ 2 * A ^ 4 * P ^ (4 * K1) := hW4
      _ ≤ B_w * P ^ (4 * K1) := Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega)
      _ ≤ B_w * P ^ Km := Nat.mul_le_mul_left _ h4K
  have hLk2 : 2 * L ^ k_cov ≤ 2 * 10 ^ (k_cov + 1) * P ^ Km := by
    calc 2 * L ^ k_cov ≤ 2 * (10 ^ k_cov * P ^ Km) := Nat.mul_le_mul_left 2 hLk_Km
      _ = 2 * 10 ^ k_cov * P ^ Km := by rw [← Nat.mul_assoc]
      _ ≤ 2 * 10 ^ (k_cov + 1) * P ^ Km := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h10k)
  have h10B : 2 * 10 ^ (k_cov + 1) * P ^ Km ≤ 10 * B_w * P ^ Km := by
    have h1 : 2 * 10 ^ (k_cov + 1) ≤ 10 * A := by
      have h10e : 2 * 10 ^ (k_cov + 1) = 20 * 10 ^ k_cov := by rw [Nat.pow_succ]; ring
      have hAe : 10 * A = 100 * ((c_cov + 1) * 10 ^ k_cov) + 400 := by dsimp only [A]; ring
      have hle : 10 ^ k_cov ≤ (c_cov + 1) * 10 ^ k_cov := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hA_le_A4 : A ≤ A ^ 4 := by
      have hA1 : 1 ≤ A := by dsimp only [A]; omega
      have := Nat.pow_le_pow_right hA1 (by decide : 1 ≤ 4); rwa [Nat.pow_one] at this
    have h2 : 10 * A ≤ 10 * B_w := by
      have hQ1 : 1 ≤ (Q + 4) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have h15 : A ^ 4 ≤ 15000 * (Q + 4) ^ 2 * A ^ 4 := by
        have := Nat.mul_le_mul_right (A ^ 4) (show 1 ≤ 15000 * (Q + 4) ^ 2 by omega)
        rwa [Nat.one_mul] at this
      dsimp only [B_w]; omega
    exact Nat.mul_le_mul_right _ (le_trans h1 h2)
  have h10W : 10 * (B_w * P ^ Km) = 10 * B_w * P ^ Km := by ring
  have h100B : 100 * B_w * P ^ Km = 10 * B_w * P ^ Km + 10 * B_w * P ^ Km + 80 * B_w * P ^ Km := by ring
  have hCsplit : C_tot * P ^ Km =
      cleanSimConst p_sr c_sr k_sr * B_w ^ (k_sr + 1) * P ^ Km +
      c_tab * A ^ 5 * P ^ Km + 100 * B_w * P ^ Km +
      (k_cov + 1) * 30 * 10 ^ (k_cov + 1) * P ^ Km +
      14 * c_cov * 10 ^ k_cov * P ^ Km + 1000 * P ^ Km := by dsimp only [C_tot]; ring
  omega

/-- **Clocked Uniform Table-Coverage Self-Reduction (`[propext, Quot.sound]`):**
For any program `p_cov` and clock parameters `(c_cov, k_cov)`, `bmCovSelfReducePacket p_cov c_cov k_cov`
belongs to `InBM_P`. -/
theorem bmCovSelfReducePacket_inBM_P (p_cov : Program) (c_cov k_cov : Nat) :
    InBM_P (bmCovSelfReducePacket p_cov c_cov k_cov) := by
  obtain ⟨p_sr, c_sr, k_sr, hp_sr⟩ := bmSelfReduceEval_inBM_P
  obtain ⟨c_tab, hc_tab⟩ := bmTableauCompileBound_poly p_cov
  let A := 10 * (c_cov + 1) * 10 ^ k_cov + 40
  let Q := bmTabQ p_cov
  let B_w := 15000 * (Q + 4) ^ 2 * A ^ 4 + 10
  let Km := max (5 * max k_cov 1) (4 * max k_cov 1 * (k_sr + 1)) + 1
  let C_tot := cleanSimConst p_sr c_sr k_sr * B_w ^ (k_sr + 1) +
    c_tab * A ^ 5 + 100 * B_w + (k_cov + 1) * 30 * 10 ^ (k_cov + 1) +
    14 * c_cov * 10 ^ k_cov + 1000
  refine sb_poly (by omega : 0 < 32) (sbCovSelfReduce p_cov c_cov k_cov p_sr c_sr k_sr)
    (bmCovSelfReducePacket p_cov c_cov k_cov) C_tot Km fun pkt => ?_
  let st0 : SBState 32 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 32, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ Km := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ Km by dsimp only [Km]; omega)
    rwa [Nat.pow_one] at this
  have hC1000 : 1000 * (pkt.length + 2) ^ Km ≤ C_tot * (pkt.length + 2) ^ Km :=
    Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [bmCovSelfReducePacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 32 0 12 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 12 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨wM, r1⟩
      have hp1_eq : pkt = pairProof wM r1 := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * wM.length + r1.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 32 0 12 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        wM r1 st0 hp1_eq (hst0 12 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 12 wM) 18 r1
      cases hu2 : unpackPairProof r1 with
      | none =>
          simp only [bmCovSelfReducePacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 32 18 13 19 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            r1 s1 (sbUpd_self _ _ _) (by simp [s1, hst0 13 (by decide)])
            (by simp [s1, hst0 19 (by decide)]) (by simp [s1, hst0 23 (by decide)]) hu2
          exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
      | some p2 =>
          rcases p2 with ⟨wS, r2⟩
          have hp2_eq : r1 = pairProof wS r2 := unpackPairProof_sound hu2
          have hp2_len : r1.length = 2 * wS.length + r2.length + 1 := by
            rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          have e2 := @sb_unpackPair_some 32 18 13 19 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            wS r2 s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 13 (by decide)])
            (by simp [s1, hst0 19 (by decide)]) (by simp [s1, hst0 23 (by decide)])
          rw [← hp2_eq] at e2
          let s2 := sbUpd (sbUpd (sbUpd s1 18 []) 13 wS) 19 r2
          cases hu3 : unpackPairProof r2 with
          | none =>
              simp only [bmCovSelfReducePacket, hu1, hu2, hu3, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨s3, e3, _⟩ := @sb_unpackPair_none 32 19 14 11 23
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                r2 s2 (sbUpd_self _ _ _) (by simp [s2, s1, hst0 14 (by decide)])
                (by simp [s2, s1, hst0 11 (by decide)])
                (by simp [s2, s1, hst0 23 (by decide)]) hu3
              exact ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (0 : Fin 2) s3))))
                (by omega)⟩
          | some p3 =>
              rcases p3 with ⟨T', cPkt⟩
              have hp3_eq : r2 = pairProof T' cPkt := unpackPairProof_sound hu3
              have hp3_len : r2.length = 2 * T'.length + cPkt.length + 1 := by
                rw [hp3_eq]; simp [pairProof, SATCertificate.unary_length]; omega
              simp only [bmCovSelfReducePacket, hu1, hu2, hu3]
              have e3 := @sb_unpackPair_some 32 19 14 11 23
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                T' cPkt s2 (by simp [s2, hp3_eq]) (by simp [s2, s1, hst0 14 (by decide)])
                (by simp [s2, s1, hst0 11 (by decide)])
                (by simp [s2, s1, hst0 23 (by decide)])
              rw [← hp3_eq] at e3
              let s3 := sbUpd (sbUpd (sbUpd s2 19 []) 14 T') 11 cPkt
              have eBuild := sb_covBuildInputs c_cov k_cov s3
                (by simp [s3, s2, s1, hst0 15 (by decide)])
                (by simp [s3, s2, s1, hst0 16 (by decide)])
                (by simp [s3, s2, s1, hst0 17 (by decide)])
                (by simp [s3, s2]) (by simp [s3])
                (by simp [s3, s2, s1, hst0 20 (by decide)])
                (by simp [s3, s2, s1, hst0 21 (by decide)])
                (by simp [s3, s2, s1, hst0 22 (by decide)])
              dsimp only at eBuild
              rw [show s3 12 = wM by simp [s3, s2, s1], show s3 13 = wS by simp [s3, s2],
                show s3 14 = T' by simp [s3]] at eBuild
              set m := wM.length
              set S := wS.length
              set xIn := bmCovInputWord m T'
              set Tclk := bmCovClock c_cov k_cov m S T'
              set s4 := sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s3 12 []) 13 []) 14 [])
                16 xIn) 17 (List.replicate (2 * S + 2) true)) 18 (List.replicate Tclk true)
              -- Run shifted `sbCompileTableau p_cov` on registers `16..31`.
              have eTab0 := sb_compileTableau p_cov xIn (2 * S + 2) Tclk
                (sbWindowState 16 (by decide : 16 + 16 ≤ 32) s4)
                (by simp [sbWindowState, s4])
                (by simp [sbWindowState, s4])
                (by simp [sbWindowState, s4])
                (fun r hr0 hr1 hr2 => by
                  dsimp only [sbWindowState, s4, s3, s2, s1]
                  have hr3 : 3 ≤ r.val := by
                    have h0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
                    have h1 : r.val ≠ 1 := fun h => hr1 (Fin.ext h)
                    have h2 : r.val ≠ 2 := fun h => hr2 (Fin.ext h)
                    omega
                  by_cases h19 : (⟨16 + r.val, by omega⟩ : Fin 32) = 19
                  · rw [h19]; simp [sbUpd]
                  · have hne19 : 16 + r.val ≠ 19 := fun h => h19 (Fin.ext h)
                    repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                    exact hst0 _ (by dsimp; omega))
              have eTab := sb_shift 16 (by decide : 16 + 16 ≤ 32) eTab0
              let fWord := bmCovFormulaWord p_cov c_cov k_cov m S T'
              let s5 := sbPatchState 16 (by decide : 16 + 16 ≤ 32) s4
                (sbUpd (fun _ => []) ⟨0, by decide⟩ fWord)
              have hs5_11 : s5 11 = cPkt := by
                dsimp only [s5, sbPatchState]; simp [s4, s3]
              have hs5_16 : s5 16 = fWord := by
                dsimp only [s5, sbPatchState]; simp [sbUpd]
              have hs5_17 : s5 17 = [] := by
                dsimp only [s5, sbPatchState]; simp [sbUpd]
              have hs5_lo : ∀ i : Fin 32, i.val ≤ 10 → s5 i = [] := fun i hi => by
                dsimp only [s5, sbPatchState]
                have hlt : ¬(16 ≤ i.val) := by omega
                simp only [hlt, false_and]
                dsimp only [s4, s3, s2, s1]
                by_cases h0i : i = 0
                · subst h0i; simp [sbUpd]
                · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hst0 i (fun h => h0i (Fin.ext h))
              have ePk := @sb_packPair 32 11 16 0 17
                (by decide) (by decide) (by decide) (by decide) (by decide) s5 hs5_17
              rw [hs5_11, hs5_16, hs5_lo 0 (by decide), List.append_nil] at ePk
              let s6 := sbUpd s5 0 (pairProof cPkt fWord)
              have eCl11 := sb_clear 11 s6
              rw [show s6 11 = cPkt by simp [s6, hs5_11]] at eCl11
              let s7 := sbUpd s6 11 []
              have eCl16 := sb_clear 16 s7
              rw [show s7 16 = fWord by simp [s7, s6, hs5_16]] at eCl16
              let s8 := sbUpd s7 16 []
              have eSim := @sb_cleanSim p_sr c_sr k_sr 21 false (pairProof cPkt fWord) s8
                (by simp [s8, s7, s6]) (fun i h1i h10 => by
                  dsimp only [s8, s7, s6]
                  repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hs5_lo i h10)
              dsimp only at eSim
              rw [hp_sr (pairProof cPkt fWord)] at eSim
              have hsrEq : ((some (bmSelfReduceEvalPacket (pairProof cPkt fWord)) == some true) ^^
                  false) = bmSelfReduceEval cPkt fWord := by
                simp only [bmSelfReduceEvalPacket, OptimalProofSystems.unpackPairProof_pairProof]
                cases bmSelfReduceEval cPkt fWord <;> rfl
              rw [hsrEq] at eSim
              have hfLen : fWord.length ≤
                  15000 * (Q + 4) ^ 2 * (Tclk + xIn.length + (2 * S + 2) + 2) ^ 4 :=
                bmTableauWord_length_le p_cov xIn (2 * S + 2) Tclk
              have hTabBd := hc_tab xIn.length (2 * S + 2) Tclk
              have hPkLen : (pairProof cPkt fWord).length + 2 ≤
                  2 * cPkt.length + 15000 * (Q + 4) ^ 2 * (Tclk + xIn.length + (2 * S + 2) + 2) ^ 4 + 3 := by
                have : (pairProof cPkt fWord).length = 2 * cPkt.length + fWord.length + 1 := by
                  simp [pairProof, SATCertificate.unary_length]; omega
                omega
              have hSimLe : cleanSimConst p_sr c_sr k_sr * ((pairProof cPkt fWord).length + 2) ^ (k_sr + 1) ≤
                  cleanSimConst p_sr c_sr k_sr *
                    (2 * cPkt.length + 15000 * (Q + 4) ^ 2 *
                      (Tclk + xIn.length + (2 * S + 2) + 2) ^ 4 + 3) ^ (k_sr + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPkLen _)
              have hArith := covSR_arith p_cov c_cov k_cov c_tab p_sr c_sr k_sr
                pkt.length m S T'.length cPkt.length (by omega)
              dsimp only at hArith
              have hxLenEq : xIn.length = 4 * m + 2 * T'.length + 7 := bmCovInputWord_length m T'
              rw [← hxLenEq] at hArith
              change (k_cov + 1) * ((xIn.length + (2 * S + 2) + 2) ^ k_cov *
                  (7 * (xIn.length + (2 * S + 2) + 2) + 14) + 5) +
                c_cov * (7 * (xIn.length + (2 * S + 2) + 2) ^ k_cov + 7) +
                2 * (xIn.length + (2 * S + 2) + 2) ^ k_cov + 200 * (m + S + T'.length + 2) +
                c_tab * (xIn.length + (2 * S + 2) + Tclk + 2) ^ 5 +
                16 * cPkt.length + 10 * (15000 * (Q + 4) ^ 2 * (Tclk + xIn.length + (2 * S + 2) + 2) ^ 4) +
                cleanSimConst p_sr c_sr k_sr *
                  (2 * cPkt.length + 15000 * (Q + 4) ^ 2 * (Tclk + xIn.length + (2 * S + 2) + 2) ^ 4 + 3) ^
                    (k_sr + 1) +
                50 * (pkt.length + 2) ≤ C_tot * (pkt.length + 2) ^ Km at hArith
              exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                (sb_seq1 eBuild (sb_seq1 eTab (sb_seq1 ePk (sb_seq1 eCl11 (sb_seq1 eCl16 eSim))))))))
                (by omega)⟩

/-! ## Section 4: Tag-Dispatch Combinator and Clocked `O₂^p` Membership of `SAT` under `P/poly` -/

/-- Tag-dispatch verifier packet combining a `false`-branch clocked program `pF` on `(y, u)`
with a `true`-branch clocked program `pT` on `(y, (u, v))`, optionally gated by a leading
1-bit advice flag when `needAdv = true`. -/
def bmTagDispatchPred (pF pT : Program) (cF kF cT kT : Nat) (needAdv : Bool) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (ax, uv) =>
      let (adv, x) := if needAdv then (match ax with | [] => (false, []) | b :: r => (b, r)) else (true, ax)
      match x with
      | [] => false
      | false :: y =>
          match unpackPairProof uv with
          | none => false
          | some (u, _) =>
              let sp := bmTuple2 y u
              bmEvaluate pF sp (cF * (sp.length + 2) ^ kF) == some true
      | true :: y =>
          if adv then
            let tp := bmTuple2 y uv
            bmEvaluate pT tp (cT * (tp.length + 2) ^ kT) == some true
          else false

/-- 18-register `StackBlock` implementing `bmTagDispatchPred`. -/
def sbTagDispatch (pF pT : Program) (cF kF cT kT : Nat) (needAdv : Bool) : StackBlock 18 2 :=
  let onTrue : StackBlock 18 2 :=
    sbSeq1 (sbPackPair 18 11 12 0 15) (sbCleanSim pT cT kT 7 false)
  let body : StackBlock 18 2 :=
    sbIfPop 11 (sbRet 0)
      (sbSeq2 (sbUnpackPair 18 12 13 14 15)
        (sbSeq1 (sbPackPair 18 11 13 0 15) (sbCleanSim pF cF kF 7 false))
        (sbRet 0))
      (if needAdv then sbIfPop 16 (sbRet 0) (sbRet 0) onTrue else onTrue)
  sbSeq2 (sbUnpackPair 18 0 11 12 15)
    (if needAdv then
      sbIfPop 11 (sbRet 0) (sbSeq1 (.push 16 false) body) (sbSeq1 (.push 16 true) body)
    else body)
    (sbRet 0)

/-- Clocked polynomial-time decidability of `bmTagDispatchPred` (`[propext, Quot.sound]`). -/
theorem bmTagDispatch_inBM_P (pF pT : Program) (cF kF cT kT : Nat) (needAdv : Bool) :
    InBM_P (bmTagDispatchPred pF pT cF kF cT kT needAdv) := by
  let K := max kF kT + 1
  let C := (cleanSimConst pF cF kF + cleanSimConst pT cT kT) * 2 ^ K + 100
  refine sb_poly (by omega : 0 < 18) (sbTagDispatch pF pT cF kF cT kT needAdv)
    (bmTagDispatchPred pF pT cF kF cT kT needAdv) C K fun pkt => ?_
  let st0 : SBState 18 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 18, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ K := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ K by dsimp only [K]; omega)
    rwa [Nat.pow_one] at this
  have hC100 : 100 * (pkt.length + 2) ^ K ≤ C * (pkt.length + 2) ^ K :=
    Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hCsplit : C * (pkt.length + 2) ^ K =
      (cleanSimConst pF cF kF + cleanSimConst pT cT kT) * 2 ^ K * (pkt.length + 2) ^ K +
      100 * (pkt.length + 2) ^ K := by dsimp only [C]; ring
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [bmTagDispatchPred, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 18 0 11 12 15
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 15 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨ax, uv⟩
      have hp1_eq : pkt = pairProof ax uv := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * ax.length + uv.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 18 0 11 12 15
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ax uv st0 hp1_eq (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 15 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 ax) 12 uv
      have hBody : ∀ (adv : Bool) (x : Word) (sB : SBState 18),
          x.length ≤ ax.length → sB 11 = x → sB 12 = uv →
          (needAdv = false → adv = true) →
          (needAdv = true → sB 16 = [adv]) →
          (∀ i : Fin 18, i.val ≤ 10 → sB i = []) →
          sB 13 = [] → sB 14 = [] → sB 15 = [] →
          let res : Bool :=
            match x with
            | [] => false
            | false :: y =>
                match unpackPairProof uv with
                | none => false
                | some (u, _) =>
                    bmEvaluate pF (bmTuple2 y u) (cF * ((bmTuple2 y u).length + 2) ^ kF) == some true
            | true :: y =>
                if adv then
                  bmEvaluate pT (bmTuple2 y uv) (cT * ((bmTuple2 y uv).length + 2) ^ kT) == some true
                else false
          ∃ sEnd, SB (sbIfPop 11 (sbRet 0)
              (sbSeq2 (sbUnpackPair 18 12 13 14 15)
                (sbSeq1 (sbPackPair 18 11 13 0 15) (sbCleanSim pF cF kF 7 false)) (sbRet 0))
              (if needAdv then sbIfPop 16 (sbRet 0) (sbRet 0)
                (sbSeq1 (sbPackPair 18 11 12 0 15) (sbCleanSim pT cT kT 7 false))
               else sbSeq1 (sbPackPair 18 11 12 0 15) (sbCleanSim pT cT kT 7 false)))
            sB (if res then 1 else 0) sEnd
            ((cleanSimConst pF cF kF + cleanSimConst pT cT kT) * 2 ^ K * (pkt.length + 2) ^ K +
              50 * (pkt.length + 2)) := by
        intro adv x sB hxlen h11 h12 hAdv h16 hlo h13 h14 h15 res
        cases x with
        | nil =>
            simp only [res, Bool.false_eq_true, ↓reduceIte]
            exact ⟨sB, sb_weaken (sb_ifPop_empty h11 (sb_ret (0 : Fin 2) sB)) (by omega)⟩
        | cons tag y =>
            let sY := sbUpd sB 11 y
            have hsY_lo : ∀ i : Fin 18, i.val ≤ 10 → sY i = [] := fun i hi => by
              dsimp only [sY]; rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
              exact hlo i hi
            cases tag with
            | false =>
                cases huv : unpackPairProof uv with
                | none =>
                    simp only [res, huv, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨sU, eU, _⟩ := @sb_unpackPair_none 18 12 13 14 15
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      uv sY (by simp [sY, h12]) (by simp [sY, h13]) (by simp [sY, h14])
                      (by simp [sY, h15]) huv
                    exact ⟨sU, sb_weaken (sb_ifPop_false h11 (sb_seq2_1 eU (sb_ret (0 : Fin 2) sU)))
                      (by omega)⟩
                | some puv =>
                    rcases puv with ⟨u, v⟩
                    have huv_eq : uv = pairProof u v := unpackPairProof_sound huv
                    have huv_len : uv.length = 2 * u.length + v.length + 1 := by
                      rw [huv_eq]; simp [pairProof, SATCertificate.unary_length]; omega
                    simp only [res, huv]
                    have eU := @sb_unpackPair_some 18 12 13 14 15
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      u v sY (by simp [sY, h12, huv_eq]) (by simp [sY, h13]) (by simp [sY, h14])
                      (by simp [sY, h15])
                    rw [← huv_eq] at eU
                    let sU := sbUpd (sbUpd (sbUpd sY 12 []) 13 u) 14 v
                    have ePk := @sb_packPair 18 11 13 0 15
                      (by decide) (by decide) (by decide) (by decide) (by decide) sU
                      (by simp [sU, sY, h15])
                    have hsU_0 : sU 0 = [] := by
                      dsimp only [sU]; repeat rw [sbUpd_ne _ (by decide)]
                      exact hsY_lo 0 (by decide)
                    rw [show sU 11 = y by simp [sU, sY], show sU 13 = u by simp [sU],
                      hsU_0, List.append_nil] at ePk
                    let sP := sbUpd sU 0 (bmTuple2 y u)
                    have eSim := @sb_cleanSim pF cF kF 7 false (bmTuple2 y u) sP (sbUpd_self _ _ _)
                      (fun i h1i h10 => by
                        dsimp only [sP, sU]
                        repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                        exact hsY_lo i h10)
                    dsimp only at eSim
                    have hxorF : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
                    rw [hxorF] at eSim
                    have hylen : y.length ≤ ax.length := by simp at hxlen; omega
                    have hlen_le : (bmTuple2 y u).length + 2 ≤ 2 * (pkt.length + 2) := by
                      have : (bmTuple2 y u).length = 2 * y.length + u.length + 1 := by
                        simp [bmTuple2, pairProof, SATCertificate.unary_length]; omega
                      omega
                    have hSimBd : cleanSimConst pF cF kF * ((bmTuple2 y u).length + 2) ^ (kF + 1) ≤
                        (cleanSimConst pF cF kF + cleanSimConst pT cT kT) * 2 ^ K * (pkt.length + 2) ^ K := by
                      have hp := le_trans
                        (Nat.pow_le_pow_right (show 1 ≤ (bmTuple2 y u).length + 2 by omega)
                          (show kF + 1 ≤ K by dsimp only [K]; omega))
                        (by calc ((bmTuple2 y u).length + 2) ^ K ≤ (2 * (pkt.length + 2)) ^ K :=
                              Nat.pow_le_pow_left hlen_le K
                            _ = 2 ^ K * (pkt.length + 2) ^ K := Nat.mul_pow _ _ _)
                      have h1 := Nat.mul_le_mul_left (cleanSimConst pF cF kF) hp
                      rw [← Nat.mul_assoc] at h1
                      exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                    exact ⟨_, sb_weaken (sb_ifPop_false h11 (sb_seq2_0 eU (sb_seq1 ePk eSim))) (by omega)⟩
            | true =>
                have hOnT : ∀ sT : SBState 18, sT 11 = y → sT 12 = uv → sT 15 = [] →
                    (∀ i : Fin 18, i.val ≤ 10 → sT i = []) →
                    ∃ sEnd, SB (sbSeq1 (sbPackPair 18 11 12 0 15) (sbCleanSim pT cT kT 7 false)) sT
                      (if (bmEvaluate pT (bmTuple2 y uv) (cT * ((bmTuple2 y uv).length + 2) ^ kT) ==
                          some true) then 1 else 0) sEnd
                      ((cleanSimConst pF cF kF + cleanSimConst pT cT kT) * 2 ^ K * (pkt.length + 2) ^ K +
                        40 * (pkt.length + 2)) := by
                  intro sT hT11 hT12 hT15 hTlo
                  have ePk := @sb_packPair 18 11 12 0 15
                    (by decide) (by decide) (by decide) (by decide) (by decide) sT hT15
                  rw [hT11, hT12, hTlo 0 (by decide), List.append_nil] at ePk
                  let sP := sbUpd sT 0 (bmTuple2 y uv)
                  have eSim := @sb_cleanSim pT cT kT 7 false (bmTuple2 y uv) sP (sbUpd_self _ _ _)
                    (fun i h1i h10 => by
                      dsimp only [sP]; rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                      exact hTlo i h10)
                  dsimp only at eSim
                  have hxorF : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
                  rw [hxorF] at eSim
                  have hylen : y.length ≤ ax.length := by simp at hxlen; omega
                  have hlen_le : (bmTuple2 y uv).length + 2 ≤ 2 * (pkt.length + 2) := by
                    have : (bmTuple2 y uv).length = 2 * y.length + uv.length + 1 := by
                      simp [bmTuple2, pairProof, SATCertificate.unary_length]; omega
                    omega
                  have hSimBd : cleanSimConst pT cT kT * ((bmTuple2 y uv).length + 2) ^ (kT + 1) ≤
                      (cleanSimConst pF cF kF + cleanSimConst pT cT kT) * 2 ^ K * (pkt.length + 2) ^ K := by
                    have hp := le_trans
                      (Nat.pow_le_pow_right (show 1 ≤ (bmTuple2 y uv).length + 2 by omega)
                        (show kT + 1 ≤ K by dsimp only [K]; omega))
                      (by calc ((bmTuple2 y uv).length + 2) ^ K ≤ (2 * (pkt.length + 2)) ^ K :=
                            Nat.pow_le_pow_left hlen_le K
                          _ = 2 ^ K * (pkt.length + 2) ^ K := Nat.mul_pow _ _ _)
                    have h1 := Nat.mul_le_mul_left (cleanSimConst pT cT kT) hp
                    rw [← Nat.mul_assoc] at h1
                    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                  exact ⟨_, sb_weaken (sb_seq1 ePk eSim) (by omega)⟩
                cases needAdv with
                | false =>
                    cases adv with
                    | false => exact False.elim (Bool.noConfusion (hAdv rfl))
                    | true =>
                        simp only [res, Bool.false_eq_true, ↓reduceIte]
                        obtain ⟨sEnd, eT⟩ := hOnT sY (sbUpd_self _ _ _) (by simp [sY, h12])
                          (by simp [sY, h15]) hsY_lo
                        exact ⟨sEnd, sb_weaken (sb_ifPop_true h11 eT) (by omega)⟩
                | true =>
                    simp only [↓reduceIte]
                    have h16Y : sY 16 = [adv] := by simp [sY, h16 rfl]
                    cases adv with
                    | false =>
                        simp only [res, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨sbUpd sY 16 [], sb_weaken (sb_ifPop_true h11
                          (sb_ifPop_false h16Y (sb_ret (0 : Fin 2) _))) (by omega)⟩
                    | true =>
                        simp only [res, ↓reduceIte]
                        let sT := sbUpd sY 16 []
                        obtain ⟨sEnd, eT⟩ := hOnT sT (by simp [sT, sY]) (by simp [sT, sY, h12])
                          (by simp [sT, sY, h15]) (fun i hi => by
                            dsimp only [sT]
                            rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                            exact hsY_lo i hi)
                        exact ⟨sEnd, sb_weaken (sb_ifPop_true h11 (sb_ifPop_true h16Y eT)) (by omega)⟩
      cases needAdv with
      | false =>
          simp only [bmTagDispatchPred, hu1, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨sEnd, eB⟩ := hBody true ax s1 (le_refl _) (by simp [s1]) (sbUpd_self _ _ _)
            (fun _ => rfl) (fun h => by cases h) (fun i hi => by
              dsimp only [s1]; by_cases h0i : i = 0
              · subst h0i; simp [sbUpd]
              · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                exact hst0 i (fun h => h0i (Fin.ext h)))
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 14 (by decide)])
            (by simp [s1, hst0 15 (by decide)])
          exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 eB) (by omega)⟩
      | true =>
          simp only [bmTagDispatchPred, hu1, ↓reduceIte]
          cases ax with
          | nil =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨s1, sb_weaken (sb_seq2_0 e1 (sb_ifPop_empty (by simp) (sb_ret (0 : Fin 2) s1)))
                (by omega)⟩
          | cons b x =>
              let sPop := sbUpd s1 11 x
              have hs1_11 : s1 11 = b :: x := by simp [s1]
              have hsPop_16 : sPop 16 = [] := by simp [sPop, s1, hst0 16 (by decide)]
              have ePush := sb_push (k := 18) 16 b sPop
              rw [hsPop_16] at ePush
              let sB := sbUpd sPop 16 [b]
              obtain ⟨sEnd, eB⟩ := hBody b x sB (by simp) (by simp [sB, sPop])
                (by simp [sB, sPop, s1]) (fun h => by cases h) (fun _ => sbUpd_self _ _ _)
                (fun i hi => by
                  dsimp only [sB, sPop, s1]; by_cases h0i : i = 0
                  · subst h0i; simp [sbUpd]
                  · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                    exact hst0 i (fun h => h0i (Fin.ext h)))
                (by simp [sB, sPop, s1, hst0 13 (by decide)])
                (by simp [sB, sPop, s1, hst0 14 (by decide)])
                (by simp [sB, sPop, s1, hst0 15 (by decide)])
              cases b with
              | false =>
                  exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_ifPop_false hs1_11 (sb_seq1 ePush eB)))
                    (by omega)⟩
              | true =>
                  exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_ifPop_true hs1_11 (sb_seq1 ePush eB)))
                    (by omega)⟩

private def satO2PPacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (x, uv) =>
      match unpackPairProof uv with
      | none => false
      | some (u, _) => bmSelfReduceEval u x

private def sbSatO2P (p_sr : Program) (c_sr k_sr : Nat) : StackBlock 16 2 :=
  sbSeq2 (sbUnpackPair 16 0 11 12 15)
    (sbSeq2 (sbUnpackPair 16 12 13 14 15)
      (sbSeq1 (sbPackPair 16 13 11 0 15)
        (sbCleanSim p_sr c_sr k_sr 5 false))
      (sbRet 0))
    (sbRet 0)

private theorem satO2PPacket_inBM_P : InBM_P satO2PPacket := by
  obtain ⟨p_sr, c_sr, k_sr, hp_sr⟩ := bmSelfReduceEval_inBM_P
  let K := k_sr + 1
  let C := cleanSimConst p_sr c_sr k_sr * 2 ^ K + 100
  refine sb_poly (by omega : 0 < 16) (sbSatO2P p_sr c_sr k_sr) satO2PPacket C K fun pkt => ?_
  let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 16, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ K := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ K by dsimp only [K]; omega)
    rwa [Nat.pow_one] at this
  have hC100 : 100 * (pkt.length + 2) ^ K ≤ C * (pkt.length + 2) ^ K :=
    Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [satO2PPacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 16 0 11 12 15
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 15 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨x, uv⟩
      have hp1_eq : pkt = pairProof x uv := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * x.length + uv.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 16 0 11 12 15
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        x uv st0 hp1_eq (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 15 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 x) 12 uv
      cases hu2 : unpackPairProof uv with
      | none =>
          simp only [satO2PPacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 16 12 13 14 15
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            uv s1 (sbUpd_self _ _ _) (by simp [s1, hst0 13 (by decide)])
            (by simp [s1, hst0 14 (by decide)]) (by simp [s1, hst0 15 (by decide)]) hu2
          exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
      | some p2 =>
          rcases p2 with ⟨u, v⟩
          have hp2_eq : uv = pairProof u v := unpackPairProof_sound hu2
          have hp2_len : uv.length = 2 * u.length + v.length + 1 := by
            rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          simp only [satO2PPacket, hu1, hu2]
          have e2 := @sb_unpackPair_some 16 12 13 14 15
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            u v s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 13 (by decide)])
            (by simp [s1, hst0 14 (by decide)]) (by simp [s1, hst0 15 (by decide)])
          rw [← hp2_eq] at e2
          let s2 := sbUpd (sbUpd (sbUpd s1 12 []) 13 u) 14 v
          have ePk := @sb_packPair 16 13 11 0 15
            (by decide) (by decide) (by decide) (by decide) (by decide) s2
            (by simp [s2, s1, hst0 15 (by decide)])
          rw [show s2 13 = u by simp [s2], show s2 11 = x by simp [s2, s1],
            show s2 0 = [] by simp [s2, s1], List.append_nil] at ePk
          let s3 := sbUpd s2 0 (pairProof u x)
          have eSim := @sb_cleanSim p_sr c_sr k_sr 5 false (pairProof u x) s3 (sbUpd_self _ _ _)
            (fun i h1i h10 => by
              dsimp only [s3, s2, s1]
              repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
              exact hst0 i (by omega))
          dsimp only at eSim
          rw [hp_sr (pairProof u x)] at eSim
          have hsr : ((some (bmSelfReduceEvalPacket (pairProof u x)) == some true) ^^ false) =
              bmSelfReduceEval u x := by
            simp only [bmSelfReduceEvalPacket, OptimalProofSystems.unpackPairProof_pairProof]
            cases bmSelfReduceEval u x <;> rfl
          rw [hsr] at eSim
          have hux_le : (pairProof u x).length + 2 ≤ 2 * (pkt.length + 2) := by
            have : (pairProof u x).length = 2 * u.length + x.length + 1 := by
              simp [pairProof, SATCertificate.unary_length]; omega
            omega
          have hSimBd : cleanSimConst p_sr c_sr k_sr * ((pairProof u x).length + 2) ^ (k_sr + 1) ≤
              cleanSimConst p_sr c_sr k_sr * 2 ^ K * (pkt.length + 2) ^ K := by
            calc _ ≤ cleanSimConst p_sr c_sr k_sr * (2 * (pkt.length + 2)) ^ K :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hux_le K)
              _ = cleanSimConst p_sr c_sr k_sr * 2 ^ K * (pkt.length + 2) ^ K := by
                  rw [Nat.mul_pow, ← Nat.mul_assoc]
          have hCsplit : C * (pkt.length + 2) ^ K =
              cleanSimConst p_sr c_sr k_sr * 2 ^ K * (pkt.length + 2) ^ K +
              100 * (pkt.length + 2) ^ K := by dsimp only [C]; ring
          exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ePk eSim))) (by omega)⟩

/-- **Clocked `O₂^p` Membership of `SAT` under `P/poly` (`[propext, Quot.sound]`):**
If `SATCertificate.satWord ∈ InPPoly`, then `SATCertificate.satWord ∈ InBM_O2P` via downward
self-reduction guided by the oblivious circuit packet `encodeCircuitPacket Cs`. -/
theorem satWord_inBM_O2P_of_inPPoly (h_sat : ConstructiveKarpLipton.InPPoly SATCertificate.satWord) :
    InBM_O2P SATCertificate.satWord := by
  obtain ⟨c_s, k_s, hC⟩ := h_sat
  obtain ⟨p, ct, kt, hp⟩ := satO2PPacket_inBM_P
  let C_u := 2 * c_s + 3
  refine ⟨p, C_u, k_s + 1, C_u, k_s + 1, ct, kt, fun n => ?_⟩
  obtain ⟨Cs, hCs_len, hCs⟩ := ConstructiveKarpLipton.finite_choice_list (n + 1) fun r _ => hC r
  let pkt₀ := ConstructiveKarpLipton.encodeCircuitPacket Cs
  have hpkt_len : pkt₀.length ≤ C_u * (n + 1) ^ (k_s + 1) :=
    ConstructiveKarpLipton.encodeCircuitPacket_length_le hCs_len (fun r hr => (hCs r hr).1)
  refine ⟨pkt₀, pkt₀, hpkt_len, hpkt_len, fun x hx => ⟨?_, ?_⟩⟩
  · intro hsat v' _
    dsimp only
    rw [hp (bmTuple3 x pkt₀ v')]
    simp only [satO2PPacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
    cases hdec : SATCertificate.decodeFormula x with
    | none => rw [SATCertificate.satWord_malformed hdec] at hsat; cases hsat
    | some nf =>
        rcases nf with ⟨m, f⟩
        have hx_eq : x = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hdec
        have hsat_f : FiniteSearch.Satisfiable f := by
          rw [hx_eq, SATCertificate.satWord_encodeFormula_iff] at hsat
          exact hsat
        have hsr : bmSelfReduceEval pkt₀ x = true := by
          rw [hx_eq]
          refine bmSelfReduceEval_complete Cs f (fun l hl => ?_) hsat_f
          have hl_lt : l < Cs.length := by rw [← hx_eq, hx] at hl; omega
          exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2⟩
        rw [hsr]
  · intro hunsat u' _
    dsimp only
    rw [hp (bmTuple3 x u' pkt₀)]
    simp only [satO2PPacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
    cases hsr : bmSelfReduceEval u' x with
    | false => rfl
    | true =>
        obtain ⟨m, f, hx_eq, hsat_f⟩ := bmSelfReduceEval_sound_raw u' x hsr
        have hst : SATCertificate.satWord x = true := by
          rw [hx_eq, SATCertificate.satWord_encodeFormula_iff]; exact hsat_f
        rw [hst] at hunsat; cases hunsat

/-- Equal-length lexicographic trichotomy for `KannanTheorem.wordLexLt`. -/
theorem wordLexLt_trichotomy :
    ∀ {u v : Word}, u.length = v.length →
      u = v ∨ KannanTheorem.wordLexLt u v = true ∨ KannanTheorem.wordLexLt v u = true
  | [], [], _ => Or.inl rfl
  | a :: u, b :: v, h => by
      have htl : u.length = v.length := by simpa using h
      cases a <;> cases b
      · rcases wordLexLt_trichotomy htl with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases wordLexLt_trichotomy htl with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)

end PNP.ClockedAlternationSigma3
