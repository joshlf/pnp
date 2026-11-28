import PNP.ClockedAlternationSigma3

/-!
# Clocked Binary-Machine Alternation, Karp–Lipton Collapse, and Kannan / Santhanam Lower Bounds

## Why Clocked `BinaryMachine` Verifiers Prevent Complexity-Class Vacuity

In formalizations of bounded alternation (`Σ₂^p`, `Π₂^p`, `S₂^p`, `O₂^p`, `Σ₃^p`) and Merlin–Arthur
classes (`MA / 1`), quantifying over an unconstrained Boolean predicate `V : Word → ... → Bool`
without requiring `V` to be decided by a uniform polynomial-time Turing machine makes pure
class-existential circuit lower bounds `∃ L ∈ C, L ∉ SIZE(n^k)` vacuously witnessable by an
uncomputable language. This capstone module closes that gap completely by grounding every verifier
in a concrete finite-state `BinaryMachine.Program` clocked within an explicit polynomial transition
bound `ct * (|packet| + 2) ^ kt` on self-delimiting tuple encodings (`bmTuple2`, `bmTuple3`,
`bmTuple4`).

## Architecture and Re-Exported Hierarchy

This module re-exports the entire uniform clocked `BinaryMachine` stack built across
`ClockedAlternationCore`, `ClockedAlternationHierarchy`, `ClockedAlternationEvaluators`,
`ClockedAlternationPureTables`, `ClockedAlternationCookLevin`,
`ClockedAlternationCookLevinCompiler`, `ClockedAlternationSelfReduce`, and
`ClockedAlternationSigma3`, and completes the main complexity-theoretic milestones:

1. **Clocked Cook–Levin Table-Coverage Reduction and `O₂^p` / `S₂^p` / `Σ₂^p` Bounds (Section 1):**
   Constructs the padded circuit-coverage checker `bmCovPadPacket ∈ InBM_P`, compiles its exact
   Cook–Levin tableau formula `bmCovFormulaWord` via `sbCompileTableau`, composes it with
   `bmSelfReduceEval` in `bmCovSelfReducePacket_inBM_P`, and proves:
   - `satWord_inBM_O2P_of_inPPoly` (`LEM`-free constructive),
   - `kannanHardLang_inBM_O2P_of_inPPoly_satWord` (`LEM`-free constructive),
   - `inBM_o2p_karp_lipton_collapse` (`LEM`-free constructive),
   - `inBM_s2p_kannan_circuit_lower_bound` (`InBM_S2P ⊈ SIZE(c * (n + 1) ^ k)`), and
   - `inBM_sigma2_kannan_two_language_lower_bound` (`InBM_Sigma2 ⊈ SIZE(c * (n + 1) ^ k)`).
2. **Constructive `LEM`-Free Single-Language Kannan (Section 2):**
   Constructs `bmSingleKannanLang` using packet-certified downward self-reduction and proves
   `constructive_inBM_sigma2_kannan_io` and `constructive_inBM_sigma2_advice1_kannan` without
   `Classical.em` or `Classical.choose` (both `InBM_Sigma2` and `InBM_S2P_Advice1`, with explicit
   computable window witnesses).
3. **Clocked `InBM_MA_Advice1` Lift and Santhanam Bridge (Section 3):**
   Proves the unconditional `LEM`-free clocked lift `bm_amSelfCheck_lifts_to_InBM_MA_Advice1`, the
   unassumed `SAT ∉ P/poly` lower bound `inBM_ma_advice1_of_sat_hard`, and the Santhanam `MA / 1`
   switch-verifier compilation and lower bound `inBM_ma_advice1_santhanam_lower_bound` parameterized
   by a clocked `BinaryMachine` Shamir/QBF referee.

## Axiom Transparency

All `LEM`-free constructive proofs in Sections 1–3 avoid `Classical.em` and `Classical.choose` and
produce explicit computable witnesses; in Lean's kernel `#print axioms`, they report
`[propext, Classical.choice, Quot.sound]` solely via upstream `BinaryMachine.lookup`,
`SATCertificate`, and Mathlib order-tactic coercions, while `inBM_s2p_kannan_circuit_lower_bound`,
`inBM_sigma2_kannan_two_language_lower_bound`, and `inBM_ma_advice1_santhanam_lower_bound` use
`Classical.em` on the `P/poly` case split.
-/

namespace PNP.ClockedAlternationKannan

open PNP.BinaryMachine (Program)
open PNP.OptimalProofSystems (pairProof unpackPairProof)
open PNP.ConstructiveKarpLipton (InPPoly HasCircuitOfBitSize ComputesSlice encodeCircuitPacket
  encodeCircuitPacket_length_le finite_choice_list wordsUpTo mem_wordsUpTo_iff wordsOfLen
  wordsOfLen_length evalTable coveredTables firstHardTable firstHardTable_spec)
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationEvaluators
open PNP.ClockedAlternationPureTables
open PNP.ClockedAlternationCookLevin
open PNP.ClockedAlternationCookLevinCompiler
open PNP.ClockedAlternationSelfReduce
open PNP.ClockedAlternationSigma3

export PNP.ClockedAlternationCore (
  Word bmEvaluate bmEvaluate_eq_evaluate bmTuple2 bmTuple3 bmTuple4
  InBM_P InBM_NP InBM_NP_Advice1 InBM_Sigma2 InBM_Pi2
  InBM_S2P InBM_S2P_Advice1 InBM_O2P InBM_O2P_Advice1 InBM_Sigma3 InBM_MA_Advice1
)

export PNP.ClockedAlternationHierarchy (
  inP_iff_inBM_P inBM_P_implies_inBM_NP inBM_NP_implies_inBM_Sigma2
  inBM_P_implies_inBM_O2P inBM_NP_implies_inBM_S2P
  inBM_O2P_implies_inBM_S2P inBM_S2P_implies_inBM_Sigma2 inBM_S2P_implies_inBM_Pi2
  inBM_O2P_implies_inBM_Sigma2 inBM_Sigma2_implies_inBM_Sigma3
  inBM_O2P_implies_inPPoly inBM_O2P_Advice1_implies_inPPoly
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
  bmTableauWord_length_le sbDropByLen sb_dropByLen sbPushMonomial sb_pushMonomial
  sbSanthanamUnpadLen sb_santhanamUnpadLen sbCheckMonomialLen sb_checkMonomialLen
  mono_step_poly_base mono_step_poly
)

export PNP.ClockedAlternationSelfReduce (
  sbCompileTableau sb_compileTableau bmTableauCompileBound_poly
  bmRawPacketLookup bmRawPacketEval bmEvalRawFormula bmEvalRawFormulaPacket
  bmEvalRawFormula_encodeFormula bmEvalRawFormula_eq_true_imp_exists bmEvalRawFormula_inBM_P
)

export PNP.ClockedAlternationSigma3 (
  bmSelfReduceLoop bmSelfReduceEval bmSelfReduceEvalPacket
  bmSelfReduceEval_sound_raw bmSelfReduceEval_sound bmSelfReduceEval_complete
  bmSelfReduceEval_inBM_P bmCheckPacketPair bmCheckPacketCertifiedBool
  bmCheckPacketCertifiedBool_eq_true_iff bmCheckPacketCertified_satisfiable_iff
  encodeCircuitPacket_bmCertified bmCheckPacketPairPacket bmCheckPacketPair_inBM_P
  kannanSigma3Packet kannanSigma3Packet_inBM_P
  kannanHardLang_inBM_Sigma3 inBM_sigma3_circuit_lower_bound
  bmCovPadPacket bmCovPad_inBM_P bmCovInputWord bmCovInputWord_append bmCovInputWord_length
  bmCovClock bmCovFormula bmCovFormulaWord bmCovFormulaWord_eq bmCovFormula_satisfiable_iff
  bmCovMaxConst bmCovMaxExp bmCovFormulaWord_length_le
  bmCovSelfReducePacket bmCovSelfReducePacket_bmTuple4 bmCovSelfReducePacket_inBM_P
  bmTagDispatchPred sbTagDispatch bmTagDispatch_inBM_P
  satWord_inBM_O2P_of_inPPoly wordLexLt_trichotomy
)

/-! ## Section 1: Clocked `O₂^p` / `S₂^p` / `Σ₂^p` Karp–Lipton Collapse and Kannan Lower Bounds -/

/-! ### Clocked `O₂^p` Table Duel, Karp–Lipton Collapse, and `S₂^p` / `Σ₂^p` Lower Bounds -/

/-- Clocked symmetric-alternation table-duel relation for `(c, k)`:
checks `m ≤ |x|`, validates `u = pairProof tA pktA` (`|tA| = 2^m`) and `v = pairProof tB pktB`
(`|tB| = 2^m`), and on `tA ≠ tB` challenges the lexicographically larger table to certify that the
smaller table lies in `coveredTables m S` via `bmSelfReduceEval` on `bmCovFormulaWord`. -/
def bmTableDuelRel (p_cov : Program) (c_cov k_cov c k : Nat) (x u v : Word) : Bool :=
  let S := c * (x.length + 1) ^ k
  let m := KannanTheorem.prefixVarCount S
  match unpackPairProof u with
  | none => false
  | some (tA, pktA) =>
      if decide (tA.length = 2 ^ m) then
        match unpackPairProof v with
        | none => true
        | some (tB, pktB) =>
            if decide (tB.length = 2 ^ m) then
              if KannanTheorem.wordLexLt tA tB then
                !bmSelfReduceEval pktB (bmCovFormulaWord p_cov c_cov k_cov m S tA)
              else if KannanTheorem.wordLexLt tB tA then
                bmSelfReduceEval pktA (bmCovFormulaWord p_cov c_cov k_cov m S tB)
              else
                evalTable m tA (x.take m)
            else true
      else false

/-- Single-word packet encoding `bmTuple3 x u v` for `bmTableDuelRel`. -/
def bmTableDuelPacket (p_cov : Program) (c_cov k_cov c k : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (x, uv) =>
      match unpackPairProof uv with
      | none => false
      | some (u, v) => bmTableDuelRel p_cov c_cov k_cov c k x u v

/-- **Universal Soundness and Completeness of `bmTableDuelRel` (`LEM`-free constructive):**
Whenever `p_cov` decides `bmCovPadPacket` and `pkt₀` accepts `bmCovFormulaWord` on every covered
length-`2^m` truth table, the oblivious witness `u₀ = pairProof (firstHardTable m S) pkt₀` wins
every duel on `x` whenever `evalTable m (firstHardTable m S) (x.take m) = true` and refutes every
claim whenever `evalTable m (firstHardTable m S) (x.take m) = false`. -/
theorem bmTableDuelRel_spec {p_cov : Program} {c_cov k_cov c k : Nat}
    (hp_cov : ∀ w : Word, bmEvaluate p_cov w (c_cov * (w.length + 2) ^ k_cov) =
      some (bmCovPadPacket w))
    (x pkt₀ : Word)
    (hComp : let S := c * (x.length + 1) ^ k
             let m := KannanTheorem.prefixVarCount S
             ∀ T' : Word, T'.length = 2 ^ m → T' ∈ coveredTables m S →
               bmSelfReduceEval pkt₀ (bmCovFormulaWord p_cov c_cov k_cov m S T') = true) :
    let S := c * (x.length + 1) ^ k
    let m := KannanTheorem.prefixVarCount S
    let T_hard := firstHardTable m S
    let u₀ := pairProof T_hard pkt₀
    (KannanTheorem.kannanHardLang c k x = true →
      ∀ v : Word, bmTableDuelRel p_cov c_cov k_cov c k x u₀ v = true) ∧
    (KannanTheorem.kannanHardLang c k x = false →
      ∀ u : Word, bmTableDuelRel p_cov c_cov k_cov c k x u u₀ = false) := by
  intro S m T_hard u₀
  have hS_pos : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
  have hHard := firstHardTable_spec hS_pos
  have hTh_len : T_hard.length = 2 ^ m := hHard.1
  have hTh_uncov : T_hard ∉ coveredTables m S := hHard.2.1
  have hTh_min : ∀ T' : Word, T'.length = 2 ^ m → KannanTheorem.wordLexLt T' T_hard = true →
      T' ∈ coveredTables m S := by
    intro T' hT' hlt
    obtain ⟨pre, suf, hsplit, hpre⟩ := hHard.2.2
    exact hpre T' ((KannanTheorem.mem_prefix_wordsOfLen_iff_wordLexLt hsplit hT').mpr hlt)
  have hSound : ∀ (pkt' T' : Word),
      bmSelfReduceEval pkt' (bmCovFormulaWord p_cov c_cov k_cov m S T') = true →
        T' ∈ coveredTables m S := by
    intro pkt' T' hsr
    rw [bmCovFormulaWord_eq] at hsr
    exact (bmCovFormula_satisfiable_iff hp_cov m S T').mp (bmSelfReduceEval_sound pkt' _ hsr)
  have hS_eq : c * (x.length + 1) ^ k = S := rfl
  have hm_eq : KannanTheorem.prefixVarCount S = m := rfl
  constructor
  · intro htrue v
    have hev : evalTable m T_hard (x.take m) = true := htrue
    dsimp only [bmTableDuelRel]
    rw [hS_eq, hm_eq]
    simp only [u₀, OptimalProofSystems.unpackPairProof_pairProof, hTh_len, decide_true, ↓reduceIte]
    cases huv : unpackPairProof v with
    | none => rfl
    | some p =>
        rcases p with ⟨tB, pktB⟩
        by_cases hB : tB.length = 2 ^ m
        · simp only [hB, decide_true, ↓reduceIte]
          cases h1 : KannanTheorem.wordLexLt T_hard tB with
          | true =>
              simp only [↓reduceIte, Bool.not_eq_true']
              cases hsr : bmSelfReduceEval pktB (bmCovFormulaWord p_cov c_cov k_cov m S T_hard) with
              | false => rfl
              | true => exact False.elim (hTh_uncov (hSound pktB T_hard hsr))
          | false =>
              cases h2 : KannanTheorem.wordLexLt tB T_hard with
              | true =>
                  simp only [↓reduceIte]
                  exact hComp tB hB (hTh_min tB hB h2)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hev
        · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte]
  · intro hfalse u
    have hev : evalTable m T_hard (x.take m) = false := hfalse
    dsimp only [bmTableDuelRel]
    rw [hS_eq, hm_eq]
    cases huu : unpackPairProof u with
    | none => rfl
    | some p =>
        rcases p with ⟨tA, pktA⟩
        by_cases hA : tA.length = 2 ^ m
        · simp only [hA, decide_true, ↓reduceIte, u₀,
            OptimalProofSystems.unpackPairProof_pairProof, hTh_len]
          cases h1 : KannanTheorem.wordLexLt tA T_hard with
          | true =>
              simp only [↓reduceIte, Bool.not_eq_false']
              exact hComp tA hA (hTh_min tA hA h1)
          | false =>
              cases h2 : KannanTheorem.wordLexLt T_hard tA with
              | true =>
                  simp only [↓reduceIte]
                  cases hsr : bmSelfReduceEval pktA (bmCovFormulaWord p_cov c_cov k_cov m S T_hard) with
                  | false => rfl
                  | true => exact False.elim (hTh_uncov (hSound pktA T_hard hsr))
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have heq : tA = T_hard := by
                    rcases wordLexLt_trichotomy (hA.trans hTh_len.symm) with h | h | h
                    · exact h
                    · rw [h] at h1; cases h1
                    · rw [h] at h2; cases h2
                  rw [heq]; exact hev
        · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Reusable 24-register `StackBlock` invoking a clocked `bmCovSelfReducePacket` program `p_cs` on
`bmTuple4 (st 16) (st 15) (st rTab) (st rPkt)` (`st 16 = 1^m`, `st 15 = 1^S`, `0..10 = 18..21 = []`),
exiting `1` iff `xor (bmSelfReduceEval (st rPkt) (bmCovFormulaWord ...)) flip`, preserving `st`. -/
def sbKannanCovSR (p_cs : Program) (c_cs k_cs : Nat) (rTab rPkt : Fin 24) (flip : Bool) :
    StackBlock 24 2 :=
  sbSeq1 (sbPackPair 24 rTab rPkt 20 21)
    (sbSeq1 (sbPackPair 24 15 20 18 21)
      (sbSeq1 (sbClear 24 20)
        (sbSeq1 (sbPackPair 24 16 18 0 21)
          (sbSeq1 (sbClear 24 18)
            (sbCleanSim p_cs c_cs k_cs 13 flip)))))

/-- Exact deterministic specification for `sbKannanCovSR`, preserving `st` identically. -/
theorem sb_kannanCovSR {p_cov p_cs : Program} {c_cov k_cov c_cs k_cs : Nat}
    (hp_cs : ∀ w : Word, bmEvaluate p_cs w (c_cs * (w.length + 2) ^ k_cs) =
      some (bmCovSelfReducePacket p_cov c_cov k_cov w))
    {rTab rPkt : Fin 24} (hT1 : 11 ≤ rTab.val) (hT2 : rTab.val ≤ 14)
    (hP1 : 11 ≤ rPkt.val) (hP2 : rPkt.val ≤ 14)
    (flip : Bool) (S m : Nat) (st : SBState 24)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h15 : st 15 = List.replicate S true) (h16 : st 16 = List.replicate m true)
    (h18 : st 18 = []) (_h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = []) :
    let tup := bmTuple4 (List.replicate m true) (List.replicate S true) (st rTab) (st rPkt)
    let ans := xor (bmSelfReduceEval (st rPkt) (bmCovFormulaWord p_cov c_cov k_cov m S (st rTab))) flip
    SB (sbKannanCovSR p_cs c_cs k_cs rTab rPkt flip) st (if ans then 1 else 0) st
      (cleanSimConst p_cs c_cs k_cs * (tup.length + 2) ^ (k_cs + 1) +
        65 * (m + S + (st rTab).length + (st rPkt).length + 2)) := by
  intro tup ans
  have hneT : ∀ q : Fin 24, q.val ≤ 10 ∨ 15 ≤ q.val → rTab ≠ q := fun q hq h => by
    subst h; omega
  have hneP : ∀ q : Fin 24, q.val ≤ 10 ∨ 15 ≤ q.val → rPkt ≠ q := fun q hq h => by
    subst h; omega
  have ePk1 := @sb_packPair 24 rTab rPkt 20 21 (hneT 20 (by decide)) (hneT 21 (by decide))
    (hneP 20 (by decide)) (hneP 21 (by decide)) (by decide) st h21
  rw [h20, List.append_nil] at ePk1
  let s1 := sbUpd st 20 (pairProof (st rTab) (st rPkt))
  have ePk2 := @sb_packPair 24 15 20 18 21
    (by decide) (by decide) (by decide) (by decide) (by decide) s1 (by simp [s1, h21])
  rw [show s1 15 = List.replicate S true by simp [s1, h15],
    show s1 20 = pairProof (st rTab) (st rPkt) from sbUpd_self _ _ _,
    show s1 18 = [] by simp [s1, h18], List.length_replicate, List.append_nil] at ePk2
  let p2 := pairProof (List.replicate S true) (pairProof (st rTab) (st rPkt))
  let s2 := sbUpd s1 18 p2
  have eCl20 := sb_clear 20 s2
  rw [show s2 20 = pairProof (st rTab) (st rPkt) by simp [s2, s1]] at eCl20
  let s3 := sbUpd s2 20 []
  have ePk3 := @sb_packPair 24 16 18 0 21
    (by decide) (by decide) (by decide) (by decide) (by decide) s3 (by simp [s3, s2, s1, h21])
  have hs3_0 : s3 0 = [] := by
    dsimp only [s3, s2, s1]; repeat rw [sbUpd_ne _ (by decide)]
    exact hlo 0 (by decide)
  rw [show s3 16 = List.replicate m true by simp [s3, s2, s1, h16],
    show s3 18 = p2 by simp [s3, s2], hs3_0, List.length_replicate, List.append_nil] at ePk3
  let s4 := sbUpd s3 0 tup
  have eCl18 := sb_clear 18 s4
  rw [show s4 18 = p2 by simp [s4, s3, s2]] at eCl18
  let s5 := sbUpd s4 18 []
  have eSim := @sb_cleanSim p_cs c_cs k_cs 13 flip tup s5 (by simp [s5, s4])
    (fun i h1i h10 => by
      dsimp only [s5, s4, s3, s2, s1]
      repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      exact hlo i h10)
  dsimp only at eSim
  rw [hp_cs tup, bmCovSelfReducePacket_bmTuple4] at eSim
  simp only [List.length_replicate] at eSim
  have hxor : ((some (bmSelfReduceEval (st rPkt) (bmCovFormulaWord p_cov c_cov k_cov m S (st rTab))) ==
      some true) ^^ flip) = ans := by
    dsimp only [ans]
    cases bmSelfReduceEval (st rPkt) (bmCovFormulaWord p_cov c_cov k_cov m S (st rTab)) <;>
      cases flip <;> rfl
  rw [hxor] at eSim
  have hfin : (fun i : Fin 24 => if i.val ≤ 10 then [] else s5 i) = st := by
    funext i; by_cases hi : i.val ≤ 10
    · simp only [hi, ↓reduceIte, hlo i hi]
    · simp only [hi, ↓reduceIte]; dsimp only [s5, s4, s3, s2, s1, sbUpd]
      by_cases h18i : i = 18; · subst h18i; simp [h18]
      by_cases h20i : i = 20; · subst h20i; simp [h18i, h20]
      have h0i : i ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [h18i, h20i, h0i]
  rw [hfin] at eSim
  have h1len : (pairProof (st rTab) (st rPkt)).length = 2 * (st rTab).length + (st rPkt).length + 1 := by
    simp [pairProof, SATCertificate.unary_length]; omega
  have h2len : p2.length = 2 * S + (2 * (st rTab).length + (st rPkt).length + 1) + 1 := by
    simp [p2, pairProof, SATCertificate.unary_length]; omega
  exact sb_weaken (sb_seq1 ePk1 (sb_seq1 ePk2 (sb_seq1 eCl20 (sb_seq1 ePk3 (sb_seq1 eCl18 eSim)))))
    (by omega)

private def sbTableDuelCompare (p_et : Program) (c_et k_et : Nat) (p_cs : Program) (c_cs k_cs : Nat) :
    StackBlock 24 2 :=
  sbSeq1 (sbCopyWord 24 12 18 19)
    (sbSeq1 (sbCopyWord 24 13 19 20)
      (sbSeq2 (sbWordLexLt 24 18 19 20)
        (sbSeq1 (sbCopyWord 24 13 18 19)
          (sbSeq1 (sbCopyWord 24 12 19 20)
            (sbSeq2 (sbWordLexLt 24 18 19 20)
              (sbKannanEvalTable p_et c_et k_et)
              (sbKannanCovSR p_cs c_cs k_cs 13 14 false))))
        (sbSeq1 (sbClear 24 14)
          (sbSeq1 (sbCopyWord 24 22 14 18)
            (sbKannanCovSR p_cs c_cs k_cs 12 14 true)))))

private theorem sb_tableDuelCompare {p_cov p_et p_cs : Program} {c_cov k_cov c_et k_et c_cs k_cs : Nat}
    (hp_et : ∀ w : Word, bmEvaluate p_et w (c_et * (w.length + 2) ^ k_et) =
      some (evalTablePacket w))
    (hp_cs : ∀ w : Word, bmEvaluate p_cs w (c_cs * (w.length + 2) ^ k_cs) =
      some (bmCovSelfReducePacket p_cov c_cov k_cov w))
    (S m : Nat) (st : SBState 24) (Bsim : Nat)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h15 : st 15 = List.replicate S true) (h16 : st 16 = List.replicate m true)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = [])
    (hBet : cleanSimConst p_et c_et k_et *
      ((bmTuple3 (SATCertificate.unary m) (st 12) ((st 11).take m)).length + 2) ^ (k_et + 1) ≤ Bsim)
    (hBcs1 : cleanSimConst p_cs c_cs k_cs *
      ((bmTuple4 (List.replicate m true) (List.replicate S true) (st 12) (st 22)).length + 2) ^
        (k_cs + 1) ≤ Bsim)
    (hBcs2 : cleanSimConst p_cs c_cs k_cs *
      ((bmTuple4 (List.replicate m true) (List.replicate S true) (st 13) (st 14)).length + 2) ^
        (k_cs + 1) ≤ Bsim) :
    let res : Bool :=
      if KannanTheorem.wordLexLt (st 12) (st 13) then
        !bmSelfReduceEval (st 22) (bmCovFormulaWord p_cov c_cov k_cov m S (st 12))
      else if KannanTheorem.wordLexLt (st 13) (st 12) then
        bmSelfReduceEval (st 14) (bmCovFormulaWord p_cov c_cov k_cov m S (st 13))
      else evalTable m (st 12) ((st 11).take m)
    ∃ sEnd, SB (sbTableDuelCompare p_et c_et k_et p_cs c_cs k_cs) st (if res then 1 else 0) sEnd
      (Bsim + 65 * S + 80 * m +
        115 * ((st 11).length + (st 12).length + (st 13).length + (st 14).length +
          (st 22).length + 2)) := by
  intro res
  have hRes : ∀ a b : Word,
      sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st 18 a) 19 b) 18 []) 19 []) 20 [] = st := by
    intro a b; funext r; dsimp only [sbUpd]
    by_cases h20r : r = 20; · subst h20r; simp [h20]
    by_cases h19r : r = 19; · subst h19r; simp [h20r, h19]
    by_cases h18r : r = 18; · subst h18r; simp [h20r, h19r, h18]
    simp [h20r, h19r, h18r]
  have eL1a := @sb_copyWord 24 12 18 19 (by decide) (by decide) (by decide) st h19
  rw [h18, List.append_nil] at eL1a
  let sL1 := sbUpd st 18 (st 12)
  have eL1b := @sb_copyWord 24 13 19 20 (by decide) (by decide) (by decide) sL1 (by simp [sL1, h20])
  rw [show sL1 13 = st 13 by simp [sL1], show sL1 19 = [] by simp [sL1, h19], List.append_nil] at eL1b
  let sL2 := sbUpd sL1 19 (st 13)
  have eLex1 := @sb_wordLexLt 24 18 19 20 (by decide) (by decide) (by decide) sL2
    (by simp [sL2, sL1, h20])
  rw [show sL2 18 = st 12 by simp [sL2, sL1], show sL2 19 = st 13 from sbUpd_self _ _ _,
    hRes] at eLex1
  cases h1 : KannanTheorem.wordLexLt (st 12) (st 13) with
  | true =>
      simp only [res, h1, ↓reduceIte] at eLex1 ⊢
      have eCl14 := sb_clear 14 st
      let sC1 := sbUpd st 14 []
      have eCpPB := @sb_copyWord 24 22 14 18 (by decide) (by decide) (by decide) sC1
        (by simp [sC1, h18])
      rw [show sC1 22 = st 22 by simp [sC1], show sC1 14 = [] from sbUpd_self _ _ _,
        List.append_nil] at eCpPB
      let sC2 := sbUpd sC1 14 (st 22)
      have eCov := sb_kannanCovSR hp_cs (rTab := 12) (rPkt := 14)
        (by decide) (by decide) (by decide) (by decide) true S m sC2
        (fun i hi => by
          dsimp only [sC2, sC1]
          repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          exact hlo i hi)
        (by simp [sC2, sC1, h15]) (by simp [sC2, sC1, h16])
        (by simp [sC2, sC1, h18]) (by simp [sC2, sC1, h19])
        (by simp [sC2, sC1, h20]) (by simp [sC2, sC1, h21])
      dsimp only at eCov
      rw [show sC2 12 = st 12 by simp [sC2, sC1], show sC2 14 = st 22 from sbUpd_self _ _ _] at eCov
      have hxorT : ∀ b : Bool, xor b true = !b := fun b => by cases b <;> rfl
      rw [hxorT] at eCov
      exact ⟨sC2, sb_weaken (sb_seq1 eL1a (sb_seq1 eL1b (sb_seq2_1 eLex1
        (sb_seq1 eCl14 (sb_seq1 eCpPB eCov))))) (by omega)⟩
  | false =>
      simp only [res, h1, Bool.false_eq_true, ↓reduceIte] at eLex1 ⊢
      have eL2a := @sb_copyWord 24 13 18 19 (by decide) (by decide) (by decide) st h19
      rw [h18, List.append_nil] at eL2a
      let sM1 := sbUpd st 18 (st 13)
      have eL2b := @sb_copyWord 24 12 19 20 (by decide) (by decide) (by decide) sM1
        (by simp [sM1, h20])
      rw [show sM1 12 = st 12 by simp [sM1], show sM1 19 = [] by simp [sM1, h19],
        List.append_nil] at eL2b
      let sM2 := sbUpd sM1 19 (st 12)
      have eLex2 := @sb_wordLexLt 24 18 19 20 (by decide) (by decide) (by decide) sM2
        (by simp [sM2, sM1, h20])
      rw [show sM2 18 = st 13 by simp [sM2, sM1], show sM2 19 = st 12 from sbUpd_self _ _ _,
        hRes] at eLex2
      cases h2 : KannanTheorem.wordLexLt (st 13) (st 12) with
      | true =>
          simp only [h2, ↓reduceIte] at eLex2 ⊢
          have eCov := sb_kannanCovSR hp_cs (rTab := 13) (rPkt := 14)
            (by decide) (by decide) (by decide) (by decide) false S m st
            hlo h15 h16 h18 h19 h20 h21
          dsimp only at eCov
          have hxorF : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
          rw [hxorF] at eCov
          exact ⟨st, sb_weaken (sb_seq1 eL1a (sb_seq1 eL1b (sb_seq2_0 eLex1
            (sb_seq1 eL2a (sb_seq1 eL2b (sb_seq2_1 eLex2 eCov)))))) (by omega)⟩
      | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at eLex2 ⊢
          have eET := sb_kannanEvalTable hp_et m st hlo h16 h18 h19 h20 h21
          dsimp only at eET
          exact ⟨st, sb_weaken (sb_seq1 eL1a (sb_seq1 eL1b (sb_seq2_0 eLex1
            (sb_seq1 eL2a (sb_seq1 eL2b (sb_seq2_0 eLex2 eET)))))) (by omega)⟩

/-- Reusable 24-register `StackBlock` executing the table-duel body once `r11 = x`, `r12 = u`,
`r13 = v`, `r15 = 1^S`, `r16 = 1^m`, `r17 = 1^(2^m)`, and `0..10 = 14 = 18..23 = []`. -/
def sbTableDuelCore (p_et : Program) (c_et k_et : Nat) (p_cs : Program) (c_cs k_cs : Nat) :
    StackBlock 24 2 :=
  sbSeq2 (sbUnpackPair 24 12 18 14 23)
    (sbSeq1 (sbRevInto 24 18 19)
      (sbSeq1 (sbRevInto 24 19 12)
        (sbSeq1 (sbCopyWord 24 12 18 19)
          (sbSeq1 (sbCopyWord 24 17 19 20)
            (sbSeq2 (sbEqLen 24 18 19 20)
              (sbSeq2 (sbUnpackPair 24 13 18 22 23)
                (sbSeq1 (sbRevInto 24 18 19)
                  (sbSeq1 (sbRevInto 24 19 13)
                    (sbSeq1 (sbCopyWord 24 13 18 19)
                      (sbSeq1 (sbCopyWord 24 17 19 20)
                        (sbSeq2 (sbEqLen 24 18 19 20)
                          (sbTableDuelCompare p_et c_et k_et p_cs c_cs k_cs)
                          (sbRet 1))))))
                (sbRet 1))
              (sbRet 0))))))
    (sbRet 0)

/-- Exact deterministic specification for `sbTableDuelCore`. -/
theorem sb_tableDuelCore {p_cov p_et p_cs : Program} {c_cov k_cov c_et k_et c_cs k_cs : Nat}
    (hp_et : ∀ w : Word, bmEvaluate p_et w (c_et * (w.length + 2) ^ k_et) =
      some (evalTablePacket w))
    (hp_cs : ∀ w : Word, bmEvaluate p_cs w (c_cs * (w.length + 2) ^ k_cs) =
      some (bmCovSelfReducePacket p_cov c_cov k_cov w))
    (c k : Nat) (st : SBState 24) (Bsim : Nat)
    (hS : st 15 = List.replicate (c * ((st 11).length + 1) ^ k) true)
    (hm : st 16 = List.replicate (KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k)) true)
    (h2m : st 17 = List.replicate (2 ^ KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k)) true)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h14 : st 14 = []) (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = [])
    (h21 : st 21 = []) (h22 : st 22 = []) (h23 : st 23 = [])
    (hBet : ∀ t : Word, t.length ≤ (st 12).length →
      let m := KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k)
      cleanSimConst p_et c_et k_et *
        ((bmTuple3 (SATCertificate.unary m) t ((st 11).take m)).length + 2) ^ (k_et + 1) ≤ Bsim)
    (hBcs : ∀ t p : Word, t.length ≤ (st 12).length + (st 13).length →
      p.length ≤ (st 12).length + (st 13).length →
      let S := c * ((st 11).length + 1) ^ k
      let m := KannanTheorem.prefixVarCount S
      cleanSimConst p_cs c_cs k_cs *
        ((bmTuple4 (List.replicate m true) (List.replicate S true) t p).length + 2) ^ (k_cs + 1) ≤
        Bsim) :
    let S := c * ((st 11).length + 1) ^ k
    let m := KannanTheorem.prefixVarCount S
    ∃ sEnd, SB (sbTableDuelCore p_et c_et k_et p_cs c_cs k_cs) st
      (if bmTableDuelRel p_cov c_cov k_cov c k (st 11) (st 12) (st 13) then 1 else 0) sEnd
      (Bsim + 80 * S + 80 * (2 ^ m) + 120 * m +
        160 * ((st 11).length + (st 12).length + (st 13).length + 2)) := by
  intro S m
  have hRes : ∀ (s0 : SBState 24) (a b : Word), s0 18 = [] → s0 19 = [] → s0 20 = [] →
      sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s0 18 a) 19 b) 18 []) 19 []) 20 [] = s0 := by
    intro s0 a b ha hb hc; funext r; dsimp only [sbUpd]
    by_cases h20r : r = 20; · subst h20r; simp [hc]
    by_cases h19r : r = 19; · subst h19r; simp [h20r, hb]
    by_cases h18r : r = 18; · subst h18r; simp [h20r, h19r, ha]
    simp [h20r, h19r, h18r]
  cases huu : unpackPairProof (st 12) with
  | none =>
      simp only [bmTableDuelRel, huu, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨sU, eU, _⟩ := @sb_unpackPair_none 24 12 18 14 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (st 12) st rfl h18 h14 h23 huu
      exact ⟨sU, sb_weaken (sb_seq2_1 eU (sb_ret (0 : Fin 2) sU)) (by omega)⟩
  | some pu =>
      rcases pu with ⟨tA, pktA⟩
      simp only [bmTableDuelRel, huu]
      have hu_eq : st 12 = pairProof tA pktA := unpackPairProof_sound huu
      have hu_len : (st 12).length = 2 * tA.length + pktA.length + 1 := by
        rw [hu_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have eU := @sb_unpackPair_some 24 12 18 14 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        tA pktA st hu_eq h18 h14 h23
      rw [← hu_eq] at eU
      let sU := sbUpd (sbUpd (sbUpd st 12 []) 18 tA) 14 pktA
      have eR1 := @sb_revInto 24 18 19 (by decide) sU
      rw [show sU 18 = tA by simp [sU], show sU 19 = [] by simp [sU, h19], List.append_nil] at eR1
      let sR1 := sbUpd (sbUpd sU 18 []) 19 tA.reverse
      have eR2 := @sb_revInto 24 19 12 (by decide) sR1
      rw [show sR1 19 = tA.reverse from sbUpd_self _ _ _, show sR1 12 = [] by simp [sR1, sU],
        List.reverse_reverse, List.append_nil, List.length_reverse] at eR2
      have hsA_eq : sbUpd (sbUpd sR1 19 []) 12 tA = sbUpd (sbUpd st 12 tA) 14 pktA := by
        funext r; dsimp only [sR1, sU, sbUpd]
        by_cases h12r : r = 12; · subst h12r; simp
        by_cases h19r : r = 19; · subst h19r; simp [h19]
        by_cases h18r : r = 18; · subst h18r; simp [h18]
        by_cases h14r : r = 14; · subst h14r; simp [h12r, h19r, h18r]
        simp [h12r, h19r, h18r, h14r]
      rw [hsA_eq] at eR2
      let sA := sbUpd (sbUpd st 12 tA) 14 pktA
      have eCpA := @sb_copyWord 24 12 18 19 (by decide) (by decide) (by decide) sA (by simp [sA, h19])
      rw [show sA 12 = tA by simp [sA], show sA 18 = [] by simp [sA, h18], List.append_nil] at eCpA
      let sA1 := sbUpd sA 18 tA
      have eCp2A := @sb_copyWord 24 17 19 20 (by decide) (by decide) (by decide) sA1
        (by simp [sA1, sA, h20])
      rw [show sA1 17 = List.replicate (2 ^ m) true by simp [sA1, sA, h2m, S, m],
        show sA1 19 = [] by simp [sA1, sA, h19], List.length_replicate, List.append_nil] at eCp2A
      let sA2 := sbUpd sA1 19 (List.replicate (2 ^ m) true)
      have eEqA := @sb_eqLen 24 18 19 20 (by decide) (by decide) (by decide) sA2
        (by simp [sA2, sA1, sA, h20])
      rw [show sA2 18 = tA by simp [sA2, sA1],
        show sA2 19 = List.replicate (2 ^ m) true from sbUpd_self _ _ _,
        List.length_replicate, hRes sA _ _ (by simp [sA, h18]) (by simp [sA, h19])
          (by simp [sA, h20])] at eEqA
      by_cases hAlen : tA.length = 2 ^ m
      · have hAlen' : tA.length = 2 ^ KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k) :=
          hAlen
        simp only [hAlen, ↓reduceIte] at eEqA
        simp only [hAlen', decide_true, ↓reduceIte]
        cases huv : unpackPairProof (st 13) with
        | none =>
            simp only [↓reduceIte]
            obtain ⟨sV, eV, _⟩ := @sb_unpackPair_none 24 13 18 22 23
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (st 13) sA (by simp [sA]) (by simp [sA, h18]) (by simp [sA, h22])
              (by simp [sA, h23]) huv
            exact ⟨sV, sb_weaken (sb_seq2_0 eU (sb_seq1 eR1 (sb_seq1 eR2 (sb_seq1 eCpA (sb_seq1 eCp2A
              (sb_seq2_0 eEqA (sb_seq2_1 eV (sb_ret (1 : Fin 2) sV)))))))) (by omega)⟩
        | some pv =>
            rcases pv with ⟨tB, pktB⟩
            have hv_eq : st 13 = pairProof tB pktB := unpackPairProof_sound huv
            have hv_len : (st 13).length = 2 * tB.length + pktB.length + 1 := by
              rw [hv_eq]; simp [pairProof, SATCertificate.unary_length]; omega
            have eV := @sb_unpackPair_some 24 13 18 22 23
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              tB pktB sA (by simp [sA, hv_eq]) (by simp [sA, h18]) (by simp [sA, h22])
              (by simp [sA, h23])
            rw [← hv_eq] at eV
            let sV := sbUpd (sbUpd (sbUpd sA 13 []) 18 tB) 22 pktB
            have eR3 := @sb_revInto 24 18 19 (by decide) sV
            rw [show sV 18 = tB by simp [sV], show sV 19 = [] by simp [sV, sA, h19],
              List.append_nil] at eR3
            let sR3 := sbUpd (sbUpd sV 18 []) 19 tB.reverse
            have eR4 := @sb_revInto 24 19 13 (by decide) sR3
            rw [show sR3 19 = tB.reverse from sbUpd_self _ _ _, show sR3 13 = [] by simp [sR3, sV],
              List.reverse_reverse, List.append_nil, List.length_reverse] at eR4
            have hsB_eq : sbUpd (sbUpd sR3 19 []) 13 tB = sbUpd (sbUpd sA 13 tB) 22 pktB := by
              funext r; dsimp only [sR3, sV, sbUpd]
              by_cases h13r : r = 13; · subst h13r; simp
              by_cases h19r : r = 19; · subst h19r; simp [sA, h19]
              by_cases h18r : r = 18; · subst h18r; simp [sA, h18]
              by_cases h22r : r = 22; · subst h22r; simp [h13r, h19r, h18r]
              simp [h13r, h19r, h18r, h22r]
            rw [hsB_eq] at eR4
            let sB := sbUpd (sbUpd sA 13 tB) 22 pktB
            have hsB_lo : ∀ i : Fin 24, i.val ≤ 10 → sB i = [] := fun i hi => by
              dsimp only [sB, sA]
              repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
              exact hlo i hi
            have eCpB := @sb_copyWord 24 13 18 19 (by decide) (by decide) (by decide) sB
              (by simp [sB, sA, h19])
            rw [show sB 13 = tB by simp [sB], show sB 18 = [] by simp [sB, sA, h18],
              List.append_nil] at eCpB
            let sB1 := sbUpd sB 18 tB
            have eCp2B := @sb_copyWord 24 17 19 20 (by decide) (by decide) (by decide) sB1
              (by simp [sB1, sB, sA, h20])
            rw [show sB1 17 = List.replicate (2 ^ m) true by simp [sB1, sB, sA, h2m, S, m],
              show sB1 19 = [] by simp [sB1, sB, sA, h19], List.length_replicate,
              List.append_nil] at eCp2B
            let sB2 := sbUpd sB1 19 (List.replicate (2 ^ m) true)
            have eEqB := @sb_eqLen 24 18 19 20 (by decide) (by decide) (by decide) sB2
              (by simp [sB2, sB1, sB, sA, h20])
            rw [show sB2 18 = tB by simp [sB2, sB1],
              show sB2 19 = List.replicate (2 ^ m) true from sbUpd_self _ _ _,
              List.length_replicate, hRes sB _ _ (by simp [sB, sA, h18])
                (by simp [sB, sA, h19]) (by simp [sB, sA, h20])] at eEqB
            by_cases hBlen : tB.length = 2 ^ m
            · have hBlen' : tB.length =
                  2 ^ KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k) := hBlen
              simp only [hBlen, ↓reduceIte] at eEqB
              simp only [hBlen', decide_true, ↓reduceIte]
              have hsB11 : sB 11 = st 11 := by simp [sB, sA]
              have hsB12 : sB 12 = tA := by simp [sB, sA]
              have hsB13 : sB 13 = tB := by simp [sB]
              have hsB14 : sB 14 = pktA := by simp [sB, sA]
              have hsB22 : sB 22 = pktB := sbUpd_self _ _ _
              obtain ⟨sEnd, eCmp⟩ := sb_tableDuelCompare hp_et hp_cs S m sB Bsim hsB_lo
                (by simp [sB, sA, hS, S]) (by simp [sB, sA, hm, S, m])
                (by simp [sB, sA, h18]) (by simp [sB, sA, h19])
                (by simp [sB, sA, h20]) (by simp [sB, sA, h21])
                (by rw [hsB11, hsB12]; exact hBet tA (by omega))
                (by rw [hsB12, hsB22]; exact hBcs tA pktB (by omega) (by omega))
                (by rw [hsB13, hsB14]; exact hBcs tB pktA (by omega) (by omega))
              rw [hsB11, hsB12, hsB13, hsB14, hsB22] at eCmp
              exact ⟨sEnd, sb_weaken (sb_seq2_0 eU (sb_seq1 eR1 (sb_seq1 eR2 (sb_seq1 eCpA (sb_seq1 eCp2A
                (sb_seq2_0 eEqA (sb_seq2_0 eV (sb_seq1 eR3 (sb_seq1 eR4 (sb_seq1 eCpB
                  (sb_seq1 eCp2B (sb_seq2_0 eEqB eCmp)))))))))))) (by omega)⟩
            · have hBlen' : tB.length ≠
                  2 ^ KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k) := hBlen
              simp only [hBlen, ↓reduceIte] at eEqB
              simp only [hBlen', decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨sB, sb_weaken (sb_seq2_0 eU (sb_seq1 eR1 (sb_seq1 eR2 (sb_seq1 eCpA (sb_seq1 eCp2A
                (sb_seq2_0 eEqA (sb_seq2_0 eV (sb_seq1 eR3 (sb_seq1 eR4 (sb_seq1 eCpB
                  (sb_seq1 eCp2B (sb_seq2_1 eEqB (sb_ret (1 : Fin 2) sB))))))))))))) (by omega)⟩
      · have hAlen' : tA.length ≠
            2 ^ KannanTheorem.prefixVarCount (c * ((st 11).length + 1) ^ k) := hAlen
        simp only [hAlen, ↓reduceIte] at eEqA
        simp only [hAlen', decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sA, sb_weaken (sb_seq2_0 eU (sb_seq1 eR1 (sb_seq1 eR2 (sb_seq1 eCpA (sb_seq1 eCp2A
          (sb_seq2_1 eEqA (sb_ret (0 : Fin 2) sA))))))) (by omega)⟩

private def sbTableDuel (c k : Nat) (p_et : Program) (c_et k_et : Nat)
    (p_cs : Program) (c_cs k_cs : Nat) : StackBlock 24 2 :=
  sbSeq2 (sbUnpackPair 24 0 11 18 23)
    (sbSeq2 (sbUnpackPair 24 18 12 13 23)
      (sbSeq1 (sbKannanParams c k)
        (sbTableDuelCore p_et c_et k_et p_cs c_cs k_cs))
      (sbRet 0))
    (sbRet 0)

private theorem td_arith_bounds (c k xLen pktLen : Nat) (hx : xLen ≤ pktLen)
    (Km D : Nat) (hD1 : 2 * k + 2 ≤ D) (hD2 : k * Km + 1 ≤ D) (hD3 : Km + 1 ≤ D) :
    let N := xLen + 1
    let S := c * N ^ k
    let m := KannanTheorem.prefixVarCount S
    let C_S := c + 1
    let A_S := 12 * C_S + 24
    let P := (pktLen + 2) ^ D
    ((7 * xLen + 7) + 1 + ((k + 1) * (N ^ k * (7 * N + 14) + 5)) +
      (c * (7 * N ^ k + 7) + 1) + (2 * N + 2) + (2 * N ^ k + 2) +
      ((S + 2) * (60 * S + 80) + 10) ≤
      (200 * (C_S + 2) ^ 2 + 100 * k + 500) * P) ∧
    (80 * S + 80 * (2 ^ m) + 120 * m ≤ 300 * (C_S + 2) ^ 2 * P + 500 * P) ∧
    (∀ aLen bLen : Nat, aLen ≤ pktLen → bLen ≤ pktLen →
      (2 * m + (2 * S + (2 * aLen + bLen + 1) + 1) + 1 + 2) ^ Km ≤ A_S ^ Km * P ∧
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
    have h1 : S + 2 ≤ (C_S + 2) * (pktLen + 2) ^ k := by rw [Nat.add_mul]; omega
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
      calc (k + 1) * (N ^ k * (7 * N + 14) + 5) ≤ (k + 1) * (30 * P) := Nat.mul_le_mul_left _ hinner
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
    have hCS_D : 14 * C_S * P ≤ 20 * (C_S + 2) ^ 2 * P := Nat.mul_le_mul_right _ (by omega)
    have h200_le : 80 * (C_S + 2) ^ 2 * P + 20 * (C_S + 2) ^ 2 * P ≤ 200 * (C_S + 2) ^ 2 * P := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hExp : (200 * (C_S + 2) ^ 2 + 100 * k + 500) * P =
        200 * (C_S + 2) ^ 2 * P + 100 * k * P + 500 * P := by ring
    have hKstep : (30 * k + 30) * P ≤ 100 * k * P + 30 * P := by
      have := Nat.mul_le_mul_right P (show 30 * k ≤ 100 * k by omega)
      rw [Nat.add_mul]; omega
    omega
  · have h1 : 80 * S + 80 * (2 ^ m) + 120 * m ≤ 480 * S + 200 := by omega
    have h2 : 480 * S ≤ 480 * C_S * P := by
      have := Nat.mul_le_mul_left 480 hS_leD; rwa [← Nat.mul_assoc 480 C_S] at this
    have h3 : 480 * C_S ≤ 300 * (C_S + 2) ^ 2 := by omega
    have h4 : 480 * C_S * P ≤ 300 * (C_S + 2) ^ 2 * P := Nat.mul_le_mul_right P h3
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
    have hAS_eq : A_S * (pktLen + 2) ^ max k 1 =
        12 * (C_S * (pktLen + 2) ^ max k 1) + 24 * (pktLen + 2) ^ max k 1 := by
      dsimp only [A_S]; ring
    have hExp : max k 1 * Km ≤ D := by
      by_cases hk0 : k = 0
      · subst hk0; simp; omega
      · rw [max_eq_left (by omega)]; omega
    have hLift : ∀ z : Nat, z ≤ A_S * (pktLen + 2) ^ max k 1 → z ^ Km ≤ A_S ^ Km * P := by
      intro z hz
      have h1 := Nat.pow_le_pow_left hz Km
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hExp))
    exact ⟨hLift _ (by omega), hLift _ (by omega)⟩

/-- Clocked uniform decidability of `bmTableDuelPacket p_cov c_cov k_cov c k` in `InBM_P`
(`LEM`-free constructive). -/
theorem bmTableDuelPacket_inBM_P (p_cov : Program) (c_cov k_cov c k : Nat) :
    InBM_P (bmTableDuelPacket p_cov c_cov k_cov c k) := by
  obtain ⟨p_et, c_et, k_et, hp_et⟩ := evalTable_inBM_P
  obtain ⟨p_cs, c_cs, k_cs, hp_cs⟩ := bmCovSelfReducePacket_inBM_P p_cov c_cov k_cov
  let Km := max k_et k_cs + 1
  let D := max (2 * k + 2) (max (k * Km + 1) (Km + 1))
  let C_S := c + 1
  let A_S := 12 * C_S + 24
  let C_sim := (cleanSimConst p_et c_et k_et + cleanSimConst p_cs c_cs k_cs) * A_S ^ Km
  let C_tot := C_sim + 500 * (C_S + 2) ^ 2 + 100 * k + 2000
  refine sb_poly (by omega : 0 < 24) (sbTableDuel c k p_et c_et k_et p_cs c_cs k_cs)
    (bmTableDuelPacket p_cov c_cov k_cov c k) C_tot D fun pkt => ?_
  let st0 : SBState 24 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 24, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpowD1 : pkt.length + 2 ≤ (pkt.length + 2) ^ D := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ D by dsimp only [D]; omega)
    rwa [Nat.pow_one] at this
  have hCtot_ge : 2000 * (pkt.length + 2) ^ D ≤ C_tot * (pkt.length + 2) ^ D :=
    Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [bmTableDuelPacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨x, uv⟩
      have hp1_eq : pkt = pairProof x uv := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * x.length + uv.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        x uv st0 hp1_eq (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 x) 18 uv
      cases hu2 : unpackPairProof uv with
      | none =>
          simp only [bmTableDuelPacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 24 18 12 13 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            uv s1 (sbUpd_self _ _ _) (by simp [s1, hst0 12 (by decide)])
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 23 (by decide)]) hu2
          exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
      | some p2 =>
          rcases p2 with ⟨u, v⟩
          have hp2_eq : uv = pairProof u v := unpackPairProof_sound hu2
          have hp2_len : uv.length = 2 * u.length + v.length + 1 := by
            rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          simp only [bmTableDuelPacket, hu1, hu2]
          have e2 := @sb_unpackPair_some 24 18 12 13 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            u v s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 12 (by decide)])
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 23 (by decide)])
          rw [← hp2_eq] at e2
          let s2 := sbUpd (sbUpd (sbUpd s1 18 []) 12 u) 13 v
          set S := c * (x.length + 1) ^ k
          set m := KannanTheorem.prefixVarCount S
          obtain ⟨hParamBd, h2m_slack, hSimPow⟩ := td_arith_bounds c k x.length pkt.length
            (by omega) Km D (by dsimp only [D]; omega) (by dsimp only [D]; omega)
            (by dsimp only [D]; omega)
          change _ ≤ (200 * (C_S + 2) ^ 2 + 100 * k + 500) * (pkt.length + 2) ^ D at hParamBd
          change 80 * S + 80 * (2 ^ m) + 120 * m ≤
              300 * (C_S + 2) ^ 2 * (pkt.length + 2) ^ D + 500 * (pkt.length + 2) ^ D at h2m_slack
          have eParam := sb_kannanParams c k s2
            (by simp [s2, s1, hst0 15 (by decide)]) (by simp [s2, s1, hst0 16 (by decide)])
            (by simp [s2, s1, hst0 17 (by decide)]) (by simp [s2])
            (by simp [s2, s1, hst0 19 (by decide)]) (by simp [s2, s1, hst0 20 (by decide)])
            (by simp [s2, s1, hst0 21 (by decide)])
          dsimp only at eParam
          rw [show s2 11 = x by simp [s2, s1]] at eParam
          have eParam' := sb_weaken eParam hParamBd
          let sP := sbUpd (sbUpd (sbUpd s2 15 (List.replicate S true))
            16 (List.replicate m true)) 17 (List.replicate (2 ^ m) true)
          have hsP11 : sP 11 = x := by simp [sP, s2, s1]
          have hsP12 : sP 12 = u := by simp [sP, s2]
          have hsP13 : sP 13 = v := by simp [sP, s2]
          have hsP_lo : ∀ i : Fin 24, i.val ≤ 10 → sP i = [] := fun i hi => by
            dsimp only [sP, s2, s1]
            by_cases h0i : i = 0
            · subst h0i; simp [sbUpd]
            · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
              exact hst0 i (fun h => h0i (Fin.ext h))
          let Bsim := C_sim * (pkt.length + 2) ^ D
          obtain ⟨sEnd, eCore⟩ := sb_tableDuelCore hp_et hp_cs c k sP Bsim
            (by rw [hsP11]; simp [sP, S]) (by rw [hsP11]; simp [sP, S, m])
            (by rw [hsP11]; simp [sP, S, m])
            hsP_lo (by simp [sP, s2, s1, hst0 14 (by decide)]) (by simp [sP, s2])
            (by simp [sP, s2, s1, hst0 19 (by decide)]) (by simp [sP, s2, s1, hst0 20 (by decide)])
            (by simp [sP, s2, s1, hst0 21 (by decide)]) (by simp [sP, s2, s1, hst0 22 (by decide)])
            (by simp [sP, s2, s1, hst0 23 (by decide)])
            (fun t ht => by
              rw [hsP12] at ht; rw [hsP11]
              have htk : (x.take m).length ≤ pkt.length := by simp; omega
              have hlen : (bmTuple3 (SATCertificate.unary m) t (x.take m)).length + 2 =
                  2 * (m + 1) + (2 * t.length + (x.take m).length + 1) + 1 + 2 := by
                simp [bmTuple3, pairProof, SATCertificate.unary_length]; omega
              have hpow : ((bmTuple3 (SATCertificate.unary m) t (x.take m)).length + 2) ^ (k_et + 1) ≤
                  A_S ^ Km * (pkt.length + 2) ^ D :=
                le_trans (Nat.pow_le_pow_right (by omega) (show k_et + 1 ≤ Km by dsimp only [Km]; omega))
                  (by rw [hlen]; exact (hSimPow t.length (x.take m).length (by omega) htk).2)
              have h1 := Nat.mul_le_mul_left (cleanSimConst p_et c_et k_et) hpow
              rw [← Nat.mul_assoc] at h1
              exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
            (fun t p ht hp' => by
              rw [hsP12, hsP13] at ht hp'; rw [hsP11]
              have hlen : (bmTuple4 (List.replicate m true) (List.replicate S true) t p).length + 2 =
                  2 * m + (2 * S + (2 * t.length + p.length + 1) + 1) + 1 + 2 := by
                simp [bmTuple4, pairProof, SATCertificate.unary_length]; omega
              have hpow : ((bmTuple4 (List.replicate m true) (List.replicate S true) t p).length + 2) ^
                  (k_cs + 1) ≤ A_S ^ Km * (pkt.length + 2) ^ D :=
                le_trans (Nat.pow_le_pow_right (by omega) (show k_cs + 1 ≤ Km by dsimp only [Km]; omega))
                  (by rw [hlen]; exact (hSimPow t.length p.length (by omega) (by omega)).1)
              have h1 := Nat.mul_le_mul_left (cleanSimConst p_cs c_cs k_cs) hpow
              rw [← Nat.mul_assoc] at h1
              exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
          rw [hsP11, hsP12, hsP13] at eCore
          change SB _ sP _ sEnd (Bsim + 80 * S + 80 * (2 ^ m) + 120 * m +
            160 * (x.length + u.length + v.length + 2)) at eCore
          have hCsplit : C_tot * (pkt.length + 2) ^ D =
              Bsim + (200 * (C_S + 2) ^ 2 + 100 * k + 500) * (pkt.length + 2) ^ D +
              300 * (C_S + 2) ^ 2 * (pkt.length + 2) ^ D + 1500 * (pkt.length + 2) ^ D := by
            dsimp only [C_tot, Bsim]; ring
          exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 eParam' eCore))) (by omega)⟩

/-- **Clocked `O₂^p` Membership of `KannanTheorem.kannanHardLang` under `SAT ∈ P/poly`
(`LEM`-free constructive):** If `SATCertificate.satWord ∈ InPPoly`, then for every `(c, k)`,
`KannanTheorem.kannanHardLang c k ∈ InBM_O2P`. -/
theorem kannanHardLang_inBM_O2P_of_inPPoly_satWord (c k : Nat)
    (h_sat : InPPoly SATCertificate.satWord) :
    InBM_O2P (KannanTheorem.kannanHardLang c k) := by
  obtain ⟨c_s, k_s, hC⟩ := h_sat
  obtain ⟨p_cov, c_cov, k_cov, hp_cov⟩ := bmCovPad_inBM_P
  obtain ⟨p_td, ct_td, kt_td, hp_td⟩ := bmTableDuelPacket_inBM_P p_cov c_cov k_cov c k
  let M_c := bmCovMaxConst p_cov c_cov k_cov
  let M_k := bmCovMaxExp k_cov
  let A_M := M_c * (c + 2) ^ M_k + 2
  let D_M := k * M_k
  let K_wit := max k (D_M * (k_s + 1))
  let C_wit := (4 * c + 5) + (2 * c_s + 3) * A_M ^ (k_s + 1)
  refine ⟨p_td, C_wit, K_wit, C_wit, K_wit, ct_td, kt_td, fun n => ?_⟩
  let S := c * (n + 1) ^ k
  let m := KannanTheorem.prefixVarCount S
  have hS_pos : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
  have h2m_le : 2 ^ m ≤ 2 * S + 1 := (KannanTheorem.prefixVarCount_spec S).2.1
  have hm_le : m ≤ 2 * S + 1 := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2m_le
  let M := M_c * (S + 2) ^ M_k
  obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (M + 1) fun r _ => hC r
  let pkt₀ := encodeCircuitPacket Cs
  let T_hard := firstHardTable m S
  have hTh_len : T_hard.length = 2 ^ m := (firstHardTable_spec hS_pos).1
  have h1n : 1 ≤ n + 1 := Nat.succ_pos n
  have hS2_le : S + 2 ≤ (c + 2) * (n + 1) ^ k := by
    have h1k : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k _ h1n
    dsimp only [S]; rw [Nat.add_mul]; omega
  have hM2_le : M + 2 ≤ A_M * (n + 1) ^ D_M := by
    have hM_le : M ≤ M_c * (c + 2) ^ M_k * (n + 1) ^ D_M := by
      dsimp only [M, D_M]
      calc M_c * (S + 2) ^ M_k ≤ M_c * ((c + 2) * (n + 1) ^ k) ^ M_k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS2_le M_k)
        _ = M_c * ((c + 2) ^ M_k * ((n + 1) ^ k) ^ M_k) := by rw [Nat.mul_pow]
        _ = M_c * (c + 2) ^ M_k * (n + 1) ^ (k * M_k) := by rw [← Nat.pow_mul, ← Nat.mul_assoc]
    have h1D : 1 ≤ (n + 1) ^ D_M := Nat.one_le_pow _ _ h1n
    dsimp only [A_M]; rw [Nat.add_mul]; omega
  have hpkt_len : pkt₀.length ≤ (2 * c_s + 3) * A_M ^ (k_s + 1) * (n + 1) ^ K_wit := by
    have hraw := encodeCircuitPacket_length_le hCs_len (fun r hr => (hCs r hr).1)
    calc pkt₀.length ≤ (2 * c_s + 3) * (M + 1) ^ (k_s + 1) := hraw
      _ ≤ (2 * c_s + 3) * (M + 2) ^ (k_s + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (2 * c_s + 3) * (A_M * (n + 1) ^ D_M) ^ (k_s + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM2_le _)
      _ = (2 * c_s + 3) * (A_M ^ (k_s + 1) * ((n + 1) ^ D_M) ^ (k_s + 1)) := by rw [Nat.mul_pow]
      _ = (2 * c_s + 3) * A_M ^ (k_s + 1) * (n + 1) ^ (D_M * (k_s + 1)) := by
          rw [← Nat.pow_mul, ← Nat.mul_assoc]
      _ ≤ (2 * c_s + 3) * A_M ^ (k_s + 1) * (n + 1) ^ K_wit :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1n (le_max_right _ _))
  have hu_len : (pairProof T_hard pkt₀).length ≤ C_wit * (n + 1) ^ K_wit := by
    have h1K : 1 ≤ (n + 1) ^ K_wit := Nat.one_le_pow _ _ h1n
    have hkK : (n + 1) ^ k ≤ (n + 1) ^ K_wit := Nat.pow_le_pow_right h1n (le_max_left _ _)
    have h2Th : 2 * T_hard.length + 1 ≤ (4 * c + 5) * (n + 1) ^ K_wit := by
      have h4S : 4 * S ≤ 4 * c * (n + 1) ^ K_wit := by
        dsimp only [S]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hkK
      have h5 : (4 * c + 5) * (n + 1) ^ K_wit = 4 * c * (n + 1) ^ K_wit + 5 * (n + 1) ^ K_wit := by ring
      omega
    have hpair : (pairProof T_hard pkt₀).length = 2 * T_hard.length + pkt₀.length + 1 := by
      simp [pairProof, SATCertificate.unary_length]; omega
    have hCsplit : C_wit * (n + 1) ^ K_wit =
        (4 * c + 5) * (n + 1) ^ K_wit + (2 * c_s + 3) * A_M ^ (k_s + 1) * (n + 1) ^ K_wit := by
      dsimp only [C_wit]; ring
    omega
  refine ⟨pairProof T_hard pkt₀, pairProof T_hard pkt₀, hu_len, hu_len, fun x hx => ?_⟩
  have hComp : ∀ T' : Word, T'.length = 2 ^ m → T' ∈ coveredTables m S →
      bmSelfReduceEval pkt₀ (bmCovFormulaWord p_cov c_cov k_cov m S T') = true := by
    intro T' hT' hcov
    rw [bmCovFormulaWord_eq]
    have hsatF : FiniteSearch.Satisfiable (bmCovFormula p_cov c_cov k_cov m S T') :=
      (bmCovFormula_satisfiable_iff hp_cov m S T').mpr hcov
    refine bmSelfReduceEval_complete Cs _ (fun l hl => ?_) hsatF
    rw [← bmCovFormulaWord_eq] at hl
    have hflen : (bmCovFormulaWord p_cov c_cov k_cov m S T').length ≤ M :=
      bmCovFormulaWord_length_le p_cov c_cov k_cov m S T' hm_le (by omega)
    have hl_lt : l < Cs.length := by omega
    exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2⟩
  have hSpec := bmTableDuelRel_spec (c := c) (k := k) hp_cov x pkt₀ (by simpa only [hx] using hComp)
  dsimp only at hSpec
  rw [hx] at hSpec
  constructor
  · intro htrue v' _
    dsimp only
    rw [hp_td (bmTuple3 x (pairProof T_hard pkt₀) v')]
    simp only [bmTableDuelPacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
    rw [hSpec.1 htrue v']
  · intro hfalse u' _
    dsimp only
    rw [hp_td (bmTuple3 x u' (pairProof T_hard pkt₀))]
    simp only [bmTableDuelPacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
    rw [hSpec.2 hfalse u']

/-- **Clocked Karp–Lipton Collapse to `O₂^p` (`LEM`-free constructive):**
Under `InPPoly SATCertificate.satWord`, both `SATCertificate.satWord` and every
`KannanTheorem.kannanHardLang c k` lie in uniform clocked `InBM_O2P`. -/
theorem inBM_o2p_karp_lipton_collapse (h_sat : InPPoly SATCertificate.satWord) :
    InBM_O2P SATCertificate.satWord ∧ ∀ c k : Nat, InBM_O2P (KannanTheorem.kannanHardLang c k) :=
  ⟨satWord_inBM_O2P_of_inPPoly h_sat, fun c k => kannanHardLang_inBM_O2P_of_inPPoly_satWord c k h_sat⟩

/-- **A.e. Clocked `O₂^p` Hardness Branch (`LEM`-free constructive):**
Whenever `SATCertificate.satWord ∈ P/poly`, `KannanTheorem.kannanHardLang c k ∈ InBM_O2P` and
fails `SIZE(c * (n + 1) ^ k)` for all `n ≥ 2 ^ (c + k + 5)`. -/
theorem inBM_o2p_kannan_ae_if_satWord_poly (c k : Nat) (h_sat : InPPoly SATCertificate.satWord) :
    InBM_O2P (KannanTheorem.kannanHardLang c k) ∧
      ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
        ¬HasCircuitOfBitSize (KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k) :=
  ⟨kannanHardLang_inBM_O2P_of_inPPoly_satWord c k h_sat,
    fun _ hn => KannanTheorem.kannanHardLang_not_size_ae c k hn⟩

/-- **Double-Negation `O₂^p` Dichotomy (`LEM`-free constructive):**
Zero-`LEM` double-negation form of the clocked Chakaravarthy–Roy dichotomy. -/
theorem inBM_o2p_kannan_double_neg_dichotomy (c k : Nat) :
    ¬¬((¬InPPoly SATCertificate.satWord) ∨
        (InBM_O2P (KannanTheorem.kannanHardLang c k) ∧
          ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
            ¬HasCircuitOfBitSize (KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  intro hnot
  apply hnot
  refine Or.inl fun hsat => hnot (Or.inr (inBM_o2p_kannan_ae_if_satWord_poly c k hsat))

/-- **Unconditional Clocked `S₂^p` Kannan Circuit Lower Bound (`InBM_S2P ⊈ SIZE(c * (n + 1)^k)`):**
For every `(c, k : Nat)`, there exists a language `L ∈ InBM_S2P` decided by an explicit polynomial-time
clocked `BinaryMachine` symmetric-alternation verifier that fails `SIZE(c * (n + 1)^k)` infinitely often. -/
theorem inBM_s2p_kannan_circuit_lower_bound (c k : Nat) :
    ∃ L : Word → Bool, InBM_S2P L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  by_cases h_sat : InPPoly SATCertificate.satWord
  · refine ⟨KannanTheorem.kannanHardLang c k,
      inBM_O2P_implies_inBM_S2P (kannanHardLang_inBM_O2P_of_inPPoly_satWord c k h_sat),
      fun N₀ => ⟨max N₀ (2 ^ (c + k + 5)), Nat.le_max_left _ _,
        KannanTheorem.kannanHardLang_not_size_ae c k (Nat.le_max_right _ _)⟩⟩
  · refine ⟨SATCertificate.satWord, satWord_inBM_S2P, fun N₀ => ?_⟩
    by_cases hwin : ∀ n : Nat, N₀ ≤ n → HasCircuitOfBitSize SATCertificate.satWord n (c * (n + 1) ^ k)
    · exact False.elim (h_sat (KannanTheorem.eventually_size_implies_inPPoly
        (fun n hn => hwin n hn)))
    · obtain ⟨n, hn⟩ := Classical.not_forall.mp hwin
      exact ⟨n, (Classical.not_imp.mp hn).1, (Classical.not_imp.mp hn).2⟩

/-- **Unconditional Clocked `Σ₂^p` Two-Language Kannan Circuit Lower Bound:**
For every `(c, k : Nat)`, there exists `L ∈ InBM_Sigma2` outside `SIZE(c * (n + 1)^k)` infinitely
often, obtained directly from `inBM_s2p_kannan_circuit_lower_bound` via `inBM_S2P_implies_inBM_Sigma2`. -/
theorem inBM_sigma2_kannan_two_language_lower_bound (c k : Nat) :
    ∃ L : Word → Bool, InBM_Sigma2 L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  obtain ⟨L, hS2P, hHard⟩ := inBM_s2p_kannan_circuit_lower_bound c k
  exact ⟨L, inBM_S2P_implies_inBM_Sigma2 hS2P, hHard⟩

/-! ## Section 2: Constructive `LEM`-Free Single-Language Kannan -/

/-- Monomial leading constant `M_c * (c * 2^k + 2) ^ M_k` for the table-coverage formula budget
at length `d` (`S = c * 2^k * (d + 1)^k`). -/
def bmSKFormulaConst (M_c M_k c k : Nat) : Nat :=
  M_c * (c * 2 ^ k + 2) ^ M_k

/-- Monomial exponent `k * M_k` for `bmSKFormulaMax`. -/
def bmSKFormulaExp (M_k k : Nat) : Nat :=
  k * M_k

/-- Explicit monomial formula-length budget `bmSKFormulaConst * (d + 2) ^ bmSKFormulaExp` bounding
all Cook–Levin table-coverage formulas for `S = c * 2^k * (d + 1)^k`. -/
def bmSKFormulaMax (M_c M_k c k d : Nat) : Nat :=
  bmSKFormulaConst M_c M_k c k * (d + 2) ^ bmSKFormulaExp M_k k

/-- Monomial leading constant `(bmSKFormulaConst + 1) ^ (k + 1)` for `bmSKPktBudget`. -/
def bmSKPktConst (M_c M_k c k : Nat) : Nat :=
  (bmSKFormulaConst M_c M_k c k + 1) ^ (k + 1)

/-- Monomial exponent `bmSKFormulaExp * (k + 1) + 1` for `bmSKPktBudget`. -/
def bmSKPktExp (M_k k : Nat) : Nat :=
  bmSKFormulaExp M_k k * (k + 1) + 1

/-- Explicit monomial packet-size budget `bmSKPktConst * (d + 2) ^ bmSKPktExp` for certified SAT
circuit packets on length-`d` payloads. -/
def bmSKPktBudget (M_c M_k c k d : Nat) : Nat :=
  bmSKPktConst M_c M_k c k * (d + 2) ^ bmSKPktExp M_k k

/-- Computable Boolean check testing whether some raw packet of length `≤ B` is certified for
`bmCheckPacketPair` up to formula length `M`. -/
def bmHasCertifiedPkt (M B : Nat) : Bool :=
  (wordsUpTo B).any fun pkt => bmCheckPacketCertifiedBool M pkt

/-- **Single-Language Constructive Clocked Kannan Language (`bmSingleKannanLang`):**
- `[] ↦ false`,
- `false :: y ↦ SATCertificate.satWord y`,
- `true :: y ↦ KannanTheorem.kannanHardLang (c * 2 ^ k) k y` iff a certified packet exists within
  `(bmSKFormulaMax M_c M_k c k |y|, bmSKPktBudget M_c M_k c k |y|)`; `false` otherwise. -/
def bmSingleKannanLang (M_c M_k c k : Nat) : Word → Bool
  | [] => false
  | false :: y => SATCertificate.satWord y
  | true :: y =>
      if bmHasCertifiedPkt (bmSKFormulaMax M_c M_k c k y.length)
          (bmSKPktBudget M_c M_k c k y.length) then
        KannanTheorem.kannanHardLang (c * 2 ^ k) k y
      else false

/-- Single computable advice bit for `InBM_S2P_Advice1 (bmSingleKannanLang M_c M_k c k)`. -/
def bmSingleKannanAdviceBit (M_c M_k c k : Nat) : Nat → Bool
  | 0 => false
  | d + 1 => bmHasCertifiedPkt (bmSKFormulaMax M_c M_k c k d) (bmSKPktBudget M_c M_k c k d)

/-- High diagonalization slice `n_hi ≥ N₀` for the constructive finite window of
`bmSingleKannanLang`. -/
def bmKannanWindowHi (c k N₀ : Nat) : Nat :=
  let c2 := c * 2 ^ k
  let c_eff := c2 + KannanTheorem.patchBound SATCertificate.satWord N₀
  max N₀ (2 ^ (c2 + k + 5) + 1 + 2 * c_eff + 3)

/-- Top slice `W_top ≥ bmKannanWindowHi c k N₀` of the constructive finite refutation window. -/
def bmKannanWindowTop (M_c M_k c k N₀ : Nat) : Nat :=
  let n_hi := bmKannanWindowHi c k N₀
  max (bmSKFormulaMax M_c M_k c k (n_hi - 1) + 1) n_hi

/-- Explicit computable witness extractor returning a slice `n ∈ [N₀, bmKannanWindowTop M_c M_k c k N₀]`
where `bmSingleKannanLang M_c M_k c k` has no circuit of bit-size `≤ c * (n + 1) ^ k`. -/
def bmConstructiveKannanIoWitness (M_c M_k c k N₀ : Nat) : Nat :=
  let W_top := bmKannanWindowTop M_c M_k c k N₀
  let cands := (List.range (W_top - N₀ + 1)).map (N₀ + ·)
  (cands.find? fun n =>
    !KannanTheorem.hasCircuitBool (bmSingleKannanLang M_c M_k c k) n (c * (n + 1) ^ k)).getD N₀

private theorem bmSKFormulaMax_ge (M_c M_k c k d : Nat) :
    M_c * (c * 2 ^ k * (d + 1) ^ k + 2) ^ M_k ≤ bmSKFormulaMax M_c M_k c k d := by
  have h1 : c * 2 ^ k * (d + 1) ^ k + 2 ≤ (c * 2 ^ k + 2) * (d + 2) ^ k := by
    have hp1 : 1 ≤ (d + 2) ^ k := Nat.one_le_pow k _ (by omega)
    have hle : (d + 1) ^ k ≤ (d + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have hmul : c * 2 ^ k * (d + 1) ^ k ≤ c * 2 ^ k * (d + 2) ^ k := Nat.mul_le_mul_left _ hle
    rw [Nat.add_mul]; omega
  calc M_c * (c * 2 ^ k * (d + 1) ^ k + 2) ^ M_k
      ≤ M_c * ((c * 2 ^ k + 2) * (d + 2) ^ k) ^ M_k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 M_k)
    _ = M_c * ((c * 2 ^ k + 2) ^ M_k * ((d + 2) ^ k) ^ M_k) := by rw [Nat.mul_pow]
    _ = bmSKFormulaMax M_c M_k c k d := by
        dsimp only [bmSKFormulaMax, bmSKFormulaConst, bmSKFormulaExp]
        rw [← Nat.pow_mul, ← Nat.mul_assoc]

private theorem bmSKPktBudget_ge (M_c M_k c k d : Nat) :
    (d + 2) * (bmSKFormulaMax M_c M_k c k d + 1) ^ (k + 1) ≤ bmSKPktBudget M_c M_k c k d := by
  have h1 : bmSKFormulaMax M_c M_k c k d + 1 ≤
      (bmSKFormulaConst M_c M_k c k + 1) * (d + 2) ^ bmSKFormulaExp M_k k := by
    have hp : 1 ≤ (d + 2) ^ bmSKFormulaExp M_k k := Nat.one_le_pow _ _ (by omega)
    dsimp only [bmSKFormulaMax]; rw [Nat.add_mul, Nat.one_mul]; omega
  calc (d + 2) * (bmSKFormulaMax M_c M_k c k d + 1) ^ (k + 1)
      ≤ (d + 2) * ((bmSKFormulaConst M_c M_k c k + 1) * (d + 2) ^ bmSKFormulaExp M_k k) ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (d + 2) * (bmSKPktConst M_c M_k c k * (d + 2) ^ (bmSKFormulaExp M_k k * (k + 1))) := by
        dsimp only [bmSKPktConst]; rw [Nat.mul_pow, ← Nat.pow_mul]
    _ = bmSKPktBudget M_c M_k c k d := by
        dsimp only [bmSKPktBudget, bmSKPktExp]
        rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (d + 2)]

/-- **Constructive Finite-Window Refutation (zero `LEM`):**
For every `(M_c, M_k, c, k, N₀ : Nat)`, `bmSingleKannanLang M_c M_k c k` cannot have circuits of
bit-size `≤ c * (n + 1) ^ k` across the entire finite window `[N₀, bmKannanWindowTop M_c M_k c k N₀]`. -/
theorem bmSingleKannan_window_refutation (M_c M_k c k N₀ : Nat) :
    ¬(∀ n : Nat, N₀ ≤ n → n ≤ bmKannanWindowTop M_c M_k c k N₀ →
      HasCircuitOfBitSize (bmSingleKannanLang M_c M_k c k) n (c * (n + 1) ^ k)) := by
  intro hall
  let P₀ := KannanTheorem.patchBound SATCertificate.satWord N₀
  let c2 := c * 2 ^ k
  let c_eff := c2 + P₀
  let n_hi := bmKannanWindowHi c k N₀
  let d := n_hi - 1
  let S_hi := c2 * (d + 1) ^ k
  let m_hi := KannanTheorem.prefixVarCount S_hi
  let M_hi := bmSKFormulaMax M_c M_k c k d
  let W_top := bmKannanWindowTop M_c M_k c k N₀
  have hn_ge_N₀ : N₀ ≤ n_hi := Nat.le_max_left _ _
  have hn_ge_exp : 2 ^ (c2 + k + 5) + 1 + 2 * c_eff + 3 ≤ n_hi := Nat.le_max_right _ _
  have hn_le_W : n_hi ≤ W_top := Nat.le_max_right _ _
  have hM1_le_W : M_hi + 1 ≤ W_top := Nat.le_max_left _ _
  have hd_ge : 2 ^ (c2 + k + 5) ≤ d := by dsimp only [d]; omega
  have h1_d : 1 ≤ d := le_trans Nat.one_le_two_pow hd_ge
  have hn_eq : n_hi = d + 1 := by dsimp only [d] at h1_d ⊢; omega
  have hS_lt_2d : S_hi < 2 ^ d := KannanTheorem.polyDom_all_ge c2 k hd_ge
  have hm_le_d : m_hi ≤ d := (KannanTheorem.prefixVarCount_spec S_hi).2.2 d hS_lt_2d
  have hSat_up_to : ∀ r ≤ M_hi,
      ∃ D : OracleCircuit.Circuit,
        (OracleCircuit.encode D).length ≤ c_eff * (r + 1) ^ k ∧
        ComputesSlice D SATCertificate.satWord r := by
    intro r hr
    have h1_rk : 1 ≤ (r + 1) ^ k := Nat.one_le_pow k (r + 1) (by omega)
    refine if hr_lt : r < N₀ then ?_ else ?_
    · refine ⟨KannanTheorem.truthTableCircuit SATCertificate.satWord r, ?_,
        KannanTheorem.truthTableCircuit_computesSlice SATCertificate.satWord r⟩
      have hp := KannanTheorem.encode_truthTableCircuit_le_patchBound SATCertificate.satWord hr_lt
      calc (OracleCircuit.encode (KannanTheorem.truthTableCircuit SATCertificate.satWord r)).length
          ≤ P₀ * 1 := by omega
        _ ≤ c_eff * (r + 1) ^ k := Nat.mul_le_mul (Nat.le_add_left P₀ c2) h1_rk
    · obtain ⟨C, hC_len, hC_wf, hC_vc, hC_ev⟩ :=
        hall (r + 1) (by omega) (le_trans (Nat.succ_le_succ hr) hM1_le_W)
      let D := ObliviousSymmetricKannan.hardwireHead false C
      have hr2_le : r + 2 ≤ 2 * (r + 1) := by omega
      have hD_len : (OracleCircuit.encode D).length ≤ c_eff * (r + 1) ^ k := by
        calc (OracleCircuit.encode D).length ≤ (OracleCircuit.encode C).length :=
              ObliviousSymmetricKannan.encode_hardwireHead_length_le false C
          _ ≤ c * (r + 2) ^ k := hC_len
          _ ≤ c * (2 * (r + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hr2_le k)
          _ = c2 * (r + 1) ^ k := by rw [Nat.mul_pow 2 (r + 1) k, ← Nat.mul_assoc]
          _ ≤ c_eff * (r + 1) ^ k := Nat.mul_le_mul_right _ (Nat.le_add_right c2 P₀)
      refine ⟨D, hD_len, ObliviousSymmetricKannan.hardwireHead_wellFormed hC_wf,
        by simp only [D, ObliviousSymmetricKannan.hardwireHead, hC_vc, Nat.add_sub_cancel],
        fun y hy => ?_⟩
      rw [ObliviousSymmetricKannan.evalPure_hardwireHead false C y]
      exact hC_ev (false :: y) (by simp only [List.length_cons, hy])
  obtain ⟨Cs, hCs_len, hCs⟩ := finite_choice_list (M_hi + 1) fun r hr => hSat_up_to r (Nat.le_of_lt_succ hr)
  let pkt₀ := encodeCircuitPacket Cs
  have hpkt_len : pkt₀.length ≤ bmSKPktBudget M_c M_k c k d := by
    have hraw := encodeCircuitPacket_length_le hCs_len (fun r hr => (hCs r hr).1)
    have h2p : 1 ≤ 2 ^ (c2 + k + 5) := Nat.one_le_two_pow
    have hcoeff : 2 * c_eff + 3 ≤ d + 2 := by dsimp only [d]; omega
    exact le_trans hraw (le_trans (Nat.mul_le_mul_right _ hcoeff) (bmSKPktBudget_ge M_c M_k c k d))
  have hcert₀ : bmCheckPacketCertifiedBool M_hi pkt₀ = true :=
    (bmCheckPacketCertifiedBool_eq_true_iff M_hi pkt₀).mpr
      (encodeCircuitPacket_bmCertified hCs_len (fun r hr => (hCs r hr).2))
  have hhas_cert : bmHasCertifiedPkt M_hi (bmSKPktBudget M_c M_k c k d) = true := by
    simp only [bmHasCertifiedPkt, List.any_eq_true, mem_wordsUpTo_iff]
    exact ⟨pkt₀, hpkt_len, hcert₀⟩
  obtain ⟨Ch, hCh_len, hCh_wf, hCh_vc, hCh_ev⟩ := hall n_hi hn_ge_N₀ hn_le_W
  let Dh := ObliviousSymmetricKannan.hardwireHead true Ch
  let tail := List.replicate (d - m_hi) false
  let Eh := ObliviousSymmetricKannan.hardwireTail m_hi tail Dh
  have hDh_vc : Dh.varCount = d := by
    simp only [Dh, ObliviousSymmetricKannan.hardwireHead, hCh_vc, hn_eq, Nat.add_sub_cancel]
  have hEh_len : (OracleCircuit.encode Eh).length ≤ S_hi := by
    have h1 : (OracleCircuit.encode Eh).length ≤ (OracleCircuit.encode Ch).length :=
      le_trans (ObliviousSymmetricKannan.encode_hardwireTail_length_le tail (hDh_vc ▸ hm_le_d))
        (ObliviousSymmetricKannan.encode_hardwireHead_length_le true Ch)
    have hn2 : n_hi + 1 ≤ 2 * (d + 1) := by omega
    calc (OracleCircuit.encode Eh).length ≤ c * (n_hi + 1) ^ k := le_trans h1 hCh_len
      _ ≤ c * (2 * (d + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn2 k)
      _ = S_hi := by dsimp only [S_hi, c2]; rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hEh_wf : Eh.WellFormed :=
    ObliviousSymmetricKannan.hardwireTail_wellFormed
      (ObliviousSymmetricKannan.hardwireHead_wellFormed hCh_wf)
  refine ConstructiveKarpLipton.shannon_hard_slice (KannanTheorem.prefixVarCount_spec S_hi).1
    Eh hEh_len ⟨hEh_wf, rfl, fun z hz => ?_⟩
  have hz' : z.length = m_hi := hz
  let y := z ++ tail
  have hy_len : y.length = d := by
    simp only [y, tail, List.length_append, List.length_replicate, hz']; exact Nat.add_sub_of_le hm_le_d
  have hy_n : y.length + 1 = n_hi := hy_len.symm ▸ hn_eq.symm
  have hy_take : y.take m_hi = z := by
    dsimp only [y]; rw [← hz', List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [ObliviousSymmetricKannan.evalPure_hardwireTail tail Dh hz,
    ObliviousSymmetricKannan.evalPure_hardwireHead true Ch y,
    hCh_ev (true :: y) (by simp only [List.length_cons, hy_n])]
  dsimp only [bmSingleKannanLang]
  rw [hy_len]
  change (if bmHasCertifiedPkt M_hi (bmSKPktBudget M_c M_k c k d) = true then
      KannanTheorem.kannanHardLang (c * 2 ^ k) k y else false) = _
  rw [hhas_cert]
  simp only [↓reduceIte, KannanTheorem.kannanHardLang, hy_len, ConstructiveKarpLipton.hardSliceLang, hz]
  dsimp only [S_hi, c2]
  exact congrArg _ hy_take

/-- Explicit computable witness specification for `bmConstructiveKannanIoWitness`
(zero `LEM`). -/
theorem bmSingleKannan_io_witness_spec (M_c M_k c k N₀ : Nat) :
    let n := bmConstructiveKannanIoWitness M_c M_k c k N₀
    N₀ ≤ n ∧ n ≤ bmKannanWindowTop M_c M_k c k N₀ ∧
      ¬HasCircuitOfBitSize (bmSingleKannanLang M_c M_k c k) n (c * (n + 1) ^ k) := by
  set W_top := bmKannanWindowTop M_c M_k c k N₀
  have hN₀_le_W : N₀ ≤ W_top := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  let cands := (List.range (W_top - N₀ + 1)).map (N₀ + ·)
  let pred : Nat → Bool :=
    fun r => !KannanTheorem.hasCircuitBool (bmSingleKannanLang M_c M_k c k) r (c * (r + 1) ^ k)
  cases hfind : cands.find? pred with
  | some n =>
      have hmem := List.mem_of_find?_eq_some hfind
      simp only [cands, List.mem_map, List.mem_range] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      have hp_true := List.find?_some hfind
      simp only [pred, Bool.not_eq_true'] at hp_true
      have hnot_sz : ¬HasCircuitOfBitSize (bmSingleKannanLang M_c M_k c k) (N₀ + i)
          (c * (N₀ + i + 1) ^ k) := fun hsz =>
        Bool.noConfusion (((KannanTheorem.hasCircuitBool_eq_true_iff _ _ _).mpr hsz).symm.trans hp_true)
      have heq : bmConstructiveKannanIoWitness M_c M_k c k N₀ = N₀ + i := by
        simp only [bmConstructiveKannanIoWitness, W_top, cands, pred, hfind, Option.getD_some]
      rw [heq]
      exact ⟨by omega, by omega, hnot_sz⟩
  | none =>
      exfalso
      apply bmSingleKannan_window_refutation M_c M_k c k N₀
      intro r hr_lo hr_hi
      have hr_mem : r ∈ cands := by
        simp only [cands, List.mem_map, List.mem_range]; exact ⟨r - N₀, by omega, by omega⟩
      have hp_false := Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind r hr_mem)
      simp only [pred, Bool.not_eq_false'] at hp_false
      exact (KannanTheorem.hasCircuitBool_eq_true_iff _ _ _).mp hp_false

/-! ### Clocked `InBM_Sigma2` and `InBM_S2P_Advice1` Membership of `bmSingleKannanLang` -/

private def bmSKSig2TruePacket (p_cov : Program) (c_cov k_cov M_c M_k c k : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (y, uv) =>
      match unpackPairProof uv with
      | none => false
      | some (u, v) =>
          match unpackPairProof u with
          | none => false
          | some (T, pktC) =>
              let S := c * 2 ^ k * (y.length + 1) ^ k
              let m := KannanTheorem.prefixVarCount S
              let M := bmSKFormulaMax M_c M_k c k y.length
              let B := bmSKPktBudget M_c M_k c k y.length
              decide (T.length = 2 ^ m) &&
                decide (pktC.length ≤ B) &&
                evalTable m T (y.take m) &&
                match v with
                | [] => true
                | false :: xs => !decide (xs.length ≤ S) || !KannanTheorem.computesTableBool m xs T
                | true :: rest =>
                    match rest with
                    | [] => true
                    | false :: fz =>
                        match unpackPairProof fz with
                        | none => true
                        | some (f_raw, z_wit) =>
                            !(decide (f_raw.length ≤ M) && decide (z_wit.length ≤ M)) ||
                              bmCheckPacketPair pktC f_raw z_wit
                    | true :: T' =>
                        !(decide (T'.length = 2 ^ m) && KannanTheorem.wordLexLt T' T) ||
                          bmSelfReduceEval pktC (bmCovFormulaWord p_cov c_cov k_cov m S T')

private def sbSKSig2CheckV (M_c M_k c k : Nat) (p_ct : Program) (c_ct k_ct : Nat)
    (p_cp : Program) (c_cp k_cp : Nat) (p_cs : Program) (c_cs k_cs : Nat) : StackBlock 24 2 :=
  sbIfPop 13 (sbRet 1)
    (sbSeq1 (sbCopyWord 24 15 18 19)
      (sbSeq1 (sbCopyWord 24 13 19 20)
        (sbSeq2 (sbLtLen 24 18 19 20) (sbRet 1)
          (sbKannanComputesTable p_ct c_ct k_ct 13 12 true))))
    (sbIfPop 13 (sbRet 1)
      (sbSeq2 (sbUnpackPair 24 13 22 23 18)
        (sbSeq2 (sbCheckMonomialLen (bmSKFormulaConst M_c M_k c k) (bmSKFormulaExp M_k k) true 11 22)
          (sbRet 1)
          (sbSeq2 (sbCheckMonomialLen (bmSKFormulaConst M_c M_k c k) (bmSKFormulaExp M_k k) true 11 23)
            (sbRet 1)
            (sbSeq1 (sbPackPair 24 22 23 18 19)
              (sbSeq1 (sbPackPair 24 14 18 0 19)
                (sbSeq1 (sbClear 24 18) (sbCleanSim p_cp c_cp k_cp 13 false))))))
        (sbRet 1))
      (sbSeq1 (sbCopyWord 24 13 18 19)
        (sbSeq1 (sbCopyWord 24 17 19 20)
          (sbSeq2 (sbEqLen 24 18 19 20)
            (sbSeq1 (sbCopyWord 24 13 18 19)
              (sbSeq1 (sbCopyWord 24 12 19 20)
                (sbSeq2 (sbWordLexLt 24 18 19 20) (sbRet 1)
                  (sbKannanCovSR p_cs c_cs k_cs 13 14 false))))
            (sbRet 1)))))

private theorem sb_skSig2CheckV {p_cov p_ct p_cp p_cs : Program}
    {c_cov k_cov c_ct k_ct c_cp k_cp c_cs k_cs : Nat}
    (hp_ct : ∀ w : Word, bmEvaluate p_ct w (c_ct * (w.length + 2) ^ k_ct) =
      some (computesTableBoolPacket w))
    (hp_cp : ∀ w : Word, bmEvaluate p_cp w (c_cp * (w.length + 2) ^ k_cp) =
      some (bmCheckPacketPairPacket w))
    (hp_cs : ∀ w : Word, bmEvaluate p_cs w (c_cs * (w.length + 2) ^ k_cs) =
      some (bmCovSelfReducePacket p_cov c_cov k_cov w))
    (M_c M_k c k : Nat) (st : SBState 24) (Bsim Bmon : Nat)
    (hlo : ∀ i : Fin 24, i.val ≤ 10 → st i = [])
    (h15 : st 15 = List.replicate (c * 2 ^ k * ((st 11).length + 1) ^ k) true)
    (h16 : st 16 = List.replicate (KannanTheorem.prefixVarCount (c * 2 ^ k * ((st 11).length + 1) ^ k)) true)
    (h17 : st 17 = List.replicate (2 ^ KannanTheorem.prefixVarCount (c * 2 ^ k * ((st 11).length + 1) ^ k)) true)
    (h18 : st 18 = []) (h19 : st 19 = []) (h20 : st 20 = []) (h21 : st 21 = [])
    (h22 : st 22 = []) (h23 : st 23 = [])
    (hBmon : let N := (st 11).length + 2; let E := bmSKFormulaExp M_k k; let C := bmSKFormulaConst M_c M_k c k
      (E + 1) * (N ^ E * (7 * N + 14) + 5) + C * (7 * N ^ E + 7) + 6 * N ^ E + 4 * (C * N ^ E) ≤ Bmon)
    (hBct : ∀ xs : Word, xs.length ≤ (st 13).length →
      let m := KannanTheorem.prefixVarCount (c * 2 ^ k * ((st 11).length + 1) ^ k)
      cleanSimConst p_ct c_ct k_ct *
        ((bmTuple3 (SATCertificate.unary m) xs (st 12)).length + 2) ^ (k_ct + 1) ≤ Bsim)
    (hBcp : ∀ f z : Word, f.length ≤ (st 13).length → z.length ≤ (st 13).length →
      cleanSimConst p_cp c_cp k_cp * ((bmTuple3 (st 14) f z).length + 2) ^ (k_cp + 1) ≤ Bsim)
    (hBcs : ∀ T' : Word, T'.length ≤ (st 13).length →
      let S := c * 2 ^ k * ((st 11).length + 1) ^ k
      let m := KannanTheorem.prefixVarCount S
      cleanSimConst p_cs c_cs k_cs *
        ((bmTuple4 (List.replicate m true) (List.replicate S true) T' (st 14)).length + 2) ^
          (k_cs + 1) ≤ Bsim) :
    let S := c * 2 ^ k * ((st 11).length + 1) ^ k
    let m := KannanTheorem.prefixVarCount S
    let M := bmSKFormulaMax M_c M_k c k (st 11).length
    let res : Bool :=
      match st 13 with
      | [] => true
      | false :: xs => !decide (xs.length ≤ S) || !KannanTheorem.computesTableBool m xs (st 12)
      | true :: rest =>
          match rest with
          | [] => true
          | false :: fz =>
              match unpackPairProof fz with
              | none => true
              | some (f_raw, z_wit) =>
                  !(decide (f_raw.length ≤ M) && decide (z_wit.length ≤ M)) ||
                    bmCheckPacketPair (st 14) f_raw z_wit
          | true :: T' =>
              !(decide (T'.length = 2 ^ m) && KannanTheorem.wordLexLt T' (st 12)) ||
                bmSelfReduceEval (st 14) (bmCovFormulaWord p_cov c_cov k_cov m S T')
    ∃ sEnd, SB (sbSKSig2CheckV M_c M_k c k p_ct c_ct k_ct p_cp c_cp k_cp p_cs c_cs k_cs) st
      (if res then 1 else 0) sEnd
      (Bsim + 2 * Bmon + 80 * S + 80 * (2 ^ m) + 80 * m +
        140 * ((st 11).length + (st 12).length + (st 13).length + (st 14).length + 2)) := by
  intro S m M res
  have hRes : ∀ (s0 : SBState 24) (a b : Word), s0 18 = [] → s0 19 = [] → s0 20 = [] →
      sbUpd (sbUpd (sbUpd (sbUpd (sbUpd s0 18 a) 19 b) 18 []) 19 []) 20 [] = s0 := by
    intro s0 a b ha hb hc; funext r; dsimp only [sbUpd]
    by_cases h20r : r = 20; · subst h20r; simp [hc]
    by_cases h19r : r = 19; · subst h19r; simp [h20r, hb]
    by_cases h18r : r = 18; · subst h18r; simp [h20r, h19r, ha]
    simp [h20r, h19r, h18r]
  cases hv : st 13 with
  | nil =>
      simp only [res, hv, ↓reduceIte]
      exact ⟨st, sb_weaken (sb_ifPop_empty hv (sb_ret (1 : Fin 2) st)) (by omega)⟩
  | cons tag rest =>
      let sQ := sbUpd st 13 rest
      have hsQ_lo : ∀ i : Fin 24, i.val ≤ 10 → sQ i = [] := fun i hi => by
        dsimp only [sQ]; rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        exact hlo i hi
      cases tag with
      | false =>
          have e1 := @sb_copyWord 24 15 18 19 (by decide) (by decide) (by decide) sQ (by simp [sQ, h19])
          rw [show sQ 15 = List.replicate S true by simp [sQ, h15, S],
            show sQ 18 = [] by simp [sQ, h18], List.length_replicate, List.append_nil] at e1
          let s1 := sbUpd sQ 18 (List.replicate S true)
          have e2 := @sb_copyWord 24 13 19 20 (by decide) (by decide) (by decide) s1 (by simp [s1, sQ, h20])
          rw [show s1 13 = rest by simp [s1, sQ], show s1 19 = [] by simp [s1, sQ, h19],
            List.append_nil] at e2
          let s2 := sbUpd s1 19 rest
          have eLt := @sb_ltLen 24 18 19 20 (by decide) (by decide) (by decide) s2 (by simp [s2, s1, sQ, h20])
          rw [show s2 18 = List.replicate S true by simp [s2, s1], show s2 19 = rest from sbUpd_self _ _ _,
            List.length_replicate, hRes sQ _ _ (by simp [sQ, h18]) (by simp [sQ, h19])
              (by simp [sQ, h20])] at eLt
          by_cases hSlt : S < rest.length
          · have hnot : ¬(rest.length ≤ S) := by omega
            simp only [res, hv, List.length_cons, hnot, decide_false, Bool.not_false, Bool.true_or, ↓reduceIte]
            simp only [hSlt, ↓reduceIte] at eLt
            exact ⟨sQ, sb_weaken (sb_ifPop_false hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eLt
              (sb_ret (1 : Fin 2) sQ))))) (by omega)⟩
          · have hle : rest.length ≤ S := by omega
            simp only [res, hv, List.length_cons, hle, decide_true, Bool.not_true, Bool.false_or]
            simp only [hSlt, ↓reduceIte] at eLt
            have eCT := sb_kannanComputesTable hp_ct (rC := 13) (rTab := 12)
              (by decide) (by decide) (by decide) (by decide) true m sQ hsQ_lo
              (by simp [sQ, h16, S, m]) (by simp [sQ, h18]) (by simp [sQ, h19])
              (by simp [sQ, h20]) (by simp [sQ, h21])
            dsimp only at eCT
            rw [show sQ 13 = rest from sbUpd_self _ _ _, show sQ 12 = st 12 by simp [sQ]] at eCT
            have hxorT : ∀ b : Bool, xor b true = !b := fun b => by cases b <;> rfl
            rw [hxorT] at eCT
            have hB := hBct rest (by rw [hv]; simp)
            change cleanSimConst p_ct c_ct k_ct *
              ((bmTuple3 (SATCertificate.unary m) rest (st 12)).length + 2) ^ (k_ct + 1) ≤ Bsim at hB
            exact ⟨sQ, sb_weaken (sb_ifPop_false hv (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 eLt eCT))))
              (by omega)⟩
      | true =>
          cases rest with
          | nil =>
              simp only [res, hv, List.length_cons, ↓reduceIte]
              exact ⟨sQ, sb_weaken (sb_ifPop_true hv (sb_ifPop_empty (sbUpd_self _ _ _)
                (sb_ret (1 : Fin 2) sQ))) (by omega)⟩
          | cons tag2 pay =>
              let sR := sbUpd sQ 13 pay
              have hsR_lo : ∀ i : Fin 24, i.val ≤ 10 → sR i = [] := fun i hi => by
                dsimp only [sR]; rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                exact hsQ_lo i hi
              cases tag2 with
              | false =>
                  cases hufz : unpackPairProof pay with
                  | none =>
                      simp only [res, hv, hufz, List.length_cons, ↓reduceIte]
                      obtain ⟨sU, eU, _⟩ := @sb_unpackPair_none 24 13 22 23 18
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        pay sR (sbUpd_self _ _ _) (by simp [sR, sQ, h22]) (by simp [sR, sQ, h23])
                        (by simp [sR, sQ, h18]) hufz
                      exact ⟨sU, sb_weaken (sb_ifPop_true hv (sb_ifPop_false (sbUpd_self _ _ _)
                        (sb_seq2_1 eU (sb_ret (1 : Fin 2) sU)))) (by omega)⟩
                  | some pfz =>
                      rcases pfz with ⟨f_raw, z_wit⟩
                      have hfz_eq : pay = pairProof f_raw z_wit := unpackPairProof_sound hufz
                      have hfz_len : pay.length = 2 * f_raw.length + z_wit.length + 1 := by
                        rw [hfz_eq]; simp [pairProof, SATCertificate.unary_length]; omega
                      have eU := @sb_unpackPair_some 24 13 22 23 18
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        f_raw z_wit sR (by simp [sR, hfz_eq]) (by simp [sR, sQ, h22])
                        (by simp [sR, sQ, h23]) (by simp [sR, sQ, h18])
                      rw [← hfz_eq] at eU
                      let sU := sbUpd (sbUpd (sbUpd sR 13 []) 22 f_raw) 23 z_wit
                      have eM1 := @sb_checkMonomialLen (bmSKFormulaConst M_c M_k c k)
                        (bmSKFormulaExp M_k k) true 11 22 (by decide) (by decide) sU
                        (by simp [sU, sR, sQ, h18]) (by simp [sU, sR, sQ, h19])
                        (by simp [sU, sR, sQ, h20]) (by simp [sU, sR, sQ, h21])
                      dsimp only at eM1
                      simp only [↓reduceIte] at eM1
                      rw [show sU 11 = st 11 by simp [sU, sR, sQ],
                        show sU 22 = f_raw by simp [sU]] at eM1
                      have eM1' := sb_weaken eM1 (by
                        have := hBmon; dsimp only at this; omega : _ ≤
                          Bmon + 12 * (st 11).length + 12 * f_raw.length + 40)
                      change SB _ sU (if f_raw.length ≤ M then 1 else 0) sU _ at eM1'
                      by_cases hfM : f_raw.length ≤ M
                      · simp only [hfM, ↓reduceIte] at eM1'
                        have eM2 := @sb_checkMonomialLen (bmSKFormulaConst M_c M_k c k)
                          (bmSKFormulaExp M_k k) true 11 23 (by decide) (by decide) sU
                          (by simp [sU, sR, sQ, h18]) (by simp [sU, sR, sQ, h19])
                          (by simp [sU, sR, sQ, h20]) (by simp [sU, sR, sQ, h21])
                        dsimp only at eM2
                        simp only [↓reduceIte] at eM2
                        rw [show sU 11 = st 11 by simp [sU, sR, sQ],
                          show sU 23 = z_wit from sbUpd_self _ _ _] at eM2
                        have eM2' := sb_weaken eM2 (by
                          have := hBmon; dsimp only at this; omega : _ ≤
                            Bmon + 12 * (st 11).length + 12 * z_wit.length + 40)
                        change SB _ sU (if z_wit.length ≤ M then 1 else 0) sU _ at eM2'
                        by_cases hzM : z_wit.length ≤ M
                        · simp only [hzM, ↓reduceIte] at eM2'
                          simp only [res, hv, hufz, List.length_cons, hfM, hzM, decide_true,
                            Bool.and_self, Bool.not_true, Bool.false_or]
                          have ePk1 := @sb_packPair 24 22 23 18 19
                            (by decide) (by decide) (by decide) (by decide) (by decide) sU
                            (by simp [sU, sR, sQ, h19])
                          rw [show sU 22 = f_raw by simp [sU], show sU 23 = z_wit from sbUpd_self _ _ _,
                            show sU 18 = [] by simp [sU, sR, sQ, h18], List.append_nil] at ePk1
                          let sP1 := sbUpd sU 18 (pairProof f_raw z_wit)
                          have ePk2 := @sb_packPair 24 14 18 0 19
                            (by decide) (by decide) (by decide) (by decide) (by decide) sP1
                            (by simp [sP1, sU, sR, sQ, h19])
                          have hsP1_0 : sP1 0 = [] := by
                            dsimp only [sP1, sU]; repeat rw [sbUpd_ne _ (by decide)]
                            exact hsR_lo 0 (by decide)
                          rw [show sP1 14 = st 14 by simp [sP1, sU, sR, sQ],
                            show sP1 18 = pairProof f_raw z_wit from sbUpd_self _ _ _,
                            hsP1_0, List.append_nil] at ePk2
                          let tup := bmTuple3 (st 14) f_raw z_wit
                          let sP2 := sbUpd sP1 0 tup
                          have eCl18 := sb_clear 18 sP2
                          rw [show sP2 18 = pairProof f_raw z_wit by simp [sP2, sP1]] at eCl18
                          let sP3 := sbUpd sP2 18 []
                          have eSim := @sb_cleanSim p_cp c_cp k_cp 13 false tup sP3
                            (by simp [sP3, sP2]) (fun i h1i h10 => by
                              dsimp only [sP3, sP2, sP1, sU]
                              repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                              exact hsR_lo i h10)
                          dsimp only at eSim
                          rw [hp_cp tup] at eSim
                          have hcp : ((some (bmCheckPacketPairPacket tup) == some true) ^^ false) =
                              bmCheckPacketPair (st 14) f_raw z_wit := by
                            simp only [tup, bmCheckPacketPairPacket, bmTuple3,
                              OptimalProofSystems.unpackPairProof_pairProof]
                            cases bmCheckPacketPair (st 14) f_raw z_wit <;> rfl
                          rw [hcp] at eSim
                          have hB := hBcp f_raw z_wit (by rw [hv]; simp; omega) (by rw [hv]; simp; omega)
                          change cleanSimConst p_cp c_cp k_cp * (tup.length + 2) ^ (k_cp + 1) ≤ Bsim at hB
                          have hplen : (pairProof f_raw z_wit).length = 2 * f_raw.length + z_wit.length + 1 := by
                            simp [pairProof, SATCertificate.unary_length]; omega
                          exact ⟨_, sb_weaken (sb_ifPop_true hv (sb_ifPop_false (sbUpd_self _ _ _)
                            (sb_seq2_0 eU (sb_seq2_1 eM1' (sb_seq2_1 eM2'
                              (sb_seq1 ePk1 (sb_seq1 ePk2 (sb_seq1 eCl18 eSim)))))))) (by omega)⟩
                        · simp only [hzM, ↓reduceIte] at eM2'
                          simp only [res, hv, hufz, List.length_cons, hfM, hzM, decide_false,
                            Bool.and_false, Bool.not_false, Bool.true_or, ↓reduceIte]
                          exact ⟨sU, sb_weaken (sb_ifPop_true hv (sb_ifPop_false (sbUpd_self _ _ _)
                            (sb_seq2_0 eU (sb_seq2_1 eM1' (sb_seq2_0 eM2' (sb_ret (1 : Fin 2) sU))))))
                            (by omega)⟩
                      · simp only [hfM, ↓reduceIte] at eM1'
                        simp only [res, hv, hufz, List.length_cons, hfM, decide_false, Bool.false_and,
                          Bool.not_false, Bool.true_or, ↓reduceIte]
                        exact ⟨sU, sb_weaken (sb_ifPop_true hv (sb_ifPop_false (sbUpd_self _ _ _)
                          (sb_seq2_0 eU (sb_seq2_0 eM1' (sb_ret (1 : Fin 2) sU))))) (by omega)⟩
              | true =>
                  have e1 := @sb_copyWord 24 13 18 19 (by decide) (by decide) (by decide) sR
                    (by simp [sR, sQ, h19])
                  rw [show sR 13 = pay from sbUpd_self _ _ _, show sR 18 = [] by simp [sR, sQ, h18],
                    List.append_nil] at e1
                  let s1 := sbUpd sR 18 pay
                  have e2 := @sb_copyWord 24 17 19 20 (by decide) (by decide) (by decide) s1
                    (by simp [s1, sR, sQ, h20])
                  rw [show s1 17 = List.replicate (2 ^ m) true by simp [s1, sR, sQ, h17, S, m],
                    show s1 19 = [] by simp [s1, sR, sQ, h19], List.length_replicate,
                    List.append_nil] at e2
                  let s2 := sbUpd s1 19 (List.replicate (2 ^ m) true)
                  have eEq := @sb_eqLen 24 18 19 20 (by decide) (by decide) (by decide) s2
                    (by simp [s2, s1, sR, sQ, h20])
                  rw [show s2 18 = pay by simp [s2, s1],
                    show s2 19 = List.replicate (2 ^ m) true from sbUpd_self _ _ _,
                    List.length_replicate, hRes sR _ _ (by simp [sR, sQ, h18])
                      (by simp [sR, sQ, h19]) (by simp [sR, sQ, h20])] at eEq
                  by_cases hplen : pay.length = 2 ^ m
                  · simp only [res, hv, List.length_cons, hplen, decide_true, Bool.true_and]
                    simp only [hplen, ↓reduceIte] at eEq
                    have e3 := @sb_copyWord 24 13 18 19 (by decide) (by decide) (by decide) sR
                      (by simp [sR, sQ, h19])
                    rw [show sR 13 = pay from sbUpd_self _ _ _, show sR 18 = [] by simp [sR, sQ, h18],
                      List.append_nil] at e3
                    let s3 := sbUpd sR 18 pay
                    have e4 := @sb_copyWord 24 12 19 20 (by decide) (by decide) (by decide) s3
                      (by simp [s3, sR, sQ, h20])
                    rw [show s3 12 = st 12 by simp [s3, sR, sQ], show s3 19 = [] by simp [s3, sR, sQ, h19],
                      List.append_nil] at e4
                    let s4 := sbUpd s3 19 (st 12)
                    have eLex := @sb_wordLexLt 24 18 19 20 (by decide) (by decide) (by decide) s4
                      (by simp [s4, s3, sR, sQ, h20])
                    rw [show s4 18 = pay by simp [s4, s3], show s4 19 = st 12 from sbUpd_self _ _ _,
                      hRes sR _ _ (by simp [sR, sQ, h18]) (by simp [sR, sQ, h19])
                        (by simp [sR, sQ, h20])] at eLex
                    cases hlex : KannanTheorem.wordLexLt pay (st 12) with
                    | false =>
                        simp only [hlex, Bool.false_eq_true, Bool.not_false, Bool.true_or, ↓reduceIte] at eLex ⊢
                        exact ⟨sR, sb_weaken (sb_ifPop_true hv (sb_ifPop_true (sbUpd_self _ _ _)
                          (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eEq (sb_seq1 e3 (sb_seq1 e4
                            (sb_seq2_0 eLex (sb_ret (1 : Fin 2) sR))))))))) (by omega)⟩
                    | true =>
                        simp only [hlex, Bool.not_true, Bool.false_or, ↓reduceIte] at eLex ⊢
                        have eCov := sb_kannanCovSR hp_cs (rTab := 13) (rPkt := 14)
                          (by decide) (by decide) (by decide) (by decide) false S m sR hsR_lo
                          (by simp [sR, sQ, h15, S]) (by simp [sR, sQ, h16, S, m])
                          (by simp [sR, sQ, h18]) (by simp [sR, sQ, h19])
                          (by simp [sR, sQ, h20]) (by simp [sR, sQ, h21])
                        dsimp only at eCov
                        rw [show sR 13 = pay from sbUpd_self _ _ _,
                          show sR 14 = st 14 by simp [sR, sQ]] at eCov
                        have hxorF : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
                        rw [hxorF] at eCov
                        have hB := hBcs pay (by rw [hv]; simp; omega)
                        change cleanSimConst p_cs c_cs k_cs *
                          ((bmTuple4 (List.replicate m true) (List.replicate S true) pay (st 14)).length + 2) ^
                            (k_cs + 1) ≤ Bsim at hB
                        exact ⟨sR, sb_weaken (sb_ifPop_true hv (sb_ifPop_true (sbUpd_self _ _ _)
                          (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 eEq (sb_seq1 e3 (sb_seq1 e4
                            (sb_seq2_1 eLex eCov)))))))) (by omega)⟩
                  · simp only [res, hv, List.length_cons, hplen, decide_false, Bool.false_and,
                      Bool.not_false, Bool.true_or, ↓reduceIte]
                    simp only [hplen, ↓reduceIte] at eEq
                    exact ⟨sR, sb_weaken (sb_ifPop_true hv (sb_ifPop_true (sbUpd_self _ _ _)
                      (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 eEq (sb_ret (1 : Fin 2) sR)))))) (by omega)⟩

private def sbSKSig2True (M_c M_k c k : Nat) (p_et : Program) (c_et k_et : Nat)
    (p_ct : Program) (c_ct k_ct : Nat) (p_cp : Program) (c_cp k_cp : Nat)
    (p_cs : Program) (c_cs k_cs : Nat) : StackBlock 24 2 :=
  sbSeq2 (sbUnpackPair 24 0 11 18 23)
    (sbSeq2 (sbUnpackPair 24 18 19 13 23)
      (sbSeq2 (sbUnpackPair 24 19 12 14 23)
        (sbSeq1 (sbKannanParams (c * 2 ^ k) k)
          (sbSeq1 (sbCopyWord 24 12 18 19)
            (sbSeq1 (sbCopyWord 24 17 19 20)
              (sbSeq2 (sbEqLen 24 18 19 20)
                (sbSeq2 (sbCheckMonomialLen (bmSKPktConst M_c M_k c k) (bmSKPktExp M_k k) true 11 14)
                  (sbRet 0)
                  (sbSeq2 (sbKannanEvalTable p_et c_et k_et) (sbRet 0)
                    (sbSKSig2CheckV M_c M_k c k p_ct c_ct k_ct p_cp c_cp k_cp p_cs c_cs k_cs)))
                (sbRet 0)))))
        (sbRet 0))
      (sbRet 0))
    (sbRet 0)

private theorem bmSKSig2TruePacket_inBM_P (p_cov : Program) (c_cov k_cov M_c M_k c k : Nat) :
    InBM_P (bmSKSig2TruePacket p_cov c_cov k_cov M_c M_k c k) := by
  obtain ⟨p_et, c_et, k_et, hp_et⟩ := evalTable_inBM_P
  obtain ⟨p_ct, c_ct, k_ct, hp_ct⟩ := computesTableBool_inBM_P
  obtain ⟨p_cp, c_cp, k_cp, hp_cp⟩ := bmCheckPacketPair_inBM_P
  obtain ⟨p_cs, c_cs, k_cs, hp_cs⟩ := bmCovSelfReducePacket_inBM_P p_cov c_cov k_cov
  let c2 := c * 2 ^ k
  let Km := max (max k_et k_ct) (max k_cp k_cs) + 1
  let D := max (max (2 * k + 2) (max (k * Km + 1) (Km + 1)))
    (max (bmSKFormulaExp M_k k + 1) (bmSKPktExp M_k k + 1))
  let C_S := c2 + 1
  let A_S := 12 * C_S + 24
  let C_sim := (cleanSimConst p_et c_et k_et + cleanSimConst p_ct c_ct k_ct +
    cleanSimConst p_cp c_cp k_cp + cleanSimConst p_cs c_cs k_cs) * A_S ^ Km
  let C_monF := 30 * (bmSKFormulaExp M_k k + 1) + 18 * bmSKFormulaConst M_c M_k c k + 20
  let C_monP := 30 * (bmSKPktExp M_k k + 1) + 18 * bmSKPktConst M_c M_k c k + 20
  let C_tot := 2 * C_sim + 2 * C_monF + C_monP + 800 * (C_S + 2) ^ 2 + 100 * k + 4000
  refine sb_poly (by omega : 0 < 24)
    (sbSKSig2True M_c M_k c k p_et c_et k_et p_ct c_ct k_ct p_cp c_cp k_cp p_cs c_cs k_cs)
    (bmSKSig2TruePacket p_cov c_cov k_cov M_c M_k c k) C_tot D fun pkt => ?_
  let st0 : SBState 24 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 24, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpowD1 : pkt.length + 2 ≤ (pkt.length + 2) ^ D := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ D by dsimp only [D]; omega)
    rwa [Nat.pow_one] at this
  have hCtot_ge : 3000 * (pkt.length + 2) ^ D ≤ C_tot * (pkt.length + 2) ^ D :=
    Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [bmSKSig2TruePacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨y, uv⟩
      have hp1_eq : pkt = pairProof y uv := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * y.length + uv.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        y uv st0 hp1_eq (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 y) 18 uv
      cases hu2 : unpackPairProof uv with
      | none =>
          simp only [bmSKSig2TruePacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 24 18 19 13 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            uv s1 (sbUpd_self _ _ _) (by simp [s1, hst0 19 (by decide)])
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 23 (by decide)]) hu2
          exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
      | some p2 =>
          rcases p2 with ⟨u, v⟩
          have hp2_eq : uv = pairProof u v := unpackPairProof_sound hu2
          have hp2_len : uv.length = 2 * u.length + v.length + 1 := by
            rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          have e2 := @sb_unpackPair_some 24 18 19 13 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            u v s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 19 (by decide)])
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 23 (by decide)])
          rw [← hp2_eq] at e2
          let s2 := sbUpd (sbUpd (sbUpd s1 18 []) 19 u) 13 v
          cases hu3 : unpackPairProof u with
          | none =>
              simp only [bmSKSig2TruePacket, hu1, hu2, hu3, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨s3, e3, _⟩ := @sb_unpackPair_none 24 19 12 14 23
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                u s2 (by simp [s2]) (by simp [s2, s1, hst0 12 (by decide)])
                (by simp [s2, s1, hst0 14 (by decide)]) (by simp [s2, s1, hst0 23 (by decide)]) hu3
              exact ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (0 : Fin 2) s3))))
                (by omega)⟩
          | some p3 =>
              rcases p3 with ⟨T, pktC⟩
              have hp3_eq : u = pairProof T pktC := unpackPairProof_sound hu3
              have hp3_len : u.length = 2 * T.length + pktC.length + 1 := by
                rw [hp3_eq]; simp [pairProof, SATCertificate.unary_length]; omega
              simp only [bmSKSig2TruePacket, hu1, hu2, hu3]
              have e3 := @sb_unpackPair_some 24 19 12 14 23
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                T pktC s2 (by simp [s2, hp3_eq]) (by simp [s2, s1, hst0 12 (by decide)])
                (by simp [s2, s1, hst0 14 (by decide)]) (by simp [s2, s1, hst0 23 (by decide)])
              rw [← hp3_eq] at e3
              let s3 := sbUpd (sbUpd (sbUpd s2 19 []) 12 T) 14 pktC
              set S := c2 * (y.length + 1) ^ k
              set m := KannanTheorem.prefixVarCount S
              obtain ⟨hParamBd, h2m_slack, hSimPow⟩ := td_arith_bounds c2 k y.length pkt.length
                (by omega) Km D (by dsimp only [D]; omega) (by dsimp only [D]; omega)
                (by dsimp only [D]; omega)
              change _ ≤ (200 * (C_S + 2) ^ 2 + 100 * k + 500) * (pkt.length + 2) ^ D at hParamBd
              change 80 * S + 80 * (2 ^ m) + 120 * m ≤
                  300 * (C_S + 2) ^ 2 * (pkt.length + 2) ^ D + 500 * (pkt.length + 2) ^ D at h2m_slack
              have hMonF := mono_step_poly (bmSKFormulaConst M_c M_k c k) (bmSKFormulaExp M_k k)
                y.length pkt.length D (by omega) (by dsimp only [D]; omega)
              have hMonP := mono_step_poly (bmSKPktConst M_c M_k c k) (bmSKPktExp M_k k)
                y.length pkt.length D (by omega) (by dsimp only [D]; omega)
              have eParam := sb_kannanParams c2 k s3
                (by simp [s3, s2, s1, hst0 15 (by decide)]) (by simp [s3, s2, s1, hst0 16 (by decide)])
                (by simp [s3, s2, s1, hst0 17 (by decide)]) (by simp [s3, s2]) (by simp [s3])
                (by simp [s3, s2, s1, hst0 20 (by decide)]) (by simp [s3, s2, s1, hst0 21 (by decide)])
              dsimp only at eParam
              rw [show s3 11 = y by simp [s3, s2, s1]] at eParam
              have eParam' := sb_weaken eParam hParamBd
              let sP := sbUpd (sbUpd (sbUpd s3 15 (List.replicate S true))
                16 (List.replicate m true)) 17 (List.replicate (2 ^ m) true)
              have hsP11 : sP 11 = y := by simp [sP, s3, s2, s1]
              have hsP12 : sP 12 = T := by simp [sP, s3]
              have hsP13 : sP 13 = v := by simp [sP, s3, s2]
              have hsP14 : sP 14 = pktC := by simp [sP, s3]
              have hsP_lo : ∀ i : Fin 24, i.val ≤ 10 → sP i = [] := fun i hi => by
                dsimp only [sP, s3, s2, s1]
                by_cases h0i : i = 0
                · subst h0i; simp [sbUpd]
                · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hst0 i (fun h => h0i (Fin.ext h))
              have hResP : ∀ a b : Word,
                  sbUpd (sbUpd (sbUpd (sbUpd (sbUpd sP 18 a) 19 b) 18 []) 19 []) 20 [] = sP := by
                intro a b; funext r; dsimp only [sbUpd]
                by_cases h20r : r = 20; · subst h20r; simp [sP, s3, s2, s1, hst0 20 (by decide)]
                by_cases h19r : r = 19; · subst h19r; simp [h20r, sP, s3]
                by_cases h18r : r = 18; · subst h18r; simp [h20r, h19r, sP, s3, s2]
                simp [h20r, h19r, h18r]
              have eCpT := @sb_copyWord 24 12 18 19 (by decide) (by decide) (by decide) sP
                (by simp [sP, s3])
              rw [hsP12, show sP 18 = [] by simp [sP, s3, s2], List.append_nil] at eCpT
              let sT1 := sbUpd sP 18 T
              have eCp2m := @sb_copyWord 24 17 19 20 (by decide) (by decide) (by decide) sT1
                (by simp [sT1, sP, s3, s2, s1, hst0 20 (by decide)])
              rw [show sT1 17 = List.replicate (2 ^ m) true by simp [sT1, sP],
                show sT1 19 = [] by simp [sT1, sP, s3], List.length_replicate, List.append_nil] at eCp2m
              let sT2 := sbUpd sT1 19 (List.replicate (2 ^ m) true)
              have eEqT := @sb_eqLen 24 18 19 20 (by decide) (by decide) (by decide) sT2
                (by simp [sT2, sT1, sP, s3, s2, s1, hst0 20 (by decide)])
              rw [show sT2 18 = T by simp [sT2, sT1],
                show sT2 19 = List.replicate (2 ^ m) true from sbUpd_self _ _ _,
                List.length_replicate, hResP] at eEqT
              have hCsplit : C_tot * (pkt.length + 2) ^ D =
                  2 * (C_sim * (pkt.length + 2) ^ D) +
                  2 * (C_monF * (pkt.length + 2) ^ D) + C_monP * (pkt.length + 2) ^ D +
                  (200 * (C_S + 2) ^ 2 + 100 * k + 500) * (pkt.length + 2) ^ D +
                  2 * (300 * (C_S + 2) ^ 2 * (pkt.length + 2) ^ D) + 3500 * (pkt.length + 2) ^ D := by
                dsimp only [C_tot]; ring
              by_cases hTlen : T.length = 2 ^ m
              · simp only [hTlen, ↓reduceIte] at eEqT
                simp only [hTlen, decide_true, Bool.true_and]
                have eBP := @sb_checkMonomialLen (bmSKPktConst M_c M_k c k) (bmSKPktExp M_k k)
                  true 11 14 (by decide) (by decide) sP
                  (by simp [sP, s3, s2]) (by simp [sP, s3])
                  (by simp [sP, s3, s2, s1, hst0 20 (by decide)])
                  (by simp [sP, s3, s2, s1, hst0 21 (by decide)])
                dsimp only at eBP; simp only [↓reduceIte] at eBP; rw [hsP11, hsP14] at eBP
                have eBP' := sb_weaken eBP (by
                  have := hMonP; dsimp only [C_monP] at this ⊢; omega : _ ≤
                    C_monP * (pkt.length + 2) ^ D + 12 * y.length + 12 * pktC.length + 40)
                by_cases hPktB : pktC.length ≤ bmSKPktBudget M_c M_k c k y.length
                · have hPktB' : pktC.length ≤ bmSKPktConst M_c M_k c k * (y.length + 2) ^ bmSKPktExp M_k k :=
                    hPktB
                  simp only [hPktB', ↓reduceIte] at eBP'
                  simp only [hPktB, decide_true, Bool.true_and]
                  let Bsim := C_sim * (pkt.length + 2) ^ D
                  have eET := sb_kannanEvalTable hp_et m sP hsP_lo (by simp [sP])
                    (by simp [sP, s3, s2]) (by simp [sP, s3])
                    (by simp [sP, s3, s2, s1, hst0 20 (by decide)])
                    (by simp [sP, s3, s2, s1, hst0 21 (by decide)])
                  dsimp only at eET; rw [hsP11, hsP12] at eET
                  have hET_bd : cleanSimConst p_et c_et k_et *
                      ((bmTuple3 (SATCertificate.unary m) T (y.take m)).length + 2) ^ (k_et + 1) ≤ Bsim := by
                    have htk : (y.take m).length ≤ pkt.length := by simp; omega
                    have hlen : (bmTuple3 (SATCertificate.unary m) T (y.take m)).length + 2 =
                        2 * (m + 1) + (2 * T.length + (y.take m).length + 1) + 1 + 2 := by
                      simp [bmTuple3, pairProof, SATCertificate.unary_length]; omega
                    have hpow : ((bmTuple3 (SATCertificate.unary m) T (y.take m)).length + 2) ^ (k_et + 1) ≤
                        A_S ^ Km * (pkt.length + 2) ^ D := by
                      refine le_trans (Nat.pow_le_pow_right (by omega)
                        (show k_et + 1 ≤ Km by dsimp only [Km]; omega)) ?_
                      rw [hlen]; exact (hSimPow T.length (y.take m).length (by omega) htk).2
                    have h1 := Nat.mul_le_mul_left (cleanSimConst p_et c_et k_et) hpow
                    rw [← Nat.mul_assoc] at h1
                    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                  have eET' := sb_weaken eET (Nat.add_le_add_right hET_bd _)
                  cases hev : evalTable m T (y.take m) with
                  | false =>
                      simp only [hev, Bool.false_eq_true, ↓reduceIte] at eET'
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨sP, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eParam'
                        (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_0 eEqT (sb_seq2_1 eBP'
                          (sb_seq2_0 eET' (sb_ret (0 : Fin 2) sP)))))))))) (by omega)⟩
                  | true =>
                      simp only [hev, ↓reduceIte] at eET'
                      simp only [Bool.true_and]
                      obtain ⟨sEnd, eV⟩ := sb_skSig2CheckV hp_ct hp_cp hp_cs M_c M_k c k sP
                        Bsim (C_monF * (pkt.length + 2) ^ D) hsP_lo
                        (by rw [hsP11]; simp [sP, S, c2]) (by rw [hsP11]; simp [sP, S, m, c2])
                        (by rw [hsP11]; simp [sP, S, m, c2])
                        (by simp [sP, s3, s2]) (by simp [sP, s3])
                        (by simp [sP, s3, s2, s1, hst0 20 (by decide)])
                        (by simp [sP, s3, s2, s1, hst0 21 (by decide)])
                        (by simp [sP, s3, s2, s1, hst0 22 (by decide)])
                        (by simp [sP, s3, s2, s1, hst0 23 (by decide)])
                        (by rw [hsP11]; exact hMonF)
                        (fun xs hxs => by
                          rw [hsP13] at hxs; rw [hsP11, hsP12]
                          have hlen : (bmTuple3 (SATCertificate.unary m) xs T).length + 2 =
                              2 * (m + 1) + (2 * xs.length + T.length + 1) + 1 + 2 := by
                            simp [bmTuple3, pairProof, SATCertificate.unary_length]; omega
                          have hpow : ((bmTuple3 (SATCertificate.unary m) xs T).length + 2) ^ (k_ct + 1) ≤
                              A_S ^ Km * (pkt.length + 2) ^ D := by
                            refine le_trans (Nat.pow_le_pow_right (by omega)
                              (show k_ct + 1 ≤ Km by dsimp only [Km]; omega)) ?_
                            rw [hlen]; exact (hSimPow xs.length T.length (by omega) (by omega)).2
                          have h1 := Nat.mul_le_mul_left (cleanSimConst p_ct c_ct k_ct) hpow
                          rw [← Nat.mul_assoc] at h1
                          exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
                        (fun f z hf hz => by
                          rw [hsP13] at hf hz; rw [hsP14]
                          have hlen : (bmTuple3 pktC f z).length + 2 ≤ A_S * (pkt.length + 2) ^ max k 1 := by
                            have h1 : (bmTuple3 pktC f z).length =
                                2 * pktC.length + (2 * f.length + z.length + 1) + 1 := by
                              simp [bmTuple3, pairProof, SATCertificate.unary_length]; omega
                            have hp1 : pkt.length + 2 ≤ (pkt.length + 2) ^ max k 1 := by
                              have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (le_max_right k 1)
                              rwa [Nat.pow_one] at this
                            have h24 : 24 * (pkt.length + 2) ≤ A_S * (pkt.length + 2) ^ max k 1 :=
                              Nat.mul_le_mul (by dsimp only [A_S]; omega) hp1
                            omega
                          have hExp : max k 1 * Km ≤ D := by
                            dsimp only [D]; by_cases hk0 : k = 0
                            · subst hk0; simp; omega
                            · rw [max_eq_left (by omega)]; omega
                          have hpow : ((bmTuple3 pktC f z).length + 2) ^ (k_cp + 1) ≤
                              A_S ^ Km * (pkt.length + 2) ^ D := by
                            refine le_trans (Nat.pow_le_pow_right (by omega)
                              (show k_cp + 1 ≤ Km by dsimp only [Km]; omega)) ?_
                            have h1 := Nat.pow_le_pow_left hlen Km
                            rw [Nat.mul_pow, ← Nat.pow_mul] at h1
                            exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hExp))
                          have h1 := Nat.mul_le_mul_left (cleanSimConst p_cp c_cp k_cp) hpow
                          rw [← Nat.mul_assoc] at h1
                          exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
                        (fun T' hT' => by
                          rw [hsP13] at hT'; rw [hsP11, hsP14]
                          have hlen : (bmTuple4 (List.replicate m true) (List.replicate S true) T' pktC).length + 2 =
                              2 * m + (2 * S + (2 * T'.length + pktC.length + 1) + 1) + 1 + 2 := by
                            simp [bmTuple4, pairProof, SATCertificate.unary_length]; omega
                          have hpow : ((bmTuple4 (List.replicate m true) (List.replicate S true)
                              T' pktC).length + 2) ^ (k_cs + 1) ≤ A_S ^ Km * (pkt.length + 2) ^ D := by
                            refine le_trans (Nat.pow_le_pow_right (by omega)
                              (show k_cs + 1 ≤ Km by dsimp only [Km]; omega)) ?_
                            rw [hlen]; exact (hSimPow T'.length pktC.length (by omega) (by omega)).1
                          have h1 := Nat.mul_le_mul_left (cleanSimConst p_cs c_cs k_cs) hpow
                          rw [← Nat.mul_assoc] at h1
                          exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
                      rw [hsP11, hsP12, hsP13, hsP14] at eV
                      change SB _ sP _ sEnd (Bsim + 2 * (C_monF * (pkt.length + 2) ^ D) +
                        80 * S + 80 * (2 ^ m) + 80 * m +
                        140 * (y.length + T.length + v.length + pktC.length + 2)) at eV
                      exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eParam'
                        (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_0 eEqT (sb_seq2_1 eBP'
                          (sb_seq2_1 eET' eV))))))))) (by dsimp only [Bsim]; omega)⟩
                · have hPktB' : ¬(pktC.length ≤ bmSKPktConst M_c M_k c k * (y.length + 2) ^ bmSKPktExp M_k k) :=
                    hPktB
                  simp only [hPktB', ↓reduceIte] at eBP'
                  simp only [hPktB, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨sP, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eParam'
                    (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_0 eEqT (sb_seq2_0 eBP'
                      (sb_ret (0 : Fin 2) sP))))))))) (by omega)⟩
              · simp only [hTlen, ↓reduceIte] at eEqT
                simp only [hTlen, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact ⟨sP, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eParam'
                  (sb_seq1 eCpT (sb_seq1 eCp2m (sb_seq2_1 eEqT (sb_ret (0 : Fin 2) sP)))))))) (by omega)⟩

private theorem satWord_iff_exists_evalRaw (y : Word) :
    SATCertificate.satWord y = true ↔
      ∃ u : Word, u.length ≤ y.length ∧ bmEvalRawFormula y u = true := by
  constructor
  · intro hsat
    cases hdec : SATCertificate.decodeFormula y with
    | none => rw [SATCertificate.satWord_malformed hdec] at hsat; cases hsat
    | some nf =>
        rcases nf with ⟨n, f⟩
        have hy_eq : y = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hdec
        have hsat_f : FiniteSearch.Satisfiable f := by
          rw [hy_eq, SATCertificate.satWord_encodeFormula_iff] at hsat; exact hsat
        obtain ⟨σ, hσ⟩ := hsat_f
        let u : Word := (List.range n).map fun i => if h : i < n then σ ⟨i, h⟩ else false
        have hn_le : n ≤ y.length := by
          rw [hy_eq]; simp [SATCertificate.encodeFormula, SATCertificate.unary_length]; omega
        have hu_len : u.length ≤ y.length := by simp only [u, List.length_map, List.length_range]; exact hn_le
        have hwa : ConstructiveKarpLipton.wordAssignment u = σ := by
          funext ⟨i, hi⟩
          have hiu : i < u.length := by simp only [u, List.length_map, List.length_range]; exact hi
          simp only [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup,
            List.getElem?_eq_getElem hiu, Option.getD_some, u, List.getElem_map, List.getElem_range,
            hi, ↓reduceDIte]
        refine ⟨u, hu_len, ?_⟩
        rw [hy_eq, bmEvalRawFormula_encodeFormula, hwa]; exact hσ
  · rintro ⟨u, _, hev⟩
    obtain ⟨n, f, hy_eq, hsat⟩ := bmEvalRawFormula_eq_true_imp_exists hev
    rw [hy_eq, SATCertificate.satWord_encodeFormula_iff]
    exact ⟨_, hsat⟩

/-- **Clocked `Σ₂^p` Membership of `bmSingleKannanLang` (`LEM`-free constructive):**
Whenever `p_cov` decides `bmCovPadPacket` in clock `c_cov * (|w| + 2) ^ k_cov`, taking
`M_c := bmCovMaxConst p_cov c_cov k_cov` and `M_k := bmCovMaxExp k_cov` places
`bmSingleKannanLang M_c M_k c k` in genuine uniform clocked `InBM_Sigma2`. -/
theorem bmSingleKannanLang_inBM_Sigma2 {p_cov : Program} {c_cov k_cov : Nat}
    (hp_cov : ∀ w : Word, bmEvaluate p_cov w (c_cov * (w.length + 2) ^ k_cov) =
      some (bmCovPadPacket w)) (c k : Nat) :
    InBM_Sigma2 (bmSingleKannanLang (bmCovMaxConst p_cov c_cov k_cov) (bmCovMaxExp k_cov) c k) := by
  let M_c := bmCovMaxConst p_cov c_cov k_cov
  let M_k := bmCovMaxExp k_cov
  let c2 := c * 2 ^ k
  obtain ⟨pF, ctF, ktF, hRaw⟩ := bmEvalRawFormula_inBM_P
  obtain ⟨pT, ctT, ktT, hTrue⟩ := bmSKSig2TruePacket_inBM_P p_cov c_cov k_cov M_c M_k c k
  obtain ⟨pD, ctD, ktD, hDisp⟩ := bmTagDispatch_inBM_P pF pT ctF ktF ctT ktT false
  let K_u := max 1 (max k (bmSKPktExp M_k k))
  let C_u := 4 * c2 + 6 + bmSKPktConst M_c M_k c k
  let K_v := max k (bmSKFormulaExp M_k k)
  let C_v := 3 * bmSKFormulaConst M_c M_k c k + 2 * c2 + 6
  refine ⟨pD, C_u, K_u, C_v, K_v, ctD, ktD, fun x => ?_⟩
  cases x with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨u, _, hall⟩
        have h0 := hall [] (Nat.zero_le _)
        dsimp only at h0; rw [hDisp] at h0
        simp [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof] at h0
  | cons tag y =>
      have h1N : 1 ≤ (tag :: y).length + 1 := Nat.succ_pos _
      have hN_eq : (tag :: y).length + 1 = y.length + 2 := by simp
      cases tag with
      | false =>
          simp only [bmSingleKannanLang]
          rw [satWord_iff_exists_evalRaw y]
          constructor
          · rintro ⟨u, hu, hev⟩
            have hu' : u.length ≤ C_u * ((false :: y).length + 1) ^ K_u := by
              have h1 : y.length ≤ (y.length + 2) ^ K_u := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ y.length + 2)
                  (show 1 ≤ K_u by dsimp only [K_u]; omega)
                rw [Nat.pow_one] at this; omega
              have h2 : (y.length + 2) ^ K_u ≤ C_u * (y.length + 2) ^ K_u :=
                Nat.le_mul_of_pos_left _ (by dsimp only [C_u]; omega)
              rw [hN_eq]; omega
            refine ⟨u, hu', fun v _ => ?_⟩
            rw [hDisp]
            simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
              Bool.false_eq_true, ↓reduceIte, hRaw, bmEvalRawFormulaPacket, bmTuple2, hev, beq_self_eq_true]
          · rintro ⟨u, _, hall⟩
            have h0 := hall [] (Nat.zero_le _)
            rw [hDisp] at h0
            simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
              Bool.false_eq_true, ↓reduceIte, hRaw, bmEvalRawFormulaPacket, bmTuple2,
              Option.some.injEq, beq_iff_eq] at h0
            have hsat : SATCertificate.satWord y = true := by
              obtain ⟨n, f, hy_eq, hsf⟩ := bmEvalRawFormula_eq_true_imp_exists h0
              rw [hy_eq, SATCertificate.satWord_encodeFormula_iff]; exact ⟨_, hsf⟩
            exact (satWord_iff_exists_evalRaw y).mp hsat
      | true =>
          let S := c2 * (y.length + 1) ^ k
          let m := KannanTheorem.prefixVarCount S
          let M := bmSKFormulaMax M_c M_k c k y.length
          let B := bmSKPktBudget M_c M_k c k y.length
          have hS_pos : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
          have h2m_le : 2 ^ m ≤ 2 * S + 1 := (KannanTheorem.prefixVarCount_spec S).2.1
          have hm_le : m ≤ 2 * S + 1 := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2m_le
          have h1y2 : 1 ≤ y.length + 2 := by omega
          constructor
          · intro htrue
            dsimp only [bmSingleKannanLang] at htrue
            cases hhas : bmHasCertifiedPkt M B with
            | false => simp [hhas, M, B, M_c, M_k] at htrue
            | true =>
                have hev : evalTable m (firstHardTable m S) (y.take m) = true := by
                  simpa only [hhas, ↓reduceIte, KannanTheorem.kannanHardLang, S, m, c2, M, B, M_c, M_k]
                    using htrue
                simp only [bmHasCertifiedPkt, List.any_eq_true, mem_wordsUpTo_iff] at hhas
                obtain ⟨pkt₀, hpkt_le, hcert_b⟩ := hhas
                have hcert := (bmCheckPacketCertifiedBool_eq_true_iff M pkt₀).mp hcert_b
                let T_hard := firstHardTable m S
                have hHard := firstHardTable_spec hS_pos
                have hu_len : (pairProof T_hard pkt₀).length ≤ C_u * ((true :: y).length + 1) ^ K_u := by
                  have hpair : (pairProof T_hard pkt₀).length = 2 * T_hard.length + pkt₀.length + 1 := by
                    simp [pairProof, SATCertificate.unary_length]; omega
                  have hB_le : B ≤ bmSKPktConst M_c M_k c k * (y.length + 2) ^ K_u :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1y2
                      (le_trans (le_max_right _ _) (le_max_right _ _)))
                  have h4S : 4 * S ≤ 4 * c2 * (y.length + 2) ^ K_u := by
                    have h1 : (y.length + 1) ^ k ≤ (y.length + 2) ^ K_u :=
                      le_trans (Nat.pow_le_pow_left (by omega) k)
                        (Nat.pow_le_pow_right h1y2 (le_trans (le_max_left _ _) (le_max_right _ _)))
                    dsimp only [S]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
                  have h1Ku : 1 ≤ (y.length + 2) ^ K_u := Nat.one_le_pow _ _ h1y2
                  have hCsp : C_u * (y.length + 2) ^ K_u =
                      4 * c2 * (y.length + 2) ^ K_u + 6 * (y.length + 2) ^ K_u +
                      bmSKPktConst M_c M_k c k * (y.length + 2) ^ K_u := by dsimp only [C_u]; ring
                  rw [hN_eq, hpair, hHard.1]; omega
                refine ⟨pairProof T_hard pkt₀, hu_len, fun v _ => ?_⟩
                dsimp only; rw [hDisp]
                simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                  Bool.false_eq_true, ↓reduceIte, bmTuple2, hTrue, bmSKSig2TruePacket,
                  Option.some.injEq, beq_iff_eq]
                have hS_eq : c * 2 ^ k * (y.length + 1) ^ k = S := rfl
                have hm_eq : KannanTheorem.prefixVarCount S = m := rfl
                have hM_eq : bmSKFormulaMax M_c M_k c k y.length = M := rfl
                have hB_eq : bmSKPktBudget M_c M_k c k y.length = B := rfl
                rw [hS_eq, hm_eq, hM_eq, hB_eq]
                have hTh_len : T_hard.length = 2 ^ m := hHard.1
                have hev' : evalTable m T_hard (y.take m) = true := hev
                simp only [hTh_len, hpkt_le, hev', decide_true, Bool.true_and]
                cases v with
                | nil => rfl
                | cons tagV restV =>
                    cases tagV with
                    | false =>
                        by_cases hxs : restV.length ≤ S
                        · simp only [hxs, decide_true, Bool.not_true, Bool.false_or]
                          cases hct : KannanTheorem.computesTableBool m restV T_hard with
                          | false => rfl
                          | true =>
                              exact False.elim (hHard.2.1
                                ((KannanTheorem.mem_coveredTables_iff_computesTableBool m S T_hard).mpr
                                  ⟨restV, hxs, hct⟩))
                        · simp only [hxs, decide_false, Bool.not_false, Bool.true_or]
                    | true =>
                        cases restV with
                        | nil => rfl
                        | cons tag2 pay =>
                            cases tag2 with
                            | false =>
                                cases hufz : unpackPairProof pay with
                                | none => simp only [hufz]
                                | some pfz =>
                                    rcases pfz with ⟨f_raw, z_wit⟩
                                    by_cases hfz : f_raw.length ≤ M ∧ z_wit.length ≤ M
                                    · simp only [hufz, hfz.1, hfz.2, decide_true, Bool.and_self,
                                        Bool.not_true, Bool.false_or]
                                      exact hcert f_raw z_wit hfz.1 hfz.2
                                    · have hf : (decide (f_raw.length ≤ M) &&
                                          decide (z_wit.length ≤ M)) = false :=
                                        Bool.eq_false_iff.mpr fun h => by
                                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hfz h
                                      simp only [hufz, hf, Bool.not_false, Bool.true_or]
                            | true =>
                                by_cases hlt : pay.length = 2 ^ m ∧
                                    KannanTheorem.wordLexLt pay T_hard = true
                                · simp only [hlt.1, hlt.2, decide_true, Bool.and_self,
                                    Bool.not_true, Bool.false_or]
                                  obtain ⟨pre, suf, hsplit, hpre⟩ := hHard.2.2
                                  have hcov : pay ∈ coveredTables m S :=
                                    hpre pay ((KannanTheorem.mem_prefix_wordsOfLen_iff_wordLexLt
                                      hsplit hlt.1).mpr hlt.2)
                                  have hsatF : FiniteSearch.Satisfiable
                                      (bmCovFormula p_cov c_cov k_cov m S pay) :=
                                    (bmCovFormula_satisfiable_iff hp_cov m S pay).mpr hcov
                                  have hflen : (SATCertificate.encodeFormula
                                      (bmCovFormula p_cov c_cov k_cov m S pay)).length ≤ M := by
                                    rw [← bmCovFormulaWord_eq]
                                    exact le_trans
                                      (bmCovFormulaWord_length_le p_cov c_cov k_cov m S pay hm_le (by omega))
                                      (bmSKFormulaMax_ge M_c M_k c k y.length)
                                  rw [bmCovFormulaWord_eq]
                                  exact (bmCheckPacketCertified_satisfiable_iff hcert _ hflen).mpr hsatF
                                · have hf : (decide (pay.length = 2 ^ m) &&
                                      KannanTheorem.wordLexLt pay T_hard) = false :=
                                    Bool.eq_false_iff.mpr fun h => by
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hlt h
                                  simp only [hf, Bool.not_false, Bool.true_or]
          · rintro ⟨u, _, hall⟩
            have hEval : ∀ v : Word, v.length ≤ C_v * ((true :: y).length + 1) ^ K_v →
                bmSKSig2TruePacket p_cov c_cov k_cov M_c M_k c k (bmTuple3 y u v) = true := by
              intro v hv
              have h := hall v hv
              dsimp only at h; rw [hDisp] at h
              simpa only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                Bool.false_eq_true, ↓reduceIte, bmTuple2, hTrue, Option.some.injEq, beq_iff_eq] using h
            have h0 := hEval [] (Nat.zero_le _)
            simp only [bmSKSig2TruePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof] at h0
            cases huu : unpackPairProof u with
            | none => simp [huu] at h0
            | some pu =>
                rcases pu with ⟨T, pktC⟩
                simp only [huu, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h0
                obtain ⟨⟨hT_len, hpkt_le⟩, hev⟩ := h0
                change T.length = 2 ^ m at hT_len
                change pktC.length ≤ B at hpkt_le
                change evalTable m T (y.take m) = true at hev
                have h1Kv : 1 ≤ (y.length + 2) ^ K_v := Nat.one_le_pow _ _ h1y2
                have hM_le : M ≤ bmSKFormulaConst M_c M_k c k * (y.length + 2) ^ K_v :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1y2 (le_max_right _ _))
                have hS_le : S ≤ c2 * (y.length + 2) ^ K_v :=
                  Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) k)
                    (Nat.pow_le_pow_right h1y2 (le_max_left _ _)))
                have hCv_sp : C_v * ((true :: y).length + 1) ^ K_v =
                    3 * (bmSKFormulaConst M_c M_k c k * (y.length + 2) ^ K_v) +
                    2 * (c2 * (y.length + 2) ^ K_v) + 6 * (y.length + 2) ^ K_v := by
                  rw [hN_eq]; dsimp only [C_v]; ring
                have hcert : ∀ f_raw z_wit : Word, f_raw.length ≤ M → z_wit.length ≤ M →
                    bmCheckPacketPair pktC f_raw z_wit = true := by
                  intro f_raw z_wit hf hz
                  let v := true :: false :: pairProof f_raw z_wit
                  have hv_len : v.length ≤ C_v * ((true :: y).length + 1) ^ K_v := by
                    have : v.length = 2 + (2 * f_raw.length + z_wit.length + 1) := by
                      simp [v, pairProof, SATCertificate.unary_length]; omega
                    omega
                  have h := hEval v hv_len
                  simp only [bmSKSig2TruePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                    huu, v] at h
                  change (decide (T.length = 2 ^ m) && decide (pktC.length ≤ B) &&
                    evalTable m T (y.take m) &&
                    (!(decide (f_raw.length ≤ M) && decide (z_wit.length ≤ M)) ||
                      bmCheckPacketPair pktC f_raw z_wit)) = true at h
                  simpa only [hT_len, hpkt_le, hev, hf, hz, decide_true, Bool.and_self,
                    Bool.true_and, Bool.not_true, Bool.false_or] using h
                have hhas : bmHasCertifiedPkt M B = true := by
                  simp only [bmHasCertifiedPkt, List.any_eq_true, mem_wordsUpTo_iff]
                  exact ⟨pktC, hpkt_le, (bmCheckPacketCertifiedBool_eq_true_iff M pktC).mpr hcert⟩
                have hT_eq : T = firstHardTable m S := by
                  refine (KannanTheorem.eq_firstHardTable_iff hS_pos T).mpr ⟨hT_len, ?_, ?_⟩
                  · intro xs hxs
                    have hv_len : (false :: xs).length ≤ C_v * ((true :: y).length + 1) ^ K_v := by
                      rw [List.length_cons]; omega
                    have h := hEval (false :: xs) hv_len
                    simp only [bmSKSig2TruePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                      huu] at h
                    change (decide (T.length = 2 ^ m) && decide (pktC.length ≤ B) &&
                      evalTable m T (y.take m) &&
                      (!decide (xs.length ≤ S) || !KannanTheorem.computesTableBool m xs T)) = true at h
                    simpa only [hT_len, hpkt_le, hev, hxs, decide_true, Bool.true_and,
                      Bool.not_true, Bool.false_or, Bool.not_eq_true'] using h
                  · intro T' hT' hlex
                    have hT'_le : T'.length ≤ 2 * S + 1 := by omega
                    have hv_len : (true :: true :: T').length ≤ C_v * ((true :: y).length + 1) ^ K_v := by
                      rw [List.length_cons, List.length_cons]; omega
                    have h := hEval (true :: true :: T') hv_len
                    simp only [bmSKSig2TruePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                      huu] at h
                    change (decide (T.length = 2 ^ m) && decide (pktC.length ≤ B) &&
                      evalTable m T (y.take m) &&
                      (!(decide (T'.length = 2 ^ m) && KannanTheorem.wordLexLt T' T) ||
                        bmSelfReduceEval pktC (bmCovFormulaWord p_cov c_cov k_cov m S T'))) = true at h
                    have hsr : bmSelfReduceEval pktC (bmCovFormulaWord p_cov c_cov k_cov m S T') = true := by
                      simpa only [hT_len, hpkt_le, hev, hT', hlex, decide_true, Bool.and_self,
                        Bool.true_and, Bool.not_true, Bool.false_or] using h
                    rw [bmCovFormulaWord_eq] at hsr
                    exact (KannanTheorem.mem_coveredTables_iff_computesTableBool m S T').mp
                      ((bmCovFormula_satisfiable_iff hp_cov m S T').mp (bmSelfReduceEval_sound pktC _ hsr))
                simp only [bmSingleKannanLang, M, B, M_c, M_k] at hhas ⊢
                rw [hhas]
                simpa only [↓reduceIte, KannanTheorem.kannanHardLang, S, m, c2, hT_eq] using hev

/-- **Clocked `S₂^p / 1` Membership of `bmSingleKannanLang` (`LEM`-free constructive):**
Using the single computable advice bit `bmSingleKannanAdviceBit`, the same language
`bmSingleKannanLang` lies in uniform clocked `InBM_S2P_Advice1`. -/
theorem bmSingleKannanLang_inBM_S2P_Advice1 {p_cov : Program} {c_cov k_cov : Nat}
    (hp_cov : ∀ w : Word, bmEvaluate p_cov w (c_cov * (w.length + 2) ^ k_cov) =
      some (bmCovPadPacket w)) (c k : Nat) :
    InBM_S2P_Advice1 (bmSingleKannanLang (bmCovMaxConst p_cov c_cov k_cov) (bmCovMaxExp k_cov) c k) := by
  let M_c := bmCovMaxConst p_cov c_cov k_cov
  let M_k := bmCovMaxExp k_cov
  let c2 := c * 2 ^ k
  obtain ⟨pF, ctF, ktF, hRaw⟩ := bmEvalRawFormula_inBM_P
  obtain ⟨pT, ctT, ktT, hTD⟩ := bmTableDuelPacket_inBM_P p_cov c_cov k_cov c2 k
  obtain ⟨pD, ctD, ktD, hDisp⟩ := bmTagDispatch_inBM_P pF pT ctF ktF ctT ktT true
  let K_u := max 1 (max k (bmSKPktExp M_k k))
  let C_u := 4 * c2 + 6 + bmSKPktConst M_c M_k c k
  refine ⟨pD, bmSingleKannanAdviceBit M_c M_k c k, C_u, K_u, C_u, K_u, ctD, ktD, fun x => ?_⟩
  cases x with
  | nil =>
      refine ⟨fun h => False.elim (Bool.noConfusion h), fun _ => ⟨[], Nat.zero_le _, fun u _ => ?_⟩⟩
      dsimp only; rw [hDisp]
      simp [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
  | cons tag y =>
      have hN_eq : (tag :: y).length + 1 = y.length + 2 := by simp
      have h1y2 : 1 ≤ y.length + 2 := by omega
      cases tag with
      | false =>
          constructor
          · intro hsat
            obtain ⟨u, hu, hev⟩ := (satWord_iff_exists_evalRaw y).mp hsat
            have hu' : u.length ≤ C_u * ((false :: y).length + 1) ^ K_u := by
              have h1 : y.length ≤ (y.length + 2) ^ K_u := by
                have := Nat.pow_le_pow_right h1y2 (show 1 ≤ K_u by dsimp only [K_u]; omega)
                rw [Nat.pow_one] at this; omega
              have h2 : (y.length + 2) ^ K_u ≤ C_u * (y.length + 2) ^ K_u :=
                Nat.le_mul_of_pos_left _ (by dsimp only [C_u]; omega)
              rw [hN_eq]; omega
            refine ⟨u, hu', fun v _ => ?_⟩
            dsimp only; rw [hDisp]
            simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
              ↓reduceIte, hRaw, bmEvalRawFormulaPacket, bmTuple2, hev, beq_self_eq_true]
          · intro hunsat
            refine ⟨[], Nat.zero_le _, fun u _ => ?_⟩
            dsimp only; rw [hDisp]
            simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
              ↓reduceIte, hRaw, bmEvalRawFormulaPacket, bmTuple2]
            cases hev : bmEvalRawFormula y u with
            | false => rfl
            | true =>
                obtain ⟨n, f, hy_eq, hsf⟩ := bmEvalRawFormula_eq_true_imp_exists hev
                have hst : SATCertificate.satWord y = true := by
                  rw [hy_eq, SATCertificate.satWord_encodeFormula_iff]; exact ⟨_, hsf⟩
                exact False.elim (Bool.noConfusion (hst.symm.trans hunsat))
      | true =>
          let S := c2 * (y.length + 1) ^ k
          let m := KannanTheorem.prefixVarCount S
          let M := bmSKFormulaMax M_c M_k c k y.length
          let B := bmSKPktBudget M_c M_k c k y.length
          have hadv : bmSingleKannanAdviceBit M_c M_k c k (y.length + 1) = bmHasCertifiedPkt M B := rfl
          cases hhas : bmHasCertifiedPkt M B with
          | false =>
              constructor
              · intro htrue; simp [bmSingleKannanLang, hhas, M, B, M_c, M_k] at htrue
              · intro _
                refine ⟨[], Nat.zero_le _, fun u _ => ?_⟩
                dsimp only; rw [hDisp]
                simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                  List.length_cons, hadv, hhas, ↓reduceIte, Bool.false_eq_true]
          | true =>
              have hS_pos : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
              have h2m_le : 2 ^ m ≤ 2 * S + 1 := (KannanTheorem.prefixVarCount_spec S).2.1
              have hm_le : m ≤ 2 * S + 1 := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2m_le
              have hhas' := hhas
              simp only [bmHasCertifiedPkt, List.any_eq_true, mem_wordsUpTo_iff] at hhas'
              obtain ⟨pkt₀, hpkt_le, hcert_b⟩ := hhas'
              have hcert := (bmCheckPacketCertifiedBool_eq_true_iff M pkt₀).mp hcert_b
              let T_hard := firstHardTable m S
              have hTh_len : T_hard.length = 2 ^ m := (firstHardTable_spec hS_pos).1
              have hu_len : (pairProof T_hard pkt₀).length ≤ C_u * ((true :: y).length + 1) ^ K_u := by
                have hpair : (pairProof T_hard pkt₀).length = 2 * T_hard.length + pkt₀.length + 1 := by
                  simp [pairProof, SATCertificate.unary_length]; omega
                have hB_le : B ≤ bmSKPktConst M_c M_k c k * (y.length + 2) ^ K_u :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1y2
                    (le_trans (le_max_right _ _) (le_max_right _ _)))
                have h4S : 4 * S ≤ 4 * c2 * (y.length + 2) ^ K_u := by
                  have h1 : (y.length + 1) ^ k ≤ (y.length + 2) ^ K_u :=
                    le_trans (Nat.pow_le_pow_left (by omega) k)
                      (Nat.pow_le_pow_right h1y2 (le_trans (le_max_left _ _) (le_max_right _ _)))
                  dsimp only [S]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
                have h1Ku : 1 ≤ (y.length + 2) ^ K_u := Nat.one_le_pow _ _ h1y2
                have hCsp : C_u * (y.length + 2) ^ K_u =
                    4 * c2 * (y.length + 2) ^ K_u + 6 * (y.length + 2) ^ K_u +
                    bmSKPktConst M_c M_k c k * (y.length + 2) ^ K_u := by dsimp only [C_u]; ring
                rw [hN_eq, hpair, hTh_len]; omega
              have hComp : ∀ T' : Word, T'.length = 2 ^ m → T' ∈ coveredTables m S →
                  bmSelfReduceEval pkt₀ (bmCovFormulaWord p_cov c_cov k_cov m S T') = true := by
                intro T' hT' hcov
                have hsatF := (bmCovFormula_satisfiable_iff hp_cov m S T').mpr hcov
                have hflen : (SATCertificate.encodeFormula (bmCovFormula p_cov c_cov k_cov m S T')).length ≤ M := by
                  rw [← bmCovFormulaWord_eq]
                  exact le_trans (bmCovFormulaWord_length_le p_cov c_cov k_cov m S T' hm_le (by omega))
                    (bmSKFormulaMax_ge M_c M_k c k y.length)
                rw [bmCovFormulaWord_eq]
                exact (bmCheckPacketCertified_satisfiable_iff hcert _ hflen).mpr hsatF
              have hSpec := bmTableDuelRel_spec (c := c2) (k := k) hp_cov y pkt₀ hComp
              dsimp only at hSpec
              constructor
              · intro htrue
                have hkh : KannanTheorem.kannanHardLang c2 k y = true := by
                  simpa only [bmSingleKannanLang, hhas, ↓reduceIte, M, B, M_c, M_k, c2] using htrue
                refine ⟨pairProof T_hard pkt₀, hu_len, fun v _ => ?_⟩
                dsimp only; rw [hDisp]
                simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                  List.length_cons, hadv, hhas, ↓reduceIte, bmTuple2, hTD, bmTableDuelPacket]
                rw [hSpec.1 hkh v]; rfl
              · intro hfalse
                have hkh : KannanTheorem.kannanHardLang c2 k y = false := by
                  simpa only [bmSingleKannanLang, hhas, ↓reduceIte, M, B, M_c, M_k, c2] using hfalse
                refine ⟨pairProof T_hard pkt₀, hu_len, fun u _ => ?_⟩
                dsimp only; rw [hDisp]
                simp only [bmTagDispatchPred, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                  List.length_cons, hadv, hhas, ↓reduceIte, bmTuple2, hTD, bmTableDuelPacket]
                rw [hSpec.2 hkh u]; rfl

/-- **Constructive Single-Language Clocked `Σ₂^p` Infinitely-Often Kannan
(zero `LEM`, explicit computable window witnesses):**
For every `(c, k : Nat)`, there exists a single computable language `L` and explicit window bound
`W : Nat → Nat` such that `L ∈ InBM_Sigma2` (decided by a concrete polynomial-time clocked
`BinaryMachine`) and every threshold `N₀` has an explicit witness `n ∈ [N₀, W N₀]` with
`¬HasCircuitOfBitSize L n (c * (n + 1) ^ k)`. -/
theorem constructive_inBM_sigma2_kannan_io (c k : Nat) :
    ∃ (L : Word → Bool) (W : Nat → Nat),
      InBM_Sigma2 L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ n ≤ W N₀ ∧
        ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  obtain ⟨p_cov, c_cov, k_cov, hp_cov⟩ := bmCovPad_inBM_P
  let M_c := bmCovMaxConst p_cov c_cov k_cov
  let M_k := bmCovMaxExp k_cov
  refine ⟨bmSingleKannanLang M_c M_k c k, bmKannanWindowTop M_c M_k c k,
    bmSingleKannanLang_inBM_Sigma2 hp_cov c k, fun N₀ => ?_⟩
  obtain ⟨hge, hle, hnot⟩ := bmSingleKannan_io_witness_spec M_c M_k c k N₀
  exact ⟨bmConstructiveKannanIoWitness M_c M_k c k N₀, hge, hle, hnot⟩

/-- **Constructive Single-Language Clocked `Σ₂^p ∩ S₂^p / 1` Kannan
(zero `LEM`, explicit computable window witnesses):**
Refines `constructive_inBM_sigma2_kannan_io` by proving that the exact same single computable
language `L` simultaneously belongs to genuine clocked `InBM_Sigma2` and `InBM_S2P_Advice1`. -/
theorem constructive_inBM_sigma2_advice1_kannan (c k : Nat) :
    ∃ (L : Word → Bool) (W : Nat → Nat),
      InBM_Sigma2 L ∧ InBM_S2P_Advice1 L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ n ≤ W N₀ ∧
        ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  obtain ⟨p_cov, c_cov, k_cov, hp_cov⟩ := bmCovPad_inBM_P
  let M_c := bmCovMaxConst p_cov c_cov k_cov
  let M_k := bmCovMaxExp k_cov
  refine ⟨bmSingleKannanLang M_c M_k c k, bmKannanWindowTop M_c M_k c k,
    bmSingleKannanLang_inBM_Sigma2 hp_cov c k, bmSingleKannanLang_inBM_S2P_Advice1 hp_cov c k,
    fun N₀ => ?_⟩
  obtain ⟨hge, hle, hnot⟩ := bmSingleKannan_io_witness_spec M_c M_k c k N₀
  exact ⟨bmConstructiveKannanIoWitness M_c M_k c k N₀, hge, hle, hnot⟩

/-! ## Section 3: Clocked `InBM_MA_Advice1` Lift and Santhanam Bridge -/

/-! ### Unconditional Choice-Free Clocked `InBM_MA_Advice1` Lift -/

/-- Canonical packet encoding `(b :: y, u, r)` for a clocked Arthur–Merlin slice verifier
`Check : Bool → Word → Word → Word → Bool`. -/
def amCheckPacket (Check : Bool → Word → Word → Word → Bool) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (byw, ur) =>
      match byw with
      | [] => false
      | b :: y =>
          match unpackPairProof ur with
          | none => false
          | some (u, r) => Check b y u r

/-- Clocked Arthur–Merlin instance-checkable specification: pairs
`ObliviousSymmetricKannan.AMSelfCheckSpec` with uniform polynomial-time clocked
`BinaryMachine` decidability (`InBM_P`) of `amCheckPacket Check`. -/
structure ClockedAMSelfCheckSpec (L₁ : Word → Bool)
    (Check : Bool → Word → Word → Word → Bool)
    (a : Nat → Bool) (c₁ k₁ c₂ k₂ : Nat) : Prop where
  -- Probabilistic `2/3` vs `1/3` completeness/soundness over `wordsOfLen (c₂ * (|y| + 1)^k₂)`.
  amSpec : ObliviousSymmetricKannan.AMSelfCheckSpec L₁ Check a c₁ k₁ c₂ k₂
  -- Uniform clocked `BinaryMachine` decidability of `amCheckPacket Check`.
  check_inBM_P : InBM_P (amCheckPacket Check)

private def bmAmMergePacket (p₀ : Program) (c₀ k₀ ct₀ kt₀ : Nat)
    (p₁ : Program) (c₁ k₁ c₂ k₂ ct₁ kt₁ : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (bx, ur) =>
      match bx with
      | [] => false
      | b :: x =>
          match unpackPairProof ur with
          | none => false
          | some (u, r) =>
              match x with
              | [] => false
              | false :: y =>
                  decide (u.length ≤ c₀ * (y.length + 1) ^ k₀) &&
                    (bmEvaluate p₀ (bmTuple2 y u)
                      (ct₀ * ((bmTuple2 y u).length + 2) ^ kt₀) == some true)
              | true :: y =>
                  let mr₀ := c₂ * (y.length + 1) ^ k₂
                  let mr := c₂ * (y.length + 2) ^ k₂
                  let sub := bmTuple3 (b :: y) u (r.drop (mr - mr₀))
                  decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) &&
                    (bmEvaluate p₁ sub (ct₁ * (sub.length + 2) ^ kt₁) == some true)

private def sbAmMerge (p₀ : Program) (c₀ k₀ ct₀ kt₀ : Nat)
    (p₁ : Program) (c₁ k₁ c₂ k₂ ct₁ kt₁ : Nat) : StackBlock 24 2 :=
  let onFalse : StackBlock 24 2 :=
    sbSeq2 (sbCheckMonomialLen c₀ k₀ false 11 12) (sbRet 0)
      (sbSeq1 (sbPackPair 24 11 12 0 18) (sbCleanSim p₀ ct₀ kt₀ 13 false))
  let finishTrue : StackBlock 24 2 :=
    sbSeq1 (sbPackPair 24 12 13 15 18)
      (sbSeq1 (sbPackPair 24 11 15 0 18) (sbCleanSim p₁ ct₁ kt₁ 13 false))
  let onTrue : StackBlock 24 2 :=
    sbSeq2 (sbCheckMonomialLen c₁ k₁ false 11 12) (sbRet 0)
      (sbSeq1 (sbPushMonomial c₂ k₂ true 11 15)
        (sbSeq1 (sbPushMonomial c₂ k₂ false 11 16)
          (sbSeq1 (sbDropByLen 24 15 16)
            (sbSeq1 (sbDropByLen 24 13 15)
              (sbIfPop 14 (sbRet 0)
                (sbSeq1 (.push 11 false) finishTrue)
                (sbSeq1 (.push 11 true) finishTrue))))))
  let body : StackBlock 24 2 :=
    sbSeq2 (sbUnpackPair 24 18 12 13 23)
      (sbIfPop 11 (sbRet 0) onFalse onTrue)
      (sbRet 0)
  sbSeq2 (sbUnpackPair 24 0 11 18 23)
    (sbIfPop 11 (sbRet 0) (sbSeq1 (.push 14 false) body) (sbSeq1 (.push 14 true) body))
    (sbRet 0)

private theorem bmAmMergePacket_inBM_P (p₀ : Program) (c₀ k₀ ct₀ kt₀ : Nat)
    (p₁ : Program) (c₁ k₁ c₂ k₂ ct₁ kt₁ : Nat) :
    InBM_P (bmAmMergePacket p₀ c₀ k₀ ct₀ kt₀ p₁ c₁ k₁ c₂ k₂ ct₁ kt₁) := by
  let D := max (max (k₀ + 1) (k₁ + 1)) (max (k₂ + 1) (max (kt₀ + 1) (kt₁ + 1)))
  let C_m0 := 30 * (k₀ + 1) + 18 * c₀ + 20
  let C_m1 := 30 * (k₁ + 1) + 18 * c₁ + 20
  let C_m2 := 30 * (k₂ + 1) + 18 * c₂ + 20
  let C_sim := (cleanSimConst p₀ ct₀ kt₀ + cleanSimConst p₁ ct₁ kt₁) * 2 ^ D
  let C_tot := C_m0 + C_m1 + 2 * C_m2 + 8 * c₂ + C_sim + 300
  refine sb_poly (by omega : 0 < 24) (sbAmMerge p₀ c₀ k₀ ct₀ kt₀ p₁ c₁ k₁ c₂ k₂ ct₁ kt₁)
    (bmAmMergePacket p₀ c₀ k₀ ct₀ kt₀ p₁ c₁ k₁ c₂ k₂ ct₁ kt₁) C_tot D fun pkt => ?_
  let st0 : SBState 24 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 24, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ D := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ D by dsimp only [D]; omega)
    rwa [Nat.pow_one] at this
  have hC300 : 300 * (pkt.length + 2) ^ D ≤ C_tot * (pkt.length + 2) ^ D :=
    Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
  have hCsplit : C_tot * (pkt.length + 2) ^ D =
      C_m0 * (pkt.length + 2) ^ D + C_m1 * (pkt.length + 2) ^ D +
      2 * (C_m2 * (pkt.length + 2) ^ D) + 8 * c₂ * (pkt.length + 2) ^ D +
      C_sim * (pkt.length + 2) ^ D + 300 * (pkt.length + 2) ^ D := by
    dsimp only [C_tot]; ring
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [bmAmMergePacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨bx, ur⟩
      have hp1_eq : pkt = pairProof bx ur := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * bx.length + ur.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        bx ur st0 hp1_eq (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 bx) 18 ur
      cases bx with
      | nil =>
          simp only [bmAmMergePacket, hu1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨s1, sb_weaken (sb_seq2_0 e1 (sb_ifPop_empty (by simp) (sb_ret (0 : Fin 2) s1)))
            (by omega)⟩
      | cons b x =>
          let sPop := sbUpd s1 11 x
          have hs1_11 : s1 11 = b :: x := by simp [s1]
          have ePushB := sb_push (k := 24) 14 b sPop
          rw [show sPop 14 = [] by simp [sPop, s1, hst0 14 (by decide)]] at ePushB
          let sB := sbUpd sPop 14 [b]
          have hWrap : ∀ (res : Bool) {sEnd : SBState 24} {bd : Nat},
              SB (sbSeq2 (sbUnpackPair 24 18 12 13 23)
                (sbIfPop 11 (sbRet 0)
                  (sbSeq2 (sbCheckMonomialLen c₀ k₀ false 11 12) (sbRet 0)
                    (sbSeq1 (sbPackPair 24 11 12 0 18) (sbCleanSim p₀ ct₀ kt₀ 13 false)))
                  (sbSeq2 (sbCheckMonomialLen c₁ k₁ false 11 12) (sbRet 0)
                    (sbSeq1 (sbPushMonomial c₂ k₂ true 11 15)
                      (sbSeq1 (sbPushMonomial c₂ k₂ false 11 16)
                        (sbSeq1 (sbDropByLen 24 15 16)
                          (sbSeq1 (sbDropByLen 24 13 15)
                            (sbIfPop 14 (sbRet 0)
                              (sbSeq1 (.push 11 false)
                                (sbSeq1 (sbPackPair 24 12 13 15 18)
                                  (sbSeq1 (sbPackPair 24 11 15 0 18) (sbCleanSim p₁ ct₁ kt₁ 13 false))))
                              (sbSeq1 (.push 11 true)
                                (sbSeq1 (sbPackPair 24 12 13 15 18)
                                  (sbSeq1 (sbPackPair 24 11 15 0 18)
                                    (sbCleanSim p₁ ct₁ kt₁ 13 false)))))))))))
                (sbRet 0)) sB (if res then 1 else 0) sEnd bd →
              bd + 10 * pkt.length + 30 ≤ C_tot * (pkt.length + 2) ^ D →
              ∃ sFin, SB (sbAmMerge p₀ c₀ k₀ ct₀ kt₀ p₁ c₁ k₁ c₂ k₂ ct₁ kt₁) st0
                (if res then 1 else 0) sFin (C_tot * (pkt.length + 2) ^ D) := by
            intro res sEnd bd hBody hbd
            cases b with
            | false => exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_ifPop_false hs1_11 (sb_seq1 ePushB hBody))) (by omega)⟩
            | true => exact ⟨sEnd, sb_weaken (sb_seq2_0 e1 (sb_ifPop_true hs1_11 (sb_seq1 ePushB hBody))) (by omega)⟩
          cases hu2 : unpackPairProof ur with
          | none =>
              simp only [bmAmMergePacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 24 18 12 13 23
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                ur sB (by simp [sB, sPop, s1]) (by simp [sB, sPop, s1, hst0 12 (by decide)])
                (by simp [sB, sPop, s1, hst0 13 (by decide)])
                (by simp [sB, sPop, s1, hst0 23 (by decide)]) hu2
              exact hWrap false (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2)) (by omega)
          | some p2 =>
              rcases p2 with ⟨u, r⟩
              have hp2_eq : ur = pairProof u r := unpackPairProof_sound hu2
              have hp2_len : ur.length = 2 * u.length + r.length + 1 := by
                rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
              have e2 := @sb_unpackPair_some 24 18 12 13 23
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                u r sB (by simp [sB, sPop, s1, hp2_eq])
                (by simp [sB, sPop, s1, hst0 12 (by decide)])
                (by simp [sB, sPop, s1, hst0 13 (by decide)])
                (by simp [sB, sPop, s1, hst0 23 (by decide)])
              rw [← hp2_eq] at e2
              let s2 := sbUpd (sbUpd (sbUpd sB 18 []) 12 u) 13 r
              cases x with
              | nil =>
                  simp only [bmAmMergePacket, hu1, hu2, Bool.false_eq_true, ↓reduceIte]
                  exact hWrap false (sb_seq2_0 e2 (sb_ifPop_empty (by simp [sB, sPop]) (sb_ret (0 : Fin 2) s2)))
                    (by omega)
              | cons tag y =>
                  have hs2_11 : s2 11 = tag :: y := by simp [s2, sB, sPop]
                  let sY := sbUpd s2 11 y
                  have hsY11 : sY 11 = y := sbUpd_self _ _ _
                  have hsY_lo : ∀ i : Fin 24, i.val ≤ 10 → sY i = [] := fun i hi => by
                    dsimp only [sY, s2, sB, sPop, s1]
                    by_cases h0i : i = 0
                    · subst h0i; simp [sbUpd]
                    · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                      exact hst0 i (fun h => h0i (Fin.ext h))
                  have hylen : y.length ≤ pkt.length := by simp at hp1_len; omega
                  have hxorF : ∀ z : Bool, xor z false = z := fun z => by cases z <;> rfl
                  cases tag with
                  | false =>
                      simp only [bmAmMergePacket, hu1, hu2]
                      have eChk := @sb_checkMonomialLen c₀ k₀ false 11 12 (by decide) (by decide) sY
                        (by simp [sY, s2]) (by simp [sY, s2, sB, sPop, s1, hst0 19 (by decide)])
                        (by simp [sY, s2, sB, sPop, s1, hst0 20 (by decide)])
                        (by simp [sY, s2, sB, sPop, s1, hst0 21 (by decide)])
                      dsimp only at eChk; simp only [Bool.false_eq_true, ↓reduceIte] at eChk
                      rw [hsY11, show sY 12 = u by simp [sY, s2]] at eChk
                      have hM0 := mono_step_poly_base c₀ k₀ (y.length + 1) pkt.length D
                        (by omega) (by dsimp only [D]; omega)
                      dsimp only at hM0
                      have eChk' := sb_weaken eChk (by dsimp only [C_m0]; omega : _ ≤
                        C_m0 * (pkt.length + 2) ^ D + 12 * y.length + 12 * u.length + 40)
                      by_cases huB : u.length ≤ c₀ * (y.length + 1) ^ k₀
                      · simp only [huB, ↓reduceIte] at eChk'
                        simp only [huB, decide_true, Bool.true_and]
                        have ePk := @sb_packPair 24 11 12 0 18
                          (by decide) (by decide) (by decide) (by decide) (by decide) sY (by simp [sY, s2])
                        rw [hsY11, show sY 12 = u by simp [sY, s2], hsY_lo 0 (by decide),
                          List.append_nil] at ePk
                        let sP := sbUpd sY 0 (bmTuple2 y u)
                        have eSim := @sb_cleanSim p₀ ct₀ kt₀ 13 false (bmTuple2 y u) sP (sbUpd_self _ _ _)
                          (fun i h1i h10 => by
                            dsimp only [sP]
                            rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                            exact hsY_lo i h10)
                        dsimp only at eSim; rw [hxorF] at eSim
                        have hlen_le : (bmTuple2 y u).length + 2 ≤ 2 * (pkt.length + 2) := by
                          have := bmTuple2_length y u; simp at hp1_len; omega
                        have hSimBd : cleanSimConst p₀ ct₀ kt₀ * ((bmTuple2 y u).length + 2) ^ (kt₀ + 1) ≤
                            C_sim * (pkt.length + 2) ^ D := by
                          have hp := le_trans
                            (Nat.pow_le_pow_right (by omega : 1 ≤ (bmTuple2 y u).length + 2)
                              (show kt₀ + 1 ≤ D by dsimp only [D]; omega))
                            (by calc ((bmTuple2 y u).length + 2) ^ D ≤ (2 * (pkt.length + 2)) ^ D :=
                                  Nat.pow_le_pow_left hlen_le D
                                _ = 2 ^ D * (pkt.length + 2) ^ D := Nat.mul_pow _ _ _)
                          have h1 := Nat.mul_le_mul_left (cleanSimConst p₀ ct₀ kt₀) hp
                          rw [← Nat.mul_assoc] at h1
                          exact le_trans h1 (Nat.mul_le_mul_right _
                            (Nat.mul_le_mul_right _ (by omega)))
                        exact hWrap _ (sb_seq2_0 e2 (sb_ifPop_false hs2_11
                          (sb_seq2_1 eChk' (sb_seq1 ePk eSim)))) (by omega)
                      · simp only [huB, ↓reduceIte] at eChk'
                        simp only [huB, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        exact hWrap false (sb_seq2_0 e2 (sb_ifPop_false hs2_11
                          (sb_seq2_0 eChk' (sb_ret (0 : Fin 2) sY)))) (by omega)
                  | true =>
                      simp only [bmAmMergePacket, hu1, hu2]
                      have eChk := @sb_checkMonomialLen c₁ k₁ false 11 12 (by decide) (by decide) sY
                        (by simp [sY, s2]) (by simp [sY, s2, sB, sPop, s1, hst0 19 (by decide)])
                        (by simp [sY, s2, sB, sPop, s1, hst0 20 (by decide)])
                        (by simp [sY, s2, sB, sPop, s1, hst0 21 (by decide)])
                      dsimp only at eChk; simp only [Bool.false_eq_true, ↓reduceIte] at eChk
                      rw [hsY11, show sY 12 = u by simp [sY, s2]] at eChk
                      have hM1 := mono_step_poly_base c₁ k₁ (y.length + 1) pkt.length D
                        (by omega) (by dsimp only [D]; omega)
                      dsimp only at hM1
                      have eChk' := sb_weaken eChk (by dsimp only [C_m1]; omega : _ ≤
                        C_m1 * (pkt.length + 2) ^ D + 12 * y.length + 12 * u.length + 40)
                      by_cases huB : u.length ≤ c₁ * (y.length + 1) ^ k₁
                      · simp only [huB, ↓reduceIte] at eChk'
                        simp only [huB, decide_true, Bool.true_and]
                        set mr := c₂ * (y.length + 2) ^ k₂
                        set mr₀ := c₂ * (y.length + 1) ^ k₂
                        have hmr_P : mr ≤ c₂ * (pkt.length + 2) ^ D :=
                          Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) k₂)
                            (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
                        have hmr0_P : mr₀ ≤ c₂ * (pkt.length + 2) ^ D :=
                          Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) k₂)
                            (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
                        have hM2a := mono_step_poly_base c₂ k₂ (y.length + 2) pkt.length D
                          (by omega) (by dsimp only [D]; omega)
                        have hM2b := mono_step_poly_base c₂ k₂ (y.length + 1) pkt.length D
                          (by omega) (by dsimp only [D]; omega)
                        dsimp only at hM2a hM2b
                        have eMr := @sb_pushMonomial c₂ k₂ true 11 15 (by decide) (by decide) (by decide) sY
                          (by simp [sY, s2, sB, sPop, s1, hst0 15 (by decide)]) (by simp [sY, s2])
                          (by simp [sY, s2, sB, sPop, s1, hst0 19 (by decide)])
                          (by simp [sY, s2, sB, sPop, s1, hst0 20 (by decide)])
                          (by simp [sY, s2, sB, sPop, s1, hst0 21 (by decide)])
                        dsimp only at eMr; simp only [↓reduceIte] at eMr; rw [hsY11] at eMr
                        have eMr' := sb_weaken eMr (by dsimp only [C_m2]; omega : _ ≤
                          C_m2 * (pkt.length + 2) ^ D + 10 * y.length + 30)
                        let sM1 := sbUpd sY 15 (List.replicate mr true)
                        have eMr0 := @sb_pushMonomial c₂ k₂ false 11 16 (by decide) (by decide) (by decide) sM1
                          (by simp [sM1, sY, s2, sB, sPop, s1, hst0 16 (by decide)]) (by simp [sM1, sY, s2])
                          (by simp [sM1, sY, s2, sB, sPop, s1, hst0 19 (by decide)])
                          (by simp [sM1, sY, s2, sB, sPop, s1, hst0 20 (by decide)])
                          (by simp [sM1, sY, s2, sB, sPop, s1, hst0 21 (by decide)])
                        dsimp only at eMr0; simp only [Bool.false_eq_true, ↓reduceIte] at eMr0
                        rw [show sM1 11 = y by simp [sM1, sY]] at eMr0
                        have eMr0' := sb_weaken eMr0 (by dsimp only [C_m2]; omega : _ ≤
                          C_m2 * (pkt.length + 2) ^ D + 10 * y.length + 30)
                        let sM2 := sbUpd sM1 16 (List.replicate mr₀ true)
                        have eSub := @sb_dropByLen 24 15 16 (by decide) sM2
                        rw [show sM2 15 = List.replicate mr true by simp [sM2, sM1],
                          show sM2 16 = List.replicate mr₀ true from sbUpd_self _ _ _,
                          List.length_replicate, List.drop_replicate] at eSub
                        let sD1 := sbUpd (sbUpd sM2 15 (List.replicate (mr - mr₀) true)) 16 []
                        have eDrR := @sb_dropByLen 24 13 15 (by decide) sD1
                        rw [show sD1 13 = r by simp [sD1, sM2, sM1, sY, s2],
                          show sD1 15 = List.replicate (mr - mr₀) true by simp [sD1],
                          List.length_replicate] at eDrR
                        let sD2 := sbUpd (sbUpd sD1 13 (r.drop (mr - mr₀))) 15 []
                        have hsD2_14 : sD2 14 = [b] := by simp [sD2, sD1, sM2, sM1, sY, s2, sB]
                        let sPopB := sbUpd sD2 14 []
                        have ePushB' := sb_push (k := 24) 11 b sPopB
                        rw [show sPopB 11 = y by simp [sPopB, sD2, sD1, sM2, sM1, sY]] at ePushB'
                        let sBY := sbUpd sPopB 11 (b :: y)
                        have ePk1 := @sb_packPair 24 12 13 15 18
                          (by decide) (by decide) (by decide) (by decide) (by decide) sBY
                          (by simp [sBY, sPopB, sD2, sD1, sM2, sM1, sY, s2])
                        rw [show sBY 12 = u by simp [sBY, sPopB, sD2, sD1, sM2, sM1, sY, s2],
                          show sBY 13 = r.drop (mr - mr₀) by simp [sBY, sPopB, sD2],
                          show sBY 15 = [] by simp [sBY, sPopB, sD2], List.append_nil] at ePk1
                        let sP1 := sbUpd sBY 15 (pairProof u (r.drop (mr - mr₀)))
                        have ePk2 := @sb_packPair 24 11 15 0 18
                          (by decide) (by decide) (by decide) (by decide) (by decide) sP1
                          (by simp [sP1, sBY, sPopB, sD2, sD1, sM2, sM1, sY, s2])
                        have hsP1_lo : ∀ i : Fin 24, i.val ≤ 10 → sP1 i = [] := fun i hi => by
                          dsimp only [sP1, sBY, sPopB, sD2, sD1, sM2, sM1]
                          repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                          exact hsY_lo i hi
                        rw [show sP1 11 = b :: y by simp [sP1, sBY],
                          show sP1 15 = pairProof u (r.drop (mr - mr₀)) from sbUpd_self _ _ _,
                          hsP1_lo 0 (by decide), List.append_nil] at ePk2
                        let sub := bmTuple3 (b :: y) u (r.drop (mr - mr₀))
                        let sP2 := sbUpd sP1 0 sub
                        have eSim := @sb_cleanSim p₁ ct₁ kt₁ 13 false sub sP2 (sbUpd_self _ _ _)
                          (fun i h1i h10 => by
                            dsimp only [sP2]
                            rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                            exact hsP1_lo i h10)
                        dsimp only at eSim; rw [hxorF] at eSim
                        have hsub_le : sub.length + 2 ≤ 2 * (pkt.length + 2) := by
                          have htl : sub.length =
                              2 * (b :: y).length + (2 * u.length + (r.drop (mr - mr₀)).length + 1) + 1 :=
                            bmTuple3_length (b :: y) u (r.drop (mr - mr₀))
                          have hdr : (r.drop (mr - mr₀)).length ≤ r.length := by simp
                          simp at hp1_len htl; omega
                        have hSimBd : cleanSimConst p₁ ct₁ kt₁ * (sub.length + 2) ^ (kt₁ + 1) ≤
                            C_sim * (pkt.length + 2) ^ D := by
                          have hp := le_trans
                            (Nat.pow_le_pow_right (by omega : 1 ≤ sub.length + 2)
                              (show kt₁ + 1 ≤ D by dsimp only [D]; omega))
                            (by calc (sub.length + 2) ^ D ≤ (2 * (pkt.length + 2)) ^ D :=
                                  Nat.pow_le_pow_left hsub_le D
                                _ = 2 ^ D * (pkt.length + 2) ^ D := Nat.mul_pow _ _ _)
                          have h1 := Nat.mul_le_mul_left (cleanSimConst p₁ ct₁ kt₁) hp
                          rw [← Nat.mul_assoc] at h1
                          exact le_trans h1 (Nat.mul_le_mul_right _
                            (Nat.mul_le_mul_right _ (by omega)))
                        have hFinish := sb_seq1 ePushB' (sb_seq1 ePk1 (sb_seq1 ePk2 eSim))
                        have hdr_len : (r.drop (mr - mr₀)).length ≤ r.length := by simp
                        have hpair_len : (pairProof u (r.drop (mr - mr₀))).length =
                            2 * u.length + (r.drop (mr - mr₀)).length + 1 := by
                          simp [pairProof, SATCertificate.unary_length]; omega
                        have hsub_le_mr : mr - mr₀ ≤ mr := Nat.sub_le _ _
                        have h8e : 8 * c₂ * (pkt.length + 2) ^ D = 8 * (c₂ * (pkt.length + 2) ^ D) := by ring
                        have hby : (b :: y).length = y.length + 1 := rfl
                        have hbty : (b :: true :: y).length = y.length + 2 := rfl
                        cases b with
                        | false =>
                            exact hWrap _ (sb_seq2_0 e2 (sb_ifPop_true hs2_11
                              (sb_seq2_1 eChk' (sb_seq1 eMr' (sb_seq1 eMr0'
                                (sb_seq1 eSub (sb_seq1 eDrR (sb_ifPop_false hsD2_14 hFinish)))))))) (by omega)
                        | true =>
                            exact hWrap _ (sb_seq2_0 e2 (sb_ifPop_true hs2_11
                              (sb_seq2_1 eChk' (sb_seq1 eMr' (sb_seq1 eMr0'
                                (sb_seq1 eSub (sb_seq1 eDrR (sb_ifPop_true hsD2_14 hFinish)))))))) (by omega)
                      · simp only [huB, ↓reduceIte] at eChk'
                        simp only [huB, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        exact hWrap false (sb_seq2_0 e2 (sb_ifPop_true hs2_11
                          (sb_seq2_0 eChk' (sb_ret (0 : Fin 2) sY)))) (by omega)

private theorem bm_filter_wordsOfLen_drop_add (P : Word → Bool) (a : Nat) :
    ∀ b : Nat,
      ((wordsOfLen (b + a)).filter fun r => P (r.drop b)).length =
        2 ^ b * ((wordsOfLen a).filter P).length
  | 0 => by simp only [Nat.zero_add, List.drop_zero, Nat.pow_zero, Nat.one_mul]
  | b + 1 => by
      rw [Nat.add_right_comm b 1 a, wordsOfLen, List.filter_append,
        List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
      simp only [Function.comp_def, List.drop_succ_cons]
      rw [bm_filter_wordsOfLen_drop_add P a b, ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_succ']

private theorem bm_am_filter_false_le {mr m : Nat} {P : Word → Bool} (hP : ∀ r, P r = false) :
    3 * ((wordsOfLen mr).filter P).length ≤ m := by
  rw [List.filter_eq_nil_iff.mpr fun r _ hr => Bool.noConfusion (hr.symm.trans (hP r))]
  exact Nat.zero_le _

/-- **Unconditional `LEM`-Free Clocked `InBM_MA_Advice1` Lift:**
Merging any genuine clocked `InBM_NP` language `L₀` with any `ClockedAMSelfCheckSpec`-certified
language `L₁` places `ObliviousSymmetricKannan.amKannanMerge L₀ L₁` directly into genuine
uniform clocked `InBM_MA_Advice1`. -/
theorem bm_amSelfCheck_lifts_to_InBM_MA_Advice1 {L₀ L₁ : Word → Bool}
    (h₀ : InBM_NP L₀)
    {Check : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat}
    (h₁ : ClockedAMSelfCheckSpec L₁ Check a c₁ k₁ c₂ k₂) :
    InBM_MA_Advice1 (ObliviousSymmetricKannan.amKannanMerge L₀ L₁) := by
  rcases h₀ with ⟨p₀, c₀, k₀, ct₀, kt₀, hp₀⟩
  obtain ⟨p₁, ct₁, kt₁, hp₁⟩ := h₁.check_inBM_P
  obtain ⟨pM, ctM, ktM, hM⟩ := bmAmMergePacket_inBM_P p₀ c₀ k₀ ct₀ kt₀ p₁ c₁ k₁ c₂ k₂ ct₁ kt₁
  refine ⟨pM, a, max c₀ c₁, max k₀ k₁, c₂, k₂, ctM, ktM, fun x => ?_⟩
  cases x with
  | nil =>
      refine ⟨fun h => False.elim (Bool.noConfusion h), fun _ _ _ => bm_am_filter_false_le fun r => ?_⟩
      dsimp only; rw [hM]
      simp [bmAmMergePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
  | cons tag y =>
      have hy_le : y.length + 1 ≤ (tag :: y).length + 1 := Nat.le_succ _
      have hy1 : 1 ≤ y.length + 1 := Nat.succ_pos _
      cases tag with
      | false =>
          dsimp only [ObliviousSymmetricKannan.amKannanMerge]
          refine ⟨fun hLy => ?_, fun hLy u _ => ?_⟩
          · obtain ⟨w, hw, htrue⟩ := (hp₀ y).mp hLy
            refine ⟨w, bmPolyBound_lift hw (Nat.le_max_left _ _) (Nat.le_max_left _ _) hy1 hy_le, ?_⟩
            have hfilt : (wordsOfLen (c₂ * ((false :: y).length + 1) ^ k₂)).filter
                (fun r =>
                  let pkt := bmTuple3 (a (false :: y).length :: false :: y) w r
                  bmEvaluate pM pkt (ctM * (pkt.length + 2) ^ ktM) == some true) = wordsOfLen _ :=
              List.filter_eq_self.mpr fun r _ => by
                dsimp only; rw [hM]
                simp only [bmAmMergePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
                  hw, decide_true, htrue, beq_self_eq_true, Bool.and_self]
            rw [hfilt, wordsOfLen_length]
            exact Nat.mul_le_mul_right _ (Nat.le_succ 2)
          · refine bm_am_filter_false_le fun r => ?_
            rw [hM]
            simp only [bmAmMergePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof]
            by_cases hu0 : u.length ≤ c₀ * (y.length + 1) ^ k₀
            · cases hv : bmEvaluate p₀ (bmTuple2 y u) (ct₀ * ((bmTuple2 y u).length + 2) ^ kt₀) == some true with
              | false => simp
              | true =>
                  have hev : bmEvaluate p₀ (bmTuple2 y u) (ct₀ * ((bmTuple2 y u).length + 2) ^ kt₀) = some true := by
                    simpa using hv
                  exact False.elim (Bool.noConfusion (hLy.symm.trans ((hp₀ y).mpr ⟨u, hu0, hev⟩)))
            · simp [hu0]
      | true =>
          dsimp only [ObliviousSymmetricKannan.amKannanMerge]
          let mr₀ := c₂ * (y.length + 1) ^ k₂
          let mr := c₂ * ((true :: y).length + 1) ^ k₂
          have hmr_eq_y2 : mr = c₂ * (y.length + 2) ^ k₂ := by simp [mr]
          have hmr_le : mr₀ ≤ mr := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hy_le k₂)
          let d := mr - mr₀
          have hmr_eq : d + mr₀ = mr := Nat.sub_add_cancel hmr_le
          have h2pow : 2 ^ mr = 2 ^ d * 2 ^ mr₀ := by rw [← hmr_eq, Nat.pow_add]
          have hEvalT : ∀ u r,
              (let pkt := bmTuple3 (a (true :: y).length :: true :: y) u r
               bmEvaluate pM pkt (ctM * (pkt.length + 2) ^ ktM) == some true) =
                (decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) &&
                  Check (a (y.length + 1)) y u (r.drop d)) := fun u r => by
            dsimp only; rw [hM]
            simp only [bmAmMergePacket, bmTuple3, OptimalProofSystems.unpackPairProof_pairProof,
              List.length_cons]
            rw [hp₁]
            have hchk : amCheckPacket Check
                (pairProof (a (y.length + 1) :: y)
                  (pairProof u (r.drop (c₂ * (y.length + 2) ^ k₂ - c₂ * (y.length + 1) ^ k₂)))) =
                Check (a (y.length + 1)) y u (r.drop d) := by
              simp [amCheckPacket, OptimalProofSystems.unpackPairProof_pairProof, d, mr, mr₀]
            rw [hchk]
            cases Check (a (y.length + 1)) y u (r.drop d) <;> cases decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) <;> rfl
          refine ⟨fun hLy => ?_, fun hLy u _ => ?_⟩
          · obtain ⟨w, hw, hhits⟩ := (h₁.amSpec y).1 hLy
            refine ⟨w, bmPolyBound_lift hw (Nat.le_max_right _ _) (Nat.le_max_right _ _) hy1 hy_le, ?_⟩
            have hfilt : ((wordsOfLen mr).filter fun r =>
                let pkt := bmTuple3 (a (true :: y).length :: true :: y) w r
                bmEvaluate pM pkt (ctM * (pkt.length + 2) ^ ktM) == some true).length =
                2 ^ d * ((wordsOfLen mr₀).filter fun r => Check (a (y.length + 1)) y w r).length := by
              have hcongr : (wordsOfLen mr).filter (fun r =>
                  let pkt := bmTuple3 (a (true :: y).length :: true :: y) w r
                  bmEvaluate pM pkt (ctM * (pkt.length + 2) ^ ktM) == some true) =
                  (wordsOfLen (d + mr₀)).filter (fun r => Check (a (y.length + 1)) y w (r.drop d)) := by
                rw [hmr_eq]
                refine List.filter_congr fun r _ => ?_
                rw [hEvalT w r, decide_eq_true hw, Bool.true_and]
              rw [hcongr]
              exact bm_filter_wordsOfLen_drop_add _ mr₀ d
            change 2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter _).length
            rw [h2pow, hfilt, Nat.mul_left_comm 2 (2 ^ d), Nat.mul_left_comm 3 (2 ^ d)]
            exact Nat.mul_le_mul_left (2 ^ d) hhits
          · by_cases hu1 : u.length ≤ c₁ * (y.length + 1) ^ k₁
            · have hhits := (h₁.amSpec y).2 hLy u hu1
              have hfilt : ((wordsOfLen mr).filter fun r =>
                  let pkt := bmTuple3 (a (true :: y).length :: true :: y) u r
                  bmEvaluate pM pkt (ctM * (pkt.length + 2) ^ ktM) == some true).length =
                  2 ^ d * ((wordsOfLen mr₀).filter fun r => Check (a (y.length + 1)) y u r).length := by
                have hcongr : (wordsOfLen mr).filter (fun r =>
                    let pkt := bmTuple3 (a (true :: y).length :: true :: y) u r
                    bmEvaluate pM pkt (ctM * (pkt.length + 2) ^ ktM) == some true) =
                    (wordsOfLen (d + mr₀)).filter (fun r => Check (a (y.length + 1)) y u (r.drop d)) := by
                  rw [hmr_eq]
                  refine List.filter_congr fun r _ => ?_
                  rw [hEvalT u r, decide_eq_true hu1, Bool.true_and]
                rw [hcongr]
                exact bm_filter_wordsOfLen_drop_add _ mr₀ d
              change 3 * ((wordsOfLen mr).filter _).length ≤ 2 ^ mr
              rw [h2pow, hfilt, Nat.mul_left_comm 3 (2 ^ d)]
              exact Nat.mul_le_mul_left (2 ^ d) hhits
            · exact bm_am_filter_false_le fun r => by
                rw [hEvalT u r, decide_eq_false hu1, Bool.false_and]

/-- **Unassumed Clocked `MA / 1` Lower Bound from `SAT ∉ P/poly` (`LEM`-free constructive):**
Without any QBF or Shamir referee assumption, if `SATCertificate.satWord ∉ P/poly`, then for
every `k : Nat`, there exists a language in genuine clocked `InBM_MA_Advice1` escaping fixed
polynomial circuit size `InFixedPolySize _ k`. -/
theorem inBM_ma_advice1_of_sat_hard (hHard : ¬ InPPoly SATCertificate.satWord) (k : Nat) :
    ∃ L : Word → Bool, InBM_MA_Advice1 L ∧ ¬ SanthanamMA1LowerBound.InFixedPolySize L k := by
  let Check0 : Bool → Word → Word → Word → Bool := fun _ _ _ _ => false
  have hCheck0_inP : InBM_P (amCheckPacket Check0) := by
    have hEq : amCheckPacket Check0 = fun _ => false := by
      funext pkt; unfold amCheckPacket
      cases h1 : unpackPairProof pkt with
      | none => rfl
      | some p =>
          rcases p with ⟨byw, ur⟩
          cases byw with
          | nil => rfl
          | cons b y =>
              cases h2 : unpackPairProof ur with
              | none => simp [h2]
              | some _ => simp [h2, Check0]
    rw [hEq]
    refine sb_poly (by omega : 0 < 1) (sbRet 0) (fun _ => false) 2 0 fun pkt =>
      ⟨_, sb_weaken (sb_ret (0 : Fin 2) _) (by simp)⟩
  have hSpec0 : ClockedAMSelfCheckSpec (fun _ => false) Check0 (fun _ => false) 0 0 0 0 :=
    ⟨fun _ => ⟨fun h => False.elim (Bool.noConfusion h),
      fun _ _ _ => bm_am_filter_false_le fun _ => rfl⟩, hCheck0_inP⟩
  refine ⟨ObliviousSymmetricKannan.amKannanMerge SATCertificate.satWord (fun _ => false),
    bm_amSelfCheck_lifts_to_InBM_MA_Advice1 satWord_inBM_NP hSpec0, ?_⟩
  rintro ⟨c, hc⟩
  refine hHard ⟨c * 2 ^ k, k, fun n => ?_⟩
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hc (n + 1)
  let C₁ := ObliviousSymmetricKannan.hardwireHead false C
  have hC₁_len : (OracleCircuit.encode C₁).length ≤ (c * 2 ^ k) * (n + 1) ^ k := by
    have hn2 : n + 1 + 1 ≤ 2 * (n + 1) := by omega
    calc (OracleCircuit.encode C₁).length ≤ (OracleCircuit.encode C).length :=
          ObliviousSymmetricKannan.encode_hardwireHead_length_le false C
      _ ≤ c * (n + 1 + 1) ^ k := hClen
      _ ≤ c * (2 * (n + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn2 k)
      _ = (c * 2 ^ k) * (n + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
  refine ⟨C₁, hC₁_len, ObliviousSymmetricKannan.hardwireHead_wellFormed hCwf,
    by simp only [C₁, ObliviousSymmetricKannan.hardwireHead, hCvc, Nat.add_sub_cancel], fun y hy => ?_⟩
  rw [ObliviousSymmetricKannan.evalPure_hardwireHead false C y,
    hCev (false :: y) (by simp only [List.length_cons, hy])]
  rfl

/-! ### Santhanam `MA / 1` Switch-Verifier Compilation and Lower Bound -/

/-- Canonical packet encoding `(q, u, r₀)` for `SanthanamMA1LowerBound.shamirSelfCheck`:
parses `u` as a well-formed circuit `C` and evaluates `shamirSelfCheck q C r₀`. -/
def shamirSelfCheckPacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (q, ur) =>
      match unpackPairProof ur with
      | none => false
      | some (u, r₀) =>
          match OracleCircuit.parse u with
          | none => false
          | some C => SanthanamMA1LowerBound.shamirSelfCheck q C r₀

/-- Canonical packet encoding `(y, u, r)` for the Easy-PSPACE branch of
`SanthanamMA1LowerBound.santhanamSwitchVerifier k`. -/
def kannanQBFShamirPacket (k : Nat) (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (y, ur) =>
      match unpackPairProof ur with
      | none => false
      | some (u, r) => SanthanamMA1LowerBound.santhanamSwitchVerifier k true y u r

/-- Uniform clocked `BinaryMachine` referee assumptions grounding Santhanam's `GF(2^q)` Shamir
self-checker and Easy-PSPACE `kannanQBF` evaluator in genuine `InBM_P`. -/
structure ClockedShamirQBFReferee (k : Nat) : Prop where
  -- Uniform clocked `BinaryMachine` decidability of `shamirSelfCheckPacket`.
  shamirCheck_inBM_P : InBM_P shamirSelfCheckPacket
  -- Uniform clocked `BinaryMachine` decidability of `kannanQBFShamirPacket k`.
  kannanQBFCheck_inBM_P : InBM_P (kannanQBFShamirPacket k)

private def sbSanthanamHardCheck (C_coin E_coin : Nat)
    (p_ep : Program) (c_ep k_ep : Nat) (p_sh : Program) (c_sh k_sh : Nat) : StackBlock 24 2 :=
  let phase2 : StackBlock 24 2 :=
    sbSeq1 (sbPushMonomial C_coin E_coin false 11 15)
      (sbSeq1 (sbPushMonomial 20 3 false 14 16)
        (sbSeq1 (sbDropByLen 24 15 16)
          (sbSeq1 (sbDropByLen 24 13 15)
            (sbSeq1 (sbPackPair 24 12 13 15 18)
              (sbSeq1 (sbPackPair 24 14 15 0 18) (sbCleanSim p_sh c_sh k_sh 13 false))))))
  let body : StackBlock 24 2 :=
    sbSeq1 (sbSanthanamUnpadLen 11)
      (sbSeq1 (sbTakePrefix 24 11 18 14 19)
        (sbSeq1 (sbPackPair 24 12 14 0 18)
          (sbSeq2 (sbCleanSim p_ep c_ep k_ep 13 false) (sbRet 0) phase2)))
  sbSeq2 (sbUnpackPair 24 0 11 18 23)
    (sbSeq2 (sbUnpackPair 24 18 12 13 23)
      (sbIfPop 11 (sbRet 0) body (sbRet 0))
      (sbRet 0))
    (sbRet 0)

private def bmHardCheckParam (C_coin E_coin : Nat) (b : Bool) (y u r : Word) : Bool :=
  if !b then
    match OracleCircuit.parse u with
    | none => false
    | some C =>
        let mr := C_coin * (y.length + 1) ^ E_coin
        let q := y.take (SanthanamMA1LowerBound.santhanamUnpadLen y.length)
        let mr₀ := 20 * (q.length + 1) ^ 3
        ConstructiveKarpLipton.evalPure C q &&
          SanthanamMA1LowerBound.shamirSelfCheck q C (r.drop (mr - mr₀))
  else false

/-- **Clocked Hard-PSPACE Arthur Checker Compilation (`LEM`-free constructive):**
From `InBM_P shamirSelfCheckPacket` alone, compiles the entire Hard-PSPACE Arthur checker
`SanthanamMA1LowerBound.santhanamHardCheck k` — advice guard, binary-length unpadding
(`sbSanthanamUnpadLen`), prefix extraction (`sbTakePrefix`), circuit evaluation
(`evalPure_inBM_P`), coin-length subtraction (`sbPushMonomial` + `sbDropByLen`), and Shamir
referee invocation — into a single uniform clocked `BinaryMachine` in `InBM_P`. -/
theorem bm_santhanamHardCheck_inBM_P (k : Nat) (hSh : InBM_P shamirSelfCheckPacket) :
    InBM_P (amCheckPacket (SanthanamMA1LowerBound.santhanamHardCheck k)) := by
  suffices hCore : ∀ C_coin E_coin : Nat, InBM_P (amCheckPacket (bmHardCheckParam C_coin E_coin)) by
    exact hCore SanthanamMA1LowerBound.santhanamCoinConst (SanthanamMA1LowerBound.santhanamCoinExp k)
  intro C_coin E_coin
  obtain ⟨p_ep, c_ep, k_ep, hp_ep⟩ := evalPure_inBM_P
  obtain ⟨p_sh, c_sh, k_sh, hp_sh⟩ := hSh
  let D := max (max 4 (E_coin + 1)) (max (k_ep + 1) (k_sh + 1))
  let C_mc := 30 * (E_coin + 1) + 18 * C_coin + 20
  let C_m0 := 30 * 4 + 18 * 20 + 20
  let C_sim := (cleanSimConst p_ep c_ep k_ep + cleanSimConst p_sh c_sh k_sh) * 2 ^ D
  let C_tot := C_mc + C_m0 + 4 * C_coin + 2 * C_sim + 500
  refine sb_poly (by omega : 0 < 24)
    (sbSanthanamHardCheck C_coin E_coin p_ep c_ep k_ep p_sh c_sh k_sh)
    (amCheckPacket (bmHardCheckParam C_coin E_coin)) C_tot D fun pkt => ?_
  let st0 : SBState 24 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 24, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ D := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (show 1 ≤ D by dsimp only [D]; omega)
    rwa [Nat.pow_one] at this
  have hpow2 : (pkt.length + 2) ^ 2 ≤ (pkt.length + 2) ^ D :=
    Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (by dsimp only [D]; omega)
  have hC500 : 500 * (pkt.length + 2) ^ D ≤ C_tot * (pkt.length + 2) ^ D :=
    Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
  have hCsplit : C_tot * (pkt.length + 2) ^ D =
      C_mc * (pkt.length + 2) ^ D + C_m0 * (pkt.length + 2) ^ D +
      4 * C_coin * (pkt.length + 2) ^ D + 2 * (C_sim * (pkt.length + 2) ^ D) +
      500 * (pkt.length + 2) ^ D := by dsimp only [C_tot]; ring
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [amCheckPacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨byw, ur⟩
      have hp1_eq : pkt = pairProof byw ur := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * byw.length + ur.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 24 0 11 18 23
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        byw ur st0 hp1_eq (hst0 11 (by decide)) (hst0 18 (by decide)) (hst0 23 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 byw) 18 ur
      cases hu2 : unpackPairProof ur with
      | none =>
          have hRes0 : amCheckPacket (bmHardCheckParam C_coin E_coin) pkt = false := by
            simp only [amCheckPacket, hu1, hu2]; cases byw <;> rfl
          rw [hRes0]; simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, e2, _⟩ := @sb_unpackPair_none 24 18 12 13 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ur s1 (sbUpd_self _ _ _) (by simp [s1, hst0 12 (by decide)])
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 23 (by decide)]) hu2
          exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (0 : Fin 2) s2))) (by omega)⟩
      | some p2 =>
          rcases p2 with ⟨u, r⟩
          have hp2_eq : ur = pairProof u r := unpackPairProof_sound hu2
          have hp2_len : ur.length = 2 * u.length + r.length + 1 := by
            rw [hp2_eq]; simp [pairProof, SATCertificate.unary_length]; omega
          have e2 := @sb_unpackPair_some 24 18 12 13 23
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            u r s1 (by simp [s1, hp2_eq]) (by simp [s1, hst0 12 (by decide)])
            (by simp [s1, hst0 13 (by decide)]) (by simp [s1, hst0 23 (by decide)])
          rw [← hp2_eq] at e2
          let s2 := sbUpd (sbUpd (sbUpd s1 18 []) 12 u) 13 r
          cases byw with
          | nil =>
              simp only [amCheckPacket, hu1, Bool.false_eq_true, ↓reduceIte]
              exact ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2
                (sb_ifPop_empty (by simp [s1]) (sb_ret (0 : Fin 2) s2)))) (by omega)⟩
          | cons b y =>
              have hs2_11 : s2 11 = b :: y := by simp [s2, s1]
              cases b with
              | true =>
                  simp only [amCheckPacket, hu1, hu2, bmHardCheckParam,
                    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨sbUpd s2 11 y, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2
                    (sb_ifPop_true hs2_11 (sb_ret (0 : Fin 2) _)))) (by omega)⟩
              | false =>
                  let sY := sbUpd s2 11 y
                  have hsY11 : sY 11 = y := sbUpd_self _ _ _
                  have hsY_lo : ∀ i : Fin 24, i.val ≤ 10 → sY i = [] := fun i hi => by
                    dsimp only [sY, s2, s1]; by_cases h0i : i = 0
                    · subst h0i; simp [sbUpd]
                    · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                      exact hst0 i (fun h => h0i (Fin.ext h))
                  have hylen : y.length ≤ pkt.length := by simp at hp1_len; omega
                  have hxorF : ∀ z : Bool, xor z false = z := fun z => by cases z <;> rfl
                  have eUnp := @sb_santhanamUnpadLen 11 (by decide) sY (by simp [sY, s2])
                    (by simp [sY, s2, s1, hst0 19 (by decide)]) (by simp [sY, s2, s1, hst0 20 (by decide)])
                    (by simp [sY, s2, s1, hst0 21 (by decide)]) (by simp [sY, s2, s1, hst0 22 (by decide)])
                  rw [hsY11] at eUnp
                  set mUnp := SanthanamMA1LowerBound.santhanamUnpadLen y.length
                  have hmUnp_le : mUnp ≤ y.length := SanthanamMA1LowerBound.santhanamUnpadLen_le y.length
                  let sU := sbUpd sY 18 (List.replicate mUnp true)
                  have eTk := @sb_takePrefix 24 11 18 14 19
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sU
                    (by simp [sU, sY, s2, s1, hst0 14 (by decide)])
                    (by simp [sU, sY, s2, s1, hst0 19 (by decide)])
                  rw [show sU 11 = y by simp [sU, sY],
                    show sU 18 = List.replicate mUnp true from sbUpd_self _ _ _,
                    List.length_replicate] at eTk
                  set q := y.take mUnp
                  have hq_le : q.length ≤ y.length := by simp [q]
                  let sQ := sbUpd (sbUpd (sbUpd sU 18 []) 14 q) 19 []
                  have ePk1 := @sb_packPair 24 12 14 0 18
                    (by decide) (by decide) (by decide) (by decide) (by decide) sQ (by simp [sQ])
                  have hsQ_lo : ∀ i : Fin 24, i.val ≤ 10 → sQ i = [] := fun i hi => by
                    dsimp only [sQ, sU]
                    repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                    exact hsY_lo i hi
                  rw [show sQ 12 = u by simp [sQ, sU, sY, s2], show sQ 14 = q by simp [sQ],
                    hsQ_lo 0 (by decide), List.append_nil] at ePk1
                  let sP1 := sbUpd sQ 0 (bmTuple2 u q)
                  have eSim1 := @sb_cleanSim p_ep c_ep k_ep 13 false (bmTuple2 u q) sP1 (sbUpd_self _ _ _)
                    (fun i h1i h10 => by
                      dsimp only [sP1]
                      rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                      exact hsQ_lo i h10)
                  dsimp only at eSim1; rw [hp_ep, hxorF] at eSim1
                  have hEpEq : (some (evalPurePacket (bmTuple2 u q)) == some true) =
                      evalPurePacket (bmTuple2 u q) := by cases evalPurePacket (bmTuple2 u q) <;> rfl
                  rw [hEpEq] at eSim1
                  have hSim1Bd : cleanSimConst p_ep c_ep k_ep * ((bmTuple2 u q).length + 2) ^ (k_ep + 1) ≤
                      C_sim * (pkt.length + 2) ^ D := by
                    have hl : (bmTuple2 u q).length + 2 ≤ 2 * (pkt.length + 2) := by
                      have := bmTuple2_length u q; omega
                    have hp := le_trans
                      (Nat.pow_le_pow_right (by omega : 1 ≤ (bmTuple2 u q).length + 2)
                        (show k_ep + 1 ≤ D by dsimp only [D]; omega))
                      (by calc ((bmTuple2 u q).length + 2) ^ D ≤ (2 * (pkt.length + 2)) ^ D :=
                            Nat.pow_le_pow_left hl D
                          _ = 2 ^ D * (pkt.length + 2) ^ D := Nat.mul_pow _ _ _)
                    have h1 := Nat.mul_le_mul_left (cleanSimConst p_ep c_ep k_ep) hp
                    rw [← Nat.mul_assoc] at h1
                    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                  have hUnpBd : 50 * (y.length + 1) ^ 2 + 50 ≤ 50 * (pkt.length + 2) ^ D + 50 := by
                    have := Nat.pow_le_pow_left (by omega : y.length + 1 ≤ pkt.length + 2) 2
                    omega
                  let sA := fun i : Fin 24 => if i.val ≤ 10 then [] else sP1 i
                  cases hpu : OracleCircuit.parse u with
                  | none =>
                      have hEvF : evalPurePacket (bmTuple2 u q) = false := by
                        simp [evalPurePacket, bmTuple2, OptimalProofSystems.unpackPairProof_pairProof, hpu]
                      have hTgtF : amCheckPacket (bmHardCheckParam C_coin E_coin) pkt = false := by
                        simp [amCheckPacket, hu1, hu2, bmHardCheckParam, hpu]
                      rw [hTgtF]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hEvF] at eSim1; simp only [Bool.false_eq_true, ↓reduceIte] at eSim1
                      exact ⟨sA, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_ifPop_false hs2_11
                        (sb_seq1 eUnp (sb_seq1 eTk (sb_seq1 ePk1 (sb_seq2_0 eSim1 (sb_ret (0 : Fin 2) sA))))))))
                        (by omega)⟩
                  | some C =>
                      have hEvC : evalPurePacket (bmTuple2 u q) = ConstructiveKarpLipton.evalPure C q := by
                        simp [evalPurePacket, bmTuple2, OptimalProofSystems.unpackPairProof_pairProof, hpu]
                      rw [hEvC] at eSim1
                      cases hEvB : ConstructiveKarpLipton.evalPure C q with
                      | false =>
                          have hTgtF : amCheckPacket (bmHardCheckParam C_coin E_coin) pkt = false := by
                            simp [amCheckPacket, hu1, hu2, bmHardCheckParam, hpu, q, mUnp, hEvB]
                          rw [hTgtF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hEvB] at eSim1; simp only [Bool.false_eq_true, ↓reduceIte] at eSim1
                          exact ⟨sA, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_ifPop_false hs2_11
                            (sb_seq1 eUnp (sb_seq1 eTk (sb_seq1 ePk1 (sb_seq2_0 eSim1 (sb_ret (0 : Fin 2) sA))))))))
                            (by omega)⟩
                      | true =>
                          rw [hEvB] at eSim1; simp only [↓reduceIte] at eSim1
                          set mr := C_coin * (y.length + 1) ^ E_coin
                          set mr₀ := 20 * (q.length + 1) ^ 3
                          have hmr_P : mr ≤ C_coin * (pkt.length + 2) ^ D :=
                            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) E_coin)
                              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
                          have hmr0_P : mr₀ ≤ 20 * (pkt.length + 2) ^ D :=
                            Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) 3)
                              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
                          have hMc := mono_step_poly_base C_coin E_coin (y.length + 1) pkt.length D
                            (by omega) (by dsimp only [D]; omega)
                          have hM0 := mono_step_poly_base 20 3 (q.length + 1) pkt.length D
                            (by omega) (by dsimp only [D]; omega)
                          dsimp only at hMc hM0
                          have eMr := @sb_pushMonomial C_coin E_coin false 11 15
                            (by decide) (by decide) (by decide) sA
                            (by simp [sA, sP1, sQ, sU, sY, s2, s1, hst0 15 (by decide)])
                            (by simp [sA, sP1, sQ]) (by simp [sA, sP1, sQ])
                            (by simp [sA, sP1, sQ, sU, sY, s2, s1, hst0 20 (by decide)])
                            (by simp [sA, sP1, sQ, sU, sY, s2, s1, hst0 21 (by decide)])
                          dsimp only at eMr; simp only [Bool.false_eq_true, ↓reduceIte] at eMr
                          rw [show sA 11 = y by simp [sA, sP1, sQ, sU, sY]] at eMr
                          have eMr' := sb_weaken eMr (by dsimp only [C_mc]; omega : _ ≤
                            C_mc * (pkt.length + 2) ^ D + 10 * y.length + 30)
                          let sM1 := sbUpd sA 15 (List.replicate mr true)
                          have eMr0 := @sb_pushMonomial 20 3 false 14 16
                            (by decide) (by decide) (by decide) sM1
                            (by simp [sM1, sA, sP1, sQ, sU, sY, s2, s1, hst0 16 (by decide)])
                            (by simp [sM1, sA, sP1, sQ]) (by simp [sM1, sA, sP1, sQ])
                            (by simp [sM1, sA, sP1, sQ, sU, sY, s2, s1, hst0 20 (by decide)])
                            (by simp [sM1, sA, sP1, sQ, sU, sY, s2, s1, hst0 21 (by decide)])
                          dsimp only at eMr0; simp only [Bool.false_eq_true, ↓reduceIte] at eMr0
                          rw [show sM1 14 = q by simp [sM1, sA, sP1, sQ]] at eMr0
                          have eMr0' := sb_weaken eMr0 (by dsimp only [C_m0]; omega : _ ≤
                            C_m0 * (pkt.length + 2) ^ D + 10 * q.length + 30)
                          let sM2 := sbUpd sM1 16 (List.replicate mr₀ true)
                          have eSub := @sb_dropByLen 24 15 16 (by decide) sM2
                          rw [show sM2 15 = List.replicate mr true by simp [sM2, sM1],
                            show sM2 16 = List.replicate mr₀ true from sbUpd_self _ _ _,
                            List.length_replicate, List.drop_replicate] at eSub
                          let sD1 := sbUpd (sbUpd sM2 15 (List.replicate (mr - mr₀) true)) 16 []
                          have eDrR := @sb_dropByLen 24 13 15 (by decide) sD1
                          rw [show sD1 13 = r by simp [sD1, sM2, sM1, sA, sP1, sQ, sU, sY, s2],
                            show sD1 15 = List.replicate (mr - mr₀) true by simp [sD1],
                            List.length_replicate] at eDrR
                          let sD2 := sbUpd (sbUpd sD1 13 (r.drop (mr - mr₀))) 15 []
                          have ePk2 := @sb_packPair 24 12 13 15 18
                            (by decide) (by decide) (by decide) (by decide) (by decide) sD2
                            (by simp [sD2, sD1, sM2, sM1, sA, sP1, sQ])
                          rw [show sD2 12 = u by simp [sD2, sD1, sM2, sM1, sA, sP1, sQ, sU, sY, s2],
                            show sD2 13 = r.drop (mr - mr₀) by simp [sD2],
                            show sD2 15 = [] by simp [sD2], List.append_nil] at ePk2
                          let sP2 := sbUpd sD2 15 (pairProof u (r.drop (mr - mr₀)))
                          have ePk3 := @sb_packPair 24 14 15 0 18
                            (by decide) (by decide) (by decide) (by decide) (by decide) sP2
                            (by simp [sP2, sD2, sD1, sM2, sM1, sA, sP1, sQ])
                          have hsP2_lo : ∀ i : Fin 24, i.val ≤ 10 → sP2 i = [] := fun i hi => by
                            dsimp only [sP2, sD2, sD1, sM2, sM1]
                            repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                            simp [sA, hi]
                          rw [show sP2 14 = q by simp [sP2, sD2, sD1, sM2, sM1, sA, sP1, sQ],
                            show sP2 15 = pairProof u (r.drop (mr - mr₀)) from sbUpd_self _ _ _,
                            hsP2_lo 0 (by decide), List.append_nil] at ePk3
                          let sub := bmTuple3 q u (r.drop (mr - mr₀))
                          let sP3 := sbUpd sP2 0 sub
                          have eSim2 := @sb_cleanSim p_sh c_sh k_sh 13 false sub sP3 (sbUpd_self _ _ _)
                            (fun i h1i h10 => by
                              dsimp only [sP3]
                              rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                              exact hsP2_lo i h10)
                          dsimp only at eSim2; rw [hp_sh, hxorF] at eSim2
                          have hShEq : (some (shamirSelfCheckPacket sub) == some true) =
                              amCheckPacket (bmHardCheckParam C_coin E_coin) pkt := by
                            simp only [amCheckPacket, hu1, hu2, bmHardCheckParam, Bool.not_false, ↓reduceIte,
                              hpu, shamirSelfCheckPacket, sub, bmTuple3,
                              OptimalProofSystems.unpackPairProof_pairProof]
                            change (some (SanthanamMA1LowerBound.shamirSelfCheck q C (r.drop (mr - mr₀))) ==
                              some true) = (ConstructiveKarpLipton.evalPure C q &&
                              SanthanamMA1LowerBound.shamirSelfCheck q C (r.drop (mr - mr₀)))
                            rw [hEvB, Bool.true_and]
                            cases SanthanamMA1LowerBound.shamirSelfCheck q C (r.drop (mr - mr₀)) <;> rfl
                          rw [hShEq] at eSim2
                          have hSim2Bd : cleanSimConst p_sh c_sh k_sh * (sub.length + 2) ^ (k_sh + 1) ≤
                              C_sim * (pkt.length + 2) ^ D := by
                            have hl : sub.length + 2 ≤ 2 * (pkt.length + 2) := by
                              have htl : sub.length =
                                  2 * q.length + (2 * u.length + (r.drop (mr - mr₀)).length + 1) + 1 :=
                                bmTuple3_length q u (r.drop (mr - mr₀))
                              have hdr : (r.drop (mr - mr₀)).length ≤ r.length := by simp
                              simp at hp1_len; omega
                            have hp := le_trans
                              (Nat.pow_le_pow_right (by omega : 1 ≤ sub.length + 2)
                                (show k_sh + 1 ≤ D by dsimp only [D]; omega))
                              (by calc (sub.length + 2) ^ D ≤ (2 * (pkt.length + 2)) ^ D :=
                                    Nat.pow_le_pow_left hl D
                                  _ = 2 ^ D * (pkt.length + 2) ^ D := Nat.mul_pow _ _ _)
                            have h1 := Nat.mul_le_mul_left (cleanSimConst p_sh c_sh k_sh) hp
                            rw [← Nat.mul_assoc] at h1
                            exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
                          have hdr_le : (r.drop (mr - mr₀)).length ≤ r.length := by simp
                          have hpr_len : (pairProof u (r.drop (mr - mr₀))).length =
                              2 * u.length + (r.drop (mr - mr₀)).length + 1 := by
                            simp [pairProof, SATCertificate.unary_length]; omega
                          have hsub_le_mr : mr - mr₀ ≤ mr := Nat.sub_le _ _
                          have h4c : 4 * C_coin * (pkt.length + 2) ^ D =
                              4 * (C_coin * (pkt.length + 2) ^ D) := by ring
                          have eP2 := sb_weaken
                            (sb_seq1 eMr' (sb_seq1 eMr0' (sb_seq1 eSub (sb_seq1 eDrR
                              (sb_seq1 ePk2 (sb_seq1 ePk3 eSim2))))))
                            (by omega : _ ≤
                              C_mc * (pkt.length + 2) ^ D + C_m0 * (pkt.length + 2) ^ D +
                              4 * C_coin * (pkt.length + 2) ^ D + C_sim * (pkt.length + 2) ^ D +
                              250 * (pkt.length + 2) ^ D)
                          have eP1 := sb_seq1 eUnp (sb_seq1 eTk (sb_seq1 ePk1
                            (sb_seq2_1 (B₀ := sbRet 0) eSim1 eP2)))
                          exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_ifPop_false hs2_11 eP1)))
                            (by omega)⟩

/-- **Clocked Easy-PSPACE Arthur Checker Compilation (`LEM`-free constructive):**
Compiles `SanthanamMA1LowerBound.santhanamEasyCheck k` (advice `b = true` guard plus
`kannanQBFShamirPacket k`) into genuine uniform clocked `InBM_P`. -/
theorem bm_santhanamEasyCheck_inBM_P (k : Nat) (hKQ : InBM_P (kannanQBFShamirPacket k)) :
    InBM_P (amCheckPacket (SanthanamMA1LowerBound.santhanamEasyCheck k)) := by
  obtain ⟨p_kq, c_kq, k_kq, hp_kq⟩ := hKQ
  let blk : StackBlock 16 2 :=
    sbSeq2 (sbUnpackPair 16 0 11 12 13)
      (sbIfPop 11 (sbRet 0) (sbRet 0)
        (sbSeq1 (sbPackPair 16 11 12 0 13) (sbCleanSim p_kq c_kq k_kq 5 false)))
      (sbRet 0)
  let K := k_kq + 1
  let C := cleanSimConst p_kq c_kq k_kq * 2 ^ K + 100
  refine sb_poly (by omega : 0 < 16) blk
    (amCheckPacket (SanthanamMA1LowerBound.santhanamEasyCheck k)) C K fun pkt => ?_
  let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 16, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hpow1 : pkt.length + 2 ≤ (pkt.length + 2) ^ K := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ pkt.length + 2) (by omega : 1 ≤ K)
    rwa [Nat.pow_one] at this
  have hC100 : 100 * (pkt.length + 2) ^ K ≤ C * (pkt.length + 2) ^ K :=
    Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hCsplit : C * (pkt.length + 2) ^ K =
      cleanSimConst p_kq c_kq k_kq * 2 ^ K * (pkt.length + 2) ^ K + 100 * (pkt.length + 2) ^ K := by
    dsimp only [C]; ring
  cases hu1 : unpackPairProof pkt with
  | none =>
      simp only [amCheckPacket, hu1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s1, e1, _⟩ := @sb_unpackPair_none 16 0 11 12 13
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 13 (by decide)) hu1
      exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (0 : Fin 2) s1)) (by omega)⟩
  | some p1 =>
      rcases p1 with ⟨byw, ur⟩
      have hp1_eq : pkt = pairProof byw ur := unpackPairProof_sound hu1
      have hp1_len : pkt.length = 2 * byw.length + ur.length + 1 := by
        rw [hp1_eq]; simp [pairProof, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 16 0 11 12 13
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        byw ur st0 hp1_eq (hst0 11 (by decide)) (hst0 12 (by decide)) (hst0 13 (by decide))
      rw [← hp1_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 11 byw) 12 ur
      cases byw with
      | nil =>
          simp only [amCheckPacket, hu1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨s1, sb_weaken (sb_seq2_0 e1 (sb_ifPop_empty (by simp) (sb_ret (0 : Fin 2) s1)))
            (by omega)⟩
      | cons b y =>
          have hs1_11 : s1 11 = b :: y := by simp [s1]
          cases b with
          | false =>
              have hF : amCheckPacket (SanthanamMA1LowerBound.santhanamEasyCheck k) pkt = false := by
                simp only [amCheckPacket, hu1, SanthanamMA1LowerBound.santhanamEasyCheck,
                  Bool.false_eq_true, ↓reduceIte]
                cases unpackPairProof ur <;> rfl
              rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨sbUpd s1 11 y, sb_weaken (sb_seq2_0 e1 (sb_ifPop_false hs1_11 (sb_ret (0 : Fin 2) _)))
                (by omega)⟩
          | true =>
              let sY := sbUpd s1 11 y
              have hsY_lo : ∀ i : Fin 16, i.val ≤ 10 → sY i = [] := fun i hi => by
                dsimp only [sY, s1]; by_cases h0i : i = 0
                · subst h0i; simp [sbUpd]
                · repeat rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hst0 i (fun h => h0i (Fin.ext h))
              have ePk := @sb_packPair 16 11 12 0 13
                (by decide) (by decide) (by decide) (by decide) (by decide) sY
                (by simp [sY, s1, hst0 13 (by decide)])
              rw [show sY 11 = y from sbUpd_self _ _ _, show sY 12 = ur by simp [sY, s1],
                hsY_lo 0 (by decide), List.append_nil] at ePk
              let sP := sbUpd sY 0 (bmTuple2 y ur)
              have eSim := @sb_cleanSim p_kq c_kq k_kq 5 false (bmTuple2 y ur) sP (sbUpd_self _ _ _)
                (fun i h1i h10 => by
                  dsimp only [sP]
                  rw [sbUpd_ne _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
                  exact hsY_lo i h10)
              dsimp only at eSim; rw [hp_kq] at eSim
              have hEq : xor (some (kannanQBFShamirPacket k (bmTuple2 y ur)) == some true) false =
                  amCheckPacket (SanthanamMA1LowerBound.santhanamEasyCheck k) pkt := by
                simp only [kannanQBFShamirPacket, bmTuple2, OptimalProofSystems.unpackPairProof_pairProof,
                  amCheckPacket, hu1, SanthanamMA1LowerBound.santhanamEasyCheck, ↓reduceIte]
                cases unpackPairProof ur with
                | none => rfl
                | some pur =>
                    rcases pur with ⟨u, r⟩
                    dsimp only
                    cases SanthanamMA1LowerBound.santhanamSwitchVerifier k true y u r <;> rfl
              rw [hEq] at eSim
              have hlen : (bmTuple2 y ur).length + 2 ≤ 2 * (pkt.length + 2) := by
                have := bmTuple2_length y ur; simp at hp1_len; omega
              have hSimBd : cleanSimConst p_kq c_kq k_kq * ((bmTuple2 y ur).length + 2) ^ (k_kq + 1) ≤
                  cleanSimConst p_kq c_kq k_kq * 2 ^ K * (pkt.length + 2) ^ K := by
                have hp : ((bmTuple2 y ur).length + 2) ^ K ≤ 2 ^ K * (pkt.length + 2) ^ K := by
                  calc _ ≤ (2 * (pkt.length + 2)) ^ K := Nat.pow_le_pow_left hlen K
                    _ = 2 ^ K * (pkt.length + 2) ^ K := Nat.mul_pow _ _ _
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
              have hylen : y.length ≤ pkt.length := by simp at hp1_len; omega
              exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_ifPop_true hs1_11 (sb_seq1 ePk eSim))) (by omega)⟩

private theorem bm_hasCircuitOfBitSize_kannanSlice_false {k c n : Nat}
    (hle : KannanTheorem.prefixVarCount ((n + 1) ^ (k + 1)) ≤ n) (hc : c ≤ n + 1) :
    ¬ HasCircuitOfBitSize (SanthanamMA1LowerBound.kannanSlice k) n (c * (n + 1) ^ k) := by
  rintro ⟨C, hClen, hCwf, hCvc, hCev⟩
  let S := (n + 1) ^ (k + 1)
  let m := KannanTheorem.prefixVarCount S
  let tail := List.replicate (n - m) false
  let C' := ObliviousSymmetricKannan.hardwireTail m tail C
  have hS_pos : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
  have hnot_cov : firstHardTable m S ∉ coveredTables m S := (firstHardTable_spec hS_pos).2.1
  have hC'_len : (OracleCircuit.encode C').length ≤ S := by
    calc (OracleCircuit.encode C').length ≤ (OracleCircuit.encode C).length :=
          ObliviousSymmetricKannan.encode_hardwireTail_length_le tail (hCvc ▸ hle)
      _ ≤ c * (n + 1) ^ k := hClen
      _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ hc
      _ = S := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hC'_ev : ∀ z : Word, z.length = m →
      ConstructiveKarpLipton.evalPure C' z = evalTable m (firstHardTable m S) z := by
    intro z hz
    rw [ObliviousSymmetricKannan.evalPure_hardwireTail tail C hz]
    have hzt : (z ++ tail).length = n := by
      rw [List.length_append, List.length_replicate, hz]
      exact Nat.add_sub_of_le (by simpa only [S, m] using hle)
    rw [hCev (z ++ tail) hzt]
    dsimp only [SanthanamMA1LowerBound.kannanSlice]
    rw [hzt]
    change (if m ≤ n then evalTable m (firstHardTable m S) ((z ++ tail).take m) else false) = _
    have hle' : m ≤ n := hle
    simp only [hle', ↓reduceIte, List.take_left' hz]
  have hhas : HasCircuitOfBitSize (evalTable m (firstHardTable m S)) m S :=
    ⟨C', hC'_len, ObliviousSymmetricKannan.hardwireTail_wellFormed hCwf, rfl, hC'_ev⟩
  have hbool : KannanTheorem.hasCircuitBool (evalTable m (firstHardTable m S)) m S = true :=
    (KannanTheorem.hasCircuitBool_eq_true_iff _ m S).mpr hhas
  simp only [KannanTheorem.hasCircuitBool, decide_eq_true_eq] at hbool
  rw [ConstructiveKarpLipton.map_evalTable_eq_of_length (firstHardTable_spec hS_pos).1] at hbool
  exact hnot_cov hbool

/-- **Clocked `InBM_MA_Advice1` Santhanam Lower Bound (`MA / 1 ⊄ SIZE(n^k)`):**
For every `k : Nat`, given a uniform clocked `BinaryMachine` Shamir/QBF referee
`ClockedShamirQBFReferee k`, there exists a language `L` in genuine clocked `InBM_MA_Advice1`
that escapes fixed polynomial circuit size `SanthanamMA1LowerBound.InFixedPolySize L k`. -/
theorem inBM_ma_advice1_santhanam_lower_bound (k : Nat) (hRef : ClockedShamirQBFReferee k) :
    ∃ L : Word → Bool, InBM_MA_Advice1 L ∧ ¬ SanthanamMA1LowerBound.InFixedPolySize L k := by
  by_cases hEasy : InPPoly SanthanamMA1LowerBound.tvQBF
  · obtain ⟨c₁, k₁, hspec⟩ := SanthanamMA1LowerBound.santhanam_easy_amSelfCheckSpec k hEasy
    have hClk : ClockedAMSelfCheckSpec (SanthanamMA1LowerBound.kannanSlice k)
        (SanthanamMA1LowerBound.santhanamEasyCheck k) (fun _ => true)
        c₁ k₁ SanthanamMA1LowerBound.santhanamCoinConst
        (SanthanamMA1LowerBound.santhanamCoinExp k) :=
      ⟨hspec, bm_santhanamEasyCheck_inBM_P k hRef.kannanQBFCheck_inBM_P⟩
    refine ⟨ObliviousSymmetricKannan.amKannanMerge SATCertificate.satWord
        (SanthanamMA1LowerBound.kannanSlice k),
      bm_amSelfCheck_lifts_to_InBM_MA_Advice1 satWord_inBM_NP hClk, ?_⟩
    rintro ⟨c, hc⟩
    let n₀ := max (c * 2 ^ k) (2 ^ (k + 7))
    obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hc (n₀ + 1)
    let C₁ := ObliviousSymmetricKannan.hardwireHead true C
    have hn2 : n₀ + 1 + 1 ≤ 2 * (n₀ + 1) := by omega
    have hC₁_len : (OracleCircuit.encode C₁).length ≤ (c * 2 ^ k) * (n₀ + 1) ^ k := by
      calc (OracleCircuit.encode C₁).length ≤ (OracleCircuit.encode C).length :=
            ObliviousSymmetricKannan.encode_hardwireHead_length_le true C
        _ ≤ c * (n₀ + 1 + 1) ^ k := hClen
        _ ≤ c * (2 * (n₀ + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn2 k)
        _ = (c * 2 ^ k) * (n₀ + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hhas : HasCircuitOfBitSize (SanthanamMA1LowerBound.kannanSlice k) n₀
        ((c * 2 ^ k) * (n₀ + 1) ^ k) :=
      ⟨C₁, hC₁_len, ObliviousSymmetricKannan.hardwireHead_wellFormed hCwf,
        by simp only [C₁, ObliviousSymmetricKannan.hardwireHead, hCvc, Nat.add_sub_cancel],
        fun y hy => by
          rw [ObliviousSymmetricKannan.evalPure_hardwireHead true C y,
            hCev (true :: y) (by simp only [List.length_cons, hy])]
          rfl⟩
    have hpre : KannanTheorem.prefixVarCount ((n₀ + 1) ^ (k + 1)) ≤ n₀ := by
      simpa only [Nat.one_mul, Nat.add_assoc] using
        KannanTheorem.prefixVarCount_poly_le_of_ge 1 (k + 1)
          (by simpa only [show 1 + (k + 1) + 5 = k + 7 by omega] using
            Nat.le_max_right (c * 2 ^ k) (2 ^ (k + 7)))
    exact bm_hasCircuitOfBitSize_kannanSlice_false hpre
      (le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) hhas
  · have hClk : ClockedAMSelfCheckSpec (SanthanamMA1LowerBound.santhanamHardSlice k)
        (SanthanamMA1LowerBound.santhanamHardCheck k)
        (SanthanamMA1LowerBound.santhanamHardAdvice k)
        1 (k + 4) SanthanamMA1LowerBound.santhanamCoinConst
        (SanthanamMA1LowerBound.santhanamCoinExp k) :=
      ⟨SanthanamMA1LowerBound.santhanam_hard_amSelfCheckSpec k,
        bm_santhanamHardCheck_inBM_P k hRef.shamirCheck_inBM_P⟩
    refine ⟨ObliviousSymmetricKannan.amKannanMerge SATCertificate.satWord
        (SanthanamMA1LowerBound.santhanamHardSlice k),
      bm_amSelfCheck_lifts_to_InBM_MA_Advice1 satWord_inBM_NP hClk, ?_⟩
    rintro ⟨c, hc⟩
    let M_lo := max (3 ^ (k + 4)) (c * 3 ^ k + 1)
    have hex_m : ∃ m : Nat, M_lo ≤ m ∧
        ¬ HasCircuitOfBitSize SanthanamMA1LowerBound.tvQBF m ((m + 1) ^ (k + 5)) := by
      by_cases h : ∃ m : Nat, M_lo ≤ m ∧
          ¬ HasCircuitOfBitSize SanthanamMA1LowerBound.tvQBF m ((m + 1) ^ (k + 5))
      · exact h
      · refine False.elim (hEasy (KannanTheorem.eventually_size_implies_inPPoly (c := 1)
          (k := k + 5) (N₀ := M_lo) fun m hm => ?_))
        simpa only [Nat.one_mul] using Classical.not_not.mp fun hn => h ⟨m, hm, hn⟩
    obtain ⟨m, hm_ge, hm_hard⟩ := hex_m
    have hm_lo : 3 ^ (k + 4) ≤ m + 1 :=
      le_trans (Nat.le_max_left _ _) (le_trans hm_ge (Nat.le_succ m))
    have hc_lo : c * 3 ^ k ≤ m := by
      have h1 : c * 3 ^ k + 1 ≤ M_lo := Nat.le_max_right _ _
      omega
    have hdiag := SanthanamMA1LowerBound.santhanamHardSlice_not_size_at_target hm_lo hc_lo hm_hard
    exact hdiag.2 (hc (SanthanamMA1LowerBound.santhanamHardTargetLen k m + 1))

end PNP.ClockedAlternationKannan

