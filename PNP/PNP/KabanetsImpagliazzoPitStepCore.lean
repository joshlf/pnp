import PNP.KabanetsImpagliazzoPitVerifierCore
import PNP.ClockedAlternationCore

/-!
# Permanent Step-Diff Compiler, Mod-2^B Evaluator, and PIT-Assisted UnSAT Verifier

This module constructs the polynomial-time `ValPolyComp` components that assemble `permStepDiff`,
evaluate integer algebraic circuits modulo `2 ^ B`, check a sequence of permanent candidate
circuits `(C₁, ..., Cₙ)` via a deterministic `PIT` machine, sanitize candidate circuits to bounded
wire indices without changing their algebraic evaluation, and decide `unSatWord` in `InBM_NP`:

1. **Permanent Self-Reducibility Step Circuit (`valPermStepDiff`):**
   - Compiles `permStepDiff k Ck Csucc` in `ValPolyComp`, proving `valPermStepDiff_eq` and
     `vp_valPermStepDiff`.
2. **Modular Circuit Evaluation, Certification, Sanitization, and `unSatWord ∈ InBM_NP`:**
   - `valCheckPermCerts` (`vp_valCheckPermCerts`, `valCheckPermCerts_eq`): iterates `valRunBM`
     on `permBaseDiff` and `permStepDiff` across decoded permanent circuit candidates.
   - `valEvalCircuitModNat` (`vp_valEvalCircuitModNat`, `valEvalCircuitModNat_eq`): unsigned
     gate-by-gate evaluation modulo `2 ^ B` matching `evalCircuitModNat`.
   - `sanitizeAlgCircuit`: clamps wire references while preserving `evalHom`, unit constants,
     and polynomial binary encoding length.
   - `valUnSatPitVerifier` (`vp_valUnSatPitVerifier`) and
     `pit_and_perm_in_bitBoundedVP_implies_unSatWord_inBM_NP`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoPitStepCore

open PNP
open PNP.SATCertificate
open PNP.BinaryMachine
open PNP.FiniteSearch
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.KabanetsImpagliazzoBmEvalCore
open PNP.KabanetsImpagliazzoPitUnSatCore
open PNP.KabanetsImpagliazzoPitVerifierCore
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.OptimalProofSystems
open PNP.ClockedAlternationCore

section PermStepDiff

private theorem valFst_cons (x y : Val) : valFst (.cons x y) = x := rfl
private theorem valSnd_cons (x y : Val) : valSnd (.cons x y) = y := rfl

private theorem valSpineLen_natToVal_le (n : Nat) : valSpineLen (natToVal n) ≤ n := by
  rw [natToVal, valSpineLen_wordToVal, natBits_length]
  have hlt : n < 2 ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Nat.pow_succ]; omega
  exact SanthanamMA1LowerBound.bitLen_le_of_lt_pow hlt

private def cofactorStep (a : Val) : Val :=
  let acc := valFst (valSnd a)
  let ctx := valSnd (valSnd a)
  let jVal := valFst acc
  let off := valFst (valSnd acc)
  let rev := valFst (valSnd (valSnd acc))
  let prevW := valSnd (valSnd (valSnd acc))
  let kVal := valFst ctx
  let stepLen := valFst (valSnd ctx)
  let gsK := valFst (valSnd (valSnd ctx))
  let outK := valSnd (valSnd (valSnd ctx))
  let rev1 := .cons (.cons valTrue jVal) rev
  let off1 := valNatAdd (.cons off (natToVal 1))
  let rev2 := valMapVarShiftGatesRev valTrue off1 kVal jVal gsK rev1
  let wM := match valNatLt (.cons outK (valListLen gsK)) with
    | .cons _ _ => valNatAdd (.cons off1 outK)
    | .nil => .nil
  let wP := valNatAdd (.cons off1 (valListLen gsK))
  let gMul := .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons off wM)
  let gAdd := .cons (.cons .nil (.cons .nil .nil)) (.cons prevW wP)
  let rev3 := .cons gAdd (.cons gMul rev2)
  let wA := valNatAdd (.cons wP (natToVal 1))
  .cons (valNatAdd (.cons jVal (natToVal 1))) (.cons (valNatAdd (.cons off stepLen)) (.cons rev3 wA))

private theorem vp_cofactorStep : ValPolyComp cofactorStep := by
  let hacc := vp_p2; let hctx := vp_t2
  let hj := vp_fstOf hacc
  let hoff := vp_fstOf (vp_sndOf hacc)
  let hrev := vp_fstOf (vp_sndOf (vp_sndOf hacc))
  let hprevW := vp_sndOf (vp_sndOf (vp_sndOf hacc))
  let hk := vp_fstOf hctx
  let hstep := vp_fstOf (vp_sndOf hctx)
  let hgsK := vp_fstOf (vp_sndOf (vp_sndOf hctx))
  let houtK := vp_sndOf (vp_sndOf (vp_sndOf hctx))
  let hrev1 := vp_pair (vp_pair (vp_const valTrue) hj) hrev
  let hoff1 := vp_map2 vp_valNatAdd hoff (vp_const (natToVal 1))
  let hrev2 := vp_comp vp_valMapVarShiftGatesRev
    (vp_pair (vp_const valTrue) (vp_pair hoff1 (vp_pair hk (vp_pair hj (vp_pair hgsK hrev1)))))
  let hgsLen := vp_comp vp_valListLen hgsK
  let hwM := vp_ite (vp_map2 vp_valNatLt houtK hgsLen) (vp_map2 vp_valNatAdd hoff1 houtK) (vp_const .nil)
  let hwP := vp_map2 vp_valNatAdd hoff1 hgsLen
  let hgMul := vp_pair (vp_const (.cons .nil (.cons .nil (.cons .nil .nil)))) (vp_pair hoff hwM)
  let hgAdd := vp_pair (vp_const (.cons .nil (.cons .nil .nil))) (vp_pair hprevW hwP)
  let hrev3 := vp_pair hgAdd (vp_pair hgMul hrev2)
  let hwA := vp_map2 vp_valNatAdd hwP (vp_const (natToVal 1))
  let hj' := vp_map2 vp_valNatAdd hj (vp_const (natToVal 1))
  let hoff' := vp_map2 vp_valNatAdd hoff hstep
  refine valPolyComp_congr (fun a => ?_) (vp_pair hj' (vp_pair hoff' (vp_pair hrev3 hwA)))
  dsimp only [cofactorStep, hacc, hctx, hj, hoff, hrev, hprevW, hk, hstep, hgsK, houtK, hrev1, hoff1,
    hrev2, hgsLen, hwM, hwP, hgMul, hgAdd, hrev3, hwA, hj', hoff']
  simp only [valFst_cons, valSnd_cons]
  cases valNatLt (.cons (valSnd (valSnd (valSnd (valSnd (valSnd a)))))
    (valListLen (valFst (valSnd (valSnd (valSnd (valSnd a))))))) <;> rfl

/-- Construct `algCircuitToVal (permStepDiff k Ck Csucc)` inside `ValPolyComp` from
`kU = unaryVal k`, `kVal = natToVal k`, `algCircuitToVal Ck`, `algCircuitToVal Csucc`. -/
def valPermStepDiff (kU kVal CkVal CsuccVal : Val) : Val :=
  let b0Rev : Val := listToVal (algGateToVal (n := 1)) [.const (-1), .const 1, .const 0]
  let gsS := valFst (valSnd CsuccVal)
  let outS := valSnd (valSnd CsuccVal)
  let gsK := valFst (valSnd CkVal)
  let outK := valSnd (valSnd CkVal)
  let revLhs := valMapVarShiftGatesRev .nil (natToVal 3) .nil .nil gsS b0Rev
  let wLhs := match valNatLt (.cons outS (valListLen gsS)) with
    | .cons _ _ => valNatAdd (.cons (natToVal 3) outS)
    | .nil => .nil
  let off0 := valNatAdd (.cons (natToVal 3) (valListLen gsS))
  let stepLen := valNatAdd (.cons (valListLen gsK) (natToVal 3))
  let res := valFoldAux cofactorStep (.cons .nil kU) (.cons .nil (.cons off0 (.cons revLhs .nil)))
    (.cons kVal (.cons stepLen (.cons gsK outK)))
  let offR := valFst (valSnd res)
  let revR := valFst (valSnd (valSnd res))
  let wRhs := valSnd (valSnd (valSnd res))
  let gNeg := .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons (natToVal 2) wRhs)
  let gAdd := .cons (.cons .nil (.cons .nil .nil)) (.cons wLhs offR)
  let gates := valRev (.cons gAdd (.cons gNeg revR))
  let finalOut := valNatAdd (.cons offR (natToVal 1))
  let kp1 := valNatAdd (.cons kVal (natToVal 1))
  .cons (valNatMul (.cons kp1 kp1)) (.cons gates finalOut)

/-- `valPermStepDiff` agrees exactly with `algCircuitToVal (permStepDiff k Ck Csucc)`. -/
theorem valPermStepDiff_eq {k : Nat} (hk : 1 ≤ k)
    (Ck : AlgCircuit ℤ (k * k)) (Csucc : AlgCircuit ℤ ((k + 1) * (k + 1))) :
    valPermStepDiff (unaryVal k) (natToVal k) (algCircuitToVal Ck) (algCircuitToVal Csucc) =
      algCircuitToVal (permStepDiff k Ck Csucc) := by
  let off0 := 3 + Csucc.gates.length
  let stepLen := Ck.gates.length + 3
  let ctx := Val.cons (natToVal k) (.cons (natToVal stepLen)
    (.cons (listToVal algGateToVal Ck.gates) (natToVal Ck.out)))
  let revBase1 : List (AlgGate ℤ ((k + 1) * (k + 1))) := [.const (-1), .const 1, .const 0]
  have hBaseEq : listToVal (algGateToVal (n := 1)) [.const (-1), .const 1, .const 0] =
      listToVal (algGateToVal (n := (k + 1) * (k + 1))) revBase1 := rfl
  have hLhsEq : valMapVarShiftGatesRev .nil (natToVal 3) .nil .nil
      (listToVal algGateToVal Csucc.gates)
      (listToVal (algGateToVal (n := (k + 1) * (k + 1))) revBase1) =
      listToVal algGateToVal
        (([AlgGate.const 0, .const 1, .const (-1)] ++ mapVarShiftGates id 3 0 Csucc.gates).reverse) := by
    rw [valMapVarShiftGatesRev_eq_id_k Csucc.gates 3 revBase1]
    simp [revBase1, List.reverse_append]
  have hfold_un : ∀ (u acc : Val),
      valFoldAux cofactorStep u acc ctx = valFoldAux cofactorStep (unaryVal (valSpineLen u)) acc ctx := by
    intro u; induction u with
    | nil => intro _; rfl
    | cons hd t _ iht =>
        intro acc
        have hst : cofactorStep (.cons hd (.cons acc ctx)) = cofactorStep (.cons .nil (.cons acc ctx)) := rfl
        rw [show valFoldAux cofactorStep (.cons hd t) acc ctx =
            valFoldAux cofactorStep t (cofactorStep (.cons hd (.cons acc ctx))) ctx from rfl]
        rw [hst, iht]
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), unaryVal, valFoldAux]
  let initB : AlgBuilder ℤ ((k + 1) * (k + 1)) :=
    { gates := [.const 0, .const 1, .const (-1)] ++ mapVarShiftGates id 3 0 Csucc.gates }
  have hloop : ∀ (t : Nat), t ≤ k + 1 →
      valFoldAux cofactorStep (unaryVal t)
          (.cons .nil (.cons (natToVal off0) (.cons (listToVal algGateToVal initB.gates.reverse) .nil))) ctx =
        .cons (natToVal t) (.cons (natToVal (emitCofactorSum k Ck t initB).1.gates.length)
          (.cons (listToVal algGateToVal (emitCofactorSum k Ck t initB).1.gates.reverse)
            (natToVal (emitCofactorSum k Ck t initB).2))) := by
    have hspec : ∀ (t j : Nat), t + j ≤ k + 1 →
        valFoldAux cofactorStep (unaryVal t)
            (.cons (natToVal j) (.cons (natToVal (emitCofactorSum k Ck j initB).1.gates.length)
              (.cons (listToVal algGateToVal (emitCofactorSum k Ck j initB).1.gates.reverse)
                (natToVal (emitCofactorSum k Ck j initB).2)))) ctx =
          .cons (natToVal (j + t)) (.cons (natToVal (emitCofactorSum k Ck (j + t) initB).1.gates.length)
            (.cons (listToVal algGateToVal (emitCofactorSum k Ck (j + t) initB).1.gates.reverse)
              (natToVal (emitCofactorSum k Ck (j + t) initB).2))) := by
      intro t; induction t with
      | zero => intro j _; simp [unaryVal, valFoldAux]
      | succ t ih =>
          intro j hle
          have hj_lt : j < k + 1 := by omega
          let prev := emitCofactorSum k Ck j initB
          let offP := prev.1.gates.length
          let jFin : Fin (k + 1) := ⟨j, hj_lt⟩
          have hstep : cofactorStep (.cons .nil (.cons (.cons (natToVal j)
              (.cons (natToVal offP) (.cons (listToVal algGateToVal prev.1.gates.reverse)
                (natToVal prev.2)))) ctx)) =
              .cons (natToVal (j + 1))
                (.cons (natToVal (emitCofactorSum k Ck (j + 1) initB).1.gates.length)
                (.cons (listToVal algGateToVal (emitCofactorSum k Ck (j + 1) initB).1.gates.reverse)
                  (natToVal (emitCofactorSum k Ck (j + 1) initB).2))) := by
            dsimp only [cofactorStep, ctx, valFst_cons, valSnd_cons]
            simp only [valNatAdd_nat, valListLen_list, valNatLt_nat]
            have hsh := valMapVarShiftGatesRev_eq_minor hk jFin Ck.gates (offP + 1)
              (AlgGate.var (matEntryIdx (k + 1) 0 jFin) :: prev.1.gates.reverse)
            have hvar_eq : Val.cons valTrue (natToVal j) =
                algGateToVal (AlgGate.var (matEntryIdx (k + 1) 0 jFin)) := by
              have hm : (matEntryIdx (k + 1) 0 jFin).val = j := by
                dsimp only [matEntryIdx]; simp [jFin]
              simp [algGateToVal, valTrue, boolToVal, hm]
            rw [hvar_eq]
            change Val.cons (natToVal (j + 1)) (.cons (natToVal (offP + stepLen))
              (.cons (Val.cons _ (Val.cons _ (valMapVarShiftGatesRev valTrue (natToVal (offP + 1))
                (natToVal k) (natToVal j) (listToVal algGateToVal Ck.gates)
                (listToVal algGateToVal (AlgGate.var (matEntryIdx (k + 1) 0 jFin) :: prev.1.gates.reverse)))))
                _)) = _
            rw [hsh]
            have hfin_s : ∀ w : Nat,
                (if Ck.out < Ck.gates.length then offP + 1 + Ck.out else 0) = w →
                (let rev2 := listToVal algGateToVal ((mapVarShiftGates (minorEntryIdx k jFin) (offP + 1) 0
                    Ck.gates).reverse ++
                    AlgGate.var (matEntryIdx (k + 1) 0 jFin) :: prev.1.gates.reverse)
                 let gMul := Val.cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons (natToVal offP) (natToVal w))
                 let gAdd := Val.cons (.cons .nil (.cons .nil .nil))
                   (.cons (natToVal prev.2) (natToVal (offP + 1 + Ck.gates.length)))
                 Val.cons (natToVal (j + 1)) (.cons (natToVal (offP + stepLen))
                   (.cons (.cons gAdd (.cons gMul rev2)) (natToVal (offP + 1 + Ck.gates.length + 1))))) =
                  .cons (natToVal (j + 1))
                    (.cons (natToVal (emitCofactorSum k Ck (j + 1) initB).1.gates.length)
                    (.cons (listToVal algGateToVal (emitCofactorSum k Ck (j + 1) initB).1.gates.reverse)
                      (natToVal (emitCofactorSum k Ck (j + 1) initB).2))) := by
              intro w hw
              dsimp only [emitCofactorSum]
              rw [dite_eq_left hj_lt]
              dsimp only [AlgBuilder.emitVar, AlgBuilder.emitMul, AlgBuilder.emitAdd, AlgBuilder.push,
                embedRevarCircuit]
              have hlen_sX : ((emitCofactorSum k Ck j initB).1.gates ++
                  [AlgGate.var (matEntryIdx (k + 1) 0 jFin)]).length = offP + 1 := by
                simp [offP, prev]
              have hlen_sM : ((emitCofactorSum k Ck j initB).1.gates ++
                  [AlgGate.var (matEntryIdx (k + 1) 0 jFin)] ++
                  mapVarShiftGates (minorEntryIdx k jFin)
                    ((emitCofactorSum k Ck j initB).1.gates ++
                      [AlgGate.var (matEntryIdx (k + 1) 0 jFin)]).length 0 Ck.gates).length =
                  offP + 1 + Ck.gates.length := by
                have hm_len := mapVarShiftGates_length_eq (minorEntryIdx k jFin)
                  ((emitCofactorSum k Ck j initB).1.gates ++
                    [AlgGate.var (matEntryIdx (k + 1) 0 jFin)]).length 0 Ck.gates
                rw [List.length_append, hlen_sX, mapVarShiftGates_length_eq]
              have hprev_len : (emitCofactorSum k Ck j initB).1.gates.length = offP := rfl
              have hprev_out : (emitCofactorSum k Ck j initB).2 = prev.2 := rfl
              simp only [hlen_sX, hlen_sM, List.length_append, List.length_cons, List.length_nil,
                mapVarShiftGates_length_eq]
              rw [hw]
              congr 1
              · congr 1
                · congr 1; dsimp only [stepLen, offP, prev]; omega
                · congr 1
                  · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                      List.append_assoc, List.cons_append, listToVal, algGateToVal, hprev_len, hprev_out]
                    rfl
            by_cases h : Ck.out < Ck.gates.length
            · have h' := hfin_s (offP + 1 + Ck.out) (by simp [h])
              simp only [h, decide_true, boolToVal]
              exact h'
            · have h' := hfin_s 0 (by simp [h])
              simp only [natToVal_zero] at h'
              simp only [h, decide_false, boolToVal]
              exact h'
          change valFoldAux cofactorStep (unaryVal t) (cofactorStep (.cons .nil _)) ctx = _
          rw [hstep, ih (j + 1) (by omega), show j + 1 + t = j + (t + 1) by omega]
    intro t ht
    have h0 := hspec t 0 (by omega)
    have hinit_len : initB.gates.length = off0 := by
      simp [initB, off0, mapVarShiftGates_length_eq]; omega
    have hinit_out : (emitCofactorSum k Ck 0 initB).2 = 0 := rfl
    simpa only [Nat.zero_add, emitCofactorSum, hinit_len, hinit_out, natToVal_zero] using h0
  have h1 : valFoldAux cofactorStep (.cons .nil (unaryVal k))
      (.cons .nil (.cons (valNatAdd (.cons (natToVal 3) (valListLen (listToVal algGateToVal Csucc.gates))))
        (.cons (valMapVarShiftGatesRev .nil (natToVal 3) .nil .nil (listToVal algGateToVal Csucc.gates)
          (listToVal algGateToVal revBase1)) .nil)))
      (.cons (natToVal k) (.cons (valNatAdd (.cons (valListLen (listToVal algGateToVal Ck.gates)) (natToVal 3)))
        (.cons (listToVal algGateToVal Ck.gates) (natToVal Ck.out)))) =
      .cons (natToVal (k + 1)) (.cons (natToVal (emitCofactorSum k Ck (k + 1) initB).1.gates.length)
        (.cons (listToVal algGateToVal (emitCofactorSum k Ck (k + 1) initB).1.gates.reverse)
          (natToVal (emitCofactorSum k Ck (k + 1) initB).2))) := by
    rw [valListLen_list, valListLen_list, valNatAdd_nat, valNatAdd_nat, hLhsEq]
    rw [hfold_un, valSpineLen, valSpineLen_unaryVal, Nat.add_comm 1 k]
    exact hloop (k + 1) le_rfl
  have hfin_outer : ∀ w : Nat,
      (if Csucc.out < Csucc.gates.length then 3 + Csucc.out else 0) = w →
      Val.cons (natToVal ((k + 1) * (k + 1))) (.cons (valRev (.cons
          (.cons (.cons .nil (.cons .nil .nil)) (.cons (natToVal w)
            (natToVal (emitCofactorSum k Ck (k + 1) initB).1.gates.length)))
          (.cons (.cons (.cons .nil (.cons .nil (.cons .nil .nil)))
              (.cons (natToVal 2) (natToVal (emitCofactorSum k Ck (k + 1) initB).2)))
            (listToVal algGateToVal (emitCofactorSum k Ck (k + 1) initB).1.gates.reverse))))
          (natToVal ((emitCofactorSum k Ck (k + 1) initB).1.gates.length + 1))) =
        algCircuitToVal (permStepDiff k Ck Csucc) := by
    intro w hw
    dsimp only [algCircuitToVal, permStepDiff, AlgBuilder.init, embedRevarCircuit,
      AlgBuilder.emitSub, AlgBuilder.emitNeg, AlgBuilder.emitAdd, AlgBuilder.push,
      AlgBuilder.toCircuit]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hrev_eq : Val.cons (.cons (.cons .nil (.cons .nil .nil))
        (.cons (natToVal w) (natToVal (emitCofactorSum k Ck (k + 1) initB).1.gates.length)))
        (.cons (.cons (.cons .nil (.cons .nil (.cons .nil .nil)))
          (.cons (natToVal 2) (natToVal (emitCofactorSum k Ck (k + 1) initB).2)))
          (listToVal algGateToVal (emitCofactorSum k Ck (k + 1) initB).1.gates.reverse)) =
        listToVal (algGateToVal (n := (k + 1) * (k + 1))) (((emitCofactorSum k Ck (k + 1) initB).1.gates ++
          [AlgGate.mul 2 (emitCofactorSum k Ck (k + 1) initB).2,
           AlgGate.add w (emitCofactorSum k Ck (k + 1) initB).1.gates.length]).reverse) := by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        listToVal, algGateToVal]
      rfl
    rw [hrev_eq, valRev_list, List.reverse_reverse, hw]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  dsimp only [valPermStepDiff, algCircuitToVal]
  simp only [valFst_cons, valSnd_cons]
  rw [hBaseEq, valNatAdd_nat, valNatMul_nat, h1]
  simp only [valFst_cons, valSnd_cons]
  rw [valListLen_list, valNatLt_nat, valNatAdd_nat, valNatAdd_nat]
  by_cases h : Csucc.out < Csucc.gates.length
  · have h' := hfin_outer (3 + Csucc.out) (by simp [h])
    simp only [h, decide_true, boolToVal]
    exact h'
  · have h' := hfin_outer 0 (by simp [h])
    simp only [natToVal_zero] at h'
    simp only [h, decide_false, boolToVal]
    exact h'

private theorem valFoldBound_cofactor (ctx : Val) (cc kc S : Nat) (_hcc : 1 ≤ cc)
    (hm_sz : ∀ a : Val, encSize (valMapVarShiftGatesRev (valFst a) (valFst (valSnd a))
        (valFst (valSnd (valSnd a))) (valFst (valSnd (valSnd (valSnd a))))
        (valFst (valSnd (valSnd (valSnd (valSnd a)))))
        (valSnd (valSnd (valSnd (valSnd (valSnd a)))))) ≤ cc * encSize a ^ kc) :
    ∀ (u st : Val) (M : Nat),
      encSize (valFst st) ≤ S →
      encSize (valFst (valSnd st)) ≤ S →
      encSize (valSnd (valSnd (valSnd st))) ≤ S →
      4 * (valSpineLen (valFst st) + valSpineLen (valFst (valSnd st)) +
        (valSpineLen (valFst (valSnd ctx)) + 3) * valSpineLen u) + 4 * encSize ctx + 32 ≤ S →
      encSize st + (cc * (3 * S + 4 * encSize ctx + 32) ^ kc + 10 * S + 16 * encSize ctx + 128) *
        (valSpineLen u + 1) + 16 ≤ M →
      valFoldBound cofactorStep u st ctx M := by
  have hfst_le : ∀ v : Val, encSize (valFst v) ≤ encSize v := by
    intro v; cases v with | nil => simp [valFst, encSize] | cons _ _ => simp [valFst, encSize]; omega
  have hsnd_le : ∀ v : Val, encSize (valSnd v) ≤ encSize v := by
    intro v; cases v with | nil => simp [valSnd, encSize] | cons _ _ => simp [valSnd, encSize]
  intro u; induction u with
  | nil =>
      intro st M _ _ _ _ hM
      simp only [valFoldBound]; omega
  | cons h tl _ iht =>
      intro st M hj_sz hoff_sz hw_sz hsp hM
      refine ⟨by omega, ?_⟩
      let jVal := valFst st
      let off := valFst (valSnd st)
      let rev := valFst (valSnd (valSnd st))
      let prevW := valSnd (valSnd (valSnd st))
      let kVal := valFst ctx
      let stepLen := valFst (valSnd ctx)
      let gsK := valFst (valSnd (valSnd ctx))
      let outK := valSnd (valSnd (valSnd ctx))
      have hctx_parts : encSize kVal + encSize stepLen + encSize gsK + encSize outK ≤ encSize ctx + 4 := by
        cases ctx with
        | nil => simp [kVal, stepLen, gsK, outK, valFst, valSnd, encSize]
        | cons _ c1 =>
            cases c1 with
            | nil => simp [kVal, stepLen, gsK, outK, valFst, valSnd, encSize]; omega
            | cons _ c2 =>
                cases c2 with
                | nil => simp [kVal, stepLen, gsK, outK, valFst, valSnd, encSize]; omega
                | cons _ _ => simp [kVal, stepLen, gsK, outK, valFst, valSnd, encSize]; omega
      have hrev_le : encSize rev + encSize jVal + encSize off + encSize prevW ≤ encSize st + 6 := by
        cases st with
        | nil => simp [jVal, off, rev, prevW, valFst, valSnd, encSize]
        | cons _ s1 =>
            cases s1 with
            | nil => simp [jVal, off, rev, prevW, valFst, valSnd, encSize]
            | cons _ s2 =>
                cases s2 with
                | nil => simp [jVal, off, rev, prevW, valFst, valSnd, encSize]; omega
                | cons _ _ => simp only [jVal, off, rev, prevW, valFst, valSnd, encSize]; omega
      have hadd_j := valNatAdd_bits_and_len jVal (natToVal 1)
      rw [valSpineLen_natToVal_one_eq] at hadd_j
      have hmj : max (valSpineLen jVal) 1 ≤ valSpineLen jVal + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
      have hj'_len : valSpineLen (valNatAdd (.cons jVal (natToVal 1))) ≤ valSpineLen jVal + 2 := by omega
      have hj'_sz : encSize (valNatAdd (.cons jVal (natToVal 1))) ≤ 4 * valSpineLen jVal + 9 := by
        have := encSize_of_valIsBits hadd_j.1; omega
      have hadd_o1 := valNatAdd_bits_and_len off (natToVal 1)
      rw [valSpineLen_natToVal_one_eq] at hadd_o1
      have hmo1 : max (valSpineLen off) 1 ≤ valSpineLen off + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
      have ho1_len : valSpineLen (valNatAdd (.cons off (natToVal 1))) ≤ valSpineLen off + 2 := by omega
      have ho1_sz : encSize (valNatAdd (.cons off (natToVal 1))) ≤ 4 * valSpineLen off + 9 := by
        have := encSize_of_valIsBits hadd_o1.1; omega
      have hadd_step := valNatAdd_bits_and_len off stepLen
      have hmost : max (valSpineLen off) (valSpineLen stepLen) ≤ valSpineLen off + valSpineLen stepLen :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hoff'_len : valSpineLen (valNatAdd (.cons off stepLen)) ≤ valSpineLen off + valSpineLen stepLen + 1 := by
        omega
      have hoff'_sz : encSize (valNatAdd (.cons off stepLen)) ≤ 4 * (valSpineLen off + valSpineLen stepLen) + 5 := by
        have := encSize_of_valIsBits hadd_step.1; omega
      let off1 := valNatAdd (.cons off (natToVal 1))
      have ho1_len' : valSpineLen off1 ≤ valSpineLen off + 2 := ho1_len
      have ho1_sz' : encSize off1 ≤ 4 * valSpineLen off + 9 := ho1_sz
      have hgs_sp : valSpineLen (valListLen gsK) ≤ valSpineLen gsK := by
        rw [valListLen_eq]; exact valSpineLen_natToVal_le _
      have hadd_wP := valNatAdd_bits_and_len off1 (valListLen gsK)
      have hgs_le_ctx : valSpineLen gsK ≤ encSize ctx :=
        le_trans (valSpineLen_le_encSize gsK) (le_trans (hfst_le _) (le_trans (hsnd_le _) (hsnd_le _)))
      have hwP_sz : encSize (valNatAdd (.cons off1 (valListLen gsK))) ≤
          4 * (valSpineLen off + 2 + valSpineLen gsK) + 9 := by
        have := encSize_of_valIsBits hadd_wP.1
        have hmx : max (valSpineLen off1) (valSpineLen (valListLen gsK)) ≤
            valSpineLen off + 2 + valSpineLen gsK := Nat.max_le.mpr ⟨by omega, by omega⟩
        omega
      have hadd_wA := valNatAdd_bits_and_len (valNatAdd (.cons off1 (valListLen gsK))) (natToVal 1)
      rw [valSpineLen_natToVal_one_eq] at hadd_wA
      have hwA_sz : encSize (valNatAdd (.cons (valNatAdd (.cons off1 (valListLen gsK))) (natToVal 1))) ≤
          4 * (valSpineLen off + valSpineLen gsK) + 21 := by
        have := encSize_of_valIsBits hadd_wA.1
        have hmx2 : max (valSpineLen (valNatAdd (.cons off1 (valListLen gsK)))) 1 ≤
            valSpineLen off + 3 + valSpineLen gsK + 1 := by
          apply Nat.max_le.mpr; refine ⟨?_, by omega⟩
          have hmx : max (valSpineLen off1) (valSpineLen (valListLen gsK)) ≤
              valSpineLen off + 2 + valSpineLen gsK := Nat.max_le.mpr ⟨by omega, by omega⟩
          omega
        omega
      have hwM_sz : encSize (match valNatLt (.cons outK (valListLen gsK)) with
          | .cons _ _ => valNatAdd (.cons off1 outK) | .nil => .nil) ≤
          4 * (valSpineLen off + valSpineLen outK) + 13 := by
        cases valNatLt (.cons outK (valListLen gsK)) with
        | nil => dsimp only; simp [encSize]
        | cons _ _ =>
            dsimp only
            have ha := valNatAdd_bits_and_len off1 outK
            have := encSize_of_valIsBits ha.1
            have hmx : max (valSpineLen off1) (valSpineLen outK) ≤
                valSpineLen off + 2 + valSpineLen outK := Nat.max_le.mpr ⟨by omega, by omega⟩
            omega
      let mapArg := Val.cons valTrue (.cons off1 (.cons kVal (.cons jVal (.cons gsK .nil))))
      have hmapArg_eq : encSize mapArg =
          5 + encSize valTrue + encSize off1 + encSize kVal + encSize jVal + encSize gsK + encSize Val.nil := by
        simp only [mapArg, encSize]; ring
      have hmapArg_sz : encSize mapArg ≤ 3 * S + 4 * encSize ctx + 32 := by
        have htrue : encSize valTrue = 3 := rfl
        have hnil : encSize Val.nil = 1 := rfl
        have hvo_le_S : 4 * valSpineLen off + 32 ≤ S := by
          have h0 : 4 * (valSpineLen jVal + valSpineLen off + (valSpineLen stepLen + 3) * valSpineLen (.cons h tl)) +
              4 * encSize ctx + 32 ≤ S := hsp
          omega
        have hjv_sz : encSize jVal ≤ S := hj_sz
        have hk_le : encSize kVal ≤ encSize ctx := hfst_le _
        have hgs_le : encSize gsK ≤ encSize ctx := le_trans (hfst_le _) (le_trans (hsnd_le _) (hsnd_le _))
        omega
      have hmap_le : encSize (valMapVarShiftGatesRev valTrue off1 kVal jVal gsK .nil) ≤
          cc * (3 * S + 4 * encSize ctx + 32) ^ kc := by
        have h1 := hm_sz mapArg
        dsimp only [mapArg, valFst_cons, valSnd_cons] at h1
        exact le_trans h1 (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left hmapArg_sz kc))
      have hrev2_le := encSize_mapVarShiftGatesRev_add valTrue off1 kVal jVal gsK (.cons (.cons valTrue jVal) rev)
      let st' := cofactorStep (.cons h (.cons st ctx))
      have hsp_cons : valSpineLen (.cons h tl) = 1 + valSpineLen tl := rfl
      have hst_sp_le : valSpineLen stepLen ≤ encSize ctx :=
        le_trans (valSpineLen_le_encSize stepLen) (le_trans (hfst_le _) (hsnd_le _))
      have hvo_sp : valSpineLen off ≤ encSize off := valSpineLen_le_encSize off
      have hvj_sp : valSpineLen jVal ≤ encSize jVal := valSpineLen_le_encSize jVal
      have hj'_eq : valFst st' = valNatAdd (.cons jVal (natToVal 1)) := rfl
      have hoff'_eq : valFst (valSnd st') = valNatAdd (.cons off stepLen) := rfl
      have hwA_eq : valSnd (valSnd (valSnd st')) =
          valNatAdd (.cons (valNatAdd (.cons off1 (valListLen gsK))) (natToVal 1)) := rfl
      have hS_st' : encSize (valFst st') ≤ S := by
        rw [hj'_eq]; rw [hsp_cons] at hsp
        change 4 * (valSpineLen jVal + valSpineLen off +
            (valSpineLen stepLen + 3) * (1 + valSpineLen tl)) + 4 * encSize ctx + 32 ≤ S at hsp
        omega
      have hoff'_le_S : encSize (valFst (valSnd st')) ≤ S := by
        rw [hoff'_eq]; rw [hsp_cons] at hsp
        change 4 * (valSpineLen jVal + valSpineLen off +
            (valSpineLen stepLen + 3) * (1 + valSpineLen tl)) + 4 * encSize ctx + 32 ≤ S at hsp
        have : valSpineLen stepLen + 3 ≤ (valSpineLen stepLen + 3) * (1 + valSpineLen tl) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hwA_le_S : encSize (valSnd (valSnd (valSnd st'))) ≤ S := by
        rw [hwA_eq]; rw [hsp_cons] at hsp
        change 4 * (valSpineLen jVal + valSpineLen off +
            (valSpineLen stepLen + 3) * (1 + valSpineLen tl)) + 4 * encSize ctx + 32 ≤ S at hsp
        omega
      have hsp' : 4 * (valSpineLen (valFst st') + valSpineLen (valFst (valSnd st')) +
          (valSpineLen (valFst (valSnd ctx)) + 3) * valSpineLen tl) + 4 * encSize ctx + 32 ≤ S := by
        rw [hj'_eq, hoff'_eq]; rw [hsp_cons] at hsp
        change 4 * (valSpineLen jVal + valSpineLen off +
            (valSpineLen stepLen + 3) * (1 + valSpineLen tl)) + 4 * encSize ctx + 32 ≤ S at hsp
        change 4 * (valSpineLen (valNatAdd (.cons jVal (natToVal 1))) + valSpineLen (valNatAdd (.cons off stepLen)) +
          (valSpineLen stepLen + 3) * valSpineLen tl) + 4 * encSize ctx + 32 ≤ S
        have : (valSpineLen stepLen + 3) * (1 + valSpineLen tl) =
            (valSpineLen stepLen + 3) * valSpineLen tl + valSpineLen stepLen + 3 := by ring
        omega
      apply iht st' M hS_st' hoff'_le_S hwA_le_S hsp'
      have htrue : encSize valTrue = 3 := rfl
      have hrev_j_eq : encSize (.cons (.cons valTrue jVal) rev) = 1 + (1 + 3 + encSize jVal) + encSize rev := by
        simp only [encSize, htrue]
      have hst'_le : encSize st' ≤ 32 + encSize (valFst st') + encSize (valFst (valSnd st')) +
          encSize (valSnd (valSnd (valSnd st'))) + encSize prevW +
          encSize (valNatAdd (.cons off1 (valListLen gsK))) + encSize off +
          encSize (match valNatLt (.cons outK (valListLen gsK)) with
            | .cons _ _ => valNatAdd (.cons off1 outK) | .nil => .nil) +
          encSize (valMapVarShiftGatesRev valTrue off1 kVal jVal gsK (.cons (.cons valTrue jVal) rev)) := by
        dsimp only [st', cofactorStep, jVal, off, rev, prevW, kVal, stepLen, gsK, outK, off1]
        simp only [valFst_cons, valSnd_cons, encSize]
        omega
      have hout_sp : valSpineLen outK ≤ encSize ctx :=
        le_trans (valSpineLen_le_encSize outK) (le_trans (hsnd_le _) (le_trans (hsnd_le _) (hsnd_le _)))
      have hst'_enc : encSize st' ≤ encSize st + cc * (3 * S + 4 * encSize ctx + 32) ^ kc +
          10 * S + 16 * encSize ctx + 128 := by
        have hstep_sp : valSpineLen stepLen ≤ encSize ctx := hst_sp_le
        have hvo_le_S : 4 * valSpineLen off + 32 ≤ S := by
          dsimp only [jVal, off] at *; rw [hsp_cons] at hsp; omega
        have hwP_le_S : encSize (valNatAdd (.cons off1 (valListLen gsK))) ≤ S + 4 * encSize ctx := by
          omega
        have hwM_le_S : encSize (match valNatLt (.cons outK (valListLen gsK)) with
            | .cons _ _ => valNatAdd (.cons off1 outK) | .nil => .nil) ≤ S + 4 * encSize ctx := by
          omega
        have hmap_tot : encSize (valMapVarShiftGatesRev valTrue off1 kVal jVal gsK (.cons (.cons valTrue jVal) rev)) ≤
            cc * (3 * S + 4 * encSize ctx + 32) ^ kc + 5 + encSize jVal + encSize rev := by
          omega
        omega
      rw [hsp_cons] at hM
      set D := cc * (3 * S + 4 * encSize ctx + 32) ^ kc + 10 * S + 16 * encSize ctx + 128
      have hring : D * (1 + valSpineLen tl + 1) = D * (valSpineLen tl + 1) + D := by ring
      have hcomb : encSize st' + D * (valSpineLen tl + 1) + 16 ≤
          encSize st + D * (1 + valSpineLen tl + 1) + 16 := by
        omega
      exact le_trans hcomb hM

/-- `valPermStepDiff` is `ValPolyComp` on 4-tuples `(kU, kVal, CkVal, CsuccVal)`. -/
theorem vp_valPermStepDiff :
    ValPolyComp (fun a => valPermStepDiff (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a)))) := by
  obtain ⟨cc, kc, hcc, hm_sz⟩ := valPolyComp_size_le vp_valMapVarShiftGatesRev
  let hkU := vp_fst; let hkVal := vp_p2; let hCk := vp_p3; let hCs := vp_t3
  let hgsS := vp_fstOf (vp_sndOf hCs); let houtS := vp_sndOf (vp_sndOf hCs)
  let hgsK := vp_fstOf (vp_sndOf hCk); let houtK := vp_sndOf (vp_sndOf hCk)
  let b0Rev : Val := listToVal (algGateToVal (n := 1)) [.const (-1), .const 1, .const 0]
  let hrevLhs := vp_comp vp_valMapVarShiftGatesRev
    (vp_pair (vp_const .nil) (vp_pair (vp_const (natToVal 3))
      (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) (vp_pair hgsS (vp_const b0Rev))))))
  let hwLhs := vp_ite (vp_map2 vp_valNatLt houtS (vp_comp vp_valListLen hgsS))
    (vp_map2 vp_valNatAdd (vp_const (natToVal 3)) houtS) (vp_const .nil)
  let hoff0 := vp_map2 vp_valNatAdd (vp_const (natToVal 3)) (vp_comp vp_valListLen hgsS)
  let hstepLen := vp_map2 vp_valNatAdd (vp_comp vp_valListLen hgsK) (vp_const (natToVal 3))
  have hres := vp_fold vp_cofactorStep
    ⟨cc * 64 ^ kc + 256, 2 * kc + 3, by nlinarith [Nat.one_le_pow kc 64 (by decide)],
      fun x ac ct => by
        have hfst_le : ∀ v : Val, encSize (valFst v) ≤ encSize v := by
          intro v; cases v with | nil => simp [valFst, encSize] | cons _ _ => simp [valFst, encSize]; omega
        have hsnd_le : ∀ v : Val, encSize (valSnd v) ≤ encSize v := by
          intro v; cases v with | nil => simp [valSnd, encSize] | cons _ _ => simp [valSnd, encSize]
        let S := 4 * encSize ac + 4 * encSize ct + 4 * encSize x * (encSize ct + 4) + 32
        apply valFoldBound_cofactor ct cc kc S hcc hm_sz x ac _
          (le_trans (hfst_le ac) (by dsimp only [S]; omega))
          (le_trans (hfst_le (valSnd ac)) (le_trans (hsnd_le ac) (by dsimp only [S]; omega)))
          (le_trans (hsnd_le _) (le_trans (hsnd_le _) (le_trans (hsnd_le ac) (by dsimp only [S]; omega))))
          (by
            have hsp_ac : valSpineLen (valFst ac) + valSpineLen (valFst (valSnd ac)) ≤ encSize ac := by
              have hs1 := valSpineLen_le_encSize (valFst ac)
              have hs2 := valSpineLen_le_encSize (valFst (valSnd ac))
              cases ac with
              | nil => simp [valFst, valSnd, valSpineLen, encSize]
              | cons _ b =>
                  cases b with
                  | nil => simp only [valFst, valSnd, valSpineLen, encSize] at hs1 ⊢; omega
                  | cons _ _ => simp only [valFst, valSnd, encSize] at hs1 hs2 ⊢; omega
            have h3 := valSpineLen_le_encSize (valFst (valSnd ct))
            have hc1 : encSize (valFst (valSnd ct)) ≤ encSize ct :=
              le_trans (hfst_le (valSnd ct)) (hsnd_le ct)
            have h4 := valSpineLen_le_encSize x
            have hmul_le : (valSpineLen (valFst (valSnd ct)) + 3) * valSpineLen x ≤ encSize x * (encSize ct + 4) := by
              have hle : valSpineLen (valFst (valSnd ct)) + 3 ≤ encSize ct + 4 := by omega
              rw [Nat.mul_comm (encSize x) (encSize ct + 4)]
              exact Nat.mul_le_mul hle h4
            have h4eq : 4 * encSize x * (encSize ct + 4) = 4 * (encSize x * (encSize ct + 4)) := by ring
            dsimp only [S]; omega)
        let N := encSize (Val.cons x (Val.cons ac ct))
        have hx1 : encSize x + 1 ≤ N := by
          dsimp only [N, encSize]; have := encSize_pos (.cons ac ct); omega
        have hx : encSize x ≤ N := by omega
        have ha : encSize ac ≤ N := by dsimp only [N, encSize]; omega
        have hc : encSize ct ≤ N := by dsimp only [N, encSize]; omega
        have hN4 : 4 ≤ N := by
          dsimp only [N, encSize]; have := encSize_pos x; have := encSize_pos ac; have := encSize_pos ct; omega
        have hN1 : 1 ≤ N := by omega
        have hN_sq : N ≤ N ^ 2 := by rw [Nat.pow_two]; nlinarith
        have h1_sq : 1 ≤ N ^ 2 := by nlinarith
        have hSN2 : S ≤ 16 * N ^ 2 := by
          have hmul1 : encSize x * (encSize ct + 4) ≤ N * (2 * N) := by nlinarith
          have hmul4 : 4 * encSize x * (encSize ct + 4) ≤ 8 * N ^ 2 := by
            have : 4 * (N * (2 * N)) = 8 * N ^ 2 := by ring
            rw [Nat.mul_assoc]; omega
          have h32 : 32 ≤ 2 * N ^ 2 := by nlinarith [hN4]
          have h8N : 4 * encSize ac + 4 * encSize ct ≤ 2 * N ^ 2 := by nlinarith [hN4]
          dsimp only [S]; omega
        have harg : 3 * S + 4 * encSize ct + 32 ≤ 64 * N ^ 2 := by omega
        have hpow_c : cc * (3 * S + 4 * encSize ct + 32) ^ kc ≤ cc * 64 ^ kc * N ^ (2 * kc) := by
          calc cc * (3 * S + 4 * encSize ct + 32) ^ kc ≤ cc * (64 * N ^ 2) ^ kc :=
                Nat.mul_le_mul_left cc (Nat.pow_le_pow_left harg kc)
            _ = cc * 64 ^ kc * N ^ (2 * kc) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
        have hsp : valSpineLen x + 1 ≤ N := by have := valSpineLen_le_encSize x; omega
        have h2k_2 : N ^ (2 * kc) ≤ N ^ (2 * kc + 2) := Nat.pow_le_pow_right hN1 (by omega)
        have h2_2 : N ^ 2 ≤ N ^ (2 * kc + 2) := Nat.pow_le_pow_right hN1 (by omega)
        have h1_2 : 1 ≤ N ^ (2 * kc + 2) := Nat.one_le_pow _ _ hN1
        have hN_2 : N ≤ N ^ (2 * kc + 2) := le_trans hN_sq h2_2
        have hcc_2 : cc * 64 ^ kc * N ^ (2 * kc) ≤ cc * 64 ^ kc * N ^ (2 * kc + 2) :=
          Nat.mul_le_mul_left (cc * 64 ^ kc) h2k_2
        set B := cc * (3 * S + 4 * encSize ct + 32) ^ kc + 10 * S + 16 * encSize ct + 128
        have hB : B ≤ (cc * 64 ^ kc + 204) * N ^ (2 * kc + 2) := by
          have hringB : cc * 64 ^ kc * N ^ (2 * kc + 2) + 204 * N ^ (2 * kc + 2) =
              (cc * 64 ^ kc + 204) * N ^ (2 * kc + 2) := by ring
          have h128 : 128 ≤ 8 * N ^ 2 := by nlinarith [hN4]
          dsimp only [B]; omega
        have hBmul : B * (valSpineLen x + 1) ≤ (cc * 64 ^ kc + 204) * N ^ (2 * kc + 3) := by
          calc B * (valSpineLen x + 1)
              ≤ ((cc * 64 ^ kc + 204) * N ^ (2 * kc + 2)) * N := Nat.mul_le_mul hB hsp
            _ = (cc * 64 ^ kc + 204) * N ^ (2 * kc + 3) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
        have hN_3 : N ≤ N ^ (2 * kc + 3) := by
          simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ 2 * kc + 3)
        have h1_3 : 1 ≤ N ^ (2 * kc + 3) := Nat.one_le_pow _ _ hN1
        have htail : (cc * 64 ^ kc + 204) * N ^ (2 * kc + 3) + 17 * N ^ (2 * kc + 3) ≤
            (cc * 64 ^ kc + 256) * N ^ (2 * kc + 3) := by
          nlinarith [h1_3]
        change encSize ac + B * (valSpineLen x + 1) + 16 ≤ (cc * 64 ^ kc + 256) * N ^ (2 * kc + 3)
        omega⟩
    (vp_pair (vp_const .nil) hkU)
    (vp_pair (vp_const .nil) (vp_pair hoff0 (vp_pair hrevLhs (vp_const .nil))))
    (vp_pair hkVal (vp_pair hstepLen (vp_pair hgsK houtK)))
  let hOut := vp_pair (vp_map2 vp_valNatMul (vp_map2 vp_valNatAdd hkVal (vp_const (natToVal 1)))
      (vp_map2 vp_valNatAdd hkVal (vp_const (natToVal 1))))
    (vp_pair (vp_comp vp_valRev (vp_pair (vp_pair (vp_const (.cons .nil (.cons .nil .nil)))
        (vp_pair hwLhs (vp_fstOf (vp_sndOf hres))))
      (vp_pair (vp_pair (vp_const (.cons .nil (.cons .nil (.cons .nil .nil))))
        (vp_pair (vp_const (natToVal 2)) (vp_sndOf (vp_sndOf (vp_sndOf hres)))))
        (vp_fstOf (vp_sndOf (vp_sndOf hres))))))
      (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf hres)) (vp_const (natToVal 1))))
  refine valPolyComp_congr (fun a => ?_) hOut
  dsimp only [valPermStepDiff, hkU, hkVal, hCk, hCs, hgsS, houtS, hgsK, houtK, b0Rev, hrevLhs,
    hwLhs, hoff0, hstepLen, hOut]
  simp only [valFst_cons, valSnd_cons]
  cases valNatLt (.cons (valSnd (valSnd (valSnd (valSnd (valSnd a)))))
    (valListLen (valFst (valSnd (valSnd (valSnd (valSnd a))))))) <;> rfl

end PermStepDiff

/-! ## Section 2: Permanent Certificate Checking, Mod-`2^B` Evaluation, and `unSatWord ∈ InBM_NP` -/

section PermCertAndModEval

private theorem encSize_valAnd_le (u : Val) : encSize (valAnd u) ≤ 3 := by
  dsimp only [valAnd]
  cases valFst u with
  | nil => simp [encSize]
  | cons _ _ =>
      cases valSnd u with
      | nil => simp [encSize]
      | cons _ _ => simp [valTrue, boolToVal, encSize]

private theorem vp_valUnaryMulConst (c : Nat) : ValPolyComp (valUnaryMulConst c) := by
  induction c with
  | zero => exact vp_const .nil
  | succ _ ih => exact vp_map2 vp_valAppend vp_id ih

private theorem valSpineLen_valAppend (xs ys : Val) :
    valSpineLen (valAppend xs ys) = valSpineLen xs + valSpineLen ys := by
  have hrev_app : ∀ a b : Val, valSpineLen (valRevAppend a b) = valSpineLen a + valSpineLen b := by
    intro a; induction a with
    | nil => intro b; simp [valRevAppend, valFoldAux, valSpineLen]
    | cons h t _ iht =>
        intro b
        have ih := iht (.cons h b)
        simp only [valRevAppend, valFoldAux, valFst, valSnd, valSpineLen] at ih ⊢
        omega
  have h0 := hrev_app (valRev xs) ys
  have h1 := hrev_app xs .nil
  dsimp only [valRev, valAppend, valSpineLen] at h0 h1 ⊢
  omega

private theorem valUnaryMulConst_spine (c : Nat) (u : Val) :
    valSpineLen (valUnaryMulConst c u) = c * valSpineLen u := by
  induction c with
  | zero => simp [valUnaryMulConst, valSpineLen]
  | succ c ih =>
      dsimp only [valUnaryMulConst]
      rw [valSpineLen_valAppend, ih, Nat.succ_mul]
      omega

private theorem listToVal_map_nat {α β : Type} (f : β → Val) (g : α → β) (xs : List α) :
    listToVal f (xs.map g) = listToVal (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listToVal, ih]

private theorem listToVal_range_succ (f : Nat → Val) (r : Nat) :
    listToVal f (List.range (r + 1)) = .cons (f 0) (listToVal (fun i => f (i + 1)) (List.range r)) := by
  rw [List.range_succ_eq_map, listToVal, listToVal_map_nat]

private def permCheckStep (p : BinaryMachine.Program) (cp kp : Nat) (a : Val) : Val :=
  let h := valFst a
  let acc := valFst (valSnd a)
  let ok := valFst acc
  let kU := valFst (valSnd acc)
  let cPrev := valSnd (valSnd acc)
  let kVal := valListLen kU
  let diffC := valPermStepDiff kU kVal cPrev h
  let okStep := valRunBM p cp kp (valEncodeAlgCircuitInt diffC)
  .cons (valAnd (.cons ok okStep)) (.cons (.cons .nil kU) h)

private theorem vp_permCheckStep (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (permCheckStep p cp kp) := by
  let h := vp_fst
  let acc := vp_p2
  let ok := vp_fstOf acc
  let kU := vp_fstOf (vp_sndOf acc)
  let cPrev := vp_sndOf (vp_sndOf acc)
  let kVal := vp_comp vp_valListLen kU
  let diffC := vp_comp vp_valPermStepDiff (vp_pair kU (vp_pair kVal (vp_pair cPrev h)))
  let okStep := vp_comp (vp_valRunBM p cp kp) (vp_comp vp_valEncodeAlgCircuitInt diffC)
  exact vp_pair (vp_comp vp_valAnd (vp_pair ok okStep)) (vp_pair (vp_pair (vp_const .nil) kU) h)

/-- Verify a non-empty encoded sequence `[C₁, ..., C_N]` of integer permanent candidate circuits
against `permBaseDiff (C₁)` and `permStepDiff k (C_k) (C_{k+1})` using `BinaryMachine` `p`. -/
def valCheckPermCerts (p : BinaryMachine.Program) (cp kp : Nat) (cs : Val) : Val :=
  match cs with
  | .nil => .nil
  | .cons c1 rest =>
      let ok0 := valRunBM p cp kp (valEncodeAlgCircuitInt (valPermBaseDiff c1))
      let initAcc := .cons ok0 (.cons (.cons .nil .nil) c1)
      valFst (valFoldAux (permCheckStep p cp kp) rest initAcc .nil)

/-- `valCheckPermCerts` evaluates to `valTrue` on `[C₁, ..., C_N]` (`1 ≤ N`) iff `p` accepts
`permBaseDiff (C₁)` and every `permStepDiff k (C_k) (C_{k+1})` (`1 ≤ k < N`). -/
theorem valCheckPermCerts_eq (p : BinaryMachine.Program) (cp kp : Nat)
    {N : Nat} (hN : 1 ≤ N) (C : (k : Nat) → AlgCircuit ℤ (k * k)) :
    let baseWord := encodeAlgCircuitInt (permBaseDiff (C 1))
    let stepWord := fun k : Nat => encodeAlgCircuitInt (permStepDiff k (C k) (C (k + 1)))
    valCheckPermCerts p cp kp
        (listToVal (fun i => algCircuitToVal (C (i + 1))) (List.range N)) =
      boolToVal ((BinaryMachine.evaluate p baseWord (cp * (baseWord.length + 2) ^ kp) == some true) &&
        ((List.range (N - 1)).all fun i =>
          BinaryMachine.evaluate p (stepWord (i + 1))
            (cp * ((stepWord (i + 1)).length + 2) ^ kp) == some true)) := by
  intro baseWord stepWord
  have hC_congr : ∀ {a b : Nat}, a = b → algCircuitToVal (C a) = algCircuitToVal (C b) := by
    intro a b hab; subst hab; rfl
  have hfold : ∀ (r k : Nat) (_hk : 1 ≤ k) (ok : Bool),
      valFst (valFoldAux (permCheckStep p cp kp)
        (listToVal (fun i => algCircuitToVal (C (k + 1 + i))) (List.range r))
        (.cons (boolToVal ok) (.cons (unaryVal k) (algCircuitToVal (C k)))) .nil) =
      boolToVal (ok && ((List.range r).all fun i =>
        BinaryMachine.evaluate p (stepWord (k + i))
          (cp * ((stepWord (k + i)).length + 2) ^ kp) == some true)) := by
    intro r; induction r with
    | zero => intro k _ ok; simp [List.range_zero, listToVal, valFoldAux, valFst]
    | succ r ih =>
        intro k hk ok
        have hlist : listToVal (fun i => algCircuitToVal (C (k + 1 + i))) (List.range (r + 1)) =
            .cons (algCircuitToVal (C (k + 1)))
              (listToVal (fun i => algCircuitToVal (C (k + 2 + i))) (List.range r)) := by
          rw [listToVal_range_succ]
          congr 1
          clear ih
          induction (List.range r) with
          | nil => rfl
          | cons j jt ihj =>
              simp only [listToVal]
              exact congrArg₂ Val.cons (hC_congr (by omega)) ihj
        rw [hlist]
        change valFst (valFoldAux (permCheckStep p cp kp)
          (listToVal (fun i => algCircuitToVal (C (k + 2 + i))) (List.range r))
          (permCheckStep p cp kp (.cons (algCircuitToVal (C (k + 1)))
            (.cons (.cons (boolToVal ok) (.cons (unaryVal k) (algCircuitToVal (C k)))) .nil))) .nil) = _
        have hstep : permCheckStep p cp kp (.cons (algCircuitToVal (C (k + 1)))
            (.cons (.cons (boolToVal ok) (.cons (unaryVal k) (algCircuitToVal (C k)))) .nil)) =
            .cons (boolToVal (ok && (BinaryMachine.evaluate p (stepWord k)
              (cp * ((stepWord k).length + 2) ^ kp) == some true)))
              (.cons (unaryVal (k + 1)) (algCircuitToVal (C (k + 1)))) := by
          dsimp only [permCheckStep, valFst_cons, valSnd_cons]
          rw [valListLen_eq, valSpineLen_unaryVal, valPermStepDiff_eq hk (C k) (C (k + 1)),
            valEncodeAlgCircuitInt_eq, valRunBM_eq, valAnd_bool]
          simp only [unaryVal, List.replicate_succ, List.length_cons, stepWord]
        rw [hstep, ih (k + 1) (by omega)]
        congr 1
        rw [List.range_succ_eq_map, List.all_cons, List.all_map]
        simp only [Nat.add_zero]
        rw [Bool.and_assoc]
        congr 1
        congr 1
        exact congrArg (List.all (List.range r))
          (funext fun j => by simp only [Function.comp_def, show k + (j + 1) = k + 1 + j by omega])
  have hN_eq : N = (N - 1) + 1 := by omega
  have hrng : listToVal (fun i => algCircuitToVal (C (i + 1))) (List.range N) =
      .cons (algCircuitToVal (C 1))
        (listToVal (fun i => algCircuitToVal (C (1 + 1 + i))) (List.range (N - 1))) := by
    conv_lhs => rw [hN_eq, listToVal_range_succ]
    congr 1
    induction (List.range (N - 1)) with
    | nil => rfl
    | cons j jt ihj =>
        simp only [listToVal]
        exact congrArg₂ Val.cons (hC_congr (by omega)) ihj
  rw [hrng]
  dsimp only [valCheckPermCerts]
  rw [valPermBaseDiff_eq (C 1), valEncodeAlgCircuitInt_eq, valRunBM_eq]
  simpa only [unaryVal, List.replicate_one, List.length_singleton, Nat.add_comm 1 _] using
    hfold (N - 1) 1 le_rfl (BinaryMachine.evaluate p baseWord (cp * (baseWord.length + 2) ^ kp) == some true)

private theorem encSize_permCheckStep_le (p : BinaryMachine.Program) (cp kp : Nat)
    (h ac ct : Val) :
    encSize (permCheckStep p cp kp (.cons h (.cons ac ct))) ≤
      encSize ac + 8 * (encSize h + encSize ct) ^ 1 := by
  dsimp only [permCheckStep, valFst_cons, valSnd_cons]
  have hok : encSize (valAnd (.cons (valFst ac)
      (valRunBM p cp kp (valEncodeAlgCircuitInt (valPermStepDiff (valFst (valSnd ac))
        (valListLen (valFst (valSnd ac))) (valSnd (valSnd ac)) h))))) ≤ 3 :=
    encSize_valAnd_le _
  have hkU : encSize (valFst (valSnd ac)) ≤ encSize ac := by
    cases ac with
    | nil => simp [valFst, valSnd, encSize]
    | cons a b => cases b with
        | nil => simp [valFst, valSnd, encSize]
        | cons _ _ => simp [valFst, valSnd, encSize]; omega
  have hh := encSize_pos h
  have hc := encSize_pos ct
  rw [Nat.pow_one]
  have hsz_cons : ∀ a b c : Val,
      encSize (a.cons ((Val.nil.cons b).cons c)) = encSize a + encSize b + encSize c + 4 := by
    intro a b c; simp [encSize]; omega
  rw [hsz_cons]
  omega

/-- `valCheckPermCerts` is `ValPolyComp`. -/
theorem vp_valCheckPermCerts (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (valCheckPermCerts p cp kp) := by
  have hfold := vp_fold_add (vp_permCheckStep p cp kp) 8 1 (encSize_permCheckStep_le p cp kp)
    vp_snd
    (vp_pair (vp_comp (vp_valRunBM p cp kp)
        (vp_comp vp_valEncodeAlgCircuitInt (vp_comp vp_valPermBaseDiff vp_fst)))
      (vp_pair (vp_const (.cons .nil .nil)) vp_fst))
    (vp_const .nil)
  exact valPolyComp_congr (fun a => by cases a <;> rfl) (vp_ite vp_id (vp_fstOf hfold) (vp_const .nil))

private def valEvalGateModNat (g BU varVals acc : Val) : Val :=
  let tag := valFst g
  let pay := valSnd g
  match tag with
  | .nil => valIntToModPow2 BU (valPow2Nat BU) pay
  | .cons _ t1 =>
      match t1 with
      | .nil => valNatModPow2 BU (valListGetDN varVals pay .nil)
      | .cons _ t2 =>
          let vi := valListGetDN acc (valFst pay) .nil
          let vj := valListGetDN acc (valSnd pay) .nil
          match t2 with
          | .nil => valNatModPow2 BU (valNatAdd (.cons vi vj))
          | .cons _ _ => valNatModPow2 BU (valNatMul (.cons vi vj))

private theorem vp_valEvalGateModNat :
    ValPolyComp (fun a => valEvalGateModNat (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a)))) := by
  have hg := vp_fst
  have hBU := vp_p2
  have hvars := vp_p3
  have hacc := vp_t3
  have htag := vp_fstOf hg
  have hpay := vp_sndOf hg
  have hconst := vp_map3 vp_valIntToModPow2 hBU (vp_comp vp_valPow2Nat hBU) hpay
  have hvar := vp_map2 vp_valNatModPow2 hBU (vp_map3 vp_valListGetDN hvars hpay (vp_const .nil))
  have hvi := vp_map3 vp_valListGetDN hacc (vp_fstOf hpay) (vp_const .nil)
  have hvj := vp_map3 vp_valListGetDN hacc (vp_sndOf hpay) (vp_const .nil)
  have hadd := vp_map2 vp_valNatModPow2 hBU (vp_map2 vp_valNatAdd hvi hvj)
  have hmul := vp_map2 vp_valNatModPow2 hBU (vp_map2 vp_valNatMul hvi hvj)
  have hbin := vp_ite (vp_sndOf (vp_sndOf htag)) hmul hadd
  have hnonconst := vp_ite (vp_sndOf htag) hbin hvar
  refine valPolyComp_congr (fun a => ?_) (vp_ite htag hnonconst hconst)
  dsimp only [valEvalGateModNat]
  simp only [valFst_cons, valSnd_cons]
  cases valFst (valFst a) with
  | nil => rfl
  | cons _ t1 =>
      cases t1 with
      | nil => rfl
      | cons _ t2 => cases t2 <;> rfl

private theorem valEvalGateModNat_bits_and_len (g BU varVals acc : Val) :
    valIsBits (valEvalGateModNat g BU varVals acc) ∧
      valSpineLen (valEvalGateModNat g BU varVals acc) ≤ valSpineLen BU + 1 := by
  dsimp only [valEvalGateModNat]
  cases valFst g with
  | nil =>
      exact valIntToModPow2_bits_and_len BU (valPow2Nat BU) (valSnd g) (valPow2Nat_bits_and_len BU).2
  | cons _ t1 =>
      cases t1 with
      | nil =>
          have h := valNatModPow2_bits_and_len BU (valListGetDN varVals (valSnd g) .nil)
          exact ⟨h.1, Nat.le_trans h.2 (Nat.le_succ _)⟩
      | cons _ t2 =>
          cases t2 with
          | nil =>
              have h := valNatModPow2_bits_and_len BU
                (valNatAdd (.cons (valListGetDN acc (valFst (valSnd g)) .nil)
                  (valListGetDN acc (valSnd (valSnd g)) .nil)))
              exact ⟨h.1, Nat.le_trans h.2 (Nat.le_succ _)⟩
          | cons _ _ =>
              have h := valNatModPow2_bits_and_len BU
                (valNatMul (.cons (valListGetDN acc (valFst (valSnd g)) .nil)
                  (valListGetDN acc (valSnd (valSnd g)) .nil)))
              exact ⟨h.1, Nat.le_trans h.2 (Nat.le_succ _)⟩

private def evalGateModStep (a : Val) : Val :=
  let g := valFst a
  let acc := valFst (valSnd a)
  let ctx := valSnd (valSnd a)
  let BU := valFst ctx
  let varVals := valSnd ctx
  let v := valEvalGateModNat g BU varVals acc
  valAppend acc (.cons v .nil)

/-- Evaluate an encoded integer circuit `cVal = algCircuitToVal C` modulo `2 ^ B`
(`BU = unaryVal B`) on encoded inputs `varVals = listToVal natToVal (List.ofFn varMod)`. -/
def valEvalCircuitModNat (BU cVal varVals : Val) : Val :=
  let gs := valFst (valSnd cVal)
  let out := valSnd (valSnd cVal)
  let vals := valFoldAux evalGateModStep gs .nil (.cons BU varVals)
  valListGetDN vals out .nil

/-- `valEvalCircuitModNat` matches `evalCircuitModNat (2 ^ B) C varMod`. -/
theorem valEvalCircuitModNat_eq (B : Nat) {n : Nat} (C : AlgCircuit ℤ n)
    (varMod : Fin n → Nat) :
    valEvalCircuitModNat (unaryVal B) (algCircuitToVal C)
        (listToVal natToVal (List.ofFn varMod)) =
      natToVal (evalCircuitModNat (2 ^ B) C varMod) := by
  have hvarLen : (List.ofFn varMod).length = n := List.length_ofFn
  have hgate : ∀ (vals : List Nat) (g : AlgGate ℤ n),
      valEvalGateModNat (algGateToVal g) (unaryVal B)
          (listToVal natToVal (List.ofFn varMod)) (listToVal natToVal vals) =
        natToVal (evalGateModNat (2 ^ B) varMod vals g) := by
    intro vals g
    cases g with
    | const c =>
        dsimp only [valEvalGateModNat, algGateToVal, evalGateModNat, valFst, valSnd]
        rw [valPow2Nat_unary B, valIntToModPow2_spec B c]
    | var v =>
        dsimp only [valEvalGateModNat, algGateToVal, evalGateModNat, valFst, valSnd]
        rw [← natToVal_zero, valListGetDN_list natToVal (List.ofFn varMod) v.val 0,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [v.isLt, valNatModPow2_nat]
    | add i j =>
        dsimp only [valEvalGateModNat, algGateToVal, evalGateModNat, valFst, valSnd]
        rw [← natToVal_zero, valListGetDN_list natToVal vals i 0,
          valListGetDN_list natToVal vals j 0, valNatAdd_nat, valNatModPow2_nat]
    | mul i j =>
        dsimp only [valEvalGateModNat, algGateToVal, evalGateModNat, valFst, valSnd]
        rw [← natToVal_zero, valListGetDN_list natToVal vals i 0,
          valListGetDN_list natToVal vals j 0, valNatMul_nat, valNatModPow2_nat]
  have hgates : ∀ (gs : List (AlgGate ℤ n)) (vals : List Nat),
      valFoldAux evalGateModStep (listToVal algGateToVal gs) (listToVal natToVal vals)
          (.cons (unaryVal B) (listToVal natToVal (List.ofFn varMod))) =
        listToVal natToVal (evalGatesModNat (2 ^ B) varMod vals gs) := by
    intro gs; induction gs with
    | nil => intro vals; rfl
    | cons g gs ih =>
        intro vals
        change valFoldAux evalGateModStep (listToVal algGateToVal gs)
          (evalGateModStep (.cons (algGateToVal g) (.cons (listToVal natToVal vals)
            (.cons (unaryVal B) (listToVal natToVal (List.ofFn varMod)))))) _ = _
        have hstep : evalGateModStep (.cons (algGateToVal g) (.cons (listToVal natToVal vals)
            (.cons (unaryVal B) (listToVal natToVal (List.ofFn varMod))))) =
            listToVal natToVal (vals ++ [evalGateModNat (2 ^ B) varMod vals g]) := by
          dsimp only [evalGateModStep, valFst_cons, valSnd_cons]
          rw [hgate vals g, show Val.cons (natToVal (evalGateModNat (2 ^ B) varMod vals g)) .nil =
            listToVal natToVal [evalGateModNat (2 ^ B) varMod vals g] from rfl,
            valAppend_list]
        rw [hstep, ih]
        rfl
  dsimp only [valEvalCircuitModNat, algCircuitToVal, evalCircuitModNat, valFst_cons, valSnd_cons]
  have hgates0 := hgates C.gates []
  dsimp only [listToVal] at hgates0
  rw [hgates0, ← natToVal_zero, valListGetDN_list]

/-- `valEvalCircuitModNat` is `ValPolyComp` on triples `.cons BU (.cons cVal varVals)`. -/
theorem vp_valEvalCircuitModNat :
    ValPolyComp (fun a => valEvalCircuitModNat (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hstep : ValPolyComp evalGateModStep :=
    vp_map2 vp_valAppend vp_p2
      (vp_pair (vp_map4 vp_valEvalGateModNat vp_fst (vp_fstOf vp_t2) (vp_sndOf vp_t2) vp_p2) (vp_const .nil))
  have hbd : ∀ h ac ct : Val,
      encSize (evalGateModStep (.cons h (.cons ac ct))) ≤
        encSize ac + 9 * (encSize h + encSize ct) ^ 1 := by
    intro h ac ct
    dsimp only [evalGateModStep, valFst_cons, valSnd_cons]
    have hbl := valEvalGateModNat_bits_and_len h (valFst ct) (valSnd ct) ac
    have hszv := encSize_of_valIsBits hbl.1
    have hbu_le : valSpineLen (valFst ct) ≤ encSize ct := by
      have hs := valSpineLen_le_encSize (valFst ct)
      have hf : encSize (valFst ct) ≤ encSize ct := by
        cases ct with | nil => simp [valFst, encSize] | cons x y => simp [valFst, encSize]; omega
      omega
    have happ := encSize_valAppend_le ac (.cons (valEvalGateModNat h (valFst ct) (valSnd ct) ac) .nil)
    have hh := encSize_pos h
    have hc := encSize_pos ct
    have hcons : encSize (.cons (valEvalGateModNat h (valFst ct) (valSnd ct) ac) .nil) =
        encSize (valEvalGateModNat h (valFst ct) (valSnd ct) ac) + 2 := by
      simp [encSize]; omega
    rw [Nat.pow_one]
    have hfin : encSize (valAppend ac (.cons (valEvalGateModNat h (valFst ct) (valSnd ct) ac) .nil)) ≤
        encSize ac + (4 * encSize ct + 9) := by omega
    have hmul : 4 * encSize ct + 9 ≤ 9 * (encSize h + encSize ct) := by omega
    omega
  have hfold := vp_fold_add hstep 9 1 hbd
    (vp_fstOf (vp_sndOf vp_p2)) (vp_const .nil) (vp_pair vp_fst vp_t2)
  exact vp_map3 vp_valListGetDN hfold (vp_sndOf (vp_sndOf vp_p2)) (vp_const .nil)

end PermCertAndModEval

section AlgCircuitSanitize

/-- Clamp wire references of `g : AlgGate ℤ m` strictly below `idx` (shifting by `+1`), mapping
out-of-range wires to the prepended constant `0` wire `0`. -/
def sanitizeAlgGate {m : Nat} (idx : Nat) : AlgGate ℤ m → AlgGate ℤ m
  | .const c => .const c
  | .var v => .var v
  | .add i j => .add (if i < idx then i + 1 else 0) (if j < idx then j + 1 else 0)
  | .mul i j => .mul (if i < idx then i + 1 else 0) (if j < idx then j + 1 else 0)

/-- Sequentially sanitize a gate list starting at original wire index `idx`. -/
def sanitizeAlgGates {m : Nat} (idx : Nat) : List (AlgGate ℤ m) → List (AlgGate ℤ m)
  | [] => []
  | g :: gs => sanitizeAlgGate idx g :: sanitizeAlgGates (idx + 1) gs

/-- Sanitize `C : AlgCircuit ℤ m` by prepending `.const 0` at wire `0` and clamping all internal
wires and `C.out` into `0..C.gates.length` without changing `evalHom` or `HasUnitConstGates`. -/
def sanitizeAlgCircuit {m : Nat} (C : AlgCircuit ℤ m) : AlgCircuit ℤ m :=
  { gates := .const 0 :: sanitizeAlgGates 0 C.gates
    out := if C.out < C.gates.length then C.out + 1 else 0 }

private theorem evalAlgGates_length {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cm : R → S) (vm : Fin n → S) :
    ∀ (vals : List S) (gs : List (AlgGate R n)),
      (evalAlgGates cm vm vals gs).length = vals.length + gs.length := by
  intro vals gs; induction gs generalizing vals with
  | nil => simp [evalAlgGates]
  | cons g gs ih =>
      simp only [evalAlgGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `(sanitizeAlgCircuit C).evalHom ι x = C.evalHom ι x` over every ring homomorphism `ι`. -/
theorem sanitizeAlgCircuit_evalHom {m : Nat} {S : Type} [CommRing S] (ι : ℤ →+* S)
    (C : AlgCircuit ℤ m) (x : Fin m → S) :
    (sanitizeAlgCircuit C).evalHom ι x = C.evalHom ι x := by
  have hinv : ∀ (gs : List (AlgGate ℤ m)) (vals : List S),
      evalAlgGates ι x (0 :: vals) (sanitizeAlgGates vals.length gs) =
        0 :: evalAlgGates ι x vals gs := by
    intro gs; induction gs with
    | nil => intro vals; rfl
    | cons g gs ih =>
        intro vals
        have hgate : evalAlgGate ι x (0 :: vals) (sanitizeAlgGate vals.length g) =
            evalAlgGate ι x vals g := by
          have hget : ∀ i : Nat,
              (0 :: vals).getD (if i < vals.length then i + 1 else 0) 0 = vals.getD i 0 := by
            intro i
            by_cases hi : i < vals.length
            · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                Option.getD_some, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
          cases g with
          | const _ => rfl
          | var _ => rfl
          | add i j => simp only [evalAlgGate, sanitizeAlgGate, hget i, hget j]
          | mul i j => simp only [evalAlgGate, sanitizeAlgGate, hget i, hget j]
        dsimp only [sanitizeAlgGates, evalAlgGates]
        rw [hgate]
        have hlen : (vals ++ [evalAlgGate ι x vals g]).length = vals.length + 1 := by simp
        rw [show (0 :: vals) ++ [evalAlgGate ι x vals g] =
            0 :: (vals ++ [evalAlgGate ι x vals g]) from rfl]
        rw [← hlen]
        exact ih (vals ++ [evalAlgGate ι x vals g])
  dsimp only [AlgCircuit.evalHom, sanitizeAlgCircuit]
  change (evalAlgGates ι x [ι 0] (sanitizeAlgGates 0 C.gates)).getD
    (if C.out < C.gates.length then C.out + 1 else 0) 0 = _
  rw [map_zero]
  have h0 := hinv C.gates []
  simp only [List.length_nil] at h0
  rw [h0]
  have hlen : (evalAlgGates ι x [] C.gates).length = C.gates.length := by
    rw [evalAlgGates_length]; simp
  by_cases ho : C.out < C.gates.length
  · simp [ho, List.getD_eq_getElem?_getD]
  · simp only [ho, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, List.getElem?_eq_none (by omega : (evalAlgGates ι x [] C.gates).length ≤ C.out),
      Option.getD_none]

/-- `sanitizeAlgCircuit C` preserves `HasUnitConstGates`. -/
theorem sanitizeAlgCircuit_unitConst {m : Nat} {C : AlgCircuit ℤ m}
    (hu : HasUnitConstGates C) : HasUnitConstGates (sanitizeAlgCircuit C) := by
  have hgen : ∀ (idx : Nat) (gs : List (AlgGate ℤ m)),
      (∀ c : ℤ, AlgGate.const c ∈ gs → c = -1 ∨ c = 0 ∨ c = 1) →
      ∀ c : ℤ, AlgGate.const c ∈ sanitizeAlgGates idx gs → c = -1 ∨ c = 0 ∨ c = 1 := by
    intro idx gs hgs c hc
    induction gs generalizing idx with
    | nil => simp [sanitizeAlgGates] at hc
    | cons g gs ih =>
        simp only [sanitizeAlgGates, List.mem_cons] at hc
        rcases hc with heq | hmem
        · cases g with
          | const c' =>
              simp only [sanitizeAlgGate, AlgGate.const.injEq] at heq
              subst heq
              exact hgs c (List.mem_cons_self)
          | var _ => simp [sanitizeAlgGate] at heq
          | add _ _ => simp [sanitizeAlgGate] at heq
          | mul _ _ => simp [sanitizeAlgGate] at heq
        · exact ih (idx + 1) (fun c' h' => hgs c' (List.mem_cons_of_mem _ h')) hmem
  intro c hc
  simp only [sanitizeAlgCircuit, List.mem_cons] at hc
  rcases hc with h0 | hmem
  · exact Or.inr (Or.inl (by cases h0; rfl))
  · exact hgen 0 C.gates hu c hmem

/-- Encoded bit-length bound for `encodeAlgCircuitInt (sanitizeAlgCircuit C)` whenever
`HasUnitConstGates C`. -/
theorem sanitizeAlgCircuit_encode_length_le {m : Nat} (C : AlgCircuit ℤ m)
    (hu : HasUnitConstGates C) :
    (encodeAlgCircuitInt (sanitizeAlgCircuit C)).length ≤ 8 * (C.size + m + 2) ^ 2 := by
  have hnatLen : ∀ k : Nat, (encodeNatBin k).length ≤ 2 * k + 2 := by
    intro k
    simp only [encodeNatBin, List.length_append, unary_length]
    have h1 := natToBits_length_le k
    omega
  have hconstIntLen : ∀ c : ℤ, c = -1 ∨ c = 0 ∨ c = 1 → (encodeIntBin c).length ≤ 8 := by
    intro c hc
    have habs : c.natAbs ≤ 1 := by rcases hc with rfl | rfl | rfl <;> decide
    have hn := hnatLen c.natAbs
    simp only [encodeIntBin, List.length_cons]
    omega
  have hgateLen : ∀ {B : Nat} (g : AlgGate ℤ m),
      (match g with
        | .const c => c = -1 ∨ c = 0 ∨ c = 1
        | .var _ => True
        | .add i j => i ≤ B ∧ j ≤ B
        | .mul i j => i ≤ B ∧ j ≤ B) →
      (encodeAlgGateInt g).length ≤ 4 * B + 2 * m + 10 := by
    intro B g hg
    cases g with
    | const c =>
        dsimp only at hg
        have hc := hconstIntLen c hg
        simp only [encodeAlgGateInt, List.length_append, List.length_cons, List.length_nil]
        omega
    | var v =>
        simp only [encodeAlgGateInt, List.length_append, List.length_cons, List.length_nil]
        have := hnatLen v.val
        have := v.isLt
        omega
    | add i j =>
        dsimp only at hg
        simp only [encodeAlgGateInt, List.length_append, List.length_cons, List.length_nil]
        have := hnatLen i; have := hnatLen j; omega
    | mul i j =>
        dsimp only at hg
        simp only [encodeAlgGateInt, List.length_append, List.length_cons, List.length_nil]
        have := hnatLen i; have := hnatLen j; omega
  have hgsLen : ∀ (idx : Nat) (gs : List (AlgGate ℤ m)),
      (∀ c : ℤ, AlgGate.const c ∈ gs → c = -1 ∨ c = 0 ∨ c = 1) →
      ((sanitizeAlgGates idx gs).flatMap encodeAlgGateInt).length ≤
        gs.length * (4 * (idx + gs.length) + 2 * m + 10) := by
    intro idx gs hgs
    induction gs generalizing idx with
    | nil => simp [sanitizeAlgGates]
    | cons g gs ih =>
        have hg_ok : match sanitizeAlgGate idx g with
            | .const c => c = -1 ∨ c = 0 ∨ c = 1
            | .var _ => True
            | .add i j => i ≤ idx + (g :: gs).length ∧ j ≤ idx + (g :: gs).length
            | .mul i j => i ≤ idx + (g :: gs).length ∧ j ≤ idx + (g :: gs).length := by
          cases g with
          | const c => exact hgs c List.mem_cons_self
          | var _ => trivial
          | add i j => dsimp only [sanitizeAlgGate]; split_ifs <;> simp <;> omega
          | mul i j => dsimp only [sanitizeAlgGate]; split_ifs <;> simp <;> omega
        have hl1 := hgateLen (sanitizeAlgGate idx g) hg_ok
        have hl2 := ih (idx + 1) (fun c' h' => hgs c' (List.mem_cons_of_mem _ h'))
        simp only [sanitizeAlgGates, List.flatMap_cons, List.length_append, List.length_cons] at hl1 ⊢
        rw [show idx + 1 + gs.length = idx + (gs.length + 1) by omega] at hl2
        rw [Nat.succ_mul]
        omega
  dsimp only [encodeAlgCircuitInt, sanitizeAlgCircuit]
  simp only [List.length_append, List.flatMap_cons]
  have h0len : (encodeAlgGateInt (n := m) (.const 0)).length ≤ 10 := by
    have := hconstIntLen 0 (Or.inr (Or.inl rfl))
    simp only [encodeAlgGateInt, List.length_append, List.length_cons, List.length_nil]
    omega
  have htail := hgsLen 0 C.gates hu
  have hglen : (AlgGate.const (R := ℤ) (n := m) 0 :: sanitizeAlgGates 0 C.gates).length = C.size := by
    have hsan_len : ∀ idx (gs : List (AlgGate ℤ m)), (sanitizeAlgGates idx gs).length = gs.length := by
      intro idx gs; induction gs generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [sanitizeAlgGates, ih]
    simp [AlgCircuit.size, hsan_len]
  have hnm := hnatLen m
  have hns := hnatLen (AlgGate.const (R := ℤ) (n := m) 0 :: sanitizeAlgGates 0 C.gates).length
  have hno := hnatLen (if C.out < C.gates.length then C.out + 1 else 0)
  have ho_le : (if C.out < C.gates.length then C.out + 1 else 0) ≤ C.size := by
    split_ifs <;> simp [AlgCircuit.size]
    omega
  have hsz_eq : C.gates.length + 1 = C.size := rfl
  nlinarith

end AlgCircuitSanitize

section UnSatPitVerifier

private def valFormulaDimU (nU phiVal : Val) : Val :=
  let mU := valReplicateBy phiVal .nil
  let sU := valAppend (valUnaryMulConst 6 mU)
    (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))))
  let nM1U := valAppend nU (valAppend mU (.cons .nil .nil))
  let b0U := valUnaryMul sU nM1U
  valAppend b0U (valUnaryMulConst 12 mU)

private theorem vp_valFormulaDimU :
    ValPolyComp (fun p => valFormulaDimU (valFst p) (valSnd p)) := by
  have hmU := vp_map2 vp_valReplicateBy vp_snd (vp_const .nil)
  have hsU := vp_map2 vp_valAppend (vp_comp (vp_valUnaryMulConst 6) vp_fst)
    (vp_const (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil))))))
  have hnM1U := vp_map2 vp_valAppend (vp_fstOf vp_snd)
    (vp_map2 vp_valAppend vp_fst (vp_const (.cons .nil .nil)))
  have hb0U := vp_map2 vp_valUnaryMul hsU hnM1U
  have hbody := vp_map2 vp_valAppend hb0U (vp_comp (vp_valUnaryMulConst 12) vp_fst)
  exact valPolyComp_congr (fun p => rfl) (vp_let hmU hbody)

private theorem valFormulaDimU_spine {n : Nat} (f : Formula n) :
    valSpineLen (valFormulaDimU (unaryVal (formula3CNFVars f))
      (let dagVal := valCompileFormulaDAG (natToVal n) (formulaToVal f)
       valDagTo3CNF (natToVal n) (valFst dagVal) (valSnd dagVal))) =
      valiantDim (formula3CNFVars f) (formulaTo3CNF f).length := by
  dsimp only
  rw [valCompileFormulaDAG_eq f, valFst_cons, valSnd_cons, valDagTo3CNF_eq]
  dsimp only [valFormulaDimU, valiantDim, valiantBaseDim, blockDim, trackLen]
  simp only [valSpineLen_valAppend, valUnaryMul_spine, valUnaryMulConst_spine,
    valReplicateBy_nil, valSpineLen_listToVal, valSpineLen_unaryVal, valSpineLen]
  have hs : ∀ K r, stageDim K r = K + 4 * r := fun K r => by
    induction r with | zero => rfl | succ t ht => dsimp [stageDim]; omega
  have hlen : (dagTo3CNF n (compileFormulaDAG [] f).1 (compileFormulaDAG [] f).2).length =
      (formulaTo3CNF f).length := rfl
  rw [hs, hlen]
  ring

private def valFormulaValiantData (nf : Val) : Val :=
  let nVal := valFst nf
  let nU := valFst (valSnd nf)
  let fVal := valSnd (valSnd nf)
  let dag := valCompileFormulaDAG nVal fVal
  let bGs := valFst dag
  let bOut := valSnd dag
  let phiVal := valDagTo3CNF nVal bGs bOut
  let mU := valAppend nU (valAppend (valReplicateBy bGs .nil) (.cons .nil .nil))
  let mVal := valNatAdd (.cons nVal (valNatAdd (.cons (valListLen bGs) (natToVal 1))))
  let nDimU := valReplicateBy (valFormulaDimU mU phiVal) .nil
  .cons phiVal (.cons mU (.cons mVal nDimU))

private theorem vp_valFormulaValiantData : ValPolyComp valFormulaValiantData := by
  have hdag := vp_map2 vp_valCompileFormulaDAG vp_fst (vp_sndOf vp_snd)
  have hbGs := vp_fstOf vp_fst
  have hbOut := vp_sndOf vp_fst
  have hnVal := vp_fstOf vp_snd
  have hnU := vp_fstOf (vp_sndOf vp_snd)
  have hphi := vp_map3 vp_valDagTo3CNF hnVal hbGs hbOut
  have hmU := vp_map2 vp_valAppend hnU
    (vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy hbGs (vp_const .nil)) (vp_const (.cons .nil .nil)))
  have hmVal := vp_map2 vp_valNatAdd hnVal
    (vp_map2 vp_valNatAdd (vp_comp vp_valListLen hbGs) (vp_const (natToVal 1)))
  have hnDimU := vp_map2 vp_valReplicateBy (vp_map2 vp_valFormulaDimU hmU hphi) (vp_const .nil)
  exact valPolyComp_congr (fun a => rfl) (vp_let hdag (vp_pair hphi (vp_pair hmU (vp_pair hmVal hnDimU))))

private theorem valFormulaValiantData_eq {n : Nat} (f : Formula n) :
    let m := formula3CNFVars f
    let Φ := formulaTo3CNF f
    let N := valiantDim m Φ.length
    valFormulaValiantData (.cons (natToVal n) (.cons (unaryVal n) (formulaToVal f))) =
      .cons (let dagVal := valCompileFormulaDAG (natToVal n) (formulaToVal f)
             valDagTo3CNF (natToVal n) (valFst dagVal) (valSnd dagVal))
        (.cons (unaryVal m) (.cons (natToVal m) (unaryVal N))) := by
  intro m Φ N
  have hdim := valFormulaDimU_spine f
  dsimp only [valFormulaValiantData, valFst_cons, valSnd_cons]
  rw [valCompileFormulaDAG_eq f]
  dsimp only [valFst_cons, valSnd_cons]
  rw [valReplicateBy_nil, valListLen_list, valSpineLen_listToVal,
    show (.cons .nil .nil : Val) = unaryVal 1 from rfl,
    valAppend_unary, valAppend_unary, valNatAdd_nat, valNatAdd_nat, valReplicateBy_nil,
    show n + ((compileFormulaDAG [] f).1.length + 1) = m from by
      simp [m, formula3CNFVars]; omega]
  dsimp only at hdim
  rw [valCompileFormulaDAG_eq f, valFst_cons, valSnd_cons] at hdim
  rw [hdim]

private def valUnSatPitInner (p : BinaryMachine.Program) (cp kp : Nat) (a : Val) : Val :=
  let cs := valFst a
  let vd := valFst (valSnd a)
  let phiVal := valFst vd
  let mU := valFst (valSnd vd)
  let mVal := valFst (valSnd (valSnd vd))
  let nDimU := valSnd (valSnd (valSnd vd))
  let okCerts := valCheckPermCerts p cp kp cs
  let n2U := valUnaryMul nDimU nDimU
  let bU := valReplicateBy
    (valAppend n2U (valAppend (valUnaryMulConst 2 nDimU) (.cons .nil .nil))) .nil
  let varVals := valValiantVarMod mU mVal phiVal
  let cN := valFst (valRev cs)
  let res := valEvalCircuitModNat bU cN varVals
  valAnd (.cons okCerts (valNot res))

private theorem vp_valUnSatPitInner (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (valUnSatPitInner p cp kp) := by
  have hcs := vp_fst
  have hvd := vp_p2
  have hphi := vp_fstOf hvd
  have hmU := vp_fstOf (vp_sndOf hvd)
  have hmVal := vp_fstOf (vp_sndOf (vp_sndOf hvd))
  have hnDimU := vp_sndOf (vp_sndOf (vp_sndOf hvd))
  have hok := vp_comp (vp_valCheckPermCerts p cp kp) hcs
  have hbU := vp_map2 vp_valReplicateBy
    (vp_map2 vp_valAppend (vp_map2 vp_valUnaryMul hnDimU hnDimU)
      (vp_map2 vp_valAppend (vp_comp (vp_valUnaryMulConst 2) hnDimU) (vp_const (.cons .nil .nil))))
    (vp_const .nil)
  have hvar := vp_map3 vp_valValiantVarMod hmU hmVal hphi
  have hcN := vp_comp vp_fst (vp_comp vp_valRev hcs)
  have hres := vp_map3 vp_valEvalCircuitModNat hbU hcN hvar
  have hcomb := vp_comp vp_valAnd (vp_pair hok (vp_comp vp_valNot hres))
  exact valPolyComp_congr (fun _ => rfl) hcomb

private def valUnSatPitMid (p : BinaryMachine.Program) (cp kp : Nat) (a : Val) : Val :=
  let nf := valFst a
  let xy := valFst (valSnd a)
  let vd := valFormulaValiantData nf
  let nDimU := valSnd (valSnd (valSnd vd))
  match valDecodeAlgCircuitsSeq nDimU (valSnd xy) with
  | .nil => .nil
  | .cons _ cs => valUnSatPitInner p cp kp (.cons cs (.cons vd a))

private theorem vp_valUnSatPitMid (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (valUnSatPitMid p cp kp) := by
  have hvd := vp_comp vp_valFormulaValiantData vp_fst
  have hnd := vp_sndOf (vp_sndOf (vp_sndOf vp_fst))
  have hu := vp_sndOf (vp_fstOf (vp_sndOf vp_snd))
  have hdec := vp_map2 vp_valDecodeAlgCircuitsSeq hnd hu
  have hmid := vp_let hvd (vp_opt_bind hdec (vp_valUnSatPitInner p cp kp))
  refine valPolyComp_congr (fun a => ?_) hmid
  dsimp only [valUnSatPitMid]
  simp only [valFst_cons, valSnd_cons]
  cases valDecodeAlgCircuitsSeq (valSnd (valSnd (valSnd (valFormulaValiantData (valFst a)))))
      (valSnd (valFst (valSnd a))) with
  | nil => rfl
  | cons _ cs => rfl

private def valUnSatPitOuter (p : BinaryMachine.Program) (cp kp : Nat) (a : Val) : Val :=
  let xy := valFst a
  match valDecodeFormula (valFst xy) with
  | .nil => .nil
  | .cons _ nf => valUnSatPitMid p cp kp (.cons nf a)

private theorem vp_valUnSatPitOuter (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (valUnSatPitOuter p cp kp) := by
  have houter := vp_opt_bind (vp_comp vp_valDecodeFormula (vp_fstOf vp_fst)) (vp_valUnSatPitMid p cp kp)
  refine valPolyComp_congr (fun a => ?_) houter
  dsimp only [valUnSatPitOuter]
  cases valDecodeFormula (valFst (valFst a)) with
  | nil => rfl
  | cons _ nf => rfl

/-- Combined `ValPolyComp` predicate verifying a `(x, u)` certificate against `p` (`circuitPITLang`)
for `unSatWord x`: decodes `x ↦ f`, compiles `formulaTo3CNF f`, decodes `(C₁, …, C_N)`, checks
`permBaseDiff` and `permStepDiff` with `valRunBM p cp kp`, computes Valiant's modular matrix entries,
and evaluates `C_N` modulo `2 ^ (N^2 + 2N + 1)` expecting `0`. -/
def valUnSatPitVerifier (p : BinaryMachine.Program) (cp kp : Nat) (pkt : Val) : Val :=
  match valUnpackPairProof pkt with
  | .nil => .nil
  | .cons _ xy => valUnSatPitOuter p cp kp (.cons xy pkt)

private def decodeCircuitsOpt (N : Nat) (u : SATCertificate.Word) :
    Option ((k : Nat) → AlgCircuit ℤ (k * k)) :=
  match h : decodeAlgCircuitsWord 1 N u with
  | none => none
  | some cs => some (extractCircuitsFamily N cs (by
      have hs := decodeAlgCircuitsWord_spec 1 N u h
      exact ⟨hs.1, fun i hi => by rw [hs.2 i hi, Nat.add_comm 1 i]⟩))

private theorem decodeCircuitsOpt_none {N : Nat} {u : SATCertificate.Word}
    (h : decodeAlgCircuitsWord 1 N u = none) :
    decodeCircuitsOpt N u = none := by
  dsimp only [decodeCircuitsOpt]
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

private theorem decodeCircuitsOpt_some {N : Nat} {u : SATCertificate.Word}
    {cs : List ((m : Nat) × AlgCircuit ℤ m)}
    (h : decodeAlgCircuitsWord 1 N u = some cs) :
    ∃ hspec : cs.length = N ∧ ∀ i (hi : i < cs.length), cs[i].1 = (i + 1) * (i + 1),
      decodeCircuitsOpt N u = some (extractCircuitsFamily N cs hspec) := by
  have hs := decodeAlgCircuitsWord_spec 1 N u h
  refine ⟨⟨hs.1, fun i hi => by rw [hs.2 i hi, Nat.add_comm 1 i]⟩, ?_⟩
  dsimp only [decodeCircuitsOpt]
  split
  · next h' => rw [h] at h'; cases h'
  · next cs' h' =>
      have hcs : cs' = cs := Option.some.inj (h'.symm.trans h)
      subst hcs
      rfl

/-- Pure word-level predicate matching `valUnSatPitVerifier p cp kp (wordToVal pkt)`. -/
def unSatPitCheckWord (p : BinaryMachine.Program) (cp kp : Nat) (pkt : SATCertificate.Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (x, u) =>
      match decodeFormula x with
      | none => false
      | some ⟨_, f⟩ =>
          let m := formula3CNFVars f
          let Φ := formulaTo3CNF f
          let N := valiantDim m Φ.length
          let M := 2 ^ (N * N + 2 * N + 1)
          match decodeCircuitsOpt N u with
          | none => false
          | some C =>
              let baseW := encodeAlgCircuitInt (permBaseDiff (C 1))
              let stepW := fun k => encodeAlgCircuitInt (permStepDiff k (C k) (C (k + 1)))
              let okBase := BinaryMachine.evaluate p baseW (cp * (baseW.length + 2) ^ kp) == some true
              let okSteps := (List.range (N - 1)).all fun i =>
                BinaryMachine.evaluate p (stepW (i + 1))
                  (cp * ((stepW (i + 1)).length + 2) ^ kp) == some true
              let varMod : Fin (N * N) → Nat := fun idx => intToModNat M (flatMat (valiantMatrix Φ) idx)
              let okZero := evalCircuitModNat M (C N) varMod == 0
              okBase && okSteps && okZero

/-- `valUnSatPitVerifier p cp kp (wordToVal pkt)` agrees exactly with `unSatPitCheckWord p cp kp pkt`. -/
theorem valUnSatPitVerifier_word (p : BinaryMachine.Program) (cp kp : Nat)
    (pkt : SATCertificate.Word) :
    valUnSatPitVerifier p cp kp (wordToVal pkt) =
      boolToVal (unSatPitCheckWord p cp kp pkt) := by
  dsimp only [valUnSatPitVerifier, unSatPitCheckWord]
  rw [valUnpackPairProof_word]
  cases hunp : unpackPairProof pkt with
  | none => rfl
  | some xy =>
      rcases xy with ⟨x, u⟩
      dsimp only [optToVal, valUnSatPitOuter, valFst_cons, valSnd_cons]
      rw [valDecodeFormula_word]
      cases hfor : decodeFormula x with
      | none => rfl
      | some nf =>
          rcases nf with ⟨n, f⟩
          dsimp only [optToVal, valUnSatPitMid, valFst_cons, valSnd_cons]
          rw [valFormulaValiantData_eq f]
          dsimp only [valFst_cons, valSnd_cons]
          set m := formula3CNFVars f
          set Φ := formulaTo3CNF f
          set N := valiantDim m Φ.length
          set M := 2 ^ (N * N + 2 * N + 1)
          rw [valDecodeAlgCircuitsSeq_word N u]
          cases hdec : decodeAlgCircuitsWord 1 N u with
          | none => rw [decodeCircuitsOpt_none hdec]; rfl
          | some cs =>
              obtain ⟨hspec, hopt⟩ := decodeCircuitsOpt_some hdec
              rw [hopt]
              dsimp only [optToVal, valUnSatPitInner, valFst_cons, valSnd_cons]
              let C := extractCircuitsFamily N cs hspec
              have hC_eq := extractCircuitsFamily_eq N cs hspec
              rw [hC_eq]
              have hN1 : 1 ≤ N := one_le_valiantDim m Φ.length
              have hchk := valCheckPermCerts_eq p cp kp hN1 C
              dsimp only at hchk
              have hm0 : 0 < m := by simp [m, formula3CNFVars]
              have hvar : valValiantVarMod (unaryVal m) (natToVal m)
                  (let dagVal := valCompileFormulaDAG (natToVal n) (formulaToVal f)
                   valDagTo3CNF (natToVal n) (valFst dagVal) (valSnd dagVal)) =
                  listToVal natToVal (List.ofFn fun idx : Fin (N * N) =>
                    intToModNat M (flatMat (valiantMatrix Φ) idx)) := by
                dsimp only
                rw [valCompileFormulaDAG_eq f, valFst_cons, valSnd_cons, valDagTo3CNF_eq]
                exact valValiantVarMod_eq hm0 Φ
              have hbU : valReplicateBy (valAppend (valUnaryMul (unaryVal N) (unaryVal N))
                  (valAppend (valUnaryMulConst 2 (unaryVal N)) (.cons .nil .nil))) .nil =
                  unaryVal (N * N + 2 * N + 1) := by
                rw [valReplicateBy_nil, valSpineLen_valAppend, valUnaryMul_spine,
                  valSpineLen_valAppend, valUnaryMulConst_spine, valSpineLen_unaryVal]
                simp only [valSpineLen]
                rw [show 2 * N + (1 + 0) = 2 * N + 1 by omega, ← Nat.add_assoc]
              have hcN : valFst (valRev (listToVal (fun i => algCircuitToVal (C (i + 1))) (List.range N))) =
                  algCircuitToVal (C N) := by
                have hN_eq : N = (N - 1) + 1 := by omega
                have hC_congr : ∀ {a b : Nat}, a = b → algCircuitToVal (C a) = algCircuitToVal (C b) := by
                  intro a b hab; subst hab; rfl
                rw [valRev_list, show (List.range N).reverse = (N - 1) :: (List.range (N - 1)).reverse from by
                  conv_lhs => rw [hN_eq, List.range_succ, List.reverse_append]
                  simp]
                simp only [listToVal, valFst_cons]
                exact hC_congr (by omega)
              have hnot : ∀ k : Nat, valNot (natToVal k) = boolToVal (k == 0) := by
                intro k; cases k with
                | zero => rw [natToVal_zero]; rfl
                | succ k =>
                    have hne : natToVal (k + 1) ≠ .nil := by
                      have hb := natBits_pos (Nat.succ_pos k)
                      simp [natToVal, hb, wordToVal]
                    cases hv : natToVal (k + 1) with
                    | nil => exact absurd hv hne
                    | cons _ _ => simp [valNot, boolToVal]
              have hev := valEvalCircuitModNat_eq (N * N + 2 * N + 1) (C N)
                (fun idx => intToModNat M (flatMat (valiantMatrix Φ) idx))
              rw [hchk, hbU, hvar, hcN, hev, hnot, valAnd_bool]

/-- `valUnSatPitVerifier p cp kp` is `ValPolyComp`. -/
theorem vp_valUnSatPitVerifier (p : BinaryMachine.Program) (cp kp : Nat) :
    ValPolyComp (valUnSatPitVerifier p cp kp) := by
  have htop := vp_opt_bind vp_valUnpackPairProof (vp_valUnSatPitOuter p cp kp)
  refine valPolyComp_congr (fun pkt => ?_) htop
  dsimp only [valUnSatPitVerifier]
  cases valUnpackPairProof pkt with
  | nil => rfl
  | cons _ xy => rfl

private theorem formula_mass_le_encodeBody {n : Nat} :
    ∀ f : Formula n, f.mass ≤ (encodeBody f).length
  | .falsum => by simp [Formula.mass, encodeBody]
  | .var v => by simp [Formula.mass, encodeBody, unary_length]
  | .neg g => by
      have ih := formula_mass_le_encodeBody g
      simp [Formula.mass, encodeBody]
      omega
  | .conj g1 g2 => by
      have ih1 := formula_mass_le_encodeBody g1
      have ih2 := formula_mass_le_encodeBody g2
      simp [Formula.mass, encodeBody]
      omega

private theorem encodeFormula_dim_bound {x : SATCertificate.Word} {n : Nat} {f : Formula n}
    (hdec : decodeFormula x = some ⟨n, f⟩) :
    valiantDim (formula3CNFVars f) (formulaTo3CNF f).length ≤ 128 * (x.length + 1) ^ 2 := by
  have hx : x = encodeFormula f := decodeFormula_sound hdec
  have hmass : f.mass ≤ (encodeBody f).length := formula_mass_le_encodeBody f
  have hdag := (compileFormulaDAG_spec f (gs := []) trivial).2.2.1
  simp only [List.length_nil, Nat.zero_add] at hdag
  have hxlen : x.length = n + 1 + (encodeBody f).length := by
    rw [hx]; simp [encodeFormula, unary_length]
  have hm_le : formula3CNFVars f ≤ x.length := by
    simp only [formula3CNFVars]
    omega
  have hc_le : (formulaTo3CNF f).length ≤ 3 * x.length + 2 := by
    have hl := dagTo3CNF_length_le n (compileFormulaDAG [] f).1 (compileFormulaDAG [] f).2
    change (dagTo3CNF n (compileFormulaDAG [] f).1 (compileFormulaDAG [] f).2).length ≤ _
    omega
  have hdim_eq : ∀ a b : Nat, valiantDim a b = (6 * b + 5) * (a + b + 1) + 12 * b := by
    intro a b
    have hs : ∀ K r : Nat, stageDim K r = K + 4 * r := by
      intro K r; induction r with | zero => rfl | succ t ih => dsimp [stageDim]; omega
    dsimp only [valiantDim, valiantBaseDim, blockDim, trackLen]
    rw [hs]
    ring
  rw [hdim_eq]
  nlinarith

/-- If `circuitPITLang ∈ InBM_P` and `permanentFamily ℤ ∈ InUnitConstVP`, then
`OptimalProofSystems.unSatWord ∈ InBM_NP`. -/
theorem pit_and_perm_in_unitConstVP_implies_unSatWord_inBM_NP
    (hpit : InBM_P circuitPITLang)
    (hperm : InUnitConstVP (permanentFamily ℤ)) :
    InBM_NP unSatWord := by
  obtain ⟨p_pit, cp, kp, hp_pit⟩ := hpit
  have hp_pit_bm : ∀ w : SATCertificate.Word,
      BinaryMachine.evaluate p_pit w (cp * (w.length + 2) ^ kp) = some (circuitPITLang w) := by
    intro w
    simpa only [bmEvaluate_eq_evaluate] using hp_pit w
  obtain ⟨_, C, cs, ks, _, _, hu, hs, _, hcomp⟩ := hperm
  let C' : (k : Nat) → AlgCircuit ℤ (k * k) := fun k => sanitizeAlgCircuit (C k)
  have hC'_hu : ∀ k, HasUnitConstGates (C' k) := fun k => sanitizeAlgCircuit_unitConst (hu k)
  have hC'_comp : ∀ k, (C' k).ComputesAt (permanentFamily ℤ) k := by
    intro k S _ ι X
    change (sanitizeAlgCircuit (C k)).evalHom ι X = _
    rw [sanitizeAlgCircuit_evalHom]
    exact hcomp k ι X
  obtain ⟨p_ver, ct, kt, hp_ver⟩ :=
    valPolyComp_to_bm (vp_valUnSatPitVerifier p_pit cp kp) (valUnSatPitVerifier_word p_pit cp kp)
  let c1 := 1024 * (cs + 3) ^ 2 * 130 ^ (2 * (ks + 2))
  let k1 := 2 + 4 * (ks + 2)
  refine ⟨p_ver, c1, k1, ct, kt, fun x => ?_⟩
  constructor
  · intro hunsat
    simp only [unSatWord, Bool.and_eq_true, Bool.not_eq_true'] at hunsat
    rcases hdec : decodeFormula x with _ | ⟨n, f⟩
    · simp [hdec] at hunsat
    · have hsat_false : FiniteSearch.sat f = false := by
        simpa [SATCertificate.satWord, hdec] using hunsat.2
      have hunsat_f : ¬ FiniteSearch.Satisfiable f := by
        intro hs_f
        have ht : FiniteSearch.sat f = true := (sat_iff_satisfiable f).mpr hs_f
        rw [ht] at hsat_false
        cases hsat_false
      let m := formula3CNFVars f
      let Φ := formulaTo3CNF f
      let N := valiantDim m Φ.length
      let M := 2 ^ (N * N + 2 * N + 1)
      let u : SATCertificate.Word :=
        (List.range N).flatMap fun i => encodeAlgCircuitInt (C' (1 + i))
      have hN_le : N ≤ 128 * (x.length + 1) ^ 2 := encodeFormula_dim_bound hdec
      have hu_len : u.length ≤ c1 * (x.length + 1) ^ k1 := by
        let X1 := x.length + 1
        have hX1 : 1 ≤ X1 := Nat.succ_pos _
        have hN_le' : N ≤ 128 * X1 ^ 2 := hN_le
        have hN_pow : N + 2 ≤ 130 * X1 ^ 2 := by
          have : 1 ≤ X1 ^ 2 := Nat.one_le_pow 2 X1 hX1
          omega
        have hitem : ∀ i : Nat, i ∈ List.range N →
            (encodeAlgCircuitInt (C' (1 + i))).length ≤
              8 * (cs + 3) ^ 2 * 130 ^ (2 * (ks + 2)) * X1 ^ (4 * (ks + 2)) := by
          intro i hi
          rw [List.mem_range] at hi
          have h1i_le : 1 + i ≤ N := by omega
          have hsz := hs (1 + i)
          have hszN : (C (1 + i)).size ≤ cs * (N + 2) ^ ks := by
            exact Nat.le_trans hsz (Nat.mul_le_mul_left cs
              (Nat.pow_le_pow_left (by omega : 1 + i + 2 ≤ N + 2) ks))
          have hN2_ge1 : 1 ≤ N + 2 := by omega
          have h1_le_pow : 1 ≤ (N + 2) ^ (ks + 2) := Nat.one_le_pow _ _ hN2_ge1
          have hks_le : (N + 2) ^ ks ≤ (N + 2) ^ (ks + 2) :=
            Nat.pow_le_pow_right hN2_ge1 (by omega)
          have h2_le : (1 + i) * (1 + i) + 2 ≤ 3 * (N + 2) ^ (ks + 2) := by
            have hsq : (1 + i) * (1 + i) ≤ (N + 2) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            have hsq_le : (N + 2) ^ 2 ≤ (N + 2) ^ (ks + 2) :=
              Nat.pow_le_pow_right hN2_ge1 (by omega)
            omega
          have hbase : (C (1 + i)).size + (1 + i) * (1 + i) + 2 ≤ (cs + 3) * (N + 2) ^ (ks + 2) := by
            calc (C (1 + i)).size + (1 + i) * (1 + i) + 2
                ≤ cs * (N + 2) ^ ks + 3 * (N + 2) ^ (ks + 2) := by omega
              _ ≤ cs * (N + 2) ^ (ks + 2) + 3 * (N + 2) ^ (ks + 2) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left cs hks_le) _
              _ = (cs + 3) * (N + 2) ^ (ks + 2) := by ring
          have henc := sanitizeAlgCircuit_encode_length_le (C (1 + i)) (hu (1 + i))
          change (encodeAlgCircuitInt (C' (1 + i))).length ≤
            8 * ((C (1 + i)).size + (1 + i) * (1 + i) + 2) ^ 2 at henc
          calc (encodeAlgCircuitInt (C' (1 + i))).length
              ≤ 8 * ((C (1 + i)).size + (1 + i) * (1 + i) + 2) ^ 2 := henc
            _ ≤ 8 * ((cs + 3) * (N + 2) ^ (ks + 2)) ^ 2 :=
                Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
            _ = 8 * (cs + 3) ^ 2 * ((N + 2) ^ (ks + 2)) ^ 2 := by ring
            _ = 8 * (cs + 3) ^ 2 * (N + 2) ^ (2 * (ks + 2)) := by
                rw [← Nat.pow_mul, Nat.mul_comm (ks + 2) 2]
            _ ≤ 8 * (cs + 3) ^ 2 * (130 * X1 ^ 2) ^ (2 * (ks + 2)) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_pow _)
            _ = 8 * (cs + 3) ^ 2 * (130 ^ (2 * (ks + 2)) * (X1 ^ 2) ^ (2 * (ks + 2))) := by
                rw [Nat.mul_pow]
            _ = 8 * (cs + 3) ^ 2 * 130 ^ (2 * (ks + 2)) * X1 ^ (4 * (ks + 2)) := by
                rw [← Nat.pow_mul, show 2 * (2 * (ks + 2)) = 4 * (ks + 2) by omega]
                ring
        have hflat : ∀ (l : List Nat) (B : Nat),
            (∀ i ∈ l, (encodeAlgCircuitInt (C' (1 + i))).length ≤ B) →
            (l.flatMap fun i => encodeAlgCircuitInt (C' (1 + i))).length ≤ l.length * B := by
          intro l B hl; induction l with
          | nil => simp
          | cons a t ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have ha := hl a List.mem_cons_self
              have ht := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
              omega
        have hlen_u := hflat (List.range N)
          (8 * (cs + 3) ^ 2 * 130 ^ (2 * (ks + 2)) * X1 ^ (4 * (ks + 2))) hitem
        rw [List.length_range] at hlen_u
        calc u.length
            ≤ N * (8 * (cs + 3) ^ 2 * 130 ^ (2 * (ks + 2)) * X1 ^ (4 * (ks + 2))) := hlen_u
          _ ≤ (128 * X1 ^ 2) * (8 * (cs + 3) ^ 2 * 130 ^ (2 * (ks + 2)) * X1 ^ (4 * (ks + 2))) :=
              Nat.mul_le_mul_right _ hN_le'
          _ = c1 * (X1 ^ 2 * X1 ^ (4 * (ks + 2))) := by dsimp only [c1]; ring
          _ = c1 * X1 ^ k1 := by rw [← Nat.pow_add]
      refine ⟨u, hu_len, ?_⟩
      let pkt := bmTuple2 x u
      have hheq_comp : ∀ {a b : Nat} (hab : a = b) (A : AlgCircuit ℤ (a * a)) (B : AlgCircuit ℤ (b * b)),
          HEq A B → A.ComputesAt (permanentFamily ℤ) a → B.ComputesAt (permanentFamily ℤ) b := by
        intro a b hab A B hheq hA
        subst hab
        cases eq_of_heq hheq
        exact hA
      have hchk_true : unSatPitCheckWord p_pit cp kp pkt = true := by
        have hdec_u : decodeAlgCircuitsWord 1 N u =
            some ((List.range N).map fun i => ⟨(1 + i) * (1 + i), C' (1 + i)⟩) := by
          simpa [u] using decodeAlgCircuitsWord_complete C' 1 N
        dsimp only [unSatPitCheckWord]
        rw [show pkt = bmTuple2 x u from rfl, unpackPairProof_bmTuple2]
        dsimp only
        rw [hdec]
        dsimp only [m, Φ, N, M]
        obtain ⟨hspec, hopt⟩ := decodeCircuitsOpt_some hdec_u
        rw [hopt]
        dsimp only
        let Cext := extractCircuitsFamily N _ hspec
        have hCext_comp : ∀ k : Nat, 1 ≤ k → k ≤ N →
            (Cext k).ComputesAt (permanentFamily ℤ) k := by
          intro k hk1 hkN
          cases k with
          | zero => omega
          | succ j =>
              have hj : j < N := by omega
              let lst : List ((m : Nat) × AlgCircuit ℤ m) :=
                (List.range N).map fun i => ⟨(1 + i) * (1 + i), C' (1 + i)⟩
              have hj_lst : j < lst.length := by simp [lst, hj]
              have hrec : HEq (Cext (j + 1)) (lst[j]'hj_lst).2 := by
                dsimp only [Cext, extractCircuitsFamily]
                simp only [hj, ↓reduceDIte]
                exact eqRec_heq _ _
              have hsigma_eq : ∀ {a b : Nat}, a = b →
                  (⟨(1 + a) * (1 + a), C' (1 + a)⟩ : (m : Nat) × AlgCircuit ℤ m) =
                    ⟨(1 + b) * (1 + b), C' (1 + b)⟩ := by
                intro a b hab; subst hab; rfl
              have helem : lst[j]'hj_lst = ⟨(1 + j) * (1 + j), C' (1 + j)⟩ :=
                (List.getElem_map (f := fun i => (⟨(1 + i) * (1 + i), C' (1 + i)⟩ : (m : Nat) × AlgCircuit ℤ m))
                  (l := List.range N) (i := j) (h := hj_lst)).trans
                  (hsigma_eq (List.getElem_range (by simpa [lst] using hj_lst)))
              have hmem2 : HEq (lst[j]'hj_lst).2 (C' (1 + j)) := by
                rw [helem]
              intro S _ ι x_in
              exact hheq_comp (Nat.add_comm 1 j) (C' (1 + j)) (Cext (j + 1))
                (hrec.trans hmem2).symm (hC'_comp (1 + j)) ι x_in
        have hN1 : 1 ≤ N := one_le_valiantDim m Φ.length
        have hpit_ver := (circuitPITLang_verifies_permanent Cext hN1).mpr hCext_comp
        have hbase : BinaryMachine.evaluate p_pit (encodeAlgCircuitInt (permBaseDiff (Cext 1)))
            (cp * ((encodeAlgCircuitInt (permBaseDiff (Cext 1))).length + 2) ^ kp) = some true := by
          rw [hp_pit_bm, hpit_ver.1]
        have hsteps : ((List.range (N - 1)).all (fun i =>
            BinaryMachine.evaluate p_pit (encodeAlgCircuitInt (permStepDiff (i + 1) (Cext (i + 1))
                (Cext (i + 1 + 1))))
              (cp * ((encodeAlgCircuitInt (permStepDiff (i + 1) (Cext (i + 1)) (Cext (i + 1 + 1)))).length +
                2) ^ kp) == some true)) = true := by
          rw [List.all_eq_true]
          intro i hi
          rw [List.mem_range] at hi
          have hs_ok := hpit_ver.2 (i + 1) (by omega) (by omega)
          change (BinaryMachine.evaluate p_pit (encodeAlgCircuitInt (permStepDiff (i + 1) (Cext (i + 1))
              (Cext (i + 1 + 1))))
            (cp * ((encodeAlgCircuitInt (permStepDiff (i + 1) (Cext (i + 1)) (Cext (i + 1 + 1)))).length +
              2) ^ kp) == some true) = true
          rw [hp_pit_bm, hs_ok]; rfl
        let pitCan : WhiteBoxPIT ℤ :=
          { decideZero := fun D => circuitPITLang (encodeAlgCircuitInt D)
            sound_complete := fun D => circuitPITLang_encode_iff D }
        have hexact := valiant_circuit_mod2Pow_exact pitCan Φ Cext ⟨hpit_ver.1, hpit_ver.2⟩
        dsimp only at hexact
        have hvar_eq : (fun idx : Fin (N * N) =>
            intToModNat M (flatMat (valiantMatrix Φ) idx)) =
            (fun idx : Fin (N * N) =>
            ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat) := by
          funext idx; simp [intToModNat, Int.add_emod_right, Int.emod_emod]
        have hsat0 : satCount3 Φ = 0 := (formulaTo3CNF_unsat_iff f).mpr hunsat_f
        have hev0 : evalCircuitModNat M (Cext N)
            (fun idx => intToModNat M (flatMat (valiantMatrix Φ) idx)) = 0 := by
          rw [hvar_eq, hexact, hsat0, Nat.mul_zero]
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨beq_iff_eq.mpr hbase, hsteps⟩, beq_iff_eq.mpr hev0⟩
      have hpv := hp_ver pkt
      rw [hchk_true, ← bmEvaluate_eq_evaluate] at hpv
      exact bmEvaluate_mono_fuel
        (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega : pkt.length + 1 ≤ pkt.length + 2) kt)) hpv
  · rintro ⟨u, _, hev⟩
    let pkt := bmTuple2 x u
    have hpv := hp_ver pkt
    rw [← bmEvaluate_eq_evaluate] at hpv
    have hpv2 : bmEvaluate p_ver pkt (ct * (pkt.length + 2) ^ kt) = some (unSatPitCheckWord p_pit cp kp pkt) :=
      bmEvaluate_mono_fuel
        (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega : pkt.length + 1 ≤ pkt.length + 2) kt)) hpv
    have hchk : unSatPitCheckWord p_pit cp kp pkt = true := by
      have hsome := hpv2.symm.trans hev
      exact Option.some.inj hsome
    dsimp only [unSatPitCheckWord] at hchk
    rw [show pkt = bmTuple2 x u from rfl, unpackPairProof_bmTuple2] at hchk
    dsimp only at hchk
    cases hdec : decodeFormula x with
    | none => rw [hdec] at hchk; simp at hchk
    | some nf =>
        rcases nf with ⟨n, f⟩
        rw [hdec] at hchk
        dsimp only at hchk
        let m := formula3CNFVars f
        let Φ := formulaTo3CNF f
        let N := valiantDim m Φ.length
        let M := 2 ^ (N * N + 2 * N + 1)
        cases hdu : decodeAlgCircuitsWord 1 N u with
        | none => rw [decodeCircuitsOpt_none hdu] at hchk; simp [m, Φ, N] at hchk
        | some cs =>
            obtain ⟨hspec, hopt⟩ := decodeCircuitsOpt_some hdu
            rw [hopt] at hchk
            dsimp only at hchk
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
            rcases hchk with ⟨⟨hbase, hsteps⟩, hev0⟩
            let Cext := extractCircuitsFamily N cs hspec
            have hbase_pit : circuitPITLang (encodeAlgCircuitInt (permBaseDiff (Cext 1))) = true := by
              rw [hp_pit_bm] at hbase
              exact Option.some.inj hbase
            have hsteps_pit : ∀ k : Nat, 1 ≤ k → k < N →
                circuitPITLang (encodeAlgCircuitInt (permStepDiff k (Cext k) (Cext (k + 1)))) = true := by
              intro k hk1 hkN
              have hsi := hsteps (k - 1) (by dsimp only [N, m, Φ] at *; omega)
              have hk_eq : k - 1 + 1 = k := by omega
              rw [hk_eq, hp_pit_bm] at hsi
              exact Option.some.inj hsi
            let pitCan : WhiteBoxPIT ℤ :=
              { decideZero := fun D => circuitPITLang (encodeAlgCircuitInt D)
                sound_complete := fun D => circuitPITLang_encode_iff D }
            have hexact := valiant_circuit_mod2Pow_exact pitCan Φ Cext ⟨hbase_pit, hsteps_pit⟩
            dsimp only at hexact
            have hvar_eq : (fun idx : Fin (N * N) =>
                intToModNat M (flatMat (valiantMatrix Φ) idx)) =
                (fun idx : Fin (N * N) =>
                ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat) := by
              funext idx; simp [intToModNat, Int.add_emod_right, Int.emod_emod]
            rw [hvar_eq, hexact] at hev0
            have hpow_ne : 4 ^ (3 * Φ.length) ≠ 0 := pow_ne_zero _ (by decide)
            have hsat0 : satCount3 Φ = 0 := by
              rcases Nat.mul_eq_zero.mp hev0 with hz | hz
              · exact absurd hz hpow_ne
              · exact hz
            have hunsat_f : ¬ FiniteSearch.Satisfiable f := (formulaTo3CNF_unsat_iff f).mp hsat0
            have hsat_f_false : FiniteSearch.sat f = false := by
              cases hsf : FiniteSearch.sat f with
              | false => rfl
              | true => exact absurd ((sat_iff_satisfiable f).mp hsf) hunsat_f
            simp [unSatWord, SATCertificate.satWord, hdec, hsat_f_false]

/-- If `circuitPITLang ∈ InBM_P` and `permanentFamily ℤ ∈ InBitBoundedVP`, then
`OptimalProofSystems.unSatWord ∈ InBM_NP`. -/
theorem pit_and_perm_in_bitBoundedVP_implies_unSatWord_inBM_NP
    (hpit : InBM_P circuitPITLang)
    (hperm : InBitBoundedVP (permanentFamily ℤ)) :
    InBM_NP unSatWord :=
  pit_and_perm_in_unitConstVP_implies_unSatWord_inBM_NP hpit
    ((inBitBoundedVP_iff_inUnitConstVP (permanentFamily ℤ)).mp hperm)

end UnSatPitVerifier

end PNP.KabanetsImpagliazzoPitStepCore
