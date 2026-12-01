import PNP.KabanetsImpagliazzoPitStepCore
import PNP.KabanetsImpagliazzoWitnessIsolation
import PNP.ClockedAlternationKannan
import PNP.PolyTimeTransducerBridge

/-!
# Clocked PIT Verifier & Uniform Alternation Collapses

This module links the `ValPolyComp` PIT-assisted unsatisfiability verifier from
`PNP.KabanetsImpagliazzoPitStepCore` to uniform clocked hierarchy collapses:

1. **Section 1 (`ClockedAlternationCore.InBM_NP ↔ UniversalMachineNKt.InBM_NP`):**
   - Bridges the clocked `BinaryMachine` `InBM_NP` class from `PNP.ClockedAlternationCore` with
     `UniversalMachineNKt.InBM_NP` and `SATCertificate.InNP` via `OptimalProofSystems.ClockedVerifierFor`.
   - Exports `pit_and_perm_in_unitConstVP_implies_coSatWord_inBM_NP` and
     `pit_and_perm_in_bitBoundedVP_implies_coSatWord_inBM_NP`.
2. **Section 2 (Uniform Complement, Second-Level, and Exponential Collapses):**
   - `unSatWord_inBM_NP_collapses_coNP_to_NP`: under `InBM_NP unSatWord`, every `InBM_NP`
     language has its complement in `InBM_NP`.
   - `inBM_sigma2_subset_inBM_np` and `inBM_pi2_subset_inBM_np`: collapses uniform clocked `Σ₂^p`
     and `Π₂^p` into `InBM_NP`.
   - `inBM_sigma2Exp_subset_inBM_nexp`: padded exponential Cook–Levin reduction collapsing uniform
     clocked `UniformEPrMANearMaxBounds.InBM_Sigma2Exp` into `WilliamsBinaryInstantiation.InBM_NEXP`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoPitVerifier

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.KabanetsImpagliazzoBmEvalCore
open PNP.KabanetsImpagliazzoPitUnSatCore
open PNP.KabanetsImpagliazzoPitVerifierCore
open PNP.KabanetsImpagliazzoPitStepCore
open PNP.KabanetsImpagliazzoWitnessIsolation
open PNP.ClockedAlternationCore
open PNP.SATCertificate
open PNP.OptimalProofSystems

/-! ## Section 1: Clocked `InBM_NP` Equivalence and `coSatWord` PIT Verifier -/

section NpEquivalence

private theorem valFst_cons (a b : Val) : valFst (.cons a b) = a := rfl

private theorem valSnd_cons (a b : Val) : valSnd (.cons a b) = b := rfl

private def valUnaryScale : Nat → Val → Val
  | 0, _ => .nil
  | c + 1, u => valAppend u (valUnaryScale c u)

private theorem valUnaryScale_unary (c n : Nat) :
    valUnaryScale c (unaryVal n) = unaryVal (c * n) := by
  induction c with
  | zero => simp [valUnaryScale, unaryVal]
  | succ c ih =>
      dsimp only [valUnaryScale]
      rw [ih, valAppend_unary, Nat.succ_mul, Nat.add_comm]

private theorem vp_valUnaryScale (c : Nat) : ValPolyComp (valUnaryScale c) := by
  induction c with
  | zero => exact vp_const .nil
  | succ _ ih => exact vp_map2 vp_valAppend vp_id ih

private def valPairProof (x u : Val) : Val :=
  valAppend (valReplicateBy x valTrue) (.cons .nil (valAppend x u))

private theorem valPairProof_word (x u : List Bool) :
    valPairProof (wordToVal x) (wordToVal u) = wordToVal (pairProof x u) := by
  dsimp only [valPairProof, pairProof, unary]
  rw [show valTrue = boolToVal true from rfl, valReplicateBy_bool, valSpineLen_wordToVal, valAppend_word]
  have hcons : Val.cons .nil (wordToVal (x ++ u)) = wordToVal (false :: (x ++ u)) := rfl
  rw [hcons, valAppend_word]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

private theorem vp_valPairProof :
    ValPolyComp (fun a => valPairProof (valFst a) (valSnd a)) :=
  vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy vp_fst (vp_const valTrue))
    (vp_pair (vp_const .nil) (vp_map2 vp_valAppend vp_fst vp_snd))

private def valNatPowConst : Nat → Val → Val
  | 0, _ => natToVal 1
  | k + 1, x => valNatMul (.cons x (valNatPowConst k x))

private theorem valNatPowConst_nat (k n : Nat) :
    valNatPowConst k (natToVal n) = natToVal (n ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [valNatPowConst]
      rw [ih, valNatMul_nat, Nat.pow_succ, Nat.mul_comm]

private theorem vp_valNatPowConst (k : Nat) : ValPolyComp (valNatPowConst k) := by
  induction k with
  | zero => exact vp_const (natToVal 1)
  | succ _ ih => exact vp_map2 vp_valNatMul vp_id ih

private def valTotalClockedNPCheck (p : BinaryMachine.Program) (c1 k1 ct kt : Nat) (pkt : Val) : Val :=
  match valUnpackPairProof pkt with
  | .nil => .nil
  | .cons _ xy =>
      let x := valFst xy
      let u := valSnd xy
      let bx := valNatAdd (.cons (valListLen x) (natToVal 1))
      let witBound := valNatMul (.cons (natToVal c1) (valNatPowConst k1 bx))
      let lenOk := valNatLe (.cons (valListLen u) witBound)
      valAnd (.cons lenOk (valRunBM p ct kt pkt))

private theorem valTotalClockedNPCheck_word (p : BinaryMachine.Program) (c1 k1 ct kt : Nat)
    (pkt : List Bool) :
    valTotalClockedNPCheck p c1 k1 ct kt (wordToVal pkt) =
      boolToVal (match unpackPairProof pkt with
        | none => false
        | some (x, u) =>
            decide (u.length ≤ c1 * (x.length + 1) ^ k1) &&
              (BinaryMachine.evaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true)) := by
  dsimp only [valTotalClockedNPCheck]
  rw [valUnpackPairProof_word]
  cases hunp : unpackPairProof pkt with
  | none => rfl
  | some xy =>
      rcases xy with ⟨x, u⟩
      dsimp only [optToVal, valFst_cons, valSnd_cons]
      rw [valListLen_word, valListLen_word, valNatAdd_nat, valNatPowConst_nat, valNatMul_nat,
        valNatLe_nat, valRunBM_eq, valAnd_bool]

private theorem vp_valTotalClockedNPCheck (p : BinaryMachine.Program) (c1 k1 ct kt : Nat) :
    ValPolyComp (valTotalClockedNPCheck p c1 k1 ct kt) := by
  have hTail : ValPolyComp (fun a =>
      let xy := valFst a
      let pkt := valSnd a
      let bx := valNatAdd (.cons (valListLen (valFst xy)) (natToVal 1))
      let witBound := valNatMul (.cons (natToVal c1) (valNatPowConst k1 bx))
      let lenOk := valNatLe (.cons (valListLen (valSnd xy)) witBound)
      valAnd (.cons lenOk (valRunBM p ct kt pkt))) := by
    have hx := vp_fstOf vp_fst
    have hu := vp_sndOf vp_fst
    have hbx := vp_map2 vp_valNatAdd (vp_comp vp_valListLen hx) (vp_const (natToVal 1))
    have hwb := vp_map2 vp_valNatMul (vp_const (natToVal c1)) (vp_comp (vp_valNatPowConst k1) hbx)
    have hlen := vp_map2 vp_valNatLe (vp_comp vp_valListLen hu) hwb
    have hrun := vp_comp (vp_valRunBM p ct kt) vp_snd
    exact vp_comp vp_valAnd (vp_pair hlen hrun)
  have htop := vp_opt_bind vp_valUnpackPairProof hTail
  refine valPolyComp_congr (fun pkt => ?_) htop
  dsimp only [valTotalClockedNPCheck]
  cases valUnpackPairProof pkt with
  | nil => rfl
  | cons _ xy => rfl

/-- Exact equivalence between clocked `ClockedAlternationCore.InBM_NP` and
`UniversalMachineNKt.InBM_NP`. -/
theorem clocked_inBM_NP_iff_universal (L : List Bool → Bool) :
    ClockedAlternationCore.InBM_NP L ↔ UniversalMachineNKt.InBM_NP L := by
  rw [UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP, inNP_iff_exists_polyBounded_verifier]
  constructor
  · rintro ⟨p, c1, k1, ct, kt, hL⟩
    let check : List Bool → Bool := fun pkt =>
      match unpackPairProof pkt with
      | none => false
      | some (x, u) =>
          decide (u.length ≤ c1 * (x.length + 1) ^ k1) &&
            (BinaryMachine.evaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true)
    obtain ⟨q, cq, kq, hq⟩ :=
      valPolyComp_to_bm (vp_valTotalClockedNPCheck p c1 k1 ct kt)
        (valTotalClockedNPCheck_word p c1 k1 ct kt)
    have htotal : ∀ z : List Bool, ∃ b : Bool,
        BinaryMachine.evaluate q z (cq * (z.length + 1) ^ kq) = some b :=
      fun z => ⟨check z, hq z⟩
    have hsound : ∀ x pf : List Bool,
        BinaryMachine.evaluate q (pairProof x pf)
            (cq * ((pairProof x pf).length + 1) ^ kq) = some true →
          L x = true := by
      intro x pf hev
      have hev' : check (pairProof x pf) = true :=
        Option.some.inj ((hq (pairProof x pf)).symm.trans hev)
      dsimp only [check] at hev'
      rw [unpackPairProof_pairProof] at hev'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hev'
      rw [← bmEvaluate_eq_evaluate] at hev'
      exact (hL x).mpr ⟨pf, hev'.1, hev'.2⟩
    have hcomplete : ∀ x : List Bool, L x = true → ∃ pf : List Bool,
        BinaryMachine.evaluate q (pairProof x pf)
            (cq * ((pairProof x pf).length + 1) ^ kq) = some true := by
      intro x hx
      obtain ⟨pf, hlen, hev⟩ := (hL x).mp hx
      refine ⟨pf, ?_⟩
      rw [hq (pairProof x pf), unpackPairProof_pairProof]
      dsimp only [bmTuple2] at hev
      rw [bmEvaluate_eq_evaluate, pairProof_length] at hev
      simp [hlen, hev]
    refine ⟨{ prog := q, c := cq, k := kq, total := htotal, sound := hsound, complete := hcomplete },
      c1, k1, fun x hx => ?_⟩
    obtain ⟨pf, hlen, hev⟩ := (hL x).mp hx
    refine ⟨pf, hlen, ?_⟩
    rw [ClockedVerifierFor.accepts_eq_true_iff, hq (pairProof x pf), unpackPairProof_pairProof]
    dsimp only [bmTuple2] at hev
    rw [bmEvaluate_eq_evaluate, pairProof_length] at hev
    simp [hlen, hev]
  · rintro ⟨V, cp, kp, hV⟩
    refine ⟨V.prog, cp, kp, V.c, V.k, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨pf, hlen, hacc⟩ := hV x hx
      refine ⟨pf, hlen, ?_⟩
      rw [ClockedVerifierFor.accepts_eq_true_iff] at hacc
      rw [← bmEvaluate_eq_evaluate] at hacc
      exact bmEvaluate_mono_fuel
        (Nat.mul_le_mul_left V.c (Nat.pow_le_pow_left
          (by omega : (pairProof x pf).length + 1 ≤ (pairProof x pf).length + 2) V.k)) hacc
    · rintro ⟨u, _, hev⟩
      dsimp only [bmTuple2] at hev
      rw [bmEvaluate_eq_evaluate] at hev
      exact V.sound_any_fuel hev

/-- If `circuitPITLang ∈ InBM_P` and `permanentFamily ℤ ∈ InUnitConstVP`, then
`OptimalProofSystems.coSatWord ∈ ClockedAlternationCore.InBM_NP`. -/
theorem pit_and_perm_in_unitConstVP_implies_coSatWord_inBM_NP
    (hpit : InBM_P SchwartzZippelPIT.circuitPITLang)
    (hperm : SchwartzZippelPIT.InUnitConstVP (IdealProofSystem.permanentFamily ℤ)) :
    ClockedAlternationCore.InBM_NP coSatWord := by
  have hu : ClockedAlternationCore.InBM_NP unSatWord :=
    pit_and_perm_in_unitConstVP_implies_unSatWord_inBM_NP hpit hperm
  rw [clocked_inBM_NP_iff_universal, UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP] at hu ⊢
  exact inNP_unSatWord_iff_inNP_coSatWord.mp hu

/-- If `circuitPITLang ∈ InBM_P` and `permanentFamily ℤ ∈ InBitBoundedVP`, then
`OptimalProofSystems.coSatWord ∈ ClockedAlternationCore.InBM_NP`. -/
theorem pit_and_perm_in_bitBoundedVP_implies_coSatWord_inBM_NP
    (hpit : InBM_P SchwartzZippelPIT.circuitPITLang)
    (hperm : SchwartzZippelPIT.InBitBoundedVP (IdealProofSystem.permanentFamily ℤ)) :
    ClockedAlternationCore.InBM_NP coSatWord := by
  have hu : ClockedAlternationCore.InBM_NP unSatWord :=
    pit_and_perm_in_bitBoundedVP_implies_unSatWord_inBM_NP hpit hperm
  rw [clocked_inBM_NP_iff_universal, UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP] at hu ⊢
  exact inNP_unSatWord_iff_inNP_coSatWord.mp hu

end NpEquivalence

/-! ## Section 2: Uniform `coNP ⊆ NP`, `Σ₂^p ⊆ NP`, `Π₂^p ⊆ NP`, and `Σ₂^E ⊆ NEXP` -/

section Collapses

/-- If `unSatWord ∈ InBM_NP`, then `ClockedAlternationCore.InBM_NP` is closed under complement. -/
theorem unSatWord_inBM_NP_collapses_coNP_to_NP
    (hunsat : ClockedAlternationCore.InBM_NP unSatWord) :
    ∀ L : List Bool → Bool,
      ClockedAlternationCore.InBM_NP L → ClockedAlternationCore.InBM_NP (fun x => !L x) := by
  have hco : UniversalMachineNKt.InBM_NP coSatWord := by
    rw [UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP, ← inNP_unSatWord_iff_inNP_coSatWord,
      ← UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP, ← clocked_inBM_NP_iff_universal]
    exact hunsat
  intro L hL
  rw [clocked_inBM_NP_iff_universal] at hL ⊢
  obtain ⟨f, hf, hcorr⟩ := PolyTimeTransducerBridge.inBM_NP_cookLevin_reduction hL
  exact PolyTimeTransducerBridge.inBM_NP_of_corePolyTimeReduces f hf
    (fun x => by simp [coSatWord, hcorr x]) hco

private def valSigma2InnerCheck (p : BinaryMachine.Program) (c1 k1 c2 k2 ct kt : Nat)
    (pkt : Val) : Val :=
  match valUnpackPairProof pkt with
  | .nil => .nil
  | .cons _ zu =>
      let z := valFst zu
      let v := valSnd zu
      match valUnpackPairProof z with
      | .nil => .nil
      | .cons _ xu =>
          let x := valFst xu
          let u := valSnd xu
          let bx := valNatAdd (.cons (valListLen x) (natToVal 1))
          let ub := valNatMul (.cons (natToVal c1) (valNatPowConst k1 bx))
          let vb := valNatMul (.cons (natToVal c2) (valNatPowConst k2 bx))
          let uOk := valNatLe (.cons (valListLen u) ub)
          let vOk := valNatLe (.cons (valListLen v) vb)
          let bm := valRunBM p ct kt (valPairProof x (valPairProof u v))
          valAnd (.cons uOk (valAnd (.cons vOk (valNot bm))))

private theorem valSigma2InnerCheck_word (p : BinaryMachine.Program) (c1 k1 c2 k2 ct kt : Nat)
    (pkt : List Bool) :
    valSigma2InnerCheck p c1 k1 c2 k2 ct kt (wordToVal pkt) =
      boolToVal (match unpackPairProof pkt with
        | none => false
        | some (z, v) =>
            match unpackPairProof z with
            | none => false
            | some (x, u) =>
                decide (u.length ≤ c1 * (x.length + 1) ^ k1) &&
                  (decide (v.length ≤ c2 * (x.length + 1) ^ k2) &&
                  !(BinaryMachine.evaluate p (bmTuple3 x u v)
                    (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true))) := by
  dsimp only [valSigma2InnerCheck]
  rw [valUnpackPairProof_word]
  cases h1 : unpackPairProof pkt with
  | none => rfl
  | some zu =>
      rcases zu with ⟨z, v⟩
      dsimp only [optToVal, valFst_cons, valSnd_cons]
      rw [valUnpackPairProof_word]
      cases h2 : unpackPairProof z with
      | none => rfl
      | some xu =>
          rcases xu with ⟨x, u⟩
          dsimp only [optToVal, valFst_cons, valSnd_cons]
          rw [valListLen_word, valListLen_word, valListLen_word, valNatAdd_nat, valNatPowConst_nat,
            valNatMul_nat, valNatPowConst_nat, valNatMul_nat,
            valNatLe_nat, valNatLe_nat, valPairProof_word, valPairProof_word]
          change valAnd (.cons _ (valAnd (.cons _ (valNot (valRunBM p ct kt (wordToVal (bmTuple3 x u v))))))) = _
          rw [valRunBM_eq, valNot_bool, valAnd_bool, valAnd_bool]

private theorem vp_valSigma2InnerCheck (p : BinaryMachine.Program) (c1 k1 c2 k2 ct kt : Nat) :
    ValPolyComp (valSigma2InnerCheck p c1 k1 c2 k2 ct kt) := by
  have hInner : ValPolyComp (fun a =>
      let xu := valFst a
      let zu := valFst (valSnd a)
      let x := valFst xu
      let u := valSnd xu
      let v := valSnd zu
      let bx := valNatAdd (.cons (valListLen x) (natToVal 1))
      let ub := valNatMul (.cons (natToVal c1) (valNatPowConst k1 bx))
      let vb := valNatMul (.cons (natToVal c2) (valNatPowConst k2 bx))
      let uOk := valNatLe (.cons (valListLen u) ub)
      let vOk := valNatLe (.cons (valListLen v) vb)
      let bm := valRunBM p ct kt (valPairProof x (valPairProof u v))
      valAnd (.cons uOk (valAnd (.cons vOk (valNot bm))))) := by
    have hx := vp_fstOf vp_fst
    have hu := vp_sndOf vp_fst
    have hv := vp_sndOf (vp_fstOf vp_snd)
    have hbx := vp_map2 vp_valNatAdd (vp_comp vp_valListLen hx) (vp_const (natToVal 1))
    have hub := vp_map2 vp_valNatMul (vp_const (natToVal c1)) (vp_comp (vp_valNatPowConst k1) hbx)
    have hvb := vp_map2 vp_valNatMul (vp_const (natToVal c2)) (vp_comp (vp_valNatPowConst k2) hbx)
    have huOk := vp_map2 vp_valNatLe (vp_comp vp_valListLen hu) hub
    have hvOk := vp_map2 vp_valNatLe (vp_comp vp_valListLen hv) hvb
    have hp3' : ValPolyComp (fun a =>
        valPairProof (valFst (valFst a)) (valPairProof (valSnd (valFst a)) (valSnd (valFst (valSnd a))))) :=
      vp_map2 vp_valPairProof (vp_fstOf vp_fst)
        (vp_map2 vp_valPairProof (vp_sndOf vp_fst) (vp_sndOf (vp_fstOf vp_snd)))
    have hbm := vp_comp (vp_valRunBM p ct kt) hp3'
    exact vp_comp vp_valAnd (vp_pair huOk (vp_comp vp_valAnd (vp_pair hvOk (vp_comp vp_valNot hbm))))
  have hMid := vp_opt_bind (vp_comp vp_valUnpackPairProof (vp_fstOf vp_fst)) hInner
  have hTop := vp_opt_bind vp_valUnpackPairProof hMid
  refine valPolyComp_congr (fun pkt => ?_) hTop
  dsimp only [valSigma2InnerCheck]
  cases valUnpackPairProof pkt with
  | nil => rfl
  | cons _ zu =>
      dsimp only [valFst_cons, valSnd_cons]
      cases valUnpackPairProof (valFst zu) with
      | nil => rfl
      | cons _ xu => rfl

private def valSigma2OuterCheck (q : BinaryMachine.Program) (c1 k1 d1 l1 dt lt : Nat)
    (pkt : Val) : Val :=
  match valUnpackPairProof pkt with
  | .nil => .nil
  | .cons _ xpi =>
      let x := valFst xpi
      let pi := valSnd xpi
      match valUnpackPairProof pi with
      | .nil => .nil
      | .cons _ uw =>
          let u := valFst uw
          let w := valSnd uw
          let bx := valNatAdd (.cons (valListLen x) (natToVal 1))
          let ub := valNatMul (.cons (natToVal c1) (valNatPowConst k1 bx))
          let uOk := valNatLe (.cons (valListLen u) ub)
          let xu := valPairProof x u
          let bxu := valNatAdd (.cons (valListLen xu) (natToVal 1))
          let wb := valNatMul (.cons (natToVal d1) (valNatPowConst l1 bxu))
          let wOk := valNatLe (.cons (valListLen w) wb)
          valAnd (.cons uOk (valAnd (.cons wOk (valRunBM q dt lt (valPairProof xu w)))))

private theorem valSigma2OuterCheck_word (q : BinaryMachine.Program) (c1 k1 d1 l1 dt lt : Nat)
    (pkt : List Bool) :
    valSigma2OuterCheck q c1 k1 d1 l1 dt lt (wordToVal pkt) =
      boolToVal (match unpackPairProof pkt with
        | none => false
        | some (x, pi) =>
            match unpackPairProof pi with
            | none => false
            | some (u, w) =>
                decide (u.length ≤ c1 * (x.length + 1) ^ k1) &&
                  (decide (w.length ≤ d1 * ((bmTuple2 x u).length + 1) ^ l1) &&
                  (BinaryMachine.evaluate q (bmTuple2 (bmTuple2 x u) w)
                    (dt * ((bmTuple2 (bmTuple2 x u) w).length + 2) ^ lt) == some true))) := by
  dsimp only [valSigma2OuterCheck]
  rw [valUnpackPairProof_word]
  cases h1 : unpackPairProof pkt with
  | none => rfl
  | some xpi =>
      rcases xpi with ⟨x, pi⟩
      dsimp only [optToVal, valFst_cons, valSnd_cons]
      rw [valUnpackPairProof_word]
      cases h2 : unpackPairProof pi with
      | none => rfl
      | some uw =>
          rcases uw with ⟨u, w⟩
          dsimp only [optToVal, valFst_cons, valSnd_cons]
          rw [valListLen_word, valListLen_word, valListLen_word, valNatAdd_nat, valNatPowConst_nat,
            valNatMul_nat, valPairProof_word, valListLen_word,
            valNatAdd_nat, valNatPowConst_nat, valNatMul_nat, valNatLe_nat, valNatLe_nat,
            valPairProof_word]
          change valAnd (.cons _ (valAnd (.cons _ (valRunBM q dt lt (wordToVal (bmTuple2 (bmTuple2 x u) w)))))) = _
          rw [valRunBM_eq, valAnd_bool, valAnd_bool]
          rfl

private theorem vp_valSigma2OuterCheck (q : BinaryMachine.Program) (c1 k1 d1 l1 dt lt : Nat) :
    ValPolyComp (valSigma2OuterCheck q c1 k1 d1 l1 dt lt) := by
  have hInner : ValPolyComp (fun a =>
      let uw := valFst a
      let xpi := valFst (valSnd a)
      let x := valFst xpi
      let u := valFst uw
      let w := valSnd uw
      let bx := valNatAdd (.cons (valListLen x) (natToVal 1))
      let ub := valNatMul (.cons (natToVal c1) (valNatPowConst k1 bx))
      let uOk := valNatLe (.cons (valListLen u) ub)
      let xu := valPairProof x u
      let bxu := valNatAdd (.cons (valListLen xu) (natToVal 1))
      let wb := valNatMul (.cons (natToVal d1) (valNatPowConst l1 bxu))
      let wOk := valNatLe (.cons (valListLen w) wb)
      valAnd (.cons uOk (valAnd (.cons wOk (valRunBM q dt lt (valPairProof xu w)))))) := by
    have hx := vp_fstOf (vp_fstOf vp_snd)
    have hu := vp_fstOf vp_fst
    have hw := vp_sndOf vp_fst
    have hbx := vp_map2 vp_valNatAdd (vp_comp vp_valListLen hx) (vp_const (natToVal 1))
    have hub := vp_map2 vp_valNatMul (vp_const (natToVal c1)) (vp_comp (vp_valNatPowConst k1) hbx)
    have huOk := vp_map2 vp_valNatLe (vp_comp vp_valListLen hu) hub
    have hxu := vp_map2 vp_valPairProof hx hu
    have hbxu := vp_map2 vp_valNatAdd (vp_comp vp_valListLen hxu) (vp_const (natToVal 1))
    have hwb := vp_map2 vp_valNatMul (vp_const (natToVal d1)) (vp_comp (vp_valNatPowConst l1) hbxu)
    have hwOk := vp_map2 vp_valNatLe (vp_comp vp_valListLen hw) hwb
    have hbm := vp_comp (vp_valRunBM q dt lt) (vp_map2 vp_valPairProof hxu hw)
    exact vp_comp vp_valAnd (vp_pair huOk (vp_comp vp_valAnd (vp_pair hwOk hbm)))
  have hMid := vp_opt_bind (vp_comp vp_valUnpackPairProof (vp_sndOf vp_fst)) hInner
  have hTop := vp_opt_bind vp_valUnpackPairProof hMid
  refine valPolyComp_congr (fun pkt => ?_) hTop
  dsimp only [valSigma2OuterCheck]
  cases valUnpackPairProof pkt with
  | nil => rfl
  | cons _ xpi =>
      dsimp only [valFst_cons, valSnd_cons]
      cases valUnpackPairProof (valSnd xpi) with
      | nil => rfl
      | cons _ uw => rfl

private theorem unpackPairProof_eq_some_iff_pairProof {z x u : List Bool} :
    unpackPairProof z = some (x, u) ↔ z = pairProof x u := by
  constructor
  · intro h
    rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
    · simp [unpackPairProof, hp] at h
    · by_cases hle : n ≤ rest.length
      · simp only [unpackPairProof, hp, hle, bind, Option.bind_some, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [SATCertificate.parseUnary_sound hp, pairProof, List.length_take_of_le hle,
          List.append_assoc, List.take_append_drop]
      · simp [unpackPairProof, hp, hle] at h
  · rintro rfl
    exact unpackPairProof_pairProof x u

private theorem list_find?_eq_some_of_exists {α : Type} {xs : List α} {p : α → Bool}
    (h : ∃ x ∈ xs, p x = true) : ∃ y, xs.find? p = some y := by
  obtain ⟨x, hx, hpx⟩ := h
  cases hf : xs.find? p with
  | some y => exact ⟨y, rfl⟩
  | none =>
      have hn := List.find?_eq_none.mp hf x hx
      rw [hpx] at hn
      exact absurd rfl hn

/-- Under `InBM_NP unSatWord`, every `InBM_Sigma2` language collapses into `InBM_NP`. -/
theorem inBM_sigma2_subset_inBM_np
    (hunsat : ClockedAlternationCore.InBM_NP unSatWord)
    {L : List Bool → Bool} (hL : InBM_Sigma2 L) :
    ClockedAlternationCore.InBM_NP L := by
  obtain ⟨p, c1, k1, c2, k2, ct, kt, hspec⟩ := hL
  let Q : List Bool → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (x, u) =>
        decide (u.length ≤ c1 * (x.length + 1) ^ k1) &&
          match (ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2)).find? (fun v =>
              !(BinaryMachine.evaluate p (bmTuple3 x u v)
                (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true)) with
          | some _ => true
          | none => false
  have hQ_np : ClockedAlternationCore.InBM_NP Q := by
    obtain ⟨pv, cv, kv, hpv⟩ :=
      valPolyComp_to_bm (vp_valSigma2InnerCheck p c1 k1 c2 k2 ct kt)
        (valSigma2InnerCheck_word p c1 k1 c2 k2 ct kt)
    refine ⟨pv, c2, k2, cv, kv, fun z => ?_⟩
    constructor
    · intro hz
      dsimp only [Q] at hz
      cases hzu : unpackPairProof z with
      | none => rw [hzu] at hz; cases hz
      | some xu =>
          rcases xu with ⟨x, u⟩
          rw [hzu] at hz
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
          cases hfd : (ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2)).find? (fun v =>
              !(BinaryMachine.evaluate p (bmTuple3 x u v)
                (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true)) with
          | none => rw [hfd] at hz; simp at hz
          | some v =>
              have hmem := List.mem_of_find?_eq_some hfd
              have hv_len : v.length ≤ c2 * (x.length + 1) ^ k2 :=
                (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp hmem
              have hv_pred := List.find?_some hfd
              have hz_le : x.length ≤ z.length := by
                have hlen : z = pairProof x u := unpackPairProof_eq_some_iff_pairProof.mp hzu
                rw [hlen, pairProof_length]; omega
              have hv_z : v.length ≤ c2 * (z.length + 1) ^ k2 :=
                Nat.le_trans hv_len (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (by omega) k2))
              refine ⟨v, hv_z, ?_⟩
              have hchk := hpv (bmTuple2 z v)
              simp only [unpackPairProof_bmTuple2, hzu, hz.1, hv_len, decide_true, Bool.true_and,
                hv_pred] at hchk
              exact bmEvaluate_mono_fuel
                (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by omega : (bmTuple2 z v).length + 1 ≤
                  (bmTuple2 z v).length + 2) kv))
                (by simpa only [bmEvaluate_eq_evaluate] using hchk)
    · rintro ⟨v, _, hev⟩
      let pkt := bmTuple2 z v
      have hchk := hpv pkt
      rw [← bmEvaluate_eq_evaluate] at hchk
      have hchk2 := bmEvaluate_mono_fuel
        (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by omega : pkt.length + 1 ≤ pkt.length + 2) kv)) hchk
      have hval : (match unpackPairProof pkt with
          | none => false
          | some (z', v') =>
              match unpackPairProof z' with
              | none => false
              | some (x, u) =>
                  decide (u.length ≤ c1 * (x.length + 1) ^ k1) &&
                    (decide (v'.length ≤ c2 * (x.length + 1) ^ k2) &&
                    !(BinaryMachine.evaluate p (bmTuple3 x u v')
                      (ct * ((bmTuple3 x u v').length + 2) ^ kt) == some true))) = true :=
        Option.some.inj (hchk2.symm.trans hev)
      simp only [pkt, unpackPairProof_bmTuple2] at hval
      dsimp only [Q]
      cases hzu : unpackPairProof z with
      | none => rw [hzu] at hval; simp at hval
      | some xu =>
          rcases xu with ⟨x, u⟩
          dsimp only
          rw [hzu] at hval
          dsimp only at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hval
          have hv_mem : v ∈ ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2) :=
            (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr hval.2.1
          have hex_find : ∃ w, (ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2)).find? (fun v =>
              !(BinaryMachine.evaluate p (bmTuple3 x u v)
                (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true)) = some w :=
            list_find?_eq_some_of_exists ⟨v, hv_mem, by rw [Bool.not_eq_true']; exact hval.2.2⟩
          rcases hex_find with ⟨w, hw⟩
          simp only [hval.1, decide_true, Bool.true_and, hw]
  have hQ_co : ClockedAlternationCore.InBM_NP (fun z => !Q z) :=
    unSatWord_inBM_NP_collapses_coNP_to_NP hunsat Q hQ_np
  obtain ⟨q, d1, l1, dt, lt, hq⟩ := hQ_co
  obtain ⟨po, co, ko, hpo⟩ :=
    valPolyComp_to_bm (vp_valSigma2OuterCheck q c1 k1 d1 l1 dt lt)
      (valSigma2OuterCheck_word q c1 k1 d1 l1 dt lt)
  let cPi := 2 * c1 + d1 * (2 * c1 + 4) ^ l1 + 2
  let kPi := max k1 ((max k1 1 + 1) * l1)
  refine ⟨po, cPi, kPi, co, ko, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨u, hu_len, hu_all⟩ := (hspec x).mp hx
    have hnotQ : (Bool.not (Q (bmTuple2 x u))) = true := by
      simp only [Bool.not_eq_true', Q, unpackPairProof_bmTuple2, hu_len, decide_true, Bool.true_and]
      cases hfd : (ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2)).find? (fun v =>
          !(BinaryMachine.evaluate p (bmTuple3 x u v)
            (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true)) with
      | none => rfl
      | some v =>
          have hv_len : v.length ≤ c2 * (x.length + 1) ^ k2 :=
            (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp (List.mem_of_find?_eq_some hfd)
          have hbad := List.find?_some hfd
          have hok : BinaryMachine.evaluate p (bmTuple3 x u v)
              (ct * ((bmTuple3 x u v).length + 2) ^ kt) = some true := by
            simpa only [bmEvaluate_eq_evaluate] using hu_all v hv_len
          simp only [hok, beq_self_eq_true, Bool.not_true] at hbad
          cases hbad
    obtain ⟨w, hw_len, hw_eval⟩ := (hq (bmTuple2 x u)).mp hnotQ
    let pi := bmTuple2 u w
    have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hxu_len : (bmTuple2 x u).length + 1 ≤ (2 * c1 + 4) * (x.length + 1) ^ max k1 1 := by
      rw [bmTuple2_length]
      have hk1 : k1 ≤ max k1 1 := Nat.le_max_left _ _
      have hxpow : x.length + 1 ≤ (x.length + 1) ^ max k1 1 :=
        Nat.le_self_pow (by omega : max k1 1 ≠ 0) (x.length + 1)
      have hu' : u.length ≤ c1 * (x.length + 1) ^ max k1 1 :=
        Nat.le_trans hu_len (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hx1 hk1))
      have h1pow : 1 ≤ (x.length + 1) ^ max k1 1 := Nat.one_le_pow _ _ hx1
      calc 2 * x.length + u.length + 1 + 1
          ≤ 2 * (x.length + 1) ^ max k1 1 + c1 * (x.length + 1) ^ max k1 1 +
              2 * (x.length + 1) ^ max k1 1 := by omega
        _ = (c1 + 4) * (x.length + 1) ^ max k1 1 := by ring
        _ ≤ (2 * c1 + 4) * (x.length + 1) ^ max k1 1 := by nlinarith
    have hw_x : w.length ≤ d1 * (2 * c1 + 4) ^ l1 * (x.length + 1) ^ ((max k1 1) * l1) := by
      calc w.length
          ≤ d1 * ((bmTuple2 x u).length + 1) ^ l1 := hw_len
        _ ≤ d1 * ((2 * c1 + 4) * (x.length + 1) ^ max k1 1) ^ l1 :=
            Nat.mul_le_mul_left d1 (Nat.pow_le_pow_left hxu_len l1)
        _ = d1 * ((2 * c1 + 4) ^ l1 * ((x.length + 1) ^ max k1 1) ^ l1) := by rw [Nat.mul_pow]
        _ = d1 * (2 * c1 + 4) ^ l1 * (x.length + 1) ^ (max k1 1 * l1) := by
            rw [← Nat.pow_mul, Nat.mul_assoc]
    have hpi_len : pi.length ≤ cPi * (x.length + 1) ^ kPi := by
      dsimp only [pi]; rw [bmTuple2_length]
      have h1pow : 1 ≤ (x.length + 1) ^ kPi := Nat.one_le_pow _ _ hx1
      have hk1_pi : k1 ≤ kPi := Nat.le_max_left _ _
      have hkl_pi : max k1 1 * l1 ≤ kPi := by
        have hlt : max k1 1 * l1 ≤ (max k1 1 + 1) * l1 := Nat.mul_le_mul_right l1 (Nat.le_succ _)
        exact Nat.le_trans hlt (Nat.le_max_right _ _)
      have hu' : u.length ≤ c1 * (x.length + 1) ^ kPi :=
        Nat.le_trans hu_len (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hx1 hk1_pi))
      have hw' : w.length ≤ d1 * (2 * c1 + 4) ^ l1 * (x.length + 1) ^ kPi :=
        Nat.le_trans hw_x (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 hkl_pi))
      dsimp only [cPi]
      nlinarith
    refine ⟨pi, hpi_len, ?_⟩
    have hev := hpo (bmTuple2 x pi)
    have hw_eval' : BinaryMachine.evaluate q (bmTuple2 (bmTuple2 x u) w)
        (dt * ((bmTuple2 (bmTuple2 x u) w).length + 2) ^ lt) = some true := by
      simpa only [bmEvaluate_eq_evaluate] using hw_eval
    simp only [unpackPairProof_bmTuple2, pi, hu_len, hw_len, decide_true, hw_eval',
      beq_self_eq_true, Bool.and_self] at hev
    exact bmEvaluate_mono_fuel
      (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega : (bmTuple2 x pi).length + 1 ≤
        (bmTuple2 x pi).length + 2) ko))
      (by simpa only [bmEvaluate_eq_evaluate] using hev)
  · rintro ⟨pi, _, hev⟩
    let pkt := bmTuple2 x pi
    have hchk := hpo pkt
    rw [← bmEvaluate_eq_evaluate] at hchk
    have hchk2 := bmEvaluate_mono_fuel
      (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega : pkt.length + 1 ≤ pkt.length + 2) ko)) hchk
    have hval : (match unpackPairProof pkt with
        | none => false
        | some (x', pi') =>
            match unpackPairProof pi' with
            | none => false
            | some (u, w) =>
                decide (u.length ≤ c1 * (x'.length + 1) ^ k1) &&
                  (decide (w.length ≤ d1 * ((bmTuple2 x' u).length + 1) ^ l1) &&
                  (BinaryMachine.evaluate q (bmTuple2 (bmTuple2 x' u) w)
                    (dt * ((bmTuple2 (bmTuple2 x' u) w).length + 2) ^ lt) == some true))) = true :=
      Option.some.inj (hchk2.symm.trans hev)
    simp only [pkt, unpackPairProof_bmTuple2] at hval
    cases hpi : unpackPairProof pi with
    | none => rw [hpi] at hval; simp at hval
    | some uw =>
        rcases uw with ⟨u, w⟩
        rw [hpi] at hval
        dsimp only at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
        rw [← bmEvaluate_eq_evaluate] at hval
        have hnotQ : (Bool.not (Q (bmTuple2 x u))) = true :=
          (hq (bmTuple2 x u)).mpr ⟨w, hval.2.1, hval.2.2⟩
        refine (hspec x).mpr ⟨u, hval.1, fun v hv_len => ?_⟩
        by_contra hbad
        have hv_mem : v ∈ ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2) :=
          (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr hv_len
        have hb_eq : BinaryMachine.evaluate p (bmTuple3 x u v)
            (ct * ((bmTuple3 x u v).length + 2) ^ kt) ≠ some true := by
          simpa only [bmEvaluate_eq_evaluate] using hbad
        have hpv_ex : ∃ v ∈ ConstructiveKarpLipton.wordsUpTo (c2 * (x.length + 1) ^ k2),
            (!(BinaryMachine.evaluate p (bmTuple3 x u v)
              (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true)) = true :=
          ⟨v, hv_mem, by rw [Bool.not_eq_true']; exact beq_false_of_ne hb_eq⟩
        obtain ⟨v', hv'⟩ := list_find?_eq_some_of_exists hpv_ex
        simp only [Q, unpackPairProof_bmTuple2, hval.1, decide_true, Bool.true_and, hv',
          Bool.not_true] at hnotQ
        cases hnotQ

/-- Under `InBM_NP unSatWord`, every `InBM_Pi2` language collapses into `InBM_NP`. -/
theorem inBM_pi2_subset_inBM_np
    (hunsat : ClockedAlternationCore.InBM_NP unSatWord)
    {L : List Bool → Bool} (hL : InBM_Pi2 L) :
    ClockedAlternationCore.InBM_NP L := by
  obtain ⟨p, c1, k1, c2, k2, ct, kt, hspec⟩ := hL
  obtain ⟨pn, cn, kn, hpn⟩ :=
    valPolyComp_to_bm (vp_comp vp_valNot (vp_valRunBM p ct kt))
      (fun w => by
        rw [valRunBM_eq, valNot_bool])
  have hneg_sig2 : InBM_Sigma2 (fun x => !L x) := by
    refine ⟨pn, c1, k1, c2, k2, cn, kn, fun x => ?_⟩
    have hiff : (Bool.not (L x)) = true ↔ L x = false := by rw [Bool.not_eq_true']
    change (Bool.not (L x)) = true ↔ _
    rw [hiff]
    constructor
    · intro hfalse
      have hnot : ¬ (∀ u, u.length ≤ c1 * (x.length + 1) ^ k1 →
          ∃ v, v.length ≤ c2 * (x.length + 1) ^ k2 ∧
            bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) = some true) := by
        intro htrue
        rw [(hspec x).mpr htrue] at hfalse
        cases hfalse
      push Not at hnot
      obtain ⟨u, hu, hno⟩ := hnot
      refine ⟨u, hu, fun v hv => ?_⟩
      have hne : bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) ≠ some true :=
        fun h => hno v hv h
      rw [bmEvaluate_eq_evaluate] at hne
      have hbeq : (BinaryMachine.evaluate p (bmTuple3 x u v)
          (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true) = false :=
        beq_false_of_ne hne
      have hpe : BinaryMachine.evaluate pn (bmTuple3 x u v)
          (cn * ((bmTuple3 x u v).length + 1) ^ kn) = some true := by
        have hp := hpn (bmTuple3 x u v)
        rw [hbeq] at hp
        exact hp
      rw [← bmEvaluate_eq_evaluate] at hpe
      exact bmEvaluate_mono_fuel
        (Nat.mul_le_mul_left cn (Nat.pow_le_pow_left (by omega : (bmTuple3 x u v).length + 1 ≤
          (bmTuple3 x u v).length + 2) kn)) hpe
    · rintro ⟨u, hu, hall⟩
      cases hLx : L x with
      | false => rfl
      | true =>
          obtain ⟨v, hv, hev⟩ := (hspec x).mp hLx u hu
          have hn1 := hall v hv
          have hn0 := hpn (bmTuple3 x u v)
          rw [← bmEvaluate_eq_evaluate] at hn0
          have hn2 := bmEvaluate_mono_fuel
            (Nat.mul_le_mul_left cn (Nat.pow_le_pow_left (by omega : (bmTuple3 x u v).length + 1 ≤
              (bmTuple3 x u v).length + 2) kn)) hn0
          have hsome := hn2.symm.trans hn1
          have hbool := Option.some.inj hsome
          have hev' : BinaryMachine.evaluate p (bmTuple3 x u v)
              (ct * ((bmTuple3 x u v).length + 2) ^ kt) = some true := by
            simpa only [bmEvaluate_eq_evaluate] using hev
          simp only [hev', beq_self_eq_true, Bool.not_true] at hbool
          cases hbool
  have hneg_np : ClockedAlternationCore.InBM_NP (fun x => !L x) :=
    inBM_sigma2_subset_inBM_np hunsat hneg_sig2
  have hdbl : ClockedAlternationCore.InBM_NP (fun x => !(!L x)) :=
    unSatWord_inBM_NP_collapses_coNP_to_NP hunsat (fun x => !L x) hneg_np
  simpa only [Bool.not_not] using hdbl

private def cappedDoubleUnaryStep (a : Val) : Val :=
  let cur := valReplicateBy (valFst (valSnd a)) .nil
  let capU := valSnd (valSnd a)
  let dbl := valAppend cur cur
  match valDropBy capU dbl with
  | .nil => dbl
  | .cons _ _ => valReplicateBy capU .nil

private theorem vp_cappedDoubleUnaryStep : ValPolyComp cappedDoubleUnaryStep :=
  vp_let (vp_map2 vp_valReplicateBy (vp_fstOf vp_snd) (vp_const .nil))
    (vp_let (vp_map2 vp_valAppend vp_fst vp_fst)
      (vp_ite (vp_map2 vp_valDropBy (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))) vp_fst)
        (vp_map2 vp_valReplicateBy (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))) (vp_const .nil))
        vp_fst))

private theorem encSize_unaryVal (n : Nat) : encSize (unaryVal n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hnil : encSize .nil = 1 := rfl
      change 1 + encSize .nil + encSize (unaryVal n) = 2 * (n + 1) + 1
      rw [hnil, ih]
      omega

private theorem valIsNilList_valReplicateBy (u : Val) :
    encSize (valReplicateBy u .nil) ≤ 3 * valSpineLen u + 1 := by
  rw [valReplicateBy_nil, encSize_unaryVal]
  omega

private theorem valSpineLen_valRevAppend (u v : Val) :
    valSpineLen (valRevAppend u v) = valSpineLen u + valSpineLen v := by
  induction u generalizing v with
  | nil => change valSpineLen v = 0 + valSpineLen v; omega
  | cons h t _ ih =>
      change valSpineLen (valRevAppend t (.cons h v)) = (1 + valSpineLen t) + valSpineLen v
      rw [ih (.cons h v)]
      change valSpineLen t + (1 + valSpineLen v) = (1 + valSpineLen t) + valSpineLen v
      omega

private theorem valSpineLen_valAppend (u v : Val) :
    valSpineLen (valAppend u v) = valSpineLen u + valSpineLen v := by
  dsimp only [valAppend, valRev]
  rw [valSpineLen_valRevAppend, valSpineLen_valRevAppend]
  change valSpineLen u + 0 + valSpineLen v = valSpineLen u + valSpineLen v
  omega

private theorem valSpineLen_valReplicateBy_nil (u : Val) :
    valSpineLen (valReplicateBy u .nil) = valSpineLen u := by
  rw [valReplicateBy_nil, valSpineLen_unaryVal]

private theorem valCappedDoubleUnaryStep_sz (h ac ct : Val) :
    encSize (cappedDoubleUnaryStep (.cons h (.cons ac ct))) ≤ 6 * encSize ct + 2 := by
  dsimp only [cappedDoubleUnaryStep, valFst_cons, valSnd_cons]
  have hcap : valSpineLen ct ≤ encSize ct := valSpineLen_le_encSize ct
  cases hdb : valDropBy ct (valAppend (valReplicateBy ac .nil) (valReplicateBy ac .nil)) with
  | nil =>
      rw [valDropBy_eq_nil_iff, valSpineLen_valAppend, valSpineLen_valReplicateBy_nil] at hdb
      rw [valReplicateBy_nil, valAppend_unary, encSize_unaryVal]
      have hsp : valSpineLen (unaryVal (valSpineLen ac)) = valSpineLen ac := valSpineLen_unaryVal _
      omega
  | cons _ _ =>
      exact Nat.le_trans (valIsNilList_valReplicateBy ct) (by omega)

private def valCappedPow2Iter (kMul : Nat) (x capU : Val) : Val :=
  Nat.rec (.cons .nil .nil) (fun _ acc => valFoldAux cappedDoubleUnaryStep x acc capU) kMul

private theorem valCappedPow2Iter_eq (kMul : Nat) (x : List Bool) (C : Nat) (hC : 1 ≤ C) :
    valCappedPow2Iter kMul (wordToVal x) (unaryVal C) =
      unaryVal (min (2 ^ (kMul * x.length)) C) := by
  have hiter : ∀ (xs : List Bool) (m : Nat), 1 ≤ m → m ≤ C →
      valFoldAux cappedDoubleUnaryStep (wordToVal xs) (unaryVal m) (unaryVal C) =
        unaryVal (min (2 ^ xs.length * m) C) := by
    intro xs; induction xs with
    | nil =>
        intro m _ hmC
        simp only [wordToVal, listToVal, valFoldAux, List.length_nil, Nat.pow_zero, Nat.one_mul,
          Nat.min_eq_left hmC]
    | cons b bs ih =>
        intro m hm1 hmC
        have hstep : cappedDoubleUnaryStep (.cons (boolToVal b) (.cons (unaryVal m) (unaryVal C))) =
            unaryVal (min (2 * m) C) := by
          dsimp only [cappedDoubleUnaryStep, valFst_cons, valSnd_cons]
          rw [valReplicateBy_nil, valSpineLen_unaryVal, valAppend_unary]
          have h2m : m + m = 2 * m := by omega
          rw [h2m]
          by_cases hle : 2 * m ≤ C
          · have hnil : valDropBy (unaryVal C) (unaryVal (2 * m)) = .nil :=
              (valDropBy_eq_nil_iff _ _).mpr (by rw [valSpineLen_unaryVal, valSpineLen_unaryVal]; exact hle)
            rw [hnil, Nat.min_eq_left hle]
          · have hnot : valDropBy (unaryVal C) (unaryVal (2 * m)) ≠ .nil := fun h => by
              rw [valDropBy_eq_nil_iff, valSpineLen_unaryVal, valSpineLen_unaryVal] at h
              exact hle h
            cases hv : valDropBy (unaryVal C) (unaryVal (2 * m)) with
            | nil => exact absurd hv hnot
            | cons _ _ =>
                dsimp only
                rw [valReplicateBy_nil, valSpineLen_unaryVal, Nat.min_eq_right (by omega)]
        change valFoldAux cappedDoubleUnaryStep (wordToVal bs)
            (cappedDoubleUnaryStep (.cons (boolToVal b) (.cons (unaryVal m) (unaryVal C)))) (unaryVal C) = _
        rw [hstep]
        have hmin1 : 1 ≤ min (2 * m) C := Nat.le_min.mpr ⟨by omega, hC⟩
        have hminC : min (2 * m) C ≤ C := Nat.min_le_right _ _
        rw [ih (min (2 * m) C) hmin1 hminC]
        congr 1
        by_cases hle : 2 * m ≤ C
        · rw [Nat.min_eq_left hle, List.length_cons, Nat.pow_succ]
          ring_nf
        · have hmC' : min (2 * m) C = C := Nat.min_eq_right (by omega)
          rw [hmC']
          have h1 : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ 2 (by decide)
          have h2 : C ≤ 2 ^ bs.length * C := Nat.le_mul_of_pos_left C h1
          have h3 : C ≤ 2 ^ (bs.length + 1) * m := by
            rw [Nat.pow_succ]
            have : C ≤ 2 * m := by omega
            calc C ≤ 2 * m := this
              _ ≤ 2 ^ bs.length * (2 * m) := Nat.le_mul_of_pos_left _ h1
              _ = 2 ^ bs.length * 2 * m := by ring
          rw [Nat.min_eq_right h2, List.length_cons, Nat.min_eq_right h3]
  induction kMul with
  | zero =>
      simp only [valCappedPow2Iter, Nat.zero_mul, Nat.pow_zero, Nat.min_eq_left hC]
      rfl
  | succ k ih =>
      dsimp only [valCappedPow2Iter] at ih ⊢
      rw [ih]
      have hmin1 : 1 ≤ min (2 ^ (k * x.length)) C := Nat.le_min.mpr ⟨Nat.one_le_pow _ 2 (by decide), hC⟩
      have hminC : min (2 ^ (k * x.length)) C ≤ C := Nat.min_le_right _ _
      rw [hiter x (min (2 ^ (k * x.length)) C) hmin1 hminC]
      congr 1
      by_cases hle : 2 ^ (k * x.length) ≤ C
      · rw [Nat.min_eq_left hle, Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (k * x.length))]
      · have hmin_k : min (2 ^ (k * x.length)) C = C := Nat.min_eq_right (Nat.le_of_not_le hle)
        rw [hmin_k]
        have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ 2 (by decide)
        have h2 : C ≤ 2 ^ x.length * C := Nat.le_mul_of_pos_left C h1
        have h3 : C ≤ 2 ^ ((k + 1) * x.length) := by
          have : k * x.length ≤ (k + 1) * x.length := by nlinarith
          exact Nat.le_trans (by omega) (Nat.pow_le_pow_right (by decide) this)
        rw [Nat.min_eq_right h2, Nat.min_eq_right h3]

private theorem valCappedPow2Iter_spine_eq (kMul : Nat) (x : List Bool) (u : Val)
    (hu : 1 ≤ valSpineLen u) :
    valCappedPow2Iter kMul (wordToVal x) u =
      unaryVal (min (2 ^ (kMul * x.length)) (valSpineLen u)) := by
  have hrep : ∀ k : Nat, valCappedPow2Iter k (wordToVal x) u =
      valCappedPow2Iter k (wordToVal x) (unaryVal (valSpineLen u)) := by
    have hstep : ∀ (xs : List Bool) (a : Val),
        valFoldAux cappedDoubleUnaryStep (wordToVal xs) a u =
          valFoldAux cappedDoubleUnaryStep (wordToVal xs) a (unaryVal (valSpineLen u)) := by
      intro xs; induction xs with
      | nil => intro a; rfl
      | cons b bs ih =>
          intro a
          have hs : cappedDoubleUnaryStep (.cons (boolToVal b) (.cons a u)) =
              cappedDoubleUnaryStep (.cons (boolToVal b) (.cons a (unaryVal (valSpineLen u)))) := by
            dsimp only [cappedDoubleUnaryStep, valFst_cons, valSnd_cons]
            have hd := valDropBy_eq_nil_iff u (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil))
            have hd' := valDropBy_eq_nil_iff (unaryVal (valSpineLen u))
              (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil))
            rw [valSpineLen_unaryVal] at hd'
            by_cases hle : valSpineLen (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil)) ≤
                valSpineLen u
            · rw [hd.mpr hle, hd'.mpr hle]
            · have hn1 : valDropBy u (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil)) ≠ .nil :=
                fun hh => hle (hd.mp hh)
              have hn2 : valDropBy (unaryVal (valSpineLen u))
                  (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil)) ≠ .nil :=
                fun hh => hle (hd'.mp hh)
              cases hc1 : valDropBy u (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil)) with
              | nil => exact absurd hc1 hn1
              | cons _ _ =>
                  cases hc2 : valDropBy (unaryVal (valSpineLen u))
                      (valAppend (valReplicateBy a .nil) (valReplicateBy a .nil)) with
                  | nil => exact absurd hc2 hn2
                  | cons _ _ =>
                      dsimp only
                      rw [valReplicateBy_nil, valReplicateBy_nil, valSpineLen_unaryVal]
          change valFoldAux cappedDoubleUnaryStep (wordToVal bs)
              (cappedDoubleUnaryStep (.cons (boolToVal b) (.cons a u))) u =
            valFoldAux cappedDoubleUnaryStep (wordToVal bs)
              (cappedDoubleUnaryStep (.cons (boolToVal b) (.cons a (unaryVal (valSpineLen u)))))
              (unaryVal (valSpineLen u))
          rw [hs, ih]
    intro k; induction k with
    | zero => rfl
    | succ k ihk =>
        change valFoldAux cappedDoubleUnaryStep (wordToVal x) (valCappedPow2Iter k (wordToVal x) u) u =
          valFoldAux cappedDoubleUnaryStep (wordToVal x)
            (valCappedPow2Iter k (wordToVal x) (unaryVal (valSpineLen u))) (unaryVal (valSpineLen u))
        rw [ihk, hstep]
  rw [hrep]
  exact valCappedPow2Iter_eq kMul x (valSpineLen u) hu

private theorem vp_valCappedPow2Iter (kMul : Nat) :
    ValPolyComp (fun a => valCappedPow2Iter kMul (valFst a) (valSnd a)) := by
  have hfold_comp : ∀ (f : Val → Val), ValPolyComp f →
      ValPolyComp (fun a => valFoldAux cappedDoubleUnaryStep (valFst a) (f a) (valSnd a)) := by
    intro f hf
    refine vp_fold vp_cappedDoubleUnaryStep
      ⟨8, 1, by decide, fun x ac ct => ?_⟩ vp_fst hf vp_snd
    cases x with
    | nil =>
        simp only [valFoldBound, Nat.pow_one, encSize]
        have := encSize_pos ac; have := encSize_pos ct; omega
    | cons hd tl =>
        have hbd : ∀ xs cur : Val,
            encSize cur ≤ 6 * encSize ct + 2 →
            valFoldBound cappedDoubleUnaryStep xs cur ct
              (8 * (encSize (.cons (.cons hd tl) (.cons ac ct))) ^ 1) := by
          intro xs; induction xs with
          | nil =>
              intro cur hcur
              dsimp only [valFoldBound]; simp only [Nat.pow_one]
              have hc : encSize ct + 2 ≤ encSize (.cons (.cons hd tl) (.cons ac ct)) := by
                have := encSize_pos (.cons hd tl); have := encSize_pos ac
                simp only [encSize]; omega
              omega
          | cons h tl' _ iht =>
              intro cur hcur
              have hN : 6 * encSize ct + 2 ≤
                  8 * (encSize (.cons (.cons hd tl) (.cons ac ct))) ^ 1 := by
                simp only [Nat.pow_one, encSize]
                have := encSize_pos (.cons hd tl); have := encSize_pos ac; omega
              exact ⟨Nat.le_trans hcur hN, iht _ (valCappedDoubleUnaryStep_sz h cur ct)⟩
        have hN1 : encSize ac ≤ 8 * (encSize (.cons (.cons hd tl) (.cons ac ct))) ^ 1 := by
          simp only [Nat.pow_one, encSize]; omega
        exact ⟨hN1, hbd tl _ (valCappedDoubleUnaryStep_sz hd ac ct)⟩
  induction kMul with
  | zero => exact vp_const (.cons .nil .nil)
  | succ _ ih => exact hfold_comp _ ih

private def valExpSigma2InnerCheck (p : BinaryMachine.Program)
    (c1 k1 c2 k2 ct kt k0 : Nat) (pkt : Val) : Val :=
  match valUnpackPairProof pkt with
  | .nil => .nil
  | .cons _ zw2 =>
      let z := valFst zw2
      let w2 := valSnd zw2
      match valUnpackPairProof z with
      | .nil => .nil
      | .cons _ pi =>
          let pad := valFst pi
          let inner := valSnd pi
          match valUnpackPairProof inner with
          | .nil => .nil
          | .cons _ xw1 =>
              let x := valFst xw1
              let w1 := valSnd xw1
              let capU := .cons .nil pad
              let padAllFalse := valAll (fun a => valNot (valFst a)) pad .nil
              let targetPadU := valCappedPow2Iter k0 x capU
              let padOk := valAnd (.cons padAllFalse (valNatEq (.cons (valListLen pad) (valListLen targetPadU))))
              let w1BoundU := valCappedPow2Iter k1 x capU
              let w1Ok := valNatLe (.cons (valListLen w1) (valNatMul (.cons (natToVal c1) (valListLen w1BoundU))))
              let w2BoundU := valCappedPow2Iter k2 x capU
              let w2Ok := valNatLe (.cons (valListLen w2) (valNatMul (.cons (natToVal c2) (valListLen w2BoundU))))
              let fuelU := valUnaryScale ct (valCappedPow2Iter kt x capU)
              let evalPkt := valPairProof x (valPairProof w1 w2)
              let bmOk := valBmEvaluate p fuelU evalPkt
              valAnd (.cons padOk (valAnd (.cons w1Ok (valAnd (.cons w2Ok (valNot bmOk))))))

private theorem valExpSigma2InnerCheck_word (p : BinaryMachine.Program)
    (c1 k1 c2 k2 ct kt k0 : Nat) (hk0 : k1 ≤ k0 ∧ k2 ≤ k0 ∧ kt ≤ k0) (pkt : List Bool) :
    valExpSigma2InnerCheck p c1 k1 c2 k2 ct kt k0 (wordToVal pkt) =
      boolToVal (match unpackPairProof pkt with
        | none => false
        | some (z, w2) =>
            match unpackPairProof z with
            | none => false
            | some (pad, inner) =>
                match unpackPairProof inner with
                | none => false
                | some (x, w1) =>
                    (pad == List.replicate (2 ^ (k0 * x.length)) false) &&
                      decide (w1.length ≤ c1 * 2 ^ (k1 * x.length)) &&
                      (decide (w2.length ≤ c2 * 2 ^ (k2 * x.length)) &&
                        !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
                          (ct * 2 ^ (kt * x.length)) == some true))) := by
  dsimp only [valExpSigma2InnerCheck]
  rw [valUnpackPairProof_word]
  cases h1 : unpackPairProof pkt with
  | none => rfl
  | some zw2 =>
      rcases zw2 with ⟨z, w2⟩
      dsimp only [optToVal, valFst_cons, valSnd_cons]
      rw [valUnpackPairProof_word]
      cases h2 : unpackPairProof z with
      | none => rfl
      | some pi =>
          rcases pi with ⟨pad, inner⟩
          dsimp only [optToVal, valFst_cons, valSnd_cons]
          rw [valUnpackPairProof_word]
          cases h3 : unpackPairProof inner with
          | none => rfl
          | some xw1 =>
              rcases xw1 with ⟨x, w1⟩
              dsimp only [optToVal, valFst_cons, valSnd_cons]
              have hcap : valSpineLen (Val.cons .nil (wordToVal pad)) = pad.length + 1 := by
                simp [valSpineLen, valSpineLen_wordToVal, Nat.add_comm]
              have hiter : ∀ k, valCappedPow2Iter k (wordToVal x) (.cons .nil (wordToVal pad)) =
                  unaryVal (min (2 ^ (k * x.length)) (pad.length + 1)) := fun k => by
                rw [valCappedPow2Iter_spine_eq k x _ (by omega), hcap]
              have hall_false : valAll (fun a => valNot (valFst a)) (wordToVal pad) .nil =
                  boolToVal (pad.all fun b => !b) := by
                rw [wordToVal_eq_listToVal]
                exact valAll_list boolToVal (fun a => valNot (valFst a)) (fun b => !b) .nil
                  (fun b => by cases b <;> rfl) pad
              rw [hall_false, hiter k0, hiter k1, hiter k2, hiter kt]
              have hlen_u : ∀ m, valListLen (unaryVal m) = natToVal m := fun m => by
                rw [valListLen_eq, valSpineLen_unaryVal]
              rw [hlen_u, hlen_u, hlen_u, valListLen_word, valListLen_word,
                valListLen_word, valNatEq_nat]
              by_cases hpad : pad = List.replicate (2 ^ (k0 * x.length)) false
              · subst hpad
                have hmin_k0 :
                    min (2 ^ (k0 * x.length))
                      (List.length (List.replicate (2 ^ (k0 * x.length)) false) + 1) =
                    2 ^ (k0 * x.length) := by
                  simp only [List.length_replicate]; exact Nat.min_eq_left (Nat.le_succ _)
                have hpow_le : ∀ j, j ≤ k0 →
                    min (2 ^ (j * x.length)) (List.length (List.replicate (2 ^ (k0 * x.length)) false) + 1) =
                      2 ^ (j * x.length) := fun j hj => by
                  simp only [List.length_replicate]
                  exact Nat.min_eq_left (Nat.le_trans
                    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj)) (Nat.le_succ _))
                rw [hmin_k0, hpow_le k1 hk0.1, hpow_le k2 hk0.2.1, hpow_le kt hk0.2.2]
                simp only [List.all_replicate, Bool.not_false, ite_self, List.length_replicate,
                  decide_true, beq_self_eq_true, Bool.true_and]
                rw [valAnd_bool, valNatMul_nat, valNatMul_nat, valNatLe_nat, valNatLe_nat,
                  valUnaryScale_unary, valPairProof_word, valPairProof_word,
                  valBmEvaluate_eq, valNot_bool, valAnd_bool, valAnd_bool, valAnd_bool]
                rfl
              · have hfalse : (pad.all (fun b => !b) &&
                    decide (pad.length = min (2 ^ (k0 * x.length)) (pad.length + 1))) = false := by
                  by_cases ha : pad.all (fun b => !b)
                  · have hne_len : pad.length ≠ 2 ^ (k0 * x.length) := by
                      intro hlen
                      apply hpad
                      apply List.ext_getElem (by simp [hlen])
                      intro i hi1 _
                      have hmem := (List.all_eq_true.mp ha) (pad[i]'hi1) (List.getElem_mem hi1)
                      simp only [Bool.not_eq_true'] at hmem
                      simp [hmem]
                    have hne_min : pad.length ≠ min (2 ^ (k0 * x.length)) (pad.length + 1) := by
                      intro hmin
                      rcases le_or_gt (2 ^ (k0 * x.length)) pad.length with hle | hlt
                      · rw [Nat.min_eq_left (Nat.le_trans hle (Nat.le_succ _))] at hmin
                        exact hne_len hmin
                      · rw [Nat.min_eq_right hlt] at hmin
                        omega
                    simp [ha, hne_min]
                  · simp [ha]
                have hfalse_and : valAnd (.cons (boolToVal (pad.all fun b => !b))
                    (boolToVal (decide (pad.length = min (2 ^ (k0 * x.length)) (pad.length + 1))))) =
                    boolToVal false := by
                  rw [valAnd_bool, hfalse]
                have heq_f : (pad == List.replicate (2 ^ (k0 * x.length)) false) = false :=
                  beq_false_of_ne hpad
                rw [hfalse_and, heq_f]
                change valAnd (.cons .nil _) = .nil
                rfl

private theorem vp_valExpSigma2InnerCheck (p : BinaryMachine.Program)
    (c1 k1 c2 k2 ct kt k0 : Nat) :
    ValPolyComp (valExpSigma2InnerCheck p c1 k1 c2 k2 ct kt k0) := by
  have hLeaf : ValPolyComp (fun a =>
      let xw1 := valFst a
      let pi := valFst (valSnd a)
      let zw2 := valFst (valSnd (valSnd a))
      let pad := valFst pi
      let w2 := valSnd zw2
      let x := valFst xw1
      let w1 := valSnd xw1
      let capU := .cons .nil pad
      let padAllFalse := valAll (fun a => valNot (valFst a)) pad .nil
      let targetPadU := valCappedPow2Iter k0 x capU
      let padOk := valAnd (.cons padAllFalse (valNatEq (.cons (valListLen pad) (valListLen targetPadU))))
      let w1BoundU := valCappedPow2Iter k1 x capU
      let w1Ok := valNatLe (.cons (valListLen w1) (valNatMul (.cons (natToVal c1) (valListLen w1BoundU))))
      let w2BoundU := valCappedPow2Iter k2 x capU
      let w2Ok := valNatLe (.cons (valListLen w2) (valNatMul (.cons (natToVal c2) (valListLen w2BoundU))))
      let fuelU := valUnaryScale ct (valCappedPow2Iter kt x capU)
      let evalPkt := valPairProof x (valPairProof w1 w2)
      let bmOk := valBmEvaluate p fuelU evalPkt
      valAnd (.cons padOk (valAnd (.cons w1Ok (valAnd (.cons w2Ok (valNot bmOk))))))) := by
    have hx := vp_fstOf vp_fst
    have hw1 := vp_sndOf vp_fst
    have hpad := vp_fstOf vp_p2
    have hw2 := vp_sndOf vp_p3
    have hcap := vp_pair (vp_const .nil) hpad
    have hpadAF := vp_valAll (vp_comp vp_valNot vp_fst) hpad (vp_const .nil)
    have htp := vp_map2 (vp_valCappedPow2Iter k0) hx hcap
    have hpadOk := vp_comp vp_valAnd
      (vp_pair hpadAF (vp_map2 vp_valNatEq (vp_comp vp_valListLen hpad) (vp_comp vp_valListLen htp)))
    have hw1B := vp_map2 (vp_valCappedPow2Iter k1) hx hcap
    have hw1Ok := vp_map2 vp_valNatLe (vp_comp vp_valListLen hw1)
      (vp_map2 vp_valNatMul (vp_const (natToVal c1)) (vp_comp vp_valListLen hw1B))
    have hw2B := vp_map2 (vp_valCappedPow2Iter k2) hx hcap
    have hw2Ok := vp_map2 vp_valNatLe (vp_comp vp_valListLen hw2)
      (vp_map2 vp_valNatMul (vp_const (natToVal c2)) (vp_comp vp_valListLen hw2B))
    have hfuel := vp_comp (vp_valUnaryScale ct) (vp_map2 (vp_valCappedPow2Iter kt) hx hcap)
    have hpkt := vp_map2 vp_valPairProof hx (vp_map2 vp_valPairProof hw1 hw2)
    have hbm := vp_map2 (vp_valBmEvaluate p) hfuel hpkt
    exact vp_comp vp_valAnd (vp_pair hpadOk (vp_comp vp_valAnd (vp_pair hw1Ok (vp_comp vp_valAnd (vp_pair hw2Ok
      (vp_comp vp_valNot hbm))))))
  have hMid2 := vp_opt_bind (vp_comp vp_valUnpackPairProof (vp_sndOf vp_fst)) hLeaf
  have hMid1 := vp_opt_bind (vp_comp vp_valUnpackPairProof (vp_fstOf vp_fst)) hMid2
  have hTop := vp_opt_bind vp_valUnpackPairProof hMid1
  refine valPolyComp_congr (fun pkt => ?_) hTop
  dsimp only [valExpSigma2InnerCheck]
  cases valUnpackPairProof pkt with
  | nil => rfl
  | cons _ zw2 =>
      dsimp only [valFst_cons, valSnd_cons]
      cases valUnpackPairProof (valFst zw2) with
      | nil => rfl
      | cons _ pi =>
          dsimp only [valFst_cons, valSnd_cons]
          cases valUnpackPairProof (valSnd pi) with
          | nil => rfl
          | cons _ xw1 => rfl

private def valExpSigma2OuterCheck (q : BinaryMachine.Program)
    (c1 k1 d1 l1 dt lt k0 : Nat) (pkt : Val) : Val :=
  let xy := valUnpairDelim pkt
  let x := valFst xy
  let y := valSnd xy
  match valUnpackPairProof y with
  | .nil => .nil
  | .cons _ pi =>
      let pad := valFst pi
      let rest := valSnd pi
      match valUnpackPairProof rest with
      | .nil => .nil
      | .cons _ ww =>
          let w1 := valFst ww
          let w := valSnd ww
          let capU := .cons .nil pad
          let padAllFalse := valAll (fun a => valNot (valFst a)) pad .nil
          let targetPadU := valCappedPow2Iter k0 x capU
          let padOk := valAnd (.cons padAllFalse (valNatEq (.cons (valListLen pad) (valListLen targetPadU))))
          let w1BoundU := valCappedPow2Iter k1 x capU
          let w1Ok := valNatLe (.cons (valListLen w1) (valNatMul (.cons (natToVal c1) (valListLen w1BoundU))))
          let z := valPairProof pad (valPairProof x w1)
          let bz := valNatAdd (.cons (valListLen z) (natToVal 1))
          let wBound := valNatMul (.cons (natToVal d1) (valNatPowConst l1 bz))
          let wOk := valNatLe (.cons (valListLen w) wBound)
          valAnd (.cons padOk (valAnd (.cons w1Ok (valAnd (.cons wOk (valRunBM q dt lt (valPairProof z w)))))))

private theorem valExpSigma2OuterCheck_word (q : BinaryMachine.Program)
    (c1 k1 d1 l1 dt lt k0 : Nat) (hk1 : k1 ≤ k0) (x y : List Bool) :
    valExpSigma2OuterCheck q c1 k1 d1 l1 dt lt k0 (wordToVal (WilliamsBinaryInstantiation.bmPairWord x y)) =
      boolToVal (match unpackPairProof y with
        | none => false
        | some (pad, rest) =>
            match unpackPairProof rest with
            | none => false
            | some (w1, w) =>
                (pad == List.replicate (2 ^ (k0 * x.length)) false) &&
                  decide (w1.length ≤ c1 * 2 ^ (k1 * x.length)) &&
                  (decide (w.length ≤ d1 * ((pairProof pad (pairProof x w1)).length + 1) ^ l1) &&
                    (BinaryMachine.evaluate q (pairProof (pairProof pad (pairProof x w1)) w)
                      (dt * ((pairProof (pairProof pad (pairProof x w1)) w).length + 2) ^ lt) ==
                      some true))) := by
  dsimp only [valExpSigma2OuterCheck]
  rw [valUnpairDelim_bmPairWord]
  dsimp only [valFst_cons, valSnd_cons]
  rw [valUnpackPairProof_word]
  cases h1 : unpackPairProof y with
  | none => rfl
  | some pi =>
      rcases pi with ⟨pad, rest⟩
      dsimp only [optToVal, valFst_cons, valSnd_cons]
      rw [valUnpackPairProof_word]
      cases h2 : unpackPairProof rest with
      | none => rfl
      | some ww =>
          rcases ww with ⟨w1, w⟩
          dsimp only [optToVal, valFst_cons, valSnd_cons]
          have hcap : valSpineLen (Val.cons .nil (wordToVal pad)) = pad.length + 1 := by
            simp [valSpineLen, valSpineLen_wordToVal, Nat.add_comm]
          have hiter : ∀ k, valCappedPow2Iter k (wordToVal x) (.cons .nil (wordToVal pad)) =
              unaryVal (min (2 ^ (k * x.length)) (pad.length + 1)) := fun k => by
            rw [valCappedPow2Iter_spine_eq k x _ (by omega), hcap]
          have hall_false : valAll (fun a => valNot (valFst a)) (wordToVal pad) .nil =
              boolToVal (pad.all fun b => !b) := by
            rw [wordToVal_eq_listToVal]
            exact valAll_list boolToVal (fun a => valNot (valFst a)) (fun b => !b) .nil
              (fun b => by cases b <;> rfl) pad
          rw [hall_false, hiter k0, hiter k1]
          have hlen_u : ∀ m, valListLen (unaryVal m) = natToVal m := fun m => by
            rw [valListLen_eq, valSpineLen_unaryVal]
          rw [hlen_u, hlen_u, valListLen_word, valNatEq_nat]
          by_cases hpad : pad = List.replicate (2 ^ (k0 * x.length)) false
          · subst hpad
            have hmin_k0 : min (2 ^ (k0 * x.length)) (List.length (List.replicate (2 ^ (k0 * x.length)) false) + 1) =
                2 ^ (k0 * x.length) := by
              simp only [List.length_replicate]; exact Nat.min_eq_left (Nat.le_succ _)
            have hmin_k1 : min (2 ^ (k1 * x.length)) (List.length (List.replicate (2 ^ (k0 * x.length)) false) + 1) =
                2 ^ (k1 * x.length) := by
              simp only [List.length_replicate]
              exact Nat.min_eq_left (Nat.le_trans
                (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk1)) (Nat.le_succ _))
            rw [hmin_k0, hmin_k1]
            simp only [List.all_replicate, Bool.not_false, ite_self, List.length_replicate,
              decide_true, beq_self_eq_true, Bool.true_and]
            rw [valAnd_bool, valListLen_word, valNatMul_nat, valNatLe_nat, valPairProof_word,
              valPairProof_word, valListLen_word, valListLen_word, valNatAdd_nat, valNatPowConst_nat,
              valNatMul_nat, valNatLe_nat, valPairProof_word, valRunBM_eq, valAnd_bool, valAnd_bool,
              valAnd_bool]
            simp only [Bool.true_and]
          · have hfalse : (pad.all (fun b => !b) &&
                decide (pad.length = min (2 ^ (k0 * x.length)) (pad.length + 1))) = false := by
              by_cases ha : pad.all (fun b => !b)
              · have hne_len : pad.length ≠ 2 ^ (k0 * x.length) := by
                  intro hlen
                  apply hpad
                  apply List.ext_getElem (by simp [hlen])
                  intro i hi1 _
                  have hmem := (List.all_eq_true.mp ha) (pad[i]'hi1) (List.getElem_mem hi1)
                  simp only [Bool.not_eq_true'] at hmem
                  simp [hmem]
                have hne_min : pad.length ≠ min (2 ^ (k0 * x.length)) (pad.length + 1) := by
                  intro hmin
                  rcases le_or_gt (2 ^ (k0 * x.length)) pad.length with hle | hlt
                  · rw [Nat.min_eq_left (Nat.le_trans hle (Nat.le_succ _))] at hmin
                    exact hne_len hmin
                  · rw [Nat.min_eq_right hlt] at hmin
                    omega
                simp [ha, hne_min]
              · simp [ha]
            have hfalse_and : valAnd (.cons (boolToVal (pad.all fun b => !b))
                (boolToVal (decide (pad.length = min (2 ^ (k0 * x.length)) (pad.length + 1))))) =
                boolToVal false := by
              rw [valAnd_bool, hfalse]
            have heq_f : (pad == List.replicate (2 ^ (k0 * x.length)) false) = false :=
              beq_false_of_ne hpad
            rw [hfalse_and, heq_f]
            change valAnd (.cons .nil _) = .nil
            rfl

private theorem vp_valExpSigma2OuterCheck (q : BinaryMachine.Program)
    (c1 k1 d1 l1 dt lt k0 : Nat) :
    ValPolyComp (valExpSigma2OuterCheck q c1 k1 d1 l1 dt lt k0) := by
  have hLeaf : ValPolyComp (fun a =>
      let ww := valFst a
      let pi := valFst (valSnd a)
      let xy := valFst (valSnd (valSnd a))
      let x := valFst xy
      let pad := valFst pi
      let w1 := valFst ww
      let w := valSnd ww
      let capU := .cons .nil pad
      let padAllFalse := valAll (fun a => valNot (valFst a)) pad .nil
      let targetPadU := valCappedPow2Iter k0 x capU
      let padOk := valAnd (.cons padAllFalse (valNatEq (.cons (valListLen pad) (valListLen targetPadU))))
      let w1BoundU := valCappedPow2Iter k1 x capU
      let w1Ok := valNatLe (.cons (valListLen w1) (valNatMul (.cons (natToVal c1) (valListLen w1BoundU))))
      let z := valPairProof pad (valPairProof x w1)
      let bz := valNatAdd (.cons (valListLen z) (natToVal 1))
      let wBound := valNatMul (.cons (natToVal d1) (valNatPowConst l1 bz))
      let wOk := valNatLe (.cons (valListLen w) wBound)
      valAnd (.cons padOk (valAnd (.cons w1Ok (valAnd (.cons wOk (valRunBM q dt lt (valPairProof z w)))))))) := by
    have hx := vp_fstOf vp_p3
    have hpad := vp_fstOf vp_p2
    have hw1 := vp_fstOf vp_fst
    have hw := vp_sndOf vp_fst
    have hcap := vp_pair (vp_const .nil) hpad
    have hpadAF := vp_valAll (vp_comp vp_valNot vp_fst) hpad (vp_const .nil)
    have htp := vp_map2 (vp_valCappedPow2Iter k0) hx hcap
    have hpadOk := vp_comp vp_valAnd
      (vp_pair hpadAF (vp_map2 vp_valNatEq (vp_comp vp_valListLen hpad) (vp_comp vp_valListLen htp)))
    have hw1B := vp_map2 (vp_valCappedPow2Iter k1) hx hcap
    have hw1Ok := vp_map2 vp_valNatLe (vp_comp vp_valListLen hw1)
      (vp_map2 vp_valNatMul (vp_const (natToVal c1)) (vp_comp vp_valListLen hw1B))
    have hz := vp_map2 vp_valPairProof hpad (vp_map2 vp_valPairProof hx hw1)
    have hbz := vp_map2 vp_valNatAdd (vp_comp vp_valListLen hz) (vp_const (natToVal 1))
    have hwb := vp_map2 vp_valNatMul (vp_const (natToVal d1)) (vp_comp (vp_valNatPowConst l1) hbz)
    have hwOk := vp_map2 vp_valNatLe (vp_comp vp_valListLen hw) hwb
    have hbm := vp_comp (vp_valRunBM q dt lt) (vp_map2 vp_valPairProof hz hw)
    exact vp_comp vp_valAnd (vp_pair hpadOk (vp_comp vp_valAnd (vp_pair hw1Ok (vp_comp vp_valAnd (vp_pair hwOk hbm)))))
  have hMid := vp_opt_bind (vp_comp vp_valUnpackPairProof (vp_sndOf vp_fst)) hLeaf
  have hOuter := vp_opt_bind (vp_comp vp_valUnpackPairProof (vp_sndOf vp_fst)) hMid
  have hTop := vp_let vp_valUnpairDelim hOuter
  refine valPolyComp_congr (fun pkt => ?_) hTop
  dsimp only [valExpSigma2OuterCheck]
  simp only [valFst_cons, valSnd_cons]
  cases valUnpackPairProof (valSnd (valUnpairDelim pkt)) with
  | nil => rfl
  | cons _ pi =>
      dsimp only [valFst_cons, valSnd_cons]
      cases valUnpackPairProof (valSnd pi) with
      | nil => rfl
      | cons _ ww => rfl

/-- Under `InBM_NP unSatWord`, every `UniformEPrMANearMaxBounds.InBM_Sigma2Exp` language
collapses into `WilliamsBinaryInstantiation.InBM_NEXP`. -/
theorem inBM_sigma2Exp_subset_inBM_nexp
    (hunsat : ClockedAlternationCore.InBM_NP unSatWord)
    {L : List Bool → Bool} (hL : UniformEPrMANearMaxBounds.InBM_Sigma2Exp L) :
    WilliamsBinaryInstantiation.InBM_NEXP L := by
  obtain ⟨p, c1, k1, c2, k2, ct, kt, hspec⟩ := hL
  let k0 := max (max k1 k2) kt + 1
  have hk0 : k1 ≤ k0 ∧ k2 ≤ k0 ∧ kt ≤ k0 := ⟨by omega, by omega, by omega⟩
  let Q : List Bool → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (pad, inner) =>
        match unpackPairProof inner with
        | none => false
        | some (x, w1) =>
            (pad == List.replicate (2 ^ (k0 * x.length)) false) &&
              decide (w1.length ≤ c1 * 2 ^ (k1 * x.length)) &&
              match (ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length))).find? (fun w2 =>
                  !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
                    (ct * 2 ^ (kt * x.length)) == some true)) with
              | some _ => true
              | none => false
  have hQ_np : ClockedAlternationCore.InBM_NP Q := by
    obtain ⟨pv, cv, kv, hpv⟩ :=
      valPolyComp_to_bm (vp_valExpSigma2InnerCheck p c1 k1 c2 k2 ct kt k0)
        (valExpSigma2InnerCheck_word p c1 k1 c2 k2 ct kt k0 hk0)
    refine ⟨pv, c2, 1, cv, kv, fun z => ?_⟩
    constructor
    · intro hz
      dsimp only [Q] at hz
      cases hzp : unpackPairProof z with
      | none => rw [hzp] at hz; cases hz
      | some pi =>
          rcases pi with ⟨pad, inner⟩
          rw [hzp] at hz
          dsimp only at hz
          cases hin : unpackPairProof inner with
          | none => rw [hin] at hz; cases hz
          | some xw1 =>
              rcases xw1 with ⟨x, w1⟩
              rw [hin] at hz
              dsimp only at hz
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
              cases hfd : (ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length))).find? (fun w2 =>
                  !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
                    (ct * 2 ^ (kt * x.length)) == some true)) with
              | none => rw [hfd] at hz; simp at hz
              | some w2 =>
                  have hw2_len : w2.length ≤ c2 * 2 ^ (k2 * x.length) :=
                    (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp (List.mem_of_find?_eq_some hfd)
                  have hw2_pred := List.find?_some hfd
                  have hpad_le_z : pad.length ≤ z.length := by
                    have hz_eq := unpackPairProof_eq_some_iff_pairProof.mp hzp
                    rw [hz_eq, pairProof_length]; omega
                  have hpow2_pad : 2 ^ (k2 * x.length) ≤ pad.length := by
                    rw [hz.1.1, List.length_replicate]
                    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk0.2.1)
                  have hw2_z : w2.length ≤ c2 * (z.length + 1) ^ 1 := by
                    rw [Nat.pow_one]
                    exact Nat.le_trans hw2_len (Nat.mul_le_mul_left c2 (by omega))
                  refine ⟨w2, hw2_z, ?_⟩
                  have hchk := hpv (pairProof z w2)
                  simp only [unpackPairProof_pairProof, hzp, hin, hz.1.1, hz.1.2, hw2_len,
                    decide_true, beq_self_eq_true, Bool.true_and, hw2_pred] at hchk
                  rw [← bmEvaluate_eq_evaluate] at hchk
                  exact bmEvaluate_mono_fuel
                    (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left
                      (by rw [bmTuple2_length, pairProof_length]; omega) kv)) hchk
    · rintro ⟨w2, _, hev⟩
      let pkt := bmTuple2 z w2
      have hchk := hpv pkt
      rw [← bmEvaluate_eq_evaluate] at hchk
      have hchk2 := bmEvaluate_mono_fuel
        (Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by omega : pkt.length + 1 ≤ pkt.length + 2) kv)) hchk
      have hval : (match unpackPairProof pkt with
          | none => false
          | some (z', w2') =>
              match unpackPairProof z' with
              | none => false
              | some (pad, inner) =>
                  match unpackPairProof inner with
                  | none => false
                  | some (x, w1) =>
                      (pad == List.replicate (2 ^ (k0 * x.length)) false) &&
                        decide (w1.length ≤ c1 * 2 ^ (k1 * x.length)) &&
                        (decide (w2'.length ≤ c2 * 2 ^ (k2 * x.length)) &&
                          !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2'))
                            (ct * 2 ^ (kt * x.length)) == some true))) = true :=
        Option.some.inj (hchk2.symm.trans hev)
      simp only [pkt, unpackPairProof_bmTuple2] at hval
      dsimp only [Q]
      cases hzp : unpackPairProof z with
      | none => rw [hzp] at hval; simp at hval
      | some pi =>
          rcases pi with ⟨pad, inner⟩
          dsimp only
          rw [hzp] at hval
          dsimp only at hval
          cases hin : unpackPairProof inner with
          | none => rw [hin] at hval; simp at hval
          | some xw1 =>
              rcases xw1 with ⟨x, w1⟩
              dsimp only
              rw [hin] at hval
              dsimp only at hval
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hval
              have hw2_mem : w2 ∈ ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length)) :=
                (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr hval.2.1
              have hex_w2 : ∃ w2', (ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length))).find? (fun w2 =>
                  !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
                    (ct * 2 ^ (kt * x.length)) == some true)) = some w2' :=
                list_find?_eq_some_of_exists ⟨w2, hw2_mem, by rw [Bool.not_eq_true']; exact hval.2.2⟩
              obtain ⟨w2', hw2'⟩ := hex_w2
              simp only [hval.1.1, hval.1.2, beq_self_eq_true, decide_true, Bool.true_and, hw2']
  have hQ_co : ClockedAlternationCore.InBM_NP (fun z => !Q z) :=
    unSatWord_inBM_NP_collapses_coNP_to_NP hunsat Q hQ_np
  obtain ⟨q, d1, l1, dt, lt, hq⟩ := hQ_co
  let cZ := 2 * 1 + 2 * 1 + c1 + 4
  let cTot := d1 * cZ ^ l1 + 2 * 1 + 2 * c1 + 10
  let Kne := k0 * l1 + k0 + cTot + 1
  have hKne : 1 ≤ Kne := by omega
  apply WilliamsBinaryInstantiation.inBM_ne_implies_inBM_nexp
  refine valPolyComp_with_witness_to_bm_ne (vp_valExpSigma2OuterCheck q c1 k1 d1 l1 dt lt k0)
    Kne hKne L (fun x y => ⟨_, valExpSigma2OuterCheck_word q c1 k1 d1 l1 dt lt k0 hk0.1 x y⟩)
    (fun x => ?_)
  constructor
  · intro hx
    obtain ⟨w1, hw1_len, hw1_all⟩ := (hspec x).mp hx
    let pad := List.replicate (2 ^ (k0 * x.length)) false
    let inner := pairProof x w1
    let z := pairProof pad inner
    have hnotQ : (Bool.not (Q z)) = true := by
      simp only [Bool.not_eq_true', Q, z, pad, inner, unpackPairProof_pairProof,
        beq_self_eq_true, hw1_len, decide_true, Bool.true_and]
      cases hfd : (ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length))).find? (fun w2 =>
          !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
            (ct * 2 ^ (kt * x.length)) == some true)) with
      | none => rfl
      | some w2 =>
          have hw2_len : w2.length ≤ c2 * 2 ^ (k2 * x.length) :=
            (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp (List.mem_of_find?_eq_some hfd)
          have hbad := List.find?_some hfd
          have hok := hw1_all w2 hw2_len
          change BinaryMachine.evaluate p (pairProof x (pairProof w1 w2)) (ct * 2 ^ (kt * x.length)) = some true at hok
          simp [hok] at hbad
    obtain ⟨w, hw_len, hw_eval⟩ := (hq z).mp hnotQ
    let y := pairProof pad (pairProof w1 w)
    have hx_le : x.length ≤ 2 ^ (k0 * x.length) :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left x.length (by omega : 0 < k0)))
    have h1_pow : 1 ≤ 2 ^ (k0 * x.length) := Nat.one_le_pow _ 2 (by decide)
    have hw1_k0 : w1.length ≤ c1 * 2 ^ (k0 * x.length) :=
      Nat.le_trans hw1_len (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ hk0.1)))
    have hz_len : z.length + 1 ≤ cZ * 2 ^ (k0 * x.length) := by
      calc z.length + 1
          = 2 * 2 ^ (k0 * x.length) + 2 * x.length + w1.length + 3 := by
              dsimp only [z, inner, pad]; simp only [pairProof_length, List.length_replicate]; omega
        _ ≤ 2 * 2 ^ (k0 * x.length) + 2 * 2 ^ (k0 * x.length) + c1 * 2 ^ (k0 * x.length) +
              4 * 2 ^ (k0 * x.length) := by omega
        _ = cZ * 2 ^ (k0 * x.length) := by dsimp only [cZ]; ring
    have hw_bound : w.length ≤ d1 * cZ ^ l1 * 2 ^ (k0 * l1 * x.length) := by
      calc w.length
          ≤ d1 * (z.length + 1) ^ l1 := hw_len
        _ ≤ d1 * (cZ * 2 ^ (k0 * x.length)) ^ l1 :=
            Nat.mul_le_mul_left d1 (Nat.pow_le_pow_left hz_len l1)
        _ = d1 * (cZ ^ l1 * (2 ^ (k0 * x.length)) ^ l1) := by rw [Nat.mul_pow]
        _ = d1 * cZ ^ l1 * 2 ^ (k0 * l1 * x.length) := by
            rw [← Nat.pow_mul, Nat.mul_assoc d1, Nat.mul_assoc k0 x.length l1,
              Nat.mul_comm x.length l1, ← Nat.mul_assoc k0 l1 x.length]
    have hpow_le_tot : 2 ^ (k0 * x.length) ≤ 2 ^ ((k0 * l1 + k0) * x.length) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have hpow_le_tot2 : 2 ^ (k0 * l1 * x.length) ≤ 2 ^ ((k0 * l1 + k0) * x.length) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hy_len : y.length < 2 ^ (Kne * (x.length + 1)) := by
      have hy_eq : y.length = 2 * 2 ^ (k0 * x.length) + (2 * w1.length + w.length + 1) + 1 := by
        dsimp only [y, pad]; simp only [pairProof_length, List.length_replicate]
      have hc_le : cTot < 2 ^ cTot := Nat.lt_two_pow_self
      have h1pow : 1 ≤ 2 ^ ((k0 * l1 + k0) * x.length) := Nat.one_le_pow _ 2 (by decide)
      have hw1_tot : w1.length ≤ c1 * 2 ^ ((k0 * l1 + k0) * x.length) :=
        Nat.le_trans hw1_k0 (Nat.mul_le_mul_left c1 hpow_le_tot)
      have hw_tot : w.length ≤ d1 * cZ ^ l1 * 2 ^ ((k0 * l1 + k0) * x.length) :=
        Nat.le_trans hw_bound (Nat.mul_le_mul_left _ hpow_le_tot2)
      have hy_le1 : y.length ≤ cTot * 2 ^ ((k0 * l1 + k0) * x.length) := by
        have h2_le : 2 ≤ 10 * 2 ^ ((k0 * l1 + k0) * x.length) := by omega
        calc y.length
            = 2 * 2 ^ (k0 * x.length) + 2 * w1.length + w.length + 2 := by rw [hy_eq]; omega
          _ ≤ 2 * 2 ^ ((k0 * l1 + k0) * x.length) +
                2 * (c1 * 2 ^ ((k0 * l1 + k0) * x.length)) +
                d1 * cZ ^ l1 * 2 ^ ((k0 * l1 + k0) * x.length) +
                10 * 2 ^ ((k0 * l1 + k0) * x.length) := by omega
          _ = cTot * 2 ^ ((k0 * l1 + k0) * x.length) := by dsimp only [cTot]; ring
      calc y.length
          ≤ cTot * 2 ^ ((k0 * l1 + k0) * x.length) := hy_le1
        _ < 2 ^ cTot * 2 ^ ((k0 * l1 + k0) * x.length) :=
            Nat.mul_lt_mul_of_pos_right hc_le h1pow
        _ = 2 ^ ((k0 * l1 + k0) * x.length + cTot) := by rw [← Nat.pow_add, Nat.add_comm]
        _ ≤ 2 ^ (Kne * (x.length + 1)) := by
            apply Nat.pow_le_pow_right (by decide)
            dsimp only [Kne]
            nlinarith
    refine ⟨y, hy_len, ?_⟩
    rw [valExpSigma2OuterCheck_word q c1 k1 d1 l1 dt lt k0 hk0.1]
    dsimp only [bmTuple2, z, inner, pad] at hw_eval hw_len
    rw [bmEvaluate_eq_evaluate] at hw_eval
    simp only [y, pad, unpackPairProof_pairProof, beq_self_eq_true, hw1_len, decide_true,
      hw_len, hw_eval, Bool.true_and, Bool.and_self]
  · rintro ⟨y, _, hy⟩
    rw [valExpSigma2OuterCheck_word q c1 k1 d1 l1 dt lt k0 hk0.1] at hy
    cases hpi : unpackPairProof y with
    | none => rw [hpi] at hy; simp [boolToVal] at hy
    | some pi =>
        rcases pi with ⟨pad, rest⟩
        rw [hpi] at hy
        dsimp only at hy
        cases hww : unpackPairProof rest with
        | none => rw [hww] at hy; simp [boolToVal] at hy
        | some ww =>
            rcases ww with ⟨w1, w⟩
            rw [hww] at hy
            dsimp only at hy
            have hy_b : ((pad == List.replicate (2 ^ (k0 * x.length)) false) &&
                decide (w1.length ≤ c1 * 2 ^ (k1 * x.length)) &&
                (decide (w.length ≤ d1 * ((pairProof pad (pairProof x w1)).length + 1) ^ l1) &&
                  (BinaryMachine.evaluate q (pairProof (pairProof pad (pairProof x w1)) w)
                    (dt * ((pairProof (pairProof pad (pairProof x w1)) w).length + 2) ^ lt) ==
                    some true))) = true := by
              cases hb : ((pad == List.replicate (2 ^ (k0 * x.length)) false) &&
                  decide (w1.length ≤ c1 * 2 ^ (k1 * x.length)) &&
                  (decide (w.length ≤ d1 * ((pairProof pad (pairProof x w1)).length + 1) ^ l1) &&
                    (BinaryMachine.evaluate q (pairProof (pairProof pad (pairProof x w1)) w)
                      (dt * ((pairProof (pairProof pad (pairProof x w1)) w).length + 2) ^ lt) ==
                      some true))) with
              | true => rfl
              | false => rw [hb] at hy; cases hy
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy_b
            have hnotQ : (Bool.not (Q (pairProof pad (pairProof x w1)))) = true := by
              refine (hq (pairProof pad (pairProof x w1))).mpr ⟨w, hy_b.2.1, ?_⟩
              dsimp only [bmTuple2]
              rw [bmEvaluate_eq_evaluate]
              exact hy_b.2.2
            refine (hspec x).mpr ⟨w1, hy_b.1.2, fun w2 hw2_len => ?_⟩
            by_contra hbad
            have hw2_mem : w2 ∈ ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length)) :=
              (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr hw2_len
            have hbad' : BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
                (ct * 2 ^ (kt * x.length)) ≠ some true := by
              simpa only [NearMaxCircuitAndLinearBounds.bmPairWord, pairProof,
                OracleCircuit.unary, SATCertificate.unary] using hbad
            have hex_w2 : ∃ w2', (ConstructiveKarpLipton.wordsUpTo (c2 * 2 ^ (k2 * x.length))).find? (fun w2 =>
                !(BinaryMachine.evaluate p (pairProof x (pairProof w1 w2))
                  (ct * 2 ^ (kt * x.length)) == some true)) = some w2' :=
              list_find?_eq_some_of_exists ⟨w2, hw2_mem, by simp [beq_false_of_ne hbad']⟩
            obtain ⟨w2', hw2'⟩ := hex_w2
            simp [Q, unpackPairProof_pairProof, hy_b.1.1, hy_b.1.2, hw2'] at hnotQ

end Collapses

end PNP.KabanetsImpagliazzoPitVerifier
