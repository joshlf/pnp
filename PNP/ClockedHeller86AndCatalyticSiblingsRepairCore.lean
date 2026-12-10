/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedHeller86BPPExpRepairCore
import PNP.ClockedHeller86OracleCollapseCore
import PNP.GoodPairPRGBKLSDischarge
import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.DalLagoSchoeppLogspaceGoICore

/-!
# Clocked Step-Charged Repairs for Heller86, Uniform `CNL`, and Catalytic Logspace

This module re-exports the core step-charged `OracleTapeMachine` infrastructure from
`PNP.ClockedHeller86BPPExpRepairCore` and `PNP.ClockedHeller86OracleCollapseCore`
(`https://doi.org/10.1016/s0019-9958(86)80012-2`), supplies legacy refutations for
`UniformInCNL` and `InCatLogspace`, and builds self-contained `Type 0` step-charged repairs for
uniform catalytic nondeterministic logspace (`LocalClockedCatNDTM`, `LocalClockedInCNL`) and
deterministic catalytic logspace (`LocalClockedCatDTM`, `ClockedInCatLogspace`, preserving
`https://doi.org/10.1016/j.ic.2015.04.006`).
-/

set_option autoImplicit false

namespace PNP.ClockedHeller86AndCatalyticSiblingsRepairCore

open PNP.Heller86
open PNP.OracleTapeMachine
open PNP.ClockedAlternationCore hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.ClockedBFNWPublishableProofsRepairCore
open PNP.ConsFreePrograms hiding Word
open PNP.BKLS16CatalyticNondetAndHierarchyCore hiding Word Lang
open PNP.GoodPairPRGBKLSDischarge
open PNP.Hart78LogSpaceTransducerAndPadCore hiding Word
open PNP.DalLagoSchoeppLogspaceGoICore
open PNP.ClockedHeller86BPPExpRepairCore hiding Word
open PNP.ClockedHeller86OracleCollapseCore hiding Word

export PNP.ClockedHeller86BPPExpRepairCore (
  otmPolyFuel otmExpFuel otmPolyFuel_mono_n otmExpFuel_mono_n
  ClockedHellerInPA ClockedHellerInNPA ClockedHellerInCoNPA
  ClockedHellerInDelta2PA ClockedHellerInSigma2PA ClockedHellerInPi2PA
  otmAcceptCount otmAcceptProb ClockedHellerInBPPA
  ClockedHellerInEXPA ClockedHellerInNEXPA
  otm_evaluate_mono otmNegate evaluate_otmNegate_of_some
  OTMWhileDone OTMWhileStep otmBlockWhile
  refute_heller86_emptyOracle_all_computable
  refute_heller86_emptyOracle_computable_bool
  refute_heller86_emptyOracle_contains_diagExpLang
  clockedHellerInPA_emptyOracle_subset_inBM_P
  clocked_heller86_p_strictly_subset_exp_emptyOracle
  clocked_heller86_all9_cantor_anti_collapse
)

export PNP.ClockedHeller86OracleCollapseCore (
  clockedHellerInPA_subset_inNPA clockedHellerInPA_subset_inCoNPA
  clockedHellerInPA_subset_inBPPA clockedHellerInNPA_subset_inSigma2PA
  clockedHellerInEXPA_compl clockedHellerInPi2PA_iff_compl_inSigma2PA
  clockedHellerInBPPA_compl clockedHellerInEXPA_subset_inNEXPA
  clockedHellerInSigma2PA_subset_inEXPA
  otmToOracleMachine otmToOracleMachine_spec
  clockedHellerInBPPA_subset_inSigma2PA clockedHellerInBPPA_subset_inPi2PA
  clockedHellerInPi2PA_subset_inEXPA clockedHellerInBPPA_subset_inEXPA
  otmQueriedStrings otmQueriedStrings_card_le
  otm_run_eq_of_oracle_agree otm_evaluate_eq_of_oracle_agree
  otmDecodeDiagTarget otmEncodeDiagTarget otmDecode_encodeDiagTarget
  otmDiagThreshold otmDiagThreshold_spec
  otmDiagWeight otmDiagWeight_strictMono otmDiagWeight_ge
  otmDiagAssign otmDiagAssign_weight
  otmDiagStepCore otmDiagStep
  otmDiagStepCore_refines_and_card otmDiagStep_refines_and_card otmDiagStep_density_and_kill
  OTMNExpAccepts
  clockedHellerStep clockedHellerStep_refines_and_card
  clockedHellerStagePair clockedHellerStage clockedHellerExtFrozen
  clockedHellerStage_refines clockedHellerStage_invariants clockedHellerStage_budget
  clockedHellerOracle clockedHellerOracle_extends_stage
  clockedHellerStage_prefrozen_in_ext
  clockedHellerOracle_diagBlock_promise clockedHellerOracle_codeBlock_density
  clockedHellerOracle_majLang_not_in_np clockedHellerOracle_majLang_not_in_conp
  clockedHellerOracle_majLang_in_bpp clockedHellerOracle_nexp_subset_bpp
  clocked_heller86_oracle_bpp_eq_nexp
)

/-- Binary word (`List Bool`) shared across all repaired complexity interfaces. -/
abbrev Word := List Bool

/-! ## Section 1: Refutations of Legacy `UniformInCNL` and `InCatLogspace` -/

section LegacyRefutations

private theorem local_evalTransducer_mono {p : BinaryMachine.Program} {x out : Word}
    {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (h : evalTransducer p x f₁ = some out) :
    evalTransducer p x f₂ = some out := by
  obtain ⟨t, ht, final, hex, ho⟩ := (evalTransducer_spec p x f₁ out).mp h
  exact (evalTransducer_spec p x f₂ out).mpr ⟨t, le_trans ht hle, final, hex, ho⟩

/-- **Refutation of Legacy `GoodPairPRGBKLSDischarge.UniformInCNL`:**
because `UniformCatSpec.stepProg` executes a polynomial-time `BinaryMachine` transducer inside a
single `BitCatNDMachine.step` transition, EVERY language `L ∈ InBM_P` sits in `UniformInCNL`
with `cleanBits = 2, catBits = 0` and `1` transition. -/
theorem refute_goodPair_uniformInCNL_contains_inBM_P {L : Word → Bool}
    (hL : ClockedAlternationCore.InBM_P L) :
    GoodPairPRGBKLSDischarge.UniformInCNL (fun x => L x = true) := by
  have hLcore : CorePolyTimeFn (fun x => [L x]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inBM_P_to_bmPolyTimeFn_bool hL)
  have hHalt : CorePolyTimeFn (fun w : Word =>
      if sndWord w == natUnaryBits 1 || sndWord w == natUnaryBits 2 then [true] else [false]) :=
    (core_iteBool (core_eq core_snd (core_const (natUnaryBits 1))) (core_const [true])
      (core_iteBool (core_eq core_snd (core_const (natUnaryBits 2))) (core_const [true])
        (core_const [false]))).of_eq fun w => by
      cases (sndWord w == natUnaryBits 1) <;> cases (sndWord w == natUnaryBits 2) <;> rfl
  have hAcc : CorePolyTimeFn (fun w : Word =>
      if sndWord w == natUnaryBits 1 then [true] else [false]) :=
    core_iteBool (core_eq core_snd (core_const (natUnaryBits 1))) (core_const [true]) (core_const [false])
  have hStep : CorePolyTimeFn (fun inp : Word =>
      if fstWord (sndWord inp) == natUnaryBits 0 then
        if L (fstWord inp) then pairWord (pairWord (natUnaryBits 1) []) []
        else pairWord (pairWord (natUnaryBits 2) []) []
      else []) :=
    core_iteBool (core_eq (core_fst_of core_snd) (core_const (natUnaryBits 0)))
      (core_iteBool (core_comp hLcore core_fst) (core_const (pairWord (pairWord (natUnaryBits 1) []) []))
        (core_const (pairWord (pairWord (natUnaryBits 2) []) [])))
      (core_const [])
  rcases (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (natUnaryBits 2)) with ⟨wS⟩
  rcases (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (natUnaryBits 0)) with ⟨wC⟩
  rcases (corePolyTimeFn_iff_bmPolyTimeFn _).mp hHalt with ⟨wH⟩
  rcases (corePolyTimeFn_iff_bmPolyTimeFn _).mp hAcc with ⟨wA⟩
  rcases (corePolyTimeFn_iff_bmPolyTimeFn _).mp hStep with ⟨wSt⟩
  let cc := max (max (max wS.coeff wC.coeff) (max wH.coeff wA.coeff)) wSt.coeff + 1
  let cd := max (max (max wS.deg wC.deg) (max wH.deg wA.deg)) wSt.deg
  let spec : GoodPairPRGBKLSDischarge.UniformCatSpec :=
    { K := 2, clockC := cc, clockD := cd, sProg := wS.prog, cProg := wC.prog,
      haltProg := wH.prog, accProg := wA.prog, stepProg := wSt.prog }
  have hmono_n : ∀ {c d n}, c ≤ cc → d ≤ cd →
      c * ((natUnaryBits n).length + 1) ^ d ≤ cc * (n + 2) ^ cd := fun {c d n} hc hd => by
    rw [show (natUnaryBits n).length + 1 = n + 2 by simp [natUnaryBits]]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)
  have hmono_w : ∀ {c d} {w : Word}, c ≤ cc → d ≤ cd →
      c * (w.length + 1) ^ d ≤ cc * (w.length + 1) ^ cd := fun hc hd =>
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  have hbeq_ne : ∀ {a b : Nat}, a ≠ b → (natUnaryBits a == natUnaryBits b) = false := fun h =>
    beq_eq_false_iff_ne.mpr fun he => h (by simpa using congrArg decodeNatUnary he)
  have hs_eval : ∀ n, evalTransducer spec.sProg (natUnaryBits n) (spec.clockC * (n + 2) ^ spec.clockD) =
      some (natUnaryBits 2) := fun n =>
    local_evalTransducer_mono (hmono_n (by dsimp [cc]; omega) (by dsimp [cd]; omega)) (wS.spec _)
  have hc_eval : ∀ n, evalTransducer spec.cProg (natUnaryBits n) (spec.clockC * (n + 2) ^ spec.clockD) =
      some (natUnaryBits 0) := fun n =>
    local_evalTransducer_mono (hmono_n (by dsimp [cc]; omega) (by dsimp [cd]; omega)) (wC.spec _)
  have hclean : ∀ n, spec.cleanBits n = 2 := fun n => by
    unfold GoodPairPRGBKLSDischarge.UniformCatSpec.cleanBits
    rw [hs_eval n, Option.getD_some, decodeNatUnary_natUnaryBits]
    have hlog : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
    exact min_eq_left (by change 2 ≤ 2 * Nat.clog 2 (n + 2); omega)
  have hcat : ∀ n, spec.catBits n = 0 := fun n => by
    unfold GoodPairPRGBKLSDischarge.UniformCatSpec.catBits
    rw [hc_eval n, Option.getD_some, decodeNatUnary_natUnaryBits]; exact Nat.zero_min _
  have hhalt_eval : ∀ (n : Nat) (q : Fin (2 ^ spec.cleanBits n)),
      let w := pairWord (natUnaryBits n) (natUnaryBits q.1)
      BinaryMachine.evaluate spec.haltProg w (spec.clockC * (w.length + 1) ^ spec.clockD) =
        some (decide (q.1 = 1 ∨ q.1 = 2)) := by
    intro n q w
    have hev := local_evalTransducer_mono (hmono_w (by dsimp [cc]; omega) (by dsimp [cd]; omega)) (wH.spec w)
    have hres : (if sndWord w == natUnaryBits 1 || sndWord w == natUnaryBits 2 then [true] else [false]) =
        [decide (q.1 = 1 ∨ q.1 = 2)] := by
      rw [sndWord_pairWord]
      by_cases h1 : q.1 = 1
      · simp [h1]
      · by_cases h2 : q.1 = 2
        · simp [h2]
        · simp [hbeq_ne h1, hbeq_ne h2, h1, h2]
    rw [hres] at hev; exact evaluate_of_evalTransducer_singleton hev
  have hacc_eval : ∀ (n : Nat) (q : Fin (2 ^ spec.cleanBits n)), let w := pairWord (natUnaryBits n) (natUnaryBits q.1)
      BinaryMachine.evaluate spec.accProg w (spec.clockC * (w.length + 1) ^ spec.clockD) =
        some (decide (q.1 = 1)) := by
    intro n q w
    have hev := local_evalTransducer_mono (hmono_w (by dsimp [cc]; omega) (by dsimp [cd]; omega)) (wA.spec w)
    have hres : (if sndWord w == natUnaryBits 1 then [true] else [false]) = [decide (q.1 = 1)] := by
      rw [sndWord_pairWord]; by_cases h1 : q.1 = 1 <;> simp [h1, hbeq_ne]
    rw [hres] at hev; exact evaluate_of_evalTransducer_singleton hev
  have hstep_eval : ∀ (n : Nat) (x : Word) (cfg : Fin (2 ^ spec.cleanBits n) × (Fin (spec.catBits n) → Bool)),
      let inp := pairWord x (pairWord (natUnaryBits cfg.1.1) (List.ofFn cfg.2))
      evalTransducer spec.stepProg inp (spec.clockC * (inp.length + 1) ^ spec.clockD) = some (if cfg.1.1 = 0 then
          if L x then pairWord (pairWord (natUnaryBits 1) []) []
          else pairWord (pairWord (natUnaryBits 2) []) []
        else []) := by
    intro n x cfg inp
    have hev := local_evalTransducer_mono (hmono_w (by dsimp [cc]; omega) (by dsimp [cd]; omega)) (wSt.spec inp)
    have hres : (if fstWord (sndWord inp) == natUnaryBits 0 then
          if L (fstWord inp) then pairWord (pairWord (natUnaryBits 1) []) []
          else pairWord (pairWord (natUnaryBits 2) []) []
        else []) =
        (if cfg.1.1 = 0 then if L x then pairWord (pairWord (natUnaryBits 1) []) []
          else pairWord (pairWord (natUnaryBits 2) []) []
        else []) := by
      simp only [inp, fstWord_pairWord, sndWord_pairWord]
      by_cases h0 : cfg.1.1 = 0 <;> simp [h0, hbeq_ne]
    rwa [hres] at hev
  let U : GoodPairPRGBKLSDischarge.UniformBitCatNDMachine :=
    { spec := spec
      s_valid := fun n => ⟨natUnaryBits 2, hs_eval n, by
        rw [decodeNatUnary_natUnaryBits]; have hlog : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
        dsimp [spec]; omega⟩
      c_valid := fun n => ⟨natUnaryBits 0, hc_eval n, by simp [spec]⟩
      halt_valid := fun n q => ⟨_, hhalt_eval n q⟩
      acc_valid := fun n q => ⟨_, hacc_eval n q⟩
      step_valid := fun n x _ cfg => ⟨_, hstep_eval n x cfg⟩ }
  refine ⟨U, fun n x _ => ?_⟩
  let M := U.spec.toMachine n
  have hcat0 := hcat n; have hclean2 := hclean n
  have hτeq : ∀ τ₁ τ₂ : Fin (spec.catBits n) → Bool, τ₁ = τ₂ := fun τ₁ τ₂ =>
    funext fun i => absurd (Nat.lt_of_lt_of_eq i.isLt hcat0) (Nat.not_lt_zero _)
  have hM_halt : ∀ q, M.halted q = decide (q.1 = 1 ∨ q.1 = 2) := fun q => by
    dsimp only [M, U, GoodPairPRGBKLSDischarge.UniformCatSpec.toMachine]; rw [hhalt_eval n q]; rfl
  have hM_acc : ∀ q, M.accept q = decide (q.1 = 1) := fun q => by
    dsimp only [M, U, GoodPairPRGBKLSDischarge.UniformCatSpec.toMachine]; rw [hacc_eval n q]; rfl
  have hM_step : ∀ τ q, M.step x (q, τ) =
      if q.1 = 0 then [(⟨if L x then 1 else 2, by rw [hclean2]; cases L x <;> decide⟩,
        fun i => absurd (Nat.lt_of_lt_of_eq i.isLt hcat0) (Nat.not_lt_zero _))] else [] := fun τ q => by
    have hstep_r := hstep_eval n x (q, τ)
    by_cases h0 : q.1 = 0
    · have hvals : (M.step x (q, τ)).map (fun p => p.1.1) = [if L x then 1 else 2] := by
        dsimp only [M, U, GoodPairPRGBKLSDischarge.UniformCatSpec.toMachine]
        rw [hstep_r, Option.getD_some]; simp only [h0, ↓reduceIte]; rw [hclean2, hcat0]; cases L x <;> rfl
      cases hm : M.step x (q, τ) with
      | nil => simp [hm] at hvals
      | cons hd tl => cases tl with
          | cons _ _ => simp [hm] at hvals
          | nil =>
              simp only [hm, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvals
              simp only [h0, ↓reduceIte, List.cons.injEq, and_true]; exact Prod.ext (Fin.ext hvals) (hτeq _ _)
    · have hvals : (M.step x (q, τ)).map (fun p => p.1.1) = [] := by
        dsimp only [M, U, GoodPairPRGBKLSDischarge.UniformCatSpec.toMachine]
        rw [hstep_r, Option.getD_some]; simp only [h0, ↓reduceIte]; rfl
      simp only [h0, ↓reduceIte]; cases hm : M.step x (q, τ) with
      | nil => rfl | cons _ _ => simp [hm] at hvals
  have hReach_mem : ∀ τ q τ', Reach M x (M.start, τ) (q, τ') → q.1 = 0 ∨ q.1 = (if L x then 1 else 2) := by
    intro τ q τ' ⟨k, hk⟩
    induction k generalizing q τ' with
    | zero => cases hk; exact Or.inl rfl
    | succ k ih =>
        cases hk with
        | @step _ _ v _ hkv hvw =>
            rcases ih v.1 v.2 hkv with hv0 | hv1
            · rw [hM_step v.2 v.1] at hvw; simp only [hv0, ↓reduceIte, List.mem_singleton] at hvw
              exact Or.inr (congrArg (fun p => p.1.1) hvw)
            · rw [hM_step v.2 v.1] at hvw
              have hvne : v.1.1 ≠ 0 := by rw [hv1]; cases L x <;> decide
              simp [hvne] at hvw
  let qAns : Fin (2 ^ spec.cleanBits n) := ⟨if L x then 1 else 2, by rw [hclean2]; cases L x <;> decide⟩
  have hStepAns : ∀ τ, Reach M x (M.start, τ) (qAns, τ) := fun τ =>
    reach_of_mem_step (by
      rw [hM_step τ M.start]
      simp only [M, GoodPairPRGBKLSDischarge.UniformCatSpec.toMachine, ↓reduceIte, List.mem_singleton]
      exact Prod.ext rfl (hτeq _ _))
  refine ⟨fun τ q τ' _ _ => hτeq τ' τ, fun τ u hu => ?_, ?_, ?_⟩
  · rcases hReach_mem τ u.1 u.2 hu with h0 | h1
    · refine ⟨qAns, τ, ?_, ?_⟩
      · rw [hM_halt]; dsimp only [qAns]; split_ifs <;> rfl
      · rw [show u = (M.start, τ) from Prod.ext (Fin.ext h0) (hτeq _ _)]; exact hStepAns τ
    · exact ⟨u.1, u.2, by rw [hM_halt, h1]; cases L x <;> rfl, reach_refl M x u⟩
  · intro hLx τ; exact ⟨qAns, by rw [hM_halt]; simp [qAns, hLx], by rw [hM_acc]; simp [qAns, hLx], hStepAns τ⟩
  · intro hnLx τ q τ' hhalt hreach
    rcases hReach_mem τ q τ' hreach with h0 | h1
    · rw [hM_halt, h0] at hhalt; cases hhalt
    · rw [hM_acc, h1]; simp [Bool.eq_false_iff.mpr hnLx]

/-- **Refutation of Legacy `DalLagoSchoeppLogspaceGoICore`:**
legacy `InCatLogspace` collapses to EVERY Boolean language `L : Word → Bool`, and consequently
`DalLagoSchoeppLogspaceGoICore.OpenProblem_L_eq_CL` is unconditionally false. -/
theorem refute_dallago_inCatLogspace_and_openProblem :
    (∀ L : Word → Bool, DalLagoSchoeppLogspaceGoICore.InCatLogspace L) ∧
    ¬ DalLagoSchoeppLogspaceGoICore.OpenProblem_L_eq_CL := by
  have hCollapse : ∀ L : Word → Bool, DalLagoSchoeppLogspaceGoICore.InCatLogspace L := by
    intro L; refine ⟨fun _ => 2, fun _ => 0, ⟨2, fun n => ?_⟩, fun n => ?_⟩
    · have hlog : 0 ≤ Nat.log 2 (n + 2) := Nat.zero_le _
      dsimp only; exact ⟨by omega, Nat.zero_le _⟩
    · let M : PNP.BCKLS14.CatMachine 2 0 Word :=
        { step := fun x cfg =>
            if cfg.1.val = 0 then if decide (x.length = n) && L x then (⟨1, by omega⟩, cfg.2)
              else (⟨2, by omega⟩, cfg.2)
            else cfg
          start := ⟨0, by omega⟩
          halted := fun q => q.val = 1 ∨ q.val = 2
          accept := fun q => q.val = 1 }
      refine ⟨M, ?_, fun x τ => ⟨1, ?_, ?_, ?_⟩⟩
      · intro x q τ hq
        have hne : q.val ≠ 0 := by rcases hq with h | h <;> omega
        simp [M, hne]
      · change (M.step x (M.start, τ)).1.val = 1 ∨ (M.step x (M.start, τ)).1.val = 2
        cases hcond : decide (x.length = n) && L x <;> simp [M, hcond]
      · change (M.step x (M.start, τ)).2 = τ
        cases hcond : decide (x.length = n) && L x <;> simp [M, hcond]
      · change ((M.step x (M.start, τ)).1.val = 1 ↔ x.length = n ∧ L x = true)
        cases hcond : decide (x.length = n) && L x with
        | false =>
            dsimp only [M, BCKLS14.CatMachine.start]; rw [ite_eq_left rfl, hcond]
            simp only [Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one, false_iff]
            intro ⟨hlen, hLx⟩; simp [hlen, hLx] at hcond
        | true =>
            dsimp only [M, BCKLS14.CatMachine.start]; rw [ite_eq_left rfl, hcond]; simp only [↓reduceIte, true_iff]
            have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcond; exact ⟨of_decide_eq_true h1, h2⟩
  refine ⟨hCollapse, fun hOpen => ?_⟩
  have hDiag : ConsFreePrograms.InBM_L ConsFreePrograms.diagExpLang :=
    (hOpen ConsFreePrograms.diagExpLang).mpr (hCollapse ConsFreePrograms.diagExpLang)
  exact ConsFreePrograms.diagExpLang_not_in_bm_P (ConsFreePrograms.inBM_L_implies_inBM_P hDiag)

end LegacyRefutations

/-! ## Section 2: Shared Local Head, Radix, and Logarithmic Encoding Helpers -/

section SharedCatalyticHelpers

private def mvOfNat : Nat → HeadMove
  | 0 => .left
  | 1 => .stay
  | _ => .right

private def symIdx : TapeSym → Nat
  | .leftEnd => 0
  | .bit false => 1
  | .bit true => 2
  | .rightEnd => 3

private def clampPos (bound pos : Nat) (mv : HeadMove) : Nat :=
  match mv with
  | .left => pos - 1
  | .stay => pos
  | .right => if pos + 1 < bound then pos + 1 else pos

private theorem clampPos_lt {bound pos : Nat} (hpos : pos < bound) (mv : HeadMove) :
    clampPos bound pos mv < bound := by
  cases mv <;> simp only [clampPos] <;> (try split_ifs) <;> omega

private def readCatBit {c : Nat} (τ : Fin c → Bool) (cPos : Nat) : Bool :=
  if h : cPos < c then τ ⟨cPos, h⟩ else false

private def writeCatBit {c : Nat} (τ : Fin c → Bool) (cPos : Nat) (b : Bool) : Fin c → Bool :=
  fun i => if i.1 = cPos then b else τ i

private def vecToNat {m : Nat} (v : Fin m → Bool) : Nat :=
  Heller86.natOfWord (List.ofFn v)

private def natToVec (m k : Nat) : Fin m → Bool :=
  fun i =>
    let w := Heller86.wordOfNat m k
    (w[i.1]?).getD false

private theorem vecToNat_lt {m : Nat} (v : Fin m → Bool) : vecToNat v < 2 ^ m := by
  simpa [vecToNat, List.length_ofFn] using Heller86.natOfWord_lt (List.ofFn v)

private theorem log2_succ_le_clog2 (n : Nat) : Nat.log2 (n + 1) ≤ Nat.clog 2 (n + 2) := by
  by_contra h
  have hlt : Nat.clog 2 (n + 2) < Nat.log2 (n + 1) := Nat.lt_of_not_ge h
  have h1 : 2 ^ Nat.clog 2 (n + 2) < 2 ^ Nat.log2 (n + 1) := Nat.pow_lt_pow_right (by decide) hlt
  have h2 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
  have h3 : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
  omega

private theorem clog2_le_log2_succ (n : Nat) : Nat.clog 2 (n + 2) ≤ Nat.log 2 (n + 2) + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (n + 2)).le

private theorem clog2_pos (n : Nat) : 1 ≤ Nat.clog 2 (n + 2) :=
  Nat.clog_pos (by decide) (by omega)

private theorem clog2_le_add_two (n : Nat) : Nat.clog 2 (n + 2) ≤ n + 2 :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)

private theorem nat_le_base_pow (a n : Nat) : a ≤ (n + 2) ^ a := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
      have h1 : 1 ≤ (n + 2) ^ a := Nat.one_le_pow a _ (by omega)
      rw [Nat.pow_succ]; nlinarith

private theorem poly_coeff_le_pow (c d n : Nat) : c * (n + 2) ^ d ≤ (n + 2) ^ (c + d) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (nat_le_base_pow c n)

private theorem clog_poly_pow_le (A wLen n : Nat) :
    (n + 2) ^ A * 2 ^ wLen ≤ 2 ^ (A * Nat.clog 2 (n + 2) + wLen) := by
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
  have h2 : (n + 2) ^ A ≤ 2 ^ (A * Nat.clog 2 (n + 2)) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left h1 A
  rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h2

private theorem pairLt_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a + A * b < A * B := by
  have h1 : a + A * b < A + A * b := by omega
  have h2 : A + A * b = A * (b + 1) := by ring
  have h3 : A * (b + 1) ≤ A * B := Nat.mul_le_mul_left A hb
  omega

private theorem mod_add_mul {a b A : Nat} (ha : a < A) : (a + A * b) % A = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem div_add_mul {a b A : Nat} (ha : a < A) : (a + A * b) / A = b := by
  have hA : 0 < A := lt_of_le_of_lt (Nat.zero_le _) ha
  rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt ha, Nat.zero_add]

end SharedCatalyticHelpers

/-! ## Section 3: Uniform Clocked `LocalClockedCatNDTM` & `LocalClockedInCNL` Repair -/

section UniformCNLRepair

/-- Single nondeterministic local transition target `(q', inMv, wMv, wBit', cMv, cBit')` using
numeric movement codes `0 = left`, `1 = stay`, `2 = right`. -/
abbrev CatNDInstr := Nat × Nat × Nat × Bool × Nat × Bool

/-- Concrete step-charged nondeterministic catalytic logspace Turing machine operating over:
- a two-way read-only delimited input tape (`Hart78.readInput`),
- a logarithmic binary work tape of `wSpaceC * Nat.clog 2 (n + 2) + wSpaceD + 1` cells,
- a polynomial binary catalytic tape of `catC * (n + 2) ^ catD` cells, and
- an explicit polynomial step budget `clockC * (n + 2) ^ clockD`. -/
structure LocalClockedCatNDTM : Type where
  -- Raw finite-control state count (`numStates := max rawStates (max accState rejState + 1)`).
  rawStates : Nat
  -- Accepting control state index.
  accState : Nat
  -- Rejecting control state index.
  rejState : Nat
  -- Logarithmic work-space multiplier.
  wSpaceC : Nat
  -- Additive logarithmic work-space offset.
  wSpaceD : Nat
  -- Polynomial catalytic-space multiplier.
  catC : Nat
  -- Polynomial catalytic-space exponent.
  catD : Nat
  -- Polynomial step-budget multiplier (`0` forces step-0 blindness).
  clockC : Nat
  -- Polynomial step-budget exponent.
  clockD : Nat
  -- Flattened finite transition table indexed by
  -- `16 * q + 4 * symIdx inSym + (if wBit then 2 else 0) + (if cBit then 1 else 0)`.
  rows : List (List CatNDInstr)

/-- Positive control-state count of `M`, covering `0`, `accState`, and `rejState`. -/
def LocalClockedCatNDTM.numStates (M : LocalClockedCatNDTM) : Nat :=
  max M.rawStates (max M.accState M.rejState + 1)

/-- Positivity of `M.numStates`. -/
theorem LocalClockedCatNDTM.numStates_pos (M : LocalClockedCatNDTM) : 0 < M.numStates := by
  unfold LocalClockedCatNDTM.numStates; omega

/-- Work-tape cell budget `M.wSpaceC * Nat.clog 2 (n + 2) + M.wSpaceD + 1` (at least `1`). -/
def LocalClockedCatNDTM.wLen (M : LocalClockedCatNDTM) (n : Nat) : Nat :=
  M.wSpaceC * Nat.clog 2 (n + 2) + M.wSpaceD + 1

/-- Catalytic-tape bit budget `M.catC * (n + 2) ^ M.catD`. -/
def LocalClockedCatNDTM.catBits (M : LocalClockedCatNDTM) (n : Nat) : Nat :=
  M.catC * (n + 2) ^ M.catD

/-- Catalytic head bound `max (M.catBits n) 1` (at least `1`). -/
def LocalClockedCatNDTM.catPosBound (M : LocalClockedCatNDTM) (n : Nat) : Nat :=
  max (M.catBits n) 1

/-- Polynomial clock step bound `M.clockC * (n + 2) ^ M.clockD`. -/
def LocalClockedCatNDTM.clock (M : LocalClockedCatNDTM) (n : Nat) : Nat :=
  M.clockC * (n + 2) ^ M.clockD

/-- Constant clean-space multiplier `K` such that `cleanBits n ≤ K * Nat.clog 2 (n + 2)`. -/
def LocalClockedCatNDTM.cleanSpaceK (M : LocalClockedCatNDTM) : Nat :=
  (M.numStates + 1 + (M.wSpaceC + M.wSpaceD + 2) + (M.catC + 1 + M.catD)) +
    (M.wSpaceC + M.wSpaceD + 1)

/-- Exact uniform clean-bit count for `M` on inputs of length `n`. -/
def LocalClockedCatNDTM.cleanBits (M : LocalClockedCatNDTM) (n : Nat) : Nat :=
  M.cleanSpaceK * Nat.clog 2 (n + 2)

/-- Uniform constant `K_M` dominating both `O(log n)` clean bits and `poly(n)` catalytic bits. -/
def LocalClockedCatNDTM.spaceK (M : LocalClockedCatNDTM) : Nat :=
  max M.cleanSpaceK (M.catC + M.catD)

/-- `M.cleanBits n ≤ M.spaceK * Nat.clog 2 (n + 2)` and `M.catBits n ≤ (n + 2) ^ M.spaceK`. -/
theorem LocalClockedCatNDTM.space_bounds (M : LocalClockedCatNDTM) (n : Nat) :
    M.cleanBits n ≤ M.spaceK * Nat.clog 2 (n + 2) ∧
    M.catBits n ≤ (n + 2) ^ M.spaceK := by
  refine ⟨Nat.mul_le_mul_right _ (le_max_left _ _), ?_⟩
  exact le_trans (poly_coeff_le_pow M.catC M.catD n)
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- Concrete clean configuration tuple `(q, inPos, wPos, cPos, wTape)` of `M` at length `n`. -/
structure LocalNDTMConfig (M : LocalClockedCatNDTM) (n : Nat) : Type where
  -- Current control state (`< M.numStates`).
  q : Nat
  -- Current input-head coordinate (`< n + 2`).
  inPos : Nat
  -- Current work-head coordinate (`< M.wLen n`).
  wPos : Nat
  -- Current catalytic-head coordinate (`< M.catPosBound n`).
  cPos : Nat
  -- Binary work-tape contents.
  wTape : Fin (M.wLen n) → Bool

private def LocalClockedCatNDTM.baseDeg (M : LocalClockedCatNDTM) : Nat :=
  M.numStates + 1 + (M.wSpaceC + M.wSpaceD + 2) + (M.catC + 1 + M.catD)

private theorem LocalClockedCatNDTM.cleanCard_le (M : LocalClockedCatNDTM) (n : Nat) :
    M.numStates * (n + 2) * M.wLen n * M.catPosBound n * 2 ^ M.wLen n ≤
      2 ^ M.cleanBits n := by
  have hQ : M.numStates ≤ (n + 2) ^ M.numStates := nat_le_base_pow _ n
  have hn2 : n + 2 ≤ (n + 2) ^ 1 := by simp
  have hW : M.wLen n ≤ (n + 2) ^ (M.wSpaceC + M.wSpaceD + 2) := by
    have hlog := clog2_le_add_two n
    have hw1 : M.wLen n ≤ (M.wSpaceC + M.wSpaceD + 1) * (n + 2) := by
      unfold LocalClockedCatNDTM.wLen; nlinarith
    have hw2 : M.wSpaceC + M.wSpaceD + 1 ≤ (n + 2) ^ (M.wSpaceC + M.wSpaceD + 1) :=
      nat_le_base_pow _ n
    rw [Nat.pow_succ]; exact le_trans hw1 (Nat.mul_le_mul_right _ hw2)
  have hC : M.catPosBound n ≤ (n + 2) ^ (M.catC + 1 + M.catD) := by
    have h1 : M.catPosBound n ≤ (M.catC + 1) * (n + 2) ^ M.catD := by
      unfold LocalClockedCatNDTM.catPosBound LocalClockedCatNDTM.catBits
      have hp : 1 ≤ (n + 2) ^ M.catD := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      exact max_le (Nat.le_add_right _ _) (le_trans hp (Nat.le_add_left _ _))
    rw [Nat.pow_add]; exact le_trans h1 (Nat.mul_le_mul_right _ (nat_le_base_pow _ n))
  have hProd : M.numStates * (n + 2) * M.wLen n * M.catPosBound n ≤
      (n + 2) ^ M.baseDeg := by
    dsimp only [LocalClockedCatNDTM.baseDeg]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hQ hn2) hW) hC
  have hBase := clog_poly_pow_le M.baseDeg (M.wLen n) n
  have hMul : M.numStates * (n + 2) * M.wLen n * M.catPosBound n * 2 ^ M.wLen n ≤
      2 ^ (M.baseDeg * Nat.clog 2 (n + 2) + M.wLen n) :=
    le_trans (Nat.mul_le_mul_right _ hProd) hBase
  have hclPos := clog2_pos n
  have hWcl : M.wLen n ≤ (M.wSpaceC + M.wSpaceD + 1) * Nat.clog 2 (n + 2) := by
    unfold LocalClockedCatNDTM.wLen; nlinarith
  have hExp : M.baseDeg * Nat.clog 2 (n + 2) + M.wLen n ≤ M.cleanBits n := by
    unfold LocalClockedCatNDTM.cleanBits LocalClockedCatNDTM.cleanSpaceK
      LocalClockedCatNDTM.baseDeg
    nlinarith
  exact le_trans hMul (Nat.pow_le_pow_right (by decide) hExp)

private def LocalClockedCatNDTM.encClean (M : LocalClockedCatNDTM) (n : Nat)
    (c : LocalNDTMConfig M n) : Nat :=
  c.q + M.numStates * (c.inPos + (n + 2) * (c.wPos + M.wLen n *
    (c.cPos + M.catPosBound n * vecToNat c.wTape)))

private def LocalClockedCatNDTM.decClean (M : LocalClockedCatNDTM) (n k : Nat) :
    LocalNDTMConfig M n :=
  let Q := M.numStates
  let W := M.wLen n
  let P := M.catPosBound n
  let q := k % Q
  let r1 := k / Q
  let inPos := r1 % (n + 2)
  let r2 := r1 / (n + 2)
  let wPos := r2 % W
  let r3 := r2 / W
  let cPos := r3 % P
  let wNat := r3 / P
  { q := q, inPos := inPos, wPos := wPos, cPos := cPos, wTape := natToVec W wNat }

private theorem LocalClockedCatNDTM.encClean_lt (M : LocalClockedCatNDTM) (n : Nat)
    (c : LocalNDTMConfig M n)
    (hq : c.q < M.numStates) (hin : c.inPos < n + 2)
    (hw : c.wPos < M.wLen n) (hc : c.cPos < M.catPosBound n) :
    M.encClean n c < 2 ^ M.cleanBits n := by
  have h4 := pairLt_lt hc (vecToNat_lt c.wTape)
  have h3 := pairLt_lt hw h4
  have h2 := pairLt_lt hin h3
  have h1 := pairLt_lt hq h2
  have hMul : M.numStates * ((n + 2) * (M.wLen n * (M.catPosBound n * 2 ^ M.wLen n))) =
      M.numStates * (n + 2) * M.wLen n * M.catPosBound n * 2 ^ M.wLen n := by ring
  rw [hMul] at h1
  exact lt_of_lt_of_le h1 (M.cleanCard_le n)

private theorem LocalClockedCatNDTM.decClean_zero_q (M : LocalClockedCatNDTM) (n : Nat) :
    (M.decClean n 0).q = 0 := by
  simp [LocalClockedCatNDTM.decClean]

/-- Concrete `BKLS16.BitCatNDMachine` slice induced at input length `n` by `M`. -/
def LocalClockedCatNDTM.toBitMachine (M : LocalClockedCatNDTM) (n : Nat) :
    BKLS16CatalyticNondetAndHierarchyCore.BitCatNDMachine (M.cleanBits n) (M.catBits n) Word where
  start := ⟨0, Nat.one_le_two_pow⟩
  halted s :=
    let c := M.decClean n s.1
    decide (c.q = M.accState ∨ c.q = M.rejState)
  accept s :=
    let c := M.decClean n s.1
    decide (c.q = M.accState)
  step x cfg :=
    let c := M.decClean n cfg.1.1
    let τ := cfg.2
    if c.q = M.accState ∨ c.q = M.rejState then []
    else
      let wBit := if hw : c.wPos < M.wLen n then c.wTape ⟨c.wPos, hw⟩ else false
      let cBit := readCatBit τ c.cPos
      let idx := 16 * c.q + 4 * symIdx (readInput x c.inPos) +
        (if wBit then 2 else 0) + (if cBit then 1 else 0)
      (M.rows[idx]?.getD []).filterMap fun ins =>
        let q' := ins.1
        let inMv := mvOfNat ins.2.1
        let wMv := mvOfNat ins.2.2.1
        let wBit' := ins.2.2.2.1
        let cMv := mvOfNat ins.2.2.2.2.1
        let cBit' := ins.2.2.2.2.2
        if hq : q' < M.numStates then
          if hin : c.inPos < n + 2 then
            if hwPos : c.wPos < M.wLen n then
              if hcPos : c.cPos < M.catPosBound n then
                let cNext : LocalNDTMConfig M n :=
                  { q := q'
                    inPos := clampPos (n + 2) c.inPos inMv
                    wPos := clampPos (M.wLen n) c.wPos wMv
                    cPos := clampPos (M.catPosBound n) c.cPos cMv
                    wTape := fun i => if i.1 = c.wPos then wBit' else c.wTape i }
                let hCode : M.encClean n cNext < 2 ^ M.cleanBits n :=
                  M.encClean_lt n cNext hq (clampPos_lt hin _) (clampPos_lt hwPos _)
                    (clampPos_lt hcPos _)
                some (⟨M.encClean n cNext, hCode⟩, writeCatBit τ c.cPos cBit')
              else none
            else none
          else none
        else none

/-- Predicate asserting that `M : LocalClockedCatNDTM` catalytically decides `L : Word → Bool`
uniformly across all input lengths `n` within polynomial clock `M.clock n`. -/
def LocalClockedCatNDTM.Decides (M : LocalClockedCatNDTM) (L : Word → Bool) : Prop :=
  ∀ (n : Nat) (x : Word), x.length = n →
    let M' := M.toBitMachine n
    BKLS16CatalyticNondetAndHierarchyCore.RestoresOnHalt M' x ∧
    BKLS16CatalyticNondetAndHierarchyCore.CanReachHalt M' x ∧
    (L x = true → ∀ τ : Fin (M.catBits n) → Bool,
      ∃ q, M'.halted q = true ∧ M'.accept q = true ∧
        BKLS16CatalyticNondetAndHierarchyCore.ReachWithin M' x (M.clock n) (M'.start, τ) (q, τ)) ∧
    (L x = false → ∀ (τ : Fin (M.catBits n) → Bool) q τ',
      M'.halted q = true →
      BKLS16CatalyticNondetAndHierarchyCore.Reach M' x (M'.start, τ) (q, τ') →
      M'.accept q = false)

/-- **Uniform Step-Charged Catalytic Nondeterministic Logspace (`LocalClockedInCNL`):**
`L : Word → Bool` is decided by a single concrete `Type 0` `LocalClockedCatNDTM` within explicit
polynomial step budget `M.clock n`. -/
def LocalClockedInCNL (L : Word → Bool) : Prop :=
  ∃ M : LocalClockedCatNDTM, M.Decides L

/-- **Embedding `LocalClockedInCNL ⊆ BKLS16.InCNL`:**
Every uniformly step-charged `LocalClockedInCNL` language embeds into non-uniform `InCNL`. -/
theorem localClockedInCNL_subset_inCNL {L : Word → Bool} (hL : LocalClockedInCNL L) :
    BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => L x = true) := by
  obtain ⟨M, hM⟩ := hL
  refine ⟨M.spaceK, fun n => ⟨M.cleanBits n, M.catBits n, M.toBitMachine n,
    (M.space_bounds n).1, (M.space_bounds n).2, fun x hx => ?_⟩⟩
  obtain ⟨hRes, hCan, hPos, hNeg⟩ := hM n x hx
  refine ⟨hRes, hCan, fun hLx τ => ?_, fun hnLx τ q τ' hhalt hreach =>
    hNeg (Bool.eq_false_iff.mpr hnLx) τ q τ' hhalt hreach⟩
  obtain ⟨q, hhalt, hacc, hr⟩ := hPos hLx τ
  exact ⟨q, hhalt, hacc, BKLS16CatalyticNondetAndHierarchyCore.reach_of_reachWithin hr⟩

/-- **Unconditional Derandomization `LocalClockedInCNL ⊆ ZPP`:**
Every `LocalClockedInCNL` language lies unconditionally in `BKLS16.InZPP`. -/
theorem localClockedInCNL_subset_inZPP {L : Word → Bool} (hL : LocalClockedInCNL L) :
    BKLS16CatalyticNondetAndHierarchyCore.InZPP (fun x => L x = true) :=
  BKLS16CatalyticNondetAndHierarchyCore.bkls16_cnl_subset_zpp (localClockedInCNL_subset_inCNL hL)

/-- **Step-0 Blindness for `LocalClockedCatNDTM`:**
A step-charged catalytic nondeterministic machine with `clockC = 0` (`clock n = 0`) cannot decide
any non-constant Boolean language `L`. -/
theorem localClockedCatNDTM_t0_blindness (M : LocalClockedCatNDTM) (h0 : M.clockC = 0)
    {L : Word → Bool} (hNC : ∃ x y : Word, L x ≠ L y) : ¬ M.Decides L := by
  intro hDec
  obtain ⟨x, y, hxy⟩ := hNC
  have hCases : (L x = true ∧ L y = false) ∨ (L y = true ∧ L x = false) := by
    cases hx : L x <;> cases hy : L y <;> simp_all
  have hContra : ∀ u v : Word, L u = true → L v = false → False := by
    intro u v hu hv
    obtain ⟨_, _, hPos, _⟩ := hDec u.length u rfl
    obtain ⟨_, _, _, hNeg⟩ := hDec v.length v rfl
    let τu : Fin (M.catBits u.length) → Bool := fun _ => false
    obtain ⟨q, hhalt, hacc, ⟨k, hkLe, hstep⟩⟩ := hPos hu τu
    have hk0 : k = 0 := by
      have : M.clock u.length = 0 := by simp [LocalClockedCatNDTM.clock, h0]
      omega
    subst hk0; cases hstep
    have hAcc0 : decide (0 = M.accState) = true := by
      change decide ((M.decClean u.length 0).q = M.accState) = true at hacc
      rwa [M.decClean_zero_q] at hacc
    have hEq0 : (0 : Nat) = M.accState := of_decide_eq_true hAcc0
    let Mv := M.toBitMachine v.length
    let τv : Fin (M.catBits v.length) → Bool := fun _ => false
    have hHaltV : Mv.halted Mv.start = true := by
      change decide ((M.decClean v.length 0).q = M.accState ∨
        (M.decClean v.length 0).q = M.rejState) = true
      rw [M.decClean_zero_q, ← hEq0]; simp
    have hAccV : Mv.accept Mv.start = true := by
      change decide ((M.decClean v.length 0).q = M.accState) = true
      rw [M.decClean_zero_q, ← hEq0]; simp
    have hf := hNeg hv τv Mv.start τv hHaltV
      (BKLS16CatalyticNondetAndHierarchyCore.reach_refl Mv v (Mv.start, τv))
    rw [hAccV] at hf; cases hf
  rcases hCases with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact hContra x y hx hy
  · exact hContra y x hy hx

/-- Total numeric encoding of a `LocalClockedCatNDTM` into `ℕ`. -/
def encodeLocalCatNDTM (M : LocalClockedCatNDTM) : Nat :=
  let n1 := Nat.pair M.rawStates (Nat.pair M.accState M.rejState)
  let n2 := Nat.pair M.wSpaceC (Nat.pair M.wSpaceD (Nat.pair M.catC M.catD))
  let n3 := Nat.pair M.clockC (Nat.pair M.clockD (Encodable.encode M.rows))
  Nat.pair n1 (Nat.pair n2 n3)

/-- Total decoding from `ℕ` onto `LocalClockedCatNDTM`. -/
@[irreducible] def decodeLocalCatNDTM (e : Nat) : LocalClockedCatNDTM :=
  let (n1, rhs) := e.unpair
  let (n2, n3) := rhs.unpair
  let (rawS, ar) := n1.unpair
  let (accS, rejS) := ar.unpair
  let (wc, wdcd) := n2.unpair
  let (wd, cd) := wdcd.unpair
  let (cc, cd') := cd.unpair
  let (tc, tdr) := n3.unpair
  let (td, rCode) := tdr.unpair
  { rawStates := rawS, accState := accS, rejState := rejS,
    wSpaceC := wc, wSpaceD := wd, catC := cc, catD := cd',
    clockC := tc, clockD := td, rows := (Encodable.decode rCode).getD [] }

/-- Exact round-trip decoding for `encodeLocalCatNDTM`. -/
@[simp] theorem decodeLocalCatNDTM_encode (M : LocalClockedCatNDTM) :
    decodeLocalCatNDTM (encodeLocalCatNDTM M) = M := by
  unfold decodeLocalCatNDTM encodeLocalCatNDTM
  simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some]

-- Unary diagonal predicate used to separate uniform `LocalClockedInCNL` from non-uniform
-- `InCNL` (`CNL/poly`).
open Classical in
private noncomputable def localCatNDTMAcceptsSlice (M : LocalClockedCatNDTM) (n : Nat) : Bool :=
  let M' := M.toBitMachine n
  let x := List.replicate n false
  let τ : Fin (M.catBits n) → Bool := fun _ => false
  decide (∃ q, M'.halted q = true ∧ M'.accept q = true ∧
    BKLS16CatalyticNondetAndHierarchyCore.ReachWithin M' x (M.clock n) (M'.start, τ) (q, τ))

open Classical in
/-- Explicit unary diagonal language separating uniform `LocalClockedInCNL` from non-uniform
`BKLS16.InCNL`. -/
noncomputable def localDiagCNLLang (x : Word) : Bool :=
  !(localCatNDTMAcceptsSlice (decodeLocalCatNDTM x.length) x.length)

open Classical in
/-- **Cantor Anti-Collapse & Strict Uniform vs Non-Uniform `CNL` Separation:**
1. Every `LocalClockedInCNL` language embeds into `BKLS16.InCNL` and `BKLS16.InZPP`.
2. `localDiagCNLLang` lies in non-uniform `BKLS16.InCNL` yet outside uniform `LocalClockedInCNL`,
   yielding unconditional tally Cantor anti-collapse (`∃ f : Nat → Bool, ¬ LocalClockedInCNL ...`). -/
theorem localClockedInCNL_cantor_anti_collapse :
    (∀ L : Word → Bool, LocalClockedInCNL L →
      BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => L x = true)) ∧
    BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => localDiagCNLLang x = true) ∧
    ¬ LocalClockedInCNL localDiagCNLLang ∧
    (∃ f : Nat → Bool, ¬ LocalClockedInCNL (fun x => f x.length)) := by
  have hInCNL : BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => localDiagCNLLang x = true) := by
    refine ⟨0, fun n => ⟨0, 0,
      { step := fun _ _ => []
        start := ⟨0, by simp⟩
        halted := fun _ => true
        accept := fun _ => localDiagCNLLang (List.replicate n false) },
      by simp, by simp, fun x hx => ?_⟩⟩
    have hτ : ∀ τ₁ τ₂ : Fin 0 → Bool, τ₁ = τ₂ := fun _ _ => funext fun i => Fin.elim0 i
    have hEq : localDiagCNLLang x = localDiagCNLLang (List.replicate n false) := by
      simp [localDiagCNLLang, hx]
    refine ⟨fun τ q τ' _ _ => hτ τ' τ,
      fun _ u _ => ⟨u.1, u.2, rfl, 0, BKLS16CatalyticNondetAndHierarchyCore.ReachStep.refl u⟩,
      fun hLx τ => ⟨⟨0, by simp⟩, rfl, by simpa [hEq] using hLx,
        BKLS16CatalyticNondetAndHierarchyCore.reach_refl _ _ _⟩,
      fun hnLx τ q τ' _ _ => by simp [← hEq, Bool.eq_false_iff.mpr hnLx]⟩
  have hNot : ¬ LocalClockedInCNL localDiagCNLLang := by
    rintro ⟨M, hDec⟩
    set n := encodeLocalCatNDTM M
    let x0 : Word := List.replicate n false
    have hx0 : x0.length = n := List.length_replicate
    obtain ⟨_, _, hPos, hNeg⟩ := hDec n x0 hx0
    have hd : decodeLocalCatNDTM n = M := decodeLocalCatNDTM_encode M
    let τ : Fin (M.catBits n) → Bool := fun _ => false
    cases hacc : localCatNDTMAcceptsSlice M n
    · have hLx : localDiagCNLLang x0 = true := by
        dsimp only [localDiagCNLLang]; rw [hx0, hd, hacc]; rfl
      obtain ⟨q, hhalt, hqacc, hreach⟩ := hPos hLx τ
      have ht : localCatNDTMAcceptsSlice M n = true := by
        dsimp only [localCatNDTMAcceptsSlice]
        exact decide_eq_true ⟨q, hhalt, hqacc, hreach⟩
      rw [hacc] at ht; cases ht
    · have hNotLx : localDiagCNLLang x0 = false := by
        dsimp only [localDiagCNLLang]; rw [hx0, hd, hacc]; rfl
      have hex : ∃ q, (M.toBitMachine n).halted q = true ∧ (M.toBitMachine n).accept q = true ∧
          BKLS16CatalyticNondetAndHierarchyCore.ReachWithin (M.toBitMachine n) x0 (M.clock n)
            ((M.toBitMachine n).start, τ) (q, τ) := by
        dsimp only [localCatNDTMAcceptsSlice] at hacc
        exact of_decide_eq_true hacc
      obtain ⟨q, hhalt, hqacc, hreach⟩ := hex
      have hf := hNeg hNotLx τ q τ hhalt
        (BKLS16CatalyticNondetAndHierarchyCore.reach_of_reachWithin hreach)
      rw [hqacc] at hf; cases hf
  refine ⟨fun _ h => localClockedInCNL_subset_inCNL h, hInCNL, hNot,
    fun k => localDiagCNLLang (List.replicate k false), fun hT => hNot ?_⟩
  obtain ⟨M, hM⟩ := hT
  refine ⟨M, fun n x hx => ?_⟩
  have heq : (fun w : Word => localDiagCNLLang (List.replicate w.length false)) x = localDiagCNLLang x := by
    simp [localDiagCNLLang]
  simpa [heq] using hM n x hx

open Classical in
/-- **Repaired Uniform Clocked `GoodPairPRG` Hypothesis (`ClockedUniformGoodPairPRGHypothesis`):**
Identical in combinatorial structure to `GoodPairPRGBKLSDischarge.UniformGoodPairPRGHypothesis`,
replacing legacy `BMPolyTimeFn` wrappers with step-charged clocked `CorePolyTimeFn` generators. -/
def ClockedUniformGoodPairPRGHypothesis : Prop :=
  ∀ K_M : Nat, ∃ (K_prg : Nat)
    (genMask : Word → Word) (genHash : Word → Word),
    CorePolyTimeFn genMask ∧ CorePolyTimeFn genHash ∧
    ∀ (n s c : Nat) (M : BKLS16CatalyticNondetAndHierarchyCore.BitCatNDMachine s c Word),
      s ≤ K_M * Nat.clog 2 (n + 2) → c ≤ (n + 2) ^ K_M →
      ∃ (B K H : Nat) (mask : Fin K → Fin c → Bool)
        (hash : Fin K → Fin (2 ^ s) × (Fin c → Bool) → Fin H),
        B ≤ (n + 2) ^ K_prg ∧ K ≤ (n + 2) ^ K_prg ∧ H ≤ (n + 2) ^ K_prg ∧
        (∀ u : Fin K,
          List.take c (genMask (pairWord (natUnaryBits n) (natUnaryBits u.1))) =
            List.ofFn (mask u)) ∧
        (∀ (u : Fin K) (q : Fin (2 ^ s)) (τ : Fin c → Bool),
          decodeNatUnary
            (genHash (pairWord (natUnaryBits n)
              (pairWord (natUnaryBits u.1) (pairWord (natUnaryBits q.1) (List.ofFn τ))))) =
            (hash u (q, τ)).1) ∧
        ∀ x : Word, x.length = n →
          BKLS16CatalyticNondetAndHierarchyCore.RestoresOnHalt M x →
          BKLS16CatalyticNondetAndHierarchyCore.CanReachHalt M x →
          ∀ τ : Fin c → Bool,
            K < 2 * (Finset.univ.filter fun u : Fin K =>
              BKLS16CatalyticNondetAndHierarchyCore.GoodPair M x τ (mask u) xorCat (hash u) B).card

/-- Exact equivalence between `ClockedUniformGoodPairPRGHypothesis` (over `CorePolyTimeFn`) and
legacy `GoodPairPRGBKLSDischarge.UniformGoodPairPRGHypothesis` (over `BMPolyTimeFn`). -/
theorem clockedUniformGoodPairPRG_iff_legacy :
    ClockedUniformGoodPairPRGHypothesis ↔ GoodPairPRGBKLSDischarge.UniformGoodPairPRGHypothesis := by
  constructor <;> intro h K_M <;> obtain ⟨Kp, gM, gH, hM, hH, rest⟩ := h K_M
  · exact ⟨Kp, gM, gH, (corePolyTimeFn_iff_bmPolyTimeFn gM).mp hM,
      (corePolyTimeFn_iff_bmPolyTimeFn gH).mp hH, rest⟩
  · exact ⟨Kp, gM, gH, (corePolyTimeFn_iff_bmPolyTimeFn gM).mpr hM,
      (corePolyTimeFn_iff_bmPolyTimeFn gH).mpr hH, rest⟩

end UniformCNLRepair

/-! ## Section 4: Step-Charged Deterministic Catalytic Logspace (`https://doi.org/10.1016/j.ic.2015.04.006`) -/

section DeterministicCatalyticLogspaceRepair

private def lsSymIdx : ConsFreePrograms.LSInputSym → Nat
  | .leftEnd => 0
  | .bit false => 1
  | .bit true => 2
  | .rightEnd => 3

private def natOfLSMv : ConsFreePrograms.LSMove → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

private theorem readInput_eq_readLSInput (x : Word) (pos : Nat) :
    symIdx (readInput x pos) = lsSymIdx (ConsFreePrograms.readLSInput x pos) := by
  cases pos with
  | zero => rfl
  | succ k =>
      simp only [readInput, ConsFreePrograms.readLSInput, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      by_cases hk : k < x.length
      · simp [hk]; cases x[k] <;> rfl
      · simp [hk, symIdx, lsSymIdx]

private theorem applyMove_eq_applyInput {len pos : Nat} (hpos : pos ≤ len + 1)
    (m : ConsFreePrograms.LSMove) :
    clampPos (len + 2) pos (mvOfNat (natOfLSMv m)) = m.applyInput len pos := by
  cases m
  · simp [clampPos, mvOfNat, natOfLSMv, ConsFreePrograms.LSMove.applyInput]
  · rfl
  · simp [clampPos, mvOfNat, natOfLSMv, ConsFreePrograms.LSMove.applyInput]
    split_ifs <;> omega

private def symCodeLocal : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def codeToSymLocal : Nat → BinaryMachine.Symbol
  | 1 => some false
  | 2 => some true
  | _ => none

private theorem symCodeLocal_lt (s : BinaryMachine.Symbol) : symCodeLocal s < 3 := by
  cases s with | none => decide | some b => cases b <;> decide

private theorem codeToSymLocal_symCodeLocal (s : BinaryMachine.Symbol) :
    codeToSymLocal (symCodeLocal s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private def encodeSymsLocal : List BinaryMachine.Symbol → Nat
  | [] => 0
  | s :: tl => (symCodeLocal s + 1) + 4 * encodeSymsLocal tl

private def encodeTapeLocal (S : Nat) (t : BinaryMachine.TapeData) : Nat :=
  symCodeLocal t.2.1 + 3 * (encodeSymsLocal t.1 + 4 ^ S * encodeSymsLocal t.2.2)

private theorem symCodeLocal_eq_encodeTape_mod (S : Nat) (t : BinaryMachine.TapeData) :
    encodeTapeLocal S t % 3 = symCodeLocal t.2.1 ∧
    encodeTapeLocal S t / 3 = encodeSymsLocal t.1 + 4 ^ S * encodeSymsLocal t.2.2 :=
  ⟨mod_add_mul (symCodeLocal_lt t.2.1), div_add_mul (symCodeLocal_lt t.2.1)⟩

private theorem encodeSymsLocal_lt :
    ∀ xs : List BinaryMachine.Symbol, encodeSymsLocal xs < 4 ^ xs.length
  | [] => by decide
  | s :: tl => by
      simp only [encodeSymsLocal, List.length_cons, Nat.pow_succ]
      have hs := symCodeLocal_lt s
      have ih := encodeSymsLocal_lt tl
      omega

private theorem encodeTapeLocal_lt (S : Nat) (t : BinaryMachine.TapeData)
    (hl : t.1.length ≤ S) (hr : t.2.2.length ≤ S) :
    encodeTapeLocal S t < 3 * 16 ^ S := by
  have h1 := lt_of_lt_of_le (encodeSymsLocal_lt t.1) (Nat.pow_le_pow_right (by decide) hl)
  have h2 := lt_of_lt_of_le (encodeSymsLocal_lt t.2.2) (Nat.pow_le_pow_right (by decide) hr)
  have h16 : 4 ^ S * 4 ^ S = 16 ^ S := by rw [← Nat.mul_pow]
  have hmul : encodeSymsLocal t.1 + 4 ^ S * encodeSymsLocal t.2.2 < 16 ^ S := by
    have h4 : 0 < 4 ^ S := Nat.pow_pos (by decide)
    nlinarith
  have ⟨hmod, hdiv⟩ := symCodeLocal_eq_encodeTape_mod S t
  have hs := symCodeLocal_lt t.2.1
  omega

private def decSymsBase4Local : Nat → Nat → List BinaryMachine.Symbol
  | 0, _ => []
  | fuel + 1, m =>
      if m % 4 = 0 then []
      else codeToSymLocal (m % 4 - 1) :: decSymsBase4Local fuel (m / 4)

private theorem decSymsBase4Local_zero (S : Nat) : decSymsBase4Local S 0 = [] := by
  cases S <;> simp [decSymsBase4Local]

private theorem decSymsBase4Local_encode :
    ∀ (S : Nat) (xs : List BinaryMachine.Symbol), xs.length ≤ S →
      decSymsBase4Local S (encodeSymsLocal xs) = xs
  | S, [], _ => by simpa [encodeSymsLocal] using decSymsBase4Local_zero S
  | 0, _ :: _, h => by simp at h
  | S + 1, s :: tl, h => by
      have hlen : tl.length ≤ S := Nat.succ_le_succ_iff.mp h
      have ih := decSymsBase4Local_encode S tl hlen
      have hsc := symCodeLocal_lt s
      have h0 : (symCodeLocal s + 1 + 4 * encodeSymsLocal tl) % 4 ≠ 0 := by omega
      have h1 : (symCodeLocal s + 1 + 4 * encodeSymsLocal tl) % 4 - 1 = symCodeLocal s := by omega
      have h2 : (symCodeLocal s + 1 + 4 * encodeSymsLocal tl) / 4 = encodeSymsLocal tl := by omega
      simp only [encodeSymsLocal, decSymsBase4Local, h0, ↓reduceIte, h1, h2,
        codeToSymLocal_symCodeLocal, ih]

private def decTapeSpaceLocal (S k : Nat) : BinaryMachine.TapeData :=
  let head := codeToSymLocal (k % 3)
  let rest := k / 3
  let lCode := rest % 4 ^ S
  let rCode := rest / 4 ^ S
  (decSymsBase4Local S lCode, head, decSymsBase4Local S rCode)

private theorem decTapeSpaceLocal_encode (S : Nat) (t : BinaryMachine.TapeData)
    (hl : t.1.length ≤ S) (hr : t.2.2.length ≤ S) :
    decTapeSpaceLocal S (encodeTapeLocal S t) = t := by
  rcases t with ⟨l, hd, r⟩
  have ⟨hmod, hdiv⟩ := symCodeLocal_eq_encodeTape_mod S (l, hd, r)
  have hl_lt := lt_of_lt_of_le (encodeSymsLocal_lt l) (Nat.pow_le_pow_right (by decide) hl)
  have h1 : (encodeSymsLocal l + 4 ^ S * encodeSymsLocal r) % 4 ^ S = encodeSymsLocal l :=
    mod_add_mul hl_lt
  have h2 : (encodeSymsLocal l + 4 ^ S * encodeSymsLocal r) / 4 ^ S = encodeSymsLocal r :=
    div_add_mul hl_lt
  simp only [decTapeSpaceLocal, hmod, hdiv, h1, h2, codeToSymLocal_symCodeLocal,
    decSymsBase4Local_encode S l hl, decSymsBase4Local_encode S r hr]

private def clampWork (S : Nat) (t : BinaryMachine.TapeData) : BinaryMachine.TapeData :=
  (t.1.take S, t.2.1, t.2.2.take S)

private theorem clampWork_len (S : Nat) (t : BinaryMachine.TapeData) :
    (clampWork S t).1.length ≤ S ∧ (clampWork S t).2.2.length ≤ S :=
  ⟨List.length_take_le _ _, List.length_take_le _ _⟩

private theorem clampWork_eq_of_le {S : Nat} {t : BinaryMachine.TapeData}
    (hl : t.1.length ≤ S) (hr : t.2.2.length ≤ S) : clampWork S t = t := by
  rcases t with ⟨l, h, r⟩; simp [clampWork, List.take_of_length_le hl, List.take_of_length_le hr]

/-- Deterministic catalytic logspace instruction record:
`(isHalt, accBool, q', inMv, wSym, wMv, cBit', cMv)`. -/
abbrev CatDTMInstr := Bool × Bool × Nat × Nat × BinaryMachine.Symbol × Nat × Bool × Nat

/-- Concrete step-charged deterministic catalytic logspace Turing machine over read-only two-way
input `Hart78.readInput`, bounded ternary work tape `BinaryMachine.TapeData` of `O(log n)` cells,
`poly(n)` binary catalytic tape, and polynomial step clock `clockC * (n + 2) ^ clockD`. -/
structure LocalClockedCatDTM : Type where
  -- Raw finite-control state count (`numStates := max rawStates 1`).
  rawStates : Nat
  -- Logarithmic work-space multiplier.
  wSpaceC : Nat
  -- Additive logarithmic work-space offset.
  wSpaceD : Nat
  -- Polynomial catalytic-space multiplier.
  catC : Nat
  -- Polynomial catalytic-space exponent.
  catD : Nat
  -- Polynomial step-budget multiplier (`0` forces step-0 blindness).
  clockC : Nat
  -- Polynomial step-budget exponent.
  clockD : Nat
  -- Deterministic transition table indexed by
  -- `24 * q + 6 * symIdx inSym + 2 * symCodeLocal wHead + (if cBit then 1 else 0)`.
  rows : List CatDTMInstr

/-- Positive finite-control state count `max M.rawStates 1`. -/
def LocalClockedCatDTM.numStates (M : LocalClockedCatDTM) : Nat :=
  max M.rawStates 1

/-- Work-tape cell budget `M.wSpaceC * Nat.clog 2 (n + 2) + M.wSpaceD + 1`. -/
def LocalClockedCatDTM.wLen (M : LocalClockedCatDTM) (n : Nat) : Nat :=
  M.wSpaceC * Nat.clog 2 (n + 2) + M.wSpaceD + 1

/-- Catalytic-tape bit budget `M.catC * (n + 2) ^ M.catD`. -/
def LocalClockedCatDTM.catBits (M : LocalClockedCatDTM) (n : Nat) : Nat :=
  M.catC * (n + 2) ^ M.catD

/-- Catalytic head bound `max (M.catBits n) 1`. -/
def LocalClockedCatDTM.catPosBound (M : LocalClockedCatDTM) (n : Nat) : Nat :=
  max (M.catBits n) 1

/-- Polynomial step budget `M.clockC * (n + 2) ^ M.clockD`. -/
def LocalClockedCatDTM.clock (M : LocalClockedCatDTM) (n : Nat) : Nat :=
  M.clockC * (n + 2) ^ M.clockD

/-- Constant clean-space multiplier covering `O(log n)` bits for state, heads, and work tape. -/
def LocalClockedCatDTM.cleanSpaceK (M : LocalClockedCatDTM) : Nat :=
  (3 + M.numStates + 1 + (M.catC + 1 + M.catD) + 2) + 4 * (M.wSpaceC + M.wSpaceD + 1)

/-- Exact uniform clean-bit count for `M` on inputs of length `n`. -/
def LocalClockedCatDTM.cleanBits (M : LocalClockedCatDTM) (n : Nat) : Nat :=
  M.cleanSpaceK * Nat.clog 2 (n + 2)

/-- Uniform constant `K_M` dominating both `O(log n)` clean bits and `poly(n)` catalytic bits. -/
def LocalClockedCatDTM.spaceK (M : LocalClockedCatDTM) : Nat :=
  max M.cleanSpaceK (M.catC + M.catD)

/-- Uniform logspace & poly-catalytic bounds matching `DalLagoSchoeppLogspaceGoICore.InCatLogspace`. -/
theorem LocalClockedCatDTM.space_bounds (M : LocalClockedCatDTM) (n : Nat) :
    M.cleanBits n ≤ M.spaceK * (Nat.log 2 (n + 2) + 1) ∧
    M.catBits n ≤ (n + 2) ^ M.spaceK := by
  have h1 : M.cleanBits n ≤ M.spaceK * Nat.clog 2 (n + 2) :=
    Nat.mul_le_mul_right _ (le_max_left _ _)
  have h2 : M.spaceK * Nat.clog 2 (n + 2) ≤ M.spaceK * (Nat.log 2 (n + 2) + 1) :=
    Nat.mul_le_mul_left _ (clog2_le_log2_succ n)
  exact ⟨le_trans h1 h2, le_trans (poly_coeff_le_pow M.catC M.catD n)
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩

/-- Concrete clean configuration tuple `(haltTag, q, inPos, cPos, work)` of `M` at length `n`. -/
structure LocalDTMConfig (M : LocalClockedCatDTM) : Type where
  -- `0` = running, `1` = halted reject, `2` = halted accept.
  haltTag : Nat
  -- Current control state (`< M.numStates`).
  q : Nat
  -- Current read-only input-head coordinate (`< n + 2`).
  inPos : Nat
  -- Current catalytic-head coordinate (`< M.catPosBound n`).
  cPos : Nat
  -- Explicit work tape (`(left, head, right)`).
  work : BinaryMachine.TapeData

private theorem LocalClockedCatDTM.cleanCard_le (M : LocalClockedCatDTM) (n : Nat) :
    3 * M.numStates * (n + 2) * M.catPosBound n * (3 * 16 ^ M.wLen n) ≤ 2 ^ M.cleanBits n := by
  have h3 : (3 : Nat) ≤ (n + 2) ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hQ : M.numStates ≤ (n + 2) ^ M.numStates := nat_le_base_pow _ n
  have hn2 : n + 2 ≤ (n + 2) ^ 1 := by simp
  have hC : M.catPosBound n ≤ (n + 2) ^ (M.catC + 1 + M.catD) := by
    have h1 : M.catPosBound n ≤ (M.catC + 1) * (n + 2) ^ M.catD := by
      unfold LocalClockedCatDTM.catPosBound LocalClockedCatDTM.catBits
      have hp : 1 ≤ (n + 2) ^ M.catD := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      exact max_le (Nat.le_add_right _ _) (le_trans hp (Nat.le_add_left _ _))
    rw [Nat.pow_add]; exact le_trans h1 (Nat.mul_le_mul_right _ (nat_le_base_pow _ n))
  let B := 2 + M.numStates + 1 + (M.catC + 1 + M.catD) + 2
  have hProd : 3 * M.numStates * (n + 2) * M.catPosBound n * 3 ≤ (n + 2) ^ B := by
    dsimp only [B]; rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hQ) hn2) hC) h3
  have h16 : (16 : Nat) ^ M.wLen n = 2 ^ (4 * M.wLen n) := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  have hBase := clog_poly_pow_le B (4 * M.wLen n) n
  have hMul : 3 * M.numStates * (n + 2) * M.catPosBound n * (3 * 16 ^ M.wLen n) ≤
      2 ^ (B * Nat.clog 2 (n + 2) + 4 * M.wLen n) := by
    calc 3 * M.numStates * (n + 2) * M.catPosBound n * (3 * 16 ^ M.wLen n)
        = (3 * M.numStates * (n + 2) * M.catPosBound n * 3) * 2 ^ (4 * M.wLen n) := by
          rw [h16]; ring
      _ ≤ (n + 2) ^ B * 2 ^ (4 * M.wLen n) := Nat.mul_le_mul_right _ hProd
      _ ≤ 2 ^ (B * Nat.clog 2 (n + 2) + 4 * M.wLen n) := hBase
  have hclPos := clog2_pos n
  have hWcl : M.wLen n ≤ (M.wSpaceC + M.wSpaceD + 1) * Nat.clog 2 (n + 2) := by
    unfold LocalClockedCatDTM.wLen; nlinarith
  have hExp : B * Nat.clog 2 (n + 2) + 4 * M.wLen n ≤ M.cleanBits n := by
    unfold LocalClockedCatDTM.cleanBits LocalClockedCatDTM.cleanSpaceK; dsimp only [B]; nlinarith
  exact le_trans hMul (Nat.pow_le_pow_right (by decide) hExp)

private def LocalClockedCatDTM.encClean (M : LocalClockedCatDTM) (n : Nat)
    (c : LocalDTMConfig M) : Nat :=
  c.haltTag + 3 * (c.q + M.numStates * (c.inPos + (n + 2) * (c.cPos + M.catPosBound n *
    encodeTapeLocal (M.wLen n) (clampWork (M.wLen n) c.work))))

private def LocalClockedCatDTM.decClean (M : LocalClockedCatDTM) (n k : Nat) :
    LocalDTMConfig M :=
  let Q := M.numStates
  let P := M.catPosBound n
  let ht := k % 3
  let r1 := k / 3
  let q := r1 % Q
  let r2 := r1 / Q
  let inPos := r2 % (n + 2)
  let r3 := r2 / (n + 2)
  let cPos := r3 % P
  let wCode := r3 / P
  { haltTag := ht, q := q, inPos := inPos, cPos := cPos,
    work := decTapeSpaceLocal (M.wLen n) wCode }

private theorem LocalClockedCatDTM.encClean_bound (M : LocalClockedCatDTM) (n : Nat)
    (c : LocalDTMConfig M) (hht : c.haltTag < 3) (hq : c.q < M.numStates)
    (hin : c.inPos < n + 2) (hc : c.cPos < M.catPosBound n) :
    M.encClean n c < 2 ^ M.cleanBits n := by
  have hcw := clampWork_len (M.wLen n) c.work
  have ht := encodeTapeLocal_lt (M.wLen n) (clampWork (M.wLen n) c.work) hcw.1 hcw.2
  have h4 := pairLt_lt hc ht
  have h3 := pairLt_lt hin h4
  have h2 := pairLt_lt hq h3
  have h1 := pairLt_lt hht h2
  have hMul : 3 * (M.numStates * ((n + 2) * (M.catPosBound n * (3 * 16 ^ M.wLen n)))) =
      3 * M.numStates * (n + 2) * M.catPosBound n * (3 * 16 ^ M.wLen n) := by ring
  rw [hMul] at h1
  exact lt_of_lt_of_le h1 (M.cleanCard_le n)

private theorem LocalClockedCatDTM.decClean_encClean (M : LocalClockedCatDTM) (n : Nat)
    (c : LocalDTMConfig M) (hht : c.haltTag < 3) (hq : c.q < M.numStates)
    (hin : c.inPos < n + 2) (hc : c.cPos < M.catPosBound n)
    (hw1 : c.work.1.length ≤ M.wLen n) (hw2 : c.work.2.2.length ≤ M.wLen n) :
    M.decClean n (M.encClean n c) = c := by
  rcases c with ⟨ht, q, inPos, cPos, work⟩
  have hcw : clampWork (M.wLen n) work = work := clampWork_eq_of_le hw1 hw2
  simp only [LocalClockedCatDTM.decClean, LocalClockedCatDTM.encClean, hcw,
    mod_add_mul hht, div_add_mul hht, mod_add_mul hq, div_add_mul hq,
    mod_add_mul hin, div_add_mul hin, mod_add_mul hc, div_add_mul hc,
    decTapeSpaceLocal_encode (M.wLen n) work hw1 hw2]

private theorem LocalClockedCatDTM.decClean_zero_haltTag (M : LocalClockedCatDTM) (n : Nat) :
    (M.decClean n 0).haltTag = 0 := by
  simp [LocalClockedCatDTM.decClean]

private theorem LocalClockedCatDTM.encClean_zero (M : LocalClockedCatDTM) (n : Nat) :
    M.encClean n ⟨0, 0, 0, 0, ([], none, [])⟩ = 0 := by
  simp [LocalClockedCatDTM.encClean, clampWork, encodeTapeLocal, encodeSymsLocal, symCodeLocal]

private def LocalClockedCatDTM.stepWithInstr (M : LocalClockedCatDTM) (n : Nat)
    (c : LocalDTMConfig M) (τ : Fin (M.catBits n) → Bool) (ins : CatDTMInstr) :
    Fin (2 ^ M.cleanBits n) × (Fin (M.catBits n) → Bool) :=
  if ins.1 then
    let cNext : LocalDTMConfig M :=
      { haltTag := if ins.2.1 then 2 else 1
        q := 0, inPos := 0, cPos := 0, work := ([], none, []) }
    have hTag : cNext.haltTag < 3 := by dsimp [cNext]; split_ifs <;> omega
    have hQ : cNext.q < M.numStates := by dsimp [cNext, LocalClockedCatDTM.numStates]; omega
    have hIn : cNext.inPos < n + 2 := by dsimp [cNext]; omega
    have hC : cNext.cPos < M.catPosBound n := by
      dsimp [cNext, LocalClockedCatDTM.catPosBound]; omega
    (⟨M.encClean n cNext, M.encClean_bound n cNext hTag hQ hIn hC⟩, τ)
  else
    let q' := ins.2.2.1
    let inMv := mvOfNat ins.2.2.2.1
    let wSym := ins.2.2.2.2.1
    let wMv := mvOfNat ins.2.2.2.2.2.1
    let cBit' := ins.2.2.2.2.2.2.1
    let cMv := mvOfNat ins.2.2.2.2.2.2.2
    if hq : q' < M.numStates then
      if hin : c.inPos < n + 2 then
        if hc : c.cPos < M.catPosBound n then
          let w1 := BinaryMachine.write wSym c.work
          let w2 := clampWork (M.wLen n) (match wMv with
            | .left => BinaryMachine.left w1 | .stay => w1 | .right => BinaryMachine.right w1)
          let cNext : LocalDTMConfig M :=
            { haltTag := 0, q := q', inPos := clampPos (n + 2) c.inPos inMv,
              cPos := clampPos (M.catPosBound n) c.cPos cMv, work := w2 }
          (⟨M.encClean n cNext,
              M.encClean_bound n cNext (by dsimp [cNext]; omega) hq (clampPos_lt hin _)
                (clampPos_lt hc _)⟩,
            writeCatBit τ c.cPos cBit')
        else (⟨0, Nat.one_le_two_pow⟩, τ)
      else (⟨0, Nat.one_le_two_pow⟩, τ)
    else (⟨0, Nat.one_le_two_pow⟩, τ)

/-- Concrete `PNP.BCKLS14.CatMachine` slice induced at input length `n` by `M`. -/
def LocalClockedCatDTM.toCatMachine (M : LocalClockedCatDTM) (n : Nat) :
    PNP.BCKLS14.CatMachine (M.cleanBits n) (M.catBits n) Word where
  start := ⟨0, Nat.one_le_two_pow⟩
  halted s := (M.decClean n s.1).haltTag ≠ 0
  accept s := (M.decClean n s.1).haltTag = 2
  step x cfg :=
    let c := M.decClean n cfg.1.1
    let τ := cfg.2
    if c.haltTag ≠ 0 then (cfg.1, τ)
    else
      let cBit := readCatBit τ c.cPos
      let idx := 24 * c.q + 6 * symIdx (readInput x c.inPos) +
        2 * symCodeLocal c.work.2.1 + (if cBit then 1 else 0)
      M.stepWithInstr n c τ (M.rows[idx]?.getD (true, false, 0, 1, none, 1, false, 1))

/-- Absorbing property holds unconditionally for `M.toCatMachine n`. -/
theorem LocalClockedCatDTM.toCatMachine_absorbing (M : LocalClockedCatDTM) (n : Nat) :
    (M.toCatMachine n).Absorbing := by
  intro x q τ hq
  dsimp only [LocalClockedCatDTM.toCatMachine] at hq ⊢
  rw [ite_eq_left]
  intro hn; exact False.elim (hq hn)

/-- Predicate asserting that `M : LocalClockedCatDTM` catalytically decides `L : Word → Bool`
across all input lengths `n` within polynomial step clock `M.clock n`. -/
def LocalClockedCatDTM.Decides (M : LocalClockedCatDTM) (L : Word → Bool) : Prop :=
  ∀ (n : Nat) (x : Word), x.length = n →
    let M' := M.toCatMachine n
    M'.Absorbing ∧
    ∀ τ : Fin (M.catBits n) → Bool, ∃ k ≤ M.clock n,
      M'.halted (M'.run x τ k).1 ∧
      (M'.run x τ k).2 = τ ∧
      (M'.accept (M'.run x τ k).1 ↔ L x = true)

/-- **Repaired Step-Charged Deterministic Catalytic Logspace (`ClockedInCatLogspace`):**
`L : Word → Bool` is catalytically decided uniformly by a concrete `Type 0` `LocalClockedCatDTM`
within polynomial clock `M.clock n` (`https://doi.org/10.1016/j.ic.2015.04.006`). -/
def ClockedInCatLogspace (L : Word → Bool) : Prop :=
  ∃ M : LocalClockedCatDTM, M.Decides L

private theorem runLSFrom_bounds (M : ConsFreePrograms.LogSpaceProg) (x : Word) :
    ∀ (t : Nat) (cfg cfg' : ConsFreePrograms.LogSpaceConfig),
      cfg.state < M.numStates → cfg.inPos ≤ x.length + 1 →
      ConsFreePrograms.runLSFrom M x t cfg = .inr cfg' →
      cfg'.state < M.numStates ∧ cfg'.inPos ≤ x.length + 1
  | 0, _, _, hq, hp, h => by cases h; exact ⟨hq, hp⟩
  | t + 1, cfg, cfg', hq, hp, h => by
      dsimp only [ConsFreePrograms.runLSFrom, ConsFreePrograms.stepLSConfig] at h
      simp only [hq, ↓reduceDIte] at h
      cases htr : M.trans ⟨cfg.state, hq⟩ (ConsFreePrograms.readLSInput x cfg.inPos) cfg.work.2.1 with
      | halt _ => rw [htr] at h; cases h
      | cont q' inMv ws wm =>
          rw [htr] at h
          have hin : inMv.applyInput x.length cfg.inPos ≤ x.length + 1 := by
            cases inMv <;> simp [ConsFreePrograms.LSMove.applyInput] <;> omega
          exact runLSFrom_bounds M x t _ cfg' q'.isLt hin h

private noncomputable def compileLogSpaceProg (M : ConsFreePrograms.LogSpaceProg)
    (c d C K : Nat) : LocalClockedCatDTM :=
  let rows : List CatDTMInstr :=
    (List.range (24 * M.numStates)).map fun idx =>
      let q := idx / 24
      let rem := idx % 24
      let sIdx := rem / 6
      let rem2 := rem % 6
      let wCode := rem2 / 2
      let inSym : ConsFreePrograms.LSInputSym := match sIdx with
        | 0 => .leftEnd | 1 => .bit false | 2 => .bit true | _ => .rightEnd
      let wSym := codeToSymLocal wCode
      if hq : q < M.numStates then
        match M.trans ⟨q, hq⟩ inSym wSym with
        | .halt b => (true, b, 0, 1, none, 1, false, 1)
        | .cont q' inMv ws wm => (false, false, q'.1, natOfLSMv inMv, ws, natOfLSMv wm, false, 1)
      else (true, false, 0, 1, none, 1, false, 1)
  { rawStates := M.numStates, wSpaceC := c, wSpaceD := c + d,
    catC := 0, catD := 0, clockC := C, clockD := K, rows := rows }

/-- **Inclusion `L ⊆ CL` (`ConsFreePrograms.InBM_L ⊆ ClockedInCatLogspace`):**
Every deterministic logspace language (`InBM_L`) compiles into a zero-catalytic-bit
`LocalClockedCatDTM` deciding `L` in polynomial time via `ConsFreePrograms.logSpace_poly_time`. -/
theorem inBM_L_subset_clockedInCatLogspace {L : Word → Bool}
    (hL : ConsFreePrograms.InBM_L L) : ClockedInCatLogspace L := by
  classical
  obtain ⟨M, c, d, C, K, hComp, hPoly⟩ := ConsFreePrograms.logSpace_poly_time hL
  let D := compileLogSpaceProg M c d C K
  refine ⟨D, fun n x hx => ⟨D.toCatMachine_absorbing n, fun τ => ?_⟩⟩
  have hcat0 : D.catBits n = 0 := by simp [D, compileLogSpaceProg, LocalClockedCatDTM.catBits]
  have hτeq : ∀ τ' : Fin (D.catBits n) → Bool, τ' = τ := fun τ' =>
    funext fun i => absurd (Nat.lt_of_lt_of_eq i.isLt hcat0) (Nat.not_lt_zero _)
  obtain ⟨steps0, hEv0, hSp0⟩ := hComp x
  have hEvPoly : ConsFreePrograms.evalLS M x (C * (x.length + 2) ^ K) = some (L x) := hPoly x
  let k0 := min steps0 (C * (x.length + 2) ^ K)
  have hk0_le0 : k0 ≤ steps0 := min_le_left _ _
  have hk0_leP : k0 ≤ C * (x.length + 2) ^ K := min_le_right _ _
  have hEvK0 : ConsFreePrograms.evalLS M x k0 = some (L x) := by
    rcases min_cases steps0 (C * (x.length + 2) ^ K) with ⟨hk, _⟩ | ⟨hk, _⟩
    · dsimp only [k0]; rw [hk]; exact hEv0
    · dsimp only [k0]; rw [hk]; exact hEvPoly
  have hSpW : ∀ t ≤ k0, match ConsFreePrograms.runLSOutcome M x t with
      | .inr cfg => PNP.SATTimeSpaceTradeoff.SpaceBounded (D.wLen n) (cfg.state, cfg.work)
      | .inl _ => True := by
    intro t ht; have hsub := hSp0 t (le_trans ht hk0_le0)
    cases hr : ConsFreePrograms.runLSOutcome M x t with
    | inl _ => trivial
    | inr cfg =>
        rw [hr] at hsub
        have hwLe : c * (Nat.log2 (x.length + 1) + 1) + (d + 1) ≤ D.wLen n := by
          have hlg := log2_succ_le_clog2 n
          dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.wLen]
          subst hx; nlinarith
        unfold PNP.SATTimeSpaceTradeoff.SpaceBounded at hsub ⊢
        dsimp only at hsub ⊢
        omega
  have hRunOne : ∀ u, ConsFreePrograms.runLSFrom M x 1 u =
      ConsFreePrograms.stepLSConfig M x u := fun u => by
    dsimp only [ConsFreePrograms.runLSFrom]
    cases ConsFreePrograms.stepLSConfig M x u <;> rfl
  have hSim : ∀ (t : Nat), t ≤ k0 →
      match ConsFreePrograms.runLSOutcome M x t with
      | .inl b =>
          let st := ((D.toCatMachine n).run x τ t).1
          (D.toCatMachine n).halted st ∧ ((D.toCatMachine n).accept st ↔ b = true)
      | .inr cfg =>
          D.decClean n ((D.toCatMachine n).run x τ t).1.1 =
            ⟨0, cfg.state, cfg.inPos, 0, cfg.work⟩ := by
    intro t; induction t with
    | zero =>
        intro _
        dsimp only [ConsFreePrograms.runLSOutcome, ConsFreePrograms.runLSFrom,
          ConsFreePrograms.initialLSConfig, PNP.BCKLS14.CatMachine.run, Function.iterate_zero, id]
        rw [show ((D.toCatMachine n).start).1 = D.encClean n ⟨0, 0, 0, 0, ([], none, [])⟩ from
          (D.encClean_zero n).symm]
        exact D.decClean_encClean n ⟨0, 0, 0, 0, ([], none, [])⟩ (by dsimp; decide)
          (by dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.numStates]
              exact lt_of_lt_of_le M.numStates_pos (le_max_left _ _))
          (Nat.succ_pos _)
          (by dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.catPosBound]; omega)
          (by simp) (by simp)
    | succ t ih =>
        intro ht
        have iht := ih (Nat.le_of_succ_le ht)
        have hsp_t := hSpW t (Nat.le_of_succ_le ht)
        rw [show ConsFreePrograms.runLSOutcome M x (t + 1) =
            match ConsFreePrograms.runLSOutcome M x t with
            | .inl b => .inl b
            | .inr cfg => ConsFreePrograms.stepLSConfig M x cfg by
          simp only [ConsFreePrograms.runLSOutcome, ConsFreePrograms.runLSFrom_add]
          cases ConsFreePrograms.runLSFrom M x t ConsFreePrograms.initialLSConfig
          · rfl
          · exact hRunOne _]
        rw [show ((D.toCatMachine n).run x τ (t + 1)) =
            (D.toCatMachine n).step x ((D.toCatMachine n).run x τ t) by
          simp only [PNP.BCKLS14.CatMachine.run, Function.iterate_succ_apply']]
        cases hr : ConsFreePrograms.runLSOutcome M x t with
        | inl b =>
            rw [hr] at iht; dsimp only at iht ⊢
            rw [D.toCatMachine_absorbing n x _ _ iht.1]
            exact iht
        | inr cfg =>
            rw [hr] at iht hsp_t
            have hInB := runLSFrom_bounds M x t ConsFreePrograms.initialLSConfig cfg
              M.numStates_pos (Nat.zero_le _) hr
            have hS : symIdx (readInput x cfg.inPos) < 4 := by
              cases hri : readInput x cfg.inPos with
              | leftEnd => decide | rightEnd => decide | bit b => cases b <;> decide
            have hW : symCodeLocal cfg.work.2.1 < 3 := symCodeLocal_lt _
            let idx := 24 * cfg.state + 6 * symIdx (readInput x cfg.inPos) +
              2 * symCodeLocal cfg.work.2.1 + 0
            have hIdxLt : idx < 24 * M.numStates := by
              dsimp only [idx]; have := hInB.1; omega
            have hRow : D.rows[idx]? = some (if hq : cfg.state < M.numStates then
                match M.trans ⟨cfg.state, hq⟩ (ConsFreePrograms.readLSInput x cfg.inPos)
                    cfg.work.2.1 with
                | .halt b => (true, b, 0, 1, none, 1, false, 1)
                | .cont q' inMv ws wm =>
                    (false, false, q'.1, natOfLSMv inMv, ws, natOfLSMv wm, false, 1)
                else (true, false, 0, 1, none, 1, false, 1)) := by
              have hdiv24 : idx / 24 = cfg.state := by dsimp only [idx]; omega
              have hmod24 : idx % 24 = 6 * symIdx (readInput x cfg.inPos) +
                  2 * symCodeLocal cfg.work.2.1 := by dsimp only [idx]; omega
              have hs6 : (idx % 24) / 6 = symIdx (readInput x cfg.inPos) := by
                rw [hmod24]; omega
              have hw2 : ((idx % 24) % 6) / 2 = symCodeLocal cfg.work.2.1 := by
                rw [hmod24]; omega
              have hSymEq : (match (idx % 24) / 6 with
                  | 0 => .leftEnd | 1 => .bit false | 2 => .bit true | _ => .rightEnd) =
                  ConsFreePrograms.readLSInput x cfg.inPos := by
                rw [hs6, readInput_eq_readLSInput]
                cases ConsFreePrograms.readLSInput x cfg.inPos with
                | leftEnd => rfl | rightEnd => rfl | bit b => cases b <;> rfl
              dsimp only [D, compileLogSpaceProg]
              rw [List.getElem?_map, List.getElem?_range hIdxLt]
              simp only [Option.map_some, hdiv24, hSymEq, hw2, codeToSymLocal_symCodeLocal]
            obtain ⟨st, hst⟩ : ∃ st, st = (D.toCatMachine n).run x τ t := ⟨_, rfl⟩
            rw [← hst] at iht
            have hcBitF : readCatBit st.2 0 = false := by
              dsimp only [readCatBit]; split_ifs with hc; exact False.elim (by omega); rfl
            have hTag : (D.decClean n st.1.1).haltTag = 0 := by rw [iht]
            have hQ : (D.decClean n st.1.1).q = cfg.state := by rw [iht]
            have hIn : (D.decClean n st.1.1).inPos = cfg.inPos := by rw [iht]
            have hC : (D.decClean n st.1.1).cPos = 0 := by rw [iht]
            have hW : (D.decClean n st.1.1).work = cfg.work := by rw [iht]
            have hcBitF' : readCatBit st.2 (D.decClean n st.1.1).cPos = false := by
              rw [hC]; exact hcBitF
            have hIdxEq : 24 * (D.decClean n st.1.1).q +
                6 * symIdx (readInput x (D.decClean n st.1.1).inPos) +
                2 * symCodeLocal (D.decClean n st.1.1).work.2.1 +
                (if readCatBit st.2 (D.decClean n st.1.1).cPos then 1 else 0) = idx := by
              rw [hQ, hIn, hW, hcBitF']; rfl
            rw [← hst]
            dsimp only [ConsFreePrograms.stepLSConfig]
            simp only [hInB.1, ↓reduceDIte]
            cases htr : M.trans ⟨cfg.state, hInB.1⟩
                (ConsFreePrograms.readLSInput x cfg.inPos) cfg.work.2.1 with
            | halt b =>
                dsimp only [LocalClockedCatDTM.toCatMachine]
                simp only [hTag, ne_eq, not_true_eq_false, ↓reduceIte]
                rw [hIdxEq, hRow]
                simp only [hInB.1, ↓reduceDIte, htr, Option.getD_some,
                  LocalClockedCatDTM.stepWithInstr, ↓reduceIte]
                have htb : (if b then 2 else 1) < 3 := by cases b <;> decide
                have hdec := D.decClean_encClean n
                  ⟨if b then 2 else 1, 0, 0, 0, ([], none, [])⟩ htb
                  (by dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.numStates]
                      exact lt_of_lt_of_le M.numStates_pos (le_max_left _ _))
                  (Nat.succ_pos _)
                  (by dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.catPosBound]; omega)
                  (by simp) (by simp)
                change (D.decClean n _).haltTag ≠ 0 ∧ ((D.decClean n _).haltTag = 2 ↔ b = true)
                rw [hdec]; cases b <;> simp
            | cont q' inMv ws wm =>
                have hspNext := hSpW (t + 1) ht
                have hr' : ConsFreePrograms.runLSFrom M x t ConsFreePrograms.initialLSConfig =
                    .inr cfg := hr
                rw [show ConsFreePrograms.runLSOutcome M x (t + 1) =
                    .inr ⟨q'.1, inMv.applyInput x.length cfg.inPos,
                      wm.applyWork (BinaryMachine.write ws cfg.work)⟩ by
                  simp only [ConsFreePrograms.runLSOutcome, ConsFreePrograms.runLSFrom_add]
                  rw [hr']; dsimp only; rw [hRunOne]; dsimp only [ConsFreePrograms.stepLSConfig]
                  simp [hInB.1, htr]] at hspNext
                dsimp only at hspNext
                unfold PNP.SATTimeSpaceTradeoff.SpaceBounded at hspNext
                dsimp only at hspNext
                dsimp only [LocalClockedCatDTM.toCatMachine]
                simp only [hTag, ne_eq, not_true_eq_false, ↓reduceIte]
                rw [hIdxEq, hRow]
                simp only [hInB.1, ↓reduceDIte, htr, Option.getD_some,
                  LocalClockedCatDTM.stepWithInstr, Bool.false_eq_true, ↓reduceIte]
                have hq'Lt : q'.1 < D.numStates := by
                  dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.numStates]; omega
                have hinLt : (D.decClean n st.1.1).inPos < n + 2 := by
                  rw [hIn]; have := hInB.2; omega
                have hcLt : (D.decClean n st.1.1).cPos < D.catPosBound n := by
                  rw [hC]; dsimp [LocalClockedCatDTM.catPosBound]; omega
                simp only [hq'Lt, hinLt, hcLt, ↓reduceDIte]
                change D.decClean n (D.encClean n _) = _
                rw [hIn, hC, hW]
                have hwMv : (match mvOfNat (natOfLSMv wm) with
                    | .left => BinaryMachine.left (BinaryMachine.write ws cfg.work)
                    | .stay => BinaryMachine.write ws cfg.work
                    | .right => BinaryMachine.right (BinaryMachine.write ws cfg.work)) =
                    wm.applyWork (BinaryMachine.write ws cfg.work) := by
                  cases wm <;> rfl
                have hInEq : clampPos (n + 2) cfg.inPos (mvOfNat (natOfLSMv inMv)) =
                    inMv.applyInput x.length cfg.inPos := by
                  rw [hx]; exact applyMove_eq_applyInput (by have := hInB.2; omega) inMv
                have hCEq : clampPos (D.catPosBound n) 0 (mvOfNat 1) = 0 := rfl
                rw [hwMv, clampWork_eq_of_le (by omega) (by omega), hInEq, hCEq]
                have hinLt' : cfg.inPos < n + 2 := by have := hInB.2; omega
                have hcLt' : (0 : Nat) < D.catPosBound n := by
                  dsimp [LocalClockedCatDTM.catPosBound]; omega
                exact D.decClean_encClean n _ (by dsimp; decide) hq'Lt
                  (by rw [← hInEq]; exact clampPos_lt hinLt' _) hcLt'
                  (by dsimp; omega) (by dsimp; omega)
  have hk0Sim := hSim k0 le_rfl
  cases hOut : ConsFreePrograms.runLSOutcome M x k0 with
  | inr _ => unfold ConsFreePrograms.evalLS at hEvK0; rw [hOut] at hEvK0; cases hEvK0
  | inl b =>
      unfold ConsFreePrograms.evalLS at hEvK0; rw [hOut] at hEvK0
      have hb : b = L x := Option.some.inj hEvK0
      rw [hOut] at hk0Sim; dsimp only at hk0Sim
      refine ⟨k0, le_trans hk0_leP (by dsimp [D, compileLogSpaceProg, LocalClockedCatDTM.clock]; rw [hx]),
        hk0Sim.1, hτeq _, by rw [hk0Sim.2, hb]⟩

/-- **Legacy Embedding `ClockedInCatLogspace ⊆ DalLagoSchoeppLogspaceGoICore.InCatLogspace`:**
Every uniformly step-charged `ClockedInCatLogspace` language embeds into legacy slice-wise
`DalLagoSchoeppLogspaceGoICore.InCatLogspace`. -/
theorem clockedInCatLogspace_subset_legacy {L : Word → Bool}
    (hL : ClockedInCatLogspace L) : DalLagoSchoeppLogspaceGoICore.InCatLogspace L := by
  classical
  obtain ⟨M, hM⟩ := hL
  refine ⟨fun n => M.cleanBits n + 1, fun n => M.catBits n, ⟨M.spaceK + 1, fun n => ?_⟩, fun n => ?_⟩
  · have hb := M.space_bounds n
    have hlog : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h1 : M.cleanBits n + 1 ≤ (M.spaceK + 1) * (Nat.log 2 (n + 2) + 1) := by nlinarith
    have h2 : M.catBits n ≤ (n + 2) ^ (M.spaceK + 1) :=
      le_trans hb.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    exact ⟨h1, h2⟩
  · let M' := M.toCatMachine n
    let B := 2 ^ M.cleanBits n
    have hBpos : 0 < B := Nat.one_le_two_pow
    have h2B : B < 2 ^ (M.cleanBits n + 1) := by
      dsimp only [B]; rw [Nat.pow_succ]; omega
    let M_slice : PNP.BCKLS14.CatMachine (M.cleanBits n + 1) (M.catBits n) Word :=
      { start := ⟨0, Nat.one_le_two_pow⟩
        halted := fun q => if hq : q.1 < B then M'.halted ⟨q.1, hq⟩ else True
        accept := fun q => if hq : q.1 < B then M'.accept ⟨q.1, hq⟩ else False
        step := fun x cfg =>
          if hq : cfg.1.1 < B then
            if M'.halted ⟨cfg.1.1, hq⟩ then (cfg.1, cfg.2)
            else if x.length = n then
              let nx := M'.step x (⟨cfg.1.1, hq⟩, cfg.2)
              (⟨nx.1.1, lt_of_lt_of_le nx.1.isLt (by rw [Nat.pow_succ]; omega)⟩, nx.2)
            else (⟨B, h2B⟩, cfg.2)
          else (cfg.1, cfg.2) }
    have hAbs : M_slice.Absorbing := by
      intro x q τ hq
      dsimp only [M_slice] at hq ⊢
      by_cases hlt : q.1 < B
      · simp only [hlt, ↓reduceDIte] at hq ⊢
        simp only [hq, ↓reduceIte]
      · simp only [hlt, ↓reduceDIte]
    refine ⟨M_slice, hAbs, fun x τ => ?_⟩
    by_cases hx : x.length = n
    · obtain ⟨_, hSpec⟩ := hM n x hx
      obtain ⟨k, _, hHalt, hTape, hAcc⟩ := hSpec τ
      have hLift : ∀ t : Nat,
          M_slice.run x τ t =
            (⟨(M'.run x τ t).1.1,
                lt_of_lt_of_le (M'.run x τ t).1.isLt (by rw [Nat.pow_succ]; omega)⟩,
              (M'.run x τ t).2) := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
            rw [show M_slice.run x τ (t + 1) = M_slice.step x (M_slice.run x τ t) by
              simp only [PNP.BCKLS14.CatMachine.run, Function.iterate_succ_apply']]
            rw [ih]
            dsimp only [M_slice]
            have hlt : (M'.run x τ t).1.1 < B := (M'.run x τ t).1.isLt
            simp only [hlt, ↓reduceDIte]
            by_cases hh : M'.halted ⟨(M'.run x τ t).1.1, hlt⟩
            · simp only [hh, ↓reduceIte]
              have habs := M.toCatMachine_absorbing n x ⟨(M'.run x τ t).1.1, hlt⟩
                (M'.run x τ t).2 hh
              have hEta : (⟨(M'.run x τ t).1.1, hlt⟩, (M'.run x τ t).2) = M'.run x τ t :=
                Prod.ext (Fin.ext rfl) rfl
              rw [hEta] at habs
              have hRun1 : M'.run x τ (t + 1) = M'.step x (M'.run x τ t) := by
                simp only [PNP.BCKLS14.CatMachine.run, Function.iterate_succ_apply']
              rw [hRun1, habs]
            · simp only [hh, ↓reduceIte, hx]
              have hRun1 : M'.run x τ (t + 1) = M'.step x (M'.run x τ t) := by
                simp only [PNP.BCKLS14.CatMachine.run, Function.iterate_succ_apply']
              rw [hRun1]
      have hltK : (M'.run x τ k).1.1 < B := (M'.run x τ k).1.isLt
      refine ⟨k, ?_, ?_, ?_⟩
      · rw [hLift k]; simp only [M_slice, hltK, ↓reduceDIte]; exact hHalt
      · rw [hLift k]; exact hTape
      · rw [hLift k]; simp only [M_slice, hltK, ↓reduceDIte]
        exact hAcc.trans ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    · have hNotH : ¬ M'.halted ⟨0, hBpos⟩ := by
        change ¬ (M.decClean n 0).haltTag ≠ 0
        rw [M.decClean_zero_haltTag]; decide
      have hStep : M_slice.step x (M_slice.start, τ) = (⟨B, h2B⟩, τ) := by
        dsimp only [M_slice]
        by_cases hq : (0 : Nat) < B
        · simp only [hq, ↓reduceDIte]
          by_cases hh : M'.halted ⟨0, hq⟩
          · exact False.elim (hNotH hh)
          · simp only [hh, ↓reduceIte, hx]
        · exact False.elim (hq hBpos)
      refine ⟨1, ?_, ?_, ?_⟩
      · change M_slice.halted (M_slice.step x (M_slice.start, τ)).1
        rw [hStep]; simp only [M_slice, lt_irrefl, ↓reduceDIte]
      · change (M_slice.step x (M_slice.start, τ)).2 = τ
        rw [hStep]
      · change (M_slice.accept (M_slice.step x (M_slice.start, τ)).1 ↔
            x.length = n ∧ L x = true)
        rw [hStep]; dsimp only [M_slice]
        split_ifs with h
        · exact absurd h (lt_irrefl B)
        · exact ⟨False.elim, fun ⟨h, _⟩ => hx h⟩

/-- **Step-0 Blindness for `LocalClockedCatDTM`:**
Any deterministic catalytic machine with `clockC = 0` (`clock n = 0`) never reaches a halted state
within `0` steps (`M'.halted M'.start = False`), hence decides no language at all. -/
theorem localClockedCatDTM_t0_blindness (M : LocalClockedCatDTM) (h0 : M.clockC = 0)
    (L : Word → Bool) : ¬ M.Decides L := by
  intro hDec
  obtain ⟨_, hSpec⟩ := hDec 0 [] rfl
  let τ : Fin (M.catBits 0) → Bool := fun _ => false
  obtain ⟨k, hk, hhalt, _, _⟩ := hSpec τ
  have hk0 : k = 0 := by
    have : M.clock 0 = 0 := by simp [LocalClockedCatDTM.clock, h0]
    omega
  subst hk0
  change (M.decClean 0 0).haltTag ≠ 0 at hhalt
  exact hhalt (M.decClean_zero_haltTag 0)

/-- Total numeric encoding of a `LocalClockedCatDTM` into `ℕ`. -/
def encodeLocalCatDTM (M : LocalClockedCatDTM) : Nat :=
  let n1 := Nat.pair M.rawStates (Nat.pair M.wSpaceC M.wSpaceD)
  let n2 := Nat.pair M.catC (Nat.pair M.catD (Nat.pair M.clockC M.clockD))
  Nat.pair n1 (Nat.pair n2 (Encodable.encode M.rows))

/-- Total decoding from `ℕ` onto `LocalClockedCatDTM`. -/
@[irreducible] def decodeLocalCatDTM (e : Nat) : LocalClockedCatDTM :=
  let (n1, rhs) := e.unpair
  let (n2, rCode) := rhs.unpair
  let (rawS, wcd) := n1.unpair
  let (wc, wd) := wcd.unpair
  let (cc, cdtd) := n2.unpair
  let (cd, td') := cdtd.unpair
  let (tc, td) := td'.unpair
  { rawStates := rawS, wSpaceC := wc, wSpaceD := wd,
    catC := cc, catD := cd, clockC := tc, clockD := td,
    rows := (Encodable.decode rCode).getD [] }

/-- Exact round-trip decoding for `encodeLocalCatDTM`. -/
@[simp] theorem decodeLocalCatDTM_encode (M : LocalClockedCatDTM) :
    decodeLocalCatDTM (encodeLocalCatDTM M) = M := by
  unfold decodeLocalCatDTM encodeLocalCatDTM
  simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some]

-- Unary diagonal acceptance predicate for `decodeLocalCatDTM`.
open Classical in
private noncomputable def localCatDTMAcceptsSlice (M : LocalClockedCatDTM) (n : Nat) : Bool :=
  let M' := M.toCatMachine n
  let x := List.replicate n false
  let τ : Fin (M.catBits n) → Bool := fun _ => false
  decide (∃ k ≤ M.clock n, M'.halted (M'.run x τ k).1 ∧
    (M'.run x τ k).2 = τ ∧ M'.accept (M'.run x τ k).1)

open Classical in
/-- Explicit unary diagonal language outside `ClockedInCatLogspace`. -/
noncomputable def localDiagCatDTMLang (x : Word) : Bool :=
  !(localCatDTMAcceptsSlice (decodeLocalCatDTM x.length) x.length)

open Classical in
/-- **Cantor Tally Anti-Collapse for `ClockedInCatLogspace`:**
No `LocalClockedCatDTM` decides `localDiagCatDTMLang` (`ClockedInCatLogspace ⊊ 2^ℕ`). -/
theorem clockedInCatLogspace_cantor_anti_collapse :
    (∀ L : Word → Bool, ClockedInCatLogspace L →
      DalLagoSchoeppLogspaceGoICore.InCatLogspace L) ∧
    ¬ ClockedInCatLogspace localDiagCatDTMLang ∧
    (∃ f : Nat → Bool, ¬ ClockedInCatLogspace (fun x => f x.length)) ∧
    (∃ L : Word → Bool, ¬ ClockedInCatLogspace L) := by
  have hNot : ¬ ClockedInCatLogspace localDiagCatDTMLang := by
    rintro ⟨M, hDec⟩
    set n := encodeLocalCatDTM M
    let x0 : Word := List.replicate n false
    have hx0 : x0.length = n := List.length_replicate
    obtain ⟨hAbs, hSpec⟩ := hDec n x0 hx0
    have hd : decodeLocalCatDTM n = M := decodeLocalCatDTM_encode M
    let τ : Fin (M.catBits n) → Bool := fun _ => false
    obtain ⟨k, hkLe, hHalt, hTape, hAcc⟩ := hSpec τ
    cases hSlice : localCatDTMAcceptsSlice M n
    · have hLx : localDiagCatDTMLang x0 = true := by
        dsimp only [localDiagCatDTMLang]; rw [hx0, hd, hSlice]; rfl
      have hAc := hAcc.mpr hLx
      have ht : localCatDTMAcceptsSlice M n = true := by
        dsimp only [localCatDTMAcceptsSlice]
        exact decide_eq_true ⟨k, hkLe, hHalt, hTape, hAc⟩
      rw [hSlice] at ht; cases ht
    · have hNotLx : localDiagCatDTMLang x0 = false := by
        dsimp only [localDiagCatDTMLang]; rw [hx0, hd, hSlice]; rfl
      have hex : ∃ k' ≤ M.clock n, (M.toCatMachine n).halted ((M.toCatMachine n).run x0 τ k').1 ∧
          ((M.toCatMachine n).run x0 τ k').2 = τ ∧
          (M.toCatMachine n).accept ((M.toCatMachine n).run x0 τ k').1 := by
        dsimp only [localCatDTMAcceptsSlice] at hSlice
        exact of_decide_eq_true hSlice
      obtain ⟨k', _, hHalt', _, hAcc'⟩ := hex
      let M' := M.toCatMachine n
      have hSame : M'.run x0 τ k' = M'.run x0 τ k := by
        rcases le_total k' k with hle | hle
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          exact (M'.run_eq_of_halted hAbs x0 τ hHalt' d).symm
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          exact M'.run_eq_of_halted hAbs x0 τ hHalt d
      have hAccK : M'.accept (M'.run x0 τ k).1 := by rw [← hSame]; exact hAcc'
      have hT := hAcc.mp hAccK
      rw [hNotLx] at hT; cases hT
  refine ⟨fun _ h => clockedInCatLogspace_subset_legacy h, hNot,
    ⟨fun k => localDiagCatDTMLang (List.replicate k false), fun hT => hNot ?_⟩,
    ⟨localDiagCatDTMLang, hNot⟩⟩
  obtain ⟨M, hM⟩ := hT
  refine ⟨M, fun n x hx => ?_⟩
  have heq : (fun w : Word => localDiagCatDTMLang (List.replicate w.length false)) x =
      localDiagCatDTMLang x := by
    simp [localDiagCatDTMLang]
  simpa [heq] using hM n x hx

/-- **Repaired Open Complexity Question (`L = CL`):**
Whether deterministic logspace (`ConsFreePrograms.InBM_L`) coincides with step-charged deterministic
catalytic logspace (`ClockedInCatLogspace`, `https://doi.org/10.1016/j.ic.2015.04.006`) remains
open in complexity theory. -/
def ClockedOpenProblem_L_eq_CL : Prop :=
  ∀ L : Word → Bool, ConsFreePrograms.InBM_L L ↔ ClockedInCatLogspace L

/-- **Dal Lago–Schöpp Open Scope & Inclusions Preserved (`clocked_dallago_open_frontiers_preserved`,
`https://doi.org/10.1016/j.ic.2015.04.006`):**
Packages the step-charged deterministic catalytic logspace repair alongside all preserved genuine
results from `PNP.DalLagoSchoeppLogspaceGoICore`:
1. `LogspaceGoIMachine` decides strictly within `InBM_L ⊆ ClockedInCatLogspace ⊆ InCatLogspace`;
2. `t = 0` blindness and Cantor tally anti-collapse hold unconditionally for `ClockedInCatLogspace`;
3. Preserves `categorical_feedbackFree_vs_traced_separation`, `InNC1 ↔ PolyFeedbackFreeFin5GoIComputes`,
   `OpenProblem_NC1_eq_L` / `OpenProblem_L_ne_NC1`, and classical excluded-middle open status on
   `ClockedOpenProblem_L_eq_CL`. -/
theorem clocked_dallago_open_frontiers_preserved :
    (∀ (G : DalLagoSchoeppLogspaceGoICore.LogspaceGoIMachine) (L : Word → Bool),
      DalLagoSchoeppLogspaceGoICore.GoIDecides G L → ClockedInCatLogspace L) ∧
    (∀ L : Word → Bool, ConsFreePrograms.InBM_L L → ClockedInCatLogspace L) ∧
    (∀ L : Word → Bool, ClockedInCatLogspace L → DalLagoSchoeppLogspaceGoICore.InCatLogspace L) ∧
    ((∀ M : LocalClockedCatDTM, M.clockC = 0 → ∀ L : Word → Bool, ¬ M.Decides L) ∧
      (∃ f : Nat → Bool, ¬ ClockedInCatLogspace (fun x => f x.length)) ∧
      (∃ L : Word → Bool, ¬ ClockedInCatLogspace L)) ∧
    ((ClockedOpenProblem_L_eq_CL ∨ ¬ ClockedOpenProblem_L_eq_CL) ∧
      (DalLagoSchoeppLogspaceGoICore.OpenProblem_NC1_eq_L ∨
        DalLagoSchoeppLogspaceGoICore.OpenProblem_L_ne_NC1) ∧
      (∀ L : Word → Bool, PNP.SecondOrderBoundedArith.InNC1 L ↔
        DalLagoSchoeppLogspaceGoICore.PolyFeedbackFreeFin5GoIComputes L) ∧
      ((∀ (X Y : Type)
          (f : PNP.GoIPartialInvolutionTraceCore.PInj (X ⊕ Empty) (Y ⊕ Empty)),
          PNP.GoIPartialInvolutionTraceCore.IsNilpotentFeedback f 0) ∧
        (∀ f g : PNP.GoIPartialInvolutionTraceCore.IntHom
            DalLagoSchoeppLogspaceGoICore.fin5IntObj
            DalLagoSchoeppLogspaceGoICore.fin5IntObj,
          PNP.GoIPartialInvolutionTraceCore.IsNilpotentFeedback
            (PNP.GoIPartialInvolutionTraceCore.intWiring f g) 1) ∧
        (¬ PNP.GoIPartialInvolutionTraceCore.IsNilpotentFeedback
            DalLagoSchoeppLogspaceGoICore.twoStepFeedbackWitness 1 ∧
          PNP.GoIPartialInvolutionTraceCore.IsNilpotentFeedback
            DalLagoSchoeppLogspaceGoICore.twoStepFeedbackWitness 2) ∧
        (¬ ∃ k : Nat, PNP.GoIPartialInvolutionTraceCore.IsNilpotentFeedback
            PNP.GoIPartialInvolutionTraceCore.cycle2State k))) := by
  have hFront := DalLagoSchoeppLogspaceGoICore.open_complexity_frontiers_preserved
  refine ⟨fun G L hG => inBM_L_subset_clockedInCatLogspace (hFront.1 G L hG),
    fun _ hL => inBM_L_subset_clockedInCatLogspace hL,
    fun _ hL => clockedInCatLogspace_subset_legacy hL,
    ⟨localClockedCatDTM_t0_blindness, clockedInCatLogspace_cantor_anti_collapse.2.2.1,
      clockedInCatLogspace_cantor_anti_collapse.2.2.2⟩,
    Classical.em ClockedOpenProblem_L_eq_CL,
    hFront.2.2.2.2.2.1,
    hFront.2.2.2.1,
    DalLagoSchoeppLogspaceGoICore.categorical_feedbackFree_vs_traced_separation⟩

end DeterministicCatalyticLogspaceRepair

end PNP.ClockedHeller86AndCatalyticSiblingsRepairCore
