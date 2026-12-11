/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABDK21ConstantGadgetLiftingCore
import PNP.ABDK21FractionalCertificateFarkasCore
import PNP.ABDK21VersatileGadgetCore
import PNP.AlgebrizationBarrier
import PNP.BinaryMachine
import PNP.CommunicationComplexityClassesCore
import PNP.GrandBarrierSynthesis
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# ABDK21 Classical Adversary Lifting Atlas (`Type 0`, `InBPPcc`, `BinaryMachine`, & Barriers)

This top-level Atlas integrates Sections 3 and 6 of Anshu, Ben-David, and Kundu (*CCC 2021*,
LIPIcs Vol. 200, Art. 30, `https://doi.org/10.4230/LIPIcs.CCC.2021.30`,
`https://arxiv.org/abs/2012.03415`) with the rest of the `PNP` stack using **zero**
Mathlib imports and isolating Peano consistency strictly in the final capstone:

1. **`ABDK21` Core Classical Synthesis (`Section 1`):**
   - Unifies constant-gadget `Theorem 1 / Theorem 13` (`ver4` relation and partial-function
     lifting), `G_k` versatile-gadget universality (`Lemma 12`, `parityVer`, `ipFn`),
     `CAdvPartial ↔ cfbsPartial` (`Lemmas 26–27`), Farkas LP duality (`fbsAt = fcAt`),
     Chebyshev `PrOR_k` (`Lemma 28`), completion-shifted degree (`Theorem 29`), quantum
     adversary quadratic equivalence (`Theorem 30`), single-bit `mm1 ≤ AdvPartial` / `Adv₁ = λ`,
     and `[ABDK21-E1]`/`[ABDK21-E3]` guards.
2. **`InBPPcc` & `Type 0` Clocked `BinaryMachine` Bridge (`Section 2`):**
   - Converts `CommunicationComplexityClassesCore.HasBPPCost` and `InBPPcc` families into
     `HasRandCCCost` / `HasRandRelCCCost`, yielding direct `CAdvPartial`, `cfbsPartial`, and
     `ApproxDegLePartial` lower bounds for `BPP^{cc}` protocols computing lifted partial
     functions `f ∘ ver4^n`, and connects `CorePolyTimeFn ↔ BMPolyTimeFn` / `InBMFP` on
     `Type 0` clocked `BinaryMachine.Program`.
3. **Four Barriers & Peano-Isolated Grand Capstone (`Section 3`):**
   - Connects the ABDK21 classical adversary lifting framework with Baker–Gill–Solovay
     relativization, Aaronson–Wigderson algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`),
     Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`), and
     bounded-arithmetic unprovability (`VTC⁰` / `VNC¹`), culminating in
     `abdk21_peano_free_atlas` (unconditional) and `abdk21_grand_capstone`
     (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`-scoped).
-/

namespace PNP.ABDK21AdvLiftingAtlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.ABDK21VersatileGadgetCore (ver4 ver4_andEmbed ver4_orEmbed ver4_rsr parityVer
  parityVerGadget parityVer_rsr ipFn abdk21_lemma10_zero_comm_sampler abdk21_lemma11_ver4
  abdk21_lemma11_ver4_at_sixteenth abdk21_lemma12_universal_family)
open PNP.ABDK21ConstantGadgetLiftingCore (PartialBoolFn partialToRel CAdvRel CAdvPartial
  liftedRel liftedPartial hasRandCCCost_to_partialRel abdk21_e1_raw_third_fails_naive_threshold
  randComm_majority_amplify_partial abdk21_theorem13_ver4_rel
  abdk21_theorem13_ver4_partial_via_amp abdk21_theorem1_ver4)
open PNP.ABDK21FractionalCertificateFarkasCore (fbsAt fcAt fbsPartial fcPartial
  cfbsPartial totalPartial fbsAt_eq_fcAt fbsPartial_eq_fcPartial abdk21_lemma26
  abdk21_lemma27 mlEval mlEval_mem_Icc_of_bool_mem_Icc badPoly
  abdk21_e3_non_multilinear_counterexample ApproxDegLePartial abdk21_lemma28
  abdk21_theorem29 AdvPartial advPartial_le_cadvPartial abdk21_theorem30 mm1_le_advPartial)
open PNP.SpectralSensitivityAdv1EquivCore (spectralSens adv1 mm1
  abkrt21_thm28_spectral_adv1_equiv)
open PNP.RandomizedQueryAndCommCore (RandCommProtocol HasRandCCCost HasRandRelCCCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost
  CommFamily InBPPcc)
open PNP.BinaryMachine (Word Program)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn BMPolyTimeFn InBMFP
  corePolyTimeFn_iff_bmPolyTimeFn inBMFP_implies_inFP)
open PNP.HeytingRefutationLattice (SearchProblem InFP)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.AlgebrizationBarrier (algExtOracle algFixOracle PolyTower boolVec boolToZMod
  andBool orBool algebrization_prevents_p_eq_np_and_p_neq_np three_barriers_p_vs_np_synthesis)
open PNP.NaturalProofsBarrier (PRFEnsemble PRFSecure TruthTableProperty
  ConstructiveProperty LargeDensity UsefulAgainstBitSize razborov_rudich_natural_proofs_barrier)
open PNP.ParisWilkieAC0FregeIndependence (NumTerm SigmaB0Form satSigmaB0 updateEnv
  isParityPrefixForm)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof circuitEncLenTerm circuitWellFormedForm)
open PNP.VTC0AndVNC1KPTWitnessing (SecondOrderKPTProof circuitLBBodyS2)
open PNP.PichVTC0AndVNC1Unprovability (NC1RefutationResistant
  vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf
  vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf
  vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
  v0_vtc0_vnc1_unconditional_witnessing_contrast)
open PNP.GrandBarrierSynthesis (four_barrier_and_escape_route_synthesis)

/-! ## Section 1: Unified Classical ABDK21 Sections 3 & 6 Synthesis -/

section CoreSynthesis

/-- **`G_k` Universality & `ver4` Versatility Bundle (`abdk21_gk_versatility_synthesis`):**
Combines `ver4` zero-communication sampler (`Lemma 10`), `ver4` `1/16`-error information lower
bound (`Lemma 11`), and `G_k = parityVer k` universal Boolean-matrix embedding (`Lemma 12`). -/
theorem abdk21_gk_versatility_synthesis (k : Nat) (hk : 1 ≤ k) :
    ((parityVerGadget k hk).G = parityVer k ∧
      ∀ x y : Assignment k,
        parityVer k (fun i => PNP.ABDK21VersatileGadgetCore.andEmbed4 (x i))
          (fun i => PNP.ABDK21VersatileGadgetCore.andEmbed4 (y i)) = ipFn k x y) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → Bool),
      let m := max 1 (Fintype.card X)
      ∃ (eA : X → Fin m → Fin 4) (eB : Y → Fin m → Fin 4),
        ∀ x y, parityVer m (eA x) (eB y) = F x y) ∧
    (∀ (P : PNP.Dinur23HellingerAndMissingElementCore.PubCoinProtocol 2 (Fin 4)),
      PNP.ABDK21VersatileGadgetCore.pubComputesVer4 P (1 / 16) →
      1 / 16 ≤ PNP.ABDK21VersatileGadgetCore.pubInfoCost2 P
          (PNP.ABDK21VersatileGadgetCore.unifFiber ver4 false
            (PNP.ABDK21VersatileGadgetCore.ver4_fiber_nonempty false)) ∧
      1 / 16 ≤ PNP.ABDK21VersatileGadgetCore.pubInfoCost2 P
          (PNP.ABDK21VersatileGadgetCore.unifFiber ver4 true
            (PNP.ABDK21VersatileGadgetCore.ver4_fiber_nonempty true))) := by
  have hL12 := abdk21_lemma12_universal_family k hk
  refine ⟨⟨hL12.1.1, fun x y => ?_⟩, hL12.2, fun P hP => abdk21_lemma11_ver4_at_sixteenth P hP⟩
  exact hL12.1.2 x y

/-- **Complete Query & Lifting Summary for Partial Functions (`abdk21_partial_lifting_summary`):**
Given any partial Boolean function `f : PartialBoolFn n` and bounded-error protocol of cost `C`
for `f ∘ ver4^n`, packages:
1. `fbsAt f x = fcAt f x` and `fbsPartial f = fcPartial f` (Farkas duality);
2. `AdvPartial f ≤ CAdvPartial f ≤ cfbsPartial f ≤ 2 * CAdvPartial f` (`Lemmas 26–27` + `Thm 30`);
3. `CAdvPartial f ≤ 2 * (AdvPartial f)^2` (`Theorem 30`);
4. `cfbsPartial f ≤ 147456 * C` and `CAdvPartial f ≤ 73728 * C` (`Theorem 1 / Theorem 13`);
5. Polynomial-method bridge: any `d`-degree `ε`-approximator (`0 ≤ ε < 1/2`) enforces both
   `(2 / π) √((1 - 2ε) fbsPartial f) ≤ d` (`Lemma 28`) and
   `(1 / π) √((1 - 2ε) CAdvPartial f) ≤ d` (`Theorem 29`). -/
theorem abdk21_partial_lifting_summary {n C : Nat} (f : PartialBoolFn n)
    (hf : ∃ P : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool,
      P.cost ≤ C ∧ ∀ x y, f.Dom (fun i => ver4 (x i) (y i)) →
        P.fnErrProb (fun x y => f.val (fun i => ver4 (x i) (y i))) x y ≤ 1 / 3) :
    (∀ x : Assignment n, fbsAt f x = fcAt f x) ∧
    (fbsPartial f = fcPartial f) ∧
    (AdvPartial f ≤ CAdvPartial f ∧
      CAdvPartial f ≤ cfbsPartial f ∧
      cfbsPartial f ≤ 2 * CAdvPartial f ∧
      CAdvPartial f ≤ 2 * (AdvPartial f) ^ 2) ∧
    (CAdvPartial f ≤ 73728 * (C : ℝ) ∧ cfbsPartial f ≤ 147456 * (C : ℝ)) ∧
    (∀ {d : Nat} {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 → ApproxDegLePartial f ε d →
      (2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsPartial f) ≤ (d : ℝ) ∧
      (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤ (d : ℝ) ∧
      (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * CAdvPartial f) ≤ (d : ℝ)) := by
  have hThm1 : CAdvPartial f ≤ 73728 * (C : ℝ) := abdk21_theorem13_ver4_rel (partialToRel f)
    (hasRandCCCost_to_partialRel f (by norm_num) hf)
  have hL26 := abdk21_lemma26 f
  have hL27 := abdk21_lemma27 f
  have hT30 := abdk21_theorem30 f
  refine ⟨fun x => fbsAt_eq_fcAt f x, fbsPartial_eq_fcPartial f,
    ⟨hT30.1, hL27, hL26, hT30.2⟩,
    ⟨hThm1, by linarith⟩,
    fun {d ε} hε0 hε hap => ?_⟩
  have h28 := abdk21_lemma28 f hε0 hε hap
  have h29 := abdk21_theorem29 f hε0 hε hap
  exact ⟨h28, h29.1, h29.2⟩

/-- **Total-Function Query-to-Spectral Lifting Corollary (`abdk21_total_spectral_bridge`):**
For every total Boolean function `f : Assignment n → Bool`, spectral sensitivity equals `Adv₁`
and `MM₁`, sits below `AdvPartial ≤ CAdvPartial ≤ cfbsPartial ≤ 73728 * C` for any `1/3`-error
`ver4^n`-lifted protocol of cost `C`. -/
theorem abdk21_total_spectral_bridge {n C : Nat} (f : Assignment n → Bool)
    (hf : ∃ P : RandCommProtocol (Fin n → Fin 4) (Fin n → Fin 4) Bool,
      P.cost ≤ C ∧ ∀ x y, P.fnErrProb (fun x y => f (fun i => ver4 (x i) (y i))) x y ≤ 1 / 3) :
    spectralSens f = adv1 f ∧
    spectralSens f = mm1 f ∧
    spectralSens f ≤ AdvPartial (totalPartial f) ∧
    AdvPartial (totalPartial f) ≤ CAdvPartial (totalPartial f) ∧
    CAdvPartial (totalPartial f) ≤ 73728 * (C : ℝ) := by
  obtain ⟨_, hAdv1, _, _, _, hMM1, _, _⟩ := abkrt21_thm28_spectral_adv1_equiv f
  have hmm := mm1_le_advPartial f
  have hspec_adv : spectralSens f ≤ AdvPartial (totalPartial f) := by
    rw [hMM1]; exact hmm
  have hLift := abdk21_theorem13_ver4_rel (partialToRel (totalPartial f))
    (hasRandCCCost_to_partialRel (totalPartial f) (by norm_num)
      (let ⟨P, hc, he⟩ := hf; ⟨P, hc, fun x y _ => he x y⟩))
  exact ⟨hAdv1, hMM1, hspec_adv, advPartial_le_cadvPartial (totalPartial f), hLift⟩

end CoreSynthesis

/-! ## Section 2: `InBPPcc` & `Type 0` Clocked `BinaryMachine` Bridge -/

section BPPccAndBinaryMachine

-- Finset `toList.map` sum identity matching `Finset.sum` without importing Mathlib directly.
private theorem atlas_toList_map_sum {β : Type} (t : Finset β) (f : β → ℝ) :
    (t.toList.map f).sum = ∑ i ∈ t, f i := by
  have h1 : ∑ i ∈ t, f i = (t.val.map f).sum := rfl
  have h2 : (t.toList.map f).sum = (Multiset.ofList (t.toList.map f)).sum := by simp
  rw [h1, h2]
  congr 1
  rw [← Multiset.map_coe, Finset.coe_toList]

/-- Convert any finite-coin `CommunicationComplexityClassesCore.PubRandProtocol X Y Bool`
witnessing `HasBPPCost F c` into `RandomizedQueryAndCommCore.HasRandCCCost F (1 / 3) c`. -/
noncomputable def pubRandToRandComm {X Y : Type} (π : PubRandProtocol X Y Bool) :
    RandCommProtocol X Y Bool where
  entries := (Finset.univ : Finset (Fin π.R)).toList.map fun r => ((π.R : ℝ)⁻¹, π.prot r)
  nonneg := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg π.R)
  sum_one := by
    rw [List.map_map]
    change ((Finset.univ : Finset (Fin π.R)).toList.map fun _ => (π.R : ℝ)⁻¹).sum = 1
    rw [atlas_toList_map_sum]
    have hpos : (π.R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt π.hR)
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]

/-- **ABDK21 `HasBPPCost → HasRandCCCost` Bridge (`hasBPPCost_to_randCC`):**
Every public-coin bounded-error protocol `HasBPPCost F c` realizes `HasRandCCCost F (1 / 3) c`. -/
theorem hasBPPCost_to_randCC {X Y : Type} (F : X → Y → Bool) (c : Nat)
    (h : HasBPPCost F c) : HasRandCCCost F (1 / 3) c := by
  classical
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨pubRandToRandComm π, ?_, fun x y => ?_⟩
  · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
    exact (π.cost_le r).trans hcost
  · dsimp only [RandCommProtocol.fnErrProb, pubRandToRandComm,
      PNP.RandomizedQueryAndCommCore.FinDist.expect]
    rw [List.map_map]
    dsimp only [Function.comp_def]
    rw [atlas_toList_map_sum, ← Finset.mul_sum]
    have hR_pos : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr π.hR
    have herr_r : 3 * (countFin (fun r => (π.prot r).eval x y != F x y) : ℝ) ≤ (π.R : ℝ) := by
      exact_mod_cast herr x y
    refine le_trans (mul_le_mul_of_nonneg_left
        (c := (countFin (fun r => (π.prot r).eval x y != F x y) : ℝ))
        ?_ (inv_nonneg.mpr hR_pos.le)) ?_
    · dsimp only [countFin]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h1 h2
      · exfalso; simp_all
      · norm_num
      · norm_num
      · exfalso; simp_all
    · calc (π.R : ℝ)⁻¹ * (countFin (fun r => (π.prot r).eval x y != F x y) : ℝ)
          ≤ (π.R : ℝ)⁻¹ * ((π.R : ℝ) / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR_pos.le)
            linarith
        _ = 1 / 3 := by
            have hne0 : (π.R : ℝ) ≠ 0 := ne_of_gt hR_pos
            field_simp

-- Remap Alice and Bob input types inside a deterministic protocol without changing cost.
private def detMapInputs {X₁ Y₁ X₂ Y₂ α : Type} (eX : X₁ → X₂) (eY : Y₁ → Y₂) :
    PNP.DeterministicQueryLiftingCore.DetCommProtocol X₂ Y₂ α →
      PNP.DeterministicQueryLiftingCore.DetCommProtocol X₁ Y₁ α
  | .leaf out => .leaf out
  | .alice g l r => .alice (fun x => g (eX x)) (detMapInputs eX eY l) (detMapInputs eX eY r)
  | .bob h l r => .bob (fun y => h (eY y)) (detMapInputs eX eY l) (detMapInputs eX eY r)

private theorem detMapInputs_eval {X₁ Y₁ X₂ Y₂ α : Type} (eX : X₁ → X₂) (eY : Y₁ → Y₂)
    (π : PNP.DeterministicQueryLiftingCore.DetCommProtocol X₂ Y₂ α) (x : X₁) (y : Y₁) :
    (detMapInputs eX eY π).eval x y = π.eval (eX x) (eY y) := by
  induction π with
  | leaf => rfl
  | alice _ l r ihl ihr =>
      simp [detMapInputs, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval, ihl, ihr]
  | bob _ l r ihl ihr =>
      simp [detMapInputs, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval, ihl, ihr]

private theorem detMapInputs_ccCost {X₁ Y₁ X₂ Y₂ α : Type} (eX : X₁ → X₂) (eY : Y₁ → Y₂)
    (π : PNP.DeterministicQueryLiftingCore.DetCommProtocol X₂ Y₂ α) :
    (detMapInputs eX eY π).ccCost = π.ccCost := by
  induction π with
  | leaf => rfl
  | alice _ l r ihl ihr =>
      simp [detMapInputs, PNP.DeterministicQueryLiftingCore.DetCommProtocol.ccCost, ihl, ihr]
  | bob _ l r ihl ihr =>
      simp [detMapInputs, PNP.DeterministicQueryLiftingCore.DetCommProtocol.ccCost, ihl, ihr]

/-- **`InBPPcc` Lifted `CAdv` & `cfbs` Lower Bound (`inBPPcc_lifted_cadv_lb`):**
For any `CommFamily` `Fam` computing total completions of a sequence of partial Boolean functions
`f n` composed with `ver4^n` inside `InBPPcc Fam`, `cfbsPartial (f n)` and `CAdvPartial (f n)`
are bounded by `147456 * cost n` and `73728 * cost n`, where `cost` is `PolylogCost Fam.inputBits`. -/
theorem inBPPcc_lifted_cadv_lb (Fam : CommFamily) (hBPP : InBPPcc Fam)
    (nVars : Nat → Nat) (f : ∀ n : Nat, PartialBoolFn (nVars n))
    (hX : ∀ n, Fam.X n = (Fin (nVars n) → Fin 4))
    (hY : ∀ n, Fam.Y n = (Fin (nVars n) → Fin 4))
    (hMatch : ∀ n x y, (f n).Dom (fun i => ver4 (x i) (y i)) →
      Fam.fn n (cast (hX n).symm x) (cast (hY n).symm y) =
        (f n).val (fun i => ver4 (x i) (y i))) :
    ∃ cost : Nat → Nat, PNP.CommunicationComplexityClassesCore.PolylogCost Fam.inputBits cost ∧
      ∀ n : Nat,
        CAdvPartial (f n) ≤ 73728 * (cost n : ℝ) ∧
        cfbsPartial (f n) ≤ 147456 * (cost n : ℝ) := by
  classical
  obtain ⟨cost, hpoly, hhas⟩ := hBPP
  refine ⟨cost, hpoly, fun n => ?_⟩
  have hrcc := hasBPPCost_to_randCC (Fam.fn n) (cost n) (hhas n)
  obtain ⟨P0, hP0_cost, hP0_err⟩ := hrcc
  let eX : (Fin (nVars n) → Fin 4) → Fam.X n := fun x => cast (hX n).symm x
  let eY : (Fin (nVars n) → Fin 4) → Fam.Y n := fun y => cast (hY n).symm y
  have hdom : ∃ P : RandCommProtocol (Fin (nVars n) → Fin 4) (Fin (nVars n) → Fin 4) Bool,
      P.cost ≤ cost n ∧ ∀ x y, (f n).Dom (fun i => ver4 (x i) (y i)) →
        P.fnErrProb (fun x y => (f n).val (fun i => ver4 (x i) (y i))) x y ≤ 1 / 3 := by
    let liftDet (π : PNP.DeterministicQueryLiftingCore.DetCommProtocol (Fam.X n) (Fam.Y n) Bool) :
        PNP.DeterministicQueryLiftingCore.DetCommProtocol (Fin (nVars n) → Fin 4)
          (Fin (nVars n) → Fin 4) Bool :=
      detMapInputs eX eY π
    refine ⟨{
        entries := P0.entries.map fun e => (e.1, liftDet e.2)
        nonneg := fun e he => by
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
          exact P0.nonneg e0 he0
        sum_one := by
          rw [List.map_map]
          change (P0.entries.map Prod.fst).sum = 1
          exact P0.sum_one }, ?_, fun x y hxy => ?_⟩
    · refine RandCommProtocol.cost_le_of_all _ _ fun e he => ?_
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have hle : (detMapInputs eX eY e0.2).ccCost ≤ e0.2.ccCost :=
        (detMapInputs_ccCost eX eY e0.2).le
      exact hle.trans ((P0.ccCost_le_cost e0 he0).trans hP0_cost)
    · have herr0 := hP0_err (eX x) (eY y)
      have hfn := hMatch n x y hxy
      dsimp only [RandCommProtocol.fnErrProb, PNP.RandomizedQueryAndCommCore.FinDist.expect]
        at herr0 ⊢
      rw [List.map_map]
      refine le_trans (le_of_eq ?_) herr0
      congr 1
      refine List.map_congr_left fun e _ => ?_
      dsimp only [Function.comp_def, liftDet]
      rw [detMapInputs_eval eX eY e.2 x y, hfn]
  have hThm : CAdvPartial (f n) ≤ 73728 * (cost n : ℝ) :=
    abdk21_theorem13_ver4_rel (partialToRel (f n))
      (hasRandCCCost_to_partialRel (f n) (by norm_num) hdom)
  exact ⟨hThm, le_trans (abdk21_lemma26 (f n)) (by linarith)⟩

/-- **ABDK21 `Type 0` Clocked `BinaryMachine` & Polynomial-Time Reduction Bridge
(`abdk21_binary_machine_poly_bridge`):**
Connects pure `Word → Word` polynomial-time computation (`CorePolyTimeFn`) with physical
`Type 0` clocked `BinaryMachine.Program` transducers (`BMPolyTimeFn`, `InBMFP`, `InFP`). -/
theorem abdk21_binary_machine_poly_bridge :
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    (∀ S : SearchProblem, InBMFP S → InFP S) ∧
    (∀ (p : BinaryMachine.Program) (x : Word) (T : Nat),
      ∃ out : Option Bool, out = BinaryMachine.evaluate p x T) := by
  exact ⟨corePolyTimeFn_iff_bmPolyTimeFn, fun _ h => inBMFP_implies_inFP h,
    fun p x T => ⟨BinaryMachine.evaluate p x T, rfl⟩⟩

end BPPccAndBinaryMachine

/-! ## Section 3: Four Classical Complexity Barriers & Peano-Isolated Grand Capstone -/

section BarriersAndCapstone

/-- **Peano-Free ABDK21 Atlas (`abdk21_peano_free_atlas`):**
Unconditionally unifies (with **zero** `Peano` consistency assumptions and **zero**
Mathlib imports):
1. ABDK21 classical constant-gadget (`ver4`) lifting (`Theorem 1 / Theorem 13`) for relations
   and partial Boolean functions;
2. `G_k = parityVer k` universal gadget isomorphism (`Lemma 12`);
3. Farkas duality (`fbsAt = fcAt`), `CAdvPartial ↔ cfbsPartial` (`Lemmas 26–27`),
   `[ABDK21-E3]` multilinear extension & counterexample witness, `Lemma 28`, `Theorem 29`,
   `Theorem 30` (`AdvPartial ≤ CAdvPartial ≤ 2 * (AdvPartial)^2`), and `mm1 ≤ AdvPartial`;
4. `HasBPPCost → HasRandCCCost` and `CorePolyTimeFn ↔ BMPolyTimeFn` (`Type 0` `BinaryMachine`);
5. Three non-Peano complexity-theoretic barriers: Baker–Gill–Solovay / Aaronson–Wigderson
   (`algebrization_prevents_p_eq_np_and_p_neq_np`, `three_barriers_p_vs_np_synthesis`),
   Razborov–Rudich (`razborov_rudich_natural_proofs_barrier`), and bounded-arithmetic `VTC⁰`/`VNC¹`
   unprovability (`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`,
   `vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`). -/
theorem abdk21_peano_free_atlas :
    -- (1) ABDK21 Theorem 1 & Theorem 13 (ver4 lifting + amplification + BPPcc bridge):
    ((∀ {n C : Nat} {O : Type} (R : Assignment n → O → Prop),
        HasRandRelCCCost (liftedRel R ver4) (1 / 3) C → CAdvRel R ≤ 73728 * (C : ℝ)) ∧
     (∀ {n C : Nat} (f : PartialBoolFn n),
        HasRandRelCCCost (liftedPartial f ver4) (1 / 3) C →
        CAdvPartial f ≤ 4792320 * (C : ℝ) ∧ CAdvPartial f ≤ 73728 * (C : ℝ)) ∧
     (∀ {X Y : Type} (F : X → Y → Bool) (c : Nat), HasBPPCost F c → HasRandCCCost F (1 / 3) c)) ∧
    -- (2) G_k universality (Lemma 12) + ver4 RSR / AND / OR / Lemma 11:
    ((∀ k (_hk : 1 ≤ k) {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → Bool),
        let m := max 1 (Fintype.card X)
        ∃ (eA : X → Fin m → Fin 4) (eB : Y → Fin m → Fin 4),
          ∀ x y, parityVer m (eA x) (eB y) = F x y) ∧
     (∀ a b, ver4 (PNP.ABDK21VersatileGadgetCore.andEmbed4 a)
       (PNP.ABDK21VersatileGadgetCore.andEmbed4 b) = (a && b)) ∧
     (∀ a b, ver4 (PNP.ABDK21VersatileGadgetCore.orEmbed4 a)
       (PNP.ABDK21VersatileGadgetCore.orEmbed4 b) = (a || b))) ∧
    -- (3) Farkas duality, cfbs ↔ CAdv, [ABDK21-E3], Lemma 28, Theorems 29–30, MM1 ≤ Adv:
    ((∀ {n : Nat} (f : PartialBoolFn n) (x : Assignment n), fbsAt f x = fcAt f x) ∧
     (∀ {n : Nat} (f : PartialBoolFn n),
        AdvPartial f ≤ CAdvPartial f ∧ CAdvPartial f ≤ cfbsPartial f ∧
        cfbsPartial f ≤ 2 * CAdvPartial f ∧ CAdvPartial f ≤ 2 * (AdvPartial f) ^ 2) ∧
     (∀ {n d : Nat} (f : PartialBoolFn n) {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
        ApproxDegLePartial f ε d →
        (2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsPartial f) ≤ (d : ℝ) ∧
        (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤ (d : ℝ) ∧
        (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * CAdvPartial f) ≤ (d : ℝ)) ∧
     (∀ {n : Nat} (f : Assignment n → Bool), mm1 f ≤ AdvPartial (totalPartial f)) ∧
     (∃ x₀ : ℝ, (∀ b : Bool, badPoly (PNP.BBCMWQuantumQueryPolyCore.bitVal ℝ b) = 0) ∧
        0 ≤ x₀ ∧ x₀ ≤ 1 ∧ 1 < badPoly x₀)) ∧
    -- (4) Type 0 clocked BinaryMachine equivalence & [ABDK21-E1] gap:
    ((∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
     ¬ ((1 : ℝ) / 2 < 1 - 2 / 3) ∧
     (Real.exp (-8 : ℝ) ≤ 1 / 16)) ∧
    -- (5) Classical complexity barriers (Algebrization, Natural Proofs, & Three Barriers):
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     ((∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) := by
  refine ⟨⟨fun R h => abdk21_theorem13_ver4_rel R h,
      fun f h => abdk21_theorem13_ver4_partial_via_amp f h,
      fun F c h => hasBPPCost_to_randCC F c h⟩,
    ⟨fun k hk {X Y} _ _ F => (abdk21_lemma12_universal_family k hk).2 F,
      ver4_andEmbed, ver4_orEmbed⟩,
    ⟨fun f x => fbsAt_eq_fcAt f x,
      fun f => ⟨(abdk21_theorem30 f).1, abdk21_lemma27 f, abdk21_lemma26 f,
        (abdk21_theorem30 f).2⟩,
      fun {n d} f {ε} hε0 hε hap =>
        ⟨abdk21_lemma28 f hε0 hε hap, (abdk21_theorem29 f hε0 hε hap).1,
          (abdk21_theorem29 f hε0 hε hap).2⟩,
      fun f => mm1_le_advPartial f,
      ⟨1 / 2, abdk21_e3_non_multilinear_counterexample.1,
        abdk21_e3_non_multilinear_counterexample.2.1.1,
        abdk21_e3_non_multilinear_counterexample.2.1.2,
        abdk21_e3_non_multilinear_counterexample.2.2⟩⟩,
    ⟨corePolyTimeFn_iff_bmPolyTimeFn,
      abdk21_e1_raw_third_fails_naive_threshold,
      PNP.ABDK21ConstantGadgetLiftingCore.real_exp_neg_eight_le_one_sixteenth⟩,
    ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
      algebrization_prevents_p_eq_np_and_p_neq_np.1,
      v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-- **ABDK21 Four-Barrier Unprovability Bridge (`abdk21_bounded_arith_barrier_bridge`):**
Packages Pich's unconditional `V⁰` / `VTC⁰` / `VNC¹` witnessing contrast alongside
Aaronson–Wigderson algebrization degree walls and `VNC¹` refutation-resistance unprovability. -/
theorem abdk21_bounded_arith_barrier_bridge :
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PolyTower p n),
      ((∀ b, P.eval (boolVec p b) = boolToZMod p (andBool b)) ∨
       (∀ b, P.eval (boolVec p b) = boolToZMod p (orBool b))) →
      n ≤ P.totalDeg) ∧
    (∀ {cVar xVar wVar : Nat} (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
        {nTerm sTerm : NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : Word → Bool) (fBit : SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
          ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
            (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
            (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
            (∀ n, 1 ≤ s n) →
            (∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
            NC1RefutationResistant f s →
            IsEmpty (SecondOrderKPTProof .vnc1
              [(cVar, circuitEncLenTerm nTerm sTerm)]
              [circuitWellFormedForm cVar nTerm sTerm
                (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
              [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) := by
  refine ⟨⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
      v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
    fun {cVar xVar wVar} hcx hcw hxw {nTerm sTerm} hcn hcs hxn hxs hwn hws f fBit
        hfc hfw ρ s hP hn hs hpos hf hRes =>
      vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
        hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hpos hf hRes⟩

/-- **ABDK21 Peano-Scoped Grand Capstone (`abdk21_grand_capstone`):**
Isolates the single first-order Peano consistency hypothesis
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` cleanly onto the grand four-barrier
escape-route synthesis while bundling `abdk21_peano_free_atlas` and `three_barriers_p_vs_np_synthesis`. -/
theorem abdk21_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n C : Nat} {O : Type} (R : Assignment n → O → Prop),
      HasRandRelCCCost (liftedRel R ver4) (1 / 3) C → CAdvRel R ≤ 73728 * (C : ℝ)) ∧
    (∀ {n : Nat} (f : PartialBoolFn n),
      AdvPartial f ≤ CAdvPartial f ∧ CAdvPartial f ≤ cfbsPartial f ∧
      cfbsPartial f ≤ 2 * CAdvPartial f ∧ CAdvPartial f ≤ 2 * (AdvPartial f) ^ 2) ∧
    (∀ {n d : Nat} (f : PartialBoolFn n) {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
      ApproxDegLePartial f ε d →
      (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤ (d : ℝ)) ∧
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    ((∀ {p : BinaryMachine.Program} {x : Word} {m T : Nat},
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length)) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) := by
  have hAtlas := abdk21_peano_free_atlas
  have hGrand := four_barrier_and_escape_route_synthesis
  refine ⟨hAtlas.1.1, hAtlas.2.2.1.2.1,
    fun {n d} f {ε} hε0 hε hap => (hAtlas.2.2.1.2.2.1 f hε0 hε hap).2.1,
    hAtlas.2.2.2.1.1, fun {p x m T} => hGrand.2.2.1.1 p x m T, hGrand.1.2⟩

end BarriersAndCapstone

end PNP.ABDK21AdvLiftingAtlas
