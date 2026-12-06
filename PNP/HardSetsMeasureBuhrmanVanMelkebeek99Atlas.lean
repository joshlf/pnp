/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvM99HardSetsMeasureZeroCore
import PNP.BvM99SharpnessAndWitnessTheorem
import PNP.NaturalProofsBarrier
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Buhrman–van Melkebeek (1999): Hard Sets Are Hard to Find — Unified Atlas

This module synthesizes our formalization of Harry Buhrman and Dieter van Melkebeek,
*"Hard Sets Are Hard to Find"*, *Journal of Computer and System Sciences* **59**(2):327–345, 1999
(`doi:10.1006/jcss.1999.1650`), together with five live bridges into the repository's complexity
theory and barrier infrastructure:

1. **Bridge 1 (`PNP.NaturalProofsBarrier`):** Connects Buhrman–van Melkebeek's `p₂`-measure-zero
   density of sublinear-`tt` hard sets for `EXP` (and for `NP` under `μ_p(NP) ≠ 0`) with the
   Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`) and
   anti-largeness (`firstHardTable_useful_yet_anti_large`).
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):** Connects `EXP` sublinear-`tt` hard-set rarity and
   conditional `NP` quantitative incompleteness (`μ_{p₂}(NP) ≠ 0`) with the constructive
   non-uniform circuit lower bound (`diagonalHardLang_not_inPPoly`, `diagonalHardLang_not_inP`)
   and the witness-circuit Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **Bridge 3 (`PNP.FiniteAutomata`):** Proves via an explicit clocked oracle-free program
   `memWordsProg` that every finite-word regular language `PNP.FiniteAutomata.decideWord words`
   belongs to `InP`, so every nontrivial language `H` is `≤_m^p`-hard for all finite-word regular
   languages (measure `1`), contrasting directly with `EXP` whose `≤_m^p`-hard and
   `≤_{n^α-tt}^p`-hard sets have `p₂`-measure `0`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Places the `P`-hardness measure-`1` vs. `E`/`EXP`
   sublinear-`tt` measure-`0` phase transition alongside the Chandra–Kozen–Stockmeyer alternating
   hierarchy simulations `AP = PSPACE` (`aptime_pspace_simulations`) and `APSPACE = EXPTIME`
   (`apspace_exptime_simulations`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Connects the full Buhrman–van Melkebeek measure
   theory to the repository's choice-free constructive separations and four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`), isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
   capstone atlas theorem `hard_sets_measure_buhrman_van_melkebeek_99_atlas`.

## Scope and Hypothesis Accounting

- All theorems in Sections 1–5 (`bridge_natural_proofs_vs_hard_set_measure_zero`,
  `bridge_constructive_karp_lipton_bvm99`, `finite_regular_language_inP`,
  `bridge_finite_automata_p_hardness_vs_exp_measure_zero`,
  `bridge_cks_aptime_pspace_exptime_bvm99`, and `hard_sets_measure_bvm99_unconditional_core`)
  are completely unconditional on arithmetic consistency.
- `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` appears only on
  `bridge_grand_barrier_bvm99` and `hard_sets_measure_buhrman_van_melkebeek_99_atlas`.
-/

set_option autoImplicit false

namespace PNP.HardSetsMeasureBuhrmanVanMelkebeek99Atlas

open PNP.BvM99MeasureAndQueryHardnessCore
open PNP.BvM99ClassMeasureAndBucketCore
open PNP.BvM99BucketCompilerCore
open PNP.BvM99HardSetsMeasureZeroCore
open PNP.BvM99SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — Natural Proofs Barrier & Anti-Large Hard Sets -/

/-- **Bridge 1 (`bridge_natural_proofs_vs_hard_set_measure_zero`):**
Unites Buhrman–van Melkebeek's `p₂`-measure-zero hardness theorems (`EXP` unconditionally and
`NP` under `μ_p(NP) ≠ 0`) with Razborov–Rudich's natural proofs barrier and the anti-large
first-hard-table property (`PNP.NaturalProofsBarrier`): both hard sets for `EXP` under
`≤_{n^α-tt}^p` reductions and canonical useful circuit properties occupy negligible density. -/
theorem bridge_natural_proofs_vs_hard_set_measure_zero :
    (∀ (α : ℚ), 0 ≤ α → α < 1 →
      HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α)) ∧
      HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) ∧
      ¬ HasP2MeasureZero {L : Lang | InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)}) ∧
    (∀ (α : ℚ), 0 ≤ α → α < 1 → ¬ HasPMeasureZero InNP →
      HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧
      HasP2MeasureZero (CompleteSetsOf InNP (SublinearTTRed α))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom)) := by
  refine ⟨fun α h0 h1 => ?_, fun α h0 h1 hnp => ?_,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun S hS => PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS⟩
  · have h := bvm99_exp_sublinear_tt_hard_measure_zero h0 h1
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.2.1⟩
  · have h := bvm99_np_measure_nonzero_implies_np_hard_measure_zero h0 h1 hnp
    exact ⟨h.1, h.2.1⟩

/-! ## Section 2: Bridge 2 — Constructive Karp–Lipton & Non-Uniform Lower Bounds -/

/-- **Bridge 2 (`bridge_constructive_karp_lipton_bvm99`):**
Unites Buhrman–van Melkebeek's unconditional `EXP` hard-set measure-zero theorem and conditional
`NP` quantitative incompleteness (`μ_{p₂}(NP) ≠ 0`) with `PNP.ConstructiveKarpLipton`'s
constructive non-uniform lower bound (`diagonalHardLang ∉ P/poly`, `diagonalHardLang ∉ P`) and
witness-circuit Karp–Lipton collapse (`SAT ∈ P/poly ⇒ Π₂ ⇔ Σ₂`). -/
theorem bridge_constructive_karp_lipton_bvm99 :
    (∀ (α : ℚ), 0 ≤ α → α < 1 →
      HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) ∧
      ∃ L : Lang, InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)) ∧
    (∀ (α : ℚ), 0 ≤ α → α < 1 → ¬ HasP2MeasureZero InNP →
      ¬ HasPMeasureZero InNP ∧
      HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧
      ¬ HasP2MeasureZero {L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)} ∧
      ∃ L : Lang, InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : List Bool) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) := by
  refine ⟨fun α h0 h1 => ?_, fun α h0 h1 hnp2 => ?_,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩
  · have h := bvm99_exp_sublinear_tt_hard_measure_zero h0 h1
    exact ⟨h.2.2.1, h.2.2.2.2.2.2.2⟩
  · have h := bvm99_np_p2_measure_nonzero_quantitative_incompleteness h0 h1 hnp2
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## Section 3: Bridge 3 — Finite Automata in `P` vs. Measure-Zero `EXP` Hardness -/

/-- Closed oracle-free `WordProg` deciding membership of `.var 0` in an explicit finite list of
Boolean words `words` by sequential `.wordEq` comparisons against `constWordProg`. -/
def memWordsProg : List Word → WordProg
  | [] => .constBool false
  | w :: ws => .ite (.binop .wordEq (.var 0) (constWordProg w)) (.constBool true) (memWordsProg ws)

/-- Linear-in-`|x|` multiplicative fuel constant for `memWordsProg words`. -/
def memWordsProgCost : List Word → ℕ
  | [] => 4
  | w :: ws => w.length ^ 2 + 6 * w.length + 12 + memWordsProgCost ws

/-- `memWordsProg words` is oracle-free and decides `PNP.FiniteAutomata.decideWord words x` in
linear time `memWordsProgCost words * (x.length + 1)`. -/
theorem memWordsProg_spec (words : List Word) (x : Word) :
    (memWordsProg words).IsOracleFree ∧
    RunsIn (fun _ => false) (memWordsProg words) [.word x]
      (.bool (PNP.FiniteAutomata.decideWord words x)) (memWordsProgCost words * (x.length + 1)) := by
  induction words with
  | nil =>
    refine ⟨trivial, ?_⟩
    have hdec : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
      cases h : PNP.FiniteAutomata.decideWord ([] : List Word) x with
      | false => rfl
      | true => exact absurd ((PNP.FiniteAutomata.decideWord_iff [] x).mp h) (by simp)
    rw [hdec]
    exact runsIn_mono (by simp [memWordsProgCost]; omega) (runsIn_constBool _ [.word x] false)
  | cons w ws ih =>
    have hcw := constWordProg_spec w [.word x]
    refine ⟨⟨⟨trivial, hcw.1⟩, trivial, ih.1⟩, ?_⟩
    have hv0 : RunsIn (fun _ => false) (.var 0) [.word x] (.word x) (valSize (.word x) + 1) := runsIn_var_eq rfl
    have heq := runsIn_binop (op := .wordEq) hv0 hcw.2
    simp only [evalBinOp] at heq
    have hite := runsIn_ite heq (fun _ => runsIn_constBool _ [.word x] true) (fun _ => ih.2)
    have hval : (if decide (x = w) = true then Val.bool true
        else Val.bool (PNP.FiniteAutomata.decideWord ws x)) =
        .bool (PNP.FiniteAutomata.decideWord (w :: ws) x) := by
      by_cases hxw : x = w
      · have hd : PNP.FiniteAutomata.decideWord (w :: ws) x = true :=
          (PNP.FiniteAutomata.decideWord_iff (w :: ws) x).mpr (by simp [hxw])
        rw [hd, hxw]; simp
      · have hd : PNP.FiniteAutomata.decideWord (w :: ws) x = PNP.FiniteAutomata.decideWord ws x := by
          cases h1 : PNP.FiniteAutomata.decideWord (w :: ws) x with
          | true =>
            have hmem := (PNP.FiniteAutomata.decideWord_iff (w :: ws) x).mp h1
            have hws : x ∈ ws := by simpa [hxw] using hmem
            exact ((PNP.FiniteAutomata.decideWord_iff ws x).mpr hws).symm
          | false =>
            cases h2 : PNP.FiniteAutomata.decideWord ws x with
            | false => rfl
            | true =>
              have hws := (PNP.FiniteAutomata.decideWord_iff ws x).mp h2
              have hmem : x ∈ w :: ws := List.mem_cons_of_mem w hws
              exact absurd ((PNP.FiniteAutomata.decideWord_iff (w :: ws) x).mpr hmem) (by simp [h1])
        simp [hxw, hd]
    rw [hval] at hite
    refine runsIn_mono ?_ hite
    have hvs_x : valSize (.word x) = x.length + 1 := by simp [valSize]
    have hvs_b : valSize (.bool (decide (x = w))) = 1 := by simp [valSize]
    have h1x : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hcw_le : w.length ^ 2 + 6 * w.length + 12 ≤ (w.length ^ 2 + 6 * w.length + 12) * (x.length + 1) :=
      Nat.le_mul_of_pos_right _ h1x
    have hcost_ge : 4 ≤ memWordsProgCost ws := by
      cases ws with
      | nil => simp [memWordsProgCost]
      | cons _ _ => simp [memWordsProgCost]; omega
    have hws_ge : 4 * (x.length + 1) ≤ memWordsProgCost ws * (x.length + 1) :=
      Nat.mul_le_mul_right _ hcost_ge
    have hmax : max 2 (memWordsProgCost ws * (x.length + 1)) = memWordsProgCost ws * (x.length + 1) :=
      Nat.max_eq_right (by omega)
    have hdist : memWordsProgCost (w :: ws) * (x.length + 1) =
        (w.length ^ 2 + 6 * w.length + 12) * (x.length + 1) + memWordsProgCost ws * (x.length + 1) := by
      simp [memWordsProgCost, Nat.add_mul]
    rw [hvs_x, hvs_b, hmax, hdist]
    have h12 : 12 * (x.length + 1) ≤ (w.length ^ 2 + 6 * w.length + 12) * (x.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsq : w.length ^ 2 + 6 * w.length + 4 + (x.length + 1) + 4 ≤
        (w.length ^ 2 + 6 * w.length + 12) * (x.length + 1) := by
      have hsub : (w.length ^ 2 + 6 * w.length + 12) * (x.length + 1) =
          (w.length ^ 2 + 6 * w.length) * (x.length + 1) + 12 * (x.length + 1) := by ring
      have hge1 : w.length ^ 2 + 6 * w.length ≤ (w.length ^ 2 + 6 * w.length) * (x.length + 1) :=
        Nat.le_mul_of_pos_right _ h1x
      omega
    omega

/-- Semantic containment: every compiled finite-word DFA decider `PNP.FiniteAutomata.decideWord`
belongs to `InP` (via the linear-time oracle-free program `memWordsProg`). -/
theorem finite_regular_language_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨⟨memWordsProg words, (memWordsProg_spec words []).1, memWordsProgCost words, 1⟩, fun x => ?_⟩
  simpa only [pow_one] using (memWordsProg_spec words x).2

/-- **Bridge 3 (`bridge_finite_automata_p_hardness_vs_exp_measure_zero`):**
Places finite-word regular languages (`PNP.FiniteAutomata`) inside `InP`, showing that every
nontrivial oracle `H` is `≤_m^p`-hard for all compiled finite-word DFAs (so `P`-hardness has
`p`-measure `1`), in sharp quantitative contrast with `EXP` whose `≤_m^p`-hard and
`≤_{n^α-tt}^p`-hard sets have `p₂`-measure `0`. -/
theorem bridge_finite_automata_p_hardness_vs_exp_measure_zero :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) ∧
    (∀ H : Lang, (∃ y₀ y₁ : Word, H y₀ = false ∧ H y₁ = true) →
      ∀ words : List Word, PolyManyOneRed (PNP.FiniteAutomata.decideWord words) H) ∧
    HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InP PolyManyOneRed}) ∧
    ¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed) ∧
    HasP2MeasureZero (HardSetsOf InEXP PolyManyOneRed) := by
  refine ⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words, finite_regular_language_inP words⟩,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p,
    fun H hnt words => bvm99_p_hard_measure_one.1 H hnt (PNP.FiniteAutomata.decideWord words)
      (finite_regular_language_inP words),
    bvm99_p_hard_measure_one.2.1,
    bvm99_p_hard_measure_one.2.2.2,
    (bvm99_exp_sublinear_tt_hard_measure_zero (le_refl (0 : ℚ)) (by norm_num)).2.2.2.2.1.2⟩

/-! ## Section 4: Bridge 4 — Chandra–Kozen–Stockmeyer Hierarchy (`AP = PSPACE`, `APSPACE = EXPTIME`) -/

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore in
/-- **Bridge 4 (`bridge_cks_aptime_pspace_exptime_bvm99`):**
Connects the Chandra–Kozen–Stockmeyer alternating-time and alternating-space simulations
(`PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`, `apspace_exptime_simulations`) with
Buhrman–van Melkebeek's `p₂`-measure-zero hardness theorems for `E` and `EXP` (under `≤_{n^α-tt}^p`
and `≤_{O(\log n)-tt}^p`) and the `p`-measure-`1` contrast for `P`-hard sets. -/
theorem bridge_cks_aptime_pspace_exptime_bvm99 :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ),
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ labels (M.toATM x)
            (cfgSet x.length (S x.length))
            (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
            Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
          fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
            (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
              (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1)) ∧
    (∀ (α : ℚ), 0 ≤ α → α < 1 →
      HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α)) ∧
      HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α))) ∧
    (∀ c : ℕ, HasP2MeasureZero (HardSetsOf InE (LogTTRed c)) ∧
      HasP2MeasureZero (HardSetsOf InEXP (LogTTRed c))) ∧
    ¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed) := by
  refine ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.1,
    fun α h0 h1 => let h := bvm99_exp_sublinear_tt_hard_measure_zero h0 h1; ⟨h.1, h.2.2.1⟩,
    fun c => let h := bvm99_exp_log_tt_hard_measure_zero c; ⟨h.1, h.2.2.1⟩,
    bvm99_p_hard_measure_one.2.2.2⟩

/-! ## Section 5: Unconditional Peano-Free Core Synthesis -/

/-- **Unconditional Peano-Free Core (`hard_sets_measure_bvm99_unconditional_core`):**
Packages both Buhrman–van Melkebeek (1999) flagship theorems (`EXP` unconditional and `NP`
conditional on `μ_p(NP) ≠ 0` / `μ_{p₂}(NP) ≠ 0`), all three sharpness contrasts, all four
executable `decide` witnesses, and the Peano-free Bridges 1–4 without any arithmetic consistency
hypothesis. -/
theorem hard_sets_measure_bvm99_unconditional_core :
    -- (1) Flagship Theorem 1 (`E` and `EXP` sublinear-`tt` and `O(\log n)`-`tt` hard sets):
    ((∀ (α : ℚ), 0 ≤ α → α < 1 →
        HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α)) ∧
        HasP2MeasureZero (CompleteSetsOf InE (SublinearTTRed α)) ∧
        HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) ∧
        HasP2MeasureZero (CompleteSetsOf InEXP (SublinearTTRed α)) ∧
        ¬ HasP2MeasureZero {L : Lang | InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)}) ∧
      (∀ c : ℕ, HasP2MeasureZero (HardSetsOf InE (LogTTRed c)) ∧
        HasP2MeasureZero (HardSetsOf InEXP (LogTTRed c)))) ∧
    -- (2) Flagship Theorem 2 (conditional `NP` hard-set measure zero and quantitative incompleteness):
    ((∀ (α : ℚ), 0 ≤ α → α < 1 → ¬ HasPMeasureZero InNP →
        HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧
        HasP2MeasureZero (CompleteSetsOf InNP (SublinearTTRed α)) ∧
        HasP2MeasureZero (HardSetsOf InNP PolyManyOneRed) ∧
        (∀ k : ℕ, HasP2MeasureZero (HardSetsOf InNP (BoundedTTRed k))) ∧
        InNP ≠ InP) ∧
      (∀ c : ℕ, ¬ HasPMeasureZero InNP → HasP2MeasureZero (HardSetsOf InNP (LogTTRed c))) ∧
      (∀ (α : ℚ), 0 ≤ α → α < 1 → ¬ HasP2MeasureZero InNP →
        ¬ HasP2MeasureZero {L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)} ∧
        ∃ L : Lang, InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α))) ∧
    -- (3) Three Sharpness Contrasts (linear queries, `P`-hard measure `1`, `P = NP` collapse):
    ((∀ (k m : ℕ) (bucket : List Word), bucket.length = k → bucket.Nodup → k < 2 ^ (m + 1) →
        ∃ (Q : Word → List Word) (E : Word → List Bool → Bool),
          (∀ x ∈ bucket, (Q x).length = k ∧ (shortQueries m (Q x)).length = k ∧
            (longQueries m (Q x)).length = 0) ∧
          ∀ aMask < 2 ^ k, inMajRange Q E m bucket k aMask = true) ∧
      (HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InP PolyManyOneRed}) ∧
        ¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed)) ∧
      ((∀ L : Lang, InNP L → InP L) →
        HasPMeasureZero InNP ∧ HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InNP PolyManyOneRed}))) ∧
    -- (4) Four Executable `decide` Witnesses:
    ((((wordsOfLen 3).map parityMart3).sum = 8 * parityMart3 []) ∧
      (∃ target : Fin 16, ∀ o : ℕ, twoQueryEvalFin8 o ≠ target.1) ∧
      ((List.range 16).all fun h =>
        match (List.range 4).find? (fun x => !maskBit h x),
              (List.range 4).find? (fun y => maskBit h y) with
        | some y₀, some y₁ =>
            (List.range 16).all fun g =>
              (List.range 4).all fun x =>
                maskBit g x == maskBit h (if maskBit g x then y₁ else y₀)
        | _, _ => true) = true ∧
      (2 ^ 2 < 2 ^ 4 ∧ 2 * 2 ^ 2 ≤ 2 ^ 4 ∧ 2 ^ 4 - 2 ^ 2 = 12)) ∧
    -- (5) Peano-Free Bridges 1–4 Summary:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ H : Lang, (∃ y₀ y₁ : Word, H y₀ = false ∧ H y₁ = true) →
        ∀ words : List Word, PolyManyOneRed (PNP.FiniteAutomata.decideWord words) H) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L)) := by
  refine ⟨⟨fun α h0 h1 => ?_, fun c => ?_⟩,
    ⟨fun α h0 h1 hnp => ?_, fun c hnp => (bvm99_np_log_tt_hard_measure_zero c hnp).1, fun α h0 h1 hnp2 => ?_⟩,
    ⟨bvm99_linear_queries_break_simple_pigeonhole.1,
      ⟨bvm99_p_hard_measure_one.2.1, bvm99_p_hard_measure_one.2.2.2⟩,
      fun hpeq => let h := bvm99_p_eq_np_makes_np_hard_measure_one hpeq; ⟨h.1, h.2.2.1⟩⟩,
    ⟨witness_martingale_conservation_len3_rat,
      witness_two_query_compression_fin8.2.2.2,
      witness_nontrivial_fin4_many_one_hard,
      ⟨witness_query_budget_counting_q2_m4.1, witness_query_budget_counting_q2_m4.2.1,
        witness_query_budget_counting_q2_m4.2.2.1⟩⟩,
    ⟨bridge_constructive_karp_lipton_bvm99.2.2.1,
      bridge_finite_automata_p_hardness_vs_exp_measure_zero.2.2.1,
      bridge_cks_aptime_pspace_exptime_bvm99.1⟩⟩
  · have h := bvm99_exp_sublinear_tt_hard_measure_zero h0 h1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · have h := bvm99_exp_log_tt_hard_measure_zero c
    exact ⟨h.1, h.2.2.1⟩
  · have h := bvm99_np_measure_nonzero_implies_np_hard_measure_zero h0 h1 hnp
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · have h := bvm99_np_p2_measure_nonzero_quantitative_incompleteness h0 h1 hnp2
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-! ## Section 6: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Capstone Atlas -/

/-- **Bridge 5 (`bridge_grand_barrier_bvm99`):**
Consistency-conditional bridge (strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) uniting Buhrman–van Melkebeek's
`EXP` sublinear-`tt` hard-set measure-zero theorem and conditional `NP` quantitative incompleteness
with the repository's choice-free constructive separations and four-barrier synthesis
(`PNP.GrandBarrierSynthesis`). -/
theorem bridge_grand_barrier_bvm99
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (α : ℚ), 0 ≤ α → α < 1 →
      HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) ∧
      (¬ HasP2MeasureZero InNP →
        HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧
        ¬ HasP2MeasureZero {L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)})) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  refine ⟨fun α h0 h1 => ?_,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
    ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩
  refine ⟨(bvm99_exp_sublinear_tt_hard_measure_zero h0 h1).2.2.1, fun hnp2 => ?_⟩
  have h := bvm99_np_p2_measure_nonzero_quantitative_incompleteness h0 h1 hnp2
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- **Unified Capstone Atlas (`hard_sets_measure_buhrman_van_melkebeek_99_atlas`):**
Complete synthesis of Harry Buhrman and Dieter van Melkebeek (1999), *"Hard Sets Are Hard to
Find"* (`doi:10.1006/jcss.1999.1650`): Flagship Theorem 1 (`E`/`EXP` sublinear-`tt` and
`O(\log n)`-`tt` hard sets have `p₂`-measure zero), Flagship Theorem 2 (`μ_p(NP) ≠ 0` and
`μ_{p₂}(NP) ≠ 0` hard-set measure zero and quantitative incompleteness), all three sharpness
contrasts, all four executable `decide` witnesses, and all five live bridges (`NaturalProofsBarrier`,
`ConstructiveKarpLipton`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis`),
with `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly isolated here and in
`bridge_grand_barrier_bvm99`. -/
theorem hard_sets_measure_buhrman_van_melkebeek_99_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorems 1 & 2 (`E`/`EXP` unconditional, `NP` conditional on `μ_p`/`μ_{p₂}`):
    ((∀ (α : ℚ), 0 ≤ α → α < 1 →
        HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α)) ∧
        HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) ∧
        ¬ HasP2MeasureZero {L : Lang | InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)}) ∧
      (∀ c : ℕ, HasP2MeasureZero (HardSetsOf InE (LogTTRed c)) ∧
        HasP2MeasureZero (HardSetsOf InEXP (LogTTRed c))) ∧
      (∀ (α : ℚ), 0 ≤ α → α < 1 → ¬ HasPMeasureZero InNP →
        HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧ InNP ≠ InP) ∧
      (∀ (α : ℚ), 0 ≤ α → α < 1 → ¬ HasP2MeasureZero InNP →
        ¬ HasP2MeasureZero {L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)} ∧
        ∃ L : Lang, InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α))) ∧
    -- (2) Sharpness Contrasts & Executable `decide` Witnesses:
    ((HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InP PolyManyOneRed}) ∧
        ¬ HasP2MeasureZero (HardSetsOf InP PolyManyOneRed)) ∧
      ((∀ L : Lang, InNP L → InP L) →
        HasPMeasureZero InNP ∧ HasPMeasureZero ({H : Lang | H ∉ HardSetsOf InNP PolyManyOneRed})) ∧
      (((wordsOfLen 3).map parityMart3).sum = 8 * parityMart3 []) ∧
      (∃ target : Fin 16, ∀ o : ℕ, twoQueryEvalFin8 o ≠ target.1) ∧
      (2 ^ 2 < 2 ^ 4 ∧ 2 * 2 ^ 2 ≤ 2 ^ 4 ∧ 2 ^ 4 - 2 ^ 2 = 12)) ∧
    -- (3) Five Live Cross-Module Bridges (Natural Proofs, Karp–Lipton, Finite Automata, CKS, Grand Barrier):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ H : Lang, (∃ y₀ y₁ : Word, H y₀ = false ∧ H y₁ = true) →
        ∀ words : List Word, PolyManyOneRed (PNP.FiniteAutomata.decideWord words) H) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hU := hard_sets_measure_bvm99_unconditional_core
  have hB5 := bridge_grand_barrier_bvm99
  refine ⟨⟨fun α h0 h1 => let h := hU.1.1 α h0 h1; ⟨h.1, h.2.2.1, h.2.2.2.2⟩,
      hU.1.2,
      fun α h0 h1 hnp => let h := hU.2.1.1 α h0 h1 hnp; ⟨h.1, h.2.2.2.2⟩,
      hU.2.1.2.2⟩,
    ⟨hU.2.2.1.2.1, hU.2.2.1.2.2, hU.2.2.2.1.1, hU.2.2.2.1.2.1, hU.2.2.2.1.2.2.2⟩,
    ⟨hB5.2.2.2.1, hB5.2.1.2, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2, hB5.2.2.1, hB5.2.2.2.2⟩⟩

end PNP.HardSetsMeasureBuhrmanVanMelkebeek99Atlas
