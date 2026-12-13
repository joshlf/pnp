/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.CMSApproximateRankUpperBound
import PNP.CommunicationComplexityClassesCore
import PNP.CommunicationLandscapeGPWAtlas
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.EasyWitnessWilliamsBridge
import PNP.FiniteSearch
import PNP.GrandBarrierSynthesis
import PNP.HHL20SignRankVsDiscrepancyAtlas
import PNP.HeytingFPBinaryBridge
import PNP.HeytingFPBinaryBridgeCore
import PNP.KLLRX12InfoBoundHierarchyTheorem
import PNP.KLLRX12InfoComplexityAtlas
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.KMSY14ApproxNonnegEquivTheorem
import PNP.KMSY14NonnegAmplificationGapCore
import PNP.KMSY14SmoothRectNonnegRankCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.RealCommunicationAndDAGProtocolCore
import PNP.RootOfRankCommunicationAtlas
import PNP.SATTimeSpaceTradeoff
import PNP.SinkXORFourierApproxCore
import PNP.SinkXORRandomizedCommLBTheorem

/-!
# Atlas: Approximate Nonnegative Rank, Smooth Rectangles, & Amplification (`KMSY14`)

This synthesis atlas unifies the four-module zero-black-box formalization of Gillat Kol,
Shay Moran, Amir Shpilka, and Amir Yehudayoff, *"Approximate Nonnegative Rank is Equivalent to
the Smooth Rectangle Bound"*, *ICALP 2014*, LNCS Vol. 8572, pp. 701–712
(`https://doi.org/10.1007/978-3-662-43948-7_58`), *Computational Complexity* **28**(1):1–25, 2019
(`https://doi.org/10.1007/s00037-018-0176-4`), and *ECCC TR14-046*
(`https://eccc.weizmann.ac.il/report/2014/046/`),
using zero direct `Mathlib` imports (`PNP.*` only) and standard Lean 4 axioms (`propext`,
`Classical.choice`, `Quot.sound`), with an isolated single Peano-consistent capstone at the bottom.

## Contents

1. **Concrete `decide` Witnesses & Clocked `Type 0` Boolean Evaluators (`Section 1`):**
   - Verifies exact rational and Boolean witnesses for `EQ_2`, `[KMSY14-E2]` constants
     (`9 · 64 = 576`, `18 · 64 = 1152`), `Appendix C Eq. (12)` conditional acceptance
     (`5 / 7 ≥ 2 / 3`, `6 / 5 < 2`), `[KMSY14-E3]` `2⁵ = 32 ≤ 45 < 64 = 2⁶` threshold,
     diagonal Bernstein degree-4 values, and signed polynomial amplification (`2 x² - x⁴`).
   - Constructs clocked `Type 0` polynomial-time Boolean deciders `eq2Word` and `notEq2Word` in
     `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` (`0` `OracleRAM`).
2. **Cross-Paper Separation & Complexity Bridges (`Section 2`):**
   - Connects `Theorem 5` directly with `SinkXORRandomizedCommLBTheorem` and
     `CMSApproximateRankUpperBound`, proving `srec¹_{1}(Sink_m ◦ XOR) ≤ 168 m⁴` alongside the
     `Theorem 5` window for `¬(Sink_m ◦ XOR)` (`exp_approxNonnegRank_vs_approxRank_separation`),
     and bridging `KLLRX12InfoComplexityAtlas`, `CommunicationLandscapeGPWAtlas`, and
     `RootOfRankCommunicationAtlas`.
3. **Master `KMSY14` Atlas & Peano-Free Four-Barrier Synthesis (`Section 3`):**
   - Bundles `KMSY14ApproxNonnegSmoothRectAtlasPackage` and unites all four Peano-free complexity
     barriers.
4. **Isolated Peano-Consistent Grand Barrier Synthesis Capstone (`Section 4`):**
   - Sole declaration in the `KMSY14` batch parameterized by
     `FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano`.
-/

set_option autoImplicit false

namespace PNP.KMSY14ApproxNonnegSmoothRectAtlas

open PNP.CMSApproximateRankUpperBound
open PNP.CommunicationLandscapeGPWAtlas
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.FiniteSearch (Assignment)
open PNP.KLLRX12InfoComplexityAtlas
open PNP.KLLRX12ZeroCommRelaxedPartCore
open PNP.KMSY14ApproxNonnegEquivTheorem
open PNP.KMSY14NonnegAmplificationGapCore
open PNP.KMSY14SmoothRectNonnegRankCore
open PNP.LRT22EntropyAndInfoTheoryCore (log2)
open PNP.RealCommunicationAndDAGProtocolCore (eqFn eqFn_eq_true_iff)
open PNP.RootOfRankCommunicationAtlas
open PNP.SinkXORFourierApproxCore
open PNP.SinkXORRandomizedCommLBTheorem

/-! ## Section 1: Concrete `decide` Witnesses & Clocked `Type 0` Boolean Deciders -/

section ConcreteWitnessesAndClockedPolyTime

private def mkBool2 (b₀ b₁ : Bool) : Fin 2 → Bool := fun i =>
  match i.val with
  | 0 => b₀
  | _ => b₁

private def eq2BoolPair (x y : Fin 2 → Bool) : Bool :=
  (x 0 == y 0) && (x 1 == y 1)

private theorem eq2BoolPair_eq_decide (x y : Fin 2 → Bool) :
    eq2BoolPair x y = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp [eq2BoolPair]
  · simp only [h, decide_false]
    by_cases h0 : x 0 = y 0
    · have h1 : x 1 ≠ y 1 := fun h1 => h (funext fun i => by
        rcases i with ⟨idx, hlt⟩
        match idx with
        | 0 => exact h0
        | 1 => exact h1)
      simp [eq2BoolPair, h0, h1]
    · simp [eq2BoolPair, h0]

/-- Concrete kernel `decide` witnesses verifying `[KMSY14-0BB, E1..E3]`, `Eq. (12)` constants,
`Prop 9` Bernstein/signed polynomial values, `eq2BoolPair`, and `DetZeroCommProtocol.eval`. -/
theorem concrete_kmsy14_witnesses :
    (9 * 64 = 576 ∧ 18 * 64 = 1152) ∧
    (2 * 7 ≤ 5 * 3 ∧ 6 < 2 * 5) ∧
    ((2 : Nat) ^ 5 ≤ 45 ∧ 45 < (2 : Nat) ^ 6) ∧
    ((bernsteinDiagPoly (F := Int)).eval 1 1 = 10 ∧ 10 ≤ (2 : Int) ^ 4 ∧
      (bernsteinDiagPoly (F := Int)).eval 1 0 = 1 ∧
      (bernsteinDiagPoly (F := Int)).eval 0 1 = 0 ∧
      signedAmpPoly (1 : Int) = 1 ∧
      (2 : Int) * 4 ^ 2 * 1 ^ 2 - 1 ^ 4 = 31 ∧ (31 : Int) < 4 ^ 3 ∧
      (2 : Int) * 4 ^ 2 * 3 ^ 2 - 3 ^ 4 = 207 ∧ (3 : Int) * 4 ^ 3 < 207) ∧
    (∀ x y : Fin 4,
      eq2BoolPair (mkBool2 (x.val % 2 == 1) ((x.val / 2) % 2 == 1))
        (mkBool2 (y.val % 2 == 1) ((y.val / 2) % 2 == 1)) = (x == y)) ∧
    (∀ a b : Option Bool, (DetZeroCommProtocol.mk (fun _ : Unit => a) (fun _ : Unit => b)).eval () () =
      some true ↔ a = some true ∧ b = some true) := by
  decide

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow : ∀ k : Nat, PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k)
  | 0 => PNP.HeytingFPBinaryBridge.core_headBit
  | k + 1 => (PNP.HeytingFPBinaryBridge.core_comp (core_wordBitWindow k)
      PNP.HeytingFPBinaryBridge.core_tailW).of_eq fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool := wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k) (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq
    fun _ => rfl

private theorem core_boolNot {p : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!p w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp (PNP.HeytingFPBinaryBridge.core_const [false])
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases p w <;> rfl

private theorem core_boolAnd {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w && q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq
    fun w => by cases p w <;> rfl

private theorem core_boolEq {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w == q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq (core_boolNot hq)).of_eq fun w => by
    cases p w <;> cases q w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating `EQ_2` on 4-bit words `[x 0, x 1, y 0, y 1]`. -/
def eq2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w == wordBitBool 2 w) && (wordBitBool 1 w == wordBitBool 3 w)

/-- Constructive `Type 0` Boolean decider evaluating negated `¬EQ_2` (modeling the `M_{1-f}`
complement used in `Appendix C Eq. (12)`). -/
def notEq2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  !eq2Word w

private theorem eq2Word_eq_bits (x0 x1 y0 y1 : Bool) :
    eq2Word [x0, x1, y0, y1] = eq2BoolPair (mkBool2 x0 x1) (mkBool2 y0 y1) := by
  revert x0 x1 y0 y1; decide

/-- Exact semantic agreement between `eq2Word` and `eqFn 2` across all `(x, y) ∈ ({0,1}²)²`. -/
theorem eq2Word_eq_eqFn2 (x y : Fin 2 → Bool) :
    eq2Word [x 0, x 1, y 0, y 1] = eqFn 2 x y := by
  have hx : mkBool2 (x 0) (x 1) = x := funext fun ⟨i, h⟩ => by
    match i with | 0 => rfl | 1 => rfl
  have hy : mkBool2 (y 0) (y 1) = y := funext fun ⟨i, h⟩ => by
    match i with | 0 => rfl | 1 => rfl
  have h1 : eq2Word [x 0, x 1, y 0, y 1] = eq2BoolPair x y := by
    calc eq2Word [x 0, x 1, y 0, y 1]
        = eq2BoolPair (mkBool2 (x 0) (x 1)) (mkBool2 (y 0) (y 1)) := eq2Word_eq_bits _ _ _ _
      _ = eq2BoolPair x y := by rw [hx, hy]
  rw [h1, eq2BoolPair_eq_decide]
  by_cases hxy : x = y
  · subst hxy
    simp [eqFn_eq_true_iff]
  · simp only [hxy, decide_false]
    symm
    exact Bool.eq_false_iff.mpr fun ht => hxy ((eqFn_eq_true_iff x y).mp ht)

/-- Exact semantic agreement between `notEq2Word` and `!(eqFn 2 x y)` across `({0,1}²)²`. -/
theorem notEq2Word_eq_not_eqFn2 (x y : Fin 2 → Bool) :
    notEq2Word [x 0, x 1, y 0, y 1] = !(eqFn 2 x y) := by
  rw [notEq2Word, eq2Word_eq_eqFn2]

/-- Both `eq2Word` and `notEq2Word` are clocked `Type 0` polynomial-time computable in
`CorePolyTimeFn`, `BMPolyTimeFn` (`HeytingFPBinaryBridge`), and `PolyTimeFn` (`0` `OracleRAM`). -/
theorem kmsy14_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eq2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [eq2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [eq2Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [notEq2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [notEq2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [notEq2Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eq2Word w]) :=
    core_boolAnd (core_boolEq (core_wordBitBool 0) (core_wordBitBool 2))
      (core_boolEq (core_wordBitBool 1) (core_wordBitBool 3))
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [notEq2Word w]) :=
    core_boolNot h1
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

end ConcreteWitnessesAndClockedPolyTime

/-! ## Section 2: Cross-Paper `CMS` / `SinkXOR` / `KLLRX12` / `GPW18` / `Lovett16` Bridges -/

section CrossPaperBridges

/-- **Live `CMS` & `SinkXOR` Separation Bridge (`sinkXOR_srec1_and_noSinkXOR_window`):**
For every `m ≥ 10`:
1. `srec1Weight (sinkXORFn m) (3 * (1 / 3 : ℝ)) ≤ (168 * m ^ 4 : ℝ)` (polynomial smooth-rectangle
   weight of `Sink_m ◦ XOR` from `Theorem 5` Direction 1 and `exp_approxNonnegRank_vs_approxRank_separation`),
2. `noSinkXORFn m` is `1`-inhabited (`∃ x y, noSinkXORFn m x y = true`) with exponential
   approximate nonnegative rank `2 ^ (m / 262144) ≤ 23 * rk⁺_{1/3}(M_{¬Sink_m ◦ XOR})` alongside
   polynomial real rank `rk_{1/3} ≤ 169 m⁴` and the full two-sided `Theorem 5` equivalence
   window on `commMatrix ℝ (noSinkXORFn m)`. -/
theorem sinkXOR_srec1_and_noSinkXOR_window {m : Nat} (hm : 10 ≤ m) :
    srec1Weight (sinkXORFn m) (3 * (1 / 3 : ℝ)) ≤ ((168 * m ^ 4 : Nat) : ℝ) ∧
    (∃ x y, noSinkXORFn m x y = true) ∧
    approxRank (1 / 3 : ℝ) (noSinkXORMatrix m) ≤ 169 * m ^ 4 ∧
    2 ^ (m / 262144) ≤ 23 * approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (noSinkXORFn m)) ∧
    logSrec1 (noSinkXORFn m) (3 * (1 / 3 : ℝ)) ≤
      log2 (approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (noSinkXORFn m)) : ℝ) ∧
    log2 (approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (noSinkXORFn m)) : ℝ) ≤
      2 * logSrec1 (noSinkXORFn m) ((1 / 3 : ℝ) / 2) +
        log2 (12 * (Fintype.card (Assignment (m.choose 2) × Assignment (m.choose 2)) : ℝ) /
          (1 / 3 : ℝ) ^ 2) := by
  have hsep := exp_approxNonnegRank_vs_approxRank_separation hm
  have hsrec_sink :
      srec1Weight (sinkXORFn m) (3 * (1 / 3 : ℝ)) ≤ ((168 * m ^ 4 : Nat) : ℝ) := by
    have hε : (0 : ℝ) < 1 / 3 := by norm_num
    have h0 : (0 : ℝ) ≤ 1 / 3 := hε.le
    have hw : srec1Weight (sinkXORFn m) (3 * (1 / 3 : ℝ)) ≤
        (approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (sinkXORFn m)) : ℝ) :=
      kmsy14_srec1Weight_le_approxNonnegRank hε (approxNonnegRank_spec (sinkXORFn m) h0)
    have hrk : approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (sinkXORFn m)) ≤ 168 * m ^ 4 := by
      rw [commMatrix_sinkXORFn_eq m]
      exact hsep.2.2
    have hrkR : (approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (sinkXORFn m)) : ℝ) ≤
        ((168 * m ^ 4 : Nat) : ℝ) := Nat.cast_le.mpr hrk
    exact hw.trans hrkR
  have hex_no : ∃ x y, noSinkXORFn m x y = true := by
    obtain ⟨⟨x, y⟩, hp⟩ := Finset.card_pos.mp (card_sinkXOR_zero_pos hm)
    exact ⟨x, y, by simp [noSinkXORFn, (Finset.mem_filter.mp hp).2]⟩
  have hlb_no : 2 ^ (m / 262144) ≤
      23 * approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (noSinkXORFn m)) := by
    rw [commMatrix_noSinkXORFn_eq m]
    exact hsep.2.1
  have hthm5 := kmsy14_thm5_equiv (noSinkXORFn m) (ε := 1 / 3) (by norm_num) (by norm_num) hex_no
  exact ⟨hsrec_sink, hex_no, hsep.1, hlb_no, hthm5.1, hthm5.2⟩

/-- **Cross-Paper Communication & Equality Landscape Bridge (`kmsy14_landscape_bridges`):**
Pairs `KLLRX12InfoComplexityAtlasPackage`, `CommunicationLandscapeGPW18Package`, and
`RootOfRankCommunicationLovett16Atlas` with `eqFn` tightness (`srec¹_ε(EQ_n) ≤ log₂(1/ε)` vs.
`EQ_n` Frobenius bound and `eqFn_rank_and_realComm_bridge`). -/
theorem kmsy14_landscape_bridges :
    KLLRX12InfoComplexityAtlasPackage ∧
    CommunicationLandscapeGPW18Package ∧
    RootOfRankCommunicationLovett16Atlas ∧
    type_of% @sinkXOR_srec1_and_noSinkXOR_window ∧
    type_of% @eqFn_rank_and_realComm_bridge :=
  ⟨kllrx12_info_complexity_atlas,
   communication_landscape_gpw18_grand_atlas,
   root_of_rank_communication_lovett16_grand_atlas,
   @sinkXOR_srec1_and_noSinkXOR_window,
   @eqFn_rank_and_realComm_bridge⟩

end CrossPaperBridges

/-! ## Section 3: Master `KMSY14` Atlas & Peano-Free Four-Barrier Synthesis -/

section GrandAtlasAndBarriers

/-- **Master `KMSY14` Approximate Nonnegative Rank vs. Smooth Rectangle Bound Atlas Package:**
Bundles `Theorem 5` (Directions 1, 2, & full equivalence), LP attainment & minimax
(`prt̄_ε = sup_μ prt̄_ε^μ`), repaired `Corollary 6` (`C = 64`, `1/576`, `1/1152`, `log₂(3 n / ε²)`),
`[KMSY14-E2]` `+3`-bit sign repair, `Appendix C Eq. (12)` `CC^{zero}` compression, `EQ_n` tightness &
Frobenius lower bound, `Appendix A Prop 9` nonnegative bivariate amplification impossibility &
signed polynomial amplification (`2 x² - x⁴`), and cross-paper `CMS`/`SinkXOR` bridges. -/
structure KMSY14ApproxNonnegSmoothRectAtlasPackage : Prop where
  srec1_optimal : type_of% @exists_srec1Weight_optimal
  thm5_dir1_weight : type_of% @kmsy14_srec1Weight_le_approxNonnegRank
  thm5_dir1_log : type_of% @kmsy14_srec1_le_log_approxNonnegRank
  hoeffding_unit_interval : type_of% @hoeffding_unit_interval_prodSeq_le.{0}
  thm5_dir2_linear : type_of% @kmsy14_approxNonnegRank_le_twelve_srec1
  thm5_dir2_log : type_of% @kmsy14_log_approxNonnegRank_le_srec1
  thm5_equiv : type_of% @kmsy14_thm5_equiv
  relaxedPart_minimax : type_of% @relaxedPart_eq_sSup_relaxedPartDist
  cor6_ic_lb : type_of% @kmsy14_cor6_infoComplexity_lb
  cor6_e2_sign_repair : type_of% @kmsy14_e2_cor6_sign_repair_witness
  appc_eq12_ccZero : type_of% @kmsy14_appc_eq12_ccZero
  eqFn_srec1_le : type_of% @srec1_eqFn_le
  eqFn_frob_lb : type_of% @eqFn_approxRank_elementary_lb
  eqFn_one_third_ge_four : type_of% @eqFn_approxRank_one_third_ge_four
  prop9_no_bivar_poly : type_of% (@prop9_no_nonneg_bivariate_amp_poly ℝ)
  prop9_no_mvPoly : type_of% @prop9_no_nonneg_mvPoly
  bernstein_deg4_valid : type_of% (@bernstein_deg4_diag_valid ℝ)
  signed_poly_amp : type_of% (@signed_poly_amp_valid ℝ)
  sinkXOR_bridge : type_of% @sinkXOR_srec1_and_noSinkXOR_window

/-- **Grand `KMSY14` Atlas (`kmsy14_approx_nonneg_smooth_rect_grand_atlas`):**
Every theorem in `KMSY14ApproxNonnegSmoothRectAtlasPackage` holds unconditionally from standard
Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem kmsy14_approx_nonneg_smooth_rect_grand_atlas : KMSY14ApproxNonnegSmoothRectAtlasPackage :=
  ⟨@exists_srec1Weight_optimal,
   @kmsy14_srec1Weight_le_approxNonnegRank,
   @kmsy14_srec1_le_log_approxNonnegRank,
   @hoeffding_unit_interval_prodSeq_le.{0},
   @kmsy14_approxNonnegRank_le_twelve_srec1,
   @kmsy14_log_approxNonnegRank_le_srec1,
   @kmsy14_thm5_equiv,
   @relaxedPart_eq_sSup_relaxedPartDist,
   @kmsy14_cor6_infoComplexity_lb,
   @kmsy14_e2_cor6_sign_repair_witness,
   @kmsy14_appc_eq12_ccZero,
   @srec1_eqFn_le,
   @eqFn_approxRank_elementary_lb,
   @eqFn_approxRank_one_third_ge_four,
   @prop9_no_nonneg_bivariate_amp_poly ℝ,
   @prop9_no_nonneg_mvPoly,
   @bernstein_deg4_diag_valid ℝ,
   @signed_poly_amp_valid ℝ,
   @sinkXOR_srec1_and_noSinkXOR_window⟩

/-- **Unconditional `KMSY14` + `Type 0` Clocked `BMPolyTimeFn` + Cross-Paper Landscape + Peano-Free
Four-Barrier Synthesis (`kmsy14_type0_and_peano_free_barriers_bridge`):**
Unites `KMSY14ApproxNonnegSmoothRectAtlasPackage`, `concrete_kmsy14_witnesses`, clocked `Type 0`
polynomial-time evaluators (`eq2Word`, `notEq2Word`), `kmsy14_landscape_bridges`, all four
Peano-free complexity barriers (Natural Proofs, Algebrization, Indirect-Diagonalization Time-Space
Ceiling, Williams/Pich Bounded Arithmetic), and choice-free constructive separations. -/
theorem kmsy14_type0_and_peano_free_barriers_bridge :
    KMSY14ApproxNonnegSmoothRectAtlasPackage ∧
    type_of% @concrete_kmsy14_witnesses ∧
    type_of% @kmsy14_words_clocked_polytime ∧
    type_of% @eq2Word_eq_eqFn2 ∧
    type_of% @notEq2Word_eq_not_eqFn2 ∧
    type_of% @kmsy14_landscape_bridges ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨kmsy14_approx_nonneg_smooth_rect_grand_atlas,
   @concrete_kmsy14_witnesses,
   @kmsy14_words_clocked_polytime,
   @eq2Word_eq_eqFn2,
   @notEq2Word_eq_not_eqFn2,
   @kmsy14_landscape_bridges,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end GrandAtlasAndBarriers

/-! ## Section 4: Isolated Single Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`kmsy14_grand_barrier_and_escape_capstone`):**
The sole declaration across all four `KMSY14` modules assuming Peano arithmetic consistency. -/
theorem kmsy14_grand_barrier_and_escape_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    KMSY14ApproxNonnegSmoothRectAtlasPackage ∧
    type_of% @kmsy14_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨kmsy14_approx_nonneg_smooth_rect_grand_atlas,
   @kmsy14_type0_and_peano_free_barriers_bridge,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.KMSY14ApproxNonnegSmoothRectAtlas
