/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SakaiSymAndCircuitCore
import PNP.SakaiSymAndDPCore
import PNP.SakaiGreedyShrinkageTheorem
import PNP.DPR24KNNAndCircuitBridges
import PNP.CK14SharpSATCountTheorem
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Deterministic `#SAT` for Depth-2 `SYM ◦ AND` Circuits (`SakaiSetoTamakiTeruyama15`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, zero external black boxes, pure
`BinaryMachine`) for Takayuki Sakai, Kazuhisa Seto, Suguru Tamaki, and Junichi Teruyama,
*"A Satisfiability Algorithm for Depth-2 Circuits with a Symmetric Gate at the Top and AND Gates at
the Bottom"* / *"Bounded Depth Circuits with Weighted Symmetric Gates"* (*ECCC TR15-136*;
*MFCS '16*, `doi:10.4230/LIPIcs.MFCS.2016.82`; *JCSS* '19, `doi:10.1016/j.jcss.2019.04.004`):

1. **`SakaiSymAndSharpSATPackage` & `sakai_sym_and_sharpSAT_atlas`:**
   Unites all three formalized modules:
   - `SakaiSymAndCircuitCore`: canonical literal/term/circuit normalization (`normalizeCircuit`),
     `Fact 3.3` restriction-in-class invariant (`fact3_3_restriction_in_class`), `Fact 3.2`
     canonical class cardinality bound (`fact3_2_class_card_le`) with positive-sign factor
     correction (`sstt15_p2_1_fact3_2_sign_factor_refutation`) and non-empty domain guard
     (`sum_two_pow_choose_n0_k1_refutation`), plus verified bridges to `DPR24` `SymAndCircuit`
     and `B2Circuit` / `exactB2SatCard`.
   - `SakaiSymAndDPCore`: executable dynamic-programming `#SAT` solver (`algorithm1`,
     `algorithm1Checked`) with exact projection invariant (`projectCircuit_spec`), binary-search
     DP lookup (`binarySearchDP_spec`), non-vacuity DP dimension chooser (`chooseDPDim`), and
     `Theorem 3.1 / MFCS Theorem 6` (`sstt15_theorem3_1_dp_bound`).
   - `SakaiGreedyShrinkageTheorem`: greedy restriction shrinkage `Lemma 5.4`
     (`sstt15_lemma5_4_greedy_shrink` with explicit `2 ≤ ℓ` guard and `ℓ = 1` counterexample),
     tight two-point log-moment inequality (`neg_log_one_sub_le_sqrt_two_log_two_mul`) and `n' ≥ 4`
     Azuma supermartingale (`sstt15_lemma5_5_supermartingale`, `sstt15_lemma4_2_azuma_tail`),
     executable `Algorithm 2` (`algorithm2_eq_exactSatCard`), `Theorem 4.1 / MFCS Theorem 9`
     (`sstt15_theorem4_1_greedy_sharpSAT_bound`), weight-regime / parameter breakdowns
     (`sstt15_e1_naive_ell_w099_refutation`, `sstt15_p2_1_intermediate_ell_refutation`), and the
     repaired asymptotic schedules (`sstt15_repaired_w099_asymptotic_schedule`,
     `sstt15_e2_factor8_schedule`).
2. **Live `DPR24`, `B2Circuit`, & `CK14` `#SAT`/`SAT` Interoperability Bridge:**
   Directly links `DPR24KNNAndCircuitBridges.SymAndCircuit` (`thm7_sym_and_kNN`,
   `thm7_sym_and_kNN_general`), `CanonSymAndCircuit`, `algorithm1`, `algorithm2`, `symAndToB2Circuit`,
   and `CK14SharpSATCountTheorem` (`exactB2SatCard`, `b2SharpSAT`, `b2SharpSAT_eq_card`).
3. **Kernel-Checked `decide` Witnesses, Clocked `Type 0` `BMDecidableInP` Deciders, & 4 Barriers:**
   Executable `decide` witnesses for `normalizeCircuit`, `algorithm1`, `algorithm1Checked`,
   `algorithm1OnSlice` (with non-zero `n_dp = 1` DP table), `algorithm2`, `symAndToB2Circuit`,
   `exactB2SatCard`, and degenerate `k = 0`/`m = 0`/`L_ℓ = 0` cases, paired with clocked `Type 0`
   `BMDecidableInP` word deciders via `HeytingFPBinaryBridge`, Peano-free complexity barriers, and an
   isolated Peano-consistent grand capstone.
-/

set_option autoImplicit false

namespace PNP.SakaiSymAndSharpSATAtlas

open PNP.SakaiSymAndCircuitCore
open PNP.SakaiSymAndDPCore
open PNP.SakaiGreedyShrinkageTheorem

/-! ## Section 1: Unified `TR15-136 §§3–4` Package & Atlas Theorem -/

/-- Complete formalized package of Sakai–Seto–Tamaki–Teruyama (`TR15-136` / `MFCS '16` §§3–4),
uniting canonical normalization (`Facts 3.2–3.3`), dynamic-programming `#SAT` (`Theorem 3.1`),
greedy shrinkage (`Lemma 5.4`), Azuma supermartingale concentration (`Lemmas 4.2 & 5.5`),
deterministic `#SAT` `Algorithm 2` (`Theorem 4.1`), `DPR24`/`B2Circuit` bridges, and repaired
parameter schedules and counterexamples. -/
structure SakaiSymAndSharpSATPackage : Prop where
  normalizeCircuit_spec : type_of% @normalizeCircuit_spec
  restrictCircuitVar_spec : type_of% @restrictCircuitVar_spec
  restrictCircuitList_spec : type_of% @restrictCircuitList_spec
  fact3_3_restriction_in_class : type_of% @fact3_3_restriction_in_class
  fact3_2_class_card_le : type_of% @fact3_2_class_card_le
  p2_1_fact3_2_sign_factor_refutation : type_of% @sstt15_p2_1_fact3_2_sign_factor_refutation
  sum_two_pow_choose_n0_k1_refutation : type_of% @sum_two_pow_choose_n0_k1_refutation
  ofDPR24SymAndCircuit_spec : type_of% @CanonSymAndCircuit.ofDPR24SymAndCircuit_spec
  symAndToB2Circuit_spec : type_of% @symAndToB2Circuit_spec
  symAndToB2Circuit_exactB2SatCard : type_of% @symAndToB2Circuit_exactB2SatCard
  algorithm1_eq_exactSatCard : type_of% @algorithm1_eq_exactSatCard
  chooseDPDim_le_div8 : type_of% @chooseDPDim_le_div8
  chooseDPDim_lower_real : type_of% @chooseDPDim_lower_real
  alg1TableSize_le_two_pow : type_of% @alg1TableSize_le_two_pow
  alg1Ops_le_chooseDPDim : type_of% @alg1Ops_le_chooseDPDim
  theorem3_1_dp_bound : type_of% @sstt15_theorem3_1_dp_bound
  lemma5_4_greedy_shrink : type_of% @sstt15_lemma5_4_greedy_shrink
  e4_lemma54_ell1_counterexample : type_of% @sstt15_e4_lemma54_ell1_counterexample
  neg_log_one_sub_le_sqrt_two_log_two_mul : type_of% @neg_log_one_sub_le_sqrt_two_log_two_mul
  e3_azuma_n2_refutation : type_of% @sstt15_e3_azuma_n2_refutation
  e3_azuma_n3_refutation : type_of% @sstt15_e3_azuma_n3_refutation
  lemma5_5_supermartingale : type_of% @sstt15_lemma5_5_supermartingale
  lemma4_2_azuma_tail : type_of% @sstt15_lemma4_2_azuma_tail
  algorithm2_eq_exactSatCard : type_of% @algorithm2_eq_exactSatCard
  theorem4_1_greedy_sharpSAT_bound : type_of% @sstt15_theorem4_1_greedy_sharpSAT_bound
  e1_naive_ell_w099_refutation : type_of% @sstt15_e1_naive_ell_w099_refutation
  p2_1_intermediate_ell_refutation : type_of% @sstt15_p2_1_intermediate_ell_refutation
  repaired_w099_asymptotic_schedule : type_of% @sstt15_repaired_w099_asymptotic_schedule
  e2_factor8_schedule : type_of% @sstt15_e2_factor8_schedule

/-- Master witness of `SakaiSymAndSharpSATPackage` using standard Lean axioms only. -/
theorem sakai_sym_and_sharpSAT_atlas : SakaiSymAndSharpSATPackage :=
  ⟨@normalizeCircuit_spec, @restrictCircuitVar_spec, @restrictCircuitList_spec,
   @fact3_3_restriction_in_class, @fact3_2_class_card_le,
   @sstt15_p2_1_fact3_2_sign_factor_refutation, @sum_two_pow_choose_n0_k1_refutation,
   @CanonSymAndCircuit.ofDPR24SymAndCircuit_spec, @symAndToB2Circuit_spec,
   @symAndToB2Circuit_exactB2SatCard, @algorithm1_eq_exactSatCard, @chooseDPDim_le_div8,
   @chooseDPDim_lower_real, @alg1TableSize_le_two_pow, @alg1Ops_le_chooseDPDim,
   @sstt15_theorem3_1_dp_bound, @sstt15_lemma5_4_greedy_shrink,
   @sstt15_e4_lemma54_ell1_counterexample, @neg_log_one_sub_le_sqrt_two_log_two_mul,
   @sstt15_e3_azuma_n2_refutation, @sstt15_e3_azuma_n3_refutation,
   @sstt15_lemma5_5_supermartingale, @sstt15_lemma4_2_azuma_tail, @algorithm2_eq_exactSatCard,
   @sstt15_theorem4_1_greedy_sharpSAT_bound, @sstt15_e1_naive_ell_w099_refutation,
   @sstt15_p2_1_intermediate_ell_refutation, @sstt15_repaired_w099_asymptotic_schedule,
   @sstt15_e2_factor8_schedule⟩

/-! ## Section 2: Live `DPR24` / `B2Circuit` / `CK14` `#SAT` & `SAT` Interoperability Bridge -/

/-- Exact equivalence between Boolean satisfiability and strictly positive `#SAT` count for
canonical `g ∘ AND_k(n, m, w)` circuits. -/
theorem canonSymAnd_sat_iff_pos {n : Nat} (C : CanonSymAndCircuit n) :
    (∃ x : Fin n → Bool, C.eval x = true) ↔ 0 < exactSatCard C := by
  dsimp only [exactSatCard]
  rw [Finset.card_pos]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
    fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩⟩

/-- **Live `DPR24` / `CK14` / `Sakai` `#SAT` & `SAT` Equivalence (`dpr24_symAnd_sharpSAT_bridge`):**
Any `DPR24` depth-2 `SYM ◦ AND` circuit `D : SymAndCircuit n` with clause widths `≤ k`,
size `D.size ≤ m`, and `D.size ≤ w` embeds canonically as `C := ofDPR24SymAndCircuit D` such that:
1. `C` preserves evaluation pointwise and lies in `InSymAndClass C.g k m w C`;
2. `algorithm1`, `algorithm1Checked`, `algorithm2`, `exactSatCard`, `CK14.exactB2SatCard`, and
   `CK14.b2SharpSAT` (applied to `symAndToB2Circuit C`) all compute the exact same `#SAT` count;
3. `D` is satisfiable iff `0 < exactSatCard C` (and iff `0 < CK14.b2SharpSAT (symAndToB2Circuit C)`);
4. When `1 ≤ n` and all clauses are non-empty, `DPR24.thm7_sym_and_kNN` yields an equivalent
   `(6s + 4)`-anchor rational `(2s + 1)`-NN classifier alongside the general subfunction bridge. -/
theorem dpr24_symAnd_sharpSAT_bridge {n k m w n' ell : Nat}
    (D : PNP.DPR24KNNAndCircuitBridges.SymAndCircuit n)
    (hk : ∀ cl ∈ D.clauses, cl.width ≤ k) (hm : D.size ≤ m) (hw : D.size ≤ w) :
    let C := CanonSymAndCircuit.ofDPR24SymAndCircuit D
    let B := symAndToB2Circuit C
    (∀ x : Fin n → Bool, C.eval x = D.eval x) ∧
    InSymAndClass C.g k m w C ∧
    B.WellFormed ∧
    algorithm1 C m k w = exactSatCard C ∧
    algorithm1Checked C m k w = some (exactSatCard C) ∧
    algorithm2 C m w n' ell = exactSatCard C ∧
    PNP.CK14SharpSATCountTheorem.exactB2SatCard B = exactSatCard C ∧
    PNP.CK14SharpSATCountTheorem.b2SharpSAT B = exactSatCard C ∧
    ((∃ x : Fin n → Bool, D.eval x = true) ↔ 0 < exactSatCard C) ∧
    (1 ≤ n → (∀ cl ∈ D.clauses, 1 ≤ cl.width) →
      ∃ r : PNP.DPR24KNearestNeighborsAndOrderStats.KNNRatRep n,
        r.size = 6 * D.clauses.length + 4 ∧ r.Computes (2 * D.clauses.length + 1) D.eval) := by
  intro C B
  obtain ⟨hev, hsz, htot, hmaxw⟩ := CanonSymAndCircuit.ofDPR24SymAndCircuit_spec D
  have hwt_max : C.maxWeight ≤ w := C.maxWeight_le_totalAbs.trans (htot.trans hw)
  have hIn : InSymAndClass C.g k m w C := ⟨rfl, hsz.trans hm, hmaxw k hk, hwt_max⟩
  obtain ⟨hBwf, _, _⟩ := symAndToB2Circuit_spec C
  have halg1 := algorithm1_eq_exactSatCard hIn
  have hwt_tot : C.totalAbsWeight ≤ (m + 1) * w :=
    C.totalAbsWeight_le.trans (Nat.mul_le_mul (Nat.succ_le_succ hIn.2.1) hIn.2.2.2)
  have halg2 := algorithm2_eq_exactSatCard (n' := n') (ell := ell) hwt_tot
  have hb2eq := symAndToB2Circuit_exactB2SatCard C
  have hck := PNP.CK14SharpSATCountTheorem.b2SharpSAT_eq_card hBwf
  have hsat : (∃ x : Fin n → Bool, D.eval x = true) ↔ 0 < exactSatCard C := by
    rw [← canonSymAnd_sat_iff_pos C]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (hev x).trans hx⟩, fun ⟨x, hx⟩ => ⟨x, (hev x).symm.trans hx⟩⟩
  refine ⟨hev, hIn, hBwf, halg1.1, halg1.2, halg2, hb2eq, hck.trans hb2eq, hsat, ?_⟩
  intro hn hwidths
  exact PNP.DPR24KNNAndCircuitBridges.thm7_sym_and_kNN hn D hwidths

/-- Unconditional package-level bridge tying `DPR24`'s general `SYM ◦ AND ⊆ kNN` closure,
`symAndToB2Circuit`, `CK14.b2SharpSAT`, and `algorithm1`/`algorithm2`. -/
theorem sstt15_dpr24_ck14_interoperability :
    type_of% @CanonSymAndCircuit.ofDPR24SymAndCircuit_spec ∧
    type_of% @symAndToB2Circuit_spec ∧
    type_of% @symAndToB2Circuit_exactB2SatCard ∧
    type_of% @PNP.DPR24KNNAndCircuitBridges.thm7_sym_and_kNN ∧
    type_of% @PNP.DPR24KNNAndCircuitBridges.thm7_sym_and_kNN_general ∧
    type_of% @PNP.CK14SharpSATCountTheorem.b2SharpSAT_eq_card ∧
    type_of% @PNP.CK14SharpSATCountTheorem.ck14_thm4_3_b2_sharpSAT ∧
    type_of% @dpr24_symAnd_sharpSAT_bridge :=
  ⟨@CanonSymAndCircuit.ofDPR24SymAndCircuit_spec, @symAndToB2Circuit_spec,
   @symAndToB2Circuit_exactB2SatCard, @PNP.DPR24KNNAndCircuitBridges.thm7_sym_and_kNN,
   @PNP.DPR24KNNAndCircuitBridges.thm7_sym_and_kNN_general,
   @PNP.CK14SharpSATCountTheorem.b2SharpSAT_eq_card,
   @PNP.CK14SharpSATCountTheorem.ck14_thm4_3_b2_sharpSAT,
   @dpr24_symAnd_sharpSAT_bridge⟩

/-! ## Section 3: Kernel-Checked `decide` Witnesses, Clocked `Type 0` Deciders, & 4 Barriers -/

/-- Raw `4`-variable weighted `SYM ◦ AND` witness with duplicate terms (`(x₀ ∧ x₁)` twice),
a contradictory term (`x₀ ∧ ¬x₀`), a weight-`0` term (`¬x₁ ∧ ¬x₂`), and a width-`3` clause
(`2 · (¬x₀ ∧ x₂ ∧ x₃)`), with threshold top predicate `s ≥ 2`. -/
def sstt15WitnessRaw4 : RawSymAndCircuit 4 :=
  ⟨fun s => decide (2 ≤ s), 0,
   [([(⟨0, by decide⟩, true), (⟨1, by decide⟩, true)], 1),
    ([(⟨1, by decide⟩, true), (⟨0, by decide⟩, true)], 1),
    ([(⟨0, by decide⟩, true), (⟨0, by decide⟩, false)], 2),
    ([(⟨1, by decide⟩, false), (⟨2, by decide⟩, false)], 0),
    ([(⟨0, by decide⟩, false), (⟨2, by decide⟩, true), (⟨3, by decide⟩, true)], 2)]⟩

/-- Canonical normalized circuit corresponding to `sstt15WitnessRaw4` (`2` terms, width `3`). -/
def sstt15WitnessCanon4 : CanonSymAndCircuit 4 :=
  normalizeCircuit sstt15WitnessRaw4

/-- Concrete `DPR24` `4`-variable clause disjunction `(x₀ ∧ x₁) ∨ (x₂ ∧ x₃)` (`exactSatCard = 7`). -/
def sstt15WitnessDPR4 : PNP.DPR24KNNAndCircuitBridges.SymAndCircuit 4 :=
  { clauses :=
      [ { posVars := {(0 : Fin 4), (1 : Fin 4)}
          negVars := ∅
          disjoint := Finset.disjoint_empty_right _ },
        { posVars := {(2 : Fin 4), (3 : Fin 4)}
          negVars := ∅
          disjoint := Finset.disjoint_empty_right _ } ]
    sym := fun c => decide (1 ≤ c) }

/-- Canonical circuit obtained by embedding `sstt15WitnessDPR4` into `CanonSymAndCircuit 4`. -/
def sstt15WitnessCanonDPR4 : CanonSymAndCircuit 4 :=
  CanonSymAndCircuit.ofDPR24SymAndCircuit sstt15WitnessDPR4

/-- Degenerate `k = 0` (`m = 0`) constant-`true` canonical circuit over `4` variables (`#SAT = 16`). -/
def sstt15WitnessZeroTerms4 : CanonSymAndCircuit 4 :=
  normalizeCircuit ⟨fun s => decide (1 ≤ s), 1, []⟩

/-- Pure `k = 1` threshold circuit `x₀ + x₁ ≥ 1` over `4` variables (`#SAT = 12`) exercising a
non-trivial `n_dp = 1` `buildDPTable` projection slice in `algorithm1OnSlice`. -/
def sstt15WitnessLin4 : CanonSymAndCircuit 4 :=
  normalizeCircuit ⟨fun s => decide (1 ≤ s), 0,
    [([(⟨0, by decide⟩, true)], 1), ([(⟨1, by decide⟩, true)], 1)]⟩

private def bitOfNat (m k : Nat) : Bool := (m / 2 ^ k) % 2 == 1

private def assign4OfNat (m : Nat) : Fin 4 → Bool := fun i => bitOfNat m (3 - i.val)

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

private theorem bmPolyTimeBool_to_bmDecidableInP {L : PNP.HeytingRefutationLattice.Word → Bool}
    (h : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.BMDecidableInP L := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hspec := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput, PNP.HeytingFPBinaryBridge.isHaltConfig] at hspec
  dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
  cases hl : PNP.BinaryMachine.lookup w.prog
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.1
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.2.2.1 with
  | none => simp [hl] at hspec
  | some ins =>
      simp only [hl] at hspec
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hspec
        cases hhd : (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (PNP.BinaryMachine.initial x)).1.2.2.1 with
        | none => simp [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix] at hspec
        | some b =>
            simp only [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hspec
            simp [h0, hspec.1]
      · simp [h0] at hspec

private def sstt15Canon4Leaf (acc : Nat) : Bool :=
  sstt15WitnessCanon4.eval (assign4OfNat acc)

private def sstt15DPR4Leaf (acc : Nat) : Bool :=
  sstt15WitnessCanonDPR4.eval (assign4OfNat acc)

/-- Constructive `Type 0` Boolean decider evaluating `sstt15WitnessCanon4` on `4`-bit words. -/
def sstt15Canon4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval sstt15Canon4Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider evaluating `sstt15WitnessCanonDPR4` on `4`-bit words. -/
def sstt15DPR4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval sstt15DPR4Leaf 0 4 0 w

/-- Kernel-checked `decide` `#SAT` & normalization witnesses and all `TR15-136` edge-case
refutations:
- Exact canonical normalization of `sstt15WitnessRaw4` (`size = 2`, `maxWidth = 3`,
  `totalAbsWeight = 4`, dropping contradictory/zero-weight terms and merging duplicates);
- Exact agreement of `exactSatCard`, `algorithm1`, `algorithm1Checked`, `algorithm2`, and
  `CK14.exactB2SatCard (symAndToB2Circuit ...)` on `sstt15WitnessCanon4` (`#SAT = 6`) and
  `sstt15WitnessCanonDPR4` (`#SAT = 7`);
- Non-trivial `n_dp = 1` DP-table execution of `algorithm1OnSlice` on `sstt15WitnessLin4`
  (`#SAT = 12`) and `k = 0`/`m = 0` execution on `sstt15WitnessZeroTerms4` (`#SAT = 16`);
- Concrete `Type 0` word evaluations on `sstt15Canon4Word` and `sstt15DPR4Word`;
- Formal counterexamples and asymptotic regime proofs (`sstt15_p2_1_fact3_2_sign_factor_refutation`,
  `sstt15_e4_lemma54_ell1_counterexample`, `sstt15_e3_azuma_n2_refutation`,
  `sstt15_e3_azuma_n3_refutation`, `sstt15_e1_naive_ell_w099_refutation`,
  `sstt15_p2_1_intermediate_ell_refutation`, `sstt15_repaired_w099_asymptotic_schedule`,
  `sstt15_e2_factor8_schedule`). -/
theorem sstt15_type0_and_decide_witnesses_exact :
    (sstt15WitnessCanon4.size = 2 ∧
      sstt15WitnessCanon4.maxWidth = 3 ∧
      sstt15WitnessCanon4.totalAbsWeight = 4 ∧
      exactSatCard sstt15WitnessCanon4 = 6 ∧
      algorithm1 sstt15WitnessCanon4 2 3 2 = 6 ∧
      algorithm1Checked sstt15WitnessCanon4 2 3 2 = some 6 ∧
      algorithm2 sstt15WitnessCanon4 2 2 2 2 = 6 ∧
      PNP.CK14SharpSATCountTheorem.exactB2SatCard (symAndToB2Circuit sstt15WitnessCanon4) = 6) ∧
    (sstt15WitnessCanonDPR4.size = 2 ∧
      sstt15WitnessCanonDPR4.maxWidth = 2 ∧
      exactSatCard sstt15WitnessCanonDPR4 = 7 ∧
      algorithm1 sstt15WitnessCanonDPR4 2 2 1 = 7 ∧
      algorithm1Checked sstt15WitnessCanonDPR4 2 2 1 = some 7 ∧
      algorithm2 sstt15WitnessCanonDPR4 2 1 2 2 = 7 ∧
      PNP.CK14SharpSATCountTheorem.exactB2SatCard
        (symAndToB2Circuit sstt15WitnessCanonDPR4) = 7) ∧
    (sstt15WitnessZeroTerms4.size = 0 ∧
      sstt15WitnessZeroTerms4.maxWidth = 0 ∧
      algorithm1 sstt15WitnessZeroTerms4 0 0 1 = 16 ∧
      algorithm2 sstt15WitnessZeroTerms4 0 1 2 2 = 16 ∧
      algorithm1OnSlice sstt15WitnessLin4 (List.finRange 4) 1 1 2 = 12 ∧
      exactSatCard sstt15WitnessLin4 = 12) ∧
    (sstt15Canon4Word [true, true, false, false] = true ∧
      sstt15Canon4Word [false, false, true, true] = true ∧
      sstt15Canon4Word [true, false, true, true] = false ∧
      sstt15DPR4Word [false, false, true, true] = true ∧
      sstt15DPR4Word [false, true, true, false] = false) ∧
    type_of% @sstt15_p2_1_fact3_2_sign_factor_refutation ∧
    type_of% @sstt15_e4_lemma54_ell1_counterexample ∧
    type_of% @sstt15_e3_azuma_n2_refutation ∧
    type_of% @sstt15_e3_azuma_n3_refutation ∧
    type_of% @sstt15_e1_naive_ell_w099_refutation ∧
    type_of% @sstt15_p2_1_intermediate_ell_refutation ∧
    type_of% @sstt15_repaired_w099_asymptotic_schedule ∧
    type_of% @sstt15_e2_factor8_schedule :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (symAndToB2Circuit_exactB2SatCard sstt15WitnessCanon4).trans (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    (symAndToB2Circuit_exactB2SatCard sstt15WitnessCanonDPR4).trans (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide,
    (algorithm1OnSlice_eq_subcubeSatCard sstt15WitnessLin4 (List.finRange 4) 1 1 2
      (List.nodup_finRange 4) (varsIn_finRange _) (by decide) (by decide)).trans
      ((subcubeSatCard_finRange sstt15WitnessLin4).trans (by decide)),
    by decide⟩,
   by decide,
   @sstt15_p2_1_fact3_2_sign_factor_refutation,
   @sstt15_e4_lemma54_ell1_counterexample,
   @sstt15_e3_azuma_n2_refutation,
   @sstt15_e3_azuma_n3_refutation,
   @sstt15_e1_naive_ell_w099_refutation,
   @sstt15_p2_1_intermediate_ell_refutation,
   @sstt15_repaired_w099_asymptotic_schedule,
   @sstt15_e2_factor8_schedule⟩

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, `BMDecidableInP`, and `PolyTimeFn`
membership for `sstt15Canon4Word` and `sstt15DPR4Word` via `HeytingFPBinaryBridge`. -/
theorem sstt15_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sstt15Canon4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sstt15Canon4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP sstt15Canon4Word ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sstt15Canon4Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sstt15DPR4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [sstt15DPR4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP sstt15DPR4Word ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [sstt15DPR4Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sstt15Canon4Word w]) :=
    core_bitTreeEval sstt15Canon4Leaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [sstt15DPR4Word w]) :=
    core_bitTreeEval sstt15DPR4Leaf 0 4 0
  have hbm1 := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1
  have hbm2 := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2
  exact ⟨⟨h1, hbm1, bmPolyTimeBool_to_bmDecidableInP hbm1, h1.toPolyTimeFn⟩,
    ⟨h2, hbm2, bmPolyTimeBool_to_bmDecidableInP hbm2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `TR15-136 §§3–4` + `DPR24`/`CK14` + `Type 0` + Peano-Free 4-Barriers:**
Combines `SakaiSymAndSharpSATPackage`, the live `DPR24`/`B2Circuit`/`CK14` `#SAT` bridge, `Type 0`
clocked `BMDecidableInP` deciders and `decide` witnesses, `HeytingFPBinaryBridge`,
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem sakai_type0_and_peano_free_barriers_bridge :
    SakaiSymAndSharpSATPackage ∧
    type_of% @sstt15_dpr24_ck14_interoperability ∧
    type_of% @sstt15_type0_and_decide_witnesses_exact ∧
    type_of% @sstt15_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨sakai_sym_and_sharpSAT_atlas, sstt15_dpr24_ck14_interoperability,
   sstt15_type0_and_decide_witnesses_exact, sstt15_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`sakai_sym_and_sharpSAT_grand_capstone`):**
The **sole** theorem in the `TR15-136 / MFCS '16 §§3–4` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting `SakaiSymAndSharpSATPackage`
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and
`four_barrier_and_escape_route_synthesis`. -/
theorem sakai_sym_and_sharpSAT_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    SakaiSymAndSharpSATPackage ∧
    type_of% @sakai_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨sakai_sym_and_sharpSAT_atlas, sakai_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SakaiSymAndSharpSATAtlas
