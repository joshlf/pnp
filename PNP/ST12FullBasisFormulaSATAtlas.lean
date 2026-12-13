/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ST12B2FormulaLinearNodeCore
import PNP.ST12AmortizedShrinkAndSATTheorem
import PNP.ST12AffineExtractorHardnessTheorem
import PNP.FMP82FullBasisFormulaCore
import PNP.GPT22DirectionalAffineExtractorCore
import PNP.CK14B2AffineCorrTheorem
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Full-Basis `B_2` Formula SAT & Affine-Extractor Average-Case Hardness (`SetoTamaki12`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, zero black boxes, pure
`BinaryMachine`) for Kazuhisa Seto and Suguru Tamaki, *"A Satisfiability Algorithm and
Average-Case Hardness for Formulas over the Full Binary Basis"* (*ECCC TR12-071*, 2012,
`https://eccc.weizmann.ac.il/report/2012/071/`; *CCC 2012*, `doi:10.1109/ccc.2012.29`;
*Computational Complexity* 22(2):245–274, 2013, `doi:10.1007/s00037-013-0067-7`):

1. **`ST12FullBasisFormulaSATPackage` & `st12_full_basis_formula_sat_atlas`:**
   Unites all three formalized modules:
   - `ST12B2FormulaLinearNodeCore`: `Fact 2.1` (`ofB2Form`), `Fact 2.2` (irredundant linear nodes),
     `Fact 2.4` (`⊕`-merging), `Simplify (a)–(j)`, `Lemma 2.3` (`𝔽₂` Gaussian elimination),
     repaired `Observations 2.5–2.7` (`[ST12-E1, E2]`), contracted-tree `Lemma 2.9` (`[ST12-E3]`),
     `Fact 2.10`, and `Lemma 2.8` with Cold-P2 `n ≥ 2` / `a ≥ 1` guard (`[ST12-P2-E7]`).
   - `ST12AmortizedShrinkAndSATTheorem`: pure-`Nat` MGF Chernoff (`27^B < 32^B`), exact
     pure-rational Bernoulli-telescoping `Fact 3.2` under tightened block sizing `β B ≤ α n / 3`
     (`[ST12-E4, P2-E8]`), repaired `Lemma 3.1`, corrected `EvalFormula` (`[ST12-E5]`), XOR-prefix
     50/50 balance (`[ST12-E5b]`), `Lemmas 3.3–3.6`, deterministic `2^{(1 - μ_c) n}` `B_2`-SAT
     (`Theorem 1.1`), and the `d(p) > D` / `d(p) > D + β` deep-leaf subcube measure tail bound.
   - `ST12AffineExtractorHardnessTheorem`: exact disjoint subcube (`Fact 4.4`) and affine-subspace
     fiber (`Fact 4.5`) partitions, universal average-case correlation bound `Theorem 1.2` over
     `GPT22DirectionalAffineExtractorCore.IsAffineExtractor`, 0-BB probabilistic affine-extractor
     existence (`3125 / 3456 < 1`, `[ST12-E6]`), unconditional strong average-case hardness for
     every `c₀ ≥ 1`, and explicit transcendence of `CK14`'s `s < 2.5 n` ceiling (`[ST12-P2-E9]`).
2. **Live `FMP82` / `GPT22` / `CK14` Interoperability Bridge:**
   Directly links `FMP82FullBasisFormulaCore.B2Form`, `GPT22DirectionalAffineExtractorCore`
   (`IsAffineExtractor`, `gpt22_lemma14_quad_trace_extractor`), and
   `CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr`.
3. **Kernel-Checked `decide` Witnesses, Clocked `Type 0` `BMPolyTimeFn` Deciders, & 4 Barriers:**
   Executable `decide` witnesses for `ofB2Form`, `simplify`, `solveF2System`, `solveByMlin`,
   `evalFormula`, a concrete `n = 6` `Fact 4.5` 8-fiber affine partition (`64 = 8 × 8`), all
   `[ST12-E1..E4, P2-E7..E8, E6]` refutations, clocked `BMPolyTimeFn` word deciders via
   `HeytingFPBinaryBridge`, Peano-free 4-barriers, and an isolated Peano-consistent grand capstone.
-/

set_option autoImplicit false

namespace PNP.ST12FullBasisFormulaSATAtlas

open PNP.FMP82FullBasisFormulaCore (B2Form)
open PNP.ST12B2FormulaLinearNodeCore
open PNP.ST12B2FormulaLinearNodeCore.STForm
open PNP.ST12AmortizedShrinkAndSATTheorem
open PNP.ST12AffineExtractorHardnessTheorem

/-! ## Section 1: Unified `SetoTamaki12` Package & Atlas Capstone -/

/-- Complete zero-black-box formalized package of Seto–Tamaki (`ECCC TR12-071` / *CCC 2012* /
*Computational Complexity 2013*), uniting `Facts 2.1, 2.2, 2.4, 2.10, 3.2, 4.4, 4.5`,
`Observations 2.5–2.7`, `Lemmas 2.3, 2.8, 2.9, 3.1, 3.3–3.6`, `Theorems 1.1 & 1.2`, 0-BB
probabilistic affine-extractor existence, `CK14` `2.5 n` ceiling transcendence, and all
manuscript-errata refutations `[ST12-E1..E4, E6, P2-E7..E8]`. -/
structure ST12FullBasisFormulaSATPackage : Prop where
  fact2_1_b2_to_st : type_of% @st12_fact2_1_b2_to_st
  fact2_2_irredundant_linear : type_of% @st12_fact2_2_irredundant_linear
  lemma2_3_mlin_sat : type_of% @st12_lemma2_3_mlin_sat
  contracted_tree_invariant : type_of% @st12_contracted_tree_invariant
  lemma2_9_mlin_andor_gt_xor : type_of% @st12_lemma2_9_mlin_andor_gt_xor
  e3_lemma29_induction_refutation : type_of% @st12_e3_lemma29_induction_refutation
  fact2_4_merge_xor : type_of% @st12_fact2_4_merge_xor
  bernoulli_rat_ge_one : type_of% @st12_bernoulli_rat_ge_one
  e1_bernoulli_refutation : type_of% @st12_e1_bernoulli_refutation
  obs2_5_single_var_shrink : type_of% @st12_obs2_5_single_var_shrink
  obs2_6_kill_sibling_shrink : type_of% @st12_obs2_6_kill_sibling_shrink
  obs2_7_shared_var_shrink : type_of% @st12_obs2_7_shared_var_shrink
  e2_obs27_k1_refutation : type_of% @st12_e2_obs27_k1_refutation
  case3b_k_ge_two : type_of% @st12_case3b_k_ge_two
  fact2_10_heavy_and_lowfreq : type_of% @st12_fact2_10_heavy_and_lowfreq
  p2_e7_lemma28_n1_refutation : type_of% @st12_p2_e7_lemma28_n1_refutation
  lemma2_8_branching_cases : type_of% @st12_lemma2_8_branching_cases
  chernoff_mgf_identity : type_of% @st12_chernoff_mgf_identity
  chernoff_bad_cube_le : type_of% @st12_chernoff_bad_cube_le
  chernoff_bad_exp_le : type_of% @st12_chernoff_bad_exp_le
  p2_e8_block_sizing_refutation : type_of% @st12_p2_e8_block_sizing_refutation
  e4_missing_beta_refutation : type_of% @st12_e4_missing_beta_refutation
  fact3_2_bernoulli_telescope : type_of% @st12_fact3_2_bernoulli_telescope
  lemma3_1_product_tail : type_of% @st12_lemma3_1_product_tail
  xor_prefix_balance : type_of% @st12_xor_prefix_balance
  evalFormula_sound_complete : type_of% @st12_evalFormula_sound_complete
  lemma3_3_beta_step_shrink : type_of% @st12_lemma3_3_beta_step_shrink
  lemma3_4_uniform_indep : type_of% @st12_lemma3_4_uniform_indep
  lemma3_5_depth_d_shrink : type_of% @st12_lemma3_5_depth_d_shrink
  lemma3_6_good_depth_d : type_of% @st12_lemma3_6_good_depth_d
  theorem1_1_sat_time_nat : type_of% @st12_theorem1_1_sat_time_nat
  theorem1_1_sat_time_real : type_of% @st12_theorem1_1_sat_time_real
  theorem1_1_b2form_sat : type_of% @st12_theorem1_1_b2form_sat
  deep_leaf_measure_bound : type_of% @st12_deep_leaf_measure_bound
  fact4_4_case0_subcube_corr : type_of% @st12_fact4_4_case0_subcube_corr
  fact4_5_case1_affine_corr : type_of% @st12_fact4_5_case1_affine_corr
  theorem1_2_affine_extractor_corr : type_of% @st12_theorem1_2_affine_extractor_corr
  theorem1_2_b2form_affine_extractor_corr : type_of% @st12_theorem1_2_b2form_affine_extractor_corr
  e6_mgf_base_lt_one : type_of% @st12_e6_mgf_base_lt_one
  exists_affine_extractor_exp_err : type_of% @st12_exists_affine_extractor_exp_err
  theorem1_2_unconditional_hard_fn : type_of% @st12_theorem1_2_unconditional_hard_fn
  transcends_ck14_25n_ceiling : type_of% @st12_transcends_ck14_25n_ceiling

/-- Master witness of `ST12FullBasisFormulaSATPackage` using standard Lean axioms only. -/
theorem st12_full_basis_formula_sat_atlas : ST12FullBasisFormulaSATPackage :=
  ⟨@st12_fact2_1_b2_to_st, @st12_fact2_2_irredundant_linear, @st12_lemma2_3_mlin_sat,
   @st12_contracted_tree_invariant, @st12_lemma2_9_mlin_andor_gt_xor,
   @st12_e3_lemma29_induction_refutation, @st12_fact2_4_merge_xor, @st12_bernoulli_rat_ge_one,
   @st12_e1_bernoulli_refutation, @st12_obs2_5_single_var_shrink,
   @st12_obs2_6_kill_sibling_shrink, @st12_obs2_7_shared_var_shrink,
   @st12_e2_obs27_k1_refutation, @st12_case3b_k_ge_two, @st12_fact2_10_heavy_and_lowfreq,
   @st12_p2_e7_lemma28_n1_refutation, @st12_lemma2_8_branching_cases,
   @st12_chernoff_mgf_identity, @st12_chernoff_bad_cube_le, @st12_chernoff_bad_exp_le,
   @st12_p2_e8_block_sizing_refutation, @st12_e4_missing_beta_refutation,
   @st12_fact3_2_bernoulli_telescope, @st12_lemma3_1_product_tail, @st12_xor_prefix_balance,
   @st12_evalFormula_sound_complete, @st12_lemma3_3_beta_step_shrink,
   @st12_lemma3_4_uniform_indep, @st12_lemma3_5_depth_d_shrink, @st12_lemma3_6_good_depth_d,
   @st12_theorem1_1_sat_time_nat, @st12_theorem1_1_sat_time_real, @st12_theorem1_1_b2form_sat,
   @st12_deep_leaf_measure_bound, @st12_fact4_4_case0_subcube_corr,
   @st12_fact4_5_case1_affine_corr, @st12_theorem1_2_affine_extractor_corr,
   @st12_theorem1_2_b2form_affine_extractor_corr, @st12_e6_mgf_base_lt_one,
   @st12_exists_affine_extractor_exp_err, @st12_theorem1_2_unconditional_hard_fn,
   @st12_transcends_ck14_25n_ceiling⟩

/-! ## Section 2: Live `FMP82` / `GPT22` / `CK14` Interoperability Bridge -/

/-- **Live `FMP82` / `GPT22` / `CK14` Bridge (`st12_fmp82_gpt22_ck14_bridge`):**
Connects full-basis `FMP82FullBasisFormulaCore.B2Form` SAT (`Theorem 1.1`), explicit quadratic-trace
affine extractors (`GPT22DirectionalAffineExtractorCore.gpt22_lemma14_quad_trace_extractor`),
0-BB arbitrary-linear-density affine-extractor existence (`st12_exists_affine_extractor_exp_err`),
universal average-case correlation (`Theorem 1.2`), and explicit transcendence of
`CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr`'s `s < 2.5 n` ceiling for every
`c₀ ≥ 3`. -/
theorem st12_fmp82_gpt22_ck14_bridge :
    type_of% @st12_fact2_1_b2_to_st ∧
    type_of% @st12_theorem1_1_b2form_sat ∧
    type_of% @PNP.GPT22DirectionalAffineExtractorCore.gpt22_lemma14_quad_trace_extractor ∧
    type_of% @st12_theorem1_2_b2form_affine_extractor_corr ∧
    type_of% @st12_exists_affine_extractor_exp_err ∧
    type_of% @PNP.CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr ∧
    type_of% @st12_transcends_ck14_25n_ceiling :=
  ⟨@st12_fact2_1_b2_to_st, @st12_theorem1_1_b2form_sat,
   @PNP.GPT22DirectionalAffineExtractorCore.gpt22_lemma14_quad_trace_extractor,
   @st12_theorem1_2_b2form_affine_extractor_corr, @st12_exists_affine_extractor_exp_err,
   @PNP.CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr,
   @st12_transcends_ck14_25n_ceiling⟩

/-! ## Section 3: Kernel-Checked `decide` Witnesses & Clocked `Type 0` `BMPolyTimeFn` Deciders -/

/-- Concrete `n = 6` `B2Form` witness `(x₀ ⊕ x₁) ∧ ((x₂ ⊕ x₃) ∧ (x₄ ⊕ x₅))` with `3` maximal
linear nodes (`Fact 4.5` Case 1 witness: `4 * 3 < 3 * 6`). -/
def st12WitnessB2Form6 : B2Form 6 :=
  .gate and
    (.gate xor (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
    (.gate and
      (.gate xor (.var ⟨2, by decide⟩) (.var ⟨3, by decide⟩))
      (.gate xor (.var ⟨4, by decide⟩) (.var ⟨5, by decide⟩)))

/-- Concrete `n = 4` `B2Form` witness `(x₀ ↔ x₁) ∧ (x₂ ⊕ x₃)` exercising full-basis `B_2` `XNOR`
conversion (`Fact 2.1`) and `EvalFormula` SAT solving. -/
def st12WitnessB2Form4 : B2Form 4 :=
  .gate and
    (.gate (fun a b => a == b) (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
    (.gate xor (.var ⟨2, by decide⟩) (.var ⟨3, by decide⟩))

private def bitOfNat (m k : Nat) : Bool := (m / 2 ^ k) % 2 == 1

private def assign6OfNat (m : Nat) : Fin 6 → Bool := fun i => bitOfNat m i.val

private def assign4OfNat (m : Nat) : Fin 4 → Bool := fun i => bitOfNat m i.val

private def fiberCount6 (u0 u1 u2 : Bool) : Nat :=
  ((List.range 64).filter fun m =>
    let x := assign6OfNat m
    (xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) == u0) &&
    (xor (x ⟨2, by decide⟩) (x ⟨3, by decide⟩) == u1) &&
    (xor (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) == u2)).length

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

private def witness6Leaf (acc : Nat) : Bool :=
  (ofB2Form st12WitnessB2Form6).eval (assign6OfNat acc)

private def witness4Leaf (acc : Nat) : Bool :=
  (ofB2Form st12WitnessB2Form4).eval (assign4OfNat acc)

/-- Constructive `Type 0` Boolean decider evaluating `st12WitnessB2Form6` on `6`-bit words. -/
def st12ParityAnd6Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval witness6Leaf 0 6 0 w

/-- Constructive `Type 0` Boolean decider evaluating `st12WitnessB2Form4` on `4`-bit words. -/
def st12XnorXor4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval witness4Leaf 0 4 0 w

/-- Concrete kernel-checked `decide` witnesses and all `[ST12-E1..E4, E6, P2-E7..E8]` refutations:
- Exact `ofB2Form`, `simplify`, `mlinCount`, `solveByMlin`, and `evalFormula` executions on
  `st12WitnessB2Form6` and `st12WitnessB2Form4`;
- Concrete `n = 6` `Fact 4.5` Case-1 affine partition witness: all `8` fibers `u ∈ {0, 1}^3` of
  the `3` maximal linear nodes `x₀ ⊕ x₁, x₂ ⊕ x₃, x₄ ⊕ x₅` have exact cardinality `8` (`8 × 8 = 64`);
- Pure-`Nat` Chernoff constant `27 ^ 18 * 8 ≤ 32 ^ 18` and `[ST12-E6]` base `3125 < 3456`;
- Concrete `Type 0` word evaluations on `st12ParityAnd6Word` and `st12XnorXor4Word`;
- All manuscript-errata refutations `[ST12-E1..E4, E6, P2-E7..E8]`. -/
theorem st12_type0_and_decide_witnesses_exact :
    ((ofB2Form st12WitnessB2Form6).leafSize = 6 ∧
      (ofB2Form st12WitnessB2Form6).mlinCount = 3 ∧
      4 * (ofB2Form st12WitnessB2Form6).mlinCount < 3 * 6 ∧
      (solveByMlin (ofB2Form st12WitnessB2Form6)).isSome = true ∧
      (evalFormula (ofB2Form st12WitnessB2Form6)).isSome = true) ∧
    ((ofB2Form st12WitnessB2Form4).leafSize = 4 ∧
      (simplify (ofB2Form st12WitnessB2Form4)).leafSize = 4 ∧
      (evalFormula (ofB2Form st12WitnessB2Form4)).isSome = true ∧
      (ofB2Form st12WitnessB2Form4).eval (assign4OfNat 4) = true ∧
      (ofB2Form st12WitnessB2Form4).eval (fun _ => false) = false) ∧
    (fiberCount6 false false false = 8 ∧ fiberCount6 false false true = 8 ∧
      fiberCount6 false true false = 8 ∧ fiberCount6 false true true = 8 ∧
      fiberCount6 true false false = 8 ∧ fiberCount6 true false true = 8 ∧
      fiberCount6 true true false = 8 ∧ fiberCount6 true true true = 8) ∧
    (27 ^ 18 * 8 ≤ 32 ^ 18 ∧ 3125 < 3456) ∧
    (st12ParityAnd6Word [false, true, false, true, false, true] = true ∧
      st12ParityAnd6Word [false, false, false, true, false, true] = false ∧
      st12XnorXor4Word [false, true, false, false] = true ∧
      st12XnorXor4Word [false, false, false, false] = false) ∧
    type_of% @st12_e1_bernoulli_refutation ∧
    type_of% @st12_e2_obs27_k1_refutation ∧
    type_of% @st12_e3_lemma29_induction_refutation ∧
    type_of% @st12_p2_e7_lemma28_n1_refutation ∧
    type_of% @st12_e4_missing_beta_refutation ∧
    type_of% @st12_p2_e8_block_sizing_refutation ∧
    type_of% @st12_e6_mgf_base_lt_one :=
  ⟨⟨by decide, by decide, by decide,
    (st12_lemma2_3_mlin_sat _).2.1 ⟨assign6OfNat 21, by decide⟩,
    (st12_evalFormula_sound_complete _).2 ⟨assign6OfNat 21, by decide⟩⟩,
   ⟨by decide, by decide,
    (st12_evalFormula_sound_complete _).2 ⟨assign4OfNat 4, by decide⟩,
    by decide, by decide⟩,
   by decide, by decide, by decide,
   @st12_e1_bernoulli_refutation, @st12_e2_obs27_k1_refutation,
   @st12_e3_lemma29_induction_refutation, @st12_p2_e7_lemma28_n1_refutation,
   @st12_e4_missing_beta_refutation, @st12_p2_e8_block_sizing_refutation,
   @st12_e6_mgf_base_lt_one⟩

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`st12ParityAnd6Word` and `st12XnorXor4Word` via `HeytingFPBinaryBridge` (pure `BinaryMachine`). -/
theorem st12_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [st12ParityAnd6Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [st12ParityAnd6Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [st12ParityAnd6Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [st12XnorXor4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [st12XnorXor4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [st12XnorXor4Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [st12ParityAnd6Word w]) :=
    core_bitTreeEval witness6Leaf 0 6 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [st12XnorXor4Word w]) :=
    core_bitTreeEval witness4Leaf 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `SetoTamaki12` + `FMP82`/`GPT22`/`CK14` + `Type 0` + Peano-Free 4-Barriers:**
Combines `ST12FullBasisFormulaSATPackage`, the live `FMP82`/`GPT22`/`CK14` bridge, `Type 0`
clocked `BinaryMachine` deciders and `decide` witnesses, `HeytingFPBinaryBridge`,
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem st12_type0_and_peano_free_barriers_bridge :
    ST12FullBasisFormulaSATPackage ∧
    type_of% @st12_fmp82_gpt22_ck14_bridge ∧
    type_of% @st12_type0_and_decide_witnesses_exact ∧
    type_of% @st12_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨st12_full_basis_formula_sat_atlas, st12_fmp82_gpt22_ck14_bridge,
   st12_type0_and_decide_witnesses_exact, st12_type0_words_clocked_polytime,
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

/-- **Isolated Peano-Consistent Capstone (`st12_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Seto–Tamaki (`2012/2013`) full-basis `B_2`-formula formalization
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`ST12FullBasisFormulaSATPackage` and all Peano-free bridges with `hl25_grand_barrier_synthesis`
and `four_barrier_and_escape_route_synthesis`. -/
theorem st12_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ST12FullBasisFormulaSATPackage ∧
    type_of% @st12_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨st12_full_basis_formula_sat_atlas, st12_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ST12FullBasisFormulaSATAtlas
