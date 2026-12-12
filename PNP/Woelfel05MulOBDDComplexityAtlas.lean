/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Woelfel05UniversalHashSpreadCore
import PNP.Woelfel05MulOBDDLowerBoundTheorem
import PNP.Woelfel05MulOBDDUpperBoundTheorem
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.ROBDDCanonicityBryant86Atlas
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Order-Independent OBDD Complexity of Integer Multiplication (`Woelfel05`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, pure `BinaryMachine`) for Philipp
Woelfel, *"New Bounds on the OBDD-Size of Integer Multiplication via Universal Hashing"*
(*ECCC TR00-046*, 2000; *STACS 2001*, LNCS 2010, `doi:10.1007/3-540-44693-1_49`; *Journal of
Computer and System Sciences* 71(4):520–534, 2005, `doi:10.1016/j.jcss.2005.05.004`):

1. **`Woelfel05MulOBDDComplexityPackage` & `woelfel05_mul_obdd_complexity_atlas`:**
   Unites the zero-black-box modular-arithmetic proof of multiplicative universal hashing
   (`Theorem 3`), universal-hash image spread (`Lemma 1`), unified odd-`z` additive-free spread
   (`Lemma 2`, `[W05-E1]`), `k ≥ 2` carry isolation (`Eq. (3)`), non-constant cut-width induction
   (`2 * |S| + 1`, `[W05-E3]`), fixed-multiplicand lower bound `2 ^ (n / 2) / 192 + 1`
   (`Theorem 4`), middle-bit lower bound `2 ^ (n / 2) / 96` (`Theorem 1`), all-bit lower bounds
   `2 ^ (k / 2) / 96` (`Corollary 1a/1b`, `[W05-E4]`), direct constructive `OBDDWithOrder` upper
   bounds `27 * G.size ^ 3 ≤ 343 * 2 ^ (4 * n)` (`Theorem 2`) and `G.size ≤ 3 * 2 ^ ((n + 1) / 2)`
   (`Theorem 5`, `[W05-E5]`), and all manuscript-errata refutations `[W05-E0..E2]`.
2. **Live `Bryant86` / `ROBDDCanonicityBryant86Atlas` Scope-Closure Bridge:**
   Directly closes the integer-multiplication order-independent OBDD scope boundary recorded in
   `PNP.ROBDDCanonicityBryant86Atlas` (`doi:10.1109/tc.1986.1676819`), improving Bryant's (`1991`)
   `2 ^ (n / 8)` exponent by a factor of `4` to `2 ^ (n / 2) / 96`, and connecting directly to
   `Bryant86OrderingSeparationTheorem` (`bryant86_good_order_linear`, `bryant91_hwb_exp_lb`,
   `bryant86_order_independent_exp_lb`) and `dfa_state_count_ge_distinct_cofactors`.
3. **Constructive `Type 0` Clocked `BinaryMachine` Deciders, `decide` Witnesses, & 4 Barriers:**
   Kernel-checked `decide` witnesses for `n = 2, 3, 4` constructive OBDDs and `[W05-E0..E2]`
   refutations, clocked `BMPolyTimeFn` evaluation (`HeytingFPBinaryBridge`), Peano-free 4-barriers,
   and an isolated Peano-consistent grand capstone.
-/

set_option autoImplicit false

namespace PNP.Woelfel05MulOBDDComplexityAtlas

open PNP.Bryant86OBDDCore
open PNP.Woelfel05UniversalHashSpreadCore
open PNP.Woelfel05MulOBDDLowerBoundTheorem
open PNP.Woelfel05MulOBDDUpperBoundTheorem

/-! ## Section 1: Unified `Woelfel05` Package & Atlas Capstone -/

/-- Complete zero-black-box formalized package of Woelfel (`ECCC TR00-046` / *STACS 2001* /
*JCSS 2005*), uniting `Theorems 1–5`, `Lemmas 1–2`, `Corollary 1a/1b`, exact carry isolation
(`Eq. (3)`), non-constant cut-width lower bounds, direct constructive `OBDDWithOrder` upper
bounds, and all `[W05-E0..E2]` refutation theorems. -/
structure Woelfel05MulOBDDComplexityPackage : Prop where
  theorem3_mulHash_universal : type_of% @woelfel05_theorem3_mulHash_universal
  e0_no_add_not_universal : type_of% @woelfel05_e0_no_add_not_universal
  lemma1_nat : type_of% @woelfel05_lemma1_nat.{0, 0, 0}
  lemma1_rat : type_of% @woelfel05_lemma1_rat.{0, 0, 0}
  e1_even_z_refutation : type_of% @woelfel05_e1_even_z_refutation
  odd_z_div_two_repair : type_of% @mulHashNoAdd_eq_div_two_of_odd
  lemma2_nat : type_of% @woelfel05_lemma2_nat
  lemma2_rat : type_of% @woelfel05_lemma2_rat
  bddRestrict_mulBit_bridge : type_of% @bddRestrict_mulBit_eval
  obdd_nonconst_size_ge_three : type_of% @obdd_sinks_and_size_of_nonconst
  e3_nonconst_cut_width_lb : type_of% @obdd_size_ge_two_mul_nonconst_cofactors_add_one
  exact_restrictSubOBDD : type_of% @exists_restrictSubOBDD
  eq3_carry_isolation : type_of% @woelfel05_eq3_carry_isolation
  e2_k1_carry_refutation : type_of% @woelfel05_e2_k1_carry_refutation
  e2_zero_Nprime_refutation : type_of% @woelfel05_e2_zero_Nprime_refutation
  theorem4_mulFixed_obdd_lb : type_of% @woelfel05_theorem4_mulFixed_obdd_lb
  theorem1_mul_obdd_lb : type_of% @woelfel05_theorem1_mul_obdd_lb
  corollary1_low_bit_obdd_lb : type_of% @woelfel05_corollary1_low_bit_obdd_lb
  corollary1_high_bit_obdd_lb : type_of% @woelfel05_corollary1_high_bit_obdd_lb
  theorem5_mulFixed_obdd_ub : type_of% @woelfel05_theorem5_mulFixed_obdd_ub
  theorem2_mul_obdd_ub : type_of% @woelfel05_theorem2_mul_obdd_ub
  cubed_size_bound : type_of% @cubed_size_bound_aux

/-- Master witness of `Woelfel05MulOBDDComplexityPackage` using standard Lean axioms only. -/
theorem woelfel05_mul_obdd_complexity_atlas : Woelfel05MulOBDDComplexityPackage :=
  ⟨@woelfel05_theorem3_mulHash_universal, @woelfel05_e0_no_add_not_universal,
   @woelfel05_lemma1_nat.{0, 0, 0}, @woelfel05_lemma1_rat.{0, 0, 0}, @woelfel05_e1_even_z_refutation,
   @mulHashNoAdd_eq_div_two_of_odd, @woelfel05_lemma2_nat, @woelfel05_lemma2_rat,
   @bddRestrict_mulBit_eval, @obdd_sinks_and_size_of_nonconst,
   @obdd_size_ge_two_mul_nonconst_cofactors_add_one, @exists_restrictSubOBDD,
   @woelfel05_eq3_carry_isolation, @woelfel05_e2_k1_carry_refutation,
   @woelfel05_e2_zero_Nprime_refutation, @woelfel05_theorem4_mulFixed_obdd_lb,
   @woelfel05_theorem1_mul_obdd_lb, @woelfel05_corollary1_low_bit_obdd_lb,
   @woelfel05_corollary1_high_bit_obdd_lb, @woelfel05_theorem5_mulFixed_obdd_ub,
   @woelfel05_theorem2_mul_obdd_ub, @cubed_size_bound_aux⟩

/-- **Tight Fixed-Multiplicand Matching Sandwich (`Theorems 4 & 5`):**
For every `n ≥ 1`, there is a fixed ordering (`Equiv.refl (Fin n)`) giving `≤ 3 * 2 ^ ((n + 1) / 2)`
OBDD size for EVERY multiplier `a`, whereas for EVERY variable ordering `π` there exists `a < 2 ^ n`
requiring `≥ 2 ^ (n / 2) / 192 + 1` nodes (tight up to constant factor). -/
theorem woelfel05_fixed_mul_tight_sandwich {n : Nat} (hn : 1 ≤ n) :
    (∀ a : Nat,
      let G := fixedMulOBDD n a hn
      WellOrdered G.order G.bdd ∧
      (∀ y, evalOBDD G.bdd y = mulFixed (n - 1) n a y) ∧
      G.bdd.size ≤ 3 * 2 ^ ((n + 1) / 2)) ∧
    (∀ π : Equiv.Perm (Fin n), ∃ a < 2 ^ n,
      ∀ G : OBDD n, WellOrdered π G → (∀ x, evalOBDD G x = mulFixed (n - 1) n a x) →
        2 ^ (n / 2) ≤ 192 * (G.size - 1) ∧ 2 ^ (n / 2) / 192 + 1 ≤ G.size) :=
  ⟨fun a => woelfel05_theorem5_mulFixed_obdd_ub hn a,
   fun π => woelfel05_theorem4_mulFixed_obdd_lb hn π⟩

/-- **Two-Input Middle-Bit Multiplication OBDD Sandwich (`Theorems 1 & 2`):**
For every `n ≥ 1`, `MUL_{n-1,n}` admits an explicit `WellOrdered` OBDD of size satisfying
`27 * G.size ^ 3 ≤ 343 * 2 ^ (4 * n)`, while EVERY `WellOrdered` OBDD under EVERY variable ordering
requires `2 ^ (n / 2) ≤ 96 * G.size`. -/
theorem woelfel05_mul_middle_bit_sandwich {n : Nat} (hn : 1 ≤ n) :
    (let G := mulOBDD n hn;
      WellOrdered G.order G.bdd ∧
      (∀ z, evalOBDD G.bdd z = mulBit (n - 1) n z) ∧
      27 * G.bdd.size ^ 3 ≤ 343 * 2 ^ (4 * n)) ∧
    (∀ (π : Equiv.Perm (Fin (2 * n))) (G : OBDD (2 * n)),
      WellOrdered π G → (∀ z, evalOBDD G z = mulBit (n - 1) n z) →
        2 ^ (n / 2) ≤ 96 * G.size ∧ 2 ^ (n / 2) / 96 ≤ G.size) :=
  ⟨woelfel05_theorem2_mul_obdd_ub hn,
   fun π G hwo hev => woelfel05_theorem1_mul_obdd_lb hn π G hwo hev⟩

/-! ## Section 2: `Bryant86` / `ROBDDCanonicityBryant86Atlas` Scope-Closure Bridge -/

/-- **`Bryant86` / `ROBDDCanonicityBryant86Atlas` Integer-Multiplication Scope-Closure Bridge:**
Directly closes the integer-multiplication order-independent OBDD scope boundary recorded in
`PNP.ROBDDCanonicityBryant86Atlas`, uniting Bryant's (`1986`, `doi:10.1109/tc.1986.1676819`)
canonicity, `APPLY`/`RESTRICT`, ordering separation (`bryant86_good_order_linear`), `HWB`
order-independent bounds (`bryant91_hwb_exp_lb`, `bryant86_order_independent_exp_lb`), and
Myhill–Nerode DFA bridge (`dfa_state_count_ge_distinct_cofactors`) with Woelfel's (`2005`)
`2 ^ (n / 2) / 96` middle-bit and all-bit lower bounds and direct `(7/3) * 2 ^ (4n/3)` /
`3 * 2 ^ ⌈n/2⌉` constructive upper bounds. -/
theorem woelfel05_bryant86_scope_closure_bridge :
    type_of% @PNP.Bryant86CanonicityAndApplyCore.bryant86_robdd_canonicity ∧
    type_of% @PNP.Bryant86CanonicityAndApplyCore.bddRestrict_eval ∧
    type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant86_good_order_linear ∧
    type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_exp_lb ∧
    type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant86_order_independent_exp_lb ∧
    type_of% @PNP.ROBDDCanonicityBryant86Atlas.dfa_state_count_ge_distinct_cofactors ∧
    type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis ∧
    type_of% @woelfel05_theorem1_mul_obdd_lb ∧
    type_of% @woelfel05_theorem2_mul_obdd_ub ∧
    type_of% @woelfel05_corollary1_low_bit_obdd_lb ∧
    type_of% @woelfel05_corollary1_high_bit_obdd_lb ∧
    type_of% @woelfel05_fixed_mul_tight_sandwich :=
  ⟨@PNP.Bryant86CanonicityAndApplyCore.bryant86_robdd_canonicity,
   @PNP.Bryant86CanonicityAndApplyCore.bddRestrict_eval,
   @PNP.Bryant86OrderingSeparationTheorem.bryant86_good_order_linear,
   @PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_exp_lb,
   @PNP.Bryant86OrderingSeparationTheorem.bryant86_order_independent_exp_lb,
   @PNP.ROBDDCanonicityBryant86Atlas.dfa_state_count_ge_distinct_cofactors,
   @PNP.ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis,
   @woelfel05_theorem1_mul_obdd_lb, @woelfel05_theorem2_mul_obdd_ub,
   @woelfel05_corollary1_low_bit_obdd_lb, @woelfel05_corollary1_high_bit_obdd_lb,
   @woelfel05_fixed_mul_tight_sandwich⟩

/-! ## Section 3: Kernel-Checked `decide` Witnesses & Clocked `Type 0` `BMPolyTimeFn` Deciders -/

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

private def mulMid3Leaf (acc : Nat) : Bool :=
  let x := acc / 8
  let y := acc % 8
  natBit (x * y) 2

private def mulFixed11n4Leaf (acc : Nat) : Bool :=
  natBit (11 * acc) 3

/-- Constructive `Type 0` Boolean decider on `6`-bit words `[x2, x1, x0, y2, y1, y0]` deciding
middle-bit multiplication `MUL_{2, 3}(x, y) = [x * y]_2`. -/
def woelfel05MulMid3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mulMid3Leaf 0 6 0 w

/-- Constructive `Type 0` Boolean decider on `4`-bit words `[y3, y2, y1, y0]` deciding
fixed-multiplicand middle-bit multiplication `MUL^{11}_{3, 4}(y) = [11 * y]_3`. -/
def woelfel05MulFixed11n4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mulFixed11n4Leaf 0 4 0 w

/-- Concrete kernel-checked `decide` witnesses for `Woelfel05`:
- Constructive `mulOBDD` (`n = 2, 3, 4`) and `fixedMulOBDD` (`n = 2, 3, 4`) exact sizes and
  executable `wellOrderedBool` checks;
- Concrete `evalOBDD` evaluations on `mulOBDD 2`, `mulOBDD 3`, and `fixedMulOBDD 4 11`;
- Exact `Type 0` word evaluations on `woelfel05MulMid3Word` (`3 * 5 = 15`, bit `2` = `true`;
  `3 * 3 = 9`, bit `2` = `false`) and `woelfel05MulFixed11n4Word` (`11 * 1 = 11`, bit `3` = `true`;
  `11 * 2 = 22`, bit `3` = `false`);
- All `[W05-E0..E2]` manuscript-errata refutation theorems. -/
theorem woelfel05_type0_and_decide_witnesses_exact :
    ((mulOBDD 2 (by decide)).bdd.size = 13 ∧
      (mulOBDD 3 (by decide)).bdd.size = 37 ∧
      (mulOBDD 4 (by decide)).bdd.size = 85 ∧
      wellOrderedBool (mulOBDD 2 (by decide)).order (mulOBDD 2 (by decide)).bdd = true ∧
      wellOrderedBool (mulOBDD 3 (by decide)).order (mulOBDD 3 (by decide)).bdd = true) ∧
    ((fixedMulOBDD 2 3 (by decide)).bdd.size = 5 ∧
      (fixedMulOBDD 3 5 (by decide)).bdd.size = 7 ∧
      (fixedMulOBDD 4 11 (by decide)).bdd.size = 11 ∧
      wellOrderedBool (fixedMulOBDD 4 11 (by decide)).order
        (fixedMulOBDD 4 11 (by decide)).bdd = true) ∧
    (evalOBDD (mulOBDD 2 (by decide)).bdd (fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 3)) = true ∧
      evalOBDD (mulOBDD 2 (by decide)).bdd (fun i => decide (i.val = 0 ∨ i.val = 2)) = false ∧
      evalOBDD (fixedMulOBDD 4 11 (by decide)).bdd (fun i => decide (i.val = 0)) = true ∧
      evalOBDD (fixedMulOBDD 4 11 (by decide)).bdd (fun i => decide (i.val = 1)) = false) ∧
    (woelfel05MulMid3Word [false, true, true, true, false, true] = true ∧
      woelfel05MulMid3Word [false, true, true, false, true, true] = false ∧
      woelfel05MulFixed11n4Word [false, false, false, true] = true ∧
      woelfel05MulFixed11n4Word [false, false, true, false] = false) ∧
    type_of% @woelfel05_e0_no_add_not_universal ∧
    type_of% @woelfel05_e1_even_z_refutation ∧
    type_of% @woelfel05_e2_k1_carry_refutation ∧
    type_of% @woelfel05_e2_zero_Nprime_refutation :=
  ⟨by decide, by decide, by decide, by decide,
   @woelfel05_e0_no_add_not_universal, @woelfel05_e1_even_z_refutation,
   @woelfel05_e2_k1_carry_refutation, @woelfel05_e2_zero_Nprime_refutation⟩

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`woelfel05MulMid3Word` and `woelfel05MulFixed11n4Word` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem woelfel05_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [woelfel05MulMid3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [woelfel05MulMid3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [woelfel05MulMid3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [woelfel05MulFixed11n4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [woelfel05MulFixed11n4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [woelfel05MulFixed11n4Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [woelfel05MulMid3Word w]) :=
    core_bitTreeEval mulMid3Leaf 0 6 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [woelfel05MulFixed11n4Word w]) :=
    core_bitTreeEval mulFixed11n4Leaf 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `Woelfel05` + `Bryant86` Bridge + `Type 0` + Peano-Free 4-Barriers:**
Combines `Woelfel05MulOBDDComplexityPackage`, the `Bryant86` scope-closure bridge, `Type 0` clocked
`BinaryMachine` deciders and `decide` witnesses, `HeytingFPBinaryBridge`, `AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `HL25DecisionTreeAndSmallBiasBarrier`, and
choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem woelfel05_type0_and_peano_free_barriers_bridge :
    Woelfel05MulOBDDComplexityPackage ∧
    type_of% @woelfel05_bryant86_scope_closure_bridge ∧
    type_of% @woelfel05_type0_and_decide_witnesses_exact ∧
    type_of% @woelfel05_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨woelfel05_mul_obdd_complexity_atlas, woelfel05_bryant86_scope_closure_bridge,
   woelfel05_type0_and_decide_witnesses_exact, woelfel05_type0_words_clocked_polytime,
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

/-- **Isolated Peano-Consistent Capstone (`woelfel05_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Woelfel (`2005`) integer-multiplication OBDD formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`Woelfel05MulOBDDComplexityPackage`, `ROBDDCanonicityBryant86Atlas.bryant86_grand_atlas_capstone`,
and all Peano-free bridges with `hl25_grand_barrier_synthesis` and
`four_barrier_and_escape_route_synthesis`. -/
theorem woelfel05_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Woelfel05MulOBDDComplexityPackage ∧
    type_of% @woelfel05_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.ROBDDCanonicityBryant86Atlas.bryant86_grand_atlas_capstone ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨woelfel05_mul_obdd_complexity_atlas, woelfel05_type0_and_peano_free_barriers_bridge,
   @PNP.ROBDDCanonicityBryant86Atlas.bryant86_grand_atlas_capstone,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Woelfel05MulOBDDComplexityAtlas
