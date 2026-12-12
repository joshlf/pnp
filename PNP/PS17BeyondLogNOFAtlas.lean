/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PS17CylinderAndGIPCore
import PNP.PS17BeyondLogDisjCore
import PNP.PS17BeyondLogDisjTheorem
import PNP.PS17Mod3EisensteinTheorem
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HHL20SignRankVsDiscrepancyAtlas

/-!
# Atlas: Beyond-`log n` Multiparty NOF Complexity (`PS17`)

This atlas synthesizes the four-module formalization of Vladimir V. Podolskii and Alexander A.
Sherstov, *"Inner Product and Set Disjointness: Beyond Logarithmically Many Parties"*
(ECCC Report No. 184, 2017, `https://eccc.weizmann.ac.il/report/2017/184/`;
*ACM Transactions on Computation Theory* 12(4):24, 2020, `https://doi.org/10.1145/3428671`),
verified in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero direct `Mathlib` imports in this synthesis layer.

## Architecture

1. `PNP.PS17CylinderAndGIPCore`: develops active-speaker `min(cost, k)`-cylinder-intersection
   decomposition (`nofLeaves_are_minCost_lCylPreds`), the partial-function randomized discrepancy
   lower bound (`nof_rand_l_discrepancy_lb`), algebraic binomial tail `Eq. (2.1)`
   (`binomLe_le_three_mul_div_pow`), complex box-norm inequality `Fact A.1`
   (`fact_A1_complex_box_norm`, `fact_A1_complex_expect`), simultaneous NOF protocol machinery
   (`SimNOFProtocol`, `SimRandNOFProtocol`), and tight beyond-`log n` bounds for Generalized Inner
   Product `GIP_{n,k}` (`Thms 3.3–3.5`: `ps17_gip_l_discrepancy_ub`, `ps17_gip_rand_nof_lb`, and
   simultaneous Grolmusz upper bound `ps17_gip_simultaneous_ub`).
2. `PNP.PS17BeyondLogDisjCore` & `PNP.PS17BeyondLogDisjTheorem`: establish binomial inverse moments
   (`Fact 2.1`), hybrid `L₁` continuity across `ℓ`-cylinder intersections (`Prop 2.7`), partial
   univariate `AND` approximate degree `Ω(√n)` (`Thm 2.2`), `σ_{n,k,ℓ}` discrepancy (`Thms 4.2–4.3`),
   composed `UDISJ` degree-to-NOF reduction (`Thm 4.5`), repaired `[PS17-E1]` lower bounds for
   `UDISJ_{n,k}` and `DISJ_{n,k}` (`Thm 4.6`: `Θ(⌈log n / log(1 + k / log n)⌉ + 1)`), and matching
   simultaneous upper bound (`Thm 4.8`).
3. `PNP.PS17Mod3EisensteinTheorem`: builds the Eisenstein ring embedding `ℤ[ω] → ℂ`, lifts
   `Fact A.1` to complex exponential sums for `MOD_3 ∘ XOR` (`Lemma 5.1`, `Lemma 5.2`), proves the
   player-count-independent `(1 / 3) log₂ n - 1 / 3` lower bound (`Thm 5.3`), constructs the
   matching degree-`(k - 1)` `ZMod 3` simultaneous `O(log n + 1)` upper bound (`Thm 5.4`,
   `[PS17-E2]`, `n ≥ 1`, `k ≥ 2`, `k ≥ log₂ n`), verifies `k = 1` impossibility
   (`mod3Xor_one_party_impossible`), and derives unconditional two-party `∉ InBPPcc` separations for
   `GIP_{n,2}`, `DISJ_{n,2}`, and `MOD_3 ∘ XOR_{n,2}`.
4. `PNP.PS17BeyondLogNOFAtlas` (this module): verifies concrete kernel `decide` witnesses, bundles
   all core and theorem modules into `PS17BeyondLogNOFAtlasPackage` (`ps17_beyond_log_nof_grand_atlas`),
   provides a constructive `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` evaluator for
   `disjPS17 2 2`, connects Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single final capstone
   `ps17_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.PS17BeyondLogNOFAtlas

open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.CommunicationComplexityClassesCore
open PNP.PS17CylinderAndGIPCore
open PNP.PS17BeyondLogDisjCore
open PNP.PS17BeyondLogDisjTheorem
open PNP.PS17Mod3EisensteinTheorem

/-! ## Section 1: Concrete Kernel Witnesses & Master PS17 Theorem Package -/

/-- **Concrete Kernel-Checked Witnesses (`concrete_ps17_witnesses`):**
Verifies exact evaluations of `gip 2 2`, `disjPS17 2 2`, `udisjPS17 2 2`, `mod3Xor 2 2`, the
binomial threshold `binomLe 4 2 = 11`, and the `ZMod 3` Eisenstein character `eisensteinCharZMod3`. -/
theorem concrete_ps17_witnesses :
    gip 2 2 ![fun i => if i.val = 0 then true else false,
              fun i => if i.val = 0 then true else false] = true ∧
    gip 2 2 ![fun _ => true, fun _ => true] = false ∧
    disjPS17 2 2 ![fun _ => false, fun _ => true] = true ∧
    disjPS17 2 2 ![fun _ => true, fun i => if i.val = 0 then true else false] = false ∧
    udisjPS17 2 2 ![fun _ => true, fun _ => true] = none ∧
    udisjPS17 2 2 ![fun _ => true, fun i => if i.val = 0 then true else false] = some false ∧
    mod3Xor 2 2 ![fun _ => false, fun _ => false] = true ∧
    mod3Xor 2 2 ![fun _ => true, fun _ => false] = false ∧
    binomLe 4 2 = 11 ∧
    eisensteinCharZMod3 0 = ⟨1, 0⟩ ∧
    eisensteinCharZMod3 1 = ⟨0, 1⟩ ∧
    eisensteinCharZMod3 2 = ⟨-1, -1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering all definitions, lemmas, repairs (`[PS17-E1..E4]`), and main
theorems across the four `PS17` modules (`https://doi.org/10.1145/3428671`). -/
structure PS17BeyondLogNOFAtlasPackage : Prop where
  -- Active-speaker `min(cost, k)`-cylinder decomposition on deterministic NOF leaves.
  active_speaker_minCost_cyls : type_of% @nofLeaves_are_minCost_lCylPreds
  -- Generalized partial-function randomized NOF `ℓ`-discrepancy lower bound.
  rand_partial_l_discrepancy_lb : type_of% @nof_rand_l_discrepancy_lb
  -- Algebraic `Eq. (2.1)` binomial bound `C(k, ≤ l) · l^l ≤ (3k)^l`.
  binomLe_bound_eq_2_1 : type_of% @binomLe_le_three_mul_div_pow
  -- Complex box-norm inequality `Fact A.1`.
  complex_fact_A1 : type_of% @fact_A1_complex_box_norm
  -- Probabilistic expectation corollary of `Fact A.1`.
  complex_fact_A1_expect : type_of% @fact_A1_complex_expect
  -- `GIP_{n,k}` discrepancy upper bound under `υ_{n,k,ℓ}` (`Theorem 3.3`).
  gip_l_discrepancy_ub : type_of% @ps17_gip_l_discrepancy_ub
  -- Exponential `GIP_{n,k}` lower bound (`Theorem 3.4`).
  gip_rand_nof_exp_lb : type_of% @ps17_gip_rand_nof_exp_lb
  -- Tight beyond-`log n` `GIP_{n,k}` lower bound (`Theorem 3.4`, `Eq. (3.6)`).
  gip_rand_nof_lb : type_of% @ps17_gip_rand_nof_lb
  -- Matching simultaneous `GIP_{n,k}` Grolmusz upper bound (`Theorem 3.5`).
  gip_simultaneous_ub : type_of% @ps17_gip_simultaneous_ub
  -- Binomial inverse moment `(2.2)` (`Fact 2.1`).
  fact_2_1_inv_sub : type_of% @ps17_fact2_1_inv_sub
  -- Binomial inverse moment `(2.3)` (`Fact 2.1`).
  fact_2_1_inv_succ : type_of% @ps17_fact2_1_inv_succ
  -- Binomial absolute deviation `(2.4)` (`Fact 2.1`).
  fact_2_1_abs_dev : type_of% @ps17_fact2_1_abs_dev
  -- Hybrid `L₁` continuity across `ℓ`-cylinder intersections (`Proposition 2.7`).
  discrepancy_l1_continuity : type_of% @ps17_discrepancy_l1_continuity_L
  -- Partial univariate `AND` approximate degree `Ω(√n)` (`Theorem 2.2`).
  partial_and_univariate_deg_lb : type_of% @ps17_partial_and_univariate_deg_lb
  -- Smooth `σ_{n,k,ℓ}`-step discrepancy bound (`Theorem 4.2`).
  sigma_discrepancy_ub : type_of% @ps17_sigma_discrepancy_ub
  -- Main `σ_{n,k,ℓ}` discrepancy bound (`Theorem 4.3`).
  sigma_l_discrepancy_ub : type_of% @ps17_sigma_l_discrepancy_binomLe_ub
  -- Composed `UDISJ` degree-to-NOF reduction (`Theorem 4.5`).
  composed_udisj_lb : type_of% @ps17_composed_udisj_lb
  -- Repaired `[PS17-E1]` polynomial lower bound for `UDISJ_{n,k}`.
  udisj_rand_nof_lb_poly : type_of% @ps17_udisj_rand_nof_lb_poly
  -- Tight beyond-`log n` `UDISJ_{n,k}` lower bound (`Theorem 4.6`, `Eq. (4.20)`).
  udisj_rand_nof_lb : type_of% @ps17_udisj_rand_nof_lb
  -- Total `DISJ_{n,k}` beyond-`log n` lower bound (`Theorem 4.6`).
  disj_rand_nof_lb : type_of% @ps17_disj_rand_nof_lb
  -- Matching simultaneous `DISJ_{n,k}` randomized upper bound (`Theorem 4.8`).
  disj_simultaneous_ub : type_of% @ps17_disj_simultaneous_ub
  -- Exact Eisenstein `ℤ[ω] → ℂ` character multiplicativity and conjugate symmetry.
  eisenstein_add : type_of% @eisensteinMod3_add
  -- `MOD_3 ∘ XOR` complex cylinder correlation bound (`Appendix A`, `Lemma 5.1`).
  mod3_cyl_complex_corr : type_of% @mod3_cyl_complex_corr_lt_exp
  -- `MOD_3 ∘ XOR` `ℓ`-cylinder correlation bound (`Lemma 5.2`).
  mod3_l_cyl_complex_corr : type_of% @mod3_l_cyl_complex_corr_lt_exp
  -- Reweighted `mod3HardDist` discrepancy bound (`Eq. (5.4)`).
  mod3_l_discrepancy_ub : type_of% @ps17_mod3_l_discrepancy_ub
  -- Exponential `MOD_3 ∘ XOR` lower bound (`Theorem 5.3`).
  mod3_rand_nof_exp_lb : type_of% @ps17_mod3_rand_nof_exp_lb
  -- Player-count-independent `(1 / 3) log₂ n - 1 / 3` lower bound (`Theorem 5.3`).
  mod3_rand_nof_lb : type_of% @ps17_mod3_rand_nof_lb
  -- Simultaneous `O(log n + 1)` `ZMod 3` upper bound (`Theorem 5.4`, `[PS17-E2]`).
  mod3_simultaneous_ub : type_of% @ps17_mod3_simultaneous_ub
  -- Explicit `k = 1` impossibility witness separating `k = 1` from `k ≥ 2` (`[PS17-E2]`).
  mod3_one_party_impossible : type_of% @mod3Xor_one_party_impossible
  -- Two-party linear `Ω(n)` randomized lower bound for `GIP_{n,2}`.
  gip2_linear_lb : type_of% @gip2_rand_nof_linear_lb
  -- Two-party quartic randomized lower bound for `DISJ_{n,2}`.
  disj2_quartic_lb : type_of% @disj2_rand_nof_quartic_lb
  -- Two-party linear `Ω(n)` randomized lower bound for `MOD_3 ∘ XOR_{n,2}`.
  mod3_k2_linear_lb : type_of% @ps17_mod3_k2_rand_nof_linear_lb
  -- Unconditional `GIP_{n,2} ∉ BPP^{cc}` separation.
  gip2_not_in_bppcc : type_of% @gip2CommFamily_not_in_bppcc
  -- Unconditional `DISJ_{n,2} ∉ BPP^{cc}` separation.
  disj2_not_in_bppcc : type_of% @disj2CommFamily_not_in_bppcc
  -- Unconditional `MOD_3 ∘ XOR_{n,2} ∉ BPP^{cc}` separation.
  mod3_not_in_bppcc : type_of% @mod3Xor2CommFamily_not_in_bppcc

/-- Canonical inhabited witness of `PS17BeyondLogNOFAtlasPackage` verified using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem ps17_beyond_log_nof_grand_atlas : PS17BeyondLogNOFAtlasPackage where
  active_speaker_minCost_cyls := @nofLeaves_are_minCost_lCylPreds
  rand_partial_l_discrepancy_lb := @nof_rand_l_discrepancy_lb
  binomLe_bound_eq_2_1 := @binomLe_le_three_mul_div_pow
  complex_fact_A1 := @fact_A1_complex_box_norm
  complex_fact_A1_expect := @fact_A1_complex_expect
  gip_l_discrepancy_ub := @ps17_gip_l_discrepancy_ub
  gip_rand_nof_exp_lb := @ps17_gip_rand_nof_exp_lb
  gip_rand_nof_lb := @ps17_gip_rand_nof_lb
  gip_simultaneous_ub := @ps17_gip_simultaneous_ub
  fact_2_1_inv_sub := @ps17_fact2_1_inv_sub
  fact_2_1_inv_succ := @ps17_fact2_1_inv_succ
  fact_2_1_abs_dev := @ps17_fact2_1_abs_dev
  discrepancy_l1_continuity := @ps17_discrepancy_l1_continuity_L
  partial_and_univariate_deg_lb := @ps17_partial_and_univariate_deg_lb
  sigma_discrepancy_ub := @ps17_sigma_discrepancy_ub
  sigma_l_discrepancy_ub := @ps17_sigma_l_discrepancy_binomLe_ub
  composed_udisj_lb := @ps17_composed_udisj_lb
  udisj_rand_nof_lb_poly := @ps17_udisj_rand_nof_lb_poly
  udisj_rand_nof_lb := @ps17_udisj_rand_nof_lb
  disj_rand_nof_lb := @ps17_disj_rand_nof_lb
  disj_simultaneous_ub := @ps17_disj_simultaneous_ub
  eisenstein_add := @eisensteinMod3_add
  mod3_cyl_complex_corr := @mod3_cyl_complex_corr_lt_exp
  mod3_l_cyl_complex_corr := @mod3_l_cyl_complex_corr_lt_exp
  mod3_l_discrepancy_ub := @ps17_mod3_l_discrepancy_ub
  mod3_rand_nof_exp_lb := @ps17_mod3_rand_nof_exp_lb
  mod3_rand_nof_lb := @ps17_mod3_rand_nof_lb
  mod3_simultaneous_ub := @ps17_mod3_simultaneous_ub
  mod3_one_party_impossible := @mod3Xor_one_party_impossible
  gip2_linear_lb := @gip2_rand_nof_linear_lb
  disj2_quartic_lb := @disj2_rand_nof_quartic_lb
  mod3_k2_linear_lb := @ps17_mod3_k2_rand_nof_linear_lb
  gip2_not_in_bppcc := @gip2CommFamily_not_in_bppcc
  disj2_not_in_bppcc := @disj2CommFamily_not_in_bppcc
  mod3_not_in_bppcc := @mod3Xor2CommFamily_not_in_bppcc

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Barriers -/

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

-- Decode a 4-bit index `acc ∈ [0, 15]` into `X : NOFDomain 2 (fun _ => Fin 2 → Bool)` and evaluate
-- `disjPS17 2 2`.
private def disj2x2Code (acc : Nat) : Bool :=
  let u0 : Bool := decide ((acc / 8) % 2 = 1)
  let u1 : Bool := decide ((acc / 4) % 2 = 1)
  let v0 : Bool := decide ((acc / 2) % 2 = 1)
  let v1 : Bool := decide (acc % 2 = 1)
  disjPS17 2 2 ![fun i => if i.val = 0 then u0 else u1, fun i => if i.val = 0 then v0 else v1]

-- Bounded 4-bit decision tree compiled via pure `CorePolyTimeFn` combinators (`core_iteBool`).
private def disj2x2Tree (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => disj2x2Code acc
  | r + 1 =>
      if wordBitBool idx w then disj2x2Tree (idx + 1) r (2 * acc + 1) w
      else disj2x2Tree (idx + 1) r (2 * acc) w

private theorem core_disj2x2Tree (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [disj2x2Tree idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [disj2x2Code acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [disj2x2Tree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating `disjPS17 2 2` on 4-bit binary words
`[X 0 0, X 0 1, X 1 0, X 1 1]`. -/
def disjPS17_2_2_Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  disj2x2Tree 0 4 0 w

private theorem disjPS17_2_2_Word_eq_bits (u0 u1 v0 v1 : Bool) :
    disjPS17_2_2_Word [u0, u1, v0, v1] =
      disjPS17 2 2
        ![fun i => if i.val = 0 then u0 else u1, fun i => if i.val = 0 then v0 else v1] := by
  revert u0 u1 v0 v1
  decide

/-- Exact semantic agreement between `disjPS17_2_2_Word` on 4-bit words and `disjPS17 2 2 X`
across all `16` two-party inputs `X : NOFDomain 2 (fun _ => Fin 2 → Bool)`. -/
theorem disjPS17_2_2_Word_eq_disj (X : NOFDomain 2 (fun _ => Fin 2 → Bool)) :
    disjPS17_2_2_Word
      [X 0 ⟨0, by decide⟩, X 0 ⟨1, by decide⟩, X 1 ⟨0, by decide⟩, X 1 ⟨1, by decide⟩] =
      disjPS17 2 2 X := by
  have hX : X = ![fun i => if i.val = 0 then X 0 ⟨0, by decide⟩ else X 0 ⟨1, by decide⟩,
      fun i => if i.val = 0 then X 1 ⟨0, by decide⟩ else X 1 ⟨1, by decide⟩] := by
    funext j i
    match j, i with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  rw [disjPS17_2_2_Word_eq_bits, ← hX]

/-- `disjPS17_2_2_Word` lies in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` without
hand-compiled opcodes. -/
theorem disjPS17_2_2_Word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [disjPS17_2_2_Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [disjPS17_2_2_Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [disjPS17_2_2_Word w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [disjPS17_2_2_Word w]) :=
    core_disj2x2Tree 0 4 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [disjPS17_2_2_Word w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-- **Unconditional `PS17` + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `PS17BeyondLogNOFAtlasPackage`, concrete `disjPS17 2 2` clocked `Type 0` witnesses,
`HeytingFPBinaryBridge` search-ideal synthesis,
`hhl20_peano_free_four_barriers_and_bounded_arith_bridge`, all four Peano-free barrier theorems
(Natural Proofs, Algebrization, Indirect-Diagonalization Time-Space Ceiling, Williams/Pich
Bounded Arithmetic), and choice-free constructive separations
(`unconditional_constructive_separations_choice_free`) without requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem ps17_type0_and_peano_free_barriers_bridge :
    PS17BeyondLogNOFAtlasPackage ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [disjPS17_2_2_Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [disjPS17_2_2_Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [disjPS17_2_2_Word w]) ∧
      (∀ X : NOFDomain 2 (fun _ => Fin 2 → Bool),
        disjPS17_2_2_Word
          [X 0 ⟨0, by decide⟩, X 0 ⟨1, by decide⟩, X 1 ⟨0, by decide⟩, X 1 ⟨1, by decide⟩] =
          disjPS17 2 2 X)) ∧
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
  ⟨ps17_beyond_log_nof_grand_atlas,
   ⟨disjPS17_2_2_Word_clocked_polytime.1, disjPS17_2_2_Word_clocked_polytime.2.1,
    disjPS17_2_2_Word_clocked_polytime.2.2, disjPS17_2_2_Word_eq_disj⟩,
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

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`ps17_grand_barrier_and_escape_capstone`):**
Combines the unconditional `PS17` beyond-`log n` NOF grand atlas (`GIP`, `DISJ`, `UDISJ`,
`MOD_3 ∘ XOR`, and two-party `∉ InBPPcc` separations) with `HHL20`
(`hhl20_grand_barrier_and_escape_capstone`) and the repository's four-barrier and escape-route
synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem ps17_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    PS17BeyondLogNOFAtlasPackage ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨ps17_beyond_log_nof_grand_atlas,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.PS17BeyondLogNOFAtlas
