/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0KCliqueLowerBoundAtlas
import PNP.AC0ParityLowerBound
import PNP.BasisFormulaBalancing
import PNP.Boppana86MonotoneDepthCircuitCore
import PNP.Boppana86MonotoneThresholdTheorem
import PNP.Boppana86ThresholdCollapseCore
import PNP.GrandBarrierSynthesis
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Valiant84ShortMonotoneMajTheorem

/-!
# Monotone Bounded-Depth Threshold Circuits Atlas (Boppana 1986)

This atlas packages the full formalization of
Ravi B. Boppana, *"Threshold functions and bounded depth monotone circuits"*,
*Journal of Computer and System Sciences* 32(2):222–229 (1986),
`doi:10.1016/0022-0000(86)90027-9` (preliminary *STOC '84*, pp. 475–479,
`doi:10.1145/800057.808716`), and bridges it to six live complexity-theory modules:

1. `PNP.Valiant84ShortMonotoneMajTheorem`: exact definitional bridge (`Valiant84.majorityFn =
   Boppana86.maj` and `Valiant84.thresholdFn = Boppana86.thK`) establishing the monotone
   depth-separation contrast between Valiant's (1984) `O(log n)`-depth `O(n^{5.3})`-size
   monotone majority formulas (`MAJ ∈ mNC¹`) and Boppana's (1986) `exp(Ω(n^{1/(d-1)}))`
   bounded-depth monotone circuit lower bound (`MAJ ∉ mAC⁰`).
2. `PNP.AC0ParityLowerBound`: contrasts monotone `MAJ_n` requiring `exp(Ω(n^{1/(d-1)}))` gates
   in bounded-depth monotone circuits with non-monotone `PARITY_n ∉ AC⁰` (Håstad 1986).
3. `PNP.ThresholdAndNaturalProofsFrontier`: contrasts `MAJ_n ∉ mAC⁰` with `TC⁰` threshold
   circuits (`PARITY ∈ TC⁰ \ AC⁰[3]` and the Razborov–Rudich natural proofs barrier).
4. `PNP.AC0KCliqueLowerBoundAtlas`: connects bounded-depth monotone threshold lower bounds to
   Rossman's average-case `AC⁰` `k`-clique lower bound atlas (`four_clique_wire_bound`).
5. `PNP.BasisFormulaBalancing`: connects constant-depth monotone circuit blowup to logarithmic-
   depth formula balancing over arbitrary finite bases (`dyadicToBForm_bounds`).
6. `PNP.GrandBarrierSynthesis`: situates monotone bounded-depth exponential lower bounds inside
   the choice-free constructive separations and four-barrier escape-route synthesis.

## Honest-Scope Notes

- **Explicit constants:** The unconditional exponential lower bounds hold with explicit
  constants `Real.exp ((1 / 4096) * k ^ (1 / (d - 1)))` for `Th_k^n` (`2048 ^ (d - 1) + 1 ≤ k ≤ n / 2`)
  and `Real.exp ((1 / 8192) * n ^ (1 / (d - 1)))` for `MAJ_n` (`n ≥ 2 * 2048 ^ (d - 1) + 1`),
  covering `MonAC0`, `LayeredMonAC0`, and `MonDAG` (unbounded fan-in, gate sharing, zero
  negations). The underlying exact `Nat` bounds (`boppana86_thK_monDAG_nat_lb` and
  `boppana86_maj_monDAG_nat_lb`) hold for all `n ≥ 1`, `1 ≤ k ≤ n / 2`, and `d ≥ 2`, and the
  depth-2 bounds (`monDNF_thK_size_ge_choose`, `monCNF_thK_size_ge_choose`,
  `layeredMonAC0_depth2_thK_exact_lb`) match the exact binomial coefficients `C(n, k)` and
  `C(n, k - 1)` without asymptotic overhead.
- **Matching upper bound attribution:** The matching depth-`d` upper bound
  `Real.exp ((800 * d ^ 2) * k ^ (1 / (d - 1)) * Real.log (n + 2))` follows the low-load
  hash-partition and alternating-polarity flattening method of Klawe–Paul–Pippenger–Yannakakis
  (1984) and Boppana (1986), showing that Boppana's `1 / (d - 1)` exponent is tight up to
  polylogarithmic factors in the exponent.
- **Unbounded-depth contrast:** The exponential lower bound is strictly a bounded-depth
  phenomenon: at logarithmic depth `O(log n)`, `MAJ_n` and every `Th_k^n` possess polynomial-size
  monotone formulas and monotone circuits (Ajtai–Komlós–Szemerédi 1983 sorting networks;
  Valiant 1984 `O(n^{5.3})` monotone formulas, bridged directly via
  `PNP.Valiant84ShortMonotoneMajTheorem` below).
- **Non-monotone `AC⁰` distinction:** Non-monotone bounded-depth circuits (`AC⁰`, allowing
  negations) also require exponential size for `MAJ_n` via Håstad's switching lemma (with
  exponent `1 / (d - 1)` in Håstad's tight analysis for parity/majority), whereas the
  proof formalized here operates strictly inside the monotone restriction/switching calculus
  with no negations and yields exact `C(n, k)` optimality at depth 2.
-/

namespace PNP.Boppana86

/-! ## Section 1: Exact Definitional Bridge to Valiant (1984) Monotone Majority Formulas -/

/-- Exact pointwise equality between `PNP.Valiant84.thresholdFn` and `PNP.Boppana86.thK`. -/
theorem valiant84_thresholdFn_eq_thK (n k : ℕ) (x : Fin n → Bool) :
    PNP.Valiant84.thresholdFn n k x = thK n k x := rfl

/-- Exact pointwise equality between `PNP.Valiant84.majorityFn` and `PNP.Boppana86.maj`. -/
theorem valiant84_majorityFn_eq_maj (n : ℕ) (x : Fin n → Bool) :
    PNP.Valiant84.majorityFn n x = maj n x := rfl

/-- **Monotone Depth Separation (`mAC⁰` vs. `mNC¹` on `MAJ_n`):**
For every constant depth `d ≥ 2` and every `n ≥ 2 * 2048 ^ (d - 1) + 1`, the exact same
Boolean majority function `maj n = Valiant84.majorityFn n`:
1. has an unbounded-depth (`≤ 6 * Nat.log 2 n + 32`) monotone formula of polynomial size
   `≤ valiantSizeConst * n ^ (53 / 10)` (Valiant 1984, placing `MAJ ∈ mNC¹`), and
2. requires at least `Real.exp ((1 / 8192) * n ^ (1 / (d - 1)))` gates in every depth-`d`
   monotone circuit (`MonAC0`, `LayeredMonAC0`, or `MonDAG`) (Boppana 1986). -/
theorem boppana86_vs_valiant84_monotone_depth_separation {n d : ℕ} (hd2 : 2 ≤ d)
    (hnLarge : 2 * 2048 ^ (d - 1) + 1 ≤ n) :
    (∃ φ : PNP.Valiant84.MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = maj n x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      (φ.leafSize : ℝ) ≤ (PNP.Valiant84.valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)) ∧
    PNP.MonotoneNCHierarchyCore.InMonotoneNCLevel 1 PNP.Valiant84.majorityFamily ∧
    (∀ C : MonAC0 n, C.depth ≤ d → (∀ x, C.eval x = maj n x) →
      Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)) ∧
    (∀ (topOr : Bool) (C : LayeredMonAC0 n d topOr 1), (∀ x, C.evalOut x = maj n x) →
      Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)) ∧
    (∀ C : MonDAG n, C.WellFormed → C.depth ≤ d → (∀ x, C.eval x = maj n x) →
      Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨φ, hev, hdp, _, hsz⟩ := PNP.Valiant84.valiant84_short_monotone_majority_formula hn1
  exact ⟨⟨φ, fun x => by rw [hev x, valiant84_majorityFn_eq_maj], hdp, hsz⟩,
    PNP.Valiant84.valiant84_majority_monotone_nc1,
    fun C hdp hcomp => boppana86_majority_monAC0_exp_lb hd2 hnLarge C hdp hcomp,
    fun _ C hcomp => boppana86_majority_layeredMonAC0_exp_lb hd2 hnLarge C hcomp,
    fun C hwf hdp hcomp => boppana86_maj_monDAG_exp_lb hd2 hnLarge C hwf hdp hcomp⟩

/-! ## Section 2: Unified Boppana (1986) Atlas Packaging -/

/-- Unified atlas record bundling Boppana's (1986) bounded-depth monotone threshold lower bounds,
matching KPPY/Boppana bounded-depth upper bounds, concrete sharpness witnesses, and bridges to
six live complexity-theory modules (`Valiant84`, `AC0ParityLowerBound`,
`ThresholdAndNaturalProofsFrontier`, `AC0KCliqueLowerBoundAtlas`, `BasisFormulaBalancing`, and
`GrandBarrierSynthesis`). -/
structure MonotoneThresholdBoppana86Atlas where
  -- Exact depth-2 monotone DNF lower bound `C(n, k)` for `Th_k^n`.
  depth2_dnf_exact_lb :
    ∀ {n k : ℕ} (F : MonDNF n), (∀ x, evalDNF F x = thK n k x) → n.choose k ≤ F.length
  -- Exact depth-2 monotone CNF lower bound `C(n, k - 1)` for `Th_k^n` (`1 ≤ k ≤ n`).
  depth2_cnf_exact_lb :
    ∀ {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n) (F : MonCNF n),
      (∀ x, evalCNF F x = thK n k x) → n.choose (k - 1) ≤ F.length
  -- Exact depth-2 layered monotone circuit optimality for both polarities.
  depth2_layered_exact_lb :
    ∀ {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n) {topOr : Bool} (C : LayeredMonAC0 n 2 topOr 1),
      (∀ x, C.evalOut x = thK n k x) →
      (if topOr then n.choose k else n.choose (k - 1)) + 1 ≤ C.gateCount
  -- Boppana (1986) Theorem 1: `exp(Ω(n^{1/(d-1)}))` lower bound for `MAJ_n` (`MonAC0`).
  majority_monAC0_exp_lb :
    ∀ {n d : ℕ} (_hd2 : 2 ≤ d) (_hn : 2 * 2048 ^ (d - 1) + 1 ≤ n)
      (C : MonAC0 n), C.depth ≤ d → (∀ x, C.eval x = maj n x) →
      Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)
  -- Boppana (1986) Theorem 1: `exp(Ω(n^{1/(d-1)}))` lower bound for `MAJ_n` (`LayeredMonAC0`).
  majority_layered_exp_lb :
    ∀ {n d : ℕ} {topOr : Bool} (_hd2 : 2 ≤ d) (_hn : 2 * 2048 ^ (d - 1) + 1 ≤ n)
      (C : LayeredMonAC0 n d topOr 1), (∀ x, C.evalOut x = maj n x) →
      Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)
  -- Boppana (1986) Theorem 1: `exp(Ω(n^{1/(d-1)}))` lower bound for `MAJ_n` (`MonDAG`).
  majority_monDAG_exp_lb :
    ∀ {n d : ℕ} (_hd2 : 2 ≤ d) (_hn : 2 * 2048 ^ (d - 1) + 1 ≤ n)
      (C : MonDAG n), C.WellFormed → C.depth ≤ d → (∀ x, C.eval x = maj n x) →
      Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)
  -- Boppana (1986) Theorem 2: `exp(Ω(k^{1/(d-1)}))` lower bound for `Th_k^n` (`MonAC0`).
  threshold_k_monAC0_exp_lb :
    ∀ {n k d : ℕ} (_hd2 : 2 ≤ d) (_h2k : 2 * k ≤ n) (_hk : 2048 ^ (d - 1) + 1 ≤ k)
      (C : MonAC0 n), C.depth ≤ d → (∀ x, C.eval x = thK n k x) →
      Real.exp ((1 / 4096 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)
  -- Matching bounded-depth upper bound `exp(O_d(k^{1/(d-1)} · log(n + 2)))` (KPPY 1984 / Boppana 1986).
  threshold_k_monAC0_ub :
    ∀ {n k d : ℕ} (_hd2 : 2 ≤ d) (_hk1 : 1 ≤ k) (_hkn : k ≤ n),
      ∃ C : MonAC0 n, C.depth ≤ d ∧ (∀ x, C.eval x = thK n k x) ∧
        (C.gateCount : ℝ) ≤
          Real.exp ((800 * (d : ℝ) ^ 2) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
            Real.log ((n : ℝ) + 2))
  -- Explicit depth-3 two-block `MonDAG` of size `2^(n/2) + 2^(n - n/2) + k + 2` for `Th_k^n`.
  depth3_two_block_ub :
    ∀ (n k : ℕ), ∃ D : MonDAG n, D.WellFormed ∧ D.depth ≤ 3 ∧
      D.gateCount = 2 ^ (n / 2) + 2 ^ (n - n / 2) + k + 2 ∧
      ∀ x, D.eval x = thK n k x
  -- Concrete depth-2 exact optimality witnesses for `MAJ_3` (3), `MAJ_5` (10), and `Th_2^4` (6).
  concrete_depth2_witnesses :
    ((∃ F : MonDNF 3, F.length = 3 ∧ ∀ x, evalDNF F x = maj 3 x) ∧
      (∀ F : MonDNF 3, (∀ x, evalDNF F x = maj 3 x) → 3 ≤ F.length)) ∧
    ((∃ F : MonDNF 5, F.length = 10 ∧ ∀ x, evalDNF F x = maj 5 x) ∧
      (∀ F : MonDNF 5, (∀ x, evalDNF F x = maj 5 x) → 10 ≤ F.length)) ∧
    ((∃ F : MonDNF 4, F.length = 6 ∧ ∀ x, evalDNF F x = thK 4 2 x) ∧
      (∀ F : MonDNF 4, (∀ x, evalDNF F x = thK 4 2 x) → 6 ≤ F.length))
  -- Concrete depth-3 vs. depth-2 separation on `MAJ_15` (`394 < 6,435 = C(15, 8)`).
  maj15_depth3_vs_depth2 :
    (∃ D : MonDAG 15, D.WellFormed ∧ D.depth ≤ 3 ∧ D.gateCount = 394 ∧
      ∀ x, D.eval x = maj 15 x) ∧
    (∀ F : MonDNF 15, (∀ x, evalDNF F x = maj 15 x) → 6435 ≤ F.length) ∧
    (∀ F : MonCNF 15, (∀ x, evalCNF F x = maj 15 x) → 6435 ≤ F.length) ∧
    394 < 6435
  -- Endpoint sharpness: `Th_1^n` (`OR_n`) and `Th_n^n` (`AND_n`) have single-gate depth-1 circuits.
  endpoint_sharpness :
    ∀ n : ℕ,
      (∃ C : MonAC0 n, C.depth = 1 ∧ C.gateCount = 1 ∧ ∀ x, C.eval x = thK n 1 x) ∧
      (∃ C : MonAC0 n, C.depth = 1 ∧ C.gateCount = 1 ∧ ∀ x, C.eval x = thK n n x)
  -- Live bridge 1 (`PNP.Valiant84ShortMonotoneMajTheorem`): `MAJ ∈ mNC¹` via `O(n^{5.3})` monotone formulas.
  bridge_valiant84_mNC1 :
    PNP.MonotoneNCHierarchyCore.InMonotoneNCLevel 1 PNP.Valiant84.majorityFamily ∧
    (∀ n : ℕ, 1 ≤ n → ∃ φ : PNP.Valiant84.MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = maj n x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      (φ.leafSize : ℝ) ≤ (PNP.Valiant84.valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10))
  -- Live bridge 2 (`PNP.AC0ParityLowerBound`): non-monotone `PARITY ∉ AC⁰`.
  bridge_ac0_parity_lb :
    ∀ (d A k : ℕ) (C : ℕ → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)
  -- Live bridge 3 (`PNP.ThresholdAndNaturalProofsFrontier`): `PARITY ∈ TC⁰ \ AC⁰[3]`.
  bridge_tc0_separation :
    PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
    ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord
  -- Live bridge 4 (`PNP.AC0KCliqueLowerBoundAtlas`): Rossman's `AC⁰` `k`-clique lower bound atlas.
  bridge_rossman_ac0_kclique :
    PNP.RossmanAC0.RossmanAC0KCliqueAtlas
  -- Live bridge 5 (`PNP.BasisFormulaBalancing`): logarithmic-depth formula balancing over any finite basis.
  bridge_basis_formula_balancing :
    ∀ {B : PNP.GeneralFregeRobustness.ConnectiveSig}
      (φ : PNP.GeneralFregeRobustness.BasisForm B),
      (PNP.BasisFormulaBalancing.dyadicToBForm φ).bDepth ≤
        (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (PNP.BasisFormulaBalancing.dyadicToBForm φ).bSize ≤
        40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) ∧
      ∀ ρ : ℕ → Bool, (PNP.BasisFormulaBalancing.dyadicToBForm φ).bEval ρ = φ.eval ρ
  -- Live bridge 6 (`PNP.GrandBarrierSynthesis`): choice-free constructive separations (`¬ InPPoly`).
  bridge_grand_barrier_constructive :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang

/-- **Master Theorem (`monotone_threshold_boppana86_atlas`):**
Unconditional instantiation of `MonotoneThresholdBoppana86Atlas`, witnessing all bounded-depth
monotone threshold lower bounds, matching bounded-depth upper bounds, concrete sharpness
witnesses, and all six live complexity-theory bridges. -/
theorem monotone_threshold_boppana86_atlas : MonotoneThresholdBoppana86Atlas where
  depth2_dnf_exact_lb := monDNF_thK_size_ge_choose
  depth2_cnf_exact_lb := monCNF_thK_size_ge_choose
  depth2_layered_exact_lb := layeredMonAC0_depth2_thK_exact_lb
  majority_monAC0_exp_lb := boppana86_majority_monAC0_exp_lb
  majority_layered_exp_lb := boppana86_majority_layeredMonAC0_exp_lb
  majority_monDAG_exp_lb := boppana86_maj_monDAG_exp_lb
  threshold_k_monAC0_exp_lb := boppana86_threshold_k_monAC0_lb
  threshold_k_monAC0_ub := boppana86_threshold_k_monAC0_ub
  depth3_two_block_ub n k := ⟨depth3TwoBlockDAG n k, depth3TwoBlockDAG_spec n k⟩
  concrete_depth2_witnesses :=
    ⟨maj3_depth2_exact_witness, maj5_depth2_exact_witness, th2_4_depth2_exact_witness⟩
  maj15_depth3_vs_depth2 := maj15_depth3_vs_depth2_witness
  endpoint_sharpness n := ⟨thK_one_sharpness_witness n, thK_all_sharpness_witness n⟩
  bridge_valiant84_mNC1 :=
    ⟨PNP.Valiant84.valiant84_majority_monotone_nc1, fun n hn => by
      obtain ⟨φ, hev, hdp, _, hsz⟩ := PNP.Valiant84.valiant84_short_monotone_majority_formula hn
      exact ⟨φ, fun x => by rw [hev x, valiant84_majorityFn_eq_maj], hdp, hsz⟩⟩
  bridge_ac0_parity_lb := PNP.AC0ParityLowerBound.parity_not_in_AC0
  bridge_tc0_separation :=
    ⟨PNP.ThresholdAndNaturalProofsFrontier.parity_in_TC0,
      PNP.ThresholdAndNaturalProofsFrontier.parity_not_in_AC0_3⟩
  bridge_rossman_ac0_kclique := PNP.RossmanAC0.rossman_ac0_kclique_atlas
  bridge_basis_formula_balancing φ :=
    ⟨(PNP.BasisFormulaBalancing.dyadicToBForm_bounds φ).1,
      (PNP.BasisFormulaBalancing.dyadicToBForm_bounds φ).2,
      fun ρ => PNP.BasisFormulaBalancing.bEval_dyadicToBForm ρ φ⟩
  bridge_grand_barrier_constructive :=
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1

end PNP.Boppana86
