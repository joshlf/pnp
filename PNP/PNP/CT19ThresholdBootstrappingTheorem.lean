/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.CT19TC0BootstrappingCore
import PNP.CT19HardnessAmplificationTC0Core
import PNP.WilliamsTC0AndNonUniformBarrier
import PNP.EasyWitnessWilliamsBridge
import PNP.TC0SizeHierarchyCore
import PNP.IPSSuperlinearTC0WireLowerBound

/-!
# Chen–Tell (2019) Threshold-Circuit Bootstrapping Theorems

This module establishes the headline bootstrapping, separation, derandomization, and sharpness
results corresponding to Lijie Chen and Roei Tell, *"Bootstrapping Results for Threshold Circuits
'Just Beyond' Known Lower Bounds"*, *STOC 2019*, pp. 34–41, `doi:10.1145/3313276.3316333`.

## Main Results

1. **Unconditional `NC¹` / `S_5` Word-Product Bootstrapping (`Section 1`):**
   - `ct19_nc1_word_product_bootstrapping`: Combines explicit depth-tracked polynomial-to-near-linear
     bootstrapping (`TC0DepthSizeBound` / `TC0DepthWireBound` at depth `d₀` and degree `c` yields
     `NearLinearTC0AtDepth (r * (d₀ + 1) + 1) k` / `NearLinearTC0WiresAtDepth` for every `k ≥ 1`
     with `r = max c 1 * k`), iterative self-bootstrapping (`1/s ↦ 1/(q * s)` at depth
     `q * (d₀ + 1) + 1`), and full `NC¹ ⊆ TC⁰` near-linear collapse for both `wordProblemS5Word`
     and `bfvpWord`.
   - `ct19_power_form_near_linear_of_poly`: Expresses the resulting near-linear gate bound in
     root-free power form `size ^ k ≤ (2 * B * (n + 2)) ^ k * (n + 2)`.

2. **Contrapositive "Just Beyond Known Lower Bounds" Separation (`Section 2`):**
   - `SuperReciprocalTC0LB` / `SuperReciprocalTC0WiresLB`: Captures the Chen–Tell linear-slope
     depth-vs.-exponent trigger: beating `n^{1 + 1/k}` at depth `M * k + 1` for every linear
     depth-slope `M ≥ 1`.
   - `ct19_super_reciprocal_lb_separates_nc1_tc0` and `ct19_just_beyond_lb_separates_nc1_tc0`:
     Prove unconditionally that EITHER a fixed-exponent `n^{1 + 1/k}` lower bound (`InNearLinearTC0`)
     OR the sharper super-reciprocal depth-profile lower bound (`SuperReciprocalTC0LB`) for
     `wordProblemS5Word` (or `bfvpWord`) rules out ALL constant-depth polynomial-size `TC⁰`
     circuits for `wordProblemS5Word` and `bfvpWord`, separating `NC¹ ⊄ TC⁰` (for both gate count
     and wire count).

3. **`TC⁰` NW-PRG, `CAPP` Derandomization, and `NEXP ⊄ TC⁰` Bootstrapping Bridge (`Section 3`):**
   - `CT19UniformTC0CAPPBridge`: A clean named structure (zero custom axioms) parameterizing the
     `DLOGTIME`-uniform compilation from a deterministic `TC⁰`-`CAPP` / NW derandomizer into a
     `FasterThanBruteForceSAT` algorithm inside `WilliamsComplexitySystem`.
   - `ct19_bootstrapping_to_nexp_vs_tc0`: Bundles (a) unconditional `TC⁰` NW-PRG derandomization of
     `TC⁰`-`CAPP` (`ct19_nw_tc0_derandomizes_capp`) and `OracleCircuit` `CAPP`-to-hard-truth-table
     extraction (`capp_derandomizer_yields_hard_truth_table_oracle`), with (b) the Williams
     easy-witness refutation `¬ (∀ V, HasEasyWitnesses V S)` under `CT19UniformTC0CAPPBridge`.

4. **Sharpness & Known-Frontier Contrast (`Section 4`):**
   - `ct19_sharpness_vs_ips97_and_ak10`: Contrasts the known Impagliazzo–Paturi–Saks (1997)
     exponentially decaying exponent `n^{1 + 1/(θ^d - 1)}` for `PARITY` (under `IPSLayerCollapse`),
     the fixed-point obstruction at `n^{1 + 1/d}` (`allender_koucky_depth_blowup_blocked_by_decaying_eps`),
     and the Chen–Tell super-reciprocal `n^{1 + 1/k}` trigger at depth `M * k + 1` that separates
     `NC¹ ⊄ TC⁰`.

## Scope and Axioms

All `S_5` chunking, depth-tracked bootstrapping, contrapositive `NC¹ ⊄ TC⁰` separation, `TC⁰`
NW-PRG / `CAPP` derandomization, and sharpness-gap theorems are **100% unconditional**. The
`DLOGTIME`-uniform compilation into `WilliamsComplexitySystem` is parameterized cleanly via the
named structure `CT19UniformTC0CAPPBridge`, and the IPS97 depth-`d` `PARITY` wire bound is
parameterized by `IPSLayerCollapse`. Every theorem relies strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace PNP.CT19ThresholdBootstrappingTheorem

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.ThresholdAndNaturalProofsFrontier (TC0Circuit InTC0)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.AlogtimeAndBFVP (bfvpWord)
open PNP.AllenderKouckySelfReducibility
  (wordProblemS5Word wordProblemS5_in_nc1)
open PNP.AllenderKouckyTC0Amplification
  (natCeilRoot InTC0Wires InNearLinearTC0 InNearLinearTC0Wires nearLinear_size_iff_pow_bound
   inTC0_s5_iff_bfvp_iff_nc1_sub_tc0 inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires
   allender_koucky_poly_to_near_linear_tc0 allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1)
open PNP.TC0SizeHierarchyAndBarrierBridge
  (DepthDependentSuperlinearLB DepthIndependentTC0LB DepthIndependentTC0WiresLB
   ipsLinearDecayProfile ipsExpDecayProfile
   depthIndependentTC0LB_iff_exists_not_nearLinear
   depthIndependentTC0WiresLB_iff_exists_not_nearLinear
   allender_koucky_depth_blowup_blocked_by_decaying_eps)
open PNP.ThresholdGateRestrictionCore (Circuit parity)
open PNP.IPSWireEliminationSwitching (IPSLayerCollapse)
open PNP.IPSSuperlinearTC0WireLowerBound
  (ips_parity_depth_d_superlinear_wire_lb ips_exponent_unbounded)
open PNP.NearMaxCircuitAndLinearBounds (oracleTruthTableGen)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign nwGen acceptCount IsCAPPEstimatorOracle condExpSearchOracle
   capp_derandomizer_yields_hard_truth_table_oracle)
open PNP.EasyWitnessWilliamsBridge
  (SuccinctTableVerifier HasEasyWitnesses DefectCircuitSpec FasterThanBruteForceSAT
   WilliamsComplexitySystem williams_nexp_ntime_hierarchy_bridge)
open PNP.CT19TC0BootstrappingCore
open PNP.CT19HardnessAmplificationTC0Core

/-! ## Section 1: Unconditional `NC¹` / `S_5` Word-Product Depth-Tracked Bootstrapping -/

/-- **Headline `NC¹` / `S_5` Word-Product `TC⁰` Bootstrapping (`ct19_nc1_word_product_bootstrapping`):**
*(Chen & Tell STOC 2019, Theorems 1.1 & 1.2 / Lemma 3.1 core)*
Unconditionally establishes three complementary bootstrapping laws for `wordProblemS5Word` and
`bfvpWord`:
1. **Explicit depth-tracked polynomial-to-near-linear bootstrapping (gates and wires):** Any
   depth-`d₀`, polynomial `A * (n + 2) ^ c` `TC⁰` gate (resp. wire) family for `wordProblemS5Word`
   bootstraps for every `k ≥ 1` into a depth-`≤ (max c 1 * k) * (d₀ + 1) + 1`, near-linear
   `O(n · n^{1/k})` gate (resp. wire) family.
2. **Iterative near-linear self-bootstrapping (gates and wires):** Any depth-`d₀`, `O(n · n^{1/s})`
   `TC⁰` gate (resp. wire) family (`s ≥ 1`) self-bootstraps for every `q ≥ 1` into a depth-`≤
   q * (d₀ + 1) + 1`, `O(n · n^{1/(q * s)})` family.
3. **Full `NC¹ ⊆ TC⁰` near-linear collapse (gates and wires):** If every language in `InNC1` lies in
   `InTC0` (resp. `InTC0Wires`), then for every `k ≥ 1`, both `wordProblemS5Word` and `bfvpWord`
   lie in `InNearLinearTC0 k` (resp. `InNearLinearTC0Wires k`). -/
theorem ct19_nc1_word_product_bootstrapping :
    (∀ d₀ A c k : Nat, 1 ≤ k →
      (TC0DepthSizeBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c)
          wordProblemS5Word →
        NearLinearTC0AtDepth (max c 1 * k * (d₀ + 1) + 1) k wordProblemS5Word) ∧
      (TC0DepthWireBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c)
          wordProblemS5Word →
        NearLinearTC0WiresAtDepth (max c 1 * k * (d₀ + 1) + 1) k wordProblemS5Word)) ∧
    (∀ d₀ s q : Nat, 1 ≤ s → 1 ≤ q →
      (NearLinearTC0AtDepth d₀ s wordProblemS5Word →
        NearLinearTC0AtDepth (q * (d₀ + 1) + 1) (q * s) wordProblemS5Word) ∧
      (NearLinearTC0WiresAtDepth d₀ s wordProblemS5Word →
        NearLinearTC0WiresAtDepth (q * (d₀ + 1) + 1) (q * s) wordProblemS5Word)) ∧
    (((∀ L : Word → Bool, InNC1 L → InTC0 L) →
        ∀ k : Nat, 1 ≤ k →
          InNearLinearTC0 k wordProblemS5Word ∧ InNearLinearTC0 k bfvpWord) ∧
      ((∀ L : Word → Bool, InNC1 L → InTC0Wires L) →
        ∀ k : Nat, 1 ≤ k →
          InNearLinearTC0Wires k wordProblemS5Word ∧ InNearLinearTC0Wires k bfvpWord)) := by
  refine ⟨fun d₀ A c k hk => ct19_s5_explicit_depth_bootstrapping (d₀ := d₀) (A := A) (c := c) hk,
    fun d₀ s q hs hq => ct19_s5_iterative_self_bootstrapping (d₀ := d₀) hs hq,
    ⟨fun hnc1 k hk =>
      allender_koucky_poly_to_near_linear_tc0.1 (Or.inl (hnc1 _ wordProblemS5_in_nc1)) k hk,
     fun hnc1 k hk =>
      allender_koucky_poly_to_near_linear_tc0.2 (Or.inl (hnc1 _ wordProblemS5_in_nc1)) k hk⟩⟩

/-- **Root-Free Power-Form Near-Linear Corollary (`ct19_power_form_near_linear_of_poly`):**
Translates `ct19_s5_explicit_depth_bootstrapping` via `nearLinear_size_iff_pow_bound` into a
root-free power inequality: under a depth-`d₀`, polynomial `A * (n + 2) ^ c` `TC⁰` gate bound for
`wordProblemS5Word`, for every `k ≥ 1` there exist constants `B, wExp` and a depth-`≤
max c 1 * k * (d₀ + 1) + 1` circuit family `C` computing `wordProblemS5Word` with
`(C n).gates.length ^ k ≤ (2 * B * (n + 2)) ^ k * (n + 2)` for all `n`. -/
theorem ct19_power_form_near_linear_of_poly {d₀ A c k : Nat} (hk : 1 ≤ k)
    (hPoly : TC0DepthSizeBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c)
      wordProblemS5Word) :
    ∃ B wExp : Nat, ∃ C : Nat → TC0Circuit, ∀ n : Nat,
      (C n).WellFormed ∧ (C n).varCount = n ∧
      (C n).depth ≤ max c 1 * k * (d₀ + 1) + 1 ∧
      (C n).gates.length ^ k ≤ (2 * B * (n + 2)) ^ k * (n + 2) ∧
      (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp ∧
      ∀ x ∈ wordsOfLen n, (C n).eval x = wordProblemS5Word x := by
  obtain ⟨B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩ :=
    (ct19_s5_explicit_depth_bootstrapping (d₀ := d₀) (A := A) (c := c) hk).1 hPoly
  refine ⟨B, wExp, C, fun n => ?_⟩
  have hpow : (C n).gates.length ^ k ≤ (2 * B * (n + 2)) ^ k * (n + 2) :=
    (nearLinear_size_iff_pow_bound hk (show 1 ≤ n + 2 by omega)).1 (hsz n)
  exact ⟨hwf n, hvc n, hdep n, hpow, hwt n, hev n⟩

/-! ## Section 2: Contrapositive "Just Beyond Known Lower Bounds" Separation (`NC¹ ⊄ TC⁰`) -/

/-- **Chen–Tell Super-Reciprocal Depth-Profile Lower Bound (`SuperReciprocalTC0LB`):**
A language `L` satisfies `SuperReciprocalTC0LB L` if for every linear depth slope `M ≥ 1`, there
exists an exponent denominator `k ≥ 1` such that `L` has no depth-`(M * k + 1)` near-linear
`O(n · n^{1/k})` `TC⁰` gate family. This strictly weakens a depth-independent `n^{1 + 1/k}` lower
bound (`¬ InNearLinearTC0 k L`) while still remaining strong enough to separate `NC¹ ⊄ TC⁰`. -/
def SuperReciprocalTC0LB (L : Word → Bool) : Prop :=
  ∀ M : Nat, 1 ≤ M → ∃ k : Nat, 1 ≤ k ∧ ¬ NearLinearTC0AtDepth (M * k + 1) k L

/-- **Wire-Count Super-Reciprocal Depth-Profile Lower Bound (`SuperReciprocalTC0WiresLB`):**
Wire-count analogue of `SuperReciprocalTC0LB`: for every linear depth slope `M ≥ 1`, there exists
`k ≥ 1` such that `L` has no depth-`(M * k + 1)` near-linear `O(n · n^{1/k})` `TC⁰` wire family. -/
def SuperReciprocalTC0WiresLB (L : Word → Bool) : Prop :=
  ∀ M : Nat, 1 ≤ M → ∃ k : Nat, 1 ≤ k ∧ ¬ NearLinearTC0WiresAtDepth (M * k + 1) k L

/-- Any fixed-exponent depth-independent `n^{1 + 1/k}` lower bound (`¬ InNearLinearTC0 k L`)
immediately implies `SuperReciprocalTC0LB L` (and similarly for wire count). -/
theorem depthIndependentTC0LB_implies_superReciprocal (L : Word → Bool) :
    ((∃ k : Nat, 1 ≤ k ∧ ¬ InNearLinearTC0 k L) → SuperReciprocalTC0LB L) ∧
    ((∃ k : Nat, 1 ≤ k ∧ ¬ InNearLinearTC0Wires k L) → SuperReciprocalTC0WiresLB L) := by
  constructor
  · rintro ⟨k, hk, hnot⟩ M _
    exact ⟨k, hk, fun hAt => hnot ((inNearLinearTC0_iff_exists_depth k L).mpr ⟨M * k + 1, hAt⟩)⟩
  · rintro ⟨k, hk, hnot⟩ M _
    exact ⟨k, hk, fun hAt =>
      hnot ((inNearLinearTC0Wires_iff_exists_depth k L).mpr ⟨M * k + 1, hAt⟩)⟩

/-- **Super-Reciprocal Lower Bound Separates `NC¹ ⊄ TC⁰` (`ct19_super_reciprocal_lb_separates_nc1_tc0`):**
If `wordProblemS5Word` satisfies `SuperReciprocalTC0LB` (beating `n^{1 + 1/k}` at depth `M * k + 1`
for every linear depth slope `M ≥ 1`), then `wordProblemS5Word ∉ InTC0`, `bfvpWord ∉ InTC0`, and
`∃ L, InNC1 L ∧ ¬ InTC0 L` (and identically for wire-bounded `InTC0Wires`). -/
theorem ct19_super_reciprocal_lb_separates_nc1_tc0 :
    (SuperReciprocalTC0LB wordProblemS5Word →
      ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
        (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
    (SuperReciprocalTC0WiresLB wordProblemS5Word →
      ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
        (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)) := by
  constructor
  · intro hSR
    have hns5 : ¬ InTC0 wordProblemS5Word := by
      intro hs5
      obtain ⟨d₀, A, c, hPoly⟩ := (inTC0_iff_exists_depthSizeBound wordProblemS5Word).mp hs5
      have hM : 1 ≤ max c 1 * (d₀ + 1) :=
        Nat.mul_pos (Nat.le_max_right c 1) (Nat.succ_pos d₀)
      obtain ⟨k, hk, hno⟩ := hSR (max c 1 * (d₀ + 1)) hM
      have hboot :=
        (ct19_s5_explicit_depth_bootstrapping (d₀ := d₀) (A := A) (c := c) hk).1 hPoly
      have hdep_eq : max c 1 * k * (d₀ + 1) + 1 = max c 1 * (d₀ + 1) * k + 1 := by
        rw [Nat.mul_right_comm]
      rw [hdep_eq] at hboot
      exact hno hboot
    have hnbf : ¬ InTC0 bfvpWord :=
      fun hbf => hns5 (inTC0_s5_iff_bfvp_iff_nc1_sub_tc0.1.mpr hbf)
    exact ⟨hns5, hnbf, ⟨wordProblemS5Word, wordProblemS5_in_nc1, hns5⟩⟩
  · intro hSR
    have hns5 : ¬ InTC0Wires wordProblemS5Word := by
      intro hs5
      obtain ⟨d₀, A, c, hPoly⟩ := (inTC0Wires_iff_exists_depthWireBound wordProblemS5Word).mp hs5
      have hM : 1 ≤ max c 1 * (d₀ + 1) :=
        Nat.mul_pos (Nat.le_max_right c 1) (Nat.succ_pos d₀)
      obtain ⟨k, hk, hno⟩ := hSR (max c 1 * (d₀ + 1)) hM
      have hboot :=
        (ct19_s5_explicit_depth_bootstrapping (d₀ := d₀) (A := A) (c := c) hk).2 hPoly
      have hdep_eq : max c 1 * k * (d₀ + 1) + 1 = max c 1 * (d₀ + 1) * k + 1 := by
        rw [Nat.mul_right_comm]
      rw [hdep_eq] at hboot
      exact hno hboot
    have hnbf : ¬ InTC0Wires bfvpWord :=
      fun hbf => hns5 (inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires.1.mpr hbf)
    exact ⟨hns5, hnbf, ⟨wordProblemS5Word, wordProblemS5_in_nc1, hns5⟩⟩

/-- **Chen–Tell Contrapositive Separation (`ct19_just_beyond_lb_separates_nc1_tc0`):**
*(Chen & Tell STOC 2019, Theorem 1.2 / Corollary 1.3)*
Unconditionally proves that `NC¹ ⊄ TC⁰` (and `NC¹ ⊄ TC⁰Wires`, ruling out ALL constant depths and
ALL polynomial sizes) follows from EITHER:
1. Any super-reciprocal depth-profile lower bound `SuperReciprocalTC0LB wordProblemS5Word`
   (resp. `SuperReciprocalTC0WiresLB wordProblemS5Word`), OR
2. Any fixed-exponent depth-independent `n^{1 + 1/k}` lower bound (`¬ InNearLinearTC0 k` /
   `DepthIndependentTC0LB`) for either `wordProblemS5Word` or `bfvpWord` (gates or wires). -/
theorem ct19_just_beyond_lb_separates_nc1_tc0 :
    ((SuperReciprocalTC0LB wordProblemS5Word ∨
        DepthIndependentTC0LB wordProblemS5Word ∨
        DepthIndependentTC0LB bfvpWord) →
      ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
        (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
    ((SuperReciprocalTC0WiresLB wordProblemS5Word ∨
        DepthIndependentTC0WiresLB wordProblemS5Word ∨
        DepthIndependentTC0WiresLB bfvpWord) →
      ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
        (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)) := by
  constructor
  · intro h
    rcases h with hSR | hDI_s5 | hDI_bf
    · exact ct19_super_reciprocal_lb_separates_nc1_tc0.1 hSR
    · obtain ⟨k, hk, hnot⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear _).mp hDI_s5
      exact allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.1 ⟨k, hk, Or.inl hnot⟩
    · obtain ⟨k, hk, hnot⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear _).mp hDI_bf
      exact allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.1 ⟨k, hk, Or.inr hnot⟩
  · intro h
    rcases h with hSR | hDI_s5 | hDI_bf
    · exact ct19_super_reciprocal_lb_separates_nc1_tc0.2 hSR
    · obtain ⟨k, hk, hnot⟩ := (depthIndependentTC0WiresLB_iff_exists_not_nearLinear _).mp hDI_s5
      exact allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.2 ⟨k, hk, Or.inl hnot⟩
    · obtain ⟨k, hk, hnot⟩ := (depthIndependentTC0WiresLB_iff_exists_not_nearLinear _).mp hDI_bf
      exact allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.2 ⟨k, hk, Or.inr hnot⟩

/-! ## Section 3: `TC⁰` NW-PRG, `CAPP` Derandomization & `NEXP ⊄ TC⁰` Bootstrapping Bridge -/

/-- **Uniform `TC⁰`-`CAPP` to `WilliamsComplexitySystem` Compilation Interface
(`CT19UniformTC0CAPPBridge`):**
Parameterizes the `DLOGTIME`-uniform compilation step of Chen–Tell (STOC 2019, §4–5) / Williams
(2014): given a `WilliamsComplexitySystem` and witness/defect/SAT bounds `S`, `D_bound`, `T_fast`,
bundles uniform defect-circuit construction for every `SuccinctTableVerifier`, the compiled
faster-than-brute-force UNSAT algorithm derived from deterministic `TC⁰`-`CAPP`, and the
superpolynomial speedup inequality `(S n + T_fast n + D_bound n + n + 1) * (n + 1)^2 < 2^n`.
No custom axioms are introduced; every consumer quantifies over this structure explicitly. -/
structure CT19UniformTC0CAPPBridge (sys : WilliamsComplexitySystem)
    (S D_bound T_fast : Nat → Nat) where
  -- Uniform defect-circuit specification for every succinct NEXP table verifier.
  defectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound
  -- Faster-than-brute-force UNSAT algorithm compiled from the deterministic TC0-CAPP derandomizer.
  compiledSAT : FasterThanBruteForceSAT D_bound T_fast
  -- Asymptotic subexponential runtime bound beating 2^n in the nondeterministic time hierarchy.
  subexpSpeedup : ∃ n₀ : Nat, ∀ n ≥ n₀,
    (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n

/-- **Bootstrapping to `TC⁰`-`CAPP` Derandomization and `NEXP` Easy-Witness Refutation
(`ct19_bootstrapping_to_nexp_vs_tc0`):**
Combines the unconditional `TC⁰` Nisan–Wigderson derandomization core with Williams' easy-witness
bridge (`PNP.EasyWitnessWilliamsBridge`) and `OracleCircuit` `CAPP` lower-bound extraction
(`PNP.HardnessVsRandomnessNW`):
1. **Unconditional `TC⁰` NW-PRG → deterministic `TC⁰`-`CAPP`:** Every `IsAvgCaseHardTC0` truth table
   for depth-`(d_c + 2)` yields a deterministic `nwTC0CAPPEstimator S f` approximating the
   acceptance probability of every depth-`d_c`, size-`s_c`, weight-`w_c` `TC0Circuit` to within
   `< 1 / invEps`.
2. **Unconditional `CAPP` → explicit hard truth table (Williams / IKW core):** Any deterministic
   `OracleCircuit` `CAPP` estimator (`IsCAPPEstimatorOracle`) combined with a dense circuit-avoiding
   test yields via `condExpSearchOracle` an explicit `2 ^ n`-bit truth table outside all `S`-bit
   circuits.
3. **Conditional `NEXP` easy-witness refutation (`CT19UniformTC0CAPPBridge`):** Inside any
   `WilliamsComplexitySystem`, whenever `CT19UniformTC0CAPPBridge sys S D_bound T_fast` holds,
   universal `S`-bit easy witnesses for all succinct `NEXP` verifiers (`∀ V, HasEasyWitnesses V S`)
   are refuted (`False`), separating `NEXP` from `S`-size circuits in `sys`. -/
theorem ct19_bootstrapping_to_nexp_vs_tc0 :
    (∀ {m d ℓ a d_c s_c w_c invEps : Nat} (_hm : 1 ≤ m)
        {S : Fin m → Finset (Fin d)} (_hDes : IsNWDesign m d ℓ a S)
        {f : (Fin ℓ → Bool) → Bool},
      IsAvgCaseHardTC0 ℓ (d_c + 2) (s_c + m * (2 * ℓ + 2 ^ a + 2) + 1)
        (max w_c 1) (invEps * m) f →
      ∀ D : TC0Circuit, D.WellFormed → D.varCount = m → D.depth ≤ d_c →
        D.gates.length ≤ s_c → D.maxAbsWeight ≤ w_c →
        let g := nwTC0CAPPEstimator S f D * 2 ^ m
        let u := acceptCount m (evalTC0Fin D) * 2 ^ d
        invEps * (if u ≤ g then g - u else u - g) < 2 ^ d * 2 ^ m) ∧
    (∀ {n S bitSize scale invErr : Nat} {A : Word → Bool},
      4 * 2 ^ n < invErr →
      ∀ {est : OracleCircuit.Circuit → Nat},
        IsCAPPEstimatorOracle A bitSize scale invErr est →
        ∀ D_avoid : OracleCircuit.Circuit,
          D_avoid.WellFormed → D_avoid.varCount = 2 ^ n →
          (OracleCircuit.encode D_avoid).length ≤ bitSize →
          (∀ y : Word, y.length = 2 ^ n → OracleCircuit.evaluate A D_avoid y = true →
            ∀ seed : Word, seed.length = S + 1 → oracleTruthTableGen n S seed ≠ y) →
          2 ^ (2 ^ n - 1) ≤
            ((wordsOfLen (2 ^ n)).filter (OracleCircuit.evaluate A D_avoid)).length →
          let y := condExpSearchOracle est (2 ^ n) D_avoid
          NearMaxCircuitAndLinearBounds.SolvesAvoid (fun _ => y) (oracleTruthTableGen n S)
            (S + 1) (2 ^ n) ∧
            ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
              (ConstructiveKarpLipton.evalTable n y) n S) ∧
    (∀ (sys : WilliamsComplexitySystem) (S D_bound T_fast : Nat → Nat),
      CT19UniformTC0CAPPBridge sys S D_bound T_fast →
      ¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) := by
  refine ⟨ct19_nw_tc0_derandomizes_capp,
    capp_derandomizer_yields_hard_truth_table_oracle,
    fun sys S D_bound T_fast hBridge hEasyAll =>
      williams_nexp_ntime_hierarchy_bridge sys hEasyAll hBridge.defectAll hBridge.compiledSAT
        hBridge.subexpSpeedup⟩

/-! ## Section 4: Sharpness & Known-Frontier Contrast (`IPS97` vs. `AK10` vs. Chen–Tell 2019) -/

/-- **Sharpness & "Just Beyond Known Lower Bounds" Contrast (`ct19_sharpness_vs_ips97_and_ak10`):**
Places the three regimes side by side to formalize why the Impagliazzo–Paturi–Saks (1997) `PARITY`
lower bound falls *just short* of Chen–Tell's bootstrapping trigger:
1. **Known IPS97 frontier (exponentially decaying exponent `1 / ((e + 1)^d - 1)`):** Under
   `IPSLayerCollapse c e`, depth-`(d + 1)` arbitrary-weight threshold circuits for `PARITY_n ⊕ b`
   require `n ^ ((e + 1)^d) ≤ (c * (C.wires + n)) ^ ((e + 1)^d - 1)`, with `(e + 1)^d - 1` growing
   unboundedly (`ips_exponent_unbounded`).
2. **Exponential vs. linear denominator gap (`ct19_exp_decay_vs_linear_decay_gap`):** For every
   exponential base `b ≥ 2` and linear depth slope `L ≥ 1`, there exists `d₀` such that
   `L * d + 1 < b ^ d` for all `d ≥ d₀`: exponentially decaying exponents `b^{-d}` shrink strictly
   faster than the reciprocal depth profile `1 / (L * d + 1)` required by Chen–Tell bootstrapping.
3. **Fixed-point boundary (`allender_koucky_depth_blowup_blocked_by_decaying_eps`):** Both the
   linear-decay profile `ipsLinearDecayProfile` (`n^{1 + 1/d}`) and the exponential-decay profile
   `ipsExpDecayProfile` (`n^{1 + 2^{-d}}`) are super-linear at every fixed depth, yet stay
   `≤ (n + 2) * natCeilRoot t (n + 2)` once depth increases from `d` to `k * d` (`c * t ≤ k`).
4. **Chen–Tell separation threshold:** Crossing from `1 / b^d` or `1 / d` to `SuperReciprocalTC0LB`
   (`n^{1 + 1/k}` at depth `M * k + 1` for every linear slope `M ≥ 1`) for `wordProblemS5Word`
   unconditionally separates `NC¹ ⊄ TC⁰` (and `NC¹ ⊄ TC⁰Wires`). -/
theorem ct19_sharpness_vs_ips97_and_ak10 :
    (∀ {c e : Nat}, IPSLayerCollapse c e → 1 ≤ c → ∀ d n : Nat, ∀ (C : Circuit n) (b : Bool),
      2 ≤ n → C.depth ≤ d + 1 → (∀ x, C.eval x = xor (parity x) b) →
      n ^ ((e + 1) ^ d) ≤ (c * (C.wires + n)) ^ ((e + 1) ^ d - 1)) ∧
    (∀ {e : Nat}, 1 ≤ e → ∀ t : Nat, ∃ d : Nat, t < (e + 1) ^ d - 1) ∧
    (∀ b L : Nat, 2 ≤ b → 1 ≤ L → ∃ d₀ : Nat, ∀ d ≥ d₀, L * d + 1 < b ^ d) ∧
    ((∀ d n : Nat,
        ipsLinearDecayProfile d n ≤ (n + 2) ^ 2 ∧
        ipsExpDecayProfile d n ≤ (n + 2) ^ 2) ∧
      DepthDependentSuperlinearLB ipsLinearDecayProfile ∧
      DepthDependentSuperlinearLB ipsExpDecayProfile ∧
      (∀ (c d t k : Nat), 1 ≤ c → 1 ≤ d → 1 ≤ t → c * t ≤ k → ∀ n : Nat,
        ipsLinearDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2) ∧
        ipsExpDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2))) ∧
    ((SuperReciprocalTC0LB wordProblemS5Word →
        ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
          (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
      (SuperReciprocalTC0WiresLB wordProblemS5Word →
        ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
          (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L))) :=
  ⟨ips_parity_depth_d_superlinear_wire_lb,
    ips_exponent_unbounded,
    fun _ L hb hL => ⟨2 * L + 2, ct19_exp_decay_vs_linear_decay_gap hb hL⟩,
    allender_koucky_depth_blowup_blocked_by_decaying_eps,
    ct19_super_reciprocal_lb_separates_nc1_tc0⟩

end PNP.CT19ThresholdBootstrappingTheorem
