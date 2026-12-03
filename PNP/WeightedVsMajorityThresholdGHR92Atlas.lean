/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3ThresholdCircuitCore
import PNP.GHRThresholdDepthHierarchyTheorem
import PNP.RazborovWigdersonDepth3ThresholdLB
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.ThresholdGateRestrictionCore

/-!
# Goldmann–Håstad–Razborov (1992) Atlas: Majority Gates vs. General Weighted Threshold Gates

This capstone atlas consolidates the complete four-module formalization of Goldmann, Håstad, and
Razborov (*Majority gates vs. general weighted threshold gates*, *Comput. Complexity* 2(4):277–300,
1992, `doi:10.1007/bf01200426`) together with live cross-module bridges to the repository's
published threshold-circuit hierarchy and lower-bound infrastructure:

1. **Muroga's Weight Bound & Strict Depth-1 Separation (`\widehat{LT}_1 ⊊ LT_1`):**
   - Hadamard's determinant inequality (`hadamard_det_sq_le`), Muroga's `2^{O(n log n)}` integer
     weight upper bound for every real-weighted linear threshold gate (`muroga_theorem`,
     `muroga_weight_bound_two_pow`), and the strict depth-1 separation `comparisonWord ∈ LT_1 \
     \widehat{LT}_1` (`comparison_ltf_weight_ge`, `hat_lt1_strict_subset_lt1`).
2. **Weighted-to-Majority Depth-2 Collapse (`LT_1 ⊆ \widehat{LT}_2`, `\widehat{LT}_1 ∘ LT_1 ⊆ \widehat{LT}_2`):**
   - Chebyshev prime-counting lower bound, carry-window signed-binary bit-slicing, and small-weight
     CRT pointwise gate simulation (`ghr_theorem3_circuit`, `ghr_theorem4_circuit`,
     `lt1_subset_hat_lt2`, `hat_lt1_comp_lt1_subset_hat_lt2`), plus an explicit `O(n²)`-gate,
     `O(n)`-weight depth-2 circuit witness for `n`-bit binary comparison
     (`comparison_in_hat_lt2_quadratic`, `comparisonWord_in_hat_lt2`).
3. **Depth-`d` Hierarchy Collapse (`LT_{d+1} ⊆ \widehat{LT}_{d+2}`) & Exact `TC^0` Weight-Invariance:**
   - Top-down DAG collapse induction (`ghr_top_down_collapse_poly`,
     `ghr_realThreshCircuit_collapse`, `lt_d_subset_hat_lt_d_succ`), fixed-depth polynomial-weight
     vs. unweighted-majority equivalence (`inHatLTd_iff_inUnweightedMajDepth`), and the four-way
     exact equivalence `InRealTC0 L ↔ InHatTC0 L ↔ InUnweightedMajTC0 L ↔ InTC0 L`
     (`tc0_weight_invariance_iff`).
4. **General Discriminator Lemma & Depth-2 vs. Depth-3 Lower-Bound Bridges:**
   - General weighted/unweighted majority discriminator lemma (`weighted_maj_discriminator_lemma`,
     `unweighted_maj_discriminator_lemma`) and exponential `MAJ ∘ AND` / `MAJ ∘ AND_k` lower bounds
     for `IP_2` (`ip2_maj_and_weight_exp_lb`, `ip2_unweighted_maj_and_exp_lb`,
     `ip2_unweighted_maj_andk_exp_lb`).
   - Live bridges to:
     - `PNP.ThresholdAndNaturalProofsFrontier` (`ip2_depth2_tc0_exp_lower_bound`,
       `ip2_in_TC0_depth3`, `parity_separates_TC0_from_AC0_3`, `ip2Word_in_TC0`),
     - `PNP.ThresholdGateRestrictionCore` (`depth_le_one_not_parity`,
       `parity_depth2_linear_gates`, `parity_wires_ge`),
     - `PNP.Depth3ThresholdCircuitCore` and `PNP.RazborovWigdersonDepth3ThresholdLB`
       (`gipMajCircuit_computes`, `rw_quasipoly_lb_majTop`, `rw_quasipoly_lb_log`).

## Scope Notes

- All results are non-uniform: the top-down collapse produces polynomial-size, polynomial-weight
  depth-`(d + 2)` circuits for every fixed depth `d` with explicit recursive polynomial degree
  bounds; uniform `DLOGTIME`-uniform `TC^0` weight-reduction (Hesse–Allender–Barrington / Chiu–
  Davida–Litow) is not claimed here.
- Our `comparison_in_hat_lt2_quadratic` witness uses `2 n² + 1` gates and weight `≤ 96 n + 2`
  (for `1 ≤ n`), providing an explicit polynomial-weight `\widehat{LT}_2` realization; the tighter
  `O(n / log n)` gate construction of Alon–Bruck / Hofmeister–Huhn is outside the scope of this
  formalization.
- The `IP_2` exponential lower bound applies to depth-2 `MAJ ∘ AND` (unbounded-fan-in bottom
  conjunctions) and `MAJ ∘ LTF` with polynomially bounded bottom weights (bridged from
  `ThresholdAndNaturalProofsFrontier`), contrasting with `IP_2 ∈ \widehat{LT}_3` (`InTC0`).

## References

- Mikael Goldmann, Johan Håstad, and Alexander Razborov, *Majority gates vs. general weighted
  threshold gates*, Comput. Complexity 2(4):277–300, 1992, `doi:10.1007/bf01200426`.
- Saburo Muroga, *Threshold Logic and Its Applications*, Wiley-Interscience, 1971.
- Alexander A. Razborov and Avi Wigderson, *`n^{Ω(log n)}` lower bounds on the size of depth-3
  threshold circuits with AND gates at the bottom*, Inform. Process. Lett. 45(6):303–307, 1993.
-/

namespace PNP.WeightedVsMajorityThresholdGHR92Atlas

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.GHRWeightBoundMurogaCore
open PNP.GHRWeightedToUnweightedMajCore
open PNP.GHRThresholdDepthHierarchyTheorem

/-! ## Section 1: Cross-Module Threshold-Circuit Bridges -/

/-- **Bridge to `PNP.ThresholdGateRestrictionCore`:**
combining depth-1 parity impossibility (`depth_le_one_not_parity`), depth-2 linear-gate parity
construction (`parity_depth2_linear_gates`), and the GHR depth-1 weight separation
(`hat_lt1_strict_subset_lt1`) shows two orthogonal separations at depth 1 vs. depth 2:
`PARITY_n` lies outside `LT_1` (even with arbitrary weights) for `n ≥ 2` yet has linear-gate
depth-2 threshold circuits, whereas `Comparison_n` lies in `LT_1 \ \widehat{LT}_1` yet collapses
into `\widehat{LT}_2` with `2 n² + 1` gates and `O(n)` weights (for `1 ≤ n`). -/
theorem parity_and_comparison_depth1_depth2_landscape (n : Nat) :
    ((2 ≤ n → ∀ (C : ThresholdGateRestrictionCore.Circuit n),
        C.depth ≤ 1 → ∀ b : Bool,
          ¬ ∀ x, C.eval x = xor (ThresholdGateRestrictionCore.parity x) b) ∧
      (∃ C : ThresholdGateRestrictionCore.Circuit n,
        C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
        ∀ x, C.eval x = ThresholdGateRestrictionCore.parity x)) ∧
    ((∃ g : RealLTF (2 * n), ∀ x, g.eval x = comparisonFn n x) ∧
      (1 ≤ n → ∀ g : LTFGate (2 * n), (∀ x, g.eval x = comparisonFn n x) →
        2 ^ (n - 1) ≤ ltfMaxWeight g) ∧
      (1 ≤ n → ∃ C : IntThreshCircuit (2 * n) 1,
        C.size = 2 * n * n + 1 ∧ C.maxWeight ≤ 96 * n + 2 ∧
        ∀ x, C.eval x = comparisonFn n x)) := by
  refine ⟨⟨fun hn C hd b => ThresholdGateRestrictionCore.depth_le_one_not_parity hn C hd b,
      ThresholdGateRestrictionCore.parity_depth2_linear_gates n⟩,
    ⟨⟨ltfToReal (comparisonLTF n), fun x => (comparison_in_LT1 n x).2⟩,
      fun hn g hg => (comparison_ltf_weight_ge g hg).2.1 hn,
      fun hn =>
        (let ⟨C, hev, hsz, hW⟩ := comparison_in_hat_lt2_quadratic hn
        ⟨C, hsz, hW, hev⟩)⟩⟩

/-- **Bridge to `PNP.ThresholdAndNaturalProofsFrontier`:**
every language in `InTC0` (including `parityWord` and `ip2Word`) lies in all four equivalent
constant-depth threshold characterizations (`InRealTC0`, `InHatTC0`, `InUnweightedMajTC0`, `InTC0`),
and `PARITY` strictly separates `InRealTC0` / `InHatTC0` from `InAC0_3`. -/
theorem tc0_weight_invariance_benchmarks :
    (InRealTC0 parityWord ∧ InHatTC0 parityWord ∧ InUnweightedMajTC0 parityWord ∧
      InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (InRealTC0 ip2Word ∧ InHatTC0 ip2Word ∧ InUnweightedMajTC0 ip2Word ∧ InTC0 ip2Word) := by
  have hpar := parity_separates_TC0_from_AC0_3
  have hp_hat : InHatTC0 parityWord := (tc0_weight_invariance_iff parityWord).2.2.mpr hpar.1
  have hp_real : InRealTC0 parityWord := (tc0_weight_invariance_iff parityWord).1.mpr hp_hat
  have hp_maj : InUnweightedMajTC0 parityWord :=
    (tc0_weight_invariance_iff parityWord).2.1.mp hp_hat
  have hip_hat : InHatTC0 ip2Word := (tc0_weight_invariance_iff ip2Word).2.2.mpr ip2Word_in_TC0
  have hip_real : InRealTC0 ip2Word := (tc0_weight_invariance_iff ip2Word).1.mpr hip_hat
  have hip_maj : InUnweightedMajTC0 ip2Word :=
    (tc0_weight_invariance_iff ip2Word).2.1.mp hip_hat
  exact ⟨⟨hp_real, hp_hat, hp_maj, hpar.1, hpar.2.1⟩,
    ⟨hip_real, hip_hat, hip_maj, ip2Word_in_TC0⟩⟩

/-- **Bridge to `PNP.Depth3ThresholdCircuitCore` and `PNP.RazborovWigdersonDepth3ThresholdLB`:**
combining GHR's `MAJ ∘ AND` exponential lower bound for `IP_2` (`2^{Ω(n)}`), the published
`MAJ ∘ LTF` depth-2 lower bound for `IP_2`, the `GIP` depth-3 `THR ∘ MAJ ∘ AND_k` upper bound, and
Razborov–Wigderson's `N^{Ω(log N)}` lower bound for depth-3 `MAJ ∘ SYM ∘ AND` (and hence
`MAJ ∘ MAJ ∘ AND`) circuits computing `GIP ∘ XOR`. -/
theorem depth2_and_depth3_threshold_lb_bridge :
    (∀ (n : Nat), 1 ≤ n →
      ∀ (s : Nat) (u : UnweightedMajGate s) (bottom : Fin s → ANDLitGate (2 * n)),
        (∀ z : BoolVec (2 * n), u.eval (fun j => (bottom j).eval z) = ip2Vec n z) →
        2 ^ (n / 2) ≤ 8 * u.wires.length) ∧
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    (∀ (k n : Nat) (y : Fin k → Fin n → Bool),
      (Depth3ThresholdCircuitCore.gipMajCircuit k n).eval
        (Depth3ThresholdCircuitCore.nofAssign y) = BPSNOFDiscrepancyAndGIPBounds.gip k n y) ∧
    (∀ (m : Nat), 5 ≤ m →
      ∀ (C : Depth3ThresholdCircuitCore.Depth3Circuit
        (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m)))),
      C.IsMajTop → 0 ≤ C.θ → C.θ ≤ C.s + 1 →
      C.Computes (Depth3ThresholdCircuitCore.rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m))) →
      2 ^ (4 * m * (m + 1)) ≤ C.size ∧
      2 ^ (Nat.log 2 (RazborovWigdersonDepth3ThresholdLB.rwInputLen m) ^ 2 / 43) ≤ C.size) := by
  refine ⟨fun n hn s u bottom hcomp => ip2_unweighted_maj_and_exp_lb hn u bottom hcomp,
    fun n W C hW hcomp => (ip2_depth2_tc0_exp_lower_bound n W C hW hcomp).2,
    Depth3ThresholdCircuitCore.gipMajCircuit_computes,
    fun m hm C hmaj hθ0 hθ1 hcomp => ?_⟩
  have hW : C.topWeight ≤ 4 * C.size + 1 := by
    have h1 := C.topWeight_le_of_majTop hmaj hθ0 hθ1
    have h2 := C.s_le_size
    omega
  exact ⟨RazborovWigdersonDepth3ThresholdLB.rw_quasipoly_lb_majTop hm C hmaj hθ0 hθ1 hcomp,
    RazborovWigdersonDepth3ThresholdLB.rw_quasipoly_lb_log hm C hW hcomp⟩

/-! ## Section 2: Unified Goldmann–Håstad–Razborov (1992) Atlas Package -/

/-- Unified formalization package bundling every pillar of Goldmann, Håstad, and Razborov (1992)
together with the cross-module threshold-circuit bridges. -/
structure WeightedVsMajorityThresholdGHR92AtlasPackage : Prop where
  -- Pillar 1a (Hadamard & Muroga): every real linear threshold gate on `n` bits is equivalent to
  -- an integer linear threshold gate with `ltfMaxWeight g' ^ 2 ≤ (n + 1) ^ (n + 1)` and
  -- `ltfMaxWeight g' ≤ 2 ^ murogaBitBound n`.
  muroga_weight_upper_bound :
    ∀ (n : Nat) (g : RealLTF n),
      ∃ g' : LTFGate n,
        (∀ x, g'.eval x = g.eval x) ∧
        ltfMaxWeight g' ^ 2 ≤ (n + 1) ^ (n + 1) ∧
        ltfMaxWeight g' ≤ 2 ^ murogaBitBound n
  -- Pillar 1b (Depth-1 Separation `\widehat{LT}_1 ⊊ LT_1`): `comparisonWord` belongs to `LT_1`
  -- and requires exponential depth-1 weight (`≥ 2^{n-1}`), so `\widehat{LT}_1 ⊊ LT_1`.
  depth1_weight_separation :
    (∀ L, InHatLT1 L → InLT1 L) ∧
    (∃ L, InLT1 L ∧ ¬ InHatLT1 L) ∧
    (InLT1 comparisonWord ∧ ¬ InHatLT1 comparisonWord)
  -- Pillar 2a (GHR Theorems 3 & 4): every `LT_1` gate and every `\widehat{LT}_1 ∘ LT_1` circuit
  -- collapses into `\widehat{LT}_2` (and depth-2 pure unweighted majority circuits) with explicit
  -- polynomial size and weight bounds.
  depth2_collapse_theorems :
    (∀ {n s : Nat} (top : LTFGate s) (bottom : Fin s → RealLTF n),
      ∃ C : IntThreshCircuit n 1,
        (∀ x, C.eval x = top.eval (fun a => (bottom a).eval x)) ∧
        C.size ≤ ghrCollapseSizeBound n s (ltfMaxWeight top) ∧
        C.maxWeight ≤ ghrCollapseWeightBound n s (ltfMaxWeight top)) ∧
    (∀ L, InLT1 L → InHatLTd 1 L ∧ InUnweightedMajDepth 1 L) ∧
    (∀ L, InHatLT1CompLT1 L → InHatLTd 1 L ∧ InUnweightedMajDepth 1 L)
  -- Pillar 2b (Concrete `O(n²)` `\widehat{LT}_2` Witness for Binary Comparison): `Comparison_n`
  -- lies in `\widehat{LT}_2` (and depth-2 unweighted majority) with `2 n² + 1` gates and
  -- `maxWeight ≤ 96 n + 2` (for `1 ≤ n`), separating `\widehat{LT}_1 ⊊ \widehat{LT}_2`.
  comparison_depth2_witness :
    (∀ n, 1 ≤ n → ∃ C : IntThreshCircuit (2 * n) 1,
      C.size = 2 * n * n + 1 ∧ C.maxWeight ≤ 96 * n + 2 ∧
      ∀ x, C.eval x = comparisonFn n x) ∧
    (InHatLTd 1 comparisonWord ∧ InUnweightedMajDepth 1 comparisonWord ∧
      ¬ InHatLT1 comparisonWord)
  -- Pillar 3a (GHR Main Theorem, Theorem 1: `LT_{d+1} ⊆ \widehat{LT}_{d+2}`): for every fixed
  -- depth `d`, every real-weighted threshold circuit of depth `d + 1` collapses to depth `d + 2`
  -- polynomial-weight and unweighted-majority circuits.
  depth_hierarchy_collapse :
    (∀ d : Nat, ∃ (A e : Nat), 1 ≤ A ∧
      ∀ (n : Nat) (C : RealThreshCircuit n d),
        ∃ C' : IntThreshCircuit n (d + 1),
          (∀ x, C'.eval x = C.eval x) ∧
          C'.size ≤ A * (n + C.size + 2) ^ e ∧
          C'.maxWeight ≤ A * (n + C.size + 2) ^ e) ∧
    (∀ (d : Nat) (L : Word → Bool), InLTd d L →
      InHatLTd (d + 1) L ∧ InUnweightedMajDepth (d + 1) L)
  -- Pillar 3b (Fixed-Depth Majority Equivalence & Exact `TC^0` Weight-Invariance):
  -- `\widehat{LT}_{d+1} = \mathrm{MAJ}_{d+1}` at every depth `d`, and
  -- `InRealTC0 L ↔ InHatTC0 L ↔ InUnweightedMajTC0 L ↔ InTC0 L`.
  tc0_weight_invariance :
    (∀ (d : Nat) (L : Word → Bool), InHatLTd d L ↔ InUnweightedMajDepth d L) ∧
    (∀ L : Word → Bool,
      (InRealTC0 L ↔ InHatTC0 L) ∧
      (InHatTC0 L ↔ InUnweightedMajTC0 L) ∧
      (InHatTC0 L ↔ InTC0 L))
  -- Pillar 4 (General Discriminator Lemma & `IP_2` Exponential `MAJ ∘ AND` Lower Bound):
  -- every `MAJ ∘ AND` (and `MAJ ∘ AND_k`) circuit computing `IP_2` requires `2^{Ω(n)}` weight/fan-in,
  -- contrasting with `IP_2 ∈ \widehat{LT}_3` (`InTC0`).
  discriminator_and_ip2_lb :
    (∀ {n s : Nat} (top : LTFGate s) (gs : Fin s → BoolVec n → Bool) (f : BoolVec n → Bool),
      (∀ x, top.eval (fun j => gs j x) = f x) →
      ∀ (μPos μNeg : BoolVec n → ℝ),
        (∀ x, 0 ≤ μPos x) → (∀ x, 0 ≤ μNeg x) →
        (∑ x : BoolVec n, μPos x = 1) → (∑ x : BoolVec n, μNeg x = 1) →
        (∀ x, μPos x ≠ 0 → f x = true) → (∀ x, μNeg x ≠ 0 → f x = false) →
        0 < top.weightSum ∧ ∃ j : Fin s,
          (1 : ℝ) / (top.weightSum : ℝ) ≤
            |(∑ x : BoolVec n, μPos x * bitReal (gs j x)) -
             (∑ x : BoolVec n, μNeg x * bitReal (gs j x))|) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∀ (s : Nat) (top : LTFGate s) (bottom : Fin s → ANDLitGate (2 * n)),
        (∀ z : BoolVec (2 * n), top.eval (fun j => (bottom j).eval z) = ip2Vec n z) →
        2 ^ (n / 2) ≤ 8 * top.weightSum) ∧
    (∀ (n k : Nat), 1 ≤ n →
      ∀ (s : Nat) (u : UnweightedMajGate s) (bottom : Fin s → ANDkGate (2 * n) k),
        (∀ z : BoolVec (2 * n), u.eval (fun j => (bottom j).eval z) = ip2Vec n z) →
        2 ^ (n / 2) ≤ 8 * u.wires.length)
  -- Pillar 5 (Cross-Module Bridges): live integration with `ThresholdGateRestrictionCore`,
  -- `ThresholdAndNaturalProofsFrontier`, `Depth3ThresholdCircuitCore`, and
  -- `RazborovWigdersonDepth3ThresholdLB`.
  threshold_circuit_bridges :
    (InRealTC0 parityWord ∧ InHatTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (InRealTC0 ip2Word ∧ InHatTC0 ip2Word ∧ InTC0 ip2Word) ∧
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    (∀ (m : Nat), 5 ≤ m →
      ∀ (C : Depth3ThresholdCircuitCore.Depth3Circuit
        (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m)))),
      C.IsMajTop → 0 ≤ C.θ → C.θ ≤ C.s + 1 →
      C.Computes (Depth3ThresholdCircuitCore.rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m))) →
      2 ^ (4 * m * (m + 1)) ≤ C.size ∧
      2 ^ (Nat.log 2 (RazborovWigdersonDepth3ThresholdLB.rwInputLen m) ^ 2 / 43) ≤ C.size)

/-- **Master Theorem (`weighted_vs_majority_threshold_ghr92_atlas`):**
instantiates the complete Goldmann–Håstad–Razborov (1992) formalization package with zero custom
axioms and live bridges across the repository's threshold-circuit frontier. -/
theorem weighted_vs_majority_threshold_ghr92_atlas :
    WeightedVsMajorityThresholdGHR92AtlasPackage where
  muroga_weight_upper_bound := fun n g => by
    obtain ⟨g', hsq, hev⟩ := muroga_theorem g
    have hpow' : ltfMaxWeight g' ≤ 2 ^ murogaBitBound n := by
      have hsq_pow : (n + 1) ^ (n + 1) ≤ (2 ^ murogaBitBound n) ^ 2 := by
        have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (n + 1)
        have h1 : (n + 1) ^ (n + 1) ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (n + 1) :=
          Nat.pow_le_pow_left (le_of_lt hlt) (n + 1)
        have h2 : (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (n + 1) =
            2 ^ ((Nat.log 2 (n + 1) + 1) * (n + 1)) := (Nat.pow_mul 2 _ _).symm
        have h3 : (2 ^ murogaBitBound n) ^ 2 = 2 ^ (2 * murogaBitBound n) := by
          rw [← Nat.pow_mul, Nat.mul_comm]
        rw [h3]
        refine le_trans (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) ?_)
        unfold murogaBitBound
        have hcomm : (Nat.log 2 (n + 1) + 1) * (n + 1) = (n + 1) * (Nat.log 2 (n + 1) + 1) :=
          Nat.mul_comm _ _
        omega
      exact nat_sq_le_iff (le_trans hsq hsq_pow)
    exact ⟨g', hev, hsq, hpow'⟩
  depth1_weight_separation :=
    ⟨fun _ h => inHatLT1_subset_inLT1 h,
      ⟨comparisonWord, comparisonWord_in_LT1, comparisonWord_not_in_HatLT1⟩,
      comparisonWord_in_LT1, comparisonWord_not_in_HatLT1⟩
  depth2_collapse_theorems :=
    ⟨fun top bottom => ghr_theorem4_circuit top bottom,
      fun _ h => lt1_subset_hat_lt2 h,
      fun _ h => hat_lt1_comp_lt1_subset_hat_lt2 h⟩
  comparison_depth2_witness :=
    ⟨fun _ hn =>
        (let ⟨C, hev, hsz, hW⟩ := comparison_in_hat_lt2_quadratic hn
        ⟨C, hsz, hW, hev⟩),
      comparisonWord_in_hat_lt2⟩
  depth_hierarchy_collapse :=
    ⟨ghr_realThreshCircuit_collapse, fun _ _ h => lt_d_subset_hat_lt_d_succ h⟩
  tc0_weight_invariance :=
    ⟨inHatLTd_iff_inUnweightedMajDepth, tc0_weight_invariance_iff⟩
  discriminator_and_ip2_lb :=
    ⟨fun top gs f hcomp μPos μNeg hPnn hNnn hPsum hNsum hPsupp hNsupp =>
        weighted_maj_discriminator_lemma top gs f hcomp μPos μNeg hPnn hNnn hPsum hNsum
          hPsupp hNsupp,
      fun _ hn _ top bottom hcomp => ip2_maj_and_weight_exp_lb hn top bottom hcomp,
      fun _ _ hn _ u bottom hcomp => ip2_unweighted_maj_andk_exp_lb hn u bottom hcomp⟩
  threshold_circuit_bridges := by
    have hb := tc0_weight_invariance_benchmarks
    have hlb := depth2_and_depth3_threshold_lb_bridge
    exact ⟨⟨hb.1.1, hb.1.2.1, hb.1.2.2.2.2⟩, ⟨hb.2.1, hb.2.2.1, hb.2.2.2.2⟩, hlb.2.1, hlb.2.2.2⟩

end PNP.WeightedVsMajorityThresholdGHR92Atlas
