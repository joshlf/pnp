/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KST16ShiftedPartialsAndPruningCore
import PNP.KST16ComposedNWPolynomialCore
import PNP.KST16AlmostCubicAndHighDegLBTheorem
import PNP.Depth3CharZeroArithmeticAtlas
import PNP.UnrestrictedDepth4AndMultiRicAtlas
import PNP.AlgebraicNaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Almost-Cubic Depth-3 Arithmetic Circuit Complexity Atlas (`KST '16`)

This capstone synthesis atlas unifies our characteristic-free mechanization of Neeraj Kayal,
Chandan Saha, and Sébastien Tavenas (*An Almost Cubic Lower Bound for Depth Three Arithmetic
Circuits*, *ICALP* 2016, LIPIcs **55**:33:1–15, `doi:10.4230/LIPIcs.ICALP.2016.33`; full version
ECCC TR16-006) with the surrounding depth-3, depth-4, algebraic, and complexity-theoretic barrier
modules in `PNP`:

1. **Unrestricted Non-Homogeneous `ΣΠΣ` Almost-Cubic Bound & Symmetric Circuits (Section 1):**
   - Closes the quadratic `Ω(N²)` open frontier recorded in `PNP.Depth3CharZeroArithmeticAtlas` for
     unbounded-bottom-fan-in non-homogeneous depth-3 arithmetic circuits: over **every field
     `[Field F]`**, the explicit homogeneous multilinear `InVNP` polynomial family `kstPolyFamily F`
     (constructed via characteristic-free rank-DP, one-hot DP, and `k`-layer mod-`q` DP witness
     circuits) requires `Ω(N³ / (ln N)²)` multiplicative complexity and total size
     (`kst16_theorem1_almost_cubic_depth3_lb`, `kst16_theorem1_vnp_almost_cubic_package`).
   - Proves Shpilka's (2001) symmetric circuit near-quadratic lower bound `Ω(n² / (ln n)²)` over
     every field with `|F| > m` (and hence every `[Infinite F]`) via an arbitrary-field Ben-Or
     Lagrange interpolation reduction (`benOr_symmetric_to_sigmaPiSigma_anyField`,
     `kst16_theorem2_symmetric_circuit_lb_anyField`, `kst16_theorem2_symmetric_circuit_lb_infinite`).
2. **High-Degree (`d ≥ n`) Homogeneous `ΣΠΣ` Exponential Bound & `LayeredABP` Witness (Section 2):**
   - For every field `[Field F]`, every `n ≥ 1085440`, and every degree `d ≥ n`, exhibits the
     explicit `n`-variate degree-`d` homogeneous polynomial `hdTargetPoly F hn d`, computed by an
     explicit width-`1024`, `d`-layer `LayeredABP` of edge size `1048576 * d` (`poly(n, d)`), yet
     requiring size at least `2 ^ (4 * (n / 1085440))` (`2 ^ Ω(n)`) for every homogeneous depth-3
     circuit `HomogSigmaPiSigma F n d` (`kst16_theorem3_high_deg_abp_package`).
3. **Sharp Side-Condition Witnesses and Counterexamples (Section 3):**
   - Bundles the formal counterexamples justifying every repaired side condition in our
     formalization:
     - small-block guard `Nat.choose (max r k) k` in `Obs. 9` / `Lemmas 8 & 22`
       (`obs9_lemma22_small_blocks_counterexample`),
     - nonzero `Y`-free factor guard `h ≠ 0` in `Lemma 21` (`lemma21_zero_factor_counterexample`),
     - open Hamming ball radius `R = ⌈k / 5⌉ - 1` in `Claim 25`
       (`claim25_closed_ball_overshoot_counterexample`),
     - elementary Hoeffding overlap tail vs. floor-slack Chernoff in `Claim 15`
       (`claim15_chernoff_floor_slack_witness`), and
     - floor-based Bertrand prime existence vs. ceiling overshoot at `x = 5 / 2`
       (`bertrand_ceil_overshoot_counterexample`).
4. **Unconditional Multi-Paradigm Synthesis & Barrier Panorama (Section 4):**
   - Pairs all KST '16 theorems unconditionally (zero Peano consistency hypothesis) with
     `shpilka_wigderson_depth3_char_zero_grand_atlas`,
     `unconditional_unrestricted_depth4_and_multiric_synthesis`,
     `five_barriers_p_vs_np_and_vp_synthesis`, `algebrization_prevents_p_eq_np_and_p_neq_np`,
     `razborov_rudich_natural_proofs_barrier`, and `v0_vtc0_vnc1_unconditional_witnessing_contrast`.
5. **Grand Frontier Capstone (Section 5):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final grand-capstone theorem `kst16_almost_cubic_depth3_grand_capstone`, combining the
     unconditional KST '16 suite with `four_barrier_and_escape_route_synthesis`.

## Scope & Open Frontier
All algebraic lower bounds in Sections 1–4 are unconditional over arbitrary fields `[Field F]` and
rely only on Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`). While
Theorem 1 breaks the quadratic `Ω(N²)` depth-3 barrier to `Ω(N³ / (ln N)²)` for an explicit `InVNP`
family, proving super-cubic `ω(N³)` or super-polynomial lower bounds for unrestricted
non-homogeneous depth-3 arithmetic circuits over fields of characteristic zero — or breaking the
quadratic barrier for a family inside `VP` such as `Det_n` — remains open and is not claimed here.
-/

namespace PNP.AlmostCubicDepth3ArithmeticKST16Atlas

open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.KST16ShiftedPartialsAndPruningCore
open PNP.KST16ComposedNWPolynomialCore
open PNP.KST16AlmostCubicAndHighDegLBTheorem
open PNP.Depth3CharZeroArithmeticAtlas
open PNP.UnrestrictedDepth4AndMultiRicAtlas
open PNP.AlgebraicNaturalProofs
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis
open PNP.IteratedMatrixMultCore
open PNP.IdealProofSystem

/-! ## Section 1: Almost-Cubic Unrestricted `ΣΠΣ` (`Theorem 1`) & Symmetric Circuits (`Theorem 2`) -/

/-- **KST '16 Theorems 1 & 2 Suite (`kst16_theorem1_and_theorem2_suite`):**
Over **every field `[Field F]`**:
1. The explicit homogeneous multilinear polynomial family `kstPolyFamily F` belongs to `InVNP F`
   and requires `Ω(N³ / (ln N)²)` multiplicative complexity and total size for every unrestricted
   non-homogeneous `SigmaPiSigma` circuit (`N = 30 * m₀`), breaking the quadratic `Ω(N²)` barrier.
2. In Case 2 (at most `m₀` heavy gates), `Lemma 12` forces strictly super-cubic `> (9 * m₀) ^ 3`
   positive-fan-in gates, total top fan-in, bottom product wires, and total size.
3. Every symmetric circuit `SymmetricCircuit F (30 * m₀)` of size `m` over any field with
   `|F| > m` (witnessed by `pts : Fin (m + 1) ↪ F`) reduces via Ben-Or interpolation to a
   `SigmaPiSigma` circuit of size `m + 1` and uniform fan-in `m`, yielding the near-quadratic
   `Ω(n² / (ln n)²)` lower bound `Theorem 2` (and unconditionally over every `[Infinite F]`). -/
theorem kst16_theorem1_and_theorem2_suite :
    (∀ (F : Type) [Field F],
      InVNP F (kstPolyFamily F) ∧
      (∀ (m₀ : ℕ) (hn : kstN0 ≤ 9 * m₀),
        (kstTargetPoly F m₀ hn).IsHomogeneous (9 * m₀ + kstK m₀ + kstQ m₀ * (160 * kstK m₀)) ∧
        (∀ μ ∈ (kstTargetPoly F m₀ hn).support, ∀ v : Fin (30 * m₀), μ v ≤ 1) ∧
        (∀ C : SigmaPiSigma F (30 * m₀), C.toMvPoly = kstTargetPoly F m₀ hn →
          ((30 * m₀ : ℕ) : ℝ) ^ 3 ≤
            40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) ∧
          ((30 * m₀ : ℕ) : ℝ) ^ 3 ≤
            40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaTotalSize C : ℝ)))) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
      (C : SigmaPiSigma F (30 * m₀)),
      C.toMvPoly = kstTargetPoly F m₀ hn →
      (C.gates.filter fun G => kstDThr m₀ ≤ gateXDeg m₀ G).length ≤ m₀ →
      (9 * m₀) ^ 3 < C.size ∧ (9 * m₀) ^ 3 < sigmaPiSigmaBottomProdWires C) ∧
    (∀ (F : Type) [Field F] {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) (S : SymmetricCircuit F (30 * m₀)),
      S.toMvPoly = kstTargetPoly F m₀ hn →
      (Fin (S.size + 1) ↪ F) →
      kstDThr m₀ ≤ S.size ∧
      ((9 * m₀ : ℕ) : ℝ) ^ 2 ≤ 100000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 * (S.size : ℝ)) ∧
    (∀ (F : Type) [Field F] [Infinite F] {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
      (S : SymmetricCircuit F (30 * m₀)),
      S.toMvPoly = kstTargetPoly F m₀ hn →
      kstDThr m₀ ≤ S.size ∧
      ((9 * m₀ : ℕ) : ℝ) ^ 2 ≤ 100000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 * (S.size : ℝ)) :=
  ⟨fun F _ => kst16_theorem1_vnp_almost_cubic_package F,
    fun _F _ _ _ hn C hC hh =>
      let h := kst16_lemma12_case2_supercubic hn C hC hh
      ⟨h.2.1, h.2.2.1⟩,
    fun _F _ _ hn S hS pts => kst16_theorem2_symmetric_circuit_lb_anyField hn S hS pts,
    fun _F _ _ _ hn S hS => kst16_theorem2_symmetric_circuit_lb_infinite hn S hS⟩

/-! ## Section 2: High-Degree (`d ≥ n`) Homogeneous `ΣΠΣ` Exponential Bound (`Theorem 3`) -/

/-- **KST '16 Theorem 3 High-Degree Homogeneous Depth-3 & `LayeredABP` Suite
(`kst16_theorem3_high_deg_abp_suite`):**
Over **every field `[Field F]`**, for every `n ≥ hdBlockSize = 1085440` and every degree `d ≥ n`:
1. `hdTargetPoly F hn d` is homogeneous of exact degree `d`,
2. computed by an explicit width-`1024`, `d`-layer `LayeredABP` of edge size `1048576 * d`,
3. achieves the full `Corollary 24` / `Lemma 23` shifted-partial dimension lower bound, and
4. forces exponential top fan-in `2 ^ (4 * (n / 1085440)) ≤ C.size` on every homogeneous depth-3
   circuit `HomogSigmaPiSigma F n d`. -/
theorem kst16_theorem3_high_deg_abp_suite :
    (∀ (F : Type) [Field F] {n d : ℕ} (hn : hdBlockSize ≤ n), n ≤ d →
      (hdTargetPoly F hn d).IsHomogeneous d ∧
      (∃ A : LayeredABP F n hdW d,
        A.eval ⟨0, by unfold hdW; omega⟩ ⟨0, by unfold hdW; omega⟩ = hdTargetPoly F hn d ∧
        A.size = d * (hdW * hdW)) ∧
      (∀ C : HomogSigmaPiSigma F n d, C.eval = hdTargetPoly F hn d → 2 ^ (4 * hdK n) ≤ C.size)) ∧
    (∀ (k : ℕ), 1 ≤ k →
      ∃ C : Fin (2 ^ (17 * k)) → (Fin (2 * k) → Fin hdW),
        ∀ a b : Fin (2 ^ (17 * k)), a ≠ b → openBallRadius k + 1 ≤ hammingDist (C a) (C b)) :=
  ⟨fun F _ _ _ hn hd => kst16_theorem3_high_deg_abp_package F hn hd,
    fun _ hk => kst16_claim25_open_ball_code hk⟩

/-! ## Section 3: Sharp Side-Condition Counterexamples and Repairs -/

/-- **Formal Counterexamples & Sharp Side-Condition Suite
(`kst16_sharp_counterexamples_and_repairs_suite`):**
Collects all six formal side-condition witnesses verifying that every guard introduced in the
mechanization is mathematically sharp:
1. Small-block guard `max r k` in `Obs. 9` / `Lemmas 8 & 22` (`3 > 0` when `r < k`).
2. Nonzero `Y`-free factor guard `h ≠ 0` in `Lemma 21` (`0 ≠ 3` on `y_0 x_0`).
3. Open Hamming ball radius `R = ⌈k / 5⌉ - 1` in `Claim 25` (closed-ball overshoot at `k = 1`).
4. Elementary Hoeffding overlap tail vs. Chernoff floor-slack witness in `Claim 15`.
5. Floor-based Bertrand prime existence vs. ceiling overshoot at `x = 5 / 2`.
6. Arbitrary-field Ben-Or Lagrange reduction (`|F| > m`, no `CharZero` hypothesis). -/
theorem kst16_sharp_counterexamples_and_repairs_suite :
    (∀ (F : Type) [Field F],
      type_of% (@obs9_lemma22_small_blocks_counterexample F _) ∧
      type_of% (@lemma21_zero_factor_counterexample F _)) ∧
    type_of% @claim25_closed_ball_overshoot_counterexample ∧
    type_of% @claim15_chernoff_floor_slack_witness ∧
    type_of% @bertrand_ceil_overshoot_counterexample ∧
    (∀ (F : Type) [Field F] {N : ℕ} (S : SymmetricCircuit F N), (Fin (S.size + 1) ↪ F) →
      ∃ D : SigmaPiSigma F N,
        D.toMvPoly = S.toMvPoly ∧
        D.size = S.size + 1 ∧
        (∀ G ∈ D.gates, G.factors.length = S.size) ∧
        sigmaPiSigmaBottomProdWires D = S.size * (S.size + 1)) :=
  ⟨fun F _ => ⟨obs9_lemma22_small_blocks_counterexample F, lemma21_zero_factor_counterexample F⟩,
    claim25_closed_ball_overshoot_counterexample,
    claim15_chernoff_floor_slack_witness,
    bertrand_ceil_overshoot_counterexample,
    fun _F _ _ S pts => benOr_symmetric_to_sigmaPiSigma_anyField S pts⟩

/-! ## Section 4: Unconditional Multi-Paradigm Synthesis & Barrier Panorama -/

/-- **Unconditional Depth-3 / Depth-4 / Barrier Panorama
(`kst16_unconditional_frontier_and_barriers_suite`):**
Conjoins all three KST '16 theorems and their sharp side-condition witnesses with the published
Shpilka–Wigderson characteristic-zero depth-3 atlas, the unrestricted depth-4 and multi-`r`-ic
synthesis, the five algebraic/Boolean complexity barriers, algebrization, Razborov–Rudich natural
proofs, and `V⁰`/`VTC⁰`/`VNC¹` unconditional witnessing contrast — with **zero** Peano consistency
hypothesis. -/
theorem kst16_unconditional_frontier_and_barriers_suite :
    type_of% @kst16_theorem1_and_theorem2_suite ∧
    type_of% @kst16_theorem3_high_deg_abp_suite ∧
    type_of% @kst16_sharp_counterexamples_and_repairs_suite ∧
    type_of% @shpilka_wigderson_depth3_char_zero_grand_atlas ∧
    (∀ (F : Type) [Field F],
      type_of% (@unconditional_unrestricted_depth4_and_multiric_synthesis F _)) ∧
    type_of% @five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @algebrization_prevents_p_eq_np_and_p_neq_np ∧
    (∀ {S invDenom : Nat → Nat} (F_prf : PRFEnsemble S),
      PRFSecure F_prf invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    type_of% @v0_vtc0_vnc1_unconditional_witnessing_contrast :=
  ⟨kst16_theorem1_and_theorem2_suite,
    kst16_theorem3_high_deg_abp_suite,
    kst16_sharp_counterexamples_and_repairs_suite,
    shpilka_wigderson_depth3_char_zero_grand_atlas,
    fun F _ => unconditional_unrestricted_depth4_and_multiric_synthesis F,
    five_barriers_p_vs_np_and_vp_synthesis,
    algebrization_prevents_p_eq_np_and_p_neq_np,
    fun F_prf hSec P => razborov_rudich_natural_proofs_barrier F_prf hSec P,
    v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-! ## Section 5: Grand Frontier Capstone (Isolated Peano Consistency) -/

/-- **KST '16 Almost-Cubic Depth-3 Grand Capstone (`kst16_almost_cubic_depth3_grand_capstone`):**
Unifies the entire unconditional KST '16 depth-3, symmetric-circuit, high-degree homogeneous
depth-3 / `LayeredABP`, and adjacent depth-3/depth-4 barrier panorama with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single top-level
capstone theorem. -/
theorem kst16_almost_cubic_depth3_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @kst16_unconditional_frontier_and_barriers_suite ∧
    type_of% @four_barrier_and_escape_route_synthesis :=
  ⟨kst16_unconditional_frontier_and_barriers_suite,
    four_barrier_and_escape_route_synthesis⟩

end PNP.AlmostCubicDepth3ArithmeticKST16Atlas
