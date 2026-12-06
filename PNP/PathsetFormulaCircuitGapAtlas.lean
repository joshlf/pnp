/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ThinPathsetDensityMeasureCore
import PNP.RossmanPathsetPotentialLBCore
import PNP.BoundedDepthDistConnFormulaLB
import PNP.DistanceConnectivityFormulasAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Thin-Pathset Formula-versus-Circuit Separation Atlas

This atlas synthesizes the unconditional formalization of Benjamin Rossman's
*Formulas versus Circuits for Small Distance Connectivity* (*STOC 2014*, pp. 203–212,
`doi:10.1145/2591796.2591828`; *SIAM J. Comput.* 47(5):1986–2028, 2018,
`doi:10.1137/15m1027310`) with the distance-connectivity circuit upper bounds, monotone
formula lower bounds, and complexity-barrier synthesis:

1. **Thin Pathset Density, Potential, and Concrete Witnesses (`Section 1`):**
   - Packages the pattern-graph potential lower bound `chiStar_full_lb` (Rossman Theorem 5.4),
     the exact rational Chebyshev second-moment concentration `critical_chebyshev_conc`
     (Rossman Lemma 7.2), the random layered graph output density and bad-event bounds
     (`gammaIndep_density_ge`, `bad_gamma_prob_le`, Rossman Claim 6.5), the iterated switching
     lemma (`dm_iterated_switching`, Rossman Lemma 7.3), the main smallness lemma
     (`main_rest_smallness_prob_le`, Rossman Lemma 6.6), and the Top-Down Lemma
     (`top_down_chiStar_le`, Rossman Lemma 6.7).
   - Includes the concrete `L = 4, W = 3` Latin-square orthogonal array density witness
     (`latinOA`, `latinOACyl_density`, `latinOACyl_condDensity_singleton`) and the concrete
     `L = 3, W = 2` Savitch 10-leaf path/cut separation witness (`savitchL3W2_leafSize`,
     `l3w2_pathCutComplexity_le_ten`).

2. **Unconditional Bounded-Depth Formula-versus-Circuit Separation (`Section 2`):**
   - Directly discharges the open bounded-depth lower bound interface
     `PNP.RossmanDistConnFormulaLowerBound.RossmanBoundedDepthDistConnLB` via
     `rossman_bounded_depth_distConn_lb` with explicit constants `c = 256`, `e = 6`, `n₀ = 16`.
   - Unconditionally instantiates `rossman_interface_superpoly` and proves
     `unconditional_bounded_depth_formula_circuit_gap`: for every polynomial factor `n ^ q`,
     distance-`k` connectivity has a monotone circuit of size `≤ 4 * n ^ 3 * Nat.clog 2 k`,
     yet every bounded-depth De Morgan formula of alternating depth `≤ d` (with
     `d * (log₂ log₂ n) ^ 6 ≤ log₂ n`) requires strictly more than `n ^ q * C.size` leaves.

3. **Unconditional Grand Atlas (`Section 3`):**
   - Connects the unconditional bounded-depth formula-versus-circuit gap to
     `DistanceConnectivityFormulasGrandAtlas`, the Razborov–Rudich natural proofs barrier
     (`razborov_rudich_natural_proofs_barrier`, `razborov_rudich_barrier`), and the
     choice-free constructive separations (`unconditional_constructive_separations_choice_free`),
     requiring no Peano-consistency hypothesis.

4. **Peano-Gated Four-Barrier Synthesis Capstone (`Section 4`):**
   - Isolates `[Entailment.Consistent Peano]` strictly to the final capstone
     `pathset_formula_circuit_gap_with_four_barriers`, combining the unconditional pathset
     grand atlas with `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.PathsetFormulaCircuitGapAtlas

open PNP.FiniteSearch (Assignment Formula)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneNCHierarchyCore (ComputesMonoFn)
open PNP.SemiMonotoneKRWComposition (monoLeafSize)
open PNP.STConnMonotoneKWGameCore (layeredNumVerts)
open PNP.ThinPathsetDensityMeasureCore
open PNP.RossmanPathsetPotentialLBCore
open PNP.BoundedDepthDistConnFormulaLB
open PNP.RossmanDistConnCircuitCore (distConnFn distConn_circuit_ub)
open PNP.RossmanDistConnFormulaLowerBound (DMFormula RossmanBoundedDepthDistConnLB)
open PNP.RossmanPathsetFormulaMeasureCore (pathCutComplexity)
open PNP.DistanceConnectivityFormulasAtlas
  (rossman_interface_superpoly DistanceConnectivityFormulasGrandAtlas
    distance_connectivity_formulas_grand_atlas)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity
    UsefulAgainstBitSize DistinguishesPRFWithInvAdvantage
    razborov_rudich_natural_proofs_barrier razborov_rudich_barrier)
open PNP.GrandBarrierSynthesis
  (unconditional_constructive_separations_choice_free four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Thin Pathset Density, Potential, and Concrete Witnesses -/

open Classical in
/-- **Thin Pathset Potential and Probabilistic Toolkit Package:**
Collects the core combinatorial, probabilistic, and concrete-witness theorems underlying the
thin-pathset method for bounded-depth formulas. -/
structure ThinPathsetPotentialPackage : Prop where
  -- Rossman Theorem 5.4: potential lower bound `m^(1/6 * log₂ k + 1) * δ(A) ≤ 2^(4 * 2^k) * χ*(A)`.
  potential_lb :
    ∀ {k W : Nat} {m : ℚ}, 1 ≤ k → 1 ≤ W → 1 ≤ m → m ≤ (W : ℚ) →
      ∀ (A : CylPathset k W),
        (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) * (density A : ℝ) ≤
          ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * (chiStar m (PatternGraph.full k) A : ℝ)
  -- Rossman Lemma 7.2: exact rational Chebyshev second-moment concentration for critical pathsets.
  critical_conc :
    ∀ {k W u α : Nat}, 1 ≤ k → (hW : 1 ≤ W) → 2 ≤ u → α * k ≤ u / 2 →
      ∀ (G : PatternGraph k) (A : CylPathset k W),
      IsCritical ((W : ℚ) * (2 : ℚ)⁻¹ ^ u) G A →
      prodProb ((W : ℚ)⁻¹ * (2 : ℚ)⁻¹ ^ α)
        (fun X : Fin (k * W * W) → Bool =>
          (((canonSlice hW G.verts A).filter fun x => ∀ e ∈ pathEdges G x, X e = true).card : ℚ) ≤
            (2 : ℚ) ^ (u / 2) / 2) ≤
        4 * (1 + (2 : ℚ) ^ k) * (2 : ℚ)⁻¹ ^ (u / 2)
  -- Rossman Claim 6.5 (deterministic density): degree-bounded `s-t`-free `Γ` yields `≥ 1/(2 W²)`
  -- density of `Γ`-independent `s-t` paths.
  gamma_indep_density :
    ∀ {k W D : Nat}, 1 ≤ k → (hW : 1 ≤ W) → 1 ≤ D →
      ∀ (Γ : Fin (k * W * W) → Bool),
      ¬ LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) ⟨0, hW⟩ ⟨0, hW⟩ →
      (∀ l v, vertexDeg Γ l v ≤ D) →
      2 * k ^ 2 * D ^ k ≤ W →
      (1 / 2 : ℚ) * (W : ℚ)⁻¹ ^ 2 ≤
        density (Finset.univ.filter fun x : PathTuple k W => IsGammaIndep hW Γ x)
  -- Rossman Claim 6.5 (probabilistic bad event): under `p = 1 / W`, an `s-t` path or vertex
  -- degree `≥ D` (`48 ≤ D`) occurs with probability `≤ W⁻¹ + (k + 1) * W * 2^(-3 D)`.
  bad_gamma_prob :
    ∀ {k W D : Nat}, 1 ≤ k → (hW : 4 ≤ W) → 48 ≤ D →
      prodProb (W : ℚ)⁻¹
        (fun Γ : Fin (k * W * W) → Bool =>
          LayeredReach Γ ⟨0, Nat.zero_lt_succ k⟩ (Fin.last k) ⟨0, by omega⟩ ⟨0, by omega⟩ ∨
          ∃ l : Fin (k + 1), ∃ v : Fin W, D ≤ vertexDeg Γ l v) ≤
        (W : ℚ)⁻¹ + ((k + 1) * W : ℚ) * (2 : ℚ)⁻¹ ^ (3 * D)
  -- Rossman Lemma 6.7: Top-Down pathset complexity upper bound for De Morgan formulas.
  top_down_ub :
    ∀ {k W : Nat} {m : ℚ}, 1 ≤ k → 1 ≤ W → 1 ≤ m → m ≤ (W : ℚ) →
      ∀ (Γ : Assignment (k * W * W)) (φ : DMFormula (k * W * W)),
        (∀ ψ ∈ dmSubformulas φ, ∀ H : PatternGraph k, IsSmall m H (gatePathset Γ ψ.eval H)) →
        ∀ G : PatternGraph k,
          chiStar m G (gatePathset Γ φ.eval G) ≤
            2 * (2 ^ (2 * k) * (dmBinDepth φ + 1)) ^ G.card * φ.leafSize
  -- Concrete `L = 4, W = 3` Latin-square orthogonal array density and 1-coordinate `μ_S` witness.
  latin_square_witness :
    latinOA.card = 9 ∧
      (∀ idx a b : Fin 3, latinOATwoSliceCard idx a b = 1) ∧
      ((Finset.univ.biUnion latinOAShift : Finset (Fin 3 × Fin 3 × Fin 3)) = Finset.univ ∧
        (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).card = 27) ∧
      density latinOACyl = 1 / 3 ∧
      condDensity ({1} : Finset (Fin 5)) latinOACyl = 1 / 3 ∧
      condDensity ({2} : Finset (Fin 5)) latinOACyl = 1 / 3 ∧
      condDensity ({3} : Finset (Fin 5)) latinOACyl = 1 / 3
  -- Concrete `L = 3, W = 2` Savitch 10-leaf path/cut separation witness.
  savitch_l3w2_witness :
    monoLeafSize savitchL3W2 = 10 ∧
      pathCutComplexity (L := 3) (W := 2) (N := 6) (by decide : layeredNumVerts 3 2 ≤ 6)
        Set.univ Set.univ ≤ 10

/-- Every component of `ThinPathsetPotentialPackage` holds unconditionally. -/
theorem thin_pathset_potential_package : ThinPathsetPotentialPackage where
  potential_lb := fun hk hW hm1 hmW A => chiStar_full_lb hk hW hm1 hmW A
  critical_conc := fun hk hW hu hα _G _A hcrit =>
    critical_chebyshev_conc hk hW hu hα hcrit
  gamma_indep_density := fun hk hW hD Γ hnost hdeg hWD =>
    gammaIndep_density_ge hk hW hD Γ hnost hdeg hWD
  bad_gamma_prob := fun hk hW hD => bad_gamma_prob_le hk hW hD
  top_down_ub := fun hk hW hm1 hmW Γ φ hsmall G =>
    top_down_chiStar_le hk hW hm1 hmW Γ φ hsmall G
  latin_square_witness :=
    ⟨latinOA_card, latinOA_twoSlice_eq_one, latinOA_three_shifts_cover,
      latinOACyl_density, latinOACyl_condDensity_singleton.1,
      latinOACyl_condDensity_singleton.2.1, latinOACyl_condDensity_singleton.2.2⟩
  savitch_l3w2_witness := ⟨savitchL3W2_leafSize, l3w2_pathCutComplexity_le_ten⟩

/-! ## Section 2: Unconditional Bounded-Depth Formula-versus-Circuit Separation -/

/-- **Unconditional Super-Polynomial Bounded-Depth Formula-versus-Circuit Gap:**
Combines the monotone circuit upper bound `distConn_circuit_ub` (`≤ 4 * n ^ 3 * Nat.clog 2 k`)
with the unconditional bounded-depth De Morgan formula lower bound
`rossman_bounded_depth_superpoly_unconditional`. For every polynomial gap exponent `q`, every
`n ≥ 257`, `2 ≤ k ≤ log₂ log₂ n` with `256 * (q + 6) ≤ log₂ k`, and alternating depth `d` with
`d * (log₂ log₂ n) ^ 6 ≤ log₂ n`, there exists a monotone circuit `C` computing distance-`k`
connectivity of size `≤ 4 * n ^ 3 * Nat.clog 2 k`, while every De Morgan formula `φ` of
alternating depth `≤ d` computing the same function satisfies `n ^ q * C.size < φ.leafSize`. -/
theorem unconditional_bounded_depth_formula_circuit_gap (q n k d : Nat) (hn : 2 ≤ n)
    (hn1 : 257 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ Nat.log 2 (Nat.log 2 n))
    (hq : 256 * (q + 6) ≤ Nat.log 2 k)
    (hd : d * Nat.log 2 (Nat.log 2 n) ^ 6 ≤ Nat.log 2 n) :
    ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) ∧
      C.size ≤ 4 * n ^ 3 * Nat.clog 2 k ∧
      ∀ φ : DMFormula (n * n), φ.acDepth none ≤ d →
        (∀ z, φ.eval z = distConnFn n hn k z) →
        n ^ q * C.size < φ.leafSize := by
  obtain ⟨C, hC, hsz, _⟩ := distConn_circuit_ub n hn k
  refine ⟨C, hC, hsz, fun φ hdep hcomp => ?_⟩
  have hclog : Nat.clog 2 k ≤ n := by
    have hk_le_n : k ≤ n :=
      Nat.le_trans hkn (Nat.le_trans (Nat.log_le_self 2 _) (Nat.log_le_self 2 n))
    have hpow : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    have hck : Nat.clog 2 k ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
    exact Nat.le_trans hck hk_le_n
  have hC_lt : C.size < n ^ 5 := by
    have h1 : C.size ≤ 4 * n ^ 4 :=
      calc C.size ≤ 4 * n ^ 3 * Nat.clog 2 k := hsz
        _ ≤ 4 * n ^ 3 * n := Nat.mul_le_mul_left _ hclog
        _ = 4 * n ^ 4 := by rw [Nat.mul_assoc, ← Nat.pow_succ]
    have h2 : 4 * n ^ 4 < n * n ^ 4 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have h3 : n * n ^ 4 = n ^ 5 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    omega
  have hprod_lt : n ^ q * C.size < n ^ (q + 5) := by
    have h1 : n ^ q * C.size < n ^ q * n ^ 5 :=
      Nat.mul_lt_mul_of_pos_left hC_lt (Nat.pow_pos (by omega))
    rwa [← Nat.pow_add] at h1
  have hlb : n ^ (q + 5) < φ.leafSize :=
    rossman_bounded_depth_superpoly_unconditional (q + 5) n hn k d φ
      hn1 hk hkn hq hd hdep hcomp
  exact Nat.lt_trans hprod_lt hlb

/-- **Unconditional Bounded-Depth Distance-Connectivity Separation Package:**
Packages the direct discharge of `RossmanBoundedDepthDistConnLB`, the explicit-constant
lower bound (`c = 256`, `e = 6`, `n₀ = 16`), the unconditional instantiation of
`rossman_interface_superpoly`, and the super-polynomial bounded-depth formula-versus-circuit gap. -/
structure UnconditionalBoundedDepthDistConnPackage : Prop where
  -- Direct proof of the live open interface `RossmanBoundedDepthDistConnLB`.
  interface_discharged : RossmanBoundedDepthDistConnLB
  -- Explicit-constant lower bound (`c = 256`, `e = 6`, `n₀ = 16`).
  explicit_lb :
    ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
      16 ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) →
      d * Nat.log 2 (Nat.log 2 n) ^ 6 ≤ Nat.log 2 n →
      φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ Nat.log 2 k ≤ 256 * φ.leafSize ^ 256
  -- Unconditional super-polynomial lower bound via `rossman_interface_superpoly`.
  interface_superpoly :
    ∀ q : Nat, ∃ c e n₁ : Nat, ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
      n₁ ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) → c * (q + 1) ≤ Nat.log 2 k →
      d * Nat.log 2 (Nat.log 2 n) ^ e ≤ Nat.log 2 n →
      φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ q < φ.leafSize
  -- Unconditional super-polynomial bounded-depth formula-versus-circuit separation.
  formula_circuit_gap :
    ∀ (q n k d : Nat) (hn : 2 ≤ n),
      257 ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) →
      256 * (q + 6) ≤ Nat.log 2 k →
      d * Nat.log 2 (Nat.log 2 n) ^ 6 ≤ Nat.log 2 n →
      ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) ∧
        C.size ≤ 4 * n ^ 3 * Nat.clog 2 k ∧
        ∀ φ : DMFormula (n * n), φ.acDepth none ≤ d →
          (∀ z, φ.eval z = distConnFn n hn k z) →
          n ^ q * C.size < φ.leafSize

/-- Every component of `UnconditionalBoundedDepthDistConnPackage` holds unconditionally. -/
theorem unconditional_bounded_depth_distConn_package :
    UnconditionalBoundedDepthDistConnPackage where
  interface_discharged := rossman_bounded_depth_distConn_lb
  explicit_lb := rossman_bounded_depth_distConn_lb_explicit
  interface_superpoly := fun q => rossman_interface_superpoly rossman_bounded_depth_distConn_lb q
  formula_circuit_gap := fun q n k d hn hn1 hk hkn hq hd =>
    unconditional_bounded_depth_formula_circuit_gap q n k d hn hn1 hk hkn hq hd

/-! ## Section 3: Unconditional Grand Atlas (No Peano-Consistency Hypothesis) -/

/-- **Pathset Formula-versus-Circuit Gap Grand Atlas:**
Unites the unconditional bounded-depth non-monotone formula-versus-circuit separation, the
thin-pathset potential and probabilistic toolkit, the full monotone distance-connectivity
atlas (`DistanceConnectivityFormulasGrandAtlas`), the Razborov–Rudich natural proofs barrier,
and the choice-free constructive separations — completely independent of Peano consistency. -/
structure PathsetFormulaCircuitGapGrandAtlas : Prop where
  -- Unconditional bounded-depth non-monotone formula-versus-circuit separation package.
  bounded_depth : UnconditionalBoundedDepthDistConnPackage
  -- Thin-pathset potential, concentration, top-down, and concrete-witness package.
  pathset_toolkit : ThinPathsetPotentialPackage
  -- Existing monotone & depth-2 distance-connectivity grand atlas.
  distConn_atlas : DistanceConnectivityFormulasGrandAtlas
  -- Razborov–Rudich natural proofs barrier against `P`-constructive properties.
  natural_proofs_barrier :
    ∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)
  -- Abstract Razborov–Rudich barrier against arbitrary easy distinguisher classes.
  abstract_natural_proofs_barrier :
    ∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
      (∀ D : TruthTableProperty, IsEasy D →
        ¬∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n) →
      ∀ P : TruthTableProperty,
        ¬ (IsEasy P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)
  -- Choice-free constructive separations (active-variable SAT, Shannon, Kannan circuit bounds).
  constructive_separations :
    (∀ {n : Nat} (f : Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
      ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    (∀ c k N₀ : Nat,
      let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
      N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))

/-- Every component of `PathsetFormulaCircuitGapGrandAtlas` holds unconditionally. -/
theorem pathset_formula_circuit_gap_grand_atlas : PathsetFormulaCircuitGapGrandAtlas where
  bounded_depth := unconditional_bounded_depth_distConn_package
  pathset_toolkit := thin_pathset_potential_package
  distConn_atlas := distance_connectivity_formulas_grand_atlas
  natural_proofs_barrier := fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P
  abstract_natural_proofs_barrier := fun F IsEasy hSec P =>
    razborov_rudich_barrier F IsEasy hSec P
  constructive_separations :=
    ⟨unconditional_constructive_separations_choice_free.1,
     unconditional_constructive_separations_choice_free.2.1,
     fun c k => (unconditional_constructive_separations_choice_free.2.2.1 c k).2,
     fun c k => (unconditional_constructive_separations_choice_free.2.2.2 c k).2⟩

/-! ## Section 4: Peano-Gated Four-Barrier Synthesis Capstone -/

/-- **Peano-Gated Capstone:** Combines the unconditional thin-pathset bounded-depth
formula-versus-circuit grand atlas (`PathsetFormulaCircuitGapGrandAtlas`) with the
four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`).
The `[Entailment.Consistent Peano]` hypothesis is isolated strictly to this capstone. -/
theorem pathset_formula_circuit_gap_with_four_barriers [Entailment.Consistent Peano] :
    PathsetFormulaCircuitGapGrandAtlas ∧
      -- (1) Relativization vs. white-box non-extensionality:
      ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : List Bool,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool),
            w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨pathset_formula_circuit_gap_grand_atlas, four_barrier_and_escape_route_synthesis.1⟩

end PNP.PathsetFormulaCircuitGapAtlas
