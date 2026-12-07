/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrauseWaackExpDepth2LowerBounds
import PNP.Depth3TC0AndPRFFrontier
import PNP.TC0WireVsGateFrontierAtlas

/-!
# Variation-Rank and Depth-Two Threshold Circuit Frontier Atlas

This module integrates the three core Krause–Waack / Forster depth-two circuit modules with
published constant-depth threshold (`TC⁰`) separations and wire-versus-gate lower bounds:

1. **Variation Rank, Sign-Rank, and Hyperplane Counting (`Section 1`):**
   Collects `hasSignRank_le_orderVar_add_one`, `hasSignRank_of_hasLinearRectSignRank`, the
   central and affine Cover–Schläfli arrangement bounds (`cover_schlafli_central_bound`,
   `cover_schlafli_affine_bound`), and the generic `THR ∘ G` function-count and gate-count bounds
   (`thr_top_gate_distinct_functions_le`, `thr_gateCount_lb_of_distinctRows`,
   `thr_gateCount_lb_of_matRank`, `thr_gateCount_lb_of_signRank`).
2. **Symmetric, Nearly Symmetric, and Modular Bottom Gates (`Section 2`):**
   Collects rank and variation compression for `SymGateSpec`, `NearlySymGateSpec`, and
   `ModGate`, arbitrary-real-weight `THR ∘ SYM` / `THR ∘ NearlySym_k` / `THR ∘ MOD_m`
   sign-rank and distinct-row bounds, `SYM ∘ SYM` distinct-row compression, and `MOD_p ∘ SYM`
   entrywise-rank bounds over `ZMod p`.
3. **Unconditional Exponential Lower Bounds and Depth-2 Separations (`Section 3`):**
   Collects Forster's spectral sign-rank lower bound (`forster_signRank_lb`), exponential bounds
   for `IP₂` (`ip2Mat n`) against arbitrary-real-weight `THR ∘ SYM`, `THR ∘ NearlySym_k`, and
   `THR ∘ MOD_m`, exponential bounds for `IDₙ` (`idMat n`) against `MOD_p ∘ SYM` and
   `SYM ∘ SYM`, linear-size `O(n)` upper bounds for `IDₙ` and `DISJₙ` in `THR ∘ LitSYM` and
   for `IP₂` in `MOD₂ ∘ AND₂` (`SYM ∘ AND`) and depth-`≤ 3` unit-weight `TC⁰`, and the resulting
   unconditional separations `sep_mod2_and2_vs_thr_sym`, `sep_tc0_depth3_vs_thr_sym`, and
   `sep_thr_sym_vs_modP_sym`.
4. **Published `TC⁰` Frontier Bridges & Grand Atlas (`Sections 4–5`):**
   Connects the arbitrary-weight `THR ∘ SYM` lower bounds on `IP₂` side by side with the bounded-weight
   `MAJ ∘ LTF` lower bound (`ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound`),
   the depth-3 versus depth-2 polynomial-weight `TC⁰` separation (`Depth3TC0AndPRFFrontier`),
   the discrepancy natural-proofs barrier, and the arbitrary-weight `TC⁰` wire-versus-gate
   frontier (`TC0WireVsGateFrontierAtlas`).

## Scope and Attribution

- **Krause–Waack framework:** The variation-rank (`HasOrderVar`), Cover–Schläfli arrangement
  counting, symmetric/nearly-symmetric bottom-gate matrix compression, `SYM ∘ SYM` distinct-row
  bounds, and `MOD_p ∘ SYM` `ZMod p`-rank lower bounds follow Matthias Krause and Stephan Waack
  (*FOCS* 1991, pp. 777–782, `doi:10.1109/sfcs.1991.185448`; *Math. Systems Theory* 28(6):553–564,
  1995, `doi:10.1007/bf01204170`).
- **Forster spectral sign-rank bound:** While Krause–Waack establish exponential lower bounds in the
  variation-rank framework for functions such as generalized shifted/bitwise equality and `MOD_p ∘ SYM`
  on `IDₙ`, the unconditional `2^(n/2) ≤ signRank (ip2Mat n)` lower bound used here for `IP₂`
  against arbitrary-real-weight `THR ∘ SYM` is proved via Jürgen Forster's spectral theorem
  (*J. Comput. System Sci.* 65(4):612–625, 2002, `doi:10.1016/S0022-0000(02)00019-3`), proved
  from scratch in `PNP.KrauseWaackExpDepth2LowerBounds` without external axioms.
- **Axioms:** Every result in this module relies only on Lean's standard axioms
  `[propext, Classical.choice, Quot.sound]`.

## References

- Matthias Krause and Stephan Waack (1991/1995), *Variation Ranks of Communication Matrices and
  Lower Bounds for Depth-Two Circuits Having Nearly Symmetric Gates with Unbounded Fan-In*,
  *FOCS* 1991 / *Math. Systems Theory* 28(6):553–564.
- Jürgen Forster (2002), *A linear lower bound on the unbounded error probabilistic communication
  complexity*, *J. Comput. System Sci.* 65(4):612–625.
- Hajnal, Maass, Pudlák, Szegedy, and Turán (1993); Impagliazzo, Paturi, and Saks (1997).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.VariationRankDepth2ThresholdAtlas

open scoped BigOperators
open PNP.KrauseWaackVariationRankCore
open PNP.KrauseWaackSymBottomGateCore
open PNP.KrauseWaackExpDepth2LowerBounds
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.TC0WireVsGateFrontierAtlas

section
open Classical

/-! ## Section 1: Variation Rank, Sign-Rank, and Cover–Schläfli Counting Pillar -/

/-- **Pillar 1 (`kw95_variation_rank_pillar`):** Variation-rank to sign-rank embedding, rank-1
rectangle linear sign-rank characterization, central and affine Cover–Schläfli region counting over
every ordered field, and generic `THR ∘ G` function-count / gate-count lower bounds. -/
theorem kw95_variation_rank_pillar :
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) (k : Nat),
      HasOrderVar M k → HasSignRank M (k + 1)) ∧
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) (r : Nat),
      HasLinearRectSignRank M r →
        HasSignRank M (r + 1) ∧
          ∃ (u : Fin r → X → Bool) (v : Fin r → Y → Bool),
            ∀ j, HasOrderVar (fun x y => u j x && v j y) 1) ∧
    (∀ (N : Nat) (d : Nat) {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V],
      Module.finrank ℝ V = d →
      ∀ (L : Fin N → V →ₗ[ℝ] ℝ),
        (Finset.univ.filter (fun σ : Fin N → Bool => CentralSignPattern L σ)).card ≤
          centralRegionBound N d) ∧
    (∀ (N : Nat) (d : Nat) {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V],
      Module.finrank ℝ V = d →
      ∀ (L : Fin N → V →ₗ[ℝ] ℝ) (c : Fin N → ℝ),
        (Finset.univ.filter (fun σ : Fin N → Bool => AffineSignPattern L c σ)).card ≤
          ∑ i ∈ Finset.range (d + 1), Nat.choose N i) ∧
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {s R : Nat} (g : Fin s → CommMat X Y),
      (∀ j, distinctRowCount (g j) ≤ R) →
      ∀ T : (Fin s → Bool) → Bool,
        distinctRowCount (fun x y => T (fun j => g j x y)) ≤ R ^ s) ∧
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {s R : Nat} (g : Fin s → CommMat X Y),
      (∀ j, (toMat01 ℝ (g j)).rank ≤ R) →
      ∀ (w : Fin s → ℝ) (θ : ℝ),
        let M : CommMat X Y := fun x y => decide (θ ≤ ∑ j : Fin s, w j * boolZeroOne ℝ (g j x y))
        signRank M ≤ s * R + 1 ∧
          (1 ≤ Fintype.card Y →
            distinctRowCount M ≤
              2 * ∑ i ∈ Finset.range (s * R + 1), Nat.choose (Fintype.card Y - 1) i)) := by
  refine ⟨fun M k h => hasSignRank_le_orderVar_add_one h, ?_⟩
  refine ⟨fun M r h => hasSignRank_of_hasLinearRectSignRank h, ?_⟩
  refine ⟨fun N d V _ _ _ hd L => hd ▸ cover_schlafli_central_bound N L, ?_⟩
  refine ⟨fun N d V _ _ _ hd L c => hd ▸ cover_schlafli_affine_bound L c, ?_⟩
  refine ⟨fun g hR T => thr_gateCount_lb_of_distinctRows g hR T, ?_⟩
  exact fun g hr w θ => thr_gateCount_lb_of_matRank g hr w θ

/-! ## Section 2: Symmetric, Nearly Symmetric, and `MOD_p` Bottom-Gate Compression Pillar -/

/-- **Pillar 2 (`kw95_sym_compression_pillar`):** Matrix-rank, variation-order, sign-rank,
distinct-row, and prime-field `ZMod p` Hadamard-power rank compression for depth-2 circuits with
symmetric, `k`-nearly-symmetric, and `MOD_m` bottom gates. -/
theorem kw95_sym_compression_pillar :
    (∀ {nA nB : Nat} (G : SymGateSpec nA nB),
      (toMat01 ℝ G.eval).rank ≤ G.boundA + 1 ∧ HasOrderVar G.eval G.boundB) ∧
    (∀ {k nA nB B : Nat} (G : NearlySymGateSpec k nA nB),
      (∀ r, G.boundA r ≤ B) → (toMat01 ℝ G.eval).rank ≤ (B + 1) ^ k) ∧
    (∀ {nA nB s B : Nat} (G : Fin s → SymGateSpec nA nB) (countB : (Fin nB → Bool) → Nat),
      (∀ j, (G j).countB = countB) → (∀ y, countB y ≤ B) →
      ∀ T : (Fin s → Bool) → Bool,
        HasOrderVar (fun x y => T (fun j => (G j).eval x y)) (s * B) ∧
          HasSignRank (fun x y => T (fun j => (G j).eval x y)) (s * B + 1)) ∧
    (∀ {nA nB B : Nat} (C : Depth2THRSymCircuit nA nB),
      (∀ j, (C.gates j).boundA ≤ B) →
      signRank C.eval ≤ C.size * (B + 1) + 1 ∧
        distinctRowCount C.eval ≤
          2 * ∑ i ∈ Finset.range (C.size * (B + 1) + 1), Nat.choose (2 ^ nB - 1) i) ∧
    (∀ {k nA nB B : Nat} (C : Depth2THRNearlySymCircuit k nA nB),
      (∀ j r, (C.gates j).boundA r ≤ B) →
      signRank C.eval ≤ C.size * (B + 1) ^ k + 1) ∧
    (∀ {m nA nB : Nat} (C : Depth2THRModCircuit m nA nB),
      signRank C.eval ≤ C.size * m + 1) ∧
    (∀ {nA nB B : Nat} (C : Depth2SymSymCircuit nA nB),
      (∀ j, (C.gates j).boundA ≤ B) → distinctRowCount C.eval ≤ (B + 1) ^ C.size) ∧
    (∀ (p : Nat) [Fact p.Prime] {nA nB B : Nat} (C : Depth2ModPSymCircuit p nA nB),
      (∀ j, (C.gates j).boundA ≤ B) →
      (toMat01 (ZMod p) C.eval).rank ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1)) ∧
        (C.acc = (fun r => decide (r ≠ 0)) →
          (toMat01 (ZMod p) C.eval).rank ≤ (C.size * (B + 1)) ^ (p - 1))) := by
  refine ⟨fun G => ⟨symGate_matRank_le ℝ G, kw95_symGate_orderVar_le G⟩,
    fun G hB => nearlySymGate_matRank_le_pow ℝ G hB,
    fun G countB hc hB T => kw95_sharedY_sym_orderVar_and_signRank G countB hc hB T,
    fun C hB => ⟨(kw95_thr_sym_signRank_le C hB).2, kw95_thr_sym_distinctRows_le C hB⟩,
    fun C hB => (kw95_thr_nearlySym_signRank_le C hB).2,
    fun C => (kw95_thr_modM_signRank_le C).2,
    fun C hB => kw95_sym_sym_distinctRows_le C hB, ?_⟩
  intro p _ nA nB B C hB
  exact ⟨kw95_modP_sym_fpRank_le C hB, fun hacc => kw95_modP_sym_nonzero_fpRank_le C hacc hB⟩

/-! ## Section 3: Unconditional Exponential Lower Bounds & Depth-2 Separations Pillar -/

/-- **Pillar 3 (`kw95_exp_lower_bounds_pillar`):** Forster's spectral sign-rank lower bound,
exponential bounds for `IP₂` against arbitrary-real-weight `THR ∘ SYM` / `THR ∘ NearlySym_k` /
`THR ∘ MOD_m`, exponential bounds for `IDₙ` against `MOD_p ∘ SYM` and `SYM ∘ SYM`, linear-size
constructions for `IDₙ` and `DISJₙ` in `THR ∘ LitSYM`, and unconditional separations against
`MOD₂ ∘ AND₂` (`SYM ∘ AND`) and depth-3 `TC⁰`. -/
theorem kw95_exp_lower_bounds_pillar :
    (∀ {X Y : Type*} [Fintype X] [Fintype Y] {M : CommMat X Y} {d : Nat} {B : ℝ},
      0 ≤ B → HasSignRank M d →
      (∀ v : Y → ℝ, ∑ x : X, (∑ y : Y, boolSign ℝ (M x y) * v y) ^ 2 ≤ B * ∑ y : Y, v y ^ 2) →
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ (d : ℝ) ^ 2 * B) ∧
    (∀ n : Nat,
      (2 ^ n ≤ (signRank (ip2Mat n)) ^ 2 ∧ 2 ^ (n / 2) ≤ signRank (ip2Mat n)) ∧
      (∀ {B : Nat} (C : Depth2THRSymCircuit n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
        2 ^ (n / 2) ≤ C.size * (B + 1) + 1) ∧
      (∀ {k B : Nat} (C : Depth2THRNearlySymCircuit k n n),
        (∀ j r, (C.gates j).boundA r ≤ B) → C.eval = ip2Mat n →
        2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1) ∧
      (∀ {m : Nat} (C : Depth2THRModCircuit m n n),
        C.eval = ip2Mat n → 2 ^ (n / 2) ≤ C.size * m + 1)) ∧
    (∀ n : Nat,
      ((idTHRLitSymCircuit n).size = n ∧ (idTHRLitSymCircuit n).eval = idMat n) ∧
      ((disjTHRLitSymCircuit n).size = n ∧ (disjTHRLitSymCircuit n).eval = disjMat n) ∧
      (∀ (p : Nat) [Fact p.Prime] {B : Nat} (C : Depth2ModPSymCircuit p n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
        2 ^ n ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1))) ∧
      (∀ {B : Nat} (C : Depth2SymSymCircuit n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
        2 ^ n ≤ (B + 1) ^ C.size)) ∧
    (∀ n : Nat,
      ((ip2Mod2And2Circuit n).size = n ∧
        (ip2Mod2And2Circuit n).eval = ip2Mat n ∧
        (ip2Mod2And2Circuit n).toDepth2SymSymCircuit.eval = ip2Mat n) ∧
      ((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
        (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
        (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
        (∀ x y : Fin n → Bool,
          (ip2TC0Depth3Circuit (2 * n)).eval (List.ofFn x ++ List.ofFn y) = ip2Mat n x y))) := by
  refine ⟨fun hB hsig hspec => forster_signRank_lb hB hsig hspec,
    fun n => ⟨ip2Mat_signRank_lb n,
      fun C hB he => (ip2_thr_sym_exp_lb C hB he).2,
      fun C hB he => (ip2_thr_nearlySym_exp_lb C hB he).2,
      fun C he => (ip2_thr_modM_exp_lb C he).2⟩,
    fun n => by
      refine ⟨id_in_thr_sym_linear n, disj_in_thr_sym_linear n, ?_,
        fun C hB he => id_sym_sym_size_lb C hB he⟩
      intro p _ B C hB he
      exact (id_modP_sym_exp_lb C hB he).1,
    fun n => ⟨ip2_in_mod2_and_linear n,
      let h := ip2_in_tc0_depth3_linear n
      ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩⟩

/-! ## Section 4: Published `TC⁰` Frontier Bridges -/

/-- **Bridge 1 (`ip2_depth2_arbitrary_vs_bounded_weight_tc0`):** Places side by side on the single
explicit function `IP₂`:
1. the bounded-weight depth-2 `MAJ ∘ LTF` lower bound `2^(n/2) ≤ (s + 1) * (2 * W + 1)`
   (`ip2_depth2_tc0_exp_lower_bound`);
2. the unrestricted-real-weight depth-2 `THR ∘ SYM` (`THR ∘ NearlySym_k`, `THR ∘ MOD_m`) lower
   bounds (`2^(n/2) ≤ s * (B + 1) + 1`, `s * (B + 1)^k + 1`, `s * m + 1`);
3. the linear-size `O(n)` upper bounds in `MOD₂ ∘ AND₂` (`⊆ SYM ∘ AND`) and depth-`≤ 3`,
   unit-weight `TC⁰` (`ip2Word_in_TC0`). -/
theorem ip2_depth2_arbitrary_vs_bounded_weight_tc0 :
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    (∀ {n B : Nat} (C : Depth2THRSymCircuit n n),
      (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
      2 ^ (n / 2) ≤ C.size * (B + 1) + 1) ∧
    (∀ {k n B : Nat} (C : Depth2THRNearlySymCircuit k n n),
      (∀ j r, (C.gates j).boundA r ≤ B) → C.eval = ip2Mat n →
      2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1) ∧
    (∀ {m n : Nat} (C : Depth2THRModCircuit m n n),
      C.eval = ip2Mat n → 2 ^ (n / 2) ≤ C.size * m + 1) ∧
    (InTC0 ip2Word ∧ ∀ n : Nat,
      (ip2Mod2And2Circuit n).size = n ∧ (ip2Mod2And2Circuit n).eval = ip2Mat n ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
      (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      (∀ x y : Fin n → Bool,
        (ip2TC0Depth3Circuit (2 * n)).eval (List.ofFn x ++ List.ofFn y) = ip2Mat n x y)) := by
  refine ⟨fun n W C hW hcomp => (ip2_depth2_tc0_exp_lower_bound n W C hW hcomp).2,
    fun C hB he => (ip2_thr_sym_exp_lb C hB he).2,
    fun C hB he => (ip2_thr_nearlySym_exp_lb C hB he).2,
    fun C he => (ip2_thr_modM_exp_lb C he).2,
    ⟨ip2Word_in_TC0, fun n =>
      let hmod := ip2_in_mod2_and_linear n
      let h3 := ip2_in_tc0_depth3_linear n
      ⟨hmod.1, hmod.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩⟩

/-- **Bridge 2 (`depth3_tc0_and_wire_frontier_bridge`):** Connects the depth-2 `THR ∘ SYM`
separations directly to the published `TC⁰` frontier theorems:
1. `Depth3 TC⁰ ⊄ Depth2 PolyWeight TC⁰` (`depth3_tc0_separates_from_depth2_polyweight_tc0`);
2. `PARITY ∈ TC⁰ \ AC⁰[3]` (`parity_separates_TC0_from_AC0_3`);
3. discrepancy natural-proofs barrier against depth-2 `MAJ ∘ LTF` and bit-size `m + m / 4`
   circuits (`highDiscrepancyProp_fails_at_depth3_TC0`, `highDiscrepancyProp_useful_against_depth2_tc0`);
4. the full 7-part arbitrary-weight `TC⁰` wires-versus-gates frontier atlas
   (`tc0_wire_vs_gate_frontier_atlas`), including `n² ≤ 4 · g · W` for depth-2 `PARITY` and
   `O(n^{3/2})` depth-3 wires. -/
theorem depth3_tc0_and_wire_frontier_bridge :
    (InDepth3TC0 (keyedDepth3TC0Family []) ∧
      InTC0 (keyedDepth3TC0Family []) ∧
      ∀ k : ThresholdAndNaturalProofsFrontier.Word, ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family k)) ∧
    (InTC0 AC0ParityLowerBound.parityWord ∧ ¬ InAC0_3 AC0ParityLowerBound.parityWord) ∧
    (∀ n : Nat, highDiscrepancyProp (2 * n) (ip2Table n) = true ∧
      ∀ W T (C : Depth2MAJLTFCircuit (2 * n)),
        T.length = 2 ^ (2 * n) → highDiscrepancyProp (2 * n) T = true →
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
          ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
            C.eval (x ++ y) = ConstructiveKarpLipton.evalTable (2 * n) T (x ++ y)) →
        2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) * rectThresh (2 * n)) ∧
    ((∀ n : Nat, 2 ≤ n → ∀ (C : ThresholdGateRestrictionCore.Circuit n) (b : Bool),
        C.depth ≤ 1 → ¬ ∀ x, C.eval x = xor (ThresholdGateRestrictionCore.parity x) b) ∧
      (∀ (n : Nat) (C : ThresholdGateRestrictionCore.Circuit n) (b : Bool),
        C.depth ≤ 2 → (∀ x, C.eval x = xor (ThresholdGateRestrictionCore.parity x) b) →
        ∀ hout : C.out < C.gates.length,
          (n - (IPSSuperlinearTC0WireLowerBound.directInputs (C.gates[C.out]'hout)).card) ^ 2 ≤
            4 * (IPSSuperlinearTC0WireLowerBound.bottomGates C).card * C.wires) ∧
      (∀ n : Nat, ∃ C : ThresholdGateRestrictionCore.Circuit n,
        C.depth ≤ 3 ∧ C.wires ≤ 3 * (Nat.sqrt n + 1) ^ 3 ∧
        ∀ x, C.eval x = ThresholdGateRestrictionCore.parity x)) := by
  have hd3 := depth3_tc0_separates_from_depth2_polyweight_tc0
  have hpar := parity_separates_TC0_from_AC0_3
  have hwg := tc0_wire_vs_gate_frontier_atlas
  exact ⟨⟨hd3.1, hd3.2.1, hd3.2.2.2⟩, ⟨hpar.1, hpar.2.1⟩,
    fun n => ⟨ip2_satisfies_highDiscrepancyProp n, fun W T C hT hP =>
      highDiscrepancyProp_useful_against_depth2_tc0 n W T hT hP C⟩,
    ⟨hwg.1, hwg.2.2.2.1, hwg.2.2.2.2.2.2⟩⟩

/-! ## Section 5: Grand Variation-Rank & Depth-2 Threshold Atlas -/

/-- **Headline Unconditional Separations (`kw95_headline_separations`):**
Compact statement of the four core circuit separations across arbitrary-real-weight `THR ∘ SYM`,
`MOD₂ ∘ AND₂`, `MOD_p ∘ SYM`, `SYM ∘ SYM`, and `TC⁰₃`:
1. `IP₂ ∈ MOD₂ ∘ AND₂` (`O(n)`) yet `IP₂ ∉ THR ∘ SYM` (`2^(n/2) ≤ s * (B + 1) + 1`);
2. `IP₂ ∈ TC⁰₃` (`O(n)`, unit weights) yet `IP₂ ∉ THR ∘ SYM`;
3. `IDₙ ∈ THR ∘ SYM` (`O(n)`) yet `IDₙ ∉ MOD_p ∘ SYM` and `IDₙ ∉ SYM ∘ SYM`
   (`2^n ≤ p * (1 + (s * (B + 1) + 1)^(p - 1))` and `2^n ≤ (B + 1)^s`);
4. `DISJₙ ∈ THR ∘ SYM` (`O(n)`). -/
theorem kw95_headline_separations (n : Nat) :
    ((∃ C : Depth2Mod2And2Circuit n, C.size = n ∧ C.eval = ip2Mat n ∧
        C.toDepth2SymSymCircuit.eval = ip2Mat n) ∧
      (∀ {B : Nat} (C : Depth2THRSymCircuit n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
        2 ^ (n / 2) ≤ C.size * (B + 1) + 1)) ∧
    (((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
        (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
        (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
        (∀ x y : Fin n → Bool,
          (ip2TC0Depth3Circuit (2 * n)).eval (List.ofFn x ++ List.ofFn y) = ip2Mat n x y)) ∧
      (∀ {B : Nat} (C : Depth2THRSymCircuit n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
        2 ^ (n / 2) ≤ C.size * (B + 1) + 1)) ∧
    ((∃ C : Depth2THRLitSymCircuit n n, C.size = n ∧ C.eval = idMat n) ∧
      (∀ (p : Nat) [Fact p.Prime] {B : Nat} (C : Depth2ModPSymCircuit p n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
        2 ^ n ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1))) ∧
      (∀ {B : Nat} (C : Depth2SymSymCircuit n n),
        (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
        2 ^ n ≤ (B + 1) ^ C.size)) ∧
    ((disjTHRLitSymCircuit n).size = n ∧ (disjTHRLitSymCircuit n).eval = disjMat n) :=
  have hs1 := sep_mod2_and2_vs_thr_sym n
  ⟨⟨hs1.1, hs1.2.1⟩, sep_tc0_depth3_vs_thr_sym n, sep_thr_sym_vs_modP_sym n,
    disj_in_thr_sym_linear n⟩

/-- **Grand Variation-Rank & Depth-2 Threshold Atlas (`variation_rank_depth2_threshold_grand_atlas`):**
Master conjunction unrolling all four pillars:
1. variation-rank & Cover–Schläfli hyperplane counting (`kw95_variation_rank_pillar`);
2. symmetric, `k`-nearly-symmetric, `MOD_m`, `SYM ∘ SYM`, and `MOD_p ∘ SYM` compression
   (`kw95_sym_compression_pillar`);
3. Forster spectral sign-rank lower bound, exponential `IP₂` / `IDₙ` lower bounds, and
   `O(n)` separations (`kw95_exp_lower_bounds_pillar`);
4. side-by-side arbitrary-weight vs bounded-weight `IP₂` depth-2 lower bounds
   (`ip2_depth2_arbitrary_vs_bounded_weight_tc0`);
5. published `TC⁰₃`, `AC⁰[3]`, discrepancy, and wire-vs-gate frontier bridges
   (`depth3_tc0_and_wire_frontier_bridge`). -/
theorem variation_rank_depth2_threshold_grand_atlas :
    ((∀ {X Y : Type*} [Fintype X] [Fintype Y] (M : CommMat X Y) (k : Nat),
        HasOrderVar M k → HasSignRank M (k + 1)) ∧
      (∀ (N : Nat) (d : Nat) {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V],
        Module.finrank ℝ V = d →
        ∀ (L : Fin N → V →ₗ[ℝ] ℝ) (c : Fin N → ℝ),
          (Finset.univ.filter (fun σ : Fin N → Bool => AffineSignPattern L c σ)).card ≤
            ∑ i ∈ Finset.range (d + 1), Nat.choose N i)) ∧
    ((∀ {nA nB B : Nat} (C : Depth2THRSymCircuit nA nB),
        (∀ j, (C.gates j).boundA ≤ B) →
        signRank C.eval ≤ C.size * (B + 1) + 1) ∧
      (∀ (p : Nat) [Fact p.Prime] {nA nB B : Nat} (C : Depth2ModPSymCircuit p nA nB),
        (∀ j, (C.gates j).boundA ≤ B) →
        (toMat01 (ZMod p) C.eval).rank ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1)))) ∧
    (∀ n : Nat,
      ((∃ C : Depth2Mod2And2Circuit n, C.size = n ∧ C.eval = ip2Mat n ∧
          C.toDepth2SymSymCircuit.eval = ip2Mat n) ∧
        (∀ {B : Nat} (C : Depth2THRSymCircuit n n),
          (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
          2 ^ (n / 2) ≤ C.size * (B + 1) + 1) ∧
        (∀ {k B : Nat} (C : Depth2THRNearlySymCircuit k n n),
          (∀ j r, (C.gates j).boundA r ≤ B) → C.eval = ip2Mat n →
          2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1) ∧
        (∀ {m : Nat} (C : Depth2THRModCircuit m n n),
          C.eval = ip2Mat n → 2 ^ (n / 2) ≤ C.size * m + 1)) ∧
      ((∃ C : Depth2THRLitSymCircuit n n, C.size = n ∧ C.eval = idMat n) ∧
        (∀ (p : Nat) [Fact p.Prime] {B : Nat} (C : Depth2ModPSymCircuit p n n),
          (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
          2 ^ n ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1))) ∧
        (∀ {B : Nat} (C : Depth2SymSymCircuit n n),
          (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
          2 ^ n ≤ (B + 1) ^ C.size))) ∧
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    ((InDepth3TC0 (keyedDepth3TC0Family []) ∧
        InTC0 ip2Word ∧
        ∀ k : ThresholdAndNaturalProofsFrontier.Word, ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family k)) ∧
      (InTC0 AC0ParityLowerBound.parityWord ∧ ¬ InAC0_3 AC0ParityLowerBound.parityWord) ∧
      (∀ n : Nat, ∃ C : ThresholdGateRestrictionCore.Circuit n,
        C.depth ≤ 3 ∧ C.wires ≤ 3 * (Nat.sqrt n + 1) ^ 3 ∧
        ∀ x, C.eval x = ThresholdGateRestrictionCore.parity x)) := by
  have b1 := ip2_depth2_arbitrary_vs_bounded_weight_tc0
  have b2 := depth3_tc0_and_wire_frontier_bridge
  refine ⟨⟨fun M k h => hasSignRank_le_orderVar_add_one h,
      fun N d V _ _ _ hd L c => hd ▸ cover_schlafli_affine_bound L c⟩,
    ⟨fun C hB => (kw95_thr_sym_signRank_le C hB).2, ?_⟩, ?_, b1.1, ?_⟩
  · intro p _ nA nB B C hB
    exact kw95_modP_sym_fpRank_le C hB
  · intro n
    refine ⟨⟨sep_mod2_and2_vs_thr_sym n |>.1,
      fun C hB he => (ip2_thr_sym_exp_lb C hB he).2,
      fun C hB he => (ip2_thr_nearlySym_exp_lb C hB he).2,
      fun C he => (ip2_thr_modM_exp_lb C he).2⟩,
      sep_thr_sym_vs_modP_sym n⟩
  · exact ⟨⟨b2.1.1, b1.2.2.2.2.1, b2.1.2.2⟩, b2.2.1, b2.2.2.2.2.2⟩

end

end PNP.VariationRankDepth2ThresholdAtlas
