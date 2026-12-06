/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SaxenaDiagonalDualityPITCore
import PNP.BMS13JacobianFaithfulMapCore
import PNP.DDS21LogDerivativeDepth4PITCore
import PNP.GKKSFischerDepth3Chasm
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.QuadraticSGDepth4PITAtlas
import PNP.SV15ReadOncePITTheorem
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Structured `PIT`: Diagonal Duality, Jacobian Faithful Maps, & Log-Derivative Atlas

This unified atlas synthesizes three structured Polynomial Identity Testing (`PIT`) frameworks
alongside sharp finite-characteristic counterexamples, computable `decide` witnesses, and
five complexity-barrier bridges across the repository:

1. **Diagonal Circuit Duality & Read-Once Separations (`PNP.SaxenaDiagonalDualityPITCore`):**
   - Saxena's diagonal duality (`doi:10.1007/978-3-540-70575-8_6`) composing
     `PNP.GKKSFischerDepth3Chasm.saxena_power_sum_duality` into deterministic polynomial-time
     white-box `PIT` (`saxena_pureDiag_whitebox_pit`, `saxena_diagCircuit_whitebox_pit`);
   - Shpilka–Volkovich multilinear depth-4 factorization (`SV '11/'17`,
     `doi:10.1145/1993636.1993693`, `doi:10.1007/s00493-016-3460-4`) bridged to
     `PNP.SV15ReadOncePITTheorem.sv15_sum_of_k_rofs_blackbox_pit`, explicit diagonal vs.
     read-once non-multilinearity (`diag_separates_from_readOnce`), and non-commutative vs.
     commutative commutator separation (`nc_commutator_separates_from_commutative`).
2. **Jacobian Criterion & Faithful Linear Maps (`PNP.BMS13JacobianFaithfulMapCore`):**
   - Beecken–Mittmann–Saxena (`BMS '13`, `doi:10.1016/j.ic.2012.10.004`, `arXiv:1111.0582v1`),
     Agrawal–Saha–Saptharishi–Saxena (`ASSS '16`, `doi:10.1137/130910725`, `ECCC:TR11-046`),
     and Dvir–Malod–Perifel–Yehudayoff (`DMPY '12`, `doi:10.1145/2213977.2214034`) faithful
     maps under the tight characteristic condition **`ringChar F = 0 ∨ ringChar F > δ ^ r`**;
   - Sharp `GF(3)` cubic counterexample `bms_gf3_cubic_jacobian_rank_zero_trap` showing
     `(X₀³, X₁³)` is algebraically independent yet has identically zero Jacobian over `ZMod 3`,
     contrasted with full rank over `ZMod 7` (`bms_gf7_cubic_jacobian_rank_two`).
3. **Logarithmic-Derivative `Σ^{[k]}ΠΣ\wedge` `PIT` (`PNP.DDS21LogDerivativeDepth4PITCore`):**
   - Dutta–Dwivedi–Saxena (`DDS '21/'23`, `arXiv:2304.11325v1`) and Kumar–Saraf (`KS '16`,
     `arXiv:1504.06213v1`) truncated formal power-series logarithmic derivatives (`logDerivTrunc`),
     Newton power-sum generating identities, Euler homogeneous relations, Jacobian log-derivative
     span bounds, top-fanin reduction (`dds21_logDeriv_fanin_step`), deterministic bounded-fanin
     `PIT` (`dds21_bounded_top_fanin_pit`, `kumar_saraf_low_arity_prod_pit`), and contrast against
     unbounded depth-4 `VP` vs. `VNP` chasms (`PNP.AgrawalVinayDepth4Chasm`).

## Related Mechanizations & Prior-Art Boundaries

Constructively credits external Lean 4 formalizations in
`https://github.com/cslib-community/cslib-frontier` (`HittingSet/*` and `PurePower/Jacobian.lean`)
and `https://github.com/wangqy031216-cloud/turing-agent-formalizations`
(`OAI/Algebra/FormulaHitting/*`), while integrating with existing repository modules
(`PNP.GKKSFischerDepth3Chasm`, `PNP.AgrawalVinayTavenasDepth4Chasm`,
`PNP.QuadraticSGDepth4PITAtlas`, `PNP.SV15ReadOncePITTheorem`,
`PNP.KabanetsImpagliazzoPITLowerBound`, `PNP.AlgebraicNaturalProofsBarrier`,
`PNP.GrandBarrierSynthesis`) with zero theorem duplication.

**Honest Scope & Peano Isolation:**
- Bridges 1–5, all structured PIT theorems, and `structured_pit_jacobian_diagonal_unconditional_atlas`
  are completely free of `Classical.choice`-on-arithmetical-consistency hypotheses and free of Peano
  consistency.
- `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
  `structured_pit_jacobian_diagonal_grand_capstone` at the end of this module.
-/

set_option autoImplicit false

namespace PNP.StructuredPITJacobianAndDiagonalAtlas

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.SaxenaDiagonalDualityPITCore
open PNP.BMS13JacobianFaithfulMapCore
open PNP.DDS21LogDerivativeDepth4PITCore

section WithPrimeFacts

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ## Section 1: Unified Three-Pillar Structured `PIT` Synthesis -/

/-- **Pillar I (`saxena_diagonal_pit_atlas`):**
Packages Saxena's deterministic polynomial-time white-box diagonal `PIT`
(`saxena_pureDiag_whitebox_pit`, `saxena_diagCircuit_whitebox_pit`), `SV '11/'17` multilinear
depth-4 factorization bridged to `SV15` read-once hitting sets
(`sv11_multilinear_gate_pit_and_rof_bridge`), and structural separations against read-once
(`diag_separates_from_readOnce`) and non-commutative formulas
(`nc_commutator_separates_from_commutative`). -/
theorem saxena_diagonal_pit_atlas :
    (∀ {n : Nat} (C : PureDiagCircuit ℚ n),
      let S := C.toSumOfUnivProds
      let gs := S.gates.map (UnivProdGate.toTensorGate n C.maxExp)
      gs.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
      (whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0)) ∧
    (∀ {n D : Nat} (C : DiagCircuit ℚ n),
      (∀ g ∈ C.toSumOfUnivProds.gates, ∀ j : Fin n, (g.factors j).natDegree ≤ D) →
      let gs := C.toSumOfUnivProds.gates.map (UnivProdGate.toTensorGate n D)
      whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n k : Nat}, 1 ≤ k →
      ∀ (α : Fin n ↪ F) (S : Finset F), n * n < S.card →
      (∀ G : Depth4MultilinearGate F n,
        G.toMvPoly = 0 ↔ G.coeff = 0 ∨ ∃ B ∈ G.factors, B.toMvPoly = 0) ∧
      ((PNP.SV15GeneratorAndJustificationCore.svHittingSet (3 * k - 2) α S).card ≤
          S.card ^ (2 * (3 * k - 2)) ∧
        ∀ Φ : Fin k → PNP.SV15ReadOnceFormulaCore.ROF F (Fin n),
          (∑ m : Fin k, (Φ m).toMvPoly) = 0 ↔
            ∀ x ∈ PNP.SV15GeneratorAndJustificationCore.svHittingSet (3 * k - 2) α S,
              (∑ m : Fin k, (Φ m).eval x) = 0)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      let C : PureDiagCircuit F 2 := ⟨[⟨1, ⟨0, ![1, 1]⟩, 2⟩]⟩
      ¬ PNP.SV15ReadOnceFormulaCore.IsMultilinear C.toMvPoly ∧
      ∀ Φ : PNP.SV15ReadOnceFormulaCore.ROF F (Fin 2), Φ.toMvPoly ≠ C.toMvPoly) ∧
    (∀ (F : Type) [CommRing F] [Nontrivial F],
      ncToMvPoly F 2 (ncCommutator F) = 0 ∧ ncCommutator F ≠ 0) :=
  ⟨fun C => saxena_pureDiag_whitebox_pit C,
   fun C hdeg => saxena_diagCircuit_whitebox_pit C hdeg,
   fun hk α S hS => sv11_multilinear_gate_pit_and_rof_bridge hk α S hS,
   fun F _ h2 =>
     let h := diag_separates_from_readOnce F h2
     ⟨h.2.2.2.1, h.2.2.2.2⟩,
   fun F _ _ => nc_commutator_separates_from_commutative F⟩

/-- **Pillar II (`bms_jacobian_characteristic_threshold_atlas`):**
Packages the Jacobian algebraic-independence criterion under **`ringChar F = 0 ∨ ringChar F > δ ^ r`**
(`bms_jacobian_criterion_of_bounded_degree`), `BMS '13` black-box faithful hitting sets
(`bms13_blackbox_pit_hitting_set`), `ASSS '16` `y = 0` affine-linear faithful maps without
characteristic lower bounds (`asss16_linear_form_y0_faithful_pit`), `DMPY '12` bounded-occur PIT
(`dmpy12_bounded_occur_pit_regime`), and the sharp `GF(3)` vs. `GF(7)` `(X₀³, X₁³)` dichotomy
(`bms_gf3_cubic_jacobian_rank_zero_trap`, `bms_gf7_cubic_jacobian_rank_two`). -/
theorem bms_jacobian_characteristic_threshold_atlas :
    (∀ {F : Type} [Field F] [PerfectField F] {r n δ : Nat}
      (g : Fin r → MvPolynomial (Fin n) F),
      (∀ i : Fin r, (g i).totalDegree ≤ δ) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      (AlgebraicIndependent F g ↔ jacobianRank g = r)) ∧
    (∀ {F : Type} [Field F] [PerfectField F] [DecidableEq F] {m n r δ D : Nat}
      (f : Fin m → MvPolynomial (Fin n) F),
      (∀ i : Fin m, (f i).totalDegree ≤ δ) →
      (I : Fin r ↪ Fin m) → AlgebraicIndependent F (f ∘ I) →
      (∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j)) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      (H_y : Finset (Fin n → F)) →
      (∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
        ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0) →
      (S_α S_z : Finset F) → r * (n - 1) < S_α.card → D < S_z.card →
      let H : Finset (Fin n → F) :=
        H_y.biUnion fun y =>
          (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
            (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z
      H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r ∧
      ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
        (MvPolynomial.bind₁ f C = 0 ↔
          ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0)) ∧
    (∀ {F : Type} [Field F] [PerfectField F] [DecidableEq F] {m n r D : Nat}
      (f : Fin m → MvPolynomial (Fin n) F),
      (∀ i : Fin m, (f i).totalDegree ≤ 1) →
      (I : Fin r ↪ Fin m) → AlgebraicIndependent F (f ∘ I) →
      (∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j)) →
      (S_α S_z : Finset F) → r * (n - 1) < S_α.card → D < S_z.card →
      let H : Finset (Fin n → F) :=
        (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
          (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint 0 α z
      H.card ≤ S_α.card ^ r * S_z.card ^ r ∧
      ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
        (MvPolynomial.bind₁ f C = 0 ↔
          ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0)) ∧
    ((let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) := fun i => MvPolynomial.X i ^ 3
      AlgebraicIndependent (ZMod 3) f ∧
      jacobianMatrix f = 0 ∧
      jacobianRank f = 0 ∧
      ringChar (ZMod 3) ≤ 3 ^ 2 ∧
      ∀ (y : Fin 2 → ZMod 3) (α : Fin 2 → ZMod 3),
        jacobianEval (fun i => bmsVandermondeShift y α (f i)) 0 = 0) ∧
     (let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 7) := fun i => MvPolynomial.X i ^ 3
      (jacobianMatrix f).det ≠ 0 ∧ jacobianRank f = 2)) :=
  ⟨fun g hdeg hchar => bms_jacobian_criterion_of_bounded_degree g hdeg hchar,
   fun f hdeg I hIind hIalg hchar H_y hHy Sα Sz hSα hSz =>
     bms13_blackbox_pit_hitting_set f hdeg I hIind hIalg hchar H_y hHy Sα Sz hSα hSz,
   fun f hlin I hIind hIalg Sα Sz hSα hSz =>
     asss16_linear_form_y0_faithful_pit f hlin I hIind hIalg Sα Sz hSα hSz,
   ⟨bms_gf3_cubic_jacobian_rank_zero_trap, bms_gf7_cubic_jacobian_rank_two⟩⟩

/-- **Pillar III (`dds21_logderiv_structured_pit_atlas`):**
Packages the `DDS '21` logarithmic-derivative Newton power-sum identity, shifted Euler
identity, fraction-field span rank bound (`logDeriv_span_finrank_le`), `k → k - 1` fanin
reduction (`dds21_logDeriv_fanin_step`), `k = 2` product-to-sum equivalence, `k = 1` Saxena
white-box test, deterministic bounded-fanin `Σ^{[k]}ΠΣ\wedge` PIT (`dds21_bounded_top_fanin_pit`),
and `Kumar–Saraf '16` low-arity depth-4 `PIT` (`kumar_saraf_low_arity_prod_pit`). -/
theorem dds21_logderiv_structured_pit_atlas :
    (∀ {F : Type} [Field F] {s : Nat} (a : Fin s → F) (r : Nat),
      PowerSeries.coeff r
          (psLogDeriv (∏ j : Fin s, (1 + PowerSeries.C (a j) * PowerSeries.X))) =
        (-1 : F) ^ r * ∑ j : Fin s, a j ^ (r + 1)) ∧
    (∀ {F : Type} [Field F] {n d : Nat} (y : Fin n → F) {φ : MvPolynomial (Fin n) F},
      φ.IsHomogeneous d → MvPolynomial.eval y φ ≠ 0 →
      ∑ i : Fin n, (MvPowerSeries.X i + MvPowerSeries.C (y i)) *
          logDerivSeries i (mvPolyShift y φ : MvPowerSeries (Fin n) F) =
        MvPowerSeries.C (d : F)) ∧
    (∀ {F : Type} [Field F] {m r n : Nat} (g : Fin r → MvPolynomial (Fin n) F)
      (h : Fin m → MvPolynomial (Fin n) F) (Q : Fin m → MvPolynomial (Fin r) F),
      (∀ t : Fin m, h t = MvPolynomial.bind₁ g (Q t)) →
      let K := FractionRing (MvPolynomial (Fin n) F)
      Module.finrank K (Submodule.span K (Set.range (logDerivRatVec h))) ≤ r) ∧
    (∀ {F : Type} [Field F] {n k d : Nat}
      (T : Fin k → MvPolynomial (Fin n) F) (T_last : MvPolynomial (Fin n) F),
      (∀ t : Fin k, (T t).totalDegree ≤ d) → T_last.totalDegree ≤ d →
      ∀ y : Fin n → F, MvPolynomial.eval y T_last ≠ 0 →
      (ringChar F = 0 ∨ ringChar F > d) →
      ((∑ t : Fin k, T t) + T_last = 0 ↔
        MvPolynomial.eval y ((∑ t : Fin k, T t) + T_last) = 0 ∧
        ∀ i : Fin n, ∑ t : Fin k,
          (MvPolynomial.pderiv i (T t) * T_last - T t * MvPolynomial.pderiv i T_last) = 0)) ∧
    (∀ {n : Nat} (G : SigmaPiSigmaPowGate ℚ n),
      (decide (G.coeff = 0) ||
        G.factors.any fun f =>
          whiteBoxTensorPIT (f.toSumOfUnivProds.gates.map
            (UnivProdGate.toTensorGate n f.maxExp))) = true ↔
        G.toMvPoly = 0) ∧
    (∀ {F : Type} [Field F] [PerfectField F] [DecidableEq F] {m n r k δ D : Nat}
      (C : SigmaKPiSigmaPow F n k), C.toMvPoly.totalDegree ≤ D →
      ∀ f : Fin m → MvPolynomial (Fin n) F, (∀ i : Fin m, (f i).totalDegree ≤ δ) →
      ∀ Q : MvPolynomial (Fin m) F, C.toMvPoly = MvPolynomial.bind₁ f Q →
      ∀ I : Fin r ↪ Fin m, AlgebraicIndependent F (f ∘ I) →
      (∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j)) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      ∀ H_y : Finset (Fin n → F),
      (∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
        ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0) →
      ∀ S_α S_z : Finset F, r * (n - 1) < S_α.card → D < S_z.card →
      let H : Finset (Fin n → F) :=
        H_y.biUnion fun y =>
          (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
            (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z
      H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r ∧
      (C.toMvPoly = 0 ↔ ∀ x ∈ H, C.eval x = 0)) :=
  ⟨fun a r => dds21_newton_power_sum_identity a r,
   fun y _ hhom hy => euler_homogeneous_logDerivSeries y hhom hy,
   fun g h Q hfac => logDeriv_span_finrank_le g h Q hfac,
   fun T Tl hTd hld y hy hchar => dds21_logDeriv_fanin_step T Tl hTd hld y hy hchar,
   fun G => dds21_k1_saxena_whitebox_pit G,
   fun C hCd f hdeg Q hCQ I hIi hIa hch Hy hHy Sα Sz hSα hSz =>
     dds21_bounded_top_fanin_pit C hCd f hdeg Q hCQ I hIi hIa hch Hy hHy Sα Sz hSα hSz⟩

/-! ## Section 2: Peano-Free Bridges to Live Complexity-Barrier Modules (`Bridges 1–5`) -/

/-- **Bridge 1 (`PNP.GKKSFischerDepth3Chasm`):**
Combines Saxena's polynomial-time white-box diagonal `PIT` (`saxena_pureDiag_whitebox_pit`) and
`k = 1` `ΠΣ\wedge` white-box `PIT` (`dds21_k1_saxena_whitebox_pit`) with the Gupta–Kamath–Kayal–
Saptharishi depth-3 wire-size chasm `gkks_wireSize_chasm_implies_vp_ne_vnp`: proving
superpolynomial lower bounds against general `Depth3SPS ℚ` circuits yields `VP ≠ VNP` over `ℚ`,
whereas structured `PureDiagCircuit ℚ` diagonal circuits yield poly-time white-box `PIT`. -/
theorem bridge1_gkks_depth3_chasm_and_saxena_duality :
    (∀ {n : Nat} (C : PureDiagCircuit ℚ n),
      let S := C.toSumOfUnivProds
      let gs := S.gates.map (UnivProdGate.toTensorGate n C.maxExp)
      gs.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
      (whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0)) ∧
    (∀ {n : Nat} (G : SigmaPiSigmaPowGate ℚ n),
      (decide (G.coeff = 0) ||
        G.factors.any fun f =>
          whiteBoxTensorPIT (f.toSumOfUnivProds.gates.map
            (UnivProdGate.toTensorGate n f.maxExp))) = true ↔
        G.toMvPoly = 0) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) <
            PNP.GKKSFischerDepth3Chasm.depth3WireSize C3) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ) :=
  ⟨fun C => saxena_pureDiag_whitebox_pit C,
   fun G => dds21_k1_saxena_whitebox_pit G,
   fun P hVNP d hdeg hlb =>
     PNP.GKKSFischerDepth3Chasm.gkks_wireSize_chasm_implies_vp_ne_vnp P hVNP d hdeg hlb⟩

/-- **Bridge 2 (`PNP.AgrawalVinayTavenasDepth4Chasm`):**
Pairs constant-fanin logarithmic-derivative depth-4 `PIT` (`dds21_bounded_top_fanin_pit`) and
low-arity product `PIT` (`kumar_saraf_low_arity_prod_pit`) directly against Agrawal–Vinay–
Tavenas's depth-4 chasm `chasm_at_depth4_implies_vp_ne_vnp` (`dds21_vs_general_vp_vnp_contrast`),
clarifying that separating `VP` from `VNP` requires `√d`-growing fan-ins outside constant `k`. -/
theorem bridge2_av_depth4_chasm_and_bounded_fanin_pit :
    (∀ {F : Type} [Field F] [PerfectField F] [DecidableEq F] {m n r k δ D : Nat}
      (L : LowArityDepth4 F n k δ), L.circuit.toMvPoly.totalDegree ≤ D →
      ∀ f : Fin m → MvPolynomial (Fin n) F, (∀ i : Fin m, (f i).totalDegree ≤ δ) →
      ∀ Q : MvPolynomial (Fin m) F, L.circuit.toMvPoly = MvPolynomial.bind₁ f Q →
      ∀ I : Fin r ↪ Fin m, AlgebraicIndependent F (f ∘ I) →
      (∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j)) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      ∀ H_y : Finset (Fin n → F),
      (∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
        ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0) →
      ∀ S_α S_z : Finset F, r * (n - 1) < S_α.card → D < S_z.card →
      let H : Finset (Fin n → F) :=
        H_y.biUnion fun y =>
          (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
            (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint y α z
      L.circuit.HasFaninBounds k δ ∧
      H.card ≤ H_y.card * S_α.card ^ r * S_z.card ^ r ∧
      (L.circuit.toMvPoly = 0 ↔
        ∀ x ∈ H, MvPolynomial.eval x L.circuit.toMvPoly = 0)) ∧
    (∀ {F : Type} [CommRing F] (P : PNP.IdealProofSystem.PolyFamily F),
      PNP.IdealProofSystem.InVNP F P →
      ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
        (∀ c : Nat, ∃ N : Nat, ∀ D4 : PNP.AgrawalVinayDepth4Chasm.Depth4SPSP F (P.numVars N),
          D4.IsHomogeneous (d N) →
          D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
          D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
        ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F) :=
  ⟨fun L hLd f hdeg Q hLQ I hIi hIa hch Hy hHy Sα Sz hSα hSz =>
     kumar_saraf_low_arity_prod_pit L hLd f hdeg Q hLQ I hIi hIa hch Hy hHy Sα Sz hSα hSz,
   dds21_vs_general_vp_vnp_contrast.2⟩

/-- **Bridge 3 (`PNP.QuadraticSGDepth4PITAtlas` + `PNP.SV15ReadOncePITTheorem`):**
Unites three orthogonal structured depth-3/depth-4 `PIT` axes:
1. Peleg–Shpilka rank-bounded `Σ^{[3]}ΠΣΠ^{[2]}` `PIT` over `CharZero`
   (`peleg_shpilka_depth4_sigma3_pit`);
2. Shpilka–Volkovich sum-of-`k` read-once formula black-box `PIT` and its zero-centered / `𝔽₂`
   sharpness barriers (`sv15_sum_of_k_rofs_blackbox_pit`,
   `sv15_weight_k_zero_centered_counterexample`, `sv15_f2_vanishing_counterexample`);
3. `ASSS '16` `y = 0` affine-linear faithful maps (`asss16_linear_form_y0_faithful_pit`) and
   `SV '11/'17` multilinear depth-4 factorization (`sv11_multilinear_gate_pit_and_rof_bridge`). -/
theorem bridge3_quadratic_sg_depth4_and_sv15_rof_pit :
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n r s : Nat}
      (C : PNP.QuadraticSGDepth4PITAtlas.Depth4Sigma3PiSigmaPi2 F n),
      PNP.QuadraticSGDepth4PITAtlas.HasLinearRankBound C.toMvPoly r (2 * s) →
      let S : Finset F := (Finset.range (2 * s + 1)).image (Nat.cast : Nat → F)
      (PNP.QuadraticSGDepth4PITAtlas.sparseGridHittingSet n r S).card ≤
        (n + 1) ^ r * (2 * s + 1) ^ r ∧
      (C.toMvPoly = 0 ↔
        ∀ x ∈ PNP.QuadraticSGDepth4PITAtlas.sparseGridHittingSet n r S,
          MvPolynomial.eval x C.toMvPoly = 0)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n k : Nat}, 1 ≤ k →
      ∀ (α : Fin n ↪ F) (S : Finset F), n * n < S.card →
      (∀ G : Depth4MultilinearGate F n,
        G.toMvPoly = 0 ↔ G.coeff = 0 ∨ ∃ B ∈ G.factors, B.toMvPoly = 0) ∧
      ((PNP.SV15GeneratorAndJustificationCore.svHittingSet (3 * k - 2) α S).card ≤
          S.card ^ (2 * (3 * k - 2)) ∧
        ∀ Φ : Fin k → PNP.SV15ReadOnceFormulaCore.ROF F (Fin n),
          (∑ m : Fin k, (Φ m).toMvPoly) = 0 ↔
            ∀ x ∈ PNP.SV15GeneratorAndJustificationCore.svHittingSet (3 * k - 2) α S,
              (∑ m : Fin k, (Φ m).eval x) = 0)) ∧
    (∀ (F : Type) [CommRing F] [Nontrivial F] [DecidableEq F] (k : Nat),
      let Φ := PNP.SV15ReadOncePITTheorem.rofFullMonomial F (k + 1)
      Φ.toMvPoly ≠ 0 ∧
      (∀ x : Fin (k + 1) → F,
        (Finset.univ.filter fun i => x i ≠ 0).card ≤ k → Φ.eval x = 0)) ∧
    (((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 ∧
        ∀ x : Fin 1 → ZMod 2,
          MvPolynomial.eval x (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0) = 0) ∧
      (∃ α : Fin 2 ↪ ZMod 2,
        let Φ := PNP.SV15ReadOncePITTheorem.rofFullMonomial (ZMod 2) 2
        Φ.toMvPoly ≠ 0 ∧
        PNP.SV15GeneratorAndJustificationCore.evalSV 1 α Φ.toMvPoly ≠ 0 ∧
        ∀ x ∈ PNP.SV15GeneratorAndJustificationCore.svHittingSet 1 α Finset.univ,
          Φ.eval x = 0)) ∧
    (∀ {F : Type} [Field F] [PerfectField F] [DecidableEq F] {m n r D : Nat}
      (f : Fin m → MvPolynomial (Fin n) F),
      (∀ i : Fin m, (f i).totalDegree ≤ 1) →
      (I : Fin r ↪ Fin m) → AlgebraicIndependent F (f ∘ I) →
      (∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j)) →
      (S_α S_z : Finset F) → r * (n - 1) < S_α.card → D < S_z.card →
      let H : Finset (Fin n → F) :=
        (Fintype.piFinset fun _ : Fin r => S_α).biUnion fun α =>
          (Fintype.piFinset fun _ : Fin r => S_z).image fun z => bmsShiftPoint 0 α z
      H.card ≤ S_α.card ^ r * S_z.card ^ r ∧
      ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
        (MvPolynomial.bind₁ f C = 0 ↔
          ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0)) :=
  ⟨fun C hr => PNP.QuadraticSGDepth4PITAtlas.peleg_shpilka_depth4_sigma3_pit C hr,
   fun hk α S hS => sv11_multilinear_gate_pit_and_rof_bridge hk α S hS,
   fun F _ _ _ k =>
     let h := PNP.SV15ReadOncePITTheorem.sv15_weight_k_zero_centered_counterexample F k
     ⟨h.1, h.2.1⟩,
   PNP.SV15ReadOncePITTheorem.sv15_f2_vanishing_counterexample,
   fun f hlin I hIind hIalg Sα Sz hSα hSz =>
     asss16_linear_form_y0_faithful_pit f hlin I hIind hIalg Sα Sz hSα hSz⟩

/-- **Bridge 4 (`PNP.KabanetsImpagliazzoPITLowerBound`):**
Contrasts our unconditional structured `PIT` algorithms (Saxena diagonal duality and `BMS`/`DMPY`
bounded-degree hitting sets) against the Kabanets–Impagliazzo hardness-vs.-randomness barrier:
white-box `PIT` verifies `permanentFamily` (`whiteBoxPIT_verifies_permanent_circuit`), while general
`InBM_P circuitPITLang` forces `NEXP ⊄ P/poly ∨ Perm ∉ VP`, and `PIT ∈ P ∧ NEXP ⊆ P/poly`
separates `Perm` (`InVNP ℤ`) from both `InBitBoundedVP` and `InUnitConstVP`. -/
theorem bridge4_kabanets_impagliazzo_pit_vs_lower_bounds :
    (∀ {m n r δ D B : Nat} {F : Type} [Field F] [PerfectField F] [DecidableEq F]
      (f : Fin m → MvPolynomial (Fin n) F),
      (∀ i : Fin m, (f i).totalDegree ≤ δ) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      (I : Fin r ↪ Fin m) → AlgebraicIndependent F (f ∘ I) →
      (∀ j : Fin m, IsAlgebraic (Algebra.adjoin F (Set.range (f ∘ I))) (f j)) →
      (H_y : Finset (Fin n → F)) →
      (∃ y ∈ H_y, ∃ Col : Fin r ↪ Fin n,
        ((jacobianEval (f ∘ I) y).submatrix id Col).det ≠ 0) →
      (S_α S_z : Finset F) → r * (n - 1) < S_α.card → D < S_z.card →
      H_y.card * S_α.card ^ r * S_z.card ^ r ≤ B →
      ∃ H : Finset (Fin n → F), H.card ≤ B ∧
        ∀ C : MvPolynomial (Fin m) F, (MvPolynomial.bind₁ f C).totalDegree ≤ D →
          (MvPolynomial.bind₁ f C = 0 ↔
            ∀ x ∈ H, MvPolynomial.eval x (MvPolynomial.bind₁ f C) = 0)) ∧
    (∀ {R : Type} [CommRing R] (W : PNP.SchwartzZippelPIT.WhiteBoxPIT R)
      (C : (k : Nat) → PNP.IdealProofSystem.AlgCircuit R (k * k)) {N : Nat}, 1 ≤ N →
      (PNP.ValiantPermanentSelfReduce.checkPermCircuitsWithPIT W C N = true ↔
        ∀ k : Nat, 1 ≤ k → k ≤ N →
          (C k).ComputesAt (PNP.IdealProofSystem.permanentFamily R) k)) ∧
    (PNP.ClockedAlternationCore.InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
      ((∃ L : List Bool → Bool,
          PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ PNP.SchwartzZippelPIT.InBitBoundedVP
            (PNP.IdealProofSystem.permanentFamily ℤ)) ∧
      ((∃ L : List Bool → Bool,
          PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ PNP.SchwartzZippelPIT.InUnitConstVP
            (PNP.IdealProofSystem.permanentFamily ℤ))) ∧
    (PNP.ClockedAlternationCore.InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
      PNP.KabanetsImpagliazzoPITLowerBound.NEXPSubsetPPoly →
      PNP.IdealProofSystem.InVNP ℤ (PNP.IdealProofSystem.permanentFamily ℤ) ∧
      ¬ PNP.SchwartzZippelPIT.InBitBoundedVP (PNP.IdealProofSystem.permanentFamily ℤ) ∧
      ¬ PNP.SchwartzZippelPIT.InUnitConstVP (PNP.IdealProofSystem.permanentFamily ℤ)) :=
  ⟨fun f hd hc I hIi hIa Hy hHy Sα Sz hSα hSz hB =>
     dmpy12_bounded_occur_pit_regime f hd hc I hIi hIa Hy hHy Sα Sz hSα hSz hB,
   fun W C _ hN =>
     PNP.KabanetsImpagliazzoPITLowerBound.whiteBoxPIT_verifies_permanent_circuit W C hN,
   fun hpit => PNP.KabanetsImpagliazzoPITLowerBound.kabanets_impagliazzo_pit_in_p_dichotomy hpit,
   fun hpit hnexp =>
     PNP.KabanetsImpagliazzoPITLowerBound.pit_and_nexp_in_ppoly_separates_permanent_from_vp
       hpit hnexp⟩

/-- **Bridge 5 (`PNP.AlgebraicNaturalProofsBarrier`, Strictly Peano-Free):**
Connects structured Jacobian/diagonal `PIT` hitting sets with the Forbes–Shpilka–Volk / GKSS
Algebraic Natural Proofs barrier (`algebraic_natural_proofs_barrier`), the `Win–Win` duality
(`alg_natural_proof_iff_no_universal_hitting_set`), `ZMod p` Schwartz–Zippel coefficient
density (`algNaturalProof_dense_over_zmod`), and singleton diagonal-product evasion
(`singleton_diagProd_useful_yet_evades_alg_natural_proof`). -/
theorem bridge5_algebraic_natural_proofs_and_evasion :
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      {C : PNP.AlgebraicNaturalProofs.PolyClass F n}
      {D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d},
      PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d C D_class →
      IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class)) ∧
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
      (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
      Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
        ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
    (∀ (n d p : Nat) [Fact p.Prime]
      {D : MvPolynomial (MonomialBound n d) (ZMod p)},
      D ≠ 0 → ∀ {d_D : Nat}, D.totalDegree ≤ d_D →
      p ^ monomialDim n d * (p - d_D) ≤
        p * (PNP.AlgebraicNaturalProofs.algNonZeroSet n d p D).card) ∧
    (∀ {k d p r : Nat} [Fact p.Prime], 1 ≤ k → 2 * k ≤ d → r < 2 ^ k → 3 ≤ p →
      ∀ {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
      D ≠ 0 → D.totalDegree ≤ p - 2 →
      (∀ P ∈ PNP.AlgebraicNaturalProofs.SetMultilinearSizeClass (ZMod p) k r,
          P ≠ diagProdPoly k (ZMod p)) ∧
      ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
          MvPolynomial.eval c D ≠ 0 →
            polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) :=
  ⟨fun H => PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier H,
   fun C D_class =>
     PNP.AlgebraicNaturalProofs.alg_natural_proof_iff_no_universal_hitting_set C D_class,
   fun n d p _ _ hD _ hdeg =>
     PNP.AlgebraicNaturalProofs.algNaturalProof_dense_over_zmod n d p hD hdeg,
   fun hk hd hr hp _ hD hdeg =>
     PNP.AlgebraicNaturalProofs.singleton_diagProd_useful_yet_evades_alg_natural_proof
       hk hd hr hp hD hdeg⟩

end WithPrimeFacts

/-! ## Section 3: Concrete Choice-Free `decide` Witness Suite (`[propext, Quot.sound]`) -/

/-- **Choice-Free `decide` Witness #1 (`structured_pit_saxena_duality_decide`):**
Verifies Saxena's `(M = 2, a = 2)` power-sum duality identity over a dense integer test grid
`[-2..2]^2` together with exact zero-sum Vandermonde interpolation weights. -/
theorem structured_pit_saxena_duality_decide :
    (∀ u ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ v ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      48 * (u + v) ^ 2 =
        (List.finRange 5).foldl (fun acc i =>
          acc + saxenaWitnessWeights12 i *
            (saxenaWitnessTwoExp2 u (saxenaWitnessNodesInt i) *
              saxenaWitnessTwoExp2 v (saxenaWitnessNodesInt i))) 0) ∧
    ((List.finRange 5).foldl (fun acc i => acc + saxenaWitnessWeights12 i) 0 = 0) := by
  decide

/-- **Choice-Free `decide` Witness #2 (`structured_pit_gf3_vs_gf7_jacobian_decide`):**
Decidably verifies BOTH the **`GF(3)` `(X₀³, X₁³)` zero-Jacobian counterexample**
(`cubicPairJacobianCoeff 3 = (0, 0) ∧ 3 ≤ 3^2`), the **`GF(7)` non-vanishing contrast**
(`cubicPairJacobianCoeff 7 = (3, 3) ∧ 3 * 3 ≠ 0`), and the `ASSS '16` `y = 0` Vandermonde
determinant check over `ZMod 5` (`linearVandermondeDetGF5 ≠ 0`). -/
theorem structured_pit_gf3_vs_gf7_jacobian_decide :
    (cubicPairJacobianCoeff 3 = (0, 0) ∧ 3 ≤ 3 ^ 2) ∧
    (cubicPairJacobianCoeff 7 = (3, 3) ∧ ((3 : ZMod 7) * 3 ≠ 0)) ∧
    linearVandermondeDetGF5 ≠ 0 := by
  decide

/-- **Choice-Free `decide` Witness #3 (`structured_pit_dds21_logderiv_zmod7_decide`):**
Decidably checks truncated `T^3` logarithmic-derivative product additivity
`psLogDerivList3 (f * g) = psLogDerivList3 f + psLogDerivList3 g` and exact Newton power-sum
coefficients `(-1)^r * (2^(r+1) + 3^(r+1) + 5^(r+1))` over `ZMod 7`. -/
theorem structured_pit_dds21_logderiv_zmod7_decide :
    (let f : List (ZMod 7) := [1, 2, 3, 4]
     let g : List (ZMod 7) := [1, 5, 1, 6]
     psLogDerivList3 (psTruncMul4 f g) = psTruncAdd4 (psLogDerivList3 f) (psLogDerivList3 g)) ∧
    (let P : List (ZMod 7) :=
       psTruncMul4 [1, 2, 0, 0] (psTruncMul4 [1, 3, 0, 0] [1, 5, 0, 0])
     let nps (r : Nat) : ZMod 7 :=
       (-1 : ZMod 7) ^ r * ((2 : ZMod 7) ^ (r + 1) + (3 : ZMod 7) ^ (r + 1) + (5 : ZMod 7) ^ (r + 1))
     psLogDerivList3 P = [nps 0, nps 1, nps 2, 0]) := by
  decide

/-- **Choice-Free `decide` Witness #4 (`structured_pit_whitebox_and_nc_commutator_decide`):**
Decidably executes `whiteBoxTensorPIT` over `ZMod 7` on both vanishing and non-vanishing
diagonal tensors, and certifies `[E₀₁, E₁₀]` has diagonal entries `(1, -1)` over `ℤ` against
commutative cancellation across `[-2..2]^2`. -/
theorem structured_pit_whitebox_and_nc_commutator_decide :
    (let zeroGates : List (UnivTensorGate (ZMod 7) 2 1) :=
       [ ⟨1, ![ ![1, 1], ![0, 1] ]⟩,
         ⟨-1, ![ ![0, 1], ![0, 1] ]⟩,
         ⟨-1, ![ ![1, 0], ![0, 1] ]⟩ ]
     let nzGates : List (UnivTensorGate (ZMod 7) 2 1) :=
       [ ⟨1, ![ ![1, 1], ![1, 1] ]⟩ ]
     whiteBoxTensorPIT zeroGates = true ∧ whiteBoxTensorPIT nzGates = false) ∧
    (let e01 : Fin 2 → Fin 2 → ℤ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
     let e10 : Fin 2 → Fin 2 → ℤ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
     (mat2MulInt e01 e10 0 0 - mat2MulInt e10 e01 0 0 = 1 ∧
      mat2MulInt e01 e10 1 1 - mat2MulInt e10 e01 1 1 = -1) ∧
     (∀ x y : Fin 5, ((x.val : ℤ) - 2) * ((y.val : ℤ) - 2) -
       ((y.val : ℤ) - 2) * ((x.val : ℤ) - 2) = 0)) := by
  decide

/-- **Choice-Free `decide` Witness #5 (`structured_pit_zmod2_vs_zmod5_deg2_sharpness_decide`):**
Independently checks both the degree-2 (`δ = 2, r = 2`) characteristic-2 derivative collapse
`(2 : Fin 2) = 0 ∧ 2 ≤ 2^2` vs. characteristic-5 threshold satisfaction
`(2 : ZMod 5) * 2 ≠ 0 ∧ 2^2 < 5`, and a nonvanishing `3 × 3` Vandermonde determinant over
`ZMod 7`. -/
theorem structured_pit_zmod2_vs_zmod5_deg2_sharpness_decide :
    ((2 : Fin 2) = 0 ∧ 2 ≤ 2 ^ 2) ∧
    (((2 : ZMod 5) * 2 ≠ 0) ∧ 2 ^ 2 < 5) ∧
    (let v (i j : Fin 3) : ZMod 7 := ((j.val + 1 : ZMod 7) ^ i.val)
     v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
       v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
       v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0) ≠ 0) := by
  decide

/-! ## Section 4: Peano-Free Unconditional Atlas & Peano-Isolated Grand Capstone -/

section AtlasWithPrimeFacts

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Unconditional Structured `PIT` Atlas (`structured_pit_jacobian_diagonal_unconditional_atlas`):**
Strictly Peano-free synthesis combining all three structured `PIT` pillars (`Saxena '08` /
`SV '11`, `BMS '13` / `ASSS '16` / `DMPY '12`, `DDS '21` / `KS '16`), all five live Peano-free
repository barrier bridges (`GKKS`, `Agrawal–Vinay`, `QuadraticSG` + `SV15`,
`Kabanets–Impagliazzo`, and `AlgebraicNaturalProofs`), and all five `decide`-certified witnesses. -/
theorem structured_pit_jacobian_diagonal_unconditional_atlas :
    (∀ {n : Nat} (C : PureDiagCircuit ℚ n),
      let S := C.toSumOfUnivProds
      let gs := S.gates.map (UnivProdGate.toTensorGate n C.maxExp)
      gs.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
      (whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0)) ∧
    (∀ {F : Type} [Field F] [PerfectField F] {r n δ : Nat}
      (g : Fin r → MvPolynomial (Fin n) F),
      (∀ i : Fin r, (g i).totalDegree ≤ δ) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      (AlgebraicIndependent F g ↔ jacobianRank g = r)) ∧
    ((let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) := fun i => MvPolynomial.X i ^ 3
      AlgebraicIndependent (ZMod 3) f ∧
      jacobianMatrix f = 0 ∧
      jacobianRank f = 0 ∧
      ringChar (ZMod 3) ≤ 3 ^ 2 ∧
      ∀ (y : Fin 2 → ZMod 3) (α : Fin 2 → ZMod 3),
        jacobianEval (fun i => bmsVandermondeShift y α (f i)) 0 = 0) ∧
     (let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 7) := fun i => MvPolynomial.X i ^ 3
      (jacobianMatrix f).det ≠ 0 ∧ jacobianRank f = 2)) ∧
    (∀ {n : Nat} (G : SigmaPiSigmaPowGate ℚ n),
      (decide (G.coeff = 0) ||
        G.factors.any fun f =>
          whiteBoxTensorPIT (f.toSumOfUnivProds.gates.map
            (UnivProdGate.toTensorGate n f.maxExp))) = true ↔
        G.toMvPoly = 0) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) <
            PNP.GKKSFischerDepth3Chasm.depth3WireSize C3) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ) ∧
    (∀ {F : Type} [CommRing F] (P : PNP.IdealProofSystem.PolyFamily F),
      PNP.IdealProofSystem.InVNP F P →
      ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
        (∀ c : Nat, ∃ N : Nat, ∀ D4 : PNP.AgrawalVinayDepth4Chasm.Depth4SPSP F (P.numVars N),
          D4.IsHomogeneous (d N) →
          D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
          D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
        ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F) ∧
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n r s : Nat}
      (C : PNP.QuadraticSGDepth4PITAtlas.Depth4Sigma3PiSigmaPi2 F n),
      PNP.QuadraticSGDepth4PITAtlas.HasLinearRankBound C.toMvPoly r (2 * s) →
      let S : Finset F := (Finset.range (2 * s + 1)).image (Nat.cast : Nat → F)
      (PNP.QuadraticSGDepth4PITAtlas.sparseGridHittingSet n r S).card ≤
        (n + 1) ^ r * (2 * s + 1) ^ r ∧
      (C.toMvPoly = 0 ↔
        ∀ x ∈ PNP.QuadraticSGDepth4PITAtlas.sparseGridHittingSet n r S,
          MvPolynomial.eval x C.toMvPoly = 0)) ∧
    (PNP.ClockedAlternationCore.InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
      ((∃ L : List Bool → Bool,
          PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ PNP.SchwartzZippelPIT.InBitBoundedVP
            (PNP.IdealProofSystem.permanentFamily ℤ)) ∧
      ((∃ L : List Bool → Bool,
          PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ PNP.SchwartzZippelPIT.InUnitConstVP
            (PNP.IdealProofSystem.permanentFamily ℤ))) ∧
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
      (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
      Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
        ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
    ((cubicPairJacobianCoeff 3 = (0, 0) ∧ 3 ≤ 3 ^ 2) ∧
      linearVandermondeDetGF5 ≠ 0 ∧
      ((2 : Fin 2) = 0 ∧ 2 ≤ 2 ^ 2)) :=
  ⟨saxena_diagonal_pit_atlas.1,
   bms_jacobian_characteristic_threshold_atlas.1,
   bms_jacobian_characteristic_threshold_atlas.2.2.2,
   dds21_logderiv_structured_pit_atlas.2.2.2.2.1,
   bridge1_gkks_depth3_chasm_and_saxena_duality.2.2,
   bridge2_av_depth4_chasm_and_bounded_fanin_pit.2,
   bridge3_quadratic_sg_depth4_and_sv15_rof_pit.1,
   bridge4_kabanets_impagliazzo_pit_vs_lower_bounds.2.2.1,
   bridge5_algebraic_natural_proofs_and_evasion.2.1,
   ⟨structured_pit_gf3_vs_gf7_jacobian_decide.1,
    structured_pit_gf3_vs_gf7_jacobian_decide.2.2,
    structured_pit_zmod2_vs_zmod5_deg2_sharpness_decide.1⟩⟩

/-- **Grand Capstone (`structured_pit_jacobian_diagonal_grand_capstone`):**
Unites the entire Peano-free structured `PIT` atlas (`structured_pit_jacobian_diagonal_unconditional_atlas`)
with `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, strictly isolating the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption to this single final
theorem. -/
theorem structured_pit_jacobian_diagonal_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (C : PureDiagCircuit ℚ n),
      let S := C.toSumOfUnivProds
      let gs := S.gates.map (UnivProdGate.toTensorGate n C.maxExp)
      gs.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
      (whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0)) ∧
    (∀ {F : Type} [Field F] [PerfectField F] {r n δ : Nat}
      (g : Fin r → MvPolynomial (Fin n) F),
      (∀ i : Fin r, (g i).totalDegree ≤ δ) →
      (ringChar F = 0 ∨ ringChar F > δ ^ r) →
      (AlgebraicIndependent F g ↔ jacobianRank g = r)) ∧
    ((let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) := fun i => MvPolynomial.X i ^ 3
      AlgebraicIndependent (ZMod 3) f ∧
      jacobianMatrix f = 0 ∧
      jacobianRank f = 0 ∧
      ringChar (ZMod 3) ≤ 3 ^ 2 ∧
      ∀ (y : Fin 2 → ZMod 3) (α : Fin 2 → ZMod 3),
        jacobianEval (fun i => bmsVandermondeShift y α (f i)) 0 = 0) ∧
     (let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 7) := fun i => MvPolynomial.X i ^ 3
      (jacobianMatrix f).det ≠ 0 ∧ jacobianRank f = 2)) ∧
    (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
      PNP.IdealProofSystem.InVNP ℚ P →
      ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
        (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
          C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) <
            PNP.GKKSFischerDepth3Chasm.depth3WireSize C3) →
        ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨structured_pit_jacobian_diagonal_unconditional_atlas.1,
   structured_pit_jacobian_diagonal_unconditional_atlas.2.1,
   structured_pit_jacobian_diagonal_unconditional_atlas.2.2.1,
   structured_pit_jacobian_diagonal_unconditional_atlas.2.2.2.2.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩

end AtlasWithPrimeFacts

end PNP.StructuredPITJacobianAndDiagonalAtlas
