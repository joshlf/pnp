/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazRazborovWPHPDAGResLB
import PNP.RazborovMatroidTensorCoreBoundTheorem
import PNP.WeakPigeonholeResolutionAtlas
import PNP.KrajicekRLogWPHPUpperBounds
import PNP.WeakPigeonholeRLogAtlas
import PNP.PitassiRazRegularResWPHPLB
import PNP.WeakPigeonholeSubexpResAtlas
import PNP.RazborovCompletePMResLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Unconditional Weak Pigeonhole `DAGRes` Atlas and Barrier Bridges

Discharges the `RazborovCoreBound c` assumption unconditionally with the explicit constant
`razborovDenseCoreConst = 4096 ≥ 4096` proved in `PNP.RazborovMatroidTensorCoreBoundTheorem`,
unlocking all downstream weak-pigeonhole resolution and bounded-depth / `R(log)` separation results
across the repository without hypotheses:

1. **Unconditional Arbitrary-`m` `DAGRes` & `RegularRes` Lower Bounds (`Section 1`):**
   - `razborov_m_independent_unconditional`: every `DAGRes` refutation of `fwphpCNF m n` of size
     `S` satisfies `n < 4096 * (Nat.log2 S + 1) ^ 3`, independent of `m`.
   - `raz_razborov_wphp_dagRes_exp_lb_unconditional`: whenever `4096 * r ^ 3 ≤ n`, every `DAGRes`
     refutation of `fwphpCNF m n` or `wphpCNF m n` has size at least `2 ^ r`.
   - `dagRes_vs_resLog_wphpSq_unconditional`, `weak_pigeonhole_resolution_atlas_unconditional`,
     `dagRes_strictly_qp_below_rLogVar_unconditional`,
     `weak_pigeonhole_rLog_wphpSq_separation_unconditional`,
     `regularRes_wphp_arbitrary_m_lb_unconditional`, and
     `weak_pigeonhole_subexp_res_unconditional_sandwich`.
2. **Comparison with `PM_{2n+1}` & Assumption-Free Complexity Barrier Bridges (`Section 2`):**
   - Compares our `exp(Ω(n^{1/3}))` weak-PHP `DAGRes` lower bound against Razborov's (2004)
     `exp(Ω(n))` `DAGRes` lower bound for `PM_{2n+1}` on `K_{2n+1}` and `PPA` `Lonely` totality
     (`dense_wphp_vs_completeOddPM_dagRes_atlas`).
   - Bridges unconditionally with `PNP.AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`),
     `PNP.NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`,
     `razborov_rudich_barrier`), and `PNP.PichVTC0AndVNC1Unprovability`
     (`v0_vtc0_vnc1_unconditional_witnessing_contrast`).
3. **Isolated `Peano`-Consistency Capstone (`Section 3`):**
   - `dense_wphp_grand_barrier_synthesis_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` bridge, leaving Sections 1
     and 2 completely free of consistency assumptions.

## References
- A. A. Razborov (2003), *Resolution lower bounds for the weak functional pigeonhole principle*,
  *Theor. Comput. Sci.* 303(1):233–243, `doi:10.1016/S0304-3975(02)00453-X`.
- A. A. Razborov (2004), *Resolution lower bounds for perfect matching principles*,
  *J. Comput. Syst. Sci.* 69(1):3–24, `doi:10.1016/j.jcss.2004.01.004`.
-/

set_option autoImplicit false

namespace PNP.DenseWeakPHPUnconditionalDAGResAtlas

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.RegularResAndROBP (RegularResProof)
open PNP.BussPudlakLiarGame (ceilLog2)
open PNP.ResKCoreAndHierarchy (ResKProof)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.RazborovMatroidTensorCoreBoundTheorem
open PNP.WeakPigeonholeResolutionAtlas
open PNP.KrajicekRLogAndWPHPCore
open PNP.KrajicekRLogWPHPUpperBounds
open PNP.WeakPigeonholeRLogAtlas
open PNP.PitassiRazRegularResWPHPLB
open PNP.BussPitassiSubexpResolutionUB
open PNP.WeakPigeonholeSubexpResAtlas
open PNP.PerfectMatchingPrincipleCore (completeOddPM)
open PNP.GraphBijectivePHPExpanderResLB (expGraphResConst)
open PNP.QueryTFNP (lonelyPaired)
open PNP.RazborovCompletePMResLB
open PNP.ParisWilkieAC0FregeIndependence (NumTerm singleLen isParityPrefixForm)
open PNP.SecondOrderBoundedArith (VTC0Proof V0CalcProof VNC1Proof circuitEncLen
  BoolCircuitDAG InNC1 phpSigmaB0Form)

/-! ## Section 1: Unconditional Arbitrary-`m` Weak-PHP `DAGRes` & Separation Atlas -/

/-- Explicit core-bound verification: `4096 ≤ razborovDenseCoreConst` and
`RazborovCoreBound razborovDenseCoreConst` hold unconditionally. -/
theorem dense_wphp_core_const_ge_4096 :
    4096 ≤ razborovDenseCoreConst ∧ RazborovCoreBound razborovDenseCoreConst :=
  ⟨by decide, razborovCoreBound_proved⟩

/-- **Unconditional `m`-independent bound (`razborov_m_independent_unconditional`):**
For every `m` and `n`, every `DAGRes` refutation `π` of `fwphpCNF m n` satisfies
`n < razborovDenseCoreConst * (Nat.log2 π.size + 1) ^ 3`. -/
theorem razborov_m_independent_unconditional (m n : Nat) (π : DAGResProof (fwphpCNF m n)) :
    n < razborovDenseCoreConst * (Nat.log2 π.size + 1) ^ 3 :=
  razborov_m_independent_of_core razborovDenseCoreConst (by decide) razborovCoreBound_proved m n π

/-- **Unconditional arbitrary-`m` `DAGRes` exponential lower bound
(`raz_razborov_wphp_dagRes_exp_lb_unconditional`):** For every `m`, `n`, and `r` with
`razborovDenseCoreConst * r ^ 3 ≤ n` (`razborovDenseCoreConst = 4096`), every `DAGRes`
refutation of `fwphpCNF m n` or `wphpCNF m n` has size at least `2 ^ r`. -/
theorem raz_razborov_wphp_dagRes_exp_lb_unconditional (m n r : Nat)
    (hr : razborovDenseCoreConst * r ^ 3 ≤ n) :
    (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
    (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size) :=
  raz_razborov_wphp_dagRes_exp_lb razborovDenseCoreConst (by decide)
    razborovCoreBound_proved m n r hr

/-- **Unconditional `DAGRes` versus `Res(log n)` separation on `WPHP(n², n)`
(`dagRes_vs_resLog_wphpSq_unconditional`):** For `n ≥ 2` and `4096 * r ^ 3 ≤ n`, `WPHP(n², n)`
has a `Res(⌈log₂ n⌉ + 2)` refutation of size `≤ 2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2)` while every
`DAGRes` refutation has size at least `2 ^ r`. -/
theorem dagRes_vs_resLog_wphpSq_unconditional (n r : Nat) (hn : 2 ≤ n)
    (hr : razborovDenseCoreConst * r ^ 3 ≤ n) :
    (∃ ρ : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
      ρ.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ δ : DAGResProof (wphpCNF (n * n) n), 2 ^ r ≤ δ.size) :=
  dagRes_vs_resLog_wphpSq_of_core razborovDenseCoreConst (by decide)
    razborovCoreBound_proved n r hn hr

/-- **Unconditional arbitrary-`m` Resolution atlas
(`weak_pigeonhole_resolution_atlas_unconditional`):** Eliminates the `RazborovCoreBound`
hypothesis from `weak_pigeonhole_resolution_atlas_of_core`, pinning `wphpCNF m n` between `2 ^ r`
and `2 ^ (24 * bpK n)` for `m ≥ bpPigeons n`. -/
theorem weak_pigeonhole_resolution_atlas_unconditional :
    (∀ (m n r : Nat), razborovDenseCoreConst * r ^ 3 ≤ n →
      (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) ∧
    (∀ (m n r : Nat), 2 ≤ n → bpPigeons n ≤ m → razborovDenseCoreConst * r ^ 3 ≤ n →
      ∃ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size ∧ π.size ≤ 2 ^ (24 * bpK n)) :=
  weak_pigeonhole_resolution_atlas_of_core razborovDenseCoreConst (by decide)
    razborovCoreBound_proved

/-- **Unconditional strict quasipolynomial separation `DAGRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)`
(`dagRes_strictly_qp_below_rLogVar_unconditional`):** Witnessed directly by `WPHP^{n²}_n`
without any core-bound hypothesis. -/
theorem dagRes_strictly_qp_below_rLogVar_unconditional :
    StrictQPSimulates (rLogVarSystem 1) dagResSystem :=
  dagRes_strictly_qp_below_rLogVar_of_razborovCore razborovDenseCoreConst (by decide)
    razborovCoreBound_proved

/-- **Unconditional `WPHP^{n²}_n` `R(log)` separation atlas
(`weak_pigeonhole_rLog_wphpSq_separation_unconditional`):** Unconditionally discharges
`weak_pigeonhole_rLog_conditional_wphpSq_separation`. -/
theorem weak_pigeonhole_rLog_wphpSq_separation_unconditional :
    StrictQPSimulates (rLogVarSystem 1) dagResSystem ∧
    (∀ m n r : Nat, razborovDenseCoreConst * r ^ 3 ≤ n →
      (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) :=
  weak_pigeonhole_rLog_conditional_wphpSq_separation razborovDenseCoreConst (by decide)
    razborovCoreBound_proved

/-- **Unconditional arbitrary-`m` regular & DAG resolution lower bound
(`regularRes_wphp_arbitrary_m_lb_unconditional`):** Unconditionally discharges
`regularRes_wphp_arbitrary_m_lb_of_razborov_core`. -/
theorem regularRes_wphp_arbitrary_m_lb_unconditional (m n r : Nat)
    (hr : razborovDenseCoreConst * r ^ 3 ≤ n) :
    (∀ π : RegularResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
    (∀ π : RegularResProof (wphpCNF m n), 2 ^ r ≤ π.size) ∧
    (∀ δ : DAGResProof (wphpCNF m n), 2 ^ r ≤ δ.size) :=
  regularRes_wphp_arbitrary_m_lb_of_razborov_core razborovDenseCoreConst (by decide)
    razborovCoreBound_proved m n r hr

/-- **Unconditional subexponential `RegularRes` / `DAGRes` sandwich
(`weak_pigeonhole_subexp_res_unconditional_sandwich`):** Combines the scoped Pitassi–Raz
`RegularRes` sandwich with our unconditional `razborovDenseCoreConst = 4096` `RegularRes` and
`DAGRes` lower bounds across arbitrary `m`. -/
theorem weak_pigeonhole_subexp_res_unconditional_sandwich :
    (∀ (c n₀ m n : Nat), PitassiRazRegularWPHPBound c n₀ → 4 ≤ n → n₀ ≤ n →
      2 ^ bpRadius n ≤ m →
      ∃ π : RegularResProof (wphpCNF m n),
        2 ^ (bpRadius n / c) ≤ π.size ∧ π.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∀ (m n r : Nat), razborovDenseCoreConst * r ^ 3 ≤ n →
      (∀ π : RegularResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ δ : DAGResProof (wphpCNF m n), 2 ^ r ≤ δ.size)) :=
  ⟨weak_pigeonhole_subexp_res_scoped_sandwich.1,
    weak_pigeonhole_subexp_res_scoped_sandwich.2 razborovDenseCoreConst (by decide)
      razborovCoreBound_proved⟩

/-! ## Section 2: `PM_{2n+1}` Comparison & Assumption-Free Complexity Barrier Bridges -/

/-- **Dense `WPHP` versus Complete-Graph Perfect Matching `PM_{2n+1}` Atlas
(`dense_wphp_vs_completeOddPM_dagRes_atlas`):** Unites Razborov's (2003) unconditional
arbitrary-`m` `2 ^ Ω(n ^ (1 / 3))` `DAGRes` lower bound for `WPHP` and its quasipolynomial
separation against `Res(⌈log₂ N⌉ + 2)` with Razborov's (2004) unconditional `2 ^ Ω(n)` `DAGRes`
lower bound for `PM_{2n+1}` on `K_{2n+1}` and `PPA` `Lonely` totality. -/
theorem dense_wphp_vs_completeOddPM_dagRes_atlas :
    (∀ (m n r : Nat), razborovDenseCoreConst * r ^ 3 ≤ n →
      (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) ∧
    StrictQPSimulates (rLogVarSystem 1) dagResSystem ∧
    (∀ {n : Nat}, 6400000 ≤ n → ∀ π : DAGResProof (completeOddPM n),
      2 ^ (n / expGraphResConst) ≤ 2 * π.size) ∧
    (∀ {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)),
      ∃ v : Fin (2 * n + 1), lonelyPaired x v = false) :=
  ⟨raz_razborov_wphp_dagRes_exp_lb_unconditional,
    dagRes_strictly_qp_below_rLogVar_unconditional,
    fun hn π => completeOddPM_dagRes_exp_lb hn π,
    fun x => lonely_total_via_pm x⟩

/-- **Bridge 1: Unconditional `WPHP` Lower Bounds & Razborov–Rudich / Aaronson–Wigderson Barriers
(`dense_wphp_bridge_algebrization_and_natural_proofs`):** Connects our unconditional arbitrary-`m`
`WPHP` `DAGRes` lower bound and `DAGRes ⊊_{qp} Res(log)` separation with the assumption-free
relativization, Razborov–Rudich natural proofs, and Aaronson–Wigderson algebrization barriers from
`PNP.AlgebrizationBarrier` and `PNP.NaturalProofsBarrier`. -/
theorem dense_wphp_bridge_algebrization_and_natural_proofs :
    (∀ (m n r : Nat), razborovDenseCoreConst * r ^ 3 ≤ n →
      (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) ∧
    StrictQPSimulates (rLogVarSystem 1) dagResSystem ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S)
      (IsEasy : PNP.NaturalProofsBarrier.TruthTableProperty → Prop),
      (∀ D, IsEasy D → ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
        PNP.NaturalProofsBarrier.DistinguishesPRFWithInvAdvantage F D invDenom n) →
      ∀ P, ¬ (IsEasy P ∧ PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L)) := by
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  exact ⟨raz_razborov_wphp_dagRes_exp_lb_unconditional,
    dagRes_strictly_qp_below_rLogVar_unconditional,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun F IsEasy hSec P => PNP.NaturalProofsBarrier.razborov_rudich_barrier F IsEasy hSec P,
    ⟨h3b.2.2.2.2.2, h3b.2.2.2.2.1⟩⟩

/-- **Bridge 2: Bounded-Arithmetic Witnessing Unprovability Contrast
(`dense_wphp_bridge_pich_bounded_arith_unprovability`):** Unites our unconditional arbitrary-`m`
`WPHP` `RegularRes`/`DAGRes` lower bounds and `DAGRes ⊊_{qp} Res(log)` separation with the
unconditional `V⁰` / `VTC⁰` / `VNC¹` witnessing contrast from `PNP.PichVTC0AndVNC1Unprovability`. -/
theorem dense_wphp_bridge_pich_bounded_arith_unprovability :
    (∀ (m n r : Nat), razborovDenseCoreConst * r ^ 3 ≤ n →
      (∀ π : RegularResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ δ : DAGResProof (wphpCNF m n), 2 ^ r ≤ δ.size)) ∧
    StrictQPSimulates (rLogVarSystem 1) dagResSystem ∧
    (Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    (∀ (lenTerm : NumTerm) fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
    (∀ (lenTerm : NumTerm) fBit,
      VNC1Proof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
      ∀ (L : PNP.ConstructiveKarpLipton.Word → Bool) (P_A P_k : Nat), 1 ≤ P_A →
        ∀ (B : Nat → BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (singleLen (n + (B n).gates.length + 2 +
                circuitEncLen n (B n).gates.length))) →
          InNC1 L) := by
  have hp := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨fun m n r hr =>
      ⟨(regularRes_wphp_arbitrary_m_lb_unconditional m n r hr).1,
        (regularRes_wphp_arbitrary_m_lb_unconditional m n r hr).2.2⟩,
    dagRes_strictly_qp_below_rLogVar_unconditional,
    ⟨hp.1.2.2.2.2.1, hp.1.2.2.2.2.2⟩,
    hp.2.1,
    hp.2.2.2⟩

/-! ## Section 3: Isolated `Peano`-Consistency `GrandBarrierSynthesis` Capstone -/

/-- **Capstone (`dense_wphp_grand_barrier_synthesis_capstone`):**
Unites our unconditional arbitrary-`m` `WPHP` `DAGRes` `2 ^ Ω(n ^ (1 / 3))` lower bound,
`DAGRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)` separation, and `PM_{2n+1}` `2 ^ Ω(n)` bound with the four
formal complexity barriers and evasion witnesses of `PNP.GrandBarrierSynthesis`. Note:
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this
single capstone bridge; Sections 1 and 2 require zero consistency assumptions. -/
theorem dense_wphp_grand_barrier_synthesis_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (4096 ≤ razborovDenseCoreConst ∧
      (∀ (m n r : Nat), razborovDenseCoreConst * r ^ 3 ≤ n →
        (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
        (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) ∧
      StrictQPSimulates (rLogVarSystem 1) dagResSystem ∧
      (∀ {n : Nat}, 6400000 ≤ n → ∀ π : DAGResProof (completeOddPM n),
        2 ^ (n / expGraphResConst) ≤ 2 * π.size)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : PNP.ConstructiveKarpLipton.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨dense_wphp_core_const_ge_4096.1,
      raz_razborov_wphp_dagRes_exp_lb_unconditional,
      dagRes_strictly_qp_below_rLogVar_unconditional,
      fun hn π => completeOddPM_dagRes_exp_lb hn π⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
      hfb.2.1.1, hfb.2.2.1.1, hfb.2.2.2.1⟩⟩

end PNP.DenseWeakPHPUnconditionalDAGResAtlas
