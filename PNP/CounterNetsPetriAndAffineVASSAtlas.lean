/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Almagor24CounterNetDimensionCore
import PNP.JLL77FreeChoicePetriNonLivenessCore
import PNP.BHMR21AffineIntVASSUndecidabilityTheorem
import PNP.KM69DecidabilityAndSharpnessTheorem
import PNP.Rack78EXPSPACEComplexityTheorem
import PNP.Minsky61TwoCounterUniversalCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Counter-Net Dimension, Free-Choice Petri Non-Liveness & Monogenic Affine `ℤ`-VASS

This zero-direct-Mathlib synthesis module integrates three counter-automata, Petri-net, and
affine vector-addition formalizations:

1. `PNP.Almagor24CounterNetDimensionCore` (Almagor–Avni–Sinclair-Banks–Yeshurun, FoSSaCS 2024:
   `0-CN = Reg = 0-DCN` equivalence `isRegular_iff_exists_zeroCN_language`, strict infinite
   dimension hierarchy `∀ k, k-CN ⊊ (k + 1)-CN` via `dimSepLang_not_inKCN_pred`, deterministic
   coordinate decomposition `kdcn_isDimComposite_of_two_le`, dimension-`1` primality of every
   non-regular `1`-CN `oneCN_nonregular_isDimPrime`, dimension-`2` compositeness of `dimSepLang 2`,
   and the concrete 4-state prime `2`-CN witness `primeTwoLang_isDimPrime` separating
   `2-DCN ⊊ 2-CN`, under the explicit ε-free non-resetting counter-net convention),
2. `PNP.JLL77FreeChoicePetriNonLivenessCore` (Jones–Landweber–Lien 1977 & Murata 1989:
   Commoner's siphon-trap deadlock-freedom theorem without Free-Choice
   `PetriNet.commoner_implies_deadlock_free`, Commoner's exact liveness characterization on
   Free-Choice Petri nets `PetriNet.commoner_theorem_free_choice`, exact `NP` siphon-trap
   non-liveness verifier `PetriNet.fcNonLive_verifier_iff`, the concrete 4-place non-Free-Choice
   deadlock-free non-live guard witness `nonFC_four_place_deadlock_free_non_live_witness`, and the
   linear-size constant-weight `3-SAT ≤_p FC-NonLive` strong `NP`-hardness reduction
   `jll77_3sat_to_fcNonLive_iff` / `jll77_fcNonLive_isStronglyNPHard`),
3. `PNP.BHMR21AffineIntVASSUndecidabilityTheorem` (Blondin–Haase–Mazowiecki–Raskin 2021:
   nonnegative quadratic squaring matrix `sqMatrix_pow_unit` with `k = 3` witness `sqMatrix_pow_3`,
   general quadratic-Diophantine to monogenic affine `ℤ`-VASS compiler `quadVASS_isMonogenic` /
   `quadSystem_iff_reachable`, arbitrary `Poly` compilation `dioph_to_monogenicVASS`,
   self-contained Jones–Matiyasevich `Minsky2CM` Diophantine arithmetization
   `minsky2CM_halting_dioph`, fixed-polynomial Hilbert 10 undecidability
   `hilbert10_fixed_poly_undecidable`, and monogenic affine `ℤ`-VASS reachability undecidability
   `monogenic_reachability_undecidable`),

with three live repository anchors (`PNP.KM69DecidabilityAndSharpnessTheorem`,
`PNP.Rack78EXPSPACEComplexityTheorem`, and `PNP.Minsky61TwoCounterUniversalCore`) tracing the full
decidability-to-undecidability spectrum of counter and Petri models, together with all four
Peano-free classical `P` vs. `NP` complexity barriers (`PNP.AlgebrizationBarrier`,
`PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, and choice-free
`PNP.GrandBarrierSynthesis`), culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Primary Literature

- **ε-free counter-net convention:** `CounterNet` transitions consume one alphabet symbol per step
  and never perform silent ε-moves or zero-tests, matching the standard non-resetting `k`-CN model
  of Almagor et al. (FoSSaCS 2024).
- **Non-Free-Choice Commoner boundary:** `guardNet4` confirms that without the Free-Choice
  structural restriction, Commoner's siphon-trap property still implies deadlock-freedom
  (`commoner_implies_deadlock_free`) yet fails to guarantee full liveness.
- **Primary peer-reviewed literature (verified DOIs):**
  - S. Almagor, G. Avni, H. Sinclair-Banks, and A. Yeshurun, *LNCS* FoSSaCS 2024, pp. 229–249
    (2024), `doi:10.1007/978-3-031-57231-9_11`.
  - N. D. Jones, L. H. Landweber, and Y. E. Lien, *Theoretical Computer Science* **4**(3):277–299
    (1977), `doi:10.1016/0304-3975(77)90014-7`.
  - T. Murata, *Proceedings of the IEEE* **77**(4):541–580 (1989), `doi:10.1109/5.24143`.
  - M. Blondin, C. Haase, F. Mazowiecki, and M. Raskin, *Logical Methods in Computer Science*
    **17**(3:1) (2021), `doi:10.46298/lmcs-17(3:1)2021`.
-/

set_option autoImplicit false

namespace PNP.CounterNetsPetriAndAffineVASSAtlas

open PNP.Almagor24CounterNetDimensionCore
open PNP.JLL77FreeChoicePetriNonLivenessCore
open PNP.GJ78StrongNP
open PNP.BHMR21AffineIntVASSUndecidability
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Counter-Net Dimension Hierarchy & Primality Atlas (Peano-Free) -/

/-- **Counter-Net Dimension Hierarchy & Primality Atlas (Peano-Free):**
packages the Almagor–Avni–Sinclair-Banks–Yeshurun (FoSSaCS 2024) formalization:
1. `0-CN = Reg` (`isRegular_iff_exists_zeroCN_language`);
2. strict infinite dimension hierarchy `∀ k, k-CN ⊊ (k + 1)-CN` (`dimSepLang_not_inKCN_pred`);
3. deterministic coordinate compositeness `∀ k ≥ 2, k-DCN ⊆ Composite(k)`;
4. dimension-`1` primality of every non-regular `1`-CN language;
5. dimension-`2` compositeness of `dimSepLang 2` vs. dimension-`2` primality of the concrete
   4-state witness `primeTwoLang`, separating `2-DCN ⊊ 2-CN`. -/
theorem almagor24_counter_net_dimension_atlas :
    (∀ (α : Type) [Finite α] (L : Language α),
      L.IsRegular ↔ ∃ (Q : Type) (_ : Finite Q) (A : CounterNet α Q 0), A.language = L) ∧
    (∀ k : ℕ, ∃ L : Language (DimSepAlpha (k + 1)), InKDCN (k + 1) L ∧ ¬ InKCN k L) ∧
    (∀ {α : Type} [Finite α] {k : ℕ}, 2 ≤ k → ∀ L : Language α,
      InKDCN k L → IsDimComposite k L) ∧
    (∀ {α : Type} [Finite α] (L : Language α),
      InKCN 1 L → ¬ L.IsRegular → IsDimPrime 1 L) ∧
    IsDimComposite 2 (dimSepLang 2) ∧
    IsDimPrime 2 primeTwoLang ∧
    (InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang) :=
  almagor24_counter_net_dimension_core_main

/-! ## Section 2: Free-Choice Petri Net Non-Liveness & Murata Guard Atlas (Peano-Free) -/

/-- **Free-Choice Petri Net Non-Liveness & Murata Guard Atlas (Peano-Free):**
packages Jones–Landweber–Lien (1977) and Murata (1989):
1. Commoner's siphon-trap condition implies deadlock-freedom without Free-Choice;
2. Commoner's exact liveness equivalence on Free-Choice Petri nets;
3. exact `NP` siphon-trap non-liveness certificate verifier (`verifyNonLiveSiphon`);
4. concrete 4-place non-Free-Choice guard witness (`guardNet4`): satisfies Commoner and is
   deadlock-free yet non-live;
5. linear-size constant-weight `3-SAT ≤_p FC-NonLive` strong `NP`-hardness reduction. -/
theorem jll77_murata89_petri_nonliveness_atlas :
    (∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T] [Nonempty T]
        (N : PetriNet P T) (M₀ : Marking P),
      N.SatisfiesCommonerEffective M₀ → N.IsDeadlockFree M₀) ∧
    (∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
        (N : PetriNet P T) (M₀ : Marking P),
      N.IsFreeChoice → (N.IsLive M₀ ↔ N.SatisfiesCommonerEffective M₀)) ∧
    (∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
        (N : PetriNet P T) (M₀ : Marking P),
      N.IsFreeChoice → (¬ N.IsLive M₀ ↔ ∃ S : Finset P, N.verifyNonLiveSiphon M₀ S = true)) ∧
    (¬ guardNet4.IsFreeChoice ∧ guardNet4.SatisfiesCommoner guardM0 ∧
      guardNet4.IsDeadlockFree guardM0 ∧ ¬ guardNet4.IsLive guardM0) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ FCNonLiveYes (reduce3SATToFCNonLive φ)) ∧
      fcNonLiveProblem.bitLen (reduce3SATToFCNonLive φ) ≤ 7 * threeSATProblem.bitLen φ ∧
      fcNonLiveProblem.maxVal (reduce3SATToFCNonLive φ) ≤ 2) ∧
    (∀ (M : PNP.GJ78StrongNP.CompModel)
        (tb : PNP.GJ78StrongNP.Poly),
      M.Computes reduce3SATToFCNonLive (fun φ => tb.eval (threeSATProblem.bitLen φ)) →
      IsStronglyNPHard M threeSATProblem fcNonLiveProblem ∧
        IsNPHard M threeSATProblem fcNonLiveProblem) :=
  ⟨jll77_murata89_free_choice_nonliveness_main.1,
   jll77_murata89_free_choice_nonliveness_main.2.1,
   jll77_murata89_free_choice_nonliveness_main.2.2.1,
   jll77_murata89_free_choice_nonliveness_main.2.2.2.1,
   jll77_murata89_free_choice_nonliveness_main.2.2.2.2,
   fun M tb h => jll77_fcNonLive_isStronglyNPHard M tb h⟩

/-! ## Section 3: Monogenic Affine `ℤ`-VASS Undecidability Atlas (Peano-Free) -/

/-- **Monogenic Affine `ℤ`-VASS Undecidability Atlas (Peano-Free):**
packages Blondin–Haase–Mazowiecki–Raskin (LMCS 2021):
1. nonnegative squaring generator `sqMatrix` with exact `k`-step action `[k², k, 1]^T` and
   concrete `k = 3` witness `[9, 3, 1]^T`;
2. exact `QuadDiophSystem →` monogenic affine `ℤ`-VASS compilation (`quadVASS_isMonogenic`,
   `quadSystem_iff_reachable`);
3. Jones–Matiyasevich Diophantine arithmetization of every `2`-counter Minsky machine;
4. fixed-polynomial Hilbert 10 undecidability;
5. undecidability of reachability for a fixed positive-dimension monogenic affine `ℤ`-VASS. -/
theorem bhmr21_monogenic_affine_vass_atlas :
    ((∀ i j, 0 ≤ sqMatrix i j) ∧
      (∀ k : ℕ, (sqMatrix ^ k).mulVec ![0, 0, 1] = ![(k : ℤ) ^ 2, (k : ℤ), 1]) ∧
      (sqMatrix ^ 3).mulVec ![0, 0, 1] = ![9, 3, 1]) ∧
    (∀ (r s : ℕ) (Q : QuadDiophSystem r s),
      IsMonogenic (quadVASS Q) ∧
      ∀ n : ℕ, Q.Solves n ↔ Reachable (quadVASS Q) (quadInitCfg Q n) (quadTargetCfg Q)) ∧
    (∀ M : PNP.Minsky61.Minsky2CM,
      Dioph {v : Fin 1 → ℕ | PNP.Minsky61.MinskyHaltsFrom M (PNP.Minsky61.mkCfg2 0 (v 0) 0)}) ∧
    (∃ (m : ℕ) (p : _root_.Poly (Fin 1 ⊕ Fin m)),
      ¬ ComputablePred (fun n : ℕ => ∃ t : Fin m → ℕ, p (Sum.elim (fun _ => n) t) = 0)) ∧
    (∃ (d q : ℕ) (T : Finset (Transition d q)),
      0 < d ∧ IsMonogenic T ∧
      ¬ ComputablePred (fun c : Configuration d q × Configuration d q =>
        Reachable T c.1 c.2)) :=
  bhmr21_monogenic_affine_vass_undecidability_main

/-! ## Section 4: Live Counter & Petri Decidability-to-Undecidability Spectrum Bridge -/

/-- **Live Counter & Petri Decidability-to-Undecidability Spectrum Bridge (Peano-Free):**
links our three new modules directly with three live repository anchors to exhibit the complete
computability and complexity spectrum across counter/Petri formalisms:
1. **`KM '69` (Decidable via Coverability Tree):** exact coverability, place/global boundedness,
   and termination deciders plus sharpness witnesses (`evenCounter1D` separating coverability from
   exact reachability, `pumpVAS2D`, `tokenRing2D`, `drainingNet2D`);
2. **`Rackoff '78` (`EXPSPACE` Coverability & Boundedness):** doubly-exponential short-path
   Savitch deciders with explicit bit-space bounds and the `2^k - 1` exponential shortest-path
   binary-counter separation;
3. **`JLL '77` / `Murata '89` (`NP`-Complete Free-Choice Non-Liveness):** exact siphon-trap
   `NP` verifier and linear `3-SAT` reduction (`maxVal ≤ 2`) plus 4-place non-FC guard;
4. **`Almagor '24` (Strict `k`-CN Dimension & Primality Hierarchy):** `0-CN = Reg ⊊ 1-CN ⊊ 2-CN`
   and `2-DCN ⊊ 2-CN` via prime `2`-CN `primeTwoLang`;
5. **`Minsky '61` & `BHMR '21` (Undecidable Zero-Tests vs. Monogenic Affine Updates):**
   `TwoCounterHalting ∈ RE \ co-RE` (`¬ ComputablePred`) lifted via Jones–Matiyasevich
   arithmetization and quadratic squaring to fixed-dimension monogenic affine `ℤ`-VASS
   reachability undecidability. -/
theorem live_vas_petri_minsky_spectrum_bridge :
    -- (1) Karp–Miller '69 decidable coverability/boundedness/termination & sharpness witnesses
    ((∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ),
        PNP.KM69DecidabilityAndSharpnessTheorem.decideCoverable W v₀ t = true ↔
          PNP.KM69OmegaMarkingAndVASCore.Covers W v₀ t) ∧
     (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
        PNP.KM69DecidabilityAndSharpnessTheorem.decideBounded W v₀ = true ↔
          PNP.KM69OmegaMarkingAndVASCore.IsBounded W v₀) ∧
     (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
        PNP.KM69DecidabilityAndSharpnessTheorem.decideTerminates W v₀ = true ↔
          PNP.KM69DecidabilityAndSharpnessTheorem.Terminates W v₀) ∧
     (PNP.KM69OmegaMarkingAndVASCore.Covers
          PNP.KM69DecidabilityAndSharpnessTheorem.evenCounter1D.W
          PNP.KM69DecidabilityAndSharpnessTheorem.evenCounter1D.v₀ ![1] ∧
      ¬ PNP.KM69OmegaMarkingAndVASCore.Reachable
          PNP.KM69DecidabilityAndSharpnessTheorem.evenCounter1D.W
          PNP.KM69DecidabilityAndSharpnessTheorem.evenCounter1D.v₀ ![1])) ∧
    -- (2) Rackoff '78 `EXPSPACE` Savitch deciders & `2^k - 1` binary-counter separation
    ((∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (PNP.Rack78VectorAddSysCore.IntVec k))
        (v₀ t : PNP.Rack78VectorAddSysCore.NatVec k),
        PNP.Rack78EXPSPACEComplexityTheorem.vasCoverSavitch Wlist v₀ t = true ↔
          PNP.Rack78VectorAddSysCore.Covers Wlist.toFinset v₀ t) ∧
     (∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (PNP.Rack78VectorAddSysCore.IntVec k))
        (v₀ : PNP.Rack78VectorAddSysCore.NatVec k),
        PNP.Rack78EXPSPACEComplexityTheorem.vasBoundedSavitch Wlist v₀ = true ↔
          PNP.Rack78VectorAddSysCore.IsBounded Wlist.toFinset v₀) ∧
     (∀ k : ℕ,
        PNP.Rack78VectorAddSysCore.IsBounded
          (PNP.Rack78EXPSPACEComplexityTheorem.binaryCounterW k)
          (PNP.Rack78EXPSPACEComplexityTheorem.binaryCounterInit k) ∧
        PNP.Rack78VectorAddSysCore.Covers
          (PNP.Rack78EXPSPACEComplexityTheorem.binaryCounterW k)
          (PNP.Rack78EXPSPACEComplexityTheorem.binaryCounterInit k)
          (PNP.Rack78EXPSPACEComplexityTheorem.binaryCounterTarget k))) ∧
    -- (3) Minsky '61 `2`-counter universality & halting undecidability
    ((∃ U : PNP.Minsky61.Minsky2CM, ∀ c : Nat.Partrec.Code,
        PNP.Minsky61.MinskyHaltsFrom U (PNP.Minsky61.mkCfg2 0 (2 ^ Encodable.encode c) 0) ↔
          (c.eval 0).Dom) ∧
     (REPred PNP.Minsky61.TwoCounterHalting ∧
      ¬ REPred PNP.Minsky61.TwoCounterHaltingᶜ ∧
      ¬ ComputablePred PNP.Minsky61.TwoCounterHalting)) ∧
    -- (4) Headline coupling with Almagor '24, JLL '77/Murata '89, and BHMR '21
    ((InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang) ∧
     (¬ guardNet4.IsFreeChoice ∧ guardNet4.IsDeadlockFree guardM0 ∧ ¬ guardNet4.IsLive guardM0) ∧
     (∃ (d q : ℕ) (T : Finset (Transition d q)),
        0 < d ∧ IsMonogenic T ∧
        ¬ ComputablePred (fun c : Configuration d q × Configuration d q =>
          Reachable T c.1 c.2))) := by
  have hkm := PNP.KM69DecidabilityAndSharpnessTheorem.km69_tree_non_elementary_vs_exact_reachability
  have hrack := PNP.Rack78EXPSPACEComplexityTheorem.rack78_self_covering_pump_separation
  exact
    ⟨⟨PNP.KM69DecidabilityAndSharpnessTheorem.decideCoverable_eq_true_iff,
      PNP.KM69DecidabilityAndSharpnessTheorem.decideBounded_eq_true_iff,
      PNP.KM69DecidabilityAndSharpnessTheorem.decideTerminates_eq_true_iff,
      ⟨hkm.2.1.2.1, hkm.2.1.2.2⟩⟩,
     ⟨fun hk Wlist v₀ t => (PNP.Rack78EXPSPACEComplexityTheorem.rack78_coverability_in_expspace hk Wlist v₀ t).1,
      fun hk Wlist v₀ => (PNP.Rack78EXPSPACEComplexityTheorem.rack78_boundedness_in_expspace hk Wlist v₀).1,
      fun k => ⟨(hrack.1 k).2.1, (hrack.1 k).2.2.1⟩⟩,
     ⟨PNP.Minsky61.exists_universal_two_counter, PNP.Minsky61.twoCounterHalting_undecidable⟩,
     ⟨twoDCN_ssubset_twoCN,
      ⟨guardNet4_not_freeChoice, guardNet4_deadlockFree, guardNet4_t4_fires_then_dies.2⟩,
      monogenic_reachability_undecidable⟩⟩

/-! ## Section 5: Peano-Free Four Classical `P` vs. `NP` Barriers Fence -/

/-- **Peano-Free Classical Complexity Barrier Fence (`four_classical_barriers_peano_free_fence`):**
fences the counter-net, Free-Choice Petri-net, and monogenic affine `ℤ`-VASS atlas against all
four live classical `P` vs. `NP` barriers **without** assuming `[FFL.Entailment.Consistent Peano]`:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativization & algebrization);
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (Razborov–Rudich natural proofs);
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`
   (bounded-arithmetic `VTC⁰` KPT unprovability);
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`
   (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing hierarchy);
5. `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (choice-free
   constructive separations). -/
theorem four_classical_barriers_peano_free_fence :
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
     (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ (P : PNP.NaturalProofsBarrier.TruthTableProperty),
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : List Bool → Bool) (fBit : SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
          ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
            (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
            (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
            (∀ n, 1 ≤ s n) →
            (∀ n (x : List Bool),
              satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
            TC0RefutationResistant f s →
            IsEmpty (SecondOrderKPTProof .vtc0
              [(cVar, circuitEncLenTerm nTerm sTerm)]
              [circuitWellFormedForm cVar nTerm sTerm
                (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
              [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ))) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv := v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hu := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨h3.1.1, h3.1.2.1⟩,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes =>
      vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
        hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
    ⟨hv.1.1, hv.1.2.1⟩,
    ⟨hu.1, hu.2.1⟩⟩

/-! ## Section 6: Master Peano-Free Atlas & Strictly Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Counter-Net, Petri-Net & Monogenic Affine `ℤ`-VASS Master Atlas
(`counter_nets_petri_and_affine_vass_peano_free_atlas`):**
combines the Almagor '24 counter-net dimension hierarchy & primality, the JLL '77 / Murata '89
Free-Choice Petri-net non-liveness & 4-place non-FC guard witness, the BHMR '21 monogenic affine
`ℤ`-VASS undecidability theorem, the live `KM '69` / `Rackoff '78` / `Minsky '61` spectrum bridge,
and the Peano-free four-barrier fence without assuming arithmetic consistency. -/
theorem counter_nets_petri_and_affine_vass_peano_free_atlas :
    -- (1) Almagor '24 counter-net dimension hierarchy & prime `2`-CN separation
    ((∀ (α : Type) [Finite α] (L : Language α),
        L.IsRegular ↔ ∃ (Q : Type) (_ : Finite Q) (A : CounterNet α Q 0), A.language = L) ∧
     (∀ k : ℕ, ∃ L : Language (DimSepAlpha (k + 1)), InKDCN (k + 1) L ∧ ¬ InKCN k L) ∧
     IsDimPrime 2 primeTwoLang ∧ (InKCN 2 primeTwoLang ∧ ¬ InKDCN 2 primeTwoLang)) ∧
    -- (2) JLL '77 / Murata '89 Free-Choice Petri non-liveness & 4-place guard witness
    ((∀ {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
          (N : PetriNet P T) (M₀ : Marking P),
        N.IsFreeChoice → (¬ N.IsLive M₀ ↔ ∃ S : Finset P, N.verifyNonLiveSiphon M₀ S = true)) ∧
     (¬ guardNet4.IsFreeChoice ∧ guardNet4.SatisfiesCommoner guardM0 ∧
       guardNet4.IsDeadlockFree guardM0 ∧ ¬ guardNet4.IsLive guardM0) ∧
     (∀ φ : Formula3SAT,
        (Satisfiable3SAT φ ↔ FCNonLiveYes (reduce3SATToFCNonLive φ)) ∧
        fcNonLiveProblem.bitLen (reduce3SATToFCNonLive φ) ≤ 7 * threeSATProblem.bitLen φ ∧
        fcNonLiveProblem.maxVal (reduce3SATToFCNonLive φ) ≤ 2)) ∧
    -- (3) BHMR '21 monogenic affine `ℤ`-VASS undecidability & fixed-polynomial Hilbert 10
    ((∃ (m : ℕ) (p : _root_.Poly (Fin 1 ⊕ Fin m)),
        ¬ ComputablePred (fun n : ℕ => ∃ t : Fin m → ℕ, p (Sum.elim (fun _ => n) t) = 0)) ∧
     (∃ (d q : ℕ) (T : Finset (Transition d q)),
        0 < d ∧ IsMonogenic T ∧
        ¬ ComputablePred (fun c : Configuration d q × Configuration d q =>
          Reachable T c.1 c.2))) ∧
    -- (4) Live `KM '69` / `Rackoff '78` / `Minsky '61` spectrum & four-barrier fence
    ((∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ),
        PNP.KM69DecidabilityAndSharpnessTheorem.decideCoverable W v₀ t = true ↔
          PNP.KM69OmegaMarkingAndVASCore.Covers W v₀ t) ∧
     (∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (PNP.Rack78VectorAddSysCore.IntVec k))
        (v₀ t : PNP.Rack78VectorAddSysCore.NatVec k),
        PNP.Rack78EXPSPACEComplexityTheorem.vasCoverSavitch Wlist v₀ t = true ↔
          PNP.Rack78VectorAddSysCore.Covers Wlist.toFinset v₀ t) ∧
     ¬ ComputablePred PNP.Minsky61.TwoCounterHalting ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨almagor24_counter_net_dimension_atlas.1,
    almagor24_counter_net_dimension_atlas.2.1,
    almagor24_counter_net_dimension_atlas.2.2.2.2.2.1,
    almagor24_counter_net_dimension_atlas.2.2.2.2.2.2⟩,
   ⟨jll77_murata89_petri_nonliveness_atlas.2.2.1,
    jll77_murata89_petri_nonliveness_atlas.2.2.2.1,
    jll77_murata89_petri_nonliveness_atlas.2.2.2.2.1⟩,
   ⟨bhmr21_monogenic_affine_vass_atlas.2.2.2.1,
    bhmr21_monogenic_affine_vass_atlas.2.2.2.2⟩,
   ⟨live_vas_petri_minsky_spectrum_bridge.1.1,
    live_vas_petri_minsky_spectrum_bridge.2.1.1,
    live_vas_petri_minsky_spectrum_bridge.2.2.1.2.2.2,
    four_classical_barriers_peano_free_fence.2.2.2.2.2⟩⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs the Peano-free counter-net,
Free-Choice Petri-net, and monogenic affine `ℤ`-VASS atlas with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping unrelativized
`P` versus `NP` completely open and neutral. -/
theorem counter_nets_petri_and_affine_vass_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (IsDimPrime 2 primeTwoLang ∧
     (¬ guardNet4.IsFreeChoice ∧ guardNet4.IsDeadlockFree guardM0 ∧ ¬ guardNet4.IsLive guardM0) ∧
     (∃ (d q : ℕ) (T : Finset (Transition d q)),
        0 < d ∧ IsMonogenic T ∧
        ¬ ComputablePred (fun c : Configuration d q × Configuration d q =>
          Reachable T c.1 c.2))) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     ¬ PNP.OracleCounterexample.RelativizedQ1) :=
  ⟨⟨counter_nets_petri_and_affine_vass_peano_free_atlas.1.2.2.1,
    ⟨guardNet4_not_freeChoice, guardNet4_deadlockFree, guardNet4_t4_fires_then_dies.2⟩,
    counter_nets_petri_and_affine_vass_peano_free_atlas.2.2.1.2⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1⟩⟩

end PNP.CounterNetsPetriAndAffineVASSAtlas
