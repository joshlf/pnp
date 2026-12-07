/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGHK16ExplicitDisperserAndSharpnessTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.ExplicitDisperserLinearBounds
import PNP.Zwick91FourNCircuitLowerBoundTheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Better-Than-`3n` Full-`B_2` Circuit Lower Bounds (FGHK 2016) — Unified Atlas & Bridges

Fourth and final module of the four-module formalization of Magnus Gausdal Find, Alexander
Golovnev, Edward A. Hirsch, and Alexander S. Kulikov, *"A Better-Than-`3n` Lower Bound for the
Circuit Complexity of an Explicit Function"*, *Proceedings of the 57th Annual IEEE Symposium on
Foundations of Computer Science (FOCS 2016)*, pp. 89–98, `doi:10.1109/focs.2016.19`.

## Scope and Honest Attribution

This atlas consolidates the four-module FGHK (2016) development and links it to five existing
modules in the repository, keeping the exact epistemic status of every component explicit:

1. **Unconditional Full-`B_2` `3n - 4d` Lower Bound (Zero Cycle-Compression Assumptions):**
   - `demenkov_kulikov_unconditional_3n_lower_bound`: every full-binary-basis `B_2` circuit
     computing a `d`-dimensional affine disperser on `n` bits has size at least `3 * n - 4 * d`,
     eliminating the earlier `PureXorCycleCompressionSpec` hypothesis via `GF(2)` linear-layer
     row-dependence compression (`gf2_row_dep_of_more_rows` and `LPCircuit`).
   - `demenkov_kulikov_unconditional_quadDisperser_3n_lower_bound`: every `(n, d)` quadratic-
     substitution disperser inherits the unconditional `3 * n - 4 * d` bound.
2. **FGHK (2016) Better-Than-`3n` Amortized Potential Framework & Concrete 4-Gate Kill:**
   - Unconditional structural inequalities `LPCircuit.two_mul_troubledCount_le_activeInputs`
     (`2 * C.troubledCount ≤ C.activeInputs`), `fghkPotential86_le`
     (`fghkPotential86 C ≤ 86 * C.size + 87 * C.varCount`), and `fghkWeightedPotential20_le`.
   - Verified concrete 4-gate quadratic-substitution kill `troubledXorQuadKill_size_drop_4`
     (`QuadStep.andPair` collapses `troubledXorGadgetLP` from `5` gates to `1`, breaking the
     pure-affine `3`-gate bottleneck).
   - Step-invariant-factored master theorems `fghk20_better_than_3n_lower_bound`
     (`61 * n - 100 * d ≤ 20 * C.size`, slope `3 + 1/20`) and
     `fghk16_exact_86_potential_lower_bound` (`259 * n - 346 * d ≤ 86 * C.size`, exact FGHK
     slope `3 + 1/86`), isolating the case-analysis step obligations cleanly in
     `FGHKWeighted20StepInvariant` and `FGHK86StepInvariant`.
3. **Explicit `InP` Dispersers (`d = n/2 + 1`), Sharpness, and Existential `d = O(log n)`:**
   - Explicit polynomial-time languages `ipPairs` and `quadShift` (`SATCertificate.InP`, realized
     by finite-state DFAs) carry unconditional full-`B_2` lower bounds `2 * k - 4 ≤ C.size`,
     tightly matched by `ipPairsB2Circuit k` of exact size `2 * k - 1`, refuting any
     tightening of `3 * n - 4 * d` to `3 * (n - d)` (`ipPairs_sharpness_refutes_3n_minus_3d`).
   - Unconditional finite-counting existence `exists_affineDisperser_counting` and
     `exists_b2_lower_bound_3n_sub_4d` establish Boolean functions requiring `≥ 3 * n - 4 * d`
     `B_2` gates whenever `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d` (i.e., `d = O(log n)`).
4. **Five Cross-Module Bridges:**
   - `PNP.NearMaxCircuitAndLinearBounds`: `2n - 3` Schnorr baseline, local gate-elimination
     potential barrier (`gate_elimination_potential_barrier`), and exponential Shannon gap
     (`exp_gap_over_linear_barrier`).
   - `PNP.ExplicitDisperserLinearBounds`: explicit `InP` affine dispersers `ipPairs` and
     `quadShift` with DFA realizations and unconditional `2k - 4` vs. `2k - 1` pinching.
   - `PNP.Zwick91FourNCircuitLowerBoundTheorem`: unate basis `U_2` (`4n - 9` for `MOD_3^r`,
     exact `3n - 3` for `PARITY_n`) versus full dyadic basis `B_2` (`n - 1` for `PARITY_n`,
     `2n - 3` for `MOD_3^r`, `3n - 4d` for affine dispersers, `(3 + 1/86)n` FGHK potential).
   - `PNP.FiniteAutomata`: finite-slice DFA regularity (`slice_support_regular`,
     `list_language_regular`, `diagonal_language_regular`) contrasted against `3n - 4d`
     non-uniform `B_2` circuit size.
   - `PNP.GrandBarrierSynthesis`: unconditional seven-way `¬InP satWord` equivalence and
     four-barrier escape-route panorama (under `Entailment.Consistent Peano`).
-/

namespace PNP.BetterThan3nCircuitLBFGHK16Atlas

open PNP.NearMaxCircuitAndLinearBounds
open PNP.ExplicitDisperserLinearBounds
  (ipPairs ipPairsDFA ipPairs_inP ipPairs_eq_dfa ipPairs_isAffineDisperser
   quadShift quadShiftDFA quadShift_inP quadShift_eq_dfa quadShift_isAffineDisperser)
open PNP.FGHK16
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge to `NearMaxCircuitAndLinearBounds` (`2n - 3` & Linear Barrier) -/

/-- **Bridge 1 (`NearMaxCircuitAndLinearBounds`):**
Connects the FGHK/Demenkov–Kulikov full-`B_2` framework to Schnorr's `2n - 3` `B_2` lower bound
for `mod3Eq`, the local single-variable gate-elimination potential ceiling
`gate_elimination_potential_barrier`, and the constructive exponential Shannon separation
`exp_gap_over_linear_barrier` (showing that even a linear slope of `4n + b₀` is strictly beaten
by `2^n / (8n)` for all sufficiently large `n`). -/
theorem fghk16_bridge_near_max_and_linear_barrier :
    (∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C mod3Eq n →
      2 * n - 3 ≤ C.size) ∧
    (∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
      ComputesB2Slice C f n → IsAffineDisperser n f d → 3 * n - 4 * d ≤ C.size) ∧
    (∀ n d : Nat, 4 * d + 3 < n → 2 * n - 3 < 3 * n - 4 * d) ∧
    (∀ {S : Type} (P : LocalElimPotential S) (s₀ : S) {L : Nat},
      L ≤ P.circuitSize s₀ →
      P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
      P.potential s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
      L ≤ P.kStep * P.vars s₀ + P.b₀) ∧
    (∀ b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧
      ∀ n : Nat, N₀ ≤ n → 4 * n + b₀ < 2 ^ n / (8 * n)) :=
  ⟨fun n C hwf hcomp => b2_gate_elim_two_n_bound n C hwf hcomp,
   fun {_ _ _ _} hcomp hdisp => demenkov_kulikov_unconditional_3n_lower_bound hcomp hdisp,
   fun n d h => (fghk16_quantitative_separations n d).1 h,
   fun {_} P s₀ {_} hL => gate_elimination_potential_barrier P s₀ hL,
   fun b₀ => exp_gap_over_linear_barrier 4 b₀⟩

/-! ## Section 2: Bridge to `ExplicitDisperserLinearBounds` (`ipPairs` & `quadShift`) -/

/-- **Bridge 2 (`ExplicitDisperserLinearBounds`):**
Pairs the explicit `SATCertificate.InP` affine dispersers `ipPairs` and `quadShift` (and their
DFA realizations `ipPairsDFA`, `quadShiftDFA`) with their unconditional full-`B_2` lower bounds
`2 * k - 4 ≤ C.size`, the exact `2 * k - 1` `B_2` upper bound `ipPairsB2Circuit k`, and the
sharpness witness refuting `3 * (n - d)`. -/
theorem fghk16_bridge_explicit_dispersers :
    SATCertificate.InP ipPairs ∧
    ipPairs = ipPairsDFA.eval ∧
    SATCertificate.InP quadShift ∧
    quadShift = quadShiftDFA.eval ∧
    (∀ k : Nat, IsAffineDisperser (2 * k) ipPairs (k + 1)) ∧
    (∀ k : Nat, IsAffineDisperser (2 * k) quadShift (k + 1)) ∧
    (∀ {C : B2Circuit} {k : Nat}, ComputesB2Slice C ipPairs (2 * k) → 2 * k - 4 ≤ C.size) ∧
    (∀ {C : B2Circuit} {k : Nat}, ComputesB2Slice C quadShift (2 * k) → 2 * k - 4 ≤ C.size) ∧
    (∀ k : Nat,
      ComputesB2Slice (ipPairsB2Circuit k) ipPairs (2 * k) ∧
      (ipPairsB2Circuit k).size = if k = 0 then 0 else 2 * k - 1) ∧
    ((ipPairsB2Circuit 5).size = 9 ∧
      3 * (2 * 5) - 4 * (5 + 1) ≤ (ipPairsB2Circuit 5).size ∧
      (ipPairsB2Circuit 5).size < 3 * (2 * 5 - (5 + 1))) :=
  ⟨ipPairs_inP,
   ipPairs_eq_dfa,
   quadShift_inP,
   quadShift_eq_dfa,
   ipPairs_isAffineDisperser,
   quadShift_isAffineDisperser,
   fun {_ _} hcomp => ipPairs_unconditional_b2_lower_bound hcomp,
   fun {_ _} hcomp => quadShift_unconditional_b2_lower_bound hcomp,
   fun k => ⟨ipPairsB2Circuit_computes k, ipPairsB2Circuit_size k⟩,
   ipPairs_sharpness_refutes_3n_minus_3d⟩

/-! ## Section 3: Bridge to `Zwick91FourNCircuitLowerBoundTheorem` (`U_2` vs. `B_2`) -/

/-- **Bridge 3 (`Zwick91FourNCircuitLowerBoundTheorem`):**
Contrasts circuit complexity over the unate basis `U_2 = B_2 \ {⊕, ≡}` (`4n - 9` for `MOD_3^r`,
exact `3n - 3` for `PARITY_n`, and `≤ 6n` upper bound for `MOD_3^r`) against the full dyadic
basis `B_2` (`n - 1` for `PARITY_n`, `2n - 3` to `4n` for `MOD_3^r`, unconditional `3n - 4d` for
affine dispersers, and the FGHK `(3 + 1/86)n` potential master theorem). -/
theorem fghk16_bridge_zwick91_basis_contrast (n r : Nat) (hr : r < 3) :
    -- Unate basis `U_2` (`4n - 9` for `MOD_3^r`, exact `3n - 3` for `PARITY_n`):
    (∀ C : PNP.Zwick91.U2Circuit n, C.Computes (PNP.Zwick91.mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
    ((PNP.Zwick91.parityU2Circuit n).size = 3 * n - 3 ∧
      (PNP.Zwick91.parityU2Circuit n).Computes parity) ∧
    -- Full basis `B_2` (`n - 1` for `PARITY_n`, `2n - 3` to `4n` for `MOD_3^r`):
    ((PNP.Zwick91.parityB2Circuit n).WellFormed ∧
      (PNP.Zwick91.parityB2Circuit n).size = n - 1 ∧
      ∀ z : Word, z.length = n → (PNP.Zwick91.parityB2Circuit n).eval z = parity z) ∧
    (∀ C : B2Circuit, C.WellFormed → C.varCount = n →
      (∀ z : Word, z.length = n → C.eval z = PNP.Zwick91.mod3Fn r z) → 2 * n - 3 ≤ C.size) ∧
    ((PNP.Zwick91.mod3B2Circuit n r).WellFormed ∧
      (PNP.Zwick91.mod3B2Circuit n r).size ≤ 4 * n ∧
      ∀ z : Word, z.length = n →
        (PNP.Zwick91.mod3B2Circuit n r).eval z = PNP.Zwick91.mod3Fn r z) ∧
    -- Full-`B_2` affine-disperser `3n - 4d` and FGHK `(3 + 1/86)n` potential master theorem:
    (∀ {C : B2Circuit} {f : Word → Bool} {d : Nat},
      ComputesB2Slice C f n → IsAffineDisperser n f d → 3 * n - 4 * d ≤ C.size) ∧
    (FGHK86StepInvariant →
      ∀ {C : B2Circuit} {f : Word → Bool} {d : Nat},
        ComputesB2Slice C f n → IsQuadSubstDisperser n f d →
        259 * n - 346 * d ≤ 86 * C.size) := by
  have hz := PNP.Zwick91.zwick91_basis_comparison_package n r hr
  exact ⟨hz.1, hz.2.2.2.2.1, hz.2.2.2.2.2, hz.2.1, hz.2.2.2.1,
    fun {_ _ _} hcomp hdisp => demenkov_kulikov_unconditional_3n_lower_bound hcomp hdisp,
    fun hstep {_ _ _} hcomp hdisp => fghk16_exact_86_potential_lower_bound hstep hcomp hdisp⟩

/-! ## Section 4: Bridge to `FiniteAutomata` (Finite-Slice Regularity vs. `3n - 4d` `B_2` Size) -/

/-- Exact finite support list of a Boolean function `f : Word → Bool` on `n`-bit inputs. -/
def sliceSupportWords (n : Nat) (f : Word → Bool) : List Word :=
  (allWords n).filter f

/-- Membership characterization for `sliceSupportWords n f`: `w` belongs to the support list iff
`w.length = n` and `f w = true`. -/
theorem mem_sliceSupportWords {n : Nat} {f : Word → Bool} {w : Word} :
    w ∈ sliceSupportWords n f ↔ w.length = n ∧ f w = true := by
  dsimp only [sliceSupportWords]
  rw [List.mem_filter]
  exact ⟨fun ⟨hm, hf⟩ => ⟨mem_allWords_length hm, hf⟩,
    fun ⟨hl, hf⟩ => ⟨mem_allWords_of_length hl, hf⟩⟩

/-- Every fixed-length slice `{w | w.length = n ∧ f w = true}` of any Boolean function `f` is a
regular language recognized by the compiled DFA `PNP.FiniteAutomata.compile`. -/
theorem slice_support_regular (n : Nat) (f : Word → Bool) :
    Language.IsRegular ({w : Word | w.length = n ∧ f w = true} : Language Bool) := by
  have hreg := PNP.FiniteAutomata.list_language_regular (sliceSupportWords n f)
  have heq : ({w : Word | w ∈ sliceSupportWords n f} : Language Bool) =
      {w : Word | w.length = n ∧ f w = true} := by
    ext w
    exact mem_sliceSupportWords
  rwa [heq] at hreg

/-- **Bridge 4 (`FiniteAutomata`):**
Contrasts finite-automaton regularity against non-uniform full-`B_2` circuit complexity:
for every `n, d` with `d ≤ n` and `n * (d + 1) + 1 < 2 ^ d` (i.e., `d = O(log n)`), there exists
a Boolean function `f` whose `n`-bit slice is regular via `PNP.FiniteAutomata.compile` (with
executable decider `decideWord_iff`), yet EVERY full-basis `B_2` circuit computing `f` on `n`
bits requires at least `3 * n - 4 * d` gates; alongside the general finite-diagonal DFA
regularity theorem `diagonal_language_regular`. -/
theorem fghk16_bridge_finite_automata_contrast :
    (∀ {n d : Nat}, d ≤ n → n * (d + 1) + 1 < 2 ^ d →
      ∃ f : Word → Bool,
        Language.IsRegular ({w : Word | w.length = n ∧ f w = true} : Language Bool) ∧
        (∀ w : Word,
          PNP.FiniteAutomata.decideWord (sliceSupportWords n f) w = true ↔
            w.length = n ∧ f w = true) ∧
        (∀ C : B2Circuit, ComputesB2Slice C f n → 3 * n - 4 * d ≤ C.size)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular
        ({w : Word | PNP.FiniteDiagonal.language run p w = true} : Language Bool)) := by
  refine ⟨fun {_ _} hdn hcount => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  obtain ⟨f, hf⟩ := exists_affineDisperser_counting hdn hcount
  exact ⟨f, slice_support_regular _ f,
    fun w => (PNP.FiniteAutomata.decideWord_iff (sliceSupportWords _ f) w).trans
      mem_sliceSupportWords,
    fun C hcomp => demenkov_kulikov_unconditional_3n_lower_bound hcomp hf⟩

/-! ## Section 5: Bridge to `GrandBarrierSynthesis` (Unconditional & Four-Barrier Panorama) -/

/-- **Bridge 5a (`GrandBarrierSynthesis`, Unconditional):**
Links the unconditional FGHK/Demenkov–Kulikov `B_2` circuit lower-bound frontier directly to the
unconditional seven-way `¬SATCertificate.InP SATCertificate.satWord` equivalence from
`PNP.GrandBarrierSynthesis` (zero Peano-consistency assumption; strictly non-legacy predicates). -/
theorem fghk16_bridge_grand_barrier_unconditional :
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨h7.1, h7.2.2.1,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound⟩

/-- **Bridge 5b (`GrandBarrierSynthesis`, Four-Barrier Synthesis Under `Consistent Peano`):**
Pairs the unconditional full-`B_2` `3n - 4d` and FGHK `(3 + 1/86)n` potential theorems directly
with the four-barrier and escape-route synthesis (relativization vs. non-extensionality,
Razborov–Rudich natural proofs vs. anti-largeness, indirect diagonalization quartic ceiling, and
Williams / meta-complexity thresholds) from `PNP.GrandBarrierSynthesis`. -/
theorem fghk16_bridge_grand_four_barrier_synthesis [Entailment.Consistent Peano] :
    -- (1) Relativization vs. white-box non-extensionality (`GrandBarrierSynthesis`):
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    -- (2) Razborov–Rudich natural-proofs barrier & anti-large escape (`GrandBarrierSynthesis`):
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
    -- (3) Quartic indirect-diagonalization tableau lower bound (`GrandBarrierSynthesis`):
    (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    -- (4) Williams faster-SAT barrier & `coSAT` `NP`-polarity (`GrandBarrierSynthesis`):
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) ∧
    -- (5) Full-`B_2` `3n - 4d` and FGHK `(3 + 1/86)n` potential framework:
    (∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
      ComputesB2Slice C f n → IsAffineDisperser n f d → 3 * n - 4 * d ≤ C.size) ∧
    (FGHK86StepInvariant →
      ∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
        ComputesB2Slice C f n → IsQuadSubstDisperser n f d →
        259 * n - 346 * d ≤ 86 * C.size) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨h4.1.2, h4.2.1.2, h4.2.2.1.1, h4.2.2.2.2.2.2,
    fun {_ _ _ _} hcomp hdisp => demenkov_kulikov_unconditional_3n_lower_bound hcomp hdisp,
    fun hstep {_ _ _ _} hcomp hdisp => fghk16_exact_86_potential_lower_bound hstep hcomp hdisp⟩

/-! ## Section 6: Unified FGHK (2016) Better-Than-`3n` Circuit Lower-Bound Capstone Atlas -/

/-- **Unified FGHK (2016) Better-Than-`3n` Circuit Lower-Bound Atlas
(`doi:10.1109/focs.2016.19`):**
Collects all unconditional full-`B_2` lower bounds, step-invariant-factored better-than-`3n`
potential master theorems (`3 + 1/20` and exact FGHK `3 + 1/86`), verified 4-gate quadratic-
substitution kill, explicit `InP` affine dispersers with sharpness, unconditional `d = O(log n)`
finite-counting existence, executable `decide` witnesses, and all five cross-module bridges into
one self-contained unconditional capstone theorem. -/
theorem better_than_3n_circuit_lb_fghk16_atlas :
    -- (1) Unconditional Demenkov–Kulikov `3n - 4d` over ALL `B_2` circuits (zero cycle axioms):
    ((∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
        ComputesB2Slice C f n → IsAffineDisperser n f d → 3 * n - 4 * d ≤ C.size) ∧
      (∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
        ComputesB2Slice C f n → IsQuadSubstDisperser n f d → 3 * n - 4 * d ≤ C.size)) ∧
    -- (2) FGHK troubled-gate half-input bound, exact potential ceilings, & 4-gate quadratic kill:
    ((∀ C : LPCircuit,
        2 * C.troubledCount ≤ C.activeInputs ∧
        fghkPotential86 C ≤ 86 * C.size + 87 * C.varCount ∧
        fghkWeightedPotential20 C ≤ 20 * C.size + 20 * C.varCount) ∧
      (troubledXorGadgetLP.size = 5 ∧
        troubledXorGadgetReducedLP.size = 1 ∧
        troubledXorGadgetLP.size - troubledXorGadgetReducedLP.size = 4)) ∧
    -- (3) Step-invariant-factored `(3 + 1/20)n - 5d` and exact FGHK `(3 + 1/86)n - (173/43)d`:
    ((FGHKWeighted20StepInvariant →
        ∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
          ComputesB2Slice C f n → IsQuadSubstDisperser n f d →
          61 * n - 100 * d ≤ 20 * C.size) ∧
      (FGHK86StepInvariant →
        ∀ {C : B2Circuit} {f : Word → Bool} {n d : Nat},
          ComputesB2Slice C f n → IsQuadSubstDisperser n f d →
          259 * n - 346 * d ≤ 86 * C.size)) ∧
    -- (4) Explicit `InP` affine dispersers (`2k - 4` vs. `2k - 1`), sharpness, & `d = O(log n)`:
    ((SATCertificate.InP ipPairs ∧ SATCertificate.InP quadShift ∧
        (∀ {C : B2Circuit} {k : Nat},
          ComputesB2Slice C ipPairs (2 * k) → 2 * k - 4 ≤ C.size) ∧
        (∀ {C : B2Circuit} {k : Nat},
          ComputesB2Slice C quadShift (2 * k) → 2 * k - 4 ≤ C.size) ∧
        (∀ k : Nat,
          ComputesB2Slice (ipPairsB2Circuit k) ipPairs (2 * k) ∧
          (ipPairsB2Circuit k).size = if k = 0 then 0 else 2 * k - 1) ∧
        (ipPairsB2Circuit 5).size < 3 * (2 * 5 - (5 + 1))) ∧
      (∀ {n d : Nat}, d ≤ n → n * (d + 1) + 1 < 2 ^ d →
        ∃ f : Word → Bool,
          ∀ C : B2Circuit, ComputesB2Slice C f n → 3 * n - 4 * d ≤ C.size)) ∧
    -- (5) Quantitative separations, `decide` witnesses, & all 5 public-module bridges:
    ((∀ n d : Nat,
        (4 * d + 3 < n → 2 * n - 3 < 3 * n - 4 * d) ∧
        (1 ≤ n → 60 * n < 61 * n) ∧
        (1 ≤ n → 258 * n < 259 * n) ∧
        (2 * d < n → (FGHK16.parityB2Circuit n).size < 3 * n - 4 * d)) ∧
      (fghkTroubledWitnessLP.isTroubledGateAt 0 = true ∧
        fghkTroubledWitnessLP.troubledCount = 1 ∧
        dkPotential fghkTroubledWitnessLP = 8 ∧
        fghkPotential86 fghkTroubledWitnessLP = 690) ∧
      (∀ n r : Nat, r < 3 →
        (∀ C : PNP.Zwick91.U2Circuit n,
          C.Computes (PNP.Zwick91.mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
        (PNP.Zwick91.parityU2Circuit n).size = 3 * n - 3 ∧
        (PNP.Zwick91.parityB2Circuit n).size = n - 1) ∧
      (∀ n : Nat, ∀ f : Word → Bool,
        Language.IsRegular ({w : Word | w.length = n ∧ f w = true} : Language Bool)) ∧
      ((¬SATCertificate.InP SATCertificate.satWord) ↔
        (¬SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hkill := troubledXorQuadKill_size_drop_4
  have hdec := fghk16_decide_witnesses
  have hsharp := ipPairs_sharpness_refutes_3n_minus_3d
  have hbar := fghk16_bridge_grand_barrier_unconditional
  refine ⟨⟨fun {_ _ _ _} hcomp hdisp => demenkov_kulikov_unconditional_3n_lower_bound hcomp hdisp,
      fun {_ _ _ _} hcomp hdisp =>
        demenkov_kulikov_unconditional_quadDisperser_3n_lower_bound hcomp hdisp⟩,
    ⟨fun C => ⟨C.two_mul_troubledCount_le_activeInputs, fghkPotential86_le C,
        fghkWeightedPotential20_le C⟩,
      ⟨hkill.1, hkill.2.1, hkill.2.2.1⟩⟩,
    ⟨fun hstep {_ _ _ _} hcomp hdisp => fghk20_better_than_3n_lower_bound hstep hcomp hdisp,
      fun hstep {_ _ _ _} hcomp hdisp => fghk16_exact_86_potential_lower_bound hstep hcomp hdisp⟩,
    ⟨⟨ipPairs_inP, quadShift_inP,
        fun {_ _} hcomp => ipPairs_unconditional_b2_lower_bound hcomp,
        fun {_ _} hcomp => quadShift_unconditional_b2_lower_bound hcomp,
        fun k => ⟨ipPairsB2Circuit_computes k, ipPairsB2Circuit_size k⟩,
        hsharp.2.2⟩,
      fun {_ _} hdn hcount => exists_b2_lower_bound_3n_sub_4d hdn hcount⟩,
    ⟨fghk16_quantitative_separations,
      ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1⟩,
      fun n r hr =>
        let hz := PNP.Zwick91.zwick91_basis_comparison_package n r hr
        ⟨hz.1, hz.2.2.2.2.1.1, hz.2.2.2.2.2.2.1⟩,
      slice_support_regular,
      hbar.1⟩⟩

end PNP.BetterThan3nCircuitLBFGHK16Atlas
