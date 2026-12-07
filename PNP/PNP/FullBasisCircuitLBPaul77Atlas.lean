/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Paul77CircuitLBAndSharpnessTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.ExplicitDisperserLinearBounds
import PNP.Zwick91FourNCircuitLowerBoundTheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Full-Basis `B_2` Circuit Lower Bounds: Paul (1977) Unified Atlas & Cross-Module Bridges

Fourth module of the four-module formalization of Wolfgang J. Paul (1977),
*"A `2.5n`-Lower Bound on the Combinational Complexity of Boolean Functions"*,
*SIAM Journal on Computing* **6**(3):427–443, `doi:10.1137/0206030`.

This atlas connects Paul (1977)'s unconditional `2.5n - O(log n)` full-basis (`B_2`) circuit
lower bound (`PNP.Paul77CircuitLBAndSharpnessTheorem`) to five live modules across the
repository's circuit-complexity, finite-automata, and complexity-barrier libraries:

1. **Bridge 1 (`PNP.NearMaxCircuitAndLinearBounds`):**
   Contrasts Paul's `2.5n - O(log n)` explicit `B_2` lower bound (`paulFn k`) against Schnorr's
   `2n - 3` `B_2` lower bound (`mod3Eq`), the local gate-elimination potential barrier
   (`gate_elimination_potential_barrier`), and the exponential separation against near-maximum
   non-uniform `2^n / (8n)` `B_2` hardness (`b2_shannon_near_max_slice`,
   `exp_gap_over_linear_barrier`).
2. **Bridge 2 (`PNP.ExplicitDisperserLinearBounds`):**
   Contrasts Paul's indirect storage-access family (`paulFn k`, `≥ 2.5n - 7.5k - 10` and
   `≤ 9 * 2^k` over `B_2`) against `mod3Eq` (`3n - 5` in `U_2`), `isaMuxWord` (`2n - 7` in `B_2`,
   `3n - 11` in `U_2`), explicit affine dispersers (`ipPairs_isAffineDisperser`), and the
   amortized gate-elimination framework (`scalingAmortized_lower_bound`).
3. **Bridge 3 (`PNP.Zwick91FourNCircuitLowerBoundTheorem`):**
   Places Paul's full-basis `B_2` `2.5n - O(log n)` lower bound alongside Zwick (1991)'s
   unate-basis `U_2 = B_2 \ {⊕, ≡}` `4n - 9` lower bound for `mod3Fn`, illustrating how linear
   `XOR`/`XNOR` gates collapse `parity` from `3n - 3` (`U_2`) to `n - 1` (`B_2`) while leaving
   nonlinear storage-access functions strictly above `2.5n - o(n)` over `B_2`.
4. **Bridge 4 (`PNP.FiniteAutomata`):**
   Contrasts regular-language recognition (`wordDFA_accepts`, `list_language_regular`,
   `diagonal_language_regular`, plus the constant-state DFAs `parityDFA` and `mod3DFA`) with
   non-uniform `B_2` circuit-size growth across input lengths `n = paulInputLen k`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   Unites Paul's explicit linear-size `B_2` lower bound with the non-uniform complexity-barrier
   synthesis (constructive Shannon `¬InPPoly diagonalHardLang`, the Razborov–Rudich natural
   proofs barrier and anti-large usefulness of `firstHardTable`, and Williams's Circuit-SAT
   algorithmic lower-bound frontier).
-/

namespace PNP.FullBasisCircuitLBPaul77Atlas

open PNP.Paul77
open PNP.NearMaxCircuitAndLinearBounds
open PNP.ExplicitDisperserLinearBounds
open PNP.FiniteSearch (Formula)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Bridge 1: `PNP.NearMaxCircuitAndLinearBounds` (`2.5n` vs. `2n - 3` & Linear Barrier) -/

/-- **Bridge 1 (`NearMaxCircuitAndLinearBounds`):**
Unites Paul (1977)'s `2.5n - O(log n)` explicit `B_2` lower bound (including strict separation
above `2n` for `k ≥ 7` and above `2.49n` for `k ≥ 14`) with Schnorr's `2n - 3` `B_2` bound on
`mod3Eq`, the average-degree bound `exists_low_deg_input`, the local gate-elimination potential
barrier `gate_elimination_potential_barrier`, and the exponential gap over linear bounds
`exp_gap_over_linear_barrier` alongside near-maximum `2^n / (8n)` `B_2` slice hardness. -/
theorem paul77_vs_nearMax_and_linear_bounds_bridge :
    -- (1) Paul (1977) explicit `B_2` `2.5n - O(log n)` lower bound and linear upper bound:
    ((∀ (k : Nat) (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) →
          5 * paulInputLen k ≤ 2 * C.size + 15 * k + 20) ∧
      (∀ (k : Nat), 7 ≤ k → ∀ (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) →
          2 * paulInputLen k < C.size ∧ 2 * paulInputLen k - 3 < C.size) ∧
      (∀ (k : Nat), 14 ≤ k → ∀ (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) →
          249 * paulInputLen k < 100 * C.size) ∧
      (∀ k : Nat, HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k))) ∧
    -- (2) Prior `2n - 3` `B_2` lower bound on `mod3Eq` and `3n - 3` `U_2` bound on `parity`:
    ((∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → ComputesB2Slice C mod3Eq n → 2 * n - 3 ≤ C.size) ∧
      (∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → C.IsU2 → ComputesB2Slice C parity n → 3 * n - 3 ≤ C.size)) ∧
    -- (3) Near-maximum `2^n / (8n)` non-uniform `B_2` hardness and linear potential barrier:
    ((∀ {n G : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
        ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (firstHardB2Table n G)) n G) ∧
      (∀ (C : B2Circuit), 0 < C.varCount →
        ∃ v < C.varCount, b2_inputDeg C v * C.varCount ≤ 2 * C.size ∧
          b2_inputDeg C v ≤ 2 * C.size / C.varCount) ∧
      (∀ {S : Type} (P : LocalElimPotential S) (s₀ : S) (L : Nat),
        L ≤ P.circuitSize s₀ →
        P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
        P.potential s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
        L ≤ P.kStep * P.vars s₀ + P.b₀) ∧
      (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
        kStep * n + b₀ < 2 ^ n / (8 * n))) := by
  have hk13 := k13_choice_free_linear_and_barrier_synthesis
  exact
    ⟨⟨paul77_2_5n_minus_o_n_lower_bound,
      paul77_strictly_beats_2n,
      paul77_exceeds_249_hundredths,
      paulFn_hasB2Size_linear⟩,
     ⟨hk13.2.1.2, hk13.2.2.1.2⟩,
     ⟨hk13.1.1, hk13.2.2.2.2.2.1, hk13.2.2.2.2.2.2.1, hk13.2.2.2.2.2.2.2⟩⟩

/-! ## Bridge 2: `PNP.ExplicitDisperserLinearBounds` (Storage Access vs. Dispersers & `U_2`) -/

/-- **Bridge 2 (`ExplicitDisperserLinearBounds`):**
Contrasts Paul's storage-access `2.5n - O(log n)` `B_2` bound on `paulFn k` with the explicit
`InP` linear lower bounds in `PNP.ExplicitDisperserLinearBounds`: `mod3Eq` (`3n - 5` in `U_2`),
`isaMuxWord` (`2n - 7` in `B_2`, `3n - 11` in `U_2`), explicit affine dispersers (`ipPairs`),
and the amortized `4n - O(log n)` gate-elimination template (`scalingAmortized_lower_bound`). -/
theorem paul77_vs_explicit_disperser_bounds_bridge :
    -- (1) Paul's storage-access family (`2.5m - 5` lower bound, `9m` upper bound over `B_2`):
    ((∀ (k : Nat) (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) → 5 * 2 ^ k ≤ 2 * C.size + 10) ∧
      (∀ k : Nat, HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k))) ∧
    -- (2) `mod3Eq` `U_2` `3n - 5` bound and `isaMuxWord` `B_2`/`U_2` bounds (both in `InP`):
    ((SATCertificate.InP mod3Eq ∧
        ∀ (n : Nat) (C : B2Circuit), C.WellFormed → C.IsU2 → ComputesB2Slice C mod3Eq n →
          3 * n - 5 ≤ C.size) ∧
      (SATCertificate.InP isaMuxWord ∧
        (∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C isaMuxWord n →
          2 * n - 7 ≤ C.size) ∧
        (∀ (n : Nat) (C : B2Circuit), C.WellFormed → C.IsU2 → ComputesB2Slice C isaMuxWord n →
          3 * n - 11 ≤ C.size))) ∧
    -- (3) Explicit affine disperser `ipPairs` and amortized gate-elimination witness:
    ((∀ k : Nat, IsAffineDisperser (2 * k) ipPairs (k + 1)) ∧
      (∀ n : Nat, 4 * n - 4 * (bitLen n + 1) - 2 ≤ (scalingFourGateChain n).size)) :=
  ⟨⟨paul77_exact_2_5m_lower_bound, paulFn_hasB2Size_linear⟩,
   ⟨mod3Eq_inP_u2_bound, isaMuxWord_inP_b2_and_u2_bounds⟩,
   ⟨ipPairs_isAffineDisperser, scalingAmortized_lower_bound⟩⟩

/-! ## Bridge 3: `PNP.Zwick91FourNCircuitLowerBoundTheorem` (`B_2` `2.5n` vs. `U_2` `4n - 9`) -/

/-- **Bridge 3 (`Zwick91FourNCircuitLowerBoundTheorem`):**
Contrasts the full 16-gate binary basis `B_2` (where `parity` collapses to `n - 1` gates while
`paulFn k` still requires `2.5n - O(log n)` gates and `mod3Fn r` admits `≤ 4n`-gate circuits)
against the unate basis `U_2 = B_2 \ {⊕, ≡}` (where Zwick 1991 proves `4n - 9` for `mod3Fn r`
and `parity` requires `3n - 3` gates). -/
theorem paul77_vs_zwick91_u2_basis_bridge (k n r : Nat) (hr : r < 3) :
    -- (1) Full binary basis `B_2`: Paul's `2.5n - O(log n)` bound on `paulFn k` and `n - 1` parity:
    ((∀ C : B2Circuit, ComputesB2Slice C (paulFn k) (paulInputLen k) →
        5 * paulInputLen k ≤ 2 * C.size + 15 * k + 20) ∧
      HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k) ∧
      HasB2Size parity n (n - 1)) ∧
    -- (2) Unate basis `U_2` vs. `B_2` on `mod3Fn r` and `parity` (Zwick 1991 package):
    ((∀ C : PNP.Zwick91.U2Circuit n, C.Computes (PNP.Zwick91.mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
      (∀ C : B2Circuit, C.WellFormed → C.varCount = n →
        (∀ z, z.length = n → C.eval z = PNP.Zwick91.mod3Fn r z) → 2 * n - 3 ≤ C.size) ∧
      ((PNP.Zwick91.mod3U2Circuit n r).size ≤ 6 * n ∧
        (PNP.Zwick91.mod3U2Circuit n r).Computes (PNP.Zwick91.mod3Fn r)) ∧
      ((PNP.Zwick91.mod3B2Circuit n r).WellFormed ∧
        (PNP.Zwick91.mod3B2Circuit n r).size ≤ 4 * n ∧
        ∀ z, z.length = n → (PNP.Zwick91.mod3B2Circuit n r).eval z = PNP.Zwick91.mod3Fn r z) ∧
      ((PNP.Zwick91.parityU2Circuit n).size = 3 * n - 3 ∧
        (PNP.Zwick91.parityU2Circuit n).Computes parity)) := by
  have hz := PNP.Zwick91.zwick91_basis_comparison_package n r hr
  exact
    ⟨⟨paul77_2_5n_minus_o_n_lower_bound k,
      paulFn_hasB2Size_linear k,
      parity_hasB2Size_n_sub_one n⟩,
     ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩⟩

/-! ## Bridge 4: `PNP.FiniteAutomata` (Regular Languages vs. Non-Uniform `B_2` Circuit Growth) -/

/-- **Bridge 4 (`FiniteAutomata`):**
Contrasts finite-state regularity (`wordDFA_accepts`, `list_language_regular`,
`diagonal_language_regular`, together with the `2`-state `parityDFA` and `3`-state `mod3DFA`)
against non-uniform `B_2` circuit complexity, where `parity` drops to `n - 1` gates while the
explicit storage-access family `paulFn k` demands `≥ 2.5n - O(log n)` gates across `n = 2^k + 3k + 2`. -/
theorem paul77_vs_finite_automata_regularity_bridge :
    -- (1) Finite-automata regularity (`PNP.FiniteAutomata`):
    ((∀ (word input : List Bool),
        input ∈ (PNP.FiniteAutomata.wordDFA word).accepts ↔ input = word) ∧
      (∀ (words : List (List Bool)),
        Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
      (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
          Language Bool))) ∧
    -- (2) Constant-state DFAs for `parity` (`2` states) and `mod3Eq` (`3` states) vs. `B_2` size:
    ((parity = parityDFA.eval ∧ parityDFA.numStates = 2 ∧
        ∀ n : Nat, HasB2Size parity n (n - 1)) ∧
      (mod3Eq = mod3DFA.eval ∧ mod3DFA.numStates = 3 ∧
        ∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C mod3Eq n →
          2 * n - 3 ≤ C.size)) ∧
    -- (3) Paul (1977)'s `2.5n - O(log n)` `B_2` growth exceeding both `parity` and `mod3Eq`:
    ((∀ (k : Nat) (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) →
          5 * paulInputLen k ≤ 2 * C.size + 15 * k + 20) ∧
      (∀ (k : Nat), 7 ≤ k → ∀ (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) → 2 * paulInputLen k < C.size)) := by
  have hk13 := k13_choice_free_linear_and_barrier_synthesis
  exact
    ⟨⟨fun w x => PNP.FiniteAutomata.wordDFA_accepts w x,
      fun ws => PNP.FiniteAutomata.list_language_regular ws,
      fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩,
     ⟨⟨hk13.2.2.1.1.1, hk13.2.2.1.1.2, parity_hasB2Size_n_sub_one⟩,
      ⟨hk13.2.1.1.1, hk13.2.1.1.2, hk13.2.1.2⟩⟩,
     ⟨paul77_2_5n_minus_o_n_lower_bound,
      fun k hk C hcomp => (paul77_strictly_beats_2n k hk C hcomp).1⟩⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Explicit `B_2` Lower Bounds & Barrier Landscape) -/

/-- **Bridge 5 (`GrandBarrierSynthesis`):**
Connects Paul (1977)'s unconditional explicit `2.5n - O(log n)` `B_2` circuit lower bound to the
non-uniform complexity-barrier landscape in `PNP.GrandBarrierSynthesis` (projecting strictly the
constructive Shannon separation, Razborov–Rudich natural proofs barrier + anti-large usefulness,
and Williams's Circuit-SAT algorithmic lower-bound frontier). -/
theorem paul77_vs_grand_barrier_synthesis_bridge [Entailment.Consistent Peano] :
    -- (1) Paul (1977) explicit `B_2` lower and upper bounds:
    ((∀ (k : Nat) (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) → 5 * 2 ^ k ≤ 2 * C.size + 10) ∧
      (∀ (k : Nat), 14 ≤ k → ∀ (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) → 249 * paulInputLen k < 100 * C.size) ∧
      (∀ k : Nat, HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k))) ∧
    -- (2) Constructive active-variable SAT equivalence & non-uniform `¬InPPoly diagonalHardLang`:
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Razborov–Rudich natural proofs barrier & anti-large usefulness of `firstHardTable`:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (4) Williams Circuit-SAT frontier & time-bounded incompressibility of `firstHardTable`:
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S))) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact
    ⟨⟨paul77_exact_2_5m_lower_bound,
      paul77_exceeds_249_hundredths,
      paulFn_hasB2Size_linear⟩,
     ⟨hcons.1, hcons.2.1⟩,
     hbar.2.1,
     ⟨hbar.2.2.2.1, hbar.2.2.2.2.2.1⟩⟩

/-! ## Unified Atlas Capstone -/

/-- **Unified Paul (1977) Full-Basis `B_2` Circuit Lower Bound Atlas:**
Top-level synthesis uniting Paul (1977)'s complete `2.5n - O(log n)` theorem package
(`paul77_2_5n_circuit_lower_bound_package`) with all five repository bridges
(`NearMaxCircuitAndLinearBounds`, `ExplicitDisperserLinearBounds`,
`Zwick91FourNCircuitLowerBoundTheorem`, `FiniteAutomata`, and `GrandBarrierSynthesis`). -/
theorem paul77_full_basis_circuit_lb_atlas [Entailment.Consistent Peano] :
    -- (A) Complete Paul (1977) `2.5n - O(log n)` package (`B_2` lower/upper bounds + `parity`):
    ((∀ (k : Nat) (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) → 5 * 2 ^ k ≤ 2 * C.size + 10) ∧
      (∀ (k : Nat) (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) →
          5 * paulInputLen k ≤ 2 * C.size + 15 * k + 20) ∧
      (∀ (k : Nat), 14 ≤ k → ∀ (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) → 249 * paulInputLen k < 100 * C.size) ∧
      (∀ (k : Nat), 7 ≤ k → ∀ (C : B2Circuit),
        ComputesB2Slice C (paulFn k) (paulInputLen k) →
          2 * paulInputLen k < C.size ∧ 2 * paulInputLen k - 3 < C.size) ∧
      (∀ k : Nat, HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k)) ∧
      (∀ n : Nat, HasB2Size parity n (n - 1))) ∧
    -- (B) `B_2` vs. `U_2` basis comparison (`2n - 3`, `3n - 5`, `4n - 9`, `3n - 3`):
    ((∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → ComputesB2Slice C mod3Eq n → 2 * n - 3 ≤ C.size) ∧
      (∀ (n r : Nat), r < 3 → ∀ C : PNP.Zwick91.U2Circuit n,
        C.Computes (PNP.Zwick91.mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
      (∀ (n : Nat),
        (PNP.Zwick91.parityU2Circuit n).size = 3 * n - 3 ∧
        (PNP.Zwick91.parityU2Circuit n).Computes parity)) ∧
    -- (C) Explicit affine disperser, regular-language DFAs, and linear potential barrier:
    ((∀ k : Nat, IsAffineDisperser (2 * k) ipPairs (k + 1)) ∧
      (∀ (words : List (List Bool)),
        Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
      (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
        kStep * n + b₀ < 2 ^ n / (8 * n))) ∧
    -- (D) Non-uniform complexity barriers (`¬InPPoly`, Razborov–Rudich, Williams frontier):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hb1 := paul77_vs_nearMax_and_linear_bounds_bridge
  have hb2 := paul77_vs_explicit_disperser_bounds_bridge
  have hb4 := paul77_vs_finite_automata_regularity_bridge
  have hb5 := paul77_vs_grand_barrier_synthesis_bridge
  exact
    ⟨paul77_2_5n_circuit_lower_bound_package,
     ⟨hb1.2.1.1,
      fun n r hr => (paul77_vs_zwick91_u2_basis_bridge 0 n r hr).2.1,
      fun n => (paul77_vs_zwick91_u2_basis_bridge 0 n 0 (by decide)).2.2.2.2.2⟩,
     ⟨hb2.2.2.1, hb4.1.2.1, hb1.2.2.2.2.2⟩,
     ⟨hb5.2.1.2, hb5.2.2.1.1, hb5.2.2.2.1⟩⟩

end PNP.FullBasisCircuitLBPaul77Atlas
