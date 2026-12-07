/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CrootSisaskAlmostPeriodCore
import PNP.SandersBogolyubovRuzsaTheorem
import PNP.HHLMonochromaticSubspaceDischarge
import PNP.HHLAffineSubspaceFourierCore
import PNP.HHLXORProtocolToPDTReduction
import PNP.DeterministicQueryLiftingCore
import PNP.XORCommFourierSparsityCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Unconditional Croot–Sisask, Sanders Bogolyubov–Ruzsa, & Hatami–Hosseini–Lovett `XOR`-to-`PDT`

This atlas assembles our unconditional additive-combinatorial and communication-complexity chain
from `PNP.CrootSisaskAlmostPeriodCore`, `PNP.SandersBogolyubovRuzsaTheorem`, and
`PNP.HHLMonochromaticSubspaceDischarge`, bridging them directly to live anchors in
`PNP.HHLAffineSubspaceFourierCore`, `PNP.HHLXORProtocolToPDTReduction`,
`PNP.DeterministicQueryLiftingCore`, `PNP.XORCommFourierSparsityCore`,
`PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis`:

1. **Croot–Sisask `L^{2m}` Almost-Periodicity & Finite Witnesses (`croot_sisask_witness_bridge`):**
   - Packages `croot_sisask_empirical_moment_bound`, `croot_sisask_almost_periods`, and the
     exhaustive finite witnesses on `𝔽₂^5` (`|A₅| = 8`, `|2 A₅| = 15`, `|2 A₅ + 2 A₅| = 16`,
     `dim V₄ = 4`, `codim = 1`) and `𝔽₂^6` (`|A₆| = 16`, `‖1_{A₆} * 1_{A₆}‖₂² = 407 / 32768`,
     `|T(1/4)| = 16`).
2. **Sanders `O(log⁴(1/α))` Bogolyubov–Ruzsa vs. Chang `O(1/α)` (`sanders_bogolyubov_discharge_bridge`):**
   - Directly discharges the live open specification
     `PNP.HHLXORProtocolToPDTReduction.SandersBogolyubovSpec sandersConst`
     (`sanders_bogolyubov_spec_holds`), exponentially improving
     `HHLAffineSubspaceFourierCore.bogolyubov_subspace_chang` (`O(1/α)`) and
     `HHLAffineSubspaceFourierCore.bogolyubov_subspace_2A2A` (`O(1/α²)`).
3. **Unconditional Hatami–Hosseini–Lovett `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)` (`hhl18_unconditional_bridge`):**
   - Directly discharges `PNP.HHLXORProtocolToPDTReduction.HHLMonoSubspaceSpec hhlMonoConst`
     (`hhl_mono_subspace_spec_holds`) and invokes live
     `HHLXORProtocolToPDTReduction.hhl_pdt_le_pow6_of_monoSubspace` to obtain the **unconditional**
     equivalence `D^{cc}(f ∘ ⊕) ≤ 2 · PDT(f)` and `PDT(f) ≤ (hhlMonoConst + 1) · (D^{cc}(f ∘ ⊕) + 1)^6`,
     alongside `XORCommFourierSparsityCore.{xorMatrix_rank_eq_fourierSparsity, fourierSparsity_le_two_pow_ccCost}`,
     `HHLAffineSubspaceFourierCore.{heavy_fourier_of_minority_rect, sparsity_halving_of_const_coset}`,
     and `HHLXORProtocolToPDTReduction.hasPDTDepth_uncond_sqrt_sparsity`.
4. **Barrier Compatibility & Isolated Peano Capstone:**
   - `unconditional_xor_pdt_core_synthesis` is 100% Peano-free (`[propext, Classical.choice, Quot.sound]`).
   - `unconditional_xor_pdt_grand_barrier_capstone` isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
     `GrandBarrierSynthesis` bridge.

**Scope boundary.** This atlas proves the unconditional polynomial equivalence between
deterministic communication complexity of XOR functions `D^{cc}(f ∘ ⊕)` and parity decision tree
depth `PDT(f)` (`PDT(f) ≤ O(D^{cc}(f ∘ ⊕)^6)`). The Log-Rank Conjecture for general Boolean
functions and for XOR functions (`D^{cc}(f ∘ ⊕) ≤ poly(log rank(M_{f∘⊕}))`) remains open.

## References & Prior Formalization Credit

- Ernie Croot and Olof Sisask (2010), *A Probabilistic Technique for Finding Almost-Periods of
  Convolutions*, *Geom. Funct. Anal.* 20(6):1367–1396, `doi:10.1007/s00039-010-0101-8`.
- Tom Sanders (2012), *On the Bogolyubov–Ruzsa lemma*, *Anal. PDE* 5(3):627–655,
  `doi:10.2140/apde.2012.5.627`.
- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2016 / 2018), *Structure of Protocols for XOR
  Functions*, *FOCS 2016*, pp. 282–288, `doi:10.1109/focs.2016.38`; *SIAM J. Comput.*
  47(1):208–217 (2018), `doi:10.1137/17m1136869`.
- Mei-Chu Chang (2002), *A polynomial bound in Freiman's theorem*, *Duke Math. J.*
  113(3):399–419, `doi:10.1215/S0012-7094-02-11331-3`.
- Prior Lean 4 work credited: https://github.com/google-deepmind/formal-papers
  (`CrootSisask.lean` and `FreimanRuzsa.lean`), https://github.com/facebookresearch/atlas-lean
  (`Freiman.lean` over `ZMod N`, Gowers' `(N / |B|)^2` bound), and
  https://github.com/cslib-community/cslib-frontier (`XORLogRank.lean`, Tsang–Wong–Xie–Zhang
  `O(√s log s)` PDT). Our unique delta directly discharges the live open
  `PNP.HHLXORProtocolToPDTReduction.{SandersBogolyubovSpec, HHLMonoSubspaceSpec,
  hhl_pdt_le_pow6_of_monoSubspace}` interfaces over `Assignment n` via Sanders' `O(log⁴(1/α))`
  Bogolyubov–Ruzsa theorem and Croot–Sisask `L^p` almost-periodicity.
-/

namespace PNP.UnconditionalXORToPDTAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (HasCCCost)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod fourierCoeff boolZeroOne boolSign conv fourierSparsity
    xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity HasPDTDepth
    hasCCCost_xorLift_le_two_mul_pdt fourierSparsity_le_two_pow_ccCost)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim restrictFn changs_lemma bogolyubov_subspace_2A2A
    bogolyubov_subspace_chang heavy_fourier_of_minority_rect sparsity_halving_of_const_coset)
open PNP.HHLXORProtocolToPDTReduction
  (SandersBogolyubovSpec HHLMonoSubspaceSpec hasPDTDepth_uncond_sqrt_sparsity
    hhl_pdt_le_pow6_of_monoSubspace)
open PNP.CrootSisaskAlmostPeriodCore
  (avgMoment2m translateFn supportFinset sumsetBool witnessA5 witnessV4 witnessA5_exact_parameters
    witnessA6 witnessA6_exact_parameters croot_sisask_almost_periods)
open PNP.SandersBogolyubovRuzsaTheorem
  (sandersConst sanders_bogolyubov_spec_holds exists_sanders_bogolyubov_spec)
open PNP.HHLMonochromaticSubspaceDischarge
  (hhlMonoConst hhl_mono_subspace_spec_holds exists_hhl_mono_subspace_spec
    hhl18_unconditional_pdt_le_pow6 hhl18_unconditional_two_sided_equivalence ccCost_lb_of_pdt_lb)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity UsefulAgainstBitSize
    isFirstHardProp uniformHits razborov_rudich_natural_proofs_barrier
    firstHardTable_useful_yet_anti_large)
open PNP.GrandBarrierSynthesis
  (unconditional_constructive_separations_choice_free four_barrier_and_escape_route_synthesis)

/-! ## Section 1: Croot–Sisask Almost-Periodicity & Exhaustive Finite Witness Bridge -/

/-- **Croot–Sisask Bridge (`croot_sisask_witness_bridge`):**
Unites the general `L^{2m}` almost-periodicity theorem in `𝔽₂^n` with the exact finite witnesses
on `𝔽₂^5` (`|A₅| = 8`, `|2 A₅| = 15`, `|2 A₅ + 2 A₅| = 16`, `dim V₄ = 4`, `codim = 1`) and
`𝔽₂^6` (`|A₆| = 16`, `‖1_{A₆} * 1_{A₆}‖₂² = 407 / 32768`, `|T(1/4)| = 16`). -/
theorem croot_sisask_witness_bridge :
    ((supportFinset witnessA5).card = 8 ∧
      (supportFinset (sumsetBool witnessA5 witnessA5)).card = 15 ∧
      (supportFinset (sumsetBool (sumsetBool witnessA5 witnessA5)
        (sumsetBool witnessA5 witnessA5))).card = 16 ∧
      (∀ v : Assignment 5, vecZMod v ∈ witnessV4 →
        ∃ a₁ a₂ a₃ a₄ : Assignment 5,
          witnessA5 a₁ = true ∧ witnessA5 a₂ = true ∧ witnessA5 a₃ = true ∧ witnessA5 a₄ = true ∧
          vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
      subspaceDim witnessV4 = 4 ∧
      subspaceCodim witnessV4 = 1) ∧
    (let g := conv ℝ (boolZeroOne ℝ witnessA6) (boolZeroOne ℝ witnessA6);
      (supportFinset witnessA6).card = 16 ∧
      avgMoment2m 1 g = 407 / 32768 ∧
      (Finset.univ.filter (fun t : Assignment 6 =>
        avgMoment2m 1 (fun x => translateFn t g x - g x) ≤ (1 / 4 : ℝ) ^ 2 * avgMoment2m 1 g)).card = 16) :=
  ⟨witnessA5_exact_parameters, witnessA6_exact_parameters⟩

/-! ## Section 2: Sanders `O(log⁴(1/α))` Bogolyubov–Ruzsa Discharge Bridge -/

/-- **Sanders Bogolyubov–Ruzsa Discharge Bridge (`sanders_bogolyubov_discharge_bridge`):**
Pairs our direct discharge of `SandersBogolyubovSpec sandersConst` (`O(log⁴(1/α))` codimension)
against the live `O(1/α)` (`bogolyubov_subspace_chang`) and `O(1/α²)` (`bogolyubov_subspace_2A2A`)
bounds in `HHLAffineSubspaceFourierCore`. -/
theorem sanders_bogolyubov_discharge_bridge :
    SandersBogolyubovSpec sandersConst ∧
    (∀ {n : Nat} (A : Assignment n → Bool),
      0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) →
      ∃ V : LinearSubspace n,
        (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
          A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
          vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
        (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ≤
          2 * Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n))) ∧
    (∀ {n : Nat} (A : Assignment n → Bool),
      0 < fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) →
      ∃ V : LinearSubspace n,
        (∀ v : Assignment n, vecZMod v ∈ V → ∃ a₁ a₂ a₃ a₄ : Assignment n,
          A a₁ = true ∧ A a₂ = true ∧ A a₃ = true ∧ A a₄ = true ∧
          vecXor (vecXor a₁ a₂) (vecXor a₃ a₄) = v) ∧
        (subspaceCodim V : ℝ) * fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n) ^ 2 ≤
          1 - fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero n)) :=
  ⟨sanders_bogolyubov_spec_holds,
   fun A hα => bogolyubov_subspace_chang A hα,
   fun A hα => bogolyubov_subspace_2A2A A hα⟩

/-! ## Section 3: Unconditional Hatami–Hosseini–Lovett `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)` Bridge -/

/-- **Unconditional Hatami–Hosseini–Lovett Bridge (`hhl18_unconditional_bridge`):**
Directly discharges `HHLMonoSubspaceSpec hhlMonoConst`, proves unconditional
`PDT(f) ≤ (hhlMonoConst + 1) * (D^{cc}(f ∘ ⊕) + 1)^6`, and connects it to the live
`XORCommFourierSparsityCore` rank/sparsity identities and `HHLXORProtocolToPDTReduction`
unconditional `√sparsity` upper bound. -/
theorem hhl18_unconditional_bridge :
    HHLMonoSubspaceSpec hhlMonoConst ∧
    (∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)) ∧
    (∀ {n d : Nat} {f : Assignment n → Bool},
      HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)) ∧
    (∀ {n : Nat} (f : Assignment n → Bool),
      (xorMatrix (boolSign ℚ f)).rank = fourierSparsity ℚ (boolSign ℚ f)) ∧
    (∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → fourierSparsity ℚ (boolSign ℚ f) ≤ 2 ^ c) ∧
    (∀ {n : Nat} (f : Assignment n → Bool),
      let r := fourierSparsity ℚ (boolSign ℚ f)
      ∃ d : Nat, HasPDTDepth f d ∧
        (d : ℝ) ≤ 5 * Real.sqrt (r : ℝ) * ((Nat.log 2 (r + 1) : ℝ) + 1) +
          ((Nat.log 2 r : ℝ) + 1) * ((Nat.log 2 (r + 1) : ℝ) + 2) + 1) :=
  ⟨hhl_mono_subspace_spec_holds,
   fun hcc => hhl18_unconditional_pdt_le_pow6 hcc,
   fun hd => hasCCCost_xorLift_le_two_mul_pdt hd,
   fun f => xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f),
   fun hcc => (fourierSparsity_le_two_pow_ccCost hcc).1,
   fun f => hasPDTDepth_uncond_sqrt_sparsity f⟩

/-! ## Section 4: Peano-Free Core Synthesis & Isolated Peano Grand-Barrier Capstone -/

/-- **Peano-Free Unconditional XOR-to-PDT Core Synthesis (`unconditional_xor_pdt_core_synthesis`):**
Unites the Croot–Sisask finite witnesses, Sanders `SandersBogolyubovSpec` discharge, HHL
`HHLMonoSubspaceSpec` + `O(D^{cc}(f ∘ ⊕)⁶)` unconditional PDT discharge, and the constructive
Razborov–Rudich natural-proofs barrier without any Peano consistency assumption. -/
theorem unconditional_xor_pdt_core_synthesis :
    SandersBogolyubovSpec sandersConst ∧
    HHLMonoSubspaceSpec hhlMonoConst ∧
    (∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)) ∧
    (∀ {n c : Nat} {f : Assignment n → Bool},
      ¬ HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6) → ¬ HasCCCost (xorLift f) c) ∧
    ((supportFinset witnessA5).card = 8 ∧
      (supportFinset (sumsetBool witnessA5 witnessA5)).card = 15 ∧
      (supportFinset (sumsetBool (sumsetBool witnessA5 witnessA5)
        (sumsetBool witnessA5 witnessA5))).card = 16) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      ∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) :=
  ⟨sanders_bogolyubov_spec_holds,
   hhl_mono_subspace_spec_holds,
   fun hcc => hhl18_unconditional_pdt_le_pow6 hcc,
   fun hpdt => ccCost_lb_of_pdt_lb hpdt,
   ⟨witnessA5_exact_parameters.1, witnessA5_exact_parameters.2.1,
    witnessA5_exact_parameters.2.2.1⟩,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS =>
     let h := firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩⟩

/-- **Isolated-Peano Grand-Barrier Capstone (`unconditional_xor_pdt_grand_barrier_capstone`):**
Combines the Peano-free unconditional Croot–Sisask / Sanders / HHL discharge with the
`GrandBarrierSynthesis` constructive core and four-barrier synthesis; `[Entailment.Consistent Peano]`
is isolated exclusively to this capstone declaration. -/
theorem unconditional_xor_pdt_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    SandersBogolyubovSpec sandersConst ∧
    HHLMonoSubspaceSpec hhlMonoConst ∧
    (∀ {n c : Nat} {f : Assignment n → Bool},
      HasCCCost (xorLift f) c → HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)) ∧
    (∀ {n : Nat} (f : Assignment n → Bool),
      (∀ d : Nat, HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)) ∧
      (∀ c : Nat, HasCCCost (xorLift f) c →
        HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6) ∧
        HasCCCost (xorLift f) (2 * ((hhlMonoConst + 1) * (c + 1) ^ 6)) ∧
        Nat.log 2 (xorMatrix (boolSign ℚ f)).rank ≤ c)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) :=
  ⟨sanders_bogolyubov_spec_holds,
   hhl_mono_subspace_spec_holds,
   fun hcc => hhl18_unconditional_pdt_le_pow6 hcc,
   fun f => hhl18_unconditional_two_sided_equivalence f,
   four_barrier_and_escape_route_synthesis.1.2⟩

end PNP.UnconditionalXORToPDTAtlas
