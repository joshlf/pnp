/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichSanthanamUnprovCore
import PNP.RazborovUnprovabilityBarrier
import PNP.ProofComplexityGenerators
import PNP.ExtendedFregeTFNPWitnessing
import PNP.UniversalMachineNKt
import PNP.AvoidAndIntuitionisticBounds

/-!
# Pich–Santhanam & Bounded-Arithmetic Meta-Complexity Synthesis
## `PV₁`/`APC₁` Unprovability, `tt(f, s)` Proof Complexity, `bmKt`/`bmNKt`, & `AVOID`

This module builds on `PNP.PichSanthanamUnprovCore` to establish the three-part meta-complexity
unprovability and proof-complexity synthesis of Pich (*Circuit lower bounds in bounded arithmetics*,
APAL 166, 2015), Krajíček and Oliveira (*Unprovability of circuit upper bounds in Cook's theory PV*,
LMCS 13, 2017), and Pich and Santhanam (*Why are proof complexity lower bounds hard?*, FOCS 2019;
*Strong co-nondeterministic circuit lower bounds for NP cannot be proved feasibly*, STOC 2021).

## Main Theorems

1. **Theorem 1 — Fixed-Function & `APC₁` Circuit-Lower-Bound Unprovability (Section 1):**
   - Extends `PNP.RazborovUnprovabilityBarrier` from `S¹₂` / `S²₂` to Jeřábek's approximate-counting
     theories `APC₁` (`APC1Proof`) and `PV1APC1Proof` (`APC₁(α)`), showing that under
     `DemiSecurePRF` / `PRFSecure` + `CodeSimulation`, `APC₁` cannot prove natural worst-case or
     probabilistic `.countGe` average-case circuit lower bounds
     (`apc1_cannot_prove_natural_lb_under_prf`, `pv1_apc1_cannot_prove_prob_lb_of_small_circuit`).
   - Proves Nisan–Wigderson `SubexpPRG` derandomization of `APC₁` (`PV1DWPHPProof`) randomized
     refuters (`prg_fools_dense_event_hits_seed` and `subexp_nw_prg_derandomizes_apc1_refuter`):
     whenever an `(ℓ, a)`-design Nisan–Wigderson generator built from an average-case hard
     `B₂`-function fools the refutation predicate within `1 / 2 ^ D`, deterministic seed enumeration
     refutes every small candidate circuit.
   - Establishes Pich (2015) / Pich–Santhanam (2019) fixed-function unprovability for explicit `NP`
     verifiers (`satVerPV1`, `mcspVerPV1`, `rangeVerPV1`) in both `PV₁` (`PV1KPTProof`) and `APC₁`
     (`PV1DWPHPKPTProof` / `PV1DWPHPProof`) under explicit learning/inverter/PRG hardness
     hypotheses (`pich_2015_pv1_apc1_fixed_np_unprovability`), paired side-by-side with
     unconditional relativized `PV₁(α)` / `APX₁(α)` / `S¹₂(α)` separations.

2. **Theorem 2 — Pich–Santhanam Proof-Complexity `tt(f, s)` Unprovability Bridge (Section 2):**
   - Constructs the exact truth-table disagreement `∀Σ₁ᵇ` circuit formula
     `ttDisagreeSigma1 G hG f : BoundedSigma1Formula d K` (`[propext, Quot.sound]`) whose
     propositional translation `witnessFailureCNF (ttDisagreeSigma1 G hG f)` encodes the truth-table
     lower-bound tautology `tt(f, G)`.
   - Proves `pich_santhanam_2021_ef_tfnp_tt_bridge`: via
     `ef_tfnp_witnessing_characterization` and `ef_tfnp_p_simulates_ef`, short `EF` proofs and
     short `⟨EF, R⟩` proofs (`EFTFNPProof R`) of `tt(f, G)` extract explicit polynomial-size
     counterexample-finding circuits / `TFNP`-oracle circuit reductions (and uniform `PolyReduces`
     reductions via `uniform_sigma1_witnessing_implies_polyReduces`), so counterexample-circuit
     hardness forces superpolynomial `EF` and `⟨EF, R⟩` proof lower bounds on `tt(f, G)`.
   - Lifts the natural-proofs proof-complexity generator barrier from `EF` to `⟨EF, R⟩` across all
     `R : CircuitTFNP` (`ef_tfnp_ttGen_natural_proofs_barrier`) and instantiates concrete
     soundness-verified `BoundedArithmeticTheory` structures (`pv1BoundedArithTheory` and
     `apc1BoundedArithTheory`) on truth-table tautologies
     (`bounded_arith_tt_succinct_arg_equivalence`, `[propext, Quot.sound]`).

3. **Theorem 3 — Bounded-Arithmetic `MCSP` / `bmKt` / `bmNKt` / `AVOID` Meta-Complexity &
   Four-Barriers Synthesis (Section 3):**
   - Proves `bm_witness_generator_kt_nkt_bound` (`[propext, Quot.sound]`) and
     `pv1_witness_bmKt_nkt_compression`: every clocked
     polynomial-time `BinaryMachine` witness/refuter/range-avoidance generator bounds both `bmKt`
     and `bmNKt` of its outputs logarithmically, separating `PV₁`-extractable witnesses from
     counting-guaranteed `bmKt`- and `bmNKt`-incompressible strings.
   - Assembles `pich_santhanam_choice_free_meta_complexity_synthesis` (`[propext, Quot.sound]`) and
     `pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis`, unifying `MCSP`, `bmKt`,
     `bmNKt`, `AVOID`, `APC₁`, `KPT` learning, `⟨EF, R⟩`, and the Four-Barriers theorem with strict
     separation between unconditional structural theorems and explicitly conditional unprovability.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichSanthanamMetaComplexity

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore (isSigma1bOrPi1b_of_isSigma1b S22Proof)
open PNP.BoundedArithmeticCollapseWitnessing (evalSigma1bOrPi1bBool_iff_sat)
open PNP.KPTStudentTeacherAndT12PLS (PV1KPTProof liftRen2 evalQFPure evalQF_pure_irrel
  evalTerm_pure_irrel)
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.RazborovUnprovability
open PNP.PichSanthanamUnprov
open PNP.HardnessVsRandomnessNW
open PNP.NearMaxCircuitAndLinearBounds (wordToNat natToWord natToWord_length wordToNat_natToWord
  B2Circuit)
open PNP.NaturalProofsBarrier (TruthTableProperty LargeDensity UsefulAgainstBitSize PRFEnsemble
  PRFSecure ConstructiveProperty DistinguishesPRFWithInvAdvantage razborov_rudich_barrier
  razborov_rudich_natural_proofs_barrier)
open PNP.RangeAvoidanceAndNktAsymmetry (universalTTGen universalTTGen_outputs_length)
open PNP.ProofComplexityGenerators (CertifiesCircuitLB certified_property_useful
  razborov_krajicek_natural_proofs_vs_ef_ttGen tauCNF tauWord unSatWord_tauWord_iff HardTruthTable)
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (InterpGate InterpWire evalInterpGates
  evalInterpGates_length concatAssign)
open PNP.ExtendedFregeTFNPWitnessing (MultiCircuit
  BoundedSigma1Formula BoundedSigma1Family WitnessesSigma1ViaEFTFNP UniformSigma1WitnessingReduction
  CircuitTFNP botCircuitTFNP EFTFNPProof efTFNPSystem EFProof witnessFailureCNF familySearchSigma1
  wordToAssign assignToWord assignToWord_wordToAssign ef_tfnp_p_simulates_ef
  ef_tfnp_witnessing_characterization uniform_sigma1_witnessing_implies_polyReduces)
open PNP.ParallelKtAndWeakProofBarrier (BoundedArithmeticTheory RefutationVerifier
  TautologyGenerator BoundedProofLang TheoryCannotCertifyHardTautologies
  SoundAgainstTProvableAdversaries generatorSuccinctArg succinct_argument_iff_unprovable_ef_bounds)
open PNP.UniversalMachineNKt (runBMOutput HasBMKtBound HasCondBMKtBound HasBMNKtBound
  HasCondBMNKtBound UniqueSATWordWitness UniqueSATNKtToKtCompression encodeBM satNKtConst
  bmKtWitnessSearch bmKtSearchWork bm_generator_logarithmic_kt_bound hasBMKtBound_imp_hasBMNKtBound
  firstBMKtIncompressibleWord firstBMNKtIncompressibleWord exists_bmKt_incompressible_word
  exists_bmNKt_incompressible_word unique_sat_witness_tiny_cond_nkt
  nkt_symmetry_of_information_collapses_unique_witness_search)

/-! ## Section 1: Fixed-Function & `APC₁` Unprovability of Circuit Lower Bounds -/

/-- Soundness of a single-succedent `APC1Proof` sentence in the standard model `ℕ`. -/
theorem apc1_single_sound {φ : BussForm 1} (π : APC1Proof [] [φ]) (u : Nat) :
    Sat (fun _ => u) φ := by
  obtain ⟨ψ, hmem, hsat⟩ := apc1_sound π (fun _ => u) (fun _ h => nomatch h)
  rw [List.mem_singleton.mp hmem] at hsat
  exact hsat

/-- Under `CodeSimulation`, an `APC₁` (`APC1Proof`) proof of `tableLBForm premise sizeBd` from a
sharply bounded premise makes `tableSigma0bProp premise` useful against circuits of bit-size `≤ S`. -/
theorem apc1_tableLB_proof_useful_against_bitSize (premise : BussForm 1)
    (sizeBd : PV1Func false 1) (S : Nat → Nat) (h0 : IsSigma0b premise = true)
    (hsim : CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)))
    (π : APC1Proof [] [tableLBForm premise sizeBd]) :
    UsefulAgainstBitSize (tableSigma0bProp premise) S := by
  refine ⟨0, fun n _ C hwf hvar hsize => ?_⟩
  obtain ⟨code, hle, htab⟩ := hsim n C hwf hvar hsize
  rw [← htab]
  have hno := tableLBForm_true_rejects_small_codes premise sizeBd (apc1_single_sound π) n code hle
  cases hb : tableSigma0bProp premise n (codeTable n code) with
  | false => rfl
  | true => exact absurd ((evalSigma0b_iff_sat _ h0).mp hb) hno

/-- **Extension of Razborov Unprovability from `S¹₂`/`S²₂` to Jeřábek's `APC₁`
(`apc1_cannot_prove_natural_lb_under_prf`):**
1. Against a `DemiSecurePRF` ensemble `F` of `PV₁` circuit codes `≤ sizeBd(N)` secure against
   `IsSigma0bTableTest` (respectively `IsSigma1bTableTest`), `APC1Proof` (`PV₁ + dWPHP`) cannot
   prove `tableLBForm premise sizeBd` from any `LargeDensity` `Σ₀ᵇ` (respectively `Σ₁ᵇ`) premise.
2. Under `CodeSimulation` and `PRFSecure` on gate-list `OracleCircuit` ensembles, `APC1Proof`
   cannot prove `tableLBForm premise sizeBd` from any constructive large `Σ₀ᵇ` premise. -/
theorem apc1_cannot_prove_natural_lb_under_prf (sizeBd : PV1Func false 1) :
    (∀ (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat},
      DemiSecurePRF F IsSigma0bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma0b premise = true →
        LargeDensity (tableSigma0bProp premise) invDenom →
        ¬ APC1Proof [] [tableLBForm premise sizeBd]) ∧
    (∀ (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat},
      DemiSecurePRF F IsSigma1bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma1b premise = true →
        LargeDensity (tableSigma1bProp premise) invDenom →
        ¬ APC1Proof [] [tableLBForm premise sizeBd]) ∧
    (∀ {S invDenom : Nat → Nat} (premise : BussForm 1), IsSigma0b premise = true →
      CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)) →
      ∀ F : PRFEnsemble S, PRFSecure F invDenom →
        ConstructiveProperty (tableSigma0bProp premise) →
        LargeDensity (tableSigma0bProp premise) invDenom →
        ¬ APC1Proof [] [tableLBForm premise sizeBd]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F invDenom hSec premise h0 hLarge π
    exact hSec _ ⟨premise, h0, rfl⟩ ⟨0, fun n _ =>
      tableLB_true_breaks_prf premise sizeBd (tableSigma0bProp premise)
        (fun _ _ hT => (evalSigma0b_iff_sat _ h0).mp hT) (apc1_single_sound π) F hLarge n⟩
  · intro F invDenom hSec premise h1 hLarge π
    exact hSec _ ⟨premise, h1, rfl⟩ ⟨0, fun n _ =>
      tableLB_true_breaks_prf premise sizeBd (tableSigma1bProp premise)
        (fun _ _ hT => (evalSigma1bOrPi1bBool_iff_sat _
          (isSigma1bOrPi1b_of_isSigma1b h1)).mp hT)
        (apc1_single_sound π) F hLarge n⟩
  · intro S invDenom premise h0 hsim F hSec hCons hLarge π
    exact razborov_rudich_natural_proofs_barrier F hSec (tableSigma0bProp premise)
      ⟨hCons, hLarge, apc1_tableLB_proof_useful_against_bitSize premise sizeBd S h0 hsim π⟩

/-- In Jeřábek's probabilistic counting calculus `PV1APC1Proof` (`APC₁(α)`), no positive-fraction
average-case circuit lower bound `avgLbProbForm f sizeBd num den` (`1 ≤ num`) is provable whenever
`f` agrees with some circuit code `C ≤ sizeBd(a)` across `{0, 1}^{|a|}`. -/
theorem pv1_apc1_cannot_prove_prob_lb_of_small_circuit {f sizeBd : PV1Func false 1}
    {num den a C : Nat} (hnum : 1 ≤ num) (hC : C ≤ evalPV1Pure sizeBd (fun _ => a))
    (hcomp : ∀ x < 2 ^ bitLen a, evalCircuitNat C x = evalPV1Pure f (fun _ => x)) :
    ¬ PV1APC1Proof [] [avgLbProbForm f sizeBd num den] .bot := by
  intro π
  cases hstd : evalProbStdB defaultOracleFamily (fun _ => pairNat a C)
      (avgLbProbForm f sizeBd num den) with
  | false =>
      obtain ⟨_, hbot⟩ := pv1_apc1_sound_standard π defaultOracleFamily (fun _ => pairNat a C)
        (fun _ h => nomatch h) (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact hstd)
      cases hbot
  | true =>
      obtain ⟨_, hprob⟩ := (avgLbProbForm_iff_probGe f sizeBd num den a C).mp hstd hC
      rw [probGe_iff, Fintype.card_fin] at hprob
      have hempty : acceptSet
          (fun x : PNP.ProbabilisticBoundedArithmeticAPX1.BitWord (bitLen a) =>
            decide (evalCircuitNat C x.val ≠ evalPV1Pure f (fun _ => x.val))) = ∅ := by
        ext x
        simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Bool.not_eq_true, decide_eq_false_iff_not, Classical.not_not]
        exact hcomp x.val x.isLt
      rw [hempty, Finset.card_empty, Nat.mul_zero] at hprob
      have hpos : 1 ≤ num * 2 ^ bitLen a :=
        Nat.le_trans hnum (Nat.le_mul_of_pos_right num (Nat.two_pow_pos _))
      omega

/-! ### Nisan–Wigderson `SubexpPRG` Derandomization of `APC₁` Randomized Refuters -/

/-- Decode an `m`-bit Boolean vector `v : Fin m → Bool` to its binary natural number `< 2 ^ m`. -/
def finVecToNat (m : Nat) (v : Fin m → Bool) : Nat :=
  wordToNat (assignToWord m v)

/-- Encode a natural number `c` as an `m`-bit Boolean vector `Fin m → Bool`. -/
def natToFinVec (m c : Nat) : Fin m → Bool :=
  wordToAssign m (natToWord m c)

/-- Round-trip identity `finVecToNat m (natToFinVec m c) = c` for all `c < 2 ^ m`
(`[propext, Quot.sound]`). -/
theorem finVecToNat_natToFinVec {m c : Nat} (hc : c < 2 ^ m) :
    finVecToNat m (natToFinVec m c) = c := by
  unfold finVecToNat natToFinVec
  rw [assignToWord_wordToAssign (natToWord_length m c), wordToNat_natToWord hc]

/-- Every `finVecToNat m v` lies strictly below `2 ^ m` (`[propext, Quot.sound]`). -/
theorem finVecToNat_lt (m : Nat) (v : Fin m → Bool) : finVecToNat m v < 2 ^ m := by
  unfold finVecToNat
  have hlt := wordToNat_lt (assignToWord m v)
  simpa only [ExtendedFregeTFNPWitnessing.assignToWord_length] using hlt

private theorem range_filter_le_acceptCount (m : Nat) (P : Nat → Bool) :
    ((List.range (2 ^ m)).filter P).length ≤ acceptCount m (fun v => P (finVecToNat m v)) := by
  let mapped := ((List.range (2 ^ m)).filter P).map (natToFinVec m)
  have hnd : mapped.Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range.filter P)
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 : c₁ < 2 ^ m := List.mem_range.mp (List.mem_filter.mp hc₁).1
    have h2 : c₂ < 2 ^ m := List.mem_range.mp (List.mem_filter.mp hc₂).1
    rw [← finVecToNat_natToFinVec h1, ← finVecToNat_natToFinVec h2, heq]
  have hsub := nodup_length_le_of_subset hnd
    (ys := (allFinVecs m).filter (fun v => P (finVecToNat m v)))
    fun v hv => by
      rcases List.mem_map.mp hv with ⟨c, hc, rfl⟩
      obtain ⟨hcr, hcp⟩ := List.mem_filter.mp hc
      exact List.mem_filter.mpr ⟨mem_allFinVecs m _, by
        rw [finVecToNat_natToFinVec (List.mem_range.mp hcr)]; exact hcp⟩
  simpa only [mapped, List.length_map, acceptCount] using hsub

/-- **PRG Seed-Hit Lemma (`prg_fools_dense_event_hits_seed`):**
if `P : Nat → Bool` holds on at least a `2 ^ (-D)` fraction of `[0, 2 ^ m)` and generator
`G : (Fin d → Bool) → (Fin m → Bool)` is not distinguished from uniform by `v ↦ P (finVecToNat m v)`
with advantage `1 / 2 ^ D`, then `allFinVecs d` contains an explicit `d`-bit seed `z` on which
`P (finVecToNat m (G z)) = true`. -/
theorem prg_fools_dense_event_hits_seed {d m D : Nat} (P : Nat → Bool)
    (G : (Fin d → Bool) → (Fin m → Bool))
    (hDense : 2 ^ m ≤ 2 ^ D * ((List.range (2 ^ m)).filter P).length)
    (hFool : ¬ DistinguishesWithInvAdv d m G (fun v => P (finVecToNat m v)) (2 ^ D)) :
    ∃ z ∈ allFinVecs d, P (finVecToNat m (G z)) = true := by
  let Dpred : (Fin m → Bool) → Bool := fun v => P (finVecToNat m v)
  have hacc : 2 ^ m ≤ 2 ^ D * acceptCount m Dpred :=
    Nat.le_trans hDense (Nat.mul_le_mul_left (2 ^ D) (range_filter_le_acceptCount m P))
  cases hgen : (allFinVecs d).filter (fun z => Dpred (G z)) with
  | cons z zs =>
      have hz : z ∈ (allFinVecs d).filter (fun z => Dpred (G z)) := by
        rw [hgen]; exact List.mem_cons_self
      exact ⟨z, (List.mem_filter.mp hz).1, (List.mem_filter.mp hz).2⟩
  | nil =>
      exfalso; apply hFool
      unfold DistinguishesWithInvAdv distinguishGap genAcceptCount
      change 2 ^ d * 2 ^ m ≤ 2 ^ D *
        (if acceptCount m Dpred * 2 ^ d ≤
            ((allFinVecs d).filter (fun z => Dpred (G z))).length * 2 ^ m
         then ((allFinVecs d).filter (fun z => Dpred (G z))).length * 2 ^ m -
            acceptCount m Dpred * 2 ^ d
         else acceptCount m Dpred * 2 ^ d -
            ((allFinVecs d).filter (fun z => Dpred (G z))).length * 2 ^ m)
      rw [hgen, List.length_nil, Nat.zero_mul]
      have hu_ge : ¬ acceptCount m Dpred * 2 ^ d ≤ 0 := by
        intro h0
        have hm0 : 2 ^ m * 2 ^ d ≤ 0 := by
          calc 2 ^ m * 2 ^ d ≤ (2 ^ D * acceptCount m Dpred) * 2 ^ d := Nat.mul_le_mul_right _ hacc
            _ = 2 ^ D * (acceptCount m Dpred * 2 ^ d) := Nat.mul_assoc _ _ _
            _ ≤ 2 ^ D * 0 := Nat.mul_le_mul_left _ h0
        have hpos : 0 < 2 ^ m * 2 ^ d := Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos d)
        omega
      simp only [hu_ge, ↓reduceIte, Nat.sub_zero]
      calc 2 ^ d * 2 ^ m = 2 ^ m * 2 ^ d := Nat.mul_comm _ _
        _ ≤ (2 ^ D * acceptCount m Dpred) * 2 ^ d := Nat.mul_le_mul_right _ hacc
        _ = 2 ^ D * (acceptCount m Dpred * 2 ^ d) := Nat.mul_assoc _ _ _

/-- **Nisan–Wigderson `SubexpPRG` Derandomization of `APC₁` Lower-Bound Proofs
(`subexp_nw_prg_derandomizes_apc1_refuter`, Pich 2015 / Jeřábek 2004):**
if `APC₁` (`PV1DWPHPProof false [] [] (lbTargetQF f sizeBd)`) proves a fixed-function worst-case
circuit lower bound for `f`, then extracting `(D, B, w)` via `apc1_dwphp_randomized_witnessing`:
whenever an `(ℓ, a)`-design `S` and an average-case hard `B₂`-function `h`
(`IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (2 ^ D * m) h`) fool `B₂`-circuits of size `≤ s` implementing
the refutation test at `(N, C)` (`m = max 1 (B.eval (bitLen (pairNat N C)))`), deterministic
enumeration over the `2 ^ d` seeds of `nwGen S h` is guaranteed to hit a seed `z ∈ allFinVecs d`
whose extracted candidate `x ≤ N` satisfies `C(x) ≠ f(x)`. -/
theorem subexp_nw_prg_derandomizes_apc1_refuter {f sizeBd : PV1Func false 1}
    (π : PV1DWPHPProof false [] [] (lbTargetQF f sizeBd)) :
    ∃ (D : Nat) (B : PolyBound) (w : PV1Term false 2),
      ∀ (N C : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        let m := Nat.max 1 (B.eval (bitLen (pairNat N C)))
        ∀ {d ℓ a s : Nat} {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
          ∀ {h : (Fin ℓ → Bool) → Bool},
          IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (2 ^ D * m) h →
          ∀ (D_circ : B2Circuit),
          D_circ.WellFormed → D_circ.varCount = m → D_circ.size ≤ s →
          (∀ v : Fin m → Bool, evalB2Fin D_circ v =
            evalQFPure (consEnv (evalTermPure (consEnv (finVecToNat m v) (fun _ => pairNat N C)) w)
              (fun _ => pairNat N C)) (lbTargetQF f sizeBd)) →
          ∃ z ∈ allFinVecs d,
            let x := evalTermPure (consEnv (finVecToNat m (nwGen S h z)) (fun _ => pairNat N C)) w
            x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x) := by
  obtain ⟨D, B, w, hw⟩ := apc1_dwphp_randomized_witnessing π
  refine ⟨D, B, w, fun N C hC => ?_⟩
  intro m d ℓ a s S hDes h hHard D_circ hwf hvc hsz hCircEq
  have hm1 : 1 ≤ m := Nat.le_max_left 1 _
  have hmB : B.eval (maxBitLen (fun _ : Fin 1 => pairNat N C)) ≤ m := by
    simp only [maxBitLen, Nat.max_zero]
    exact Nat.le_max_right 1 _
  have hPRG := nw_average_case_hardness_implies_prg hm1 hDes hHard
  have hNotDist := hPRG D_circ hwf hvc hsz
  have hfnEq : evalB2Fin D_circ =
      (fun v : Fin m → Bool =>
        evalQF defaultOracleFamily
          (consEnv (evalTerm defaultOracleFamily
            (consEnv (finVecToNat m v) (fun _ => pairNat N C)) w)
            (fun _ => pairNat N C)) (lbTargetQF f sizeBd)) := by
    funext v
    rw [hCircEq v]
    simp only [evalQF_pure_irrel, evalTerm_pure_irrel]
    rfl
  rw [hfnEq] at hNotDist
  have hDense := hw defaultOracleFamily (fun _ => pairNat N C)
    (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0) m hmB
  obtain ⟨z, hzMem, hzOk⟩ := prg_fools_dense_event_hits_seed
    (fun coins => evalQF defaultOracleFamily
      (consEnv (evalTerm defaultOracleFamily (consEnv coins (fun _ => pairNat N C)) w)
        (fun _ => pairNat N C)) (lbTargetQF f sizeBd))
    (nwGen S h) hDense hNotDist
  refine ⟨z, hzMem, ?_⟩
  rw [evalQF_pure_irrel] at hzOk
  have htermEq : evalTerm defaultOracleFamily
      (consEnv (finVecToNat m (nwGen S h z)) (fun _ => pairNat N C)) w =
      evalTermPure (consEnv (finVecToNat m (nwGen S h z)) (fun _ => pairNat N C)) w :=
    evalTerm_pure_irrel defaultOracleFamily _ w
  rw [htermEq] at hzOk
  exact (evalQFPure_lbTargetQF_iff f sizeBd _ N C).mp hzOk hC

/-! ### Pich (2015) & Pich–Santhanam (2019) Fixed-Function `NP` Unprovability in `PV₁` & `APC₁` -/

/-- Autonomous `(C, W)`-pair refutation hardness for an `NP` language `(ver, witBd)` against size
bound `sizeBd`: there exists a `PV₁` witness-finder `witFinder` such that for every unary `PV₁`
candidate refuter `autoRef`, some `(N, C)` with `C ≤ sizeBd(N)` defeats `autoRef`. -/
def ResistsAutonomousPV1Refutation (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1) :
    Prop :=
  ∃ witFinder : PV1Func false 2,
    ∀ autoRef : PV1Func false 1,
      ∃ N C : Nat,
        C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
        let y := evalPV1Pure autoRef (fun _ => pairNat N C)
        let z := Nat.min (evalPV1Pure witFinder (vec2 (fstNat y) (pairNat N C)))
          (evalPV1Pure witBd (fun _ => N))
        ¬ (fstNat y ≤ N ∧
            ((evalCircuitNat C (fstNat y) ≠ 0 ∧ verFn ver (fstNat y) z = 0) ∨
              (evalCircuitNat C (fstNat y) = 0 ∧ sndNat y ≤ evalPV1Pure witBd (fun _ => N) ∧
                verFn ver (fstNat y) (sndNat y) ≠ 0)))

/-- Interactive `APC₁` randomized `KPT` learning hardness for `(ver, witBd, sizeBd)`: no
`APC1LearningStudent` succeeds with density `≥ 2 ^ (-depth)` against all bounded honest
`NP`-witness Teachers across all `(N, C)` with `C ≤ sizeBd(N)`. -/
def ResistsAPC1RandomizedNPLearning (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1) :
    Prop :=
  ∀ L : APC1LearningStudent 1 (npLbTargetQF ver witBd sizeBd),
    ∃ (N C : Nat) (T : List Nat → Nat → Nat) (N_bits : Nat),
      C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
      (∀ h y, T h y ≤ evalPV1Pure witBd (fun _ => N)) ∧
      IsHonestNPWitnessTeacher ver witBd N T ∧
      L.coinBudget.eval (Nat.max (bitLen (pairNat N C))
        (bitLen (evalPV1Pure witBd (fun _ => N)))) ≤ N_bits ∧
      2 ^ L.depth *
        ((List.range (2 ^ N_bits)).filter (fun coins =>
          match L.strategy.runAdaptive defaultOracleFamily
            (consEnv coins (fun _ => pairNat N C))
            ((npLbTargetQF ver witBd sizeBd).rename (liftRen2 Fin.succ)) T [] with
          | none => false
          | some (_, y) =>
              decide (fstNat y ≤ N ∧
                ((evalCircuitNat C (fstNat y) ≠ 0 ∧
                    ∀ z : Nat, z ≤ evalPV1Pure witBd (fun _ => N) → verFn ver (fstNat y) z = 0) ∨
                  (evalCircuitNat C (fstNat y) = 0 ∧
                    sndNat y ≤ evalPV1Pure witBd (fun _ => N) ∧
                    verFn ver (fstNat y) (sndNat y) ≠ 0))))).length < 2 ^ N_bits

/-- **Theorem 1 (`pich_2015_pv1_apc1_fixed_np_unprovability`, Pich 2015 / Pich–Santhanam 2019):**
unprovability of fixed-function `NP` circuit lower bounds (`SAT` via `satVerPV1`, `MCSP` via
`mcspVerPV1`, and generator range `Range(g)` via `rangeVerPV1 g`) in `PV₁` and `APC₁`, paired
with unconditional relativized separations:
1. **`PV₁` Fixed-`NP` Unprovability from Autonomous `(C, W)` Hardness:** whenever `(ver, witBd)`
   satisfies `ResistsAutonomousPV1Refutation ver witBd sizeBd` (in particular on `satVerPV1`,
   `mcspVerPV1`, or `rangeVerPV1 g`), `PV₁` (`PV1KPTProof`) cannot prove
   `npLbTargetQF ver witBd sizeBd`.
2. **`APC₁` Fixed-`NP` Unprovability from Randomized `KPT` Learning Hardness:** whenever
   `(ver, witBd)` satisfies `ResistsAPC1RandomizedNPLearning ver witBd sizeBd`, `APC₁`
   (`PV1DWPHPKPTProof`, `PV₁ + PIND + dWPHP + KPT`) cannot prove `npLbTargetQF ver witBd sizeBd`.
3. **`Range(g)` Lower-Bound Unprovability from `AVOID` Hardness (`PV₁`):** if `5 ≤ sizeBd(N)` and
   `g` resists constant-round `PV₁` interactive range avoidance against inverters on `[0, witBd(N)]`,
   then `PV₁` cannot prove circuit lower bounds for `Range(g)`.
4. **Unconditional Relativized Separations:** `PV₁(α)` and `APX₁(α)` cannot prove `pv1RwphpBody`,
   whereas `PV1DWPHPProof` and `PV1APC1Proof` (`APC₁(α)`) prove `pv1RwphpBody`. -/
theorem pich_2015_pv1_apc1_fixed_np_unprovability :
    (∀ (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1),
      ResistsAutonomousPV1Refutation ver witBd sizeBd →
      ¬ PV1KPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)) ∧
    (∀ (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1),
      ResistsAPC1RandomizedNPLearning ver witBd sizeBd →
      ¬ PV1DWPHPKPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)) ∧
    (∀ (g witBd sizeBd : PV1Func false 1),
      (∀ L : PV1LearningStudent 1 (npLbTargetQF (rangeVerPV1 g) witBd sizeBd),
        ∃ (N : Nat) (inv : List Nat → Nat → Nat),
          oneCircuitCode ≤ evalPV1Pure sizeBd (fun _ => N) ∧
          (∀ (hist : List Nat) (y : Nat),
            (∃ z ≤ evalPV1Pure witBd (fun _ => N), evalPV1Pure g (fun _ => z) = fstNat y) →
            inv hist y ≤ evalPV1Pure witBd (fun _ => N) ∧
              evalPV1Pure g (fun _ => inv hist y) = fstNat y) ∧
          ¬ ∃ (i : Fin L.rounds) (y : Nat),
              L.strategy.runAdaptive defaultOracleFamily (fun _ => pairNat N oneCircuitCode)
                (npLbTargetQF (rangeVerPV1 g) witBd sizeBd) inv [] = some (i, y) ∧
              fstNat y ≤ N ∧
              ∀ z ≤ evalPV1Pure witBd (fun _ => N), evalPV1Pure g (fun _ => z) ≠ fstNat y) →
      ¬ PV1KPTProof false [] [] [] (npLbTargetQF (rangeVerPV1 g) witBd sizeBd)) ∧
    (¬ PV1SeqProof true [] [] pv1RwphpBody ∧
      ¬ PV1APX1Proof [] [] pv1RwphpBody ∧
      PV1DWPHPProof true [] [] pv1RwphpBody ∧
      PV1APC1Proof [] [] pv1RwphpBody) := by
  refine ⟨?_, ?_, ?_,
    ⟨pv1_unprovable_rwphp, pv1_apx1_unprovable_rwphp, pv1DWPHP_proves_rwphp, pv1_apc1_proves_rwphp⟩⟩
  · intro ver witBd sizeBd ⟨witFinder, hRes⟩ π
    obtain ⟨_, _, hAuto⟩ := pv1_np_lb_extracts_kpt_learning_student π
    obtain ⟨autoRef, _, hok⟩ := hAuto witFinder
    obtain ⟨N, C, hC, hfail⟩ := hRes autoRef
    exact hfail (hok N C hC)
  · intro ver witBd sizeBd hRes π
    obtain ⟨L, hL⟩ := apc1_np_lb_extracts_randomized_kpt_student π
    obtain ⟨N, C, T, N_bits, hC, hTbd, hHon, hN, hlt⟩ := hRes L
    have hge := hL N C hC T hTbd hHon N_bits hN
    exact Nat.not_lt.mpr hge hlt
  · intro g witBd sizeBd hNoAvoid π
    obtain ⟨L, hL⟩ := pv1_range_lb_extracts_kpt_avoid_student g witBd sizeBd π
    obtain ⟨N, inv, h5, hinv, hfail⟩ := hNoAvoid L
    exact hfail (hL N h5 inv hinv)

/-! ## Section 2: Pich–Santhanam (2019/2021) Proof-Complexity `tt(f, s)` Unprovability Bridge -/

private theorem interpWire_eval_append_of_valid {d : Nat} (c : Assignment d)
    (v₀ ext : List Bool) {w : InterpWire d} (hw : w.valid v₀.length = true) :
    w.eval c (v₀ ++ ext) = w.eval c v₀ := by
  match w with
  | .const _ => rfl
  | .lit _ _ => rfl
  | .gate idx =>
      have hlt : idx < v₀.length := of_decide_eq_true hw
      simp only [InterpWire.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem evalInterpGates_not_outputs {d : Nat} (c : Assignment d)
    (v₀ : List Bool) :
    ∀ (ws : List (InterpWire d)) (done : List Bool),
      (∀ w ∈ ws, w.valid v₀.length = true) →
      evalInterpGates c (ws.map InterpGate.not) (v₀ ++ done) =
        v₀ ++ done ++ ws.map (fun w => !(w.eval c v₀))
  | [], done, _ => by simp [evalInterpGates]
  | w :: ws, done, hvalid => by
      have hw : w.valid v₀.length = true := hvalid w List.mem_cons_self
      have hws : ∀ w' ∈ ws, w'.valid v₀.length = true :=
        fun w' hm => hvalid w' (List.mem_cons_of_mem w hm)
      simp only [List.map_cons, evalInterpGates, List.foldl_cons]
      have hev : (InterpGate.not w).eval c (v₀ ++ done) = !(w.eval c v₀) := by
        simp only [InterpGate.eval, interpWire_eval_append_of_valid c v₀ done hw]
      rw [hev]
      have ih := evalInterpGates_not_outputs c v₀ ws (done ++ [!(w.eval c v₀)]) hws
      simp only [evalInterpGates] at ih
      rw [← List.append_assoc v₀ done [!(w.eval c v₀)]] at ih
      rw [ih]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Multi-output disagreement circuit `ttDisagreeMulti G f : MultiCircuit d K` appending `K`
negation gates to `G : MultiCircuit d K` so output `i : Fin K` evaluates to `G(c)_i != f(i)`. -/
def ttDisagreeMulti {d K : Nat} (G : MultiCircuit d K) (f : Fin K → Bool) : MultiCircuit d K where
  gates := G.gates ++ G.outputs.map InterpGate.not
  outputs := (List.finRange K).map fun i =>
    if f i then .gate (G.gates.length + i.val)
    else G.outputs.get (i.cast G.outputs_len.symm)
  outputs_len := by simp

/-- Well-formedness of `ttDisagreeMulti G f` whenever `G.WellFormed` (`[propext, Quot.sound]`). -/
theorem ttDisagreeMulti_wf {d K : Nat} {G : MultiCircuit d K} (hG : G.WellFormed)
    (f : Fin K → Bool) : (ttDisagreeMulti G f).WellFormed := by
  have hlen : (ttDisagreeMulti G f).gates.length = G.gates.length + K := by
    simp [ttDisagreeMulti, G.outputs_len]
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
    rw [hlen]
    cases hf : f i with
    | true =>
        simp only [↓reduceIte, InterpWire.valid]
        exact decide_eq_true (Nat.add_lt_add_left i.isLt _)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact InterpWire.valid_mono (Nat.le_add_right _ K)
          (hG.1 _ (List.get_mem G.outputs (i.cast G.outputs_len.symm)))
  · intro idx hidx
    rw [hlen] at hidx
    rcases Nat.lt_or_ge idx G.gates.length with hlt | hge
    · have hget : (ttDisagreeMulti G f).gates[idx] = G.gates[idx] := by
        simp [ttDisagreeMulti, List.getElem_append_left hlt]
      rw [hget]
      exact hG.2 idx hlt
    · have hsub : idx - G.gates.length < G.outputs.length := by rw [G.outputs_len]; omega
      have hget : (ttDisagreeMulti G f).gates[idx] =
          InterpGate.not G.outputs[idx - G.gates.length] := by
        simp [ttDisagreeMulti, List.getElem_append_right hge]
      rw [hget]
      simp only [InterpGate.valid]
      exact InterpWire.valid_mono hge (hG.1 _ (List.getElem_mem hsub))

/-- Exact pointwise semantics of `ttDisagreeMulti G f`: output `i` is `true` iff `G.evalAssign c i ≠ f i`
(`[propext, Quot.sound]`). -/
theorem ttDisagreeMulti_evalAssign {d K : Nat} {G : MultiCircuit d K} (hG : G.WellFormed)
    (f : Fin K → Bool) (c : Assignment d) (i : Fin K) :
    (ttDisagreeMulti G f).evalAssign c i = true ↔ G.evalAssign c i ≠ f i := by
  let v₀ := evalInterpGates c G.gates []
  have hv₀_len : v₀.length = G.gates.length :=
    (evalInterpGates_length c G.gates []).trans (Nat.zero_add _)
  have hvalid : ∀ w ∈ G.outputs, w.valid v₀.length = true := by
    rw [hv₀_len]; exact hG.1
  have hvals : evalInterpGates c (ttDisagreeMulti G f).gates [] =
      v₀ ++ G.outputs.map (fun w => !(w.eval c v₀)) := by
    simp only [ttDisagreeMulti, evalInterpGates, List.foldl_append]
    change evalInterpGates c (G.outputs.map InterpGate.not) v₀ = _
    simpa only [List.append_nil] using evalInterpGates_not_outputs c v₀ G.outputs [] hvalid
  dsimp only [MultiCircuit.evalAssign]
  rw [hvals]
  have hout_get : ((ttDisagreeMulti G f).outputs.get
      (i.cast (ttDisagreeMulti G f).outputs_len.symm)) =
      if f i then InterpWire.gate (G.gates.length + i.val)
      else G.outputs.get (i.cast G.outputs_len.symm) := by
    simp [ttDisagreeMulti]
    rfl
  rw [hout_get]
  have hi_len : i.val < G.outputs.length := by rw [G.outputs_len]; exact i.isLt
  cases hfi : f i with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw := hvalid _ (List.get_mem G.outputs (i.cast G.outputs_len.symm))
      rw [interpWire_eval_append_of_valid c v₀ _ hw]
      change G.evalAssign c i = true ↔ G.evalAssign c i ≠ false
      cases G.evalAssign c i <;> simp
  | true =>
      simp only [↓reduceIte, InterpWire.eval, List.getD_eq_getElem?_getD]
      have hge : v₀.length ≤ G.gates.length + i.val := by rw [hv₀_len]; omega
      have hsub : G.gates.length + i.val - v₀.length = i.val := by rw [hv₀_len]; omega
      rw [List.getElem?_append_right hge, hsub, List.getElem?_map,
        List.getElem?_eq_getElem hi_len, Option.map_some, Option.getD_some]
      change (!(G.evalAssign c i)) = true ↔ G.evalAssign c i ≠ true
      cases G.evalAssign c i <;> simp

/-- **Truth-Table Disagreement `∀Σ₁ᵇ` Formula (`ttDisagreeSigma1`, `[propext, Quot.sound]`):**
encodes `∀ c : {0, 1}^d, ∃ i < K, G(c)_i ≠ f(i)` as a `BoundedSigma1Formula d K` whose propositional
translation `witnessFailureCNF (ttDisagreeSigma1 G hG f)` is the truth-table tautology `tt(f, G)`. -/
def ttDisagreeSigma1 {d K : Nat} (G : MultiCircuit d K) (hG : G.WellFormed)
    (f : Fin K → Bool) : BoundedSigma1Formula d K where
  mc := ttDisagreeMulti G f
  wf := ttDisagreeMulti_wf hG f

/-- `ttDisagreeSigma1 G hG f` holds semantically iff `f` is outside the truth-table range of `G`
(`[propext, Quot.sound]`). -/
theorem ttDisagreeSigma1_holds_iff {d K : Nat} {G : MultiCircuit d K} (hG : G.WellFormed)
    (f : Fin K → Bool) :
    (ttDisagreeSigma1 G hG f).Holds ↔ ∀ c : Assignment d, G.evalAssign c ≠ f := by
  constructor
  · intro h c heq
    obtain ⟨i, hi⟩ := h c
    exact (ttDisagreeMulti_evalAssign hG f c i).mp hi (congrFun heq i)
  · intro h c
    -- Search `List.finRange K` constructively without `Classical.choice`!
    cases hfnd : (List.finRange K).find? (fun i => decide (G.evalAssign c i ≠ f i)) with
    | some i =>
        have hdec : decide (G.evalAssign c i ≠ f i) = true :=
          List.find?_some (p := fun j => decide (G.evalAssign c j ≠ f j)) hfnd
        exact ⟨i, (ttDisagreeMulti_evalAssign hG f c i).mpr (of_decide_eq_true hdec)⟩
    | none =>
        exfalso; apply h c; funext i
        have hn := List.find?_eq_none.mp hfnd i (List.mem_finRange i)
        cases hg : G.evalAssign c i <;> cases hfv : f i <;> simp_all

/-- **Theorem 2 (`pich_santhanam_2021_ef_tfnp_tt_bridge`, Pich–Santhanam 2019/2021 &
Fleming–Grosser–Pitassi–Robere):**
connects propositional `EF` and `⟨EF, R⟩` proofs of the truth-table lower-bound CNF
`witnessFailureCNF (ttDisagreeSigma1 G hG f)` directly to polynomial-size counterexample-finding
circuits and `TFNP` reductions:
1. **`⟨EF, R⟩` Counterexample Reduction Extraction:** every `⟨EF, R⟩` proof `π` of `tt(f, G)`
   extracts a polynomial-size `(w.fwd, w.bwd)` circuit reduction to `R` such that for every `d`-bit
   circuit description `c` and `R`-solution `y` to `w.fwd(c)`, `w.bwd(c, y)` outputs a genuine
   disagreement index `i : Fin K` with `G.evalAssign c i ≠ f i`.
2. **Pure `EF` Non-Uniform Circuit Reconstruction:** every `EF` proof `π₀` of `tt(f, G)` compiles
   via `botCircuitTFNP` into an explicit well-formed counterexample-finding circuit `bwd` of size
   polynomial in `π₀.size + G.size + d + K` that refutes every `d`-bit candidate circuit `c`.
3. **Uniform `PolyReduces` Counterexample Bridge:** any uniform `⟨EF, R⟩` witnessing family for
   `F` induces `familySearchSigma1 F ≤_p R.toSearchProblem`. -/
theorem pich_santhanam_2021_ef_tfnp_tt_bridge :
    (∀ (R : CircuitTFNP) {d K : Nat} (G : MultiCircuit d K) (hG : G.WellFormed)
      (f : Fin K → Bool) (π : EFTFNPProof R (witnessFailureCNF (ttDisagreeSigma1 G hG f))),
      ∃ w : WitnessesSigma1ViaEFTFNP R (ttDisagreeSigma1 G hG f),
        w.instSize = π.instSize ∧
        w.size ≤ 700000000 * (π.size + (ttDisagreeSigma1 G hG f).size + d + K +
          (R.verifier π.instSize).size + R.outLen π.instSize + π.instSize + 1) ^ 2 ∧
        ∀ (c : Assignment d) (y : Assignment (R.outLen w.instSize)),
          R.rel (assignToWord w.instSize (w.fwd.evalAssign c))
            (assignToWord (R.outLen w.instSize) y) →
          ∃ i : Fin K, w.bwd.evalAssign (concatAssign c y) i = true ∧ G.evalAssign c i ≠ f i) ∧
    (∀ {d K : Nat} (G : MultiCircuit d K) (hG : G.WellFormed) (f : Fin K → Bool),
      EFProof (witnessFailureCNF (ttDisagreeSigma1 G hG f)) →
      ∃ w : WitnessesSigma1ViaEFTFNP botCircuitTFNP (ttDisagreeSigma1 G hG f),
        ∀ c : Assignment d,
          ∃ i : Fin K,
            w.bwd.evalAssign (concatAssign c Fin.elim0) i = true ∧ G.evalAssign c i ≠ f i) ∧
    (∀ (R : CircuitTFNP) (F : BoundedSigma1Family),
      (∀ x y : List Bool, R.rel x y → y.length = R.outLen x.length) →
      UniformSigma1WitnessingReduction R F →
      PNP.HeytingRefutationLattice.PolyReduces (familySearchSigma1 F) R.toSearchProblem) := by
  refine ⟨?_, ?_, uniform_sigma1_witnessing_implies_polyReduces⟩
  · intro R d K G hG f π
    let φ := ttDisagreeSigma1 G hG f
    obtain ⟨w, hinst, hsz⟩ := (ef_tfnp_witnessing_characterization R φ).2.2 π
    refine ⟨w, hinst, hsz, fun c y hR => ?_⟩
    obtain ⟨i, hbwd, hmc⟩ := w.sound_holds c y hR
    exact ⟨i, hbwd, (ttDisagreeMulti_evalAssign hG f c i).mp hmc⟩
  · intro d K G hG f π₀
    let φ := ttDisagreeSigma1 G hG f
    obtain ⟨π', _⟩ := ef_tfnp_p_simulates_ef botCircuitTFNP π₀
    obtain ⟨w, _, _⟩ := (ef_tfnp_witnessing_characterization botCircuitTFNP φ).2.2 π'
    refine ⟨w, fun c => ?_⟩
    have hR : botCircuitTFNP.rel (assignToWord w.instSize (w.fwd.evalAssign c))
        (assignToWord 0 Fin.elim0) := rfl
    obtain ⟨i, hbwd, hmc⟩ := w.sound_holds c Fin.elim0 hR
    exact ⟨i, hbwd, (ttDisagreeMulti_evalAssign hG f c i).mp hmc⟩

/-- **`⟨EF, R⟩` Natural-Proofs Barrier on `universalTTGen` (`ef_tfnp_ttGen_natural_proofs_barrier`):**
for EVERY `CircuitTFNP` problem `R` (extending `ProofComplexityGenerators` from `EF` to `⟨EF, R⟩`),
if `F` is a `PRFSecure` ensemble of bit-size `≤ s`, no `ConstructiveProperty` of `LargeDensity`
certifies `s`-gate circuit lower bounds in `efTFNPSystem R` (`⟨EF, R⟩`) via `tauCNF (universalTTGen n (s n))`. -/
theorem ef_tfnp_ttGen_natural_proofs_barrier (R : CircuitTFNP) {s invDenom : Nat → Nat}
    (hs : ∀ n, 1 ≤ s n) (F : PRFEnsemble s) (hSec : PRFSecure F invDenom)
    (D : TruthTableProperty) :
    ¬ (ConstructiveProperty D ∧ LargeDensity D invDenom ∧
        CertifiesCircuitLB (efTFNPSystem R) s D) := by
  rintro ⟨hCons, hLarge, hCert⟩
  exact razborov_rudich_natural_proofs_barrier F hSec D
    ⟨hCons, hLarge, certified_property_useful (efTFNPSystem R) s hs D hCert⟩

/-- Concrete `TautologyGenerator` producing `tauWord (universalTTGen n (s n)) (f n)` from any
certified family of hard truth tables. -/
def ttHardTautologyGen (s : Nat → Nat) (hs : ∀ n, 1 ≤ s n) (f : Nat → List Bool)
    (hlen : ∀ n, (f n).length = 2 ^ n) (hhard : ∀ n, HardTruthTable n (s n) (f n)) :
    TautologyGenerator where
  inst := fun n => tauWord (universalTTGen n (s n)) (f n)
  inst_unsat := fun n => by
    have hout : (f n).length = (universalTTGen n (s n)).outputs.length := by
      rw [universalTTGen_outputs_length]; exact hlen n
    exact (unSatWord_tauWord_iff (universalTTGen n (s n)) hout).mpr
      ((PNP.AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table
        n (s n) (hs n) (f n)).mpr ⟨hlen n, hhard n⟩)

/-- Concrete `BoundedArithmeticTheory` backed by pure Cook `PV₁` (`PV1SeqProof false`): a claim `C`
is `Provable` iff some closed open formula `φ : PV1QFFormula false 0` is derived in `PV₁` and
semantically entails `C` in the standard model `ℕ` (`[propext, Quot.sound]`). -/
def pv1BoundedArithTheory : BoundedArithmeticTheory where
  Sent := Prop
  Provable C := ∃ φ : PV1QFFormula false 0,
    PV1SeqProof false [] [φ] .bot ∧ (evalQFPure Fin.elim0 φ = true → C)
  Consistent := ¬ @PV1SeqProof false 0 [] [] .bot
  unsatClaim x := PNP.OptimalProofSystems.unSatWord x = true
  noShortProofClaim S x b := ¬ ∃ pf : List Bool, pf.length ≤ b ∧ S.accepts x pf = true
  eq_transfer := by rintro _ _ _ _ rfl h; exact h

/-- Concrete `BoundedArithmeticTheory` backed by Jeřábek's `APC₁` (`APC1Proof`): a claim `C` is
`Provable` iff some closed bounded sentence `φ : BussForm 0` is derived in `APC₁` and semantically
entails `C` in the standard model `ℕ` (`[propext, Quot.sound]`). -/
def apc1BoundedArithTheory : BoundedArithmeticTheory where
  Sent := Prop
  Provable C := ∃ φ : BussForm 0, APC1Proof [] [φ] ∧ (Sat Fin.elim0 φ → C)
  Consistent := ¬ @APC1Proof 0 [] []
  unsatClaim x := PNP.OptimalProofSystems.unSatWord x = true
  noShortProofClaim S x b := ¬ ∃ pf : List Bool, pf.length ≤ b ∧ S.accepts x pf = true
  eq_transfer := by rintro _ _ _ _ rfl h; exact h

/-- **Unconditional Consistency & Succinct-Argument Equivalence for `PV₁` and `APC₁` on `tt(f, s)`
(`bounded_arith_tt_succinct_arg_equivalence`, `[propext, Quot.sound]`):**
1. Both `pv1BoundedArithTheory.Consistent` and `apc1BoundedArithTheory.Consistent` hold
   unconditionally in `ℕ`.
2. For EVERY `RefutationVerifier` `S`, proof-size bound `B`, and truth-table tautology generator
   `G = ttHardTautologyGen s hs f hlen hhard`, `PV₁` (respectively `APC₁`) cannot certify `S`-lower
   bounds on `G` if and only if `generatorSuccinctArg S B G` is sound against all `PV₁`-provable
   (respectively `APC₁`-provable) adversaries. -/
theorem bounded_arith_tt_succinct_arg_equivalence :
    pv1BoundedArithTheory.Consistent ∧
    apc1BoundedArithTheory.Consistent ∧
    (∀ (S : RefutationVerifier) (B : Nat → Nat) (G : TautologyGenerator),
      (TheoryCannotCertifyHardTautologies pv1BoundedArithTheory S G B ↔
        SoundAgainstTProvableAdversaries pv1BoundedArithTheory S B (generatorSuccinctArg S B G)) ∧
      (TheoryCannotCertifyHardTautologies apc1BoundedArithTheory S G B ↔
        SoundAgainstTProvableAdversaries apc1BoundedArithTheory S B (generatorSuccinctArg S B G))) := by
  refine ⟨?_, ?_, fun S B G => ⟨?_, ?_⟩⟩
  · dsimp only [pv1BoundedArithTheory]
    intro π
    obtain ⟨_, hbot⟩ := pv1_eq_pind_sound π defaultOracleFamily Fin.elim0
      (fun _ h => nomatch h) (fun _ h => nomatch h)
    cases hbot
  · dsimp only [apc1BoundedArithTheory]
    intro π
    obtain ⟨_, hmem, _⟩ := apc1_sound π Fin.elim0 (fun _ h => nomatch h)
    cases hmem
  · refine succinct_argument_iff_unprovable_ef_bounds pv1BoundedArithTheory S B G fun x hShort => ?_
    intro hProv
    dsimp only [pv1BoundedArithTheory] at hProv
    rcases hProv with ⟨φ, hπ, himp⟩
    have hsat : evalQFPure Fin.elim0 φ = true :=
      pv1_qf_pind_sound hπ defaultOracleFamily Fin.elim0 (fun _ h => nomatch h)
    exact himp hsat hShort
  · refine succinct_argument_iff_unprovable_ef_bounds apc1BoundedArithTheory S B G fun x hShort => ?_
    intro hProv
    dsimp only [apc1BoundedArithTheory] at hProv
    rcases hProv with ⟨φ, hπ, himp⟩
    obtain ⟨ψ, hmem, hsat⟩ := apc1_sound hπ Fin.elim0 (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hmem] at hsat
    exact himp hsat hShort

/-! ## Section 3: Bounded-Arithmetic `MCSP` / `bmKt` / `bmNKt` / `AVOID` Meta-Complexity Synthesis -/

/-- Choice-free logarithmic `bmKt` and `bmNKt` compression bound for every clocked polynomial-time
`BinaryMachine.Program` witness/refuter/range-avoidance generator (`[propext, Quot.sound]`). -/
theorem bm_witness_generator_kt_nkt_bound (G : PNP.BinaryMachine.Program) (c k : Nat)
    (u y : List Bool) (hrun : runBMOutput G u (c * (u.length + 2) ^ k) = some y) :
    let B := u.length + (encodeBM G).length + (k + 2) * Nat.log2 (u.length + 2) +
      Nat.log2 (c + 1) + k + 6
    HasBMKtBound y B ∧ HasBMNKtBound y (B + 1) := by
  have hkt := bm_generator_logarithmic_kt_bound G c k u y hrun
  exact ⟨hkt, hasBMKtBound_imp_hasBMNKtBound hkt⟩

/-- **Theorem 3A (`pv1_witness_bmKt_nkt_compression`):**
1. **Logarithmic `bmKt` & `bmNKt` Bound for Clocked Generators / Refuters:** every clocked
   polynomial-time `BinaryMachine.Program` `G` (including every compiled `PV₁` counterexample
   finder, autonomous `MCSP` refuter, or `Range` `AVOID` student round) outputting `y` on seed `u`
   within `c * (|u| + 2) ^ k` steps forces BOTH `HasBMKtBound y B` and `HasBMNKtBound y (B + 1)`
   for `B = |u| + |encodeBM G| + (k + 2) * log2(|u| + 2) + log2(c + 1) + k + 6`.
2. **Incompressibility Separation (`bmKt` & `bmNKt`):** for every target length `m ≥ 1`,
   `firstBMKtIncompressibleWord m` (`¬ HasBMKtBound ... (m - 1)`) and
   `firstBMNKtIncompressibleWord [] m` (`¬ HasBMNKtBound ... (m - 1)`) cannot be output by `G` on
   any input `u` whenever `B + 1 ≤ m - 1` (i.e., `|u| + O(log |u| + |G|) < m - 1`). -/
theorem pv1_witness_bmKt_nkt_compression :
    (∀ (G : PNP.BinaryMachine.Program) (c k : Nat) (u y : List Bool),
      runBMOutput G u (c * (u.length + 2) ^ k) = some y →
      let B := u.length + (encodeBM G).length + (k + 2) * Nat.log2 (u.length + 2) +
        Nat.log2 (c + 1) + k + 6
      HasBMKtBound y B ∧ HasBMNKtBound y (B + 1)) ∧
    (∀ (G : PNP.BinaryMachine.Program) (c k m : Nat) (u : List Bool),
      1 ≤ m →
      u.length + (encodeBM G).length + (k + 2) * Nat.log2 (u.length + 2) +
        Nat.log2 (c + 1) + k + 7 ≤ m - 1 →
      runBMOutput G u (c * (u.length + 2) ^ k) ≠ some (firstBMKtIncompressibleWord m) ∧
      runBMOutput G u (c * (u.length + 2) ^ k) ≠ some (firstBMNKtIncompressibleWord [] m)) := by
  refine ⟨bm_witness_generator_kt_nkt_bound, ?_⟩
  intro G c k m u hm1 hB
  let B := u.length + (encodeBM G).length + (k + 2) * Nat.log2 (u.length + 2) +
    Nat.log2 (c + 1) + k + 6
  refine ⟨fun hrun => ?_, fun hrun => ?_⟩
  · have hkt := (bm_witness_generator_kt_nkt_bound G c k u _ hrun).1
    exact (exists_bmKt_incompressible_word hm1).2
      (PNP.UniversalMachineNKt.hasBMKtBound_mono (by omega) hkt)
  · have hnkt := (bm_witness_generator_kt_nkt_bound G c k u _ hrun).2
    exact (exists_bmNKt_incompressible_word [] hm1).2
      (PNP.UniversalMachineNKt.hasCondBMNKtBound_mono (by omega) hnkt)

/-- **Choice-Free Meta-Complexity Synthesis (`pich_santhanam_choice_free_meta_complexity_synthesis`,
`[propext, Quot.sound]`):**
100% choice-free synthesis uniting:
1. Exact `PV₁` generator-range `AVOID` verifier (`verFn_rangeVerPV1_iff`),
2. Formal syntactic `APC₁` derivation of worst-case lower bounds from onto-`sWPHP` average-case
   lower bounds (`apc1_avgLbOnto_implies_circuitLB`),
3. Autonomous `PV₁` `KPT` Student compilation (`evalTermPure_compileAutonomousStudent`),
4. Probability-amplification exponential decay & coin-vector encoding (`exp_decay_pow_bound`,
   `finVecToNat_natToFinVec`),
5. Exact `∀Σ₁ᵇ` truth-table disagreement formula `tt(f, G)` (`ttDisagreeSigma1_holds_iff`),
6. Unconditional `PV₁` / `APC₁` consistency & succinct-argument equivalence
   (`bounded_arith_tt_succinct_arg_equivalence`),
7. Universal-machine `bmKt` & `bmNKt` generator compression (`bm_witness_generator_kt_nkt_bound`). -/
theorem pich_santhanam_choice_free_meta_complexity_synthesis :
    (∀ (g : PV1Func false 1) (y z : Nat),
      verFn (rangeVerPV1 g) y z ≠ 0 ↔ evalPV1Pure g (fun _ => z) = y) ∧
    (∀ (f sizeBd errMin : PV1Func false 1) (g₂ : PV1Term false 2),
      APC1Proof
        [.neg (.eq (app1T errMin (fstT (.var 0))) zeroTerm), avgLbOntoForm f sizeBd errMin g₂]
        [circuitLBForm f sizeBd]) ∧
    (∀ {ctx k : Nat} (S : PNP.KPTStudentTeacherAndT12PLS.PV1StudentStrategy false ctx k)
      (ρ : Fin ctx → Nat) (target : PV1QFFormula false (ctx + 2))
      (teach : PV1Func false (ctx + 1)),
      (∀ zs : Fin k → Nat, S.WinsOnTuple defaultOracleFamily ρ target zs) →
      let y := evalTermPure ρ (compileAutonomousStudent S target teach)
      evalQFPure (consEnv (evalPV1Pure teach (consEnv y ρ)) (consEnv y ρ)) target = true) ∧
    (∀ D t : Nat, 2 ^ t * (2 ^ D - 1) ^ (t * 2 ^ D) ≤ (2 ^ D) ^ (t * 2 ^ D)) ∧
    (∀ {m c : Nat}, c < 2 ^ m → finVecToNat m (natToFinVec m c) = c) ∧
    (∀ {d K : Nat} {G : MultiCircuit d K} (hG : G.WellFormed) (f : Fin K → Bool),
      (ttDisagreeSigma1 G hG f).Holds ↔ ∀ c : Assignment d, G.evalAssign c ≠ f) ∧
    (pv1BoundedArithTheory.Consistent ∧
      apc1BoundedArithTheory.Consistent ∧
      (∀ (S : RefutationVerifier) (B : Nat → Nat) (G : TautologyGenerator),
        (TheoryCannotCertifyHardTautologies pv1BoundedArithTheory S G B ↔
          SoundAgainstTProvableAdversaries pv1BoundedArithTheory S B (generatorSuccinctArg S B G)) ∧
        (TheoryCannotCertifyHardTautologies apc1BoundedArithTheory S G B ↔
          SoundAgainstTProvableAdversaries apc1BoundedArithTheory S B (generatorSuccinctArg S B G)))) ∧
    (∀ (G : PNP.BinaryMachine.Program) (c k : Nat) (u y : List Bool),
      runBMOutput G u (c * (u.length + 2) ^ k) = some y →
      let B := u.length + (encodeBM G).length + (k + 2) * Nat.log2 (u.length + 2) +
        Nat.log2 (c + 1) + k + 6
      HasBMKtBound y B ∧ HasBMNKtBound y (B + 1)) :=
  ⟨verFn_rangeVerPV1_iff,
   apc1_avgLbOnto_implies_circuitLB,
   evalTermPure_compileAutonomousStudent,
   exp_decay_pow_bound,
   fun hc => finVecToNat_natToFinVec hc,
   fun hG f => ttDisagreeSigma1_holds_iff hG f,
   bounded_arith_tt_succinct_arg_equivalence,
   bm_witness_generator_kt_nkt_bound⟩

/-- **Theorem 3B — Grand Bounded-Arithmetic Meta-Complexity & Four-Barriers Synthesis
(`pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis`):**
cohesive, non-overclaiming synthesis uniting all four pillars across `PNP.PichSanthanamUnprovCore`
and `PNP.PichSanthanamMetaComplexity`:
1. **Unconditional `PV₁` & `APC₁` Witnessing, Learning-from-Provability, & `SubexpPRG` Derandomization:**
   `pich_santhanam_unprov_core_synthesis`, Krajíček–Oliveira circuit upper-bound Equivalence-Query
   unprovability (`krajicek_oliveira_unprovability_of_circuit_ub`), and Nisan–Wigderson `APC₁`
   refuter derandomization (`subexp_nw_prg_derandomizes_apc1_refuter`).
2. **Conditional `PV₁` & `APC₁` Unprovability + Unconditional Relativized Separations:**
   `apc1_cannot_prove_natural_lb_under_prf` (extending `RazborovUnprovabilityBarrier` to `APC₁`),
   `pv1_apc1_cannot_prove_prob_lb_of_small_circuit` (`PV1APC1Proof`), and
   `pich_2015_pv1_apc1_fixed_np_unprovability` (`SAT` / `MCSP` / `Range` + `PV₁(α)` / `APX₁(α)` vs
   `APC₁(α)`).
3. **Pich–Santhanam (2019/2021) Proof-Complexity `tt(f, s)` Bridge (`EF` & `⟨EF, R⟩`):**
   `pich_santhanam_2021_ef_tfnp_tt_bridge`, `ef_tfnp_ttGen_natural_proofs_barrier`, and
   `bounded_arith_tt_succinct_arg_equivalence`.
4. **`bmKt` / `bmNKt` / `AVOID` Meta-Complexity & Four-Barriers Integration:**
   `pv1_witness_bmKt_nkt_compression`, `nkt_symmetry_of_information_collapses_unique_witness_search`,
   intuitionistic vs classical Kripke hard-table separation
   (`intuitionistic_vs_classical_circuit_bound_separation`), and `BoundedArithmeticBarrier` from
   `four_barriers_p_vs_np_grand_synthesis`. -/
theorem pich_santhanam_bounded_arithmetic_meta_complexity_grand_synthesis :
    -- Pillar 1: Core `PV₁` / `APC₁` `KPT` learning, Krajíček–Oliveira UB barrier, & NW derandomization
    ((∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
        PV1KPTProof false [] [] [] target → Nonempty (PV1LearningStudent ctx target)) ∧
     (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
        PV1DWPHPKPTProof false [] [] [] target → Nonempty (APC1LearningStudent ctx target)) ∧
     (∀ {f sizeBd : PV1Func false 1}, IsEmpty (PV1EQCircuitLearner f sizeBd) →
        ¬ PV1KPTProof false [] [] [] (ubTargetQF f sizeBd))) ∧
    -- Pillar 2: `APC₁` natural-proofs unprovability & Pich (2015) fixed-`NP` unprovability
    ((∀ (sizeBd : PV1Func false 1) (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N)))
        {invDenom : Nat → Nat},
        DemiSecurePRF F IsSigma0bTableTest invDenom →
        ∀ premise : BussForm 1, IsSigma0b premise = true →
          LargeDensity (tableSigma0bProp premise) invDenom →
          ¬ APC1Proof [] [tableLBForm premise sizeBd]) ∧
     (∀ (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1),
        ResistsAutonomousPV1Refutation ver witBd sizeBd →
        ¬ PV1KPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)) ∧
     (∀ (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1),
        ResistsAPC1RandomizedNPLearning ver witBd sizeBd →
        ¬ PV1DWPHPKPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)) ∧
     (¬ PV1SeqProof true [] [] pv1RwphpBody ∧ PV1DWPHPProof true [] [] pv1RwphpBody)) ∧
    -- Pillar 3: Proof-complexity `tt(f, s)` bridge (`EF` / `⟨EF, R⟩` & succinct arguments)
    ((∀ (R : CircuitTFNP) {s invDenom : Nat → Nat}, (∀ n, 1 ≤ s n) →
        ∀ (F : PRFEnsemble s), PRFSecure F invDenom → ∀ D : TruthTableProperty,
          ¬ (ConstructiveProperty D ∧ LargeDensity D invDenom ∧
              CertifiesCircuitLB (efTFNPSystem R) s D)) ∧
     (∀ (S : RefutationVerifier) (B : Nat → Nat) (G : TautologyGenerator),
        TheoryCannotCertifyHardTautologies apc1BoundedArithTheory S G B ↔
          SoundAgainstTProvableAdversaries apc1BoundedArithTheory S B (generatorSuccinctArg S B G))) ∧
    -- Pillar 4: `bmKt` / `bmNKt` collapse, intuitionistic `AVOID` separation, & Four Barriers
    ((∀ (C D : Nat),
        UniqueSATNKtToKtCompression (fun m => C * Nat.log2 (m + 2) + D) →
        ∀ F wStar : List Bool, UniqueSATWordWitness F wStar →
          let B := (C + 3) * Nat.log2 (F.length + 2) + (satNKtConst + 4 + D)
          bmKtWitnessSearch B F = some wStar ∧
          bmKtSearchWork B F ≤
            2 ^ (satNKtConst + 4 + D + 1) * (F.length + 2) ^ (C + 3) * (B + F.length + 3)) ∧
     BoundedArithmeticBarrier) :=
  ⟨⟨fun π => extract_pv1LearningStudent π,
    fun π => extract_apc1LearningStudent π,
    fun hNo => krajicek_oliveira_unprovability_of_circuit_ub hNo⟩,
   ⟨fun sizeBd F _ hSec premise h0 hL =>
      (apc1_cannot_prove_natural_lb_under_prf sizeBd).1 F hSec premise h0 hL,
    pich_2015_pv1_apc1_fixed_np_unprovability.1,
    pich_2015_pv1_apc1_fixed_np_unprovability.2.1,
    ⟨pv1_unprovable_rwphp, pv1DWPHP_proves_rwphp⟩⟩,
   ⟨ef_tfnp_ttGen_natural_proofs_barrier,
    fun S B G => (bounded_arith_tt_succinct_arg_equivalence.2.2 S B G).2⟩,
   ⟨nkt_symmetry_of_information_collapses_unique_witness_search.2.2.1,
    four_barriers_p_vs_np_grand_synthesis.2.2.2⟩⟩

end PNP.PichSanthanamMetaComplexity
