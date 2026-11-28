import PNP.RazborovUnprovabilityCore
import PNP.BoundedArithmeticCollapseKPT
import PNP.BoundedArithmeticCollapseWitnessing
import PNP.RelativizedBoundedArithmeticKPT
import PNP.RelativizedBoundedArithmeticSeparations
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier

/-!
# Razborov-Style Unprovability of Circuit Lower Bounds: Refuters, Bridges, and Four Barriers

This module builds on `PNP.RazborovUnprovabilityCore` and completes the bounded-arithmetic barrier
in the style of Razborov (1995), Krajíček (2011), Pich (2015), and Pich–Santhanam (2019).

## Contents

1. **Refuter extraction beyond `S¹₂`.**
   * `s12_sat_circuit_lb_extracts_kpt_student_refuter`: an `S¹₂(Π₁ᵇ)` proof of the `NP`-language
     lower-bound sentence `satCircuitLBForm` yields a constant-round `PV₁` Student (computed by a
     clocked `BinaryMachine` transducer) that, against every honest counterexample Teacher,
     refutes every circuit within the size bound.
   * `s22_circuit_lb_extracts_fpNP_refuter` and `s22_explicit_circuit_lb_extracts_fpNP_refuter`:
     an `S²₂` proof yields an `FP^{NP}` refuter.
   * `circuit_lb_refuter_extraction_spectrum` bundles the intuitionistic (`IS¹₂`), classical
     (`S¹₂`), Student–Teacher (`S¹₂(Π₁ᵇ)`), and `NP`-oracle (`S²₂`) extraction theorems.
2. **Bridge to the intuitionistic and range-avoidance developments** (`intuitionistic_avoid_bridge`):
   `IS¹₂` proofs of gate-list circuit lower bounds yield `IS12CircuitBoundWitness` refuters,
   while the Kripke countermodel of hard truth tables forces no uniform counterexample.
3. **Bridge to the Razborov–Rudich natural-proofs barrier.**  Under an explicit simulation
   hypothesis `CodeSimulation` relating the library's gate-list circuits to stack-`NAND` codes,
   a formal proof of a truth-table lower bound makes its premise `UsefulAgainstBitSize`, so
   `NaturalProofsBarrier.razborov_rudich_barrier` applies verbatim
   (`s22_cannot_prove_natural_lb_under_circuit_prf`).
4. **Bounded-arithmetic barrier, bundled** (`bounded_arithmetic_barrier`), and the
   **four-barriers synthesis** `four_barriers_p_vs_np_grand_synthesis` combining relativization
   (Baker–Gill–Solovay), natural proofs (Razborov–Rudich), algebrization (Aaronson–Wigderson),
   and bounded-arithmetic unprovability.

## Scope

Every statement is a theorem about specific formal sentences and calculi.  The conditional
statements name their hypotheses (`DemiSecurePRF`, `PRFSecure`, `CodeSimulation`) explicitly.
`P` versus `NP` is not resolved by anything in this module.
-/

namespace PNP.RazborovUnprovability

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore (S22Proof T12Proof IsSigma2b)
open PNP.BoundedArithmeticCollapseKPT (S12KPTProof s12_kpt_student_witnessing runKPTStudentRec
  IsHonestCoNPTeacher)
open PNP.BoundedArithmeticCollapseWitnessing (FPNPFunc evalFPNP oracleQueriesOPV1 queryPolyOPV1
  s22_sigma2b_witnessing_fpNP s22_sigma2b_witnessing_general_fpNP witnessBool2
  witnessBool2_implies_sat fstOPV1 evalOPV1_fstOPV1 evalOPV1)

/-! ## Section 1: Student–Teacher and `FP^{NP}` Refuters for `NP`-Language Lower Bounds -/

/-- **Krajíček–Pudlák–Takeuti witnessing for `NP`-language circuit lower bounds
(`S¹₂(Π₁ᵇ)` → constant-round Student refuter).**  Every `S12KPTProof` of
`satCircuitLBForm ver witBd sizeBd` yields a round bound `K ≥ 1`, a `PV₁` Student transition
`stepFn` computed by a polynomial-time clocked `BinaryMachine` transducer `g`, such that for every
circuit `C ≤ sizeBd N` and every honest counterexample Teacher, the Student halts after fewer than
`K` rounds with a pair `(x, w)`, `x ≤ N`, witnessing a genuine error of `C` on the `NP` language:
either `C` accepts `x` although no witness `≤ witBd N` exists, or `C` rejects `x` although `w` is
a verified witness. -/
theorem s12_sat_circuit_lb_extracts_kpt_student_refuter {ver : PV1Func false 2}
    {witBd sizeBd : PV1Func false 1}
    (π : S12KPTProof [] [satCircuitLBForm ver witBd sizeBd]) :
    ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
      1 ≤ K ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn g ∧
      (∀ hist u : Nat,
        PNP.HeytingRefutationLattice.bitsToNat
            (g (PNP.WindowCollapseAndMetaComplexity.natToBits (pairNat hist u))) =
          evalPV1Pure stepFn (vec2 hist u)) ∧
      ∀ (N C : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∀ T : List (Nat × Nat) → Nat → Nat,
          IsHonestCoNPTeacher (satCircuitLBExBound witBd) (satCircuitLBAllBound witBd)
            (satCircuitLBMatrix ver witBd sizeBd) (pairNat N C) T →
          (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
            (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).2.length < K ∧
          fstNat (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
            (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).1 ≤ N ∧
          NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
            (fstNat (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
              (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).1)
            (sndNat (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
              (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).1) := by
  obtain ⟨K, stepFn, g, hK, hbm, hg, hrun, hhon⟩ :=
    s12_kpt_student_witnessing (satCircuitLBMatrix_isSigma0b ver witBd sizeBd) π
  refine ⟨K, stepFn, g, hK, hbm, hg, fun N C hC T hT => ?_⟩
  have herr := npCircuitError_of_sat_matrix ver witBd sizeBd _ N C hC (hhon (pairNat N C) T hT).2
  exact ⟨(hrun (pairNat N C) T).1, herr.1, herr.2⟩

/-- **Buss witnessing for `S²₂` (`NP`-language form → `FP^{NP}` refuter).**  Every `S²₂` proof of
`satCircuitLBForm ver witBd sizeBd` yields an `FP^{NP}` function `M` with polynomially many `NP`
oracle queries such that for every circuit `C ≤ sizeBd N` the output `M (pairNat N C)` decodes to
a pair `(x, w)`, `x ≤ N`, witnessing a genuine error of `C` on the `NP` language. -/
theorem s22_circuit_lb_extracts_fpNP_refuter {ver : PV1Func false 2}
    {witBd sizeBd : PV1Func false 1}
    (π : S22Proof [] [satCircuitLBForm ver witBd sizeBd]) :
    ∃ M : FPNPFunc,
      (∀ N C : Nat, C ≤ evalPV1Pure sizeBd (fun _ => N) →
        fstNat (evalFPNP M (pairNat N C)) ≤ N ∧
        NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
          (fstNat (evalFPNP M (pairNat N C))) (sndNat (evalFPNP M (pairNat N C)))) ∧
      (∀ u : Nat, oracleQueriesOPV1 M (fun _ => u) ≤ (queryPolyOPV1 M).eval (bitLen u)) := by
  obtain ⟨M, hM, hq, _⟩ :=
    s22_sigma2b_witnessing_fpNP (satCircuitLBMatrix_isSigma0b ver witBd sizeBd) π
  exact ⟨M, fun N C hC => npCircuitError_of_sat_matrix ver witBd sizeBd _ N C hC
    (hM (pairNat N C)).2, hq⟩

/-- **Buss witnessing for `S²₂` (explicit-function form → `FP^{NP}` refuter).**  Every `S²₂` proof
of `circuitLBForm f sizeBd` yields an `FP^{NP}` function with polynomially many `NP` oracle
queries that returns, for every circuit `C ≤ sizeBd N`, an input `x ≤ N` with `C (x) ≠ f (x)`. -/
theorem s22_explicit_circuit_lb_extracts_fpNP_refuter {f sizeBd : PV1Func false 1}
    (π : S22Proof [] [circuitLBForm f sizeBd]) :
    ∃ M : FPNPFunc,
      IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalFPNP M (pairNat N C)) ∧
      (∀ u : Nat, oracleQueriesOPV1 M (fun _ => u) ≤ (queryPolyOPV1 M).eval (bitLen u)) := by
  have h2 : IsSigma2b (circuitLBForm f sizeBd) = true := rfl
  obtain ⟨M, hM, _⟩ := s22_sigma2b_witnessing_general_fpNP h2 π
  refine ⟨fstOPV1 M, fun N C hC => ?_, fun u => ?_⟩
  · have hw := (hM (pairNat N C)).1
    simp only [circuitLBForm, witnessBool2, Bool.and_eq_true, decide_eq_true_eq,
      evalTermPure_fstT, evalTermPure_var, fstNat_pairNat] at hw
    have hbody := witnessBool2_implies_sat _ _
      (show IsSigma2b (circuitLBBody f sizeBd) = true from rfl) hw.2
    have hval : evalFPNP (fstOPV1 M) (pairNat N C) = fstNat (evalFPNP M (pairNat N C)) :=
      evalOPV1_fstOPV1 M _
    dsimp only
    rw [hval]
    exact ⟨hw.1, (sat_circuitLBBody_iff f sizeBd _ N C).mp hbody hC⟩
  · simpa [maxBitLen] using
      PNP.BoundedArithmeticCollapseWitnessing.oracleQueriesOPV1_poly (fstOPV1 M) (fun _ => u)

/-- **Refuter extraction spectrum (intuitionistic, classical, and `NP`-oracle).**  For the
explicit-function sentence `circuitLBForm f sizeBd`:
1. an intuitionistic `IS¹₂` proof yields a `PV₁` refuter;
2. a classical `S¹₂` proof yields a `PV₁` refuter computed by a clocked `BinaryMachine`;
3. an `S²₂` proof yields an `FP^{NP}` refuter.
For the `NP`-language sentence `satCircuitLBForm ver witBd sizeBd`, an `S²₂` proof yields an
`FP^{NP}` refuter producing genuine errors of every circuit within the size bound. -/
theorem circuit_lb_refuter_extraction_spectrum (f sizeBd : PV1Func false 1)
    (ver : PV1Func false 2) (witBd : PV1Func false 1) :
    (IS12Proof [] (circuitLBForm f sizeBd) →
      ∃ r : PV1Func false 1, IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C))) ∧
    (S12Proof [] [circuitLBForm f sizeBd] →
      ∃ r : PV1Func false 1, IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C)) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn
          (fun w : List Bool => PNP.WindowCollapseAndMetaComplexity.natToBits
            (evalPV1Pure r (fun _ => PNP.HeytingRefutationLattice.bitsToNat w)))) ∧
    (S22Proof [] [circuitLBForm f sizeBd] →
      ∃ M : FPNPFunc, IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalFPNP M (pairNat N C))) ∧
    (S22Proof [] [satCircuitLBForm ver witBd sizeBd] →
      ∃ M : FPNPFunc, ∀ N C : Nat, C ≤ evalPV1Pure sizeBd (fun _ => N) →
        fstNat (evalFPNP M (pairNat N C)) ≤ N ∧
        NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
          (fstNat (evalFPNP M (pairNat N C))) (sndNat (evalFPNP M (pairNat N C)))) :=
  ⟨fun π => is12_circuit_lb_extracts_refuter π,
   fun π => s12_circuit_lb_extracts_refuter π,
   fun π => by
     obtain ⟨M, hM, _⟩ := s22_explicit_circuit_lb_extracts_fpNP_refuter π
     exact ⟨M, hM⟩,
   fun π => by
     obtain ⟨M, hM, _⟩ := s22_circuit_lb_extracts_fpNP_refuter π
     exact ⟨M, hM⟩⟩

/-- **Bridge to the intuitionistic and range-avoidance developments.**
1. An intuitionistic `IS¹₂` proof of a lower bound for gate-list circuits against `L`, whose `Σ₁ᵇ`
   matrix is sound for the circuit refutation search problem, yields an `IS12CircuitBoundWitness`
   and places that search problem in `FP`.
2. In the Kripke countermodel whose leaves are the genuinely hard truth tables, no input is forced
   at the root to be a counterexample for any small circuit.  Classical hardness of a generic
   truth table therefore does not supply the uniform refuter that intuitionistic proofs, and by
   witnessing also `S¹₂` proofs of `∀Σ₁ᵇ` sentences, always provide. -/
theorem intuitionistic_avoid_bridge (L : List Bool → Bool) (S : Nat → Nat)
    {bound : PV1Term false 1} {φ : BussForm 2} (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : List Bool) (y : Nat),
      Sat (consEnv y (fun _ => PNP.HeytingRefutationLattice.encodeWordNZ u)) φ →
      (PNP.AvoidAndIntuitionisticBounds.circuitRefuteSearch L S).rel u
        (PNP.HeytingRefutationLattice.decodeWordNZ y))
    (π : IS12Proof [] (.exB bound φ)) :
    (Nonempty (PNP.AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness L S) ∧
      PNP.HeytingRefutationLattice.InFP (PNP.AvoidAndIntuitionisticBounds.circuitRefuteSearch L S)) ∧
    (∀ (n S' : Nat), S' + 2 ≤ 2 ^ n →
      ∀ C : PNP.OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
        (PNP.OracleCircuit.encode C).length ≤ S' →
        ¬ ∃ x : List Bool, x.length = n ∧
          ∀ w' : PNP.AvoidAndIntuitionisticBounds.HardTableWorld n S',
            PNP.AvoidAndIntuitionisticBounds.HardTableWorld.le .root w' →
            PNP.AvoidAndIntuitionisticBounds.hardWorldForcesBit w' x
              (!PNP.ConstructiveKarpLipton.evalPure C x)) := by
  obtain ⟨_, _, _, _, hFP, hW, _⟩ :=
    PNP.BussS12Witnessing.is12_circuit_lower_bound_extracts_bm_refuter L S hφ hSound π
  exact ⟨⟨hW, hFP⟩, fun n S' hS =>
    (PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation.1
      n S' hS).2.2⟩

/-! ## Section 2: Bridge to the Razborov–Rudich Natural-Proofs Barrier -/

open PNP.NaturalProofsBarrier (TruthTableProperty LargeDensity UsefulAgainstBitSize PRFEnsemble
  PRFSecure ConstructiveProperty DistinguishesPRFWithInvAdvantage razborov_rudich_barrier
  razborov_rudich_natural_proofs_barrier)

/-- **Simulation hypothesis** relating the library's gate-list circuits to stack-`NAND` codes:
every well-formed `n`-input circuit of encoded bit-size `≤ S n` has a code `≤ sizeBd (2 ^ n - 1)`
with the same truth table. -/
def CodeSimulation (S sizeBd : Nat → Nat) : Prop :=
  ∀ (n : Nat) (C : PNP.OracleCircuit.Circuit), C.WellFormed → C.varCount = n →
    (PNP.OracleCircuit.encode C).length ≤ S n →
    ∃ code : Nat, code ≤ sizeBd (2 ^ n - 1) ∧
      codeTable n code = PNP.ConstructiveKarpLipton.circuitTable n C

/-- **Formal proofs yield useful properties.**  Under `CodeSimulation`, an `S²₂` proof (hence a
proof in any calculus below `S²₂`) that a sharply bounded premise is a sufficient hardness
criterion makes the premise `UsefulAgainstBitSize` in the sense of the natural-proofs barrier. -/
theorem tableLB_proof_useful_against_bitSize (premise : BussForm 1) (sizeBd : PV1Func false 1)
    (S : Nat → Nat) (h0 : IsSigma0b premise = true)
    (hsim : CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)))
    (π : S22Proof [] [tableLBForm premise sizeBd]) :
    UsefulAgainstBitSize (tableSigma0bProp premise) S := by
  refine ⟨0, fun n _ C hwf hvar hsize => ?_⟩
  obtain ⟨code, hle, htab⟩ := hsim n C hwf hvar hsize
  rw [← htab]
  have hno := tableLBForm_true_rejects_small_codes premise sizeBd (s22_single_sound π) n code hle
  cases hb : tableSigma0bProp premise n (codeTable n code) with
  | false => rfl
  | true => exact absurd ((evalSigma0b_iff_sat _ h0).mp hb) hno

/-- **From combinatorial to formal natural proofs.**  Let `F` be a pseudorandom circuit ensemble
of bit-size `≤ S n` secure against all sharply bounded table tests.  Under `CodeSimulation`, `S²₂`
proves no truth-table lower bound from a large sharply bounded premise: the proof would hand
`NaturalProofsBarrier.razborov_rudich_barrier` a useful, large, and easy property. -/
theorem s22_cannot_prove_natural_lb_under_circuit_prf (premise : BussForm 1)
    (sizeBd : PV1Func false 1) {S invDenom : Nat → Nat} (h0 : IsSigma0b premise = true)
    (hsim : CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)))
    (F : PRFEnsemble S)
    (hSec : ∀ D : TruthTableProperty, IsSigma0bTableTest D →
      ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n)
    (hLarge : LargeDensity (tableSigma0bProp premise) invDenom) :
    ¬ S22Proof [] [tableLBForm premise sizeBd] := fun π =>
  razborov_rudich_barrier F IsSigma0bTableTest hSec (tableSigma0bProp premise)
    ⟨⟨premise, h0, rfl⟩, hLarge, tableLB_proof_useful_against_bitSize premise sizeBd S h0 hsim π⟩

/-- Variant of the bridge for the library's `PRFSecure` notion (security against polynomial-time
`BinaryMachine` deciders): if the premise test is a `ConstructiveProperty`, then under
`CodeSimulation` no `S²₂` proof of the truth-table lower bound exists. -/
theorem s22_cannot_prove_natural_lb_under_secure_prf_ensemble (premise : BussForm 1)
    (sizeBd : PV1Func false 1) {S invDenom : Nat → Nat} (h0 : IsSigma0b premise = true)
    (hsim : CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)))
    (F : PRFEnsemble S) (hSec : PRFSecure F invDenom)
    (hCons : ConstructiveProperty (tableSigma0bProp premise))
    (hLarge : LargeDensity (tableSigma0bProp premise) invDenom) :
    ¬ S22Proof [] [tableLBForm premise sizeBd] := fun π =>
  razborov_rudich_natural_proofs_barrier F hSec (tableSigma0bProp premise)
    ⟨hCons, hLarge, tableLB_proof_useful_against_bitSize premise sizeBd S h0 hsim π⟩

/-! ## Section 3: The Bounded-Arithmetic Barrier and the Four-Barriers Synthesis -/

open PNP.RelativizedBoundedArithmetic (RelBussForm IsRelSigma1b S12AlphaProof wphpForm
  wphp_unprovable_in_s12Alpha)

/-- **The bounded-arithmetic barrier, as one statement.**
1. *Witnessing:* an `S¹₂` proof of an explicit-function circuit lower bound yields a `PV₁` refuter.
2. *`NP`-oracle witnessing:* an `S²₂` proof of an `NP`-language circuit lower bound yields an
   `FP^{NP}` refuter producing genuine errors.
3. *Relativized locality:* `S¹₂(α)` proves no lower bound for the oracle whose escape clause is
   avoidable on polynomial windows.
4. *Plain relativized lower bound:* in particular `S¹₂(α)` does not prove that every small circuit
   differs from `α`.
5. *Abstract counting:* `S¹₂(α)` does not prove the weak pigeonhole principle for `α`, the
   true counting principle behind Shannon's lower bound when `α` is read as a compression map
   from truth tables to circuit codes.
6. *Natural proofs:* if some family of small circuits is not broken by any polynomial-time table
   test, then neither `S¹₂` nor `S²₂` proves a truth-table lower bound from a large sharply bounded
   premise. -/
def BoundedArithmeticBarrier : Prop :=
  (∀ f sizeBd : PV1Func false 1, S12Proof [] [circuitLBForm f sizeBd] →
    ∃ r : PV1Func false 1, IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
      (fun N => evalPV1Pure sizeBd (fun _ => N))
      (fun N C => evalPV1Pure r (fun _ => pairNat N C))) ∧
  (∀ (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1),
    S22Proof [] [satCircuitLBForm ver witBd sizeBd] →
    ∃ M : FPNPFunc, ∀ N C : Nat, C ≤ evalPV1Pure sizeBd (fun _ => N) →
      fstNat (evalFPNP M (pairNat N C)) ≤ N ∧
      NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
        (fstNat (evalFPNP M (pairNat N C))) (sndNat (evalFPNP M (pairNat N C)))) ∧
  (∀ esc : RelBussForm 3, IsRelSigma1b esc = true → EscapeAvoidable esc →
    ¬ Nonempty (S12AlphaProof 2 [] [relCircuitLBForm esc])) ∧
  (∀ sizeBd : PV1Func false 1,
    (∃ N : Nat, zeroCircuitCode ≤ evalPV1Pure sizeBd (fun _ => N)) →
    ¬ Nonempty (S12AlphaProof 2 [] [relCircuitLBForm (relSizeEscape sizeBd)])) ∧
  (¬ Nonempty (S12AlphaProof 1 [] [wphpForm])) ∧
  (∀ (sizeBd : PV1Func false 1) (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N)))
    (invDenom : Nat → Nat), DemiSecurePRF F IsSigma0bTableTest invDenom →
    ∀ premise : BussForm 1, IsSigma0b premise = true →
      LargeDensity (tableSigma0bProp premise) invDenom →
      ¬ S12Proof [] [tableLBForm premise sizeBd] ∧ ¬ S22Proof [] [tableLBForm premise sizeBd])

/-- The bounded-arithmetic barrier holds. -/
theorem bounded_arithmetic_barrier : BoundedArithmeticBarrier :=
  ⟨fun _ _ π => by
     obtain ⟨r, hr, _⟩ := s12_circuit_lb_extracts_refuter π
     exact ⟨r, hr⟩,
   fun _ _ _ π => by
     obtain ⟨M, hM, _⟩ := s22_circuit_lb_extracts_fpNP_refuter π
     exact ⟨M, hM⟩,
   fun _ hesc hav => razborov_unconditional_relativized_s12Alpha_unprovability hesc hav,
   fun sizeBd hsz => rel_circuit_lb_unprovable_in_s12Alpha sizeBd hsz,
   wphp_unprovable_in_s12Alpha,
   fun sizeBd F _ hSec premise h0 hL =>
     have h := pv1_s12_cannot_prove_circuit_lb_under_prf premise sizeBd h0 F hSec hL
     ⟨h.1, h.2.2.2.2⟩⟩

/-- **Four-barriers synthesis for `P` versus `NP`.**  One kernel-checked statement bundling the
four classical obstructions to resolving `P` versus `NP`:
1. **Relativization (Baker–Gill–Solovay):** the oracle `bstar` collapses `NP` into `P`, while
   `sepOracle` separates them.
2. **Natural proofs (Razborov–Rudich):** no constructive, large property is useful against a
   circuit class containing a secure pseudorandom function ensemble.
3. **Algebrization (Aaronson–Wigderson):** an algebraic oracle extension collapses `NP` into `P`,
   while `NP^{sepOracle}` is not contained in `P` relative to the algebraic extension of
   `sepOracle`.
4. **Bounded-arithmetic unprovability (Razborov; Krajíček; Pich):** `BoundedArithmeticBarrier`.
This is a statement about proof techniques and formal theories; it does not resolve `P` versus
`NP`. -/
theorem four_barriers_p_vs_np_grand_synthesis :
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    BoundedArithmeticBarrier :=
  ⟨⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩,
    fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩,
    bounded_arithmetic_barrier⟩

end PNP.RazborovUnprovability
