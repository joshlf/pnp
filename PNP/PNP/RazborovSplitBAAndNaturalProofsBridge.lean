/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovPRGToUnprovabilityEngine
import PNP.AC0ParityLowerBound
import PNP.MonotoneVsNonMonotoneProofsAtlas
import PNP.MullerPichBoundedArithPhaseTransition
import PNP.NaturalProofsBarrier
import PNP.ProofComplexityGenerators

/-!
# Razborov (1995) Split Bounded Arithmetic, `sWPHP`-Interpolation, and Natural Proofs Bridge

This module develops the exact structural bridge between Razborov's (1995) split bounded
arithmetic / `sWPHP`-interpolation framework (*Izvestiya: Mathematics* **59**(1):205–227,
`doi:10.1070/IM1995v059n01ABEH000009`) and the Razborov–Rudich (1997) Natural Proofs barrier
(`PNP.NaturalProofsBarrier`), and contrasts conditional unprovability of worst-case general circuit
lower bounds against unconditional provability of weak (`AC⁰` and monotone) lower bounds.

## Main Contents

1. **Section 1 — `sWPHP`-Interpolation & Exact Bidirectional Equivalence with Natural Proofs:**
   - Defines `IsNaturalProperty 𝒟 S invDenom P` (`𝒟 P ∧ LargeDensity P invDenom ∧
     UsefulAgainstBitSize P S`) and `SWPHPInterpolant S I` (properties rejecting the range of
     `TT_{n, S n}` from some slice onward), proving exact semantic equivalence
     `swphpInterpolant_iff_certifies_circuitLB`.
   - Constructs an explicit structural compiler `splitBridgeLR` / `splitBridgeRL` embedding any
     truth-table formula `φ : TTFormula N` into `SplitBAProof` with semantically identical
     interpolant (`splitBridgeLR_interp_eval`), proving the **exact two-way equivalence**
     between `SplitBitSizeLBProof` and `TTFormula`-expressible Razborov–Rudich natural properties
     (`splitBA_bitSize_iff_natural_ttFormula_property`), and between `SplitCircuitLBProof` and
     `TTFormula`-expressible `sWPHP` interpolants
     (`splitBA_ttGen_iff_swphp_ttFormula_interpolant`).
   - Connects proof-complexity generator certification (`ProofComplexityGenerators.CertifiesCircuitLB`)
     to `SWPHPInterpolant` and `HasStrongBitSizePRG` (`certified_lb_natural_and_prg_barrier`).

2. **Section 2 — `S²₂(PV)` Provability with Polynomial-Time KPT Witnessing vs. GGM / PRG:**
   - Connects `S²₂` / `S¹₂` / `PV₁` provability with `KPT` witnessing and `CodeSimulation` to
     natural/refuter properties breaking GGM-style `PRFEnsemble`s and `SmallCircuitPRG`s
     (`s22_pv_kpt_natural_lb_breaks_prg`).

3. **Section 3 — Sharp Contrast: Worst-Case General Circuits vs. `AC⁰` and Monotone Lower Bounds:**
   - Connects directly to `PNP.AC0ParityLowerBound` (`rsApproxProp_largeDensity`,
     `rsApproxProp_usefulAgainstAC0`, `ac0_prf_distinguished`, `rsApproxProp_shallow_prf_barrier`),
     `PNP.MullerPichBoundedArithPhaseTransition` (`no_ac0_prf_unconditional`,
     `no_monotone_prf_unconditional`, `apc1_extracts_ac0_parity_refuter`,
     `apc1_extracts_monotone_clique_refuter`), and `PNP.MonotoneVsNonMonotoneProofsAtlas`
     (`php_buss_lk_poly_proof`, `php_mlk_quasipoly_proof`, `php_mef_poly_proof`,
     `mlk_superquasipoly_lb_iff_lk_superquasipoly_lb`, `mef_superpoly_lb_iff_ef_superpoly_lb`,
     `atserias_galesi_pudlak_mlk_grand_atlas`) in `weak_vs_general_circuit_lb_dichotomy`.

4. **Section 4 — Transparent Scope Summary (Syntactic `S²₂` Witnessing vs. Explicit Interfaces):**
   - Bundles `razborov95_syntactic_vs_interface_scope_bridge` explicitly separating unconditional
     syntactic witnessing (`PV₁`, `S¹₂`, `S¹₂(Π₁ᵇ)`, `S²₂`), unconditional split feasible
     interpolation (`SplitBAProof`), and conditional PRG/PRF unprovability barriers.

## Scope Note

Every cryptographic barrier theorem carries an explicit pseudorandomness assumption (`HasStrongPRG`,
`HasStrongBitSizePRG`, `PRFSecure`, or `DemiSecurePRF`). The contrast theorems for `AC⁰` and
monotone circuits are unconditional. No separation of `P` from `NP` is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Razborov95Unprovability

open PNP.ConstructiveKarpLipton (Word evalPure circuitTable circuitTable_length)
open PNP.RangeAvoidanceAndNktAsymmetry (IsPureCircuit)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.ProofComplexityGenerators (CertifiesCircuitLB certified_property_useful
  razborov_krajicek_natural_proofs_vs_ef_ttGen)
open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize LargeDensity
  ConstructiveProperty PRFEnsemble prfHits DistinguishesPRFWithInvAdvantage PRFSecure
  razborov_rudich_barrier razborov_rudich_natural_proofs_barrier)
open PNP.PV1BoundedArithmetic (PV1Func evalPV1Pure)
open PNP.BussS12Witnessing (S12Proof IS12Proof BussForm IsSigma0b IsSigma1b pairNat)
open PNP.BoundedArithmeticCollapseCore (S22Proof T12Proof)
open PNP.BoundedArithmeticCollapseKPT (S12KPTProof)
open PNP.RazborovUnprovability (CodePRF DemiSecurePRF IsSigma0bTableTest IsSigma1bTableTest
  tableLBForm tableSigma0bProp tableSigma1bProp CodeSimulation circuitLBForm satCircuitLBForm
  tableLB_proof_useful_against_bitSize s22_cannot_prove_natural_lb_under_circuit_prf
  s22_cannot_prove_natural_lb_under_secure_prf_ensemble)
open PNP.AC0ParityLowerBound (AC0PRFEnsemble ac0PrfHits rsApproxProp rsApproxProp_largeDensity
  UsefulAgainstAC0 rsApproxProp_usefulAgainstAC0 ac0_prf_distinguished
  rsApproxProp_shallow_prf_barrier)
open PNP.MullerPichBoundedArithPhaseTransition (no_ac0_prf_unconditional
  no_monotone_prf_unconditional apc1_extracts_ac0_parity_refuter
  apc1_extracts_monotone_clique_refuter)
open PNP.MonotoneVsNonMonotoneProofsAtlas (PolyVarMonoFamily HasQuasiPolyLK HasQuasiPolyMLK
  HasPolyEF HasPolyMEF php_buss_lk_poly_proof php_mlk_quasipoly_proof php_mef_poly_proof
  mlk_superquasipoly_lb_iff_lk_superquasipoly_lb mef_superpoly_lb_iff_ef_superpoly_lb
  atserias_galesi_pudlak_mlk_grand_atlas)

/-! ## Section 1: `sWPHP`-Interpolation and Exact Equivalence with Natural Proofs -/

/-- **Razborov–Rudich Natural Property (`IsNaturalProperty`):** a truth-table property `P` that is
simultaneously `𝒟`-constructive, `invDenom`-large, and useful against bit-size `S`. -/
def IsNaturalProperty (𝒟 : TruthTableProperty → Prop) (S invDenom : Nat → Nat)
    (P : TruthTableProperty) : Prop :=
  𝒟 P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S

/-- **`sWPHP`-Interpolant for `TT_{n, S n}` (`SWPHPInterpolant`):** a truth-table property `I`
that, from some slice `n₀` onward, rejects every truth table in `InTTGenRange n (S n)`. -/
def SWPHPInterpolant (S : Nat → Nat) (I : TruthTableProperty) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, InTTGenRange n (S n) f → I n f = false

/-- **Exact semantic equivalence for `SWPHPInterpolant`:** for `1 ≤ S n`, `I` is an
`SWPHPInterpolant` against `S` iff from some slice `n₀` onward every `2 ^ n`-bit truth table
accepted by `I` satisfies `CircuitLB n (S n) f`. -/
theorem swphpInterpolant_iff_certifies_circuitLB {S : Nat → Nat} (hS : ∀ n, 1 ≤ S n)
    (I : TruthTableProperty) :
    SWPHPInterpolant S I ↔
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, f.length = 2 ^ n → I n f = true →
        CircuitLB n (S n) f := by
  constructor
  · rintro ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn f hlen hI => ?_⟩
    rw [circuitLB_iff_not_in_ttGenRange n (S n) (hS n) f]
    refine ⟨hlen, fun hin => ?_⟩
    have hfalse := hn₀ n hn f hin
    rw [hfalse] at hI; cases hI
  · rintro ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn f hin => ?_⟩
    cases hI : I n f with
    | false => rfl
    | true =>
        obtain ⟨desc, hdesc_len, rfl⟩ := hin
        have hlen : (PNP.RangeAvoidanceAndNktAsymmetry.evalMulti
            (PNP.RangeAvoidanceAndNktAsymmetry.universalTTGen n (S n)) desc).length = 2 ^ n := by
          rw [PNP.RangeAvoidanceAndNktAsymmetry.evalMulti_length,
            PNP.RangeAvoidanceAndNktAsymmetry.universalTTGen_outputs_length]
        have hlb := hn₀ n hn _ hlen hI
        have hnot := (circuitLB_iff_not_in_ttGenRange n (S n) (hS n) _).mp hlb |>.2
        exact absurd ⟨desc, hdesc_len, rfl⟩ hnot

/-- Embed a `TTFormula N` directly into a `SideForm N` using shared bit assertions `bit i true`. -/
def sideOfTTFormula {N : Nat} : TTFormula N → SideForm N
  | .ttFalse => .bot
  | .ttTrue => .top
  | .ttBit i => .bit i true
  | .ttNeg φ => .neg (sideOfTTFormula φ)
  | .ttAnd φ ψ => .conj (sideOfTTFormula φ) (sideOfTTFormula ψ)
  | .ttOr φ ψ => .disj (sideOfTTFormula φ) (sideOfTTFormula ψ)

/-- Satisfaction of `sideOfTTFormula φ` at truth table `f` coincides with `φ.eval f = true`. -/
theorem sideOfTTFormula_sat_iff {N : Nat} (f : Word) :
    ∀ φ : TTFormula N, (sideOfTTFormula φ).sat f ↔ φ.eval f = true
  | .ttFalse => by simp [sideOfTTFormula, SideForm.sat, TTFormula.eval]
  | .ttTrue => by simp [sideOfTTFormula, SideForm.sat, TTFormula.eval]
  | .ttBit i => by simp [sideOfTTFormula, SideForm.sat, TTFormula.eval]
  | .ttNeg φ => by
      simp only [sideOfTTFormula, SideForm.sat, TTFormula.eval, sideOfTTFormula_sat_iff f φ]
      cases φ.eval f <;> simp
  | .ttAnd φ ψ => by
      simp only [sideOfTTFormula, SideForm.sat, TTFormula.eval, Bool.and_eq_true,
        sideOfTTFormula_sat_iff f φ, sideOfTTFormula_sat_iff f ψ]
  | .ttOr φ ψ => by
      simp only [sideOfTTFormula, SideForm.sat, TTFormula.eval, Bool.or_eq_true,
        sideOfTTFormula_sat_iff f φ, sideOfTTFormula_sat_iff f ψ]

/-- Constructive mutually-recursive compilation of any `TTFormula N` into a pair of split
bounded-arithmetic transfer proofs:
- `.1 : SplitBAProof N [sideOfTTFormula φ] [] [] [sideOfTTFormula φ]` (left-to-right transfer),
- `.2 : SplitBAProof N [] [sideOfTTFormula φ] [sideOfTTFormula φ] []` (right-to-left transfer). -/
def splitBridgePair {N : Nat} :
    (φ : TTFormula N) →
      PProd (SplitBAProof N [sideOfTTFormula φ] [] [] [sideOfTTFormula φ])
            (SplitBAProof N [] [sideOfTTFormula φ] [sideOfTTFormula φ] [])
  | .ttFalse =>
      ⟨.leftAx (fun _ hΓ => absurd (hΓ _ List.mem_cons_self) id),
       .rightAx (fun _ hΓ => absurd (hΓ _ List.mem_cons_self) id)⟩
  | .ttTrue =>
      ⟨.rightAx (fun _ _ => ⟨.top, List.mem_cons_self, trivial⟩),
       .leftAx (fun _ _ => ⟨.top, List.mem_cons_self, trivial⟩)⟩
  | .ttBit i =>
      ⟨.bitBridgeLR i true, .bitBridgeRL i true⟩
  | .ttNeg φ =>
      let ⟨pLR, pRL⟩ := splitBridgePair φ
      ⟨.leftNegL (sideOfTTFormula φ) (.rightNegR (sideOfTTFormula φ) pRL),
       .rightNegL (sideOfTTFormula φ) (.leftNegR (sideOfTTFormula φ) pLR)⟩
  | .ttAnd φ ψ =>
      let ⟨pLR₁, pRL₁⟩ := splitBridgePair φ
      let ⟨pLR₂, pRL₂⟩ := splitBridgePair ψ
      let l1 := SplitBAProof.weak
        (ΓL' := [sideOfTTFormula φ, sideOfTTFormula ψ])
        (ΓR' := []) (ΔL' := []) (ΔR' := [sideOfTTFormula φ])
        (fun χ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
        (fun _ h => h) (fun _ h => h) (fun _ h => h) pLR₁
      let l2 := SplitBAProof.weak
        (ΓL' := [sideOfTTFormula φ, sideOfTTFormula ψ])
        (ΓR' := []) (ΔL' := []) (ΔR' := [sideOfTTFormula ψ])
        (fun χ h => by
          rw [List.mem_singleton.mp h]
          exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => h) (fun _ h => h) (fun _ h => h) pLR₂
      let r1 := SplitBAProof.weak
        (ΓL' := []) (ΓR' := [sideOfTTFormula φ, sideOfTTFormula ψ])
        (ΔL' := [sideOfTTFormula φ]) (ΔR' := [])
        (fun _ h => h)
        (fun χ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
        (fun _ h => h) (fun _ h => h) pRL₁
      let r2 := SplitBAProof.weak
        (ΓL' := []) (ΓR' := [sideOfTTFormula φ, sideOfTTFormula ψ])
        (ΔL' := [sideOfTTFormula ψ]) (ΔR' := [])
        (fun _ h => h)
        (fun χ h => by
          rw [List.mem_singleton.mp h]
          exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => h) (fun _ h => h) pRL₂
      ⟨.leftAndL _ _ (.rightAndR _ _ l1 l2),
       .rightAndL _ _ (.leftAndR _ _ r1 r2)⟩
  | .ttOr φ ψ =>
      let ⟨pLR₁, pRL₁⟩ := splitBridgePair φ
      let ⟨pLR₂, pRL₂⟩ := splitBridgePair ψ
      let l1 := SplitBAProof.weak
        (ΓL' := [sideOfTTFormula φ]) (ΓR' := [])
        (ΔL' := []) (ΔR' := [sideOfTTFormula φ, sideOfTTFormula ψ])
        (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun χ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) pLR₁
      let l2 := SplitBAProof.weak
        (ΓL' := [sideOfTTFormula ψ]) (ΓR' := [])
        (ΔL' := []) (ΔR' := [sideOfTTFormula φ, sideOfTTFormula ψ])
        (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun χ h => by
          rw [List.mem_singleton.mp h]
          exact List.mem_cons_of_mem _ List.mem_cons_self) pLR₂
      let r1 := SplitBAProof.weak
        (ΓL' := []) (ΓR' := [sideOfTTFormula φ])
        (ΔL' := [sideOfTTFormula φ, sideOfTTFormula ψ]) (ΔR' := [])
        (fun _ h => h) (fun _ h => h)
        (fun χ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
        (fun _ h => h) pRL₁
      let r2 := SplitBAProof.weak
        (ΓL' := []) (ΓR' := [sideOfTTFormula ψ])
        (ΔL' := [sideOfTTFormula φ, sideOfTTFormula ψ]) (ΔR' := [])
        (fun _ h => h) (fun _ h => h)
        (fun χ h => by
          rw [List.mem_singleton.mp h]
          exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => h) pRL₂
      ⟨.rightOrR _ _ (.leftOrL _ _ l1 l2),
       .leftOrR _ _ (.rightOrL _ _ r1 r2)⟩

/-- The interpolant extracted from `splitBridgePair φ` evaluates identically to `φ` (on the
left-to-right transfer) and `!φ` (on the right-to-left transfer). -/
theorem splitBridgePair_interp_eval {N : Nat} (f : Word) :
    ∀ φ : TTFormula N,
      (extractInterpolant (splitBridgePair φ).1).eval f = φ.eval f ∧
      (extractInterpolant (splitBridgePair φ).2).eval f = !(φ.eval f)
  | .ttFalse => ⟨rfl, rfl⟩
  | .ttTrue => ⟨rfl, rfl⟩
  | .ttBit i => ⟨rfl, rfl⟩
  | .ttNeg φ => by
      have ih := splitBridgePair_interp_eval f φ
      exact ⟨by simpa [splitBridgePair, extractInterpolant, TTFormula.eval] using ih.2,
        by simpa [splitBridgePair, extractInterpolant, TTFormula.eval, Bool.not_not] using ih.1⟩
  | .ttAnd φ ψ => by
      have ih₁ := splitBridgePair_interp_eval f φ
      have ih₂ := splitBridgePair_interp_eval f ψ
      refine ⟨?_, ?_⟩
      · simp only [splitBridgePair, extractInterpolant, TTFormula.eval, ih₁.1, ih₂.1]
      · simp only [splitBridgePair, extractInterpolant, TTFormula.eval, ih₁.2, ih₂.2,
          Bool.not_and]
  | .ttOr φ ψ => by
      have ih₁ := splitBridgePair_interp_eval f φ
      have ih₂ := splitBridgePair_interp_eval f ψ
      refine ⟨?_, ?_⟩
      · simp only [splitBridgePair, extractInterpolant, TTFormula.eval, ih₁.1, ih₂.1]
      · simp only [splitBridgePair, extractInterpolant, TTFormula.eval, ih₁.2, ih₂.2,
          Bool.not_or]

/-- **Backward compilation (useful `TTFormula` → `SplitBitSizeLBProof`):** any `TTFormula (2 ^ n)`
that rejects every bit-size-`≤ S` circuit compiles into a `SplitBitSizeLBProof` whose extracted
interpolant evaluates identically to `φ`. -/
def splitBitSizeLBProofOfUsefulTTFormula {n S : Nat} (φ : TTFormula (2 ^ n))
    (hUse : ∀ C : PNP.OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
      (PNP.OracleCircuit.encode C).length ≤ S → φ.eval (circuitTable n C) = false) :
    SplitBitSizeLBProof n S (sideOfTTFormula φ) :=
  .cutRight (sideOfTTFormula φ)
    (.weak
      (fun _ h => h)
      (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => h)
      (fun _ h => h)
      (splitBridgePair φ).1)
    (.rightAx fun f hΓR => by
      have hφ : (sideOfTTFormula φ).sat f := hΓR _ List.mem_cons_self
      have hcirc : (rHasBitSizeCircuit n S).sat f :=
        hΓR _ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨C, hwf, hvar, hsz, rfl⟩ := hcirc
      have htrue : φ.eval (circuitTable n C) = true := (sideOfTTFormula_sat_iff _ φ).mp hφ
      have hfalse := hUse C hwf hvar hsz
      rw [hfalse] at htrue
      cases htrue)

/-- The interpolant extracted from `splitBitSizeLBProofOfUsefulTTFormula φ` evaluates identically
to `φ` on every truth table `f`. -/
theorem splitBitSizeLBProofOfUsefulTTFormula_interp_eval {n S : Nat} (φ : TTFormula (2 ^ n))
    (hUse : ∀ C : PNP.OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
      (PNP.OracleCircuit.encode C).length ≤ S → φ.eval (circuitTable n C) = false)
    (f : Word) :
    (extractInterpolant (splitBitSizeLBProofOfUsefulTTFormula φ hUse)).eval f = φ.eval f := by
  simp only [splitBitSizeLBProofOfUsefulTTFormula, extractInterpolant, TTFormula.eval,
    (splitBridgePair_interp_eval f φ).1, Bool.and_true]

/-- **Backward compilation (`sWPHP`-interpolant `TTFormula` → `SplitCircuitLBProof`):** any
`TTFormula (2 ^ n)` rejecting `InTTGenRange n s` compiles into a `SplitCircuitLBProof n s` whose
extracted interpolant evaluates identically to `φ`. -/
def splitCircuitLBProofOfSWPHPTTFormula {n s : Nat} (φ : TTFormula (2 ^ n))
    (hRej : ∀ f : Word, InTTGenRange n s f → φ.eval f = false) :
    SplitCircuitLBProof n s (sideOfTTFormula φ) :=
  .cutRight (sideOfTTFormula φ)
    (.weak
      (fun _ h => h)
      (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => h)
      (fun _ h => h)
      (splitBridgePair φ).1)
    (.rightAx fun f hΓR => by
      have hφ : (sideOfTTFormula φ).sat f := hΓR _ List.mem_cons_self
      have hin : InTTGenRange n s f := hΓR _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have htrue : φ.eval f = true := (sideOfTTFormula_sat_iff f φ).mp hφ
      rw [hRej f hin] at htrue
      cases htrue)

/-- The interpolant extracted from `splitCircuitLBProofOfSWPHPTTFormula φ` evaluates identically
to `φ` on every truth table `f`. -/
theorem splitCircuitLBProofOfSWPHPTTFormula_interp_eval {n s : Nat} (φ : TTFormula (2 ^ n))
    (hRej : ∀ f : Word, InTTGenRange n s f → φ.eval f = false) (f : Word) :
    (extractInterpolant (splitCircuitLBProofOfSWPHPTTFormula φ hRej)).eval f = φ.eval f := by
  simp only [splitCircuitLBProofOfSWPHPTTFormula, extractInterpolant, TTFormula.eval,
    (splitBridgePair_interp_eval f φ).1, Bool.and_true]

/-- **Exact Bidirectional Bridge (Split Bounded Arithmetic ↔ Razborov–Rudich Natural Proofs):**
for any distinguisher class `𝒟` closed under extensional truth-table equality:
1. *(Forward)* Every family of `SplitBitSizeLBProof n (S n) (A n)` whose extracted interpolant
   lies in `𝒟` and is `invDenom`-large yields a Razborov–Rudich `IsNaturalProperty 𝒟 S invDenom`.
2. *(Backward)* Every `TTFormula` family `φ` that is `𝒟`-constructive, `invDenom`-large, and
   useful against bit-size `S` (at all slices `n`) compiles into a `SplitBitSizeLBProof` family
   whose extracted interpolant is extensionally identical to `ttFormulaFamilyProp φ` and lies in
   `IsNaturalProperty 𝒟 S invDenom`. -/
theorem splitBA_bitSize_iff_natural_ttFormula_property {S invDenom : Nat → Nat}
    {𝒟 : TruthTableProperty → Prop}
    (hExt : ∀ P Q : TruthTableProperty, (∀ n f, P n f = Q n f) → 𝒟 P → 𝒟 Q) :
    (∀ (A : (n : Nat) → SideForm (2 ^ n))
       (π : (n : Nat) → SplitBitSizeLBProof n (S n) (A n)),
       𝒟 (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) →
       LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom →
       IsNaturalProperty 𝒟 S invDenom
         (ttFormulaFamilyProp (fun n => extractInterpolant (π n)))) ∧
    (∀ (φ : (n : Nat) → TTFormula (2 ^ n)),
       𝒟 (ttFormulaFamilyProp φ) →
       LargeDensity (ttFormulaFamilyProp φ) invDenom →
       (∀ n C, C.WellFormed → C.varCount = n → (PNP.OracleCircuit.encode C).length ≤ S n →
         (φ n).eval (circuitTable n C) = false) →
       ∃ (A : (n : Nat) → SideForm (2 ^ n))
         (π : (n : Nat) → SplitBitSizeLBProof n (S n) (A n)),
         (∀ n f, ttFormulaFamilyProp (fun m => extractInterpolant (π m)) n f =
           ttFormulaFamilyProp φ n f) ∧
         IsNaturalProperty 𝒟 S invDenom
           (ttFormulaFamilyProp (fun m => extractInterpolant (π m)))) := by
  refine ⟨fun A π hInD hLarge => ⟨hInD, hLarge, (splitBA_bitSizeLB_extracts_useful_property S A π).2.2⟩,
    fun φ hInD hLarge hUse => ?_⟩
  let A : (n : Nat) → SideForm (2 ^ n) := fun n => sideOfTTFormula (φ n)
  let π : (n : Nat) → SplitBitSizeLBProof n (S n) (A n) :=
    fun n => splitBitSizeLBProofOfUsefulTTFormula (φ n) (hUse n)
  have heq : ∀ n f, ttFormulaFamilyProp (fun m => extractInterpolant (π m)) n f =
      ttFormulaFamilyProp φ n f :=
    fun n f => splitBitSizeLBProofOfUsefulTTFormula_interp_eval (φ n) (hUse n) f
  have hInD' : 𝒟 (ttFormulaFamilyProp (fun m => extractInterpolant (π m))) :=
    hExt (ttFormulaFamilyProp φ) _ (fun n f => (heq n f).symm) hInD
  have hLarge' : LargeDensity (ttFormulaFamilyProp (fun m => extractInterpolant (π m))) invDenom := by
    intro n
    have huni : PNP.NaturalProofsBarrier.uniformHits
        (ttFormulaFamilyProp (fun m => extractInterpolant (π m))) n =
        PNP.NaturalProofsBarrier.uniformHits (ttFormulaFamilyProp φ) n := by
      unfold PNP.NaturalProofsBarrier.uniformHits
      congr 1
      exact List.filter_congr fun T _ => heq n T
    rw [huni]
    exact hLarge n
  exact ⟨A, π, heq, hInD', hLarge', (splitBA_bitSizeLB_extracts_useful_property S A π).2.2⟩

/-- **Exact Bidirectional Bridge (Split Bounded Arithmetic ↔ `sWPHP`-Interpolation for `TT_{n, s}`):**
1. *(Forward)* Every family of `SplitCircuitLBProof n (S n) (A n)` yields an `SWPHPInterpolant S`.
2. *(Backward)* Every `TTFormula` family `φ` rejecting `InTTGenRange n (S n)` at all slices
   compiles into a `SplitCircuitLBProof` family with an extensionally identical interpolant. -/
theorem splitBA_ttGen_iff_swphp_ttFormula_interpolant (S : Nat → Nat) :
    (∀ (A : (n : Nat) → SideForm (2 ^ n))
       (π : (n : Nat) → SplitCircuitLBProof n (S n) (A n)),
       SWPHPInterpolant S (ttFormulaFamilyProp (fun n => extractInterpolant (π n)))) ∧
    (∀ (φ : (n : Nat) → TTFormula (2 ^ n)),
       (∀ n f, InTTGenRange n (S n) f → (φ n).eval f = false) →
       ∃ (A : (n : Nat) → SideForm (2 ^ n))
         (π : (n : Nat) → SplitCircuitLBProof n (S n) (A n)),
         (∀ n f, ttFormulaFamilyProp (fun m => extractInterpolant (π m)) n f =
           ttFormulaFamilyProp φ n f) ∧
         SWPHPInterpolant S (ttFormulaFamilyProp (fun m => extractInterpolant (π m)))) := by
  refine ⟨fun A π => ⟨0, fun n _ f hin =>
      (splitBA_circuitLB_extracts_useful_interpolant (π n)).2.2 f hin⟩,
    fun φ hRej => ?_⟩
  let A : (n : Nat) → SideForm (2 ^ n) := fun n => sideOfTTFormula (φ n)
  let π : (n : Nat) → SplitCircuitLBProof n (S n) (A n) :=
    fun n => splitCircuitLBProofOfSWPHPTTFormula (φ n) (hRej n)
  refine ⟨A, π, fun n f => splitCircuitLBProofOfSWPHPTTFormula_interp_eval (φ n) (hRej n) f,
    ⟨0, fun n _ f hin => (splitBA_circuitLB_extracts_useful_interpolant (π n)).2.2 f hin⟩⟩

/-- **Proof-Complexity Generator Certification → Natural Proofs & PRG Barrier:**
for any CNF proof system `P`, if `D` certifies short `P`-refutations of `τ(TT_{n, s n})_f`
(`CertifiesCircuitLB P s D`, with `1 ≤ s n`), then `D` is `UsefulAgainstBitSize D s`, and under
`HasStrongBitSizePRG s invDenom 𝒟` no such `D` can simultaneously satisfy `𝒟 D` and
`LargeDensity D invDenom`. -/
theorem certified_lb_natural_and_prg_barrier {s invDenom : Nat → Nat}
    {𝒟 : TruthTableProperty → Prop} (hs : ∀ n, 1 ≤ s n)
    (P : CNFProofSystem) (D : TruthTableProperty) :
    (CertifiesCircuitLB P s D → UsefulAgainstBitSize D s) ∧
    (HasStrongBitSizePRG s invDenom 𝒟 →
      ¬ (𝒟 D ∧ LargeDensity D invDenom ∧ CertifiesCircuitLB P s D)) := by
  refine ⟨fun hCert => certified_property_useful P s hs D hCert, ?_⟩
  rintro ⟨F, hSec⟩ h
  exact razborov_krajicek_natural_proofs_vs_ef_ttGen hs F 𝒟 hSec P D h

/-! ## Section 2: `S²₂(PV)` Provability with KPT Witnessing vs. GGM / PRG -/

/-- **`S²₂(PV)` natural-proofs / KPT-witnessing bridge against GGM / PRG:**
1. Under `CodeSimulation`, any `S²₂` proof of `tableLBForm premise sizeBd` (`IsSigma0b premise`)
   makes `tableSigma0bProp premise` useful against bit-size `S`, so together with constructivity
   and largeness it yields an `IsNaturalProperty` that contradicts `PRFSecure` (`HasStrongBitSizePRG`).
2. Under `HasStrongPRG S invDenom 𝒟` (`1 ≤ S n`), no `𝒟`-feasible `LargeDensity` property can
   uniformly extract `KPTCircuitLBStudent n (S n) f` refuters, nor can any `SplitCircuitLBProof`
   family extract a dense `𝒟`-interpolant. -/
theorem s22_pv_kpt_natural_lb_breaks_prg :
    (∀ (premise : BussForm 1) (sizeBd : PV1Func false 1) (S invDenom : Nat → Nat),
      IsSigma0b premise = true →
      CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)) →
      S22Proof [] [tableLBForm premise sizeBd] →
      ConstructiveProperty (tableSigma0bProp premise) →
      LargeDensity (tableSigma0bProp premise) invDenom →
      IsNaturalProperty ConstructiveProperty S invDenom (tableSigma0bProp premise) ∧
        ∀ F : PRFEnsemble S, ¬ PRFSecure F invDenom) ∧
    (∀ {S invDenom : Nat → Nat} {𝒟 : TruthTableProperty → Prop},
      (∀ n, 1 ≤ S n) → HasStrongPRG S invDenom 𝒟 →
      (∀ D : TruthTableProperty, 𝒟 D → LargeDensity D invDenom →
        ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, f.length = 2 ^ n → D n f = true →
          Nonempty (KPTCircuitLBStudent n (S n) f)) ∧
      (∀ A : (n : Nat) → SideForm (2 ^ n),
        ¬ ∃ π : (n : Nat) → SplitCircuitLBProof n (S n) (A n),
          𝒟 (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) ∧
          LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom)) := by
  refine ⟨fun premise sizeBd S invDenom h0 hsim π hCons hLarge => ?_,
    fun hS hPRG => ⟨fun D hInD hLarge =>
      kpt_student_circuitLB_unprovable_under_strong_prg hS hPRG D hInD hLarge,
      fun A => splitBA_cannot_prove_circuitLB_under_strong_prg hS hPRG A⟩⟩
  refine ⟨⟨hCons, hLarge, tableLB_proof_useful_against_bitSize premise sizeBd S h0 hsim π⟩,
    fun F hSec => s22_cannot_prove_natural_lb_under_secure_prf_ensemble premise sizeBd h0 hsim F
      hSec hCons hLarge π⟩

/-! ## Section 3: Contrast — Worst-Case General Circuit LB vs. Weak (`AC⁰` & Monotone) LB -/

/-- **Why `AC⁰` lower bounds evade Razborov (1995) / Natural Proofs (unconditional):**
`rsApproxProp` is simultaneously `1 / 2`-large and useful against all polynomial-size constant-depth
`AC⁰` circuits, unconditionally distinguishes every `AC0PRFEnsemble` (`no_ac0_prf_unconditional`),
rules out shallow-circuit PRFs (`rsApproxProp_shallow_prf_barrier`), and pairs with constructive
`APC₁` refuter extraction for `PARITY ∉ AC⁰` (`apc1_extracts_ac0_parity_refuter`). -/
theorem ac0_parity_provable_and_no_prf_contrast :
    LargeDensity rsApproxProp (fun _ => 2) ∧
    (∀ d A k : Nat, UsefulAgainstAC0 rsApproxProp d (fun n => A * (n + 2) ^ k)) ∧
    (type_of% no_ac0_prf_unconditional) ∧
    (type_of% rsApproxProp_shallow_prf_barrier) ∧
    (type_of% apc1_extracts_ac0_parity_refuter) :=
  ⟨rsApproxProp_largeDensity, rsApproxProp_usefulAgainstAC0, no_ac0_prf_unconditional,
   rsApproxProp_shallow_prf_barrier, apc1_extracts_ac0_parity_refuter⟩

/-- **Why monotone lower bounds evade Razborov (1995) / Natural Proofs (unconditional):**
monotone circuits unconditionally fail to support PRFs via the `O(1)` 2-query test
`monotoneBreakTable` (`no_monotone_prf_unconditional`), admit constructive `APC₁` refuters for
monotone `CLIQUE` (`apc1_extracts_monotone_clique_refuter`), and exhibit the exact monotone vs.
non-monotone proof-complexity relationships (`php_buss_lk_poly_proof`, `php_mlk_quasipoly_proof`,
`php_mef_poly_proof`, `mlk_superquasipoly_lb_iff_lk_superquasipoly_lb`,
`mef_superpoly_lb_iff_ef_superpoly_lb`, `atserias_galesi_pudlak_mlk_grand_atlas`). -/
theorem monotone_provable_and_no_prf_contrast :
    (type_of% no_monotone_prf_unconditional) ∧
    (type_of% apc1_extracts_monotone_clique_refuter) ∧
    (type_of% php_buss_lk_poly_proof) ∧
    (type_of% php_mlk_quasipoly_proof) ∧
    (type_of% php_mef_poly_proof) ∧
    (type_of% @mlk_superquasipoly_lb_iff_lk_superquasipoly_lb) ∧
    (type_of% @mef_superpoly_lb_iff_ef_superpoly_lb) ∧
    (type_of% atserias_galesi_pudlak_mlk_grand_atlas) :=
  ⟨no_monotone_prf_unconditional, apc1_extracts_monotone_clique_refuter,
   php_buss_lk_poly_proof, php_mlk_quasipoly_proof, php_mef_poly_proof,
   @mlk_superquasipoly_lb_iff_lk_superquasipoly_lb,
   @mef_superpoly_lb_iff_ef_superpoly_lb,
   atserias_galesi_pudlak_mlk_grand_atlas⟩

/-- **Sharp Weak-vs-General Circuit Lower-Bound Dichotomy:**
contrasts unconditional non-PRF / provable refuter behavior for `AC⁰` and monotone circuits against
conditional unprovability of natural and split-interpolated general circuit lower bounds under
`HasStrongPRG` / `PRFSecure`. -/
theorem weak_vs_general_circuit_lb_dichotomy :
    (type_of% ac0_parity_provable_and_no_prf_contrast) ∧
    (type_of% monotone_provable_and_no_prf_contrast) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty, ¬ IsNaturalProperty ConstructiveProperty S invDenom P) ∧
    (type_of% razborov_1995_main_unprovability_theorem) :=
  ⟨ac0_parity_provable_and_no_prf_contrast,
   monotone_provable_and_no_prf_contrast,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   razborov_1995_main_unprovability_theorem⟩

/-! ## Section 4: Transparent Scope Bridge (Syntactic `S²₂` vs. KPT / Split Interfaces) -/

/-- **Transparent scope synthesis separating syntactic bounded-arithmetic witnessing from explicit
`KPT` / Herbrand / split-interpolation interfaces:**
1. *Unconditional syntactic witnessing:* `PV₁` KPT witnessing (`pv1_kpt_witnessing_bridge`),
   `S¹₂` explicit-function refuters (`s12_circuit_lb_refuter_bridge`), relativized `S¹₂(α)`
   unprovability (`rel_ba_circuit_lb_bridge`), `S¹₂(Π₁ᵇ)` KPT Students and `S²₂` `FP^{NP}`
   refuters for `satCircuitLBForm` (`sat_not_in_ppoly_refuter_and_split_barrier`).
2. *Unconditional split feasible interpolation:* every `SplitBAProof` extracts a linear-size
   `TTFormula` interpolant (`extractInterpolant_sound`, `extractInterpolant_size_le`), yielding an
   exact bidirectional equivalence with `TTFormula` natural properties and `sWPHP` interpolants.
3. *Conditional PRG/PRF unprovability:* under `HasStrongPRG` / `PRFSecure` / `DemiSecurePRF`,
   neither split bounded arithmetic (with dense feasible interpolants) nor `PV₁`/`S¹₂`/`S²₂` (from
   large feasible premises) proves super-polynomial circuit lower bounds. -/
theorem razborov95_syntactic_vs_interface_scope_bridge :
    (type_of% @pv1_kpt_witnessing_bridge) ∧
    (type_of% @s12_circuit_lb_refuter_bridge) ∧
    (type_of% rel_ba_circuit_lb_bridge) ∧
    (type_of% @extractInterpolant_sound) ∧
    (type_of% @extractInterpolant_size_le) ∧
    (type_of% @splitBA_bitSize_iff_natural_ttFormula_property) ∧
    (type_of% splitBA_ttGen_iff_swphp_ttFormula_interpolant) ∧
    (type_of% s22_pv_kpt_natural_lb_breaks_prg) :=
  ⟨@pv1_kpt_witnessing_bridge,
   @s12_circuit_lb_refuter_bridge,
   rel_ba_circuit_lb_bridge,
   @extractInterpolant_sound,
   @extractInterpolant_size_le,
   @splitBA_bitSize_iff_natural_ttFormula_property,
   splitBA_ttGen_iff_swphp_ttFormula_interpolant,
   s22_pv_kpt_natural_lb_breaks_prg⟩

end PNP.Razborov95Unprovability
