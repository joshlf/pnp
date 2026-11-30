/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichVTC0AndVNC1Unprovability
import PNP.RazborovUnprovabilityBarrier
import PNP.MullerPichBoundedArithPhaseTransition
import PNP.SecondOrderBoundedArithInclusions
import PNP.SecondOrderBoundedArithWitnessing

/-!
# Grand Bounded-Arithmetic Unprovability Horizon Atlas (`V⁰` through `S²₂`)

This module unifies our entire bounded-arithmetic witnessing, phase-transition, and circuit
lower-bound unprovability landscape across all six tiers of bounded arithmetic, extending the
classical `PV₁`/`S¹₂`/`APC₁`/`S²₂` barriers (`PNP.RazborovUnprovabilityBarrier` and
`PNP.MullerPichBoundedArithPhaseTransition`) down into the strong two-sorted theories `V⁰`,
`VTC⁰` (`≡ TC⁰-Frege`), and `VNC¹` (`≡ Frege`) via Ján Pich's (*APAL* 2015 / *JCSS* 2015) and
Jan Krajíček's (2004/2011) theorems from `PNP.PichVTC0AndVNC1Unprovability`:

1. **Tier 1 — `V⁰` (`AC⁰` witnessing; `V0HorizonTier`):**
   - Exact `Σ^B_1` single-round (`v0Calc_sigmaB1_witnessing_in_ac0`) and multi-round `∀C ∃x ∀w`
     KPT student witnessing in XOR-free `AC⁰` (`v0_circuitLB_extracts_ac0_kpt_student`),
   - Unconditional strict separation `V⁰ ⊊ VTC⁰` (`V⁰ ⊬ Parity` vs. `VTC⁰ ⊢ Parity, Majority, PHP`),
   - Unconditional impossibility of witnessed circuit lower bounds for linear-size `(5 * n + 1)`-gate
     circuits (`v0_cannot_prove_witnessed_lb_unconditional`),
   - Krajíček–Pich `AC⁰` KPT refutation barrier (`v0_cannot_prove_circuitLB_of_ac0_refutation_resistant`).
2. **Tier 2 — `VTC⁰` (`≡ TC⁰-Frege`, `TC⁰` witnessing; `VTC0HorizonTier`):**
   - Exact `TC⁰` single-round and multi-round KPT student witnessing,
   - Truth-table naturalization (`vtc0_tt_lb_induces_tc0_natural_property`),
   - Conditional unprovability under general `TC0PRF`s and depth-3 `TC0Depth3PRF`s
     (`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
     `vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`),
   - Witnessed lower-bound collapse of all polynomial-size `BoolCircuitDAG`s into `InTC0`
     (`vtc0_witnessed_lb_collapses_to_tc0`) and `TC⁰` KPT refutation barrier.
3. **Tier 3 — `VNC¹` (`≡ Frege`, `NC¹` witnessing; `VNC1HorizonTier`):**
   - Syntactic inclusions `VTC⁰ ⊆ VNC¹ ⊆ V¹` (`vtc0_to_vnc1`, `vnc1_to_v1`),
   - Exact `NC¹` single-round and multi-round KPT student witnessing,
   - Truth-table naturalization (`vnc1_tt_lb_induces_nc1_natural_property`),
   - Conditional unprovability under `NC1PRF`s (`vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`),
   - Witnessed lower-bound collapse of all polynomial-size `BoolCircuitDAG`s into `InNC1`
     (`vnc1_witnessed_lb_collapses_to_nc1`) and `NC¹` KPT refutation barrier.
4. **Tier 4 — `V¹` / `PV₁` / `S¹₂` (`FP` & KPT witnessing; `V1PV1S12HorizonTier`):**
   - Exact `V¹ ↔ FP / P` witnessing (`inBM_P_iff_provablyDefinesLang_v1`), uniform complexity
     hierarchy `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`, and bounded reverse-mathematics collapse theorems,
   - `PV₁`/`S¹₂` refuter & KPT student extraction (`s12_circuit_lb_extracts_refuter`,
     `s12_sat_circuit_lb_extracts_kpt_student_refuter`),
   - Conditional unprovability under `P/poly` PRFs and unconditional relativized `S¹₂(α)` circuit-LB
     and `WPHP` unprovability (`BoundedArithmeticBarrier`).
5. **Tier 5 — `APC₁ = PV₁ + dWPHP` (`BPP`/feasible construction phase transition; `APC1HorizonTier`):**
   - Müller–Pich feasible constructive refuter extraction (`apc1_extracts_ac0_parity_refuter`,
     `apc1_extracts_monotone_clique_refuter`), unconditional non-PRF barriers below `TC⁰`
     (`no_ac0_prf_unconditional`, `no_monotone_prf_unconditional`), sharp `Depth-2`/`AC⁰`/`Monotone`
     vs. `Depth-3 TC⁰`/`P/poly` phase transition, and the propositional `tt(f, s)` proof-complexity
     bridge (`muller_pich_grand_synthesis`).
6. **Tier 6 — `S²₂` (`FP^{NP}` witnessing & Razborov barrier; `S22HorizonTier`):**
   - `FP^{NP}` refuter extraction for `NP` and explicit circuit lower bounds,
   - Conditional unprovability under `CodePRF` and `PRFSecure` ensembles
     (`s22_cannot_prove_natural_lb_under_circuit_prf`,
     `s22_cannot_prove_natural_lb_under_secure_prf_ensemble`),
   - Full Four-Barriers `P` vs. `NP` synthesis (`four_barriers_p_vs_np_grand_synthesis`).

All six tiers are assembled into the single unified theorem
**`bounded_arithmetic_unprovability_horizon_atlas`**, together with the extended five-tier
unprovability synthesis **`p_vs_np_extended_bounded_arith_barriers_synthesis`**.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithUnprovabilityHorizonAtlas

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.PichVTC0AndVNC1Unprovability
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding Word
open PNP.BoundedArithmeticCollapseCore (S22Proof)
open PNP.BoundedArithmeticCollapseWitnessing (FPNPFunc evalFPNP)
open PNP.APC1ApproxCounting
open PNP.RazborovUnprovability hiding circuitLBForm
open PNP.PichSanthanamUnprov
open PNP.PichSanthanamMetaComplexity
open PNP.KPTStudentTeacherAndT12PLS (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)
open PNP.MullerPichProvableLBCore
open PNP.MullerPichBoundedArithPhaseTransition
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word

/-! ## Section 1: Exact Second-Order Semantic Adequacy of Circuit Lower-Bound Sentences -/

/-- Bundles the exact standard-model semantic soundness of both succinct (`circuitLBForm`,
`circuitLBWitnessedForm`) and truth-table (`circuitLBTTForm`) second-order circuit lower-bound
formulas: satisfaction in `(ℕ, {0,1}*)` is equivalent to genuine Boolean circuit non-computability. -/
def SecondOrderCircuitLBSemantics : Prop :=
  (∀ {cVar xVar wVar : Nat} {nTerm sTerm : NumTerm},
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), 1 ≤ sTerm.eval ρ σ →
    ∀ (f : Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      (∀ x : Word, x.length = nTerm.eval ρ σ →
        satSigmaB0 ρ (updateEnv σ xVar x) fBit = f x) →
      (SOSat ρ σ (circuitLBForm cVar xVar wVar nTerm sTerm fBit) ↔
        ¬ ∃ C : BoolCircuitDAG, C.WellFormed ∧ C.varCount = nTerm.eval ρ σ ∧
          C.gates.length ≤ sTerm.eval ρ σ ∧
          ∀ x : Word, x.length = nTerm.eval ρ σ → C.eval x = f x)) ∧
  (∀ {cVar xVar wVar : Nat} {nTerm sTerm : NumTerm},
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), 1 ≤ sTerm.eval ρ σ →
    ∀ (f : Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      (∀ x : Word, x.length = nTerm.eval ρ σ →
        satSigmaB0 ρ (updateEnv σ xVar x) fBit = f x) →
      (SOSat ρ σ (circuitLBWitnessedForm cVar xVar wVar nTerm sTerm fBit) ↔
        ¬ ∃ C : BoolCircuitDAG, C.WellFormed ∧ C.varCount = nTerm.eval ρ σ ∧
          C.gates.length ≤ sTerm.eval ρ σ ∧
          ∀ x : Word, x.length = nTerm.eval ρ σ → C.eval x = f x))

/-- Exact semantic adequacy of `circuitLBForm` and `circuitLBWitnessedForm`. -/
theorem secondOrderCircuitLBSemantics_holds : SecondOrderCircuitLBSemantics :=
  ⟨fun hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s ρ σ hs f fBit hfc hfw hf =>
     eval_circuitLBForm_iff hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s ρ σ hs f fBit hfc hfw hf,
   fun hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s ρ σ hs f fBit hfc hfw hf =>
     eval_circuitLBWitnessedForm_iff hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s ρ σ hs f fBit
       hfc hfw hf⟩

/-! ## Section 2: Tier-by-Tier Bounded-Arithmetic Horizon Predicates (`V⁰` through `S²₂`) -/

/-- **Tier 1 (`V⁰`, `AC⁰`-witnessing):**
1. Exact `AC⁰` single-round witnessing for `V⁰` `Σ^B_1` proofs;
2. Strict separation `V⁰ ⊊ VTC⁰` (`V⁰ ⊬ Parity` vs. `VTC⁰ ⊢ Parity, Majority, PHP`);
3. Unconditional impossibility of witnessed circuit lower bounds in `V⁰` for linear-size circuits;
4. Krajíček–Pich `AC⁰` KPT refutation barrier for `∀C ∃x ∀w` lower bounds in `V⁰`. -/
def V0HorizonTier : Prop :=
  (∀ lenTerm φ, V0CalcProof [] [] [.bExStr 1 lenTerm φ] →
    ∃ G, AC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
  ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
  (∀ lenTerm fBit,
    (∀ n : Nat,
      let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
      n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
    IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
  (∀ {cVar xVar wVar : Nat} {nTerm sTerm : NumTerm},
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
    ∀ (f : Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
        AC0RefutationResistant f s →
        IsEmpty (SecondOrderKPTProof .v0
          [(cVar, circuitEncLenTerm nTerm sTerm)]
          [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]))

/-- Proof of Tier 1 (`V⁰`) of the bounded-arithmetic horizon atlas. -/
theorem v0HorizonTier_holds : V0HorizonTier :=
  ⟨v0Calc_sigmaB1_witnessing_in_ac0,
   ⟨fun _ _ _ => Nonempty.map (v0Calc_to_theory .vtc0),
    ⟨vtc0_proves_parity_comprehension⟩, ⟨vtc0_proves_php⟩, v0_cannot_prove_parity_calc⟩,
   v0_cannot_prove_witnessed_lb_unconditional,
   fun hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes =>
     v0_cannot_prove_circuitLB_of_ac0_refutation_resistant
       hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes⟩

/-- **Tier 2 (`VTC⁰ ≡ TC⁰-Frege`, `TC⁰`-witnessing):**
1. Exact `TC⁰` single-round witnessing for `VTC⁰` `Σ^B_1` proofs;
2. Pich's `VTC⁰` conditional unprovability under general `TC0PRF`s;
3. Depth-3 `TC⁰`-PRF specialization (`TC0Depth3PRF`);
4. Witnessed circuit lower-bound collapse of all polynomial-size `BoolCircuitDAG`s into `InTC0`;
5. Krajíček–Pich `TC⁰` KPT refutation barrier for `∀C ∃x ∀w` lower bounds in `VTC⁰`. -/
def VTC0HorizonTier : Prop :=
  (∀ lenTerm φ, VTC0Proof [] [] [.bExStr 1 lenTerm φ] →
    ∃ G, TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
  (∀ {d A k : Nat} {invDenom : Nat → Nat} {tVar mVar cVar xVar wVar : Nat}
    {nTerm pow2Term sTerm : NumTerm} (F : TC0PRF d A k), TC0PRFSecure F invDenom →
    tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
    mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
    sTerm.hasStrVar tVar = false →
    nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
    sTerm.hasStrVar mVar = false →
    nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
    sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
    sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
    sTerm.hasStrVar wVar = false →
    ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
    ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
      (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
      (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
      ∀ (P : Word → Bool), InUniformTC0 P →
        LargeDensity (fun _ T => P T) invDenom →
        (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
          satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
            premForm = true) →
        IsEmpty (SecondOrderKPTProof .vtc0
          [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
          [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
           premForm,
           circuitWellFormedForm cVar nTerm sTerm
             (max (max nTerm.maxVar sTerm.maxVar)
               (ttBitAtWord tVar mVar xVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
          [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
  (∀ lenTerm fBit,
    VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
    ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
      (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
      (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
      (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
      (∀ n, n + (B n).gates.length ≤
        lenTerm.evalLen (fun _ => 0)
          (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
      InTC0 L) ∧
  (∀ {cVar xVar wVar : Nat} {nTerm sTerm : NumTerm},
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
    ∀ (f : Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
        TC0RefutationResistant f s →
        IsEmpty (SecondOrderKPTProof .vtc0
          [(cVar, circuitEncLenTerm nTerm sTerm)]
          [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]))

/-- Proof of Tier 2 (`VTC⁰`) of the bounded-arithmetic horizon atlas. -/
theorem vtc0HorizonTier_holds : VTC0HorizonTier :=
  ⟨vtc0_sigmaB1_witnessing_in_tc0,
   fun F hSec htm htc htx htw hmc hmx hmw hcx hcw hxw htn htp hts hmn hmp hms hcn hcp hcs hxn hxp
       hxs hwn hwp hws premForm hprem ρ n₀ hn hp2 hs P hP hLrg hPrem =>
     vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf F hSec
       htm htc htx htw hmc hmx hmw hcx hcw hxw htn htp hts hmn hmp hms hcn hcp hcs hxn hxp
       hxs hwn hwp hws premForm hprem ρ n₀ hn hp2 hs P hP hLrg hPrem,
   fun lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen =>
     vtc0_witnessed_lb_collapses_to_tc0 lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen,
   fun hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes =>
     vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes⟩

/-- **Tier 3 (`VNC¹ ≡ Frege`, `NC¹`-witnessing):**
1. Syntactic inclusions `VTC⁰ ⊆ VNC¹ ⊆ V¹` and exact `NC¹` single-round witnessing;
2. Pich's `VNC¹` (`≡ Frege`) conditional unprovability under `NC1PRF`s;
3. Witnessed circuit lower-bound collapse of all polynomial-size `BoolCircuitDAG`s into `InNC1`;
4. Krajíček–Pich `NC¹` KPT refutation barrier for `∀C ∃x ∀w` lower bounds in `VNC¹`. -/
def VNC1HorizonTier : Prop :=
  ((∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
   (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
   (∀ lenTerm φ, VNC1Proof [] [] [.bExStr 1 lenTerm φ] →
     ∃ G, NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
       ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true)) ∧
  (∀ {c d A k : Nat} {invDenom : Nat → Nat} {tVar mVar cVar xVar wVar : Nat}
    {nTerm pow2Term sTerm : NumTerm} (F : NC1PRF c d A k), NC1PRFSecure F invDenom →
    tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
    mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
    sTerm.hasStrVar tVar = false →
    nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
    sTerm.hasStrVar mVar = false →
    nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
    sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
    sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
    sTerm.hasStrVar wVar = false →
    ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
    ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
      (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
      (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
      ∀ (P : Word → Bool), InUniformNC1 P →
        LargeDensity (fun _ T => P T) invDenom →
        (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
          satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
            premForm = true) →
        IsEmpty (SecondOrderKPTProof .vnc1
          [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
          [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
           premForm,
           circuitWellFormedForm cVar nTerm sTerm
             (max (max nTerm.maxVar sTerm.maxVar)
               (ttBitAtWord tVar mVar xVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
          [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
  (∀ lenTerm fBit,
    VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
    ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
      (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
      (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
      (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
      (∀ n, n + (B n).gates.length ≤
        lenTerm.evalLen (fun _ => 0)
          (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
      InNC1 L) ∧
  (∀ {cVar xVar wVar : Nat} {nTerm sTerm : NumTerm},
    cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
    nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
    nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
    nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
    ∀ (f : Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
        NC1RefutationResistant f s →
        IsEmpty (SecondOrderKPTProof .vnc1
          [(cVar, circuitEncLenTerm nTerm sTerm)]
          [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]))

/-- Proof of Tier 3 (`VNC¹`) of the bounded-arithmetic horizon atlas. -/
theorem vnc1HorizonTier_holds : VNC1HorizonTier :=
  ⟨⟨fun _ _ _ => Nonempty.map vtc0_to_vnc1,
    fun _ _ _ => Nonempty.map vnc1_to_v1,
    vnc1_sigmaB1_witnessing_in_nc1⟩,
   fun F hSec htm htc htx htw hmc hmx hmw hcx hcw hxw htn htp hts hmn hmp hms hcn hcp hcs hxn hxp
       hxs hwn hwp hws premForm hprem ρ n₀ hn hp2 hs P hP hLrg hPrem =>
     vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf F hSec
       htm htc htx htw hmc hmx hmw hcx hcw hxw htn htp hts hmn hmp hms hcn hcp hcs hxn hxp
       hxs hwn hwp hws premForm hprem ρ n₀ hn hp2 hs P hP hLrg hPrem,
   fun lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen =>
     vnc1_witnessed_lb_collapses_to_nc1 lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen,
   fun hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes =>
     vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
       hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes⟩

/-- **Tier 4 (`V¹` / `PV₁` / `S¹₂`, `FP` & KPT witnessing):**
1. Exact `V¹ ↔ BinaryMachine FP / P` witnessing and the uniform hierarchy
   `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P` with reverse-mathematics collapse theorems (`VTC⁰ ⊢ BFV → NC¹ = TC⁰`,
   `VTC⁰ = V¹ → P = TC⁰`, `VNC¹ = V¹ → P = NC¹`);
2. `S¹₂` explicit-function `PV₁` refuter extraction;
3. Unconditional relativized `S¹₂(α)` circuit-LB and `WPHP` unprovability;
4. Conditional unprovability of truth-table lower bounds in `S¹₂` under PRFs. -/
def V1PV1S12HorizonTier : Prop :=
  ((∀ lenTerm φ, V1Proof [] [] [.bExStr 1 lenTerm φ] →
      ∃ G, InBM_FP G ∧
        (∀ x, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
        ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
    (∀ L, InBM_P L ↔ ProvablyDefinesLang .v1 L) ∧
    ((∀ L, InUniformAC0 L → InUniformTC0 L) ∧
     (∀ L, InUniformTC0 L → InUniformNC1 L) ∧
     (∀ L, InUniformNC1 L → InBM_P L) ∧
     (InUniformTC0 AC0ParityLowerBound.parityWord ∧ ¬ InUniformAC0 AC0ParityLowerBound.parityWord)) ∧
    ((∀ spec Y, spec.hasStrVar Y = false →
        Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) →
      ∀ L, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L)) ∧
  (∀ f sizeBd : PV1Func false 1, S12Proof [] [PNP.RazborovUnprovability.circuitLBForm f sizeBd] →
    ∃ r : PV1Func false 1, IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
      (fun N => evalPV1Pure sizeBd (fun _ => N))
      (fun N C => evalPV1Pure r (fun _ => pairNat N C))) ∧
  (¬ Nonempty (PNP.RelativizedBoundedArithmetic.S12AlphaProof 1 []
      [PNP.RelativizedBoundedArithmetic.wphpForm])) ∧
  (∀ (sizeBd : PV1Func false 1) (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N)))
    (invDenom : Nat → Nat), DemiSecurePRF F IsSigma0bTableTest invDenom →
    ∀ premise : BussForm 1, IsSigma0b premise = true →
      LargeDensity (tableSigma0bProp premise) invDenom →
      ¬ S12Proof [] [tableLBForm premise sizeBd])

/-- Proof of Tier 4 (`V¹` / `PV₁` / `S¹₂`) of the bounded-arithmetic horizon atlas. -/
theorem v1PV1S12HorizonTier_holds : V1PV1S12HorizonTier :=
  ⟨⟨v1_sigmaB1_witnessing_in_bm_fp, inBM_P_iff_provablyDefinesLang_v1,
    ac0_strictly_below_tc0_sub_nc1_sub_p, vtc0_proves_bfv_implies_nc1_eq_tc0⟩,
   bounded_arithmetic_barrier.1,
   bounded_arithmetic_barrier.2.2.2.2.1,
   fun sizeBd F invDenom hSec premise h0 hL =>
     (bounded_arithmetic_barrier.2.2.2.2.2 sizeBd F invDenom hSec premise h0 hL).1⟩

/-- **Tier 5 (`APC₁ = PV₁ + dWPHP`, Feasible Construction Phase Transition):**
1. Müller–Pich `APC₁` constructive refuter extraction for `AC⁰` parity lower bounds;
2. Unconditional monotone break-table density (`1/4`) powering the non-PRF barrier below `TC⁰`;
3. Sharp depth separation (`Depth-3 TC⁰` vs. `Depth-2` poly-weight `TC⁰`);
4. Consistency of `PV₁` and `APC₁` together with the `⟨EF, R⟩` natural-proofs barrier on `tt(f, s)`. -/
def APC1HorizonTier : Prop :=
  (∀ (sizeBd : PV1Func false 1),
    PV1DWPHPProof false [] [] (lbTargetQF parityPV1 sizeBd) →
    ∀ t : Nat, ∃ (B_amp : PolyBound) (refFn : PV1Func false 2),
      BMPolyTimeFn
        (fun w => natToBits (evalPV1Pure refFn (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec w))) ∧
      ∀ (N C N_bits : Nat),
        C ≤ evalPV1Pure sizeBd (fun _ => N) →
        B_amp.eval (bitLen (pairNat N C)) ≤ N_bits →
        2 ^ t *
          ((List.range (2 ^ N_bits)).filter (fun coins =>
            let x := evalPV1Pure refFn (consEnv coins (fun _ => pairNat N C))
            !(decide (x ≤ N ∧
              evalCircuitNat C x ≠ evalPV1Pure parityPV1 (fun _ => x))))).length ≤
          (2 ^ N_bits)) ∧
  (∀ {n : Nat}, 1 ≤ n →
    4 * (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => monotoneBreakTable n T = true)).card =
      2 ^ (2 ^ n)) ∧
  (InDepth3TC0 (keyedDepth3TC0Family []) ∧ ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])) ∧
  (∀ (R : PNP.ExtendedFregeTFNPWitnessing.CircuitTFNP)
    {s invDenom : Nat → Nat}, (∀ n, 1 ≤ s n) →
    (F : PRFEnsemble s) → PRFSecure F invDenom →
    (D : TruthTableProperty) →
    ¬ (ConstructiveProperty D ∧ LargeDensity D invDenom ∧
        PNP.ProofComplexityGenerators.CertifiesCircuitLB
          (PNP.ExtendedFregeTFNPWitnessing.efTFNPSystem R) s D)) ∧
  (pv1BoundedArithTheory.Consistent ∧ apc1BoundedArithTheory.Consistent)

/-- Proof of Tier 5 (`APC₁`) of the bounded-arithmetic horizon atlas. -/
theorem apc1HorizonTier_holds : APC1HorizonTier :=
  ⟨muller_pich_grand_synthesis.1,
   muller_pich_grand_synthesis.2.1,
   muller_pich_grand_synthesis.2.2.1,
   muller_pich_tt_proof_complexity_phase_transition.2.2.2.1,
   muller_pich_grand_synthesis.2.2.2⟩

/-- **Tier 6 (`S²₂`, `FP^{NP}` witnessing & Razborov barrier):**
1. `S²₂` `FP^{NP}` refuter extraction for `NP` circuit lower bounds;
2. Conditional unprovability in `S²₂` under `PRFSecure` ensembles via `CodeSimulation`;
3. Complete `BoundedArithmeticBarrier` (Razborov / Krajíček / Pich). -/
def S22HorizonTier : Prop :=
  (∀ (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1),
    S22Proof [] [satCircuitLBForm ver witBd sizeBd] →
    ∃ M : FPNPFunc, ∀ N C : Nat, C ≤ evalPV1Pure sizeBd (fun _ => N) →
      fstNat (evalFPNP M (pairNat N C)) ≤ N ∧
      NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
        (fstNat (evalFPNP M (pairNat N C))) (sndNat (evalFPNP M (pairNat N C)))) ∧
  (∀ (premise : BussForm 1) (sizeBd : PV1Func false 1) {S invDenom : Nat → Nat},
    IsSigma0b premise = true →
    CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)) →
    ∀ (F : PRFEnsemble S), PRFSecure F invDenom →
      ConstructiveProperty (tableSigma0bProp premise) →
      LargeDensity (tableSigma0bProp premise) invDenom →
      ¬ S22Proof [] [tableLBForm premise sizeBd]) ∧
  BoundedArithmeticBarrier

/-- Proof of Tier 6 (`S²₂`) of the bounded-arithmetic horizon atlas. -/
theorem s22HorizonTier_holds : S22HorizonTier :=
  ⟨bounded_arithmetic_barrier.2.1,
   fun premise sizeBd _ _ h0 hsim F hSec hCons hLarge =>
     s22_cannot_prove_natural_lb_under_secure_prf_ensemble premise sizeBd h0 hsim F hSec hCons hLarge,
   bounded_arithmetic_barrier⟩

/-! ## Section 3: Grand Bounded-Arithmetic Unprovability Horizon Atlas -/

/-- **Grand Bounded-Arithmetic Unprovability Horizon Atlas
(`bounded_arithmetic_unprovability_horizon_atlas`):**
unifies the complete six-tier bounded-arithmetic witnessing and circuit lower-bound unprovability
spectrum in one kernel-checked theorem:

- **Semantic Adequacy:** `circuitLBForm` and `circuitLBWitnessedForm` faithfully express genuine
  Boolean circuit non-computability (`SecondOrderCircuitLBSemantics`),
- **Tier 1 (`V⁰`):** `AC⁰` witnesses, strict separation `V⁰ ⊊ VTC⁰`, unconditional impossibility
  of witnessed linear-size lower bounds, and `AC⁰` KPT refutation barrier (`V0HorizonTier`),
- **Tier 2 (`VTC⁰ ≡ TC⁰-Frege`):** `TC⁰` witnesses, conditional unprovability under `TC⁰`-PRFs,
  witnessed lower-bound collapse into `InTC0`, and `TC⁰` KPT refutation barrier (`VTC0HorizonTier`),
- **Tier 3 (`VNC¹ ≡ Frege`):** `NC¹` witnesses, `VTC⁰ ⊆ VNC¹ ⊆ V¹`, conditional unprovability under
  `NC¹`-PRFs, witnessed lower-bound collapse into `InNC1`, and `NC¹` KPT refutation barrier
  (`VNC1HorizonTier`),
- **Tier 4 (`V¹` / `PV₁` / `S¹₂`):** `FP`/`P` and KPT witnesses, `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P`,
  relativized `S¹₂(α)` `WPHP` unprovability, and `S¹₂` PRF barrier (`V1PV1S12HorizonTier`),
- **Tier 5 (`APC₁`):** feasible constructive `AC⁰`/monotone lower bounds via `dWPHP`, sharp
  `Depth-2` vs. `Depth-3 TC⁰` phase transition, and `⟨EF, R⟩` barrier (`APC1HorizonTier`),
- **Tier 6 (`S²₂`):** `FP^{NP}` witnesses and the Razborov unprovability barrier under `CodePRF`
  and `PRFSecure` ensembles (`S22HorizonTier`). -/
theorem bounded_arithmetic_unprovability_horizon_atlas :
    SecondOrderCircuitLBSemantics ∧
    V0HorizonTier ∧
    VTC0HorizonTier ∧
    VNC1HorizonTier ∧
    V1PV1S12HorizonTier ∧
    APC1HorizonTier ∧
    S22HorizonTier :=
  ⟨secondOrderCircuitLBSemantics_holds,
   v0HorizonTier_holds,
   vtc0HorizonTier_holds,
   vnc1HorizonTier_holds,
   v1PV1S12HorizonTier_holds,
   apc1HorizonTier_holds,
   s22HorizonTier_holds⟩

/-- **Extended Classical Barriers + Strong Second-Order Bounded Arithmetic Synthesis:**
pairs the Four-Barriers `P` vs. `NP` synthesis (Relativization, Natural Proofs, Algebrization,
and `PV₁`/`S¹₂`/`S²₂` Bounded Arithmetic) directly with the `V⁰` / `VTC⁰` / `VNC¹` witnessing
and conditional unprovability horizon. -/
theorem p_vs_np_extended_bounded_arith_barriers_synthesis :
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
    (V0HorizonTier ∧ VTC0HorizonTier ∧ VNC1HorizonTier ∧
      V1PV1S12HorizonTier ∧ APC1HorizonTier ∧ S22HorizonTier) :=
  ⟨four_barriers_p_vs_np_grand_synthesis.1,
   four_barriers_p_vs_np_grand_synthesis.2.1,
   four_barriers_p_vs_np_grand_synthesis.2.2.1,
   ⟨v0HorizonTier_holds, vtc0HorizonTier_holds, vnc1HorizonTier_holds,
    v1PV1S12HorizonTier_holds, apc1HorizonTier_holds, s22HorizonTier_holds⟩⟩

end PNP.BoundedArithUnprovabilityHorizonAtlas
