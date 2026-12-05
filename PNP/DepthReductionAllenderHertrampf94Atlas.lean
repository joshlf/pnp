/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AH94SharpnessAndWitnessTheorem
import PNP.BeigelTaruiACCToSymPlusTheorem
import PNP.AllenderGorePermanentUniformLBTheorem
import PNP.AC0ParityLowerBound
import PNP.WilliamsACC0Bridge
import PNP.GrandBarrierSynthesis

/-!
# Unified Allender–Hertrampf (1994) Depth Reduction Atlas

This module is the fourth and capstone file formalizing:

> Eric Allender and Ulrich Hertrampf,
> *"Depth Reduction for Circuits of Unbounded Fan-in"*,
> *Information and Computation* **112**(2):217–238 (August 1994),
> `doi:10.1006/inco.1994.1057`
> (preliminary version in *15th MFCS '90*, LNCS 452, `doi:10.1007/bfb0029603`).

Building on `PNP.AH94UniformCircuitAndPolyCore`, `PNP.AH94Depth3ReductionTheoremCore`, and
`PNP.AH94SharpnessAndWitnessTheorem`, this module connects the `DLOGTIME`-uniform depth-3
`SYM⁺` reduction, uniformity-preservation index translation, three sharpness contrasts, and four
executable `decide` witnesses to five live public `PNP` modules:

## Five Live Public `PNP` Bridges

1. **Bridge 1 (`ah94_bridge_beigel_tarui`, `PNP.BeigelTaruiACCToSymPlusTheorem`):**
   Defines an exact circuit translator `ahToBeigelTaruiCircuit` from
   `AH94UniformCircuitAndPolyCore.UniformAC0ModCircuit m` into `WilliamsACC0Bridge.ACC0Circuit m`
   preserving well-formedness, gate count, and evaluation on every binary word, and directly
   contrasts Allender–Hertrampf's `DLOGTIME`-uniform depth-3 `SYM⁺` compilation (with explicit
   `O(log S)`-bit affine-shift derandomization and preserved `IsDlogtimeUniform`/`IsPUniform`
   descriptions) against Beigel–Tarui's non-uniform `ACC⁰[m] ⊆ SYM⁺` and sharp prime-power
   `ACC⁰[p^e] ⊆ SYM⁺` compilations on the translated circuit family.
2. **Bridge 2 (`ah94_bridge_allender_gore_permanent`, `PNP.AllenderGorePermanentUniformLBTheorem`):**
   Wires `InDlogtimeAC0Mod` directly through `ah94_family_implies_ag_dlogtime` into Allender–Gore's
   uniform `ACC⁰[m]` lower-bound pipeline, yielding subexponential uniform `ACC⁰[m]` lower bounds
   for `InBM_NTIME (2^n)` (`diagLang`), `CountPost` (`agStdDiagCount`), and `Permanent`
   (`PermBitLang`), super-quasipolynomial lower bounds for `PP` (`PermThresholdLang`) and `C_=P`
   (`PermZeroLang`), sharpened linear-in-depth `Ω(1/d)` prime-power bounds, canonical non-prime-power
   composite moduli `m ∈ {6, 10, 12, 30}`, and the unconditional zero-bridge-hypothesis
   `CanonicalDCLUniformACC0` separation.
3. **Bridge 3 (`ah94_bridge_ac0_parity`, `PNP.AC0ParityLowerBound`):**
   Contrasts Allender–Hertrampf's `DLOGTIME`-uniform depth-3 `SYM⁺` reduction (where `PARITY`
   already admits a degree-`1`, linear-size `DLOGTIME`-uniform depth-1 `SYM⁺` circuit) with
   `PARITY ∉ AC⁰` (`parity_not_in_AC0`), the exact `2 ^ (n - 1)` depth-2 `DNF`/`CNF` exponential
   lower bounds (`parity_dnf_requires_exp_terms`, `parity_cnf_requires_exp_clauses`), and
   `ah94_parity_escapes_depth2_ac0`.
4. **Bridge 4 (`ah94_bridge_williams_acc0`, `PNP.WilliamsACC0Bridge`):**
   Compiles every `AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n` directly into
   `WilliamsACC0Bridge.SymPlusCircuit n` via `ahSymPlusToWilliams` preserving degree, size, weight
   bound, and exact word evaluation, proving that every compiled Allender–Hertrampf depth-3 `SYM⁺`
   family admits exact Fast Zeta Transform truth-table evaluation (`fastZetaNat`), and pairing this
   with `symPlus_sat_beats_brute_force`, `williams_symPlus_implies_nexp_lower_bound`, and the `TC⁰`
   monomial-count barrier (`symPlus_degree_monomial_barrier`).
5. **Bridge 5 (`ah94_bridge_grand_barrier_synthesis`, `PNP.GrandBarrierSynthesis`, Peano-isolated):**
   Unites Allender–Hertrampf's uniform depth-3 reduction, uniformity preservation, and sharpness
   contrasts with the constructive active-variable SAT and choice-free Shannon non-uniform lower
   bound conjuncts of `unconditional_constructive_separations_choice_free` and the four-barrier
   synthesis `four_barrier_and_escape_route_synthesis`.

## Scope & Assumption Boundary

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` premise is isolated strictly to
Bridge 5 (`ah94_bridge_grand_barrier_synthesis`) and the unified atlas capstone
(`depth_reduction_allender_hertrampf94_atlas`). All three core Allender–Hertrampf modules, all
three sharpness contrasts, all four executable `decide` witnesses, and Bridges 1–4 are completely
independent of Peano consistency.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DepthReductionAllenderHertrampf94Atlas

open PNP.AH94UniformCircuitAndPolyCore
open PNP.AH94Depth3ReductionTheoremCore
open PNP.AH94SharpnessAndWitnessTheorem
open PNP.AllenderGoreUniformACCCore
open PNP.AllenderGoreSymPlusSimulationCore
open PNP.AllenderGorePermanentUniformLBTheorem
open PNP.BeigelTarui
open PNP.AC0ParityLowerBound
open PNP.WilliamsPolynomialMethod (monomialMask popcount maskToWord wordToMask maskToWord_length
  wordToMask_lt wordToMask_maskToWord)
open PNP.WilliamsACC0Bridge
open PNP.WilliamsBinaryInstantiation (InBM_NTIME diagLang)
open PNP.EasyWitnessWilliamsBridge (WilliamsComplexitySystem SuccinctTableVerifier HasEasyWitnesses
  DefectCircuitSpec)
open PNP.ConstructiveKarpLipton (wordsOfLen wordAssignment)

/-! ## Section 1: Bridge 1 — Exact Translation to `BeigelTaruiACCToSymPlusTheorem` -/

/-- Reindex a `WilliamsACC0Bridge.SymPlusCircuit n` along an equality `h : n = n'`. -/
def castSymPlus {n n' : Nat} (h : n = n') (SP : SymPlusCircuit n) : SymPlusCircuit n' :=
  h ▸ SP

/-- Exact word-evaluation preservation under `castSymPlus`. -/
theorem castSymPlus_evalWord {n n' : Nat} (h : n = n') (SP : SymPlusCircuit n) (w : AHWord) :
    (castSymPlus h SP).evalWord w = SP.evalWord w := by
  subst h; rfl

/-- Exact parameter preservation under `castSymPlus`. -/
theorem castSymPlus_params {n n' : Nat} (h : n = n') (SP : SymPlusCircuit n) :
    (castSymPlus h SP).deg = SP.deg ∧
    (castSymPlus h SP).weightBound = SP.weightBound ∧
    (castSymPlus h SP).terms.length = SP.terms.length := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- Translate an `AH94UniformCircuitAndPolyCore.AC0ModGateOp m` into a
`WilliamsACC0Bridge.ACC0GateOp`. -/
def ahToBeigelTaruiGate {m : Nat} : AC0ModGateOp m → ACC0GateOp
  | .const b => .const b
  | .input i => .input i
  | .not u => .neg u
  | .and us => .andGate us
  | .or us => .orGate us
  | .modM us => .modGate us

/-- Translate an `AH94UniformCircuitAndPolyCore.UniformAC0ModCircuit m` into a
`WilliamsACC0Bridge.ACC0Circuit m` preserving variable count, gate count, and output wire. -/
def ahToBeigelTaruiCircuit {m : Nat} (C : UniformAC0ModCircuit m) : ACC0Circuit m where
  varCount := C.varCount
  gates := C.gates.map ahToBeigelTaruiGate
  output := C.output

private theorem list_filter_length_eq_map_ite_sum {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = (l.map fun a => if p a then 1 else 0).sum
  | [] => rfl
  | a :: as => by
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a with
      | true =>
          simp only [↓reduceIte, List.length_cons]
          rw [list_filter_length_eq_map_ite_sum p as, Nat.add_comm]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact list_filter_length_eq_map_ite_sum p as

private theorem eval_ahToBeigelTaruiGate (m : Nat) (x : AHWord) (prev : List Bool)
    (g : AC0ModGateOp m) :
    (ahToBeigelTaruiGate g).eval m x prev = evalAC0ModGate m x prev g := by
  cases g with
  | const b => rfl
  | input i => rfl
  | not u => rfl
  | and us => rfl
  | or us => rfl
  | modM us =>
      simp only [ahToBeigelTaruiGate, ACC0GateOp.eval, evalAC0ModGate]
      rw [list_filter_length_eq_map_ite_sum (OracleCircuit.lookup prev) us]
      rfl

private theorem acc0EvalGates_map_ahToBeigelTaruiGate (m : Nat) (x : AHWord) :
    ∀ (gs : List (AC0ModGateOp m)) (prev : List Bool),
      acc0EvalGates m x (gs.map ahToBeigelTaruiGate) prev = evalAC0ModGatesAux m x gs prev
  | [], _ => rfl
  | g :: gs, prev => by
      simp only [List.map_cons, acc0EvalGates, List.foldl_cons, evalAC0ModGatesAux,
        eval_ahToBeigelTaruiGate]
      exact acc0EvalGates_map_ahToBeigelTaruiGate m x gs _

/-- Exact evaluation agreement between `ahToBeigelTaruiCircuit C` and `C` on every binary word. -/
theorem ahToBeigelTaruiCircuit_eval {m : Nat} (C : UniformAC0ModCircuit m) (x : AHWord) :
    (ahToBeigelTaruiCircuit C).eval x = C.eval x := by
  unfold ACC0Circuit.eval UniformAC0ModCircuit.eval UniformAC0ModCircuit.evalAll
  change (getElem? (acc0EvalGates m x (C.gates.map ahToBeigelTaruiGate) []) C.output).getD false = _
  rw [acc0EvalGates_map_ahToBeigelTaruiGate]

/-- `ahToBeigelTaruiCircuit` preserves circuit well-formedness. -/
theorem ahToBeigelTaruiCircuit_wellFormed {m : Nat} {C : UniformAC0ModCircuit m}
    (hwf : C.WellFormed) : (ahToBeigelTaruiCircuit C).WellFormed := by
  refine ⟨by simpa [ahToBeigelTaruiCircuit] using hwf.1, fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [ahToBeigelTaruiCircuit] using i.isLt
  have hv := hwf.2 i.val hi
  simp only [ahToBeigelTaruiCircuit, List.getElem_map]
  cases h : C.gates[i.val] <;>
    simp [ahToBeigelTaruiGate, ACC0GateOp.valid, AC0ModGateOp.valid, h] at hv ⊢ <;>
    exact hv

/-- `ahToBeigelTaruiCircuit` preserves gate count identically. -/
theorem ahToBeigelTaruiCircuit_size {m : Nat} (C : UniformAC0ModCircuit m) :
    (ahToBeigelTaruiCircuit C).gates.length = C.size := by
  simp [ahToBeigelTaruiCircuit, UniformAC0ModCircuit.size]

/-- **Bridge 1 (`ah94_bridge_beigel_tarui`):**
Contrasts Allender–Hertrampf (1994)'s `DLOGTIME`-uniform depth-3 `SYM⁺` compilation directly
against Beigel–Tarui (1994)'s non-uniform `ACC⁰[m] ⊆ SYM⁺` and sharp prime-power
`ACC⁰[p^e] ⊆ SYM⁺` compilations (`PNP.BeigelTaruiACCToSymPlusTheorem`):
1. Every `UniformAC0ModCircuit m` translates via `ahToBeigelTaruiCircuit` into a well-formed
   `ACC0Circuit m` with identical evaluation and gate count;
2. Every depth-`d`, size-`S(n)` `DLOGTIME`-uniform `ACC⁰[m]` family (`m ≥ 2`, `n ≤ S(n)`) admits
   BOTH Allender–Hertrampf's explicit `DLOGTIME`-uniform depth-3 `SYM⁺` compilation
   (`InDlogtimeDepth3SymPlus`) AND pointwise non-uniform Beigel–Tarui `SymPlusCircuit`
   compilation at every input length `n`;
3. For every prime power `m = p ^ e`, BOTH Allender–Hertrampf (`6 * d + 10`) and Beigel–Tarui
   (`d + 1`) achieve strictly linear-in-depth polylogarithmic degree exponents, while Allender–Hertrampf
   further preserves explicit `DLOGTIME`-uniformity via `O(log S)`-bit affine-shift derandomization. -/
theorem ah94_bridge_beigel_tarui :
    (∀ {m : Nat} (C : UniformAC0ModCircuit m), C.WellFormed →
      (ahToBeigelTaruiCircuit C).WellFormed ∧
      (ahToBeigelTaruiCircuit C).gates.length = C.size ∧
      (∀ x : AHWord, (ahToBeigelTaruiCircuit C).eval x = C.eval x)) ∧
    (∀ {m d : Nat}, 2 ≤ m → ∀ {S : Nat → Nat} {L : AHWord → Bool},
      (∀ n, n ≤ S n) → InDlogtimeAC0Mod m d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahCompositeDegCeiling d m (S n))
        (fun n => ahCompositeSizeCeiling d m (S n) n)
        (fun n => ahCompositeWeightCeiling d m (S n))
        (ahCompositeTotalGates d m S) L ∧
      (∀ n : Nat, ∃ SP : SymPlusCircuit n,
        ∀ w : AHWord, w.length = n → SP.evalWord w = L w)) ∧
    (∀ {p e d : Nat}, p.Prime → 1 ≤ e → ∀ {S : Nat → Nat} {L : AHWord → Bool},
      InDlogtimeAC0Mod (p ^ e) d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahPrimePowDegCeiling d p e (S n))
        (fun n => ahPrimePowSizeCeiling d p e (S n) n)
        (fun n => ahPrimePowWeightCeiling p e (S n))
        (ahPrimePowTotalGates d p e S) L ∧
      (∀ n : Nat, ∃ SP : SymPlusCircuit n,
        SP.weightBound ≤ p * max (6 * (n + 1)) 1 ∧
        SP.terms.length ≤ (n + 1) ^ SP.deg ∧
        ∀ w : AHWord, w.length = n → SP.evalWord w = L w)) := by
  refine ⟨fun C hwf => ⟨ahToBeigelTaruiCircuit_wellFormed hwf,
      ahToBeigelTaruiCircuit_size C, ahToBeigelTaruiCircuit_eval C⟩, ?_, ?_⟩
  · intro m d hm S L hnS hF
    refine ⟨ah94_uniform_acc0_to_depth3_symplus.1 m d hm S L hnS hF, fun n => ?_⟩
    rcases hF with ⟨F⟩
    let Cbt := ahToBeigelTaruiCircuit (F.circ n)
    have hwf := ahToBeigelTaruiCircuit_wellFormed (F.wf n)
    obtain ⟨SP, _, _, _, _, _, hword, _⟩ := beigelTarui_acc0_subset_symPlus hm Cbt hwf
    have hvc : Cbt.varCount = n := F.varCount_eq n
    refine ⟨castSymPlus hvc SP, fun w hw => ?_⟩
    rw [castSymPlus_evalWord hvc SP w, hword w (hw.trans hvc.symm), ahToBeigelTaruiCircuit_eval]
    have hdec := F.decides w
    rwa [hw] at hdec
  · intro p e d hp he S L hF
    refine ⟨ah94_uniform_acc0_to_depth3_symplus.2 p e d hp he S L hF, fun n => ?_⟩
    rcases hF with ⟨F⟩
    let Cbt := ahToBeigelTaruiCircuit (F.circ n)
    have hwf := ahToBeigelTaruiCircuit_wellFormed (F.wf n)
    obtain ⟨SP, hdeg, hwb, hpk, hlen, _, hword, _⟩ :=
      beigelTarui_acc0_primePow_subset_symPlus hp he Cbt hwf
    have hvc : Cbt.varCount = n := F.varCount_eq n
    obtain ⟨hp_deg, hp_wb, hp_len⟩ := castSymPlus_params hvc SP
    refine ⟨castSymPlus hvc SP, ?_, ?_, fun w hw => ?_⟩
    · rw [hp_wb, hwb, hvc]
      have hpk' := hpk
      rw [hvc] at hpk'
      exact hpk'
    · rw [hp_len, hp_deg, ← hvc, hdeg]
      exact hlen
    · rw [castSymPlus_evalWord hvc SP w, hword w (hw.trans hvc.symm), ahToBeigelTaruiCircuit_eval]
      have hdec := F.decides w
      rwa [hw] at hdec

/-! ## Section 2: Bridge 2 — Direct Wiring into `AllenderGorePermanentUniformLBTheorem` -/

/-- **Bridge 2 (`ah94_bridge_allender_gore_permanent`):**
Wires Allender–Hertrampf (1994)'s `InDlogtimeAC0Mod` directly into Allender–Gore (1994)'s uniform
`ACC⁰[m]` permanent and counting-class lower-bound pipeline (`PNP.AllenderGorePermanentUniformLBTheorem`):
1. Subexponential `InDlogtimeAC0Mod m d S` (`S n ≤ agCompositeSubexpSize d m n`) cannot decide
   `diagLang ∈ InBM_NTIME (2^n)`, `agStdDiagCount` (`CountPost`), or `PermBitLang` (`Permanent`);
2. Quasipolynomial `InDlogtimeAC0Mod m d_in (agQuasipolySize r_in)` cannot decide
   `PermThresholdLang` (`PP`) or `PermZeroLang` (`C_=P`);
3. For every prime power `m = p ^ e`, the sharpened linear-in-depth `Ω(1/d)` subexponential ceiling
   `agPrimePowSubexpSize d n = 2 ^ ⌊n^{1 / (6*d + 12)}⌋` separates `diagLang`, `agStdDiagCount`,
   and `PermBitLang` from `InDlogtimeAC0Mod (p ^ e) d S`;
4. Unconditionally (zero bridge hypotheses), `agDiagDCL` escapes `CanonicalDCLUniformACC0`, and
   the four canonical composite moduli `6, 10, 12, 30` are all certified non-prime-powers. -/
theorem ah94_bridge_allender_gore_permanent :
    (∀ {m d d_in d_perm d_diag r_in r_perm r_diag : Nat}, 2 ≤ m →
      ∀ (S_sub S_pIn S_pOut : Nat → Nat),
        AGMachineSimulationBridge m d S_sub →
        (∃ n₁ : Nat, ∀ n ≥ n₁, S_sub n ≤ agCompositeSubexpSize d m n) →
        AGPermToDiagReduction m d_in d S_pIn S_pOut →
        AGMachineSimulationBridge m d S_pOut →
        (∃ n₁ : Nat, ∀ n ≥ n₁, S_pOut n ≤ agCompositeSubexpSize d m n) →
        AGCountingDominoBridge m d_in d_perm r_in r_perm →
        AGPermToDiagReduction m d_perm d_diag (agQuasipolySize r_perm) (agQuasipolySize r_diag) →
        AGMachineSimulationBridge m d_diag (agQuasipolySize r_diag) →
        (InBM_NTIME (fun n => 2 ^ n) diagLang ∧ ¬ InDlogtimeAC0Mod m d S_sub diagLang) ∧
        ¬ InDlogtimeAC0Mod m d S_sub agStdDiagCount ∧
        ¬ InDlogtimeAC0Mod m d_in S_pIn PermBitLang ∧
        ¬ InDlogtimeAC0Mod m d_in (agQuasipolySize r_in) PermThresholdLang ∧
        ¬ InDlogtimeAC0Mod m d_in (agQuasipolySize r_in) PermZeroLang) ∧
    (∀ {p e d d_in : Nat}, p.Prime → 1 ≤ e →
      ∀ {S S_pIn S_pOut : Nat → Nat},
        AGMachineSimulationBridge (p ^ e) d S →
        (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agPrimePowSubexpSize d n) →
        AGPermToDiagReduction (p ^ e) d_in d S_pIn S_pOut →
        AGMachineSimulationBridge (p ^ e) d S_pOut →
        (∃ n₁ : Nat, ∀ n ≥ n₁, S_pOut n ≤ agPrimePowSubexpSize d n) →
        ¬ InDlogtimeAC0Mod (p ^ e) d S diagLang ∧
        ¬ InDlogtimeAC0Mod (p ^ e) d S agStdDiagCount ∧
        ¬ InDlogtimeAC0Mod (p ^ e) d_in S_pIn PermBitLang) ∧
    (∀ (m d : Nat), 2 ≤ m → ∀ (S T_u B_len : Nat → Nat),
      ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len)) ∧
    (¬ IsPrimePow (6 : Nat) ∧ ¬ IsPrimePow (10 : Nat) ∧
      ¬ IsPrimePow (12 : Nat) ∧ ¬ IsPrimePow (30 : Nat)) := by
  refine ⟨?_, ?_, fun m d hm S T_u B_len =>
      (allender_gore_canonical_dcl_uniform_acc0_lb hm S T_u B_len).1,
    canonical_composite_moduli_not_primePow⟩
  · intro m d d_in d_perm d_diag r_in r_perm r_diag hm S_sub S_pIn S_pOut
      simSub hSub redSub simP hPOut dom redQP simQP
    have hmain := allender_gore_permanent_uniform_acc0_lb hm S_sub S_pIn S_pOut
      (fun _ => 0) (fun _ => 0) simSub hSub redSub simP hPOut dom redQP simQP
    exact ⟨⟨hmain.2.1.1, fun h => hmain.2.1.2 (ah94_family_implies_ag_dlogtime h)⟩,
      fun h => hmain.2.2.1 (ah94_family_implies_ag_dlogtime h),
      fun h => hmain.2.2.2.1 (ah94_family_implies_ag_dlogtime h),
      fun h => hmain.2.2.2.2.1 (ah94_family_implies_ag_dlogtime h),
      fun h => hmain.2.2.2.2.2 (ah94_family_implies_ag_dlogtime h)⟩
  · intro p e d d_in hp he S S_pIn S_pOut sim hS red simP hPOut
    have hpp := allender_gore_primePow_linear_depth_lb hp he sim hS red simP hPOut
    exact ⟨fun h => hpp.1.2 (ah94_family_implies_ag_dlogtime h),
      fun h => hpp.2.1 (ah94_family_implies_ag_dlogtime h),
      fun h => hpp.2.2 (ah94_family_implies_ag_dlogtime h)⟩

/-! ## Section 3: Bridge 3 — `AC0ParityLowerBound` Contrast -/

/-- **Bridge 3 (`ah94_bridge_ac0_parity`):**
Contrasts Allender–Hertrampf (1994)'s `DLOGTIME`-uniform depth-3 `SYM⁺` collapse with the
unconditional `AC⁰` and depth-2 lower bounds for `PARITY` (`PNP.AC0ParityLowerBound`):
1. Every `DLOGTIME`-uniform `AC⁰` family compiles into `DLOGTIME`-uniform depth-3 `SYM⁺` with
   polylogarithmic degree and quasipolynomial size (`ah94_dlogtime_uniform_depth3_sym.1`), and
   `parityWord` itself already sits in `DLOGTIME`-uniform depth-1 `SYM⁺` at degree `1` and size `n`;
2. Yet `parityWord` escapes every polynomial-size constant-depth `AC⁰[3]` family
   (`parity_not_in_AC0`), every depth-2 `DNF`/`CNF` computing `parityWord` needs `≥ 2 ^ (n - 1)`
   gates (strictly exceeding every quasipolynomial `2 ^ ((log₂ n + 2) ^ c)` eventually), and every
   `AC0Circuit` itself embeds into `ACC0Circuit 3` and compiles to `SymPlusCircuit`. -/
theorem ah94_bridge_ac0_parity :
    (∀ (d : Nat) (S : Nat → Nat) (L : AHWord → Bool),
      InDlogtimeAC0 d S L →
      InDlogtimeDepth3SymPlus
        (fun n => ahPrimePowDegCeiling d 2 1 (S n))
        (fun n => ahPrimePowSizeCeiling d 2 1 (S n) n)
        (fun n => ahPrimePowWeightCeiling 2 1 (S n))
        (ahPrimePowTotalGates d 2 1 S) L) ∧
    InDlogtimeDepth3SymPlus (fun _ => 1) (fun n => n) (fun _ => 2) (fun n => 2 * n + 1)
      parityWord ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ c : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      (∀ f : DNF n,
        (∀ w : AHWord, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
        2 ^ ((Nat.log2 n + 2) ^ c) < f.length) ∧
      (∀ f : CNF n,
        (∀ w : AHWord, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
        2 ^ ((Nat.log2 n + 2) ^ c) < f.length)) ∧
    (∀ (C : AC0Circuit), C.WellFormed →
      ∃ SP : SymPlusCircuit C.varCount,
        ∀ w : AHWord, w.length = C.varCount → SP.evalWord w = C.eval w) := by
  refine ⟨ah94_dlogtime_uniform_depth3_sym.1,
    parityWord_in_dlogtime_depth3_symPlus,
    fun d A k C hwf hvc hdep hsz => parity_not_in_AC0 d A k C hwf hvc hdep hsz,
    ah94_parity_escapes_depth2_ac0.2.2.2.1,
    fun C hwf => ?_⟩
  obtain ⟨heval, hwf3, _⟩ := ac0ToACC0_spec C
  obtain ⟨SP, _, _, _, _, _, hword, _⟩ :=
    beigelTarui_acc0_primePow_subset_symPlus Nat.prime_three le_rfl (ac0ToACC0 C) (hwf3 hwf)
  exact ⟨SP, fun w hw => (hword w hw).trans (heval w)⟩

/-! ## Section 4: Bridge 4 — Direct Compilation to `WilliamsACC0Bridge.SymPlusCircuit` -/

/-- Convert a list of variable indices `vs : List Nat` into the subset `Finset (Fin n)` of
in-range variables belonging to `vs`. -/
def ahVarsToFinset (n : Nat) (vs : List Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val ∈ vs

/-- Cardinality bound: `(ahVarsToFinset n vs).card ≤ vs.length`. -/
theorem ahVarsToFinset_card_le (n : Nat) (vs : List Nat) :
    (ahVarsToFinset n vs).card ≤ vs.length := by
  have h1 : (ahVarsToFinset n vs).card ≤ vs.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n => i.val) (fun i hi => ?_)
      (fun i _ j _ hij => Fin.ext hij)
    simp only [Finset.mem_coe, ahVarsToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact List.mem_toFinset.mpr hi
  exact Nat.le_trans h1 (List.toFinset_card_le vs)

/-- Monomial-mask equivalence between `ahVarsToFinset` (`WilliamsACC0Bridge.monomialMask`) and
`List.all` evaluation (`AH94UniformCircuitAndPolyCore.evalAHPoly`). -/
theorem monomialMask_ahVarsToFinset {n : Nat} (vs : List Nat) (hvs : ∀ v ∈ vs, v < n)
    (w : AHWord) (hw : w.length = n) :
    monomialMask n (finsetToMask n (ahVarsToFinset n vs)) (wordToMask w) =
      vs.all (ahWordBit w) := by
  apply Bool.eq_iff_iff.mpr
  rw [monomialMask_finsetToMask (ahVarsToFinset n vs) w hw, List.all_eq_true]
  constructor
  · intro h v hv
    have hvlt : v < n := hvs v hv
    have hmem : (⟨v, hvlt⟩ : Fin n) ∈ ahVarsToFinset n vs := by
      simp [ahVarsToFinset, hv]
    exact h ⟨v, hvlt⟩ hmem
  · intro h i hi
    simp only [ahVarsToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact h i.val hi

/-- Compile an `AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n` directly into a
`WilliamsACC0Bridge.SymPlusCircuit n` preserving degree, size, weight bound, and exact semantics. -/
def ahSymPlusToWilliams {n : Nat}
    (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n) :
    SymPlusCircuit n where
  symGate := U.symGate
  terms := U.terms.map fun t => { weight := t.1, mask := finsetToMask n (ahVarsToFinset n t.2) }
  deg := U.deg
  weightBound := U.weightBound
  terms_wf := by
    intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨t₀, ht₀, rfl⟩
    have hw := U.terms_wf t₀ ht₀
    refine ⟨finsetToMask_lt n _, ?_, Nat.le_of_lt hw.1⟩
    rw [popcount_finsetToMask]
    exact Nat.le_trans (ahVarsToFinset_card_le n t₀.2) hw.2.1

/-- `ahSymPlusToWilliams` preserves degree, monomial count, and weight bound identically. -/
theorem ahSymPlusToWilliams_params {n : Nat}
    (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n) :
    (ahSymPlusToWilliams U).deg = U.deg ∧
    (ahSymPlusToWilliams U).terms.length = U.size ∧
    (ahSymPlusToWilliams U).weightBound = U.weightBound :=
  ⟨rfl, List.length_map _, rfl⟩

private theorem evalTermSumMask_ahSymPlusToWilliams {n : Nat} (w : AHWord) (hw : w.length = n) :
    ∀ (ts : AHPoly), (∀ t ∈ ts, ∀ v ∈ t.2, v < n) →
      evalTermSumMask n
        (ts.map fun t => { weight := t.1, mask := finsetToMask n (ahVarsToFinset n t.2) })
        (wordToMask w) = evalAHPoly ts (ahWordBit w)
  | [], _ => rfl
  | t :: ts, hts => by
      simp only [List.map_cons, evalTermSumMask_cons, evalAHPoly_cons]
      have ht : ∀ v ∈ t.2, v < n := hts t (List.mem_cons_self ..)
      have hrest : ∀ t' ∈ ts, ∀ v ∈ t'.2, v < n :=
        fun t' ht' => hts t' (List.mem_cons_of_mem t ht')
      rw [monomialMask_ahVarsToFinset t.2 ht w hw, evalTermSumMask_ahSymPlusToWilliams w hw ts hrest]

/-- Exact word-level evaluation preservation of `ahSymPlusToWilliams`: on every `n`-bit word `w`,
`(ahSymPlusToWilliams U).evalWord w = U.eval w`. -/
theorem ahSymPlusToWilliams_evalWord {n : Nat}
    (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n)
    (w : AHWord) (hw : w.length = n) :
    (ahSymPlusToWilliams U).evalWord w = U.eval w := by
  unfold SymPlusCircuit.evalWord SymPlusCircuit.evalMask SymPlusCircuit.evalPolyMask
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.eval
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.evalFn
    PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.evalPolyFn
  dsimp only [ahSymPlusToWilliams]
  rw [evalTermSumMask_ahSymPlusToWilliams w hw U.terms (fun t ht => (U.terms_wf t ht).2.2)]

/-- Exact Fast Zeta Transform truth-table evaluation for any compiled Allender–Hertrampf
`UniformSymPlusCircuit n`: every entry `< 2 ^ n` of
`(fastZetaNat n (buildNatCoeffTable n (ahSymPlusToWilliams U).terms)).map U.symGate` equals
`U.eval (maskToWord n mask)`. -/
theorem ahSymPlusToWilliams_fastZeta_eval {n : Nat}
    (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n)
    (mask : Nat) (hm : mask < 2 ^ n) :
    getElem?
      ((fastZetaNat n (buildNatCoeffTable n (ahSymPlusToWilliams U).terms)).map U.symGate) mask =
      some (U.eval (maskToWord n mask)) := by
  have hz := symPlus_single_eval_all_spec (ahSymPlusToWilliams U) mask hm
  have hev := ahSymPlusToWilliams_evalWord U (maskToWord n mask) (maskToWord_length n mask)
  unfold SymPlusCircuit.evalWord at hev
  rw [wordToMask_maskToWord n mask hm] at hev
  rw [hev] at hz
  exact hz

/-- **Bridge 4 (`ah94_bridge_williams_acc0`):**
Compiles Allender–Hertrampf (1994)'s `DLOGTIME`-uniform depth-3 `SYM⁺` circuits directly into
`PNP.WilliamsACC0Bridge.SymPlusCircuit` and wires them to the Fast Zeta Transform and Williams
`NEXP` / `TC⁰` frontier:
1. Direct compilation `ahSymPlusToWilliams` preserves degree, size, weight bound, exact word
   evaluation, and exact `fastZetaNat` truth-table evaluation on all `2 ^ n` bitmasks;
2. Every `DLOGTIME`-uniform `ACC⁰[m]` family (`m ≥ 2`, `n ≤ S(n)`) compiles into a
   `WilliamsACC0Bridge.SymPlusCircuit n` with polylogarithmic degree `≤ ahCompositeDegCeiling`,
   quasipolynomial monomial count `≤ ahCompositeSizeCeiling`, and exact `fastZetaNat` evaluation;
3. Pairs directly with `symPlus_sat_beats_brute_force`, `williams_symPlus_implies_nexp_lower_bound`,
   and `symPlus_degree_monomial_barrier` (`MAJ ∘ MAJ` degree-`n` PTF barrier & `2^k · M ≥ 2^n`
   threshold). -/
theorem ah94_bridge_williams_acc0 :
    (∀ {n : Nat} (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n),
      (ahSymPlusToWilliams U).deg = U.deg ∧
      (ahSymPlusToWilliams U).terms.length = U.size ∧
      (ahSymPlusToWilliams U).weightBound = U.weightBound ∧
      (∀ w : AHWord, w.length = n → (ahSymPlusToWilliams U).evalWord w = U.eval w) ∧
      (∀ mask < 2 ^ n,
        getElem?
          ((fastZetaNat n (buildNatCoeffTable n (ahSymPlusToWilliams U).terms)).map U.symGate)
          mask = some (U.eval (maskToWord n mask)))) ∧
    (∀ {m d : Nat}, 2 ≤ m → ∀ {S : Nat → Nat} {L : AHWord → Bool},
      (∀ n, n ≤ S n) → InDlogtimeAC0Mod m d S L →
      ∀ n : Nat, ∃ SP : SymPlusCircuit n,
        SP.deg ≤ ahCompositeDegCeiling d m (S n) ∧
        SP.terms.length ≤ ahCompositeSizeCeiling d m (S n) n ∧
        (∀ w : AHWord, w.length = n → SP.evalWord w = L w) ∧
        (∀ mask < 2 ^ n,
          getElem? ((fastZetaNat n (buildNatCoeffTable n SP.terms)).map SP.symGate) mask =
            some (L (maskToWord n mask)))) ∧
    (∀ (S D_bound M_bound T_compile : Nat → Nat) (n : Nat),
      4 ≤ n → M_bound n ≤ 2 ^ (n / 4) → T_compile n ≤ 2 ^ (n / 2) →
      S n + D_bound n + n + 1 ≤ 2 ^ (n / 2) →
      4 * (n + 1) * (n + 1) * (n + 1) < 2 ^ (n / 4) →
      symPlusSatTime (fun m => m / 4) M_bound T_compile n * (n + 1) * (n + 1) < 2 ^ n ∧
      (S n + symPlusSatTime (fun m => m / 4) M_bound T_compile n + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n) ∧
    (WilliamsComplexitySystem →
      ∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
      (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
      (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
      AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) →
      False) ∧
    (∀ n : Nat,
      (∀ P : IntPTF n,
        (∀ x : AHWord, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
        n ≤ P.deg) ∧
      (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
        ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n))) := by
  refine ⟨fun U => ⟨rfl, List.length_map _, rfl, ahSymPlusToWilliams_evalWord U,
      ahSymPlusToWilliams_fastZeta_eval U⟩, ?_,
    fun _ _ _ _ n hn4 hM hT hSD hpow => symPlus_sat_beats_brute_force n hn4 hM hT hSD hpow,
    fun sys _ _ _ _ _ hE hD hB hF => williams_symPlus_implies_nexp_lower_bound sys hE hD hB hF,
    fun n => ⟨(symPlus_degree_monomial_barrier n).2.2.1.2.2,
      (symPlus_degree_monomial_barrier n).2.2.2.2.2⟩⟩
  intro m d hm S L hnS hF n
  obtain ⟨F⟩ := ah94_uniform_acc0_to_depth3_symplus.1 m d hm S L hnS hF
  let U := F.circ n
  let SP := ahSymPlusToWilliams U
  refine ⟨SP, F.deg_le n, by simpa [SP, ahSymPlusToWilliams_params] using F.size_le n,
    fun w hw => ?_, fun mask hmask => ?_⟩
  · rw [ahSymPlusToWilliams_evalWord U w hw]
    have hdec := F.decides w
    rwa [hw] at hdec
  · change getElem?
      ((fastZetaNat n (buildNatCoeffTable n (ahSymPlusToWilliams U).terms)).map U.symGate) mask = _
    rw [ahSymPlusToWilliams_fastZeta_eval U mask hmask]
    have hdec := F.decides (maskToWord n mask)
    rw [maskToWord_length] at hdec
    rw [hdec]

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Peano Consistency Isolated) -/

/-- **Bridge 5 (`ah94_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
Unites Allender–Hertrampf (1994)'s `DLOGTIME`-uniform depth-3 `SYM⁺` reduction, uniformity
preservation, and three structural sharpness contrasts with:
- Active-variable SAT equivalence and choice-free Shannon non-uniform lower bound (the first two
  conjuncts of `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`), and
- The four-barrier synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`:
  relativization, Razborov–Rudich natural proofs, indirect diagonalization quartic ceiling, and
  Williams algorithmic lower-bound polarity).

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` premise enters strictly via
`four_barrier_and_escape_route_synthesis`. -/
theorem ah94_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ (m d : Nat), 2 ≤ m → ∀ (S : Nat → Nat) (L : AHWord → Bool),
        (∀ n, n ≤ S n) → InDlogtimeAC0Mod m d S L →
        InDlogtimeDepth3SymPlus
          (fun n => ahCompositeDegCeiling d m (S n))
          (fun n => ahCompositeSizeCeiling d m (S n) n)
          (fun n => ahCompositeWeightCeiling d m (S n))
          (ahCompositeTotalGates d m S) L) ∧
      (∀ (m d : Nat) (S T_u B_len : Nat → Nat),
        ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len)) ∧
      (InDlogtimeDepth3SymPlus (fun _ => 1) (fun n => n) (fun _ => 2) (fun n => 2 * n + 1)
        parityWord ∧
        ∀ d ≥ 2, ∀ A k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
          A * (n + 2) ^ k < ahQuasipolyBlowup d n)) ∧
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
      (∀ (p : PNP.BinaryMachine.Program) (x : AHWord) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨ah94_uniform_acc0_to_depth3_symplus.1,
      ah94_uniformity_preservation_and_tc0_bridge.2.2.2.1,
      ⟨parityWord_in_dlogtime_depth3_symPlus, ah94_polylog_degree_growth.2.2.1⟩⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

/-! ## Section 6: Unified Allender–Hertrampf (1994) Depth Reduction Atlas -/

/-- **Unified Allender–Hertrampf (1994) Depth Reduction Atlas
(`depth_reduction_allender_hertrampf94_atlas`):**
Master capstone combining the four-module formalization of Eric Allender and Ulrich Hertrampf,
*"Depth Reduction for Circuits of Unbounded Fan-in"*, *Information and Computation*
**112**(2):217–238 (August 1994, `doi:10.1006/inco.1994.1057`; preliminary version in
*15th MFCS '90*, LNCS 452, `doi:10.1007/bfb0029603`):
1. **Flagship Theorem 1 (`ah94_dlogtime_uniform_depth3_sym`):**
   `DLOGTIME`-uniform depth-3 `SYM⁺` reduction for `AC⁰` and prime-`p` `AC⁰[p]` with
   polylogarithmic bottom `AND` fan-in `O((log₂ S(n) + 2)^{6d + 10})` and quasipolynomial size via
   explicit `O(log S)`-bit affine-shift derandomization.
2. **Flagship Theorem 2 (`ah94_uniform_acc0_to_depth3_symplus`):**
   `DLOGTIME`-uniform `ACC⁰[m] ⊆ Depth3-SYM⁺` collapse for arbitrary composite `m ≥ 2` plus
   sharpened linear-in-depth `6d + 10` prime-power scaling (`m = p ^ e`).
3. **Flagship Theorem 3 (`ah94_uniformity_preservation_and_tc0_bridge`):**
   Explicit `O(log S_out(n) + log n + 1)`-time gate-query translation (`dlogtime_index_eval`)
   preserving `IsDlogtimeUniform` and `IsPUniform`, bottom `AND` flattening (`symComposeAnd`), and
   `AllenderGore` counting-closure compatibility.
4. **Three Structural Sharpness Contrasts & Four Executable `decide` Witnesses
   (`AH94SharpnessAndWitnessTheorem`):**
   Necessity of the symmetric top gate (`PARITY` vs. depth-2 `DNF`/`CNF`), strictness of
   `DLOGTIME`-uniformity over non-uniform depth-1 advice, super-polynomial degree-squaring growth,
   and all four kernel-checked `decide` certificates.
5. **Five Live Public `PNP` Bridges:**
   `BeigelTaruiACCToSymPlusTheorem`, `AllenderGorePermanentUniformLBTheorem`,
   `AC0ParityLowerBound`, `WilliamsACC0Bridge`, and `GrandBarrierSynthesis` (isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly here). -/
theorem depth_reduction_allender_hertrampf94_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 — DLOGTIME-Uniform AC^0 and AC^0[p] Depth-3 Reduction:
    ((∀ (d : Nat) (S : Nat → Nat) (L : AHWord → Bool),
        InDlogtimeAC0 d S L →
        InDlogtimeDepth3SymPlus
          (fun n => ahPrimePowDegCeiling d 2 1 (S n))
          (fun n => ahPrimePowSizeCeiling d 2 1 (S n) n)
          (fun n => ahPrimePowWeightCeiling 2 1 (S n))
          (ahPrimePowTotalGates d 2 1 S) L) ∧
      (∀ (p d : Nat), p.Prime → ∀ (S : Nat → Nat) (L : AHWord → Bool),
        InDlogtimeAC0Mod p d S L →
        InDlogtimeDepth3SymPlus
          (fun n => ahPrimePowDegCeiling d p 1 (S n))
          (fun n => ahPrimePowSizeCeiling d p 1 (S n) n)
          (fun n => ahPrimePowWeightCeiling p 1 (S n))
          (ahPrimePowTotalGates d p 1 S) L)) ∧
    -- (2) Flagship Theorem 2 — Uniform ACC^0[m] & Prime-Power Depth-3 SYM^+ Collapse:
    ((∀ (m d : Nat), 2 ≤ m → ∀ (S : Nat → Nat) (L : AHWord → Bool),
        (∀ n, n ≤ S n) → InDlogtimeAC0Mod m d S L →
        InDlogtimeDepth3SymPlus
          (fun n => ahCompositeDegCeiling d m (S n))
          (fun n => ahCompositeSizeCeiling d m (S n) n)
          (fun n => ahCompositeWeightCeiling d m (S n))
          (ahCompositeTotalGates d m S) L) ∧
      (∀ (p e d : Nat), p.Prime → 1 ≤ e → ∀ (S : Nat → Nat) (L : AHWord → Bool),
        InDlogtimeAC0Mod (p ^ e) d S L →
        InDlogtimeDepth3SymPlus
          (fun n => ahPrimePowDegCeiling d p e (S n))
          (fun n => ahPrimePowSizeCeiling d p e (S n) n)
          (fun n => ahPrimePowWeightCeiling p e (S n))
          (ahPrimePowTotalGates d p e S) L)) ∧
    -- (3) Flagship Theorem 3 — Uniformity Preservation, symComposeAnd, & Counting Closure:
    ((∀ (D_base : DlogtimeDC) (S_base S_out : Nat → Nat)
        (U : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n),
        IsDlogtimeUniform S_base D_base →
        (∀ n, S_base n ≤ S_out n) →
        (∀ n, n + (U n).size + 1 ≤ S_out n) →
        let D' := dlogtimeGateDesc (dlogtime_index_eval D_base U S_out)
        IsDlogtimeUniform S_out D' ∧ IsPUniform S_out D' ∧
        (∀ n, D'.outputGate n = n + (U n).size)) ∧
      (∀ (m d : Nat) (S : Nat → Nat) (L : AHWord → Bool),
        InDlogtimeAC0Mod m d S L → DLOGTIMEUniformACC0 m d S L) ∧
      (∀ (m d : Nat) (S T_u B_len : Nat → Nat),
        ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len))) ∧
    -- (4) Three Sharpness Contrasts & Four Executable `decide` Witnesses:
    ((InDlogtimeDepth3SymPlus (fun _ => 1) (fun n => n) (fun _ => 2) (fun n => 2 * n + 1)
          parityWord ∧
        ∀ (n : Nat), 1 ≤ n → ∀ (f : DNF n),
          (∀ w : AHWord, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
          2 ^ (n - 1) ≤ f.length) ∧
      (∀ (m d : Nat) (S T_u B_len : Nat → Nat),
        Nonempty (UniformACC0Family m 0 (fun _ => 1) (fun _ => 0)
          (ahUnaryDiagLang m T_u B_len)) ∧
        ¬ CanonicalDCLUniformACC0 m d S T_u B_len (ahUnaryDiagLang m T_u B_len)) ∧
      (∀ d ≥ 2, ∀ A k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
        A * (n + 2) ^ k < ahQuasipolyBlowup d n) ∧
      ((DlogtimeDC.ofSymPlusFamily witnessSmallSymPlusFamily
          (fun n => Nat.log2 (n + 2) + 1)).numGates 3 = 7 ∧
        todaQuartic 2 % 9 = 8 ∧
        witnessXorShiftMasks4.length = 4 ∧
        witnessParity3DNF.length = 4)) ∧
    -- (5) Five Live Public `PNP` Bridges:
    ((∀ {m : Nat} (C : UniformAC0ModCircuit m), C.WellFormed →
        (ahToBeigelTaruiCircuit C).WellFormed ∧
        ∀ x : AHWord, (ahToBeigelTaruiCircuit C).eval x = C.eval x) ∧
      (¬ IsPrimePow (6 : Nat) ∧ ¬ IsPrimePow (10 : Nat) ∧
        ¬ IsPrimePow (12 : Nat) ∧ ¬ IsPrimePow (30 : Nat)) ∧
      (∀ (d A k : Nat) (C : Nat → AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
      (∀ {n : Nat} (U : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n)
        (w : AHWord), w.length = n → (ahSymPlusToWilliams U).evalWord w = U.eval w) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1)) := by
  have hb1 := ah94_bridge_beigel_tarui
  have hb2 := ah94_bridge_allender_gore_permanent
  have hb3 := ah94_bridge_ac0_parity
  have hb4 := ah94_bridge_williams_acc0
  have hb5 := ah94_bridge_grand_barrier_synthesis
  exact ⟨ah94_dlogtime_uniform_depth3_sym,
    ah94_uniform_acc0_to_depth3_symplus,
    ⟨ah94_uniformity_preservation_and_tc0_bridge.1,
     ah94_uniformity_preservation_and_tc0_bridge.2.2.1,
     ah94_uniformity_preservation_and_tc0_bridge.2.2.2.1⟩,
    ⟨⟨ah94_parity_escapes_depth2_ac0.1, ah94_parity_escapes_depth2_ac0.2.1⟩,
     ah94_nonuniform_vs_dlogtime_uniform.2.1,
     ah94_polylog_degree_growth.2.2.1,
     ⟨ah94_witness_dlogtime_dc_decode.1, ah94_witness_toda_mod3_amp.2.1,
      ah94_witness_xorshift_derand_4vars.1, ah94_witness_parity3_dnf_cnf_vs_sym.1⟩⟩,
    ⟨fun C hwf => ⟨(hb1.1 C hwf).1, (hb1.1 C hwf).2.2⟩,
     hb2.2.2.2,
     hb3.2.2.1,
     fun U w hw => (hb4.1 U).2.2.2.1 w hw,
     ⟨hb5.2.1.2, hb5.2.2.1.2.1⟩⟩⟩

end PNP.DepthReductionAllenderHertrampf94Atlas
