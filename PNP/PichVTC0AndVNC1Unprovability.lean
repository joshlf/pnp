/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0AndVNC1KPTStudents
import PNP.AC0ParityLowerBound
import PNP.SecondOrderBoundedArithHierarchy
import PNP.Depth3TC0AndPRFFrontier

/-!
# Conditional Unprovability of Circuit Lower Bounds in `VTC⁰` & `VNC¹` (Pich 2015 / Krajíček)

This module establishes Ján Pich's (*APAL* 2015 / *JCSS* 2015) and Jan Krajíček's (2004/2011)
unprovability barriers for super-polynomial Boolean circuit lower bounds in the strong two-sorted
bounded arithmetic theories `V⁰`, `VTC⁰` (`≡ TC⁰-Frege`), and `VNC¹` (`≡ Frege`):

1. **`TC⁰` and `NC¹` Pseudorandom Function Families (`Section 1`):**
   Defines general constant-depth polynomial-wire/weight `TC⁰` PRFs (`TC0PRF`, extending
   `TC0PRFEnsemble` and noting the Naor–Reingold DDH instantiation in `TC⁰` as formalized in
   standalone cryptographic developments) and `O(log n)`-depth polynomial-size `NC¹` PRFs
   (`NC1PRF`), together with their pure `OracleCircuit.Circuit` compilation (`toPRFEnsemble`) and
   security against `TC⁰`/`NC¹` and `P` distinguishers (`TC0PRFSecure`, `NC1PRFSecure`).
2. **Pich's `VTC⁰` & `VNC¹` Conditional Unprovability Theorems (`Section 2`):**
   Combines the truth-table naturalization bridges from `PNP.VTC0AndVNC1KPTStudents` with the
   Razborov–Rudich natural proofs barrier (`razborov_rudich_barrier` and
   `razborov_rudich_natural_proofs_barrier`) to prove
   **`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`**,
   **`vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`**, and
   **`vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`**.
3. **Witnessed Lower-Bound Collapse & Unconditional `V⁰` Impossibility (`Section 3`):**
   Constructs the constant-evaluation circuit projection `constEvalCircuit B x₀` (a depth-`0`,
   size-`1` wire substitution in `AC⁰`, `TC⁰`, and `NC¹`) and an explicit linear-size
   `BoolCircuitDAG` for `PARITY` (`parityDAG`), proving:
   - **`v0_cannot_prove_witnessed_lb_unconditional`**: `V⁰` unconditionally cannot prove witnessed
     circuit lower bounds for size `s(n) ≥ 4 * n + 1` (contradicting `parity_not_inAC0NoXor`),
   - **`vtc0_witnessed_lb_collapses_to_tc0`**: any `VTC⁰` witnessed lower-bound proof collapses
     all `BoolCircuitDAG(s)` languages into `InTC0`,
   - **`vnc1_witnessed_lb_collapses_to_nc1`**: any `VNC¹` witnessed lower-bound proof collapses
     all `BoolCircuitDAG(s)` languages into `InNC1`.
4. **Krajíček–Pich `K`-Round KPT Refutation Barriers & `V⁰ ⊊ VTC⁰ ⊆ VNC¹` Contrast (`Section 4`):**
   Combines `v0`/`vtc0`/`vnc1_circuitLB_extracts_*_kpt_student` with refutation resistance
   (`AC0RefutationResistant`, `TC0RefutationResistant`, `NC1RefutationResistant`) and synthesizes
   the unconditional `V⁰` vs `VTC⁰` vs `VNC¹` witnessing separation alongside the conditional
   `VTC⁰`/`VNC¹` PRF unprovability barriers (`v0_vtc0_vnc1_unconditional_witnessing_contrast`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichVTC0AndVNC1Unprovability

open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word

/-! ## Section 1: `TC⁰` and `NC¹` Pseudorandom Function Ensembles -/

/-- General constant-depth `d`, polynomial wire-count and weight `TC⁰` pseudorandom function
ensemble (e.g., instantiated by Naor–Reingold DDH PRFs in constant-depth `TC⁰`). -/
structure TC0PRF (d A k : Nat) where
  -- Underlying depth-`d` `TC⁰` circuit ensemble.
  ens : TC0PRFEnsemble d A k
  -- Polynomial wire-count bound `≤ A * (n + 2) ^ k` across all slices and seeds.
  wireCount_le : ∀ (n : Nat) (s : Fin (ens.seedCount n)),
    tc0WireCount (ens.fn n s) ≤ A * (n + 2) ^ k

/-- Compiles any `TC0PRF d A k` into a pure `OracleCircuit.Circuit` `PRFEnsemble` with explicit
polynomial bit-size bound `tc0CompiledPolyBound A k`. -/
def TC0PRF.toPRFEnsemble {d A k : Nat} (F : TC0PRF d A k) :
    PRFEnsemble (tc0CompiledPolyBound A k) where
  seedCount := F.ens.seedCount
  seedCount_pos := F.ens.seedCount_pos
  fn := fun n s => tc0ToOracleCircuit (F.ens.fn n s)
  wellFormed := fun n s => (tc0ToOracleCircuit_spec (F.ens.fn n s) (F.ens.wellFormed n s)).1
  varCount_eq := fun n s =>
    (tc0ToOracleCircuit_spec (F.ens.fn n s) (F.ens.wellFormed n s)).2.1.trans (F.ens.varCount_eq n s)
  size_le := fun n s => by
    have hs := (tc0ToOracleCircuit_spec (F.ens.fn n s) (F.ens.wellFormed n s)).2.2.1
    have hm := tc0CompiledBitBound_mono (Nat.le_of_eq (F.ens.varCount_eq n s))
      (F.wireCount_le n s) (F.ens.maxAbsWeight_le n s)
    exact Nat.le_trans hs (Nat.le_trans hm (tc0CompiledBitBound_le_poly A k n))

/-- Security of a `TC0PRF` against all `InTC0` truth-table distinguishers with inverse advantage
`invDenom`. -/
def TC0PRFSecureAgainstTC0 {d A k : Nat} (F : TC0PRF d A k) (invDenom : Nat → Nat) : Prop :=
  ∀ P : Word → Bool, InTC0 P →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
      DistinguishesPRFWithInvAdvantage F.toPRFEnsemble (fun _ T => P T) invDenom n

/-- Security of a `TC0PRF` against both `InTC0` distinguishers and polynomial-time `BinaryMachine`
distinguishers (`PRFSecure`). -/
def TC0PRFSecure {d A k : Nat} (F : TC0PRF d A k) (invDenom : Nat → Nat) : Prop :=
  TC0PRFSecureAgainstTC0 F invDenom ∨ PRFSecure F.toPRFEnsemble invDenom

/-- Converts a `Depth3TC0AndPRFFrontier.TC0Depth3PRF` directly into a `TC0PRF 3 A k`. -/
def tc0Depth3PRF_to_TC0PRF {A k : Nat} {invDenom : Nat → Nat}
    (F : TC0Depth3PRF A k invDenom) : TC0PRF 3 A k where
  ens := F.ens
  wireCount_le := F.wireCount_le

/-- Explicit polynomial bit-size bound for compiling an `NC1Formula` of size `≤ A * (n + 2) ^ k`
via `nc1FormulaToBoolDAG` and `BoolCircuitDAG.toOracleCircuit`. -/
def nc1CompiledPolyBound (A k n : Nat) : Nat :=
  let G := 4 * (A * (n + 2) ^ k)
  (n + 1) + (G + 1) + (G + 1) + G * (n + 2 * G + 5)

private def isPureOracleGate : OracleCircuit.Gate → Bool
  | .oracle _ => false
  | _ => true

private theorem boolGateToOracleBlock_pure (g : Nat) (op : BoolGateOp) :
    ∀ og ∈ boolGateToOracleBlock g op, isPureOracleGate og = true := by
  cases op <;> intro og hog <;>
    simp only [boolGateToOracleBlock, List.mem_cons, List.not_mem_nil, or_false] at hog <;>
    rcases hog with rfl | rfl | rfl | rfl <;> rfl

private theorem boolCircuitDAG_toOracleCircuit_pure (C : BoolCircuitDAG) :
    ∀ og ∈ C.toOracleCircuit.gates, isPureOracleGate og = true := by
  intro og hog
  dsimp only [BoolCircuitDAG.toOracleCircuit] at hog
  rw [List.mem_flatMap] at hog
  obtain ⟨⟨g, op⟩, _, hmem⟩ := hog
  exact boolGateToOracleBlock_pure g op og hmem

private theorem encodeGate_len_of_pure {vc G : Nat} :
    ∀ g : OracleCircuit.Gate, isPureOracleGate g = true → g.valid vc G = true →
      (OracleCircuit.encodeGate g).length ≤ vc + 2 * G + 5
  | .falsum, _, _ | .verum, _, _ => by
      simp [OracleCircuit.encodeGate]
  | .input i, _, h => by
      have hi : i < vc := by simpa [OracleCircuit.Gate.valid] using h
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      omega
  | .neg a, _, h => by
      have ha : a < G := by simpa [OracleCircuit.Gate.valid] using h
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      omega
  | .conj a b, _, h => by
      simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      omega
  | .oracle _, hp, _ => by simp [isPureOracleGate] at hp

private theorem encodeGates_len_of_pure {vc G : Nat} :
    ∀ (gs : List OracleCircuit.Gate),
      (∀ g ∈ gs, isPureOracleGate g = true) →
      (∀ g ∈ gs, g.valid vc G = true) →
      (OracleCircuit.encodeGates gs).length ≤ gs.length * (vc + 2 * G + 5)
  | [], _, _ => by simp [OracleCircuit.encodeGates]
  | g :: gs, hp, hv => by
      have hg := encodeGate_len_of_pure g (hp g List.mem_cons_self) (hv g List.mem_cons_self)
      have htl := encodeGates_len_of_pure gs
        (fun g' hg' => hp g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
      have hflat : (OracleCircuit.encodeGates (g :: gs)).length =
          (OracleCircuit.encodeGate g).length + (OracleCircuit.encodeGates gs).length := by
        simp [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
      rw [hflat, List.length_cons, Nat.succ_mul]
      omega

private theorem oracleCircuit_encode_len_of_pure (C : OracleCircuit.Circuit)
    (hC : C.WellFormed) (hPure : ∀ g ∈ C.gates, isPureOracleGate g = true) :
    (OracleCircuit.encode C).length ≤
      (C.varCount + 1) + (C.gates.length + 1) + (C.gates.length + 1) +
        C.gates.length * (C.varCount + 2 * C.gates.length + 5) := by
  have hvalid : ∀ g ∈ C.gates, g.valid C.varCount C.gates.length = true := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have hv := hC.2 ⟨i, hi⟩
    have hp := hPure C.gates[i] hg
    cases hg_op : C.gates[i] with
    | falsum | verum => rfl
    | input j => rw [hg_op] at hv; exact hv
    | neg a =>
        rw [hg_op] at hv; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv ⊢; omega
    | conj a b =>
        rw [hg_op] at hv
        simp only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢; omega
    | oracle _ => rw [hg_op] at hp; simp [isPureOracleGate] at hp
  have hgs := encodeGates_len_of_pure C.gates hPure hvalid
  have hout : C.output ≤ C.gates.length := Nat.le_of_lt hC.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length]
  omega

/-- `O(log n)`-depth, polynomial-size `NC¹` pseudorandom function ensemble. -/
structure NC1PRF (c d A k : Nat) where
  -- Number of PRF seeds at input length `n`.
  seedCount : Nat → Nat
  -- Non-empty seed space at every slice `n`.
  seedCount_pos : ∀ n, 1 ≤ seedCount n
  -- Formula family implementing `F_s : {0,1}^n → {0,1}`.
  fn : (n : Nat) → Fin (seedCount n) → NC1Formula
  -- Every formula is well-formed on `n` input variables.
  wellFormed : ∀ n s, (fn n s).WellFormed n
  -- Logarithmic depth bound `c * Nat.log2 (n + 2) + d`.
  depth_le : ∀ n s, (fn n s).depth ≤ c * Nat.log2 (n + 2) + d
  -- Polynomial formula size bound `A * (n + 2) ^ k`.
  size_le : ∀ n s, (fn n s).size ≤ A * (n + 2) ^ k

/-- Compiles any `NC1PRF c d A k` into a pure `OracleCircuit.Circuit` `PRFEnsemble` of bit-size
at most `nc1CompiledPolyBound A k`. -/
def NC1PRF.toPRFEnsemble {c d A k : Nat} (F : NC1PRF c d A k) :
    PRFEnsemble (nc1CompiledPolyBound A k) where
  seedCount := F.seedCount
  seedCount_pos := F.seedCount_pos
  fn := fun n s => (nc1FormulaToBoolDAG n (F.fn n s)).toOracleCircuit
  wellFormed := fun n s => by
    have hdag := nc1FormulaToBoolDAG_spec n (F.fn n s) (F.wellFormed n s)
    exact BoolCircuitDAG.toOracleCircuit_wellFormed _ hdag.1
  varCount_eq := fun n s => by
    have hdag := nc1FormulaToBoolDAG_spec n (F.fn n s) (F.wellFormed n s)
    exact hdag.2.1
  size_le := fun n s => by
    have hdag := nc1FormulaToBoolDAG_spec n (F.fn n s) (F.wellFormed n s)
    let D := nc1FormulaToBoolDAG n (F.fn n s)
    have hwf : D.toOracleCircuit.WellFormed := BoolCircuitDAG.toOracleCircuit_wellFormed D hdag.1
    have hvc : D.toOracleCircuit.varCount = n := hdag.2.1
    have hgl : D.toOracleCircuit.gates.length ≤ 4 * (A * (n + 2) ^ k) := by
      rw [BoolCircuitDAG.toOracleCircuit_gates_length]
      exact Nat.mul_le_mul_left 4 (le_trans hdag.2.2.1 (F.size_le n s))
    have henc := oracleCircuit_encode_len_of_pure D.toOracleCircuit hwf
      (boolCircuitDAG_toOracleCircuit_pure D)
    rw [hvc] at henc
    change (OracleCircuit.encode D.toOracleCircuit).length ≤ nc1CompiledPolyBound A k n
    dsimp only [nc1CompiledPolyBound]
    have hmul : D.toOracleCircuit.gates.length * (n + 2 * D.toOracleCircuit.gates.length + 5) ≤
        4 * (A * (n + 2) ^ k) * (n + 2 * (4 * (A * (n + 2) ^ k)) + 5) :=
      Nat.mul_le_mul hgl (by omega)
    omega

/-- Security of an `NC1PRF` against all `InNC1` truth-table distinguishers with inverse advantage
`invDenom`. -/
def NC1PRFSecureAgainstNC1 {c d A k : Nat} (F : NC1PRF c d A k) (invDenom : Nat → Nat) : Prop :=
  ∀ P : Word → Bool, InNC1 P →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
      DistinguishesPRFWithInvAdvantage F.toPRFEnsemble (fun _ T => P T) invDenom n

/-- Security of an `NC1PRF` against either `InNC1` distinguishers or polynomial-time
`BinaryMachine` distinguishers (`PRFSecure`). -/
def NC1PRFSecure {c d A k : Nat} (F : NC1PRF c d A k) (invDenom : Nat → Nat) : Prop :=
  NC1PRFSecureAgainstNC1 F invDenom ∨ PRFSecure F.toPRFEnsemble invDenom

/-! ## Section 2: Pich's `VTC⁰` & `VNC¹` (`≡ Frege`) Conditional Unprovability Theorems -/

/-- **Pich's `VTC⁰` (`≡ TC⁰-Frege`) Conditional Unprovability Theorem
(`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`):**
if a secure `TC⁰`-computable PRF family `F : TC0PRF d A k` exists (secure against either `TC⁰`
or `P` distinguishers), then `VTC⁰` **cannot prove** truth-table circuit lower bounds
`circuitLBTTBodyS2` for any size bound `sTerm ≥ tc0CompiledPolyBound A k n + 1` under any large
`InUniformTC0` premise `P`. -/
theorem vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf
    {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k) (hSec : TC0PRFSecure F invDenom)
    {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_tc0 : InUniformTC0 P)
    (hLarge : LargeDensity (fun _ T => P T) invDenom)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true) :
    IsEmpty (SecondOrderKPTProof .vtc0
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨hInTC0, hCons, hLrg, hUse⟩ := vtc0_tt_lb_induces_tc0_natural_property
    htm htc htx htw hmc hmx hmw hcx hcw hxw
    ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ (tc0CompiledPolyBound A k) invDenom n₀
    hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem π
  rcases hSec with hTC0Sec | hPSec
  · exact razborov_rudich_barrier F.toPRFEnsemble (fun Q => ∃ L, InTC0 L ∧ Q = fun _ T => L T)
      (fun Q ⟨L, hL, hQ⟩ => hQ ▸ hTC0Sec L hL) (fun _ T => P T) ⟨⟨P, hInTC0, rfl⟩, hLrg, hUse⟩
  · exact razborov_rudich_natural_proofs_barrier F.toPRFEnsemble hPSec (fun _ T => P T)
      ⟨hCons, hLrg, hUse⟩

/-- Depth-3 `TC⁰`-PRF instantiation of Pich's `VTC⁰` unprovability theorem directly from
`Depth3TC0AndPRFFrontier.TC0Depth3PRF`. -/
theorem vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf
    {A k : Nat} {invDenom : Nat → Nat} (F : TC0Depth3PRF A k invDenom)
    {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_tc0 : InUniformTC0 P)
    (hLarge : LargeDensity (fun _ T => P T) invDenom)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true) :
    IsEmpty (SecondOrderKPTProof .vtc0
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :=
  vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf (tc0Depth3PRF_to_TC0PRF F)
    (Or.inr F.secure) htm htc htx htw hmc hmx hmw hcx hcw hxw
    ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem

/-- **Pich's `VNC¹` (`≡ Frege`) Conditional Unprovability Theorem
(`vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`):**
if a secure `NC¹`-computable PRF family `F : NC1PRF c d A k` exists (secure against either `NC¹`
or `P` distinguishers), then `VNC¹` **cannot prove** truth-table circuit lower bounds
`circuitLBTTBodyS2` for any size bound `sTerm ≥ nc1CompiledPolyBound A k n + 1` under any large
`InUniformNC1` premise `P`. -/
theorem vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf
    {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k) (hSec : NC1PRFSecure F invDenom)
    {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_nc1 : InUniformNC1 P)
    (hLarge : LargeDensity (fun _ T => P T) invDenom)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true) :
    IsEmpty (SecondOrderKPTProof .vnc1
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨hInNC1, hCons, hLrg, hUse⟩ := vnc1_tt_lb_induces_nc1_natural_property
    htm htc htx htw hmc hmx hmw hcx hcw hxw
    ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ (nc1CompiledPolyBound A k) invDenom n₀
    hn_eval hp2_eval hs_ge P hP_nc1 hLarge hP_prem π
  rcases hSec with hNC1Sec | hPSec
  · exact razborov_rudich_barrier F.toPRFEnsemble (fun Q => ∃ L, InNC1 L ∧ Q = fun _ T => L T)
      (fun Q ⟨L, hL, hQ⟩ => hQ ▸ hNC1Sec L hL) (fun _ T => P T) ⟨⟨P, hInNC1, rfl⟩, hLrg, hUse⟩
  · exact razborov_rudich_natural_proofs_barrier F.toPRFEnsemble hPSec (fun _ T => P T)
      ⟨hCons, hLrg, hUse⟩

/-! ## Section 3: Constant-Evaluation Circuit Collapse & Unconditional `V⁰` Impossibility -/

/-- Hardwires input word `x₀` into a `BoolGateOp` by replacing `.input idx` with `.const1`/`.const0`. -/
def constEvalGate (x₀ : Word) : BoolGateOp → BoolGateOp
  | .input idx => if OracleCircuit.lookup x₀ idx then .const1 else .const0
  | op => op

/-- Constant-evaluation circuit `constEvalCircuit B x₀`: replaces every `.input idx` gate of `B`
with the constant gate `x₀[idx]`, so `(constEvalCircuit B x₀).eval y = B.eval x₀` for every `y`. -/
def constEvalCircuit (B : BoolCircuitDAG) (x₀ : Word) : BoolCircuitDAG where
  varCount := B.varCount
  gates := B.gates.map (constEvalGate x₀)

/-- `constEvalCircuit B x₀` preserves exact gate count. -/
@[simp] theorem constEvalCircuit_gates_length (B : BoolCircuitDAG) (x₀ : Word) :
    (constEvalCircuit B x₀).gates.length = B.gates.length := by
  simp [constEvalCircuit]

/-- `constEvalCircuit B x₀` preserves `BoolCircuitDAG.WellFormed`. -/
theorem constEvalCircuit_wellFormed (B : BoolCircuitDAG) (hB : B.WellFormed) (x₀ : Word) :
    (constEvalCircuit B x₀).WellFormed := by
  refine ⟨by simp [constEvalCircuit]; exact hB.1, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < B.gates.length := by simpa [constEvalCircuit] using hi
  have hv := hB.2 ⟨i, hi'⟩
  simp only [constEvalCircuit, List.getElem_map]
  cases hg : B.gates[i] with
  | const0 | const1 => rfl
  | input idx => dsimp only [constEvalGate]; split_ifs <;> rfl
  | not d => rw [hg] at hv; exact hv
  | and d₁ d₂ | or d₁ d₂ => rw [hg] at hv; exact hv

/-- For ANY second input `y`, `(constEvalCircuit B x₀).evalTrace y = B.evalTrace x₀`, and hence
`(constEvalCircuit B x₀).eval y = B.eval x₀`. -/
theorem constEvalCircuit_evalTrace (B : BoolCircuitDAG) (x₀ y : Word) :
    (constEvalCircuit B x₀).evalTrace y = B.evalTrace x₀ := by
  have haux : ∀ (gs : List BoolGateOp) (acc : Word),
      evalBoolGates y (gs.map (constEvalGate x₀)) acc = evalBoolGates x₀ gs acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalBoolGates, List.foldl_cons]
        have hstep : (constEvalGate x₀ g).eval y acc = g.eval x₀ acc := by
          cases g with
          | const0 | const1 | not _ | and _ _ | or _ _ => rfl
          | input idx =>
              dsimp only [constEvalGate, BoolGateOp.eval]
              cases OracleCircuit.lookup x₀ idx <;> rfl
        rw [hstep]
        exact ih (acc ++ [g.eval x₀ acc])
  exact haux B.gates []

/-- Evaluation invariance: `(constEvalCircuit B x₀).eval y = B.eval x₀` for every `y : Word`. -/
theorem constEvalCircuit_eval (B : BoolCircuitDAG) (x₀ y : Word) :
    (constEvalCircuit B x₀).eval y = B.eval x₀ := by
  dsimp only [BoolCircuitDAG.eval]
  rw [constEvalCircuit_gates_length, constEvalCircuit_evalTrace]

/-- Wire-substitution map (`Bool ⊕ Nat`) for a single gate slot of `constEvalCircuit B x₀`. -/
def constEvalSlotWire (n s : Nat) (op : BoolGateOp) (off : Nat) : Bool ⊕ Nat :=
  match op with
  | .input idx => if off = 2 then .inr idx else .inl false
  | _ => .inl (OracleCircuit.lookup (encodeBoolGateSlot n s op) off)

private theorem constEvalSlotWire_spec (n s : Nat) (x₀ : Word) (op : BoolGateOp) (off : Nat) :
    (match constEvalSlotWire n s op off with
      | .inl b => b
      | .inr idx => OracleCircuit.lookup x₀ idx) =
      OracleCircuit.lookup (encodeBoolGateSlot n s (constEvalGate x₀ op)) off := by
  cases op with
  | const0 | const1 | not _ | and _ _ | or _ _ => rfl
  | input idx =>
      dsimp only [constEvalSlotWire, constEvalGate]
      cases hlk : OracleCircuit.lookup x₀ idx with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : off = 2
          · subst h2; simp only [↓reduceIte, hlk]; rfl
          · simp only [h2, ↓reduceIte]
            let w := [false, false, false] ++ (List.range n).map (fun _ => false) ++
              (List.range s).map (fun _ => false) ++ (List.range s).map (fun _ => false)
            have hmem_false : ∀ b ∈ w, b = false := by
              intro b hb
              simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_map] at hb
              rcases hb with (((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
            change false = OracleCircuit.lookup w off
            dsimp only [OracleCircuit.lookup]
            cases hget : w[off]? with
            | none => rfl
            | some b => exact (hmem_false b (List.mem_of_getElem? hget)).symm
      | true =>
          simp only [↓reduceIte]
          by_cases h2 : off = 2
          · subst h2; simp only [↓reduceIte, hlk]; rfl
          · simp only [h2, ↓reduceIte]
            let rest := (List.range n).map (fun _ => false) ++
              ((List.range s).map (fun _ => false) ++ (List.range s).map (fun _ => false))
            have h2f : ∀ k ≠ 2, OracleCircuit.lookup ([false, false, true] ++ rest) k = false := by
              intro k hk
              dsimp only [OracleCircuit.lookup]
              rcases Nat.lt_or_ge k 3 with hlt | hge
              · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
              · rw [List.getElem?_append_right (by simp; omega)]
                have hmem_false : ∀ b ∈ rest, b = false := by
                  intro b hb
                  simp only [rest, List.mem_append, List.mem_map] at hb
                  rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                cases hget : rest[k - 3]? with
                | none => rfl
                | some b => exact hmem_false b (List.mem_of_getElem? hget)
            have heq : encodeBoolGateSlot n s .const1 = [false, false, true] ++ rest := by
              dsimp only [encodeBoolGateSlot, rest]
              simp only [List.append_assoc]
            rw [heq, h2f off h2]

/-- Depth-`0`, size-`1` wire-substitution map `constEvalPackedWire B i : Bool ⊕ Nat` computing bit
`i` of `encodeUnaryPrefix2 n s (encodeBoolCircuit (constEvalCircuit B x₀))` directly from `x₀`. -/
def constEvalPackedWire (B : BoolCircuitDAG) (i : Nat) : Bool ⊕ Nat :=
  let n := B.varCount
  let s := B.gates.length
  let pref := n + s + 2
  if i < pref then
    .inl (OracleCircuit.lookup (encodeUnaryPrefix2 n s []) i)
  else
    let stride := circuitGateStride n s
    let rel := i - pref
    let g := rel / stride
    let off := rel % stride
    match B.gates[g]? with
    | some op => constEvalSlotWire n s op off
    | none => .inl false

private theorem constEvalPackedWire_inBounds (B : BoolCircuitDAG) (hB : B.WellFormed) (i : Nat) :
    match constEvalPackedWire B i with
    | .inl _ => True
    | .inr idx => idx < B.varCount := by
  dsimp only [constEvalPackedWire]
  split_ifs with hlt
  · trivial
  · cases hg : B.gates[(i - (B.varCount + B.gates.length + 2)) /
        circuitGateStride B.varCount B.gates.length]? with
    | none => trivial
    | some op =>
        cases op with
        | const0 | const1 | not _ | and _ _ | or _ _ => trivial
        | input idx =>
            dsimp only [constEvalSlotWire]
            split_ifs with h2
            · have hlt_g : (i - (B.varCount + B.gates.length + 2)) /
                  circuitGateStride B.varCount B.gates.length < B.gates.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; cases hg
              have hv := hB.2 ⟨_, hlt_g⟩
              rw [List.getElem?_eq_getElem hlt_g, Option.some.injEq] at hg
              rw [hg] at hv
              simpa [BoolGateOp.valid] using hv
            · trivial

/-- Exact bit-level correctness of `constEvalPackedWire`: evaluating it at `x₀` recovers bit `i`
of `encodeUnaryPrefix2 B.varCount B.gates.length (encodeBoolCircuit (constEvalCircuit B x₀))`. -/
theorem constEvalPackedWire_spec (B : BoolCircuitDAG) (x₀ : Word) (i : Nat) :
    (match constEvalPackedWire B i with
      | .inl b => b
      | .inr idx => OracleCircuit.lookup x₀ idx) =
      OracleCircuit.lookup
        (encodeUnaryPrefix2 B.varCount B.gates.length (encodeBoolCircuit (constEvalCircuit B x₀))) i := by
  let n := B.varCount
  let s := B.gates.length
  let pref := n + s + 2
  let stride := circuitGateStride n s
  have hstr_pos : 0 < stride := by dsimp only [stride, circuitGateStride]; omega
  dsimp only [constEvalPackedWire]
  split_ifs with hlt
  · rw [encodeUnaryPrefix2_lookup n s [] i, encodeUnaryPrefix2_lookup n s _ i]
    split_ifs <;> first | rfl | omega
  · rw [encodeUnaryPrefix2_lookup n s _ i]
    have hnot1 : ¬ (i < n) := by omega
    have hnot2 : ¬ (i = n) := by omega
    have hnot3 : ¬ (i < n + 1 + s) := by omega
    have hnot4 : ¬ (i = n + 1 + s) := by omega
    simp only [hnot1, hnot2, hnot3, hnot4, ↓reduceIte]
    have hrel_eq : i - (n + 1 + s + 1) = i - pref := by dsimp only [pref]; omega
    rw [hrel_eq]
    let rel := i - pref
    let g := rel / stride
    let off := rel % stride
    have hdiv : g * stride + off = rel := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod rel stride
    have hoff : off < stride := Nat.mod_lt rel hstr_pos
    have hstr_eq : circuitGateStride (constEvalCircuit B x₀).varCount (constEvalCircuit B x₀).gates.length =
        stride := by
      dsimp only [stride, constEvalCircuit, n, s]; rw [List.length_map]
    by_cases hg : g < s
    · rw [List.getElem?_eq_getElem hg]
      have hlk := encodeBoolCircuit_lookup (constEvalCircuit B x₀) (g := g) (off := off)
        (by rw [constEvalCircuit_gates_length]; exact hg) (by rw [hstr_eq]; exact hoff)
      rw [hstr_eq] at hlk
      change (match constEvalSlotWire n s B.gates[g] off with
        | .inl b => b | .inr idx => OracleCircuit.lookup x₀ idx) =
        OracleCircuit.lookup (encodeBoolCircuit (constEvalCircuit B x₀)) rel
      rw [← hdiv, hlk]
      have hgate : (constEvalCircuit B x₀).gates[g]'(by rw [constEvalCircuit_gates_length]; exact hg) =
          constEvalGate x₀ B.gates[g] := by
        simp only [constEvalCircuit, List.getElem_map]
      rw [hgate, constEvalCircuit_gates_length]
      exact constEvalSlotWire_spec n s x₀ B.gates[g] off
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hg)]
      have hge_len : (encodeBoolCircuit (constEvalCircuit B x₀)).length ≤ rel := by
        rw [encodeBoolCircuit_length, constEvalCircuit_gates_length]
        have hlen_eq : circuitEncLen (constEvalCircuit B x₀).varCount s = s * stride := by
          dsimp only [circuitEncLen, constEvalCircuit, stride, n, s]
        rw [hlen_eq]
        have hmul : s * stride ≤ g * stride := Nat.mul_le_mul_right stride (Nat.le_of_not_lt hg)
        omega
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_none hge_len]; rfl

/-- Linear-size `(5 * n + 1)`-gate `BoolCircuitDAG` computing `parityWord` on `n`-bit inputs. -/
def parityDAGGates : Nat → List BoolGateOp
  | 0 => [.const0]
  | k + 1 =>
      let prev := parityDAGGates k
      let p := prev.length - 1
      let b := prev.length
      prev ++ [.input k, .or p b, .and p b, .not (b + 2), .and (b + 1) (b + 3)]

private theorem parityDAGGates_length (n : Nat) : (parityDAGGates n).length = 5 * n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [parityDAGGates, List.length_append, List.length_cons, List.length_nil, ih]
      omega

private theorem parityDAGGates_valid :
    ∀ (n m i : Nat), n ≤ m → (hi : i < (parityDAGGates n).length) →
      let gs := parityDAGGates n
      (gs[i]'hi).valid m i = true
  | 0, m, i, _, hi => by
      have hi0 : i = 0 := by simp [parityDAGGates] at hi; omega
      subst hi0; rfl
  | k + 1, m, i, hkm, hi => by
      have hplen : (parityDAGGates k).length = 5 * k + 1 := parityDAGGates_length k
      dsimp only [parityDAGGates] at hi ⊢
      rcases Nat.lt_or_ge i (parityDAGGates k).length with hilt | hige
      · rw [List.getElem_append_left hilt]
        exact parityDAGGates_valid k m i (by omega) hilt
      · rw [List.getElem_append_right hige]
        have hd_lt : i - (parityDAGGates k).length < 5 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
        rcases (show i - (parityDAGGates k).length = 0 ∨ i - (parityDAGGates k).length = 1 ∨
            i - (parityDAGGates k).length = 2 ∨ i - (parityDAGGates k).length = 3 ∨
            i - (parityDAGGates k).length = 4 by omega) with h0 | h1 | h2 | h3 | h4
        · simp [h0, BoolGateOp.valid]; omega
        · simp [h1, BoolGateOp.valid]; omega
        · simp [h2, BoolGateOp.valid]; omega
        · simp [h3, BoolGateOp.valid]; omega
        · simp [h4, BoolGateOp.valid]; omega

/-- Explicit `(5 * n + 1)`-gate `BoolCircuitDAG` for `PARITY` on `n`-bit inputs. -/
def parityDAG (n : Nat) : BoolCircuitDAG where
  varCount := n
  gates := parityDAGGates n

/-- Exact gate count of `parityDAG n` is `5 * n + 1`. -/
@[simp] theorem parityDAG_gates_length (n : Nat) : (parityDAG n).gates.length = 5 * n + 1 :=
  parityDAGGates_length n

/-- `parityDAG n` is well-formed for every `n`. -/
theorem parityDAG_wellFormed (n : Nat) : (parityDAG n).WellFormed :=
  ⟨by simp [parityDAG, parityDAGGates_length],
    fun ⟨i, hi⟩ => parityDAGGates_valid n n i le_rfl hi⟩

private theorem evalBoolGates_append_unprov (x : Word) (gs₁ gs₂ : List BoolGateOp) (acc : Word) :
    evalBoolGates x (gs₁ ++ gs₂) acc = evalBoolGates x gs₂ (evalBoolGates x gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, evalBoolGates]
      exact ih (acc ++ [g.eval x acc])

private theorem evalBoolGates_length_unprov (x : Word) (gs : List BoolGateOp) (acc : Word) :
    (evalBoolGates x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalBoolGates]
  | cons g gs ih =>
      dsimp only [evalBoolGates]
      rw [ih, List.length_append, List.length_cons, List.length_nil]
      simp only [List.length_cons]
      omega

private theorem lookup_append_left (w : Word) (b : Bool) {i : Nat} (hi : i < w.length) :
    OracleCircuit.lookup (w ++ [b]) i = OracleCircuit.lookup w i := by
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_left hi]

private theorem lookup_append_eq (w : Word) (b : Bool) {i : Nat} (hi : i = w.length) :
    OracleCircuit.lookup (w ++ [b]) i = b := by
  subst hi
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private theorem parityDAGGates_eval (x : Word) :
    ∀ k ≤ x.length,
      OracleCircuit.lookup (evalBoolGates x (parityDAGGates k) []) (5 * k) =
        parityWord (x.take k)
  | 0, _ => rfl
  | k + 1, hk => by
      let prev := parityDAGGates k
      have hplen : prev.length = 5 * k + 1 := parityDAGGates_length k
      let acc0 := evalBoolGates x prev []
      have hacc0_len : acc0.length = 5 * k + 1 := by
        dsimp only [acc0]; rw [evalBoolGates_length_unprov, List.length_nil, Nat.zero_add, hplen]
      have hih : OracleCircuit.lookup acc0 (5 * k) = parityWord (x.take k) :=
        parityDAGGates_eval x k (by omega)
      dsimp only [parityDAGGates]
      rw [evalBoolGates_append_unprov]
      change OracleCircuit.lookup
        (evalBoolGates x [.input k, .or (prev.length - 1) prev.length,
          .and (prev.length - 1) prev.length, .not (prev.length + 2),
          .and (prev.length + 1) (prev.length + 3)] acc0) (5 * (k + 1)) =
        parityWord (x.take (k + 1))
      rw [hplen]
      simp only [Nat.add_sub_cancel, evalBoolGates, BoolGateOp.eval]
      have h0 : OracleCircuit.lookup (acc0 ++ [OracleCircuit.lookup x k]) (5 * k) =
          parityWord (x.take k) := by
        rw [lookup_append_left _ _ (by omega)]; exact hih
      have h1 : OracleCircuit.lookup (acc0 ++ [OracleCircuit.lookup x k]) (5 * k + 1) =
          OracleCircuit.lookup x k :=
        lookup_append_eq _ _ (by omega)
      set a := parityWord (x.take k)
      set b := OracleCircuit.lookup x k
      rw [h0, h1]
      have h2a : OracleCircuit.lookup ((acc0 ++ [b]) ++ [a || b]) (5 * k) = a := by
        rw [lookup_append_left _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len]; omega)]
        exact h0
      have h2b : OracleCircuit.lookup ((acc0 ++ [b]) ++ [a || b]) (5 * k + 1) = b := by
        rw [lookup_append_left _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len]; omega)]
        exact h1
      rw [h2a, h2b]
      have h3 : OracleCircuit.lookup (((acc0 ++ [b]) ++ [a || b]) ++ [a && b]) (5 * k + 1 + 2) =
          (a && b) :=
        lookup_append_eq _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len])
      rw [h3]
      have h4a : OracleCircuit.lookup
          ((((acc0 ++ [b]) ++ [a || b]) ++ [a && b]) ++ [!(a && b)]) (5 * k + 1 + 1) = (a || b) := by
        rw [lookup_append_left _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len]; omega),
          lookup_append_left _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len]; omega),
          lookup_append_eq _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len])]
      have h4b : OracleCircuit.lookup
          ((((acc0 ++ [b]) ++ [a || b]) ++ [a && b]) ++ [!(a && b)]) (5 * k + 1 + 3) =
          !(a && b) :=
        lookup_append_eq _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len])
      rw [h4a, h4b]
      have h5 : OracleCircuit.lookup
          (((((acc0 ++ [b]) ++ [a || b]) ++ [a && b]) ++ [!(a && b)]) ++ [(a || b) && !(a && b)])
          (5 * (k + 1)) = ((a || b) && !(a && b)) :=
        lookup_append_eq _ _ (by simp only [List.length_append, List.length_singleton, hacc0_len]; omega)
      rw [h5]
      have htake : x.take (k + 1) = x.take k ++ [b] := by
        have hk' : k < x.length := by omega
        rw [List.take_succ_eq_append_getElem hk']
        congr 1; congr 1
        dsimp only [b, OracleCircuit.lookup]
        rw [List.getElem?_eq_getElem hk', Option.getD_some]
      rw [htake, parityWord_append]
      change ((a || b) && !(a && b)) = (a != parityWord [b])
      cases a <;> cases b <;> rfl

/-- Exact semantic correctness: `(parityDAG n).eval x = parityWord x` for every `x` of length `n`. -/
theorem parityDAG_eval (n : Nat) (x : Word) (hx : x.length = n) :
    (parityDAG n).eval x = parityWord x := by
  dsimp only [BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace, parityDAG]
  rw [parityDAGGates_length, Nat.add_sub_cancel]
  have h := parityDAGGates_eval x n (le_of_eq hx.symm)
  have htake : x.take n = x := by rw [← hx, List.take_length]
  rw [htake] at h
  exact h

/-- `Σ^B_0` string definition extracting the circuit payload `encodeBoolCircuit C` from unary-prefix
packed input string `0` (`encodeUnaryPrefix2 n s payload`) at `(ρ 0 = n, ρ 1 = s)`. -/
def packedCircuitSliceDef : SigmaB0StrDef where
  lenTerm := circuitEncLenTerm (.var 0) (.var 1)
  bitVar := 10
  bitForm := .mem (.add (.add (.add (.var 0) (.var 1)) (numConst 2)) (.var 10)) 0

/-- `Σ^B_0` string definition extracting the `n`-bit input candidate `x = Y.take n` from witness
string `1` at `ρ 0 = n`. -/
def packedInputSliceDef : SigmaB0StrDef where
  lenTerm := .var 0
  bitVar := 10
  bitForm := .mem (.var 10) 1

/-- `Σ^B_0` string definition extracting the `s`-bit evaluation trace `w = (Y.drop n).take s`
from witness string `1` at `(ρ 0 = n, ρ 1 = s)`. -/
def packedTraceSliceDef : SigmaB0StrDef where
  lenTerm := .var 1
  bitVar := 10
  bitForm := .mem (.add (.var 0) (.var 10)) 1

/-- Uniform `Σ^B_0` matrix `witnessedCircuitLBMatrix fBit` for witnessed circuit lower-bound proofs
`SecondOrderProof T [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]`:
for every unary-prefix split `(n, s)` in `X₀ = 1^n 0 1^s 0 enc(C)`, if `C` is a well-formed
`BoolCircuitDAG`, then `X₁` packs `(x, w)` where `w = C.evalTrace x` and `w[s - 1] ≠ fBit(x)`. -/
def witnessedCircuitLBMatrix (fBit : SigmaB0Form) : SigmaB0Form :=
  let vBase := max 25 (fBit.maxVar + 2)
  let cVar := 2
  let xVar := 3
  let wVar := 4
  let wf := circuitWellFormedForm cVar (.var 0) (.var 1) vBase
  let body :=
    SigmaB0Form.and
      (validEvalTraceForm cVar xVar wVar (.var 0) (.var 1) vBase)
      (.neg (.iff (outputBitForm wVar (.var 1) vBase) fBit))
  let core :=
    (((SigmaB0Form.imp wf body).substStr wVar packedTraceSliceDef).substStr
      xVar packedInputSliceDef).substStr cVar packedCircuitSliceDef
  .bAll 0 (.len 0)
    (.bAll 1 (.len 0)
      (.imp (isUnarySplit2Form 0 1 20) core))

private theorem sat_witnessedCircuitLBMatrix_eval {fBit : SigmaB0Form} {n s : Nat}
    (hs : 1 ≤ s) (C : BoolCircuitDAG) (hCwf : C.WellFormed)
    (hCn : C.varCount = n) (hCs : C.gates.length = s) (Y : Word)
    (hYlen : n + s ≤ Y.length)
    (hsat : satSigmaB0 (fun _ => 0)
      (updateEnv (singleStr (encodeUnaryPrefix2 n s (encodeBoolCircuit C))) 1 Y)
      (witnessedCircuitLBMatrix fBit) = true) :
    OracleCircuit.lookup Y (n + s - 1) = C.eval (Y.take n) := by
  let enc := encodeUnaryPrefix2 n s (encodeBoolCircuit C)
  let σ := updateEnv (singleStr enc) 1 Y
  let ρ := updateEnv (updateEnv (fun _ => 0) 0 n) 1 s
  have hn_lt : n < enc.length := by
    dsimp only [enc]; rw [encodeUnaryPrefix2_length]; omega
  have hs_lt : s < enc.length := by
    dsimp only [enc]; rw [encodeUnaryPrefix2_length]; omega
  have hlen0 : (σ 0).length = enc.length := by
    dsimp only [σ, singleStr, updateEnv]; rfl
  have h1 : satSigmaB0 ρ σ
      (.imp (isUnarySplit2Form 0 1 20)
        ((((SigmaB0Form.imp
            (circuitWellFormedForm 2 (.var 0) (.var 1) (max 25 (fBit.maxVar + 2)))
            (.and (validEvalTraceForm 2 3 4 (.var 0) (.var 1) (max 25 (fBit.maxVar + 2)))
              (.neg (.iff (outputBitForm 4 (.var 1) (max 25 (fBit.maxVar + 2))) fBit)))).substStr
            4 packedTraceSliceDef).substStr
          3 packedInputSliceDef).substStr 2 packedCircuitSliceDef)) = true := by
    dsimp only [witnessedCircuitLBMatrix, satSigmaB0] at hsat
    rw [List.all_eq_true] at hsat
    have h0 := hsat n (List.mem_range.mpr (by
      change n < (σ 0).length; rw [hlen0]; exact hn_lt))
    rw [List.all_eq_true] at h0
    exact h0 s (List.mem_range.mpr (by
      change s < (σ 0).length; rw [hlen0]; exact hs_lt))
  have hsplit : satSigmaB0 ρ σ (isUnarySplit2Form 0 1 20) = true := by
    have h1_unused : (isUnarySplit2Form 0 1 20).hasStrVar 1 = false := by
      simp [isUnarySplit2Form, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    dsimp only [σ]
    rw [satSigmaB0_updateStr_unused 1 Y (singleStr enc) (isUnarySplit2Form 0 1 20) ρ h1_unused]
    exact (sat_isUnarySplit2Form_iff 0 1 20 (by omega) (by omega) n s (encodeBoolCircuit C) ρ).mpr
      ⟨by simp [ρ, updateEnv], by simp [ρ, updateEnv]⟩
  rw [satSigmaB0_imp, hsplit] at h1
  change (!true || satSigmaB0 ρ σ _) = true at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  rw [satSigmaB0_substStr, satSigmaB0_substStr, satSigmaB0_substStr] at h1
  have hρ0 : ρ 0 = n := by simp [ρ, updateEnv]
  have hρ1 : ρ 1 = s := by simp [ρ, updateEnv]
  have hcSlice : packedCircuitSliceDef.eval ρ σ = encodeBoolCircuit C := by
    dsimp only [SigmaB0StrDef.eval, packedCircuitSliceDef]
    have hlen_c : (circuitEncLenTerm (.var 0) (.var 1)).eval ρ σ = (encodeBoolCircuit C).length := by
      rw [circuitEncLenTerm_eval, encodeBoolCircuit_length, hCn, hCs]
      simp [NumTerm.eval, NumTerm.evalLen, hρ0, hρ1]
    rw [hlen_c]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < (encodeBoolCircuit C).length := by
      simp only [List.length_map, List.length_range] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
      numConst_evalLen]
    have hρ'0 : updateEnv ρ 10 i 0 = n := by simp [updateEnv, hρ0]
    have hρ'1 : updateEnv ρ 10 i 1 = s := by simp [updateEnv, hρ1]
    have hρ'10 : updateEnv ρ 10 i 10 = i := by simp [updateEnv]
    rw [hρ'0, hρ'1, hρ'10]
    have hσ0 : σ 0 = enc := by simp [σ, updateEnv, singleStr]
    rw [hσ0]
    have hlk := encodeUnaryPrefix2_lookup n s (encodeBoolCircuit C) (n + s + 2 + i)
    simp only [show ¬(n + s + 2 + i < n) by omega, show ¬(n + s + 2 + i = n) by omega,
      show ¬(n + s + 2 + i < n + 1 + s) by omega, show ¬(n + s + 2 + i = n + 1 + s) by omega,
      show n + s + 2 + i - (n + 1 + s + 1) = i by omega, ↓reduceIte] at hlk
    rw [hlk]
    simp [OracleCircuit.lookup, List.getElem?_eq_getElem hi]
  rw [hcSlice] at h1
  have hxSlice : packedInputSliceDef.eval ρ (updateEnv σ 2 (encodeBoolCircuit C)) = Y.take n := by
    dsimp only [SigmaB0StrDef.eval, packedInputSliceDef]
    have hlen_x : (NumTerm.var 0).eval ρ (updateEnv σ 2 (encodeBoolCircuit C)) = n := hρ0
    rw [hlen_x]
    apply List.ext_getElem (by simp [Nat.min_eq_left (show n ≤ Y.length by omega)])
    intro i hi1 hi2
    have hi : i < n := by simp at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
      List.getElem_take]
    rw [updateEnv_same, updateEnv_ne (hne := by decide), show σ 1 = Y by simp [σ, updateEnv]]
    simp [OracleCircuit.lookup, List.getElem?_eq_getElem (by omega : i < Y.length)]
  rw [hxSlice] at h1
  have hwSlice : packedTraceSliceDef.eval ρ
      (updateEnv (updateEnv σ 2 (encodeBoolCircuit C)) 3 (Y.take n)) =
      (Y.drop n).take s := by
    dsimp only [SigmaB0StrDef.eval, packedTraceSliceDef]
    have hlen_w : (NumTerm.var 1).eval ρ
        (updateEnv (updateEnv σ 2 (encodeBoolCircuit C)) 3 (Y.take n)) = s := hρ1
    rw [hlen_w]
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have hi : i < s := by simp at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
      List.getElem_take, List.getElem_drop]
    have hρ'0 : updateEnv ρ 10 i 0 = n := by simp [updateEnv, hρ0]
    have hρ'10 : updateEnv ρ 10 i 10 = i := by simp [updateEnv]
    rw [hρ'0, hρ'10, updateEnv_ne (hne := by decide), updateEnv_ne (hne := by decide),
      show σ 1 = Y by simp [σ, updateEnv]]
    simp [OracleCircuit.lookup, List.getElem?_eq_getElem (by omega : n + i < Y.length)]
  rw [hwSlice] at h1
  let σ' := updateEnv (updateEnv (updateEnv σ 2 (encodeBoolCircuit C)) 3 (Y.take n)) 4 ((Y.drop n).take s)
  have hwf : satSigmaB0 ρ σ'
      (circuitWellFormedForm 2 (.var 0) (.var 1) (max 25 (fBit.maxVar + 2))) = true := by
    refine sat_circuitWellFormedForm_of_encode (by dsimp only [NumTerm.maxVar]; omega)
      (by dsimp only [NumTerm.maxVar]; omega) ρ σ' C hCwf
      (by simpa [NumTerm.eval, NumTerm.evalLen] using hCn.trans hρ0.symm)
      (by simpa [NumTerm.eval, NumTerm.evalLen] using hCs.trans hρ1.symm)
      (by dsimp only [σ']; simp [updateEnv])
  rw [satSigmaB0_imp, hwf] at h1
  change (!true || (satSigmaB0 ρ σ' _ && _)) = true at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  have htr := (sat_validEvalTraceForm_iff (cVar := 2) (xVar := 3) (wVar := 4)
    (vBase := max 25 (fBit.maxVar + 2)) (by dsimp only [NumTerm.maxVar]; omega)
    (by dsimp only [NumTerm.maxVar]; omega) ρ σ' C hCwf
    (by simpa [NumTerm.eval, NumTerm.evalLen] using hCn.trans hρ0.symm)
    (by simpa [NumTerm.eval, NumTerm.evalLen] using hCs.trans hρ1.symm)
    (by dsimp only [σ']; simp [updateEnv])).mp h1.1
  have hσ'4 : σ' 4 = (Y.drop n).take s := by dsimp only [σ']; simp [updateEnv]
  have hσ'3 : σ' 3 = Y.take n := by dsimp only [σ']; simp [updateEnv]
  rw [hσ'4, hσ'3] at htr
  have hbit : OracleCircuit.lookup ((Y.drop n).take s) (s - 1) =
      OracleCircuit.lookup (C.evalTrace (Y.take n)) (s - 1) := congrArg (fun w => OracleCircuit.lookup w (s - 1)) htr
  have hce : OracleCircuit.lookup (C.evalTrace (Y.take n)) (s - 1) = C.eval (Y.take n) := by
    dsimp only [BoolCircuitDAG.eval]; rw [hCs]
  rw [← hce, ← hbit]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by omega : n + s - 1 < Y.length),
    List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.getElem_take, List.getElem_drop]
  congr 1; omega

private theorem parityPackedLen_le_pow6 (n : Nat) :
    n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1) + 2 ≤ (n + 2) ^ 6 := by
  have hstride : circuitGateStride n (5 * n + 1) = 11 * n + 5 := by
    dsimp only [circuitGateStride]; omega
  have henc : circuitEncLen n (5 * n + 1) = (5 * n + 1) * (11 * n + 5) := by
    dsimp only [circuitEncLen]; rw [hstride]
  rw [henc]
  rcases n with _ | _ | m
  · decide
  · decide
  · have h1 : (m + 2) + (5 * (m + 2) + 1) + 2 + (5 * (m + 2) + 1) * (11 * (m + 2) + 5) + 2 ≤
        55 * (m + 4) ^ 2 := by
      have hsq : (m + 4) ^ 2 = (m + 4) * (m + 4) := Nat.pow_two _
      rw [hsq]
      nlinarith
    have h4 : 55 ≤ (m + 4) ^ 4 := by
      calc 55 ≤ 4 ^ 4 := by decide
        _ ≤ (m + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc (m + 2) + (5 * (m + 2) + 1) + 2 + (5 * (m + 2) + 1) * (11 * (m + 2) + 5) + 2
        ≤ 55 * (m + 4) ^ 2 := h1
      _ ≤ (m + 4) ^ 4 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ h4
      _ = (m + 4) ^ 6 := by rw [← Nat.pow_add]

/-- **Unconditional `V⁰` Witnessed Circuit Lower-Bound Impossibility
(`v0_cannot_prove_witnessed_lb_unconditional`):**
for ANY target formula `fBit` and ANY polynomial witness length term `lenTerm` large enough to
hold `(x, w)` for linear-size `(5 * n + 1)`-gate circuits, `V⁰` **unconditionally cannot prove**
`∃ Y (|Y| = lenTerm), witnessedCircuitLBMatrix fBit` (extracting a `V⁰` witness collapses `PARITY`
into `InAC0NoXor`, directly contradicting `parity_not_inAC0NoXor`). -/
theorem v0_cannot_prove_witnessed_lb_unconditional (lenTerm : NumTerm) (fBit : SigmaB0Form)
    (hLenBig : ∀ n : Nat,
      let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
      n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) :
    IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨G, hAC0, hsat⟩ := soProof_packed2_witnessing_in_ac0 lenTerm (witnessedCircuitLBMatrix fBit) π
  obtain ⟨hGlen, d, k, F, hF⟩ := hAC0
  apply parity_not_inAC0NoXor
  let s (n : Nat) : Nat := 5 * n + 1
  let N (n : Nat) : Nat := n + s n + 2 + circuitEncLen n (s n)
  let idx (n : Nat) : Nat := n + s n - 1
  let wMap (n : Nat) (i : Fin (N n)) : Bool ⊕ Fin n :=
    match constEvalPackedWire (parityDAG n) i.val with
    | .inl b => .inl b
    | .inr j => if hj : j < n then .inr ⟨j, hj⟩ else .inl false
  let D (n : Nat) : AC02Formula n := substAC02 (wMap n) (F (N n) (idx n))
  have hidx_lt : ∀ n, idx n < lenTerm.evalLen (fun _ => 0) (singleLen (N n)) := by
    intro n; have h := hLenBig n; dsimp only [idx, s, N] at h ⊢; omega
  refine ⟨d, 6 * k, D,
    fun n => (substAC02_hasNoXor (wMap n) (F (N n) (idx n))).trans
      (hF (N n) (idx n) (hidx_lt n)).1,
    fun n => le_trans (substAC02_depth_le (wMap n) (F (N n) (idx n)))
      (hF (N n) (idx n) (hidx_lt n)).2.1,
    fun n => ?_,
    fun n x hx => ?_⟩
  · dsimp only [D]
    rw [substAC02_size]
    calc (F (N n) (idx n)).size
        ≤ (N n + 2) ^ k := (hF (N n) (idx n) (hidx_lt n)).2.2.1
      _ ≤ ((n + 2) ^ 6) ^ k := Nat.pow_le_pow_left (parityPackedLen_le_pow6 n) k
      _ = (n + 2) ^ (6 * k) := (Nat.pow_mul (n + 2) 6 k).symm
  · dsimp only [D]
    rw [substAC02_eval]
    let C := constEvalCircuit (parityDAG n) x
    let enc := encodeUnaryPrefix2 n (s n) (encodeBoolCircuit C)
    have hCwf : C.WellFormed := constEvalCircuit_wellFormed (parityDAG n) (parityDAG_wellFormed n) x
    have hCs : C.gates.length = s n := by
      dsimp only [C, s]; rw [constEvalCircuit_gates_length, parityDAG_gates_length]
    have henc_len : enc.length = N n := by
      dsimp only [enc, N, C, s]
      rw [encodeUnaryPrefix2_length, encodeBoolCircuit_length, constEvalCircuit_gates_length,
        parityDAG_gates_length]
      dsimp only [constEvalCircuit, parityDAG]; omega
    have hassign : (fun v : Fin (N n) => match wMap n v with
        | .inl b => b | .inr j => wordAssignment x j) = wordAssignment enc := by
      funext i
      dsimp only [wMap, wordAssignment]
      have hib := constEvalPackedWire_inBounds (parityDAG n) (parityDAG_wellFormed n) i.val
      have hsp := constEvalPackedWire_spec (parityDAG n) x i.val
      rw [parityDAG_gates_length] at hsp
      cases hw : constEvalPackedWire (parityDAG n) i.val with
      | inl b =>
          rw [hw] at hsp
          exact hsp
      | inr j =>
          rw [hw] at hib hsp
          have hj : j < n := hib
          simp only [hj, ↓reduceDIte]
          exact hsp
    trans ((F (N n) (idx n)).eval (wordAssignment enc))
    · congr 1
    rw [(hF (N n) (idx n) (hidx_lt n)).2.2.2 enc henc_len]
    have hYlen : n + s n ≤ (G enc).length := by
      rw [hGlen enc, henc_len]; exact hLenBig n
    have hev := sat_witnessedCircuitLBMatrix_eval (fBit := fBit) (n := n) (s := s n)
      (by dsimp only [s]; omega) C hCwf rfl hCs (G enc) hYlen (hsat n (s n) (encodeBoolCircuit C))
    rw [hev]
    change C.eval ((G enc).take n) = parityWord x
    rw [constEvalCircuit_eval, parityDAG_eval n x hx]

private theorem polyPackedLen_le (P_A P_k n : Nat) (hA : 1 ≤ P_A) :
    let s := P_A * (n + 2) ^ P_k
    n + s + 2 + circuitEncLen n s + 2 ≤ (4 * P_A * P_A + 7 * P_A) * (n + 2) ^ (2 * P_k + 1) := by
  intro s
  have hpow_ge : 1 ≤ (n + 2) ^ P_k := Nat.pow_pos (by omega)
  have h1 : n + 2 ≤ (n + 2) ^ 1 := by simp
  have h2 : s ≤ P_A * (n + 2) ^ P_k := le_rfl
  have hstride : circuitGateStride n s = 3 + n + 2 * s := rfl
  have henc : circuitEncLen n s = s * (3 + n + 2 * s) := by
    dsimp only [circuitEncLen, circuitGateStride]
  rw [henc]
  have h3n : 3 + n ≤ 2 * (n + 2) := by omega
  have h2s : 2 * s ≤ 2 * P_A * (n + 2) ^ P_k := by
    dsimp only [s]; rw [Nat.mul_assoc]
  have hpow_le : (n + 2) ^ P_k ≤ (n + 2) ^ (P_k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_n2 : n + 2 ≤ (n + 2) ^ (P_k + 1) := by
    calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 2) ^ (P_k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hstr_le : 3 + n + 2 * s ≤ (2 + 2 * P_A) * (n + 2) ^ (P_k + 1) := by
    calc 3 + n + 2 * s ≤ 2 * (n + 2) + 2 * P_A * (n + 2) ^ P_k := by omega
      _ ≤ 2 * (n + 2) ^ (P_k + 1) + 2 * P_A * (n + 2) ^ (P_k + 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left 2 hpow_n2)
            (Nat.mul_le_mul_left (2 * P_A) hpow_le)
      _ = (2 + 2 * P_A) * (n + 2) ^ (P_k + 1) := by rw [Nat.add_mul]
  have hmul : s * (3 + n + 2 * s) ≤ P_A * (2 + 2 * P_A) * (n + 2) ^ (2 * P_k + 1) := by
    calc s * (3 + n + 2 * s)
        ≤ (P_A * (n + 2) ^ P_k) * ((2 + 2 * P_A) * (n + 2) ^ (P_k + 1)) :=
          Nat.mul_le_mul le_rfl hstr_le
      _ = P_A * (2 + 2 * P_A) * ((n + 2) ^ P_k * (n + 2) ^ (P_k + 1)) := by ring
      _ = P_A * (2 + 2 * P_A) * (n + 2) ^ (2 * P_k + 1) := by
          rw [← Nat.pow_add, show P_k + (P_k + 1) = 2 * P_k + 1 by omega]
  have hlin : n + s + 2 + 2 ≤ (3 + P_A) * (n + 2) ^ (2 * P_k + 1) := by
    have hpk : (n + 2) ^ P_k ≤ (n + 2) ^ (2 * P_k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hn1 : n + 2 ≤ (n + 2) ^ (2 * P_k + 1) := by
      calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2) ^ (2 * P_k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc n + s + 2 + 2 ≤ 3 * (n + 2) + P_A * (n + 2) ^ P_k := by dsimp only [s]; omega
      _ ≤ 3 * (n + 2) ^ (2 * P_k + 1) + P_A * (n + 2) ^ (2 * P_k + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 hn1) (Nat.mul_le_mul_left P_A hpk)
      _ = (3 + P_A) * (n + 2) ^ (2 * P_k + 1) := by rw [Nat.add_mul]
  have hcoeff : (3 + P_A) + P_A * (2 + 2 * P_A) ≤ 4 * P_A * P_A + 7 * P_A := by nlinarith
  calc n + s + 2 + s * (3 + n + 2 * s) + 2
      = (n + s + 2 + 2) + s * (3 + n + 2 * s) := by omega
    _ ≤ (3 + P_A) * (n + 2) ^ (2 * P_k + 1) + P_A * (2 + 2 * P_A) * (n + 2) ^ (2 * P_k + 1) :=
        Nat.add_le_add hlin hmul
    _ = ((3 + P_A) + P_A * (2 + 2 * P_A)) * (n + 2) ^ (2 * P_k + 1) := (Nat.add_mul _ _ _).symm
    _ ≤ (4 * P_A * P_A + 7 * P_A) * (n + 2) ^ (2 * P_k + 1) := Nat.mul_le_mul_right _ hcoeff

/-- **Witnessed Lower-Bound Collapse for `VTC⁰` (`vtc0_witnessed_lb_collapses_to_tc0`):**
if `VTC⁰` proves `∃ Y (|Y| = lenTerm), witnessedCircuitLBMatrix fBit`, then EVERY language `L`
computed by a polynomial-size family of `BoolCircuitDAG`s collapses into `InTC0` (via zero-depth
`constEvalPackedWire` wire substitution into the extracted `TC0Witnessable` circuit). -/
theorem vtc0_witnessed_lb_collapses_to_tc0 (lenTerm : NumTerm) (fBit : SigmaB0Form)
    (π : VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])
    (L : Word → Bool) (P_A P_k : Nat) (hPA : 1 ≤ P_A) (B : Nat → BoolCircuitDAG)
    (hBwf : ∀ n, (B n).WellFormed) (hBvc : ∀ n, (B n).varCount = n)
    (hBsz : ∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k)
    (hBeval : ∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x)
    (hLenBig : ∀ n : Nat,
      let s := (B n).gates.length
      let N := n + s + 2 + circuitEncLen n s
      n + s ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) :
    InTC0 L := by
  obtain ⟨G, hTC0, hsat⟩ := soProof_packed2_witnessing_in_tc0 lenTerm (witnessedCircuitLBMatrix fBit) π
  obtain ⟨hGlen, d, A, k, C, hC⟩ := hTC0
  let s (n : Nat) : Nat := (B n).gates.length
  let N (n : Nat) : Nat := n + s n + 2 + circuitEncLen n (s n)
  let idx (n : Nat) : Nat := n + s n - 1
  let D (n : Nat) : TC0Circuit := substTC0 (C (N n) (idx n)) n (constEvalPackedWire (B n))
  let M : Nat := 4 * P_A * P_A + 7 * P_A
  have hidx_lt : ∀ n, idx n < lenTerm.evalLen (fun _ => 0) (singleLen (N n)) := by
    intro n
    have hs1 : 1 ≤ (B n).gates.length := (hBwf n).1
    have h := hLenBig n
    dsimp only [idx, s, N] at h ⊢
    omega
  have hN_le : ∀ n, N n + 2 ≤ M * (n + 2) ^ (2 * P_k + 1) := by
    intro n
    have hmono : N n + 2 ≤
        n + P_A * (n + 2) ^ P_k + 2 + circuitEncLen n (P_A * (n + 2) ^ P_k) + 2 := by
      have hs : (B n).gates.length ≤ P_A * (n + 2) ^ P_k := hBsz n
      have hstr : circuitGateStride n (B n).gates.length ≤
          circuitGateStride n (P_A * (n + 2) ^ P_k) := by
        dsimp only [circuitGateStride]; omega
      have henc : circuitEncLen n (B n).gates.length ≤
          circuitEncLen n (P_A * (n + 2) ^ P_k) :=
        Nat.mul_le_mul hs hstr
      dsimp only [N, s]; omega
    exact le_trans hmono (polyPackedLen_le P_A P_k n hPA)
  have hpow_bound : ∀ n, A * (N n + 2) ^ k ≤ (A * M ^ k) * (n + 2) ^ ((2 * P_k + 1) * k) := by
    intro n
    calc A * (N n + 2) ^ k
        ≤ A * (M * (n + 2) ^ (2 * P_k + 1)) ^ k :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left (hN_le n) k)
      _ = A * (M ^ k * ((n + 2) ^ (2 * P_k + 1)) ^ k) := by rw [Nat.mul_pow]
      _ = (A * M ^ k) * (n + 2) ^ ((2 * P_k + 1) * k) := by rw [← Nat.pow_mul, Nat.mul_assoc]
  refine ⟨d, A * M ^ k, (2 * P_k + 1) * k, D,
    fun n => substTC0_wellFormed (C (N n) (idx n)) n (constEvalPackedWire (B n))
      (hC (N n) (idx n) (hidx_lt n)).1 fun wire _ => by
        have hib := constEvalPackedWire_inBounds (B n) (hBwf n) wire
        rw [hBvc n] at hib; exact hib,
    fun n => rfl,
    fun n => by dsimp only [D]; rw [substTC0_depth]; exact (hC (N n) (idx n) (hidx_lt n)).2.2.1,
    fun n => by
      dsimp only [D, substTC0]
      rw [List.length_map]
      exact le_trans (hC (N n) (idx n) (hidx_lt n)).2.2.2.1 (hpow_bound n),
    fun n => by
      dsimp only [D]
      rw [substTC0_maxAbsWeight]
      exact le_trans (hC (N n) (idx n) (hidx_lt n)).2.2.2.2.1 (hpow_bound n),
    fun n x hx => ?_⟩
  let Bx := constEvalCircuit (B n) x
  let enc := encodeUnaryPrefix2 n (s n) (encodeBoolCircuit Bx)
  have hBxwf : Bx.WellFormed := constEvalCircuit_wellFormed (B n) (hBwf n) x
  have hBxs : Bx.gates.length = s n := constEvalCircuit_gates_length (B n) x
  have henc_len : enc.length = N n := by
    dsimp only [enc, N, Bx, s]
    rw [encodeUnaryPrefix2_length, encodeBoolCircuit_length, constEvalCircuit_gates_length]
    dsimp only [constEvalCircuit]
    rw [hBvc n]; omega
  dsimp only [D]
  rw [substTC0_eval (C (N n) (idx n)) n (constEvalPackedWire (B n))
      (hC (N n) (idx n) (hidx_lt n)).1 enc x fun wire _ => by
    have hsp := constEvalPackedWire_spec (B n) x wire
    rw [hBvc n] at hsp
    exact hsp.symm]
  rw [(hC (N n) (idx n) (hidx_lt n)).2.2.2.2.2 enc henc_len]
  have hYlen : n + s n ≤ (G enc).length := by
    rw [hGlen enc, henc_len]; exact hLenBig n
  have hev := sat_witnessedCircuitLBMatrix_eval (fBit := fBit) (n := n) (s := s n)
    (hBwf n).1 Bx hBxwf (hBvc n) hBxs (G enc) hYlen (hsat n (s n) (encodeBoolCircuit Bx))
  rw [hev, constEvalCircuit_eval]
  exact hBeval n x hx

private theorem log2_mono_unprov {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_contra hlt
  have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_le hlt
  have ha_pos : a ≠ 0 := by
    intro h0; subst h0; simp at hgt
  have h1 : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha_pos).mp le_rfl
  have hb_pos : b ≠ 0 := by omega
  have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb_pos).mp (Nat.lt_succ_self _)
  have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hgt
  omega

private theorem log2_mul_pow_le (M e n : Nat) :
    Nat.log2 (M * (n + 2) ^ e) ≤ e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · have hlt : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hMlt : M < 2 ^ (Nat.log2 M + 1) := by
      rcases Nat.eq_zero_or_pos M with rfl | hpos
      · decide
      · exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hpow : (n + 2) ^ e < 2 ^ ((Nat.log2 (n + 2) + 1) * e) := by
      calc (n + 2) ^ e < (2 ^ (Nat.log2 (n + 2) + 1)) ^ e :=
            Nat.pow_lt_pow_left hlt (by omega)
        _ = 2 ^ ((Nat.log2 (n + 2) + 1) * e) := (Nat.pow_mul _ _ _).symm
    have hprod : M * (n + 2) ^ e < 2 ^ (e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) + 1) := by
      calc M * (n + 2) ^ e
          < 2 ^ (Nat.log2 M + 1) * 2 ^ ((Nat.log2 (n + 2) + 1) * e) :=
            Nat.mul_lt_mul_of_lt_of_lt hMlt hpow
        _ = 2 ^ ((Nat.log2 M + 1) + (Nat.log2 (n + 2) + 1) * e) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ (e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) + 1) := by
            apply Nat.pow_le_pow_right (by decide)
            have hmul_eq : (Nat.log2 (n + 2) + 1) * e = e * Nat.log2 (n + 2) + e := by ring
            omega
    rcases Nat.eq_zero_or_pos (M * (n + 2) ^ e) with hz | hpos
    · rw [hz]; simp
    · have hlt2 := (Nat.log2_lt (by omega)).mpr hprod
      omega

/-- **Witnessed Lower-Bound Collapse for `VNC¹` (`vnc1_witnessed_lb_collapses_to_nc1`):**
if `VNC¹` proves `∃ Y (|Y| = lenTerm), witnessedCircuitLBMatrix fBit`, then EVERY language `L`
computed by a polynomial-size family of `BoolCircuitDAG`s collapses into `InNC1` (via zero-depth
`constEvalPackedWire` wire substitution into the extracted `NC1Witnessable` formula). -/
theorem vnc1_witnessed_lb_collapses_to_nc1 (lenTerm : NumTerm) (fBit : SigmaB0Form)
    (π : VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])
    (L : Word → Bool) (P_A P_k : Nat) (hPA : 1 ≤ P_A) (B : Nat → BoolCircuitDAG)
    (hBwf : ∀ n, (B n).WellFormed) (hBvc : ∀ n, (B n).varCount = n)
    (hBsz : ∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k)
    (hBeval : ∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x)
    (hLenBig : ∀ n : Nat,
      let s := (B n).gates.length
      let N := n + s + 2 + circuitEncLen n s
      n + s ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) :
    InNC1 L := by
  obtain ⟨G, hNC1, hsat⟩ := soProof_packed2_witnessing_in_nc1 lenTerm (witnessedCircuitLBMatrix fBit) π
  obtain ⟨hGlen, c, d, A, k, F, hF⟩ := hNC1
  let s (n : Nat) : Nat := (B n).gates.length
  let N (n : Nat) : Nat := n + s n + 2 + circuitEncLen n (s n)
  let idx (n : Nat) : Nat := n + s n - 1
  let D (n : Nat) : NC1Formula := substNC1 (constEvalPackedWire (B n)) (F (N n) (idx n))
  let M : Nat := 4 * P_A * P_A + 7 * P_A
  let e : Nat := 2 * P_k + 1
  have hidx_lt : ∀ n, idx n < lenTerm.evalLen (fun _ => 0) (singleLen (N n)) := by
    intro n
    have hs1 : 1 ≤ (B n).gates.length := (hBwf n).1
    have h := hLenBig n; dsimp only [idx, s, N] at h ⊢; omega
  have hN_le : ∀ n, N n + 2 ≤ M * (n + 2) ^ e := by
    intro n
    have hmono : N n + 2 ≤
        n + P_A * (n + 2) ^ P_k + 2 + circuitEncLen n (P_A * (n + 2) ^ P_k) + 2 := by
      have hs : (B n).gates.length ≤ P_A * (n + 2) ^ P_k := hBsz n
      have hstr : circuitGateStride n (B n).gates.length ≤
          circuitGateStride n (P_A * (n + 2) ^ P_k) := by
        dsimp only [circuitGateStride]; omega
      have henc : circuitEncLen n (B n).gates.length ≤
          circuitEncLen n (P_A * (n + 2) ^ P_k) :=
        Nat.mul_le_mul hs hstr
      dsimp only [N, s]; omega
    exact le_trans hmono (polyPackedLen_le P_A P_k n hPA)
  refine ⟨c * e, c * (Nat.log2 M + e + 1) + d, A * M ^ k, e * k, D,
    fun n => substNC1_wellFormed (constEvalPackedWire (B n)) (fun wire _ => by
      have hib := constEvalPackedWire_inBounds (B n) (hBwf n) wire
      rw [hBvc n] at hib; exact hib) (F (N n) (idx n)) (hF (N n) (idx n) (hidx_lt n)).1,
    fun n => by
      dsimp only [D]
      have hlog : Nat.log2 (N n + 2) ≤ e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) :=
        le_trans (log2_mono_unprov (hN_le n)) (log2_mul_pow_le M e n)
      calc (substNC1 (constEvalPackedWire (B n)) (F (N n) (idx n))).depth
          ≤ (F (N n) (idx n)).depth := substNC1_depth_le _ _
        _ ≤ c * Nat.log2 (N n + 2) + d := (hF (N n) (idx n) (hidx_lt n)).2.1
        _ ≤ c * (e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1)) + d :=
            Nat.add_le_add_right (Nat.mul_le_mul_left c hlog) d
        _ = (c * e) * Nat.log2 (n + 2) + (c * (Nat.log2 M + e + 1) + d) := by ring,
    fun n => by
      dsimp only [D]
      rw [substNC1_size]
      calc (F (N n) (idx n)).size
          ≤ A * (N n + 2) ^ k := (hF (N n) (idx n) (hidx_lt n)).2.2.1
        _ ≤ A * (M * (n + 2) ^ e) ^ k :=
            Nat.mul_le_mul_left A (Nat.pow_le_pow_left (hN_le n) k)
        _ = A * (M ^ k * ((n + 2) ^ e) ^ k) := by rw [Nat.mul_pow]
        _ = (A * M ^ k) * (n + 2) ^ (e * k) := by rw [← Nat.pow_mul, Nat.mul_assoc],
    fun n x hx => ?_⟩
  let Bx := constEvalCircuit (B n) x
  let enc := encodeUnaryPrefix2 n (s n) (encodeBoolCircuit Bx)
  have hBxwf : Bx.WellFormed := constEvalCircuit_wellFormed (B n) (hBwf n) x
  have hBxs : Bx.gates.length = s n := constEvalCircuit_gates_length (B n) x
  have henc_len : enc.length = N n := by
    dsimp only [enc, N, Bx, s]
    rw [encodeUnaryPrefix2_length, encodeBoolCircuit_length, constEvalCircuit_gates_length]
    dsimp only [constEvalCircuit]
    rw [hBvc n]; omega
  dsimp only [D]
  rw [substNC1_eval (constEvalPackedWire (B n)) enc x (fun wire _ => by
    have hsp := constEvalPackedWire_spec (B n) x wire
    rw [hBvc n] at hsp; exact hsp.symm) (F (N n) (idx n)) (hF (N n) (idx n) (hidx_lt n)).1]
  rw [(hF (N n) (idx n) (hidx_lt n)).2.2.2 enc henc_len]
  have hYlen : n + s n ≤ (G enc).length := by
    rw [hGlen enc, henc_len]; exact hLenBig n
  have hev := sat_witnessedCircuitLBMatrix_eval (fBit := fBit) (n := n) (s := s n)
    (hBwf n).1 Bx hBxwf (hBvc n) hBxs (G enc) hYlen (hsat n (s n) (encodeBoolCircuit Bx))
  rw [hev, constEvalCircuit_eval]
  exact hBeval n x hx

/-! ## Section 4: Krajíček–Pich Multi-Round KPT Refutation Barriers & `V⁰ ⊊ VTC⁰ ⊆ VNC¹` Contrast -/

/-- `AC⁰` KPT refutation resistance of a function `f : Word → Bool` against size `s` circuits:
no constant-round `AC⁰` student (`AC0KPTStudent`) can refute all size-`≤ s n` `BoolCircuitDAG`s
against `circuitEvalTeacher C' f` via `runAdaptiveKPT`. -/
def AC0RefutationResistant (f : Word → Bool) (s : Nat → Nat) : Prop :=
  ∀ (K : Nat) (S : AC0KPTStudent K (fun n => circuitGateStride n (s n) * s n) id s),
    ¬ ∀ (n : Nat) (C : BoolCircuitDAG),
      C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
      let C' := C.padToSize (s n)
      ∃ x : Word,
        runAdaptiveKPT K (S.evalRound n (encodeBoolCircuit C'))
          (circuitEvalTeacher C' f) = some x ∧
        x.length = n ∧ C.eval x ≠ f x

/-- `TC⁰` KPT refutation resistance of `f` against size `s` circuits: no constant-round `TC⁰`
student (`TC0KPTStudent`) can refute all size-`≤ s n` circuits against `circuitEvalTeacher C' f`. -/
def TC0RefutationResistant (f : Word → Bool) (s : Nat → Nat) : Prop :=
  ∀ (K : Nat) (S : TC0KPTStudent K (fun n => circuitGateStride n (s n) * s n) id s),
    ¬ ∀ (n : Nat) (C : BoolCircuitDAG),
      C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
      let C' := C.padToSize (s n)
      ∃ x : Word,
        runAdaptiveKPT K (S.evalRound n (encodeBoolCircuit C'))
          (circuitEvalTeacher C' f) = some x ∧
        x.length = n ∧ C.eval x ≠ f x

/-- `NC¹` KPT refutation resistance of `f` against size `s` circuits: no constant-round `NC¹`
student (`NC1KPTStudent`) can refute all size-`≤ s n` circuits against `circuitEvalTeacher C' f`. -/
def NC1RefutationResistant (f : Word → Bool) (s : Nat → Nat) : Prop :=
  ∀ (K : Nat) (S : NC1KPTStudent K (fun n => circuitGateStride n (s n) * s n) id s),
    ¬ ∀ (n : Nat) (C : BoolCircuitDAG),
      C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
      let C' := C.padToSize (s n)
      ∃ x : Word,
        runAdaptiveKPT K (S.evalRound n (encodeBoolCircuit C'))
          (circuitEvalTeacher C' f) = some x ∧
        x.length = n ∧ C.eval x ≠ f x

/-- **Krajíček–Pich `V⁰` KPT Unprovability Theorem:**
if `f` is `AC0RefutationResistant` for size `s`, then `V⁰` cannot prove the `∀C ∃x ∀w`
circuit lower-bound sequent `circuitLBBodyS2` for `f`. -/
theorem v0_cannot_prove_circuitLB_of_ac0_refutation_resistant
    {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (hRes : AC0RefutationResistant f s) :
    IsEmpty (SecondOrderKPTProof .v0
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨S, hS⟩ := v0_circuitLB_extracts_ac0_kpt_student
    hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval π
  exact hRes π.kptRounds S hS

/-- **Krajíček–Pich `VTC⁰` KPT Unprovability Theorem:**
if `f` is `TC0RefutationResistant` for size `s`, then `VTC⁰` cannot prove the `∀C ∃x ∀w`
circuit lower-bound sequent `circuitLBBodyS2` for `f`. -/
theorem vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
    {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (hRes : TC0RefutationResistant f s) :
    IsEmpty (SecondOrderKPTProof .vtc0
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨S, hS⟩ := vtc0_circuitLB_extracts_tc0_kpt_student
    hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval π
  exact hRes π.kptRounds S hS

/-- **Krajíček–Pich `VNC¹` KPT Unprovability Theorem:**
if `f` is `NC1RefutationResistant` for size `s`, then `VNC¹` cannot prove the `∀C ∃x ∀w`
circuit lower-bound sequent `circuitLBBodyS2` for `f`. -/
theorem vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
    {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (hRes : NC1RefutationResistant f s) :
    IsEmpty (SecondOrderKPTProof .vnc1
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨S, hS⟩ := vnc1_circuitLB_extracts_nc1_kpt_student
    hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval π
  exact hRes π.kptRounds S hS

/-- **Unconditional `V⁰` vs `VTC⁰` vs `VNC¹` Witnessing & Unprovability Contrast
(`v0_vtc0_vnc1_unconditional_witnessing_contrast`):**
contrasts the three strong second-order bounded arithmetic tiers:
1. **`V⁰` (`AC⁰` witnessing):** strictly below `VTC⁰` (`V⁰ ⊬ Parity`), unconditionally unable to
   prove witnessed circuit lower bounds for linear-size `(5 * n + 1)`-gate circuits
   (`v0_cannot_prove_witnessed_lb_unconditional`),
2. **`VTC⁰` (`TC⁰` witnessing):** strictly above `V⁰` (`VTC⁰ ⊢ Parity`, `Majority`, `PHP`),
   yet any `VTC⁰` witnessed lower bound collapses all polynomial-size `BoolCircuitDAG`s into `TC⁰`
   and truth-table lower bounds in `VTC⁰` are blocked by `TC0PRF`s,
3. **`VNC¹` (`NC¹` witnessing):** contains `VTC⁰` (`VTC⁰ ⊆ VNC¹ ⊆ V¹`), yet any `VNC¹`
   witnessed lower bound collapses all polynomial-size `BoolCircuitDAG`s into `NC¹` and
   truth-table lower bounds in `VNC¹` are blocked by `NC1PRF`s. -/
theorem v0_vtc0_vnc1_unconditional_witnessing_contrast :
    -- (1) Strict separation `V⁰ ⊊ VTC⁰` and inclusions `VTC⁰ ⊆ VNC¹ ⊆ V¹`
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (2) Unconditional `V⁰` impossibility for witnessed circuit lower bounds
    (∀ lenTerm fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
    -- (3) `VTC⁰` witnessed LB collapse to `InTC0`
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
    -- (4) `VNC¹` witnessed LB collapse to `InNC1`
    (∀ lenTerm fBit,
      VNC1Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)] →
      ∀ (L : Word → Bool) (P_A P_k : Nat), 1 ≤ P_A → ∀ (B : Nat → BoolCircuitDAG),
        (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
        (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
        (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
        (∀ n, n + (B n).gates.length ≤
          lenTerm.evalLen (fun _ => 0)
            (singleLen (n + (B n).gates.length + 2 + circuitEncLen n (B n).gates.length))) →
        InNC1 L) :=
  ⟨⟨fun _ _ _ => Nonempty.map (v0Calc_to_theory .vtc0),
    fun _ _ _ => Nonempty.map vtc0_to_vnc1,
    fun _ _ _ => Nonempty.map vnc1_to_v1,
    ⟨vtc0_proves_parity_comprehension⟩,
    ⟨vtc0_proves_php⟩,
    v0_cannot_prove_parity_calc⟩,
   v0_cannot_prove_witnessed_lb_unconditional,
   fun lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen =>
     vtc0_witnessed_lb_collapses_to_tc0 lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen,
   fun lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen =>
     vnc1_witnessed_lb_collapses_to_nc1 lenTerm fBit π L P_A P_k hPA B hwf hvc hsz hev hlen⟩

end PNP.PichVTC0AndVNC1Unprovability
