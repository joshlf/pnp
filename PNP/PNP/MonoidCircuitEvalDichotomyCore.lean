/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CC0GroupProgramVarietiesCore
import PNP.SemigroupProgramVarietiesTheorem
import PNP.BDHM92ModpLAndABO99CeqLRankCore
import PNP.Cook85DETInNC2AndTaxonomyTheorem
import PNP.BCDRT89ComplementationAndSharpnessTheorem
import PNP.KPT05WireLinearAC0LowerBoundCore
import PNP.BS94ModCircuitLowerBoundTheorem
import PNP.BBR94Mod6DegreeUpperBound
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Monoid Circuit Evaluation Classification (`BMPT '97`), Coprime `CC[m]` (`CGPT '06`), & `EF` Wire Bounds (`KLPT '06`)

This module formalizes the complexity classification of circuit evaluation over finite monoids and
semigroups alongside coprime modular and Ehrenfeucht–Fraïssé wire lower bounds:

1. **Monoid DAG Circuit Evaluation `Eval(M)` & Non-Solvable `P`-Completeness (`Section 1`,
   Beaudry–McKenzie–Péladeau–Thérien, *SIAM J. Comput.* 26(1):138–152, 1997,
   `doi:10.1137/S0097539793249530`):**
   - Defines DAG monoid circuits `MonoidCircuit M` (`const`, bit-reading `input`, associative
     `mul`) and proves exact division lifting `monoidCircuit_lift_of_divides` along any
     `DividesMonoid N M`.
   - Compiles arbitrary Boolean NAND DAG circuits `BoolDAGCircuit` (`CVP`) in linear size into
     `MonoidCircuit A5` (`boolDAGToMonoidCircuitA5`, `19` gates per gate via the 5-cycle
     commutator witness in `A₅`) and into `MonoidCircuit M` for **every** finite non-solvable
     monoid `M` (`bmpt97_nonSolvable_cvp_reduces_eval` via simple non-abelian quotient extraction).
2. **Complete `BMPT '97` Complexity Classification (`Section 2`, `P`, `DET`, `MOD_pL`, `co-MOD_qL`,
   `NL`, `L`, & `AC⁰`):**
   - `DET`: unitriangular linear-system elimination `(1 - L).det = 1`,
     `val = (1 - L).adjugate *ᵥ b` over any `[CommRing R]`, exact linear-algebra compilation of
     `MonoidCircuit (Multiplicative (ZMod m))`, and derived-series finite abelian quotient factors.
   - `MOD_pL` & `co-MOD_qL`: arithmetic DAG circuits `ModDAGCircuit m`, linear `UT3 (ZMod m)`
     compilation (`ut3_monoidCircuit_to_modDAG`), `GapLClass` prime Fermat closure
     `MOD_pL = co-MOD_pL` via `PNP.BDHM92ModpLAndABO99CeqLRank`, and composite `ZMod 6` breakdown.
   - `NL`: exact bidirectional correspondence between `MonoidCircuit U1Elem` evaluation and directed
     reachability `InputGraph` (`bmpt97_u1_eval_in_nl`), plus linear `NLGraph → MonoidCircuit U1Elem`
     compilation (`bmpt97_nlGraph_to_u1_circuit`, lifting to `U₂` via `u1_divides_u2`).
   - `L`: deterministic pointer-chasing `LGraph` evaluation for `RZ2` and rectangular bands
     `RectBand A B` (`rz2CircuitToLGraph_eval`).
   - `AC⁰`: bounded-nilpotency semigroup collapse (`IsNilpotentSemigroup k S z`) forcing any gate
     with `≥ k` unfolded leaves identically to `z` (`bmpt97_nilpotent_semigroup_eval_collapse`).
3. **Coprime `CC[m]` Bounds, Davenport `D(ZMod m) = m`, & `MOD_2 ∘ MOD_6` `AND_6` (`Section 3`,
   Chattopadhyay–Goyal–Pudlák–Thérien, *FOCS 2006*, `doi:10.1109/FOCS.2006.46`):**
   - Enforces the sharp coprimality guard `Nat.Coprime m q ∧ 2 ≤ m ∧ 2 ≤ q` across prime-power
     `MOD_{p^k} ∘ AND` exponential bounds (`cgpt06_coprime_primePow_exp_lb`) and
     `CGPTCoprimeWirePrinciple`, paired with `1`-gate non-coprime `MOD_6 → MOD_2, MOD_3`
     counterexamples (`noncoprime_mod6_computes_mod2`, `noncoprime_mod6_computes_mod3`).
   - Proves the exact Davenport constant `D(ZMod m) = m` (`davenport_zmod_zero_sum`,
     `davenport_zmod_sharp`) and verifies a `29`-gate `{0,1}`-weight `MOD_2 ∘ MOD_6` witness for
     `AND_6`, constructively crediting `PNP.BBR94Mod6DegreeUpperBound` and
     `https://github.com/cslib-community/cslib-frontier` (`Mod6/Davenport.lean`).
4. **Ehrenfeucht–Fraïssé `AC⁰` Wire Bounds (`Section 4`, Koucký–Lautemann–Poloczek–Thérien,
   *CCC 2006*, `doi:10.1109/CCC.2006.12`) & Open `CC⁰[6]` Frontier:**
   - Formalizes `r`-round `FO[<]` Ehrenfeucht–Fraïssé games (`EFWordEquiv`), proves formula
     invariance (`efWordEquiv_formula_invariant`), proves the finite linear-order EF theorem
     (`efAllOnesInv_to_efWordEquiv`, yielding unconditional `ef_parity_indistinguishable`), bridges
     to `PNP.KPT05WireLinearAC0LowerBoundCore` (`KLPTWireEFPrinciple`), and records the open
     composite `CC⁰[6] ≠ NP` / `ACC⁰[6] ≠ NP` frontier explicitly.

All definitions and proofs use only Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace PNP.MonoidCircuitEvalDichotomyCore

open scoped BigOperators
open Matrix
open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.BT88MonoidProgramCore (MonoidDiv DividesMonoid MonoidSubgroup)
open PNP.BT88AperiodicMonoidAC0Equiv (U1Elem U2Elem u1_divides_u2 monoidDiv_subgroup)
open PNP.BT88SolvableMonoidACC0Equiv (SolvableMonoid A5 a5C0 a5G1 a5G2 a5C1 a5C2
  a5_commutator_witness)
open PNP.CC0GroupProgramVarietiesCore (InCC0 UT3 acc0GateIsCC0 andWord)
open PNP.SemigroupProgramVarietiesTheorem (RZ2)
open PNP.BDHM92ModpLAndABO99CeqLRank (GapLClass InModpL modpL_compl modpL_inter
  zmod6_zero_divisor_witness)
open PNP.Cook85DETEquivalenceWeb (NLGraph ReachIn reachInBool_eq_true_iff)
open PNP.Cook85DETInNC2AndTaxonomy (LGraph)
open PNP.BCDRT89SemiUnboundedCircuitCore (SACBase evalBase InputGraph listToInput)
open PNP.KPT05WireLinearAC0LowerBoundCore (InWLAC0AtDepth InWLAC0 KPTWireEliminationPrinciple
  u2Word d1_2_word d1_3_word kB2Word)
open PNP.BS94ModCircuitLowerBoundTheorem (ModAndCircuit modQFin bs94_mod_pk_and_mod_q_exp_size_lb)
open PNP.CompositeModulusPolynomialCore (hammingWeightBool andFin)

/-! ## Section 1: Monoid DAG Circuits `Eval(M)`, Division Lifting, & Non-Solvable `P`-Completeness -/

/-- Elementary gate operation in a monoid DAG circuit over `M`. -/
inductive MonoidGateOp (M : Type*) : Type _ where
  -- Constant monoid element `m : M`.
  | const (m : M)
  -- Input bit selector emitting `onFalse` when `x[i] = false` and `onTrue` when `true`.
  | input (i : Nat) (onFalse onTrue : M)
  -- Associative monoid multiplication of two earlier gate outputs `u * v`.
  | mul (u v : Nat)
  deriving DecidableEq, Repr

/-- Wire validity predicate for `MonoidGateOp` at gate index `prev` in a `varCount`-input DAG. -/
def MonoidGateOp.valid {M : Type*} (varCount prev : Nat) : MonoidGateOp M → Bool
  | .const _ => true
  | .input i _ _ => decide (i < varCount)
  | .mul u v => decide (u < prev) && decide (v < prev)

/-- Concrete topological DAG circuit computing an associative product in monoid `M`. -/
structure MonoidCircuit (M : Type*) where
  -- Number of Boolean input bits.
  varCount : Nat
  -- Topologically ordered gate list.
  gates : List (MonoidGateOp M)
  -- Index of the designated output gate.
  output : Nat
  -- Accepting subset `F ⊆ M`.
  accept : M → Bool

/-- Well-formedness of a `MonoidCircuit M`. -/
def MonoidCircuit.WellFormed {M : Type*} (C : MonoidCircuit M) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Evaluate one `MonoidGateOp` using prior gate values `acc`. -/
def monoidEvalGate {M : Type*} [Mul M] [One M] (x : Word) (acc : List M) :
    MonoidGateOp M → M
  | .const m => m
  | .input i onF onT => if lookup x i then onT else onF
  | .mul u v => acc[u]?.getD 1 * acc[v]?.getD 1

/-- Sequentially evaluate a topological `List (MonoidGateOp M)`. -/
def monoidEvalGates {M : Type*} [Mul M] [One M] (x : Word) :
    List (MonoidGateOp M) → List M → List M
  | [], acc => acc
  | g :: gs, acc => monoidEvalGates x gs (acc ++ [monoidEvalGate x acc g])

/-- Monoid element evaluated at gate `C.output` on input `x`. -/
def MonoidCircuit.evalVal {M : Type*} [Mul M] [One M] (C : MonoidCircuit M) (x : Word) : M :=
  (monoidEvalGates x C.gates []).getD C.output 1

/-- Boolean output of a `MonoidCircuit M` on input `x`. -/
def MonoidCircuit.eval {M : Type*} [Mul M] [One M] (C : MonoidCircuit M) (x : Word) : Bool :=
  C.accept (C.evalVal x)

/-- Depth of one `MonoidGateOp` given preceding gate depths. -/
def monoidGateDepth {M : Type*} (ds : List Nat) : MonoidGateOp M → Nat
  | .const _ => 0
  | .input _ _ _ => 0
  | .mul u v => max (ds.getD u 0) (ds.getD v 0) + 1

/-- Depth list of a `List (MonoidGateOp M)`. -/
def monoidDepths {M : Type*} : List (MonoidGateOp M) → List Nat → List Nat
  | [], ds => ds
  | g :: gs, ds => monoidDepths gs (ds ++ [monoidGateDepth ds g])

/-- Total DAG depth of a `MonoidCircuit M`. -/
def MonoidCircuit.depth {M : Type*} (C : MonoidCircuit M) : Nat :=
  (monoidDepths C.gates []).foldl max 0

/-- Exact gate-count step invariant of `monoidEvalGates`. -/
theorem monoidEvalGates_len {M : Type*} [Mul M] [One M] (x : Word) :
    ∀ (gs : List (MonoidGateOp M)) (acc : List M),
      (monoidEvalGates x gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | _ :: gs, acc => by rw [monoidEvalGates, monoidEvalGates_len x gs]; simp; omega

private theorem monoidEvalGates_prefix {M : Type*} [Mul M] [One M] (x : Word) :
    ∀ (gs : List (MonoidGateOp M)) (acc : List M) {i : Nat},
      i < acc.length → getElem? (monoidEvalGates x gs acc) i = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      rw [monoidEvalGates]
      have hlt : i < (acc ++ [monoidEvalGate x acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [monoidEvalGates_prefix x gs _ hlt, List.getElem?_append_left hi]

private theorem monoidEvalGates_append {M : Type*} [Mul M] [One M] (x : Word) :
    ∀ (gs₁ gs₂ : List (MonoidGateOp M)) (acc : List M),
      monoidEvalGates x (gs₁ ++ gs₂) acc = monoidEvalGates x gs₂ (monoidEvalGates x gs₁ acc)
  | [], _, _ => rfl
  | _ :: _, _, _ => by simp only [List.cons_append, monoidEvalGates, monoidEvalGates_append]

private theorem list_take_succ {α : Type*} (l : List α) {i : Nat} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem monoidEvalGates_eq_append_of_step {M : Type*} [Mul M] [One M] (x : Word) :
    ∀ (acc : List M) (gs : List (MonoidGateOp M)) (vals : List M),
      (hlen : gs.length = vals.length) →
      (∀ (j : Nat) (hj : j < gs.length),
        vals[j]'(hlen ▸ hj) = monoidEvalGate x (acc ++ vals.take j) (gs[j]'hj)) →
      monoidEvalGates x gs acc = acc ++ vals
  | acc, [], [], _, _ => by simp [monoidEvalGates]
  | acc, [], _ :: _, h, _ => by simp at h
  | acc, _ :: _, [], h, _ => by simp at h
  | acc, g :: gs, v :: vals, hlen, hstep => by
      have h0 := hstep 0 (Nat.zero_lt_succ _)
      simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
      rw [monoidEvalGates, ← h0]
      have hrec := monoidEvalGates_eq_append_of_step x (acc ++ [v]) gs vals
        (by simpa using hlen) (fun j hj => by
          have hj' := hstep (j + 1) (Nat.succ_lt_succ hj)
          rw [List.take_succ_cons, show v :: vals.take j = [v] ++ vals.take j from rfl,
            ← List.append_assoc] at hj'
          exact hj')
      simpa [List.append_assoc] using hrec

private theorem monoidEvalGates_at_valid_idx {M : Type*} [Mul M] [One M] (x : Word)
    (gs : List (MonoidGateOp M)) {i : Nat} (hi : i < gs.length) :
    getElem? (monoidEvalGates x gs []) i =
      some (monoidEvalGate x (monoidEvalGates x (gs.take i) []) gs[i]) := by
  have hsplit : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i gs, List.drop_eq_getElem_cons hi]
  have htake : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hlen_acc : (monoidEvalGates x (gs.take i) []).length = i := by
    rw [monoidEvalGates_len, List.length_nil, Nat.zero_add, htake]
  conv_lhs => rw [hsplit, monoidEvalGates_append, monoidEvalGates]
  have hlt : i < (monoidEvalGates x (gs.take i) [] ++
      [monoidEvalGate x (monoidEvalGates x (gs.take i) []) gs[i]]).length := by
    rw [List.length_append, List.length_singleton, hlen_acc]; omega
  rw [monoidEvalGates_prefix x (gs.drop (i + 1)) _ hlt,
    List.getElem?_append_right (by omega), hlen_acc, Nat.sub_self, List.getElem?_cons_zero]

private theorem monoidEvalGate_mono_prefix {M : Type*} [Mul M] [One M] (x : Word)
    (vc : Nat) (gs : List (MonoidGateOp M))
    (hi : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    {k : Nat} (hk : k < gs.length) :
    monoidEvalGate x (monoidEvalGates x (gs.take k) []) gs[k] =
      monoidEvalGate x (monoidEvalGates x gs []) gs[k] := by
  have hsplit : gs = gs.take k ++ gs[k] :: gs.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k gs, List.drop_eq_getElem_cons hk]
  have htake : (gs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hlen_acc : (monoidEvalGates x (gs.take k) []).length = k := by
    rw [monoidEvalGates_len, List.length_nil, Nat.zero_add, htake]
  have hpres : ∀ u < k, getElem? (monoidEvalGates x gs []) u =
      getElem? (monoidEvalGates x (gs.take k) []) u := by
    intro u hu
    conv_lhs => rw [hsplit, monoidEvalGates_append]
    exact monoidEvalGates_prefix x (gs[k] :: gs.drop (k + 1)) _ (by omega)
  have hv := hi ⟨k, hk⟩
  cases hg : gs[k] with
  | const m => rfl
  | input j onF onT => rfl
  | mul u v =>
      simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [monoidEvalGate]
      rw [hpres u hv.1, hpres v hv.2]

private theorem monoidCircuit_gate_eq {M : Type*} [Mul M] [One M] (C : MonoidCircuit M)
    (hC : C.WellFormed) (x : Word) {i : Nat} (hi : i < C.gates.length) :
    getElem? (monoidEvalGates x C.gates []) i =
      some (monoidEvalGate x (monoidEvalGates x C.gates []) C.gates[i]) := by
  rw [monoidEvalGates_at_valid_idx x C.gates hi,
    monoidEvalGate_mono_prefix x C.varCount C.gates hC.2 hi]

/-- Lift a `MonoidGateOp N` through a monoid division `d : MonoidDiv N M` via a surjective
right-inverse section. -/
noncomputable def liftMonoidGateOp {N M : Type*} [Monoid N] [Monoid M]
    (d : MonoidDiv N M) : MonoidGateOp N → MonoidGateOp M
  | .const a => .const (Function.surjInv d.surj a).1
  | .input i a b => .input i (Function.surjInv d.surj a).1 (Function.surjInv d.surj b).1
  | .mul u v => .mul u v

/-- Lift an entire `MonoidCircuit N` through `d : MonoidDiv N M`, preserving gate count and depth. -/
noncomputable def liftMonoidCircuit {N M : Type*} [Monoid N] [Monoid M]
    (d : MonoidDiv N M) (C : MonoidCircuit N) : MonoidCircuit M where
  varCount := C.varCount
  gates := C.gates.map (liftMonoidGateOp d)
  output := C.output
  accept := open Classical in fun m => if hm : m ∈ d.sub then C.accept (d.hom ⟨m, hm⟩) else false

/-- **Monoid Circuit Division Lifting (`BMPT '97`):** if `N` divides `M`, every well-formed
`MonoidCircuit N` lifts to a well-formed `MonoidCircuit M` of identical size and depth computing the
identical Boolean function on all inputs `x`. -/
theorem monoidCircuit_lift_of_divides {N M : Type*} [Monoid N] [Monoid M]
    (hdiv : DividesMonoid N M) (C : MonoidCircuit N) (hC : C.WellFormed) :
    ∃ CM : MonoidCircuit M,
      CM.WellFormed ∧ CM.varCount = C.varCount ∧ CM.gates.length = C.gates.length ∧
      CM.depth = C.depth ∧ ∀ x : Word, CM.eval x = C.eval x := by
  classical
  obtain ⟨d⟩ := hdiv
  refine ⟨liftMonoidCircuit d C, ?_, rfl, by simp [liftMonoidCircuit], ?_, fun x => ?_⟩
  · refine ⟨by simp [liftMonoidCircuit, hC.1], fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < C.gates.length := by simpa [liftMonoidCircuit] using hi
    have hvalid : ∀ g : MonoidGateOp N, (liftMonoidGateOp d g).valid C.varCount i = g.valid C.varCount i :=
      fun g => by cases g <;> rfl
    simpa [liftMonoidCircuit, hvalid] using hC.2 ⟨i, hi'⟩
  · have hdep : ∀ (gs : List (MonoidGateOp N)) (ds : List Nat),
        monoidDepths (gs.map (liftMonoidGateOp d)) ds = monoidDepths gs ds := fun gs => by
      induction gs with | nil => intro ds; rfl | cons g _ ih =>
        intro ds; simp only [List.map_cons, monoidDepths]
        rw [show monoidGateDepth ds (liftMonoidGateOp d g) = monoidGateDepth ds g by cases g <;> rfl, ih]
    simp [MonoidCircuit.depth, liftMonoidCircuit, hdep]
  · have hinv : ∀ (gs : List (MonoidGateOp N)) (accN : List N) (accM : List M)
        (hlen : accM.length = accN.length),
        (∀ i : Nat, (hi : i < accM.length) →
          ∃ hmem : accM[i] ∈ d.sub, d.hom ⟨accM[i], hmem⟩ = accN[i]'(hlen ▸ hi)) →
        ∀ i : Nat, (hi : i < accM.length + gs.length) →
          ∃ hmem : getElem (monoidEvalGates x (gs.map (liftMonoidGateOp d)) accM) i (by
              rw [monoidEvalGates_len, List.length_map]; exact hi) ∈ d.sub,
            d.hom ⟨_, hmem⟩ = getElem (monoidEvalGates x gs accN) i (by
              rw [monoidEvalGates_len, ← hlen]; exact hi) := by
      intro gs; induction gs with
      | nil =>
          intro accN accM hlen hmem i hi
          simp only [monoidEvalGates] at *; exact hmem i (by simpa using hi)
      | cons g gs ih =>
          intro accN accM hlen hmem
          simp only [List.map_cons, monoidEvalGates]
          have hstep_mem : monoidEvalGate x accM (liftMonoidGateOp d g) ∈ d.sub ∧
              ∀ hmem' : monoidEvalGate x accM (liftMonoidGateOp d g) ∈ d.sub,
                d.hom ⟨_, hmem'⟩ = monoidEvalGate x accN g := by
            cases g with
            | const a =>
                exact ⟨(Function.surjInv d.surj a).2, fun _ => Function.surjInv_eq d.surj a⟩
            | input j a b =>
                dsimp only [liftMonoidGateOp, monoidEvalGate]
                cases lookup x j
                · exact ⟨(Function.surjInv d.surj a).2, fun _ => Function.surjInv_eq d.surj a⟩
                · exact ⟨(Function.surjInv d.surj b).2, fun _ => Function.surjInv_eq d.surj b⟩
            | mul u v =>
                dsimp only [liftMonoidGateOp, monoidEvalGate]
                have hget : ∀ k : Nat, (accM[k]?.getD 1 ∈ d.sub) ∧
                    ∀ hkm : accM[k]?.getD 1 ∈ d.sub, d.hom ⟨_, hkm⟩ = accN[k]?.getD 1 := fun k => by
                  by_cases hk : k < accM.length
                  · obtain ⟨hm, heq⟩ := hmem k hk
                    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)]
                    exact ⟨hm, fun _ => heq⟩
                  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                    exact ⟨d.sub.one_mem, fun _ => d.hom.map_one⟩
                obtain ⟨hu_m, hu_eq⟩ := hget u
                obtain ⟨hv_m, hv_eq⟩ := hget v
                refine ⟨d.sub.mul_mem hu_m hv_m, fun _ => ?_⟩
                change d.hom (⟨_, hu_m⟩ * ⟨_, hv_m⟩) = _
                rw [d.hom.map_mul, hu_eq hu_m, hv_eq hv_m]
          have hnext_len : (accM ++ [monoidEvalGate x accM (liftMonoidGateOp d g)]).length =
              (accN ++ [monoidEvalGate x accN g]).length := by
            simp only [List.length_append, List.length_singleton, hlen]
          have hnext_mem : ∀ i (hi : i < (accM ++ [monoidEvalGate x accM (liftMonoidGateOp d g)]).length),
              ∃ hmem' : getElem (accM ++ [monoidEvalGate x accM (liftMonoidGateOp d g)]) i hi ∈ d.sub,
                d.hom ⟨_, hmem'⟩ = getElem (accN ++ [monoidEvalGate x accN g]) i (hnext_len ▸ hi) := fun i hi => by
            rw [List.length_append, List.length_singleton] at hi
            by_cases hil : i < accM.length
            · obtain ⟨hm, heq⟩ := hmem i hil
              simp only [List.getElem_append_left hil, List.getElem_append_left (by omega : i < accN.length)]
              exact ⟨hm, heq⟩
            · have hieq : i = accM.length := by omega
              subst hieq
              have hmem_at : getElem (accM ++ [monoidEvalGate x accM (liftMonoidGateOp d g)])
                  accM.length (by simp) ∈ d.sub := by simpa using hstep_mem.1
              refine ⟨hmem_at, ?_⟩
              have h2 : getElem (accN ++ [monoidEvalGate x accN g]) accM.length
                  (by simp [hlen]) = monoidEvalGate x accN g := by simp [hlen]
              have hsub : (⟨getElem (accM ++ [monoidEvalGate x accM (liftMonoidGateOp d g)])
                  accM.length (by simp), hmem_at⟩ : d.sub) = ⟨_, hstep_mem.1⟩ := by apply Subtype.ext; simp
              rw [h2, hsub]; exact hstep_mem.2 hstep_mem.1
          intro i hi
          exact ih _ _ hnext_len hnext_mem i (by
            simp only [List.length_cons] at hi; simp only [List.length_append, List.length_singleton]; omega)
    obtain ⟨hm_out, heq_out⟩ := hinv C.gates [] [] rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))
      C.output (by simpa using hC.1)
    have hlM : C.output < (monoidEvalGates x (C.gates.map (liftMonoidGateOp d)) []).length := by
      rw [monoidEvalGates_len, List.length_nil, Nat.zero_add, List.length_map]; exact hC.1
    have hlN : C.output < (monoidEvalGates x C.gates []).length := by
      rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]; exact hC.1
    have hvalM : (monoidEvalGates x (C.gates.map (liftMonoidGateOp d)) []).getD C.output 1 =
        getElem (monoidEvalGates x (C.gates.map (liftMonoidGateOp d)) []) C.output hlM := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlM]; rfl
    have hvalN : (monoidEvalGates x C.gates []).getD C.output 1 =
        getElem (monoidEvalGates x C.gates []) C.output hlN := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlN]; rfl
    have hm_ev : (monoidEvalGates x (C.gates.map (liftMonoidGateOp d)) []).getD C.output 1 ∈ d.sub :=
      hvalM ▸ hm_out
    change (if hm : (monoidEvalGates x (C.gates.map (liftMonoidGateOp d)) []).getD C.output 1 ∈ d.sub then
        C.accept (d.hom ⟨_, hm⟩) else false) =
      C.accept ((monoidEvalGates x C.gates []).getD C.output 1)
    rw [dite_eq_left_of_eq_true (eq_true hm_ev),
      show (⟨_, hm_ev⟩ : d.sub) = ⟨_, hm_out⟩ from Subtype.ext hvalM, heq_out, ← hvalN]

/-- Elementary Boolean DAG gate (`const`, `input`, `nand`). -/
inductive BoolDAGGateOp : Type where
  -- Constant Boolean value.
  | const (b : Bool)
  -- Input bit `x[i]`.
  | input (i : Nat)
  -- Binary NAND gate `!(u && v)`.
  | nand (u v : Nat)
  deriving DecidableEq, Repr

/-- Wire validity predicate for `BoolDAGGateOp`. -/
def BoolDAGGateOp.valid (varCount prev : Nat) : BoolDAGGateOp → Bool
  | .const _ => true
  | .input i => decide (i < varCount)
  | .nand u v => decide (u < prev) && decide (v < prev)

/-- Topological Boolean DAG circuit (`CVP` instance). -/
structure BoolDAGCircuit where
  -- Number of input bits.
  varCount : Nat
  -- Topological list of Boolean NAND gates.
  gates : List BoolDAGGateOp
  -- Designated output gate index.
  output : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a `BoolDAGCircuit`. -/
def BoolDAGCircuit.WellFormed (C : BoolDAGCircuit) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Evaluate one `BoolDAGGateOp` given preceding Boolean wire values. -/
def boolDAGEvalGate (x : Word) (acc : List Bool) : BoolDAGGateOp → Bool
  | .const b => b
  | .input i => lookup x i
  | .nand u v => !(acc[u]?.getD false && acc[v]?.getD false)

/-- Evaluate a topological list of `BoolDAGGateOp`s. -/
def boolDAGEvalGates (x : Word) : List BoolDAGGateOp → List Bool → List Bool
  | [], acc => acc
  | g :: gs, acc => boolDAGEvalGates x gs (acc ++ [boolDAGEvalGate x acc g])

/-- Evaluate a `BoolDAGCircuit` on input word `x`. -/
def BoolDAGCircuit.eval (C : BoolDAGCircuit) (x : Word) : Bool :=
  (boolDAGEvalGates x C.gates []).getD C.output false

private theorem boolDAGEvalGates_len (x : Word) :
    ∀ gs acc : List _, (boolDAGEvalGates x gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | _ :: gs, acc => by rw [boolDAGEvalGates, boolDAGEvalGates_len x gs]; simp; omega

private theorem boolDAGEvalGates_append (x : Word) :
    ∀ (gs₁ gs₂ : List BoolDAGGateOp) (acc : List Bool),
      boolDAGEvalGates x (gs₁ ++ gs₂) acc = boolDAGEvalGates x gs₂ (boolDAGEvalGates x gs₁ acc)
  | [], _, _ => rfl
  | _ :: _, _, _ => by simp only [List.cons_append, boolDAGEvalGates, boolDAGEvalGates_append]

private theorem a5C0_pow5 : a5C0 ^ 5 = 1 := Subtype.ext (Equiv.Perm.ext fun i => by fin_cases i <;> rfl)
private theorem a5C1_pow5 : a5C1 ^ 5 = 1 := Subtype.ext (Equiv.Perm.ext fun i => by fin_cases i <;> rfl)
private theorem a5C2_pow5 : a5C2 ^ 5 = 1 := Subtype.ext (Equiv.Perm.ext fun i => by fin_cases i <;> rfl)

private theorem mul5_mid_eq_pow {G : Type*} [Group G] (g : G) : g * (g * g * (g * g)) = g ^ 5 := by
  simp only [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 by rfl, pow_add, pow_one, mul_assoc]

private theorem mul5_lhs_eq_pow {G : Type*} [Group G] (g : G) : ((g * g) * (g * g)) * g = g ^ 5 := by
  simp only [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 by rfl, pow_add, pow_one, mul_assoc]

private theorem a5_nand_formula (a b : Bool) :
    let u : A5 := if a then a5C0 else 1
    let v : A5 := if b then a5C0 else 1
    let uc1 : A5 := (a5G1 * u) * a5G1⁻¹
    let vc2 : A5 := (a5G2 * v) * a5G2⁻¹
    let andVal : A5 := ((uc1 * vc2) * ((uc1 * uc1) * (uc1 * uc1))) * ((vc2 * vc2) * (vc2 * vc2))
    ((andVal * andVal) * (andVal * andVal)) * a5C0 = if !(a && b) then a5C0 else 1 := by
  intro u v uc1 vc2 andVal
  cases a <;> cases b
  · have h1 : uc1 = 1 := by simp [uc1, u]
    have h2 : vc2 = 1 := by simp [vc2, v]
    have ha : andVal = 1 := by dsimp only [andVal]; rw [h1, h2]; simp
    simp [ha]
  · have h1 : uc1 = 1 := by simp [uc1, u]
    have h2 : vc2 = a5C2 := rfl
    have ha : andVal = 1 := by
      dsimp only [andVal]; simp only [h1, h2, one_mul, mul_one]; rw [mul5_mid_eq_pow, a5C2_pow5]
    simp [ha]
  · have h1 : uc1 = a5C1 := rfl
    have h2 : vc2 = 1 := by simp [vc2, v]
    have ha : andVal = 1 := by
      dsimp only [andVal]; simp only [h1, h2, mul_one]; rw [mul5_mid_eq_pow, a5C1_pow5]
    simp [ha]
  · have h1 : uc1 = a5C1 := rfl
    have h2 : vc2 = a5C2 := rfl
    have hc1_4 : (a5C1 * a5C1) * (a5C1 * a5C1) = a5C1⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul5_lhs_eq_pow, a5C1_pow5])
    have hc2_4 : (a5C2 * a5C2) * (a5C2 * a5C2) = a5C2⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul5_lhs_eq_pow, a5C2_pow5])
    have ha : andVal = a5C0 := by
      dsimp only [andVal]; rw [h1, h2, hc1_4, hc2_4]; exact a5_commutator_witness.2.2
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha]
    rw [mul5_lhs_eq_pow, a5C0_pow5]

/-- Constant-`19` gate block compiling one `BoolDAGGateOp` into `MonoidGateOp A5`.
Wire `k` corresponds to gate `19 * k + 18` holding `a5C0` (`true`) or `1` (`false`). -/
def boolDAGGateToA5Block (base : Nat) : BoolDAGGateOp → List (MonoidGateOp A5)
  | .const b => List.replicate 18 (.const 1) ++ [.const (if b then a5C0 else 1)]
  | .input i => List.replicate 18 (.const 1) ++ [.input i 1 a5C0]
  | .nand u v =>
      let iu := 19 * u + 18
      let iv := 19 * v + 18
      [ .const a5G1, .const a5G1⁻¹,
        .const a5G2, .const a5G2⁻¹,
        .mul base iu, .mul (base + 4) (base + 1),
        .mul (base + 2) iv, .mul (base + 6) (base + 3),
        .mul (base + 5) (base + 5), .mul (base + 8) (base + 8),
        .mul (base + 7) (base + 7), .mul (base + 10) (base + 10),
        .mul (base + 5) (base + 7),
        .mul (base + 12) (base + 9),
        .mul (base + 13) (base + 11),
        .mul (base + 14) (base + 14),
        .mul (base + 15) (base + 15),
        .const a5C0,
        .mul (base + 16) (base + 17) ]

private theorem boolDAGGateToA5Block_len (base : Nat) (g : BoolDAGGateOp) :
    (boolDAGGateToA5Block base g).length = 19 := by cases g <;> simp [boolDAGGateToA5Block]

/-- Linear-size `CVP → Eval(A₅)` DAG compiler (`19` gates per `BoolDAGGateOp`). -/
def boolDAGToMonoidCircuitA5 (C : BoolDAGCircuit) : MonoidCircuit A5 where
  varCount := C.varCount
  gates := (List.range C.gates.length).flatMap fun k =>
    boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))
  output := 19 * C.output + 18
  accept := fun g => decide (g = a5C0)

private theorem range_flatMap_len {α : Type*} (f : Nat → List α) (K : Nat)
    (hf : ∀ k, (f k).length = K) : ∀ n : Nat, ((List.range n).flatMap f).length = n * K
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append, range_flatMap_len f K hf n,
        List.flatMap_singleton, hf n, Nat.succ_mul]

private theorem getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Nat)
    (hi : i < l₁.length) : getElem l₁ i hi = getElem l₂ i (h ▸ hi) := by cases h; rfl

private theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} {i₁ i₂ : Nat}
    (hl : l₁ = l₂) (hi : i₁ = i₂) (h1 : i₁ < l₁.length) (h2 : i₂ < l₂.length) :
    getElem l₁ i₁ h1 = getElem l₂ i₂ h2 := by cases hl; cases hi; rfl

private theorem range_flatMap_getElem {α : Type*} (f : Nat → List α) (K : Nat)
    (hf : ∀ k, (f k).length = K) (hK : 0 < K) :
    ∀ (n idx : Nat) (hi : idx < ((List.range n).flatMap f).length),
      getElem ((List.range n).flatMap f) idx hi =
        getElem (f (idx / K)) (idx % K) (by rw [hf]; exact Nat.mod_lt idx hK) := by
  intro n; induction n with
  | zero => intro idx hi; simp at hi
  | succ n ih =>
      intro idx hi
      have hl_pref : ((List.range n).flatMap f).length = n * K := range_flatMap_len f K hf n
      have hrew : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [getElem_congr_list hrew idx hi]
      by_cases hlt : idx < ((List.range n).flatMap f).length
      · rw [List.getElem_append_left hlt]; exact ih idx hlt
      · have hge : n * K ≤ idx := hl_pref ▸ Nat.le_of_not_lt hlt
        have hlen_tot : ((List.range n).flatMap f ++ f n).length = n * K + K := by
          rw [List.length_append, hl_pref, hf n]
        rw [hrew, hlen_tot] at hi
        have hsub_lt : idx - n * K < K := by omega
        have hsplit : idx = (idx - n * K) + K * n := by rw [Nat.mul_comm K n]; omega
        have hdiv : idx / K = n := by
          rw [hsplit, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hsub_lt, Nat.zero_add]
        have hmod : idx % K = idx - n * K := by
          rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt, Nat.mul_comm K n,
            Nat.add_sub_cancel]
        rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
        exact getElem_eq_of_eq (by rw [hdiv]) (by rw [hl_pref, hmod]) _ _

private theorem boolDAGGateToA5Block_valid (vc k : Nat) (g : BoolDAGGateOp)
    (hg : g.valid vc k = true) :
    ∀ j : Nat, (hj : j < 19) →
      (getElem (boolDAGGateToA5Block (19 * k) g) j (by
        rw [boolDAGGateToA5Block_len]; exact hj)).valid vc (19 * k + j) = true := by
  have hleft : ∀ (op : MonoidGateOp A5) (j : Nat) (hj : j < 18),
      (getElem (List.replicate 18 (.const 1) ++ [op]) j
        (by simp only [List.length_append, List.length_replicate, List.length_singleton]
            exact Nat.lt_succ_of_lt hj)).valid vc (19 * k + j) = true := by
    intro op j hj
    rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]; rfl
  cases g with
  | const b =>
      intro j hj
      by_cases h18 : j < 18
      · rw [getElem_congr_list (show boolDAGGateToA5Block (19 * k) (.const b) =
            List.replicate 18 (.const 1) ++ [.const (if b then a5C0 else 1)] from rfl)]
        exact hleft _ j h18
      · have hj18 : j = 18 := by omega
        subst hj18; simp [boolDAGGateToA5Block, MonoidGateOp.valid]
  | input i =>
      intro j hj
      dsimp only [BoolDAGGateOp.valid] at hg
      by_cases h18 : j < 18
      · rw [getElem_congr_list (show boolDAGGateToA5Block (19 * k) (.input i) =
            List.replicate 18 (.const 1) ++ [.input i 1 a5C0] from rfl)]
        exact hleft _ j h18
      · have hj18 : j = 18 := by omega
        subst hj18; simpa [boolDAGGateToA5Block, MonoidGateOp.valid] using hg
  | nand u v =>
      simp only [BoolDAGGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
      rcases hg with ⟨hu, hv⟩
      have hfin : ∀ jj : Fin 19,
          (getElem (boolDAGGateToA5Block (19 * k) (.nand u v)) jj.val (by
            rw [boolDAGGateToA5Block_len]; exact jj.isLt)).valid vc (19 * k + jj.val) = true := by
        intro jj; fin_cases jj <;> simp [boolDAGGateToA5Block, MonoidGateOp.valid] <;> omega
      intro j hj; exact hfin ⟨j, hj⟩

private noncomputable def a5NandTrace (eU eV : A5) : List A5 :=
  let a1 := a5G1 * eU
  let uc1 := a1 * a5G1⁻¹
  let a2 := a5G2 * eV
  let vc2 := a2 * a5G2⁻¹
  let uc12 := uc1 * uc1
  let uc14 := uc12 * uc12
  let vc22 := vc2 * vc2
  let vc24 := vc22 * vc22
  let p1 := uc1 * vc2
  let p2 := p1 * uc14
  let andV := p2 * vc24
  let and2 := andV * andV
  let and4 := and2 * and2
  [ a5G1, a5G1⁻¹, a5G2, a5G2⁻¹,
    a1, uc1, a2, vc2, uc12, uc14, vc22, vc24,
    p1, p2, andV, and2, and4, a5C0, and4 * a5C0 ]

private theorem a5NandTrace_len (eU eV : A5) : (a5NandTrace eU eV).length = 19 := by
  simp [a5NandTrace]

private theorem boolDAGGateToA5Block_eval (x : Word) (k : Nat) (g : BoolDAGGateOp)
    (vc : Nat) (hg : g.valid vc k = true)
    (accB : List Bool) (accM : List A5) (_hblen : accB.length = k) (hmlen : accM.length = 19 * k)
    (hagree : ∀ t : Nat, t < k → accM[19 * t + 18]? = some (if accB[t]?.getD false then a5C0 else 1)) :
    getElem? (monoidEvalGates x (boolDAGGateToA5Block (19 * k) g) accM) (19 * k + 18) =
      some (if boolDAGEvalGate x accB g then a5C0 else 1) := by
  have hpref18 : ∀ op : MonoidGateOp A5,
      getElem? (monoidEvalGates x (List.replicate 18 (.const 1) ++ [op]) accM) (19 * k + 18) =
        some (monoidEvalGate x (monoidEvalGates x (List.replicate 18 (.const 1)) accM) op) := fun op => by
    have hpre_len : (monoidEvalGates x (List.replicate 18 (.const 1)) accM).length = 19 * k + 18 := by
      rw [monoidEvalGates_len, hmlen, List.length_replicate]
    rw [monoidEvalGates_append, monoidEvalGates, monoidEvalGates,
      List.getElem?_append_right (by omega), hpre_len, Nat.sub_self, List.getElem?_cons_zero]
  cases g with
  | const b => exact hpref18 (.const (if b then a5C0 else 1))
  | input i => exact hpref18 (.input i 1 a5C0)
  | nand u v =>
      simp only [BoolDAGGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hu, hv⟩ := hg
      have hiu_lt : 19 * u + 18 < accM.length := by omega
      have hiv_lt : 19 * v + 18 < accM.length := by omega
      let bU := accB[u]?.getD false
      let bV := accB[v]?.getD false
      let eU : A5 := if bU then a5C0 else 1
      let eV : A5 := if bV then a5C0 else 1
      have hau : accM[19 * u + 18]? = some eU := hagree u hu
      have hav : accM[19 * v + 18]? = some eV := hagree v hv
      let tr := a5NandTrace eU eV
      have hpU (j : Nat) : (accM ++ tr.take j).getD (19 * u + 18) 1 = eU := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hiu_lt, hau]; rfl
      have hpV (j : Nat) : (accM ++ tr.take j).getD (19 * v + 18) 1 = eV := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hiv_lt, hav]; rfl
      have hpR (j r : Nat) (hr : r < j) (_ : j < 19) :
          (accM ++ tr.take j).getD (19 * k + r) 1 = tr.getD r 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmlen,
          Nat.add_sub_cancel_left, List.getElem?_take_of_lt hr, ← List.getD_eq_getElem?_getD]
      have hpR0 (j : Nat) (hj0 : 0 < j) (_ : j < 19) :
          (accM ++ tr.take j).getD (19 * k) 1 = tr.getD 0 1 := by
        simpa using hpR j 0 hj0 ‹_›
      have hev_eq : monoidEvalGates x (boolDAGGateToA5Block (19 * k) (.nand u v)) accM = accM ++ tr := by
        refine monoidEvalGates_eq_append_of_step x accM (boolDAGGateToA5Block (19 * k) (.nand u v)) tr rfl
          fun j hj => ?_
        rw [boolDAGGateToA5Block_len] at hj
        interval_cases j <;> (
          simp only [boolDAGGateToA5Block, monoidEvalGate, List.getElem_cons_zero,
            List.getElem_cons_succ, ← List.getD_eq_getElem?_getD]
          try rw [hpU]
          try rw [hpV]
          try rw [hpR0 _ (by decide) (by decide)]
          repeat rw [hpR _ _ (by decide) (by decide)]
          simp only [tr, a5NandTrace, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ, Option.getD_some])
      rw [hev_eq, List.getElem?_append_right (by omega), hmlen, Nat.add_sub_cancel_left]
      exact congrArg some (a5_nand_formula bU bV)

/-- **Linear-Size `CVP ≤ Eval(A₅)` Reduction (`BMPT '97` / Barrington):**
Every well-formed `BoolDAGCircuit` compiles linearly into a well-formed `MonoidCircuit A5` of
size `19 * C.gates.length` computing the identical Boolean function on every word `x`. -/
theorem boolDAGToMonoidCircuitA5_spec (C : BoolDAGCircuit) (hC : C.WellFormed) :
    (boolDAGToMonoidCircuitA5 C).WellFormed ∧
    (boolDAGToMonoidCircuitA5 C).varCount = C.varCount ∧
    (boolDAGToMonoidCircuitA5 C).gates.length = 19 * C.gates.length ∧
    ∀ x : Word, (boolDAGToMonoidCircuitA5 C).eval x = C.eval x := by
  have hlen_flat : (boolDAGToMonoidCircuitA5 C).gates.length = 19 * C.gates.length := by
    dsimp only [boolDAGToMonoidCircuitA5]
    rw [range_flatMap_len _ 19 (fun _ => boolDAGGateToA5Block_len _ _), mul_comm]
  refine ⟨⟨?_, ?_⟩, rfl, hlen_flat, fun x => ?_⟩
  · have h1 : 19 * C.output + 19 ≤ 19 * C.gates.length := by
      have := hC.1; rw [show 19 * C.output + 19 = 19 * (C.output + 1) by ring]; exact Nat.mul_le_mul_left 19 this
    change 19 * C.output + 18 < (boolDAGToMonoidCircuitA5 C).gates.length
    rw [hlen_flat]; omega
  · intro ⟨idx, hidx⟩
    have hget := range_flatMap_getElem
      (fun k => boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false)))
      19 (fun _ => boolDAGGateToA5Block_len _ _) (by decide) C.gates.length idx
      (by simpa [boolDAGToMonoidCircuitA5] using hidx)
    change MonoidGateOp.valid C.varCount idx (getElem (boolDAGToMonoidCircuitA5 C).gates idx hidx) = true
    rw [getElem_congr_list (show (boolDAGToMonoidCircuitA5 C).gates = (List.range C.gates.length).flatMap
      (fun k => boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))) from rfl), hget]
    have hk_lt : idx / 19 < C.gates.length := by
      have h1 : idx < C.gates.length * 19 := by rw [← mul_comm 19, ← hlen_flat]; exact hidx
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hmod_lt : idx % 19 < 19 := Nat.mod_lt idx (by decide)
    have hsplit : 19 * (idx / 19) + idx % 19 = idx := by omega
    have hv := hC.2 ⟨idx / 19, hk_lt⟩
    rw [List.getElem?_eq_getElem hk_lt, Option.getD_some]
    have hbv := boolDAGGateToA5Block_valid C.varCount (idx / 19) C.gates[idx / 19] hv (idx % 19) hmod_lt
    rwa [hsplit] at hbv
  · have hpref : ∀ m ≤ C.gates.length,
        let prefM := (List.range m).flatMap fun k =>
          boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))
        let prefB := C.gates.take m
        (monoidEvalGates x prefM []).length = 19 * m ∧
        (boolDAGEvalGates x prefB []).length = m ∧
        ∀ t < m, getElem? (monoidEvalGates x prefM []) (19 * t + 18) =
          some (if (boolDAGEvalGates x prefB []).getD t false then a5C0 else 1) := by
      intro m hm; induction m with
      | zero =>
          simp only [List.range_zero, List.flatMap_nil, List.take_zero, monoidEvalGates,
            boolDAGEvalGates, List.length_nil, mul_zero]
          exact ⟨trivial, trivial, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
      | succ m ih =>
          obtain ⟨hm_len, hb_len, h_agree⟩ := ih (Nat.le_of_lt hm)
          have hk : m < C.gates.length := hm
          have hrange : (List.range (m + 1)).flatMap (fun k =>
              boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))) =
              ((List.range m).flatMap fun k =>
                boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))) ++
                boolDAGGateToA5Block (19 * m) C.gates[m] := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              List.getElem?_eq_getElem hk, Option.getD_some]
          have htake : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]] :=
            list_take_succ C.gates hk
          have hstepM : monoidEvalGates x ((List.range (m + 1)).flatMap fun k =>
              boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))) [] =
              monoidEvalGates x (boolDAGGateToA5Block (19 * m) C.gates[m])
                (monoidEvalGates x ((List.range m).flatMap fun k =>
                  boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))) []) := by
            rw [hrange, monoidEvalGates_append]
          have hstepB : boolDAGEvalGates x (C.gates.take (m + 1)) [] =
              boolDAGEvalGates x (C.gates.take m) [] ++
                [boolDAGEvalGate x (boolDAGEvalGates x (C.gates.take m) []) C.gates[m]] := by
            rw [htake, boolDAGEvalGates_append, boolDAGEvalGates, boolDAGEvalGates]
          refine ⟨?_, ?_, fun t ht => ?_⟩
          · rw [hstepM, monoidEvalGates_len, hm_len, boolDAGGateToA5Block_len]; omega
          · rw [hstepB, List.length_append, List.length_singleton, hb_len]
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htm | rfl
            · rw [hstepM, hstepB, monoidEvalGates_prefix x _ _ (by omega),
                List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
              simpa [List.getD_eq_getElem?_getD] using h_agree t htm
            · rw [hstepM, hstepB, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
                hb_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              exact boolDAGGateToA5Block_eval x t C.gates[t] C.varCount (hC.2 ⟨t, hk⟩)
                (boolDAGEvalGates x (C.gates.take t) [])
                (monoidEvalGates x ((List.range t).flatMap fun k =>
                  boolDAGGateToA5Block (19 * k) (C.gates[k]?.getD (.const false))) [])
                hb_len hm_len (fun j hj => by
                  simpa [List.getD_eq_getElem?_getD] using h_agree j hj)
    obtain ⟨_, _, hall⟩ := hpref C.gates.length (le_refl _)
    rw [List.take_length] at hall
    have hev_out := hall C.output hC.1
    have hout_eq : (boolDAGToMonoidCircuitA5 C).evalVal x = if C.eval x then a5C0 else 1 := by
      dsimp only [MonoidCircuit.evalVal, boolDAGToMonoidCircuitA5, BoolDAGCircuit.eval] at hev_out ⊢
      rw [List.getD_eq_getElem?_getD, hev_out]; rfl
    change decide ((boolDAGToMonoidCircuitA5 C).evalVal x = a5C0) = C.eval x
    rw [hout_eq]; cases C.eval x
    · exact decide_eq_false a5_commutator_witness.1.symm
    · simp

/-- Existence of a finite nontrivial non-abelian simple quotient group dividing any finite
non-solvable monoid `M`. -/
theorem exists_simple_nonAbelian_divisor_of_nonSolvable
    (M : Type) [Monoid M] [Fintype M] [DecidableEq M] (hnon : ¬ SolvableMonoid M) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (_ : DecidableEq Q),
      IsSimpleGroup Q ∧ commutator Q = ⊤ ∧ DividesMonoid Q M := by
  classical
  have hex : ∃ S : MonoidSubgroup M, ¬ Group.IsSolvable S.Elem := by
    by_contra h; push Not at h; exact hnon h
  obtain ⟨S, hS_non⟩ := hex
  let G := S.Elem
  have hdec : ∀ k : Nat, derivedSeries G (k + 1) ≤ derivedSeries G k := fun k => by
    rw [derivedSeries_succ]; exact Subgroup.commutator_le_self _
  let cardOf (k : Nat) : Nat := (Finset.univ.filter (· ∈ derivedSeries G k)).card
  have hstab : ∃ k : Nat, derivedSeries G k ≠ ⊥ ∧
      ⁅derivedSeries G k, derivedSeries G k⁆ = derivedSeries G k := by
    by_contra hno; push Not at hno
    have hdesc : ∀ k : Nat, cardOf (k + 1) < cardOf k := fun k => by
      have hk_ne : derivedSeries G k ≠ ⊥ := fun hb => hS_non ⟨k, hb⟩
      have hneq : derivedSeries G (k + 1) ≠ derivedSeries G k := by
        intro heq; rw [derivedSeries_succ] at heq; exact hno k hk_ne heq
      have hlt : derivedSeries G (k + 1) < derivedSeries G k := lt_of_le_of_ne (hdec k) hneq
      obtain ⟨w, hw1, hw2⟩ := SetLike.exists_of_lt hlt
      exact Finset.card_lt_card ⟨fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hdec k (Finset.mem_filter.mp hx).2⟩,
        fun hsub => hw2 (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1⟩))).2⟩
    have hbound : ∀ k : Nat, cardOf k + k ≤ cardOf 0 := fun k => by
      induction k with | zero => simp | succ k ih => have := hdesc k; omega
    have := hbound (cardOf 0 + 1); omega
  obtain ⟨k, hk_ne, hk_perf⟩ := hstab
  let H := derivedSeries G k
  have hntH : Nontrivial H := by
    have hex_ne : ∃ g ∈ H, g ≠ (1 : G) := by
      by_contra hall; push Not at hall
      exact hk_ne (eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (hall g hg))
    obtain ⟨g, hg, hgne⟩ := hex_ne
    exact ⟨⟨⟨g, hg⟩, 1, fun heq => hgne (congrArg Subtype.val heq)⟩⟩
  have hcommH : commutator H = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmem : x.1 ∈ ⁅derivedSeries G k, derivedSeries G k⁆ := by rw [hk_perf]; exact x.2
    have hlift : ∀ z : G, z ∈ ⁅derivedSeries G k, derivedSeries G k⁆ →
        ∀ hz : z ∈ H, (⟨z, hz⟩ : H) ∈ commutator H := by
      intro z hz
      rw [Subgroup.commutator_def] at hz
      induction hz using Subgroup.closure_induction with
      | mem g hg =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hg
          intro _; rw [commutator_eq_closure]
          exact Subgroup.subset_closure ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext rfl⟩
      | one => intro _; exact (commutator H).one_mem
      | mul a b ha hb iha ihb =>
          intro _
          have haH : a ∈ H := by
            change a ∈ derivedSeries G k; rw [← hk_perf, Subgroup.commutator_def]; exact ha
          have hbH : b ∈ H := by
            change b ∈ derivedSeries G k; rw [← hk_perf, Subgroup.commutator_def]; exact hb
          exact (commutator H).mul_mem (iha haH) (ihb hbH)
      | inv a ha iha =>
          intro _
          have haH : a ∈ H := by
            change a ∈ derivedSeries G k; rw [← hk_perf, Subgroup.commutator_def]; exact ha
          exact (commutator H).inv_mem (iha haH)
    exact hlift x.1 hmem x.2
  let normSets : Finset (Finset H) := Finset.univ.filter fun s : Finset H =>
    ∃ K : Subgroup H, K.Normal ∧ K ≠ ⊤ ∧ (∀ h : H, h ∈ s ↔ h ∈ K)
  have hbot_in : (Finset.univ.filter fun h : H => h ∈ (⊥ : Subgroup H)) ∈ normSets :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⊥, inferInstance, bot_ne_top, fun h => by simp⟩
  obtain ⟨sMax, hsMax, hmax_card⟩ := Finset.exists_max_image normSets Finset.card ⟨_, hbot_in⟩
  obtain ⟨N, hN_norm, hN_ne, hN_set⟩ := (Finset.mem_filter.mp hsMax).2
  have : N.Normal := hN_norm
  let Q := H ⧸ N
  have hQ_nt : Nontrivial Q := by
    have hex_out : ∃ h : H, h ∉ N := by
      by_contra hall; push Not at hall; exact hN_ne (eq_top_iff.mpr fun h _ => hall h)
    obtain ⟨h, hh⟩ := hex_out
    exact ⟨⟨1, QuotientGroup.mk h, fun heq => hh (QuotientGroup.eq_one_iff h |>.mp heq.symm)⟩⟩
  have hQ_simple : IsSimpleGroup Q := by
    refine ⟨fun K hK => ?_⟩
    by_cases hKt : K = ⊤
    · exact Or.inr hKt
    · left
      let K' := K.comap (QuotientGroup.mk' N)
      have hK'_norm : K'.Normal := hK.comap (QuotientGroup.mk' N)
      have hNK' : N ≤ K' := fun x hx => by
        change QuotientGroup.mk' N x ∈ K
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact K.one_mem
      have hK'_ne : K' ≠ ⊤ := fun htop => hKt (by
        rw [eq_top_iff]; intro q _
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N q
        change h ∈ K'
        rw [htop]; trivial)
      let sK' : Finset H := Finset.univ.filter fun h : H => h ∈ K'
      have hsK'_mem : sK' ∈ normSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, K', hK'_norm, hK'_ne, fun h => by simp [sK']⟩
      have hcard_le : sK'.card ≤ sMax.card := hmax_card sK' hsK'_mem
      have hsub : sMax ⊆ sK' := fun h hh => Finset.mem_filter.mpr
        ⟨Finset.mem_univ h, hNK' ((hN_set h).mp hh)⟩
      have heq_sets : sMax = sK' := Finset.eq_of_subset_of_card_le hsub hcard_le
      have hK'_eq_N : K' = N := le_antisymm (fun h hh => (hN_set h).mp
        (heq_sets ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩)) hNK'
      rw [eq_bot_iff]; intro q hq
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hhN : h ∈ N := hK'_eq_N ▸ hq
      change QuotientGroup.mk h = 1; exact (QuotientGroup.eq_one_iff h).mpr hhN
  have hQ_comm : commutator Q = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hh : h ∈ commutator H := hcommH ▸ Subgroup.mem_top h
    rw [commutator_eq_closure] at hh
    induction hh using Subgroup.closure_induction with
    | mem z hz =>
        obtain ⟨a, b, rfl⟩ := hz
        rw [commutator_eq_closure]
        refine Subgroup.subset_closure ⟨QuotientGroup.mk' N a, QuotientGroup.mk' N b, ?_⟩
        simp [commutatorElement_def]
    | one => exact (commutator Q).one_mem
    | mul a b _ _ iha ihb =>
        rw [map_mul]; exact (commutator Q).mul_mem (iha trivial) (ihb trivial)
    | inv a _ iha =>
        rw [map_inv]; exact (commutator Q).inv_mem (iha trivial)
  have dSH : MonoidDiv H S.Elem :=
    MonoidDiv.ofInjectiveHom (Subgroup.subtype H) Subtype.coe_injective
  have dHQ : MonoidDiv Q H :=
    MonoidDiv.ofSurjectiveHom (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have dSM : MonoidDiv S.Elem M := monoidDiv_subgroup S
  exact ⟨Q, inferInstance, inferInstance, inferInstance, hQ_simple, hQ_comm,
    ⟨dHQ.trans (dSH.trans dSM)⟩⟩

private theorem simpleGroup_normal_gen_by_conj {Q : Type*} [Group Q] [Fintype Q] [IsSimpleGroup Q]
    {q₀ : Q} (hq₀ : q₀ ≠ 1) (x : Q) :
    ∃ cs : List Q, (cs.map fun g => g * q₀ * g⁻¹).prod = x := by
  classical
  have htop : Subgroup.normalClosure ({q₀} : Set Q) = ⊤ :=
    (Subgroup.normalClosure_normal.eq_bot_or_eq_top).resolve_left fun hb =>
      hq₀ (Subgroup.mem_bot.mp (hb ▸ Subgroup.subset_normalClosure (Set.mem_singleton q₀)))
  have hx : x ∈ Subgroup.normalClosure ({q₀} : Set Q) := htop ▸ Subgroup.mem_top x
  rw [Subgroup.normalClosure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
      rw [Group.mem_conjugatesOfSet_iff] at hy
      obtain ⟨a, ha, hc⟩ := hy
      rw [Set.mem_singleton_iff] at ha; subst ha
      obtain ⟨g, hg⟩ := hc
      exact ⟨[g.1], by simp [mul_inv_eq_iff_eq_mul.mpr hg.eq]⟩
  | one => exact ⟨[], by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨cs₁, h₁⟩ := iha; obtain ⟨cs₂, h₂⟩ := ihb
      exact ⟨cs₁ ++ cs₂, by simp [h₁, h₂]⟩
  | inv a _ ih =>
      obtain ⟨cs, hcs⟩ := ih
      have hcard : 0 < Fintype.card Q := Fintype.card_pos
      have hinv_eq : a⁻¹ = a ^ (Fintype.card Q - 1) :=
        (eq_inv_of_mul_eq_one_right <| by rw [← pow_succ', Nat.sub_add_cancel hcard, pow_card_eq_one]).symm
      have hpow_list : ∀ k : Nat, ∃ ls : List Q, (ls.map fun g => g * q₀ * g⁻¹).prod = a ^ k := fun k => by
        induction k with | zero => exact ⟨[], by simp⟩ | succ k ihk =>
          obtain ⟨ls, hls⟩ := ihk
          exact ⟨ls ++ cs, by rw [List.map_append, List.prod_append, hls, hcs, pow_succ]⟩
      obtain ⟨ls, hls⟩ := hpow_list (Fintype.card Q - 1)
      exact ⟨ls, hls.trans hinv_eq.symm⟩

private inductive GateExpr (M : Type*) : Type _ where
  | wire (idx : Nat)
  | const (m : M)
  | mul (l r : GateExpr M)

private def GateExpr.size {M : Type*} : GateExpr M → Nat
  | .wire _ => 0
  | .const _ => 1
  | .mul l r => l.size + r.size + 1

private def GateExpr.validWires {M : Type*} (bound : Nat) : GateExpr M → Prop
  | .wire idx => idx < bound
  | .const _ => True
  | .mul l r => l.validWires bound ∧ r.validWires bound

private def GateExpr.eval {M : Type*} [Mul M] [One M] (env : Nat → M) : GateExpr M → M
  | .wire idx => env idx
  | .const m => m
  | .mul l r => l.eval env * r.eval env

private def compileGateExpr {M : Type*} (gs : List (MonoidGateOp M)) :
    GateExpr M → List (MonoidGateOp M) × Nat
  | .wire idx => (gs, idx)
  | .const m => (gs ++ [.const m], gs.length)
  | .mul l r =>
      let resL := compileGateExpr gs l
      let resR := compileGateExpr resL.1 r
      (resR.1 ++ [.mul resL.2 resR.2], resR.1.length)

private theorem GateExpr.validWires_mono {M : Type*} {a b : Nat} (h : a ≤ b) :
    ∀ e : GateExpr M, e.validWires a → e.validWires b
  | .wire _, hi => Nat.lt_of_lt_of_le hi h
  | .const _, _ => trivial
  | .mul l r, ⟨hl, hr⟩ => ⟨l.validWires_mono h hl, r.validWires_mono h hr⟩

private theorem GateExpr.eval_congr_env {M : Type*} [Mul M] [One M] :
    ∀ (e : GateExpr M) (b : Nat) (env₁ env₂ : Nat → M),
      (∀ k < b, env₁ k = env₂ k) → e.validWires b → e.eval env₁ = e.eval env₂
  | .wire idx, _, env₁, env₂, henv, hvw => henv idx hvw
  | .const _, _, _, _, _, _ => rfl
  | .mul l r, b, env₁, env₂, henv, ⟨hl, hr⟩ => by
      simp only [GateExpr.eval, l.eval_congr_env b env₁ env₂ henv hl,
        r.eval_congr_env b env₁ env₂ henv hr]

private theorem compileGateExpr_spec {M : Type*} [Mul M] [One M] (vc : Nat) (x : Word) :
    ∀ (e : GateExpr M) (gs : List (MonoidGateOp M)),
      (∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true) →
      e.validWires gs.length →
      let res := compileGateExpr gs e
      res.1.length = gs.length + e.size ∧
      (∃ tail, res.1 = gs ++ tail) ∧
      (∀ i : Fin res.1.length, (res.1[i.val]).valid vc i.val = true) ∧
      res.2 < res.1.length ∧
      getElem? (monoidEvalGates x res.1 []) res.2 =
        some (e.eval fun k => (monoidEvalGates x gs []).getD k 1) := by
  intro e; induction e with
  | wire idx =>
      intro gs hval hvw
      dsimp only [compileGateExpr, GateExpr.size, GateExpr.validWires, GateExpr.eval] at hvw ⊢
      refine ⟨by omega, ⟨[], by simp⟩, hval, hvw, ?_⟩
      have hlen : idx < (monoidEvalGates x gs []).length := by
        rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]; exact hvw
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
  | const m =>
      intro gs hval _
      dsimp only [compileGateExpr, GateExpr.size, GateExpr.eval]
      refine ⟨by simp, ⟨[.const m], rfl⟩, fun ⟨i, hi⟩ => ?_, by simp, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < gs.length
        · rw [List.getElem_append_left hlt]; exact hval ⟨i, hlt⟩
        · have heq : i = gs.length := by omega
          subst heq; simp [MonoidGateOp.valid]
      · rw [monoidEvalGates_append, monoidEvalGates, monoidEvalGates]
        have hl : (monoidEvalGates x gs []).length = gs.length := by
          rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_cons_zero]
        rfl
  | mul l r ihl ihr =>
      intro gs hval ⟨hvl, hvr⟩
      dsimp only [compileGateExpr, GateExpr.size, GateExpr.eval]
      obtain ⟨hl_len, ⟨tlL, htlL⟩, hl_val, hl_out, hl_ev⟩ := ihl gs hval hvl
      have hvr' : r.validWires (compileGateExpr gs l).1.length :=
        GateExpr.validWires_mono (by omega) r hvr
      obtain ⟨hr_len, ⟨tlR, htlR⟩, hr_val, hr_out, hr_ev⟩ :=
        ihr (compileGateExpr gs l).1 hl_val hvr'
      have hl_outR :
          (compileGateExpr gs l).2 < (compileGateExpr (compileGateExpr gs l).1 r).1.length :=
        Nat.lt_of_lt_of_le hl_out (by rw [hr_len]; omega)
      let resL := compileGateExpr gs l
      let resR := compileGateExpr resL.1 r
      have hvalid_last : (getElem (resR.1 ++ [.mul resL.2 resR.2]) resR.1.length (by simp)).valid
          vc resR.1.length = true := by
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
          MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hl_outR, hr_out⟩
      refine ⟨by simp only [List.length_append, List.length_singleton]; rw [hr_len, hl_len]; omega,
        ⟨tlL ++ tlR ++ [.mul resL.2 resR.2],
          by dsimp only [resR, resL]; rw [htlR, htlL]; simp only [List.append_assoc]⟩,
        fun ⟨i, hi⟩ => ?_, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      · dsimp only [compileGateExpr, resR, resL] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < (compileGateExpr (compileGateExpr gs l).1 r).1.length
        · rw [List.getElem_append_left hlt]; exact hr_val ⟨i, hlt⟩
        · have heq : i = (compileGateExpr (compileGateExpr gs l).1 r).1.length := by omega
          subst heq; exact hvalid_last
      · have hpref : ∀ idx < resL.1.length,
            getElem? (monoidEvalGates x resR.1 []) idx =
              getElem? (monoidEvalGates x resL.1 []) idx := fun idx hidx => by
          rw [htlR, monoidEvalGates_append]
          exact monoidEvalGates_prefix x tlR _ (by
            rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]; exact hidx)
        have hpref_gs : ∀ idx < gs.length,
            getElem? (monoidEvalGates x resL.1 []) idx =
              getElem? (monoidEvalGates x gs []) idx := fun idx hidx => by
          rw [htlL, monoidEvalGates_append]
          exact monoidEvalGates_prefix x tlL _ (by
            rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]; exact hidx)
        have h_eval_r_eq := r.eval_congr_env gs.length
          (fun k => (monoidEvalGates x resL.1 []).getD k 1)
          (fun k => (monoidEvalGates x gs []).getD k 1)
          (fun k hk => by simp only [List.getD_eq_getElem?_getD, hpref_gs k hk]) hvr
        rw [monoidEvalGates_append, monoidEvalGates, monoidEvalGates]
        have hlenR : (monoidEvalGates x resR.1 []).length = resR.1.length := by
          rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (le_of_eq hlenR), hlenR, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [monoidEvalGate]
        change some ((getElem? (monoidEvalGates x resR.1 []) resL.2).getD 1 *
            (getElem? (monoidEvalGates x resR.1 []) resR.2).getD 1) = _
        rw [hpref resL.2 hl_out, hl_ev, hr_ev, h_eval_r_eq]; rfl

private structure SimpleNandSpec (Q : Type*) [Group Q] [Fintype Q] where
  q₀ : Q
  hq₀ : q₀ ≠ 1
  comms : List (List Q × List Q)
  hcomms : (comms.map fun p =>
    (p.1.map fun g => g * q₀ * g⁻¹).prod * (p.2.map fun g => g * q₀ * g⁻¹).prod *
    ((p.1.map fun g => g * q₀ * g⁻¹).prod)⁻¹ *
    ((p.2.map fun g => g * q₀ * g⁻¹).prod)⁻¹).prod = q₀

private theorem commutator_mem_list_prod {Q : Type*} [Group Q] :
    ∀ {z : Q}, z ∈ Subgroup.closure (commutatorSet Q) →
      ∃ ts : List (Q × Q), (ts.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = z := by
  intro z hz
  induction hz using Subgroup.closure_induction with
  | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      exact ⟨[(a, b)], by simp [commutatorElement_def]⟩
  | one => exact ⟨[], by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨t₁, ht₁⟩ := iha; obtain ⟨t₂, ht₂⟩ := ihb
      exact ⟨t₁ ++ t₂, by simp [ht₁, ht₂]⟩
  | inv a _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t.reverse.map fun p => (p.2, p.1), ?_⟩
      have hrev : ∀ l : List (Q × Q),
          ((l.reverse.map fun p => (p.2, p.1)).map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod =
            ((l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod)⁻¹ := fun l => by
        have hcomm_inv : ∀ a b : Q, (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹ := fun a b => by group
        induction l with
        | nil => simp
        | cons p l ihl =>
            rw [List.reverse_cons, List.map_append, List.map_singleton, List.map_append,
              List.map_singleton, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ihl,
              List.map_cons, List.prod_cons, _root_.mul_inv_rev, hcomm_inv]
      rw [hrev, ht]

private theorem exists_simpleNandSpec (Q : Type*) [Group Q] [Fintype Q] [IsSimpleGroup Q]
    (hcomm : commutator Q = ⊤) : Nonempty (SimpleNandSpec Q) := by
  classical
  obtain ⟨q₀, hq₀⟩ := @exists_ne Q inferInstance 1
  have hmem : q₀ ∈ commutator Q := hcomm ▸ Subgroup.mem_top q₀
  rw [commutator_eq_closure] at hmem
  obtain ⟨ts, hts⟩ := commutator_mem_list_prod hmem
  have hlift : ∀ l : List (Q × Q), ∃ cs : List (List Q × List Q),
      cs.map (fun p => ((p.1.map fun g => g * q₀ * g⁻¹).prod,
        (p.2.map fun g => g * q₀ * g⁻¹).prod)) = l := fun l => by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons p l ihl =>
        obtain ⟨c1, hc1⟩ := simpleGroup_normal_gen_by_conj hq₀ p.1
        obtain ⟨c2, hc2⟩ := simpleGroup_normal_gen_by_conj hq₀ p.2
        obtain ⟨cs, hcs⟩ := ihl
        exact ⟨(c1, c2) :: cs, by simp [hc1, hc2, hcs]⟩
  obtain ⟨comms, hcomms⟩ := hlift ts
  refine ⟨⟨q₀, hq₀, comms, ?_⟩⟩
  have hcomp : ∀ l : List (List Q × List Q), (l.map fun p =>
      (p.1.map fun g => g * q₀ * g⁻¹).prod * (p.2.map fun g => g * q₀ * g⁻¹).prod *
      ((p.1.map fun g => g * q₀ * g⁻¹).prod)⁻¹ *
      ((p.2.map fun g => g * q₀ * g⁻¹).prod)⁻¹) =
      ((l.map fun p => ((p.1.map fun g => g * q₀ * g⁻¹).prod,
        (p.2.map fun g => g * q₀ * g⁻¹).prod)).map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hcomp comms, hcomms, hts]

private def conjExpr {Q : Type*} [Group Q] (u : GateExpr Q) : List Q → GateExpr Q
  | [] => .const 1
  | [g] => .mul (.mul (.const g) u) (.const g⁻¹)
  | g :: gs => .mul (.mul (.mul (.const g) u) (.const g⁻¹)) (conjExpr u gs)

private theorem conjExpr_eval {Q : Type*} [Group Q] (env : Nat → Q) (u : GateExpr Q) :
    ∀ cs : List Q, (conjExpr u cs).eval env = (cs.map fun g => g * u.eval env * g⁻¹).prod
  | [] => rfl
  | [_] => by simp [conjExpr, GateExpr.eval]
  | _ :: h :: hs => by simp only [conjExpr, GateExpr.eval, conjExpr_eval env u (h :: hs), List.map_cons, List.prod_cons]

private theorem conjExpr_validWires {Q : Type*} [Group Q] {b : Nat} {u : GateExpr Q}
    (hu : u.validWires b) : ∀ cs : List Q, (conjExpr u cs).validWires b
  | [] => trivial
  | [_] => ⟨⟨trivial, hu⟩, trivial⟩
  | _ :: h :: hs => ⟨⟨⟨trivial, hu⟩, trivial⟩, conjExpr_validWires hu (h :: hs)⟩

private def powExpr {Q : Type*} [Group Q] (e : GateExpr Q) : Nat → GateExpr Q
  | 0 => .const 1
  | k + 1 => .mul (powExpr e k) e

private theorem powExpr_eval {Q : Type*} [Group Q] (env : Nat → Q) (e : GateExpr Q) :
    ∀ k : Nat, (powExpr e k).eval env = (e.eval env) ^ k
  | 0 => by simp [powExpr, GateExpr.eval]
  | k + 1 => by simp [powExpr, GateExpr.eval, powExpr_eval env e k, pow_succ]

private theorem powExpr_validWires {Q : Type*} [Group Q] {b : Nat} {e : GateExpr Q}
    (he : e.validWires b) : ∀ k : Nat, (powExpr e k).validWires b
  | 0 => trivial
  | k + 1 => ⟨powExpr_validWires he k, he⟩

private def commProdExpr {Q : Type*} [Group Q] [Fintype Q] (u v : GateExpr Q) :
    List (List Q × List Q) → GateExpr Q
  | [] => .const 1
  | (as, bs) :: rest =>
      let xa := conjExpr u as
      let yb := conjExpr v bs
      let xinv := powExpr xa (Fintype.card Q - 1)
      let yinv := powExpr yb (Fintype.card Q - 1)
      .mul (.mul (.mul (.mul xa yb) xinv) yinv) (commProdExpr u v rest)

private theorem commProdExpr_validWires {Q : Type*} [Group Q] [Fintype Q] {b : Nat}
    {u v : GateExpr Q} (hu : u.validWires b) (hv : v.validWires b) :
    ∀ l : List (List Q × List Q), (commProdExpr u v l).validWires b
  | [] => trivial
  | (as, bs) :: rest =>
      ⟨⟨⟨⟨conjExpr_validWires hu as, conjExpr_validWires hv bs⟩,
        powExpr_validWires (conjExpr_validWires hu as) _⟩,
        powExpr_validWires (conjExpr_validWires hv bs) _⟩, commProdExpr_validWires hu hv rest⟩

private def simpleNandExpr {Q : Type*} [Group Q] [Fintype Q] (sp : SimpleNandSpec Q)
    (uIdx vIdx : Nat) : GateExpr Q :=
  let andE := commProdExpr (.wire uIdx) (.wire vIdx) sp.comms
  .mul (powExpr andE (Fintype.card Q - 1)) (.const sp.q₀)

private theorem simpleNandExpr_eval {Q : Type*} [Group Q] [Fintype Q] (sp : SimpleNandSpec Q)
    (uIdx vIdx : Nat) (env : Nat → Q) (a b : Bool)
    (ha : env uIdx = if a then sp.q₀ else 1) (hb : env vIdx = if b then sp.q₀ else 1) :
    (simpleNandExpr sp uIdx vIdx).eval env = if !(a && b) then sp.q₀ else 1 := by
  have hinv : ∀ z : Q, z ^ (Fintype.card Q - 1) = z⁻¹ := fun z => by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
  have hcomm_eval : ∀ (l : List (List Q × List Q)) (valU valV : Q),
      (∀ (e : Nat → Q), e uIdx = valU → e vIdx = valV →
        (commProdExpr (.wire uIdx) (.wire vIdx) l).eval e =
          (l.map fun p =>
            (p.1.map fun g => g * valU * g⁻¹).prod * (p.2.map fun g => g * valV * g⁻¹).prod *
            ((p.1.map fun g => g * valU * g⁻¹).prod)⁻¹ *
            ((p.2.map fun g => g * valV * g⁻¹).prod)⁻¹).prod) := by
    intro l valU valV e heu hev
    induction l with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨as, bs⟩
        simp only [commProdExpr, GateExpr.eval, conjExpr_eval, powExpr_eval, heu, hev, hinv,
          List.map_cons, List.prod_cons, ih]
  have hconj1 : ∀ cs : List Q, (cs.map fun g => g * (1 : Q) * g⁻¹).prod = 1 := fun cs => by
    induction cs with | nil => simp | cons g cs ih => simp only [List.map_cons, List.prod_cons, ih]; simp
  have hkill_one : ∀ (u v : Q), u = 1 ∨ v = 1 → ∀ l : List (List Q × List Q),
      (l.map fun p => (p.1.map fun g => g * u * g⁻¹).prod * (p.2.map fun g => g * v * g⁻¹).prod *
        ((p.1.map fun g => g * u * g⁻¹).prod)⁻¹ * ((p.2.map fun g => g * v * g⁻¹).prod)⁻¹).prod = 1 :=
    fun u v huv l => by
      induction l with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.prod_cons, ih, mul_one]
          rcases huv with rfl | rfl
          · rw [hconj1 p.1]; simp [mul_inv_cancel]
          · rw [hconj1 p.2]; simp [mul_inv_cancel]
  dsimp only [simpleNandExpr, GateExpr.eval]
  rw [powExpr_eval, hinv, hcomm_eval sp.comms _ _ env ha hb]
  cases a <;> cases b <;> simp only [Bool.and_self, Bool.and_true, Bool.and_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · rw [hkill_one 1 1 (Or.inl rfl) sp.comms]; simp
  · rw [hkill_one 1 sp.q₀ (Or.inl rfl) sp.comms]; simp
  · rw [hkill_one sp.q₀ 1 (Or.inr rfl) sp.comms]; simp
  · rw [sp.hcomms, inv_mul_cancel]

private def stepBoolGateSimple {Q : Type*} [Group Q] [Fintype Q] (sp : SimpleNandSpec Q)
    (st : List (MonoidGateOp Q) × List Nat) (g : BoolDAGGateOp) :
    List (MonoidGateOp Q) × List Nat :=
  let (gsPre, outsPre) := st
  match g with
  | .const b => (gsPre ++ [.const (if b then sp.q₀ else 1)], outsPre ++ [gsPre.length])
  | .input i => (gsPre ++ [.input i 1 sp.q₀], outsPre ++ [gsPre.length])
  | .nand u v =>
      let res := compileGateExpr gsPre (simpleNandExpr sp (outsPre.getD u 0) (outsPre.getD v 0))
      (res.1, outsPre ++ [res.2])

private theorem simpleNandExpr_size {Q : Type*} [Group Q] [Fintype Q] (sp : SimpleNandSpec Q) :
    ∀ u v : Nat, (simpleNandExpr sp u v).size = (simpleNandExpr sp 0 0).size := by
  have hconj : ∀ (cs : List Q) (a b : Nat),
      (conjExpr (.wire a) cs).size = (conjExpr (.wire b) cs).size := fun cs a b => by
    induction cs with
    | nil => rfl
    | cons g cs ih =>
        cases cs with
        | nil => rfl
        | cons h hs => simp only [conjExpr, GateExpr.size, ih]
  have hpow : ∀ (e₁ e₂ : GateExpr Q), e₁.size = e₂.size → ∀ k : Nat,
      (powExpr e₁ k).size = (powExpr e₂ k).size := fun e₁ e₂ he k => by
    induction k with | zero => rfl | succ k ih => simp [powExpr, GateExpr.size, ih, he]
  have hcomm : ∀ (l : List (List Q × List Q)) (u v : Nat),
      (commProdExpr (.wire u) (.wire v) l).size =
        (commProdExpr (.wire 0) (.wire 0) l).size := fun l u v => by
    induction l with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨as, bs⟩
        simp only [commProdExpr, GateExpr.size, hconj as u 0, hconj bs v 0,
          hpow _ _ (hconj as u 0), hpow _ _ (hconj bs v 0), ih]
  intro u v
  simp only [simpleNandExpr, GateExpr.size, hpow _ _ (hcomm sp.comms u v)]

/-- **General Non-Solvable `BMPT '97` `P`-Completeness (`bmpt97_nonSolvable_cvp_reduces_eval`):**
For EVERY finite non-solvable monoid `M`, there is a fixed constant `K_M ≥ 1` (independent of the
circuit `C` and input length) such that every well-formed `BoolDAGCircuit` `C` compiles to a
well-formed `MonoidCircuit M` of size `≤ K_M * C.gates.length` computing `C.eval x` identically. -/
theorem bmpt97_nonSolvable_cvp_reduces_eval
    (M : Type) [Monoid M] [Fintype M] [DecidableEq M] (hnon : ¬ SolvableMonoid M) :
    ∃ K : Nat, 1 ≤ K ∧ ∀ C : BoolDAGCircuit, C.WellFormed →
      ∃ CM : MonoidCircuit M,
        CM.WellFormed ∧ CM.varCount = C.varCount ∧ CM.gates.length ≤ K * C.gates.length ∧
        ∀ x : Word, CM.eval x = C.eval x := by
  classical
  obtain ⟨Q, _, _, _, hQ_simple, hQ_comm, hdiv⟩ :=
    exists_simple_nonAbelian_divisor_of_nonSolvable M hnon
  obtain ⟨sp⟩ := exists_simpleNandSpec Q hQ_comm
  let K := max 1 (simpleNandExpr sp 0 0).size
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_nand : (simpleNandExpr sp 0 0).size ≤ K := le_max_right _ _
  refine ⟨K, hK1, fun C hC => ?_⟩
  let invar (m : Nat) : Prop :=
    let st := (C.gates.take m).foldl (stepBoolGateSimple sp) ([], [])
    st.2.length = m ∧ st.1.length ≤ K * m ∧
    (∀ i : Nat, (hi : i < st.1.length) → (st.1[i]).valid C.varCount i = true) ∧
    (∀ t < m, st.2.getD t 0 < st.1.length) ∧
    ∀ x : Word, ∀ t < m,
      getElem? (monoidEvalGates x st.1 []) (st.2.getD t 0) =
        some (if (boolDAGEvalGates x (C.gates.take m) []).getD t false then sp.q₀ else 1)
  have hpref : ∀ m ≤ C.gates.length, invar m := fun m hm => by
    induction m with
    | zero =>
        simp only [invar, List.take_zero, List.foldl_nil, List.length_nil, mul_zero, le_refl]
        exact ⟨trivial, trivial, fun _ hi => absurd hi (Nat.not_lt_zero _),
          fun _ ht => absurd ht (Nat.not_lt_zero _), fun _ _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ m ih =>
        obtain ⟨ho_len, hgs_len, hval, houts_lt, hev_m⟩ := ih (Nat.le_of_lt hm)
        have htake : C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]] :=
          list_take_succ C.gates hm
        set stPre := (C.gates.take m).foldl (stepBoolGateSimple sp) ([], [])
        have hstep_st : (C.gates.take (m + 1)).foldl (stepBoolGateSimple sp) ([], []) =
            stepBoolGateSimple sp stPre C.gates[m] := by
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hv_gate := hC.2 ⟨m, hm⟩
        have hleaf : ∀ (gm : MonoidGateOp Q) (gb : BoolDAGGateOp),
            gm.valid C.varCount stPre.1.length = true →
            stepBoolGateSimple sp stPre gb = (stPre.1 ++ [gm], stPre.2 ++ [stPre.1.length]) →
            (∀ x : Word, monoidEvalGate x (monoidEvalGates x stPre.1 []) gm =
              if boolDAGEvalGate x (boolDAGEvalGates x (C.gates.take m) []) gb
              then sp.q₀ else 1) →
            C.gates[m] = gb → invar (m + 1) := by
          intro gm gb hgm hst_eq hev_eq hgate_eq
          dsimp only [invar]; rw [hstep_st, hgate_eq, hst_eq]; dsimp only
          refine ⟨by simp [ho_len], by simp only [List.length_append, List.length_singleton]; nlinarith,
            fun k hk => ?_, fun t ht => ?_, fun x t ht => ?_⟩
          · rw [List.length_append, List.length_singleton] at hk
            by_cases hilt : k < stPre.1.length
            · rw [List.getElem_append_left hilt]; exact hval k hilt
            · have heq : k = stPre.1.length := by omega
              subst heq; simpa using hgm
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htm | rfl
            · have ht_st : t < stPre.2.length := ho_len ▸ htm
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht_st,
                ← List.getD_eq_getElem?_getD]
              exact Nat.lt_of_lt_of_le (houts_lt t htm) (by simp)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq ho_len), ho_len,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; simp
          · have hlen_ev : (monoidEvalGates x stPre.1 []).length = stPre.1.length := by
              rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]
            have hlen_b : (boolDAGEvalGates x (C.gates.take m) []).length = m := by
              rw [boolDAGEvalGates_len, List.length_nil, Nat.zero_add,
                List.length_take_of_le (Nat.le_of_lt hm)]
            rw [htake, boolDAGEvalGates_append, boolDAGEvalGates, boolDAGEvalGates,
              monoidEvalGates_append, monoidEvalGates, monoidEvalGates]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htm | htm_eq
            · have ht_st : t < stPre.2.length := ho_len ▸ htm
              have ht_b : t < (boolDAGEvalGates x (C.gates.take m) []).length := by rw [hlen_b]; exact htm
              have hgt : stPre.2.getD t 0 < (monoidEvalGates x stPre.1 []).length := hlen_ev ▸ houts_lt t htm
              have hi_eq : (stPre.2 ++ [stPre.1.length]).getD t 0 = stPre.2.getD t 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht_st, ← List.getD_eq_getElem?_getD]
              have hb_eq : (boolDAGEvalGates x (C.gates.take m) [] ++
                  [boolDAGEvalGate x (boolDAGEvalGates x (C.gates.take m) []) C.gates[m]]).getD t false =
                  (boolDAGEvalGates x (C.gates.take m) []).getD t false := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht_b, ← List.getD_eq_getElem?_getD]
              rw [hi_eq, List.getElem?_append_left hgt, hb_eq]
              exact hev_m x t htm
            · rw [htm_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq ho_len),
                ho_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_append_right (le_of_eq hlen_ev), hlen_ev, Nat.sub_self,
                List.getElem?_cons_zero, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_of_eq hlen_b), hlen_b, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some, hgate_eq, hev_eq x]
        cases hg : C.gates[m] with
        | const b =>
            exact hleaf (.const (if b then sp.q₀ else 1)) (.const b) rfl rfl (fun _ => rfl) hg
        | input i =>
            simp only [hg, BoolDAGGateOp.valid, decide_eq_true_eq] at hv_gate
            exact hleaf (.input i 1 sp.q₀) (.input i) (by simpa [MonoidGateOp.valid] using hv_gate)
              rfl (fun _ => rfl) hg
        | nand u v =>
            simp only [hg, BoolDAGGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv_gate
            obtain ⟨hu, hv⟩ := hv_gate
            let iu := stPre.2.getD u 0
            let iv := stPre.2.getD v 0
            let e := simpleNandExpr sp iu iv
            have he_vw : e.validWires stPre.1.length := by
              have hwu : (GateExpr.wire iu : GateExpr Q).validWires stPre.1.length := houts_lt u hu
              have hwv : (GateExpr.wire iv : GateExpr Q).validWires stPre.1.length := houts_lt v hv
              exact ⟨powExpr_validWires (commProdExpr_validWires hwu hwv sp.comms) _, trivial⟩
            have hval_fin : ∀ i : Fin stPre.1.length, (stPre.1[i.val]).valid C.varCount i.val = true :=
              fun i => hval i.val i.isLt
            have hce_len : (compileGateExpr stPre.1 e).1.length = stPre.1.length + e.size :=
              (compileGateExpr_spec C.varCount [] e stPre.1 hval_fin he_vw).1
            have hce_val : ∀ i : Fin (compileGateExpr stPre.1 e).1.length,
                ((compileGateExpr stPre.1 e).1[i.val]).valid C.varCount i.val = true :=
              (compileGateExpr_spec C.varCount [] e stPre.1 hval_fin he_vw).2.2.1
            have hce_out : (compileGateExpr stPre.1 e).2 < (compileGateExpr stPre.1 e).1.length :=
              (compileGateExpr_spec C.varCount [] e stPre.1 hval_fin he_vw).2.2.2.1
            have hce_tail : ∃ tail, (compileGateExpr stPre.1 e).1 = stPre.1 ++ tail :=
              (compileGateExpr_spec C.varCount [] e stPre.1 hval_fin he_vw).2.1
            have he_sz_le : e.size ≤ K := by
              rw [show e.size = (simpleNandExpr sp 0 0).size from simpleNandExpr_size sp iu iv]
              exact hK_nand
            dsimp only [invar]; rw [hstep_st, hg]
            refine ⟨by simp [stepBoolGateSimple, ho_len],
              by dsimp only [stepBoolGateSimple]; change (compileGateExpr stPre.1 e).1.length ≤ _
                 rw [hce_len]; nlinarith,
              fun k hk => hce_val ⟨k, hk⟩, fun t ht => ?_, fun x t ht => ?_⟩
            · dsimp only [stepBoolGateSimple]
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htm | htm_eq
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (ho_len.symm ▸ htm)]
                change stPre.2[t]?.getD 0 < (compileGateExpr stPre.1 e).1.length
                exact Nat.lt_of_lt_of_le (houts_lt t htm) (by rw [hce_len]; omega)
              · rw [htm_eq]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq ho_len),
                  ho_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                exact hce_out
            · dsimp only [stepBoolGateSimple]
              have hlen_ev : (monoidEvalGates x stPre.1 []).length = stPre.1.length := by
                rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]
              have hlen_b : (boolDAGEvalGates x (C.gates.take m) []).length = m := by
                rw [boolDAGEvalGates_len, List.length_nil, Nat.zero_add,
                  List.length_take_of_le (Nat.le_of_lt hm)]
              have hce_ev := (compileGateExpr_spec C.varCount x e stPre.1 hval_fin he_vw).2.2.2.2
              obtain ⟨tl, htl⟩ := hce_tail
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htm | htm_eq
              · have hgt : stPre.2.getD t 0 < (monoidEvalGates x stPre.1 []).length := hlen_ev ▸ houts_lt t htm
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (ho_len.symm ▸ htm)]
                change getElem? (monoidEvalGates x (compileGateExpr stPre.1 e).1 []) (stPre.2.getD t 0) = _
                rw [htl, monoidEvalGates_append, monoidEvalGates_prefix x tl _ hgt, htake,
                  boolDAGEvalGates_append, boolDAGEvalGates, boolDAGEvalGates,
                  List.getElem?_append_left (hlen_b.symm ▸ htm)]
                simpa [List.getD_eq_getElem?_getD] using hev_m x t htm
              · rw [htm_eq]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq ho_len), ho_len,
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, htake, boolDAGEvalGates_append,
                  boolDAGEvalGates, List.getElem?_append_right (le_of_eq hlen_b), hlen_b, hg, boolDAGEvalGate]
                change getElem? (monoidEvalGates x (compileGateExpr stPre.1 e).1 [])
                  (compileGateExpr stPre.1 e).2 = _
                rw [hce_ev]
                have hu_env : (monoidEvalGates x stPre.1 []).getD iu 1 =
                    if (boolDAGEvalGates x (C.gates.take m) []).getD u false then sp.q₀ else 1 := by
                  dsimp only [iu]; rw [List.getD_eq_getElem?_getD, hev_m x u hu]; rfl
                have hv_env : (monoidEvalGates x stPre.1 []).getD iv 1 =
                    if (boolDAGEvalGates x (C.gates.take m) []).getD v false then sp.q₀ else 1 := by
                  dsimp only [iv]; rw [List.getD_eq_getElem?_getD, hev_m x v hv]; rfl
                exact congrArg some (simpleNandExpr_eval sp iu iv _ _ _ hu_env hv_env)
  have hres := hpref C.gates.length (le_refl _)
  dsimp only [invar] at hres
  rw [List.take_length] at hres
  obtain ⟨ho_len, hgs_len, hval, houts_lt, hev_all⟩ := hres
  let st := C.gates.foldl (stepBoolGateSimple sp) ([], [])
  let CQ : MonoidCircuit Q :=
    { varCount := C.varCount
      gates := st.1
      output := st.2.getD C.output 0
      accept := fun q => decide (q = sp.q₀) }
  have hCQ_wf : CQ.WellFormed := ⟨houts_lt C.output hC.1, fun i => hval i.val i.isLt⟩
  have hCQ_ev : ∀ x : Word, CQ.eval x = C.eval x := fun x => by
    have hval_out : CQ.evalVal x =
        if (boolDAGEvalGates x C.gates []).getD C.output false then sp.q₀ else 1 := by
      dsimp only [MonoidCircuit.evalVal, CQ]
      rw [List.getD_eq_getElem?_getD, hev_all x C.output hC.1, Option.getD_some]
    dsimp only [MonoidCircuit.eval, BoolDAGCircuit.eval]
    rw [congrArg CQ.accept hval_out]
    dsimp only [CQ]
    cases (boolDAGEvalGates x C.gates []).getD C.output false
    · exact decide_eq_false sp.hq₀.symm
    · exact decide_eq_true rfl
  obtain ⟨CM, hCM_wf, hCM_vc, hCM_len, _, hCM_ev⟩ := monoidCircuit_lift_of_divides hdiv CQ hCQ_wf
  exact ⟨CM, hCM_wf, hCM_vc, by simpa [hCM_len] using hgs_len, fun x => (hCM_ev x).trans (hCQ_ev x)⟩

/-! ## Section 2: Complete `BMPT '97` Classification (`DET`, `MOD_pL`, `co-MOD_qL`, `NL`, `L`, `AC⁰`) -/

/-- A matrix `L : Matrix (Fin n) (Fin n) R` is strictly lower triangular if `L i j = 0` whenever
`i ≤ j`. -/
def IsStrictLowerTri {R : Type*} [Zero R] {n : Nat} (L : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≤ j → L i j = 0

/-- **`DET` Invertibility Lemma:** for every strictly lower-triangular matrix `L` over any
commutative ring `R`, `(1 - L).det = 1` and `(1 - L).adjugate * (1 - L) = 1`. -/
theorem strictLowerTri_one_sub_det_eq_one {R : Type*} [CommRing R] {n : Nat}
    (L : Matrix (Fin n) (Fin n) R) (hL : IsStrictLowerTri L) :
    (1 - L).det = 1 ∧ (1 - L).adjugate * (1 - L) = 1 := by
  have hlow : (1 - L).IsLowerTriangular := fun i j hij => by
    have hij' : i < j := hij
    simp only [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hij'), hL i j (le_of_lt hij'), sub_zero]
  have hdet : (1 - L).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (1 - L) hlow]
    exact Finset.prod_eq_one fun i _ => by simp [hL i i (le_refl i)]
  exact ⟨hdet, by rw [Matrix.adjugate_mul, hdet, one_smul]⟩

/-- **Unitriangular Linear-System Solution:** if `(1 - L) *ᵥ v = b` with `IsStrictLowerTri L`,
then `v = (1 - L).adjugate *ᵥ b` directly via one `DET` / matrix adjugate query. -/
theorem strictLowerTri_eval_eq_adjugate {R : Type*} [CommRing R] {n : Nat}
    (L : Matrix (Fin n) (Fin n) R) (hL : IsStrictLowerTri L) (v b : Fin n → R)
    (heq : (1 - L) *ᵥ v = b) :
    v = (1 - L).adjugate *ᵥ b := by
  rw [← heq, Matrix.mulVec_mulVec, (strictLowerTri_one_sub_det_eq_one L hL).2, Matrix.one_mulVec]

/-- Coefficient matrix `L_C` extracted from a `MonoidCircuit (Multiplicative (ZMod m))` DAG. -/
def zmodCircuitLowerMatrix {m : Nat} (C : MonoidCircuit (Multiplicative (ZMod m))) :
    Matrix (Fin C.gates.length) (Fin C.gates.length) ℤ :=
  Matrix.of fun i j =>
    match C.gates[i.val] with
    | .const _ => 0
    | .input _ _ _ => 0
    | .mul u v => (if j.val = u then (1 : ℤ) else 0) + (if j.val = v then 1 else 0)

/-- Leaf forcing vector `b_C(x)` extracted from a `MonoidCircuit (Multiplicative (ZMod m))` DAG. -/
def zmodCircuitLeafVec {m : Nat} (C : MonoidCircuit (Multiplicative (ZMod m))) (x : Word) :
    Fin C.gates.length → ℤ := fun i =>
  match C.gates[i.val] with
  | .const c => (Multiplicative.toAdd c).val
  | .input idx onF onT =>
      if lookup x idx then (Multiplicative.toAdd onT).val else (Multiplicative.toAdd onF).val
  | .mul _ _ => 0

/-- **`BMPT '97` `DET` Reduction for Cyclic Groups `ZMod m`:**
For every well-formed `MonoidCircuit (Multiplicative (ZMod m))`, the lifted lower-triangular matrix
`L` satisfies `IsStrictLowerTri L`, `(1 - L).det = 1`, and the exact gate vector over `ZMod m`
equals `(1 - L).adjugate *ᵥ b`. -/
theorem zmodCircuit_eval_eq_adjugate {m : Nat} [NeZero m]
    (C : MonoidCircuit (Multiplicative (ZMod m))) (hC : C.WellFormed) (x : Word) :
    let L : Matrix (Fin C.gates.length) (Fin C.gates.length) (ZMod m) :=
      (zmodCircuitLowerMatrix C).map Int.cast
    let b : Fin C.gates.length → ZMod m := fun i => (zmodCircuitLeafVec C x i : ZMod m)
    let v : Fin C.gates.length → ZMod m := fun i =>
      Multiplicative.toAdd ((monoidEvalGates x C.gates []).getD i.val 1)
    IsStrictLowerTri L ∧ (1 - L).det = 1 ∧
      v = (1 - L).adjugate *ᵥ b := by
  intro L b v
  have hL : IsStrictLowerTri L := fun i j hij => by
    dsimp only [L, Matrix.map_apply, zmodCircuitLowerMatrix, Matrix.of_apply]
    have hv := hC.2 i
    cases hg : C.gates[i.val] with
    | const _ => simp
    | input _ _ _ => simp
    | mul u u' =>
        simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hu : j.val ≠ u := by have : i.val ≤ j.val := hij; omega
        have hv' : j.val ≠ u' := by have : i.val ≤ j.val := hij; omega
        simp [hu, hv']
  refine ⟨hL, (strictLowerTri_one_sub_det_eq_one L hL).1,
    strictLowerTri_eval_eq_adjugate L hL v b (funext fun i => ?_)⟩
  have hgi := monoidCircuit_gate_eq C hC x i.isLt
  have hvi : v i = Multiplicative.toAdd (monoidEvalGate x (monoidEvalGates x C.gates []) C.gates[i.val]) := by
    dsimp only [v]; rw [List.getD_eq_getElem?_getD, hgi]; rfl
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply]
  have hsum_eq : (∑ j : Fin C.gates.length, ((if i = j then (1 : ZMod m) else 0) - L i j) * v j) =
      v i - ∑ j : Fin C.gates.length, L i j * v j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum_eq, hvi]
  have hwi := hC.2 i
  cases hg : C.gates[i.val] with
  | const c =>
      have hLz : ∀ j : Fin C.gates.length, L i j = 0 := fun j => by simp [L, zmodCircuitLowerMatrix, hg]
      simp [hg, monoidEvalGate, b, zmodCircuitLeafVec, hLz]
  | input idx onF onT =>
      have hLz : ∀ j : Fin C.gates.length, L i j = 0 := fun j => by simp [L, zmodCircuitLowerMatrix, hg]
      simp only [hg, monoidEvalGate, b, zmodCircuitLeafVec, hLz, zero_mul, Finset.sum_const_zero, sub_zero]
      cases lookup x idx <;> simp
  | mul u v' =>
      simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hwi
      have hu : u < C.gates.length := lt_trans hwi.1 i.isLt
      have hv_lt : v' < C.gates.length := lt_trans hwi.2 i.isLt
      have hl_ev : (monoidEvalGates x C.gates []).length = C.gates.length := by
        rw [monoidEvalGates_len, List.length_nil, Nat.zero_add]
      have hsum_L : (∑ j : Fin C.gates.length, L i j * v j) = v ⟨u, hu⟩ + v ⟨v', hv_lt⟩ := by
        have hL_eval : ∀ j : Fin C.gates.length, L i j * v j =
            (if j = ⟨u, hu⟩ then v j else 0) + (if j = ⟨v', hv_lt⟩ then v j else 0) := fun j => by
          simp only [L, Matrix.map_apply, zmodCircuitLowerMatrix, Matrix.of_apply, hg,
            Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, Fin.ext_iff]
          by_cases h1 : j.val = u <;> by_cases h2 : j.val = v' <;> simp [h1, h2]
        simp_rw [hL_eval]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hadd : Multiplicative.toAdd (monoidEvalGate x (monoidEvalGates x C.gates []) (.mul u v')) =
          v ⟨u, hu⟩ + v ⟨v', hv_lt⟩ := by
        dsimp only [monoidEvalGate, v]; simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : u < (monoidEvalGates x C.gates []).length),
          List.getElem?_eq_getElem (by omega : v' < (monoidEvalGates x C.gates []).length),
          Option.getD_some, toAdd_mul]
      dsimp only [b, zmodCircuitLeafVec]; rw [hg]; dsimp only; rw [hsum_L, hadd, sub_self, Int.cast_zero]

/-- **`BMPT '97` `DET` Derived-Series Layer Decomposition (`bmpt97_solvable_derived_abelian_factors`):**
Every finite solvable group `G` admits a finite derived chain `derivedSeries G k` terminating at
`⊥` whose successive quotients are finite products of cyclic `Multiplicative (ZMod (n i))`. -/
theorem bmpt97_solvable_derived_abelian_factors (G : Type*) [Group G] [Fintype G]
    (hG : Group.IsSolvable G) :
    (∀ k : Nat, Group.IsSolvable (derivedSeries G k)) ∧
    (∃ d : Nat, derivedSeries G d = ⊥) ∧
    (∀ k : Nat, ∃ (ι : Type) (_ : Fintype ι) (n : ι → Nat),
      (∀ i, 1 < n i) ∧
      Nonempty ((derivedSeries G k ⧸ (derivedSeries G (k + 1)).subgroupOf (derivedSeries G k)) ≃*
        ((i : ι) → Multiplicative (ZMod (n i))))) := by
  refine ⟨fun k => inferInstance, hG.solvable, fun k => ?_⟩
  let H := derivedSeries G k
  let K : Subgroup H := (derivedSeries G (k + 1)).subgroupOf H
  have hK_norm : K.Normal := Subgroup.Normal.subgroupOf (derivedSeries_normal G (k + 1)) H
  have : K.Normal := hK_norm
  have hcomm_sub : commutator H ≤ K := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) ∈ derivedSeries G (k + 1)
    rw [derivedSeries_succ, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨a.1, a.2, b.1, b.2, rfl⟩
  let : CommGroup (H ⧸ K) :=
    { toGroup := QuotientGroup.Quotient.group K
      mul_comm := fun a b => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
        have hc : x * y * x⁻¹ * y⁻¹ ∈ K := hcomm_sub (by
          rw [commutator_eq_closure]
          exact Subgroup.subset_closure ⟨x, y, rfl⟩)
        have hq : QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) = (1 : H ⧸ K) :=
          (QuotientGroup.eq_one_iff _).mpr hc
        calc QuotientGroup.mk x * QuotientGroup.mk y
            = QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) * (QuotientGroup.mk y * QuotientGroup.mk x) := by
                simp only [← QuotientGroup.mk_mul]; congr 1; group
          _ = QuotientGroup.mk y * QuotientGroup.mk x := by rw [hq, one_mul] }
  exact CommGroup.equiv_prod_multiplicative_zmod_of_finite (H ⧸ K)

/-- Elementary arithmetic DAG gate over `ZMod m` (`const`, bit-reading `input`, `add`, `mul`). -/
inductive ModDAGOp (m : Nat) : Type where
  -- Constant residue in `ZMod m`.
  | const (c : ZMod m)
  -- Input bit selector emitting `c0` or `c1` in `ZMod m`.
  | input (i : Nat) (c0 c1 : ZMod m)
  -- Addition modulo `m`.
  | add (u v : Nat)
  -- Multiplication modulo `m`.
  | mul (u v : Nat)
  deriving DecidableEq, Repr

/-- Wire validity predicate for `ModDAGOp m`. -/
def ModDAGOp.valid {m : Nat} (varCount prev : Nat) : ModDAGOp m → Bool
  | .const _ => true
  | .input i _ _ => decide (i < varCount)
  | .add u v => decide (u < prev) && decide (v < prev)
  | .mul u v => decide (u < prev) && decide (v < prev)

/-- Arithmetic DAG circuit over `ZMod m`. -/
structure ModDAGCircuit (m : Nat) where
  -- Number of Boolean input bits.
  varCount : Nat
  -- Topologically ordered arithmetic gates modulo `m`.
  gates : List (ModDAGOp m)
  -- Output gate index.
  output : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a `ModDAGCircuit m`. -/
def ModDAGCircuit.WellFormed {m : Nat} (C : ModDAGCircuit m) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Evaluate one `ModDAGOp m`. -/
def modDAGEvalGate {m : Nat} (x : Word) (acc : List (ZMod m)) : ModDAGOp m → ZMod m
  | .const c => c
  | .input i c0 c1 => if lookup x i then c1 else c0
  | .add u v => acc[u]?.getD 0 + acc[v]?.getD 0
  | .mul u v => acc[u]?.getD 0 * acc[v]?.getD 0

/-- Sequentially evaluate a `List (ModDAGOp m)`. -/
def modDAGEvalGates {m : Nat} (x : Word) : List (ModDAGOp m) → List (ZMod m) → List (ZMod m)
  | [], acc => acc
  | g :: gs, acc => modDAGEvalGates x gs (acc ++ [modDAGEvalGate x acc g])

/-- Evaluate output residue of `ModDAGCircuit m`. -/
def ModDAGCircuit.evalVal {m : Nat} (C : ModDAGCircuit m) (x : Word) : ZMod m :=
  (modDAGEvalGates x C.gates []).getD C.output 0

/-- `Eval_{≠0}(ZMod m)`: accept iff `C.evalVal x ≠ 0`. -/
def ModDAGCircuit.evalNonZero {m : Nat} (C : ModDAGCircuit m) (x : Word) : Bool :=
  decide (C.evalVal x ≠ 0)

/-- `Eval_{=0}(ZMod m)`: accept iff `C.evalVal x = 0`. -/
def ModDAGCircuit.evalZero {m : Nat} (C : ModDAGCircuit m) (x : Word) : Bool :=
  decide (C.evalVal x = 0)

private theorem modDAGEvalGates_len {m : Nat} (x : Word) :
    ∀ (gs : List (ModDAGOp m)) (acc : List (ZMod m)), (modDAGEvalGates x gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | _ :: gs, acc => by rw [modDAGEvalGates, modDAGEvalGates_len x gs]; simp; omega

private theorem modDAGEvalGates_prefix {m : Nat} (x : Word) :
    ∀ (gs : List (ModDAGOp m)) (acc : List (ZMod m)) {i : Nat},
      i < acc.length → getElem? (modDAGEvalGates x gs acc) i = acc[i]?
  | [], _, _, _ => rfl
  | _ :: gs, acc, i, hi => by
      rw [modDAGEvalGates, modDAGEvalGates_prefix x gs _ (by simp; omega), List.getElem?_append_left hi]

private theorem modDAGEvalGates_append {m : Nat} (x : Word) :
    ∀ (gs₁ gs₂ : List (ModDAGOp m)) (acc : List (ZMod m)),
      modDAGEvalGates x (gs₁ ++ gs₂) acc = modDAGEvalGates x gs₂ (modDAGEvalGates x gs₁ acc)
  | [], _, _ => rfl
  | _ :: _, _, _ => by simp only [List.cons_append, modDAGEvalGates, modDAGEvalGates_append]

private theorem modDAGEvalGates_eq_append_of_step {m : Nat} (x : Word) :
    ∀ (acc : List (ZMod m)) (gs : List (ModDAGOp m)) (vals : List (ZMod m)),
      (hlen : gs.length = vals.length) →
      (∀ (j : Nat) (hj : j < gs.length),
        vals[j]'(hlen ▸ hj) = modDAGEvalGate x (acc ++ vals.take j) (gs[j]'hj)) →
      modDAGEvalGates x gs acc = acc ++ vals
  | acc, [], [], _, _ => by simp [modDAGEvalGates]
  | acc, [], _ :: _, h, _ => by simp at h
  | acc, _ :: _, [], h, _ => by simp at h
  | acc, g :: gs, v :: vals, hlen, hstep => by
      have h0 := hstep 0 (Nat.zero_lt_succ _)
      simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
      rw [modDAGEvalGates, ← h0]
      have hrec := modDAGEvalGates_eq_append_of_step x (acc ++ [v]) gs vals
        (by simpa using hlen) (fun j hj => by
          have hj' := hstep (j + 1) (Nat.succ_lt_succ hj)
          rw [List.take_succ_cons, show v :: vals.take j = [v] ++ vals.take j from rfl,
            ← List.append_assoc] at hj'
          exact hj')
      simpa [List.append_assoc] using hrec

private def ut3GateToMod5Fixed (m base : Nat) : MonoidGateOp (UT3 (ZMod m)) → List (ModDAGOp m)
  | .const a => [.const a.a, .const a.b, .const 0, .const 0, .const a.c]
  | .input i a b => [.input i a.a b.a, .input i a.b b.b, .const 0, .const 0, .input i a.c b.c]
  | .mul u v =>
      [ .add (5 * u) (5 * v),
        .add (5 * u + 1) (5 * v + 1),
        .mul (5 * u) (5 * v + 1),
        .add (5 * u + 4) (5 * v + 4),
        .add (base + 3) (base + 2) ]

private theorem ut3GateToMod5Fixed_len (m base : Nat) (g : MonoidGateOp (UT3 (ZMod m))) :
    (ut3GateToMod5Fixed m base g).length = 5 := by cases g <;> simp [ut3GateToMod5Fixed]

private theorem ut3GateToMod5Fixed_step (m n vc : Nat) (x : Word)
    (g : MonoidGateOp (UT3 (ZMod m))) (hv : g.valid vc n = true)
    (accMod : List (ZMod m)) (accM : List (UT3 (ZMod m)))
    (hmod_len : accMod.length = 5 * n) (_hm_len : accM.length = n)
    (h_agree : ∀ t < n, ∃ val : UT3 (ZMod m),
      accM[t]? = some val ∧ accMod[5 * t]? = some val.a ∧
      accMod[5 * t + 1]? = some val.b ∧ accMod[5 * t + 4]? = some val.c) :
    ∃ trList : List (ZMod m), trList.length = 5 ∧
      modDAGEvalGates x (ut3GateToMod5Fixed m (5 * n) g) accMod = accMod ++ trList ∧
      trList[0]? = some (monoidEvalGate x accM g).a ∧
      trList[1]? = some (monoidEvalGate x accM g).b ∧
      trList[4]? = some (monoidEvalGate x accM g).c := by
  cases g with
  | const a =>
      have hstep : ∀ (j : Nat) (hj : j < 5), [a.a, a.b, 0, 0, a.c][j] = modDAGEvalGate x
          (accMod ++ [a.a, a.b, 0, 0, a.c].take j)
          (getElem (ut3GateToMod5Fixed m (5 * n) (.const a)) j (by rw [ut3GateToMod5Fixed_len]; exact hj)) :=
        fun j hj => by interval_cases j <;> simp [ut3GateToMod5Fixed, modDAGEvalGate]
      exact ⟨[a.a, a.b, 0, 0, a.c], rfl, modDAGEvalGates_eq_append_of_step x accMod _ _ rfl hstep, rfl, rfl, rfl⟩
  | input idx a b =>
      let tr := [if lookup x idx then b.a else a.a, if lookup x idx then b.b else a.b, 0, 0,
        if lookup x idx then b.c else a.c]
      have hstep : ∀ (j : Nat) (hj : j < 5), tr[j] = modDAGEvalGate x (accMod ++ tr.take j)
          (getElem (ut3GateToMod5Fixed m (5 * n) (.input idx a b)) j
            (by rw [ut3GateToMod5Fixed_len]; exact hj)) :=
        fun j hj => by interval_cases j <;> simp [tr, ut3GateToMod5Fixed, modDAGEvalGate]
      refine ⟨tr, rfl, modDAGEvalGates_eq_append_of_step x accMod _ tr rfl hstep, ?_, ?_, ?_⟩
      all_goals cases hlu : lookup x idx <;> simp [tr, monoidEvalGate, hlu]
  | mul u v =>
      simp only [MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨valU, hmU, ha12U, ha23U, ha13U⟩ := h_agree u hv.1
      obtain ⟨valV, hmV, ha12V, ha23V, ha13V⟩ := h_agree v hv.2
      let tr : List (ZMod m) :=
        [valU.a + valV.a, valU.b + valV.b, valU.a * valV.b, valU.c + valV.c, valU.c + valV.c + valU.a * valV.b]
      have heval : monoidEvalGate x accM (.mul u v) = valU * valV := by
        simp only [monoidEvalGate, hmU, hmV, Option.getD_some]
      have hArg (w : Nat) (hw : w < 5 * n) (val : ZMod m) (ha : accMod[w]? = some val) (l : List (ZMod m)) :
          (accMod ++ l).getD w 0 = val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ha]; rfl
      have hR2 : (accMod ++ tr.take 4).getD (5 * n + 2) 0 = valU.a * valV.b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmod_len, Nat.add_sub_cancel_left]; rfl
      have hR3 : (accMod ++ tr.take 4).getD (5 * n + 3) 0 = valU.c + valV.c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmod_len, Nat.add_sub_cancel_left]; rfl
      refine ⟨tr, rfl, modDAGEvalGates_eq_append_of_step x accMod _ tr rfl fun j hj => ?_,
        by rw [heval]; rfl, by rw [heval]; rfl, by rw [heval]; rfl⟩
      rw [ut3GateToMod5Fixed_len] at hj
      interval_cases j <;> simp only [tr, ut3GateToMod5Fixed, modDAGEvalGate, List.getElem_cons_zero,
        List.getElem_cons_succ, ← List.getD_eq_getElem?_getD]
      · rw [hArg _ (by omega) _ ha12U, hArg _ (by omega) _ ha12V]
      · rw [hArg _ (by omega) _ ha23U, hArg _ (by omega) _ ha23V]
      · rw [hArg _ (by omega) _ ha12U, hArg _ (by omega) _ ha23V]
      · rw [hArg _ (by omega) _ ha13U, hArg _ (by omega) _ ha13V]
      · rw [hR3, hR2]

/-- **Heisenberg `UT3 (ZMod p)` Linear-Size Compilation to `ModDAGCircuit p` (`BMPT '97`):**
Every well-formed `MonoidCircuit (UT3 (ZMod m))` compiles linearly into three parallel
`ModDAGCircuit m` coordinates `(a, b, c)` using `5` arithmetic gates per monoid gate
(yielding exact `MOD_pL` evaluation when `m = p` is prime). -/
theorem ut3_monoidCircuit_to_modDAG (m : Nat) (C : MonoidCircuit (UT3 (ZMod m)))
    (hC : C.WellFormed) :
    ∃ (C12 C23 C13 : ModDAGCircuit m),
      C12.WellFormed ∧ C23.WellFormed ∧ C13.WellFormed ∧
      C12.varCount = C.varCount ∧ C23.varCount = C.varCount ∧ C13.varCount = C.varCount ∧
      C12.gates.length = 5 * C.gates.length ∧
      C23.gates.length = 5 * C.gates.length ∧
      C13.gates.length = 5 * C.gates.length ∧
      ∀ x : Word, C.evalVal x = ⟨C12.evalVal x, C23.evalVal x, C13.evalVal x⟩ := by
  let gs : List (ModDAGOp m) := (List.range C.gates.length).flatMap fun k =>
    ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))
  have hgs_len : gs.length = 5 * C.gates.length := by
    dsimp only [gs]
    rw [range_flatMap_len _ 5 (fun _ => ut3GateToMod5Fixed_len m _ _), mul_comm]
  have hgs_wf : ∀ idx : Fin gs.length, (gs[idx.val]).valid C.varCount idx.val = true := fun ⟨idx, hidx⟩ => by
    dsimp only [gs] at hidx ⊢
    rw [range_flatMap_getElem _ 5 (fun _ => ut3GateToMod5Fixed_len m _ _) (by decide)]
    have hk : idx / 5 < C.gates.length := by
      have h1 : idx < C.gates.length * 5 := by rw [← mul_comm 5, ← hgs_len]; exact hidx
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hm : idx % 5 < 5 := Nat.mod_lt idx (by decide)
    have hsplit : 5 * (idx / 5) + idx % 5 = idx := by omega
    have hv := hC.2 ⟨idx / 5, hk⟩
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    have hfin : ∀ jj : Fin 5, (getElem (ut3GateToMod5Fixed m (5 * (idx / 5)) C.gates[idx / 5]) jj.val (by
        rw [ut3GateToMod5Fixed_len]; exact jj.isLt)).valid C.varCount (5 * (idx / 5) + jj.val) = true := by
      cases hg : C.gates[idx / 5] with
      | const _ => intro jj; fin_cases jj <;> simp [ut3GateToMod5Fixed, ModDAGOp.valid]
      | input _ _ _ =>
          simp only [hg, MonoidGateOp.valid, decide_eq_true_eq] at hv
          intro jj; fin_cases jj <;> simp [ut3GateToMod5Fixed, ModDAGOp.valid, hv]
      | mul _ _ =>
          simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
          intro jj; fin_cases jj <;> simp [ut3GateToMod5Fixed, ModDAGOp.valid] <;> omega
    simpa [hsplit] using hfin ⟨idx % 5, hm⟩
  let C12 : ModDAGCircuit m := { varCount := C.varCount, gates := gs, output := 5 * C.output }
  let C23 : ModDAGCircuit m := { varCount := C.varCount, gates := gs, output := 5 * C.output + 1 }
  let C13 : ModDAGCircuit m := { varCount := C.varCount, gates := gs, output := 5 * C.output + 4 }
  refine ⟨C12, C23, C13, ⟨?_, hgs_wf⟩, ⟨?_, hgs_wf⟩, ⟨?_, hgs_wf⟩, rfl, rfl, rfl,
    hgs_len, hgs_len, hgs_len, fun x => ?_⟩
  · have hout := hC.1; change 5 * C.output < gs.length; rw [hgs_len]; omega
  · have hout := hC.1; change 5 * C.output + 1 < gs.length; rw [hgs_len]; omega
  · have hout := hC.1; change 5 * C.output + 4 < gs.length; rw [hgs_len]; omega
  · have hpref : ∀ n ≤ C.gates.length,
        let prefG := (List.range n).flatMap fun k =>
          ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))
        let prefM := C.gates.take n
        (modDAGEvalGates x prefG []).length = 5 * n ∧
        (monoidEvalGates x prefM []).length = n ∧
        ∀ t < n, ∃ val : UT3 (ZMod m),
          getElem? (monoidEvalGates x prefM []) t = some val ∧
          getElem? (modDAGEvalGates x prefG []) (5 * t) = some val.a ∧
          getElem? (modDAGEvalGates x prefG []) (5 * t + 1) = some val.b ∧
          getElem? (modDAGEvalGates x prefG []) (5 * t + 4) = some val.c := by
      intro n hn; induction n with
      | zero =>
          simp only [List.range_zero, List.flatMap_nil, List.take_zero, modDAGEvalGates,
            monoidEvalGates, List.length_nil, mul_zero]
          exact ⟨trivial, trivial, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
      | succ n ih =>
          obtain ⟨hmod_len, hm_len, h_agree⟩ := ih (Nat.le_of_lt hn)
          have htake : C.gates.take (n + 1) = C.gates.take n ++ [C.gates[n]] :=
            list_take_succ C.gates hn
          have hrange : (List.range (n + 1)).flatMap (fun k =>
              ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))) =
              ((List.range n).flatMap fun k => ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))) ++
                ut3GateToMod5Fixed m (5 * n) C.gates[n] := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              List.getElem?_eq_getElem hn, Option.getD_some]
          have hstepMod : modDAGEvalGates x ((List.range (n + 1)).flatMap fun k =>
              ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))) [] =
              modDAGEvalGates x (ut3GateToMod5Fixed m (5 * n) C.gates[n])
                (modDAGEvalGates x ((List.range n).flatMap fun k =>
                  ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))) []) := by
            rw [hrange, modDAGEvalGates_append]
          have hstepM : monoidEvalGates x (C.gates.take (n + 1)) [] = monoidEvalGates x (C.gates.take n) [] ++
              [monoidEvalGate x (monoidEvalGates x (C.gates.take n) []) C.gates[n]] := by
            rw [htake, monoidEvalGates_append, monoidEvalGates, monoidEvalGates]
          set accMod := modDAGEvalGates x ((List.range n).flatMap fun k =>
            ut3GateToMod5Fixed m (5 * k) (C.gates[k]?.getD (.const 1))) []
          set accM := monoidEvalGates x (C.gates.take n) []
          let stepVal := monoidEvalGate x accM C.gates[n]
          obtain ⟨trace, htr_len, hstep_trace, hta, htb, htc⟩ := ut3GateToMod5Fixed_step m n C.varCount x
            C.gates[n] (hC.2 ⟨n, hn⟩) accMod accM hmod_len hm_len h_agree
          refine ⟨by rw [hstepMod, hstep_trace, List.length_append, hmod_len, htr_len]; ring,
            by rw [hstepM, List.length_append, List.length_singleton, hm_len], fun t ht => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htn | rfl
          · obtain ⟨val, hm, h12, h23, h13⟩ := h_agree t htn
            refine ⟨val, ?_, ?_, ?_, ?_⟩
            · rw [hstepM, List.getElem?_append_left (by omega)]; exact hm
            · rw [hstepMod, hstep_trace, List.getElem?_append_left (by omega)]; exact h12
            · rw [hstepMod, hstep_trace, List.getElem?_append_left (by omega)]; exact h23
            · rw [hstepMod, hstep_trace, List.getElem?_append_left (by omega)]; exact h13
          · refine ⟨stepVal, ?_, ?_, ?_, ?_⟩
            · rw [hstepM, List.getElem?_append_right (by omega), hm_len, Nat.sub_self,
                List.getElem?_cons_zero]
            · rw [hstepMod, hstep_trace, List.getElem?_append_right (by omega), hmod_len,
                Nat.sub_self]; exact hta
            · rw [hstepMod, hstep_trace, List.getElem?_append_right (by omega), hmod_len,
                Nat.add_sub_cancel_left]; exact htb
            · rw [hstepMod, hstep_trace, List.getElem?_append_right (by omega), hmod_len,
                Nat.add_sub_cancel_left]; exact htc
    obtain ⟨_, _, hall⟩ := hpref C.gates.length (le_refl _)
    rw [List.take_length] at hall
    obtain ⟨val, hm, h12, h23, h13⟩ := hall C.output hC.1
    dsimp only [MonoidCircuit.evalVal, ModDAGCircuit.evalVal, C12, C23, C13]
    simp only [List.getD_eq_getElem?_getD]
    rw [hm, h12, h23, h13]
    cases val; rfl

/-- **`BMPT '97` `MOD_pL` vs `co-MOD_qL` Regime (`bmpt97_modpL_vs_coModqL_regime`):**
1. Relative to any `GapLClass` `G`, `InModpL G p` is closed under Boolean complementation and
   intersection (`MOD_p L = co-MOD_p L`) via Fermat normalization `1 - f^{p-1}`.
2. For composite `q = 6`, zero divisors break Fermat normalization and product closure
   (`zmod6_zero_divisor_witness`). -/
theorem bmpt97_modpL_vs_coModqL_regime {I : Type*} (G : GapLClass I) :
    (∀ (p : Nat) [Fact p.Prime] {L₁ L₂ : I → Prop},
      InModpL G p L₁ → InModpL G p L₂ →
      InModpL G p (fun x => ¬ L₁ x) ∧ InModpL G p (fun x => L₁ x ∧ L₂ x)) ∧
    (∀ (p : Nat) [Fact p.Prime] (a : ZMod p), a ^ (p - 1) = if a = 0 then 0 else 1) ∧
    ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) :=
  ⟨fun p _ _ _ h1 h2 => ⟨modpL_compl G p h1, modpL_inter G p h1 h2⟩,
   fun p hp a => by
     by_cases ha : a = 0
     · rw [ha, zero_pow (by have := hp.out.two_le; omega)]; simp
     · rw [ZMod.pow_card_sub_one_eq_one ha]; simp [ha],
   zmod6_zero_divisor_witness⟩

/-- Bidirectional semantic reduction from any `MonoidCircuit U1Elem` to `BCDRT89.InputGraph`
directed reachability (`InNL`). -/
def u1CircuitToInputGraph (C : MonoidCircuit U1Elem) : InputGraph C.varCount where
  numVerts := C.gates.length + 2
  verts_pos := by omega
  src := ⟨0, by omega⟩
  dst := ⟨C.gates.length + 1, by omega⟩
  edgeLit := fun u v =>
    if u.val = 0 then
      if v.val = C.output + 1 then .const true else .const false
    else if h2 : 1 ≤ u.val ∧ u.val ≤ C.gates.length then
      let g := C.gates[u.val - 1]'(by omega)
      if v.val = C.gates.length + 1 then
        match g with
        | .const .zero => .const true
        | .const .id => .const false
        | .input idx onF onT =>
            match onF, onT with
            | .zero, .zero => .const true
            | .zero, .id => if hidx : idx < C.varCount then .lit ⟨idx, hidx⟩ false else .const false
            | .id, .zero => if hidx : idx < C.varCount then .lit ⟨idx, hidx⟩ true else .const false
            | .id, .id => .const false
        | .mul _ _ => .const false
      else if 1 ≤ v.val ∧ v.val ≤ C.gates.length then
        match g with
        | .mul l r => if v.val = l + 1 ∨ v.val = r + 1 then .const true else .const false
        | _ => .const false
      else .const false
    else .const false

private theorem u1_mul_eq_zero_iff (a b : U1Elem) :
    a * b = U1Elem.zero ↔ a = U1Elem.zero ∨ b = U1Elem.zero := by
  cases a <;> cases b <;> decide

private theorem inputGraph_reachWithin_step {n : Nat} (G : InputGraph n) (x : Fin n → Bool)
    (k : Nat) (u v w : Fin G.numVerts)
    (h1 : G.reachWithin x k u v = true) (h2 : evalBase x (G.edgeLit v w) = true) :
    G.reachWithin x (k + 1) u w = true := by
  simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨v, List.mem_finRange v, h1, h2⟩

private theorem u1Graph_edge_const (C : MonoidCircuit U1Elem) (x : Fin C.varCount → Bool)
    {k : Nat} (hk : k < C.gates.length) {c : U1Elem} (hg : C.gates[k] = .const c)
    (z : Fin (u1CircuitToInputGraph C).numVerts) :
    evalBase x ((u1CircuitToInputGraph C).edgeLit ⟨k + 1, by simp [u1CircuitToInputGraph]; omega⟩ z) =
        true ↔
      z = ⟨C.gates.length + 1, by simp [u1CircuitToInputGraph]⟩ ∧ c = .zero := by
  dsimp only [u1CircuitToInputGraph]
  have h2 : 1 ≤ k + 1 ∧ k + 1 ≤ C.gates.length := ⟨Nat.succ_pos k, hk⟩
  rw [dite_eq_left_of_eq_true (eq_true h2)]
  simp only [Nat.succ_ne_zero k, ↓reduceIte, Nat.add_sub_cancel, hg]
  by_cases hzd : z.val = C.gates.length + 1
  · simp only [hzd, ↓reduceIte]; cases c
    · simp [evalBase, show (U1Elem.id = U1Elem.zero) ↔ False by decide]
    · simp [evalBase]; exact Fin.ext hzd
  · simp only [hzd, ↓reduceIte]
    constructor
    · intro hev; split_ifs at hev <;> simp [evalBase] at hev
    · rintro ⟨rfl, _⟩; exact absurd rfl hzd

private theorem u1Graph_edge_input (C : MonoidCircuit U1Elem) (xw : Word) (hxw : xw.length = C.varCount)
    {k idx : Nat} (hk : k < C.gates.length) (hidx : idx < C.varCount) {onF onT : U1Elem}
    (hg : C.gates[k] = .input idx onF onT) (z : Fin (u1CircuitToInputGraph C).numVerts) :
    evalBase (listToInput xw hxw) ((u1CircuitToInputGraph C).edgeLit
        ⟨k + 1, by simp [u1CircuitToInputGraph]; omega⟩ z) = true ↔
      z = ⟨C.gates.length + 1, by simp [u1CircuitToInputGraph]⟩ ∧
        (if lookup xw idx then onT else onF) = .zero := by
  have hbit : lookup xw idx = (listToInput xw hxw) ⟨idx, hidx⟩ := by
    simp [lookup, listToInput, List.getElem?_eq_getElem (by omega : idx < xw.length)]
  dsimp only [u1CircuitToInputGraph]
  have h2 : 1 ≤ k + 1 ∧ k + 1 ≤ C.gates.length := ⟨Nat.succ_pos k, hk⟩
  rw [dite_eq_left_of_eq_true (eq_true h2)]
  simp only [Nat.succ_ne_zero k, ↓reduceIte, Nat.add_sub_cancel, hg]
  by_cases hzd : z.val = C.gates.length + 1
  · simp only [hzd, ↓reduceIte, hbit]
    have hneq : (U1Elem.id = U1Elem.zero) ↔ False := by decide
    have hz_eq : z = ⟨C.gates.length + 1, by simp [u1CircuitToInputGraph]⟩ := Fin.ext hzd
    cases onF <;> cases onT <;> cases hbool : listToInput xw hxw ⟨idx, hidx⟩ <;>
      simp [evalBase, hidx, hneq, hbool, hz_eq] <;> exact Fin.ext rfl
  · simp only [hzd, ↓reduceIte]
    constructor
    · intro hev; split_ifs at hev <;> simp [evalBase] at hev
    · rintro ⟨rfl, _⟩; exact absurd rfl hzd

private theorem u1Graph_edge_mul (C : MonoidCircuit U1Elem) (x : Fin C.varCount → Bool)
    {k u v : Nat} (hk : k < C.gates.length) (hu : u < k) (hv : v < k)
    (hg : C.gates[k] = .mul u v) (z : Fin (u1CircuitToInputGraph C).numVerts) :
    evalBase x ((u1CircuitToInputGraph C).edgeLit ⟨k + 1, by simp [u1CircuitToInputGraph]; omega⟩ z) =
        true ↔
      z = ⟨u + 1, by simp [u1CircuitToInputGraph]; omega⟩ ∨
        z = ⟨v + 1, by simp [u1CircuitToInputGraph]; omega⟩ := by
  have hzlt : z.val < C.gates.length + 2 := z.isLt
  dsimp only [u1CircuitToInputGraph]
  have h2 : 1 ≤ k + 1 ∧ k + 1 ≤ C.gates.length := ⟨Nat.succ_pos k, hk⟩
  rw [dite_eq_left_of_eq_true (eq_true h2)]
  simp only [Nat.succ_ne_zero k, ↓reduceIte, Nat.add_sub_cancel, hg]
  by_cases hzd : z.val = C.gates.length + 1
  · simp only [hzd, ↓reduceIte, evalBase, Bool.false_eq_true, false_iff]
    intro h; rcases h with h | h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> omega
  · simp only [hzd, ↓reduceIte]
    split_ifs with hz1 hlr
    · simp only [evalBase]
      exact ⟨fun _ => hlr.imp Fin.ext Fin.ext, fun _ => trivial⟩
    · simp only [evalBase, Bool.false_eq_true, false_iff]
      rintro (rfl | rfl) <;> exact hlr (by simp)
    · simp only [evalBase, Bool.false_eq_true, false_iff]
      intro h; rcases h with h | h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> omega

private theorem u1CircuitToInputGraph_reach_bound (C : MonoidCircuit U1Elem) (hC : C.WellFormed)
    (xw : Word) (hxw : xw.length = C.varCount) (k : Nat) (hk : k < C.gates.length) :
    (monoidEvalGates xw C.gates []).getD k 1 = U1Elem.zero →
      (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) (k + 1)
        ⟨k + 1, by simp [u1CircuitToInputGraph]; omega⟩
        ⟨C.gates.length + 1, by simp [u1CircuitToInputGraph]⟩ = true := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hz
      have hgate := monoidCircuit_gate_eq C hC xw hk
      have hval_k : (monoidEvalGates xw C.gates []).getD k 1 =
          monoidEvalGate xw (monoidEvalGates xw C.gates []) C.gates[k] := by
        rw [List.getD_eq_getElem?_getD, hgate]; rfl
      have hwi := hC.2 ⟨k, hk⟩
      rw [hval_k] at hz
      cases hg : C.gates[k] with
      | const c =>
          rw [hg] at hz
          exact (u1CircuitToInputGraph C).reachWithin_mono _ (by omega : 1 ≤ k + 1) _ _
            (inputGraph_reachWithin_step _ _ 0 _ _ _ (by simp [InputGraph.reachWithin])
              ((u1Graph_edge_const C _ hk hg _).mpr ⟨rfl, hz⟩))
      | input idx onF onT =>
          rw [hg] at hz; simp only [hg, MonoidGateOp.valid, decide_eq_true_eq] at hwi
          exact (u1CircuitToInputGraph C).reachWithin_mono _ (by omega : 1 ≤ k + 1) _ _
            (inputGraph_reachWithin_step _ _ 0 _ _ _ (by simp [InputGraph.reachWithin])
              ((u1Graph_edge_input C xw hxw hk hwi hg _).mpr ⟨rfl, hz⟩))
      | mul u v =>
          rw [hg] at hz; simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hwi
          obtain ⟨hu, hv⟩ := hwi; dsimp only [monoidEvalGate] at hz
          simp only [← List.getD_eq_getElem?_getD] at hz
          rcases (u1_mul_eq_zero_iff _ _).mp hz with hzu | hzv
          · exact (u1CircuitToInputGraph C).reachWithin_mono _ (by omega : 1 + (u + 1) ≤ k + 1) _ _
              ((u1CircuitToInputGraph C).reachWithin_trans _ 1 (u + 1) _ _ _
                (inputGraph_reachWithin_step _ _ 0 _ _ _ (by simp [InputGraph.reachWithin])
                  ((u1Graph_edge_mul C _ hk hu hv hg _).mpr (Or.inl rfl)))
                (ih u hu (lt_trans hu hk) hzu))
          · exact (u1CircuitToInputGraph C).reachWithin_mono _ (by omega : 1 + (v + 1) ≤ k + 1) _ _
              ((u1CircuitToInputGraph C).reachWithin_trans _ 1 (v + 1) _ _ _
                (inputGraph_reachWithin_step _ _ 0 _ _ _ (by simp [InputGraph.reachWithin])
                  ((u1Graph_edge_mul C _ hk hu hv hg _).mpr (Or.inr rfl)))
                (ih v hv (lt_trans hv hk) hzv))

private theorem u1CircuitToInputGraph_gate_iff (C : MonoidCircuit U1Elem) (hC : C.WellFormed)
    (xw : Word) (hxw : xw.length = C.varCount) (k : Nat) (hk : k < C.gates.length) :
    (monoidEvalGates xw C.gates []).getD k 1 = U1Elem.zero ↔
      ∃ m : Nat,
        (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) m
          ⟨k + 1, by simp [u1CircuitToInputGraph]; omega⟩
          ⟨C.gates.length + 1, by simp [u1CircuitToInputGraph]⟩ = true := by
  refine ⟨fun hz => ⟨k + 1, u1CircuitToInputGraph_reach_bound C hC xw hxw k hk hz⟩, ?_⟩
  rintro ⟨m, hm⟩
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
      have hgate := monoidCircuit_gate_eq C hC xw hk
      have hval_k : (monoidEvalGates xw C.gates []).getD k 1 =
          monoidEvalGate xw (monoidEvalGates xw C.gates []) C.gates[k] := by
        rw [List.getD_eq_getElem?_getD, hgate]; rfl
      have hwi := hC.2 ⟨k, hk⟩
      have hfirst : ∀ (t : Nat) (u v : Fin (u1CircuitToInputGraph C).numVerts),
          (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) t u v = true →
          u ≠ v → ∃ z : Fin (u1CircuitToInputGraph C).numVerts, ∃ t' : Nat,
            evalBase (listToInput xw hxw) ((u1CircuitToInputGraph C).edgeLit u z) = true ∧
            (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) t' z v = true := by
        intro t; induction t with
        | zero => intro u v h hne; simp [InputGraph.reachWithin] at h; exact absurd h hne
        | succ t iht =>
            intro u v h hne
            obtain ⟨w, h1, h2⟩ := (u1CircuitToInputGraph C).reachWithin_split (listToInput xw hxw)
              1 t u v (by simpa [Nat.add_comm] using h)
            simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq] at h1
            rcases h1 with rfl | ⟨a, _, ha, he⟩ <;> [exact iht u v h2 hne; exact ⟨w, t, ha ▸ he, h2⟩]
      obtain ⟨z, m', hez, hzm⟩ := hfirst m _ _ hm (fun h => by
        have := Fin.val_eq_of_eq h; dsimp [u1CircuitToInputGraph] at this; have := hC.1; omega)
      rw [hval_k]
      cases hg : C.gates[k] with
      | const c =>
          have ⟨_, hc⟩ := (u1Graph_edge_const C _ hk hg z).mp hez
          subst hc; simp [monoidEvalGate]
      | input idx onF onT =>
          simp only [hg, MonoidGateOp.valid, decide_eq_true_eq] at hwi
          exact ((u1Graph_edge_input C xw hxw hk hwi hg z).mp hez).2
      | mul u v =>
          simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hwi
          obtain ⟨hu, hv⟩ := hwi
          dsimp only [monoidEvalGate]
          simp only [← List.getD_eq_getElem?_getD, u1_mul_eq_zero_iff]
          rcases (u1Graph_edge_mul C _ hk hu hv hg z).mp hez with rfl | rfl
          · exact Or.inl (ih u hu (lt_trans hu hk) m' hzm)
          · exact Or.inr (ih v hv (lt_trans hv hk) m' hzm)

/-- **`BMPT '97` `NL` Upper Bound for `U₁` (`bmpt97_u1_eval_in_nl`):**
For every well-formed `C : MonoidCircuit U1Elem` with `C.accept = fun u => decide (u = .zero)`,
`u1CircuitToInputGraph C` has `C.gates.length + 2` vertices and decides `C.eval` identically. -/
theorem bmpt97_u1_eval_in_nl (C : MonoidCircuit U1Elem) (hC : C.WellFormed)
    (hacc : C.accept = fun u => decide (u = U1Elem.zero)) :
    (u1CircuitToInputGraph C).numVerts = C.gates.length + 2 ∧
    ∀ (x : Fin C.varCount → Bool),
      (u1CircuitToInputGraph C).reachWithin x (u1CircuitToInputGraph C).numVerts
        (u1CircuitToInputGraph C).src (u1CircuitToInputGraph C).dst =
        C.eval ((List.finRange C.varCount).map x) := by
  refine ⟨rfl, fun x => ?_⟩
  let xw := (List.finRange C.varCount).map x
  have hxw : xw.length = C.varCount := by simp [xw]
  have hx_eq : listToInput xw hxw = x := by
    ext i; simp [listToInput, xw]
  apply Bool.eq_iff_iff.mpr
  have h0 : C.eval xw = true ↔ C.evalVal xw = U1Elem.zero := by
    simp [MonoidCircuit.eval, hacc]
  rw [h0, MonoidCircuit.evalVal, u1CircuitToInputGraph_gate_iff C hC xw hxw C.output hC.1,
    ← hx_eq]
  constructor
  · intro hreach
    have hsrc : ∀ (a : Fin (u1CircuitToInputGraph C).numVerts),
        evalBase (listToInput xw hxw) ((u1CircuitToInputGraph C).edgeLit
          (u1CircuitToInputGraph C).src a) = true ↔
          a = ⟨C.output + 1, by simp [u1CircuitToInputGraph]; have := hC.1; omega⟩ := by
      intro a
      simp only [u1CircuitToInputGraph, ↓reduceIte, evalBase]
      split_ifs with ha
      · exact iff_of_true rfl (Fin.ext ha)
      · exact ⟨fun h => by contradiction, fun h => ha (congrArg Fin.val h)⟩
    have hsrc0 : ∀ t (v : Fin (u1CircuitToInputGraph C).numVerts),
        (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) t
          (u1CircuitToInputGraph C).src v = true →
        v = (u1CircuitToInputGraph C).src ∨
          ∃ t', (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) t'
            ⟨C.output + 1, by simp [u1CircuitToInputGraph]; have := hC.1; omega⟩ v = true := by
      intro t; induction t with
      | zero => intro v hv; simp [InputGraph.reachWithin] at hv; exact Or.inl hv.symm
      | succ t iht =>
          intro v hv
          simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hv
          rcases hv with hv | ⟨z, _, hrz, hez⟩
          · exact iht v hv
          · rcases iht z hrz with rfl | ⟨t', ht'⟩
            · rw [(hsrc v).mp hez]; exact Or.inr ⟨0, by simp [InputGraph.reachWithin]⟩
            · exact Or.inr ⟨t' + 1, inputGraph_reachWithin_step _ _ t' _ _ _ ht' hez⟩
    rcases hsrc0 _ _ hreach with heq' | ⟨t', ht'⟩
    · exact absurd (Fin.val_eq_of_eq heq') (by simp [u1CircuitToInputGraph])
    · exact ⟨t', ht'⟩
  · rintro ⟨m, hm⟩
    have hz : (monoidEvalGates xw C.gates []).getD C.output 1 = U1Elem.zero :=
      (u1CircuitToInputGraph_gate_iff C hC xw hxw C.output hC.1).mpr ⟨m, hm⟩
    have hstep1 : (u1CircuitToInputGraph C).reachWithin (listToInput xw hxw) 1 (u1CircuitToInputGraph C).src
        ⟨C.output + 1, by simp [u1CircuitToInputGraph]; have := hC.1; omega⟩ = true :=
      inputGraph_reachWithin_step _ _ 0 _ (u1CircuitToInputGraph C).src _
        (by simp [InputGraph.reachWithin]) (by simp only [u1CircuitToInputGraph, ↓reduceIte, evalBase])
    exact (u1CircuitToInputGraph C).reachWithin_mono (listToInput xw hxw)
      (by simp [u1CircuitToInputGraph]; have := hC.1; omega) _ _
      ((u1CircuitToInputGraph C).reachWithin_trans _ 1 (C.output + 1) _ _ _ hstep1
        (u1CircuitToInputGraph_reach_bound C hC xw hxw C.output hC.1 hz))

private def nlStepGates (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat) :
    Nat → List (MonoidGateOp U1Elem) → List (MonoidGateOp U1Elem)
  | 0, gs => gs
  | m + 1, gs =>
      let gs' := nlStepGates V E t v m gs
      let prevSum (w : Nat) : Nat := (t - 1) * V * (1 + V) + w * (1 + V) + V
      let hasEdge := if hvu : v < V ∧ m < V then E ⟨v, hvu.1⟩ ⟨m, hvu.2⟩ else false
      if hasEdge then gs' ++ [.mul (gs'.length - 1) (prevSum m)]
      else gs' ++ [.mul (gs'.length - 1) (gs'.length - 1)]

private def nlRowGates (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat)
    (gs : List (MonoidGateOp U1Elem)) : List (MonoidGateOp U1Elem) :=
  if t = 0 then
    gs ++ List.replicate V (MonoidGateOp.const U1Elem.id) ++
      [MonoidGateOp.const (if v = V - 1 then U1Elem.zero else U1Elem.id)]
  else
    let prevV := (t - 1) * V * (1 + V) + v * (1 + V) + V
    nlStepGates V E t v V (gs ++ [MonoidGateOp.mul prevV prevV])

private def nlLayerGates (V : Nat) (E : Fin V → Fin V → Bool) (t : Nat) :
    Nat → List (MonoidGateOp U1Elem) → List (MonoidGateOp U1Elem)
  | 0, gs => gs
  | m + 1, gs => nlRowGates V E t m (nlLayerGates V E t m gs)

private def nlAllGates (V : Nat) (E : Fin V → Fin V → Bool) :
    Nat → List (MonoidGateOp U1Elem)
  | 0 => nlLayerGates V E 0 V []
  | t + 1 => nlLayerGates V E (t + 1) V (nlAllGates V E t)

private theorem nlStepGates_len (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat) :
    ∀ (m : Nat) (gs : List (MonoidGateOp U1Elem)), (nlStepGates V E t v m gs).length = gs.length + m
  | 0, _ => rfl
  | m + 1, gs => by dsimp only [nlStepGates]; split_ifs <;> simp [nlStepGates_len V E t v m gs] <;> omega

private theorem nlStepGates_prefix (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat) :
    ∀ (m : Nat) (gs : List (MonoidGateOp U1Elem)),
      ∃ suf : List (MonoidGateOp U1Elem), nlStepGates V E t v m gs = gs ++ suf
  | 0, gs => ⟨[], by simp [nlStepGates]⟩
  | m + 1, gs => by
      obtain ⟨s, hs⟩ := nlStepGates_prefix V E t v m gs
      dsimp only [nlStepGates]; split_ifs <;> exact ⟨s ++ [_], by rw [hs, List.append_assoc]⟩

private theorem nlRowGates_len (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat)
    (gs : List (MonoidGateOp U1Elem)) : (nlRowGates V E t v gs).length = gs.length + (1 + V) := by
  dsimp only [nlRowGates]; by_cases ht : t = 0
  · simp only [ht, ↓reduceIte, List.length_append, List.length_replicate, List.length_singleton]; omega
  · simp only [ht, ↓reduceIte]; rw [nlStepGates_len]; simp only [List.length_append, List.length_singleton]; omega

private theorem nlRowGates_prefix (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat)
    (gs : List (MonoidGateOp U1Elem)) : ∃ suf : List (MonoidGateOp U1Elem), nlRowGates V E t v gs = gs ++ suf := by
  dsimp only [nlRowGates]; by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    exact ⟨List.replicate V (.const .id) ++ [.const (if v = V - 1 then .zero else .id)], List.append_assoc _ _ _⟩
  · simp only [ht, ↓reduceIte]
    let pV := (t - 1) * V * (1 + V) + v * (1 + V) + V
    obtain ⟨s, hs⟩ := nlStepGates_prefix V E t v V (gs ++ [.mul pV pV])
    exact ⟨[.mul pV pV] ++ s, by rw [hs, List.append_assoc]⟩

private theorem nlLayerGates_len (V : Nat) (E : Fin V → Fin V → Bool) (t : Nat) :
    ∀ (m : Nat) (gs : List (MonoidGateOp U1Elem)), (nlLayerGates V E t m gs).length = gs.length + m * (1 + V)
  | 0, _ => by simp [nlLayerGates]
  | m + 1, gs => by simp only [nlLayerGates, nlRowGates_len, nlLayerGates_len V E t m gs]; ring

private theorem nlLayerGates_prefix (V : Nat) (E : Fin V → Fin V → Bool) (t : Nat) :
    ∀ (m : Nat) (gs : List (MonoidGateOp U1Elem)),
      ∃ suf : List (MonoidGateOp U1Elem), nlLayerGates V E t m gs = gs ++ suf
  | 0, _ => ⟨[], by simp [nlLayerGates]⟩
  | m + 1, gs => by
      obtain ⟨s1, hs1⟩ := nlLayerGates_prefix V E t m gs
      obtain ⟨s2, hs2⟩ := nlRowGates_prefix V E t m (nlLayerGates V E t m gs)
      exact ⟨s1 ++ s2, by rw [nlLayerGates, hs2, hs1, List.append_assoc]⟩

private theorem nlAllGates_len (V : Nat) (E : Fin V → Fin V → Bool) :
    ∀ t : Nat, (nlAllGates V E t).length = (t + 1) * V * (1 + V)
  | 0 => by simp [nlAllGates, nlLayerGates_len]
  | t + 1 => by simp only [nlAllGates, nlLayerGates_len, nlAllGates_len V E t]; ring

private theorem nlAllGates_prefix (V : Nat) (E : Fin V → Fin V → Bool) :
    ∀ {t1 t2 : Nat}, t1 ≤ t2 →
      ∃ suf : List (MonoidGateOp U1Elem), nlAllGates V E t2 = nlAllGates V E t1 ++ suf
  | _, _, h => by
      induction h with
      | refl => exact ⟨[], by simp⟩
      | @step k _ ih =>
          obtain ⟨s1, hs1⟩ := ih; obtain ⟨s2, hs2⟩ := nlLayerGates_prefix V E (k + 1) V (nlAllGates V E k)
          exact ⟨s1 ++ s2, by rw [nlAllGates, hs2, hs1, List.append_assoc]⟩

private theorem nlStepGates_valid (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat)
    (hv : v < V) (ht : 1 ≤ t) :
    ∀ (m : Nat) (g0 : List (MonoidGateOp U1Elem)),
      m ≤ V → (t * V + v) * (1 + V) < g0.length →
      (∀ i (hi : i < g0.length), g0[i].valid 0 i = true) →
      ∀ i (hi : i < (nlStepGates V E t v m g0).length),
        (getElem (nlStepGates V E t v m g0) i hi).valid 0 i = true
  | 0, g0, _, _, hg0 => by simpa [nlStepGates] using hg0
  | m + 1, g0, hm, hlen, hg0 => by
      have ih := nlStepGates_valid V E t v hv ht m g0 (by omega) hlen hg0
      set gs' := nlStepGates V E t v m g0
      have hpos : 0 < gs'.length := by rw [nlStepGates_len]; omega
      have h_app : ∀ (g : MonoidGateOp U1Elem), g.valid 0 gs'.length = true →
          ∀ i (hi : i < (gs' ++ [g]).length), (getElem (gs' ++ [g]) i hi).valid 0 i = true := fun g hg i hi => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases h1 : i < gs'.length
        · rw [List.getElem_append_left h1]; exact ih i h1
        · have heq : i = gs'.length := by omega
          subst heq; simpa using hg
      have hedge : (if hvu : v < V ∧ m < V then E ⟨v, hvu.1⟩ ⟨m, hvu.2⟩ else false) =
          E ⟨v, hv⟩ ⟨m, by omega⟩ := dite_eq_left_of_eq_true (eq_true ⟨hv, by omega⟩)
      have hlt1 : gs'.length - 1 < gs'.length := Nat.sub_lt hpos Nat.zero_lt_one
      dsimp only [nlStepGates]
      rw [hedge]
      split_ifs
      · refine h_app _ ?_
        have hprev : (t - 1) * V * (1 + V) + m * (1 + V) + V < gs'.length := by
          have htV : (t - 1) * V + V = t * V := by rw [← Nat.succ_mul]; congr 1; omega
          have h1 : (t - 1) * V * (1 + V) + m * (1 + V) + V < (t * V + v) * (1 + V) := by
            rw [← htV]; nlinarith
          have hgs : gs'.length = g0.length + m := nlStepGates_len V E t v m g0
          omega
        rw [MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hlt1, hprev⟩
      · refine h_app _ ?_
        rw [MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt1, hlt1⟩

private theorem nlRowGates_valid (V : Nat) (E : Fin V → Fin V → Bool) (t v : Nat)
    (hv : v < V) (gs : List (MonoidGateOp U1Elem))
    (hglen : gs.length = (t * V + v) * (1 + V))
    (hgs : ∀ i (hi : i < gs.length), gs[i].valid 0 i = true) :
    ∀ i (hi : i < (nlRowGates V E t v gs).length),
      (getElem (nlRowGates V E t v gs) i hi).valid 0 i = true := by
  dsimp only [nlRowGates]
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    intro i hi
    rw [getElem_congr_list (List.append_assoc gs _ _)]
    by_cases h1 : i < gs.length
    · rw [List.getElem_append_left h1]; exact hgs i h1
    · rw [List.getElem_append_right (Nat.not_lt.mp h1)]
      by_cases hr : i - gs.length < V
      · rw [List.getElem_append_left (by simp [hr]), List.getElem_replicate]; rfl
      · have hi' : i < gs.length + (V + 1) := by
          simp only [List.length_append, List.length_replicate, List.length_singleton] at hi; omega
        have heq : i - gs.length = V := by omega
        rw [List.getElem_append_right (by simp only [List.length_replicate]; exact Nat.not_lt.mp hr)]
        simp [heq, MonoidGateOp.valid]
  · simp only [ht, ↓reduceIte]
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    have htV : (t - 1) * V + V = t * V := by rw [← Nat.succ_mul]; congr 1; omega
    have hprev_v : (t - 1) * V * (1 + V) + v * (1 + V) + V < gs.length := by
      rw [hglen, ← htV]; nlinarith
    apply nlStepGates_valid V E t v hv ht1 V _ (le_refl V) (by simp [List.length_append, hglen])
    intro i hi
    by_cases h1 : i < gs.length
    · rw [List.getElem_append_left h1]; exact hgs i h1
    · have hi' : i < gs.length + 1 := by simpa using hi
      have heq : i = gs.length := by omega
      subst heq; simp [MonoidGateOp.valid, hprev_v]

private theorem nlLayerGates_valid (V : Nat) (E : Fin V → Fin V → Bool) (t : Nat) :
    ∀ (m : Nat), m ≤ V → ∀ (gs : List (MonoidGateOp U1Elem)),
      gs.length = (t * V) * (1 + V) →
      (∀ i (hi : i < gs.length), gs[i].valid 0 i = true) →
      ∀ i (hi : i < (nlLayerGates V E t m gs).length),
        (getElem (nlLayerGates V E t m gs) i hi).valid 0 i = true
  | 0, _, gs, _, hgs => by simpa [nlLayerGates] using hgs
  | m + 1, hm, gs, hglen, hgs => by
      simp only [nlLayerGates]
      apply nlRowGates_valid V E t m (by omega)
      · rw [nlLayerGates_len, hglen]; ring
      · exact nlLayerGates_valid V E t m (by omega) gs hglen hgs

private theorem nlAllGates_valid (V : Nat) (E : Fin V → Fin V → Bool) :
    ∀ (t : Nat) (i : Nat) (hi : i < (nlAllGates V E t).length),
      (getElem (nlAllGates V E t) i hi).valid 0 i = true
  | 0 => nlLayerGates_valid V E 0 V (le_refl V) [] (by simp) (fun _ hi => absurd hi (by simp))
  | t + 1 => nlLayerGates_valid V E (t + 1) V (le_refl V) (nlAllGates V E t)
      (nlAllGates_len V E t) (nlAllGates_valid V E t)

private theorem nlLayerGates_split (V : Nat) (E : Fin V → Fin V → Bool) (t : Nat) :
    ∀ (k a : Nat) (gs : List (MonoidGateOp U1Elem)),
      ∃ s, nlLayerGates V E t (a + k) gs = nlLayerGates V E t a gs ++ s
  | 0, a, gs => ⟨[], by simp⟩
  | k + 1, a, gs => by
      obtain ⟨s1, hs1⟩ := nlLayerGates_split V E t k a gs
      obtain ⟨s2, hs2⟩ := nlRowGates_prefix V E t (a + k) (nlLayerGates V E t (a + k) gs)
      exact ⟨s1 ++ s2, by rw [← Nat.add_assoc, nlLayerGates, hs2, hs1, List.append_assoc]⟩

private theorem nlAllGates_eval_zero_iff (V : Nat) (hV : 1 ≤ V) (E : Fin V → Fin V → Bool)
    (tTot : Nat) :
    ∀ (t : Nat) (_ht : t ≤ tTot) (v : Nat) (hv : v < V),
      (monoidEvalGates [] (nlAllGates V E tTot) []).getD ((t * V + v) * (1 + V) + V) 1 =
          U1Elem.zero ↔
        ReachIn V E t ⟨v, hv⟩ ⟨V - 1, by omega⟩ := by
  have htake_eq : ∀ (n idx : Nat), idx < n → n < (nlAllGates V E tTot).length →
      getElem? (monoidEvalGates [] ((nlAllGates V E tTot).take n) []) idx =
        getElem? (monoidEvalGates [] (nlAllGates V E tTot) []) idx := fun n idx h1 h2 => by
    have hs1 : nlAllGates V E tTot =
        (nlAllGates V E tTot).take n ++ (nlAllGates V E tTot).drop n :=
      (List.take_append_drop _ _).symm
    conv_rhs => rw [hs1, monoidEvalGates_append]
    exact (monoidEvalGates_prefix [] ((nlAllGates V E tTot).drop n) _
      (by rw [monoidEvalGates_len, List.length_nil, Nat.zero_add,
        List.length_take_of_le (Nat.le_of_lt h2)]; exact h1)).symm
  intro t; induction t with
  | zero =>
      intro ht v hv
      have hi_len : (0 * V + v) * (1 + V) + V < (nlLayerGates V E 0 (v + 1) []).length := by
        rw [nlLayerGates_len]; simp only [List.length_nil, Nat.zero_add, Nat.zero_mul]; nlinarith
      obtain ⟨sLayer, hsLayer⟩ := nlLayerGates_split V E 0 (V - (v + 1)) (v + 1) []
      rw [show v + 1 + (V - (v + 1)) = V by omega] at hsLayer
      obtain ⟨sTot, hsTot⟩ := nlAllGates_prefix V E (Nat.zero_le tTot)
      have hsuf : nlAllGates V E tTot = nlLayerGates V E 0 (v + 1) [] ++ (sLayer ++ sTot) := by
        rw [hsTot]; simp [nlAllGates, hsLayer, List.append_assoc]
      have heval_pref : getElem? (monoidEvalGates [] (nlAllGates V E tTot) []) ((0 * V + v) * (1 + V) + V) =
          getElem? (monoidEvalGates [] (nlLayerGates V E 0 (v + 1) []) []) ((0 * V + v) * (1 + V) + V) := by
        rw [hsuf, monoidEvalGates_append]
        exact monoidEvalGates_prefix [] (sLayer ++ sTot) _ (by rw [monoidEvalGates_len]; simpa using hi_len)
      rw [List.getD_eq_getElem?_getD, heval_pref,
        monoidEvalGates_at_valid_idx [] (nlLayerGates V E 0 (v + 1) []) hi_len]
      have hgate_val : getElem (nlLayerGates V E 0 (v + 1) []) ((0 * V + v) * (1 + V) + V) hi_len =
          MonoidGateOp.const (if v = V - 1 then U1Elem.zero else U1Elem.id) := by
        have hlen_m : (nlLayerGates V E 0 v []).length = (0 * V + v) * (1 + V) := by rw [nlLayerGates_len]; simp
        have hrew : nlLayerGates V E 0 (v + 1) [] =
            (nlLayerGates V E 0 v [] ++ List.replicate V (.const .id)) ++
              [.const (if v = V - 1 then U1Elem.zero else U1Elem.id)] := by
          simp [nlLayerGates, nlRowGates, List.append_assoc]
        rw [getElem_congr_list hrew, List.getElem_append_right (by simp [hlen_m])]; simp [hlen_m]
      rw [hgate_val]
      by_cases hveq : v = V - 1 <;> simp [hveq, monoidEvalGate, ReachIn, Fin.ext_iff]
  | succ t ih =>
      intro ht v hv
      let base := nlLayerGates V E (t + 1) v (nlAllGates V E t)
      have hbase_len : base.length = ((t + 1) * V + v) * (1 + V) := by
        simp only [base, nlLayerGates_len, nlAllGates_len]; ring
      let prevSum (w : Nat) := t * V * (1 + V) + w * (1 + V) + V
      have hprev_eq : ∀ (w : Nat) (hw : w < V),
          (monoidEvalGates [] (nlAllGates V E tTot) []).getD (prevSum w) 1 = U1Elem.zero ↔
            ReachIn V E t ⟨w, hw⟩ ⟨V - 1, by omega⟩ := fun w hw => by
        simpa [prevSum, Nat.add_mul] using ih (by omega) w hw
      obtain ⟨sLayer, hsLayer⟩ := nlLayerGates_split V E (t + 1) (V - (v + 1)) (v + 1) (nlAllGates V E t)
      rw [show v + 1 + (V - (v + 1)) = V by omega] at hsLayer
      obtain ⟨sTot, hsTot⟩ := nlAllGates_prefix V E ht
      have hsuf : nlAllGates V E tTot =
          nlLayerGates V E (t + 1) (v + 1) (nlAllGates V E t) ++ (sLayer ++ sTot) := by
        rw [hsTot]; simp [nlAllGates, hsLayer, List.append_assoc]
      have hrow_eq : nlLayerGates V E (t + 1) (v + 1) (nlAllGates V E t) =
          nlStepGates V E (t + 1) v V (base ++ [.mul (prevSum v) (prevSum v)]) := by
        simp [nlLayerGates, nlRowGates, base, prevSum]
      have hsuf_step : ∀ m ≤ V, ∃ s, nlStepGates V E (t + 1) v V (base ++ [.mul (prevSum v) (prevSum v)]) =
          nlStepGates V E (t + 1) v m (base ++ [.mul (prevSum v) (prevSum v)]) ++ s := by
        intro m hm
        have : ∀ d a, ∃ s, nlStepGates V E (t + 1) v (a + d) (base ++ [.mul (prevSum v) (prevSum v)]) =
            nlStepGates V E (t + 1) v a (base ++ [.mul (prevSum v) (prevSum v)]) ++ s := by
          intro d; induction d with
          | zero => intro a; exact ⟨[], by simp⟩
          | succ d ihd =>
              intro a; obtain ⟨s1, hs1⟩ := ihd a
              rw [← Nat.add_assoc]; dsimp only [nlStepGates]; rw [hs1]
              split_ifs <;> exact ⟨s1 ++ [_], List.append_assoc _ _ _⟩
        simpa [show m + (V - m) = V by omega] using this (V - m) m
      have heval_eq : ∀ (m : Nat) (hm : m ≤ V),
          (monoidEvalGates [] (nlAllGates V E tTot) []).getD (base.length + m) 1 = U1Elem.zero ↔
          (ReachIn V E t ⟨v, hv⟩ ⟨V - 1, by omega⟩ ∨
            ∃ (u : Nat) (hu : u < m) (huV : u < V),
              E ⟨v, hv⟩ ⟨u, huV⟩ = true ∧ ReachIn V E t ⟨u, huV⟩ ⟨V - 1, by omega⟩) := by
        intro m; induction m with
        | zero =>
            intro hm
            have hi0 : base.length < (nlAllGates V E tTot).length := by
              rw [hsuf, hrow_eq, List.length_append, nlStepGates_len]; simp; omega
            obtain ⟨s0, hs0⟩ := hsuf_step 0 (Nat.zero_le V)
            have hg0 : getElem (nlAllGates V E tTot) base.length hi0 =
                MonoidGateOp.mul (prevSum v) (prevSum v) := Option.some.inj <| by
              have hrew : nlAllGates V E tTot =
                  base ++ ([MonoidGateOp.mul (prevSum v) (prevSum v)] ++ (s0 ++ (sLayer ++ sTot))) := by
                rw [hsuf, hrow_eq, hs0]; simp only [nlStepGates, List.append_assoc]
              rw [← List.getElem?_eq_getElem hi0, hrew, List.getElem?_append_right (le_refl _),
                Nat.sub_self]; rfl
            have hprev_lt : prevSum v < base.length := by
              rw [hbase_len]; dsimp only [prevSum]; nlinarith
            rw [List.getD_eq_getElem?_getD, Nat.add_zero,
              monoidEvalGates_at_valid_idx [] (nlAllGates V E tTot) hi0, hg0]
            simp only [Option.getD_some, monoidEvalGate]
            rw [htake_eq base.length (prevSum v) hprev_lt hi0, u1_mul_eq_zero_iff, or_self,
              ← List.getD_eq_getElem?_getD, hprev_eq v hv]
            simp
        | succ m ihm =>
            intro hm
            have him := ihm (by omega)
            have him_lt : base.length + (m + 1) < (nlAllGates V E tTot).length := by
              rw [hsuf, hrow_eq, List.length_append, nlStepGates_len]; simp; omega
            obtain ⟨sm, hsm⟩ := hsuf_step (m + 1) hm
            have hlen_m : (nlStepGates V E (t + 1) v m (base ++ [.mul (prevSum v) (prevSum v)])).length =
                base.length + 1 + m := by
              rw [nlStepGates_len, List.length_append, List.length_singleton]
            have hgm_eq : getElem (nlAllGates V E tTot) (base.length + (m + 1)) him_lt =
                if E ⟨v, hv⟩ ⟨m, by omega⟩ = true then
                  MonoidGateOp.mul (base.length + m) (prevSum m)
                else
                  MonoidGateOp.mul (base.length + m) (base.length + m) := Option.some.inj <| by
              have hrew : nlAllGates V E tTot =
                  nlStepGates V E (t + 1) v (m + 1) (base ++ [.mul (prevSum v) (prevSum v)]) ++
                    (sm ++ (sLayer ++ sTot)) := by
                rw [hsuf, hrow_eq, hsm, List.append_assoc]
              have hstep_lt : base.length + (m + 1) <
                  (nlStepGates V E (t + 1) v (m + 1) (base ++ [.mul (prevSum v) (prevSum v)])).length := by
                rw [nlStepGates_len]; simp only [List.length_append, List.length_singleton]; omega
              rw [← List.getElem?_eq_getElem him_lt, hrew, List.getElem?_append_left hstep_lt]
              dsimp only [nlStepGates]
              rw [dite_eq_left_of_eq_true (eq_true ⟨hv, by omega⟩)]
              have hsub0 : base.length + (m + 1) -
                  (nlStepGates V E (t + 1) v m (base ++ [.mul (prevSum v) (prevSum v)])).length = 0 := by
                rw [hlen_m]; omega
              have hge_m : (nlStepGates V E (t + 1) v m (base ++ [.mul (prevSum v) (prevSum v)])).length ≤
                  base.length + (m + 1) := by
                rw [hlen_m]; omega
              split_ifs <;> (
                rw [List.getElem?_append_right hge_m, hsub0, List.getElem?_cons_zero, hlen_m,
                  show base.length + 1 + m - 1 = base.length + m by omega]
                try simp [prevSum])
            rw [List.getD_eq_getElem?_getD,
              monoidEvalGates_at_valid_idx [] (nlAllGates V E tTot) him_lt, hgm_eq]
            by_cases he : E ⟨v, hv⟩ ⟨m, by omega⟩ = true
            · simp only [he, ↓reduceIte, Option.getD_some, monoidEvalGate]
              have hprev_m_lt : prevSum m < base.length + (m + 1) := by
                rw [hbase_len]; dsimp only [prevSum]; nlinarith
              rw [htake_eq _ (base.length + m) (by omega) him_lt,
                htake_eq _ (prevSum m) hprev_m_lt him_lt, u1_mul_eq_zero_iff,
                ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, him, hprev_eq m (by omega)]
              exact ⟨by rintro ((hr | ⟨u, _, huV, heu, hru⟩) | hrm) <;>
                  [exact Or.inl hr; exact Or.inr ⟨u, by omega, huV, heu, hru⟩;
                    exact Or.inr ⟨m, Nat.lt_succ_self m, by omega, he, hrm⟩],
                by rintro (hr | ⟨u, _, huV, heu, hru⟩)
                   · exact Or.inl (Or.inl hr)
                   · by_cases hum : u = m
                     · subst hum; exact Or.inr hru
                     · exact Or.inl (Or.inr ⟨u, by omega, huV, heu, hru⟩)⟩
            · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.getD_some, monoidEvalGate]
              rw [htake_eq _ (base.length + m) (by omega) him_lt, u1_mul_eq_zero_iff, or_self,
                ← List.getD_eq_getElem?_getD, him]
              exact ⟨by rintro (hr | ⟨u, _, huV, heu, hru⟩) <;>
                  [exact Or.inl hr; exact Or.inr ⟨u, by omega, huV, heu, hru⟩],
                by rintro (hr | ⟨u, _, huV, heu, hru⟩)
                   · exact Or.inl hr
                   · by_cases hum : u = m
                     · subst hum; exact absurd heu he
                     · exact Or.inr ⟨u, by omega, huV, heu, hru⟩⟩
      have hres := hbase_len ▸ heval_eq V (le_refl V)
      rw [hres]; simp only [ReachIn]
      exact ⟨by rintro (hr | ⟨u, _, huV, heu, hru⟩) <;> [exact Or.inl hr; exact Or.inr ⟨⟨u, huV⟩, heu, hru⟩],
        by rintro (hr | ⟨⟨u, huV⟩, heu, hru⟩) <;> [exact Or.inl hr; exact Or.inr ⟨u, huV, huV, heu, hru⟩]⟩

/-- **`BMPT '97` `NL`-Completeness Reduction (`NLGraph ≤ Eval(U₁)`):**
Every `NLGraph inN` instance at concrete input `x : Fin inN → Bool` compiles to a variable-free
well-formed `MonoidCircuit U1Elem` (`u1`) of polynomial size whose output equals `.zero` iff
`G.eval x = true` (and lifts identically to `Eval(U₂)` via `u1_divides_u2`). -/
theorem bmpt97_nlGraph_to_u1_circuit {inN : Nat} (G : NLGraph inN) (x : Fin inN → Bool) :
    ∃ C : MonoidCircuit U1Elem,
      C.WellFormed ∧ C.gates.length ≤ (G.numStates + 1) * (G.numStates * (G.numStates + 1)) ∧
      (C.eval [] = true ↔ G.eval x = true) := by
  let V := G.numStates
  have hV : 1 ≤ V := G.hPos
  let E : Fin V → Fin V → Bool := fun u v => (G.edge u v).eval x
  let gs := nlAllGates V E V
  let outIdx := V * V * (1 + V) + 0 * (1 + V) + V
  have hlen : gs.length = (V + 1) * V * (1 + V) := nlAllGates_len V E V
  have hout : outIdx < gs.length := by rw [hlen]; dsimp only [outIdx]; nlinarith
  let C : MonoidCircuit U1Elem :=
    { varCount := 0, gates := gs, output := outIdx, accept := fun u => decide (u = U1Elem.zero) }
  refine ⟨C, ⟨hout, fun i => nlAllGates_valid V E V i.val i.isLt⟩, ?_, ?_⟩
  · rw [hlen]; nlinarith
  · dsimp only [C, MonoidCircuit.eval]
    rw [decide_eq_true_eq]
    have hout_eq : outIdx = (V * V + 0) * (1 + V) + V := by dsimp only [outIdx]; ring
    change (monoidEvalGates [] (nlAllGates V E V) []).getD outIdx 1 = U1Elem.zero ↔ _
    rw [hout_eq, nlAllGates_eval_zero_iff V hV E V V (le_refl V) 0 hV]
    exact (reachInBool_eq_true_iff V E V ⟨0, hV⟩ ⟨V - 1, by omega⟩).symm

/-- Two-sided rectangular band semigroup `RectBand A B := A × B` (`(a₁, b₁) * (a₂, b₂) = (a₁, b₂)`),
canonical semigroup generator of `L`-complete circuit evaluation (`BMPT '97`). -/
structure RectBand (A B : Type*) where
  -- Left band coordinate (selected by left-spine pointer chasing).
  fst : A
  -- Right band coordinate (selected by right-spine pointer chasing).
  snd : B
  deriving DecidableEq, Repr

/-- Rectangular band associative multiplication `(a₁, b₁) * (a₂, b₂) = (a₁, b₂)`. -/
instance {A B : Type*} : Semigroup (RectBand A B) where
  mul x y := ⟨x.fst, y.snd⟩
  mul_assoc _ _ _ := rfl

/-- Topological semigroup DAG circuit over a semigroup `S` (without adjoining identity `1`). -/
structure SemigroupDAGCircuit (S : Type*) where
  -- Number of Boolean input bits.
  varCount : Nat
  -- Topologically ordered semigroup gates (`const`, `input`, `mul`).
  gates : List (MonoidGateOp S)
  -- Designated output gate index.
  output : Nat
  -- Accepting subset predicate on `S`.
  accept : S → Bool

/-- Deterministic evaluation of a `SemigroupDAGCircuit S` (using `d : S` as fallback for out-of-range
indices, never accessed when well-formed). -/
def SemigroupDAGCircuit.evalVal {S : Type*} [Semigroup S] (d : S) (C : SemigroupDAGCircuit S)
    (x : Word) : S :=
  let evalG (acc : List S) : MonoidGateOp S → S
    | .const s => s
    | .input i s0 s1 => if lookup x i then s1 else s0
    | .mul u v => acc[u]?.getD d * acc[v]?.getD d
  (C.gates.foldl (fun acc g => acc ++ [evalG acc g]) []).getD C.output d

/-- Well-formedness of a `SemigroupDAGCircuit S`. -/
def SemigroupDAGCircuit.WellFormed {S : Type*} (C : SemigroupDAGCircuit S) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- **Deterministic Logspace `LGraph` for `RZ2` / Rectangular Band `Eval` (`BMPT '97`):**
Evaluating any well-formed `SemigroupDAGCircuit RZ2` reduces deterministically to pointer-chasing
along right-child indices in an `LGraph` (`C.gates.length + 2` states), placing `Eval(RZ2)` and
every `RectBand A B` unconditionally in `InL` (`Cook85DETInNC2AndTaxonomy.LGraph`). -/
private def rz2Target (C : SemigroupDAGCircuit RZ2) (useTrue : Bool) (u : Nat)
    (hu : u < C.gates.length) (hC : C.WellFormed) : Fin (C.gates.length + 2) :=
  match hgate : C.gates[u] with
  | .const r => if C.accept r then ⟨C.gates.length + 1, by omega⟩ else ⟨C.gates.length, by omega⟩
  | .input _ r0 r1 =>
      if C.accept (if useTrue then r1 else r0) then ⟨C.gates.length + 1, by omega⟩
      else ⟨C.gates.length, by omega⟩
  | .mul _ v => ⟨v, by
      have hwu := hC.2 ⟨u, hu⟩
      rw [hgate, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hwu
      omega⟩

private theorem rz2Target_const (C : SemigroupDAGCircuit RZ2) (useTrue : Bool) (u : Nat)
    (hu : u < C.gates.length) (hC : C.WellFormed) {r : RZ2} (hg : C.gates[u] = .const r) :
    rz2Target C useTrue u hu hC =
      if C.accept r then ⟨C.gates.length + 1, by omega⟩ else ⟨C.gates.length, by omega⟩ := by
  dsimp only [rz2Target]; split <;> simp_all

private theorem rz2Target_input (C : SemigroupDAGCircuit RZ2) (useTrue : Bool) (u : Nat)
    (hu : u < C.gates.length) (hC : C.WellFormed) {i : Nat} {r0 r1 : RZ2} (hg : C.gates[u] = .input i r0 r1) :
    rz2Target C useTrue u hu hC =
      if C.accept (if useTrue then r1 else r0) then ⟨C.gates.length + 1, by omega⟩ else ⟨C.gates.length, by omega⟩ := by
  dsimp only [rz2Target]; split <;> simp_all

private theorem rz2Target_mul (C : SemigroupDAGCircuit RZ2) (useTrue : Bool) (u : Nat)
    (hu : u < C.gates.length) (hC : C.WellFormed) {l v : Nat} (hg : C.gates[u] = .mul l v) :
    (rz2Target C useTrue u hu hC).val = v := by dsimp only [rz2Target]; split <;> simp_all

/-- **Logspace `LGraph` Compilation of `RZ2` DAG Circuits (`rz2CircuitToLGraph`):**
Compiles any well-formed `SemigroupDAGCircuit RZ2` into a constant-outdegree deterministic
`LGraph` whose pointer-chasing run simulates circuit evaluation. -/
def rz2CircuitToLGraph (C : SemigroupDAGCircuit RZ2) (hC : C.WellFormed) : LGraph C.varCount where
  numStates := C.gates.length + 2
  hPos := by omega
  cond := fun u =>
    if hu : u.val < C.gates.length then
      match C.gates[u.val] with
      | .input i _ _ => if hi : i < C.varCount then .posBit ⟨i, hi⟩ else .constFalse
      | _ => .constFalse
    else .constFalse
  nextT := fun u => if hu : u.val < C.gates.length then rz2Target C true u.val hu hC else u
  nextF := fun u => if hu : u.val < C.gates.length then rz2Target C false u.val hu hC else u
  hAcceptT := by simp
  hAcceptF := by simp
  hRejectT := by simp
  hRejectF := by simp

private def rz2EvalG (xw : Word) (acc : List RZ2) : MonoidGateOp RZ2 → RZ2
  | .const s => s
  | .input i s0 s1 => if lookup xw i then s1 else s0
  | .mul u v => acc[u]?.getD 0 * acc[v]?.getD 0

private theorem rz2Fold_len (xw : Word) :
    ∀ (gs : List (MonoidGateOp RZ2)) (acc : List RZ2),
      (gs.foldl (fun a g => a ++ [rz2EvalG xw a g]) acc).length = acc.length + gs.length
  | [], _ => rfl
  | _ :: gs, acc => by rw [List.foldl_cons, rz2Fold_len xw gs]; simp; omega

private theorem rz2Fold_pref (xw : Word) :
    ∀ (gs : List (MonoidGateOp RZ2)) (acc : List RZ2) {i : Nat},
      i < acc.length → getElem? (gs.foldl (fun a g => a ++ [rz2EvalG xw a g]) acc) i = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      rw [List.foldl_cons, rz2Fold_pref xw gs _ (by simp; omega), List.getElem?_append_left hi]

/-- **Correctness of `rz2CircuitToLGraph` (`Eval(RZ2) ∈ L`):**
Deterministic `LGraph` pointer-chasing starting at `C.output` computes `C.accept (C.evalVal 0 xw)`
for every well-formed `SemigroupDAGCircuit RZ2`. -/
theorem rz2CircuitToLGraph_eval (C : SemigroupDAGCircuit RZ2) (hC : C.WellFormed)
    (x : Fin C.varCount → Bool) :
    let G := rz2CircuitToLGraph C hC
    decide (G.run x G.numStates ⟨C.output, by have := hC.1; simp [G, rz2CircuitToLGraph]; omega⟩ = G.accept) =
      C.accept (C.evalVal 0 ((List.finRange C.varCount).map x)) := by
  intro G
  let xw := (List.finRange C.varCount).map x
  let vals := C.gates.foldl (fun a g => a ++ [rz2EvalG xw a g]) []
  have hgate_at : ∀ k : Nat, (hk : k < C.gates.length) →
      vals[k]? = some (rz2EvalG xw vals C.gates[k]) := fun k hk => by
    have hsplit : C.gates = C.gates.take k ++ C.gates[k] :: C.gates.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k C.gates, List.drop_eq_getElem_cons hk]
    let acck := (C.gates.take k).foldl (fun a g => a ++ [rz2EvalG xw a g]) []
    have hlen_acck : acck.length = k := by
      dsimp only [acck]; rw [rz2Fold_len, List.length_nil, Nat.zero_add, List.length_take_of_le hk.le]
    have hlen_step : (acck ++ [rz2EvalG xw acck C.gates[k]]).length = k + 1 := by
      rw [List.length_append, List.length_singleton, hlen_acck]
    have hvals_split : vals = (C.gates.drop (k + 1)).foldl (fun a g => a ++ [rz2EvalG xw a g])
        (acck ++ [rz2EvalG xw acck C.gates[k]]) := by
      conv_lhs => dsimp only [vals]; rw [hsplit, List.foldl_append, List.foldl_cons]
    have hpres : ∀ u < k, vals[u]? = acck[u]? := fun u hu => by
      rw [hvals_split, rz2Fold_pref xw (C.gates.drop (k + 1)) _ (by rw [hlen_step]; omega),
        List.getElem?_append_left (by omega)]
    have hval_k : vals[k]? = some (rz2EvalG xw acck C.gates[k]) := by
      rw [hvals_split, rz2Fold_pref xw (C.gates.drop (k + 1)) _ (by rw [hlen_step]; omega),
        List.getElem?_append_right (by omega), hlen_acck, Nat.sub_self, List.getElem?_cons_zero]
    rw [hval_k]
    have hwi := hC.2 ⟨k, hk⟩
    cases hg : C.gates[k] with
    | const _ | input _ _ _ => rfl
    | mul u v =>
        simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hwi
        simp only [rz2EvalG, hpres u hwi.1, hpres v hwi.2]
  have hrun_ok : ∀ (k : Nat) (hk : k < C.gates.length) (t : Nat), k + 1 ≤ t →
      G.run x t ⟨k, by simp [G, rz2CircuitToLGraph]; omega⟩ =
        if C.accept (vals.getD k 0) then G.accept else G.reject := fun k => by
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk t ht
        cases t with
        | zero => omega
        | succ t' =>
            rw [LGraph.run]
            have hwi := hC.2 ⟨k, hk⟩
            have hga := hgate_at k hk
            cases hg : C.gates[k] with
            | const r =>
                have hf1 := rz2Target_const C false k hk hC hg
                have hstep : G.step x ⟨k, by simp [G, rz2CircuitToLGraph]; omega⟩ =
                    if C.accept r then G.accept else G.reject := by
                  simp [G, LGraph.step, rz2CircuitToLGraph, hk, hg, hf1,
                    Cook85DETEquivalenceWeb.EdgeCond.eval, LGraph.accept, LGraph.reject]
                rw [hstep, List.getD_eq_getElem?_getD, hga, Option.getD_some]
                simp only [rz2EvalG, hg]
                cases hc : C.accept r
                · exact G.run_reject x t'
                · exact G.run_accept x t'
            | input idx r0 r1 =>
                simp only [hg, MonoidGateOp.valid, decide_eq_true_eq] at hwi
                have ht1 := rz2Target_input C true k hk hC hg
                have hf1 := rz2Target_input C false k hk hC hg
                have hbit : lookup xw idx = x ⟨idx, hwi⟩ := by
                  simp [lookup, xw, List.getElem?_eq_getElem (by simp; exact hwi : idx < xw.length)]
                have hstep : G.step x ⟨k, by simp [G, rz2CircuitToLGraph]; omega⟩ =
                    if C.accept (if lookup xw idx then r1 else r0) then G.accept else G.reject := by
                  simp only [G, LGraph.step, rz2CircuitToLGraph, hk, hg, hwi, ↓reduceDIte,
                    Cook85DETEquivalenceWeb.EdgeCond.eval, hbit, ht1, hf1,
                    LGraph.accept, LGraph.reject]
                  cases x ⟨idx, hwi⟩ <;> simp
                rw [hstep, List.getD_eq_getElem?_getD, hga, Option.getD_some]
                simp only [rz2EvalG, hg]
                cases hc : C.accept (if lookup xw idx then r1 else r0)
                · exact G.run_reject x t'
                · exact G.run_accept x t'
            | mul u v =>
                simp only [hg, MonoidGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hwi
                have hf1 := rz2Target_mul C false k hk hC hg
                have hcf : G.cond ⟨k, by simp [G, rz2CircuitToLGraph]; omega⟩ = .constFalse := by
                  simp [G, rz2CircuitToLGraph, hk, hg]
                have hnf : G.nextF ⟨k, by simp [G, rz2CircuitToLGraph]; omega⟩ =
                    ⟨v, by simp [G, rz2CircuitToLGraph]; omega⟩ := by
                  apply Fin.ext; simp [G, rz2CircuitToLGraph, hk, hf1]
                have hstep : G.step x ⟨k, by simp [G, rz2CircuitToLGraph]; omega⟩ =
                    ⟨v, by simp [G, rz2CircuitToLGraph]; omega⟩ := by
                  dsimp only [LGraph.step]; rw [hcf]; simp [Cook85DETEquivalenceWeb.EdgeCond.eval, hnf]
                rw [hstep, ih v hwi.2 (lt_trans hwi.2 hk) t' (by omega)]
                conv_rhs => rw [List.getD_eq_getElem?_getD, hga, Option.getD_some, hg]
                simp only [rz2EvalG, List.getD_eq_getElem?_getD]; rfl
  have hmain := hrun_ok C.output hC.1 G.numStates (by have := hC.1; simp [G, rz2CircuitToLGraph]; omega)
  have hne : G.reject ≠ G.accept := fun h => by
    have := Fin.val_eq_of_eq h; simp [G, LGraph.reject, LGraph.accept, rz2CircuitToLGraph] at this
  have hev_eq : C.evalVal 0 xw = vals.getD C.output 0 := by
    dsimp only [SemigroupDAGCircuit.evalVal, vals]
    exact congrArg (fun fn => (C.gates.foldl fn []).getD C.output 0)
      (funext fun acc => funext fun g => by cases g <;> rfl)
  rw [hmain, hev_eq]
  cases C.accept (vals.getD C.output 0) <;> simp [hne]

/-- Bounded-nilpotency predicate for a finite semigroup `S` with two-sided zero `z`:
every product of `k` or more elements equals `z`. -/
def IsNilpotentSemigroup (k : Nat) (S : Type*) [Semigroup S] (z : S) : Prop :=
  1 ≤ k ∧ (∀ s : S, s * z = z ∧ z * s = z) ∧
  ∀ (a : S) (ls : List S), k ≤ ls.length + 1 → ls.foldl (· * ·) a = z

/-- Formal binary multiplication tree over semigroup `S`. -/
inductive SemigroupLeafTree (S : Type*) : Type _ where
  -- Constant element leaf.
  | constLeaf (s : S)
  -- Input bit leaf emitting `s0` or `s1`.
  | inputLeaf (i : Nat) (s0 s1 : S)
  -- Binary semigroup multiplication node.
  | mul (l r : SemigroupLeafTree S)
  deriving DecidableEq, Repr

/-- Number of leaves in a `SemigroupLeafTree S`. -/
def SemigroupLeafTree.leaves {S : Type*} : SemigroupLeafTree S → Nat
  | .constLeaf _ => 1
  | .inputLeaf _ _ _ => 1
  | .mul l r => l.leaves + r.leaves

/-- Ordered leaf list of `SemigroupLeafTree S` evaluated on input `x`. -/
def SemigroupLeafTree.evalList {S : Type*} (x : Word) : SemigroupLeafTree S → List S
  | .constLeaf s => [s]
  | .inputLeaf i s0 s1 => [if lookup x i then s1 else s0]
  | .mul l r => l.evalList x ++ r.evalList x

/-- Exact binary-tree evaluation in semigroup `S`. -/
def SemigroupLeafTree.eval {S : Type*} [Semigroup S] (x : Word) : SemigroupLeafTree S → S
  | .constLeaf s => s
  | .inputLeaf i s0 s1 => if lookup x i then s1 else s0
  | .mul l r => l.eval x * r.eval x

private theorem foldl_mul_append {S : Type*} [Semigroup S] (ls₁ ls₂ : List S) (a : S) :
    (ls₁ ++ ls₂).foldl (· * ·) a = ls₂.foldl (· * ·) (ls₁.foldl (· * ·) a) :=
  List.foldl_append

private theorem foldl_mul_left_assoc {S : Type*} [Semigroup S] (a : S) :
    ∀ (b : S) (ls : List S), ls.foldl (· * ·) (a * b) = a * (ls.foldl (· * ·) b)
  | _, [] => rfl
  | b, c :: ls => by simp only [List.foldl_cons, mul_assoc]; exact foldl_mul_left_assoc a (b * c) ls

private theorem semigroupLeafTree_eval_eq_foldl {S : Type*} [Semigroup S] (x : Word) :
    ∀ t : SemigroupLeafTree S,
      (t.evalList x).length = t.leaves ∧
      ∃ a : S, ∃ ls : List S, t.evalList x = a :: ls ∧ t.eval x = ls.foldl (· * ·) a
  | .constLeaf s => ⟨rfl, s, [], rfl, rfl⟩
  | .inputLeaf i s0 s1 => ⟨rfl, _, [], rfl, rfl⟩
  | .mul l r => by
      obtain ⟨hl_len, al, lsl, hll, hel⟩ := semigroupLeafTree_eval_eq_foldl x l
      obtain ⟨hr_len, ar, lsr, hlr, her⟩ := semigroupLeafTree_eval_eq_foldl x r
      refine ⟨by simp [SemigroupLeafTree.evalList, SemigroupLeafTree.leaves, hl_len, hr_len],
        al, lsl ++ ar :: lsr, ?_, ?_⟩
      · simp [SemigroupLeafTree.evalList, hll, hlr]
      · simp only [SemigroupLeafTree.eval, hel, her, List.foldl_append, List.foldl_cons]
        rw [foldl_mul_left_assoc]

/-- **`BMPT '97` `AC⁰` Collapse for Nilpotent Semigroups (`bmpt97_nilpotent_semigroup_eval_collapse`):**
In any nilpotent semigroup `S` of index `k` (`S^k = {z}`), every unfolded `SemigroupLeafTree S`
with `k ≤ t.leaves` collapses unconditionally to the absorbing zero `z` on ALL inputs `x`. -/
theorem bmpt97_nilpotent_semigroup_eval_collapse {k : Nat} {S : Type*} [Semigroup S] {z : S}
    (hNil : IsNilpotentSemigroup k S z) (t : SemigroupLeafTree S) (ht : k ≤ t.leaves) (x : Word) :
    t.eval x = z := by
  obtain ⟨hlen, a, ls, hlist, hev⟩ := semigroupLeafTree_eval_eq_foldl x t
  have hlen_ls : k ≤ ls.length + 1 := by
    have : (t.evalList x).length = ls.length + 1 := by rw [hlist]; simp
    omega
  rw [hev]
  exact hNil.2.2 a ls hlen_ls

/-! ## Section 3: Coprime `CC[m]` Bounds (`CGPT '06`), Davenport `D(ZMod m) = m`, & `MOD_2 ∘ MOD_6` `AND_6` -/

/-- **`CGPT '06` / `BS '94` Coprime Prime-Power Exponential Size Lower Bound:**
Under the explicit guard `Nat.Coprime (p ^ k) q ∧ 2 ≤ p ^ k ∧ 2 ≤ q` (with prime factor `q' ∣ q`),
every depth-2 `MOD_{p^k} ∘ AND` circuit computing `MOD_{q'}` requires exponential size `2^{Ω(n)}`. -/
theorem cgpt06_coprime_primePow_exp_lb {p k q q' m : Nat}
    [Fact p.Prime] [Fact q'.Prime] (hk : 1 ≤ k) (_h2p : 2 ≤ p ^ k) (_h2q : 2 ≤ q)
    (hq' : q' ∣ q) (hcop : Nat.Coprime (p ^ k) q)
    (hm : 16 * (p ^ k) ^ 2 ≤ m)
    (C : ModAndCircuit (p ^ k) (2 * m + q'))
    (hcomp : ∀ x : Fin (2 * m + q') → Bool, C.eval x = modQFin q' (2 * m + q') x) :
    2 ^ ((m / (16 * (p ^ k) ^ 2)) / 2) ≤ (2 * m + 1) * C.size := by
  have hne : p ≠ q' := by
    intro rfl
    have hd1 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hdp := Nat.dvd_gcd hd1 hq'
    rw [hcop] at hdp
    exact (Fact.out : p.Prime).not_dvd_one hdp
  exact bs94_mod_pk_and_mod_q_exp_size_lb hne hk hm C hcomp

private def scaledMod6Circuit (scale n : Nat) : ACC0Circuit 6 where
  varCount := n
  gates := (List.range n).map ACC0GateOp.input ++
    [.modGate ((List.range n).flatMap (List.replicate scale))]
  output := n

private theorem scaledMod6Circuit_spec (scale n : Nat) :
    (scaledMod6Circuit scale n).WellFormed ∧
    (scaledMod6Circuit scale n).varCount = n ∧
    (scaledMod6Circuit scale n).depth ≤ 1 ∧
    (scaledMod6Circuit scale n).gates.length = n + 1 ∧
    (∀ g ∈ (scaledMod6Circuit scale n).gates, acc0GateIsCC0 g = true) ∧
    ∀ x : Word, x.length = n →
      (scaledMod6Circuit scale n).eval x =
        decide ((scale * hammingWeightBool (fun i : Fin n => lookup x i.val)) % 6 ≠ 0) := by
  have hlen : (scaledMod6Circuit scale n).gates.length = n + 1 := by
    simp [scaledMod6Circuit]
  refine ⟨⟨by rw [hlen]; simp only [scaledMod6Circuit]; omega, fun ⟨i, hi⟩ => ?_⟩, rfl, ?_, hlen,
      fun g hg => ?_, fun x _ => ?_⟩
  · have hi' : i < n + 1 := hlen ▸ hi
    by_cases hin : i < n
    · have hgi : (scaledMod6Circuit scale n).gates[i]? = some (.input i) := by
        dsimp only [scaledMod6Circuit]
        rw [List.getElem?_append_left (by simp [hin]), List.getElem?_map, List.getElem?_range hin]
        rfl
      have hge := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hgi)
      rw [hge]; simp [scaledMod6Circuit, ACC0GateOp.valid, hin]
    · have hieq : i = n := by omega
      have hgn : (scaledMod6Circuit scale n).gates[i]? =
          some (.modGate ((List.range n).flatMap (List.replicate scale))) := by
        dsimp only [scaledMod6Circuit]
        rw [hieq, List.getElem?_append_right (by simp), List.length_map, List.length_range,
          Nat.sub_self]; rfl
      have hge := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hgn)
      rw [hge]; simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_flatMap,
        List.mem_range, List.mem_replicate, decide_eq_true_eq]
      rintro s ⟨k, hk, _, rfl⟩; omega
  · dsimp only [ACC0Circuit.depth, acc0Depths, scaledMod6Circuit]
    let pre := (List.range n).map ACC0GateOp.input
    have hdp_pre : ∀ (l : List Nat) (ds : List Nat), (∀ d ∈ ds, d = 0) →
        ∀ d ∈ (l.map ACC0GateOp.input).foldl (fun ds g => ds ++ [acc0GateDepth ds g]) ds, d = 0 := fun l => by
      induction l with
      | nil => intro ds hd d hd'; exact hd d hd'
      | cons _ _ ih =>
          intro ds hd; refine ih (ds ++ [0]) fun d h => ?_
          rcases List.mem_append.mp h with h' | h' <;> [exact hd d h'; exact List.mem_singleton.mp h']
    have hdp0 : ∀ d ∈ pre.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) [], d = 0 :=
      hdp_pre (List.range n) [] (fun _ h => by cases h)
    let pds := pre.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) []
    have hfold_max_le : ∀ (B : Nat) (ds : List Nat) (a : Nat), a ≤ B → (∀ d ∈ ds, d ≤ B) →
        ds.foldl max a ≤ B := fun B ds => by
      induction ds with
      | nil => intro a ha _; exact ha
      | cons d _ ih =>
          intro a ha hd; exact ih _ (max_le ha (hd d (List.mem_cons_self ..))) fun y hy => hd y (by simp [hy])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h0 : ∀ s, pds.getD s 0 = 0 := fun s => by
      by_cases hs : s < pds.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, hdp0 _ (List.getElem_mem hs)]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hs)]
    have hz : ∀ (l : List Nat) (a : Nat), a ≤ 0 →
        l.foldl (fun acc s => max acc (pds.getD s 0)) a ≤ 0 := fun l => by
      induction l with | nil => intro a ha; exact ha | cons b _ ihl =>
        intro a ha; rw [List.foldl_cons]; exact ihl _ (by rw [h0 b]; simpa using ha)
    have hgate_le : acc0GateDepth pds (.modGate ((List.range n).flatMap (List.replicate scale))) ≤ 1 := by
      dsimp only [acc0GateDepth]; have := hz ((List.range n).flatMap (List.replicate scale)) 0 le_rfl; omega
    exact hfold_max_le 1 _ 0 (by decide) fun d hd => by
      rcases List.mem_append.mp hd with h1 | h2
      · exact (hdp0 d h1) ▸ Nat.zero_le 1
      · exact (List.mem_singleton.mp h2) ▸ hgate_le
  · simp only [scaledMod6Circuit, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨_, _, rfl⟩ | rfl <;> rfl
  · have h_pre_ev : ∀ (m : Nat) (acc : List Bool),
        acc0EvalGates 6 x ((List.range m).map ACC0GateOp.input) acc =
          acc ++ (List.range m).map (lookup x) := fun m => by
      induction m with
      | zero => intro acc; simp [acc0EvalGates]
      | succ m ih =>
          intro acc
          rw [List.range_succ, List.map_append, List.map_singleton]
          change ((List.range m).map ACC0GateOp.input ++ [ACC0GateOp.input m]).foldl
            (fun acc g => acc ++ [g.eval 6 x acc]) acc = _
          rw [List.foldl_append]
          change ([ACC0GateOp.input m]).foldl (fun acc g => acc ++ [g.eval 6 x acc])
            (acc0EvalGates 6 x ((List.range m).map ACC0GateOp.input) acc) = _
          rw [ih, List.foldl_cons, List.foldl_nil, List.append_assoc, List.map_append, List.map_singleton]
          rfl
    dsimp only [ACC0Circuit.eval, scaledMod6Circuit, acc0EvalGates]
    rw [List.foldl_append]
    change lookup (acc0EvalGates 6 x (.modGate ((List.range n).flatMap (List.replicate scale)) :: [])
      (acc0EvalGates 6 x ((List.range n).map ACC0GateOp.input) [])) n = _
    rw [h_pre_ev n [], List.nil_append]
    dsimp only [acc0EvalGates]
    rw [List.foldl_cons, List.foldl_nil, lookup, List.getElem?_append_right (by simp),
      List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    dsimp only [ACC0GateOp.eval]
    have hflat : ∀ l : List Nat, ((l.flatMap (List.replicate scale)).filter
        (lookup ((List.range n).map (lookup x)))).length =
        scale * (l.filter (lookup ((List.range n).map (lookup x)))).length := fun l => by
      induction l with
      | nil => simp
      | cons a l ihl =>
          rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_replicate,
            List.filter_cons, ihl]
          by_cases ha : lookup ((List.range n).map (lookup x)) a = true
          · simp [ha, List.length_replicate, Nat.mul_add, Nat.add_comm]
          · simp [ha]
    have hbij : ((List.range n).filter (lookup ((List.range n).map (lookup x)))).length =
        hammingWeightBool (fun i : Fin n => lookup x i.val) := by
      dsimp only [hammingWeightBool]; rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      refine Finset.card_bij (fun k hk => ⟨k, List.mem_range.mp
        (List.mem_filter.mp (List.mem_toFinset.mp hk)).1⟩) (fun k hk => ?_) (fun _ _ _ _ h => congrArg Fin.val h)
        (fun i hi => ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by
          simpa [lookup, i.isLt] using (Finset.mem_filter.mp hi).2⟩), Fin.ext rfl⟩)
      have hk' := List.mem_filter.mp (List.mem_toFinset.mp hk)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [lookup, List.getElem?_eq_getElem (by simp; exact List.mem_range.mp hk'.1 :
        k < ((List.range n).map (lookup x)).length)] using hk'.2
    rw [hflat, hbij]

/-- **Sharpness of `Nat.Coprime m q` — Non-Coprime `MOD_6` Computes `MOD_2` in `1` Gate:**
Because `2 ∣ 6` (`¬ Nat.Coprime 6 2`), repeating every variable wire `3` times in a single
`CC⁰[6]` `modGate` computes `MOD_2` identically on `n` bits. -/
theorem noncoprime_mod6_computes_mod2 (n : Nat) :
    ∃ C : ACC0Circuit 6,
      C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 1 ∧ C.gates.length = n + 1 ∧
      (∀ g ∈ C.gates, acc0GateIsCC0 g = true) ∧
      ∀ x : Word, x.length = n → C.eval x = decide ((hammingWeightBool (fun i : Fin n => lookup x i.val)) % 2 ≠ 0) := by
  obtain ⟨hwf, hvc, hdep, hlen, hcc, hev⟩ := scaledMod6Circuit_spec 3 n
  exact ⟨scaledMod6Circuit 3 n, hwf, hvc, hdep, hlen, hcc, fun x hx => by rw [hev x hx, decide_eq_decide]; omega⟩

/-- **Sharpness of `Nat.Coprime m q` — Non-Coprime `MOD_6` Computes `MOD_3` in `1` Gate:**
Because `3 ∣ 6` (`¬ Nat.Coprime 6 3`), repeating every variable wire `2` times in a single
`CC⁰[6]` `modGate` computes `MOD_3` identically on `n` bits. -/
theorem noncoprime_mod6_computes_mod3 (n : Nat) :
    ∃ C : ACC0Circuit 6,
      C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 1 ∧ C.gates.length = n + 1 ∧
      (∀ g ∈ C.gates, acc0GateIsCC0 g = true) ∧
      ∀ x : Word, x.length = n → C.eval x = decide ((hammingWeightBool (fun i : Fin n => lookup x i.val)) % 3 ≠ 0) := by
  obtain ⟨hwf, hvc, hdep, hlen, hcc, hev⟩ := scaledMod6Circuit_spec 2 n
  exact ⟨scaledMod6Circuit 2 n, hwf, hvc, hdep, hlen, hcc, fun x hx => by rw [hev x hx, decide_eq_decide]; omega⟩

/-- **Coprime `CC[m]` Wire-Lower-Bound Principle (`CGPT '06`, *FOCS 2006*, `doi:10.1109/FOCS.2006.46`):**
Enforces the mandatory coprimality guard `Nat.Coprime m q ∧ 2 ≤ m ∧ 2 ≤ q`: any constant-depth
`CC⁰[m]` circuit computing `MOD_q` or `AND_n ∧ MOD_q` requires super-linear wire complexity,
sharply contrasting with the `1`-gate non-coprime `MOD_6 → MOD_2, MOD_3` collapse. -/
def CGPTCoprimeWirePrinciple : Prop :=
  ∀ (m q d : Nat), Nat.Coprime m q → 2 ≤ m → 2 ≤ q → 2 ≤ d →
    ∃ c N₀ : Nat, 1 ≤ c ∧ ∀ n ≥ N₀,
      ∀ C : ACC0Circuit m, C.WellFormed → C.varCount = n → C.depth ≤ d →
        (∀ g ∈ C.gates, acc0GateIsCC0 g = true) →
        ((∀ x ∈ wordsOfLen n,
            C.eval x = decide ((hammingWeightBool fun i : Fin n => lookup x i.val) % q ≠ 0)) ∨
          (∀ x ∈ wordsOfLen n,
            C.eval x = (andWord x && decide ((hammingWeightBool fun i : Fin n => lookup x i.val) % q ≠ 0)))) →
        n + n / c ≤ C.gates.foldl (fun acc g => acc + 1 +
          match g with
          | .const _ => 0 | .input _ => 0 | .neg _ => 1
          | .andGate s => s.length | .orGate s => s.length | .modGate s => s.length) 0

/-- **Davenport Constant `D(ZMod m) = m` (`davenport_zmod_zero_sum`):**
Every list of `≥ m` elements in `ZMod m` (`1 ≤ m`) contains a non-empty sublist whose sum is `0`
(crediting `https://github.com/cslib-community/cslib-frontier` `Mod6/Davenport.lean` and
`PNP.BBR94Mod6DegreeUpperBound`). -/
theorem davenport_zmod_zero_sum {m : Nat} (hm : 1 ≤ m) (xs : List (ZMod m)) (hlen : m ≤ xs.length) :
    ∃ a b : Nat, a < b ∧ b ≤ xs.length ∧ ((xs.take b).drop a).sum = 0 := by
  have : NeZero m := ⟨by omega⟩
  let pref : Fin (m + 1) → ZMod m := fun k => (xs.take k.val).sum
  have hnotinj : ¬ Function.Injective pref := by
    intro hinj
    have hcard := Fintype.card_le_of_injective pref hinj
    simp only [Fintype.card_fin, ZMod.card] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm
      ((lt_or_gt_of_ne (fun h => hij_ne (Fin.ext h))).resolve_left hij)
  refine ⟨i.val, j.val, hij, by omega, ?_⟩
  have hsplit : xs.take j.val = xs.take i.val ++ (xs.take j.val).drop i.val := by
    have h1 : (xs.take j.val).take i.val = xs.take i.val := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
    conv_lhs => rw [← List.take_append_drop i.val (xs.take j.val), h1]
  have hsum : pref j = pref i + ((xs.take j.val).drop i.val).sum := by
    dsimp only [pref]; conv_lhs => rw [hsplit, List.sum_append]
  rw [← hij_eq] at hsum; exact add_eq_left.mp hsum.symm

/-- **Davenport Constant Sharpness (`D(ZMod m) ≥ m`):**
`List.replicate (m - 1) (1 : ZMod m)` has no non-empty zero-sum sublist. -/
theorem davenport_zmod_sharp {m : Nat} (hm : 1 ≤ m) :
    ∀ l : List (ZMod m), l.Sublist (List.replicate (m - 1) (1 : ZMod m)) →
      l ≠ [] → l.sum ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro l hsub hne
  have hl_eq : l = List.replicate l.length (1 : ZMod m) := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun x hx => ?_⟩
    exact List.eq_of_mem_replicate (hsub.mem hx)
  have hlen_pos : 1 ≤ l.length := Nat.pos_of_ne_zero (fun h => hne (List.eq_nil_of_length_eq_zero h))
  have hlen_le : l.length ≤ m - 1 := by
    have := hsub.length_le; simpa using this
  rw [hl_eq, List.sum_replicate, nsmul_eq_mul, mul_one]
  intro hz
  have hdvd : m ∣ l.length := (ZMod.natCast_eq_zero_iff l.length m).mp hz
  have hge := Nat.le_of_dvd hlen_pos hdvd
  omega

/-- Concrete `29`-gate list `(offset, variable_subset)` for `{0,1}`-weight `MOD_2 ∘ MOD_6`
computing `AND_6` (crediting `https://github.com/cslib-community/cslib-frontier` `Mod6/Davenport.lean`
and `PNP.BBR94Mod6DegreeUpperBound`). -/
def mod2Mod6And6Gates : List (Nat × List (Fin 6)) :=
  [ (0, [0]), (0, [1]), (0, [2]), (0, [3]), (0, [0, 1, 2, 3]), (0, [4]), (0, [0, 1, 2, 4]),
    (0, [0, 1, 3, 4]), (0, [0, 2, 3, 4]), (0, [1, 2, 3, 4]), (0, [0, 1, 2, 3, 4]), (0, [5]),
    (0, [0, 1, 2, 5]), (0, [0, 1, 3, 5]), (0, [0, 2, 3, 5]), (0, [1, 2, 3, 5]),
    (0, [0, 1, 2, 3, 5]), (0, [0, 1, 4, 5]), (0, [0, 2, 4, 5]), (0, [1, 2, 4, 5]),
    (0, [0, 1, 2, 4, 5]), (0, [0, 3, 4, 5]), (0, [1, 3, 4, 5]), (0, [0, 1, 3, 4, 5]),
    (0, [2, 3, 4, 5]), (0, [0, 2, 3, 4, 5]), (0, [1, 2, 3, 4, 5]), (1, [0]),
    (2, [0, 1, 2, 3, 4, 5]) ]

/-- **Exact `29`-Gate `{0,1}`-Weight `MOD_2 ∘ MOD_6` `AND_6` Witness (`decide`):**
Verifies across all `2^6 = 64` Boolean inputs `x : Fin 6 → Bool` that the parity (`MOD_2`) of the
`29` `{0,1}`-weight `MOD_6` gates in `mod2Mod6And6Gates` equals `andFin 6 x`. -/
theorem mod2_mod6_and6_29_gates_witness :
    mod2Mod6And6Gates.length = 29 ∧
    ∀ x : Fin 6 → Bool,
      ((mod2Mod6And6Gates.countP fun g =>
        decide ((g.1 + (g.2.countP fun i => x i)) % 6 ≠ 0)) % 2 ≠ 0) ↔
        (andFin 6 x = true) := by
  decide

/-! ## Section 4: Ehrenfeucht–Fraïssé `AC⁰` Wire Bounds (`KLPT '06`) & Open `CC⁰[6]` Frontier -/

/-- First-order word formulas `FO[<]` (`WordFOL k`) with `k` free position variables over `{0, 1}*`. -/
inductive WordFOL : Nat → Type where
  -- Unary bit predicate `Q(v)` testing `x[pos_v] = true`.
  | bit {k : Nat} (v : Fin k) : WordFOL k
  -- Position equality `u = v`.
  | eqVar {k : Nat} (u v : Fin k) : WordFOL k
  -- Position strict ordering `u < v`.
  | ltVar {k : Nat} (u v : Fin k) : WordFOL k
  -- Boolean negation.
  | not {k : Nat} (φ : WordFOL k) : WordFOL k
  -- Binary conjunction.
  | and {k : Nat} (φ ψ : WordFOL k) : WordFOL k
  -- First-order position quantifier `∃ p < |x|. φ`.
  | existsPos {k : Nat} (φ : WordFOL (k + 1)) : WordFOL k
  deriving DecidableEq, Repr

/-- Quantifier rank of a `WordFOL k` formula. -/
def WordFOL.qRank : ∀ {k : Nat}, WordFOL k → Nat
  | _, .bit _ => 0
  | _, .eqVar _ _ => 0
  | _, .ltVar _ _ => 0
  | _, .not φ => φ.qRank
  | _, .and φ ψ => max φ.qRank ψ.qRank
  | _, .existsPos φ => φ.qRank + 1

/-- Boolean semantics of `WordFOL k` on word `x` under position valuation `env : Fin k → Nat`. -/
def WordFOL.eval (x : Word) : ∀ {k : Nat}, WordFOL k → (Fin k → Nat) → Bool
  | _, .bit v, env => lookup x (env v)
  | _, .eqVar u v, env => decide (env u = env v)
  | _, .ltVar u v, env => decide (env u < env v)
  | _, .not φ, env => !(φ.eval x env)
  | _, .and φ ψ, env => φ.eval x env && ψ.eval x env
  | _, .existsPos φ, env => (List.finRange x.length).any fun p => φ.eval x (Fin.snoc env p.val)

/-- Partial order-and-color-preserving isomorphism on `k` pebbled positions between `x` and `y`. -/
def EFPartialIso (x y : Word) {k : Nat} (envX envY : Fin k → Nat) : Prop :=
  (∀ i : Fin k, envX i < x.length ∧ envY i < y.length ∧ lookup x (envX i) = lookup y (envY i)) ∧
  (∀ i j : Fin k, (envX i = envX j ↔ envY i = envY j) ∧ (envX i < envX j ↔ envY i < envY j))

/-- `r`-round Ehrenfeucht–Fraïssé Duplicator winning relation between `(x, envX)` and `(y, envY)`. -/
def EFWordEquiv (x y : Word) : Nat → ∀ {k : Nat}, (Fin k → Nat) → (Fin k → Nat) → Prop
  | 0, _, envX, envY => EFPartialIso x y envX envY
  | r + 1, _, envX, envY =>
      EFPartialIso x y envX envY ∧
      (∀ a : Fin x.length, ∃ b : Fin y.length,
        EFWordEquiv x y r (Fin.snoc envX a.val) (Fin.snoc envY b.val)) ∧
      (∀ b : Fin y.length, ∃ a : Fin x.length,
        EFWordEquiv x y r (Fin.snoc envX a.val) (Fin.snoc envY b.val))

private theorem efWordEquiv_mono (x y : Word) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → ∀ {k : Nat} {envX envY : Fin k → Nat},
      EFWordEquiv x y r₂ envX envY → EFWordEquiv x y r₁ envX envY
  | 0, 0, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, h => h.1
  | r₁ + 1, 0, hle, _, _, _, _ => by omega
  | r₁ + 1, r₂ + 1, hle, _, envX, envY, ⟨hp, hf, hb⟩ =>
      ⟨hp,
       fun a => let ⟨b, hb'⟩ := hf a; ⟨b, efWordEquiv_mono x y (by omega) hb'⟩,
       fun b => let ⟨a, ha'⟩ := hb b; ⟨a, efWordEquiv_mono x y (by omega) ha'⟩⟩

/-- **Ehrenfeucht–Fraïssé Formula Invariance (`KLPT '06` Foundation):**
If Duplicator wins the `φ.qRank`-round EF game on `(x, envX)` and `(y, envY)`, then `φ` evaluates
identically on `(x, envX)` and `(y, envY)`. -/
theorem efWordEquiv_formula_invariant (x y : Word) :
    ∀ {k : Nat} (φ : WordFOL k) (envX envY : Fin k → Nat),
      EFWordEquiv x y φ.qRank envX envY → φ.eval x envX = φ.eval y envY
  | _, .bit v, _, _, h => ((efWordEquiv_mono x y (Nat.zero_le _) h).1 v).2.2
  | _, .eqVar u v, _, _, h => by
      simp only [WordFOL.eval, decide_eq_decide]; exact ((efWordEquiv_mono x y (Nat.zero_le _) h).2 u v).1
  | _, .ltVar u v, _, _, h => by
      simp only [WordFOL.eval, decide_eq_decide]; exact ((efWordEquiv_mono x y (Nat.zero_le _) h).2 u v).2
  | _, .not φ, envX, envY, h => congrArg Bool.not (efWordEquiv_formula_invariant x y φ envX envY h)
  | _, .and φ ψ, envX, envY, h => by
      simp only [WordFOL.eval]
      have h1 := efWordEquiv_formula_invariant x y φ envX envY (efWordEquiv_mono x y (le_max_left _ _) h)
      have h2 := efWordEquiv_formula_invariant x y ψ envX envY (efWordEquiv_mono x y (le_max_right _ _) h)
      rw [h1, h2]
  | _, .existsPos φ, envX, envY, h => by
      rcases h with ⟨_, hf, hb⟩
      apply Bool.eq_iff_iff.mpr
      simp only [WordFOL.eval, List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, hb'⟩ := hf a
        exact ⟨b, (efWordEquiv_formula_invariant x y φ _ _ hb').symm.trans ha⟩
      · rintro ⟨b, hb0⟩
        obtain ⟨a, ha'⟩ := hb b
        exact ⟨a, (efWordEquiv_formula_invariant x y φ _ _ ha').trans hb0⟩

/-- Shifted-distance threshold predicate (`min (a₂ - a₁) M = min (b₂ - b₁) M`). -/
private def distEqUpTo (M : Nat) (a₁ a₂ b₁ b₂ : Nat) : Prop :=
  (a₁ < a₂ ↔ b₁ < b₂) ∧ (a₁ = a₂ ↔ b₁ = b₂) ∧
    (a₂ - a₁ < M → b₂ - b₁ = a₂ - a₁) ∧ (b₂ - b₁ < M → a₂ - a₁ = b₂ - b₁)

private theorem distEqUpTo_symm {M a₁ a₂ b₁ b₂ : Nat} (h : distEqUpTo M a₁ a₂ b₁ b₂) :
    distEqUpTo M b₁ b₂ a₁ a₂ := ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩

private theorem distEqUpTo_mono {M₁ M₂ a₁ a₂ b₁ b₂ : Nat} (hm : M₁ ≤ M₂)
    (h : distEqUpTo M₂ a₁ a₂ b₁ b₂) : distEqUpTo M₁ a₁ a₂ b₁ b₂ :=
  ⟨h.1, h.2.1, fun h1 => h.2.2.1 (lt_of_lt_of_le h1 hm), fun h1 => h.2.2.2 (lt_of_lt_of_le h1 hm)⟩

private def efAllOnesGapInv (m n r : Nat) {k : Nat} (envX envY : Fin k → Nat) : Prop :=
  (∀ i : Fin k, envX i < m ∧ envY i < n) ∧
  (∀ i j : Fin k, distEqUpTo (2 ^ r) (envX i + 1) (envX j + 1) (envY i + 1) (envY j + 1)) ∧
  (∀ i : Fin k, distEqUpTo (2 ^ r) 0 (envX i + 1) 0 (envY i + 1) ∧
    distEqUpTo (2 ^ r) (envX i + 1) (m + 1) (envY i + 1) (n + 1)) ∧
  distEqUpTo (2 ^ r) 0 (m + 1) 0 (n + 1)

private theorem efAllOnesGapInv_symm {m n r k : Nat} {envX envY : Fin k → Nat}
    (h : efAllOnesGapInv m n r envX envY) : efAllOnesGapInv n m r envY envX :=
  ⟨fun i => ⟨(h.1 i).2, (h.1 i).1⟩, fun i j => distEqUpTo_symm (h.2.1 i j),
   fun i => ⟨distEqUpTo_symm (h.2.2.1 i).1, distEqUpTo_symm (h.2.2.1 i).2⟩,
   distEqUpTo_symm h.2.2.2⟩

private def maxFstLeft (acc : Nat × Nat) : List (Nat × Nat) → Nat × Nat
  | [] => acc
  | p :: ps => maxFstLeft (if acc.1 ≤ p.1 then p else acc) ps

private theorem maxFstLeft_spec (P : Nat × Nat → Prop) (M : Nat) :
    ∀ (l : List (Nat × Nat)) (acc : Nat × Nat), P acc → acc.1 ≤ M → (∀ q ∈ l, P q ∧ q.1 ≤ M) →
      P (maxFstLeft acc l) ∧ (maxFstLeft acc l).1 ≤ M ∧
        acc.1 ≤ (maxFstLeft acc l).1 ∧ ∀ q ∈ l, q.1 ≤ (maxFstLeft acc l).1
  | [], acc, hP, hM, _ => ⟨hP, hM, le_refl _, fun _ h => by cases h⟩
  | p :: ps, acc, hP, hM, hq => by
      have hp := hq p (by simp); have hps : ∀ q ∈ ps, P q ∧ q.1 ≤ M := fun q h => hq q (by simp [h])
      dsimp only [maxFstLeft]; split_ifs with hle
      · obtain ⟨hP', hM', hle1, hle2⟩ := maxFstLeft_spec P M ps p hp.1 hp.2 hps
        exact ⟨hP', hM', le_trans hle hle1, fun q hq' => by
          rcases List.mem_cons.mp hq' with rfl | hqps <;> [exact hle1; exact hle2 q hqps]⟩
      · obtain ⟨hP', hM', hle1, hle2⟩ := maxFstLeft_spec P M ps acc hP hM hps
        exact ⟨hP', hM', hle1, fun q hq' => by
          rcases List.mem_cons.mp hq' with rfl | hqps <;>
            [exact le_trans (le_of_not_ge hle) hle1; exact hle2 q hqps]⟩

private def minFstRight (acc : Nat × Nat) : List (Nat × Nat) → Nat × Nat
  | [] => acc | p :: ps => minFstRight (if p.1 ≤ acc.1 then p else acc) ps

private theorem minFstRight_spec (P : Nat × Nat → Prop) (M : Nat) :
    ∀ (l : List (Nat × Nat)) (acc : Nat × Nat), P acc → M ≤ acc.1 → (∀ q ∈ l, P q ∧ M ≤ q.1) →
      P (minFstRight acc l) ∧ M ≤ (minFstRight acc l).1 ∧
        (minFstRight acc l).1 ≤ acc.1 ∧ ∀ q ∈ l, (minFstRight acc l).1 ≤ q.1
  | [], acc, hP, hM, _ => ⟨hP, hM, le_refl _, fun _ h => by cases h⟩
  | p :: ps, acc, hP, hM, hq => by
      have hp := hq p (by simp); have hps : ∀ q ∈ ps, P q ∧ M ≤ q.1 := fun q h => hq q (by simp [h])
      dsimp only [minFstRight]; split_ifs with hle
      · obtain ⟨hP', hM', hle1, hle2⟩ := minFstRight_spec P M ps p hp.1 hp.2 hps
        exact ⟨hP', hM', le_trans hle1 hle, fun q hq' => by
          rcases List.mem_cons.mp hq' with rfl | hqps <;> [exact hle1; exact hle2 q hqps]⟩
      · obtain ⟨hP', hM', hle1, hle2⟩ := minFstRight_spec P M ps acc hP hM hps
        exact ⟨hP', hM', hle1, fun q hq' => by
          rcases List.mem_cons.mp hq' with rfl | hqps <;>
            [exact le_trans hle1 (le_of_not_ge hle); exact hle2 q hqps]⟩

private theorem distEqUpTo_of_lt {M a₁ a₂ b₁ b₂ : Nat} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (h1 : a₂ - a₁ < M → b₂ - b₁ = a₂ - a₁) (h2 : b₂ - b₁ < M → a₂ - a₁ = b₂ - b₁) :
    distEqUpTo M a₁ a₂ b₁ b₂ ∧ distEqUpTo M a₂ a₁ b₂ b₁ :=
  ⟨⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega, h1, h2⟩,
   ⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega,
    fun _ => by omega, fun _ => by omega⟩⟩

private theorem distEqUpTo_rev {M a₁ a₂ b₁ b₂ : Nat} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    distEqUpTo M a₂ a₁ b₂ b₁ :=
  ⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega,
   fun _ => by omega, fun _ => by omega⟩

private theorem efAllOnes_step {m n r k : Nat} (envX envY : Fin k → Nat)
    (hinv : efAllOnesGapInv m n (r + 1) envX envY) (a : Nat) (ha : a < m) :
    ∃ b : Nat, b < n ∧ efAllOnesGapInv m n r (Fin.snoc envX a) (Fin.snoc envY b) := by
  classical
  let pts : List (Nat × Nat) :=
    (0, 0) :: (m + 1, n + 1) :: (List.finRange k).map fun i => (envX i + 1, envY i + 1)
  have h0_pts : (0, 0) ∈ pts := List.mem_cons_self ..
  have h1_pts : (m + 1, n + 1) ∈ pts := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hi_pts : ∀ i : Fin k, (envX i + 1, envY i + 1) ∈ pts := fun i =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  have hpts_ord : ∀ p ∈ pts, ∀ q ∈ pts, distEqUpTo (2 ^ (r + 1)) p.1 q.1 p.2 q.2 := by
    intro p hp q hq
    simp only [pts, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp hq
    rcases hp with rfl | rfl | ⟨i, rfl⟩ <;> rcases hq with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨Iff.rfl, Iff.rfl, fun _ => rfl, fun _ => rfl⟩
    · exact hinv.2.2.2
    · exact (hinv.2.2.1 j).1
    · exact distEqUpTo_rev (Nat.zero_lt_succ m) (Nat.zero_lt_succ n)
    · exact ⟨by simp, by simp, fun _ => by omega, fun _ => by omega⟩
    · exact distEqUpTo_rev (Nat.succ_lt_succ (hinv.1 j).1) (Nat.succ_lt_succ (hinv.1 j).2)
    · exact distEqUpTo_rev (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    · exact (hinv.2.2.1 i).2
    · exact hinv.2.1 i j
  let ax := a + 1
  let leftPts := pts.filter fun p => decide (p.1 ≤ ax)
  let rightPts := pts.filter fun p => decide (ax ≤ p.1)
  let L := maxFstLeft (0, 0) leftPts
  let R := minFstRight (m + 1, n + 1) rightPts
  have hLs := maxFstLeft_spec (· ∈ pts) ax leftPts (0, 0) h0_pts (by omega)
    (fun q hq => ⟨(List.mem_filter.mp hq).1, decide_eq_true_eq.mp (List.mem_filter.mp hq).2⟩)
  have hRs := minFstRight_spec (· ∈ pts) ax rightPts (m + 1, n + 1) h1_pts (by omega)
    (fun q hq => ⟨(List.mem_filter.mp hq).1, decide_eq_true_eq.mp (List.mem_filter.mp hq).2⟩)
  have hL_mem : L ∈ pts := hLs.1; have hL_ax : L.1 ≤ ax := hLs.2.1; have hL_max : ∀ q ∈ leftPts, q.1 ≤ L.1 := hLs.2.2.2
  have hR_mem : R ∈ pts := hRs.1; have hR_ax : ax ≤ R.1 := hRs.2.1
  have hR_le_m1 : R.1 ≤ m + 1 := hRs.2.2.1; have hR_min : ∀ q ∈ rightPts, R.1 ≤ q.1 := hRs.2.2.2
  have h2r_pos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
  have hpow_le : 2 ^ r ≤ 2 ^ (r + 1) := by omega
  have hchoose_bx : ∃ bx : Nat, 0 < bx ∧ bx < n + 1 ∧
      ∀ q ∈ pts, distEqUpTo (2 ^ r) q.1 ax q.2 bx ∧ distEqUpTo (2 ^ r) ax q.1 bx q.2 := by
    by_cases hLax : L.1 = ax
    · refine ⟨L.2, (hpts_ord (0, 0) h0_pts L hL_mem).1.mp (by dsimp only [ax]; omega),
        (hpts_ord L hL_mem (m + 1, n + 1) h1_pts).1.mp (by dsimp only [ax]; omega), fun q hq => ?_⟩
      rw [← hLax]
      exact ⟨distEqUpTo_mono hpow_le (hpts_ord q hq L hL_mem),
        distEqUpTo_mono hpow_le (hpts_ord L hL_mem q hq)⟩
    · have hL_lt : L.1 < ax := lt_of_le_of_ne hL_ax hLax
      have hR_gt : ax < R.1 := by
        by_contra hcon
        have hRL : R.1 ≤ L.1 := hL_max R (List.mem_filter.mpr ⟨hR_mem, decide_eq_true (by omega)⟩)
        omega
      have hLR_ord := hpts_ord L hL_mem R hR_mem
      have hL2_lt_R2 : L.2 < R.2 := hLR_ord.1.mp (by omega)
      have hR1 := hpts_ord R hR_mem (m + 1, n + 1) h1_pts
      have hR2_le_n1 : R.2 ≤ n + 1 := by
        by_cases hRm : R.1 = m + 1
        · exact le_of_eq (hR1.2.1.mp hRm)
        · exact le_of_lt (hR1.1.mp (by omega))
      have hpts_side : ∀ q ∈ pts, (q.1 ≤ L.1 ∧ q.2 ≤ L.2) ∨ (R.1 ≤ q.1 ∧ R.2 ≤ q.2) := fun q hq => by
        by_cases hqa : q.1 ≤ ax
        · have hqL := hL_max q (List.mem_filter.mpr ⟨hq, decide_eq_true hqa⟩)
          have h := hpts_ord q hq L hL_mem
          exact Or.inl ⟨hqL, if he : q.1 = L.1 then le_of_eq (h.2.1.mp he) else le_of_lt (h.1.mp (by omega))⟩
        · have hRq := hR_min q (List.mem_filter.mpr ⟨hq, decide_eq_true (by omega)⟩)
          have h := hpts_ord R hR_mem q hq
          exact Or.inr ⟨hRq, if he : R.1 = q.1 then le_of_eq (h.2.1.mp he) else le_of_lt (h.1.mp (by omega))⟩
      have hLR_gap : ∀ d < 2 ^ (r + 1), d < R.2 - L.2 ∨ (R.2 - L.2 = R.1 - L.1) := fun d _ => by
        by_cases hLRbig : R.1 - L.1 < 2 ^ (r + 1)
        · exact Or.inr (hLR_ord.2.2.1 hLRbig)
        · left; by_contra hlt; have := hLR_ord.2.2.2 (by omega); omega
      have hsnap : ∀ (P : Nat × Nat) (bx : Nat), P ∈ pts → 0 < bx → bx < n + 1 →
          ((∀ q ∈ pts, (q.1 ≤ L.1 ∧ q.2 ≤ L.2) ∨ (R.1 ≤ q.1 ∧ R.2 ≤ q.2)) →
           ∀ q ∈ pts, (q.1 < ax ∧ q.2 < bx ∧ (ax - q.1 < 2 ^ r → bx - q.2 = ax - q.1) ∧
             (bx - q.2 < 2 ^ r → ax - q.1 = bx - q.2)) ∨
             (ax < q.1 ∧ bx < q.2 ∧ (q.1 - ax < 2 ^ r → q.2 - bx = q.1 - ax) ∧
             (q.2 - bx < 2 ^ r → q.1 - ax = q.2 - bx))) →
          ∃ bx', 0 < bx' ∧ bx' < n + 1 ∧
            ∀ q ∈ pts, distEqUpTo (2 ^ r) q.1 ax q.2 bx' ∧ distEqUpTo (2 ^ r) ax q.1 bx' q.2 :=
        fun _ bx _ hpos hlt hqfn => ⟨bx, hpos, hlt, fun q hq => by
          rcases hqfn hpts_side q hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · exact distEqUpTo_of_lt h1 h2 h3 h4
          · exact (distEqUpTo_of_lt h1 h2 h3 h4).symm⟩
      by_cases hcloseL : ax - L.1 < 2 ^ r
      · let bx := L.2 + (ax - L.1)
        have hbx_R2 : bx < R.2 := by
          rcases hLR_gap (ax - L.1) (by omega) with h | h <;> dsimp only [bx] <;> omega
        refine hsnap L bx hL_mem (by dsimp only [bx]; omega) (by omega) fun hs q hq => ?_
        rcases hs q hq with ⟨_, _⟩ | ⟨_, _⟩
        · have hqL := hpts_ord q hq L hL_mem
          exact Or.inl ⟨by omega, by dsimp only [bx]; omega,
            fun _ => by have := hqL.2.2.1 (by omega : L.1 - q.1 < 2 ^ (r + 1)); dsimp only [bx]; omega,
            fun h => by have := hqL.2.2.2 (by dsimp only [bx] at h; omega); dsimp only [bx] at h ⊢; omega⟩
        · have hLq := hpts_ord L hL_mem q hq
          exact Or.inr ⟨by omega, by omega,
            fun _ => by have := hLq.2.2.1 (by omega : q.1 - L.1 < 2 ^ (r + 1)); dsimp only [bx]; omega,
            fun h => by have := hLq.2.2.2 (by dsimp only [bx] at h; omega); dsimp only [bx] at h ⊢; omega⟩
      · by_cases hcloseR : R.1 - ax < 2 ^ r
        · let bx := R.2 - (R.1 - ax)
          have hL2_bx : L.2 < bx := by
            rcases hLR_gap (R.1 - ax) (by omega) with h | h <;> dsimp only [bx] <;> omega
          refine hsnap R bx hR_mem (by omega) (by dsimp only [bx]; omega) fun hs q hq => ?_
          rcases hs q hq with ⟨_, _⟩ | ⟨_, _⟩
          · have hqR := hpts_ord q hq R hR_mem
            exact Or.inl ⟨by omega, by dsimp only [bx]; omega,
              fun _ => by have := hqR.2.2.1 (by omega : R.1 - q.1 < 2 ^ (r + 1)); dsimp only [bx]; omega,
              fun h => by have := hqR.2.2.2 (by dsimp only [bx] at h; omega); dsimp only [bx] at h ⊢; omega⟩
          · have hRq := hpts_ord R hR_mem q hq
            exact Or.inr ⟨by omega, by dsimp only [bx]; omega,
              fun _ => by have := hRq.2.2.1 (by omega : q.1 - R.1 < 2 ^ (r + 1)); dsimp only [bx]; omega,
              fun h => by have := hRq.2.2.2 (by dsimp only [bx] at h; omega); dsimp only [bx] at h ⊢; omega⟩
        · have hLR2big : 2 ^ (r + 1) ≤ R.2 - L.2 := by by_contra hlt; have := hLR_ord.2.2.2 (by omega); omega
          let bx := L.2 + 2 ^ r
          refine hsnap L bx hL_mem (by dsimp only [bx]; omega) (by dsimp only [bx]; omega) fun hs q hq => ?_
          rcases hs q hq with ⟨_, _⟩ | ⟨_, _⟩
          · exact Or.inl ⟨by omega, by dsimp only [bx]; omega, fun _ => by omega,
              fun h => by dsimp only [bx] at h; omega⟩
          · exact Or.inr ⟨by omega, by dsimp only [bx]; omega, fun _ => by dsimp only [bx]; omega,
              fun h => by dsimp only [bx] at h; omega⟩
  obtain ⟨bx, hbx_pos, hbx_lt, hdist⟩ := hchoose_bx
  refine ⟨bx - 1, by omega, ?_⟩
  have hbx_eq : (bx - 1) + 1 = bx := by omega
  refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, distEqUpTo_mono hpow_le hinv.2.2.2⟩
  · refine Fin.lastCases (by simp only [Fin.snoc_last]; exact ⟨ha, by omega⟩) (fun i' => ?_) i
    simpa [Fin.snoc] using hinv.1 i'
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [Fin.snoc, distEqUpTo]
      · simpa [Fin.snoc, hbx_eq] using (hdist _ (hi_pts j')).2
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa [Fin.snoc, hbx_eq] using (hdist _ (hi_pts i')).1
      · simpa [Fin.snoc] using distEqUpTo_mono hpow_le (hinv.2.1 i' j')
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine ⟨?_, ?_⟩
      · simpa [Fin.snoc, hbx_eq] using (hdist (0, 0) h0_pts).1
      · simpa [Fin.snoc, hbx_eq] using (hdist (m + 1, n + 1) h1_pts).2
    · have h0 := distEqUpTo_mono hpow_le (hinv.2.2.1 i').1
      have h1 := distEqUpTo_mono hpow_le (hinv.2.2.1 i').2
      simpa [Fin.snoc] using And.intro h0 h1

private theorem efAllOnesGapInv_partialIso {m n r k : Nat} {envX envY : Fin k → Nat}
    (hinv : efAllOnesGapInv m n r envX envY) :
    EFPartialIso (List.replicate m true) (List.replicate n true) envX envY :=
  ⟨fun i => ⟨by simp [(hinv.1 i).1], by simp [(hinv.1 i).2], by
      simp only [lookup, List.getElem?_replicate, (hinv.1 i).1, (hinv.1 i).2, ↓reduceIte,
        Option.getD_some]⟩,
   fun i j => let h := hinv.2.1 i j
     ⟨⟨fun he => Nat.succ_inj.mp (h.2.1.mp (by omega)),
       fun he => Nat.succ_inj.mp (h.2.1.mpr (by omega))⟩,
      ⟨fun hl => Nat.lt_of_succ_lt_succ (h.1.mp (by omega)),
       fun hl => Nat.lt_of_succ_lt_succ (h.1.mpr (by omega))⟩⟩⟩

private theorem efAllOnesGapInv_to_efWordEquiv (m n : Nat) :
    ∀ (r : Nat) {k : Nat} (envX envY : Fin k → Nat),
      efAllOnesGapInv m n r envX envY →
      EFWordEquiv (List.replicate m true) (List.replicate n true) r envX envY
  | 0, _, _, _, hinv => efAllOnesGapInv_partialIso hinv
  | r + 1, _, envX, envY, hinv =>
      ⟨efAllOnesGapInv_partialIso hinv,
       fun a => by
         obtain ⟨b, hb, hn⟩ := efAllOnes_step envX envY hinv a.val (by simpa using a.isLt)
         exact ⟨⟨b, by simp [hb]⟩, efAllOnesGapInv_to_efWordEquiv m n r _ _ hn⟩,
       fun b => by
         obtain ⟨a, ha, hn⟩ := efAllOnes_step envY envX (efAllOnesGapInv_symm hinv) b.val
           (by simpa using b.isLt)
         exact ⟨⟨a, by simp [ha]⟩, efAllOnesGapInv_to_efWordEquiv m n r _ _ (efAllOnesGapInv_symm hn)⟩⟩

/-- **Unconditional EF Parity Fooling (`ef_parity_indistinguishable`):**
For every quantifier rank `r`, no closed `WordFOL 0` sentence of rank `≤ r` distinguishes the
all-`true` words `1^(2^r)` (even parity) and `1^(2^r + 1)` (odd parity). -/
theorem ef_parity_indistinguishable (r : Nat) (φ : WordFOL 0) (hr : φ.qRank ≤ r) :
    φ.eval (List.replicate (2 ^ r) true) Fin.elim0 =
      φ.eval (List.replicate (2 ^ r + 1) true) Fin.elim0 ∧
    parityWord (List.replicate (2 ^ r) true) ≠ parityWord (List.replicate (2 ^ r + 1) true) := by
  have hinv : efAllOnesGapInv (2 ^ r) (2 ^ r + 1) r Fin.elim0 Fin.elim0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
     ⟨by simp, by simp, fun h => by omega, fun h => by omega⟩⟩
  have heq := efWordEquiv_formula_invariant (List.replicate (2 ^ r) true)
    (List.replicate (2 ^ r + 1) true) φ Fin.elim0 Fin.elim0
    (efWordEquiv_mono _ _ hr (efAllOnesGapInv_to_efWordEquiv _ _ r _ _ hinv))
  refine ⟨heq, ?_⟩
  have hcnt : ∀ k : Nat, parityWord (List.replicate k true) = decide (k % 2 = 1) := fun k => by
    induction k with | zero => rfl | succ k ih =>
      rw [List.replicate_succ, PNP.AC0ParityLowerBound.parityWord_cons, ih]
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h | h <;> simp [Nat.add_mod, h]
  rw [hcnt, hcnt]
  intro h; have := decide_eq_decide.mp h; omega

/-- **`KLPT '06` Ehrenfeucht–Fraïssé `AC⁰` Wire Lower-Bound Principle
(*CCC 2006*, `doi:10.1109/CCC.2006.12`):**
Parameterized bridge capturing the EF-game width/quantifier-rank simulation proving `Ω(n λ_d(n))`
wire lower bounds for bounded-depth `AC⁰` (`KPTWireEliminationPrinciple`) and separating
`WLAC⁰` (`FO²`) from full `AC⁰`. -/
def KLPTWireEFPrinciple : Prop :=
  (∀ L : Word → Bool, (∃ φ : WordFOL 0, ∀ n (x : Word), x.length = n → L x = φ.eval x Fin.elim0) →
    L ≠ parityWord) ∧
  KPTWireEliminationPrinciple

/-- **`KLPT '06` Unconditional + EF-Bridge Wire Theorem (`klpt06_ef_wire_lower_bound_bridge`):**
Combines the unconditional `WLAC⁰_2 ⊊ WLAC⁰_3` and `u2Word ∉ WLAC⁰_2` quadratic wire bounds with
`d1_3_word, kB2Word ∉ WLAC⁰` under `KLPTWireEFPrinciple`. -/
theorem klpt06_ef_wire_lower_bound_bridge :
    InWLAC0AtDepth 2 d1_2_word ∧ ¬ InWLAC0AtDepth 2 u2Word ∧
    (∃ L : Word → Bool, InWLAC0AtDepth 3 L ∧ ¬ InWLAC0AtDepth 2 L) ∧
    (KLPTWireEFPrinciple → ¬ InWLAC0 d1_3_word ∧ ¬ InWLAC0 kB2Word) :=
  ⟨PNP.KPT05WireLinearAC0LowerBoundCore.d1_2_word_in_wlac0,
   PNP.KPT05WireLinearAC0LowerBoundCore.u2Word_not_in_wlac0_depth2,
   PNP.KPT05WireLinearAC0LowerBoundCore.wlac0_depth2_strict_subset_depth3.2,
   fun hKL => ⟨PNP.KPT05WireLinearAC0LowerBoundCore.kpt05_d1_3_not_in_wlac0 hKL.2,
     PNP.KPT05WireLinearAC0LowerBoundCore.kpt05_kB2_not_in_wlac0 hKL.2⟩⟩

/-- **Honest Composite `CC⁰[6]` & `ACC⁰[6]` Open Frontier (`CompositeCC06OpenFrontier`):**
While prime-power `CC⁰[p]` is unconditionally separated from `OR_n` / `AND_n` (and `S_3` separates
`G_nil` from `G_sol`, `A_5` separates `G_sol` from `NC¹`, and `BBR '94` vs `BS '94` leave the
`Ω(log n)` vs `O(√n)` mod-`6` weak-degree gap), separating composite `CC⁰[6]` (`InCC0 6`) or
`ACC⁰[6]` from general `NP` or `P` remains open. -/
def CompositeCC06OpenFrontier : Prop :=
  ∃ L : Word → Bool, ¬ InCC0 6 L

/-- **Complete `BMPT '97` + `CGPT '06` + `KLPT '06` Synthesis (`bmpt97_cgpt06_klpt06_synthesis`):**
Unites:
1. Division lifting & non-solvable `P`-completeness (`A₅` & arbitrary `¬ SolvableMonoid M`);
2. Solvable `DET` adjugate elimination & derived-series abelian factors;
3. Prime `MOD_pL = co-MOD_pL` vs composite `ZMod 6` breakdown, `UT3` linear `ModDAG` compilation;
4. `U₁` `NL` equivalence, `RZ2` `LGraph` evaluation (`L`), & nilpotent semigroup collapse (`AC⁰`);
5. Coprime `CGPT '06` bounds, non-coprime `MOD_6` sharpness, Davenport `D(ZMod m) = m`, `29`-gate
   `MOD_2 ∘ MOD_6` `AND_6`, and `KLPT '06` EF parity fooling & wire bounds. -/
theorem bmpt97_cgpt06_klpt06_synthesis :
    (∀ C : BoolDAGCircuit, C.WellFormed →
      (boolDAGToMonoidCircuitA5 C).WellFormed ∧
      (boolDAGToMonoidCircuitA5 C).gates.length = 19 * C.gates.length ∧
      ∀ x : Word, (boolDAGToMonoidCircuitA5 C).eval x = C.eval x) ∧
    (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M], ¬ SolvableMonoid M →
      ∃ K : Nat, 1 ≤ K ∧ ∀ C : BoolDAGCircuit, C.WellFormed →
        ∃ CM : MonoidCircuit M, CM.WellFormed ∧ CM.gates.length ≤ K * C.gates.length ∧
          ∀ x : Word, CM.eval x = C.eval x) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (L : Matrix (Fin n) (Fin n) R),
      IsStrictLowerTri L → (1 - L).det = 1) ∧
    (mod2Mod6And6Gates.length = 29 ∧
      ∀ x : Fin 6 → Bool,
        ((mod2Mod6And6Gates.countP fun g =>
          decide ((g.1 + (g.2.countP fun i => x i)) % 6 ≠ 0)) % 2 ≠ 0) ↔
          (andFin 6 x = true)) ∧
    ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
    (∀ (r : Nat) (φ : WordFOL 0), φ.qRank ≤ r →
      φ.eval (List.replicate (2 ^ r) true) Fin.elim0 =
        φ.eval (List.replicate (2 ^ r + 1) true) Fin.elim0) :=
  ⟨fun C hC => ⟨(boolDAGToMonoidCircuitA5_spec C hC).1, (boolDAGToMonoidCircuitA5_spec C hC).2.2.1,
      (boolDAGToMonoidCircuitA5_spec C hC).2.2.2⟩,
   fun M _ _ _ hnon => by
     obtain ⟨K, hK, h⟩ := bmpt97_nonSolvable_cvp_reduces_eval M hnon
     exact ⟨K, hK, fun C hC => let ⟨CM, hw, _, hl, he⟩ := h C hC; ⟨CM, hw, hl, he⟩⟩,
   fun _ _ _ L hL => (strictLowerTri_one_sub_det_eq_one L hL).1,
   mod2_mod6_and6_29_gates_witness,
   zmod6_zero_divisor_witness,
   fun r φ hr => (ef_parity_indistinguishable r φ hr).1⟩

end PNP.MonoidCircuitEvalDichotomyCore
