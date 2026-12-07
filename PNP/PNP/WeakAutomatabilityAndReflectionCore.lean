/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofAutomatabilityCore
import PNP.CanonicalPairsInterpolationBridge
import PNP.ResKCoreAndHierarchy
import PNP.BussFregePHPPolyProof

/-!
# Weak Automatability, Reflection–Interpolation Bridge, & `Res(k)` Feasible Interpolation

This module develops the core non-uniform machinery for Pudlák (*JSL* 2003) and
Atserias–Bonet (*ICALP 2002* / *Information and Computation* 2004):
- **Bit Codes & Circuit Ops:** CNF indicator bit codes (`cnfCode`), wire substitution
  (`circuitSubst`), and output negation (`circuitNegate`).
- **Weak Automatability & Reflection–Interpolation Bridge:** `WeaklyAutomatable S`,
  `SizeSimulates Q P`, `ReflectionSplit S`, `ProvesReflectionPoly Q R`, and Pudlák's
  theorem `short_reflection_plus_feasible_interp_implies_weaklyAutomatable`.
- **Converse `Res(k)` Projection & Feasible Interpolation:** `k`-extension substitution,
  split restriction (`resK_restrict`), and Krajíček–Pudlák feasible interpolation from
  weak automatability (`feasibleInterpolation_of_weaklyAutomatable_resK`) or simulation
  (`feasibleInterpolation_of_pSimulates_resK`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakAutomatabilityAndReflectionCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (SplitCNF InterpCircuit InterpWire InterpGate
  evalInterpGates evalInterpGates_append evalInterpGates_length CNFProofSystem
  AdmitsFeasibleInterpolation AdmitsPolyFeasibleInterpolation)

/-! ## Section 1: Bit Codes of CNF Formulas -/

section Codes

/-- Number of code bits for CNFs with `m` clauses over `n` variables: one bit per
`(clause, variable, polarity)` triple. -/
def codeVarCount (n m : Nat) : Nat := m * n * 2

/-- Raw index of the code bit for clause `j`, variable `i`, and polarity `b`. -/
def codeIdxNat (n : Nat) (j i : Nat) (b : Bool) : Nat :=
  (j * n + i) * 2 + (if b then 1 else 0)

/-- Every raw code index of an in-range triple is in range. -/
theorem codeIdxNat_lt {n m : Nat} (j : Fin m) (i : Fin n) (b : Bool) :
    codeIdxNat n j.val i.val b < codeVarCount n m := by
  have h1 : j.val * n + i.val < m * n := by
    have hj : j.val + 1 ≤ m := j.isLt
    have := Nat.mul_le_mul_right n hj
    rw [Nat.add_mul, Nat.one_mul] at this
    have := i.isLt
    omega
  unfold codeIdxNat codeVarCount
  split <;> omega

/-- The code bit recording whether literal `⟨i, b⟩` occurs in clause `j`. -/
def codeIdx {n m : Nat} (j : Fin m) (i : Fin n) (b : Bool) : Fin (codeVarCount n m) :=
  ⟨codeIdxNat n j.val i.val b, codeIdxNat_lt j i b⟩

/-- Decoding the clause index of a raw code index. -/
theorem codeIdxNat_div {n : Nat} (hn : 0 < n) (j i : Nat) (hi : i < n) (b : Bool) :
    codeIdxNat n j i b / 2 / n = j := by
  have h2 : codeIdxNat n j i b / 2 = j * n + i := by
    unfold codeIdxNat; split <;> omega
  rw [h2, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]

/-- Decoding the variable index of a raw code index. -/
theorem codeIdxNat_mod {n : Nat} (j i : Nat) (hi : i < n) (b : Bool) :
    codeIdxNat n j i b / 2 % n = i := by
  have h2 : codeIdxNat n j i b / 2 = j * n + i := by
    unfold codeIdxNat; split <;> omega
  rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- Decoding the polarity of a raw code index. -/
theorem codeIdxNat_parity (n j i : Nat) (b : Bool) :
    (codeIdxNat n j i b % 2 == 1) = b := by
  unfold codeIdxNat
  cases b
  · have h : ((j * n + i) * 2 + 0) % 2 = 0 := by omega
    simp [h]
  · have h : ((j * n + i) * 2 + 1) % 2 = 1 := by omega
    simp [h]

/-- The bit code of a CNF `F` over `n` variables, read as having `m` clauses (missing clauses
are empty): bit `codeIdx j i b` is set iff literal `⟨i, b⟩` occurs in clause `j`. -/
def cnfCode {n : Nat} (F : CNF n) (m : Nat) : Assignment (codeVarCount n m) := fun v =>
  if h : 0 < n then
    decide ((⟨⟨v.val / 2 % n, Nat.mod_lt _ h⟩, v.val % 2 == 1⟩ : Lit n) ∈ F.getD (v.val / 2 / n) [])
  else false

/-- Reading back a code bit of `cnfCode F m`. -/
@[simp] theorem cnfCode_codeIdx {n m : Nat} (F : CNF n) (j : Fin m) (i : Fin n) (b : Bool) :
    cnfCode F m (codeIdx j i b) = decide ((⟨i, b⟩ : Lit n) ∈ F.getD j.val []) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold cnfCode
  simp only [hn, ↓reduceDIte]
  have hdiv := codeIdxNat_div hn j.val i.val i.isLt b
  have hmod := codeIdxNat_mod (n := n) j.val i.val i.isLt b
  have hpar := codeIdxNat_parity n j.val i.val b
  simp only [codeIdx, hdiv, hmod, hpar]

/-- A code `γ` describes clause `j` as satisfied by `α` if some literal recorded in clause `j`
is true under `α`. -/
def CodeClauseSat {n m : Nat} (γ : Assignment (codeVarCount n m)) (α : Assignment n)
    (j : Fin m) : Prop :=
  ∃ i : Fin n, ∃ b : Bool, γ (codeIdx j i b) = true ∧ α i = b

/-- `cnfCode` is faithful: an `m`-clause CNF is satisfied by `α` iff every coded clause is. -/
theorem eval_iff_codeClauseSat {n m : Nat} (F : CNF n) (hm : F.length = m) (α : Assignment n) :
    F.eval α = true ↔ ∀ j : Fin m, CodeClauseSat (cnfCode F m) α j := by
  rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
  constructor
  · intro h j
    have hj : j.val < F.length := hm ▸ j.isLt
    have hc := h (F.getD j.val []) (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    obtain ⟨l, hl, hle⟩ := (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mp hc
    refine ⟨l.var, l.sign, ?_, ?_⟩
    · rw [cnfCode_codeIdx]; exact decide_eq_true hl
    · simpa [PNP.PigeonholeTreeResolution.Lit.eval] using hle
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨i, b, hb, hα⟩ := h ⟨j, hm ▸ hj⟩
    rw [cnfCode_codeIdx] at hb
    have hmem := of_decide_eq_true hb
    rw [List.getD_eq_getElem _ _ hj] at hmem
    refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr ⟨⟨i, b⟩, hmem, ?_⟩
    simp [PNP.PigeonholeTreeResolution.Lit.eval, hα]

end Codes

/-! ## Section 2: Input Substitution and Negation of Boolean Circuits -/

section CircuitSubst

/-- An input wire of a substituted circuit: a constant or a (possibly negated) input bit. -/
inductive InputWire (n : Nat) where
  | const (b : Bool)
  | lit (v : Fin n) (sign : Bool)
  deriving DecidableEq, Repr

/-- Evaluate an `InputWire` under input assignment `z`. -/
def InputWire.eval {n : Nat} (z : Assignment n) : InputWire n → Bool
  | .const b => b
  | .lit v s => z v == s

/-- Realize the literal `x == sign` of an `InputWire` value `x` as an `InterpWire`. -/
def InputWire.toWire {n : Nat} (sign : Bool) : InputWire n → InterpWire n
  | .const b => .const (b == sign)
  | .lit v s => .lit v (s == sign)

/-- Substitute input wires `σ` for the inputs of an `InterpWire`. -/
def substWire {n n' : Nat} (σ : Fin n → InputWire n') : InterpWire n → InterpWire n'
  | .const b => .const b
  | .lit v s => (σ v).toWire s
  | .gate i => .gate i

/-- Substitute input wires `σ` for the inputs of an `InterpGate`. -/
def substGate {n n' : Nat} (σ : Fin n → InputWire n') : InterpGate n → InterpGate n'
  | .not w => .not (substWire σ w)
  | .and l r => .and (substWire σ l) (substWire σ r)
  | .or l r => .or (substWire σ l) (substWire σ r)

/-- Substitute input wires `σ` for the inputs of a circuit (no new gates). -/
def circuitSubst {n n' : Nat} (C : InterpCircuit n) (σ : Fin n → InputWire n') :
    InterpCircuit n' :=
  ⟨C.gates.map (substGate σ), substWire σ C.output⟩

/-- The assignment induced on the original inputs by substitution `σ` at `z`. -/
def substAssign {n n' : Nat} (σ : Fin n → InputWire n') (z : Assignment n') : Assignment n :=
  fun v => (σ v).eval z

/-- Wire evaluation commutes with substitution. -/
theorem substWire_eval {n n' : Nat} (σ : Fin n → InputWire n') (z : Assignment n')
    (vals : List Bool) (w : InterpWire n) :
    (substWire σ w).eval z vals = w.eval (substAssign σ z) vals := by
  cases w with
  | const b => rfl
  | gate i => rfl
  | «lit» v s =>
      simp only [substWire, InterpWire.eval, substAssign]
      cases σ v with
      | const b => simp only [InputWire.toWire, InterpWire.eval, InputWire.eval]
      | «lit» u s' =>
          simp only [InputWire.toWire, InterpWire.eval, InputWire.eval]
          cases z u <;> cases s' <;> cases s <;> rfl

/-- Gate evaluation commutes with substitution. -/
theorem substGate_eval {n n' : Nat} (σ : Fin n → InputWire n') (z : Assignment n')
    (vals : List Bool) (g : InterpGate n) :
    (substGate σ g).eval z vals = g.eval (substAssign σ z) vals := by
  cases g <;> simp only [substGate, InterpGate.eval, substWire_eval]

/-- Sequential gate evaluation commutes with substitution. -/
theorem evalInterpGates_subst {n n' : Nat} (σ : Fin n → InputWire n') (z : Assignment n') :
    ∀ (gs : List (InterpGate n)) (acc : List Bool),
      evalInterpGates z (gs.map (substGate σ)) acc = evalInterpGates (substAssign σ z) gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      show evalInterpGates z (gs.map (substGate σ)) (acc ++ [(substGate σ g).eval z acc]) =
        evalInterpGates (substAssign σ z) gs (acc ++ [g.eval (substAssign σ z) acc])
      rw [substGate_eval]
      exact evalInterpGates_subst σ z gs _

/-- **Evaluation of a substituted circuit.** -/
theorem circuitSubst_eval {n n' : Nat} (C : InterpCircuit n) (σ : Fin n → InputWire n')
    (z : Assignment n') : (circuitSubst C σ).eval z = C.eval (substAssign σ z) := by
  unfold InterpCircuit.eval circuitSubst
  simp only
  rw [evalInterpGates_subst, substWire_eval]

/-- Substitution preserves the gate count. -/
@[simp] theorem circuitSubst_size {n n' : Nat} (C : InterpCircuit n)
    (σ : Fin n → InputWire n') : (circuitSubst C σ).size = C.size := by
  simp [circuitSubst, InterpCircuit.size]

/-- Substitution preserves wire validity. -/
theorem substWire_valid {n n' : Nat} (σ : Fin n → InputWire n') (bound : Nat) (w : InterpWire n) :
    (substWire σ w).valid bound = w.valid bound := by
  cases w with
  | const b => rfl
  | gate i => rfl
  | «lit» v s =>
      simp only [substWire, InterpWire.valid]
      cases σ v <;> rfl

/-- Substitution preserves well-formedness. -/
theorem circuitSubst_wf {n n' : Nat} {C : InterpCircuit n} (hC : C.WellFormed)
    (σ : Fin n → InputWire n') : (circuitSubst C σ).WellFormed := by
  obtain ⟨hout, hg⟩ := hC
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [circuitSubst, List.length_map]
    rw [substWire_valid]; exact hout
  · simp only [circuitSubst, List.length_map] at hi ⊢
    simp only [List.getElem_map]
    have h := hg i hi
    cases hgi : C.gates[i] with
    | not w => rw [hgi] at h; simpa [substGate, InterpGate.valid, substWire_valid] using h
    | and l r => rw [hgi] at h; simpa [substGate, InterpGate.valid, substWire_valid] using h
    | or l r => rw [hgi] at h; simpa [substGate, InterpGate.valid, substWire_valid] using h

/-- Append one negation gate to a circuit. -/
def circuitNegate {n : Nat} (C : InterpCircuit n) : InterpCircuit n :=
  ⟨C.gates ++ [.not C.output], .gate C.gates.length⟩

/-- `(circuitNegate C)` computes the negation of `C`. -/
theorem circuitNegate_eval {n : Nat} (C : InterpCircuit n) (z : Assignment n) :
    (circuitNegate C).eval z = !C.eval z := by
  unfold circuitNegate InterpCircuit.eval
  simp only
  rw [evalInterpGates_append]
  have hlen := evalInterpGates_length z C.gates []
  simp only [List.length_nil, Nat.zero_add] at hlen
  show (evalInterpGates z C.gates [] ++
      [(InterpGate.not C.output).eval z (evalInterpGates z C.gates [])]).getD
      C.gates.length false = _
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
  simp [hlen, InterpGate.eval]

/-- `(circuitNegate C)` has exactly one more gate than `C`. -/
@[simp] theorem circuitNegate_size {n : Nat} (C : InterpCircuit n) :
    (circuitNegate C).size = C.size + 1 := by
  simp [circuitNegate, InterpCircuit.size]

/-- `(circuitNegate C)` is well formed whenever `C` is. -/
theorem circuitNegate_wf {n : Nat} {C : InterpCircuit n} (hC : C.WellFormed) :
    (circuitNegate C).WellFormed := by
  obtain ⟨hout, hg⟩ := hC
  refine ⟨?_, fun i hi => ?_⟩
  · simp [circuitNegate, InterpWire.valid]
  · simp only [circuitNegate, List.length_append, List.length_singleton] at hi ⊢
    by_cases hlt : i < C.gates.length
    · rw [List.getElem_append_left hlt]; exact hg i hlt
    · have hi' : i = C.gates.length := by omega
      subst hi'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa [InterpGate.valid] using hout

end CircuitSubst

/-! ## Section 3: Weak Automatability as Circuit Separation of the Canonical Pair -/

section WeakAutomatability

/-- **Weak automatability (non-uniform canonical-pair form).** A CNF proof system `S` is weakly
automatable if, for all `n m s`, a single Boolean circuit of size polynomial in `n + m + s`
reading the bit code of an `m`-clause CNF `F` over `n` variables outputs `true` whenever `F` is
satisfiable and `false` whenever `F` has an `S`-refutation of size at most `s`. This is
Pudlák's characterization of weak automatability as separability of the canonical pair
`(SAT, REF_S)`, with polynomial-time algorithms replaced by polynomial-size circuits. -/
def WeaklyAutomatable (S : CNFProofSystem) : Prop :=
  ∃ c k : Nat, ∀ n m s : Nat, ∃ D : InterpCircuit (codeVarCount n m),
    D.WellFormed ∧ D.size ≤ c * (n + m + s + 1) ^ k ∧
    (∀ F : CNF n, F.length = m → (∃ α : Assignment n, F.eval α = true) →
      D.eval (cnfCode F m) = true) ∧
    (∀ F : CNF n, F.length = m → ∀ π : S.Proof F, S.size π ≤ s →
      D.eval (cnfCode F m) = false)

/-- Size simulation between CNF proof systems: every `P`-refutation of an `m`-clause CNF over
`n` variables has a `Q`-refutation of size polynomial in its size, `n`, and `m`. -/
def SizeSimulates (Q P : CNFProofSystem) : Prop :=
  ∃ c d : Nat, ∀ {n : Nat} {cnf : CNF n} (π : P.Proof cnf),
    ∃ π' : Q.Proof cnf, Q.size π' ≤ c * (P.size π + n + cnf.length + 1) ^ d

private theorem poly_compose_bound (c d X : Nat) (hX : 1 ≤ X) (a : Nat) (ha : a + 1 ≤ X) :
    a + c * X ^ d + 1 ≤ (c + 1) * X ^ (d + 1) := by
  have h1 : X ^ d ≤ X ^ (d + 1) := Nat.pow_le_pow_right hX (Nat.le_succ d)
  have h2 : X ≤ X ^ (d + 1) := by
    calc X = X ^ 1 := (Nat.pow_one X).symm
      _ ≤ X ^ (d + 1) := Nat.pow_le_pow_right hX (by omega)
  have h3 : c * X ^ d ≤ c * X ^ (d + 1) := Nat.mul_le_mul_left c h1
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Downward closure of weak automatability under size simulation.** -/
theorem weaklyAutomatable_of_sizeSimulates {Q P : CNFProofSystem}
    (hsim : SizeSimulates Q P) (hQ : WeaklyAutomatable Q) : WeaklyAutomatable P := by
  obtain ⟨c, d, hsim⟩ := hsim
  obtain ⟨cQ, kQ, hQ⟩ := hQ
  refine ⟨cQ * (c + 1) ^ kQ, (d + 1) * kQ, fun n m s => ?_⟩
  obtain ⟨D, hWF, hsz, hsat, href⟩ := hQ n m (c * (s + n + m + 1) ^ d)
  refine ⟨D, hWF, ?_, hsat, fun F hm π hπ => ?_⟩
  · have hX : 1 ≤ n + m + s + 1 := by omega
    have hb := poly_compose_bound c d (n + m + s + 1) hX (n + m) (by omega)
    have heq : s + n + m + 1 = n + m + s + 1 := by omega
    rw [heq] at hsz
    have hpow := Nat.pow_le_pow_left hb kQ
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc D.size ≤ cQ * (n + m + c * (n + m + s + 1) ^ d + 1) ^ kQ := hsz
      _ ≤ cQ * ((c + 1) ^ kQ * (n + m + s + 1) ^ ((d + 1) * kQ)) := Nat.mul_le_mul_left cQ hpow
      _ = cQ * (c + 1) ^ kQ * (n + m + s + 1) ^ ((d + 1) * kQ) := (Nat.mul_assoc _ _ _).symm
  · obtain ⟨π', hπ'⟩ := hsim π
    refine href F hm π' (Nat.le_trans hπ' ?_)
    rw [hm]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

end WeakAutomatability

/-! ## Section 4: Reflection Split CNFs and Pudlák's Reflection–Interpolation Bridge -/

section ReflectionBridge

/-- A **reflection split family** for a CNF proof system `S`: for all `n m s`, a split CNF
`A(x, z) ∧ B(y, z)` whose shared variables `z` are the bit code of an `m`-clause CNF `F` over `n`
variables, such that Alice's side `A(·, code F)` is satisfiable whenever `F` has an
`S`-refutation of size at most `s`, and Bob's side `B(·, code F)` is satisfiable whenever `F`
is satisfiable. Since `S` is sound, the conjunction expresses the reflection principle
`Ref_S(n, m, s)`: no CNF is both satisfiable and refutable. -/
structure ReflectionSplit (S : CNFProofSystem) where
  nA : Nat → Nat → Nat → Nat
  nB : Nat → Nat → Nat → Nat
  split : ∀ n m s : Nat, SplitCNF (nA n m s) (nB n m s) (codeVarCount n m)
  proofSide : ∀ (n m s : Nat) (F : CNF n), F.length = m → ∀ π : S.Proof F, S.size π ≤ s →
    ∃ x : Assignment (nA n m s), (split n m s).evalA x (cnfCode F m) = true
  satSide : ∀ (n m s : Nat) (F : CNF n), F.length = m → ∀ α : Assignment n, F.eval α = true →
    ∃ y : Assignment (nB n m s), (split n m s).evalB y (cnfCode F m) = true

/-- `Q` refutes the reflection split family `R` in polynomial size. -/
def ProvesReflectionPoly (Q : CNFProofSystem) {S : CNFProofSystem} (R : ReflectionSplit S) :
    Prop :=
  ∃ c k : Nat, ∀ n m s : Nat, ∃ π : Q.Proof (R.split n m s).toCNF,
    Q.size π ≤ c * (n + m + s + 1) ^ k

/-- **Pudlák (2003) reflection–interpolation bridge.** If `Q` has polynomial feasible
interpolation and refutes a reflection split family of `S` in polynomial size, then `S` is
weakly automatable: the interpolant of the reflection refutation, evaluated on the code of `F`,
separates satisfiable CNFs from CNFs with short `S`-refutations. -/
theorem short_reflection_plus_feasible_interp_implies_weaklyAutomatable
    {Q S : CNFProofSystem} (hFI : AdmitsPolyFeasibleInterpolation Q) (R : ReflectionSplit S)
    (hR : ProvesReflectionPoly Q R) : WeaklyAutomatable S := by
  obtain ⟨cI, kI, hI⟩ := hFI
  obtain ⟨c, k, hR⟩ := hR
  refine ⟨cI * (c + 1) ^ kI, k * kI, fun n m s => ?_⟩
  obtain ⟨π, hπ⟩ := hR n m s
  obtain ⟨I, hWF, hsz, hA, hB⟩ := hI (R.split n m s) π
  refine ⟨I, hWF, ?_, fun F hm hsat => ?_, fun F hm ρ hρ => ?_⟩
  · have hX : 1 ≤ (n + m + s + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have hb : Q.size π + 1 ≤ (c + 1) * (n + m + s + 1) ^ k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.pow_le_pow_left hb kI
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc I.size ≤ cI * (Q.size π + 1) ^ kI := hsz
      _ ≤ cI * ((c + 1) ^ kI * (n + m + s + 1) ^ (k * kI)) := Nat.mul_le_mul_left cI hpow
      _ = cI * (c + 1) ^ kI * (n + m + s + 1) ^ (k * kI) := (Nat.mul_assoc _ _ _).symm
  · obtain ⟨α, hα⟩ := hsat
    exact hB _ (R.satSide n m s F hm α hα)
  · exact hA _ (R.proofSide n m s F hm ρ hρ)

end ReflectionBridge

section ResKFeasibleInterpolation

open PNP.DAGResolutionWidthSize (negLit dedupLits mem_dedupLits length_dedupLits_le)
open PNP.BoundedDepthFregeAndInterpolation
  (splitVarX splitVarY splitVarZ isVarX isVarY isVarZ isAClause isBClause splitAssign
    splitAssign_varX splitAssign_varY splitAssign_varZ)
open PNP.ResKCoreAndHierarchy
  (ResKTerm ResKDNF isKDNF isKDNF_eq_true_iff isKDNF_clauseToDNF clauseToDNF dnfSize
    one_le_dnfSize dnfSize_clauseToDNF termSize termSubBool termSubBool_eq_true_iff ResKStep
    resKStepsValid resKStepsValid_append resKStepsSymbolSize resKStepsSymbolSize_append
    length_le_resKStepsSymbolSize ResKProof resKSystem ResKBuilder)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_append length_lt_cnfSize)

/-! ### List Position Lookup -/

/-- Index of the first occurrence of `a` in `l` (or `l.length` if absent). -/
def listPos {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then 0 else listPos xs a + 1

/-- If `a ∈ l`, then `listPos l a < l.length`. -/
theorem listPos_lt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → listPos l a < l.length
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [listPos]
      split_ifs with heq
      · exact Nat.zero_lt_succ _
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (heq rfl)
        · exact Nat.succ_lt_succ (listPos_lt hxs)

/-- If `a ∈ l`, then `l[listPos l a]? = some a`. -/
theorem getElem?_listPos {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → l[listPos l a]? = some a
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [listPos]
      split_ifs with heq
      · subst heq; rfl
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (heq rfl)
        · exact getElem?_listPos hxs

/-! ### Generic `Res(k)` Partial-Assignment Restriction -/

/-- Restrict a conjunctive term `t` under partial assignment `ρ`: returns `none` if some literal
of `t` is falsified by `ρ`, otherwise `some` of the unassigned literals of `t`. -/
def restrictTerm {n : Nat} (ρ : Fin n → Option Bool) (t : ResKTerm n) : Option (ResKTerm n) :=
  if t.any (fun l => match ρ l.var with | some b => b != l.sign | none => false) then none
  else some (t.filter (fun l => (ρ l.var).isNone))

/-- Restrict a DNF line `F` under partial assignment `ρ`: returns `none` when some term of `F`
becomes empty (so `F|ρ = ⊤`), otherwise `some` of the restricted non-falsified terms. -/
def restrictDNF {n : Nat} (ρ : Fin n → Option Bool) (F : ResKDNF n) : Option (ResKDNF n) :=
  let ts := F.filterMap (restrictTerm ρ)
  if ts.any (fun t => t.isEmpty) then none else some ts

private theorem restrictTerm_eq_none_iff {n : Nat} (ρ : Fin n → Option Bool) (t : ResKTerm n) :
    restrictTerm ρ t = none ↔ ∃ l ∈ t, ∃ b : Bool, ρ l.var = some b ∧ b ≠ l.sign := by
  dsimp only [restrictTerm]
  split_ifs with h
  · rw [List.any_eq_true] at h
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨l, hl, hmatch⟩ := h
    cases hρ : ρ l.var with
    | none => rw [hρ] at hmatch; cases hmatch
    | some b =>
        rw [hρ] at hmatch
        exact ⟨l, hl, b, hρ, by simpa using hmatch⟩
  · refine ⟨fun hnone => (nomatch hnone), fun ⟨l, hl, b, hρ, hne⟩ => ?_⟩
    exfalso
    apply h
    rw [List.any_eq_true]
    refine ⟨l, hl, ?_⟩
    rw [hρ]
    simpa using hne

private theorem restrictTerm_eq_some_iff {n : Nat} (ρ : Fin n → Option Bool) (t t' : ResKTerm n) :
    restrictTerm ρ t = some t' ↔
      (∀ l ∈ t, ∀ b : Bool, ρ l.var = some b → b = l.sign) ∧
      t' = t.filter (fun l => (ρ l.var).isNone) := by
  dsimp only [restrictTerm]
  split_ifs with h
  · constructor
    · intro hs; cases hs
    · intro ⟨hall, _⟩
      exfalso
      obtain ⟨l, hl, hmatch⟩ := List.any_eq_true.mp h
      cases hρ : ρ l.var with
      | none => rw [hρ] at hmatch; cases hmatch
      | some b =>
          rw [hρ] at hmatch
          have heq := hall l hl b hρ
          simp [heq] at hmatch
  · constructor
    · intro hs
      injection hs with hteq
      refine ⟨fun l hl b hρ => ?_, hteq.symm⟩
      by_contra hne
      apply h
      rw [List.any_eq_true]
      exact ⟨l, hl, by rw [hρ]; simpa using hne⟩
    · intro ⟨_, hteq⟩
      rw [hteq]

private theorem restrictTerm_eq_some_nil_iff {n : Nat} (ρ : Fin n → Option Bool) (t : ResKTerm n) :
    restrictTerm ρ t = some [] ↔ ∀ l ∈ t, ρ l.var = some l.sign := by
  rw [restrictTerm_eq_some_iff]
  constructor
  · intro ⟨hall, hnil⟩ l hl
    cases hρ : ρ l.var with
    | none =>
        have hmem : l ∈ t.filter (fun l => (ρ l.var).isNone) :=
          List.mem_filter.mpr ⟨hl, by simp [hρ]⟩
        rw [← hnil] at hmem
        cases hmem
    | some b => rw [hall l hl b hρ]
  · intro hsat
    refine ⟨fun l hl b hρ => ?_, ?_⟩
    · rw [hsat l hl] at hρ; injection hρ with heq; exact heq.symm
    · symm
      rw [List.filter_eq_nil_iff]
      intro l hl hnone
      rw [hsat l hl] at hnone
      cases hnone

private theorem restrictTerm_length_le {n : Nat} {ρ : Fin n → Option Bool} {t t' : ResKTerm n}
    (h : restrictTerm ρ t = some t') : t'.length ≤ t.length := by
  rw [restrictTerm_eq_some_iff] at h
  rw [h.2]
  exact List.length_filter_le _ _

private theorem restrictTerm_sub {n : Nat} {ρ : Fin n → Option Bool} {u t t' : ResKTerm n}
    (hsub : ∀ l ∈ u, l ∈ t) (ht : restrictTerm ρ t = some t') :
    ∃ u', restrictTerm ρ u = some u' ∧ ∀ l ∈ u', l ∈ t' := by
  rw [restrictTerm_eq_some_iff] at ht
  refine ⟨u.filter (fun l => (ρ l.var).isNone), ?_, ?_⟩
  · exact (restrictTerm_eq_some_iff ρ u _).mpr
      ⟨fun l hl b hρ => ht.1 l (hsub l hl) b hρ, rfl⟩
  · intro l hl
    rw [List.mem_filter] at hl
    rw [ht.2, List.mem_filter]
    exact ⟨hsub l hl.1, hl.2⟩

private theorem restrictDNF_eq_none_iff {n : Nat} (ρ : Fin n → Option Bool) (F : ResKDNF n) :
    restrictDNF ρ F = none ↔ ∃ t ∈ F, restrictTerm ρ t = some [] := by
  dsimp only [restrictDNF]
  split_ifs with h
  · rw [List.any_eq_true] at h
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨u, hu, hnil⟩ := h
    obtain ⟨t, ht, hrt⟩ := List.mem_filterMap.mp hu
    have hu0 : u = [] := List.isEmpty_iff.mp hnil
    exact ⟨t, ht, hu0 ▸ hrt⟩
  · refine ⟨fun hnone => (nomatch hnone), fun ⟨t, ht, hrt⟩ => ?_⟩
    exfalso
    apply h
    rw [List.any_eq_true]
    exact ⟨[], List.mem_filterMap.mpr ⟨t, ht, hrt⟩, rfl⟩

private theorem restrictDNF_eq_some_iff {n : Nat} (ρ : Fin n → Option Bool) (F F' : ResKDNF n) :
    restrictDNF ρ F = some F' ↔
      (∀ t ∈ F, restrictTerm ρ t ≠ some []) ∧ F' = F.filterMap (restrictTerm ρ) := by
  dsimp only [restrictDNF]
  split_ifs with h
  · constructor
    · intro hs; cases hs
    · intro ⟨hall, _⟩
      exfalso
      obtain ⟨u, hu, hnil⟩ := List.any_eq_true.mp h
      obtain ⟨t, ht, hrt⟩ := List.mem_filterMap.mp hu
      have hu0 : u = [] := List.isEmpty_iff.mp hnil
      exact hall t ht (hu0 ▸ hrt)
  · constructor
    · intro hs
      injection hs with hFeq
      refine ⟨fun t ht hrt => h ?_, hFeq.symm⟩
      exact List.any_eq_true.mpr ⟨[], List.mem_filterMap.mpr ⟨t, ht, hrt⟩, rfl⟩
    · intro ⟨_, hFeq⟩
      rw [hFeq]

private theorem restrictDNF_mem_of_mem {n : Nat} {ρ : Fin n → Option Bool} {F F' : ResKDNF n}
    {t t' : ResKTerm n} (hF : restrictDNF ρ F = some F') (ht : t ∈ F)
    (hrt : restrictTerm ρ t = some t') : t' ∈ F' := by
  rw [(restrictDNF_eq_some_iff ρ F F').mp hF |>.2]
  exact List.mem_filterMap.mpr ⟨t, ht, hrt⟩

private theorem restrictDNF_mem_elim {n : Nat} {ρ : Fin n → Option Bool} {F F' : ResKDNF n}
    {t' : ResKTerm n} (hF : restrictDNF ρ F = some F') (ht' : t' ∈ F') :
    ∃ t ∈ F, restrictTerm ρ t = some t' := by
  rw [(restrictDNF_eq_some_iff ρ F F').mp hF |>.2] at ht'
  exact List.mem_filterMap.mp ht'

private theorem restrictDNF_isKDNF {n k : Nat} {ρ : Fin n → Option Bool} {F F' : ResKDNF n}
    (hk : isKDNF k F = true) (hF : restrictDNF ρ F = some F') : isKDNF k F' = true := by
  refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
  obtain ⟨t, ht, hrt⟩ := restrictDNF_mem_elim hF ht'
  exact Nat.le_trans (restrictTerm_length_le hrt) (isKDNF_eq_true_iff.mp hk t ht)

private theorem dnfSize_filterMap_restrictTerm_le {n : Nat} (ρ : Fin n → Option Bool) :
    ∀ F : ResKDNF n, dnfSize (F.filterMap (restrictTerm ρ)) ≤ dnfSize F
  | [] => Nat.le_refl 1
  | t :: ts => by
      have ih := dnfSize_filterMap_restrictTerm_le ρ ts
      dsimp only [List.filterMap_cons, dnfSize]
      cases hrt : restrictTerm ρ t with
      | none =>
          have h1 := one_le_dnfSize (ts.filterMap (restrictTerm ρ))
          dsimp only [termSize]
          omega
      | some t' =>
          have hlen := restrictTerm_length_le hrt
          dsimp only [dnfSize, termSize]
          omega

private theorem restrictDNF_dnfSize_le {n : Nat} {ρ : Fin n → Option Bool} {F F' : ResKDNF n}
    (hF : restrictDNF ρ F = some F') : dnfSize F' ≤ dnfSize F := by
  rw [(restrictDNF_eq_some_iff ρ F F').mp hF |>.2]
  exact dnfSize_filterMap_restrictTerm_le ρ F

@[simp] private theorem restrictDNF_nil {n : Nat} (ρ : Fin n → Option Bool) :
    restrictDNF ρ ([] : ResKDNF n) = some [] := by
  rw [restrictDNF_eq_some_iff]
  exact ⟨fun _ h => (nomatch h), rfl⟩

private theorem restrictDNF_clauseToDNF_of_not_sat {n : Nat} {ρ : Fin n → Option Bool}
    {c : Clause n} (hnsat : ∀ l ∈ c, ρ l.var ≠ some l.sign) :
    restrictDNF ρ (clauseToDNF c) =
      some (clauseToDNF (c.filter (fun l => (ρ l.var).isNone))) := by
  rw [restrictDNF_eq_some_iff]
  refine ⟨fun t ht hnil => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    have hsat := (restrictTerm_eq_some_nil_iff ρ [l]).mp hnil l List.mem_cons_self
    exact hnsat l hl hsat
  · induction c with
    | nil => rfl
    | cons l ls ih =>
        have ih' := ih (fun l' hl' => hnsat l' (List.mem_cons_of_mem _ hl'))
        cases hρ : ρ l.var with
        | none =>
            have hrt : restrictTerm ρ [l] = some [l] := by
              rw [restrictTerm_eq_some_iff]
              refine ⟨fun _ h b hb => ?_, ?_⟩
              · rcases List.mem_singleton.mp h with rfl; rw [hρ] at hb; cases hb
              · simp [hρ]
            dsimp only [clauseToDNF] at ih' ⊢
            rw [List.filter_cons, List.map_cons, List.filterMap_cons, hrt, hρ]
            simpa using ih'
        | some b =>
            have hne : b ≠ l.sign := fun heq =>
              hnsat l List.mem_cons_self (heq ▸ hρ)
            have hrt : restrictTerm ρ [l] = none := by
              rw [restrictTerm_eq_none_iff]
              exact ⟨l, List.mem_cons_self, b, hρ, hne⟩
            dsimp only [clauseToDNF] at ih' ⊢
            rw [List.filter_cons, List.map_cons, List.filterMap_cons, hrt, hρ]
            simpa using ih'

private theorem restrictStep_weaken_valid {n k : Nat} {ρ : Fin n → Option Bool}
    {G₀ G₀' F F' : ResKDNF n}
    (hkF : isKDNF k F' = true)
    (hG₀ : restrictDNF ρ G₀ = some G₀')
    (hF : restrictDNF ρ F = some F')
    (hsub : ∀ t ∈ G₀, ∃ s ∈ F, ∀ l ∈ s, l ∈ t) :
    (isKDNF k F' && G₀'.all (fun t => F'.any (fun s => termSubBool s t))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨hkF, List.all_eq_true.mpr fun t' ht' => ?_⟩
  obtain ⟨t, htG₀, hrt⟩ := restrictDNF_mem_elim hG₀ ht'
  obtain ⟨s, hsF, hst⟩ := hsub t htG₀
  obtain ⟨s', hrs, hsub'⟩ := restrictTerm_sub hst hrt
  exact List.any_eq_true.mpr ⟨s', restrictDNF_mem_of_mem hF hsF hrs,
    termSubBool_eq_true_iff.mpr hsub'⟩

private theorem restrictStep_from_subset_valid {n k : Nat} {ρ : Fin n → Option Bool}
    {G₀ G₀' F F' : ResKDNF n} {t₀ : ResKTerm n}
    (hkF : isKDNF k F' = true)
    (hG₀ : restrictDNF ρ G₀ = some G₀')
    (hF : restrictDNF ρ F = some F')
    (ht₀_none : restrictTerm ρ t₀ = none)
    (hG₀_sub : ∀ s ∈ G₀, s = t₀ ∨ s ∈ F) :
    (isKDNF k F' && G₀'.all (fun t => F'.any (fun s => termSubBool s t))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨hkF, List.all_eq_true.mpr fun s' hs' => ?_⟩
  obtain ⟨s, hsG₀, hrs⟩ := restrictDNF_mem_elim hG₀ hs'
  rcases hG₀_sub s hsG₀ with rfl | hsF
  · rw [ht₀_none] at hrs; cases hrs
  · exact List.any_eq_true.mpr ⟨s', restrictDNF_mem_of_mem hF hsF hrs,
      termSubBool_eq_true_iff.mpr fun _ h => h⟩

private theorem restrictTerm_of_all_true_or {n : Nat} {ρ : Fin n → Option Bool}
    {t₁ t₂ t : ResKTerm n}
    (h1 : ∀ l ∈ t₁, ρ l.var = some l.sign)
    (h2 : ∀ l ∈ t₂, ρ l.var = some l.sign)
    (ht : ∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂) :
    restrictTerm ρ t = some [] := by
  rw [restrictTerm_eq_some_nil_iff]
  intro l hl
  rcases ht l hl with hl1 | hl2
  · exact h1 l hl1
  · exact h2 l hl2

private theorem restrictStep_andIntro_drop_one {n k : Nat} {ρ : Fin n → Option Bool}
    {G₂ G₂' F F' : ResKDNF n} {t₁ t₂ t : ResKTerm n}
    (hkF : isKDNF k F' = true)
    (hG₂ : restrictDNF ρ G₂ = some G₂')
    (hF : restrictDNF ρ F = some F')
    (ht₁_true : restrictTerm ρ t₁ = some [])
    (htF : t ∈ F)
    (htl : ∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂)
    (hG₂_sub : ∀ s ∈ G₂, s = t₂ ∨ s ∈ F) :
    (isKDNF k F' && G₂'.all (fun t => F'.any (fun s => termSubBool s t))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨hkF, List.all_eq_true.mpr fun s' hs' => ?_⟩
  obtain ⟨s, hsG₂, hrs⟩ := restrictDNF_mem_elim hG₂ hs'
  rcases hG₂_sub s hsG₂ with hst | hsF
  · rw [hst] at hrs
    have ht₁_sat := (restrictTerm_eq_some_nil_iff ρ t₁).mp ht₁_true
    have hrs_iff := (restrictTerm_eq_some_iff ρ t₂ s').mp hrs
    have ht_sat : ∀ l ∈ t, ∀ b : Bool, ρ l.var = some b → b = l.sign := by
      intro l hl b hρ
      rcases htl l hl with hl1 | hl2
      · rw [ht₁_sat l hl1] at hρ; injection hρ with heq; exact heq.symm
      · exact hrs_iff.1 l hl2 b hρ
    let t' := t.filter (fun l => (ρ l.var).isNone)
    have hrt : restrictTerm ρ t = some t' :=
      (restrictTerm_eq_some_iff ρ t t').mpr ⟨ht_sat, rfl⟩
    refine List.any_eq_true.mpr ⟨t', restrictDNF_mem_of_mem hF htF hrt,
      termSubBool_eq_true_iff.mpr fun l hl => ?_⟩
    rw [List.mem_filter] at hl
    rcases htl l hl.1 with hl1 | hl2
    · exfalso; rw [ht₁_sat l hl1] at hl; simp at hl
    · rw [hrs_iff.2, List.mem_filter]
      exact ⟨hl2, hl.2⟩
  · exact List.any_eq_true.mpr ⟨s', restrictDNF_mem_of_mem hF hsF hrs,
      termSubBool_eq_true_iff.mpr fun _ h => h⟩

private theorem restrictStep_cut_elim_true {n k : Nat} {ρ : Fin n → Option Bool}
    {G₂ G₂' F F' : ResKDNF n} {t : ResKTerm n}
    (hkF : isKDNF k F' = true)
    (hG₂ : restrictDNF ρ G₂ = some G₂')
    (hF : restrictDNF ρ F = some F')
    (ht_true : restrictTerm ρ t = some [])
    (hG₂_sub : ∀ s ∈ G₂, (∃ l ∈ t, s = [negLit l]) ∨ s ∈ F) :
    (isKDNF k F' && G₂'.all (fun t => F'.any (fun s => termSubBool s t))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨hkF, List.all_eq_true.mpr fun s' hs' => ?_⟩
  obtain ⟨s, hsG₂, hrs⟩ := restrictDNF_mem_elim hG₂ hs'
  rcases hG₂_sub s hsG₂ with ⟨l, hlt, rfl⟩ | hsF
  · exfalso
    have hsat := (restrictTerm_eq_some_nil_iff ρ t).mp ht_true l hlt
    have hne : restrictTerm ρ [negLit l] = none := by
      rw [restrictTerm_eq_none_iff]
      refine ⟨negLit l, List.mem_cons_self, l.sign, hsat, ?_⟩
      rcases l with ⟨v, (_ | _)⟩ <;> simp [negLit]
    rw [hne] at hrs; cases hrs
  · exact List.any_eq_true.mpr ⟨s', restrictDNF_mem_of_mem hF hsF hrs,
      termSubBool_eq_true_iff.mpr fun _ h => h⟩

private def pushStep {k n : Nat} {cnf : CNF n} (b : ResKBuilder k cnf) (s : ResKStep n)
    (hv : s.isValid k cnf b.derived = true) :
    { b' : ResKBuilder k cnf //
      b'.steps = b.steps ++ [s] ∧
      s.dnf ∈ b'.derived ∧
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps = resKStepsSymbolSize b.steps + dnfSize s.dnf } := by
  let r := b.push s hv
  refine ⟨r.val.1, r.property.1, ?_, ?_, ?_⟩
  · exact List.mem_of_getElem? r.property.2.2
  · intro x hx
    dsimp only [ResKBuilder.derived] at hx ⊢
    rw [r.property.1, List.map_append]
    exact List.mem_append_left _ hx
  · rw [r.property.1, resKStepsSymbolSize_append]
    rfl

private theorem restrict_push_weaken {k n : Nat} {G : CNF n} (ρ : Fin n → Option Bool)
    (b : ResKBuilder k G) {s : ResKStep n} {G₀' F' : ResKDNF n}
    (hG₀_mem : G₀' ∈ b.derived)
    (hF : restrictDNF ρ s.dnf = some F')
    (hval : (isKDNF k F' && G₀'.all (fun t => F'.any (fun u => termSubBool u t))) = true) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F'', restrictDNF ρ s.dnf = some F'' → F'' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤ resKStepsSymbolSize b.steps + 2 * dnfSize s.dnf := by
  let j := listPos b.derived G₀'
  let s_new : ResKStep n := .weaken j F'
  have hv_new : s_new.isValid k G b.derived = true := by
    dsimp only [s_new, ResKStep.isValid]
    rw [getElem?_listPos hG₀_mem]
    exact hval
  let r₁ := pushStep b s_new hv_new
  refine ⟨r₁.val, r₁.property.2.2.1, fun F'' hF'' => ?_, ?_⟩
  · rw [hF] at hF''; injection hF'' with heq; subst heq
    exact r₁.property.2.1
  · have hsz := r₁.property.2.2.2
    have hle := restrictDNF_dnfSize_le hF
    dsimp only [s_new, ResKStep.dnf] at hsz
    omega

private theorem restrict_push_none {k n : Nat} {G : CNF n} (ρ : Fin n → Option Bool)
    (b : ResKBuilder k G) {s : ResKStep n} (hF : restrictDNF ρ s.dnf = none) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F', restrictDNF ρ s.dnf = some F' → F' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤ resKStepsSymbolSize b.steps + 2 * dnfSize s.dnf :=
  ⟨b, fun _ h => h, (fun _ h => by rw [hF] at h; cases h), (by omega)⟩

private theorem resK_restrict_axiomClause {k n : Nat} (hk : 1 ≤ k) {G : CNF n}
    (ρ : Fin n → Option Bool) (b : ResKBuilder k G) (c : Clause n)
    (hax : (∃ l ∈ c, ρ l.var = some l.sign) ∨
      ∃ d ∈ G, (∀ l ∈ d, l ∈ c ∧ (ρ l.var).isNone) ∧ d.length ≤ c.length) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F', restrictDNF ρ (ResKStep.axiomClause c).dnf = some F' → F' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤
        resKStepsSymbolSize b.steps + 2 * dnfSize (ResKStep.axiomClause c).dnf := by
  by_cases hsat : ∃ l ∈ c, ρ l.var = some l.sign
  · obtain ⟨l, hl, hρ⟩ := hsat
    have ht : restrictTerm ρ [l] = some [] :=
      (restrictTerm_eq_some_nil_iff ρ [l]).mpr fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact hρ
    exact restrict_push_none ρ b ((restrictDNF_eq_none_iff ρ _).mpr ⟨[l], List.mem_map_of_mem hl, ht⟩)
  · have hnsat : ∀ l ∈ c, ρ l.var ≠ some l.sign := fun l hl hρ => hsat ⟨l, hl, hρ⟩
    rcases hax with hsat' | ⟨d, hdG, hdsub, hdlen⟩
    · exact False.elim (hsat hsat')
    · let c' := c.filter (fun l => (ρ l.var).isNone)
      have hrdnf : restrictDNF ρ (clauseToDNF c) = some (clauseToDNF c') :=
        restrictDNF_clauseToDNF_of_not_sat hnsat
      let s₁ : ResKStep n := .axiomClause d
      have hv₁ : s₁.isValid k G b.derived = true := by
        dsimp only [s₁, ResKStep.isValid]
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hk, decide_eq_true hdG⟩
      let r₁ := pushStep b s₁ hv₁
      let b₁ := r₁.val
      have hb₁_mem : clauseToDNF d ∈ b₁.derived := r₁.property.2.1
      let idx := listPos b₁.derived (clauseToDNF d)
      have hget₁ : b₁.derived[idx]? = some (clauseToDNF d) := getElem?_listPos hb₁_mem
      let s₂ : ResKStep n := .weaken idx (clauseToDNF c')
      have hv₂ : s₂.isValid k G b₁.derived = true := by
        dsimp only [s₂, ResKStep.isValid]
        rw [hget₁, Bool.and_eq_true]
        refine ⟨isKDNF_clauseToDNF hk c', List.all_eq_true.mpr fun t ht => ?_⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
        have hlc' : l ∈ c' := List.mem_filter.mpr (hdsub l hl)
        exact List.any_eq_true.mpr ⟨[l], List.mem_map_of_mem hlc',
          termSubBool_eq_true_iff.mpr fun _ h => h⟩
      let r₂ := pushStep b₁ s₂ hv₂
      refine ⟨r₂.val, fun x hx => r₂.property.2.2.1 _ (r₁.property.2.2.1 x hx),
        fun F' hF' => ?_, ?_⟩
      · dsimp only [ResKStep.dnf] at hF'
        rw [hrdnf] at hF'; injection hF' with hFeq; subst hFeq
        exact r₂.property.2.1
      · have hsz₁ : resKStepsSymbolSize b₁.steps = resKStepsSymbolSize b.steps + dnfSize (clauseToDNF d) :=
          r₁.property.2.2.2
        have hsz₂ : resKStepsSymbolSize r₂.val.steps =
            resKStepsSymbolSize b₁.steps + dnfSize (clauseToDNF c') :=
          r₂.property.2.2.2
        rw [dnfSize_clauseToDNF d] at hsz₁
        rw [dnfSize_clauseToDNF c'] at hsz₂
        have hclen : c'.length ≤ c.length := List.length_filter_le _ _
        dsimp only [ResKStep.dnf]
        rw [dnfSize_clauseToDNF c]
        omega

private theorem resK_restrict_weaken {k n : Nat} {G : CNF n}
    (ρ : Fin n → Option Bool) {prev : List (ResKDNF n)} (b : ResKBuilder k G)
    (hinv : ∀ F ∈ prev, ∀ F', restrictDNF ρ F = some F' → F' ∈ b.derived)
    (idx : Nat) (F : ResKDNF n)
    (hv : (ResKStep.weaken idx F).isValid k G prev = true) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F', restrictDNF ρ (ResKStep.weaken idx F).dnf = some F' → F' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤
        resKStepsSymbolSize b.steps + 2 * dnfSize (ResKStep.weaken idx F).dnf := by
  cases hF : restrictDNF ρ F with
  | none => exact restrict_push_none ρ b hF
  | some F' =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G₀ =>
          rw [hget, Bool.and_eq_true] at hv
          have hkF : isKDNF k F' = true := restrictDNF_isKDNF hv.1 hF
          have hsub : ∀ t ∈ G₀, ∃ s ∈ F, ∀ l ∈ s, l ∈ t := fun t ht =>
            let ⟨s, hs, hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv.2 t ht)
            ⟨s, hs, termSubBool_eq_true_iff.mp hsub⟩
          cases hG₀ : restrictDNF ρ G₀ with
          | none =>
              exfalso
              obtain ⟨t, htG₀, hrt⟩ := (restrictDNF_eq_none_iff ρ G₀).mp hG₀
              obtain ⟨u, huF, hut⟩ := hsub t htG₀
              obtain ⟨u', hru, hu'sub⟩ := restrictTerm_sub hut hrt
              have hu0 : u' = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by cases hu'sub l hl
              exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 u huF (hu0 ▸ hru)
          | some G₀' =>
              exact restrict_push_weaken ρ b (hinv G₀ (List.mem_of_getElem? hget) G₀' hG₀) hF
                (restrictStep_weaken_valid hkF hG₀ hF hsub)

private theorem restrictStep_andIntro_valid {n k : Nat} {ρ : Fin n → Option Bool}
    {G₁ G₁' G₂ G₂' F F' : ResKDNF n} {t₁ t₁' t₂ t₂' t t' : ResKTerm n}
    (hkF : isKDNF k F' = true)
    (hG₁ : restrictDNF ρ G₁ = some G₁') (hG₂ : restrictDNF ρ G₂ = some G₂')
    (hF : restrictDNF ρ F = some F')
    (ht1G1 : t₁ ∈ G₁) (ht2G2 : t₂ ∈ G₂) (htF : t ∈ F)
    (hrt1 : restrictTerm ρ t₁ = some t₁') (hrt2 : restrictTerm ρ t₂ = some t₂')
    (hrt : restrictTerm ρ t = some t')
    (htl : ∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂)
    (hG1sub : ∀ s ∈ G₁, s = t₁ ∨ s ∈ F) (hG2sub : ∀ s ∈ G₂, s = t₂ ∨ s ∈ F) :
    (isKDNF k F' && decide (t₁' ∈ G₁') && decide (t₂' ∈ G₂') && decide (t' ∈ F') &&
      t'.all (fun l => decide (l ∈ t₁') || decide (l ∈ t₂')) &&
      G₁'.all (fun s => decide (s = t₁') || decide (s ∈ F')) &&
      G₂'.all (fun s => decide (s = t₂') || decide (s ∈ F'))) = true := by
  have ht1_iff := (restrictTerm_eq_some_iff ρ t₁ t₁').mp hrt1
  have ht2_iff := (restrictTerm_eq_some_iff ρ t₂ t₂').mp hrt2
  have ht_iff := (restrictTerm_eq_some_iff ρ t t').mp hrt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hkF, restrictDNF_mem_of_mem hG₁ ht1G1 hrt1⟩,
    restrictDNF_mem_of_mem hG₂ ht2G2 hrt2⟩,
    restrictDNF_mem_of_mem hF htF hrt⟩, ?_⟩, ?_⟩, ?_⟩
  · intro l hl
    rw [ht_iff.2, List.mem_filter] at hl
    rcases htl l hl.1 with hl1 | hl2
    · exact Or.inl (by rw [ht1_iff.2, List.mem_filter]; exact ⟨hl1, hl.2⟩)
    · exact Or.inr (by rw [ht2_iff.2, List.mem_filter]; exact ⟨hl2, hl.2⟩)
  · intro s' hs'
    obtain ⟨s₀, hs₀G1, hrs₀⟩ := restrictDNF_mem_elim hG₁ hs'
    rcases hG1sub s₀ hs₀G1 with rfl | hs₀F
    · rw [hrt1] at hrs₀; injection hrs₀ with h; exact Or.inl h.symm
    · exact Or.inr (restrictDNF_mem_of_mem hF hs₀F hrs₀)
  · intro s' hs'
    obtain ⟨s₀, hs₀G2, hrs₀⟩ := restrictDNF_mem_elim hG₂ hs'
    rcases hG2sub s₀ hs₀G2 with rfl | hs₀F
    · rw [hrt2] at hrs₀; injection hrs₀ with h; exact Or.inl h.symm
    · exact Or.inr (restrictDNF_mem_of_mem hF hs₀F hrs₀)

private theorem resK_restrict_andIntro {k n : Nat} {G : CNF n}
    (ρ : Fin n → Option Bool) {prev : List (ResKDNF n)} (b : ResKBuilder k G)
    (hinv : ∀ F ∈ prev, ∀ F', restrictDNF ρ F = some F' → F' ∈ b.derived)
    (i₁ i₂ : Nat) (t₁ t₂ t : ResKTerm n) (F : ResKDNF n)
    (hv : (ResKStep.andIntro i₁ i₂ t₁ t₂ t F).isValid k G prev = true) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F', restrictDNF ρ (ResKStep.andIntro i₁ i₂ t₁ t₂ t F).dnf = some F' → F' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤
        resKStepsSymbolSize b.steps + 2 * dnfSize (ResKStep.andIntro i₁ i₂ t₁ t₂ t F).dnf := by
  cases hF : restrictDNF ρ F with
  | none => exact restrict_push_none ρ b hF
  | some F' =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨hkF0, ht1G1⟩, ht2G2⟩, htF⟩, htl⟩, hG1sub⟩, hG2sub⟩ := hv
              have hkF : isKDNF k F' = true := restrictDNF_isKDNF hkF0 hF
              cases hG₁ : restrictDNF ρ G₁ with
              | none =>
                  obtain ⟨s₁, hs₁, hrs₁⟩ := (restrictDNF_eq_none_iff ρ G₁).mp hG₁
                  have ht₁_true : restrictTerm ρ t₁ = some [] := by
                    rcases hG1sub s₁ hs₁ with rfl | hs₁F
                    · exact hrs₁
                    · exfalso; exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 s₁ hs₁F hrs₁
                  cases hG₂ : restrictDNF ρ G₂ with
                  | none =>
                      exfalso
                      obtain ⟨s₂, hs₂, hrs₂⟩ := (restrictDNF_eq_none_iff ρ G₂).mp hG₂
                      have ht₂_true : restrictTerm ρ t₂ = some [] := by
                        rcases hG2sub s₂ hs₂ with rfl | hs₂F
                        · exact hrs₂
                        · exfalso; exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 s₂ hs₂F hrs₂
                      have hrt_nil := restrictTerm_of_all_true_or
                        ((restrictTerm_eq_some_nil_iff ρ t₁).mp ht₁_true)
                        ((restrictTerm_eq_some_nil_iff ρ t₂).mp ht₂_true) htl
                      exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 t htF hrt_nil
                  | some G₂' =>
                      exact restrict_push_weaken ρ b
                        (hinv G₂ (List.mem_of_getElem? h2) G₂' hG₂) hF
                        (restrictStep_andIntro_drop_one hkF hG₂ hF ht₁_true htF htl hG2sub)
              | some G₁' =>
                  have hG₁_mem := hinv G₁ (List.mem_of_getElem? h1) G₁' hG₁
                  cases hG₂ : restrictDNF ρ G₂ with
                  | none =>
                      obtain ⟨s₂, hs₂, hrs₂⟩ := (restrictDNF_eq_none_iff ρ G₂).mp hG₂
                      have ht₂_true : restrictTerm ρ t₂ = some [] := by
                        rcases hG2sub s₂ hs₂ with rfl | hs₂F
                        · exact hrs₂
                        · exfalso; exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 s₂ hs₂F hrs₂
                      exact restrict_push_weaken ρ b hG₁_mem hF
                        (restrictStep_andIntro_drop_one hkF hG₁ hF ht₂_true htF
                          (fun l hl => (htl l hl).symm) hG1sub)
                  | some G₂' =>
                      have hG₂_mem := hinv G₂ (List.mem_of_getElem? h2) G₂' hG₂
                      cases hrt1 : restrictTerm ρ t₁ with
                      | none =>
                          exact restrict_push_weaken ρ b hG₁_mem hF
                            (restrictStep_from_subset_valid hkF hG₁ hF hrt1 hG1sub)
                      | some t₁' =>
                          cases hrt2 : restrictTerm ρ t₂ with
                          | none =>
                              exact restrict_push_weaken ρ b hG₂_mem hF
                                (restrictStep_from_subset_valid hkF hG₂ hF hrt2 hG2sub)
                          | some t₂' =>
                              have ht1_iff := (restrictTerm_eq_some_iff ρ t₁ t₁').mp hrt1
                              have ht2_iff := (restrictTerm_eq_some_iff ρ t₂ t₂').mp hrt2
                              let t' := t.filter (fun l => (ρ l.var).isNone)
                              have hrt : restrictTerm ρ t = some t' := by
                                rw [restrictTerm_eq_some_iff]
                                refine ⟨fun l hl b hρ => ?_, rfl⟩
                                rcases htl l hl with hl1 | hl2
                                · exact ht1_iff.1 l hl1 b hρ
                                · exact ht2_iff.1 l hl2 b hρ
                              let s_new : ResKStep n :=
                                .andIntro (listPos b.derived G₁') (listPos b.derived G₂') t₁' t₂' t' F'
                              have hv_new : s_new.isValid k G b.derived = true := by
                                dsimp only [s_new, ResKStep.isValid]
                                rw [getElem?_listPos hG₁_mem, getElem?_listPos hG₂_mem]
                                exact restrictStep_andIntro_valid hkF hG₁ hG₂ hF ht1G1 ht2G2 htF
                                  hrt1 hrt2 hrt htl hG1sub hG2sub
                              let r₁ := pushStep b s_new hv_new
                              refine ⟨r₁.val, r₁.property.2.2.1, fun F'' hF'' => ?_, ?_⟩
                              · dsimp only [ResKStep.dnf] at hF''
                                rw [hF] at hF''; injection hF'' with heq; subst heq
                                exact r₁.property.2.1
                              · have hsz := r₁.property.2.2.2
                                have hle := restrictDNF_dnfSize_le hF
                                dsimp only [s_new, ResKStep.dnf] at hsz ⊢; omega

private theorem restrictStep_cut_valid {n k : Nat} {ρ : Fin n → Option Bool}
    {G₁ G₁' G₂ G₂' F F' : ResKDNF n} {t t' : ResKTerm n}
    (hkF : isKDNF k F' = true) (htk : t.length ≤ k)
    (hG₁ : restrictDNF ρ G₁ = some G₁') (hG₂ : restrictDNF ρ G₂ = some G₂')
    (hF : restrictDNF ρ F = some F')
    (hrt : restrictTerm ρ t = some t')
    (hG1sub : ∀ s ∈ G₁, s = t ∨ s ∈ F)
    (hG2sub : ∀ s ∈ G₂, (∃ l ∈ t, s = [negLit l]) ∨ s ∈ F) :
    (isKDNF k F' && decide (t'.length ≤ k) &&
      G₁'.all (fun s => decide (s = t') || decide (s ∈ F')) &&
      G₂'.all (fun s => t'.any (fun l => decide (s = [negLit l])) || decide (s ∈ F'))) = true := by
  have hrt_iff := (restrictTerm_eq_some_iff ρ t t').mp hrt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true]
  refine ⟨⟨⟨hkF, Nat.le_trans (restrictTerm_length_le hrt) htk⟩, ?_⟩, ?_⟩
  · intro s' hs'
    obtain ⟨s₀, hs₀G1, hrs₀⟩ := restrictDNF_mem_elim hG₁ hs'
    rcases hG1sub s₀ hs₀G1 with rfl | hs₀F
    · rw [hrt] at hrs₀; injection hrs₀ with h; exact Or.inl h.symm
    · exact Or.inr (restrictDNF_mem_of_mem hF hs₀F hrs₀)
  · intro s' hs'
    obtain ⟨s₀, hs₀G2, hrs₀⟩ := restrictDNF_mem_elim hG₂ hs'
    rcases hG2sub s₀ hs₀G2 with ⟨l, hlt, rfl⟩ | hs₀F
    · have hrs₀_iff := (restrictTerm_eq_some_iff ρ [negLit l] s').mp hrs₀
      have hl_none : ρ l.var = none := by
        cases hρ : ρ l.var with
        | none => rfl
        | some b =>
            exfalso
            have hb1 := hrt_iff.1 l hlt b hρ
            have hb2 := hrs₀_iff.1 (negLit l) List.mem_cons_self b hρ
            rw [hb1] at hb2
            rcases l with ⟨v, (_ | _)⟩ <;> cases hb2
      have hlt' : l ∈ t' := by
        rw [hrt_iff.2, List.mem_filter]; exact ⟨hlt, by simp [hl_none]⟩
      have hs'eq : s' = [negLit l] := by
        rw [hrs₀_iff.2]; simp [negLit, hl_none]
      exact Or.inl ⟨l, hlt', hs'eq⟩
    · exact Or.inr (restrictDNF_mem_of_mem hF hs₀F hrs₀)

private theorem resK_restrict_cut {k n : Nat} {G : CNF n}
    (ρ : Fin n → Option Bool) {prev : List (ResKDNF n)} (b : ResKBuilder k G)
    (hinv : ∀ F ∈ prev, ∀ F', restrictDNF ρ F = some F' → F' ∈ b.derived)
    (i₁ i₂ : Nat) (t : ResKTerm n) (F : ResKDNF n)
    (hv : (ResKStep.cut i₁ i₂ t F).isValid k G prev = true) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F', restrictDNF ρ (ResKStep.cut i₁ i₂ t F).dnf = some F' → F' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤
        resKStepsSymbolSize b.steps + 2 * dnfSize (ResKStep.cut i₁ i₂ t F).dnf := by
  cases hF : restrictDNF ρ F with
  | none => exact restrict_push_none ρ b hF
  | some F' =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨hkF0, htk⟩, hG1sub⟩, hG2sub⟩ := hv
              have hkF : isKDNF k F' = true := restrictDNF_isKDNF hkF0 hF
              cases hG₁ : restrictDNF ρ G₁ with
              | none =>
                  obtain ⟨s₁, hs₁, hrs₁⟩ := (restrictDNF_eq_none_iff ρ G₁).mp hG₁
                  have ht_true : restrictTerm ρ t = some [] := by
                    rcases hG1sub s₁ hs₁ with rfl | hs₁F
                    · exact hrs₁
                    · exfalso; exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 s₁ hs₁F hrs₁
                  cases hG₂ : restrictDNF ρ G₂ with
                  | none =>
                      exfalso
                      obtain ⟨s₂, hs₂, hrs₂⟩ := (restrictDNF_eq_none_iff ρ G₂).mp hG₂
                      rcases hG2sub s₂ hs₂ with ⟨l, hlt, rfl⟩ | hs₂F
                      · have hsat := (restrictTerm_eq_some_nil_iff ρ t).mp ht_true l hlt
                        have hne : restrictTerm ρ [negLit l] = none := by
                          rw [restrictTerm_eq_none_iff]
                          refine ⟨negLit l, List.mem_cons_self, l.sign, hsat, ?_⟩
                          rcases l with ⟨v, (_ | _)⟩ <;> simp [negLit]
                        rw [hne] at hrs₂; cases hrs₂
                      · exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 s₂ hs₂F hrs₂
                  | some G₂' =>
                      exact restrict_push_weaken ρ b
                        (hinv G₂ (List.mem_of_getElem? h2) G₂' hG₂) hF
                        (restrictStep_cut_elim_true hkF hG₂ hF ht_true hG2sub)
              | some G₁' =>
                  have hG₁_mem := hinv G₁ (List.mem_of_getElem? h1) G₁' hG₁
                  cases hG₂ : restrictDNF ρ G₂ with
                  | none =>
                      obtain ⟨s₂, hs₂, hrs₂⟩ := (restrictDNF_eq_none_iff ρ G₂).mp hG₂
                      have hlt_false : ∃ l ∈ t, ρ l.var = some (!l.sign) := by
                        rcases hG2sub s₂ hs₂ with ⟨l, hlt, rfl⟩ | hs₂F
                        · have hsat := (restrictTerm_eq_some_nil_iff ρ [negLit l]).mp hrs₂
                            (negLit l) List.mem_cons_self
                          exact ⟨l, hlt, hsat⟩
                        · exfalso; exact (restrictDNF_eq_some_iff ρ F F').mp hF |>.1 s₂ hs₂F hrs₂
                      have hrt_none : restrictTerm ρ t = none := by
                        obtain ⟨l, hlt, hρ⟩ := hlt_false
                        rw [restrictTerm_eq_none_iff]
                        exact ⟨l, hlt, !l.sign, hρ, by cases l.sign <;> decide⟩
                      exact restrict_push_weaken ρ b hG₁_mem hF
                        (restrictStep_from_subset_valid hkF hG₁ hF hrt_none hG1sub)
                  | some G₂' =>
                      have hG₂_mem := hinv G₂ (List.mem_of_getElem? h2) G₂' hG₂
                      cases hrt : restrictTerm ρ t with
                      | none =>
                          exact restrict_push_weaken ρ b hG₁_mem hF
                            (restrictStep_from_subset_valid hkF hG₁ hF hrt hG1sub)
                      | some t' =>
                          let s_new : ResKStep n :=
                            .cut (listPos b.derived G₁') (listPos b.derived G₂') t' F'
                          have hv_new : s_new.isValid k G b.derived = true := by
                            dsimp only [s_new, ResKStep.isValid]
                            rw [getElem?_listPos hG₁_mem, getElem?_listPos hG₂_mem]
                            exact restrictStep_cut_valid hkF htk hG₁ hG₂ hF hrt hG1sub hG2sub
                          let r₁ := pushStep b s_new hv_new
                          refine ⟨r₁.val, r₁.property.2.2.1, fun F'' hF'' => ?_, ?_⟩
                          · dsimp only [ResKStep.dnf] at hF''
                            rw [hF] at hF''; injection hF'' with heq; subst heq
                            exact r₁.property.2.1
                          · have hsz := r₁.property.2.2.2
                            have hle := restrictDNF_dnfSize_le hF
                            dsimp only [s_new, ResKStep.dnf] at hsz ⊢; omega

private theorem resK_restrict_step {k n : Nat} (hk : 1 ≤ k) {cnf G : CNF n}
    (ρ : Fin n → Option Bool)
    {prev : List (ResKDNF n)} (b : ResKBuilder k G)
    (hinv : ∀ F ∈ prev, ∀ F', restrictDNF ρ F = some F' → F' ∈ b.derived)
    {s : ResKStep n} (hv : s.isValid k cnf prev = true)
    (hax : ∀ c, s = ResKStep.axiomClause c →
      (∃ l ∈ c, ρ l.var = some l.sign) ∨
      ∃ d ∈ G, (∀ l ∈ d, l ∈ c ∧ (ρ l.var).isNone) ∧ d.length ≤ c.length) :
    ∃ b' : ResKBuilder k G,
      (∀ x ∈ b.derived, x ∈ b'.derived) ∧
      (∀ F', restrictDNF ρ s.dnf = some F' → F' ∈ b'.derived) ∧
      resKStepsSymbolSize b'.steps ≤ resKStepsSymbolSize b.steps + 2 * dnfSize s.dnf := by
  cases s with
  | axiomClause c => exact resK_restrict_axiomClause hk ρ b c (hax c rfl)
  | weaken idx F => exact resK_restrict_weaken ρ b hinv idx F (by simpa [ResKStep.isValid] using hv)
  | andIntro i₁ i₂ t₁ t₂ t F =>
      exact resK_restrict_andIntro ρ b hinv i₁ i₂ t₁ t₂ t F (by simpa [ResKStep.isValid] using hv)
  | cut i₁ i₂ t F =>
      exact resK_restrict_cut ρ b hinv i₁ i₂ t F (by simpa [ResKStep.isValid] using hv)

private theorem resK_restrict_steps {k n : Nat} (hk : 1 ≤ k) {cnf G : CNF n}
    (ρ : Fin n → Option Bool) (steps : List (ResKStep n)) :
    ∀ (prev : List (ResKDNF n)) (b : ResKBuilder k G),
      (∀ F ∈ prev, ∀ F', restrictDNF ρ F = some F' → F' ∈ b.derived) →
      resKStepsValid k cnf prev steps = true →
      (∀ c, ResKStep.axiomClause c ∈ steps →
        (∃ l ∈ c, ρ l.var = some l.sign) ∨
        ∃ d ∈ G, (∀ l ∈ d, l ∈ c ∧ (ρ l.var).isNone) ∧ d.length ≤ c.length) →
      ∃ b' : ResKBuilder k G,
        (∀ x ∈ b.derived, x ∈ b'.derived) ∧
        (∀ F ∈ steps.map ResKStep.dnf, ∀ F', restrictDNF ρ F = some F' → F' ∈ b'.derived) ∧
        resKStepsSymbolSize b'.steps ≤ resKStepsSymbolSize b.steps + 2 * resKStepsSymbolSize steps := by
  induction steps with
  | nil =>
      intro _ b _ _ _
      exact ⟨b, fun _ h => h, (fun _ h => by cases h), (by simp [resKStepsSymbolSize])⟩
  | cons s ss ih =>
      intro prev b hinv hv hax
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have hax_s : ∀ c, s = ResKStep.axiomClause c →
          (∃ l ∈ c, ρ l.var = some l.sign) ∨
          ∃ d ∈ G, (∀ l ∈ d, l ∈ c ∧ (ρ l.var).isNone) ∧ d.length ≤ c.length := by
        intro c hceq
        exact hax c (hceq ▸ List.mem_cons_self)
      obtain ⟨b₁, hb₁_mono, hb₁_s, hb₁_sz⟩ := resK_restrict_step hk ρ b hinv hv.1 hax_s
      have hinv₁ : ∀ F ∈ prev ++ [s.dnf], ∀ F', restrictDNF ρ F = some F' → F' ∈ b₁.derived := by
        intro F hF F' hF'
        rcases List.mem_append.mp hF with hprev | hs
        · exact hb₁_mono _ (hinv F hprev F' hF')
        · rcases List.mem_singleton.mp hs with rfl
          exact hb₁_s F' hF'
      obtain ⟨b', hb'_mono, hb'_mem, hb'_sz⟩ :=
        ih (prev ++ [s.dnf]) b₁ hinv₁ hv.2 (fun c hc => hax c (List.mem_cons_of_mem _ hc))
      refine ⟨b', fun x hx => hb'_mono _ (hb₁_mono _ hx), fun F hF F' hF' => ?_, ?_⟩
      · rcases List.mem_cons.mp hF with rfl | hss
        · exact hb'_mono _ (hb₁_s F' hF')
        · exact hb'_mem F hss F' hF'
      · simp only [resKStepsSymbolSize] at hb'_sz ⊢
        omega

/-- Restrict a `Res(k)` refutation `π` of `cnf` under partial assignment `ρ` into a `Res(k)`
refutation of `G` with at most doubled symbol size, provided every axiom of `π` is either
satisfied by `ρ` or subsumed (after restriction) by a clause in `G` of no greater length. -/
theorem resK_restrict {k n : Nat} (hk : 1 ≤ k) {cnf G : CNF n}
    (ρ : Fin n → Option Bool) (π : ResKProof k cnf)
    (hax : ∀ c, ResKStep.axiomClause c ∈ π.steps →
      (∃ l ∈ c, ρ l.var = some l.sign) ∨
      ∃ d ∈ G, (∀ l ∈ d, l ∈ c ∧ (ρ l.var).isNone) ∧ d.length ≤ c.length) :
    ∃ π' : ResKProof k G, π'.symbolSize ≤ 2 * π.symbolSize := by
  obtain ⟨b', _, hb'_mem, hb'_sz⟩ :=
    resK_restrict_steps hk ρ π.steps [] (ResKBuilder.empty k G) (fun _ h => by cases h) π.valid hax
  have hnil_mem : [] ∈ π.steps.map ResKStep.dnf := by
    rw [← π.last_nil]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
  have hnil_b' : [] ∈ b'.derived := hb'_mem [] hnil_mem [] (restrictDNF_nil ρ)
  let s_last : ResKStep n := .weaken (listPos b'.derived []) []
  have hv_last : s_last.isValid k G b'.derived = true := by
    dsimp only [s_last, ResKStep.isValid]
    rw [getElem?_listPos hnil_b', Bool.and_eq_true]
    exact ⟨PNP.ResKCoreAndHierarchy.isKDNF_nil k, rfl⟩
  rcases pushStep b' s_last hv_last with ⟨b'', hb''_eq, _, _, hb''_sz⟩
  have hne : b''.steps ≠ [] := by
    rw [hb''_eq]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (b''.steps.getLast hne).dnf = [] := by
    have h1 : (b'.steps ++ [s_last]).getLast
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil s_last [])) = s_last := by
      simp
    have heq : b''.steps.getLast hne = s_last := by
      simp only [hb''_eq] at h1 ⊢
      exact h1
    rw [heq]
    rfl
  refine ⟨b''.toProof hne hlast, ?_⟩
  have hsz_empty : resKStepsSymbolSize (ResKBuilder.empty k G).steps = 0 := rfl
  dsimp only [ResKProof.symbolSize, ResKBuilder.toProof]
  dsimp only [s_last, ResKStep.dnf, dnfSize] at hb''_sz
  rw [hsz_empty, Nat.zero_add] at hb'_sz
  omega

/-! ### Variable Renaming, Used-Clause / Used-Variable Extraction, and Push-Forward -/

/-- Rename the variable of a literal via `f`. -/
def mapLit {n m : Nat} (f : Fin n → Fin m) (l : Lit n) : Lit m :=
  ⟨f l.var, l.sign⟩

/-- Rename all variables of a clause (or term) via `f`. -/
def mapClause {n m : Nat} (f : Fin n → Fin m) (c : Clause n) : Clause m :=
  c.map (mapLit f)

/-- Rename all variables of a DNF line via `f`. -/
def mapDNF {n m : Nat} (f : Fin n → Fin m) (F : ResKDNF n) : ResKDNF m :=
  F.map (mapClause f)

/-- Rename all variables of a CNF formula via `f`. -/
def mapCNF {n m : Nat} (f : Fin n → Fin m) (cnf : CNF n) : CNF m :=
  cnf.map (mapClause f)

/-- Rename all variables of a `ResKStep` via `f`. -/
def mapStep {n m : Nat} (f : Fin n → Fin m) : ResKStep n → ResKStep m
  | .axiomClause c => .axiomClause (mapClause f c)
  | .weaken idx F => .weaken idx (mapDNF f F)
  | .andIntro i₁ i₂ t₁ t₂ t F =>
      .andIntro i₁ i₂ (mapClause f t₁) (mapClause f t₂) (mapClause f t) (mapDNF f F)
  | .cut i₁ i₂ t F => .cut i₁ i₂ (mapClause f t) (mapDNF f F)

@[simp] private theorem mapStep_dnf {n m : Nat} (f : Fin n → Fin m) (s : ResKStep n) :
    (mapStep f s).dnf = mapDNF f s.dnf := by
  cases s <;> simp [mapStep, ResKStep.dnf, clauseToDNF, mapDNF, mapClause]

private theorem mapLit_negLit {n m : Nat} (f : Fin n → Fin m) (l : Lit n) :
    mapLit f (negLit l) = negLit (mapLit f l) := rfl

private theorem isKDNF_mapDNF {n m : Nat} (f : Fin n → Fin m) (k : Nat) (F : ResKDNF n) :
    isKDNF k (mapDNF f F) = isKDNF k F := by
  dsimp only [isKDNF, mapDNF]
  rw [List.all_map]
  congr 1; funext t
  simp [mapClause]

private theorem termSubBool_mapClause {n m : Nat} (f : Fin n → Fin m) {s t : ResKTerm n}
    (h : termSubBool s t = true) : termSubBool (mapClause f s) (mapClause f t) = true := by
  rw [termSubBool_eq_true_iff] at h ⊢
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  exact List.mem_map_of_mem (h l₀ hl₀)

private theorem mapStep_isValid {n m : Nat} (f : Fin n → Fin m) {k : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n} (hv : s.isValid k cnf prev = true) :
    (mapStep f s).isValid k (mapCNF f cnf) (prev.map (mapDNF f)) = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      dsimp only [mapStep, ResKStep.isValid]
      rw [Bool.and_eq_true]
      exact ⟨hv.1, decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.2))⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget, Bool.and_eq_true] at hv
          dsimp only [mapStep, ResKStep.isValid]
          rw [List.getElem?_map, hget]
          simp only [Option.map_some, Bool.and_eq_true, isKDNF_mapDNF]
          refine ⟨hv.1, List.all_eq_true.mpr fun t' ht' => ?_⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          obtain ⟨u, hu, hut⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv.2 t ht)
          exact List.any_eq_true.mpr ⟨mapClause f u, List.mem_map_of_mem hu,
            termSubBool_mapClause f hut⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨hkF, ht1⟩, ht2⟩, htf⟩, htl⟩, hG1⟩, hG2⟩ := hv
              dsimp only [mapStep, ResKStep.isValid]
              rw [List.getElem?_map, h1, List.getElem?_map, h2]
              simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true, isKDNF_mapDNF]
              refine ⟨⟨⟨⟨⟨⟨hkF, List.mem_map_of_mem ht1⟩, List.mem_map_of_mem ht2⟩,
                List.mem_map_of_mem htf⟩, ?_⟩, ?_⟩, ?_⟩
              · intro l' hl'
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                rcases htl l hl with h | h
                · exact Or.inl (List.mem_map_of_mem h)
                · exact Or.inr (List.mem_map_of_mem h)
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG1 s hs with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem h)
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG2 s hs with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem h)
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨hkF, htk⟩, hG1⟩, hG2⟩ := hv
              dsimp only [mapStep, ResKStep.isValid]
              rw [List.getElem?_map, h1, List.getElem?_map, h2]
              simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, Bool.or_eq_true, List.any_eq_true, isKDNF_mapDNF]
              refine ⟨⟨⟨hkF, by simpa [mapClause] using htk⟩, ?_⟩, ?_⟩
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG1 s hs with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem h)
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG2 s hs with ⟨l, hl, rfl⟩ | h
                · exact Or.inl ⟨mapLit f l, List.mem_map_of_mem hl, rfl⟩
                · exact Or.inr (List.mem_map_of_mem h)

private theorem resKStepsValid_map {n m : Nat} (f : Fin n → Fin m) (k : Nat) (cnf : CNF n)
    (steps : List (ResKStep n)) :
    ∀ prev : List (ResKDNF n),
      resKStepsValid k cnf prev steps = true →
      resKStepsValid k (mapCNF f cnf) (prev.map (mapDNF f)) (steps.map (mapStep f)) = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, resKStepsValid, Bool.and_eq_true]
      refine ⟨mapStep_isValid f hv.1, ?_⟩
      have h := ih (prev ++ [s.dnf]) hv.2
      rwa [List.map_append, List.map_singleton, ← mapStep_dnf] at h

private theorem dnfSize_mapDNF {n m : Nat} (f : Fin n → Fin m) :
    ∀ F : ResKDNF n, dnfSize (mapDNF f F) = dnfSize F
  | [] => rfl
  | t :: ts => by
      dsimp only [mapDNF]
      rw [List.map_cons, dnfSize, dnfSize, termSize, termSize, mapClause, List.length_map]
      exact congrArg (t.length + 1 + ·) (dnfSize_mapDNF f ts)

private theorem resKStepsSymbolSize_map {n m : Nat} (f : Fin n → Fin m) :
    ∀ ss : List (ResKStep n), resKStepsSymbolSize (ss.map (mapStep f)) = resKStepsSymbolSize ss
  | [] => rfl
  | s :: ss => by
      rw [List.map_cons, resKStepsSymbolSize, resKStepsSymbolSize, mapStep_dnf, dnfSize_mapDNF,
        resKStepsSymbolSize_map f ss]

/-- Map every variable in a `Res(k)` refutation via `f` (no injectivity required for validity),
preserving `symbolSize` identically. -/
def resK_mapVar {k n m : Nat} {cnf : CNF n} (f : Fin n → Fin m) (π : ResKProof k cnf) :
    ResKProof k (mapCNF f cnf) where
  steps := π.steps.map (mapStep f)
  valid := resKStepsValid_map f k cnf π.steps [] π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_map, mapStep_dnf, π.last_nil]
    rfl

private theorem resK_mapVar_symbolSize {k n m : Nat} {cnf : CNF n} (f : Fin n → Fin m)
    (π : ResKProof k cnf) : (resK_mapVar f π).symbolSize = π.symbolSize := by
  dsimp only [resK_mapVar, ResKProof.symbolSize]
  rw [resKStepsSymbolSize_map]

/-- Axiom clauses actually used in a list of `ResKStep`s. -/
def usedAxioms {n : Nat} : List (ResKStep n) → List (Clause n)
  | [] => []
  | .axiomClause c :: ss => c :: usedAxioms ss
  | _ :: ss => usedAxioms ss

private theorem mem_usedAxioms_iff {n : Nat} {c : Clause n} :
    ∀ {ss : List (ResKStep n)}, c ∈ usedAxioms ss ↔ ResKStep.axiomClause c ∈ ss
  | [] => by simp [usedAxioms]
  | s :: ss => by
      cases s with
      | axiomClause c₀ =>
          simp only [usedAxioms, List.mem_cons, ResKStep.axiomClause.injEq, mem_usedAxioms_iff]
      | weaken _ _ =>
          simp only [usedAxioms, List.mem_cons, mem_usedAxioms_iff]
          exact ⟨Or.inr, fun h => h.elim (fun he => by cases he) id⟩
      | andIntro _ _ _ _ _ _ =>
          simp only [usedAxioms, List.mem_cons, mem_usedAxioms_iff]
          exact ⟨Or.inr, fun h => h.elim (fun he => by cases he) id⟩
      | cut _ _ _ _ =>
          simp only [usedAxioms, List.mem_cons, mem_usedAxioms_iff]
          exact ⟨Or.inr, fun h => h.elim (fun he => by cases he) id⟩

private theorem usedAxioms_length_le {n : Nat} :
    ∀ ss : List (ResKStep n), (usedAxioms ss).length ≤ ss.length
  | [] => Nat.le_refl 0
  | s :: ss => by
      have ih := usedAxioms_length_le ss
      cases s <;> simp [usedAxioms] <;> omega

private theorem cnfSize_usedAxioms_le {n : Nat} :
    ∀ ss : List (ResKStep n), cnfSize (usedAxioms ss) ≤ resKStepsSymbolSize ss
  | [] => Nat.le_refl 0
  | s :: ss => by
      have ih := cnfSize_usedAxioms_le ss
      cases s with
      | axiomClause c =>
          dsimp only [usedAxioms, cnfSize, resKStepsSymbolSize, ResKStep.dnf]
          rw [dnfSize_clauseToDNF]
          omega
      | weaken _ _ | andIntro _ _ _ _ _ _ | cut _ _ _ _ =>
          dsimp only [usedAxioms, resKStepsSymbolSize]
          omega

/-- Variables appearing in a term. -/
def termVars {n : Nat} (t : ResKTerm n) : List (Fin n) :=
  t.map Lit.var

/-- Variables appearing in a DNF line. -/
def dnfVars {n : Nat} (F : ResKDNF n) : List (Fin n) :=
  F.flatMap termVars

/-- Variables appearing in any field of a `ResKStep`. -/
def stepVars {n : Nat} : ResKStep n → List (Fin n)
  | .axiomClause c => c.map Lit.var
  | .weaken _ F => dnfVars F
  | .andIntro _ _ t₁ t₂ t F => termVars t₁ ++ termVars t₂ ++ termVars t ++ dnfVars F
  | .cut _ _ t F => termVars t ++ dnfVars F

/-- All variable occurrences across a sequence of `ResKStep`s. -/
def stepsVars {n : Nat} (steps : List (ResKStep n)) : List (Fin n) :=
  steps.flatMap stepVars

private theorem dnfVars_length_le {n : Nat} : ∀ F : ResKDNF n, (dnfVars F).length ≤ dnfSize F
  | [] => Nat.zero_le 1
  | t :: ts => by
      have ih := dnfVars_length_le ts
      dsimp only [dnfVars] at ih
      dsimp only [dnfVars, dnfSize, termSize]
      rw [List.flatMap_cons, List.length_append]
      dsimp only [termVars]
      rw [List.length_map]
      omega

private theorem stepVars_length_le {k n : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n}
    (hprev : ∀ G ∈ prev, isKDNF k G = true)
    (hv : s.isValid k cnf prev = true) :
    (stepVars s).length ≤ 3 * k + dnfSize s.dnf := by
  cases s with
  | axiomClause c =>
      dsimp only [stepVars, ResKStep.dnf]
      rw [List.length_map, dnfSize_clauseToDNF]
      omega
  | weaken _ F =>
      dsimp only [stepVars, ResKStep.dnf]
      have h := dnfVars_length_le F
      omega
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              obtain ⟨⟨⟨⟨⟨⟨hkF, ht1⟩, ht2⟩, ht⟩, _⟩, _⟩, _⟩ := hv
              have hk1 := isKDNF_eq_true_iff.mp (hprev G₁ (List.mem_of_getElem? h1)) t₁ ht1
              have hk2 := isKDNF_eq_true_iff.mp (hprev G₂ (List.mem_of_getElem? h2)) t₂ ht2
              have hkt := isKDNF_eq_true_iff.mp hkF t ht
              have hF := dnfVars_length_le F
              dsimp only [stepVars, ResKStep.dnf, termVars]
              simp only [List.length_append, List.length_map]
              omega
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have htk : t.length ≤ k := hv.1.1.2
              have hF := dnfVars_length_le F
              dsimp only [stepVars, ResKStep.dnf, termVars]
              rw [List.length_append, List.length_map]
              omega

private theorem stepsVars_length_le {k n : Nat} (cnf : CNF n) (steps : List (ResKStep n)) :
    ∀ prev : List (ResKDNF n),
      (∀ G ∈ prev, isKDNF k G = true) →
      resKStepsValid k cnf prev steps = true →
      (stepsVars steps).length ≤ 3 * k * steps.length + resKStepsSymbolSize steps := by
  induction steps with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons s ss ih =>
      intro prev hprev hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have hs_len := stepVars_length_le hprev hv.1
      have hprev' : ∀ G ∈ prev ++ [s.dnf], isKDNF k G = true := fun G hG => by
        rcases List.mem_append.mp hG with h1 | h2
        · exact hprev G h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact PNP.ResKCoreAndHierarchy.ResKStep.isKDNF_of_valid hv.1
      have ih' := ih (prev ++ [s.dnf]) hprev' hv.2
      dsimp only [stepsVars, resKStepsSymbolSize] at ih' ⊢
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem mem_stepsVars_of_axiomClause {n : Nat} {steps : List (ResKStep n)}
    {c : Clause n} (hc : ResKStep.axiomClause c ∈ steps) {l : Lit n} (hl : l ∈ c) :
    l.var ∈ stepsVars steps := by
  refine List.mem_flatMap.mpr ⟨.axiomClause c, hc, ?_⟩
  exact List.mem_map_of_mem hl

/-- Extract the shared `z`-variable index from `v : Fin (nA + nB + nZ)` when `nA + nB ≤ v.val`. -/
def extractZVar (nA nB nZ : Nat) (v : Fin (nA + nB + nZ)) : Option (Fin nZ) :=
  if h : nA + nB ≤ v.val then some ⟨v.val - (nA + nB), by omega⟩ else none

private theorem splitVarZ_extractZVar {nA nB nZ : Nat} {v : Fin (nA + nB + nZ)}
    {z : Fin nZ} (h : extractZVar nA nB nZ v = some z) :
    splitVarZ nA nB nZ z = v := by
  dsimp only [extractZVar] at h
  split_ifs at h with hge
  injection h with hz
  ext
  rw [← hz]
  dsimp only [splitVarZ]
  omega

private theorem extractZVar_splitVarZ {nA nB nZ : Nat} (z : Fin nZ) :
    extractZVar nA nB nZ (splitVarZ nA nB nZ z) = some z := by
  dsimp only [extractZVar, splitVarZ]
  have hge : nA + nB ≤ nA + nB + z.val := by omega
  simp only [hge, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- Map a variable into `Fin (U.length + 1)` by its first position in `U`. -/
def renameToList {n : Nat} (U : List (Fin n)) (v : Fin n) : Fin (U.length + 1) :=
  ⟨min (listPos U v) U.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Push an assignment `α : Assignment n` forward along `U` to `Assignment (U.length + 1)`. -/
def pushAssign {n : Nat} (U : List (Fin n)) (α : Assignment n) : Assignment (U.length + 1) :=
  fun v => match U[v.val]? with | some u => α u | none => false

private theorem pushAssign_renameToList {n : Nat} (U : List (Fin n)) (α : Assignment n)
    {v : Fin n} (hv : v ∈ U) : pushAssign U α (renameToList U v) = α v := by
  have hlt : listPos U v < U.length := listPos_lt hv
  have hmin : min (listPos U v) U.length = listPos U v := Nat.min_eq_left (Nat.le_of_lt hlt)
  dsimp only [pushAssign, renameToList]
  rw [hmin, getElem?_listPos hv]

private theorem mapClause_eval_pushAssign {n : Nat} (U : List (Fin n)) (α : Assignment n)
    {c : Clause n} (hc : ∀ l ∈ c, l.var ∈ U) :
    (mapClause (renameToList U) c).eval (pushAssign U α) = c.eval α := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [mapClause] at ih ⊢
      rw [List.map_cons, PNP.PigeonholeTreeResolution.Clause.eval_cons]
      have hl : (mapLit (renameToList U) l).eval (pushAssign U α) = l.eval α := by
        dsimp only [PNP.PigeonholeTreeResolution.Lit.eval, mapLit]
        rw [pushAssign_renameToList U α (hc l List.mem_cons_self)]
      rw [hl, ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]
      rfl

private theorem mapCNF_eval_pushAssign {n : Nat} (U : List (Fin n)) (α : Assignment n)
    {cnf : CNF n} (hcnf : ∀ c ∈ cnf, ∀ l ∈ c, l.var ∈ U) :
    (mapCNF (renameToList U) cnf).eval (pushAssign U α) = cnf.eval α := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [mapCNF, PNP.PigeonholeTreeResolution.CNF.eval] at ih ⊢
      rw [List.map_cons, List.all_cons]
      rw [mapClause_eval_pushAssign U α (hcnf c List.mem_cons_self),
        ih (fun c' hc' => hcnf c' (List.mem_cons_of_mem _ hc'))]
      rfl

/-! ### Krajíček–Pudlák Theorem for `Res(k)`: Weak Automatability Implies Feasible Interpolation -/

private def unitCNF {nA nB nZ : Nat} (Z_used : List (Fin nZ)) (γ : Assignment nZ) :
    CNF (nA + nB + nZ) :=
  Z_used.map fun z => [⟨splitVarZ nA nB nZ z, γ z⟩]

private def codeWireFor {nA nB nZ n_T : Nat} (A_ren : CNF n_T)
    (Z_used : List (Fin nZ)) (renameVar : Fin (nA + nB + nZ) → Fin n_T)
    (hn_T : 0 < n_T) (m_T : Nat) (v : Fin (codeVarCount n_T m_T)) : InputWire nZ :=
  let j := v.val / 2 / n_T
  let i : Fin n_T := ⟨v.val / 2 % n_T, Nat.mod_lt _ hn_T⟩
  let b : Bool := v.val % 2 == 1
  if j < A_ren.length then
    .const (decide ((⟨i, b⟩ : Lit n_T) ∈ A_ren.getD j []))
  else
    match Z_used[j - A_ren.length]? with
    | some z =>
        if i = renameVar (splitVarZ nA nB nZ z) then .lit z b
        else .const false
    | none => .const false

private theorem substAssign_codeWireFor {nA nB nZ n_T : Nat} (A_ren : CNF n_T)
    (Z_used : List (Fin nZ)) (renameVar : Fin (nA + nB + nZ) → Fin n_T)
    (hn_T : 0 < n_T) (m_T : Nat) (γ : Assignment nZ) :
    substAssign (codeWireFor A_ren Z_used renameVar hn_T m_T) γ =
      cnfCode (A_ren ++ mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)) m_T := by
  funext v
  dsimp only [substAssign, codeWireFor, cnfCode]
  simp only [hn_T, ↓reduceDIte]
  set j := v.val / 2 / n_T
  set i : Fin n_T := ⟨v.val / 2 % n_T, Nat.mod_lt _ hn_T⟩
  set b : Bool := v.val % 2 == 1
  set Z_ren := mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)
  by_cases hj : j < A_ren.length
  · simp only [hj, ↓reduceIte, InputWire.eval]
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hj]
  · simp only [hj, ↓reduceIte]
    have hj_ge : A_ren.length ≤ j := Nat.le_of_not_lt hj
    have hgetD_app : (A_ren ++ Z_ren).getD j [] = Z_ren.getD (j - A_ren.length) [] := by
      by_cases hlt : j < (A_ren ++ Z_ren).length
      · rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hj_ge]
        have hlt' : j - A_ren.length < Z_ren.length := by
          rw [List.length_append] at hlt; omega
        rw [List.getD_eq_getElem _ _ hlt']
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
        have hge' : Z_ren.length ≤ j - A_ren.length := by
          rw [List.length_append] at hlt; omega
        rw [List.getD_eq_default _ _ hge']
    rw [hgetD_app]
    have hZ_eq : Z_ren = Z_used.map (fun z => [⟨renameVar (splitVarZ nA nB nZ z), γ z⟩]) := by
      dsimp only [Z_ren, mapCNF, unitCNF, mapClause, mapLit]
      rw [List.map_map]
      rfl
    cases hz : Z_used[j - A_ren.length]? with
    | none =>
        simp only [hz]
        have hge' : Z_ren.length ≤ j - A_ren.length := by
          have hlen : Z_ren.length = Z_used.length := by rw [hZ_eq, List.length_map]
          rw [hlen]
          exact List.getElem?_eq_none_iff.mp hz
        rw [List.getD_eq_default _ _ hge']
        rfl
    | some z =>
        simp only [hz]
        have hlt' : j - A_ren.length < Z_ren.length := by
          have h1 := (List.getElem?_eq_some_iff.mp hz).1
          rw [hZ_eq, List.length_map]; exact h1
        have hgetZ : Z_ren.getD (j - A_ren.length) [] =
            [⟨renameVar (splitVarZ nA nB nZ z), γ z⟩] := by
          rw [List.getD_eq_getElem _ _ hlt']
          have hget? : Z_ren[j - A_ren.length]? =
              some [⟨renameVar (splitVarZ nA nB nZ z), γ z⟩] := by
            rw [hZ_eq, List.getElem?_map, hz]; rfl
          exact Option.some.inj (by rw [← List.getElem?_eq_getElem hlt', hget?])
        rw [hgetZ]
        split_ifs with heq
        · simp only [InputWire.eval, List.mem_singleton, Lit.mk.injEq, heq, true_and]
          cases γ z <;> cases b <;> rfl
        · simp only [InputWire.eval, List.mem_singleton, Lit.mk.injEq]
          exact (decide_eq_false (fun h => heq h.1)).symm

private theorem mem_cnf_of_axiomClause {k n : Nat} {cnf : CNF n} {c : Clause n} :
    ∀ (steps : List (ResKStep n)) (prev : List (ResKDNF n)),
      resKStepsValid k cnf prev steps = true →
      ResKStep.axiomClause c ∈ steps → c ∈ cnf
  | [], _, _, h => by cases h
  | s :: ss, prev, hv, hs => by
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hs with rfl | hss
      · have h1 := hv.1
        dsimp only [ResKStep.isValid] at h1
        rw [Bool.and_eq_true] at h1
        exact of_decide_eq_true h1.2
      · exact mem_cnf_of_axiomClause ss (prev ++ [s.dnf]) hv.2 hss

/-- **Krajíček–Pudlák theorem for `Res(k)` (`k ≥ 1`):** if `resKSystem k` is weakly automatable,
then `resKSystem k` admits polynomial feasible interpolation. -/
theorem feasibleInterpolation_of_weaklyAutomatable_resK (k : Nat) (hk : 1 ≤ k) :
    WeaklyAutomatable (resKSystem k) → AdmitsPolyFeasibleInterpolation (resKSystem k) := by
  rintro ⟨cW, dW, hWA⟩
  refine ⟨cW * (6 * k + 5) ^ dW + 1, dW, fun {nA nB nZ} split π => ?_⟩
  let U := dedupLits (stepsVars π.steps)
  let A_used := (usedAxioms π.steps).filter (fun c => decide (c ∈ split.clausesA))
  let Z_used := U.filterMap (extractZVar nA nB nZ)
  let n_T := U.length + 1
  let m_T := A_used.length + Z_used.length
  let s_T := 2 * π.symbolSize
  let renameVar := renameToList U
  let A_ren := mapCNF renameVar A_used
  have hn_T : 0 < n_T := Nat.succ_pos _
  obtain ⟨D, hD_wf, hD_sz, hD_sat, hD_ref⟩ := hWA n_T m_T s_T
  let σ := codeWireFor A_ren Z_used renameVar hn_T m_T
  let I := circuitNegate (circuitSubst D σ)
  refine ⟨I, circuitNegate_wf (circuitSubst_wf hD_wf σ), ?_, fun γ hA => ?_, fun γ hB => ?_⟩
  · have hU_len : U.length ≤ 3 * k * π.symbolSize + π.symbolSize := by
      have hd : U.length ≤ (stepsVars π.steps).length := length_dedupLits_le (stepsVars π.steps)
      have hv := stepsVars_length_le split.toCNF π.steps [] (fun _ h => by cases h) π.valid
      have hln : π.steps.length ≤ π.symbolSize := Nat.le_of_lt π.lineCount_lt_symbolSize
      have hsz : resKStepsSymbolSize π.steps ≤ π.symbolSize := by
        dsimp only [ResKProof.symbolSize]; omega
      have h1 : 3 * k * π.steps.length ≤ 3 * k * π.symbolSize := Nat.mul_le_mul_left _ hln
      omega
    have hA_len : A_used.length ≤ π.symbolSize := by
      have h1 : A_used.length ≤ (usedAxioms π.steps).length := List.length_filter_le _ _
      have h2 := usedAxioms_length_le π.steps
      have h3 := π.lineCount_lt_symbolSize
      dsimp only [ResKProof.lineCount] at h3; omega
    have hZ_len : Z_used.length ≤ U.length := List.length_filterMap_le _ _
    have hsum : n_T + m_T + s_T + 1 ≤ (6 * k + 5) * (π.symbolSize + 1) := by
      dsimp only [n_T, m_T, s_T]
      have hexp : (6 * k + 5) * (π.symbolSize + 1) =
          2 * (3 * k * π.symbolSize) + 5 * π.symbolSize + 6 * k + 5 := by
        ring
      omega
    have hpow := Nat.mul_le_mul_left cW (Nat.pow_le_pow_left hsum dW)
    rw [Nat.mul_pow] at hpow
    have h1pow : 1 ≤ (π.symbolSize + 1) ^ dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hI_sz : I.size = D.size + 1 := by
      dsimp only [I]; rw [circuitNegate_size, circuitSubst_size]
    change I.size ≤ (cW * (6 * k + 5) ^ dW + 1) * ((resKSystem k).size π + 1) ^ dW
    dsimp only [resKSystem]
    rw [Nat.add_mul, Nat.one_mul]
    have hD_le := Nat.le_trans hD_sz hpow
    rw [← Nat.mul_assoc] at hD_le
    omega
  · obtain ⟨x, hx⟩ := hA
    let α := splitAssign x (fun _ : Fin nB => false) γ
    let G : CNF (nA + nB + nZ) := A_used ++ unitCNF (nA := nA) (nB := nB) Z_used γ
    let T_γ : CNF n_T := A_ren ++ mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)
    have hG_eval : PNP.PigeonholeTreeResolution.CNF.eval G α = true := by
      rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_append.mp hc with hcA | hcZ
      · have hcA' : c ∈ split.clausesA := of_decide_eq_true (List.mem_filter.mp hcA).2
        have hx' : split.clausesA.eval α = true := hx
        exact (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp hx' c hcA'
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hcZ
        refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
          ⟨⟨splitVarZ nA nB nZ z, γ z⟩, List.mem_cons_self, ?_⟩
        dsimp only [PNP.PigeonholeTreeResolution.Lit.eval, α]
        rw [splitAssign_varZ]
        cases γ z <;> rfl
    have hG_vars : ∀ c ∈ G, ∀ l ∈ c, l.var ∈ U := by
      intro c hc l hl
      rcases List.mem_append.mp hc with hcA | hcZ
      · have hax : ResKStep.axiomClause c ∈ π.steps :=
          mem_usedAxioms_iff.mp (List.mem_filter.mp hcA).1
        exact mem_dedupLits.mpr (mem_stepsVars_of_axiomClause hax hl)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hcZ
        rcases List.mem_singleton.mp hl with rfl
        obtain ⟨v, hvU, hvz⟩ := List.mem_filterMap.mp hz
        rwa [splitVarZ_extractZVar hvz]
    have hT_eq : mapCNF renameVar G = T_γ := by
      dsimp only [G, T_γ, A_ren, mapCNF]
      rw [List.map_append]
    have hT_eval : T_γ.eval (pushAssign U α) = true := by
      rw [← hT_eq, mapCNF_eval_pushAssign U α hG_vars, hG_eval]
    have hT_len : T_γ.length = m_T := by
      dsimp only [T_γ, A_ren, mapCNF, unitCNF, m_T]
      simp [List.length_append, List.length_map]
    have hD_true := hD_sat T_γ hT_len ⟨pushAssign U α, hT_eval⟩
    dsimp only [I]
    rw [circuitNegate_eval, circuitSubst_eval, substAssign_codeWireFor]
    rw [show A_ren ++ mapCNF renameVar (unitCNF Z_used γ) = T_γ from rfl, hD_true]
    rfl
  · obtain ⟨y, hy⟩ := hB
    let ρ : Fin (nA + nB + nZ) → Option Bool := fun v =>
      if h : isVarY nA nB nZ v = true then
        have hlt : v.val - nA < nB := by
          dsimp only [isVarY] at h
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          omega
        some (y ⟨v.val - nA, hlt⟩)
      else none
    let G := A_used ++ unitCNF (nA := nA) (nB := nB) Z_used γ
    have hax : ∀ c, ResKStep.axiomClause c ∈ π.steps →
        (∃ l ∈ c, ρ l.var = some l.sign) ∨
        ∃ d ∈ G, (∀ l ∈ d, l ∈ c ∧ (ρ l.var).isNone) ∧ d.length ≤ c.length := by
      intro c hc_step
      by_cases hcA : c ∈ split.clausesA
      · right
        have hcA_used : c ∈ A_used :=
          List.mem_filter.mpr ⟨mem_usedAxioms_iff.mpr hc_step, decide_eq_true hcA⟩
        refine ⟨c, List.mem_append_left _ hcA_used, fun l hl => ⟨hl, ?_⟩, Nat.le_refl _⟩
        have hisA := split.onlyXZ c hcA
        have hny : isVarY nA nB nZ l.var = false := by
          have h := List.all_eq_true.mp hisA l hl
          simpa using h
        dsimp only [ρ]
        simp [hny]
      · have hc_toCNF : c ∈ split.toCNF :=
          mem_cnf_of_axiomClause π.steps [] π.valid hc_step
        have hcB : c ∈ split.clausesB := by
          rcases List.mem_append.mp hc_toCNF with hA' | hB'
          · exact False.elim (hcA hA')
          · exact hB'
        have hc_eval : c.eval (splitAssign (fun _ => false) y γ) = true :=
          (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp hy c hcB
        obtain ⟨l, hl, hlev⟩ :=
          (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mp hc_eval
        have hisB := split.onlyYZ c hcB
        have hnx : isVarX nA nB nZ l.var = false := by
          have h := List.all_eq_true.mp hisB l hl
          simpa using h
        have hgeA : nA ≤ l.var.val := by
          dsimp only [isVarX] at hnx
          by_contra hlt
          have hlt' : l.var.val < nA := Nat.lt_of_not_le hlt
          rw [decide_eq_true hlt'] at hnx
          cases hnx
        by_cases hltB : l.var.val < nA + nB
        · left
          refine ⟨l, hl, ?_⟩
          have hisY : isVarY nA nB nZ l.var = true := by
            dsimp only [isVarY]
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            exact ⟨hgeA, hltB⟩
          have heq_y : splitAssign (fun _ => false) y γ l.var =
              y ⟨l.var.val - nA, by omega⟩ := by
            dsimp only [splitAssign]
            have hna : ¬(l.var.val < nA) := by omega
            simp only [hna, ↓reduceDIte, hltB]
          dsimp only [PNP.PigeonholeTreeResolution.Lit.eval] at hlev
          have hls : splitAssign (fun _ => false) y γ l.var = l.sign := by
            simpa using hlev
          dsimp only [ρ]
          simp only [hisY, ↓reduceDIte]
          congr 1
          rw [← heq_y, hls]
        · right
          have hgeAB : nA + nB ≤ l.var.val := Nat.le_of_not_lt hltB
          let z : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
          have hz_var : splitVarZ nA nB nZ z = l.var := by
            ext; dsimp only [splitVarZ, z]; omega
          have hny : isVarY nA nB nZ l.var = false := by
            dsimp only [isVarY]
            have hf : decide (l.var.val < nA + nB) = false := decide_eq_false hltB
            simp [hf]
          have hρ_none : ρ l.var = none := by
            dsimp only [ρ]; simp [hny]
          have hl_sign : γ z = l.sign := by
            dsimp only [PNP.PigeonholeTreeResolution.Lit.eval] at hlev
            have h1 : splitAssign (fun _ => false) y γ l.var = γ z := by
              rw [← hz_var, splitAssign_varZ]
            rw [← h1]
            simpa using hlev
          have hz_mem : z ∈ Z_used := by
            refine List.mem_filterMap.mpr ⟨l.var,
              mem_dedupLits.mpr (mem_stepsVars_of_axiomClause hc_step hl), ?_⟩
            rw [← hz_var, extractZVar_splitVarZ]
          have hd_mem : [l] ∈ unitCNF (nA := nA) (nB := nB) Z_used γ := by
            refine List.mem_map.mpr ⟨z, hz_mem, ?_⟩
            have hl_eq : (⟨splitVarZ nA nB nZ z, γ z⟩ : Lit (nA + nB + nZ)) = l := by
              cases l
              simp only [PNP.PigeonholeTreeResolution.Lit.mk.injEq]
              exact ⟨hz_var, hl_sign⟩
            rw [hl_eq]
          refine ⟨[l], List.mem_append_right _ hd_mem, fun l' hl' => ?_, ?_⟩
          · rcases List.mem_singleton.mp hl' with rfl
            exact ⟨hl, by simp [hρ_none]⟩
          · exact List.length_pos_of_mem hl
    obtain ⟨π_res, hπ_res_sz⟩ := resK_restrict hk ρ π hax
    let π_T := resK_mapVar renameVar π_res
    let T_γ := A_ren ++ mapCNF renameVar (unitCNF (nA := nA) (nB := nB) Z_used γ)
    have hT_eq : mapCNF renameVar G = T_γ := by
      dsimp only [G, T_γ, A_ren, mapCNF]
      rw [List.map_append]
    have hT_len : T_γ.length = m_T := by
      dsimp only [T_γ, A_ren, mapCNF, unitCNF, m_T]
      simp [List.length_append, List.length_map]
    let π_T' : (resKSystem k).Proof T_γ := hT_eq ▸ π_T
    have hπ_T'_sz : (resKSystem k).size π_T' ≤ s_T := by
      have hcast : ∀ {c₁ c₂ : CNF (U.length + 1)} (h : c₁ = c₂) (p : ResKProof k c₁),
          (h ▸ p).symbolSize = p.symbolSize := fun h p => by subst h; rfl
      have heq_sz : (resKSystem k).size π_T' = π_T.symbolSize := hcast hT_eq π_T
      rw [heq_sz, resK_mapVar_symbolSize]
      exact hπ_res_sz
    have hD_false := hD_ref T_γ hT_len π_T' hπ_T'_sz
    dsimp only [I]
    rw [circuitNegate_eval, circuitSubst_eval, substAssign_codeWireFor]
    rw [show A_ren ++ mapCNF renameVar (unitCNF Z_used γ) = T_γ from rfl, hD_false]
    rfl

/-! ### Downward Transfer of Feasible Interpolation Under `PSimulates` -/

private theorem resKStep_isValid_subset {k n : Nat} {cnf cnf' : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n}
    (hax : ∀ c, s = ResKStep.axiomClause c → c ∈ cnf')
    (hv : s.isValid k cnf prev = true) :
    s.isValid k cnf' prev = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv ⊢
      rw [Bool.and_eq_true] at hv ⊢
      exact ⟨hv.1, decide_eq_true (hax c rfl)⟩
  | weaken _ _ | andIntro _ _ _ _ _ _ | cut _ _ _ _ => exact hv

private theorem resKStepsValid_subset {k n : Nat} {cnf cnf' : CNF n}
    (steps : List (ResKStep n)) :
    ∀ prev : List (ResKDNF n),
      (∀ c, ResKStep.axiomClause c ∈ steps → c ∈ cnf') →
      resKStepsValid k cnf prev steps = true →
      resKStepsValid k cnf' prev steps = true := by
  induction steps with
  | nil => intro _ _ hv; exact hv
  | cons s ss ih =>
      intro prev hax hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨resKStep_isValid_subset (fun c hc => hax c (hc ▸ List.mem_cons_self)) hv.1,
        ih (prev ++ [s.dnf]) (fun c hc => hax c (List.mem_cons_of_mem _ hc)) hv.2⟩

private theorem cnfSize_filter_partition {n : Nat} (p : Clause n → Bool) :
    ∀ cs : CNF n, cnfSize (cs.filter p) + cnfSize (cs.filter (fun c => !p c)) = cnfSize cs
  | [] => rfl
  | c :: cs => by
      have ih := cnfSize_filter_partition p cs
      cases hp : p c <;> simp [cnfSize, List.filter_cons, hp] <;> omega

private theorem cnfSize_mapCNF {n m : Nat} (f : Fin n → Fin m) :
    ∀ cs : CNF n, cnfSize (mapCNF f cs) = cnfSize cs
  | [] => rfl
  | c :: cs => by
      have ih := cnfSize_mapCNF f cs
      dsimp only [mapCNF]
      rw [List.map_cons, cnfSize, cnfSize, mapClause, List.length_map]
      exact congrArg (c.length + 1 + ·) ih

private def extractXVar (nA nB nZ : Nat) (v : Fin (nA + nB + nZ)) : Option (Fin nA) :=
  if h : v.val < nA then some ⟨v.val, h⟩ else none

private def extractYVar (nA nB nZ : Nat) (v : Fin (nA + nB + nZ)) : Option (Fin nB) :=
  if h : nA ≤ v.val ∧ v.val < nA + nB then some ⟨v.val - nA, by omega⟩ else none

private theorem mem_filterMap_extractXVar {nA nB nZ : Nat} {U : List (Fin (nA + nB + nZ))}
    {v : Fin (nA + nB + nZ)} (hv : v ∈ U) (h : v.val < nA) :
    (⟨v.val, h⟩ : Fin nA) ∈ U.filterMap (extractXVar nA nB nZ) :=
  List.mem_filterMap.mpr ⟨v, hv, by dsimp only [extractXVar]; simp [h]⟩

private theorem mem_filterMap_extractYVar {nA nB nZ : Nat} {U : List (Fin (nA + nB + nZ))}
    {v : Fin (nA + nB + nZ)} (hv : v ∈ U) (h1 : nA ≤ v.val) (h2 : v.val < nA + nB) :
    (⟨v.val - nA, by omega⟩ : Fin nB) ∈ U.filterMap (extractYVar nA nB nZ) := by
  refine List.mem_filterMap.mpr ⟨v, hv, ?_⟩
  dsimp only [extractYVar]
  have h : nA ≤ v.val ∧ v.val < nA + nB := ⟨h1, h2⟩
  simp [h]

private theorem mem_filterMap_extractZVar {nA nB nZ : Nat} {U : List (Fin (nA + nB + nZ))}
    {v : Fin (nA + nB + nZ)} (hv : v ∈ U) (h : nA + nB ≤ v.val) :
    (⟨v.val - (nA + nB), by omega⟩ : Fin nZ) ∈ U.filterMap (extractZVar nA nB nZ) := by
  refine List.mem_filterMap.mpr ⟨v, hv, ?_⟩
  dsimp only [extractZVar]
  simp [h]

private def renameSplitVar {nA nB nZ : Nat}
    (X_used : List (Fin nA)) (Y_used : List (Fin nB)) (Z_used : List (Fin nZ))
    (v : Fin (nA + nB + nZ)) :
    Fin ((X_used.length + 1) + (Y_used.length + 1) + (Z_used.length + 1)) :=
  if hA : v.val < nA then
    splitVarX _ _ _ (renameToList X_used ⟨v.val, hA⟩)
  else if hB : v.val < nA + nB then
    splitVarY _ _ _ (renameToList Y_used ⟨v.val - nA, by omega⟩)
  else
    splitVarZ _ _ _ (renameToList Z_used ⟨v.val - (nA + nB), by omega⟩)

private theorem isVarY_splitVarX {nA nB nZ : Nat} (i : Fin nA) :
    isVarY nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarY, splitVarX]
  have h1 : decide (nA ≤ i.val) = false := decide_eq_false (Nat.not_le_of_gt i.isLt)
  simp [h1]

private theorem isVarY_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    isVarY nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarY, splitVarZ]
  have h2 : decide (nA + nB + k.val < nA + nB) = false := decide_eq_false (by omega)
  simp [h2]

private theorem isVarX_splitVarY {nA nB nZ : Nat} (j : Fin nB) :
    isVarX nA nB nZ (splitVarY nA nB nZ j) = false := by
  dsimp only [isVarX, splitVarY]
  exact decide_eq_false (by omega)

private theorem isVarX_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    isVarX nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarX, splitVarZ]
  exact decide_eq_false (by omega)

private theorem isAClause_mapClause_renameSplitVar {nA nB nZ : Nat}
    (X_used : List (Fin nA)) (Y_used : List (Fin nB)) (Z_used : List (Fin nZ))
    {c : Clause (nA + nB + nZ)} (hc : isAClause nA nB nZ c = true) :
    isAClause (X_used.length + 1) (Y_used.length + 1) (Z_used.length + 1)
      (mapClause (renameSplitVar X_used Y_used Z_used) c) = true := by
  rw [isAClause, mapClause, List.all_map]
  rw [isAClause] at hc
  refine List.all_eq_true.mpr fun l hl => ?_
  have hny : isVarY nA nB nZ l.var = false := by
    have h := List.all_eq_true.mp hc l hl; simpa using h
  dsimp only [Function.comp_def, mapLit, renameSplitVar]
  by_cases hA : l.var.val < nA
  · simp only [hA, ↓reduceDIte, isVarY_splitVarX]; rfl
  · have hnb : ¬(l.var.val < nA + nB) := by
      intro hlt
      have hT : isVarY nA nB nZ l.var = true := by
        dsimp only [isVarY]
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨Nat.le_of_not_lt hA, hlt⟩
      rw [hny] at hT; cases hT
    simp only [hA, hnb, ↓reduceDIte, isVarY_splitVarZ]; rfl

private theorem isBClause_mapClause_renameSplitVar {nA nB nZ : Nat}
    (X_used : List (Fin nA)) (Y_used : List (Fin nB)) (Z_used : List (Fin nZ))
    {c : Clause (nA + nB + nZ)} (hc : isBClause nA nB nZ c = true) :
    isBClause (X_used.length + 1) (Y_used.length + 1) (Z_used.length + 1)
      (mapClause (renameSplitVar X_used Y_used Z_used) c) = true := by
  rw [isBClause, mapClause, List.all_map]
  rw [isBClause] at hc
  refine List.all_eq_true.mpr fun l hl => ?_
  have hnx : isVarX nA nB nZ l.var = false := by
    have h := List.all_eq_true.mp hc l hl; simpa using h
  have hna : ¬(l.var.val < nA) := fun hlt => by
    have hT : isVarX nA nB nZ l.var = true := decide_eq_true hlt
    rw [hnx] at hT; cases hT
  dsimp only [Function.comp_def, mapLit, renameSplitVar]
  simp only [hna, ↓reduceDIte]
  by_cases hB : l.var.val < nA + nB
  · simp only [hB, ↓reduceDIte, isVarX_splitVarY]; rfl
  · simp only [hB, ↓reduceDIte, isVarX_splitVarZ]; rfl

private theorem splitAssign_renameSplitVar {nA nB nZ : Nat}
    (U : List (Fin (nA + nB + nZ)))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
    {v : Fin (nA + nB + nZ)} (hv : v ∈ U) :
    splitAssign
      (pushAssign (U.filterMap (extractXVar nA nB nZ)) x)
      (pushAssign (U.filterMap (extractYVar nA nB nZ)) y)
      (pushAssign (U.filterMap (extractZVar nA nB nZ)) z)
      (renameSplitVar (U.filterMap (extractXVar nA nB nZ))
        (U.filterMap (extractYVar nA nB nZ))
        (U.filterMap (extractZVar nA nB nZ)) v) =
      splitAssign x y z v := by
  dsimp only [renameSplitVar]
  by_cases hA : v.val < nA
  · simp only [hA, ↓reduceDIte, splitAssign_varX]
    rw [pushAssign_renameToList _ x (mem_filterMap_extractXVar hv hA)]
    dsimp only [splitAssign]; simp [hA]
  · have hgeA : nA ≤ v.val := Nat.le_of_not_lt hA
    by_cases hB : v.val < nA + nB
    · simp only [hA, hB, ↓reduceDIte, splitAssign_varY]
      rw [pushAssign_renameToList _ y (mem_filterMap_extractYVar hv hgeA hB)]
      dsimp only [splitAssign]; simp [hA, hB]
    · simp only [hA, hB, ↓reduceDIte, splitAssign_varZ]
      rw [pushAssign_renameToList _ z (mem_filterMap_extractZVar hv (Nat.le_of_not_lt hB))]
      dsimp only [splitAssign]; simp [hA, hB]

private theorem mapClause_renameSplitVar_eval {nA nB nZ : Nat}
    (U : List (Fin (nA + nB + nZ)))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
    {c : Clause (nA + nB + nZ)} (hc : ∀ l ∈ c, l.var ∈ U) :
    (mapClause (renameSplitVar (U.filterMap (extractXVar nA nB nZ))
        (U.filterMap (extractYVar nA nB nZ))
        (U.filterMap (extractZVar nA nB nZ))) c).eval
      (splitAssign
        (pushAssign (U.filterMap (extractXVar nA nB nZ)) x)
        (pushAssign (U.filterMap (extractYVar nA nB nZ)) y)
        (pushAssign (U.filterMap (extractZVar nA nB nZ)) z)) =
      c.eval (splitAssign x y z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [mapClause] at ih ⊢
      rw [List.map_cons, PNP.PigeonholeTreeResolution.Clause.eval_cons]
      have hl : (mapLit (renameSplitVar (U.filterMap (extractXVar nA nB nZ))
          (U.filterMap (extractYVar nA nB nZ))
          (U.filterMap (extractZVar nA nB nZ))) l).eval
          (splitAssign
            (pushAssign (U.filterMap (extractXVar nA nB nZ)) x)
            (pushAssign (U.filterMap (extractYVar nA nB nZ)) y)
            (pushAssign (U.filterMap (extractZVar nA nB nZ)) z)) =
          l.eval (splitAssign x y z) := by
        dsimp only [PNP.PigeonholeTreeResolution.Lit.eval, mapLit]
        rw [splitAssign_renameSplitVar U x y z (hc l List.mem_cons_self)]
      rw [hl, ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))]
      rfl

private theorem mapCNF_renameSplitVar_eval {nA nB nZ : Nat}
    (U : List (Fin (nA + nB + nZ)))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ)
    {cnf : CNF (nA + nB + nZ)} (hcnf : ∀ c ∈ cnf, ∀ l ∈ c, l.var ∈ U) :
    (mapCNF (renameSplitVar (U.filterMap (extractXVar nA nB nZ))
        (U.filterMap (extractYVar nA nB nZ))
        (U.filterMap (extractZVar nA nB nZ))) cnf).eval
      (splitAssign
        (pushAssign (U.filterMap (extractXVar nA nB nZ)) x)
        (pushAssign (U.filterMap (extractYVar nA nB nZ)) y)
        (pushAssign (U.filterMap (extractZVar nA nB nZ)) z)) =
      cnf.eval (splitAssign x y z) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [mapCNF, PNP.PigeonholeTreeResolution.CNF.eval] at ih ⊢
      rw [List.map_cons, List.all_cons]
      rw [mapClause_renameSplitVar_eval U x y z (hcnf c List.mem_cons_self),
        ih (fun c' hc' => hcnf c' (List.mem_cons_of_mem _ hc'))]
      rfl

/-- **Downward transfer of feasible interpolation under `PSimulates` into `Res(k)`:** if `Q`
admits polynomial feasible interpolation and `Q` `p`-simulates `Res(k)`, then `Res(k)` admits
polynomial feasible interpolation (by trimming the split CNF to used clauses and renaming to used
variables). -/
theorem feasibleInterpolation_of_pSimulates_resK {Q : CNFProofSystem} (k : Nat)
    (hFI : AdmitsPolyFeasibleInterpolation Q) (hsim : PSimulates Q (resKSystem k)) :
    AdmitsPolyFeasibleInterpolation (resKSystem k) := by
  obtain ⟨cI, dI, hFI⟩ := hFI
  obtain ⟨cS, dS, hsim⟩ := hsim
  refine ⟨cI * (cS * (9 * k + 8) ^ dS + 1) ^ dI, dS * dI, fun {nA nB nZ} split π => ?_⟩
  let U := dedupLits (stepsVars π.steps)
  let X_used := U.filterMap (extractXVar nA nB nZ)
  let Y_used := U.filterMap (extractYVar nA nB nZ)
  let Z_used := U.filterMap (extractZVar nA nB nZ)
  let f := renameSplitVar X_used Y_used Z_used
  let A_used := (usedAxioms π.steps).filter (fun c => decide (c ∈ split.clausesA))
  let B_used := (usedAxioms π.steps).filter (fun c => !decide (c ∈ split.clausesA))
  let split' : SplitCNF (X_used.length + 1) (Y_used.length + 1) (Z_used.length + 1) :=
    { clausesA := mapCNF f A_used
      clausesB := mapCNF f B_used
      onlyXZ := fun c hc => by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact isAClause_mapClause_renameSplitVar X_used Y_used Z_used
          (split.onlyXZ c₀ (of_decide_eq_true (List.mem_filter.mp hc₀).2))
      onlyYZ := fun c hc => by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hc₀_step : ResKStep.axiomClause c₀ ∈ π.steps :=
          mem_usedAxioms_iff.mp (List.mem_filter.mp hc₀).1
        have hc₀_notA : c₀ ∉ split.clausesA := by
          intro hA
          have hf := (List.mem_filter.mp hc₀).2
          simp [hA] at hf
        have hc₀_B : c₀ ∈ split.clausesB := by
          rcases List.mem_append.mp (mem_cnf_of_axiomClause π.steps [] π.valid hc₀_step) with
            hA | hB
          · exact False.elim (hc₀_notA hA)
          · exact hB
        exact isBClause_mapClause_renameSplitVar X_used Y_used Z_used (split.onlyYZ c₀ hc₀_B) }
  have htrim_valid : resKStepsValid k (A_used ++ B_used) [] π.steps = true := by
    refine resKStepsValid_subset π.steps [] (fun c hc => ?_) π.valid
    by_cases hcA : c ∈ split.clausesA
    · exact List.mem_append_left _
        (List.mem_filter.mpr ⟨mem_usedAxioms_iff.mpr hc, decide_eq_true hcA⟩)
    · exact List.mem_append_right _
        (List.mem_filter.mpr ⟨mem_usedAxioms_iff.mpr hc, by simp [hcA]⟩)
  let π_trim : ResKProof k (A_used ++ B_used) :=
    { steps := π.steps
      valid := htrim_valid
      nonempty := π.nonempty
      last_nil := π.last_nil }
  have hcnf_eq : mapCNF f (A_used ++ B_used) = split'.toCNF := by
    dsimp only [split', SplitCNF.toCNF, mapCNF]
    exact List.map_append
  let π' : (resKSystem k).Proof split'.toCNF := hcnf_eq ▸ resK_mapVar f π_trim
  have hπ'_sz : (resKSystem k).size π' = π.symbolSize := by
    have hcast : ∀ {n : Nat} {c₁ c₂ : CNF n} (h : c₁ = c₂) (p : ResKProof k c₁),
        (h ▸ p).symbolSize = p.symbolSize := fun h p => by subst h; rfl
    have heq := hcast hcnf_eq (resK_mapVar f π_trim)
    dsimp only [π', resKSystem] at heq ⊢
    rw [heq, resK_mapVar_symbolSize]
    rfl
  obtain ⟨πQ, hπQ_sz⟩ := hsim π'
  obtain ⟨I', hI'_wf, hI'_sz, hI'_A, hI'_B⟩ := hFI split' πQ
  let σ_Z : Fin (Z_used.length + 1) → InputWire nZ := fun v' =>
    match Z_used[v'.val]? with
    | some z => .lit z true
    | none => .const false
  have hσ : ∀ z : Assignment nZ, substAssign σ_Z z = pushAssign Z_used z := by
    intro z
    funext v'
    dsimp only [substAssign, pushAssign, σ_Z]
    cases hz : Z_used[v'.val]? with
    | none => rfl
    | some w => simp [InputWire.eval]
  let I := circuitSubst I' σ_Z
  refine ⟨I, circuitSubst_wf hI'_wf σ_Z, ?_, fun z hA => ?_, fun z hB => ?_⟩
  · have hU_len : U.length ≤ 3 * k * π.symbolSize + π.symbolSize := by
      have hd : U.length ≤ (stepsVars π.steps).length := length_dedupLits_le (stepsVars π.steps)
      have hv := stepsVars_length_le split.toCNF π.steps [] (fun _ h => by cases h) π.valid
      have hln : π.steps.length ≤ π.symbolSize := Nat.le_of_lt π.lineCount_lt_symbolSize
      have hsz : resKStepsSymbolSize π.steps ≤ π.symbolSize := by
        dsimp only [ResKProof.symbolSize]; omega
      have h1 : 3 * k * π.steps.length ≤ 3 * k * π.symbolSize := Nat.mul_le_mul_left _ hln
      omega
    have hX_len : X_used.length ≤ U.length := List.length_filterMap_le _ _
    have hY_len : Y_used.length ≤ U.length := List.length_filterMap_le _ _
    have hZ_len : Z_used.length ≤ U.length := List.length_filterMap_le _ _
    have hcnf_sz : cnfSize split'.toCNF ≤ π.symbolSize := by
      dsimp only [split', SplitCNF.toCNF]
      rw [cnfSize_append, cnfSize_mapCNF, cnfSize_mapCNF, cnfSize_filter_partition]
      have h1 := cnfSize_usedAxioms_le π.steps
      dsimp only [ResKProof.symbolSize]; omega
    have hsum : (resKSystem k).size π' + cnfSize split'.toCNF +
        ((X_used.length + 1) + (Y_used.length + 1) + (Z_used.length + 1)) + 2 ≤
        (9 * k + 8) * (π.symbolSize + 1) := by
      rw [hπ'_sz]
      have hexp : (9 * k + 8) * (π.symbolSize + 1) =
          3 * (3 * k * π.symbolSize) + 8 * π.symbolSize + 9 * k + 8 := by
        ring
      omega
    have hpowS := Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hsum dS)
    rw [Nat.mul_pow] at hpowS
    have h1powS : 1 ≤ (π.symbolSize + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hQ_le : Q.size πQ + 1 ≤
        (cS * (9 * k + 8) ^ dS + 1) * (π.symbolSize + 1) ^ dS := by
      rw [Nat.add_mul, Nat.one_mul]
      have h2 := Nat.le_trans hπQ_sz hpowS
      rw [← Nat.mul_assoc] at h2
      omega
    have hpowI := Nat.mul_le_mul_left cI (Nat.pow_le_pow_left hQ_le dI)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hpowI
    have hI_eq : I.size = I'.size := circuitSubst_size I' σ_Z
    dsimp only [resKSystem]
    omega
  · obtain ⟨x, hx⟩ := hA
    have hA_vars : ∀ c ∈ A_used, ∀ l ∈ c, l.var ∈ U := fun c hc l hl =>
      mem_dedupLits.mpr (mem_stepsVars_of_axiomClause (mem_usedAxioms_iff.mp (List.mem_filter.mp hc).1) hl)
    have hpush_false : pushAssign Y_used (fun _ : Fin nB => false) = fun _ => false := by
      funext v; dsimp only [pushAssign]; cases Y_used[v.val]? <;> rfl
    have hA' : split'.evalA (pushAssign X_used x) (pushAssign Z_used z) = true := by
      dsimp only [SplitCNF.evalA, split']
      rw [← hpush_false, mapCNF_renameSplitVar_eval U x (fun _ => false) z hA_vars]
      rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      have hcA : c ∈ split.clausesA := of_decide_eq_true (List.mem_filter.mp hc).2
      have hx' : split.clausesA.eval (splitAssign x (fun _ => false) z) = true := hx
      exact (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp hx' c hcA
    dsimp only [I]
    rw [circuitSubst_eval, hσ]
    exact hI'_A _ ⟨pushAssign X_used x, hA'⟩
  · obtain ⟨y, hy⟩ := hB
    have hB_vars : ∀ c ∈ B_used, ∀ l ∈ c, l.var ∈ U := fun c hc l hl =>
      mem_dedupLits.mpr (mem_stepsVars_of_axiomClause (mem_usedAxioms_iff.mp (List.mem_filter.mp hc).1) hl)
    have hpush_false : pushAssign X_used (fun _ : Fin nA => false) = fun _ => false := by
      funext v; dsimp only [pushAssign]; cases X_used[v.val]? <;> rfl
    have hB' : split'.evalB (pushAssign Y_used y) (pushAssign Z_used z) = true := by
      dsimp only [SplitCNF.evalB, split']
      rw [← hpush_false, mapCNF_renameSplitVar_eval U (fun _ => false) y z hB_vars]
      rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      have hc_step : ResKStep.axiomClause c ∈ π.steps :=
        mem_usedAxioms_iff.mp (List.mem_filter.mp hc).1
      have hc_notA : c ∉ split.clausesA := by
        intro hA
        have hf := (List.mem_filter.mp hc).2
        simp [hA] at hf
      have hcB : c ∈ split.clausesB := by
        rcases List.mem_append.mp (mem_cnf_of_axiomClause π.steps [] π.valid hc_step) with
          hA | hB'
        · exact False.elim (hc_notA hA)
        · exact hB'
      have hy' : split.clausesB.eval (splitAssign (fun _ => false) y z) = true := hy
      exact (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp hy' c hcB
    dsimp only [I]
    rw [circuitSubst_eval, hσ]
    exact hI'_B _ ⟨pushAssign Y_used y, hB'⟩

end ResKFeasibleInterpolation

end PNP.WeakAutomatabilityAndReflectionCore
