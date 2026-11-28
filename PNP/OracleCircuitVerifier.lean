import PNP.OracleComplexityClasses
import PNP.CircuitClosureCollapse
import PNP.ExistentialClockErasure
import PNP.ConstructivePrenex
import PNP.IndexedBoolReader
import PNP.BinaryUnaryCompare
import PNP.WordCertificates

/-!
# Oracle Circuit Verifier, `NP^A`-Completeness, and Arithmetic Oracle Certificates

This module develops the relativized circuit-satisfiability verifier, its `NP^A`-completeness
interface, and its first-order arithmetic certificates:

1. **Local Gate-Witness Characterization (Section 1):** `LocalValid` characterizes
   `OracleCircuit.Satisfiable A c` via an input assignment `z` and gate-value vector `gvals`
   checked locally at every gate index `i < c.gates.length`.
2. **Unconditional `NP^A` Membership (Section 2):** An explicit 330-state, 2-tape
   `OracleTapeMachine.Program` (`satVerifierProg`, code `satVerifierCode`) parses
   `pairWord x w`, validates `OracleCircuit.parse` syntax and `LocalValid` (invoking opcode `11`
   on `.oracle` gates) within cubic steps (`1500 * (|pairWord x w| + 1) ^ 3`), establishing
   `InNPA A (satBool A)` unconditionally for every oracle `A`.
3. **`NP^A`-Completeness, Transducer Composition, and Class-Level Non-Uniformity (Section 3):**
   Combines `inNPA_satBool` with `compileOracleVerifier` (`inNPA_imp_polyCircuitReduces`),
   formulates the explicit transducer composition property `HasOracleTableauTransducer`, and
   proves both `InPA A (satBool A) ↔ ∀ L, InNPA A L → InPA A L` and that no single oracle
   machine decides `OracleCircuit.Sat A` across all class-collapsing oracles `A` even when
   the polynomial clock `(c, k)` varies arbitrarily with `A`.
4. **First-Order Arithmetic Oracle Certificates (Section 4):** Constructs `oracleCircuitSat`,
   `oracleRelation`, `oracleSpecCert`, `oracleRawPsi`, `oracleCorrect`, and `oraclePolytime`,
   proves their `Peano` adequacy and standard-`Nat` semantics, builds computable choice-free
   `PrenexBounded` normal forms `oracleCertPrenex` and `oraclePsi` under a `𝚫ᴬ₁` oracle
   presentation, and derives their `StandardRoot.Heyting` and `ExistentialClockErasure`
   consequences.
-/

namespace PNP.OracleCircuitVerifier

open PNP.OracleCircuit
open PNP.OracleTapeMachine
open PNP.CircuitClosureOracle
open PNP.CircuitClosureCollapse
open PNP.OracleComplexityClasses

set_option maxHeartbeats 800000

section FastMeta
open Lean Meta Elab Tactic
private def unfoldEx (bwd : Bool) : TacticM Unit := do
  let (h, g) ← (← getMainGoal).intro1; let mut cur := g; let mut curH := h; let mut eqs : Array FVarId := #[]
  while (← cur.withContext do whnf (← curH.getType)).isAppOfArity ``Exists 2 do
    let #[s] ← cur.cases curH | break
    cur := s.mvarId; curH := s.fields[1]!.fvarId!
  while true do
    let ty ← cur.withContext do whnf (← curH.getType)
    if ty.isAppOfArity ``And 2 && ty.appFn!.appArg!.isAppOfArity ``Eq 3 then
      let #[s] ← cur.cases curH | break
      cur := s.mvarId; eqs := eqs.push s.fields[0]!.fvarId!; curH := s.fields[1]!.fvarId!
    else break
  if bwd then
    for eqF in eqs do
      if let some ng := (← cur.withContext do try let r ← cur.rewrite (← cur.getType) (mkFVar eqF) (symm := true); pure (some (← cur.replaceTargetEq r.eNew r.eqProof)) catch _ => pure none) then cur := ng
  else
    for eqF in eqs.reverse do
      if let some (ng, nh) := (← cur.withContext do try let r ← cur.rewrite (← curH.getType) (mkFVar eqF); let r2 ← cur.replaceLocalDecl curH r.eNew r.eqProof; pure (some (r2.mvarId, r2.fvarId)) catch _ => pure none) then cur := ng; curH := nh
  replaceMainGoal [cur]
private def introExEqs : TacticM Unit := do
  let mut cur ← getMainGoal; let mut ws : Array MVarId := #[]
  while (← cur.withContext do whnf (← cur.getType)).isAppOfArity ``Exists 2 do
    let [g1, g2] ← cur.applyConst ``Exists.intro | break
    if (← g1.withContext do isProp (← g1.getType)) then ws := ws.push g2; cur := g1 else ws := ws.push g1; cur := g2
  while true do
    let ty ← cur.withContext do whnf (← cur.getType)
    if ty.isAppOfArity ``And 2 && ty.appFn!.appArg!.isAppOfArity ``Eq 3 then
      let [gl, gr] ← cur.applyConst ``And.intro | break
      try gl.refl; cur := gr
      catch _ => replaceMainGoal ([gl, gr] ++ (← ws.toList.filterM fun w => return !(← w.isAssigned))); return
    else break
  let mut rem := []; try cur.refl catch _ => rem := [cur]
  replaceMainGoal (rem ++ (← ws.toList.filterM fun w => return !(← w.isAssigned)))
end FastMeta

local elab "unfold_ex_fwd" : tactic => unfoldEx false
local elab "unfold_ex_bwd" : tactic => unfoldEx true
local elab "intro_ex_eqs" : tactic => introExEqs
private theorem comp5 {α β : Type*} (f : α → β) (a b c d e : α) :
    f ∘ ![a, b, c, d, e] = ![f a, f b, f c, f d, f e] := by
  funext ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega
section FastOps
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V]
private theorem op_num_val [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : Nat) : (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![] = (n : V) := by simp [numeral_eq_natCast]
private theorem op_add_val (a b : V) : (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val (M := V) ![a, b] = a + b := by simp
private theorem op_mul_val (a b : V) : (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val (M := V) ![a, b] = a * b := by simp
private theorem op_zero_val : (Semiterm.Operator.Zero.zero (L := ℒₒᵣ)).val (M := V) ![] = 0 := by simp
private theorem op_one_val : (Semiterm.Operator.One.one (L := ℒₒᵣ)).val (M := V) ![] = 1 := by simp
private theorem op_eq_val (a b : V) : (Semiformula.Operator.Eq.eq (L := ℒₒᵣ)).val (M := V) ![a, b] ↔ a = b := by simp
private theorem op_lt_val (a b : V) : (Semiformula.Operator.LT.lt (L := ℒₒᵣ)).val (M := V) ![a, b] ↔ a < b := by simp
private theorem op_le_val [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : V) : (Semiformula.Operator.LE.le (L := ℒₒᵣ)).val (M := V) ![a, b] ↔ a ≤ b := by simp
private theorem fs3 {n : Nat} : (3 : Fin (n + 4)).succ = 4 := rfl
private theorem fs4 {n : Nat} : (4 : Fin (n + 5)).succ = 5 := rfl
end FastOps
private theorem dt {P : Prop} [Decidable P] (h : decide P = true) : P := of_decide_eq_true h
local syntax "rchain" "[" term,+ "]" : tactic
local macro_rules
  | `(tactic| rchain [$h1:term, $h2:term]) => `(tactic| rw [CircuitClosureOracle.run_add, $h1:term, $h2:term])
  | `(tactic| rchain [$h1:term, $h2:term, $hs:term,*]) => `(tactic| (rw [CircuitClosureOracle.run_add, $h1:term]; rchain [$h2, $hs,*]))
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping in
local macro "eval_sigma" : tactic =>
  `(tactic| simp only [Semiformula.Evalb, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_ex, Semiformula.eval_all,
    Semiformula.eval_ballLT, Semiformula.eval_bexsLT,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_imply,
    Semiformula.eval_substs, Semiformula.eval_operator, Semiterm.val_bvar, Semiterm.val_operator,
    Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄, comp5,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_succ, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succ_two_eq_three, fs3, fs4, Matrix.cons_app_two, Matrix.cons_app_three, Matrix.cons_app_four,
    Matrix.cons_app_five, Matrix.cons_app_six, Matrix.cons_app_seven, Matrix.cons_app_eight,
    Language.TermRec.Construction.cons_app_9, Language.TermRec.Construction.cons_app_10,
    Language.TermRec.Construction.cons_app_11,
    op_num_val, op_add_val, op_mul_val, op_zero_val, op_one_val, op_eq_val, op_lt_val, op_le_val,
    numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq,
    LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.arrow_eq,
    Bounding.HierarchySymbol.Defined.iff])

/-! ## Section 1: Local Topological Gate-Witness Characterization -/

/-- Local consistency of a candidate gate-value vector `gvals` with `c.gates` under
oracle `A` and input assignment `z`, reading only prefixes `gvals.take i`. -/
def GateConsistent (A : Word → Bool) (c : Circuit) (z gvals : Word) : Bool :=
  (gvals.length == c.gates.length) &&
    (List.range c.gates.length).all fun i =>
      match c.gates[i]? with
      | some g => OracleCircuit.lookup gvals i == g.eval A z (gvals.take i)
      | none => false

/-- Local gate-witness predicate checking variable length, gate-value length, output
wire acceptance, and local topological gate equations `gvals[i] = g_i.eval A z (gvals.take i)`. -/
def LocalValid (A : Word → Bool) (c : Circuit) (z gvals : Word) : Bool :=
  (z.length == c.varCount) &&
    (gvals.length == c.gates.length) &&
    OracleCircuit.lookup gvals c.output &&
    (List.range c.gates.length).all fun i =>
      match c.gates[i]? with
      | some g => OracleCircuit.lookup gvals i == g.eval A z (gvals.take i)
      | none => false

/-- Full-array local gate-witness variant reading `gvals` directly; agrees with
`LocalValid` on well-formed circuits. -/
def LocalValidFull (A : Word → Bool) (c : Circuit) (z gvals : Word) : Bool :=
  (z.length == c.varCount) &&
    (gvals.length == c.gates.length) &&
    OracleCircuit.lookup gvals c.output &&
    (List.range c.gates.length).all fun i =>
      match c.gates[i]? with
      | some g => OracleCircuit.lookup gvals i == g.eval A z gvals
      | none => false

/-- Evaluating a valid gate at topological index `i` on the prefix `gvals.take i`
agrees with evaluating it on the full gate-value word `gvals`, because validity guarantees
every referenced gate index is strictly below `i`. -/
theorem gate_eval_take_eq (A : Word → Bool) {vc i : Nat} {g : Gate} (z gvals : Word)
    (hval : g.valid vc i = true) :
    g.eval A z (gvals.take i) = g.eval A z gvals := by
  have hlk : ∀ u < i, OracleCircuit.lookup (gvals.take i) u = OracleCircuit.lookup gvals u := by
    intro u hu
    simp [OracleCircuit.lookup, List.getElem?_take_of_lt hu]
  cases g with
  | falsum | verum | input _ => rfl
  | neg u =>
      simp only [Gate.valid, decide_eq_true_eq] at hval
      simp [Gate.eval, hlk u hval]
  | conj u v =>
      simp only [Gate.valid, decide_eq_true_eq] at hval
      simp [Gate.eval, hlk u hval.1, hlk v hval.2]
  | oracle us =>
      simp only [Gate.valid, List.all_eq_true, decide_eq_true_eq] at hval
      simp only [Gate.eval]
      congr 1
      exact List.map_congr_left fun u hu => hlk u (hval u hu)

private theorem evalGates_length_acc (A : Word → Bool) (z : Word) :
    ∀ (gs : List Gate) (acc : Word),
      (evalGates A z gs acc).length = acc.length + gs.length
  | [], acc => by simp [evalGates]
  | g :: gs, acc => by
      simp only [evalGates, evalGates_length_acc A z gs (acc ++ [g.eval A z acc]),
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalGates_take_acc (A : Word → Bool) (z : Word) :
    ∀ (gs : List Gate) (acc : Word),
      (evalGates A z gs acc).take acc.length = acc
  | [], acc => by simp [evalGates]
  | g :: gs, acc => by
      have h := evalGates_take_acc A z gs (acc ++ [g.eval A z acc])
      have htk : ((evalGates A z gs (acc ++ [g.eval A z acc])).take (acc ++ [g.eval A z acc]).length).take acc.length =
          (acc ++ [g.eval A z acc]).take acc.length := congrArg (·.take acc.length) h
      rw [List.take_take, Nat.min_eq_left (by simp)] at htk
      simpa [evalGates] using htk

private theorem evalGates_prefix_step (A : Word → Bool) (z : Word) :
    ∀ (gs : List Gate) (acc gvals : Word),
      gvals.length = acc.length + gs.length →
      gvals.take acc.length = acc →
      ((∀ j (hj : j < gs.length),
          OracleCircuit.lookup gvals (acc.length + j) =
            gs[j].eval A z (gvals.take (acc.length + j))) ↔
        gvals = evalGates A z gs acc)
  | [], acc, gvals, hlen, htk => by
      have heq : gvals = acc := by
        have hl : acc.length = gvals.length := by simpa using hlen.symm
        simpa [hl] using htk
      simp [evalGates, heq]
  | g :: gs, acc, gvals, hlen, htk => by
      let acc' := acc ++ [g.eval A z acc]
      have hlen_lt : acc.length < gvals.length := by simp at hlen; omega
      constructor
      · intro hall
        have h0 := hall 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, htk, OracleCircuit.lookup,
          List.getElem?_eq_getElem hlen_lt, Option.getD_some] at h0
        have htk' : gvals.take acc'.length = acc' := by
          dsimp [acc']
          rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlen_lt, htk, h0]
        have hlen' : gvals.length = acc'.length + gs.length := by simp [acc'] at hlen ⊢; omega
        refine (evalGates_prefix_step A z gs acc' gvals hlen' htk').mp fun j hj => ?_
        have hsucc := hall (j + 1) (by simp [hj])
        have heq_idx : acc.length + (j + 1) = acc'.length + j := by simp [acc']; omega
        simpa [heq_idx] using hsucc
      · rintro rfl
        let res := evalGates A z gs acc'
        have hlen_eg : res.length = acc'.length + gs.length := evalGates_length_acc A z gs acc'
        have htk_eg : res.take acc'.length = acc' := evalGates_take_acc A z gs acc'
        have ih := (evalGates_prefix_step A z gs acc' res hlen_eg htk_eg).mpr rfl
        intro j hj
        cases j with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero, evalGates]
            change OracleCircuit.lookup res acc.length = g.eval A z (res.take acc.length)
            have htk0 : res.take acc.length = acc := by
              have h := congrArg (·.take acc.length) htk_eg
              rw [List.take_take, Nat.min_eq_left (by simp [acc'])] at h
              simpa [acc'] using h
            have hlt' : acc.length < acc'.length := by simp [acc']
            have hget : res[acc.length]? = acc'[acc.length]? := by
              rw [← htk_eg, List.getElem?_take_of_lt hlt']
            rw [htk0]
            simpa [OracleCircuit.lookup, acc'] using congrArg (Option.getD · false) hget
        | succ j =>
            have hj' : j < gs.length := by simp at hj; exact hj
            have hstep := ih j hj'
            have heq_idx : acc.length + (j + 1) = acc'.length + j := by simp [acc']; omega
            simpa [evalGates, res, heq_idx] using hstep

/-- A gate-value word `gvals` satisfies the local topological equations
`GateConsistent A c z gvals` if and only if it equals the recursive evaluation
`evalGates A z c.gates []`. -/
theorem gateConsistent_iff_eq_evalGates (A : Word → Bool) (c : Circuit) (z gvals : Word) :
    GateConsistent A c z gvals = true ↔ gvals = evalGates A z c.gates [] := by
  unfold GateConsistent
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hall⟩
    refine (evalGates_prefix_step A z c.gates [] gvals (by simpa using hlen) (by simp)).mp ?_
    intro j hj
    have hj_some := hall j hj
    simpa [List.getElem?_eq_getElem hj] using hj_some
  · rintro rfl
    have hlen : (evalGates A z c.gates []).length = c.gates.length := by
      simpa using evalGates_length_acc A z c.gates []
    refine ⟨hlen, fun i hi => ?_⟩
    have hall := (evalGates_prefix_step A z c.gates [] (evalGates A z c.gates [])
      (by simpa using hlen) (by simp)).mpr rfl i hi
    simpa [List.getElem?_eq_getElem hi] using hall

/-- `LocalValid A c z gvals` holds if and only if `z` has length `c.varCount`,
`gvals` equals `evalGates A z c.gates []`, and the circuit's designated output wire evaluates
to `true`. -/
theorem localValid_iff (A : Word → Bool) (c : Circuit) (z gvals : Word) :
    LocalValid A c z gvals = true ↔
      z.length = c.varCount ∧
      gvals = evalGates A z c.gates [] ∧
      OracleCircuit.lookup gvals c.output = true := by
  unfold LocalValid
  have hgc := gateConsistent_iff_eq_evalGates A c z gvals
  unfold GateConsistent at hgc
  simp only [Bool.and_eq_true, beq_iff_eq] at hgc ⊢
  tauto

/-- On every well-formed circuit `c`, the prefix-reading local check `LocalValid`
agrees with the full-array check `LocalValidFull`. -/
theorem localValid_eq_full_of_wellFormed (A : Word → Bool) {c : Circuit}
    (hwf : c.WellFormed) (z gvals : Word) :
    LocalValid A c z gvals = LocalValidFull A c z gvals := by
  unfold LocalValid LocalValidFull
  by_cases hz : (z.length == c.varCount) = true <;> simp only [hz, Bool.false_and, Bool.true_and]
  by_cases hg : (gvals.length == c.gates.length) = true <;> simp only [hg, Bool.false_and, Bool.true_and]
  by_cases ho : OracleCircuit.lookup gvals c.output = true <;> simp only [ho, Bool.false_and, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [List.getElem?_eq_getElem hi]; dsimp only
  have hv := gate_eval_take_eq A z gvals (hwf.2 ⟨i, hi⟩)
  dsimp only at hv
  rw [hv]

/-- A well-formed oracle circuit is satisfiable under `A` if and only if
there exist an input assignment `z` and gate-value vector `gvals` passing the
local topological gate check `LocalValid A c z gvals = true`. -/
theorem satisfiable_iff_exists_gateWitness (A : Word → Bool) {c : Circuit}
    (_hwf : c.WellFormed) :
    Satisfiable A c ↔ ∃ z gvals : Word, LocalValid A c z gvals = true := by
  unfold Satisfiable OracleCircuit.evaluate
  constructor
  · rintro ⟨z, hz, hout⟩
    exact ⟨z, evalGates A z c.gates [], (localValid_iff A c z _).mpr ⟨hz, rfl, hout⟩⟩
  · rintro ⟨z, gvals, hlv⟩
    obtain ⟨hz, rfl, hout⟩ := (localValid_iff A c z gvals).mp hlv
    exact ⟨z, hz, hout⟩

/-- An encoded word `xs` belongs to `OracleCircuit.Sat A` if and only if `xs` parses
to some circuit `c` admitting an input assignment `z` and gate-value vector `gvals` with
`LocalValid A c z gvals = true`. -/
theorem sat_iff_exists_gateWitness (A : Word → Bool) (xs : Word) :
    OracleCircuit.Sat A xs ↔
      ∃ c : Circuit, OracleCircuit.parse xs = some c ∧
        ∃ z gvals : Word, LocalValid A c z gvals = true := by
  unfold OracleCircuit.Sat
  refine exists_congr fun c => and_congr_right fun hp => ?_
  exact satisfiable_iff_exists_gateWitness A (parse_wellFormed xs c hp)

/-! ## Section 2: Physical 2-Tape `OracleTapeMachine` Verifier (`InNPA A (satBool A)`)

### Section 2.1: Relocatable 2-Tape Block Primitives and Tape Algebra -/
private abbrev bmL := BinaryMachine.left
private abbrev bmR := BinaryMachine.right
private abbrev bmW := BinaryMachine.write

private def wRow (iN iF iT : Instruction) : List Instruction :=
  [iN, iN, iN, iF, iF, iF, iT, iT, iT]

private def q0Row (iN iF iT iQ : Instruction) : List Instruction :=
  [iN, iQ, iQ, iF, iQ, iQ, iT, iQ, iQ]

private def matchQRow (iNN iNS iSN iSS : Instruction) : List Instruction :=
  [iNN, iSN, iSN, iNS, iSS, iSS, iNS, iSS, iSS]

private theorem wRow_get (iN iF iT : Instruction) (w q : Symbol) :
    GetElem?.getElem? (wRow iN iF iT) (3 * Encodable.encode w + Encodable.encode q) =
      some (match w with | none => iN | some false => iF | some true => iT) := by
  cases w with
  | none => cases q with | none => rfl | some b => cases b <;> rfl
  | some bw => cases bw <;> (cases q with | none => rfl | some bq => cases bq <;> rfl)

private theorem q0Row_get (iN iF iT iQ : Instruction) (w q : Symbol) :
    GetElem?.getElem? (q0Row iN iF iT iQ) (3 * Encodable.encode w + Encodable.encode q) =
      some (match q, w with
        | none, none => iN | none, some false => iF | none, some true => iT | some _, _ => iQ) := by
  cases w with
  | none => cases q with | none => rfl | some b => cases b <;> rfl
  | some bw => cases bw <;> (cases q with | none => rfl | some bq => cases bq <;> rfl)

private theorem matchQRow_get (iNN iNS iSN iSS : Instruction) (w q : Symbol) :
    GetElem?.getElem? (matchQRow iNN iNS iSN iSS) (3 * Encodable.encode w + Encodable.encode q) =
      some (match q, w with
        | none, none => iNN | none, some _ => iNS | some _, none => iSN | some _, some _ => iSS) := by
  cases w with
  | none => cases q with | none => rfl | some b => cases b <;> rfl
  | some bw => cases bw <;> (cases q with | none => rfl | some bq => cases bq <;> rfl)

private def jumpRow (t op : Nat) : List Instruction :=
  List.replicate 9 (t, t, op)

private theorem sym_encode_lt (s : Symbol) : Encodable.encode s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private def askRow (qF qT : Nat) : List Instruction :=
  List.replicate 9 (qF, qT, 11)

private theorem jumpRow_get (t op : Nat) (w q : Symbol) :
    GetElem?.getElem? (jumpRow t op) (3 * Encodable.encode w + Encodable.encode q) = some (t, t, op) := by
  cases w with
  | none => cases q with | none => rfl | some b => cases b <;> rfl
  | some bw => cases bw <;> (cases q with | none => rfl | some bq => cases bq <;> rfl)

private theorem askRow_get (qF qT : Nat) (w q : Symbol) :
    GetElem?.getElem? (askRow qF qT) (3 * Encodable.encode w + Encodable.encode q) = some (qF, qT, 11) := by
  cases w with
  | none => cases q with | none => rfl | some b => cases b <;> rfl
  | some bw => cases bw <;> (cases q with | none => rfl | some bq => cases bq <;> rfl)

private def SubprogAt (p : Program) (base : Nat) (blk : Program) : Prop :=
  base + blk.length ≤ p.length ∧ ∀ i, i < blk.length → p[base + i]? = blk[i]?

private theorem subprogAt_append_of_eq (p : Program) :
    ∀ (pre blk suf : Program), p = pre ++ blk ++ suf → SubprogAt p pre.length blk := by
  intro pre blk suf hp
  subst hp
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

private theorem subprog_state_lt {p blk : Program} {base : Nat} (i : Nat)
    (hsub : SubprogAt p base blk) (hi : i < blk.length) : base + i < p.length :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) hsub.1

private theorem subprog_base_lt {p blk : Program} {base : Nat}
    (hsub : SubprogAt p base blk) (hi : 0 < blk.length) : base < p.length := by
  simpa using subprog_state_lt 0 hsub hi

private theorem run_add_steps (p : Program) (A : Word → Bool) (t₁ t₂ : Nat) (s : Config) :
    run p A (t₁ + t₂) s = run p A t₂ (run p A t₁ s) :=
  CircuitClosureOracle.run_add p A t₁ t₂ s
private theorem run2 {p A s0 s1 s2} (h1 : run p A 1 s0 = s1) (h2 : run p A 1 s1 = s2) : run p A 2 s0 = s2 := by
  rw [show (2 : Nat) = 1 + 1 from rfl, run_add_steps, h1, h2]
private theorem run3 {p A s0 s1 s2 s3} (h1 : run p A 1 s0 = s1) (h2 : run p A 1 s1 = s2) (h3 : run p A 1 s2 = s3) : run p A 3 s0 = s3 := by
  rw [show (3 : Nat) = 1 + 2 from rfl, run_add_steps, h1, run2 h2 h3]
private theorem run4 {p A s0 s1 s2 s3 s4} (h1 : run p A 1 s0 = s1) (h2 : run p A 1 s1 = s2) (h3 : run p A 1 s2 = s3) (h4 : run p A 1 s3 = s4) : run p A 4 s0 = s4 := by
  rw [show (4 : Nat) = 1 + 3 from rfl, run_add_steps, h1, run3 h2 h3 h4]

private theorem run_halt_sticky (p : Program) (A : Word → Bool) {s : Config} {res : Option Bool}
    (h : machine p s = .halt res) (t : Nat) : run p A t s = s := by
  cases t with
  | zero => rfl
  | succ t => simp [run, h]

private theorem eval_of_halts_within {p : Program} {A : Word → Bool} {xs : Word} {t T : Nat}
    {sf : Config} {b : Bool} (ht : t ≤ T)
    (hrun : run p A t (initial xs) = sf) (hhalt : machine p sf = .halt (some b)) :
    OracleTapeMachine.evaluate p A xs T = some b := by
  have hsplit : T = t + (T - t) := by omega
  unfold OracleTapeMachine.evaluate
  rw [hsplit, run_add_steps, hrun, run_halt_sticky p A hhalt]
  simp [OracleFuel.output, hhalt]

private theorem step_work_lookup {p : Program} {q next : Nat} (op : Nat) {w w' qt : Tape}
    (A : Word → Bool)
    (hl : OracleTapeMachine.lookup p (q, (w, qt)) = some (next, next, op))
    (hnext : next < p.length) (hop : 1 ≤ op ∧ op ≤ 5)
    (hact : BinaryMachine.action op w = some w') :
    run p A 1 (q, (w, qt)) = (next, (w', qt)) := by
  have hop0 : op ≠ 0 := by omega
  have hop11 : op ≠ 11 := by omega
  have hop5 : op ≤ 5 := hop.2
  simp [run, machine, hl, hop0, hop11, hnext, ordinary, hop5, hact]

private theorem step_query_lookup {p : Program} {q next : Nat} (op : Nat) {w qt qt' : Tape}
    (A : Word → Bool)
    (hl : OracleTapeMachine.lookup p (q, (w, qt)) = some (next, next, op))
    (hnext : next < p.length) (hop : 6 ≤ op ∧ op ≤ 10)
    (hact : BinaryMachine.action (op - 5) qt = some qt') :
    run p A 1 (q, (w, qt)) = (next, (w, qt')) := by
  have hop0 : op ≠ 0 := by omega
  have hop11 : op ≠ 11 := by omega
  have hop5 : ¬op ≤ 5 := by omega
  simp [run, machine, hl, hop0, hop11, hnext, ordinary, hop5, hact]

private theorem subprog_work_jump {p blk : Program} {base q next : Nat} (i op : Nat)
    {w w' qt : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (jumpRow next op))
    (hnext : next < p.length) (hop : 1 ≤ op ∧ op ≤ 5)
    (hact : BinaryMachine.action op w = some w') :
    run p A 1 (q, (w, qt)) = (next, (w', qt)) := by
  apply step_work_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact jumpRow_get next op w.2.1 qt.2.1

private theorem subprog_work_wRow {p blk : Program} {base q next : Nat} (i op : Nat)
    {iN iF iT : Instruction} {w w' qt : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (wRow iN iF iT))
    (hf : (match w.2.1 with | none => iN | some false => iF | some true => iT) = (next, next, op))
    (hnext : next < p.length) (hop : 1 ≤ op ∧ op ≤ 5)
    (hact : BinaryMachine.action op w = some w') :
    run p A 1 (q, (w, qt)) = (next, (w', qt)) := by
  apply step_work_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact (wRow_get iN iF iT w.2.1 qt.2.1).trans (congrArg some hf)

private theorem subprog_work_q0Row {p blk : Program} {base q next : Nat} (i op : Nat)
    {iN iF iT iQ : Instruction} {w w' qt : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (q0Row iN iF iT iQ))
    (hf : (match qt.2.1, w.2.1 with
      | none, none => iN | none, some false => iF | none, some true => iT | some _, _ => iQ) =
        (next, next, op))
    (hnext : next < p.length) (hop : 1 ≤ op ∧ op ≤ 5)
    (hact : BinaryMachine.action op w = some w') :
    run p A 1 (q, (w, qt)) = (next, (w', qt)) := by
  apply step_work_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact (q0Row_get iN iF iT iQ w.2.1 qt.2.1).trans (congrArg some hf)

private theorem subprog_work_matchQRow {p blk : Program} {base q next : Nat} (i op : Nat)
    {iNN iNS iSN iSS : Instruction} {w w' qt : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (matchQRow iNN iNS iSN iSS))
    (hf : (match qt.2.1, w.2.1 with
      | none, none => iNN | none, some _ => iNS | some _, none => iSN | some _, some _ => iSS) =
        (next, next, op))
    (hnext : next < p.length) (hop : 1 ≤ op ∧ op ≤ 5)
    (hact : BinaryMachine.action op w = some w') :
    run p A 1 (q, (w, qt)) = (next, (w', qt)) := by
  apply step_work_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact (matchQRow_get iNN iNS iSN iSS w.2.1 qt.2.1).trans (congrArg some hf)

private theorem subprog_query_jump {p blk : Program} {base q next : Nat} (i op : Nat)
    {w qt qt' : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (jumpRow next op))
    (hnext : next < p.length) (hop : 6 ≤ op ∧ op ≤ 10)
    (hact : BinaryMachine.action (op - 5) qt = some qt') :
    run p A 1 (q, (w, qt)) = (next, (w, qt')) := by
  apply step_query_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact jumpRow_get next op w.2.1 qt.2.1

private theorem subprog_query_wRow {p blk : Program} {base q next : Nat} (i op : Nat)
    {iN iF iT : Instruction} {w qt qt' : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (wRow iN iF iT))
    (hf : (match w.2.1 with | none => iN | some false => iF | some true => iT) = (next, next, op))
    (hnext : next < p.length) (hop : 6 ≤ op ∧ op ≤ 10)
    (hact : BinaryMachine.action (op - 5) qt = some qt') :
    run p A 1 (q, (w, qt)) = (next, (w, qt')) := by
  apply step_query_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact (wRow_get iN iF iT w.2.1 qt.2.1).trans (congrArg some hf)

private theorem subprog_query_q0Row {p blk : Program} {base q next : Nat} (i op : Nat)
    {iN iF iT iQ : Instruction} {w qt qt' : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (q0Row iN iF iT iQ))
    (hf : (match qt.2.1, w.2.1 with
      | none, none => iN | none, some false => iF | none, some true => iT | some _, _ => iQ) =
        (next, next, op))
    (hnext : next < p.length) (hop : 6 ≤ op ∧ op ≤ 10)
    (hact : BinaryMachine.action (op - 5) qt = some qt') :
    run p A 1 (q, (w, qt)) = (next, (w, qt')) := by
  apply step_query_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact (q0Row_get iN iF iT iQ w.2.1 qt.2.1).trans (congrArg some hf)

private theorem subprog_query_matchQRow {p blk : Program} {base q next : Nat} (i op : Nat)
    {iNN iNS iSN iSS : Instruction} {w qt qt' : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (matchQRow iNN iNS iSN iSS))
    (hf : (match qt.2.1, w.2.1 with
      | none, none => iNN | none, some _ => iNS | some _, none => iSN | some _, some _ => iSS) =
        (next, next, op))
    (hnext : next < p.length) (hop : 6 ≤ op ∧ op ≤ 10)
    (hact : BinaryMachine.action (op - 5) qt = some qt') :
    run p A 1 (q, (w, qt)) = (next, (w, qt')) := by
  apply step_query_lookup op A _ hnext hop hact
  subst hq; unfold OracleTapeMachine.lookup; dsimp only
  rw [hsub.2 i hi, hrow]; exact (matchQRow_get iNN iNS iSN iSS w.2.1 qt.2.1).trans (congrArg some hf)

private theorem subprog_oracle_ask {p blk : Program} {base q qF qT : Nat} (i : Nat)
    {w qt : Tape} (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hq : q = base + i) (hi : i < blk.length)
    (hrow : blk[i]? = some (askRow qF qT))
    (hqF : qF < p.length) (hqT : qT < p.length) :
    run p A 1 (q, (w, qt)) = (if A (queryWord qt) then qT else qF, (w, qt)) := by
  have hl : OracleTapeMachine.lookup p (q, (w, qt)) = some (qF, qT, 11) := by
    subst hq; unfold OracleTapeMachine.lookup; dsimp only
    rw [hsub.2 i hi, hrow]; exact askRow_get qF qT w.2.1 qt.2.1
  simp [run, machine, hl, hqF, hqT]

private def BlankList (xs : List Symbol) : Prop := ∀ s ∈ xs, s = none

private theorem blankList_nil : BlankList [] := fun _ h => False.elim (List.not_mem_nil h)

private theorem blankList_cons {x : Symbol} {xs : List Symbol} :
    BlankList (x :: xs) ↔ x = none ∧ BlankList xs := by
  simp [BlankList, forall_eq_or_imp]

private theorem blankList_tail {xs : List Symbol} (h : BlankList xs) : BlankList xs.tail :=
  fun s hs => h s (List.mem_of_mem_tail hs)

private theorem blankList_headD {xs : List Symbol} (h : BlankList xs) : xs.head?.getD none = none := by
  cases xs with
  | nil => rfl
  | cons a tl => rw [(blankList_cons.mp h).1]; rfl

private def BlankTape (qt : Tape) : Prop :=
  BlankList qt.1 ∧ qt.2.1 = none ∧ BlankList qt.2.2

private theorem blankTape_initial : BlankTape blank :=
  ⟨blankList_nil, rfl, blankList_nil⟩

private def UnaryTape (n : Nat) (qt : Tape) : Prop :=
  ∃ ql, qt.1 = List.replicate n (some true) ++ ql ∧ BlankList ql ∧ qt.2.1 = none ∧ BlankList qt.2.2

private theorem unaryTape_zero_of_blank {qt : Tape} (h : BlankTape qt) : UnaryTape 0 qt :=
  ⟨qt.1, by simp, h.1, h.2.1, h.2.2⟩

private theorem blankTape_of_unary_zero {qt : Tape} (h : UnaryTape 0 qt) : BlankTape qt := by
  obtain ⟨ql, h1, hql, h2, h3⟩ := h
  exact ⟨by simpa using h1 ▸ hql, h2, h3⟩

private def TapeAt (ls : List Symbol) (cur : List Symbol) (t : Tape) : Prop :=
  ∃ rt, BlankList rt ∧ t = (ls, (cur ++ rt).head?.getD none, (cur ++ rt).tail)

private theorem tapeAt_initial (xs : Word) : TapeAt [] (xs.map some) (BinaryMachine.initial xs).2 :=
  ⟨[], blankList_nil, by simp [BinaryMachine.initial]⟩

private theorem tapeAt_head_cons {ls : List Symbol} {a : Symbol} {rest : List Symbol} {t : Tape}
    (h : TapeAt ls (a :: rest) t) : t.2.1 = a := by
  obtain ⟨rt, _, rfl⟩ := h; rfl

private theorem tapeAt_head_nil {ls : List Symbol} {t : Tape}
    (h : TapeAt ls [] t) : t.2.1 = none := by
  obtain ⟨rt, hrt, rfl⟩ := h; simpa using blankList_headD hrt

private theorem tapeAt_right_cons {ls : List Symbol} {a : Symbol} {rest : List Symbol} {t : Tape}
    (h : TapeAt ls (a :: rest) t) : TapeAt (a :: ls) rest (bmR t) := by
  obtain ⟨rt, hrt, rfl⟩ := h
  exact ⟨rt, hrt, by simp [BinaryMachine.right]⟩

private theorem tapeAt_right_nil {ls : List Symbol} {t : Tape}
    (h : TapeAt ls [] t) : TapeAt (none :: ls) [] (bmR t) := by
  obtain ⟨rt, hrt, rfl⟩ := h
  exact ⟨rt.tail, blankList_tail hrt, by simp [BinaryMachine.right, blankList_headD hrt]⟩

private theorem tapeAt_left_cons {a : Symbol} {ls cur : List Symbol} {t : Tape}
    (h : TapeAt (a :: ls) cur t) : TapeAt ls (a :: cur) (bmL t) := by
  obtain ⟨rt, hrt, rfl⟩ := h
  cases cur with
  | nil =>
      exact ⟨none :: rt.tail, blankList_cons.mpr ⟨rfl, blankList_tail hrt⟩,
        by simp [BinaryMachine.left, blankList_headD hrt]⟩
  | cons b tl =>
      exact ⟨rt, hrt, by simp [BinaryMachine.left]⟩

private theorem tapeAt_left_blank {ls cur : List Symbol} {t : Tape}
    (hls : BlankList ls) (h : TapeAt ls cur t) :
    TapeAt ls.tail (none :: cur) (bmL t) := by
  obtain ⟨rt, hrt, rfl⟩ := h
  cases cur with
  | nil =>
      exact ⟨none :: rt.tail, blankList_cons.mpr ⟨rfl, blankList_tail hrt⟩,
        by simp [BinaryMachine.left, blankList_headD hls, blankList_headD hrt]⟩
  | cons b tl =>
      exact ⟨rt, hrt, by simp [BinaryMachine.left, blankList_headD hls]⟩

private theorem tapeAt_write_cons {ls : List Symbol} {a s : Symbol} {rest : List Symbol} {t : Tape}
    (h : TapeAt ls (a :: rest) t) : TapeAt ls (s :: rest) (bmW s t) := by
  obtain ⟨rt, hrt, rfl⟩ := h
  exact ⟨rt, hrt, by simp [BinaryMachine.write]⟩

private theorem tapeAt_write_nil {ls : List Symbol} {s : Symbol} {t : Tape}
    (h : TapeAt ls [] t) : TapeAt ls [s] (bmW s t) := by
  obtain ⟨rt, hrt, rfl⟩ := h
  exact ⟨rt.tail, blankList_tail hrt, by simp [BinaryMachine.write]⟩

/-- 1-row block: advance Work right across `blk.map some` and step past `[none]`. -/
private def skipBlk (base next : Nat) : Program :=
  [wRow (next, next, 2) (base, base, 2) (base, base, 2)]

private theorem skipBlk_spec {p : Program} {base next : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (skipBlk base next)) (hnext : next < p.length) :
    ∀ (blk : Word) (ls rest : List Symbol) (w qt : Tape),
      TapeAt ls (blk.map some ++ (none :: rest)) w →
      ∃ t ≤ blk.length + 1, ∃ w',
        run p A t (base, (w, qt)) = (next, (w', qt)) ∧
        TapeAt (none :: (blk.reverse.map some ++ ls)) rest w' := by
  intro blk
  induction blk with
  | nil =>
      intro ls rest w qt hw
      have hh : w.2.1 = none := tapeAt_head_cons hw
      have hstep : run p A 1 (base, (w, qt)) = (next, (bmR w, qt)) :=
        subprog_work_wRow 0 2 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by simp [hh]) hnext (dt rfl) rfl
      exact ⟨1, Nat.le_refl _, BinaryMachine.right w, hstep, by simpa using tapeAt_right_cons hw⟩
  | cons b bs ih =>
      intro ls rest w qt hw
      have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
      have hh : w.2.1 = some b := tapeAt_head_cons hw'
      have hbase := subprog_base_lt hsub (dt rfl)
      have h1 : run p A 1 (base, (w, qt)) = (base, (bmR w, qt)) :=
        subprog_work_wRow 0 2 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by cases b <;> simp [hh]) hbase (dt rfl) rfl
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ := ih (some b :: ls) rest (bmR w) qt (tapeAt_right_cons hw')
      refine ⟨1 + t₂, by simp; omega, w₂, ?_, ?_⟩
      · rchain [h1, hrun₂]
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using htw₂

/-- 2-row block: starting ON `[none]` (`TapeAt (blk.reverse.map some ++ ls') (none :: rest)`),
walk left across `blk` onto the preceding `none`. -/
private def rewindBlk (base next : Nat) : Program :=
  [jumpRow (base + 1) 1,
   wRow (next, next, 3) (base + 1, base + 1, 1) (base + 1, base + 1, 1)]

private theorem rewindScan_spec {p : Program} {base next : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (rewindBlk base next)) (hnext : next < p.length) :
    ∀ (revBlk : Word) (ls' cur : List Symbol) (w qt : Tape),
      (ls'.head?.getD none = none) →
      TapeAt (revBlk.map some ++ ls') cur w →
      ∃ t ≤ revBlk.length + 2, ∃ w',
        run p A t (base + 1, (bmL w, qt)) = (next, (w', qt)) ∧
        TapeAt ls'.tail (none :: revBlk.reverse.map some ++ cur) w' := by
  intro revBlk
  induction revBlk with
  | nil =>
      intro ls' cur w qt hls' hw
      have hwL : TapeAt ls'.tail (none :: cur) (bmL w) := by
        cases ls' with
        | nil => exact tapeAt_left_blank blankList_nil (by simpa using hw)
        | cons s tl =>
            have hs : s = none := by simpa using hls'
            subst hs
            exact tapeAt_left_cons (by simpa using hw)
      have hh : (bmL w).2.1 = none := tapeAt_head_cons hwL
      have hstep : run p A 1 (base + 1, (bmL w, qt)) =
          (next, (bmW none (bmL w), qt)) :=
        subprog_work_wRow 1 3 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hnext (dt rfl) rfl
      exact ⟨1, by omega, _, hstep, by simpa using tapeAt_write_cons hwL⟩
  | cons b bs ih =>
      intro ls' cur w qt hls' hw
      have hwL : TapeAt (bs.map some ++ ls') (some b :: cur) (bmL w) :=
        tapeAt_left_cons (by simpa using hw)
      have hh : (bmL w).2.1 = some b := tapeAt_head_cons hwL
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hstep : run p A 1 (base + 1, (bmL w, qt)) =
          (base + 1, (bmL (bmL w), qt)) :=
        subprog_work_wRow 1 1 A hsub rfl (dt rfl) rfl
          (by cases b <;> simp [hh]) hb1 (dt rfl) rfl
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ := ih ls' (some b :: cur) (bmL w) qt hls' hwL
      refine ⟨1 + t₂, by simp; omega, w₂, ?_, ?_⟩
      · rchain [hstep, hrun₂]
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using htw₂

private theorem rewindBlk_spec {p : Program} {base next : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (rewindBlk base next)) (hnext : next < p.length)
    (blk : Word) (ls' rest : List Symbol) (w qt : Tape)
    (hls' : ls'.head?.getD none = none)
    (hw : TapeAt (blk.reverse.map some ++ ls') (none :: rest) w) :
    ∃ t ≤ blk.length + 3, ∃ w',
      run p A t (base, (w, qt)) = (next, (w', qt)) ∧
      TapeAt ls'.tail (none :: (blk.map some ++ (none :: rest))) w' := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  have h1 : run p A 1 (base, (w, qt)) = (base + 1, (bmL w, qt)) :=
    subprog_work_jump 0 1 A hsub (Nat.add_zero base).symm (dt rfl) rfl
      hb1 (dt rfl) rfl
  obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ :=
    rewindScan_spec A hsub hnext blk.reverse ls' (none :: rest) w qt hls' hw
  refine ⟨1 + t₂, by simp at ht₂; omega, w₂, ?_, ?_⟩
  · rchain [h1, hrun₂]
  · simpa [List.reverse_reverse, List.append_assoc] using htw₂

/-- 5-row block: destructively parse `unary v` from `rem_x` (erasing to `none`s)
and push `UnaryTape v` onto an initially `BlankTape` Query tape. -/
private def readUnaryBlk (base next rej : Nat) : Program :=
  [wRow (rej, rej, 4) (base + 4, base + 4, 3) (base + 1, base + 1, 3),
   jumpRow (base + 2) 2,
   jumpRow (base + 3) 10,
   jumpRow base 7,
   jumpRow next 2]

private theorem readUnaryBlk_loop {p : Program} {base next rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (readUnaryBlk base next rej))
    (hnext : next < p.length) (hrej : rej < p.length) :
    ∀ (rem : Word) (acc : Nat) (ls rest : List Symbol) (w qt : Tape),
      BlankList ls →
      TapeAt ls (rem.map some ++ (none :: rest)) w →
      UnaryTape acc qt →
      match parseUnary rem with
      | some (v, rem') =>
          ∃ t ≤ 4 * v + 2, ∃ ls' w' qt',
            run p A t (base, (w, qt)) = (next, (w', qt')) ∧
            BlankList ls' ∧
            TapeAt (none :: ls') (rem'.map some ++ (none :: rest)) w' ∧
            UnaryTape (acc + v) qt'
      | none =>
          ∃ t ≤ 4 * rem.length + 1, ∃ w' qt',
            run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  intro rem
  induction rem with
  | nil =>
      intro acc ls rest w qt _ hw _
      dsimp only [parseUnary]
      have hh : w.2.1 = none := tapeAt_head_cons hw
      have h1 : run p A 1 (base, (w, qt)) = (rej, (bmW (some false) w, qt)) :=
        subprog_work_wRow 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by simp [hh]) hrej (dt rfl) rfl
      exact ⟨1, by omega, _, qt, h1⟩
  | cons b bs ih =>
      intro acc ls rest w qt hls hw hqt
      have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
      have hh : w.2.1 = some b := tapeAt_head_cons hw'
      have hb0 := subprog_base_lt hsub (dt rfl)
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb2 := subprog_state_lt 2 hsub (dt rfl)
      have hb3 := subprog_state_lt 3 hsub (dt rfl)
      have hb4 := subprog_state_lt 4 hsub (dt rfl)
      cases b with
      | false =>
          dsimp only [parseUnary]
          have s1 : run p A 1 (base, (w, qt)) = (base + 4, (bmW none w, qt)) :=
            subprog_work_wRow 0 3 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by simp [hh]) hb4 (dt rfl) rfl
          have s2 : run p A 1 (base + 4, (bmW none w, qt)) =
              (next, (bmR (bmW none w), qt)) :=
            subprog_work_jump 4 2 A hsub rfl (dt rfl) rfl
              hnext (dt rfl) rfl
          have hrun : run p A 2 (base, (w, qt)) =
              (next, (bmR (bmW none w), qt)) := run2 s1 s2
          exact ⟨2, by omega, ls, bmR (bmW none w), qt,
            hrun, hls,
            tapeAt_right_cons (tapeAt_write_cons hw'), by simpa using hqt⟩
      | true =>
          have s1 : run p A 1 (base, (w, qt)) = (base + 1, (bmW none w, qt)) :=
            subprog_work_wRow 0 3 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by simp [hh]) hb1 (dt rfl) rfl
          let w1 := bmR (bmW none w)
          have s2 : run p A 1 (base + 1, (bmW none w, qt)) = (base + 2, (w1, qt)) :=
            subprog_work_jump 1 2 A hsub rfl (dt rfl) rfl
              hb2 (dt rfl) rfl
          let qt1 := bmW (some true) qt
          have s3 : run p A 1 (base + 2, (w1, qt)) = (base + 3, (w1, qt1)) :=
            subprog_query_jump 2 10 A hsub rfl (dt rfl) rfl
              hb3 (dt rfl) rfl
          let qt2 := bmR qt1
          have s4 : run p A 1 (base + 3, (w1, qt1)) = (base, (w1, qt2)) :=
            subprog_query_jump 3 7 A hsub rfl (dt rfl) rfl
              hb0 (dt rfl) rfl
          have h4 : run p A 4 (base, (w, qt)) = (base, (w1, qt2)) := run4 s1 s2 s3 s4
          have hqt2 : UnaryTape (acc + 1) qt2 := by
            obtain ⟨ql, hq1, hql, _, hqr⟩ := hqt
            refine ⟨ql, ?_, hql, blankList_headD hqr, blankList_tail hqr⟩
            simp [qt2, qt1, BinaryMachine.right, BinaryMachine.write, hq1, List.replicate_succ]
          have hw1 : TapeAt (none :: ls) (bs.map some ++ (none :: rest)) w1 :=
            tapeAt_right_cons (tapeAt_write_cons hw')
          have hrec := ih (acc + 1) (none :: ls) rest w1 qt2 (blankList_cons.mpr ⟨rfl, hls⟩) hw1 hqt2
          cases hp : parseUnary bs with
          | none =>
              rw [hp] at hrec
              simp only [parseUnary, hp, Option.map_none]
              obtain ⟨t₂, ht₂, wf, qtf, hrun₂⟩ := hrec
              refine ⟨4 + t₂, by simp; omega, wf, qtf, ?_⟩
              rchain [h4, hrun₂]
          | some pv =>
              rcases pv with ⟨v, rem'⟩
              rw [hp] at hrec
              simp only [parseUnary, hp, Option.map_some]
              obtain ⟨t₂, ht₂, ls', wf, qtf, hrun₂, hls', hwf, hqtf⟩ := hrec
              refine ⟨4 + t₂, by omega, ls', wf, qtf, ?_, hls', hwf, by simpa [Nat.add_assoc, Nat.add_comm 1 v] using hqtf⟩
              rchain [h4, hrun₂]

/-- 3-row block: check that Work block `raw` (terminated by `none :: rest`) has length
EXACTLY `v` (from `UnaryTape v` on Query), clearing Query to `BlankTape` and stepping
Work right past `raw.map some ++ [none]`. -/
private def matchLenBlk (base next rej : Nat) : Program :=
  [jumpRow (base + 1) 6,
   matchQRow (next, next, 2) (rej, rej, 4) (rej, rej, 4) (base + 2, base + 2, 8),
   jumpRow base 2]

private theorem matchLenBlk_spec {p : Program} {base next rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (matchLenBlk base next rej))
    (hnext : next < p.length) (hrej : rej < p.length) :
    ∀ (v : Nat) (raw : Word) (ls rest : List Symbol) (w qt : Tape),
      TapeAt ls (raw.map some ++ (none :: rest)) w →
      UnaryTape v qt →
      if raw.length = v then
        ∃ t ≤ 3 * v + 2, ∃ w' qt',
          run p A t (base, (w, qt)) = (next, (w', qt')) ∧
          TapeAt (none :: (raw.reverse.map some ++ ls)) rest w' ∧
          BlankTape qt'
      else
        ∃ t ≤ 3 * v + 2, ∃ w' qt',
          run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  intro v
  induction v with
  | zero =>
      intro raw ls rest w qt hw hqt
      obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
      simp only [List.replicate_zero, List.nil_append] at hq1
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, bmL qt)) :=
        subprog_query_jump 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hb1 (dt rfl) rfl
      have hqL_head : (bmL qt).2.1 = none := by
        simp [BinaryMachine.left, hq1, blankList_headD hql]
      have hqL_blank : BlankTape (bmL qt) := by
        refine ⟨by simp [BinaryMachine.left, hq1, blankList_tail hql], hqL_head, ?_⟩
        simp [BinaryMachine.left, hq2, blankList_cons, hq3]
      cases raw with
      | nil =>
          simp only [List.length_nil, ↓reduceIte]
          have hw_head : w.2.1 = none := tapeAt_head_cons hw
          have s2 : run p A 1 (base + 1, (w, bmL qt)) =
              (next, (bmR w, bmL qt)) :=
            subprog_work_matchQRow 1 2 A hsub rfl (dt rfl) rfl
              (by simp [hqL_head, hw_head]) hnext (dt rfl) rfl
          refine ⟨2, by omega, bmR w, bmL qt, ?_, ?_, hqL_blank⟩
          · exact run2 s1 s2
          · simpa using tapeAt_right_cons hw
      | cons b bs =>
          simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
          have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
          have hw_head : w.2.1 = some b := tapeAt_head_cons hw'
          have s2 : run p A 1 (base + 1, (w, bmL qt)) =
              (rej, (bmW (some false) w, bmL qt)) :=
            subprog_work_matchQRow 1 4 A hsub rfl (dt rfl) rfl
              (by cases b <;> simp [hqL_head, hw_head]) hrej (dt rfl) rfl
          exact ⟨2, by omega, bmW (some false) w, bmL qt,
            run2 s1 s2⟩
  | succ v ih =>
      intro raw ls rest w qt hw hqt
      obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
      have hb0 := subprog_base_lt hsub (dt rfl)
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb2 := subprog_state_lt 2 hsub (dt rfl)
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, bmL qt)) :=
        subprog_query_jump 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hb1 (dt rfl) rfl
      have hqL_head : (bmL qt).2.1 = some true := by
        simp [BinaryMachine.left, hq1, List.replicate_succ]
      cases raw with
      | nil =>
          simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte]
          have hw_head : w.2.1 = none := tapeAt_head_cons hw
          have s2 : run p A 1 (base + 1, (w, bmL qt)) =
              (rej, (bmW (some false) w, bmL qt)) :=
            subprog_work_matchQRow 1 4 A hsub rfl (dt rfl) rfl
              (by simp [hqL_head, hw_head]) hrej (dt rfl) rfl
          exact ⟨2, by omega, bmW (some false) w, bmL qt,
            run2 s1 s2⟩
      | cons b bs =>
          have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
          have hw_head : w.2.1 = some b := tapeAt_head_cons hw'
          let qt' := bmW none (bmL qt)
          have s2 : run p A 1 (base + 1, (w, bmL qt)) = (base + 2, (w, qt')) :=
            subprog_query_matchQRow 1 8 A hsub rfl (dt rfl) rfl
              (by cases b <;> simp [hqL_head, hw_head]) hb2 (dt rfl) rfl
          let w1 := bmR w
          have s3 : run p A 1 (base + 2, (w, qt')) = (base, (w1, qt')) :=
            subprog_work_jump 2 2 A hsub rfl (dt rfl) rfl
              hb0 (dt rfl) rfl
          have h3 : run p A 3 (base, (w, qt)) = (base, (w1, qt')) := run3 s1 s2 s3
          have hqt' : UnaryTape v qt' := by
            refine ⟨ql, ?_, hql, rfl, ?_⟩
            · simp [qt', BinaryMachine.write, BinaryMachine.left, hq1, List.replicate_succ]
            · simp [qt', BinaryMachine.write, BinaryMachine.left, hq2, blankList_cons, hq3]
          have hrec := ih bs (some b :: ls) rest w1 qt' (tapeAt_right_cons hw') hqt'
          by_cases heq : bs.length = v
          · have heq' : (b :: bs).length = v + 1 := by simp [heq]
            simp only [heq, ↓reduceIte] at hrec
            simp only [heq', ↓reduceIte]
            obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ := hrec
            refine ⟨3 + t₂, by omega, wf, qtf, ?_, ?_, hqtf⟩
            · rchain [h3, hrun₂]
            · simpa [List.reverse_cons, List.map_append, List.append_assoc] using hwf
          · have heq' : (b :: bs).length ≠ v + 1 := by simp [heq]
            simp only [heq, ↓reduceIte] at hrec
            simp only [heq', ↓reduceIte]
            obtain ⟨t₂, ht₂, wf, qtf, hrun₂⟩ := hrec
            refine ⟨3 + t₂, by omega, wf, qtf, ?_⟩
            rchain [h3, hrun₂]

/-- 5-row block: given `UnaryTape idx` on Query and Work at `blk.map some ++ (none :: rest)`,
check `idx < blk.length`, clear Query to `BlankTape`, advance Work ONTO the `[none]` right
after `blk` (`TapeAt (blk.reverse.map some ++ ls) (none :: rest)`), and branch to `nextF`/`nextT`
according to `blk[idx]`. -/
private def indexBlk (base nextF nextT rej : Nat) : Program :=
  [wRow (rej, rej, 4) (base + 1, base + 1, 6) (base + 1, base + 1, 6),
   q0Row (rej, rej, 4) (base + 3, base + 3, 2) (base + 4, base + 4, 2) (base + 2, base + 2, 8),
   jumpRow base 2,
   wRow (nextF, nextF, 3) (base + 3, base + 3, 2) (base + 3, base + 3, 2),
   wRow (nextT, nextT, 3) (base + 4, base + 4, 2) (base + 4, base + 4, 2)]

private theorem scanToNone_spec {p blk : Program} {base next : Nat} (i : Nat) (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hi : i < blk.length)
    (hrow : blk[i]? = some (wRow (next, next, 3) (base + i, base + i, 2) (base + i, base + i, 2)))
    (hnext : next < p.length) :
    ∀ (rem : Word) (ls rest : List Symbol) (w qt : Tape),
      TapeAt ls (rem.map some ++ (none :: rest)) w →
      ∃ t ≤ rem.length + 1, ∃ w',
        run p A t (base + i, (w, qt)) = (next, (w', qt)) ∧
        TapeAt (rem.reverse.map some ++ ls) (none :: rest) w' := by
  have hst := subprog_state_lt i hsub hi
  intro rem
  induction rem with
  | nil =>
      intro ls rest w qt hw
      have hh : w.2.1 = none := tapeAt_head_cons hw
      have s1 : run p A 1 (base + i, (w, qt)) = (next, (bmW none w, qt)) :=
        subprog_work_wRow i 3 A hsub rfl hi hrow (by simp [hh]) hnext (dt rfl) rfl
      exact ⟨1, Nat.le_refl _, _, s1, by simpa using tapeAt_write_cons hw⟩
  | cons b bs ih =>
      intro ls rest w qt hw
      have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
      have hh : w.2.1 = some b := tapeAt_head_cons hw'
      have s1 : run p A 1 (base + i, (w, qt)) = (base + i, (bmR w, qt)) :=
        subprog_work_wRow i 2 A hsub rfl hi hrow (by cases b <;> simp [hh]) hst (dt rfl) rfl
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ := ih (some b :: ls) rest (bmR w) qt (tapeAt_right_cons hw')
      refine ⟨1 + t₂, by simp; omega, w₂, ?_, ?_⟩
      · rchain [s1, hrun₂]
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using htw₂

private theorem indexBlk_spec {p : Program} {base nextF nextT rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (indexBlk base nextF nextT rej))
    (hnextF : nextF < p.length) (hnextT : nextT < p.length) (hrej : rej < p.length) :
    ∀ (idx : Nat) (blk : Word) (ls rest : List Symbol) (w qt : Tape),
      TapeAt ls (blk.map some ++ (none :: rest)) w →
      UnaryTape idx qt →
      if hlt : idx < blk.length then
        ∃ t ≤ 3 * blk.length + 3, ∃ w' qt',
          run p A t (base, (w, qt)) = ((if blk[idx] then nextT else nextF), (w', qt')) ∧
          TapeAt (blk.reverse.map some ++ ls) (none :: rest) w' ∧
          BlankTape qt'
      else
        ∃ t ≤ 3 * blk.length + 2, ∃ w' qt',
          run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  intro idx
  induction idx with
  | zero =>
      intro blk ls rest w qt hw hqt
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb3 := subprog_state_lt 3 hsub (dt rfl)
      have hb4 := subprog_state_lt 4 hsub (dt rfl)
      cases blk with
      | nil =>
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
          have hh : w.2.1 = none := tapeAt_head_cons hw
          have s1 : run p A 1 (base, (w, qt)) = (rej, (bmW (some false) w, qt)) :=
            subprog_work_wRow 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by simp [hh]) hrej (dt rfl) rfl
          exact ⟨1, by omega, _, qt, s1⟩
      | cons b bs =>
          simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
          have hh : w.2.1 = some b := tapeAt_head_cons hw'
          obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
          simp only [List.replicate_zero, List.nil_append] at hq1
          let qtL := bmL qt
          have hqL_head : qtL.2.1 = none := by simp [qtL, BinaryMachine.left, hq1, blankList_headD hql]
          have hqL_blank : BlankTape qtL :=
            ⟨by simp [qtL, BinaryMachine.left, hq1, blankList_tail hql], hqL_head,
             by simp [qtL, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
          have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
            subprog_query_wRow 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by cases b <;> simp [hh]) hb1 (dt rfl) rfl
          have hsc : ∃ t₃ ≤ bs.length + 1, ∃ wf,
              run p A (1 + t₃) (base + 1, (w, qtL)) = ((if b then nextT else nextF), (wf, qtL)) ∧
              TapeAt (bs.reverse.map some ++ some b :: ls) (none :: rest) wf := by
            have s2 : run p A 1 (base + 1, (w, qtL)) = ((if b then base + 4 else base + 3), (bmR w, qtL)) := by
              cases b <;> exact subprog_work_q0Row 1 2 A hsub rfl (dt rfl) rfl
                (by simp [hqL_head, hh]) (by assumption) (dt rfl) rfl
            obtain ⟨t₃, ht₃, wf, hrun₃, hwf⟩ : ∃ t₃ ≤ bs.length + 1, ∃ wf,
                run p A t₃ ((if b then base + 4 else base + 3), (bmR w, qtL)) =
                  ((if b then nextT else nextF), (wf, qtL)) ∧
                TapeAt (bs.reverse.map some ++ some b :: ls) (none :: rest) wf := by
              cases b
              · exact scanToNone_spec 3 A hsub (dt rfl) rfl hnextF bs _ rest _ qtL (tapeAt_right_cons hw')
              · exact scanToNone_spec 4 A hsub (dt rfl) rfl hnextT bs _ rest _ qtL (tapeAt_right_cons hw')
            exact ⟨t₃, ht₃, wf, by rchain [s2, hrun₃], hwf⟩
          obtain ⟨t₃, ht₃, wf, hrun₃, hwf⟩ := hsc
          exact ⟨2 + t₃, by omega, wf, qtL, by rw [show 2 + t₃ = 1 + (1 + t₃) by omega, run_add_steps, s1]; exact hrun₃,
            by simpa [List.reverse_cons, List.map_append, List.append_assoc] using hwf, hqL_blank⟩
  | succ idx ih =>
      intro blk ls rest w qt hw hqt
      have hb0 := subprog_base_lt hsub (dt rfl)
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb2 := subprog_state_lt 2 hsub (dt rfl)
      cases blk with
      | nil =>
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
          have hh : w.2.1 = none := tapeAt_head_cons hw
          have s1 : run p A 1 (base, (w, qt)) = (rej, (bmW (some false) w, qt)) :=
            subprog_work_wRow 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by simp [hh]) hrej (dt rfl) rfl
          exact ⟨1, by omega, _, qt, s1⟩
      | cons b bs =>
          have hw' : TapeAt ls (some b :: (bs.map some ++ (none :: rest))) w := by simpa using hw
          have hh : w.2.1 = some b := tapeAt_head_cons hw'
          obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
          let qtL := bmL qt
          have hqL_head : qtL.2.1 = some true := by simp [qtL, BinaryMachine.left, hq1, List.replicate_succ]
          have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
            subprog_query_wRow 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by cases b <;> simp [hh]) hb1 (dt rfl) rfl
          let qt' := bmW none qtL
          have s2 : run p A 1 (base + 1, (w, qtL)) = (base + 2, (w, qt')) :=
            subprog_query_q0Row 1 8 A hsub rfl (dt rfl) rfl
              (by simp [hqL_head]) hb2 (dt rfl) rfl
          let w1 := bmR w
          have s3 : run p A 1 (base + 2, (w, qt')) = (base, (w1, qt')) :=
            subprog_work_jump 2 2 A hsub rfl (dt rfl) rfl
              hb0 (dt rfl) rfl
          have h3 : run p A 3 (base, (w, qt)) = (base, (w1, qt')) := run3 s1 s2 s3
          have hqt' : UnaryTape idx qt' :=
            ⟨ql, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq1, List.replicate_succ],
             hql, rfl, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
          have hrec := ih bs (some b :: ls) rest w1 qt' (tapeAt_right_cons hw') hqt'
          by_cases hlt : idx < bs.length
          · have hlt' : idx + 1 < (b :: bs).length := by simp [hlt]
            simp only [hlt, ↓reduceDIte] at hrec
            simp only [hlt', ↓reduceDIte, List.getElem_cons_succ]
            obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ := hrec
            refine ⟨3 + t₂, by simp; omega, wf, qtf, ?_, ?_, hqtf⟩
            · rchain [h3, hrun₂]
            · simpa [List.reverse_cons, List.map_append, List.append_assoc] using hwf
          · have hlt' : ¬idx + 1 < (b :: bs).length := by simp [hlt]
            simp only [hlt, ↓reduceDIte] at hrec
            simp only [hlt', ↓reduceDIte]
            obtain ⟨t₂, ht₂, wf, qtf, hrun₂⟩ := hrec
            refine ⟨3 + t₂, by simp; omega, wf, qtf, ?_⟩
            rchain [h3, hrun₂]

/-- 5-row block: starting ON `[none]` between `gd` and `gt`
(`TapeAt (gd.reverse.map some ++ ls) (none :: gt.map some ++ (none :: rest))`),
check `gt = eb :: gt'` and swap `[none, some eb] -> [some eb, none]`, ending ON the new `[none]`. -/
private def swapGateBlk (base : Nat) (eb : Bool) (next rej : Nat) : Program :=
  [jumpRow (base + 1) 2,
   wRow (rej, rej, 4)
     (if eb then (rej, rej, 4) else (base + 2, base + 2, 3))
     (if eb then (base + 2, base + 2, 3) else (rej, rej, 4)),
   jumpRow (base + 3) 1,
   jumpRow (base + 4) (if eb then 5 else 4),
   jumpRow next 2]

private theorem swapGateBlk_spec {p : Program} {base : Nat} {eb : Bool} {next rej : Nat}
    (A : Word → Bool)
    (hsub : SubprogAt p base (swapGateBlk base eb next rej))
    (hnext : next < p.length) (hrej : rej < p.length)
    (gd gt : Word) (ls rest : List Symbol) (w qt : Tape)
    (hw : TapeAt (gd.reverse.map some ++ ls) (none :: (gt.map some ++ (none :: rest))) w) :
    match gt with
    | [] => ∃ t ≤ 5, ∃ w', run p A t (base, (w, qt)) = (rej, (w', qt))
    | b :: gt' =>
        if b = eb then
          ∃ w', run p A 5 (base, (w, qt)) = (next, (w', qt)) ∧
            TapeAt ((gd ++ [eb]).reverse.map some ++ ls) (none :: (gt'.map some ++ (none :: rest))) w'
        else
          ∃ t ≤ 5, ∃ w', run p A t (base, (w, qt)) = (rej, (w', qt)) := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  have hb2 := subprog_state_lt 2 hsub (dt rfl)
  have hb3 := subprog_state_lt 3 hsub (dt rfl)
  have hb4 := subprog_state_lt 4 hsub (dt rfl)
  have s1 : run p A 1 (base, (w, qt)) = (base + 1, (bmR w, qt)) :=
    subprog_work_jump 0 2 A hsub (Nat.add_zero base).symm (dt rfl) rfl
      hb1 (dt rfl) rfl
  have hw1 := tapeAt_right_cons hw
  cases gt with
  | nil =>
      have hh : (bmR w).2.1 = none := tapeAt_head_cons hw1
      have s2 : run p A 1 (base + 1, (bmR w, qt)) =
          (rej, (bmW (some false) (bmR w), qt)) :=
        subprog_work_wRow 1 4 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hrej (dt rfl) rfl
      exact ⟨2, by omega, bmW (some false) (bmR w),
        run2 s1 s2⟩
  | cons b gt' =>
      have hw1' : TapeAt (none :: (gd.reverse.map some ++ ls)) (some b :: (gt'.map some ++ (none :: rest)))
          (BinaryMachine.right w) := by simpa using hw1
      have hh : (bmR w).2.1 = some b := tapeAt_head_cons hw1'
      by_cases hbe : b = eb
      · subst hbe
        simp only [↓reduceIte]
        let w2 := bmW none (bmR w)
        have s2 : run p A 1 (base + 1, (bmR w, qt)) = (base + 2, (w2, qt)) :=
          subprog_work_wRow 1 3 A hsub rfl (dt rfl) rfl
            (by cases b <;> simp [hh]) hb2 (dt rfl) rfl
        let w3 := bmL w2
        have s3 : run p A 1 (base + 2, (w2, qt)) = (base + 3, (w3, qt)) :=
          subprog_work_jump 2 1 A hsub rfl (dt rfl) rfl
            hb3 (dt rfl) rfl
        let w4 := bmW (some b) w3
        have s4 : run p A 1 (base + 3, (w3, qt)) = (base + 4, (w4, qt)) := by
          cases b
          · exact subprog_work_jump 3 4 A hsub rfl (dt rfl) rfl hb4 (dt rfl) rfl
          · exact subprog_work_jump 3 5 A hsub rfl (dt rfl) rfl hb4 (dt rfl) rfl
        let w5 := bmR w4
        have s5 : run p A 1 (base + 4, (w4, qt)) = (next, (w5, qt)) :=
          subprog_work_jump 4 2 A hsub rfl (dt rfl) rfl
            hnext (dt rfl) rfl
        refine ⟨w5, ?_, ?_⟩
        · rw [show (5 : Nat) = 1 + (1 + (1 + (1 + 1))) from rfl,
            run_add_steps, s1, run_add_steps, s2, run_add_steps, s3, run_add_steps, s4, s5]
        · have htw2 := tapeAt_write_cons (s := none) hw1'
          have htw3 := tapeAt_left_cons htw2
          have htw4 := tapeAt_write_cons (s := some b) htw3
          have htw5 := tapeAt_right_cons htw4
          simpa [w5, w4, w3, w2, List.reverse_append, List.append_assoc] using htw5
      · simp only [hbe, ↓reduceIte]
        have s2 : run p A 1 (base + 1, (bmR w, qt)) =
            (rej, (bmW (some false) (bmR w), qt)) :=
          subprog_work_wRow 1 4 A hsub rfl (dt rfl) rfl
            (by cases b <;> cases eb <;> simp_all) hrej (dt rfl) rfl
        exact ⟨2, by omega, bmW (some false) (bmR w),
          run2 s1 s2⟩

/-! ### Section 2.2: Chain Combinators, Oracle Query Blocks, and `satVerifierProg` -/

private theorem tapeAt_nil_iff_singleton_none {ls : List Symbol} {t : Tape} :
    TapeAt ls [] t ↔ TapeAt ls [none] t := by
  constructor
  · rintro ⟨rt, hrt, rfl⟩
    exact ⟨rt.tail, blankList_tail hrt, by simp [blankList_headD hrt]⟩
  · rintro ⟨rt, hrt, rfl⟩
    exact ⟨none :: rt, blankList_cons.mpr ⟨rfl, hrt⟩, rfl⟩

private theorem tapeAt_double_none {ls : List Symbol} {t : Tape}
    (h : TapeAt ls [none, none] t) : TapeAt ls [none] t := by
  obtain ⟨rt, hrt, rfl⟩ := h
  exact ⟨none :: rt, blankList_cons.mpr ⟨rfl, hrt⟩, rfl⟩

private def revChain : List Word → List Symbol → List Symbol
  | [], ls => ls
  | b :: bs, ls => b.reverse.map some ++ (none :: revChain bs ls)

private def fwdChain : List Word → List Symbol → List Symbol
  | [], rest => rest
  | b :: bs, rest => b.map some ++ (none :: fwdChain bs rest)

private def sumLengths : List Word → Nat
  | [] => 0
  | b :: bs => b.length + sumLengths bs

@[simp] private theorem fwdChain_append (xs ys : List Word) (rest : List Symbol) :
    fwdChain (xs ++ ys) rest = fwdChain xs (fwdChain ys rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [fwdChain, ih]

@[simp] private theorem sumLengths_append (xs ys : List Word) :
    sumLengths (xs ++ ys) = sumLengths xs + sumLengths ys := by
  induction xs with
  | nil => simp [sumLengths]
  | cons x xs ih => simp [sumLengths, ih]; omega

@[simp] private theorem sumLengths_reverse (xs : List Word) :
    sumLengths xs.reverse = sumLengths xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumLengths, ih]; omega

private theorem subprogAt_split {p blk₁ blk₂ : Program} {base : Nat}
    (h : SubprogAt p base (blk₁ ++ blk₂)) :
    SubprogAt p base blk₁ ∧ SubprogAt p (base + blk₁.length) blk₂ := by
  rcases h with ⟨hlen, hget⟩
  rw [List.length_append] at hlen
  refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · rw [hget i (by rw [List.length_append]; omega), List.getElem?_append_left hi]
  · have hidx : base + blk₁.length + i = base + (blk₁.length + i) := by omega
    rw [hidx, hget (blk₁.length + i) (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

@[simp] private theorem skipBlk_length (base next : Nat) : (skipBlk base next).length = 1 := rfl
@[simp] private theorem rewindBlk_length (base next : Nat) : (rewindBlk base next).length = 2 := rfl
@[simp] private theorem readUnaryBlk_length (base next rej : Nat) : (readUnaryBlk base next rej).length = 5 := rfl
@[simp] private theorem matchLenBlk_length (base next rej : Nat) : (matchLenBlk base next rej).length = 3 := rfl
@[simp] private theorem indexBlk_length (base nextF nextT rej : Nat) : (indexBlk base nextF nextT rej).length = 5 := rfl
@[simp] private theorem swapGateBlk_length (base : Nat) (eb : Bool) (next rej : Nat) :
    (swapGateBlk base eb next rej).length = 5 := rfl

private def skipKBlk : Nat → Nat → Nat → Program
  | 0, _, _ => []
  | 1, base, next => skipBlk base next
  | k + 2, base, next => skipBlk base (base + 1) ++ skipKBlk (k + 1) (base + 1) next

@[simp] private theorem skipKBlk_length : ∀ k base next, (skipKBlk k base next).length = k
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | k + 2, base, next => by
      simp [skipKBlk, skipKBlk_length (k + 1)]; omega

private theorem skipKBlk_spec {p : Program} :
    ∀ (todo : List Word) {base next : Nat} (A : Word → Bool),
      SubprogAt p base (skipKBlk todo.length base next) →
      todo ≠ [] → next < p.length →
      ∀ (done : List Word) (ls rest : List Symbol) (w qt : Tape),
      TapeAt (none :: revChain done ls) (fwdChain todo rest) w →
      ∃ t ≤ sumLengths todo + todo.length, ∃ w',
        run p A t (base, (w, qt)) = (next, (w', qt)) ∧
        TapeAt (none :: revChain (todo.reverse ++ done) ls) rest w'
  | [], _, _, _, _, hne, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [b], base, next, A, hsub, _, hnext, done, ls, rest, w, qt, hw => by
      dsimp only [List.length_singleton, skipKBlk] at hsub
      obtain ⟨t, ht, w', hrun, htw⟩ := skipBlk_spec A hsub hnext b (none :: revChain done ls) rest w qt hw
      exact ⟨t, by simpa [sumLengths] using ht, w', hrun, by simpa [revChain] using htw⟩
  | b₁ :: b₂ :: bs, base, next, A, hsub, _, hnext, done, ls, rest, w, qt, hw => by
      dsimp only [List.length_cons, skipKBlk] at hsub
      obtain ⟨hsub1, hsub2⟩ := subprogAt_split hsub
      dsimp only [skipBlk_length] at hsub2
      have hb1 : base + 1 < p.length := subprog_base_lt hsub2 (by simp)
      obtain ⟨t₁, ht₁, w₁, hrun₁, htw₁⟩ :=
        skipBlk_spec A hsub1 hb1 b₁ (none :: revChain done ls) (fwdChain (b₂ :: bs) rest) w qt hw
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ :=
        skipKBlk_spec (b₂ :: bs) A hsub2 (List.cons_ne_nil _ _) hnext (b₁ :: done) ls rest w₁ qt
          (by simpa [revChain] using htw₁)
      refine ⟨t₁ + t₂, ?_, w₂, ?_, ?_⟩
      · simp [sumLengths] at ht₁ ht₂ ⊢; omega
      · rchain [hrun₁, hrun₂]
      · simpa [List.reverse_cons, List.append_assoc] using htw₂

private def rewindKBlk : Nat → Nat → Nat → Program
  | 0, _, next => [jumpRow next 2]
  | k + 1, base, next => rewindBlk base (base + 2) ++ rewindKBlk k (base + 2) next

@[simp] private theorem rewindKBlk_length : ∀ k base next, (rewindKBlk k base next).length = 2 * k + 1
  | 0, _, _ => rfl
  | k + 1, base, next => by
      simp [rewindKBlk, rewindKBlk_length k]; omega

private theorem rewindKBlk_spec {p : Program} :
    ∀ (segs : List Word) {base next : Nat} (A : Word → Bool),
      SubprogAt p base (rewindKBlk segs.length base next) →
      next < p.length →
      ∀ (ls rest : List Symbol) (w qt : Tape),
      TapeAt (revChain segs ls) (none :: rest) w →
      ∃ t ≤ sumLengths segs + 3 * segs.length + 1, ∃ w',
        run p A t (base, (w, qt)) = (next, (w', qt)) ∧
        TapeAt (none :: ls) (fwdChain segs.reverse rest) w'
  | [], base, next, A, hsub, hnext, ls, rest, w, qt, hw => by
      dsimp only [List.length_nil, rewindKBlk] at hsub
      have s1 : run p A 1 (base, (w, qt)) = (next, (bmR w, qt)) :=
        subprog_work_jump 0 2 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hnext (dt rfl) rfl
      exact ⟨1, by simp [sumLengths], BinaryMachine.right w, s1, by simpa [revChain, fwdChain] using tapeAt_right_cons hw⟩
  | b :: bs, base, next, A, hsub, hnext, ls, rest, w, qt, hw => by
      dsimp only [List.length_cons, rewindKBlk] at hsub
      obtain ⟨hsub1, hsub2⟩ := subprogAt_split hsub
      dsimp only [rewindBlk_length] at hsub2
      have hb2 : base + 2 < p.length := subprog_base_lt hsub2 (by simp)
      obtain ⟨t₁, ht₁, w₁, hrun₁, htw₁⟩ :=
        rewindBlk_spec A hsub1 hb2 b (none :: revChain bs ls) rest w qt rfl
          (by simpa [revChain] using hw)
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ :=
        rewindKBlk_spec bs A hsub2 hnext ls (b.map some ++ (none :: rest)) w₁ qt
          (by simpa using htw₁)
      refine ⟨t₁ + t₂, ?_, w₂, ?_, ?_⟩
      · simp [sumLengths] at ht₁ ht₂ ⊢; omega
      · rchain [hrun₁, hrun₂]
      · simpa [List.reverse_cons, fwdChain_append, fwdChain] using htw₂

private def acceptBlk (base : Nat) : Program :=
  [jumpRow (base + 1) 5, jumpRow (base + 1) 0]

@[simp] private theorem acceptBlk_length (base : Nat) : (acceptBlk base).length = 2 := rfl

private theorem acceptBlk_spec {p : Program} {base : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (acceptBlk base)) (w qt : Tape) :
    ∃ sf, run p A 1 (base, (w, qt)) = sf ∧ machine p sf = .halt (some true) := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  let w' := bmW (some true) w
  have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w', qt)) :=
    subprog_work_jump 0 5 A hsub (Nat.add_zero base).symm (dt rfl) rfl
      hb1 (dt rfl) rfl
  refine ⟨(base + 1, (w', qt)), s1, ?_⟩
  have hl : OracleTapeMachine.lookup p (base + 1, (w', qt)) = some (base + 1, base + 1, 0) := by
    unfold OracleTapeMachine.lookup; dsimp only
    rw [hsub.2 1 (dt rfl)]; exact jumpRow_get (base + 1) 0 w'.2.1 qt.2.1
  have hw' : w'.2.1 = some true := by simp [w', BinaryMachine.write]
  simp [machine, hl, hw']

private def rejectBlk (base : Nat) : Program :=
  [jumpRow (base + 1) 4, jumpRow (base + 1) 0]

@[simp] private theorem rejectBlk_length (base : Nat) : (rejectBlk base).length = 2 := rfl

private theorem rejectBlk_spec {p : Program} {base : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (rejectBlk base)) (w qt : Tape) :
    ∃ sf, run p A 1 (base, (w, qt)) = sf ∧ machine p sf = .halt (some false) := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  let w' := bmW (some false) w
  have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w', qt)) :=
    subprog_work_jump 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
      hb1 (dt rfl) rfl
  refine ⟨(base + 1, (w', qt)), s1, ?_⟩
  have hl : OracleTapeMachine.lookup p (base + 1, (w', qt)) = some (base + 1, base + 1, 0) := by
    unfold OracleTapeMachine.lookup; dsimp only
    rw [hsub.2 1 (dt rfl)]; exact jumpRow_get (base + 1) 0 w'.2.1 qt.2.1
  have hw' : w'.2.1 = some false := by simp [w', BinaryMachine.write]
  simp [machine, hl, hw']

private def initPadBlk (base next : Nat) : Program :=
  [wRow (base + 1, base + 1, 3) (base, base, 2) (base, base, 2)] ++
    rewindBlk (base + 1) (base + 3) ++ [jumpRow next 2]

@[simp] private theorem initPadBlk_length (base next : Nat) : (initPadBlk base next).length = 4 := rfl

private theorem initScan_spec {p : Program} {base : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base [wRow (base + 1, base + 1, 3) (base, base, 2) (base, base, 2)])
    (hb1 : base + 1 < p.length) :
    ∀ (rem : Word) (ls : List Symbol) (w qt : Tape),
      TapeAt ls (rem.map some) w →
      ∃ t ≤ rem.length + 1, ∃ w',
        run p A t (base, (w, qt)) = (base + 1, (w', qt)) ∧
        TapeAt (rem.reverse.map some ++ ls) [none] w' := by
  have hb0 := subprog_base_lt hsub (dt rfl)
  intro rem
  induction rem with
  | nil =>
      intro ls w qt hw
      have hw' : TapeAt ls [none] w := tapeAt_nil_iff_singleton_none.mp (by simpa using hw)
      have hh : w.2.1 = none := tapeAt_head_cons hw'
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (bmW none w, qt)) :=
        subprog_work_wRow 0 3 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by simp [hh]) hb1 (dt rfl) rfl
      exact ⟨1, Nat.le_refl _, _, s1, by simpa using tapeAt_write_cons (s := none) hw'⟩
  | cons b bs ih =>
      intro ls w qt hw
      have hw' : TapeAt ls (some b :: bs.map some) w := by simpa using hw
      have hh : w.2.1 = some b := tapeAt_head_cons hw'
      have s1 : run p A 1 (base, (w, qt)) = (base, (bmR w, qt)) :=
        subprog_work_wRow 0 2 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by cases b <;> simp [hh]) hb0 (dt rfl) rfl
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ := ih (some b :: ls) (bmR w) qt (tapeAt_right_cons hw')
      refine ⟨1 + t₂, by simp; omega, w₂, ?_, ?_⟩
      · rchain [s1, hrun₂]
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using htw₂

private theorem initPadBlk_spec {p : Program} {base next : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (initPadBlk base next)) (hnext : next < p.length) (inp : Word) :
    ∃ t ≤ 2 * inp.length + 5, ∃ w',
      run p A t (base, ((BinaryMachine.initial inp).2, blank)) = (next, (w', blank)) ∧
      TapeAt [none] (inp.map some ++ [none]) w' := by
  unfold initPadBlk at hsub
  rw [List.append_assoc] at hsub
  obtain ⟨hsub0, hsub12⟩ := subprogAt_split hsub
  dsimp only [List.length_singleton] at hsub12
  obtain ⟨hsub1, hsub3⟩ := subprogAt_split hsub12
  dsimp only [rewindBlk_length] at hsub3
  have hb1 : base + 1 < p.length := subprog_base_lt hsub1 (dt rfl)
  have hsub3' : SubprogAt p (base + 3) [jumpRow next 2] := by simpa [Nat.add_assoc] using hsub3
  have hb3 : base + 3 < p.length := subprog_base_lt hsub3' (dt rfl)
  obtain ⟨t₁, ht₁, w₁, hrun₁, htw₁⟩ :=
    initScan_spec A hsub0 hb1 inp [] (BinaryMachine.initial inp).2 blank (tapeAt_initial inp)
  obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ :=
    rewindBlk_spec A hsub1 hb3 inp [] [] w₁ blank rfl (by simpa using htw₁)
  have s3 : run p A 1 (base + 3, (w₂, blank)) = (next, (bmR w₂, blank)) :=
    subprog_work_jump 0 2 A hsub3' (Nat.add_zero _).symm (dt rfl) rfl
      hnext (dt rfl) rfl
  refine ⟨t₁ + (t₂ + 1), by omega, bmR w₂, ?_, ?_⟩
  · rchain [hrun₁, hrun₂, s3]
  · simpa using tapeAt_right_cons htw₂

private def splitAtUnaryBlk (base next rej : Nat) : Program :=
  [jumpRow (base + 1) 6,
   q0Row (rej, rej, 4) (next, next, 3) (rej, rej, 4) (base + 2, base + 2, 8),
   jumpRow base 2]

@[simp] private theorem splitAtUnaryBlk_length (base next rej : Nat) :
    (splitAtUnaryBlk base next rej).length = 3 := rfl

private theorem splitAtUnaryBlk_loop {p : Program} {base next rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (splitAtUnaryBlk base next rej))
    (hnext : next < p.length) (hrej : rej < p.length) :
    ∀ (x : Word) (accX : Word) (w_in : Word) (ls : List Symbol) (w qt : Tape),
      TapeAt (accX.reverse.map some ++ (none :: ls)) ((x ++ w_in).map some ++ [none]) w →
      UnaryTape x.length qt →
      match w_in with
      | false :: w₁ =>
          ∃ t ≤ 3 * x.length + 2, ∃ w' qt',
            run p A t (base, (w, qt)) = (next, (w', qt')) ∧
            TapeAt (revChain [accX ++ x] ls) (none :: (w₁.map some ++ [none])) w' ∧
            BlankTape qt'
      | _ =>
          ∃ t ≤ 3 * x.length + 2, ∃ w' qt',
            run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  intro x
  induction x with
  | nil =>
      intro accX w_in ls w qt hw hqt
      obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
      simp only [List.length_nil, List.replicate_zero, List.nil_append] at hq1
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      let qtL := bmL qt
      have hqL_head : qtL.2.1 = none := by simp [qtL, BinaryMachine.left, hq1, blankList_headD hql]
      have hqL_blank : BlankTape qtL :=
        ⟨by simp [qtL, BinaryMachine.left, hq1, blankList_tail hql], hqL_head,
         by simp [qtL, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
        subprog_query_jump 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hb1 (dt rfl) rfl
      cases w_in with
      | nil =>
          have hh : w.2.1 = none := tapeAt_head_cons (by simpa using hw)
          have s2 : run p A 1 (base + 1, (w, qtL)) = (rej, (bmW (some false) w, qtL)) :=
            subprog_work_q0Row 1 4 A hsub rfl (dt rfl) rfl
              (by simp [hqL_head, hh]) hrej (dt rfl) rfl
          exact ⟨2, by omega, bmW (some false) w, qtL,
            run2 s1 s2⟩
      | cons bw w₁ =>
          have hw' : TapeAt (accX.reverse.map some ++ (none :: ls)) (some bw :: (w₁.map some ++ [none])) w := by simpa using hw
          have hh : w.2.1 = some bw := tapeAt_head_cons hw'
          cases bw with
          | false =>
              have s2 : run p A 1 (base + 1, (w, qtL)) = (next, (bmW none w, qtL)) :=
                subprog_work_q0Row 1 3 A hsub rfl (dt rfl) rfl
                  (by rw [hqL_head, hh]) hnext (dt rfl) rfl
              exact ⟨2, by omega, bmW none w, qtL,
                run2 s1 s2,
                by simpa [revChain] using tapeAt_write_cons (s := none) hw', hqL_blank⟩
          | true =>
              have s2 : run p A 1 (base + 1, (w, qtL)) = (rej, (bmW (some false) w, qtL)) :=
                subprog_work_q0Row 1 4 A hsub rfl (dt rfl) rfl
                  (by rw [hqL_head, hh]) hrej (dt rfl) rfl
              exact ⟨2, by omega, bmW (some false) w, qtL,
                run2 s1 s2⟩
  | cons b bs ih =>
      intro accX w_in ls w qt hw hqt
      obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
      have hb0 := subprog_base_lt hsub (dt rfl)
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb2 := subprog_state_lt 2 hsub (dt rfl)
      have hw' : TapeAt (accX.reverse.map some ++ (none :: ls)) (some b :: ((bs ++ w_in).map some ++ [none])) w := by simpa using hw
      let qtL := bmL qt
      have hqL_head : qtL.2.1 = some true := by simp [qtL, BinaryMachine.left, hq1, List.replicate_succ]
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
        subprog_query_jump 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hb1 (dt rfl) rfl
      let qt' := bmW none qtL
      have s2 : run p A 1 (base + 1, (w, qtL)) = (base + 2, (w, qt')) :=
        subprog_query_q0Row 1 8 A hsub rfl (dt rfl) rfl
          (by simp [hqL_head]) hb2 (dt rfl) rfl
      let w1 := bmR w
      have s3 : run p A 1 (base + 2, (w, qt')) = (base, (w1, qt')) :=
        subprog_work_jump 2 2 A hsub rfl (dt rfl) rfl
          hb0 (dt rfl) rfl
      have h3 : run p A 3 (base, (w, qt)) = (base, (w1, qt')) := run3 s1 s2 s3
      have hqt' : UnaryTape bs.length qt' :=
        ⟨ql, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq1, List.replicate_succ],
         hql, rfl, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
      have hw1 : TapeAt ((accX ++ [b]).reverse.map some ++ (none :: ls))
          ((bs ++ w_in).map some ++ [none]) w1 := by
        simpa [List.reverse_append, List.append_assoc] using tapeAt_right_cons hw'
      have hrec := ih (accX ++ [b]) w_in ls w1 qt' hw1 hqt'
      cases w_in with
      | nil =>
          obtain ⟨t₂, ht₂, wf, qtf, hrun₂⟩ := hrec
          exact ⟨3 + t₂, by simp; omega, wf, qtf, by rchain [h3, hrun₂]⟩
      | cons bw w₁ =>
          cases bw with
          | false =>
              obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ := hrec
              refine ⟨3 + t₂, by simp; omega, wf, qtf, ?_, ?_, hqtf⟩
              · rchain [h3, hrun₂]
              · simpa [List.append_assoc] using hwf
          | true =>
              obtain ⟨t₂, ht₂, wf, qtf, hrun₂⟩ := hrec
              exact ⟨3 + t₂, by simp; omega, wf, qtf, by rchain [h3, hrun₂]⟩

private theorem splitAtUnaryBlk_spec {p : Program} {base next rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (splitAtUnaryBlk base next rej))
    (hnext : next < p.length) (hrej : rej < p.length)
    (x w_in : Word) (ls : List Symbol) (w qt : Tape)
    (hw : TapeAt (none :: ls) ((x ++ w_in).map some ++ [none]) w)
    (hqt : UnaryTape x.length qt) :
    match w_in with
    | false :: w₁ =>
        ∃ t ≤ 3 * x.length + 2, ∃ w' qt',
          run p A t (base, (w, qt)) = (next, (w', qt')) ∧
          TapeAt (revChain [x] ls) (none :: (w₁.map some ++ [none])) w' ∧
          BlankTape qt'
    | _ =>
        ∃ t ≤ 3 * x.length + 2, ∃ w' qt',
          run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  have h := splitAtUnaryBlk_loop A hsub hnext hrej x [] w_in ls w qt (by simpa using hw) hqt
  cases w_in with
  | nil => exact h
  | cons bw _ => cases bw <;> simpa using h

private def splitZBlk (base next rej : Nat) : Program :=
  [wRow (rej, rej, 4) (base + 1, base + 1, 6) (base + 1, base + 1, 6),
   q0Row (rej, rej, 4) (base + 3, base + 3, 3) (rej, rej, 4) (base + 2, base + 2, 8),
   jumpRow base 2,
   jumpRow (base + 4) 2,
   wRow (rej, rej, 4) (next, next, 3) (rej, rej, 4)]

@[simp] private theorem splitZBlk_length (base next rej : Nat) :
    (splitZBlk base next rej).length = 5 := rfl

private def extractZ (vc : Nat) (w₁ : Word) : Option (Word × Word) :=
  if vc ≤ w₁.length then
    match w₁.drop vc with
    | false :: false :: gvals => some (w₁.take vc, gvals)
    | _ => none
  else none

private theorem splitZBlk_spec {p : Program} {base next rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (splitZBlk base next rej))
    (hnext : next < p.length) (hrej : rej < p.length) :
    ∀ (vc : Nat) (w₁ : Word) (accZ : Word) (done : List Word) (ls : List Symbol) (w qt : Tape),
      TapeAt (accZ.reverse.map some ++ (none :: revChain done ls)) (w₁.map some ++ [none]) w →
      UnaryTape vc qt →
      match extractZ vc w₁ with
      | some (z, gvals) =>
          ∃ t ≤ 3 * vc + 4, ∃ w' qt',
            run p A t (base, (w, qt)) = (next, (w', qt')) ∧
            TapeAt (revChain ([] :: (accZ ++ z) :: done) ls)
              (none :: (gvals.map some ++ [none])) w' ∧
            BlankTape qt'
      | none =>
          ∃ t ≤ 3 * vc + 4, ∃ w' qt',
            run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  intro vc
  induction vc with
  | zero =>
      intro w₁ accZ done ls w qt hw hqt
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb3 := subprog_state_lt 3 hsub (dt rfl)
      have hb4 := subprog_state_lt 4 hsub (dt rfl)
      cases w₁ with
      | nil =>
          simp only [extractZ, Nat.zero_le, ↓reduceIte, List.drop_zero]
          have hh : w.2.1 = none := tapeAt_head_cons (by simpa using hw)
          have s1 : run p A 1 (base, (w, qt)) = (rej, (bmW (some false) w, qt)) :=
            subprog_work_wRow 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by simp [hh]) hrej (dt rfl) rfl
          exact ⟨1, by omega, bmW (some false) w, qt, s1⟩
      | cons b₁ ws =>
          obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
          simp only [List.replicate_zero, List.nil_append] at hq1
          let qtL := bmL qt
          have hqL_head : qtL.2.1 = none := by simp [qtL, BinaryMachine.left, hq1, blankList_headD hql]
          have hqL_blank : BlankTape qtL :=
            ⟨by simp [qtL, BinaryMachine.left, hq1, blankList_tail hql], hqL_head,
             by simp [qtL, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
          have hw' : TapeAt (accZ.reverse.map some ++ (none :: revChain done ls))
              (some b₁ :: (ws.map some ++ [none])) w := by simpa using hw
          have hh : w.2.1 = some b₁ := tapeAt_head_cons hw'
          have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
            subprog_query_wRow 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by cases b₁ <;> simp [hh]) hb1 (dt rfl) rfl
          cases b₁ with
          | true =>
              simp only [extractZ, Nat.zero_le, ↓reduceIte, List.drop_zero]
              have s2 : run p A 1 (base + 1, (w, qtL)) = (rej, (bmW (some false) w, qtL)) :=
                subprog_work_q0Row 1 4 A hsub rfl (dt rfl) rfl
                  (by simp [hqL_head, hh]) hrej (dt rfl) rfl
              exact ⟨2, by omega, bmW (some false) w, qtL,
                run2 s1 s2⟩
          | false =>
              let w1 := bmW none w
              have s2 : run p A 1 (base + 1, (w, qtL)) = (base + 3, (w1, qtL)) :=
                subprog_work_q0Row 1 3 A hsub rfl (dt rfl) rfl
                  (by simp [hqL_head, hh]) hb3 (dt rfl) rfl
              let w2 := bmR w1
              have s3 : run p A 1 (base + 3, (w1, qtL)) = (base + 4, (w2, qtL)) :=
                subprog_work_jump 3 2 A hsub rfl (dt rfl) rfl
                  hb4 (dt rfl) rfl
              have hw2 : TapeAt (none :: (accZ.reverse.map some ++ (none :: revChain done ls)))
                  (ws.map some ++ [none]) w2 :=
                tapeAt_right_cons (tapeAt_write_cons (s := none) hw')
              cases ws with
              | nil =>
                  simp only [extractZ, Nat.zero_le, ↓reduceIte, List.drop_zero]
                  have hh2 : w2.2.1 = none := tapeAt_head_cons (by simpa using hw2)
                  have s4 : run p A 1 (base + 4, (w2, qtL)) = (rej, (bmW (some false) w2, qtL)) :=
                    subprog_work_wRow 4 4 A hsub rfl (dt rfl) rfl
                      (by simp [hh2]) hrej (dt rfl) rfl
                  exact ⟨4, by omega, bmW (some false) w2, qtL, run4 s1 s2 s3 s4⟩
              | cons b₂ gvals =>
                  have hw2' : TapeAt (none :: (accZ.reverse.map some ++ (none :: revChain done ls)))
                      (some b₂ :: (gvals.map some ++ [none])) w2 := by simpa using hw2
                  have hh2 : w2.2.1 = some b₂ := tapeAt_head_cons hw2'
                  cases b₂ with
                  | true =>
                      simp only [extractZ, Nat.zero_le, ↓reduceIte, List.drop_zero]
                      have s4 : run p A 1 (base + 4, (w2, qtL)) =
                          (rej, (bmW (some false) w2, qtL)) :=
                        subprog_work_wRow 4 4 A hsub rfl (dt rfl) rfl
                          (by simp [hh2]) hrej (dt rfl) rfl
                      exact ⟨4, by omega, bmW (some false) w2, qtL, run4 s1 s2 s3 s4⟩
                  | false =>
                      simp only [extractZ, Nat.zero_le, ↓reduceIte, List.drop_zero, List.take_zero]
                      let w3 := bmW none w2
                      have s4 : run p A 1 (base + 4, (w2, qtL)) = (next, (w3, qtL)) :=
                        subprog_work_wRow 4 3 A hsub rfl (dt rfl) rfl
                          (by simp [hh2]) hnext (dt rfl) rfl
                      refine ⟨4, by omega, w3, qtL, ?_, ?_, hqL_blank⟩
                      · exact run4 s1 s2 s3 s4
                      · simpa [revChain] using tapeAt_write_cons (s := none) hw2'
  | succ vc ih =>
      intro w₁ accZ done ls w qt hw hqt
      have hb0 := subprog_base_lt hsub (dt rfl)
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb2 := subprog_state_lt 2 hsub (dt rfl)
      cases w₁ with
      | nil =>
          simp only [extractZ, List.length_nil]
          have hfalse : ¬vc + 1 ≤ 0 := Nat.not_succ_le_zero vc
          simp only [hfalse, ↓reduceIte]
          have hh : w.2.1 = none := tapeAt_head_cons (by simpa using hw)
          have s1 : run p A 1 (base, (w, qt)) = (rej, (bmW (some false) w, qt)) :=
            subprog_work_wRow 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by simp [hh]) hrej (dt rfl) rfl
          exact ⟨1, by omega, bmW (some false) w, qt, s1⟩
      | cons b ws =>
          obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
          let qtL := bmL qt
          have hqL_head : qtL.2.1 = some true := by simp [qtL, BinaryMachine.left, hq1, List.replicate_succ]
          have hw' : TapeAt (accZ.reverse.map some ++ (none :: revChain done ls))
              (some b :: (ws.map some ++ [none])) w := by simpa using hw
          have hh : w.2.1 = some b := tapeAt_head_cons hw'
          have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
            subprog_query_wRow 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by cases b <;> simp [hh]) hb1 (dt rfl) rfl
          let qt' := bmW none qtL
          have s2 : run p A 1 (base + 1, (w, qtL)) = (base + 2, (w, qt')) :=
            subprog_query_q0Row 1 8 A hsub rfl (dt rfl) rfl
              (by simp [hqL_head]) hb2 (dt rfl) rfl
          let w1 := bmR w
          have s3 : run p A 1 (base + 2, (w, qt')) = (base, (w1, qt')) :=
            subprog_work_jump 2 2 A hsub rfl (dt rfl) rfl
              hb0 (dt rfl) rfl
          have h3 : run p A 3 (base, (w, qt)) = (base, (w1, qt')) := run3 s1 s2 s3
          have hqt' : UnaryTape vc qt' :=
            ⟨ql, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq1, List.replicate_succ],
             hql, rfl, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
          have hw1 : TapeAt ((accZ ++ [b]).reverse.map some ++ (none :: revChain done ls))
              (ws.map some ++ [none]) w1 := by
            simpa [List.reverse_append, List.append_assoc] using tapeAt_right_cons hw'
          have hrec := ih ws (accZ ++ [b]) done ls w1 qt' hw1 hqt'
          have hex : extractZ (vc + 1) (b :: ws) = (extractZ vc ws).map (fun p => (b :: p.1, p.2)) := by
            unfold extractZ
            by_cases hle : vc ≤ ws.length
            · have hle' : vc + 1 ≤ (b :: ws).length := by simp [hle]
              simp only [hle, hle', ↓reduceIte, List.drop_succ_cons, List.take_succ_cons]
              cases ws.drop vc with
              | nil => rfl
              | cons c₁ cs => cases c₁ <;> (cases cs with | nil => rfl | cons c₂ _ => cases c₂ <;> rfl)
            · have hle' : ¬vc + 1 ≤ (b :: ws).length := by simp [hle]
              simp only [hle, hle', ↓reduceIte, Option.map_none]
          rw [hex]
          cases he : extractZ vc ws with
          | none =>
              rw [he] at hrec; dsimp only [Option.map_none]
              obtain ⟨t₂, ht₂, wf, qtf, hrun₂⟩ := hrec
              exact ⟨3 + t₂, by omega, wf, qtf, by rchain [h3, hrun₂]⟩
          | some zg =>
              rcases zg with ⟨z, gvals⟩
              rw [he] at hrec; dsimp only [Option.map_some]
              obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ := hrec
              refine ⟨3 + t₂, by omega, wf, qtf, ?_, ?_, hqtf⟩
              · rchain [h3, hrun₂]
              · simpa [List.append_assoc] using hwf

private def readBitBlk (base nextF nextT rej : Nat) : Program :=
  [wRow (rej, rej, 4) (base + 1, base + 1, 3) (base + 2, base + 2, 3),
   jumpRow nextF 2,
   jumpRow nextT 2]

@[simp] private theorem readBitBlk_length (base nextF nextT rej : Nat) :
    (readBitBlk base nextF nextT rej).length = 3 := rfl

private theorem readBitBlk_spec {p : Program} {base nextF nextT rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (readBitBlk base nextF nextT rej))
    (hnextF : nextF < p.length) (hnextT : nextT < p.length) (hrej : rej < p.length)
    (rem : Word) (ls rest : List Symbol) (w qt : Tape)
    (hw : TapeAt (none :: ls) (rem.map some ++ (none :: rest)) w) :
    match rem with
    | [] => ∃ w', run p A 1 (base, (w, qt)) = (rej, (w', qt))
    | false :: rem' =>
        ∃ w', run p A 2 (base, (w, qt)) = (nextF, (w', qt)) ∧
          TapeAt (none :: (none :: ls)) (rem'.map some ++ (none :: rest)) w'
    | true :: rem' =>
        ∃ w', run p A 2 (base, (w, qt)) = (nextT, (w', qt)) ∧
          TapeAt (none :: (none :: ls)) (rem'.map some ++ (none :: rest)) w' := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  have hb2 := subprog_state_lt 2 hsub (dt rfl)
  cases rem with
  | nil =>
      have hh : w.2.1 = none := tapeAt_head_cons hw
      exact ⟨bmW (some false) w,
        subprog_work_wRow 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by simp [hh]) hrej (dt rfl) rfl⟩
  | cons b rem' =>
      have hw' : TapeAt (none :: ls) (some b :: (rem'.map some ++ (none :: rest))) w := by simpa using hw
      have hh : w.2.1 = some b := tapeAt_head_cons hw'
      cases b with
      | false =>
          let w1 := bmW none w
          have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w1, qt)) :=
            subprog_work_wRow 0 3 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by rw [hh]) hb1 (dt rfl) rfl
          have s2 : run p A 1 (base + 1, (w1, qt)) = (nextF, (bmR w1, qt)) :=
            subprog_work_jump 1 2 A hsub rfl (dt rfl) rfl
              hnextF (dt rfl) rfl
          exact ⟨bmR w1,
            run2 s1 s2,
            tapeAt_right_cons (tapeAt_write_cons (s := none) hw')⟩
      | true =>
          let w1 := bmW none w
          have s1 : run p A 1 (base, (w, qt)) = (base + 2, (w1, qt)) :=
            subprog_work_wRow 0 3 A hsub (Nat.add_zero base).symm (dt rfl) rfl
              (by rw [hh]) hb2 (dt rfl) rfl
          have s2 : run p A 1 (base + 2, (w1, qt)) = (nextT, (bmR w1, qt)) :=
            subprog_work_jump 2 2 A hsub rfl (dt rfl) rfl
              hnextT (dt rfl) rfl
          exact ⟨bmR w1,
            run2 s1 s2,
            tapeAt_right_cons (tapeAt_write_cons (s := none) hw')⟩

private def scanToNoneBlk (base next : Nat) : Program :=
  [wRow (next, next, 3) (base, base, 2) (base, base, 2)]

@[simp] private theorem scanToNoneBlk_length (base next : Nat) :
    (scanToNoneBlk base next).length = 1 := rfl

private def allocUnaryBlk (base next : Nat) : Program :=
  [jumpRow (base + 1) 6,
   q0Row (next, next, 3) (next, next, 3) (next, next, 3) (base + 2, base + 2, 8),
   jumpRow (base + 3) 5,
   jumpRow base 2]

@[simp] private theorem allocUnaryBlk_length (base next : Nat) :
    (allocUnaryBlk base next).length = 4 := rfl

private theorem allocUnaryBlk_spec {p : Program} {base next : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (allocUnaryBlk base next)) (hnext : next < p.length) :
    ∀ (m acc : Nat) (done : List Word) (ls : List Symbol) (w qt : Tape),
      TapeAt ((List.replicate acc true).reverse.map some ++ (none :: revChain done ls)) [none] w →
      UnaryTape m qt →
      ∃ t ≤ 4 * m + 2, ∃ w' qt',
        run p A t (base, (w, qt)) = (next, (w', qt')) ∧
        TapeAt (revChain (List.replicate (acc + m) true :: done) ls) [none] w' ∧
        BlankTape qt' := by
  intro m
  induction m with
  | zero =>
      intro acc done ls w qt hw hqt
      obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
      simp only [List.replicate_zero, List.nil_append] at hq1
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      let qtL := bmL qt
      have hqL_head : qtL.2.1 = none := by simp [qtL, BinaryMachine.left, hq1, blankList_headD hql]
      have hqL_blank : BlankTape qtL :=
        ⟨by simp [qtL, BinaryMachine.left, hq1, blankList_tail hql], hqL_head,
         by simp [qtL, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
      have hh : w.2.1 = none := tapeAt_head_cons hw
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
        subprog_query_jump 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hb1 (dt rfl) rfl
      have s2 : run p A 1 (base + 1, (w, qtL)) = (next, (bmW none w, qtL)) :=
        subprog_work_q0Row 1 3 A hsub rfl (dt rfl) rfl
          (by simp [hqL_head, hh]) hnext (dt rfl) rfl
      refine ⟨2, by omega, bmW none w, qtL, ?_, ?_, hqL_blank⟩
      · exact run2 s1 s2
      · simpa [revChain] using tapeAt_write_cons (s := none) hw
  | succ m ih =>
      intro acc done ls w qt hw hqt
      obtain ⟨ql, hq1, hql, hq2, hq3⟩ := hqt
      have hb0 := subprog_base_lt hsub (dt rfl)
      have hb1 := subprog_state_lt 1 hsub (dt rfl)
      have hb2 := subprog_state_lt 2 hsub (dt rfl)
      have hb3 := subprog_state_lt 3 hsub (dt rfl)
      let qtL := bmL qt
      have hqL_head : qtL.2.1 = some true := by simp [qtL, BinaryMachine.left, hq1, List.replicate_succ]
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w, qtL)) :=
        subprog_query_jump 0 6 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          hb1 (dt rfl) rfl
      let qt' := bmW none qtL
      have s2 : run p A 1 (base + 1, (w, qtL)) = (base + 2, (w, qt')) :=
        subprog_query_q0Row 1 8 A hsub rfl (dt rfl) rfl
          (by simp [hqL_head]) hb2 (dt rfl) rfl
      let w1 := bmW (some true) w
      have s3 : run p A 1 (base + 2, (w, qt')) = (base + 3, (w1, qt')) :=
        subprog_work_jump 2 5 A hsub rfl (dt rfl) rfl
          hb3 (dt rfl) rfl
      let w2 := bmR w1
      have s4 : run p A 1 (base + 3, (w1, qt')) = (base, (w2, qt')) :=
        subprog_work_jump 3 2 A hsub rfl (dt rfl) rfl
          hb0 (dt rfl) rfl
      have hqt' : UnaryTape m qt' :=
        ⟨ql, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq1, List.replicate_succ],
         hql, rfl, by simp [qt', qtL, BinaryMachine.write, BinaryMachine.left, hq2, blankList_cons, hq3]⟩
      have hw2 : TapeAt ((List.replicate (acc + 1) true).reverse.map some ++ (none :: revChain done ls)) [none] w2 := by
        have hnil : TapeAt (some true :: ((List.replicate acc true).reverse.map some ++ (none :: revChain done ls))) [] w2 :=
          tapeAt_right_cons (tapeAt_write_cons (s := some true) hw)
        have h1 := tapeAt_nil_iff_singleton_none.mp hnil
        have heq : (List.replicate (acc + 1) true).reverse.map some ++ (none :: revChain done ls) =
            some true :: ((List.replicate acc true).reverse.map some ++ (none :: revChain done ls)) := by
          rw [List.reverse_replicate, List.reverse_replicate]
          simp [List.replicate_succ]
        rwa [heq]
      obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ := ih (acc + 1) done ls w2 qt' hw2 hqt'
      refine ⟨4 + t₂, by omega, wf, qtf, ?_, ?_, hqtf⟩
      · rw [show 4 + t₂ = 1 + (1 + (1 + (1 + t₂))) by omega,
          run_add_steps, s1, run_add_steps, s2, run_add_steps, s3, run_add_steps, s4, hrun₂]
      · simpa [Nat.add_assoc, Nat.add_comm 1 m] using hwf

private def popRBlk (base nextZero nextSucc : Nat) : Program :=
  [wRow (nextZero, nextZero, 1) (base + 1, base + 1, 2) (base + 1, base + 1, 2),
   wRow (base + 2, base + 2, 1) (base + 1, base + 1, 2) (base + 1, base + 1, 2),
   jumpRow nextSucc 3]

@[simp] private theorem popRBlk_length (base nextZero nextSucc : Nat) :
    (popRBlk base nextZero nextSucc).length = 3 := rfl

private theorem popRScan_spec {p : Program} {base nextSucc : Nat} {nextZero : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (popRBlk base nextZero nextSucc))
    (hnextS : nextSucc < p.length) :
    ∀ (r' acc : Nat) (ls' : List Symbol) (w qt : Tape),
      TapeAt (some true :: (List.replicate acc true).map some ++ ls')
        ((List.replicate r' true).map some ++ [none]) w →
      ∃ t ≤ r' + 2, ∃ w',
        run p A t (base + 1, (w, qt)) = (nextSucc, (w', qt)) ∧
        TapeAt ((List.replicate (acc + r') true).map some ++ ls') [none] w' := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  have hb2 := subprog_state_lt 2 hsub (dt rfl)
  intro r'
  induction r' with
  | zero =>
      intro acc ls' w qt hw
      have hh : w.2.1 = none := tapeAt_head_cons (by simpa using hw)
      let w1 := bmL w
      have s1 : run p A 1 (base + 1, (w, qt)) = (base + 2, (w1, qt)) :=
        subprog_work_wRow 1 1 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hb2 (dt rfl) rfl
      have hw1 : TapeAt ((List.replicate acc true).map some ++ ls') [some true, none] w1 :=
        tapeAt_left_cons (by simpa using hw)
      let w2 := bmW none w1
      have s2 : run p A 1 (base + 2, (w1, qt)) = (nextSucc, (w2, qt)) :=
        subprog_work_jump 2 3 A hsub rfl (dt rfl) rfl
          hnextS (dt rfl) rfl
      refine ⟨2, by omega, w2, ?_, ?_⟩
      · exact run2 s1 s2
      · exact tapeAt_double_none (tapeAt_write_cons (s := none) hw1)
  | succ k ih =>
      intro acc ls' w qt hw
      have hw' : TapeAt (some true :: (List.replicate acc true).map some ++ ls')
          (some true :: ((List.replicate k true).map some ++ [none])) w := by
        simpa [List.replicate_succ] using hw
      have hh : w.2.1 = some true := tapeAt_head_cons hw'
      let w1 := bmR w
      have s1 : run p A 1 (base + 1, (w, qt)) = (base + 1, (w1, qt)) :=
        subprog_work_wRow 1 2 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hb1 (dt rfl) rfl
      have hw1 : TapeAt (some true :: (List.replicate (acc + 1) true).map some ++ ls')
          ((List.replicate k true).map some ++ [none]) w1 := by
        simpa [List.replicate_succ] using tapeAt_right_cons hw'
      obtain ⟨t₂, ht₂, wf, hrun₂, hwf⟩ := ih (acc + 1) ls' w1 qt hw1
      refine ⟨1 + t₂, by omega, wf, ?_, ?_⟩
      · rchain [s1, hrun₂]
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hwf

private theorem popRBlk_spec {p : Program} {base nextZero nextSucc : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (popRBlk base nextZero nextSucc))
    (hnextZ : nextZero < p.length) (hnextS : nextSucc < p.length)
    (r : Nat) (done : List Word) (ls : List Symbol) (w qt : Tape)
    (hw : TapeAt (none :: revChain done ls) ((List.replicate r true).map some ++ [none]) w) :
    match r with
    | 0 =>
        ∃ w', run p A 1 (base, (w, qt)) = (nextZero, (w', qt)) ∧
          TapeAt (revChain done ls) [none] w'
    | r' + 1 =>
        ∃ t ≤ r' + 3, ∃ w',
          run p A t (base, (w, qt)) = (nextSucc, (w', qt)) ∧
          TapeAt (revChain (List.replicate r' true :: done) ls) [none] w' := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  cases r with
  | zero =>
      have hw0 : TapeAt (none :: revChain done ls) [none] w := by simpa using hw
      have hh : w.2.1 = none := tapeAt_head_cons hw0
      have s1 : run p A 1 (base, (w, qt)) = (nextZero, (bmL w, qt)) :=
        subprog_work_wRow 0 1 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by simp [hh]) hnextZ (dt rfl) rfl
      exact ⟨bmL w, s1,
        tapeAt_left_cons (tapeAt_nil_iff_singleton_none.mpr hw0)⟩
  | succ r' =>
      have hw' : TapeAt (none :: revChain done ls)
          (some true :: ((List.replicate r' true).map some ++ [none])) w := by
        simpa [List.replicate_succ] using hw
      have hh : w.2.1 = some true := tapeAt_head_cons hw'
      let w1 := bmR w
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w1, qt)) :=
        subprog_work_wRow 0 2 A hsub (Nat.add_zero base).symm (dt rfl) rfl
          (by simp [hh]) hb1 (dt rfl) rfl
      obtain ⟨t₂, ht₂, wf, hrun₂, hwf⟩ :=
        popRScan_spec A hsub hnextS r' 0 (none :: revChain done ls) w1 qt
          (by simpa using tapeAt_right_cons hw')
      refine ⟨1 + t₂, by omega, wf, ?_, ?_⟩
      · rchain [s1, hrun₂]
      · simpa [revChain] using hwf

private def appendQBitBlk (base : Nat) (bit : Bool) (next : Nat) : Program :=
  [jumpRow (base + 1) (if bit then 5 else 4),
   jumpRow (base + 2) 2,
   wRow (next, next, 2) (base + 3, base + 3, 3) (base + 3, base + 3, 3),
   jumpRow (base + 4) 2,
   wRow (base + 5, base + 5, 5) (base + 4, base + 4, 2) (base + 4, base + 4, 2),
   jumpRow next 2]

@[simp] private theorem appendQBitBlk_length (base : Nat) (bit : Bool) (next : Nat) :
    (appendQBitBlk base bit next).length = 6 := rfl

private theorem appendScan_spec {p : Program} {base next : Nat} {bit : Bool} (A : Word → Bool)
    (hsub : SubprogAt p base (appendQBitBlk base bit next))
    (hnext : next < p.length) :
    ∀ (k acc : Nat) (ls' : List Symbol) (w qt : Tape),
      TapeAt ((List.replicate acc true).map some ++ ls')
        ((List.replicate k true).map some ++ [none]) w →
      ∃ t ≤ k + 2, ∃ w',
        run p A t (base + 4, (w, qt)) = (next, (w', qt)) ∧
        TapeAt ((List.replicate (acc + k + 1) true).map some ++ ls') [none] w' := by
  have hb4 := subprog_state_lt 4 hsub (dt rfl)
  have hb5 := subprog_state_lt 5 hsub (dt rfl)
  intro k
  induction k with
  | zero =>
      intro acc ls' w qt hw
      have hw0 : TapeAt ((List.replicate acc true).map some ++ ls') [none] w := by simpa using hw
      have hh : w.2.1 = none := tapeAt_head_cons hw0
      let w1 := bmW (some true) w
      have s1 : run p A 1 (base + 4, (w, qt)) = (base + 5, (w1, qt)) :=
        subprog_work_wRow 4 5 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hb5 (dt rfl) rfl
      let w2 := bmR w1
      have s2 : run p A 1 (base + 5, (w1, qt)) = (next, (w2, qt)) :=
        subprog_work_jump 5 2 A hsub rfl (dt rfl) rfl
          hnext (dt rfl) rfl
      refine ⟨2, by omega, w2, ?_, ?_⟩
      · exact run2 s1 s2
      · have hnil : TapeAt (some true :: ((List.replicate acc true).map some ++ ls')) [] w2 :=
          tapeAt_right_cons (tapeAt_write_cons (s := some true) hw0)
        simpa [List.replicate_succ] using tapeAt_nil_iff_singleton_none.mp hnil
  | succ k ih =>
      intro acc ls' w qt hw
      have hw' : TapeAt ((List.replicate acc true).map some ++ ls')
          (some true :: ((List.replicate k true).map some ++ [none])) w := by
        simpa [List.replicate_succ] using hw
      have hh : w.2.1 = some true := tapeAt_head_cons hw'
      let w1 := bmR w
      have s1 : run p A 1 (base + 4, (w, qt)) = (base + 4, (w1, qt)) :=
        subprog_work_wRow 4 2 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hb4 (dt rfl) rfl
      obtain ⟨t₂, ht₂, wf, hrun₂, hwf⟩ := ih (acc + 1) ls' w1 qt
        (by simpa [List.replicate_succ] using tapeAt_right_cons hw')
      refine ⟨1 + t₂, by omega, wf, ?_, ?_⟩
      · rchain [s1, hrun₂]
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hwf

private theorem appendQBitBlk_spec {p : Program} {base : Nat} {bit : Bool} {next : Nat}
    (A : Word → Bool)
    (hsub : SubprogAt p base (appendQBitBlk base bit next)) (hnext : next < p.length)
    (r' : Nat) (q_acc : Word) (done : List Word) (ls : List Symbol) (w qt : Tape)
    (hw : TapeAt (revChain (q_acc :: done) ls) (none :: ((List.replicate r' true).map some ++ [none])) w) :
    ∃ t ≤ r' + 6, ∃ w',
      run p A t (base, (w, qt)) = (next, (w', qt)) ∧
      TapeAt (revChain (List.replicate r' true :: (q_acc ++ [bit]) :: done) ls) [none] w' := by
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  have hb2 := subprog_state_lt 2 hsub (dt rfl)
  have hb3 := subprog_state_lt 3 hsub (dt rfl)
  have hb4 := subprog_state_lt 4 hsub (dt rfl)
  let w1 := bmW (some bit) w
  have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w1, qt)) := by
    cases bit
    · exact subprog_work_jump 0 4 A hsub (Nat.add_zero base).symm (dt rfl) rfl hb1 (dt rfl) rfl
    · exact subprog_work_jump 0 5 A hsub (Nat.add_zero base).symm (dt rfl) rfl hb1 (dt rfl) rfl
  let w2 := bmR w1
  have s2 : run p A 1 (base + 1, (w1, qt)) = (base + 2, (w2, qt)) :=
    subprog_work_jump 1 2 A hsub rfl (dt rfl) rfl hb2 (dt rfl) rfl
  have hw2 : TapeAt (revChain ((q_acc ++ [bit]) :: done) ls)
      ((List.replicate r' true).map some ++ [none]) w2 := by
    simpa [revChain, List.reverse_append, List.append_assoc] using
      tapeAt_right_cons (tapeAt_write_cons (s := some bit) hw)
  cases r' with
  | zero =>
      have hw2' : TapeAt (revChain ((q_acc ++ [bit]) :: done) ls) [none] w2 := by simpa using hw2
      have hh : w2.2.1 = none := tapeAt_head_cons hw2'
      let w3 := bmR w2
      have s3 : run p A 1 (base + 2, (w2, qt)) = (next, (w3, qt)) :=
        subprog_work_wRow 2 2 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hnext (dt rfl) rfl
      refine ⟨3, by omega, w3, ?_, ?_⟩
      · rw [show (3 : Nat) = 1 + (1 + 1) from rfl, run_add_steps, s1, run_add_steps, s2, s3]
      · have hnil : TapeAt (none :: revChain ((q_acc ++ [bit]) :: done) ls) [] w3 :=
          tapeAt_right_cons hw2'
        simpa [revChain] using tapeAt_nil_iff_singleton_none.mp hnil
  | succ k =>
      have hw2' : TapeAt (revChain ((q_acc ++ [bit]) :: done) ls)
          (some true :: ((List.replicate k true).map some ++ [none])) w2 := by
        simpa [List.replicate_succ] using hw2
      have hh : w2.2.1 = some true := tapeAt_head_cons hw2'
      let w3 := bmW none w2
      have s3 : run p A 1 (base + 2, (w2, qt)) = (base + 3, (w3, qt)) :=
        subprog_work_wRow 2 3 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hb3 (dt rfl) rfl
      let w4 := bmR w3
      have s4 : run p A 1 (base + 3, (w3, qt)) = (base + 4, (w4, qt)) :=
        subprog_work_jump 3 2 A hsub rfl (dt rfl) rfl hb4 (dt rfl) rfl
      have hw4 : TapeAt (none :: revChain ((q_acc ++ [bit]) :: done) ls)
          ((List.replicate k true).map some ++ [none]) w4 :=
        tapeAt_right_cons (tapeAt_write_cons (s := none) hw2')
      obtain ⟨t₅, ht₅, wf, hrun₅, hwf⟩ :=
        appendScan_spec A hsub hnext k 0 (none :: revChain ((q_acc ++ [bit]) :: done) ls) w4 qt (by simpa using hw4)
      refine ⟨4 + t₅, by omega, wf, ?_, ?_⟩
      · rw [show 4 + t₅ = 1 + (1 + (1 + (1 + t₅))) by omega,
          run_add_steps, s1, run_add_steps, s2, run_add_steps, s3, run_add_steps, s4, hrun₅]
      · have heq : revChain (List.replicate (k + 1) true :: (q_acc ++ [bit]) :: done) ls =
            (List.replicate (0 + k + 1) true).map some ++ (none :: revChain ((q_acc ++ [bit]) :: done) ls) := by
          simp [revChain]
        rwa [heq]

private def QueryWordTape (suf : Word) (qt : Tape) : Prop :=
  BlankList qt.1 ∧ ∃ qr, BlankList qr ∧ qt.2.1 :: qt.2.2 = suf.map some ++ (none :: qr)

private theorem queryWordTape_of_blank {qt : Tape} (h : BlankTape qt) : QueryWordTape [] qt :=
  ⟨h.1, qt.2.2, h.2.2, by simp [h.2.1]⟩

private theorem readQuery_append_none : ∀ (suf : Word) (qr : List Symbol),
    readQuery (suf.map some ++ (none :: qr)) = suf
  | [], _ => rfl
  | b :: bs, qr => by simp [readQuery, readQuery_append_none bs qr]

private theorem queryWordTape_queryWord {suf : Word} {qt : Tape} (h : QueryWordTape suf qt) :
    queryWord qt = suf := by
  obtain ⟨_, qr, _, hq⟩ := h
  unfold queryWord; rw [hq]; exact readQuery_append_none suf qr

private theorem queryWordTape_push (b : Bool) {suf : Word} {qt : Tape} (h : QueryWordTape suf qt) :
    QueryWordTape (b :: suf) (bmW (some b) (bmL qt)) := by
  obtain ⟨hql, qr, hqr, hq⟩ := h
  refine ⟨by simp [BinaryMachine.write, BinaryMachine.left, blankList_tail hql], qr, hqr, ?_⟩
  rcases qt with ⟨ql, hd, tl⟩
  dsimp only at hq
  simp [BinaryMachine.write, BinaryMachine.left, hq]

private def evalOracleQueryBlk (base nextF nextT : Nat) : Program :=
  [jumpRow (base + 1) 1,
   wRow (base + 6, base + 6, 3) (base + 2, base + 2, 3) (base + 4, base + 4, 3),
   jumpRow (base + 3) 6,
   jumpRow base 9,
   jumpRow (base + 5) 6,
   jumpRow base 10,
   askRow (base + 7) (base + 9),
   q0Row (nextF, nextF, 3) (nextF, nextF, 3) (nextF, nextF, 3) (base + 8, base + 8, 8),
   jumpRow (base + 7) 7,
   q0Row (nextT, nextT, 3) (nextT, nextT, 3) (nextT, nextT, 3) (base + 10, base + 10, 8),
   jumpRow (base + 9) 7]

@[simp] private theorem evalOracleQueryBlk_length (base nextF nextT : Nat) :
    (evalOracleQueryBlk base nextF nextT).length = 11 := rfl

private theorem loadQueryLoop_spec {p : Program} {base nextF nextT : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (evalOracleQueryBlk base nextF nextT)) :
    ∀ (revQ : Word) (suf : Word) (done : List Word) (ls : List Symbol) (w qt : Tape),
      TapeAt (revQ.map some ++ (none :: revChain done ls)) [none] w →
      QueryWordTape suf qt →
      ∃ t ≤ 4 * revQ.length + 2, ∃ w' qt',
        run p A t (base, (w, qt)) = (base + 6, (w', qt')) ∧
        TapeAt (revChain done ls) [none] w' ∧
        QueryWordTape (revQ.reverse ++ suf) qt' := by
  have hb0 := subprog_base_lt hsub (dt rfl)
  have hb1 := subprog_state_lt 1 hsub (dt rfl)
  have hb2 := subprog_state_lt 2 hsub (dt rfl)
  have hb3 := subprog_state_lt 3 hsub (dt rfl)
  have hb4 := subprog_state_lt 4 hsub (dt rfl)
  have hb5 := subprog_state_lt 5 hsub (dt rfl)
  have hb6 := subprog_state_lt 6 hsub (dt rfl)
  intro revQ
  induction revQ with
  | nil =>
      intro suf done ls w qt hw hqt
      let w1 := bmL w
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w1, qt)) :=
        subprog_work_jump 0 1 A hsub (Nat.add_zero base).symm (dt rfl) rfl hb1 (dt rfl) rfl
      have hw1 : TapeAt (revChain done ls) [none, none] w1 :=
        tapeAt_left_cons (by simpa using hw)
      have hh : w1.2.1 = none := tapeAt_head_cons hw1
      let w2 := bmW none w1
      have s2 : run p A 1 (base + 1, (w1, qt)) = (base + 6, (w2, qt)) :=
        subprog_work_wRow 1 3 A hsub rfl (dt rfl) rfl
          (by simp [hh]) hb6 (dt rfl) rfl
      refine ⟨2, by omega, w2, qt, ?_, ?_, by simpa using hqt⟩
      · exact run2 s1 s2
      · exact tapeAt_double_none (tapeAt_write_cons (s := none) hw1)
  | cons b bs ih =>
      intro suf done ls w qt hw hqt
      let w1 := bmL w
      have s1 : run p A 1 (base, (w, qt)) = (base + 1, (w1, qt)) :=
        subprog_work_jump 0 1 A hsub (Nat.add_zero base).symm (dt rfl) rfl hb1 (dt rfl) rfl
      have hw1 : TapeAt (bs.map some ++ (none :: revChain done ls)) [some b, none] w1 :=
        tapeAt_left_cons (by simpa using hw)
      have hh : w1.2.1 = some b := tapeAt_head_cons hw1
      let w2 := bmW none w1
      have hw2 : TapeAt (bs.map some ++ (none :: revChain done ls)) [none] w2 :=
        tapeAt_double_none (tapeAt_write_cons (s := none) hw1)
      cases b with
      | false =>
          have s2 : run p A 1 (base + 1, (w1, qt)) = (base + 2, (w2, qt)) :=
            subprog_work_wRow 1 3 A hsub rfl (dt rfl) rfl (by simp [hh]) hb2 (dt rfl) rfl
          let qt1 := bmL qt
          have s3 : run p A 1 (base + 2, (w2, qt)) = (base + 3, (w2, qt1)) :=
            subprog_query_jump 2 6 A hsub rfl (dt rfl) rfl hb3 (dt rfl) rfl
          let qt2 := bmW (some false) qt1
          have s4 : run p A 1 (base + 3, (w2, qt1)) = (base, (w2, qt2)) :=
            subprog_query_jump 3 9 A hsub rfl (dt rfl) rfl hb0 (dt rfl) rfl
          obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ :=
            ih (false :: suf) done ls w2 qt2 hw2 (queryWordTape_push false hqt)
          refine ⟨4 + t₂, by simp; omega, wf, qtf, ?_, hwf, by simpa [List.reverse_cons, List.append_assoc] using hqtf⟩
          rw [show 4 + t₂ = 1 + (1 + (1 + (1 + t₂))) by omega,
            run_add_steps, s1, run_add_steps, s2, run_add_steps, s3, run_add_steps, s4, hrun₂]
      | true =>
          have s2 : run p A 1 (base + 1, (w1, qt)) = (base + 4, (w2, qt)) :=
            subprog_work_wRow 1 3 A hsub rfl (dt rfl) rfl (by simp [hh]) hb4 (dt rfl) rfl
          let qt1 := bmL qt
          have s3 : run p A 1 (base + 4, (w2, qt)) = (base + 5, (w2, qt1)) :=
            subprog_query_jump 4 6 A hsub rfl (dt rfl) rfl hb5 (dt rfl) rfl
          let qt2 := bmW (some true) qt1
          have s4 : run p A 1 (base + 5, (w2, qt1)) = (base, (w2, qt2)) :=
            subprog_query_jump 5 10 A hsub rfl (dt rfl) rfl hb0 (dt rfl) rfl
          obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ :=
            ih (true :: suf) done ls w2 qt2 hw2 (queryWordTape_push true hqt)
          refine ⟨4 + t₂, by simp; omega, wf, qtf, ?_, hwf, by simpa [List.reverse_cons, List.append_assoc] using hqtf⟩
          rw [show 4 + t₂ = 1 + (1 + (1 + (1 + t₂))) by omega,
            run_add_steps, s1, run_add_steps, s2, run_add_steps, s3, run_add_steps, s4, hrun₂]

private theorem clearQueryLoop_spec {p blk : Program} {base next : Nat} (i : Nat) (A : Word → Bool)
    (hsub : SubprogAt p base blk) (hi1 : i + 1 < blk.length)
    (hrow0 : blk[i]? = some (q0Row (next, next, 3) (next, next, 3) (next, next, 3) (base + (i + 1), base + (i + 1), 8)))
    (hrow1 : blk[i + 1]? = some (jumpRow (base + i) 7))
    (hnext : next < p.length) :
    ∀ (suf : Word) (ls' : List Symbol) (w qt : Tape),
      TapeAt ls' [none] w →
      QueryWordTape suf qt →
      ∃ t ≤ 2 * suf.length + 1, ∃ w' qt',
        run p A t (base + i, (w, qt)) = (next, (w', qt')) ∧
        TapeAt ls' [none] w' ∧
        BlankTape qt' := by
  have hi0 : i < blk.length := by omega
  have hst0 := subprog_state_lt i hsub hi0
  have hst1 := subprog_state_lt (i + 1) hsub hi1
  intro suf
  induction suf with
  | nil =>
      intro ls' w qt hw hqt
      obtain ⟨hql, qr, hqr, hq⟩ := hqt
      have hqt_hd : qt.2.1 = none := by
        have := congrArg List.head? hq; simpa using this
      have hqt_tl : qt.2.2 = qr := by
        have := congrArg List.tail hq; simpa using this
      have hh : w.2.1 = none := tapeAt_head_cons hw
      let w1 := bmW none w
      have s1 : run p A 1 (base + i, (w, qt)) = (next, (w1, qt)) :=
        subprog_work_q0Row i 3 A hsub rfl hi0 hrow0
          (by simp [hqt_hd, hh]) hnext (dt rfl) rfl
      exact ⟨1, by omega, w1, qt, s1, tapeAt_write_cons (s := none) hw,
        ⟨hql, hqt_hd, hqt_tl ▸ hqr⟩⟩
  | cons b bs ih =>
      intro ls' w qt hw hqt
      obtain ⟨hql, qr, hqr, hq⟩ := hqt
      have hqt_hd : qt.2.1 = some b := by
        have := congrArg List.head? hq; simpa using this
      have hqt_tl : qt.2.2 = bs.map some ++ (none :: qr) := by
        have := congrArg List.tail hq; simpa using this
      let qt1 := bmW none qt
      have s1 : run p A 1 (base + i, (w, qt)) = (base + (i + 1), (w, qt1)) :=
        subprog_query_q0Row i 8 A hsub rfl hi0 hrow0
          (by simp [hqt_hd]) hst1 (dt rfl) rfl
      let qt2 := bmR qt1
      have s2 : run p A 1 (base + (i + 1), (w, qt1)) = (base + i, (w, qt2)) :=
        subprog_query_jump (i + 1) 7 A hsub rfl hi1 hrow1
          hst0 (dt rfl) rfl
      have hqt2 : QueryWordTape bs qt2 := by
        refine ⟨by simp [qt2, qt1, BinaryMachine.right, BinaryMachine.write, blankList_cons, hql], qr, hqr, ?_⟩
        rcases qt with ⟨ql, hd, tl⟩
        dsimp only at hqt_tl
        cases bs with
        | nil =>
            simp only [List.map_nil, List.nil_append] at hqt_tl
            subst hqt_tl
            simp [qt2, qt1, BinaryMachine.right, BinaryMachine.write]
        | cons b2 bs2 =>
            simp only [List.map_cons, List.cons_append] at hqt_tl
            subst hqt_tl
            simp [qt2, qt1, BinaryMachine.right, BinaryMachine.write]
      obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ := ih ls' w qt2 hw hqt2
      refine ⟨2 + t₂, by simp; omega, wf, qtf, ?_, hwf, hqtf⟩
      rw [show 2 + t₂ = 1 + (1 + t₂) by omega, run_add_steps, s1, run_add_steps, s2, hrun₂]

private theorem evalOracleQueryBlk_spec {p : Program} {base nextF nextT : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (evalOracleQueryBlk base nextF nextT))
    (hnextF : nextF < p.length) (hnextT : nextT < p.length)
    (q_acc : Word) (done : List Word) (ls : List Symbol) (w qt : Tape)
    (hw : TapeAt (revChain (q_acc :: done) ls) [none] w)
    (hqt : BlankTape qt) :
    ∃ t ≤ 6 * q_acc.length + 4, ∃ w' qt',
      run p A t (base, (w, qt)) = ((if A q_acc then nextT else nextF), (w', qt')) ∧
      TapeAt (revChain done ls) [none] w' ∧
      BlankTape qt' := by
  have hb7 := subprog_state_lt 7 hsub (dt rfl)
  have hb9 := subprog_state_lt 9 hsub (dt rfl)
  obtain ⟨t₁, ht₁, w₁, qt₁, hrun₁, htw₁, hqt₁⟩ :=
    loadQueryLoop_spec A hsub q_acc.reverse [] done ls w qt
      (by simpa [revChain] using hw) (queryWordTape_of_blank hqt)
  have hqt₁' : QueryWordTape q_acc qt₁ := by simpa [List.reverse_reverse] using hqt₁
  have s_ask : run p A 1 (base + 6, (w₁, qt₁)) = ((if A q_acc then base + 9 else base + 7), (w₁, qt₁)) := by
    simpa [queryWordTape_queryWord hqt₁'] using
      subprog_oracle_ask 6 A hsub rfl (dt rfl) rfl hb7 hb9 (w := w₁) (qt := qt₁)
  cases hA : A q_acc with
  | false =>
      simp only [hA, Bool.false_eq_true, ↓reduceIte] at s_ask ⊢
      obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ :=
        clearQueryLoop_spec 7 A hsub (dt rfl) rfl rfl hnextF q_acc (revChain done ls) w₁ qt₁ htw₁ hqt₁'
      refine ⟨t₁ + (1 + t₂), by simp at ht₁; omega, wf, qtf, ?_, hwf, hqtf⟩
      rchain [hrun₁, s_ask, hrun₂]
  | true =>
      simp only [hA, ↓reduceIte] at s_ask ⊢
      obtain ⟨t₂, ht₂, wf, qtf, hrun₂, hwf, hqtf⟩ :=
        clearQueryLoop_spec 9 A hsub (dt rfl) rfl rfl hnextT q_acc (revChain done ls) w₁ qt₁ htw₁ hqt₁'
      refine ⟨t₁ + (1 + t₂), by simp at ht₁; omega, wf, qtf, ?_, hwf, hqtf⟩
      rchain [hrun₁, s_ask, hrun₂]

private def satVerifierBlocks : List Program :=
  [initPadBlk 0 8, acceptBlk 4, rejectBlk 6,
   readUnaryBlk 8 13 6, splitAtUnaryBlk 13 16 6, rewindKBlk 1 16 19,
   readUnaryBlk 19 24 6, skipKBlk 1 24 25, splitZBlk 25 30 6, rewindKBlk 3 30 37,
   readUnaryBlk 37 42 6, skipKBlk 3 42 45, matchLenBlk 45 48 6,
   [jumpRow 49 1], rewindKBlk 4 49 58,
   readUnaryBlk 58 63 6, skipKBlk 3 63 66, indexBlk 66 6 71 6, rewindKBlk 4 71 80,
   skipKBlk 3 80 83, [wRow (84, 84, 1) (92, 92, 1) (92, 92, 1)],
   rewindKBlk 3 84 91, [wRow (4, 4, 3) (6, 6, 4) (6, 6, 4)],
   rewindKBlk 3 92 99,
   readBitBlk 99 102 105 6, readBitBlk 102 108 111 6, readBitBlk 105 114 6 6,
   readBitBlk 108 117 132 6, readBitBlk 111 147 160 6, readBitBlk 114 172 222 6,
   skipKBlk 2 117 119, scanToNoneBlk 119 120, swapGateBlk 120 false 125 6, rewindKBlk 3 125 80,
   skipKBlk 2 132 134, scanToNoneBlk 134 135, swapGateBlk 135 true 140 6, rewindKBlk 3 140 80,
   readUnaryBlk 147 152 6, skipKBlk 1 152 153, indexBlk 153 158 159 6,
   [jumpRow 119 2, jumpRow 134 2],
   readUnaryBlk 160 165 6, skipKBlk 2 165 167, indexBlk 167 135 120 6,
   readUnaryBlk 172 177 6, skipKBlk 2 177 179, indexBlk 179 184 203 6,
   rewindKBlk 3 184 191, readUnaryBlk 191 196 6, skipKBlk 2 196 198, indexBlk 198 120 120 6,
   rewindKBlk 3 203 210, readUnaryBlk 210 215 6, skipKBlk 2 215 217, indexBlk 217 120 135 6,
   readUnaryBlk 222 227 6, skipKBlk 4 227 231, [jumpRow 232 2],
   allocUnaryBlk 232 236, rewindKBlk 6 236 249,
   skipKBlk 5 249 254, popRBlk 254 315 257,
   rewindKBlk 6 257 270, readUnaryBlk 270 275 6, skipKBlk 2 275 277, indexBlk 277 282 292 6,
   [jumpRow 283 2], skipKBlk 2 283 285, [jumpRow 286 1], appendQBitBlk 286 false 302,
   [jumpRow 293 2], skipKBlk 2 293 295, [jumpRow 296 1], appendQBitBlk 296 true 302,
   rewindKBlk 6 302 249,
   evalOracleQueryBlk 315 326 328, rewindBlk 326 120, rewindBlk 328 135]

/-- Concrete 330-state 2-tape `OracleTapeMachine` program verifying `(pairWord x w)`
for `OracleCircuit.Sat A x` via local topological gate evaluation. -/
def satVerifierProg : Program := satVerifierBlocks.flatten

/-- Numerical `OracleTapeMachine` code for `satVerifierProg`. -/
def satVerifierCode : Nat := Encodable.encode satVerifierProg

private def blockLens : List Nat :=
  [4, 2, 2, 5, 3, 3, 5, 1, 5, 7, 5, 3, 3, 1, 9, 5, 3, 5, 9, 3, 1, 7, 1, 7,
   3, 3, 3, 3, 3, 3, 2, 1, 5, 7, 2, 1, 5, 7, 5, 1, 5, 2, 5, 2, 5, 5, 2, 5,
   7, 5, 2, 5, 7, 5, 2, 5, 5, 4, 1, 4, 13, 5, 3, 13, 5, 2, 5, 1, 2, 1, 6,
   1, 2, 1, 6, 13, 11, 2, 2]

private theorem satVerifierBlocks_map_len : satVerifierBlocks.map List.length = blockLens := by
  simp [satVerifierBlocks, blockLens]

/-- The flattened 2-tape oracle-circuit verifier `satVerifierProg` has exactly `330`
states. -/
@[simp] theorem satVerifierProg_length : satVerifierProg.length = 330 := by
  rw [satVerifierProg, List.length_flatten, satVerifierBlocks_map_len]; rfl

private theorem subprogAt_fast (idx base : Nat) (blk : Program)
    (hidx : idx < blockLens.length)
    (hbase : (blockLens.take idx).sum = base)
    (hblk : satVerifierBlocks[idx]'(by rw [← List.length_map List.length, satVerifierBlocks_map_len]; exact hidx) = blk) :
    SubprogAt satVerifierProg base blk := by
  have hi : idx < satVerifierBlocks.length := by rw [← List.length_map List.length, satVerifierBlocks_map_len]; exact hidx
  have hlen : (satVerifierBlocks.take idx).flatten.length = base := by
    rw [List.length_flatten, List.map_take, satVerifierBlocks_map_len]; exact hbase
  subst hlen; subst hblk
  have hsplit : satVerifierBlocks =
      satVerifierBlocks.take idx ++ [satVerifierBlocks[idx]] ++ satVerifierBlocks.drop (idx + 1) := by
    rw [List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_drop, List.take_append_drop]
  have hflat := congrArg List.flatten hsplit
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
  exact subprogAt_append_of_eq satVerifierProg
    (satVerifierBlocks.take idx).flatten satVerifierBlocks[idx]
    (satVerifierBlocks.drop (idx + 1)).flatten hflat

private theorem parseUnary_length_gt {rem : Word} {v : Nat} {rem' : Word}
    (h : parseUnary rem = some (v, rem')) : rem.length = v + 1 + rem'.length := by
  rw [parseUnary_sound rem v rem' h, List.length_append, unary_length]

private theorem readUnaryBlk_spec {p : Program} {base next rej : Nat} (A : Word → Bool)
    (hsub : SubprogAt p base (readUnaryBlk base next rej))
    (hnext : next < p.length) (hrej : rej < p.length)
    (rem : Word) (ls rest : List Symbol) (w qt : Tape)
    (hls : BlankList ls)
    (hw : TapeAt (none :: ls) (rem.map some ++ (none :: rest)) w)
    (hqt : BlankTape qt) :
    match parseUnary rem with
    | some (v, rem') =>
        ∃ t ≤ 4 * v + 2, ∃ ls' w' qt',
          run p A t (base, (w, qt)) = (next, (w', qt')) ∧
          BlankList ls' ∧
          TapeAt (none :: ls') (rem'.map some ++ (none :: rest)) w' ∧
          UnaryTape v qt'
    | none =>
        ∃ t ≤ 4 * rem.length + 1, ∃ w' qt',
          run p A t (base, (w, qt)) = (rej, (w', qt')) := by
  have h := readUnaryBlk_loop A hsub hnext hrej rem 0 (none :: ls) rest w qt
    (blankList_cons.mpr ⟨rfl, hls⟩) hw (unaryTape_zero_of_blank hqt)
  cases hp : parseUnary rem with
  | none => rw [hp] at h; exact h
  | some pv =>
      rcases pv with ⟨v, rem'⟩
      rw [hp] at h
      obtain ⟨t, ht, ls', w', qt', hrun, hls', hw', hqt'⟩ := h
      exact ⟨t, ht, ls', w', qt', hrun, hls', hw', by simpa using hqt'⟩

/-! ### Section 2.3: End-to-End Execution of `satVerifierProg` and `InNPA A (satBool A)` -/

local macro "sp" idx:num base:num blk:term : term =>
  `(subprogAt_fast $idx $base $blk (by decide) rfl rfl)

private theorem rej_halts (A : Word → Bool) {t : Nat} {s₀ : Config} {w qt : Tape}
    (hrun : run satVerifierProg A t s₀ = (6, (w, qt))) :
    ∃ tf ≤ t + 1, ∃ sf,
      run satVerifierProg A tf s₀ = sf ∧ machine satVerifierProg sf = .halt (some false) := by
  have hsub := sp 2 6 (rejectBlk 6)
  obtain ⟨sf, hs1, hhalt⟩ := rejectBlk_spec A hsub w qt
  exact ⟨t + 1, Nat.le_refl _, sf, by rchain [hrun, hs1], hhalt⟩

private theorem acc_halts (A : Word → Bool) {t : Nat} {s₀ : Config} {w qt : Tape}
    (hrun : run satVerifierProg A t s₀ = (4, (w, qt))) :
    ∃ tf ≤ t + 1, ∃ sf,
      run satVerifierProg A tf s₀ = sf ∧ machine satVerifierProg sf = .halt (some true) := by
  have hsub := sp 1 4 (acceptBlk 4)
  obtain ⟨sf, hs1, hhalt⟩ := acceptBlk_spec A hsub w qt
  exact ⟨t + 1, Nat.le_refl _, sf, by rchain [hrun, hs1], hhalt⟩

private theorem swapOnly_spec (A : Word → Bool) (eb : Bool)
    (rem_x z gd : Word) (b_k : Bool) (gt' : Word) (ls : List Symbol) (w qt : Tape)
    (hw : TapeAt (revChain [gd, z, rem_x] ls) (none :: ((b_k :: gt').map some ++ [none])) w) :
    if b_k = eb then
      ∃ t ≤ rem_x.length + z.length + gd.length + 16, ∃ w',
        run satVerifierProg A t ((if eb then 135 else 120), (w, qt)) = (80, (w', qt)) ∧
        TapeAt (none :: ls) (fwdChain [rem_x, z, gd ++ [b_k], gt'] []) w'
    else
      ∃ t ≤ 5, ∃ w',
        run satVerifierProg A t ((if eb then 135 else 120), (w, qt)) = (6, (w', qt)) := by
  have hswap : SubprogAt satVerifierProg (if eb then 135 else 120)
      (swapGateBlk (if eb then 135 else 120) eb (if eb then 140 else 125) 6) := by
    cases eb; · exact sp 32 120 (swapGateBlk 120 false 125 6)
    · exact sp 36 135 (swapGateBlk 135 true 140 6)
  have hrew : SubprogAt satVerifierProg (if eb then 140 else 125) (rewindKBlk 3 (if eb then 140 else 125) 80) := by
    cases eb; · exact sp 33 125 (rewindKBlk 3 125 80)
    · exact sp 37 140 (rewindKBlk 3 140 80)
  have hsw := swapGateBlk_spec A hswap (by cases eb <;> simp) (by simp)
    gd (b_k :: gt') (none :: revChain [z, rem_x] ls) [] w qt (by simpa [revChain] using hw)
  by_cases hbk : b_k = eb
  · subst hbk; simp only [↓reduceIte] at hsw ⊢
    obtain ⟨w₂, hrun₂, htw₂⟩ := hsw
    obtain ⟨t₃, ht₃, w₃, hrun₃, htw₃⟩ :=
      rewindKBlk_spec [gd ++ [b_k], z, rem_x] A hrew (by simp) ls
        (gt'.map some ++ [none]) w₂ qt (by simpa [revChain] using htw₂)
    refine ⟨5 + t₃, ?_, w₃, by rchain [hrun₂, hrun₃], by simpa [fwdChain] using htw₃⟩
    simp [sumLengths] at ht₃; omega
  · simp only [hbk, ↓reduceIte] at hsw ⊢; exact hsw

private theorem scanGdAndSwap_spec (A : Word → Bool) (eb : Bool)
    (rem_x z gd : Word) (b_k : Bool) (gt' : Word) (ls : List Symbol) (w qt : Tape)
    (hw : TapeAt (none :: revChain [z, rem_x] ls) (fwdChain [gd, b_k :: gt'] []) w) :
    if b_k = eb then
      ∃ t ≤ rem_x.length + z.length + 2 * gd.length + 17, ∃ w',
        run satVerifierProg A t ((if eb then 134 else 119), (w, qt)) = (80, (w', qt)) ∧
        TapeAt (none :: ls) (fwdChain [rem_x, z, gd ++ [b_k], gt'] []) w'
    else
      ∃ t ≤ gd.length + 6, ∃ w',
        run satVerifierProg A t ((if eb then 134 else 119), (w, qt)) = (6, (w', qt)) := by
  have hscan : SubprogAt satVerifierProg (if eb then 134 else 119)
      (scanToNoneBlk (if eb then 134 else 119) (if eb then 135 else 120)) := by
    cases eb; · exact sp 31 119 (scanToNoneBlk 119 120)
    · exact sp 35 134 (scanToNoneBlk 134 135)
  obtain ⟨t₁, ht₁, w₁, hrun₁, htw₁⟩ :=
    scanToNone_spec 0 A hscan (dt rfl) rfl (by cases eb <;> simp)
      gd (none :: revChain [z, rem_x] ls) ((b_k :: gt').map some ++ [none]) w qt
      (by simpa [fwdChain] using hw)
  have hrun₁' : run satVerifierProg A t₁ ((if eb then 134 else 119), (w, qt)) =
      ((if eb then 135 else 120), (w₁, qt)) := by simpa using hrun₁
  have hsw := swapOnly_spec A eb rem_x z gd b_k gt' ls w₁ qt (by simpa [revChain] using htw₁)
  by_cases hbk : b_k = eb
  · simp only [hbk, ↓reduceIte] at hsw ⊢
    obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ := hsw
    exact ⟨t₁ + t₂, by omega, w₂, by rchain [hrun₁', hrun₂], htw₂⟩
  · simp only [hbk, ↓reduceIte] at hsw ⊢
    obtain ⟨t₂, ht₂, w₂, hrun₂⟩ := hsw
    exact ⟨t₁ + t₂, by omega, w₂, by rchain [hrun₁', hrun₂]⟩

private def evalOracleFields (gd : Word) : Nat → Word → Word → Option (Word × Word)
  | 0, q_acc, rem => some (q_acc, rem)
  | r' + 1, q_acc, rem => do
      let (u, rem') ← parseUnary rem
      if h : u < gd.length then
        evalOracleFields gd r' (q_acc ++ [gd[u]]) rem'
      else none

private theorem evalOracleFields_eq (gd : Word) :
    ∀ (r : Nat) (q_acc rem : Word),
      evalOracleFields gd r q_acc rem =
        match parseFields r rem with
        | some (us, rem') =>
            if us.all (fun u => decide (u < gd.length)) then
              some (q_acc ++ us.map (OracleCircuit.lookup gd), rem')
            else none
        | none => none
  | 0, q_acc, rem => by simp [evalOracleFields, parseFields]
  | r' + 1, q_acc, rem => by
      unfold evalOracleFields parseFields
      cases hp : parseUnary rem with
      | none => rfl
      | some pv =>
          rcases pv with ⟨u, rem'⟩
          dsimp only [ bind, Option.bind]
          by_cases hu : u < gd.length
          · simp only [hu, ↓reduceDIte, evalOracleFields_eq gd r' (q_acc ++ [gd[u]]) rem']
            have hlk : OracleCircuit.lookup gd u = gd[u] := by
              simp [OracleCircuit.lookup, List.getElem?_eq_getElem hu]
            cases hpf : parseFields r' rem' with
            | none => rfl
            | some pfr =>
                rcases pfr with ⟨us, end'⟩
                simp [List.all_cons, decide_eq_true hu, hlk, List.append_assoc]
          · simp only [hu, ↓reduceDIte]
            cases hpf : parseFields r' rem' with
            | none => rfl
            | some pfr =>
                rcases pfr with ⟨us, end'⟩
                simp [List.all_cons, hu]

private theorem oracleFieldLoop_spec (A : Word → Bool) (z gd : Word) (b_k : Bool) (gt' : Word) :
    ∀ (r : Nat) (q_acc rem : Word) (ls : List Symbol) (w qt : Tape),
      BlankList ls →
      BlankTape qt →
      TapeAt (none :: ls) (fwdChain [rem, z, gd, b_k :: gt', q_acc, List.replicate r true] []) w →
      let M := rem.length + z.length + gd.length + gt'.length + 1 + q_acc.length + r
      match evalOracleFields gd r q_acc rem with
      | some (q_final, rem_final) =>
          if b_k = A q_final then
            ∃ t ≤ (r + 1) * (15 * M + 70), ∃ ls' w' qt',
              run satVerifierProg A t (249, (w, qt)) = (80, (w', qt')) ∧
              BlankList ls' ∧
              BlankTape qt' ∧
              TapeAt (none :: ls') (fwdChain [rem_final, z, gd ++ [b_k], gt'] []) w'
          else
            ∃ t ≤ (r + 1) * (15 * M + 70), ∃ w' qt',
              run satVerifierProg A t (249, (w, qt)) = (6, (w', qt'))
      | none =>
          ∃ t ≤ (r + 1) * (15 * M + 70), ∃ w' qt',
            run satVerifierProg A t (249, (w, qt)) = (6, (w', qt'))
  | 0, q_acc, rem, ls, w, qt, hls, hqt, hw => by
      dsimp only [evalOracleFields]
      set M := rem.length + z.length + gd.length + gt'.length + 1 + q_acc.length + 0
      have hsk5 := sp 61 249 (skipKBlk 5 249 254)
      have hpop := sp 62 254 (popRBlk 254 315 257)
      have hevq := sp 76 315 (evalOracleQueryBlk 315 326 328)
      have hrewF := sp 77 326 (rewindBlk 326 120)
      have hrewT := sp 78 328 (rewindBlk 328 135)
      obtain ⟨t₁, ht₁, w₁, hrun₁, htw₁⟩ :=
        skipKBlk_spec [rem, z, gd, b_k :: gt', q_acc] A hsk5 (by simp) (by simp)
          [] ls ((List.replicate 0 true).map some ++ [none]) w qt
          (by simpa [fwdChain, revChain] using hw)
      obtain ⟨w₂, hrun₂, htw₂⟩ :=
        popRBlk_spec A hpop (by simp) (by simp) 0 [q_acc, b_k :: gt', gd, z, rem] ls w₁ qt
          (by simpa using htw₁)
      obtain ⟨t₃, ht₃, w₃, qt₃, hrun₃, htw₃, hqt₃⟩ :=
        evalOracleQueryBlk_spec A hevq (by simp) (by simp) q_acc [b_k :: gt', gd, z, rem] ls w₂ qt htw₂ hqt
      have hfin : ∀ (eb : Bool), A q_acc = eb →
          SubprogAt satVerifierProg (if eb then 328 else 326) (rewindBlk (if eb then 328 else 326) (if eb then 135 else 120)) →
          if b_k = eb then
            ∃ t ≤ 1 * (15 * M + 70), ∃ ls' w' qt', run satVerifierProg A t (249, (w, qt)) = (80, (w', qt')) ∧
              BlankList ls' ∧ BlankTape qt' ∧ TapeAt (none :: ls') (fwdChain [rem, z, gd ++ [b_k], gt'] []) w'
          else ∃ t ≤ 1 * (15 * M + 70), ∃ w' qt', run satVerifierProg A t (249, (w, qt)) = (6, (w', qt')) := by
        intro eb hA hrew
        rw [hA] at hrun₃
        obtain ⟨t₄, ht₄, w₄, hrun₄, htw₄⟩ :=
          rewindBlk_spec A hrew (by cases eb <;> simp) (b_k :: gt') (none :: revChain [gd, z, rem] ls) [] w₃ qt₃ rfl
            (by simpa [revChain] using htw₃)
        have hsw := swapOnly_spec A eb rem z gd b_k gt' ls w₄ qt₃ (by simpa [revChain] using htw₄)
        by_cases hbk : b_k = eb
        · simp only [hbk, ↓reduceIte] at hsw ⊢
          obtain ⟨t₅, ht₅, w₅, hrun₅, htw₅⟩ := hsw
          refine ⟨t₁ + (1 + (t₃ + (t₄ + t₅))), ?_, ls, w₅, qt₃, ?_, hls, hqt₃, htw₅⟩
          · simp [sumLengths] at ht₁ ht₄; dsimp only [M]; omega
          · rchain [hrun₁, hrun₂, hrun₃, hrun₄, hrun₅]
        · simp only [hbk, ↓reduceIte] at hsw ⊢
          obtain ⟨t₅, ht₅, w₅, hrun₅⟩ := hsw
          refine ⟨t₁ + (1 + (t₃ + (t₄ + t₅))), ?_, w₅, qt₃, ?_⟩
          · simp [sumLengths] at ht₁ ht₄; dsimp only [M]; omega
          · rchain [hrun₁, hrun₂, hrun₃, hrun₄, hrun₅]
      cases hA : A q_acc
      · exact hfin false hA hrewF
      · exact hfin true hA hrewT
  | r' + 1, q_acc, rem, ls, w, qt, hls, hqt, hw => by
      set M := rem.length + z.length + gd.length + gt'.length + 1 + q_acc.length + (r' + 1)
      have hgeM : 15 * M + 70 ≤ (r' + 1 + 1) * (15 * M + 70) := Nat.le_mul_of_pos_left _ (by omega)
      have hexpM : (r' + 1 + 1) * (15 * M + 70) = (r' + 1) * (15 * M + 70) + (15 * M + 70) :=
        Nat.succ_mul (r' + 1) (15 * M + 70)
      have hsk5 := sp 61 249 (skipKBlk 5 249 254)
      have hpop := sp 62 254 (popRBlk 254 315 257)
      have hrew6a := sp 63 257 (rewindKBlk 6 257 270)
      have hru := sp 64 270 (readUnaryBlk 270 275 6)
      have hsk2 := sp 65 275 (skipKBlk 2 275 277)
      have hidx := sp 66 277 (indexBlk 277 282 292 6)
      have hrew6b := sp 75 302 (rewindKBlk 6 302 249)
      obtain ⟨t₁, ht₁, w₁, hrun₁, htw₁⟩ :=
        skipKBlk_spec [rem, z, gd, b_k :: gt', q_acc] A hsk5 (by simp) (by simp)
          [] ls ((List.replicate (r' + 1) true).map some ++ [none]) w qt
          (by simpa [fwdChain, revChain] using hw)
      obtain ⟨t₂, ht₂, w₂, hrun₂, htw₂⟩ :=
        popRBlk_spec A hpop (by simp) (by simp) (r' + 1) [q_acc, b_k :: gt', gd, z, rem] ls w₁ qt
          (by simpa using htw₁)
      obtain ⟨t₃, ht₃, w₃, hrun₃, htw₃⟩ :=
        rewindKBlk_spec [List.replicate r' true, q_acc, b_k :: gt', gd, z, rem] A hrew6a (by simp) ls [] w₂ qt htw₂
      have hru_res := readUnaryBlk_spec A hru (by simp) (by simp) rem ls
        (fwdChain [z, gd, b_k :: gt', q_acc, List.replicate r' true] []) w₃ qt hls
        (by simpa [fwdChain] using htw₃) hqt
      cases hp : parseUnary rem with
      | none =>
          rw [hp] at hru_res
          simp only [evalOracleFields, hp, bind, Option.bind]
          obtain ⟨t₄, ht₄, w₄, qt₄, hrun₄⟩ := hru_res
          refine ⟨t₁ + (t₂ + (t₃ + t₄)), ?_, w₄, qt₄, ?_⟩
          · simp [sumLengths] at ht₁ ht₃
            have hsum : t₁ + (t₂ + (t₃ + t₄)) ≤ 15 * M + 70 := by dsimp only [M]; omega
            exact le_trans hsum hgeM
          · rchain [hrun₁, hrun₂, hrun₃, hrun₄]
      | some pv =>
          rcases pv with ⟨u, rem'⟩
          rw [hp] at hru_res
          have hrem_len := parseUnary_length_gt hp
          obtain ⟨t₄, ht₄, ls₄, w₄, qt₄, hrun₄, hls₄, htw₄, hqt₄⟩ := hru_res
          obtain ⟨t₅, ht₅, w₅, hrun₅, htw₅⟩ :=
            skipKBlk_spec [rem', z] A hsk2 (by simp) (by simp) [] ls₄
              (fwdChain [gd, b_k :: gt', q_acc, List.replicate r' true] []) w₄ qt₄
              (by simpa [fwdChain, revChain] using htw₄)
          have hidx_res := indexBlk_spec A hidx (by simp) (by simp) (by simp) u gd
            (none :: revChain [z, rem'] ls₄)
            (fwdChain [b_k :: gt', q_acc, List.replicate r' true] []) w₅ qt₄
            (by simpa [fwdChain] using htw₅) hqt₄
          by_cases hu : u < gd.length
          · simp only [hu, ↓reduceDIte] at hidx_res
            simp only [evalOracleFields, hp, bind, Option.bind, hu, ↓reduceDIte]
            obtain ⟨t₆, ht₆, w₆, qt₆, hrun₆, htw₆, hqt₆⟩ := hidx_res
            have happend_branch :
                ∃ t₇ ≤ gt'.length + 1 + q_acc.length + r' + 10, ∃ w₇,
                  run satVerifierProg A t₇ ((if gd[u] then 292 else 282), (w₆, qt₆)) = (302, (w₇, qt₆)) ∧
                  TapeAt (revChain [List.replicate r' true, q_acc ++ [gd[u]], b_k :: gt', gd, z, rem'] ls₄)
                    [none] w₇ := by
              let bit := gd[u]
              have hj1 : SubprogAt satVerifierProg (if bit then 292 else 282) [jumpRow (if bit then 293 else 283) 2] := by
                cases bit; · exact sp 67 282 [jumpRow 283 2]
                · exact sp 71 292 [jumpRow 293 2]
              have hsk : SubprogAt satVerifierProg (if bit then 293 else 283)
                  (skipKBlk 2 (if bit then 293 else 283) (if bit then 295 else 285)) := by
                cases bit; · exact sp 68 283 (skipKBlk 2 283 285)
                · exact sp 72 293 (skipKBlk 2 293 295)
              have hj2 : SubprogAt satVerifierProg (if bit then 295 else 285) [jumpRow (if bit then 296 else 286) 1] := by
                cases bit; · exact sp 69 285 [jumpRow 286 1]
                · exact sp 73 295 [jumpRow 296 1]
              have hap : SubprogAt satVerifierProg (if bit then 296 else 286) (appendQBitBlk (if bit then 296 else 286) bit 302) := by
                cases bit; · exact sp 70 286 (appendQBitBlk 286 false 302)
                · exact sp 74 296 (appendQBitBlk 296 true 302)
              have s1 : run satVerifierProg A 1 ((if bit then 292 else 282), (w₆, qt₆)) =
                  ((if bit then 293 else 283), (bmR w₆, qt₆)) :=
                subprog_work_jump 0 2 A hj1 rfl (dt rfl) rfl (by cases bit <;> simp) (dt rfl) rfl
              obtain ⟨ta, hta, wa, hruna, htwa⟩ :=
                skipKBlk_spec [b_k :: gt', q_acc] A hsk (by simp) (by cases bit <;> simp) [gd, z, rem'] ls₄
                  ((List.replicate r' true).map some ++ [none]) (bmR w₆) qt₆
                  (by simpa [revChain, fwdChain] using tapeAt_right_cons htw₆)
              have s2 : run satVerifierProg A 1 ((if bit then 295 else 285), (wa, qt₆)) =
                  ((if bit then 296 else 286), (bmL wa, qt₆)) :=
                subprog_work_jump 0 1 A hj2 rfl (dt rfl) rfl (by cases bit <;> simp) (dt rfl) rfl
              obtain ⟨tb, htb, wb, hrunb, htwb⟩ :=
                appendQBitBlk_spec A hap (by simp) r' q_acc [b_k :: gt', gd, z, rem'] ls₄
                  (bmL wa) qt₆ (tapeAt_left_cons htwa)
              refine ⟨1 + (ta + (1 + tb)), by simp [sumLengths] at hta; omega, wb, ?_, htwb⟩
              rchain [s1, hruna, s2, hrunb]
            obtain ⟨t₇, ht₇, w₇, hrun₇, htw₇⟩ := happend_branch
            obtain ⟨t₈, ht₈, w₈, hrun₈, htw₈⟩ :=
              rewindKBlk_spec [List.replicate r' true, q_acc ++ [gd[u]], b_k :: gt', gd, z, rem']
                A hrew6b (by simp) ls₄ [] w₇ qt₆ htw₇
            let t_step := t₁ + (t₂ + (t₃ + (t₄ + (t₅ + (t₆ + (t₇ + t₈))))))
            have hstep_run : run satVerifierProg A t_step (249, (w, qt)) = (249, (w₈, qt₆)) := by
              dsimp only [t_step]
              rchain [hrun₁, hrun₂, hrun₃, hrun₄, hrun₅, hrun₆, hrun₇, hrun₈]
            have hstep_le : t_step ≤ 15 * M + 70 := by
              simp [sumLengths] at ht₁ ht₃ ht₅ ht₈
              dsimp only [t_step, M]
              omega
            have hmono : ∀ tr,
                tr ≤ (r' + 1) * (15 * (rem'.length + z.length + gd.length + gt'.length + 1 + (q_acc ++ [gd[u]]).length + r') + 70) →
                t_step + tr ≤ (r' + 1 + 1) * (15 * M + 70) := by
              intro tr htr
              have htr' : tr ≤ (r' + 1) * (15 * M + 70) :=
                le_trans htr (Nat.mul_le_mul_left _ (by dsimp only [M]; simp only [List.length_append, List.length_singleton]; omega))
              rw [hexpM, Nat.add_comm ((r' + 1) * (15 * M + 70))]
              exact Nat.add_le_add hstep_le htr'
            have hrec := oracleFieldLoop_spec A z gd b_k gt' r' (q_acc ++ [gd[u]]) rem' ls₄ w₈ qt₆
              hls₄ hqt₆ (by simpa [fwdChain] using htw₈)
            cases heo : evalOracleFields gd r' (q_acc ++ [gd[u]]) rem' with
            | none =>
                rw [heo] at hrec
                obtain ⟨tr, htr, wf, qtf, hrun_r⟩ := hrec
                exact ⟨t_step + tr, hmono tr htr, wf, qtf, by rchain [hstep_run, hrun_r]⟩
            | some qrem =>
                rcases qrem with ⟨q_final, rem_final⟩
                rw [heo] at hrec
                by_cases hbk : b_k = A q_final
                · simp only [hbk, ↓reduceIte] at hrec ⊢
                  obtain ⟨tr, htr, lsf, wf, qtf, hrun_r, hlsf, hqtf, htwf⟩ := hrec
                  exact ⟨t_step + tr, hmono tr htr, lsf, wf, qtf,
                    by rchain [hstep_run, hrun_r], hlsf, hqtf, htwf⟩
                · simp only [hbk, ↓reduceIte] at hrec ⊢
                  obtain ⟨tr, htr, wf, qtf, hrun_r⟩ := hrec
                  exact ⟨t_step + tr, hmono tr htr, wf, qtf, by rchain [hstep_run, hrun_r]⟩
          · simp only [hu, ↓reduceDIte] at hidx_res
            simp only [evalOracleFields, hp, bind, Option.bind, hu, ↓reduceDIte]
            obtain ⟨t₆, ht₆, w₆, qt₆, hrun₆⟩ := hidx_res
            refine ⟨t₁ + (t₂ + (t₃ + (t₄ + (t₅ + t₆)))), ?_, w₆, qt₆, ?_⟩
            · simp [sumLengths] at ht₁ ht₃ ht₅
              have hsum : t₁ + (t₂ + (t₃ + (t₄ + (t₅ + t₆)))) ≤ 15 * M + 70 := by dsimp only [M]; omega
              exact le_trans hsum hgeM
            · rchain [hrun₁, hrun₂, hrun₃, hrun₄, hrun₅, hrun₆]

private def checkGateStep (A : Word → Bool) (vc : Nat) (z gd : Word)
    (b_k : Bool) (rem_x : Word) : Option Word := do
  let (g, rem_x') ← parseGate rem_x
  if g.valid vc gd.length && (b_k == g.eval A z gd) then some rem_x' else none

private def checkGates (A : Word → Bool) (vc : Nat) (z gd : Word) : Word → Word → Bool
  | [], rem_x => rem_x.isEmpty
  | b_k :: gt', rem_x =>
      match checkGateStep A vc z gd b_k rem_x with
      | some rem_x' => checkGates A vc z (gd ++ [b_k]) gt' rem_x'
      | none => false

private theorem checkGateStep_rem_le {A : Word → Bool} {vc : Nat} {z gd : Word}
    {b_k : Bool} {rem_x rem_x' : Word}
    (h : checkGateStep A vc z gd b_k rem_x = some rem_x') :
    rem_x'.length ≤ rem_x.length := by
  unfold checkGateStep at h
  obtain ⟨⟨g, tail⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · have htr : tail = rem_x' := Option.some.inj h
    subst htr
    rw [OracleCircuit.parseGate_sound rem_x g tail hg, List.length_append]
    omega
  · simp at h

private theorem checkGates_iff (A : Word → Bool) (vc : Nat) (z : Word) :
    ∀ (gt gd rem_x : Word),
      checkGates A vc z gd gt rem_x = true ↔
        ∃ gs : List Gate,
          parseGates gt.length rem_x = some (gs, []) ∧
          (∀ j (hj : j < gs.length),
            gs[j].valid vc (gd.length + j) = true ∧
            OracleCircuit.lookup (gd ++ gt) (gd.length + j) =
              gs[j].eval A z ((gd ++ gt).take (gd.length + j)))
  | [], gd, rem_x => by
      simp only [checkGates, List.length_nil, parseGates, List.isEmpty_iff]
      constructor
      · intro hr; subst hr
        exact ⟨[], rfl, fun j hj => by simp at hj⟩
      · rintro ⟨gs, hpg, _⟩
        obtain ⟨_, rfl⟩ : [] = gs ∧ rem_x = [] := by simpa using hpg
        rfl
  | b_k :: gt', gd, rem_x => by
      have hlk0 : OracleCircuit.lookup (gd ++ b_k :: gt') gd.length = b_k := by
        simp [OracleCircuit.lookup]
      have htk0 : (gd ++ b_k :: gt').take gd.length = gd := by simp
      have happ : (gd ++ [b_k]) ++ gt' = gd ++ (b_k :: gt') := by simp
      unfold checkGates checkGateStep
      cases hpg : parseGate rem_x with
      | none =>
          simp only [List.length_cons, parseGates, hpg, bind, Option.bind, Bool.false_eq_true, false_iff]
          rintro ⟨_, h, _⟩; simp at h
      | some gr =>
          rcases gr with ⟨g, rem_x'⟩
          dsimp only [bind, Option.bind]
          by_cases hv : g.valid vc gd.length && (b_k == g.eval A z gd)
          · simp only [hv, ↓reduceIte, checkGates_iff A vc z gt' (gd ++ [b_k]) rem_x']
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            constructor
            · rintro ⟨gs', hgs', hall⟩
              have hlen_gs' : gs'.length = gt'.length := (parseGates_sound _ _ _ _ hgs').1
              refine ⟨g :: gs', by simp [parseGates, hpg, hgs'], fun j hj => ?_⟩
              cases j with
              | zero =>
                  simpa [hlk0, htk0] using hv
              | succ j' =>
                  have hj' : j' < gs'.length := Nat.lt_of_succ_lt_succ hj
                  have hstep := hall j' hj'
                  rw [happ] at hstep
                  have hidx : (gd ++ [b_k]).length + j' = gd.length + (j' + 1) := by simp; omega
                  rw [hidx] at hstep
                  simpa using hstep
            · rintro ⟨gs, hgs, hall⟩
              simp only [List.length_cons, parseGates, hpg, bind, Option.bind] at hgs
              obtain ⟨⟨gs', end'⟩, hgs', heq⟩ := Option.bind_eq_some_iff.mp hgs
              obtain ⟨rfl, rfl⟩ : g :: gs' = gs ∧ end' = [] := by simpa using heq
              refine ⟨gs', hgs', fun j' hj' => ?_⟩
              have hstep := hall (j' + 1) (Nat.succ_lt_succ hj')
              have hidx : (gd ++ [b_k]).length + j' = gd.length + (j' + 1) := by simp; omega
              rw [happ, hidx]
              simpa using hstep
          · simp only [hv, ↓reduceIte, Bool.false_eq_true, false_iff]
            rintro ⟨gs, hgs, hall⟩
            simp only [List.length_cons, parseGates, hpg, bind, Option.bind] at hgs
            obtain ⟨⟨gs', end'⟩, _, heq⟩ := Option.bind_eq_some_iff.mp hgs
            obtain ⟨rfl, rfl⟩ : g :: gs' = gs ∧ end' = [] := by simpa using heq
            have h0 := hall 0 (by simp)
            simp only [Nat.add_zero, List.getElem_cons_zero, hlk0, htk0] at h0
            exact hv (Bool.and_eq_true_iff.mpr ⟨h0.1, beq_iff_eq.mpr h0.2⟩)

private def classifyTag : Word → Option (Nat × Word)
  | false :: false :: false :: rem₁ => some (117, rem₁)
  | false :: false :: true :: rem₁ => some (132, rem₁)
  | false :: true :: false :: rem₁ => some (147, rem₁)
  | false :: true :: true :: rem₁ => some (160, rem₁)
  | true :: false :: false :: rem₁ => some (172, rem₁)
  | true :: false :: true :: rem₁ => some (222, rem₁)
  | _ => none

private theorem readTag_spec (A : Word → Bool) (rem_x : Word)
    (ls rest : List Symbol) (w qt : Tape)
    (hw : TapeAt (none :: ls) (rem_x.map some ++ (none :: rest)) w) :
    match classifyTag rem_x with
    | some (qTag, rem₁) =>
        ∃ w', run satVerifierProg A 6 (99, (w, qt)) = (qTag, (w', qt)) ∧
          TapeAt (none :: (none :: (none :: (none :: ls)))) (rem₁.map some ++ (none :: rest)) w'
    | none =>
        ∃ t ≤ 6, ∃ w', run satVerifierProg A t (99, (w, qt)) = (6, (w', qt)) := by
  have hb99 := sp 24 99 (readBitBlk 99 102 105 6)
  have hb102 := sp 25 102 (readBitBlk 102 108 111 6)
  have hb105 := sp 26 105 (readBitBlk 105 114 6 6)
  have hb108 := sp 27 108 (readBitBlk 108 117 132 6)
  have hb111 := sp 28 111 (readBitBlk 111 147 160 6)
  have hb114 := sp 29 114 (readBitBlk 114 172 222 6)
  have hstep2 : ∀ {q2 qF qT : Nat} {w₂ : Tape} {r₁ : Word},
      SubprogAt satVerifierProg q2 (readBitBlk q2 qF qT 6) →
      qF < satVerifierProg.length → qT < satVerifierProg.length →
      run satVerifierProg A 4 (99, (w, qt)) = (q2, (w₂, qt)) →
      TapeAt (none :: (none :: (none :: ls))) (r₁.map some ++ (none :: rest)) w₂ →
      match r₁ with
      | [] => ∃ t ≤ 6, ∃ w', run satVerifierProg A t (99, (w, qt)) = (6, (w', qt))
      | b₂ :: rem₁ => ∃ w', run satVerifierProg A 6 (99, (w, qt)) = ((if b₂ then qT else qF), (w', qt)) ∧
          TapeAt (none :: (none :: (none :: (none :: ls)))) (rem₁.map some ++ (none :: rest)) w' := by
    intro q2 qF qT w₂ r₁ hsub hqF hqT hr12 htw₂
    have s2 := readBitBlk_spec A hsub hqF hqT (by simp) r₁ (none :: (none :: ls)) rest w₂ qt htw₂
    cases r₁ with
    | nil => obtain ⟨w₃, hr₃⟩ := s2; exact ⟨4 + 1, by omega, w₃, by rchain [hr12, hr₃]⟩
    | cons b₂ rem₁ =>
        cases b₂ <;> (obtain ⟨w₃, hr₃, htw₃⟩ := s2; exact ⟨w₃, by rw [show (6 : Nat) = 4 + 2 from rfl, run_add_steps, hr12, hr₃]; rfl, htw₃⟩)
  have s0 := readBitBlk_spec A hb99 (by simp) (by simp) (by simp) rem_x ls rest w qt hw
  cases rem_x with
  | nil => obtain ⟨w₁, hr₁⟩ := s0; exact ⟨1, by omega, w₁, hr₁⟩
  | cons b₀ r₀ =>
      cases b₀ with
      | false =>
          obtain ⟨w₁, hr₁, htw₁⟩ := s0
          have s1 := readBitBlk_spec A hb102 (by simp) (by simp) (by simp) r₀ (none :: ls) rest w₁ qt htw₁
          cases r₀ with
          | nil => obtain ⟨w₂, hr₂⟩ := s1; exact ⟨2 + 1, by omega, w₂, by rchain [hr₁, hr₂]⟩
          | cons b₁ r₁ =>
              cases b₁
              · obtain ⟨w₂, hr₂, htw₂⟩ := s1
                have hr12 : run satVerifierProg A 4 (99, (w, qt)) = (108, (w₂, qt)) := by
                  rw [show (4 : Nat) = 2 + 2 from rfl, run_add_steps, hr₁, hr₂]
                have h2 := hstep2 hb108 (by simp) (by simp) hr12 htw₂; rcases r₁ with _ | ⟨_ | _, _⟩ <;> exact h2
              · obtain ⟨w₂, hr₂, htw₂⟩ := s1
                have hr12 : run satVerifierProg A 4 (99, (w, qt)) = (111, (w₂, qt)) := by
                  rw [show (4 : Nat) = 2 + 2 from rfl, run_add_steps, hr₁, hr₂]
                have h2 := hstep2 hb111 (by simp) (by simp) hr12 htw₂; rcases r₁ with _ | ⟨_ | _, _⟩ <;> exact h2
      | true =>
          obtain ⟨w₁, hr₁, htw₁⟩ := s0
          have s1 := readBitBlk_spec A hb105 (by simp) (by simp) (by simp) r₀ (none :: ls) rest w₁ qt htw₁
          cases r₀ with
          | nil => obtain ⟨w₂, hr₂⟩ := s1; exact ⟨2 + 1, by omega, w₂, by rchain [hr₁, hr₂]⟩
          | cons b₁ r₁ =>
              cases b₁ with
              | true => obtain ⟨w₂, hr₂, _⟩ := s1; exact ⟨2 + 2, by omega, w₂, by rchain [hr₁, hr₂]⟩
              | false =>
                  obtain ⟨w₂, hr₂, htw₂⟩ := s1
                  have hr12 : run satVerifierProg A 4 (99, (w, qt)) = (114, (w₂, qt)) := by
                    rw [show (4 : Nat) = 2 + 2 from rfl, run_add_steps, hr₁, hr₂]
                  have h2 := hstep2 hb114 (by simp) (by simp) hr12 htw₂; rcases r₁ with _ | ⟨_ | _, _⟩ <;> exact h2

private def gateSize (rem_x z gd : Word) (gt_len : Nat) : Nat :=
  rem_x.length + z.length + gd.length + gt_len + 1

private theorem lin_le_sq_mul (c : Nat) {t S : Nat} (ht : t ≤ c * S) :
    t ≤ c * (S * S) := by
  by_cases h0 : S = 0
  · subst h0; simp at ht; simp [ht]
  · exact le_trans ht (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right S (Nat.pos_of_ne_zero h0)))

private theorem gateStep_spec (A : Word → Bool) (vc : Nat) (z gd : Word)
    (b_k : Bool) (gt' rem_x : Word) (ls : List Symbol) (w qt : Tape)
    (hz : z.length = vc) (hls : BlankList ls) (hqt : BlankTape qt)
    (hw : TapeAt (none :: ls) (fwdChain [rem_x, z, gd, b_k :: gt'] []) w) :
    match checkGateStep A vc z gd b_k rem_x with
    | some rem_x' =>
        ∃ t ≤ 140 * (gateSize rem_x z gd gt'.length * gateSize rem_x z gd gt'.length), ∃ ls' w' qt',
          run satVerifierProg A t (99, (w, qt)) = (80, (w', qt')) ∧
          BlankList ls' ∧
          BlankTape qt' ∧
          TapeAt (none :: ls') (fwdChain [rem_x', z, gd ++ [b_k], gt'] []) w'
    | none =>
        ∃ t ≤ 140 * (gateSize rem_x z gd gt'.length * gateSize rem_x z gd gt'.length), ∃ w' qt',
          run satVerifierProg A t (99, (w, qt)) = (6, (w', qt')) := by
  have htag := readTag_spec A rem_x ls (fwdChain [z, gd, b_k :: gt'] []) w qt
    (by simpa [fwdChain] using hw)
  have hls3 : BlankList (none :: (none :: (none :: ls))) :=
    blankList_cons.mpr ⟨rfl, blankList_cons.mpr ⟨rfl, blankList_cons.mpr ⟨rfl, hls⟩⟩⟩
  let Bnd := 140 * (gateSize rem_x z gd gt'.length * gateSize rem_x z gd gt'.length)
  let GGoal (eb : Bool) (rem' : Word) : Prop :=
    match (if (b_k == eb) = true then some rem' else none) with
    | some rem_x' => ∃ t ≤ Bnd, ∃ ls' w' qt', run satVerifierProg A t (99, (w, qt)) = (80, (w', qt')) ∧
        BlankList ls' ∧ BlankTape qt' ∧ TapeAt (none :: ls') (fwdChain [rem_x', z, gd ++ [b_k], gt'] []) w'
    | none => ∃ t ≤ Bnd, ∃ w' qt', run satVerifierProg A t (99, (w, qt)) = (6, (w', qt'))
  have hdone_scan : ∀ (eb : Bool) (rem' : Word) (t₀ : Nat) (ls₀ : List Symbol) (w₀ qt₀ : Tape),
      run satVerifierProg A t₀ (99, (w, qt)) = ((if eb then 134 else 119), (w₀, qt₀)) →
      BlankList ls₀ → BlankTape qt₀ →
      TapeAt (none :: revChain [z, rem'] ls₀) (fwdChain [gd, b_k :: gt'] []) w₀ →
      t₀ + (rem'.length + z.length + 2 * gd.length + 17) ≤ Bnd → GGoal eb rem' := by
    intro eb rem' t₀ ls₀ w₀ qt₀ hr₀ hls₀ hqt₀ htw₀ htb
    have hsw := scanGdAndSwap_spec A eb rem' z gd b_k gt' ls₀ w₀ qt₀ htw₀
    by_cases hbk : b_k = eb
    · simp only [GGoal, hbk, beq_self_eq_true, ↓reduceIte] at hsw ⊢
      obtain ⟨t₁, ht₁, w₁, hr₁, htw₁⟩ := hsw
      exact ⟨t₀ + t₁, by omega, ls₀, w₁, qt₀, by rchain [hr₀, hr₁], hls₀, hqt₀, by simpa [hbk] using htw₁⟩
    · simp only [GGoal, hbk, beq_iff_eq, ↓reduceIte] at hsw ⊢
      obtain ⟨t₁, ht₁, w₁, hr₁⟩ := hsw
      exact ⟨t₀ + t₁, by omega, w₁, qt₀, by rchain [hr₀, hr₁]⟩
  have hdone_swap : ∀ (eb : Bool) (rem' : Word) (t₀ : Nat) (ls₀ : List Symbol) (w₀ qt₀ : Tape),
      run satVerifierProg A t₀ (99, (w, qt)) = ((if eb then 135 else 120), (w₀, qt₀)) →
      BlankList ls₀ → BlankTape qt₀ →
      TapeAt (revChain [gd, z, rem'] ls₀) (none :: ((b_k :: gt').map some ++ [none])) w₀ →
      t₀ + (rem'.length + z.length + gd.length + 16) ≤ Bnd → GGoal eb rem' := by
    intro eb rem' t₀ ls₀ w₀ qt₀ hr₀ hls₀ hqt₀ htw₀ htb
    have hsw := swapOnly_spec A eb rem' z gd b_k gt' ls₀ w₀ qt₀ htw₀
    by_cases hbk : b_k = eb
    · simp only [GGoal, hbk, beq_self_eq_true, ↓reduceIte] at hsw ⊢
      obtain ⟨t₁, ht₁, w₁, hr₁, htw₁⟩ := hsw
      exact ⟨t₀ + t₁, by omega, ls₀, w₁, qt₀, by rchain [hr₀, hr₁], hls₀, hqt₀, by simpa [hbk] using htw₁⟩
    · simp only [GGoal, hbk, beq_iff_eq, ↓reduceIte] at hsw ⊢
      obtain ⟨t₁, ht₁, w₁, hr₁⟩ := hsw
      exact ⟨t₀ + t₁, by omega, w₁, qt₀, by rchain [hr₀, hr₁]⟩
  have hinv : ∀ {rx : Word}, (∃ t ≤ 6, ∃ w', run satVerifierProg A t (99, (w, qt)) = (6, (w', qt))) →
      ∃ t ≤ 140 * (gateSize rx z gd gt'.length * gateSize rx z gd gt'.length), ∃ w' qt',
        run satVerifierProg A t (99, (w, qt)) = (6, (w', qt')) := fun ⟨t, ht, w', hr⟩ =>
    ⟨t, lin_le_sq_mul 140 (by simp [gateSize]; omega), w', qt, hr⟩
  rcases rem_x with _ | ⟨t₀, _ | ⟨t₁, _ | ⟨t₂, rem₁⟩⟩⟩
  · exact hinv htag
  · cases t₀ <;> exact hinv htag
  · cases t₀ <;> cases t₁ <;> exact hinv htag
  · cases t₀ with
    | false =>
        cases t₁ with
        | false =>
            have hsk : SubprogAt satVerifierProg (if t₂ then 132 else 117)
                (skipKBlk 2 (if t₂ then 132 else 117) (if t₂ then 134 else 119)) := by
              cases t₂; · exact sp 30 117 (skipKBlk 2 117 119)
              · exact sp 34 132 (skipKBlk 2 132 134)
            have htag' : ∃ w₁, run satVerifierProg A 6 (99, (w, qt)) = ((if t₂ then 132 else 117), (w₁, qt)) ∧
                TapeAt (none :: (none :: (none :: (none :: ls)))) (rem₁.map some ++ (none :: fwdChain [z, gd, b_k :: gt'] [])) w₁ := by
              cases t₂ <;> exact htag
            obtain ⟨w₁, hr₁, htw₁⟩ := htag'
            obtain ⟨t₂s, ht₂, w₂, hr₂, htw₂⟩ :=
              skipKBlk_spec [rem₁, z] A hsk (by simp) (by cases t₂ <;> simp) [] (none :: (none :: (none :: ls)))
                (fwdChain [gd, b_k :: gt'] []) w₁ qt (by simpa [fwdChain, revChain] using htw₁)
            have hchk : checkGateStep A vc z gd b_k (false :: false :: t₂ :: rem₁) =
                if (b_k == t₂) = true then some rem₁ else none := by
              cases t₂ <;> simp [checkGateStep, parseGate, Gate.valid, Gate.eval]
            rw [hchk]
            exact hdone_scan t₂ rem₁ (6 + t₂s) _ w₂ qt (by rchain [hr₁, hr₂]) hls3 hqt htw₂
              (lin_le_sq_mul 140 (by simp [sumLengths] at ht₂; simp [gateSize]; omega))
        | true =>
            cases t₂ with
            | false =>
                obtain ⟨w₁, hr₁, htw₁⟩ := htag
                have hru := sp 38 147 (readUnaryBlk 147 152 6)
                have hsk := sp 39 152 (skipKBlk 1 152 153)
                have hidx := sp 40 153 (indexBlk 153 158 159 6)
                have hjmp := sp 41 158 [jumpRow 119 2, jumpRow 134 2]
                have hru_res := readUnaryBlk_spec A hru (by simp) (by simp) rem₁
                  (none :: (none :: (none :: ls))) (fwdChain [z, gd, b_k :: gt'] []) w₁ qt hls3 htw₁ hqt
                cases hp : parseUnary rem₁ with
                | none =>
                    rw [hp] at hru_res
                    simp only [checkGateStep, parseGate, hp, Option.map_none, bind, Option.bind]
                    obtain ⟨t₂, ht₂, w₂, qt₂, hr₂⟩ := hru_res
                    exact ⟨6 + t₂, lin_le_sq_mul 140 (by simp [gateSize]; omega), w₂, qt₂,
                      by rchain [hr₁, hr₂]⟩
                | some pv =>
                    rcases pv with ⟨idx, rem₂⟩
                    rw [hp] at hru_res
                    have hlen := parseUnary_length_gt hp
                    obtain ⟨t₂, ht₂, ls₂, w₂, qt₂, hr₂, hls₂, htw₂, hqt₂⟩ := hru_res
                    obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
                      skipKBlk_spec [rem₂] A hsk (by simp) (by simp) [] ls₂
                        (fwdChain [z, gd, b_k :: gt'] []) w₂ qt₂ (by simpa [fwdChain, revChain] using htw₂)
                    have hidx_res := indexBlk_spec A hidx (by simp) (by simp) (by simp) idx z
                      (none :: revChain [rem₂] ls₂) (fwdChain [gd, b_k :: gt'] []) w₃ qt₂
                      (by simpa [fwdChain] using htw₃) hqt₂
                    by_cases hlt : idx < z.length
                    · simp only [hlt, ↓reduceDIte] at hidx_res
                      have hlt_vc : idx < vc := hz ▸ hlt
                      have hlk : OracleCircuit.lookup z idx = z[idx] := by
                        simp [OracleCircuit.lookup, List.getElem?_eq_getElem hlt]
                      simp only [checkGateStep, parseGate, hp, Option.map_some, bind, Option.bind,
                        Gate.valid, decide_eq_true hlt_vc, Bool.true_and, Gate.eval, hlk]
                      obtain ⟨t₄, ht₄, w₄, qt₄, hr₄, htw₄, hqt₄⟩ := hidx_res
                      have hjstep : run satVerifierProg A 1 ((if z[idx] then 159 else 158), (w₄, qt₄)) =
                          ((if z[idx] then 134 else 119), (bmR w₄, qt₄)) := by
                        cases z[idx]
                        · exact subprog_work_jump 0 2 A hjmp rfl (dt rfl) rfl (by simp) (dt rfl) rfl
                        · exact subprog_work_jump 1 2 A hjmp rfl (dt rfl) rfl (by simp) (dt rfl) rfl
                      exact hdone_scan z[idx] rem₂ (6 + (t₂ + (t₃ + (t₄ + 1)))) ls₂ (bmR w₄) qt₄
                        (by rchain [hr₁, hr₂, hr₃, hr₄, hjstep])
                        hls₂ hqt₄ (by simpa [revChain] using tapeAt_right_cons htw₄)
                        (lin_le_sq_mul 140 (by simp [sumLengths] at ht₃; simp [gateSize]; omega))
                    · simp only [hlt, ↓reduceDIte] at hidx_res
                      have hlt_vc : ¬idx < vc := hz ▸ hlt
                      simp only [checkGateStep, parseGate, hp, Option.map_some, bind, Option.bind,
                        Gate.valid, decide_eq_false hlt_vc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨t₄, ht₄, w₄, qt₄, hr₄⟩ := hidx_res
                      refine ⟨6 + (t₂ + (t₃ + t₄)), lin_le_sq_mul 140 ?_, w₄, qt₄, ?_⟩
                      · simp [sumLengths] at ht₃; simp [gateSize]; omega
                      · rchain [hr₁, hr₂, hr₃, hr₄]
            | true =>
                obtain ⟨w₁, hr₁, htw₁⟩ := htag
                have hru := sp 42 160 (readUnaryBlk 160 165 6)
                have hsk := sp 43 165 (skipKBlk 2 165 167)
                have hidx := sp 44 167 (indexBlk 167 135 120 6)
                have hru_res := readUnaryBlk_spec A hru (by simp) (by simp) rem₁
                  (none :: (none :: (none :: ls))) (fwdChain [z, gd, b_k :: gt'] []) w₁ qt hls3 htw₁ hqt
                cases hp : parseUnary rem₁ with
                | none =>
                    rw [hp] at hru_res
                    simp only [checkGateStep, parseGate, hp, Option.map_none, bind, Option.bind]
                    obtain ⟨t₂, ht₂, w₂, qt₂, hr₂⟩ := hru_res
                    exact ⟨6 + t₂, lin_le_sq_mul 140 (by simp [gateSize]; omega), w₂, qt₂,
                      by rchain [hr₁, hr₂]⟩
                | some pv =>
                    rcases pv with ⟨u, rem₂⟩
                    rw [hp] at hru_res
                    have hlen := parseUnary_length_gt hp
                    obtain ⟨t₂, ht₂, ls₂, w₂, qt₂, hr₂, hls₂, htw₂, hqt₂⟩ := hru_res
                    obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
                      skipKBlk_spec [rem₂, z] A hsk (by simp) (by simp) [] ls₂
                        (fwdChain [gd, b_k :: gt'] []) w₂ qt₂ (by simpa [fwdChain, revChain] using htw₂)
                    have hidx_res := indexBlk_spec A hidx (by simp) (by simp) (by simp) u gd
                      (none :: revChain [z, rem₂] ls₂) (fwdChain [b_k :: gt'] []) w₃ qt₂
                      (by simpa [fwdChain] using htw₃) hqt₂
                    by_cases hu : u < gd.length
                    · simp only [hu, ↓reduceDIte] at hidx_res
                      have hlk : OracleCircuit.lookup gd u = gd[u] := by
                        simp [OracleCircuit.lookup, List.getElem?_eq_getElem hu]
                      simp only [checkGateStep, parseGate, hp, Option.map_some, bind, Option.bind,
                        Gate.valid, decide_eq_true hu, Bool.true_and, Gate.eval, hlk]
                      obtain ⟨t₄, ht₄, w₄, qt₄, hr₄, htw₄, hqt₄⟩ := hidx_res
                      have hq_eq : (if gd[u] then 120 else 135) = (if !gd[u] then 135 else 120) := by
                        cases gd[u] <;> rfl
                      rw [hq_eq] at hr₄
                      exact hdone_swap (!gd[u]) rem₂ (6 + (t₂ + (t₃ + t₄))) ls₂ w₄ qt₄
                        (by rchain [hr₁, hr₂, hr₃, hr₄])
                        hls₂ hqt₄ (by simpa [revChain, fwdChain] using htw₄)
                        (lin_le_sq_mul 140 (by simp [sumLengths] at ht₃; simp [gateSize]; omega))
                    · simp only [hu, ↓reduceDIte] at hidx_res
                      simp only [checkGateStep, parseGate, hp, Option.map_some, bind, Option.bind,
                        Gate.valid, decide_eq_false hu, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨t₄, ht₄, w₄, qt₄, hr₄⟩ := hidx_res
                      refine ⟨6 + (t₂ + (t₃ + t₄)), lin_le_sq_mul 140 ?_, w₄, qt₄, ?_⟩
                      · simp [sumLengths] at ht₃; simp [gateSize]; omega
                      · rchain [hr₁, hr₂, hr₃, hr₄]
    | true =>
        cases t₁ with
        | true => exact hinv htag
        | false =>
            cases t₂ with
            | false =>
                obtain ⟨w₁, hr₁, htw₁⟩ := htag
                have hru1 := sp 45 172 (readUnaryBlk 172 177 6)
                have hsk1 := sp 46 177 (skipKBlk 2 177 179)
                have hidx1 := sp 47 179 (indexBlk 179 184 203 6)
                have hru1_res := readUnaryBlk_spec A hru1 (by simp) (by simp) rem₁
                  (none :: (none :: (none :: ls))) (fwdChain [z, gd, b_k :: gt'] []) w₁ qt hls3 htw₁ hqt
                cases hp1 : parseUnary rem₁ with
                | none =>
                    rw [hp1] at hru1_res
                    simp only [checkGateStep, parseGate, hp1, bind, Option.bind]
                    obtain ⟨t₂, ht₂, w₂, qt₂, hr₂⟩ := hru1_res
                    exact ⟨6 + t₂, lin_le_sq_mul 140 (by simp [gateSize]; omega), w₂, qt₂,
                      by rchain [hr₁, hr₂]⟩
                | some pv1 =>
                    rcases pv1 with ⟨u, rem₂⟩
                    rw [hp1] at hru1_res
                    have hlen1 := parseUnary_length_gt hp1
                    obtain ⟨t₂, ht₂, ls₂, w₂, qt₂, hr₂, hls₂, htw₂, hqt₂⟩ := hru1_res
                    obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
                      skipKBlk_spec [rem₂, z] A hsk1 (by simp) (by simp) [] ls₂
                        (fwdChain [gd, b_k :: gt'] []) w₂ qt₂ (by simpa [fwdChain, revChain] using htw₂)
                    have hidx1_res := indexBlk_spec A hidx1 (by simp) (by simp) (by simp) u gd
                      (none :: revChain [z, rem₂] ls₂) (fwdChain [b_k :: gt'] []) w₃ qt₂
                      (by simpa [fwdChain] using htw₃) hqt₂
                    by_cases hu : u < gd.length
                    · simp only [hu, ↓reduceDIte] at hidx1_res
                      obtain ⟨t₄, ht₄, w₄, qt₄, hr₄, htw₄, hqt₄⟩ := hidx1_res
                      have hlku : OracleCircuit.lookup gd u = gd[u] := by
                        simp [OracleCircuit.lookup, List.getElem?_eq_getElem hu]
                      let bu := gd[u]
                      have hrew : SubprogAt satVerifierProg (if bu then 203 else 184)
                          (rewindKBlk 3 (if bu then 203 else 184) (if bu then 210 else 191)) := by
                        cases bu; · exact sp 48 184 (rewindKBlk 3 184 191)
                        · exact sp 52 203 (rewindKBlk 3 203 210)
                      have hru2 : SubprogAt satVerifierProg (if bu then 210 else 191)
                          (readUnaryBlk (if bu then 210 else 191) (if bu then 215 else 196) 6) := by
                        cases bu; · exact sp 49 191 (readUnaryBlk 191 196 6)
                        · exact sp 53 210 (readUnaryBlk 210 215 6)
                      have hsk2 : SubprogAt satVerifierProg (if bu then 215 else 196)
                          (skipKBlk 2 (if bu then 215 else 196) (if bu then 217 else 198)) := by
                        cases bu; · exact sp 50 196 (skipKBlk 2 196 198)
                        · exact sp 54 215 (skipKBlk 2 215 217)
                      have hidx2 : SubprogAt satVerifierProg (if bu then 217 else 198)
                          (indexBlk (if bu then 217 else 198) 120 (if bu then 135 else 120) 6) := by
                        cases bu; · exact sp 51 198 (indexBlk 198 120 120 6)
                        · exact sp 55 217 (indexBlk 217 120 135 6)
                      obtain ⟨t₅, ht₅, w₅, hr₅, htw₅⟩ :=
                        rewindKBlk_spec [gd, z, rem₂] A hrew (by cases bu <;> simp) ls₂
                          ((b_k :: gt').map some ++ [none]) w₄ qt₄ (by simpa [revChain, fwdChain] using htw₄)
                      have hru2_res := readUnaryBlk_spec A hru2 (by cases bu <;> simp) (by simp) rem₂ ls₂
                        (fwdChain [z, gd, b_k :: gt'] []) w₅ qt₄ hls₂ (by simpa [fwdChain] using htw₅) hqt₄
                      cases hp2 : parseUnary rem₂ with
                      | none =>
                          rw [hp2] at hru2_res
                          simp only [checkGateStep, parseGate, hp1, hp2, bind, Option.bind]
                          obtain ⟨t₆, ht₆, w₆, qt₆, hr₆⟩ := hru2_res
                          refine ⟨6 + (t₂ + (t₃ + (t₄ + (t₅ + t₆)))), lin_le_sq_mul 140 ?_, w₆, qt₆, ?_⟩
                          · simp [sumLengths] at ht₃ ht₅; simp [gateSize]; omega
                          · rchain [hr₁, hr₂, hr₃, hr₄, hr₅, hr₆]
                      | some pv2 =>
                          rcases pv2 with ⟨v, rem₃⟩
                          rw [hp2] at hru2_res
                          have hlen2 := parseUnary_length_gt hp2
                          obtain ⟨t₆, ht₆, ls₆, w₆, qt₆, hr₆, hls₆, htw₆, hqt₆⟩ := hru2_res
                          obtain ⟨t₇, ht₇, w₇, hr₇, htw₇⟩ :=
                            skipKBlk_spec [rem₃, z] A hsk2 (by simp) (by cases bu <;> simp) [] ls₆
                              (fwdChain [gd, b_k :: gt'] []) w₆ qt₆ (by simpa [fwdChain, revChain] using htw₆)
                          have hidx2_res := indexBlk_spec A hidx2 (by simp) (by cases bu <;> simp) (by simp) v gd
                            (none :: revChain [z, rem₃] ls₆) (fwdChain [b_k :: gt'] []) w₇ qt₆
                            (by simpa [fwdChain] using htw₇) hqt₆
                          by_cases hv : v < gd.length
                          · simp only [hv, ↓reduceDIte] at hidx2_res
                            have hlkv : OracleCircuit.lookup gd v = gd[v] := by
                              simp [OracleCircuit.lookup, List.getElem?_eq_getElem hv]
                            simp only [checkGateStep, parseGate, hp1, hp2, pure, bind, Option.bind,
                              Gate.valid, decide_eq_true (And.intro hu hv), Bool.true_and, Gate.eval, hlku, hlkv]
                            obtain ⟨t₈, ht₈, w₈, qt₈, hr₈, htw₈, hqt₈⟩ := hidx2_res
                            have hq_eq : (if gd[v] then (if bu then 135 else 120) else 120) = (if (bu && gd[v]) then 135 else 120) := by
                              cases bu <;> cases gd[v] <;> rfl
                            rw [hq_eq] at hr₈
                            exact hdone_swap (bu && gd[v]) rem₃ (6 + (t₂ + (t₃ + (t₄ + (t₅ + (t₆ + (t₇ + t₈))))))) ls₆ w₈ qt₈
                              (by rchain [hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, hr₇, hr₈])
                              hls₆ hqt₈ (by simpa [revChain, fwdChain] using htw₈)
                              (lin_le_sq_mul 140 (by simp [sumLengths] at ht₃ ht₅ ht₇; simp [gateSize]; omega))
                          · simp only [hv, ↓reduceDIte] at hidx2_res
                            have hnv : ¬(u < gd.length ∧ v < gd.length) := fun h => hv h.2
                            simp only [checkGateStep, parseGate, hp1, hp2, pure, bind, Option.bind,
                              Gate.valid, decide_eq_false hnv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                            obtain ⟨t₈, ht₈, w₈, qt₈, hr₈⟩ := hidx2_res
                            refine ⟨6 + (t₂ + (t₃ + (t₄ + (t₅ + (t₆ + (t₇ + t₈)))))), lin_le_sq_mul 140 ?_, w₈, qt₈, ?_⟩
                            · simp [sumLengths] at ht₃ ht₅ ht₇; simp [gateSize]; omega
                            · rchain [hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, hr₇, hr₈]
                    · simp only [hu, ↓reduceDIte] at hidx1_res
                      have hnone : checkGateStep A vc z gd b_k (true :: false :: false :: rem₁) = none := by
                        simp only [checkGateStep, parseGate, hp1, bind, Option.bind]
                        cases hp2 : parseUnary rem₂ with
                        | none => rfl
                        | some pv2 =>
                            rcases pv2 with ⟨v, rem₃⟩
                            have hnv : ¬(u < gd.length ∧ v < gd.length) := fun h => hu h.1
                            simp only [pure, Gate.valid, decide_eq_false hnv, Bool.false_and,
                              Bool.false_eq_true, ↓reduceIte]
                      rw [hnone]
                      obtain ⟨t₄, ht₄, w₄, qt₄, hr₄⟩ := hidx1_res
                      refine ⟨6 + (t₂ + (t₃ + t₄)), lin_le_sq_mul 140 ?_, w₄, qt₄, ?_⟩
                      · simp [sumLengths] at ht₃; simp [gateSize]; omega
                      · rchain [hr₁, hr₂, hr₃, hr₄]
            | true =>
                obtain ⟨w₁, hr₁, htw₁⟩ := htag
                have hru := sp 56 222 (readUnaryBlk 222 227 6)
                have hsk4 := sp 57 227 (skipKBlk 4 227 231)
                have hj231 := sp 58 231 [jumpRow 232 2]
                have halloc := sp 59 232 (allocUnaryBlk 232 236)
                have hrew6 := sp 60 236 (rewindKBlk 6 236 249)
                have hru_res := readUnaryBlk_spec A hru (by simp) (by simp) rem₁
                  (none :: (none :: (none :: ls))) (fwdChain [z, gd, b_k :: gt'] []) w₁ qt hls3 htw₁ hqt
                cases hp : parseUnary rem₁ with
                | none =>
                    rw [hp] at hru_res
                    simp only [checkGateStep, parseGate, hp, bind, Option.bind]
                    obtain ⟨t₂, ht₂, w₂, qt₂, hr₂⟩ := hru_res
                    exact ⟨6 + t₂, lin_le_sq_mul 140 (by simp [gateSize]; omega), w₂, qt₂,
                      by rchain [hr₁, hr₂]⟩
                | some pv =>
                    rcases pv with ⟨m, rem₂⟩
                    rw [hp] at hru_res
                    have hlen := parseUnary_length_gt hp
                    obtain ⟨t₂, ht₂, ls₂, w₂, qt₂, hr₂, hls₂, htw₂, hqt₂⟩ := hru_res
                    obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
                      skipKBlk_spec [rem₂, z, gd, b_k :: gt'] A hsk4 (by simp) (by simp) [] ls₂ [] w₂ qt₂
                        (by simpa [fwdChain, revChain] using htw₂)
                    have s4 : run satVerifierProg A 1 (231, (w₃, qt₂)) = (232, (bmR w₃, qt₂)) :=
                      subprog_work_jump 0 2 A hj231 rfl (dt rfl) rfl (by simp) (dt rfl) rfl
                    have htw3' : TapeAt (none :: revChain [b_k :: gt', gd, z, rem₂] ls₂) [none] w₃ :=
                      tapeAt_nil_iff_singleton_none.mp (by simpa using htw₃)
                    have htw4 : TapeAt ((List.replicate 0 true).reverse.map some ++
                        (none :: revChain ([] :: (b_k :: gt') :: gd :: z :: rem₂ :: []) ls₂))
                        [none] (bmR w₃) := by
                      simpa [revChain] using tapeAt_nil_iff_singleton_none.mp (tapeAt_right_cons htw3')
                    obtain ⟨t₅, ht₅, w₅, qt₅, hr₅, htw₅, hqt₅⟩ :=
                      allocUnaryBlk_spec A halloc (by simp) m 0 ([] :: (b_k :: gt') :: gd :: z :: rem₂ :: [])
                        ls₂ (bmR w₃) qt₂ htw4 hqt₂
                    obtain ⟨t₆, ht₆, w₆, hr₆, htw₆⟩ :=
                      rewindKBlk_spec [List.replicate m true, [], b_k :: gt', gd, z, rem₂] A hrew6 (by simp)
                        ls₂ [] w₅ qt₅ (by simpa using htw₅)
                    let S := gateSize (true :: false :: true :: rem₁) z gd gt'.length
                    let t_pre := 6 + (t₂ + (t₃ + (1 + (t₅ + t₆))))
                    have hr_pre : run satVerifierProg A t_pre (99, (w, qt)) = (249, (w₆, qt₅)) := by
                      dsimp only [t_pre]
                      rchain [hr₁, hr₂, hr₃, s4, hr₅, hr₆]
                    have ht_pre : t_pre ≤ 55 * (S * S) := lin_le_sq_mul 55 <| by
                      simp [sumLengths] at ht₃ ht₆
                      dsimp only [t_pre, S, gateSize]; simp; omega
                    have hloop := oracleFieldLoop_spec A z gd b_k gt' m [] rem₂ ls₂ w₆ qt₅ hls₂ hqt₅
                      (by simpa [fwdChain] using htw₆)
                    have hloop_bound :
                        (m + 1) * (15 * (rem₂.length + z.length + gd.length + gt'.length + 1 + 0 + m) + 70) ≤
                          85 * (S * S) := by
                      have hm_le : m + 1 ≤ S := by dsimp only [S, gateSize]; simp; omega
                      have hinner : 15 * (rem₂.length + z.length + gd.length + gt'.length + 1 + 0 + m) + 70 ≤ 85 * S := by
                        dsimp only [S, gateSize]; simp; omega
                      have hmul := Nat.mul_le_mul hm_le hinner
                      have heq : S * (85 * S) = 85 * (S * S) := by ring
                      omega
                    have hchk_eq :
                        checkGateStep A vc z gd b_k (true :: false :: true :: rem₁) =
                          match evalOracleFields gd m [] rem₂ with
                          | some (q_final, rem_final) => if b_k = A q_final then some rem_final else none
                          | none => none := by
                      rw [evalOracleFields_eq]
                      simp only [checkGateStep, parseGate, hp, bind, Option.bind]
                      cases hpf : parseFields m rem₂ with
                      | none => rfl
                      | some pfr =>
                          rcases pfr with ⟨us, rem_final⟩
                          simp only [pure, Gate.valid, Gate.eval, List.nil_append]
                          by_cases hall : us.all (fun u => decide (u < gd.length))
                          · simp only [hall, ↓reduceIte, Bool.true_and, beq_iff_eq]
                          · simp only [hall, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
                    rw [hchk_eq]
                    cases heo : evalOracleFields gd m [] rem₂ with
                    | none =>
                        rw [heo] at hloop
                        obtain ⟨t₇, ht₇, wf, qtf, hr₇⟩ := hloop
                        have ht₇' := le_trans ht₇ hloop_bound
                        exact ⟨t_pre + t₇, by dsimp only [S] at ht_pre ht₇'; omega, wf, qtf,
                          by rchain [hr_pre, hr₇]⟩
                    | some qrem =>
                        rcases qrem with ⟨q_final, rem_final⟩
                        rw [heo] at hloop
                        by_cases hbk : b_k = A q_final
                        · simp only [hbk, ↓reduceIte] at hloop ⊢
                          obtain ⟨t₇, ht₇, lsf, wf, qtf, hr₇, hlsf, hqtf, htwf⟩ := hloop
                          have ht₇' := le_trans ht₇ hloop_bound
                          exact ⟨t_pre + t₇, by dsimp only [S] at ht_pre ht₇'; omega, lsf, wf, qtf,
                            by rchain [hr_pre, hr₇], hlsf, hqtf, htwf⟩
                        · simp only [hbk, ↓reduceIte] at hloop ⊢
                          obtain ⟨t₇, ht₇, wf, qtf, hr₇⟩ := hloop
                          have ht₇' := le_trans ht₇ hloop_bound
                          exact ⟨t_pre + t₇, by dsimp only [S] at ht_pre ht₇'; omega, wf, qtf,
                            by rchain [hr_pre, hr₇]⟩

private theorem gateLoop_spec (A : Word → Bool) (vc : Nat) (z : Word) (hz : z.length = vc) :
    ∀ (gt gd rem_x : Word) (ls : List Symbol) (w qt : Tape),
      BlankList ls →
      BlankTape qt →
      TapeAt (none :: ls) (fwdChain [rem_x, z, gd, gt] []) w →
      ∃ t ≤ (gt.length + 1) * (150 * (gateSize rem_x z gd gt.length * gateSize rem_x z gd gt.length)), ∃ w' qt',
        run satVerifierProg A t (80, (w, qt)) =
          ((if checkGates A vc z gd gt rem_x then 4 else 6), (w', qt'))
  | [], gd, rem_x, ls, w, qt, _, _, hw => by
      have hsk3 := sp 19 80 (skipKBlk 3 80 83)
      have hr83 := sp 20 83 [wRow (84, 84, 1) (92, 92, 1) (92, 92, 1)]
      have hrew3 := sp 21 84 (rewindKBlk 3 84 91)
      have hr91 := sp 22 91 [wRow (4, 4, 3) (6, 6, 4) (6, 6, 4)]
      obtain ⟨t₁, ht₁, w₁, hr₁, htw₁⟩ :=
        skipKBlk_spec [rem_x, z, gd] A hsk3 (by simp) (by simp) [] ls [none] w qt
          (by simpa [fwdChain, revChain] using hw)
      have hh1 : w₁.2.1 = none := tapeAt_head_cons htw₁
      have s2 : run satVerifierProg A 1 (83, (w₁, qt)) = (84, (bmL w₁, qt)) :=
        subprog_work_wRow 0 1 A hr83 rfl (dt rfl) rfl (by simp [hh1]) (by simp) (dt rfl) rfl
      have htw2 : TapeAt (revChain [gd, z, rem_x] ls) [none] (bmL w₁) :=
        tapeAt_double_none (tapeAt_left_cons htw₁)
      obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
        rewindKBlk_spec [gd, z, rem_x] A hrew3 (by simp) ls [] (bmL w₁) qt htw2
      cases rem_x with
      | nil =>
          simp only [checkGates, List.isEmpty_nil, ↓reduceIte]
          have hh3 : w₃.2.1 = none := tapeAt_head_cons (by simpa [fwdChain] using htw₃)
          have s4 : run satVerifierProg A 1 (91, (w₃, qt)) = (4, (bmW none w₃, qt)) :=
            subprog_work_wRow 0 3 A hr91 rfl (dt rfl) rfl (by simp [hh3]) (by simp) (dt rfl) rfl
          refine ⟨t₁ + (1 + (t₃ + 1)), ?_, bmW none w₃, qt, ?_⟩
          · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
            exact lin_le_sq_mul 150 (by simp [sumLengths] at ht₁ ht₃; simp [gateSize]; omega)
          · rchain [hr₁, s2, hr₃, s4]
      | cons b bs =>
          simp only [checkGates, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have htw3' : TapeAt (none :: ls) (some b :: (bs.map some ++ (none :: fwdChain [z, gd] []))) w₃ := by
            simpa [fwdChain] using htw₃
          have hh3 : w₃.2.1 = some b := tapeAt_head_cons htw3'
          have s4 : run satVerifierProg A 1 (91, (w₃, qt)) = (6, (bmW (some false) w₃, qt)) :=
            subprog_work_wRow 0 4 A hr91 rfl (dt rfl) rfl (by cases b <;> simp [hh3]) (by simp) (dt rfl) rfl
          refine ⟨t₁ + (1 + (t₃ + 1)), ?_, bmW (some false) w₃, qt, ?_⟩
          · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
            exact lin_le_sq_mul 150 (by simp [sumLengths] at ht₁ ht₃; simp [gateSize]; omega)
          · rchain [hr₁, s2, hr₃, s4]
  | b_k :: gt', gd, rem_x, ls, w, qt, hls, hqt, hw => by
      let S := gateSize rem_x z gd (b_k :: gt').length
      have hge150 : 150 * (S * S) ≤ ((b_k :: gt').length + 1) * (150 * (S * S)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hexp150 : ((b_k :: gt').length + 1) * (150 * (S * S)) =
          150 * (S * S) + (gt'.length + 1) * (150 * (S * S)) := by
        simp only [List.length_cons]
        rw [Nat.succ_mul (gt'.length + 1) (150 * (S * S)), Nat.add_comm]
      have hsk3 := sp 19 80 (skipKBlk 3 80 83)
      have hr83 := sp 20 83 [wRow (84, 84, 1) (92, 92, 1) (92, 92, 1)]
      have hrew3 := sp 23 92 (rewindKBlk 3 92 99)
      obtain ⟨t₁, ht₁, w₁, hr₁, htw₁⟩ :=
        skipKBlk_spec [rem_x, z, gd] A hsk3 (by simp) (by simp) [] ls
          ((b_k :: gt').map some ++ [none]) w qt (by simpa [fwdChain, revChain] using hw)
      have htw1' : TapeAt (none :: revChain [gd, z, rem_x] ls) (some b_k :: (gt'.map some ++ [none])) w₁ := by
        simpa using htw₁
      have hh1 : w₁.2.1 = some b_k := tapeAt_head_cons htw1'
      have s2 : run satVerifierProg A 1 (83, (w₁, qt)) = (92, (bmL w₁, qt)) :=
        subprog_work_wRow 0 1 A hr83 rfl (dt rfl) rfl
          (by cases b_k <;> simp [hh1]) (by simp) (dt rfl) rfl
      obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
        rewindKBlk_spec [gd, z, rem_x] A hrew3 (by simp) ls
          ((b_k :: gt').map some ++ [none]) (bmL w₁) qt (tapeAt_left_cons htw₁)
      have hstep := gateStep_spec A vc z gd b_k gt' rem_x ls w₃ qt hz hls hqt
        (by simpa [fwdChain] using htw₃)
      have hpre_le : t₁ + (1 + t₃) ≤ 10 * (S * S) := lin_le_sq_mul 10 <| by
        simp [sumLengths] at ht₁ ht₃; dsimp only [S, gateSize]; simp; omega
      have hS_eq : gateSize rem_x z gd gt'.length ≤ S := by
        dsimp only [S, gateSize]; simp
      cases hchk : checkGateStep A vc z gd b_k rem_x with
      | none =>
          rw [hchk] at hstep
          simp only [checkGates, hchk, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨t₄, ht₄, w₄, qt₄, hr₄⟩ := hstep
          have ht₄' : t₄ ≤ 140 * (S * S) := le_trans ht₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hS_eq hS_eq))
          refine ⟨t₁ + (1 + (t₃ + t₄)), ?_, w₄, qt₄, ?_⟩
          · have hsum : t₁ + (1 + (t₃ + t₄)) ≤ 150 * (S * S) := by omega
            exact le_trans hsum hge150
          · rchain [hr₁, s2, hr₃, hr₄]
      | some rem_x' =>
          rw [hchk] at hstep
          simp only [checkGates, hchk]
          have hrem_le := checkGateStep_rem_le hchk
          obtain ⟨t₄, ht₄, ls₄, w₄, qt₄, hr₄, hls₄, hqt₄, htw₄⟩ := hstep
          have ht₄' : t₄ ≤ 140 * (S * S) := le_trans ht₄ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hS_eq hS_eq))
          obtain ⟨t₅, ht₅, wf, qtf, hr₅⟩ :=
            gateLoop_spec A vc z hz gt' (gd ++ [b_k]) rem_x' ls₄ w₄ qt₄ hls₄ hqt₄ htw₄
          have hS'_le : gateSize rem_x' z (gd ++ [b_k]) gt'.length ≤ S := by
            dsimp only [S, gateSize]; simp; omega
          have ht₅' : t₅ ≤ (gt'.length + 1) * (150 * (S * S)) :=
            le_trans ht₅ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hS'_le hS'_le)))
          refine ⟨t₁ + (1 + (t₃ + (t₄ + t₅))), ?_, wf, qtf, ?_⟩
          · dsimp only [S] at hexp150 hpre_le ht₄' ht₅'
            rw [hexp150]; omega
          · rchain [hr₁, s2, hr₃, hr₄, hr₅]

private def ValidWitnessPair (A : Word → Bool) (x w : Word) : Prop :=
  ∃ (c : Circuit) (z gvals : Word),
    OracleCircuit.parse x = some c ∧
    w = [false] ++ z ++ [false, false] ++ gvals ∧
    LocalValid A c z gvals = true

private theorem extractZ_eq_some_iff {vc : Nat} {w₁ z gvals : Word} :
    extractZ vc w₁ = some (z, gvals) ↔
      z.length = vc ∧ w₁ = z ++ [false, false] ++ gvals := by
  unfold extractZ
  constructor
  · intro h
    split at h
    next hle =>
      cases hdrop : w₁.drop vc with
      | nil => simp [hdrop] at h
      | cons b₁ ds =>
          cases b₁ with
          | true => simp [hdrop] at h
          | false =>
              cases ds with
              | nil => simp [hdrop] at h
              | cons b₂ gs =>
                  cases b₂ with
                  | true => simp [hdrop] at h
                  | false =>
                      simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      refine ⟨by simp [Nat.min_eq_left hle], ?_⟩
                      have htd := (List.take_append_drop vc w₁).symm
                      rw [hdrop] at htd
                      simpa [List.append_assoc] using htd
    next => simp at h
  · rintro ⟨rfl, rfl⟩
    simp

/-- End-to-end correctness and cubic step bound for `satVerifierProg`: on every oracle
`A` and input pair `(x, w)`, `satVerifierProg` halts within
`1500 * ((pairWord x w).length + 1) ^ 3` steps and accepts if and only if
`ValidWitnessPair A x w` holds. -/
theorem satVerifierProg_decides (A : Word → Bool) (x w : Word) :
    ∃ b : Bool,
      OracleTapeMachine.evaluate satVerifierProg A (pairWord x w)
        (1500 * ((pairWord x w).length + 1) ^ 3) = some b ∧
      (b = true ↔ ValidWitnessPair A x w) := by
  let inp := pairWord x w
  set N := inp.length + 1
  let T := 1500 * N ^ 3
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNN : N ≤ N * N := Nat.le_mul_of_pos_right N hN1
  have hNNN : N * N ≤ N ^ 3 := by
    rw [show N ^ 3 = (N * N) * N by ring]
    exact Nat.le_mul_of_pos_right _ hN1
  have hN_le_N3 : N ≤ N ^ 3 := le_trans hNN hNNN
  have h1_le_N3 : 1 ≤ N ^ 3 := le_trans hN1 hN_le_N3
  have hx_lt : x.length < N := by dsimp only [N, inp]; simp; omega
  have hw_lt : w.length < N := by dsimp only [N, inp]; simp; omega
  have hinp_lt : inp.length < N := by dsimp only [N]; omega
  have rej_done : ∀ {t : Nat} {wr qtr : Tape},
      t ≤ 1499 * N ^ 3 →
      run satVerifierProg A t (initial inp) = (6, (wr, qtr)) →
      ¬ValidWitnessPair A x w →
      ∃ b : Bool, OracleTapeMachine.evaluate satVerifierProg A inp T = some b ∧
        (b = true ↔ ValidWitnessPair A x w) := by
    intro t wr qtr ht hr hnvp
    obtain ⟨tf, htf, sf, hrsf, hhalt⟩ := rej_halts A hr
    have htf_T : tf ≤ T := by dsimp only [T]; omega
    exact ⟨false, eval_of_halts_within htf_T hrsf hhalt, by simp [hnvp]⟩
  -- Step 0: initPadBlk 0 8
  have hinit := sp 0 0 (initPadBlk 0 8)
  obtain ⟨t₀, ht₀, w₀, hr₀, htw₀⟩ := initPadBlk_spec A hinit (by simp) inp
  -- Phase 0: readUnaryBlk 8 13 6, splitAtUnaryBlk 13 16 6, rewindKBlk 1 16 19
  have hru0 := sp 3 8 (readUnaryBlk 8 13 6)
  have hsp0 := sp 4 13 (splitAtUnaryBlk 13 16 6)
  have hrew0 := sp 5 16 (rewindKBlk 1 16 19)
  have hp0 : parseUnary inp = some (x.length, x ++ w) := by
    simp [inp, pairWord, List.append_assoc]
  have hru0_res := readUnaryBlk_spec A hru0 (by simp) (by simp) inp [] [] w₀ blank
    blankList_nil (by simpa using htw₀) blankTape_initial
  rw [hp0] at hru0_res
  obtain ⟨t₁, ht₁, ls₁, w₁, qt₁, hr₁, hls₁, htw₁, hqt₁⟩ := hru0_res
  have hsp0_res := splitAtUnaryBlk_spec A hsp0 (by simp) (by simp) x w ls₁ w₁ qt₁
    (by simpa using htw₁) hqt₁
  rcases w with _ | ⟨bw₀, w_tail⟩
  · obtain ⟨t₂, ht₂, wr, qtr, hr₂⟩ := hsp0_res
    apply rej_done (t := t₀ + (t₁ + t₂)) (by omega)
      (by rw [initial, run_add_steps, hr₀, run_add_steps, hr₁, hr₂])
    rintro ⟨_, z, gvals, _, hw_eq, _⟩; simp at hw_eq
  · cases bw₀ with
    | true =>
        obtain ⟨t₂, ht₂, wr, qtr, hr₂⟩ := hsp0_res
        apply rej_done (t := t₀ + (t₁ + t₂)) (by omega)
          (by rw [initial, run_add_steps, hr₀, run_add_steps, hr₁, hr₂])
        rintro ⟨_, z, gvals, _, hw_eq, _⟩; simp at hw_eq
    | false =>
        obtain ⟨t₂, ht₂, w₂, qt₂, hr₂, htw₂, hqt₂⟩ := hsp0_res
        obtain ⟨t₃, ht₃, w₃, hr₃, htw₃⟩ :=
          rewindKBlk_spec [x] A hrew0 (by simp) ls₁ (w_tail.map some ++ [none]) w₂ qt₂ htw₂
        let tP0 := t₀ + (t₁ + (t₂ + t₃))
        have hrP0 : run satVerifierProg A tP0 (initial inp) = (19, (w₃, qt₂)) := by
          dsimp only [tP0]
          rw [initial, run_add_steps, hr₀, run_add_steps, hr₁, run_add_steps, hr₂, hr₃]
        have htP0 : tP0 ≤ 25 * N := by simp [sumLengths] at ht₃; dsimp only [tP0]; omega
        -- Phase 1a: `vc` & `splitZBlk`
        have hru1a := sp 6 19 (readUnaryBlk 19 24 6)
        have hsk1a := sp 7 24 (skipKBlk 1 24 25)
        have hspZ := sp 8 25 (splitZBlk 25 30 6)
        have hrew1a := sp 9 30 (rewindKBlk 3 30 37)
        have hru1a_res := readUnaryBlk_spec A hru1a (by simp) (by simp) x ls₁
          (w_tail.map some ++ [none]) w₃ qt₂ hls₁ (by simpa [fwdChain] using htw₃) hqt₂
        cases hp_vc : parseUnary x with
        | none =>
            rw [hp_vc] at hru1a_res
            obtain ⟨ta, hta, wr, qtr, hra⟩ := hru1a_res
            apply rej_done (t := tP0 + ta) (by omega) (by rchain [hrP0, hra])
            rintro ⟨c, _, _, hpx, _, _⟩
            unfold OracleCircuit.parse parseRaw at hpx
            simp [hp_vc] at hpx
        | some pvc =>
            rcases pvc with ⟨vc, x₁⟩
            rw [hp_vc] at hru1a_res
            have hvc_len := parseUnary_length_gt hp_vc
            obtain ⟨ta, hta, ls_a, wa, qta, hra, hls_a, htwa, hqta⟩ := hru1a_res
            obtain ⟨tb, htb, wb, hrb, htwb⟩ :=
              skipKBlk_spec [x₁] A hsk1a (by simp) (by simp) [] ls_a (w_tail.map some ++ [none]) wa qta
                (by simpa [fwdChain, revChain] using htwa)
            have hspZ_res := splitZBlk_spec A hspZ (by simp) (by simp) vc w_tail [] [x₁] ls_a wb qta
              (by simpa using htwb) hqta
            cases hexZ : extractZ vc w_tail with
            | none =>
                rw [hexZ] at hspZ_res
                obtain ⟨tc, htc, wr, qtr, hrc⟩ := hspZ_res
                apply rej_done (t := tP0 + (ta + (tb + tc)))
                  (by simp [sumLengths] at htb; omega)
                  (by rchain [hrP0, hra, hrb, hrc])
                rintro ⟨c, z, gvals, hpx, hw_eq, hlv⟩
                have hc_vc : c.varCount = vc := by
                  rw [parse_sound x c hpx, OracleCircuit.encode] at hp_vc
                  simp only [List.append_assoc, parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp_vc
                  exact hp_vc.1
                have hz_len : z.length = vc := hc_vc ▸ ((localValid_iff A c z gvals).mp hlv).1
                have hw_tail : w_tail = z ++ [false, false] ++ gvals := by
                  simpa [List.append_assoc] using hw_eq
                have hsome := extractZ_eq_some_iff.mpr ⟨hz_len, hw_tail⟩
                rw [hexZ] at hsome; cases hsome
            | some pzg =>
                rcases pzg with ⟨z, gvals⟩
                rw [hexZ] at hspZ_res
                obtain ⟨hz_len, hw_tail⟩ := extractZ_eq_some_iff.mp hexZ
                have hzg_lt : z.length + gvals.length + 3 ≤ w_tail.length + 1 := by
                  rw [hw_tail]; simp; omega
                obtain ⟨tc, htc, wc, qtc, hrc, htwc, hqtc⟩ := hspZ_res
                obtain ⟨td, htd, wd, hrd, htwd⟩ :=
                  rewindKBlk_spec [[], z, x₁] A hrew1a (by simp) ls_a (gvals.map some ++ [none]) wc qtc
                    (by simpa using htwc)
                let tP1a := tP0 + (ta + (tb + (tc + td)))
                have hrP1a : run satVerifierProg A tP1a (initial inp) = (37, (wd, qtc)) := by
                  dsimp only [tP1a]
                  rchain [hrP0, hra, hrb, hrc, hrd]
                have htP1a : tP1a ≤ 45 * N := by simp [sumLengths] at htb htd; dsimp only [tP1a]; omega
                -- Phase 1b: `G` & `matchLenBlk`
                have hru1b := sp 10 37 (readUnaryBlk 37 42 6)
                have hsk1b := sp 11 42 (skipKBlk 3 42 45)
                have hml1b := sp 12 45 (matchLenBlk 45 48 6)
                have hj48 := sp 13 48 [jumpRow 49 1]
                have hrew1b := sp 14 49 (rewindKBlk 4 49 58)
                have hru1b_res := readUnaryBlk_spec A hru1b (by simp) (by simp) x₁ ls_a
                  (fwdChain [z, [], gvals] []) wd qtc hls_a (by simpa [fwdChain] using htwd) hqtc
                cases hp_G : parseUnary x₁ with
                | none =>
                    rw [hp_G] at hru1b_res
                    obtain ⟨te, hte, wr, qtr, hre⟩ := hru1b_res
                    apply rej_done (t := tP1a + te) (by omega) (by rchain [hrP1a, hre])
                    rintro ⟨c, _, _, hpx, _, _⟩
                    unfold OracleCircuit.parse parseRaw at hpx
                    simp [hp_vc, hp_G] at hpx
                | some pG =>
                    rcases pG with ⟨G, x₂⟩
                    rw [hp_G] at hru1b_res
                    have hG_len := parseUnary_length_gt hp_G
                    obtain ⟨te, hte, ls_e, we, qte, hre, hls_e, htwe, hqte⟩ := hru1b_res
                    obtain ⟨tf, htf, wf, hrf, htwf⟩ :=
                      skipKBlk_spec [x₂, z, []] A hsk1b (by simp) (by simp) [] ls_e
                        (gvals.map some ++ [none]) we qte (by simpa [fwdChain, revChain] using htwe)
                    have hml_res := matchLenBlk_spec A hml1b (by simp) (by simp) G gvals
                      (none :: revChain [[], z, x₂] ls_e) [] wf qte (by simpa using htwf) hqte
                    by_cases hg_len : gvals.length = G
                    · simp only [hg_len, ↓reduceIte] at hml_res
                      obtain ⟨tg, htg, wg, qtg, hrg, htwg, hqtg⟩ := hml_res
                      have sj48 : run satVerifierProg A 1 (48, (wg, qtg)) = (49, (bmL wg, qtg)) :=
                        subprog_work_jump 0 1 A hj48 rfl (dt rfl) rfl (by simp) (dt rfl) rfl
                      have htw_j48 : TapeAt (revChain [gvals, [], z, x₂] ls_e) [none] (bmL wg) :=
                        tapeAt_left_cons (by simpa [revChain] using htwg)
                      obtain ⟨th, hth, wh, hrh, htwh⟩ :=
                        rewindKBlk_spec [gvals, [], z, x₂] A hrew1b (by simp) ls_e [] (bmL wg) qtg htw_j48
                      let tP1b := tP1a + (te + (tf + (tg + (1 + th))))
                      have hrP1b : run satVerifierProg A tP1b (initial inp) = (58, (wh, qtg)) := by
                        dsimp only [tP1b]
                        rchain [hrP1a, hre, hrf, hrg, sj48, hrh]
                      have htP1b : tP1b ≤ 70 * N := by simp [sumLengths] at htf hth; dsimp only [tP1b]; omega
                      -- Phase 1c: `out` & `indexBlk`
                      have hru1c := sp 15 58 (readUnaryBlk 58 63 6)
                      have hsk1c := sp 16 63 (skipKBlk 3 63 66)
                      have hidx1c := sp 17 66 (indexBlk 66 6 71 6)
                      have hrew1c := sp 18 71 (rewindKBlk 4 71 80)
                      have hru1c_res := readUnaryBlk_spec A hru1c (by simp) (by simp) x₂ ls_e
                        (fwdChain [z, [], gvals] []) wh qtg hls_e (by simpa [fwdChain] using htwh) hqtg
                      cases hp_out : parseUnary x₂ with
                      | none =>
                          rw [hp_out] at hru1c_res
                          obtain ⟨ti, hti, wr, qtr, hri⟩ := hru1c_res
                          apply rej_done (t := tP1b + ti) (by omega) (by rchain [hrP1b, hri])
                          rintro ⟨c, _, _, hpx, _, _⟩
                          unfold OracleCircuit.parse parseRaw at hpx
                          simp [hp_vc, hp_G, hp_out] at hpx
                      | some pout =>
                          rcases pout with ⟨out, x₃⟩
                          rw [hp_out] at hru1c_res
                          have hout_len := parseUnary_length_gt hp_out
                          obtain ⟨ti, hti, ls_i, wi, qti, hri, hls_i, htwi, hqti⟩ := hru1c_res
                          obtain ⟨tj, htj, wj, hrj, htwj⟩ :=
                            skipKBlk_spec [x₃, z, []] A hsk1c (by simp) (by simp) [] ls_i
                              (gvals.map some ++ [none]) wi qti (by simpa [fwdChain, revChain] using htwi)
                          have hidx_out := indexBlk_spec A hidx1c (by simp) (by simp) (by simp) out gvals
                            (none :: revChain [[], z, x₃] ls_i) [] wj qti (by simpa using htwj) hqti
                          have hhdr : ∀ c : Circuit, OracleCircuit.parse x = some c →
                              c.varCount = vc ∧ c.gates.length = G ∧ c.output = out ∧ encodeGates c.gates = x₃ := by
                            intro c hpx
                            have hpe := parse_sound x c hpx
                            rw [hpe, OracleCircuit.encode] at hp_vc
                            simp only [List.append_assoc, parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp_vc
                            obtain ⟨h1, hx1⟩ := hp_vc; rw [← hx1] at hp_G
                            simp only [parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp_G
                            obtain ⟨h2, hx2⟩ := hp_G; rw [← hx2] at hp_out
                            simp only [parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp_out
                            exact ⟨h1, h2, hp_out.1, hp_out.2⟩
                          by_cases hout_lt : out < gvals.length
                          · simp only [hout_lt, ↓reduceDIte] at hidx_out
                            obtain ⟨tk, htk, wk, qtk, hrk, htwk, hqtk⟩ := hidx_out
                            cases hbout : gvals[out] with
                            | false =>
                                simp only [hbout, Bool.false_eq_true, ↓reduceIte] at hrk
                                apply rej_done (t := tP1b + (ti + (tj + tk)))
                                  (by simp [sumLengths] at htj; omega)
                                  (by rchain [hrP1b, hri, hrj, hrk])
                                rintro ⟨c, z', gvals', hpx, hw_eq, hlv⟩
                                obtain ⟨rfl, _, rfl, _⟩ := hhdr c hpx
                                have hz'_len : z'.length = c.varCount := ((localValid_iff A c z' gvals').mp hlv).1
                                have hw_tail' : w_tail = z' ++ [false, false] ++ gvals' := by simpa [List.append_assoc] using hw_eq
                                obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj ((extractZ_eq_some_iff.mpr ⟨hz'_len, hw_tail'⟩).symm.trans hexZ))
                                unfold LocalValid at hlv
                                simp [OracleCircuit.lookup, List.getElem?_eq_getElem hout_lt, hbout] at hlv
                            | true =>
                                simp only [hbout, ↓reduceIte] at hrk
                                obtain ⟨tl, htl, wl, hrl, htwl⟩ :=
                                  rewindKBlk_spec [gvals, [], z, x₃] A hrew1c (by simp) ls_i [] wk qtk
                                    (by simpa [revChain] using htwk)
                                let tP1 := tP1b + (ti + (tj + (tk + tl)))
                                have hrP1 : run satVerifierProg A tP1 (initial inp) = (80, (wl, qtk)) := by
                                  dsimp only [tP1]
                                  rchain [hrP1b, hri, hrj, hrk, hrl]
                                have htP1 : tP1 ≤ 95 * N := by simp [sumLengths] at htj htl; dsimp only [tP1]; omega
                                -- Phase 2: `gateLoop_spec`
                                obtain ⟨tm, htm, wm, qtm, hrm⟩ :=
                                  gateLoop_spec A vc z hz_len gvals [] x₃ ls_i wl qtk hls_i hqtk
                                    (by simpa [fwdChain] using htwl)
                                have hS_le : gateSize x₃ z [] gvals.length ≤ 3 * N := by
                                  simp [gateSize]; omega
                                have htm_le : tm ≤ 1350 * N ^ 3 := by
                                  have hSS_le : gateSize x₃ z [] gvals.length * gateSize x₃ z [] gvals.length ≤ (3 * N) * (3 * N) :=
                                    Nat.mul_le_mul hS_le hS_le
                                  have h150 : 150 * (gateSize x₃ z [] gvals.length * gateSize x₃ z [] gvals.length) ≤ 1350 * (N * N) := by
                                    have : 150 * ((3 * N) * (3 * N)) = 1350 * (N * N) := by ring
                                    omega
                                  have hgN : gvals.length + 1 ≤ N := by omega
                                  have hmul := Nat.mul_le_mul hgN h150
                                  have hN3_eq : N * (1350 * (N * N)) = 1350 * N ^ 3 := by ring
                                  omega
                                cases hcg : checkGates A vc z [] gvals x₃ with
                                | true =>
                                    simp only [hcg, ↓reduceIte] at hrm
                                    obtain ⟨tf_acc, htf_acc, sf, hrsf, hhalt⟩ :=
                                      acc_halts A (by rchain [hrP1, hrm])
                                    have htf_T : tf_acc ≤ T := by dsimp only [T]; omega
                                    refine ⟨true, eval_of_halts_within htf_T hrsf hhalt, ?_⟩
                                    simp only [true_iff]
                                    obtain ⟨gs, hpgs, hall⟩ := (checkGates_iff A vc z gvals [] x₃).mp hcg
                                    have hgs_len : gs.length = gvals.length :=
                                      (parseGates_sound _ _ _ _ hpgs).1
                                    let c : Circuit := ⟨vc, gs, out⟩
                                    have hwf : c.WellFormed := by
                                      refine ⟨by dsimp [c]; omega, fun ⟨i, hi⟩ => ?_⟩
                                      simpa [c] using (hall i hi).1
                                    have hx_enc : x = OracleCircuit.encode c := by
                                      obtain ⟨_, hx3_eq⟩ := parseGates_sound _ _ _ _ hpgs
                                      rw [parseUnary_sound x vc x₁ hp_vc,
                                        parseUnary_sound x₁ G x₂ hp_G,
                                        parseUnary_sound x₂ out x₃ hp_out, hx3_eq]
                                      simp [OracleCircuit.encode, c, hgs_len, hg_len, List.append_assoc]
                                    have hparse_c : OracleCircuit.parse x = some c :=
                                      hx_enc ▸ OracleCircuit.parse_encode c hwf
                                    have hlv : LocalValid A c z gvals = true := by
                                      unfold LocalValid
                                      simp only [c, hz_len, hgs_len, beq_self_eq_true, Bool.true_and,
                                        OracleCircuit.lookup, List.getElem?_eq_getElem hout_lt, Option.getD_some,
                                        hbout, List.all_eq_true, List.mem_range]
                                      intro i hi
                                      have hi' : i < gs.length := hgs_len ▸ hi
                                      have hstep := (hall i hi').2
                                      have hlk : gvals[i] = Gate.eval A z (gvals.take i) gs[i] := by
                                        simp only [List.nil_append, List.length_nil, Nat.zero_add,
                                          OracleCircuit.lookup, List.getElem?_eq_getElem hi, Option.getD_some] at hstep
                                        exact hstep
                                      simp only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi,
                                        Option.getD_some, hlk, beq_self_eq_true]
                                    exact ⟨c, z, gvals, hparse_c,
                                      by simp [hw_tail, List.append_assoc], hlv⟩
                                | false =>
                                    simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hrm
                                    apply rej_done (t := tP1 + tm) (by omega)
                                      (by rchain [hrP1, hrm])
                                    rintro ⟨c, z', gvals', hpx, hw_eq, hlv⟩
                                    have hwf := parse_wellFormed x c hpx
                                    obtain ⟨rfl, rfl, rfl, rfl⟩ := hhdr c hpx
                                    have hz'_len : z'.length = c.varCount := ((localValid_iff A c z' gvals').mp hlv).1
                                    have hw_tail' : w_tail = z' ++ [false, false] ++ gvals' := by
                                      simpa [List.append_assoc] using hw_eq
                                    have hzg_eq := Option.some.inj ((extractZ_eq_some_iff.mpr ⟨hz'_len, hw_tail'⟩).symm.trans hexZ)
                                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzg_eq
                                    have hcg_true : checkGates A c.varCount z' [] gvals' (encodeGates c.gates) = true := by
                                      apply (checkGates_iff A c.varCount z' gvals' [] (encodeGates c.gates)).mpr
                                      refine ⟨c.gates, ?_, fun j hj => ⟨by simpa using hwf.2 ⟨j, hj⟩, ?_⟩⟩
                                      · simpa [hg_len] using parseGates_append c.gates []
                                      · unfold LocalValid at hlv
                                        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hlv
                                        have hj_step := hlv.2 j hj
                                        simpa [List.getElem?_eq_getElem hj] using hj_step
                                    rw [hcg] at hcg_true; cases hcg_true
                          · simp only [hout_lt, ↓reduceDIte] at hidx_out
                            obtain ⟨tk, htk, wr, qtr, hrk⟩ := hidx_out
                            apply rej_done (t := tP1b + (ti + (tj + tk)))
                              (by simp [sumLengths] at htj; omega)
                              (by rchain [hrP1b, hri, hrj, hrk])
                            rintro ⟨c, _, _, hpx, _, _⟩
                            have hwf := parse_wellFormed x c hpx
                            obtain ⟨_, hG_eq, hout_eq, _⟩ := hhdr c hpx
                            exact hout_lt (by rw [hg_len, ← hG_eq, ← hout_eq]; exact hwf.1)
                    · simp only [hg_len, ↓reduceIte] at hml_res
                      obtain ⟨tg, htg, wr, qtr, hrg⟩ := hml_res
                      apply rej_done (t := tP1a + (te + (tf + tg)))
                        (by simp [sumLengths] at htf; omega)
                        (by rchain [hrP1a, hre, hrf, hrg])
                      rintro ⟨c, z', gvals', hpx, hw_eq, hlv⟩
                      have hx_enc := parse_sound x c hpx
                      rw [hx_enc, OracleCircuit.encode] at hp_vc
                      simp only [List.append_assoc, parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp_vc
                      obtain ⟨hvc_eq, hx1_eq⟩ := hp_vc
                      rw [← hx1_eq] at hp_G
                      simp only [parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hp_G
                      obtain ⟨hG_eq, _⟩ := hp_G
                      obtain ⟨hz'_len, hgvals'_eq, _⟩ := (localValid_iff A c z' gvals').mp hlv
                      have hw_tail' : w_tail = z' ++ [false, false] ++ gvals' := by
                        simpa [List.append_assoc] using hw_eq
                      have hzg_eq := Option.some.inj ((extractZ_eq_some_iff.mpr ⟨hvc_eq ▸ hz'_len, hw_tail'⟩).symm.trans hexZ)
                      obtain ⟨_, rfl⟩ := Prod.mk.inj hzg_eq
                      exact hg_len (by simp [hgvals'_eq, evalGates_length_acc, hG_eq])

/-- Unconditional membership of `satBool A` (`OracleCircuit.Sat A`) in `NP^A`
for every oracle `A : Word → Bool`. -/
theorem inNPA_satBool (A : Word → Bool) : InNPA A (satBool A) := by
  refine ⟨satVerifierCode, 1500, 3, 4, 1, fun x => ?_⟩
  rw [satBool_iff_sat, sat_iff_exists_gateWitness]
  constructor
  · rintro ⟨c, hpx, z, gvals, hlv⟩
    let w := [false] ++ z ++ [false, false] ++ gvals
    have hx_enc := parse_sound x c hpx
    obtain ⟨hz_len, hg_eq, _⟩ := (localValid_iff A c z gvals).mp hlv
    have hg_len : gvals.length = c.gates.length := by
      simp [hg_eq, evalGates_length_acc]
    have hx_ge : c.varCount + c.gates.length + 3 ≤ x.length := by
      rw [hx_enc, OracleCircuit.encode]
      simp [unary_length]; omega
    have hw_le : w.length ≤ 4 * (x.length + 1) ^ 1 := by
      dsimp only [w]; simp [hz_len, hg_len]; omega
    obtain ⟨b, heval, hb_iff⟩ := satVerifierProg_decides A x w
    have hb_true : b = true := hb_iff.mpr ⟨c, z, gvals, hpx, rfl, hlv⟩
    subst hb_true
    refine ⟨w, hw_le, ?_⟩
    simpa [evalCode, satVerifierCode] using heval
  · rintro ⟨w, _, heval⟩
    obtain ⟨b, hdec, hb_iff⟩ := satVerifierProg_decides A x w
    have heval' : OracleTapeMachine.evaluate satVerifierProg A (pairWord x w)
        (1500 * ((pairWord x w).length + 1) ^ 3) = some true := by
      simpa [evalCode, satVerifierCode] using heval
    have hb_true : b = true := Option.some.inj (hdec.symm.trans heval')
    obtain ⟨c, z, gvals, hpx, _, hlv⟩ := hb_iff.mp hb_true
    exact ⟨c, hpx, z, gvals, hlv⟩

/-! ## Section 3: `NP^A`-Completeness, Transducer Composition, and Class-Level Non-Uniformity -/

/-- Unconditional `NP^A`-completeness of `satBool A` under `PolyCircuitReduces`
for every oracle `A : Word → Bool`. -/
theorem satBool_npa_complete (A : Word → Bool) :
    InNPA A (satBool A) ∧ ∀ L : Word → Bool, InNPA A L → PolyCircuitReduces A L :=
  ⟨inNPA_satBool A, fun _ h => inNPA_imp_polyCircuitReduces h⟩

/-- Equivalence between `InPA A (satBool A)` and `CircuitClosureCollapse.CollapsingOracle A`. -/
theorem inPA_satBool_iff_collapsingOracle (A : Word → Bool) :
    InPA A (satBool A) ↔ CollapsingOracle A := by
  unfold InPA CollapsingOracle
  refine exists_congr fun e => exists_congr fun c => exists_congr fun k =>
    forall_congr' fun x => exists_congr fun b => and_congr_right fun _ => ?_
  rw [← satBool_iff_sat]
  cases b <;> cases satBool A x <;> decide

/-- Physical 2-tape `OracleTapeMachine` transducer composition property (discharged
unconditionally in `PNP.OraclePhysicalTransducer`): any polynomial-time
`OracleCircuit.Sat A` solver `(e_sat, c_sat, k_sat)` composes with
`compileOracleVerifier e_V c_V k_V c_w k_w` into a physical `OracleTapeMachine`
`(e_L, c_L, k_L)` deciding the verifier's language relative to any oracle `A`. -/
def HasOracleTableauTransducer : Prop :=
  ∀ e_V c_V k_V c_w k_w e_sat c_sat k_sat : Nat,
    ∃ e_L c_L k_L : Nat,
      ∀ (A : Word → Bool),
        (∀ y : Word, ∃ b : Bool,
          evalCode e_sat A y (c_sat * (y.length + 1) ^ k_sat) = some b ∧
          (b = true ↔ OracleCircuit.Sat A y)) →
        ∀ x : Word, ∃ b : Bool,
          evalCode e_L A x (c_L * (x.length + 1) ^ k_L) = some b ∧
          (b = true ↔ ∃ w : Word,
            w.length ≤ c_w * (x.length + 1) ^ k_w ∧
            evalCode e_V A (pairWord x w) (c_V * ((pairWord x w).length + 1) ^ k_V) = some true)

/-- Pointwise simulation constructor for `HasOracleTableauTransducer`, reducing the
class-level composition property to pointwise agreement on compiled verifier circuits. -/
theorem hasOracleTableauTransducer_of_pointwise
    (h : ∀ e_V c_V k_V c_w k_w e_sat c_sat k_sat : Nat,
      ∃ e_L c_L k_L : Nat, ∀ (A : Word → Bool) (x : Word) (b : Bool),
        evalCode e_sat A (OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x))
          (c_sat * ((OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x)).length + 1) ^ k_sat) =
            some b →
        evalCode e_L A x (c_L * (x.length + 1) ^ k_L) = some b) :
    HasOracleTableauTransducer := by
  intro e_V c_V k_V c_w k_w e_sat c_sat k_sat
  obtain ⟨e_L, c_L, k_L, hsim⟩ := h e_V c_V k_V c_w k_w e_sat c_sat k_sat
  refine ⟨e_L, c_L, k_L, fun A hsat x => ?_⟩
  obtain ⟨b, heval, hb_iff⟩ := hsat (OracleCircuit.encode (compileOracleVerifier e_V c_V k_V c_w k_w x))
  exact ⟨b, hsim A x b heval, hb_iff.trans (compileOracleVerifier_sat_iff e_V c_V k_V c_w k_w A x)⟩

/-- Under `HasOracleTableauTransducer`, `satBool A ∈ P^A` iff `NP^A ⊆ P^A`. -/
theorem inPA_satBool_iff_collapse (htrans : HasOracleTableauTransducer) (A : Word → Bool) :
    InPA A (satBool A) ↔ (∀ L : Word → Bool, InNPA A L → InPA A L) := by
  constructor
  · intro hPA L hNP
    obtain ⟨e_sat, c_sat, k_sat, hsat⟩ := (inPA_satBool_iff_collapsingOracle A).mp hPA
    obtain ⟨e_V, c_V, k_V, c_w, k_w, hV⟩ := hNP
    obtain ⟨e_L, c_L, k_L, hdec⟩ := htrans e_V c_V k_V c_w k_w e_sat c_sat k_sat
    refine ⟨e_L, c_L, k_L, fun x => ?_⟩
    obtain ⟨b, heval, hb_iff⟩ := hdec A hsat x
    refine ⟨b, heval, ?_⟩
    exact Bool.eq_iff_iff.mpr (hb_iff.trans (hV x).symm)
  · intro hcol
    exact hcol (satBool A) (inNPA_satBool A)

/-- Class-level non-uniformity: under `HasOracleTableauTransducer`, no single oracle
machine `e` decides `OracleCircuit.Sat A` across all class-collapsing oracles `A`
(`∀ L, InNPA A L → InPA A L`), even if the polynomial clock `(c, k)` depends arbitrarily on `A`. -/
theorem no_uniform_class_collapsing_solver (htrans : HasOracleTableauTransducer) :
    ¬ ∃ e : Nat, ∀ A : Word → Bool, (∀ L : Word → Bool, InNPA A L → InPA A L) →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleCircuit.Sat A x) := by
  rintro ⟨e, he⟩
  refine no_uniform_collapsing_solver ⟨e, fun A hcol => he A ?_⟩
  exact (inPA_satBool_iff_collapse htrans A).mp ((inPA_satBool_iff_collapsingOracle A).mpr hcol)

/-! ## Section 4: First-Order Arithmetic Oracle Certificates -/

section ArithmeticCertificates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticOracleCore
open PNP.WordNormalization PNP.HFSWordTable PNP.FiniteComprehension
open PNP.LanguageTransport PNP.WordCertificates
open PNP.BoundedTranslation PNP.ConstructivePrenex PNP.ExistentialClockErasure

/-! ### Section 4.1: Halt Persistence and Output Uniqueness on `ArithmeticOracleCore` -/

section HaltPersistence
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
section IteH
variable {α : Type*} {r a b c a1 a2 a3 a4 a5 a6 a7 : α} {P p1 p2 p3 p4 p5 p6 p7 : Prop}
private theorem ite_iff [Decidable P] : ((P ∧ r = a) ∨ (¬P ∧ r = b)) ↔ r = if P then a else b := by by_cases h : P <;> simp [h]
private theorem ite2_iff [Decidable (p1 ∧ p2)] : ((p1 ∧ p2 ∧ r = a) ∨ (¬(p1 ∧ p2) ∧ r = b)) ↔ r = if p1 ∧ p2 then a else b := by simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2)
private theorem ite3_iff [Decidable (p1 ∧ p2 ∧ p3)] : ((p1 ∧ p2 ∧ p3 ∧ r = a) ∨ (¬(p1 ∧ p2 ∧ p3) ∧ r = b)) ↔ r = if p1 ∧ p2 ∧ p3 then a else b := by simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2 ∧ p3)
private theorem ite4_iff [Decidable (p1 ∧ p2 ∧ p3 ∧ p4)] : ((p1 ∧ p2 ∧ p3 ∧ p4 ∧ r = a) ∨ (¬(p1 ∧ p2 ∧ p3 ∧ p4) ∧ r = b)) ↔ r = if p1 ∧ p2 ∧ p3 ∧ p4 then a else b := by simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2 ∧ p3 ∧ p4)
private theorem ite7_iff [Decidable (p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7)] :
    ((p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ r = a) ∨ (¬(p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7) ∧ r = b)) ↔
      r = if p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 then a else b := by simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7)
private theorem ite3_branch [Decidable p1] [Decidable p2] : ((p1 ∧ r = a) ∨ (¬p1 ∧ p2 ∧ r = b) ∨ (¬p1 ∧ ¬p2 ∧ r = c)) ↔ r = if p1 then a else if p2 then b else c := by
  by_cases c1 : p1; · simp [c1]
  by_cases c2 : p2 <;> simp [c1, c2]
private theorem ite4_u [Decidable p1] [Decidable p2] [Decidable p3] :
    ((¬p1 ∧ r = a1) ∨ (p1 ∧ ¬p2 ∧ r = a2) ∨ (p1 ∧ p2 ∧ p3 ∧ r = a3) ∨ (p1 ∧ p2 ∧ ¬p3 ∧ r = a4)) ↔
      r = if ¬p1 then a1 else if ¬p2 then a2 else if p3 then a3 else a4 := by by_cases c1 : p1 <;> by_cases c2 : p2 <;> by_cases c3 : p3 <;> simp [c1, c2, c3]
private theorem ite7_tg {tg : V} :
    ((tg = 1 ∧ r = a1) ∨ (tg = 2 ∧ r = a2) ∨ (tg = 3 ∧ r = a3) ∨ (tg = 4 ∧ r = a4) ∨ (tg = 5 ∧ r = a5) ∨ (tg = 6 ∧ r = a6) ∨
      (¬(tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4 ∨ tg = 5 ∨ tg = 6) ∧ r = a7)) ↔
      r = if tg = 1 then a1 else if tg = 2 then a2 else if tg = 3 then a3 else if tg = 4 then a4 else if tg = 5 then a5 else if tg = 6 then a6 else a7 := by
  by_cases c1 : tg = 1; · simp [c1]
  by_cases c2 : tg = 2; · simp [c2]
  by_cases c3 : tg = 3; · simp [c3]
  by_cases c4 : tg = 4; · simp [c4]
  by_cases c5 : tg = 5; · simp [c5]
  by_cases c6 : tg = 6 <;> simp [c1, c2, c3, c4, c5, c6]
end IteH
private theorem ite_lt_two {P : Prop} [Decidable P] {a b : V} (ha : a < 2) (hb : b < 2) :
    (if P then a else b) < 2 := by by_cases h : P <;> simp [h, ha, hb]
private abbrev pM (M : Type) [ORingStructure M] [h : M↓[ℒₒᵣ] ⊧* Peano] : M↓[ℒₒᵣ] ⊧* Peano := h
private abbrev pNS1 [h : Nat↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Nat↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := h
private abbrev pNP [h : Nat↓[ℒₒᵣ] ⊧* Peano] : Nat↓[ℒₒᵣ] ⊧* Peano := h


/-- Whenever a configuration is already halted (`observeOracle e cfg ≠ 0`), its
transition branch mode `oracleBranchMode e cfg` is `0` (no-op). -/
theorem oracleBranchMode_of_observe_ne_zero {e cfg : V} (h : observeOracle e cfg ≠ 0) :
    oracleBranchMode e cfg = 0 := by
  have hobs : lookupOracle e (program cfg) (coefficient (coefficient cfg)) (coefficient (exponent cfg)) ≠ 0 ∧
      exponent (lookupOracle e (program cfg) (coefficient (coefficient cfg)) (coefficient (exponent cfg)) - 1) = 0 := by
    unfold observeOracle at h; dsimp only at h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2.1⟩
    · exact (h rfl).elim
  unfold oracleBranchMode; dsimp only
  simp [hobs.2]

/-- Single-step transitions leave halted configurations fixed: if
`observeOracle e cfg ≠ 0`, then `stepCfgProp O e cfg = cfg`. -/
theorem stepCfgProp_of_observe_ne_zero {O : ArithmeticSemisentence 1} {e cfg : V}
    (h : observeOracle e cfg ≠ 0) : stepCfgProp O e cfg = cfg := by
  classical
  have hm := oracleBranchMode_of_observe_ne_zero h
  have hm2 : oracleBranchMode e cfg ≠ 2 := by rw [hm]; norm_num
  have hm1 : oracleBranchMode e cfg ≠ 1 := by rw [hm]; exact zero_ne_one
  simp [stepCfgProp, stepCfgByAnswer, hm2, hm1]

/-- Two valid oracle execution traces for the same `(O, e, x)` of lengths `s ≤ t`
agree at every time step `u ≤ s` (by `𝚷₁`-induction in `𝗜𝚺₁`). -/
theorem isOracleTrace_prefix_eq {O : ArithmeticSemisentence 1} {e x s t tr₁ tr₂ : V}
    (hst : s ≤ t) (h₁ : IsOracleTrace O e x s tr₁) (h₂ : IsOracleTrace O e x t tr₂) :
    ∀ u, u ≤ s → znth tr₁ u = znth tr₂ u := by
  open Bounding.HierarchySymbol in
  intro u; induction u using ISigma1.pi1_succ_induction
  · exact Definable.imp (DefinableRel.comp (by definability) (.var 0) (.const s))
      (DefinableRel.comp (by definability) (DefinableFunction₂.comp (F := znth) (.const tr₁) (.var 0))
        (DefinableFunction₂.comp (F := znth) (.const tr₂) (.var 0)))
  case zero => intro _; exact h₁.2.2.1.trans h₂.2.2.1.symm
  case succ u ih =>
    intro hu
    have hus : u < s := lt_of_lt_of_le (lt_add_one u) hu
    have hut : u < t := lt_of_lt_of_le hus hst
    rw [h₁.2.2.2 u hus, h₂.2.2.2 u hut, ih (le_of_lt hus)]

/-- Halting outputs persist along longer traces: if a trace of length `s` has halted
(`observeOracle e (znth tr₁ s) ≠ 0`), any trace of length `t ≥ s` for the same `(O, e, x)`
exhibits the identical halting observation at step `t`. -/
theorem isOracleTrace_persistence {O : ArithmeticSemisentence 1} {e x s t tr₁ tr₂ : V}
    (hst : s ≤ t) (h₁ : IsOracleTrace O e x s tr₁) (h₂ : IsOracleTrace O e x t tr₂)
    (hobs : observeOracle e (znth tr₁ s) ≠ 0) :
    observeOracle e (znth tr₂ t) = observeOracle e (znth tr₁ s) := by
  have hzs : znth tr₂ s = znth tr₁ s := (isOracleTrace_prefix_eq hst h₁ h₂ s (le_refl _)).symm
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hst
  suffices ∀ u, u ≤ d → znth tr₂ (s + u) = znth tr₁ s by
    rw [this d (le_refl _)]
  open Bounding.HierarchySymbol in
  intro u; induction u using ISigma1.pi1_succ_induction
  · exact Definable.imp (DefinableRel.comp (by definability) (.var 0) (.const d))
      (DefinableRel.comp (by definability)
        (DefinableFunction₂.comp (F := znth) (.const tr₂) (DefinableFunction₂.comp (F := (· + ·)) (.const s) (.var 0)))
        (.const (znth tr₁ s)))
  case zero => intro _; simpa using hzs
  case succ u ih =>
    intro hu
    have hud : u < d := lt_of_lt_of_le (lt_add_one u) hu
    have hsu : s + u < s + d := by simpa [add_comm] using add_lt_add_left hud s
    rw [← add_assoc, h₂.2.2.2 (s + u) hsu, ih (le_of_lt hud), stepCfgProp_of_observe_ne_zero hobs]

/-- Halting outputs of an oracle machine on `(O, e, x)` are unique across step bounds:
if traces at times `s` and `t` observe `a + 1` and `b + 1` respectively, then `a = b`. -/
theorem isOracleTrace_output_unique {O : ArithmeticSemisentence 1} {e x s t tr₁ tr₂ a b : V}
    (h₁ : IsOracleTrace O e x s tr₁) (h₂ : IsOracleTrace O e x t tr₂)
    (ha : observeOracle e (znth tr₁ s) = a + 1) (hb : observeOracle e (znth tr₂ t) = b + 1) :
    a = b := by
  have hsa : observeOracle e (znth tr₁ s) ≠ 0 := by rw [ha]; simp
  have htb : observeOracle e (znth tr₂ t) ≠ 0 := by rw [hb]; simp
  have heq : observeOracle e (znth tr₁ s) = observeOracle e (znth tr₂ t) := by
    rcases le_total s t with hst | hts
    · exact (isOracleTrace_persistence hst h₁ h₂ hsa).symm
    · exact isOracleTrace_persistence hts h₂ h₁ htb
  exact add_right_cancel (ha.symm.trans (heq.trans hb))

end HaltPersistence

/-- `Peano` proves that once `oracleRunTrace O` observes a halted Boolean code
(`1 ≤ z < 3`) at step `s`, it observes the same code `z` at every later step `t ≥ s`. -/
theorem pa_oracleRunTrace_persistence (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ e x s t z, s ≤ t → !(oracleRunTrace O) z e x s → 1 ≤ z → z < 3 →
      !(oracleRunTrace O) z e x t” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ e x s t z : M, s ≤ t → (oracleRunTrace O).Evalb ![z, e, x, s] →
      1 ≤ z → z < 3 → (oracleRunTrace O).Evalb ![z, e, x, t] by
    simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four, numeral_eq_natCast, -oracleRunTrace_eval] using this
  intro e x s t z hst; simp only [oracleRunTrace_eval]
  rintro ⟨hz3, tr₁, htr₁, rfl⟩ hz1 _
  obtain ⟨tr₂, htr₂⟩ := isOracleTrace_exists O e x t
  have hne : observeOracle e (znth tr₁ s) ≠ 0 := ne_of_gt (lt_of_lt_of_le Arithmetic.zero_lt_one hz1)
  exact ⟨hz3, tr₂, htr₂, (isOracleTrace_persistence hst htr₁ htr₂ hne).symm⟩

/-- `Peano` proves that `oracleRunTrace O` cannot halt with two distinct Boolean
outputs `a, b < 2` at any two step budgets `s` and `t` on the same `(e, x)`. -/
theorem pa_oracleRunTrace_output_unique (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ e x s t a b, !(oracleRunTrace O) (a + 1) e x s →
      !(oracleRunTrace O) (b + 1) e x t → a < 2 → b < 2 → a = b” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ e x s t a b : M, (oracleRunTrace O).Evalb ![a + 1, e, x, s] →
      (oracleRunTrace O).Evalb ![b + 1, e, x, t] → a < 2 → b < 2 → a = b by
    simpa [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_four, numeral_eq_natCast, -oracleRunTrace_eval] using this
  intro e x s t a b; simp only [oracleRunTrace_eval]
  rintro ⟨_, tr₁, htr₁, ha⟩ ⟨_, tr₂, htr₂, hb⟩ _ _
  exact isOracleTrace_output_unique htr₁ htr₂ ha.symm hb.symm

/-! ### Section 4.2: Total `𝚺ᴬ₁` HFS Circuit Parser and Wire Projection -/

private theorem fun_eq_vec_five {α : Type*} (v : Fin 5 → α) :
    v = ![v 0, v 1, v 2, v 3, v 4] := by
  ext ⟨i, hi⟩; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

section HFSCircuitParser
set_option linter.unusedSimpArgs false
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Primitive-recursive `𝚺ᴬ₁` blueprint scanning a unary natural number (`1^v 0`) in
an HFS binary word `y` starting at offset `p0`, carrying state `(status, (count, pos))`. -/
def parseUnaryBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z y p0. ∃ r0, !pairDef r0 0 p0 ∧ !pairDef z 0 r0”
  succ := .mkSigma “u z i y p0. ∃ st r cnt pos l b rDone rFail rNext,
    !pi₁Def st z ∧ !pi₂Def r z ∧ !pi₁Def cnt r ∧ !pi₂Def pos r ∧
    !lhDef l y ∧ !znthDef b y pos ∧
    !pairDef rDone cnt (pos + 1) ∧ !pairDef rFail 0 pos ∧ !pairDef rNext (cnt + 1) (pos + 1) ∧
    ((st ≠ 0 ∧ u = z) ∨
     (st = 0 ∧ ¬pos < l ∧ !pairDef u 2 rFail) ∨
     (st = 0 ∧ pos < l ∧ b = 0 ∧ !pairDef u 1 rDone) ∨
     (st = 0 ∧ pos < l ∧ b ≠ 0 ∧ !pairDef u 0 rNext))”

/-- Single-step transition of the HFS unary scanner: once `status ≠ 0` the state is
frozen; reaching `lh y` sets status `2` (fail), seeing `0` sets status `1` (done) and advances
past the delimiter, and seeing a nonzero bit increments both `count` and `pos`. -/
noncomputable def parseUnaryStep (y z : V) : V :=
  if π₁ z ≠ 0 then z
  else if ¬π₂ (π₂ z) < lh y then ⟪2, ⟪0, π₂ (π₂ z)⟫⟫
  else if znth y (π₂ (π₂ z)) = 0 then ⟪1, ⟪π₁ (π₂ z), π₂ (π₂ z) + 1⟫⟫
  else ⟪0, ⟪π₁ (π₂ z) + 1, π₂ (π₂ z) + 1⟫⟫

/-- Semantic `PR.Construction` realizing `parseUnaryBlueprint` in any model `V ⊧ 𝗜𝚺₁`. -/
noncomputable def parseUnaryConstruction : PR.Construction V parseUnaryBlueprint where
  zero := fun v => ⟪0, ⟪0, v 1⟫⟫
  succ := fun v _ z => parseUnaryStep (v 0) z
  zero_defined := .mk fun _ => by
    unfold parseUnaryBlueprint; eval_sigma; exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
  succ_defined := .mk fun _ => by
    unfold parseUnaryBlueprint parseUnaryStep; eval_sigma
    exact ⟨by unfold_ex_bwd; exact ite4_u.mp (by assumption), by intro hr; intro_ex_eqs; exact ite4_u.mpr hr⟩

/-- `t`-step iteration of the HFS unary scanner on word `y` starting at offset `p0`. -/
noncomputable def parseUnaryIter (y p0 t : V) : V := parseUnaryConstruction.result ![y, p0] t
/-- `𝚺ᴬ₁` defining formula for `parseUnaryIter`. -/
def parseUnaryIterDef : 𝚺ᴬ₁.Semisentence 4 := parseUnaryBlueprint.resultDef

/-- Semantic characterization of `parseUnaryIterDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseUnaryIterDef_eval (z t y p0 : V) :
    parseUnaryIterDef.val.Evalb ![z, t, y, p0] ↔ z = parseUnaryIter y p0 t := by
  simp [parseUnaryIterDef, parseUnaryIter, parseUnaryConstruction.result_defined_iff, Matrix.fun_eq_vec_two]

/-- Total HFS unary parser on word `y` at offset `p0`: runs `parseUnaryIter` for
`lh y` steps and returns `⟪val, nextPos⟫ + 1` on success (`status = 1`), or `0` on failure. -/
noncomputable def parseUnaryHFS (y p0 : V) : V :=
  let r := parseUnaryIter y p0 (lh y)
  if π₁ r = 1 then π₂ r + 1 else 0

/-- `𝚺ᴬ₁` defining formula for `parseUnaryHFS`. -/
def parseUnaryHFSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u y p0. ∃ l r st pay, !lhDef l y ∧ !parseUnaryIterDef r l y p0 ∧ !pi₁Def st r ∧ !pi₂Def pay r ∧
    ((st = 1 ∧ u = pay + 1) ∨ (st ≠ 1 ∧ u = 0))”

/-- Semantic characterization of `parseUnaryHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseUnaryHFSDef_eval (u y p0 : V) :
    parseUnaryHFSDef.val.Evalb ![u, y, p0] ↔ u = parseUnaryHFS y p0 := by
  unfold parseUnaryHFSDef parseUnaryHFS; eval_sigma; simp only [parseUnaryIterDef_eval]
  exact ⟨by unfold_ex_bwd; exact ite_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite_iff.mpr hr⟩

instance parseUnaryHFS_defined : 𝚺ᴬ₁-Function₂[V] parseUnaryHFS via parseUnaryHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact parseUnaryHFSDef_eval _ _ _
instance parseUnaryHFS_definable : 𝚺ᴬ₁-Function₂[V] parseUnaryHFS := parseUnaryHFS_defined.to_definable

/-- Primitive-recursive `𝚺ᴬ₁` blueprint parsing `m` consecutive unary-encoded natural
fields from word `y` starting at `p0`, accumulating an HFS sequence of parsed values. -/
def parseFieldsBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z y p0. ∃ r0, !pairDef r0 0 p0 ∧ z = r0 + 1”
  succ := .mkSigma “u z i y p0. ∃ zm us pos ur urm v npos us' r',
    !subDef zm z 1 ∧ !pi₁Def us zm ∧ !pi₂Def pos zm ∧
    !parseUnaryHFSDef ur y pos ∧ !subDef urm ur 1 ∧ !pi₁Def v urm ∧ !pi₂Def npos urm ∧
    !seqConsDef us' us v ∧ !pairDef r' us' npos ∧
    ((z = 0 ∧ u = 0) ∨ (z ≠ 0 ∧ ur = 0 ∧ u = 0) ∨ (z ≠ 0 ∧ ur ≠ 0 ∧ u = r' + 1))”

/-- Single-step transition of `parseFieldsHFS`: propagates `0` on failure and
otherwise parses one unary field at the current offset and appends it to the accumulator. -/
noncomputable def parseFieldsStep (y z : V) : V :=
  if z = 0 then 0
  else
    let ur := parseUnaryHFS y (π₂ (z - 1))
    if ur = 0 then 0 else ⟪π₁ (z - 1) ⁀' π₁ (ur - 1), π₂ (ur - 1)⟫ + 1

/-- Semantic `PR.Construction` realizing `parseFieldsBlueprint` in any model `V ⊧ 𝗜𝚺₁`. -/
noncomputable def parseFieldsConstruction : PR.Construction V parseFieldsBlueprint where
  zero := fun v => ⟪0, v 1⟫ + 1
  succ := fun v _ z => parseFieldsStep (v 0) z
  zero_defined := .mk fun _ => by
    unfold parseFieldsBlueprint; eval_sigma; exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
  succ_defined := .mk fun _ => by
    unfold parseFieldsBlueprint parseFieldsStep; eval_sigma
    exact ⟨by unfold_ex_bwd; exact ite3_branch.mp (by assumption), by intro hr; intro_ex_eqs; exact ite3_branch.mpr hr⟩

/-- Total HFS parser for `m` consecutive unary fields in `y` starting at `p0`,
returning `⟪fieldsSeq, nextPos⟫ + 1` on success or `0` on failure. -/
noncomputable def parseFieldsHFS (y p0 m : V) : V := parseFieldsConstruction.result ![y, p0] m
/-- `𝚺ᴬ₁` defining formula for `parseFieldsHFS`. -/
def parseFieldsHFSDef : 𝚺ᴬ₁.Semisentence 4 := parseFieldsBlueprint.resultDef

/-- Semantic characterization of `parseFieldsHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseFieldsHFSDef_eval (z m y p0 : V) :
    parseFieldsHFSDef.val.Evalb ![z, m, y, p0] ↔ z = parseFieldsHFS y p0 m := by
  simp [parseFieldsHFSDef, parseFieldsHFS, parseFieldsConstruction.result_defined_iff, Matrix.fun_eq_vec_two]

/-- Predicate asserting that the first `m` entries of HFS sequence `us` are all
strictly less than `k`. -/
def AllLt (us m k : V) : Prop := ∀ idx < m, znth us idx < k

/-- Bounded (`𝚺ᴬ₀`) defining formula for `AllLt`. -/
def allLtDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “us m k. ∀ idx < m, ∃ v < k, !znthDef v us idx”

/-- Semantic characterization of `allLtDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem allLtDef_eval (us m k : V) :
    allLtDef.val.Evalb ![us, m, k] ↔ AllLt us m k := by
  simp [allLtDef, AllLt]

/-- Reads a 3-bit gate opcode tag at offset `pos` of `y` as
`4*b0 + 2*b1 + b2 + 1`, returning `0` when fewer than 3 bits remain. -/
noncomputable def gateTagHFS (y pos : V) : V :=
  if pos + 3 ≤ lh y then
    4 * znth y pos + 2 * znth y (pos + 1) + znth y (pos + 2) + 1
  else 0

/-- `𝚺ᴬ₁` defining formula for `gateTagHFS`. -/
def gateTagHFSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “tg y pos. ∃ l b0 b1 b2, !lhDef l y ∧ !znthDef b0 y pos ∧ !znthDef b1 y (pos + 1) ∧ !znthDef b2 y (pos + 2) ∧
    ((pos + 3 ≤ l ∧ tg = 4 * b0 + 2 * b1 + b2 + 1) ∨ (¬pos + 3 ≤ l ∧ tg = 0))”

/-- Semantic characterization of `gateTagHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem gateTagHFSDef_eval (tg y pos : V) :
    gateTagHFSDef.val.Evalb ![tg, y, pos] ↔ tg = gateTagHFS y pos := by
  unfold gateTagHFSDef gateTagHFS; eval_sigma
  exact ⟨by unfold_ex_bwd; exact ite_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite_iff.mpr hr⟩

/-- Finishes parsing a single-argument gate (`.input` or `.neg`) with tag `tag` and
index bound `lim` from unary-parse result `u`, returning `⟪⟪tag, idx⟫, nextPos⟫ + 1` or `0`. -/
noncomputable def parseUnaryGateHFS (tag lim u : V) : V :=
  if u ≠ 0 ∧ π₁ (u - 1) < lim then ⟪⟪tag, π₁ (u - 1)⟫, π₂ (u - 1)⟫ + 1 else 0

/-- `𝚺ᴬ₁` defining formula for `parseUnaryGateHFS`. -/
def parseUnaryGateHFSDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r tag lim u. ∃ um v np g rp, !subDef um u 1 ∧ !pi₁Def v um ∧ !pi₂Def np um ∧
    !pairDef g tag v ∧ !pairDef rp g np ∧
    ((u ≠ 0 ∧ v < lim ∧ r = rp + 1) ∨ (¬(u ≠ 0 ∧ v < lim) ∧ r = 0))”

/-- Semantic characterization of `parseUnaryGateHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseUnaryGateHFSDef_eval (r tag lim u : V) :
    parseUnaryGateHFSDef.val.Evalb ![r, tag, lim, u] ↔ r = parseUnaryGateHFS tag lim u := by
  unfold parseUnaryGateHFSDef parseUnaryGateHFS; eval_sigma
  exact ⟨by unfold_ex_bwd; exact ite2_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite2_iff.mpr hr⟩

/-- Finishes parsing a conjunction gate (tag `4`) at topological index `k` given the
first parsed operand `u1`, parsing the second operand and checking both indices are `< k`. -/
noncomputable def parseConjGateHFS (y k u1 : V) : V :=
  let u2 := parseUnaryHFS y (π₂ (u1 - 1))
  if u1 ≠ 0 ∧ u2 ≠ 0 ∧ π₁ (u1 - 1) < k ∧ π₁ (u2 - 1) < k then
    ⟪⟪4, ⟪π₁ (u1 - 1), π₁ (u2 - 1)⟫⟫, π₂ (u2 - 1)⟫ + 1
  else 0

/-- `𝚺ᴬ₁` defining formula for `parseConjGateHFS`. -/
def parseConjGateHFSDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r y k u1. ∃ u1m i p1 u2 u2m j p2 ij g rp,
    !subDef u1m u1 1 ∧ !pi₁Def i u1m ∧ !pi₂Def p1 u1m ∧
    !parseUnaryHFSDef u2 y p1 ∧ !subDef u2m u2 1 ∧ !pi₁Def j u2m ∧ !pi₂Def p2 u2m ∧
    !pairDef ij i j ∧ !pairDef g 4 ij ∧ !pairDef rp g p2 ∧
    ((u1 ≠ 0 ∧ u2 ≠ 0 ∧ i < k ∧ j < k ∧ r = rp + 1) ∨
     (¬(u1 ≠ 0 ∧ u2 ≠ 0 ∧ i < k ∧ j < k) ∧ r = 0))”

/-- Semantic characterization of `parseConjGateHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseConjGateHFSDef_eval (r y k u1 : V) :
    parseConjGateHFSDef.val.Evalb ![r, y, k, u1] ↔ r = parseConjGateHFS y k u1 := by
  unfold parseConjGateHFSDef parseConjGateHFS; eval_sigma
  exact ⟨by unfold_ex_bwd; exact ite4_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite4_iff.mpr hr⟩

open scoped Classical in
/-- Finishes parsing an oracle gate (tag `5`) at topological index `k` given the
parsed arity `um`, parsing that many wire indices and checking `AllLt` against `k`. -/
noncomputable def parseOracleGateHFS (y k um : V) : V :=
  let uf := parseFieldsHFS y (π₂ (um - 1)) (π₁ (um - 1))
  if um ≠ 0 ∧ uf ≠ 0 ∧ AllLt (π₁ (uf - 1)) (π₁ (um - 1)) k then
    ⟪⟪5, π₁ (uf - 1)⟫, π₂ (uf - 1)⟫ + 1
  else 0

/-- `𝚺ᴬ₁` defining formula for `parseOracleGateHFS`. -/
def parseOracleGateHFSDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r y k um. ∃ um1 m p1 uf ufm us p2 g rp,
    !subDef um1 um 1 ∧ !pi₁Def m um1 ∧ !pi₂Def p1 um1 ∧
    !parseFieldsHFSDef uf m y p1 ∧ !subDef ufm uf 1 ∧ !pi₁Def us ufm ∧ !pi₂Def p2 ufm ∧
    !pairDef g 5 us ∧ !pairDef rp g p2 ∧
    ((um ≠ 0 ∧ uf ≠ 0 ∧ !allLtDef us m k ∧ r = rp + 1) ∨
     (¬(um ≠ 0 ∧ uf ≠ 0 ∧ !allLtDef us m k) ∧ r = 0))”

/-- Semantic characterization of `parseOracleGateHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseOracleGateHFSDef_eval (r y k um : V) :
    parseOracleGateHFSDef.val.Evalb ![r, y, k, um] ↔ r = parseOracleGateHFS y k um := by
  classical
  unfold parseOracleGateHFSDef parseOracleGateHFS; eval_sigma; simp only [parseFieldsHFSDef_eval, allLtDef_eval]
  exact ⟨by unfold_ex_bwd; exact ite3_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite3_iff.mpr hr⟩

/-- Parses one well-formed gate at offset `pos` of `y` with variable count `vc` and
current topological index `k`, dispatching on the 3-bit opcode `gateTagHFS y pos` (`1..6` for
`falsum`, `verum`, `input`, `neg`, `conj`, `oracle`). -/
noncomputable def parseGateHFS (y vc k pos : V) : V :=
  let tg := gateTagHFS y pos
  let u := parseUnaryHFS y (pos + 3)
  if tg = 1 then ⟪⟪0, 0⟫, pos + 3⟫ + 1
  else if tg = 2 then ⟪⟪1, 0⟫, pos + 3⟫ + 1
  else if tg = 3 then parseUnaryGateHFS 2 vc u
  else if tg = 4 then parseUnaryGateHFS 3 k u
  else if tg = 5 then parseConjGateHFS y k u
  else if tg = 6 then parseOracleGateHFS y k u
  else 0

/-- `𝚺ᴬ₁` defining formula for `parseGateHFS`. -/
def parseGateHFSDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “r y vc k pos. ∃ tg u g0 g1 rp0 rp1 r3 r4 r5 r6,
    !gateTagHFSDef tg y pos ∧ !parseUnaryHFSDef u y (pos + 3) ∧
    !pairDef g0 0 0 ∧ !pairDef g1 1 0 ∧ !pairDef rp0 g0 (pos + 3) ∧ !pairDef rp1 g1 (pos + 3) ∧
    !parseUnaryGateHFSDef r3 2 vc u ∧ !parseUnaryGateHFSDef r4 3 k u ∧
    !parseConjGateHFSDef r5 y k u ∧ !parseOracleGateHFSDef r6 y k u ∧
    ((tg = 1 ∧ r = rp0 + 1) ∨
     (tg = 2 ∧ r = rp1 + 1) ∨
     (tg = 3 ∧ r = r3) ∨
     (tg = 4 ∧ r = r4) ∨
     (tg = 5 ∧ r = r5) ∨
     (tg = 6 ∧ r = r6) ∨
     (¬(tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4 ∨ tg = 5 ∨ tg = 6) ∧ r = 0))”

/-- Semantic characterization of `parseGateHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseGateHFSDef_eval (r y vc k pos : V) :
    parseGateHFSDef.val.Evalb ![r, y, vc, k, pos] ↔ r = parseGateHFS y vc k pos := by
  unfold parseGateHFSDef parseGateHFS; eval_sigma
  simp only [gateTagHFSDef_eval, parseUnaryHFSDef_eval, parseUnaryGateHFSDef_eval,
    parseConjGateHFSDef_eval, parseOracleGateHFSDef_eval]
  exact ⟨by unfold_ex_bwd; exact ite7_tg.mp (by assumption), by intro hr; intro_ex_eqs; exact ite7_tg.mpr hr⟩

instance parseGateHFS_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => parseGateHFS (v 0) (v 1) (v 2) (v 3)) parseGateHFSDef :=
  .mk fun v => by rw [fun_eq_vec_five v]; exact parseGateHFSDef_eval _ _ _ _ _

/-- Primitive-recursive `𝚺ᴬ₁` blueprint parsing `G` consecutive gates from `y` with
variable count `vc` starting at `p0`, enforcing topological wire bounds at each index `i`. -/
def parseGatesBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “z y vc p0. ∃ r0, !pairDef r0 0 p0 ∧ z = r0 + 1”
  succ := .mkSigma “u z i y vc p0. ∃ zm gs pos gr grm g npos gs' r',
    !subDef zm z 1 ∧ !pi₁Def gs zm ∧ !pi₂Def pos zm ∧
    !parseGateHFSDef gr y vc i pos ∧ !subDef grm gr 1 ∧ !pi₁Def g grm ∧ !pi₂Def npos grm ∧
    !seqConsDef gs' gs g ∧ !pairDef r' gs' npos ∧
    ((z = 0 ∧ u = 0) ∨ (z ≠ 0 ∧ gr = 0 ∧ u = 0) ∨ (z ≠ 0 ∧ gr ≠ 0 ∧ u = r' + 1))”

/-- Single-step transition of `parseGatesHFS` at gate index `i`: parses the `i`-th
gate from the current offset and appends it to the gate sequence, or propagates `0` on failure. -/
noncomputable def parseGatesStep (y vc i z : V) : V :=
  if z = 0 then 0
  else
    let gr := parseGateHFS y vc i (π₂ (z - 1))
    if gr = 0 then 0 else ⟪π₁ (z - 1) ⁀' π₁ (gr - 1), π₂ (gr - 1)⟫ + 1

/-- Semantic `PR.Construction` realizing `parseGatesBlueprint` in any model `V ⊧ 𝗜𝚺₁`. -/
noncomputable def parseGatesConstruction : PR.Construction V parseGatesBlueprint where
  zero := fun v => ⟪0, v 2⟫ + 1
  succ := fun v i z => parseGatesStep (v 0) (v 1) i z
  zero_defined := .mk fun _ => by
    unfold parseGatesBlueprint; eval_sigma; exact ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
  succ_defined := .mk fun _ => by
    unfold parseGatesBlueprint parseGatesStep; eval_sigma
    exact ⟨by unfold_ex_bwd; exact ite3_branch.mp (by assumption), by intro hr; intro_ex_eqs; exact ite3_branch.mpr hr⟩

/-- Total HFS parser for a sequence of `G` gates in `y` with variable count `vc`
starting at `p0`, returning `⟪gatesSeq, nextPos⟫ + 1` on success or `0` on failure. -/
noncomputable def parseGatesHFS (y vc p0 G : V) : V := parseGatesConstruction.result ![y, vc, p0] G
/-- `𝚺ᴬ₁` defining formula for `parseGatesHFS`. -/
def parseGatesHFSDef : 𝚺ᴬ₁.Semisentence 5 := parseGatesBlueprint.resultDef

/-- Semantic characterization of `parseGatesHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseGatesHFSDef_eval (z G y vc p0 : V) :
    parseGatesHFSDef.val.Evalb ![z, G, y, vc, p0] ↔ z = parseGatesHFS y vc p0 G := by
  simp [parseGatesHFSDef, parseGatesHFS, parseGatesConstruction.result_defined_iff, Matrix.fun_eq_vec_three]

instance parseGatesHFS_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => parseGatesHFS (v 1) (v 2) (v 3) (v 0)) parseGatesHFSDef :=
  .mk fun v => by rw [fun_eq_vec_five v]; exact parseGatesHFSDef_eval _ _ _ _ _

/-- Total HFS oracle-circuit parser on normalized word `y = WordNormalization.norm x`:
parses `(vc, G, out)` and `G` well-formed gates consuming all of `y` with `out < G`, returning
`pack vc out gs + 1` on success or `0` on syntax failure. -/
noncomputable def parseCircuitHFS (x : V) : V :=
  let y := WordNormalization.norm x
  let r1 := parseUnaryHFS y 0
  let vc := π₁ (r1 - 1); let p1 := π₂ (r1 - 1)
  let r2 := parseUnaryHFS y p1
  let G := π₁ (r2 - 1); let p2 := π₂ (r2 - 1)
  let r3 := parseUnaryHFS y p2
  let out := π₁ (r3 - 1); let p3 := π₂ (r3 - 1)
  let r4 := parseGatesHFS y vc p3 G
  let gs := π₁ (r4 - 1); let p4 := π₂ (r4 - 1)
  if r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0 ∧ r4 ≠ 0 ∧ p4 = lh y ∧ out < G ∧ lh gs = G then
    pack vc out gs + 1
  else 0

/-- `𝚺ᴬ₁` defining formula for `parseCircuitHFS`. -/
def parseCircuitHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ y l r1 r1m vc p1 r2 r2m G p2 r3 r3m out p3 r4 r4m gs p4 lgs pk,
    !WordNormalization.normDef y x ∧ !lhDef l y ∧
    !parseUnaryHFSDef r1 y 0 ∧ !subDef r1m r1 1 ∧ !pi₁Def vc r1m ∧ !pi₂Def p1 r1m ∧
    !parseUnaryHFSDef r2 y p1 ∧ !subDef r2m r2 1 ∧ !pi₁Def G r2m ∧ !pi₂Def p2 r2m ∧
    !parseUnaryHFSDef r3 y p2 ∧ !subDef r3m r3 1 ∧ !pi₁Def out r3m ∧ !pi₂Def p3 r3m ∧
    !parseGatesHFSDef r4 G y vc p3 ∧ !subDef r4m r4 1 ∧ !pi₁Def gs r4m ∧ !pi₂Def p4 r4m ∧
    !lhDef lgs gs ∧ !packDef pk vc out gs ∧
    ((r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0 ∧ r4 ≠ 0 ∧ p4 = l ∧ out < G ∧ lgs = G ∧ p = pk + 1) ∨
     (¬(r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0 ∧ r4 ≠ 0 ∧ p4 = l ∧ out < G ∧ lgs = G) ∧ p = 0))”

/-- Semantic characterization of `parseCircuitHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem parseCircuitHFSDef_eval (p x : V) :
    parseCircuitHFSDef.val.Evalb ![p, x] ↔ p = parseCircuitHFS x := by
  unfold parseCircuitHFSDef parseCircuitHFS; eval_sigma
  exact ⟨by unfold_ex_bwd; exact ite7_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite7_iff.mpr hr⟩

instance parseCircuitHFS_defined : 𝚺ᴬ₁-Function₁[V] parseCircuitHFS via parseCircuitHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact parseCircuitHFSDef_eval _ _
instance parseCircuitHFS_definable : 𝚺ᴬ₁-Function₁[V] parseCircuitHFS := parseCircuitHFS_defined.to_definable

/-- `parseCircuitHFS` is invariant under `WordNormalization.norm`. -/
@[simp] theorem parseCircuitHFS_norm (x : V) :
    parseCircuitHFS (WordNormalization.norm x) = parseCircuitHFS x := by
  simp [parseCircuitHFS]

/-- Whenever `parseCircuitHFS x` succeeds (`p ≠ 0`), the decoded output wire index
`coefficient (p - 1)` is strictly less than the gate count `lh (exponent (p - 1))`. -/
theorem parseCircuitHFS_out_lt {x p : V} (hp : p = parseCircuitHFS x) (hne : p ≠ 0) :
    coefficient (p - 1) < lh (exponent (p - 1)) := by
  subst hp; unfold parseCircuitHFS at hne ⊢; dsimp only at hne ⊢
  split_ifs at hne ⊢ with hc
  · simp only [add_sub_self, coefficient_pack, exponent_pack, hc.2.2.2.2.2.2]
    exact hc.2.2.2.2.2.1
  · exact (hne rfl).elim

/-- Primitive-recursive `𝚺ᴬ₁` blueprint projecting the oracle-query bit word from
gate-value vector `vs` along wire-index list `us`, clamping out-of-range wires (`≥ idx`) to `0`. -/
def projectBitsBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “z vs us idx. z = 0”
  succ := .mkSigma “u z i vs us idx. ∃ w b u1 u0,
    !znthDef w us i ∧ !znthDef b vs w ∧ !seqConsDef u1 z 1 ∧ !seqConsDef u0 z 0 ∧
    ((w < idx ∧ b = 1 ∧ u = u1) ∨ (¬(w < idx ∧ b = 1) ∧ u = u0))”

/-- Single-step transition of `projectBitsHFS`: appends `1` if `znth us i < idx` and
`znth vs (znth us i) = 1`, and appends `0` otherwise. -/
noncomputable def projectBitsStep (vs us idx i z : V) : V :=
  z ⁀' (if znth us i < idx ∧ znth vs (znth us i) = 1 then 1 else 0)

/-- Semantic `PR.Construction` realizing `projectBitsBlueprint` in any model `V ⊧ 𝗜𝚺₁`. -/
noncomputable def projectBitsConstruction : PR.Construction V projectBitsBlueprint where
  zero := fun _ => 0
  succ := fun v i z => projectBitsStep (v 0) (v 1) (v 2) i z
  zero_defined := .mk fun _ => by unfold projectBitsBlueprint; eval_sigma
  succ_defined := .mk fun v => by
    unfold projectBitsBlueprint projectBitsStep; eval_sigma; rw [apply_ite (v 1 ⁀' ·)]
    exact ⟨by unfold_ex_fwd; exact ite2_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite2_iff.mpr hr⟩

/-- `t`-step prefix of the HFS wire-projection sequence for `(vs, us, idx)`. -/
noncomputable def projectBitsIter (vs us idx t : V) : V :=
  projectBitsConstruction.result ![vs, us, idx] t
/-- `𝚺ᴬ₁` defining formula for `projectBitsIter`. -/
def projectBitsIterDef : 𝚺ᴬ₁.Semisentence 5 := projectBitsBlueprint.resultDef

/-- Semantic characterization of `projectBitsIterDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem projectBitsIterDef_eval (z t vs us idx : V) :
    projectBitsIterDef.val.Evalb ![z, t, vs, us, idx] ↔ z = projectBitsIter vs us idx t := by
  simp [projectBitsIterDef, projectBitsIter, projectBitsConstruction.result_defined_iff, Matrix.fun_eq_vec_three]

instance projectBitsIter_step_definable (vs us idx : V) :
    𝚺ᴬ₁-Function₁[V] (projectBitsIter vs us idx) :=
  (projectBitsConstruction.result_defined.to_definable.retractiont
    ![#0, #1, &vs, &us, &idx]).of_iff fun _ => by simp [projectBitsIter, Matrix.fun_eq_vec_three]

/-- Projects the HFS binary query word of length `lh us` by looking up each wire
index in `us` (below `idx`) inside the gate-value sequence `vs`. -/
noncomputable def projectBitsHFS (vs us idx : V) : V := projectBitsIter vs us idx (lh us)

/-- `𝚺ᴬ₁` defining formula for `projectBitsHFS`. -/
def projectBitsHFSDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “q vs us idx. ∃ m, !lhDef m us ∧ !projectBitsIterDef q m vs us idx”

/-- Semantic characterization of `projectBitsHFSDef` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem projectBitsHFSDef_eval (q vs us idx : V) :
    projectBitsHFSDef.val.Evalb ![q, vs, us, idx] ↔ q = projectBitsHFS vs us idx := by
  simp [projectBitsHFSDef, projectBitsHFS, fun_eq_vec_five]

/-- `projectBitsHFS vs us idx` always produces a valid HFS binary word
(`WordNormalization.Word`). -/
theorem projectBitsHFS_word (vs us idx : V) : WordNormalization.Word (projectBitsHFS vs us idx) := by
  suffices ∀ t, WordNormalization.Word (projectBitsIter vs us idx t) from this (lh us)
  intro t; induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [projectBitsIter, projectBitsConstruction, word_zero]
  case succ t ih =>
    rw [show projectBitsIter vs us idx (t + 1) = projectBitsStep vs us idx t (projectBitsIter vs us idx t) by
      simp [projectBitsIter, projectBitsConstruction], projectBitsStep]
    split_ifs <;> [exact ih.append one_lt_two; exact ih.append Arithmetic.two_pos]

/-- Appending an entry past `idx ≤ lh vs` to a sequence `vs` leaves
`projectBitsHFS vs us idx` unchanged. -/
theorem projectBitsHFS_append_eq {vs a us idx : V} (hseq : Seq vs) (hidx : idx ≤ lh vs) :
    projectBitsHFS (vs ⁀' a) us idx = projectBitsHFS vs us idx := by
  suffices ∀ t, projectBitsIter (vs ⁀' a) us idx t = projectBitsIter vs us idx t from this (lh us)
  intro t; induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [projectBitsIter, projectBitsConstruction]
  case succ t ih =>
    rw [show projectBitsIter (vs ⁀' a) us idx (t + 1) =
          projectBitsStep (vs ⁀' a) us idx t (projectBitsIter (vs ⁀' a) us idx t) by
            simp [projectBitsIter, projectBitsConstruction],
        show projectBitsIter vs us idx (t + 1) =
          projectBitsStep vs us idx t (projectBitsIter vs us idx t) by
            simp [projectBitsIter, projectBitsConstruction],
        ih]
    unfold projectBitsStep
    by_cases hw : znth us t < idx
    · rw [znth_append_old hseq (lt_of_lt_of_le hw hidx)]
    · simp [hw]

/-- `projectBitsHFS vs us idx` depends on `vs` only through indices strictly below
`idx`. -/
theorem projectBitsHFS_congr_lt {vs₁ vs₂ us idx : V}
    (h : ∀ u < idx, znth vs₁ u = znth vs₂ u) :
    projectBitsHFS vs₁ us idx = projectBitsHFS vs₂ us idx := by
  suffices ∀ t, projectBitsIter vs₁ us idx t = projectBitsIter vs₂ us idx t from this (lh us)
  intro t; induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [projectBitsIter, projectBitsConstruction]
  case succ t ih =>
    rw [show projectBitsIter vs₁ us idx (t + 1) =
          projectBitsStep vs₁ us idx t (projectBitsIter vs₁ us idx t) by
            simp [projectBitsIter, projectBitsConstruction],
        show projectBitsIter vs₂ us idx (t + 1) =
          projectBitsStep vs₂ us idx t (projectBitsIter vs₂ us idx t) by
            simp [projectBitsIter, projectBitsConstruction],
        ih]
    unfold projectBitsStep
    by_cases hw : znth us t < idx
    · rw [h (znth us t) hw]
    · simp [hw]

private instance parseUnaryIter_defined :
    𝚺ᴬ₁-Function₃[V] (fun t y p0 => parseUnaryIter y p0 t) via parseUnaryIterDef :=
  .mk fun _ => by simp [parseUnaryIterDef, parseUnaryIter, parseUnaryConstruction.result_defined_iff]; rfl

private def parseUnaryIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 :=
  parseUnaryIterDef.rew (Rew.subst ![#0, #3, #1, #2])

private instance parseUnaryIter_ordered_defined :
    𝚺ᴬ₁-Function₃[V] parseUnaryIter via parseUnaryIterOrderedDef :=
  .mk fun _ => by simp [parseUnaryIterOrderedDef]

private instance parseUnaryIter_definable : 𝚺ᴬ₁-Function₃[V] parseUnaryIter :=
  parseUnaryIter_ordered_defined.to_definable

private theorem parseUnaryIter_succ (y p0 t : V) :
    parseUnaryIter y p0 (t + 1) = parseUnaryStep y (parseUnaryIter y p0 t) := by
  simp [parseUnaryIter, parseUnaryConstruction]

private theorem parseUnaryIter_done {y p0 s : V} (h : π₁ (parseUnaryIter y p0 s) ≠ 0) (d : V) :
    parseUnaryIter y p0 (s + d) = parseUnaryIter y p0 s := by
  open Bounding.HierarchySymbol in
  induction d using ISigma1.sigma1_succ_induction
  · exact DefinableRel.comp (by definability)
      (DefinableFunction₃.comp (F := parseUnaryIter) (.const y) (.const p0)
        (DefinableFunction₂.comp (F := (· + ·)) (.const s) (.var 0))) (.const (parseUnaryIter y p0 s))
  case zero => simp
  case succ d ih =>
    rw [← add_assoc, show parseUnaryIter y p0 (s + d + 1) =
      parseUnaryStep y (parseUnaryIter y p0 (s + d)) by simp [parseUnaryIter, parseUnaryConstruction],
      ih]
    simp [parseUnaryStep, h]

private theorem parseUnaryIter_ones {y p0 : V} :
    ∀ k, (∀ i < k, p0 + i < lh y ∧ znth y (p0 + i) ≠ 0) →
      parseUnaryIter y p0 k = ⟪0, ⟪k, p0 + k⟫⟫ := by
  open Bounding.HierarchySymbol in
  intro k; induction k using ISigma1.pi1_succ_induction
  · exact Definable.imp
      (Definable.arithmetic_ball_lt (.var 0)
        (Definable.and (DefinableRel.comp (by definability) (DefinableFunction₂.comp (F := (· + ·)) (.const p0) (.var 0)) (.const (lh y)))
          (Definable.not (DefinableRel.comp (by definability)
            (DefinableFunction₂.comp (F := znth) (.const y) (DefinableFunction₂.comp (F := (· + ·)) (.const p0) (.var 0))) (.const 0)))))
      (DefinableRel.comp (by definability)
        (DefinableFunction₃.comp (F := parseUnaryIter) (.const y) (.const p0) (.var 0))
        (DefinableFunction₂.comp (F := pair) (.const 0)
          (DefinableFunction₂.comp (F := pair) (.var 0) (DefinableFunction₂.comp (F := (· + ·)) (.const p0) (.var 0)))))
  case zero => intro _; simp [parseUnaryIter, parseUnaryConstruction]
  case succ k ih =>
    intro hk
    have hk0 := hk k (lt_add_one k)
    have hprev := ih fun i hi => hk i (lt_trans hi (lt_add_one k))
    rw [show parseUnaryIter y p0 (k + 1) = parseUnaryStep y (parseUnaryIter y p0 k) by
      simp [parseUnaryIter, parseUnaryConstruction], hprev]
    simp [parseUnaryStep, hk0.1, hk0.2, add_assoc]

private theorem parseUnaryHFS_of_valid {y p0 v : V}
    (hlt : p0 + v < lh y) (hones : ∀ i < v, znth y (p0 + i) ≠ 0) (hz0 : znth y (p0 + v) = 0) :
    parseUnaryHFS y p0 = ⟪v, p0 + v + 1⟫ + 1 := by
  have hv1 : parseUnaryIter y p0 (v + 1) = ⟪1, ⟪v, p0 + v + 1⟫⟫ := by
    rw [show parseUnaryIter y p0 (v + 1) = parseUnaryStep y (parseUnaryIter y p0 v) by
      simp [parseUnaryIter, parseUnaryConstruction],
      parseUnaryIter_ones v fun i hi => ⟨lt_trans (add_lt_add_right hi p0) hlt, hones i hi⟩]
    simp [parseUnaryStep, hlt, hz0, add_assoc]
  have hle_lh : v + 1 ≤ lh y := by
    have h1 : v + 1 ≤ p0 + (v + 1) := le_add_self
    have h2 : p0 + (v + 1) ≤ lh y := by
      rw [← add_assoc]
      exact succ_le_iff_lt.mpr hlt
    exact le_trans h1 h2
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle_lh
  have hfin : parseUnaryIter y p0 (lh y) = ⟪1, ⟪v, p0 + v + 1⟫⟫ := by
    rw [hd, parseUnaryIter_done (by rw [hv1, pi₁_pair]; exact Arithmetic.one_ne_zero), hv1]
  simp [parseUnaryHFS, hfin]

/-- Exact characterization of successful unary parsing in `𝗜𝚺₁`:
`parseUnaryHFS y p0 = ⟪v, np⟫ + 1` holds iff `p0 + v < lh y`, the `v` entries starting at `p0`
are nonzero, entry `p0 + v` is `0`, and `np = p0 + v + 1`. -/
theorem parseUnaryHFS_eq_some_iff (y p0 v np : V) :
    parseUnaryHFS y p0 = ⟪v, np⟫ + 1 ↔
      p0 + v < lh y ∧ (∀ i < v, znth y (p0 + i) ≠ 0) ∧ znth y (p0 + v) = 0 ∧ np = p0 + v + 1 := by
  refine ⟨fun hp => ?_, fun ⟨hlt, hones, hz0, hnp⟩ => hnp ▸ parseUnaryHFS_of_valid hlt hones hz0⟩
  by_cases hex : ∃ w, p0 + w < lh y ∧ znth y (p0 + w) = 0
  · obtain ⟨w₀, hw₀⟩ := hex
    have hdef : 𝚺ᴬ₁-Predicate[V] (fun w => p0 + w < lh y ∧ znth y (p0 + w) = 0) := by definability
    obtain ⟨w, ⟨hlt, hz0⟩, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hdef hw₀
    have hones : ∀ i < w, znth y (p0 + i) ≠ 0 := fun i hi hz =>
      hmin i hi ⟨lt_trans (add_lt_add_right hi p0) hlt, hz⟩
    have hw_eq := (parseUnaryHFS_of_valid hlt hones hz0).symm.trans hp
    have hpair := add_right_cancel hw_eq
    have hv : w = v := by simpa using congrArg (fun x => π₁ x) hpair
    have hnp : p0 + w + 1 = np := by simpa using congrArg (fun x => π₂ x) hpair
    subst hv
    exact ⟨hlt, hones, hz0, hnp.symm⟩
  · exfalso
    have hall : ∀ w, p0 + w < lh y → znth y (p0 + w) ≠ 0 := fun w hw hz => hex ⟨w, hw, hz⟩
    have hp0 : parseUnaryHFS y p0 = 0 := by
      by_cases hle : lh y ≤ p0
      · rcases zero_or_succ (lh y) with hl0 | ⟨m, hm⟩
        · simp [parseUnaryHFS, hl0, parseUnaryIter, parseUnaryConstruction]
        · have hs1 : parseUnaryIter y p0 1 = ⟪2, ⟪0, p0⟫⟫ := by
            have hs01 := parseUnaryIter_succ y p0 0
            rw [zero_add] at hs01
            rw [hs01]
            simp [parseUnaryIter, parseUnaryConstruction, parseUnaryStep, not_lt.mpr hle]
          have hfin : parseUnaryIter y p0 (lh y) = ⟪2, ⟪0, p0⟫⟫ := by
            rw [hm, add_comm m 1, parseUnaryIter_done (by rw [hs1, pi₁_pair]; norm_num), hs1]
          simp [parseUnaryHFS, hfin]
      · have hp_lt : p0 < lh y := lt_of_not_ge hle
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp (le_of_lt hp_lt)
        have hd_run : parseUnaryIter y p0 d = ⟪0, ⟪d, lh y⟫⟫ := by
          simpa [← hd] using parseUnaryIter_ones d fun i hi =>
            ⟨by rw [hd]; exact add_lt_add_right hi p0,
             hall i (by rw [hd]; exact add_lt_add_right hi p0)⟩
        rcases zero_or_succ p0 with hp0_z | ⟨q, rfl⟩
        · subst hp0_z; rw [zero_add] at hd; subst hd
          simp [parseUnaryHFS, hd_run]
        · have hs1 : parseUnaryIter y (q + 1) (d + 1) = ⟪2, ⟪0, lh y⟫⟫ := by
            rw [show parseUnaryIter y (q + 1) (d + 1) = parseUnaryStep y (parseUnaryIter y (q + 1) d) by
              simp [parseUnaryIter, parseUnaryConstruction], hd_run]
            simp [parseUnaryStep]
          have hfin : parseUnaryIter y (q + 1) (lh y) = ⟪2, ⟪0, lh y⟫⟫ := by
            have hl_eq : lh y = (d + 1) + q := by rw [hd]; ac_rfl
            conv_lhs => rw [hl_eq]
            rw [parseUnaryIter_done (by rw [hs1, pi₁_pair]; norm_num), hs1]
          simp [parseUnaryHFS, hfin]
    exact zero_ne_add_one _ (hp0.symm.trans hp)

end HFSCircuitParser

section HFSCircuitNatCorrespondence
set_option linter.unusedSimpArgs false

@[simp] private theorem sub_nat_eq (a b : Nat) :
    @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) a b =
      @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) a b :=
  ((Arithmetic.sub_eq_iff (V := Nat)).mpr
    ⟨fun h => by
       cases Nat.lt_or_ge a b with
       | inl hlt => rcases h with rfl | hgt; exact (Nat.lt_irrefl _ hlt).elim; exact (Nat.lt_asymm hlt hgt).elim
       | inr hge => exact (Nat.add_sub_of_le hge).symm,
     fun h => Nat.sub_eq_zero_of_le (Nat.le_of_lt (show a < b from h))⟩).symm

private noncomputable def encodeNatSeq (xs : List Nat) : Nat :=
  xs.foldl (fun t x => (t ⁀' x : Nat)) 0

@[simp] private theorem encodeNatSeq_nil : encodeNatSeq [] = 0 := rfl

private theorem encodeNatSeq_snoc (xs : List Nat) (x : Nat) :
    encodeNatSeq (xs ++ [x]) = (encodeNatSeq xs ⁀' x : Nat) := by
  simp [encodeNatSeq, List.foldl_append]

private theorem encodeNatSeq_spec (xs : List Nat) :
    Seq (encodeNatSeq xs : Nat) ∧ (lh (encodeNatSeq xs : Nat) : Nat) = xs.length ∧
      ∀ (j : Nat) (hj : j < xs.length), (znth (encodeNatSeq xs : Nat) j : Nat) = xs[j] := by
  suffices ∀ (s : Nat) (ys : List Nat), Seq s →
      let r := ys.foldl (fun t x => (t ⁀' x : Nat)) s
      Seq r ∧ (lh r : Nat) = (lh s : Nat) + ys.length ∧ (∀ i < (lh s : Nat), znth r i = znth s i) ∧
        ∀ (j : Nat) (hj : j < ys.length), znth r ((lh s : Nat) + j) = ys[j] by
    have hz : (lh (0 : Nat) : Nat) = 0 := by simpa [emptyset_def] using (lh_empty (V := Nat))
    obtain ⟨h1, h2, _, h4⟩ := this 0 xs sequence_zero
    exact ⟨h1, by simpa [encodeNatSeq, hz] using h2, fun j hj => by simpa [encodeNatSeq, hz] using h4 j hj⟩
  intro s ys hs; induction ys generalizing s with
  | nil => exact ⟨hs, by simp, fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | cons x ys ih =>
      have hl' : (lh (s ⁀' x : Nat) : Nat) = (lh s : Nat) + 1 := hs.lh_seqCons x
      obtain ⟨hseq, hlh, hold, hnew⟩ := ih (s ⁀' x) (hs.seqCons x)
      refine ⟨hseq, by simp only [List.foldl_cons, List.length_cons] at hlh ⊢; omega, ?_, ?_⟩
      · intro i hi; simp only [List.foldl_cons]; rw [hold i (by omega), znth_append_old hs hi]
      · intro j hj; simp only [List.foldl_cons]
        cases j with
        | zero => simpa using (hold (lh s) (by omega)).trans (znth_append_last hs x)
        | succ j => simpa [hl', Nat.add_assoc, Nat.add_comm 1 j] using hnew j (by simpa using hj)

private theorem parseUnary_drop_eq {xs : List Bool} {p v : Nat} {rest : List Bool}
    (h : parseUnary (xs.drop p) = some (v, rest)) :
    rest = xs.drop (p + v + 1) ∧ p + v + 1 ≤ xs.length := by
  have hs := OracleCircuit.parseUnary_sound _ _ _ h
  have hle : p + v + 1 ≤ xs.length := by
    have := congrArg List.length hs
    simp only [List.length_drop, List.length_append, unary_length] at this
    omega
  refine ⟨?_, hle⟩
  have hdr : (xs.drop p).drop (v + 1) = rest := by
    rw [hs, ← unary_length v, List.drop_left]
  simpa [List.drop_drop, Nat.add_assoc] using hdr.symm

private theorem parseUnaryHFS_nat (xs : List Bool) (p : Nat) :
    (parseUnaryHFS (encodeWordNat xs : Nat) p : Nat) =
      match parseUnary (xs.drop p) with
      | none => 0
      | some (v, _) => (⟪v, p + v + 1⟫ : Nat) + 1 := by
  set y : Nat := encodeWordNat xs
  have hly : (lh y : Nat) = xs.length := by
    simpa [y, encodeWordNat_eq] using encodeWord_length (V := Nat) xs
  have hiter : ∀ (p0 k : Nat), parseUnaryIter (V := Nat) y p0 k =
      (parseUnaryStep (V := Nat) y)^[k] ⟪0, ⟪0, p0⟫⟫ := by
    intro p0 k; induction k with
    | zero => simp [parseUnaryIter, parseUnaryConstruction]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        simpa [parseUnaryIter, parseUnaryConstruction] using congrArg (parseUnaryStep (V := Nat) y) ih
  have hdone : ∀ (k st pay : Nat), st ≠ 0 →
      (parseUnaryStep (V := Nat) y)^[k] ⟪st, pay⟫ = ⟪st, pay⟫ := by
    intro k st pay hst; induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply, show parseUnaryStep (V := Nat) y ⟪st, pay⟫ = ⟪st, pay⟫ by
          simp [parseUnaryStep, hst]]
        exact ih
  suffices ∀ (rem : List Bool) (q cnt k : Nat), xs.drop q = rem → rem.length ≤ k →
      let r := (parseUnaryStep (V := Nat) y)^[k] ⟪0, ⟪cnt, q⟫⟫
      (if (π₁ r : Nat) = 1 then (π₂ r : Nat) + 1 else 0) =
        match parseUnary rem with
        | none => 0
        | some (v, _) => (⟪cnt + v, q + v + 1⟫ : Nat) + 1 by
    have hrem : (xs.drop p).length ≤ xs.length := by simp
    simpa [parseUnaryHFS, hly, hiter] using this (xs.drop p) p 0 xs.length rfl hrem
  intro rem; induction rem with
  | nil =>
      intro q cnt k hdrop _
      have hge : xs.length ≤ q := List.drop_eq_nil_iff.mp hdrop
      have hnl : ¬(q < (lh y : Nat)) := by omega
      cases k with
      | zero => simp [parseUnary]
      | succ k =>
          rw [Function.iterate_succ_apply, show parseUnaryStep (V := Nat) y ⟪0, ⟪cnt, q⟫⟫ = ⟪2, ⟪0, q⟫⟫ by
            simp [parseUnaryStep, hnl], hdone k 2 _ (by decide)]
          simp [parseUnary]
  | cons b rest ih =>
      intro q cnt k hdrop hk
      have hq : q < xs.length := by
        by_contra hge
        rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
      have hxp : xs[q] = b := by
        have := congrArg List.head? hdrop
        simpa [List.head?_drop, List.getElem?_eq_getElem hq] using this
      have hdr' : xs.drop (q + 1) = rest := by
        have : (xs.drop q).drop 1 = rest := by rw [hdrop]; rfl
        simpa [List.drop_drop] using this
      cases k with
      | zero => simp at hk
      | succ k =>
          have hql : q < (lh y : Nat) := by omega
          have hzy : (znth y q : Nat) = if b then 1 else 0 := by
            simpa [y, hxp] using znth_encodeWordNat xs hq
          rw [Function.iterate_succ_apply]
          cases b with
          | false =>
              rw [show parseUnaryStep (V := Nat) y ⟪0, ⟪cnt, q⟫⟫ = ⟪1, ⟪cnt, q + 1⟫⟫ by
                simp [parseUnaryStep, hql, hzy], hdone k 1 _ (by decide)]
              simp [parseUnary]
          | true =>
              rw [show parseUnaryStep (V := Nat) y ⟪0, ⟪cnt, q⟫⟫ = ⟪0, ⟪cnt + 1, q + 1⟫⟫ by
                simp [parseUnaryStep, hql, hzy]]
              have hres := ih (q + 1) (cnt + 1) k hdr' (by simpa using hk)
              dsimp only at hres ⊢
              rw [hres]
              cases hpr : parseUnary rest with
              | none => simp [parseUnary, hpr]
              | some pv =>
                  rcases pv with ⟨v, r'⟩
                  simp [parseUnary, hpr, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem parseFields_drop_eq {m : Nat} {xs : List Bool} {p : Nat} {vs : List Nat} {rest : List Bool}
    (h : parseFields m (xs.drop p) = some (vs, rest)) :
    vs.length = m ∧ rest = xs.drop (p + (OracleCircuit.fields vs).length) := by
  obtain ⟨hlen, hs⟩ := OracleCircuit.parseFields_sound m (xs.drop p) vs rest h
  refine ⟨hlen, ?_⟩
  have hdr : (xs.drop p).drop (OracleCircuit.fields vs).length = rest := by
    rw [hs, List.drop_left]
  simpa [List.drop_drop] using hdr.symm

private theorem parseFieldsHFS_nat (xs : List Bool) (p m : Nat) :
    (parseFieldsHFS (encodeWordNat xs : Nat) p m : Nat) =
      match parseFields m (xs.drop p) with
      | none => 0
      | some (vs, _) => (⟪encodeNatSeq vs, p + (OracleCircuit.fields vs).length⟫ : Nat) + 1 := by
  set y : Nat := encodeWordNat xs
  have hiter : ∀ k, parseFieldsHFS (V := Nat) y p k =
      (parseFieldsStep (V := Nat) y)^[k] ((⟪0, p⟫ : Nat) + 1) := by
    intro k; induction k with
    | zero => simp [parseFieldsHFS, parseFieldsConstruction]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        simpa [parseFieldsHFS, parseFieldsConstruction] using congrArg (parseFieldsStep (V := Nat) y) ih
  have hzero : ∀ k, (parseFieldsStep (V := Nat) y)^[k] 0 = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, show parseFieldsStep (V := Nat) y 0 = 0 by simp [parseFieldsStep]]; exact ih
  suffices ∀ (k : Nat) (acc : List Nat) (q : Nat),
      (parseFieldsStep (V := Nat) y)^[k] ((⟪encodeNatSeq acc, q⟫ : Nat) + 1) =
        match parseFields k (xs.drop q) with
        | none => 0
        | some (vs, _) => (⟪encodeNatSeq (acc ++ vs), q + (OracleCircuit.fields vs).length⟫ : Nat) + 1 by
    rw [hiter]; simpa using this m [] p
  intro k; induction k with
  | zero => intro acc q; simp [parseFields, OracleCircuit.fields]
  | succ k ih =>
      intro acc q
      rw [Function.iterate_succ_apply]
      have hu := parseUnaryHFS_nat xs q
      simp only [parseFields, bind]
      cases hpu : parseUnary (xs.drop q) with
      | none =>
          rw [hpu] at hu
          rw [show parseFieldsStep (V := Nat) y ((⟪encodeNatSeq acc, q⟫ : Nat) + 1) = 0 by
            simp [parseFieldsStep, sub_nat_eq, y, hu], hzero]
          simp [Option.bind]
      | some pv =>
          rcases pv with ⟨v, tail⟩
          rw [hpu] at hu
          obtain ⟨rfl, _⟩ := parseUnary_drop_eq hpu
          have hstep : parseFieldsStep (V := Nat) y ((⟪encodeNatSeq acc, q⟫ : Nat) + 1) =
              (⟪encodeNatSeq (acc ++ [v]), q + v + 1⟫ : Nat) + 1 := by
            simp [parseFieldsStep, sub_nat_eq, y, hu, encodeNatSeq_snoc]
          rw [hstep, ih (acc ++ [v]) (q + v + 1)]
          dsimp only [Option.bind]
          cases hpf : parseFields k (xs.drop (q + v + 1)) with
          | none => simp [Option.bind]
          | some pvs =>
              rcases pvs with ⟨vs, rest⟩
              simp [Option.bind, pure, OracleCircuit.fields, unary_length, List.append_assoc, Nat.add_assoc]

private noncomputable def encodeGateNat : Gate → Nat
  | .falsum => ⟪0, 0⟫
  | .verum => ⟪1, 0⟫
  | .input i => ⟪2, i⟫
  | .neg i => ⟪3, i⟫
  | .conj i j => ⟪4, (⟪i, j⟫ : Nat)⟫
  | .oracle is => ⟪5, encodeNatSeq is⟫

private noncomputable def encodeGatesNat (gs : List Gate) : Nat :=
  encodeNatSeq (gs.map encodeGateNat)

private theorem allLt_encodeNatSeq (vs : List Nat) (k : Nat) :
    AllLt (V := Nat) (encodeNatSeq vs) vs.length k ↔ vs.all (fun i => decide (i < k)) = true := by
  obtain ⟨_, _, hznth⟩ := encodeNatSeq_spec vs
  simp only [AllLt, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h x hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [hznth idx hidx] using h idx hidx
  · intro h idx hidx
    rw [hznth idx hidx]
    exact h vs[idx] (List.getElem_mem hidx)

private theorem parseGateHFS_nat (xs : List Bool) (vc k p : Nat) :
    (parseGateHFS (encodeWordNat xs : Nat) vc k p : Nat) =
      match parseGate (xs.drop p) with
      | none => 0
      | some (g, _) =>
          if g.valid vc k then (⟪encodeGateNat g, p + (encodeGate g).length⟫ : Nat) + 1
          else 0 := by
  classical
  set y : Nat := encodeWordNat xs
  have hly : (lh y : Nat) = xs.length := by
    simpa [y, encodeWordNat_eq] using encodeWord_length (V := Nat) xs
  by_cases hp3 : p + 3 ≤ xs.length
  · have hp0 : p < xs.length := by omega
    have hp1 : p + 1 < xs.length := by omega
    have hp2 : p + 2 < xs.length := by omega
    have hdr : xs.drop p = xs[p] :: xs[p + 1] :: xs[p + 2] :: xs.drop (p + 3) := by
      rw [List.drop_eq_getElem_cons hp0, List.drop_eq_getElem_cons hp1, List.drop_eq_getElem_cons hp2]
    have hz0 : (znth y p : Nat) = if xs[p] then 1 else 0 := znth_encodeWordNat xs hp0
    have hz1 : (znth y (p + 1) : Nat) = if xs[p + 1] then 1 else 0 := znth_encodeWordNat xs hp1
    have hz2 : (znth y (p + 2) : Nat) = if xs[p + 2] then 1 else 0 := znth_encodeWordNat xs hp2
    have hp3_f : @LE.le Nat instLE_foundation (p + 3) (lh y) := by
      rw [Arithmetic.le_def, hly]; omega
    have htg_eq : (gateTagHFS y p : Nat) =
        4 * (if xs[p] then 1 else 0) + 2 * (if xs[p + 1] then 1 else 0) + (if xs[p + 2] then 1 else 0) + 1 := by
      simp [gateTagHFS, OfNat.ofNat, Zero.zero, One.one, natCast_nat, hp3_f, hz0, hz1, hz2]
    rw [hdr]
    cases hb0 : xs[p] <;> cases hb1 : xs[p + 1] <;> cases hb2 : xs[p + 2]
    · simp [parseGateHFS, show (gateTagHFS y p : Nat) = 1 by simp [htg_eq, hb0, hb1, hb2], parseGate, Gate.valid, encodeGateNat, encodeGate, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
    · simp [parseGateHFS, show (gateTagHFS y p : Nat) = 2 by simp [htg_eq, hb0, hb1, hb2], parseGate, Gate.valid, encodeGateNat, encodeGate, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
    · -- 010: input
      have htg : (gateTagHFS y p : Nat) = 3 := by simp [htg_eq, hb0, hb1, hb2]
      rw [parseGateHFS]; simp only [htg, OfNat.ofNat, Zero.zero, One.one, natCast_nat, ↓reduceIte,
        show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, parseUnaryGateHFS, sub_nat_eq, y, parseUnaryHFS_nat, parseGate]
      cases parseUnary (xs.drop (p + 3)) with
      | none => simp
      | some pv => rcases pv with ⟨i, _⟩; by_cases hv : i < vc <;> (simp [Gate.valid, encodeGateNat, encodeGate, unary_length, pi₁_pair, pi₂_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero, hv, Nat.add_assoc]; try omega)
    · -- 011: neg
      have htg : (gateTagHFS y p : Nat) = 4 := by simp [htg_eq, hb0, hb1, hb2]
      rw [parseGateHFS]; simp only [htg, OfNat.ofNat, Zero.zero, One.one, natCast_nat, ↓reduceIte,
        show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, parseUnaryGateHFS, sub_nat_eq, y, parseUnaryHFS_nat, parseGate]
      cases parseUnary (xs.drop (p + 3)) with
      | none => simp
      | some pv => rcases pv with ⟨i, _⟩; by_cases hv : i < k <;> (simp [Gate.valid, encodeGateNat, encodeGate, unary_length, pi₁_pair, pi₂_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero, hv, Nat.add_assoc]; try omega)
    · -- 100: conj
      have htg : (gateTagHFS y p : Nat) = 5 := by simp [htg_eq, hb0, hb1, hb2]
      have hu1 := parseUnaryHFS_nat xs (p + 3)
      rw [parseGateHFS]
      simp only [htg, OfNat.ofNat, Zero.zero, One.one, natCast_nat, ↓reduceIte,
        show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
        show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide]
      simp only [parseConjGateHFS, sub_nat_eq, y, hu1, parseGate, bind]
      cases hpu1 : parseUnary (xs.drop (p + 3)) with
      | none => simp [Option.bind]
      | some pv1 =>
          rcases pv1 with ⟨i, tail⟩
          obtain ⟨rfl, _⟩ := parseUnary_drop_eq hpu1
          have hu2 := parseUnaryHFS_nat xs (p + 3 + i + 1)
          dsimp only [Option.bind]
          simp only [pi₁_pair, pi₂_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero,
            ne_eq, not_false_eq_true, true_and, hu2]
          cases hpu2 : parseUnary (xs.drop (p + 3 + i + 1)) with
          | none => simp [Option.bind]
          | some pv2 =>
              rcases pv2 with ⟨j, rest⟩
              dsimp only [Option.bind, pure]
              simp only [pi₁_pair, pi₂_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero,
                ne_eq, not_false_eq_true, true_and, Gate.valid, Bool.and_eq_true, decide_eq_true_eq,
                encodeGateNat, encodeGate, List.length_append, List.length_cons,
                List.length_nil, unary_length]
              by_cases hv : i < k ∧ j < k <;> simp [hv, Nat.add_assoc]
    · -- 101: oracle
      have htg : (gateTagHFS y p : Nat) = 6 := by simp [htg_eq, hb0, hb1, hb2]
      have hum := parseUnaryHFS_nat xs (p + 3)
      rw [parseGateHFS]
      simp only [htg, OfNat.ofNat, Zero.zero, One.one, natCast_nat, ↓reduceIte,
        show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide,
        show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide]
      simp only [parseOracleGateHFS, sub_nat_eq, y, hum, parseGate, bind]
      cases hpum : parseUnary (xs.drop (p + 3)) with
      | none => simp [Option.bind]
      | some pvm =>
          rcases pvm with ⟨m, tail⟩
          obtain ⟨rfl, _⟩ := parseUnary_drop_eq hpum
          have huf := parseFieldsHFS_nat xs (p + 3 + m + 1) m
          dsimp only [Option.bind]
          simp only [pi₁_pair, pi₂_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero,
            ne_eq, not_false_eq_true, true_and, huf]
          cases hpuf : parseFields m (xs.drop (p + 3 + m + 1)) with
          | none => simp [Option.bind]
          | some pvf =>
              rcases pvf with ⟨is, rest⟩
              obtain ⟨hlen_is, _⟩ := parseFields_drop_eq hpuf
              subst hlen_is
              dsimp only [Option.bind, pure]
              simp only [pi₁_pair, pi₂_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero,
                ne_eq, not_false_eq_true, true_and, allLt_encodeNatSeq, Gate.valid, encodeGateNat,
                encodeGate, List.length_append, List.length_cons, List.length_nil,
                unary_length]
              by_cases hv : (is.all fun i => decide (i < k)) = true <;> simp [hv, Nat.add_assoc]
    · simp [parseGateHFS, show (gateTagHFS y p : Nat) = 7 by simp [htg_eq, hb0, hb1, hb2], parseGate, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
    · simp [parseGateHFS, show (gateTagHFS y p : Nat) = 8 by simp [htg_eq, hb0, hb1, hb2], parseGate, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  · have hlt3 : (xs.drop p).length < 3 := by simp; omega
    have hpnone : parseGate (xs.drop p) = none := by
      rcases hrem : xs.drop p with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _⟩⟩⟩
      · rfl
      · cases b0 <;> rfl
      · cases b0 <;> cases b1 <;> rfl
      · rw [hrem] at hlt3; simp at hlt3; omega
    have hp3_nf : ¬@LE.le Nat instLE_foundation (p + 3) (lh y) := by
      rw [Arithmetic.le_def, hly]; omega
    have htg0 : (gateTagHFS y p : Nat) = 0 := by
      simp [gateTagHFS, OfNat.ofNat, Zero.zero, One.one, natCast_nat, hp3_nf]
    simp [parseGateHFS, htg0, hpnone, OfNat.ofNat, Zero.zero, One.one, natCast_nat]

private theorem parseGates_succ_snoc (G : Nat) (s : List Bool) :
    parseGates (G + 1) s =
      ((parseGates G s).bind fun p1 =>
        (parseGate p1.2).map fun p2 => (p1.1 ++ [p2.1], p2.2)) := by
  induction G generalizing s with
  | zero =>
      simp only [parseGates, bind, Option.bind, pure, Option.map]
      cases parseGate s <;> rfl
  | succ G ih =>
      conv_lhs => rw [parseGates]
      conv_rhs => rw [parseGates]
      cases parseGate s with
      | none => rfl
      | some gr =>
          rcases gr with ⟨g0, t0⟩
          dsimp only [bind, Option.bind]
          rw [ih t0]
          cases parseGates G t0 with
          | none => rfl
          | some gsr =>
              rcases gsr with ⟨gs, tail⟩
              dsimp only [bind, Option.bind, pure, Option.map]
              cases parseGate tail <;> rfl

private theorem parseGates_drop_eq {G : Nat} {xs : List Bool} {p : Nat} {gs : List Gate} {rest : List Bool}
    (h : parseGates G (xs.drop p) = some (gs, rest)) :
    gs.length = G ∧ rest = xs.drop (p + (encodeGates gs).length) := by
  obtain ⟨hlen, hs⟩ := parseGates_sound G (xs.drop p) gs rest h
  refine ⟨hlen, ?_⟩
  have hdr : (xs.drop p).drop (encodeGates gs).length = rest := by
    rw [hs, List.drop_left]
  simpa [List.drop_drop] using hdr.symm

private theorem parseGatesHFS_nat (xs : List Bool) (vc p0 G : Nat) :
    (parseGatesHFS (encodeWordNat xs : Nat) vc p0 G : Nat) =
      match parseGates G (xs.drop p0) with
      | none => 0
      | some (gs, _) =>
          if ∀ (i : Nat) (hi : i < gs.length), Gate.valid vc i gs[i] = true then
            (⟪encodeGatesNat gs, p0 + (encodeGates gs).length⟫ : Nat) + 1
          else 0 := by
  set y : Nat := encodeWordNat xs
  induction G with
  | zero =>
      simp [parseGatesHFS, parseGatesConstruction, parseGates,
        encodeGatesNat, encodeGates]
  | succ G ih =>
      rw [show parseGatesHFS (V := Nat) y vc p0 (G + 1) =
        parseGatesStep (V := Nat) y vc G (parseGatesHFS (V := Nat) y vc p0 G) by
          simp [parseGatesHFS, parseGatesConstruction]]
      rw [ih, parseGates_succ_snoc]
      cases hpgs : parseGates G (xs.drop p0) with
      | none => simp [parseGatesStep, Option.bind]
      | some gsr =>
          rcases gsr with ⟨gs, tail⟩
          obtain ⟨hlen_gs, rfl⟩ := parseGates_drop_eq hpgs
          dsimp only [Option.bind]
          split_ifs with hall
          · have hpg : parseGateHFS (V := Nat) y vc G (p0 + (encodeGates gs).length) = _ :=
              parseGateHFS_nat xs vc G (p0 + (encodeGates gs).length)
            have hstep : parseGatesStep (V := Nat) y vc G ((⟪encodeGatesNat gs, p0 + (encodeGates gs).length⟫ : Nat) + 1) =
                (let gr := parseGateHFS (V := Nat) y vc G (p0 + (encodeGates gs).length)
                 if gr = 0 then 0 else (⟪encodeGatesNat gs ⁀' π₁ (gr - 1), π₂ (gr - 1)⟫ : Nat) + 1) := by
              simp [parseGatesStep, sub_nat_eq]
            rw [hstep, hpg]
            cases hgate : parseGate (xs.drop (p0 + (encodeGates gs).length)) with
            | none => simp [Option.map]
            | some gr =>
                rcases gr with ⟨g, rest⟩
                dsimp only [Option.map]
                cases hgv : g.valid vc G with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    split_ifs with hbad
                    · exfalso
                      have hlast := hbad gs.length (by simp)
                      simp [hlen_gs, hgv] at hlast
                    · rfl
                | true =>
                    simp only [↓reduceIte, Nat.add_one_ne_zero, sub_nat_eq, Nat.add_sub_cancel, pi₁_pair, pi₂_pair]
                    split_ifs with hall'
                    · simp [encodeGatesNat, encodeNatSeq_snoc, encodeGates, Nat.add_assoc]
                    · exfalso; apply hall'
                      intro i hi
                      simp only [List.length_append, List.length_singleton] at hi
                      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
                      · simpa [List.getElem_append_left hlt] using hall i hlt
                      · simpa [hlen_gs] using hgv
          · have hstep0 : parseGatesStep (V := Nat) y vc G 0 = 0 := by simp [parseGatesStep]
            rw [hstep0]
            cases parseGate (xs.drop (p0 + (encodeGates gs).length)) with
            | none => simp [Option.map]
            | some gr =>
                rcases gr with ⟨g, rest⟩
                dsimp only [Option.map]
                split_ifs with hbad
                · exfalso; apply hall; intro i hi
                  have := hbad i (by simp; omega)
                  simpa [List.getElem_append_left hi] using this
                · rfl

private theorem parseCircuitHFS_nat (xs : List Bool) :
    (parseCircuitHFS (encodeWordNat xs : Nat) : Nat) =
      match OracleCircuit.parse xs with
      | none => 0
      | some c => (pack c.varCount c.output (encodeGatesNat c.gates) : Nat) + 1 := by
  have hnorm : WordNormalization.norm (encodeWordNat xs : Nat) = encodeWordNat xs := by
    rw [encodeWordNat_eq]; exact norm_encodeWord xs
  have hly : (lh (encodeWordNat xs : Nat) : Nat) = xs.length := by
    simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) xs
  unfold parseCircuitHFS
  simp only [hnorm, hly, sub_nat_eq, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  unfold OracleCircuit.parse parseRaw
  have hr1 := parseUnaryHFS_nat xs 0
  simp only [List.drop_zero, Nat.zero_add] at hr1
  rw [hr1]
  cases hp1 : parseUnary xs with
  | none => simp [bind, Option.bind]
  | some pv1 =>
      rcases pv1 with ⟨vc, t1⟩
      obtain ⟨rfl, _⟩ := parseUnary_drop_eq (p := 0) (by simpa using hp1)
      dsimp only [bind, Option.bind]
      simp only [Nat.zero_add, Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
        ne_eq, not_false_eq_true, true_and]
      have hr2 := parseUnaryHFS_nat xs (vc + 1)
      rw [hr2]
      cases hp2 : parseUnary (xs.drop (vc + 1)) with
      | none => simp [bind, Option.bind]
      | some pv2 =>
          rcases pv2 with ⟨G, t2⟩
          obtain ⟨rfl, _⟩ := parseUnary_drop_eq hp2
          dsimp only [bind, Option.bind]
          simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
            ne_eq, not_false_eq_true, true_and]
          have hr3 := parseUnaryHFS_nat xs (vc + 1 + G + 1)
          rw [hr3]
          cases hp3 : parseUnary (xs.drop (vc + 1 + G + 1)) with
          | none => simp [bind, Option.bind]
          | some pv3 =>
              rcases pv3 with ⟨out, t3⟩
              obtain ⟨rfl, _⟩ := parseUnary_drop_eq hp3
              dsimp only [bind, Option.bind]
              simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₁_pair, pi₂_pair,
                ne_eq, not_false_eq_true, true_and]
              have hr4 := parseGatesHFS_nat xs vc (vc + 1 + G + 1 + out + 1) G
              rw [hr4]
              cases hp4 : parseGates G (xs.drop (vc + 1 + G + 1 + out + 1)) with
              | none => simp [bind, Option.bind]
              | some pv4 =>
                  rcases pv4 with ⟨gs, rest⟩
                  obtain ⟨hlen_gs, rfl⟩ := parseGates_drop_eq hp4
                  dsimp only [bind, Option.bind, pure]
                  have hlgs : (lh (encodeGatesNat gs : Nat) : Nat) = G := by
                    rw [← hlen_gs]
                    simpa [encodeGatesNat] using (encodeNatSeq_spec (gs.map encodeGateNat)).2.1
                  by_cases hall : ∀ (i : Nat) (hi : i < gs.length), Gate.valid vc i gs[i] = true
                  · simp only [hall, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
                      pi₁_pair, pi₂_pair, ne_eq, not_false_eq_true, true_and, hlgs, and_true]
                    by_cases hrest : xs.drop (vc + 1 + G + 1 + out + 1 + (encodeGates gs).length) = []
                    · have heq_len : vc + 1 + G + 1 + out + 1 + (encodeGates gs).length = xs.length := by
                        have := List.drop_eq_nil_iff.mp hrest
                        have hle4 : vc + 1 + G + 1 + out + 1 + (encodeGates gs).length ≤ xs.length := by
                          obtain ⟨_, hs4⟩ := parseGates_sound G _ gs _ hp4
                          have := congrArg List.length hs4
                          simp only [List.length_drop, List.length_append] at this
                          omega
                        omega
                      have hwf_iff : (Circuit.mk vc gs out).WellFormed ↔ out < G := by
                        simp only [Circuit.WellFormed, hlen_gs]
                        exact ⟨fun h => h.1, fun hout => ⟨hout, fun ⟨i, hi⟩ => hall i (hlen_gs ▸ hi)⟩⟩
                      by_cases hout : out < G <;> simp [Option.bind, hrest, heq_len, hwf_iff, hout, hlgs]
                    · have hne_len : vc + 1 + G + 1 + out + 1 + (encodeGates gs).length ≠ xs.length := by
                        intro heq; exact hrest (List.drop_eq_nil_iff.mpr (by omega))
                      simp [Option.bind, hrest, hne_len]
                  · simp only [hall, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
                    by_cases hrest : xs.drop (vc + 1 + G + 1 + out + 1 + (encodeGates gs).length) = []
                    · have hnwf : ¬(Circuit.mk vc gs out).WellFormed := by
                        rintro ⟨_, hwf_g⟩; apply hall; intro i hi
                        exact hwf_g ⟨i, hi⟩
                      simp [Option.bind, hrest, hnwf]
                    · simp [Option.bind, hrest]

private theorem projectBitsHFS_nat (gvals : List Bool) (is : List Nat) (idx : Nat)
    (hidx : idx ≤ gvals.length) (hall : ∀ u ∈ is, u < idx) :
    (projectBitsHFS (encodeWordNat gvals : Nat) (encodeNatSeq is : Nat) idx : Nat) =
      encodeWordNat (is.map (OracleCircuit.lookup gvals)) := by
  obtain ⟨_, hl_is, hz_is⟩ := encodeNatSeq_spec is
  rw [projectBitsHFS, hl_is, encodeWordNat_eq (is.map (OracleCircuit.lookup gvals)), encodeWord]
  suffices ∀ (k : Nat), k ≤ is.length →
      (projectBitsIter (V := Nat) (encodeWordNat gvals) (encodeNatSeq is) idx k : Nat) =
        encodeFrom (V := Nat) 0 ((is.take k).map (OracleCircuit.lookup gvals)) by
    simpa using this is.length (le_refl _)
  intro k; induction k with
  | zero => intro _; simp [projectBitsIter, projectBitsConstruction]
  | succ k ih =>
      intro hk
      have hk_lt : k < is.length := by omega
      have hu_lt : is[k] < idx := hall is[k] (List.getElem_mem hk_lt)
      have hu_gv : is[k] < gvals.length := Nat.lt_of_lt_of_le hu_lt hidx
      rw [show projectBitsIter (V := Nat) (encodeWordNat gvals) (encodeNatSeq is) idx (k + 1) =
        projectBitsStep (V := Nat) (encodeWordNat gvals) (encodeNatSeq is) idx k
          (projectBitsIter (V := Nat) (encodeWordNat gvals) (encodeNatSeq is) idx k) by
            simp [projectBitsIter, projectBitsConstruction],
        ih (Nat.le_of_lt hk_lt), List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.map_append, List.map_singleton, encodeFrom_append]
      simp only [projectBitsStep, hz_is k hk_lt, hu_lt, true_and, znth_encodeWordNat gvals hu_gv,
        OracleCircuit.lookup, List.getElem?_eq_getElem hu_gv, Option.getD_some, encodeFrom, List.foldl]
      cases gvals[is[k]] <;> rfl

end HFSCircuitNatCorrespondence

/-! ### Section 4.3: General First-Order Oracle Circuit-SAT and Certificates -/

section OracleCertificateFormulas
set_option linter.unusedSimpArgs false

/-- Single-gate local evaluation relation on HFS gate `g = ⟪tg, arg⟫` at topological index `idx`. -/
def gateStepRel (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 5 :=
  “b z vs idx g. ∃ tg arg, !pi₁Def.val tg g ∧ !pi₂Def.val arg g ∧
    ((tg = 0 ∧ b = 0) ∨
     (tg = 1 ∧ b = 1) ∨
     (tg = 2 ∧ ∃ bz, !znthDef.val bz z arg ∧ ((bz = 1 ∧ b = 1) ∨ (bz ≠ 1 ∧ b = 0))) ∨
     (tg = 3 ∧ ((idx ≤ arg ∧ b = 1) ∨
       (arg < idx ∧ ∃ bu, !znthDef.val bu vs arg ∧ ((bu = 1 ∧ b = 0) ∨ (bu ≠ 1 ∧ b = 1))))) ∨
     (tg = 4 ∧ ∃ i j bi bj, !pi₁Def.val i arg ∧ !pi₂Def.val j arg ∧
       !znthDef.val bi vs i ∧ !znthDef.val bj vs j ∧
       ((i < idx ∧ j < idx ∧ bi = 1 ∧ bj = 1 ∧ b = 1) ∨
        (¬(i < idx ∧ j < idx ∧ bi = 1 ∧ bj = 1) ∧ b = 0))) ∨
     (¬(tg = 0 ∨ tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4) ∧ ∃ q,
       !projectBitsHFSDef.val q vs arg idx ∧ ((!O q ∧ b = 1) ∨ (¬!O q ∧ b = 0))))”

/-- Local gate-value consistency of HFS binary word `vs` of length `k` on gate sequence `gs`
under assignment `z` and first-order oracle `O`. -/
def gateValsConsistentRel (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  “k gs z vs. !WordNormalization.wordDef.val vs ∧ !lhDef.val k vs ∧
    ∀ idx < k, ∃ g b, !znthDef.val g gs idx ∧ !znthDef.val b vs idx ∧ !(gateStepRel O) b z vs idx g”

/-- First-order arithmetic `OracleCircuit.Sat` formula parameterized by an arbitrary
oracle formula `O: ArithmeticSemisentence 1`, expressed via `LocalValid` local gate-witnesses. -/
def oracleCircuitSat (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. ∃ pc c vc out gs G z vs,
    !parseCircuitHFSDef.val pc x ∧ pc ≠ 0 ∧ !subDef.val c pc 1 ∧
    !programDef.val vc c ∧ !coefficientDef.val out c ∧ !exponentDef.val gs c ∧ !lhDef.val G gs ∧
    !WordNormalization.wordDef.val z ∧ !lhDef.val vc z ∧
    !(gateValsConsistentRel O) G gs z vs ∧ !znthDef.val 1 vs out”

/-- Clocked Boolean evaluation relation `R_O(w, x, b)` for packed oracle-machine candidate
`w = ⟪e, ⟪c, k⟫⟫` under polynomial clock `c * (length x + 1)^k`. -/
def oracleRelation (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  “w x b. b < 2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧
    !(oracleRunTrace O) (b + 1) e x t”

/-- Specified-candidate `(e, c, k)` certificate formula for `oracleCircuitSat O`. -/
def oracleSpecCert (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  PNP.LanguageTransport.certificate (oracleRelation O) (oracleCircuitSat O)

/-- Fixed-program existential-clock certificate `∃ c k, oracleSpecCert O ⟪e, ⟪c, k⟫⟫`. -/
def oracleRawPsi (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef.val w e c k ∧ !(oracleSpecCert O) w”

/-- Unconditional correctness of raw oracle program `e` on `oracleCircuitSat O`
(halting at *some* fuel on every input with the right Boolean answer). -/
def oracleCorrect (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “e. ∀ x, (!(oracleCircuitSat O) x → ∃ t, !(oracleRunTrace O) 2 e x t) ∧
    (¬!(oracleCircuitSat O) x → ∃ t, !(oracleRunTrace O) 1 e x t)”

/-- Polynomial-time Boolean halting of raw oracle program `e` (independent of correctness). -/
def oraclePolytime (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef.val w e c k ∧ ∀ x, (!(oracleRelation O) w x 0 ∨ !(oracleRelation O) w x 1)”

/-- Bijective dyadic (`wordUnrankHFS`) presentation of `oracleSpecCert O`. -/
def dyadicOracleSpecCert (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “w. ∀ r, ∃ y, !wordUnrankHFSDef.val y r ∧
    ((!(oracleCircuitSat O) y → !(oracleRelation O) w y 1) ∧
     (¬!(oracleCircuitSat O) y → !(oracleRelation O) w y 0))”

section OracleCertificateModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
/-- Semantic single-gate evaluator in a model `V ⊧ 𝗜𝚺₁` for an HFS gate `g = ⟪tg, arg⟫`
at topological index `idx` under input assignment `z`, gate-value prefix `vs`, and first-order
oracle formula `O`. -/
noncomputable def evalGatePropV (O : ArithmeticSemisentence 1) (z vs idx g : V) : V :=
  let tg := π₁ g; let arg := π₂ g
  if tg = 0 then 0
  else if tg = 1 then 1
  else if tg = 2 then (if znth z arg = 1 then 1 else 0)
  else if tg = 3 then (if idx ≤ arg then 1 else if znth vs arg = 1 then 0 else 1)
  else if tg = 4 then
    (if π₁ arg < idx ∧ π₂ arg < idx ∧ znth vs (π₁ arg) = 1 ∧ znth vs (π₂ arg) = 1 then 1 else 0)
  else (if O.Evalb ![projectBitsHFS vs arg idx] then 1 else 0)

/-- `evalGatePropV` always evaluates to a bit (`< 2`). -/
theorem evalGatePropV_lt_two (O : ArithmeticSemisentence 1) (z vs idx g : V) :
    evalGatePropV O z vs idx g < 2 := by
  classical
  have h02 : (0 : V) < 2 := Arithmetic.two_pos
  have h12 : (1 : V) < 2 := one_lt_two
  unfold evalGatePropV; dsimp only
  repeat first | exact h02 | exact h12 | apply ite_lt_two

/-- `evalGatePropV O z vs idx g` depends on `vs` only through wire indices strictly
below `idx`. -/
theorem evalGatePropV_congr_lt {O : ArithmeticSemisentence 1} {z vs₁ vs₂ idx g : V}
    (h : ∀ u < idx, znth vs₁ u = znth vs₂ u) :
    evalGatePropV O z vs₁ idx g = evalGatePropV O z vs₂ idx g := by
  classical
  unfold evalGatePropV; dsimp only
  by_cases h0 : π₁ g = 0; · simp [h0]
  by_cases h1 : π₁ g = 1; · simp [h0, h1]
  by_cases h2 : π₁ g = 2; · simp [h0, h1, h2]
  by_cases h3 : π₁ g = 3
  · by_cases hle : idx ≤ π₂ g
    · simp [h0, h1, h2, h3, hle]
    · rw [h (π₂ g) (lt_of_not_ge hle)]
      simp [h0, h1, h2, h3, hle]
  by_cases h4 : π₁ g = 4
  · by_cases hc : π₁ (π₂ g) < idx ∧ π₂ (π₂ g) < idx
    · rw [h _ hc.1, h _ hc.2]
      simp [h0, h1, h2, h3, h4, hc.1, hc.2]
    · have hnc1 : ¬(π₁ (π₂ g) < idx ∧ π₂ (π₂ g) < idx ∧ znth vs₁ (π₁ (π₂ g)) = 1 ∧ znth vs₁ (π₂ (π₂ g)) = 1) :=
        fun hh => hc ⟨hh.1, hh.2.1⟩
      have hnc2 : ¬(π₁ (π₂ g) < idx ∧ π₂ (π₂ g) < idx ∧ znth vs₂ (π₁ (π₂ g)) = 1 ∧ znth vs₂ (π₂ (π₂ g)) = 1) :=
        fun hh => hc ⟨hh.1, hh.2.1⟩
      simp [h0, h1, h2, h3, h4, hnc1, hnc2]
  · rw [projectBitsHFS_congr_lt h]
    simp [h0, h1, h2, h3, h4]

/-- Appending a new gate value to a sequence `vs` with `idx ≤ lh vs` does not affect
`evalGatePropV` at index `idx`. -/
theorem evalGatePropV_append_eq {O : ArithmeticSemisentence 1} {z vs a idx g : V}
    (hseq : Seq vs) (hidx : idx ≤ lh vs) :
    evalGatePropV O z (vs ⁀' a) idx g = evalGatePropV O z vs idx g :=
  evalGatePropV_congr_lt fun _ hu => znth_append_old hseq (lt_of_lt_of_le hu hidx) a

private theorem gateStep_body_iff {O : ArithmeticSemisentence 1} {Ppos Pneg : V → Prop}
    {b z vs idx g : V} {tg3_le : V → Prop}
    (hP : ∀ q, WordNormalization.Word q → (O.Evalb ![q] ↔ Ppos q) ∧ (¬O.Evalb ![q] ↔ Pneg q))
    (htg3 : ∀ arg, tg3_le arg ↔ idx ≤ arg) :
    (∃ tg arg, tg = π₁ g ∧ arg = π₂ g ∧
      ((tg = 0 ∧ b = 0) ∨
       (tg = 1 ∧ b = 1) ∨
       (tg = 2 ∧ ∃ bz, bz = znth z arg ∧ ((bz = 1 ∧ b = 1) ∨ (bz ≠ 1 ∧ b = 0))) ∨
       (tg = 3 ∧ ((tg3_le arg ∧ b = 1) ∨
         (arg < idx ∧ ∃ bu, bu = znth vs arg ∧ ((bu = 1 ∧ b = 0) ∨ (bu ≠ 1 ∧ b = 1))))) ∨
       (tg = 4 ∧ ∃ i j bi bj, i = π₁ arg ∧ j = π₂ arg ∧ bi = znth vs i ∧ bj = znth vs j ∧
         ((i < idx ∧ j < idx ∧ bi = 1 ∧ bj = 1 ∧ b = 1) ∨
          (¬(i < idx ∧ j < idx ∧ bi = 1 ∧ bj = 1) ∧ b = 0))) ∨
       (¬(tg = 0 ∨ tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4) ∧ ∃ q, q = projectBitsHFS vs arg idx ∧
         ((Ppos q ∧ b = 1) ∨ (Pneg q ∧ b = 0))))) ↔
    b = evalGatePropV O z vs idx g := by
  classical
  have h1 : ∀ {P : V → V → Prop}, (∃ tg arg, tg = π₁ g ∧ arg = π₂ g ∧ P tg arg) ↔ P (π₁ g) (π₂ g) :=
    ⟨fun ⟨_, _, h1, h2, hp⟩ => h1 ▸ h2 ▸ hp, fun hp => ⟨_, _, rfl, rfl, hp⟩⟩
  rw [h1]; unfold evalGatePropV; dsimp only
  by_cases h0 : π₁ g = 0; · simp [h0]
  by_cases h1 : π₁ g = 1; · simp [h0, h1]
  by_cases h2 : π₁ g = 2
  · simp only [h0, h1, false_and, false_or, ↓reduceIte]
    simp only [h2, show (2 : V) ≠ 3 by norm_num, show (2 : V) ≠ 4 by norm_num, true_and, false_and, or_false,
      ↓reduceIte, true_or, or_true, not_true_eq_false]
    exact ⟨fun ⟨_, h, hb⟩ => h ▸ ite_iff.mp hb, fun hr => ⟨_, rfl, ite_iff.mpr hr⟩⟩
  by_cases h3 : π₁ g = 3
  · simp only [h0, h1, h2, false_and, false_or, ↓reduceIte]
    simp only [h3, show (3 : V) ≠ 4 by norm_num, true_and, false_and, or_false,
      ↓reduceIte, true_or, or_true, not_true_eq_false, htg3]
    by_cases hle : idx ≤ π₂ g
    · simp [hle, not_lt_of_ge hle]
    · simp only [hle, lt_of_not_ge hle, false_and, false_or, true_and, ↓reduceIte]
      exact ⟨fun ⟨_, h, hb⟩ => h ▸ ite_iff.mp hb, fun hr => ⟨_, rfl, ite_iff.mpr hr⟩⟩
  by_cases h4 : π₁ g = 4
  · simp only [h0, h1, h2, h3, false_and, false_or, ↓reduceIte]
    simp only [h4, true_and, false_and, or_false, ↓reduceIte, true_or, or_true, not_true_eq_false]
    exact ⟨by unfold_ex_bwd; exact ite4_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite4_iff.mpr hr⟩
  · simp only [h0, h1, h2, h3, h4, false_and, false_or, true_and, ↓reduceIte, or_false, not_false_eq_true]
    have hq := hP (projectBitsHFS vs (π₂ g) idx) (projectBitsHFS_word vs (π₂ g) idx)
    constructor
    · rintro ⟨_, rfl, hb⟩; rw [← hq.1, ← hq.2] at hb; exact ite_iff.mp hb
    · intro hr; exact ⟨_, rfl, by rw [← hq.1, ← hq.2]; exact ite_iff.mpr hr⟩

/-- Semantic characterization of `gateStepRel O` in any model `V ⊧ 𝗜𝚺₁`: it holds
on `(b, z, vs, idx, g)` iff `b = evalGatePropV O z vs idx g`. -/
@[simp] theorem gateStepRel_eval (O : ArithmeticSemisentence 1) (b z vs idx g : V) :
    (gateStepRel O).Evalb ![b, z, vs, idx, g] ↔ b = evalGatePropV O z vs idx g := by
  unfold gateStepRel; eval_sigma
  simp only [projectBitsHFSDef_eval, Matrix.constant_eq_singleton]
  exact gateStep_body_iff (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) (fun _ => Iff.rfl)

/-- Semantic gate-value consistency predicate in `V`: `vs` is an HFS binary word of
length `k` whose `idx`-th bit equals `evalGatePropV O z vs idx (znth gs idx)` for every
`idx < k`. -/
def GateValsConsistent (O : ArithmeticSemisentence 1) (gs z k vs : V) : Prop :=
  WordNormalization.Word vs ∧ lh vs = k ∧
    ∀ idx < k, znth vs idx = evalGatePropV O z vs idx (znth gs idx)

/-- Semantic characterization of `gateValsConsistentRel O` in any model `V ⊧ 𝗜𝚺₁`. -/
@[simp] theorem gateValsConsistentRel_eval (O : ArithmeticSemisentence 1) (k gs z vs : V) :
    (gateValsConsistentRel O).Evalb ![k, gs, z, vs] ↔ GateValsConsistent O gs z k vs := by
  simp only [gateValsConsistentRel, GateValsConsistent, Semiformula.Evalb]
  simp [Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three, fun_eq_vec_five, eq_comm]

/-- Uniqueness of consistent gate-value vectors in `𝗜𝚺₁`: two words satisfying
`GateValsConsistent O gs z k` are equal. -/
theorem gateValsConsistent_unique {O : ArithmeticSemisentence 1} {gs z k vs₁ vs₂ : V}
    (h₁ : GateValsConsistent O gs z k vs₁) (h₂ : GateValsConsistent O gs z k vs₂) :
    vs₁ = vs₂ := by
  have hall : ∀ u, u ≤ k → ∀ i < u, znth vs₁ i = znth vs₂ i := by
    intro u; induction u using ISigma1.pi1_succ_induction
    · definability
    case zero => intro _ i hi; exact False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)
    case succ u ih =>
      intro hu i hi
      have huk : u < k := lt_of_lt_of_le (lt_add_one u) hu
      have ih' := ih (le_of_lt huk)
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt | rfl
      · exact ih' i hlt
      · exact (h₁.2.2 i huk).trans ((evalGatePropV_congr_lt ih').trans (h₂.2.2 i huk).symm)
  apply h₁.1.1.lh_ext h₂.1.1 (h₁.2.1.trans h₂.2.1.symm)
  intro i a b ha hb
  have hz := hall k (le_refl k) i (h₁.2.1 ▸ h₁.1.1.lt_lh_of_mem ha)
  rwa [h₁.1.1.znth_eq_of_mem ha, h₂.1.1.znth_eq_of_mem hb] at hz

/-- Existence of a consistent gate-value vector of length `k` for any `(O, gs, z)` in
every model of `Peano` (proved by full induction over `k` because `O` has arbitrary quantifier
complexity). -/
theorem gateValsConsistent_exists [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) (gs z k : V) :
    ∃ vs, GateValsConsistent O gs z k vs := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let F : ArithmeticSemisentence 3 := “k gs z. ∃ vs, !(gateValsConsistentRel O) k gs z vs”
  have hF : ∀ n : V, F.Evalb ![n, gs, z] ↔ ∃ vs, GateValsConsistent O gs z n vs := fun n => by
    simp [F, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
  apply (hF k).mp
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0, &0, &1] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ) (P := fun n : V => F.Evalb ![n, gs, z])
  · refine ⟨fun i => if i = 0 then gs else z, φ, by trivial, ?_⟩
    intro n; simp [φ, Semiformula.eval_rew, Matrix.fun_eq_vec_three, Empty.eq_elim]
  · apply (hF 0).mpr
    have hz0 : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
    exact ⟨0, word_zero, hz0, fun idx hidx => False.elim ((not_lt_of_ge (Arithmetic.zero_le idx)) hidx)⟩
  · intro n hn
    obtain ⟨vs, hw, hlh, hstep⟩ := (hF n).mp hn
    apply (hF (n + 1)).mpr
    let b := evalGatePropV O z vs n (znth gs n)
    refine ⟨vs ⁀' b, hw.append (evalGatePropV_lt_two O z vs n (znth gs n)),
      by simpa [hlh] using hw.1.lh_seqCons b, ?_⟩
    intro idx hidx
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hidx) with hlt | rfl
    · have hlt_lh : idx < lh vs := hlh ▸ hlt
      rw [znth_append_old hw.1 hlt_lh, hstep idx hlt,
        evalGatePropV_append_eq hw.1 (le_of_lt hlt_lh)]
    · rw [show znth (vs ⁀' b) idx = b from hlh ▸ znth_append_last hw.1 b,
        evalGatePropV_append_eq hw.1 (hlh ▸ le_refl idx)]

private theorem oracleCircuitSat_body_iff {O : ArithmeticSemisentence 1} {x : V} :
    (∃ pc c vc out gs G z vs,
      pc = parseCircuitHFS x ∧ pc ≠ 0 ∧ c = pc - 1 ∧
      vc = program c ∧ out = coefficient c ∧ gs = exponent c ∧ G = lh gs ∧
      WordNormalization.Word z ∧ vc = lh z ∧
      GateValsConsistent O gs z G vs ∧ (1 : V) = znth vs out) ↔
      ∃ c, parseCircuitHFS x = c + 1 ∧
        ∃ z, WordNormalization.Word z ∧ lh z = program c ∧
          ∃ vs, GateValsConsistent O (exponent c) z (lh (exponent c)) vs ∧
            znth vs (coefficient c) = 1 := by
  constructor
  · rintro ⟨_, _, _, _, _, _, z, vs, rfl, hpc, rfl, rfl, rfl, rfl, rfl, hz, hlz, hgvc, h1⟩
    obtain ⟨c, hc⟩ := (zero_or_succ (parseCircuitHFS x)).resolve_left hpc
    rw [hc, add_sub_self] at hlz hgvc h1
    exact ⟨c, hc, z, hz, hlz.symm, vs, hgvc, h1.symm⟩
  · rintro ⟨c, hc, z, hz, hlz, vs, hgvc, h1⟩
    exact ⟨_, _, _, _, _, _, z, vs, rfl, by rw [hc]; simp, rfl, rfl, rfl, rfl, rfl, hz,
      by rw [hc, add_sub_self, hlz], by simpa [hc] using hgvc, by simpa [hc] using h1.symm⟩

/-- Semantic unfolding of `oracleCircuitSat O` in any model `V ⊧ 𝗜𝚺₁`: `x` parses via
`parseCircuitHFS` to `c + 1` admitting a variable assignment `z` of length `program c` and a
consistent gate-value word `vs` with `znth vs (coefficient c) = 1`. -/
@[simp] theorem oracleCircuitSat_eval (O : ArithmeticSemisentence 1) (x : V) :
    (oracleCircuitSat O).Evalb ![x] ↔
      ∃ c, parseCircuitHFS x = c + 1 ∧
        ∃ z, WordNormalization.Word z ∧ lh z = program c ∧
          ∃ vs, GateValsConsistent O (exponent c) z (lh (exponent c)) vs ∧
            znth vs (coefficient c) = 1 := by
  unfold oracleCircuitSat; eval_sigma
  simp only [parseCircuitHFSDef_eval, gateValsConsistentRel_eval]
  exact oracleCircuitSat_body_iff

/-- `oracleCircuitSat O` is invariant under `WordNormalization.norm`. -/
@[simp] theorem oracleCircuitSat_norm (O : ArithmeticSemisentence 1) (x : V) :
    (oracleCircuitSat O).Evalb ![WordNormalization.norm x] ↔ (oracleCircuitSat O).Evalb ![x] := by
  simp [oracleCircuitSat_eval]

/-- The initial oracle-machine configuration `initOracle x` is invariant under
`WordNormalization.norm`. -/
@[simp] theorem initOracle_norm (x : V) : initOracle (WordNormalization.norm x) = initOracle x := by
  simp [initOracle]

/-- `IsOracleTrace O e x t tr` is invariant under normalizing `x`. -/
@[simp] theorem isOracleTrace_norm (O : ArithmeticSemisentence 1) (e x t tr : V) :
    IsOracleTrace O e (WordNormalization.norm x) t tr ↔ IsOracleTrace O e x t tr := by
  simp [IsOracleTrace]

/-- `oracleRunTrace O` is invariant under normalizing the input word `x`. -/
@[simp] theorem oracleRunTrace_norm (O : ArithmeticSemisentence 1) (z e x t : V) :
    (oracleRunTrace O).Evalb ![z, e, WordNormalization.norm x, t] ↔
      (oracleRunTrace O).Evalb ![z, e, x, t] := by
  simp [oracleRunTrace_eval]

/-- Semantic unfolding of `oracleRelation O` in any model `V ⊧ 𝗜𝚺₁`: `b < 2` and
`oracleRunTrace O` outputs `b + 1` for `program w` on `x` at fuel `clock w x`. -/
@[simp] theorem oracleRelation_eval (O : ArithmeticSemisentence 1) (w x b : V) :
    (oracleRelation O).Evalb ![w, x, b] ↔
      b < 2 ∧ (oracleRunTrace O).Evalb ![b + 1, program w, x, clock w x] := by
  simp [oracleRelation, Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three,
    Matrix.fun_eq_vec_four, -oracleRunTrace_eval]

/-- `oracleRelation O` is invariant under normalizing the input word `x`. -/
@[simp] theorem oracleRelation_norm (O : ArithmeticSemisentence 1) (w x b : V) :
    (oracleRelation O).Evalb ![w, WordNormalization.norm x, b] ↔
      (oracleRelation O).Evalb ![w, x, b] := by
  simp [oracleRelation_eval, -oracleRunTrace_eval]

/-- Semantic mutual exclusivity of `oracleRelation O`: no packed candidate `w` and
input `x` can satisfy both output `0` and output `1`. -/
theorem oracleRelation_exclusive (O : ArithmeticSemisentence 1) (w x : V) :
    ¬((oracleRelation O).Evalb ![w, x, 0] ∧ (oracleRelation O).Evalb ![w, x, 1]) := by
  rintro ⟨h0, h1⟩
  have hr0 : (oracleRunTrace O).Evalb ![1, program w, x, clock w x] := by
    simpa using ((oracleRelation_eval O w x 0).mp h0).2
  have hr1 : (oracleRunTrace O).Evalb ![2, program w, x, clock w x] := by
    simpa [one_add_one_eq_two] using ((oracleRelation_eval O w x 1).mp h1).2
  obtain ⟨_, tr₀, htr₀, ha₀⟩ := (oracleRunTrace_eval O 1 (program w) x (clock w x)).mp hr0
  obtain ⟨_, tr₁, htr₁, ha₁⟩ := (oracleRunTrace_eval O 2 (program w) x (clock w x)).mp hr1
  exact zero_ne_one (isOracleTrace_output_unique htr₀ htr₁
    (by simpa using ha₀.symm) (by simpa [one_add_one_eq_two] using ha₁.symm))

end OracleCertificateModel

/-- `Peano` proves that `oracleCircuitSat O` is invariant under
`WordNormalization.norm`. -/
theorem pa_oracleCircuitSat_normalization (O : ArithmeticSemisentence 1) :
    Peano ⊢ normalizationInvariant (oracleCircuitSat O) := by
  apply complete.{0} Peano _; intro M _ _
  simp [models_iff, normalizationInvariant, Semiformula.eval_substs, Rew.q_subst,
    Function.comp_def, Matrix.constant_eq_singleton]

/-- `Peano` proves that `oracleSpecCert O` is equivalent to the word-guarded
certificate `guardedCertificate (oracleRelation O) (oracleCircuitSat O)`. -/
theorem pa_oracleSpecCert_guarded (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ (oracleSpecCert O 🡘 guardedCertificate (oracleRelation O) (oracleCircuitSat O)) := by
  have hg := pa_guarded_certificate (oracleRelation O) (oracleCircuitSat O)
    (pa_oracleCircuitSat_normalization O)
  apply complete.{0} Peano _; intro M _ _
  have hgs := Theory.Proof.sound hg (pM M)
  simp [models_iff, oracleSpecCert, certificate_eval, guardedCertificate_eval,
    -oracleCircuitSat_eval, -oracleRelation_eval, -oracleRunTrace_eval] at hgs ⊢
  intro w; simpa [oracleRelation_norm, -oracleCircuitSat_eval, -oracleRelation_eval] using hgs w

/-- `Peano` proves that `oracleSpecCert O` is equivalent to its dyadic-rank
presentation `dyadicOracleSpecCert O`. -/
theorem pa_oracleSpecCert_dyadic (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ (oracleSpecCert O 🡘 dyadicOracleSpecCert O) := by
  apply complete.{0} Peano _; intro M _ _
  have hg := Theory.Proof.sound (pa_oracleSpecCert_guarded O) (pM M)
  simp [models_iff, -oracleCircuitSat_eval, -oracleRelation_eval] at hg ⊢
  intro w; rw [hg w]
  simp only [guardedCertificate_eval, dyadicOracleSpecCert]
  simp [Semiformula.eval_substs, Semiformula.Evalb, Matrix.constant_eq_singleton,
    ← Matrix.fun_eq_vec_two, ← Matrix.fun_eq_vec_three, numeral_eq_natCast,
    -oracleCircuitSat_eval, -oracleRelation_eval]
  constructor
  · intro h r; exact h (wordUnrankHFS r) (wordUnrankHFS_word r)
  · intro h x hx
    have hxr : wordUnrankHFS (wordRankHFS x) = x := by simp [norm_of_word hx]
    simpa [hxr, -oracleCircuitSat_eval, -oracleRelation_eval] using h (wordRankHFS x)

/-- `Peano` proves `PNP.DiagonalReduction.exclusive (oracleRelation O)`. -/
theorem pa_oracleRelation_exclusive (O : ArithmeticSemisentence 1) :
    Peano ⊢ PNP.DiagonalReduction.exclusive (oracleRelation O) := by
  apply complete.{0} Peano _; intro M _ _
  simp only [models_iff, PNP.DiagonalReduction.exclusive, Semiformula.eval_all,
    LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq]
  intro w x ⟨h0, h1⟩
  have h0' : (oracleRelation O).Evalb ![w, x, 0] := by
    simpa [Semiformula.Evalb, Semiformula.eval_substs, ← Matrix.fun_eq_vec_three,
      numeral_eq_natCast, -oracleRelation_eval] using h0
  have h1' : (oracleRelation O).Evalb ![w, x, 1] := by
    simpa [Semiformula.Evalb, Semiformula.eval_substs, ← Matrix.fun_eq_vec_three,
      numeral_eq_natCast, -oracleRelation_eval] using h1
  exact oracleRelation_exclusive O w x ⟨h0', h1'⟩

private theorem pa_agree_all1 {O₁ O₂ P₁ P₂ : ArithmeticSemisentence 1}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      (∀ q : M, WordNormalization.Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) →
      ∀ x : M, P₁.Evalb ![x] ↔ P₂.Evalb ![x]) :
    Peano ⊢ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
      ∀ x, (!P₁ x ↔ !P₂ x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using h M

private theorem model_oracleCircuitSat_transport {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {O₁ O₂ : ArithmeticSemisentence 1}
    (hag : ∀ q : M, WordNormalization.Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) (x : M) :
    (oracleCircuitSat O₁).Evalb ![x] ↔ (oracleCircuitSat O₂).Evalb ![x] := by
  have hstep : ∀ z vs idx g : M, evalGatePropV O₁ z vs idx g = evalGatePropV O₂ z vs idx g := by
    intro z vs idx g; classical
    simp only [evalGatePropV, propext (hag (projectBitsHFS vs (π₂ g) idx) (projectBitsHFS_word _ _ _))]
  have hgvc : ∀ gs z k vs : M, GateValsConsistent O₁ gs z k vs ↔ GateValsConsistent O₂ gs z k vs := by
    intro gs z k vs; simp only [GateValsConsistent, hstep]
  simp only [oracleCircuitSat_eval, hgvc]

private theorem model_oracleRelation_transport {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    {O₁ O₂ : ArithmeticSemisentence 1}
    (hag : ∀ q : M, WordNormalization.Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) (w x b : M) :
    (oracleRelation O₁).Evalb ![w, x, b] ↔ (oracleRelation O₂).Evalb ![w, x, b] := by
  have htr := Theory.Proof.sound (pa_oracle_trace_transport O₁ O₂) (pM M)
  have htr_m : ∀ e x0 t z : M, (oracleRunTrace O₁).Evalb ![z, e, x0, t] ↔ (oracleRunTrace O₂).Evalb ![z, e, x0, t] := by
    have hh := by simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_four, -oracleRunTrace_eval] using htr
    exact hh hag
  simp only [oracleRelation_eval, htr_m]

private theorem model_oracleSpecCert_transport {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    {O₁ O₂ : ArithmeticSemisentence 1}
    (hag : ∀ q : M, WordNormalization.Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) (w : M) :
    (oracleSpecCert O₁).Evalb ![w] ↔ (oracleSpecCert O₂).Evalb ![w] := by
  simp only [oracleSpecCert, certificate_eval, model_oracleCircuitSat_transport hag, model_oracleRelation_transport hag]

/-- Extensional transport in `Peano`: if two oracle formulas `O₁` and `O₂` agree on
all HFS binary words, then `oracleCircuitSat O₁` and `oracleCircuitSat O₂` agree everywhere. -/
theorem pa_oracleCircuitSat_transport (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
      ∀ x, (!(oracleCircuitSat O₁) x ↔ !(oracleCircuitSat O₂) x)” : ArithmeticSentence) :=
  pa_agree_all1 fun _ _ _ hag => model_oracleCircuitSat_transport hag

/-- Extensional transport in `Peano`: if `O₁` and `O₂` agree on all HFS binary words,
then `oracleRelation O₁` and `oracleRelation O₂` agree on all `(w, x, b)`. -/
theorem pa_oracleRelation_transport (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
      ∀ w x b, (!(oracleRelation O₁) w x b ↔ !(oracleRelation O₂) w x b)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  have aux : ∀ (R₁ R₂ : ArithmeticSemisentence 3),
      (∀ (hag : ∀ q : M, WordNormalization.Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) (w x b : M),
        R₁.Evalb ![w, x, b] ↔ R₂.Evalb ![w, x, b]) →
      M↓[ℒₒᵣ] ⊧ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
        ∀ w x b, (!R₁ w x b ↔ !R₂ w x b)” : ArithmeticSentence) := fun _ _ h => by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_three] using h
  exact aux _ _ fun hag => model_oracleRelation_transport hag

/-- Extensional transport in `Peano`: if `O₁` and `O₂` agree on all HFS binary words,
then `oracleSpecCert O₁` and `oracleSpecCert O₂` agree on all packed candidates `w`. -/
theorem pa_oracleSpecCert_transport (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
      ∀ w, (!(oracleSpecCert O₁) w ↔ !(oracleSpecCert O₂) w)” : ArithmeticSentence) :=
  pa_agree_all1 fun _ _ _ hag => model_oracleSpecCert_transport hag

/-- Extensional transport in `Peano`: if `O₁` and `O₂` agree on all HFS binary words,
then `oracleRawPsi O₁` and `oracleRawPsi O₂` agree on all program codes `e`. -/
theorem pa_oracleRawPsi_transport (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
      ∀ e, (!(oracleRawPsi O₁) e ↔ !(oracleRawPsi O₂) e)” : ArithmeticSentence) :=
  pa_agree_all1 fun _ _ _ hag e => by
    unfold oracleRawPsi; eval_sigma
    simp only [Matrix.constant_eq_singleton, model_oracleSpecCert_transport hag]

/-- Internal `Peano` adequacy: unconditional correctness on `oracleCircuitSat O` plus
polynomial-time Boolean halting is equivalent to `oracleRawPsi O` (via output uniqueness). -/
theorem pa_correct_and_polytime_iff_rawPsi (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ ((oracleCorrect O ⋏ oraclePolytime O) 🡘 oracleRawPsi O) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ e : M, ((oracleCorrect O).Evalb ![e] ∧ (oraclePolytime O).Evalb ![e]) ↔
      (oracleRawPsi O).Evalb ![e] by
    simpa [models_iff, Semiformula.Evalb] using this
  intro e
  have h0lt2 : (0 : M) < 2 := by norm_num
  have h1lt2 : (1 : M) < 2 := by norm_num
  have hcorr_iff : (oracleCorrect O).Evalb ![e] ↔
      ∀ x : M, ((oracleCircuitSat O).Evalb ![x] → ∃ t, (oracleRunTrace O).Evalb ![2, e, x, t]) ∧
        (¬(oracleCircuitSat O).Evalb ![x] → ∃ t, (oracleRunTrace O).Evalb ![1, e, x, t]) := by
    unfold oracleCorrect; eval_sigma
  have hpoly_iff : (oraclePolytime O).Evalb ![e] ↔
      ∃ c k : M, ∀ x : M,
        (oracleRunTrace O).Evalb ![1, e, x, clock (pack e c k) x] ∨
        (oracleRunTrace O).Evalb ![2, e, x, clock (pack e c k) x] := by
    unfold oraclePolytime; eval_sigma
    simp only [oracleRelation_eval, h0lt2, h1lt2, true_and, zero_add, one_add_one_eq_two]
    exact ⟨fun ⟨c, k, _, h, hx⟩ => ⟨c, k, by rwa [h, program_pack] at hx⟩,
      fun ⟨c, k, hx⟩ => ⟨c, k, _, rfl, by simpa only [program_pack] using hx⟩⟩
  have hraw_iff : (oracleRawPsi O).Evalb ![e] ↔
      ∃ c k : M, ∀ x : M,
        ((oracleCircuitSat O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, e, x, clock (pack e c k) x]) ∧
        (¬(oracleCircuitSat O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, e, x, clock (pack e c k) x]) := by
    unfold oracleRawPsi; eval_sigma
    simp only [oracleSpecCert, certificate_eval, oracleRelation_eval,
      h0lt2, h1lt2, true_and, zero_add, one_add_one_eq_two]
    exact ⟨fun ⟨c, k, _, h, hx⟩ => ⟨c, k, by rwa [h, program_pack] at hx⟩,
      fun ⟨c, k, hx⟩ => ⟨c, k, _, rfl, by simpa only [program_pack] using hx⟩⟩
  rw [hcorr_iff, hpoly_iff, hraw_iff]
  have huniq : ∀ x s t a b : M, (oracleRunTrace O).Evalb ![a + 1, e, x, s] →
      (oracleRunTrace O).Evalb ![b + 1, e, x, t] → a = b := by
    intro x s t a b ha hb
    obtain ⟨_, tr₁, htr₁, hobs₁⟩ := (oracleRunTrace_eval O (a + 1) e x s).mp ha
    obtain ⟨_, tr₂, htr₂, hobs₂⟩ := (oracleRunTrace_eval O (b + 1) e x t).mp hb
    exact isOracleTrace_output_unique htr₁ htr₂ hobs₁.symm hobs₂.symm
  constructor
  · rintro ⟨hcorr, c, k, hpoly⟩
    refine ⟨c, k, fun x => ⟨fun hsat => ?_, fun hnsat => ?_⟩⟩
    · obtain ⟨t, ht⟩ := (hcorr x).1 hsat
      rcases hpoly x with h0 | h1
      · exfalso
        exact zero_ne_one (huniq x (clock (pack e c k) x) t 0 1
          (by simpa using h0) (by simpa [one_add_one_eq_two] using ht))
      · exact h1
    · obtain ⟨t, ht⟩ := (hcorr x).2 hnsat
      rcases hpoly x with h0 | h1
      · exact h0
      · exfalso
        exact zero_ne_one (huniq x t (clock (pack e c k) x) 0 1
          (by simpa using ht) (by simpa [one_add_one_eq_two] using h1))
  · rintro ⟨c, k, hcert⟩
    refine ⟨fun x => ⟨fun hsat => ⟨clock (pack e c k) x, (hcert x).1 hsat⟩,
      fun hnsat => ⟨clock (pack e c k) x, (hcert x).2 hnsat⟩⟩,
      c, k, fun x => ?_⟩
    by_cases hs : (oracleCircuitSat O).Evalb ![x]
    · exact Or.inr ((hcert x).1 hs)
    · exact Or.inl ((hcert x).2 hs)

/-- Forward implication of `pa_correct_and_polytime_iff_rawPsi`: in `Peano`,
unconditional correctness and polynomial-time halting of program `e` imply `oracleRawPsi O e`. -/
theorem pa_correct_and_polytime_imp_rawPsi (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ ((oracleCorrect O ⋏ oraclePolytime O) 🡒 oracleRawPsi O) := by
  apply complete.{0} Peano _; intro M _ _
  have h := Theory.Proof.sound (pa_correct_and_polytime_iff_rawPsi O) (pM M)
  simp [models_iff] at h ⊢
  exact fun e hc hp => (h e).mp ⟨hc, hp⟩

/-! ### Standard `Nat` Correspondence of `oracleCircuitSat`, `oracleRelation`, and `oracleSpecCert` -/

section OracleCertificateNatCorrespondence

private theorem stepCfgProp_encode_nat (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (e : Nat) (s : Config) :
    (stepCfgProp (V := Nat) O e (encode s) : Nat) =
      encode (OracleTapeMachine.run (OracleTapeMachine.decodeProgram e) A 1 s) := by
  classical
  set p := OracleTapeMachine.decodeProgram e
  have hlen : (len (e : Nat) : Nat) = p.length := by
    simpa [p, encode_decodeProgram_oracle] using ArithmeticMachine.len_encode_list p
  have hq : (if O.Evalb (M := Nat) ![cfgQueryWord (encode s)] then (1 : Nat) else 0) =
      if A (OracleTapeMachine.queryWord s.2.2) then 1 else 0 := by
    rw [cfgQueryWord_encode]
    by_cases ha : A (OracleTapeMachine.queryWord s.2.2) = true
    · simp [ha, (hA _).mpr ha]
    · have hna : ¬O.Evalb (M := Nat) ![encodeWordNat (OracleTapeMachine.queryWord s.2.2)] :=
        fun ho => ha ((hA _).mp ho)
      simp [ha, hna]
  simp only [stepCfgProp, stepCfgByAnswer, oracleBranchMode, program_encode_config,
    coefficient_encode_config, exponent_encode_config, coefficient_encode_tape,
    lookupOracle_decodeProgram, hlen, hq]
  unfold OracleTapeMachine.run OracleTapeMachine.machine
  cases hl : OracleTapeMachine.lookup p s with
  | none => simp
  | some ins =>
      rcases ins with ⟨qF, qT, op⟩
      rw [show encode (some (qF, qT, op) : Option Instruction) = (pack qF qT op : Nat) + 1 by
        simp [pack, nat_pair_eq, Encodable.encode_prod_val]]
      simp only [sub_nat_eq, OfNat.ofNat, Zero.zero, One.one, natCast_nat,
        Nat.add_one_ne_zero, Nat.add_sub_cancel, program_pack, coefficient_pack,
        exponent_pack, ne_eq, not_false_eq_true, true_and]
      by_cases hop0 : op = 0
      · subst hop0; simp
      · simp only [hop0, not_false_eq_true, true_and, ↓reduceIte]
        by_cases hop11 : op = 11
        · subst hop11
          by_cases hv : qF < p.length ∧ qT < p.length
          · simp only [hv, and_self, ↓reduceIte]
            rcases s with ⟨_, w, qt⟩
            cases A (OracleTapeMachine.queryWord qt) <;> simp [OracleTapeMachine.run, pack_encode_config]
          · simp [hv]
        · simp only [hop11, false_and, not_false_eq_true, true_and, ↓reduceIte]
          by_cases hv : qF < p.length
          · simp only [hv, ↓reduceIte, ordinaryOracle_encode]
            cases OracleTapeMachine.ordinary op s.2 <;> simp [OracleTapeMachine.run]
          · simp [hv]

/-- Standard-`Nat` soundness of `oracleRunTrace O`: when `O` defines oracle `A` on
encoded words, `(oracleRunTrace O).Evalb ![z, e, encodeWordNat xs, t]` holds iff `z` encodes
`OracleTapeMachine.evalCode e A xs t` (`0` for `none`, `1` for `some false`, `2` for
`some true`). -/
theorem oracleRunTrace_nat_eq (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (z e : Nat) (xs : Word) (t : Nat) :
    (oracleRunTrace O).Evalb (M := Nat) ![z, e, encodeWordNat xs, t] ↔
      z = match OracleTapeMachine.evalCode e A xs t with
        | none => 0 | some false => 1 | some true => 2 := by
  rw [oracleRunTrace_eval]
  obtain ⟨tr, htr⟩ := isOracleTrace_exists (V := Nat) O e (encodeWordNat xs) t
  have htr_eq : ∀ k, k ≤ t → (znth tr k : Nat) =
      encode (OracleTapeMachine.run (OracleTapeMachine.decodeProgram e) A k (OracleTapeMachine.initial xs)) := by
    intro k; induction k with
    | zero => intro _; rw [htr.2.2.1, initOracle_encodeWordNat]; rfl
    | succ k ih =>
        intro hk
        have hkt : k < t := by omega
        rw [htr.2.2.2 k hkt, ih (Nat.le_of_lt hkt), stepCfgProp_encode_nat O A hA,
          ← CircuitClosureOracle.run_add]
  have hobs : (observeOracle e (znth tr t) : Nat) =
      match OracleTapeMachine.evalCode e A xs t with
      | none => 0 | some false => 1 | some true => 2 := by
    rw [htr_eq t (Nat.le_refl t), observeOracle_decodeProgram]
    simp only [OracleTapeMachine.evalCode, OracleTapeMachine.evaluate]
    cases OracleFuel.output (OracleTapeMachine.machine (OracleTapeMachine.decodeProgram e))
      (OracleTapeMachine.run (OracleTapeMachine.decodeProgram e) A t (OracleTapeMachine.initial xs)) with
    | none => rfl | some b => cases b <;> rfl
  constructor
  · rintro ⟨_, tr', htr', rfl⟩
    have htle : @LE.le Nat instLE_foundation t t := (Arithmetic.le_def (M := Nat)).mpr (Or.inl rfl)
    rw [isOracleTrace_unique htr' htr t htle, hobs]
  · rintro rfl
    rw [← hobs]
    exact ⟨observeOracle_lt_three e (znth tr t), tr, htr, rfl⟩

private theorem evalGatePropV_encodeGateNat (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (vc idx : Nat) (g : Gate) (z gvals : Word)
    (hz : z.length = vc) (hidx : idx ≤ gvals.length) (hgv : g.valid vc idx = true) :
    (evalGatePropV (V := Nat) O (encodeWordNat z) (encodeWordNat gvals) idx (encodeGateNat g) : Nat) =
      if g.eval A z (gvals.take idx) then 1 else 0 := by
  classical
  rw [gate_eval_take_eq A z gvals hgv]
  cases g with
  | falsum => simp [evalGatePropV, encodeGateNat, Gate.eval]
  | verum => simp [evalGatePropV, encodeGateNat, Gate.eval]
  | input i =>
      simp only [Gate.valid, decide_eq_true_eq] at hgv
      have hi : i < z.length := hz ▸ hgv
      simp only [evalGatePropV, encodeGateNat, pi₁_pair, pi₂_pair, OfNat.ofNat, Zero.zero, One.one, natCast_nat,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
        znth_encodeWordNat z hi, Gate.eval, OracleCircuit.lookup, List.getElem?_eq_getElem hi, Option.getD_some]
      cases z[i] <;> simp
  | neg i =>
      simp only [Gate.valid, decide_eq_true_eq] at hgv
      have hi : i < gvals.length := Nat.lt_of_lt_of_le hgv hidx
      have hnle : ¬@LE.le Nat instLE_foundation idx i := by rw [Arithmetic.le_def]; omega
      simp only [evalGatePropV, encodeGateNat, pi₁_pair, pi₂_pair, OfNat.ofNat, Zero.zero, One.one, natCast_nat,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
        ↓reduceIte, hnle, znth_encodeWordNat gvals hi, Gate.eval, OracleCircuit.lookup,
        List.getElem?_eq_getElem hi, Option.getD_some]
      cases gvals[i] <;> simp
  | conj i j =>
      simp only [Gate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
      have hi : i < gvals.length := Nat.lt_of_lt_of_le hgv.1 hidx
      have hj : j < gvals.length := Nat.lt_of_lt_of_le hgv.2 hidx
      simp only [evalGatePropV, encodeGateNat, pi₁_pair, pi₂_pair, OfNat.ofNat, Zero.zero, One.one, natCast_nat,
        show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
        show (4 : Nat) ≠ 3 by decide, ↓reduceIte, hgv.1, hgv.2, true_and,
        znth_encodeWordNat gvals hi, znth_encodeWordNat gvals hj, Gate.eval, OracleCircuit.lookup,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
      cases gvals[i] <;> cases gvals[j] <;> simp
  | oracle is =>
      simp only [Gate.valid, List.all_eq_true, decide_eq_true_eq] at hgv
      have hproj := projectBitsHFS_nat gvals is idx hidx hgv
      simp only [evalGatePropV, encodeGateNat, pi₁_pair, pi₂_pair, OfNat.ofNat, Zero.zero, One.one, natCast_nat,
        show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
        show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte, Gate.eval]
      have ho_iff : O.Evalb (M := Nat) ![projectBitsHFS (encodeWordNat gvals) (encodeNatSeq is) idx] ↔
          A (is.map (OracleCircuit.lookup gvals)) = true := by
        rw [hproj]; exact hA _
      by_cases ha : A (is.map (OracleCircuit.lookup gvals)) = true
      · simp [ha, ho_iff.mpr ha]
      · have hno : ¬O.Evalb (M := Nat) ![projectBitsHFS (encodeWordNat gvals) (encodeNatSeq is) idx] :=
          fun h => ha (ho_iff.mp h)
        simp [ha, hno]

private theorem word_nat_to_list {w : Nat} (hw : WordNormalization.Word (w : Nat)) :
    ∃ lw : Word, w = encodeWordNat lw ∧ lw.length = (lh (w : Nat) : Nat) := by
  let lw := wordUnrank (wordRankHFS (V := Nat) w)
  have heq : encodeWordNat lw = w :=
    (wordUnrankHFS_nat (wordRankHFS (V := Nat) w)).symm.trans
      ((wordUnrankHFS_wordRankHFS (V := Nat) w).trans (norm_of_word hw))
  refine ⟨lw, heq.symm, ?_⟩
  have hl : (lh (encodeWordNat lw : Nat) : Nat) = lw.length := by
    simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) lw
  exact (heq ▸ hl).symm

private theorem bool_beq_of_ite_nat {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : Nat) else 0) = if b₂ then 1 else 0) : (b₁ == b₂) = true := by
  cases b₁ <;> cases b₂ <;> first | rfl | cases h

/-- Standard-`Nat` soundness of `oracleCircuitSat O`: when `O` defines oracle `A`,
`oracleCircuitSat O` holds on `encodeWordNat xs` iff `OracleCircuit.Sat A xs`. -/
theorem oracleCircuitSat_encodeWordNat_iff (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true) (xs : Word) :
    (oracleCircuitSat O).Evalb (M := Nat) ![encodeWordNat xs] ↔ OracleCircuit.Sat A xs := by
  rw [oracleCircuitSat_eval, sat_iff_exists_gateWitness]
  have hp := parseCircuitHFS_nat xs
  cases hparse : OracleCircuit.parse xs with
  | none =>
      rw [hparse] at hp
      simp [hp]
  | some cir =>
      have hwf := parse_wellFormed xs cir hparse
      rw [hparse] at hp
      obtain ⟨_, hl_gs, hz_gs⟩ := encodeNatSeq_spec (cir.gates.map encodeGateNat)
      simp only [List.length_map] at hl_gs
      have hl_gs' : (lh (encodeGatesNat cir.gates : Nat) : Nat) = cir.gates.length := hl_gs
      constructor
      · rintro ⟨c, hc, zn, hzn, hlzn, vsn, hgvc, hout1⟩
        have hc_eq : c = pack cir.varCount cir.output (encodeGatesNat cir.gates) :=
          Nat.add_right_cancel (hc.symm.trans hp)
        subst hc_eq
        simp only [program_pack, coefficient_pack, exponent_pack, hl_gs'] at hlzn hgvc hout1
        obtain ⟨z, rfl, hz_len⟩ := word_nat_to_list hzn
        obtain ⟨gvals, rfl, hgv_len⟩ := word_nat_to_list hgvc.1
        have hz_vc : z.length = cir.varCount := by omega
        have hgv_G : gvals.length = cir.gates.length := hgv_len.trans hgvc.2.1
        have hout_lt : cir.output < gvals.length := hgv_G ▸ hwf.1
        refine ⟨cir, rfl, z, gvals, ?_⟩
        have hout_true : OracleCircuit.lookup gvals cir.output = true := by
          have hz_out := znth_encodeWordNat gvals hout_lt
          rw [hout1] at hz_out
          simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hout_lt, Option.getD_some]
          rcases hb : gvals[cir.output] with _ | _
          · simp [hb] at hz_out
          · rfl
        unfold LocalValid
        simp only [hz_vc, hgv_G, hout_true, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
        intro idx hidx
        have hidx_gv : idx < gvals.length := hgv_G ▸ hidx
        have hstep := hgvc.2.2 idx hidx
        have hzg : (znth (encodeGatesNat cir.gates : Nat) idx : Nat) = encodeGateNat cir.gates[idx] :=
          (hz_gs idx (by simp [hidx])).trans (by simp)
        rw [hzg, evalGatePropV_encodeGateNat O A hA cir.varCount idx cir.gates[idx] z gvals
          hz_vc (Nat.le_of_lt hidx_gv) (hwf.2 ⟨idx, hidx⟩),
          znth_encodeWordNat gvals hidx_gv] at hstep
        simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hidx_gv,
          List.getElem?_eq_getElem hidx, Option.getD_some]
        exact bool_beq_of_ite_nat hstep
      · rintro ⟨cir', hcir', z, gvals, hlv⟩
        cases Option.some.inj hcir'
        obtain ⟨hz_vc, hgv_eq, hout_true⟩ := (localValid_iff A cir z gvals).mp hlv
        have hgv_G : gvals.length = cir.gates.length := by simp [hgv_eq, evalGates_length_acc]
        have hout_lt : cir.output < gvals.length := hgv_G ▸ hwf.1
        have hw_z : WordNormalization.Word (encodeWordNat z : Nat) := by
          rw [encodeWordNat_eq]; exact encodeWord_word z
        have hw_gv : WordNormalization.Word (encodeWordNat gvals : Nat) := by
          rw [encodeWordNat_eq]; exact encodeWord_word gvals
        have hl_z : (lh (encodeWordNat z : Nat) : Nat) = cir.varCount := by
          rw [← hz_vc]; simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) z
        have hl_gv : (lh (encodeWordNat gvals : Nat) : Nat) = cir.gates.length := by
          rw [← hgv_G]; simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) gvals
        refine ⟨pack cir.varCount cir.output (encodeGatesNat cir.gates), hp,
          encodeWordNat z, hw_z, by simpa using hl_z, encodeWordNat gvals, ?_, ?_⟩
        · simp only [exponent_pack, hl_gs']
          refine ⟨hw_gv, hl_gv, fun idx hidx => ?_⟩
          have hidx_gv : idx < gvals.length := hgv_G ▸ hidx
          have hzg : (znth (encodeGatesNat cir.gates : Nat) idx : Nat) = encodeGateNat cir.gates[idx] :=
            (hz_gs idx (by simp [hidx])).trans (by simp)
          rw [hzg, evalGatePropV_encodeGateNat O A hA cir.varCount idx cir.gates[idx] z gvals
            hz_vc (Nat.le_of_lt hidx_gv) (hwf.2 ⟨idx, hidx⟩),
            znth_encodeWordNat gvals hidx_gv]
          unfold LocalValid at hlv
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hlv
          have hstep := hlv.2 idx hidx
          simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hidx_gv,
            List.getElem?_eq_getElem hidx, Option.getD_some, beq_iff_eq] at hstep
          rw [hstep]
        · simp only [coefficient_pack, znth_encodeWordNat gvals hout_lt]
          simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hout_lt, Option.getD_some] at hout_true
          simp [hout_true]

/-- Boolean form of `oracleCircuitSat_encodeWordNat_iff`: on `encodeWordNat xs`,
`oracleCircuitSat O` holds iff `satBool A xs = true`. -/
theorem oracleCircuitSat_encodeWordNat_iff_satBool (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true) (xs : Word) :
    (oracleCircuitSat O).Evalb (M := Nat) ![encodeWordNat xs] ↔ satBool A xs = true :=
  (oracleCircuitSat_encodeWordNat_iff O A hA xs).trans (satBool_iff_sat A xs).symm

private theorem norm_nat_eq_encodeWordNat (m : Nat) :
    WordNormalization.norm (m : Nat) = encodeWordNat (wordUnrank (wordRankHFS (V := Nat) m)) :=
  (wordUnrankHFS_wordRankHFS (V := Nat) m).symm.trans (wordUnrankHFS_nat _)

/-- Standard-`Nat` semantics of `oracleSpecCert O`: packed candidate `w` satisfies
`oracleSpecCert O` in `Nat` iff `program w` decides `satBool A` on every word `xs` within
`coefficient w * (xs.length + 1) ^ exponent w` steps. -/
theorem oracleSpecCert_nat_iff (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true) (w : Nat) :
    (oracleSpecCert O).Evalb (M := Nat) ![w] ↔
      ∀ xs : Word,
        OracleTapeMachine.evalCode (program (w : Nat)) A xs
          ((coefficient (w : Nat)) * (xs.length + 1) ^ (exponent (w : Nat))) = some (satBool A xs) := by
  simp only [oracleSpecCert, certificate_eval]
  have hclk (xs : Word) : (clock (w : Nat) (encodeWordNat xs : Nat) : Nat) =
      (coefficient (w : Nat)) * (xs.length + 1) ^ (exponent (w : Nat)) := by
    have hl : (WordNormalization.length (encodeWordNat xs : Nat) : Nat) = xs.length := by
      simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
    simp [clock, hl, power_nat]
  constructor
  · intro h xs
    rcases hs : satBool A xs with _ | _
    · have h0 := (h (encodeWordNat xs)).2 (by rw [oracleCircuitSat_encodeWordNat_iff_satBool O A hA]; simp [hs])
      rw [oracleRelation_eval, hclk, oracleRunTrace_nat_eq O A hA] at h0
      rcases hev : OracleTapeMachine.evalCode (program (w : Nat)) A xs
        ((coefficient (w : Nat)) * (xs.length + 1) ^ (exponent (w : Nat))) with _ | b
      · simp [hev] at h0
      · cases b <;> simp [hev] at h0; rfl
    · have h1 := (h (encodeWordNat xs)).1 (by rw [oracleCircuitSat_encodeWordNat_iff_satBool O A hA]; exact hs)
      rw [oracleRelation_eval, hclk, oracleRunTrace_nat_eq O A hA] at h1
      rcases hev : OracleTapeMachine.evalCode (program (w : Nat)) A xs
        ((coefficient (w : Nat)) * (xs.length + 1) ^ (exponent (w : Nat))) with _ | b
      · simp [hev] at h1
      · cases b <;> simp [hev] at h1; rfl
  · intro h m
    set xs := wordUnrank (wordRankHFS (V := Nat) m)
    have hm : WordNormalization.norm (m : Nat) = encodeWordNat xs := norm_nat_eq_encodeWordNat m
    rw [← oracleCircuitSat_norm, ← oracleRelation_norm O w m 1, ← oracleRelation_norm O w m 0,
      hm, oracleCircuitSat_encodeWordNat_iff_satBool O A hA]
    have hxs := h xs
    rcases hs : satBool A xs with _ | _
    · refine ⟨fun ht => by simp [hs] at ht, fun _ => ?_⟩
      rw [oracleRelation_eval, hclk, oracleRunTrace_nat_eq O A hA, hxs, hs]
      exact ⟨by decide, rfl⟩
    · refine ⟨fun _ => ?_, fun hf => False.elim (hf rfl)⟩
      rw [oracleRelation_eval, hclk, oracleRunTrace_nat_eq O A hA, hxs, hs]
      exact ⟨by decide, rfl⟩

/-- Unpacked form of `oracleSpecCert_nat_iff` for `CodedClockedFamily.index e c k`. -/
theorem oracleSpecCert_index_nat_iff (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true) (e c k : Nat) :
    (oracleSpecCert O).Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k] ↔
      ∀ xs : Word, OracleTapeMachine.evalCode e A xs (c * (xs.length + 1) ^ k) = some (satBool A xs) := by
  have hpack : (PNP.CodedClockedFamily.index e c k : Nat) = (pack e c k : Nat) := by
    simpa [PNP.CodedClockedFamily.index] using (pack_nat e c k).symm
  rw [oracleSpecCert_nat_iff O A hA, hpack, program_pack, coefficient_pack, exponent_pack]

/-- The existential sentence `∃¹ (oracleSpecCert O)` is true in `Nat` if and only if
`InPA A (satBool A)` holds (when `O` defines `A`). -/
theorem oracleSpecExists_nat_iff_inPA (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true) :
    (∃¹ (oracleSpecCert O)).Evalb (M := Nat) ![] ↔ InPA A (satBool A) := by
  rw [inPA_iff_evalCode_eq]
  simp only [Semiformula.Evalb, Semiformula.eval_ex, Matrix.constant_eq_singleton]
  have hconv (w : Nat) : (oracleSpecCert O).Eval ![w] Empty.elim ↔
      (oracleSpecCert O).Evalb (M := Nat) ![w] := Iff.rfl
  simp only [hconv]
  constructor
  · rintro ⟨w, hw⟩
    rw [oracleSpecCert_nat_iff O A hA] at hw
    exact ⟨program (w : Nat), coefficient (w : Nat), exponent (w : Nat), hw⟩
  · rintro ⟨e, c, k, h⟩
    exact ⟨PNP.CodedClockedFamily.index e c k,
      (oracleSpecCert_index_nat_iff O A hA e c k).mpr h⟩

/-- Standard-`Nat` semantics of `oracleRawPsi O`: program code `e` satisfies
`oracleRawPsi O` in `Nat` iff there exist polynomial clock parameters `(c, k)` under which `e`
decides `satBool A` on every word. -/
theorem oracleRawPsi_nat_iff (O : ArithmeticSemisentence 1) (A : Word → Bool)
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true) (e : Nat) :
    (oracleRawPsi O).Evalb (M := Nat) ![e] ↔
      ∃ c k : Nat, ∀ xs : Word,
        OracleTapeMachine.evalCode e A xs (c * (xs.length + 1) ^ k) = some (satBool A xs) := by
  have hraw : (oracleRawPsi O).Evalb (M := Nat) ![e] ↔
      ∃ c k : Nat, (oracleSpecCert O).Evalb (M := Nat) ![pack (e : Nat) c k] := by
    simp [oracleRawPsi, Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_four]
  rw [hraw]
  refine exists_congr fun c => exists_congr fun k => ?_
  have hidx : (pack (e : Nat) c k : Nat) = PNP.CodedClockedFamily.index e c k := by
    simpa [PNP.CodedClockedFamily.index] using pack_nat e c k
  rw [hidx, oracleSpecCert_index_nat_iff O A hA]

end OracleCertificateNatCorrespondence
end OracleCertificateFormulas

/-! ### Section 4.4: Computable Choice-Free `PrenexBounded` Normal Forms (`oracleCertPrenex`, `oraclePsi`) -/

section OraclePrenexBoundedCertificates
set_option linter.unusedSimpArgs false

/-- Internal `𝚫ᴬ₁` presentation hypothesis for a first-order oracle `O` on all HFS binary words. -/
def OracleDelta1Hypothesis (O : ArithmeticSemisentence 1)
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSentence :=
  “∀ q, !WordNormalization.wordDef.val q →
    ((!O q ↔ !Opos.val q) ∧ (¬!O q ↔ !Oneg.val q))”

/-- Positive `𝚺ᴬ₁` single-gate evaluation relation parameterized by `(Opos, Oneg)`. -/
def gateStepDelta1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “b z vs idx g. ∃ tg arg, !pi₁Def tg g ∧ !pi₂Def arg g ∧
    ((tg = 0 ∧ b = 0) ∨
     (tg = 1 ∧ b = 1) ∨
     (tg = 2 ∧ ∃ bz, !znthDef bz z arg ∧ ((bz = 1 ∧ b = 1) ∨ (bz ≠ 1 ∧ b = 0))) ∨
     (tg = 3 ∧ ((¬arg < idx ∧ b = 1) ∨
       (arg < idx ∧ ∃ bu, !znthDef bu vs arg ∧ ((bu = 1 ∧ b = 0) ∨ (bu ≠ 1 ∧ b = 1))))) ∨
     (tg = 4 ∧ ∃ i j bi bj, !pi₁Def i arg ∧ !pi₂Def j arg ∧
       !znthDef bi vs i ∧ !znthDef bj vs j ∧
       ((i < idx ∧ j < idx ∧ bi = 1 ∧ bj = 1 ∧ b = 1) ∨
        (¬(i < idx ∧ j < idx ∧ bi = 1 ∧ bj = 1) ∧ b = 0))) ∨
     (¬(tg = 0 ∨ tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4) ∧ ∃ q,
       !projectBitsHFSDef q vs arg idx ∧ ((!Opos q ∧ b = 1) ∨ (!Oneg q ∧ b = 0))))”

/-- Positive `𝚺ᴬ₁` local gate-value consistency relation parameterized by `(Opos, Oneg)`. -/
def gateValsConsistentDelta1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “k gs z vs. !WordNormalization.wordDef vs ∧ !lhDef k vs ∧
    ∀ idx < k, ∃ g b, !znthDef g gs idx ∧ !znthDef b vs idx ∧ !(gateStepDelta1 Opos Oneg) b z vs idx g”

/-- Positive `𝚺ᴬ₁` presentation of `oracleCircuitSat` over `(Opos, Oneg)`. -/
def oracleCircuitSatPos (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ pc c vc out gs G z vs,
    !parseCircuitHFSDef pc x ∧ pc ≠ 0 ∧ !subDef c pc 1 ∧
    !programDef vc c ∧ !coefficientDef out c ∧ !exponentDef gs c ∧ !lhDef G gs ∧
    !WordNormalization.wordDef z ∧ !lhDef vc z ∧
    !(gateValsConsistentDelta1 Opos Oneg) G gs z vs ∧ !znthDef 1 vs out”

/-- Positive `𝚺ᴬ₁` presentation of `¬oracleCircuitSat` over `(Opos, Oneg)`, bounding
all `vc`-bit assignments via dyadic rank `r < Exp.exp (vc + 1)`. -/
def oracleCircuitSatNeg (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ pc, !parseCircuitHFSDef pc x ∧
    (pc = 0 ∨ (pc ≠ 0 ∧ ∃ c vc out gs G pvc,
      !subDef c pc 1 ∧ !programDef vc c ∧ !coefficientDef out c ∧ !exponentDef gs c ∧
      !lhDef G gs ∧ !expDef pvc (vc + 1) ∧
      ∀ r < pvc, ∃ z lz, !wordUnrankHFSDef z r ∧ !lhDef lz z ∧
        (lz ≠ vc ∨ ∃ vs b, !(gateValsConsistentDelta1 Opos Oneg) G gs z vs ∧
          !znthDef b vs out ∧ b ≠ 1)))”

/-- Positive `𝚺ᴬ₁` single-step oracle transition relation over `(Opos, Oneg)`. -/
def stepRelDelta1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “e cfg cfg'. ∃ m q, !oracleBranchModeDef m e cfg ∧ !cfgQueryWordDef q cfg ∧
    ((m = 2 ∧ ((!Opos q ∧ !stepCfgByAnswerDef cfg' e cfg 1) ∨
       (!Oneg q ∧ !stepCfgByAnswerDef cfg' e cfg 0))) ∨
     (m ≠ 2 ∧ !stepCfgByAnswerDef cfg' e cfg 0))”

/-- Positive `𝚺ᴬ₁` trace predicate over `(Opos, Oneg)`. -/
def oracleTraceAtDelta1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “t e x tr. :Seq tr ∧ !lhDef (t + 1) tr ∧ (∃ c₀, !znthDef c₀ tr 0 ∧ !initOracleDef c₀ x) ∧
    ∀ s < t, ∃ c₁ c₂, !znthDef c₁ tr s ∧ !znthDef c₂ tr (s + 1) ∧ !(stepRelDelta1 Opos Oneg) e c₁ c₂”

/-- Positive `𝚺ᴬ₁` fuel-bounded oracle evaluator graph over `(Opos, Oneg)`. -/
def oracleRunTraceDelta1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z e x t. z < 3 ∧ ∃ tr, !(oracleTraceAtDelta1 Opos Oneg) t e x tr ∧
    ∃ cf, !znthDef cf tr t ∧ !observeOracleDef z e cf”

/-- Positive `𝚺ᴬ₁` clocked evaluation relation `z = eval_O(program w, x, clock w x)` over `(Opos, Oneg)`. -/
def oracleEvalRunDelta1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z w x. ∃ e t, !programDef e w ∧ !clockDef t w x ∧ !(oracleRunTraceDelta1 Opos Oneg) z e x t”

/-- `𝚷ᴬ₁` presentation of `oracleSpecCert` over `(Opos, Oneg)`. -/
def oracleCertPi (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x z, ¬!(oracleEvalRunDelta1 Opos Oneg).val z w x ∨
    ((z = 2 ∧ ¬!(oracleCircuitSatNeg Opos Oneg).val x) ∨
     (z = 1 ∧ ¬!(oracleCircuitSatPos Opos Oneg).val x))”

/-- `𝚷ᴬ₁` presentation of the `(k, c, e)` fixed-program matrix over `(Opos, Oneg)`. -/
def oraclePsiPi (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ w, ¬!packDef.val w e c k ∨ !(oracleCertPi Opos Oneg).val w”

/-- Computable choice-free bounded witness-collection matrix for `oracleCertPi`. -/
def oracleCertBoundedMatrix (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSemisentence 2 :=
  collectPi1 (oracleCertPi Opos Oneg).val

/-- Computable choice-free literal `PrenexBounded` Π₁ oracle certificate `∀ u, M(w, u)`. -/
def oracleCertPrenex (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSemisentence 1 :=
  ∀¹ (oracleCertBoundedMatrix Opos Oneg)

/-- Computable choice-free existential closure `∃ w, oracleCertPrenex Opos Oneg w`. -/
def oracleExistsPrenex (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSentence :=
  ∃¹ (oracleCertPrenex Opos Oneg)

/-- Computable choice-free bounded witness-collection matrix for `oraclePsiPi`. -/
def oraclePsiBoundedMatrix (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSemisentence 4 :=
  collectPi1 (oraclePsiPi Opos Oneg).val

/-- Computable choice-free `PrenexBounded` `(k, c, e)` matrix `∀ u, B(k, c, e, u)`. -/
def oraclePsiMatrix (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSemisentence 3 :=
  ∀¹ (oraclePsiBoundedMatrix Opos Oneg)

/-- Computable choice-free visible-`∃ c k` certificate `∃ c, ∃ k, oraclePsiMatrix(k, c, e)`. -/
def oraclePsi (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : ArithmeticSemisentence 1 :=
  rawCert (oraclePsiMatrix Opos Oneg)

private theorem closure_of_open : {n : Nat} → {A : ArithmeticSemisentence n} →
    A.Open → ℬ[<, ℒₒᵣ].Closure A
  | _, _, h => by
    rename_i n A
    induction A using Semiformula.rec' with
    | hverum => exact .verum _
    | hfalsum => exact .falsum _
    | hrel r v => exact .rel r v
    | hnrel r v => exact .nrel r v
    | hand _ _ ihA ihB =>
        simp only [Semiformula.open_and] at h
        exact .and (ihA h.1) (ihB h.2)
    | hor _ _ ihA ihB =>
        simp only [Semiformula.open_or] at h
        exact .or (ihA h.1) (ihB h.2)
    | hall _ _ => simp at h
    | hexs _ _ => simp at h

private theorem closure_of_bounded {n : Nat} {A : ArithmeticSemisentence n}
    (h : Bounded A) : ℬ[<, ℒₒᵣ].Closure A := by
  induction h with
  | matrix hopen => exact closure_of_open hopen
  | and _ _ ihA ihB => exact .and ihA ihB
  | or _ _ ihA ihB => exact .or ihA ihB
  | @ball m B t _ ih => exact .ball rfl (Rew.bShift_positive t) ih
  | @bex m B t _ ih => exact .bexs rfl (Rew.bShift_positive t) ih

/-- `oracleCertBoundedMatrix Opos Oneg` satisfies the syntactic `Bounded` predicate. -/
theorem oracleCertBoundedMatrix_bounded (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Bounded (oracleCertBoundedMatrix Opos Oneg) :=
  collectPi1_bounded (oracleCertPi Opos Oneg).pi_prop

/-- `oracleCertPrenex Opos Oneg` is in `PrenexBounded` normal form. -/
theorem oracleCertPrenex_supported (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    PrenexBounded (oracleCertPrenex Opos Oneg) :=
  collectPi1_prenexBounded (oracleCertPi Opos Oneg).pi_prop

/-- `oracleCertPrenex Opos Oneg` lies in the bounded-quantifier `𝚷₁` hierarchy. -/
theorem oracleCertPrenex_pi1 (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 (oracleCertPrenex Opos Oneg) :=
  .all (.bounded _ _ _ (closure_of_bounded (oracleCertBoundedMatrix_bounded Opos Oneg)))

/-- `oraclePsiBoundedMatrix Opos Oneg` satisfies the syntactic `Bounded` predicate. -/
theorem oraclePsiBoundedMatrix_bounded (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Bounded (oraclePsiBoundedMatrix Opos Oneg) :=
  collectPi1_bounded (oraclePsiPi Opos Oneg).pi_prop

/-- `oraclePsiMatrix Opos Oneg` is in `PrenexBounded` normal form. -/
theorem oraclePsiMatrix_supported (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    PrenexBounded (oraclePsiMatrix Opos Oneg) :=
  collectPi1_prenexBounded (oraclePsiPi Opos Oneg).pi_prop

section OracleDelta1Model
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Semantic unfolding of `OracleDelta1Hypothesis O Opos Oneg` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem oracleDelta1Hypothesis_eval (O : ArithmeticSemisentence 1)
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := V) ![] ↔
      ∀ q : V, WordNormalization.Word q →
        ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])) := by
  simp [OracleDelta1Hypothesis, Semiformula.Evalb, Semiformula.eval_substs,
    Matrix.constant_eq_singleton]

/-- Under a `𝚫ᴬ₁` presentation `(Opos, Oneg)` of `O` on binary words,
`gateStepDelta1 Opos Oneg` defines `b = evalGatePropV O z vs idx g` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem gateStepDelta1_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (b z vs idx g : V) :
    (gateStepDelta1 Opos Oneg).val.Evalb ![b, z, vs, idx, g] ↔
      b = evalGatePropV O z vs idx g := by
  unfold gateStepDelta1; eval_sigma
  simp only [projectBitsHFSDef_eval, Matrix.constant_eq_singleton]
  exact gateStep_body_iff hag (fun _ => not_lt)

/-- Under `(Opos, Oneg)` presenting `O`, `gateValsConsistentDelta1 Opos Oneg` is
semantically equivalent to `GateValsConsistent O` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem gateValsConsistentDelta1_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (k gs z vs : V) :
    (gateValsConsistentDelta1 Opos Oneg).val.Evalb ![k, gs, z, vs] ↔
      GateValsConsistent O gs z k vs := by
  simp only [gateValsConsistentDelta1, GateValsConsistent, Semiformula.Evalb]
  simp [Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three, fun_eq_vec_five, gateStepDelta1_eval hag, eq_comm]

/-- Under `(Opos, Oneg)` presenting `O`, the positive `𝚺ᴬ₁` formula
`oracleCircuitSatPos Opos Oneg` is equivalent to `oracleCircuitSat O` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem oracleCircuitSatPos_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (x : V) :
    (oracleCircuitSatPos Opos Oneg).val.Evalb ![x] ↔ (oracleCircuitSat O).Evalb ![x] := by
  rw [oracleCircuitSat_eval]; unfold oracleCircuitSatPos; eval_sigma
  simp only [parseCircuitHFSDef_eval, gateValsConsistentDelta1_eval hag]
  exact oracleCircuitSat_body_iff

/-- Under `(Opos, Oneg)` presenting `O`, the positive `𝚺ᴬ₁` formula
`oracleCircuitSatNeg Opos Oneg` is equivalent to `¬oracleCircuitSat O` in every model of
`Peano` (using `gateValsConsistent_exists` and dyadic enumeration of assignments). -/
theorem oracleCircuitSatNeg_eval [V↓[ℒₒᵣ] ⊧* Peano]
    {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (x : V) :
    (oracleCircuitSatNeg Opos Oneg).val.Evalb ![x] ↔ ¬(oracleCircuitSat O).Evalb ![x] := by
  rw [oracleCircuitSat_eval]
  have hlhs : (oracleCircuitSatNeg Opos Oneg).val.Evalb ![x] ↔
      parseCircuitHFS x = 0 ∨ (parseCircuitHFS x ≠ 0 ∧
        ∀ r < Exp.exp (program (parseCircuitHFS x - 1) + 1),
          lh (wordUnrankHFS r) ≠ program (parseCircuitHFS x - 1) ∨
          ∃ vs, GateValsConsistent O (exponent (parseCircuitHFS x - 1)) (wordUnrankHFS r)
            (lh (exponent (parseCircuitHFS x - 1))) vs ∧
            znth vs (coefficient (parseCircuitHFS x - 1)) ≠ 1) := by
    unfold oracleCircuitSatNeg; eval_sigma
    simp only [parseCircuitHFSDef_eval, gateValsConsistentDelta1_eval hag]
    constructor
    · rintro ⟨_, rfl, hp0 | ⟨hne, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, hall⟩⟩
      · exact Or.inl hp0
      · refine Or.inr ⟨hne, fun r hr => ?_⟩
        rcases hall r hr with ⟨_, _, rfl, rfl, hl | ⟨vs, _, hgvc, rfl, h1⟩⟩
        · exact Or.inl hl
        · exact Or.inr ⟨vs, hgvc, h1⟩
    · rintro (hp0 | ⟨hne, hall⟩)
      · exact ⟨_, rfl, Or.inl hp0⟩
      · refine ⟨_, rfl, Or.inr ⟨hne, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => ?_⟩⟩
        rcases hall r hr with hl | ⟨vs, hgvc, h1⟩
        · exact ⟨_, _, rfl, rfl, Or.inl hl⟩
        · exact ⟨_, _, rfl, rfl, Or.inr ⟨vs, _, hgvc, rfl, h1⟩⟩
  rw [hlhs]
  rcases zero_or_succ (parseCircuitHFS x) with hp0 | ⟨c, hc⟩
  · simp [hp0]
  · have hne0 : c + 1 ≠ 0 := by simp
    simp only [hc, add_sub_self]
    constructor
    · rintro (hp0 | ⟨_, hall⟩)
      · exact False.elim (hne0 hp0)
      · rintro ⟨c', hc', z, hz, hlz, vs₁, hgvc₁, h1⟩
        have hc_eq : c = c' := add_right_cancel hc'
        subst c'
        have hlen_z : WordNormalization.length z = program c :=
          (WordNormalization.length_of_word hz).trans hlz
        have hr_lt : wordRankHFS z < Exp.exp (program c + 1) :=
          lt_trans (lt_add_one _) (hlen_z ▸ (wordRankHFS_bounds z).2)
        have hzr : wordUnrankHFS (wordRankHFS z) = z :=
          (wordUnrankHFS_wordRankHFS z).trans (norm_of_word hz)
        rcases hall (wordRankHFS z) hr_lt with hbad | ⟨vs₂, hgvc₂, hne1⟩
        · exact hbad (by rwa [hzr])
        · rw [hzr] at hgvc₂
          exact hne1 (gateValsConsistent_unique hgvc₂ hgvc₁ ▸ h1)
    · intro hnsat
      right
      refine ⟨hne0, fun r hr => ?_⟩
      by_cases hl : lh (wordUnrankHFS r) = program c
      · right
        obtain ⟨vs, hgvc⟩ := gateValsConsistent_exists O (exponent c) (wordUnrankHFS r) (lh (exponent c))
        exact ⟨vs, hgvc, fun h1 => hnsat ⟨c, rfl, wordUnrankHFS r, wordUnrankHFS_word r, hl, vs, hgvc, h1⟩⟩
      · exact Or.inl hl

/-- Under `(Opos, Oneg)` presenting `O`, `stepRelDelta1 Opos Oneg` defines the
single-step transition `cfg' = stepCfgProp O e cfg` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem stepRelDelta1_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (e cfg cfg' : V) :
    (stepRelDelta1 Opos Oneg).val.Evalb ![e, cfg, cfg'] ↔ cfg' = stepCfgProp O e cfg := by
  classical
  unfold stepRelDelta1; eval_sigma
  have hq := hag (cfgQueryWord cfg) (cfgQueryWord_word cfg)
  have h1 : ∀ {P : V → V → Prop}, (∃ m q, m = oracleBranchMode e cfg ∧ q = cfgQueryWord cfg ∧ P m q) ↔
      P (oracleBranchMode e cfg) (cfgQueryWord cfg) :=
    ⟨fun ⟨_, _, h1, h2, hp⟩ => h1 ▸ h2 ▸ hp, fun hp => ⟨_, _, rfl, rfl, hp⟩⟩
  rw [h1]; unfold stepCfgProp
  by_cases hm : oracleBranchMode e cfg = 2
  · by_cases ho : O.Evalb ![cfgQueryWord cfg] <;> simp [hm, ho, ← hq.1, ← hq.2]
  · simp [hm, stepCfgByAnswer_nonquery hm (b := 0), stepCfgByAnswer_nonquery hm]

/-- Under `(Opos, Oneg)` presenting `O`, `oracleTraceAtDelta1 Opos Oneg` is
equivalent to `IsOracleTrace O` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem oracleTraceAtDelta1_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (t e x tr : V) :
    (oracleTraceAtDelta1 Opos Oneg).val.Evalb ![t, e, x, tr] ↔ IsOracleTrace O e x t tr := by
  simp [oracleTraceAtDelta1, IsOracleTrace, Semiformula.eval_substs, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, stepRelDelta1_eval hag, eq_comm]

/-- Under `(Opos, Oneg)` presenting `O`, `oracleRunTraceDelta1 Opos Oneg` is
equivalent to `oracleRunTrace O` in any model `V ⊧ 𝗜𝚺₁`. -/
theorem oracleRunTraceDelta1_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (z e x t : V) :
    (oracleRunTraceDelta1 Opos Oneg).val.Evalb ![z, e, x, t] ↔
      (oracleRunTrace O).Evalb ![z, e, x, t] := by
  rw [oracleRunTrace_eval]
  simp [oracleRunTraceDelta1, Semiformula.eval_substs, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, oracleTraceAtDelta1_eval hag]

/-- Under `(Opos, Oneg)` presenting `O`, `oracleEvalRunDelta1 Opos Oneg` defines the
clocked evaluation outcome of `program w` on `x` at fuel `clock w x`. -/
theorem oracleEvalRunDelta1_eval {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (z w x : V) :
    (oracleEvalRunDelta1 Opos Oneg).val.Evalb ![z, w, x] ↔
      (oracleRunTrace O).Evalb ![z, program w, x, clock w x] := by
  simp [oracleEvalRunDelta1, Semiformula.eval_substs, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, oracleRunTraceDelta1_eval hag,
    -oracleRunTrace_eval]

/-- Under `(Opos, Oneg)` presenting `O`, the `𝚷ᴬ₁` certificate
`oracleCertPi Opos Oneg` is equivalent to `oracleSpecCert O` in every model of `Peano`. -/
theorem oracleCertPi_eval [V↓[ℒₒᵣ] ⊧* Peano]
    {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hag : ∀ q : V, WordNormalization.Word q →
      ((O.Evalb ![q] ↔ Opos.val.Evalb ![q]) ∧ (¬O.Evalb ![q] ↔ Oneg.val.Evalb ![q])))
    (w : V) :
    (oracleCertPi Opos Oneg).val.Evalb ![w] ↔ (oracleSpecCert O).Evalb ![w] := by
  have hpi : (oracleCertPi Opos Oneg).val.Evalb ![w] ↔
      ∀ x z : V, (oracleEvalRunDelta1 Opos Oneg).val.Evalb ![z, w, x] →
        ((z = 2 ∧ ¬(oracleCircuitSatNeg Opos Oneg).val.Evalb ![x]) ∨
         (z = 1 ∧ ¬(oracleCircuitSatPos Opos Oneg).val.Evalb ![x])) := by
    simp [oracleCertPi, Semiformula.Evalb, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_three, or_iff_not_imp_left, numeral_eq_natCast]
  have hspec : (oracleSpecCert O).Evalb ![w] ↔
      ∀ x : V, ((oracleCircuitSat O).Evalb ![x] →
          (oracleRunTrace O).Evalb ![2, program w, x, clock w x]) ∧
        (¬(oracleCircuitSat O).Evalb ![x] →
          (oracleRunTrace O).Evalb ![1, program w, x, clock w x]) := by
    have h0lt2 : (0 : V) < 2 := by norm_num
    have h1lt2 : (1 : V) < 2 := by norm_num
    simp [oracleSpecCert, certificate_eval, oracleRelation_eval, h0lt2, h1lt2,
      one_add_one_eq_two, -oracleCircuitSat_eval, -oracleRunTrace_eval]
  rw [hpi, hspec]
  refine forall_congr' fun x => ?_
  obtain ⟨tr, htr⟩ := isOracleTrace_exists O (program w) x (clock w x)
  set z₀ := observeOracle (program w) (znth tr (clock w x))
  have hrun_iff : ∀ z : V, (oracleRunTrace O).Evalb ![z, program w, x, clock w x] ↔ z = z₀ := by
    intro z; rw [oracleRunTrace_eval]
    constructor
    · rintro ⟨_, tr', htr', rfl⟩
      exact congrArg (observeOracle (program w)) (isOracleTrace_unique htr' htr _ (le_refl _))
    · rintro rfl
      exact ⟨observeOracle_lt_three _ _, tr, htr, rfl⟩
  simp only [oracleEvalRunDelta1_eval hag, oracleCircuitSatPos_eval hag,
    oracleCircuitSatNeg_eval hag, not_not, hrun_iff, forall_eq]
  by_cases hs : (oracleCircuitSat O).Evalb ![x] <;> simp [hs, eq_comm]

end OracleDelta1Model

/-- `𝗜𝚺₁` proves that `oracleCertPi Opos Oneg` is equivalent to its computable
choice-free `PrenexBounded` normal form `oracleCertPrenex Opos Oneg`. -/
theorem isigma1_oracleCertPrenex_of_pi (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    𝗜𝚺₁ ⊢ ∀¹ ((oracleCertPi Opos Oneg).val 🡘 oracleCertPrenex Opos Oneg) :=
  collectPi1_provable_iSigma1 (oracleCertPi Opos Oneg).pi_prop

/-- `𝗜𝚺₁` proves that `oraclePsiPi Opos Oneg` is equivalent to its computable
choice-free `PrenexBounded` normal form `oraclePsiMatrix Opos Oneg`. -/
theorem isigma1_oraclePsiMatrix_of_pi (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    𝗜𝚺₁ ⊢ ∀¹* ((oraclePsiPi Opos Oneg).val 🡘 oraclePsiMatrix Opos Oneg) :=
  collectPi1_provable_iSigma1 (oraclePsiPi Opos Oneg).pi_prop

private theorem pa_exists_of_all_iff {A B : ArithmeticSemisentence 1}
    (h : Peano ⊢ ∀¹ (A 🡘 B)) : Peano ⊢ (∃¹ A) 🡘 (∃¹ B) := by
  apply complete.{0} Peano _; intro M _ _
  have he := Theory.Proof.sound h (pM M)
  simp [models_iff] at he ⊢; exact exists_congr he

private theorem pa_inst_of_all_iff {A B : ArithmeticSemisentence 1}
    (h : Peano ⊢ ∀¹ (A 🡘 B)) (n : Nat) :
    Peano ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] 🡘 B/[(↑n : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  have he := Theory.Proof.sound h (pM M)
  simp [models_iff] at he
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using
    he (ORingStructure.numeral n)

/-- In `Peano`, `OracleDelta1Hypothesis O Opos Oneg` implies that
`oracleCircuitSatPos` and `oracleCircuitSatNeg` give a `𝚫ᴬ₁` presentation of
`oracleCircuitSat O`. -/
theorem pa_oracleCircuitSat_delta1_imp (O : ArithmeticSemisentence 1)
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Peano ⊢ OracleDelta1Hypothesis O Opos Oneg 🡒
      ∀¹ ((oracleCircuitSat O 🡘 (oracleCircuitSatPos Opos Oneg).val) ⋏
          (∼(oracleCircuitSat O) 🡘 (oracleCircuitSatNeg Opos Oneg).val)) := by
  apply complete.{0} Peano _; intro M _ _
  suffices (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := M) ![] →
      ∀ x : M, ((oracleCircuitSat O).Evalb ![x] ↔ (oracleCircuitSatPos Opos Oneg).val.Evalb ![x]) ∧
        (¬(oracleCircuitSat O).Evalb ![x] ↔ (oracleCircuitSatNeg Opos Oneg).val.Evalb ![x]) by
    simpa [models_iff, Semiformula.Evalb] using this
  intro hΔ x
  have hag := (oracleDelta1Hypothesis_eval (V := M) O Opos Oneg).mp hΔ
  exact ⟨(oracleCircuitSatPos_eval hag x).symm, (oracleCircuitSatNeg_eval hag x).symm⟩

/-- Detached version of `pa_oracleCircuitSat_delta1_imp` given a `Peano` proof of
`OracleDelta1Hypothesis O Opos Oneg`. -/
theorem pa_oracleCircuitSat_delta1 {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ ∀¹ ((oracleCircuitSat O 🡘 (oracleCircuitSatPos Opos Oneg).val) ⋏
        (∼(oracleCircuitSat O) 🡘 (oracleCircuitSatNeg Opos Oneg).val)) :=
  Entailment.mdp (pa_oracleCircuitSat_delta1_imp O Opos Oneg) hΔ

/-- In `Peano`, `OracleDelta1Hypothesis O Opos Oneg` implies universal equivalence
between `oracleSpecCert O` and `oracleCertPrenex Opos Oneg`. -/
theorem pa_oracleCertPrenex_equiv_imp (O : ArithmeticSemisentence 1)
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Peano ⊢ OracleDelta1Hypothesis O Opos Oneg 🡒
      ∀¹ (oracleSpecCert O 🡘 oracleCertPrenex Opos Oneg) := by
  have hnorm : Peano ⊢ ∀¹ ((oracleCertPi Opos Oneg).val 🡘 oracleCertPrenex Opos Oneg) :=
    Entailment.WeakerThan.pbl (isigma1_oracleCertPrenex_of_pi Opos Oneg)
  apply complete.{0} Peano _; intro M _ _
  have hn := Theory.Proof.sound hnorm (pM M)
  simp [models_iff, Semiformula.Evalb] at hn
  suffices (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := M) ![] →
      ∀ w : M, (oracleSpecCert O).Evalb ![w] ↔ (oracleCertPrenex Opos Oneg).Evalb ![w] by
    simpa [models_iff, Semiformula.Evalb] using this
  exact fun hΔ w => (oracleCertPi_eval ((oracleDelta1Hypothesis_eval (V := M) O Opos Oneg).mp hΔ) w).symm.trans (hn w)

/-- Detached universal equivalence in `Peano` between `oracleSpecCert O` and
`oracleCertPrenex Opos Oneg`. -/
theorem pa_oracleCertPrenex_equiv {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ ∀¹ (oracleSpecCert O 🡘 oracleCertPrenex Opos Oneg) :=
  Entailment.mdp (pa_oracleCertPrenex_equiv_imp O Opos Oneg) hΔ

/-- Under `Peano ⊢ OracleDelta1Hypothesis O Opos Oneg`, `Peano` proves equivalence of
`∃¹ (oracleSpecCert O)` and `oracleExistsPrenex Opos Oneg`. -/
theorem pa_oracleExistsPrenex_equiv {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ (∃¹ (oracleSpecCert O)) 🡘 oracleExistsPrenex Opos Oneg :=
  pa_exists_of_all_iff (pa_oracleCertPrenex_equiv hΔ)

/-- Pointwise instance equivalence in `Peano` between `(oracleSpecCert O)/[↑w]` and
`(oracleCertPrenex Opos Oneg)/[↑w]` for every standard numeral `w : Nat`. -/
theorem pa_oracleCertPrenex_instance_equiv {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) (w : Nat) :
    Peano ⊢ (oracleSpecCert O)/[(↑w : ClosedTerm ℒₒᵣ)] 🡘
      (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  pa_inst_of_all_iff (pa_oracleCertPrenex_equiv hΔ) w

/-- In `Peano`, `OracleDelta1Hypothesis O Opos Oneg` implies universal equivalence
between `oracleRawPsi O` and `oraclePsi Opos Oneg`. -/
theorem pa_oraclePsi_equiv_imp (O : ArithmeticSemisentence 1)
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Peano ⊢ OracleDelta1Hypothesis O Opos Oneg 🡒
      ∀¹ (oracleRawPsi O 🡘 oraclePsi Opos Oneg) := by
  have hp : Peano ⊢ ∀¹* ((oraclePsiPi Opos Oneg).val 🡘 oraclePsiMatrix Opos Oneg) :=
    Entailment.WeakerThan.pbl (isigma1_oraclePsiMatrix_of_pi Opos Oneg)
  apply complete.{0} Peano _; intro M _ _
  have hs := Theory.Proof.sound hp (pM M)
  simp [models_iff] at hs
  suffices (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := M) ![] →
      ∀ e : M, (oracleRawPsi O).Evalb ![e] ↔ (oraclePsi Opos Oneg).Evalb ![e] by
    simpa [models_iff, Semiformula.Evalb] using this
  intro hΔ e
  have hag := (oracleDelta1Hypothesis_eval (V := M) O Opos Oneg).mp hΔ
  have hraw : (oracleRawPsi O).Evalb ![e] ↔ ∃ c k : M, (oracleSpecCert O).Evalb ![pack e c k] := by
    simp [oracleRawPsi, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
  have hpsi : (oraclePsi Opos Oneg).Evalb ![e] ↔ ∃ c k : M, (oraclePsiMatrix Opos Oneg).Evalb ![k, c, e] := by
    simp [oraclePsi, rawCert, Semiformula.Evalb, Matrix.fun_eq_vec_three]
  rw [hraw, hpsi]
  refine exists_congr fun c => exists_congr fun k => ?_
  have hs' : (oraclePsiPi Opos Oneg).val.Evalb ![k, c, e] ↔ (oraclePsiMatrix Opos Oneg).Evalb ![k, c, e] := by
    simpa [Semiformula.Evalb, ← Matrix.fun_eq_vec_three] using hs ![k, c, e]
  rw [← hs', ← oracleCertPi_eval hag (pack e c k)]
  simp [oraclePsiPi, Semiformula.Evalb, Semiformula.eval_substs, Matrix.constant_eq_singleton,
    Matrix.fun_eq_vec_four, or_iff_not_imp_left]

/-- Detached universal equivalence in `Peano` between `oracleRawPsi O` and
`oraclePsi Opos Oneg`. -/
theorem pa_oraclePsi_equiv {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ ∀¹ (oracleRawPsi O 🡘 oraclePsi Opos Oneg) :=
  Entailment.mdp (pa_oraclePsi_equiv_imp O Opos Oneg) hΔ

/-- Under `Peano ⊢ OracleDelta1Hypothesis O Opos Oneg`, `Peano` proves equivalence of
`∃¹ (oracleRawPsi O)` and `∃¹ (oraclePsi Opos Oneg)`. -/
theorem pa_oraclePsi_exists_equiv {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ (∃¹ (oracleRawPsi O)) 🡘 (∃¹ (oraclePsi Opos Oneg)) :=
  pa_exists_of_all_iff (pa_oraclePsi_equiv hΔ)

/-- Pointwise instance equivalence in `Peano` between `(oracleRawPsi O)/[↑e]` and
`(oraclePsi Opos Oneg)/[↑e]` for every standard program code `e : Nat`. -/
theorem pa_oraclePsi_instance_equiv {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) (e : Nat) :
    Peano ⊢ (oracleRawPsi O)/[(↑e : ClosedTerm ℒₒᵣ)] 🡘
      (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  pa_inst_of_all_iff (pa_oraclePsi_equiv hΔ) e

/-- Under `Peano ⊢ OracleDelta1Hypothesis O Opos Oneg`, `Peano` proves that the
packed existential sentence `oracleExistsPrenex Opos Oneg` is equivalent to the visible-clock
existential `∃¹ (oraclePsi Opos Oneg)`. -/
theorem pa_oracleExistsPrenex_iff_exists_psi {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ oracleExistsPrenex Opos Oneg 🡘 (∃¹ (oraclePsi Opos Oneg)) := by
  apply complete.{0} Peano _; intro M _ _
  have h1 := Theory.Proof.sound (pa_oracleExistsPrenex_equiv hΔ) (pM M)
  have h2 := Theory.Proof.sound (pa_oraclePsi_equiv hΔ) (pM M)
  simp [models_iff] at h1 h2 ⊢; rw [← h1]
  refine ⟨fun ⟨w, hw⟩ => ⟨program w, (h2 (program w)).mp ?_⟩, fun ⟨e, he⟩ => ?_⟩
  · simp [oracleRawPsi, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
    exact ⟨coefficient w, exponent w, by simpa using hw⟩
  · have hr := (h2 e).mpr he
    simp [oracleRawPsi, Semiformula.eval_substs, Matrix.fun_eq_vec_four] at hr
    obtain ⟨c, k, hck⟩ := hr; exact ⟨pack e c k, hck⟩

/-- Under `Peano ⊢ OracleDelta1Hypothesis O Opos Oneg`, `Peano` proves that
`oracleCorrect O ⋏ oraclePolytime O` is universally equivalent to `oraclePsi Opos Oneg`. -/
theorem pa_correct_and_polytime_iff_psi {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ ∀¹ ((oracleCorrect O ⋏ oraclePolytime O) 🡘 oraclePsi Opos Oneg) := by
  apply complete.{0} Peano _; intro M _ _
  have h1 := Theory.Proof.sound (pa_correct_and_polytime_iff_rawPsi O) (pM M)
  have h2 := Theory.Proof.sound (pa_oraclePsi_equiv hΔ) (pM M)
  simp [models_iff] at h1 h2 ⊢; exact fun e => (h1 e).trans (h2 e)

/-- Forward implication of `pa_correct_and_polytime_iff_psi` in `Peano`. -/
theorem pa_correct_and_polytime_imp_psi {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) :
    Peano ⊢ ∀¹ ((oracleCorrect O ⋏ oraclePolytime O) 🡒 oraclePsi Opos Oneg) := by
  apply complete.{0} Peano _; intro M _ _
  have h := Theory.Proof.sound (pa_correct_and_polytime_iff_psi hΔ) (pM M)
  simp [models_iff] at h ⊢; exact fun e hc hp => (h e).mp ⟨hc, hp⟩

/-- Pointwise instance of `pa_correct_and_polytime_iff_psi` at any standard program
code `U : Nat`. -/
theorem pa_correct_and_polytime_instance_iff_psi {O : ArithmeticSemisentence 1} {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) (U : Nat) :
    Peano ⊢ (((oracleCorrect O)/[(↑U : ClosedTerm ℒₒᵣ)] ⋏
        (oraclePolytime O)/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      (oraclePsi Opos Oneg)/[(↑U : ClosedTerm ℒₒᵣ)]) :=
  pa_inst_of_all_iff (pa_correct_and_polytime_iff_psi hΔ) U

/-- Same-program adequacy bridge: if `Peano` proves `E`, proves `(oracleCorrect O)/[↑U]`,
and proves `E 🡒 (oraclePolytime O)/[↑U]` for the same standard program `U : Nat`, then
`Peano ⊢ (oraclePsi Opos Oneg)/[↑U]` under a `Peano`-provable `𝚫ᴬ₁` oracle presentation. -/
theorem pa_q4_imp_psi_instance {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1} {E : ArithmeticSentence} {U : Nat}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) (hE : Peano ⊢ E)
    (hcorr : Peano ⊢ (oracleCorrect O)/[(↑U : ClosedTerm ℒₒᵣ)])
    (hpoly : Peano ⊢ (E 🡒 (oraclePolytime O)/[(↑U : ClosedTerm ℒₒᵣ)])) :
    Peano ⊢ (oraclePsi Opos Oneg)/[(↑U : ClosedTerm ℒₒᵣ)] := by
  have heq := pa_correct_and_polytime_instance_iff_psi hΔ U
  cl_prover [hE, hcorr, hpoly, heq]

/-- Same-program polynomial-time proof obstruction: if `Peano ⊢ E` and no standard
program `e : Nat` satisfies `Peano ⊢ (oraclePsi Opos Oneg)/[↑e]`, then no single standard
program `U : Nat` can simultaneously satisfy `Peano ⊢ (oracleCorrect O)/[↑U]` and
`Peano ⊢ E 🡒 (oraclePolytime O)/[↑U]`. -/
theorem not_same_program_q4_of_no_named_psi {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1} {E : ArithmeticSentence}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) (hE : Peano ⊢ E)
    (hno : ∀ e : Nat, Peano ⊬ (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    ¬∃ U : Nat, (Peano ⊢ (oracleCorrect O)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ (E 🡒 (oraclePolytime O)/[(↑U : ClosedTerm ℒₒᵣ)])) :=
  fun ⟨U, hcorr, hpoly⟩ => hno U (pa_q4_imp_psi_instance hΔ hE hcorr hpoly)

private def packSigma1Def' : 𝚺ᴬ₁.Semisentence 4 := .mkSigma “w e c k. !packDef.val w e c k”
private instance pack_sigma1_defined' {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₃[V] pack via packSigma1Def' :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; simp [packSigma1Def']

/-- If `Peano` proves the packed prenex certificate at `CodedClockedFamily.index U c k`,
then `Peano` proves `(oraclePsi Opos Oneg)/[↑U]` for the underlying program `U`. -/
theorem pa_oraclePsi_of_pa_oracleCertPrenex_index {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg) (U c k : Nat)
    (hw : Peano ⊢ (oracleCertPrenex Opos Oneg)/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)]) :
    Peano ⊢ (oraclePsi Opos Oneg)/[(↑U : ClosedTerm ℒₒᵣ)] := by
  let w := PNP.CodedClockedFamily.index U c k
  apply complete.{0} Peano _; intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (pM M)
  have hcert := Theory.Proof.sound (pa_oracleCertPrenex_equiv hΔ) (pM M)
  have hpsiE := Theory.Proof.sound (pa_oraclePsi_equiv hΔ) (pM M)
  have hwM := Theory.Proof.sound hw (pM M)
  have hpck : (w : M) = pack (U : M) (c : M) (k : M) := by
    dsimp [w]; rw [← pack_nat U c k]
    exact DefinedFunction.shigmaOne_absolute_func M pack_sigma1_defined' pack_sigma1_defined' ![U, c, k]
  simp [models_iff] at hcert hpsiE
  have hw_eval : (oracleSpecCert O).Evalb (M := M) ![pack (U : M) (c : M) (k : M)] := by
    rw [← hpck, hcert (w : M)]
    simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
      Matrix.constant_eq_singleton, numeral_eq_natCast] using hwM
  have hrawU : (oracleRawPsi O).Evalb (M := M) ![(U : M)] := by
    simp [oracleRawPsi, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
    exact ⟨(c : M), (k : M), hw_eval⟩
  simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
    Matrix.constant_eq_singleton, numeral_eq_natCast] using (hpsiE (U : M)).mp hrawU

/-- Contrapositive of `pa_oraclePsi_of_pa_oracleCertPrenex_index`: if `Peano` proves
`(oraclePsi Opos Oneg)/[↑e]` for no standard program `e`, then it proves
`(oracleCertPrenex Opos Oneg)/[↑w]` for no packed numeral `w`. -/
theorem no_named_oracleCertPrenex_of_no_named_psi {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1}
    (hΔ : Peano ⊢ OracleDelta1Hypothesis O Opos Oneg)
    (hno : ∀ e : Nat, Peano ⊬ (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    ∀ w : Nat, Peano ⊬ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)] := fun w hw =>
  hno w.unpair.1 (pa_oraclePsi_of_pa_oracleCertPrenex_index hΔ
    w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2
    (by simpa [PNP.CodedClockedFamily.index] using hw))

/-- Standard-`Nat` semantics of `oracleCertPrenex Opos Oneg` when `O` defines `A` and
`OracleDelta1Hypothesis O Opos Oneg` holds in `Nat`. -/
theorem oracleCertPrenex_nat_iff {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1} {A : Word → Bool}
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (hΔ_nat : (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := Nat) ![]) (w : Nat) :
    (oracleCertPrenex Opos Oneg).Evalb (M := Nat) ![w] ↔
      ∀ xs : Word,
        OracleTapeMachine.evalCode (program (w : Nat)) A xs
          ((coefficient (w : Nat)) * (xs.length + 1) ^ (exponent (w : Nat))) = some (satBool A xs) := by
  have hn := Theory.Proof.sound (isigma1_oracleCertPrenex_of_pi Opos Oneg)
    pNS1
  simp [models_iff, Semiformula.Evalb] at hn
  exact (hn w).symm.trans
    ((oracleCertPi_eval ((oracleDelta1Hypothesis_eval (V := Nat) O Opos Oneg).mp hΔ_nat) w).trans
      (oracleSpecCert_nat_iff O A hA w))

/-- Unpacked form of `oracleCertPrenex_nat_iff` at `CodedClockedFamily.index e c k`. -/
theorem oracleCertPrenex_index_nat_iff {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1} {A : Word → Bool}
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (hΔ_nat : (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := Nat) ![]) (e c k : Nat) :
    (oracleCertPrenex Opos Oneg).Evalb (M := Nat) ![PNP.CodedClockedFamily.index e c k] ↔
      ∀ xs : Word, OracleTapeMachine.evalCode e A xs (c * (xs.length + 1) ^ k) = some (satBool A xs) := by
  rw [oracleCertPrenex_nat_iff hA hΔ_nat, ← oracleSpecCert_nat_iff O A hA,
    oracleSpecCert_index_nat_iff O A hA]

/-- Standard-`Nat` equivalence between `oracleExistsPrenex Opos Oneg` and
`InPA A (satBool A)` when `O` defines `A` and `(Opos, Oneg)` is a `𝚫ᴬ₁` presentation of `O` in
`Nat`. -/
theorem oracleExistsPrenex_nat_iff_inPA {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1} {A : Word → Bool}
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (hΔ_nat : (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := Nat) ![]) :
    (oracleExistsPrenex Opos Oneg).Evalb (M := Nat) ![] ↔ InPA A (satBool A) := by
  have hn := Theory.Proof.sound (isigma1_oracleCertPrenex_of_pi Opos Oneg)
    pNS1
  simp [models_iff, Semiformula.Evalb] at hn
  have heqw : ∀ w : Nat, (oracleCertPrenex Opos Oneg).Eval (M := Nat) ![w] Empty.elim ↔
      (oracleSpecCert O).Eval (M := Nat) ![w] Empty.elim := fun w =>
    (hn w).symm.trans (oracleCertPi_eval ((oracleDelta1Hypothesis_eval (V := Nat) O Opos Oneg).mp hΔ_nat) w)
  exact (show (oracleExistsPrenex Opos Oneg).Evalb (M := Nat) ![] ↔
      (∃¹ (oracleSpecCert O)).Evalb (M := Nat) ![] by
    simp only [oracleExistsPrenex, Semiformula.Evalb, Semiformula.eval_ex, heqw]).trans
    (oracleSpecExists_nat_iff_inPA O A hA)

/-- Standard-`Nat` semantics of `oraclePsi Opos Oneg`: program `e` satisfies it in
`Nat` iff there exist polynomial clock parameters `(c, k)` under which `e` decides `satBool A`. -/
theorem oraclePsi_nat_iff {O : ArithmeticSemisentence 1}
    {Opos Oneg : 𝚺ᴬ₁.Semisentence 1} {A : Word → Bool}
    (hA : ∀ q : Word, O.Evalb (M := Nat) ![encodeWordNat q] ↔ A q = true)
    (hΔ_nat : (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := Nat) ![]) (e : Nat) :
    (oraclePsi Opos Oneg).Evalb (M := Nat) ![e] ↔
      ∃ c k : Nat, ∀ xs : Word,
        OracleTapeMachine.evalCode e A xs (c * (xs.length + 1) ^ k) = some (satBool A xs) := by
  have heq := Theory.Proof.sound (pa_oraclePsi_equiv_imp O Opos Oneg)
    pNP
  simp [models_iff, Semiformula.Evalb] at heq
  exact (heq hΔ_nat e).symm.trans (oracleRawPsi_nat_iff O A hA e)

end OraclePrenexBoundedCertificates

/-! ### Section 4.5: `StandardRoot.Heyting` & `ExistentialClockErasure` Consequences -/

section OracleHeytingConsequences
open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure PNP.ReadingTranslation
open PNP.NegativeTranslation PNP.NegativeCertificates PNP.ObjectLogic

/-- In `Heyting`, the negative translation `(oracleCertPrenex Opos Oneg)ᴺ` is
universally equivalent to its direct `intuitionisticReading`. -/
theorem heyting_oracleCertPrenex_universal_erasure (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Heyting ⊢ ∀¹ ((oracleCertPrenex Opos Oneg)ᴺ 🡘 intuitionisticReading (oracleCertPrenex Opos Oneg)) :=
  heyting_universal_erasure (oracleCertPrenex Opos Oneg) (oracleCertPrenex_supported Opos Oneg)

/-- In `Heyting`, `∃¹ (oracleCertPrenex Opos Oneg)ᴺ` is equivalent to
`∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)`. -/
theorem heyting_oracleCertPrenex_existential_erasure (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Heyting ⊢ (∃¹ (oracleCertPrenex Opos Oneg)ᴺ) 🡘 (∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) :=
  heyting_existential_erasure (oracleCertPrenex Opos Oneg) (oracleCertPrenex_supported Opos Oneg)

/-- In `Heyting`, the negative translation and direct `intuitionisticReading` of
`(oracleCertPrenex Opos Oneg)/[↑w]` are equivalent for every standard numeral `w : Nat`. -/
theorem heyting_oracleCertPrenex_instance_erasure (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) (w : Nat) :
    Heyting ⊢ ((oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)])ᴺ 🡘
      intuitionisticReading ((oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  heyting_sentence_erasure _ ((oracleCertPrenex_supported Opos Oneg).rew _)

/-- For every standard numeral `w : Nat`, `Heyting` proves the `intuitionisticReading`
of `(oracleCertPrenex Opos Oneg)/[↑w]` iff `Peano` proves `(oracleCertPrenex Opos Oneg)/[↑w]`. -/
theorem heyting_oracleCertPrenex_instance_iff_pa (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) (w : Nat) :
    (Heyting ⊢ intuitionisticReading ((oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)])) ↔
      (Peano ⊢ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  reading_provable_iff_pa _ ((oracleCertPrenex_supported Opos Oneg).rew _)

/-- Witness extraction for the negative-translated existential: `Heyting` proves
`∃¹ (oracleCertPrenex Opos Oneg)ᴺ` iff `Peano` proves `(oracleCertPrenex Opos Oneg)/[↑w]` for
some standard numeral `w : Nat`. -/
theorem oracleCertPrenex_negative_existential_iff_pa_certificate (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Heyting ⊢ ∃¹ (oracleCertPrenex Opos Oneg)ᴺ) ↔
      ∃ w : Nat, Peano ⊢ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.NegativeCertificates.negative_existential_iff_pa_certificate (oracleCertPrenex Opos Oneg)

/-- Witness extraction for the direct intuitionistic reading: `Heyting` proves
`∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)` iff `Peano` proves
`(oracleCertPrenex Opos Oneg)/[↑w]` for some standard numeral `w : Nat`. -/
theorem oracleCertPrenex_existential_iff_pa_certificate (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Heyting ⊢ ∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) ↔
      ∃ w : Nat, Peano ⊢ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  existential_iff_pa_certificate (oracleCertPrenex Opos Oneg) (oracleCertPrenex_supported Opos Oneg)

/-- `Peano` proves `oracleExistsPrenex Opos Oneg` iff `Heyting` proves
`∼∼(∃¹ (oracleCertPrenex Opos Oneg)ᴺ)`. -/
theorem pa_oracleExistsPrenex_iff_negative_doubleNeg (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Peano ⊢ oracleExistsPrenex Opos Oneg) ↔
      (Heyting ⊢ ∼∼(∃¹ (oracleCertPrenex Opos Oneg)ᴺ)) :=
  PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation (oracleCertPrenex Opos Oneg)

private theorem heyting_dn_of_imp {P Q : Sentenceᵢ ℒₒᵣ}
    (hc : H ⊢ (P : Propositionᵢ ℒₒᵣ) 🡒 (Q : Propositionᵢ ℒₒᵣ)) (h : Heyting ⊢ ∼∼P) :
    Heyting ⊢ ∼∼Q := by
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_neg] using Entailment.mdp (Entailment.CNNNN_of_C hc)
    (by simpa only [LogicalConnective.HomClass.map_neg] using OpenTheory.ofTheory (T := H) h)

/-- `Peano` proves `oracleExistsPrenex Opos Oneg` iff `Heyting` proves
`∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))`. -/
theorem pa_oracleExistsPrenex_iff_heyting_doubleNeg (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Peano ⊢ oracleExistsPrenex Opos Oneg) ↔
      (Heyting ⊢ ∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))) := by
  have he : H ⊢ ((∃¹ (oracleCertPrenex Opos Oneg)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := H) (heyting_oracleCertPrenex_existential_erasure Opos Oneg)
  exact (pa_oracleExistsPrenex_iff_negative_doubleNeg Opos Oneg).trans
    ⟨heyting_dn_of_imp (Entailment.C_of_E_mp he), heyting_dn_of_imp (Entailment.C_of_E_mpr he)⟩

/-- Double-negation stability of `∃¹ (oracleCertPrenex Opos Oneg)ᴺ` in `Heyting` holds
iff there is a single standard numeral `w : Nat` that `Peano` proves works conditionally on
`oracleExistsPrenex Opos Oneg`. -/
theorem oracleCertPrenex_r01_negative_stability_iff_conditional_pa (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Heyting ⊢ (∼∼(∃¹ (oracleCertPrenex Opos Oneg)ᴺ) 🡒 ∃¹ (oracleCertPrenex Opos Oneg)ᴺ)) ↔
      ∃ w : Nat, Peano ⊢ (oracleExistsPrenex Opos Oneg 🡒
        (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  PNP.NegativeCertificates.stability_iff_conditional_pa_certificate (oracleCertPrenex Opos Oneg)

/-- Double-negation stability of `∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)`
in `Heyting` holds iff some standard numeral `w : Nat` is provably a witness in `Peano`
conditionally on `oracleExistsPrenex Opos Oneg`. -/
theorem oracleCertPrenex_r01_stability_iff_conditional_pa (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) 🡒
        ∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))) ↔
      ∃ w : Nat, Peano ⊢ (oracleExistsPrenex Opos Oneg 🡒
        (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate
    (oracleCertPrenex Opos Oneg) (oracleCertPrenex_supported Opos Oneg)

/-- When `oracleExistsPrenex Opos Oneg` is false in `Nat`, double-negation stability
of `∃¹ (oracleCertPrenex Opos Oneg)ᴺ` in `Heyting` is equivalent to `Peano` refuting
`oracleExistsPrenex Opos Oneg`. -/
theorem oracleCertPrenex_r02_negative_stability_iff_pa_refutation (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hfalse : ¬(oracleExistsPrenex Opos Oneg).Eval (M := Nat) ![] Empty.elim) :
    (Heyting ⊢ (∼∼(∃¹ (oracleCertPrenex Opos Oneg)ᴺ) 🡒 ∃¹ (oracleCertPrenex Opos Oneg)ᴺ)) ↔
      (Peano ⊢ ∼(oracleExistsPrenex Opos Oneg)) :=
  PNP.NegativeCertificates.false_pi_one_stability_iff_pa_refutation
    (oracleCertPrenex Opos Oneg) (oracleCertPrenex_pi1 Opos Oneg) hfalse

/-- When `oracleExistsPrenex Opos Oneg` is false in `Nat`, double-negation stability
of `∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)` in `Heyting` is equivalent to
`Peano` refuting `oracleExistsPrenex Opos Oneg`. -/
theorem oracleCertPrenex_r02_stability_iff_pa_refutation (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hfalse : ¬(oracleExistsPrenex Opos Oneg).Eval (M := Nat) ![] Empty.elim) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) 🡒
        ∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))) ↔
      (Peano ⊢ ∼(oracleExistsPrenex Opos Oneg)) :=
  (stability_provability_erasure (oracleCertPrenex Opos Oneg)
    (oracleCertPrenex_supported Opos Oneg)).symm.trans
    (oracleCertPrenex_r02_negative_stability_iff_pa_refutation Opos Oneg hfalse)

/-- Given `Peano ⊢ oracleExistsPrenex Opos Oneg`, double-negation stability of
`∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)` in `Heyting` is equivalent to `Peano`
proving `(oracleCertPrenex Opos Oneg)/[↑w]` for some standard numeral `w : Nat`. -/
theorem oracleCertPrenex_r03_stability_iff_certificate (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hpa : Peano ⊢ oracleExistsPrenex Opos Oneg) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) 🡒
        ∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))) ↔
      ∃ w : Nat, Peano ⊢ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  (stability_provability_erasure (oracleCertPrenex Opos Oneg)
    (oracleCertPrenex_supported Opos Oneg)).symm.trans
    (PNP.NegativeCertificates.negative_existential_stability_iff_certificate
      (oracleCertPrenex Opos Oneg) hpa)

/-- Unprovability bundle for the direct intuitionistic reading of `oracleCertPrenex`:
if `Peano` proves `oracleExistsPrenex Opos Oneg` without proving any named instance `w : Nat`,
then `Heyting` proves its double negation but proves neither the existential nor its
double-negation stability. -/
theorem oracleCertPrenex_faithful_consequences (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (h_exists : Peano ⊢ oracleExistsPrenex Opos Oneg)
    (h_no_named : ∀ w : Nat, Peano ⊬ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))) ∧
      (Heyting ⊬ ∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) ∧
      (Heyting ⊬ (∼∼(∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg)) 🡒
        ∃¹ intuitionisticReading (oracleCertPrenex Opos Oneg))) :=
  let hnn := (pa_oracleExistsPrenex_iff_heyting_doubleNeg Opos Oneg).mp h_exists
  let hnot : Heyting ⊬ _ := fun h =>
    let ⟨w, hw⟩ := (oracleCertPrenex_existential_iff_pa_certificate Opos Oneg).mp h
    h_no_named w hw
  ⟨hnn, hnot, not_stable hnn hnot⟩

/-- Unprovability bundle for the negative-translated existential
`∃¹ (oracleCertPrenex Opos Oneg)ᴺ` under the same `Peano` hypotheses as
`oracleCertPrenex_faithful_consequences`. -/
theorem oracleCertPrenex_negative_consequences (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (h_exists : Peano ⊢ oracleExistsPrenex Opos Oneg)
    (h_no_named : ∀ w : Nat, Peano ⊬ (oracleCertPrenex Opos Oneg)/[(↑w : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (oracleCertPrenex Opos Oneg)ᴺ)) ∧
      (Heyting ⊬ ∃¹ (oracleCertPrenex Opos Oneg)ᴺ) ∧
      (Heyting ⊬ (∼∼(∃¹ (oracleCertPrenex Opos Oneg)ᴺ) 🡒 ∃¹ (oracleCertPrenex Opos Oneg)ᴺ)) :=
  let hnn := (pa_oracleExistsPrenex_iff_negative_doubleNeg Opos Oneg).mp h_exists
  let hnot : Heyting ⊬ _ := fun h =>
    let ⟨w, hw⟩ := (oracleCertPrenex_negative_existential_iff_pa_certificate Opos Oneg).mp h
    h_no_named w hw
  ⟨hnn, hnot, not_stable hnn hnot⟩

/-- In `Heyting`, the negative translation of `∃¹ (oraclePsi Opos Oneg)` is equivalent
to the double-negated intuitionistic reading of `∃¹ (oraclePsi Opos Oneg)`. -/
theorem heyting_oraclePsi_doubleNeg_erasure (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    Heyting ⊢ (∃¹ (oraclePsi Opos Oneg))ᴺ 🡘 ∼∼(∃¹ (intuitionisticReading (oraclePsi Opos Oneg))) :=
  heyting_rawCert_doubleNeg_erasure (oraclePsiMatrix Opos Oneg) (oraclePsiMatrix_supported Opos Oneg)

/-- Pointwise double-negation erasure in `Heyting` for `(oraclePsi Opos Oneg)/[↑e]` at
every standard program code `e : Nat`. -/
theorem heyting_oraclePsi_instance_doubleNeg_erasure (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) (e : Nat) :
    Heyting ⊢ ((oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)])ᴺ 🡘
      ∼∼(intuitionisticReading ((oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)])) :=
  heyting_rawCert_instance_doubleNeg_erasure
    (oraclePsiMatrix Opos Oneg) (oraclePsiMatrix_supported Opos Oneg) e

/-- `Peano` proves `∃¹ (oraclePsi Opos Oneg)` iff `Heyting` proves
`∼∼(∃¹ intuitionisticReading (oraclePsi Opos Oneg))`. -/
theorem pa_iff_heyting_doubleNeg_oraclePsi (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Peano ⊢ ∃¹ (oraclePsi Opos Oneg)) ↔
      (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (oraclePsi Opos Oneg)))) :=
  pa_iff_heyting_doubleNeg_rawCert (oraclePsiMatrix Opos Oneg) (oraclePsiMatrix_supported Opos Oneg)

/-- For every standard program code `e : Nat`, `Peano` proves
`(oraclePsi Opos Oneg)/[↑e]` iff `Heyting` proves
`∼∼(intuitionisticReading ((oraclePsi Opos Oneg)/[↑e]))`. -/
theorem pa_oraclePsi_instance_iff_heyting_doubleNeg (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) (e : Nat) :
    (Peano ⊢ (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]) ↔
      (Heyting ⊢ ∼∼(intuitionisticReading ((oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]))) := by
  have hiff := Entailment.iff_of_E (show H ⊢
      ((((oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∼∼(intuitionisticReading ((oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)])) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) by
    simpa only [oraclePsi, LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H)
      (heyting_rawCert_instance_doubleNeg_erasure (oraclePsiMatrix Opos Oneg) (oraclePsiMatrix_supported Opos Oneg) e))
  exact ⟨fun hpa => OpenTheory.toTheory (T := H) (hiff.mp (by
      simpa only [Semiformula.rew_doubleNegation] using
        OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting hpa))),
    fun hha => (PNP.NegativeCertificates.pa_negative_provable_iff _).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa (OpenTheory.toTheory (T := H)
        (hiff.mpr (OpenTheory.ofTheory (T := H) hha))))⟩

/-- Witness extraction for `oraclePsi`: a `Heyting` proof of
`∃¹ intuitionisticReading (oraclePsi Opos Oneg)` yields a standard program code `e : Nat` with
`Peano ⊢ (oraclePsi Opos Oneg)/[↑e]`. -/
theorem heyting_oraclePsi_has_pa_certificate (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (h : Heyting ⊢ ∃¹ (intuitionisticReading (oraclePsi Opos Oneg))) :
    ∃ e : Nat, Peano ⊢ (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  heyting_rawCert_has_pa_certificate (oraclePsiMatrix Opos Oneg) h

/-- Full `(e, c, k)` witness characterization: `Heyting` proves
`∃¹ intuitionisticReading (oraclePsi Opos Oneg)` iff there exist standard `e, c, k : Nat` such
that `Peano` proves `oraclePsiMatrix Opos Oneg` at `(k, c, e)`. -/
theorem heyting_oraclePsi_exists_iff_pa_instance (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) :
    (Heyting ⊢ ∃¹ (intuitionisticReading (oraclePsi Opos Oneg))) ↔
      ∃ e c k : Nat, Peano ⊢
        (oraclePsiMatrix Opos Oneg ⇜
          ![(↑k : ClosedTerm ℒₒᵣ), (↑c : ClosedTerm ℒₒᵣ), (↑e : ClosedTerm ℒₒᵣ)]) :=
  heyting_rawCert_exists_iff_pa_instance
    (oraclePsiMatrix Opos Oneg) (oraclePsiMatrix_supported Opos Oneg)

/-- If `Heyting` proves double-negation stability of
`∃¹ intuitionisticReading (oraclePsi Opos Oneg)`, then there exists a standard program `e : Nat`
whose `oraclePsi` instance is provable in `Peano` conditionally on `∃¹ (oraclePsi Opos Oneg)`. -/
theorem heyting_oraclePsi_stability_conditional_certificate (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hs : Heyting ⊢ (∼∼(∃¹ (intuitionisticReading (oraclePsi Opos Oneg))) 🡒
        ∃¹ (intuitionisticReading (oraclePsi Opos Oneg)))) :
    ∃ e : Nat, Peano ⊢ ((∃¹ (oraclePsi Opos Oneg)) 🡒
      (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]) :=
  heyting_rawCert_stability_conditional_certificate (oraclePsiMatrix Opos Oneg) hs

/-- Unprovability bundle for the direct intuitionistic reading of `oraclePsi`: if
`Peano` proves `∃¹ (oraclePsi Opos Oneg)` without proving `(oraclePsi Opos Oneg)/[↑e]` for any
standard program `e : Nat`, then `Heyting` proves its double negation but proves neither the
existential nor its double-negation stability. -/
theorem oraclePsi_faithful_consequences (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (h_exists : Peano ⊢ ∃¹ (oraclePsi Opos Oneg))
    (h_no_named : ∀ e : Nat, Peano ⊬ (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (oraclePsi Opos Oneg)))) ∧
      (Heyting ⊬ ∃¹ (intuitionisticReading (oraclePsi Opos Oneg))) ∧
      (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (oraclePsi Opos Oneg))) 🡒
        ∃¹ (intuitionisticReading (oraclePsi Opos Oneg)))) :=
  rawCert_faithful_consequences
    (oraclePsiMatrix Opos Oneg) (oraclePsiMatrix_supported Opos Oneg) h_exists h_no_named

/-- Unprovability bundle for the negative-translated existential
`∃¹ (oraclePsi Opos Oneg)ᴺ` under the same `Peano` hypotheses as
`oraclePsi_faithful_consequences`. -/
theorem oraclePsi_negative_consequences (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (h_exists : Peano ⊢ ∃¹ (oraclePsi Opos Oneg))
    (h_no_named : ∀ e : Nat, Peano ⊬ (oraclePsi Opos Oneg)/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (oraclePsi Opos Oneg)ᴺ)) ∧
      (Heyting ⊬ ∃¹ (oraclePsi Opos Oneg)ᴺ) ∧
      (Heyting ⊬ (∼∼(∃¹ (oraclePsi Opos Oneg)ᴺ) 🡒 ∃¹ (oraclePsi Opos Oneg)ᴺ)) :=
  rawCert_negative_consequences (oraclePsiMatrix Opos Oneg) h_exists h_no_named
end OracleHeytingConsequences
end ArithmeticCertificates
end PNP.OracleCircuitVerifier
