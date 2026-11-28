import PNP.CircuitClosureOracle
import PNP.ArithmeticOracleCore
import PNP.ArithmeticSquareExecution
import PNP.OracleOneQueryApplication
import PNP.OneQueryTableFacts

/-!
# Arithmetized Oracle-Circuit Closure (`B*`) and Uniform One-Query Solver (`PNP.ArithmeticCircuitClosure`)

This module internalizes oracle-circuit parsing/evaluation, the dyadic bitset
circuit-closure oracle `B*` and its finite extensions, the fresh-block test
circuit, and the uniform linear-clock execution of `OneQueryCandidate.program e 0 0`
inside `𝗜𝚺₁` and `Peano`:

1. **Word, Unary, Packet, and Bitset Codecs (`WordAndPacketCodec`, `WordAndPacketNat`):**
   Provides `𝚺ᴬ₁`-definable binary-word concatenation (`concatWord`), bit
   prepending (`prependBit`), slicing (`sliceWord`), unary encoding/parsing
   (`appendUnary`, `parseUnaryAt`), self-delimiting bounded-acceptance packets
   `0 · 1^e 0 · 1^{|x|} 0 · x · 1^s 0` (`encodePacketHFS`, `parsePacketHFS`),
   and dyadic bitset conversion (`bitsHFS`, `ofBitsHFS`), with `Nat`
   correspondence.
2. **Internalized Oracle Circuits & Fresh-Block Test Circuits (`OracleCircuitInternal`,
   `OracleCircuitTierB`, `OracleCircuitNat`):**
   Defines packed gates (`packGate`), well-formedness (`GateValidHFS`,
   `WellFormedHFS`), canonical round-trip circuit parsing/encoding
   (`parseCircuitHFS`, `encodeCircuitHFS`), parametric `𝚺ᴬ₁` gate evaluation
   and satisfiability (`evaluateCircuitVal`, `satBoolVal`), trace-based
   satisfiability `satFormula O` for an *arbitrary* first-order oracle formula
   `O` in `Peano` (with oracle transport `pa_sat_transport`,
   `pa_sat_transport_short`, and agreement `pa_sat_agrees_defined`), and the
   quadratic-size fresh-block test circuit `testCircuitHFS n` querying `1 · z`
   (`satBoolVal_testCircuitHFS`, `pa_testCircuit_sat`).
3. **Dyadic Bitset Closure Oracle `B*` (`BStarInternal`, `BStarTierB`, `BStarNat`):**
   Constructs `bstarBitsHFS` by rank-ordered primitive recursion, defines
   `bstarVal1` / `bstarDef` and reserved-prefix finite extensions
   `finiteBstarVal` / `finiteBstarDef` (for tables satisfying `ReservedTable`),
   proves the packet fixed-point equations (`bstarVal1_packet`,
   `finiteBstarVal_packet`, `pa_bstar_packet`, `pa_finiteBstar_packet`) and
   vanishing on `1`-prefixed words (`pa_bstar_prefix_one`), and establishes
   `Nat` correspondence and `𝚺ᴬ₁` absoluteness.
4. **Uniform One-Query Compiler & Linear-Clock Execution (`OneQueryCompiler`,
   `OneQueryCompilerNat`, `UniformOneQuerySolver`, `OneQuerySolverTierB`):**
   Internalizes `OneQueryCandidate.program e 0 0` as `compileOneQuery e`
   (`2 * e + 22` states), proves exact symbolic execution in `𝗜𝚺₁` within
   `3 * e + 11 * wlen x + 20 ≤ (3 * e + 31) * (wlen x + 1)` steps emitting the
   singleton query transcript `[encodePacketHFS e x 0]`
   (`execOracle_compileOneQuery_spec`), and derives the `Peano`-provable
   uniform linear-clock solvers (`pa_one_query_solver`,
   `pa_finiteBstar_uniform_solver`, `pa_reserved_table_solves_oracle`).

**Scope boundary.** This module provides the arithmetized oracle-circuit
closure and uniform one-query solver primitives; finite diagonalization
schedules and oracle-separation consistency switches are built downstream.
-/
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PNP.ArithmeticCircuitClosure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.WordNormalization PNP.HFSWordTable PNP.ArithmeticOracleCore

local notation "wlen" => WordNormalization.length

local elab "oring" : tactic => do
  let t1 ← `(tactic| ring1); let t2 ← `(tactic| ring)
  Lean.Meta.withConfig ({ · with zetaDelta := false }) (Lean.Elab.Tactic.evalTactic t1) <|> Lean.Elab.Tactic.evalTactic t2

-- Internal metaprogramming helpers (`fast_hp`, `unfold_ex_fwd/bwd`, `intro_ex_eqs`)
-- used to discharge `𝚺ᴬ₁`/`𝚷ᴬ₁` definability side-conditions and existential normal forms.
section FastMeta
open Lean Meta Elab Tactic
private def applyPriv (nm : String) : TacticM Unit := do
  let env ← getEnv; let full := (← getCurrNamespace) ++ Name.mkSimple nm
  replaceMainGoal (← withReducible <| (← getMainGoal).applyConst (if env.contains full then full else mkPrivateName env full))
private def mapGoals (t : TacticM Unit) : TacticM Unit := do
  let gs ← getGoals; let mut rem := []
  for sub in gs do setGoals [sub]; t; rem := rem ++ (← getGoals)
  setGoals rem
private def tryDsimp : TacticM Unit := try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
private partial def runFastFun : TacticM Unit := do
  let g ← getMainGoal; let ty ← instantiateMVars (← g.getType)
  if !ty.getAppFn.constName?.any (·.getString! == "S1Fun") then g.assign (← synthInstance ty); replaceMainGoal []; return
  let body := match ty.appArg! with | Expr.lam _ _ b _ => b | f => f
  if !body.hasLooseBVar 0 then applyPriv "sf_const"; return
  if body.isApp && body.appFn!.isBVar then applyPriv "sf_proj"; return
  let tryArity (nm : String) : TacticM Bool := do
    let s ← saveState
    try
      applyPriv nm; let gs ← getGoals; let mut fgs := []
      for sub in gs do
        let sty ← sub.withContext do instantiateMVars (← sub.getType)
        if sty.getAppFn.constName?.any (·.getString! == "S1Fun") then fgs := fgs ++ [sub]
        else sub.withContext do sub.assign (← synthInstance sty)
      setGoals fgs; mapGoals runFastFun; return true
    catch _ => restoreState s; return false
  let args := body.getAppArgs
  let minA : Nat := match args.findIdx? (·.hasLooseBVar 0) with | some i => args.size - i | none => 1
  let allNms : Array (Nat × String) := #[(1, "sf_f1"), (2, "sf_f2"), (3, "sf_f3"), (4, "sf_f4")]
  for (ar, nm) in allNms do if ar >= minA then if ← tryArity nm then return
  for (ar, nm) in allNms do if ar < minA then if ← tryArity nm then return
  throwError "fast_hp fun unhandled: {body}"
private partial def runFastPred : TacticM Unit := do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let body := match ty.appArg! with | Expr.lam _ _ b _ => b | f => f
  if !body.hasLooseBVar 0 then applyPriv "hp_const"; return
  match body with
  | Expr.forallE _ _ b _ =>
    if !b.hasLooseBVar 0 then
      applyPriv "hp_imp"; mapGoals (do (try evalTactic (← `(tactic| dsimp only [SigmaPiDelta.alt])) catch _ => pure ()); runFastPred)
    else
      let isBall := match b with
        | Expr.forallE _ c b2 _ => !b2.hasLooseBVar 0 && c.isAppOfArity ``LT.lt 4 && c.appFn!.appArg! == Expr.bvar 0 && !c.appArg!.hasLooseBVar 0
        | _ => false
      if isBall then
        applyPriv "hp_ball_lt"
        let [gb, gp] ← getGoals | throwError "hp_ball_lt"
        setGoals [gb]; runFastFun; let r1 ← getGoals
        setGoals [gp]; tryDsimp; runFastPred; setGoals (r1 ++ (← getGoals))
      else applyPriv "hp_all"; tryDsimp; runFastPred
  | _ =>
    if let some c := body.getAppFn.constName? then
      let s := c.getString!
      if s == "Exists" then applyPriv "hp_exs"; tryDsimp; runFastPred; return
      if s == "And" || s == "Or" || s == "Not" || s == "Iff" then
        applyPriv (if s == "And" then "hp_and" else if s == "Or" then "hp_or" else if s == "Not" then "hp_not" else "hp_iff")
        mapGoals (do (if s == "Not" then try evalTactic (← `(tactic| dsimp only [SigmaPiDelta.alt])) catch _ => pure () else pure ()); runFastPred); return
      applyPriv (match s with | "Eq" => "hp_eq" | "lt" => "hp_lt" | "le" => "hp_le" | "Ne" => "hp_ne" | "mem" => "hp_mem" | _ => "hp_p1")
      mapGoals runFastFun; return
    throwError "fast_hp unhandled: {body.getAppFn}"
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

local elab "fast_hp" : tactic => do applyPriv "toHPred"; tryDsimp; runFastPred
local macro "pi1_ind" x:ident : tactic => `(tactic| (induction $x:ident using ISigma1.pi1_succ_induction; · fast_hp))
local macro "pi1_intro" x:ident : tactic => `(tactic| (intro $x:ident; pi1_ind $x:ident))
local macro "sig1_ind" x:ident : tactic => `(tactic| (induction $x:ident using ISigma1.sigma1_succ_induction; · fast_hp))
local elab "unfold_ex_fwd" : tactic => unfoldEx false
local elab "unfold_ex_bwd" : tactic => unfoldEx true
local elab "intro_ex_eqs" : tactic => introExEqs

-- Private arithmetic, branching, and definability combinators shared across sections.
section CoreHelpers
set_option linter.unusedSectionVars false
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
private abbrev cp := @coefficient_pack
private theorem cpk {a b c : V} : coefficient (pack a b c) = b := coefficient_pack a b c
private abbrev t2 : (0 : V) < 2 := Arithmetic.two_pos
private abbrev z0 (x : V) : 0 ≤ x := Arithmetic.zero_le x
private theorem zne1 {x : V} {P : Prop} (h : 0 = x + 1) : P := (zero_ne_add_one x h).elim
private theorem not_lt0 {x : V} {P : Prop} (h : x < 0) : P := (not_lt_of_ge (z0 x) h).elim
private theorem lt_sc {i k : V} (h : i < k + 1) : i < k ∨ i = k := le_iff_lt_or_eq.mp (lt_succ_iff_le.mp h)
private theorem succ_ne0 {x : V} (h : x ≠ 0) : ∃ y, x = y + 1 := (zero_or_succ x).resolve_left h
private theorem parseStep_some {f : V → V} {st r : V}
    (h : (if st ≠ 0 ∧ f (π₂ (st - 1)) ≠ 0 then ⟪π₁ (st - 1) ⁀' π₁ (f (π₂ (st - 1)) - 1), π₂ (f (π₂ (st - 1)) - 1)⟫ + 1 else 0) = r + 1) :
    ∃ r0 u0, st = r0 + 1 ∧ f (π₂ r0) = u0 + 1 ∧ r = ⟪π₁ r0 ⁀' π₁ u0, π₂ u0⟫ := by
  split_ifs at h with hc
  · obtain ⟨r0, hr0⟩ := succ_ne0 hc.1; obtain ⟨u0, hu0⟩ := succ_ne0 hc.2
    rw [hr0, add_sub_self] at hu0 h; rw [hu0, add_sub_self] at h
    exact ⟨r0, u0, hr0, hu0, (add_right_cancel h).symm⟩
  · exact zne1 h
private theorem le_add2 {a b c : V} : a ≤ a + b + c := le_trans le_self_add le_self_add
private theorem lt_s {a b : V} (h : a + 1 ≤ b) : a < b := lt_of_lt_of_le (lt_add_one a) h
private theorem sub_s1 {a b : V} (h : b < a) : a - (b + 1) + 1 = a - b := by simpa using sub_succ_add_succ h 0
private theorem op_num_val (n : Nat) : (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![] = (n : V) := by simp [numeral_eq_natCast]
private theorem op_add_val (a b : V) : (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val (M := V) ![a, b] = a + b := by simp
private theorem op_mul_val (a b : V) : (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val (M := V) ![a, b] = a * b := by simp
private theorem op_zero_val : (Semiterm.Operator.Zero.zero (L := ℒₒᵣ)).val (M := V) ![] = 0 := by simp
private theorem op_one_val : (Semiterm.Operator.One.one (L := ℒₒᵣ)).val (M := V) ![] = 1 := by simp
private theorem op_eq_val (a b : V) : (Semiformula.Operator.Eq.eq (L := ℒₒᵣ)).val (M := V) ![a, b] ↔ a = b := by simp
private theorem op_lt_val (a b : V) : (Semiformula.Operator.LT.lt (L := ℒₒᵣ)).val (M := V) ![a, b] ↔ a < b := by simp
private theorem def1 {f : V → V} {φ : 𝚺ᴬ₁.Semisentence 2} (h : ∀ r a, φ.val.Evalb ![r, a] ↔ r = f a) : 𝚺ᴬ₁-Function₁[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact h _ _
private theorem def2 {f : V → V → V} {φ : 𝚺ᴬ₁.Semisentence 3} (h : ∀ r a b, φ.val.Evalb ![r, a, b] ↔ r = f a b) : 𝚺ᴬ₁-Function₂[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact h _ _ _
private theorem def3 {f : V → V → V → V} {φ : 𝚺ᴬ₁.Semisentence 4} (h : ∀ r a b c, φ.val.Evalb ![r, a, b, c] ↔ r = f a b c) : 𝚺ᴬ₁-Function₃[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact h _ _ _ _
private theorem def1_0 {f : V → V} {φ : 𝚺ᴬ₀.Semisentence 2} (h : ∀ r a, φ.val.Evalb ![r, a] ↔ r = f a) : 𝚺ᴬ₀-Function₁[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact h _ _
private theorem def2_0 {f : V → V → V} {φ : 𝚺ᴬ₀.Semisentence 3} (h : ∀ r a b, φ.val.Evalb ![r, a, b] ↔ r = f a b) : 𝚺ᴬ₀-Function₂[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact h _ _ _
private theorem defP1_0 {P : V → Prop} {φ : 𝚺ᴬ₀.Semisentence 1} (h : ∀ a, φ.val.Evalb ![a] ↔ P a) : 𝚺ᴬ₀-Predicate[V] P via φ := .mk fun v => by rw [Matrix.fun_eq_vec_one v]; exact h _
private theorem comp5 {α β : Type*} (f : α → β) (a b c d e : α) : f ∘ ![a, b, c, d, e] = ![f a, f b, f c, f d, f e] := by
  funext ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega
private theorem pair_eq {a b c d : V} (h : ⟪a, b⟫ + 1 = ⟪c, d⟫ + 1) : a = c ∧ b = d := by simpa using add_right_cancel h
section IteH
variable {α : Type*} {r a b c d : α} {P Q p0 p1 p2 p3 p4 p5 p6 : Prop}
private theorem ite_iff [Decidable P] : ((P ∧ r = a) ∨ (¬P ∧ r = b)) ↔ r = if P then a else b := by by_cases hp : P <;> simp [hp]
private theorem ite2_iff [Decidable (p1 ∧ p2)] : ((p1 ∧ p2 ∧ r = a) ∨ (¬(p1 ∧ p2) ∧ r = b)) ↔ r = if p1 ∧ p2 then a else b := by simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2)
private theorem ite6_iff [Decidable (p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6)] :
    ((p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ r = a) ∨ (¬(p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6) ∧ r = b)) ↔ r = if p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 then a else b := by
  simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6)
private theorem ite7_iff {p7 : Prop} [Decidable (p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7)] :
    ((p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ r = a) ∨ (¬(p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7) ∧ r = b)) ↔ r = if p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 then a else b := by
  simpa only [and_assoc] using ite_iff (r := r) (a := a) (b := b) (P := p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7)
private theorem ite_b01 [Decidable P] : (if (if P then (1 : V) else 0) = 1 then (1 : V) else 0) = if P then 1 else 0 := by by_cases h : P <;> simp [h]
private theorem ite10_iff [Decidable P] : (if P then (1 : V) else 0) = 1 ↔ P := by by_cases h : P <;> simp [h]
private theorem ex1_iff {f : α → α} : (∃ x, x = a ∧ r = f x) ↔ r = f a := ⟨fun ⟨_, h, hr⟩ => h ▸ hr, fun hr => ⟨a, rfl, hr⟩⟩
private theorem ex2_iff {f g : α → α} : (∃ x y, x = a ∧ y = f x ∧ r = g y) ↔ r = g (f a) := ⟨fun ⟨_, _, h1, h2, hr⟩ => h1 ▸ h2 ▸ hr, fun hr => ⟨a, f a, rfl, rfl, hr⟩⟩
private theorem ex2_ite2_and {P Q : α → Prop} [Decidable (P a ∧ Q b)] :
    (∃ x y, x = a ∧ y = b ∧ ((P x ∧ Q y ∧ r = c) ∨ (¬(P x ∧ Q y) ∧ r = d))) ↔ r = if P a ∧ Q b then c else d :=
  ⟨fun ⟨_, _, h1, h2, h⟩ => by subst h1; subst h2; exact ite2_iff.mp h, fun h => ⟨a, b, rfl, rfl, ite2_iff.mpr h⟩⟩
private theorem ex2_ite_chain {f : α → α} {P : α → Prop} [Decidable (P (f a))] :
    (∃ x y, x = a ∧ y = f x ∧ ((P y ∧ r = c) ∨ (¬P y ∧ r = d))) ↔ r = if P (f a) then c else d :=
  ⟨fun ⟨_, _, h1, h2, h⟩ => by subst h1; subst h2; exact ite_iff.mp h, fun h => ⟨a, f a, rfl, rfl, ite_iff.mpr h⟩⟩
private theorem ex1_ite_b01 {r a : V} {P : V → Prop} [Decidable (P a)] :
    (∃ x, x = a ∧ ((P x ∧ r = 1) ∨ (¬P x ∧ r = 0))) ↔ r = if (if P a then (1 : V) else 0) = 1 then 1 else 0 := by
  rw [ite_b01]; exact ⟨fun ⟨_, h, hr⟩ => by subst h; exact ite_iff.mp hr, fun hr => ⟨a, rfl, ite_iff.mpr hr⟩⟩
private theorem ite_ne0_ex2 [Zero α] {u : α} {f g : α → α} [Decidable (u ≠ 0)] :
    ((u ≠ 0 ∧ ∃ x y, x = a ∧ y = f x ∧ r = g y) ∨ (u = 0 ∧ r = b)) ↔ r = if u ≠ 0 then g (f a) else b := by by_cases h : u = 0 <;> simp [h]
private theorem ite2_ex5 {f1 f2 f3 : α → α} {f4 : α → α → α} {f5 : α → α} [Decidable (p1 ∧ p2)] :
    ((p1 ∧ p2 ∧ ∃ x1 x2 x3 x4 x5, x1 = a ∧ x2 = f1 x1 ∧ x3 = f2 x1 ∧ x4 = f3 x2 ∧ x5 = f4 x4 x3 ∧ r = f5 x5) ∨
     (¬(p1 ∧ p2) ∧ r = b)) ↔ r = if p1 ∧ p2 then f5 (f4 (f3 (f1 a)) (f2 a)) else b := by
  by_cases h : p1 ∧ p2
  · simp only [h, true_and, not_true_eq_false, false_and, or_false, ↓reduceIte]
    exact ⟨fun h0 => h0.elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 => by
        rw [h0.2.2.2.2.2, h0.2.2.2.2.1, h0.2.2.2.1, h0.2.2.1, h0.2.1, h0.1],
      fun hr => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hr⟩⟩
  · simp only [h, not_false_eq_true, true_and, ↓reduceIte]
    exact ⟨fun h0 => h0.elim (fun h1 => (h ⟨h1.1, h1.2.1⟩).elim) id, Or.inr⟩
private theorem ite7_branch [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6]
    {a1 a2 a3 a4 a5 a6 a7 : α} {B1 B2 B3 B4 B5 B6 : Prop}
    (h1 : B1 ↔ r = a1) (h2 : B2 ↔ r = a2) (h3 : B3 ↔ r = a3) (h4 : B4 ↔ r = a4) (h5 : B5 ↔ r = a5) (h6 : B6 ↔ r = a6) :
    ((p1 ∧ B1) ∨ (¬p1 ∧ p2 ∧ B2) ∨ (¬p1 ∧ ¬p2 ∧ p3 ∧ B3) ∨ (¬p1 ∧ ¬p2 ∧ ¬p3 ∧ p4 ∧ B4) ∨
     (¬p1 ∧ ¬p2 ∧ ¬p3 ∧ ¬p4 ∧ p5 ∧ B5) ∨ (¬p1 ∧ ¬p2 ∧ ¬p3 ∧ ¬p4 ∧ ¬p5 ∧ p6 ∧ B6) ∨ (¬p1 ∧ ¬p2 ∧ ¬p3 ∧ ¬p4 ∧ ¬p5 ∧ ¬p6 ∧ r = a7)) ↔
    r = (if p1 then a1 else if p2 then a2 else if p3 then a3 else if p4 then a4 else if p5 then a5 else if p6 then a6 else a7) := by
  by_cases c1 : p1; · simp [c1, h1]
  by_cases c2 : p2; · simp [c1, c2, h2]
  by_cases c3 : p3; · simp [c1, c2, c3, h3]
  by_cases c4 : p4; · simp [c1, c2, c3, c4, h4]
  by_cases c5 : p5; · simp [c1, c2, c3, c4, c5, h5]
  by_cases c6 : p6 <;> simp [c1, c2, c3, c4, c5, c6, h6]
private theorem ite6_branch [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4]
    {a0 a1 a2 a3 a4 a5 : α} {B3 B4 B5 : Prop} (h3 : B3 ↔ r = a3) (h4 : B4 ↔ r = a4) (h5 : B5 ↔ r = a5) :
    ((p0 ∧ r = a0) ∨ (¬p0 ∧ p1 ∧ r = a1) ∨ (¬p0 ∧ ¬p1 ∧ p2 ∧ r = a2) ∨ (¬p0 ∧ ¬p1 ∧ ¬p2 ∧ p3 ∧ B3) ∨
     (¬p0 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 ∧ p4 ∧ B4) ∨ (¬p0 ∧ ¬p1 ∧ ¬p2 ∧ ¬p3 ∧ ¬p4 ∧ B5)) ↔
    r = (if p0 then a0 else if p1 then a1 else if p2 then a2 else if p3 then a3 else if p4 then a4 else a5) := by
  by_cases c0 : p0; · simp [c0]
  by_cases c1 : p1; · simp [c0, c1]
  by_cases c2 : p2; · simp [c0, c1, c2]
  by_cases c3 : p3; · simp [c0, c1, c2, c3, h3]
  by_cases c4 : p4 <;> simp [c0, c1, c2, c3, c4, h4, h5]
private theorem ite4_branch [Decidable p1] [Decidable p2] [Decidable p3] {a1 a2 a3 a4 : α} :
    ((p1 ∧ r = a1) ∨ (¬p1 ∧ p2 ∧ r = a2) ∨ (¬p1 ∧ ¬p2 ∧ p3 ∧ r = a3) ∨ (¬p1 ∧ ¬p2 ∧ ¬p3 ∧ r = a4)) ↔
    r = (if p1 then a1 else if p2 then a2 else if p3 then a3 else a4) := by
  by_cases c1 : p1; · simp [c1]
  by_cases c2 : p2; · simp [c1, c2]
  by_cases c3 : p3 <;> simp [c1, c2, c3]
end IteH
private def HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) : Prop := (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private def S1Fun {k : Nat} (f : (Fin k → V) → V) : Prop := 𝚺ᴬ₁.DefinableFunction f
section FastH
open Bounding.HierarchySymbol
variable {Γ : SigmaPiDelta} {k : Nat} {a b c d : (Fin k → V) → V} {R S : (Fin k → V) → Prop}
private theorem toHPred {P : (Fin k → V) → Prop} (h : HPred Γ P) : (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P := h
private theorem sf_proj (i : Fin k) : S1Fun (fun w : Fin k → V => w i) := DefinableFunction.var i
private theorem sf_const (c : V) : S1Fun (fun _ : Fin k → V => c) := DefinableFunction.const c
private theorem sf_f1 {f : V → V} [𝚺ᴬ₁-Function₁[V] f] : S1Fun a → S1Fun (fun v => f (a v)) := DefinableFunction₁.comp
private theorem sf_f2 {f : V → V → V} [𝚺ᴬ₁-Function₂[V] f] : S1Fun a → S1Fun b → S1Fun (fun v => f (a v) (b v)) := DefinableFunction₂.comp
private theorem sf_f3 {f : V → V → V → V} [𝚺ᴬ₁-Function₃[V] f] : S1Fun a → S1Fun b → S1Fun c → S1Fun (fun v => f (a v) (b v) (c v)) := DefinableFunction₃.comp
private theorem sf_f4 {f : V → V → V → V → V} [𝚺ᴬ₁-Function₄[V] f] : S1Fun a → S1Fun b → S1Fun c → S1Fun d → S1Fun (fun v => f (a v) (b v) (c v) (d v)) := DefinableFunction₄.comp
private theorem hp_and : HPred Γ R → HPred Γ S → HPred Γ (fun v => R v ∧ S v) := Definable.and
private theorem hp_or : HPred Γ R → HPred Γ S → HPred Γ (fun v => R v ∨ S v) := Definable.or
private theorem hp_imp : HPred Γ.alt R → HPred Γ S → HPred Γ (fun v => R v → S v) := Definable.imp
private theorem hp_not : HPred Γ.alt R → HPred Γ (fun v => ¬R v) := Definable.not
private theorem hp_iff (h1 : HPred Γ (fun v => R v → S v)) (h2 : HPred Γ (fun v => S v → R v)) : HPred Γ (fun v => R v ↔ S v) :=
  (show (fun v => (R v → S v) ∧ (S v → R v)) = (fun v => R v ↔ S v) from funext fun _ => propext iff_iff_implies_and_implies.symm) ▸ Definable.and h1 h2
private theorem hp_all {P : (Fin k → V) → V → Prop} : HPred 𝚷 (fun w => P (w ·.succ) (w 0)) → HPred 𝚷 (fun v => ∀ x, P v x) := Definable.all
private theorem hp_ball_lt {P : (Fin k → V) → V → Prop} (hb : S1Fun b) (hP : HPred Γ fun w => P (w ·.succ) (w 0)) : HPred Γ (fun v => ∀ x < b v, P v x) := by dsimp [HPred, S1Fun] at hb hP ⊢; cases Γ <;> definability
private theorem hp_exs {P : (Fin k → V) → V → Prop} : HPred 𝚺 (fun w => P (w ·.succ) (w 0)) → HPred 𝚺 (fun v => ∃ x, P v x) := Definable.exs
private theorem hp_const (p : Prop) : HPred Γ (fun _ : Fin k → V => p) := Definable.const
private theorem hp_eq : S1Fun a → S1Fun b → HPred Γ (fun v => a v = b v) := DefinableRel.comp (by definability)
private theorem hp_lt : S1Fun a → S1Fun b → HPred Γ (fun v => a v < b v) := DefinableRel.comp (by definability)
private theorem hp_le : S1Fun a → S1Fun b → HPred Γ (fun v => a v ≤ b v) := DefinableRel.comp (by definability)
private theorem hp_ne (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v ≠ b v) := hp_not (hp_eq ha hb)
private theorem hp_mem (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v ∈ b v) := by dsimp [HPred, S1Fun] at ha hb ⊢; cases Γ <;> definability
private theorem hp_p1 {P : V → Prop} [𝚺ᴬ₀-Predicate[V] P] (ha : S1Fun a) : HPred Γ (fun v => P (a v)) := by dsimp [HPred, S1Fun] at ha ⊢; cases Γ <;> definability
end FastH
end CoreHelpers

local macro "eval_sigma" : tactic =>
  `(tactic| simp only [Semiformula.Evalb, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
    Semiformula.eval_substs, Semiformula.eval_operator, Semiterm.val_bvar, Semiterm.val_operator,
    Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄, comp5,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_succ, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succ_two_eq_three, Matrix.cons_app_two, Matrix.cons_app_three, Matrix.cons_app_four,
    Matrix.cons_app_five, Matrix.cons_app_six, Matrix.cons_app_seven, Matrix.cons_app_eight,
    Language.TermRec.Construction.cons_app_9, Language.TermRec.Construction.cons_app_10,
    Language.TermRec.Construction.cons_app_11,
    op_num_val, op_add_val, op_mul_val, op_zero_val, op_one_val, op_eq_val, op_lt_val,
    numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq, LogicalConnective.Prop.neg_eq,
    Bounding.HierarchySymbol.Defined.iff])

/-! ## Binary Word, Unary, Packet, and Dyadic Bitset Codecs in `𝗜𝚺₁` -/

section WordAndPacketCodec
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Primitive-recursion blueprint that appends the first `k` entries of sequence `v` onto `u`. -/
def concatSeqBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z u v. z = u”
  succ := .mkSigma “w z i u v. ∃ a, !znthDef a v i ∧ !seqConsDef w z a”

/-- Model-level `PR.Construction` realizing `concatSeqBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def concatSeqConstruction : PR.Construction V concatSeqBlueprint where
  zero := fun p => p 0
  succ := fun p i z => z ⁀' znth (p 1) i
  zero_defined := .mk fun _ => by simp [concatSeqBlueprint]
  succ_defined := .mk fun _ => by simp [concatSeqBlueprint]

/-- Appends the first `k` entries of HFS sequence `v` to HFS sequence `u`. -/
noncomputable def concatSeqIter (u v k : V) : V := concatSeqConstruction.result ![u, v] k
/-- `𝚺ᴬ₁` graph formula defining `(k, u, v) ↦ concatSeqIter u v k`. -/
def concatSeqIterDef : 𝚺ᴬ₁.Semisentence 4 := concatSeqBlueprint.resultDef
instance concatSeqIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k u v => concatSeqIter u v k) via concatSeqIterDef :=
  .mk fun _ => by simp [concatSeqIterDef, concatSeqConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `concatSeqIter` in argument order `(u, v, k)`. -/
def concatSeqIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := concatSeqIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance concatSeqIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] concatSeqIter via concatSeqIterOrderedDef :=
  .mk fun _ => by simp [concatSeqIterOrderedDef]
instance concatSeqIter_definable : 𝚺ᴬ₁-Function₃[V] concatSeqIter := concatSeqIter_ordered_defined.to_definable

/-- Appending zero entries leaves `u` unchanged. -/
@[simp] theorem concatSeqIter_zero (u v : V) : concatSeqIter u v 0 = u := by simp [concatSeqIter, concatSeqConstruction]
/-- Recursive step of `concatSeqIter`: appends entry `k` of `v` onto the `(k)`-step prefix. -/
@[simp] theorem concatSeqIter_succ (u v k : V) :
    concatSeqIter u v (k + 1) = concatSeqIter u v k ⁀' znth v k := by simp [concatSeqIter, concatSeqConstruction]

/-- Concatenates the normalized binary words `norm u` and `norm v` in `𝗜𝚺₁`. -/
noncomputable def concatWord (u v : V) : V :=
  concatSeqIter (norm u) (norm v) (wlen v)

/-- `𝚺ᴬ₁` graph formula defining `concatWord`. -/
def concatWordDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w u v. ∃ nu nv lv, !normDef nu u ∧ !normDef nv v ∧ !WordNormalization.lengthDef lv v ∧ !concatSeqIterDef w lv nu nv”
/-- Evaluation correctness of `concatWordDef`. -/
@[simp] theorem concatWordDef_eval (w u v : V) :
    concatWordDef.val.Evalb ![w, u, v] ↔ w = concatWord u v := by simp [concatWordDef, concatWord]
instance concatWord_defined : 𝚺ᴬ₁-Function₂[V] concatWord via concatWordDef := def2 concatWordDef_eval
instance concatWord_definable : 𝚺ᴬ₁-Function₂[V] concatWord := concatWord_defined.to_definable

/-- Iterated sequence concatenation preserves the `Seq` invariant. -/
theorem concatSeqIter_seq {u : V} (hu : Seq u) (v k : V) : Seq (concatSeqIter u v k) := by
  sig1_ind k
  case zero => simpa using hu
  case succ k ih => simpa using ih.seqCons _

/-- Appending `k` entries to a sequence `u` yields length `lh u + k`. -/
theorem concatSeqIter_lh {u : V} (hu : Seq u) (v k : V) : lh (concatSeqIter u v k) = lh u + k := by
  sig1_ind k
  case zero => simp
  case succ k ih => simp [concatSeqIter_seq hu v k, ih, add_assoc]

/-- Appending the first `k ≤ lh v` entries of a binary word `v` onto a word `u` produces a word. -/
theorem concatSeqIter_word {u v : V} (hu : Word u) (hv : Word v) :
    ∀ k, k ≤ lh v → Word (concatSeqIter u v k) := by
  pi1_intro k
  case zero => intro _; simpa using hu
  case succ k ih =>
    intro hk; have hlt := lt_s hk
    simpa using (ih (le_of_lt hlt)).append (hv.2 k hlt)

/-- Entries at indices `i < lh u` in `concatSeqIter u v k` agree with `u`. -/
theorem concatSeqIter_znth_left {u : V} (hu : Seq u) (v : V) :
    ∀ k i, i < lh u → znth (concatSeqIter u v k) i = znth u i := by
  pi1_intro k
  case zero => intro _ _; simp
  case succ k ih =>
    intro i hi
    have hs := concatSeqIter_seq hu v k
    rw [concatSeqIter_succ, znth_append_old hs (by rw [concatSeqIter_lh hu]; exact lt_of_lt_of_le hi le_self_add)]
    exact ih i hi

/-- Entries at indices `lh u + j` (`j < k`) in `concatSeqIter u v k` agree with `znth v j`. -/
theorem concatSeqIter_znth_right {u : V} (hu : Seq u) (v : V) :
    ∀ k j, j < k → znth (concatSeqIter u v k) (lh u + j) = znth v j := by
  pi1_intro k
  case zero => intro j hj; exact not_lt0 hj
  case succ k ih =>
    intro j hj
    have hs := concatSeqIter_seq hu v k
    have hlh := concatSeqIter_lh hu v k
    rcases lt_sc hj with hlt | rfl
    · rw [concatSeqIter_succ, znth_append_old hs (by rw [hlh]; exact add_lt_add_right hlt (lh u))]
      exact ih j hlt
    · rw [concatSeqIter_succ, ← hlh, znth_append_last hs]

/-- `concatWord u v` is always a valid binary word. -/
theorem concatWord_word (u v : V) : Word (concatWord u v) :=
  concatSeqIter_word (word_norm u) (word_norm v) _ (le_refl _)

/-- The length of `concatWord u v` equals `wlen u + wlen v`. -/
@[simp] theorem concatWord_lh (u v : V) :
    lh (concatWord u v) = wlen u + wlen v :=
  concatSeqIter_lh (word_norm u).1 _ _

/-- Left-half indexing of `concatWord u v` for `i < wlen u`. -/
theorem concatWord_znth_left (u v : V) {i : V} (hi : i < wlen u) :
    znth (concatWord u v) i = znth (norm u) i :=
  concatSeqIter_znth_left (word_norm u).1 (norm v) _ i hi

/-- Right-half indexing of `concatWord u v` at offset `wlen u + j` for `j < wlen v`. -/
theorem concatWord_znth_right (u v : V) {j : V} (hj : j < wlen v) :
    znth (concatWord u v) (wlen u + j) = znth (norm v) j :=
  concatSeqIter_znth_right (word_norm u).1 (norm v) _ j hj

/-- Prepends a single bit `b` to the normalized binary word `z`. -/
noncomputable def prependBit (b z : V) : V := concatWord ((0 : V) ⁀' b) z
/-- `𝚺ᴬ₁` graph formula defining `prependBit`. -/
def prependBitDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w b z. ∃ s, !seqConsDef s 0 b ∧ !concatWordDef w s z”
/-- Evaluation correctness of `prependBitDef`. -/
@[simp] theorem prependBitDef_eval (w b z : V) :
    prependBitDef.val.Evalb ![w, b, z] ↔ w = prependBit b z := by simp [prependBitDef, prependBit]
instance prependBit_defined : 𝚺ᴬ₁-Function₂[V] prependBit via prependBitDef := def2 prependBitDef_eval
instance prependBit_definable : 𝚺ᴬ₁-Function₂[V] prependBit := prependBit_defined.to_definable

/-- `prependBit b z` is always a valid binary word. -/
theorem prependBit_word (b z : V) : Word (prependBit b z) := concatWord_word _ _

/-- Prepending a bit `b < 2` increases the word length by `1`. -/
theorem prependBit_lh {b : V} (hb : b < 2) (z : V) :
    lh (prependBit b z) = 1 + wlen z := by
  have hw : Word ((0 : V) ⁀' b) := word_zero.append hb
  simp [prependBit, length_of_word hw, sequence_zero.lh_seqCons]

/-- Index `0` of `prependBit b z` holds the prepended bit `b` (for `b < 2`). -/
theorem prependBit_znth_zero {b : V} (hb : b < 2) (z : V) : znth (prependBit b z) 0 = b := by
  have hw : Word ((0 : V) ⁀' b) := word_zero.append hb
  have hl1 : wlen ((0 : V) ⁀' b) = 1 := by
    simp [length_of_word hw, sequence_zero.lh_seqCons]
  rw [prependBit, concatWord_znth_left _ _ (by rw [hl1]; exact Arithmetic.zero_lt_one), norm_of_word hw]
  simpa using znth_append_last (V := V) sequence_zero b

/-- Index `1 + i` of `prependBit b z` holds entry `i` of `norm z` (for `b < 2` and `i < wlen z`). -/
theorem prependBit_znth_succ {b : V} (hb : b < 2) (z : V) {i : V} (hi : i < wlen z) :
    znth (prependBit b z) (1 + i) = znth (norm z) i := by
  have hw : Word ((0 : V) ⁀' b) := word_zero.append hb
  have hl1 : wlen ((0 : V) ⁀' b) = 1 := by
    simp [length_of_word hw, sequence_zero.lh_seqCons]
  simpa [prependBit, hl1] using concatWord_znth_right ((0 : V) ⁀' b) z hi

/-- Primitive-recursion blueprint extracting a contiguous slice of length `n` from sequence `y` starting at `pos`. -/
def sliceWordBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z y pos. z = 0”
  succ := .mkSigma “w z i y pos. ∃ b, !znthDef b y (pos + i) ∧ !seqConsDef w z b”

/-- Model-level `PR.Construction` realizing `sliceWordBlueprint` in `V`. -/
noncomputable def sliceWordConstruction : PR.Construction V sliceWordBlueprint where
  zero := fun _ => 0
  succ := fun p i z => z ⁀' znth (p 0) (p 1 + i)
  zero_defined := .mk fun _ => by simp [sliceWordBlueprint]
  succ_defined := .mk fun _ => by simp [sliceWordBlueprint]

/-- Extracts the length-`n` contiguous sub-sequence of `y` starting at index `pos`. -/
noncomputable def sliceWord (y pos n : V) : V := sliceWordConstruction.result ![y, pos] n
/-- `𝚺ᴬ₁` graph formula defining `(n, y, pos) ↦ sliceWord y pos n`. -/
def sliceWordIterDef : 𝚺ᴬ₁.Semisentence 4 := sliceWordBlueprint.resultDef
instance sliceWordIter_defined : 𝚺ᴬ₁-Function₃[V] (fun n y pos => sliceWord y pos n) via sliceWordIterDef :=
  .mk fun _ => by simp [sliceWordIterDef, sliceWordConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `sliceWord` in argument order `(y, pos, n)`. -/
def sliceWordDef : 𝚺ᴬ₁.Semisentence 4 := sliceWordIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance sliceWord_defined : 𝚺ᴬ₁-Function₃[V] sliceWord via sliceWordDef :=
  .mk fun _ => by simp [sliceWordDef]
instance sliceWord_definable : 𝚺ᴬ₁-Function₃[V] sliceWord := sliceWord_defined.to_definable

/-- A zero-length slice is the empty HFS sequence `0`. -/
@[simp] theorem sliceWord_zero (y pos : V) : sliceWord y pos 0 = 0 := by simp [sliceWord, sliceWordConstruction]
/-- Recursive step of `sliceWord`: appends `znth y (pos + n)` to the length-`n` slice. -/
@[simp] theorem sliceWord_succ (y pos n : V) :
    sliceWord y pos (n + 1) = sliceWord y pos n ⁀' znth y (pos + n) := by simp [sliceWord, sliceWordConstruction]

/-- `sliceWord y pos n` is always a valid HFS sequence. -/
theorem sliceWord_seq (y pos n : V) : Seq (sliceWord y pos n) := by
  sig1_ind n
  case zero => simp [sequence_zero]
  case succ n ih => simpa using ih.seqCons _

/-- The length of `sliceWord y pos n` is `n`. -/
@[simp] theorem sliceWord_lh (y pos n : V) : lh (sliceWord y pos n) = n := by
  sig1_ind n
  case zero => simp
  case succ n ih => simp [sliceWord_seq y pos n, ih]

/-- For `i < n`, entry `i` of `sliceWord y pos n` is `znth y (pos + i)`. -/
theorem sliceWord_znth (y pos : V) : ∀ n i, i < n → znth (sliceWord y pos n) i = znth y (pos + i) := by
  pi1_intro n
  case zero => intro i hi; exact not_lt0 hi
  case succ n ih =>
    intro i hi
    have hs := sliceWord_seq y pos n
    have hl := sliceWord_lh y pos n
    rcases lt_sc hi with hlt | rfl
    · rw [sliceWord_succ, znth_append_old hs (hl.symm ▸ hlt)]; exact ih i hlt
    · rw [sliceWord_succ]; simpa [hl] using znth_append_last hs (znth y (pos + i))

/-- Slicing within bounds (`pos + n ≤ lh y`) of a binary word yields a binary word. -/
theorem sliceWord_word {y : V} (hy : Word y) {pos n : V} (h : pos + n ≤ lh y) : Word (sliceWord y pos n) := by
  refine ⟨sliceWord_seq y pos n, fun i hi => ?_⟩
  rw [sliceWord_lh] at hi
  rw [sliceWord_znth y pos n i hi]
  exact hy.2 (pos + i) (lt_of_lt_of_le (add_lt_add_right hi pos) h)

/-- Appends the unary code `1^n 0` onto HFS sequence `s`. -/
noncomputable def appendUnary (s n : V) : V := repeatAppend 1 s n ⁀' 0
/-- `𝚺ᴬ₁` graph formula defining `appendUnary`. -/
def appendUnaryDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w s n. ∃ r, !repeatDef r n 1 s ∧ !seqConsDef w r 0”
/-- Evaluation correctness of `appendUnaryDef`. -/
@[simp] theorem appendUnaryDef_eval (w s n : V) :
    appendUnaryDef.val.Evalb ![w, s, n] ↔ w = appendUnary s n := by simp [appendUnaryDef, appendUnary]
instance appendUnary_defined : 𝚺ᴬ₁-Function₂[V] appendUnary via appendUnaryDef := def2 appendUnaryDef_eval
instance appendUnary_definable : 𝚺ᴬ₁-Function₂[V] appendUnary := appendUnary_defined.to_definable

/-- Appending a unary code preserves `Seq`. -/
theorem appendUnary_seq {s : V} (hs : Seq s) (n : V) : Seq (appendUnary s n) :=
  (repeat_sequence 1 s n hs).seqCons 0

/-- Appending a unary code to a binary word produces a binary word. -/
theorem appendUnary_word {s : V} (hs : Word s) (n : V) : Word (appendUnary s n) :=
  (repeat_word 1 s n hs one_lt_two).append t2

/-- Appending `1^n 0` to a sequence `s` yields length `lh s + n + 1`. -/
@[simp] theorem appendUnary_lh {s : V} (hs : Seq s) (n : V) : lh (appendUnary s n) = lh s + n + 1 := by
  simp [appendUnary, repeat_sequence 1 s n hs, repeat_length 1 s n hs, add_assoc]

/-- Indices `i < lh s` are unchanged by `appendUnary s n`. -/
theorem appendUnary_znth_old {s : V} (hs : Seq s) (n : V) {i : V} (hi : i < lh s) :
    znth (appendUnary s n) i = znth s i := by
  have hr := repeat_sequence 1 s n hs
  have hrl := repeat_length 1 s n hs
  rw [appendUnary, znth_append_old hr (by rw [hrl]; exact lt_of_lt_of_le hi le_self_add),
    PNP.ArithmeticTapeWords.repeatAppend_nth_old 1 s n hs i hi]

/-- Indices `lh s + k` (`k < n`) of `appendUnary s n` are all `1`. -/
theorem appendUnary_znth_ones {s : V} (hs : Seq s) (n : V) {k : V} (hk : k < n) :
    znth (appendUnary s n) (lh s + k) = 1 := by
  have hr := repeat_sequence 1 s n hs
  have hrl := repeat_length 1 s n hs
  rw [appendUnary, znth_append_old hr (by rw [hrl]; exact add_lt_add_right hk (lh s))]
  exact PNP.ArithmeticTapeWords.repeatAppend_nth_new 1 s n hs (lh s + k) le_self_add (add_lt_add_right hk (lh s))

/-- Index `lh s + n` of `appendUnary s n` is the terminating `0`. -/
theorem appendUnary_znth_zero {s : V} (hs : Seq s) (n : V) :
    znth (appendUnary s n) (lh s + n) = 0 := by
  have hr := repeat_sequence 1 s n hs
  have hrl := repeat_length 1 s n hs
  rw [appendUnary, ← hrl, znth_append_last hr]

/-- Encodes a bounded-acceptance packet `(e, x, s)` as the self-delimiting binary word `0 · 1^e 0 · 1^{|x|} 0 · x · 1^s 0`. -/
noncomputable def encodePacketHFS (e x s : V) : V :=
  let p0 := (0 : V) ⁀' 0
  let p1 := appendUnary p0 e
  let p2 := appendUnary p1 (wlen x)
  let p3 := concatWord p2 x
  appendUnary p3 s

/-- `𝚺ᴬ₁` graph formula defining `encodePacketHFS`. -/
def encodePacketHFSDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “w e x s. ∃ p0 l p1 p2 p3, !seqConsDef p0 0 0 ∧ !WordNormalization.lengthDef l x ∧
    !appendUnaryDef p1 p0 e ∧ !appendUnaryDef p2 p1 l ∧ !concatWordDef p3 p2 x ∧ !appendUnaryDef w p3 s”
/-- Evaluation correctness of `encodePacketHFSDef`. -/
@[simp] theorem encodePacketHFSDef_eval (w e x s : V) :
    encodePacketHFSDef.val.Evalb ![w, e, x, s] ↔ w = encodePacketHFS e x s := by simp [encodePacketHFSDef, encodePacketHFS]
instance encodePacketHFS_defined : 𝚺ᴬ₁-Function₃[V] encodePacketHFS via encodePacketHFSDef := def3 encodePacketHFSDef_eval
instance encodePacketHFS_definable : 𝚺ᴬ₁-Function₃[V] encodePacketHFS := encodePacketHFS_defined.to_definable

/-- `encodePacketHFS` depends on `x` only through its normalization `norm x`. -/
@[simp] theorem encodePacketHFS_norm (e x s : V) :
    encodePacketHFS e (norm x) s = encodePacketHFS e x s := by simp [encodePacketHFS, WordNormalization.length, concatWord]

/-- `encodePacketHFS e x s` is always a valid binary word. -/
theorem encodePacketHFS_word (e x s : V) : Word (encodePacketHFS e x s) := by
  dsimp only [encodePacketHFS]
  exact appendUnary_word (concatWord_word _ _) s

/-- Exact bit length of `encodePacketHFS e x s`: `e + 2 * wlen x + s + 4`. -/
@[simp] theorem encodePacketHFS_lh (e x s : V) :
    lh (encodePacketHFS e x s) = e + 2 * wlen x + s + 4 := by
  have hw0 : Word ((0 : V) ⁀' 0) := word_zero.append t2
  have hw1 : Word (appendUnary ((0 : V) ⁀' 0) e) := appendUnary_word hw0 e
  have hw2 : Word (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) :=
    appendUnary_word hw1 (wlen x)
  have hw3 : Word (concatWord (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) x) :=
    concatWord_word _ _
  dsimp only [encodePacketHFS]
  rw [appendUnary_lh hw3.1, concatWord_lh, length_of_word hw2, appendUnary_lh hw1.1,
    appendUnary_lh hw0.1, sequence_zero.lh_seqCons, PNP.ArithmeticTapeWords.hfs_length_zero]
  have htwo : 2 * wlen x = wlen x + wlen x := two_mul _
  have hfour : (4 : V) = 1 + 1 + 1 + 1 := by
    rw [show (4 : V) = 3 + 1 by norm_num, ← two_add_one_eq_three, ← one_add_one_eq_two]
  rw [htwo, hfour]; ac_rfl

/-- Every encoded packet starts with tag bit `0` (distinguishing packets from `1`-prefixed non-packet inputs). -/
theorem encodePacketHFS_znth_zero (e x s : V) : znth (encodePacketHFS e x s) 0 = 0 := by
  have hw0 : Word ((0 : V) ⁀' 0) := word_zero.append t2
  have hw1 : Word (appendUnary ((0 : V) ⁀' 0) e) := appendUnary_word hw0 e
  have hw2 : Word (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) :=
    appendUnary_word hw1 (wlen x)
  have hw3 : Word (concatWord (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) x) :=
    concatWord_word _ _
  have hpos0 : (0 : V) < lh ((0 : V) ⁀' 0) := by simp [sequence_zero.lh_seqCons]
  have hpos1 : (0 : V) < lh (appendUnary ((0 : V) ⁀' 0) e) := by
    rw [appendUnary_lh hw0.1]; exact lt_of_lt_of_le hpos0 (le_add2)
  have hpos2 : (0 : V) < lh (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) := by
    rw [appendUnary_lh hw1.1]; exact lt_of_lt_of_le hpos1 (le_add2)
  have hpos3 : (0 : V) < lh (concatWord (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) x) := by
    rw [concatWord_lh, length_of_word hw2]; exact lt_of_lt_of_le hpos2 le_self_add
  dsimp only [encodePacketHFS]
  rw [appendUnary_znth_old hw3.1 s hpos3, concatWord_znth_left _ _ (by rwa [length_of_word hw2]),
    norm_of_word hw2, appendUnary_znth_old hw1.1 _ hpos1, appendUnary_znth_old hw0.1 _ hpos0]
  simpa using znth_append_last (V := V) sequence_zero 0

/-- An encoded packet is strictly longer than its payload word `x`. -/
theorem length_lt_encodePacketHFS (e x s : V) :
    wlen x < wlen (encodePacketHFS e x s) := by
  rw [length_of_word (encodePacketHFS_word e x s), encodePacketHFS_lh, two_mul]
  calc wlen x
      < wlen x + 4 := lt_add_of_pos_right _ (by norm_num)
    _ ≤ e + (wlen x + wlen x) + s + 4 := by
        have h1 : wlen x ≤ e + (wlen x + wlen x) + s :=
          le_trans (le_trans le_self_add le_add_self) le_self_add
        exact add_le_add_left h1 4

/-- Relational specification for parsing a unary code `1^v 0` inside `y` starting at `pos` and ending at `nextPos = pos + v + 1`. -/
def parseUnaryRel (y pos v nextPos : V) : Prop :=
  pos + v < lh y ∧ znth y (pos + v) = 0 ∧ (∀ k < v, znth y (pos + k) = 1) ∧ nextPos = pos + v + 1

/-- Uniqueness of the unary value `v` and end position `nextPos` parsed at `(y, pos)`. -/
theorem parseUnaryRel_unique {y pos v₁ n₁ v₂ n₂ : V}
    (h₁ : parseUnaryRel y pos v₁ n₁) (h₂ : parseUnaryRel y pos v₂ n₂) : v₁ = v₂ ∧ n₁ = n₂ := by
  have hv : v₁ = v₂ := by
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · exact False.elim (zero_ne_one (h₁.2.1.symm.trans (h₂.2.2.1 v₁ hlt)))
    · exact heq
    · exact False.elim (zero_ne_one (h₂.2.1.symm.trans (h₁.2.2.1 v₂ hgt)))
  exact ⟨hv, h₁.2.2.2.trans (hv ▸ h₂.2.2.2.symm)⟩

open scoped Classical in
/-- Parses a unary code `1^v 0` at `(y, pos)`, returning `⟪v, nextPos⟫ + 1` on success and `0` on failure. -/
noncomputable def parseUnaryAt (y pos : V) : V :=
  if h : ∃ v < lh y, parseUnaryRel y pos v (pos + v + 1) then
    ⟪Classical.choose h, pos + Classical.choose h + 1⟫ + 1
  else 0

private theorem lt_of_add_lt_add_left' {c a b : V} (h : c + a < c + b) : a < b := by
  by_contra hge
  exact not_lt_of_ge (add_le_add_right (not_lt.mp hge) c) h

/-- `parseUnaryAt y pos = ⟪v, nextPos⟫ + 1` holds iff `parseUnaryRel y pos v nextPos`. -/
theorem parseUnaryAt_eq_some_iff (y pos v nextPos : V) :
    parseUnaryAt y pos = ⟪v, nextPos⟫ + 1 ↔ parseUnaryRel y pos v nextPos := by
  classical
  constructor
  · intro hr
    by_cases hex : ∃ u < lh y, parseUnaryRel y pos u (pos + u + 1)
    · simp only [parseUnaryAt, hex, ↓reduceDIte] at hr
      obtain ⟨_, hrel⟩ := Classical.choose_spec hex
      obtain ⟨rfl, rfl⟩ : Classical.choose hex = v ∧ pos + Classical.choose hex + 1 = nextPos := by
        simpa using add_right_cancel hr
      exact hrel
    · simp only [parseUnaryAt, hex, ↓reduceDIte] at hr
      exact (zero_ne_add_one _ hr).elim
  · intro hrel
    have hex : ∃ u < lh y, parseUnaryRel y pos u (pos + u + 1) :=
      ⟨v, lt_of_le_of_lt le_add_self hrel.1, hrel.1, hrel.2.1, hrel.2.2.1, rfl⟩
    simp only [parseUnaryAt, hex, ↓reduceDIte]
    obtain ⟨_, hch⟩ := Classical.choose_spec hex
    obtain ⟨rfl, hn⟩ := parseUnaryRel_unique hch hrel
    rw [hn]

/-- `parseUnaryAt y pos = 0` holds iff no `v < lh y` satisfies `parseUnaryRel y pos v (pos + v + 1)`. -/
theorem parseUnaryAt_eq_zero_iff (y pos : V) :
    parseUnaryAt y pos = 0 ↔ ∀ v < lh y, ¬ parseUnaryRel y pos v (pos + v + 1) := by
  classical
  by_cases hex : ∃ v < lh y, parseUnaryRel y pos v (pos + v + 1)
  · simp only [parseUnaryAt, hex, ↓reduceDIte]
    exact ⟨fun h => False.elim (zero_ne_add_one _ h.symm),
      fun hall => False.elim (let ⟨hv, hr⟩ := Classical.choose_spec hex; hall _ hv hr)⟩
  · simp only [parseUnaryAt, hex, ↓reduceDIte]
    exact ⟨fun _ v hv hr => hex ⟨v, hv, hr⟩, fun _ => trivial⟩

/-- `𝚺ᴬ₀` (bounded-quantifier) graph formula defining `parseUnaryAt`. -/
def parseUnaryAtDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “r y pos. ∃ ly <⁺ 2 * y, !lhDef ly y ∧
    ((∃ v < ly, pos + v < ly ∧ !znthDef 0 y (pos + v) ∧ (∀ k < v, !znthDef 1 y (pos + k)) ∧
        ∃ p <⁺ r, !pairDef p v (pos + v + 1) ∧ r = p + 1) ∨
     ((∀ v < ly, ¬(pos + v < ly ∧ !znthDef 0 y (pos + v) ∧ ∀ k < v, !znthDef 1 y (pos + k))) ∧ r = 0))”

/-- Evaluation correctness of `parseUnaryAtDef`. -/
@[simp] theorem parseUnaryAtDef_eval (r y pos : V) :
    parseUnaryAtDef.val.Evalb ![r, y, pos] ↔ r = parseUnaryAt y pos := by
  suffices ((∃ v < lh y, pos + v < lh y ∧ 0 = znth y (pos + v) ∧ (∀ k < v, 1 = znth y (pos + k)) ∧
        ⟪v, pos + v + 1⟫ ≤ r ∧ r = ⟪v, pos + v + 1⟫ + 1) ∨
      ((∀ v < lh y, ¬(pos + v < lh y) ∨ ¬(0 = znth y (pos + v)) ∨ ∃ k < v, ¬(1 = znth y (pos + k))) ∧ r = 0)) ↔
      r = parseUnaryAt y pos by
    simpa [parseUnaryAtDef, lh_bound, -not_lt] using this
  constructor
  · rintro (⟨v, _, hlt, hz0, hones, _, rfl⟩ | ⟨hall, rfl⟩)
    · exact ((parseUnaryAt_eq_some_iff y pos v (pos + v + 1)).mpr
        ⟨hlt, hz0.symm, fun k hk => (hones k hk).symm, rfl⟩).symm
    · refine ((parseUnaryAt_eq_zero_iff y pos).mpr fun v hv hr => ?_).symm
      rcases hall v hv with hle | hnz | ⟨k, hk, hnk⟩
      · exact hle hr.1
      · exact hnz hr.2.1.symm
      · exact hnk (hr.2.2.1 k hk).symm
  · intro heq; subst heq
    rcases zero_or_succ (parseUnaryAt y pos) with h0 | ⟨p, hp⟩
    · refine Or.inr ⟨fun v hv => ?_, h0⟩
      by_contra hneg
      have h1 : pos + v < lh y := by tauto
      have h2 : 0 = znth y (pos + v) := by tauto
      have h3 : ∀ k < v, 1 = znth y (pos + k) := fun k hk => by
        by_contra hnk; exact hneg (Or.inr (Or.inr ⟨k, hk, hnk⟩))
      exact (parseUnaryAt_eq_zero_iff y pos).mp h0 v hv
        ⟨h1, h2.symm, fun k hk => (h3 k hk).symm, rfl⟩
    · have hp' : parseUnaryAt y pos = ⟪π₁ p, π₂ p⟫ + 1 := by simpa using hp
      have hr := (parseUnaryAt_eq_some_iff y pos (π₁ p) (π₂ p)).mp hp'
      exact Or.inl ⟨π₁ p, lt_of_le_of_lt le_add_self hr.1,
        hr.1, hr.2.1.symm, fun k hk => (hr.2.2.1 k hk).symm,
        hp' ▸ hr.2.2.2 ▸ le_self_add, hp'.trans (by rw [hr.2.2.2])⟩

instance parseUnaryAt_defined : 𝚺ᴬ₀-Function₂[V] parseUnaryAt via parseUnaryAtDef := def2_0 parseUnaryAtDef_eval
instance parseUnaryAt_definable : 𝚺ᴬ₀-Function₂[V] parseUnaryAt := parseUnaryAt_defined.to_definable

/-- Prefix stability of `parseUnaryAt`: any sequence `w` agreeing with `appendUnary s n` on its prefix parses `n` at offset `lh s`. -/
theorem parseUnaryAt_prefix {s : V} (hs : Seq s) (n : V) {w : V}
    (hlen : lh (appendUnary s n) ≤ lh w)
    (hpre : ∀ i < lh (appendUnary s n), znth w i = znth (appendUnary s n) i) :
    parseUnaryAt w (lh s) = ⟪n, lh s + n + 1⟫ + 1 := by
  rw [parseUnaryAt_eq_some_iff]
  have hl := appendUnary_lh hs n
  refine ⟨lt_of_lt_of_le (by rw [hl]; exact lt_add_one _) hlen, ?_, ?_, rfl⟩
  · rw [hpre (lh s + n) (by rw [hl]; exact lt_add_one _), appendUnary_znth_zero hs n]
  · intro k hk
    rw [hpre (lh s + k) (by rw [hl]; exact lt_trans (add_lt_add_right hk (lh s)) (lt_add_one _)),
      appendUnary_znth_ones hs n hk]

/-- Parses a normalized binary word `y` as a bounded-acceptance packet `(e, x, s)`, returning `⟪e, ⟪x, s⟫⟫ + 1` on exact match and `0` otherwise. -/
noncomputable def parsePacketHFS (y : V) : V :=
  let ny := norm y
  let u1 := parseUnaryAt ny 1; let e := π₁ (u1 - 1); let p1 := π₂ (u1 - 1)
  let u2 := parseUnaryAt ny p1; let n := π₁ (u2 - 1); let p2 := π₂ (u2 - 1)
  let u3 := parseUnaryAt ny (p2 + n); let s := π₁ (u3 - 1); let p3 := π₂ (u3 - 1)
  if 0 < lh ny ∧ znth ny 0 = 0 ∧ u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ p2 + n < lh ny + 1 ∧ p3 = lh ny then
    ⟪e, ⟪sliceWord ny p2 n, s⟫⟫ + 1
  else 0

/-- `𝚺ᴬ₁` graph formula defining `parsePacketHFS`. -/
def parsePacketHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r y. ∃ ny ly b0 u1 u1m e p1 u2 u2m n p2 u3 u3m s p3 x xs p,
    !normDef ny y ∧ !lhDef ly ny ∧ !znthDef b0 ny 0 ∧ !parseUnaryAtDef u1 ny 1 ∧ !subDef u1m u1 1 ∧
    !pi₁Def e u1m ∧ !pi₂Def p1 u1m ∧ !parseUnaryAtDef u2 ny p1 ∧ !subDef u2m u2 1 ∧
    !pi₁Def n u2m ∧ !pi₂Def p2 u2m ∧ !parseUnaryAtDef u3 ny (p2 + n) ∧ !subDef u3m u3 1 ∧
    !pi₁Def s u3m ∧ !pi₂Def p3 u3m ∧ !sliceWordDef x ny p2 n ∧ !pairDef xs x s ∧ !pairDef p e xs ∧
    ((0 < ly ∧ b0 = 0 ∧ u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ p2 + n < ly + 1 ∧ p3 = ly ∧ r = p + 1) ∨
     (¬(0 < ly ∧ b0 = 0 ∧ u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ p2 + n < ly + 1 ∧ p3 = ly) ∧ r = 0))”

/-- Evaluation correctness of `parsePacketHFSDef`. -/
@[simp] theorem parsePacketHFSDef_eval (r y : V) :
    parsePacketHFSDef.val.Evalb ![r, y] ↔ r = parsePacketHFS y := by
  rw [parsePacketHFSDef]; eval_sigma; unfold parsePacketHFS; dsimp only; simp only [ne_eq]
  exact ⟨by unfold_ex_bwd; exact ite7_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite7_iff.mpr hr⟩

instance parsePacketHFS_defined : 𝚺ᴬ₁-Function₁[V] parsePacketHFS via parsePacketHFSDef := def1 parsePacketHFSDef_eval
instance parsePacketHFS_definable : 𝚺ᴬ₁-Function₁[V] parsePacketHFS := parsePacketHFS_defined.to_definable

/-- `parsePacketHFS` is invariant under word normalization. -/
@[simp] theorem parsePacketHFS_norm (y : V) : parsePacketHFS (norm y) = parsePacketHFS y := by simp [parsePacketHFS]

/-- Round-trip correctness: `parsePacketHFS` recovers `(e, norm x, s)` from `encodePacketHFS e x s`. -/
theorem parsePacketHFS_encode (e x s : V) :
    parsePacketHFS (encodePacketHFS e x s) = ⟪e, ⟪norm x, s⟫⟫ + 1 := by
  set w := encodePacketHFS e x s
  have hw : Word w := encodePacketHFS_word e x s
  set p0 := (0 : V) ⁀' 0
  set p1 := appendUnary p0 e
  set p2 := appendUnary p1 (wlen x)
  set p3 := concatWord p2 x
  have hw0 : Word p0 := word_zero.append t2
  have hw1 : Word p1 := appendUnary_word hw0 e
  have hw2 : Word p2 := appendUnary_word hw1 (wlen x)
  have hw3 : Word p3 := concatWord_word p2 x
  have hl0 : lh p0 = 1 := by simp [p0, sequence_zero.lh_seqCons]
  have hl1 : lh p1 = 1 + e + 1 := by simp [p1, appendUnary_lh hw0.1, hl0]
  have hl2 : lh p2 = lh p1 + wlen x + 1 := appendUnary_lh hw1.1 _
  have hl3 : lh p3 = lh p2 + wlen x := by simp [p3, concatWord_lh, length_of_word hw2]
  have hlw : lh w = lh p3 + s + 1 := appendUnary_lh hw3.1 s
  have hle3w : lh p3 ≤ lh w := by rw [hlw]; exact le_add2
  have hle23 : lh p2 ≤ lh p3 := by rw [hl3]; exact le_self_add
  have hle12 : lh p1 ≤ lh p2 := by rw [hl2]; exact le_add2
  have hpre3 : ∀ i < lh p3, znth w i = znth p3 i := fun i hi => appendUnary_znth_old hw3.1 s hi
  have hpre2 : ∀ i < lh p2, znth w i = znth p2 i := fun i hi => by
    rw [hpre3 i (lt_of_lt_of_le hi hle23),
      concatWord_znth_left p2 x (by rwa [length_of_word hw2]), norm_of_word hw2]
  have hpre1 : ∀ i < lh p1, znth w i = znth p1 i := fun i hi => by
    rw [hpre2 i (lt_of_lt_of_le hi hle12), appendUnary_znth_old hw1.1 _ hi]
  have hu1 : parseUnaryAt w 1 = ⟪e, lh p1⟫ + 1 := by
    simpa [hl0, hl1] using parseUnaryAt_prefix hw0.1 e
      (le_trans hle12 (le_trans hle23 hle3w)) (fun i hi => hpre1 i hi)
  have hu2 : parseUnaryAt w (lh p1) = ⟪wlen x, lh p2⟫ + 1 := by
    simpa [hl2] using parseUnaryAt_prefix hw1.1 (wlen x)
      (le_trans hle23 hle3w) (fun i hi => hpre2 i hi)
  have hu3 : parseUnaryAt w (lh p2 + wlen x) = ⟪s, lh w⟫ + 1 := by
    have h0 := parseUnaryAt_prefix (w := w) hw3.1 s (le_refl _) (fun _ _ => rfl)
    simpa [hl3, hlw] using h0
  have hsl : sliceWord w (lh p2) (wlen x) = norm x := by
    apply (sliceWord_seq w (lh p2) (wlen x)).lh_ext (word_norm x).1 (sliceWord_lh _ _ _)
    intro i a b ha hb
    have hi : i < wlen x := by
      simpa [sliceWord_lh] using (sliceWord_seq w (lh p2) (wlen x)).lt_lh_of_mem ha
    rw [← (sliceWord_seq _ _ _).znth_eq_of_mem ha, ← (word_norm x).1.znth_eq_of_mem hb,
      sliceWord_znth w (lh p2) _ i hi, hpre3 (lh p2 + i) (by rw [hl3]; exact add_lt_add_right hi (lh p2))]
    simpa [p3, length_of_word hw2] using concatWord_znth_right p2 x hi
  have hpos : 0 < lh w := by rw [hlw]; exact lt_of_le_of_lt (z0 _) (lt_add_one _)
  have hz0 : znth w 0 = 0 := encodePacketHFS_znth_zero e x s
  have hlt3 : lh p2 + wlen x < lh w + 1 := lt_succ_iff_le.mpr (hl3 ▸ hle3w)
  unfold parsePacketHFS
  simp [norm_of_word hw, hu1, hu2, hu3, hsl, hpos, hz0, hlt3]

/-- Soundness of `parsePacketHFS`: any successful parse `⟪e, ⟪x, s⟫⟫ + 1` guarantees `Word x` and `norm y = encodePacketHFS e x s`. -/
theorem parsePacketHFS_sound {y e x s : V} (h : parsePacketHFS y = ⟪e, ⟪x, s⟫⟫ + 1) :
    Word x ∧ norm y = encodePacketHFS e x s := by
  unfold parsePacketHFS at h
  set ny := norm y
  have hny : Word ny := word_norm y
  dsimp only at h
  split_ifs at h with hc
  · obtain ⟨_, hz0, hu1_ne, hu2_ne, hu3_ne, hlt3, hp3_eq⟩ := hc
    obtain ⟨p1v, hu1_eq⟩ := (zero_or_succ (parseUnaryAt ny 1)).resolve_left hu1_ne
    rw [hu1_eq, add_sub_self] at hu2_ne hu3_ne hlt3 hp3_eq h
    obtain ⟨p2v, hu2_eq⟩ := (zero_or_succ (parseUnaryAt ny (π₂ p1v))).resolve_left hu2_ne
    rw [hu2_eq, add_sub_self] at hu3_ne hlt3 hp3_eq h
    obtain ⟨p3v, hu3_eq⟩ := (zero_or_succ (parseUnaryAt ny (π₂ p2v + π₁ p2v))).resolve_left hu3_ne
    rw [hu3_eq, add_sub_self] at hp3_eq h
    have hle3 : π₂ p2v + π₁ p2v ≤ lh ny := lt_succ_iff_le.mp hlt3
    set p1 := π₂ p1v
    set n := π₁ p2v
    set p2 := π₂ p2v
    have hu1' : parseUnaryAt ny 1 = ⟪π₁ p1v, p1⟫ + 1 := by simpa [p1] using hu1_eq
    have hu2' : parseUnaryAt ny p1 = ⟪n, p2⟫ + 1 := by simpa [n, p2] using hu2_eq
    have hu3' : parseUnaryAt ny (p2 + n) = ⟪π₁ p3v, π₂ p3v⟫ + 1 := by simpa using hu3_eq
    obtain ⟨he, hxs⟩ : π₁ p1v = e ∧ ⟪sliceWord ny p2 n, π₁ p3v⟫ = ⟪x, s⟫ := by
      simpa using add_right_cancel h
    obtain ⟨hx, hs⟩ : sliceWord ny p2 n = x ∧ π₁ p3v = s := by simpa using hxs
    subst he hx hs
    have hwx : Word (sliceWord ny p2 n) := sliceWord_word hny hle3
    have hlenx : wlen (sliceWord ny p2 n) = n := by simp [length_of_word hwx]
    have r1 := (parseUnaryAt_eq_some_iff ny 1 (π₁ p1v) p1).mp hu1'
    have r2 := (parseUnaryAt_eq_some_iff ny p1 n p2).mp hu2'
    have r3 := (parseUnaryAt_eq_some_iff ny (p2 + n) (π₁ p3v) (π₂ p3v)).mp hu3'
    refine ⟨hwx, ?_⟩
    set w := encodePacketHFS (π₁ p1v) (sliceWord ny p2 n) (π₁ p3v)
    have hw : Word w := encodePacketHFS_word _ _ _
    have hlw : lh ny = lh w := by
      rw [← hp3_eq, r3.2.2.2, r2.2.2.2, r1.2.2.2, encodePacketHFS_lh, hlenx, two_mul]
      have hfour : (4 : V) = 1 + 1 + 1 + 1 := by
        rw [show (4 : V) = 3 + 1 by norm_num, ← two_add_one_eq_three, ← one_add_one_eq_two]
      rw [hfour]; ac_rfl
    apply hny.1.lh_ext hw.1 hlw; intro i a b ha hb
    rw [← hny.1.znth_eq_of_mem ha, ← hw.1.znth_eq_of_mem hb]
    have hi : i < lh ny := hny.1.lt_lh_of_mem ha
    set q0 := (0 : V) ⁀' 0
    set q1 := appendUnary q0 (π₁ p1v)
    set q2 := appendUnary q1 n
    set q3 := concatWord q2 (sliceWord ny p2 n)
    have hq0 : Word q0 := word_zero.append t2
    have hq1 : Word q1 := appendUnary_word hq0 _
    have hq2 : Word q2 := appendUnary_word hq1 _
    have hq3 : Word q3 := concatWord_word _ _
    have hlq0 : lh q0 = 1 := by simp [q0, sequence_zero.lh_seqCons]
    have hlq1 : lh q1 = p1 := by rw [appendUnary_lh hq0.1, hlq0, r1.2.2.2]
    have hlq2 : lh q2 = p2 := by rw [appendUnary_lh hq1.1, hlq1, r2.2.2.2]
    have hlq3 : lh q3 = p2 + n := by simp [q3, concatWord_lh, length_of_word hq2, hlq2, hlenx]
    have hw_eq : w = appendUnary q3 (π₁ p3v) := by simp [w, encodePacketHFS, q0, q1, q2, q3, hlenx]
    rw [hw_eq]
    rcases zero_or_succ i with rfl | ⟨i', rfl⟩
    · rw [← hw_eq, encodePacketHFS_znth_zero, hz0]
    · by_cases hi1 : i' + 1 < p1
      · have h12 : p1 ≤ p2 := by rw [r2.2.2.2]; exact le_add2
        have h23 : p2 ≤ lh q3 := by rw [hlq3]; exact le_self_add
        rw [appendUnary_znth_old hq3.1 _ (lt_of_lt_of_le hi1 (le_trans h12 h23)),
          concatWord_znth_left _ _ (by rw [length_of_word hq2, hlq2]; exact lt_of_lt_of_le hi1 h12),
          norm_of_word hq2, appendUnary_znth_old hq1.1 _ (hlq1 ▸ hi1)]
        have hi'_lt : 1 + i' < 1 + (π₁ p1v + 1) := by
          rw [add_comm i' 1, r1.2.2.2, add_assoc] at hi1; exact hi1
        have hi'_le : i' ≤ π₁ p1v := lt_succ_iff_le.mp (lt_of_add_lt_add_left' hi'_lt)
        rcases lt_or_eq_of_le hi'_le with hlt | rfl
        · rw [show i' + 1 = lh q0 + i' by rw [hlq0, add_comm], appendUnary_znth_ones hq0.1 _ hlt, hlq0, r1.2.2.1 i' hlt]
        · rw [show π₁ p1v + 1 = lh q0 + π₁ p1v by rw [hlq0, add_comm], appendUnary_znth_zero hq0.1, hlq0, r1.2.1]
      · obtain ⟨k1, hk1⟩ := le_iff_exists_add.mp (not_lt.mp hi1)
        by_cases hi2 : i' + 1 < p2
        · rw [appendUnary_znth_old hq3.1 _ (by rw [hlq3]; exact lt_of_lt_of_le hi2 le_self_add),
            concatWord_znth_left _ _ (by rw [length_of_word hq2, hlq2]; exact hi2),
            norm_of_word hq2, hk1]
          have hk1_le : k1 ≤ n := lt_succ_iff_le.mp
            (lt_of_add_lt_add_left' (by rw [hk1, r2.2.2.2, add_assoc] at hi2; exact hi2))
          rcases lt_or_eq_of_le hk1_le with hlt | rfl
          · rw [← hlq1, appendUnary_znth_ones hq1.1 _ hlt, hlq1, r2.2.2.1 k1 hlt]
          · rw [← hlq1, appendUnary_znth_zero hq1.1, hlq1, r2.2.1]
        · obtain ⟨k2, hk2⟩ := le_iff_exists_add.mp (not_lt.mp hi2)
          by_cases hi3 : i' + 1 < p2 + n
          · have hk2_lt : k2 < n := lt_of_add_lt_add_left' (hk2 ▸ hi3)
            rw [appendUnary_znth_old hq3.1 _ (hlq3 ▸ hi3), hk2,
              show p2 + k2 = wlen q2 + k2 by rw [length_of_word hq2, hlq2],
              concatWord_znth_right q2 _ (hlenx.symm ▸ hk2_lt), norm_of_word hwx,
              sliceWord_znth ny p2 n k2 hk2_lt, length_of_word hq2, hlq2]
          · obtain ⟨k3, hk3⟩ := le_iff_exists_add.mp (not_lt.mp hi3)
            have hk3_lt : (p2 + n) + k3 < (p2 + n) + (π₁ p3v + 1) := by
              rw [← hp3_eq, r3.2.2.2, hk3] at hi; rwa [← add_assoc]
            have hk3_le : k3 ≤ π₁ p3v := lt_succ_iff_le.mp (lt_of_add_lt_add_left' hk3_lt)
            rw [hk3, ← hlq3]
            rcases lt_or_eq_of_le hk3_le with hlt | rfl
            · rw [appendUnary_znth_ones hq3.1 _ hlt, hlq3, r3.2.2.1 k3 hlt]
            · rw [appendUnary_znth_zero hq3.1, hlq3, r3.2.1]
  · exact zne1 h

/-- Exact characterization of `parsePacketHFS y = ⟪e, ⟪x, s⟫⟫ + 1` in terms of `Word x` and `encodePacketHFS`. -/
theorem parsePacketHFS_eq_some_iff (y e x s : V) :
    parsePacketHFS y = ⟪e, ⟪x, s⟫⟫ + 1 ↔ Word x ∧ norm y = encodePacketHFS e x s :=
  ⟨parsePacketHFS_sound, fun ⟨hx, hy⟩ => by
    rw [← parsePacketHFS_norm, hy, parsePacketHFS_encode, norm_of_word hx]⟩

/-- Any word whose normalized leading bit is `1` fails packet parsing (`parsePacketHFS y = 0`). -/
theorem parsePacketHFS_prefix_one {y : V} (_hpos : 0 < lh (norm y)) (h1 : znth (norm y) 0 = 1) :
    parsePacketHFS y = 0 := by
  dsimp only [parsePacketHFS]
  split_ifs with hc
  · exact False.elim (zero_ne_one (hc.2.1.symm.trans h1))
  · rfl

/-- Primitive-recursion blueprint expanding the low `n` bits of dyadic bitset `j` into an HFS binary word. -/
def bitsHFSBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z j. z = 0”
  succ := .mkSigma “w z i j. ∃ b, ((i ∈ j ∧ b = 1) ∨ (i ∉ j ∧ b = 0)) ∧ !seqConsDef w z b”

open scoped Classical in
/-- Model-level `PR.Construction` realizing `bitsHFSBlueprint` in `V`. -/
noncomputable def bitsHFSConstruction : PR.Construction V bitsHFSBlueprint where
  zero := fun _ => 0
  succ := fun p i z => z ⁀' (if i ∈ p 0 then 1 else 0)
  zero_defined := .mk fun _ => by simp [bitsHFSBlueprint]
  succ_defined := .mk fun v => by by_cases hi : v 2 ∈ v 3 <;> simp [bitsHFSBlueprint, hi]

/-- Converts the low `n` bits of HFS bitset `j` (`i ∈ j`) into a length-`n` HFS binary word. -/
noncomputable def bitsHFS (n j : V) : V := bitsHFSConstruction.result ![j] n
/-- `𝚺ᴬ₁` graph formula defining `bitsHFS`. -/
def bitsHFSDef : 𝚺ᴬ₁.Semisentence 3 := bitsHFSBlueprint.resultDef
instance bitsHFS_defined : 𝚺ᴬ₁-Function₂[V] bitsHFS via bitsHFSDef :=
  .mk fun _ => by simp [bitsHFSDef, bitsHFSConstruction.result_defined_iff]; rfl
instance bitsHFS_definable : 𝚺ᴬ₁-Function₂[V] bitsHFS := bitsHFS_defined.to_definable

/-- Zero-length bit expansion is the empty sequence `0`. -/
@[simp] theorem bitsHFS_zero (j : V) : bitsHFS 0 j = 0 := by simp [bitsHFS, bitsHFSConstruction]
open scoped Classical in
/-- Recursive step of `bitsHFS`: appends `1` if `n ∈ j`, else `0`. -/
@[simp] theorem bitsHFS_succ (n j : V) :
    bitsHFS (n + 1) j = bitsHFS n j ⁀' (if n ∈ j then 1 else 0) := by simp [bitsHFS, bitsHFSConstruction]

/-- `bitsHFS n j` is always a valid binary word. -/
theorem bitsHFS_word (n j : V) : Word (bitsHFS n j) := by
  classical
  sig1_ind n
  case zero => simp [word_zero]
  case succ n ih =>
    rw [bitsHFS_succ]; split_ifs <;> [exact ih.append one_lt_two; exact ih.append t2]

/-- The length of `bitsHFS n j` is `n`. -/
@[simp] theorem bitsHFS_lh (n j : V) : lh (bitsHFS n j) = n := by
  classical
  sig1_ind n
  case zero => simp
  case succ n ih => simp [(bitsHFS_word n j).1, ih]

private theorem bitsHFS_znth_spec (j : V) :
    ∀ n i, i < n → (i ∈ j → znth (bitsHFS n j) i = 1) ∧ (i ∉ j → znth (bitsHFS n j) i = 0) := by
  pi1_intro n
  case zero => intro i hi; exact not_lt0 hi
  case succ n ih =>
    intro i hi
    classical
    have hs := (bitsHFS_word n j).1
    have hl := bitsHFS_lh n j
    rcases lt_sc hi with hlt | rfl
    · rw [bitsHFS_succ, znth_append_old hs (hl.symm ▸ hlt)]; exact ih i hlt
    · rw [bitsHFS_succ]
      have hz : znth (bitsHFS i j ⁀' if i ∈ j then 1 else 0) i = if i ∈ j then 1 else 0 := by
        simpa [hl] using znth_append_last hs (if i ∈ j then (1 : V) else 0)
      rw [hz]; exact ⟨fun hm => by simp [hm], fun hnm => by simp [hnm]⟩

open scoped Classical in
/-- For `i < n`, bit `i` of `bitsHFS n j` is `1` if `i ∈ j` and `0` otherwise. -/
theorem bitsHFS_znth (j n i : V) (hi : i < n) : znth (bitsHFS n j) i = if i ∈ j then 1 else 0 := by
  by_cases hm : i ∈ j
  · simp [hm, (bitsHFS_znth_spec j n i hi).1 hm]
  · simp [hm, (bitsHFS_znth_spec j n i hi).2 hm]

/-- Primitive-recursion blueprint packing the first `k` bits of HFS word `z` into a dyadic bitset. -/
def ofBitsBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “acc z. acc = 0”
  succ := .mkSigma “u acc i z. ∃ b ins, !znthDef b z i ∧ !insertDef ins i acc ∧
    ((b = 1 ∧ u = ins) ∨ (b ≠ 1 ∧ u = acc))”

/-- Model-level `PR.Construction` realizing `ofBitsBlueprint` in `V`. -/
noncomputable def ofBitsConstruction : PR.Construction V ofBitsBlueprint where
  zero := fun _ => 0
  succ := fun p i acc => if znth (p 0) i = 1 then insert i acc else acc
  zero_defined := .mk fun _ => by simp [ofBitsBlueprint]
  succ_defined := .mk fun v => by by_cases hb : znth (v 3) (v 2) = 1 <;> simp [ofBitsBlueprint, hb]

/-- Packs the first `k` bits of HFS word `z` into an HFS set of indices where `znth z i = 1`. -/
noncomputable def ofBitsIter (z k : V) : V := ofBitsConstruction.result ![z] k
/-- `𝚺ᴬ₁` graph formula defining `(k, z) ↦ ofBitsIter z k`. -/
def ofBitsIterDef : 𝚺ᴬ₁.Semisentence 3 := ofBitsBlueprint.resultDef
instance ofBitsIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k z => ofBitsIter z k) via ofBitsIterDef :=
  .mk fun _ => by simp [ofBitsIterDef, ofBitsConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `ofBitsIter` in argument order `(z, k)`. -/
def ofBitsIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := ofBitsIterDef.rew (Rew.subst ![#0, #2, #1])
instance ofBitsIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] ofBitsIter via ofBitsIterOrderedDef :=
  .mk fun _ => by simp [ofBitsIterOrderedDef]
instance ofBitsIter_definable : 𝚺ᴬ₁-Function₂[V] ofBitsIter := ofBitsIter_ordered_defined.to_definable

/-- Packs all `lh z` bits of HFS binary word `z` into a dyadic bitset `< 2^(lh z)`. -/
noncomputable def ofBitsHFS (z : V) : V := ofBitsIter z (lh z)

private theorem ofBitsIter_mem (z : V) : ∀ k i, i ∈ ofBitsIter z k ↔ i < k ∧ znth z i = 1 := by
  pi1_intro k
  case zero => intro i; simp [ofBitsIter, ofBitsConstruction]
  case succ k ih =>
    intro i
    rw [show ofBitsIter z (k + 1) = if znth z k = 1 then insert k (ofBitsIter z k) else ofBitsIter z k by
      simp [ofBitsIter, ofBitsConstruction]]
    by_cases hzk : znth z k = 1
    · simp only [hzk, ↓reduceIte, mem_bitInsert_iff, ih i, lt_succ_iff_le, le_iff_lt_or_eq]
      exact ⟨fun h => h.elim (fun h1 => ⟨Or.inr h1, h1 ▸ hzk⟩) (fun ⟨hlt, h1⟩ => ⟨Or.inl hlt, h1⟩),
        fun ⟨hle, h1⟩ => hle.elim (fun hlt => Or.inr ⟨hlt, h1⟩) Or.inl⟩
    · simp only [hzk, ↓reduceIte, ih i, lt_succ_iff_le, le_iff_lt_or_eq]
      exact ⟨fun ⟨hlt, h1⟩ => ⟨Or.inl hlt, h1⟩,
        fun ⟨hle, h1⟩ => ⟨hle.resolve_right fun hik => hzk (hik ▸ h1), h1⟩⟩

/-- Strict exponential bound `ofBitsHFS z < Exp.exp (lh z)`. -/
theorem ofBitsHFS_lt_exp (z : V) : ofBitsHFS z < Exp.exp (lh z) :=
  lt_exp_iff.mpr fun _ hi => ((ofBitsIter_mem z (lh z) _).mp hi).1

/-- Left inverse of `ofBitsHFS`: expanding `lh z` bits of `ofBitsHFS z` recovers any binary word `z`. -/
theorem bitsHFS_ofBitsHFS {z : V} (hz : Word z) : bitsHFS (lh z) (ofBitsHFS z) = z := by
  classical
  apply (bitsHFS_word (lh z) (ofBitsHFS z)).1.lh_ext hz.1 (bitsHFS_lh _ _)
  intro i a b ha hb
  have hi : i < lh z := hz.1.lt_lh_of_mem hb
  rw [← (bitsHFS_word _ _).1.znth_eq_of_mem ha, ← hz.1.znth_eq_of_mem hb, bitsHFS_znth _ _ _ hi]
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hz.2 i hi)) with h0 | h1
  · have hnm : i ∉ ofBitsHFS z := fun hm => zero_ne_one (h0.symm.trans ((ofBitsIter_mem z (lh z) i).mp hm).2)
    simp [hnm, h0]
  · have hm : i ∈ ofBitsHFS z := (ofBitsIter_mem z (lh z) i).mpr ⟨hi, h1⟩
    simp [hm, h1]

end WordAndPacketCodec

/-! ## Standard `Nat` Correspondence for Word and Packet Codecs -/

section WordAndPacketNat

/-- On `Nat`, `concatWord` agrees with list concatenation under `encodeWordNat`. -/
theorem concatWord_encodeWordNat (xs ys : List Bool) :
    concatWord (V := Nat) (encodeWordNat xs) (encodeWordNat ys) = encodeWordNat (xs ++ ys) := by
  have hx : Word (encodeWordNat xs : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word xs
  have hy : Word (encodeWordNat ys : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word ys
  have hw := concatWord_word (V := Nat) (encodeWordNat xs) (encodeWordNat ys)
  have hxy : Word (encodeWordNat (xs ++ ys) : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word _
  have hlx : wlen (encodeWordNat xs : Nat) = xs.length := by
    simp [encodeWordNat_eq]
  have hly : wlen (encodeWordNat ys : Nat) = ys.length := by
    simp [encodeWordNat_eq]
  have hlxy : (lh (encodeWordNat (xs ++ ys) : Nat) : Nat) = xs.length + ys.length := by
    simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) (xs ++ ys)
  apply hw.1.lh_ext hxy.1 (by simp [hlx, hly, hlxy])
  intro i a b ha hb
  have hi : i < xs.length + ys.length := by
    simpa [hlxy] using hxy.1.lt_lh_of_mem hb
  rw [← hw.1.znth_eq_of_mem ha, ← hxy.1.znth_eq_of_mem hb, znth_encodeWordNat (xs ++ ys) (by simpa using hi)]
  by_cases hix : i < xs.length
  · rw [concatWord_znth_left _ _ (by simpa [hlx] using hix), norm_of_word hx,
      znth_encodeWordNat xs hix, List.getElem_append_left hix]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hix)
    have hj : j < ys.length := by omega
    conv_lhs =>
      rw [show xs.length + j = wlen (encodeWordNat xs : Nat) + j by rw [hlx],
        concatWord_znth_right _ _ (by simpa [hly] using hj), norm_of_word hy,
        znth_encodeWordNat ys hj]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp

/-- On `Nat`, `prependBit` agrees with `List.cons` under `encodeWordNat`. -/
theorem prependBit_encodeWordNat (b : Bool) (xs : List Bool) :
    prependBit (V := Nat) (if b then 1 else 0) (encodeWordNat xs) = encodeWordNat (b :: xs) := by
  have hb1 : ((0 : Nat) ⁀' (if b then 1 else 0) : Nat) = encodeWordNat [b] := by
    rw [encodeWordNat_eq]; rfl
  simpa [prependBit, hb1] using concatWord_encodeWordNat [b] xs

/-- On `Nat`, `appendUnary` agrees with appending `OracleCircuit.unary n` under `encodeWordNat`. -/
theorem appendUnary_encodeWordNat (xs : List Bool) (n : Nat) :
    appendUnary (V := Nat) (encodeWordNat xs) n = encodeWordNat (xs ++ PNP.OracleCircuit.unary n) := by
  simp only [appendUnary, PNP.OracleCircuit.unary, encodeWordNat_eq, encodeWord,
    encodeFrom_append, encodeFrom_replicate, ↓reduceIte]
  simp [encodeFrom, natCast_nat]

/-- On `Nat`, `encodePacketHFS` agrees with `BoundedAcceptance.encode` under `encodeWordNat`. -/
theorem encodePacketHFS_nat (e : Nat) (x : List Bool) (s : Nat) :
    encodePacketHFS (V := Nat) e (encodeWordNat x) s =
      encodeWordNat (PNP.BoundedAcceptance.encode e x s) := by
  have hf : ((0 : Nat) ⁀' 0 : Nat) = encodeWordNat [false] := by rw [encodeWordNat_eq]; rfl
  have hlx : wlen (encodeWordNat x : Nat) = x.length := by simp [encodeWordNat_eq]
  dsimp only [encodePacketHFS]
  rw [hf, hlx, appendUnary_encodeWordNat, appendUnary_encodeWordNat,
    concatWord_encodeWordNat, appendUnary_encodeWordNat]
  simp [PNP.BoundedAcceptance.encode, List.append_assoc]

/-- On `Nat`, `parsePacketHFS` agrees with `BoundedAcceptance.parse` under `encodeWordNat`. -/
theorem parsePacketHFS_encodeWordNat (xs : List Bool) :
    parsePacketHFS (V := Nat) (encodeWordNat xs) =
      match PNP.BoundedAcceptance.parse xs with
      | none => 0
      | some (e, x, s) => ⟪e, ⟪encodeWordNat x, s⟫⟫ + 1 := by
  cases hp : PNP.BoundedAcceptance.parse xs with
  | some p =>
      rcases p with ⟨e, x, s⟩
      have heq := PNP.BoundedAcceptance.parse_sound xs e x s hp
      subst heq
      have hx : Word (encodeWordNat x : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word x
      rw [← encodePacketHFS_nat, parsePacketHFS_encode, norm_of_word hx]
  | none =>
      rcases zero_or_succ (parsePacketHFS (V := Nat) (encodeWordNat xs)) with h0 | ⟨q, hq⟩
      · exact h0
      · have hq' : parsePacketHFS (V := Nat) (encodeWordNat xs) =
            ⟪π₁ q, ⟪π₁ (π₂ q), π₂ (π₂ q)⟫⟫ + 1 := by simpa using hq
        obtain ⟨hwx, hnorm⟩ := parsePacketHFS_sound hq'
        have hxs_w : Word (encodeWordNat xs : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word xs
        let w := wordUnrank (wordRankHFS (V := Nat) (π₁ (π₂ q)))
        have hw_eq : encodeWordNat w = π₁ (π₂ q) :=
          (wordUnrankHFS_nat _).symm.trans
            ((wordUnrankHFS_wordRankHFS (V := Nat) (π₁ (π₂ q))).trans (norm_of_word hwx))
        rw [norm_of_word hxs_w, ← hw_eq, encodePacketHFS_nat] at hnorm
        have hxs := encodeWordNat_injective hnorm
        rw [hxs, PNP.BoundedAcceptance.parse_encode] at hp
        contradiction

/-- On `Nat`, `bitsHFS` agrees with `FreshBlock.bits` under `encodeWordNat`. -/
theorem bitsHFS_nat (n j : Nat) :
    bitsHFS (V := Nat) n j = encodeWordNat (PNP.FreshBlock.bits n j) := by
  have hw1 := bitsHFS_word (V := Nat) n j
  have hw2 : Word (encodeWordNat (PNP.FreshBlock.bits n j) : Nat) := by
    rw [encodeWordNat_eq]; exact encodeWord_word _
  have hl2 : (lh (encodeWordNat (PNP.FreshBlock.bits n j) : Nat) : Nat) = n := by
    simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) (PNP.FreshBlock.bits n j)
  apply hw1.1.lh_ext hw2.1 (by simp [hl2])
  intro i a b ha hb
  have hi : i < n := by simpa [hl2] using hw2.1.lt_lh_of_mem hb
  rw [← hw1.1.znth_eq_of_mem ha, ← hw2.1.znth_eq_of_mem hb, bitsHFS_znth j n i hi,
    znth_encodeWordNat (PNP.FreshBlock.bits n j) (by simpa using hi)]
  have hmem : (i : Nat) ∈ (j : Nat) ↔ j.testBit i = true := by
    rw [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  simp [PNP.FreshBlock.bits, hmem]

end WordAndPacketNat

/-! ## Internalized Oracle-Circuit Representation, Parsing, Evaluation, and Encoding in `𝗜𝚺₁` -/

section OracleCircuitInternal
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Packs an oracle-circuit gate `(tag, i, j, is)` as `pack tag i ⟪j, is⟫`, where `tag ∈ {0..5}` selects `false`, `true`, `input i`, `not i`, `and i j`, or `oracle is`. -/
noncomputable def packGate (tag i j is : V) : V := pack tag i ⟪j, is⟫
/-- Extracts the gate kind tag (`0..5`) from a packed gate. -/
noncomputable abbrev gTag (g : V) : V := program g
/-- Extracts the first wire or input index from a packed gate. -/
noncomputable abbrev gIdx1 (g : V) : V := coefficient g
/-- Extracts the second wire index (used by `and` gates) from a packed gate. -/
noncomputable def gIdx2 (g : V) : V := π₁ (exponent g)
/-- Extracts the HFS sequence of source-wire indices (used by `oracle` gates) from a packed gate. -/
noncomputable def gSources (g : V) : V := π₂ (exponent g)

/-- Projection law: `gTag (packGate t i j is) = t`. -/
@[simp] theorem gTag_packGate (t i j is : V) : gTag (packGate t i j is) = t := by simp [packGate, gTag]
/-- Projection law: `gIdx1 (packGate t i j is) = i`. -/
@[simp] theorem gIdx1_packGate (t i j is : V) : gIdx1 (packGate t i j is) = i := by simp [packGate, gIdx1]
/-- Projection law: `gIdx2 (packGate t i j is) = j`. -/
@[simp] theorem gIdx2_packGate (t i j is : V) : gIdx2 (packGate t i j is) = j := by simp [packGate, gIdx2]
/-- Projection law: `gSources (packGate t i j is) = is`. -/
@[simp] theorem gSources_packGate (t i j is : V) : gSources (packGate t i j is) = is := by simp [packGate, gSources]

/-- `𝚺ᴬ₀` graph formula defining `packGate`. -/
def packGateDef : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “g t i j is. ∃ jis <⁺ g, !pairDef jis j is ∧ !packDef g t i jis”
/-- `𝚺ᴬ₀` graph formula defining `gIdx2`. -/
def gIdx2Def : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “j g. ∃ e <⁺ g, !exponentDef e g ∧ !pi₁Def j e”
/-- `𝚺ᴬ₀` graph formula defining `gSources`. -/
def gSourcesDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “is g. ∃ e <⁺ g, !exponentDef e g ∧ !pi₂Def is e”

/-- Evaluation correctness of `packGateDef`. -/
@[simp] theorem packGateDef_eval (g t i j is : V) :
    packGateDef.val.Evalb ![g, t, i, j, is] ↔ g = packGate t i j is := by
  simp [packGateDef, packGate, pack]
  rintro rfl; exact le_trans (le_pair_right _ _) (le_pair_right _ _)

/-- Evaluation correctness of `gIdx2Def`. -/
@[simp] theorem gIdx2Def_eval (j g : V) : gIdx2Def.val.Evalb ![j, g] ↔ j = gIdx2 g := by
  simp [gIdx2Def, gIdx2, exponent]
  exact fun _ => le_trans (pi₂_le_self _) (pi₂_le_self _)

/-- Evaluation correctness of `gSourcesDef`. -/
@[simp] theorem gSourcesDef_eval (is g : V) : gSourcesDef.val.Evalb ![is, g] ↔ is = gSources g := by
  simp [gSourcesDef, gSources, exponent]
  exact fun _ => le_trans (pi₂_le_self _) (pi₂_le_self _)

instance packGate_defined :
    𝚺ᴬ₀.DefinedFunction (fun v : Fin 4 → V => packGate (v 0) (v 1) (v 2) (v 3)) packGateDef :=
  .mk fun v => by
    simp [packGateDef, packGate, pack]
    intro h; rw [h]; exact le_trans (le_pair_right _ _) (le_pair_right _ _)
instance packGate_definable :
    𝚺ᴬ₀.DefinableFunction (fun v : Fin 4 → V => packGate (v 0) (v 1) (v 2) (v 3)) :=
  packGate_defined.to_definable
instance gIdx2_defined : 𝚺ᴬ₀-Function₁[V] gIdx2 via gIdx2Def := def1_0 gIdx2Def_eval
instance gIdx2_definable : 𝚺ᴬ₀-Function₁[V] gIdx2 := gIdx2_defined.to_definable
instance gSources_defined : 𝚺ᴬ₀-Function₁[V] gSources via gSourcesDef := def1_0 gSourcesDef_eval
instance gSources_definable : 𝚺ᴬ₀-Function₁[V] gSources := gSources_defined.to_definable

/-- Primitive-recursion blueprint parsing `n` consecutive unary-encoded natural numbers starting at `(y, pos)`. -/
def parseFieldsBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z y pos. ∃ p, !pairDef p 0 pos ∧ z = p + 1”
  succ := .mkSigma “w z i y pos. ∃ zm acc cur u um v cur' acc' p,
    !subDef zm z 1 ∧ !pi₁Def acc zm ∧ !pi₂Def cur zm ∧ !parseUnaryAtDef u y cur ∧
    !subDef um u 1 ∧ !pi₁Def v um ∧ !pi₂Def cur' um ∧ !seqConsDef acc' acc v ∧ !pairDef p acc' cur' ∧
    ((z ≠ 0 ∧ u ≠ 0 ∧ w = p + 1) ∨ (¬(z ≠ 0 ∧ u ≠ 0) ∧ w = 0))”

/-- Single step of `parseFieldsAt`: given state `⟪acc, cur⟫ + 1`, parses one unary number at `cur` and appends it to `acc`, returning `0` on failure. -/
noncomputable def parseFieldsStep (y st : V) : V :=
  let u := parseUnaryAt y (π₂ (st - 1))
  if st ≠ 0 ∧ u ≠ 0 then ⟪π₁ (st - 1) ⁀' π₁ (u - 1), π₂ (u - 1)⟫ + 1 else 0

private theorem parseFields_succ_def (v : Fin 5 → V) : parseFieldsBlueprint.succ.val.Evalb v ↔ v 0 = parseFieldsStep (v 3) (v 1) := by
  rw [parseFieldsBlueprint]; eval_sigma; unfold parseFieldsStep; dsimp only; simp only [ne_eq]
  exact ⟨by unfold_ex_bwd; exact ite2_iff.mp (by assumption), by intro h; intro_ex_eqs; exact ite2_iff.mpr h⟩
/-- Model-level `PR.Construction` realizing `parseFieldsBlueprint` in `V`. -/
noncomputable def parseFieldsConstruction : PR.Construction V parseFieldsBlueprint where
  zero := fun p => ⟪0, p 1⟫ + 1
  succ := fun p _ z => parseFieldsStep (p 0) z
  zero_defined := .mk fun _ => by simp [parseFieldsBlueprint]
  succ_defined := .mk parseFields_succ_def

/-- Parses `n` consecutive unary fields in `y` from `pos`, returning `⟪seq, endPos⟫ + 1` on success and `0` on failure. -/
noncomputable def parseFieldsAt (y pos n : V) : V := parseFieldsConstruction.result ![y, pos] n
/-- `𝚺ᴬ₁` graph formula defining `(n, y, pos) ↦ parseFieldsAt y pos n`. -/
def parseFieldsIterDef : 𝚺ᴬ₁.Semisentence 4 := parseFieldsBlueprint.resultDef
instance parseFieldsIter_defined : 𝚺ᴬ₁-Function₃[V] (fun n y pos => parseFieldsAt y pos n) via parseFieldsIterDef :=
  .mk fun _ => by simp [parseFieldsIterDef, parseFieldsConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `parseFieldsAt` in argument order `(y, pos, n)`. -/
def parseFieldsAtDef : 𝚺ᴬ₁.Semisentence 4 := parseFieldsIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance parseFieldsAt_defined : 𝚺ᴬ₁-Function₃[V] parseFieldsAt via parseFieldsAtDef :=
  .mk fun _ => by simp [parseFieldsAtDef]
instance parseFieldsAt_definable : 𝚺ᴬ₁-Function₃[V] parseFieldsAt := parseFieldsAt_defined.to_definable

/-- Parsing zero unary fields succeeds immediately with the empty sequence at `pos`. -/
@[simp] theorem parseFieldsAt_zero (y pos : V) : parseFieldsAt y pos 0 = ⟪0, pos⟫ + 1 := by simp [parseFieldsAt, parseFieldsConstruction]
/-- Recursive step of `parseFieldsAt`. -/
@[simp] theorem parseFieldsAt_succ (y pos n : V) :
    parseFieldsAt y pos (n + 1) = parseFieldsStep y (parseFieldsAt y pos n) := by simp [parseFieldsAt, parseFieldsConstruction]

/-- Structural invariants of a successful `parseFieldsAt y pos n = r + 1`: `π₁ r` is a length-`n` sequence and `pos + n ≤ π₂ r ≤ lh y`. -/
theorem parseFieldsAt_spec {y pos : V} (hpos : pos ≤ lh y) :
    ∀ n r, parseFieldsAt y pos n = r + 1 →
      Seq (π₁ r) ∧ lh (π₁ r) = n ∧ pos + n ≤ π₂ r ∧ π₂ r ≤ lh y := by
  pi1_intro n
  case zero =>
    intro r hr
    rw [parseFieldsAt_zero] at hr
    have heq : ⟪0, pos⟫ = r := add_right_cancel hr
    subst heq; simp [sequence_zero, hpos]
  case succ n ih =>
    intro r hr
    obtain ⟨r0, u0, hr0, hu0, rfl⟩ := parseStep_some (f := parseUnaryAt y) (by simpa only [parseFieldsAt_succ, parseFieldsStep] using hr)
    obtain ⟨hseq, hlh, hle1, _⟩ := ih r0 hr0
    have hrel := (parseUnaryAt_eq_some_iff y (π₂ r0) (π₁ u0) (π₂ u0)).mp (by simpa using hu0)
    simp only [pi₁_pair, pi₂_pair]
    refine ⟨hseq.seqCons _, by simp [hseq, hlh], ?_, lt_succ_iff_le.mp (by rw [hrel.2.2.2]; exact add_lt_add_left hrel.1 1)⟩
    calc pos + (n + 1) = (pos + n) + 1 := by ac_rfl
      _ ≤ π₂ r0 + 1 := add_le_add_left hle1 1
      _ ≤ π₂ r0 + π₁ u0 + 1 := add_le_add_left le_self_add 1
      _ = π₂ u0 := hrel.2.2.2.symm

/-- Decodes the 3-bit gate opcode at `(y, pos)` into `1..6` (`000`→`1`, `001`→`2`, `010`→`3`, `011`→`4`, `100`→`5`, `101`→`6`), or `0` if out of bounds or invalid (`110`/`111`). -/
noncomputable def gateTagAt (y pos : V) : V :=
  let b0 := znth y pos; let b1 := znth y (pos + 1); let b2 := znth y (pos + 2)
  if pos + 3 < lh y + 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 then 1
  else if pos + 3 < lh y + 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 1 then 2
  else if pos + 3 < lh y + 1 ∧ b0 = 0 ∧ b1 = 1 ∧ b2 = 0 then 3
  else if pos + 3 < lh y + 1 ∧ b0 = 0 ∧ b1 = 1 ∧ b2 = 1 then 4
  else if pos + 3 < lh y + 1 ∧ b0 = 1 ∧ b1 = 0 ∧ b2 = 0 then 5
  else if pos + 3 < lh y + 1 ∧ b0 = 1 ∧ b1 = 0 ∧ b2 = 1 then 6
  else 0

/-- `𝚺ᴬ₀` graph formula defining `gateTagAt`. -/
def gateTagAtDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “t y pos. ∃ ly <⁺ 2 * y, !lhDef ly y ∧
    ∃ b0 <⁺ y, !znthDef b0 y pos ∧ ∃ b1 <⁺ y, !znthDef b1 y (pos + 1) ∧ ∃ b2 <⁺ y, !znthDef b2 y (pos + 2) ∧
    ((pos + 3 < ly + 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ t = 1) ∨
     (pos + 3 < ly + 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ t = 2) ∨
     (pos + 3 < ly + 1 ∧ b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ t = 3) ∨
     (pos + 3 < ly + 1 ∧ b0 = 0 ∧ b1 = 1 ∧ b2 = 1 ∧ t = 4) ∨
     (pos + 3 < ly + 1 ∧ b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ t = 5) ∨
     (pos + 3 < ly + 1 ∧ b0 = 1 ∧ b1 = 0 ∧ b2 = 1 ∧ t = 6) ∨
     ((¬(pos + 3 < ly + 1) ∨ ¬((b0 = 0 ∨ b0 = 1) ∧ (b1 = 0 ∨ b1 = 1) ∧ (b2 = 0 ∨ b2 = 1)) ∨ (b0 = 1 ∧ b1 = 1)) ∧ t = 0))”

private theorem znth_le_self (s i : V) : znth s i ≤ s := by
  by_cases h : Seq s ∧ i < lh s
  · exact le_of_lt (lt_of_mem_rng (h.1.znth h.2))
  · rw [znth_prop_not ((not_and_or.mp h).imp_right not_lt.mp)]; exact z0 s

/-- Evaluation correctness of `gateTagAtDef`. -/
@[simp] theorem gateTagAtDef_eval (t y pos : V) :
    gateTagAtDef.val.Evalb ![t, y, pos] ↔ t = gateTagAt y pos := by
  have hb0 := znth_le_self y pos
  have hb1 := znth_le_self y (pos + 1)
  have hb2 := znth_le_self y (pos + 2)
  suffices ((pos + 3 < lh y + 1 ∧ znth y pos = 0 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 0 ∧ t = 1) ∨
      (pos + 3 < lh y + 1 ∧ znth y pos = 0 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 1 ∧ t = 2) ∨
      (pos + 3 < lh y + 1 ∧ znth y pos = 0 ∧ znth y (pos + 1) = 1 ∧ znth y (pos + 2) = 0 ∧ t = 3) ∨
      (pos + 3 < lh y + 1 ∧ znth y pos = 0 ∧ znth y (pos + 1) = 1 ∧ znth y (pos + 2) = 1 ∧ t = 4) ∨
      (pos + 3 < lh y + 1 ∧ znth y pos = 1 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 0 ∧ t = 5) ∨
      (pos + 3 < lh y + 1 ∧ znth y pos = 1 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 1 ∧ t = 6) ∨
      ((¬(pos + 3 < lh y + 1) ∨
          ((¬znth y pos = 0 ∧ ¬znth y pos = 1) ∨
            (¬znth y (pos + 1) = 0 ∧ ¬znth y (pos + 1) = 1) ∨
            (¬znth y (pos + 2) = 0 ∧ ¬znth y (pos + 2) = 1)) ∨
          (znth y pos = 1 ∧ znth y (pos + 1) = 1)) ∧ t = 0)) ↔
      t = gateTagAt y pos by
    simpa [gateTagAtDef, numeral_eq_natCast, lh_bound, hb0, hb1, hb2, -not_lt, -not_and, -not_or] using this
  dsimp only [gateTagAt]
  by_cases hlt : pos + 3 < lh y + 1
  · by_cases h00 : znth y pos = 0
    · by_cases h10 : znth y (pos + 1) = 0
      · by_cases h20 : znth y (pos + 2) = 0
        · simp [hlt, h00, h10, h20]
        · by_cases h21 : znth y (pos + 2) = 1 <;> simp [hlt, h00, h10, h20, h21]
      · by_cases h11 : znth y (pos + 1) = 1
        · by_cases h20 : znth y (pos + 2) = 0
          · simp [hlt, h00, h10, h11, h20]
          · by_cases h21 : znth y (pos + 2) = 1 <;> simp [hlt, h00, h10, h11, h20, h21]
        · simp [hlt, h00, h10, h11]
    · by_cases h01 : znth y pos = 1
      · by_cases h10 : znth y (pos + 1) = 0
        · by_cases h20 : znth y (pos + 2) = 0
          · simp [hlt, h00, h01, h10, h20]
          · by_cases h21 : znth y (pos + 2) = 1 <;> simp [hlt, h00, h01, h10, h20, h21]
        · by_cases h11 : znth y (pos + 1) = 1 <;> simp [hlt, h00, h01, h10, h11]
      · simp [hlt, h00, h01]
  · simp [hlt]

instance gateTagAt_defined : 𝚺ᴬ₀-Function₂[V] gateTagAt via gateTagAtDef := def2_0 gateTagAtDef_eval
instance gateTagAt_definable : 𝚺ᴬ₀-Function₂[V] gateTagAt := gateTagAt_defined.to_definable

/-- Parses a single encoded gate in `y` at offset `pos`, returning `⟪packedGate, nextPos⟫ + 1` on success and `0` on failure. -/
noncomputable def parseGateAt (y pos : V) : V :=
  let tg := gateTagAt y pos
  let p3 := pos + 3
  let u1 := parseUnaryAt y p3
  if tg = 1 then ⟪packGate 0 0 0 0, p3⟫ + 1
  else if tg = 2 then ⟪packGate 1 0 0 0, p3⟫ + 1
  else if tg = 3 then (if u1 ≠ 0 then ⟪packGate 2 (π₁ (u1 - 1)) 0 0, π₂ (u1 - 1)⟫ + 1 else 0)
  else if tg = 4 then (if u1 ≠ 0 then ⟪packGate 3 (π₁ (u1 - 1)) 0 0, π₂ (u1 - 1)⟫ + 1 else 0)
  else if tg = 5 then
    let u2 := parseUnaryAt y (π₂ (u1 - 1))
    if u1 ≠ 0 ∧ u2 ≠ 0 then ⟪packGate 4 (π₁ (u1 - 1)) (π₁ (u2 - 1)) 0, π₂ (u2 - 1)⟫ + 1 else 0
  else if tg = 6 then
    let u2 := parseFieldsAt y (π₂ (u1 - 1)) (π₁ (u1 - 1))
    if u1 ≠ 0 ∧ u2 ≠ 0 then ⟪packGate 5 0 0 (π₁ (u2 - 1)), π₂ (u2 - 1)⟫ + 1 else 0
  else 0

/-- `𝚺ᴬ₁` graph formula defining `parseGateAt`. -/
def parseGateAtDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r y pos. ∃ tg u1 u1m i1 p4 u2c u2o,
    !gateTagAtDef tg y pos ∧ !parseUnaryAtDef u1 y (pos + 3) ∧ !subDef u1m u1 1 ∧
    !pi₁Def i1 u1m ∧ !pi₂Def p4 u1m ∧ !parseUnaryAtDef u2c y p4 ∧ !parseFieldsAtDef u2o y p4 i1 ∧
    ((tg = 1 ∧ ∃ g p, !packGateDef g 0 0 0 0 ∧ !pairDef p g (pos + 3) ∧ r = p + 1) ∨
     (tg ≠ 1 ∧ tg = 2 ∧ ∃ g p, !packGateDef g 1 0 0 0 ∧ !pairDef p g (pos + 3) ∧ r = p + 1) ∨
     (tg ≠ 1 ∧ tg ≠ 2 ∧ tg = 3 ∧
       ((u1 ≠ 0 ∧ ∃ g p, !packGateDef g 2 i1 0 0 ∧ !pairDef p g p4 ∧ r = p + 1) ∨ (u1 = 0 ∧ r = 0))) ∨
     (tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg = 4 ∧
       ((u1 ≠ 0 ∧ ∃ g p, !packGateDef g 3 i1 0 0 ∧ !pairDef p g p4 ∧ r = p + 1) ∨ (u1 = 0 ∧ r = 0))) ∨
     (tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg ≠ 4 ∧ tg = 5 ∧
       ((u1 ≠ 0 ∧ u2c ≠ 0 ∧ ∃ u2m j2 p5 g p, !subDef u2m u2c 1 ∧ !pi₁Def j2 u2m ∧ !pi₂Def p5 u2m ∧
           !packGateDef g 4 i1 j2 0 ∧ !pairDef p g p5 ∧ r = p + 1) ∨
        (¬(u1 ≠ 0 ∧ u2c ≠ 0) ∧ r = 0))) ∨
     (tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg ≠ 4 ∧ tg ≠ 5 ∧ tg = 6 ∧
       ((u1 ≠ 0 ∧ u2o ≠ 0 ∧ ∃ u2m is5 p5 g p, !subDef u2m u2o 1 ∧ !pi₁Def is5 u2m ∧ !pi₂Def p5 u2m ∧
           !packGateDef g 5 0 0 is5 ∧ !pairDef p g p5 ∧ r = p + 1) ∨
        (¬(u1 ≠ 0 ∧ u2o ≠ 0) ∧ r = 0))) ∨
     (tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg ≠ 4 ∧ tg ≠ 5 ∧ tg ≠ 6 ∧ r = 0))”

/-- Evaluation correctness of `parseGateAtDef`. -/
@[simp] theorem parseGateAtDef_eval (r y pos : V) :
    parseGateAtDef.val.Evalb ![r, y, pos] ↔ r = parseGateAt y pos := by
  rw [parseGateAtDef]; eval_sigma; unfold parseGateAt; dsimp only
  exact ⟨by unfold_ex_bwd; exact (ite7_branch ex2_iff ex2_iff ite_ne0_ex2 ite_ne0_ex2 ite2_ex5 ite2_ex5).mp (by assumption),
         by intro hr; intro_ex_eqs; exact (ite7_branch ex2_iff ex2_iff ite_ne0_ex2 ite_ne0_ex2 ite2_ex5 ite2_ex5).mpr hr⟩

instance parseGateAt_defined : 𝚺ᴬ₁-Function₂[V] parseGateAt via parseGateAtDef := def2 parseGateAtDef_eval
instance parseGateAt_definable : 𝚺ᴬ₁-Function₂[V] parseGateAt := parseGateAt_defined.to_definable

private theorem gateTagAt_pos_bound {y pos : V} (h : gateTagAt y pos ≠ 0) : pos + 3 ≤ lh y := by
  unfold gateTagAt at h; dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6
  · exact lt_succ_iff_le.mp c1.1
  · exact lt_succ_iff_le.mp c2.1
  · exact lt_succ_iff_le.mp c3.1
  · exact lt_succ_iff_le.mp c4.1
  · exact lt_succ_iff_le.mp c5.1
  · exact lt_succ_iff_le.mp c6.1
  · exact (h rfl).elim

private theorem parseGateAt_cases {y pos g nextPos : V} (h : parseGateAt y pos = ⟪g, nextPos⟫ + 1) :
    (gateTagAt y pos = 1 ∧ g = packGate 0 0 0 0 ∧ nextPos = pos + 3) ∨
    (gateTagAt y pos = 2 ∧ g = packGate 1 0 0 0 ∧ nextPos = pos + 3) ∨
    (gateTagAt y pos = 3 ∧ ∃ u1v, parseUnaryAt y (pos + 3) = u1v + 1 ∧ g = packGate 2 (π₁ u1v) 0 0 ∧ nextPos = π₂ u1v) ∨
    (gateTagAt y pos = 4 ∧ ∃ u1v, parseUnaryAt y (pos + 3) = u1v + 1 ∧ g = packGate 3 (π₁ u1v) 0 0 ∧ nextPos = π₂ u1v) ∨
    (gateTagAt y pos = 5 ∧ ∃ u1v u2v, parseUnaryAt y (pos + 3) = u1v + 1 ∧ parseUnaryAt y (π₂ u1v) = u2v + 1 ∧ g = packGate 4 (π₁ u1v) (π₁ u2v) 0 ∧ nextPos = π₂ u2v) ∨
    (gateTagAt y pos = 6 ∧ ∃ u1v u2v, parseUnaryAt y (pos + 3) = u1v + 1 ∧ parseFieldsAt y (π₂ u1v) (π₁ u1v) = u2v + 1 ∧ g = packGate 5 0 0 (π₁ u2v) ∧ nextPos = π₂ u2v) := by
  unfold parseGateAt at h; dsimp only at h
  split_ifs at h with t1 t2 t3 u3 t4 u4 t5 u5 t6 u6
  · obtain ⟨rfl, rfl⟩ := pair_eq h; exact Or.inl ⟨t1, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pair_eq h; exact Or.inr (Or.inl ⟨t2, rfl, rfl⟩)
  · obtain ⟨u1v, hu1⟩ := succ_ne0 u3; rw [hu1, add_sub_self] at h; obtain ⟨rfl, rfl⟩ := pair_eq h; exact Or.inr (Or.inr (Or.inl ⟨t3, u1v, hu1, rfl, rfl⟩))
  · exact zne1 h
  · obtain ⟨u1v, hu1⟩ := succ_ne0 u4; rw [hu1, add_sub_self] at h; obtain ⟨rfl, rfl⟩ := pair_eq h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t4, u1v, hu1, rfl, rfl⟩)))
  · exact zne1 h
  · obtain ⟨u1v, hu1⟩ := succ_ne0 u5.1; have hu2n := u5.2; rw [hu1, add_sub_self] at hu2n h; obtain ⟨u2v, hu2⟩ := succ_ne0 hu2n; rw [hu2, add_sub_self] at h
    obtain ⟨rfl, rfl⟩ := pair_eq h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t5, u1v, u2v, hu1, hu2, rfl, rfl⟩))))
  · exact zne1 h
  · obtain ⟨u1v, hu1⟩ := succ_ne0 u6.1; have hu2n := u6.2; rw [hu1, add_sub_self] at hu2n h; obtain ⟨u2v, hu2⟩ := succ_ne0 hu2n; rw [hu2, add_sub_self] at h
    obtain ⟨rfl, rfl⟩ := pair_eq h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t6, u1v, u2v, hu1, hu2, rfl, rfl⟩))))
  · exact zne1 h
  · exact zne1 h

/-- Position and oracle-source bounds for a successful single-gate parse: advances by at least `3` bits within `lh y`, and an oracle gate (`gTag = 5`) has a valid source sequence strictly shorter than `nextPos - pos - 3`. -/
theorem parseGateAt_spec {y pos g nextPos : V} (h : parseGateAt y pos = ⟪g, nextPos⟫ + 1) :
    pos + 3 ≤ nextPos ∧ nextPos ≤ lh y ∧ (gTag g = 5 → Seq (gSources g) ∧ pos + 4 + lh (gSources g) ≤ nextPos) := by
  have ule : ∀ {p u : V}, parseUnaryAt y p = u + 1 → p + 1 ≤ π₂ u ∧ π₂ u ≤ lh y := fun {p u} hp => by
    have hr := (parseUnaryAt_eq_some_iff y p (π₁ u) (π₂ u)).mp (by simpa using hp)
    exact ⟨hr.2.2.2 ▸ add_le_add_left le_self_add 1, lt_succ_iff_le.mp (hr.2.2.2 ▸ add_lt_add_left hr.1 1)⟩
  rcases parseGateAt_cases h with ⟨t1, rfl, rfl⟩ | ⟨t2, rfl, rfl⟩ | ⟨_, u1v, hu1, rfl, rfl⟩ | ⟨_, u1v, hu1, rfl, rfl⟩ | ⟨_, u1v, u2v, hu1, hu2, rfl, rfl⟩ | ⟨_, u1v, u2v, hu1, hu2, rfl, rfl⟩
  · exact ⟨le_refl _, gateTagAt_pos_bound (t1 ▸ Arithmetic.one_ne_zero), fun ht => by simp at ht⟩
  · exact ⟨le_refl _, gateTagAt_pos_bound (t2 ▸ by norm_num), fun ht => by simp at ht⟩
  · obtain ⟨h1, h2⟩ := ule hu1; exact ⟨le_trans le_self_add h1, h2, fun ht => by simp at ht⟩
  · obtain ⟨h1, h2⟩ := ule hu1; exact ⟨le_trans le_self_add h1, h2, fun ht => by simp at ht⟩
  · obtain ⟨h1, _⟩ := ule hu1; obtain ⟨h2, h3⟩ := ule hu2; exact ⟨le_trans (le_trans le_self_add h1) (le_trans le_self_add h2), h3, fun ht => by simp at ht⟩
  · obtain ⟨h1, h1y⟩ := ule hu1; obtain ⟨hseq, hlh, hf1, hf2⟩ := parseFieldsAt_spec h1y (π₁ u1v) u2v hu2
    have hpos4 : pos + 4 ≤ π₂ u1v := by simpa [show (4 : V) = 3 + 1 by norm_num, add_assoc] using h1
    refine ⟨le_trans le_self_add (le_trans h1 (le_trans le_self_add hf1)), hf2, fun _ => ⟨by simpa using hseq, ?_⟩⟩
    simpa [hlh] using le_trans (add_le_add_left hpos4 (π₁ u1v)) hf1

/-- Primitive-recursion blueprint parsing `ng` consecutive gates from `(y, pos)`. -/
def parseGatesBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z y pos. ∃ p, !pairDef p 0 pos ∧ z = p + 1”
  succ := .mkSigma “w z i y pos. ∃ zm acc cur u um g cur' acc' p,
    !subDef zm z 1 ∧ !pi₁Def acc zm ∧ !pi₂Def cur zm ∧ !parseGateAtDef u y cur ∧
    !subDef um u 1 ∧ !pi₁Def g um ∧ !pi₂Def cur' um ∧ !seqConsDef acc' acc g ∧ !pairDef p acc' cur' ∧
    ((z ≠ 0 ∧ u ≠ 0 ∧ w = p + 1) ∨ (¬(z ≠ 0 ∧ u ≠ 0) ∧ w = 0))”

/-- Single step of `parseGatesAt`: parses the next gate at the current cursor and appends it to the accumulated gate sequence. -/
noncomputable def parseGatesStep (y st : V) : V :=
  let u := parseGateAt y (π₂ (st - 1))
  if st ≠ 0 ∧ u ≠ 0 then ⟪π₁ (st - 1) ⁀' π₁ (u - 1), π₂ (u - 1)⟫ + 1 else 0

private theorem parseGates_succ_def (v : Fin 5 → V) : parseGatesBlueprint.succ.val.Evalb v ↔ v 0 = parseGatesStep (v 3) (v 1) := by
  rw [parseGatesBlueprint]; eval_sigma; unfold parseGatesStep; dsimp only; simp only [ne_eq]
  exact ⟨by unfold_ex_bwd; exact ite2_iff.mp (by assumption), by intro h; intro_ex_eqs; exact ite2_iff.mpr h⟩
/-- Model-level `PR.Construction` realizing `parseGatesBlueprint` in `V`. -/
noncomputable def parseGatesConstruction : PR.Construction V parseGatesBlueprint where
  zero := fun p => ⟪0, p 1⟫ + 1
  succ := fun p _ z => parseGatesStep (p 0) z
  zero_defined := .mk fun _ => by simp [parseGatesBlueprint]
  succ_defined := .mk parseGates_succ_def

/-- Parses `ng` consecutive gates in `y` starting at `pos`, returning `⟪gatesSeq, endPos⟫ + 1` on success and `0` on failure. -/
noncomputable def parseGatesAt (y pos ng : V) : V := parseGatesConstruction.result ![y, pos] ng
/-- `𝚺ᴬ₁` graph formula defining `(ng, y, pos) ↦ parseGatesAt y pos ng`. -/
def parseGatesIterDef : 𝚺ᴬ₁.Semisentence 4 := parseGatesBlueprint.resultDef
instance parseGatesIter_defined : 𝚺ᴬ₁-Function₃[V] (fun ng y pos => parseGatesAt y pos ng) via parseGatesIterDef :=
  .mk fun _ => by simp [parseGatesIterDef, parseGatesConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `parseGatesAt` in argument order `(y, pos, ng)`. -/
def parseGatesAtDef : 𝚺ᴬ₁.Semisentence 4 := parseGatesIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance parseGatesAt_defined : 𝚺ᴬ₁-Function₃[V] parseGatesAt via parseGatesAtDef :=
  .mk fun _ => by simp [parseGatesAtDef]
instance parseGatesAt_definable : 𝚺ᴬ₁-Function₃[V] parseGatesAt := parseGatesAt_defined.to_definable

/-- Parsing zero gates succeeds immediately with the empty gate sequence at `pos`. -/
@[simp] theorem parseGatesAt_zero (y pos : V) : parseGatesAt y pos 0 = ⟪0, pos⟫ + 1 := by simp [parseGatesAt, parseGatesConstruction]
/-- Recursive step of `parseGatesAt`. -/
@[simp] theorem parseGatesAt_succ (y pos ng : V) :
    parseGatesAt y pos (ng + 1) = parseGatesStep y (parseGatesAt y pos ng) := by simp [parseGatesAt, parseGatesConstruction]

/-- Structural invariants of `parseGatesAt y pos ng = r + 1`: `π₁ r` is a length-`ng` sequence, `π₂ r ≤ lh y`, and every oracle gate's source list is a sequence strictly shorter than `π₂ r`. -/
theorem parseGatesAt_spec {y pos : V} (hpos : pos ≤ lh y) :
    ∀ ng r, parseGatesAt y pos ng = r + 1 →
      Seq (π₁ r) ∧ lh (π₁ r) = ng ∧ π₂ r ≤ lh y ∧
      ∀ k < ng, gTag (znth (π₁ r) k) = 5 →
        Seq (gSources (znth (π₁ r) k)) ∧ lh (gSources (znth (π₁ r) k)) < π₂ r := by
  pi1_intro ng
  case zero =>
    intro r hr
    rw [parseGatesAt_zero] at hr
    have heq : ⟪0, pos⟫ = r := add_right_cancel hr
    subst heq
    exact ⟨by simp [sequence_zero], by simp, by simpa using hpos,
      fun k hk => not_lt0 hk⟩
  case succ ng ih =>
    intro r hr
    obtain ⟨r0, u0, hr0, hu0, rfl⟩ := parseStep_some (f := parseGateAt y) (by simpa only [parseGatesAt_succ, parseGatesStep] using hr)
    obtain ⟨hseq, hlh, _, hprev⟩ := ih r0 hr0
    obtain ⟨hg1, hg2, hg5⟩ := parseGateAt_spec (g := π₁ u0) (nextPos := π₂ u0) (by simpa using hu0)
    simp only [pi₁_pair, pi₂_pair]
    refine ⟨hseq.seqCons _, by simp [hseq, hlh], hg2, fun k hk htag => ?_⟩
    rcases lt_sc hk with hlt | rfl
    · rw [znth_append_old hseq (hlh.symm ▸ hlt)] at htag ⊢
      obtain ⟨hs_k, hlt_k⟩ := hprev k hlt htag; exact ⟨hs_k, lt_of_lt_of_le hlt_k (le_trans le_self_add hg1)⟩
    · have hlast : znth (π₁ r0 ⁀' π₁ u0) k = π₁ u0 := by simpa [hlh] using znth_append_last hseq (π₁ u0)
      rw [hlast] at htag ⊢; obtain ⟨hs_u, hle_u⟩ := hg5 htag
      refine ⟨hs_u, lt_of_lt_of_le ?_ hle_u⟩
      calc lh (gSources (π₁ u0)) < lh (gSources (π₁ u0)) + 4 := lt_add_of_pos_right _ (by norm_num)
        _ ≤ (π₂ r0 + 4) + lh (gSources (π₁ u0)) := by rw [add_comm _ 4]; exact add_le_add_left le_add_self _

/-- Acyclicity and wire-bound validity of a packed gate `g` at position `pr` in a circuit with `vc` input variables. -/
def GateValidHFS (vc pr g : V) : Prop :=
  gTag g = 0 ∨ gTag g = 1 ∨ (gTag g = 2 ∧ gIdx1 g < vc) ∨
  (gTag g = 3 ∧ gIdx1 g < pr) ∨ (gTag g = 4 ∧ gIdx1 g < pr ∧ gIdx2 g < pr) ∨
  (gTag g = 5 ∧ ∀ m < lh (gSources g), znth (gSources g) m < pr)

/-- `𝚺ᴬ₀` formula defining `GateValidHFS`. -/
def gateValidHFSDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “vc pr g. ∃ tg <⁺ g, ∃ i1 <⁺ g, ∃ j2 <⁺ g, ∃ is <⁺ g, ∃ lis <⁺ 2 * is,
    !programDef tg g ∧ !coefficientDef i1 g ∧ !gIdx2Def j2 g ∧ !gSourcesDef is g ∧ !lhDef lis is ∧
    (tg = 0 ∨ tg = 1 ∨ (tg = 2 ∧ i1 < vc) ∨ (tg = 3 ∧ i1 < pr) ∨ (tg = 4 ∧ i1 < pr ∧ j2 < pr) ∨
     (tg = 5 ∧ ∀ m < lis, ∃ sm <⁺ is, !znthDef sm is m ∧ sm < pr))”

private theorem program_le_self (w : V) : program w ≤ w := pi₁_le_self w
private theorem coefficient_le_self (w : V) : coefficient w ≤ w := le_trans (pi₁_le_self _) (pi₂_le_self _)
private theorem exponent_le_self (w : V) : exponent w ≤ w := le_trans (pi₂_le_self _) (pi₂_le_self _)

/-- Evaluation correctness of `gateValidHFSDef`. -/
@[simp] theorem gateValidHFSDef_eval (vc pr g : V) :
    gateValidHFSDef.val.Evalb ![vc, pr, g] ↔ GateValidHFS vc pr g := by
  have hj2 : gIdx2 g ≤ g := le_trans (pi₁_le_self _) (le_trans (pi₂_le_self _) (pi₂_le_self _))
  have his : gSources g ≤ g := le_trans (pi₂_le_self _) (le_trans (pi₂_le_self _) (pi₂_le_self _))
  suffices (gTag g = 0 ∨ gTag g = 1 ∨ (gTag g = 2 ∧ gIdx1 g < vc) ∨
      (gTag g = 3 ∧ gIdx1 g < pr) ∨ (gTag g = 4 ∧ gIdx1 g < pr ∧ gIdx2 g < pr) ∨
      (gTag g = 5 ∧ ∀ m < lh (gSources g), znth (gSources g) m ≤ gSources g ∧ znth (gSources g) m < pr)) ↔
      GateValidHFS vc pr g by
    simpa [gateValidHFSDef, gTag, gIdx1, numeral_eq_natCast, program_le_self, coefficient_le_self,
      hj2, his, lh_bound] using this
  unfold GateValidHFS
  exact or_congr_right <| or_congr_right <| or_congr_right <| or_congr_right <| or_congr_right <|
    and_congr_right fun _ => forall_congr' fun m => imp_congr_right fun _ =>
      ⟨fun h => h.2, fun h => ⟨znth_le_self _ _, h⟩⟩

instance gateValidHFS_defined : 𝚺ᴬ₀-Relation₃[V] GateValidHFS via gateValidHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact gateValidHFSDef_eval _ _ _
instance gateValidHFS_definable : 𝚺ᴬ₀-Relation₃[V] GateValidHFS := gateValidHFS_defined.to_definable

/-- Well-formedness of a packed circuit `c = pack vc gs out`: the output gate index `out < lh gs`, and every gate `k < lh gs` satisfies `GateValidHFS vc k`. -/
def WellFormedHFS (c : V) : Prop :=
  exponent c < lh (coefficient c) ∧
    ∀ k < lh (coefficient c), GateValidHFS (program c) k (znth (coefficient c) k)

/-- `𝚺ᴬ₀` formula defining `WellFormedHFS`. -/
def wellFormedHFSDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “c. ∃ vc <⁺ c, ∃ gs <⁺ c, ∃ out <⁺ c, ∃ lgs <⁺ 2 * gs,
    !programDef vc c ∧ !coefficientDef gs c ∧ !exponentDef out c ∧ !lhDef lgs gs ∧
    out < lgs ∧ ∀ k < lgs, ∃ gk <⁺ gs, !znthDef gk gs k ∧ !gateValidHFSDef vc k gk”

/-- Evaluation correctness of `wellFormedHFSDef`. -/
@[simp] theorem wellFormedHFSDef_eval (c : V) :
    wellFormedHFSDef.val.Evalb ![c] ↔ WellFormedHFS c := by
  suffices (exponent c < lh (coefficient c) ∧
      ∀ k < lh (coefficient c), znth (coefficient c) k ≤ coefficient c ∧
        GateValidHFS (program c) k (znth (coefficient c) k)) ↔ WellFormedHFS c by
    simpa [wellFormedHFSDef, program_le_self, coefficient_le_self, exponent_le_self, lh_bound] using this
  unfold WellFormedHFS
  exact and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ =>
    ⟨fun h => h.2, fun h => ⟨znth_le_self _ _, h⟩⟩

instance wellFormedHFS_defined : 𝚺ᴬ₀-Predicate[V] WellFormedHFS via wellFormedHFSDef := defP1_0 wellFormedHFSDef_eval
instance wellFormedHFS_definable : 𝚺ᴬ₀-Predicate[V] WellFormedHFS := wellFormedHFS_defined.to_definable

open scoped Classical in
/-- Parses a normalized binary word `xs` into a well-formed packed circuit `c = pack vc gs out`, returning `c + 1` on exact well-formed match and `0` otherwise. -/
noncomputable def parseCircuitHFS (xs : V) : V :=
  let ny := norm xs
  let u1 := parseUnaryAt ny 0
  let u2 := parseUnaryAt ny (π₂ (u1 - 1))
  let u3 := parseUnaryAt ny (π₂ (u2 - 1))
  let u4 := parseGatesAt ny (π₂ (u3 - 1)) (π₁ (u2 - 1))
  let c := pack (π₁ (u1 - 1)) (π₁ (u4 - 1)) (π₁ (u3 - 1))
  if u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ u4 ≠ 0 ∧ π₂ (u4 - 1) = lh ny ∧ WellFormedHFS c then
    c + 1
  else 0

/-- `𝚺ᴬ₁` graph formula defining `parseCircuitHFS`. -/
def parseCircuitHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r xs. ∃ ny ly u1 u2 u3 u4,
    !normDef ny xs ∧ !lhDef ly ny ∧ !parseUnaryAtDef u1 ny 0 ∧
    (∃ u1m p1, !subDef u1m u1 1 ∧ !pi₂Def p1 u1m ∧ !parseUnaryAtDef u2 ny p1) ∧
    (∃ u2m p2, !subDef u2m u2 1 ∧ !pi₂Def p2 u2m ∧ !parseUnaryAtDef u3 ny p2) ∧
    (∃ u2m ng u3m p3, !subDef u2m u2 1 ∧ !pi₁Def ng u2m ∧ !subDef u3m u3 1 ∧ !pi₂Def p3 u3m ∧
      !parseGatesAtDef u4 ny p3 ng) ∧
    ∃ c, (∃ u1m vc u3m out u4m gs, !subDef u1m u1 1 ∧ !pi₁Def vc u1m ∧ !subDef u3m u3 1 ∧ !pi₁Def out u3m ∧
        !subDef u4m u4 1 ∧ !pi₁Def gs u4m ∧ !packDef c vc gs out) ∧
      ∃ u4m pend, !subDef u4m u4 1 ∧ !pi₂Def pend u4m ∧
        ((u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ u4 ≠ 0 ∧ pend = ly ∧ !wellFormedHFSDef c ∧ r = c + 1) ∨
         (¬(u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧ u4 ≠ 0 ∧ pend = ly ∧ !wellFormedHFSDef c) ∧ r = 0))”

/-- Evaluation correctness of `parseCircuitHFSDef`. -/
@[simp] theorem parseCircuitHFSDef_eval (r xs : V) :
    parseCircuitHFSDef.val.Evalb ![r, xs] ↔ r = parseCircuitHFS xs := by
  classical
  rw [parseCircuitHFSDef]; eval_sigma; unfold parseCircuitHFS; simp only [ne_eq]
  constructor
  · rintro ⟨ny, ly, u1, u2, u3, u4, hny, hly, hu1, ⟨_, _, rfl, rfl, hu2⟩, ⟨_, _, rfl, rfl, hu3⟩,
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, hu4⟩, c, ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩,
      _, pend, rfl, hpend, h⟩
    rw [← hny, ← hly, ← hu1, ← hu2, ← hu3, ← hu4, ← hc, ← hpend]; exact ite6_iff.mp h
  · intro hr
    set ny := norm xs; set ly := lh ny; set u1 := parseUnaryAt ny 0
    set u2 := parseUnaryAt ny (π₂ (u1 - 1)); set u3 := parseUnaryAt ny (π₂ (u2 - 1))
    set u4 := parseGatesAt ny (π₂ (u3 - 1)) (π₁ (u2 - 1))
    set c := pack (π₁ (u1 - 1)) (π₁ (u4 - 1)) (π₁ (u3 - 1)); set pend := π₂ (u4 - 1)
    exact ⟨ny, ly, u1, u2, u3, u4, rfl, rfl, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩, c, ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      _, pend, rfl, rfl, ite6_iff.mpr hr⟩

instance parseCircuitHFS_defined : 𝚺ᴬ₁-Function₁[V] parseCircuitHFS via parseCircuitHFSDef := def1 parseCircuitHFSDef_eval
instance parseCircuitHFS_definable : 𝚺ᴬ₁-Function₁[V] parseCircuitHFS := parseCircuitHFS_defined.to_definable

/-- `parseCircuitHFS` is invariant under word normalization. -/
@[simp] theorem parseCircuitHFS_norm (xs : V) : parseCircuitHFS (norm xs) = parseCircuitHFS xs := by unfold parseCircuitHFS; rw [norm_idempotent]

/-- Structural consequences of `parseCircuitHFS xs = c + 1`: `c` is well-formed, its gate table is a `Seq`, and every oracle gate's query length is strictly less than `wlen xs`. -/
theorem parseCircuitHFS_spec {xs c : V} (h : parseCircuitHFS xs = c + 1) :
    WellFormedHFS c ∧ Seq (coefficient c) ∧
      ∀ k < lh (coefficient c), gTag (znth (coefficient c) k) = 5 →
        Seq (gSources (znth (coefficient c) k)) ∧
        lh (gSources (znth (coefficient c) k)) < wlen xs := by
  classical
  unfold parseCircuitHFS at h
  set ny := norm xs
  dsimp only at h
  split_ifs at h with hc
  · obtain ⟨hu1_ne, hu2_ne, hu3_ne, hu4_ne, hpend, hwf⟩ := hc
    obtain ⟨u1v, hu1⟩ := (zero_or_succ (parseUnaryAt ny 0)).resolve_left hu1_ne
    rw [hu1, add_sub_self] at hu2_ne hu3_ne hu4_ne hpend hwf h
    obtain ⟨u2v, hu2⟩ := (zero_or_succ (parseUnaryAt ny (π₂ u1v))).resolve_left hu2_ne
    rw [hu2, add_sub_self] at hu3_ne hu4_ne hpend hwf h
    obtain ⟨u3v, hu3⟩ := (zero_or_succ (parseUnaryAt ny (π₂ u2v))).resolve_left hu3_ne
    rw [hu3, add_sub_self] at hu4_ne hpend hwf h
    obtain ⟨u4v, hu4⟩ := (zero_or_succ (parseGatesAt ny (π₂ u3v) (π₁ u2v))).resolve_left hu4_ne
    rw [hu4, add_sub_self] at hpend hwf h
    have hc_eq : pack (π₁ u1v) (π₁ u4v) (π₁ u3v) = c := add_right_cancel h
    subst hc_eq
    have hr3 := (parseUnaryAt_eq_some_iff ny (π₂ u2v) (π₁ u3v) (π₂ u3v)).mp (by simpa using hu3)
    have hp3_le : π₂ u3v ≤ lh ny := lt_succ_iff_le.mp (hr3.2.2.2 ▸ add_lt_add_left hr3.1 1)
    obtain ⟨hseq, hlh, _, hgates⟩ := parseGatesAt_spec hp3_le (π₁ u2v) u4v hu4
    refine ⟨hwf, by simpa using hseq, fun k hk htag => ?_⟩
    simp only [coefficient_pack] at hk htag ⊢
    obtain ⟨hs_k, hlt_k⟩ := hgates k (hlh ▸ hk) htag
    exact ⟨hs_k, by simpa [hpend, ny, WordNormalization.length] using hlt_k⟩
  · exact zne1 h

/-- Reads bit `i` of HFS sequence `vs` as a Boolean value in `{0, 1}` (`1` iff `znth vs i = 1`). -/
noncomputable def lookupBitHFS (vs i : V) : V := if znth vs i = 1 then 1 else 0
/-- `𝚺ᴬ₀` graph formula defining `lookupBitHFS`. -/
def lookupBitHFSDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “b vs i. (!znthDef 1 vs i ∧ b = 1) ∨ (¬!znthDef 1 vs i ∧ b = 0)”
/-- Evaluation correctness of `lookupBitHFSDef`. -/
@[simp] theorem lookupBitHFSDef_eval (b vs i : V) :
    lookupBitHFSDef.val.Evalb ![b, vs, i] ↔ b = lookupBitHFS vs i := by
  by_cases h1 : znth vs i = 1
  · simp [lookupBitHFSDef, lookupBitHFS, h1]
  · have h1' : (1 : V) ≠ znth vs i := Ne.symm h1
    simp [lookupBitHFSDef, lookupBitHFS, h1, h1']
instance lookupBitHFS_defined : 𝚺ᴬ₀-Function₂[V] lookupBitHFS via lookupBitHFSDef := def2_0 lookupBitHFSDef_eval
instance lookupBitHFS_definable : 𝚺ᴬ₀-Function₂[V] lookupBitHFS := lookupBitHFS_defined.to_definable

/-- `lookupBitHFS vs i` is always `< 2`. -/
theorem lookupBitHFS_lt_two (vs i : V) : lookupBitHFS vs i < 2 := by unfold lookupBitHFS; split_ifs <;> [exact one_lt_two; exact t2]

/-- Primitive-recursion blueprint gathering `k` bits from wire-value sequence `vs` at the indices listed in `is`. -/
def mapLookupBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z vs is. z = 0”
  succ := .mkSigma “w z k vs is. ∃ idx b, !znthDef idx is k ∧ !lookupBitHFSDef b vs idx ∧ !seqConsDef w z b”

/-- Model-level `PR.Construction` realizing `mapLookupBlueprint` in `V`. -/
noncomputable def mapLookupConstruction : PR.Construction V mapLookupBlueprint where
  zero := fun _ => 0
  succ := fun p k z => z ⁀' lookupBitHFS (p 0) (znth (p 1) k)
  zero_defined := .mk fun _ => by simp [mapLookupBlueprint]
  succ_defined := .mk fun _ => by simp [mapLookupBlueprint]

/-- Gathers the first `k` wire values from `vs` indexed by `is` into a binary word (used to assemble oracle query words). -/
noncomputable def mapLookupIter (vs is k : V) : V := mapLookupConstruction.result ![vs, is] k
/-- `𝚺ᴬ₁` graph formula defining `(k, vs, is) ↦ mapLookupIter vs is k`. -/
def mapLookupIterDef : 𝚺ᴬ₁.Semisentence 4 := mapLookupBlueprint.resultDef
instance mapLookupIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k vs is => mapLookupIter vs is k) via mapLookupIterDef :=
  .mk fun _ => by simp [mapLookupIterDef, mapLookupConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `mapLookupIter` in argument order `(vs, is, k)`. -/
def mapLookupIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := mapLookupIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance mapLookupIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] mapLookupIter via mapLookupIterOrderedDef :=
  .mk fun _ => by simp [mapLookupIterOrderedDef]
instance mapLookupIter_definable : 𝚺ᴬ₁-Function₃[V] mapLookupIter := mapLookupIter_ordered_defined.to_definable

/-- Assembles the full binary word of wire values from `vs` at all indices in `is`. -/
noncomputable def mapLookupHFS (vs is : V) : V := mapLookupIter vs is (lh is)
/-- `𝚺ᴬ₁` graph formula defining `mapLookupHFS`. -/
def mapLookupHFSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w vs is. ∃ l, !lhDef l is ∧ !mapLookupIterDef w l vs is”
/-- Evaluation correctness of `mapLookupHFSDef`. -/
@[simp] theorem mapLookupHFSDef_eval (w vs is : V) :
    mapLookupHFSDef.val.Evalb ![w, vs, is] ↔ w = mapLookupHFS vs is := by simp [mapLookupHFSDef, mapLookupHFS]
instance mapLookupHFS_defined : 𝚺ᴬ₁-Function₂[V] mapLookupHFS via mapLookupHFSDef := def2 mapLookupHFSDef_eval
instance mapLookupHFS_definable : 𝚺ᴬ₁-Function₂[V] mapLookupHFS := mapLookupHFS_defined.to_definable

/-- `mapLookupIter vs is k` is always a valid binary word. -/
theorem mapLookupIter_word (vs is k : V) : Word (mapLookupIter vs is k) := by
  sig1_ind k
  case zero => simp [mapLookupIter, mapLookupConstruction, word_zero]
  case succ k ih =>
    rw [show mapLookupIter vs is (k + 1) = mapLookupIter vs is k ⁀' lookupBitHFS vs (znth is k) by
      simp [mapLookupIter, mapLookupConstruction]]
    exact ih.append (lookupBitHFS_lt_two _ _)

/-- The length of `mapLookupIter vs is k` is `k`. -/
@[simp] theorem mapLookupIter_lh (vs is k : V) : lh (mapLookupIter vs is k) = k := by
  sig1_ind k
  case zero => simp [mapLookupIter, mapLookupConstruction]
  case succ k ih =>
    rw [show mapLookupIter vs is (k + 1) = mapLookupIter vs is k ⁀' lookupBitHFS vs (znth is k) by
      simp [mapLookupIter, mapLookupConstruction]]
    simp [(mapLookupIter_word vs is k).1, ih]

/-- Entry `i < k` of `mapLookupIter vs is k` equals `lookupBitHFS vs (znth is i)`. -/
theorem mapLookupIter_znth (vs is : V) :
    ∀ k i, i < k → znth (mapLookupIter vs is k) i = lookupBitHFS vs (znth is i) := by
  pi1_intro k
  case zero => intro i hi; exact not_lt0 hi
  case succ k ih =>
    intro i hi
    have hs := (mapLookupIter_word vs is k).1
    have hl := mapLookupIter_lh vs is k
    rw [show mapLookupIter vs is (k + 1) = mapLookupIter vs is k ⁀' lookupBitHFS vs (znth is k) by
      simp [mapLookupIter, mapLookupConstruction]]
    rcases lt_sc hi with hlt | rfl
    · rw [znth_append_old hs (hl.symm ▸ hlt)]; exact ih i hlt
    · simpa [hl] using znth_append_last hs (lookupBitHFS vs (znth is i))

/-- `mapLookupHFS vs is` is always a valid binary word. -/
theorem mapLookupHFS_word (vs is : V) : Word (mapLookupHFS vs is) := mapLookupIter_word vs is (lh is)
/-- The length of `mapLookupHFS vs is` equals `lh is`. -/
@[simp] theorem mapLookupHFS_lh (vs is : V) : lh (mapLookupHFS vs is) = lh is := mapLookupIter_lh vs is (lh is)
/-- Entry `i < lh is` of `mapLookupHFS vs is` equals `lookupBitHFS vs (znth is i)`. -/
theorem mapLookupHFS_znth (vs is : V) {i : V} (hi : i < lh is) :
    znth (mapLookupHFS vs is) i = lookupBitHFS vs (znth is i) := mapLookupIter_znth vs is (lh is) i hi

/-- Evaluates a single packed gate `g` on circuit input word `z`, prefix wire values `vs`, and parametric Boolean oracle `OVal param`. -/
noncomputable def evalGateVal (OVal : V → V → V) (param z vs g : V) : V :=
  let tg := gTag g
  if tg = 0 then 0
  else if tg = 1 then 1
  else if tg = 2 then lookupBitHFS z (gIdx1 g)
  else if tg = 3 then 1 - lookupBitHFS vs (gIdx1 g)
  else if tg = 4 then (if lookupBitHFS vs (gIdx1 g) = 1 ∧ lookupBitHFS vs (gIdx2 g) = 1 then 1 else 0)
  else (if OVal param (mapLookupHFS vs (gSources g)) = 1 then 1 else 0)

/-- `𝚺ᴬ₁` graph formula defining `evalGateVal` relative to an oracle definition `OValDef`. -/
def evalGateValDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “b param z vs g. ∃ tg i1 j2 is,
    !programDef tg g ∧ !coefficientDef i1 g ∧ !gIdx2Def j2 g ∧ !gSourcesDef is g ∧
    ((tg = 0 ∧ b = 0) ∨
     (tg ≠ 0 ∧ tg = 1 ∧ b = 1) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg = 2 ∧ !lookupBitHFSDef b z i1) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg = 3 ∧ ∃ b3, !lookupBitHFSDef b3 vs i1 ∧ !subDef b 1 b3) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg = 4 ∧ ∃ bl br,
       !lookupBitHFSDef bl vs i1 ∧ !lookupBitHFSDef br vs j2 ∧
       ((bl = 1 ∧ br = 1 ∧ b = 1) ∨ (¬(bl = 1 ∧ br = 1) ∧ b = 0))) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg ≠ 4 ∧ ∃ q oq,
       !mapLookupHFSDef q vs is ∧ !OValDef oq param q ∧
       ((oq = 1 ∧ b = 1) ∨ (oq ≠ 1 ∧ b = 0))))”

/-- Evaluation correctness of `evalGateValDef`. -/
@[simp] theorem evalGateValDef_eval (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (b param z vs g : V) :
    (evalGateValDef OValDef).val.Evalb ![b, param, z, vs, g] ↔ b = evalGateVal OVal param z vs g := by
  have := hO; rw [evalGateValDef]; eval_sigma; unfold evalGateVal gTag gIdx1; dsimp only
  exact ⟨by unfold_ex_bwd; exact (ite6_branch ex1_iff ex2_ite2_and ex2_ite_chain).mp (by assumption),
         by intro hr; intro_ex_eqs; exact (ite6_branch ex1_iff ex2_ite2_and ex2_ite_chain).mpr hr⟩

/-- `𝚺ᴬ₁`-definability of `evalGateVal` via `evalGateValDef`. -/
theorem evalGateVal_defined (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => evalGateVal OVal (v 0) (v 1) (v 2) (v 3)) (evalGateValDef OValDef) :=
  .mk fun v => by
    have hv : v = ![v 0, v 1, v 2, v 3, v 4] := funext fun ⟨i, hi⟩ => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hv]; exact evalGateValDef_eval OVal hO _ _ _ _ _

/-- `evalGateVal` always returns a bit `< 2`. -/
theorem evalGateVal_lt_two (OVal : V → V → V) (param z vs g : V) :
    evalGateVal OVal param z vs g < 2 := by
  unfold evalGateVal; dsimp only
  split_ifs
  · exact t2
  · exact one_lt_two
  · exact lookupBitHFS_lt_two _ _
  · exact lt_of_le_of_lt (sub_le_self 1 _) one_lt_two
  · exact one_lt_two
  · exact t2
  · exact one_lt_two
  · exact t2

/-- Primitive-recursion blueprint evaluating a sequence of gates `gs` one wire at a time relative to `OValDef`. -/
def evalGatesBlueprint (OValDef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 3 where
  zero := .mkSigma “vs param z gs. vs = 0”
  succ := .mkSigma “vs' vs k param z gs. ∃ g b,
    !znthDef g gs k ∧ !(evalGateValDef OValDef) b param z vs g ∧ !seqConsDef vs' vs b”

/-- Model-level `PR.Construction` realizing `evalGatesBlueprint` in `V`. -/
noncomputable def evalGatesConstruction (OVal : V → V → V) (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) : PR.Construction V (evalGatesBlueprint OValDef) where
  zero := fun _ => 0
  succ := fun p k vs => vs ⁀' evalGateVal OVal (p 0) (p 1) vs (znth (p 2) k)
  zero_defined := .mk fun _ => by simp [evalGatesBlueprint]
  succ_defined := .mk fun _ => by simp [evalGatesBlueprint, (evalGateVal_defined OVal hO).iff]

/-! ### Parametric Oracle-Circuit Evaluation, Satisfiability, Round-Trip Encoding, and Test Circuits -/

section WithOVal
variable (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3} (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef)
/-- Evaluates the first `k` gates of `gs` on input `z` with oracle `OVal param`, returning the length-`k` wire-value word. -/
noncomputable def evalGatesIter (param z gs k : V) : V :=
  (evalGatesConstruction OVal OValDef hO).result ![param, z, gs] k

/-- Evaluating zero gates yields the empty wire-value sequence `0`. -/
@[simp] theorem evalGatesIter_zero (param z gs : V) :
    evalGatesIter OVal hO param z gs 0 = 0 := by simp [evalGatesIter, evalGatesConstruction]

/-- Recursive step of `evalGatesIter`: appends the evaluated bit of gate `k` onto the prior wire values. -/
@[simp] theorem evalGatesIter_succ (param z gs k : V) :
    evalGatesIter OVal hO param z gs (k + 1) =
      evalGatesIter OVal hO param z gs k ⁀'
        evalGateVal OVal param z (evalGatesIter OVal hO param z gs k) (znth gs k) := by simp [evalGatesIter, evalGatesConstruction]

instance evalGatesIter_step_definable (param z gs : V) :
    𝚺ᴬ₁-Function₁[V] (evalGatesIter OVal hO param z gs) :=
  ((evalGatesConstruction OVal OValDef hO).result_defined.to_definable.retractiont
    ![#0, #1, &param, &z, &gs]).of_iff fun _ => by simp [evalGatesIter, Matrix.fun_eq_vec_three]

/-- Evaluates all `lh gs` gates of `gs` on input `z` with oracle `OVal param`. -/
noncomputable def evalGatesVal (param z gs : V) : V :=
  evalGatesIter OVal hO param z gs (lh gs)

/-- Evaluates packed circuit `c` on input word `z` with oracle `OVal param`, returning the output wire bit in `{0, 1}`. -/
noncomputable def evaluateCircuitVal (param c z : V) : V :=
  lookupBitHFS (evalGatesVal OVal hO param z (coefficient c)) (exponent c)

/-- `𝚺ᴬ₁` graph formula defining `evaluateCircuitVal` relative to `OValDef`. -/
def evaluateCircuitValDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “b param c z. ∃ gs lgs out vs,
    !coefficientDef gs c ∧ !lhDef lgs gs ∧ !exponentDef out c ∧
    !(evalGatesBlueprint OValDef).resultDef vs lgs param z gs ∧ !lookupBitHFSDef b vs out”

/-- Evaluation correctness of `evaluateCircuitValDef`. -/
@[simp] theorem evaluateCircuitValDef_eval (b param c z : V) :
    (evaluateCircuitValDef OValDef).val.Evalb ![b, param, c, z] ↔ b = evaluateCircuitVal OVal hO param c z := by
  simp [evaluateCircuitValDef, evaluateCircuitVal, evalGatesVal, evalGatesIter,
    (evalGatesConstruction OVal OValDef hO).result_defined_iff, Matrix.fun_eq_vec_three]

/-- `𝚺ᴬ₁`-definability of `evaluateCircuitVal` via `evaluateCircuitValDef`. -/
theorem evaluateCircuitVal_defined :
    𝚺ᴬ₁-Function₃[V] (evaluateCircuitVal OVal hO) via (evaluateCircuitValDef OValDef) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact evaluateCircuitValDef_eval OVal hO _ _ _ _

/-- `evaluateCircuitVal` always returns a bit `< 2`. -/
theorem evaluateCircuitVal_lt_two (param c z : V) :
    evaluateCircuitVal OVal hO param c z < 2 := lookupBitHFS_lt_two _ _

/-- `evaluateCircuitVal` takes values exclusively in `{0, 1}`. -/
theorem evaluateCircuitVal_dichotomy (param c z : V) :
    evaluateCircuitVal OVal hO param c z = 0 ∨ evaluateCircuitVal OVal hO param c z = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (evaluateCircuitVal_lt_two OVal hO param c z))

/-- `evalGatesIter` always produces a valid binary word of wire values. -/
theorem evalGatesIter_word (param z gs k : V) :
    Word (evalGatesIter OVal hO param z gs k) := by
  sig1_ind k
  case zero => simp [evalGatesIter, evalGatesConstruction, word_zero]
  case succ k ih =>
    rw [show evalGatesIter OVal hO param z gs (k + 1) =
        evalGatesIter OVal hO param z gs k ⁀' evalGateVal OVal param z (evalGatesIter OVal hO param z gs k) (znth gs k) by
      simp [evalGatesIter, evalGatesConstruction]]
    exact ih.append (evalGateVal_lt_two _ _ _ _ _)

/-- The length of `evalGatesIter OVal hO param z gs k` is `k`. -/
@[simp] theorem evalGatesIter_lh (param z gs k : V) :
    lh (evalGatesIter OVal hO param z gs k) = k := by
  sig1_ind k
  case zero => simp [evalGatesIter, evalGatesConstruction]
  case succ k ih =>
    rw [show evalGatesIter OVal hO param z gs (k + 1) =
        evalGatesIter OVal hO param z gs k ⁀' evalGateVal OVal param z (evalGatesIter OVal hO param z gs k) (znth gs k) by
      simp [evalGatesIter, evalGatesConstruction]]
    simp [(evalGatesIter_word OVal hO param z gs k).1, ih]

private theorem gate_tag5 {vc s g : V} (h : GateValidHFS vc s g)
    (t0 : gTag g ≠ 0) (t1 : gTag g ≠ 1) (t2 : gTag g ≠ 2) (t3 : gTag g ≠ 3) (t4 : gTag g ≠ 4) : gTag g = 5 := by
  rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact (t0 h).elim
  · exact (t1 h).elim
  · exact (t2 h).elim
  · exact (t3 h).elim
  · exact (t4 h).elim
  · exact h

private theorem evalGateVal_congr_oracle {O₁ O₂ : V → V → V} {p₁ p₂ z vs g : V}
    (h : gTag g = 5 → (O₁ p₁ (mapLookupHFS vs (gSources g)) = 1 ↔ O₂ p₂ (mapLookupHFS vs (gSources g)) = 1))
    (h5 : gTag g ≠ 0 → gTag g ≠ 1 → gTag g ≠ 2 → gTag g ≠ 3 → gTag g ≠ 4 → gTag g = 5) :
    evalGateVal O₁ p₁ z vs g = evalGateVal O₂ p₂ z vs g := by
  unfold evalGateVal; dsimp only
  by_cases t0 : gTag g = 0; · simp [t0]
  by_cases t1 : gTag g = 1; · simp [t0, t1]
  by_cases t2 : gTag g = 2; · simp [t0, t1, t2]
  by_cases t3 : gTag g = 3; · simp [t0, t1, t2, t3]
  by_cases t4 : gTag g = 4; · simp [t0, t1, t2, t3, t4]
  simp only [t0, t1, t2, t3, t4, ↓reduceIte, h (h5 t0 t1 t2 t3 t4)]

/-- Oracle-congruence for gate evaluation: if two `𝚺ᴬ₁` oracles agree on all words of length `< L` and every oracle gate in a valid gate table queries length `< L`, both produce identical wire-value sequences. -/
theorem evalGatesIter_congr (OVal₁ OVal₂ : V → V → V) {OValDef₁ OValDef₂ : 𝚺ᴬ₁.Semisentence 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁) (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {p₁ p₂ z gs L : V} (vc : V)
    (hwf : ∀ k < lh gs, GateValidHFS vc k (znth gs k))
    (hshort : ∀ k < lh gs, gTag (znth gs k) = 5 → lh (gSources (znth gs k)) < L)
    (hag : ∀ q : V, Word q → lh q < L → (OVal₁ p₁ q = 1 ↔ OVal₂ p₂ q = 1)) :
    ∀ k, k ≤ lh gs → evalGatesIter OVal₁ hO₁ p₁ z gs k = evalGatesIter OVal₂ hO₂ p₂ z gs k := by
  pi1_intro k
  case zero => intro _; simp [evalGatesIter, evalGatesConstruction]
  case succ k ih =>
    intro hk
    have hlt := lt_s hk
    have heq := ih (le_of_lt hlt)
    rw [show evalGatesIter OVal₁ hO₁ p₁ z gs (k + 1) =
          evalGatesIter OVal₁ hO₁ p₁ z gs k ⁀' evalGateVal OVal₁ p₁ z (evalGatesIter OVal₁ hO₁ p₁ z gs k) (znth gs k) by
          simp [evalGatesIter, evalGatesConstruction],
        show evalGatesIter OVal₂ hO₂ p₂ z gs (k + 1) =
          evalGatesIter OVal₂ hO₂ p₂ z gs k ⁀' evalGateVal OVal₂ p₂ z (evalGatesIter OVal₂ hO₂ p₂ z gs k) (znth gs k) by
          simp [evalGatesIter, evalGatesConstruction],
        heq]
    congr 1
    exact evalGateVal_congr_oracle
      (fun t5 => hag _ (mapLookupHFS_word _ _) (by rw [mapLookupHFS_lh]; exact hshort k hlt t5)) (gate_tag5 (hwf k hlt))

open scoped Classical in
/-- Arithmetized oracle-circuit satisfiability bit: `1` iff `xs` parses to a well-formed circuit `c` satisfied by some input assignment `j < 2^(program c)`, and `0` otherwise. -/
noncomputable def satBoolVal (param xs : V) : V :=
  let pc := parseCircuitHFS xs
  if pc ≠ 0 ∧ ∃ j < Exp.exp (program (pc - 1)),
      evaluateCircuitVal OVal hO param (pc - 1) (bitsHFS (program (pc - 1)) j) = 1 then
    1
  else 0

/-- `𝚺ᴬ₁` graph formula defining `satBoolVal` via bounded search over `j < 2^(program c)`. -/
def satBoolValDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “res param xs. ∃ pc c vc E,
    !parseCircuitHFSDef pc xs ∧ !subDef c pc 1 ∧ !programDef vc c ∧ !expDef E vc ∧
    ((pc ≠ 0 ∧ (∃ j < E, ∃ z, !bitsHFSDef z vc j ∧ !(evaluateCircuitValDef OValDef) 1 param c z) ∧ res = 1) ∨
     ((pc = 0 ∨ ∀ j < E, ∃ z, !bitsHFSDef z vc j ∧ !(evaluateCircuitValDef OValDef) 0 param c z) ∧ res = 0))”

/-- Evaluation correctness of `satBoolValDef`. -/
@[simp] theorem satBoolValDef_eval (res param xs : V) :
    (satBoolValDef OValDef).val.Evalb ![res, param, xs] ↔ res = satBoolVal OVal hO param xs := by
  classical
  suffices ((parseCircuitHFS xs ≠ 0 ∧
        (∃ j < Exp.exp (program (parseCircuitHFS xs - 1)),
          1 = evaluateCircuitVal OVal hO param (parseCircuitHFS xs - 1)
            (bitsHFS (program (parseCircuitHFS xs - 1)) j)) ∧ res = 1) ∨
      ((parseCircuitHFS xs = 0 ∨
        ∀ j < Exp.exp (program (parseCircuitHFS xs - 1)),
          0 = evaluateCircuitVal OVal hO param (parseCircuitHFS xs - 1)
            (bitsHFS (program (parseCircuitHFS xs - 1)) j)) ∧ res = 0)) ↔
      res = satBoolVal OVal hO param xs by
    simpa [satBoolValDef, (evaluateCircuitVal_defined OVal hO).iff] using this
  dsimp only [satBoolVal]
  set pc := parseCircuitHFS xs
  set c := pc - 1
  set vc := program c
  have h01 : ∀ j, 0 = evaluateCircuitVal OVal hO param c (bitsHFS vc j) ↔
      evaluateCircuitVal OVal hO param c (bitsHFS vc j) ≠ 1 := fun j => by
    rcases evaluateCircuitVal_dichotomy OVal hO param c (bitsHFS vc j) with h0 | h1
    · simp [h0]
    · simp [h1]
  split_ifs with hc
  · obtain ⟨hpc, j, hj, hev⟩ := hc
    have hnotall : ¬∀ j < Exp.exp vc, 0 = evaluateCircuitVal OVal hO param c (bitsHFS vc j) :=
      fun hall => zero_ne_one ((hall j hj).trans hev)
    have hex' : ∃ j < Exp.exp vc, 1 = evaluateCircuitVal OVal hO param c (bitsHFS vc j) :=
      ⟨j, hj, hev.symm⟩
    simp [hpc, hex', hnotall]
  · refine ⟨fun h => ?_, fun h => Or.inr ⟨?_, h⟩⟩
    · rcases h with ⟨hpc, ⟨j, hj, hev⟩, _⟩ | ⟨_, hres⟩
      · exact (hc ⟨hpc, j, hj, hev.symm⟩).elim
      · exact hres
    · by_cases hpc : pc = 0
      · exact Or.inl hpc
      · exact Or.inr fun j hj => (h01 j).mpr fun h1 => hc ⟨hpc, j, hj, h1⟩

/-- `𝚺ᴬ₁`-definability of `satBoolVal` via `satBoolValDef`. -/
theorem satBoolVal_defined :
    𝚺ᴬ₁-Function₂[V] (satBoolVal OVal hO) via (satBoolValDef OValDef) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact satBoolValDef_eval OVal hO _ _ _

/-- `satBoolVal` always returns a bit `< 2`. -/
theorem satBoolVal_lt_two (param xs : V) :
    satBoolVal OVal hO param xs < 2 := by
  classical
  unfold satBoolVal; dsimp only; split_ifs <;> [exact one_lt_two; exact t2]

/-- `satBoolVal` depends on `xs` only through `norm xs`. -/
@[simp] theorem satBoolVal_norm (param xs : V) :
    satBoolVal OVal hO param (norm xs) = satBoolVal OVal hO param xs := by unfold satBoolVal; rw [parseCircuitHFS_norm]

/-- Word-level characterization of `satBoolVal OVal hO param xs = 1`: `xs` parses to `c` and some binary word `z` of length `program c` satisfies `c`. -/
theorem satBoolVal_eq_one_iff (param xs : V) :
    satBoolVal OVal hO param xs = 1 ↔
      ∃ c, parseCircuitHFS xs = c + 1 ∧
        ∃ z, Word z ∧ lh z = program c ∧ evaluateCircuitVal OVal hO param c z = 1 := by
  classical
  unfold satBoolVal; dsimp only
  split_ifs with hc
  · obtain ⟨hpc, j, hj, hev⟩ := hc
    obtain ⟨c, hc_eq⟩ := (zero_or_succ (parseCircuitHFS xs)).resolve_left hpc
    rw [hc_eq, add_sub_self] at hev
    exact ⟨fun _ => ⟨c, hc_eq, bitsHFS (program c) j, bitsHFS_word _ _, bitsHFS_lh _ _, hev⟩, fun _ => rfl⟩
  · refine ⟨fun h01 => False.elim (zero_ne_one h01), ?_⟩
    rintro ⟨c, hc_eq, z, hz, hlz, hev⟩
    exact False.elim <| hc ⟨by rw [hc_eq]; simp,
      ofBitsHFS z, by rw [hc_eq, add_sub_self, ← hlz]; exact ofBitsHFS_lt_exp z,
      by rw [hc_eq, add_sub_self, ← hlz, bitsHFS_ofBitsHFS hz]; exact hev⟩

/-- Short-query congruence for `satBoolVal`: because every oracle gate in a parsed circuit `xs` queries strictly shorter than `wlen xs`, `satBoolVal` depends only on the oracle's values on words of length `< wlen xs`. -/
theorem satBoolVal_congr_short (OVal₁ OVal₂ : V → V → V) {OValDef₁ OValDef₂ : 𝚺ᴬ₁.Semisentence 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁) (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {p₁ p₂ xs : V}
    (hag : ∀ q : V, Word q → lh q < wlen xs → (OVal₁ p₁ q = 1 ↔ OVal₂ p₂ q = 1)) :
    satBoolVal OVal₁ hO₁ p₁ xs = satBoolVal OVal₂ hO₂ p₂ xs := by
  have hiff : satBoolVal OVal₁ hO₁ p₁ xs = 1 ↔ satBoolVal OVal₂ hO₂ p₂ xs = 1 := by
    rw [satBoolVal_eq_one_iff, satBoolVal_eq_one_iff]
    refine exists_congr fun c => and_congr_right fun hpc => exists_congr fun z => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    obtain ⟨hwf, _, hshort⟩ := parseCircuitHFS_spec hpc
    have heq := evalGatesIter_congr OVal₁ OVal₂ hO₁ hO₂ (z := z) (program c) hwf.2
      (fun k hk ht => (hshort k hk ht).2) hag (lh (coefficient c)) (le_refl _)
    simp [evaluateCircuitVal, evalGatesVal, heq]
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (satBoolVal_lt_two OVal₁ hO₁ p₁ xs)) with h10 | h11 <;>
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (satBoolVal_lt_two OVal₂ hO₂ p₂ xs)) with h20 | h21
  · exact h10.trans h20.symm
  · exact False.elim (zero_ne_one (h10.symm.trans (hiff.mpr h21)))
  · exact False.elim (zero_ne_one (h20.symm.trans (hiff.mp h11)))
  · exact h11.trans h21.symm

/-- Slicing the full length `lh y` of a sequence `y` from `0` returns `y` itself. -/
theorem sliceWord_self {y : V} (hy : Seq y) : sliceWord y 0 (lh y) = y := by
  apply (sliceWord_seq y 0 (lh y)).lh_ext hy (sliceWord_lh y 0 (lh y))
  intro i a b ha hb
  have hi : i < lh y := hy.lt_lh_of_mem hb
  rw [← (sliceWord_seq y 0 (lh y)).znth_eq_of_mem ha, ← hy.znth_eq_of_mem hb,
    sliceWord_znth y 0 (lh y) i hi, zero_add]

/-- Soundness of `parseUnaryAt` in terms of prefixes: if `parseUnaryAt y pos = ⟪v, nextPos⟫ + 1`, then `sliceWord y 0 nextPos = appendUnary (sliceWord y 0 pos) v`. -/
theorem parseUnaryAt_sliceWord {y : V} (_hy : Word y) {pos v nextPos : V}
    (h : parseUnaryAt y pos = ⟪v, nextPos⟫ + 1) :
    nextPos ≤ lh y ∧ sliceWord y 0 nextPos = appendUnary (sliceWord y 0 pos) v := by
  have hr := (parseUnaryAt_eq_some_iff y pos v nextPos).mp h
  have hnext : nextPos ≤ lh y := lt_succ_iff_le.mp (hr.2.2.2 ▸ add_lt_add_left hr.1 1)
  refine ⟨hnext, ?_⟩
  have hs0 := sliceWord_seq y 0 pos
  have hs1 := sliceWord_seq y 0 nextPos
  have hs2 := appendUnary_seq hs0 v
  have hlen : lh (sliceWord y 0 nextPos) = lh (appendUnary (sliceWord y 0 pos) v) := by
    rw [sliceWord_lh, appendUnary_lh hs0, sliceWord_lh, hr.2.2.2]
  apply hs1.lh_ext hs2 hlen
  intro i a b ha hb
  have hi : i < nextPos := by simpa [sliceWord_lh] using hs1.lt_lh_of_mem ha
  rw [← hs1.znth_eq_of_mem ha, ← hs2.znth_eq_of_mem hb, sliceWord_znth y 0 nextPos i hi, zero_add]
  by_cases hip : i < pos
  · rw [appendUnary_znth_old hs0 v (by simpa [sliceWord_lh] using hip),
      sliceWord_znth y 0 pos i hip, zero_add]
  · obtain ⟨k, rfl⟩ := le_iff_exists_add.mp (not_lt.mp hip)
    have hk_le : k ≤ v := lt_succ_iff_le.mp (lt_of_add_lt_add_left' (by rw [hr.2.2.2, add_assoc] at hi; exact hi))
    rcases lt_or_eq_of_le hk_le with hlt | rfl
    · rw [hr.2.2.1 k hlt]
      have h1 := appendUnary_znth_ones hs0 v hlt
      rw [sliceWord_lh] at h1; exact h1.symm
    · rw [hr.2.1]
      have h0 := appendUnary_znth_zero hs0 k
      rw [sliceWord_lh] at h0; exact h0.symm

/-- Primitive-recursion blueprint appending the unary encodings of the first `k` elements of sequence `is` onto `s`. -/
def encodeFieldsBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z s is. z = s”
  succ := .mkSigma “w z k s is. ∃ idx, !znthDef idx is k ∧ !appendUnaryDef w z idx”

/-- Model-level `PR.Construction` realizing `encodeFieldsBlueprint` in `V`. -/
noncomputable def encodeFieldsConstruction : PR.Construction V encodeFieldsBlueprint where
  zero := fun p => p 0
  succ := fun p k z => appendUnary z (znth (p 1) k)
  zero_defined := .mk fun _ => by simp [encodeFieldsBlueprint]
  succ_defined := .mk fun _ => by simp [encodeFieldsBlueprint]

/-- Appends the unary codes of entries `0 .. k-1` of `is` onto binary word `s`. -/
noncomputable def encodeFieldsFrom (s is k : V) : V := encodeFieldsConstruction.result ![s, is] k
/-- `𝚺ᴬ₁` graph formula defining `(k, s, is) ↦ encodeFieldsFrom s is k`. -/
def encodeFieldsIterDef : 𝚺ᴬ₁.Semisentence 4 := encodeFieldsBlueprint.resultDef
instance encodeFieldsIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k s is => encodeFieldsFrom s is k) via encodeFieldsIterDef :=
  .mk fun _ => by simp [encodeFieldsIterDef, encodeFieldsConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `encodeFieldsFrom` in argument order `(s, is, k)`. -/
def encodeFieldsFromDef : 𝚺ᴬ₁.Semisentence 4 := encodeFieldsIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance encodeFieldsFrom_defined : 𝚺ᴬ₁-Function₃[V] encodeFieldsFrom via encodeFieldsFromDef :=
  .mk fun _ => by simp [encodeFieldsFromDef]
instance encodeFieldsFrom_definable : 𝚺ᴬ₁-Function₃[V] encodeFieldsFrom := encodeFieldsFrom_defined.to_definable

/-- Encoding zero fields leaves `s` unchanged. -/
@[simp] theorem encodeFieldsFrom_zero (s is : V) : encodeFieldsFrom s is 0 = s := by simp [encodeFieldsFrom, encodeFieldsConstruction]
/-- Recursive step of `encodeFieldsFrom`: appends the unary code of `znth is k`. -/
@[simp] theorem encodeFieldsFrom_succ (s is k : V) :
    encodeFieldsFrom s is (k + 1) = appendUnary (encodeFieldsFrom s is k) (znth is k) := by simp [encodeFieldsFrom, encodeFieldsConstruction]

/-- `encodeFieldsFrom` preserves the `Word` invariant. -/
theorem encodeFieldsFrom_word {s : V} (hs : Word s) (is k : V) : Word (encodeFieldsFrom s is k) := by
  sig1_ind k
  case zero => simpa using hs
  case succ k ih => rw [encodeFieldsFrom_succ]; exact appendUnary_word ih _

/-- Prefix monotonicity of `encodeFieldsFrom`: encoding `k ≤ m` fields yields a prefix of encoding `m` fields. -/
theorem encodeFieldsFrom_mono {s : V} (hs : Word s) (is : V) :
    ∀ m k, k ≤ m → lh (encodeFieldsFrom s is k) ≤ lh (encodeFieldsFrom s is m) ∧
      ∀ i < lh (encodeFieldsFrom s is k), znth (encodeFieldsFrom s is m) i = znth (encodeFieldsFrom s is k) i := by
  pi1_intro m
  case zero =>
    intro k hk
    obtain rfl : k = 0 := le_antisymm hk (z0 k)
    exact ⟨le_refl _, fun _ _ => rfl⟩
  case succ m ih =>
    intro k hk
    rcases le_iff_lt_or_eq.mp hk with hlt | rfl
    · obtain ⟨hle, hpre⟩ := ih k (lt_succ_iff_le.mp hlt)
      have hm := (encodeFieldsFrom_word hs is m).1
      rw [encodeFieldsFrom_succ]
      refine ⟨le_trans hle (by rw [appendUnary_lh hm]; exact le_add2), fun i hi => ?_⟩
      rw [appendUnary_znth_old hm _ (lt_of_lt_of_le hi hle), hpre i hi]
    · exact ⟨le_refl _, fun _ _ => rfl⟩

/-- Extensionality of `encodeFieldsFrom` in the first `k` entries of `is`. -/
theorem encodeFieldsFrom_congr (s : V) {is₁ is₂ : V} :
    ∀ k, (∀ m < k, znth is₁ m = znth is₂ m) → encodeFieldsFrom s is₁ k = encodeFieldsFrom s is₂ k := by
  pi1_intro k
  case zero => intro _; simp
  case succ k ih =>
    intro h
    rw [encodeFieldsFrom_succ, encodeFieldsFrom_succ,
      ih (fun m hm => h m (lt_trans hm (lt_add_one k))), h k (lt_add_one k)]

/-- Round-trip prefix lemma: `parseFieldsAt` recovers `sliceWord is 0 k` and the exact end offset from any word whose prefix matches `encodeFieldsFrom s is n`. -/
theorem parseFieldsAt_prefix {s : V} (hs : Word s) (is n : V) {w : V}
    (hlen : lh (encodeFieldsFrom s is n) ≤ lh w)
    (hpre : ∀ i < lh (encodeFieldsFrom s is n), znth w i = znth (encodeFieldsFrom s is n) i) :
    ∀ k, k ≤ n → parseFieldsAt w (lh s) k = ⟪sliceWord is 0 k, lh (encodeFieldsFrom s is k)⟫ + 1 := by
  pi1_intro k
  case zero => intro _; simp
  case succ k ih =>
    intro hk
    have hk_le : k ≤ n := le_of_lt (lt_s hk)
    have ihk := ih hk_le
    obtain ⟨hm_le, hm_pre⟩ := encodeFieldsFrom_mono hs is n (k + 1) hk
    have hfk := encodeFieldsFrom_word hs is k
    have hs1 : encodeFieldsFrom s is (k + 1) = appendUnary (encodeFieldsFrom s is k) (znth is k) :=
      encodeFieldsFrom_succ s is k
    have hp_s1 : ∀ i < lh (encodeFieldsFrom s is (k + 1)), znth w i = znth (encodeFieldsFrom s is (k + 1)) i :=
      fun i hi => (hpre i (lt_of_lt_of_le hi hm_le)).trans (hm_pre i hi)
    rw [hs1] at hm_le hp_s1
    have hu : parseUnaryAt w (lh (encodeFieldsFrom s is k)) =
        ⟪znth is k, lh (encodeFieldsFrom s is (k + 1))⟫ + 1 := by
      simpa [hs1, appendUnary_lh hfk.1] using parseUnaryAt_prefix hfk.1 (znth is k) (le_trans hm_le hlen) hp_s1
    rw [parseFieldsAt_succ, ihk]
    simp [parseFieldsStep, hu, sliceWord_succ]

/-- Soundness of `parseFieldsAt`: any successful parse of `n` fields implies the consumed slice of `y` equals `encodeFieldsFrom` of the parsed sequence. -/
theorem parseFieldsAt_sound {y pos : V} (hy : Word y) (hpos : pos ≤ lh y) :
    ∀ n r, parseFieldsAt y pos n = r + 1 →
      Seq (π₁ r) ∧ lh (π₁ r) = n ∧ π₂ r ≤ lh y ∧
      sliceWord y 0 (π₂ r) = encodeFieldsFrom (sliceWord y 0 pos) (π₁ r) n := by
  pi1_intro n
  case zero =>
    intro r hr
    rw [parseFieldsAt_zero] at hr
    have heq : ⟪0, pos⟫ = r := add_right_cancel hr
    subst heq; simp [sequence_zero, hpos]
  case succ n ih =>
    intro r hr
    obtain ⟨r0, u0, hr0, hu0, rfl⟩ := parseStep_some (f := parseUnaryAt y) (by simpa only [parseFieldsAt_succ, parseFieldsStep] using hr)
    obtain ⟨hseq, hlh, _, hsl⟩ := ih r0 hr0
    obtain ⟨hnext, husl⟩ := parseUnaryAt_sliceWord hy (v := π₁ u0) (nextPos := π₂ u0) (by simpa using hu0)
    simp only [pi₁_pair, pi₂_pair]
    refine ⟨hseq.seqCons _, by simp [hseq, hlh], hnext, ?_⟩
    rw [husl, hsl, encodeFieldsFrom_succ,
      encodeFieldsFrom_congr _ n (fun m hm => (znth_append_old hseq (hlh.symm ▸ hm) (π₁ u0)).symm),
      show znth (π₁ r0 ⁀' π₁ u0) n = π₁ u0 by simpa [hlh] using znth_append_last hseq (π₁ u0)]

/-- Constructs the 3-bit HFS word `[b0, b1, b2]`. -/
noncomputable def mkBits3 (b0 b1 b2 : V) : V := (((0 : V) ⁀' b0) ⁀' b1) ⁀' b2
/-- `𝚺ᴬ₁` graph formula defining `mkBits3`. -/
def mkBits3Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “w b0 b1 b2. ∃ s1 s2, !seqConsDef s1 0 b0 ∧ !seqConsDef s2 s1 b1 ∧ !seqConsDef w s2 b2”
/-- Evaluation correctness of `mkBits3Def`. -/
@[simp] theorem mkBits3Def_eval (w b0 b1 b2 : V) :
    mkBits3Def.val.Evalb ![w, b0, b1, b2] ↔ w = mkBits3 b0 b1 b2 := by simp [mkBits3Def, mkBits3]
instance mkBits3_defined : 𝚺ᴬ₁-Function₃[V] mkBits3 via mkBits3Def := def3 mkBits3Def_eval
instance mkBits3_definable : 𝚺ᴬ₁-Function₃[V] mkBits3 := mkBits3_defined.to_definable

/-- `mkBits3 b0 b1 b2` is a binary word whenever `b0, b1, b2 < 2`. -/
theorem mkBits3_word {b0 b1 b2 : V} (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) : Word (mkBits3 b0 b1 b2) :=
  ((word_zero.append h0).append h1).append h2

/-- The length of `mkBits3 b0 b1 b2` is `3`. -/
theorem mkBits3_lh (b0 b1 b2 : V) : lh (mkBits3 b0 b1 b2) = 3 := by
  have s1 : Seq ((0 : V) ⁀' b0) := sequence_zero.seqCons b0
  have s2 : Seq (((0 : V) ⁀' b0) ⁀' b1) := s1.seqCons b1
  rw [mkBits3, s2.lh_seqCons, s1.lh_seqCons, sequence_zero.lh_seqCons,
    PNP.ArithmeticTapeWords.hfs_length_zero, zero_add, one_add_one_eq_two, two_add_one_eq_three]

/-- Indices `0, 1, 2` of `mkBits3 b0 b1 b2` are `b0, b1, b2`. -/
theorem mkBits3_znth (b0 b1 b2 : V) :
    znth (mkBits3 b0 b1 b2) 0 = b0 ∧ znth (mkBits3 b0 b1 b2) 1 = b1 ∧ znth (mkBits3 b0 b1 b2) 2 = b2 := by
  have s1 : Seq ((0 : V) ⁀' b0) := sequence_zero.seqCons b0
  have s2 : Seq (((0 : V) ⁀' b0) ⁀' b1) := s1.seqCons b1
  have l1 : lh ((0 : V) ⁀' b0) = 1 := by simp [sequence_zero.lh_seqCons]
  have l2 : lh (((0 : V) ⁀' b0) ⁀' b1) = 2 := by rw [s1.lh_seqCons, l1, one_add_one_eq_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [mkBits3, znth_append_old s2 (by rw [l2]; exact t2),
      znth_append_old s1 (by rw [l1]; exact Arithmetic.zero_lt_one)]
    simpa using znth_append_last (V := V) sequence_zero b0
  · rw [mkBits3, znth_append_old s2 (by rw [l2]; exact one_lt_two)]
    simpa [l1] using znth_append_last s1 b1
  · simpa [mkBits3, l2] using znth_append_last s2 b2

/-- Combined word, length, and entry specification for appending `mkBits3 b0 b1 b2` onto a binary word `s`. -/
theorem concatWord_mkBits3_spec {s b0 b1 b2 : V} (hs : Word s) (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) :
    Word (concatWord s (mkBits3 b0 b1 b2)) ∧
    lh (concatWord s (mkBits3 b0 b1 b2)) = lh s + 3 ∧
    (∀ i < lh s, znth (concatWord s (mkBits3 b0 b1 b2)) i = znth s i) ∧
    znth (concatWord s (mkBits3 b0 b1 b2)) (lh s) = b0 ∧
    znth (concatWord s (mkBits3 b0 b1 b2)) (lh s + 1) = b1 ∧
    znth (concatWord s (mkBits3 b0 b1 b2)) (lh s + 2) = b2 := by
  have hm := mkBits3_word h0 h1 h2
  have hlenm : wlen (mkBits3 b0 b1 b2) = 3 := by
    rw [length_of_word hm, mkBits3_lh]
  have hlens : wlen s = lh s := length_of_word hs
  obtain ⟨z0, z1, z2⟩ := mkBits3_znth b0 b1 b2
  refine ⟨concatWord_word _ _, by rw [concatWord_lh, hlens, hlenm],
    fun i hi => by rw [concatWord_znth_left s _ (hlens.symm ▸ hi), norm_of_word hs], ?_, ?_, ?_⟩
  · simpa [hlens, norm_of_word hm, z0] using
      concatWord_znth_right s (mkBits3 b0 b1 b2) (j := 0) (by rw [hlenm]; norm_num)
  · simpa [hlens, norm_of_word hm, z1] using
      concatWord_znth_right s (mkBits3 b0 b1 b2) (j := 1) (by rw [hlenm]; norm_num)
  · simpa [hlens, norm_of_word hm, z2] using
      concatWord_znth_right s (mkBits3 b0 b1 b2) (j := 2) (by rw [hlenm]; norm_num)

/-- Advancing `sliceWord y 0` by `3` bits equals concatenating `mkBits3` of those three bits. -/
theorem sliceWord_step3 {y pos : V} (hy : Word y) (hpos : pos + 3 ≤ lh y) :
    sliceWord y 0 (pos + 3) =
      concatWord (sliceWord y 0 pos) (mkBits3 (znth y pos) (znth y (pos + 1)) (znth y (pos + 2))) := by
  have hp_le : pos ≤ lh y := le_trans le_self_add hpos
  have hw0 : Word (sliceWord y 0 pos) := sliceWord_word hy (by simpa using hp_le)
  have hb0 : znth y pos < 2 := hy.2 pos (lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) hpos)
  have h31 : pos + 3 = (pos + 1) + 2 := by
    rw [add_assoc, ← two_add_one_eq_three, add_comm 2 1]
  have h32 : pos + 3 = (pos + 2) + 1 := by
    rw [add_assoc, ← two_add_one_eq_three]
  have hb1 : znth y (pos + 1) < 2 :=
    hy.2 (pos + 1) (lt_of_lt_of_le (h31 ▸ lt_add_of_pos_right _ t2) hpos)
  have hb2 : znth y (pos + 2) < 2 :=
    hy.2 (pos + 2) (lt_of_lt_of_le (h32 ▸ lt_add_one _) hpos)
  obtain ⟨hwc, hlc, hold, hz0, hz1, hz2⟩ := concatWord_mkBits3_spec hw0 hb0 hb1 hb2
  have hs1 := sliceWord_seq y 0 (pos + 3)
  apply hs1.lh_ext hwc.1 (by rw [sliceWord_lh, hlc, sliceWord_lh])
  intro i a b ha hb
  have hi : i < pos + 3 := by simpa [sliceWord_lh] using hs1.lt_lh_of_mem ha
  rw [← hs1.znth_eq_of_mem ha, ← hwc.1.znth_eq_of_mem hb, sliceWord_znth y 0 (pos + 3) i hi, zero_add]
  by_cases hip : i < pos
  · rw [hold i (by simpa [sliceWord_lh] using hip), sliceWord_znth y 0 pos i hip, zero_add]
  · obtain ⟨k, rfl⟩ := le_iff_exists_add.mp (not_lt.mp hip)
    have hk : k < 3 := lt_of_add_lt_add_left' hi
    rw [sliceWord_lh] at hz0 hz1 hz2
    rcases zero_or_succ k with rfl | ⟨k1, rfl⟩
    · simpa using hz0.symm
    · rcases zero_or_succ k1 with rfl | ⟨k2, rfl⟩
      · simpa using hz1.symm
      · have hk2_lt : 2 + k2 < 2 + 1 := by
          rw [← two_add_one_eq_three] at hk
          simpa [← one_add_one_eq_two, add_assoc, add_comm, add_left_comm] using hk
        have hk2_lt1 : k2 < 0 + 1 := by simpa using lt_of_add_lt_add_left' hk2_lt
        have hk2 : k2 = 0 := le_antisymm (lt_succ_iff_le.mp hk2_lt1) (z0 k2)
        subst hk2
        simpa [← one_add_one_eq_two, add_assoc] using hz2.symm

/-- Maps gate tag `t ∈ {0..5}` to its 3-bit opcode word (`000` through `101`). -/
noncomputable def tag3HFS (t : V) : V :=
  if t = 0 then mkBits3 0 0 0
  else if t = 1 then mkBits3 0 0 1
  else if t = 2 then mkBits3 0 1 0
  else if t = 3 then mkBits3 0 1 1
  else if t = 4 then mkBits3 1 0 0
  else mkBits3 1 0 1

/-- `𝚺ᴬ₁` graph formula defining `tag3HFS`. -/
def tag3HFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w t. (t = 0 ∧ !mkBits3Def w 0 0 0) ∨
    (t ≠ 0 ∧ t = 1 ∧ !mkBits3Def w 0 0 1) ∨
    (t ≠ 0 ∧ t ≠ 1 ∧ t = 2 ∧ !mkBits3Def w 0 1 0) ∨
    (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t = 3 ∧ !mkBits3Def w 0 1 1) ∨
    (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t = 4 ∧ !mkBits3Def w 1 0 0) ∨
    (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ !mkBits3Def w 1 0 1)”

/-- Evaluation correctness of `tag3HFSDef`. -/
@[simp] theorem tag3HFSDef_eval (w t : V) :
    tag3HFSDef.val.Evalb ![w, t] ↔ w = tag3HFS t := by
  simp [tag3HFSDef, tag3HFS, numeral_eq_natCast]
  by_cases h0 : t = 0; · simp [h0]
  by_cases h1 : t = 1; · simp [h1]
  by_cases h2 : t = 2; · simp [h2]
  by_cases h3 : t = 3; · simp [h3]
  by_cases h4 : t = 4 <;> simp [h0, h1, h2, h3, h4]

instance tag3HFS_defined : 𝚺ᴬ₁-Function₁[V] tag3HFS via tag3HFSDef := def1 tag3HFSDef_eval
instance tag3HFS_definable : 𝚺ᴬ₁-Function₁[V] tag3HFS := tag3HFS_defined.to_definable

/-- `tag3HFS t` is always a valid binary word. -/
theorem tag3HFS_word (t : V) : Word (tag3HFS t) := by
  unfold tag3HFS
  split_ifs <;> exact mkBits3_word (by norm_num) (by norm_num) (by norm_num)

/-- The length of `tag3HFS t` is always `3`. -/
@[simp] theorem tag3HFS_lh (t : V) : lh (tag3HFS t) = 3 := by unfold tag3HFS; split_ifs <;> exact mkBits3_lh _ _ _

/-- Appends the canonical binary encoding of packed gate `g` onto binary word `s`. -/
noncomputable def encodeGateFrom (s g : V) : V :=
  let tg := gTag g
  let s3 := concatWord s (tag3HFS tg)
  if tg = 0 ∨ tg = 1 then s3
  else if tg = 2 ∨ tg = 3 then appendUnary s3 (gIdx1 g)
  else if tg = 4 then appendUnary (appendUnary s3 (gIdx1 g)) (gIdx2 g)
  else encodeFieldsFrom (appendUnary s3 (lh (gSources g))) (gSources g) (lh (gSources g))

/-- `𝚺ᴬ₁` graph formula defining `encodeGateFrom`. -/
def encodeGateFromDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w s g. ∃ tg i1 j2 is lis t3 s3 u1 u2 us,
    !programDef tg g ∧ !coefficientDef i1 g ∧ !gIdx2Def j2 g ∧ !gSourcesDef is g ∧ !lhDef lis is ∧
    !tag3HFSDef t3 tg ∧ !concatWordDef s3 s t3 ∧ !appendUnaryDef u1 s3 i1 ∧
    !appendUnaryDef u2 u1 j2 ∧ !appendUnaryDef us s3 lis ∧
    (((tg = 0 ∨ tg = 1) ∧ w = s3) ∨
     (¬(tg = 0 ∨ tg = 1) ∧ (tg = 2 ∨ tg = 3) ∧ w = u1) ∨
     (¬(tg = 0 ∨ tg = 1) ∧ ¬(tg = 2 ∨ tg = 3) ∧ tg = 4 ∧ w = u2) ∨
     (¬(tg = 0 ∨ tg = 1) ∧ ¬(tg = 2 ∨ tg = 3) ∧ tg ≠ 4 ∧ !encodeFieldsFromDef w us is lis))”

/-- Evaluation correctness of `encodeGateFromDef`. -/
@[simp] theorem encodeGateFromDef_eval (w s g : V) :
    encodeGateFromDef.val.Evalb ![w, s, g] ↔ w = encodeGateFrom s g := by
  rw [encodeGateFromDef]; eval_sigma; unfold encodeGateFrom gTag gIdx1; dsimp only
  exact ⟨by unfold_ex_bwd; exact ite4_branch.mp (by assumption), by intro hr; intro_ex_eqs; exact ite4_branch.mpr hr⟩

instance encodeGateFrom_defined : 𝚺ᴬ₁-Function₂[V] encodeGateFrom via encodeGateFromDef := def2 encodeGateFromDef_eval
instance encodeGateFrom_definable : 𝚺ᴬ₁-Function₂[V] encodeGateFrom := encodeGateFrom_defined.to_definable

/-- `encodeGateFrom` preserves the `Word` invariant. -/
theorem encodeGateFrom_word {s : V} (_hs : Word s) (g : V) : Word (encodeGateFrom s g) := by
  unfold encodeGateFrom; dsimp only
  have hs3 : Word (concatWord s (tag3HFS (gTag g))) := concatWord_word _ _
  split_ifs
  · exact hs3
  · exact appendUnary_word hs3 _
  · exact appendUnary_word (appendUnary_word hs3 _) _
  · exact encodeFieldsFrom_word (appendUnary_word hs3 _) _ _

/-- Prefix preservation of `encodeGateFrom`: `s` is a prefix of `encodeGateFrom s g`. -/
theorem encodeGateFrom_prefix {s : V} (hs : Word s) (g : V) :
    lh s ≤ lh (encodeGateFrom s g) ∧ ∀ i < lh s, znth (encodeGateFrom s g) i = znth s i := by
  have hs3 : Word (concatWord s (tag3HFS (gTag g))) := concatWord_word _ _
  have hl3 : lh s ≤ lh (concatWord s (tag3HFS (gTag g))) := by
    rw [concatWord_lh, length_of_word hs]; exact le_self_add
  have hp3 : ∀ i < lh s, znth (concatWord s (tag3HFS (gTag g))) i = znth s i := fun i hi => by
    rw [concatWord_znth_left _ _ (by rwa [length_of_word hs]), norm_of_word hs]
  unfold encodeGateFrom; dsimp only
  split_ifs
  · exact ⟨hl3, hp3⟩
  · exact ⟨le_trans hl3 (by rw [appendUnary_lh hs3.1]; exact le_add2),
      fun i hi => (appendUnary_znth_old hs3.1 _ (lt_of_lt_of_le hi hl3)).trans (hp3 i hi)⟩
  · have hu1 := appendUnary_word hs3 (gIdx1 g)
    have hlu1 : lh (concatWord s (tag3HFS (gTag g))) ≤ lh (appendUnary (concatWord s (tag3HFS (gTag g))) (gIdx1 g)) := by
      rw [appendUnary_lh hs3.1]; exact le_add2
    exact ⟨le_trans hl3 (le_trans hlu1 (by rw [appendUnary_lh hu1.1]; exact le_add2)),
      fun i hi => (appendUnary_znth_old hu1.1 _ (lt_of_lt_of_le hi (le_trans hl3 hlu1))).trans
        ((appendUnary_znth_old hs3.1 _ (lt_of_lt_of_le hi hl3)).trans (hp3 i hi))⟩
  · have hu1 := appendUnary_word hs3 (lh (gSources g))
    have hlu1 : lh (concatWord s (tag3HFS (gTag g))) ≤ lh (appendUnary (concatWord s (tag3HFS (gTag g))) (lh (gSources g))) := by
      rw [appendUnary_lh hs3.1]; exact le_add2
    obtain ⟨hm_le, hm_pre⟩ := encodeFieldsFrom_mono hu1 (gSources g) (lh (gSources g)) 0 (z0 _)
    rw [encodeFieldsFrom_zero] at hm_le hm_pre
    exact ⟨le_trans hl3 (le_trans hlu1 hm_le), fun i hi =>
      (hm_pre i (lt_of_lt_of_le hi (le_trans hl3 hlu1))).trans
        ((appendUnary_znth_old hs3.1 _ (lt_of_lt_of_le hi hl3)).trans (hp3 i hi))⟩

/-- Canonicality predicate on a packed gate `g`, requiring unused payload slots to be `0` and oracle-gate source lists to satisfy `Seq`. -/
def CanonicalGateHFS (g : V) : Prop :=
  g = packGate 0 0 0 0 ∨ g = packGate 1 0 0 0 ∨
  (gTag g = 2 ∧ g = packGate 2 (gIdx1 g) 0 0) ∨
  (gTag g = 3 ∧ g = packGate 3 (gIdx1 g) 0 0) ∨
  (gTag g = 4 ∧ g = packGate 4 (gIdx1 g) (gIdx2 g) 0) ∨
  (gTag g = 5 ∧ Seq (gSources g) ∧ g = packGate 5 0 0 (gSources g))

/-- Round-trip prefix lemma: `parseGateAt` recovers any canonical gate `g` and its exact end offset from a word agreeing with `encodeGateFrom s g`. -/
theorem parseGateAt_prefix {s g : V} (hs : Word s) (hcan : CanonicalGateHFS g) {w : V}
    (hlen : lh (encodeGateFrom s g) ≤ lh w)
    (hpre : ∀ i < lh (encodeGateFrom s g), znth w i = znth (encodeGateFrom s g) i) :
    parseGateAt w (lh s) = ⟪g, lh (encodeGateFrom s g)⟫ + 1 := by
  have htag3 : ∀ b0 b1 b2, b0 < 2 → b1 < 2 → b2 < 2 →
      lh (concatWord s (mkBits3 b0 b1 b2)) ≤ lh w →
      (∀ i < lh (concatWord s (mkBits3 b0 b1 b2)), znth w i = znth (concatWord s (mkBits3 b0 b1 b2)) i) →
      lh s + 3 < lh w + 1 ∧ znth w (lh s) = b0 ∧ znth w (lh s + 1) = b1 ∧ znth w (lh s + 2) = b2 := by
    intro b0 b1 b2 hb0 hb1 hb2 hl3 hp3
    obtain ⟨_, hlc, _, z0, z1, z2⟩ := concatWord_mkBits3_spec hs hb0 hb1 hb2
    have hlt3 : lh s + 3 ≤ lh w := hlc ▸ hl3
    refine ⟨lt_succ_iff_le.mpr hlt3, ?_, ?_, ?_⟩
    · rw [hp3 (lh s) (by rw [hlc]; exact lt_add_of_pos_right _ (by norm_num)), z0]
    · rw [hp3 (lh s + 1) (by rw [hlc, show lh s + 3 = (lh s + 1) + 2 by rw [add_assoc]; norm_num]; exact lt_add_of_pos_right _ t2), z1]
    · rw [hp3 (lh s + 2) (by rw [hlc, show lh s + 3 = (lh s + 2) + 1 by rw [add_assoc]; norm_num]; exact lt_add_one _), z2]
  have hconst : ∀ {t b2 gt : V}, b2 < 2 → encodeGateFrom s (packGate t 0 0 0) = concatWord s (mkBits3 0 0 b2) →
      (lh s + 3 < lh w + 1 ∧ znth w (lh s) = 0 ∧ znth w (lh s + 1) = 0 ∧ znth w (lh s + 2) = b2 → gateTagAt w (lh s) = gt) →
      (gateTagAt w (lh s) = gt → parseGateAt w (lh s) = ⟪packGate t 0 0 0, lh s + 3⟫ + 1) →
      lh (encodeGateFrom s (packGate t 0 0 0)) ≤ lh w → (∀ i < lh (encodeGateFrom s (packGate t 0 0 0)), znth w i = znth (encodeGateFrom s (packGate t 0 0 0)) i) →
      parseGateAt w (lh s) = ⟪packGate t 0 0 0, lh (encodeGateFrom s (packGate t 0 0 0))⟫ + 1 := by
    intro t b2 gt hb2 henc hgt hpg hl hp
    rw [hpg (hgt (htag3 0 0 b2 t2 t2 hb2 (henc ▸ hl) (henc ▸ hp))), henc, (concatWord_mkBits3_spec hs t2 t2 hb2).2.1]
  have hunary : ∀ {t b2 gt i1 : V}, b2 < 2 → encodeGateFrom s (packGate t i1 0 0) = appendUnary (concatWord s (mkBits3 0 1 b2)) i1 →
      (lh s + 3 < lh w + 1 ∧ znth w (lh s) = 0 ∧ znth w (lh s + 1) = 1 ∧ znth w (lh s + 2) = b2 → gateTagAt w (lh s) = gt) →
      (gateTagAt w (lh s) = gt → parseUnaryAt w (lh s + 3) = ⟪i1, lh (appendUnary (concatWord s (mkBits3 0 1 b2)) i1)⟫ + 1 →
        parseGateAt w (lh s) = ⟪packGate t i1 0 0, lh (appendUnary (concatWord s (mkBits3 0 1 b2)) i1)⟫ + 1) →
      lh (encodeGateFrom s (packGate t i1 0 0)) ≤ lh w → (∀ i < lh (encodeGateFrom s (packGate t i1 0 0)), znth w i = znth (encodeGateFrom s (packGate t i1 0 0)) i) →
      parseGateAt w (lh s) = ⟪packGate t i1 0 0, lh (encodeGateFrom s (packGate t i1 0 0))⟫ + 1 := by
    intro t b2 gt i1 hb2 henc hgt hpg hl hp
    set s3 := concatWord s (mkBits3 0 1 b2); have hs3 := concatWord_mkBits3_spec hs t2 one_lt_two hb2
    have hl3 : lh s3 ≤ lh (appendUnary s3 i1) := by rw [appendUnary_lh hs3.1.1]; exact le_add2
    have hgt' := hgt (htag3 0 1 b2 t2 one_lt_two hb2 (le_trans hl3 (henc ▸ hl))
      (fun i hi => (hp i (henc ▸ lt_of_lt_of_le hi hl3)).trans (by rw [henc]; exact appendUnary_znth_old hs3.1.1 i1 hi)))
    have hu1 : parseUnaryAt w (lh s + 3) = ⟪i1, lh (appendUnary s3 i1)⟫ + 1 := by
      simpa [s3, hs3.2.1, appendUnary_lh hs3.1.1] using parseUnaryAt_prefix hs3.1.1 i1 (henc ▸ hl) (henc ▸ hp)
    rw [henc]; exact hpg hgt' hu1
  rcases hcan with rfl | rfl | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hseq, hg⟩
  · exact hconst (gt := 1) t2 (by simp [encodeGateFrom, tag3HFS]) (fun h => by simp [gateTagAt, h.1, h.2.1, h.2.2.1, h.2.2.2]) (fun h => by simp [parseGateAt, h]) hlen hpre
  · exact hconst (gt := 2) one_lt_two (by simp [encodeGateFrom, tag3HFS]) (fun h => by simp [gateTagAt, h.1, h.2.1, h.2.2.1, h.2.2.2]) (fun h => by simp [parseGateAt, h]) hlen hpre
  · rw [hg] at hlen hpre ⊢; exact hunary (gt := 3) t2 (by simp [encodeGateFrom, tag3HFS]) (fun h => by simp [gateTagAt, h.1, h.2.1, h.2.2.1, h.2.2.2]) (fun h hu => by simp [parseGateAt, h, hu]) hlen hpre
  · rw [hg] at hlen hpre ⊢; exact hunary (gt := 4) one_lt_two (by simp [encodeGateFrom, tag3HFS]) (fun h => by simp [gateTagAt, h.1, h.2.1, h.2.2.1, h.2.2.2]) (fun h hu => by simp [parseGateAt, h, hu]) hlen hpre
  · rw [hg] at hlen hpre ⊢
    set i1 := gIdx1 g; set j2 := gIdx2 g
    set s3 := concatWord s (mkBits3 1 0 0)
    set u1 := appendUnary s3 i1
    have hs3_spec := concatWord_mkBits3_spec hs one_lt_two t2 t2
    have hu1_w : Word u1 := appendUnary_word hs3_spec.1 i1
    have henc : encodeGateFrom s (packGate 4 i1 j2 0) = appendUnary u1 j2 := by
      simp [encodeGateFrom, tag3HFS, s3, u1]
    have hlu1 : lh u1 ≤ lh (appendUnary u1 j2) := by
      rw [appendUnary_lh hu1_w.1]; exact le_add2
    have hl3 : lh s3 ≤ lh u1 := by
      rw [appendUnary_lh hs3_spec.1.1]; exact le_add2
    have hp_u1 : ∀ i < lh u1, znth w i = znth u1 i := fun i hi =>
      (hpre i (henc ▸ lt_of_lt_of_le hi hlu1)).trans (by rw [henc]; exact appendUnary_znth_old hu1_w.1 j2 hi)
    obtain ⟨hlt, z0, z1, z2⟩ := htag3 1 0 0 one_lt_two t2 t2
      (le_trans hl3 (le_trans hlu1 (henc ▸ hlen)))
      (fun i hi => (hp_u1 i (lt_of_lt_of_le hi hl3)).trans (appendUnary_znth_old hs3_spec.1.1 i1 hi))
    have hgt : gateTagAt w (lh s) = 5 := by simp [gateTagAt, hlt, z0, z1, z2]
    have hp1 : parseUnaryAt w (lh s + 3) = ⟪i1, lh u1⟫ + 1 := by
      simpa [s3, u1, hs3_spec.2.1, appendUnary_lh hs3_spec.1.1] using
        parseUnaryAt_prefix hs3_spec.1.1 i1 (le_trans hlu1 (henc ▸ hlen)) hp_u1
    have hp2 : parseUnaryAt w (lh u1) = ⟪j2, lh (appendUnary u1 j2)⟫ + 1 := by
      simpa [s3, u1, appendUnary_lh hu1_w.1] using parseUnaryAt_prefix hu1_w.1 j2 (henc ▸ hlen) (henc ▸ hpre)
    simp [parseGateAt, hgt, hp1, hp2, henc]
  · rw [hg] at hlen hpre ⊢
    set is := gSources g
    set s3 := concatWord s (mkBits3 1 0 1)
    set u1 := appendUnary s3 (lh is)
    have hs3_spec := concatWord_mkBits3_spec hs one_lt_two t2 one_lt_two
    have hu1_w : Word u1 := appendUnary_word hs3_spec.1 (lh is)
    have henc : encodeGateFrom s (packGate 5 0 0 is) = encodeFieldsFrom u1 is (lh is) := by
      simp [encodeGateFrom, tag3HFS, s3, u1]
    obtain ⟨hm_le, hm_pre⟩ := encodeFieldsFrom_mono hu1_w is (lh is) 0 (z0 _)
    rw [encodeFieldsFrom_zero] at hm_le hm_pre
    have hl3 : lh s3 ≤ lh u1 := by
      rw [appendUnary_lh hs3_spec.1.1]; exact le_add2
    have hp_u1 : ∀ i < lh u1, znth w i = znth u1 i := fun i hi =>
      (hpre i (henc ▸ lt_of_lt_of_le hi hm_le)).trans (by rw [henc]; exact hm_pre i hi)
    obtain ⟨hlt, z0, z1, z2⟩ := htag3 1 0 1 one_lt_two t2 one_lt_two
      (le_trans hl3 (le_trans hm_le (henc ▸ hlen)))
      (fun i hi => (hp_u1 i (lt_of_lt_of_le hi hl3)).trans (appendUnary_znth_old hs3_spec.1.1 (lh is) hi))
    have hgt : gateTagAt w (lh s) = 6 := by simp [gateTagAt, hlt, z0, z1, z2]
    have hp1 : parseUnaryAt w (lh s + 3) = ⟪lh is, lh u1⟫ + 1 := by
      simpa [s3, u1, hs3_spec.2.1, appendUnary_lh hs3_spec.1.1] using
        parseUnaryAt_prefix hs3_spec.1.1 (lh is) (le_trans hm_le (henc ▸ hlen)) hp_u1
    have hp2 : parseFieldsAt w (lh u1) (lh is) = ⟪is, lh (encodeFieldsFrom u1 is (lh is))⟫ + 1 := by
      simpa [sliceWord_self hseq] using
        parseFieldsAt_prefix hu1_w is (lh is) (henc ▸ hlen) (henc ▸ hpre) (lh is) (le_refl _)
    simp [parseGateAt, hgt, hp1, hp2, henc]

private theorem gateTagAt_bits {y pos : V} :
    (gateTagAt y pos = 1 → pos + 3 ≤ lh y ∧ znth y pos = 0 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 0) ∧
    (gateTagAt y pos = 2 → pos + 3 ≤ lh y ∧ znth y pos = 0 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 1) ∧
    (gateTagAt y pos = 3 → pos + 3 ≤ lh y ∧ znth y pos = 0 ∧ znth y (pos + 1) = 1 ∧ znth y (pos + 2) = 0) ∧
    (gateTagAt y pos = 4 → pos + 3 ≤ lh y ∧ znth y pos = 0 ∧ znth y (pos + 1) = 1 ∧ znth y (pos + 2) = 1) ∧
    (gateTagAt y pos = 5 → pos + 3 ≤ lh y ∧ znth y pos = 1 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 0) ∧
    (gateTagAt y pos = 6 → pos + 3 ≤ lh y ∧ znth y pos = 1 ∧ znth y (pos + 1) = 0 ∧ znth y (pos + 2) = 1) := by
  have go {k m : V} {P : Prop} (h : pos + 3 < lh y + 1 ∧ P) : k = m → pos + 3 ≤ lh y ∧ P := fun _ => ⟨lt_succ_iff_le.mp h.1, h.2⟩
  unfold gateTagAt; dsimp only
  split_ifs with c1 c2 c3 c4 c5 c6 <;>
    (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (intro h; norm_num at h; done) | exact go c1 | exact go c2 | exact go c3 | exact go c4 | exact go c5 | exact go c6)

/-- Soundness of `parseGateAt`: any successful gate parse produces a canonical gate whose encoding matches the consumed slice of `y`. -/
theorem parseGateAt_sound {y pos g nextPos : V} (hy : Word y) (h : parseGateAt y pos = ⟪g, nextPos⟫ + 1) :
    CanonicalGateHFS g ∧ nextPos ≤ lh y ∧ sliceWord y 0 nextPos = encodeGateFrom (sliceWord y 0 pos) g := by
  have hb := gateTagAt_bits (y := y) (pos := pos)
  have us : ∀ {p u : V}, parseUnaryAt y p = u + 1 → π₂ u ≤ lh y ∧ sliceWord y 0 (π₂ u) = appendUnary (sliceWord y 0 p) (π₁ u) :=
    fun {p u} hp => parseUnaryAt_sliceWord hy (v := π₁ u) (nextPos := π₂ u) (by simpa using hp)
  rcases parseGateAt_cases h with ⟨t1, rfl, rfl⟩ | ⟨t2, rfl, rfl⟩ | ⟨t3, u1v, hu1, rfl, rfl⟩ | ⟨t4, u1v, hu1, rfl, rfl⟩ | ⟨t5, u1v, u2v, hu1, hu2, rfl, rfl⟩ | ⟨t6, u1v, u2v, hu1, hu2, rfl, rfl⟩
  · obtain ⟨hp3, z0, z1, z2⟩ := hb.1 t1; exact ⟨Or.inl rfl, hp3, by rw [sliceWord_step3 hy hp3, z0, z1, z2]; simp [encodeGateFrom, tag3HFS]⟩
  · obtain ⟨hp3, z0, z1, z2⟩ := hb.2.1 t2; exact ⟨Or.inr (Or.inl rfl), hp3, by rw [sliceWord_step3 hy hp3, z0, z1, z2]; simp [encodeGateFrom, tag3HFS]⟩
  · obtain ⟨hp3, z0, z1, z2⟩ := hb.2.2.1 t3; obtain ⟨hnext, husl⟩ := us hu1
    exact ⟨Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩)), hnext, by rw [husl, sliceWord_step3 hy hp3, z0, z1, z2]; simp [encodeGateFrom, tag3HFS]⟩
  · obtain ⟨hp3, z0, z1, z2⟩ := hb.2.2.2.1 t4; obtain ⟨hnext, husl⟩ := us hu1
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))), hnext, by rw [husl, sliceWord_step3 hy hp3, z0, z1, z2]; simp [encodeGateFrom, tag3HFS]⟩
  · obtain ⟨hp3, z0, z1, z2⟩ := hb.2.2.2.2.1 t5; obtain ⟨_, husl1⟩ := us hu1; obtain ⟨hnext, husl2⟩ := us hu2
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩)))), hnext, by rw [husl2, husl1, sliceWord_step3 hy hp3, z0, z1, z2]; simp [encodeGateFrom, tag3HFS]⟩
  · obtain ⟨hp3, z0, z1, z2⟩ := hb.2.2.2.2.2 t6; obtain ⟨hp4_le, husl1⟩ := us hu1; obtain ⟨hseq, hlh, hnext, hfsl⟩ := parseFieldsAt_sound hy hp4_le (π₁ u1v) u2v hu2
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simpa using hseq, by simp⟩)))), hnext, by rw [hfsl, husl1, sliceWord_step3 hy hp3, z0, z1, z2, ← hlh]; simp [encodeGateFrom, tag3HFS]⟩

/-- Primitive-recursion blueprint appending the binary encodings of the first `k` gates of `gs` onto `s`. -/
def encodeGatesBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z s gs. z = s”
  succ := .mkSigma “w z k s gs. ∃ g, !znthDef g gs k ∧ !encodeGateFromDef w z g”

/-- Model-level `PR.Construction` realizing `encodeGatesBlueprint` in `V`. -/
noncomputable def encodeGatesConstruction : PR.Construction V encodeGatesBlueprint where
  zero := fun p => p 0
  succ := fun p k z => encodeGateFrom z (znth (p 1) k)
  zero_defined := .mk fun _ => by simp [encodeGatesBlueprint]
  succ_defined := .mk fun _ => by simp [encodeGatesBlueprint]

/-- Appends the binary encodings of gates `0 .. k-1` of `gs` onto binary word `s`. -/
noncomputable def encodeGatesFrom (s gs k : V) : V := encodeGatesConstruction.result ![s, gs] k
/-- `𝚺ᴬ₁` graph formula defining `(k, s, gs) ↦ encodeGatesFrom s gs k`. -/
def encodeGatesIterDef : 𝚺ᴬ₁.Semisentence 4 := encodeGatesBlueprint.resultDef
instance encodeGatesIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k s gs => encodeGatesFrom s gs k) via encodeGatesIterDef :=
  .mk fun _ => by simp [encodeGatesIterDef, encodeGatesConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `encodeGatesFrom` in argument order `(s, gs, k)`. -/
def encodeGatesFromDef : 𝚺ᴬ₁.Semisentence 4 := encodeGatesIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance encodeGatesFrom_defined : 𝚺ᴬ₁-Function₃[V] encodeGatesFrom via encodeGatesFromDef :=
  .mk fun _ => by simp [encodeGatesFromDef]
instance encodeGatesFrom_definable : 𝚺ᴬ₁-Function₃[V] encodeGatesFrom := encodeGatesFrom_defined.to_definable

/-- Encoding zero gates leaves `s` unchanged. -/
@[simp] theorem encodeGatesFrom_zero (s gs : V) : encodeGatesFrom s gs 0 = s := by simp [encodeGatesFrom, encodeGatesConstruction]
/-- Recursive step of `encodeGatesFrom`: appends the encoding of gate `k`. -/
@[simp] theorem encodeGatesFrom_succ (s gs k : V) :
    encodeGatesFrom s gs (k + 1) = encodeGateFrom (encodeGatesFrom s gs k) (znth gs k) := by simp [encodeGatesFrom, encodeGatesConstruction]

/-- `encodeGatesFrom` preserves the `Word` invariant. -/
theorem encodeGatesFrom_word {s : V} (hs : Word s) (gs k : V) : Word (encodeGatesFrom s gs k) := by
  sig1_ind k
  case zero => simpa using hs
  case succ k ih => rw [encodeGatesFrom_succ]; exact encodeGateFrom_word ih _

/-- Prefix monotonicity of `encodeGatesFrom`: encoding `k ≤ m` gates yields a prefix of encoding `m` gates. -/
theorem encodeGatesFrom_mono {s : V} (hs : Word s) (gs : V) :
    ∀ m k, k ≤ m → lh (encodeGatesFrom s gs k) ≤ lh (encodeGatesFrom s gs m) ∧
      ∀ i < lh (encodeGatesFrom s gs k), znth (encodeGatesFrom s gs m) i = znth (encodeGatesFrom s gs k) i := by
  pi1_intro m
  case zero =>
    intro k hk
    obtain rfl : k = 0 := le_antisymm hk (z0 k)
    exact ⟨le_refl _, fun _ _ => rfl⟩
  case succ m ih =>
    intro k hk
    rcases le_iff_lt_or_eq.mp hk with hlt | rfl
    · obtain ⟨hle, hpre⟩ := ih k (lt_succ_iff_le.mp hlt)
      obtain ⟨hgl, hgp⟩ := encodeGateFrom_prefix (encodeGatesFrom_word hs gs m) (znth gs m)
      rw [encodeGatesFrom_succ]
      exact ⟨le_trans hle hgl, fun i hi => (hgp i (lt_of_lt_of_le hi hle)).trans (hpre i hi)⟩
    · exact ⟨le_refl _, fun _ _ => rfl⟩

/-- Extensionality of `encodeGatesFrom` in the first `k` gates of `gs`. -/
theorem encodeGatesFrom_congr (s : V) {gs₁ gs₂ : V} :
    ∀ k, (∀ m < k, znth gs₁ m = znth gs₂ m) → encodeGatesFrom s gs₁ k = encodeGatesFrom s gs₂ k := by
  pi1_intro k
  case zero => intro _; simp
  case succ k ih =>
    intro h
    rw [encodeGatesFrom_succ, encodeGatesFrom_succ,
      ih (fun m hm => h m (lt_trans hm (lt_add_one k))), h k (lt_add_one k)]

/-- Round-trip prefix lemma: `parseGatesAt` recovers `sliceWord gs 0 k` and the exact end offset from any word whose prefix matches `encodeGatesFrom s gs n`. -/
theorem parseGatesAt_prefix {s gs n : V} (hs : Word s)
    (hcan : ∀ k < n, CanonicalGateHFS (znth gs k)) {w : V}
    (hlen : lh (encodeGatesFrom s gs n) ≤ lh w)
    (hpre : ∀ i < lh (encodeGatesFrom s gs n), znth w i = znth (encodeGatesFrom s gs n) i) :
    ∀ k, k ≤ n → parseGatesAt w (lh s) k = ⟪sliceWord gs 0 k, lh (encodeGatesFrom s gs k)⟫ + 1 := by
  pi1_intro k
  case zero => intro _; simp
  case succ k ih =>
    intro hk
    have hk_lt : k < n := lt_s hk
    have ihk := ih (le_of_lt hk_lt)
    obtain ⟨hm_le, hm_pre⟩ := encodeGatesFrom_mono hs gs n (k + 1) hk
    have hgk := encodeGatesFrom_word hs gs k
    have hs1 : encodeGatesFrom s gs (k + 1) = encodeGateFrom (encodeGatesFrom s gs k) (znth gs k) :=
      encodeGatesFrom_succ s gs k
    have hp_s1 : ∀ i < lh (encodeGatesFrom s gs (k + 1)), znth w i = znth (encodeGatesFrom s gs (k + 1)) i :=
      fun i hi => (hpre i (lt_of_lt_of_le hi hm_le)).trans (hm_pre i hi)
    rw [hs1] at hm_le hp_s1
    have hu : parseGateAt w (lh (encodeGatesFrom s gs k)) =
        ⟪znth gs k, lh (encodeGatesFrom s gs (k + 1))⟫ + 1 := by
      simpa [hs1] using parseGateAt_prefix hgk (hcan k hk_lt) (le_trans hm_le hlen) hp_s1
    rw [parseGatesAt_succ, ihk]
    simp [parseGatesStep, hu, sliceWord_succ]

/-- `𝚺ᴬ₀` formula defining `CanonicalGateHFS`. -/
def canonicalGateHFSDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “g. ∃ i1 <⁺ g, ∃ j2 <⁺ g, ∃ is <⁺ g, !coefficientDef i1 g ∧ !gIdx2Def j2 g ∧ !gSourcesDef is g ∧
    (!packGateDef g 0 0 0 0 ∨ !packGateDef g 1 0 0 0 ∨
     (!programDef 2 g ∧ !packGateDef g 2 i1 0 0) ∨
     (!programDef 3 g ∧ !packGateDef g 3 i1 0 0) ∨
     (!programDef 4 g ∧ !packGateDef g 4 i1 j2 0) ∨
     (!programDef 5 g ∧ :Seq is ∧ !packGateDef g 5 0 0 is))”

/-- Evaluation correctness of `canonicalGateHFSDef`. -/
@[simp] theorem canonicalGateHFSDef_eval (g : V) :
    canonicalGateHFSDef.val.Evalb ![g] ↔ CanonicalGateHFS g := by
  have hj2 : gIdx2 g ≤ g := le_trans (pi₁_le_self _) (le_trans (pi₂_le_self _) (pi₂_le_self _))
  have his : gSources g ≤ g := le_trans (pi₂_le_self _) (le_trans (pi₂_le_self _) (pi₂_le_self _))
  have h2 : (2 = program g) ↔ gTag g = 2 := eq_comm
  have h3 : (3 = program g) ↔ gTag g = 3 := eq_comm
  have h4 : (4 = program g) ↔ gTag g = 4 := eq_comm
  have h5 : (5 = program g) ↔ gTag g = 5 := eq_comm
  simpa [canonicalGateHFSDef, CanonicalGateHFS, gTag, gIdx1, numeral_eq_natCast,
    coefficient_le_self, hj2, his, h2, h3, h4, h5]

instance canonicalGateHFS_defined : 𝚺ᴬ₀-Predicate[V] CanonicalGateHFS via canonicalGateHFSDef := defP1_0 canonicalGateHFSDef_eval
instance canonicalGateHFS_definable : 𝚺ᴬ₀-Predicate[V] CanonicalGateHFS := canonicalGateHFS_defined.to_definable

/-- Soundness of `parseGatesAt`: a successful parse of `ng` gates yields a sequence of canonical gates whose encoding matches the consumed slice of `y`. -/
theorem parseGatesAt_sound {y pos : V} (hy : Word y) (hpos : pos ≤ lh y) :
    ∀ ng r, parseGatesAt y pos ng = r + 1 →
      Seq (π₁ r) ∧ lh (π₁ r) = ng ∧ π₂ r ≤ lh y ∧
      (∀ k < ng, CanonicalGateHFS (znth (π₁ r) k)) ∧
      sliceWord y 0 (π₂ r) = encodeGatesFrom (sliceWord y 0 pos) (π₁ r) ng := by
  pi1_intro ng
  case zero =>
    intro r hr
    rw [parseGatesAt_zero] at hr
    have heq : ⟪0, pos⟫ = r := add_right_cancel hr
    subst heq
    exact ⟨by simp [sequence_zero], by simp, by simpa using hpos,
      fun k hk => not_lt0 hk, by simp⟩
  case succ ng ih =>
    intro r hr
    obtain ⟨r0, u0, hr0, hu0, rfl⟩ := parseStep_some (f := parseGateAt y) (by simpa only [parseGatesAt_succ, parseGatesStep] using hr)
    obtain ⟨hseq, hlh, _, hcan0, hsl⟩ := ih r0 hr0
    obtain ⟨hcan_u, hnext, hgsl⟩ := parseGateAt_sound hy (g := π₁ u0) (nextPos := π₂ u0) (by simpa using hu0)
    simp only [pi₁_pair, pi₂_pair]
    refine ⟨hseq.seqCons _, by simp [hseq, hlh], hnext, fun k hk => ?_, ?_⟩
    · rcases lt_sc hk with hlt | rfl
      · rw [znth_append_old hseq (hlh.symm ▸ hlt)]; exact hcan0 k hlt
      · have hzlast : znth (π₁ r0 ⁀' π₁ u0) k = π₁ u0 := by simpa [hlh] using znth_append_last hseq (π₁ u0)
        rwa [hzlast]
    · rw [hgsl, hsl, encodeGatesFrom_succ,
        encodeGatesFrom_congr _ ng (fun m hm => (znth_append_old hseq (hlh.symm ▸ hm) (π₁ u0)).symm),
        show znth (π₁ r0 ⁀' π₁ u0) ng = π₁ u0 by simpa [hlh] using znth_append_last hseq (π₁ u0)]

/-- Encodes a packed circuit `c = pack vc gs out` into its self-delimiting binary word representation. -/
noncomputable def encodeCircuitHFS (c : V) : V :=
  let h1 := appendUnary 0 (program c)
  let h2 := appendUnary h1 (lh (coefficient c))
  let h3 := appendUnary h2 (exponent c)
  encodeGatesFrom h3 (coefficient c) (lh (coefficient c))

/-- `𝚺ᴬ₁` graph formula defining `encodeCircuitHFS`. -/
def encodeCircuitHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w c. ∃ vc gs lgs out h1 h2 h3,
    !programDef vc c ∧ !coefficientDef gs c ∧ !lhDef lgs gs ∧ !exponentDef out c ∧
    !appendUnaryDef h1 0 vc ∧ !appendUnaryDef h2 h1 lgs ∧ !appendUnaryDef h3 h2 out ∧
    !encodeGatesFromDef w h3 gs lgs”

/-- Evaluation correctness of `encodeCircuitHFSDef`. -/
@[simp] theorem encodeCircuitHFSDef_eval (w c : V) :
    encodeCircuitHFSDef.val.Evalb ![w, c] ↔ w = encodeCircuitHFS c := by simp [encodeCircuitHFSDef, encodeCircuitHFS]
instance encodeCircuitHFS_defined : 𝚺ᴬ₁-Function₁[V] encodeCircuitHFS via encodeCircuitHFSDef := def1 encodeCircuitHFSDef_eval
instance encodeCircuitHFS_definable : 𝚺ᴬ₁-Function₁[V] encodeCircuitHFS := encodeCircuitHFS_defined.to_definable

/-- `encodeCircuitHFS c` is always a valid binary word. -/
theorem encodeCircuitHFS_word (c : V) : Word (encodeCircuitHFS c) :=
  encodeGatesFrom_word (appendUnary_word (appendUnary_word (appendUnary_word word_zero _) _) _) _ _

/-- Canonicality predicate on a packed circuit `c`: its gate table is a `Seq` and every gate is canonical. -/
def CanonicalCircuitHFS (c : V) : Prop :=
  Seq (coefficient c) ∧ ∀ k < lh (coefficient c), CanonicalGateHFS (znth (coefficient c) k)

open scoped Classical in
/-- Round-trip correctness: `parseCircuitHFS (encodeCircuitHFS c)` returns `c + 1` if `c` is canonical and well-formed, and `0` otherwise. -/
theorem parseCircuitHFS_encodeCircuitHFS {c : V} (hcan : CanonicalCircuitHFS c) :
    parseCircuitHFS (encodeCircuitHFS c) = if WellFormedHFS c then c + 1 else 0 := by
  set w := encodeCircuitHFS c
  have hw : Word w := encodeCircuitHFS_word c
  set h1 := appendUnary (0 : V) (program c)
  set h2 := appendUnary h1 (lh (coefficient c))
  set h3 := appendUnary h2 (exponent c)
  have hw1 : Word h1 := appendUnary_word word_zero _
  have hw2 : Word h2 := appendUnary_word hw1 _
  have hw3 : Word h3 := appendUnary_word hw2 _
  obtain ⟨hm_le, hm_pre⟩ := encodeGatesFrom_mono hw3 (coefficient c) (lh (coefficient c)) 0 (z0 _)
  rw [encodeGatesFrom_zero] at hm_le hm_pre
  have h23 : lh h2 ≤ lh h3 := by rw [appendUnary_lh hw2.1]; exact le_add2
  have h12 : lh h1 ≤ lh h2 := by rw [appendUnary_lh hw1.1]; exact le_add2
  have hp_h2 : ∀ i < lh h2, znth w i = znth h2 i := fun i hi =>
    (hm_pre i (lt_of_lt_of_le hi h23)).trans (appendUnary_znth_old hw2.1 _ hi)
  have hp_h1 : ∀ i < lh h1, znth w i = znth h1 i := fun i hi =>
    (hp_h2 i (lt_of_lt_of_le hi h12)).trans (appendUnary_znth_old hw1.1 _ hi)
  have hl0 : lh (0 : V) = 0 := PNP.ArithmeticTapeWords.hfs_length_zero
  have hu1 : parseUnaryAt w 0 = ⟪program c, lh h1⟫ + 1 := by
    simpa [w, encodeCircuitHFS, hl0, h1, h2, h3, appendUnary_lh sequence_zero] using
      parseUnaryAt_prefix sequence_zero (program c) (le_trans h12 (le_trans h23 hm_le)) hp_h1
  have hu2 : parseUnaryAt w (lh h1) = ⟪lh (coefficient c), lh h2⟫ + 1 := by
    simpa [w, encodeCircuitHFS, h1, h2, h3, appendUnary_lh hw1.1] using
      parseUnaryAt_prefix hw1.1 (lh (coefficient c)) (le_trans h23 hm_le) hp_h2
  have hu3 : parseUnaryAt w (lh h2) = ⟪exponent c, lh h3⟫ + 1 := by
    simpa [w, encodeCircuitHFS, h1, h2, h3, appendUnary_lh hw2.1] using
      parseUnaryAt_prefix hw2.1 (exponent c) hm_le hm_pre
  have hu4 : parseGatesAt w (lh h3) (lh (coefficient c)) = ⟪coefficient c, lh w⟫ + 1 := by
    simpa [w, encodeCircuitHFS, h1, h2, h3, sliceWord_self hcan.1] using
      parseGatesAt_prefix hw3 hcan.2 (le_refl _) (fun _ _ => rfl) (lh (coefficient c)) (le_refl _)
  unfold parseCircuitHFS
  simp [norm_of_word hw, hu1, hu2, hu3, hu4]

/-- Soundness of `parseCircuitHFS`: any successful parse `c + 1` guarantees `c` is canonical and well-formed, and `norm xs = encodeCircuitHFS c`. -/
theorem parseCircuitHFS_sound {xs c : V} (h : parseCircuitHFS xs = c + 1) :
    CanonicalCircuitHFS c ∧ WellFormedHFS c ∧ norm xs = encodeCircuitHFS c := by
  classical
  unfold parseCircuitHFS at h
  set ny := norm xs
  have hny : Word ny := word_norm xs
  dsimp only at h
  split_ifs at h with hc
  · obtain ⟨hu1_ne, hu2_ne, hu3_ne, hu4_ne, hpend, hwf⟩ := hc
    obtain ⟨u1v, hu1⟩ := (zero_or_succ (parseUnaryAt ny 0)).resolve_left hu1_ne
    rw [hu1, add_sub_self] at hu2_ne hu3_ne hu4_ne hpend hwf h
    obtain ⟨u2v, hu2⟩ := (zero_or_succ (parseUnaryAt ny (π₂ u1v))).resolve_left hu2_ne
    rw [hu2, add_sub_self] at hu3_ne hu4_ne hpend hwf h
    obtain ⟨u3v, hu3⟩ := (zero_or_succ (parseUnaryAt ny (π₂ u2v))).resolve_left hu3_ne
    rw [hu3, add_sub_self] at hu4_ne hpend hwf h
    obtain ⟨u4v, hu4⟩ := (zero_or_succ (parseGatesAt ny (π₂ u3v) (π₁ u2v))).resolve_left hu4_ne
    rw [hu4, add_sub_self] at hpend hwf h
    have hc_eq : pack (π₁ u1v) (π₁ u4v) (π₁ u3v) = c := add_right_cancel h
    subst hc_eq
    obtain ⟨_, hsl1⟩ := parseUnaryAt_sliceWord hny (v := π₁ u1v) (nextPos := π₂ u1v) (by simpa using hu1)
    obtain ⟨_, hsl2⟩ := parseUnaryAt_sliceWord hny (v := π₁ u2v) (nextPos := π₂ u2v) (by simpa using hu2)
    obtain ⟨hp3_le, hsl3⟩ := parseUnaryAt_sliceWord hny (v := π₁ u3v) (nextPos := π₂ u3v) (by simpa using hu3)
    obtain ⟨hseq, hlh, _, hcan, hsl4⟩ := parseGatesAt_sound hny hp3_le (π₁ u2v) u4v hu4
    refine ⟨⟨by simpa using hseq, fun k hk => by simpa using hcan k (hlh ▸ by simpa using hk)⟩, hwf, ?_⟩
    have hself := sliceWord_self hny.1
    rw [← hself, ← hpend, hsl4, hsl3, hsl2, hsl1, sliceWord_zero, ← hlh]
    simp [encodeCircuitHFS]
  · exact zne1 h

/-- Exact characterization of `parseCircuitHFS xs = c + 1` as canonicality, well-formedness, and encoding equality. -/
theorem parseCircuitHFS_eq_some_iff (xs c : V) :
    parseCircuitHFS xs = c + 1 ↔
      CanonicalCircuitHFS c ∧ WellFormedHFS c ∧ norm xs = encodeCircuitHFS c :=
  ⟨parseCircuitHFS_sound, fun ⟨hcan, hwf, hnorm⟩ => by
    classical
    rw [← parseCircuitHFS_norm, hnorm, parseCircuitHFS_encodeCircuitHFS hcan]
    simp [hwf]⟩

/-- Primitive-recursion blueprint constructing the length-`n` sequence of input gates `input 0, ..., input (n-1)`. -/
def inputGatesBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “z. z = 0”
  succ := .mkSigma “w z i. ∃ g, !packGateDef g 2 i 0 0 ∧ !seqConsDef w z g”

/-- Model-level `PR.Construction` realizing `inputGatesBlueprint` in `V`. -/
noncomputable def inputGatesConstruction : PR.Construction V inputGatesBlueprint where
  zero := fun _ => 0
  succ := fun _ i z => z ⁀' packGate 2 i 0 0
  zero_defined := .mk fun _ => by simp [inputGatesBlueprint]
  succ_defined := .mk fun _ => by simp [inputGatesBlueprint]

/-- Sequence of `n` input gates `[packGate 2 0 0 0, ..., packGate 2 (n-1) 0 0]`. -/
noncomputable def inputGatesSeq (n : V) : V := inputGatesConstruction.result ![] n
/-- `𝚺ᴬ₁` graph formula defining `inputGatesSeq`. -/
def inputGatesSeqDef : 𝚺ᴬ₁.Semisentence 2 := inputGatesBlueprint.resultDef
instance inputGatesSeq_defined : 𝚺ᴬ₁-Function₁[V] inputGatesSeq via inputGatesSeqDef :=
  .mk fun _ => by simp [inputGatesSeqDef, inputGatesConstruction.result_defined_iff]; rfl
instance inputGatesSeq_definable : 𝚺ᴬ₁-Function₁[V] inputGatesSeq := inputGatesSeq_defined.to_definable

/-- `inputGatesSeq 0` is the empty sequence `0`. -/
@[simp] theorem inputGatesSeq_zero : inputGatesSeq (0 : V) = 0 := by simp [inputGatesSeq, inputGatesConstruction]
/-- Recursive step of `inputGatesSeq`. -/
@[simp] theorem inputGatesSeq_succ (n : V) : inputGatesSeq (n + 1) = inputGatesSeq n ⁀' packGate 2 n 0 0 := by
  simp [inputGatesSeq, inputGatesConstruction]

/-- `inputGatesSeq n` is always an HFS sequence. -/
theorem inputGatesSeq_seq (n : V) : Seq (inputGatesSeq n) := by
  sig1_ind n
  case zero => simp [sequence_zero]
  case succ n ih => simpa using ih.seqCons _

/-- The length of `inputGatesSeq n` is `n`. -/
@[simp] theorem inputGatesSeq_lh (n : V) : lh (inputGatesSeq n) = n := by
  sig1_ind n
  case zero => simp
  case succ n ih => simp [inputGatesSeq_seq n, ih]

/-- Entry `i < n` of `inputGatesSeq n` is the input gate `packGate 2 i 0 0`. -/
theorem inputGatesSeq_znth : ∀ n i : V, i < n → znth (inputGatesSeq n) i = packGate 2 i 0 0 := by
  pi1_intro n
  case zero => intro i hi; exact not_lt0 hi
  case succ n ih =>
    intro i hi
    rcases lt_sc hi with hlt | rfl
    · rw [inputGatesSeq_succ, znth_append_old (inputGatesSeq_seq n) (by simpa using hlt)]
      exact ih i hlt
    · rw [inputGatesSeq_succ]; simpa using znth_append_last (inputGatesSeq_seq i) (packGate 2 i 0 0)

/-- Primitive-recursion blueprint constructing the range sequence `[0, 1, ..., n-1]`. -/
def rangeSeqBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “z. z = 0”
  succ := .mkSigma “w z i. !seqConsDef w z i”

/-- Model-level `PR.Construction` realizing `rangeSeqBlueprint` in `V`. -/
noncomputable def rangeSeqConstruction : PR.Construction V rangeSeqBlueprint where
  zero := fun _ => 0
  succ := fun _ i z => z ⁀' i
  zero_defined := .mk fun _ => by simp [rangeSeqBlueprint]
  succ_defined := .mk fun _ => by simp [rangeSeqBlueprint]

/-- HFS sequence `[0, 1, ..., n-1]` of length `n`. -/
noncomputable def rangeSeq (n : V) : V := rangeSeqConstruction.result ![] n
/-- `𝚺ᴬ₁` graph formula defining `rangeSeq`. -/
def rangeSeqDef : 𝚺ᴬ₁.Semisentence 2 := rangeSeqBlueprint.resultDef
instance rangeSeq_defined : 𝚺ᴬ₁-Function₁[V] rangeSeq via rangeSeqDef :=
  .mk fun _ => by simp [rangeSeqDef, rangeSeqConstruction.result_defined_iff]; rfl
instance rangeSeq_definable : 𝚺ᴬ₁-Function₁[V] rangeSeq := rangeSeq_defined.to_definable

/-- `rangeSeq 0` is the empty sequence `0`. -/
@[simp] theorem rangeSeq_zero : rangeSeq (0 : V) = 0 := by simp [rangeSeq, rangeSeqConstruction]
/-- Recursive step of `rangeSeq`. -/
@[simp] theorem rangeSeq_succ (n : V) : rangeSeq (n + 1) = rangeSeq n ⁀' n := by simp [rangeSeq, rangeSeqConstruction]

/-- `rangeSeq n` is always an HFS sequence. -/
theorem rangeSeq_seq (n : V) : Seq (rangeSeq n) := by
  sig1_ind n
  case zero => simp [sequence_zero]
  case succ n ih => simpa using ih.seqCons _

/-- The length of `rangeSeq n` is `n`. -/
@[simp] theorem rangeSeq_lh (n : V) : lh (rangeSeq n) = n := by
  sig1_ind n
  case zero => simp
  case succ n ih => simp [rangeSeq_seq n, ih]

/-- Entry `i < n` of `rangeSeq n` is `i`. -/
theorem rangeSeq_znth : ∀ n i : V, i < n → znth (rangeSeq n) i = i := by
  pi1_intro n
  case zero => intro i hi; exact not_lt0 hi
  case succ n ih =>
    intro i hi
    rcases lt_sc hi with hlt | rfl
    · rw [rangeSeq_succ, znth_append_old (rangeSeq_seq n) (by simpa using hlt)]
      exact ih i hlt
    · rw [rangeSeq_succ]; simpa using znth_append_last (rangeSeq_seq i) i

/-- Source-wire index sequence `[n, 0, 1, ..., n-1]` for the fresh-block test circuit's oracle gate (prepending constant `1` wire `n` before input wires `0 .. n-1`). -/
noncomputable def oracleSources (n : V) : V := concatSeqIter ((0 : V) ⁀' n) (rangeSeq n) n
/-- `𝚺ᴬ₁` graph formula defining `oracleSources`. -/
def oracleSourcesDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w n. ∃ s0 r, !seqConsDef s0 0 n ∧ !rangeSeqDef r n ∧ !concatSeqIterDef w n s0 r”
/-- Evaluation correctness of `oracleSourcesDef`. -/
@[simp] theorem oracleSourcesDef_eval (w n : V) :
    oracleSourcesDef.val.Evalb ![w, n] ↔ w = oracleSources n := by simp [oracleSourcesDef, oracleSources]
instance oracleSources_defined : 𝚺ᴬ₁-Function₁[V] oracleSources via oracleSourcesDef := def1 oracleSourcesDef_eval
instance oracleSources_definable : 𝚺ᴬ₁-Function₁[V] oracleSources := oracleSources_defined.to_definable

/-- `oracleSources n` is always an HFS sequence. -/
theorem oracleSources_seq (n : V) : Seq (oracleSources n) :=
  concatSeqIter_seq (sequence_zero.seqCons n) (rangeSeq n) n

/-- The length of `oracleSources n` is `1 + n`. -/
@[simp] theorem oracleSources_lh (n : V) : lh (oracleSources n) = 1 + n := by
  simpa [oracleSources, sequence_zero.lh_seqCons] using
    concatSeqIter_lh (sequence_zero.seqCons n) (rangeSeq n) n

/-- Entry `0` of `oracleSources n` is wire `n` (the constant `1` gate). -/
theorem oracleSources_znth_zero (n : V) : znth (oracleSources n) 0 = n := by
  have hs0 : Seq ((0 : V) ⁀' n) := sequence_zero.seqCons n
  have hl0 : lh ((0 : V) ⁀' n) = 1 := by simp [sequence_zero.lh_seqCons]
  rw [oracleSources, concatSeqIter_znth_left hs0 (rangeSeq n) n 0 (hl0 ▸ Arithmetic.zero_lt_one)]
  simpa using znth_append_last sequence_zero n

/-- Entry `1 + i` (`i < n`) of `oracleSources n` is input wire `i`. -/
theorem oracleSources_znth_succ (n : V) {i : V} (hi : i < n) :
    znth (oracleSources n) (1 + i) = i := by
  have hs0 : Seq ((0 : V) ⁀' n) := sequence_zero.seqCons n
  have hl0 : lh ((0 : V) ⁀' n) = 1 := by simp [sequence_zero.lh_seqCons]
  simpa [oracleSources, hl0, rangeSeq_znth n i hi] using
    concatSeqIter_znth_right hs0 (rangeSeq n) n i hi

/-- Gate table of the `n`-variable fresh-block test circuit: `n` input gates, a constant-`1` gate at wire `n`, and an oracle gate at wire `n + 1` querying `1 · z`. -/
noncomputable def testCircuitGates (n : V) : V :=
  (inputGatesSeq n ⁀' packGate 1 0 0 0) ⁀' packGate 5 0 0 (oracleSources n)

/-- `𝚺ᴬ₁` graph formula defining `testCircuitGates`. -/
def testCircuitGatesDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “gs n. ∃ ig gv is go s1,
    !inputGatesSeqDef ig n ∧ !packGateDef gv 1 0 0 0 ∧ !oracleSourcesDef is n ∧
    !packGateDef go 5 0 0 is ∧ !seqConsDef s1 ig gv ∧ !seqConsDef gs s1 go”

/-- Evaluation correctness of `testCircuitGatesDef`. -/
@[simp] theorem testCircuitGatesDef_eval (gs n : V) :
    testCircuitGatesDef.val.Evalb ![gs, n] ↔ gs = testCircuitGates n := by simp [testCircuitGatesDef, testCircuitGates, numeral_eq_natCast]
instance testCircuitGates_defined : 𝚺ᴬ₁-Function₁[V] testCircuitGates via testCircuitGatesDef := def1 testCircuitGatesDef_eval
instance testCircuitGates_definable : 𝚺ᴬ₁-Function₁[V] testCircuitGates := testCircuitGates_defined.to_definable

/-- `testCircuitGates n` is always an HFS sequence. -/
theorem testCircuitGates_seq (n : V) : Seq (testCircuitGates n) :=
  ((inputGatesSeq_seq n).seqCons _).seqCons _

/-- The length of `testCircuitGates n` is `n + 2`. -/
@[simp] theorem testCircuitGates_lh (n : V) : lh (testCircuitGates n) = n + 2 := by
  have s0 := inputGatesSeq_seq n
  have s1 := s0.seqCons (packGate 1 0 0 0)
  rw [testCircuitGates, s1.lh_seqCons, s0.lh_seqCons, inputGatesSeq_lh, add_assoc, one_add_one_eq_two]

/-- For `k < n`, gate `k` of `testCircuitGates n` is input gate `k`. -/
theorem testCircuitGates_znth_input (n : V) {k : V} (hk : k < n) :
    znth (testCircuitGates n) k = packGate 2 k 0 0 := by
  have s0 := inputGatesSeq_seq n
  have s1 := s0.seqCons (packGate 1 0 0 0)
  have hl1 : lh (inputGatesSeq n ⁀' packGate 1 0 0 0) = n + 1 := by simp [s0]
  rw [testCircuitGates, znth_append_old s1 (hl1.symm ▸ lt_trans hk (lt_add_one n)),
    znth_append_old s0 (by simpa using hk), inputGatesSeq_znth n k hk]

/-- Gate `n` of `testCircuitGates n` is the constant-`1` (`verum`) gate. -/
theorem testCircuitGates_znth_verum (n : V) :
    znth (testCircuitGates n) n = packGate 1 0 0 0 := by
  have s0 := inputGatesSeq_seq n
  have s1 := s0.seqCons (packGate 1 0 0 0)
  have hl1 : lh (inputGatesSeq n ⁀' packGate 1 0 0 0) = n + 1 := by simp [s0]
  rw [testCircuitGates, znth_append_old s1 (hl1.symm ▸ lt_add_one n)]
  simpa using znth_append_last s0 (packGate 1 0 0 0)

/-- Gate `n + 1` of `testCircuitGates n` is the oracle gate reading `oracleSources n`. -/
theorem testCircuitGates_znth_oracle (n : V) :
    znth (testCircuitGates n) (n + 1) = packGate 5 0 0 (oracleSources n) := by
  have s0 := inputGatesSeq_seq n
  have s1 := s0.seqCons (packGate 1 0 0 0)
  have hl1 : lh (inputGatesSeq n ⁀' packGate 1 0 0 0) = n + 1 := by simp [s0]
  simpa [testCircuitGates, hl1] using znth_append_last s1 (packGate 5 0 0 (oracleSources n))

/-- Packed circuit structure `pack n (testCircuitGates n) (n + 1)` testing whether `OVal param (1 · z) = 1` on `n`-bit input `z`. -/
noncomputable def testCircuitStruct (n : V) : V := pack n (testCircuitGates n) (n + 1)
/-- Binary encoding of the `n`-variable fresh-block test circuit `testCircuitStruct n`. -/
noncomputable def testCircuitHFS (n : V) : V := encodeCircuitHFS (testCircuitStruct n)

/-- `𝚺ᴬ₁` graph formula defining `testCircuitHFS`. -/
def testCircuitHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w n. ∃ gs c, !testCircuitGatesDef gs n ∧ !packDef c n gs (n + 1) ∧ !encodeCircuitHFSDef w c”
/-- Evaluation correctness of `testCircuitHFSDef`. -/
@[simp] theorem testCircuitHFSDef_eval (w n : V) :
    testCircuitHFSDef.val.Evalb ![w, n] ↔ w = testCircuitHFS n := by simp [testCircuitHFSDef, testCircuitHFS, testCircuitStruct]
instance testCircuitHFS_defined : 𝚺ᴬ₁-Function₁[V] testCircuitHFS via testCircuitHFSDef := def1 testCircuitHFSDef_eval
instance testCircuitHFS_definable : 𝚺ᴬ₁-Function₁[V] testCircuitHFS := testCircuitHFS_defined.to_definable

/-- `testCircuitStruct n` is canonical. -/
theorem testCircuitStruct_canonical (n : V) : CanonicalCircuitHFS (testCircuitStruct n) := by
  refine ⟨by simpa [testCircuitStruct] using testCircuitGates_seq n, fun k hk => ?_⟩
  simp only [testCircuitStruct, coefficient_pack, testCircuitGates_lh] at hk ⊢
  by_cases hkn : k < n
  · rw [testCircuitGates_znth_input n hkn]
    exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp (not_lt.mp hkn)
    have hd : d < 2 := lt_of_add_lt_add_left' hk
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hd) with rfl | rfl
    · rw [add_zero, testCircuitGates_znth_verum]; exact Or.inr (Or.inl rfl)
    · rw [testCircuitGates_znth_oracle]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simpa using oracleSources_seq n, by simp⟩))))

/-- `testCircuitStruct n` is well-formed. -/
theorem testCircuitStruct_wellFormed (n : V) : WellFormedHFS (testCircuitStruct n) := by
  refine ⟨by simp [testCircuitStruct, ← one_add_one_eq_two, add_assoc], fun k hk => ?_⟩
  simp only [testCircuitStruct, program_pack, coefficient_pack, testCircuitGates_lh] at hk ⊢
  by_cases hkn : k < n
  · rw [testCircuitGates_znth_input n hkn]
    exact Or.inr (Or.inr (Or.inl ⟨by simp, by simpa using hkn⟩))
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp (not_lt.mp hkn)
    have hd : d < 2 := lt_of_add_lt_add_left' hk
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hd) with rfl | rfl
    · rw [add_zero, testCircuitGates_znth_verum]; exact Or.inr (Or.inl (by simp))
    · rw [testCircuitGates_znth_oracle]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, fun m hm => ?_⟩))))
      simp only [gSources_packGate, oracleSources_lh] at hm ⊢
      rcases zero_or_succ m with rfl | ⟨m', rfl⟩
      · rw [oracleSources_znth_zero]; exact lt_add_one n
      · have hm' : m' < n := lt_of_add_lt_add_left' (by rw [add_comm m' 1] at hm; exact hm)
        rw [add_comm m' 1, oracleSources_znth_succ n hm']
        exact lt_trans hm' (lt_add_one n)

/-- `testCircuitHFS n` is a valid binary word. -/
theorem testCircuitHFS_word (n : V) : Word (testCircuitHFS n) :=
  encodeCircuitHFS_word _

/-- `parseCircuitHFS (testCircuitHFS n)` succeeds and returns `testCircuitStruct n + 1`. -/
@[simp] theorem parseCircuitHFS_testCircuitHFS (n : V) :
    parseCircuitHFS (testCircuitHFS n) = testCircuitStruct n + 1 := by
  classical
  rw [testCircuitHFS, parseCircuitHFS_encodeCircuitHFS (testCircuitStruct_canonical n)]
  simp [testCircuitStruct_wellFormed n]

private theorem testCircuit_pair_lh :
    ∀ n s₁ s₂ : V, Word s₁ → Word s₂ →
      lh (encodeGatesFrom s₁ (inputGatesSeq n) n) + lh (encodeFieldsFrom s₂ (rangeSeq n) n) =
        lh s₁ + lh s₂ + (n * n + 4 * n) := by
  pi1_intro n
  case zero => intro s₁ s₂ _ _; simp
  case succ n ih =>
    intro s₁ s₂ hs₁ hs₂
    have w₁ := encodeGatesFrom_word hs₁ (inputGatesSeq n) n
    have w₂ := encodeFieldsFrom_word hs₂ (rangeSeq n) n
    have he₁ : encodeGatesFrom s₁ (inputGatesSeq (n + 1)) (n + 1) =
        encodeGateFrom (encodeGatesFrom s₁ (inputGatesSeq n) n) (packGate 2 n 0 0) := by
      rw [encodeGatesFrom_succ, inputGatesSeq_succ,
        encodeGatesFrom_congr s₁ n (fun m hm => znth_append_old (inputGatesSeq_seq n) (by simpa using hm) _)]
      simpa using congrArg (encodeGateFrom _) (znth_append_last (inputGatesSeq_seq n) (packGate 2 n 0 0))
    have he₂ : encodeFieldsFrom s₂ (rangeSeq (n + 1)) (n + 1) =
        appendUnary (encodeFieldsFrom s₂ (rangeSeq n) n) n := by
      rw [encodeFieldsFrom_succ, rangeSeq_succ,
        encodeFieldsFrom_congr s₂ n (fun m hm => znth_append_old (rangeSeq_seq n) (by simpa using hm) _)]
      simpa using congrArg (appendUnary _) (znth_append_last (rangeSeq_seq n) n)
    have hl₁ : lh (encodeGateFrom (encodeGatesFrom s₁ (inputGatesSeq n) n) (packGate 2 n 0 0)) =
        lh (encodeGatesFrom s₁ (inputGatesSeq n) n) + 3 + n + 1 := by
      have hs3 := concatWord_mkBits3_spec w₁ t2 one_lt_two t2
      simp [encodeGateFrom, tag3HFS, appendUnary_lh hs3.1.1, hs3.2.1]
    have hl₂ : lh (appendUnary (encodeFieldsFrom s₂ (rangeSeq n) n) n) =
        lh (encodeFieldsFrom s₂ (rangeSeq n) n) + n + 1 := appendUnary_lh w₂.1 n
    have hstep : (n + 1) * (n + 1) + 4 * (n + 1) = (n * n + 4 * n) + ((3 + n + 1) + (n + 1)) := by oring
    rw [he₁, he₂, hl₁, hl₂, hstep]
    have hprev := ih s₁ s₂ hs₁ hs₂
    calc (lh (encodeGatesFrom s₁ (inputGatesSeq n) n) + 3 + n + 1) +
          (lh (encodeFieldsFrom s₂ (rangeSeq n) n) + n + 1)
        = (lh (encodeGatesFrom s₁ (inputGatesSeq n) n) + lh (encodeFieldsFrom s₂ (rangeSeq n) n)) +
            ((3 + n + 1) + (n + 1)) := by ac_rfl
      _ = lh s₁ + lh s₂ + ((n * n + 4 * n) + ((3 + n + 1) + (n + 1))) := by rw [hprev, add_assoc]

private theorem encodeFieldsFrom_oracleSources (su n : V) :
    encodeFieldsFrom su (oracleSources n) (1 + n) =
      encodeFieldsFrom (appendUnary su n) (rangeSeq n) n := by
  suffices ∀ k, k ≤ n →
      encodeFieldsFrom su (oracleSources n) (1 + k) =
        encodeFieldsFrom (appendUnary su n) (rangeSeq n) k from this n (le_refl _)
  pi1_intro k
  case zero =>
    intro _
    rw [add_zero, show (1 : V) = 0 + 1 by simp, encodeFieldsFrom_succ, encodeFieldsFrom_zero,
      encodeFieldsFrom_zero, oracleSources_znth_zero]
  case succ k ih =>
    intro hk
    have hlt := lt_s hk
    rw [show 1 + (k + 1) = (1 + k) + 1 by ac_rfl, encodeFieldsFrom_succ, encodeFieldsFrom_succ,
      ih (le_of_lt hlt), oracleSources_znth_succ n hlt, rangeSeq_znth n k hlt]

/-- Exact bit length of `testCircuitHFS n`: `n * n + 9 * n + 15`. -/
theorem testCircuitHFS_lh (n : V) : lh (testCircuitHFS n) = n * n + 9 * n + 15 := by
  set h1 := appendUnary (0 : V) n
  set h2 := appendUnary h1 (n + 2)
  set h3 := appendUnary h2 (n + 1)
  have hw1 : Word h1 := appendUnary_word word_zero _
  have hw2 : Word h2 := appendUnary_word hw1 _
  have hw3 : Word h3 := appendUnary_word hw2 _
  have hl_h3 : lh h3 = 3 * n + 6 := by
    have h1l : lh h1 = n + 1 := by simp [h1, appendUnary_lh sequence_zero, PNP.ArithmeticTapeWords.hfs_length_zero]
    have h2l : lh h2 = (n + 1) + (n + 2) + 1 := by rw [appendUnary_lh hw1.1, h1l]
    rw [appendUnary_lh hw2.1, h2l]; oring
  set gin := encodeGatesFrom h3 (inputGatesSeq n) n
  have hwin : Word gin := encodeGatesFrom_word hw3 _ _
  set gv := encodeGateFrom gin (packGate 1 0 0 0)
  have hwv : Word gv := encodeGateFrom_word hwin _
  have hlv : lh gv = lh gin + 3 := by
    have hs3 := concatWord_mkBits3_spec hwin t2 t2 one_lt_two
    simpa [gv, encodeGateFrom, tag3HFS] using hs3.2.1
  set s3 := concatWord gv (mkBits3 1 0 1)
  have hs3_spec := concatWord_mkBits3_spec hwv one_lt_two t2 one_lt_two
  set su := appendUnary s3 (1 + n)
  have hwsu : Word su := appendUnary_word hs3_spec.1 _
  set su0 := appendUnary su n
  have hwsu0 : Word su0 := appendUnary_word hwsu _
  have hl_su0 : lh su0 = lh gin + 2 * n + 9 := by
    have hsu_l : lh su = (lh gin + 3 + 3) + (1 + n) + 1 := by
      rw [appendUnary_lh hs3_spec.1.1, hs3_spec.2.1, hlv]
    rw [appendUnary_lh hwsu.1, hsu_l]; oring
  have htc : testCircuitHFS n = encodeFieldsFrom su0 (rangeSeq n) n := by
    have hg0 : encodeGatesFrom h3 (testCircuitGates n) n = gin :=
      encodeGatesFrom_congr h3 n (fun k hk => (testCircuitGates_znth_input n hk).trans (inputGatesSeq_znth n k hk).symm)
    have hg1 : encodeGatesFrom h3 (testCircuitGates n) (n + 1) = gv := by
      rw [encodeGatesFrom_succ, hg0, testCircuitGates_znth_verum]
    have hg2 : encodeGatesFrom h3 (testCircuitGates n) (n + 2) =
        encodeGateFrom gv (packGate 5 0 0 (oracleSources n)) := by
      rw [show n + 2 = (n + 1) + 1 by rw [← one_add_one_eq_two, add_assoc],
        encodeGatesFrom_succ, hg1, testCircuitGates_znth_oracle]
    have hg_or : encodeGateFrom gv (packGate 5 0 0 (oracleSources n)) =
        encodeFieldsFrom su0 (rangeSeq n) n := by
      have ht5 : ¬((5 : V) = 0 ∨ (5 : V) = 1) ∧ ¬((5 : V) = 2 ∨ (5 : V) = 3) ∧ (5 : V) ≠ 4 := by norm_num
      simp only [encodeGateFrom, gTag_packGate, gSources_packGate, oracleSources_lh,
        ht5.1, ht5.2.1, ht5.2.2, ↓reduceIte]
      simpa [tag3HFS, s3, su, su0] using encodeFieldsFrom_oracleSources su n
    simpa [testCircuitHFS, testCircuitStruct, encodeCircuitHFS] using hg2.trans hg_or
  have hpair := testCircuit_pair_lh n h3 su0 hw3 hwsu0
  rw [← htc, hl_h3, hl_su0] at hpair
  exact add_left_cancel (a := lh gin) (hpair.trans (by oring))

/-- Quadratic upper bound `lh (testCircuitHFS n) ≤ 16 * (n + 1) * (n + 1)`. -/
theorem testCircuitHFS_length_bound (n : V) :
    lh (testCircuitHFS n) ≤ 16 * (n + 1) * (n + 1) := by
  rw [testCircuitHFS_lh]
  have hdiff : 16 * (n + 1) * (n + 1) = (n * n + 9 * n + 15) + (15 * n * n + 23 * n + 1) := by oring
  rw [hdiff]; exact le_self_add

private theorem mapLookupHFS_oracleSources {z : V} (hz : Word z) :
    mapLookupHFS (z ⁀' 1) (oracleSources (lh z)) = prependBit 1 z := by
  set n := lh z
  have hw1 := mapLookupHFS_word (z ⁀' 1) (oracleSources n)
  have hw2 := prependBit_word (1 : V) z
  have hl2 : lh (prependBit 1 z) = 1 + n := by
    rw [prependBit_lh one_lt_two z, length_of_word hz]
  apply hw1.1.lh_ext hw2.1 (by rw [mapLookupHFS_lh, oracleSources_lh, hl2])
  intro i a b ha hb
  have hi : i < 1 + n := by simpa [mapLookupHFS_lh, oracleSources_lh] using hw1.1.lt_lh_of_mem ha
  rw [← hw1.1.znth_eq_of_mem ha, ← hw2.1.znth_eq_of_mem hb,
    mapLookupHFS_znth (z ⁀' 1) (oracleSources n) (by rwa [oracleSources_lh])]
  rcases zero_or_succ i with rfl | ⟨i', rfl⟩
  · rw [oracleSources_znth_zero, prependBit_znth_zero one_lt_two]
    have hz1 : znth (z ⁀' 1) n = 1 := znth_append_last hz.1 1
    simp [lookupBitHFS, hz1]
  · have hi' : i' < n := lt_of_add_lt_add_left' (by rw [add_comm i' 1] at hi; exact hi)
    rw [add_comm i' 1, oracleSources_znth_succ n hi',
      prependBit_znth_succ one_lt_two z (by rwa [length_of_word hz]), norm_of_word hz]
    have hold : znth (z ⁀' 1) i' = znth z i' := znth_append_old hz.1 hi' 1
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hz.2 i' hi')) with h0 | h1
    · simp [lookupBitHFS, hold, h0]
    · simp [lookupBitHFS, hold, h1]

/-- Evaluating `testCircuitStruct (lh z)` on binary word `z` returns `1` iff `OVal param (prependBit 1 z) = 1`. -/
theorem evaluateCircuitVal_testCircuitStruct (param : V) {z : V} (hz : Word z) :
    evaluateCircuitVal OVal hO param (testCircuitStruct (lh z)) z =
      if OVal param (prependBit 1 z) = 1 then 1 else 0 := by
  set n := lh z
  set gs := testCircuitGates n
  have hin : ∀ k, k ≤ n → evalGatesIter OVal hO param z gs k = sliceWord z 0 k := by
    pi1_intro k
    case zero => intro _; simp [evalGatesIter, evalGatesConstruction]
    case succ k ih =>
      intro hk
      have hlt := lt_s hk
      rw [show evalGatesIter OVal hO param z gs (k + 1) =
            evalGatesIter OVal hO param z gs k ⁀' evalGateVal OVal param z (evalGatesIter OVal hO param z gs k) (znth gs k) by
            simp [evalGatesIter, evalGatesConstruction],
          ih (le_of_lt hlt), sliceWord_succ, zero_add, testCircuitGates_znth_input n hlt]
      congr 1
      rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hz.2 k hlt)) with h0 | h1
      · simp [evalGateVal, lookupBitHFS, h0]
      · simp [evalGateVal, lookupBitHFS, h1]
  have hvn : evalGatesIter OVal hO param z gs n = z := (hin n (le_refl _)).trans (sliceWord_self hz.1)
  have hvn1 : evalGatesIter OVal hO param z gs (n + 1) = z ⁀' 1 := by
    rw [show evalGatesIter OVal hO param z gs (n + 1) =
          evalGatesIter OVal hO param z gs n ⁀' evalGateVal OVal param z (evalGatesIter OVal hO param z gs n) (znth gs n) by
          simp [evalGatesIter, evalGatesConstruction],
        hvn, testCircuitGates_znth_verum]
    simp [evalGateVal]
  have hvn2 : evalGatesIter OVal hO param z gs (n + 2) =
      (z ⁀' 1) ⁀' (if OVal param (prependBit 1 z) = 1 then 1 else 0) := by
    rw [show n + 2 = (n + 1) + 1 by rw [← one_add_one_eq_two, add_assoc],
        show evalGatesIter OVal hO param z gs ((n + 1) + 1) =
          evalGatesIter OVal hO param z gs (n + 1) ⁀'
            evalGateVal OVal param z (evalGatesIter OVal hO param z gs (n + 1)) (znth gs (n + 1)) by
          simp [evalGatesIter, evalGatesConstruction],
        hvn1, testCircuitGates_znth_oracle]
    simp [evalGateVal, n, mapLookupHFS_oracleSources hz]
  have hs1 : Seq (z ⁀' 1) := hz.1.seqCons 1
  have hl1 : lh (z ⁀' 1) = n + 1 := by simp [hz.1, n]
  rw [evaluateCircuitVal, evalGatesVal]
  simp only [testCircuitStruct, coefficient_pack, exponent_pack, testCircuitGates_lh]
  rw [show testCircuitGates n = gs from rfl, hvn2]
  have hzlast : znth ((z ⁀' 1) ⁀' if OVal param (prependBit 1 z) = 1 then 1 else 0) (n + 1) =
      if OVal param (prependBit 1 z) = 1 then 1 else 0 := by
    simpa [hl1] using znth_append_last hs1 (if OVal param (prependBit 1 z) = 1 then (1 : V) else 0)
  rw [lookupBitHFS, hzlast]
  by_cases ho : OVal param (prependBit 1 z) = 1 <;> simp [ho]

/-- Satisfiability characterization of the fresh-block test circuit: `testCircuitHFS n` is satisfiable iff some length-`n` binary word `z` satisfies `OVal param (prependBit 1 z) = 1`. -/
theorem satBoolVal_testCircuitHFS (param n : V) :
    satBoolVal OVal hO param (testCircuitHFS n) = 1 ↔
      ∃ z : V, Word z ∧ lh z = n ∧ OVal param (prependBit 1 z) = 1 := by
  rw [satBoolVal_eq_one_iff]
  constructor
  · rintro ⟨c, hpc, z, hz, hlz, hev⟩
    rw [parseCircuitHFS_testCircuitHFS] at hpc
    have hc_eq : testCircuitStruct n = c := add_right_cancel hpc
    subst hc_eq
    have hlen : lh z = n := by simpa [testCircuitStruct] using hlz
    subst hlen
    rw [evaluateCircuitVal_testCircuitStruct OVal hO param hz] at hev
    by_cases ho : OVal param (prependBit 1 z) = 1
    · exact ⟨z, hz, rfl, ho⟩
    · simp [ho] at hev
  · rintro ⟨z, hz, rfl, ho⟩
    exact ⟨testCircuitStruct (lh z), parseCircuitHFS_testCircuitHFS _, z, hz,
      by simp [testCircuitStruct],
      by rw [evaluateCircuitVal_testCircuitStruct OVal hO param hz]; simp [ho]⟩

end WithOVal

end OracleCircuitInternal

/-! ## Trace-Based Circuit Satisfiability for Arbitrary First-Order Oracles in `Peano` -/

section OracleCircuitTierB

/-- First-order single-gate evaluation relation parameterized by an arbitrary unary arithmetic oracle formula `O` (not required to be `𝚺ᴬ₁`). -/
def evalGateRel (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  “b z vs g. ∃ tg i1 j2 is,
    !programDef.val tg g ∧ !coefficientDef.val i1 g ∧ !gIdx2Def.val j2 g ∧ !gSourcesDef.val is g ∧
    ((tg = 0 ∧ b = 0) ∨
     (tg ≠ 0 ∧ tg = 1 ∧ b = 1) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg = 2 ∧ !lookupBitHFSDef.val b z i1) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg = 3 ∧ ∃ b3, !lookupBitHFSDef.val b3 vs i1 ∧ !subDef.val b 1 b3) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg = 4 ∧ ∃ bl br,
       !lookupBitHFSDef.val bl vs i1 ∧ !lookupBitHFSDef.val br vs j2 ∧
       ((bl = 1 ∧ br = 1 ∧ b = 1) ∨ (¬(bl = 1 ∧ br = 1) ∧ b = 0))) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg ≠ 4 ∧ ∃ q,
       !mapLookupHFSDef.val q vs is ∧ ((!O q ∧ b = 1) ∨ (¬!O q ∧ b = 0))))”

/-- First-order formula asserting that `tr` is a valid `(k + 1)`-step HFS wire-value trace for evaluating gates `gs` on input `z` with oracle formula `O`. -/
def gateTraceAt (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  “k z gs tr. :Seq tr ∧ !lhDef.val (k + 1) tr ∧ !znthDef.val 0 tr 0 ∧
    ∀ s < k, ∃ vs vs' g b, !znthDef.val vs tr s ∧ !znthDef.val vs' tr (s + 1) ∧
      !znthDef.val g gs s ∧ !(evalGateRel O) b z vs g ∧ !seqConsDef.val vs' vs b”

/-- First-order circuit satisfiability formula relative to an arbitrary oracle formula `O`: `xs` parses to a well-formed circuit `c` admitting a satisfying input word `z` and valid evaluation trace. -/
def satFormula (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “xs. ∃ pc c vc gs lgs out z tr vs,
    !parseCircuitHFSDef.val pc xs ∧ pc ≠ 0 ∧ !subDef.val c pc 1 ∧
    !programDef.val vc c ∧ !coefficientDef.val gs c ∧ !lhDef.val lgs gs ∧ !exponentDef.val out c ∧
    !wordDef.val z ∧ !lhDef.val vc z ∧
    !(gateTraceAt O) lgs z gs tr ∧ !znthDef.val vs tr lgs ∧ !lookupBitHFSDef.val 1 vs out”

section TierBCircuitModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
/-- Model-level single-gate evaluation using the semantic truth predicate of an arbitrary oracle formula `O`. -/
noncomputable def evalGateProp (O : ArithmeticSemisentence 1) (z vs g : V) : V :=
  evalGateVal (fun _ q => if O.Evalb ![q] then 1 else 0) 0 z vs g

/-- Evaluation correctness of `evalGateRel O` against `evalGateProp O`. -/
@[simp] theorem evalGateRel_eval (O : ArithmeticSemisentence 1) (b z vs g : V) :
    (evalGateRel O).Evalb ![b, z, vs, g] ↔ b = evalGateProp O z vs g := by
  classical
  rw [evalGateRel]; eval_sigma; unfold evalGateProp evalGateVal gTag gIdx1; dsimp only
  exact ⟨by unfold_ex_bwd; exact (ite6_branch ex1_iff ex2_ite2_and ex1_ite_b01).mp (by assumption),
         by intro hr; intro_ex_eqs; exact (ite6_branch ex1_iff ex2_ite2_and ex1_ite_b01).mpr hr⟩

/-- Semantic predicate characterizing an HFS sequence `tr` of length `k + 1` recording prefix wire-value vectors during gate-by-gate evaluation under oracle `O`. -/
def IsGateTrace (O : ArithmeticSemisentence 1) (z gs k tr : V) : Prop :=
  Seq tr ∧ lh tr = k + 1 ∧ znth tr 0 = 0 ∧
    ∀ s < k, znth tr (s + 1) = znth tr s ⁀' evalGateProp O z (znth tr s) (znth gs s)

/-- Evaluation correctness of `gateTraceAt O` against `IsGateTrace O`. -/
@[simp] theorem gateTraceAt_eval (O : ArithmeticSemisentence 1) (k z gs tr : V) :
    (gateTraceAt O).Evalb ![k, z, gs, tr] ↔ IsGateTrace O z gs k tr := by
  simp only [gateTraceAt, IsGateTrace, Semiformula.Evalb]
  simp [Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four]
  intro _
  exact ⟨fun ⟨hl, hz, hst⟩ => ⟨hl.symm, hz.symm, hst⟩,
    fun ⟨hl, hz, hst⟩ => ⟨hl.symm, hz.symm, hst⟩⟩

/-- Evaluation correctness of `satFormula O` in any `𝗜𝚺₁` model. -/
@[simp] theorem satFormula_eval (O : ArithmeticSemisentence 1) (xs : V) :
    (satFormula O).Evalb ![xs] ↔
      ∃ c, parseCircuitHFS xs = c + 1 ∧
        ∃ z, Word z ∧ lh z = program c ∧
          ∃ tr, IsGateTrace O z (coefficient c) (lh (coefficient c)) tr ∧
            lookupBitHFS (znth tr (lh (coefficient c))) (exponent c) = 1 := by
  rw [satFormula]; eval_sigma; simp only [gateTraceAt_eval]
  constructor
  · rintro ⟨pc, c, vc, gs, lgs, out, z, tr, vs, rfl, hpc, rfl, rfl, rfl, rfl, rfl, hz, hlz, htr, rfl, h1⟩
    obtain ⟨c0, hc⟩ := succ_ne0 hpc; rw [hc, add_sub_self] at hlz htr h1
    exact ⟨c0, hc, z, hz, hlz.symm, tr, htr, h1.symm⟩
  · rintro ⟨c, hc, z, hz, hlz, tr, htr, h1⟩
    exact ⟨c + 1, c, program c, coefficient c, lh (coefficient c), exponent c, z, tr, znth tr (lh (coefficient c)),
      hc.symm, by simp, add_sub_self.symm, rfl, rfl, rfl, rfl, hz, hlz.symm, htr, rfl, h1.symm⟩

/-- Existence of gate-evaluation traces for any oracle formula `O` in models of `Peano` (using full first-order induction for arbitrary `O`). -/
theorem isGateTrace_exists [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) (z gs k : V) : ∃ tr, IsGateTrace O z gs k tr := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let F : ArithmeticSemisentence 3 := “k z gs. ∃ tr, !(gateTraceAt O) k z gs tr”
  have hF : ∀ n : V, F.Evalb ![n, z, gs] ↔ ∃ tr, IsGateTrace O z gs n tr := fun n => by
    simp [F, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
  apply (hF k).mp
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0, &0, &1] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ) (P := fun n : V => F.Evalb ![n, z, gs])
  · refine ⟨fun i => if i = 0 then z else gs, φ, by trivial, ?_⟩
    intro n; simp [φ, Semiformula.eval_rew, Matrix.fun_eq_vec_three, Empty.eq_elim]
  · apply (hF 0).mpr
    have hz0 : lh (0 : V) = 0 := PNP.ArithmeticTapeWords.hfs_length_zero
    exact ⟨(0 : V) ⁀' 0, sequence_zero.seqCons 0,
      by simpa [hz0] using sequence_zero.lh_seqCons (0 : V),
      by simpa [hz0] using znth_append_last sequence_zero (0 : V),
      fun s hs => not_lt0 hs⟩
  · intro n hn
    obtain ⟨tr, hseq, hlh, hz0, hstep⟩ := (hF n).mp hn
    apply (hF (n + 1)).mpr
    let vs' := znth tr n ⁀' evalGateProp O z (znth tr n) (znth gs n)
    refine ⟨tr ⁀' vs', hseq.seqCons vs', by simpa [hlh] using hseq.lh_seqCons vs',
      by rw [znth_append_old hseq (by rw [hlh]; exact lt_of_le_of_lt (z0 n) (lt_add_one n)), hz0], ?_⟩
    intro s hs
    rcases lt_sc hs with hlt | rfl
    · have hs1 : s < lh tr := by rw [hlh]; exact lt_trans hlt (lt_add_one n)
      have hs2 : s + 1 < lh tr := by rw [hlh]; exact add_lt_add_left hlt 1
      rw [znth_append_old hseq hs1, znth_append_old hseq hs2]; exact hstep s hlt
    · have hn_lt : s < lh tr := by rw [hlh]; exact lt_add_one s
      rw [znth_append_old hseq hn_lt, show znth (tr ⁀' vs') (s + 1) = vs' from hlh ▸ znth_append_last hseq vs']

/-- Short-query congruence for gate traces: if `O₁` and `O₂` agree on all words of length `< L` and every oracle gate queries length `< L`, their traces agree entrywise. -/
theorem isGateTrace_congr {O₁ O₂ : ArithmeticSemisentence 1} {z gs k tr₁ tr₂ vc L : V}
    (h₁ : IsGateTrace O₁ z gs k tr₁) (h₂ : IsGateTrace O₂ z gs k tr₂) (hk : k ≤ lh gs)
    (hwf : ∀ s < lh gs, GateValidHFS vc s (znth gs s))
    (hshort : ∀ s < lh gs, gTag (znth gs s) = 5 → lh (gSources (znth gs s)) < L)
    (hag : ∀ q : V, Word q → lh q < L → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) :
    ∀ s, s ≤ k → znth tr₁ s = znth tr₂ s := by
  pi1_intro s
  case zero => intro _; exact h₁.2.2.1.trans h₂.2.2.1.symm
  case succ s ih =>
    intro hs
    have hlt := lt_s hs
    have hslt : s < lh gs := lt_of_lt_of_le hlt hk
    rw [h₁.2.2.2 s hlt, h₂.2.2.2 s hlt, ih (le_of_lt hlt)]
    congr 1
    classical
    exact evalGateVal_congr_oracle (fun t5 => by
      simp only [ite10_iff]; exact hag _ (mapLookupHFS_word _ _) (by rw [mapLookupHFS_lh]; exact hshort s hslt t5)) (gate_tag5 (hwf s hslt))

/-- Uniqueness of the wire-value entries in any two valid gate traces for the same oracle `O`, input `z`, and gate list `gs`. -/
theorem isGateTrace_unique {O : ArithmeticSemisentence 1} {z gs k tr₁ tr₂ : V}
    (h₁ : IsGateTrace O z gs k tr₁) (h₂ : IsGateTrace O z gs k tr₂) :
    ∀ s, s ≤ k → znth tr₁ s = znth tr₂ s := by
  pi1_intro s
  case zero => intro _; exact h₁.2.2.1.trans h₂.2.2.1.symm
  case succ s ih =>
    intro hs
    have hlt := lt_s hs
    rw [h₁.2.2.2 s hlt, h₂.2.2.2 s hlt, ih (le_of_lt hlt)]

/-- Trace-to-primitive-recursion bridge: whenever an arbitrary oracle formula `O` agrees with a `𝚺ᴬ₁` oracle function `OVal param` on queries `< L`, the trace agrees with `evalGatesIter`. -/
theorem isGateTrace_eq_evalGatesIter {O : ArithmeticSemisentence 1}
    (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param z gs k tr vc L : V}
    (htr : IsGateTrace O z gs k tr) (hk : k ≤ lh gs)
    (hwf : ∀ s < lh gs, GateValidHFS vc s (znth gs s))
    (hshort : ∀ s < lh gs, gTag (znth gs s) = 5 → lh (gSources (znth gs s)) < L)
    (hag : ∀ q : V, Word q → lh q < L → (O.Evalb ![q] ↔ OVal param q = 1)) :
    ∀ s, s ≤ k → znth tr s = evalGatesIter OVal hO param z gs s := by
  pi1_intro s
  case zero => intro _; simp [evalGatesIter, evalGatesConstruction, htr.2.2.1]
  case succ s ih =>
    intro hs
    have hlt := lt_s hs
    have hslt : s < lh gs := lt_of_lt_of_le hlt hk
    rw [htr.2.2.2 s hlt, show evalGatesIter OVal hO param z gs (s + 1) =
          evalGatesIter OVal hO param z gs s ⁀'
            evalGateVal OVal param z (evalGatesIter OVal hO param z gs s) (znth gs s) by
          simp [evalGatesIter, evalGatesConstruction],
        ih (le_of_lt hlt)]
    congr 1
    classical
    exact evalGateVal_congr_oracle (fun t5 => by
      simp only [ite10_iff]; exact hag _ (mapLookupHFS_word _ _) (by rw [mapLookupHFS_lh]; exact hshort s hslt t5)) (gate_tag5 (hwf s hslt))

/-- Short-query congruence for `satFormula`: if `O₁` and `O₂` agree on all words of length `< wlen xs`, then `(satFormula O₁).Evalb ![xs] ↔ (satFormula O₂).Evalb ![xs]` in any model of `Peano`. -/
theorem satFormula_congr_short [V↓[ℒₒᵣ] ⊧* Peano] {O₁ O₂ : ArithmeticSemisentence 1} {xs : V}
    (hag : ∀ q : V, Word q → lh q < wlen xs → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) :
    (satFormula O₁).Evalb ![xs] ↔ (satFormula O₂).Evalb ![xs] := by
  rw [satFormula_eval, satFormula_eval]
  refine exists_congr fun c => and_congr_right fun hpc => exists_congr fun z => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  obtain ⟨hwf, _, hshort⟩ := parseCircuitHFS_spec hpc
  constructor
  · rintro ⟨tr₁, htr₁, h1⟩
    obtain ⟨tr₂, htr₂⟩ := isGateTrace_exists O₂ z (coefficient c) (lh (coefficient c))
    have heq := isGateTrace_congr htr₁ htr₂ (le_refl _) hwf.2 (fun s hs ht => (hshort s hs ht).2) hag
      (lh (coefficient c)) (le_refl _)
    exact ⟨tr₂, htr₂, heq ▸ h1⟩
  · rintro ⟨tr₂, htr₂, h2⟩
    obtain ⟨tr₁, htr₁⟩ := isGateTrace_exists O₁ z (coefficient c) (lh (coefficient c))
    have heq := isGateTrace_congr htr₁ htr₂ (le_refl _) hwf.2 (fun s hs ht => (hshort s hs ht).2) hag
      (lh (coefficient c)) (le_refl _)
    exact ⟨tr₁, htr₁, heq.symm ▸ h2⟩

/-- Bridge between trace-based `satFormula O` and `𝚺ᴬ₁`-definable `satBoolVal OVal` when `O` and `OVal param` agree on words shorter than `wlen xs`. -/
theorem satFormula_iff_satBoolVal [V↓[ℒₒᵣ] ⊧* Peano] {O : ArithmeticSemisentence 1}
    (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param xs : V}
    (hag : ∀ q : V, Word q → lh q < wlen xs → (O.Evalb ![q] ↔ OVal param q = 1)) :
    (satFormula O).Evalb ![xs] ↔ satBoolVal OVal hO param xs = 1 := by
  rw [satFormula_eval, satBoolVal_eq_one_iff]
  refine exists_congr fun c => and_congr_right fun hpc => exists_congr fun z => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  obtain ⟨hwf, _, hshort⟩ := parseCircuitHFS_spec hpc
  obtain ⟨tr, htr⟩ := isGateTrace_exists O z (coefficient c) (lh (coefficient c))
  have heq := isGateTrace_eq_evalGatesIter OVal hO htr (le_refl _) hwf.2
    (fun s hs ht => (hshort s hs ht).2) hag (lh (coefficient c)) (le_refl _)
  constructor
  · rintro ⟨tr', htr', h1⟩
    have hu := isGateTrace_unique htr' htr (lh (coefficient c)) (le_refl _)
    simpa [evaluateCircuitVal, evalGatesVal, ← heq, ← hu] using h1
  · intro hev
    exact ⟨tr, htr, by simpa [evaluateCircuitVal, evalGatesVal, ← heq] using hev⟩

open scoped Classical in
/-- Model-level characterization of `(satFormula O).Evalb ![testCircuitHFS n]`: holds iff some length-`n` binary word `z` satisfies `O` on `1 · z`. -/
theorem satFormula_testCircuitHFS [V↓[ℒₒᵣ] ⊧* Peano] (O : ArithmeticSemisentence 1) (n : V) :
    (satFormula O).Evalb ![testCircuitHFS n] ↔
      ∃ z : V, Word z ∧ lh z = n ∧ O.Evalb ![prependBit 1 z] := by
  rw [satFormula_eval]
  have eval_tr : ∀ n' z tr : V, Word z → lh z = n' →
      IsGateTrace O z (testCircuitGates n') (n' + 2) tr →
      (lookupBitHFS (znth tr (n' + 2)) (n' + 1) = 1 ↔ O.Evalb ![prependBit 1 z]) := by
    intro n' z tr hz hlen htr
    subst hlen
    have hin : ∀ k, k ≤ lh z → znth tr k = sliceWord z 0 k := by
      pi1_intro k
      case zero => intro _; simp [htr.2.2.1]
      case succ k ih =>
        intro hk
        have hlt := lt_s hk
        have hk2 : k < lh z + 2 := lt_trans hlt (lt_add_of_pos_right _ t2)
        rw [htr.2.2.2 k hk2, ih (le_of_lt hlt), sliceWord_succ, zero_add, testCircuitGates_znth_input _ hlt]
        congr 1
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hz.2 k hlt)) with h0 | h1
        · simp [evalGateProp, evalGateVal, lookupBitHFS, h0]
        · simp [evalGateProp, evalGateVal, lookupBitHFS, h1]
    have hvn : znth tr (lh z) = z := (hin (lh z) (le_refl _)).trans (sliceWord_self hz.1)
    have hvn1 : znth tr (lh z + 1) = z ⁀' 1 := by
      rw [htr.2.2.2 (lh z) (lt_add_of_pos_right _ t2), hvn, testCircuitGates_znth_verum]
      simp [evalGateProp, evalGateVal]
    have h12 : (lh z + 1) + 1 = lh z + 2 := by rw [add_assoc, one_add_one_eq_two]
    have hvn2 : znth tr (lh z + 2) =
        (z ⁀' 1) ⁀' (if O.Evalb ![prependBit 1 z] then 1 else 0) := by
      rw [← h12, htr.2.2.2 (lh z + 1) (h12 ▸ lt_add_one _), hvn1, testCircuitGates_znth_oracle]
      simp [evalGateProp, evalGateVal, mapLookupHFS_oracleSources hz]
    classical
    have hs1 : Seq (z ⁀' 1) := hz.1.seqCons 1
    have hl1 : lh (z ⁀' 1) = lh z + 1 := by simp [hz.1]
    rw [hvn2]
    have hzlast : znth ((z ⁀' 1) ⁀' if O.Evalb ![prependBit 1 z] then 1 else 0) (lh z + 1) =
        if O.Evalb ![prependBit 1 z] then 1 else 0 := by
      simpa [hl1] using znth_append_last hs1 (if O.Evalb ![prependBit 1 z] then (1 : V) else 0)
    rw [lookupBitHFS, hzlast]
    by_cases ho : O.Evalb ![prependBit 1 z] <;> simp [ho]
  constructor
  · rintro ⟨c, hpc, z, hz, hlz, tr, htr, h1⟩
    rw [parseCircuitHFS_testCircuitHFS] at hpc
    have hc_eq : testCircuitStruct n = c := add_right_cancel hpc
    subst hc_eq
    have hlen : lh z = n := by simpa [testCircuitStruct] using hlz
    have htr' : IsGateTrace O z (testCircuitGates n) (n + 2) tr := by simpa [testCircuitStruct] using htr
    have h1' : lookupBitHFS (znth tr (n + 2)) (n + 1) = 1 := by simpa [testCircuitStruct] using h1
    exact ⟨z, hz, hlen, (eval_tr n z tr hz hlen htr').mp h1'⟩
  · rintro ⟨z, hz, hlen, ho⟩
    obtain ⟨tr, htr⟩ := isGateTrace_exists O z (testCircuitGates n) (n + 2)
    refine ⟨testCircuitStruct n, parseCircuitHFS_testCircuitHFS n, z, hz,
      by simp [testCircuitStruct, hlen], tr, by simpa [testCircuitStruct] using htr, ?_⟩
    simpa [testCircuitStruct] using (eval_tr n z tr hz hlen htr).mpr ho

end TierBCircuitModel

/-- `Peano` theorem: wordwise-equivalent oracle formulas induce equivalent circuit satisfiability formulas `satFormula O₁ ↔ satFormula O₂`. -/
theorem pa_sat_transport (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“(∀ q, !wordDef.val q → (!O₁ q ↔ !O₂ q)) → ∀ xs, (!(satFormula O₁) xs ↔ !(satFormula O₂) xs)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ (h : ∀ q : M, Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) (xs : M), (satFormula O₁).Evalb ![xs] ↔ (satFormula O₂).Evalb ![xs] by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, -satFormula_eval] using this
  exact fun hag _ => satFormula_congr_short fun q hq _ => hag q hq

/-- `Peano` theorem: local short-query transport of `satFormula` on `xs` when `O₁` and `O₂` agree on all binary words shorter than `wlen xs`. -/
theorem pa_sat_transport_short (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ xs, (∀ q, !wordDef.val q → ∀ lq lx, !lhDef.val lq q → !WordNormalization.lengthDef.val lx xs → lq < lx → (!O₁ q ↔ !O₂ q)) →
      (!(satFormula O₁) xs ↔ !(satFormula O₂) xs)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ (xs : M), (∀ q : M, Word q → lh q < wlen xs → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) →
      ((satFormula O₁).Evalb ![xs] ↔ (satFormula O₂).Evalb ![xs]) by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two, -satFormula_eval] using this
  exact fun _ hag => satFormula_congr_short hag

/-- `Peano` theorem: whenever an oracle formula `O` agrees wordwise with a `𝚺ᴬ₁`-defined oracle `OValDef`, `satFormula O` agrees with `satBoolValDef OValDef`. -/
theorem pa_sat_agrees_defined (O : ArithmeticSemisentence 1) (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hdef : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      ∃ OVal : V → V → V, 𝚺ᴬ₁-Function₂[V] OVal via OValDef) :
    Peano ⊢ (“∀ param, (∀ q, !wordDef.val q → (!O q ↔ !OValDef.val 1 param q)) →
      ∀ xs, (!(satFormula O) xs ↔ !(satBoolValDef OValDef).val 1 param xs)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨OVal, hO⟩ := hdef (V := M)
  suffices ∀ (param : M) (hag : ∀ q : M, Word q → (O.Evalb ![q] ↔ 1 = OVal param q)) (xs : M),
      (satFormula O).Evalb ![xs] ↔ 1 = satBoolVal OVal hO param xs by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_three, hO.iff, (satBoolVal_defined OVal hO).iff, -satFormula_eval] using this
  intro param hag xs
  exact (satFormula_iff_satBoolVal OVal hO (fun q hq _ => (hag q hq).trans eq_comm)).trans eq_comm

/-- `Peano` theorem: the fresh-block test circuit `testCircuitHFS n` is satisfiable under `O` iff some length-`n` binary word `z` has `O (1 · z)`. -/
theorem pa_testCircuit_sat (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ n x, !testCircuitHFSDef.val x n →
      (!(satFormula O) x ↔ ∃ z, !wordDef.val z ∧ !lhDef.val n z ∧
        ∃ q, !prependBitDef.val q 1 z ∧ !O q)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ n : M, (satFormula O).Evalb ![testCircuitHFS n] ↔
      ∃ z : M, Word z ∧ n = lh z ∧ O.Evalb ![prependBit 1 z] by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, -satFormula_eval] using this
  intro n
  exact (satFormula_testCircuitHFS O n).trans
    (exists_congr fun z => and_congr_right fun _ => and_congr_left fun _ => eq_comm)

end OracleCircuitTierB

/-! ## Standard `Nat` Correspondence for Oracle Circuits -/

section OracleCircuitNat
open PNP.OracleCircuit

/-- Encodes a `List Nat` as an HFS sequence in `Nat` by iterated `seqCons`. -/
noncomputable def encodeNatList (ns : List Nat) : Nat := ns.foldl (fun acc x => (acc ⁀' x : Nat)) 0

private theorem encodeNatList_append_singleton (ns : List Nat) (x : Nat) :
    encodeNatList (ns ++ [x]) = ((encodeNatList ns : Nat) ⁀' x : Nat) := by simp [encodeNatList]

/-- `encodeNatList ns` is always a valid HFS sequence. -/
theorem encodeNatList_seq (ns : List Nat) : Seq (encodeNatList ns : Nat) := by
  induction ns using List.reverseRecOn with
  | nil => simp [encodeNatList, sequence_zero]
  | append_singleton ns x ih => rw [encodeNatList_append_singleton]; exact ih.seqCons x

/-- The HFS sequence length of `encodeNatList ns` equals `ns.length`. -/
@[simp] theorem encodeNatList_lh (ns : List Nat) : (lh (encodeNatList ns : Nat) : Nat) = ns.length := by
  induction ns using List.reverseRecOn with
  | nil => simp [encodeNatList]
  | append_singleton ns x ih =>
      rw [encodeNatList_append_singleton, (encodeNatList_seq ns).lh_seqCons, ih, List.length_append]; rfl

/-- For `i < ns.length`, entry `i` of `encodeNatList ns` equals `ns[i]`. -/
theorem encodeNatList_znth (ns : List Nat) {i : Nat} (hi : i < ns.length) :
    (znth (encodeNatList ns : Nat) i : Nat) = ns[i] := by
  induction ns using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton ns x ih =>
      rw [List.length_append, List.length_singleton] at hi
      rw [encodeNatList_append_singleton]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [znth_append_old (encodeNatList_seq ns) (by simpa using hlt), ih hlt, List.getElem_append_left hlt]
      · simpa [encodeNatList_lh] using znth_append_last (encodeNatList_seq ns) x

/-- Maps a concrete `OracleCircuit.Gate` to its packed HFS gate code in `Nat`. -/
noncomputable def encodeGateNat : Gate → Nat
  | .falsum => packGate (V := Nat) 0 0 0 0
  | .verum => packGate (V := Nat) 1 0 0 0
  | .input i => packGate (V := Nat) 2 i 0 0
  | .neg i => packGate (V := Nat) 3 i 0 0
  | .conj i j => packGate (V := Nat) 4 i j 0
  | .oracle is => packGate (V := Nat) 5 0 0 (encodeNatList is)

/-- Maps a concrete `OracleCircuit.Circuit` to its packed HFS circuit code `pack varCount gates output` in `Nat`. -/
noncomputable def encodeCircuitNat (c : Circuit) : Nat :=
  pack (V := Nat) c.varCount (encodeNatList (c.gates.map encodeGateNat)) c.output

/-- Every gate produced by `encodeGateNat` satisfies `CanonicalGateHFS`. -/
theorem encodeGateNat_canonical (g : Gate) : CanonicalGateHFS (V := Nat) (encodeGateNat g) := by
  cases g with
  | falsum => exact Or.inl rfl
  | verum => exact Or.inr (Or.inl rfl)
  | input i => exact Or.inr (Or.inr (Or.inl ⟨by simp [encodeGateNat], by unfold encodeGateNat; simp; rfl⟩))
  | neg i => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [encodeGateNat], by unfold encodeGateNat; simp; rfl⟩)))
  | conj i j => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [encodeGateNat], by unfold encodeGateNat; simp; rfl⟩))))
  | oracle is =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simp [encodeGateNat], by simpa [encodeGateNat] using encodeNatList_seq is, by unfold encodeGateNat; simp; rfl⟩))))

/-- Every circuit produced by `encodeCircuitNat` satisfies `CanonicalCircuitHFS`. -/
theorem encodeCircuitNat_canonical (c : Circuit) :
    CanonicalCircuitHFS (V := Nat) (encodeCircuitNat c) := by
  refine ⟨by simpa [encodeCircuitNat] using encodeNatList_seq _, fun k hk => ?_⟩
  simp only [encodeCircuitNat, coefficient_pack, encodeNatList_lh, List.length_map] at hk ⊢
  have hlt : k < c.gates.length := hk
  rw [encodeNatList_znth (c.gates.map encodeGateNat) (by simpa using hlt), List.getElem_map]
  exact encodeGateNat_canonical _

/-- `GateValidHFS` on `encodeGateNat g` agrees with `Gate.valid`. -/
theorem encodeGateNat_valid (vc pr : Nat) (g : Gate) :
    GateValidHFS (V := Nat) vc pr (encodeGateNat g) ↔ g.valid vc pr = true := by
  cases g with
  | falsum | verum => simp [GateValidHFS, encodeGateNat, Gate.valid]
  | input i => simp [GateValidHFS, encodeGateNat, Gate.valid]
  | neg i => simp [GateValidHFS, encodeGateNat, Gate.valid]
  | conj i j => simp [GateValidHFS, encodeGateNat, Gate.valid]
  | oracle is =>
      simp only [GateValidHFS, encodeGateNat, gTag_packGate, gSources_packGate, encodeNatList_lh,
        Gate.valid, List.all_eq_true, decide_eq_true_eq]
      norm_num
      exact ⟨fun h x hx => by
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
          simpa [encodeNatList_znth is hm] using h m hm,
        fun h m hm => by simpa [encodeNatList_znth is hm] using h is[m] (List.getElem_mem hm)⟩

/-- `WellFormedHFS` on `encodeCircuitNat c` agrees with `Circuit.WellFormed`. -/
theorem encodeCircuitNat_wellFormed (c : Circuit) :
    WellFormedHFS (V := Nat) (encodeCircuitNat c) ↔ c.WellFormed := by
  unfold WellFormedHFS Circuit.WellFormed encodeCircuitNat
  simp only [program_pack, coefficient_pack, exponent_pack, encodeNatList_lh, List.length_map]
  refine and_congr (Iff.rfl) ?_
  exact ⟨fun h ⟨k, hk⟩ => (encodeGateNat_valid c.varCount k c.gates[k]).mp
      (by simpa [encodeNatList_znth (c.gates.map encodeGateNat) (by simpa using hk)] using h k hk),
    fun h k hk => by
      have hk' : k < c.gates.length := hk
      rw [encodeNatList_znth (c.gates.map encodeGateNat) (by simpa using hk'), List.getElem_map]
      exact (encodeGateNat_valid c.varCount k c.gates[k]).mpr (h ⟨k, hk'⟩)⟩

private theorem mkBits3_nat (b0 b1 b2 : Bool) :
    mkBits3 (V := Nat) (if b0 then 1 else 0) (if b1 then 1 else 0) (if b2 then 1 else 0) =
      encodeWordNat [b0, b1, b2] := by rw [encodeWordNat_eq]; rfl

private theorem encodeFieldsFrom_nat (xs : List Bool) (is : List Nat) :
    encodeFieldsFrom (V := Nat) (encodeWordNat xs) (encodeNatList is) is.length =
      encodeWordNat (xs ++ fields is) := by
  suffices ∀ k (hk : k ≤ is.length),
      encodeFieldsFrom (V := Nat) (encodeWordNat xs) (encodeNatList is) k =
        encodeWordNat (xs ++ fields (is.take k)) from by
    simpa using this is.length (Nat.le_refl _)
  intro k; induction k with
  | zero => intro _; simp [fields]
  | succ k ih =>
      intro hk
      have hlt : k < is.length := Nat.lt_of_succ_le hk
      have htake : is.take (k + 1) = is.take k ++ [is[k]] := List.take_succ_eq_append_getElem hlt
      unfold fields
      rw [htake, List.flatMap_append, encodeFieldsFrom_succ, ih (Nat.le_of_lt hlt),
        encodeNatList_znth is hlt, appendUnary_encodeWordNat]
      simp [fields, List.append_assoc]

private theorem encodeGateFrom_nat (xs : List Bool) (g : Gate) :
    encodeGateFrom (V := Nat) (encodeWordNat xs) (encodeGateNat g) =
      encodeWordNat (xs ++ encodeGate g) := by
  cases g with
  | falsum =>
      have ht : tag3HFS (V := Nat) 0 = encodeWordNat [false, false, false] := by
        simpa [tag3HFS] using mkBits3_nat false false false
      simp [encodeGateNat, encodeGateFrom, ht, concatWord_encodeWordNat, encodeGate]
  | verum =>
      have ht : tag3HFS (V := Nat) 1 = encodeWordNat [false, false, true] := by
        simpa [tag3HFS] using mkBits3_nat false false true
      simp [encodeGateNat, encodeGateFrom, ht, concatWord_encodeWordNat, encodeGate]
  | input i =>
      have ht : tag3HFS (V := Nat) 2 = encodeWordNat [false, true, false] := by
        simpa [tag3HFS] using mkBits3_nat false true false
      simp [encodeGateNat, encodeGateFrom, ht, concatWord_encodeWordNat, appendUnary_encodeWordNat,
        encodeGate, List.append_assoc]
  | neg i =>
      have ht : tag3HFS (V := Nat) 3 = encodeWordNat [false, true, true] := by
        simpa [tag3HFS] using mkBits3_nat false true true
      simp [encodeGateNat, encodeGateFrom, ht, concatWord_encodeWordNat, appendUnary_encodeWordNat,
        encodeGate, List.append_assoc]
  | conj i j =>
      have ht : tag3HFS (V := Nat) 4 = encodeWordNat [true, false, false] := by
        simpa [tag3HFS] using mkBits3_nat true false false
      simp [encodeGateNat, encodeGateFrom, ht, concatWord_encodeWordNat, appendUnary_encodeWordNat,
        encodeGate, List.append_assoc]
  | oracle is =>
      have ht : tag3HFS (V := Nat) 5 = encodeWordNat [true, false, true] := by
        simpa [tag3HFS] using mkBits3_nat true false true
      unfold encodeGateFrom encodeGateNat
      dsimp only
      rw [gTag_packGate, gSources_packGate]
      norm_num
      simp [ht, concatWord_encodeWordNat, appendUnary_encodeWordNat,
        encodeFieldsFrom_nat, encodeGate, List.append_assoc]

private theorem encodeGatesFrom_nat (xs : List Bool) (gs : List Gate) :
    encodeGatesFrom (V := Nat) (encodeWordNat xs) (encodeNatList (gs.map encodeGateNat)) gs.length =
      encodeWordNat (xs ++ encodeGates gs) := by
  suffices ∀ k (hk : k ≤ gs.length),
      encodeGatesFrom (V := Nat) (encodeWordNat xs) (encodeNatList (gs.map encodeGateNat)) k =
        encodeWordNat (xs ++ encodeGates (gs.take k)) from by
    simpa using this gs.length (Nat.le_refl _)
  intro k; induction k with
  | zero => intro _; simp [encodeGates]
  | succ k ih =>
      intro hk
      have hlt : k < gs.length := Nat.lt_of_succ_le hk
      have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hlt
      unfold encodeGates
      rw [htake, List.flatMap_append, encodeGatesFrom_succ, ih (Nat.le_of_lt hlt),
        encodeNatList_znth (gs.map encodeGateNat) (by simpa using hlt), List.getElem_map,
        encodeGateFrom_nat]
      simp [encodeGates, List.append_assoc]

/-- On `Nat`, `encodeCircuitHFS (encodeCircuitNat c)` agrees with `encodeWordNat (OracleCircuit.encode c)`. -/
theorem encodeCircuitHFS_nat (c : Circuit) :
    encodeCircuitHFS (V := Nat) (encodeCircuitNat c) = encodeWordNat (encode c) := by
  have he0 : (0 : Nat) = encodeWordNat [] := by rw [encodeWordNat_eq]; rfl
  dsimp only [encodeCircuitHFS, encodeCircuitNat]
  simp only [program_pack, coefficient_pack, exponent_pack, encodeNatList_lh, List.length_map]
  conv_lhs => rw [he0]
  rw [appendUnary_encodeWordNat, appendUnary_encodeWordNat, appendUnary_encodeWordNat, encodeGatesFrom_nat]
  simp [encode, List.append_assoc]

private noncomputable def decodeGateNat (g : Nat) : Gate :=
  let tg : Nat := gTag (V := Nat) g
  if tg = 0 then .falsum
  else if tg = 1 then .verum
  else if tg = 2 then .input (gIdx1 (V := Nat) g)
  else if tg = 3 then .neg (gIdx1 (V := Nat) g)
  else if tg = 4 then .conj (gIdx1 (V := Nat) g) (gIdx2 (V := Nat) g)
  else .oracle ((List.range (lh (V := Nat) (gSources (V := Nat) g))).map (znth (V := Nat) (gSources (V := Nat) g)))

private theorem encodeNatList_range_znth {s : Nat} (hs : Seq s) :
    encodeNatList ((List.range (lh (V := Nat) s)).map (znth (V := Nat) s)) = s := by
  set ns := (List.range (lh (V := Nat) s)).map (znth (V := Nat) s)
  have h1 := encodeNatList_seq ns
  have hlen : (lh (encodeNatList ns : Nat) : Nat) = lh (V := Nat) s := by simp [ns]
  apply h1.lh_ext hs hlen
  intro i a b ha hb
  have hi : i < lh (V := Nat) s := hs.lt_lh_of_mem hb
  rw [← h1.znth_eq_of_mem ha, ← hs.znth_eq_of_mem hb, encodeNatList_znth ns (by simpa [ns] using hi)]
  simp [ns, hi]

private theorem encodeGateNat_decodeGateNat {g : Nat} (hcan : CanonicalGateHFS (V := Nat) g) :
    encodeGateNat (decodeGateNat g) = g := by
  rcases hcan with rfl | rfl | ⟨ht, hg⟩ | ⟨ht, hg⟩ | ⟨ht, hg⟩ | ⟨ht, hseq, hg⟩
  · simp [decodeGateNat, encodeGateNat]
  · simp [decodeGateNat, encodeGateNat]
  · simp [decodeGateNat, encodeGateNat, ht]; exact hg.symm
  · simp [decodeGateNat, encodeGateNat, ht]; exact hg.symm
  · simp [decodeGateNat, encodeGateNat, ht]; exact hg.symm
  · simp [decodeGateNat, encodeGateNat, ht, encodeNatList_range_znth hseq]; exact hg.symm

private noncomputable def decodeCircuitNat (c : Nat) : Circuit :=
  ⟨program (V := Nat) c,
   (List.range (lh (V := Nat) (coefficient (V := Nat) c))).map
     (fun k => decodeGateNat (znth (V := Nat) (coefficient (V := Nat) c) k)),
   exponent (V := Nat) c⟩

private theorem encodeCircuitNat_decodeCircuitNat {c : Nat} (hcan : CanonicalCircuitHFS (V := Nat) c) :
    encodeCircuitNat (decodeCircuitNat c) = c := by
  unfold encodeCircuitNat decodeCircuitNat
  have hgs : encodeNatList (((List.range (lh (V := Nat) (coefficient (V := Nat) c))).map
      (fun k => decodeGateNat (znth (V := Nat) (coefficient (V := Nat) c) k))).map encodeGateNat) =
      coefficient (V := Nat) c := by
    rw [List.map_map]
    have hmap : (List.range (lh (V := Nat) (coefficient (V := Nat) c))).map
        (encodeGateNat ∘ fun k => decodeGateNat (znth (V := Nat) (coefficient (V := Nat) c) k)) =
        (List.range (lh (V := Nat) (coefficient (V := Nat) c))).map (znth (V := Nat) (coefficient (V := Nat) c)) :=
      List.map_congr_left fun k hk => encodeGateNat_decodeGateNat (hcan.2 k (List.mem_range.mp hk))
    rw [hmap, encodeNatList_range_znth hcan.1]
  rw [hgs, pack_projections]

/-- On `Nat`, `parseCircuitHFS (encodeWordNat xs)` matches `OracleCircuit.parse xs` (returning `0` on `none` and `encodeCircuitNat c + 1` on `some c`). -/
theorem parseCircuitHFS_encodeWordNat (xs : List Bool) :
    parseCircuitHFS (V := Nat) (encodeWordNat xs) =
      match parse xs with
      | none => 0
      | some c => encodeCircuitNat c + 1 := by
  cases hp : parse xs with
  | some c =>
      have hwf := parse_wellFormed xs c hp
      have heq := parse_sound xs c hp
      subst heq
      rw [← encodeCircuitHFS_nat c, parseCircuitHFS_encodeCircuitHFS (encodeCircuitNat_canonical c)]
      simp [(encodeCircuitNat_wellFormed c).mpr hwf]
  | none =>
      rcases zero_or_succ (parseCircuitHFS (V := Nat) (encodeWordNat xs)) with h0 | ⟨c0, hc0⟩
      · exact h0
      · obtain ⟨hcan, hwf, hnorm⟩ := parseCircuitHFS_sound hc0
        have hxs_w : Word (encodeWordNat xs : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word xs
        let c := decodeCircuitNat c0
        have hc_eq := encodeCircuitNat_decodeCircuitNat hcan
        rw [norm_of_word hxs_w, ← hc_eq, encodeCircuitHFS_nat] at hnorm
        have hxs := encodeWordNat_injective hnorm
        have hwf_c : c.WellFormed := (encodeCircuitNat_wellFormed c).mp (hc_eq.symm ▸ hwf)
        rw [hxs, parse_encode c hwf_c] at hp
        contradiction

@[simp] private theorem sub_nat_eq (a b : Nat) :
    @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) a b =
      @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) a b :=
  ((Arithmetic.sub_eq_iff (V := Nat)).mpr
    ⟨fun h => by
       cases Nat.lt_or_ge a b with
       | inl hlt => rcases h with rfl | hgt; exact (Nat.lt_irrefl _ hlt).elim; exact (Nat.lt_asymm hlt hgt).elim
       | inr hge => exact (Nat.add_sub_of_le hge).symm,
     fun h => Nat.sub_eq_zero_of_le (Nat.le_of_lt (show a < b from h))⟩).symm

private theorem lookupBitHFS_encodeWordNat (vs : List Bool) (i : Nat) :
    lookupBitHFS (V := Nat) (encodeWordNat vs) i = if lookup vs i then 1 else 0 := by
  by_cases hi : i < vs.length
  · rw [lookupBitHFS, znth_encodeWordNat vs hi]
    cases h : vs[i] <;> simp [lookup, hi, h]
  · have hlh : (lh (encodeWordNat vs : Nat) : Nat) = vs.length := by
      simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) vs
    have hge : @LE.le Nat instLE_foundation (lh (V := Nat) (encodeWordNat vs)) i :=
      hlh ▸ Nat.eq_or_lt_of_le (Nat.not_lt.mp hi)
    have hz : znth (V := Nat) (encodeWordNat vs) i = 0 := znth_prop_not (Or.inr hge)
    simp [lookupBitHFS, hz, lookup, List.getElem?_eq_none (Nat.not_lt.mp hi)]

private theorem mapLookupHFS_nat (vs : List Bool) (is : List Nat) :
    mapLookupHFS (V := Nat) (encodeWordNat vs) (encodeNatList is) =
      encodeWordNat (is.map (lookup vs)) := by
  have hw1 := mapLookupHFS_word (V := Nat) (encodeWordNat vs) (encodeNatList is)
  have hw2 : Word (encodeWordNat (is.map (lookup vs)) : Nat) := by
    rw [encodeWordNat_eq]; exact encodeWord_word _
  have hl2 : (lh (encodeWordNat (is.map (lookup vs)) : Nat) : Nat) = is.length := by
    simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) (is.map (lookup vs))
  apply hw1.1.lh_ext hw2.1 (by simp [hl2])
  intro i a b ha hb
  have hi : i < is.length := by simpa [hl2] using hw2.1.lt_lh_of_mem hb
  rw [← hw1.1.znth_eq_of_mem ha, ← hw2.1.znth_eq_of_mem hb,
    mapLookupHFS_znth _ _ (by simpa using hi), encodeNatList_znth is hi,
    znth_encodeWordNat (is.map (lookup vs)) (by simpa using hi),
    List.getElem_map, lookupBitHFS_encodeWordNat]

private theorem evalGateVal_nat (OVal : Nat → Nat → Nat) (param : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (z vs : List Bool) (g : Gate) :
    evalGateVal OVal param (encodeWordNat z) (encodeWordNat vs) (encodeGateNat g) =
      if g.eval A z vs then 1 else 0 := by
  cases g with
  | falsum => simp [evalGateVal, encodeGateNat, Gate.eval]
  | verum => simp [evalGateVal, encodeGateNat, Gate.eval]
  | input i =>
      by_cases h : lookup z i = true <;>
        simp [evalGateVal, encodeGateNat, lookupBitHFS_encodeWordNat, Gate.eval, h]
  | neg i =>
      by_cases h : lookup vs i = true <;>
        simp [evalGateVal, encodeGateNat, lookupBitHFS_encodeWordNat, Gate.eval, h]
  | conj i j =>
      by_cases hi : lookup vs i = true <;>
        by_cases hj : lookup vs j = true <;>
        simp [evalGateVal, encodeGateNat, lookupBitHFS_encodeWordNat, Gate.eval, hi, hj]
  | oracle is =>
      by_cases ha : A (is.map (lookup vs)) = true <;>
        simp [evalGateVal, encodeGateNat, mapLookupHFS_nat, hA, Gate.eval, ha]

/-- On `Nat`, `evaluateCircuitVal` agrees with `OracleCircuit.evaluate` whenever `OVal param` realizes Boolean oracle `A`. -/
theorem evaluateCircuitVal_nat (OVal : Nat → Nat → Nat) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (c : Circuit) (z : List Bool) :
    evaluateCircuitVal OVal hO param (encodeCircuitNat c) (encodeWordNat z) =
      if evaluate A c z then 1 else 0 := by
  set gs := c.gates
  have hiter : ∀ k (hk : k ≤ gs.length),
      evalGatesIter OVal hO param (encodeWordNat z) (encodeNatList (gs.map encodeGateNat)) k =
        encodeWordNat (evalGates A z (gs.take k) []) := by
    intro k; induction k with
    | zero =>
        intro _
        rw [List.take_zero, evalGatesIter_zero, evalGates, encodeWordNat_eq]
        rfl
    | succ k ih =>
        intro hk
        have hlt : k < gs.length := Nat.lt_of_succ_le hk
        have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hlt
        have hstep := evalGatesIter_succ OVal hO param (encodeWordNat z)
          (encodeNatList (gs.map encodeGateNat)) k
        rw [htake, evalGates_append, hstep, ih (Nat.le_of_lt hlt),
            encodeNatList_znth (gs.map encodeGateNat) (by simpa using hlt), List.getElem_map,
            evalGateVal_nat OVal param A hA]
        simp [evalGates, encodeWordNat_eq, encodeWord, encodeFrom_append, encodeFrom]
  rw [evaluateCircuitVal, evalGatesVal]
  simp only [encodeCircuitNat, coefficient_pack, exponent_pack, encodeNatList_lh, List.length_map]
  rw [hiter gs.length (Nat.le_refl _), List.take_length, lookupBitHFS_encodeWordNat]
  rfl

/-- On `Nat`, `satBoolVal` agrees with `CircuitClosureOracle.satBool` whenever `OVal param` realizes Boolean oracle `A`. -/
theorem satBoolVal_nat (OVal : Nat → Nat → Nat) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0) (xs : List Bool) :
    satBoolVal OVal hO param (encodeWordNat xs) =
      if PNP.CircuitClosureOracle.satBool A xs then 1 else 0 := by
  have hiff : satBoolVal OVal hO param (encodeWordNat xs) = 1 ↔
      PNP.CircuitClosureOracle.satBool A xs = true := by
    rw [satBoolVal_eq_one_iff, PNP.CircuitClosureOracle.satBool_iff_sat]
    unfold Sat PNP.OracleCircuit.Satisfiable
    rw [parseCircuitHFS_encodeWordNat]
    cases hp : parse xs with
    | none => simp
    | some c =>
        constructor
        · rintro ⟨c0, hc0, z0, hz0, hlz0, hev0⟩
          have hc_eq : encodeCircuitNat c = c0 := Nat.add_right_cancel hc0
          subst hc_eq
          let w := wordUnrank (wordRankHFS (V := Nat) z0)
          have hw_eq : encodeWordNat w = z0 :=
            (wordUnrankHFS_nat _).symm.trans ((wordUnrankHFS_wordRankHFS (V := Nat) z0).trans (norm_of_word hz0))
          have hlen_w : w.length = c.varCount := by
            have h1 : (lh (encodeWordNat w : Nat) : Nat) = w.length := by
              simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) w
            rw [← h1, hw_eq, hlz0]; exact program_pack _ _ _
          rw [← hw_eq, evaluateCircuitVal_nat OVal hO param A hA] at hev0
          exact ⟨c, rfl, w, hlen_w, by cases hm : evaluate A c w <;> simp [hm] at hev0 ⊢⟩
        · rintro ⟨c', hsc, w, hlen_w, hev⟩
          cases Option.some.inj hsc
          have hw : Word (encodeWordNat w : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word w
          have hlh : lh (V := Nat) (encodeWordNat w) = program (V := Nat) (encodeCircuitNat c) := by
            unfold encodeCircuitNat; rw [program_pack]
            simpa [encodeWordNat_eq, hlen_w] using encodeWord_length (V := Nat) w
          exact ⟨encodeCircuitNat c, rfl, encodeWordNat w, hw, hlh,
            by rw [evaluateCircuitVal_nat OVal hO param A hA, hev]; rfl⟩
  rcases le_one_iff_eq_zero_or_one.mp
      (lt_two_iff_le_one.mp (satBoolVal_lt_two OVal hO param (encodeWordNat xs))) with h0 | h1
  · cases hs : PNP.CircuitClosureOracle.satBool A xs
    · simpa [hs] using h0
    · exact False.elim (Nat.zero_ne_one (h0.symm.trans (hiff.mpr hs)))
  · cases hs : PNP.CircuitClosureOracle.satBool A xs
    · exact False.elim (Bool.false_ne_true (hs.symm.trans (hiff.mp h1)))
    · simpa [hs] using h1

/-- On `Nat`, `testCircuitHFS n` equals `encodeWordNat (OracleCircuitFresh.input n)`. -/
theorem testCircuitHFS_nat (n : Nat) :
    testCircuitHFS (V := Nat) n = encodeWordNat (PNP.OracleCircuitFresh.input n) := by
  have hos : oracleSources (V := Nat) n = encodeNatList (n :: List.range n) := by
    have h1 := oracleSources_seq (V := Nat) n
    have h2 := encodeNatList_seq (n :: List.range n)
    have hl : (lh (oracleSources (V := Nat) n) : Nat) = lh (encodeNatList (n :: List.range n) : Nat) := by
      simp [Nat.add_comm]
    apply h1.lh_ext h2 hl
    intro i a b ha hb
    have hi0 := h1.lt_lh_of_mem ha
    rw [oracleSources_lh] at hi0
    have hi : i < 1 + n := hi0
    rw [← h1.znth_eq_of_mem ha, ← h2.znth_eq_of_mem hb,
      encodeNatList_znth (n :: List.range n) (by simp; omega)]
    cases i with
    | zero => simpa using oracleSources_znth_zero (V := Nat) n
    | succ i' =>
        have hi' : i' < n := by omega
        have hisucc : znth (V := Nat) (oracleSources (V := Nat) n) (i' + 1) = i' := by
          simpa [Nat.add_comm] using oracleSources_znth_succ (V := Nat) n hi'
        rw [hisucc]
        simp [hi']
  have hgs : testCircuitGates (V := Nat) n =
      encodeNatList ((testCircuit n).gates.map encodeGateNat) := by
    have h1 := testCircuitGates_seq (V := Nat) n
    have h2 := encodeNatList_seq ((testCircuit n).gates.map encodeGateNat)
    have hl : (lh (testCircuitGates (V := Nat) n) : Nat) =
        lh (encodeNatList ((testCircuit n).gates.map encodeGateNat) : Nat) := by
      simp [testCircuit]
    apply h1.lh_ext h2 hl
    intro k a b ha hb
    have hk0 := h1.lt_lh_of_mem ha
    rw [testCircuitGates_lh] at hk0
    have hk : k < n + 2 := hk0
    rw [← h1.znth_eq_of_mem ha, ← h2.znth_eq_of_mem hb,
      encodeNatList_znth _ (by simpa [testCircuit] using hk), List.getElem_map]
    by_cases hkn : k < n
    · rw [testCircuitGates_znth_input (V := Nat) n hkn]
      simp [testCircuit, hkn, encodeGateNat, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
    · have hk_cases : k = n ∨ k = n + 1 := by omega
      rcases hk_cases with rfl | rfl
      · rw [testCircuitGates_znth_verum]
        simp [testCircuit, encodeGateNat, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
      · rw [testCircuitGates_znth_oracle, hos]
        simp [testCircuit, encodeGateNat, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  have hst : testCircuitStruct (V := Nat) n = encodeCircuitNat (testCircuit n) := by
    simp [testCircuitStruct, encodeCircuitNat, testCircuit, hgs]
  rw [testCircuitHFS, hst, encodeCircuitHFS_nat]; rfl

end OracleCircuitNat

/-! ## Internalized Dyadic Bitset Closure Oracle `B*` and Reserved-Prefix Finite Extensions in `𝗜𝚺₁` -/

section BStarInternal
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
/-- Step oracle used during rank-by-rank construction of `B*`: given `pe = ⟪prev, e⟫`, answers `1` iff `wordRankHFS q ∈ prev` or `TableMem e q`. -/
noncomputable def stepOVal (pe q : V) : V :=
  if wordRankHFS q ∈ π₁ pe ∨ TableMem (π₂ pe) q then 1 else 0

/-- `𝚺ᴬ₁` graph formula defining `stepOVal`. -/
def stepOValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b pe q. ∃ prev e r, !pi₁Def prev pe ∧ !pi₂Def e pe ∧ !wordRankHFSDef r q ∧
    (((r ∈ prev ∨ !tableMemDef e q) ∧ b = 1) ∨ (r ∉ prev ∧ ¬!tableMemDef e q ∧ b = 0))”

/-- Evaluation correctness of `stepOValDef`. -/
@[simp] theorem stepOValDef_eval (b pe q : V) :
    stepOValDef.val.Evalb ![b, pe, q] ↔ b = stepOVal pe q := by
  classical
  by_cases hr : wordRankHFS q ∈ π₁ pe
  · simp [stepOValDef, stepOVal, hr]
  · by_cases ht : TableMem (π₂ pe) q <;> simp [stepOValDef, stepOVal, hr, ht]

instance stepOVal_defined : 𝚺ᴬ₁-Function₂[V] stepOVal via stepOValDef := def2 stepOValDef_eval
instance stepOVal_definable : 𝚺ᴬ₁-Function₂[V] stepOVal := stepOVal_defined.to_definable

/-- Computes bit `r` of the closure oracle `B*` from the prefix bitset `prev`: if `wordUnrankHFS r` parses as a packet `(e, x, 0)`, returns `satBoolVal stepOVal ⟪prev, e⟫ x`; otherwise `0`. -/
noncomputable def bstarStepHFS (r prev : V) : V :=
  let p := parsePacketHFS (wordUnrankHFS r)
  if p ≠ 0 ∧ π₂ (π₂ (p - 1)) = 0 then
    satBoolVal stepOVal stepOVal_defined ⟪prev, π₁ (p - 1)⟫ (π₁ (π₂ (p - 1)))
  else 0

/-- `𝚺ᴬ₁` graph formula defining `bstarStepHFS`. -/
def bstarStepHFSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b r prev. ∃ w p,
    !wordUnrankHFSDef w r ∧ !parsePacketHFSDef p w ∧
    ((p ≠ 0 ∧ ∃ pm xs, !subDef pm p 1 ∧ !pi₂Def xs pm ∧ !pi₂Def 0 xs ∧
        ∃ e x pe, !pi₁Def e pm ∧ !pi₁Def x xs ∧ !pairDef pe prev e ∧
          !(satBoolValDef stepOValDef) b pe x) ∨
     ((p = 0 ∨ ∃ pm xs s, !subDef pm p 1 ∧ !pi₂Def xs pm ∧ !pi₂Def s xs ∧ s ≠ 0) ∧ b = 0))”

/-- Evaluation correctness of `bstarStepHFSDef`. -/
@[simp] theorem bstarStepHFSDef_eval (b r prev : V) :
    bstarStepHFSDef.val.Evalb ![b, r, prev] ↔ b = bstarStepHFS r prev := by
  simp only [bstarStepHFSDef, bstarStepHFS, Semiformula.Evalb]
  simp [(satBoolVal_defined stepOVal stepOVal_defined).iff]
  set p := parsePacketHFS (wordUnrankHFS r)
  by_cases hp : p = 0; · simp [hp]
  by_cases hs : π₂ (π₂ (p - 1)) = 0; · simp [hp, hs]
  · simp [hp, hs, Ne.symm hs]

instance bstarStepHFS_defined : 𝚺ᴬ₁-Function₂[V] bstarStepHFS via bstarStepHFSDef := def2 bstarStepHFSDef_eval
instance bstarStepHFS_definable : 𝚺ᴬ₁-Function₂[V] bstarStepHFS := bstarStepHFS_defined.to_definable

/-- `bstarStepHFS r prev` always returns a bit `< 2`. -/
theorem bstarStepHFS_lt_two (r prev : V) : bstarStepHFS r prev < 2 := by
  unfold bstarStepHFS; dsimp only
  split_ifs
  · exact satBoolVal_lt_two _ _ _ _
  · exact t2

/-- Primitive-recursion blueprint accumulating the dyadic bitset of `B*` memberships across ranks `0 .. r-1`. -/
def bstarBitsBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “z. z = 0”
  succ := .mkSigma “u prev r. ∃ b ins, !bstarStepHFSDef b r prev ∧ !insertDef ins r prev ∧
    ((b = 1 ∧ u = ins) ∨ (b ≠ 1 ∧ u = prev))”

/-- Single accumulation step of `bstarBitsHFS`: inserts rank `r` into `prev` iff `bstarStepHFS r prev = 1`. -/
noncomputable def bstarBitsStep (r prev : V) : V :=
  if bstarStepHFS r prev = 1 then insert r prev else prev

/-- Model-level `PR.Construction` realizing `bstarBitsBlueprint` in `V`. -/
noncomputable def bstarBitsConstruction : PR.Construction V bstarBitsBlueprint where
  zero := fun _ => 0
  succ := fun _ r prev => bstarBitsStep r prev
  zero_defined := .mk fun _ => by simp [bstarBitsBlueprint]
  succ_defined := .mk fun v => by
    by_cases hb : bstarStepHFS (v 2) (v 1) = 1 <;> simp [bstarBitsBlueprint, bstarBitsStep, hb]

/-- Dyadic bitset encoding `B*` membership for all binary words of rank `< r`. -/
noncomputable def bstarBitsHFS (r : V) : V := bstarBitsConstruction.result ![] r
/-- `𝚺ᴬ₁` graph formula defining `bstarBitsHFS`. -/
def bstarBitsHFSDef : 𝚺ᴬ₁.Semisentence 2 := bstarBitsBlueprint.resultDef
instance bstarBitsHFS_defined : 𝚺ᴬ₁-Function₁[V] bstarBitsHFS via bstarBitsHFSDef :=
  .mk fun _ => by simp [bstarBitsHFSDef, bstarBitsConstruction.result_defined_iff]; rfl
instance bstarBitsHFS_definable : 𝚺ᴬ₁-Function₁[V] bstarBitsHFS := bstarBitsHFS_defined.to_definable

/-- Base case: the rank-`0` prefix bitset `bstarBitsHFS 0` is empty (`0`). -/
@[simp] theorem bstarBitsHFS_zero : bstarBitsHFS (0 : V) = 0 :=
  bstarBitsConstruction.result_zero ![]

/-- Recursive step of `bstarBitsHFS`. -/
theorem bstarBitsHFS_succ (r : V) :
    bstarBitsHFS (r + 1) = if bstarStepHFS r (bstarBitsHFS r) = 1 then insert r (bstarBitsHFS r) else bstarBitsHFS r :=
  bstarBitsConstruction.result_succ ![] r

private theorem bitAccum_lt_exp (F : V → V) (S : V → V → V) [𝚺ᴬ₁-Function₁[V] F]
    (h0 : F 0 = 0)
    (hs : ∀ r, F (r + 1) = if S r (F r) = 1 then insert r (F r) else F r) (r : V) :
    F r < Exp.exp r := by
  sig1_ind r
  case zero => simp [h0, exp_pos]
  case succ r ih =>
    rw [lt_exp_iff]
    intro j hj
    rw [hs r] at hj
    by_cases hb : S r (F r) = 1
    · simp only [hb, ↓reduceIte, mem_bitInsert_iff] at hj
      rcases hj with rfl | hj'
      · exact lt_add_one j
      · exact lt_trans (lt_exp_iff.mp ih j hj') (lt_add_one r)
    · simp only [hb, ↓reduceIte] at hj
      exact lt_trans (lt_exp_iff.mp ih j hj) (lt_add_one r)

private theorem bitAccum_mem_lt (F : V → V) (S : V → V → V) [𝚺ᴬ₁-Function₁[V] F]
    (hs : ∀ r, F (r + 1) = if S r (F r) = 1 then insert r (F r) else F r) (i : V) :
    ∀ R : V, i < R → (i ∈ F R ↔ i ∈ F (i + 1)) := by
  pi1_intro R
  case zero => intro h; exact not_lt0 h
  case succ R ih =>
    intro h
    rcases lt_sc h with hlt | rfl
    · have hne : i ≠ R := ne_of_lt hlt
      have hstep : i ∈ F (R + 1) ↔ i ∈ F R := by
        rw [hs R]
        by_cases hb : S R (F R) = 1 <;> simp [hb, hne]
      exact hstep.trans (ih hlt)
    · rfl

/-- Strict exponential bound: every element of `bstarBitsHFS r` is `< r`, so `bstarBitsHFS r < Exp.exp r`. -/
theorem bstarBitsHFS_lt_exp (r : V) : bstarBitsHFS r < Exp.exp r :=
  bitAccum_lt_exp bstarBitsHFS bstarStepHFS bstarBitsHFS_zero bstarBitsHFS_succ r

/-- Self-membership equation: `r ∈ bstarBitsHFS (r + 1)` iff `bstarStepHFS r (bstarBitsHFS r) = 1`. -/
theorem bstarBitsHFS_mem_self (r : V) :
    r ∈ bstarBitsHFS (r + 1) ↔ bstarStepHFS r (bstarBitsHFS r) = 1 := by
  have hnm : r ∉ bstarBitsHFS r := not_mem_of_lt_exp (bstarBitsHFS_lt_exp r)
  rw [bstarBitsHFS_succ]
  by_cases hb : bstarStepHFS r (bstarBitsHFS r) = 1 <;> simp [hb, hnm]

/-- Prefix stabilization: for every `R > i`, membership of `i` in `bstarBitsHFS R` agrees with `i ∈ bstarBitsHFS (i + 1)`. -/
theorem bstarBitsHFS_mem_lt (i : V) :
    ∀ R : V, i < R → (i ∈ bstarBitsHFS R ↔ i ∈ bstarBitsHFS (i + 1)) :=
  bitAccum_mem_lt bstarBitsHFS bstarStepHFS bstarBitsHFS_succ i

open scoped Classical in
/-- Unary Boolean valuation of the internalized circuit-closure oracle `B*` on encoded binary word `y` (`1` iff `wordRankHFS y ∈ bstarBitsHFS (wordRankHFS y + 1)`). -/
noncomputable def bstarVal1 (y : V) : V :=
  if wordRankHFS y ∈ bstarBitsHFS (wordRankHFS y + 1) then 1 else 0

/-- `𝚺ᴬ₁` graph formula defining `bstarVal1`. -/
def bstarVal1Def : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “b y. ∃ r bs, !wordRankHFSDef r y ∧ !bstarBitsHFSDef bs (r + 1) ∧
    ((r ∈ bs ∧ b = 1) ∨ (r ∉ bs ∧ b = 0))”

/-- Evaluation correctness of `bstarVal1Def`. -/
@[simp] theorem bstarVal1Def_eval (b y : V) :
    bstarVal1Def.val.Evalb ![b, y] ↔ b = bstarVal1 y := by
  classical
  by_cases hr : wordRankHFS y ∈ bstarBitsHFS (wordRankHFS y + 1) <;>
    simp [bstarVal1Def, bstarVal1, hr]

instance bstarVal1_defined : 𝚺ᴬ₁-Function₁[V] bstarVal1 via bstarVal1Def := def1 bstarVal1Def_eval
instance bstarVal1_definable : 𝚺ᴬ₁-Function₁[V] bstarVal1 := bstarVal1_defined.to_definable

/-- `bstarVal1 y` always returns a bit `< 2`. -/
theorem bstarVal1_lt_two (y : V) : bstarVal1 y < 2 := by
  classical
  unfold bstarVal1; split_ifs <;> [exact one_lt_two; exact t2]

/-- Two-argument wrapper ignoring its unused parameter, adapting `bstarVal1` to the parametric oracle interface `V → V → V`. -/
noncomputable def bstarVal (_ y : V) : V := bstarVal1 y

/-- `𝚺ᴬ₁` graph formula defining `bstarVal`. -/
def bstarValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “b p y. p = p ∧ !bstarVal1Def b y”

/-- Evaluation correctness of `bstarValDef`. -/
@[simp] theorem bstarValDef_eval (b p y : V) :
    bstarValDef.val.Evalb ![b, p, y] ↔ b = bstarVal p y := by simp [bstarValDef, bstarVal]

instance bstarVal_defined : 𝚺ᴬ₁-Function₂[V] bstarVal via bstarValDef := def2 bstarValDef_eval
instance bstarVal_definable : 𝚺ᴬ₁-Function₂[V] bstarVal := bstarVal_defined.to_definable

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem eval_subst_one_one (F : ArithmeticSemisentence 2) (y : V) :
    (“y. !F 1 y” : ArithmeticSemisentence 1).Evalb ![y] ↔ F.Evalb ![1, y] := by simp [Semiformula.eval_substs, Matrix.fun_eq_vec_two]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem eval_subst_one_two (F : ArithmeticSemisentence 3) (e y : V) :
    (“e y. !F 1 e y” : ArithmeticSemisentence 2).Evalb ![e, y] ↔ F.Evalb ![1, e, y] := by simp [Semiformula.eval_substs, Matrix.fun_eq_vec_three]

private theorem eval_subst_nat_one (F : ArithmeticSemisentence 2) (e : Nat) (y : V) :
    (“y. !F ↑e y” : ArithmeticSemisentence 1).Evalb ![y] ↔ F.Evalb ![(e : V), y] := by
  simp [Semiformula.eval_substs, numeral_eq_natCast, Matrix.fun_eq_vec_two]

/-- Unary first-order arithmetic formula defining `B*` (`bstarVal1 y = 1`). -/
def bstarDef : ArithmeticSemisentence 1 := “y. !bstarVal1Def.val 1 y”

/-- Evaluation correctness of `bstarDef`. -/
@[simp] theorem bstarDef_eval (y : V) : bstarDef.Evalb ![y] ↔ bstarVal1 y = 1 :=
  (eval_subst_one_one bstarVal1Def.val y).trans ((bstarVal1Def_eval 1 y).trans eq_comm)

open scoped Classical in
/-- Finite extension of `B*` by HFS word table `e`: answers `1` iff `bstarVal1 y = 1 ∨ TableMem e y`. -/
noncomputable def finiteBstarVal (e y : V) : V :=
  if bstarVal1 y = 1 ∨ TableMem e y then 1 else 0

/-- `𝚺ᴬ₁` graph formula defining `finiteBstarVal`. -/
def finiteBstarValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b e y. ∃ b0, !bstarVal1Def b0 y ∧
    (((b0 = 1 ∨ !tableMemDef e y) ∧ b = 1) ∨ (b0 ≠ 1 ∧ ¬!tableMemDef e y ∧ b = 0))”

/-- Evaluation correctness of `finiteBstarValDef`. -/
@[simp] theorem finiteBstarValDef_eval (b e y : V) :
    finiteBstarValDef.val.Evalb ![b, e, y] ↔ b = finiteBstarVal e y := by
  classical
  by_cases hb : bstarVal1 y = 1
  · simp [finiteBstarValDef, finiteBstarVal, hb]
  · by_cases ht : TableMem e y <;> simp [finiteBstarValDef, finiteBstarVal, hb, ht]

instance finiteBstarVal_defined : 𝚺ᴬ₁-Function₂[V] finiteBstarVal via finiteBstarValDef := def2 finiteBstarValDef_eval
instance finiteBstarVal_definable : 𝚺ᴬ₁-Function₂[V] finiteBstarVal := finiteBstarVal_defined.to_definable

/-- `finiteBstarVal e y` always returns a bit `< 2`. -/
theorem finiteBstarVal_lt_two (e y : V) : finiteBstarVal e y < 2 := by
  classical
  unfold finiteBstarVal; split_ifs <;> [exact one_lt_two; exact t2]

/-- Binary first-order arithmetic formula defining the finite-extension oracle `finiteBstarVal e y = 1`. -/
def finiteBstarDef : ArithmeticSemisentence 2 := “e y. !finiteBstarValDef.val 1 e y”

/-- Evaluation correctness of `finiteBstarDef`. -/
@[simp] theorem finiteBstarDef_eval (e y : V) :
    finiteBstarDef.Evalb ![e, y] ↔ finiteBstarVal e y = 1 :=
  (eval_subst_one_two finiteBstarValDef.val e y).trans ((finiteBstarValDef_eval 1 e y).trans eq_comm)

/-- Unary first-order arithmetic formula fixing a concrete standard table code `e : Nat` in `finiteBstarDef`. -/
def finiteBstarAt (e : Nat) : ArithmeticSemisentence 1 :=
  “y. !finiteBstarDef ↑e y”

/-- Evaluation correctness of `finiteBstarAt e`. -/
@[simp] theorem finiteBstarAt_eval (e : Nat) (y : V) :
    (finiteBstarAt e).Evalb ![y] ↔ finiteBstarVal (e : V) y = 1 :=
  (eval_subst_nat_one finiteBstarDef e y).trans (finiteBstarDef_eval (e : V) y)

/-- `bstarVal1` depends on `y` only through its normalization `norm y`. -/
@[simp] theorem bstarVal1_norm (y : V) : bstarVal1 (norm y) = bstarVal1 y := by
  have hr : wordRankHFS (norm y) = wordRankHFS y := by simp [wordRankHFS, WordNormalization.length]
  unfold bstarVal1; rw [hr]

/-- `finiteBstarVal e` depends on `y` only through `norm y`. -/
@[simp] theorem finiteBstarVal_norm (e y : V) : finiteBstarVal e (norm y) = finiteBstarVal e y := by
  classical
  have ht : TableMem e (norm y) ↔ TableMem e y := by simp [TableMem]
  unfold finiteBstarVal; rw [bstarVal1_norm, propext ht]

/-- Unfolds `bstarVal1 y` to a single call to `bstarStepHFS` at `wordRankHFS y`. -/
theorem bstarVal1_eq_step (y : V) :
    bstarVal1 y = bstarStepHFS (wordRankHFS y) (bstarBitsHFS (wordRankHFS y)) := by
  classical
  unfold bstarVal1
  rw [propext (bstarBitsHFS_mem_self (wordRankHFS y))]
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarStepHFS_lt_two (wordRankHFS y) (bstarBitsHFS (wordRankHFS y)))) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Fixed-point defining equation for `bstarVal1 y`: evaluates `satBoolVal finiteBstarVal e x` when `y` parses as packet `(e, x, 0)`, and `0` otherwise. -/
theorem bstarVal1_def_eq (y : V) :
    bstarVal1 y =
      let p := parsePacketHFS y
      if p ≠ 0 ∧ π₂ (π₂ (p - 1)) = 0 then
        satBoolVal finiteBstarVal finiteBstarVal_defined (π₁ (p - 1)) (π₁ (π₂ (p - 1)))
      else 0 := by
  rw [bstarVal1_eq_step]
  unfold bstarStepHFS; dsimp only
  rw [wordUnrankHFS_wordRankHFS, parsePacketHFS_norm]
  split_ifs with hc
  · obtain ⟨hp_ne, hs0⟩ := hc
    obtain ⟨q, hq⟩ := (zero_or_succ (parsePacketHFS y)).resolve_left hp_ne
    rw [hq, add_sub_self] at hs0 ⊢
    have hq_full : parsePacketHFS y = ⟪π₁ q, ⟪π₁ (π₂ q), 0⟫⟫ + 1 := by
      conv_lhs => rw [hq]
      simp [← hs0]
    obtain ⟨_, hnorm⟩ := parsePacketHFS_sound hq_full
    have hxy : wlen (π₁ (π₂ q)) < wlen y := by
      have hlen_y : wlen y = wlen (encodePacketHFS (π₁ q) (π₁ (π₂ q)) 0) := by
        rw [WordNormalization.length, WordNormalization.length, norm_of_word (encodePacketHFS_word _ _ _)]
        exact congrArg lh hnorm
      rw [hlen_y]; exact length_lt_encodePacketHFS _ _ _
    refine satBoolVal_congr_short stepOVal finiteBstarVal stepOVal_defined finiteBstarVal_defined ?_
    intro w hw hwx
    have hr_lt : wordRankHFS w < wordRankHFS y :=
      wordRankHFS_lt_of_length_lt (lt_trans (by simpa [length_of_word hw] using hwx) hxy)
    have hmem : wordRankHFS w ∈ bstarBitsHFS (wordRankHFS y) ↔ bstarVal1 w = 1 := by
      classical
      rw [bstarBitsHFS_mem_lt (wordRankHFS w) (wordRankHFS y) hr_lt]
      unfold bstarVal1; by_cases hm : wordRankHFS w ∈ bstarBitsHFS (wordRankHFS w + 1) <;> simp [hm]
    classical
    unfold stepOVal finiteBstarVal
    simp only [pi₁_pair, pi₂_pair, propext hmem]
  · rfl

/-- `bstarVal1` vanishes on every word whose normalized leading bit is `1`. -/
theorem bstarVal1_prefix_one {y : V} (hpos : 0 < lh (norm y)) (h1 : znth (norm y) 0 = 1) :
    bstarVal1 y = 0 := by rw [bstarVal1_def_eq, parsePacketHFS_prefix_one hpos h1]; simp

/-- `bstarVal1 (prependBit 1 z) = 0` for every `z` (the `1`-prefixed region is reserved for finite extensions). -/
@[simp] theorem bstarVal1_prependBit_one (z : V) : bstarVal1 (prependBit 1 z) = 0 := by
  have hw := prependBit_word (1 : V) z
  have hpos : 0 < lh (norm (prependBit 1 z)) := by
    rw [norm_of_word hw, prependBit_lh one_lt_two]
    exact lt_of_lt_of_le Arithmetic.zero_lt_one le_self_add
  have h1 : znth (norm (prependBit 1 z)) 0 = 1 := by
    rw [norm_of_word hw, prependBit_znth_zero one_lt_two]
  exact bstarVal1_prefix_one hpos h1

/-- Packet equation for `bstarVal1`: on `encodePacketHFS e x 0`, `bstarVal1` equals `satBoolVal finiteBstarVal e x`. -/
@[simp] theorem bstarVal1_packet (e x : V) :
    bstarVal1 (encodePacketHFS e x 0) = satBoolVal finiteBstarVal finiteBstarVal_defined e x := by
  rw [bstarVal1_def_eq, parsePacketHFS_encode]
  simp [satBoolVal_norm]

/-- Predicate on an HFS word table `e` asserting that `e` is a sequence of nonempty binary words each beginning with bit `1` (the reserved finite-extension region). -/
def ReservedTable (e : V) : Prop :=
  Seq e ∧ ∀ i < lh e, Word (znth e i) ∧ 0 < lh (znth e i) ∧ znth (znth e i) 0 = 1

/-- `𝚺ᴬ₀` formula defining `ReservedTable`. -/
def reservedTableDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “e. :Seq e ∧ ∃ l <⁺ 2 * e, !lhDef l e ∧
    ∀ i < l, ∃ w <⁺ e, !znthDef w e i ∧ !wordDef w ∧ ∃ lw <⁺ 2 * w, !lhDef lw w ∧ 0 < lw ∧ !znthDef 1 w 0”

/-- Evaluation correctness of `reservedTableDef`. -/
@[simp] theorem reservedTableDef_eval (e : V) :
    reservedTableDef.val.Evalb ![e] ↔ ReservedTable e := by
  suffices (Seq e ∧ ∀ i < lh e, znth e i ≤ e ∧ Word (znth e i) ∧
      0 < lh (znth e i) ∧ 1 = znth (znth e i) 0) ↔ ReservedTable e by
    simpa [reservedTableDef, lh_bound] using this
  unfold ReservedTable
  exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ =>
    ⟨fun ⟨_, hw, hp, h1⟩ => ⟨hw, hp, h1.symm⟩, fun ⟨hw, hp, h1⟩ => ⟨znth_le_self e i, hw, hp, h1.symm⟩⟩

instance reservedTable_defined : 𝚺ᴬ₀-Predicate[V] ReservedTable via reservedTableDef := defP1_0 reservedTableDef_eval
instance reservedTable_definable : 𝚺ᴬ₀-Predicate[V] ReservedTable := reservedTable_defined.to_definable

/-- Any word belonging to a `ReservedTable e` has normalized length `> 0` and leading bit `1`. -/
theorem tableMem_reserved_prefix_internal {e y : V} (he : ReservedTable e) (hmem : TableMem e y) :
    0 < lh (norm y) ∧ znth (norm y) 0 = 1 := by
  obtain ⟨_, i, hi, hzi⟩ := hmem
  obtain ⟨_, hpos, h1⟩ := he.2 i hi
  rw [hzi] at hpos h1
  exact ⟨hpos, h1⟩

/-- Outside the `1`-prefixed reserved region, `finiteBstarVal e` agrees with `bstarVal1` whenever `ReservedTable e`. -/
theorem finiteBstarVal_eq_bstarVal1_of_not_prefix_one {e y : V} (he : ReservedTable e)
    (hnot : ¬(0 < lh (norm y) ∧ znth (norm y) 0 = 1)) :
    finiteBstarVal e y = bstarVal1 y := by
  classical
  have hnm : ¬TableMem e y := fun hm => hnot (tableMem_reserved_prefix_internal he hm)
  unfold finiteBstarVal
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarVal1_lt_two y)) with h0 | h1
  · simp [h0, hnm]
  · simp [h1, hnm]

/-- Packet equation for reserved finite extensions: because packets start with bit `0`, `finiteBstarVal e (encodePacketHFS e x 0) = satBoolVal finiteBstarVal e x` whenever `ReservedTable e`. -/
theorem finiteBstarVal_packet {e : V} (he : ReservedTable e) (x : V) :
    finiteBstarVal e (encodePacketHFS e x 0) =
      satBoolVal finiteBstarVal finiteBstarVal_defined e x := by
  have hw := encodePacketHFS_word e x 0
  have hnot : ¬(0 < lh (norm (encodePacketHFS e x 0)) ∧ znth (norm (encodePacketHFS e x 0)) 0 = 1) := by
    rintro ⟨_, h1⟩
    rw [norm_of_word hw, encodePacketHFS_znth_zero] at h1
    exact zero_ne_one h1
  rw [finiteBstarVal_eq_bstarVal1_of_not_prefix_one he hnot, bstarVal1_packet]

end BStarInternal

/-! ## `Peano` Theorems for `B*` and Reserved-Prefix Extensions -/

section BStarTierB

private theorem pa_bstar_prefix_one_aux (B : ArithmeticSemisentence 1)
    (hB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (w : V), B.Evalb ![w] ↔ bstarVal1 w = 1) :
    Peano ⊢ (“∀ z w, !prependBitDef.val w 1 z → ¬!B w” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ z : M, ¬B.Evalb ![prependBit 1 z] by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_three] using this
  intro z; rw [hB, bstarVal1_prependBit_one]; exact zero_ne_one

/-- `Peano` theorem: `bstarDef` is false on every `1`-prefixed word `prependBit 1 z`. -/
theorem pa_bstar_prefix_one :
    Peano ⊢ (“∀ z w, !prependBitDef.val w 1 z → ¬!bstarDef w” : ArithmeticSentence) :=
  pa_bstar_prefix_one_aux bstarDef fun w => bstarDef_eval w

private theorem pa_bstar_packet_aux (B : ArithmeticSemisentence 1) (S : 𝚺ᴬ₁.Semisentence 3)
    (hB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (w : V), B.Evalb ![w] ↔ bstarVal1 w = 1)
    (hS : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e x : V),
      S.val.Evalb ![1, e, x] ↔ satBoolVal finiteBstarVal finiteBstarVal_defined e x = 1) :
    Peano ⊢ (“∀ e x w, !encodePacketHFSDef.val w e x 0 →
      (!B w ↔ !S.val 1 e x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ e x : M, B.Evalb ![encodePacketHFS e x 0] ↔ S.val.Evalb ![1, e, x] by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four] using this
  intro e x; rw [hB, hS, bstarVal1_packet]

/-- `Peano` theorem: on packet `encodePacketHFS e x 0`, `bstarDef` is equivalent to `satBoolValDef finiteBstarValDef 1 e x`. -/
theorem pa_bstar_packet :
    Peano ⊢ (“∀ e x w, !encodePacketHFSDef.val w e x 0 →
      (!bstarDef w ↔ !(satBoolValDef finiteBstarValDef).val 1 e x)” : ArithmeticSentence) :=
  pa_bstar_packet_aux bstarDef (satBoolValDef finiteBstarValDef)
    (fun w => bstarDef_eval w)
    (fun e x => (satBoolValDef_eval finiteBstarVal finiteBstarVal_defined 1 e x).trans eq_comm)

private theorem pa_finiteBstar_packet_aux (FB : ArithmeticSemisentence 2) (S : 𝚺ᴬ₁.Semisentence 3)
    (hFB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e w : V), FB.Evalb ![e, w] ↔ finiteBstarVal e w = 1)
    (hS : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e x : V),
      S.val.Evalb ![1, e, x] ↔ satBoolVal finiteBstarVal finiteBstarVal_defined e x = 1) :
    Peano ⊢ (“∀ e x w, !reservedTableDef.val e → !encodePacketHFSDef.val w e x 0 →
      (!FB e w ↔ !S.val 1 e x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ e x : M, ReservedTable e →
      (FB.Evalb ![e, encodePacketHFS e x 0] ↔ S.val.Evalb ![1, e, x]) by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four] using this
  intro e x he; rw [hFB, hS, finiteBstarVal_packet he]

/-- `Peano` theorem: for any `ReservedTable e`, `finiteBstarDef e` on packet `encodePacketHFS e x 0` is equivalent to `satBoolValDef finiteBstarValDef 1 e x`. -/
theorem pa_finiteBstar_packet :
    Peano ⊢ (“∀ e x w, !reservedTableDef.val e → !encodePacketHFSDef.val w e x 0 →
      (!finiteBstarDef e w ↔ !(satBoolValDef finiteBstarValDef).val 1 e x)” : ArithmeticSentence) :=
  pa_finiteBstar_packet_aux finiteBstarDef (satBoolValDef finiteBstarValDef)
    (fun e w => finiteBstarDef_eval e w)
    (fun e x => (satBoolValDef_eval finiteBstarVal finiteBstarVal_defined 1 e x).trans eq_comm)

end BStarTierB

/-! ## Standard `Nat` Correspondence and `𝚺ᴬ₁` Absoluteness for `B*` -/

section BStarNat
open PNP.CircuitClosureOracle

/-- On `Nat`, `stepOVal ⟪prev, e⟫ (encodeWordNat q)` matches `prev.testBit (wordRank q) || tableMemNat e q`. -/
theorem stepOVal_nat (prev e : Nat) (q : List Bool) :
    stepOVal (V := Nat) ⟪prev, e⟫ (encodeWordNat q) =
      if (prev.testBit (wordRank q) || tableMemNat e q) then 1 else 0 := by
  classical
  unfold stepOVal
  simp only [pi₁_pair, pi₂_pair, wordRankHFS_encodeWordNat]
  have hmem : ((wordRank q : Nat) ∈ (prev : Nat)) ↔ prev.testBit (wordRank q) = true := by
    rw [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [propext hmem, propext (tableMemNat_iff e q).symm]
  cases prev.testBit (wordRank q) <;> cases tableMemNat e q <;> simp

/-- On `Nat`, `bstarStepHFS r prev` matches `CircuitClosureOracle.bstarStep r prev`. -/
theorem bstarStepHFS_nat (r prev : Nat) :
    bstarStepHFS (V := Nat) r prev =
      if bstarStep r prev then 1 else 0 := by
  unfold bstarStepHFS bstarStep
  rw [wordUnrankHFS_nat, parsePacketHFS_encodeWordNat]
  rcases hp : PNP.BoundedAcceptance.parse (wordUnrank r) with _ | ⟨e, x, _ | s⟩
  · simp
  · simp only [sub_nat_eq, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
    simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, pi₁_pair, pi₂_pair, not_false_eq_true, and_self, ↓reduceIte]
    exact satBoolVal_nat stepOVal stepOVal_defined ⟪prev, e⟫ _ (stepOVal_nat prev e) x
  · simp only [sub_nat_eq, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
    simp [Nat.add_sub_cancel, pi₂_pair]

/-- On `Nat`, `bstarBitsHFS r` equals `CircuitClosureOracle.bstarBits r`. -/
theorem bstarBitsHFS_nat (r : Nat) :
    bstarBitsHFS (V := Nat) r = bstarBits r := by
  induction r with
  | zero => simp [bstarBits]
  | succ r ih =>
      rw [bstarBitsHFS_succ, ih, bstarStepHFS_nat, bstarBits]
      cases bstarStep r (bstarBits r)
      · simp
      · simp [hfsInsertNat_eq_insert]

/-- On `Nat`, `bstarVal1 (encodeWordNat y)` matches `CircuitClosureOracle.bstar y`. -/
theorem bstarVal1_nat (y : List Bool) :
    bstarVal1 (V := Nat) (encodeWordNat y) = if bstar y then 1 else 0 := by
  classical
  unfold bstarVal1 bstar
  rw [wordRankHFS_encodeWordNat]
  have hbs : bstarBitsHFS (V := Nat) (wordRank y + 1) =
      bstarBits (wordRank y + 1) := bstarBitsHFS_nat (wordRank y + 1)
  rw [hbs]
  have hmem : ((wordRank y : Nat) ∈ (bstarBits (wordRank y + 1) : Nat)) ↔
      (bstarBits (wordRank y + 1)).testBit (wordRank y) = true := by
    rw [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [propext hmem]
  cases (bstarBits (wordRank y + 1)).testBit (wordRank y) <;> simp

/-- `𝚺ᴬ₁` absoluteness: in any `𝗜𝚺₁` model `V`, `bstarVal1 (encodeWord y)` equals `1` if `bstar y` and `0` otherwise. -/
theorem bstarVal1_encodeWord_cast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y : List Bool) :
    bstarVal1 (encodeWord (V := V) y) = if bstar y then 1 else 0 := by
  rw [← encodeWordNat_cast]
  have habs : bstarVal1 ((encodeWordNat y : Nat) : V) =
      ((bstarVal1 (V := Nat) (encodeWordNat y) : Nat) : V) := by
    simpa using (DefinedFunction.shigmaOne_absolute_func V bstarVal1_defined bstarVal1_defined ![encodeWordNat y]).symm
  rw [habs, bstarVal1_nat]
  cases bstar y <;> simp

/-- On `Nat`, `finiteBstarVal (encodeTableNat S) (encodeWordNat y)` matches `OracleTapeMachine.finiteOracle bstar S y`. -/
theorem finiteBstarVal_nat (S : List (List Bool)) (y : List Bool) :
    finiteBstarVal (V := Nat) (encodeTableNat S) (encodeWordNat y) =
      if PNP.OracleTapeMachine.finiteOracle bstar S y then 1 else 0 := by
  classical
  unfold finiteBstarVal PNP.OracleTapeMachine.finiteOracle
  rw [bstarVal1_nat]
  have htm : TableMem (V := Nat) (encodeTableNat S) (encodeWordNat y) ↔ S.contains y = true := by
    simp only [List.contains_iff_mem, ← tableMemNat_iff, PNP.HFSWordTable.tableMemNat_encodeTableNat, decide_eq_true_eq]
  rw [propext htm]
  cases bstar y <;> cases S.contains y <;> simp

/-- `𝚺ᴬ₁` absoluteness: in any `𝗜𝚺₁` model `V`, `finiteBstarVal (encodeTableNat S) (encodeWord y)` matches `OracleTapeMachine.finiteOracle bstar S y`. -/
theorem finiteBstarVal_encodeWord_cast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (S : List (List Bool)) (y : List Bool) :
    finiteBstarVal (encodeTableNat S : V) (encodeWord (V := V) y) =
      if PNP.OracleTapeMachine.finiteOracle bstar S y then 1 else 0 := by
  rw [← encodeWordNat_cast]
  have habs : finiteBstarVal (encodeTableNat S : V) ((encodeWordNat y : Nat) : V) =
      ((finiteBstarVal (V := Nat) (encodeTableNat S) (encodeWordNat y) : Nat) : V) := by
    simpa using (DefinedFunction.shigmaOne_absolute_func V finiteBstarVal_defined finiteBstarVal_defined
      ![encodeTableNat S, encodeWordNat y]).symm
  rw [habs, finiteBstarVal_nat]
  cases PNP.OracleTapeMachine.finiteOracle bstar S y <;> simp

/-- Every standard finite table `S` whose words all begin with `true` casts to a `ReservedTable` in any `𝗜𝚺₁` model `V`. -/
theorem reservedTable_encodeTableNat {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {S : List (List Bool)} (hS : ∀ w ∈ S, ∃ z, w = true :: z) :
    ReservedTable (encodeTableNat S : V) := by
  suffices ReservedTable (V := Nat) (encodeTableNat S) from
    (Defined.sigmaZero_absolute V reservedTable_defined reservedTable_defined ![encodeTableNat S]).mp this
  refine ⟨encodeTableNat_seq S, fun i hi => ?_⟩
  have hi' : i < S.length := by simpa using hi
  rw [znth_encodeTableNat S hi']
  obtain ⟨z, hz⟩ := hS S[i] (List.getElem_mem hi')
  rw [hz]
  have hw : Word (encodeWordNat (true :: z) : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word _
  have hl : (lh (encodeWordNat (true :: z) : Nat) : Nat) = z.length + 1 := by
    simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) (true :: z)
  exact ⟨hw, by rw [hl]; exact Nat.zero_lt_succ _, znth_encodeWordNat (true :: z) (Nat.zero_lt_succ _)⟩

end BStarNat

/-! ## Uniform `𝗜𝚺₁` Compiler for `OneQueryCandidate.program e 0 0` -/

section OneQueryCompiler
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem lt_three_cases {a : V} (ha : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rw [← two_add_one_eq_three] at ha
  rcases lt_sc ha with hlt | rfl
  · rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hlt) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Builds a 9-entry transition row (indexed by `3 * wH + qH` for work/query head symbols `wH, qH < 3`) by adjoining nine packed instructions. -/
noncomputable def nth9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : V) : V :=
  x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ 0

/-- A 9-entry transition row built by `nth9` always has list length `9`. -/
@[simp] theorem nth9_len (x0 x1 x2 x3 x4 x5 x6 x7 x8 : V) :
    len (nth9 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 9 := by simp only [nth9, len_adjoin, len_nil]; norm_num

private theorem nth9_cell (x0 x1 x2 x3 x4 x5 x6 x7 x8 wH qH : V) (hw : wH < 3) (hq : qH < 3) :
    3 * wH + qH < 9 ∧
    (nth9 x0 x1 x2 x3 x4 x5 x6 x7 x8).[3 * wH + qH] =
      if wH = 0 then (if qH = 0 then x0 else if qH = 1 then x1 else x2)
      else if wH = 1 then (if qH = 0 then x3 else if qH = 1 then x4 else x5)
      else (if qH = 0 then x6 else if qH = 1 then x7 else x8) := by
  have s0 (a b : V) : (a ∷ b).[0] = a := nth_adjoin_zero a b
  have st (k a b : V) : (a ∷ b).[k + 1] = b.[k] := nth_adjoin_succ a b k
  have h20 : (2 : V) ≠ 0 := (by norm_num); have h21 : (2 : V) ≠ 1 := (by norm_num)
  have h32 : (3 : V) * 2 = (6 : Nat) := by norm_num
  rcases lt_three_cases hw with rfl | rfl | rfl <;> rcases lt_three_cases hq with rfl | rfl | rfl <;>
    exact ⟨by norm_num, by
      simp only [nth9, h20, h21, h32, Arithmetic.one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one, add_zero]
      try simp only [← Nat.cast_ofNat (R := V)]
      try rw [← Nat.cast_one (R := V)]
      simp only [Nat.cast_succ, Nat.cast_zero, ← add_assoc, add_zero, st, s0]⟩

/-- Transition row that executes instruction `c` regardless of work-head and query-head symbols. -/
noncomputable def repeat9 (c : V) : V := nth9 c c c c c c c c c

/-- `𝚺ᴬ₁` graph formula defining `repeat9`. -/
def repeat9Def : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r c. ∃ s1 s2 s3 s4 s5 s6 s7 s8,
    !adjoinDef s1 c 0 ∧ !adjoinDef s2 c s1 ∧ !adjoinDef s3 c s2 ∧ !adjoinDef s4 c s3 ∧
    !adjoinDef s5 c s4 ∧ !adjoinDef s6 c s5 ∧ !adjoinDef s7 c s6 ∧ !adjoinDef s8 c s7 ∧ !adjoinDef r c s8”

/-- Evaluation correctness of `repeat9Def`. -/
@[simp] theorem repeat9Def_eval (r c : V) : repeat9Def.val.Evalb ![r, c] ↔ r = repeat9 c := by simp [repeat9Def, repeat9, nth9]
instance repeat9_defined : 𝚺ᴬ₁-Function₁[V] repeat9 via repeat9Def := def1 repeat9Def_eval
instance repeat9_definable : 𝚺ᴬ₁-Function₁[V] repeat9 := repeat9_defined.to_definable

/-- Transition row branching solely on the work-head symbol (`0` → `c0`, `1` → `c1`, `2` → `c2`) and ignoring the query head. -/
noncomputable def wRow (c0 c1 c2 : V) : V := nth9 c0 c0 c0 c1 c1 c1 c2 c2 c2

/-- `𝚺ᴬ₁` graph formula defining `wRow`. -/
def wRowDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r c0 c1 c2. ∃ s1 s2 s3 s4 s5 s6 s7 s8,
    !adjoinDef s1 c2 0 ∧ !adjoinDef s2 c2 s1 ∧ !adjoinDef s3 c2 s2 ∧
    !adjoinDef s4 c1 s3 ∧ !adjoinDef s5 c1 s4 ∧ !adjoinDef s6 c1 s5 ∧
    !adjoinDef s7 c0 s6 ∧ !adjoinDef s8 c0 s7 ∧ !adjoinDef r c0 s8”

/-- Evaluation correctness of `wRowDef`. -/
@[simp] theorem wRowDef_eval (r c0 c1 c2 : V) :
    wRowDef.val.Evalb ![r, c0, c1, c2] ↔ r = wRow c0 c1 c2 := by simp [wRowDef, wRow, nth9]
instance wRow_defined : 𝚺ᴬ₁-Function₃[V] wRow via wRowDef := def3 wRowDef_eval
instance wRow_definable : 𝚺ᴬ₁-Function₃[V] wRow := wRow_defined.to_definable

/-- Transition row branching solely on the query-head symbol (`0` → `c0`, `1` → `c1`, `2` → `c2`) and ignoring the work head. -/
noncomputable def qRow (c0 c1 c2 : V) : V := nth9 c0 c1 c2 c0 c1 c2 c0 c1 c2

/-- `𝚺ᴬ₁` graph formula defining `qRow`. -/
def qRowDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r c0 c1 c2. ∃ s1 s2 s3 s4 s5 s6 s7 s8,
    !adjoinDef s1 c2 0 ∧ !adjoinDef s2 c1 s1 ∧ !adjoinDef s3 c0 s2 ∧
    !adjoinDef s4 c2 s3 ∧ !adjoinDef s5 c1 s4 ∧ !adjoinDef s6 c0 s5 ∧
    !adjoinDef s7 c2 s6 ∧ !adjoinDef s8 c1 s7 ∧ !adjoinDef r c0 s8”

/-- Evaluation correctness of `qRowDef`. -/
@[simp] theorem qRowDef_eval (r c0 c1 c2 : V) :
    qRowDef.val.Evalb ![r, c0, c1, c2] ↔ r = qRow c0 c1 c2 := by simp [qRowDef, qRow, nth9]
instance qRow_defined : 𝚺ᴬ₁-Function₃[V] qRow via qRowDef := def3 qRowDef_eval
instance qRow_definable : 𝚺ᴬ₁-Function₃[V] qRow := qRow_defined.to_definable

/-- `repeat9 c` has length `9`. -/
@[simp] theorem repeat9_len (c : V) : len (repeat9 c) = 9 := nth9_len _ _ _ _ _ _ _ _ _
/-- `wRow c0 c1 c2` has length `9`. -/
@[simp] theorem wRow_len (c0 c1 c2 : V) : len (wRow c0 c1 c2) = 9 := nth9_len _ _ _ _ _ _ _ _ _
/-- `qRow c0 c1 c2` has length `9`. -/
@[simp] theorem qRow_len (c0 c1 c2 : V) : len (qRow c0 c1 c2) = 9 := nth9_len _ _ _ _ _ _ _ _ _

/-- Cell lookup law for `repeat9 c` at any head symbols `wH, qH < 3`. -/
theorem repeat9_cell (c wH qH : V) (hw : wH < 3) (hq : qH < 3) :
    3 * wH + qH < 9 ∧ (repeat9 c).[3 * wH + qH] = c := by
  obtain ⟨hlt, heq⟩ := nth9_cell c c c c c c c c c wH qH hw hq
  refine ⟨hlt, heq.trans ?_⟩
  split_ifs <;> rfl

/-- Cell lookup law for `wRow c0 c1 c2` at any head symbols `wH, qH < 3`. -/
theorem wRow_cell (c0 c1 c2 wH qH : V) (hw : wH < 3) (hq : qH < 3) :
    3 * wH + qH < 9 ∧
    (wRow c0 c1 c2).[3 * wH + qH] = if wH = 0 then c0 else if wH = 1 then c1 else c2 := by
  obtain ⟨hlt, heq⟩ := nth9_cell c0 c0 c0 c1 c1 c1 c2 c2 c2 wH qH hw hq
  refine ⟨hlt, heq.trans ?_⟩
  by_cases h0 : wH = 0
  · simp [h0]
  · by_cases h1 : wH = 1 <;> simp [h0, h1]

/-- Cell lookup law for `qRow c0 c1 c2` at any head symbols `wH, qH < 3`. -/
theorem qRow_cell (c0 c1 c2 wH qH : V) (hw : wH < 3) (hq : qH < 3) :
    3 * wH + qH < 9 ∧
    (qRow c0 c1 c2).[3 * wH + qH] = if qH = 0 then c0 else if qH = 1 then c1 else c2 := by
  obtain ⟨hlt, heq⟩ := nth9_cell c0 c1 c2 c0 c1 c2 c0 c1 c2 wH qH hw hq
  refine ⟨hlt, heq.trans ?_⟩
  by_cases h0 : qH = 0
  · simp [h0]
  · by_cases h1 : qH = 1 <;> simp [h0, h1]

/-- Unconditional transition row jumping to state `tgt` (on both oracle branches) with tape action opcode `op`. -/
noncomputable def jumpRow (tgt op : V) : V := repeat9 (pack tgt tgt op)
/-- `𝚺ᴬ₁` graph formula defining `jumpRow`. -/
def jumpRowDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r tgt op. ∃ c, !packDef c tgt tgt op ∧ !repeat9Def r c”
/-- Evaluation correctness of `jumpRowDef`. -/
@[simp] theorem jumpRowDef_eval (r tgt op : V) :
    jumpRowDef.val.Evalb ![r, tgt, op] ↔ r = jumpRow tgt op := by simp [jumpRowDef, jumpRow]
instance jumpRow_defined : 𝚺ᴬ₁-Function₂[V] jumpRow via jumpRowDef := def2 jumpRowDef_eval
instance jumpRow_definable : 𝚺ᴬ₁-Function₂[V] jumpRow := jumpRow_defined.to_definable

/-- Final 6 states (`B + 12 .. B + 17`) of the compiled one-query program: rewinds the query tape, performs the oracle query (op 11), writes the answer bit (`false`/`true`), and halts. -/
noncomputable def tailProgC (B : V) : V :=
  jumpRow (B + 13) 6 ∷
  qRow (pack (B + 14) (B + 14) 7) (pack (B + 13) (B + 13) 6) (pack (B + 13) (B + 13) 6) ∷
  repeat9 (pack (B + 15) (B + 16) 11) ∷
  jumpRow (B + 17) 4 ∷
  jumpRow (B + 17) 5 ∷
  jumpRow (B + 17) 0 ∷ 0

/-- `𝚺ᴬ₁` graph formula defining `tailProgC`. -/
def tailProgCDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s B. ∃ r12 p14 p13 r13 p14a r14 r15 r16 r17 t5 t4 t3 t2 t1,
    !jumpRowDef r12 (B + 13) 6 ∧
    !packDef p14 (B + 14) (B + 14) 7 ∧ !packDef p13 (B + 13) (B + 13) 6 ∧ !qRowDef r13 p14 p13 p13 ∧
    !packDef p14a (B + 15) (B + 16) 11 ∧ !repeat9Def r14 p14a ∧
    !jumpRowDef r15 (B + 17) 4 ∧ !jumpRowDef r16 (B + 17) 5 ∧ !jumpRowDef r17 (B + 17) 0 ∧
    !adjoinDef t5 r17 0 ∧ !adjoinDef t4 r16 t5 ∧ !adjoinDef t3 r15 t4 ∧
    !adjoinDef t2 r14 t3 ∧ !adjoinDef t1 r13 t2 ∧ !adjoinDef s r12 t1”

/-- Evaluation correctness of `tailProgCDef`. -/
@[simp] theorem tailProgCDef_eval (s B : V) : tailProgCDef.val.Evalb ![s, B] ↔ s = tailProgC B := by
  rw [tailProgCDef]; eval_sigma; unfold tailProgC; exact ⟨by unfold_ex_fwd; assumption, by intro hr; intro_ex_eqs; exact hr⟩
instance tailProgC_defined : 𝚺ᴬ₁-Function₁[V] tailProgC via tailProgCDef := def1 tailProgCDef_eval
instance tailProgC_definable : 𝚺ᴬ₁-Function₁[V] tailProgC := tailProgC_defined.to_definable

/-- Middle 6 states (`B + 6 .. B + 11`) plus `tailProgC B`: copies input word `x` onto the query tape, restores the work head, scans `x`, and writes the terminating `0` for `s = 0`. -/
noncomputable def tailProgB (B : V) : V :=
  wRow (pack (B + 9) (B + 9) 1) (pack (B + 7) (B + 7) 9) (pack (B + 7) (B + 7) 10) ∷
  jumpRow (B + 8) 7 ∷
  jumpRow (B + 6) 2 ∷
  wRow (pack (B + 10) (B + 10) 2) (pack (B + 9) (B + 9) 1) (pack (B + 9) (B + 9) 1) ∷
  wRow (pack (B + 11) (B + 11) 9) (pack (B + 10) (B + 10) 2) (pack (B + 10) (B + 10) 2) ∷
  jumpRow (B + 12) 7 ∷
  tailProgC B

/-- `𝚺ᴬ₁` graph formula defining `tailProgB`. -/
def tailProgBDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s B. ∃ tc c6a c6b c6c r6 r7 r8 c9a c9b r9 c10a c10b r10 r11 t5 t4 t3 t2 t1,
    !tailProgCDef tc B ∧
    !packDef c6a (B + 9) (B + 9) 1 ∧ !packDef c6b (B + 7) (B + 7) 9 ∧ !packDef c6c (B + 7) (B + 7) 10 ∧
    !wRowDef r6 c6a c6b c6c ∧ !jumpRowDef r7 (B + 8) 7 ∧ !jumpRowDef r8 (B + 6) 2 ∧
    !packDef c9a (B + 10) (B + 10) 2 ∧ !packDef c9b (B + 9) (B + 9) 1 ∧ !wRowDef r9 c9a c9b c9b ∧
    !packDef c10a (B + 11) (B + 11) 9 ∧ !packDef c10b (B + 10) (B + 10) 2 ∧ !wRowDef r10 c10a c10b c10b ∧
    !jumpRowDef r11 (B + 12) 7 ∧
    !adjoinDef t5 r11 tc ∧ !adjoinDef t4 r10 t5 ∧ !adjoinDef t3 r9 t4 ∧
    !adjoinDef t2 r8 t3 ∧ !adjoinDef t1 r7 t2 ∧ !adjoinDef s r6 t1”

/-- Evaluation correctness of `tailProgBDef`. -/
@[simp] theorem tailProgBDef_eval (s B : V) : tailProgBDef.val.Evalb ![s, B] ↔ s = tailProgB B := by
  rw [tailProgBDef]; eval_sigma; unfold tailProgB; exact ⟨by unfold_ex_fwd; assumption, by intro hr; intro_ex_eqs; exact hr⟩
instance tailProgB_defined : 𝚺ᴬ₁-Function₁[V] tailProgB via tailProgBDef := def1 tailProgBDef_eval
instance tailProgB_definable : 𝚺ᴬ₁-Function₁[V] tailProgB := tailProgB_defined.to_definable

/-- Full 18-state suffix (`B .. B + 17`) of the compiled one-query program starting at state `B = 2 * e + 4`: emits unary `|x|`, restores the work head, then runs `tailProgB B`. -/
noncomputable def tailProg (B : V) : V :=
  wRow (pack (B + 3) (B + 3) 9) (pack (B + 1) (B + 1) 10) (pack (B + 1) (B + 1) 10) ∷
  jumpRow (B + 2) 7 ∷
  jumpRow B 2 ∷
  jumpRow (B + 4) 7 ∷
  jumpRow (B + 5) 1 ∷
  wRow (pack (B + 6) (B + 6) 2) (pack (B + 5) (B + 5) 1) (pack (B + 5) (B + 5) 1) ∷
  tailProgB B

/-- `𝚺ᴬ₁` graph formula defining `tailProg`. -/
def tailProgDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s B. ∃ tb c0a c0b r0 r1 r2 r3 r4 c5a c5b r5 t5 t4 t3 t2 t1,
    !tailProgBDef tb B ∧
    !packDef c0a (B + 3) (B + 3) 9 ∧ !packDef c0b (B + 1) (B + 1) 10 ∧ !wRowDef r0 c0a c0b c0b ∧
    !jumpRowDef r1 (B + 2) 7 ∧ !jumpRowDef r2 B 2 ∧ !jumpRowDef r3 (B + 4) 7 ∧ !jumpRowDef r4 (B + 5) 1 ∧
    !packDef c5a (B + 6) (B + 6) 2 ∧ !packDef c5b (B + 5) (B + 5) 1 ∧ !wRowDef r5 c5a c5b c5b ∧
    !adjoinDef t5 r5 tb ∧ !adjoinDef t4 r4 t5 ∧ !adjoinDef t3 r3 t4 ∧
    !adjoinDef t2 r2 t3 ∧ !adjoinDef t1 r1 t2 ∧ !adjoinDef s r0 t1”

/-- Evaluation correctness of `tailProgDef`. -/
@[simp] theorem tailProgDef_eval (s B : V) : tailProgDef.val.Evalb ![s, B] ↔ s = tailProg B := by
  rw [tailProgDef]; eval_sigma; unfold tailProg; exact ⟨by unfold_ex_fwd; assumption, by intro hr; intro_ex_eqs; exact hr⟩
instance tailProg_defined : 𝚺ᴬ₁-Function₁[V] tailProg via tailProgDef := def1 tailProgDef_eval
instance tailProg_definable : 𝚺ᴬ₁-Function₁[V] tailProg := tailProg_defined.to_definable

/-- Emits the terminating `0` after the `1^e` unary prefix (states `2 * e + 2`, `2 * e + 3`) and continues into `tailProg (2 * e + 4)`. -/
noncomputable def afterOnesProg (e : V) : V :=
  jumpRow (2 * e + 3) 9 ∷ jumpRow (2 * e + 4) 7 ∷ tailProg (2 * e + 4)

/-- `𝚺ᴬ₁` graph formula defining `afterOnesProg`. -/
def afterOnesProgDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s e. ∃ tp r0 r1 t1,
    !tailProgDef tp (2 * e + 4) ∧ !jumpRowDef r0 (2 * e + 3) 9 ∧ !jumpRowDef r1 (2 * e + 4) 7 ∧
    !adjoinDef t1 r1 tp ∧ !adjoinDef s r0 t1”

/-- Evaluation correctness of `afterOnesProgDef`. -/
@[simp] theorem afterOnesProgDef_eval (s e : V) :
    afterOnesProgDef.val.Evalb ![s, e] ↔ s = afterOnesProg e := by simp [afterOnesProgDef, afterOnesProg, numeral_eq_natCast]
instance afterOnesProg_defined : 𝚺ᴬ₁-Function₁[V] afterOnesProg via afterOnesProgDef := def1 afterOnesProgDef_eval
instance afterOnesProg_definable : 𝚺ᴬ₁-Function₁[V] afterOnesProg := afterOnesProg_defined.to_definable

/-- Primitive-recursion blueprint prepending `k` two-state pairs (write `1`, move query head right) ahead of `afterOnesProg e`. -/
def onesProgBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z e. !afterOnesProgDef z e”
  succ := .mkSigma “u prev k e. ∃ idx r0 r1 t1,
    !subDef idx e k ∧ !jumpRowDef r0 (2 * idx + 1) 10 ∧ !jumpRowDef r1 (2 * idx + 2) 7 ∧
    !adjoinDef t1 r1 prev ∧ !adjoinDef u r0 t1”

/-- Model-level `PR.Construction` realizing `onesProgBlueprint` in `V`. -/
noncomputable def onesProgConstruction : PR.Construction V onesProgBlueprint where
  zero := fun p => afterOnesProg (p 0)
  succ := fun p k prev => jumpRow (2 * (p 0 - k) + 1) 10 ∷ jumpRow (2 * (p 0 - k) + 2) 7 ∷ prev
  zero_defined := .mk fun _ => by simp [onesProgBlueprint]
  succ_defined := .mk fun _ => by simp [onesProgBlueprint, numeral_eq_natCast]

/-- Program suffix from state `2 * (e - k) + 2` onward emitting the remaining `k` ones of the unary `e` field. -/
noncomputable def onesProgIter (e k : V) : V := onesProgConstruction.result ![e] k
/-- `𝚺ᴬ₁` graph formula defining `(k, e) ↦ onesProgIter e k`. -/
def onesProgIterDef : 𝚺ᴬ₁.Semisentence 3 := onesProgBlueprint.resultDef
instance onesProgIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k e => onesProgIter e k) via onesProgIterDef :=
  .mk fun _ => by simp [onesProgIterDef, onesProgConstruction.result_defined_iff]; rfl
instance onesProgIter_step_definable (e : V) : 𝚺ᴬ₁-Function₁[V] (onesProgIter e) :=
  (onesProgIter_defined.to_definable.retractiont ![#0, #1, &e]).of_iff fun _ => by simp

/-- Base case: emitting zero remaining ones yields `afterOnesProg e`. -/
@[simp] theorem onesProgIter_zero (e : V) : onesProgIter e 0 = afterOnesProg e :=
  onesProgConstruction.result_zero ![e]

/-- Recursive step of `onesProgIter`: prepends the write-`1` and move-right state pair. -/
@[simp] theorem onesProgIter_succ (e k : V) :
    onesProgIter e (k + 1) = jumpRow (2 * (e - k) + 1) 10 ∷ jumpRow (2 * (e - k) + 2) 7 ∷ onesProgIter e k :=
  onesProgConstruction.result_succ ![e] k

/-- Compiles the two-tape one-query solver `OneQueryCandidate.program e 0 0` in `𝗜𝚺₁`: emits `0 · 1^e 0` onto the query tape, encodes `1^{|x|} 0 · x · 0`, queries the oracle once, and outputs its answer. -/
noncomputable def compileOneQuery (e : V) : V :=
  jumpRow 1 9 ∷ jumpRow 2 7 ∷ onesProgIter e e

/-- `𝚺ᴬ₁` graph formula defining `compileOneQuery`. -/
def compileOneQueryDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p e. ∃ op r0 r1 t1,
    !onesProgIterDef op e e ∧ !jumpRowDef r0 1 9 ∧ !jumpRowDef r1 2 7 ∧
    !adjoinDef t1 r1 op ∧ !adjoinDef p r0 t1”

/-- Evaluation correctness of `compileOneQueryDef`. -/
@[simp] theorem compileOneQueryDef_eval (p e : V) :
    compileOneQueryDef.val.Evalb ![p, e] ↔ p = compileOneQuery e := by simp [compileOneQueryDef, compileOneQuery, numeral_eq_natCast]
instance compileOneQuery_defined : 𝚺ᴬ₁-Function₁[V] compileOneQuery via compileOneQueryDef := def1 compileOneQueryDef_eval
instance compileOneQuery_definable : 𝚺ᴬ₁-Function₁[V] compileOneQuery := compileOneQuery_defined.to_definable

/-- `tailProg B` consists of exactly `18` states. -/
@[simp] theorem tailProg_len (B : V) : len (tailProg B) = 18 := by simp only [tailProg, tailProgB, tailProgC, len_adjoin, len_nil]; norm_num

/-- `afterOnesProg e` consists of exactly `20` states. -/
@[simp] theorem afterOnesProg_len (e : V) : len (afterOnesProg e) = 20 := by simp only [afterOnesProg, len_adjoin, tailProg_len]; norm_num

private theorem pairCons_iter_len (F : V → V) [𝚺ᴬ₁-Function₁[V] F] (a0 : V)
    (h0 : len (F 0) = a0) (hs : ∀ k, ∃ x y, F (k + 1) = x ∷ y ∷ F k) (k : V) :
    len (F k) = 2 * k + a0 := by
  sig1_ind k
  case zero => simpa using h0
  case succ k ih =>
    obtain ⟨x, y, hxy⟩ := hs k
    rw [hxy, len_adjoin, len_adjoin, ih]; oring

/-- `onesProgIter e k` consists of `2 * k + 20` states. -/
@[simp] theorem onesProgIter_len (e k : V) : len (onesProgIter e k) = 2 * k + 20 :=
  pairCons_iter_len (onesProgIter e) 20 (by simp) (fun k => ⟨_, _, onesProgIter_succ e k⟩) k

/-- `compileOneQuery e` consists of `2 * e + 22` states. -/
@[simp] theorem compileOneQuery_len (e : V) : len (compileOneQuery e) = 2 * e + 22 := by
  simp only [compileOneQuery, len_adjoin, onesProgIter_len]; oring

private theorem pairCons_iter_after (F : V → V) [𝚺ᴬ₁-Function₁[V] F]
    (hs : ∀ k, ∃ x y, F (k + 1) = x ∷ y ∷ F k) (k r : V) :
    (F k).[2 * k + r] = (F 0).[r] := by
  sig1_ind k
  case zero => simp
  case succ k ih =>
    obtain ⟨x, y, hxy⟩ := hs k
    have hidx : 2 * (k + 1) + r = ((2 * k + r) + 1) + 1 := by oring
    rw [hxy, hidx, nth_adjoin_succ, nth_adjoin_succ, ih]

private theorem onesProgIter_nth_after (e k r : V) :
    (onesProgIter e k).[2 * k + r] = (afterOnesProg e).[r] :=
  (pairCons_iter_after (onesProgIter e) (fun k => ⟨_, _, onesProgIter_succ e k⟩) k r).trans
    (by rw [onesProgIter_zero])

private theorem onesProgIter_nth_pair (F : V → V) [𝚺ᴬ₁-Function₁[V] F] (e : V)
    (hs : ∀ k, F (k + 1) = jumpRow (2 * (e - k) + 1) 10 ∷ jumpRow (2 * (e - k) + 2) 7 ∷ F k) :
    ∀ k, k ≤ e → ∀ j < k,
      (F k).[2 * j] = jumpRow (2 * (e - k + j + 1) + 1) 10 ∧
      (F k).[2 * j + 1] = jumpRow (2 * (e - k + j + 1) + 2) 7 := by
  pi1_intro k
  case zero => intro _ j hj; exact not_lt0 hj
  case succ k ih =>
    intro hk j hj
    have hk_lt : k < e := lt_s hk
    have hsub : e - (k + 1) + 1 = e - k := sub_s1 hk_lt
    rcases zero_or_succ j with rfl | ⟨j', rfl⟩
    · have hc0 : (jumpRow (2 * (e - k) + 1) 10 ∷ jumpRow (2 * (e - k) + 2) 7 ∷ F k).[0] =
          jumpRow (2 * (e - k) + 1) 10 := nth_adjoin_zero _ _
      have hc1 : (jumpRow (2 * (e - k) + 1) 10 ∷ jumpRow (2 * (e - k) + 2) 7 ∷ F k).[1] =
          jumpRow (2 * (e - k) + 2) 7 := by
        rw [show (1 : V) = 0 + 1 by simp, nth_adjoin_succ, nth_adjoin_zero]
      rw [hs k, mul_zero, zero_add, hc0, hc1, add_zero, hsub]
      exact ⟨rfl, rfl⟩
    · have hj' : j' < k := lt_of_add_lt_add_right hj
      have hshift : e - (k + 1) + (j' + 1) + 1 = e - k + j' + 1 := by
        calc e - (k + 1) + (j' + 1) + 1 = (e - (k + 1) + 1) + j' + 1 := by ac_rfl
          _ = e - k + j' + 1 := by rw [hsub]
      obtain ⟨ih0, ih1⟩ := ih (le_of_lt hk_lt) j' hj'
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hs k, show 2 * (j' + 1) = ((2 * j') + 1) + 1 by oring]
        rw [nth_adjoin_succ, nth_adjoin_succ, ih0, hshift]
      · conv_lhs => rw [hs k, show 2 * (j' + 1) + 1 = ((2 * j' + 1) + 1) + 1 by oring]
        rw [nth_adjoin_succ, nth_adjoin_succ, ih1, hshift]

/-- State `0` of `compileOneQuery e` writes leading packet bit `0` (op `9`) onto the query tape and jumps to state `1`. -/
theorem compileOneQuery_nth_zero (e : V) : (compileOneQuery e).[0] = jumpRow 1 9 := by simp [compileOneQuery]

/-- State `1` of `compileOneQuery e` moves the query head right (op `7`) and jumps to state `2`. -/
theorem compileOneQuery_nth_one (e : V) : (compileOneQuery e).[1] = jumpRow 2 7 := by
  rw [compileOneQuery, show (1 : V) = 0 + 1 by simp, nth_adjoin_succ, nth_adjoin_zero]

/-- For `j < e`, states `2 * j + 2` and `2 * j + 3` of `compileOneQuery e` write `1` (op `10`) and move the query head right (op `7`). -/
theorem compileOneQuery_nth_ones (e : V) {j : V} (hj : j < e) :
    (compileOneQuery e).[2 * j + 2] = jumpRow (2 * j + 3) 10 ∧
    (compileOneQuery e).[2 * j + 3] = jumpRow (2 * j + 4) 7 := by
  obtain ⟨h0, h1⟩ := onesProgIter_nth_pair (onesProgIter e) e (onesProgIter_succ e) e (le_refl e) j hj
  rw [Arithmetic.sub_self, zero_add] at h0 h1
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [compileOneQuery, show 2 * j + 2 = ((2 * j) + 1) + 1 by oring]
    rw [nth_adjoin_succ, nth_adjoin_succ, h0, show 2 * (j + 1) + 1 = 2 * j + 3 by oring]
  · conv_lhs => rw [compileOneQuery, show 2 * j + 3 = ((2 * j + 1) + 1) + 1 by oring]
    rw [nth_adjoin_succ, nth_adjoin_succ, h1, show 2 * (j + 1) + 2 = 2 * j + 4 by oring]

/-- State `2 * e + 2` of `compileOneQuery e` writes the terminating `0` of unary `e` (op `9`). -/
theorem compileOneQuery_nth_end0 (e : V) :
    (compileOneQuery e).[2 * e + 2] = jumpRow (2 * e + 3) 9 := by
  have ha : 2 * e + 2 = ((2 * e + 0) + 1) + 1 := by oring
  rw [compileOneQuery, ha, nth_adjoin_succ, nth_adjoin_succ, onesProgIter_nth_after, afterOnesProg, nth_adjoin_zero]

/-- State `2 * e + 3` of `compileOneQuery e` moves the query head right (op `7`) into the tail program at `2 * e + 4`. -/
theorem compileOneQuery_nth_end1 (e : V) :
    (compileOneQuery e).[2 * e + 3] = jumpRow (2 * e + 4) 7 := by
  have ha : 2 * e + 3 = ((2 * e + (0 + 1)) + 1) + 1 := by oring
  rw [compileOneQuery, ha, nth_adjoin_succ, nth_adjoin_succ, onesProgIter_nth_after,
    afterOnesProg, nth_adjoin_succ, nth_adjoin_zero]

/-- For any offset `d`, state `2 * e + 4 + d` of `compileOneQuery e` equals state `d` of `tailProg (2 * e + 4)`. -/
theorem compileOneQuery_nth_tail (e d : V) :
    (compileOneQuery e).[2 * e + 4 + d] = (tailProg (2 * e + 4)).[d] := by
  have ha : 2 * e + 4 + d = ((2 * e + ((d + 1) + 1)) + 1) + 1 := by oring
  rw [compileOneQuery, ha, nth_adjoin_succ, nth_adjoin_succ, onesProgIter_nth_after,
    afterOnesProg, nth_adjoin_succ, nth_adjoin_succ]

private theorem nth_adjoin_one (a s : V) : (a ∷ s).[1] = s.[0] := by simpa using nth_adjoin_succ a s 0

/-- Explicit row-by-row table of all `18` states `0 .. 17` of `tailProg B`. -/
theorem tailProg_rows (B : V) :
    (tailProg B).[0] = wRow (pack (B + 3) (B + 3) 9) (pack (B + 1) (B + 1) 10) (pack (B + 1) (B + 1) 10) ∧
    (tailProg B).[1] = jumpRow (B + 2) 7 ∧
    (tailProg B).[2] = jumpRow B 2 ∧
    (tailProg B).[3] = jumpRow (B + 4) 7 ∧
    (tailProg B).[4] = jumpRow (B + 5) 1 ∧
    (tailProg B).[5] = wRow (pack (B + 6) (B + 6) 2) (pack (B + 5) (B + 5) 1) (pack (B + 5) (B + 5) 1) ∧
    (tailProg B).[6] = wRow (pack (B + 9) (B + 9) 1) (pack (B + 7) (B + 7) 9) (pack (B + 7) (B + 7) 10) ∧
    (tailProg B).[7] = jumpRow (B + 8) 7 ∧
    (tailProg B).[8] = jumpRow (B + 6) 2 ∧
    (tailProg B).[9] = wRow (pack (B + 10) (B + 10) 2) (pack (B + 9) (B + 9) 1) (pack (B + 9) (B + 9) 1) ∧
    (tailProg B).[10] = wRow (pack (B + 11) (B + 11) 9) (pack (B + 10) (B + 10) 2) (pack (B + 10) (B + 10) 2) ∧
    (tailProg B).[11] = jumpRow (B + 12) 7 ∧
    (tailProg B).[12] = jumpRow (B + 13) 6 ∧
    (tailProg B).[13] = qRow (pack (B + 14) (B + 14) 7) (pack (B + 13) (B + 13) 6) (pack (B + 13) (B + 13) 6) ∧
    (tailProg B).[14] = repeat9 (pack (B + 15) (B + 16) 11) ∧
    (tailProg B).[15] = jumpRow (B + 17) 4 ∧
    (tailProg B).[16] = jumpRow (B + 17) 5 ∧
    (tailProg B).[17] = jumpRow (B + 17) 0 := by
  have s0 (a b : V) : (a ∷ b).[0] = a := nth_adjoin_zero a b
  have st (k a b : V) : (a ∷ b).[k + 1] = b.[k] := nth_adjoin_succ a b k
  simp only [tailProg, tailProgB, tailProgC, ← Nat.cast_ofNat (R := V)]
  simp only [Nat.cast_succ, st, s0, nth_adjoin_one, Nat.cast_zero, and_self]

end OneQueryCompiler

/-! ## Standard `Nat` Correspondence for `compileOneQuery` -/

section OneQueryCompilerNat
open PNP.OneQueryCandidate
private abbrev syms : List PNP.BinaryMachine.Symbol := [none, some false, some true]
private abbrev encRow (ns : List Node) (s : Node) :=
  syms.flatMap fun w => syms.map fun q => let r := s.instruction w q; (address ns r.1, address ns r.2.1, r.2.2)
private noncomputable abbrev pkAddr (ns : List Node) (r : String × String × Nat) : Nat :=
  pack (V := Nat) (address ns r.1) (address ns r.2.1) r.2.2

private theorem range_flatMap_pair (m : Nat) (f g : Nat → Node) :
    let ls := (List.range m).flatMap fun j => [f j, g j]
    ls.length = 2 * m ∧ ∀ i < m, ls[2 * i]? = some (f i) ∧ ls[2 * i + 1]? = some (g i) := by
  induction m with
  | zero => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by rw [List.range_succ, List.flatMap_append, List.length_append, hlen]; simp; omega, fun i hi => ?_⟩
    simp only [List.range_succ, List.flatMap_append]
    by_cases him : i < m
    · rw [List.getElem?_append_left (by rw [hlen]; omega), List.getElem?_append_left (by rw [hlen]; omega)]
      exact hget i him
    · obtain rfl : i = m := by omega
      rw [List.getElem?_append_right (by rw [hlen]), List.getElem?_append_right (by rw [hlen]; omega)]
      simp [hlen, show 2 * i + 1 - 2 * i = 1 by omega]

private theorem address_of_getElem? (ns : List Node)
    (hn : (ns.map Node.name).Nodup) {k : Nat} {z : Node}
    (hk : ns[k]? = some z) : address ns z.name = k := by
  have hget := PNP.OneQueryTableFacts.address_get ns hn z (List.mem_of_getElem? hk)
  set names := ns.map Node.name
  obtain ⟨_, ea⟩ := List.getElem?_eq_some_iff.mp (show names[address ns z.name]? = some z.name by simp [names, hget])
  obtain ⟨_, eb⟩ := List.getElem?_eq_some_iff.mp (show names[k]? = some z.name by simp [names, hk])
  exact (List.Nodup.getElem_inj_iff hn).mp (ea.trans eb.symm)

private theorem encode_program_row (ns : List Node) (s : Node) : (Encodable.encode (encRow ns s) : Nat) =
    nth9 (V := Nat) (pkAddr ns (s.instruction none none)) (pkAddr ns (s.instruction none (some false))) (pkAddr ns (s.instruction none (some true)))
      (pkAddr ns (s.instruction (some false) none)) (pkAddr ns (s.instruction (some false) (some false))) (pkAddr ns (s.instruction (some false) (some true)))
      (pkAddr ns (s.instruction (some true) none)) (pkAddr ns (s.instruction (some true) (some false))) (pkAddr ns (s.instruction (some true) (some true))) := by
  have hins : ∀ a b c : Nat, (Encodable.encode ((a, b, c) : Nat × Nat × Nat) : Nat) = pack (V := Nat) a b c :=
    fun a b c => by simp [pack, nat_pair_eq, Encodable.encode_prod_val]
  dsimp only [encRow, syms, List.flatMap, List.flatten, List.map, List.append]
  simp only [PNP.ArithmeticMachine.encode_list_cons, PNP.ArithmeticMachine.encode_list_nil, nth9, hins]
private theorem encode_jump (ns : List Node) (nm nxt : String) (op : Nat) :
    (Encodable.encode (encRow ns (jump nm nxt op)) : Nat) = jumpRow (V := Nat) (address ns nxt) op := encode_program_row ns _
private theorem encode_wNode (ns : List Node) (nm : String) (f : PNP.BinaryMachine.Symbol → String × String × Nat) :
    (Encodable.encode (encRow ns (node nm (fun w _ => f w))) : Nat) =
    wRow (V := Nat) (pkAddr ns (f none)) (pkAddr ns (f (some false))) (pkAddr ns (f (some true))) := encode_program_row ns _
private theorem encode_qNode (ns : List Node) (nm : String) (f : PNP.BinaryMachine.Symbol → String × String × Nat) :
    (Encodable.encode (encRow ns (node nm (fun _ q => f q))) : Nat) =
    qRow (V := Nat) (pkAddr ns (f none)) (pkAddr ns (f (some false))) (pkAddr ns (f (some true))) := encode_program_row ns _
private theorem encode_constNode (ns : List Node) (nm a b : String) (op : Nat) :
    (Encodable.encode (encRow ns (node nm (fun _ _ => (a, b, op)))) : Nat) =
    repeat9 (V := Nat) (pack (address ns a) (address ns b) op) := encode_program_row ns _

/-- On `Nat`, `compileOneQuery e` equals the exact encoded program `OracleOneQueryReduction.code e 0 0`. -/
theorem compileOneQuery_nat (e : Nat) :
    compileOneQuery (V := Nat) e = PNP.OracleOneQueryReduction.code e 0 0 := by
  unfold PNP.OracleOneQueryReduction.code PNP.OneQueryCandidate.program
  have hnodup := PNP.OneQueryTableFacts.names_nodup e 0 0
  set front : List Bool := [false] ++ List.replicate e true ++ [false]
  have hfront_len : front.length = e + 2 := by simp [front]
  set em := emit "prefix" front "count"
  obtain ⟨hem_len_raw, hem_get⟩ := range_flatMap_pair front.length
    (fun i => jump ("prefix" ++ toString i) ("prefix" ++ toString i ++ "R") (if front[i]?.getD false then 10 else 9))
    (fun i => jump ("prefix" ++ toString i ++ "R") (if i + 1 = front.length then "count" else "prefix" ++ toString (i + 1)) 7)
  have hem_len : em.length = 2 * e + 4 := by dsimp only [em, emit]; omega
  set tailNodes : List Node :=
    [node "count" (fun w _ => if w = none then ("countEndR", "countEndR", 9) else ("countQR", "countQR", 10)),
     jump "countQR" "countWR" 7,
     jump "countWR" "count" 2,
     jump "countEndR" "restore1" 7,
     jump "restore1" "restore1Scan" 1,
     node "restore1Scan" (fun w _ => if w = none then ("copy", "copy", 2) else ("restore1Scan", "restore1Scan", 1)),
     node "copy" (fun w _ => match w with | none => ("restore2Scan", "restore2Scan", 1) | some z => ("copyQR", "copyQR", if z then 10 else 9)),
     jump "copyQR" "copyWR" 7,
     jump "copyWR" "copy" 2,
     node "restore2Scan" (fun w _ => if w = none then ("exp", "exp", 2) else ("restore2Scan", "restore2Scan", 1)),
     node "exp" (fun w _ => if w = none then ("expEndR", "expEndR", 9) else ("exp", "exp", 2)),
     jump "expEndR" "queryBack" 7,
     jump "queryBack" "queryBackScan" 6,
     node "queryBackScan" (fun _ q => if q = none then ("ask", "ask", 7) else ("queryBackScan", "queryBackScan", 6)),
     node "ask" (fun _ _ => ("false", "true", 11)),
     jump "false" "halt" 4,
     jump "true" "halt" 5,
     jump "halt" "halt" 0]
  have hns_eq : nodes e 0 0 = em ++ tailNodes := by
    have hem0 : emit "beta" (List.replicate 0 true) "exp" = [] := rfl
    change em ++ [tailNodes[0], tailNodes[1], tailNodes[2], tailNodes[3], tailNodes[4],
      tailNodes[5], tailNodes[6], tailNodes[7], tailNodes[8], tailNodes[9]] ++
      emit "beta" (List.replicate 0 true) "exp" ++
      [tailNodes[10]] ++
      [tailNodes[11], tailNodes[12], tailNodes[13], tailNodes[14], tailNodes[15], tailNodes[16], tailNodes[17]] = em ++ tailNodes
    rw [hem0]; simp only [List.append_assoc, List.nil_append, List.cons_append]; rfl
  generalize nodes e 0 0 = ns at hnodup hns_eq ⊢
  set prog : PNP.OracleTapeMachine.Program := ns.map fun s =>
    syms.flatMap fun w =>
      syms.map fun q =>
        let r := s.instruction w q
        (address ns r.1, address ns r.2.1, r.2.2)
  have hns_len : ns.length = 2 * e + 22 := by rw [hns_eq, List.length_append, hem_len]; rfl
  have hprog_len : prog.length = 2 * e + 22 := by dsimp only [prog]; rw [List.length_map]; exact hns_len
  have htail_get? (d : Nat) (hd : d < 18) : ns[2 * e + 4 + d]? = tailNodes[d]? := by
    rw [hns_eq, List.getElem?_append_right (by rw [hem_len]; omega)]; congr 1; omega
  have hadr_tail (d : Nat) (z : Node) (hz : tailNodes[d]? = some z) : address ns z.name = 2 * e + 4 + d :=
    address_of_getElem? ns hnodup ((htail_get? d (List.getElem?_eq_some_iff.mp hz).1).trans hz)
  have hpre_even? (i : Nat) (hi : i < e + 2) : ns[2 * i]? =
      some (jump ("prefix" ++ toString i) ("prefix" ++ toString i ++ "R") (if front[i]?.getD false then 10 else 9)) := by
    rw [hns_eq, List.getElem?_append_left (by rw [hem_len]; omega)]; exact (hem_get i (hfront_len ▸ hi)).1
  have hpre_odd? (i : Nat) (hi : i < e + 2) : ns[2 * i + 1]? =
      some (jump ("prefix" ++ toString i ++ "R") (if i + 1 = front.length then "count" else "prefix" ++ toString (i + 1)) 7) := by
    rw [hns_eq, List.getElem?_append_left (by rw [hem_len]; omega)]; exact (hem_get i (hfront_len ▸ hi)).2
  have hadr_pre (i : Nat) (hi : i < e + 2) : address ns ("prefix" ++ toString i) = 2 * i :=
    address_of_getElem? ns hnodup (hpre_even? i hi)
  have hadr_preR (i : Nat) (hi : i < e + 2) : address ns ("prefix" ++ toString i ++ "R") = 2 * i + 1 :=
    address_of_getElem? ns hnodup (hpre_odd? i hi)
  have a0 := hadr_tail 0 _ rfl; have a1 := hadr_tail 1 _ rfl
  have a2 := hadr_tail 2 _ rfl; have a3 := hadr_tail 3 _ rfl
  have a4 := hadr_tail 4 _ rfl; have a5 := hadr_tail 5 _ rfl
  have a6 := hadr_tail 6 _ rfl; have a7 := hadr_tail 7 _ rfl
  have a8 := hadr_tail 8 _ rfl; have a9 := hadr_tail 9 _ rfl
  have a10 := hadr_tail 10 _ rfl; have a11 := hadr_tail 11 _ rfl
  have a12 := hadr_tail 12 _ rfl; have a13 := hadr_tail 13 _ rfl
  have a14 := hadr_tail 14 _ rfl; have a15 := hadr_tail 15 _ rfl
  have a16 := hadr_tail 16 _ rfl; have a17 := hadr_tail 17 _ rfl
  dsimp only [Node.name, jump, node] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  apply nth_ext
  · rw [compileOneQuery_len, PNP.ArithmeticMachine.len_encode_list, hprog_len]; rfl
  · intro q hq
    rw [compileOneQuery_len] at hq
    have hq' : Nat.lt q (2 * e + 22) := hq
    rw [PNP.ArithmeticMachine.nth_encode_list prog q (hprog_len ▸ hq')]
    let z := ns[q]'(hns_len ▸ hq')
    have hz : ns[q]? = some z := List.getElem?_eq_some_iff.mpr ⟨hns_len ▸ hq', rfl⟩
    have hp_get : prog[q]'(hprog_len ▸ hq') = encRow ns z := by
      apply Option.some.inj
      rw [← List.getElem?_eq_some_iff.mpr ⟨hprog_len ▸ hq', rfl⟩]
      dsimp only [prog]; rw [List.getElem?_map, hz]; rfl
    rw [hp_get]
    by_cases hpre : q < 2 * e + 4
    · set i := q / 2
      have hi : i < e + 2 := by omega
      rcases (by omega : q = 2 * i ∨ q = 2 * i + 1) with hqe | hqo
      · rw [Option.some.inj (hz.symm.trans (hqe ▸ hpre_even? i hi)), encode_jump, hadr_preR i hi]
        by_cases hi0 : i = 0
        · rw [show q = 0 by omega, hi0, compileOneQuery_nth_zero]
          have hf0 : front[0]?.getD false = false := rfl
          rw [hf0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
        · by_cases hie : i = e + 1
          · have h1 : (compileOneQuery (V := Nat) e).[2 * e + 2] = jumpRow (V := Nat) (2 * e + 3) 9 :=
              compileOneQuery_nth_end0 (V := Nat) e
            rw [show q = 2 * e + 2 by omega, hie, h1]
            have hfe : front[e + 1]?.getD false = false := by
              rw [show front = ([false] ++ List.replicate e true) ++ [false] by simp [front, List.append_assoc],
                List.getElem?_append_right (by simp)]; simp
            rw [hfe, show 2 * (e + 1) + 1 = 2 * e + 3 by omega]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
          · obtain ⟨j, hj_eq⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            have hj : j < e := by omega
            have h1 : (compileOneQuery (V := Nat) e).[2 * j + 2] = jumpRow (V := Nat) (2 * j + 3) 10 :=
              (compileOneQuery_nth_ones (V := Nat) e hj).1
            rw [show q = 2 * j + 2 by omega, hj_eq, h1]
            have hfj : front[j + 1]?.getD false = true := by
              rw [show front = ([false] ++ List.replicate e true) ++ [false] by simp [front, List.append_assoc],
                List.getElem?_append_left (by simp [hj])]; simp [hj]
            rw [hfj, show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
      · rw [Option.some.inj (hz.symm.trans (hqo ▸ hpre_odd? i hi)), encode_jump]
        by_cases hi0 : i = 0
        · rw [show q = 1 by omega, hi0, compileOneQuery_nth_one,
            ite_eq_right (by rw [hfront_len]; omega), hadr_pre 1 (by omega)]
          simp only [OfNat.ofNat, One.one, natCast_nat]
        · by_cases hie : i = e + 1
          · have h1 : (compileOneQuery (V := Nat) e).[2 * e + 3] = jumpRow (V := Nat) (2 * e + 4) 7 :=
              compileOneQuery_nth_end1 (V := Nat) e
            rw [show q = 2 * e + 3 by omega, hie, h1, ite_eq_left (by rw [hfront_len]), a0, Nat.add_zero]
          · obtain ⟨j, hj_eq⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            have hj : j < e := by omega
            have h1 : (compileOneQuery (V := Nat) e).[2 * j + 3] = jumpRow (V := Nat) (2 * j + 4) 7 :=
              (compileOneQuery_nth_ones (V := Nat) e hj).2
            rw [show q = 2 * j + 3 by omega, hj_eq, h1, ite_eq_right (by rw [hfront_len]; omega),
              show j + 1 + 1 = j + 2 from rfl, hadr_pre (j + 2) (by omega), show 2 * (j + 2) = 2 * j + 4 by omega]
    · obtain ⟨d, hd_eq⟩ : ∃ d, q = 2 * e + 4 + d := ⟨q - (2 * e + 4), by omega⟩
      have hd : d < 18 := by omega
      have hzt : tailNodes[d]? = some z := (htail_get? d hd).symm.trans (hd_eq ▸ hz)
      have h1 : (compileOneQuery (V := Nat) e).[2 * e + 4 + d] = (tailProg (V := Nat) (2 * e + 4)).[d] :=
        compileOneQuery_nth_tail (V := Nat) e d
      rw [hd_eq, h1]
      obtain ⟨tr0, tr1, tr2, tr3, tr4, tr5, tr6, tr7, tr8, tr9, tr10, tr11, tr12, tr13, tr14, tr15, tr16, tr17⟩ :=
        tailProg_rows (V := Nat) (2 * e + 4)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, OfNat.ofNat, Zero.zero, One.one, natCast_nat] at tr0 tr1 tr2 tr3 tr4 tr5 tr6 tr7 tr8 tr9 tr10 tr11 tr12 tr13 tr14 tr15 tr16 tr17
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
      case succ => exact absurd hd (by omega)
      all_goals
        dsimp only [tailNodes, List.getElem?_cons_zero, List.getElem?_cons_succ] at hzt
        rw [← Option.some.inj hzt]
        simp only [tr0, tr1, tr2, tr3, tr4, tr5, tr6, tr7, tr8, tr9, tr10, tr11, tr12, tr13, tr14, tr15, tr16, tr17,
          encode_jump, encode_constNode, encode_wNode, encode_qNode, pkAddr, reduceCtorEq, ↓reduceIte,
          a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
          Nat.add_zero, OfNat.ofNat, Zero.zero, One.one, natCast_nat]

/-- `𝚺ᴬ₁` absoluteness: in any `𝗜𝚺₁` model `V`, `compileOneQuery (e : V)` equals the numeral cast of `OracleOneQueryReduction.code e 0 0`. -/
theorem compileOneQuery_natCast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Nat) :
    compileOneQuery (e : V) = ((PNP.OracleOneQueryReduction.code e 0 0 : Nat) : V) := by
  rw [← compileOneQuery_nat]
  simpa using (DefinedFunction.shigmaOne_absolute_func V compileOneQuery_defined compileOneQuery_defined ![e]).symm

end OneQueryCompilerNat

/-! ## Uniform `𝗜𝚺₁` Linear-Clock Symbolic Execution of `compileOneQuery e` -/

section UniformOneQuerySolver
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem znth_word_dichotomy {y : V} (hy : Word y) (k : V) : znth y k = 0 ∨ znth y k = 1 := by
  by_cases hk : k < lh y
  · exact le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hy.2 k hk))
  · exact Or.inl (znth_prop_not (Or.inr (not_lt.mp hk)))

private theorem pkt_parts (e x : V) :
    let n := wlen x; let p0 := (0 : V) ⁀' 0; let p1 := appendUnary p0 e; let p2 := appendUnary p1 n; let p3 := concatWord p2 x
    Word p0 ∧ Word p1 ∧ Word p2 ∧ Word p3 ∧ lh p0 = 1 ∧ lh p1 = e + 2 ∧ lh p2 = e + n + 3 ∧ lh p3 = e + 2 * n + 3 := by
  dsimp only; set n := wlen x
  have hw0 : Word ((0 : V) ⁀' 0) := word_zero.append t2
  have hw1 := appendUnary_word hw0 e; have hw2 := appendUnary_word hw1 n; have hw3 := concatWord_word (appendUnary (appendUnary ((0 : V) ⁀' 0) e) n) x
  have hl0 : lh ((0 : V) ⁀' 0) = 1 := by simp [sequence_zero.lh_seqCons]
  have hl1 : lh (appendUnary ((0 : V) ⁀' 0) e) = e + 2 := by rw [appendUnary_lh hw0.1, hl0]; oring
  have hl2 : lh (appendUnary (appendUnary ((0 : V) ⁀' 0) e) n) = e + n + 3 := by rw [appendUnary_lh hw1.1, hl1]; oring
  exact ⟨hw0, hw1, hw2, hw3, hl0, hl1, hl2, by rw [concatWord_lh, length_of_word hw2, hl2]; oring⟩
private theorem pkt_znth_pre (e x i : V) (hi : i < e + wlen x + 3) :
    znth (encodePacketHFS e x 0) i = znth (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) i := by
  obtain ⟨_, _, hw2, hw3, _, _, hl2, hl3⟩ := pkt_parts e x
  have hi3 : i < e + 2 * wlen x + 3 := lt_of_lt_of_le hi (by rw [show e + 2 * wlen x + 3 = (e + wlen x + 3) + wlen x by oring]; exact le_self_add)
  dsimp only [encodePacketHFS]; rw [appendUnary_znth_old hw3.1 0 (hl3 ▸ hi3), concatWord_znth_left _ _ (by rw [length_of_word hw2, hl2]; exact hi), norm_of_word hw2]
private theorem encodePacketHFS_znth_e_ones (e x : V) {j : V} (hj : j < e) : znth (encodePacketHFS e x 0) (1 + j) = 1 := by
  obtain ⟨hw0, hw1, _, _, hl0, hl1, _, _⟩ := pkt_parts e x
  have hi1 : 1 + j < e + 2 := by rw [show e + 2 = 1 + (e + 1) by oring]; exact add_lt_add_right (lt_trans hj (lt_add_one e)) 1
  have hi2 : 1 + j < e + wlen x + 3 := lt_of_lt_of_le hi1 (by rw [show e + wlen x + 3 = (e + 2) + (wlen x + 1) by oring]; exact le_self_add)
  rw [pkt_znth_pre e x _ hi2, appendUnary_znth_old hw1.1 (wlen x) (hl1 ▸ hi1), show 1 + j = lh ((0 : V) ⁀' 0) + j by rw [hl0], appendUnary_znth_ones hw0.1 e hj]
private theorem encodePacketHFS_znth_e_end (e x : V) : znth (encodePacketHFS e x 0) (e + 1) = 0 := by
  obtain ⟨hw0, hw1, _, _, hl0, hl1, _, _⟩ := pkt_parts e x
  have hi1 : e + 1 < e + 2 := by rw [show e + 2 = (e + 1) + 1 by oring]; exact lt_add_one _
  have hi2 : e + 1 < e + wlen x + 3 := lt_of_lt_of_le hi1 (by rw [show e + wlen x + 3 = (e + 2) + (wlen x + 1) by oring]; exact le_self_add)
  rw [pkt_znth_pre e x _ hi2, appendUnary_znth_old hw1.1 (wlen x) (hl1 ▸ hi1), show e + 1 = lh ((0 : V) ⁀' 0) + e by rw [hl0, add_comm], appendUnary_znth_zero hw0.1 e]
private theorem encodePacketHFS_znth_n_ones (e x : V) {k : V} (hk : k < wlen x) : znth (encodePacketHFS e x 0) (e + 2 + k) = 1 := by
  obtain ⟨_, hw1, _, _, _, hl1, _, _⟩ := pkt_parts e x
  have hi2 : e + 2 + k < e + wlen x + 3 := by rw [show e + wlen x + 3 = (e + 2) + (wlen x + 1) by oring]; exact add_lt_add_right (lt_trans hk (lt_add_one (wlen x))) (e + 2)
  rw [pkt_znth_pre e x _ hi2, show e + 2 + k = lh (appendUnary ((0 : V) ⁀' 0) e) + k by rw [hl1], appendUnary_znth_ones hw1.1 (wlen x) hk]
private theorem encodePacketHFS_znth_n_end (e x : V) : znth (encodePacketHFS e x 0) (e + wlen x + 2) = 0 := by
  obtain ⟨_, hw1, _, _, _, hl1, _, _⟩ := pkt_parts e x
  have hi2 : e + wlen x + 2 < e + wlen x + 3 := by rw [show e + wlen x + 3 = (e + wlen x + 2) + 1 by oring]; exact lt_add_one _
  rw [pkt_znth_pre e x _ hi2, show e + wlen x + 2 = lh (appendUnary ((0 : V) ⁀' 0) e) + wlen x by rw [hl1]; oring, appendUnary_znth_zero hw1.1 (wlen x)]
private theorem encodePacketHFS_znth_body (e x : V) {k : V} (hk : k < wlen x) : znth (encodePacketHFS e x 0) (e + wlen x + 3 + k) = znth (norm x) k := by
  obtain ⟨_, _, hw2, hw3, _, _, hl2, hl3⟩ := pkt_parts e x; set n := wlen x
  have hi3 : e + n + 3 + k < e + 2 * n + 3 := by rw [show e + 2 * n + 3 = (e + n + 3) + n by oring]; exact add_lt_add_right hk (e + n + 3)
  dsimp only [encodePacketHFS]; rw [appendUnary_znth_old hw3.1 0 (hl3 ▸ hi3),
    show e + n + 3 + k = wlen (appendUnary (appendUnary ((0 : V) ⁀' 0) e) n) + k by rw [length_of_word hw2, hl2], concatWord_znth_right _ _ hk]
private theorem encodePacketHFS_znth_last (e x : V) : znth (encodePacketHFS e x 0) (e + 2 * wlen x + 3) = 0 := by
  obtain ⟨_, _, _, hw3, _, _, _, hl3⟩ := pkt_parts e x; dsimp only [encodePacketHFS]
  rw [show e + 2 * wlen x + 3 = lh (concatWord (appendUnary (appendUnary ((0 : V) ⁀' 0) e) (wlen x)) x) + 0 by rw [hl3, add_zero],
    appendUnary_znth_zero hw3.1 0]

/-- Primitive-recursion blueprint pushing the first `k` tape-encoded bits `(znth y i + 1)` onto a left-tape stack `acc`. -/
def revWordBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z y acc. z = acc”
  succ := .mkSigma “u prev k y acc. ∃ b, !znthDef b y k ∧ !adjoinDef u (b + 1) prev”

/-- Model-level `PR.Construction` realizing `revWordBlueprint` in `V`. -/
noncomputable def revWordConstruction : PR.Construction V revWordBlueprint where
  zero := fun p => p 1
  succ := fun p k prev => (znth (p 0) k + 1) ∷ prev
  zero_defined := .mk fun _ => by simp [revWordBlueprint]
  succ_defined := .mk fun _ => by simp [revWordBlueprint]

/-- Builds the reversed left-tape stack of the first `k` bits of HFS word `y` (encoded as `1`/`2`) pushed onto `acc`. -/
noncomputable def revWord (y acc k : V) : V := revWordConstruction.result ![y, acc] k
/-- `𝚺ᴬ₁` graph formula defining `(k, y, acc) ↦ revWord y acc k`. -/
def revWordDef : 𝚺ᴬ₁.Semisentence 4 := revWordBlueprint.resultDef
instance revWord_defined : 𝚺ᴬ₁-Function₃[V] (fun k y acc => revWord y acc k) via revWordDef :=
  .mk fun _ => by simp [revWordDef, revWord, revWordConstruction.result_defined_iff]; rfl
/-- `𝚺ᴬ₁` graph formula defining `revWord` in argument order `(y, acc, k)`. -/
def revWordOrderedDef : 𝚺ᴬ₁.Semisentence 4 := revWordDef.rew (Rew.subst ![#0, #3, #1, #2])
instance revWord_ordered_defined : 𝚺ᴬ₁-Function₃[V] revWord via revWordOrderedDef :=
  .mk fun _ => by simp [revWordOrderedDef]
instance revWord_ordered_definable : 𝚺ᴬ₁-Function₃[V] revWord := revWord_ordered_defined.to_definable

/-- Pushing zero bits leaves the left-tape accumulator `acc` unchanged. -/
@[simp] theorem revWord_zero (y acc : V) : revWord y acc 0 = acc :=
  revWordConstruction.result_zero ![y, acc]

/-- Recursive step of `revWord`: pushes `znth y k + 1` onto the left-tape stack. -/
@[simp] theorem revWord_succ (y acc k : V) :
    revWord y acc (k + 1) = (znth y k + 1) ∷ revWord y acc k :=
  revWordConstruction.result_succ ![y, acc] k

/-- Primitive-recursion blueprint pushing the suffix of `m` tape-encoded bits of `y` ending at index `L` onto right-tape tail `rend`. -/
def fwdWordBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “z y L rend. z = rend”
  succ := .mkSigma “u prev m y L rend. ∃ idx b, !subDef idx L (m + 1) ∧ !znthDef b y idx ∧ !adjoinDef u (b + 1) prev”

/-- Model-level `PR.Construction` realizing `fwdWordBlueprint` in `V`. -/
noncomputable def fwdWordConstruction : PR.Construction V fwdWordBlueprint where
  zero := fun p => p 2
  succ := fun p m prev => (znth (p 0) (p 1 - (m + 1)) + 1) ∷ prev
  zero_defined := .mk fun _ => by simp [fwdWordBlueprint]
  succ_defined := .mk fun _ => by simp [fwdWordBlueprint]

/-- Builds the forward right-tape stack of the last `m` bits of `y[0 .. L)` (encoded as `1`/`2`) ahead of tail `rend`. -/
noncomputable def fwdWord (y L rend m : V) : V := fwdWordConstruction.result ![y, L, rend] m
instance fwdWord_step_definable (y L rend : V) : 𝚺ᴬ₁-Function₁[V] (fwdWord y L rend) :=
  (fwdWordConstruction.result_defined.to_definable.retractiont
    ![#0, #1, &y, &L, &rend]).of_iff fun _ => by simp [fwdWord, Matrix.fun_eq_vec_three]

/-- Zero remaining bits yields the right-tape tail `rend`. -/
@[simp] theorem fwdWord_zero (y L rend : V) : fwdWord y L rend 0 = rend :=
  fwdWordConstruction.result_zero ![y, L, rend]

/-- Recursive step of `fwdWord`: prepends `znth y (L - (m + 1)) + 1` onto the right-tape stack. -/
@[simp] theorem fwdWord_succ (y L rend m : V) :
    fwdWord y L rend (m + 1) = (znth y (L - (m + 1)) + 1) ∷ fwdWord y L rend m :=
  fwdWordConstruction.result_succ ![y, L, rend] m

/-- When `rend = 0`, `fwdWord y L 0 m` coincides with `ArithmeticInput.scan y L m`. -/
theorem fwdWord_eq_scan (y L m : V) : fwdWord y L 0 m = PNP.ArithmeticInput.scan y L m := by
  sig1_ind m
  case zero => simp
  case succ m ih => rw [fwdWord_succ, PNP.ArithmeticInput.scan_succ, ih]

/-- `fwdWord (norm x) (wlen x) 0 (wlen x)` equals the initial work-tape encoding `input x`. -/
theorem fwdWord_input (x : V) :
    fwdWord (norm x) (wlen x) 0 (wlen x) = input x :=
  fwdWord_eq_scan (norm x) (wlen x) (wlen x)

/-- Constructs a tape triple `pack l (fstIdx s) (sndIdx s)` whose head symbol is the top of the right-hand stack `s`. -/
noncomputable def tCursor (l s : V) : V := pack l (fstIdx s) (sndIdx s)
/-- Constructs a tape triple `pack (sndIdx l) (fstIdx l) r` whose head symbol is the top of the left-hand stack `l`. -/
noncomputable def lCursor (l r : V) : V := pack (sndIdx l) (fstIdx l) r

instance tCursor_definable : 𝚺ᴬ₁-Function₂[V] tCursor := sf_f3 (sf_proj 0) (sf_f1 (sf_proj 1)) (sf_f1 (sf_proj 1))
instance lCursor_definable : 𝚺ᴬ₁-Function₂[V] lCursor := sf_f3 (sf_f1 (sf_proj 0)) (sf_f1 (sf_proj 0)) (sf_proj 1)

@[simp] private theorem fstIdx_zero_val : fstIdx (0 : V) = 0 := by simp [fstIdx, pi₁_zero]
@[simp] private theorem sndIdx_zero_val : sndIdx (0 : V) = 0 := by simp [sndIdx, pi₂_zero]

/-- With an empty right stack `0`, `tCursor l 0` puts blank (`0`) under the head and `0` to the right. -/
@[simp] theorem tCursor_zero (l : V) : tCursor l 0 = pack l 0 0 := by simp [tCursor]
/-- With a non-empty right stack `a ∷ s`, `tCursor l (a ∷ s)` places `a` under the head and `s` to the right. -/
@[simp] theorem tCursor_adjoin (l a s : V) : tCursor l (a ∷ s) = pack l a s := by simp [tCursor]
/-- With an empty left stack `0`, `lCursor 0 r` puts `0` to the left and blank (`0`) under the head. -/
@[simp] theorem lCursor_zero (r : V) : lCursor 0 r = pack 0 0 r := by simp [lCursor, fstIdx, sndIdx, pi₁_zero, pi₂_zero]
/-- With a non-empty left stack `a ∷ l`, `lCursor (a ∷ l) r` places `l` to the left and `a` under the head. -/
@[simp] theorem lCursor_adjoin (a l r : V) : lCursor (a ∷ l) r = pack l a r := by simp [lCursor]
/-- The head symbol (`coefficient`) of `tCursor l s` is `fstIdx s`. -/
@[simp] theorem coefficient_tCursor (l s : V) : coefficient (tCursor l s) = fstIdx s := by simp [tCursor]
/-- The right stack (`exponent`) of `tCursor l s` is `sndIdx s`. -/
@[simp] theorem exponent_tCursor (l s : V) : exponent (tCursor l s) = sndIdx s := by simp [tCursor]
/-- The head symbol (`coefficient`) of `lCursor l r` is `fstIdx l`. -/
@[simp] theorem coefficient_lCursor (l r : V) : coefficient (lCursor l r) = fstIdx l := by simp [lCursor]

/-- Rewrites `initOracle x` in cursor form `pack 0 (tCursor 0 (input x)) (pack 0 0 0)`. -/
theorem initOracle_eq_tCursor (x : V) :
    initOracle x = pack 0 (tCursor 0 (input x)) (pack 0 0 0) := by
  simp [initOracle, PNP.ArithmeticEvaluator.init, PNP.ArithmeticExecution.state, tCursor, pack]

/-- For any binary word `y` and blank-headed tail `rend`, the top symbol of `fwdWord y L rend m` is a valid tape symbol `< 3`. -/
theorem fwdWord_head_lt_three {y L rend : V} (hy : Word y) (hrend : fstIdx rend = 0) (m : V) :
    fstIdx (fwdWord y L rend m) < 3 := by
  rcases zero_or_succ m with rfl | ⟨m', rfl⟩
  · rw [fwdWord_zero, hrend]; norm_num
  · rw [fwdWord_succ, fstIdx_adjoin]
    rcases znth_word_dichotomy hy (L - (m' + 1)) with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num

/-- Size lower bound `m + 1 ≤ fwdWord y L (0 ∷ 0) m`, ensuring `queryWordHFS`'s scan bound suffices to read the whole query word. -/
theorem fwdWord_ge_succ (y L m : V) : m + 1 ≤ fwdWord y L (0 ∷ 0) m := by
  sig1_ind m
  case zero => simp [adjoin_def]
  case succ m ih =>
    rw [fwdWord_succ, adjoin_def]
    exact add_le_add_left (le_trans ih (le_pair_right _ _)) 1

/-- Reading the query word from a rewound query tape holding `fwdWord pkt (lh pkt) (0 ∷ 0) (lh pkt)` recovers the binary word `pkt`. -/
theorem cfgQueryWord_fwdWord {pkt : V} (hpkt : Word pkt) (q w ql : V) :
    cfgQueryWord (pack q w (tCursor ql (fwdWord pkt (lh pkt) (0 ∷ 0) (lh pkt)))) = pkt := by
  set L := lh pkt
  set v := fwdWord pkt L (0 ∷ 0) L
  have hv_cons : fstIdx v ∷ sndIdx v = v := by
    rcases zero_or_succ L with h0 | ⟨L', hL⟩
    · simp [v, h0]
    · simp [v, hL]
  have hscan : ∀ k, k ≤ L → queryScanIter v k = ⟪sliceWord pkt 0 k, fwdWord pkt L (0 ∷ 0) (L - k)⟫ := by
    pi1_intro k
    case zero => intro _; simp [queryScanIter, queryScanConstruction, v]
    case succ k ih =>
      intro hk
      have hlt : k < L := lt_s hk
      have hstep : queryScanIter v (k + 1) = queryScanStep (queryScanIter v k) :=
        queryScanConstruction.result_succ ![v] k
      have hsub : L - (k + 1) + 1 = L - k := sub_s1 hlt
      have hidx : L - (L - (k + 1) + 1) = k := by
        rw [hsub]
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp (le_of_lt hlt)
        rw [hd, add_comm k d, add_sub_self, add_comm d k, add_sub_self]
      rw [hstep, ih (le_of_lt hlt), ← hsub, fwdWord_succ, hidx]
      rcases znth_word_dichotomy hpkt k with h0 | h1
      · simp [queryScanStep, h0, sliceWord_succ]
      · simp [queryScanStep, h1, one_add_one_eq_two,
          show (2 : V) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_self], sliceWord_succ]
  have hL : queryScanIter v L = ⟪pkt, 0 ∷ 0⟫ := by
    rw [hscan L (le_refl L), sliceWord_self hpkt.1, Arithmetic.sub_self, fwdWord_zero]
  have hL1 : queryScanIter v (L + 1) = ⟪pkt, 0⟫ := by
    have hstep : queryScanIter v (L + 1) = queryScanStep (queryScanIter v L) :=
      queryScanConstruction.result_succ ![v] L
    rw [hstep, hL]; simp [queryScanStep]
  have hfix : ∀ u, queryScanIter v (L + 1 + u) = ⟪pkt, 0⟫ := by
    intro u; sig1_ind u
    case zero => simpa using hL1
    case succ u ih =>
      rw [← add_assoc, show queryScanIter v (L + 1 + u + 1) = queryScanStep (queryScanIter v (L + 1 + u)) from
        queryScanConstruction.result_succ ![v] (L + 1 + u), ih]
      simp [queryScanStep]
  obtain ⟨u, hu⟩ := le_iff_exists_add.mp (show L + 1 ≤ v from fwdWord_ge_succ pkt L L)
  dsimp only [cfgQueryWord, queryWordHFS]
  rw [exponent_pack, coefficient_tCursor, exponent_tCursor, hv_cons]
  conv => lhs; arg 1; arg 2; rw [hu]
  rw [hfix u, pi₁_pair]

/-- Primitive-recursion blueprint iterating `stepOracleVal` for `t` steps from an arbitrary initial `(cfg, transcript)` pair `z0`. -/
def runOracleBlueprint (OValDef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 3 where
  zero := .mkSigma “u p param z0. u = z0”
  succ := .mkSigma “u z i p param z0. ∃ cfg tr m q b cfg' tr',
    !pi₁Def cfg z ∧ !pi₂Def tr z ∧ !oracleBranchModeDef m p cfg ∧ !cfgQueryWordDef q cfg ∧
    !OValDef b param q ∧ !stepCfgByAnswerDef cfg' p cfg b ∧ !seqConsDef tr' tr q ∧
    ((m = 2 ∧ !pairDef u cfg' tr') ∨ (m ≠ 2 ∧ !pairDef u cfg' tr))”

private theorem runOracle_succ_def (OVal : V → V → V) (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (v : Fin 6 → V) :
    (runOracleBlueprint OValDef).succ.val.Evalb v ↔ v 0 = stepOracleVal OVal (v 4) (v 3) (v 1) := by
  rw [runOracleBlueprint]; eval_sigma; unfold stepOracleVal; dsimp only
  exact ⟨by unfold_ex_bwd; exact ite_iff.mp (by assumption), by intro h; intro_ex_eqs; exact ite_iff.mpr h⟩
/-- Model-level `PR.Construction` realizing `runOracleBlueprint` in `V`. -/
noncomputable def runOracleConstruction (OVal : V → V → V) (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) : PR.Construction V (runOracleBlueprint OValDef) where
  zero := fun v => v 2
  succ := fun v _ z => stepOracleVal OVal (v 1) (v 0) z
  zero_defined := .mk fun _ => by simp [runOracleBlueprint]
  succ_defined := .mk (runOracle_succ_def OVal OValDef hO)

section WithOVal
variable (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3} (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef)
/-- Executes encoded oracle program `p` for `t` steps starting from an arbitrary state-and-transcript pair `z0` under `OVal param`. -/
noncomputable def runOracle (param p z0 t : V) : V :=
  (runOracleConstruction OVal OValDef hO).result ![p, param, z0] t

/-- `𝚺ᴬ₁` graph formula defining `runOracle` in argument order `(param, p, z0, t)`. -/
def runOracleDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 :=
  (runOracleBlueprint OValDef).resultDef.rew (Rew.subst ![#0, #4, #2, #1, #3])

instance runOracle_two_definable (param p : V) :
    𝚺ᴬ₁-Function₂[V] (runOracle OVal hO param p) :=
  ((runOracleConstruction OVal OValDef hO).result_defined.to_definable.retractiont
    ![#0, #2, &p, &param, #1]).of_iff fun v => by
    have hv : (fun i : Fin 3 => FirstOrder.Semiterm.val v id (![(&p : FirstOrder.Semiterm ℒₒᵣ V 3), &param, #1] i)) =
        ![p, param, v 1] := by
      ext ⟨i, hi⟩; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    simp [runOracle, hv]

instance runOracle_step_definable (param p z0 : V) :
    𝚺ᴬ₁-Function₁[V] (runOracle OVal hO param p z0) :=
  ((runOracleConstruction OVal OValDef hO).result_defined.to_definable.retractiont
    ![#0, #1, &p, &param, &z0]).of_iff fun _ => by simp [runOracle, Matrix.fun_eq_vec_three]

/-- Running zero steps returns the initial pair `z0`. -/
@[simp] theorem runOracle_zero (param p z0 : V) :
    runOracle OVal hO param p z0 0 = z0 :=
  (runOracleConstruction OVal OValDef hO).result_zero ![p, param, z0]

/-- Running `t + 1` steps applies one `stepOracleVal` transition after `t` steps. -/
@[simp] theorem runOracle_succ (param p z0 t : V) :
    runOracle OVal hO param p z0 (t + 1) = stepOracleVal OVal param p (runOracle OVal hO param p z0 t) :=
  (runOracleConstruction OVal OValDef hO).result_succ ![p, param, z0] t

/-- `execOracle OVal hO param p x t` equals `runOracle OVal hO param p ⟪initOracle x, 0⟫ t`. -/
theorem execOracle_eq_runOracle (param p x t : V) :
    execOracle OVal hO param p x t = runOracle OVal hO param p ⟪initOracle x, 0⟫ t := by
  sig1_ind t
  case zero => simp [execOracle, execOracleConstruction]
  case succ t ih =>
    rw [show execOracle OVal hO param p x (t + 1) = stepOracleVal OVal param p (execOracle OVal hO param p x t) from
      (execOracleConstruction OVal OValDef hO).result_succ ![p, x, param] t, runOracle_succ, ih]

/-- Step additivity of `runOracle`: running `u + v` steps splits into `u` steps followed by `v` steps. -/
theorem runOracle_add (param p z0 u v : V) :
    runOracle OVal hO param p z0 (u + v) = runOracle OVal hO param p (runOracle OVal hO param p z0 u) v := by
  sig1_ind v
  case zero => simp
  case succ v ih => rw [← add_assoc, runOracle_succ, runOracle_succ, ih]

/-- Front-peeling lemma: running `t + 1` steps takes one step from `z0` first and then runs `t` steps. -/
theorem runOracle_succ_front (param p z0 t : V) :
    runOracle OVal hO param p z0 (t + 1) = runOracle OVal hO param p (stepOracleVal OVal param p z0) t := by
  rw [add_comm t 1, runOracle_add, show (1 : V) = 0 + 1 by simp, runOracle_succ, runOracle_zero]

/-- Two-step unrolling of `runOracle`. -/
theorem runOracle_two (param p z0 : V) :
    runOracle OVal hO param p z0 2 =
      stepOracleVal OVal param p (stepOracleVal OVal param p z0) := by
  conv_lhs => arg 6; rw [show (2 : V) = (0 + 1) + 1 by norm_num]
  rw [runOracle_succ_front, runOracle_succ_front, runOracle_zero]

/-- Fixed-point absorption: once `stepOracleVal` fixes `z0` (e.g., at a halt state), running any `t` additional steps leaves `z0` unchanged. -/
theorem runOracle_fixed {param p z0 : V}
    (hs : stepOracleVal OVal param p z0 = z0) (t : V) :
    runOracle OVal hO param p z0 t = z0 := by
  sig1_ind t
  case zero => simp
  case succ t ih => rw [runOracle_succ, ih, hs]

private theorem stepOracleVal_ordinary (OVal : V → V → V) (param p q w qt tr q' op : V)
    {wH qH : V} (hl : lookupOracle p q wH qH = pack q' q' op + 1)
    (hq' : q' < len p) (hop : op ≠ 0 ∧ op ≠ 11)
    (hwH : coefficient w = wH) (hqH : coefficient qt = qH) :
    stepOracleVal OVal param p ⟪pack q w qt, tr⟫ = ⟪ordinaryOracle q' op (pack q w qt), tr⟫ := by
  subst hwH; subst hqH
  have hm : oracleBranchMode p (pack q w qt) = 1 := by
    simp [oracleBranchMode, hl, hq', hop.1, hop.2]
  have hm2 : oracleBranchMode p (pack q w qt) ≠ 2 := by rw [hm]; norm_num
  simp [stepOracleVal, stepCfgByAnswer, hl, hm, hm2]

section OrdOps
open PNP.ArithmeticExecution (action state leftTape head rightTape)
private theorem ordinary_op1 (q' q wl wh wr qt : V) : ordinaryOracle q' 1 (pack q (pack wl wh wr) qt) = pack q' (pack (sndIdx wl) (fstIdx wl) (wh ∷ wr)) qt := by simp [ordinaryOracle, action, state, leftTape, head, rightTape, coefficient, exponent, pack]
private theorem ordinary_op2 (q' q wl wh wr qt : V) : ordinaryOracle q' 2 (pack q (pack wl wh wr) qt) = pack q' (pack (wh ∷ wl) (fstIdx wr) (sndIdx wr)) qt := by have h : ¬((2 : V) = 1) := (by norm_num); simp [ordinaryOracle, action, state, leftTape, head, rightTape, coefficient, exponent, pack, h]
private theorem ordinary_op4 (q' q wl wh wr qt : V) : ordinaryOracle q' 4 (pack q (pack wl wh wr) qt) = pack q' (pack wl 1 wr) qt := by have h : ¬((4 : V) = 1) ∧ ¬((4 : V) = 2) ∧ ¬((4 : V) = 3) := (by norm_num); simp [ordinaryOracle, action, state, leftTape, head, rightTape, coefficient, exponent, pack, h.1, h.2.1, h.2.2]
private theorem ordinary_op5 (q' q wl wh wr qt : V) : ordinaryOracle q' 5 (pack q (pack wl wh wr) qt) = pack q' (pack wl 2 wr) qt := by have h : ¬((5 : V) = 1) ∧ ¬((5 : V) = 2) ∧ ¬((5 : V) = 3) ∧ ¬((5 : V) = 4) := (by norm_num); simp [ordinaryOracle, action, state, leftTape, head, rightTape, coefficient, exponent, pack, h.1, h.2.1, h.2.2.1, h.2.2.2]
private theorem ordinary_op6 (q' q w ql qh qr : V) : ordinaryOracle q' 6 (pack q w (pack ql qh qr)) = pack q' w (pack (sndIdx ql) (fstIdx ql) (qh ∷ qr)) := by
  have hw : ¬((6 : V) = 1 ∨ (6 : V) = 2 ∨ (6 : V) = 3 ∨ (6 : V) = 4 ∨ (6 : V) = 5) := (by norm_num); have hs : (6 : V) - 5 = 1 := by rw [show (6 : V) = 1 + 5 by norm_num, add_sub_self]
  simp [ordinaryOracle, hw, hs, action, state, leftTape, head, rightTape, coefficient, exponent, pack]
private theorem ordinary_op7 (q' q w ql qh qr : V) : ordinaryOracle q' 7 (pack q w (pack ql qh qr)) = pack q' w (pack (qh ∷ ql) (fstIdx qr) (sndIdx qr)) := by
  have hw : ¬((7 : V) = 1 ∨ (7 : V) = 2 ∨ (7 : V) = 3 ∨ (7 : V) = 4 ∨ (7 : V) = 5) := (by norm_num); have hs : (7 : V) - 5 = 2 := by rw [show (7 : V) = 2 + 5 by norm_num, add_sub_self]
  have h2 : ¬((2 : V) = 1) := (by norm_num); simp [ordinaryOracle, hw, hs, action, state, leftTape, head, rightTape, coefficient, exponent, pack, h2]
private theorem ordinary_op9 (q' q w ql qh qr : V) : ordinaryOracle q' 9 (pack q w (pack ql qh qr)) = pack q' w (pack ql 1 qr) := by
  have hw : ¬((9 : V) = 1 ∨ (9 : V) = 2 ∨ (9 : V) = 3 ∨ (9 : V) = 4 ∨ (9 : V) = 5) := (by norm_num); have hs : (9 : V) - 5 = 4 := by rw [show (9 : V) = 4 + 5 by norm_num, add_sub_self]
  have h4 : ¬((4 : V) = 1) ∧ ¬((4 : V) = 2) ∧ ¬((4 : V) = 3) := (by norm_num); simp [ordinaryOracle, hw, hs, action, state, leftTape, head, rightTape, coefficient, exponent, pack, h4.1, h4.2.1, h4.2.2]
private theorem ordinary_op10 (q' q w ql qh qr : V) : ordinaryOracle q' 10 (pack q w (pack ql qh qr)) = pack q' w (pack ql 2 qr) := by
  have hw : ¬((10 : V) = 1 ∨ (10 : V) = 2 ∨ (10 : V) = 3 ∨ (10 : V) = 4 ∨ (10 : V) = 5) := (by norm_num); have hs : (10 : V) - 5 = 5 := by rw [show (10 : V) = 5 + 5 by norm_num, add_sub_self]
  have h5 : ¬((5 : V) = 1) ∧ ¬((5 : V) = 2) ∧ ¬((5 : V) = 3) ∧ ¬((5 : V) = 4) := (by norm_num); simp [ordinaryOracle, hw, hs, action, state, leftTape, head, rightTape, coefficient, exponent, pack, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2]
end OrdOps

private theorem lookup_jumpRow {p q tgt op wH qH : V} (hq : q < len p)
    (hrow : p.[q] = jumpRow tgt op) (hw : wH < 3) (hqH : qH < 3) :
    lookupOracle p q wH qH = pack tgt tgt op + 1 := by
  obtain ⟨hcell, heq⟩ := repeat9_cell (pack tgt tgt op) wH qH hw hqH
  simp [lookupOracle, hq, hw, hqH, hrow, jumpRow, hcell, heq]

private theorem lookup_wRow {p q c0 c1 c2 wH qH : V} (hq : q < len p)
    (hrow : p.[q] = wRow c0 c1 c2) (hw : wH < 3) (hqH : qH < 3) :
    lookupOracle p q wH qH = (if wH = 0 then c0 else if wH = 1 then c1 else c2) + 1 := by
  obtain ⟨hcell, heq⟩ := wRow_cell c0 c1 c2 wH qH hw hqH
  simp [lookupOracle, hq, hw, hqH, hrow, hcell, heq]

private theorem lookup_qRow {p q c0 c1 c2 wH qH : V} (hq : q < len p)
    (hrow : p.[q] = qRow c0 c1 c2) (hw : wH < 3) (hqH : qH < 3) :
    lookupOracle p q wH qH = (if qH = 0 then c0 else if qH = 1 then c1 else c2) + 1 := by
  obtain ⟨hcell, heq⟩ := qRow_cell c0 c1 c2 wH qH hw hqH
  simp [lookupOracle, hq, hw, hqH, hrow, hcell, heq]

private theorem emitBit_twoSteps (param p q0 q1 q2 w ql tr b : V)
    (hw : coefficient w < 3) (hb : b = 0 ∨ b = 1)
    (hq0 : q0 < len p) (hq1 : q1 < len p) (hq2 : q2 < len p)
    (hr0 : p.[q0] = jumpRow q1 (if b = 1 then 10 else 9)) (hr1 : p.[q1] = jumpRow q2 7) :
    runOracle OVal hO param p ⟪pack q0 w (pack ql 0 0), tr⟫ 2 =
      ⟪pack q2 w (pack ((b + 1) ∷ ql) 0 0), tr⟫ := by
  rw [show (2 : V) = (0 + 1) + 1 by norm_num, runOracle_succ_front, runOracle_succ_front, runOracle_zero]
  rcases hb with rfl | rfl
  · have hl0 := lookup_jumpRow hq0 hr0 hw (by simp : coefficient (pack ql (0 : V) 0) < 3)
    simp only [zero_ne_one, ↓reduceIte] at hl0
    have hs0 := stepOracleVal_ordinary OVal param p q0 w (pack ql 0 0) tr q1 9 hl0 hq1 (by norm_num) rfl rfl
    rw [ordinary_op9] at hs0; rw [hs0]
    have hl1 := lookup_jumpRow hq1 hr1 hw (by norm_num : coefficient (pack ql (1 : V) 0) < 3)
    have hs1 := stepOracleVal_ordinary OVal param p q1 w (pack ql 1 0) tr q2 7 hl1 hq2 (by norm_num) rfl rfl
    rw [ordinary_op7] at hs1; simpa [fstIdx, sndIdx, pi₁_zero, pi₂_zero] using hs1
  · have hl0 := lookup_jumpRow hq0 hr0 hw (by simp : coefficient (pack ql (0 : V) 0) < 3)
    simp only [↓reduceIte] at hl0
    have hs0 := stepOracleVal_ordinary OVal param p q0 w (pack ql 0 0) tr q1 10 hl0 hq1 (by norm_num) rfl rfl
    rw [ordinary_op10] at hs0; rw [hs0]
    have hl1 := lookup_jumpRow hq1 hr1 hw (by norm_num : coefficient (pack ql (2 : V) 0) < 3)
    have hs1 := stepOracleVal_ordinary OVal param p q1 w (pack ql 2 0) tr q2 7 hl1 hq2 (by norm_num) rfl rfl
    rw [ordinary_op7] at hs1; simpa [fstIdx, sndIdx, pi₁_zero, pi₂_zero, one_add_one_eq_two] using hs1

private theorem emitOnes_loop (param p e pkt w tr : V)
    (hw : coefficient w < 3) (hbits : ∀ j < e, znth pkt (1 + j) = 1)
    (hlen : ∀ j < e, 2 * j + 2 < len p ∧ 2 * j + 3 < len p ∧ 2 * j + 4 < len p)
    (hrows : ∀ j < e, p.[2 * j + 2] = jumpRow (2 * j + 3) 10 ∧ p.[2 * j + 3] = jumpRow (2 * j + 4) 7) :
    ∀ m, m ≤ e →
      runOracle OVal hO param p ⟪pack (2 * (e - m) + 2) w (pack (revWord pkt 0 (1 + (e - m))) 0 0), tr⟫ (2 * m) =
        ⟪pack (2 * e + 2) w (pack (revWord pkt 0 (1 + e)) 0 0), tr⟫ := by
  pi1_intro m
  case zero => intro _; simp
  case succ m ih =>
    intro hm
    have hm_lt : m < e := lt_s hm
    have hsub : e - (m + 1) + 1 = e - m := sub_s1 hm_lt
    have hj : e - (m + 1) < e :=
      lt_of_lt_of_le (lt_add_one _) (hsub ▸ Arithmetic.sub_le_self e m)
    set j := e - (m + 1)
    obtain ⟨hl0, hl1, hl2⟩ := hlen j hj
    obtain ⟨hr0, hr1⟩ := hrows j hj
    have hb1 : znth pkt (1 + j) = 1 := hbits j hj
    have hstep := emitBit_twoSteps OVal hO param p (2 * j + 2) (2 * j + 3) (2 * j + 4) w
      (revWord pkt 0 (1 + j)) tr (znth pkt (1 + j)) hw (Or.inr hb1) hl0 hl1 hl2
      (by simp [hb1, hr0]) hr1
    have hq_next : 2 * j + 4 = 2 * (e - m) + 2 := by rw [← hsub]; oring
    have hidx_next : (znth pkt (1 + j) + 1) ∷ revWord pkt 0 (1 + j) = revWord pkt 0 (1 + (e - m)) := by
      rw [← revWord_succ, show 1 + j + 1 = 1 + (j + 1) by oring, hsub]
    rw [show 2 * (m + 1) = 2 + 2 * m by oring, runOracle_add, hstep, hq_next, hidx_next]
    exact ih (le_of_lt hm_lt)

private theorem count_loop (param p qc qqr qwr y n wl0 rend pkt qbase tr : V)
    (hy : Word y) (hbits : ∀ k < n, znth pkt (qbase + k) = 1)
    (hqc : qc < len p) (hqqr : qqr < len p) (hqwr : qwr < len p)
    (hrc : p.[qc] = wRow (pack (qc + 3) (qc + 3) 9) (pack qqr qqr 10) (pack qqr qqr 10))
    (hrqr : p.[qqr] = jumpRow qwr 7) (hrwr : p.[qwr] = jumpRow qc 2) :
    ∀ m, m ≤ n →
      runOracle OVal hO param p
        ⟪pack qc (tCursor (revWord y wl0 (n - m)) (fwdWord y n rend m))
                 (pack (revWord pkt 0 (qbase + (n - m))) 0 0), tr⟫ (3 * m) =
        ⟪pack qc (tCursor (revWord y wl0 n) rend) (pack (revWord pkt 0 (qbase + n)) 0 0), tr⟫ := by
  pi1_intro m
  case zero => intro _; simp
  case succ m ih =>
    intro hm
    have hm_lt : m < n := lt_s hm
    have hsub : n - (m + 1) + 1 = n - m := sub_s1 hm_lt
    set k := n - (m + 1)
    have hk_lt : k < n := lt_of_lt_of_le (lt_add_one k) (hsub ▸ Arithmetic.sub_le_self n m)
    set wh := znth y k + 1
    have hwh : wh = 1 ∨ wh = 2 := by
      rcases znth_word_dichotomy hy k with h0 | h1
      · exact Or.inl (by simp [wh, h0])
      · exact Or.inr (by simp [wh, h1, one_add_one_eq_two])
    have hwh3 : wh < 3 := by rcases hwh with h | h <;> rw [h] <;> norm_num
    have hwh_ne0 : wh ≠ 0 ∧ (if wh = 1 then pack qqr qqr 10 else pack qqr qqr 10) = pack qqr qqr 10 := by
      rcases hwh with h | h <;> simp [h]
    rw [show 3 * (m + 1) = (((0 + 1) + 1) + 1) + 3 * m by oring, runOracle_add,
      runOracle_succ_front, runOracle_succ_front, runOracle_succ_front, runOracle_zero,
      fwdWord_succ, tCursor_adjoin]
    have hl0 := lookup_wRow hqc hrc (by simpa using hwh3) (by simp : coefficient (pack (revWord pkt 0 (qbase + k)) (0 : V) 0) < 3)
    simp only [coefficient_pack, hwh_ne0.1, ↓reduceIte, hwh_ne0.2] at hl0
    have hs0 := stepOracleVal_ordinary OVal param p qc (pack (revWord y wl0 k) wh (fwdWord y n rend m))
      (pack (revWord pkt 0 (qbase + k)) 0 0) tr qqr 10 hl0 hqqr (by norm_num) cpk cpk
    rw [ordinary_op10] at hs0; rw [hs0]
    have hl1 := lookup_jumpRow hqqr hrqr (by simpa using hwh3) (by norm_num : coefficient (pack (revWord pkt 0 (qbase + k)) (2 : V) 0) < 3)
    have hs1 := stepOracleVal_ordinary OVal param p qqr (pack (revWord y wl0 k) wh (fwdWord y n rend m))
      (pack (revWord pkt 0 (qbase + k)) 2 0) tr qwr 7 hl1 hqwr (by norm_num) cpk rfl
    rw [ordinary_op7] at hs1; simp only [fstIdx_zero_val, sndIdx_zero_val] at hs1; rw [hs1]
    have hl2 := lookup_jumpRow hqwr hrwr (by simpa using hwh3) (by simp : coefficient (pack (2 ∷ revWord pkt 0 (qbase + k)) (0 : V) 0) < 3)
    have hs2 := stepOracleVal_ordinary OVal param p qwr (pack (revWord y wl0 k) wh (fwdWord y n rend m))
      (pack (2 ∷ revWord pkt 0 (qbase + k)) 0 0) tr qc 2 hl2 hqc (by norm_num) cpk rfl
    rw [ordinary_op2] at hs2
    have hq_push : (2 : V) ∷ revWord pkt 0 (qbase + k) = revWord pkt 0 (qbase + (n - m)) := by
      have hp1 : znth pkt (qbase + k) + 1 = 2 := by rw [hbits k hk_lt, one_add_one_eq_two]
      rw [← hp1, ← revWord_succ, show qbase + k + 1 = qbase + (k + 1) by oring, hsub]
    have hw_push : wh ∷ revWord y wl0 k = revWord y wl0 (n - m) := by
      dsimp only [wh]; rw [← revWord_succ, hsub]
    rw [hs2, hw_push, hq_push, ← tCursor]
    exact ih (le_of_lt hm_lt)

private theorem copy_loop (param p qcp qqr qwr qrs y n wl0 rend pkt qbase tr : V)
    (hy : Word y) (hbits : ∀ k < n, znth pkt (qbase + k) = znth y k)
    (hqcp : qcp < len p) (hqqr : qqr < len p) (hqwr : qwr < len p)
    (hrcp : p.[qcp] = wRow (pack qrs qrs 1) (pack qqr qqr 9) (pack qqr qqr 10))
    (hrqr : p.[qqr] = jumpRow qwr 7) (hrwr : p.[qwr] = jumpRow qcp 2) :
    ∀ m, m ≤ n →
      runOracle OVal hO param p
        ⟪pack qcp (tCursor (revWord y wl0 (n - m)) (fwdWord y n rend m))
                  (pack (revWord pkt 0 (qbase + (n - m))) 0 0), tr⟫ (3 * m) =
        ⟪pack qcp (tCursor (revWord y wl0 n) rend) (pack (revWord pkt 0 (qbase + n)) 0 0), tr⟫ := by
  pi1_intro m
  case zero => intro _; simp
  case succ m ih =>
    intro hm
    have hm_lt : m < n := lt_s hm
    have hsub : n - (m + 1) + 1 = n - m := sub_s1 hm_lt
    set k := n - (m + 1)
    have hk_lt : k < n := lt_of_lt_of_le (lt_add_one k) (hsub ▸ Arithmetic.sub_le_self n m)
    rw [show 3 * (m + 1) = (((0 + 1) + 1) + 1) + 3 * m by oring, runOracle_add,
      runOracle_succ_front, runOracle_succ_front, runOracle_succ_front, runOracle_zero,
      fwdWord_succ, tCursor_adjoin]
    set b := znth y k + 1; set wl := revWord y wl0 k; set wr := fwdWord y n rend m; set ql := revWord pkt 0 (qbase + k)
    have hb : b = 1 ∨ b = 2 := (znth_word_dichotomy hy k).imp (fun h => by simp [b, h]) (fun h => by simp [b, h, one_add_one_eq_two])
    have hb3 : b < 3 := by rcases hb with h | h <;> rw [h] <;> norm_num
    have hs0 : stepOracleVal OVal param p ⟪pack qcp (pack wl b wr) (pack ql 0 0), tr⟫ = ⟪pack qqr (pack wl b wr) (pack ql b 0), tr⟫ := by
      have hl0 := lookup_wRow hqcp hrcp (by simpa using hb3 : coefficient (pack wl b wr) < 3) (by simp : coefficient (pack ql (0 : V) 0) < 3)
      rcases hb with h1 | h2
      · simp only [cp, h1, Arithmetic.one_ne_zero, ↓reduceIte] at hl0; rw [h1]
        simpa only [ordinary_op9] using stepOracleVal_ordinary OVal param p qcp _ _ tr qqr 9 hl0 hqqr (by norm_num) cpk cpk
      · simp only [cp, h2, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num, ↓reduceIte] at hl0; rw [h2]
        simpa only [ordinary_op10] using stepOracleVal_ordinary OVal param p qcp _ _ tr qqr 10 hl0 hqqr (by norm_num) cpk cpk
    rw [hs0]
    have hl1 := lookup_jumpRow (wH := b) (qH := b) hqqr hrqr hb3 hb3
    have hs1 := stepOracleVal_ordinary OVal param p qqr (pack wl b wr) (pack ql b 0) tr qwr 7 hl1 hqwr (by norm_num) cpk cpk
    rw [ordinary_op7] at hs1; simp only [fstIdx_zero_val, sndIdx_zero_val] at hs1; rw [hs1]
    have hl2 := lookup_jumpRow (wH := b) (qH := 0) hqwr hrwr hb3 (by norm_num)
    have hs2 := stepOracleVal_ordinary OVal param p qwr (pack wl b wr) (pack (b ∷ ql) 0 0) tr qcp 2 hl2 hqcp (by norm_num) cpk cpk
    rw [ordinary_op2] at hs2
    have hq_push : b ∷ ql = revWord pkt 0 (qbase + (n - m)) := by
      rw [show b = znth pkt (qbase + k) + 1 by rw [hbits k hk_lt], ← revWord_succ, show qbase + k + 1 = qbase + (k + 1) by oring, hsub]
    have hw_push : b ∷ wl = revWord y wl0 (n - m) := by rw [← revWord_succ, hsub]
    rw [hs2, hw_push, hq_push, ← tCursor]; exact ih (le_of_lt hm_lt)

private theorem restoreWork_steps (param p qent qsc qout y n wl0 wr0 qt tr : V)
    (hy : Word y) (hwl0 : fstIdx wl0 = 0) (hqt : coefficient qt < 3)
    (hqsc : qsc < len p) (hqout : qout < len p)
    (hrent : lookupOracle p qent 0 (coefficient qt) = pack qsc qsc 1 + 1)
    (hrsc : p.[qsc] = wRow (pack qout qout 2) (pack qsc qsc 1) (pack qsc qsc 1)) :
    runOracle OVal hO param p ⟪pack qent (pack (revWord y wl0 n) 0 wr0) qt, tr⟫ (n + 2) =
      ⟪pack qout (tCursor (0 ∷ sndIdx wl0) (fwdWord y n (0 ∷ wr0) n)) qt, tr⟫ := by
  have hscan : ∀ k, k ≤ n →
      runOracle OVal hO param p
        ⟪pack qsc (lCursor (revWord y wl0 k) (fwdWord y n (0 ∷ wr0) (n - k))) qt, tr⟫ k =
        ⟪pack qsc (lCursor wl0 (fwdWord y n (0 ∷ wr0) n)) qt, tr⟫ := by
    pi1_intro k
    case zero => intro _; simp
    case succ k ih =>
      intro hk
      have hk_lt : k < n := lt_s hk
      have hsub : n - (k + 1) + 1 = n - k := sub_s1 hk_lt
      have hidx : n - (n - (k + 1) + 1) = k := by
        rw [hsub]
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp (le_of_lt hk_lt)
        rw [hd, add_comm k d, add_sub_self, add_comm d k, add_sub_self]
      rw [runOracle_succ_front, revWord_succ, lCursor_adjoin]
      set wh := znth y k + 1
      have hwh : wh = 1 ∨ wh = 2 := by
        rcases znth_word_dichotomy hy k with h0 | h1
        · exact Or.inl (by simp [wh, h0])
        · exact Or.inr (by simp [wh, h1, one_add_one_eq_two])
      have hwh3 : wh < 3 := by rcases hwh with h | h <;> rw [h] <;> norm_num
      have hwh_ne : wh ≠ 0 ∧ (if wh = 1 then pack qsc qsc 1 else pack qsc qsc 1) = pack qsc qsc 1 := by
        rcases hwh with h | h <;> simp [h]
      have hl := lookup_wRow hqsc hrsc (by simpa using hwh3) hqt
      simp only [coefficient_pack, hwh_ne.1, ↓reduceIte, hwh_ne.2] at hl
      have hs := stepOracleVal_ordinary OVal param p qsc (pack (revWord y wl0 k) wh (fwdWord y n (0 ∷ wr0) (n - (k + 1))))
        qt tr qsc 1 hl hqsc (by norm_num) cpk rfl
      rw [ordinary_op1] at hs
      have hfwd_next : wh ∷ fwdWord y n (0 ∷ wr0) (n - (k + 1)) = fwdWord y n (0 ∷ wr0) (n - k) := by
        rw [← hsub, fwdWord_succ, hidx]
      rw [hs, hfwd_next, ← lCursor]
      exact ih (le_of_lt hk_lt)
  rw [show n + 2 = (0 + 1) + (n + (0 + 1)) by oring, runOracle_add, runOracle_succ_front, runOracle_zero]
  have hs0 := stepOracleVal_ordinary OVal param p qent (pack (revWord y wl0 n) 0 wr0) qt tr qsc 1
    hrent hqsc (by norm_num) cpk rfl
  rw [ordinary_op1] at hs0
  rw [hs0, show (0 : V) ∷ wr0 = fwdWord y n (0 ∷ wr0) (n - n) by simp, ← lCursor,
    runOracle_add, hscan n (le_refl n), runOracle_succ_front, runOracle_zero]
  have hl_end := lookup_wRow hqsc hrsc (by simp [lCursor, hwl0] : coefficient (lCursor wl0 (fwdWord y n (0 ∷ wr0) n)) < 3) hqt
  simp only [coefficient_lCursor, hwl0, ↓reduceIte] at hl_end
  have hs_end := stepOracleVal_ordinary OVal param p qsc (lCursor wl0 (fwdWord y n (0 ∷ wr0) n)) qt tr qout 2
    hl_end hqout (by norm_num) (by simp [hwl0]) rfl
  rw [lCursor, hwl0, ordinary_op2] at hs_end
  simpa [tCursor, lCursor, hwl0] using hs_end

private theorem exp_loop (param p qex qend y n wl0 rend qt tr : V)
    (hy : Word y) (hqt : coefficient qt < 3) (hqex : qex < len p)
    (hrex : p.[qex] = wRow (pack qend qend 9) (pack qex qex 2) (pack qex qex 2)) :
    ∀ m, m ≤ n →
      runOracle OVal hO param p
        ⟪pack qex (tCursor (revWord y wl0 (n - m)) (fwdWord y n rend m)) qt, tr⟫ m =
        ⟪pack qex (tCursor (revWord y wl0 n) rend) qt, tr⟫ := by
  pi1_intro m
  case zero => intro _; simp
  case succ m ih =>
    intro hm
    have hm_lt : m < n := lt_s hm
    have hsub : n - (m + 1) + 1 = n - m := sub_s1 hm_lt
    set k := n - (m + 1)
    rw [runOracle_succ_front, fwdWord_succ, tCursor_adjoin]
    set wh := znth y k + 1
    have hwh : wh = 1 ∨ wh = 2 := by
      rcases znth_word_dichotomy hy k with h0 | h1
      · exact Or.inl (by simp [wh, h0])
      · exact Or.inr (by simp [wh, h1, one_add_one_eq_two])
    have hwh3 : wh < 3 := by rcases hwh with h | h <;> rw [h] <;> norm_num
    have hwh_ne : wh ≠ 0 ∧ (if wh = 1 then pack qex qex 2 else pack qex qex 2) = pack qex qex 2 := by
      rcases hwh with h | h <;> simp [h]
    have hl := lookup_wRow hqex hrex (by simpa using hwh3) hqt
    simp only [coefficient_pack, hwh_ne.1, ↓reduceIte, hwh_ne.2] at hl
    have hs := stepOracleVal_ordinary OVal param p qex (pack (revWord y wl0 k) wh (fwdWord y n rend m))
      qt tr qex 2 hl hqex (by norm_num) cpk rfl
    rw [ordinary_op2] at hs
    have hw_push : wh ∷ revWord y wl0 k = revWord y wl0 (n - m) := by dsimp only [wh]; rw [← revWord_succ, hsub]
    rw [hs, hw_push, ← tCursor]
    exact ih (le_of_lt hm_lt)

private theorem restoreQuery_steps (param p qent qsc qout w pkt L tr : V)
    (hpkt : Word pkt) (hw : coefficient w < 3)
    (hqent : qent < len p) (hqsc : qsc < len p) (hqout : qout < len p)
    (hrent : p.[qent] = jumpRow qsc 6)
    (hrsc : p.[qsc] = qRow (pack qout qout 7) (pack qsc qsc 6) (pack qsc qsc 6)) :
    runOracle OVal hO param p ⟪pack qent w (pack (revWord pkt 0 L) 0 0), tr⟫ (L + 2) =
      ⟪pack qout w (tCursor (0 ∷ 0) (fwdWord pkt L (0 ∷ 0) L)), tr⟫ := by
  have hscan : ∀ k, k ≤ L →
      runOracle OVal hO param p
        ⟪pack qsc w (lCursor (revWord pkt 0 k) (fwdWord pkt L (0 ∷ 0) (L - k))), tr⟫ k =
        ⟪pack qsc w (lCursor 0 (fwdWord pkt L (0 ∷ 0) L)), tr⟫ := by
    pi1_intro k
    case zero => intro _; simp
    case succ k ih =>
      intro hk
      have hk_lt : k < L := lt_s hk
      have hsub : L - (k + 1) + 1 = L - k := sub_s1 hk_lt
      have hidx : L - (L - (k + 1) + 1) = k := by
        rw [hsub]
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp (le_of_lt hk_lt)
        rw [hd, add_comm k d, add_sub_self, add_comm d k, add_sub_self]
      rw [runOracle_succ_front, revWord_succ, lCursor_adjoin]
      set qh := znth pkt k + 1
      have hqh : qh = 1 ∨ qh = 2 := by
        rcases znth_word_dichotomy hpkt k with h0 | h1
        · exact Or.inl (by simp [qh, h0])
        · exact Or.inr (by simp [qh, h1, one_add_one_eq_two])
      have hqh3 : qh < 3 := by rcases hqh with h | h <;> rw [h] <;> norm_num
      have hqh_ne : qh ≠ 0 ∧ (if qh = 1 then pack qsc qsc 6 else pack qsc qsc 6) = pack qsc qsc 6 := by
        rcases hqh with h | h <;> simp [h]
      have hl := lookup_qRow hqsc hrsc hw (by simpa using hqh3)
      simp only [coefficient_pack, hqh_ne.1, ↓reduceIte, hqh_ne.2] at hl
      have hs := stepOracleVal_ordinary OVal param p qsc w
        (pack (revWord pkt 0 k) qh (fwdWord pkt L (0 ∷ 0) (L - (k + 1)))) tr qsc 6 hl hqsc (by norm_num) rfl cpk
      rw [ordinary_op6] at hs
      have hfwd_next : qh ∷ fwdWord pkt L (0 ∷ 0) (L - (k + 1)) = fwdWord pkt L (0 ∷ 0) (L - k) := by
        rw [← hsub, fwdWord_succ, hidx]
      rw [hs, hfwd_next, ← lCursor]
      exact ih (le_of_lt hk_lt)
  rw [show L + 2 = (0 + 1) + (L + (0 + 1)) by oring, runOracle_add, runOracle_succ_front, runOracle_zero]
  have hl0 := lookup_jumpRow (qH := 0) hqent hrent hw (by norm_num)
  have hs0 := stepOracleVal_ordinary OVal param p qent w (pack (revWord pkt 0 L) 0 0) tr qsc 6 hl0 hqsc (by norm_num) rfl cpk
  rw [ordinary_op6] at hs0
  rw [hs0, show (0 : V) ∷ 0 = fwdWord pkt L (0 ∷ 0) (L - L) by simp, ← lCursor,
    runOracle_add, hscan L (le_refl L), runOracle_succ_front, runOracle_zero]
  have hl_end := lookup_qRow (qH := 0) hqsc hrsc hw (by norm_num)
  simp only [↓reduceIte] at hl_end
  have hs_end := stepOracleVal_ordinary OVal param p qsc w (pack 0 0 (fwdWord pkt L (0 ∷ 0) L)) tr qout 7
    hl_end hqout (by norm_num) rfl cpk
  rw [ordinary_op7] at hs_end
  simpa [tCursor] using hs_end

open scoped Classical in
/-- Uniform `𝗜𝚺₁` symbolic execution of `compileOneQuery e` on any input `x`: for every clock `t ≥ 3 * e + 11 * wlen x + 20`, the machine halts with output `2` (accept) iff `OVal param (encodePacketHFS e x 0) = 1` (else `1`), and records the singleton query transcript `[encodePacketHFS e x 0]`. -/
theorem execOracle_compileOneQuery_spec (param e x t : V)
    (ht : 3 * e + 11 * wlen x + 20 ≤ t) :
    evalOracle OVal hO param (compileOneQuery e) x t =
      (if OVal param (encodePacketHFS e x 0) = 1 then 2 else 1) ∧
    transcriptOracle OVal hO param (compileOneQuery e) x t =
      (0 : V) ⁀' encodePacketHFS e x 0 := by
  classical
  set p := compileOneQuery e
  set y := norm x
  set n := wlen x
  set pkt := encodePacketHFS e x 0
  set B := 2 * e + 4
  have hy : Word y := word_norm x
  have hpkt : Word pkt := encodePacketHFS_word e x 0
  have hl_pkt : lh pkt = e + 2 * n + 4 := by simpa [pkt, n] using encodePacketHFS_lh e x 0
  have hp_len : len p = B + 18 := by rw [compileOneQuery_len]; dsimp only [B]; oring
  have hB_lt : ∀ d, d < 18 → B + d < len p := fun d hd => by rw [hp_len]; exact add_lt_add_right hd B
  have ht_row : ∀ d, p.[B + d] = (tailProg B).[d] := fun d => compileOneQuery_nth_tail e d
  obtain ⟨tr0, tr1, tr2, tr3, tr4, tr5, tr6, tr7, tr8, tr9, tr10, tr11, tr12, tr13, tr14, tr15, tr16, tr17⟩ :=
    tailProg_rows B
  have hw_init : coefficient (tCursor 0 (input x)) < 3 := by
    rw [← fwdWord_input x, coefficient_tCursor]
    exact fwdWord_head_lt_three hy (by simp [fstIdx, pi₁_zero]) n
  -- Stage 1: prefix bit 0 (2 steps)
  have hs1 : runOracle OVal hO param p ⟪initOracle x, 0⟫ 2 =
      ⟪pack 2 (tCursor 0 (input x)) (pack (revWord pkt 0 1) 0 0), 0⟫ := by
    rw [initOracle_eq_tCursor]
    have h := emitBit_twoSteps OVal hO param p 0 1 2 (tCursor 0 (input x)) 0 0 0 hw_init (Or.inl rfl)
      (by rw [hp_len]; exact lt_of_lt_of_le (by norm_num : (0 : V) < 18) le_add_self)
      (by rw [hp_len]; exact lt_of_lt_of_le (by norm_num : (1 : V) < 18) le_add_self)
      (by rw [hp_len]; exact lt_of_lt_of_le (by norm_num : (2 : V) < 18) le_add_self)
      (by simpa using compileOneQuery_nth_zero e) (compileOneQuery_nth_one e)
    have hrev1 : revWord pkt 0 1 = 1 ∷ 0 := by
      rw [show (1 : V) = 0 + 1 by norm_num, revWord_succ, revWord_zero, encodePacketHFS_znth_zero, zero_add]
    simpa [hrev1] using h
  -- Stage 2: prefix e ones (2 * e steps)
  have hs2 : runOracle OVal hO param p ⟪pack 2 (tCursor 0 (input x)) (pack (revWord pkt 0 1) 0 0), 0⟫ (2 * e) =
      ⟪pack (2 * e + 2) (tCursor 0 (input x)) (pack (revWord pkt 0 (1 + e)) 0 0), 0⟫ := by
    have h := emitOnes_loop OVal hO param p e pkt (tCursor 0 (input x)) 0 hw_init
      (fun j hj => encodePacketHFS_znth_e_ones e x hj)
      (fun j hj => by
        rw [hp_len]; dsimp only [B]
        have h2j : 2 * j + 4 ≤ 2 * e + 4 := by
          obtain ⟨d, rfl⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hj)
          rw [show 2 * (j + 1 + d) + 4 = (2 * j + 4) + (2 * d + 2) by oring]; exact le_self_add
        refine ⟨lt_of_lt_of_le ?_ (le_trans h2j le_self_add),
          lt_of_lt_of_le ?_ (le_trans h2j le_self_add),
          lt_of_le_of_lt h2j (lt_add_of_pos_right _ (by norm_num))⟩
        · rw [show 2 * j + 4 = (2 * j + 2) + 2 by oring]; exact lt_add_of_pos_right _ t2
        · rw [show 2 * j + 4 = (2 * j + 3) + 1 by oring]; exact lt_add_one _)
      (fun j hj => compileOneQuery_nth_ones e hj) e (le_refl e)
    simpa [Arithmetic.sub_self] using h
  -- Stage 3: prefix trailing 0 (2 steps)
  have hs3 : runOracle OVal hO param p
      ⟪pack (2 * e + 2) (tCursor 0 (input x)) (pack (revWord pkt 0 (1 + e)) 0 0), 0⟫ 2 =
      ⟪pack B (tCursor 0 (input x)) (pack (revWord pkt 0 (e + 2)) 0 0), 0⟫ := by
    have h := emitBit_twoSteps OVal hO param p (2 * e + 2) (2 * e + 3) B (tCursor 0 (input x))
      (revWord pkt 0 (1 + e)) 0 0 hw_init (Or.inl rfl)
      (by rw [hp_len]; dsimp only [B]; rw [show 2 * e + 4 + 18 = (2 * e + 2) + 20 by oring]; exact lt_add_of_pos_right _ (by norm_num))
      (by rw [hp_len]; dsimp only [B]; rw [show 2 * e + 4 + 18 = (2 * e + 3) + 19 by oring]; exact lt_add_of_pos_right _ (by norm_num))
      (by simpa using hB_lt 0 (by norm_num))
      (by simpa using compileOneQuery_nth_end0 e) (compileOneQuery_nth_end1 e)
    have hrev : (1 : V) ∷ revWord pkt 0 (1 + e) = revWord pkt 0 (e + 2) := by
      rw [show e + 2 = (1 + e) + 1 by oring, revWord_succ, add_comm 1 e, encodePacketHFS_znth_e_end, zero_add, add_comm e 1]
    simpa [hrev] using h
  -- Stage 4: count loop (3 * n steps)
  have hs4 : runOracle OVal hO param p
      ⟪pack B (tCursor 0 (input x)) (pack (revWord pkt 0 (e + 2)) 0 0), 0⟫ (3 * n) =
      ⟪pack B (pack (revWord y 0 n) 0 0) (pack (revWord pkt 0 (e + 2 + n)) 0 0), 0⟫ := by
    have h := count_loop OVal hO param p (B + 0) (B + 1) (B + 2) y n 0 0 pkt (e + 2) 0 hy
      (fun k hk => encodePacketHFS_znth_n_ones e x hk)
      (hB_lt 0 (by norm_num)) (hB_lt 1 (by norm_num)) (hB_lt 2 (by norm_num))
      (by simpa [add_zero] using (ht_row 0).trans tr0) ((ht_row 1).trans tr1)
      (by simpa [add_zero] using (ht_row 2).trans tr2) n (le_refl n)
    simpa [Arithmetic.sub_self, y, n, fwdWord_input x] using h
  have h_end2 : ∀ {q0 q1 q2 wl ql c1 c2 : V}, q0 < len p → q1 < len p → q2 < len p →
      p.[q0] = wRow (pack q1 q1 9) c1 c2 → p.[q1] = jumpRow q2 7 →
      runOracle OVal hO param p ⟪pack q0 (pack wl 0 0) (pack ql 0 0), 0⟫ 2 =
        ⟪pack q2 (pack wl 0 0) (pack (1 ∷ ql) 0 0), 0⟫ := by
    intro q0 q1 q2 wl ql c1 c2 hq0 hq1 hq2 hr0 hr1; rw [runOracle_two]
    have hl0 := lookup_wRow (wH := coefficient (pack wl 0 0)) (qH := coefficient (pack ql 0 0)) hq0 hr0 (by simp) (by simp)
    simp only [cp, ↓reduceIte] at hl0
    have h0 := stepOracleVal_ordinary OVal param p q0 (pack wl 0 0) (pack ql 0 0) 0 q1 9 hl0 hq1 (by norm_num) cpk cpk
    rw [ordinary_op9] at h0; rw [h0]
    have hl1 := lookup_jumpRow (wH := coefficient (pack wl 0 0)) (qH := coefficient (pack ql 1 0)) hq1 hr1 (by simp) (by simp)
    have h1 := stepOracleVal_ordinary OVal param p q1 (pack wl 0 0) (pack ql 1 0) 0 q2 7 hl1 hq2 (by norm_num) rfl rfl
    rw [ordinary_op7] at h1; simpa only [fstIdx_zero_val, sndIdx_zero_val] using h1
  -- Stage 5: count_end (2 steps)
  set qEn := pack (revWord pkt 0 (e + n + 3)) 0 0
  set qE2 := pack (revWord pkt 0 (e + 2 * n + 3)) 0 0
  set wC := tCursor (0 ∷ 0) (fwdWord y n (0 ∷ 0) n)
  have hs5 : runOracle OVal hO param p
      ⟪pack B (pack (revWord y 0 n) 0 0) (pack (revWord pkt 0 (e + 2 + n)) 0 0), 0⟫ 2 =
      ⟪pack (B + 4) (pack (revWord y 0 n) 0 0) qEn, 0⟫ := by
    have hrev : (1 : V) ∷ revWord pkt 0 (e + 2 + n) = revWord pkt 0 (e + n + 3) := by
      have hz0 : znth pkt (e + 2 + n) + 1 = 1 := by rw [show e + 2 + n = e + n + 2 by oring, encodePacketHFS_znth_n_end, zero_add]
      rw [← hz0, ← revWord_succ, show e + 2 + n + 1 = e + n + 3 by oring]
    dsimp only [qEn]; rw [← hrev]; exact h_end2 (by simpa using hB_lt 0 (by norm_num)) (hB_lt 3 (by norm_num)) (hB_lt 4 (by norm_num))
      (by simpa [add_zero] using (ht_row 0).trans tr0) ((ht_row 3).trans tr3)
  -- Stage 6: restore1 (n + 2 steps)
  have hs6 : runOracle OVal hO param p ⟪pack (B + 4) (pack (revWord y 0 n) 0 0) qEn, 0⟫ (n + 2) = ⟪pack (B + 6) wC qEn, 0⟫ := by
    have hl4 := lookup_jumpRow (wH := 0) (qH := coefficient qEn) (hB_lt 4 (by norm_num)) ((ht_row 4).trans tr4) (by norm_num) (by simp [qEn])
    have h := restoreWork_steps OVal hO param p (B + 4) (B + 5) (B + 6) y n 0 0 qEn 0 hy (by simp [fstIdx, pi₁_zero]) (by simp [qEn])
      (hB_lt 5 (by norm_num)) (hB_lt 6 (by norm_num)) hl4 ((ht_row 5).trans tr5)
    simpa [sndIdx, pi₂_zero, wC] using h
  -- Stage 7: copy loop (3 * n steps)
  have hs7 : runOracle OVal hO param p ⟪pack (B + 6) wC qEn, 0⟫ (3 * n) = ⟪pack (B + 6) (pack (revWord y (0 ∷ 0) n) 0 0) qE2, 0⟫ := by
    have h := copy_loop OVal hO param p (B + 6) (B + 7) (B + 8) (B + 9) y n (0 ∷ 0) (0 ∷ 0) pkt (e + n + 3) 0 hy
      (fun k hk => encodePacketHFS_znth_body e x hk) (hB_lt 6 (by norm_num)) (hB_lt 7 (by norm_num)) (hB_lt 8 (by norm_num))
      ((ht_row 6).trans tr6) ((ht_row 7).trans tr7) ((ht_row 8).trans tr8) n (le_refl n)
    simpa [Arithmetic.sub_self, show e + n + 3 + n = e + 2 * n + 3 by oring, wC, qEn, qE2] using h
  -- Stage 8: restore2 (n + 2 steps)
  have hs8 : runOracle OVal hO param p ⟪pack (B + 6) (pack (revWord y (0 ∷ 0) n) 0 0) qE2, 0⟫ (n + 2) = ⟪pack (B + 10) wC qE2, 0⟫ := by
    have hl6 := lookup_wRow (wH := 0) (qH := coefficient qE2) (hB_lt 6 (by norm_num)) ((ht_row 6).trans tr6) (by norm_num) (by simp [qE2])
    simp only [↓reduceIte] at hl6
    have h := restoreWork_steps OVal hO param p (B + 6) (B + 9) (B + 10) y n (0 ∷ 0) 0 qE2 0 hy (by simp) (by simp [qE2])
      (hB_lt 9 (by norm_num)) (hB_lt 10 (by norm_num)) hl6 ((ht_row 9).trans tr9)
    simpa [wC] using h
  -- Stage 9: exp loop (n steps)
  have hs9 : runOracle OVal hO param p ⟪pack (B + 10) wC qE2, 0⟫ n = ⟪pack (B + 10) (pack (revWord y (0 ∷ 0) n) 0 0) qE2, 0⟫ := by
    have h := exp_loop OVal hO param p (B + 10) (B + 11) y n (0 ∷ 0) (0 ∷ 0) qE2 0 hy (by simp [qE2]) (hB_lt 10 (by norm_num))
      ((ht_row 10).trans tr10) n (le_refl n)
    simpa [Arithmetic.sub_self, wC] using h
  -- Stage 10: exp_end (2 steps)
  have hs10 : runOracle OVal hO param p ⟪pack (B + 10) (pack (revWord y (0 ∷ 0) n) 0 0) qE2, 0⟫ 2 =
      ⟪pack (B + 12) (pack (revWord y (0 ∷ 0) n) 0 0) (pack (revWord pkt 0 (lh pkt)) 0 0), 0⟫ := by
    have hrev : (1 : V) ∷ revWord pkt 0 (e + 2 * n + 3) = revWord pkt 0 (lh pkt) := by
      have hz0 : znth pkt (e + 2 * n + 3) + 1 = 1 := by rw [encodePacketHFS_znth_last, zero_add]
      rw [← hz0, ← revWord_succ, hl_pkt, show e + 2 * n + 3 + 1 = e + 2 * n + 4 by oring]
    dsimp only [qE2]; rw [← hrev]; exact h_end2 (hB_lt 10 (by norm_num)) (hB_lt 11 (by norm_num)) (hB_lt 12 (by norm_num))
      ((ht_row 10).trans tr10) ((ht_row 11).trans tr11)
  -- Stage 11: queryBack (lh pkt + 2 steps)
  set wFin := pack (revWord y (0 ∷ 0) n) 0 0
  set qtFin := tCursor (0 ∷ 0) (fwdWord pkt (lh pkt) (0 ∷ 0) (lh pkt))
  have hs11 : runOracle OVal hO param p
      ⟪pack (B + 12) wFin (pack (revWord pkt 0 (lh pkt)) 0 0), 0⟫ (lh pkt + 2) =
      ⟪pack (B + 14) wFin qtFin, 0⟫ :=
    restoreQuery_steps OVal hO param p (B + 12) (B + 13) (B + 14) wFin pkt (lh pkt) 0 hpkt (by simp [wFin])
      (hB_lt 12 (by norm_num)) (hB_lt 13 (by norm_num)) (hB_lt 14 (by norm_num))
      ((ht_row 12).trans tr12) ((ht_row 13).trans tr13)
  -- Stage 12: ask + write answer (2 steps) and halt absorption
  have hqtFin : coefficient qtFin < 3 := by
    simp only [qtFin, coefficient_tCursor]
    exact fwdWord_head_lt_three hpkt (by simp) (lh pkt)
  have hqw : cfgQueryWord (pack (B + 14) wFin qtFin) = pkt := cfgQueryWord_fwdWord hpkt (B + 14) wFin (0 ∷ 0)
  set ansSym : V := if OVal param pkt = 1 then 2 else 1
  set cfgHalt := pack (B + 17) (pack (revWord y (0 ∷ 0) n) ansSym 0) qtFin
  have hs12 : runOracle OVal hO param p ⟪pack (B + 14) wFin qtFin, 0⟫ 2 =
      ⟪cfgHalt, (0 : V) ⁀' pkt⟫ := by
    rw [show (2 : V) = (0 + 1) + 1 by norm_num, runOracle_succ_front, runOracle_succ_front, runOracle_zero]
    obtain ⟨hcell14, heq14⟩ := repeat9_cell (pack (B + 15) (B + 16) 11) 0 (coefficient qtFin) (by norm_num) hqtFin
    simp only [mul_zero, zero_add] at hcell14 heq14
    have hl14 : lookupOracle p (B + 14) (coefficient wFin) (coefficient qtFin) = pack (B + 15) (B + 16) 11 + 1 := by
      simp [lookupOracle, wFin, hB_lt 14 (by norm_num), hqtFin, (ht_row 14).trans tr14, hcell14, heq14]
    have hm14 : oracleBranchMode p (pack (B + 14) wFin qtFin) = 2 := by
      simp [oracleBranchMode, hl14, hB_lt 15 (by norm_num), hB_lt 16 (by norm_num)]
    have hstep_ask : stepOracleVal OVal param p ⟪pack (B + 14) wFin qtFin, 0⟫ =
        ⟪pack (if OVal param pkt = 1 then B + 16 else B + 15) wFin qtFin, (0 : V) ⁀' pkt⟫ := by
      simp [stepOracleVal, stepCfgByAnswer, hl14, hm14, hqw]
    rw [hstep_ask]
    by_cases hans : OVal param pkt = 1
    · simp only [hans, ↓reduceIte]
      have hl16 := lookup_jumpRow (hB_lt 16 (by norm_num)) ((ht_row 16).trans tr16)
        (by simp [wFin] : coefficient wFin < 3) hqtFin
      have hs16 := stepOracleVal_ordinary OVal param p (B + 16) wFin qtFin ((0 : V) ⁀' pkt) (B + 17) 5
        hl16 (hB_lt 17 (by norm_num)) (by norm_num) rfl rfl
      dsimp only [wFin] at hs16; rw [ordinary_op5] at hs16
      simpa [cfgHalt, ansSym, hans] using hs16
    · simp only [hans, ↓reduceIte]
      have hl15 := lookup_jumpRow (hB_lt 15 (by norm_num)) ((ht_row 15).trans tr15)
        (by simp [wFin] : coefficient wFin < 3) hqtFin
      have hs15 := stepOracleVal_ordinary OVal param p (B + 15) wFin qtFin ((0 : V) ⁀' pkt) (B + 17) 4
        hl15 (hB_lt 17 (by norm_num)) (by norm_num) rfl rfl
      dsimp only [wFin] at hs15; rw [ordinary_op4] at hs15
      simpa [cfgHalt, ansSym, hans] using hs15
  have hans3 : ansSym < 3 ∧ (ansSym = 1 ∨ ansSym = 2) := by
    dsimp only [ansSym]; split_ifs <;> [exact ⟨by norm_num, Or.inr rfl⟩; exact ⟨by norm_num, Or.inl rfl⟩]
  have hl17 : lookupOracle p (B + 17) ansSym (coefficient qtFin) = pack (B + 17) (B + 17) 0 + 1 :=
    lookup_jumpRow (hB_lt 17 (by norm_num)) ((ht_row 17).trans tr17) hans3.1 hqtFin
  have hfix : stepOracleVal OVal param p ⟪cfgHalt, (0 : V) ⁀' pkt⟫ = ⟪cfgHalt, (0 : V) ⁀' pkt⟫ := by
    have hm0 : oracleBranchMode p cfgHalt = 0 := by simp [cfgHalt, oracleBranchMode, hl17]
    have hm1 : oracleBranchMode p cfgHalt ≠ 1 := by rw [hm0]; norm_num
    have hm2 : oracleBranchMode p cfgHalt ≠ 2 := by rw [hm0]; norm_num
    simp [stepOracleVal, stepCfgByAnswer, hm1, hm2]
  have hobs : observeOracle p cfgHalt = ansSym := by
    simp [cfgHalt, observeOracle, hl17, hans3.2]
  obtain ⟨u, rfl⟩ := le_iff_exists_add.mp ht
  have hcost : 3 * e + 11 * n + 20 + u =
      2 + (2 * e + (2 + (3 * n + (2 + ((n + 2) + (3 * n + ((n + 2) + (n + (2 + ((lh pkt + 2) + (2 + u))))))))))) := by
    rw [hl_pkt]; oring
  have hexec : execOracle OVal hO param p x (3 * e + 11 * n + 20 + u) = ⟪cfgHalt, (0 : V) ⁀' pkt⟫ := by
    rw [execOracle_eq_runOracle, hcost,
      runOracle_add, hs1, runOracle_add, hs2, runOracle_add, hs3, runOracle_add, hs4,
      runOracle_add, hs5, runOracle_add, hs6, runOracle_add, hs7, runOracle_add, hs8,
      runOracle_add, hs9, runOracle_add, hs10, runOracle_add, hs11, runOracle_add, hs12,
      runOracle_fixed OVal hO hfix u]
  exact ⟨by simp [evalOracle, hexec, hobs, ansSym], by simp [transcriptOracle, hexec]⟩

/-- Linear clock bound: `3 * e + 11 * wlen x + 20 ≤ (3 * e + 31) * (wlen x + 1)`. -/
theorem oneQuery_cost_le_clock (e x : V) :
    3 * e + 11 * wlen x + 20 ≤
      (3 * e + 31) * (wlen x + 1) := by
  set n := wlen x
  have h : (3 * e + 31) * (n + 1) = (3 * e + 11 * n + 20) + (3 * e * n + 20 * n + 11) := by oring
  rw [h]; exact le_self_add

open scoped Classical in
/-- Output specification of `compileOneQuery e` at linear clock `(3 * e + 31) * (wlen x + 1)` under any `𝚺ᴬ₁` oracle `OVal`. -/
theorem evalOracle_compileOneQuery (param e x : V) :
    evalOracle OVal hO param (compileOneQuery e) x ((3 * e + 31) * (wlen x + 1)) =
      if OVal param (encodePacketHFS e x 0) = 1 then 2 else 1 :=
  (execOracle_compileOneQuery_spec OVal hO param e x _ (oneQuery_cost_le_clock e x)).1

/-- Transcript specification of `compileOneQuery e` at linear clock `(3 * e + 31) * (wlen x + 1)`: queries exclusively `encodePacketHFS e x 0`. -/
theorem transcriptOracle_compileOneQuery (param e x : V) :
    transcriptOracle OVal hO param (compileOneQuery e) x ((3 * e + 31) * (wlen x + 1)) =
      (0 : V) ⁀' encodePacketHFS e x 0 :=
  (execOracle_compileOneQuery_spec OVal hO param e x _ (oneQuery_cost_le_clock e x)).2

open scoped Classical in
/-- Instantiates `evalOracle_compileOneQuery` to `finiteBstarVal e` for any `ReservedTable e`, showing `compileOneQuery e` decides `satBoolVal finiteBstarVal e` in linear time. -/
theorem evalOracle_finiteBstar_solver {e : V} (he : ReservedTable e) (x : V) :
    evalOracle finiteBstarVal finiteBstarVal_defined e (compileOneQuery e) x
        ((3 * e + 31) * (wlen x + 1)) =
      if satBoolVal finiteBstarVal finiteBstarVal_defined e x = 1 then 2 else 1 := by rw [evalOracle_compileOneQuery, finiteBstarVal_packet he]

/-- Arithmetic form of `evalOracle_finiteBstar_solver`: `evalOracle` returns `satBoolVal finiteBstarVal e x + 1` (`1` = reject, `2` = accept). -/
theorem evalOracle_finiteBstar_solver_add {e : V} (he : ReservedTable e) (x : V) :
    evalOracle finiteBstarVal finiteBstarVal_defined e (compileOneQuery e) x
        ((3 * e + 31) * (wlen x + 1)) =
      satBoolVal finiteBstarVal finiteBstarVal_defined e x + 1 := by
  classical
  rw [evalOracle_finiteBstar_solver he]
  rcases le_one_iff_eq_zero_or_one.mp
      (lt_two_iff_le_one.mp (satBoolVal_lt_two finiteBstarVal finiteBstarVal_defined e x)) with h0 | h1
  · simp [h0]
  · simp [h1, one_add_one_eq_two]

/-- Constant Boolean oracle returning `b` on every query (used to lift singleton-transcript `𝗜𝚺₁` runs to arbitrary Tier B oracle traces). -/
def constOracleVal (b _q : V) : V := b
/-- `𝚺ᴬ₁` graph formula defining `constOracleVal`. -/
def constOracleValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “z b q. q = q ∧ z = b”

instance constOracleVal_defined : 𝚺ᴬ₁-Function₂[V] constOracleVal via constOracleValDef :=
  .mk fun v => by simp [constOracleValDef, constOracleVal]

private instance transcriptOracle_step_definable (param e x : V) :
    𝚺ᴬ₁-Function₁[V] (transcriptOracle OVal hO param e x) :=
  sf_f1 (f := fun z => π₂ z) (sf_f1 (f := execOracle OVal hO param e x) (sf_proj 0))

private theorem seq_grow_preserve (T : V → V) [𝚺ᴬ₁-Function₁[V] T]
    (hseq : ∀ k, Seq (T k))
    (hstep : ∀ k, T (k + 1) = T k ∨ ∃ w, T (k + 1) = T k ⁀' w)
    {a i : V} (hi : i < lh (T a)) (d : V) :
    i < lh (T (a + d)) ∧ znth (T (a + d)) i = znth (T a) i := by
  sig1_ind d
  case zero => simp [hi]
  case succ d ih =>
    rw [← add_assoc]
    rcases hstep (a + d) with heq | ⟨w, hw⟩
    · simpa [heq] using ih
    · refine ⟨?_, ?_⟩
      · rw [hw, (hseq (a + d)).lh_seqCons]; exact lt_trans ih.1 (lt_add_one _)
      · rw [hw, znth_append_old (hseq (a + d)) ih.1]; exact ih.2

private theorem execOracle_succ (param e x k : V) :
    execOracle OVal hO param e x (k + 1) = stepOracleVal OVal param e (execOracle OVal hO param e x k) :=
  (execOracleConstruction OVal OValDef hO).result_succ ![e, x, param] k

end WithOVal

open scoped Classical in
private theorem isOracleTrace_eq_of_singleton_transcript {O : ArithmeticSemisentence 1}
    {p x t pkt tr : V} (htr : IsOracleTrace O p x t tr)
    (hsingle : transcriptOracle constOracleVal constOracleVal_defined
      (if O.Evalb ![pkt] then 1 else 0) p x t = (0 : V) ⁀' pkt) :
    znth tr t = π₁ (execOracle constOracleVal constOracleVal_defined
      (if O.Evalb ![pkt] then 1 else 0) p x t) := by
  classical
  set b0 : V := if O.Evalb ![pkt] then 1 else 0
  set T : V → V := transcriptOracle constOracleVal constOracleVal_defined b0 p x
  have hT_step : ∀ k, T (k + 1) = T k ∨ ∃ w, T (k + 1) = T k ⁀' w := by
    intro k
    dsimp only [T, transcriptOracle]
    rw [execOracle_succ]
    dsimp only [stepOracleVal]
    split_ifs
    · exact Or.inr ⟨_, pi₂_pair _ _⟩
    · exact Or.inl (pi₂_pair _ _)
  have hseq_all : ∀ k, Seq (T k) := by
    intro k; sig1_ind k
    case zero => simp [T, transcriptOracle, execOracle, execOracleConstruction, sequence_zero]
    case succ k ihk =>
      rcases hT_step k with heq | ⟨w, hw⟩
      · simpa [heq] using ihk
      · rw [hw]; exact ihk.seqCons w
  suffices ∀ s, s ≤ t → znth tr s = π₁ (execOracle constOracleVal constOracleVal_defined b0 p x s) from
    this t (le_refl t)
  pi1_intro s
  case zero => intro _; simp [execOracle, execOracleConstruction, htr.2.2.1]
  case succ s ih =>
    intro hs
    have hlt := lt_s hs
    rw [htr.2.2.2 s hlt, execOracle_succ, ih (le_of_lt hlt)]
    set c := π₁ (execOracle constOracleVal constOracleVal_defined b0 p x s)
    have hπ : π₁ (stepOracleVal constOracleVal b0 p (execOracle constOracleVal constOracleVal_defined b0 p x s)) =
        stepCfgByAnswer p c (constOracleVal b0 (cfgQueryWord c)) := by
      dsimp only [stepOracleVal]; split_ifs <;> simp [c]
    rw [hπ, stepCfgProp]
    by_cases hm : oracleBranchMode p c = 2
    · have htr_grow : T (s + 1) = T s ⁀' cfgQueryWord c := by
        dsimp only [T, transcriptOracle]
        rw [execOracle_succ]
        simp [stepOracleVal, c, hm]
      obtain ⟨d, hd⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr hlt)
      have hidx_s1 : lh (T s) < lh (T (s + 1)) := by
        rw [htr_grow, (hseq_all s).lh_seqCons]; exact lt_add_one _
      have hz_s1 : znth (T (s + 1)) (lh (T s)) = cfgQueryWord c := by
        rw [htr_grow]; exact znth_append_last (hseq_all s) _
      obtain ⟨hidx, hzidx⟩ := seq_grow_preserve T hseq_all hT_step hidx_s1 d
      rw [← hd, hsingle] at hidx hzidx
      rw [hz_s1] at hzidx
      have hl1 : lh ((0 : V) ⁀' pkt) = 1 := by simp [sequence_zero.lh_seqCons]
      have hle0 : lh (T s) ≤ 0 := by
        rw [hl1, show (1 : V) = 0 + 1 by norm_num] at hidx
        exact lt_succ_iff_le.mp hidx
      have hidx0 : lh (T s) = 0 := le_antisymm hle0 (z0 _)
      have hcq : cfgQueryWord c = pkt := by
        rw [← hzidx, hidx0]; simpa using znth_append_last sequence_zero pkt
      rw [hcq]; rfl
    · exact stepCfgByAnswer_nonquery hm

end UniformOneQuerySolver

/-! ## `Peano`-Provable Uniform One-Query Solvers -/

section OneQuerySolverTierB

private theorem model_one_query_solver {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) (e x : M) :
    (O.Evalb ![encodePacketHFS e x 0] → (oracleRunTrace O).Evalb ![2, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) ∧
    (¬O.Evalb ![encodePacketHFS e x 0] → (oracleRunTrace O).Evalb ![1, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) := by
  classical
  set t := (3 * e + 31) * (wlen x + 1); set pkt := encodePacketHFS e x 0
  obtain ⟨tr, htr⟩ := isOracleTrace_exists O (compileOneQuery e) x t
  have heq := isOracleTrace_eq_of_singleton_transcript htr
    (transcriptOracle_compileOneQuery constOracleVal constOracleVal_defined (if O.Evalb ![pkt] then 1 else 0) e x)
  have hfin : observeOracle (compileOneQuery e) (znth tr t) = if O.Evalb ![pkt] then 2 else 1 := by
    rw [heq, ← evalOracle, evalOracle_compileOneQuery]; by_cases ho : O.Evalb ![pkt] <;> simp [constOracleVal, ho]
  by_cases ho : O.Evalb ![pkt]
  · exact ⟨fun _ => (oracleRunTrace_eval O _ _ _ _).mpr ⟨by norm_num, tr, htr, by simp [hfin, ho]⟩, fun h => (h ho).elim⟩
  · exact ⟨fun h => (ho h).elim, fun _ => (oracleRunTrace_eval O _ _ _ _).mpr ⟨by norm_num, tr, htr, by simp [hfin, ho]⟩⟩

/-- `Peano` theorem: for any first-order oracle formula `O`, `compileOneQuery e` decides `O (encodePacketHFS e x 0)` via `oracleRunTrace O` within `(3 * e + 31) * (wlen x + 1)` steps. -/
theorem pa_one_query_solver (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ e, ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l w,
      !WordNormalization.lengthDef.val l x → !encodePacketHFSDef.val w e x 0 →
      ((!O w → !(oracleRunTrace O) 2 c x ((3 * e + 31) * (l + 1))) ∧ (¬!O w → !(oracleRunTrace O) 1 c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) := by
  have aux : ∀ (RT : ArithmeticSemisentence 4),
      (∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (e x : M),
        (O.Evalb ![encodePacketHFS e x 0] → RT.Evalb ![2, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) ∧
        (¬O.Evalb ![encodePacketHFS e x 0] → RT.Evalb ![1, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)])) →
      Peano ⊢ (“∀ e, ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l w, !WordNormalization.lengthDef.val l x → !encodePacketHFSDef.val w e x 0 →
        ((!O w → !RT 2 c x ((3 * e + 31) * (l + 1))) ∧ (¬!O w → !RT 1 c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) := by
    intro RT h; apply complete.{0} Peano _; intro M _ _
    suffices ∀ e : M, ∃ c : M, c = compileOneQuery e ∧ ∀ x : M,
        (O.Evalb ![encodePacketHFS e x 0] → RT.Evalb ![2, c, x, (3 * e + 31) * (wlen x + 1)]) ∧
        (¬O.Evalb ![encodePacketHFS e x 0] → RT.Evalb ![1, c, x, (3 * e + 31) * (wlen x + 1)]) by
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_four, numeral_eq_natCast] using this
    exact fun e => ⟨compileOneQuery e, rfl, h e⟩
  exact aux (oracleRunTrace O) (model_one_query_solver O)

private theorem pa_finiteBstar_uniform_solver_aux (Ev : 𝚺ᴬ₁.Semisentence 5) (S : 𝚺ᴬ₁.Semisentence 3)
    (hEv : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z e c x t : V),
      Ev.val.Evalb ![z, e, c, x, t] ↔ z = evalOracle finiteBstarVal finiteBstarVal_defined e c x t)
    (hS : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e x : V),
      S.val.Evalb ![1, e, x] ↔ satBoolVal finiteBstarVal finiteBstarVal_defined e x = 1) :
    Peano ⊢ (“∀ e, !reservedTableDef.val e → ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l,
      !WordNormalization.lengthDef.val l x →
      ((!S.val 1 e x → !Ev.val 2 e c x ((3 * e + 31) * (l + 1))) ∧
       (¬!S.val 1 e x → !Ev.val 1 e c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∀ e : M, ReservedTable e → ∀ x : M,
      (S.val.Evalb ![1, e, x] →
        Ev.val.Evalb ![2, e, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) ∧
      (¬S.val.Evalb ![1, e, x] →
        Ev.val.Evalb ![1, e, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) by
    simp [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, numeral_eq_natCast]
    intro e he x
    obtain ⟨h1, h2⟩ := this e he x
    refine ⟨fun hs => ?_, fun hns => ?_⟩
    · have hs' : S.val.Evalb ![1, e, x] := by simpa [Semiformula.Evalb, Matrix.fun_eq_vec_three] using hs
      have hv := h1 hs'
      dsimp only [Semiformula.Evalb] at hv
      convert hv using 2
      ext ⟨i, hi⟩; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [numeral_eq_natCast]
    · have hns' : ¬S.val.Evalb ![1, e, x] := fun hs' => hns (by simpa [Semiformula.Evalb, Matrix.fun_eq_vec_three] using hs')
      have hv := h2 hns'
      dsimp only [Semiformula.Evalb] at hv
      convert hv using 2
      ext ⟨i, hi⟩; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [numeral_eq_natCast]
  intro e he x
  rw [hS, hEv, hEv, evalOracle_finiteBstar_solver he]
  by_cases hs : satBoolVal finiteBstarVal finiteBstarVal_defined e x = 1 <;> simp [hs]

/-- `Peano` theorem: uniformly over every `ReservedTable e`, `compileOneQuery e` decides `satBoolVal finiteBstarVal e` via `evalOracleDef finiteBstarValDef` within `(3 * e + 31) * (wlen x + 1)` steps. -/
theorem pa_finiteBstar_uniform_solver :
    Peano ⊢ (“∀ e, !reservedTableDef.val e → ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l,
      !WordNormalization.lengthDef.val l x →
      ((!(satBoolValDef finiteBstarValDef).val 1 e x →
          !(evalOracleDef finiteBstarValDef).val 2 e c x ((3 * e + 31) * (l + 1))) ∧
       (¬!(satBoolValDef finiteBstarValDef).val 1 e x →
          !(evalOracleDef finiteBstarValDef).val 1 e c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) :=
  pa_finiteBstar_uniform_solver_aux (evalOracleDef finiteBstarValDef) (satBoolValDef finiteBstarValDef)
    (fun z e c x t => evalOracleDef_eval finiteBstarVal finiteBstarVal_defined z e c x t)
    (fun e x => (satBoolValDef_eval finiteBstarVal finiteBstarVal_defined 1 e x).trans eq_comm)

/-- `Peano` theorem: whenever an arbitrary oracle formula `O` agrees wordwise with `finiteBstarDef e` for a `ReservedTable e`, `compileOneQuery e` decides `satFormula O` via `oracleRunTrace O` within `(3 * e + 31) * (wlen x + 1)` steps. -/
theorem pa_reserved_table_solves_oracle (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ e, !reservedTableDef.val e → (∀ q, !wordDef.val q → (!O q ↔ !finiteBstarDef e q)) →
      ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l, !WordNormalization.lengthDef.val l x →
        ((!(satFormula O) x → !(oracleRunTrace O) 2 c x ((3 * e + 31) * (l + 1))) ∧
         (¬!(satFormula O) x → !(oracleRunTrace O) 1 c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) := by
  have haux : ∀ (SF : ArithmeticSemisentence 1) (FB : ArithmeticSemisentence 2) (RT : ArithmeticSemisentence 4),
      (∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (e : M), ReservedTable e →
        (∀ q : M, Word q → (O.Evalb ![q] ↔ FB.Evalb ![e, q])) → ∀ x : M,
          (SF.Evalb ![x] → RT.Evalb ![2, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) ∧
          (¬SF.Evalb ![x] → RT.Evalb ![1, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)])) →
      Peano ⊢ (“∀ e, !reservedTableDef.val e → (∀ q, !wordDef.val q → (!O q ↔ !FB e q)) →
        ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l, !WordNormalization.lengthDef.val l x →
          ((!SF x → !RT 2 c x ((3 * e + 31) * (l + 1))) ∧ (¬!SF x → !RT 1 c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence) := by
    intro SF FB RT h; apply complete.{0} Peano _; intro M _ _
    suffices ∀ (e : M), ReservedTable e → (∀ q : M, Word q → (O.Evalb ![q] ↔ FB.Evalb ![e, q])) →
        ∃ c : M, c = compileOneQuery e ∧ ∀ x : M,
          (SF.Evalb ![x] → RT.Evalb ![2, c, x, (3 * e + 31) * (wlen x + 1)]) ∧
          (¬SF.Evalb ![x] → RT.Evalb ![1, c, x, (3 * e + 31) * (wlen x + 1)]) by
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_four, numeral_eq_natCast] using this
    exact fun e he hag => ⟨compileOneQuery e, rfl, h e he hag⟩
  exact haux (satFormula O) finiteBstarDef (oracleRunTrace O) fun e he hag x => by
    have hag_val : ∀ q, Word q → (O.Evalb ![q] ↔ finiteBstarVal e q = 1) := fun q hq => (hag q hq).trans (finiteBstarDef_eval e q)
    have hpkt_iff : O.Evalb ![encodePacketHFS e x 0] ↔ (satFormula O).Evalb ![x] := by
      rw [hag_val _ (encodePacketHFS_word e x 0), finiteBstarVal_packet he,
        satFormula_iff_satBoolVal finiteBstarVal finiteBstarVal_defined (fun q hq _ => hag_val q hq)]
    rw [← hpkt_iff]; exact model_one_query_solver O e x

end OneQuerySolverTierB

end PNP.ArithmeticCircuitClosure
