import PNP.RegisterMachineBlock
import PNP.ReifiedPartrec
import PNP.ArithmeticEvaluator
import PNP.ArithmeticRunLaws
import PNP.ArithmeticTapeWords
import PNP.ArithmeticPowerLaws

/-! Internal register-machine execution across arbitrary `𝗜𝚺₁`/`Peano` models,
lifting `RegisterMachineBlock.compileUnboundedProg`, plus the 4th `PrimrecAST`
backend (`compileASTToReg`), unbounded proof search (`searchASTProg`), and the
fuel-metered exponential-delay program (`slowDelayProgram`) for `SlowProgram`. -/

namespace PNP.ArithmeticRegisterExecution

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticExecution PNP.ArithmeticEvaluator PNP.ArithmeticRunLaws
open PNP.ArithmeticTapeWords PNP.ArithmeticPowerLaws PNP.WordNormalization
open PNP.BinaryBlock PNP.RegisterMachineBlock PNP.ReifiedPartrec

local elab "oring" : tactic => Lean.Elab.Tactic.liftMetaMAtMain fun g => do
  Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) (Mathlib.Tactic.AtomM.run .reducible (Mathlib.Tactic.Ring.proveEq g)) <|>
    Mathlib.Tactic.AtomM.run .reducible (Mathlib.Tactic.Ring.proveEq g)

section FastMeta
open Lean Meta Elab Tactic
private def applyPriv (nm : String) : TacticM Unit := do
  let env ← getEnv; let full := (← getCurrNamespace) ++ Name.mkSimple nm
  replaceMainGoal (← withReducible <| (← getMainGoal).applyConst (if env.contains full then full else mkPrivateName env full))
private def mapGoals (t : TacticM Unit) : TacticM Unit := do
  let gs ← getGoals; let mut rem := []
  for sub in gs do setGoals [sub]; t; rem := rem ++ (← getGoals)
  setGoals rem
private def tryDsimp (altOnly : Bool := false) : TacticM Unit :=
  try
    let g ← getMainGoal
    replaceMainGoal [← g.withContext do
      let s ← if altOnly then ({} : SimpTheorems).addDeclToUnfold ``SigmaPiDelta.alt else pure {}
      let ctx ← Simp.mkContext (config := { zetaDelta := false }) (simpTheorems := #[s])
      let (ty', _) ← Lean.Meta.dsimp (← instantiateMVars (← g.getType)) ctx
      g.replaceTargetDefEq ty']
  catch _ => pure ()
private def prefArity? (fn : Expr) : Option Nat :=
  match fn.constName?.map (·.getString!) with
  | some "hAdd" | some "hSub" | some "hMul" | some "pair" | some "regSet" | some "slotV"
  | some "power" | some "regRunCfgV" | some "meterCfgV" | some "vecDrop" | some "simStateV"
  | some "arenaV" | some "regSum" => some 2
  | some "repeatCons" | some "leftViewV" | some "cfgV" | some "run" => some 3
  | some "state" => some 4
  | _ => none
private partial def runFastFun : TacticM Unit := do
  let g ← getMainGoal; let ty ← instantiateMVars (← g.getType)
  if !ty.getAppFn.constName?.any (·.getString! == "S1Fun") then g.assign (← synthInstance ty); replaceMainGoal []; return
  let body := (if ty.appArg!.isLambda then ty.appArg!.bindingBody! else ty.appArg!).consumeMData
  if !body.hasLooseBVar 0 then applyPriv "sf_const"; return
  if body.isBVar || (body.isApp && body.appFn!.isBVar) then applyPriv "sf_proj"; return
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
  if let some p := prefArity? body.getAppFn then
    if Nat.ble minA p then
      if let some (_, nm) := allNms.find? (·.1 == p) then
        if ← tryArity nm then return
  for (ar, nm) in allNms do if Nat.ble minA ar then if ← tryArity nm then return
  for (ar, nm) in allNms do if Nat.blt ar minA then if ← tryArity nm then return
  throwError "fast_hp fun unhandled: {body}"
private partial def runFastPred : TacticM Unit := do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let body := (if ty.appArg!.isLambda then ty.appArg!.bindingBody! else ty.appArg!).consumeMData
  if !body.hasLooseBVar 0 then applyPriv "hp_const"; return
  if body.isForall then
    let b := body.bindingBody!
    if !b.hasLooseBVar 0 then
      applyPriv "hp_imp"; mapGoals (tryDsimp true *> runFastPred)
    else
      let isBall := b.isForall && !b.bindingBody!.hasLooseBVar 0 &&
        b.bindingDomain!.isAppOfArity ``LT.lt 4 &&
        b.bindingDomain!.appFn!.appArg! == Expr.bvar 0 && !b.bindingDomain!.appArg!.hasLooseBVar 0
      if isBall then
        applyPriv "hp_ball_lt"
        let [gb, gp] ← getGoals | throwError "hp_ball_lt"
        setGoals [gb]; runFastFun; let r1 ← getGoals
        setGoals [gp]; tryDsimp; runFastPred; setGoals (r1 ++ (← getGoals))
      else applyPriv "hp_all"; tryDsimp; runFastPred
  else
    if let some c := body.getAppFn.constName? then
      let s := c.getString!
      if s == "Exists" then applyPriv "hp_exs"; tryDsimp; runFastPred; return
      if s == "And" || s == "Or" || s == "Not" || s == "Iff" then
        applyPriv (if s == "And" then "hp_and" else if s == "Or" then "hp_or" else if s == "Not" then "hp_not" else "hp_iff")
        mapGoals ((if s == "Not" then tryDsimp true else pure ()) *> runFastPred); return
      applyPriv (match s with | "Eq" => "hp_eq" | "lt" => "hp_lt" | "le" => "hp_le" | "Ne" => "hp_ne" | "mem" => "hp_mem" | _ => "hp_p1")
      mapGoals runFastFun; return
    throwError "fast_hp unhandled: {body.getAppFn}"
end FastMeta

section FastH
set_option linter.unusedSectionVars false
open Bounding.HierarchySymbol
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
private def HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) : Prop := (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private def S1Fun {k : Nat} (f : (Fin k → V) → V) : Prop := 𝚺ᴬ₁.DefinableFunction f
variable {Γ : SigmaPiDelta} {k : Nat} {a b c d : (Fin k → V) → V} {R S : (Fin k → V) → Prop}
private theorem toHPred {P : (Fin k → V) → Prop} (h : HPred (V := V) Γ P) : (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P := h
private theorem toS1Fun1 {f : V → V} (h : S1Fun (V := V) (fun v : Fin 1 → V => f (v 0))) : 𝚺ᴬ₁-Function₁[V] f := h
private theorem toS1Fun2 {f : V → V → V} (h : S1Fun (V := V) (fun v : Fin 2 → V => f (v 0) (v 1))) : 𝚺ᴬ₁-Function₂[V] f := h
private theorem toS1Fun3 {f : V → V → V → V} (h : S1Fun (V := V) (fun v : Fin 3 → V => f (v 0) (v 1) (v 2))) : 𝚺ᴬ₁-Function₃[V] f := h
private theorem sf_proj (i : Fin k) : S1Fun (V := V) (fun w : Fin k → V => w i) := DefinableFunction.var i
private theorem sf_const (c : V) : S1Fun (V := V) (fun _ : Fin k → V => c) := DefinableFunction.const c
private theorem sf_f1 {f : V → V} [𝚺ᴬ₁-Function₁[V] f] : S1Fun (V := V) a → S1Fun (fun v => f (a v)) := DefinableFunction₁.comp
private theorem sf_f2 {f : V → V → V} [𝚺ᴬ₁-Function₂[V] f] : S1Fun (V := V) a → S1Fun b → S1Fun (fun v => f (a v) (b v)) := DefinableFunction₂.comp
private theorem sf_f3 {f : V → V → V → V} [𝚺ᴬ₁-Function₃[V] f] : S1Fun (V := V) a → S1Fun b → S1Fun c → S1Fun (fun v => f (a v) (b v) (c v)) := DefinableFunction₃.comp
private theorem sf_f4 {f : V → V → V → V → V} [𝚺ᴬ₁-Function₄[V] f] : S1Fun (V := V) a → S1Fun b → S1Fun c → S1Fun d → S1Fun (fun v => f (a v) (b v) (c v) (d v)) := DefinableFunction₄.comp
private theorem hp_and : HPred (V := V) Γ R → HPred Γ S → HPred Γ (fun v => R v ∧ S v) := Definable.and
private theorem hp_or : HPred (V := V) Γ R → HPred Γ S → HPred Γ (fun v => R v ∨ S v) := Definable.or
private theorem hp_imp : HPred (V := V) Γ.alt R → HPred Γ S → HPred Γ (fun v => R v → S v) := Definable.imp
private theorem hp_not : HPred (V := V) Γ.alt R → HPred Γ (fun v => ¬R v) := Definable.not
private theorem hp_iff (h1 : HPred (V := V) Γ (fun v => R v → S v)) (h2 : HPred Γ (fun v => S v → R v)) : HPred Γ (fun v => R v ↔ S v) :=
  (show (fun v => (R v → S v) ∧ (S v → R v)) = (fun v => R v ↔ S v) from funext fun _ => propext iff_iff_implies_and_implies.symm) ▸ Definable.and h1 h2
private theorem hp_all {P : (Fin k → V) → V → Prop} : HPred (V := V) 𝚷 (fun w => P (w ·.succ) (w 0)) → HPred 𝚷 (fun v => ∀ x, P v x) := Definable.all
private theorem hp_ball_lt {P : (Fin k → V) → V → Prop} (hb : S1Fun (V := V) b) (hP : HPred Γ fun w => P (w ·.succ) (w 0)) : HPred Γ (fun v => ∀ x < b v, P v x) := Definable.arithmetic_ball_lt (m := 0) hb hP
private theorem hp_exs {P : (Fin k → V) → V → Prop} : HPred (V := V) 𝚺 (fun w => P (w ·.succ) (w 0)) → HPred 𝚺 (fun v => ∃ x, P v x) := Definable.exs
private theorem hp_const (p : Prop) : HPred (V := V) Γ (fun _ : Fin k → V => p) := Definable.const
private theorem hp_eq : S1Fun (V := V) a → S1Fun b → HPred Γ (fun v => a v = b v) := DefinableRel.comp DefinableRel.eq
private theorem hp_lt : S1Fun (V := V) a → S1Fun b → HPred Γ (fun v => a v < b v) := DefinableRel.comp DefinableRel.lt
private theorem hp_le : S1Fun (V := V) a → S1Fun b → HPred Γ (fun v => a v ≤ b v) := DefinableRel.comp DefinableRel.arithmetic_le
private theorem hp_ne (ha : S1Fun (V := V) a) (hb : S1Fun b) : HPred Γ (fun v => a v ≠ b v) := hp_not (hp_eq ha hb)
private theorem hp_mem (ha : S1Fun (V := V) a) (hb : S1Fun b) : HPred Γ (fun v => a v ∈ b v) := DefinableRel.comp (P := (· ∈ ·)) (mem_definable' _) ha hb
private theorem hp_p1 {P : V → Prop} [𝚺ᴬ₀-Predicate[V] P] : S1Fun (V := V) a → HPred Γ (fun v => P (a v)) := DefinablePred.comp (by definability)
end FastH

local elab "fast_hp" : tactic => do applyPriv "toHPred"; tryDsimp; runFastPred
local elab "fast_s1" : tactic => do (applyPriv "toS1Fun1" <|> applyPriv "toS1Fun2" <|> applyPriv "toS1Fun3"); tryDsimp; runFastFun
local macro "pi1_ind" x:ident : tactic => `(tactic| (induction $x:ident using ISigma1.pi1_succ_induction; · fast_hp))
local macro "pi1_ind_gen" x:ident g:ident : tactic => `(tactic| (induction $x:ident using ISigma1.pi1_succ_induction generalizing $g:ident; · fast_hp))
local macro "sig1_ind" x:ident : tactic => `(tactic| (induction $x:ident using ISigma1.sigma1_succ_induction; · fast_hp))

namespace FastORing
scoped instance (priority := 500) instCommSemiringORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : CommSemiring α := inferInstance
end FastORing
namespace FastORingSimp
scoped instance (priority := 10000) instAddCommMonoidORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : AddCommMonoid α := inferInstance
scoped instance (priority := 10000) instCharZeroORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : CharZero α := inferInstance
end FastORingSimp
open scoped FastORing FastORingSimp

/-- Check whether flat register opcode `op` halts (`op = 0` or target register index `≥ r`). -/
def instrHalts (r op : Nat) : Bool := (op == 0) || decide (r ≤ (op - 1) / 2)

/-- `instrHalts r op = false` holds iff `op ≠ 0` and `(op - 1) / 2 < r`. -/
theorem instrHalts_eq_false_iff (r op : Nat) :
    instrHalts r op = false ↔ op ≠ 0 ∧ (op - 1) / 2 < r := by
  simp [instrHalts]

/-! ## Section 1: Internal Register Tuples and Transition Semantics in `𝗜𝚺₁` -/

section InternalRegisters

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Extract register `j` from a right-nested pair-encoded register tuple `s` in `V`. -/
noncomputable def regGet : Nat → V → V
  | 0, s => π₁ s
  | j + 1, s => regGet j (π₂ s)

/-- `𝚺ᴬ₁` defining formula for `regGet j`. -/
def regGetDef (j : Nat) : 𝚺ᴬ₁.Semisentence 2 :=
  Nat.rec (.mkSigma “v s. !pi₁Def v s”)
    (fun _ ih => .mkSigma “v s. ∃ t, !pi₂Def t s ∧ !ih v t”) j

/-- Evaluation equivalence for `regGetDef j` in `V`. -/
@[simp] theorem regGetDef_eval (j : Nat) (v s : V) :
    (regGetDef j).val.Evalb ![v, s] ↔ v = regGet j s := by
  induction j generalizing s with
  | zero => simp [regGetDef, regGet]
  | succ j ih => dsimp only [regGetDef] at ih; simp [regGetDef, regGet, ih]

instance regGet_defined (j : Nat) : 𝚺ᴬ₁-Function₁[V] (regGet j) via (regGetDef j) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact regGetDef_eval j _ _
instance regGet_definable (j : Nat) : 𝚺ᴬ₁-Function₁[V] (regGet j) := (regGet_defined j).to_definable

/-- Update register `j` to `v` in a pair-encoded register tuple `s` in `V`. -/
noncomputable def regSet : Nat → V → V → V
  | 0, v, s => ⟪v, π₂ s⟫
  | j + 1, v, s => ⟪π₁ s, regSet j v (π₂ s)⟫

/-- `𝚺ᴬ₁` defining formula for `regSet j`. -/
def regSetDef (j : Nat) : 𝚺ᴬ₁.Semisentence 3 :=
  Nat.rec (.mkSigma “u v s. ∃ t, !pi₂Def t s ∧ !pairDef u v t”)
    (fun _ ih => .mkSigma “u v s. ∃ h, !pi₁Def h s ∧ ∃ t, !pi₂Def t s ∧
      ∃ r, !ih r v t ∧ !pairDef u h r”) j

/-- Evaluation equivalence for `regSetDef j` in `V`. -/
@[simp] theorem regSetDef_eval (j : Nat) (u v s : V) :
    (regSetDef j).val.Evalb ![u, v, s] ↔ u = regSet j v s := by
  induction j generalizing u s with
  | zero => simp [regSetDef, regSet]
  | succ j ih => dsimp only [regSetDef] at ih; simp [regSetDef, regSet, ih]

instance regSet_defined (j : Nat) : 𝚺ᴬ₁-Function₂[V] (regSet j) via (regSetDef j) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact regSetDef_eval j _ _ _
instance regSet_definable (j : Nat) : 𝚺ᴬ₁-Function₂[V] (regSet j) := (regSet_defined j).to_definable


/-- Cantor pairing of `(0, 0)` equals `0` in `V`. -/
@[simp] theorem pair_zero_zero : (⟪(0 : V), (0 : V)⟫ : V) = 0 := by
  have h := pair_unpair (0 : V); rwa [pi₁_zero, pi₂_zero] at h

/-- Reading any register `j` from the all-zero register tuple `0` yields `0`. -/
@[simp] theorem regGet_zero_regs (j : Nat) : regGet j (0 : V) = 0 := by
  induction j with
  | zero => exact pi₁_zero
  | succ j ih => simpa [regGet, pi₂_zero] using ih

/-- Reading register `j` immediately after `regSet j v s` returns `v`. -/
@[simp] theorem regGet_regSet_self (j : Nat) (v s : V) : regGet j (regSet j v s) = v := by
  induction j generalizing s with
  | zero => simp [regGet, regSet]
  | succ j ih => simp [regGet, regSet, ih]

/-- Reading register `i ≠ j` after `regSet j v s` returns the previous value `regGet i s`. -/
theorem regGet_regSet_ne {i j : Nat} (hne : i ≠ j) (v s : V) :
    regGet i (regSet j v s) = regGet i s := by
  induction i generalizing j s with
  | zero =>
    cases j with
    | zero => exact absurd rfl hne
    | succ j => simp [regGet, regSet]
  | succ i ih =>
    cases j with
    | zero => simp [regGet, regSet]
    | succ j => simp [regGet, regSet, ih (fun h => hne (congrArg Nat.succ h))]

/-- Sum of the first `r` registers in pair-encoded tuple `s` in `V`. -/
noncomputable def regSum : Nat → V → V
  | 0, _ => 0
  | r + 1, s => π₁ s + regSum r (π₂ s)

/-- `𝚺ᴬ₁` defining formula for `regSum r`. -/
def regSumDef (r : Nat) : 𝚺ᴬ₁.Semisentence 2 :=
  Nat.rec (.mkSigma “z s. z = 0”)
    (fun _ ih => .mkSigma “z s. ∃ h, !pi₁Def h s ∧ ∃ t, !pi₂Def t s ∧
      ∃ u, !ih u t ∧ z = h + u”) r

/-- Evaluation equivalence for `regSumDef r` in `V`. -/
@[simp] theorem regSumDef_eval (r : Nat) (z s : V) :
    (regSumDef r).val.Evalb ![z, s] ↔ z = regSum r s := by
  induction r generalizing z s with
  | zero => simp [regSumDef, regSum]
  | succ r ih => dsimp only [regSumDef] at ih; simp [regSumDef, regSum, ih]

instance regSum_defined (r : Nat) : 𝚺ᴬ₁-Function₁[V] (regSum r) via (regSumDef r) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact regSumDef_eval r _ _
instance regSum_definable (r : Nat) : 𝚺ᴬ₁-Function₁[V] (regSum r) := (regSum_defined r).to_definable

/-- Sum of the first `r` registers in the all-zero tuple `0` is `0`. -/
@[simp] theorem regSum_zero_regs (r : Nat) : regSum r (0 : V) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [regSum, pi₁_zero, pi₂_zero, ih]

/-- Incrementing register `j < r` increases `regSum r` by `1`. -/
theorem regSum_set_inc {r j : Nat} (hj : j < r) (s : V) :
    regSum r (regSet j (regGet j s + 1) s) = regSum r s + 1 := by
  induction r generalizing j s with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => simp [regSum, regSet, regGet, add_assoc, add_comm]
    | succ j =>
      simp [regSum, regSet, regGet, ih (Nat.lt_of_succ_lt_succ hj), add_assoc]

/-- Decrementing register `j < r` never increases `regSum r`. -/
theorem regSum_set_dec {r j : Nat} (hj : j < r) (s : V) :
    regSum r (regSet j (regGet j s - 1) s) ≤ regSum r s := by
  induction r generalizing j s with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero =>
      simp only [regSum, regSet, regGet, pi₁_pair, pi₂_pair]
      exact add_le_add tsub_le_self (le_refl _)
    | succ j =>
      simp only [regSum, regSet, regGet, pi₁_pair, pi₂_pair]
      exact add_le_add (le_refl _) (ih (Nat.lt_of_succ_lt_succ hj) (π₂ s))

/-- Initial `r`-register tuple placing `n` in register `0` and `0` in all others. -/
noncomputable def initRegsV (r : Nat) (n : V) : V :=
  if r = 0 then 0 else ⟪n, 0⟫

/-- Initial register configuration `⟪0, initRegsV r n⟫` starting at PC `0`. -/
noncomputable def initCfgV (r : Nat) (n : V) : V := ⟪0, initRegsV r n⟫

/-- `regSum r (initRegsV r n)` equals `0` if `r = 0`, else `n`. -/
@[simp] theorem regSum_initRegsV (r : Nat) (n : V) :
    regSum r (initRegsV r n) = if r = 0 then 0 else n := by
  cases r with
  | zero => rfl
  | succ r => simp [initRegsV, regSum]

/-- Execute a single `RawRegInstr` on `regs` in `V`, returning `0` on halt or `nextCfg + 1`. -/
noncomputable def execInstrOptV (r : Nat) (ins : RawRegInstr) (regs : V) : V :=
  let (op, (na, nb)) := ins
  if instrHalts r op then 0
  else
    let j := (op - 1) / 2
    if op % 2 = 1 then ⟪(na : V), regSet j (regGet j regs + 1) regs⟫ + 1
    else if regGet j regs = 0 then ⟪(na : V), regs⟫ + 1
    else ⟪(nb : V), regSet j (regGet j regs - 1) regs⟫ + 1

/-- `𝚺ᴬ₁` defining formula for `execInstrOptV r ins`. -/
def execInstrOptDef (r : Nat) (ins : RawRegInstr) : 𝚺ᴬ₁.Semisentence 2 :=
  let (op, (na, nb)) := ins
  if instrHalts r op then .mkSigma “z regs. z = 0”
  else
    let j := (op - 1) / 2
    if op % 2 = 1 then .mkSigma
      “z regs. ∃ v, !(regGetDef j) v regs ∧ ∃ r', !(regSetDef j) r' (v + 1) regs ∧
        ∃ c, !pairDef c ↑na r' ∧ z = c + 1”
    else .mkSigma
      “z regs. ∃ v, !(regGetDef j) v regs ∧
        ((v = 0 ∧ ∃ c, !pairDef c ↑na regs ∧ z = c + 1) ∨
         (v ≠ 0 ∧ ∃ v1, !subDef v1 v 1 ∧ ∃ r', !(regSetDef j) r' v1 regs ∧
           ∃ c, !pairDef c ↑nb r' ∧ z = c + 1))”

/-- Evaluation equivalence for `execInstrOptDef r ins` in `V`. -/
@[simp] theorem execInstrOptDef_eval (r : Nat) (ins : RawRegInstr) (z regs : V) :
    (execInstrOptDef r ins).val.Evalb ![z, regs] ↔ z = execInstrOptV r ins regs := by
  rcases ins with ⟨op, na, nb⟩
  unfold execInstrOptDef execInstrOptV; dsimp only
  cases h0 : instrHalts r op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : op % 2 = 1
    · simp [h1, numeral_eq_natCast]
    · simp only [h1, ↓reduceIte]
      by_cases hv : regGet ((op - 1) / 2) regs = 0 <;> simp [hv, numeral_eq_natCast]
  · simp

/-- Dispatch PC `π₁ cfg` across `prog` starting at base address `pc₀`, returning `0` if out of range. -/
noncomputable def regStepFromV (r pc₀ : Nat) : RawRegProg → V → V
  | [], _ => 0
  | ins :: rest, cfg =>
    if π₁ cfg = (pc₀ : V) then execInstrOptV r ins (π₂ cfg)
    else regStepFromV r (pc₀ + 1) rest cfg

/-- `𝚺ᴬ₁` defining formula for `regStepFromV r pc₀ prog`. -/
def regStepFromDef (r pc₀ : Nat) (prog : RawRegProg) : 𝚺ᴬ₁.Semisentence 2 :=
  List.rec (motive := fun _ => Nat → 𝚺ᴬ₁.Semisentence 2)
    (fun _ => .mkSigma “z cfg. z = 0”)
    (fun ins _ ih pc₀ => .mkSigma
      “z cfg. ∃ pc, !pi₁Def pc cfg ∧ ∃ regs, !pi₂Def regs cfg ∧
        ((pc = ↑pc₀ ∧ !(execInstrOptDef r ins) z regs) ∨
         (pc ≠ ↑pc₀ ∧ !(ih (pc₀ + 1)) z cfg))”)
    prog pc₀

/-- Evaluation equivalence for `regStepFromDef` in `V`. -/
@[simp] theorem regStepFromDef_eval (r pc₀ : Nat) (prog : RawRegProg) (z cfg : V) :
    (regStepFromDef r pc₀ prog).val.Evalb ![z, cfg] ↔ z = regStepFromV r pc₀ prog cfg := by
  induction prog generalizing pc₀ with
  | nil => simp [regStepFromDef, regStepFromV]
  | cons ins rest ih =>
    dsimp only [regStepFromDef] at ih
    by_cases hpc : π₁ cfg = (pc₀ : V) <;>
      simp [regStepFromDef, regStepFromV, hpc, numeral_eq_natCast, ih]

/-- Single-step transition of `prog` over `r` registers in `V` (`0` = halt, `c' + 1` = next config). -/
noncomputable def regStepOptV (r : Nat) (prog : RawRegProg) (cfg : V) : V :=
  regStepFromV r 0 prog cfg

/-- `𝚺ᴬ₁` defining formula for `regStepOptV r prog`. -/
def regStepOptDef (r : Nat) (prog : RawRegProg) : 𝚺ᴬ₁.Semisentence 2 :=
  regStepFromDef r 0 prog

instance regStepOpt_defined (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₁[V] (regStepOptV r prog) via (regStepOptDef r prog) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact regStepFromDef_eval r 0 prog _ _
instance regStepOpt_definable (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₁[V] (regStepOptV r prog) := (regStepOpt_defined r prog).to_definable

/-- Standard-PC lookup equation for `regStepFromV` at `pc ≥ pc₀`. -/
theorem regStepFromV_lookup (r pc₀ : Nat) (prog : RawRegProg) (pc : Nat) (regs : V)
    (hle : pc₀ ≤ pc) :
    regStepFromV r pc₀ prog ⟪(pc : V), regs⟫ =
      match prog[pc - pc₀]? with
      | none => 0
      | some ins => execInstrOptV r ins regs := by
  induction prog generalizing pc₀ with
  | nil => simp [regStepFromV]
  | cons ins rest ih =>
    simp only [regStepFromV, pi₁_pair, pi₂_pair]
    by_cases heq : pc = pc₀
    · subst heq; simp
    · have hne : ((pc : V) ≠ (pc₀ : V)) := fun h => heq (Nat.cast_injective h)
      have hsub : pc - pc₀ = (pc - (pc₀ + 1)) + 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [ih (pc₀ + 1) (by omega), hsub, List.getElem?_cons_succ]

/-- Standard-PC lookup equation for `regStepOptV` at concrete `pc : Nat`. -/
theorem regStepOptV_lookup_nat (r : Nat) (prog : RawRegProg) (pc : Nat) (regs : V) :
    regStepOptV r prog ⟪(pc : V), regs⟫ =
      match prog[pc]? with
      | none => 0
      | some ins => execInstrOptV r ins regs := by
  simpa [regStepOptV] using regStepFromV_lookup r 0 prog pc regs (Nat.zero_le _)

/-- `regStepFromV` halts (`= 0`) whenever `π₁ cfg ≥ pc₀ + prog.length`. -/
theorem regStepFromV_ge (r pc₀ : Nat) (prog : RawRegProg) (cfg : V)
    (hge : ((pc₀ + prog.length : Nat) : V) ≤ π₁ cfg) :
    regStepFromV r pc₀ prog cfg = 0 := by
  induction prog generalizing pc₀ with
  | nil => rfl
  | cons ins rest ih =>
    have hne : π₁ cfg ≠ (pc₀ : V) := by
      intro heq
      have hlt : (pc₀ : V) < ((pc₀ + (ins :: rest).length : Nat) : V) := by
        exact_mod_cast (show pc₀ < pc₀ + (ins :: rest).length by simp)
      exact (not_lt_of_ge hge) (heq ▸ hlt)
    simp only [regStepFromV, hne, ↓reduceIte]
    apply ih (pc₀ + 1)
    simpa [Nat.add_right_comm, Nat.add_assoc] using hge

/-- `regStepOptV` halts (`= 0`) whenever `π₁ cfg ≥ prog.length`. -/
theorem regStepOptV_ge (r : Nat) (prog : RawRegProg) (cfg : V)
    (hge : (prog.length : V) ≤ π₁ cfg) : regStepOptV r prog cfg = 0 := by
  simpa [regStepOptV] using regStepFromV_ge r 0 prog cfg (by simpa using hge)

/-- Either `π₁ cfg` equals some concrete instruction index `pc < prog.length`, or `regStepOptV` halts. -/
theorem regStepOptV_pc_cases (r : Nat) (prog : RawRegProg) (cfg : V) :
    (∃ pc : Nat, pc < prog.length ∧ π₁ cfg = (pc : V)) ∨ regStepOptV r prog cfg = 0 := by
  by_cases hlt : π₁ cfg < (prog.length : V)
  · have hlt' : π₁ cfg < ORingStructure.numeral prog.length := by
      simpa [numeral_eq_natCast] using hlt
    obtain ⟨i, hi⟩ := lt_numeral_iff.mp hlt'
    exact Or.inl ⟨i.val, i.isLt, by simpa [numeral_eq_natCast] using hi⟩
  · exact Or.inr (regStepOptV_ge r prog cfg (le_of_not_gt hlt))

/-- `PR.Blueprint 1` iterating `regStepOptDef` for `t` steps from initial configuration `c₀`. -/
def regRunBlueprint (r : Nat) (prog : RawRegProg) : PR.Blueprint 1 where
  zero := .mkSigma “z c₀. z = c₀”
  succ := .mkSigma “u z i c₀. ∃ o, !(regStepOptDef r prog) o z ∧
    ((o = 0 ∧ u = z) ∨ (o ≠ 0 ∧ !subDef u o 1))”

/-- `PR.Construction` witnessing `regRunBlueprint r prog` in `V`. -/
noncomputable def regRunConstruction (r : Nat) (prog : RawRegProg) :
    PR.Construction V (regRunBlueprint r prog) where
  zero v := v 0
  succ _ _ z :=
    let o := regStepOptV r prog z
    if o = 0 then z else o - 1
  zero_defined := .mk fun _ => by simp [regRunBlueprint]
  succ_defined := .mk fun v => by
    dsimp only [regRunBlueprint]
    by_cases ho : regStepOptV r prog (v 1) = 0 <;> simp [ho]

/-- Configuration reached after `t` steps of `prog` from `c₀` in `V` (stuttering once halted). -/
noncomputable def regRunCfgV (r : Nat) (prog : RawRegProg) (c₀ t : V) : V :=
  (regRunConstruction r prog).result ![c₀] t

/-- `𝚺ᴬ₁` defining formula of `regRunCfgV` (argument order `t, c₀`). -/
def regRunCfgRecDef (r : Nat) (prog : RawRegProg) : 𝚺ᴬ₁.Semisentence 3 :=
  (regRunBlueprint r prog).resultDef

/-- Reordered `𝚺ᴬ₁` defining formula of `regRunCfgV` (argument order `c₀, t`). -/
def regRunCfgDef (r : Nat) (prog : RawRegProg) : 𝚺ᴬ₁.Semisentence 3 :=
  (regRunCfgRecDef r prog).rew (Rew.subst ![#0, #2, #1])

instance regRunCfg_rec_defined (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₂[V] (fun t c₀ => regRunCfgV r prog c₀ t) via (regRunCfgRecDef r prog) :=
  .mk fun _ => by simp [regRunCfgRecDef, regRunCfgV, (regRunConstruction r prog).result_defined_iff]; rfl

instance regRunCfg_defined (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₂[V] (regRunCfgV r prog) via (regRunCfgDef r prog) :=
  .mk fun _ => by simp [regRunCfgDef]
instance regRunCfg_definable (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₂[V] (regRunCfgV r prog) := (regRunCfg_defined r prog).to_definable

/-- Zero-step identity `regRunCfgV r prog c₀ 0 = c₀`. -/
@[simp] theorem regRunCfgV_zero (r : Nat) (prog : RawRegProg) (c₀ : V) :
    regRunCfgV r prog c₀ 0 = c₀ := by simp [regRunCfgV, regRunConstruction]

/-- Total single-step transition `regNextV` fixing halting configurations. -/
noncomputable def regNextV (r : Nat) (prog : RawRegProg) (c : V) : V :=
  if regStepOptV r prog c = 0 then c else regStepOptV r prog c - 1

/-- `𝚺ᴬ₁` defining formula for `regNextV r prog`. -/
def regNextDef (r : Nat) (prog : RawRegProg) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “u c. ∃ o, !(regStepOptDef r prog) o c ∧ ((o = 0 ∧ u = c) ∨ (o ≠ 0 ∧ !subDef u o 1))”

instance regNext_defined (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₁[V] (regNextV r prog) via (regNextDef r prog) := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  by_cases ho : regStepOptV r prog (v 1) = 0 <;> simp [regNextDef, regNextV, ho]
instance regNext_definable (r : Nat) (prog : RawRegProg) :
    𝚺ᴬ₁-Function₁[V] (regNextV r prog) := (regNext_defined r prog).to_definable

/-- Successor-step identity `regRunCfgV r prog c₀ (t + 1) = regNextV r prog (regRunCfgV r prog c₀ t)`. -/
@[simp] theorem regRunCfgV_succ (r : Nat) (prog : RawRegProg) (c₀ t : V) :
    regRunCfgV r prog c₀ (t + 1) = regNextV r prog (regRunCfgV r prog c₀ t) := by
  simp [regRunCfgV, regRunConstruction, regNextV]

/-- Front-step unfolding `regRunCfgV r prog c₀ (t + 1) = regRunCfgV r prog (regNextV r prog c₀) t`. -/
theorem regRunCfgV_succ_front (r : Nat) (prog : RawRegProg) (c₀ t : V) :
    regRunCfgV r prog c₀ (t + 1) = regRunCfgV r prog (regNextV r prog c₀) t := by
  sig1_ind t
  case zero => simpa using regRunCfgV_succ r prog c₀ 0
  case succ t ih => simp only [regRunCfgV_succ] at ih ⊢; rw [ih]

/-- Semigroup composition `regRunCfgV r prog c₀ (m + n) = regRunCfgV r prog (regRunCfgV r prog c₀ m) n`. -/
theorem regRunCfgV_add (r : Nat) (prog : RawRegProg) (c₀ m n : V) :
    regRunCfgV r prog c₀ (m + n) = regRunCfgV r prog (regRunCfgV r prog c₀ m) n := by
  sig1_ind n
  case zero => simp
  case succ n ih => simp [← add_assoc, ih]

private theorem add_one_ne_zero_V (x : V) : x + 1 ≠ 0 :=
  fun h => (Nth.zero_ne_add_one x) h.symm

private theorem add_sub_one_V (x : V) : (x + 1) - 1 = x := add_tsub_cancel_right x 1

/-- Each register-machine step increases the sum of the `r` registers by at most `1`. -/
theorem regNextV_sum_le (r : Nat) (prog : RawRegProg) (c : V) :
    regSum r (π₂ (regNextV r prog c)) ≤ regSum r (π₂ c) + 1 := by
  rcases regStepOptV_pc_cases r prog c with ⟨pc, hpc, hpc_eq⟩ | h0
  · have hc : c = ⟪(pc : V), π₂ c⟫ := by rw [← hpc_eq, pair_unpair]
    rw [hc, pi₂_pair]
    have hstep : regStepOptV r prog ⟪(pc : V), π₂ c⟫ = execInstrOptV r prog[pc] (π₂ c) := by
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    unfold regNextV
    rw [hstep]
    rcases prog[pc] with ⟨op, na, nb⟩
    unfold execInstrOptV; dsimp only
    by_cases hhalt : instrHalts r op = true
    · simp [hhalt]
    · have hf : instrHalts r op = false := Bool.eq_false_iff.mpr hhalt
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hj : (op - 1) / 2 < r := ((instrHalts_eq_false_iff r op).mp hf).2
      by_cases hinc : op % 2 = 1
      · simp [hinc, regSum_set_inc hj]
      · simp only [hinc, ↓reduceIte]
        by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte, add_one_ne_zero_V, add_tsub_cancel_right, pi₂_pair]
          exact (regSum_set_dec hj (π₂ c)).trans le_self_add
  · simp [regNextV, h0]

/-- After `t` steps, the sum of the `r` registers is at most its initial sum plus `t`. -/
theorem regRunCfgV_sum_le (r : Nat) (prog : RawRegProg) (c₀ t : V) :
    regSum r (π₂ (regRunCfgV r prog c₀ t)) ≤ regSum r (π₂ c₀) + t := by
  sig1_ind t
  case zero => simp
  case succ t ih =>
    rw [regRunCfgV_succ, ← add_assoc]
    exact (regNextV_sum_le r prog _).trans (add_le_add ih (le_refl 1))

/-- Exact active `t`-step execution predicate from `c₀` to `c₁` without halting before step `t`. -/
def RegExecV (r : Nat) (prog : RawRegProg) (c₀ t c₁ : V) : Prop :=
  regRunCfgV r prog c₀ t = c₁ ∧ ∀ u < t, regStepOptV r prog (regRunCfgV r prog c₀ u) ≠ 0

/-- Exact halting-time predicate: `prog` runs actively for `T_reg` steps from `c₀` and halts at `T_reg`. -/
def RegHaltsInV (r : Nat) (prog : RawRegProg) (c₀ T_reg : V) : Prop :=
  regStepOptV r prog (regRunCfgV r prog c₀ T_reg) = 0 ∧
  ∀ u < T_reg, regStepOptV r prog (regRunCfgV r prog c₀ u) ≠ 0

/-- Reflexivity: zero-step execution `RegExecV r prog c 0 c`. -/
theorem RegExecV.refl (r : Nat) (prog : RawRegProg) (c : V) : RegExecV r prog c 0 c :=
  ⟨regRunCfgV_zero r prog c, fun _ hu => False.elim (by simp at hu)⟩

/-- Single-step active execution from `regStepOptV r prog c₀ = c₁ + 1`. -/
theorem RegExecV.step {r : Nat} {prog : RawRegProg} {c₀ c₁ : V}
    (h : regStepOptV r prog c₀ = c₁ + 1) : RegExecV r prog c₀ 1 c₁ := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [show (1 : V) = 0 + 1 by simp, regRunCfgV_succ, regRunCfgV_zero, regNextV, h]
    simp
  · have hu0 : u = 0 := lt_one_iff_eq_zero.mp hu
    subst hu0; rw [regRunCfgV_zero, h]; simp

/-- Transitivity composing `t₁`-step and `t₂`-step active register executions. -/
theorem RegExecV.trans {r : Nat} {prog : RawRegProg} {c₀ c₁ c₂ t₁ t₂ : V}
    (h₁ : RegExecV r prog c₀ t₁ c₁) (h₂ : RegExecV r prog c₁ t₂ c₂) :
    RegExecV r prog c₀ (t₁ + t₂) c₂ := by
  refine ⟨by rw [regRunCfgV_add, h₁.1, h₂.1], fun u hu => ?_⟩
  by_cases hu₁ : u < t₁
  · exact h₁.2 u hu₁
  · obtain ⟨v, rfl⟩ := le_iff_exists_add.mp (le_of_not_gt hu₁)
    rw [regRunCfgV_add, h₁.1]
    exact h₂.2 v (by simpa using hu)

/-- Combining an active execution to `c₁` with a halt at `c₁` yields `RegHaltsInV`. -/
theorem RegHaltsInV.of_exec {r : Nat} {prog : RawRegProg} {c₀ t c₁ : V}
    (hex : RegExecV r prog c₀ t c₁) (hhalt : regStepOptV r prog c₁ = 0) :
    RegHaltsInV r prog c₀ t :=
  ⟨hex.1 ▸ hhalt, hex.2⟩

/-- Uniqueness of exact halting time `T_reg` in `RegHaltsInV`. -/
theorem RegHaltsInV.unique {r : Nat} {prog : RawRegProg} {c₀ t₁ t₂ : V}
    (h₁ : RegHaltsInV r prog c₀ t₁) (h₂ : RegHaltsInV r prog c₀ t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact False.elim (h₂.2 t₁ hlt h₁.1)
  · exact heq
  · exact False.elim (h₁.2 t₂ hgt h₂.1)

end InternalRegisters

/-! ### Standard `Nat` Correspondence for Internal Register Semantics -/

/-- Pack a standard `List Nat` of register values into right-nested `Nat.pair`s. -/
def packRegs : List Nat → Nat
  | [] => 0
  | u :: us => Nat.pair u (packRegs us)

/-- Pack a standard `RegConfig` `(pc, regs)` into `Nat.pair pc (packRegs regs)`. -/
def packCfg (c : RegConfig) : Nat := Nat.pair c.1 (packRegs c.2)

/-- Packing `n` zeros equals `0`. -/
@[simp] theorem packRegs_replicate_zero (n : Nat) : packRegs (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, packRegs, ih]; rfl

/-- `packRegs (initUnboundedRegs r n)` equals `initRegsV (V := Nat) r n`. -/
@[simp] theorem packRegs_initUnboundedRegs (r n : Nat) :
    packRegs (initUnboundedRegs r n) = initRegsV (V := Nat) r n := by
  cases r with
  | zero => rfl
  | succ r => simp [initUnboundedRegs, packRegs, initRegsV, nat_pair_eq]

/-- `regGet (V := Nat) j (packRegs regs)` equals `regs.getD j 0`. -/
@[simp] theorem regGet_packRegs (regs : List Nat) (j : Nat) :
    regGet (V := Nat) j (packRegs regs) = regs.getD j 0 := by
  induction regs generalizing j with
  | nil => simp [packRegs]
  | cons u us ih =>
    cases j with
    | zero => simp [packRegs, regGet, pi_one_nat]
    | succ j => simp [packRegs, regGet, pi_two_nat, ih j]

/-- `regSet (V := Nat) j v (packRegs regs)` equals `packRegs (regs.set j v)` for `j < regs.length`. -/
theorem regSet_packRegs (regs : List Nat) {j : Nat} (hj : j < regs.length) (v : Nat) :
    regSet (V := Nat) j v (packRegs regs) = packRegs (regs.set j v) := by
  induction regs generalizing j with
  | nil => simp at hj
  | cons u us ih =>
    cases j with
    | zero => simp [packRegs, regSet, pi_two_nat, nat_pair_eq]
    | succ j =>
      simp [packRegs, regSet, pi_one_nat, pi_two_nat, nat_pair_eq,
        ih (Nat.lt_of_succ_lt_succ hj)]

/-- `regSum (V := Nat) r (packRegs regs)` equals `regs.sum` when `regs.length ≤ r`. -/
theorem regSum_packRegs (r : Nat) (regs : List Nat) (h : regs.length ≤ r) :
    regSum (V := Nat) r (packRegs regs) = regs.sum := by
  induction r generalizing regs with
  | zero =>
    cases regs with
    | nil => rfl
    | cons => simp at h
  | succ r ih =>
    cases regs with
    | nil => simp [packRegs]
    | cons u us =>
      simp [packRegs, regSum, pi_one_nat, pi_two_nat, ih us (Nat.le_of_succ_le_succ h)]

/-- Standard-`Nat` single-step correspondence between `regStepOptV` and `regStepCfg`. -/
theorem regStepOptV_packCfg {r : Nat} {prog : RawRegProg} {c : RegConfig} (hcl : c.2.length = r) :
    regStepOptV (V := Nat) r prog (packCfg c) =
      match regStepCfg r prog c with
      | none => 0
      | some c' => packCfg c' + 1 := by
  open scoped FFL.FirstOrder.Arithmetic in
  rcases c with ⟨pc, regs⟩
  have hcfg : (packCfg (pc, regs) : Nat) = FFL.FirstOrder.Arithmetic.pair pc (packRegs regs) := by
    simp [packCfg, nat_pair_eq]
  have hlu := regStepOptV_lookup_nat (V := Nat) r prog pc (packRegs regs)
  simp only [natCast_nat] at hlu
  rw [hcfg, hlu]
  change _ = match regStep r prog pc regs with | none => 0 | some c' => packCfg c' + 1
  unfold regStep
  rcases hm : prog[pc]? with _ | ⟨op, na, nb⟩
  · rfl
  · dsimp only [execInstrOptV]
    cases hh : instrHalts r op
    · obtain ⟨hop0, hjr⟩ := (instrHalts_eq_false_iff r op).mp hh
      simp only [Bool.false_eq_true, hop0, hjr, ↓reduceIte, regGet_packRegs]
      by_cases hmod : op % 2 = 1
      · simp [hmod, regSet_packRegs regs (hcl ▸ hjr), packCfg, nat_pair_eq]
      · simp only [hmod, ↓reduceIte]
        by_cases hz : regs.getD ((op - 1) / 2) 0 = 0
        · have hz' : regs[(op - 1) / 2]?.getD 0 = 0 := by
            simpa [List.getD_eq_getElem?_getD] using hz
          simp [hz', packCfg, nat_pair_eq]
        · have hz' : regs[(op - 1) / 2]?.getD 0 ≠ 0 := by
            simpa [List.getD_eq_getElem?_getD] using hz
          split_ifs with h0
          · exact absurd h0 hz'
          · obtain ⟨m, hm_eq⟩ : ∃ m, regs.getD ((op - 1) / 2) 0 = m + 1 :=
              ⟨regs.getD ((op - 1) / 2) 0 - 1, by omega⟩
            have hsub : @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) (m + 1) 1 = m :=
              add_sub_one_V (V := Nat) m
            rw [hm_eq, hsub]
            simp only [Nat.add_sub_cancel, natCast_nat, regSet_packRegs regs (hcl ▸ hjr), packCfg, nat_pair_eq]
    · have hcond : op = 0 ∨ ¬ ((op - 1) / 2 < r) := by
        simp only [instrHalts, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
        omega
      rcases hcond with rfl | hge
      · simp
      · simp [hge]

/-- Standard-`Nat` multi-step correspondence between `RegExecV` and `ClockedSearch.Executes`. -/
theorem regExecV_iff_executes {r : Nat} {prog : RawRegProg} {c₀ : RegConfig}
    (hcl : c₀.2.length = r) (t : Nat) :
    (∀ c₁ : RegConfig, c₁.2.length = r →
      (ClockedSearch.Executes (regStepCfg r prog) c₀ t c₁ →
        RegExecV (V := Nat) r prog (packCfg c₀) t (packCfg c₁))) ∧
    (RegHaltsInV (V := Nat) r prog (packCfg c₀) t ↔
      ClockedSearch.HaltsIn (regStepCfg r prog) c₀ t) := by
  open scoped FFL.FirstOrder.Arithmetic in
  induction t generalizing c₀ with
  | zero =>
    refine ⟨fun c₁ _ he => ?_, ?_⟩
    · cases he; exact RegExecV.refl r prog _
    · constructor
      · rintro ⟨hh, _⟩
        rw [regRunCfgV_zero, regStepOptV_packCfg hcl] at hh
        rcases hs : regStepCfg r prog c₀ with _ | c' <;> rw [hs] at hh
        · exact ⟨c₀, ClockedSearch.Executes.refl c₀, hs⟩
        · simp at hh
      · rintro ⟨cf, he, hcf⟩
        cases he
        refine ⟨?_, fun _ hu => by simp at hu⟩
        rw [regRunCfgV_zero, regStepOptV_packCfg hcl, hcf]
  | succ t ih =>
    refine ⟨fun c₁ _ he => ?_, ?_⟩
    · cases he with
      | next hs he' =>
        have hstep := regStepOptV_packCfg (prog := prog) hcl
        rw [hs] at hstep
        exact Nat.add_comm 1 t ▸
          (RegExecV.step hstep).trans ((ih (regStep_length hs |>.trans hcl)).1 c₁ ‹_› he')
    · constructor
      · rintro ⟨hh, hact⟩
        have h0 := hact 0 (by exact_mod_cast Nat.zero_lt_succ t)
        rw [regRunCfgV_zero, regStepOptV_packCfg hcl] at h0
        rcases hs : regStepCfg r prog c₀ with _ | c' <;> rw [hs] at h0
        · exact absurd rfl h0
        · have hn : regNextV (V := Nat) r prog (packCfg c₀) = packCfg c' := by
            unfold regNextV; rw [regStepOptV_packCfg hcl, hs]; simp
          have hh' : RegHaltsInV (V := Nat) r prog (packCfg c') t := by
            refine ⟨?_, fun u hu => ?_⟩
            · rw [regRunCfgV_succ_front, hn] at hh; exact hh
            · have h1 := hact (u + 1) (by exact_mod_cast Nat.succ_lt_succ (by simpa using hu))
              rw [regRunCfgV_succ_front, hn] at h1; exact h1
          obtain ⟨cf, he', hcf⟩ := (ih (regStep_length hs |>.trans hcl)).2.mp hh'
          exact ⟨cf, ClockedSearch.Executes.next hs he', hcf⟩
      · rintro ⟨cf, he, hcf⟩
        cases he with
        | @next _ c' _ _ hs he' =>
          have hstep := regStepOptV_packCfg (prog := prog) hcl
          rw [hs] at hstep
          have hh' := (ih (regStep_length hs |>.trans hcl)).2.mpr ⟨cf, he', hcf⟩
          have hn : regNextV (V := Nat) r prog (packCfg c₀) = packCfg c' := by
            unfold regNextV; rw [hstep]; simp
          refine ⟨?_, fun u hu => ?_⟩
          · rw [regRunCfgV_succ_front, hn]; exact hh'.1
          · rcases zero_or_succ u with rfl | ⟨u, rfl⟩
            · rw [regRunCfgV_zero, hstep]; simp
            · rw [regRunCfgV_succ_front, hn]; exact hh'.2 u (by simpa using hu)

/-! ## Section 2: Lifting `compileUnboundedProg` into `ArithmeticEvaluator` -/

private theorem not_unbounded_halt_cond {r op : Nat} (h : instrHalts r op = false) :
    ¬ (op = 0 ∨ r ≤ (op - 1) / 2) := by
  obtain ⟨h1, h2⟩ := (instrHalts_eq_false_iff r op).mp h; omega

private theorem unbounded_halt_cond_of_not {r op : Nat}
    (h1 : ¬ (op ≠ 0 ∧ (op - 1) / 2 < r)) : op = 0 ∨ r ≤ (op - 1) / 2 := by omega

section LiftCompileUnbounded

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance state_definable : 𝚺ᴬ₁-Function₄[V] state := state_defined.to_definable

/-- Cast correspondence between `ArithmeticExecution.instruction` and `BinaryMachine.lookup`. -/
theorem instruction_natCast (p : PNP.BinaryMachine.Program) (q : Nat)
    (sym : PNP.BinaryMachine.Symbol) :
    instruction ((Encodable.encode p : Nat) : V) (q : V) ((Encodable.encode sym : Nat) : V) =
      ((Encodable.encode (PNP.BinaryMachine.lookup p q sym) : Nat) : V) := by
  have habs := DefinedFunction.shigmaOne_absolute_func V
    (instruction_defined (V := Nat)) (instruction_defined (V := V))
    ![Encodable.encode p, q, Encodable.encode sym]
  simpa [instruction_encode] using habs.symm

/-- Internal sequence length `len` of cast `Encodable.encode p` equals `p.length`. -/
theorem len_encode_natCast (p : PNP.BinaryMachine.Program) :
    len ((Encodable.encode p : Nat) : V) = (p.length : V) := by
  have habs := DefinedFunction.shigmaOne_absolute_func V
    (len_defined (V := Nat)) (len_defined (V := V)) ![Encodable.encode p]
  simpa [len_encode_list] using habs.symm

/-- Cast of `Nat.pair a b` into `V` equals internal pairing `⟪(a : V), (b : V)⟫`. -/
theorem pair_natCast (a b : Nat) : ((Nat.pair a b : Nat) : V) = ⟪(a : V), (b : V)⟫ := by
  have habs := DefinedFunction.sigmaZero_absolute_func V
    (pair_defined (V := Nat)) (pair_defined (V := V)) ![a, b]
  simpa [nat_pair_eq] using habs

/-- Single-step `ArithmeticExecution.next` lemma from a concrete `BinaryMachine.lookup` hit. -/
theorem next_of_lookup_some (p : PNP.BinaryMachine.Program) (q q' op : Nat)
    (sym : PNP.BinaryMachine.Symbol) (hlk : PNP.BinaryMachine.lookup p q sym = some (q', op))
    (hq' : q' < p.length) (l r : V) :
    next ((Encodable.encode p : Nat) : V)
      (state (q : V) l ((Encodable.encode sym : Nat) : V) r) =
    action (q' : V) (op : V)
      (state (q : V) l ((Encodable.encode sym : Nat) : V) r) := by
  have hins : instruction ((Encodable.encode p : Nat) : V) (q : V)
      ((Encodable.encode sym : Nat) : V) = ⟪(q' : V), (op : V)⟫ + 1 := by
    rw [instruction_natCast, hlk]
    simp [Encodable.encode_some, Encodable.encode_prod_val, pair_natCast]
  have hlt : (q' : V) < len ((Encodable.encode p : Nat) : V) := by
    rw [len_encode_natCast]; exact_mod_cast hq'
  unfold next
  simp [hins, hlt]

private theorem sym_lt_three (a : V) (ha : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha' : a < ORingStructure.numeral 3 := by simpa [numeral_eq_natCast] using ha
  obtain ⟨i, hi⟩ := lt_numeral_iff.mp ha'
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h <;> simp_all

private theorem encode_none_V : ((Encodable.encode (none : PNP.BinaryMachine.Symbol) : Nat) : V) = 0 := rfl
private theorem encode_false_V : ((Encodable.encode (some false : PNP.BinaryMachine.Symbol) : Nat) : V) = 1 :=
  Nat.cast_one
private theorem encode_true_V : ((Encodable.encode (some true : PNP.BinaryMachine.Symbol) : Nat) : V) = 2 := by
  change ((2 : Nat) : V) = 2; simp

/-- Single-step internal execution of an installed `Block.atom op` in `V`. -/
theorem atom_stepV {op : Nat} {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.atom op) p base exits) (l a r : V) (ha : a < 3) :
    next ((Encodable.encode p : Nat) : V) (state (base : V) l a r) =
      action (exits 0 : V) (op : V) (state (base : V) l a r) := by
  have hrow : p[base]? = some (constRow (exits 0) op) := by
    simpa [Block.atom] using h.2.2 0 (by simp [Block.atom])
  have hgo : ∀ sym : PNP.BinaryMachine.Symbol,
      next ((Encodable.encode p : Nat) : V) (state (base : V) l ((Encodable.encode sym : Nat) : V) r) =
        action (exits 0 : V) (op : V) (state (base : V) l ((Encodable.encode sym : Nat) : V) r) := by
    rintro (_ | _ | _) <;> exact next_of_lookup_some p base (exits 0) op _
      (by simp [PNP.BinaryMachine.lookup, hrow, constRow]) (h.1 0) l r
  rcases sym_lt_three a ha with rfl | rfl | rfl
  · rw [← encode_none_V]; exact hgo none
  · rw [← encode_false_V]; exact hgo (some false)
  · rw [← encode_true_V]; exact hgo (some true)

/-- Single-step internal execution of an installed `Block.branch3` on blank (`0`) in `V`. -/
theorem branch3_stepV_0 {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : PNP.BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (l r : V) :
    next ((Encodable.encode p : Nat) : V) (state (base : V) l 0 r) =
      action (exits b0.1 : V) (b0.2 : V) (state (base : V) l 0 r) := by
  have hrow : p[base]? = some (branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)) := by
    simpa [Block.branch3] using h.2.2 0 (by simp [Block.branch3])
  rw [← encode_none_V]
  exact next_of_lookup_some p base (exits b0.1) b0.2 none
    (by simp [PNP.BinaryMachine.lookup, hrow, branchRow]) (h.1 b0.1) l r

/-- Single-step internal execution of an installed `Block.branch3` on `false` (`1`) in `V`. -/
theorem branch3_stepV_1 {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : PNP.BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (l r : V) :
    next ((Encodable.encode p : Nat) : V) (state (base : V) l 1 r) =
      action (exits b1.1 : V) (b1.2 : V) (state (base : V) l 1 r) := by
  have hrow : p[base]? = some (branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)) := by
    simpa [Block.branch3] using h.2.2 0 (by simp [Block.branch3])
  rw [← encode_false_V]
  exact next_of_lookup_some p base (exits b1.1) b1.2 (some false)
    (by simp [PNP.BinaryMachine.lookup, hrow, branchRow]) (h.1 b1.1) l r

/-- Single-step internal execution of an installed `Block.branch3` on `true` (`2`) in `V`. -/
theorem branch3_stepV_2 {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : PNP.BinaryMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (l r : V) :
    next ((Encodable.encode p : Nat) : V) (state (base : V) l 2 r) =
      action (exits b2.1 : V) (b2.2 : V) (state (base : V) l 2 r) := by
  have hrow : p[base]? = some (branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)) := by
    simpa [Block.branch3] using h.2.2 0 (by simp [Block.branch3])
  rw [← encode_true_V]
  exact next_of_lookup_some p base (exits b2.1) b2.2 (some true)
    (by simp [PNP.BinaryMachine.lookup, hrow, branchRow]) (h.1 b2.1) l r

private theorem run_one_of_next {e s s' : V} (h : next e s = s') : run e s 1 = s' := by
  simpa using (run_succ e s 0).trans (by simpa using h)

private theorem run_comp {e s₀ s₁ s₂ t₁ t₂ : V}
    (h₁ : run e s₀ t₁ = s₁) (h₂ : run e s₁ t₂ = s₂) :
    run e s₀ (t₁ + t₂) = s₂ := by
  rw [run_add, h₁, h₂]

/-- Internal Turing configuration `(q, l, head(s), tail(s))` focused at the head of right tape `s`. -/
noncomputable def cfgV (q l s : V) : V := state q l (fstIdx s) (sndIdx s)
/-- Internal Turing configuration `(q, tail(xs), head(xs), R)` focused at the front of left tape `xs`. -/
noncomputable def leftViewV (q xs R : V) : V := state q (sndIdx xs) (fstIdx xs) R
/-- Internal cons-vector of `B` blank (`0`) symbols. -/
noncomputable def blanksV (B : V) : V := repeatCons 0 B 0
/-- Internal unary register slot: `u` copies of `2` (`true`) followed by `0` (`none`) and `rest`. -/
noncomputable def slotV (u rest : V) : V := repeatCons 2 u (0 ∷ rest)

/-- Internal tape arena encoding the first `S` registers of `regs` followed by `tail`. -/
noncomputable def arenaV : Nat → V → V → V
  | 0, _, tail => tail
  | S + 1, regs, tail => slotV (π₁ regs) (arenaV S (π₂ regs) tail)

instance cfgV_definable : 𝚺ᴬ₁-Function₃[V] cfgV := by unfold cfgV; fast_s1
instance leftViewV_definable : 𝚺ᴬ₁-Function₃[V] leftViewV := by unfold leftViewV; fast_s1
instance blanksV_definable : 𝚺ᴬ₁-Function₁[V] blanksV := by unfold blanksV; fast_s1
instance slotV_definable : 𝚺ᴬ₁-Function₂[V] slotV := by unfold slotV; fast_s1

instance arenaV_definable (S : Nat) : 𝚺ᴬ₁-Function₂[V] (arenaV S) := by
  induction S with
  | zero => change 𝚺ᴬ₁-Function₂[V] (fun _ tail => tail); fast_s1
  | succ S ih =>
    change 𝚺ᴬ₁-Function₂[V] (fun regs tail => slotV (π₁ regs) (arenaV S (π₂ regs) tail)); fast_s1

/-- `cfgV q l 0` places `0` (blank) at both head and right tape. -/
@[simp] theorem cfgV_nil (q l : V) : cfgV q l 0 = state q l 0 0 := by
  simp [cfgV, fstIdx, sndIdx, pi₁_zero, pi₂_zero]
/-- `cfgV q l (a ∷ s)` unpacks into `state q l a s`. -/
@[simp] theorem cfgV_cons (q l a s : V) : cfgV q l (a ∷ s) = state q l a s := by simp [cfgV]
/-- `leftViewV q (a ∷ xs) R` unpacks into `state q xs a R`. -/
@[simp] theorem leftViewV_cons (q a xs R : V) : leftViewV q (a ∷ xs) R = state q xs a R := by
  simp [leftViewV]

/-- `leftViewV q (blanksV B) R` exposes `0` under the head with `B - 1` blanks to its left. -/
theorem leftViewV_blanks (q B R : V) :
    leftViewV q (blanksV B) R = state q (blanksV (B - 1)) 0 R := by
  rcases zero_or_succ B with rfl | ⟨B, rfl⟩
  · simp [leftViewV, blanksV, fstIdx, sndIdx, pi₁_zero, pi₂_zero]
  · simp [blanksV]

/-- Commutation identity `repeatCons a u (a ∷ ys) = a ∷ repeatCons a u ys`. -/
theorem repeatCons_comm (a u ys : V) : repeatCons a u (a ∷ ys) = a ∷ repeatCons a u ys := by
  sig1_ind u
  case zero => simp
  case succ u ih => simp [ih]

/-- Additive splitting `repeatCons a (m + n) ys = repeatCons a m (repeatCons a n ys)`. -/
theorem repeatCons_add (a m n ys : V) :
    repeatCons a (m + n) ys = repeatCons a m (repeatCons a n ys) := by
  sig1_ind m
  case zero => simp
  case succ m ih => simp [add_right_comm m 1 n, ih]

/-- Drop the first `k` projections from a pair-encoded register tuple `s` in `V`. -/
noncomputable def regDrop : Nat → V → V
  | 0, s => s
  | k + 1, s => regDrop k (π₂ s)

private instance regDrop_definable (m : Nat) : 𝚺ᴬ₁-Function₁[V] (regDrop m) := by
  induction m with
  | zero => change 𝚺ᴬ₁-Function₁[V] (fun s => s); fast_s1
  | succ m ih => change 𝚺ᴬ₁-Function₁[V] (fun s => regDrop m (π₂ s)); fast_s1

/-- First projection of `regDrop j s` equals `regGet j s`. -/
@[simp] theorem pi₁_regDrop (j : Nat) (s : V) : π₁ (regDrop j s) = regGet j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih (π₂ s)

/-- Second projection of `regDrop j s` equals `regDrop (j + 1) s`. -/
@[simp] theorem pi₂_regDrop (j : Nat) (s : V) : π₂ (regDrop j s) = regDrop (j + 1) s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih (π₂ s)

/-- `regDrop k 0 = 0` for all `k`. -/
@[simp] theorem regDrop_zero_regs (k : Nat) : regDrop k (0 : V) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [regDrop, pi₂_zero] using ih

/-- Updating register `j < r` leaves `regDrop r s` unchanged. -/
theorem regDrop_regSet_of_lt {r j : Nat} (hj : j < r) (v s : V) :
    regDrop r (regSet j v s) = regDrop r s := by
  induction r generalizing j s with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => simp [regDrop, regSet]
    | succ j => simp [regDrop, regSet, ih (Nat.lt_of_succ_lt_succ hj)]

/-- When `regDrop r regs = 0`, `arenaV (r + 1) regs tail` appends a single blank cell to `arenaV r regs`. -/
theorem arenaV_append_zero {r : Nat} {regs : V} (htail : regDrop r regs = 0) (tail : V) :
    arenaV (r + 1) regs tail = arenaV r regs (0 ∷ tail) := by
  induction r generalizing regs with
  | zero =>
    simp only [regDrop] at htail; subst htail
    simp [arenaV, slotV, pi₁_zero]
  | succ r ih =>
    rw [arenaV]
    exact congrArg (slotV (π₁ regs)) (ih (by simpa [regDrop] using htail))

/-- Splitting `arenaV S regs tail` around register `j < S` (both before and after `regSet j v`). -/
theorem arenaV_split (S j : Nat) (hj : j < S) (regs tail : V) :
    arenaV S regs tail =
      arenaV j regs (slotV (regGet j regs) (arenaV (S - 1 - j) (regDrop (j + 1) regs) tail)) ∧
    ∀ v : V, arenaV S (regSet j v regs) tail =
      arenaV j regs (slotV v (arenaV (S - 1 - j) (regDrop (j + 1) regs) tail)) := by
  induction j generalizing S regs with
  | zero =>
    cases S with
    | zero => omega
    | succ m => simp [arenaV, regGet, regDrop, regSet]
  | succ j ih =>
    cases S with
    | zero => omega
    | succ m =>
      obtain ⟨h1, h2⟩ := ih m (Nat.lt_of_succ_lt_succ hj) (π₂ regs)
      have hsub : m - 1 - j = m - (j + 1) := by omega
      refine ⟨by simp [arenaV, regGet, regDrop, ← hsub, h1],
        fun v => by simp [arenaV, regSet, regDrop, ← hsub, h2 v]⟩

/-- Splitting `regSum S regs` into prefix `< j`, slot `j`, and suffix `> j`. -/
theorem regSum_split (S j : Nat) (hj : j < S) (regs : V) :
    regSum S regs = regSum j regs + regGet j regs + regSum (S - 1 - j) (regDrop (j + 1) regs) := by
  induction j generalizing S regs with
  | zero =>
    cases S with
    | zero => omega
    | succ m => simp [regSum, regGet, regDrop]
  | succ j ih =>
    cases S with
    | zero => omega
    | succ m =>
      have hsub : m - 1 - j = m - (j + 1) := by omega
      simp [regSum, regGet, regDrop, ← hsub, ih m (Nat.lt_of_succ_lt_succ hj) (π₂ regs), add_assoc]

/-- `returnSentinel` scans right across `u` copies of non-sentinel symbol `a ∈ {0, 2}` in `u` steps. -/
theorem returnSentinel_rep {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) {a : V} (ha : a = 0 ∨ a = 2) (u L ys : V) :
    run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L (repeatCons a u ys)) u =
      cfgV (base : V) (repeatCons a u L) ys := by
  have hb := h.loop (by decide)
  have hstep : ∀ L' r' : V,
      next ((Encodable.encode p : Nat) : V) (cfgV (base : V) L' (a ∷ r')) =
        cfgV (base : V) (a ∷ L') r' := fun L' r' => by
    rcases ha with rfl | rfl
    · simpa [cfgV, action] using branch3_stepV_0 hb L' r'
    · simpa [cfgV, action] using branch3_stepV_2 hb L' r'
  pi1_ind_gen u L
  case zero => simp
  case succ u ih =>
    rw [repeatCons_succ, run_succ_front, hstep, ih (a ∷ L), repeatCons_comm, ← repeatCons_succ]

/-- `returnSentinel` stops on the sentinel `1` in `1` step, exiting to `exits 0`. -/
theorem returnSentinel_done {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) (L R₀ : V) :
    run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L (1 ∷ R₀)) 1 =
      state (exits 0 : V) L 1 R₀ := by
  have hb := h.loop (by decide)
  exact run_one_of_next (by simpa [cfgV, action] using branch3_stepV_1 hb L R₀)

/-- Internal `V` execution of `skipSlot` across `slotV u rest` in `u + 1` steps. -/
theorem skipSlot_execV {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipSlot p base exits) (u rest R : V) :
    run ((Encodable.encode p : Nat) : V) (leftViewV (base : V) (slotV u rest) R) (u + 1) =
      leftViewV (exits 0 : V) rest (0 ∷ repeatCons 2 u R) := by
  have hb := h.loop (by decide)
  have htwos : ∀ R' : V,
      run ((Encodable.encode p : Nat) : V)
        (leftViewV (base : V) (repeatCons 2 u (0 ∷ rest)) R') u =
        leftViewV (base : V) (0 ∷ rest) (repeatCons 2 u R') := by
    pi1_ind u
    case zero => intro R'; simp
    case succ u ih =>
      intro R'
      have hs : next ((Encodable.encode p : Nat) : V)
          (leftViewV (base : V) (2 ∷ repeatCons 2 u (0 ∷ rest)) R') =
          leftViewV (base : V) (repeatCons 2 u (0 ∷ rest)) (2 ∷ R') := by
        simpa [leftViewV, action] using branch3_stepV_2 hb (repeatCons 2 u (0 ∷ rest)) R'
      rw [repeatCons_succ, run_succ_front, hs, ih (2 ∷ R'), repeatCons_comm, ← repeatCons_succ]
  rw [slotV, run_succ, htwos R]
  simpa [leftViewV, action] using branch3_stepV_0 hb rest (repeatCons 2 u R)

/-- Reversed right-tape stack accumulated by crossing `j` slots leftward via `repSeq j skipSlot`. -/
noncomputable def skipStack : Nat → V → V → V
  | 0, _, R => R
  | j + 1, regs, R => skipStack j (π₂ regs) (0 ∷ repeatCons 2 (π₁ regs) R)

/-- Internal `V` execution of `repSeq j skipSlot` across `j` register slots. -/
theorem rep_skipSlot_execV {p : PNP.BinaryMachine.Program} :
    ∀ (j : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq j skipSlot) p base exits) (regs rest R : V),
      run ((Encodable.encode p : Nat) : V)
        (leftViewV (entry (repSeq j skipSlot) base exits : V) (arenaV j regs rest) R)
        (regSum j regs + (j : V)) =
      leftViewV (exits 0 : V) rest (skipStack j regs R) := by
  intro j; induction j with
  | zero => intro _ _ _ _ _ _; simp [repSeq, regSum, arenaV, skipStack]
  | succ j ih =>
    intro base exits h regs rest R
    have hent : entry (repSeq (j + 1) skipSlot) base exits = base := by simp [repSeq, entry]
    have h1 := skipSlot_execV (h.seq_left (Or.inl (by decide))) (π₁ regs) (arenaV j (π₂ regs) rest) R
    have h2 := ih h.seq_right (π₂ regs) rest (0 ∷ repeatCons 2 (π₁ regs) R)
    have ht : regSum (j + 1) regs + ((j + 1 : Nat) : V) =
        (π₁ regs + 1) + (regSum j (π₂ regs) + (j : V)) := by simp [regSum]; oring
    rw [hent, ht, run_add, arenaV, h1]
    simpa [exits1_app, skipStack, Nat.add_assoc] using h2

/-- Single step of `returnSentinel` scanning across a blank (`0`) cell. -/
theorem returnSentinel_zero_step {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) (L R : V) :
    run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L (0 ∷ R)) 1 =
      cfgV (base : V) (0 ∷ L) R := by
  have hb := h.loop (by decide)
  exact run_one_of_next (by simpa [cfgV, action] using branch3_stepV_0 hb L R)

/-- `returnSentinel` scans back across `skipStack j regs R`, restoring `arenaV j regs` on the left tape. -/
theorem return_skipStack {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) :
    ∀ (j : Nat) (regs L R : V),
      run ((Encodable.encode p : Nat) : V)
        (cfgV (base : V) L (skipStack j regs R)) (regSum j regs + (j : V)) =
      cfgV (base : V) (arenaV j regs L) R := by
  intro j; induction j with
  | zero => intro _ _ _; simp [skipStack, regSum, arenaV]
  | succ j ih =>
    intro regs L R
    have h1 := ih (π₂ regs) L (0 ∷ repeatCons 2 (π₁ regs) R)
    have h2 := returnSentinel_zero_step h (arenaV j (π₂ regs) L) (repeatCons 2 (π₁ regs) R)
    have h3 := returnSentinel_rep h (Or.inr rfl) (π₁ regs) (0 ∷ arenaV j (π₂ regs) L) R
    have ht : regSum (j + 1) regs + ((j + 1 : Nat) : V) =
        (regSum j (π₂ regs) + (j : V)) + 1 + π₁ regs := by simp [regSum]; oring
    rw [skipStack, ht, run_add, run_add, h1, h2, h3]; rfl

/-- Internal `V` execution of `growSlot` incrementing `slotV u rest` in `u + 2` steps. -/
theorem growSlot_execV {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed growSlot p base exits) (u rest R : V) :
    run ((Encodable.encode p : Nat) : V) (leftViewV (base : V) (slotV u rest) R) (u + 1 + 1) =
      leftViewV (exits 0 : V) rest (repeatCons 2 (u + 1) R) := by
  have hl := (h.seq_left (Or.inl (by decide))).loop (by decide)
  have hr := h.seq_right
  have htwos : ∀ R' : V,
      run ((Encodable.encode p : Nat) : V)
        (leftViewV (base : V) (repeatCons 2 u (0 ∷ rest)) R') u =
        leftViewV (base : V) (0 ∷ rest) (repeatCons 2 u R') := by
    pi1_ind u
    case zero => intro R'; simp
    case succ u ih =>
      intro R'
      have hs : next ((Encodable.encode p : Nat) : V)
          (leftViewV (base : V) (2 ∷ repeatCons 2 u (0 ∷ rest)) R') =
          leftViewV (base : V) (repeatCons 2 u (0 ∷ rest)) (2 ∷ R') := by
        simpa [leftViewV, action] using branch3_stepV_2 hl (repeatCons 2 u (0 ∷ rest)) R'
      rw [repeatCons_succ, run_succ_front, hs, ih (2 ∷ R'), repeatCons_comm, ← repeatCons_succ]
  have hs0 : next ((Encodable.encode p : Nat) : V)
      (leftViewV (base : V) (0 ∷ rest) (repeatCons 2 u R)) =
      state ((base + 1 : Nat) : V) rest 2 (repeatCons 2 u R) := by
    simpa [leftViewV, entry, action] using branch3_stepV_0 hl rest (repeatCons 2 u R)
  have hs1 : next ((Encodable.encode p : Nat) : V)
      (state ((base + 1 : Nat) : V) rest 2 (repeatCons 2 u R)) =
      leftViewV (exits 0 : V) rest (repeatCons 2 (u + 1) R) := by
    simpa [leftViewV, action] using atom_stepV hr rest 2 (repeatCons 2 u R) (by norm_num)
  rw [slotV, run_succ, run_succ, htwos R, hs0, hs1]

/-- Internal `V` execution of `wipeSlot` blanking `slotV u rest` in `2 * u + 1` steps. -/
theorem wipeSlot_execV {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed wipeSlot p base exits) (u rest R : V) :
    run ((Encodable.encode p : Nat) : V) (leftViewV (base : V) (slotV u rest) R) (2 * u + 1) =
      leftViewV (exits 0 : V) rest (repeatCons 0 (u + 1) R) := by
  have hbody := h.loop (by decide)
  obtain ⟨hb, _, hc1⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  pi1_ind_gen u R
  case zero =>
    have hr1 : repeatCons (0 : V) 1 R = 0 ∷ R := by simpa using repeatCons_succ (0 : V) 0 R
    simpa [slotV, leftViewV, entry, Block.retarget, action, hr1] using
      run_one_of_next (branch3_stepV_0 hb rest R)
  case succ u ih =>
    have hs1 : run ((Encodable.encode p : Nat) : V)
        (leftViewV (base : V) (2 ∷ slotV u rest) R) 1 =
        state ((base + 1 : Nat) : V) (slotV u rest) 0 R :=
      run_one_of_next (by simpa [leftViewV, entry, action] using branch3_stepV_2 hb (slotV u rest) R)
    have hs2 : run ((Encodable.encode p : Nat) : V)
        (state ((base + 1 : Nat) : V) (slotV u rest) 0 R) 1 =
        leftViewV (base : V) (slotV u rest) (0 ∷ R) := by
      have hst := atom_stepV (V := V) hc1.retarget (slotV u rest) 0 R (by norm_num)
      exact run_one_of_next (by simpa [leftViewV, entry, action] using hst)
    have ht : 1 + (1 + (2 * u + 1)) = 2 * (u + 1) + 1 := by oring
    have hslot : slotV (u + 1) rest = 2 ∷ slotV u rest := by simp [slotV]
    have hfull := run_comp hs1 (run_comp hs2 (ih (0 ∷ R)))
    rw [← hslot, ht, repeatCons_comm, ← repeatCons_succ] at hfull
    exact hfull

/-- Internal `V` execution of `repSeq S wipeSlot` blanking `S` register slots. -/
theorem rep_wipeSlot_execV {p : PNP.BinaryMachine.Program} :
    ∀ (S : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq S wipeSlot) p base exits) (regs rest R : V),
      run ((Encodable.encode p : Nat) : V)
        (leftViewV (entry (repSeq S wipeSlot) base exits : V) (arenaV S regs rest) R)
        (2 * regSum S regs + (S : V)) =
      leftViewV (exits 0 : V) rest (repeatCons 0 (regSum S regs + (S : V)) R) := by
  intro S; induction S with
  | zero => intro _ _ _ _ _ _; simp [repSeq, regSum, arenaV]
  | succ S ih =>
    intro base exits h regs rest R
    have hent : entry (repSeq (S + 1) wipeSlot) base exits = base := by simp [repSeq, entry]
    have h1 := wipeSlot_execV (h.seq_left (Or.inl (by decide))) (π₁ regs) (arenaV S (π₂ regs) rest) R
    have h2 := ih h.seq_right (π₂ regs) rest (repeatCons 0 (π₁ regs + 1) R)
    simp only [exits1_app] at h1
    have ht : (2 * π₁ regs + 1) + (2 * regSum S (π₂ regs) + (S : V)) =
        2 * regSum (S + 1) regs + ((S + 1 : Nat) : V) := by simp [regSum]; oring
    have hcnt : (regSum S (π₂ regs) + (S : V)) + (π₁ regs + 1) =
        regSum (S + 1) regs + ((S + 1 : Nat) : V) := by simp [regSum]; oring
    rw [hent, arenaV]
    have hf := run_comp h1 h2
    rwa [← repeatCons_add, hcnt, ht] at hf

private theorem entry_repSeq_of_pos {k : Nat} (n : Nat) (B : Block 1) (C : Block k)
    (hC : 0 < C.len) (b : Nat) (ex : Fin k → Nat) :
    entry (repSeq n B) b (exits1 (entry C (b + (repSeq n B).len) ex)) = b := by
  rw [entry]; split <;> rename_i he
  · rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one), exits1_app, entry_of_pos hC, he, Nat.add_zero]
  · rfl

/-- Internal `V` execution of `wipeArena S` clearing all `S` slots and the sentinel into blanks. -/
theorem wipeArena_execV {p : PNP.BinaryMachine.Program} {S base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (wipeArena S) p base exits) (regs B R₀ : V) :
    run ((Encodable.encode p : Nat) : V)
      (state (base : V) (arenaV S regs (blanksV B)) 1 R₀)
      (3 * regSum S regs + 2 * (S : V) + 4) =
    state (exits 0 : V) (blanksV (regSum S regs + (S : V) + 1 + (B - 1))) 0 R₀ := by
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hw := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have hret := hr2.seq_left (Or.inl (by decide))
  have ha3 := hr2.seq_right
  have hs1 : run ((Encodable.encode p : Nat) : V)
      (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) 1 =
      leftViewV ((base + 1 : Nat) : V) (arenaV S regs (blanksV B)) (1 ∷ R₀) := by
    have hst := atom_stepV (V := V) ha1 (arenaV S regs (blanksV B)) 1 R₀ (by norm_num)
    exact run_one_of_next (by simpa [leftViewV, entry, action] using hst)
  have hsw := rep_wipeSlot_execV S hw regs (blanksV B) (1 ∷ R₀)
  rw [entry_repSeq_of_pos _ _ _ (by simp)] at hsw
  simp only [Block.atom_len, exits1_app,
    entry_of_pos (by simp : 0 < (returnSentinel.seq (Block.atom 3)).len), leftViewV_blanks] at hsw
  let M := regSum S regs + (S : V)
  have hcfg_eq : state ((base + 1 + (repSeq S wipeSlot).len : Nat) : V) (blanksV (B - 1)) 0
      (repeatCons 0 M (1 ∷ R₀)) =
      cfgV ((base + 1 + (repSeq S wipeSlot).len : Nat) : V) (blanksV (B - 1))
        (repeatCons 0 (M + 1) (1 ∷ R₀)) := by simp [cfgV]
  rw [hcfg_eq] at hsw
  have hs_ret1 := returnSentinel_rep hret (Or.inl rfl) (M + 1) (blanksV (B - 1)) (1 ∷ R₀)
  have hs_ret2 := returnSentinel_done hret (repeatCons 0 (M + 1) (blanksV (B - 1))) R₀
  simp only [Block.atom_len, exits1_app,
    entry_of_pos (by simp : 0 < (Block.atom 3).len)] at hs_ret1 hs_ret2
  have hs3 : run ((Encodable.encode p : Nat) : V)
      (state ((base + 1 + (repSeq S wipeSlot).len + 1 : Nat) : V)
        (blanksV (M + 1 + (B - 1))) 1 R₀) 1 =
      state (exits 0 : V) (blanksV (M + 1 + (B - 1))) 0 R₀ := by
    have hst := atom_stepV (V := V) ha3 (blanksV (M + 1 + (B - 1))) 1 R₀ (by norm_num)
    exact run_one_of_next (by simpa [returnSentinel_len, action] using hst)
  have hbl : repeatCons 0 (M + 1) (blanksV (B - 1)) = blanksV (M + 1 + (B - 1)) := by
    simp [blanksV, repeatCons_add]
  rw [hbl] at hs_ret1 hs_ret2
  have hfull := run_comp hs1 (run_comp hsw (run_comp hs_ret1 (run_comp hs_ret2 hs3)))
  have ht : 1 + ((2 * regSum S regs + (S : V)) + ((M + 1) + (1 + 1))) =
      3 * regSum S regs + 2 * (S : V) + 4 := by dsimp only [M]; oring
  rwa [ht] at hfull

/-- Internal `V` step-bounded execution of `shiftSlotLeft` on a single slot `u`. -/
theorem shiftSlotLeft_execV {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotLeft p base exits) (u rest R : V) :
    ∃ t : V, 1 ≤ t ∧ t ≤ u + 4 ∧
      run ((Encodable.encode p : Nat) : V) (leftViewV (base : V) (slotV u rest) R) t =
        leftViewV (exits 0 : V) rest (repeatCons 2 u (0 ∷ R)) := by
  obtain ⟨hb, _, hc1⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  rcases zero_or_succ u with rfl | ⟨k, rfl⟩
  · refine ⟨1, le_refl 1, by simp, ?_⟩
    simpa [slotV, leftViewV, entry, action] using run_one_of_next (branch3_stepV_0 hb rest R)
  · have hs1 : run ((Encodable.encode p : Nat) : V)
        (leftViewV (base : V) (2 ∷ slotV k rest) R) 1 =
        state ((base + 1 : Nat) : V) (slotV k rest) 0 R :=
      run_one_of_next (by simpa [leftViewV, entry, action] using branch3_stepV_2 hb (slotV k rest) R)
    have hs2 : run ((Encodable.encode p : Nat) : V)
        (state ((base + 1 : Nat) : V) (slotV k rest) 0 R) 1 =
        leftViewV ((base + 2 : Nat) : V) (slotV k rest) (0 ∷ R) := by
      have hst := atom_stepV (V := V) (hc1.seq_left (Or.inl (by decide))) (slotV k rest) 0 R (by norm_num)
      exact run_one_of_next (by simpa [leftViewV, entry, Nat.add_assoc, action] using hst)
    have hs3 : run ((Encodable.encode p : Nat) : V)
        (leftViewV ((base + 2 : Nat) : V) (slotV k rest) (0 ∷ R)) (k + 1 + 1) =
        leftViewV (exits 0 : V) rest (repeatCons 2 (k + 1) (0 ∷ R)) := by
      simpa [Block.branch3_len, Block.nop_len, Block.atom_len, Nat.add_assoc] using
        growSlot_execV hc1.seq_right k rest (0 ∷ R)
    have hslot : slotV (k + 1) rest = 2 ∷ slotV k rest := by simp [slotV]
    refine ⟨1 + (1 + (k + 1 + 1)), by simp, ?_, hslot ▸ run_comp hs1 (run_comp hs2 hs3)⟩
    calc (1 : V) + (1 + (k + 1 + 1)) = k + 4 := by oring
      _ ≤ k + 1 + 4 := by simp [add_right_comm k 1 4]

/-- Right-tape stack produced by shifting `m` register slots left by one cell. -/
noncomputable def shiftedStack : Nat → V → V → V
  | 0, _, R => R
  | m + 1, regs, R => shiftedStack m (π₂ regs) (repeatCons 2 (π₁ regs) (0 ∷ R))

/-- Internal `V` step-bounded execution of `repSeq m shiftSlotLeft` across `m` slots. -/
theorem rep_shiftSlotLeft_execV {p : PNP.BinaryMachine.Program} :
    ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq m shiftSlotLeft) p base exits) (regs rest R : V),
      ∃ t : V, t ≤ regSum m regs + 4 * (m : V) ∧
        run ((Encodable.encode p : Nat) : V)
          (leftViewV (entry (repSeq m shiftSlotLeft) base exits : V) (arenaV m regs rest) R) t =
        leftViewV (exits 0 : V) rest (shiftedStack m regs R) := by
  intro m; induction m with
  | zero => intro _ _ _ _ _ _; exact ⟨0, by simp [regSum], by simp [repSeq, arenaV, shiftedStack]⟩
  | succ m ih =>
    intro base exits h regs rest R
    have hent : entry (repSeq (m + 1) shiftSlotLeft) base exits = base := by simp [repSeq, entry]
    obtain ⟨t1, _, ht1, h1⟩ := shiftSlotLeft_execV (h.seq_left (Or.inl (by decide))) (π₁ regs) (arenaV m (π₂ regs) rest) R
    obtain ⟨t2, ht2, h2⟩ := ih h.seq_right (π₂ regs) rest (repeatCons 2 (π₁ regs) (0 ∷ R))
    refine ⟨t1 + t2, ?_, ?_⟩
    · calc t1 + t2 ≤ (π₁ regs + 4) + (regSum m (π₂ regs) + 4 * (m : V)) := add_le_add ht1 ht2
        _ = regSum (m + 1) regs + 4 * ((m + 1 : Nat) : V) := by simp [regSum]; oring
    · rw [hent, run_add, arenaV, h1]
      simpa [exits1_app, shiftedStack, Nat.add_assoc] using h2

/-- `returnSentinel` scans back across `shiftedStack m regs`, reassembling the shifted arena. -/
theorem return_shiftedStack {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed returnSentinel p base exits) :
    ∀ (m : Nat) (regs L R : V),
      run ((Encodable.encode p : Nat) : V)
        (cfgV (base : V) L (0 ∷ shiftedStack m regs R)) (regSum m regs + (m : V) + 1) =
      cfgV (base : V) (0 ∷ arenaV m regs L) R := by
  intro m; induction m with
  | zero => intro _ L R; simpa [shiftedStack, regSum, arenaV] using returnSentinel_zero_step h L R
  | succ m ih =>
    intro regs L R
    have h1 := ih (π₂ regs) L (repeatCons 2 (π₁ regs) (0 ∷ R))
    have h2 := returnSentinel_rep h (Or.inr rfl) (π₁ regs) (0 ∷ arenaV m (π₂ regs) L) (0 ∷ R)
    have h3 := returnSentinel_zero_step h (arenaV (m + 1) regs L) R
    have ht : regSum (m + 1) regs + ((m + 1 : Nat) : V) + 1 =
        (regSum m (π₂ regs) + (m : V) + 1) + π₁ regs + 1 := by simp [regSum]; oring
    rw [shiftedStack, ht, run_add, run_add, h1, h2]
    exact h3

/-- Internal `V` step-bounded execution of `incSlot S j` incrementing register `j < S`. -/
theorem incSlot_execV {p : PNP.BinaryMachine.Program} {S j base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (incSlot S j) p base exits) (hj : j < S) (regs B R₀ : V) :
    ∃ t : V, 1 ≤ t ∧ t ≤ 2 * regSum S regs + 5 * (S : V) + 5 ∧
      run ((Encodable.encode p : Nat) : V)
        (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) t =
      state (exits 0 : V) (arenaV S (regSet j (regGet j regs + 1) regs) (blanksV (B - 1))) 1 R₀ := by
  obtain ⟨hsplit, hset⟩ := arenaV_split S j hj regs (blanksV B)
  obtain ⟨_, hset'⟩ := arenaV_split S j hj regs (blanksV (B - 1))
  have hsum := regSum_split S j hj regs
  let m := S - 1 - j
  let post := regDrop (j + 1) regs
  let u := regGet j regs
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsk := hr1.seq_left (Or.inl (by decide))
  have hr2 := hr1.seq_right
  have hgr := hr2.seq_left (Or.inl (by decide))
  have hr3 := hr2.seq_right
  have hsh := hr3.seq_left (Or.inl (by decide))
  have hret := hr3.seq_right
  have hs1 : run ((Encodable.encode p : Nat) : V)
      (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) 1 =
      leftViewV ((base + 1 : Nat) : V)
        (arenaV j regs (slotV u (arenaV m post (blanksV B)))) (1 ∷ R₀) := by
    rw [hsplit]
    have hst := atom_stepV (V := V) ha1 (arenaV j regs (slotV u (arenaV m post (blanksV B))))
      1 R₀ (by norm_num)
    exact run_one_of_next (by simpa [leftViewV, entry, action] using hst)
  have hs2 := rep_skipSlot_execV j hsk regs (slotV u (arenaV m post (blanksV B))) (1 ∷ R₀)
  rw [entry_repSeq_of_pos _ _ _ (by simp)] at hs2
  simp only [Block.atom_len, exits1_app, entry_of_pos
    (by simp : 0 < (growSlot.seq ((repSeq (S - 1 - j) shiftSlotLeft).seq returnSentinel)).len)] at hs2
  have hs3 := growSlot_execV hgr u (arenaV m post (blanksV B)) (skipStack j regs (1 ∷ R₀))
  simp only [Block.atom_len, exits1_app, entry_seq] at hs3
  obtain ⟨tsh, htsh, hs4⟩ := rep_shiftSlotLeft_execV m hsh post (blanksV B)
    (repeatCons 2 (u + 1) (skipStack j regs (1 ∷ R₀)))
  simp only [Block.atom_len, exits1_app, entry_of_pos (by simp : 0 < returnSentinel.len),
    leftViewV_blanks] at hs4
  let bRet := base + 1 + (repSeq j skipSlot).len + growSlot.len + (repSeq m shiftSlotLeft).len
  have hcfg4 : state (bRet : V) (blanksV (B - 1)) 0
      (shiftedStack m post (repeatCons 2 (u + 1) (skipStack j regs (1 ∷ R₀)))) =
      cfgV (bRet : V) (blanksV (B - 1))
        (0 ∷ shiftedStack m post (repeatCons 2 (u + 1) (skipStack j regs (1 ∷ R₀)))) := by simp [cfgV]
  change _ = state (bRet : V) _ _ _ at hs4
  rw [hcfg4] at hs4
  have hs5a := return_shiftedStack hret m post (blanksV (B - 1))
    (repeatCons 2 (u + 1) (skipStack j regs (1 ∷ R₀)))
  have hs5b := returnSentinel_rep hret (Or.inr rfl) (u + 1)
    (0 ∷ arenaV m post (blanksV (B - 1))) (skipStack j regs (1 ∷ R₀))
  have hs5c := return_skipStack hret j regs
    (slotV (u + 1) (arenaV m post (blanksV (B - 1)))) (1 ∷ R₀)
  have hs5d := returnSentinel_done hret
    (arenaV j regs (slotV (u + 1) (arenaV m post (blanksV (B - 1))))) R₀
  simp only [Block.atom_len] at hs5a hs5b hs5c hs5d
  change run _ (cfgV (bRet : V) _ _) _ = _ at hs5a
  change run _ (cfgV (bRet : V) _ _) _ = _ at hs5b
  change run _ (cfgV (bRet : V) _ _) _ = _ at hs5c
  change run _ (cfgV (bRet : V) _ _) _ = _ at hs5d
  have hs5bc : run ((Encodable.encode p : Nat) : V)
      (cfgV (bRet : V) (0 ∷ arenaV m post (blanksV (B - 1)))
        (repeatCons 2 (u + 1) (skipStack j regs (1 ∷ R₀))))
      ((u + 1) + (regSum j regs + (j : V))) =
      cfgV (bRet : V) (arenaV j regs (slotV (u + 1) (arenaV m post (blanksV (B - 1))))) (1 ∷ R₀) :=
    run_comp hs5b hs5c
  have hfull := run_comp hs1 (run_comp hs2 (run_comp hs3 (run_comp hs4
    (run_comp hs5a (run_comp hs5bc hs5d)))))
  rw [← hset' (u + 1)] at hfull
  refine ⟨_, by simp [← add_assoc], ?_, hfull⟩
  have hjm : 2 * (j : V) + 5 * (m : V) + 1 ≤ 5 * (S : V) := by
    exact_mod_cast (show 2 * j + 5 * m + 1 ≤ 5 * S by dsimp only [m]; omega)
  calc 1 + ((regSum j regs + (j : V)) + ((u + 1 + 1) + (tsh +
          ((regSum m post + (m : V) + 1) + (((u + 1) + (regSum j regs + (j : V))) + 1)))))
      ≤ 1 + ((regSum j regs + (j : V)) + ((u + 1 + 1) + ((regSum m post + 4 * (m : V)) +
          ((regSum m post + (m : V) + 1) + (((u + 1) + (regSum j regs + (j : V))) + 1))))) :=
        add_le_add (le_refl _) (add_le_add (le_refl _) (add_le_add (le_refl _)
          (add_le_add htsh (le_refl _))))
    _ = 2 * (regSum j regs + u + regSum m post) + (2 * (j : V) + 5 * (m : V) + 1) + 5 := by oring
    _ ≤ 2 * regSum S regs + 5 * (S : V) + 5 := by
        rw [hsum]
        exact add_le_add (add_le_add (le_refl _) hjm) (le_refl _)

private theorem Installed.seq_mk {k : Nat} {B₁ : Block 1} {B₂ : Block k}
    {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h1 : Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)))
    (h2 : Installed B₂ p (base + B₁.len) exits) :
    Installed (B₁.seq B₂) p base exits := by
  refine ⟨h2.1, by have := h2.2.1; simp [Block.seq]; omega, fun j hj => ?_⟩
  simp only [Block.seq] at hj ⊢
  by_cases hj1 : j < B₁.len
  · rw [h1.2.2 j hj1, List.getElem?_append_left (by rw [B₁.rows_length]; exact hj1)]
  · have hr := h2.2.2 (j - B₁.len) (by omega)
    rw [show base + j = base + B₁.len + (j - B₁.len) by omega, hr,
      List.getElem?_append_right (by rw [B₁.rows_length]; omega)]
    simp [B₁.rows_length]

private theorem const_fin1_eq_exits1 (n : Nat) : (fun _ : Fin 1 => n) = exits1 n :=
  funext fun ⟨i, hi⟩ => by have : i = 0 := Nat.lt_one_iff.mp hi; subst this; rfl

private theorem Installed.repSeq_snoc {B : Block 1} (hB : 0 < B.len) :
    ∀ (m : Nat) {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat},
      Installed (repSeq (m + 1) B) p base exits →
      Installed (repSeq m B) p base (exits1 (base + m * B.len)) ∧
      Installed B p (base + m * B.len) exits := by
  intro m; induction m with
  | zero =>
    intro p base exits h
    have hb := h.seq_left (Or.inl (by decide))
    have hex : exits1 (entry (repSeq 0 B) (base + B.len) exits) = exits := by
      funext ⟨i, hi⟩; have : i = 0 := Nat.lt_one_iff.mp hi; subst this; rfl
    rw [hex] at hb
    refine ⟨⟨fun _ => by simp only [exits1, Nat.zero_mul, Nat.add_zero]; have := hb.2.1; omega,
      by have := hb.2.1; simp [repSeq]; omega,
      fun _ hj => by simp [repSeq] at hj⟩, by simpa using hb⟩
  | succ m ih =>
    intro p base exits h
    have h1 := h.seq_left (Or.inl (by decide))
    have hm_pos : 0 < (repSeq (m + 1) B).len := by simp [Nat.succ_mul]; omega
    rw [entry_of_pos hm_pos] at h1
    obtain ⟨hm1, hm2⟩ := ih h.seq_right
    have hadd : base + B.len + m * B.len = base + (m + 1) * B.len := by rw [Nat.succ_mul]; omega
    rw [hadd] at hm1 hm2
    have hent : entry (repSeq m B) (base + B.len) (exits1 (base + (m + 1) * B.len)) = base + B.len := by
      cases m with
      | zero => simp [repSeq, entry]
      | succ m' => exact entry_of_pos (by simp [Nat.succ_mul]; omega) _ _
    exact ⟨Installed.seq_mk (hent.symm ▸ h1) hm1, hm2⟩

/-- Reversed-slot arena helper used when shifting slots right during `decSlot`. -/
noncomputable def revArenaV : Nat → V → V → V
  | 0, _, tail => tail
  | m + 1, regs, tail => revArenaV m (π₂ regs) (slotV (π₁ regs) tail)

/-- Relationship `skipStack m regs (0 ∷ R) = 0 ∷ revArenaV m regs R`. -/
theorem skipStack_zero_cons (m : Nat) (regs R : V) :
    skipStack m regs (0 ∷ R) = 0 ∷ revArenaV m regs R := by
  induction m generalizing regs R with
  | zero => rfl
  | succ m ih => exact ih (π₂ regs) (slotV (π₁ regs) R)

/-- Internal `V` step-bounded execution of `shiftSlotRight` on a single slot `w`. -/
theorem shiftSlotRight_execV {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotRight p base exits) (w L r0 rt : V) :
    ∃ t : V, 1 ≤ t ∧ t ≤ w + 4 ∧
      run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L (slotV w (r0 ∷ rt))) t =
        cfgV (exits 0 : V) (slotV w L) (r0 ∷ rt) := by
  obtain ⟨hb, _, hc1⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  rcases zero_or_succ w with rfl | ⟨d, rfl⟩
  · refine ⟨1, le_refl 1, by simp, ?_⟩
    simpa [slotV, cfgV, entry, action] using run_one_of_next (branch3_stepV_0 hb L (r0 ∷ rt))
  · have ha2 := hc1.seq_left (Or.inl (by decide))
    have hrest := hc1.seq_right
    have hl := (hrest.seq_left (Or.inl (by decide))).loop (by decide)
    have haEnd := hrest.seq_right
    have hs1 : run ((Encodable.encode p : Nat) : V)
        (cfgV (base : V) L (2 ∷ slotV d (r0 ∷ rt))) 1 =
        state ((base + 1 : Nat) : V) L 0 (slotV d (r0 ∷ rt)) :=
      run_one_of_next (by simpa [cfgV, entry, action] using branch3_stepV_2 hb L (slotV d (r0 ∷ rt)))
    have hs2 : run ((Encodable.encode p : Nat) : V)
        (state ((base + 1 : Nat) : V) L 0 (slotV d (r0 ∷ rt))) 1 =
        cfgV ((base + 2 : Nat) : V) (0 ∷ L) (slotV d (r0 ∷ rt)) := by
      have hst := atom_stepV (V := V) ha2 L 0 (slotV d (r0 ∷ rt)) (by norm_num)
      exact run_one_of_next (by simpa [cfgV, entry, Nat.add_assoc, action] using hst)
    have hscan : ∀ L' : V,
        run ((Encodable.encode p : Nat) : V)
          (cfgV ((base + 2 : Nat) : V) L' (repeatCons 2 d (0 ∷ r0 ∷ rt))) d =
        cfgV ((base + 2 : Nat) : V) (repeatCons 2 d L') (0 ∷ r0 ∷ rt) := by
      clear hs1 hs2
      pi1_ind d
      case zero => intro L'; simp
      case succ d ih =>
        intro L'
        have hs : next ((Encodable.encode p : Nat) : V)
            (cfgV ((base + 2 : Nat) : V) L' (2 ∷ repeatCons 2 d (0 ∷ r0 ∷ rt))) =
            cfgV ((base + 2 : Nat) : V) (2 ∷ L') (repeatCons 2 d (0 ∷ r0 ∷ rt)) := by
          simpa [cfgV, Block.branch3_len, Block.nop_len, Block.atom_len, Nat.add_assoc, action] using
            branch3_stepV_2 hl L' (repeatCons 2 d (0 ∷ r0 ∷ rt))
        rw [repeatCons_succ, run_succ_front, hs, ih (2 ∷ L'), repeatCons_comm, ← repeatCons_succ]
    have hs3a := hscan (0 ∷ L)
    have hs3b : run ((Encodable.encode p : Nat) : V)
        (cfgV ((base + 2 : Nat) : V) (repeatCons 2 d (0 ∷ L)) (0 ∷ r0 ∷ rt)) 1 =
        state ((base + 3 : Nat) : V) (repeatCons 2 d (0 ∷ L)) 2 (r0 ∷ rt) := by
      have hst := branch3_stepV_0 (V := V) hl (repeatCons 2 d (0 ∷ L)) (r0 ∷ rt)
      exact run_one_of_next (by
        simpa [cfgV, entry, Block.branch3_len, Block.nop_len, Block.atom_len, Nat.add_assoc, action] using hst)
    have hs4 : run ((Encodable.encode p : Nat) : V)
        (state ((base + 3 : Nat) : V) (repeatCons 2 d (0 ∷ L)) 2 (r0 ∷ rt)) 1 =
        cfgV (exits 0 : V) (slotV (d + 1) L) (r0 ∷ rt) := by
      have hst := atom_stepV (V := V) haEnd (repeatCons 2 d (0 ∷ L)) 2 (r0 ∷ rt) (by norm_num)
      exact run_one_of_next (by
        simpa [cfgV, slotV, Block.branch3_len, Block.nop_len, Block.atom_len,
          Block.loop_len, Nat.add_assoc, action] using hst)
    have hslot : slotV (d + 1) (r0 ∷ rt) = 2 ∷ slotV d (r0 ∷ rt) := by simp [slotV]
    have hfull := run_comp hs1 (run_comp hs2 (run_comp hs3a (run_comp hs3b hs4)))
    refine ⟨_, by simp [← add_assoc], ?_, hslot ▸ hfull⟩
    calc (1 : V) + (1 + (d + (1 + 1))) = d + 4 := by oring
      _ ≤ d + 1 + 4 := by simp [add_right_comm d 1 4]

private theorem slotV_nonempty (w ys : V) : slotV w ys = fstIdx (slotV w ys) ∷ sndIdx (slotV w ys) := by
  rcases zero_or_succ w with rfl | ⟨w, rfl⟩ <;> simp [slotV]

/-- Internal `V` step-bounded execution of `repSeq m shiftSlotRight` across `revArenaV m regs`. -/
theorem rep_shiftSlotRight_revArenaV {p : PNP.BinaryMachine.Program} :
    ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq m shiftSlotRight) p base exits) (regs L r0 rt : V),
      ∃ t : V, t ≤ regSum m regs + 4 * (m : V) ∧
        run ((Encodable.encode p : Nat) : V)
          (cfgV (entry (repSeq m shiftSlotRight) base exits : V) L (revArenaV m regs (r0 ∷ rt))) t =
        cfgV (exits 0 : V) (arenaV m regs L) (r0 ∷ rt) := by
  intro m; induction m with
  | zero => intro _ _ _ _ _ _ _; exact ⟨0, by simp [regSum], by simp [repSeq, revArenaV, arenaV]⟩
  | succ m ih =>
    intro base exits h regs L r0 rt
    have hent : entry (repSeq (m + 1) shiftSlotRight) base exits = base := by simp [repSeq, entry]
    obtain ⟨hm1, hm2⟩ := Installed.repSeq_snoc (by decide : 0 < shiftSlotRight.len) m h
    let s1 := slotV (π₁ regs) (r0 ∷ rt)
    obtain ⟨t1, ht1, h1⟩ := ih hm1 (π₂ regs) L (fstIdx s1) (sndIdx s1)
    rw [← slotV_nonempty (π₁ regs) (r0 ∷ rt)] at h1
    have hent_m : entry (repSeq m shiftSlotRight) base (exits1 (base + m * shiftSlotRight.len)) = base := by
      cases m with
      | zero => simp [repSeq, entry]
      | succ m' => exact entry_of_pos (by simp [Nat.succ_mul]) _ _
    rw [hent_m] at h1; simp only [exits1_app] at h1
    obtain ⟨t2, _, ht2, h2⟩ := shiftSlotRight_execV hm2 (π₁ regs) (arenaV m (π₂ regs) L) r0 rt
    refine ⟨t1 + t2, ?_, ?_⟩
    · calc t1 + t2 ≤ (regSum m (π₂ regs) + 4 * (m : V)) + (π₁ regs + 4) := add_le_add ht1 ht2
        _ = regSum (m + 1) regs + 4 * ((m + 1 : Nat) : V) := by simp [regSum]; oring
    · rw [hent, revArenaV]
      exact run_comp h1 h2

/-- Internal `V` step-bounded execution of `decSlot S j` on the zero branch (`regGet j regs = 0`). -/
theorem decSlot_execV_zero {p : PNP.BinaryMachine.Program} {S j base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (decSlot S j) p base exits) (hj : j < S) {regs : V}
    (hz : regGet j regs = 0) (B R₀ : V) :
    ∃ t : V, 1 ≤ t ∧ t ≤ 2 * regSum S regs + 5 * (S : V) + 6 ∧
      run ((Encodable.encode p : Nat) : V)
        (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) t =
      state (exits 0 : V) (arenaV S regs (blanksV B)) 1 R₀ := by
  obtain ⟨hsplit, _⟩ := arenaV_split S j hj regs (blanksV B)
  have hsum := regSum_split S j hj regs
  rw [hz] at hsplit hsum
  let postArena := arenaV (S - 1 - j) (regDrop (j + 1) regs) (blanksV B)
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsk := hr1.seq_left (Or.inl (by decide))
  obtain ⟨hb, hc0, _⟩ := hr1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hs1 : run ((Encodable.encode p : Nat) : V)
      (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) 1 =
      leftViewV ((base + 1 : Nat) : V) (arenaV j regs (0 ∷ postArena)) (1 ∷ R₀) := by
    rw [hsplit]
    have hst := atom_stepV (V := V) ha1 (arenaV j regs (0 ∷ postArena)) 1 R₀ (by norm_num)
    exact run_one_of_next (by simpa [slotV, leftViewV, entry, action] using hst)
  have hs2 := rep_skipSlot_execV j hsk regs (0 ∷ postArena) (1 ∷ R₀)
  rw [entry_repSeq_of_pos _ _ _ (by simp)] at hs2
  let bBr := base + 1 + (repSeq j skipSlot).len
  have hbr_pos : 0 < ((Block.branch3 (0, 2) (0, 2) (1, 1)).seq2
      (returnSentinel.retarget (fun _ => (0 : Fin 2)))
      ((decPosTail S j).retarget (fun _ => (1 : Fin 2)))).len := by simp
  simp only [Block.atom_len, exits1_app, entry_of_pos hbr_pos, leftViewV_cons] at hs2
  change _ = state (bBr : V) postArena 0 (skipStack j regs (1 ∷ R₀)) at hs2
  let bRet := bBr + 1
  have hs3 : run ((Encodable.encode p : Nat) : V)
      (state (bBr : V) postArena 0 (skipStack j regs (1 ∷ R₀))) 1 =
      cfgV (bRet : V) (0 ∷ postArena) (skipStack j regs (1 ∷ R₀)) := by
    have hst := branch3_stepV_0 (V := V) hb postArena (skipStack j regs (1 ∷ R₀))
    exact run_one_of_next (by simpa [cfgV, bRet, bBr, entry, Block.retarget, action] using hst)
  have hs4a := return_skipStack hc0.retarget j regs (0 ∷ postArena) (1 ∷ R₀)
  have hs4b := returnSentinel_done hc0.retarget (arenaV j regs (0 ∷ postArena)) R₀
  simp only [Block.atom_len, Block.branch3_len] at hs4a hs4b
  change run _ (cfgV (bRet : V) _ _) _ = _ at hs4a
  change run _ (cfgV (bRet : V) _ _) _ = _ at hs4b
  have hfull := run_comp hs1 (run_comp hs2 (run_comp hs3 (run_comp hs4a hs4b)))
  have hfin : arenaV j regs (0 ∷ postArena) = arenaV S regs (blanksV B) := by
    rw [hsplit]; dsimp only [postArena]; simp [slotV]
  rw [hfin] at hfull
  refine ⟨_, by simp [← add_assoc], ?_, hfull⟩
  have hjS : 2 * (j : V) ≤ 5 * (S : V) := by exact_mod_cast (show 2 * j ≤ 5 * S by omega)
  have hreg_le : regSum j regs ≤ regSum S regs := by rw [hsum]; simp
  calc 1 + ((regSum j regs + (j : V)) + (1 + ((regSum j regs + (j : V)) + 1)))
      = 2 * regSum j regs + 2 * (j : V) + 3 := by oring
    _ ≤ 2 * regSum S regs + 5 * (S : V) + 3 :=
        add_le_add (add_le_add (Arithmetic.mul_le_mul_left hreg_le) hjS) (le_refl _)
    _ ≤ 2 * regSum S regs + 5 * (S : V) + 6 :=
        add_le_add (le_refl _) (by norm_num)

/-- Internal `V` step-bounded execution of `decSlot S j` on the positive branch (`regGet j regs ≠ 0`). -/
theorem decSlot_execV_pos {p : PNP.BinaryMachine.Program} {S j base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (decSlot S j) p base exits) (hj : j < S) {regs : V}
    (hpos : regGet j regs ≠ 0) (B R₀ : V) :
    ∃ t B' : V, 1 ≤ t ∧ t ≤ 2 * regSum S regs + 5 * (S : V) + 6 ∧
      run ((Encodable.encode p : Nat) : V)
        (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) t =
      state (exits 1 : V) (arenaV S (regSet j (regGet j regs - 1) regs) (blanksV B')) 1 R₀ := by
  rcases zero_or_succ (regGet j regs) with hz | ⟨k, hk⟩
  · exact absurd hz hpos
  obtain ⟨hsplit, _⟩ := arenaV_split S j hj regs (blanksV B)
  obtain ⟨_, hset'⟩ := arenaV_split S j hj regs (blanksV (B - 1 + 2))
  have hsum := regSum_split S j hj regs
  rw [hk] at hsplit hsum
  have hk_sub : regGet j regs - 1 = k := by rw [hk]; simp
  let m := S - 1 - j
  let post := regDrop (j + 1) regs
  have ha1 := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hsk := hr1.seq_left (Or.inl (by decide))
  obtain ⟨hb, _, hc1⟩ := hr1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have htail := hc1.retarget
  have hsk2 := htail.seq_left (Or.inl (by decide))
  have ht1 := htail.seq_right
  have hr_a1 := ht1.seq_left (Or.inl (by decide))
  have ht2 := ht1.seq_right
  have hr_a2 := ht2.seq_left (Or.inl (by decide))
  have ht3 := ht2.seq_right
  have hshr := ht3.seq_left (Or.inl (by decide))
  have ht4 := ht3.seq_right
  have hw_none := ht4.seq_left (Or.inl (by decide))
  have hret := ht4.seq_right
  have hkp : slotV (k + 1) (arenaV m post (blanksV B)) =
      2 ∷ arenaV (S - j) ⟪k, post⟫ (blanksV B) := by
    have hSj : S - j = m + 1 := by dsimp only [m]; omega
    rw [hSj]; simp [arenaV, slotV]
  have hs1 : run ((Encodable.encode p : Nat) : V)
      (state (base : V) (arenaV S regs (blanksV B)) 1 R₀) 1 =
      leftViewV ((base + 1 : Nat) : V)
        (arenaV j regs (2 ∷ arenaV (S - j) ⟪k, post⟫ (blanksV B))) (1 ∷ R₀) := by
    rw [hsplit, hkp]
    have hst := atom_stepV (V := V) ha1
      (arenaV j regs (2 ∷ arenaV (S - j) ⟪k, post⟫ (blanksV B))) 1 R₀ (by norm_num)
    exact run_one_of_next (by simpa [leftViewV, entry, action] using hst)
  have hs2 := rep_skipSlot_execV j hsk regs
    (2 ∷ arenaV (S - j) ⟪k, post⟫ (blanksV B)) (1 ∷ R₀)
  rw [entry_repSeq_of_pos _ _ _ (by simp)] at hs2
  let bBr := base + 1 + (repSeq j skipSlot).len
  have hbr_pos : 0 < ((Block.branch3 (0, 2) (0, 2) (1, 1)).seq2
      (returnSentinel.retarget (fun _ => (0 : Fin 2)))
      ((decPosTail S j).retarget (fun _ => (1 : Fin 2)))).len := by simp
  simp only [Block.atom_len, exits1_app, entry_of_pos hbr_pos, leftViewV_cons] at hs2
  change _ = state (bBr : V) (arenaV (S - j) ⟪k, post⟫ (blanksV B)) 2
    (skipStack j regs (1 ∷ R₀)) at hs2
  let bTail := bBr + 1 + 1
  have hs3 : run ((Encodable.encode p : Nat) : V)
      (state (bBr : V) (arenaV (S - j) ⟪k, post⟫ (blanksV B)) 2 (skipStack j regs (1 ∷ R₀))) 1 =
      leftViewV (bTail : V) (arenaV (S - j) ⟪k, post⟫ (blanksV B))
        (2 ∷ skipStack j regs (1 ∷ R₀)) := by
    have hst := branch3_stepV_2 (V := V) hb
      (arenaV (S - j) ⟪k, post⟫ (blanksV B)) (skipStack j regs (1 ∷ R₀))
    exact run_one_of_next (by
      simpa [leftViewV, bTail, bBr, entry, Block.retarget, decPosTail_len, action] using hst)
  have hs4 := rep_skipSlot_execV (S - j) hsk2 ⟪k, post⟫ (blanksV B)
    (2 ∷ skipStack j regs (1 ∷ R₀))
  rw [entry_repSeq_of_pos _ _ _ (by simp)] at hs4
  let bA1 := bTail + (repSeq (S - j) skipSlot).len
  simp only [Block.atom_len, Block.branch3_len, Block.retarget_len, returnSentinel_len,
    exits1_app, entry_of_pos (by simp : 0 < ((Block.atom 2).seq ((Block.atom 2).seq
      ((repSeq (S - 1 - j) shiftSlotRight).seq ((Block.atom 3).seq returnSentinel)))).len),
    leftViewV_blanks] at hs4
  let R_after_k := repeatCons 2 k (skipStack j regs (1 ∷ R₀))
  have hstk4 : skipStack (S - j) ⟪k, post⟫ (2 ∷ skipStack j regs (1 ∷ R₀)) =
      0 ∷ revArenaV m post (2 ∷ R_after_k) := by
    have hSj : S - j = m + 1 := by dsimp only [m]; omega
    rw [hSj, skipStack, pi₁_pair, pi₂_pair, repeatCons_comm, skipStack_zero_cons]
  have hsum_kp : regSum (S - j) ⟪k, post⟫ + ((S - j : Nat) : V) =
      k + regSum m post + (m : V) + 1 := by
    have hSj : S - j = m + 1 := by dsimp only [m]; omega
    rw [hSj]; simp [regSum]; oring
  change run _ (leftViewV (bTail : V) _ _) _ = state (bA1 : V) _ _ _ at hs4
  rw [hstk4, hsum_kp] at hs4
  have hex1_eq := const_fin1_eq_exits1 (exits 1)
  have hs5 : run ((Encodable.encode p : Nat) : V)
      (state (bA1 : V) (blanksV (B - 1)) 0 (0 ∷ revArenaV m post (2 ∷ R_after_k))) 1 =
      state ((bA1 + 1 : Nat) : V) (0 ∷ blanksV (B - 1)) 0 (revArenaV m post (2 ∷ R_after_k)) := by
    have hst := atom_stepV (V := V) hr_a1 (blanksV (B - 1)) 0 (0 ∷ revArenaV m post (2 ∷ R_after_k)) (by norm_num)
    simp only [Block.atom_len, Block.branch3_len, Block.retarget_len, returnSentinel_len,
      exits1_app, entry_of_pos (by simp : 0 < ((Block.atom 2).seq
        ((repSeq (S - 1 - j) shiftSlotRight).seq ((Block.atom 3).seq returnSentinel))).len)] at hst
    exact run_one_of_next (by simpa [bA1, bTail, bBr, action] using hst)
  let bShr := entry (repSeq (S - 1 - j) shiftSlotRight) (bA1 + 1 + 1)
    (exits1 (entry ((Block.atom 3).seq returnSentinel)
      (bA1 + 1 + 1 + (repSeq (S - 1 - j) shiftSlotRight).len) (exits1 (exits 1))))
  have hs6 : run ((Encodable.encode p : Nat) : V)
      (state ((bA1 + 1 : Nat) : V) (0 ∷ blanksV (B - 1)) 0 (revArenaV m post (2 ∷ R_after_k))) 1 =
      cfgV (bShr : V) (blanksV (B - 1 + 2)) (revArenaV m post (2 ∷ R_after_k)) := by
    have hst := atom_stepV (V := V) hr_a2 (0 ∷ blanksV (B - 1)) 0 (revArenaV m post (2 ∷ R_after_k)) (by norm_num)
    have hbl2 : (0 : V) ∷ (0 : V) ∷ blanksV (B - 1) = blanksV (B - 1 + 2) := by
      rw [show (2 : V) = 1 + 1 by norm_num, ← add_assoc]; simp [blanksV]
    simp only [Block.atom_len, Block.branch3_len, Block.retarget_len, returnSentinel_len,
      exits1_app, entry_seq, hex1_eq] at hst
    exact run_one_of_next (by rw [← hbl2]; simpa [cfgV, bShr, bA1, bTail, bBr, entry_seq, hex1_eq, action] using hst)
  obtain ⟨tshr, htshr, hs7⟩ := rep_shiftSlotRight_revArenaV m hshr post
    (blanksV (B - 1 + 2)) 2 R_after_k
  let bW0 := bA1 + 1 + 1 + (repSeq m shiftSlotRight).len
  simp only [Block.atom_len, Block.branch3_len, Block.retarget_len, returnSentinel_len] at hs7
  change run _ (cfgV (bShr : V) _ _) _ = _ at hs7
  simp only [exits1_app, entry_of_pos (by simp : 0 < ((Block.atom 3).seq returnSentinel).len),
    cfgV_cons] at hs7
  change _ = state (bW0 : V) (arenaV m post (blanksV (B - 1 + 2))) 2 R_after_k at hs7
  have hs8 : run ((Encodable.encode p : Nat) : V)
      (state (bW0 : V) (arenaV m post (blanksV (B - 1 + 2))) 2 R_after_k) 1 =
      cfgV ((bW0 + 1 : Nat) : V) (arenaV m post (blanksV (B - 1 + 2))) (0 ∷ R_after_k) := by
    have hst := atom_stepV (V := V) hw_none (arenaV m post (blanksV (B - 1 + 2))) 2 R_after_k (by norm_num)
    simp only [Block.atom_len, Block.branch3_len, Block.retarget_len, returnSentinel_len,
      exits1_app, entry_of_pos (by simp : 0 < returnSentinel.len)] at hst
    exact run_one_of_next (by simpa [cfgV, bW0, bA1, bTail, bBr, m, action] using hst)
  have hs9a := returnSentinel_zero_step hret (arenaV m post (blanksV (B - 1 + 2))) R_after_k
  have hs9b := returnSentinel_rep hret (Or.inr rfl) k
    (0 ∷ arenaV m post (blanksV (B - 1 + 2))) (skipStack j regs (1 ∷ R₀))
  have hs9c := return_skipStack hret j regs
    (slotV k (arenaV m post (blanksV (B - 1 + 2)))) (1 ∷ R₀)
  have hs9d := returnSentinel_done hret
    (arenaV j regs (slotV k (arenaV m post (blanksV (B - 1 + 2))))) R₀
  simp only [Block.atom_len, Block.branch3_len, Block.retarget_len, returnSentinel_len] at hs9a hs9b hs9c hs9d
  have hfull := run_comp hs1 (run_comp hs2 (run_comp hs3 (run_comp hs4
    (run_comp hs5 (run_comp hs6 (run_comp hs7 (run_comp hs8
      (run_comp hs9a (run_comp (run_comp hs9b hs9c) hs9d)))))))))
  have hfin : regSet j k regs = regSet j (regGet j regs - 1) regs := by rw [hk_sub]
  rw [← hset' k, hfin] at hfull
  refine ⟨_, B - 1 + 2, by simp [← add_assoc], ?_, hfull⟩
  have hjm : 2 * (j : V) + 5 * (m : V) ≤ 5 * (S : V) := by
    exact_mod_cast (show 2 * j + 5 * m ≤ 5 * S by dsimp only [m]; omega)
  calc 1 + ((regSum j regs + (j : V)) + (1 + ((k + regSum m post + (m : V) + 1) +
          (1 + (1 + (tshr + (1 + (1 + ((k + (regSum j regs + (j : V))) + 1)))))))))
      ≤ 1 + ((regSum j regs + (j : V)) + (1 + ((k + regSum m post + (m : V) + 1) +
          (1 + (1 + ((regSum m post + 4 * (m : V)) + (1 + (1 + ((k + (regSum j regs + (j : V))) + 1))))))))) := by
        iterate 6 apply add_le_add (le_refl _)
        exact add_le_add htshr (le_refl _)
    _ = 2 * (regSum j regs + (k + 1) + regSum m post) + (2 * (j : V) + 5 * (m : V)) + 6 := by oring
    _ ≤ 2 * regSum S regs + 5 * (S : V) + 6 := by
        rw [hsum]; exact add_le_add (add_le_add (le_refl _) hjm) (le_refl _)

/-! ### Internalization of `initUnbounded`, `compileUnbounded`, and `compileUnboundedProg` -/

/-- Internal `V` execution of `repSeq m (Block.atom 1)` moving left across `m` blanks. -/
theorem rep_atom1_blanksV {p : PNP.BinaryMachine.Program} :
    ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq m (Block.atom 1)) p base exits) (R : V),
      run ((Encodable.encode p : Nat) : V)
        (state (entry (repSeq m (Block.atom 1)) base exits : V) 0 0 R) (m : V) =
      state (exits 0 : V) 0 0 (repeatCons 0 (m : V) R) := by
  intro m; induction m with
  | zero => intro _ _ _ _; simp [repSeq]
  | succ m ih =>
    intro base exits h R
    have hent : entry (repSeq (m + 1) (Block.atom 1)) base exits = base := by simp [repSeq, entry]
    have hst := atom_stepV (V := V) (h.seq_left (Or.inl (by decide))) 0 0 R (by norm_num)
    have h1 : run ((Encodable.encode p : Nat) : V) (state (base : V) 0 0 R) 1 =
        state (entry (repSeq m (Block.atom 1)) (base + 1) exits : V) 0 0 (0 ∷ R) :=
      run_one_of_next (by simpa [Block.atom_len, exits1_app, action, fstIdx, sndIdx, pi₁_zero, pi₂_zero] using hst)
    have h2 := ih h.seq_right (0 ∷ R)
    simp only [Block.atom_len] at h2
    have hf := run_comp h1 h2
    rw [hent]; simp only [Nat.cast_succ]
    rw [repeatCons_comm, ← repeatCons_succ, add_comm (1 : V) (m : V)] at hf
    exact hf

/-- Internal `V` execution of `repSeq m (Block.atom 2)` moving right across `m` blanks. -/
theorem rep_atom2_blanksV {p : PNP.BinaryMachine.Program} :
    ∀ (m : Nat) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repSeq m (Block.atom 2)) p base exits) (L R : V),
      run ((Encodable.encode p : Nat) : V)
        (state (entry (repSeq m (Block.atom 2)) base exits : V) L 0 (repeatCons 0 (m : V) R)) (m : V) =
      state (exits 0 : V) (repeatCons 0 (m : V) L) 0 R := by
  intro m; induction m with
  | zero => intro _ _ _ _ _; simp [repSeq]
  | succ m ih =>
    intro base exits h L R
    have hent : entry (repSeq (m + 1) (Block.atom 2)) base exits = base := by simp [repSeq, entry]
    have hst := atom_stepV (V := V) (h.seq_left (Or.inl (by decide))) L 0
      (0 ∷ repeatCons 0 (m : V) R) (by norm_num)
    have h1 : run ((Encodable.encode p : Nat) : V)
        (state (base : V) L 0 (0 ∷ repeatCons 0 (m : V) R)) 1 =
        state (entry (repSeq m (Block.atom 2)) (base + 1) exits : V)
          (0 ∷ L) 0 (repeatCons 0 (m : V) R) :=
      run_one_of_next (by simpa [Block.atom_len, exits1_app, action] using hst)
    have h2 := ih h.seq_right (0 ∷ L) R
    simp only [Block.atom_len] at h2
    have hf := run_comp h1 h2
    rw [hent]; simp only [Nat.cast_succ]
    rw [repeatCons_comm 0 (m : V) L, ← repeatCons_succ, ← repeatCons_succ, add_comm (1 : V) (m : V)] at hf
    exact hf

/-- `PR.Blueprint 1` iterating `sndIdx` `k` times to drop `k` cells from a tape vector. -/
def vecDropBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z s. z = s”
  succ := .mkSigma “u z i s. !sndIdxDef u z”

/-- `PR.Construction` witnessing `vecDropBlueprint` in `V`. -/
noncomputable def vecDropConstruction : PR.Construction V vecDropBlueprint where
  zero v := v 0
  succ _ _ z := sndIdx z
  zero_defined := .mk fun _ => by simp [vecDropBlueprint]
  succ_defined := .mk fun _ => by simp [vecDropBlueprint]

/-- Drop the first `k` elements from a cons-coded tape vector `s` in `V`. -/
noncomputable def vecDrop (s k : V) : V := vecDropConstruction.result ![s] k
/-- `𝚺ᴬ₁` defining formula of `vecDrop` (argument order `k, s`). -/
def vecDropRecDef : 𝚺ᴬ₁.Semisentence 3 := vecDropBlueprint.resultDef
/-- Reordered `𝚺ᴬ₁` defining formula of `vecDrop` (argument order `s, k`). -/
def vecDropDef : 𝚺ᴬ₁.Semisentence 3 := vecDropRecDef.rew (Rew.subst ![#0, #2, #1])

instance vecDrop_rec_defined : 𝚺ᴬ₁-Function₂[V] (fun k s => vecDrop s k) via vecDropRecDef :=
  .mk fun _ => by simp [vecDropRecDef, vecDrop, vecDropConstruction.result_defined_iff]; rfl
instance vecDrop_defined : 𝚺ᴬ₁-Function₂[V] vecDrop via vecDropDef :=
  .mk fun _ => by simp [vecDropDef]
instance vecDrop_definable : 𝚺ᴬ₁-Function₂[V] vecDrop := vecDrop_defined.to_definable

/-- Zero-drop identity `vecDrop s 0 = s`. -/
@[simp] theorem vecDrop_zero (s : V) : vecDrop s 0 = s := by simp [vecDrop, vecDropConstruction]
/-- Successor-drop identity `vecDrop s (k + 1) = sndIdx (vecDrop s k)`. -/
@[simp] theorem vecDrop_succ (s k : V) : vecDrop s (k + 1) = sndIdx (vecDrop s k) := by
  simp [vecDrop, vecDropConstruction]

private theorem len_sndIdx (v : V) : len (sndIdx v) = len v - 1 := by
  rcases nil_or_adjoin v with rfl | ⟨a, t, rfl⟩
  · simp [sndIdx, pi₂_zero]
  · simp

private theorem vecDrop_len (s k : V) : len (vecDrop s k) = len s - k := by
  sig1_ind k
  case zero => simp
  case succ k ih => rw [vecDrop_succ, len_sndIdx, ih, Arithmetic.sub_sub]

private theorem vecDrop_nth (s k : V) : ∀ i : V, (vecDrop s k).[i] = s.[k + i] := by
  pi1_ind k
  case zero => intro i; simp
  case succ k ih =>
    intro i
    rw [vecDrop_succ, ← nth_succ, ih (i + 1), show k + (i + 1) = k + 1 + i by ac_rfl]

/-- Internal `V` execution of `scanConvertX` converting `n` binary input symbols to unary `2`s in `2n + 1` steps. -/
theorem scanConvertX_execV {p : PNP.BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed scanConvertX p base exits) {s n : V} (hs : BinarySymbols s n) (L : V) :
    run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L s) (2 * n + 1) =
      state (exits 0 : V) (repeatCons 2 n L) 1 0 := by
  have hbody := h.loop (by decide)
  obtain ⟨hb, _, hc1⟩ := hbody.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hloop : ∀ k : V, n < k ∨
      run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L s) (2 * k) =
        cfgV (base : V) (repeatCons 2 k L) (vecDrop s k) := by
    intro k
    sig1_ind k
    case zero => exact Or.inr (by simp)
    case succ k ih =>
      by_cases hkn : k < n
      · right
        have hih : run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L s) (2 * k) =
            cfgV (base : V) (repeatCons 2 k L) (vecDrop s k) := by
          rcases ih with hgt | heq
          · exact False.elim ((not_lt_of_ge (le_of_lt hkn)) hgt)
          · exact heq
        have hlen_pos : 0 < len (vecDrop s k) := by
          rw [vecDrop_len, hs.1]; exact tsub_pos_of_lt hkn
        have hv_cons : vecDrop s k = s.[k] ∷ vecDrop s (k + 1) := by
          rcases nil_or_adjoin (vecDrop s k) with he0 | ⟨a, t, heq⟩
          · rw [he0, len_nil] at hlen_pos; simp at hlen_pos
          · have ha : a = s.[k] := by
              have := vecDrop_nth s k 0; rw [heq, nth_adjoin_zero, add_zero] at this; exact this
            have ht : t = vecDrop s (k + 1) := by rw [vecDrop_succ, heq, sndIdx_adjoin]
            rw [heq, ha, ht]
        have hsym := hs.2 k hkn
        have hs1 : run ((Encodable.encode p : Nat) : V)
            (cfgV (base : V) (repeatCons 2 k L) (s.[k] ∷ vecDrop s (k + 1))) 1 =
            state ((base + 1 : Nat) : V) (repeatCons 2 k L) 2 (vecDrop s (k + 1)) := by
          rcases hsym with h1 | h2
          · rw [h1]
            have hst := branch3_stepV_1 (V := V) hb (repeatCons 2 k L) (vecDrop s (k + 1))
            exact run_one_of_next (by simpa [cfgV, entry, Block.retarget, action] using hst)
          · rw [h2]
            have hst := branch3_stepV_2 (V := V) hb (repeatCons 2 k L) (vecDrop s (k + 1))
            exact run_one_of_next (by simpa [cfgV, entry, Block.retarget, action] using hst)
        have hs2 : run ((Encodable.encode p : Nat) : V)
            (state ((base + 1 : Nat) : V) (repeatCons 2 k L) 2 (vecDrop s (k + 1))) 1 =
            cfgV (base : V) (repeatCons 2 (k + 1) L) (vecDrop s (k + 1)) := by
          have hst := atom_stepV (V := V) hc1.retarget (repeatCons 2 k L) 2 (vecDrop s (k + 1)) (by norm_num)
          exact run_one_of_next (by simpa [cfgV, entry, action] using hst)
        rw [hv_cons] at hih
        have hfull := run_comp hih (run_comp hs1 hs2)
        rwa [show 2 * k + (1 + 1) = 2 * (k + 1) by oring] at hfull
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hkn))
  have hn_run : run ((Encodable.encode p : Nat) : V) (cfgV (base : V) L s) (2 * n) =
      cfgV (base : V) (repeatCons 2 n L) 0 := by
    rcases hloop n with hgt | heq
    · exact False.elim (Arithmetic.lt_irrefl n hgt)
    · have hvd0 : vecDrop s n = 0 := len_zero_iff_eq_nil.mp (by rw [vecDrop_len, hs.1, tsub_self])
      rwa [hvd0] at heq
  have hend : run ((Encodable.encode p : Nat) : V) (cfgV (base : V) (repeatCons 2 n L) 0) 1 =
      state (exits 0 : V) (repeatCons 2 n L) 1 0 := by
    have hst := branch3_stepV_0 (V := V) hb (repeatCons 2 n L) 0
    exact run_one_of_next (by simpa [cfgV_nil, entry, Block.retarget, action] using hst)
  exact run_comp hn_run hend

/-- `arenaV k 0 0` equals `blanksV k`. -/
theorem arenaV_zeros (k : Nat) : arenaV k (0 : V) 0 = blanksV (k : V) := by
  induction k with
  | zero => simp [arenaV, blanksV]
  | succ k ih =>
    rw [arenaV, pi₁_zero, pi₂_zero, ih, slotV, repeatCons_zero]
    simp [blanksV, Nat.cast_succ]

/-- Internal `V` execution of `initUnbounded r` setting up `arenaV (r + 1) (initRegsV r |x|)` left of the sentinel. -/
theorem initUnbounded_execV {p : PNP.BinaryMachine.Program} {r base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (initUnbounded r) p base exits) (x : V) :
    let n := WordNormalization.length x
    run ((Encodable.encode p : Nat) : V) (state (base : V) 0 (fstIdx (input x)) (sndIdx (input x)))
      (2 * (r : V) + 2 * n + 3) =
    state (exits 0 : V) (arenaV (r + 1) ⟪n, 0⟫ 0) 1 0 := by
  intro n
  have hl := h.seq_left (Or.inl (by decide))
  have hr1 := h.seq_right
  have hm := hr1.seq_left (Or.inl (by decide))
  have hsc := hr1.seq_right
  let s := input x
  have hs_bin : BinarySymbols s n := input_binarySymbols x
  have hsh_lt : fstIdx s < 3 := by
    rcases nil_or_adjoin s with he0 | ⟨a, t, heq⟩
    · rw [he0]; simp [fstIdx, pi₁_zero]
    · have ha := hs_bin.2 0 (by rw [← hs_bin.1, heq]; simp)
      rw [heq, nth_adjoin_zero] at ha; rw [heq, fstIdx_adjoin]
      rcases ha with rfl | rfl <;> norm_num
  have hfirst_st := atom_stepV (V := V) (hl.seq_left (Or.inl (by decide))) 0 (fstIdx s) (sndIdx s) hsh_lt
  have hfirst : run ((Encodable.encode p : Nat) : V) (state (base : V) 0 (fstIdx s) (sndIdx s)) 1 =
      state (entry (repSeq r (Block.atom 1)) (base + 1)
        (exits1 (entry ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX)
          (base + (initUnbounded r).len - ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX).len) exits)) : V)
        0 0 (fstIdx s ∷ sndIdx s) := by
    have hb_eq : base + (repSeq (r + 1) (Block.atom 1)).len =
        base + (initUnbounded r).len - ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX).len := by
      simp [initUnbounded]; omega
    exact run_one_of_next (by
      rw [← hb_eq]
      simpa [Block.atom_len, exits1_app, action, fstIdx, sndIdx, pi₁_zero, pi₂_zero] using hfirst_st)
  have hrem := rep_atom1_blanksV r hl.seq_right (fstIdx s ∷ sndIdx s)
  have hb_eq2 : base + (repSeq (r + 1) (Block.atom 1)).len =
      base + (initUnbounded r).len - ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX).len := by
    simp [initUnbounded]; omega
  simp only [Block.atom_len, exits1_app,
    entry_of_pos (by simp : 0 < ((repSeq (r + 1) (Block.atom 2)).seq scanConvertX).len)] at hfirst hrem
  rw [← hb_eq2] at hfirst
  obtain ⟨hm1, hm2⟩ := Installed.repSeq_snoc (by decide : 0 < (Block.atom 2).len) r hm
  let b2 := base + (repSeq (r + 1) (Block.atom 1)).len
  have hs2a := rep_atom2_blanksV r hm1 0 (fstIdx s ∷ sndIdx s)
  have hent_m1 : entry (repSeq r (Block.atom 2)) b2 (exits1 (b2 + r * 1)) = b2 := by
    cases r with
    | zero => simp [repSeq, entry]
    | succ r' => exact entry_of_pos (by simp) _ _
  simp only [Block.atom_len] at hm1 hm2 hs2a
  rw [hent_m1] at hs2a; simp only [exits1_app] at hs2a
  have hs2b_st := atom_stepV (V := V) hm2 (repeatCons 0 (r : V) 0) 0 (fstIdx s ∷ sndIdx s) (by norm_num)
  let bScan := b2 + (repSeq (r + 1) (Block.atom 2)).len
  have hs2b : run ((Encodable.encode p : Nat) : V)
      (state ((b2 + r * 1 : Nat) : V) (repeatCons 0 (r : V) 0) 0 (fstIdx s ∷ sndIdx s)) 1 =
      cfgV (bScan : V) (blanksV (((r + 1 : Nat) : V))) s := by
    have hbl_r : (0 : V) ∷ repeatCons 0 (r : V) 0 = blanksV (((r + 1 : Nat) : V)) := by
      simp [blanksV, Nat.cast_succ]
    have hb_sc : entry scanConvertX (b2 + (repSeq (r + 1) (Block.atom 2)).len) exits = bScan :=
      entry_of_pos (by decide) _ _
    exact run_one_of_next (by
      rw [exits1_app, hb_sc, action] at hs2b_st
      simpa [cfgV, b2, hbl_r] using hs2b_st)
  have hs3 := scanConvertX_execV hsc hs_bin (blanksV (((r + 1 : Nat) : V)))
  change run _ (cfgV (bScan : V) _ _) _ = _ at hs3
  have har : repeatCons 2 n (blanksV (((r + 1 : Nat) : V))) = arenaV (r + 1) ⟪n, 0⟫ 0 := by
    rw [arenaV, pi₁_pair, pi₂_pair, arenaV_zeros, slotV]
    simp [blanksV, Nat.cast_succ]
  rw [har] at hs3
  change _ = state (b2 : V) _ _ _ at hrem
  have hfull := run_comp hfirst (run_comp hrem (run_comp hs2a (run_comp hs2b hs3)))
  have ht : 1 + ((r : V) + ((r : V) + (1 + (2 * n + 1)))) = 2 * (r : V) + 2 * n + 3 := by oring
  rwa [ht] at hfull

/-- Internal jump target row for PC `q` inside `compileUnbounded` in `V`. -/
noncomputable def unboundedTgtV (r progLen base : Nat) (q : V) : V :=
  if q < (progLen : V) then (unboundedIBase r base : V) + q * (unboundedStride (r + 1) : V)
  else (unboundedWBase r progLen base : V)

/-- `𝚺ᴬ₁` defining formula for `unboundedTgtV r progLen base`. -/
def unboundedTgtDef (r progLen base : Nat) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z q. (q < ↑progLen ∧ z = ↑(unboundedIBase r base) + q * ↑(unboundedStride (r + 1))) ∨
        (¬ q < ↑progLen ∧ z = ↑(unboundedWBase r progLen base))”

instance unboundedTgtV_defined (r progLen base : Nat) :
    𝚺ᴬ₁-Function₁[V] (unboundedTgtV r progLen base) via (unboundedTgtDef r progLen base) :=
  .mk fun v => by
    rw [Matrix.fun_eq_vec_two v]
    by_cases hq : v 1 < (progLen : V) <;>
      simp [unboundedTgtDef, unboundedTgtV, hq, numeral_eq_natCast]
instance unboundedTgtV_definable (r progLen base : Nat) :
    𝚺ᴬ₁-Function₁[V] (unboundedTgtV r progLen base) :=
  (unboundedTgtV_defined r progLen base).to_definable

private theorem unboundedTgtV_natCast (r progLen base q : Nat) :
    unboundedTgtV (V := V) r progLen base (q : V) = (unboundedTgt r progLen base q : V) := by
  unfold unboundedTgtV unboundedTgt
  by_cases hq : q < progLen
  · have hqV : (q : V) < (progLen : V) := by exact_mod_cast hq
    simp [hq, hqV]
  · have hqV : ¬ ((q : V) < (progLen : V)) := by exact_mod_cast hq
    simp [hq, hqV]

private theorem regDrop_regRunCfgV_of_le {r m : Nat} (hrm : r ≤ m) (prog : RawRegProg) (c₀ : V)
    (h0 : regDrop m (π₂ c₀) = 0) (k : V) :
    regDrop m (π₂ (regRunCfgV r prog c₀ k)) = 0 := by
  sig1_ind k
  case zero => simpa using h0
  case succ k ih =>
    rw [regRunCfgV_succ]
    set ck := regRunCfgV r prog c₀ k
    rcases regStepOptV_pc_cases r prog ck with ⟨pc, hpc, hpc_eq⟩ | hstep0
    · have hck : ck = ⟪(pc : V), π₂ ck⟫ := by rw [← hpc_eq, pair_unpair]
      unfold regNextV
      rw [hck, regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
      rcases prog[pc] with ⟨op, na, nb⟩
      unfold execInstrOptV; dsimp only
      by_cases hhalt : instrHalts r op = true
      · simp [hhalt, ← hck, ih]
      · have hf : instrHalts r op = false := Bool.eq_false_iff.mpr hhalt
        have hj : (op - 1) / 2 < m := Nat.lt_of_lt_of_le ((instrHalts_eq_false_iff r op).mp hf).2 hrm
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        by_cases hmod : op % 2 = 1
        · simp [hmod, regDrop_regSet_of_lt hj, ih]
        · simp only [hmod, ↓reduceIte]
          by_cases hz : regGet ((op - 1) / 2) (π₂ ck) = 0
          · simp [hz, ih]
          · simp only [hz, ↓reduceIte, add_one_ne_zero_V, add_tsub_cancel_right, pi₂_pair]
            rw [regDrop_regSet_of_lt hj, ih]
    · simp [regNextV, hstep0, ih]

private theorem regDrop_regRunCfgV (r : Nat) (prog : RawRegProg) (c₀ : V)
    (h0 : regDrop r (π₂ c₀) = 0) (k : V) :
    regDrop r (π₂ (regRunCfgV r prog c₀ k)) = 0 :=
  regDrop_regRunCfgV_of_le (Nat.le_refl r) prog c₀ h0 k

private theorem regSum_succ_of_drop_zero (r : Nat) {regs : V} (hd : regDrop r regs = 0) :
    regSum (r + 1) regs = regSum r regs := by
  induction r generalizing regs with
  | zero => simp only [regDrop] at hd; subst hd; simp [regSum, pi₁_zero]
  | succ r ih =>
    rw [regSum]
    exact congrArg (π₁ regs + ·) (ih (by simpa [regDrop] using hd))

private noncomputable def simStateV (r progLen base : Nat) (prog : RawRegProg) (c₀ k B : V) : V :=
  state (unboundedTgtV r progLen base (π₁ (regRunCfgV r prog c₀ k)))
    (arenaV (r + 1) (π₂ (regRunCfgV r prog c₀ k)) (blanksV B)) 1 0

private instance simStateV_definable (r progLen base : Nat) (prog : RawRegProg) (c₀ : V) :
    𝚺ᴬ₁-Function₂[V] (simStateV r progLen base prog c₀) := by unfold simStateV; fast_s1

private theorem compileUnbounded_len_pos (r : Nat) (prog : RawRegProg) :
    0 < (compileUnbounded r prog).len := by
  simp [compileUnbounded]

/-- Internal `V` step-counted execution theorem for `compileUnbounded r prog`. -/
theorem compileUnbounded_execV {r : Nat} {prog : RawRegProg} {p : PNP.BinaryMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (compileUnbounded r prog) p base exits)
    (x : V) {T_reg S_max : V}
    (hhalt : RegHaltsInV r prog (initCfgV r (WordNormalization.length x)) T_reg)
    (hmax : ∀ u ≤ T_reg,
      regSum r (π₂ (regRunCfgV r prog (initCfgV r (WordNormalization.length x)) u)) ≤ S_max) :
    ∃ T_phys nl : V, T_reg ≤ T_phys ∧
      T_phys ≤ 16 * (T_reg + 1) * (S_max + WordNormalization.length x + (r : V) + 4) ∧
      run ((Encodable.encode p : Nat) : V)
        (state (entry (compileUnbounded r prog) base exits : V) 0 (fstIdx (input x)) (sndIdx (input x)))
        T_phys =
      state (exits 0 : V) (blanksV nl) 0 0 := by
  let n := WordNormalization.length x
  have hent : entry (compileUnbounded r prog) base exits = base :=
    entry_of_pos (compileUnbounded_len_pos r prog) base exits
  rw [hent]
  obtain ⟨hinit, hwipe, hinstr⟩ := Installed.compileUnbounded_parts h
  have hs_init := initUnbounded_execV hinit x
  simp only [exits1_app] at hs_init
  cases r with
  | zero =>
    have hstep0 : regStepOptV 0 prog (initCfgV 0 n) = 0 := by
      rcases regStepOptV_pc_cases 0 prog (initCfgV 0 n) with ⟨pc, hpc, hpc_eq⟩ | h0
      · have hc : initCfgV 0 n = ⟪(pc : V), π₂ (initCfgV 0 n)⟫ := by rw [← hpc_eq, pair_unpair]
        rw [hc, regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
        rcases prog[pc] with ⟨op, na, nb⟩
        simp [execInstrOptV, instrHalts]
      · exact h0
    have hT0 : T_reg = 0 := RegHaltsInV.unique hhalt ⟨by simpa using hstep0, fun _ hu => by simp at hu⟩
    subst hT0
    have h0_wipe : ∃ t0 : V, t0 ≤ 1 ∧
        run ((Encodable.encode p : Nat) : V)
          (state (unboundedTgt 0 prog.length base 0 : V) (arenaV 1 ⟪n, 0⟫ 0) 1 0) t0 =
        state (unboundedWBase 0 prog.length base : V) (arenaV 1 ⟪n, 0⟫ (blanksV 0)) 1 0 := by
      by_cases hp0 : 0 < prog.length
      · have hi0 := hinstr 0 hp0
        have hcond : (prog.getD 0 mkHalt).1 = 0 ∨
            @LE.le Nat instLENat 0 (((prog.getD 0 mkHalt).1 - 1) / 2) :=
          Or.inr (Nat.zero_le _)
        simp only [Nat.zero_mul, Nat.add_zero, unboundedExits, hcond, ↓reduceIte,
          rawUnboundedInstr] at hi0
        have hst := atom_stepV (V := V) hi0.retarget (arenaV 1 ⟪n, 0⟫ 0) 1 0 (by norm_num)
        refine ⟨1, le_refl 1, ?_⟩
        simpa [unboundedTgt, hp0, blanksV, exits2_zero, action] using run_one_of_next hst
      · refine ⟨0, by simp, ?_⟩
        simp [unboundedTgt, hp0, blanksV]
    obtain ⟨t0, ht0, hs_0⟩ := h0_wipe
    have hs_wipe := wipeArena_execV hwipe ⟪n, (0 : V)⟫ 0 0
    have hsum1 : regSum 1 ⟪n, (0 : V)⟫ = n := by simp [regSum]
    rw [hsum1] at hs_wipe
    have hfull := run_comp hs_init (run_comp hs_0 hs_wipe)
    refine ⟨_, _, by simp, ?_, hfull⟩
    let W := S_max + n + ((0 : Nat) : V) + 4
    calc (2 * ((0 : Nat) : V) + 2 * n + 3) + (t0 + (3 * n + 2 * ((1 : Nat) : V) + 4))
        ≤ (0 + 2 * n + 3) + (1 + (3 * n + 2 + 4)) := by
          simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]
          exact add_le_add (le_refl _) (add_le_add ht0 (le_refl _))
      _ = 5 * n + 10 := by oring
      _ ≤ 16 * (0 + 1) * W := by
          have : 5 * n + 10 + (16 * S_max + 11 * n + 54) = 16 * (0 + 1) * W := by
            dsimp only [W]; simp only [Nat.cast_zero]; oring
          rw [← this]; exact le_self_add
  | succ r' =>
    let r := r' + 1
    let c₀ := initCfgV r n
    have hc₀_regs : π₂ c₀ = ⟪n, (0 : V)⟫ := by simp [c₀, initCfgV, initRegsV, r]
    have hdrop0 : regDrop r (π₂ c₀) = 0 := by rw [hc₀_regs]; simp [r, regDrop]
    let e_p : V := ((Encodable.encode p : Nat) : V)
    let s_start : V := state (unboundedTgt r prog.length base 0 : V) (arenaV (r + 1) (π₂ c₀) 0) 1 0
    let stepBnd : V := 2 * S_max + 5 * ((r + 1 : Nat) : V) + 6
    have hsim : ∀ k : V, T_reg < k ∨
        ∃ ts B : V, k ≤ ts ∧ ts ≤ k * stepBnd ∧
          run e_p s_start ts = simStateV r prog.length base prog c₀ k B := by
      intro k
      sig1_ind k
      case zero =>
        right
        refine ⟨0, 0, le_refl 0, by simp, ?_⟩
        have hpc0 : π₁ c₀ = ((0 : Nat) : V) := by simp [c₀, initCfgV]
        dsimp only [simStateV]
        rw [regRunCfgV_zero, hpc0, unboundedTgtV_natCast]
        simp [s_start, blanksV]
      case succ k ih =>
        by_cases hklt : k < T_reg
        · right
          have hk_le : k ≤ T_reg := le_of_lt hklt
          obtain ⟨ts, B, hts_lo, hts_hi, hts_run⟩ :
              ∃ ts B : V, k ≤ ts ∧ ts ≤ k * stepBnd ∧
                run e_p s_start ts = simStateV r prog.length base prog c₀ k B := by
            rcases ih with hgt | hex
            · exact False.elim ((not_lt_of_ge hk_le) hgt)
            · exact hex
          let ck := regRunCfgV r prog c₀ k
          have hact : regStepOptV r prog ck ≠ 0 := hhalt.2 k hklt
          have hpc_ex : ∃ pc : Nat, pc < prog.length ∧ π₁ ck = (pc : V) := by
            rcases regStepOptV_pc_cases r prog ck with hex | h0
            · exact hex
            · exact absurd h0 hact
          obtain ⟨pc, hpc, hpc_eq⟩ := hpc_ex
          have hck : ck = ⟪(pc : V), π₂ ck⟫ := by rw [← hpc_eq, pair_unpair]
          have hsum_ck : regSum (r + 1) (π₂ ck) ≤ S_max := by
            rw [regSum_succ_of_drop_zero r (regDrop_regRunCfgV r prog c₀ hdrop0 k)]
            exact hmax k hk_le
          have hi := hinstr pc hpc
          have hget_pc : prog.getD pc mkHalt = prog[pc] := by simp [List.getD_eq_getElem?_getD, hpc]
          rw [hget_pc] at hi
          have hstep_lu : regStepOptV r prog ck = execInstrOptV r prog[pc] (π₂ ck) := by
            conv_lhs => rw [hck]
            rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
          rcases hins : prog[pc] with ⟨op, na, nb⟩
          rw [hins] at hi hstep_lu
          have hf_halt : instrHalts r op = false := by
            cases hh : instrHalts r op
            · rfl
            · rw [hstep_lu, execInstrOptV] at hact; simp [hh] at hact
          obtain ⟨hop0, hjr⟩ := (instrHalts_eq_false_iff r op).mp hf_halt
          have hnh_cond := not_unbounded_halt_cond (r := r' + 1) hf_halt
          simp only [unboundedExits, hnh_cond, ↓reduceIte, rawUnboundedInstr] at hi
          have hjS : (op - 1) / 2 < r + 1 := Nat.lt_succ_of_lt hjr
          have htgt_pc : unboundedTgtV r prog.length base (π₁ ck) =
              ((unboundedIBase r base + pc * unboundedStride (r + 1) : Nat) : V) := by
            rw [hpc_eq, unboundedTgtV_natCast]; simp [unboundedTgt, hpc]
          have hone_step : ∃ t1 B' : V, 1 ≤ t1 ∧ t1 ≤ stepBnd ∧
              run e_p
                (state (unboundedTgtV r prog.length base (π₁ ck))
                  (arenaV (r + 1) (π₂ ck) (blanksV B)) 1 0) t1 =
              state (unboundedTgtV r prog.length base (π₁ (regNextV r prog ck)))
                (arenaV (r + 1) (π₂ (regNextV r prog ck)) (blanksV B')) 1 0 := by
            rw [htgt_pc]
            have hstep_bnd : ∀ t1 : V, t1 ≤ 2 * regSum (r + 1) (π₂ ck) + 5 * ((r + 1 : Nat) : V) + 6 →
                t1 ≤ stepBnd := fun t1 ht1 =>
              ht1.trans (add_le_add (add_le_add (Arithmetic.mul_le_mul_left hsum_ck) (le_refl _)) (le_refl _))
            by_cases hmod : op % 2 = 1
            · simp only [hmod, ↓reduceIte] at hi
              obtain ⟨t1, ht1_lo, ht1_hi, hs1⟩ := incSlot_execV hi.retarget hjS (π₂ ck) B 0
              have hnext : regNextV r prog ck =
                  ⟪(na : V), regSet ((op - 1) / 2) (regGet ((op - 1) / 2) (π₂ ck) + 1) (π₂ ck)⟫ := by
                unfold regNextV; rw [hstep_lu, execInstrOptV]
                simp [hf_halt, hmod]
              rw [hnext, pi₁_pair, pi₂_pair, unboundedTgtV_natCast]
              exact ⟨t1, B - 1, ht1_lo, hstep_bnd t1 (ht1_hi.trans (add_le_add (le_refl _) (by norm_num))), hs1⟩
            · simp only [hmod, ↓reduceIte] at hi
              by_cases hz : regGet ((op - 1) / 2) (π₂ ck) = 0
              · obtain ⟨t1, ht1_lo, ht1_hi, hs1⟩ := decSlot_execV_zero hi hjS hz B 0
                have hnext : regNextV r prog ck = ⟪(na : V), π₂ ck⟫ := by
                  unfold regNextV; rw [hstep_lu, execInstrOptV]
                  simp [hf_halt, hmod, hz]
                rw [hnext, pi₁_pair, pi₂_pair, unboundedTgtV_natCast]
                exact ⟨t1, B, ht1_lo, hstep_bnd t1 ht1_hi, hs1⟩
              · obtain ⟨t1, B', ht1_lo, ht1_hi, hs1⟩ := decSlot_execV_pos hi hjS hz B 0
                have hnext : regNextV r prog ck =
                    ⟪(nb : V), regSet ((op - 1) / 2) (regGet ((op - 1) / 2) (π₂ ck) - 1) (π₂ ck)⟫ := by
                  unfold regNextV; rw [hstep_lu, execInstrOptV]
                  simp [hf_halt, hmod, hz]
                rw [hnext, pi₁_pair, pi₂_pair, unboundedTgtV_natCast]
                exact ⟨t1, B', ht1_lo, hstep_bnd t1 ht1_hi, hs1⟩
          obtain ⟨t1, B', ht1_lo, ht1_hi, hs1⟩ := hone_step
          refine ⟨ts + t1, B', add_le_add hts_lo ht1_lo, ?_, ?_⟩
          · calc ts + t1 ≤ k * stepBnd + stepBnd := add_le_add hts_hi ht1_hi
              _ = (k + 1) * stepBnd := by oring
          · dsimp only [simStateV] at hts_run ⊢
            rw [regRunCfgV_succ]
            exact run_comp hts_run hs1
        · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hklt))
    obtain ⟨ts, B, hts_lo, hts_hi, hts_run⟩ :
        ∃ ts B : V, T_reg ≤ ts ∧ ts ≤ T_reg * stepBnd ∧
          run e_p s_start ts =
            state (unboundedTgtV r prog.length base (π₁ (regRunCfgV r prog c₀ T_reg)))
              (arenaV (r + 1) (π₂ (regRunCfgV r prog c₀ T_reg)) (blanksV B)) 1 0 := by
      rcases hsim T_reg with hgt | hex
      · exact False.elim (Arithmetic.lt_irrefl T_reg hgt)
      · exact hex
    let cf := regRunCfgV r prog c₀ T_reg
    have hsum_cf : regSum (r + 1) (π₂ cf) ≤ S_max := by
      rw [regSum_succ_of_drop_zero r (regDrop_regRunCfgV r prog c₀ hdrop0 T_reg)]
      exact hmax T_reg (le_refl _)
    have hto_wipe : ∃ td : V, td ≤ 1 ∧
        run e_p (state (unboundedTgtV r prog.length base (π₁ cf))
          (arenaV (r + 1) (π₂ cf) (blanksV B)) 1 0) td =
        state (unboundedWBase r prog.length base : V)
          (arenaV (r + 1) (π₂ cf) (blanksV B)) 1 0 := by
      by_cases hpc' : π₁ cf < (prog.length : V)
      · have hlt' : π₁ cf < ORingStructure.numeral prog.length := by
          simpa [numeral_eq_natCast] using hpc'
        obtain ⟨idx, hidx⟩ := lt_numeral_iff.mp hlt'
        let pc := idx.val
        have hpc : pc < prog.length := idx.isLt
        have hpc_eq : π₁ cf = (pc : V) := by simpa [pc, numeral_eq_natCast] using hidx
        have hi := hinstr pc hpc
        have hget_pc : prog.getD pc mkHalt = prog[pc] := by simp [List.getD_eq_getElem?_getD, hpc]
        rw [hget_pc] at hi
        have hcf : cf = ⟪(pc : V), π₂ cf⟫ := by rw [← hpc_eq, pair_unpair]
        have hstep0 := hhalt.1
        change regStepOptV r prog cf = 0 at hstep0
        conv_lhs at hstep0 => rw [hcf]
        rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc] at hstep0
        rcases hins : prog[pc] with ⟨op, na, nb⟩
        rw [hins] at hi hstep0
        have hh_cond := unbounded_halt_cond_of_not (r := r' + 1) (op := op) fun hact_op => by
          have hf : instrHalts r op = false := (instrHalts_eq_false_iff r op).mpr hact_op
          unfold execInstrOptV at hstep0
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep0
          by_cases hm : op % 2 = 1
          · simp [hm] at hstep0
          · by_cases hz : regGet ((op - 1) / 2) (π₂ cf) = 0 <;> simp [hm, hz] at hstep0
        simp only [unboundedExits, hh_cond, ↓reduceIte, rawUnboundedInstr] at hi
        have hst := atom_stepV (V := V) hi.retarget (arenaV (r + 1) (π₂ cf) (blanksV B)) 1 0 (by norm_num)
        have htgt_pc : unboundedTgtV r prog.length base (π₁ cf) =
            ((unboundedIBase r base + pc * unboundedStride (r + 1) : Nat) : V) := by
          rw [hpc_eq, unboundedTgtV_natCast]; simp [unboundedTgt, hpc]
        refine ⟨1, le_refl 1, ?_⟩
        rw [htgt_pc]
        simpa [exits2_zero, r, action] using run_one_of_next hst
      · exact ⟨0, by simp, by simp [unboundedTgtV, hpc']⟩
    obtain ⟨td, htd, hs_td⟩ := hto_wipe
    have hs_wipe := wipeArena_execV hwipe (π₂ cf) B 0
    have hs_init' : run e_p (state (base : V) 0 (fstIdx (input x)) (sndIdx (input x)))
        (2 * (r : V) + 2 * n + 3) = s_start := by
      dsimp only [e_p, s_start]; rw [hc₀_regs]; exact hs_init
    have hfull := run_comp hs_init' (run_comp hts_run (run_comp hs_td hs_wipe))
    refine ⟨_, _, ?_, ?_, hfull⟩
    · calc T_reg ≤ ts := hts_lo
        _ ≤ (2 * (r : V) + 2 * n + 3) + (ts + (td + (3 * regSum (r + 1) (π₂ cf) + 2 * ((r + 1 : Nat) : V) + 4))) :=
          le_self_add.trans le_add_self
    · let W := S_max + n + (r : V) + 4
      have hstep_le : stepBnd ≤ 16 * W := by
        have : stepBnd + (14 * S_max + 16 * n + 11 * (r : V) + 53) = 16 * W := by
          dsimp only [stepBnd, W, r]; push_cast; oring
        rw [← this]; exact le_self_add
      have htail_le : (2 * (r : V) + 2 * n + 3) + (1 + (3 * S_max + 2 * ((r + 1 : Nat) : V) + 4)) ≤ 16 * W := by
        have : ((2 * (r : V) + 2 * n + 3) + (1 + (3 * S_max + 2 * ((r + 1 : Nat) : V) + 4))) +
            (13 * S_max + 14 * n + 12 * (r : V) + 54) = 16 * W := by
          dsimp only [W, r]; push_cast; oring
        rw [← this]; exact le_self_add
      calc (2 * (r : V) + 2 * n + 3) + (ts + (td + (3 * regSum (r + 1) (π₂ cf) + 2 * ((r + 1 : Nat) : V) + 4)))
          ≤ (2 * (r : V) + 2 * n + 3) + ((T_reg * stepBnd) + (1 + (3 * S_max + 2 * ((r + 1 : Nat) : V) + 4))) :=
            add_le_add (le_refl _) (add_le_add hts_hi (add_le_add htd
              (add_le_add (add_le_add (Arithmetic.mul_le_mul_left hsum_cf) (le_refl _)) (le_refl _))))
        _ = T_reg * stepBnd + ((2 * (r : V) + 2 * n + 3) + (1 + (3 * S_max + 2 * ((r + 1 : Nat) : V) + 4))) := by oring
        _ ≤ T_reg * (16 * W) + 16 * W :=
            add_le_add (Arithmetic.mul_le_mul_left hstep_le) htail_le
        _ = 16 * (T_reg + 1) * W := by oring

private theorem next_of_observe_pos (e s : V) (h : observe e s ≠ 0) : next e s = s := by
  have hs : instruction e (label s) (head s) ≠ 0 ∧
      sndIdx (instruction e (label s) (head s)) = 0 ∧
      (head s = 1 ∨ head s = 2) := by
    by_contra hn; exact h (by simp [observe, hn])
  have hop : π₂ (instruction e (label s) (head s) - 1) = 0 := by simpa [sndIdx] using hs.2.1
  simp [next, hs.1, hop, action]

/-- Lifted `compileUnboundedProg` execution theorem in every `𝗜𝚺₁` (hence every `Peano`) model `V`. -/
theorem compileUnboundedProg_evalV (r : Nat) (prog : RawRegProg) (b : Bool) (x : V)
    {T_reg S_max : V}
    (hhalt : RegHaltsInV r prog (initCfgV r (WordNormalization.length x)) T_reg)
    (hmax : ∀ u ≤ T_reg,
      regSum r (π₂ (regRunCfgV r prog (initCfgV r (WordNormalization.length x)) u)) ≤ S_max) :
    let e_phys : V := ((Encodable.encode (compileUnboundedProg r prog b) : Nat) : V)
    ∃ T_total : V, T_reg + 1 ≤ T_total ∧
      T_total ≤ 16 * (T_reg + 1) * (S_max + WordNormalization.length x + (r : V) + 4) + 1 ∧
      (∀ t : V, T_total ≤ t →
        PNP.ArithmeticEvaluator.evaluate e_phys x t = if b then 2 else 1) ∧
      (∀ t : V, t < T_total →
        PNP.ArithmeticEvaluator.evaluate e_phys x t = 0) := by
  intro e_phys
  let p := compileUnboundedProg r prog b
  let B0 := (compileUnbounded r prog).seq (Block.haltBool b)
  have hinst : Installed B0 p 0 Fin.elim0 := Installed.toProgram B0
  have h1 := hinst.seq_left (Or.inr (by simp))
  have h2 := hinst.seq_right
  obtain ⟨Tp, nl, hlo, hhi, hex1⟩ := compileUnbounded_execV h1 x hhalt hmax
  let L := (compileUnbounded r prog).len
  have hent1 : entry (compileUnbounded r prog) 0
      (exits1 (entry (Block.haltBool b) (0 + L) Fin.elim0)) = 0 :=
    entry_of_pos (compileUnbounded_len_pos r prog) _ _
  have hent2 : entry (Block.haltBool b) (0 + L) Fin.elim0 = L := by simp [entry]
  rw [hent1, exits1_app, hent2] at hex1
  simp only [Nat.zero_add] at h2
  have hrow0 : p[L]? = some (constRow (L + 1) (if b then 5 else 4)) := by
    simpa [Block.haltBool] using h2.2.2 0 (by simp [Block.haltBool])
  have hrow1 : p[L + 1]? = some (constRow L 0) := by
    simpa [Block.haltBool] using h2.2.2 1 (by simp [Block.haltBool])
  have hL1_lt : L + 1 < p.length := by have := h2.2.1; simp [Block.haltBool] at this; omega
  have hstep_halt : next e_phys (state (L : V) (blanksV nl) 0 0) =
      state ((L + 1 : Nat) : V) (blanksV nl) (if b then 2 else 1) 0 := by
    have hlk := next_of_lookup_some (V := V) p L (L + 1) (if b then 5 else 4) none
      (by simp [PNP.BinaryMachine.lookup, hrow0, constRow]) hL1_lt (blanksV nl) 0
    rw [encode_none_V] at hlk
    cases b <;> simpa [e_phys, p, action] using hlk
  let s_fin := state ((L + 1 : Nat) : V) (blanksV nl) (if b then 2 else 1) 0
  have hrun_Tp : run e_phys (init x) Tp = state (L : V) (blanksV nl) 0 0 := by
    simpa [init, e_phys, p] using hex1
  have hrun_fin : run e_phys (init x) (Tp + 1) = s_fin := by
    rw [run_succ, hrun_Tp, hstep_halt]
  have hobs_fin : observe e_phys s_fin = if b then 2 else 1 := by
    have hins_of : ∀ (sym : PNP.BinaryMachine.Symbol) (sv : V),
        ((Encodable.encode sym : Nat) : V) = sv →
        PNP.BinaryMachine.lookup p (L + 1) sym = some (L, 0) →
        instruction e_phys ((L + 1 : Nat) : V) sv = ⟪(L : V), 0⟫ + 1 := fun sym sv hsv hlu => by
      have h1 := instruction_natCast (V := V) p (L + 1) sym
      rw [hsv, hlu] at h1
      simpa [e_phys, p, Encodable.encode_some, Encodable.encode_prod_val, pair_natCast] using h1
    cases b with
    | false =>
      have hins := hins_of (some false) 1 encode_false_V (by simp [PNP.BinaryMachine.lookup, hrow1, constRow])
      rw [Nat.cast_succ] at hins
      simp [s_fin, observe, hins, sndIdx]
    | true =>
      have hins := hins_of (some true) 2 encode_true_V (by simp [PNP.BinaryMachine.lookup, hrow1, constRow])
      rw [Nat.cast_succ] at hins
      simp [s_fin, observe, hins, sndIdx]
  refine ⟨Tp + 1, add_le_add hlo (le_refl 1), add_le_add hhi (le_refl 1), fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨u, rfl⟩ := le_iff_exists_add.mp ht
    have hnz : observe e_phys s_fin ≠ 0 := by rw [hobs_fin]; cases b <;> norm_num
    rw [PNP.ArithmeticEvaluator.evaluate, run_add, hrun_fin,
      run_fixed _ _ _ (next_of_observe_pos _ _ hnz), hobs_fin]
  · have hle : t ≤ Tp := lt_succ_iff_le.mp ht
    by_contra hnz
    rw [PNP.ArithmeticEvaluator.evaluate] at hnz
    have hfix := next_of_observe_pos _ _ hnz
    obtain ⟨u, hTp⟩ := le_iff_exists_add.mp hle
    have heq_Tp : run e_phys (init x) Tp = run e_phys (init x) t := by
      rw [hTp, run_add, run_fixed _ _ _ hfix]
    have heq_succ : run e_phys (init x) (Tp + 1) = run e_phys (init x) Tp := by
      rw [run_succ, heq_Tp, hfix]
    have hlbl := congrArg label heq_succ
    rw [hrun_fin, hrun_Tp, state_label, state_label, Nat.cast_succ] at hlbl
    have h01 : (1 : V) = 0 := by simpa using add_left_cancel (hlbl.trans (add_zero (L : V)).symm)
    exact zero_ne_one h01.symm

end LiftCompileUnbounded

/-! ## Section 3: Relocatable Minsky Combinators and 4th `PrimrecAST` Backend (`compileASTToReg`) -/

/-- Relocate relative PC `q` inside a block of length `len` to `off + q`, or `exitTgt` if `q ≥ len`. -/
def mapTgt (len off exitTgt q : Nat) : Nat :=
  if q < len then off + q else exitTgt

/-- Relocate both jump targets of a `RawRegInstr` via `mapTgt`. -/
def retargetInstr (len off exitTgt : Nat) (ins : RawRegInstr) : RawRegInstr :=
  (ins.1, (mapTgt len off exitTgt ins.2.1, mapTgt len off exitTgt ins.2.2))

/-- Relocate every instruction of a `RawRegProg` to base offset `off` and exit `exitTgt`. -/
def retargetProg (off exitTgt : Nat) (B : RawRegProg) : RawRegProg :=
  B.map (retargetInstr B.length off exitTgt)

/-- Single-instruction relocatable register block incrementing register `j`. -/
def incProg (j : Nat) : RawRegProg := [mkInc j 1]
/-- Single-instruction relocatable register block computing truncated predecessor of register `j`. -/
def predProg (j : Nat) : RawRegProg := [mkDec j 1 1]

/-- Sequential composition of two relocatable `RawRegProg` blocks. -/
def seqProg (B₁ B₂ : RawRegProg) : RawRegProg :=
  B₁ ++ retargetProg B₁.length (B₁.length + B₂.length) B₂

/-- Branch block decrementing register `j`: executes `zProg` if `0`, else `posProg` on the decremented value. -/
def branchZero (j : Nat) (zProg posProg : RawRegProg) : RawRegProg :=
  let Lz := zProg.length
  let Lp := posProg.length
  let tot := 1 + Lz + Lp
  mkDec j (if Lz = 0 then tot else 1) (if Lp = 0 then tot else 1 + Lz) ::
    (retargetProg 1 tot zProg ++ retargetProg (1 + Lz) tot posProg)

/-- Loop block repeatedly decrementing register `j` and running `body` while register `j > 0`. -/
def whilePos (j : Nat) (body : RawRegProg) : RawRegProg :=
  mkDec j (body.length + 1) (if body.length = 0 then 0 else 1) :: retargetProg 1 0 body

/-- Relocatable block zeroing register `j` via `whilePos j []`. -/
def clearProg (j : Nat) : RawRegProg := whilePos j []
/-- Relocatable block destructively adding register `s` into register `d` (clearing `s`). -/
def moveAdd (s d : Nat) : RawRegProg := whilePos s (incProg d)
/-- Relocatable block non-destructively adding register `s` into `d` using scratch register `t`. -/
def copyAdd (s d t : Nat) : RawRegProg :=
  seqProg (clearProg t) (seqProg (whilePos s (seqProg (incProg d) (incProg t))) (moveAdd t s))
/-- Relocatable block non-destructively copying register `s` into `d` using scratch register `t`. -/
def copyProg (s d t : Nat) : RawRegProg :=
  seqProg (clearProg d) (copyAdd s d t)

/-- Relocatable block incrementing register `j` by a constant `k : Nat`. -/
def incNProg : Nat → Nat → RawRegProg
  | 0, _ => []
  | k + 1, j => seqProg (incProg j) (incNProg k j)

/-- Relocatable block setting `rd := ra + rb` using scratch `t1`. -/
def addProg (ra rb rd t1 : Nat) : RawRegProg :=
  seqProg (copyProg ra rd t1) (copyAdd rb rd t1)

/-- Relocatable block setting `rd := ra * rb` using scratch registers `cnt, tmp`. -/
def mulProg (ra rb rd cnt tmp : Nat) : RawRegProg :=
  seqProg (clearProg rd) (seqProg (copyProg ra cnt tmp) (whilePos cnt (copyAdd rb rd tmp)))

/-- Relocatable block setting `rd := (if ra < rb then 1 else 0)` using scratch `ca, cb`. -/
def ltProg (ra rb rd ca cb : Nat) : RawRegProg :=
  seqProg (clearProg rd) (seqProg (copyProg ra ca cb) (seqProg (copyProg rb cb rd)
    (seqProg (clearProg rd)
      (seqProg (whilePos cb (branchZero ca (seqProg (incProg rd) (clearProg cb)) []))
        (clearProg ca)))))

/-- Relocatable block computing Cantor/Rosenberg–Strong pairing `rd := ⟪ra, rb⟫` using scratch `s0, s1, s2`. -/
def pairProg (ra rb rd s0 s1 s2 : Nat) : RawRegProg :=
  seqProg (ltProg ra rb s0 s1 s2)
    (branchZero s0
      (seqProg (mulProg ra ra rd s1 s2) (seqProg (copyAdd ra rd s1) (copyAdd rb rd s1)))
      (seqProg (mulProg rb rb rd s1 s2) (copyAdd ra rd s1)))

/-- Single-step inverse-pairing increment advancing `(rx, ry)` along the pairing enumeration. -/
def unpairStepProg (rx ry t0 t1 t2 : Nat) : RawRegProg :=
  seqProg (ltProg rx ry t0 t1 t2)
    (branchZero t0
      (seqProg (ltProg ry rx t0 t1 t2)
        (branchZero t0
          (seqProg (incProg rx) (seqProg (copyProg rx ry t1) (clearProg rx)))
          (incProg ry)))
      (seqProg (incProg rx)
        (seqProg (ltProg rx ry t0 t1 t2)
          (branchZero t0 (clearProg ry) []))))

/-- Relocatable block computing `(rx, ry) := (π₁ rz, π₂ rz)` by iterating `unpairStepProg` `rz` times. -/
def unpairProg (rz rx ry cnt t0 t1 t2 : Nat) : RawRegProg :=
  seqProg (clearProg rx) (seqProg (clearProg ry) (seqProg (clearProg t1) (seqProg (clearProg t2)
    (seqProg (copyProg rz cnt t0) (whilePos cnt (unpairStepProg rx ry t0 t1 t2))))))

/-- `retargetProg` preserves instruction list length. -/
@[simp] theorem retargetProg_length (off exitTgt : Nat) (B : RawRegProg) :
    (retargetProg off exitTgt B).length = B.length := List.length_map _
/-- Length of `seqProg B₁ B₂` equals `B₁.length + B₂.length`. -/
@[simp] theorem seqProg_length (B₁ B₂ : RawRegProg) :
    (seqProg B₁ B₂).length = B₁.length + B₂.length := by simp [seqProg]
/-- Length of `whilePos j B` equals `B.length + 1`. -/
@[simp] theorem whilePos_length (j : Nat) (B : RawRegProg) :
    (whilePos j B).length = B.length + 1 := by simp [whilePos]
/-- Length of `branchZero j Bz Bp` equals `1 + Bz.length + Bp.length`. -/
@[simp] theorem branchZero_length (j : Nat) (Bz Bp : RawRegProg) :
    (branchZero j Bz Bp).length = 1 + Bz.length + Bp.length := by simp [branchZero]; omega

/-- Well-formedness of a relocatable `RawRegProg` over `r` registers (no internal halts, all jumps `≤ B.length`). -/
def WFProg (r : Nat) (B : RawRegProg) : Prop :=
  ∀ ins ∈ B, ins.1 ≠ 0 ∧ (ins.1 - 1) / 2 < r ∧ ins.2.1 ≤ B.length ∧ ins.2.2 ≤ B.length

/-- Installation predicate asserting relocated block `B` sits at `[off .. off + B.length)` inside `P` with exit `exitTgt`. -/
def InstalledAt (P : RawRegProg) (off exitTgt : Nat) (B : RawRegProg) : Prop :=
  exitTgt ≤ P.length ∧ off + B.length ≤ P.length ∧
  ∀ k < B.length, P[off + k]? = (B[k]?).map (retargetInstr B.length off exitTgt)

/-- Entry PC of block `B` installed at `(off, exitTgt)`: `exitTgt` if `B` is empty, else `off`. -/
def entryAt (off exitTgt : Nat) (B : RawRegProg) : Nat :=
  if B.length = 0 then exitTgt else off

/-- Monotonicity of `WFProg r B` in the register count `r`. -/
theorem wf_mono {r r' : Nat} (hle : r ≤ r') {B : RawRegProg} (h : WFProg r B) :
    WFProg r' B :=
  fun ins hins =>
    have h' := h ins hins
    ⟨h'.1, Nat.lt_of_lt_of_le h'.2.1 hle, h'.2.2⟩

private theorem wf_retarget {r : Nat} {B : RawRegProg} (h : WFProg r B)
    {off exitTgt L : Nat} (hoff : off + B.length ≤ L) (hex : exitTgt ≤ L) :
    ∀ ins ∈ retargetProg off exitTgt B, ins.1 ≠ 0 ∧ (ins.1 - 1) / 2 < r ∧ ins.2.1 ≤ L ∧ ins.2.2 ≤ L := by
  intro ins hins
  obtain ⟨ins0, hm, rfl⟩ := List.mem_map.mp hins
  obtain ⟨h1, h2, h3, h4⟩ := h ins0 hm
  refine ⟨h1, h2, ?_, ?_⟩ <;> dsimp only [retargetInstr, mapTgt] <;> split_ifs <;> omega

/-- The empty block `[]` is well-formed over any `r`. -/
theorem wf_empty (r : Nat) : WFProg r [] := fun _ h => False.elim (List.not_mem_nil h)

/-- Well-formedness of `incProg j` when `j < r`. -/
theorem wf_inc {r j : Nat} (hj : j < r) : WFProg r (incProg j) := by
  intro ins hins; simp only [incProg, List.mem_singleton] at hins; subst hins
  refine ⟨by simp [mkInc], by simp [mkInc]; omega, by simp [mkInc, incProg], by simp [mkInc, incProg]⟩

/-- Well-formedness of `predProg j` when `j < r`. -/
theorem wf_pred {r j : Nat} (hj : j < r) : WFProg r (predProg j) := by
  intro ins hins; simp only [predProg, List.mem_singleton] at hins; subst hins
  refine ⟨by simp [mkDec], by simp [mkDec]; omega, by simp [mkDec, predProg], by simp [mkDec, predProg]⟩

/-- Well-formedness of `seqProg B₁ B₂`. -/
theorem wf_seq {r : Nat} {B₁ B₂ : RawRegProg} (h1 : WFProg r B₁) (h2 : WFProg r B₂) :
    WFProg r (seqProg B₁ B₂) := by
  intro ins hins; rw [seqProg_length]; simp only [seqProg, List.mem_append] at hins
  rcases hins with hm1 | hm2
  · obtain ⟨a, b, c, d⟩ := h1 ins hm1; exact ⟨a, b, by omega, by omega⟩
  · exact wf_retarget h2 (by omega) (by omega) ins hm2

/-- Well-formedness of `branchZero j Bz Bp`. -/
theorem wf_branchZero {r j : Nat} {Bz Bp : RawRegProg}
    (hj : j < r) (hz : WFProg r Bz) (hp : WFProg r Bp) :
    WFProg r (branchZero j Bz Bp) := by
  intro ins hins; rw [branchZero_length]
  simp only [branchZero, List.mem_cons, List.mem_append] at hins
  rcases hins with rfl | hmz | hmp
  · refine ⟨by simp [mkDec], by simp [mkDec]; omega, ?_, ?_⟩ <;> simp [mkDec] <;> split_ifs <;> omega
  · exact wf_retarget hz (by omega) (by omega) ins hmz
  · exact wf_retarget hp (by omega) (by omega) ins hmp

/-- Well-formedness of `whilePos j B`. -/
theorem wf_whilePos {r j : Nat} {B : RawRegProg} (hj : j < r) (hB : WFProg r B) :
    WFProg r (whilePos j B) := by
  intro ins hins; rw [whilePos_length]; simp only [whilePos, List.mem_cons] at hins
  rcases hins with rfl | hm
  · refine ⟨by simp [mkDec], by simp [mkDec]; omega, by simp [mkDec], ?_⟩
    simp [mkDec]; split_ifs <;> omega
  · exact wf_retarget hB (by omega) (by omega) ins hm

private theorem installedAt_zero_of_wf {P B : RawRegProg} {r : Nat} (hwf : WFProg r B)
    (hlen : B.length ≤ P.length) (hpre : ∀ k < B.length, P[k]? = B[k]?) :
    InstalledAt P 0 B.length B := by
  refine ⟨hlen, by simpa using hlen, fun k hk => ?_⟩
  rw [Nat.zero_add, hpre k hk, List.getElem?_eq_getElem hk, Option.map_some]
  congr 1
  obtain ⟨_, _, h3, h4⟩ := hwf B[k] (List.getElem_mem hk)
  rcases hins : B[k] with ⟨op, na, nb⟩
  rw [hins] at h3 h4
  dsimp only [retargetInstr, mapTgt] at h3 h4 ⊢
  ext <;> dsimp only <;> split_ifs <;> omega

/-- Any well-formed block `B` is installed inside itself at `(0, B.length)`. -/
theorem inst_self {r : Nat} {B : RawRegProg} (hwf : WFProg r B) : InstalledAt B 0 B.length B :=
  installedAt_zero_of_wf hwf (Nat.le_refl _) fun _ _ => rfl

/-- Transitivity of `InstalledAt` for nested sub-blocks. -/
theorem inst_trans {P B C : RawRegProg} {offP exP offB exB : Nat}
    (hPB : InstalledAt P offP exP B) (hBC : InstalledAt B offB exB C) :
    InstalledAt P (offP + offB) (mapTgt B.length offP exP exB) C := by
  have h1 := hPB.1
  have h2 := hPB.2.1
  have h3 := hBC.1
  have h4 := hBC.2.1
  refine ⟨by dsimp only [mapTgt]; split_ifs <;> omega, by omega, fun k hk => ?_⟩
  have hkB : offB + k < B.length := by omega
  rw [Nat.add_assoc, hPB.2.2 (offB + k) hkB, hBC.2.2 k hk]
  cases hCk : C[k]? with
  | none => rfl
  | some ins =>
    rcases ins with ⟨op, na, nb⟩
    dsimp only [Option.map_some, retargetInstr, mapTgt]
    congr 1; ext <;> dsimp only
    · by_cases hna : na < C.length
      · have : offB + na < B.length := by omega
        simp [hna, this, Nat.add_assoc]
      · simp [hna]
    · by_cases hnb : nb < C.length
      · have : offB + nb < B.length := by omega
        simp [hnb, this, Nat.add_assoc]
      · simp [hnb]

/-- Left sub-block `B₁` is installed inside `seqProg B₁ B₂` at `(0, B₁.length)`. -/
theorem inst_seq_left {r : Nat} {B₁ : RawRegProg} (hwf : WFProg r B₁) (B₂ : RawRegProg) :
    InstalledAt (seqProg B₁ B₂) 0 B₁.length B₁ :=
  installedAt_zero_of_wf hwf (by simp) fun _ hk => by simp only [seqProg, List.getElem?_append_left hk]

/-- Right sub-block `B₂` is installed inside `seqProg B₁ B₂` at `(B₁.length, B₁.length + B₂.length)`. -/
theorem inst_seq_right (B₁ B₂ : RawRegProg) :
    InstalledAt (seqProg B₁ B₂) B₁.length (B₁.length + B₂.length) B₂ := by
  refine ⟨by simp, by simp, fun k hk => ?_⟩
  simp [seqProg, retargetProg, hk]

/-- Loop body `B` is installed inside `whilePos j B` at `(1, 0)`. -/
theorem inst_whilePos (j : Nat) (B : RawRegProg) :
    InstalledAt (whilePos j B) 1 0 B := by
  refine ⟨Nat.zero_le _, by simp [Nat.add_comm], fun k hk => ?_⟩
  rw [Nat.add_comm 1 k]; unfold whilePos; simp [retargetProg, hk]

/-- Zero branch `Bz` is installed inside `branchZero j Bz Bp`. -/
theorem inst_branch_left (j : Nat) (Bz Bp : RawRegProg) :
    InstalledAt (branchZero j Bz Bp) 1 (1 + Bz.length + Bp.length) Bz := by
  refine ⟨by simp, by simp, fun k hk => ?_⟩
  rw [Nat.add_comm 1 k]; unfold branchZero; dsimp only
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [hk])]
  simp [retargetProg, hk]

/-- Positive branch `Bp` is installed inside `branchZero j Bz Bp`. -/
theorem inst_branch_right (j : Nat) (Bz Bp : RawRegProg) :
    InstalledAt (branchZero j Bz Bp) (1 + Bz.length) (1 + Bz.length + Bp.length) Bp := by
  refine ⟨by simp, by simp, fun k hk => ?_⟩
  rw [show 1 + Bz.length + k = (Bz.length + k) + 1 by omega]
  unfold branchZero; dsimp only
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp [retargetProg, hk]

/-- Relocatable block zeroing the contiguous register range `[s .. s + k)`. -/
def clearRangeProg : Nat → Nat → RawRegProg
  | _, 0 => []
  | s, k + 1 => seqProg (clearProg s) (clearRangeProg (s + 1) k)

/-- Well-formedness of `clearProg j`. -/
theorem wf_clear {r j : Nat} (hj : j < r) : WFProg r (clearProg j) :=
  wf_whilePos hj (wf_empty r)

/-- Well-formedness of `moveAdd s d`. -/
theorem wf_moveAdd {r s d : Nat} (hs : s < r) (hd : d < r) : WFProg r (moveAdd s d) :=
  wf_whilePos hs (wf_inc hd)

/-- Well-formedness of `copyAdd s d t`. -/
theorem wf_copyAdd {r s d t : Nat} (hs : s < r) (hd : d < r) (ht : t < r) :
    WFProg r (copyAdd s d t) :=
  wf_seq (wf_clear ht) (wf_seq (wf_whilePos hs (wf_seq (wf_inc hd) (wf_inc ht))) (wf_moveAdd ht hs))

/-- Well-formedness of `copyProg s d t`. -/
theorem wf_copy {r s d t : Nat} (hs : s < r) (hd : d < r) (ht : t < r) :
    WFProg r (copyProg s d t) :=
  wf_seq (wf_clear hd) (wf_copyAdd hs hd ht)

/-- Well-formedness of `incNProg k j`. -/
theorem wf_incN {r j : Nat} (k : Nat) (hj : j < r) : WFProg r (incNProg k j) := by
  induction k with
  | zero => exact wf_empty r
  | succ k ih => exact wf_seq (wf_inc hj) ih

/-- Well-formedness of `clearRangeProg s k` when `s + k ≤ r`. -/
theorem wf_clearRange {r s k : Nat} (h : s + k ≤ r) : WFProg r (clearRangeProg s k) := by
  induction k generalizing s with
  | zero => exact wf_empty r
  | succ k ih => exact wf_seq (wf_clear (by omega)) (ih (by omega))

/-- Well-formedness of `mulProg`. -/
theorem wf_mul {r ra rb rd cnt tmp : Nat}
    (ha : ra < r) (hb : rb < r) (hd : rd < r) (hc : cnt < r) (ht : tmp < r) :
    WFProg r (mulProg ra rb rd cnt tmp) :=
  wf_seq (wf_clear hd) (wf_seq (wf_copy ha hc ht) (wf_whilePos hc (wf_copyAdd hb hd ht)))

/-- Well-formedness of `ltProg`. -/
theorem wf_lt {r ra rb rd ca cb : Nat}
    (ha : ra < r) (hb : rb < r) (hd : rd < r) (hca : ca < r) (hcb : cb < r) :
    WFProg r (ltProg ra rb rd ca cb) :=
  wf_seq (wf_clear hd) (wf_seq (wf_copy ha hca hcb) (wf_seq (wf_copy hb hcb hd)
    (wf_seq (wf_clear hd)
      (wf_seq (wf_whilePos hcb (wf_branchZero hca (wf_seq (wf_inc hd) (wf_clear hcb)) (wf_empty r)))
        (wf_clear hca)))))

/-- Well-formedness of `pairProg`. -/
theorem wf_pair {r ra rb rd s0 s1 s2 : Nat}
    (ha : ra < r) (hb : rb < r) (hd : rd < r) (h0 : s0 < r) (h1 : s1 < r) (h2 : s2 < r) :
    WFProg r (pairProg ra rb rd s0 s1 s2) :=
  wf_seq (wf_lt ha hb h0 h1 h2)
    (wf_branchZero h0
      (wf_seq (wf_mul ha ha hd h1 h2) (wf_seq (wf_copyAdd ha hd h1) (wf_copyAdd hb hd h1)))
      (wf_seq (wf_mul hb hb hd h1 h2) (wf_copyAdd ha hd h1)))

/-- Well-formedness of `unpairStepProg`. -/
theorem wf_unpairStep {r rx ry t0 t1 t2 : Nat}
    (hx : rx < r) (hy : ry < r) (h0 : t0 < r) (h1 : t1 < r) (h2 : t2 < r) :
    WFProg r (unpairStepProg rx ry t0 t1 t2) :=
  wf_seq (wf_lt hx hy h0 h1 h2)
    (wf_branchZero h0
      (wf_seq (wf_lt hy hx h0 h1 h2)
        (wf_branchZero h0
          (wf_seq (wf_inc hx) (wf_seq (wf_copy hx hy h1) (wf_clear hx)))
          (wf_inc hy)))
      (wf_seq (wf_inc hx)
        (wf_seq (wf_lt hx hy h0 h1 h2)
          (wf_branchZero h0 (wf_clear hy) (wf_empty r)))))

/-- Well-formedness of `unpairProg`. -/
theorem wf_unpair {r rz rx ry cnt t0 t1 t2 : Nat}
    (hz : rz < r) (hx : rx < r) (hy : ry < r)
    (hc : cnt < r) (h0 : t0 < r) (h1 : t1 < r) (h2 : t2 < r) :
    WFProg r (unpairProg rz rx ry cnt t0 t1 t2) :=
  wf_seq (wf_clear hx) (wf_seq (wf_clear hy) (wf_seq (wf_clear h1) (wf_seq (wf_clear h2)
    (wf_seq (wf_copy hz hc h0) (wf_whilePos hc (wf_unpairStep hx hy h0 h1 h2))))))

section RegBlockExecV

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Once a configuration `s` has halted (`regStepOptV = 0`), `regRunCfgV` remains fixed at `s`. -/
theorem regRunCfgV_fixed (r : Nat) (prog : RawRegProg) (s d : V)
    (hs : regStepOptV r prog s = 0) : regRunCfgV r prog s d = s := by
  sig1_ind d
  case zero => simp
  case succ d ih => rw [regRunCfgV_succ, ih, regNextV, hs]; simp

/-- If `regRunCfgV r prog c₀ t = c₁` is still active (`≠ 0`), all preceding steps `< t` were active (`RegExecV`). -/
theorem regExecV_of_run_active {r : Nat} {prog : RawRegProg} {c₀ t c₁ : V}
    (hrun : regRunCfgV r prog c₀ t = c₁) (hact : regStepOptV r prog c₁ ≠ 0) :
    RegExecV r prog c₀ t c₁ := by
  refine ⟨hrun, fun u hu h0 => hact ?_⟩
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp (le_of_lt hu)
  rw [← hrun, regRunCfgV_add, regRunCfgV_fixed r prog _ d h0]
  exact h0

/-- Block-level execution predicate from PC `0` to exit PC `B.length` in `t` steps. -/
def BlockExecV (R : Nat) (B : RawRegProg) (regs t regs' : V) : Prop :=
  RegExecV R B ⟪0, regs⟫ t ⟪(B.length : V), regs'⟫

/-- Internal version of `mapTgt` inside `V`. -/
noncomputable def mapTgtV (len off exitTgt : Nat) (q : V) : V :=
  if q < (len : V) then (off : V) + q else (exitTgt : V)

/-- `𝚺ᴬ₁` defining formula for `mapTgtV`. -/
def mapTgtDef (len off exitTgt : Nat) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z q. (q < ↑len ∧ z = ↑off + q) ∨ (¬ q < ↑len ∧ z = ↑exitTgt)”

instance mapTgtV_defined (len off exitTgt : Nat) :
    𝚺ᴬ₁-Function₁[V] (mapTgtV len off exitTgt) via (mapTgtDef len off exitTgt) :=
  .mk fun v => by
    rw [Matrix.fun_eq_vec_two v]
    by_cases hq : v 1 < (len : V) <;>
      simp [mapTgtDef, mapTgtV, hq, numeral_eq_natCast]
instance mapTgtV_definable (len off exitTgt : Nat) :
    𝚺ᴬ₁-Function₁[V] (mapTgtV len off exitTgt) :=
  (mapTgtV_defined len off exitTgt).to_definable

private theorem mapTgtV_natCast (len off exitTgt q : Nat) :
    mapTgtV (V := V) len off exitTgt (q : V) = (mapTgt len off exitTgt q : V) := by
  unfold mapTgtV mapTgt
  by_cases hq : q < len
  · have hqV : (q : V) < (len : V) := by exact_mod_cast hq
    simp [hq, hqV]
  · have hqV : ¬ ((q : V) < (len : V)) := by exact_mod_cast hq
    simp [hq, hqV]

private noncomputable def liftCfgV (len off exitTgt : Nat) (c : V) : V :=
  ⟪mapTgtV len off exitTgt (π₁ c), π₂ c⟫

private instance liftCfgV_definable (len off exitTgt : Nat) :
    𝚺ᴬ₁-Function₁[V] (liftCfgV len off exitTgt) := by
  unfold liftCfgV; fast_s1

private theorem installedAt_stepV {P B : RawRegProg} {off exitTgt R : Nat}
    (hinst : InstalledAt P off exitTgt B) {c : V} (hact : regStepOptV R B c ≠ 0) :
    regStepOptV R P (liftCfgV B.length off exitTgt c) ≠ 0 ∧
    regNextV R P (liftCfgV B.length off exitTgt c) =
      liftCfgV B.length off exitTgt (regNextV R B c) := by
  rcases regStepOptV_pc_cases R B c with ⟨pc, hpc, hpc_eq⟩ | h0
  · have hc : c = ⟪(pc : V), π₂ c⟫ := by rw [← hpc_eq, pair_unpair]
    have hmap : mapTgtV B.length off exitTgt (π₁ c) = ((off + pc : Nat) : V) := by
      rw [hpc_eq, mapTgtV_natCast]; simp [mapTgt, hpc]
    have hl : liftCfgV B.length off exitTgt c = ⟪((off + pc : Nat) : V), π₂ c⟫ := by
      simp [liftCfgV, hmap]
    have hgetP := hinst.2.2 pc hpc
    rw [List.getElem?_eq_getElem hpc] at hgetP
    have hluB : regStepOptV R B c = execInstrOptV R B[pc] (π₂ c) := by
      conv_lhs => rw [hc]
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    have hluP : regStepOptV R P (liftCfgV B.length off exitTgt c) =
        execInstrOptV R (retargetInstr B.length off exitTgt B[pc]) (π₂ c) := by
      rw [hl, regStepOptV_lookup_nat, hgetP]; rfl
    rcases hins : B[pc] with ⟨op, na, nb⟩
    rw [hins] at hluB hluP
    have hf : instrHalts R op = false := by
      cases hh : instrHalts R op
      · rfl
      · rw [hluB, execInstrOptV] at hact; simp [hh] at hact
    refine ⟨?_, ?_⟩
    · rw [hluP]; dsimp only [retargetInstr, execInstrOptV]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : op % 2 = 1
      · simp [hm]
      · by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0 <;> simp [hm, hz]
    · unfold regNextV
      rw [hluP, hluB]
      dsimp only [retargetInstr, execInstrOptV]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : op % 2 = 1
      · simp [hm, liftCfgV, mapTgtV_natCast]
      · by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0 <;>
          simp [hm, hz, liftCfgV, mapTgtV_natCast]
  · exact absurd h0 hact

/-- Lifting any `RegExecV` of sub-block `B` into host program `P` via `InstalledAt`. -/
theorem installedAt_execV_aux {P B : RawRegProg} {off exitTgt R : Nat}
    (hinst : InstalledAt P off exitTgt B) {c₀ t cf : V}
    (hex : RegExecV R B c₀ t cf) :
    RegExecV R P (liftCfgV B.length off exitTgt c₀) t (liftCfgV B.length off exitTgt cf) := by
  have hloop : ∀ k : V, t < k ∨
      regRunCfgV R P (liftCfgV B.length off exitTgt c₀) k =
        liftCfgV B.length off exitTgt (regRunCfgV R B c₀ k) := by
    intro k
    sig1_ind k
    case zero => exact Or.inr (by simp)
    case succ k ih =>
      by_cases hkt : k < t
      · right
        rcases ih with hgt | heq
        · exact False.elim ((not_lt_of_ge (le_of_lt hkt)) hgt)
        · rw [regRunCfgV_succ, regRunCfgV_succ, heq]
          exact (installedAt_stepV hinst (hex.2 k hkt)).2
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hkt))
  refine ⟨?_, fun u hu => ?_⟩
  · rcases hloop t with hgt | heq
    · exact False.elim (Arithmetic.lt_irrefl t hgt)
    · rw [heq, hex.1]
  · rcases hloop u with hgt | heq
    · exact False.elim ((not_lt_of_ge (le_of_lt hu)) hgt)
    · rw [heq]; exact (installedAt_stepV hinst (hex.2 u hu)).1

/-- Lifting a full `BlockExecV` of sub-block `B` into host program `P` from `entryAt` to `exitTgt`. -/
theorem installedAt_execV {P B : RawRegProg} {off exitTgt R : Nat}
    (hinst : InstalledAt P off exitTgt B) {regs t regs' : V}
    (hex : BlockExecV R B regs t regs') :
    RegExecV R P ⟪(entryAt off exitTgt B : V), regs⟫ t ⟪(exitTgt : V), regs'⟫ := by
  have h := installedAt_execV_aux hinst hex
  have h0 : liftCfgV B.length off exitTgt ⟪0, regs⟫ = ⟪(entryAt off exitTgt B : V), regs⟫ := by
    have : ((0 : Nat) : V) = 0 := Nat.cast_zero
    rw [← this]
    simp only [liftCfgV, pi₁_pair, pi₂_pair, mapTgtV_natCast]
    congr 1; apply congrArg (Nat.cast : Nat → V)
    unfold mapTgt entryAt; split_ifs <;> omega
  have h1 : liftCfgV B.length off exitTgt ⟪(B.length : V), regs'⟫ = ⟪(exitTgt : V), regs'⟫ := by
    simp [liftCfgV, mapTgtV_natCast, mapTgt]
  rwa [h0, h1] at h

/-- Execution specification of the empty block `[]` (`0` steps, registers unchanged). -/
theorem empty_execV (R : Nat) (regs : V) : BlockExecV R [] regs 0 regs := by
  simpa [BlockExecV] using RegExecV.refl R [] ⟪0, regs⟫

private theorem instrHalts_mkInc {R j : Nat} (hj : j < R) : instrHalts R (2 * j + 1) = false := by
  rw [instrHalts_eq_false_iff]; omega

private theorem instrHalts_mkDec {R j : Nat} (hj : j < R) : instrHalts R (2 * j + 2) = false := by
  rw [instrHalts_eq_false_iff]; omega

private theorem div_mkInc (j : Nat) : (2 * j + 1 - 1) / 2 = j := by simp
private theorem div_mkDec (j : Nat) : (2 * j + 1) / 2 = j := by omega

/-- Execution specification of `incProg j` (`1` step, increments register `j`). -/
theorem incProg_execV {R j : Nat} (hj : j < R) (regs : V) :
    BlockExecV R (incProg j) regs 1 (regSet j (regGet j regs + 1) regs) := by
  apply RegExecV.step
  have h0 : (0 : V) = ((0 : Nat) : V) := rfl
  rw [h0, regStepOptV_lookup_nat]
  have hm : (2 * j + 1) % 2 = 1 := by omega
  simp [incProg, mkInc, execInstrOptV, instrHalts_mkInc hj, hm]

/-- Execution composition theorem for `seqProg B₁ B₂`. -/
theorem seqProg_execV {R : Nat} {B₁ B₂ : RawRegProg} {regs t₁ regs₁ t₂ regs₂ : V}
    (hwf₁ : WFProg R B₁)
    (h₁ : BlockExecV R B₁ regs t₁ regs₁) (h₂ : BlockExecV R B₂ regs₁ t₂ regs₂) :
    BlockExecV R (seqProg B₁ B₂) regs (t₁ + t₂) regs₂ := by
  have hl₁ := installedAt_execV (inst_seq_left hwf₁ B₂) h₁
  have hl₂ := installedAt_execV (inst_seq_right B₁ B₂) h₂
  have he₁ : entryAt 0 B₁.length B₁ = 0 := by unfold entryAt; split_ifs <;> omega
  have he₂ : entryAt B₁.length (B₁.length + B₂.length) B₂ = B₁.length := by
    unfold entryAt; split_ifs <;> omega
  rw [he₁, Nat.cast_zero] at hl₁
  rw [he₂] at hl₂
  simpa [BlockExecV, seqProg_length] using hl₁.trans hl₂

/-- Execution specification of `branchZero j Bz Bp` on the zero branch (`regGet j regs = 0`). -/
theorem branchZero_execV_zero {R j : Nat} {Bz Bp : RawRegProg} {regs tz regs' : V}
    (hj : j < R) (hz : regGet j regs = 0) (hb : BlockExecV R Bz regs tz regs') :
    BlockExecV R (branchZero j Bz Bp) regs (1 + tz) regs' := by
  have hs1 : RegExecV R (branchZero j Bz Bp) ⟪0, regs⟫ 1
      ⟪(entryAt 1 (1 + Bz.length + Bp.length) Bz : V), regs⟫ := by
    apply RegExecV.step
    have h0 : (0 : V) = ((0 : Nat) : V) := rfl
    rw [h0, regStepOptV_lookup_nat]
    have hm : (2 * j + 2) % 2 = 0 := by omega
    simp [branchZero, mkDec, execInstrOptV, instrHalts_mkDec hj, hm, div_mkDec, hz, entryAt]
  have hs2 := installedAt_execV (inst_branch_left j Bz Bp) hb
  simpa [BlockExecV, branchZero_length] using hs1.trans hs2

/-- Execution specification of `branchZero j Bz Bp` on the positive branch (`regGet j regs ≠ 0`). -/
theorem branchZero_execV_pos {R j : Nat} {Bz Bp : RawRegProg} {regs tp regs' : V}
    (hj : j < R) (hp : regGet j regs ≠ 0)
    (hb : BlockExecV R Bp (regSet j (regGet j regs - 1) regs) tp regs') :
    BlockExecV R (branchZero j Bz Bp) regs (1 + tp) regs' := by
  have hs1 : RegExecV R (branchZero j Bz Bp) ⟪0, regs⟫ 1
      ⟪(entryAt (1 + Bz.length) (1 + Bz.length + Bp.length) Bp : V),
        regSet j (regGet j regs - 1) regs⟫ := by
    apply RegExecV.step
    have h0 : (0 : V) = ((0 : Nat) : V) := rfl
    rw [h0, regStepOptV_lookup_nat]
    have hm : (2 * j + 2) % 2 = 0 := by omega
    simp [branchZero, mkDec, execInstrOptV, instrHalts_mkDec hj, hm, div_mkDec, hp, entryAt]
  have hs2 := installedAt_execV (inst_branch_right j Bz Bp) hb
  simpa [BlockExecV, branchZero_length] using hs1.trans hs2

private theorem whilePos_head_zero {R j : Nat} (B : RawRegProg) (hj : j < R) {regs : V}
    (hz : regGet j regs = 0) :
    regStepOptV R (whilePos j B) ⟪0, regs⟫ = ⟪((B.length + 1 : Nat) : V), regs⟫ + 1 := by
  have h0 : (0 : V) = ((0 : Nat) : V) := rfl
  rw [h0, regStepOptV_lookup_nat]
  have hm : (2 * j + 2) % 2 = 0 := by omega
  simp [whilePos, mkDec, execInstrOptV, instrHalts_mkDec hj, hm, div_mkDec, hz]

private theorem whilePos_head_pos {R j : Nat} (B : RawRegProg) (hj : j < R) {regs : V}
    (hp : regGet j regs ≠ 0) :
    regStepOptV R (whilePos j B) ⟪0, regs⟫ =
      ⟪(entryAt 1 0 B : V), regSet j (regGet j regs - 1) regs⟫ + 1 := by
  have h0 : (0 : V) = ((0 : Nat) : V) := rfl
  rw [h0, regStepOptV_lookup_nat]
  have hm : (2 * j + 2) % 2 = 0 := by omega
  simp [whilePos, mkDec, execInstrOptV, instrHalts_mkDec hj, hm, div_mkDec, hp, entryAt]

/-- General `𝚺ᴬ₁`-inductive loop invariant theorem for `whilePos j B` over `N` iterations in `V`. -/
theorem whilePos_loop_execV {R j : Nat} {B : RawRegProg} (hj : j < R)
    (st : V → V) [𝚺ᴬ₁-Function₁[V] st] (N : V)
    (hbody : ∀ k < N, regGet j (st k) ≠ 0 ∧
      ∃ tb, BlockExecV R B (regSet j (regGet j (st k) - 1) (st k)) tb (st (k + 1)))
    (hend : regGet j (st N) = 0) :
    ∃ t : V, N + 1 ≤ t ∧ BlockExecV R (whilePos j B) (st 0) t (st N) := by
  have hloop : ∀ k : V, N < k ∨
      ∃ t : V, k ≤ t ∧ regRunCfgV R (whilePos j B) ⟪0, st 0⟫ t = ⟪0, st k⟫ := by
    intro k
    sig1_ind k
    case zero => exact Or.inr ⟨0, le_refl 0, by simp⟩
    case succ k ih =>
      by_cases hk : k < N
      · right
        rcases ih with hgt | ⟨t, hkt, hrun⟩
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · obtain ⟨hp, tb, hB⟩ := hbody k hk
          have hs1 := RegExecV.step (whilePos_head_pos B hj hp)
          have hs2 := installedAt_execV (inst_whilePos j B) hB
          rw [Nat.cast_zero] at hs2
          have hstep := hs1.trans hs2
          refine ⟨t + (1 + tb), ?_, ?_⟩
          · calc k + 1 ≤ t + 1 := add_le_add hkt (le_refl 1)
              _ ≤ t + (1 + tb) := add_le_add (le_refl t) le_self_add
          · rw [regRunCfgV_add, hrun, hstep.1]
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  rcases hloop N with hgt | ⟨t, hNt, hrun⟩
  · exact False.elim (Arithmetic.lt_irrefl N hgt)
  · have hsz := whilePos_head_zero B hj hend
    have hex0 := regExecV_of_run_active hrun (by rw [hsz]; exact add_one_ne_zero_V _)
    exact ⟨t + 1, add_le_add hNt (le_refl 1),
      by simpa [BlockExecV, whilePos_length] using hex0.trans (RegExecV.step hsz)⟩

/-- Step-bounded loop invariant theorem for `whilePos j B` when each iteration takes `≤ stepBnd` steps. -/
theorem whilePos_loop_bounded_execV {R j : Nat} {B : RawRegProg} (hj : j < R)
    (st : V → V) [𝚺ᴬ₁-Function₁[V] st] (N stepBnd : V)
    (hbody : ∀ k < N, regGet j (st k) ≠ 0 ∧
      ∃ tb, tb ≤ stepBnd ∧ BlockExecV R B (regSet j (regGet j (st k) - 1) (st k)) tb (st (k + 1)))
    (hend : regGet j (st N) = 0) :
    ∃ t : V, N + 1 ≤ t ∧ t ≤ N * (1 + stepBnd) + 1 ∧
      BlockExecV R (whilePos j B) (st 0) t (st N) := by
  have hloop : ∀ k : V, N < k ∨
      ∃ t : V, k ≤ t ∧ t ≤ k * (1 + stepBnd) ∧
        regRunCfgV R (whilePos j B) ⟪0, st 0⟫ t = ⟪0, st k⟫ := by
    intro k
    sig1_ind k
    case zero => exact Or.inr ⟨0, le_refl 0, by simp, by simp⟩
    case succ k ih =>
      by_cases hk : k < N
      · right
        rcases ih with hgt | ⟨t, hkt, hthi, hrun⟩
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · obtain ⟨hp, tb, htb, hB⟩ := hbody k hk
          have hs1 := RegExecV.step (whilePos_head_pos B hj hp)
          have hs2 := installedAt_execV (inst_whilePos j B) hB
          rw [Nat.cast_zero] at hs2
          have hstep := hs1.trans hs2
          refine ⟨t + (1 + tb), ?_, ?_, ?_⟩
          · calc k + 1 ≤ t + 1 := add_le_add hkt (le_refl 1)
              _ ≤ t + (1 + tb) := add_le_add (le_refl t) le_self_add
          · calc t + (1 + tb) ≤ k * (1 + stepBnd) + (1 + stepBnd) :=
                add_le_add hthi (add_le_add (le_refl 1) htb)
              _ = (k + 1) * (1 + stepBnd) := by oring
          · rw [regRunCfgV_add, hrun, hstep.1]
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  rcases hloop N with hgt | ⟨t, hNt, hthi, hrun⟩
  · exact False.elim (Arithmetic.lt_irrefl N hgt)
  · have hsz := whilePos_head_zero B hj hend
    have hex0 := regExecV_of_run_active hrun (by rw [hsz]; exact add_one_ne_zero_V _)
    exact ⟨t + 1, add_le_add hNt (le_refl 1), add_le_add hthi (le_refl 1),
      by simpa [BlockExecV, whilePos_length] using hex0.trans (RegExecV.step hsz)⟩

/-- Extensionality for register tuples with vanishing tail `regDrop m = 0`. -/
theorem regs_ext_of_drop {m : Nat} {s₁ s₂ : V}
    (hd₁ : regDrop m s₁ = 0) (hd₂ : regDrop m s₂ = 0)
    (hget : ∀ i < m, regGet i s₁ = regGet i s₂) : s₁ = s₂ := by
  induction m generalizing s₁ s₂ with
  | zero => exact hd₁.trans hd₂.symm
  | succ m ih =>
    have h0 : π₁ s₁ = π₁ s₂ := hget 0 (Nat.zero_lt_succ m)
    have htl : π₂ s₁ = π₂ s₂ := ih hd₁ hd₂ fun i hi =>
      hget (i + 1) (Nat.succ_lt_succ hi)
    rw [← pair_unpair s₁, ← pair_unpair s₂, h0, htl]

/-- Setting register `j` back to `regGet j s` leaves `s` unchanged. -/
theorem regSet_self_eq (j : Nat) (s : V) : regSet j (regGet j s) s = s := by
  induction j generalizing s with
  | zero => simp [regSet, regGet]
  | succ j ih => simp [regSet, regGet, ih]

/-- Repeated `regSet` on the same register `j` overwrites the earlier value. -/
theorem regSet_overwrite (j : Nat) (v₁ v₂ s : V) :
    regSet j v₁ (regSet j v₂ s) = regSet j v₁ s := by
  induction j generalizing s with
  | zero => simp [regSet]
  | succ j ih => simp [regSet, ih]

/-- `regSet` operations on distinct registers `i ≠ j` commute. -/
theorem regSet_comm {i j : Nat} (hne : i ≠ j) (u v s : V) :
    regSet i u (regSet j v s) = regSet j v (regSet i u s) := by
  induction i generalizing j s with
  | zero =>
    cases j with
    | zero => exact absurd rfl hne
    | succ j => simp [regSet]
  | succ i ih =>
    cases j with
    | zero => simp [regSet]
    | succ j => simp [regSet, ih (fun h => hne (congrArg Nat.succ h))]

/-- Combined `regGet i (regSet j v s) = if i = j then v else regGet i s` law. -/
theorem regGet_regSet_eq (i j : Nat) (v s : V) :
    regGet i (regSet j v s) = if i = j then v else regGet i s := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, regGet_regSet_ne h]

section RegNormMeta
open Lean Meta Elab Tactic
private partial def collectNeqLt (e ty : Expr)
    (acc : Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr)) :
    MetaM (Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  if let some (_, a, b) := ty.ne? then return (acc.1.push (a, b, e), acc.2.1, acc.2.2)
  if let some p := ty.not? then if let some (_, a, b) := p.eq? then return (acc.1.push (a, b, e), acc.2.1, acc.2.2)
  let ty ← whnfR ty
  if ty.isAppOfArity ``And 2 then
    collectNeqLt (← mkAppM ``And.right #[e]) ty.appArg! (← collectNeqLt (← mkAppM ``And.left #[e]) ty.appFn!.appArg! acc)
  else if ty.isAppOfArity ``LT.lt 4 then
    let a := ty.appFn!.appArg!
    if (← inferType a).isConstOf ``Nat then return (acc.1, acc.2.1.push (a, ty.appArg!, e), acc.2.2) else return acc
  else if ty.isAppOfArity ``LE.le 4 then
    let a := ty.appFn!.appArg!
    if (← inferType a).isConstOf ``Nat then return (acc.1, acc.2.1, acc.2.2.push (a, ty.appArg!, e)) else return acc
  else return acc
private partial def reachLt (lts : Array (Expr × Expr × Expr)) (depth : Nat) (src tgt : Expr) (visited : Array Expr) : MetaM (Option Expr) := do
  if depth == 0 then return none
  for (a, b, pf) in lts do
    if ← isDefEq a src then
      if ← isDefEq b tgt then return some pf
      if !(← visited.anyM (fun v => isDefEq v b)) then
        if let some rest ← reachLt lts (depth - 1) b tgt (visited.push b) then return some (← mkAppM ``Nat.lt_trans #[pf, rest])
  return none
private def getNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit?
  else none
private def splitAddConst (e : Expr) : Expr × Nat :=
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if let some c := getNatLit? e.appArg! then (e.appFn!.appArg!, c) else (e, 0)
  else (e, 0)
private def mkLtAddConst (base : Expr) (c1 : Nat) (e1 e2 : Expr) : MetaM Expr := do
  if c1 == 0 then
    let kExpr := e2.consumeMData.appArg!
    mkAppOptM ``Nat.lt_add_of_pos_right #[some kExpr, some base, some (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, kExpr]))]
  else
    let hlt ← mkDecideProof (← mkAppM ``LT.lt #[e1.consumeMData.appArg!, e2.consumeMData.appArg!])
    mkAppM ``Nat.add_lt_add_left #[hlt, base]
private def tryLtToAdd (lts les : Array (Expr × Expr × Expr)) (i j : Expr) : MetaM (Option Expr) := do
  let (bj, cj) := splitAddConst j
  if let some hlt ← reachLt lts 8 i j #[i] then return some hlt
  if cj > 0 then
    if let some hlt ← reachLt lts 8 i bj #[i] then
      return some (← mkAppM ``Nat.lt_of_lt_of_le #[hlt, mkApp2 (mkConst ``Nat.le_add_right) bj j.consumeMData.appArg!])
  for (a, b, hle) in les do
    if ← isDefEq b j then
      if let (some ni, some na) := (getNatLit? i, getNatLit? a) then
        if ni < na then return some (← mkAppM ``Nat.lt_of_lt_of_le #[← mkDecideProof (← mkAppM ``LT.lt #[i, a]), hle])
      let (ba, ca) := splitAddConst a
      if ca > 0 then
        if let some hlt ← reachLt lts 8 i ba #[i] then
          let hle1 := mkApp2 (mkConst ``Nat.le_add_right) ba a.consumeMData.appArg!
          return some (← mkAppM ``Nat.lt_of_lt_of_le #[← mkAppM ``Nat.lt_of_lt_of_le #[hlt, hle1], hle])
      if let some hlt ← reachLt lts 8 i a #[i] then return some (← mkAppM ``Nat.lt_of_lt_of_le #[hlt, hle])
      let (bi, ci) := splitAddConst i
      if ci < ca then if ← isDefEq bi ba then return some (← mkAppM ``Nat.lt_of_lt_of_le #[← mkLtAddConst bi ci i a, hle])
  return none
private def regIdxLt (j i : Expr) : Bool :=
  match getNatLit? j, getNatLit? i with
  | some nj, some ni => nj < ni
  | some _, none => true
  | none, some _ => false
  | none, none => Expr.quickLt j i
private def findNeqProof (i j : Expr) : MetaM (Option Expr) := do
  let i := (← instantiateMVars i).consumeMData
  let j := (← instantiateMVars j).consumeMData
  if let (some ni, some nj) := (getNatLit? i, getNatLit? j) then
    if ni != nj then return some (← mkDecideProof (← mkAppM ``Ne #[i, j]))
  let (b1, c1) := splitAddConst i; let (b2, c2) := splitAddConst j
  if c1 != c2 then
    if ← isDefEq b1 b2 then
      if c1 < c2 then return some (← mkAppM ``Nat.ne_of_lt #[← mkLtAddConst b1 c1 i j])
      else return some (← mkAppM ``Nat.ne_of_gt #[← mkLtAddConst b2 c2 j i])
  let mut acc : Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr) := (#[], #[], #[])
  for ldecl in (← getLCtx) do if !ldecl.isImplementationDetail then acc ← collectNeqLt ldecl.toExpr ldecl.type acc
  for (a, b, pf) in acc.1 do
    if (← isDefEq a i) && (← isDefEq b j) then return some pf
    if (← isDefEq a j) && (← isDefEq b i) then return some (← mkAppM ``Ne.symm #[pf])
  if let some hlt ← tryLtToAdd acc.2.1 acc.2.2 i j then return some (← mkAppM ``Nat.ne_of_lt #[hlt])
  if let some hgt ← tryLtToAdd acc.2.1 acc.2.2 j i then return some (← mkAppM ``Nat.ne_of_gt #[hgt])
  return none
private partial def unfoldRegLet (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isLet then return ← unfoldRegLet (e.letBody!.instantiate1 e.letValue!)
  if e.isFVar then if let some val := (← e.fvarId!.getDecl).value? then return ← unfoldRegLet val
  let e' ← whnfR e
  if e'.isAppOfArity ``regSet 6 then return e'
  if e'.isLet then return ← unfoldRegLet (e'.letBody!.instantiate1 e'.letValue!)
  if e'.isFVar then if let some val := (← e'.fvarId!.getDecl).value? then return ← unfoldRegLet val
  return e'
private partial def insertRegSet (fnConst V instOR instI i u s : Expr) : MetaM (Expr × Expr) := do
  let s ← unfoldRegLet s
  if s.isAppOfArity ``regSet 6 then
    let args := s.getAppArgs; let j := args[3]!; let v := args[4]!; let t := args[5]!
    if ← isDefEq i j then return (mkAppN fnConst #[V, instOR, instI, i, u, t], ← mkAppM ``regSet_overwrite #[i, u, v, t])
    if regIdxLt j i then
      if let some hne ← findNeqProof i j then
        let (t', ht') ← insertRegSet fnConst V instOR instI i u t
        let pfStep ← mkAppM ``regSet_comm #[hne, u, v, t]
        let pfCongr ← mkCongrArg (mkAppN fnConst #[V, instOR, instI, j, v]) ht'
        return (mkAppN fnConst #[V, instOR, instI, j, v, t'], ← mkEqTrans pfStep pfCongr)
  let base := mkAppN fnConst #[V, instOR, instI, i, u, s]
  return (base, ← mkEqRefl base)
private partial def normRegSetExpr (e : Expr) : MetaM (Expr × Expr) := do
  let e' ← unfoldRegLet e
  if e'.isAppOfArity ``regSet 6 then
    let fnConst := e'.getAppFn; let args := e'.getAppArgs
    let V := args[0]!; let instOR := args[1]!; let instI := args[2]!; let i := args[3]!; let u := args[4]!; let s := args[5]!
    let (s', hs) ← normRegSetExpr s
    let (res, hins) ← insertRegSet fnConst V instOR instI i u s'
    return (res, ← mkEqTrans (← mkCongrArg (mkAppN fnConst #[V, instOR, instI, i, u]) hs) hins)
  return (e', ← mkEqRefl e')
private partial def normRegGetAux (normAll : Expr → MetaM (Expr × Option Expr))
    (fn : Expr) (p3 : Array Expr) (i s : Expr) : MetaM (Expr × Option Expr) := do
  let s ← unfoldRegLet s
  if s.isAppOfArity ``regSet 6 then
    let args := s.getAppArgs; let j := args[3]!; let v := args[4]!; let t := args[5]!
    if ← isDefEq i j then
      let (v', opfv) ← normAll v
      if let some pfv := opfv then return (v', some (← mkEqTrans (← mkAppM ``regGet_regSet_self #[i, v, t]) pfv))
      return (v, some (← mkAppM ``regGet_regSet_self #[i, v, t]))
    if let some hne ← findNeqProof i j then
      let pf1 ← mkAppM ``regGet_regSet_ne #[hne, v, t]
      let (res, opf2) ← normRegGetAux normAll fn p3 i t
      if let some pf2 := opf2 then return (res, some (← mkEqTrans pf1 pf2))
      return (mkAppN fn (p3 ++ #[i, t]), some pf1)
  return (mkAppN fn (p3 ++ #[i, s]), none)
private partial def normAllRegGets (e : Expr) : MetaM (Expr × Option Expr) := do
  let ec := e.consumeMData
  if ec.isAppOfArity ``regGet 5 then
    let args := ec.getAppArgs
    let (res, opf) ← normRegGetAux normAllRegGets ec.getAppFn args[:3].toArray args[3]! args[4]!
    if let some pf := opf then return (res, some pf)
    return (e, none)
  if ec.isApp then
    let f := ec.appFn!; let a := ec.appArg!
    if (← whnf (← inferType f)).isArrow then
      let (f', pfF) ← normAllRegGets f; let (a', pfA) ← normAllRegGets a
      match pfF, pfA with
      | none, none => return (e, none)
      | some hf, none => return (mkApp f' a, some (← mkCongrFun hf a))
      | none, some ha => return (mkApp f a', some (← mkCongrArg f ha))
      | some hf, some ha => return (mkApp f' a', some (← mkCongr hf ha))
  return (e, none)
private def reggetNormImpl : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (_, some pf) ← normAllRegGets ty | throwError "regget_norm: nothing simplified"
    let ty' := (← inferType pf).appArg!
    let m ← mkFreshExprSyntheticOpaqueMVar ty'
    g.assign (← mkEqMPR pf m)
    try m.mvarId!.refl; replaceMainGoal [] catch _ => replaceMainGoal [m.mvarId!]
private def regsetNormImpl : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, rhs) := ty.eq? | throwError "regset_norm: expected equality"
    let (lhs', hl) ← normRegSetExpr lhs; let (rhs', hr) ← normRegSetExpr rhs
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs' rhs')
    g.assign (← mkEqTrans hl (← mkEqTrans m (← mkEqSymm hr)))
    if ← isDefEq lhs' rhs' then m.mvarId!.refl; replaceMainGoal [] else replaceMainGoal [m.mvarId!]
end RegNormMeta
local elab "regset_norm" : tactic => regsetNormImpl
local elab "regget_norm" : tactic => reggetNormImpl

/-- General extensionality for register tuples sharing `regDrop m` and all entries `< m`. -/
theorem regs_eq_of_drop_eq (m : Nat) {s₁ s₂ : V}
    (hd : regDrop m s₁ = regDrop m s₂)
    (hget : ∀ i < m, regGet i s₁ = regGet i s₂) : s₁ = s₂ := by
  induction m generalizing s₁ s₂ with
  | zero => exact hd
  | succ m ih =>
    have h0 : π₁ s₁ = π₁ s₂ := hget 0 (Nat.zero_lt_succ m)
    have htl : π₂ s₁ = π₂ s₂ := ih hd fun i hi =>
      hget (i + 1) (Nat.succ_lt_succ hi)
    rw [← pair_unpair s₁, ← pair_unpair s₂, h0, htl]

/-- Executing any `R`-register block preserves `regDrop m = 0` for `R ≤ m`. -/
theorem blockExecV_regDrop {R m : Nat} {B : RawRegProg} {regs t regs' : V}
    (hrm : R ≤ m) (hd : regDrop m regs = 0) (hex : BlockExecV R B regs t regs') :
    regDrop m regs' = 0 := by
  have h2 := regDrop_regRunCfgV_of_le hrm B ⟪0, regs⟫ (by simpa using hd) t
  rwa [hex.1, pi₂_pair] at h2

/-- Exact execution specification of `clearProg j` in `regGet j regs + 1` steps. -/
theorem clearProg_execV {R j : Nat} (hj : j < R) (regs : V) :
    BlockExecV R (clearProg j) regs (regGet j regs + 1) (regSet j 0 regs) := by
  let v := regGet j regs
  let st : V → V := fun k => regSet j (v - k) regs
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := by unfold st; fast_s1
  obtain ⟨t, hlo, hhi, hex⟩ := whilePos_loop_bounded_execV (R := R) (j := j) (B := []) hj st v 0
    (fun k hk => ⟨by dsimp only [st]; rw [regGet_regSet_self]; exact ne_of_gt (tsub_pos_of_lt hk),
      0, le_refl 0, by
      dsimp only [st]
      rw [regGet_regSet_self, regSet_overwrite, Arithmetic.sub_sub]
      exact empty_execV R _⟩)
    (by dsimp only [st]; simp)
  have ht : t = v + 1 := le_antisymm (by simpa using hhi) hlo
  have hs0 : st 0 = regs := by dsimp only [st]; simp [v, regSet_self_eq]
  have hsv : st v = regSet j 0 regs := by dsimp only [st]; simp
  rwa [ht, hs0, hsv] at hex

/-- Step-bounded execution specification of `moveAdd s d` in `≤ 2 * regGet s regs + 1` steps. -/
theorem moveAdd_execV {R s d : Nat} (hs : s < R) (hd : d < R) (hsd : s ≠ d) (regs : V) :
    ∃ t : V, t ≤ 2 * regGet s regs + 1 ∧
      BlockExecV R (moveAdd s d) regs t (regSet s 0 (regSet d (regGet d regs + regGet s regs) regs)) := by
  let vs := regGet s regs
  let vd := regGet d regs
  let st : V → V := fun k => regSet s (vs - k) (regSet d (vd + k) regs)
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := by dsimp only [st]; fast_s1
  obtain ⟨t, _, hhi, hex⟩ := whilePos_loop_bounded_execV (R := R) (j := s) (B := incProg d) hs st vs 1
    (fun k hk => ⟨by dsimp only [st]; rw [regGet_regSet_self]; exact ne_of_gt (tsub_pos_of_lt hk),
      1, le_refl 1, by
      dsimp only [st]
      rw [regGet_regSet_self, regSet_overwrite, Arithmetic.sub_sub]
      have hi := incProg_execV (R := R) hd (regSet s (vs - (k + 1)) (regSet d (vd + k) regs))
      rw [regGet_regSet_ne hsd.symm, regGet_regSet_self, regSet_comm hsd.symm,
        regSet_overwrite, add_assoc] at hi
      exact hi⟩)
    (by dsimp only [st]; simp)
  have hs0 : st 0 = regs := by
    dsimp only [st]; simp [vs, vd, regSet_self_eq]
  have hsv : st vs = regSet s 0 (regSet d (vd + vs) regs) := by dsimp only [st]; simp
  rw [hs0, hsv] at hex
  exact ⟨t, by calc t ≤ vs * (1 + 1) + 1 := hhi
    _ = 2 * vs + 1 := by oring, hex⟩

/-- Step-bounded execution specification of `copyAdd s d t` in `≤ regGet t + 5 * regGet s + 3` steps. -/
theorem copyAdd_bounded_execV {R s d t : Nat} (hs : s < R) (hd : d < R) (ht : t < R)
    (hsd : s ≠ d) (hst : s ≠ t) (hdt : d ≠ t) (regs : V) :
    ∃ u : V, u ≤ regGet t regs + 5 * regGet s regs + 3 ∧
      BlockExecV R (copyAdd s d t) regs u
        (regSet t 0 (regSet d (regGet d regs + regGet s regs) regs)) := by
  let vs := regGet s regs
  let vd := regGet d regs
  let r0 := regSet t 0 regs
  have hc1 := clearProg_execV (R := R) ht regs
  let B_in := seqProg (incProg d) (incProg t)
  let st : V → V := fun k => regSet s (vs - k) (regSet d (vd + k) (regSet t k r0))
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := by dsimp only [st]; fast_s1
  obtain ⟨u2, _, hu2, hex2⟩ := whilePos_loop_bounded_execV (R := R) (j := s) (B := B_in) hs st vs 2
    (fun k hk => ⟨by dsimp only [st]; rw [regGet_regSet_self]; exact ne_of_gt (tsub_pos_of_lt hk),
      1 + 1, by norm_num, by
      dsimp only [st]
      rw [regGet_regSet_self, regSet_overwrite, Arithmetic.sub_sub]
      let rk := regSet s (vs - (k + 1)) (regSet d (vd + k) (regSet t k r0))
      have h1 := incProg_execV (R := R) hd rk
      have h2 := incProg_execV (R := R) ht (regSet d (regGet d rk + 1) rk)
      have h12 := seqProg_execV (wf_inc hd) h1 h2
      have heq : regSet t (regGet t (regSet d (regGet d rk + 1) rk) + 1)
          (regSet d (regGet d rk + 1) rk) =
          regSet s (vs - (k + 1)) (regSet d (vd + (k + 1)) (regSet t (k + 1) r0)) := by
        dsimp only [rk]
        rw [regGet_regSet_ne hsd.symm, regGet_regSet_self,
          regGet_regSet_ne hdt.symm, regGet_regSet_ne hst.symm, regGet_regSet_ne hdt.symm,
          regGet_regSet_self, regSet_comm hsd.symm, regSet_overwrite,
          regSet_comm hst.symm, regSet_comm hdt.symm, regSet_overwrite, ← add_assoc]
      rwa [heq] at h12⟩)
    (by dsimp only [st]; simp)
  have hs0 : st 0 = r0 := by
    dsimp only [st, r0]
    rw [tsub_zero, add_zero, regSet_overwrite,
      show vd = regGet d (regSet t 0 regs) by rw [regGet_regSet_ne hdt],
      regSet_self_eq,
      show vs = regGet s (regSet t 0 regs) by rw [regGet_regSet_ne hst],
      regSet_self_eq]
  rw [hs0] at hex2
  obtain ⟨u3, hu3, hex3⟩ := moveAdd_execV (R := R) ht hs hst.symm (st vs)
  have hgt_st : regGet t (st vs) = vs := by
    dsimp only [st]; rw [regGet_regSet_ne hst.symm, regGet_regSet_ne hdt.symm, regGet_regSet_self]
  have hgs_st : regGet s (st vs) = 0 := by dsimp only [st]; simp
  rw [hgt_st] at hu3
  have hfin : regSet t 0 (regSet s (regGet s (st vs) + regGet t (st vs)) (st vs)) =
      regSet t 0 (regSet d (vd + vs) regs) := by
    rw [hgs_st, hgt_st, zero_add]; dsimp only [st, r0]; rw [tsub_self]
    have h1 := regSet_self_eq s (regSet d (vd + vs) regs)
    rw [regGet_regSet_ne hsd] at h1
    conv_rhs => rhs; rw [← h1]
    regset_norm
  rw [hfin] at hex3
  have h23 := seqProg_execV (wf_whilePos hs (wf_seq (wf_inc hd) (wf_inc ht))) hex2 hex3
  have h123 := seqProg_execV (wf_clear ht) hc1 h23
  refine ⟨_, ?_, h123⟩
  calc (regGet t regs + 1) + (u2 + u3)
      ≤ (regGet t regs + 1) + ((vs * (1 + 2) + 1) + (2 * vs + 1)) :=
        add_le_add (le_refl _) (add_le_add hu2 hu3)
    _ = regGet t regs + 5 * vs + 3 := by oring

/-- Step-bounded execution specification of `copyProg s d t`. -/
theorem copyProg_bounded_execV {R s d t : Nat} (hs : s < R) (hd : d < R) (ht : t < R)
    (hsd : s ≠ d) (hst : s ≠ t) (hdt : d ≠ t) (regs : V) :
    ∃ u : V, u ≤ regGet d regs + regGet t regs + 5 * regGet s regs + 4 ∧
      BlockExecV R (copyProg s d t) regs u (regSet t 0 (regSet d (regGet s regs) regs)) := by
  have hc1 := clearProg_execV (R := R) hd regs
  obtain ⟨u2, hu2, hc2⟩ := copyAdd_bounded_execV (R := R) hs hd ht hsd hst hdt (regSet d 0 regs)
  rw [regGet_regSet_self, zero_add, regGet_regSet_ne hsd, regSet_overwrite] at hc2
  rw [regGet_regSet_ne hdt.symm, regGet_regSet_ne hsd] at hu2
  refine ⟨_, ?_, seqProg_execV (wf_clear hd) hc1 hc2⟩
  calc (regGet d regs + 1) + u2
      ≤ (regGet d regs + 1) + (regGet t regs + 5 * regGet s regs + 3) :=
        add_le_add (le_refl _) hu2
    _ = regGet d regs + regGet t regs + 5 * regGet s regs + 4 := by oring

/-- Execution specification of `copyProg s d t` setting `d := s` and zeroing `t`. -/
theorem copyProg_execV {R s d t : Nat} (hs : s < R) (hd : d < R) (ht : t < R)
    (hsd : s ≠ d) (hst : s ≠ t) (hdt : d ≠ t) (regs : V) :
    ∃ u : V, BlockExecV R (copyProg s d t) regs u (regSet t 0 (regSet d (regGet s regs) regs)) :=
  let ⟨u, _, h⟩ := copyProg_bounded_execV hs hd ht hsd hst hdt regs; ⟨u, h⟩

/-- Exact execution specification of `incNProg k j` in `k` steps. -/
theorem incNProg_execV {R j : Nat} (k : Nat) (hj : j < R) (regs : V) :
    BlockExecV R (incNProg k j) regs (k : V) (regSet j (regGet j regs + (k : V)) regs) := by
  induction k generalizing regs with
  | zero =>
    simpa [incNProg, regSet_self_eq] using empty_execV R regs
  | succ k ih =>
    have h1 := incProg_execV (R := R) hj regs
    have h2 := ih (regSet j (regGet j regs + 1) regs)
    rw [regGet_regSet_self, regSet_overwrite, add_assoc] at h2
    have h12 := seqProg_execV (wf_inc hj) h1 h2
    simpa [incNProg, Nat.cast_succ, add_comm (1 : V)] using h12

/-- Execution specification of `clearRangeProg s k` zeroing registers `[s .. s + k)` and preserving all others. -/
theorem clearRangeProg_execV {R : Nat} (s k : Nat) (hle : s + k ≤ R) (regs : V) :
    ∃ u regs', BlockExecV R (clearRangeProg s k) regs u regs' ∧
      (∀ i, (s ≤ i ∧ i < s + k → regGet i regs' = 0) ∧
            (¬ (s ≤ i ∧ i < s + k) → regGet i regs' = regGet i regs)) := by
  induction k generalizing s regs with
  | zero =>
    exact ⟨0, regs, empty_execV R regs, fun _ => ⟨fun ⟨h1, h2⟩ => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    have hsR : s < R := by omega
    have h1 := clearProg_execV (R := R) hsR regs
    obtain ⟨u2, regs', h2, hget⟩ := ih (s + 1) (by omega) (regSet s 0 regs)
    refine ⟨_, regs', seqProg_execV (wf_clear hsR) h1 h2, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_cases his : i = s
      · subst his
        rw [(hget i).2 (by omega), regGet_regSet_self]
      · exact (hget i).1 ⟨by omega, by omega⟩
    · have hne : i ≠ s := by omega
      rw [(hget i).2 (by omega), regGet_regSet_ne hne]

private noncomputable def mulStV (rd cnt tmp : Nat) (va vb regs k : V) : V :=
  regSet tmp 0 (regSet cnt (va - k) (regSet rd (k * vb) regs))
private instance mulStV_definable (rd cnt tmp : Nat) (va vb regs : V) :
    𝚺ᴬ₁-Function₁[V] (mulStV rd cnt tmp va vb regs) := by unfold mulStV; fast_s1

/-- Step-bounded execution specification of `mulProg` in `V`. -/
theorem mulProg_bounded_execV {R ra rb rd cnt tmp : Nat}
    (ha : ra < R) (hb : rb < R) (hd : rd < R) (hc : cnt < R) (ht : tmp < R)
    (hdr : rd ≠ ra ∧ rd ≠ rb ∧ rd ≠ cnt ∧ rd ≠ tmp)
    (hcr : cnt ≠ ra ∧ cnt ≠ rb ∧ cnt ≠ tmp)
    (htr : tmp ≠ ra ∧ tmp ≠ rb) (regs : V) :
    ∃ u : V,
      u ≤ regGet rd regs + regGet cnt regs + regGet tmp regs +
        5 * regGet ra regs + regGet ra regs * (5 * regGet rb regs + 4) + 6 ∧
      BlockExecV R (mulProg ra rb rd cnt tmp) regs u
        (regSet tmp 0 (regSet cnt 0 (regSet rd (regGet ra regs * regGet rb regs) regs))) := by
  let va := regGet ra regs
  let vb := regGet rb regs
  have h1 := clearProg_execV (R := R) hd regs
  obtain ⟨u2, hu2, h2⟩ := copyProg_bounded_execV (R := R) ha hc ht
    hcr.1.symm htr.1.symm hcr.2.2 (regSet rd 0 regs)
  rw [regGet_regSet_ne hdr.1.symm] at h2
  rw [regGet_regSet_ne hdr.2.2.1.symm, regGet_regSet_ne hdr.2.2.2.symm, regGet_regSet_ne hdr.1.symm] at hu2
  let r_init := regSet tmp 0 (regSet cnt va (regSet rd 0 regs))
  let st : V → V := fun k => regSet tmp 0 (regSet cnt (va - k) (regSet rd (k * vb) regs))
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := mulStV_definable rd cnt tmp va vb regs
  obtain ⟨u3, _, hu3, h3⟩ := whilePos_loop_bounded_execV (R := R) (j := cnt)
    (B := copyAdd rb rd tmp) hc st va (5 * vb + 3)
    (fun k hk => ⟨by regget_norm; exact ne_of_gt (tsub_pos_of_lt hk), by
      dsimp only [st]
      have hgcnt : regGet cnt (st k) = va - k := by regget_norm
      rw [hgcnt, Arithmetic.sub_sub]
      let rk := regSet cnt (va - (k + 1)) (st k)
      obtain ⟨ub, hub, hb_ex⟩ := copyAdd_bounded_execV (R := R) hb hd ht
        hdr.2.1.symm htr.2.symm hdr.2.2.2 rk
      have hgtmp : regGet tmp rk = 0 := by regget_norm
      have hgrb : regGet rb rk = vb := by regget_norm
      have hgrd : regGet rd rk = k * vb := by regget_norm
      rw [hgtmp, hgrb, zero_add] at hub
      have heq : regSet tmp 0 (regSet rd (regGet rd rk + regGet rb rk) rk) =
          regSet tmp 0 (regSet cnt (va - (k + 1)) (regSet rd ((k + 1) * vb) regs)) := by
        rw [hgrb, hgrd, show k * vb + vb = (k + 1) * vb by oring]
        regset_norm
      exact ⟨ub, hub, heq ▸ hb_ex⟩⟩)
    (by regget_norm; exact tsub_self _)
  have hs0 : st 0 = r_init := by dsimp only [st, r_init]; simp
  rw [hs0] at h3
  have hfin : st va = regSet tmp 0 (regSet cnt 0 (regSet rd (va * vb) regs)) := by
    dsimp only [st]; simp
  rw [hfin] at h3
  refine ⟨_, ?_, seqProg_execV (wf_clear hd) h1 (seqProg_execV (wf_copy ha hc ht) h2 h3)⟩
  calc (regGet rd regs + 1) + (u2 + u3)
      ≤ (regGet rd regs + 1) + ((regGet cnt regs + regGet tmp regs + 5 * va + 4) +
          (va * (1 + (5 * vb + 3)) + 1)) :=
        add_le_add (le_refl _) (add_le_add hu2 hu3)
    _ = regGet rd regs + regGet cnt regs + regGet tmp regs +
          5 * va + va * (5 * vb + 4) + 6 := by oring

/-- Execution specification of `mulProg` computing `rd := ra * rb`. -/
theorem mulProg_execV {R ra rb rd cnt tmp : Nat}
    (ha : ra < R) (hb : rb < R) (hd : rd < R) (hc : cnt < R) (ht : tmp < R)
    (hdr : rd ≠ ra ∧ rd ≠ rb ∧ rd ≠ cnt ∧ rd ≠ tmp)
    (hcr : cnt ≠ ra ∧ cnt ≠ rb ∧ cnt ≠ tmp)
    (htr : tmp ≠ ra ∧ tmp ≠ rb) (regs : V) :
    ∃ u : V, BlockExecV R (mulProg ra rb rd cnt tmp) regs u
      (regSet tmp 0 (regSet cnt 0 (regSet rd (regGet ra regs * regGet rb regs) regs))) :=
  let ⟨u, _, h⟩ := mulProg_bounded_execV ha hb hd hc ht hdr hcr htr regs; ⟨u, h⟩

private theorem whilePos_partial_runV {R j : Nat} {B : RawRegProg} (hj : j < R)
    (st : V → V) [𝚺ᴬ₁-Function₁[V] st] (M : V)
    (hbody : ∀ k < M, regGet j (st k) ≠ 0 ∧
      ∃ tb, BlockExecV R B (regSet j (regGet j (st k) - 1) (st k)) tb (st (k + 1))) :
    ∃ t : V, regRunCfgV R (whilePos j B) ⟪0, st 0⟫ t = ⟪0, st M⟫ := by
  have hloop : ∀ k : V, M < k ∨
      ∃ t : V, regRunCfgV R (whilePos j B) ⟪0, st 0⟫ t = ⟪0, st k⟫ := by
    intro k
    sig1_ind k
    case zero => exact Or.inr ⟨0, by simp⟩
    case succ k ih =>
      by_cases hk : k < M
      · right
        rcases ih with hgt | ⟨t, hrun⟩
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · obtain ⟨hp, tb, hB⟩ := hbody k hk
          have hs1 := RegExecV.step (whilePos_head_pos B hj hp)
          have hs2 := installedAt_execV (inst_whilePos j B) hB
          rw [Nat.cast_zero] at hs2
          exact ⟨t + (1 + tb), by rw [regRunCfgV_add, hrun, (hs1.trans hs2).1]⟩
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  rcases hloop M with hgt | hex
  · exact False.elim (Arithmetic.lt_irrefl M hgt)
  · exact hex

/-- Execution specification of `ltProg` computing `rd := (if ra < rb then 1 else 0)`. -/
theorem ltProg_execV {R ra rb rd ca cb : Nat}
    (ha : ra < R) (hb : rb < R) (hd : rd < R) (hca : ca < R) (hcb : cb < R)
    (hdr : rd ≠ ra ∧ rd ≠ rb ∧ rd ≠ ca ∧ rd ≠ cb)
    (hcar : ca ≠ ra ∧ ca ≠ rb ∧ ca ≠ cb)
    (hcbr : cb ≠ ra ∧ cb ≠ rb) (regs : V) :
    ∃ u : V, BlockExecV R (ltProg ra rb rd ca cb) regs u
      (regSet ca 0 (regSet cb 0 (regSet rd (if regGet ra regs < regGet rb regs then 1 else 0) regs))) := by
  let va := regGet ra regs
  let vb := regGet rb regs
  have h1 := clearProg_execV (R := R) hd regs
  let r1 := regSet rd 0 regs
  obtain ⟨u2, h2⟩ := copyProg_execV (R := R) ha hca hcb hcar.1.symm hcbr.1.symm hcar.2.2 r1
  let r2 := regSet cb 0 (regSet ca (regGet ra r1) r1)
  obtain ⟨u3, h3⟩ := copyProg_execV (R := R) hb hcb hd hcbr.2.symm hdr.2.1.symm hdr.2.2.2.symm r2
  let r3 := regSet rd 0 (regSet cb (regGet rb r2) r2)
  have h4 := clearProg_execV (R := R) hd r3
  let r4 := regSet rd 0 r3
  have hra1 : regGet ra r1 = va := regGet_regSet_ne hdr.1.symm _ _
  have hrb2 : regGet rb r2 = vb := by regget_norm
  have hr4_eq : r4 = regSet rd 0 (regSet cb vb (regSet ca va regs)) := by
    dsimp only [r4, r3]; rw [hrb2]; dsimp only [r2]; rw [hra1]; regset_norm
  let B_lt := branchZero ca (seqProg (incProg rd) (clearProg cb)) []
  let st : V → V := fun k => regSet rd 0 (regSet cb (vb - k) (regSet ca (va - k) regs))
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := by dsimp only [st]; fast_s1
  have hs0 : st 0 = r4 := by dsimp only [st]; simp [hr4_eq]
  have hstep_both : ∀ k : V, k < va → k < vb →
      regGet cb (st k) ≠ 0 ∧
      ∃ tb, BlockExecV R B_lt (regSet cb (regGet cb (st k) - 1) (st k)) tb (st (k + 1)) := by
    intro k hka hkb
    have hgcb : regGet cb (st k) = vb - k := by regget_norm
    refine ⟨by rw [hgcb]; exact ne_of_gt (tsub_pos_of_lt hkb), 1 + 0, ?_⟩
    rw [hgcb, Arithmetic.sub_sub]
    let rk := regSet cb (vb - (k + 1)) (st k)
    have hgca : regGet ca rk = va - k := by regget_norm
    have hp_ca : regGet ca rk ≠ 0 := by rw [hgca]; exact ne_of_gt (tsub_pos_of_lt hka)
    have hbr := branchZero_execV_pos (R := R) (Bz := seqProg (incProg rd) (clearProg cb)) (Bp := [])
      hca hp_ca (empty_execV R _)
    have heq : regSet ca (regGet ca rk - 1) rk = st (k + 1) := by
      rw [hgca, Arithmetic.sub_sub]; regset_norm
    rwa [heq] at hbr
  have hloop_lt : ∃ ul r5, BlockExecV R (whilePos cb B_lt) r4 ul r5 ∧
      regSet ca 0 r5 = regSet ca 0 (regSet cb 0 (regSet rd (if va < vb then 1 else 0) regs)) := by
    by_cases hlt : va < vb
    · obtain ⟨t_part, hrun_part⟩ := whilePos_partial_runV (R := R) (j := cb) (B := B_lt) hcb st va
        (fun k hk => hstep_both k hk (hk.trans hlt))
      -- At k = va: cb = vb - va > 0, ca = 0, rd = 0
      have hgcb_va : regGet cb (st va) = vb - va := by regget_norm
      have hp_cb : regGet cb (st va) ≠ 0 := by rw [hgcb_va]; exact ne_of_gt (tsub_pos_of_lt hlt)
      let r_dec := regSet cb (vb - va - 1) (st va)
      have hgca_va : regGet ca r_dec = 0 := by regget_norm; exact tsub_self _
      have hi_rd := incProg_execV (R := R) hd r_dec
      have hc_cb := clearProg_execV (R := R) hcb (regSet rd (regGet rd r_dec + 1) r_dec)
      have hbody_va := branchZero_execV_zero (R := R) (Bp := []) hca hgca_va
        (seqProg_execV (wf_inc hd) hi_rd hc_cb)
      have hstep_hd : regStepOptV R (whilePos cb B_lt) ⟪0, st va⟫ =
          ⟪(entryAt 1 0 B_lt : V), r_dec⟫ + 1 := by
        simpa only [r_dec, hgcb_va] using whilePos_head_pos B_lt hcb hp_cb
      have hs_hd := RegExecV.step hstep_hd
      have hs_bd := installedAt_execV (inst_whilePos cb B_lt) hbody_va
      rw [Nat.cast_zero] at hs_bd
      let r_end := regSet cb 0 (regSet rd (regGet rd r_dec + 1) r_dec)
      have hrun_end : regRunCfgV R (whilePos cb B_lt) ⟪0, r4⟫
          (t_part + (1 + (1 + (1 + (regGet cb (regSet rd (regGet rd r_dec + 1) r_dec) + 1))))) =
          ⟪0, r_end⟫ := by
        rw [← hs0, regRunCfgV_add, hrun_part, (hs_hd.trans hs_bd).1]
      have hz_end : regGet cb r_end = 0 := regGet_regSet_self cb _ _
      have hsz := whilePos_head_zero B_lt hcb hz_end
      have hex0 := regExecV_of_run_active hrun_end (by rw [hsz]; exact add_one_ne_zero_V _)
      refine ⟨_, r_end, by simpa [BlockExecV, whilePos_length] using hex0.trans (RegExecV.step hsz), ?_⟩
      simp only [hlt, ↓reduceIte]
      have hgrd : regGet rd r_dec = 0 := by regget_norm
      dsimp only [r_end, r_dec, st]; rw [hgrd, zero_add, tsub_self]; regset_norm
    · have hle : vb ≤ va := le_of_not_gt hlt
      obtain ⟨ul, _, hex_l⟩ := whilePos_loop_execV (R := R) (j := cb) (B := B_lt) hcb st vb
        (fun k hk => hstep_both k (lt_of_lt_of_le hk hle) hk)
        (by regget_norm; exact tsub_self _)
      rw [hs0] at hex_l
      refine ⟨ul, st vb, hex_l, ?_⟩
      simp only [hlt, ↓reduceIte]; dsimp only [st]; rw [tsub_self]; regset_norm
  obtain ⟨ul, r5, h5, hr5⟩ := hloop_lt
  have h6 := clearProg_execV (R := R) hca r5
  rw [hr5] at h6
  exact ⟨_, seqProg_execV (wf_clear hd) h1
    (seqProg_execV (wf_copy ha hca hcb) h2
      (seqProg_execV (wf_copy hb hcb hd) h3
        (seqProg_execV (wf_clear hd) h4
          (seqProg_execV (wf_whilePos hcb (wf_branchZero hca (wf_seq (wf_inc hd) (wf_clear hcb)) (wf_empty R)))
            h5 h6))))⟩

/-- Execution specification of `pairProg` computing `rd := ⟪ra, rb⟫`. -/
theorem pairProg_execV {R ra rb rd s0 s1 s2 : Nat}
    (ha : ra < R) (hb : rb < R) (hd : rd < R) (h0 : s0 < R) (h1 : s1 < R) (h2 : s2 < R)
    (hdr : rd ≠ ra ∧ rd ≠ rb ∧ rd ≠ s0 ∧ rd ≠ s1 ∧ rd ≠ s2)
    (h0r : s0 ≠ ra ∧ s0 ≠ rb ∧ s0 ≠ s1 ∧ s0 ≠ s2)
    (h1r : s1 ≠ ra ∧ s1 ≠ rb ∧ s1 ≠ s2)
    (h2r : s2 ≠ ra ∧ s2 ≠ rb) (regs : V) :
    ∃ u : V, BlockExecV R (pairProg ra rb rd s0 s1 s2) regs u
      (regSet s2 0 (regSet s1 0 (regSet s0 0 (regSet rd ⟪regGet ra regs, regGet rb regs⟫ regs)))) := by
  let va := regGet ra regs
  let vb := regGet rb regs
  obtain ⟨u1, hl⟩ := ltProg_execV (R := R) ha hb h0 h1 h2
    ⟨h0r.1, h0r.2.1, h0r.2.2.1, h0r.2.2.2⟩
    ⟨h1r.1, h1r.2.1, h1r.2.2⟩
    ⟨h2r.1, h2r.2⟩ regs
  let r1 := regSet s1 0 (regSet s2 0 (regSet s0 (if va < vb then 1 else 0) regs))
  have hra1 : regGet ra r1 = va := by regget_norm
  have hrb1 : regGet rb r1 = vb := by regget_norm
  by_cases hlt : va < vb
  · have hp0 : regGet s0 r1 ≠ 0 := by regget_norm; simp [hlt]
    let r1' := regSet s0 (regGet s0 r1 - 1) r1
    have hr1'_eq : r1' = regSet s2 0 (regSet s1 0 (regSet s0 0 regs)) := by
      dsimp only [r1', r1]
      rw [regGet_regSet_ne h0r.2.2.1, regGet_regSet_ne h0r.2.2.2, regGet_regSet_self]
      simp only [hlt, ↓reduceIte, tsub_self]
      rw [regSet_comm h0r.2.2.1, regSet_comm h0r.2.2.2, regSet_overwrite, regSet_comm h1r.2.2]
    obtain ⟨um, hm⟩ := mulProg_execV (R := R) hb hb hd h1 h2
      ⟨hdr.2.1, hdr.2.1, hdr.2.2.2.1, hdr.2.2.2.2⟩
      ⟨h1r.2.1, h1r.2.1, h1r.2.2⟩ ⟨h2r.2, h2r.2⟩ r1'
    obtain ⟨uc, _, hc⟩ := copyAdd_bounded_execV (R := R) ha hd h1
      hdr.1.symm h1r.1.symm hdr.2.2.2.1
      (regSet s2 0 (regSet s1 0 (regSet rd (regGet rb r1' * regGet rb r1') r1')))
    have hbr := branchZero_execV_pos (R := R)
      (Bz := seqProg (mulProg ra ra rd s1 s2) (seqProg (copyAdd ra rd s1) (copyAdd rb rd s1)))
      h0 hp0 (seqProg_execV (wf_mul hb hb hd h1 h2) hm hc)
    have hpair_eq : vb * vb + va = ⟪va, vb⟫ := by simp [FFL.FirstOrder.Arithmetic.pair, hlt]
    have hbr' : BlockExecV R
        (branchZero s0 (seqProg (mulProg ra ra rd s1 s2) (seqProg (copyAdd ra rd s1) (copyAdd rb rd s1)))
          (seqProg (mulProg rb rb rd s1 s2) (copyAdd ra rd s1)))
        r1 (1 + (um + uc))
        (regSet s2 0 (regSet s1 0 (regSet s0 0 (regSet rd ⟪va, vb⟫ regs)))) := by
      convert hbr using 1
      have hrb' : regGet rb r1' = vb := by rw [hr1'_eq]; regget_norm
      let rm' := regSet s2 0 (regSet s1 0 (regSet rd (regGet rb r1' * regGet rb r1') r1'))
      have hra' : regGet ra rm' = va := by regget_norm
      have hrd' : regGet rd rm' = vb * vb := by regget_norm
      change _ = regSet s1 0 (regSet rd (regGet rd rm' + regGet ra rm') rm')
      rw [hrd', hra', hpair_eq]; dsimp only [rm']; rw [hrb', hr1'_eq]; regset_norm
    exact ⟨_, seqProg_execV (wf_lt ha hb h0 h1 h2) hl hbr'⟩
  · have hz0 : regGet s0 r1 = 0 := by regget_norm; simp [hlt]
    have hr1_eq : r1 = regSet s2 0 (regSet s1 0 (regSet s0 0 regs)) := by
      dsimp only [r1]; simp only [hlt, ↓reduceIte]; rw [regSet_comm h1r.2.2]
    obtain ⟨um, hm⟩ := mulProg_execV (R := R) ha ha hd h1 h2
      ⟨hdr.1, hdr.1, hdr.2.2.2.1, hdr.2.2.2.2⟩
      ⟨h1r.1, h1r.1, h1r.2.2⟩ ⟨h2r.1, h2r.1⟩ r1
    let rm := regSet s2 0 (regSet s1 0 (regSet rd (regGet ra r1 * regGet ra r1) r1))
    obtain ⟨uc1, _, hc1⟩ := copyAdd_bounded_execV (R := R) ha hd h1
      hdr.1.symm h1r.1.symm hdr.2.2.2.1 rm
    let rc1 := regSet s1 0 (regSet rd (regGet rd rm + regGet ra rm) rm)
    obtain ⟨uc2, _, hc2⟩ := copyAdd_bounded_execV (R := R) hb hd h1
      hdr.2.1.symm h1r.2.1.symm hdr.2.2.2.1 rc1
    have hbr := branchZero_execV_zero (R := R)
      (Bp := seqProg (mulProg rb rb rd s1 s2) (copyAdd ra rd s1)) h0 hz0
      (seqProg_execV (wf_mul ha ha hd h1 h2) hm
        (seqProg_execV (wf_copyAdd ha hd h1) hc1 hc2))
    have hpair_eq : va * va + va + vb = ⟪va, vb⟫ := by simp [FFL.FirstOrder.Arithmetic.pair, hlt]
    have hbr' : BlockExecV R
        (branchZero s0 (seqProg (mulProg ra ra rd s1 s2) (seqProg (copyAdd ra rd s1) (copyAdd rb rd s1)))
          (seqProg (mulProg rb rb rd s1 s2) (copyAdd ra rd s1)))
        r1 (1 + (um + (uc1 + uc2)))
        (regSet s2 0 (regSet s1 0 (regSet s0 0 (regSet rd ⟪va, vb⟫ regs)))) := by
      convert hbr using 1
      have hram : regGet ra rm = va := by regget_norm
      have hrdm : regGet rd rm = va * va := by regget_norm
      have hrbc1 : regGet rb rc1 = vb := by regget_norm
      have hrdc1 : regGet rd rc1 = va * va + va := by regget_norm
      change _ = regSet s1 0 (regSet rd (regGet rd rc1 + regGet rb rc1) rc1)
      rw [hrdc1, hrbc1, hpair_eq]
      have hrc1_eq : rc1 = regSet s1 0 (regSet rd (va * va + va) rm) := by
        dsimp only [rc1]; rw [hrdm, hram]
      have hrm_eq : rm = regSet s2 0 (regSet s1 0 (regSet rd (va * va) r1)) := by
        dsimp only [rm]; rw [hra1]
      rw [hrc1_eq, hrm_eq, hr1_eq]; regset_norm
    exact ⟨_, seqProg_execV (wf_lt ha hb h0 h1 h2) hl hbr'⟩

/-- Pure function modeling one step of the pairing inverse enumeration `(x, y) ↦ next(x, y)` in `V`. -/
noncomputable def unpairStepV (x y : V) : V × V :=
  if x < y then
    if x + 1 < y then (x + 1, y) else (y, 0)
  else
    if y < x then (x, y + 1) else (0, x + 1)

private theorem pair_unpairStepV (x y : V) :
    ⟪(unpairStepV x y).1, (unpairStepV x y).2⟫ = ⟪x, y⟫ + 1 := by
  unfold unpairStepV
  by_cases hxy : x < y
  · simp only [hxy, ↓reduceIte]
    by_cases hx1 : x + 1 < y
    · simp only [hx1, ↓reduceIte, FFL.FirstOrder.Arithmetic.pair, hxy]
      oring
    · have hy : y = x + 1 := le_antisymm (le_of_not_gt hx1) (lt_iff_succ_le.mp hxy)
      have hn0 : ¬ (y < (0 : V)) := by simp
      simp only [hx1, ↓reduceIte, FFL.FirstOrder.Arithmetic.pair, hn0, hxy]
      rw [hy]; oring
  · simp only [hxy, ↓reduceIte]
    by_cases hyx : y < x
    · have hnx : ¬ (x < y + 1) := not_lt_of_ge (lt_iff_succ_le.mp hyx)
      simp only [hyx, ↓reduceIte, FFL.FirstOrder.Arithmetic.pair, hnx, hxy]
      oring
    · have hxeq : x = y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      have h0lt : (0 : V) < x + 1 := by simp
      simp only [hyx, ↓reduceIte, FFL.FirstOrder.Arithmetic.pair, h0lt, hxy]
      rw [← hxeq]; oring

private theorem unpairStepV_pi (k : V) :
    unpairStepV (π₁ k) (π₂ k) = (π₁ (k + 1), π₂ (k + 1)) := by
  have h := pair_unpairStepV (π₁ k) (π₂ k)
  rw [pair_unpair] at h
  simp [← h]

private theorem ltProg_ord_execV {R : Nat} (ra rb t0 t1 t2 : Nat)
    (ha : ra < t0) (hb : rb < t0)
    (h01 : t0 < t1) (h12 : t1 < t2) (h2R : t2 < R) (regs : V) :
    ∃ u : V, BlockExecV R (ltProg ra rb t0 t1 t2) regs u
      (regSet t1 0 (regSet t2 0 (regSet t0 (if regGet ra regs < regGet rb regs then 1 else 0) regs))) :=
  ltProg_execV (R := R) (by omega) (by omega) (by omega) (by omega) h2R
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ regs

/-- Execution specification of `unpairStepProg` matching `unpairStepV`. -/
theorem unpairStepProg_execV {R rx ry t0 t1 t2 : Nat}
    (hxy : rx < ry) (hy0 : ry < t0) (h01 : t0 < t1) (h12 : t1 < t2) (h2R : t2 < R) (regs : V) :
    let p := unpairStepV (regGet rx regs) (regGet ry regs)
    ∃ u : V, BlockExecV R (unpairStepProg rx ry t0 t1 t2) regs u
      (regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet ry p.2 (regSet rx p.1 regs))))) := by
  intro p
  have hxR : rx < R := by omega
  have hyR : ry < R := by omega
  have h0R : t0 < R := by omega
  have h1R : t1 < R := by omega
  let x := regGet rx regs
  let y := regGet ry regs
  obtain ⟨u1, hl1⟩ := ltProg_ord_execV rx ry t0 t1 t2 (by omega) hy0 h01 h12 h2R regs
  let r1 := regSet t1 0 (regSet t2 0 (regSet t0 (if x < y then 1 else 0) regs))
  by_cases hlt : x < y
  · have hp0 : regGet t0 r1 ≠ 0 := by regget_norm; simp [hlt]
    let r1' := regSet t0 (regGet t0 r1 - 1) r1
    have hi_x := incProg_execV (R := R) hxR r1'
    let r2 := regSet rx (regGet rx r1' + 1) r1'
    have hrx2 : regGet rx r2 = x + 1 := by regget_norm
    have hry2 : regGet ry r2 = y := by regget_norm
    obtain ⟨u2, hl2⟩ := ltProg_ord_execV rx ry t0 t1 t2 (by omega) hy0 h01 h12 h2R r2
    let r3 := regSet t1 0 (regSet t2 0 (regSet t0 (if regGet rx r2 < regGet ry r2 then 1 else 0) r2))
    by_cases hx1 : x + 1 < y
    · have hp3 : regGet t0 r3 ≠ 0 := by regget_norm; rw [hrx2, hry2]; simp [hx1]
      have hbr2 := branchZero_execV_pos (R := R) (Bz := clearProg ry) (Bp := []) h0R hp3 (empty_execV R _)
      have hpos := seqProg_execV (wf_inc hxR) hi_x (seqProg_execV (wf_lt hxR hyR h0R h1R h2R) hl2 hbr2)
      have hbr1 := branchZero_execV_pos (R := R)
        (Bz := seqProg (ltProg ry rx t0 t1 t2)
          (branchZero t0 (seqProg (incProg rx) (seqProg (copyProg rx ry t1) (clearProg rx))) (incProg ry)))
        h0R hp0 hpos
      have hfull := seqProg_execV (wf_lt hxR hyR h0R h1R h2R) hl1 hbr1
      have heq : regSet t0 (regGet t0 r3 - 1) r3 =
          regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet ry p.2 (regSet rx p.1 regs)))) := by
        symm
        have hp_eq : p = (x + 1, y) := by simp [p, unpairStepV, x, y, hlt, hx1]
        rw [hp_eq]
        have ht0_r3 : regGet t0 r3 - 1 = 0 := by regget_norm; rw [hrx2, hry2]; simp [hx1]
        have ht0_r1 : regGet t0 r1 - 1 = 0 := by regget_norm; simp [hlt]
        have hrx1' : regGet rx r1' = x := by regget_norm
        rw [ht0_r3]; dsimp only [r3]; rw [hrx2, hry2]; dsimp only [r2]; rw [hrx1']; dsimp only [r1']; rw [ht0_r1]
        rw [show regSet ry y (regSet rx (x + 1) regs) = regSet rx (x + 1) regs from by
          rw [regSet_comm (Nat.ne_of_lt hxy).symm, regSet_self_eq]]
        regset_norm
      exact ⟨_, heq ▸ hfull⟩
    · have hz3 : regGet t0 r3 = 0 := by regget_norm; rw [hrx2, hry2]; simp [hx1]
      have hc_ry := clearProg_execV (R := R) hyR r3
      have hbr2 := branchZero_execV_zero (R := R) (Bp := []) h0R hz3 hc_ry
      have hpos := seqProg_execV (wf_inc hxR) hi_x (seqProg_execV (wf_lt hxR hyR h0R h1R h2R) hl2 hbr2)
      have hbr1 := branchZero_execV_pos (R := R)
        (Bz := seqProg (ltProg ry rx t0 t1 t2)
          (branchZero t0 (seqProg (incProg rx) (seqProg (copyProg rx ry t1) (clearProg rx))) (incProg ry)))
        h0R hp0 hpos
      have hfull := seqProg_execV (wf_lt hxR hyR h0R h1R h2R) hl1 hbr1
      have heq : regSet ry 0 r3 =
          regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet ry p.2 (regSet rx p.1 regs)))) := by
        symm
        have hy_eq : y = x + 1 := le_antisymm (le_of_not_gt hx1) (lt_iff_succ_le.mp hlt)
        have hp_eq : p = (y, 0) := by simp [p, unpairStepV, x, y, hlt, hx1]
        rw [hp_eq]
        have ht0_r1 : regGet t0 r1 - 1 = 0 := by regget_norm; simp [hlt]
        have hrx1' : regGet rx r1' = x := by regget_norm
        dsimp only [r3]; rw [hrx2, hry2]; dsimp only [r2]; rw [hrx1']; dsimp only [r1']; rw [ht0_r1]; dsimp only [r1]
        simp only [hx1, ↓reduceIte]; rw [hy_eq]; regset_norm
      exact ⟨_, heq ▸ hfull⟩
  · have hz0 : regGet t0 r1 = 0 := by regget_norm; simp [hlt]
    have hrx1 : regGet rx r1 = x := by regget_norm
    have hry1 : regGet ry r1 = y := by regget_norm
    obtain ⟨u2, hl2⟩ := ltProg_ord_execV ry rx t0 t1 t2 hy0 (by omega) h01 h12 h2R r1
    let r2 := regSet t1 0 (regSet t2 0 (regSet t0 (if regGet ry r1 < regGet rx r1 then 1 else 0) r1))
    by_cases hyx : y < x
    · have hp2 : regGet t0 r2 ≠ 0 := by regget_norm; rw [hry1, hrx1]; simp [hyx]
      let r2' := regSet t0 (regGet t0 r2 - 1) r2
      have hi_y := incProg_execV (R := R) hyR r2'
      have hbr2 := branchZero_execV_pos (R := R)
        (Bz := seqProg (incProg rx) (seqProg (copyProg rx ry t1) (clearProg rx))) h0R hp2 hi_y
      have hz_br := seqProg_execV (wf_lt hyR hxR h0R h1R h2R) hl2 hbr2
      have hbr1 := branchZero_execV_zero (R := R)
        (Bp := seqProg (incProg rx) (seqProg (ltProg rx ry t0 t1 t2) (branchZero t0 (clearProg ry) [])))
        h0R hz0 hz_br
      have hfull := seqProg_execV (wf_lt hxR hyR h0R h1R h2R) hl1 hbr1
      have heq : regSet ry (regGet ry r2' + 1) r2' =
          regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet ry p.2 (regSet rx p.1 regs)))) := by
        symm
        have hp_eq : p = (x, y + 1) := by simp [p, unpairStepV, x, y, hlt, hyx]
        rw [hp_eq]
        have ht0_r2 : regGet t0 r2 - 1 = 0 := by regget_norm; rw [hry1, hrx1]; simp [hyx]
        have hry2' : regGet ry r2' = y := by regget_norm
        rw [hry2']; dsimp only [r2']; rw [ht0_r2]; dsimp only [r2]; rw [hry1, hrx1]; dsimp only [r1]
        simp only [hlt, ↓reduceIte]
        rw [show regSet ry (y + 1) (regSet rx x regs) = regSet ry (y + 1) regs from
          congrArg (regSet ry (y + 1)) (regSet_self_eq rx regs)]
        regset_norm
      exact ⟨_, heq ▸ hfull⟩
    · have hz2 : regGet t0 r2 = 0 := by regget_norm; rw [hry1, hrx1]; simp [hyx]
      have hi_x := incProg_execV (R := R) hxR r2
      let r3 := regSet rx (regGet rx r2 + 1) r2
      obtain ⟨uc, hc⟩ := copyProg_execV (R := R) hxR hyR h1R (by omega) (by omega) (by omega) r3
      let r4 := regSet t1 0 (regSet ry (regGet rx r3) r3)
      have hclr := clearProg_execV (R := R) hxR r4
      have hbr2 := branchZero_execV_zero (R := R) (Bp := incProg ry) h0R hz2
        (seqProg_execV (wf_inc hxR) hi_x (seqProg_execV (wf_copy hxR hyR h1R) hc hclr))
      have hz_br := seqProg_execV (wf_lt hyR hxR h0R h1R h2R) hl2 hbr2
      have hbr1 := branchZero_execV_zero (R := R)
        (Bp := seqProg (incProg rx) (seqProg (ltProg rx ry t0 t1 t2) (branchZero t0 (clearProg ry) [])))
        h0R hz0 hz_br
      have hfull := seqProg_execV (wf_lt hxR hyR h0R h1R h2R) hl1 hbr1
      have heq : regSet rx 0 r4 =
          regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet ry p.2 (regSet rx p.1 regs)))) := by
        symm
        have hp_eq : p = (0, x + 1) := by simp [p, unpairStepV, x, y, hlt, hyx]
        rw [hp_eq]
        have hrx2 : regGet rx r2 = x := by regget_norm
        have hrx3 : regGet rx r3 = x + 1 := by regget_norm
        dsimp only [r4]; rw [hrx3]; dsimp only [r3]; rw [hrx2]; dsimp only [r2]; rw [hry1, hrx1]; dsimp only [r1]
        simp only [hyx, hlt, ↓reduceIte]; regset_norm
      exact ⟨_, heq ▸ hfull⟩

private noncomputable def unpairStV (rx ry cnt t0 t1 t2 : Nat) (z regs k : V) : V :=
  regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet cnt (z - k) (regSet ry (π₂ k) (regSet rx (π₁ k) regs)))))
private instance unpairStV_definable (rx ry cnt t0 t1 t2 : Nat) (z regs : V) :
    𝚺ᴬ₁-Function₁[V] (unpairStV rx ry cnt t0 t1 t2 z regs) := by unfold unpairStV; fast_s1

/-- Execution specification of `unpairProg` computing `(rx, ry) := (π₁ rz, π₂ rz)`. -/
theorem unpairProg_execV {R rz rx ry cnt t0 t1 t2 : Nat}
    (hzx : rz < rx) (hxy : rx < ry) (hyc : ry < cnt)
    (hc0 : cnt < t0) (h01 : t0 < t1) (h12 : t1 < t2) (h2R : t2 < R) (regs : V) :
    let z := regGet rz regs
    ∃ u : V, BlockExecV R (unpairProg rz rx ry cnt t0 t1 t2) regs u
      (regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet cnt 0
        (regSet ry (π₂ z) (regSet rx (π₁ z) regs)))))) := by
  intro z
  have ⟨hzR, hxR, hyR, hcR, h0R, h1R⟩ :
      rz < R ∧ rx < R ∧ ry < R ∧ cnt < R ∧ t0 < R ∧ t1 < R := by omega
  have h1 := clearProg_execV (R := R) hxR regs
  let r1 := regSet rx 0 regs
  have h2 := clearProg_execV (R := R) hyR r1
  let r2 := regSet ry 0 r1
  have h3 := clearProg_execV (R := R) h1R r2
  let r3 := regSet t1 0 r2
  have h4 := clearProg_execV (R := R) h2R r3
  let r4 := regSet t2 0 r3
  obtain ⟨u5, h5⟩ := copyProg_execV (R := R) hzR hcR h0R (by omega) (by omega) (by omega) r4
  let r5 := regSet t0 0 (regSet cnt (regGet rz r4) r4)
  have hrz4 : regGet rz r4 = z := by regget_norm
  let st : V → V := fun k =>
    regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet cnt (z - k)
      (regSet ry (π₂ k) (regSet rx (π₁ k) regs)))))
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := unpairStV_definable rx ry cnt t0 t1 t2 z regs
  have hs0 : st 0 = r5 := by
    dsimp only [st, r5]; rw [hrz4]; simp only [tsub_zero, pi₁_zero, pi₂_zero]; regset_norm
  obtain ⟨ul, _, hl⟩ := whilePos_loop_execV (R := R) (j := cnt)
    (B := unpairStepProg rx ry t0 t1 t2) hcR st z
    (fun k hk => ⟨by regget_norm; exact ne_of_gt (tsub_pos_of_lt hk), by
      have hgcnt : regGet cnt (st k) = z - k := by regget_norm
      rw [hgcnt, Arithmetic.sub_sub]
      let rk := regSet cnt (z - (k + 1)) (st k)
      obtain ⟨us, hs⟩ := unpairStepProg_execV (R := R) hxy (by omega) h01 h12 h2R rk
      have hrx_rk : regGet rx rk = π₁ k := by regget_norm
      have hry_rk : regGet ry rk = π₂ k := by regget_norm
      have heq_s : regSet t2 0 (regSet t1 0 (regSet t0 0
          (regSet ry (unpairStepV (regGet rx rk) (regGet ry rk)).2
            (regSet rx (unpairStepV (regGet rx rk) (regGet ry rk)).1 rk)))) = st (k + 1) := by
        rw [hrx_rk, hry_rk, unpairStepV_pi]; regset_norm
      exact ⟨us, heq_s ▸ hs⟩⟩)
    (by regget_norm; exact tsub_self _)
  rw [hs0] at hl
  have hst_z : st z = regSet t2 0 (regSet t1 0 (regSet t0 0 (regSet cnt 0
      (regSet ry (π₂ z) (regSet rx (π₁ z) regs))))) := by
    dsimp only [st]; rw [tsub_self]
  rw [hst_z] at hl
  exact ⟨_, seqProg_execV (wf_clear hxR) h1
    (seqProg_execV (wf_clear hyR) h2
      (seqProg_execV (wf_clear h1R) h3
        (seqProg_execV (wf_clear h2R) h4
          (seqProg_execV (wf_copy hzR hcR h0R) h5 hl))))⟩

end RegBlockExecV
local elab "regset_norm" : tactic => regsetNormImpl
local elab "regget_norm" : tactic => reggetNormImpl

/-! ### 7-Case `PrimrecAST` Register Compiler (`compileASTToReg`) -/

/-- Recursive 7-case compiler translating any `PrimrecAST` into a relocatable `RawRegProg` block plus high-water register bound. -/
def compileASTBlock : PrimrecAST → Nat → Nat → Nat → Nat × RawRegProg
  | .zero, _, outReg, sBase => (sBase, clearProg outReg)
  | .succ, inReg, outReg, sBase =>
    let s0 := sBase; let s1 := sBase + 1
    (sBase + 2, seqProg (copyProg inReg s0 s1)
      (seqProg (incProg s0) (seqProg (copyProg s0 outReg s1) (clearProg s0))))
  | .left, inReg, outReg, sBase =>
    let rx := sBase; let ry := sBase + 1; let cnt := sBase + 2
    let t0 := sBase + 3; let t1 := sBase + 4; let t2 := sBase + 5
    (sBase + 6, seqProg (unpairProg inReg rx ry cnt t0 t1 t2)
      (seqProg (copyProg rx outReg t0) (clearRangeProg sBase 6)))
  | .right, inReg, outReg, sBase =>
    let rx := sBase; let ry := sBase + 1; let cnt := sBase + 2
    let t0 := sBase + 3; let t1 := sBase + 4; let t2 := sBase + 5
    (sBase + 6, seqProg (unpairProg inReg rx ry cnt t0 t1 t2)
      (seqProg (copyProg ry outReg t0) (clearRangeProg sBase 6)))
  | .pair a b, inReg, outReg, sBase =>
    let sA := sBase; let sB := sBase + 1; let sOut := sBase + 2
    let s0 := sBase + 3; let s1 := sBase + 4; let s2 := sBase + 5
    let sNext := sBase + 6
    let (rA, pA) := compileASTBlock a inReg sA sNext
    let (rB, pB) := compileASTBlock b inReg sB sNext
    (sNext + rA + rB,
      seqProg pA (seqProg pB (seqProg (pairProg sA sB sOut s0 s1 s2)
        (seqProg (copyProg sOut outReg s0) (clearRangeProg sBase 6)))))
  | .comp a b, inReg, outReg, sBase =>
    let sB := sBase; let sNext := sBase + 1
    let (rB, pB) := compileASTBlock b inReg sB sNext
    let (rA, pA) := compileASTBlock a sB outReg sNext
    (sNext + rB + rA, seqProg pB (seqProg pA (clearProg sB)))
  | .prec f g, inReg, outReg, sBase =>
    let sA := sBase; let sM := sBase + 1; let sY := sBase + 2; let sAcc := sBase + 3
    let sP1 := sBase + 4; let sP2 := sBase + 5
    let cnt := sBase + 6; let t0 := sBase + 7; let t1 := sBase + 8; let t2 := sBase + 9
    let sNext := sBase + 10
    let (rF, pF) := compileASTBlock f sA sAcc sNext
    let (rG, pG) := compileASTBlock g sP2 sAcc sNext
    let setup := seqProg (clearRangeProg sBase 10) (seqProg (unpairProg inReg sA sM cnt t0 t1 t2) pF)
    let body := seqProg (pairProg sY sAcc sP1 t0 t1 t2)
      (seqProg (pairProg sA sP1 sP2 t0 t1 t2)
        (seqProg pG (seqProg (incProg sY) (clearRangeProg (sBase + 4) 6))))
    let finish := seqProg (copyProg sAcc outReg t0) (clearRangeProg sBase 10)
    (sNext + rF + rG, seqProg setup (seqProg (whilePos sM body) finish))

/-- High-water register bound returned by `compileASTBlock` is always `≥ sBase`. -/
theorem compileASTBlock_sBase_le (ast : PrimrecAST) (inReg outReg sBase : Nat) :
    sBase ≤ (compileASTBlock ast inReg outReg sBase).1 := by
  cases ast with
  | zero => exact Nat.le_refl _
  | succ | left | right => simp [compileASTBlock]
  | pair _ _ | comp _ _ | prec _ _ => dsimp only [compileASTBlock]; omega

private theorem wf_unpair_s {R rz rx ry cnt t0 : Nat}
    (h1 : rz < rx) (h2 : rx < ry) (h3 : ry < cnt) (h4 : cnt < t0) (h5 : t0 + 2 < R) :
    WFProg R (unpairProg rz rx ry cnt t0 (t0 + 1) (t0 + 2)) :=
  wf_unpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h5

private theorem wf_pair_s {R ra rb rd s0 : Nat}
    (ha : ra < rd) (hb : rb < rd) (hd : rd < s0) (hs : s0 + 2 < R) :
    WFProg R (pairProg ra rb rd s0 (s0 + 1) (s0 + 2)) :=
  wf_pair (by omega) (by omega) (by omega) (by omega) (by omega) hs

/-- Well-formedness of every compiled `compileASTBlock ast inReg outReg sBase`. -/
theorem compileASTBlock_wf (ast : PrimrecAST) :
    ∀ {inReg outReg sBase R : Nat},
      inReg < sBase → outReg < sBase →
      (compileASTBlock ast inReg outReg sBase).1 ≤ R →
      WFProg R (compileASTBlock ast inReg outReg sBase).2 := by
  induction ast with
  | zero => intro _ outReg _ _ _ hout hr; exact wf_clear (Nat.lt_of_lt_of_le hout hr)
  | succ =>
    intro inReg outReg sBase R hin hout hr
    dsimp only [compileASTBlock] at hr ⊢
    exact wf_seq (wf_copy (by omega) (by omega) (by omega))
      (wf_seq (wf_inc (by omega)) (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_clear (by omega))))
  | left | right =>
    intro inReg outReg sBase R hin hout hr
    dsimp only [compileASTBlock] at hr ⊢
    exact wf_seq (wf_unpair_s hin (by omega) (by omega) (by omega) (by omega))
      (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_clearRange hr))
  | pair a b iha ihb =>
    intro inReg outReg sBase R hin hout hr
    dsimp only [compileASTBlock] at hr ⊢
    exact wf_seq (iha (by omega) (by omega) (by omega))
      (wf_seq (ihb (by omega) (by omega) (by omega))
        (wf_seq (wf_pair_s (by omega) (by omega) (by omega) (by omega))
          (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_clearRange (by omega)))))
  | comp a b iha ihb =>
    intro inReg outReg sBase R hin hout hr
    dsimp only [compileASTBlock] at hr ⊢
    exact wf_seq (ihb (by omega) (by omega) (by omega))
      (wf_seq (iha (by omega) (by omega) (by omega)) (wf_clear (by omega)))
  | prec f g ihf ihg =>
    intro inReg outReg sBase R hin hout hr
    dsimp only [compileASTBlock] at hr ⊢
    have hs10 : sBase + 10 ≤ R := by omega
    refine wf_seq (wf_seq (wf_clearRange hs10)
        (wf_seq (wf_unpair_s hin (by omega) (by omega) (by omega) (by omega))
          (ihf (by omega) (by omega) (by omega))))
      (wf_seq (wf_whilePos (by omega)
        (wf_seq (wf_pair_s (by omega) (by omega) (by omega) (by omega))
          (wf_seq (wf_pair_s (by omega) (by omega) (by omega) (by omega))
            (wf_seq (ihg (by omega) (by omega) (by omega))
              (wf_seq (wf_inc (by omega)) (wf_clearRange (by omega)))))))
        (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_clearRange hs10)))

/-- 4th `PrimrecAST` backend: relocatable Minsky register program taking input in `R₀` and placing output in `R₁`. -/
def compileASTToReg (ast : PrimrecAST) : Nat × RawRegProg :=
  let (rMax, B) := compileASTBlock ast 0 1 2
  (rMax + 2, B ++ [mkHalt])

section CompileASTSoundV

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance astResult_defined (ast : PrimrecAST) :
    𝚺ᴬ₁-Function₁[V] ((toBlueprint_construction ast V).result ![]) via (toBlueprint ast).resultDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact toBlueprint_resultDef_eval ast _ _

private instance astResult_definable (ast : PrimrecAST) :
    𝚺ᴬ₁-Function₁[V] ((toBlueprint_construction ast V).result ![]) :=
  (astResult_defined ast).to_definable

private theorem regSet_zero_of_eq (j : Nat) {s : V} (h : regGet j s = 0) : regSet j 0 s = s := by
  rw [← h]; exact regSet_self_eq j s

private theorem unpair_clean_execV {R rz rx ry cnt t0 : Nat} {regs : V}
    (h1 : rz < rx) (h2 : rx < ry) (h3 : ry < cnt) (h4 : cnt < t0) (h5 : t0 + 2 < R)
    (hzero : ∀ i, cnt ≤ i → regGet i regs = 0) :
    ∃ u : V, BlockExecV R (unpairProg rz rx ry cnt t0 (t0 + 1) (t0 + 2)) regs u
      (regSet ry (π₂ (regGet rz regs)) (regSet rx (π₁ (regGet rz regs)) regs)) := by
  obtain ⟨u, h⟩ := unpairProg_execV (R := R) (rz := rz) (rx := rx) (ry := ry) (cnt := cnt)
    (t0 := t0) (t1 := t0 + 1) (t2 := t0 + 2) h1 h2 h3 h4 (by omega) (by omega) h5 regs
  let r0 := regSet ry (π₂ (regGet rz regs)) (regSet rx (π₁ (regGet rz regs)) regs)
  have hz (i : Nat) (hi : cnt ≤ i) : regGet i r0 = 0 := by
    dsimp only [r0]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero i hi
  change BlockExecV R _ regs u (regSet (t0 + 2) 0 (regSet (t0 + 1) 0 (regSet t0 0 (regSet cnt 0 r0)))) at h
  rw [regSet_zero_of_eq cnt (hz cnt (Nat.le_refl _)), regSet_zero_of_eq t0 (hz t0 (by omega)),
    regSet_zero_of_eq (t0 + 1) (hz (t0 + 1) (by omega)), regSet_zero_of_eq (t0 + 2) (hz (t0 + 2) (by omega))] at h
  exact ⟨u, h⟩

private theorem pair_clean_execV {R ra rb rd s0 : Nat} {regs : V}
    (ha : ra < rd) (hb : rb < rd) (hd0 : rd < s0) (h2R : s0 + 2 < R)
    (hzero : ∀ i, s0 ≤ i → regGet i regs = 0) :
    ∃ u : V, BlockExecV R (pairProg ra rb rd s0 (s0 + 1) (s0 + 2)) regs u
      (regSet rd ⟪regGet ra regs, regGet rb regs⟫ regs) := by
  obtain ⟨u, h⟩ := pairProg_execV (R := R) (ra := ra) (rb := rb) (rd := rd)
    (s0 := s0) (s1 := s0 + 1) (s2 := s0 + 2) (by omega) (by omega) (by omega) (by omega) (by omega) h2R
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ regs
  let r0 := regSet rd ⟪regGet ra regs, regGet rb regs⟫ regs
  have hz (i : Nat) (hi : s0 ≤ i) : regGet i r0 = 0 := by
    dsimp only [r0]; rw [regGet_regSet_ne (by omega)]; exact hzero i hi
  change BlockExecV R _ regs u (regSet (s0 + 2) 0 (regSet (s0 + 1) 0 (regSet s0 0 r0))) at h
  rw [regSet_zero_of_eq s0 (hz s0 (Nat.le_refl _)), regSet_zero_of_eq (s0 + 1) (hz (s0 + 1) (by omega)),
    regSet_zero_of_eq (s0 + 2) (hz (s0 + 2) (by omega))] at h
  exact ⟨u, h⟩

private theorem copy_clearRange_execV (R outReg sBase src t k : Nat) {r1 regs : V}
    (hout : outReg < sBase) (hsrc : sBase ≤ src ∧ src < sBase + k)
    (ht : sBase ≤ t ∧ t < sBase + k) (hst : src ≠ t) (hk : sBase + k ≤ R)
    (hd : regDrop R regs = 0) (hd1 : regDrop R r1 = 0)
    (hzero : ∀ i, sBase ≤ i → regGet i regs = 0)
    (hpre1 : ∀ i < sBase, regGet i r1 = regGet i regs)
    (hpost1 : ∀ i, sBase + k ≤ i → regGet i r1 = 0) :
    ∃ u : V, BlockExecV R (seqProg (copyProg src outReg t) (clearRangeProg sBase k)) r1 u
      (regSet outReg (regGet src r1) regs) := by
  obtain ⟨uc, hc⟩ := copyProg_execV (R := R) (s := src) (d := outReg) (t := t)
    (by omega) (by omega) (by omega) (by omega) hst (by omega) r1
  let r2 := regSet t 0 (regSet outReg (regGet src r1) r1)
  obtain ⟨uclr, regs', hclr, hget⟩ := clearRangeProg_execV (R := R) sBase k hk r2
  have hfull := seqProg_execV (wf_copy (by omega) (by omega) (by omega)) hc hclr
  have heq : regs' = regSet outReg (regGet src r1) regs := by
    apply regs_ext_of_drop (blockExecV_regDrop (Nat.le_refl R) hd1 hfull)
      (by rw [regDrop_regSet_of_lt (by omega), hd])
    intro i _
    by_cases hio : i = outReg
    · rw [hio, (hget outReg).2 (by omega)]
      dsimp only [r2]; rw [regGet_regSet_ne (by omega), regGet_regSet_self, regGet_regSet_self]
    · rw [regGet_regSet_ne hio]
      by_cases his : i < sBase
      · rw [(hget i).2 (by omega)]; dsimp only [r2]
        rw [regGet_regSet_ne (by omega), regGet_regSet_ne hio, hpre1 i his]
      · by_cases hik : i < sBase + k
        · rw [(hget i).1 ⟨by omega, hik⟩, hzero i (by omega)]
        · rw [(hget i).2 (by omega)]; dsimp only [r2]
          rw [regGet_regSet_ne (by omega), regGet_regSet_ne hio, hpost1 i (by omega), hzero i (by omega)]
  exact ⟨_, heq ▸ hfull⟩

private theorem unpair_proj_execV {inReg outReg sBase R src : Nat} {regs : V}
    (hin : inReg < sBase) (hout : outReg < sBase) (hsrc : src = sBase ∨ src = sBase + 1)
    (hr : sBase + 6 ≤ R) (hd : regDrop R regs = 0) (hzero : ∀ i, sBase ≤ i → regGet i regs = 0) :
    ∃ t : V, BlockExecV R (seqProg (unpairProg inReg sBase (sBase + 1) (sBase + 2) (sBase + 3) (sBase + 4) (sBase + 5))
      (seqProg (copyProg src outReg (sBase + 3)) (clearRangeProg sBase 6))) regs t
      (regSet outReg (if src = sBase then π₁ (regGet inReg regs) else π₂ (regGet inReg regs)) regs) := by
  obtain ⟨u1, h1⟩ := unpair_clean_execV (R := R) (rz := inReg) (rx := sBase) (ry := sBase + 1)
    (cnt := sBase + 2) (t0 := sBase + 3) hin (by omega) (by omega) (by omega) (by omega)
    (fun i hi => hzero i (by omega))
  let r1 := regSet (sBase + 1) (π₂ (regGet inReg regs)) (regSet sBase (π₁ (regGet inReg regs)) regs)
  obtain ⟨u2, h2⟩ := copy_clearRange_execV R outReg sBase src (sBase + 3) 6 (r1 := r1)
    hout ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hr hd
    (by dsimp only [r1]; simp [regDrop_regSet_of_lt (by omega : sBase + 1 < R),
      regDrop_regSet_of_lt (by omega : sBase < R), hd]) hzero
    (fun i hi => by dsimp only [r1]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)])
    (fun i hi => by dsimp only [r1]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero i (by omega))
  have hget_src : regGet src r1 = if src = sBase then π₁ (regGet inReg regs) else π₂ (regGet inReg regs) := by
    rcases hsrc with rfl | rfl
    · dsimp only [r1]; rw [ite_eq_left rfl, regGet_regSet_ne (by omega), regGet_regSet_self]
    · dsimp only [r1]; rw [ite_eq_right (by omega), regGet_regSet_self]
  rw [hget_src] at h2
  exact ⟨_, seqProg_execV (wf_unpair_s hin (by omega) (by omega) (by omega) (by omega)) h1 h2⟩

private noncomputable def precStV (sBase : Nat) (resP : V → V) (a m regs k : V) : V :=
  regSet (sBase + 3) (resP ⟪a, k⟫) (regSet (sBase + 2) k (regSet (sBase + 1) (m - k) (regSet sBase a regs)))
private instance precStV_definable (sBase : Nat) (resP : V → V) [𝚺ᴬ₁-Function₁[V] resP]
    (a m regs : V) : 𝚺ᴬ₁-Function₁[V] (precStV sBase resP a m regs) := by unfold precStV; fast_s1

/-- Full `𝗜𝚺₁` execution soundness of `compileASTBlock` against `(toBlueprint_construction ast V).result ![]`. -/
theorem compileASTBlock_execV (ast : PrimrecAST) :
    ∀ {inReg outReg sBase R : Nat} {regs : V},
      inReg < sBase → outReg < sBase →
      (compileASTBlock ast inReg outReg sBase).1 ≤ R →
      regDrop R regs = 0 →
      (∀ i, sBase ≤ i → regGet i regs = 0) →
      ∃ t : V, BlockExecV R (compileASTBlock ast inReg outReg sBase).2 regs t
        (regSet outReg ((toBlueprint_construction ast V).result ![] (regGet inReg regs)) regs) := by
  induction ast with
  | zero =>
    intro inReg outReg sBase R regs _ hout hr _ _
    rw [toBlueprint_result_zero_ast]
    exact ⟨_, clearProg_execV (R := R) (Nat.lt_of_lt_of_le hout hr) regs⟩
  | succ =>
    intro inReg outReg sBase R regs hin hout hr hd hzero
    dsimp only [compileASTBlock] at hr ⊢; rw [toBlueprint_result_succ_ast]
    obtain ⟨u1, h1⟩ := copyProg_execV (R := R) (s := inReg) (d := sBase) (t := sBase + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) regs
    rw [regSet_zero_of_eq (sBase + 1) (by rw [regGet_regSet_ne (by omega)]; exact hzero (sBase + 1) (by omega))] at h1
    let r1 := regSet sBase (regGet inReg regs) regs
    have h2 := incProg_execV (R := R) (j := sBase) (by omega) r1
    rw [regGet_regSet_self, regSet_overwrite] at h2
    let r2 := regSet sBase (regGet inReg regs + 1) regs
    obtain ⟨u3, h3⟩ := copyProg_execV (R := R) (s := sBase) (d := outReg) (t := sBase + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) r2
    rw [regGet_regSet_self, regSet_zero_of_eq (sBase + 1) (by
      rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero (sBase + 1) (by omega))] at h3
    have h4 := clearProg_execV (R := R) (j := sBase) (by omega) (regSet outReg (regGet inReg regs + 1) r2)
    rw [regSet_comm (by omega : sBase ≠ outReg), regSet_overwrite,
      regSet_zero_of_eq sBase (hzero sBase (Nat.le_refl _))] at h4
    exact ⟨_, seqProg_execV (wf_copy (by omega) (by omega) (by omega)) h1
      (seqProg_execV (wf_inc (by omega)) h2
        (seqProg_execV (wf_copy (by omega) (by omega) (by omega)) h3 h4))⟩
  | left =>
    intro inReg outReg sBase R regs hin hout hr hd hzero
    rw [toBlueprint_result_left_ast]
    simpa [compileASTBlock] using unpair_proj_execV (src := sBase) hin hout (Or.inl rfl) hr hd hzero
  | right =>
    intro inReg outReg sBase R regs hin hout hr hd hzero
    rw [toBlueprint_result_right_ast]
    simpa [compileASTBlock] using unpair_proj_execV (src := sBase + 1) hin hout (Or.inr rfl) hr hd hzero
  | pair a b iha ihb =>
    intro inReg outReg sBase R regs hin hout hr hd hzero
    dsimp only [compileASTBlock] at hr ⊢; rw [toBlueprint_result_pair_ast]
    have hrA : (compileASTBlock a inReg sBase (sBase + 6)).1 ≤ R := by omega
    have hrB : (compileASTBlock b inReg (sBase + 1) (sBase + 6)).1 ≤ R := by omega
    let va := (toBlueprint_construction a V).result ![] (regGet inReg regs)
    let vb := (toBlueprint_construction b V).result ![] (regGet inReg regs)
    obtain ⟨uA, hA⟩ := iha (by omega) (by omega) hrA hd (fun i hi => hzero i (by omega))
    let r1 := regSet sBase va regs
    have hd1 : regDrop R r1 = 0 := by rw [regDrop_regSet_of_lt (by omega), hd]
    obtain ⟨uB, hB⟩ := ihb (regs := r1) (by omega) (by omega) hrB hd1
      (fun i hi => by rw [regGet_regSet_ne (by omega)]; exact hzero i (by omega))
    rw [regGet_regSet_ne (by omega : inReg ≠ sBase)] at hB
    let r2 := regSet (sBase + 1) vb r1
    obtain ⟨uP, hP⟩ := pair_clean_execV (R := R) (regs := r2) (ra := sBase) (rb := sBase + 1) (rd := sBase + 2)
      (s0 := sBase + 3) (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by dsimp only [r2, r1]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero i (by omega))
    rw [show regGet sBase r2 = va by dsimp only [r2, r1]; rw [regGet_regSet_ne (by omega), regGet_regSet_self],
      show regGet (sBase + 1) r2 = vb by dsimp only [r2]; rw [regGet_regSet_self]] at hP
    let r3 := regSet (sBase + 2) ⟪va, vb⟫ r2
    obtain ⟨uF, hF⟩ := copy_clearRange_execV R outReg sBase (sBase + 2) (sBase + 3) 6 (r1 := r3)
      hout ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega) hd
      (by dsimp only [r3, r2]; simp [regDrop_regSet_of_lt (by omega : sBase + 2 < R),
        regDrop_regSet_of_lt (by omega : sBase + 1 < R), hd1]) hzero
      (fun i hi => by dsimp only [r3, r2, r1]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)])
      (fun i hi => by dsimp only [r3, r2, r1]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero i (by omega))
    rw [show regGet (sBase + 2) r3 = ⟪va, vb⟫ by dsimp only [r3]; rw [regGet_regSet_self]] at hF
    exact ⟨_, seqProg_execV (compileASTBlock_wf a (by omega) (by omega) hrA) hA
      (seqProg_execV (compileASTBlock_wf b (by omega) (by omega) hrB) hB
        (seqProg_execV (wf_pair_s (by omega) (by omega) (by omega) (by omega)) hP hF))⟩
  | comp a b iha ihb =>
    intro inReg outReg sBase R regs hin hout hr hd hzero
    dsimp only [compileASTBlock] at hr ⊢; rw [toBlueprint_result_comp_ast]
    have hrB : (compileASTBlock b inReg sBase (sBase + 1)).1 ≤ R := by omega
    have hrA : (compileASTBlock a sBase outReg (sBase + 1)).1 ≤ R := by omega
    let vb := (toBlueprint_construction b V).result ![] (regGet inReg regs)
    obtain ⟨uB, hB⟩ := ihb (by omega) (by omega) hrB hd (fun i hi => hzero i (by omega))
    let r1 := regSet sBase vb regs
    obtain ⟨uA, hA⟩ := iha (regs := r1) (by omega) (by omega) hrA
      (by rw [regDrop_regSet_of_lt (by omega), hd])
      (fun i hi => by rw [regGet_regSet_ne (by omega)]; exact hzero i (by omega))
    rw [regGet_regSet_self] at hA
    let r2 := regSet outReg ((toBlueprint_construction a V).result ![] vb) r1
    have hC := clearProg_execV (R := R) (j := sBase) (by omega) r2
    rw [show regSet sBase 0 r2 = regSet outReg ((toBlueprint_construction a V).result ![] vb) regs by
      dsimp only [r2, r1]; rw [regSet_comm (by omega : sBase ≠ outReg), regSet_overwrite,
        regSet_zero_of_eq sBase (hzero sBase (Nat.le_refl _))]] at hC
    exact ⟨_, seqProg_execV (compileASTBlock_wf b (by omega) (by omega) hrB) hB
      (seqProg_execV (compileASTBlock_wf a (by omega) (by omega) hrA) hA hC)⟩
  | prec f g ihf ihg =>
    intro inReg outReg sBase R regs hin hout hr hd hzero
    dsimp only [compileASTBlock] at hr ⊢
    have hrF : (compileASTBlock f sBase (sBase + 3) (sBase + 10)).1 ≤ R := by omega
    have hrG : (compileASTBlock g (sBase + 5) (sBase + 3) (sBase + 10)).1 ≤ R := by omega
    have hs10 : sBase + 10 ≤ R := by omega
    let u := regGet inReg regs
    let a := π₁ u; let m := π₂ u
    let resP : V → V := fun x => (toBlueprint_construction (.prec f g) V).result ![] x
    have hresP_def : 𝚺ᴬ₁-Function₁[V] resP := (toBlueprint_defined (V := V) (.prec f g)).to_definable
    obtain ⟨uc0, r_c0, hc0, hclr0⟩ := clearRangeProg_execV (R := R) sBase 10 hs10 regs
    rw [show r_c0 = regs by
      apply regs_ext_of_drop (blockExecV_regDrop (Nat.le_refl R) hd hc0) hd; intro i _
      by_cases hs : sBase ≤ i ∧ i < sBase + 10
      · rw [(hclr0 i).1 hs, hzero i hs.1]
      · exact (hclr0 i).2 hs] at hc0
    obtain ⟨uu, hu⟩ := unpair_clean_execV (R := R) (regs := regs) (rz := inReg) (rx := sBase) (ry := sBase + 1)
      (cnt := sBase + 6) (t0 := sBase + 7) hin (by omega) (by omega) (by omega) (by omega)
      (fun i hi => hzero i (by omega))
    let r_unp := regSet (sBase + 1) m (regSet sBase a regs)
    have hd_unp : regDrop R r_unp = 0 := by
      dsimp only [r_unp]; simp [regDrop_regSet_of_lt (by omega : sBase + 1 < R),
        regDrop_regSet_of_lt (by omega : sBase < R), hd]
    obtain ⟨uF, hF⟩ := ihf (regs := r_unp) (by omega) (by omega) hrF hd_unp
      (fun i hi => by dsimp only [r_unp]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero i (by omega))
    rw [show regGet sBase r_unp = a by regget_norm,
      ← toBlueprint_result_prec_zero_ast f g a] at hF
    let st : V → V := fun k =>
      regSet (sBase + 3) (resP ⟪a, k⟫) (regSet (sBase + 2) k (regSet (sBase + 1) (m - k) (regSet sBase a regs)))
    have hst_def : 𝚺ᴬ₁-Function₁[V] st := precStV_definable sBase resP a m regs
    have hst_drop (k : V) : regDrop R (st k) = 0 := by
      dsimp only [st]; simp [regDrop_regSet_of_lt (by omega : sBase + 3 < R),
        regDrop_regSet_of_lt (by omega : sBase + 2 < R), regDrop_regSet_of_lt (by omega : sBase + 1 < R),
        regDrop_regSet_of_lt (by omega : sBase < R), hd]
    have hst0 : regSet (sBase + 3) (resP ⟪a, 0⟫) r_unp = st 0 := by
      dsimp only [st, r_unp]; rw [tsub_zero, regSet_zero_of_eq (sBase + 2) (by
        rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero (sBase + 2) (by omega))]
    rw [hst0] at hF
    have hsetup := seqProg_execV (wf_clearRange hs10) hc0
      (seqProg_execV (wf_unpair_s hin (by omega) (by omega) (by omega) (by omega)) hu hF)
    let body := seqProg (pairProg (sBase + 2) (sBase + 3) (sBase + 4) (sBase + 7) (sBase + 8) (sBase + 9))
      (seqProg (pairProg sBase (sBase + 4) (sBase + 5) (sBase + 7) (sBase + 8) (sBase + 9))
        (seqProg (compileASTBlock g (sBase + 5) (sBase + 3) (sBase + 10)).2
          (seqProg (incProg (sBase + 2)) (clearRangeProg (sBase + 4) 6))))
    obtain ⟨uL, _, hL⟩ := whilePos_loop_execV (R := R) (j := sBase + 1) (B := body) (by omega) st m
      (fun k hk => ⟨by regget_norm; exact ne_of_gt (tsub_pos_of_lt hk), by
        rw [show regGet (sBase + 1) (st k) = m - k by regget_norm, Arithmetic.sub_sub]
        let rk := regSet (sBase + 1) (m - (k + 1)) (st k)
        have hdk : regDrop R rk = 0 := by
          dsimp only [rk]; rw [regDrop_regSet_of_lt (by omega : sBase + 1 < R), hst_drop]
        have hzk (i : Nat) (hi : sBase + 4 ≤ i) : regGet i rk = 0 := by regget_norm; exact hzero i (by omega)
        obtain ⟨up1, hp1⟩ := pair_clean_execV (R := R) (regs := rk) (ra := sBase + 2) (rb := sBase + 3)
          (rd := sBase + 4) (s0 := sBase + 7) (by omega) (by omega) (by omega) (by omega)
          (fun i hi => hzk i (by omega))
        rw [show regGet (sBase + 2) rk = k by regget_norm,
          show regGet (sBase + 3) rk = resP ⟪a, k⟫ by regget_norm] at hp1
        let rb1 := regSet (sBase + 4) ⟪k, resP ⟪a, k⟫⟫ rk
        obtain ⟨up2, hp2⟩ := pair_clean_execV (R := R) (regs := rb1) (ra := sBase) (rb := sBase + 4)
          (rd := sBase + 5) (s0 := sBase + 7) (by omega) (by omega) (by omega) (by omega)
          (fun i hi => by regget_norm; exact hzero i (by omega))
        rw [show regGet sBase rb1 = a by regget_norm,
          show regGet (sBase + 4) rb1 = ⟪k, resP ⟪a, k⟫⟫ by regget_norm] at hp2
        let rb2 := regSet (sBase + 5) ⟪a, ⟪k, resP ⟪a, k⟫⟫⟫ rb1
        have hdb2 : regDrop R rb2 = 0 := by
          dsimp only [rb2, rb1]; simp [regDrop_regSet_of_lt (by omega : sBase + 5 < R),
            regDrop_regSet_of_lt (by omega : sBase + 4 < R), hdk]
        obtain ⟨ug, hg⟩ := ihg (regs := rb2) (by omega) (by omega) hrG hdb2
          (fun i hi => by regget_norm; exact hzero i (by omega))
        rw [show regGet (sBase + 5) rb2 = ⟪a, ⟪k, resP ⟪a, k⟫⟫⟫ by regget_norm,
          ← toBlueprint_result_prec_succ_ast f g a k] at hg
        let rb3 := regSet (sBase + 3) (resP ⟪a, k + 1⟫) rb2
        have hinc := incProg_execV (R := R) (j := sBase + 2) (by omega) rb3
        rw [show regGet (sBase + 2) rb3 = k by regget_norm] at hinc
        let rb4 := regSet (sBase + 2) (k + 1) rb3
        obtain ⟨uclr, rb5, hclr_b, hget_b⟩ := clearRangeProg_execV (R := R) (sBase + 4) 6 (by omega) rb4
        have hbody_ex := seqProg_execV (wf_pair_s (by omega) (by omega) (by omega) (by omega)) hp1
          (seqProg_execV (wf_pair_s (by omega) (by omega) (by omega) (by omega)) hp2
            (seqProg_execV (compileASTBlock_wf g (by omega) (by omega) hrG) hg
              (seqProg_execV (wf_inc (by omega)) hinc hclr_b)))
        have heq_b : rb5 = st (k + 1) := by
          apply regs_ext_of_drop (m := R) (blockExecV_regDrop (Nat.le_refl R) hdk hbody_ex) (hst_drop (k + 1))
          intro i _
          by_cases hmid : sBase + 4 ≤ i ∧ i < sBase + 4 + 6
          · rw [(hget_b i).1 hmid]; regget_norm; exact (hzero i (by omega)).symm
          · rw [(hget_b i).2 hmid]
            have hne5 : i ≠ sBase + 5 := fun h => hmid ⟨by omega, by omega⟩
            have hne4 : i ≠ sBase + 4 := fun h => hmid ⟨by omega, by omega⟩
            by_cases h2 : i = sBase + 2; · subst h2; regget_norm
            by_cases h3 : i = sBase + 3; · subst h3; regget_norm
            by_cases h1 : i = sBase + 1; · subst h1; regget_norm
            regget_norm
        exact ⟨_, heq_b ▸ hbody_ex⟩⟩)
      (by regget_norm; exact tsub_self _)
    obtain ⟨uF_end, hfin⟩ := copy_clearRange_execV R outReg sBase (sBase + 3) (sBase + 7) 10 (r1 := st m)
      hout ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) hs10 hd (hst_drop m) hzero
      (fun i hi => by dsimp only [st]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega),
        regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)])
      (fun i hi => by dsimp only [st]; rw [regGet_regSet_ne (by omega), regGet_regSet_ne (by omega),
        regGet_regSet_ne (by omega), regGet_regSet_ne (by omega)]; exact hzero i (by omega))
    rw [show regGet (sBase + 3) (st m) = resP u by
      dsimp only [st]; rw [regGet_regSet_self]; dsimp only [a, m]; rw [pair_unpair]] at hfin
    have hw_setup : WFProg R (seqProg (clearRangeProg sBase 10)
        (seqProg (unpairProg inReg sBase (sBase + 1) (sBase + 6) (sBase + 7) (sBase + 8) (sBase + 9))
          (compileASTBlock f sBase (sBase + 3) (sBase + 10)).2)) :=
      wf_seq (wf_clearRange hs10)
        (wf_seq (wf_unpair_s hin (by omega) (by omega) (by omega) (by omega))
          (compileASTBlock_wf f (by omega) (by omega) hrF))
    have hw_body : WFProg R (whilePos (sBase + 1) body) :=
      wf_whilePos (by omega)
        (wf_seq (wf_pair_s (by omega) (by omega) (by omega) (by omega))
          (wf_seq (wf_pair_s (by omega) (by omega) (by omega) (by omega))
            (wf_seq (compileASTBlock_wf g (by omega) (by omega) hrG)
              (wf_seq (wf_inc (by omega)) (wf_clearRange (by omega))))))
    exact ⟨_, seqProg_execV hw_setup hsetup (seqProg_execV hw_body hL hfin)⟩

/-- Installing a well-formed block `B` before a trailing `mkHalt` instruction. -/
theorem inst_append_halt {r : Nat} {B : RawRegProg} (hwf : WFProg r B) :
    InstalledAt (B ++ [mkHalt]) 0 B.length B :=
  installedAt_zero_of_wf hwf (by simp) fun _ hk => by simp only [List.getElem?_append_left hk]

/-- Soundness of `compileASTToReg` in every `𝗜𝚺₁` (hence every `Peano`) model `V`. -/
theorem compileASTToReg_evalV (ast : PrimrecAST) (u : V) :
    let (R, P) := compileASTToReg ast
    ∃ T_reg : V, RegHaltsInV R P (initCfgV R u) T_reg ∧
      regGet 1 (π₂ (regRunCfgV R P (initCfgV R u) T_reg)) =
        (toBlueprint_construction ast V).result ![] u := by
  dsimp only [compileASTToReg]
  let rMax := (compileASTBlock ast 0 1 2).1
  let B := (compileASTBlock ast 0 1 2).2
  let R := rMax + 2
  have hR2 : 2 ≤ R := by omega
  have hrMax : rMax ≤ R := by omega
  have hinit : initCfgV R u = ⟪0, ⟪u, 0⟫⟫ := by
    have hR0 : R ≠ 0 := by omega
    simp [initCfgV, initRegsV, hR0]
  have hd : regDrop R (⟪u, (0 : V)⟫ : V) = 0 := by
    obtain ⟨d, hdR⟩ : ∃ d, R = d + 1 := ⟨R - 1, by omega⟩
    rw [hdR]; simp [regDrop]
  have hzero : ∀ i, 2 ≤ i → regGet i (⟪u, (0 : V)⟫ : V) = 0 := fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp [regGet]
  obtain ⟨t, hexB⟩ := compileASTBlock_execV ast (R := R) (regs := ⟪u, 0⟫)
    (by decide) (by decide) hrMax hd hzero
  have hwf := compileASTBlock_wf ast (R := R) (by decide) (by decide) hrMax
  have hexP := installedAt_execV (inst_append_halt hwf) hexB
  have he0 : entryAt 0 B.length B = 0 := by unfold entryAt; split_ifs <;> omega
  rw [he0, Nat.cast_zero] at hexP
  have hhalt : regStepOptV R (B ++ [mkHalt])
      ⟪(B.length : V), regSet 1 ((toBlueprint_construction ast V).result ![] (regGet 0 ⟪u, 0⟫)) ⟪u, 0⟫⟫ = 0 := by
    rw [regStepOptV_lookup_nat, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp [mkHalt, execInstrOptV, instrHalts]
  rw [hinit]
  refine ⟨t, RegHaltsInV.of_exec hexP hhalt, ?_⟩
  rw [hexP.1, pi₂_pair, regGet_regSet_self]
  simp [regGet]

end CompileASTSoundV

private theorem executes_reg_length {R : Nat} {P : RawRegProg} {c₀ cf : RegConfig} {t : Nat}
    (hex : PNP.ClockedSearch.Executes (regStepCfg R P) c₀ t cf) (hl : c₀.2.length = R) :
    cf.2.length = R := by
  induction hex with
  | refl => exact hl
  | next hs _ ih => exact ih ((regStep_length hs).trans hl)

/-- Standard `Nat` soundness of `compileASTToReg` against `evalAST`. -/
theorem compileASTToReg_evalNat (ast : PrimrecAST) (u : Nat) :
    let (R, P) := compileASTToReg ast
    ∃ T_reg cf, PNP.ClockedSearch.Executes (regStepCfg R P) (0, initUnboundedRegs R u) T_reg cf ∧
      regStepCfg R P cf = none ∧ cf.2.getD 1 0 = evalAST ast u := by
  dsimp only [compileASTToReg]
  obtain ⟨T_reg, hhaltV, houtV⟩ := compileASTToReg_evalV (V := Nat) ast u
  let R := (compileASTBlock ast 0 1 2).1 + 2
  let P := (compileASTBlock ast 0 1 2).2 ++ [mkHalt]
  have hlen0 : (0, initUnboundedRegs R u).2.length = R := by
    dsimp only [R]; simp [initUnboundedRegs]
  have hpack : packCfg (0, initUnboundedRegs R u) = initCfgV (V := Nat) R u := by
    simp [packCfg, initCfgV, packRegs_initUnboundedRegs, nat_pair_eq]
  rw [← hpack] at hhaltV houtV
  obtain ⟨cf, hex, hnone⟩ :=
    (regExecV_iff_executes (prog := P) hlen0 T_reg).2.mp hhaltV
  have hcf_len : cf.2.length = R := executes_reg_length hex hlen0
  have hrun : regRunCfgV (V := Nat) R P (packCfg (0, initUnboundedRegs R u)) T_reg = packCfg cf :=
    ((regExecV_iff_executes (prog := P) hlen0 T_reg).1 cf hcf_len hex).1
  rw [hrun, packCfg, pi_two_nat, Nat.unpair_pair, regGet_packRegs, toBlueprint_result_nat] at houtV
  exact ⟨T_reg, cf, hex, hnone, houtV⟩

/-! ## Section 4: Proof-Search Machine (`searchASTProg`) and Fuel-Metered Exponential Delay (`slowDelayRegProg`) -/

/-- One iteration of `searchASTProg`: pair `(R₀, R₁)` into `R₂`, evaluate `ast` from `R₂` into `R₃`,
and clear `R₂` back to `0`. -/
def searchIterProg (ast : PrimrecAST) : RawRegProg :=
  seqProg (pairProg 0 1 2 4 5 6)
    (seqProg (compileASTBlock ast 2 3 7).2 (clearProg 2))

/-- Unbounded Minsky register machine searching `d = 0, 1, 2, ...` for the first `d` with
`evalAST ast ⟪d, φ₀⟫ ≠ 0`, starting from the all-zero configuration `0`. -/
def searchASTProg (ast : PrimrecAST) (φ₀ : Nat) : Nat × RawRegProg :=
  let (rM, _) := compileASTBlock ast 2 3 7
  let rS := rM + 7
  let bInit := incNProg φ₀ 1
  let bIter := searchIterProg ast
  let pcLoop := bInit.length
  let pcChk := pcLoop + bIter.length
  (rS, bInit ++ retargetProg pcLoop pcChk bIter ++
    [mkDec 3 (pcChk + 1) (pcChk + 2), mkInc 0 pcLoop, mkHalt])

/-- Setup block for `slowDelayRegProg`: copies initial `R₀ = n` into `R₁` (`r_n`) and `R₂` (`r_fuel`),
clearing `R₀` to `0`. -/
def setupSlowProg : RawRegProg :=
  whilePos 0 (seqProg (incProg 1) (incProg 2))

/-- Exponential-delay and countdown block on registers `0..9`:
given `R₁ = n`, `R₃ = s`, and `R₄..R₉ = 0`, computes `R₆ := (n + 2) ^ (s + 3)` via `s + 3`
unary multiplications by `n + 2` and then counts `R₆` down to `0`. -/
def delayProg : RawRegProg :=
  seqProg (seqProg (copyProg 1 4 7) (incNProg 2 4))
    (seqProg (seqProg (copyProg 3 5 7) (incNProg 3 5))
      (seqProg (incProg 6)
        (seqProg (whilePos 5 (seqProg (mulProg 6 4 8 7 9) (seqProg (clearProg 6) (moveAdd 8 6))))
          (clearProg 6))))

/-- Well-formedness of one search iteration `searchIterProg ast`. -/
theorem wf_searchIter (ast : PrimrecAST) :
    WFProg ((compileASTBlock ast 2 3 7).1 + 7) (searchIterProg ast) :=
  wf_seq (wf_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (wf_seq (compileASTBlock_wf ast (by omega) (by omega) (by omega)) (wf_clear (by omega)))

/-- Well-formedness of `setupSlowProg` over `R ≥ 3` registers. -/
theorem wf_setupSlow {R : Nat} (hR : 3 ≤ R) : WFProg R setupSlowProg :=
  wf_whilePos (by omega) (wf_seq (wf_inc (by omega)) (wf_inc (by omega)))

/-- Well-formedness of `delayProg` over `R ≥ 10` registers. -/
theorem wf_delayProg {R : Nat} (hR : 10 ≤ R) : WFProg R delayProg :=
  wf_seq (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_incN 2 (by omega)))
    (wf_seq (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_incN 3 (by omega)))
      (wf_seq (wf_inc (by omega))
        (wf_seq (wf_whilePos (by omega)
          (wf_seq (wf_mul (by omega) (by omega) (by omega) (by omega) (by omega))
            (wf_seq (wf_clear (by omega)) (wf_moveAdd (by omega) (by omega)))))
          (wf_clear (by omega)))))

section SearchAndDelayExecV

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Loop state tuple for `searchASTProg` holding candidate witness `d` in `R₀` and fixed `φ₀` in `R₁`. -/
noncomputable def searchStateV (φ₀ : Nat) (d : V) : V :=
  regSet 1 (φ₀ : V) (regSet 0 d 0)

instance searchStateV_definable (φ₀ : Nat) : 𝚺ᴬ₁-Function₁[V] (searchStateV φ₀) := by
  unfold searchStateV; fast_s1

private theorem searchIterProg_execV (ast : PrimrecAST) (φ₀ : Nat) (d : V) :
    let rS := (compileASTBlock ast 2 3 7).1 + 7
    ∃ u : V, BlockExecV rS (searchIterProg ast) (searchStateV φ₀ d) u
      (regSet 3 ((toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫) (searchStateV φ₀ d)) := by
  intro rS
  have hd0 : regDrop rS (searchStateV φ₀ d) = 0 := by
    dsimp only [searchStateV]
    rw [regDrop_regSet_of_lt (by omega : 1 < rS), regDrop_regSet_of_lt (by omega : 0 < rS)]
    exact regDrop_zero_regs rS
  have hz : ∀ i, 2 ≤ i → regGet i (searchStateV φ₀ d) = 0 := fun i hi => by
    dsimp only [searchStateV]; regget_norm; exact regGet_zero_regs _
  obtain ⟨u1, hp⟩ := pairProg_execV (R := rS) (ra := 0) (rb := 1) (rd := 2) (s0 := 4) (s1 := 5) (s2 := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (searchStateV φ₀ d)
  have hg0 : regGet 0 (searchStateV φ₀ d) = d := by dsimp only [searchStateV]; regget_norm
  have hg1 : regGet 1 (searchStateV φ₀ d) = (φ₀ : V) := by
    dsimp only [searchStateV]; exact regGet_regSet_self _ _ _
  have hr1_eq : regSet 6 0 (regSet 5 0 (regSet 4 0 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)))) =
      regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d) := by
    have h4 : regSet 4 0 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)) =
        regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d) := by
      rw [show (0 : V) = regGet 4 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)) by
        rw [regGet_regSet_ne (by decide), hz 4 (by decide)], regSet_self_eq]
    have h5 : regSet 5 0 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)) =
        regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d) := by
      rw [show (0 : V) = regGet 5 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)) by
        rw [regGet_regSet_ne (by decide), hz 5 (by decide)], regSet_self_eq]
    have h6 : regSet 6 0 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)) =
        regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d) := by
      rw [show (0 : V) = regGet 6 (regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)) by
        rw [regGet_regSet_ne (by decide), hz 6 (by decide)], regSet_self_eq]
    rw [h4, h5, h6]
  rw [hg0, hg1, hr1_eq] at hp
  let r1 := regSet 2 ⟪d, (φ₀ : V)⟫ (searchStateV φ₀ d)
  obtain ⟨u2, hev⟩ := compileASTBlock_execV ast (inReg := 2) (outReg := 3) (sBase := 7) (R := rS) (regs := r1)
    (by decide) (by decide) (by omega)
    (by dsimp only [r1]; rw [regDrop_regSet_of_lt (by omega : 2 < rS), hd0])
    (fun i hi => by regget_norm; exact hz i (by omega))
  have hg2 : regGet 2 r1 = ⟪d, (φ₀ : V)⟫ := regGet_regSet_self _ _ _
  rw [hg2] at hev
  let r2 := regSet 3 ((toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫) r1
  have hc2 := clearProg_execV (R := rS) (j := 2) (by omega) r2
  have hfin : regSet 2 0 r2 =
      regSet 3 ((toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫) (searchStateV φ₀ d) := by
    dsimp only [r2, r1]
    rw [regSet_comm (by decide : 2 ≠ 3), regSet_overwrite,
      show (0 : V) = regGet 2 (searchStateV φ₀ d) by exact (hz 2 (by decide)).symm, regSet_self_eq]
  rw [hfin] at hc2
  exact ⟨_, seqProg_execV (wf_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hp
    (seqProg_execV (compileASTBlock_wf ast (by omega) (by omega) (by omega)) hev hc2)⟩

private theorem inst_search_init (ast : PrimrecAST) (φ₀ : Nat) :
    InstalledAt (searchASTProg ast φ₀).2 0 (incNProg φ₀ 1).length (incNProg φ₀ 1) :=
  installedAt_zero_of_wf (wf_incN (r := (compileASTBlock ast 2 3 7).1 + 7) φ₀ (by omega : 1 < _))
    (by dsimp only [searchASTProg]; simp)
    fun _ hk => by
      dsimp only [searchASTProg]; rw [List.append_assoc, List.getElem?_append_left hk]

private theorem inst_search_iter_aux (bInit bIter tail : RawRegProg) :
    InstalledAt (bInit ++ retargetProg bInit.length (bInit.length + bIter.length) bIter ++ tail)
      bInit.length (bInit.length + bIter.length) bIter := by
  refine ⟨by simp, by simp, fun k hk => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hk])]
  simp [retargetProg, hk]

private theorem inst_search_iter (ast : PrimrecAST) (φ₀ : Nat) :
    InstalledAt (searchASTProg ast φ₀).2 (incNProg φ₀ 1).length
      ((incNProg φ₀ 1).length + (searchIterProg ast).length) (searchIterProg ast) :=
  inst_search_iter_aux _ _ _

private theorem searchIterProg_len_pos (ast : PrimrecAST) : 0 < (searchIterProg ast).length := by
  dsimp only [searchIterProg]; simp [clearProg]

private theorem searchASTProg_entry_iter (ast : PrimrecAST) (φ₀ : Nat) :
    entryAt (incNProg φ₀ 1).length ((incNProg φ₀ 1).length + (searchIterProg ast).length)
      (searchIterProg ast) = (incNProg φ₀ 1).length := by
  have hiter_pos := searchIterProg_len_pos ast
  unfold entryAt; split_ifs <;> omega

private theorem searchASTProg_tail_get (ast : PrimrecAST) (φ₀ i : Nat) :
    (searchASTProg ast φ₀).2[(incNProg φ₀ 1).length + (searchIterProg ast).length + i]? =
      GetElem?.getElem? ([mkDec 3 ((incNProg φ₀ 1).length + (searchIterProg ast).length + 1)
          ((incNProg φ₀ 1).length + (searchIterProg ast).length + 2),
        mkInc 0 (incNProg φ₀ 1).length, mkHalt] : RawRegProg) i := by
  dsimp only [searchASTProg]
  let bInit := incNProg φ₀ 1
  let bIter := searchIterProg ast
  let pcChk := bInit.length + bIter.length
  rw [List.getElem?_append_right (by simp),
    show pcChk + i - (bInit ++ retargetProg bInit.length pcChk bIter).length = i by simp [pcChk]]

/-- Loop execution lemma: if no `q < D` satisfies `ast(⟪q, φ₀⟫) ≠ 0`, `searchASTProg` reaches `searchStateV φ₀ D` in `≥ D` steps. -/
theorem searchASTProg_loopV (ast : PrimrecAST) (φ₀ : Nat) (D : V)
    (hnone : ∀ q < D, (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫ = 0) :
    ∃ t : V, D ≤ t ∧ RegExecV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 t
      ⟪((incNProg φ₀ 1).length : V), searchStateV φ₀ D⟫ := by
  dsimp only [searchASTProg]
  let rS := (compileASTBlock ast 2 3 7).1 + 7
  let bInit := incNProg φ₀ 1
  let bIter := searchIterProg ast
  let pcLoop := bInit.length
  let pcChk := pcLoop + bIter.length
  let pS := bInit ++ retargetProg pcLoop pcChk bIter ++
    [mkDec 3 (pcChk + 1) (pcChk + 2), mkInc 0 pcLoop, mkHalt]
  have hinit_ex : RegExecV rS pS 0 (φ₀ : V) ⟪(pcLoop : V), searchStateV φ₀ 0⟫ := by
    have hb := incNProg_execV (R := rS) (j := 1) φ₀ (by omega) (0 : V)
    rw [regGet_zero_regs, zero_add] at hb
    have hl := installedAt_execV (inst_search_init ast φ₀) hb
    have he0 : entryAt 0 pcLoop bInit = 0 := by unfold entryAt; split_ifs <;> omega
    have hs0 : searchStateV φ₀ (0 : V) = regSet 1 (φ₀ : V) 0 := by
      dsimp only [searchStateV]; simp [regSet, pi₁_zero, pi₂_zero]
    rw [he0, Nat.cast_zero, pair_zero_zero, ← hs0] at hl
    exact hl
  have hent_iter := searchASTProg_entry_iter ast φ₀
  have hpS_chk : pS[pcChk]? = some (mkDec 3 (pcChk + 1) (pcChk + 2)) :=
    searchASTProg_tail_get ast φ₀ 0
  have hpS_inc : pS[pcChk + 1]? = some (mkInc 0 pcLoop) :=
    searchASTProg_tail_get ast φ₀ 1
  have hloop : ∀ k : V, D < k ∨
      ∃ t : V, k ≤ t ∧ regRunCfgV rS pS 0 t = ⟪(pcLoop : V), searchStateV φ₀ k⟫ := by
    intro k
    sig1_ind k
    case zero => exact Or.inr ⟨(φ₀ : V), Arithmetic.zero_le _, hinit_ex.1⟩
    case succ k ih =>
      by_cases hk : k < D
      · right
        rcases ih with hgt | ⟨t, hkt, hrun⟩
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · obtain ⟨ui, hbi⟩ := searchIterProg_execV ast φ₀ k
          rw [hnone k hk] at hbi
          have hs3 : regSet 3 0 (searchStateV φ₀ k) = searchStateV φ₀ k := by
            rw [show (0 : V) = regGet 3 (searchStateV φ₀ k) by
              dsimp only [searchStateV]
              rw [regGet_regSet_ne (by decide), regGet_regSet_ne (by decide), regGet_zero_regs],
              regSet_self_eq]
          rw [hs3] at hbi
          have hli := installedAt_execV (inst_search_iter ast φ₀) hbi
          dsimp only [searchASTProg] at hli
          rw [hent_iter] at hli
          have hs_chk : RegExecV rS pS ⟪(pcChk : V), searchStateV φ₀ k⟫ 1
              ⟪((pcChk + 1 : Nat) : V), searchStateV φ₀ k⟫ := by
            apply RegExecV.step
            rw [regStepOptV_lookup_nat, hpS_chk]
            have hz3 : regGet 3 (searchStateV φ₀ k) = 0 := by
              dsimp only [searchStateV]
              rw [regGet_regSet_ne (by decide), regGet_regSet_ne (by decide), regGet_zero_regs]
            have hf : instrHalts rS (2 * 3 + 2) = false := instrHalts_mkDec (by omega : 3 < rS)
            simp only [mkDec] at *; simp [execInstrOptV, hf, hz3]
          have hs_inc : RegExecV rS pS ⟪((pcChk + 1 : Nat) : V), searchStateV φ₀ k⟫ 1
              ⟪(pcLoop : V), searchStateV φ₀ (k + 1)⟫ := by
            apply RegExecV.step
            rw [regStepOptV_lookup_nat, hpS_inc]
            have hupd : regSet 0 (regGet 0 (searchStateV φ₀ k) + 1) (searchStateV φ₀ k) =
                searchStateV φ₀ (k + 1) := by
              dsimp only [searchStateV]
              rw [regGet_regSet_ne (by decide), regGet_regSet_self,
                regSet_comm (by decide : 0 ≠ 1), regSet_overwrite]
            have hf : instrHalts rS (2 * 0 + 1) = false := instrHalts_mkInc (by omega : 0 < rS)
            simp only [mkInc] at *; simp [execInstrOptV, hf, hupd]
          have hstep := hli.trans (hs_chk.trans hs_inc)
          refine ⟨t + (ui + (1 + 1)), ?_, ?_⟩
          · calc k + 1 ≤ t + 1 := add_le_add hkt (le_refl 1)
              _ ≤ t + (ui + (1 + 1)) := add_le_add (le_refl t) (by
                calc (1 : V) ≤ 1 + 1 := le_self_add
                  _ ≤ ui + (1 + 1) := le_add_self)
          · rw [regRunCfgV_add, hrun, hstep.1]
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  rcases hloop D with hgt | ⟨t, hDt, hrun⟩
  · exact False.elim (Arithmetic.lt_irrefl D hgt)
  · refine ⟨t, hDt, regExecV_of_run_active hrun ?_⟩
    have hinst := inst_search_iter ast φ₀
    dsimp only [searchASTProg] at hinst
    have hiter_pos := searchIterProg_len_pos ast
    have hget0 : pS[pcLoop]? = (bIter[0]?).map (retargetInstr bIter.length pcLoop pcChk) := by
      have h0 := hinst.2.2 0 hiter_pos
      rw [Nat.add_zero] at h0
      exact h0
    rw [List.getElem?_eq_getElem hiter_pos] at hget0
    rw [regStepOptV_lookup_nat, hget0, Option.map_some]
    obtain ⟨h1, h2, _, _⟩ := wf_searchIter ast (bIter[0]) (List.getElem_mem hiter_pos)
    have hf : instrHalts ((compileASTBlock ast 2 3 7).1 + 7) bIter[0].1 = false :=
      (instrHalts_eq_false_iff _ _).mpr ⟨h1, h2⟩
    dsimp only [retargetInstr, execInstrOptV]
    split_ifs with hh
    · exact False.elim (Bool.false_ne_true (hf.symm.trans hh))
    all_goals simp

/-- If `D` is the least witness in `V` with `ast(⟪D, φ₀⟫) ≠ 0`, `searchASTProg ast φ₀` halts at a
unique step `s ≥ D`. -/
theorem searchASTProg_halts_of_leastV (ast : PrimrecAST) (φ₀ : Nat) (D : V)
    (hD : (toBlueprint_construction ast V).result ![] ⟪D, (φ₀ : V)⟫ ≠ 0)
    (hmin : ∀ q < D, (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫ = 0) :
    ∃ s : V, D ≤ s ∧ RegHaltsInV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 s := by
  obtain ⟨t, hDt, hex0⟩ := searchASTProg_loopV ast φ₀ D hmin
  dsimp only [searchASTProg] at hex0 ⊢
  let rS := (compileASTBlock ast 2 3 7).1 + 7
  let bInit := incNProg φ₀ 1
  let bIter := searchIterProg ast
  let pcLoop := bInit.length
  let pcChk := pcLoop + bIter.length
  let pS := bInit ++ retargetProg pcLoop pcChk bIter ++
    [mkDec 3 (pcChk + 1) (pcChk + 2), mkInc 0 pcLoop, mkHalt]
  obtain ⟨ui, hbi⟩ := searchIterProg_execV ast φ₀ D
  have hent_iter := searchASTProg_entry_iter ast φ₀
  have hli := installedAt_execV (inst_search_iter ast φ₀) hbi
  dsimp only [searchASTProg] at hli
  rw [hent_iter] at hli
  have hpS_chk : pS[pcChk]? = some (mkDec 3 (pcChk + 1) (pcChk + 2)) :=
    searchASTProg_tail_get ast φ₀ 0
  have hpS_halt : pS[pcChk + 2]? = some mkHalt :=
    searchASTProg_tail_get ast φ₀ 2
  let rChk := regSet 3 ((toBlueprint_construction ast V).result ![] ⟪D, (φ₀ : V)⟫) (searchStateV φ₀ D)
  have hs_chk : RegExecV rS pS ⟪(pcChk : V), rChk⟫ 1
      ⟪((pcChk + 2 : Nat) : V), regSet 3 (regGet 3 rChk - 1) rChk⟫ := by
    apply RegExecV.step
    rw [regStepOptV_lookup_nat, hpS_chk]
    have hnz : regGet 3 rChk ≠ 0 := by dsimp only [rChk]; rw [regGet_regSet_self]; exact hD
    have hf : instrHalts rS (2 * 3 + 2) = false := instrHalts_mkDec (by omega : 3 < rS)
    simp only [mkDec] at *; simp [execInstrOptV, hf, hnz]
  have hhalt : regStepOptV rS pS ⟪((pcChk + 2 : Nat) : V), regSet 3 (regGet 3 rChk - 1) rChk⟫ = 0 := by
    rw [regStepOptV_lookup_nat, hpS_halt]
    simp [mkHalt, execInstrOptV, instrHalts]
  have hfull := hex0.trans (hli.trans hs_chk)
  refine ⟨t + (ui + 1), hDt.trans le_self_add, RegHaltsInV.of_exec hfull hhalt⟩

/-- Conversely, if `searchASTProg ast φ₀` reaches a halting state by step `s`, some witness `d ≤ s`
has `ast(⟪d, φ₀⟫) ≠ 0`. -/
theorem searchASTProg_witness_of_stepZeroV (ast : PrimrecAST) (φ₀ : Nat) (s : V)
    (h0 : regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2
      (regRunCfgV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 s) = 0) :
    ∃ d ≤ s, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0 := by
  by_contra hall
  have hlt : ∀ q < s + 1, (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫ = 0 :=
    fun q hq => Classical.byContradiction fun hne => hall ⟨q, lt_succ_iff_le.mp hq, hne⟩
  obtain ⟨t, hst, hex⟩ := searchASTProg_loopV ast φ₀ (s + 1) hlt
  exact hex.2 s (lt_of_lt_of_le (lt_add_one s) hst) h0

private noncomputable def setupStV (n k : V) : V := regSet 0 (n - k) (regSet 1 k (regSet 2 k ⟪n, 0⟫))
private instance setupStV_definable (n : V) : 𝚺ᴬ₁-Function₁[V] (setupStV n) := by unfold setupStV; fast_s1

/-- Step-bounded execution specification of `setupSlowProg` copying `n` into `R₁` and `R₂` in `≤ 3n + 1` steps. -/
theorem setupSlowProg_execV {R : Nat} (hR : 3 ≤ R) (n : V) :
    ∃ u : V, u ≤ 3 * n + 1 ∧
      BlockExecV R setupSlowProg ⟪n, 0⟫ u (regSet 0 0 (regSet 1 n (regSet 2 n ⟪n, 0⟫))) := by
  let st : V → V := fun k => regSet 0 (n - k) (regSet 1 k (regSet 2 k ⟪n, 0⟫))
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := setupStV_definable n
  obtain ⟨u, _, hu, hex⟩ := whilePos_loop_bounded_execV (R := R) (j := 0)
    (B := seqProg (incProg 1) (incProg 2)) (by omega) st n 2
    (fun k hk => ⟨by dsimp only [st]; rw [regGet_regSet_self]; exact ne_of_gt (tsub_pos_of_lt hk), by
      dsimp only [st]
      rw [regGet_regSet_self, regSet_overwrite, Arithmetic.sub_sub]
      let rk := regSet 0 (n - (k + 1)) (regSet 1 k (regSet 2 k ⟪n, 0⟫))
      have h1 := incProg_execV (R := R) (j := 1) (by omega) rk
      have h2 := incProg_execV (R := R) (j := 2) (by omega) (regSet 1 (regGet 1 rk + 1) rk)
      have h12 := seqProg_execV (wf_inc (by omega)) h1 h2
      have hg1_rk : regGet 1 rk = k := by
        dsimp only [rk]; rw [regGet_regSet_ne (by decide), regGet_regSet_self]
      have hg2_rk1 : regGet 2 (regSet 1 (regGet 1 rk + 1) rk) = k := by
        dsimp only [rk]; rw [regGet_regSet_ne (by decide), regGet_regSet_ne (by decide),
          regGet_regSet_ne (by decide), regGet_regSet_self]
      have heq : regSet 2 (regGet 2 (regSet 1 (regGet 1 rk + 1) rk) + 1)
          (regSet 1 (regGet 1 rk + 1) rk) =
          regSet 0 (n - (k + 1)) (regSet 1 (k + 1) (regSet 2 (k + 1) ⟪n, 0⟫)) := by
        rw [hg2_rk1, hg1_rk]; regset_norm
      exact ⟨1 + 1, by norm_num, heq ▸ h12⟩⟩)
    (by dsimp only [st]; simp)
  have hs0 : st 0 = ⟪n, 0⟫ := by
    dsimp only [st]; simp [regSet, pi₁_zero, pi₂_zero]
  have hsn : st n = regSet 0 0 (regSet 1 n (regSet 2 n ⟪n, 0⟫)) := by dsimp only [st]; simp
  rw [hs0, hsn] at hex
  exact ⟨u, by calc u ≤ n * (1 + 2) + 1 := hu
    _ = 3 * n + 1 := by oring, hex⟩

private noncomputable def delayStV (B E r2 k : V) : V :=
  regSet 9 0 (regSet 8 0 (regSet 7 0 (regSet 6 (power B k) (regSet 5 (E - k) r2))))
private instance delayStV_definable (B E r2 : V) : 𝚺ᴬ₁-Function₁[V] (delayStV B E r2) := by unfold delayStV; fast_s1

/-- Execution specification of `delayProg`: runs for strictly more than `(n + 2) ^ (s + 3)` steps before exiting. -/
theorem delayProg_execV {R : Nat} (hR : 10 ≤ R) (regs : V)
    (hz : ∀ i, 4 ≤ i → i < 10 → regGet i regs = 0) :
    let n := regGet 1 regs
    let s := regGet 3 regs
    ∃ u regs', power (n + 2) (s + 3) ≤ u ∧
      u ≤ 36 * (s + 3) * power (n + 2) (s + 4) ∧
      BlockExecV R delayProg regs u regs' := by
  let n := regGet 1 regs
  let s := regGet 3 regs
  let B := n + 2
  let E := s + 3
  let P := power B E
  obtain ⟨uc1, huc1, hc1⟩ := copyProg_bounded_execV (R := R) (s := 1) (d := 4) (t := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) regs
  rw [hz 4 (by decide) (by decide), hz 7 (by decide) (by decide)] at huc1
  have hi1 := incNProg_execV (R := R) (j := 4) 2 (by omega) (regSet 7 0 (regSet 4 n regs))
  rw [regGet_regSet_ne (by decide), regGet_regSet_self] at hi1
  have hph1 := seqProg_execV (wf_copy (by omega) (by omega) (by omega)) hc1 hi1
  let r1 := regSet 4 B (regSet 7 0 (regSet 4 n regs))
  obtain ⟨uc2, huc2, hc2⟩ := copyProg_bounded_execV (R := R) (s := 3) (d := 5) (t := 7)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) r1
  have hg3_r1 : regGet 3 r1 = s := by regget_norm
  have hg5_r1 : regGet 5 r1 = 0 := by regget_norm; exact hz 5 (by decide) (by decide)
  have hg7_r1 : regGet 7 r1 = 0 := by regget_norm
  rw [hg3_r1, hg5_r1, hg7_r1] at huc2
  rw [hg3_r1] at hc2
  have hi2 := incNProg_execV (R := R) (j := 5) 3 (by omega) (regSet 7 0 (regSet 5 s r1))
  rw [regGet_regSet_ne (by decide), regGet_regSet_self] at hi2
  have hph2 := seqProg_execV (wf_copy (by omega) (by omega) (by omega)) hc2 hi2
  let r2 := regSet 5 E (regSet 7 0 (regSet 5 s r1))
  have hi3 := incProg_execV (R := R) (j := 6) (by omega) r2
  have hg6_r2 : regGet 6 r2 = 0 := by regget_norm; exact hz 6 (by decide) (by decide)
  rw [hg6_r2, zero_add] at hi3
  let r3 := regSet 6 1 r2
  let st : V → V := fun k => regSet 9 0 (regSet 8 0 (regSet 7 0 (regSet 6 (power B k) (regSet 5 (E - k) r2))))
  have hst_def : 𝚺ᴬ₁-Function₁[V] st := delayStV_definable B E r2
  have hB1 : (1 : V) ≤ B := by
    dsimp only [B]; calc (1 : V) ≤ 2 := by norm_num
      _ ≤ n + 2 := le_add_self
  have hB2 : (2 : V) ≤ B := le_add_self
  have hE1 : (1 : V) ≤ E := by
    dsimp only [E]; calc (1 : V) ≤ 3 := by norm_num
      _ ≤ s + 3 := le_add_self
  have hP1 : (1 : V) ≤ P := one_le_power hB1 E
  let stepBnd := P * (5 * B + 12) + 8
  obtain ⟨upow, _, hupow, hpow⟩ := whilePos_loop_bounded_execV (R := R) (j := 5)
    (B := seqProg (mulProg 6 4 8 7 9) (seqProg (clearProg 6) (moveAdd 8 6)))
    (by omega) st E stepBnd
    (fun k hk => ⟨by regget_norm; exact ne_of_gt (tsub_pos_of_lt hk), by
      have hg5_st : regGet 5 (st k) = E - k := by regget_norm
      rw [hg5_st, Arithmetic.sub_sub]
      let rk := regSet 5 (E - (k + 1)) (st k)
      obtain ⟨um, hum, hm⟩ := mulProg_bounded_execV (R := R) (ra := 6) (rb := 4) (rd := 8) (cnt := 7) (tmp := 9)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) rk
      have hg6_rk : regGet 6 rk = power B k := by regget_norm
      have hg4_rk : regGet 4 rk = B := by regget_norm
      have hg7_rk : regGet 7 rk = 0 := by regget_norm
      have hg8_rk : regGet 8 rk = 0 := by regget_norm
      have hg9_rk : regGet 9 rk = 0 := by regget_norm
      rw [hg6_rk, hg4_rk, hg7_rk, hg8_rk, hg9_rk] at hum
      rw [hg6_rk, hg4_rk] at hm
      let rm := regSet 9 0 (regSet 7 0 (regSet 8 (power B k * B) rk))
      have hclr6 := clearProg_execV (R := R) (j := 6) (by omega) rm
      have hg6_rm : regGet 6 rm = power B k := by regget_norm
      rw [hg6_rm] at hclr6
      obtain ⟨umv, humv, hmv⟩ := moveAdd_execV (R := R) (s := 8) (d := 6) (by omega) (by omega) (by decide)
        (regSet 6 0 rm)
      have hg8_rm0 : regGet 8 (regSet 6 0 rm) = power B (k + 1) := by regget_norm; rw [← power_succ]
      have hg6_rm0 : regGet 6 (regSet 6 0 rm) = 0 := regGet_regSet_self _ _ _
      rw [hg8_rm0] at humv
      rw [hg8_rm0, hg6_rm0, zero_add] at hmv
      have hbody := seqProg_execV (wf_mul (by omega) (by omega) (by omega) (by omega) (by omega)) hm
        (seqProg_execV (wf_clear (by omega)) hclr6 hmv)
      have heq : regSet 8 0 (regSet 6 (power B (k + 1)) (regSet 6 0 rm)) = st (k + 1) := by regset_norm
      have hkP : power B k ≤ P := power_exp_mono hB1 (le_of_lt hk)
      have hk1P : power B (k + 1) ≤ P := power_exp_mono hB1 (lt_iff_succ_le.mp hk)
      have htb : um + ((power B k + 1) + umv) ≤ stepBnd := by
        calc um + ((power B k + 1) + umv)
            ≤ (0 + 0 + 0 + 5 * power B k + power B k * (5 * B + 4) + 6) +
                ((P + 1) + (2 * P + 1)) :=
              add_le_add hum (add_le_add (add_le_add hkP (le_refl 1))
                ((add_le_add (Arithmetic.mul_le_mul_left hk1P) (le_refl 1)).trans' humv))
          _ = power B k * (5 * B + 9) + 3 * P + 8 := by oring
          _ ≤ P * (5 * B + 9) + 3 * P + 8 :=
              add_le_add (add_le_add (Arithmetic.mul_le_mul_right hkP) (le_refl _)) (le_refl _)
          _ = stepBnd := by dsimp only [stepBnd]; oring
      rw [heq] at hbody
      exact ⟨_, htb, hbody⟩⟩)
    (by regget_norm; exact tsub_self _)
  have hs0 : st 0 = r3 := by
    have h8 : regSet 8 0 r3 = r3 := by
      have h8' := regSet_self_eq 8 r3
      rwa [show regGet 8 r3 = 0 from by regget_norm; exact hz 8 (by decide) (by decide)] at h8'
    have h9 : regSet 9 0 r3 = r3 := by
      have h9' := regSet_self_eq 9 r3
      rwa [show regGet 9 r3 = 0 from by regget_norm; exact hz 9 (by decide) (by decide)] at h9'
    rw [show r3 = regSet 9 0 (regSet 8 0 r3) from by rw [h8, h9]]
    dsimp only [st]; simp only [tsub_zero, power_zero]; regset_norm
  rw [hs0] at hpow
  have hcnt := clearProg_execV (R := R) (j := 6) (by omega) (st E)
  have hg6_stE : regGet 6 (st E) = P := by regget_norm
  rw [hg6_stE] at hcnt
  have hfull := seqProg_execV (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_incN 2 (by omega))) hph1
    (seqProg_execV (wf_seq (wf_copy (by omega) (by omega) (by omega)) (wf_incN 3 (by omega))) hph2
      (seqProg_execV (wf_inc (by omega)) hi3
        (seqProg_execV (wf_whilePos (by omega)
          (wf_seq (wf_mul (by omega) (by omega) (by omega) (by omega) (by omega))
            (wf_seq (wf_clear (by omega)) (wf_moveAdd (by omega) (by omega)))))
          hpow hcnt)))
  refine ⟨_, _, (le_self_add.trans le_add_self).trans le_add_self |>.trans le_add_self |>.trans le_add_self, ?_, hfull⟩
  · have hPB : P * B = power (n + 2) (s + 4) := by rw [show s + 4 = E + 1 by dsimp only [E]; oring, power_succ]
    have h1_PB : (1 : V) ≤ P * B := (_root_.mul_le_mul hP1 hB1 (Arithmetic.zero_le _) (Arithmetic.zero_le _)).trans_eq' (by oring)
    have hEPB : (1 : V) ≤ E * (P * B) := (_root_.mul_le_mul hE1 h1_PB (Arithmetic.zero_le _) (Arithmetic.zero_le _)).trans_eq' (by oring)
    have hnB : 5 * n + 6 ≤ 8 * B := by
      dsimp only [B]
      exact (add_le_add (le_refl (5 * n)) ((by norm_num : (6 : V) ≤ 16).trans (le_add_self : (16 : V) ≤ 3 * n + 16))).trans_eq (by oring)
    have hB_EPB : B ≤ E * (P * B) :=
      (_root_.mul_le_mul hE1 (Arithmetic.mul_le_mul_right hP1) (Arithmetic.zero_le _) (Arithmetic.zero_le _)).trans_eq' (by oring)
    have hb1 : uc1 + (2 : Nat) ≤ 8 * (E * (P * B)) :=
      ((add_le_add huc1 (by norm_num : ((2 : Nat) : V) ≤ 2)).trans_eq (by oring)).trans (hnB.trans (Arithmetic.mul_le_mul_left hB_EPB))
    have hsE : 5 * s + 7 ≤ 8 * E := by
      dsimp only [E]
      exact (add_le_add (le_refl (5 * s)) ((by norm_num : (7 : V) ≤ 24).trans (le_add_self : (24 : V) ≤ 3 * s + 24))).trans_eq (by oring)
    have hb2 : uc2 + (3 : Nat) ≤ 8 * (E * (P * B)) :=
      ((add_le_add huc2 (by norm_num : ((3 : Nat) : V) ≤ 3)).trans_eq (by oring)).trans
        (hsE.trans ((by oring : 8 * E = 8 * (E * 1)).trans_le (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left h1_PB))))
    have h12 : 12 * P ≤ 6 * (P * B) :=
      (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left hB2)).trans_eq' (by oring)
    have h9 : (9 : V) ≤ 5 * (P * B) :=
      (by norm_num : (9 : V) ≤ 5 * (1 * 2)).trans
        (Arithmetic.mul_le_mul_left (_root_.mul_le_mul hP1 hB2 (Arithmetic.zero_le _) (Arithmetic.zero_le _)))
    have hb_step : 1 + stepBnd ≤ 16 * (P * B) := by
      dsimp only [stepBnd]
      exact (by oring : 1 + (P * (5 * B + 12) + 8) = 5 * (P * B) + 12 * P + 9).trans_le
        ((add_le_add (add_le_add (le_refl (5 * (P * B))) h12) h9).trans_eq (by oring))
    have hb_pow : upow ≤ 17 * (E * (P * B)) :=
      hupow.trans ((add_le_add (Arithmetic.mul_le_mul_left hb_step) hEPB).trans_eq (by oring))
    have hP_EPB : P ≤ E * (P * B) :=
      (_root_.mul_le_mul hE1 (Arithmetic.mul_le_mul_left hB1) (Arithmetic.zero_le _) (Arithmetic.zero_le _)).trans_eq' (by oring)
    have hb_cnt : P + 1 ≤ 2 * (E * (P * B)) := (add_le_add hP_EPB hEPB).trans_eq (by oring)
    rw [← hPB]
    exact (add_le_add hb1 (add_le_add hb2 (add_le_add hEPB (add_le_add hb_pow hb_cnt)))).trans_eq (by oring)

end SearchAndDelayExecV

/-! ### Fuel-Metered Embedding and `slowDelayRegProg` -/

/-- Relocate PC `q` of the simulated search program into its 3-instruction metered slot `off + 3 * q`, or `pcDelay` on halt. -/
def slotTgt (len off pcDelay q : Nat) : Nat :=
  if q < len then off + 3 * q else pcDelay

/-- Wrap one instruction of `pS` into a 3-instruction fuel-metered slot decrementing `R₂` (`r_fuel`) and counting steps in `R₃`. -/
def meterSlot (rS len off pcDelay pcHalt k : Nat) (ins : RawRegInstr) : RawRegProg :=
  let (op, (na, nb)) := ins
  if instrHalts rS op then
    [mkDec 0 pcDelay pcDelay, mkHalt, mkHalt]
  else
    let sl := off + 3 * k
    [mkDec 2 pcHalt (sl + 1), mkInc 3 (sl + 2),
      (op + 20, (slotTgt len off pcDelay na, slotTgt len off pcDelay nb))]

/-- Recursively compile a list of search instructions into 3-instruction fuel-metered slots. -/
def meterProgAux (rS len off pcDelay pcHalt : Nat) : Nat → RawRegProg → RawRegProg
  | _, [] => []
  | k, ins :: rest =>
    meterSlot rS len off pcDelay pcHalt k ins ++
      meterProgAux rS len off pcDelay pcHalt (k + 1) rest

/-- Top-level fuel-metering compiler transforming `pS` into `3 * pS.length` metered instructions. -/
def meterProg (rS off pcDelay pcHalt : Nat) (pS : RawRegProg) : RawRegProg :=
  meterProgAux rS pS.length off pcDelay pcHalt 0 pS

/-- Every metered instruction slot has exact length `3`. -/
@[simp] theorem meterSlot_length (rS len off pcDelay pcHalt k : Nat) (ins : RawRegInstr) :
    (meterSlot rS len off pcDelay pcHalt k ins).length = 3 := by
  rcases ins with ⟨op, na, nb⟩; unfold meterSlot; dsimp only; split_ifs <;> rfl

/-- `meterProgAux` has exact length `3 * ps.length`. -/
@[simp] theorem meterProgAux_length (rS len off pcDelay pcHalt : Nat) (k₀ : Nat) (ps : RawRegProg) :
    (meterProgAux rS len off pcDelay pcHalt k₀ ps).length = 3 * ps.length := by
  induction ps generalizing k₀ with
  | nil => rfl
  | cons _ rest ih =>
    simp only [meterProgAux, List.length_append, meterSlot_length, ih (k₀ + 1), List.length_cons]
    omega

/-- `meterProg` has exact length `3 * pS.length`. -/
@[simp] theorem meterProg_length (rS off pcDelay pcHalt : Nat) (pS : RawRegProg) :
    (meterProg rS off pcDelay pcHalt pS).length = 3 * pS.length :=
  meterProgAux_length rS pS.length off pcDelay pcHalt 0 pS

private theorem meterProgAux_get (rS len off pcDelay pcHalt : Nat)
    (k₀ : Nat) (ps : RawRegProg) (j : Nat) (hj : j < ps.length) (r : Nat) (hr : r < 3) :
    GetElem?.getElem? (meterProgAux rS len off pcDelay pcHalt k₀ ps) (3 * j + r) =
      GetElem?.getElem? (meterSlot rS len off pcDelay pcHalt (k₀ + j) ps[j]) r := by
  induction ps generalizing k₀ j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons ins rest ih =>
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, meterProgAux]
      rw [List.getElem?_append_left (by rw [meterSlot_length]; exact hr)]
      rfl
    | succ j =>
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      rw [show 3 * (j + 1) + r = 3 + (3 * j + r) by omega]
      simp only [meterProgAux]
      rw [List.getElem?_append_right (by rw [meterSlot_length]; omega), meterSlot_length,
        Nat.add_sub_cancel_left, ih (k₀ + 1) j hj', Nat.add_right_comm]
      rfl

/-- Fuel-metered proof-search + exponential-delay Minsky register machine:
runs `searchASTProg ast φ₀` for at most `n = |x|` simulated register steps;
if `searchASTProg` halts at step `s ≤ n`, computes `(n + 2) ^ (s + 3)` and counts down to `0`
before halting; otherwise halts immediately upon exhausting `n` steps of fuel. -/
def slowDelayRegProg (ast : PrimrecAST) (φ₀ : Nat) : Nat × RawRegProg :=
  let (rS, pS) := searchASTProg ast φ₀
  let rTot := rS + 10
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + delayProg.length
  (rTot, setupSlowProg ++ meterProg rS off pcDelay pcHalt pS ++
    retargetProg pcDelay pcHalt delayProg ++ [mkHalt])

/-- Compiled `BinaryMachine.Program` for `slowDelayRegProg ast φ₀` always outputting `false` (`1`). -/
def slowDelayProgram (ast : PrimrecAST) (φ₀ : Nat) : PNP.BinaryMachine.Program :=
  let (r, p) := slowDelayRegProg ast φ₀
  compileUnboundedProg r p false

/-- Numerical Gödel code of `slowDelayProgram ast φ₀` for `PNP.ArithmeticEvaluator.evaluate`. -/
def slowDelayCode (ast : PrimrecAST) (φ₀ : Nat) : Nat :=
  Encodable.encode (slowDelayProgram ast φ₀)

section SlowDelayTheorems

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws

section ISigma1SlowDelay

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Prepend five zero registers onto sub-machine register tuple `sub`. -/
noncomputable def push5Zero (sub : V) : V :=
  ⟪(0 : V), ⟪0, ⟪0, ⟪0, ⟪0, sub⟫⟫⟫⟫⟫

private instance push5Zero_definable : 𝚺ᴬ₁-Function₁[V] (push5Zero (V := V)) := by
  unfold push5Zero; fast_s1

/-- Pack ten host control/delay registers `v0..v9` in front of sub-machine register tuple `sub`. -/
noncomputable def push10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub : V) : V :=
  ⟪v0, ⟪v1, ⟪v2, ⟪v3, ⟪v4, ⟪v5, ⟪v6, ⟪v7, ⟪v8, ⟪v9, sub⟫⟫⟫⟫⟫⟫⟫⟫⟫⟫

private theorem push10_eq_push5Zero (v0 v1 v2 v3 sub : V) :
    push10 v0 v1 v2 v3 0 0 0 0 0 0 sub = ⟪v0, ⟪v1, ⟪v2, ⟪v3, ⟪0, push5Zero sub⟫⟫⟫⟫⟫ := rfl

@[simp] private theorem push10_zeros (v0 v1 v2 : V) :
    push10 v0 v1 v2 (0 : V) 0 0 0 0 0 0 0 = ⟪v0, ⟪v1, ⟪v2, 0⟫⟫⟫ := by
  simp [push10]

@[simp] private theorem regGet_push10_add10 (j : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub : V) :
    regGet (j + 10) (push10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub) = regGet j sub := by
  simp [push10, regGet]

@[simp] private theorem regSet_push10_add10 (j : Nat) (val v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub : V) :
    regSet (j + 10) val (push10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 sub) =
      push10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (regSet j val sub) := by
  simp [push10, regSet]

/-- Internal version of `slotTgt` inside `V`. -/
noncomputable def slotTgtV (len off pcDelay : Nat) (q : V) : V :=
  if q < (len : V) then (off : V) + 3 * q else (pcDelay : V)

/-- `𝚺ᴬ₁` defining formula for `slotTgtV`. -/
def slotTgtDef (len off pcDelay : Nat) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z q. (q < ↑len ∧ z = ↑off + 3 * q) ∨ (¬ q < ↑len ∧ z = ↑pcDelay)”

instance slotTgtV_defined (len off pcDelay : Nat) :
    𝚺ᴬ₁-Function₁[V] (slotTgtV len off pcDelay) via (slotTgtDef len off pcDelay) :=
  .mk fun v => by
    rw [Matrix.fun_eq_vec_two v]
    by_cases hq : v 1 < (len : V) <;>
      simp [slotTgtDef, slotTgtV, hq, numeral_eq_natCast]
instance slotTgtV_definable (len off pcDelay : Nat) :
    𝚺ᴬ₁-Function₁[V] (slotTgtV len off pcDelay) :=
  (slotTgtV_defined len off pcDelay).to_definable

private theorem slotTgtV_natCast (len off pcDelay q : Nat) :
    slotTgtV (V := V) len off pcDelay (q : V) = (slotTgt len off pcDelay q : V) := by
  unfold slotTgtV slotTgt
  by_cases hq : q < len
  · have hqV : (q : V) < (len : V) := by exact_mod_cast hq
    simp [hq, hqV]
  · have hqV : ¬ ((q : V) < (len : V)) := by exact_mod_cast hq
    simp [hq, hqV]

private noncomputable def meterCfgV (len off pcDelay : Nat) (n k c : V) : V :=
  ⟪slotTgtV len off pcDelay (π₁ c), push10 0 n (n - k) k 0 0 0 0 0 0 (π₂ c)⟫
private instance meterCfgV_definable (len off pcDelay : Nat) (n : V) :
    𝚺ᴬ₁-Function₂[V] (meterCfgV len off pcDelay n) := by
  change 𝚺ᴬ₁-Function₂[V] (fun k c =>
    ⟪slotTgtV len off pcDelay (π₁ c), ⟪0, ⟪n, ⟪n - k, ⟪k, ⟪0, push5Zero (π₂ c)⟫⟫⟫⟫⟫⟫)
  fast_s1

private theorem inst_slow_setup (ast : PrimrecAST) (φ₀ : Nat) :
    InstalledAt (slowDelayRegProg ast φ₀).2 0 setupSlowProg.length setupSlowProg :=
  installedAt_zero_of_wf (wf_setupSlow (R := (searchASTProg ast φ₀).1 + 10) (by omega))
    (by dsimp only [slowDelayRegProg]; simp)
    fun _ hk => by
      dsimp only [slowDelayRegProg]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hk]

private theorem inst_slow_delay (ast : PrimrecAST) (φ₀ : Nat) :
    let (_, pS) := searchASTProg ast φ₀
    let pcDelay := setupSlowProg.length + 3 * pS.length
    InstalledAt (slowDelayRegProg ast φ₀).2 pcDelay (pcDelay + delayProg.length) delayProg := by
  dsimp only [slowDelayRegProg]
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  have hlen : (setupSlowProg ++ meterProg rS off pcDelay (pcDelay + delayProg.length) pS).length = pcDelay := by
    simp [pcDelay, off]
  have h := inst_search_iter_aux
    (setupSlowProg ++ meterProg rS off pcDelay (pcDelay + delayProg.length) pS) delayProg [mkHalt]
  rwa [hlen] at h

private theorem slow_meter_get (ast : PrimrecAST) (φ₀ : Nat) {pc : Nat}
    (hpc : pc < (searchASTProg ast φ₀).2.length) {r : Nat} (hr : r < 3) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    let pcHalt := pcDelay + delayProg.length
    GetElem?.getElem? (slowDelayRegProg ast φ₀).2 (off + 3 * pc + r) =
      GetElem?.getElem? (meterSlot rS pS.length off pcDelay pcHalt pc pS[pc]) r := by
  dsimp only [slowDelayRegProg]
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + delayProg.length
  rw [show off + 3 * pc + r = off + (3 * pc + r) by omega,
    List.append_assoc, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right off _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [meterProg]; omega),
    meterProg, meterProgAux_get rS pS.length off pcDelay pcHalt 0 pS pc hpc r hr, Nat.zero_add]

private theorem slow_halt_get (ast : PrimrecAST) (φ₀ : Nat) :
    let pS := (searchASTProg ast φ₀).2
    let pcHalt := setupSlowProg.length + 3 * pS.length + delayProg.length
    (slowDelayRegProg ast φ₀).2[pcHalt]? = some mkHalt := by
  dsimp only [slowDelayRegProg]
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + delayProg.length
  have hlen : (setupSlowProg ++ meterProg rS off pcDelay pcHalt pS ++
      retargetProg pcDelay pcHalt delayProg).length = pcHalt := by
    simp [pcHalt, pcDelay, off]; omega
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  rfl

private theorem meter_stepV (ast : PrimrecAST) (φ₀ : Nat) {n k c : V}
    (hk : k < n)
    (hact : regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 c ≠ 0) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    let rTot := (slowDelayRegProg ast φ₀).1
    let pSlow := (slowDelayRegProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    RegExecV rTot pSlow (meterCfgV pS.length off pcDelay n k c) (1 + (1 + 1))
      (meterCfgV pS.length off pcDelay n (k + 1) (regNextV rS pS c)) := by
  dsimp only
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let rTot := (slowDelayRegProg ast φ₀).1
  let pSlow := (slowDelayRegProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + delayProg.length
  have hrTot : rTot = rS + 10 := rfl
  rcases regStepOptV_pc_cases rS pS c with ⟨pc, hpc, hpc_eq⟩ | h0
  · have hc : c = ⟪(pc : V), π₂ c⟫ := by rw [← hpc_eq, pair_unpair]
    have hluS : regStepOptV rS pS c = execInstrOptV rS pS[pc] (π₂ c) := by
      conv_lhs => rw [hc]
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    rcases hins : pS[pc] with ⟨op, na, nb⟩
    have hf : instrHalts rS op = false := by
      cases hh : instrHalts rS op
      · rfl
      · rw [hluS, hins, execInstrOptV] at hact; simp [hh] at hact
    obtain ⟨hop0, hjS⟩ := (instrHalts_eq_false_iff rS op).mp hf
    have hslot_pc : slotTgtV pS.length off pcDelay (π₁ c) = ((off + 3 * pc : Nat) : V) := by
      rw [hpc_eq, slotTgtV_natCast]; simp [slotTgt, hpc]
    have hg0 : pSlow[off + 3 * pc]? = some (mkDec 2 pcHalt (off + 3 * pc + 1)) := by
      have h := slow_meter_get ast φ₀ hpc (r := 0) (by decide)
      dsimp only at h
      rw [Nat.add_zero, hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, pSlow, hf] using h
    have hg1 : pSlow[off + 3 * pc + 1]? = some (mkInc 3 (off + 3 * pc + 2)) := by
      have h := slow_meter_get ast φ₀ hpc (r := 1) (by decide)
      dsimp only at h
      rw [hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, pSlow, hf] using h
    have hg2 : pSlow[off + 3 * pc + 2]? =
        some (op + 20, (slotTgt pS.length off pcDelay na, slotTgt pS.length off pcDelay nb)) := by
      have h := slow_meter_get ast φ₀ hpc (r := 2) (by decide)
      dsimp only at h
      rw [hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, pSlow, hf] using h
    let regs0 := push10 0 n (n - k) k 0 0 0 0 0 0 (π₂ c)
    let regs1 := push10 0 n (n - (k + 1)) k 0 0 0 0 0 0 (π₂ c)
    let regs2 := push10 0 n (n - (k + 1)) (k + 1) 0 0 0 0 0 0 (π₂ c)
    have hs1 : RegExecV rTot pSlow ⟪((off + 3 * pc : Nat) : V), regs0⟫ 1
        ⟪((off + 3 * pc + 1 : Nat) : V), regs1⟫ := by
      apply RegExecV.step
      rw [regStepOptV_lookup_nat, hg0]
      have hnz2 : regGet 2 regs0 ≠ 0 := by
        dsimp only [regs0, push10]; simp only [regGet, pi₁_pair, pi₂_pair]
        exact ne_of_gt (tsub_pos_of_lt hk)
      have hupd2 : regSet 2 (regGet 2 regs0 - 1) regs0 = regs1 := by
        dsimp only [regs0, regs1, push10]
        simp [regGet, regSet, Arithmetic.sub_sub]
      have hfd : instrHalts rTot (2 * 2 + 2) = false := instrHalts_mkDec (by omega)
      simp only [mkDec] at *; simp [execInstrOptV, hfd, hnz2, hupd2]
    have hs2 : RegExecV rTot pSlow ⟪((off + 3 * pc + 1 : Nat) : V), regs1⟫ 1
        ⟪((off + 3 * pc + 2 : Nat) : V), regs2⟫ := by
      apply RegExecV.step
      rw [regStepOptV_lookup_nat, hg1]
      have hupd3 : regSet 3 (regGet 3 regs1 + 1) regs1 = regs2 := by
        dsimp only [regs1, regs2, push10]; simp [regGet, regSet]
      have hfi : instrHalts rTot (2 * 3 + 1) = false := instrHalts_mkInc (by omega)
      simp only [mkInc] at *; simp [execInstrOptV, hfi, hupd3]
    have hs3 : RegExecV rTot pSlow ⟪((off + 3 * pc + 2 : Nat) : V), regs2⟫ 1
        (meterCfgV pS.length off pcDelay n (k + 1) (regNextV rS pS c)) := by
      apply RegExecV.step
      rw [regStepOptV_lookup_nat, hg2]
      have hf20 : instrHalts rTot (op + 20) = false := by
        rw [instrHalts_eq_false_iff]; omega
      have hdiv20 : (op + 20 - 1) / 2 = (op - 1) / 2 + 10 := by omega
      have hmod20 : (op + 20) % 2 = op % 2 := by omega
      unfold regNextV
      rw [hluS, hins]
      dsimp only [execInstrOptV]
      simp only [hf, hf20, Bool.false_eq_true, ↓reduceIte, hdiv20, hmod20]
      by_cases hm : op % 2 = 1
      · simp [hm, regs2, meterCfgV, slotTgtV_natCast]
      · simp only [hm, ↓reduceIte, regs2, regGet_push10_add10]
        by_cases hz : regGet ((op - 1) / 2) (π₂ c) = 0 <;>
          simp [hz, meterCfgV, slotTgtV_natCast]
    have hcfg0 : meterCfgV pS.length off pcDelay n k c = ⟪((off + 3 * pc : Nat) : V), regs0⟫ := by
      dsimp only [meterCfgV, regs0]; rw [hslot_pc]
    rw [hcfg0]
    exact hs1.trans (hs2.trans hs3)
  · exact absurd h0 hact

private theorem meter_runV (ast : PrimrecAST) (φ₀ : Nat) {n m : V}
    (hmn : m ≤ n)
    (hact : ∀ u < m, regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2
      (regRunCfgV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 u) ≠ 0) :
    let rS := (searchASTProg ast φ₀).1
    let pS := (searchASTProg ast φ₀).2
    let rTot := (slowDelayRegProg ast φ₀).1
    let pSlow := (slowDelayRegProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    regRunCfgV rTot pSlow (meterCfgV pS.length off pcDelay n 0 0) (3 * m) =
      meterCfgV pS.length off pcDelay n m (regRunCfgV rS pS 0 m) := by
  dsimp only
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let rTot := (slowDelayRegProg ast φ₀).1
  let pSlow := (slowDelayRegProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  have hcfg_def : 𝚺ᴬ₁-Function₂[V] (meterCfgV pS.length off pcDelay n) :=
    meterCfgV_definable pS.length off pcDelay n
  have hloop : ∀ k : V, m < k ∨
      regRunCfgV rTot pSlow (meterCfgV pS.length off pcDelay n 0 0) (3 * k) =
        meterCfgV pS.length off pcDelay n k (regRunCfgV rS pS 0 k) := by
    intro k
    sig1_ind k
    case zero => exact Or.inr (by simp)
    case succ k ih =>
      by_cases hk : k < m
      · right
        rcases ih with hgt | hrun
        · exact False.elim ((not_lt_of_ge (le_of_lt hk)) hgt)
        · have hst := meter_stepV ast φ₀ (lt_of_lt_of_le hk hmn) (hact k hk)
          dsimp only at hst
          rw [show 3 * (k + 1) = 3 * k + (1 + (1 + 1)) by oring,
            regRunCfgV_add, hrun, hst.1, regRunCfgV_succ]
      · exact Or.inl (lt_succ_iff_le.mpr (le_of_not_gt hk))
  rcases hloop m with hgt | hrun
  · exact False.elim (Arithmetic.lt_irrefl m hgt)
  · exact hrun

private theorem slow_init_to_meterV (ast : PrimrecAST) (φ₀ : Nat) (n : V) :
    let pS := (searchASTProg ast φ₀).2
    let rTot := (slowDelayRegProg ast φ₀).1
    let pSlow := (slowDelayRegProg ast φ₀).2
    let off := setupSlowProg.length
    let pcDelay := off + 3 * pS.length
    ∃ u_set : V, u_set ≤ 3 * n + 1 ∧
      RegExecV rTot pSlow (initCfgV rTot n) u_set (meterCfgV pS.length off pcDelay n 0 0) := by
  dsimp only
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let rTot := (slowDelayRegProg ast φ₀).1
  let pSlow := (slowDelayRegProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  have hrTot : rTot = rS + 10 := rfl
  have hpS_pos : 0 < pS.length := by dsimp only [pS, searchASTProg]; simp
  obtain ⟨u_set, hu_set, hset_b⟩ := setupSlowProg_execV (R := rTot) (by omega) n
  have hset := installedAt_execV (inst_slow_setup ast φ₀) hset_b
  have hent_set : entryAt 0 off setupSlowProg = 0 := by
    unfold entryAt; dsimp only [off, setupSlowProg]; simp
  have hinit_eq : initCfgV rTot n = ⟪0, ⟪n, 0⟫⟫ := by
    have h0 : rTot ≠ 0 := by omega
    simp [initCfgV, initRegsV, h0]
  have hm0 : meterCfgV pS.length off pcDelay n 0 0 =
      ⟪(off : V), regSet 0 0 (regSet 1 n (regSet 2 n ⟪n, 0⟫))⟫ := by
    have hpc0 : slotTgtV (V := V) pS.length off pcDelay (π₁ (0 : V)) = (off : V) := by
      rw [pi₁_zero, show (0 : V) = ((0 : Nat) : V) from rfl, slotTgtV_natCast]
      simp [slotTgt, hpS_pos]
    dsimp only [meterCfgV]
    rw [hpc0, pi₂_zero, tsub_zero, push10_zeros]
    simp [regSet, pi₁_zero, pi₂_zero]
  rw [hent_set, Nat.cast_zero, ← hinit_eq, ← hm0] at hset
  exact ⟨u_set, hu_set, hset⟩

/-- Timeout branch of `slowDelayRegProg`: if `searchASTProg` stays active through `n` steps, halts in `≤ 6n + 3` steps. -/
theorem slowDelayRegProg_timeoutV (ast : PrimrecAST) (φ₀ : Nat) (n : V)
    (hact : ∀ u ≤ n, regStepOptV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2
      (regRunCfgV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 u) ≠ 0) :
    ∃ T_reg : V, T_reg ≤ 6 * n + 2 ∧
      RegHaltsInV (slowDelayRegProg ast φ₀).1 (slowDelayRegProg ast φ₀).2
        (initCfgV (slowDelayRegProg ast φ₀).1 n) T_reg := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let rTot := (slowDelayRegProg ast φ₀).1
  let pSlow := (slowDelayRegProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + delayProg.length
  have hrTot : rTot = rS + 10 := rfl
  obtain ⟨u_set, hu_set, hset⟩ := slow_init_to_meterV ast φ₀ n
  have hrun_m := meter_runV ast φ₀ (le_refl n) (fun u hu => hact u (le_of_lt hu))
  dsimp only at hrun_m
  let cn := regRunCfgV rS pS 0 n
  have hact_n := hact n (le_refl n)
  rcases regStepOptV_pc_cases rS pS cn with ⟨pc, hpc, hpc_eq⟩ | h0
  · have hcn : cn = ⟪(pc : V), π₂ cn⟫ := by rw [← hpc_eq, pair_unpair]
    have hluS : regStepOptV rS pS cn = execInstrOptV rS pS[pc] (π₂ cn) := by
      conv_lhs => rw [hcn]
      rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
    rcases hins : pS[pc] with ⟨op, na, nb⟩
    have hf : instrHalts rS op = false := by
      cases hh : instrHalts rS op
      · rfl
      · rw [hluS, hins, execInstrOptV] at hact_n; simp [hh] at hact_n
    have hslot_pc : slotTgtV pS.length off pcDelay (π₁ cn) = ((off + 3 * pc : Nat) : V) := by
      rw [hpc_eq, slotTgtV_natCast]; simp [slotTgt, hpc]
    have hg0 : pSlow[off + 3 * pc]? = some (mkDec 2 pcHalt (off + 3 * pc + 1)) := by
      have h := slow_meter_get ast φ₀ hpc (r := 0) (by decide)
      dsimp only at h
      rw [Nat.add_zero, hins] at h
      simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, pSlow, hf] using h
    let regsn := push10 0 n 0 n 0 0 0 0 0 0 (π₂ cn)
    have hm_eq : meterCfgV pS.length off pcDelay n n cn = ⟪((off + 3 * pc : Nat) : V), regsn⟫ := by
      dsimp only [meterCfgV, regsn]; rw [hslot_pc, tsub_self]
    rw [hm_eq] at hrun_m
    have hstep_to : regStepOptV rTot pSlow ⟪((off + 3 * pc : Nat) : V), regsn⟫ =
        ⟪(pcHalt : V), regsn⟫ + 1 := by
      rw [regStepOptV_lookup_nat, hg0]
      have hz2 : regGet 2 regsn = 0 := by dsimp only [regsn, push10]; simp [regGet]
      have hfd : instrHalts rTot (2 * 2 + 2) = false := instrHalts_mkDec (by omega)
      simp only [mkDec] at *; simp [execInstrOptV, hfd, hz2]
    have hex_pre := regExecV_of_run_active
      (by rw [regRunCfgV_add, hset.1, hrun_m] :
        regRunCfgV rTot pSlow (initCfgV rTot n) (u_set + 3 * n) = ⟪((off + 3 * pc : Nat) : V), regsn⟫)
      (by rw [hstep_to]; exact add_one_ne_zero_V _)
    have hex_all := hex_pre.trans (RegExecV.step hstep_to)
    have hhalt : regStepOptV rTot pSlow ⟪(pcHalt : V), regsn⟫ = 0 := by
      have hh := slow_halt_get ast φ₀
      dsimp only at hh
      rw [regStepOptV_lookup_nat, hh]
      simp [mkHalt, execInstrOptV, instrHalts]
    refine ⟨(u_set + 3 * n) + 1, ?_, RegHaltsInV.of_exec hex_all hhalt⟩
    calc (u_set + 3 * n) + 1 ≤ ((3 * n + 1) + 3 * n) + 1 :=
          add_le_add (add_le_add hu_set (le_refl _)) (le_refl 1)
      _ = 6 * n + 2 := by oring
  · exact absurd h0 hact_n

/-- Delay branch of `slowDelayRegProg`: if `searchASTProg` halts at `s ≤ n`, runs for `≥ (n + 2) ^ (s + 3)` register steps. -/
theorem slowDelayRegProg_delayV (ast : PrimrecAST) (φ₀ : Nat) {s n : V}
    (hhaltS : RegHaltsInV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 s)
    (hsn : s ≤ n) :
    ∃ T_reg : V, power (n + 2) (s + 3) ≤ T_reg ∧
      T_reg ≤ 42 * (s + 3) * power (n + 2) (s + 4) ∧
      RegHaltsInV (slowDelayRegProg ast φ₀).1 (slowDelayRegProg ast φ₀).2
        (initCfgV (slowDelayRegProg ast φ₀).1 n) T_reg := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let rTot := (slowDelayRegProg ast φ₀).1
  let pSlow := (slowDelayRegProg ast φ₀).2
  let off := setupSlowProg.length
  let pcDelay := off + 3 * pS.length
  let pcHalt := pcDelay + delayProg.length
  have hrTot : rTot = rS + 10 := rfl
  obtain ⟨u_set, hu_set, hset⟩ := slow_init_to_meterV ast φ₀ n
  have hrun_m := meter_runV ast φ₀ hsn hhaltS.2
  dsimp only at hrun_m
  let cs := regRunCfgV rS pS 0 s
  let regsd := push10 0 n (n - s) s 0 0 0 0 0 0 (π₂ cs)
  have hreach_delay : ∃ u_jmp : V, u_jmp ≤ 1 ∧
      regRunCfgV rTot pSlow (initCfgV rTot n) ((u_set + 3 * s) + u_jmp) = ⟪(pcDelay : V), regsd⟫ := by
    by_cases hlt : π₁ cs < (pS.length : V)
    · have hlt' : π₁ cs < ORingStructure.numeral pS.length := by
        simpa [numeral_eq_natCast] using hlt
      obtain ⟨idx, hidx⟩ := lt_numeral_iff.mp hlt'
      let pc := idx.val
      have hpc : pc < pS.length := idx.isLt
      have hpc_eq : π₁ cs = (pc : V) := by simpa [pc, numeral_eq_natCast] using hidx
      have hcs : cs = ⟪(pc : V), π₂ cs⟫ := by rw [← hpc_eq, pair_unpair]
      have hluS : regStepOptV rS pS cs = execInstrOptV rS pS[pc] (π₂ cs) := by
        conv_lhs => rw [hcs]
        rw [regStepOptV_lookup_nat, List.getElem?_eq_getElem hpc]
      rcases hins : pS[pc] with ⟨op, na, nb⟩
      have hht : instrHalts rS op = true := by
        cases hh : instrHalts rS op
        · have h0 := hhaltS.1
          rw [hluS, hins, execInstrOptV] at h0
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at h0
          by_cases hm : op % 2 = 1
          · simp [hm] at h0
          · by_cases hz : regGet ((op - 1) / 2) (π₂ cs) = 0 <;> simp [hm, hz] at h0
        · rfl
      have hslot_pc : slotTgtV pS.length off pcDelay (π₁ cs) = ((off + 3 * pc : Nat) : V) := by
        rw [hpc_eq, slotTgtV_natCast]; simp [slotTgt, hpc]
      have hg0 : pSlow[off + 3 * pc]? = some (mkDec 0 pcDelay pcDelay) := by
        have h := slow_meter_get ast φ₀ hpc (r := 0) (by decide)
        dsimp only at h
        rw [Nat.add_zero, hins] at h
        simpa [meterSlot, rS, pS, off, pcDelay, pcHalt, pSlow, hht] using h
      have hstep_jmp : regStepOptV rTot pSlow ⟪((off + 3 * pc : Nat) : V), regsd⟫ =
          ⟪(pcDelay : V), regsd⟫ + 1 := by
        rw [regStepOptV_lookup_nat, hg0]
        have hz0 : regGet 0 regsd = 0 := by dsimp only [regsd, push10]; simp [regGet]
        have hfd : instrHalts rTot (2 * 0 + 2) = false := instrHalts_mkDec (by omega)
        simp only [mkDec] at *; simp [execInstrOptV, hfd, hz0]
      refine ⟨1, le_refl 1, ?_⟩
      rw [show (u_set + 3 * s) + 1 = u_set + (3 * s + 1) by oring,
        regRunCfgV_add, hset.1, regRunCfgV_succ, hrun_m]
      dsimp only [meterCfgV]
      rw [hslot_pc, regNextV, hstep_jmp]
      simp [regsd]
    · refine ⟨0, Arithmetic.zero_le 1, ?_⟩
      rw [add_zero, regRunCfgV_add, hset.1, hrun_m]
      have hslot_ge : slotTgtV pS.length off pcDelay (π₁ cs) = (pcDelay : V) := by
        dsimp only [slotTgtV]; simp [hlt]
      dsimp only [meterCfgV]
      change ⟪slotTgtV pS.length off pcDelay (π₁ cs), regsd⟫ = ⟪(pcDelay : V), regsd⟫
      rw [hslot_ge]
  obtain ⟨u_jmp, hujmp, hrun_del⟩ := hreach_delay
  have hz_regsd : ∀ i, 4 ≤ i → i < 10 → regGet i regsd = 0 := by
    intro i hi4 hi10
    rcases (show i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [regsd, push10, regGet, pi₁_pair, pi₂_pair]
  obtain ⟨u_del, regs_fin, hdel_lo, hdel_hi, hdel_b⟩ :=
    delayProg_execV (R := rTot) (by omega) regsd hz_regsd
  have hg1_regsd : regGet 1 regsd = n := by dsimp only [regsd, push10]; simp [regGet]
  have hg3_regsd : regGet 3 regsd = s := by dsimp only [regsd, push10]; simp [regGet]
  rw [hg1_regsd, hg3_regsd] at hdel_lo hdel_hi
  have hdel_pos : 0 < delayProg.length := by dsimp only [delayProg]; simp [clearProg]
  have hent_del : entryAt pcDelay pcHalt delayProg = pcDelay := by
    unfold entryAt; split_ifs <;> omega
  have hdel_inst : InstalledAt pSlow pcDelay pcHalt delayProg := by
    simpa [pSlow, pcDelay, pcHalt, off, pS] using inst_slow_delay ast φ₀
  have hdel_ex := installedAt_execV hdel_inst hdel_b
  rw [hent_del] at hdel_ex
  have hact_del : regStepOptV rTot pSlow ⟪(pcDelay : V), regsd⟫ ≠ 0 := by
    have h0 := hdel_ex.2 0 (lt_of_lt_of_le (by norm_num : (0 : V) < 1)
      ((one_le_power (by calc (1 : V) ≤ 2 := by norm_num
        _ ≤ n + 2 := le_add_self) (s + 3)).trans hdel_lo))
    simpa using h0
  have hex_pre := regExecV_of_run_active hrun_del hact_del
  have hex_all := hex_pre.trans hdel_ex
  have hhalt : regStepOptV rTot pSlow ⟪(pcHalt : V), regs_fin⟫ = 0 := by
    have hh := slow_halt_get ast φ₀
    dsimp only at hh
    rw [regStepOptV_lookup_nat, hh]
    simp [mkHalt, execInstrOptV, instrHalts]
  refine ⟨((u_set + 3 * s) + u_jmp) + u_del, le_trans hdel_lo le_add_self, ?_,
    RegHaltsInV.of_exec hex_all hhalt⟩
  let P4 := power (n + 2) (s + 4)
  have hB1 : (1 : V) ≤ n + 2 := by calc (1 : V) ≤ 2 := by norm_num
    _ ≤ n + 2 := le_add_self
  have hnP4 : n + 2 ≤ P4 := by
    calc n + 2 = power (n + 2) 1 := (power_one (n + 2)).symm
      _ ≤ P4 := power_exp_mono hB1 (by calc (1 : V) ≤ 4 := by norm_num
        _ ≤ s + 4 := le_add_self)
  have h1P4 : (1 : V) ≤ P4 := one_le_power hB1 (s + 4)
  have h1 : u_set + 3 * s + u_jmp ≤ 3 * (n + 2) + 3 * (s + 3) :=
    (add_le_add (add_le_add hu_set (le_refl _)) hujmp).trans
      (((by oring : 3 * n + 1 + 3 * s + 1 = 3 * n + 3 * s + 2).trans_le
        (add_le_add (le_refl _) (by norm_num : (2 : V) ≤ 15))).trans_eq (by oring))
  have h2 : 3 * (n + 2) ≤ 3 * (s + 3) * P4 :=
    (Arithmetic.mul_le_mul_left hnP4).trans
      (((by oring : 3 * P4 = 3 * (1 * P4)).trans_le
        (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right ((by norm_num : (1 : V) ≤ 3).trans (le_add_self : (3 : V) ≤ s + 3))))).trans_eq (by oring))
  have h3 : 3 * (s + 3) ≤ 3 * (s + 3) * P4 :=
    (by oring : 3 * (s + 3) = 3 * (s + 3) * 1).trans_le (Arithmetic.mul_le_mul_left h1P4)
  have hpre : (u_set + 3 * s) + u_jmp ≤ 6 * (s + 3) * P4 :=
    h1.trans ((add_le_add h2 h3).trans_eq (by oring))
  exact (add_le_add hpre hdel_hi).trans_eq (by dsimp only [P4]; oring)

/-- Helper specialization of `compileUnboundedProg_evalV` using `regRunCfgV_sum_le` (`S_max = n + T_reg`). -/
theorem compileUnboundedProg_evalV_of_halts {r : Nat} (hr : 0 < r)
    (prog : RawRegProg) (b : Bool) (x : V) {T_reg : V}
    (hhalt : RegHaltsInV r prog (initCfgV r (WordNormalization.length x)) T_reg) :
    let e_phys : V := ((Encodable.encode (compileUnboundedProg r prog b) : Nat) : V)
    ∃ T_total : V, T_reg + 1 ≤ T_total ∧
      T_total ≤ 16 * (T_reg + 1) * (T_reg + 2 * WordNormalization.length x + (r : V) + 4) + 1 ∧
      (∀ t : V, T_total ≤ t →
        PNP.ArithmeticEvaluator.evaluate e_phys x t = if b then 2 else 1) ∧
      (∀ t : V, t < T_total →
        PNP.ArithmeticEvaluator.evaluate e_phys x t = 0) := by
  have hmax : ∀ u ≤ T_reg,
      regSum r (π₂ (regRunCfgV r prog (initCfgV r (WordNormalization.length x)) u)) ≤
        WordNormalization.length x + T_reg := by
    intro u hu
    have h0 : r ≠ 0 := by omega
    have hs := regRunCfgV_sum_le r prog (initCfgV r (WordNormalization.length x)) u
    simpa [initCfgV, h0] using hs.trans (add_le_add (le_refl _) hu)
  obtain ⟨T_total, hlo, hhi, hge, hlt⟩ := compileUnboundedProg_evalV r prog b x hhalt hmax
  refine ⟨T_total, hlo, ?_, hge, hlt⟩
  calc T_total ≤ 16 * (T_reg + 1) * ((WordNormalization.length x + T_reg) +
          WordNormalization.length x + (r : V) + 4) + 1 := hhi
    _ = 16 * (T_reg + 1) * (T_reg + 2 * WordNormalization.length x + (r : V) + 4) + 1 := by oring

/-- In any `𝗜𝚺₁` model `V`, a least witness `d₀` with `ast(⟪d₀, φ₀⟫) ≠ 0` forces `slowDelayCode ast φ₀`
to run for strictly more than `(n + 2) ^ (s + 3)` physical steps on every input `x` of length `n ≥ s`
for a fixed stage `s ≥ d₀`. -/
theorem slowDelay_least_witness_lower_bound (ast : PrimrecAST) (φ₀ : Nat) (d₀ : V)
    (hd₀ : (toBlueprint_construction ast V).result ![] ⟪d₀, (φ₀ : V)⟫ ≠ 0)
    (hmin : ∀ q < d₀, (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫ = 0) :
    ∃ s : V, d₀ ≤ s ∧ ∀ x : V, s ≤ WordNormalization.length x →
      ∀ t : V, t ≤ power (WordNormalization.length x + 2) (s + 3) →
        evaluate ((slowDelayCode ast φ₀ : Nat) : V) x t = 0 := by
  obtain ⟨s, hds, hhaltS⟩ := searchASTProg_halts_of_leastV ast φ₀ d₀ hd₀ hmin
  refine ⟨s, hds, fun x hsn t ht => ?_⟩
  obtain ⟨T_reg, hT_lo, _, hhaltSlow⟩ := slowDelayRegProg_delayV ast φ₀ hhaltS hsn
  have hr_pos : 0 < (slowDelayRegProg ast φ₀).1 := by dsimp only [slowDelayRegProg]; omega
  obtain ⟨T_total, htot_lo, _, _, hlt⟩ :=
    compileUnboundedProg_evalV_of_halts hr_pos (slowDelayRegProg ast φ₀).2 false x hhaltSlow
  exact hlt t (lt_of_le_of_lt (ht.trans hT_lo) (lt_of_lt_of_le (lt_add_one T_reg) htot_lo))

/-- Any model `V ⊧* 𝗜𝚺₁` in which `slowDelayCode ast φ₀` halts within standard polynomial clock
`(c, k)` on all inputs forces the least witness `d₀` (if one exists) to satisfy `d₀ ≤ k`. -/
theorem slowDelay_least_witness_forces_cutoff (ast : PrimrecAST) (φ₀ c k : Nat) (d₀ : V)
    (hd₀ : (toBlueprint_construction ast V).result ![] ⟪d₀, (φ₀ : V)⟫ ≠ 0)
    (hmin : ∀ q < d₀, (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫ = 0)
    (hclock : ∀ x : V, evaluate ((slowDelayCode ast φ₀ : Nat) : V) x
      ((c : V) * power (WordNormalization.length x + 1) (k : V)) ≠ 0) :
    d₀ ≤ (k : V) := by
  obtain ⟨s, hds, hlow⟩ := slowDelay_least_witness_lower_bound ast φ₀ d₀ hd₀ hmin
  by_contra hgt
  have hks : (k : V) + 1 ≤ s + 3 := by
    have h1 : (k : V) < d₀ := lt_of_not_ge hgt
    have h2 : (k : V) + 1 ≤ s := (lt_iff_succ_le.mp (lt_of_lt_of_le h1 hds))
    exact h2.trans le_self_add
  let x := testWord (0 : V) ((c : V) + s)
  have hlen : WordNormalization.length x = (c : V) + s + 1 := by
    simp [x, WordNormalization.length_testWord]
  have hsn : s ≤ WordNormalization.length x := by
    rw [hlen]
    calc s ≤ (c : V) + s := le_add_self
      _ ≤ (c : V) + s + 1 := le_self_add
  have hc_le : (c : V) ≤ WordNormalization.length x + 2 := by
    rw [hlen]
    calc (c : V) ≤ (c : V) + s := le_self_add
      _ ≤ (c : V) + s + 1 := le_self_add
      _ ≤ (c : V) + s + 1 + 2 := le_self_add
  have hclk_le : (c : V) * power (WordNormalization.length x + 1) (k : V) ≤
      power (WordNormalization.length x + 2) (s + 3) := by
    let B := WordNormalization.length x + 2
    have h1B : (1 : V) ≤ B := by
      dsimp only [B]; calc (1 : V) ≤ 2 := by norm_num
        _ ≤ WordNormalization.length x + 2 := le_add_self
    have hnB : WordNormalization.length x + 1 ≤ B := by
      dsimp only [B]; exact add_le_add (le_refl _) (by norm_num)
    calc (c : V) * power (WordNormalization.length x + 1) (k : V)
        ≤ B * power B (k : V) :=
          _root_.mul_le_mul hc_le (power_base_mono hnB (k : V))
            (Arithmetic.zero_le _) (Arithmetic.zero_le _)
      _ = power B ((k : V) + 1) := by rw [power_succ, mul_comm]
      _ ≤ power B (s + 3) := power_exp_mono h1B hks
  exact hclock x (hlow x hsn _ hclk_le)

end ISigma1SlowDelay

section PeanoSlowDelay

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem pos_iff_ne_zero_V (z : V) : 0 < z ↔ z ≠ 0 := by
  constructor
  · exact ne_of_gt
  · intro hz
    rcases zero_or_succ z with rfl | ⟨w, rfl⟩
    · exact absurd rfl hz
    · exact lt_of_le_of_lt (Arithmetic.zero_le w) (lt_add_one w)

private theorem least_ast_witnessV (ast : PrimrecAST) (φ₀ : Nat)
    (hex : ∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0) :
    ∃ D : V, (toBlueprint_construction ast V).result ![] ⟪D, (φ₀ : V)⟫ ≠ 0 ∧
      ∀ q < D, (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫ = 0 := by
  obtain ⟨d, hd⟩ := hex
  have hd_pos : 0 < (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ :=
    (pos_iff_ne_zero_V _).mpr hd
  obtain ⟨D, hD_pos, hD_min⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1
    (P := fun q : V => 0 < (toBlueprint_construction ast V).result ![] ⟪q, (φ₀ : V)⟫)
    (by fast_hp) hd_pos
  refine ⟨D, (pos_iff_ne_zero_V _).mp hD_pos, fun q hq => ?_⟩
  by_contra hne
  exact hD_min q hq ((pos_iff_ne_zero_V _).mpr hne)

/-- In every `Peano` model `V`, `searchASTProg ast φ₀` halts iff some `d : V` has `ast(⟪d, φ₀⟫) ≠ 0`. -/
theorem searchASTProg_halts_iff (ast : PrimrecAST) (φ₀ : Nat) :
    (∃ s : V, RegHaltsInV (searchASTProg ast φ₀).1 (searchASTProg ast φ₀).2 0 s) ↔
      ∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨d, _, hd⟩ := searchASTProg_witness_of_stepZeroV ast φ₀ s hs.1
    exact ⟨d, hd⟩
  · intro hex
    obtain ⟨D, hD, hmin⟩ := least_ast_witnessV ast φ₀ hex
    obtain ⟨s, _, hs⟩ := searchASTProg_halts_of_leastV ast φ₀ D hD hmin
    exact ⟨s, hs⟩

/-- In every `Peano` model `V` where some witness `d` exists, `slowDelayCode ast φ₀` satisfies the
exponential lower bound from a fixed halting stage `s : V` above the least witness. -/
theorem slowDelay_witness_lower_bound (ast : PrimrecAST) (φ₀ : Nat)
    (hex : ∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0) :
    ∃ s : V, (∃ d ≤ s, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0) ∧
      ∀ x : V, s ≤ WordNormalization.length x →
        ∀ t : V, t ≤ power (WordNormalization.length x + 2) (s + 3) →
          evaluate ((slowDelayCode ast φ₀ : Nat) : V) x t = 0 := by
  obtain ⟨D, hD, hmin⟩ := least_ast_witnessV ast φ₀ hex
  obtain ⟨s, hDs, hlow⟩ := slowDelay_least_witness_lower_bound ast φ₀ D hD hmin
  exact ⟨s, ⟨D, hDs, hD⟩, hlow⟩

private theorem timeout_total_bound {rTot : Nat} {n T_reg T_total : V}
    (hT : T_reg ≤ 6 * n + 2)
    (htot : T_total ≤ 16 * (T_reg + 1) * (T_reg + 2 * n + (rTot : V) + 4) + 1) :
    T_total ≤ (96 * ((rTot : V) + 8) + 1) * power (n + 1) 2 := by
  have h1 : T_reg + 1 ≤ 6 * (n + 1) :=
    (add_le_add hT (le_refl 1)).trans
      (((by oring : 6 * n + 2 + 1 = 6 * n + 3).trans_le (add_le_add (le_refl _) (by norm_num : (3 : V) ≤ 6))).trans_eq (by oring))
  have h2 : T_reg + 2 * n + (rTot : V) + 4 ≤ ((rTot : V) + 8) * (n + 1) :=
    ((add_le_add (add_le_add (add_le_add hT (le_refl _)) (le_refl _)) (le_refl _)).trans_eq (by oring)).trans
      ((add_le_add (le_refl (8 * n + (rTot : V))) (by norm_num : (6 : V) ≤ 8)).trans
        (((by oring : 8 * n + (rTot : V) + 8 = 8 * n + 8 + (rTot : V)).trans_le
          (add_le_add (le_refl _) (le_self_add : (rTot : V) ≤ (rTot : V) + (rTot : V) * n))).trans_eq (by oring)))
  have hp2 : power (n + 1) 2 = (n + 1) * (n + 1) := by rw [show (2 : V) = 1 + 1 by norm_num, power_succ, power_one]
  have hm_eq : 16 * (6 * (n + 1)) * (((rTot : V) + 8) * (n + 1)) + 1 = 96 * ((rTot : V) + 8) * power (n + 1) 2 + 1 := by
    rw [hp2]; oring
  exact ((htot.trans (add_le_add (_root_.mul_le_mul (Arithmetic.mul_le_mul_left h1) h2 (Arithmetic.zero_le _) (Arithmetic.zero_le _)) (le_refl 1))).trans_eq hm_eq).trans
    ((add_le_add (le_refl _) (one_le_power le_add_self 2)).trans_eq (by oring))

/-- In every `Peano` model `V`, `slowDelayCode ast φ₀` admits an internal polynomial clock `(c, k)`
on which every input `x : V` halts with Boolean answer `false` (`1`). -/
theorem slowDelay_poly_clock_existsV (ast : PrimrecAST) (φ₀ : Nat) :
    ∃ c k : V, 1 ≤ c ∧ ∀ x : V,
      evaluate ((slowDelayCode ast φ₀ : Nat) : V) x
        (c * power (WordNormalization.length x + 1) k) = 1 := by
  let rS := (searchASTProg ast φ₀).1
  let pS := (searchASTProg ast φ₀).2
  let rTot := (slowDelayRegProg ast φ₀).1
  let pSlow := (slowDelayRegProg ast φ₀).2
  have hr_pos : 0 < rTot := by dsimp only [rTot, slowDelayRegProg]; omega
  let C_to : V := 96 * ((rTot : V) + 8) + 1
  by_cases hex : ∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, (φ₀ : V)⟫ ≠ 0
  · obtain ⟨D, hD, hmin⟩ := least_ast_witnessV ast φ₀ hex
    obtain ⟨s, _, hhaltS⟩ := searchASTProg_halts_of_leastV ast φ₀ D hD hmin
    let A : V := 42 * (s + 3) * power 2 (s + 4)
    let C_del : V := 16 * (A + 1) * (A + (rTot : V) + 6) + 1
    refine ⟨C_to + C_del, 2 * s + 8, le_trans le_add_self le_self_add, fun x => ?_⟩
    let n := WordNormalization.length x
    have hn1 : (1 : V) ≤ n + 1 := le_add_self
    by_cases hsn : s ≤ n
    · obtain ⟨T_reg, _, hT_hi, hhaltSlow⟩ := slowDelayRegProg_delayV ast φ₀ hhaltS hsn
      obtain ⟨T_total, _, htot_hi, hge, _⟩ :=
        compileUnboundedProg_evalV_of_halts hr_pos pSlow false x hhaltSlow
      apply hge
      let Q := power (n + 1) (s + 4)
      have h1Q : (1 : V) ≤ Q := one_le_power hn1 (s + 4)
      have hnQ : n + 1 ≤ Q := (power_one (n + 1)).symm.trans_le (power_exp_mono hn1 ((by norm_num : (1 : V) ≤ 4).trans le_add_self))
      have hp_bound : power (n + 2) (s + 4) ≤ power 2 (s + 4) * Q :=
        (power_base_mono (((by oring : n + 2 = n + 1 + 1).trans_le (add_le_add (le_refl _) hn1)).trans_eq (by oring)) (s + 4)).trans_eq (mul_power 2 (n + 1) (s + 4))
      have hT_AQ : T_reg ≤ A * Q := (hT_hi.trans (Arithmetic.mul_le_mul_left hp_bound)).trans_eq (by dsimp only [A]; oring)
      have hf1 : T_reg + 1 ≤ (A + 1) * Q := (add_le_add hT_AQ h1Q).trans_eq (by oring)
      have hlin : 2 * n + (rTot : V) + 4 ≤ ((rTot : V) + 6) * Q :=
        (((by oring : 2 * n + (rTot : V) + 4 = 2 * n + ((rTot : V) + 4)).trans_le (add_le_add le_self_add (le_refl _))).trans
          (((by oring : 2 * n + 2 + ((rTot : V) + 4) = 2 * (n + 1) + ((rTot : V) + 4) * 1).trans_le
            (add_le_add (le_refl _) (Arithmetic.mul_le_mul_left hn1))).trans_eq (by oring))).trans (Arithmetic.mul_le_mul_left hnQ)
      have hf2 : T_reg + 2 * n + (rTot : V) + 4 ≤ (A + (rTot : V) + 6) * Q :=
        (by oring : T_reg + 2 * n + (rTot : V) + 4 = T_reg + (2 * n + (rTot : V) + 4)).trans_le
          ((add_le_add hT_AQ hlin).trans_eq (by oring))
      have hQQ : Q * Q = power (n + 1) (2 * s + 8) := by dsimp only [Q]; rw [← power_add, show (s + 4) + (s + 4) = 2 * s + 8 by oring]
      have hdel_eq : 16 * ((A + 1) * Q) * ((A + (rTot : V) + 6) * Q) + 1 =
          16 * (A + 1) * (A + (rTot : V) + 6) * power (n + 1) (2 * s + 8) + 1 := by rw [← hQQ]; oring
      have hdel_le : T_total ≤ C_del * power (n + 1) (2 * s + 8) :=
        ((htot_hi.trans (add_le_add (_root_.mul_le_mul (Arithmetic.mul_le_mul_left hf1) hf2 (Arithmetic.zero_le _) (Arithmetic.zero_le _)) (le_refl 1))).trans_eq hdel_eq).trans
          ((add_le_add (le_refl _) (one_le_power hn1 (2 * s + 8))).trans_eq (by dsimp only [C_del]; oring))
      exact hdel_le.trans (Arithmetic.mul_le_mul_right le_add_self)
    · have hlt_sn : n < s := lt_of_not_ge hsn
      have hact_to : ∀ u ≤ n, regStepOptV rS pS (regRunCfgV rS pS 0 u) ≠ 0 :=
        fun u hu => hhaltS.2 u (lt_of_le_of_lt hu hlt_sn)
      obtain ⟨T_reg, hT_hi, hhaltSlow⟩ := slowDelayRegProg_timeoutV ast φ₀ n hact_to
      obtain ⟨T_total, _, htot_hi, hge, _⟩ :=
        compileUnboundedProg_evalV_of_halts hr_pos pSlow false x hhaltSlow
      apply hge
      have hto := timeout_total_bound hT_hi htot_hi
      have hp_mono : power (n + 1) 2 ≤ power (n + 1) (2 * s + 8) :=
        power_exp_mono hn1 (by calc (2 : V) ≤ 8 := by norm_num
          _ ≤ 2 * s + 8 := le_add_self)
      calc T_total ≤ C_to * power (n + 1) 2 := hto
        _ ≤ C_to * power (n + 1) (2 * s + 8) := Arithmetic.mul_le_mul_left hp_mono
        _ ≤ (C_to + C_del) * power (n + 1) (2 * s + 8) :=
            Arithmetic.mul_le_mul_right le_self_add
  · refine ⟨C_to, 2, le_add_self, fun x => ?_⟩
    let n := WordNormalization.length x
    have hact_to : ∀ u ≤ n, regStepOptV rS pS (regRunCfgV rS pS 0 u) ≠ 0 := by
      intro u _ h0
      obtain ⟨d, _, hd⟩ := searchASTProg_witness_of_stepZeroV ast φ₀ u h0
      exact hex ⟨d, hd⟩
    obtain ⟨T_reg, hT_hi, hhaltSlow⟩ := slowDelayRegProg_timeoutV ast φ₀ n hact_to
    obtain ⟨T_total, _, htot_hi, hge, _⟩ :=
      compileUnboundedProg_evalV_of_halts hr_pos pSlow false x hhaltSlow
    exact hge _ (timeout_total_bound hT_hi htot_hi)

/-- In every `Peano` model `V`, `slowDelayCode ast φ₀` halts with constant-`false` (`1`) output on
every input `x : V` and never outputs `true` (`2`). -/
theorem slowDelay_correct_falseV (ast : PrimrecAST) (φ₀ : Nat) (x : V) :
    (∃ t : V, evaluate ((slowDelayCode ast φ₀ : Nat) : V) x t = 1) ∧
      ∀ t : V, evaluate ((slowDelayCode ast φ₀ : Nat) : V) x t ≠ 2 := by
  obtain ⟨c, k, _, hclk⟩ := slowDelay_poly_clock_existsV (V := V) ast φ₀
  let t₀ := c * power (WordNormalization.length x + 1) k
  have ht₀ : evaluate ((slowDelayCode ast φ₀ : Nat) : V) x t₀ = 1 := hclk x
  refine ⟨⟨t₀, ht₀⟩, fun t ht2 => ?_⟩
  have hstay : ∀ a b v : V, a ≤ b → v ≠ 0 →
      evaluate ((slowDelayCode ast φ₀ : Nat) : V) x a = v →
      evaluate ((slowDelayCode ast φ₀ : Nat) : V) x b = v := fun a b v hab hv ha => by
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp hab
    have hnz : PNP.ArithmeticExecution.observe ((slowDelayCode ast φ₀ : Nat) : V)
        (PNP.ArithmeticExecution.run ((slowDelayCode ast φ₀ : Nat) : V) (init x) a) ≠ 0 := by
      rw [← evaluate, ha]; exact hv
    have hfix := next_of_observe_pos _ _ hnz
    rw [hd, evaluate, PNP.ArithmeticRunLaws.run_add, PNP.ArithmeticRunLaws.run_fixed _ _ _ hfix,
      ← evaluate, ha]
  rcases le_total t t₀ with hle | hle
  · have := hstay t t₀ 2 hle (by norm_num) ht2; rw [ht₀] at this; exact absurd this (by norm_num)
  · have := hstay t₀ t 1 hle (by norm_num) ht₀; rw [ht2] at this; exact absurd this (by norm_num)

end PeanoSlowDelay

end SlowDelayTheorems

end PNP.ArithmeticRegisterExecution
