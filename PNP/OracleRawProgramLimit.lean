import PNP.ArithmeticCircuitClosure
import PNP.OracleLimit
import PNP.ArithmeticFiniteCollection
import PNP.ArithmeticPowerLaws
import PNP.ExistentialClockErasure
import PNP.WitnessBoundedSwitch
import PNP.OracleTrigger

/-!
# Raw-Program All-Clock Oracle Limit (`allClockFamily`) in `Nat` and `Peano`

Constructs the primitive-recursive oracle family `allClockFamily` that defeats every raw oracle
program `e < p` across all polynomial clocks simultaneously, both externally on `Nat` and
internally inside `𝗜𝚺₁` / `Peano`:
- **External `OracleLimit` instantiation (`Nat`):** Instantiates `PNP.OracleLimit` over
  `CircuitClosureOracle.bstar` using a 3-component coded state `(inserted, (frozen, marked))`,
  proving `Primrec₂`, prefix preservation on lengths `≤ p`, reserved finite-table support `≤ p`,
  linear-time 1-query solvability, and external all-clock defeat for every `e < p` (`p ≥ 1`).
- **Internalized `𝗜𝚺₁` / `Peano` stage recurrence:** Internalizes the stage machine via
  `PR.Blueprint`, proving `Nat` correspondence, prefix agreement, finite-table stabilization
  (yielding uniform linear-time solvability via `ArithmeticCircuitClosure`), uniform `Peano`
  all-clock defeat via `ArithmeticPowerLaws`, and a standalone consistency-switched oracle
  exhibiting classical existence without any `Peano`-provable named solver or `Heyting` stability.
-/
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace PNP.OracleRawProgramLimit

open PNP.OracleCircuit PNP.OracleTapeMachine PNP.CircuitClosureOracle
open PNP.HFSWordTable

open FFL FFL.FirstOrder in
local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩
local notation "wlen" => PNP.WordNormalization.length
local notation "ocIn" => PNP.OracleCircuitFresh.input
local notation "fbC" => PNP.FreshBlock.candidates
local notation "fCh" => PNP.FiniteOracleStages.freshChoice
local notation "fB" => finiteOracle bstar
private abbrev b0 : FiniteOracleStages.State (α := Word) := ⟨bstar, [], []⟩
open FFL.FirstOrder.Arithmetic in open scoped FFL.FirstOrder.Bounding in
private abbrev S1 (n : Nat) := 𝚺ᴬ₁.Semisentence n
local notation "eoFB" => PNP.ArithmeticOracleCore.evalOracle PNP.ArithmeticCircuitClosure.finiteBstarVal PNP.ArithmeticCircuitClosure.finiteBstarVal_defined
local notation "trFB" => PNP.ArithmeticOracleCore.transcriptOracle PNP.ArithmeticCircuitClosure.finiteBstarVal PNP.ArithmeticCircuitClosure.finiteBstarVal_defined
local notation "evFB" => PNP.ArithmeticOracleCore.evalOracleDef PNP.ArithmeticCircuitClosure.finiteBstarValDef
local notation "sbFB" => PNP.ArithmeticCircuitClosure.satBoolValDef PNP.ArithmeticCircuitClosure.finiteBstarValDef

local elab "oring" : tactic => do
  let t1 ← `(tactic| ring1); let t2 ← `(tactic| ring)
  Lean.Meta.withConfig ({ · with zetaDelta := false }) (Lean.Elab.Tactic.evalTactic t1) <|> Lean.Elab.Tactic.evalTactic t2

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
    let st ← saveState
    try
      applyPriv nm; let gs ← getGoals; let mut fgs := []
      for sub in gs do
        let sty ← sub.withContext do instantiateMVars (← sub.getType)
        if sty.getAppFn.constName?.any (·.getString! == "S1Fun") then fgs := fgs ++ [sub]
        else sub.withContext do sub.assign (← synthInstance sty)
      setGoals fgs; mapGoals runFastFun; return true
    catch _ => restoreState st; return false
  let args := body.getAppArgs
  let minA : Nat := match args.findIdx? (·.hasLooseBVar 0) with | some i => args.size - i | none => 1
  for (ar, nm) in #[(1, "sf_f1"), (2, "sf_f2")] do if ar >= minA then if ← tryArity nm then return
  for (ar, nm) in #[(1, "sf_f1"), (2, "sf_f2")] do if ar < minA then if ← tryArity nm then return
  throwError "fast_hp fun: {body}"
private partial def runFastPred : TacticM Unit := do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let body := match ty.appArg! with | Expr.lam _ _ b _ => b | f => f
  if !body.hasLooseBVar 0 then applyPriv "hp_const"; return
  match body with
  | Expr.forallE _ _ b _ =>
    if !b.hasLooseBVar 0 then
      applyPriv "hp_imp"; mapGoals (do (try evalTactic (← `(tactic| dsimp only [SigmaPiDelta.alt])) catch _ => pure ()); runFastPred)
    else
      applyPriv "hp_ball_lt"
      let [gb, gp] ← getGoals | throwError "hp_ball_lt"
      setGoals [gb]; runFastFun; let r1 ← getGoals
      setGoals [gp]; tryDsimp; runFastPred; setGoals (r1 ++ (← getGoals))
  | _ =>
    if let some c := body.getAppFn.constName? then
      let sn := c.getString!
      if sn == "Not" || sn == "Iff" then
        applyPriv (if sn == "Not" then "hp_not" else "hp_iff")
        mapGoals (do (if sn == "Not" then try evalTactic (← `(tactic| dsimp only [SigmaPiDelta.alt])) catch _ => pure () else pure ()); runFastPred); return
      applyPriv (match sn with | "Eq" => "hp_eq" | "le" => "hp_le" | "TableMem" | "SeqHas" | "StageInv" => "hp_p2" | "FreshChoiceSpecRel" => "hp_p3_s1" | _ => "hp_p1")
      mapGoals runFastFun; return
    throwError "fast_hp: {body.getAppFn}"
private def unfoldEx (bwd : Bool) : TacticM Unit := do
  let (h, g) ← (← getMainGoal).intro1; let mut cur := g; let mut curH := h; let mut eqs : Array FVarId := #[]
  while (← cur.withContext do whnf (← curH.getType)).isAppOfArity ``Exists 2 do
    let #[st] ← cur.cases curH | break
    cur := st.mvarId; curH := st.fields[1]!.fvarId!
  while true do
    let ty ← cur.withContext do whnf (← curH.getType)
    if ty.isAppOfArity ``And 2 && ty.appFn!.appArg!.isAppOfArity ``Eq 3 then
      let #[st] ← cur.cases curH | break
      cur := st.mvarId; eqs := eqs.push st.fields[0]!.fvarId!; curH := st.fields[1]!.fvarId!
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
local macro "sig1_ind" x:ident : tactic => `(tactic| (induction $x:ident using FFL.FirstOrder.Arithmetic.ISigma1.sigma1_succ_induction; · fast_hp))
local macro "pi1_ind" x:ident : tactic => `(tactic| (induction $x:ident using FFL.FirstOrder.Arithmetic.ISigma1.pi1_succ_induction; · fast_hp))
local macro "so" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [$xs,*] $[$loc]?)
local elab "unfold_ex_fwd" : tactic => unfoldEx false
local elab "unfold_ex_bwd" : tactic => unfoldEx true
local elab "intro_ex_eqs" : tactic => introExEqs

section EvalEq
set_option linter.unusedSectionVars false
open FFL FirstOrder Arithmetic Semiformula Semiterm
open scoped FirstOrder Arithmetic Bounding
variable {V : Type*} [ORingStructure V] {n k : Nat} {ξ : Type*} {b : Fin n → V} {f : ξ → V} {φ : Semiformula ℒₒᵣ ξ (n + 1)} {t : Semiterm ℒₒᵣ ξ n}
private theorem e_mod {σ : Sentence ℒₒᵣ} : (V↓[ℒₒᵣ] ⊧ σ) = Realize V σ := propext models_iff
private theorem e_ex : Eval b f (∃¹ φ) = ∃ x : V, Eval (x :> b) f φ := propext eval_ex
private theorem e_all : Eval b f (∀¹ φ) = ∀ x : V, Eval (x :> b) f φ := propext eval_all
private theorem e_blt : Eval b f (ballLT t φ) = ∀ x < val b f t, Eval (x :> b) f φ := propext eval_ballLT
private theorem e_xlt : Eval b f (bexsLT t φ) = ∃ x < val b f t, Eval (x :> b) f φ := propext eval_bexsLT
private theorem e_blts : Eval b f (ballLTSucc t φ) = ∀ x < val b f t + 1, Eval (x :> b) f φ := propext eval_ballLTSucc
private theorem e_xlts : Eval b f (bexsLTSucc t φ) = ∃ x < val b f t + 1, Eval (x :> b) f φ := propext eval_bexsLTSucc
private theorem e_sub (w : Fin k → Semiterm ℒₒᵣ ξ n) (ψ : Semiformula ℒₒᵣ ξ k) : Eval b f (ψ ⇜ w) = Eval (val b f ∘ w) f ψ := propext (eval_substs w ψ)
private theorem e_op {o : Semiformula.Operator ℒₒᵣ k} {v : Fin k → Semiterm ℒₒᵣ ξ n} : Eval b f (o.operator v) = o.val (val b f ∘ v) := propext eval_operator
private theorem e_def {ℌ : ℬ[<, ℒₒᵣ].HierarchySymbol} {v : Fin k → V} {R : (Fin k → V) → Prop} {ψ : ℌ.Semisentence k} [h : ℌ.Defined R ψ] : ψ.val.Evalb v = R v := propext h.iff
private theorem op_eq_val (a b : V) : (Semiformula.Operator.Eq.eq (L := ℒₒᵣ)).val (M := V) ![a, b] = (a = b) := propext (by simp)
private theorem op_lt_val (a b : V) : (Semiformula.Operator.LT.lt (L := ℒₒᵣ)).val (M := V) ![a, b] = (a < b) := propext (by simp)
end EvalEq

section CoreHelpers
set_option linter.unusedSectionVars false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.HFSWordTable PNP.WordNormalization
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
private abbrev pM (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] : M↓[ℒₒᵣ] ⊧* Peano := inferInstance
private abbrev z0 (x : V) : 0 ≤ x := Arithmetic.zero_le x
private theorem not_lt0 {x : V} {P : Prop} (h : x < 0) : P := (not_lt_of_ge (z0 x) h).elim
private theorem lt_sc {i k : V} (h : i < k + 1) : i < k ∨ i = k := le_iff_lt_or_eq.mp (lt_succ_iff_le.mp h)
private theorem succ_ne0 {x : V} (h : x ≠ 0) : ∃ y, x = y + 1 := (zero_or_succ x).resolve_left h
private theorem ex_add {a b : V} (h : a ≤ b) : ∃ d, b = a + d := le_iff_exists_add.mp h
private theorem lhz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
private theorem of_lt2 {x : V} (h : x < 2) : x = 0 ∨ x = 1 := le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h)
private theorem tm_seqCons {s u q : V} (hs : Seq s) (hne : u ≠ norm q) : TableMem (s ⁀' u) q ↔ TableMem s q := by
  simp only [TableMem, hs, hs.seqCons u, hs.lh_seqCons u, true_and]
  exact ⟨fun h => h.elim fun i h => (lt_sc h.1).elim (fun hlt => ⟨i, hlt, (znth_append_old hs hlt u).symm.trans h.2⟩)
      fun heq => False.elim (hne ((znth_append_last hs u).symm.trans (heq ▸ h.2))),
    fun h => h.elim fun i h => ⟨i, lt_trans h.1 (lt_add_one _), (znth_append_old hs h.1 u).trans h.2⟩⟩
private theorem op_num_val (n : Nat) : (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![] = (n : V) := by simp [numeral_eq_natCast]
private theorem op_add_val (a b : V) : (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val (M := V) ![a, b] = a + b := by simp
private theorem op_mul_val (a b : V) : (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val (M := V) ![a, b] = a * b := by simp
private theorem op_zero_val : (Semiterm.Operator.Zero.zero (L := ℒₒᵣ)).val (M := V) ![] = 0 := by simp
private theorem op_one_val : (Semiterm.Operator.One.one (L := ℒₒᵣ)).val (M := V) ![] = 1 := by simp
private theorem op_le_val (a b : V) : (Semiformula.Operator.LE.le (L := ℒₒᵣ)).val (M := V) ![a, b] = (a ≤ b) := propext (by simp)
private theorem fs3 {n : Nat} : (3 : Fin (n + 4)).succ = 4 := rfl
private theorem fs4 {n : Nat} : (4 : Fin (n + 5)).succ = 5 := rfl
private theorem comp5 {α β : Type*} (f : α → β) (a b c d e : α) : f ∘ ![a, b, c, d, e] = ![f a, f b, f c, f d, f e] :=
  funext fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))
private theorem ex_le1 {a b : V} {P : V → Prop} (h : a ≤ b) : (∃ x ≤ b, x = a ∧ P x) ↔ P a :=
  ⟨by rintro ⟨_, _, rfl, hp⟩; exact hp, fun hp => ⟨a, h, rfl, hp⟩⟩
private theorem ex_le2 {a b : V} {c d : V → V} {P : V → V → Prop} (h1 : a ≤ b) (h2 : c a ≤ d a) :
    (∃ x ≤ b, ∃ y ≤ d x, x = a ∧ y = c x ∧ P x y) ↔ P a (c a) :=
  ⟨by rintro ⟨_, _, _, _, rfl, rfl, hp⟩; exact hp, fun hp => ⟨a, h1, c a, h2, rfl, rfl, hp⟩⟩
private theorem def1 {f : V → V} {φ : S1 2} (h : ∀ r a, φ.val.Evalb ![r, a] ↔ r = f a) : 𝚺ᴬ₁-Function₁[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact h _ _
private theorem def2 {f : V → V → V} {φ : S1 3} (h : ∀ r a b, φ.val.Evalb ![r, a, b] ↔ r = f a b) : 𝚺ᴬ₁-Function₂[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact h _ _ _
private theorem def3 {f : V → V → V → V} {φ : S1 4} (h : ∀ r a b c, φ.val.Evalb ![r, a, b, c] ↔ r = f a b c) : 𝚺ᴬ₁-Function₃[V] f via φ := .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact h _ _ _ _
private theorem defR2_0 {P : V → V → Prop} {φ : 𝚺ᴬ₀.Semisentence 2} (h : ∀ a b, φ.val.Evalb ![a, b] ↔ P a b) : 𝚺ᴬ₀-Relation[V] P via φ := .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact h _ _
private theorem defR3_1 {P : V → V → V → Prop} {φ : S1 3} (h : ∀ a b c, φ.val.Evalb ![a, b, c] ↔ P a b c) : 𝚺ᴬ₁-Relation₃[V] P via φ := .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact h _ _ _
section EvalOf
variable {Γ₁ Γ₂ Γ₃ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]} {n₁ n₂ n₃ m : Nat} {v : Fin m → V} {Q : Prop}
  {R₁ : (Fin n₁ → V) → Prop} {R₂ : (Fin n₂ → V) → Prop} {R₃ : (Fin n₃ → V) → Prop}
  {D₁ : Γ₁.Semisentence n₁} {D₂ : Γ₂.Semisentence n₂} {D₃ : Γ₃.Semisentence n₃}
private theorem evalOf1 (h₁ : Γ₁.Defined R₁ D₁) (F : Γ₁.Semisentence n₁ → S1 m) (hp : ∀ D, Γ₁.Defined R₁ D → ((F D).val.Evalb v ↔ Q)) : (F D₁).val.Evalb v ↔ Q := hp _ h₁
private theorem evalOf2 (h₁ : Γ₁.Defined R₁ D₁) (h₂ : Γ₂.Defined R₂ D₂) (F : _ → _ → S1 m) (hp : ∀ a b, Γ₁.Defined R₁ a → Γ₂.Defined R₂ b → ((F a b).val.Evalb v ↔ Q)) : (F D₁ D₂).val.Evalb v ↔ Q := hp _ _ h₁ h₂
private theorem evalOf3 (h₁ : Γ₁.Defined R₁ D₁) (h₂ : Γ₂.Defined R₂ D₂) (h₃ : Γ₃.Defined R₃ D₃) (F : _ → _ → _ → S1 m) (hp : ∀ a b c, Γ₁.Defined R₁ a → Γ₂.Defined R₂ b → Γ₃.Defined R₃ c → ((F a b c).val.Evalb v ↔ Q)) : (F D₁ D₂ D₃).val.Evalb v ↔ Q := hp _ _ _ h₁ h₂ h₃
end EvalOf
private theorem ite_iff {α : Type*} {r a b : α} {P : Prop} [Decidable P] : ((P ∧ r = a) ∨ (¬P ∧ r = b)) ↔ r = if P then a else b := by by_cases hp : P <;> simp [hp]
private theorem ex1_iff {α : Type*} {r a : α} {f : α → α} : (∃ x, x = a ∧ r = f x) ↔ r = f a := ⟨fun h => h.elim fun _ h => h.1 ▸ h.2, fun hr => ⟨a, rfl, hr⟩⟩
end CoreHelpers

local macro "ex_eq_iff" : tactic => `(tactic| exact ⟨by unfold_ex_fwd; assumption, by intro hr; intro_ex_eqs; exact hr⟩)
local macro "ex_ite_iff" : tactic => `(tactic| exact ⟨by unfold_ex_bwd; exact ite_iff.mp (by assumption), by intro hr; intro_ex_eqs; exact ite_iff.mpr hr⟩)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping in
local macro "eval_sigma" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [e_mod, Semiformula.Realize, Semiformula.Evalb,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma,
    e_ex, e_all, e_blt, e_xlt, e_blts, e_xlts,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
    LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
    e_sub, e_op, Semiterm.val_bvar, Semiterm.val_operator,
    Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄, comp5, Matrix.constant_eq_singleton,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_succ,
    Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succ_two_eq_three, fs3, fs4,
    Matrix.cons_app_two, Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five,
    Matrix.cons_app_six, Matrix.cons_app_seven, Matrix.cons_app_eight,
    Language.TermRec.Construction.cons_app_9, Language.TermRec.Construction.cons_app_10, Language.TermRec.Construction.cons_app_11,
    op_num_val, op_add_val, op_mul_val, op_zero_val, op_one_val, op_eq_val, op_lt_val, op_le_val,
    numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq, LogicalConnective.Prop.neg_eq,
    LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.iff_eq, e_def] $[$loc]?)

section FastH
set_option linter.unusedSectionVars false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Bounding.HierarchySymbol
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Γ : SigmaPiDelta} {k : Nat} {a b c : (Fin k → V) → V} {R S : (Fin k → V) → Prop}
private def HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) : Prop := (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private def S1Fun {k : Nat} (f : (Fin k → V) → V) : Prop := 𝚺ᴬ₁.DefinableFunction f
private theorem toHPred {P : (Fin k → V) → Prop} (h : HPred Γ P) : (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P := h
private theorem toS1Fun1 {f : V → V} (h : S1Fun (fun v : Fin 1 → V => f (v 0))) : 𝚺ᴬ₁-Function₁[V] f := h
private theorem sf_proj (i : Fin k) : S1Fun (fun w : Fin k → V => w i) := DefinableFunction.var i
private theorem sf_const (c : V) : S1Fun (fun _ : Fin k → V => c) := DefinableFunction.const c
private theorem sf_f1 {f : V → V} [𝚺ᴬ₁-Function₁[V] f] : S1Fun a → S1Fun (fun v => f (a v)) := DefinableFunction₁.comp
private theorem sf_f2 {f : V → V → V} [𝚺ᴬ₁-Function₂[V] f] : S1Fun a → S1Fun b → S1Fun (fun v => f (a v) (b v)) := DefinableFunction₂.comp
private theorem hp_imp : HPred Γ.alt R → HPred Γ S → HPred Γ (fun v => R v → S v) := Definable.imp
private theorem hp_not : HPred Γ.alt R → HPred Γ (fun v => ¬R v) := Definable.not
private theorem hp_iff (h1 : HPred Γ (fun v => R v → S v)) (h2 : HPred Γ (fun v => S v → R v)) : HPred Γ (fun v => R v ↔ S v) :=
  (show (fun v => (R v → S v) ∧ (S v → R v)) = (fun v => R v ↔ S v) from funext fun _ => propext iff_iff_implies_and_implies.symm) ▸ Definable.and h1 h2
private theorem hp_ball_lt {P : (Fin k → V) → V → Prop} (hb : S1Fun b) (hP : HPred Γ fun w => P (w ·.succ) (w 0)) : HPred Γ (fun v => ∀ x < b v, P v x) := Definable.arithmetic_ball_lt hb hP
private theorem hp_const (p : Prop) : HPred Γ (fun _ : Fin k → V => p) := Definable.const
private theorem hp_eq : S1Fun a → S1Fun b → HPred Γ (fun v => a v = b v) := DefinableRel.comp (by definability)
private theorem hp_le : S1Fun a → S1Fun b → HPred Γ (fun v => a v ≤ b v) := DefinableRel.comp (by definability)
private theorem hp_p1 {P : V → Prop} [𝚺ᴬ₀-Predicate[V] P] : S1Fun a → HPred Γ (fun v => P (a v)) := DefinablePred.comp (by cases Γ <;> definability)
private theorem hp_p2 {P : V → V → Prop} [𝚺ᴬ₀-Relation[V] P] : S1Fun a → S1Fun b → HPred Γ (fun v => P (a v) (b v)) := DefinableRel.comp (by cases Γ <;> definability)
private theorem hp_p3_s1 {P : V → V → V → Prop} [𝚺ᴬ₁-Relation₃[V] P] : S1Fun a → S1Fun b → S1Fun c → HPred 𝚺 (fun v => P (a v) (b v) (c v)) := DefinableRel₃.comp (by definability)
end FastH

/-! ## Section 1: Monotone Exponential Domination in `𝗜𝚺₁` (Shared by `Nat` and `Peano`) -/

section Domination
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.WordNormalization
open PNP.ArithmeticCircuitClosure

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Internal `power 2 n` equals `Exp.exp n` in any `𝗜𝚺₁` model `V`. -/
theorem power_two_eq_exp (n : V) : power 2 n = Exp.exp n := by
  sig1_ind n
  case zero => simp
  case succ n ih => rw [power_succ, ih, exp_succ, mul_comm]

/-- Uniform monotone domination: for `N = 2 ^ (4 * (C + D + 2))`, every `m ≥ N`
satisfies `C * (m + 1) ^ D < 2 ^ m`. -/
theorem poly_lt_exp_of_ge (C D : V) :
    ∀ {m : V}, Exp.exp (4 * (C + D + 2)) ≤ m → C * power (m + 1) D < Exp.exp m := by
  intro m hm
  set u := C + D
  set L₀ := 4 * (u + 2)
  have hm_pos : 0 < m :=
    lt_of_lt_of_le (by rw [← power_two_eq_exp]; exact power_pos Arithmetic.two_pos L₀) hm
  set L := log m
  have hL₀ : L₀ ≤ L := (exp_le_iff_le_log hm_pos).mp hm
  obtain ⟨r, hL_eq⟩ := ex_add hL₀
  have hL4 : 4 ≤ L := by
    rw [hL_eq, show 4 * (u + 2) + r = 4 + (4 * u + r + 4) by oring]
    exact le_self_add
  have hCu : C ≤ u + 2 := le_trans le_self_add le_self_add
  have hDu : D ≤ u + 2 := le_trans le_add_self le_self_add
  have hpoly : C + (L + 1) * D < L * L := by
    have h1 : C + (L + 1) * D + 1 ≤ (u + 2) + (L + 1) * (u + 2) + 1 :=
      add_le_add_left (add_le_add hCu (Arithmetic.mul_le_mul_left hDu)) 1
    have h2 : (u + 2) + (L + 1) * (u + 2) + 1 ≤ L * L := by
      rw [hL_eq]
      have hid : (4 * (u + 2) + r) * (4 * (u + 2) + r) =
          ((u + 2) + (4 * (u + 2) + r + 1) * (u + 2) + 1) +
            (12 * u * u + 46 * u + 7 * u * r + 14 * r + r * r + 43) := by oring
      rw [hid]; exact le_self_add
    exact lt_iff_succ_le.mpr (le_trans h1 h2)
  have hexp_lt : C + (L + 1) * D < m :=
    lt_of_lt_of_le hpoly (le_trans (by rw [← power_two_eq_exp]; exact square_le_two_power L hL4)
      (exp_log_le_self hm_pos))
  have hm1_le : m + 1 ≤ power 2 (L + 1) := by
    rw [power_two_eq_exp, exp_succ]
    exact lt_iff_succ_le.mp (lt_two_mul_exponential_log hm_pos)
  rw [← power_two_eq_exp]
  calc C * power (m + 1) D
      ≤ power 2 C * power (power 2 (L + 1)) D :=
        _root_.mul_le_mul (self_lt_two_power C).le (power_base_mono hm1_le D)
          (z0 _) (z0 _)
    _ = power 2 (C + (L + 1) * D) := by rw [← power_mul, ← power_add]
    _ < power 2 m := power_two_strict hexp_lt

/-- Explicit exponential domination threshold `2 ^ (4 * (c * 65^k + 2k + 2))` above which `2^m` exceeds clock `c * (|testCircuit(m+1)| + 1)^k`. -/
noncomputable def circuitClockThreshold (c k : V) : V :=
  Exp.exp (4 * (c * power 65 k + 2 * k + 2))

/-- For every `m ≥ circuitClockThreshold c k` in `V`, `c * (wlen (testCircuitHFS (m + 1)) + 1)^k < 2^m`. -/
theorem circuit_clock_lt_exp {c k m : V} (hge : circuitClockThreshold c k ≤ m) :
    c * power (wlen (testCircuitHFS (m + 1)) + 1) k < Exp.exp m := by
  have h1 : wlen (testCircuitHFS (m + 1)) + 1 ≤ 65 * ((m + 1) * (m + 1)) := by
    rw [length_of_word (testCircuitHFS_word (m + 1))]
    have hb := add_le_add_left (testCircuitHFS_length_bound (m + 1)) 1
    refine le_trans hb ?_
    have hid : 65 * ((m + 1) * (m + 1)) =
        (16 * (m + 1 + 1) * (m + 1 + 1) + 1) + (49 * m * m + 66 * m + 0) := by oring
    rw [hid]; exact le_self_add
  have hpow : power ((m + 1) * (m + 1)) k = power (m + 1) (2 * k) := by
    rw [two_mul, power_add, ← mul_power]
  calc c * power (wlen (testCircuitHFS (m + 1)) + 1) k
      ≤ c * power (65 * ((m + 1) * (m + 1))) k :=
        Arithmetic.mul_le_mul_left (power_base_mono h1 k)
    _ = (c * power 65 k) * power (m + 1) (2 * k) := by
        rw [mul_power, hpow, mul_assoc]
    _ < Exp.exp m := poly_lt_exp_of_ge (c * power 65 k) (2 * k) hge

/-- Standard-`Nat` specialization of `circuit_clock_lt_exp`. -/
theorem circuit_clock_lt_exp_nat {c k m : Nat}
    (hge : (circuitClockThreshold (V := Nat) c k : Nat) ≤ m) :
    c * ((ocIn (m + 1)).length + 1) ^ k < 2 ^ m := by
  have hf : @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation
      (circuitClockThreshold (V := Nat) c k) m :=
    (Nat.le_iff_lt_or_eq.mp hge).elim Or.inr Or.inl
  have hdom := circuit_clock_lt_exp (V := Nat) hf
  have hlen : (wlen (testCircuitHFS (V := Nat) (m + 1)) : Nat) =
      (ocIn (m + 1)).length := by
    rw [testCircuitHFS_nat, encodeWordNat_eq]; simp
  have hlt : @LT.lt Nat instLTNat
      (c * ((ocIn (m + 1)).length + 1) ^ k) (2 ^ m) := by
    simpa only [hlen, power_nat, exp_nat_eq_two_pow, natCast_nat, OfNat.ofNat, One.one] using hdom
  exact hlt

end Domination

/-! ## Section 2: External `OracleLimit` Instantiation on `Nat` -/

/-- 3-component stage state `(inserted, (frozen, marked))` tracking inserted words, frozen queries, and defeated programs. -/
abbrev CodedState := List Word × (List Word × List Nat)

/-- Initial empty stage state `([], ([], []))`. -/
def initialCoded (_p : Nat) : CodedState := ([], ([], []))

/-- Single-stage transition updating `(inserted, (frozen, marked))` by attempting to diagonalize against program `s % p`. -/
def stepCoded (p s : Nat) (st : CodedState) : CodedState :=
  if p = 0 then st
  else
    let ins := st.1
    let frz := st.2.1
    let mrk := st.2.2
    let e := s % p
    let m := p + s + frz.length + 2
    let n := m + 1
    let fuel := 2 ^ m
    let M := frz.length + fuel
    let xs := ocIn n
    if mrk.contains e then st
    else
      match evalCode e (fB ins) xs fuel with
      | none => st
      | some b =>
        let qs := transcriptCode e (fB ins) xs fuel
        let blk := fbC n M
        let frz' := frz ++ qs ++ blk
        let ins' :=
          if b then ins
          else match fCh blk (frz ++ qs) with
            | none => ins
            | some q => ins ++ [q]
        (ins', (frz', mrk ++ [e]))

/-- Read oracle membership of `q` from the current `inserted` table over `bstar`. -/
def readCoded (st : CodedState) (q : Word) : Bool := fB st.1 q

/-- The raw-program all-clock oracle family, defined via `OracleLimit.boundedMembership`
with length cutoff `q.length`. -/
def allClockFamily (p : Nat) (q : Word) : Bool :=
  OracleLimit.boundedMembership initialCoded stepCoded readCoded List.length p q

open Primrec in
/-- Primitive-recursiveness of the stage transition function `stepCoded`. -/
theorem stepCoded_primrec :
    Primrec (fun v : Nat × (Nat × CodedState) => stepCoded v.1 v.2.1 v.2.2) := by
  let T := Nat × (Nat × CodedState)
  have hp : Primrec (fun v : T => v.1) := fst
  have hs : Primrec (fun v : T => v.2.1) := fst.comp snd
  have hst : Primrec (fun v : T => v.2.2) := snd.comp snd
  have hins : Primrec (fun v : T => v.2.2.1) := fst.comp hst
  have hfrz : Primrec (fun v : T => v.2.2.2.1) := fst.comp (snd.comp hst)
  have hmrk : Primrec (fun v : T => v.2.2.2.2) := snd.comp (snd.comp hst)
  have he : Primrec (fun v : T => v.2.1 % v.1) := nat_mod.comp hs hp
  have hm := nat_add.comp (nat_add.comp (nat_add.comp hp hs) (list_length.comp hfrz)) (const 2)
  have hn := nat_add.comp hm (const 1)
  have hfuel := ClockedDiagonal.pow_primrec.comp (const 2) hm
  have hM := nat_add.comp (list_length.comp hfrz) hfuel
  have hxs := OracleCircuitFresh.input_primrec.comp hn
  have hcont : PrimrecPred (fun v : T => v.2.2.2.2.contains (v.2.1 % v.1) = true) :=
    (Primrec.eq.exists_mem_list.comp hmrk he).of_eq fun _ => by simp
  have hargs := hins.pair (he.pair (hxs.pair hfuel))
  have hev := (evalFinite_primrec bstar bstar_primrec).comp hargs
  have hqs := (transcriptFinite_primrec bstar bstar_primrec).comp hargs
  have hblk := FreshBlock.candidates_primrec.comp hn hM
  have hfb := list_append.comp hfrz hqs
  have hfrz' := list_append.comp hfb hblk
  have hmrk' := list_append.comp hmrk (list_cons.comp he (const []))
  have hfc := FreshBlock.freshChoice_primrec.comp hblk hfb
  have hins_false := option_casesOn hfc hins (list_append.comp (hins.comp fst) (list_cons.comp snd (const []))).to₂
  have hfire := (Primrec.ite (Primrec.eq.comp snd (const true)) (hins.comp fst) (hins_false.comp fst)).pair
    ((hfrz'.comp fst).pair (hmrk'.comp fst))
  exact (Primrec.ite (Primrec.eq.comp hp (const 0)) hst (Primrec.ite hcont hst (option_casesOn hev hst hfire.to₂))).of_eq fun ⟨p, s, st⟩ => by
    unfold stepCoded; dsimp only; split_ifs <;> try rfl
    set m := p + s + st.2.1.length + 2
    cases evalCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m) with
    | none => rfl
    | some b =>
      cases b
      · so [Bool.false_eq_true, ↓reduceIte]
        cases fCh (fbC (m + 1) (st.2.1.length + 2 ^ m)) (st.2.1 ++ transcriptCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m)) <;> rfl
      · so [↓reduceIte]

/-- Binary primitive-recursiveness of `allClockFamily`. -/
theorem allClockFamily_primrec : Primrec₂ allClockFamily :=
  OracleLimit.boundedMembership_primrec initialCoded stepCoded readCoded List.length
    (Primrec.const ([], ([], [])))
    stepCoded_primrec
    ((finiteOracle_primrec bstar bstar_primrec).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    Primrec.list_length

private abbrev itC := OracleLimit.iterate initialCoded stepCoded

/-- At parameter `p = 0`, `allClockFamily 0` coincides identically with baseline `bstar`. -/
@[simp] theorem allClockFamily_zero (q : Word) : allClockFamily 0 q = bstar q := by
  have hit : ∀ k, itC 0 k = ([], ([], [])) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [itC, OracleLimit.iterate, stepCoded, ih]
  simp [allClockFamily, OracleLimit.boundedMembership, hit, readCoded, finiteOracle]

/-- Direct instantiation of `OracleLimit.Plan` for `p ≥ 1`. -/
def stagePlan (p : Nat) (hp : 0 < p) (s : Nat) :
    Option (Fin p × FiniteOracleStages.Stage (α := Word)) :=
  let st := itC p s
  let ins := st.1
  let frz := st.2.1
  let e := s % p
  let m := p + s + frz.length + 2
  let n := m + 1
  let fuel := 2 ^ m
  let M := frz.length + fuel
  let xs := ocIn n
  if (evalCode e (fB ins) xs fuel).isSome then
    some (⟨e, Nat.mod_lt s hp⟩,
      ClockedOracle.projectStage
        (OracleFuel.stage (machine (decodeProgram e)) fuel (initial xs)
          (fbC n M)))
  else none

private theorem iterate_sync_states {p : Nat} (hp : 0 < p) (s : Nat) :
    let st := itC p s
    let ms := OracleLimit.states b0 (stagePlan p hp) s
    ms.current.oracle = fB st.1 ∧ ms.current.frozen = st.2.1 ∧ st.1 = ms.current.inserted.reverse ∧
    st.2.2 = (ms.marked.map Fin.val).reverse ∧ (∀ w ∈ st.1, (∃ z, w = true :: z) ∧ p < w.length ∧ w.length ≤ st.2.1.length) := by
  induction s with
  | zero =>
      so [itC, OracleLimit.iterate, initialCoded, OracleLimit.states]
      exact ⟨funext fun q => by simp [finiteOracle], trivial, rfl, rfl, by simp⟩
  | succ s ih =>
      dsimp only [itC, OracleLimit.iterate, OracleLimit.states]
      set st := itC p s; set ms := OracleLimit.states b0 (stagePlan p hp) s
      obtain ⟨horacle, hfrz, hins_rev, hmrk_rev, hinv⟩ := ih
      have hp0 : p ≠ 0 := Nat.ne_of_gt hp
      set e := s % p; set m := p + s + st.2.1.length + 2; set n := m + 1
      set fuel := 2 ^ m; set M := st.2.1.length + fuel; set xs := ocIn n
      set qs := transcriptCode e (fB st.1) xs fuel; set blk := fbC n M
      have hmem_iff : (⟨e, Nat.mod_lt s hp⟩ : Fin p) ∈ ms.marked ↔ st.2.2.contains e = true := by
        rw [List.contains_iff_mem, hmrk_rev, List.mem_reverse, List.mem_map]
        exact ⟨fun h => ⟨⟨e, Nat.mod_lt s hp⟩, h, rfl⟩, by rintro ⟨⟨_, _⟩, hd, rfl⟩; exact hd⟩
      cases hev : evalCode e (fB st.1) xs fuel with
      | none =>
          have hplan : stagePlan p hp s = none := by simp [stagePlan, st, e, m, n, fuel, M, xs, hev]
          have hstep : stepCoded p s st = st := by so [stepCoded, hp0, ↓reduceIte, e, m, n, fuel, M, xs, hev]; split <;> rfl
          rw [hplan, hstep]; simpa [OracleLimit.update] using ⟨horacle, hfrz, hins_rev, hmrk_rev, hinv⟩
      | some b =>
          have hplan : stagePlan p hp s = some (⟨e, Nat.mod_lt s hp⟩,
              ClockedOracle.projectStage (OracleFuel.stage (machine (decodeProgram e)) fuel (initial xs) blk)) := by
            simp [stagePlan, st, e, m, n, fuel, M, xs, blk, hev]
          rw [hplan]
          by_cases hmrk : st.2.2.contains e = true
          · have hm_in := hmem_iff.mpr hmrk
            have hstep : stepCoded p s st = st := by unfold stepCoded; so [hp0, ↓reduceIte, e, hmrk]
            rw [hstep]; simpa [OracleLimit.update, hm_in] using ⟨horacle, hfrz, hins_rev, hmrk_rev, hinv⟩
          · have hm_nin : (⟨e, Nat.mod_lt s hp⟩ : Fin p) ∉ ms.marked := fun h => hmrk (hmem_iff.mp h)
            have hmrk_f := Bool.eq_false_iff.mpr hmrk
            set r := ClockedOracle.projectStage (OracleFuel.stage (machine (decodeProgram e)) fuel (initial xs) blk)
            have hans : OracleQueries.answer r.tree ms.current.oracle = b := by
              simp [r, ClockedOracle.projectStage, OracleFuel.stage, OracleFuel.unroll_outcome, horacle, ← evalCode_corresponds, hev]
            have hqs : OracleQueries.queries r.tree ms.current.oracle = qs := by
              simp [r, ClockedOracle.projectStage, OracleFuel.stage, OracleFuel.unroll_queries, horacle, ← transcriptCode_corresponds, qs]
            have hstep : stepCoded p s st = (if b then st.1 else match fCh blk (st.2.1 ++ qs) with | none => st.1 | some q => st.1 ++ [q],
                (st.2.1 ++ qs ++ blk, st.2.2 ++ [e])) := by
              unfold stepCoded; so [hp0, ↓reduceIte, e, m, n, fuel, M, xs, qs, blk, hmrk_f, Bool.false_eq_true, hev]
            rw [hstep]; so [OracleLimit.update, hm_nin, ↓reduceIte]
            have hsel : FiniteOracleStages.selected ms.current r = if b then none else fCh blk (st.2.1 ++ qs) := by
              unfold FiniteOracleStages.selected; rw [hans, hqs, hfrz]; rfl
            have hkeep : ∀ w ∈ st.1, (∃ z, w = true :: z) ∧ p < w.length ∧ w.length ≤ (st.2.1 ++ qs ++ blk).length := fun w hw => by
              obtain ⟨hz, hp_lt, hle⟩ := hinv w hw; exact ⟨hz, hp_lt, by so [List.length_append]; omega⟩
            cases hb : b
            · so [hb, Bool.false_eq_true, ↓reduceIte] at hsel ⊢
              cases hfc : fCh blk (st.2.1 ++ qs) with
              | none =>
                  rw [FiniteOracleStages.advance, hsel, hfc, hfrz, hqs]
                  exact ⟨horacle, rfl, hins_rev, by simp [hmrk_rev], hkeep⟩
              | some q =>
                  rw [FiniteOracleStages.advance, hsel, hfc, hfrz, hqs]
                  refine ⟨funext fun y => by rw [horacle]; by_cases hyq : y = q <;> simp [OracleQueries.insertBit, finiteOracle, hyq],
                    rfl, by simp [hins_rev], by simp [hmrk_rev], fun w hw => ?_⟩
                  so [List.mem_append, List.mem_singleton] at hw
                  exact hw.elim (hkeep w) fun heq => by
                    subst heq
                    obtain ⟨z, hz_len, hq_eq⟩ := FreshBlock.candidate_in_block n M w (FiniteOracleStages.freshChoice_sound _ _ hfc).1
                    have : m < 2 ^ m := Nat.lt_two_pow_self
                    have hbl : blk.length = M + 1 := FreshBlock.candidates_length n M
                    have hwl : w.length = n + 1 := by simp [hq_eq, hz_len]
                    exact ⟨⟨z, hq_eq⟩, by so [n, m] at hwl; omega, by so [List.length_append, hbl, M, fuel, n] at hwl ⊢; omega⟩
            · so [hb, ↓reduceIte] at hsel ⊢
              rw [FiniteOracleStages.advance, hsel, hfrz, hqs]
              exact ⟨horacle, rfl, hins_rev, by simp [hmrk_rev], hkeep⟩

/-- For `p > 0`, `allClockFamily p` agrees pointwise with `OracleLimit.finalOracle` of `stagePlan p hp`. -/
theorem allClockFamily_eq_finalOracle {p : Nat} (hp : 0 < p) (q : Word) :
    allClockFamily p q = OracleLimit.finalOracle b0 (stagePlan p hp) List.length q := by
  simpa [allClockFamily, OracleLimit.boundedMembership, OracleLimit.finalOracle, readCoded] using
    (iterate_sync_states hp (q.length + 1)).1.symm ▸ rfl

private theorem stagePlan_block_length {p : Nat} (hp : 0 < p) {s : Nat} {e : Fin p}
    {r : FiniteOracleStages.Stage (α := Word)} (hplan : stagePlan p hp s = some (e, r))
    {q : Word} (hq : q ∈ r.block) :
    p + s + (itC p s).2.1.length + 4 = q.length := by
  unfold stagePlan at hplan; dsimp only at hplan
  split at hplan
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hplan)
    have hlen := FreshBlock.candidate_length _ _ q hq
    omega
  · contradiction

/-- Every fresh candidate inserted by `stagePlan p hp` at stage `s` has length strictly greater than `s`. -/
theorem stagePlan_lengthGuard {p : Nat} (hp : 0 < p) :
    OracleLimit.LengthGuard List.length (stagePlan p hp) := by
  intro s e r hplan q hq
  have := stagePlan_block_length hp hplan hq
  omega

/-- Prefix preservation: `allClockFamily p` agrees with `bstar` on all words of length `≤ p`. -/
theorem allClockFamily_prefix (p : Nat) (q : Word) (hq : q.length ≤ p) :
    allClockFamily p q = bstar q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact allClockFamily_zero q
  · rw [allClockFamily_eq_finalOracle hp]
    refine OracleLimit.finalOracle_prefix b0 (stagePlan p hp) List.length (p + 1) ?_ q (by omega)
    intro s e r hplan w hw
    have := stagePlan_block_length hp hplan hw
    omega

/-- Finite reserved support: for every `p`, `allClockFamily p` equals `finiteOracle bstar S`
for some reserved table `S` of length `≤ p`. -/
theorem allClockFamily_finite_support (p : Nat) :
    ∃ S : List Word, (∀ w ∈ S, ∃ z, w = true :: z) ∧ S.length ≤ p ∧
      ∀ q : Word, allClockFamily p q = fB S q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨[], by simp, by simp, fun q => ?_⟩
    simp [finiteOracle]
  · obtain ⟨t, ht⟩ := OracleLimit.states_stabilize b0 (stagePlan p hp)
    let st := itC p t
    have hsync := iterate_sync_states hp t
    refine ⟨st.1, fun w hw => (hsync.2.2.2.2 w hw).1, ?_, fun q => ?_⟩
    · have hlen := OracleLimit.states_inserted_bound b0 (stagePlan p hp) t
      have hrev : st.1.length = (OracleLimit.states b0 (stagePlan p hp) t).current.inserted.length := by
        rw [hsync.2.2.1, List.length_reverse]
      simpa [hrev] using hlen
    · rw [allClockFamily_eq_finalOracle hp,
        congrFun (OracleLimit.finalOracle_eq_stable b0 (stagePlan p hp) List.length
          (stagePlan_lengthGuard hp) t ht) q,
        hsync.1]

/-- Consequently every `allClockFamily p` has a linear-time 1-query solver on `Nat`. -/
theorem allClockFamily_linear_solver (p : Nat) :
    ∃ code coeff : Nat, ∀ x : Word,
      evalCode code (allClockFamily p) x (coeff * (x.length + 1)) =
        some (satBool (allClockFamily p) x) := by
  obtain ⟨S, hres, _, heq⟩ := allClockFamily_finite_support p
  have hfn : allClockFamily p = fB S := funext heq
  rw [hfn]
  refine ⟨OracleOneQueryReduction.code (encodeTableNat S) 0 0, 3 * encodeTableNat S + 31, fun x => ?_⟩
  have hq := (OracleOneQueryApplication.arbitrary_oracle (encodeTableNat S) 0 0
    (fB S) x).1
  have hnot : BoundedAcceptance.encode (encodeTableNat S) x 0 ∉ S := by
    intro hm; obtain ⟨z, hz⟩ := hres _ hm; unfold BoundedAcceptance.encode at hz; simp at hz
  have hans : fB S (BoundedAcceptance.encode (encodeTableNat S) x 0) =
      satBool (fB S) x := by
    rw [finiteOracle, Bool.or_eq_left_iff_imp.mpr fun hc => False.elim (hnot (List.contains_iff_mem.mp hc)),
      bstar_packet]
  have hc : OracleOneQueryReduction.coefficient (encodeTableNat S) 0 0 = 3 * encodeTableNat S + 31 := by
    unfold OracleOneQueryReduction.coefficient; omega
  rw [hc, Nat.zero_mul, Nat.add_zero, hans] at hq
  exact hq

private theorem iterate_ins_mono (p : Nat) {s t : Nat} (hst : s ≤ t) :
    (itC p s).1 ⊆
      (itC p t).1 := by
  induction t, hst using Nat.le_induction with
  | base => exact fun _ h => h
  | succ t _ ih =>
      intro w hw; have hw' := ih hw; dsimp only [itC, OracleLimit.iterate, stepCoded]
      repeat (split; · exact hw')
      exact List.mem_append_left _ hw'

private theorem iterate_frz_len_mono (p : Nat) {s t : Nat} (hst : s ≤ t) :
    (itC p s).2.1.length ≤
      (itC p t).2.1.length := by
  induction t, hst using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ t _ ih =>
      refine Nat.le_trans ih ?_; dsimp only [itC, OracleLimit.iterate, stepCoded]
      repeat (split; · exact Nat.le_refl _)
      so [List.length_append]; omega

private theorem stepCoded_mem_ins {p s : Nat} {st : CodedState} {w : Word}
    (hw : w ∈ (stepCoded p s st).1) :
    w ∈ st.1 ∨ w.length = p + s + st.2.1.length + 4 := by
  unfold stepCoded at hw; dsimp only at hw
  split_ifs at hw; · exact Or.inl hw
  · exact Or.inl hw
  · set m := p + s + st.2.1.length + 2
    cases hev : evalCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m) with
    | none => rw [hev] at hw; exact Or.inl hw
    | some b =>
      rw [hev] at hw; cases b
      · so [Bool.false_eq_true, ↓reduceIte] at hw
        cases hfc : fCh (fbC (m + 1) (st.2.1.length + 2 ^ m)) (st.2.1 ++ transcriptCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m)) with
        | none => rw [hfc] at hw; exact Or.inl hw
        | some q =>
          rw [hfc] at hw; so [List.mem_append, List.mem_singleton] at hw
          exact hw.elim Or.inl fun hq => Or.inr (by subst hq; have := FreshBlock.candidate_length _ _ w (FiniteOracleStages.freshChoice_sound _ _ hfc).1; omega)
      · exact Or.inl hw

private theorem firing_stage_defeats {p : Nat} (hp : 0 < p) {s : Nat}
    (hfresh : (itC p s).2.2.contains (s % p) = false)
    {b₀ : Bool}
    (hev : evalCode (s % p) (fB (itC p s).1)
      (ocIn ((p + s + (itC p s).2.1.length + 2) + 1))
      (2 ^ (p + s + (itC p s).2.1.length + 2)) = some b₀) :
    let n := (p + s + (itC p s).2.1.length + 2) + 1
    let xs := ocIn n
    evalCode (s % p) (allClockFamily p) xs (2 ^ (n - 1)) = some b₀ ∧
      (b₀ = true ↔ ¬OracleCircuit.Sat (allClockFamily p) xs) := by
  set st := itC p s
  set e := s % p
  set m := p + s + st.2.1.length + 2
  set n := m + 1
  set fuel := 2 ^ m
  set M := st.2.1.length + fuel
  set xs := ocIn n
  have hp0 : p ≠ 0 := Nat.ne_of_gt hp
  have hsync_s := iterate_sync_states hp s
  have hsync_s1 := iterate_sync_states hp (s + 1)
  have hm_lt_pow : m < 2 ^ m := Nat.lt_two_pow_self
  have hM_lt : M < 2 ^ n := by
    have h2n : 2 ^ n = 2 ^ m + 2 ^ m := by dsimp only [n]; rw [Nat.pow_succ]; omega
    dsimp only [M, fuel]; omega
  set qs := transcriptCode e (fB st.1) xs fuel
  set blk := fbC n M
  have hstep_frz : (itC p (s + 1)).2.1 = st.2.1 ++ qs ++ blk := by
    change (stepCoded p s st).2.1 = st.2.1 ++ qs ++ blk
    unfold stepCoded; so [hp0, ↓reduceIte, e, m, n, fuel, M, xs, hfresh, Bool.false_eq_true, hev, qs, blk]
  have hqs_sub : ∀ q ∈ qs, q ∈ (OracleLimit.states b0 (stagePlan p hp) (s + 1)).current.frozen := by
    intro q hq; rw [hsync_s1.2.1, hstep_frz]; simp [hq]
  have hqs_len : qs.length ≤ fuel := transcriptCode_length_le _ _ _ _
  have hfb_lt : (st.2.1 ++ qs).length < blk.length := by
    rw [List.length_append, FreshBlock.candidates_length]; dsimp only [M]; omega
  obtain ⟨q_ch, hfc⟩ := FiniteOracleStages.freshChoice_exists blk (st.2.1 ++ qs)
    (FreshBlock.candidates_nodup n M hM_lt) hfb_lt
  obtain ⟨hq_blk, hq_nfb⟩ := FiniteOracleStages.freshChoice_sound blk (st.2.1 ++ qs) hfc
  have heval_final : evalCode e (allClockFamily p) xs fuel = some b₀ := by
    rw [← hev, evalCode_corresponds, evalCode_corresponds]
    refine OracleFuel.eval_eq_of_transcript_agreement _ _ _ _ _ fun q hq => ?_
    have hq' : q ∈ qs := by simpa [qs, transcriptCode_corresponds] using hq
    rw [allClockFamily_eq_finalOracle hp,
      OracleLimit.finalOracle_agrees_frozen b0 (stagePlan p hp) List.length
        (stagePlan_lengthGuard hp) (s + 1) q (hqs_sub q hq'),
      hsync_s1.1]
    dsimp only [itC, OracleLimit.iterate]
    cases hb₀ : b₀
    · have hstep_ins : (stepCoded p s st).1 = st.1 ++ [q_ch] := by
        unfold stepCoded; so [hp0, ↓reduceIte, e, m, n, fuel, M, xs, hfresh, Bool.false_eq_true, hev, hb₀, qs, blk, hfc]
      have hne : q ≠ q_ch := fun heq => hq_nfb (List.mem_append_right _ (heq ▸ hq'))
      rw [hstep_ins]; simp [finiteOracle, hne]
    · have hstep_ins : (stepCoded p s st).1 = st.1 := by
        unfold stepCoded; so [hp0, ↓reduceIte, e, m, n, fuel, M, xs, hfresh, Bool.false_eq_true, hev, hb₀]
      rw [hstep_ins]
  have hsub1 : n - 1 = m := by omega
  refine ⟨by simpa only [hsub1] using heval_final, ?_⟩
  cases hb₀ : b₀
  · so [hb₀, Bool.false_eq_true, false_iff, Classical.not_not]
    obtain ⟨z, hz_len, hq_eq⟩ := FreshBlock.candidate_in_block n M q_ch hq_blk
    rw [OracleCircuitFresh.input, testCircuit_sat]
    refine ⟨z, hz_len, ?_⟩
    have hq_frz : q_ch ∈ (OracleLimit.states b0 (stagePlan p hp) (s + 1)).current.frozen := by
      rw [hsync_s1.2.1, hstep_frz]; simp [hq_blk]
    rw [← hq_eq, allClockFamily_eq_finalOracle hp,
      OracleLimit.finalOracle_agrees_frozen b0 (stagePlan p hp) List.length
        (stagePlan_lengthGuard hp) (s + 1) q_ch hq_frz,
      hsync_s1.1]
    dsimp only [itC, OracleLimit.iterate]
    have hstep_ins : (stepCoded p s st).1 = st.1 ++ [q_ch] := by
      unfold stepCoded; so [hp0, ↓reduceIte, e, m, n, fuel, M, xs, hfresh, Bool.false_eq_true, hev, hb₀, qs, blk, hfc]
    rw [hstep_ins]; simp [finiteOracle]
  · so [hb₀, true_iff]
    rw [OracleCircuitFresh.input, testCircuit_sat]
    rintro ⟨z, hz_len, htrue⟩
    set w := true :: z with hw_def
    have hw_len : w.length = n + 1 := by simp [hw_def, hz_len]
    have hstep_ins : (itC p (s + 1)).1 = st.1 := by
      change (stepCoded p s st).1 = st.1
      unfold stepCoded; so [hp0, ↓reduceIte, e, m, n, fuel, M, xs, hfresh, Bool.false_eq_true, hev, hb₀]
    have hfrz_s1_ge : n + 1 ≤ (itC p (s + 1)).2.1.length := by
      rw [hstep_frz, List.length_append, List.length_append, FreshBlock.candidates_length]
      dsimp only [M, fuel, n]; omega
    have hno_ins : ∀ k, w ∉ (itC p k).1 := by
      intro k
      rcases Nat.lt_or_ge k (s + 1) with hlt | hge
      · intro hmem
        have hmem_s := iterate_ins_mono p (Nat.le_of_lt_succ hlt) hmem
        have hle : w.length ≤ st.2.1.length := (hsync_s.2.2.2.2 w hmem_s).2.2
        dsimp only [n, m] at hw_len; omega
      · induction k, hge using Nat.le_induction with
        | base =>
            rw [hstep_ins]; intro hmem
            have hle : w.length ≤ st.2.1.length := (hsync_s.2.2.2.2 w hmem).2.2
            dsimp only [n, m] at hw_len; omega
        | succ k hge ih =>
            intro hmem
            rcases stepCoded_mem_ins hmem with hprev | hlen_eq
            · exact ih hprev
            · have hfrz_ge := Nat.le_trans hfrz_s1_ge (iterate_frz_len_mono p hge)
              dsimp only [itC] at hfrz_ge; omega
    have hno_w := hno_ins (w.length + 1)
    have hfalse : allClockFamily p w = false := by
      unfold allClockFamily OracleLimit.boundedMembership readCoded finiteOracle
      rw [Bool.or_eq_false_iff]
      exact ⟨by rw [hw_def]; exact bstar_prefix_one z,
        Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hno_w)⟩
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

private theorem exists_firing_stage_of_mem_marked {p : Nat} (hp : 0 < p) {t : Nat} {e : Nat}
    (hmem : e ∈ (itC p t).2.2) :
    ∃ s < t, s % p = e ∧
      (itC p s).2.2.contains e = false ∧
      ∃ b₀, evalCode e (fB (itC p s).1)
        (ocIn ((p + s + (itC p s).2.1.length + 2) + 1))
        (2 ^ (p + s + (itC p s).2.1.length + 2)) = some b₀ := by
  induction t with
  | zero => simp [OracleLimit.iterate, initialCoded] at hmem
  | succ t ih =>
      set st := itC p t; change e ∈ (stepCoded p t st).2.2 at hmem
      have hp0 : p ≠ 0 := Nat.ne_of_gt hp
      by_cases hprev : e ∈ st.2.2
      · obtain ⟨s, hst, hmod, hfr, hb⟩ := ih hprev
        exact ⟨s, Nat.lt_succ_of_lt hst, hmod, hfr, hb⟩
      · unfold stepCoded at hmem
        so [hp0, ↓reduceIte] at hmem
        by_cases hcont : st.2.2.contains (t % p) = true
        · so [hcont, ↓reduceIte] at hmem; exact False.elim (hprev hmem)
        · have hcont_f : st.2.2.contains (t % p) = false := Bool.eq_false_iff.mpr hcont
          so [hcont_f, Bool.false_eq_true, ↓reduceIte] at hmem
          cases hev : evalCode (t % p) (fB st.1)
              (ocIn ((p + t + st.2.1.length + 2) + 1))
              (2 ^ (p + t + st.2.1.length + 2)) with
          | none => rw [hev] at hmem; exact False.elim (hprev hmem)
          | some b₀ =>
              rw [hev] at hmem
              so [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with hmem | rfl
              · exact False.elim (hprev hmem)
              · exact ⟨t, Nat.lt_succ_self t, rfl, hcont_f, b₀, hev⟩

/-- External raw-program defeat for any fixed polynomial clock `(c, k)` on `Nat`. -/
theorem allClockFamily_defeats_program_and_bound {p e : Nat} (hp : 1 ≤ p) (he : e < p) (c k : Nat) :
    ¬ ∀ x : Word, ∃ b : Bool,
      evalCode e (allClockFamily p) x (c * (x.length + 1) ^ k) = some b ∧
      (b = true ↔ OracleCircuit.Sat (allClockFamily p) x) := by
  intro hcorr
  have hp0 : 0 < p := hp
  obtain ⟨t_stab, hstab⟩ := OracleLimit.states_stabilize b0 (stagePlan p hp0)
  let N : Nat := max t_stab (circuitClockThreshold (V := Nat) c k)
  let s : Nat := e + N * p
  have hs_mod : s % p = e := by
    dsimp only [s]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  have hN_le_s : N ≤ s := by
    have : N * 1 ≤ N * p := Nat.mul_le_mul_left N hp
    dsimp only [s]; omega
  have ht_le_s : t_stab ≤ s := Nat.le_trans (Nat.le_max_left _ _) hN_le_s
  set st_s := itC p s
  set m_s := p + s + st_s.2.1.length + 2
  set n_s := m_s + 1
  set xs_s := ocIn n_s
  have horacle_s : fB st_s.1 = allClockFamily p := by
    funext q
    rw [allClockFamily_eq_finalOracle hp0,
      congrFun (OracleLimit.finalOracle_eq_stable b0 (stagePlan p hp0) List.length
        (stagePlan_lengthGuard hp0) t_stab hstab) q,
      ← hstab s ht_le_s, (iterate_sync_states hp0 s).1]
  have hthresh : circuitClockThreshold (V := Nat) c k ≤ m_s := by
    have : circuitClockThreshold (V := Nat) c k ≤ N := Nat.le_max_right _ _
    dsimp only [m_s]; omega
  have hdom_nat : c * (xs_s.length + 1) ^ k < 2 ^ m_s :=
    circuit_clock_lt_exp_nat hthresh
  obtain ⟨b_big, hbig_eval, _⟩ := hcorr xs_s
  have hev_s : evalCode (s % p) (fB st_s.1) xs_s (2 ^ m_s) = some b_big := by
    rw [hs_mod, horacle_s]
    exact evalCode_mono (Nat.le_of_lt hdom_nat) hbig_eval
  have hplan_s : stagePlan p hp0 s = some (⟨s % p, Nat.mod_lt s hp0⟩,
      ClockedOracle.projectStage (OracleFuel.stage (machine (decodeProgram (s % p))) (2 ^ m_s)
        (initial xs_s) (fbC n_s (st_s.2.1.length + 2 ^ m_s)))) := by
    simp [stagePlan, st_s, m_s, n_s, xs_s, hev_s]
  have hmarked_fin : (⟨e, he⟩ : Fin p) ∈ (OracleLimit.states b0 (stagePlan p hp0) t_stab).marked := by
    have hm := OracleLimit.event_after_stability_marked b0 (stagePlan p hp0)
      t_stab s ht_le_s hstab ⟨s % p, Nat.mod_lt s hp0⟩ _ hplan_s
    have hfeq : (⟨s % p, Nat.mod_lt s hp0⟩ : Fin p) = ⟨e, he⟩ := Fin.ext hs_mod
    rwa [hfeq] at hm
  have hmarked_list : e ∈ (itC p t_stab).2.2 := by
    rw [(iterate_sync_states hp0 t_stab).2.2.2.1, List.mem_reverse, List.mem_map]
    exact ⟨⟨e, he⟩, hmarked_fin, rfl⟩
  obtain ⟨s₀, _, hs₀_mod, hfresh₀, b₀, hev₀⟩ := exists_firing_stage_of_mem_marked hp0 hmarked_list
  have hev₀' : evalCode (s₀ % p) (fB (itC p s₀).1)
      (ocIn ((p + s₀ + (itC p s₀).2.1.length + 2) + 1))
      (2 ^ (p + s₀ + (itC p s₀).2.1.length + 2)) = some b₀ := by
    simpa only [hs₀_mod] using hev₀
  obtain ⟨hf_eval, hf_iff⟩ := firing_stage_defeats hp0 (by simpa only [hs₀_mod] using hfresh₀) hev₀'
  rw [hs₀_mod] at hf_eval
  let xs₀ := ocIn ((p + s₀ + (itC p s₀).2.1.length + 2) + 1)
  obtain ⟨b₁, hc_eval, hc_iff⟩ := hcorr xs₀
  have hb_eq : b₀ = b₁ := evalCode_unique hf_eval hc_eval
  subst hb_eq
  dsimp only [xs₀] at hc_iff
  cases b₀ <;> simp_all

/-- External raw-program all-clock defeat: for every `p ≥ 1` and `e < p`, no polynomial clock
`(c, k)` allows raw program `e` to decide `OracleCircuit.Sat (allClockFamily p)`. -/
theorem allClockFamily_defeats_all_clocks {p e : Nat} (hp : 1 ≤ p) (he : e < p) :
    ¬ ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
      evalCode e (allClockFamily p) x (c * (x.length + 1) ^ k) = some b ∧
      (b = true ↔ OracleCircuit.Sat (allClockFamily p) x) := by
  rintro ⟨c, k, h⟩
  exact allClockFamily_defeats_program_and_bound hp he c k h

/-! ## Section 3: `𝗜𝚺₁` Stage Blueprint, `allClockFamilyDef`, `Nat` Correspondence & Prefix Agreement -/

section InternalStage
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticOracleCore
open PNP.WordNormalization PNP.ArithmeticCircuitClosure PNP.ArithmeticPowerLaws

section Helpers
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Internal HFS sequence concatenation `u ++ v` via `concatSeqIter`. -/
noncomputable def appendSeq (u v : V) : V := concatSeqIter u v (lh v)

/-- Parameterized `𝚺ᴬ₁` definition builder for `appendSeq`. -/
def appendSeqDefOf (CSDef : S1 4) : S1 3 := .mkSigma
  “w u v. ∃ lv, !lhDef lv v ∧ !CSDef w lv u v”

/-- Concrete `𝚺ᴬ₁` definition of `appendSeq`. -/
def appendSeqDef : S1 3 := appendSeqDefOf concatSeqIterDef

/-- Evaluation equivalence for `appendSeqDef` in `V`. -/
@[simp] theorem appendSeqDef_eval (w u v : V) :
    appendSeqDef.val.Evalb ![w, u, v] ↔ w = appendSeq u v := evalOf1 concatSeqIter_defined appendSeqDefOf fun _ _ => by unfold appendSeqDefOf appendSeq; eval_sigma; exact ex1_iff

instance appendSeq_defined : 𝚺ᴬ₁-Function₂[V] appendSeq via appendSeqDef :=
  def2 appendSeqDef_eval
instance appendSeq_definable : 𝚺ᴬ₁-Function₂[V] appendSeq := appendSeq_defined.to_definable

/-- `appendSeq u v` is a valid HFS sequence whenever `u` is. -/
theorem appendSeq_seq {u : V} (hu : Seq u) (v : V) : Seq (appendSeq u v) :=
  concatSeqIter_seq hu v (lh v)

/-- Length of `appendSeq u v` equals `lh u + lh v`. -/
@[simp] theorem appendSeq_lh {u : V} (hu : Seq u) (v : V) : lh (appendSeq u v) = lh u + lh v :=
  concatSeqIter_lh hu v (lh v)

/-- Indexing `appendSeq u v` at `i < lh u` returns `znth u i`. -/
theorem appendSeq_znth_left {u : V} (hu : Seq u) (v : V) {i : V} (hi : i < lh u) :
    znth (appendSeq u v) i = znth u i :=
  concatSeqIter_znth_left hu v (lh v) i hi

/-- Indexing `appendSeq u v` at `lh u + j` (`j < lh v`) returns `znth v j`. -/
theorem appendSeq_znth_right {u : V} (hu : Seq u) (v : V) {j : V} (hj : j < lh v) :
    znth (appendSeq u v) (lh u + j) = znth v j :=
  concatSeqIter_znth_right hu v (lh v) j hj

/-- `TableMem (appendSeq u v) x` holds iff `TableMem u x ∨ TableMem v x`. -/
theorem tableMem_appendSeq {u v : V} (hu : Seq u) (hv : Seq v) (x : V) :
    TableMem (appendSeq u v) x ↔ TableMem u x ∨ TableMem v x := by
  have hs := appendSeq_seq hu v
  have hl := appendSeq_lh hu v
  so [TableMem, hu, hv, hs, hl, true_and]
  constructor
  · rintro ⟨i, hi, hzi⟩
    by_cases hiu : i < lh u
    · exact Or.inl ⟨i, hiu, by rwa [appendSeq_znth_left hu v hiu] at hzi⟩
    · obtain ⟨j, rfl⟩ := ex_add (not_lt.mp hiu)
      have hj : j < lh v := by
        by_contra hge
        exact not_lt_of_ge (add_le_add_right (not_lt.mp hge) (lh u)) hi
      exact Or.inr ⟨j, hj, by rwa [appendSeq_znth_right hu v hj] at hzi⟩
  · rintro (⟨i, hi, hzi⟩ | ⟨j, hj, hzj⟩)
    · exact ⟨i, lt_of_lt_of_le hi le_self_add, (appendSeq_znth_left hu v hi).trans hzi⟩
    · exact ⟨lh u + j, add_lt_add_right hj (lh u), (appendSeq_znth_right hu v hj).trans hzj⟩

/-- Internal HFS word encoding `1 :: bitsHFS n j` (`j`-th reserved candidate word of length `n + 1`). -/
noncomputable def candWordHFS (n j : V) : V := prependBit 1 (bitsHFS n j)

/-- Parameterized `𝚺ᴬ₁` definition builder for `candWordHFS`. -/
def candWordHFSDefOf (BDef : S1 3) : S1 3 := .mkSigma
  “w n j. ∃ b, !BDef b n j ∧ !prependBitDef w 1 b”

/-- Concrete `𝚺ᴬ₁` definition of `candWordHFS`. -/
def candWordHFSDef : S1 3 := candWordHFSDefOf bitsHFSDef

/-- Evaluation equivalence for `candWordHFSDef` in `V`. -/
@[simp] theorem candWordHFSDef_eval (w n j : V) :
    candWordHFSDef.val.Evalb ![w, n, j] ↔ w = candWordHFS n j := evalOf1 bitsHFS_defined candWordHFSDefOf fun _ _ => by unfold candWordHFSDefOf candWordHFS; eval_sigma; exact ex1_iff

instance candWordHFS_defined : 𝚺ᴬ₁-Function₂[V] candWordHFS via candWordHFSDef :=
  def2 candWordHFSDef_eval
instance candWordHFS_definable : 𝚺ᴬ₁-Function₂[V] candWordHFS := candWordHFS_defined.to_definable

/-- `candWordHFS n j` is a valid HFS word. -/
theorem candWordHFS_word (n j : V) : Word (candWordHFS n j) := prependBit_word 1 _

/-- Length of `candWordHFS n j` is `n + 1`. -/
@[simp] theorem candWordHFS_lh (n j : V) : lh (candWordHFS n j) = n + 1 := by
  rw [candWordHFS, prependBit_lh one_lt_two, length_of_word (bitsHFS_word n j), bitsHFS_lh, add_comm]

/-- Leading bit of `candWordHFS n j` is `1` (reserved prefix). -/
theorem candWordHFS_znth_zero (n j : V) : znth (candWordHFS n j) 0 = 1 :=
  prependBit_znth_zero one_lt_two _

/-- Injectivity of `candWordHFS n` on indices `< 2^n`. -/
theorem candWordHFS_inj_lt_exp {n j₁ j₂ : V}
    (h₁ : j₁ < Exp.exp n) (h₂ : j₂ < Exp.exp n)
    (heq : candWordHFS n j₁ = candWordHFS n j₂) : j₁ = j₂ := by
  classical
  apply mem_ext; intro i
  by_cases hi : i < n
  · have hl₁ : i < wlen (bitsHFS n j₁) := by
      rwa [length_of_word (bitsHFS_word n j₁), bitsHFS_lh]
    have hl₂ : i < wlen (bitsHFS n j₂) := by
      rwa [length_of_word (bitsHFS_word n j₂), bitsHFS_lh]
    have hz := congrArg (fun w => znth w (1 + i)) heq
    rw [candWordHFS, candWordHFS,
      prependBit_znth_succ one_lt_two _ hl₁, prependBit_znth_succ one_lt_two _ hl₂,
      norm_of_word (bitsHFS_word n j₁), norm_of_word (bitsHFS_word n j₂),
      bitsHFS_znth j₁ n i hi, bitsHFS_znth j₂ n i hi] at hz
    by_cases hm₁ : i ∈ j₁ <;> by_cases hm₂ : i ∈ j₂ <;> simp_all
  · exact iff_of_false (fun hm => hi (lt_exp_iff.mp h₁ i hm))
      (fun hm => hi (lt_exp_iff.mp h₂ i hm))

/-- Parameterized `PR.Blueprint 1` enumerating candidate words `candWordHFS n 0 .. k-1`. -/
def candidatesHFSBlueprintOf (CWDef : S1 3) : PR.Blueprint 1 where
  zero := .mkSigma “z n. z = 0”
  succ := .mkSigma “u z j n. ∃ w, !CWDef w n j ∧ !seqConsDef u z w”

/-- `PR.Construction` witnessing `candidatesHFSBlueprintOf` in `V`. -/
noncomputable def candidatesHFSConstructionOf (CWDef : S1 3)
    (hCW : 𝚺ᴬ₁-Function₂[V] candWordHFS via CWDef) :
    PR.Construction V (candidatesHFSBlueprintOf CWDef) where
  zero := fun _ => 0
  succ := fun p j z => z ⁀' candWordHFS (p 0) j
  zero_defined := .mk fun _ => by simp [candidatesHFSBlueprintOf]
  succ_defined := .mk fun _ => by simp [candidatesHFSBlueprintOf, hCW.iff]

/-- Concrete `PR.Blueprint 1` enumerating reserved candidate words. -/
def candidatesHFSBlueprint : PR.Blueprint 1 := candidatesHFSBlueprintOf candWordHFSDef
/-- Concrete `PR.Construction` for `candidatesHFSBlueprint` in `V`. -/
noncomputable def candidatesHFSConstruction : PR.Construction V candidatesHFSBlueprint :=
  candidatesHFSConstructionOf candWordHFSDef candWordHFS_defined

/-- Internal HFS sequence of the first `k` reserved candidate words of length `n + 1`. -/
noncomputable def candidatesHFSIter (n k : V) : V := candidatesHFSConstruction.result ![n] k
/-- `𝚺ᴬ₁` defining formula of `candidatesHFSIter` (argument order `k, n`). -/
def candidatesHFSIterDef : S1 3 := candidatesHFSBlueprint.resultDef
instance candidatesHFSIter_defined :
    𝚺ᴬ₁-Function₂[V] (fun k n => candidatesHFSIter n k) via candidatesHFSIterDef :=
  .mk fun _ => by simp [candidatesHFSIterDef, candidatesHFSConstruction.result_defined_iff]; rfl
/-- Reordered `𝚺ᴬ₁` defining formula of `candidatesHFSIter` (argument order `n, k`). -/
def candidatesHFSIterOrderedDef : S1 3 :=
  candidatesHFSIterDef.rew (Rew.subst ![#0, #2, #1])
instance candidatesHFSIter_ordered_defined :
    𝚺ᴬ₁-Function₂[V] candidatesHFSIter via candidatesHFSIterOrderedDef :=
  .mk fun _ => by simp [candidatesHFSIterOrderedDef]
instance candidatesHFSIter_definable : 𝚺ᴬ₁-Function₂[V] candidatesHFSIter :=
  candidatesHFSIter_ordered_defined.to_definable

/-- Internal HFS sequence of the first `M + 1` reserved candidate words of length `n + 1`. -/
noncomputable def candidatesHFS (n M : V) : V := candidatesHFSIter n (M + 1)

/-- Parameterized `𝚺ᴬ₁` definition builder for `candidatesHFS`. -/
def candidatesHFSDefOf (IDef : S1 3) : S1 3 := .mkSigma
  “z n M. !IDef z (M + 1) n”

/-- Concrete `𝚺ᴬ₁` definition of `candidatesHFS`. -/
def candidatesHFSDef : S1 3 := candidatesHFSDefOf candidatesHFSIterDef

/-- Evaluation equivalence for `candidatesHFSDef` in `V`. -/
@[simp] theorem candidatesHFSDef_eval (z n M : V) :
    candidatesHFSDef.val.Evalb ![z, n, M] ↔ z = candidatesHFS n M := evalOf1 candidatesHFSIter_defined candidatesHFSDefOf fun _ _ => by unfold candidatesHFSDefOf candidatesHFS; eval_sigma

instance candidatesHFS_defined : 𝚺ᴬ₁-Function₂[V] candidatesHFS via candidatesHFSDef :=
  def2 candidatesHFSDef_eval
instance candidatesHFS_definable : 𝚺ᴬ₁-Function₂[V] candidatesHFS := candidatesHFS_defined.to_definable

/-- Base case `candidatesHFSIter n 0 = 0`. -/
@[simp] theorem candidatesHFSIter_zero (n : V) : candidatesHFSIter n 0 = 0 :=
  candidatesHFSConstruction.result_zero ![n]
/-- Successor step appending `candWordHFS n k` to `candidatesHFSIter n k`. -/
@[simp] theorem candidatesHFSIter_succ (n k : V) :
    candidatesHFSIter n (k + 1) = candidatesHFSIter n k ⁀' candWordHFS n k :=
  candidatesHFSConstruction.result_succ ![n] k

/-- `candidatesHFSIter n k` is a valid HFS sequence. -/
theorem candidatesHFSIter_seq (n k : V) : Seq (candidatesHFSIter n k) := by
  sig1_ind k
  case zero => simp [sequence_zero]
  case succ k ih => simpa using ih.seqCons _

/-- Length of `candidatesHFSIter n k` equals `k`. -/
@[simp] theorem candidatesHFSIter_lh (n k : V) : lh (candidatesHFSIter n k) = k := by
  sig1_ind k
  case zero => simp
  case succ k ih => simp [candidatesHFSIter_seq n k, ih]

/-- Element `j < k` of `candidatesHFSIter n k` equals `candWordHFS n j`. -/
theorem candidatesHFSIter_znth (n : V) :
    ∀ k j, j < k → znth (candidatesHFSIter n k) j = candWordHFS n j := by
  intro k; pi1_ind k
  case zero => intro j hj; exact not_lt0 hj
  case succ k ih =>
    intro j hj
    have hs := candidatesHFSIter_seq n k
    have hl := candidatesHFSIter_lh n k
    rcases lt_sc hj with hlt | rfl
    · rw [candidatesHFSIter_succ, znth_append_old hs (hl.symm ▸ hlt)]; exact ih j hlt
    · rw [candidatesHFSIter_succ]; simpa [hl] using znth_append_last hs (candWordHFS n j)

/-- `candidatesHFS n M` is a valid HFS sequence. -/
theorem candidatesHFS_seq (n M : V) : Seq (candidatesHFS n M) := candidatesHFSIter_seq n (M + 1)
/-- Length of `candidatesHFS n M` equals `M + 1`. -/
@[simp] theorem candidatesHFS_lh (n M : V) : lh (candidatesHFS n M) = M + 1 :=
  candidatesHFSIter_lh n (M + 1)
/-- Element `j < M + 1` of `candidatesHFS n M` equals `candWordHFS n j`. -/
theorem candidatesHFS_znth (n M : V) {j : V} (hj : j < M + 1) :
    znth (candidatesHFS n M) j = candWordHFS n j :=
  candidatesHFSIter_znth n (M + 1) j hj

/-- `PR.Blueprint 2` scanning a candidate block `blk` for the first word absent from forbidden table `fb`. -/
def freshChoiceBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z blk fb. z = 0”
  succ := .mkSigma “u z j blk fb. ∃ c, !znthDef c blk j ∧
    ((z ≠ 0 ∧ u = z) ∨
     (z = 0 ∧ ¬!tableMemDef fb c ∧ u = c + 1) ∨
     (z = 0 ∧ !tableMemDef fb c ∧ u = 0))”

open scoped Classical in
/-- Step function for `freshChoiceBlueprint`: preserves first found `w + 1`, else checks `¬TableMem fb blk[j]`. -/
noncomputable def freshChoiceStep (blk fb j z : V) : V :=
  if z ≠ 0 then z
  else if ¬TableMem fb (znth blk j) then znth blk j + 1
  else 0

open scoped Classical in
/-- `PR.Construction` witnessing `freshChoiceBlueprint` in `V`. -/
noncomputable def freshChoiceConstruction : PR.Construction V freshChoiceBlueprint where
  zero := fun _ => 0
  succ := fun p j z => freshChoiceStep (p 0) (p 1) j z
  zero_defined := .mk fun _ => by simp [freshChoiceBlueprint]
  succ_defined := .mk fun v => by
    simp [freshChoiceBlueprint, freshChoiceStep]
    by_cases hz : v 1 = 0 <;> by_cases ht : TableMem (v 4) (znth (v 3) (v 2)) <;> simp [hz, ht]

/-- Prefix scan result of `freshChoiceConstruction` over the first `k` entries of `blk`. -/
noncomputable def freshChoiceIter (blk fb k : V) : V :=
  freshChoiceConstruction.result ![blk, fb] k
/-- `𝚺ᴬ₁` defining formula of `freshChoiceIter` (argument order `k, blk, fb`). -/
def freshChoiceIterDef : S1 4 := freshChoiceBlueprint.resultDef
instance freshChoiceIter_defined :
    𝚺ᴬ₁-Function₃[V] (fun k blk fb => freshChoiceIter blk fb k) via freshChoiceIterDef :=
  .mk fun _ => by simp [freshChoiceIterDef, freshChoiceConstruction.result_defined_iff]; rfl
/-- Reordered `𝚺ᴬ₁` defining formula of `freshChoiceIter` (argument order `blk, fb, k`). -/
def freshChoiceIterOrderedDef : S1 4 :=
  freshChoiceIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance freshChoiceIter_ordered_defined :
    𝚺ᴬ₁-Function₃[V] freshChoiceIter via freshChoiceIterOrderedDef :=
  .mk fun _ => by simp [freshChoiceIterOrderedDef]
instance freshChoiceIter_definable : 𝚺ᴬ₁-Function₃[V] freshChoiceIter :=
  freshChoiceIter_ordered_defined.to_definable

/-- Full scan over `blk` returning `w + 1` for the first word `w ∉ fb`, or `0` if none exists. -/
noncomputable def freshChoiceHFS (blk fb : V) : V := freshChoiceIter blk fb (lh blk)

/-- Parameterized `𝚺ᴬ₁` definition builder for `freshChoiceHFS`. -/
def freshChoiceHFSDefOf (FCIDef : S1 4) : S1 3 := .mkSigma
  “r blk fb. ∃ lb, !lhDef lb blk ∧ !FCIDef r lb blk fb”

/-- Concrete `𝚺ᴬ₁` definition of `freshChoiceHFS`. -/
def freshChoiceHFSDef : S1 3 := freshChoiceHFSDefOf freshChoiceIterDef

/-- Evaluation equivalence for `freshChoiceHFSDef` in `V`. -/
@[simp] theorem freshChoiceHFSDef_eval (r blk fb : V) :
    freshChoiceHFSDef.val.Evalb ![r, blk, fb] ↔ r = freshChoiceHFS blk fb := evalOf1 freshChoiceIter_defined freshChoiceHFSDefOf fun _ _ => by unfold freshChoiceHFSDefOf freshChoiceHFS; eval_sigma; exact ex1_iff

instance freshChoiceHFS_defined : 𝚺ᴬ₁-Function₂[V] freshChoiceHFS via freshChoiceHFSDef :=
  def2 freshChoiceHFSDef_eval
instance freshChoiceHFS_definable : 𝚺ᴬ₁-Function₂[V] freshChoiceHFS := freshChoiceHFS_defined.to_definable

/-- Base case `freshChoiceIter blk fb 0 = 0`. -/
@[simp] theorem freshChoiceIter_zero (blk fb : V) : freshChoiceIter blk fb 0 = 0 := by
  simp [freshChoiceIter, freshChoiceConstruction]
/-- Successor step for `freshChoiceIter blk fb (k + 1)`. -/
@[simp] theorem freshChoiceIter_succ (blk fb k : V) :
    freshChoiceIter blk fb (k + 1) = freshChoiceStep blk fb k (freshChoiceIter blk fb k) := by
  simp [freshChoiceIter, freshChoiceConstruction]

private def FreshChoiceSpecRel (k blk fb : V) : Prop :=
  (freshChoiceIter blk fb k = 0 ∧ ∀ j < k, TableMem fb (znth blk j)) ∨
    ∃ j < k, freshChoiceIter blk fb k = znth blk j + 1 ∧ ¬TableMem fb (znth blk j) ∧
      ∀ i < j, TableMem fb (znth blk i)

private def freshChoiceSpecRelDefOf (FCIDef : S1 4) : S1 3 := .mkSigma
  “k blk fb. (!FCIDef 0 k blk fb ∧ ∀ j < k, ∃ c, !znthDef c blk j ∧ !tableMemDef fb c) ∨
    ∃ j < k, ∃ c, !znthDef c blk j ∧ !FCIDef (c + 1) k blk fb ∧ ¬!tableMemDef fb c ∧
      ∀ i < j, ∃ ci, !znthDef ci blk i ∧ !tableMemDef fb ci”

private def freshChoiceSpecRelDef : S1 3 :=
  freshChoiceSpecRelDefOf freshChoiceIterDef

private theorem freshChoiceSpecRelDef_eval (k blk fb : V) :
    freshChoiceSpecRelDef.val.Evalb ![k, blk, fb] ↔ FreshChoiceSpecRel k blk fb := by
  refine evalOf1 freshChoiceIter_defined freshChoiceSpecRelDefOf fun _ _ => by
    unfold freshChoiceSpecRelDefOf FreshChoiceSpecRel; eval_sigma
    exact or_congr (and_congr eq_comm (forall_congr' fun _ => imp_congr_right fun _ => ⟨fun h => h.elim fun _ h => h.1 ▸ h.2, fun h => ⟨_, rfl, h⟩⟩))
      (exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun h => h.elim fun _ h => ⟨h.2.1.symm.trans (congrArg (· + 1) h.1), h.1 ▸ h.2.2.1, fun i hi => (h.2.2.2 i hi).elim fun _ hc => hc.1 ▸ hc.2⟩,
         fun h => ⟨_, rfl, h.1.symm, h.2.1, fun i hi => ⟨_, rfl, h.2.2 i hi⟩⟩⟩)

private instance freshChoiceSpecRel_defined :
    𝚺ᴬ₁-Relation₃[V] FreshChoiceSpecRel via freshChoiceSpecRelDef := defR3_1 freshChoiceSpecRelDef_eval

private instance freshChoiceSpecRel_definable : 𝚺ᴬ₁-Relation₃[V] FreshChoiceSpecRel :=
  freshChoiceSpecRel_defined.to_definable

/-- Complete specification of `freshChoiceIter blk fb k`: either all entries `< k` are in `fb`, or the least fresh entry is returned `+ 1`. -/
theorem freshChoiceIter_spec (blk fb : V) :
    ∀ k, (freshChoiceIter blk fb k = 0 ∧ ∀ j < k, TableMem fb (znth blk j)) ∨
      ∃ j < k, freshChoiceIter blk fb k = znth blk j + 1 ∧ ¬TableMem fb (znth blk j) ∧
        ∀ i < j, TableMem fb (znth blk i) := by
  classical
  intro k
  change FreshChoiceSpecRel k blk fb
  sig1_ind k
  case zero =>
    exact Or.inl ⟨by simp, fun j hj => not_lt0 hj⟩
  case succ k ih =>
    unfold FreshChoiceSpecRel at ih ⊢
    rw [freshChoiceIter_succ]
    rcases ih with ⟨hz0, hall⟩ | ⟨j, hj, hzj, hnm, hprev⟩
    · by_cases ht : TableMem fb (znth blk k)
      · refine Or.inl ⟨by simp [freshChoiceStep, hz0, ht], fun j hj => ?_⟩
        rcases lt_sc hj with hlt | rfl
        · exact hall j hlt
        · exact ht
      · exact Or.inr ⟨k, lt_add_one k, by simp [freshChoiceStep, hz0, ht], ht, hall⟩
    · refine Or.inr ⟨j, lt_trans hj (lt_add_one k), ?_, hnm, hprev⟩
      have hne : freshChoiceIter blk fb k ≠ 0 := by rw [hzj]; simp
      simp [freshChoiceStep, hne, hzj]

/-- Soundness of `freshChoiceHFS`: returning `w + 1` guarantees `w` is an entry of `blk` not in `fb`. -/
theorem freshChoiceHFS_sound {blk fb w : V} (h : freshChoiceHFS blk fb = w + 1) :
    ∃ j < lh blk, w = znth blk j ∧ ¬TableMem fb w := by
  rcases freshChoiceIter_spec blk fb (lh blk) with ⟨hz0, _⟩ | ⟨j, hj, hzj, hnm, _⟩
  · rw [freshChoiceHFS, hz0] at h; exact False.elim (zero_ne_add_one w h)
  · rw [freshChoiceHFS, hzj] at h
    have hw : znth blk j = w := add_right_cancel h
    exact ⟨j, hj, hw.symm, hw ▸ hnm⟩

/-- Completeness of `freshChoiceHFS`: if any entry `j < lh blk` avoids `fb`, then `freshChoiceHFS blk fb ≠ 0`. -/
theorem freshChoiceHFS_ne_zero {blk fb j : V} (hj : j < lh blk) (hnm : ¬TableMem fb (znth blk j)) :
    freshChoiceHFS blk fb ≠ 0 := by
  intro hz0
  rcases freshChoiceIter_spec blk fb (lh blk) with ⟨_, hall⟩ | ⟨_, _, hzj, _, _⟩
  · exact hnm (hall j hj)
  · rw [freshChoiceHFS, hzj] at hz0; exact zero_ne_add_one _ hz0.symm

/-- Sequence membership predicate `∃ i < lh s, znth s i = x`. -/
def SeqHas (s x : V) : Prop := ∃ i < lh s, znth s i = x

/-- Bounded `𝚺ᴬ₀` defining formula for `SeqHas`. -/
def seqHasDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “s x. ∃ l <⁺ 2 * s, !lhDef l s ∧ ∃ i < l, !znthDef x s i”

/-- Evaluation equivalence for `seqHasDef` in `V`. -/
@[simp] theorem seqHasDef_eval (s x : V) :
    seqHasDef.val.Evalb ![s, x] ↔ SeqHas s x := by
  simp [seqHasDef, SeqHas, lh_bound, eq_comm]

instance seqHas_defined : 𝚺ᴬ₀-Relation[V] SeqHas via seqHasDef := defR2_0 seqHasDef_eval
instance seqHas_definable : 𝚺ᴬ₀-Relation[V] SeqHas := seqHas_defined.to_definable

/-- Extend `ins` with the fresh word chosen by `freshChoiceHFS blk fb` (if any). -/
noncomputable def nextInsHFS (ins blk fb : V) : V :=
  let fc := freshChoiceHFS blk fb
  if fc = 0 then ins else ins ⁀' (fc - 1)

/-- Parameterized `𝚺ᴬ₁` definition builder for `nextInsHFS`. -/
def nextInsHFSDefOf (FCDef : S1 3) : S1 4 := .mkSigma
  “u ins blk fb. ∃ fc fcm ins1,
    !FCDef fc blk fb ∧ !subDef fcm fc 1 ∧ !seqConsDef ins1 ins fcm ∧
    ((fc = 0 ∧ u = ins) ∨ (fc ≠ 0 ∧ u = ins1))”

/-- Concrete `𝚺ᴬ₁` definition of `nextInsHFS`. -/
def nextInsHFSDef : S1 4 := nextInsHFSDefOf freshChoiceHFSDef

/-- Evaluation equivalence for `nextInsHFSDef` in `V`. -/
@[simp] theorem nextInsHFSDef_eval (u ins blk fb : V) :
    nextInsHFSDef.val.Evalb ![u, ins, blk, fb] ↔ u = nextInsHFS ins blk fb := evalOf1 freshChoiceHFS_defined nextInsHFSDefOf fun _ _ => by unfold nextInsHFSDefOf nextInsHFS; dsimp only; eval_sigma; ex_ite_iff

instance nextInsHFS_defined : 𝚺ᴬ₁-Function₃[V] nextInsHFS via nextInsHFSDef :=
  def3 nextInsHFSDef_eval

/-- Pair the candidate block `candidatesHFS n M` with the extended forbidden table `appendSeq frz qs`. -/
noncomputable def buildBlkFb (frz qs nM : V) : V :=
  ⟪candidatesHFS (π₁ nM) (π₂ nM), appendSeq frz qs⟫

/-- Parameterized `𝚺ᴬ₁` definition builder for `buildBlkFb`. -/
def buildBlkFbDefOf (CandDef AppDef : S1 3) : S1 4 := .mkSigma
  “bf frz qs nM. ∃ n M blk fb,
    !pi₁Def n nM ∧ !pi₂Def M nM ∧ !CandDef blk n M ∧
    !AppDef fb frz qs ∧ !pairDef bf blk fb”

/-- Concrete `𝚺ᴬ₁` definition of `buildBlkFb`. -/
def buildBlkFbDef : S1 4 := buildBlkFbDefOf candidatesHFSDef appendSeqDef

/-- Evaluation equivalence for `buildBlkFbDef` in `V`. -/
@[simp] theorem buildBlkFbDef_eval (bf frz qs nM : V) :
    buildBlkFbDef.val.Evalb ![bf, frz, qs, nM] ↔ bf = buildBlkFb frz qs nM := evalOf2 candidatesHFS_defined appendSeq_defined buildBlkFbDefOf fun _ _ _ _ => by unfold buildBlkFbDefOf buildBlkFb; eval_sigma; ex_eq_iff

instance buildBlkFb_defined : 𝚺ᴬ₁-Function₃[V] buildBlkFb via buildBlkFbDef :=
  def3 buildBlkFbDef_eval

/-- Compute updated `(ins', frz')` upon firing: freeze `blk`, and insert a fresh candidate iff the machine rejected (`ev = 1`). -/
noncomputable def firePair (ins bf ev : V) : V :=
  let frz' := appendSeq (π₂ bf) (π₁ bf)
  let ins1 := nextInsHFS ins (π₁ bf) (π₂ bf)
  if ev = 1 then ⟪ins1, frz'⟫ else ⟪ins, frz'⟫

/-- Parameterized `𝚺ᴬ₁` definition builder for `firePair`. -/
def firePairDefOf (AppDef : S1 3) (NIDef : S1 4) :
    S1 4 := .mkSigma
  “ifz ins bf ev. ∃ blk fb frz' ins1,
    !pi₁Def blk bf ∧ !pi₂Def fb bf ∧
    !AppDef frz' fb blk ∧ !NIDef ins1 ins blk fb ∧
    ((ev = 1 ∧ !pairDef ifz ins1 frz') ∨ (ev ≠ 1 ∧ !pairDef ifz ins frz'))”

/-- Concrete `𝚺ᴬ₁` definition of `firePair`. -/
def firePairDef : S1 4 := firePairDefOf appendSeqDef nextInsHFSDef

/-- Evaluation equivalence for `firePairDef` in `V`. -/
@[simp] theorem firePairDef_eval (ifz ins bf ev : V) :
    firePairDef.val.Evalb ![ifz, ins, bf, ev] ↔ ifz = firePair ins bf ev := evalOf2 appendSeq_defined nextInsHFS_defined firePairDefOf fun _ _ _ _ => by unfold firePairDefOf firePair; dsimp only; eval_sigma; ex_ite_iff

instance firePair_defined : 𝚺ᴬ₁-Function₃[V] firePair via firePairDef :=
  def3 firePairDef_eval

/-- Unpack `(nM, run)` and apply `buildBlkFb` + `firePair` to `(ins, frz)`. -/
noncomputable def fireInsFrz (ins frz nM_run : V) : V :=
  let rq := π₂ nM_run
  firePair ins (buildBlkFb frz (π₂ rq) (π₁ nM_run)) (π₁ rq)

/-- Parameterized `𝚺ᴬ₁` definition builder for `fireInsFrz`. -/
def fireInsFrzDefOf (BBFDef FPDef : S1 4) : S1 4 := .mkSigma
  “ifz ins frz nM_run. ∃ nM rq ev qs bf,
    !pi₁Def nM nM_run ∧ !pi₂Def rq nM_run ∧ !pi₁Def ev rq ∧ !pi₂Def qs rq ∧
    !BBFDef bf frz qs nM ∧ !FPDef ifz ins bf ev”

/-- Concrete `𝚺ᴬ₁` definition of `fireInsFrz`. -/
def fireInsFrzDef : S1 4 := fireInsFrzDefOf buildBlkFbDef firePairDef

/-- Evaluation equivalence for `fireInsFrzDef` in `V`. -/
@[simp] theorem fireInsFrzDef_eval (ifz ins frz nM_run : V) :
    fireInsFrzDef.val.Evalb ![ifz, ins, frz, nM_run] ↔ ifz = fireInsFrz ins frz nM_run := evalOf2 buildBlkFb_defined firePair_defined fireInsFrzDefOf fun _ _ _ _ => by unfold fireInsFrzDefOf fireInsFrz; dsimp only; eval_sigma; ex_eq_iff

instance fireInsFrz_defined : 𝚺ᴬ₁-Function₃[V] fireInsFrz via fireInsFrzDef :=
  def3 fireInsFrzDef_eval

/-- Compute stage parameters `⟪e, ⟪m, ⟪m + 1, fuel + lf⟫⟫⟫` from `(p, s, st)`. -/
noncomputable def prepStage (p s st : V) : V :=
  let lf := lh (π₁ (π₂ st))
  let m := p + s + lf + 2
  let fuel := Exp.exp m
  ⟪s % p, ⟪m, ⟪m + 1, lf + fuel⟫⟫⟫

/-- `𝚺ᴬ₁` defining formula for `prepStage`. -/
def prepStageDef : S1 4 := .mkSigma
  “pr p s st. ∃ fm frz lf e m,
    !pi₂Def fm st ∧ !pi₁Def frz fm ∧ !lhDef lf frz ∧ !remDef e s p ∧
    m = p + s + lf + 2 ∧
    ∃ fuel nM mp, !expDef fuel m ∧
    !pairDef nM (m + 1) (lf + fuel) ∧ !pairDef mp m nM ∧ !pairDef pr e mp”

/-- Evaluation equivalence for `prepStageDef` in `V`. -/
@[simp] theorem prepStageDef_eval (pr p s st : V) :
    prepStageDef.val.Evalb ![pr, p, s, st] ↔ pr = prepStage p s st := by
  unfold prepStageDef prepStage; dsimp only; eval_sigma
  exact ⟨by rintro ⟨_, _, _, _, _, h1, h2, h3, h4, h5, _, _, _, h6, h7, h8, h9⟩; rw [h9, h8, h7, h6, h5, h4, h3, h2, h1],
    fun hr => ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, _, _, _, rfl, rfl, rfl, hr⟩⟩

instance prepStage_defined : 𝚺ᴬ₁-Function₃[V] prepStage via prepStageDef :=
  def3 prepStageDef_eval

open scoped Classical in
/-- Return `1` when the current stage should be skipped (`p = 0`, `e` already marked, or machine timed out `ev = 0`), else `0`. -/
noncomputable def skipStageFlag (p mrk e_ev : V) : V :=
  if p = 0 ∨ SeqHas mrk (π₁ e_ev) ∨ π₂ e_ev = 0 then 1 else 0

/-- `𝚺ᴬ₁` defining formula for `skipStageFlag`. -/
def skipStageFlagDef : S1 4 := .mkSigma
  “fl p mrk e_ev. ∃ e ev, !pi₁Def e e_ev ∧ !pi₂Def ev e_ev ∧
    (((p = 0 ∨ !seqHasDef mrk e ∨ ev = 0) ∧ fl = 1) ∨
     (p ≠ 0 ∧ ¬!seqHasDef mrk e ∧ ev ≠ 0 ∧ fl = 0))”

/-- Evaluation equivalence for `skipStageFlagDef` in `V`. -/
@[simp] theorem skipStageFlagDef_eval (fl p mrk e_ev : V) :
    skipStageFlagDef.val.Evalb ![fl, p, mrk, e_ev] ↔ fl = skipStageFlag p mrk e_ev := by
  classical
  unfold skipStageFlagDef skipStageFlag; eval_sigma
  have aux : ∀ e ev : V, (((p = 0 ∨ SeqHas mrk e ∨ ev = 0) ∧ fl = 1) ∨ (¬p = 0 ∧ ¬SeqHas mrk e ∧ ¬ev = 0 ∧ fl = 0)) ↔
      fl = if p = 0 ∨ SeqHas mrk e ∨ ev = 0 then 1 else 0 := fun e ev => by
    simpa only [not_or, and_assoc] using ite_iff (r := fl) (a := (1 : V)) (b := 0) (P := p = 0 ∨ SeqHas mrk e ∨ ev = 0)
  exact ⟨by unfold_ex_bwd; exact (aux _ _).mp (by assumption), by intro hr; intro_ex_eqs; exact (aux _ _).mpr hr⟩

instance skipStageFlag_defined : 𝚺ᴬ₁-Function₃[V] skipStageFlag via skipStageFlagDef :=
  def3 skipStageFlagDef_eval

/-- Pack updated `(ins', frz')` with `mrk ⁀' e` into a 3-component coded stage state. -/
noncomputable def packFired (ifz mrk e : V) : V :=
  ⟪π₁ ifz, ⟪π₂ ifz, mrk ⁀' e⟫⟫

/-- `𝚺ᴬ₁` defining formula for `packFired`. -/
def packFiredDef : S1 4 := .mkSigma
  “u ifz mrk e. ∃ ins' frz' mrk' fm',
    !pi₁Def ins' ifz ∧ !pi₂Def frz' ifz ∧
    !seqConsDef mrk' mrk e ∧ !pairDef fm' frz' mrk' ∧ !pairDef u ins' fm'”

/-- Evaluation equivalence for `packFiredDef` in `V`. -/
@[simp] theorem packFiredDef_eval (u ifz mrk e : V) :
    packFiredDef.val.Evalb ![u, ifz, mrk, e] ↔ u = packFired ifz mrk e := by
  unfold packFiredDef packFired; eval_sigma; ex_eq_iff

instance packFired_defined : 𝚺ᴬ₁-Function₃[V] packFired via packFiredDef :=
  def3 packFiredDef_eval

/-- Apply `fireInsFrz` to the `(ins, frz)` projections of `st`. -/
noncomputable def runFireOnSt (st nM run : V) : V :=
  fireInsFrz (π₁ st) (π₁ (π₂ st)) ⟪nM, run⟫

/-- Parameterized `𝚺ᴬ₁` definition builder for `runFireOnSt`. -/
def runFireOnStDefOf (FIFDef : S1 4) : S1 4 := .mkSigma
  “ifz st nM run. ∃ ins fm frz nM_run,
    !pi₁Def ins st ∧ !pi₂Def fm st ∧ !pi₁Def frz fm ∧
    !pairDef nM_run nM run ∧ !FIFDef ifz ins frz nM_run”

/-- Concrete `𝚺ᴬ₁` definition of `runFireOnSt`. -/
def runFireOnStDef : S1 4 := runFireOnStDefOf fireInsFrzDef

/-- Evaluation equivalence for `runFireOnStDef` in `V`. -/
@[simp] theorem runFireOnStDef_eval (ifz st nM run : V) :
    runFireOnStDef.val.Evalb ![ifz, st, nM, run] ↔ ifz = runFireOnSt st nM run := evalOf1 fireInsFrz_defined runFireOnStDefOf fun _ _ => by unfold runFireOnStDefOf runFireOnSt; eval_sigma; ex_eq_iff

instance runFireOnSt_defined : 𝚺ᴬ₁-Function₃[V] runFireOnSt via runFireOnStDef :=
  def3 runFireOnStDef_eval

/-- Extract the `(n, M)` pair from a prepared stage bundle `prep`. -/
noncomputable def prepNMPair (prep : V) : V := π₂ (π₂ prep)

/-- `𝚺ᴬ₁` defining formula for `prepNMPair`. -/
def prepNMPairDef : S1 2 := .mkSigma
  “nM prep. ∃ mp, !pi₂Def mp prep ∧ !pi₂Def nM mp”

/-- Evaluation equivalence for `prepNMPairDef` in `V`. -/
@[simp] theorem prepNMPairDef_eval (nM prep : V) :
    prepNMPairDef.val.Evalb ![nM, prep] ↔ nM = prepNMPair prep := by
  simp [prepNMPairDef, prepNMPair]

instance prepNMPair_defined : 𝚺ᴬ₁-Function₁[V] prepNMPair via prepNMPairDef :=
  def1 prepNMPairDef_eval

/-- Extract the `marked` sequence from a coded stage state `st`. -/
noncomputable def stMrk (st : V) : V := π₂ (π₂ st)

/-- `𝚺ᴬ₁` defining formula for `stMrk`. -/
def stMrkDef : S1 2 := .mkSigma
  “mrk st. ∃ fm, !pi₂Def fm st ∧ !pi₂Def mrk fm”

/-- Evaluation equivalence for `stMrkDef` in `V`. -/
@[simp] theorem stMrkDef_eval (mrk st : V) :
    stMrkDef.val.Evalb ![mrk, st] ↔ mrk = stMrk st := by
  simp [stMrkDef, stMrk]

instance stMrk_defined : 𝚺ᴬ₁-Function₁[V] stMrk via stMrkDef :=
  def1 stMrkDef_eval

/-- Construct the new stage state when a stage fires. -/
noncomputable def firedState (st pr_run : V) : V :=
  let prep := π₁ pr_run
  let run := π₂ pr_run
  let ifz := runFireOnSt st (prepNMPair prep) run
  packFired ifz (stMrk st) (π₁ prep)

/-- Parameterized `𝚺ᴬ₁` definition builder for `firedState`. -/
def firedStateDefOf (RFDef : S1 4) : S1 3 := .mkSigma
  “u st pr_run. ∃ prep run nM ifz e mrk,
    !pi₁Def prep pr_run ∧ !pi₂Def run pr_run ∧ !prepNMPairDef nM prep ∧
    !RFDef ifz st nM run ∧ !pi₁Def e prep ∧ !stMrkDef mrk st ∧
    !packFiredDef u ifz mrk e”

/-- Concrete `𝚺ᴬ₁` definition of `firedState`. -/
def firedStateDef : S1 3 := firedStateDefOf runFireOnStDef

/-- Evaluation equivalence for `firedStateDef` in `V`. -/
@[simp] theorem firedStateDef_eval (u st pr_run : V) :
    firedStateDef.val.Evalb ![u, st, pr_run] ↔ u = firedState st pr_run := evalOf1 runFireOnSt_defined firedStateDefOf fun _ _ => by unfold firedStateDefOf firedState; dsimp only; eval_sigma; ex_eq_iff

instance firedState_defined : 𝚺ᴬ₁-Function₂[V] firedState via firedStateDef :=
  def2 firedStateDef_eval

/-- Extract `(e, ev)` from `(prep, run)`. -/
noncomputable def prRunEEv (pr_run : V) : V :=
  ⟪π₁ (π₁ pr_run), π₁ (π₂ pr_run)⟫

/-- `𝚺ᴬ₁` defining formula for `prRunEEv`. -/
def prRunEEvDef : S1 2 := .mkSigma
  “e_ev pr_run. ∃ prep run e ev,
    !pi₁Def prep pr_run ∧ !pi₂Def run pr_run ∧
    !pi₁Def e prep ∧ !pi₁Def ev run ∧ !pairDef e_ev e ev”

/-- Evaluation equivalence for `prRunEEvDef` in `V`. -/
@[simp] theorem prRunEEvDef_eval (e_ev pr_run : V) :
    prRunEEvDef.val.Evalb ![e_ev, pr_run] ↔ e_ev = prRunEEv pr_run := by
  unfold prRunEEvDef prRunEEv; eval_sigma; ex_eq_iff

instance prRunEEv_defined : 𝚺ᴬ₁-Function₁[V] prRunEEv via prRunEEvDef :=
  def1 prRunEEvDef_eval

open scoped Classical in
/-- Apply one stage transition: leave `st` unchanged if `skipStageFlag = 1`, else return `firedState st pr_run`. -/
noncomputable def applyStage (p st pr_run : V) : V :=
  if skipStageFlag p (stMrk st) (prRunEEv pr_run) = 1 then st
  else firedState st pr_run

/-- Parameterized `𝚺ᴬ₁` definition builder for `applyStage`. -/
def applyStageDefOf (FSDef : S1 3) : S1 4 := .mkSigma
  “u p st pr_run. ∃ mrk e_ev fl,
    !stMrkDef mrk st ∧ !prRunEEvDef e_ev pr_run ∧
    !skipStageFlagDef fl p mrk e_ev ∧
    ((fl = 1 ∧ u = st) ∨ (fl ≠ 1 ∧ !FSDef u st pr_run))”

/-- Concrete `𝚺ᴬ₁` definition of `applyStage`. -/
def applyStageDef : S1 4 := applyStageDefOf firedStateDef

/-- Evaluation equivalence for `applyStageDef` in `V`. -/
@[simp] theorem applyStageDef_eval (u p st pr_run : V) :
    applyStageDef.val.Evalb ![u, p, st, pr_run] ↔ u = applyStage p st pr_run := by
  classical
  exact evalOf1 firedState_defined applyStageDefOf fun _ _ => by unfold applyStageDefOf applyStage; eval_sigma; ex_ite_iff

instance applyStage_defined : 𝚺ᴬ₁-Function₃[V] applyStage via applyStageDef :=
  def3 applyStageDef_eval

end Helpers

section AbstractStageBlueprint

/-- Parameterized `𝚺ᴬ₁` definition builder for `stageRun` (evaluating program `e` on `testCircuitHFS (m + 1)` with fuel `2^m`). -/
def stageRunDefOf (TCDef : S1 2) (EvDef TrDef : S1 5) :
    S1 4 := .mkSigma
  “run ins e m. ∃ fuel xs ev qs,
    !expDef fuel m ∧ !TCDef xs (m + 1) ∧
    !EvDef ev ins e xs fuel ∧
    !TrDef qs ins e xs fuel ∧
    !pairDef run ev qs”

/-- Concrete `𝚺ᴬ₁` definition of `stageRun` parameterized by oracle evaluator `FBValDef`. -/
def stageRunDef (FBValDef : S1 3) : S1 4 :=
  stageRunDefOf testCircuitHFSDef (evalOracleDef FBValDef) (transcriptOracleDef FBValDef)

/-- Parameterized `PR.Blueprint 1` iterating the stage recurrence from initial state `⟪0, ⟪0, 0⟫⟫`. -/
def stageStateBlueprintOf (RunDef AppStDef : S1 4) : PR.Blueprint 1 where
  zero := .mkSigma “z p. ∃ fm, !pairDef fm 0 0 ∧ !pairDef z 0 fm”
  succ := .mkSigma “u st s p. ∃ ins prep e mp m run pr_run,
    !pi₁Def ins st ∧ !prepStageDef prep p s st ∧
    !pi₁Def e prep ∧ !pi₂Def mp prep ∧ !pi₁Def m mp ∧
    !RunDef run ins e m ∧ !pairDef pr_run prep run ∧
    !AppStDef u p st pr_run”

/-- Concrete `PR.Blueprint 1` for the stage recurrence over oracle evaluator `FBValDef`. -/
def stageStateBlueprint (FBValDef : S1 3) : PR.Blueprint 1 :=
  stageStateBlueprintOf (stageRunDef FBValDef) applyStageDef

/-- Parameterized `𝚺ᴬ₁` definition core evaluating `FBValDef` at stage `wlen q + 1`. -/
def familyValDefCore (LenDef : 𝚺ᴬ₀.Semisentence 2) (StResDef FBValDef : S1 3) :
    S1 3 := .mkSigma
  “b p q. ∃ l st ins, !LenDef l q ∧
    !StResDef st (l + 1) p ∧
    !pi₁Def ins st ∧ !FBValDef b ins q”

/-- Concrete `𝚺ᴬ₁` oracle-family formula built from `FBValDef`. -/
def familyValDefOf (FBValDef : S1 3) : S1 3 :=
  familyValDefCore WordNormalization.lengthDef (stageStateBlueprint FBValDef).resultDef FBValDef

section AbstractModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section WithFB1
variable (FBVal : V → V → V) {FBValDef : S1 3} (hFB : 𝚺ᴬ₁-Function₂[V] FBVal via FBValDef)

/-- Internal stage execution returning `⟪evalOracle, transcriptOracle⟫` for `(ins, e, m)` with fuel `2^m`. -/
noncomputable def stageRun (ins e m : V) : V :=
  let fuel := Exp.exp m
  let xs := testCircuitHFS (m + 1)
  ⟪evalOracle FBVal hFB ins e xs fuel, transcriptOracle FBVal hFB ins e xs fuel⟫

private theorem fun_eq_vec_five {α : Type*} (v : Fin 5 → α) :
    v = ![v 0, v 1, v 2, v 3, v 4] :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

/-- Evaluation equivalence for `stageRunDef` in `V`. -/
@[simp] theorem stageRunDef_eval (run ins e m : V) :
    (stageRunDef FBValDef).val.Evalb ![run, ins, e, m] ↔ run = stageRun FBVal hFB ins e m := by
  have hev := evalOracle_defined FBVal hFB
  have htr : 𝚺ᴬ₁.DefinedFunction
      (fun v : Fin 4 → V => transcriptOracle FBVal hFB (v 0) (v 1) (v 2) (v 3))
      (transcriptOracleDef FBValDef) :=
    .mk fun v => by rw [fun_eq_vec_five v]; exact transcriptOracleDef_eval FBVal hFB _ _ _ _ _
  exact evalOf3 testCircuitHFS_defined hev htr stageRunDefOf fun _ _ _ _ _ _ => by unfold stageRunDefOf stageRun; dsimp only; eval_sigma; ex_eq_iff

open scoped Classical in
/-- Internal single-stage state transition function `stepStateVal`. -/
noncomputable def stepStateVal (p s st : V) : V :=
  let prep := prepStage p s st
  let run := stageRun FBVal hFB (π₁ st) (π₁ prep) (π₁ (π₂ prep))
  applyStage p st ⟪prep, run⟫

open scoped Classical in
/-- Expanded branching equation for `stepStateVal` matching `stepCoded`. -/
theorem stepStateVal_eq (p s st : V) :
    stepStateVal FBVal hFB p s st =
      if p = 0 then st
      else
        let ins := π₁ st; let frz := π₁ (π₂ st); let mrk := π₂ (π₂ st)
        let e := s % p; let lf := lh frz; let m := p + s + lf + 2; let n := m + 1
        let fuel := Exp.exp m; let M := lf + fuel; let xs := testCircuitHFS n
        if SeqHas mrk e then st
        else
          let ev := evalOracle FBVal hFB ins e xs fuel
          if ev = 0 then st
          else
            let qs := transcriptOracle FBVal hFB ins e xs fuel
            let blk := candidatesHFS n M
            let fb := appendSeq frz qs
            let frz' := appendSeq fb blk
            let mrk' := mrk ⁀' e
            let fc := freshChoiceHFS blk fb
            let ins' := if ev = 1 then (if fc = 0 then ins else ins ⁀' (fc - 1)) else ins
            ⟪ins', ⟪frz', mrk'⟫⟫ := by
  classical
  unfold stepStateVal prepStage stageRun applyStage skipStageFlag stMrk prRunEEv
    firedState runFireOnSt prepNMPair packFired fireInsFrz firePair buildBlkFb nextInsHFS
  so [pi₁_pair, pi₂_pair]
  by_cases hp : p = 0; · simp [hp]
  by_cases hm : SeqHas (π₂ (π₂ st)) (s % p); · simp [hp, hm]
  by_cases hev : evalOracle FBVal hFB (π₁ st) (s % p) (testCircuitHFS (p + s + lh (π₁ (π₂ st)) + 2 + 1))
      (Exp.exp (p + s + lh (π₁ (π₂ st)) + 2)) = 0
  · simp [hp, hm, hev]
  · so [hp, hm, hev, or_self, ↓reduceIte, zero_ne_one]
    split_ifs <;> simp [stMrk]

open scoped Classical in
/-- Parameterized `PR.Construction` witnessing `stageStateBlueprintOf` in `V`. -/
noncomputable def stageStateConstructionOf
    (RunDef AppStDef : S1 4)
    (hRun : 𝚺ᴬ₁-Function₃[V] (stageRun FBVal hFB) via RunDef)
    (hApp : 𝚺ᴬ₁-Function₃[V] applyStage via AppStDef) :
    PR.Construction V (stageStateBlueprintOf RunDef AppStDef) where
  zero := fun _ => ⟪0, ⟪0, 0⟫⟫
  succ := fun v s st => stepStateVal FBVal hFB (v 0) s st
  zero_defined := .mk fun _ => by simp [stageStateBlueprintOf]
  succ_defined := .mk fun v => by
    unfold stageStateBlueprintOf stepStateVal; dsimp only; eval_sigma; ex_eq_iff

end WithFB1

open scoped Classical in
/-- Concrete `PR.Construction` witnessing `stageStateBlueprint FBValDef` in `V`. -/
noncomputable def stageStateConstruction (FBVal : V → V → V) (FBValDef : S1 3)
    (hFB : 𝚺ᴬ₁-Function₂[V] FBVal via FBValDef) :
    PR.Construction V (stageStateBlueprint FBValDef) :=
  stageStateConstructionOf FBVal hFB (stageRunDef FBValDef) applyStageDef
    (.mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact stageRunDef_eval FBVal hFB _ _ _ _)
    applyStage_defined

section WithFB2
variable (FBVal : V → V → V) {FBValDef : S1 3} (hFB : 𝚺ᴬ₁-Function₂[V] FBVal via FBValDef)

/-- Internal stage state after `s` steps at parameter `p` (abstract over `FBVal`). -/
noncomputable def stageStateOf (p s : V) : V :=
  (stageStateConstruction FBVal FBValDef hFB).result ![p] s

/-- Internal oracle membership bit `familyValOf p q` evaluated at stage `wlen q + 1`. -/
noncomputable def familyValOf (p q : V) : V :=
  FBVal (π₁ (stageStateOf FBVal hFB p (wlen q + 1))) q

private theorem stageStateOf_defined :
    𝚺ᴬ₁-Function₂[V] (fun s p => stageStateOf FBVal hFB p s)
      via (stageStateBlueprint FBValDef).resultDef :=
  .mk fun v => by
    simp [stageStateOf, (stageStateConstruction FBVal FBValDef hFB).result_defined_iff,
      Matrix.constant_eq_singleton]

/-- Evaluation equivalence for `familyValDefOf FBValDef` in `V`. -/
theorem familyValDefOf_eval (b p q : V) :
    (familyValDefOf FBValDef).val.Evalb ![b, p, q] ↔ b = familyValOf FBVal hFB p q := evalOf2 WordNormalization.length_defined (stageStateOf_defined FBVal hFB) (fun L S => familyValDefCore L S FBValDef) fun _ _ _ _ => by unfold familyValDefCore familyValOf; eval_sigma; ex_eq_iff

/-- `𝚺ᴬ₁`-definability of `familyValOf FBVal hFB` via `familyValDefOf FBValDef`. -/
theorem familyValOf_defined :
    𝚺ᴬ₁-Function₂[V] (familyValOf FBVal hFB) via (familyValDefOf FBValDef) :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact familyValDefOf_eval FBVal hFB _ _ _

instance stageStateOf_step_definable (p : V) :
    𝚺ᴬ₁-Function₁[V] (stageStateOf FBVal hFB p) :=
  ((stageStateConstruction FBVal FBValDef hFB).result_defined.to_definable.retractiont
    ![#0, #1, &p]).of_iff fun _ => by
      simp [stageStateOf, Matrix.constant_eq_singleton]

/-- Base case `stageStateOf p 0 = ⟪0, ⟪0, 0⟫⟫`. -/
@[simp] theorem stageStateOf_zero (p : V) :
    stageStateOf FBVal hFB p 0 = ⟪0, ⟪0, 0⟫⟫ :=
  (stageStateConstruction FBVal FBValDef hFB).result_zero ![p]

/-- Recurrence step `stageStateOf p (s + 1) = stepStateVal p s (stageStateOf p s)`. -/
@[simp] theorem stageStateOf_succ (p s : V) :
    stageStateOf FBVal hFB p (s + 1) = stepStateVal FBVal hFB p s (stageStateOf FBVal hFB p s) :=
  (stageStateConstruction FBVal FBValDef hFB).result_succ ![p] s

end WithFB2

/-! ### Structural Invariants & Prefix Agreement in `𝗜𝚺₁` -/

/-- Transcript invariant: `transcriptOracle` is a sequence of length `≤ t` whose entries match the queries of `execOracle`. -/
theorem execOracle_transcript_props (OVal : V → V → V) {OValDef : S1 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) :
    Seq (transcriptOracle OVal hO param e x t) ∧
    lh (transcriptOracle OVal hO param e x t) ≤ t ∧
    ∀ i < lh (transcriptOracle OVal hO param e x t),
      Word (znth (transcriptOracle OVal hO param e x t) i) := by
  set T : V → V := transcriptOracle OVal hO param e x
  have hT_def : 𝚺ᴬ₁-Function₁[V] T := toS1Fun1 (by unfold T transcriptOracle; exact sf_f1 (sf_f1 (sf_proj 0)))
  have hstep : ∀ k, T (k + 1) = T k ∨ ∃ q, Word q ∧ T (k + 1) = T k ⁀' q := by
    intro k
    dsimp only [T, transcriptOracle]
    rw [show execOracle OVal hO param e x (k + 1) =
        stepOracleVal OVal param e (execOracle OVal hO param e x k) from
      (execOracleConstruction OVal OValDef hO).result_succ ![e, x, param] k]
    dsimp only [stepOracleVal]
    split_ifs
    · exact Or.inr ⟨cfgQueryWord _, cfgQueryWord_word _, pi₂_pair _ _⟩
    · exact Or.inl (pi₂_pair _ _)
  have hseq : ∀ k, Seq (T k) := by
    intro k; sig1_ind k
    case zero => simp [T, transcriptOracle, execOracle, execOracleConstruction, sequence_zero]
    case succ k ih =>
      rcases hstep k with heq | ⟨q, _, hq⟩
      · simpa [heq] using ih
      · rw [hq]; exact ih.seqCons q
  have hlh : ∀ k, lh (T k) ≤ k := by
    intro k; sig1_ind k
    case zero => simp [T, transcriptOracle, execOracle, execOracleConstruction]
    case succ k ih =>
      rcases hstep k with heq | ⟨q, _, hq⟩
      · rw [heq]; exact le_trans ih (le_of_lt (lt_add_one k))
      · rw [hq, (hseq k).lh_seqCons]; exact add_le_add_left ih 1
  have hwrd : ∀ k i, i < lh (T k) → Word (znth (T k) i) := by
    intro k; pi1_ind k
    case zero =>
      intro i hi
      have hz : lh (T 0) = 0 := by simp [T, transcriptOracle, execOracle, execOracleConstruction]
      rw [hz] at hi; exact not_lt0 hi
    case succ k ih =>
      intro i hi
      rcases hstep k with heq | ⟨q, hqw, hq⟩
      · rw [heq] at hi ⊢; exact ih i hi
      · rw [hq, (hseq k).lh_seqCons] at hi
        rcases lt_sc hi with hlt | rfl
        · rw [hq, znth_append_old (hseq k) hlt]; exact ih i hlt
        · rw [hq, znth_append_last (hseq k) q]; exact hqw
  exact ⟨hseq t, hlh t, hwrd t⟩

private theorem znth_le_self (s i : V) : znth s i ≤ s := by
  by_cases h : Seq s ∧ i < lh s
  · exact le_of_lt (lt_of_mem_rng (h.1.znth h.2))
  · rw [znth_prop_not ((not_and_or.mp h).imp_right not_lt.mp)]; exact z0 s

private def StageInv (st p : V) : Prop :=
  let ins := π₁ st; let frz := π₁ (π₂ st); let mrk := π₂ (π₂ st)
  ReservedTable ins ∧ Seq frz ∧ Seq mrk ∧ lh ins ≤ lh mrk ∧
  (∀ i < lh ins, p < lh (znth ins i) ∧ lh (znth ins i) ≤ lh frz) ∧
  (∀ i < lh mrk, p ≠ 0 ∧ znth mrk i < p) ∧
  (∀ i < lh mrk, ∀ j < lh mrk, i < j → znth mrk i ≠ znth mrk j)

private def stageInvDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “st p. ∃ ins <⁺ st, ∃ fm <⁺ st, ∃ frz <⁺ fm, ∃ mrk <⁺ fm,
    !pi₁Def ins st ∧ !pi₂Def fm st ∧ !pi₁Def frz fm ∧ !pi₂Def mrk fm ∧
    !reservedTableDef ins ∧ :Seq frz ∧ :Seq mrk ∧
    ∃ li <⁺ 2 * ins, ∃ lf <⁺ 2 * frz, ∃ lm <⁺ 2 * mrk,
      !lhDef li ins ∧ !lhDef lf frz ∧ !lhDef lm mrk ∧ li ≤ lm ∧
      (∀ i < li, ∃ w <⁺ ins, ∃ lw <⁺ 2 * w, !znthDef w ins i ∧ !lhDef lw w ∧ p < lw ∧ lw ≤ lf) ∧
      (∀ i < lm, ∃ e <⁺ mrk, !znthDef e mrk i ∧ p ≠ 0 ∧ e < p) ∧
      (∀ i < lm, ∀ j < lm, i < j → ∃ ei <⁺ mrk, ∃ ej <⁺ mrk,
        !znthDef ei mrk i ∧ !znthDef ej mrk j ∧ ei ≠ ej)”

private theorem stageInvDef_eval (st p : V) :
    stageInvDef.val.Evalb ![st, p] ↔ StageInv st p := by
  unfold stageInvDef StageInv; dsimp only; eval_sigma; so [ne_eq, lt_succ_iff_le]
  set ins := π₁ st; set tail := π₂ st; set frz := π₁ tail; set mrk := π₂ tail
  set li := lh ins; set lf := lh frz; set lm := lh mrk
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, h1, h2, h3, _, _, _, _, _, _, rfl, rfl, rfl, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, fun i hi => (ex_le2 (c := lh) (znth_le_self _ _) (lh_bound _)).mp (h5 i hi),
      fun i hi => (ex_le1 (znth_le_self _ _)).mp (h6 i hi),
      fun i hi j hj hij => (ex_le2 (c := fun _ => znth mrk j) (znth_le_self _ _) (znth_le_self _ _)).mp (h7 i hi j hj hij)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨ins, pi₁_le_self _, tail, pi₂_le_self _, frz, pi₁_le_self _, mrk, pi₂_le_self _,
      rfl, rfl, rfl, rfl, h1, h2, h3, li, lh_bound _, lf, lh_bound _, lm, lh_bound _, rfl, rfl, rfl, h4,
      fun i hi => (ex_le2 (c := lh) (znth_le_self _ _) (lh_bound _)).mpr (h5 i hi),
      fun i hi => (ex_le1 (znth_le_self _ _)).mpr (h6 i hi),
      fun i hi j hj hij => (ex_le2 (c := fun _ => znth mrk j) (znth_le_self _ _) (znth_le_self _ _)).mpr (h7 i hi j hj hij)⟩

private instance stageInv_defined : 𝚺ᴬ₀-Relation[V] StageInv via stageInvDef := defR2_0 stageInvDef_eval
private instance stageInv_definable : 𝚺ᴬ₀-Relation[V] StageInv := stageInv_defined.to_definable

section WithFB3
variable (FBVal : V → V → V) {FBValDef : S1 3} (hFB : 𝚺ᴬ₁-Function₂[V] FBVal via FBValDef)

/-- At `p = 0`, `stageStateOf 0 s` stays identically `⟪0, ⟪0, 0⟫⟫` for all `s`. -/
theorem stageStateOf_zero_of_zero (s : V) :
    stageStateOf FBVal hFB 0 s = ⟪0, ⟪0, 0⟫⟫ := by
  sig1_ind s
  case zero => simp
  case succ s ih => rw [stageStateOf_succ, ih, stepStateVal_eq]; simp

/-- Global stage invariant `StageInv` preserved at every stage `s` in `V`. -/
theorem stageStateOf_inv (p s : V) :
    StageInv (stageStateOf FBVal hFB p s) p := by
  classical
  sig1_ind s
  case zero =>
    rw [stageStateOf_zero]; unfold StageInv; so [pi₁_pair, pi₂_pair]
    have hz : lh (0 : V) = 0 := lhz
    exact ⟨⟨sequence_zero, fun _ h => not_lt0 (hz ▸ h)⟩, sequence_zero, sequence_zero, by rw [hz],
      fun _ h => not_lt0 (hz ▸ h), fun _ h => not_lt0 (hz ▸ h), fun _ h => not_lt0 (hz ▸ h)⟩
  case succ s ih =>
    rw [stageStateOf_succ, stepStateVal_eq]
    by_cases hp : p = 0; · simpa [hp] using ih
    dsimp only; set st := stageStateOf FBVal hFB p s
    by_cases hm : SeqHas (π₂ (π₂ st)) (s % p); · simpa [hp, hm] using ih
    by_cases hev : evalOracle FBVal hFB (π₁ st) (s % p) (testCircuitHFS (p + s + lh (π₁ (π₂ st)) + 2 + 1)) (Exp.exp (p + s + lh (π₁ (π₂ st)) + 2)) = 0
    · simpa [hp, hm, hev] using ih
    so [hp, hm, hev, ↓reduceIte]
    rcases ih with ⟨hres, hfrz_s, hmrk_s, hl_le, hins_len, hmrk_lt, hmrk_nd⟩
    set ins := π₁ st; set frz := π₁ (π₂ st); set mrk := π₂ (π₂ st)
    set e := s % p; set lf := lh frz; set m := p + s + lf + 2; set n := m + 1
    set fuel := Exp.exp m; set M := lf + fuel; set xs := testCircuitHFS n
    set ev := evalOracle FBVal hFB ins e xs fuel; set qs := transcriptOracle FBVal hFB ins e xs fuel
    set blk := candidatesHFS n M; set fb := appendSeq frz qs; set frz' := appendSeq fb blk
    set mrk' := mrk ⁀' e; set fc := freshChoiceHFS blk fb
    set ins' := if ev = 1 then (if fc = 0 then ins else ins ⁀' (fc - 1)) else ins
    have hfb_s := appendSeq_seq hfrz_s qs; have hfrz'_s := appendSeq_seq hfb_s blk; have hmrk'_s := hmrk_s.seqCons e
    have hlf_le_frz' : lf + (M + 1) ≤ lh frz' := by
      rw [appendSeq_lh hfb_s, appendSeq_lh hfrz_s, candidatesHFS_lh]; exact add_le_add_left le_self_add _
    have hn1_le_frz' : n + 1 ≤ lh frz' := le_trans (le_trans (by
      rw [show lf + (lf + (m + 1) + 1) = (n + 1) + 2 * lf by dsimp only [n]; oring]; exact le_self_add)
      (add_le_add_right (add_le_add_left (add_le_add_right (succ_le_iff_lt.mpr (by dsimp only [fuel]; rw [← power_two_eq_exp]; exact self_lt_two_power m)) lf) 1) lf)) hlf_le_frz'
    have hlf_old : lf ≤ lh frz' := le_trans le_self_add hlf_le_frz'
    have hmrk'_lt : ∀ i < lh mrk', p ≠ 0 ∧ znth mrk' i < p := fun i hi =>
      (lt_sc (hmrk_s.lh_seqCons e ▸ hi)).elim (fun h => (znth_append_old hmrk_s h e).symm ▸ hmrk_lt i h)
        fun h => h ▸ (znth_append_last hmrk_s e).symm ▸ ⟨hp, mod_lt s (pos_iff_ne_zero.mpr hp)⟩
    have hmrk'_nd : ∀ i < lh mrk', ∀ j < lh mrk', i < j → znth mrk' i ≠ znth mrk' j := fun i _ j hj hij => by
      rcases lt_sc (hmrk_s.lh_seqCons e ▸ hj) with h | rfl
      · rw [znth_append_old hmrk_s (lt_trans hij h), znth_append_old hmrk_s h]; exact hmrk_nd i (lt_trans hij h) j h hij
      · rw [znth_append_old hmrk_s hij, znth_append_last hmrk_s e]; exact fun heq => hm ⟨i, hij, heq⟩
    have hins'_cases : ins' = ins ∨ (∃ j < M + 1, ins' = ins ⁀' candWordHFS n j) := by
      dsimp only [ins']; split_ifs with h1 h2
      · exact Or.inl rfl
      · obtain ⟨w, hfc_eq⟩ := succ_ne0 h2; obtain ⟨j, hj, hw_eq, _⟩ := freshChoiceHFS_sound hfc_eq
        rw [candidatesHFS_lh] at hj; rw [candidatesHFS_znth n M hj] at hw_eq
        exact Or.inr ⟨j, hj, by rw [hfc_eq, add_sub_self, hw_eq]⟩
      · exact Or.inl rfl
    unfold StageInv; so [pi₁_pair, pi₂_pair]
    rcases hins'_cases with heq | ⟨j, _, heq⟩
    · rw [heq]; exact ⟨hres, hfrz'_s, hmrk'_s, le_trans hl_le (hmrk_s.lh_seqCons e ▸ le_of_lt (lt_add_one _)),
        fun i hi => ⟨(hins_len i hi).1, le_trans (hins_len i hi).2 hlf_old⟩, hmrk'_lt, hmrk'_nd⟩
    · rw [heq]; have hcw_l := candWordHFS_lh n j
      have hp_lt_cw : p < lh (candWordHFS n j) := by
        rw [hcw_l, show n + 1 = p + 1 + (s + lf + 3) by dsimp only [n, m]; oring]; exact lt_of_lt_of_le (lt_add_one p) le_self_add
      refine ⟨⟨hres.1.seqCons _, fun i hi => (lt_sc (hres.1.lh_seqCons _ ▸ hi)).elim
        (fun h => (znth_append_old hres.1 h _).symm ▸ hres.2 i h)
        fun h => h ▸ (znth_append_last hres.1 _).symm ▸ ⟨candWordHFS_word n j, hcw_l ▸ lt_of_lt_of_le Arithmetic.zero_lt_one le_add_self, candWordHFS_znth_zero n j⟩⟩,
        hfrz'_s, hmrk'_s, by rw [hres.1.lh_seqCons, hmrk_s.lh_seqCons]; exact add_le_add_left hl_le 1,
        fun i hi => (lt_sc (hres.1.lh_seqCons _ ▸ hi)).elim
          (fun h => (znth_append_old hres.1 h _).symm ▸ ⟨(hins_len i h).1, le_trans (hins_len i h).2 hlf_old⟩)
          fun h => h ▸ (znth_append_last hres.1 _).symm ▸ ⟨hp_lt_cw, hcw_l ▸ hn1_le_frz'⟩, hmrk'_lt, hmrk'_nd⟩

/-- At each stage `s`, `inserted` either stays unchanged or extends by one reserved word of length `> s + p + 3`. -/
theorem stepStateVal_ins_cases (p s : V) :
    let st := stageStateOf FBVal hFB p s
    let st' := stageStateOf FBVal hFB p (s + 1)
    π₁ st' = π₁ st ∨
      ∃ j < lh (π₁ (π₂ st)) + Exp.exp (p + s + lh (π₁ (π₂ st)) + 2) + 1,
        π₁ st' = π₁ st ⁀' candWordHFS (p + s + lh (π₁ (π₂ st)) + 3) j := by
  classical
  dsimp only
  rw [stageStateOf_succ, stepStateVal_eq]
  set st := stageStateOf FBVal hFB p s
  by_cases hp : p = 0; · simp [hp]
  dsimp only
  by_cases hm : SeqHas (π₂ (π₂ st)) (s % p); · simp [hp, hm]
  set m := p + s + lh (π₁ (π₂ st)) + 2
  by_cases hev : evalOracle FBVal hFB (π₁ st) (s % p) (testCircuitHFS (m + 1)) (Exp.exp m) = 0
  · simp [hp, hm, hev]
  so [hp, hm, hev, ↓reduceIte, pi₁_pair]
  by_cases hev1 : evalOracle FBVal hFB (π₁ st) (s % p) (testCircuitHFS (m + 1)) (Exp.exp m) = 1
  · so [hev1, ↓reduceIte]
    set blk := candidatesHFS (m + 1) (lh (π₁ (π₂ st)) + Exp.exp m)
    set fb := appendSeq (π₁ (π₂ st))
      (transcriptOracle FBVal hFB (π₁ st) (s % p) (testCircuitHFS (m + 1)) (Exp.exp m))
    by_cases hfc0 : freshChoiceHFS blk fb = 0
    · simp [hfc0]
    · so [hfc0, ↓reduceIte]
      obtain ⟨w, hfc_eq⟩ := (zero_or_succ (freshChoiceHFS blk fb)).resolve_left hfc0
      obtain ⟨j, hj, hw_eq, _⟩ := freshChoiceHFS_sound hfc_eq
      rw [candidatesHFS_lh] at hj
      rw [candidatesHFS_znth _ _ hj] at hw_eq
      refine Or.inr ⟨j, hj, ?_⟩
      rw [hfc_eq, add_sub_self, hw_eq]
      congr 2; dsimp only [m]; oring
  · simp [hev1]

/-- Short-word stability: `TableMem ins q` is invariant after stage `s` for every word with `wlen q ≤ s + p + 3`. -/
theorem tableMem_stageStateOf_preserve_of_short {p s q : V}
    (hq : wlen q ≤ s + p + 3) (d : V) :
    TableMem (π₁ (stageStateOf FBVal hFB p (s + d))) q ↔
      TableMem (π₁ (stageStateOf FBVal hFB p s)) q := by
  sig1_ind d
  case zero => simp
  case succ d ih =>
    rw [← add_assoc]
    have hres := (stageStateOf_inv FBVal hFB p (s + d)).1
    rcases stepStateVal_ins_cases FBVal hFB p (s + d) with heq | ⟨j, _, hcons⟩
    · rw [heq]; exact ih
    · rw [hcons]
      have hne : candWordHFS (p + (s + d) + lh (π₁ (π₂ (stageStateOf FBVal hFB p (s + d)))) + 3) j ≠ norm q := by
        intro heq_w
        have hl := congrArg lh heq_w
        rw [candWordHFS_lh, ← WordNormalization.length] at hl
        have hgt : s + p + 3 < p + (s + d) + lh (π₁ (π₂ (stageStateOf FBVal hFB p (s + d)))) + 3 + 1 := by
          have hid : p + (s + d) + lh (π₁ (π₂ (stageStateOf FBVal hFB p (s + d)))) + 3 + 1 =
              (s + p + 3) + 1 + (d + lh (π₁ (π₂ (stageStateOf FBVal hFB p (s + d))))) := by oring
          rw [hid]; exact lt_of_lt_of_le (lt_add_one _) le_self_add
        exact not_lt_of_ge hq (hl ▸ hgt)
      exact (tm_seqCons hres.1 hne).trans ih

end WithFB3

end AbstractModel

end AbstractStageBlueprint

/-! ### Concrete Instantiation at `finiteBstarValDef` (`O(1)` Elaboration) -/

/-- Concrete `𝚺ᴬ₁` value formula `allClockFamilyValDef` instantiated at `finiteBstarValDef`. -/
def allClockFamilyValDef : S1 3 := familyValDefOf finiteBstarValDef

/-- Concrete binary arithmetic predicate `allClockFamilyDef p q` asserting `allClockFamilyVal p q = 1`. -/
def allClockFamilyDef : ArithmeticSemisentence 2 := “p q. !allClockFamilyValDef.val 1 p q”

/-- Unary arithmetic predicate specializing `allClockFamilyDef` to standard numeral `p : Nat`. -/
def allClockFamilyAt (p : Nat) : ArithmeticSemisentence 1 := “q. !allClockFamilyDef ↑p q”

section ConcreteModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem eval_subst_one_two (F : ArithmeticSemisentence 3) (p q : V) :
    (“p q. !F 1 p q” : ArithmeticSemisentence 2).Evalb ![p, q] ↔ F.Evalb ![1, p, q] := by
  simp [Semiformula.eval_substs, Matrix.fun_eq_vec_three]

private theorem eval_subst_nat_one (F : ArithmeticSemisentence 2) (p : Nat) (q : V) :
    (“q. !F ↑p q” : ArithmeticSemisentence 1).Evalb ![q] ↔ F.Evalb ![(p : V), q] := by
  simp [Semiformula.eval_substs, numeral_eq_natCast, Matrix.fun_eq_vec_two]

/-- Concrete internal stage state `stageState p s` instantiated at `finiteBstarVal`. -/
noncomputable def stageState (p s : V) : V :=
  stageStateOf finiteBstarVal finiteBstarVal_defined p s
private theorem ss_succ (p s : V) : stageState p (s + 1) = stepStateVal _ finiteBstarVal_defined p s (stageState p s) := stageStateOf_succ _ _ p s

/-- Concrete internal oracle bit `allClockFamilyVal p q` instantiated at `finiteBstarVal`. -/
noncomputable def allClockFamilyVal (p q : V) : V :=
  familyValOf finiteBstarVal finiteBstarVal_defined p q

/-- Evaluation equivalence for `allClockFamilyValDef` in `V`. -/
@[simp] theorem allClockFamilyValDef_eval (b p q : V) :
    allClockFamilyValDef.val.Evalb ![b, p, q] ↔ b = allClockFamilyVal p q :=
  familyValDefOf_eval finiteBstarVal finiteBstarVal_defined b p q

instance allClockFamilyVal_defined :
    𝚺ᴬ₁-Function₂[V] allClockFamilyVal via allClockFamilyValDef :=
  familyValOf_defined finiteBstarVal finiteBstarVal_defined

instance allClockFamilyVal_definable : 𝚺ᴬ₁-Function₂[V] allClockFamilyVal :=
  allClockFamilyVal_defined.to_definable

/-- `allClockFamilyVal p q` is Boolean-valued (`< 2`). -/
theorem allClockFamilyVal_lt_two (p q : V) : allClockFamilyVal p q < 2 :=
  finiteBstarVal_lt_two _ q

/-- Semantic evaluation of `allClockFamilyDef` in `V`. -/
@[simp] theorem allClockFamilyDef_eval (p q : V) :
    allClockFamilyDef.Evalb ![p, q] ↔ allClockFamilyVal p q = 1 :=
  (eval_subst_one_two allClockFamilyValDef.val p q).trans
    ((allClockFamilyValDef_eval 1 p q).trans eq_comm)

/-- Semantic evaluation of `allClockFamilyAt p` in `V`. -/
@[simp] theorem allClockFamilyAt_eval (p : Nat) (q : V) :
    (allClockFamilyAt p).Evalb ![q] ↔ allClockFamilyVal (p : V) q = 1 :=
  (eval_subst_nat_one allClockFamilyDef p q).trans (allClockFamilyDef_eval (p : V) q)

/-- `allClockFamilyVal p` is invariant under word normalization `norm q`. -/
@[simp] theorem allClockFamilyVal_norm (p q : V) :
    allClockFamilyVal p (norm q) = allClockFamilyVal p q := by
  have hl : wlen (norm q) = wlen q := by
    simp [WordNormalization.length]
  unfold allClockFamilyVal familyValOf
  rw [hl, finiteBstarVal_norm]

/-- `allClockFamilyDef` is invariant under word normalization `norm q`. -/
@[simp] theorem allClockFamilyDef_norm (p q : V) :
    allClockFamilyDef.Evalb ![p, norm q] ↔ allClockFamilyDef.Evalb ![p, q] := by
  rw [allClockFamilyDef_eval, allClockFamilyDef_eval, allClockFamilyVal_norm]

private abbrev ssInv (p s : V) := stageStateOf_inv finiteBstarVal finiteBstarVal_defined p s

/-- The `inserted` table of `stageState p s` is always a `ReservedTable`. -/
theorem stageState_reserved (p s : V) : ReservedTable (π₁ (stageState p s)) := (ssInv p s).1

/-- `allClockFamilyVal p q` agrees with `finiteBstarVal` at any stage `t ≥ wlen q + 1`. -/
theorem allClockFamilyVal_eq_at_later {p q t : V}
    (ht : wlen q + 1 ≤ t) :
    allClockFamilyVal p q = finiteBstarVal (π₁ (stageState p t)) q := by
  classical
  obtain ⟨d, rfl⟩ := ex_add ht
  have hshort : wlen q ≤ (wlen q + 1) + p + 3 := by
    have hid : wlen q + 1 + p + 3 =
        wlen q + (p + 4) := by oring
    rw [hid]; exact le_self_add
  have htm := tableMem_stageStateOf_preserve_of_short finiteBstarVal finiteBstarVal_defined
    (p := p) (s := wlen q + 1) (q := q) hshort d
  unfold allClockFamilyVal familyValOf stageState
  change finiteBstarVal (π₁ (stageStateOf finiteBstarVal finiteBstarVal_defined p
      (wlen q + 1))) q =
    finiteBstarVal (π₁ (stageStateOf finiteBstarVal finiteBstarVal_defined p
      (wlen q + 1 + d))) q
  dsimp only [finiteBstarVal]
  rw [propext htm]

/-- At `p = 0`, `allClockFamilyVal 0 q = bstarVal1 q` in `V`. -/
@[simp] theorem allClockFamilyVal_zero_param (q : V) :
    allClockFamilyVal 0 q = bstarVal1 q := by
  classical
  unfold allClockFamilyVal familyValOf
  rw [stageStateOf_zero_of_zero, pi₁_pair]
  dsimp only [finiteBstarVal]
  have hnm : ¬TableMem (0 : V) q := by
    rintro ⟨_, i, hi, _⟩
    rw [lhz] at hi; exact (not_lt_of_ge (z0 i)) hi
  rcases of_lt2 (bstarVal1_lt_two q) with h0 | h1
  · simp [h0, hnm]
  · simp [h1, hnm]

/-- Internal prefix preservation: for `wlen q ≤ p`, `allClockFamilyVal p q = bstarVal1 q`. -/
theorem allClockFamilyVal_prefix {p q : V} (hq : wlen q ≤ p) :
    allClockFamilyVal p q = bstarVal1 q := by
  classical
  unfold allClockFamilyVal familyValOf
  have hinv := ssInv p (wlen q + 1)
  have hnm : ¬TableMem (π₁ (stageStateOf finiteBstarVal finiteBstarVal_defined p
      (wlen q + 1))) q := by
    rintro ⟨_, i, hi, hzi⟩
    have hp_lt := (hinv.2.2.2.2.1 i hi).1
    rw [hzi, ← WordNormalization.length] at hp_lt
    exact not_lt_of_ge hq hp_lt
  change (if bstarVal1 q = 1 ∨ TableMem (π₁ (stageStateOf finiteBstarVal finiteBstarVal_defined p
      (wlen q + 1))) q then 1 else 0) = bstarVal1 q
  rcases of_lt2 (bstarVal1_lt_two q) with h0 | h1
  · so [h0, zero_ne_one, hnm, or_self, ↓reduceIte]
  · so [h1, true_or, ↓reduceIte]

/-- On any word not starting with bit `1`, `allClockFamilyVal p q = bstarVal1 q`. -/
theorem allClockFamilyVal_eq_bstarVal1_of_not_prefix_one (p q : V)
    (hnot : ¬(0 < lh (norm q) ∧ znth (norm q) 0 = 1)) :
    allClockFamilyVal p q = bstarVal1 q :=
  finiteBstarVal_eq_bstarVal1_of_not_prefix_one (stageState_reserved p _) hnot

end ConcreteModel

/-! ### `Nat` Correspondence for `stageState`, `allClockFamilyVal`, and `allClockFamilyDef` -/

section NatCorrespondence

private theorem appendSeq_encodeTableNat (A B : List Word) :
    appendSeq (V := Nat) (encodeTableNat A) (encodeTableNat B) = encodeTableNat (A ++ B) := by
  have hs1 : Seq (appendSeq (V := Nat) (encodeTableNat A) (encodeTableNat B) : Nat) :=
    appendSeq_seq (encodeTableNat_seq A) _
  have hs2 : Seq (encodeTableNat (A ++ B) : Nat) := encodeTableNat_seq (A ++ B)
  have hl1 : (lh (appendSeq (V := Nat) (encodeTableNat A) (encodeTableNat B) : Nat) : Nat) =
      A.length + B.length := by
    simpa [lh_encodeTableNat] using appendSeq_lh (encodeTableNat_seq A) (encodeTableNat B)
  have hl2 : (lh (encodeTableNat (A ++ B) : Nat) : Nat) = A.length + B.length := by
    simp [lh_encodeTableNat]
  apply hs1.lh_ext hs2 (by rw [hl1, hl2])
  intro i a b ha hb
  have hi : i < A.length + B.length := by simpa [hl2] using hs2.lt_lh_of_mem hb
  rw [← hs1.znth_eq_of_mem ha, ← hs2.znth_eq_of_mem hb,
    znth_encodeTableNat (A ++ B) (by simpa using hi)]
  by_cases hia : i < A.length
  · have hia' : (i : Nat) < lh (encodeTableNat A : Nat) := by simpa [lh_encodeTableNat] using hia
    rw [appendSeq_znth_left (encodeTableNat_seq A) _ hia', znth_encodeTableNat A hia,
      List.getElem_append_left hia]
  · have hge : A.length ≤ i := Nat.le_of_not_lt hia
    have hj : i - A.length < B.length := by omega
    have hj' : (i - A.length : Nat) < lh (encodeTableNat B : Nat) := by
      simpa [lh_encodeTableNat] using hj
    have hid : (i : Nat) = lh (encodeTableNat A : Nat) + (i - A.length) := by
      simp [lh_encodeTableNat]; omega
    conv_lhs => rw [hid]
    rw [appendSeq_znth_right (encodeTableNat_seq A) _ hj', znth_encodeTableNat B hj]
    simp [List.getElem_append_right hge]

private theorem candWordHFS_nat (n j : Nat) :
    candWordHFS (V := Nat) n j = encodeWordNat (FreshBlock.word n j) := by
  have hw1 : Word (candWordHFS (V := Nat) n j : Nat) := candWordHFS_word n j
  have hw2 : Word (encodeWordNat (FreshBlock.word n j) : Nat) := by
    rw [encodeWordNat_eq]; exact encodeWord_word _
  have hl1 : (lh (candWordHFS (V := Nat) n j : Nat) : Nat) = n + 1 := candWordHFS_lh n j
  have hl2 : (lh (encodeWordNat (FreshBlock.word n j) : Nat) : Nat) = n + 1 := by
    simpa [encodeWordNat_eq, FreshBlock.word_length] using
      encodeWord_length (V := Nat) (FreshBlock.word n j)
  apply hw1.1.lh_ext hw2.1 (by rw [hl1, hl2])
  intro i a b ha hb
  have hi : i < n + 1 := by simpa [hl2] using hw2.1.lt_lh_of_mem hb
  rw [← hw1.1.znth_eq_of_mem ha, ← hw2.1.znth_eq_of_mem hb,
    znth_encodeWordNat (FreshBlock.word n j) (by simpa using hi)]
  cases i with
  | zero =>
      rw [candWordHFS_znth_zero]; rfl
  | succ k =>
      have hk : k < n := Nat.lt_of_succ_lt_succ hi
      have hkl : (k : Nat) < wlen (bitsHFS (V := Nat) n j) := by
        rw [length_of_word (bitsHFS_word n j), bitsHFS_lh]; exact hk
      have h1k : ((k + 1 : Nat) : Nat) = (1 : Nat) + (k : Nat) := by omega
      conv_lhs =>
        rw [candWordHFS, h1k, prependBit_znth_succ (V := Nat) one_lt_two _ hkl,
          norm_of_word (bitsHFS_word n j), bitsHFS_nat n j,
          znth_encodeWordNat (FreshBlock.bits n j) (by simpa using hk)]
      rfl

private theorem candidatesHFS_nat (n M : Nat) :
    candidatesHFS (V := Nat) n M = encodeTableNat (fbC n M) := by
  have hs1 : Seq (candidatesHFS (V := Nat) n M : Nat) := candidatesHFS_seq n M
  have hs2 : Seq (encodeTableNat (fbC n M) : Nat) := encodeTableNat_seq _
  have hl1 : (lh (candidatesHFS (V := Nat) n M : Nat) : Nat) = M + 1 := candidatesHFS_lh n M
  have hl2 : (lh (encodeTableNat (fbC n M) : Nat) : Nat) = M + 1 := by
    simp [lh_encodeTableNat]
  apply hs1.lh_ext hs2 (by rw [hl1, hl2])
  intro j a b ha hb
  have hj : j < M + 1 := by simpa [hl2] using hs2.lt_lh_of_mem hb
  rw [← hs1.znth_eq_of_mem ha, ← hs2.znth_eq_of_mem hb,
    candidatesHFS_znth n M hj, candWordHFS_nat,
    znth_encodeTableNat (fbC n M) (by simpa using hj)]
  simp [FreshBlock.candidates]

private theorem tableMem_encodeTableNat_word (S : List Word) (w : Word) :
    TableMem (V := Nat) (encodeTableNat S) (encodeWordNat w) ↔ w ∈ S := by
  so [← tableMemNat_iff, tableMemNat_encodeTableNat, List.contains_iff_mem, decide_eq_true_eq]

private theorem freshChoiceHFS_nat (blk fb : List Word) :
    freshChoiceHFS (V := Nat) (encodeTableNat blk) (encodeTableNat fb) =
      match fCh blk fb with
      | none => 0
      | some w => encodeWordNat w + 1 := by
  have hl : (lh (encodeTableNat blk : Nat) : Nat) = blk.length := lh_encodeTableNat blk
  rcases freshChoiceIter_spec (V := Nat) (encodeTableNat blk) (encodeTableNat fb)
      (lh (encodeTableNat blk : Nat)) with ⟨hz0, hall⟩ | ⟨j, hj, hzj, hnm, hprev⟩
  · rw [freshChoiceHFS, hz0]
    cases hfc : fCh blk fb with
    | none => rfl
    | some w =>
        obtain ⟨hw_in, hw_notin⟩ := FiniteOracleStages.freshChoice_sound blk fb hfc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_in
        have hi' : (i : Nat) < lh (encodeTableNat blk : Nat) := by simpa [hl] using hi
        have htm := hall i hi'
        rw [znth_encodeTableNat blk hi, tableMem_encodeTableNat_word] at htm
        exact False.elim (hw_notin htm)
  · rw [freshChoiceHFS, hzj]
    have hj' : j < blk.length := by simpa [hl] using hj
    rw [znth_encodeTableNat blk hj'] at hnm ⊢
    rw [tableMem_encodeTableNat_word] at hnm
    cases hfc : fCh blk fb with
    | none =>
        have hall_in := List.find?_eq_none.mp hfc blk[j] (List.getElem_mem hj')
        simp [List.contains_iff_mem, hnm] at hall_in
    | some w =>
        obtain ⟨_, xs, ys, hblk_eq, hxs_prev⟩ :=
          List.find?_eq_some_iff_append.mp hfc
        have hw_notin : w ∉ fb := by
          have hs := FiniteOracleStages.freshChoice_sound blk fb hfc
          exact hs.2
        have hxs_in : ∀ u ∈ xs, u ∈ fb := by
          intro u hu
          have hn := hxs_prev u hu
          simpa [List.contains_iff_mem] using hn
        have hj_eq : j = xs.length := by
          rcases Nat.lt_trichotomy j xs.length with hlt | rfl | hgt
          · have hmem : blk[j] ∈ xs := by
              so [hblk_eq, List.getElem_append_left hlt]
              exact List.getElem_mem hlt
            exact False.elim (hnm (hxs_in _ hmem))
          · rfl
          · have hxs_lt : xs.length < blk.length := by simp [hblk_eq]
            have hprev_xs := hprev xs.length hgt
            rw [znth_encodeTableNat blk hxs_lt, tableMem_encodeTableNat_word] at hprev_xs
            have hbw : blk[xs.length] = w := by simp [hblk_eq]
            rw [hbw] at hprev_xs
            exact False.elim (hw_notin hprev_xs)
        subst hj_eq
        have hbw : blk[xs.length] = w := by simp [hblk_eq]
        rw [hbw]

private theorem seqHas_encodeNatList (ns : List Nat) (e : Nat) :
    SeqHas (V := Nat) (encodeNatList ns) e ↔ ns.contains e = true := by
  rw [List.contains_iff_mem, List.mem_iff_getElem]
  unfold SeqHas
  constructor
  · rintro ⟨i, hi, hzi⟩
    have hi' : i < ns.length := by simpa [encodeNatList_lh] using hi
    exact ⟨i, hi', by simpa [encodeNatList_znth ns hi'] using hzi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa [encodeNatList_lh] using hi, encodeNatList_znth ns hi⟩

private theorem mod_nat_eq (s p : Nat) (hp : p ≠ 0) :
    @HMod.hMod Nat Nat Nat (@instHMod Nat instMod_foundation) s p = s % p := by
  set r₀ : Nat := @HMod.hMod Nat Nat Nat (@instHMod Nat instMod_foundation) s p
  set q₀ : Nat := @HDiv.hDiv Nat Nat Nat (@instHDiv Nat instDiv_foundation) s p
  have hlt : r₀ < p := mod_lt (V := Nat) s (pos_iff_ne_zero.mpr hp)
  have hdm : p * q₀ + r₀ = s := div_add_mod (V := Nat) s p
  have hdm' : s = r₀ + p * q₀ := by rw [← hdm, Nat.add_comm]
  rw [hdm', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Exact standard-`Nat` correspondence between `stageState p s` and encoded `itC p s`. -/
theorem stageState_nat (p s : Nat) :
    let st := itC p s
    stageState (V := Nat) p s =
      (⟪encodeTableNat st.1, ⟪encodeTableNat st.2.1, encodeNatList st.2.2⟫⟫ : Nat) := by
  classical
  induction s with
  | zero =>
      simp [stageState, OracleLimit.iterate, initialCoded, encodeNatList]
  | succ s ih =>
      dsimp only [itC, OracleLimit.iterate] at ih ⊢
      set st := OracleLimit.iterate initialCoded stepCoded p s
      rw [stageState, stageStateOf_succ, ← stageState, ih, stepStateVal_eq]
      by_cases hp : p = 0
      · simp [stepCoded, hp]
      have hl_frz : (lh (encodeTableNat st.2.1 : Nat) : Nat) = st.2.1.length :=
        lh_encodeTableNat st.2.1
      have hexp_eq : ∀ a : Nat, (Exp.exp (a : Nat) : Nat) = 2 ^ a := exp_nat_eq_two_pow
      so [hp, ↓reduceIte, pi₁_pair, pi₂_pair, mod_nat_eq s p hp, hl_frz]
      have hsh : SeqHas (V := Nat) (encodeNatList st.2.2) (s % p) ↔
          st.2.2.contains (s % p) = true := seqHas_encodeNatList st.2.2 (s % p)
      by_cases hm : st.2.2.contains (s % p) = true
      · have hm' : SeqHas (V := Nat) (encodeNatList st.2.2) (s % p) := hsh.mpr hm
        so [hm', ↓reduceIte, stepCoded, hp, hm]
      · have hm' : ¬SeqHas (V := Nat) (encodeNatList st.2.2) (s % p) := fun h => hm (hsh.mp h)
        so [hm', ↓reduceIte]
        set m := p + s + st.2.1.length + 2
        have hev_eq : eoFB (encodeTableNat st.1) (s % p) (testCircuitHFS (m + 1)) (Exp.exp m) =
            match evalCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m) with | none => 0 | some false => 1 | some true => 2 := by
          convert evalOracle_nat finiteBstarVal finiteBstarVal_defined (encodeTableNat st.1) (s % p)
            (fB st.1) (finiteBstarVal_nat st.1) (ocIn (m + 1)) (2 ^ m) using 2
          · exact testCircuitHFS_nat (m + 1)
          · exact hexp_eq m
        have htr_eq : trFB (encodeTableNat st.1) (s % p) (testCircuitHFS (m + 1)) (Exp.exp m) =
            encodeTableNat (transcriptCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m)) := by
          convert transcriptOracle_nat finiteBstarVal finiteBstarVal_defined (encodeTableNat st.1) (s % p)
            (fB st.1) (finiteBstarVal_nat st.1) (ocIn (m + 1)) (2 ^ m) using 2
          · exact testCircuitHFS_nat (m + 1)
          · exact hexp_eq m
        have hmrk_snoc : ((encodeNatList st.2.2 : Nat) ⁀' (s % p) : Nat) = encodeNatList (st.2.2 ++ [s % p]) := by simp [encodeNatList]
        have hcand_eq : candidatesHFS (m + 1) (st.2.1.length + Exp.exp m) = encodeTableNat (fbC (m + 1) (st.2.1.length + 2 ^ m)) := by
          convert candidatesHFS_nat (m + 1) (st.2.1.length + 2 ^ m) using 2; exact congrArg (st.2.1.length + ·) (hexp_eq m)
        so [stepCoded, hp, hm, ↓reduceIte, Bool.false_eq_true]
        erw [hev_eq, htr_eq, hcand_eq, appendSeq_encodeTableNat, appendSeq_encodeTableNat, hmrk_snoc]
        cases evalCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m) with
        | none => simp [m]
        | some b =>
          cases b with
          | true => simp [m]
          | false =>
            so [Nat.one_ne_zero, ↓reduceIte, freshChoiceHFS_nat]
            cases fCh (fbC (m + 1) (st.2.1.length + 2 ^ m)) (st.2.1 ++ transcriptCode (s % p) (fB st.1) (ocIn (m + 1)) (2 ^ m)) with
            | none => simp [m]
            | some w =>
              have hsub1 : @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) (encodeWordNat w + 1) 1 = encodeWordNat w := add_sub_self
              simp [Nat.succ_ne_zero, hsub1, ← encodeTableNat_snoc, m]

/-- Exact standard-`Nat` correspondence between `allClockFamilyVal p (encodeWordNat q)` and `allClockFamily p q`. -/
theorem allClockFamilyVal_nat (p : Nat) (q : Word) :
    allClockFamilyVal (V := Nat) p (encodeWordNat q) =
      if allClockFamily p q then 1 else 0 := by
  have hl : (WordNormalization.length (V := Nat) (encodeWordNat q) : Nat) = q.length := by
    simpa [encodeWordNat_eq] using length_encodeWord (V := Nat) q
  unfold allClockFamilyVal familyValOf allClockFamily OracleLimit.boundedMembership readCoded
  rw [← stageState, hl]
  change finiteBstarVal (V := Nat)
      (π₁ (stageState (V := Nat) p (q.length + 1))) (encodeWordNat q) = _
  rw [stageState_nat p (q.length + 1), pi₁_pair, finiteBstarVal_nat]

/-- Exact standard-`Nat` correspondence between `allClockFamilyDef` and `allClockFamily p q = true`. -/
theorem allClockFamilyDef_nat (p : Nat) (q : Word) :
    allClockFamilyDef.Evalb (M := Nat) ![p, encodeWordNat q] ↔ allClockFamily p q = true := by
  rw [allClockFamilyDef_eval, allClockFamilyVal_nat]
  cases allClockFamily p q <;> simp

/-- Cast-word correspondence for `allClockFamilyVal (p : V) (encodeWord q)` in any `𝗜𝚺₁` model `V`. -/
theorem allClockFamilyVal_encodeWord_cast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (p : Nat) (q : Word) :
    allClockFamilyVal (p : V) (encodeWord (V := V) q) =
      if allClockFamily p q then 1 else 0 := by
  rw [← encodeWordNat_cast]
  have habs : allClockFamilyVal (p : V) ((encodeWordNat q : Nat) : V) =
      ((allClockFamilyVal (V := Nat) p (encodeWordNat q) : Nat) : V) := by
    simpa using (DefinedFunction.shigmaOne_absolute_func V
      allClockFamilyVal_defined allClockFamilyVal_defined ![p, encodeWordNat q]).symm
  rw [habs, allClockFamilyVal_nat]
  cases allClockFamily p q <;> simp

end NatCorrespondence

end InternalStage

/-! ## Section 4: `Peano` Stabilization, Uniform Linear-Time Solver, and Uniform All-Clock Defeat -/

section PeanoStabilizationAndDefeat
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticOracleCore
open PNP.WordNormalization PNP.ArithmeticCircuitClosure
open PNP.ArithmeticPowerLaws PNP.ArithmeticFiniteCollection

section ISigma1ExecutionHelpers
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Persistence of halting: once `evalOracle` returns nonzero at step `t`, it returns the same value at `t + d`. -/
theorem evalOracle_halt_persist (OVal : V → V → V) {OValDef : S1 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e x t : V}
    (hne : evalOracle OVal hO param e x t ≠ 0) (d : V) :
    evalOracle OVal hO param e x (t + d) = evalOracle OVal hO param e x t := by
  have hcfg_fix : ∀ z : V, observeOracle e (π₁ z) ≠ 0 →
      π₁ (stepOracleVal OVal param e z) = π₁ z := by
    intro z hob
    set cfg := π₁ z
    have hop0 : lookupOracle e (program cfg) (coefficient (coefficient cfg))
        (coefficient (exponent cfg)) ≠ 0 ∧
        exponent (lookupOracle e (program cfg) (coefficient (coefficient cfg))
          (coefficient (exponent cfg)) - 1) = 0 := by
      unfold observeOracle at hob
      dsimp only at hob
      split_ifs at hob with hc
      · exact ⟨hc.1, hc.2.1⟩
      · exact False.elim (hob rfl)
    have hm0 : oracleBranchMode e cfg = 0 := by
      unfold oracleBranchMode
      dsimp only
      rw [hop0.2]
      have h0_ne_11 : (0 : V) ≠ 11 := by norm_num
      simp [h0_ne_11]
    dsimp only [stepOracleVal]
    rw [hm0]
    have h0_ne_2 : (0 : V) ≠ 2 := by norm_num
    have h0_ne_1 : (0 : V) ≠ 1 := by norm_num
    simp [stepCfgByAnswer, hm0, h0_ne_2, h0_ne_1, cfg]
  suffices π₁ (execOracle OVal hO param e x (t + d)) = π₁ (execOracle OVal hO param e x t) by
    unfold evalOracle; rw [this]
  sig1_ind d
  case zero => simp
  case succ d ih =>
    rw [← add_assoc,
      show execOracle OVal hO param e x (t + d + 1) =
        stepOracleVal OVal param e (execOracle OVal hO param e x (t + d)) from
        (execOracleConstruction OVal OValDef hO).result_succ ![e, x, param] (t + d),
      hcfg_fix _ (by rw [ih]; exact hne), ih]

/-- Transcript congruence: two oracles agreeing on all queries recorded in `transcriptOracle` yield identical `execOracle` runs. -/
theorem execOracle_congr_transcript (OVal₁ OVal₂ : V → V → V)
    {OValDef₁ OValDef₂ : S1 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁)
    (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {param₁ param₂ e x t : V}
    (hag : ∀ q : V, Word q → TableMem (transcriptOracle OVal₁ hO₁ param₁ e x t) q →
      OVal₂ param₂ q = OVal₁ param₁ q) :
    execOracle OVal₂ hO₂ param₂ e x t = execOracle OVal₁ hO₁ param₁ e x t := by
  set T₁ : V → V := transcriptOracle OVal₁ hO₁ param₁ e x
  have hT₁_def : 𝚺ᴬ₁-Function₁[V] T₁ := toS1Fun1 (by unfold T₁ transcriptOracle; exact sf_f1 (sf_f1 (sf_proj 0)))
  have hT₁_seq : ∀ k, Seq (T₁ k) := fun k => (execOracle_transcript_props OVal₁ hO₁ param₁ e x k).1
  have hT₁_step : ∀ k, T₁ (k + 1) = T₁ k ∨ ∃ q, T₁ (k + 1) = T₁ k ⁀' q := by
    intro k
    dsimp only [T₁, transcriptOracle]
    rw [show execOracle OVal₁ hO₁ param₁ e x (k + 1) =
        stepOracleVal OVal₁ param₁ e (execOracle OVal₁ hO₁ param₁ e x k) from
      (execOracleConstruction OVal₁ OValDef₁ hO₁).result_succ ![e, x, param₁] k]
    dsimp only [stepOracleVal]
    split_ifs
    · exact Or.inr ⟨_, pi₂_pair _ _⟩
    · exact Or.inl (pi₂_pair _ _)
  have hT₁_mono : ∀ a q d, TableMem (T₁ a) q → TableMem (T₁ (a + d)) q := by
    intro a q d hmem
    sig1_ind d
    case zero => simpa using hmem
    case succ d ih =>
      rw [← add_assoc]
      rcases hT₁_step (a + d) with heq | ⟨w, hw⟩
      · rwa [heq]
      · rw [hw]
        obtain ⟨_, i, hi, hzi⟩ := ih
        exact ⟨(hT₁_seq (a + d)).seqCons w, i,
          by rw [(hT₁_seq (a + d)).lh_seqCons]; exact lt_trans hi (lt_add_one _),
          (znth_append_old (hT₁_seq (a + d)) hi w).trans hzi⟩
  suffices ∀ s, s ≤ t →
      execOracle OVal₂ hO₂ param₂ e x s = execOracle OVal₁ hO₁ param₁ e x s from
    this t (le_refl t)
  intro s; pi1_ind s
  case zero =>
    intro _
    unfold execOracle
    rw [(execOracleConstruction OVal₂ OValDef₂ hO₂).result_zero ![e, x, param₂],
      (execOracleConstruction OVal₁ OValDef₁ hO₁).result_zero ![e, x, param₁]]
    simp [execOracleConstruction]
  case succ s ih =>
    intro hs
    have hlt := lt_of_lt_of_le (lt_add_one s) hs
    have hgrow_step : ∀ k, oracleBranchMode e (π₁ (execOracle OVal₁ hO₁ param₁ e x k)) = 2 →
        T₁ (k + 1) = T₁ k ⁀' cfgQueryWord (π₁ (execOracle OVal₁ hO₁ param₁ e x k)) := by
      intro k hm_k
      dsimp only [T₁, transcriptOracle]
      rw [show execOracle OVal₁ hO₁ param₁ e x (k + 1) =
          stepOracleVal OVal₁ param₁ e (execOracle OVal₁ hO₁ param₁ e x k) from
        (execOracleConstruction OVal₁ OValDef₁ hO₁).result_succ ![e, x, param₁] k]
      simp [stepOracleVal, hm_k]
    rw [show execOracle OVal₂ hO₂ param₂ e x (s + 1) =
          stepOracleVal OVal₂ param₂ e (execOracle OVal₂ hO₂ param₂ e x s) from
          (execOracleConstruction OVal₂ OValDef₂ hO₂).result_succ ![e, x, param₂] s,
      show execOracle OVal₁ hO₁ param₁ e x (s + 1) =
          stepOracleVal OVal₁ param₁ e (execOracle OVal₁ hO₁ param₁ e x s) from
          (execOracleConstruction OVal₁ OValDef₁ hO₁).result_succ ![e, x, param₁] s,
      ih (le_of_lt hlt)]
    dsimp only [stepOracleVal]
    by_cases hm : oracleBranchMode e (π₁ (execOracle OVal₁ hO₁ param₁ e x s)) = 2
    · set c := π₁ (execOracle OVal₁ hO₁ param₁ e x s)
      have hgrow : T₁ (s + 1) = T₁ s ⁀' cfgQueryWord c := hgrow_step s hm
      have hmem_s1 : TableMem (T₁ (s + 1)) (cfgQueryWord c) := by
        rw [hgrow]
        exact ⟨(hT₁_seq s).seqCons _, lh (T₁ s),
          by rw [(hT₁_seq s).lh_seqCons]; exact lt_add_one _,
          (znth_append_last (hT₁_seq s) _).trans (norm_of_word (cfgQueryWord_word c)).symm⟩
      obtain ⟨d, hd⟩ := ex_add (succ_le_iff_lt.mpr hlt)
      have hmem_t : TableMem (T₁ t) (cfgQueryWord c) := hd ▸ hT₁_mono (s + 1) _ d hmem_s1
      have hq_eq := hag (cfgQueryWord c) (cfgQueryWord_word c) hmem_t
      simp [hm, hq_eq]
    · so [hm, ↓reduceIte]
      exact congrArg (⟪·, _⟫) (stepCfgByAnswer_nonquery hm)

/-- Appending `u ≠ norm q` to a sequence `s` does not alter `TableMem s q`. -/
theorem tableMem_seqCons_of_ne {s u q : V} (hs : Seq s) (hne : u ≠ norm q) :
    TableMem (s ⁀' u) q ↔ TableMem s q := tm_seqCons hs hne

/-- Internal predicate asserting that stage `s` fires at parameter `p` (marking `s % p` and diagonalizing). -/
def StageFires (p s : V) : Prop :=
  p ≠ 0 ∧ ¬SeqHas (π₂ (π₂ (stageState p s))) (s % p) ∧
    eoFB (π₁ (stageState p s)) (s % p)
      (testCircuitHFS (p + s + lh (π₁ (π₂ (stageState p s))) + 2 + 1))
      (Exp.exp (p + s + lh (π₁ (π₂ (stageState p s))) + 2)) ≠ 0

/-- Whenever `¬StageFires p s`, `stageState p (s + 1) = stageState p s`. -/
theorem stageState_eq_of_not_fires {p s : V} (hnf : ¬StageFires p s) :
    stageState p (s + 1) = stageState p s := by
  classical
  rw [ss_succ, stepStateVal_eq]
  by_cases hp : p = 0; · simp [hp]
  by_cases hm : SeqHas (π₂ (π₂ (stageState p s))) (s % p); · simp [hp, hm]
  have hev0 : eoFB (π₁ (stageState p s)) (s % p)
      (testCircuitHFS (p + s + lh (π₁ (π₂ (stageState p s))) + 2 + 1))
      (Exp.exp (p + s + lh (π₁ (π₂ (stageState p s))) + 2)) = 0 := by
    by_contra hne; exact hnf ⟨hp, hm, hne⟩
  simp [hp, hm, hev0]

private instance stageState_step_definable (p : V) : 𝚺ᴬ₁-Function₁[V] (stageState p) := by
  unfold stageState; infer_instance

/-- Single-step evolution of `marked`: either unchanged, or `StageFires p s` holds and `s % p` is appended. -/
theorem stageState_mrk_step (p s : V) :
    π₂ (π₂ (stageState p (s + 1))) = π₂ (π₂ (stageState p s)) ∨
      (StageFires p s ∧ π₂ (π₂ (stageState p (s + 1))) = π₂ (π₂ (stageState p s)) ⁀' (s % p)) := by
  classical
  by_cases hf : StageFires p s
  · obtain ⟨hp, hm, hev⟩ := hf
    refine Or.inr ⟨⟨hp, hm, hev⟩, ?_⟩
    rw [ss_succ, stepStateVal_eq]
    simp [hp, hm, hev]
  · exact Or.inl (by rw [stageState_eq_of_not_fires hf])

/-- Monotonicity of `SeqHas mrk e` across stages. -/
theorem seqHas_mrk_mono {p s e : V} (h : SeqHas (π₂ (π₂ (stageState p s))) e) (d : V) :
    SeqHas (π₂ (π₂ (stageState p (s + d)))) e := by
  sig1_ind d
  case zero => simpa using h
  case succ d ih =>
    rw [← add_assoc]
    have hmrk_seq : Seq (π₂ (π₂ (stageState p (s + d)))) :=
      (ssInv p (s + d)).2.2.1
    rcases stageState_mrk_step p (s + d) with heq | ⟨_, hcons⟩
    · rwa [heq]
    · rw [hcons]
      obtain ⟨i, hi, hzi⟩ := ih
      exact ⟨i, by rw [hmrk_seq.lh_seqCons]; exact lt_trans hi (lt_add_one _),
        (znth_append_old hmrk_seq hi _).trans hzi⟩

/-- Firing at stage `s` immediately adds `s % p` to `marked` at stage `s + 1`. -/
theorem seqHas_mrk_of_fires {p s : V} (hf : StageFires p s) :
    SeqHas (π₂ (π₂ (stageState p (s + 1)))) (s % p) := by
  have hmrk_seq : Seq (π₂ (π₂ (stageState p s))) :=
    (ssInv p s).2.2.1
  rcases stageState_mrk_step p s with heq | ⟨_, hcons⟩
  · exfalso
    obtain ⟨hp, hm, hev⟩ := hf
    have hcons' : π₂ (π₂ (stageState p (s + 1))) = π₂ (π₂ (stageState p s)) ⁀' (s % p) := by
      rw [ss_succ, stepStateVal_eq]
      simp [hp, hm, hev]
    have hl := congrArg lh (heq.symm.trans hcons')
    rw [hmrk_seq.lh_seqCons] at hl
    exact ne_of_lt (lt_add_one _) hl
  · rw [hcons]
    exact ⟨lh (π₂ (π₂ (stageState p s))),
      by rw [hmrk_seq.lh_seqCons]; exact lt_add_one _,
      znth_append_last hmrk_seq _⟩

/-- Uniqueness of firing per residue class: at most one stage `s` with a given `s % p` can fire. -/
theorem stageFires_unique_mod {p s₁ s₂ : V}
    (h₁ : StageFires p s₁) (h₂ : StageFires p s₂) (hmod : s₁ % p = s₂ % p) :
    s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · obtain ⟨d, hd⟩ := ex_add (succ_le_iff_lt.mpr hlt)
    have hsh := seqHas_mrk_mono (seqHas_mrk_of_fires h₁) d
    rw [← hd, hmod] at hsh
    exact False.elim (h₂.2.1 hsh)
  · rfl
  · obtain ⟨d, hd⟩ := ex_add (succ_le_iff_lt.mpr hgt)
    have hsh := seqHas_mrk_mono (seqHas_mrk_of_fires h₂) d
    rw [← hd, ← hmod] at hsh
    exact False.elim (h₁.2.1 hsh)

/-- Monotonicity of `TableMem frz w` across stages. -/
theorem tableMem_frz_mono {p s w : V}
    (h : TableMem (π₁ (π₂ (stageState p s))) w) (d : V) :
    TableMem (π₁ (π₂ (stageState p (s + d)))) w := by
  classical
  sig1_ind d
  case zero => simpa using h
  case succ d ih =>
    rw [← add_assoc]
    by_cases hf : StageFires p (s + d)
    · obtain ⟨hp, hm, hev⟩ := hf
      rw [ss_succ, stepStateVal_eq]
      so [hp, hm, hev, ↓reduceIte, pi₂_pair, pi₁_pair]
      set st := stageState p (s + d); set m := p + (s + d) + lh (π₁ (π₂ st)) + 2
      have hinv := ssInv p (s + d)
      have hqs_s := (execOracle_transcript_props finiteBstarVal finiteBstarVal_defined (π₁ st) ((s + d) % p) (testCircuitHFS (m + 1)) (Exp.exp m)).1
      have hblk_s := candidatesHFS_seq (m + 1) (lh (π₁ (π₂ st)) + Exp.exp m)
      have hfb_s := appendSeq_seq hinv.2.1 (trFB (π₁ st) ((s + d) % p) (testCircuitHFS (m + 1)) (Exp.exp m))
      exact (tableMem_appendSeq hfb_s hblk_s w).mpr (Or.inl ((tableMem_appendSeq hinv.2.1 hqs_s w).mpr (Or.inl ih)))
    · rwa [stageState_eq_of_not_fires hf]

/-- Monotonicity of frozen-table length `lh frz` across stages. -/
theorem lh_frz_mono (p s d : V) :
    lh (π₁ (π₂ (stageState p s))) ≤ lh (π₁ (π₂ (stageState p (s + d)))) := by
  classical
  sig1_ind d
  case zero => simp
  case succ d ih =>
    rw [← add_assoc]
    by_cases hf : StageFires p (s + d)
    · obtain ⟨hp, hm, hev⟩ := hf
      conv_rhs => rw [ss_succ, stepStateVal_eq]
      so [hp, hm, hev, ↓reduceIte, pi₂_pair, pi₁_pair]
      set st := stageState p (s + d); set m := p + (s + d) + lh (π₁ (π₂ st)) + 2
      have hfrz_s : Seq (π₁ (π₂ st)) := (ssInv p (s + d)).2.1
      have hfb_s := appendSeq_seq hfrz_s (trFB (π₁ st) ((s + d) % p) (testCircuitHFS (m + 1)) (Exp.exp m))
      rw [appendSeq_lh hfb_s, appendSeq_lh hfrz_s]; exact le_trans ih (le_trans le_self_add le_self_add)
    · rwa [stageState_eq_of_not_fires hf]

/-- Once `w` is frozen at stage `s`, `TableMem ins w` never changes at any later stage `s + d`. -/
theorem tableMem_ins_preserved_of_frz {p s w : V}
    (hfrz : TableMem (π₁ (π₂ (stageState p s))) w) (d : V) :
    TableMem (π₁ (stageState p (s + d))) w ↔ TableMem (π₁ (stageState p s)) w := by
  classical
  sig1_ind d
  case zero => simp
  case succ d ih =>
    rw [← add_assoc]
    have hfrz_d : TableMem (π₁ (π₂ (stageState p (s + d)))) w := tableMem_frz_mono hfrz d
    have hinv := ssInv p (s + d)
    have hins_s : Seq (π₁ (stageState p (s + d))) := hinv.1.1
    by_cases hf : StageFires p (s + d)
    · obtain ⟨hp, hm, hev⟩ := hf
      conv_lhs => rw [ss_succ, stepStateVal_eq]
      so [hp, hm, hev, ↓reduceIte, pi₁_pair]
      set st := stageState p (s + d); set m := p + (s + d) + lh (π₁ (π₂ st)) + 2
      by_cases hev1 : eoFB (π₁ st) ((s + d) % p) (testCircuitHFS (m + 1)) (Exp.exp m) = 1
      · so [hev1, ↓reduceIte]
        set blk := candidatesHFS (m + 1) (lh (π₁ (π₂ st)) + Exp.exp m)
        set qs := trFB (π₁ st) ((s + d) % p) (testCircuitHFS (m + 1)) (Exp.exp m)
        set fb := appendSeq (π₁ (π₂ st)) qs
        by_cases hfc0 : freshChoiceHFS blk fb = 0
        · so [hfc0, ↓reduceIte]; exact ih
        · so [hfc0, ↓reduceIte]
          obtain ⟨u, hfc_eq⟩ := succ_ne0 hfc0; obtain ⟨j, hj, hu_eq, hnm_fb⟩ := freshChoiceHFS_sound hfc_eq
          rw [hfc_eq, add_sub_self]
          have hqs_s := (execOracle_transcript_props finiteBstarVal finiteBstarVal_defined (π₁ st) ((s + d) % p) (testCircuitHFS (m + 1)) (Exp.exp m)).1
          have hu_w : Word u := by rw [candidatesHFS_lh] at hj; rw [hu_eq, candidatesHFS_znth _ _ hj]; exact candWordHFS_word _ _
          have hne : u ≠ norm w := fun heq => hnm_fb ((tableMem_appendSeq hinv.2.1 hqs_s u).mpr (Or.inl (by simpa [TableMem, norm_of_word hu_w, heq, st, stageState] using hfrz_d)))
          exact (tableMem_seqCons_of_ne hins_s hne).trans ih
      · so [hev1, ↓reduceIte]; exact ih
    · conv_lhs => rw [stageState_eq_of_not_fires hf]
      exact ih

/-- Once `w` is frozen at stage `s`, `allClockFamilyVal p w` equals `finiteBstarVal ins_s w`. -/
theorem allClockFamilyVal_eq_of_frz {p s w : V}
    (hfrz : TableMem (π₁ (π₂ (stageState p s))) w) :
    allClockFamilyVal p w = finiteBstarVal (π₁ (stageState p s)) w := by
  classical
  have hle : wlen w + 1 ≤ s + (wlen w + 1) := le_add_self
  rw [allClockFamilyVal_eq_at_later hle]
  have htm := tableMem_ins_preserved_of_frz hfrz (wlen w + 1)
  change (if bstarVal1 w = 1 ∨ TableMem (π₁ (stageState p (s + (wlen w + 1)))) w
      then 1 else 0) =
    (if bstarVal1 w = 1 ∨ TableMem (π₁ (stageState p s)) w then 1 else 0)
  rw [propext htm]

private def HasFiringOrigin (p e u : V) : Prop :=
  SeqHas (π₂ (π₂ (stageState p u))) e → ∃ s₀ < u, s₀ % p = e ∧ StageFires p s₀

private def fireChannelRelOf (StDef : S1 3)
    (TCDef : S1 2) (EvDef : S1 5) :
    S1 3 := .mkSigma
  “p e s. p ≠ 0 ∧ ∃ st ins mrk prep mp m xs fuel ev,
    !StDef st s p ∧ !pi₁Def ins st ∧ !stMrkDef mrk st ∧ ¬!seqHasDef mrk e ∧
    !prepStageDef prep p s st ∧ !pi₁Def e prep ∧ !pi₂Def mp prep ∧ !pi₁Def m mp ∧
    !TCDef xs (m + 1) ∧ !expDef fuel m ∧ !EvDef ev ins e xs fuel ∧ ev ≠ 0”

private theorem fireChannelRelOf_eval (StDef : S1 3)
    (TCDef : S1 2) (EvDef : S1 5)
    (hS : 𝚺ᴬ₁-Function₂[V] (fun s p => stageState p s) via StDef)
    (hTC : 𝚺ᴬ₁-Function₁[V] testCircuitHFS via TCDef)
    (hE : 𝚺ᴬ₁.DefinedFunction
      (fun v : Fin 4 → V => eoFB (v 0) (v 1) (v 2) (v 3))
      EvDef) (p e s : V) :
    (fireChannelRelOf StDef TCDef EvDef).val.Evalb ![p, e, s] ↔ s % p = e ∧ StageFires p s := by
  unfold fireChannelRelOf StageFires; eval_sigma; so [ne_eq]
  constructor
  · rintro ⟨hp, st, ins, mrk, prep, mp, m, xs, fuel, ev, hst, hins, hmrk, hnm, hpr, he, hmp, hm, hxs, hfl, hev, hne⟩
    have he' : s % p = e := by rw [he, hpr, prepStage, pi₁_pair]
    have hm' : m = p + s + lh (π₁ (π₂ st)) + 2 := by rw [hm, hmp, hpr, prepStage, pi₂_pair, pi₁_pair]
    exact ⟨he', hp, by rwa [he', ← hst, ← stMrk, ← hmrk], by rwa [he', ← hst, ← hins, ← hm', ← hxs, ← hfl, ← hev]⟩
  · rintro ⟨he, hp, hnm, hev⟩
    refine ⟨hp, _, _, _, _, _, p + s + lh (π₁ (π₂ (stageState p s))) + 2, _, _, _,
      rfl, rfl, rfl, by rwa [stMrk, ← he], rfl, by so [prepStage, pi₁_pair, he],
      rfl, by so [prepStage, pi₂_pair, pi₁_pair], rfl, rfl, rfl, by rwa [← he]⟩

private def hasFiringOriginDefOf (StDef : S1 3)
    (FCRel : S1 3) : ArithmeticSemisentence 3 :=
  “u p e. ∀ st mrk, !StDef.val st u p → !stMrkDef.val mrk st → !seqHasDef.val mrk e →
    ∃ s₀ < u, !FCRel.val p e s₀”

private theorem hasFiringOriginDefOf_eval (StDef FCRel : S1 3)
    (hS : 𝚺ᴬ₁-Function₂[V] (fun s p => stageState p s) via StDef)
    (hFC : ∀ p e s : V, FCRel.val.Evalb ![p, e, s] ↔ s % p = e ∧ StageFires p s) (u p e : V) :
    (hasFiringOriginDefOf StDef FCRel).Evalb ![u, p, e] ↔ HasFiringOrigin p e u := by
  unfold hasFiringOriginDefOf HasFiringOrigin; eval_sigma; so [hFC]
  exact ⟨fun h hm => h _ _ rfl rfl hm, fun h _ _ hs hm hq => by subst hs; subst hm; exact h hq⟩

/-- In any `Peano` model `V`, every program `e` in `marked` at stage `u` originated from an earlier firing stage `s₀ < u` with `s₀ % p = e`. -/
theorem seqHas_mrk_origin [V↓[ℒₒᵣ] ⊧* Peano] {p u e : V}
    (hsh : SeqHas (π₂ (π₂ (stageState p u))) e) :
    ∃ s₀ < u, s₀ % p = e ∧ StageFires p s₀ := by
  have hSt : 𝚺ᴬ₁-Function₂[V] (fun s p => stageState p s)
      via (stageStateBlueprint finiteBstarValDef).resultDef :=
    stageStateOf_defined finiteBstarVal finiteBstarVal_defined
  have hev := evalOracle_defined (V := V) finiteBstarVal finiteBstarVal_defined
  have aux : ∀ (StDef FCRel : S1 3)
      (_hS : 𝚺ᴬ₁-Function₂[V] (fun s p => stageState p s) via StDef)
      (_hFC : ∀ p e s : V, FCRel.val.Evalb ![p, e, s] ↔ s % p = e ∧ StageFires p s),
      ∀ u : V, HasFiringOrigin p e u := by
    intro StDef FCRel hS hFC
    let H := hasFiringOriginDefOf StDef FCRel
    let F : ArithmeticSemisentence 2 :=
      “u pe. ∃ p' e', !pi₁Def.val p' pe ∧ !pi₂Def.val e' pe ∧ !H u p' e'”
    have hF : ∀ u : V, F.Evalb ![u, ⟪p, e⟫] ↔ HasFiringOrigin p e u := fun u => by
      dsimp only [F]; eval_sigma; so [H, hasFiringOriginDefOf_eval StDef FCRel hS hFC, pi₁_pair, pi₂_pair]
      exact ⟨by rintro ⟨_, _, h1, h2, h⟩; exact h1 ▸ h2 ▸ h, fun h => ⟨p, e, rfl, rfl, h⟩⟩
    intro u; apply (hF u).mp
    apply fixed_parameter_induction F ⟪p, e⟫ _ _ u
    · apply (hF 0).mpr
      intro h0
      rw [stageState, stageStateOf_zero, pi₂_pair, pi₂_pair] at h0
      obtain ⟨i, hi, _⟩ := h0
      rw [lhz] at hi
      exact not_lt0 hi
    · intro k ih
      have ih' := (hF k).mp ih
      apply (hF (k + 1)).mpr
      intro hk1
      have hmrk_s : Seq (π₂ (π₂ (stageState p k))) :=
        (ssInv p k).2.2.1
      rcases stageState_mrk_step p k with heq | ⟨hf, hcons⟩
      · rw [heq] at hk1
        obtain ⟨s₀, hs₀, hmod, hfs⟩ := ih' hk1
        exact ⟨s₀, lt_trans hs₀ (lt_add_one k), hmod, hfs⟩
      · rw [hcons] at hk1
        obtain ⟨i, hi, hzi⟩ := hk1
        rw [hmrk_s.lh_seqCons] at hi
        rcases lt_sc hi with hlt | rfl
        · rw [znth_append_old hmrk_s hlt] at hzi
          obtain ⟨s₀, hs₀, hmod, hfs⟩ := ih' ⟨i, hlt, hzi⟩
          exact ⟨s₀, lt_trans hs₀ (lt_add_one k), hmod, hfs⟩
        · rw [znth_append_last hmrk_s] at hzi
          exact ⟨k, lt_add_one k, hzi, hf⟩
  exact aux (stageStateBlueprint finiteBstarValDef).resultDef
    (fireChannelRelOf (stageStateBlueprint finiteBstarValDef).resultDef testCircuitHFSDef (evFB))
    hSt (fireChannelRelOf_eval _ _ _ hSt testCircuitHFS_defined hev) u hsh

end ISigma1ExecutionHelpers

section PeanoModelProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Internal pigeonhole principle in `V`: an injective sequence of values `< b` has length `≤ b`. -/
theorem seq_pigeonhole {s b : V} (hs : Seq s)
    (hlt : ∀ i < lh s, znth s i < b)
    (hinj : ∀ i < lh s, ∀ j < lh s, i < j → znth s i ≠ znth s j) :
    lh s ≤ b := by
  have hinj_eq : ∀ i < lh s, ∀ j < lh s, znth s i = znth s j → i = j := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim (hinj i hi j hj hij heq)
    · rfl
    · exact False.elim (hinj j hj i hi hji heq.symm)
  let F : ArithmeticSemisentence 2 :=
    “b dummy. dummy = dummy ∧ ∀ s A, :Seq s ∧ !lhDef.val A s →
      (∀ i < A, ∃ v, !znthDef.val v s i ∧ v < b) →
      (∀ i < A, ∀ j < A, ∃ vi vj, !znthDef.val vi s i ∧ !znthDef.val vj s j ∧ (vi = vj → i = j)) →
      A ≤ b”
  have hF : ∀ n : V, F.Evalb ![n, 0] ↔
      ∀ s' : V, Seq s' → (∀ i < lh s', znth s' i < n) →
        (∀ i < lh s', ∀ j < lh s', znth s' i = znth s' j → i = j) → lh s' ≤ n := fun n => by
    dsimp only [F]; eval_sigma
    exact ⟨fun h s' hs' h1 h2 => h.2 s' (lh s') ⟨hs', rfl⟩ (fun i hi => ⟨_, rfl, h1 i hi⟩)
        (fun i hi j hj => ⟨_, _, rfl, rfl, h2 i hi j hj⟩),
      fun h => ⟨trivial, fun s' A hsA h1 h2 => hsA.2 ▸ h s' hsA.1
        (fun i hi => (h1 i (hsA.2 ▸ hi)).elim fun _ hv => hv.1 ▸ hv.2)
        (fun i hi j hj => (h2 i (hsA.2 ▸ hi) j (hsA.2 ▸ hj)).elim fun _ hv => hv.elim fun _ hv => hv.1 ▸ hv.2.1 ▸ hv.2.2)⟩⟩
  suffices F.Evalb ![b, 0] from (hF b).mp this s hs hlt hinj_eq
  apply fixed_parameter_induction F 0 _ _ b
  · apply (hF 0).mpr
    intro s' _ hlt0 _
    by_contra hpos
    have h0 : 0 < lh s' := pos_iff_ne_zero.mpr fun h => hpos (by rw [h])
    exact (not_lt_of_ge (z0 _)) (hlt0 0 h0)
  · intro n ihn
    have ih := (hF n).mp ihn
    apply (hF (n + 1)).mpr
    intro s' hs' hlt' hinj'
    classical
    by_cases hex : ∃ i₀ < lh s', znth s' i₀ = n
    · obtain ⟨i₀, hi₀, hzi₀⟩ := hex
      have hpos : lh s' ≠ 0 := pos_iff_ne_zero.mp (lt_of_le_of_lt (z0 i₀) hi₀)
      obtain ⟨A', hA'⟩ := (zero_or_succ (lh s')).resolve_left hpos
      let R : ArithmeticSemisentence 4 :=
        “p j v u. u = 0 ∧ ∃ s₀ ia i₁ m, !pi₁Def.val s₀ p ∧ !pi₂Def.val ia p ∧
          !pi₁Def.val i₁ ia ∧ !pi₂Def.val m ia ∧
          ((j = i₁ ∧ !znthDef.val v s₀ m) ∨ (j ≠ i₁ ∧ !znthDef.val v s₀ j))”
      have hR : ∀ j v u : V, R.Evalb ![⟪s', ⟪i₀, A'⟫⟫, j, v, u] ↔
          u = 0 ∧ v = (if j = i₀ then znth s' A' else znth s' j) := fun j v u => by
        dsimp only [R]; eval_sigma; so [pi₁_pair, pi₂_pair, ne_eq]
        exact and_congr_right fun _ =>
          ⟨by rintro ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩; so [pi₁_pair, pi₂_pair] at h; exact ite_iff.mp h,
           fun hr => ⟨_, _, _, _, rfl, rfl, rfl, rfl, by so [pi₁_pair, pi₂_pair]; exact ite_iff.mpr hr⟩⟩
      obtain ⟨s'', _, hs''_seq, hs''_lh, _, _, hs''_spec⟩ :=
        finite_choice_two R ⟪s', ⟪i₀, A'⟫⟫ A' fun j _ =>
          ⟨if j = i₀ then znth s' A' else znth s' j, 0, (hR j _ 0).mpr ⟨rfl, rfl⟩⟩
      have hval : ∀ j < A', znth s'' j = znth s' (if j = i₀ then A' else j) := fun j hj => by
        rw [((hR j _ _).mp (hs''_spec j hj)).2]; split_ifs <;> rfl
      have hidx_lt : ∀ j < A', (if j = i₀ then A' else j) < lh s' := fun j hj => by
        rw [hA']; split_ifs <;> [exact lt_add_one A'; exact lt_trans hj (lt_add_one A')]
      have hlt_sub : ∀ j < lh s'', znth s'' j < n := by
        rw [hs''_lh]; intro j hj; rw [hval j hj]
        set idx := if j = i₀ then A' else j
        have hidx_ne : idx ≠ i₀ := by
          by_cases hji : j = i₀
          · subst hji; simp [idx, ne_of_gt hj]
          · simp [idx, hji]
        have hne_n : znth s' idx ≠ n := fun heq =>
          hidx_ne (hinj' idx (hidx_lt j hj) i₀ hi₀ (heq.trans hzi₀.symm))
        exact lt_of_le_of_ne (lt_succ_iff_le.mp (hlt' idx (hidx_lt j hj))) hne_n
      have hinj_sub : ∀ j₁ < lh s'', ∀ j₂ < lh s'', znth s'' j₁ = znth s'' j₂ → j₁ = j₂ := by
        rw [hs''_lh]; intro j₁ hj₁ j₂ hj₂ heq
        rw [hval j₁ hj₁, hval j₂ hj₂] at heq
        set idx₁ := if j₁ = i₀ then A' else j₁
        set idx₂ := if j₂ = i₀ then A' else j₂
        have hidx_eq : idx₁ = idx₂ := hinj' idx₁ (hidx_lt j₁ hj₁) idx₂ (hidx_lt j₂ hj₂) heq
        dsimp only [idx₁, idx₂] at hidx_eq
        by_cases h1 : j₁ = i₀ <;> by_cases h2 : j₂ = i₀
        · exact h1.trans h2.symm
        · so [h1, h2, ↓reduceIte] at hidx_eq
          exact False.elim ((ne_of_lt hj₂) hidx_eq.symm)
        · so [h1, h2, ↓reduceIte] at hidx_eq
          exact False.elim ((ne_of_lt hj₁) hidx_eq)
        · simpa [h1, h2] using hidx_eq
      have hA'_le : A' ≤ n := hs''_lh ▸ ih s'' hs''_seq hlt_sub hinj_sub
      rw [hA']; exact add_le_add_left hA'_le 1
    · have hlt_n : ∀ i < lh s', znth s' i < n := fun i hi =>
        lt_of_le_of_ne (lt_succ_iff_le.mp (hlt' i hi)) (fun heq => hex ⟨i, hi, heq⟩)
      exact le_trans (ih s' hs' hlt_n hinj') (le_of_lt (lt_add_one n))

/-- Size bound `lh ins ≤ p` at every stage `s` in `V`. -/
theorem stageState_lh_le (p s : V) : lh (π₁ (stageState p s)) ≤ p := by
  by_cases hp : p = 0
  · subst hp
    rw [stageState, stageStateOf_zero_of_zero, pi₁_pair]
    rw [lhz]
  · obtain ⟨_, _, hmrk_s, hl_le, _, hmrk_lt, hmrk_nd⟩ :=
      ssInv p s
    exact le_trans hl_le (seq_pigeonhole hmrk_s (fun i hi => (hmrk_lt i hi).2) hmrk_nd)

/-- Pigeonhole fresh-candidate existence: whenever `lh fb ≤ M` and `M + 1 ≤ 2^n`, `freshChoiceHFS (candidatesHFS n M) fb ≠ 0`. -/
theorem candidatesHFS_has_fresh {fb n M : V} (_hfb : Seq fb)
    (hlfb : lh fb ≤ M) (hM_exp : M + 1 ≤ Exp.exp n) :
    freshChoiceHFS (candidatesHFS n M) fb ≠ 0 := by
  suffices ∃ j < M + 1, ¬TableMem fb (candWordHFS n j) by
    obtain ⟨j, hj, hnm⟩ := this
    have hj_lh : j < lh (candidatesHFS n M) := by rwa [candidatesHFS_lh]
    exact freshChoiceHFS_ne_zero hj_lh (by rwa [candidatesHFS_znth n M hj])
  by_contra hno
  have hall : ∀ j < M + 1, TableMem fb (candWordHFS n j) := by
    intro j hj; by_contra hnm; exact hno ⟨j, hj, hnm⟩
  have aux : ∀ (CWDef : S1 3) (_hCW : 𝚺ᴬ₁-Function₂[V] candWordHFS via CWDef),
      False := by
    intro CWDef hCW
    let R : ArithmeticSemisentence 4 :=
      “p j i u. u = 0 ∧ ∃ fb' n' lfb w, !pi₁Def.val fb' p ∧ !pi₂Def.val n' p ∧
        !lhDef.val lfb fb' ∧ i < lfb ∧ !CWDef.val w n' j ∧ !znthDef.val w fb' i”
    have hR : ∀ j i u : V, R.Evalb ![⟪fb, n⟫, j, i, u] ↔
        u = 0 ∧ i < lh fb ∧ znth fb i = candWordHFS n j := fun j i u => by
      dsimp only [R]; eval_sigma; so [pi₁_pair, pi₂_pair]
      exact and_congr_right fun _ =>
        ⟨by rintro ⟨_, _, _, _, rfl, rfl, rfl, hi, hw, hz⟩; exact ⟨hi, hz.symm.trans hw⟩,
         fun h => ⟨_, _, _, _, rfl, rfl, rfl, h.1, rfl, h.2.symm⟩⟩
    have htot : ∀ j < M + 1, ∃ i u, R.Evalb ![⟪fb, n⟫, j, i, u] := by
      intro j hj
      obtain ⟨_, i, hi, hzi⟩ := hall j hj
      rw [norm_of_word (candWordHFS_word n j)] at hzi
      exact ⟨i, 0, (hR j i 0).mpr ⟨rfl, hi, hzi⟩⟩
    obtain ⟨idx, _, hidx_seq, hidx_lh, _, _, hidx_spec⟩ :=
      finite_choice_two R ⟪fb, n⟫ (M + 1) htot
    have hspec : ∀ j < M + 1, znth idx j < lh fb ∧ znth fb (znth idx j) = candWordHFS n j :=
      fun j hj => ((hR j _ _).mp (hidx_spec j hj)).2
    have hinj : ∀ j₁ < lh idx, ∀ j₂ < lh idx, j₁ < j₂ → znth idx j₁ ≠ znth idx j₂ := by
      rw [hidx_lh]; intro j₁ hj₁ j₂ hj₂ hjlt heq
      have hcw_eq : candWordHFS n j₁ = candWordHFS n j₂ := by
        rw [← (hspec j₁ hj₁).2, ← (hspec j₂ hj₂).2, heq]
      have hj₁_exp : j₁ < Exp.exp n := lt_of_lt_of_le hj₁ hM_exp
      have hj₂_exp : j₂ < Exp.exp n := lt_of_lt_of_le hj₂ hM_exp
      exact ne_of_lt hjlt (candWordHFS_inj_lt_exp hj₁_exp hj₂_exp hcw_eq)
    have hle : M + 1 ≤ lh fb :=
      hidx_lh ▸ seq_pigeonhole hidx_seq (fun j hj => (hspec j (hidx_lh ▸ hj)).1) hinj
    exact not_lt_of_ge (le_trans hle hlfb) (lt_add_one M)
  exact aux candWordHFSDef candWordHFS_defined

/-- Stabilization theorem in `Peano`: for every `p`, there exists `t_stab` after which `stageState p` never changes or fires again. -/
theorem stageState_stabilizes (p : V) :
    ∃ t_stab : V, ∀ d : V,
      stageState p (t_stab + d) = stageState p t_stab ∧ ¬StageFires p (t_stab + d) := by
  have aux : ∀ (R : ArithmeticSemisentence 3)
      (_hR : ∀ e s : V, R.Evalb ![p, e, s] ↔ s % p = e ∧ StageFires p s),
      ∃ H : V, ∀ s : V, StageFires p s → s ≤ H := fun R hR => by
    obtain ⟨H, _, hB⟩ := finite_collection R p p
    refine ⟨H, fun s hfs => ?_⟩
    have he_lt : s % p < p := mod_lt s (pos_iff_ne_zero.mpr hfs.1)
    obtain ⟨s₀, hs₀_le, hs₀_R⟩ := hB (s % p) he_lt ⟨s, (hR (s % p) s).mpr ⟨rfl, hfs⟩⟩
    obtain ⟨hs₀_mod, hs₀_f⟩ := (hR (s % p) s₀).mp hs₀_R
    exact stageFires_unique_mod hfs hs₀_f hs₀_mod.symm ▸ hs₀_le
  obtain ⟨H, hH⟩ := aux
    (fireChannelRelOf (stageStateBlueprint finiteBstarValDef).resultDef testCircuitHFSDef (evFB)).val
    (fireChannelRelOf_eval _ _ _ (stageStateOf_defined finiteBstarVal finiteBstarVal_defined)
      testCircuitHFS_defined (evalOracle_defined (V := V) finiteBstarVal finiteBstarVal_defined) p)
  refine ⟨H + 1, fun d => ?_⟩
  have hnf_all : ∀ k : V, ¬StageFires p (H + 1 + k) := by
    intro k hfk
    have hle := hH (H + 1 + k) hfk
    have hgt : H < H + 1 + k := lt_of_lt_of_le (lt_add_one H) le_self_add
    exact not_lt_of_ge hle hgt
  refine ⟨?_, hnf_all d⟩
  sig1_ind d
  case zero => simp
  case succ d ih =>
    rw [← add_assoc, stageState_eq_of_not_fires (hnf_all d), ih]

/-- Internal finite reserved-table support: every `allClockFamilyVal p` agrees globally with `finiteBstarVal e_tab` for some `ReservedTable e_tab` with `lh e_tab ≤ p`. -/
theorem allClockFamily_internal_support (p : V) :
    ∃ e_tab : V, ReservedTable e_tab ∧ lh e_tab ≤ p ∧
      ∀ q : V, allClockFamilyVal p q = finiteBstarVal e_tab q := by
  obtain ⟨t_stab, hstab⟩ := stageState_stabilizes p
  refine ⟨π₁ (stageState p t_stab), stageState_reserved p t_stab, stageState_lh_le p t_stab, fun q => ?_⟩
  rcases le_total (wlen q + 1) t_stab with hle | hge
  · exact allClockFamilyVal_eq_at_later hle
  · obtain ⟨d, hd⟩ := ex_add hge
    unfold allClockFamilyVal familyValOf
    rw [← stageState, hd, (hstab d).1]

private theorem tableMem_stageState_not_later {p s w : V}
    (hnm : ¬TableMem (π₁ (stageState p (s + 1))) w) (hw : Word w)
    (hlw : lh w = p + s + lh (π₁ (π₂ (stageState p s))) + 2 + 1 + 1) (d : V) :
    ¬TableMem (π₁ (stageState p (s + 1 + d))) w := by
  pi1_ind d
  case zero => simpa using hnm
  case succ d ih =>
    rw [← add_assoc]
    have hres_d := (ssInv p (s + 1 + d)).1
    rcases stepStateVal_ins_cases finiteBstarVal finiteBstarVal_defined p (s + 1 + d)
      with heq | ⟨j, _, hcons⟩
    · change ¬TableMem (π₁ (stageStateOf finiteBstarVal finiteBstarVal_defined p (s + 1 + d + 1))) w
      rw [heq]; exact ih
    · change ¬TableMem (π₁ (stageStateOf finiteBstarVal finiteBstarVal_defined p (s + 1 + d + 1))) w
      rw [hcons]
      rintro ⟨_, i, hi, hzi⟩
      rw [hres_d.1.lh_seqCons] at hi
      rcases lt_sc hi with hlt | rfl
      · rw [znth_append_old hres_d.1 hlt] at hzi; exact ih ⟨hres_d.1, i, hlt, hzi⟩
      · rw [znth_append_last hres_d.1] at hzi
        have hl_eq := congrArg lh hzi
        set lf := lh (π₁ (π₂ (stageState p s)))
        rw [candWordHFS_lh, norm_of_word hw, hlw] at hl_eq
        have hlf_le : lf ≤ lh (π₁ (π₂ (stageState p (s + 1 + d)))) := by
          rw [add_assoc s 1 d]; exact lh_frz_mono p s (1 + d)
        have hgt : p + s + lf + 2 + 1 + 1 <
            p + (s + 1 + d) + lh (π₁ (π₂ (stageState p (s + 1 + d)))) + 3 + 1 := by
          have h1 : p + s + lf + 2 + 1 + 1 < p + (s + 1 + d) + lf + 3 + 1 := by
            rw [show p + (s + 1 + d) + lf + 3 + 1 = (p + s + lf + 2 + 1 + 1) + 1 + d by oring]
            exact lt_of_lt_of_le (lt_add_one _) le_self_add
          exact lt_of_lt_of_le h1 (add_le_add_left (add_le_add_left (add_le_add_right hlf_le _) 3) 1)
        exact ne_of_gt hgt hl_eq

/-- Firing soundness: if stage `s` fires, program `s % p` fails to decide `satBoolVal allClockFamilyVal p` on `testCircuitHFS (m + 1)`. -/
theorem firing_stage_defeats_internal {p s : V} (hf : StageFires p s) :
    let st := stageState p s
    let lf := lh (π₁ (π₂ st))
    let m := p + s + lf + 2
    let xs := testCircuitHFS (m + 1)
    let fuel := Exp.exp m
    let ev := evalOracle allClockFamilyVal allClockFamilyVal_defined p (s % p) xs fuel
    ev ≠ 0 ∧ (ev = 2 ↔ satBoolVal allClockFamilyVal allClockFamilyVal_defined p xs ≠ 1) := by
  classical
  dsimp only
  obtain ⟨hp, hm, hev_fb_raw⟩ := hf
  set st := stageState p s
  set ins := π₁ st; set frz := π₁ (π₂ st); set mrk := π₂ (π₂ st)
  set e := s % p; set lf := lh frz; set m := p + s + lf + 2; set n := m + 1
  set fuel := Exp.exp m; set M := lf + fuel; set xs := testCircuitHFS n
  have hev_fb : eoFB ins e xs fuel ≠ 0 := hev_fb_raw
  have hinv := ssInv p s
  have hins_s : Seq ins := hinv.1.1
  have hfrz_s : Seq frz := hinv.2.1
  set qs := trFB ins e xs fuel
  set blk := candidatesHFS n M
  set fb := appendSeq frz qs
  set frz' := appendSeq fb blk
  set fc := freshChoiceHFS blk fb
  have hqs_props := execOracle_transcript_props finiteBstarVal finiteBstarVal_defined ins e xs fuel
  have hblk_s : Seq blk := candidatesHFS_seq n M
  have hfb_s : Seq fb := appendSeq_seq hfrz_s qs
  have hst1_eq : stageState p (s + 1) =
      ⟪if eoFB ins e xs fuel = 1 then
          if fc = 0 then ins else ins ⁀' (fc - 1)
        else ins, ⟪frz', mrk ⁀' e⟫⟫ := by
    rw [ss_succ, stepStateVal_eq]
    dsimp only [st, ins, frz, mrk, e, lf, m, n, fuel, M, xs, qs, blk, fb, frz', fc] at hm hev_fb ⊢
    so [hp, hm, hev_fb, ↓reduceIte]
  have hfrz_s1 : π₁ (π₂ (stageState p (s + 1))) = frz' := by rw [hst1_eq, pi₂_pair, pi₁_pair]
  have hag_qs : ∀ q : V, Word q → TableMem qs q → allClockFamilyVal p q = finiteBstarVal ins q := fun q hqw hq_qs => by
    have hq_fb := (tableMem_appendSeq hfrz_s hqs_props.1 q).mpr (Or.inr hq_qs)
    have hq_frz' : TableMem (π₁ (π₂ (stageState p (s + 1)))) q := by
      rw [hfrz_s1]; exact (tableMem_appendSeq hfb_s hblk_s q).mpr (Or.inl hq_fb)
    rw [allClockFamilyVal_eq_of_frz hq_frz', hst1_eq, pi₁_pair]
    split_ifs with hev1 hfc0
    · rfl
    · obtain ⟨u, hfc_eq⟩ := succ_ne0 hfc0
      obtain ⟨_, _, _, hnm_fb⟩ := freshChoiceHFS_sound hfc_eq
      rw [hfc_eq, add_sub_self]; dsimp only [finiteBstarVal]
      rw [propext (tm_seqCons hins_s (u := u) fun heq => hnm_fb ((heq.trans (norm_of_word hqw)).symm ▸ hq_fb))]
    · rfl
  have hev_eq : evalOracle allClockFamilyVal allClockFamilyVal_defined p e xs fuel = eoFB ins e xs fuel := by
    unfold evalOracle; rw [execOracle_congr_transcript finiteBstarVal allClockFamilyVal finiteBstarVal_defined allClockFamilyVal_defined hag_qs]
  rw [hev_eq]; refine ⟨hev_fb, ?_⟩
  by_cases hev1 : eoFB ins e xs fuel = 1
  · rw [hev1]
    suffices satBoolVal allClockFamilyVal allClockFamilyVal_defined p xs = 1 by
      exact ⟨fun h => False.elim ((by norm_num : (1 : V) ≠ 2) h), fun hns => False.elim (hns this)⟩
    have hlf_lt : lf < Exp.exp m := lt_trans (b := m) (by rw [show m = lf + 1 + (p + s + 1) by dsimp only [m]; oring]; exact lt_of_lt_of_le (lt_add_one lf) le_self_add)
      (by rw [← power_two_eq_exp]; exact self_lt_two_power m)
    have hM_exp : M + 1 ≤ Exp.exp n := by
      dsimp only [M, n, fuel]; rw [exp_succ, two_mul, show lf + Exp.exp m + 1 = lf + 1 + Exp.exp m by oring]
      exact add_le_add_left (succ_le_iff_lt.mpr hlf_lt) (Exp.exp m)
    have hfc_ne : fc ≠ 0 := candidatesHFS_has_fresh hfb_s (appendSeq_lh hfrz_s qs ▸ add_le_add_right hqs_props.2.1 lf) hM_exp
    obtain ⟨u, hfc_eq⟩ := succ_ne0 hfc_ne; obtain ⟨j, hj, hu_eq, _⟩ := freshChoiceHFS_sound hfc_eq
    have hu_cw : u = candWordHFS n j := hu_eq.trans (candidatesHFS_znth n M (candidatesHFS_lh n M ▸ hj))
    have hu_nw : norm u = u := norm_of_word (hu_cw ▸ candWordHFS_word n j)
    have hu_frz' : TableMem (π₁ (π₂ (stageState p (s + 1)))) u := by
      rw [hfrz_s1]; exact (tableMem_appendSeq hfb_s hblk_s u).mpr (Or.inr ⟨hblk_s, j, hj, hu_eq.symm.trans hu_nw.symm⟩)
    have hins_s1 : π₁ (stageState p (s + 1)) = ins ⁀' u := by rw [hst1_eq, pi₁_pair]; simp [hev1, hfc_ne, hfc_eq, add_sub_self]
    have hu_ins : TableMem (π₁ (stageState p (s + 1))) u := hins_s1.symm ▸
      ⟨hins_s.seqCons u, lh ins, hins_s.lh_seqCons u ▸ lt_add_one _, (znth_append_last hins_s u).trans hu_nw.symm⟩
    rw [satBoolVal_testCircuitHFS]
    exact ⟨bitsHFS n j, bitsHFS_word n j, bitsHFS_lh n j, by
      rw [← candWordHFS, ← hu_cw, allClockFamilyVal_eq_of_frz hu_frz']; dsimp only [finiteBstarVal]; simp [hu_ins]⟩
  · have hev2 : eoFB ins e xs fuel = 2 := (observeOracle_range e _).elim (False.elim ∘ hev_fb) (·.elim (False.elim ∘ hev1) id)
    rw [hev2]; suffices satBoolVal allClockFamilyVal allClockFamilyVal_defined p xs ≠ 1 from ⟨fun _ => this, fun _ => rfl⟩
    rw [ne_eq, satBoolVal_testCircuitHFS]; rintro ⟨z, hzw, hlz, hval1⟩
    set w := prependBit 1 z; have hww := prependBit_word 1 z
    have hlw : lh w = n + 1 := by rw [prependBit_lh one_lt_two, length_of_word hzw, hlz, add_comm]
    have hnm_ins : ¬TableMem ins w := fun h => h.2.elim fun i h =>
      not_lt_of_ge (hlw ▸ norm_of_word hww ▸ h.2 ▸ (hinv.2.2.2.2.1 i h.1).2)
        (by rw [show n + 1 = lf + 1 + (p + s + 3) by dsimp only [n, m]; oring]; exact lt_of_lt_of_le (lt_add_one lf) le_self_add)
    have hins_s1 : π₁ (stageState p (s + 1)) = ins := by rw [hst1_eq, pi₁_pair]; simp [hev1]
    have hnm_T : ¬TableMem (π₁ (stageState p (s + 1 + (wlen w + 1)))) w :=
      tableMem_stageState_not_later (hins_s1.symm ▸ hnm_ins) hww hlw (wlen w + 1)
    have hval0 : allClockFamilyVal p w = 0 := by
      rw [allClockFamilyVal_eq_at_later (le_add_self : wlen w + 1 ≤ s + 1 + (wlen w + 1))]
      have hb0 : bstarVal1 w = 0 := bstarVal1_prependBit_one z
      dsimp only [finiteBstarVal]; simp [hb0, hnm_T]
    exact zero_ne_one (hval0.symm.trans hval1)

/-- Internal all-clock defeat in `Peano`: for `1 ≤ p` and `e < p`, no polynomial clock `(c, k)` lets program `e` decide `satBoolVal allClockFamilyVal p`. -/
theorem allClockFamily_defeats_all_clocks_internal {p e : V} (hp : 1 ≤ p) (he : e < p) :
    ¬∃ c k : V, ∀ x : V,
      let T := c * power (wlen x + 1) k
      (satBoolVal allClockFamilyVal allClockFamilyVal_defined p x = 1 →
        evalOracle allClockFamilyVal allClockFamilyVal_defined p e x T = 2) ∧
      (satBoolVal allClockFamilyVal allClockFamilyVal_defined p x ≠ 1 →
        evalOracle allClockFamilyVal allClockFamilyVal_defined p e x T = 1) := by
  rintro ⟨c, k, hcert⟩
  set eo := evalOracle (V := V) allClockFamilyVal allClockFamilyVal_defined
  set sb := satBoolVal (V := V) allClockFamilyVal allClockFamilyVal_defined
  have hne : ∀ x : V, eo p e x (c * power (wlen x + 1) k) ≠ 0 := fun x => by
    by_cases h : sb p x = 1; · rw [(hcert x).1 h]; norm_num
    · rw [(hcert x).2 h]; norm_num
  obtain ⟨t_stab, hstab⟩ := stageState_stabilizes p
  set N := t_stab + circuitClockThreshold c k; set s := N * p + e
  have hs_mod : s % p = e := mod_mul_add_of_lt N p he
  have hNp_ge : N ≤ N * p := by obtain ⟨p', rfl⟩ := ex_add hp; rw [show N * (1 + p') = N + N * p' by oring]; exact le_self_add
  have hs_ge_N : N ≤ s := le_trans hNp_ge le_self_add
  obtain ⟨d_stab, hd_stab⟩ := ex_add (le_trans le_self_add hs_ge_N : t_stab ≤ s)
  have hnf_s : ¬StageFires p s := hd_stab ▸ (hstab d_stab).2
  have hag_stab : ∀ q : V, allClockFamilyVal p q = finiteBstarVal (π₁ (stageState p s)) q := fun q =>
    (le_total (wlen q + 1) s).elim allClockFamilyVal_eq_at_later fun hge => by
      obtain ⟨d, hd⟩ := ex_add hge
      change finiteBstarVal (π₁ (stageState p (wlen q + 1))) q = finiteBstarVal (π₁ (stageState p s)) q
      rw [hd, hd_stab, add_assoc, (hstab _).1, (hstab d_stab).1]
  set lf_s := lh (π₁ (π₂ (stageState p s))); set m_s := p + s + lf_s + 2; set xs_s := testCircuitHFS (m_s + 1)
  set fuel_s := Exp.exp m_s; set T_s := c * power (wlen xs_s + 1) k
  have hm_ge_thr : circuitClockThreshold c k ≤ m_s := by
    rw [show m_s = s + (p + lf_s + 2) by dsimp only [m_s]; oring]; exact le_trans (le_trans le_add_self hs_ge_N) le_self_add
  have hTs_lt : T_s < fuel_s := circuit_clock_lt_exp hm_ge_thr
  obtain ⟨d_fuel, hd_fuel⟩ := ex_add (le_of_lt hTs_lt)
  have hev_fs_ne : eo p e xs_s fuel_s ≠ 0 := by rw [hd_fuel]; dsimp only [eo, T_s]; rw [evalOracle_halt_persist _ _ (hne xs_s)]; exact hne xs_s
  have hexec_s := execOracle_congr_transcript allClockFamilyVal finiteBstarVal allClockFamilyVal_defined finiteBstarVal_defined
    (param₁ := p) (param₂ := π₁ (stageState p s)) (e := e) (x := xs_s) (t := fuel_s) (fun q _ _ => (hag_stab q).symm)
  have hev_fb_s : eoFB (π₁ (stageState p s)) (s % p) xs_s fuel_s ≠ 0 := by
    rw [hs_mod]; unfold evalOracle; rw [hexec_s]; exact hev_fs_ne
  have hsh_s : SeqHas (π₂ (π₂ (stageState p s))) e := by
    by_contra hnm; exact hnf_s ⟨pos_iff_ne_zero.mp (lt_of_lt_of_le Arithmetic.zero_lt_one hp), hs_mod.symm ▸ hnm, hev_fb_s⟩
  obtain ⟨s₀, _, hs₀_mod, hfs₀⟩ := seqHas_mrk_origin hsh_s
  obtain ⟨hev₀_ne, hdefeat₀⟩ := firing_stage_defeats_internal hfs₀
  rw [hs₀_mod] at hev₀_ne hdefeat₀
  set m₀ := p + s₀ + lh (π₁ (π₂ (stageState p s₀))) + 2; set xs₀ := testCircuitHFS (m₀ + 1)
  set fuel₀ := Exp.exp m₀; set T₀ := c * power (wlen xs₀ + 1) k
  have hev_same : eo p e xs₀ fuel₀ = eo p e xs₀ T₀ := (le_total T₀ fuel₀).elim
    (fun h => by obtain ⟨d, hd⟩ := ex_add h; rw [hd]; exact evalOracle_halt_persist _ _ (hne xs₀) d)
    fun h => by obtain ⟨d, hd⟩ := ex_add h; rw [hd]; exact (evalOracle_halt_persist _ _ hev₀_ne d).symm
  by_cases hsat : sb p xs₀ = 1
  · exact (hdefeat₀.mp (hev_same.trans ((hcert xs₀).1 hsat))) hsat
  · have : (1 : V) = 2 := (((hcert xs₀).2 hsat).symm.trans hev_same.symm).trans (hdefeat₀.mpr hsat); norm_num at this

end PeanoModelProofs

/-! ### Uniform Syntactic `Peano` Theorems (`O(1)` Elaboration via `_aux`) -/

/-- Three-variable `Peano` matrix asserting that `(e, c, k)` packs into a poly-clocked solver for `satFormula O`. -/
def oracleCertMatrix (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  “k c e. ∃ w, !packDef.val w e c k ∧ ∀ x t, !clockDef.val t w x →
    ((!(satFormula O) x → !(oracleRunTrace O) 2 e x t) ∧
     (¬!(satFormula O) x → !(oracleRunTrace O) 1 e x t))”

/-- Existential-clock-erased solver certificate `oracleRawCert O` (`∃ c k, ...`) for raw program `e` against oracle `O`. -/
def oracleRawCert (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  PNP.ExistentialClockErasure.rawCert (oracleCertMatrix O)

/-- Semantic evaluation of `oracleRawCert O` in any `𝗜𝚺₁` model `V`. -/
@[simp] theorem oracleRawCert_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (O : ArithmeticSemisentence 1) (e : V) :
    (oracleRawCert O).Evalb ![e] ↔
      ∃ c k : V, ∀ x : V,
        ((satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, e, x, clock (pack e c k) x]) ∧
        (¬(satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, e, x, clock (pack e c k) x]) := by
  unfold oracleRawCert oracleCertMatrix PNP.ExistentialClockErasure.rawCert
  generalize satFormula O = SF; generalize oracleRunTrace O = RT; eval_sigma
  exact exists_congr fun c => exists_congr fun k =>
    ⟨fun h => h.elim fun _ hw x => hw.2 x _ (hw.1 ▸ rfl), fun h => ⟨_, rfl, fun x _ ht => ht ▸ h x⟩⟩

/-- `Peano` proves `allClockFamilyDef 0` agrees pointwise with `bstarDef`. -/
theorem pa_allClockFamily_zero :
    Peano ⊢ (“∀ q, (!allClockFamilyDef 0 q ↔ !bstarDef q)” : ArithmeticSentence) := by
  have hAF := @allClockFamilyDef_eval; have hB := @bstarDef_eval
  generalize allClockFamilyDef = AF at hAF ⊢; generalize bstarDef = B at hB ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; intro q
  change AF.Evalb ![0, q] ↔ B.Evalb ![q]; rw [hAF, hB, allClockFamilyVal_zero_param]

/-- `Peano` proves prefix agreement between `allClockFamilyDef p` and `bstarDef` on all words of length `≤ p`. -/
theorem pa_allClockFamily_prefix :
    Peano ⊢ (“∀ p q l, !WordNormalization.lengthDef.val l q → l ≤ p →
      (!allClockFamilyDef p q ↔ !bstarDef q)” : ArithmeticSentence) := by
  have hAF := @allClockFamilyDef_eval; have hB := @bstarDef_eval
  generalize allClockFamilyDef = AF at hAF ⊢; generalize bstarDef = B at hB ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; intro p q _ hl hle
  change AF.Evalb ![p, q] ↔ B.Evalb ![q]; rw [hAF, hB, allClockFamilyVal_prefix (hl ▸ hle)]

/-- `Peano` proves every `allClockFamilyDef p` has a reserved finite-table support `e` of length `≤ p`. -/
theorem pa_allClockFamily_reserved_support :
    Peano ⊢ (“∀ p, ∃ e, !reservedTableDef.val e ∧ ∃ le, !lhDef.val le e ∧ le ≤ p ∧
      ∀ q, (!allClockFamilyDef p q ↔ !finiteBstarDef e q)” : ArithmeticSentence) := by
  have hAF := @allClockFamilyDef_eval; have hFB := @finiteBstarDef_eval
  generalize allClockFamilyDef = AF at hAF ⊢; generalize finiteBstarDef = FB at hFB ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; intro p
  obtain ⟨e, hres, hle, hag⟩ := allClockFamily_internal_support p
  exact ⟨e, hres, lh e, rfl, hle, fun q => by change AF.Evalb ![p, q] ↔ FB.Evalb ![e, q]; rw [hAF, hFB, hag q]⟩

private theorem model_allClockFamily_linear_solver {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) {p : M}
    (hag : ∀ q : M, Word q → (O.Evalb ![q] ↔ allClockFamilyVal p q = 1)) :
    ∃ e : M, ReservedTable e ∧ ∀ x : M,
      ((satFormula O).Evalb ![x] →
        (oracleRunTrace O).Evalb
          ![2, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) ∧
      (¬(satFormula O).Evalb ![x] →
        (oracleRunTrace O).Evalb
          ![1, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) := by
  have hsol := pa_one_query_solver O
  generalize oracleRunTrace O = RT at hsol ⊢
  have hs := Theory.Proof.sound hsol (pM M); eval_sigma at hs
  obtain ⟨e, hres, _, hsup⟩ := allClockFamily_internal_support p
  obtain ⟨_, rfl, hrun0⟩ := hs e
  have hrun := fun x => hrun0 x _ _ rfl rfl
  refine ⟨e, hres, fun x => ?_⟩
  have hag_val : ∀ q : M, Word q → (O.Evalb ![q] ↔ finiteBstarVal e q = 1) :=
    fun q hq => (hag q hq).trans (by rw [hsup q])
  have hpkt_iff : O.Evalb ![encodePacketHFS e x 0] ↔ (satFormula O).Evalb ![x] := by
    rw [hag_val _ (encodePacketHFS_word e x 0), finiteBstarVal_packet hres,
      satFormula_iff_satBoolVal finiteBstarVal finiteBstarVal_defined (fun q hq _ => hag_val q hq)]
  rw [← hpkt_iff]; exact hrun x

/-- `Peano` proves any oracle `O` matching `allClockFamilyDef p` on valid words admits a compiled linear-time 1-query solver. -/
theorem pa_allClockFamily_linear_solver (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ p, (∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !allClockFamilyDef p q)) →
      ∃ e c, !reservedTableDef.val e ∧ !compileOneQueryDef.val c e ∧ ∀ x l,
        !WordNormalization.lengthDef.val l x →
        ((!(satFormula O) x → !(oracleRunTrace O) 2 c x ((3 * e + 31) * (l + 1))) ∧
         (¬!(satFormula O) x → !(oracleRunTrace O) 1 c x ((3 * e + 31) * (l + 1))))” :
      ArithmeticSentence) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (p : M),
      (∀ q : M, Word q → (O.Evalb ![q] ↔ allClockFamilyDef.Evalb ![p, q])) →
      ∃ e : M, ReservedTable e ∧ ∀ x : M,
        ((satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) ∧
        (¬(satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, compileOneQuery e, x, (3 * e + 31) * (wlen x + 1)]) :=
    fun p hag => model_allClockFamily_linear_solver O fun q hq => (hag q hq).trans (allClockFamilyDef_eval p q)
  generalize allClockFamilyDef = AF at hm ⊢; generalize satFormula O = SF at hm ⊢; generalize oracleRunTrace O = RT at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma
  intro p hp; obtain ⟨e, hres, hx⟩ := hm p hp; exact ⟨e, compileOneQuery e, hres, rfl, fun x _ hl => hl ▸ hx x⟩

/-- `Peano` proves any oracle `O` matching `allClockFamilyDef p` on valid words satisfies `∃ e, oracleRawCert O e`. -/
theorem pa_allClockFamily_solves_oracle (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ p, (∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !allClockFamilyDef p q)) →
      ∃ e, !(oracleRawCert O) e” : ArithmeticSentence) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (p : M),
      (∀ q : M, Word q → (O.Evalb ![q] ↔ allClockFamilyDef.Evalb ![p, q])) → ∃ e : M, (oracleRawCert O).Evalb ![e] := fun p hag => by
    obtain ⟨e_tab, _, hrun⟩ := model_allClockFamily_linear_solver O fun q hq => (hag q hq).trans (allClockFamilyDef_eval p q)
    refine ⟨compileOneQuery e_tab, (oracleRawCert_eval O _).mpr ⟨3 * e_tab + 31, 1, fun x => ?_⟩⟩
    have hclk : clock (pack (compileOneQuery e_tab) (3 * e_tab + 31) 1) x = (3 * e_tab + 31) * (wlen x + 1) := by
      so [clock, coefficient_pack, exponent_pack, power_one]
    rw [hclk]; exact hrun x
  generalize allClockFamilyDef = AF at hm ⊢; generalize oracleRawCert O = RC at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact hm (M := M)

/-- `Peano` proves any oracle `O` matching `allClockFamilyDef p` (`p ≥ 1`) defeats every raw program `e < p` across all polynomial clocks. -/
theorem pa_allClockFamily_defeats_oracle (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ p, 1 ≤ p → (∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !allClockFamilyDef p q)) →
      ∀ e < p, ¬!(oracleRawCert O) e” : ArithmeticSentence) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (p : M),
      1 ≤ p → (∀ q : M, Word q → (O.Evalb ![q] ↔ allClockFamilyDef.Evalb ![p, q])) →
      ∀ e : M, e < p → ¬(oracleRawCert O).Evalb ![e] := fun {M} _ _ p hp hag e he hcert => by
    obtain ⟨c, k, hall⟩ := (oracleRawCert_eval O e).mp hcert
    apply allClockFamily_defeats_all_clocks_internal hp he
    have hag_val : ∀ q : M, Word q → (O.Evalb ![q] ↔ allClockFamilyVal p q = 1) := fun q hq => (hag q hq).trans (allClockFamilyDef_eval p q)
    refine ⟨c, k, fun x => ?_⟩
    set T := c * power (wlen x + 1) k
    have hclk : clock (pack e c k) x = T := by simp [clock, T]
    have hsat_iff : (satFormula O).Evalb ![x] ↔ satBoolVal allClockFamilyVal allClockFamilyVal_defined p x = 1 :=
      satFormula_iff_satBoolVal allClockFamilyVal allClockFamilyVal_defined (fun q hq _ => hag_val q hq)
    have hextr : ∀ {b : M}, (oracleRunTrace O).Evalb ![b, e, x, T] → evalOracle allClockFamilyVal allClockFamilyVal_defined p e x T = b := fun {b} hr =>
      ((oracleRunTrace_eval O b e x T).mp hr).2.elim fun _ htr => by
        unfold evalOracle; rw [← isOracleTrace_eq_execOracle allClockFamilyVal allClockFamilyVal_defined hag_val htr.1 T (le_refl T)]; exact htr.2.symm
    obtain ⟨h1, h2⟩ := hall x; rw [hclk] at h1 h2
    exact ⟨fun hs => hextr (h1 (hsat_iff.mpr hs)), fun hns => hextr (h2 fun hs' => hns (hsat_iff.mp hs'))⟩
  generalize allClockFamilyDef = AF at hm ⊢; generalize oracleRawCert O = RC at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact hm (M := M)

private theorem pa_allClock_defeats_model (O RC : ArithmeticSemisentence 1) (AF : ArithmeticSemisentence 2)
    (hd : Peano ⊢ (“∀ p, 1 ≤ p → (∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !AF p q)) →
      ∀ e < p, ¬!RC e” : ArithmeticSentence))
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] :
    ∀ p : M, 1 ≤ p → (∀ q : M, Word q → (O.Evalb ![q] ↔ AF.Evalb ![p, q])) → ∀ e < p, ¬RC.Evalb ![e] := by
  have hs := Theory.Proof.sound hd (pM M); eval_sigma at hs ⊢; exact hs

/-- `Peano` proves `allClockFamilyAt p` (`1 ≤ p`) defeats every raw program `e < p` across all polynomial clocks. -/
theorem pa_allClockFamilyAt_defeats_all_clocks {p : Nat} (hp : 1 ≤ p) :
    Peano ⊢ (“∀ e < ↑p, ¬!(oracleRawCert (allClockFamilyAt p)) e” : ArithmeticSentence) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (e : M), e < (p : M) → ¬(oracleRawCert (allClockFamilyAt p)).Evalb ![e] :=
    fun {M} _ _ e he => pa_allClock_defeats_model (allClockFamilyAt p) (oracleRawCert (allClockFamilyAt p)) allClockFamilyDef
      (pa_allClockFamily_defeats_oracle (allClockFamilyAt p)) (p : M) (by exact_mod_cast hp)
      (fun q _ => (allClockFamilyAt_eval p q).trans (allClockFamilyDef_eval (p : M) q).symm) e he
  generalize oracleRawCert (allClockFamilyAt p) = RC at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; exact hm (M := M)

/-- Uniform `Peano` theorem combining reserved-table support and simultaneous all-clock defeat for all `p ≥ 1` and `e < p`. -/
theorem pa_allClockFamily_defeats_all_clocks :
    Peano ⊢ (“∀ p, 1 ≤ p → ∃ e_tab, !reservedTableDef.val e_tab ∧
      (∀ q, (!allClockFamilyDef p q ↔ !finiteBstarDef e_tab q)) ∧
      ∀ e < p, ¬∃ c k, ∀ x l t,
        !WordNormalization.lengthDef.val l x → !powerDef.val t k (l + 1) →
        ((!(sbFB).val 1 e_tab x →
            !(evFB).val 2 e_tab e x (c * t)) ∧
         (¬!(sbFB).val 1 e_tab x →
            !(evFB).val 1 e_tab e x (c * t)))” :
      ArithmeticSentence) := by
  have hAF := @allClockFamilyDef_eval; have hFB := @finiteBstarDef_eval
  have hS : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e x : V),
      (sbFB).val.Evalb ![1, e, x] ↔ satBoolVal finiteBstarVal finiteBstarVal_defined e x = 1 :=
    fun e x => (satBoolValDef_eval finiteBstarVal finiteBstarVal_defined 1 e x).trans eq_comm
  have hEv : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z e c x t : V),
      (evFB).val.Evalb ![z, e, c, x, t] ↔ z = eoFB e c x t :=
    fun z e c x t => evalOracleDef_eval finiteBstarVal finiteBstarVal_defined z e c x t
  generalize allClockFamilyDef = AF at hAF ⊢; generalize finiteBstarDef = FB at hFB ⊢
  generalize sbFB = S at hS ⊢; generalize evFB = Ev at hEv ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma; intro p hp
  obtain ⟨e_tab, hres, _, hsup⟩ := allClockFamily_internal_support p
  refine ⟨e_tab, hres, fun q => by change AF.Evalb ![p, q] ↔ FB.Evalb ![e_tab, q]; rw [hAF, hFB, hsup q],
    fun e he hck => hck.elim fun c hck => hck.elim fun k hall => allClockFamily_defeats_all_clocks_internal hp he ⟨c, k, fun x => ?_⟩⟩
  set T := c * power (wlen x + 1) k
  have hsat_eq : satBoolVal finiteBstarVal finiteBstarVal_defined e_tab x = satBoolVal allClockFamilyVal allClockFamilyVal_defined p x :=
    satBoolVal_congr_short finiteBstarVal allClockFamilyVal finiteBstarVal_defined allClockFamilyVal_defined fun q _ _ => by rw [hsup q]
  have hev_eq : eoFB e_tab e x T = evalOracle allClockFamilyVal allClockFamilyVal_defined p e x T := by
    unfold evalOracle; rw [execOracle_congr_transcript allClockFamilyVal finiteBstarVal allClockFamilyVal_defined finiteBstarVal_defined (fun q _ _ => (hsup q).symm)]
  obtain ⟨h1, h2⟩ := hall x _ _ rfl rfl
  exact ⟨fun hs => hev_eq ▸ ((hEv 2 e_tab e x T).mp (h1 ((hS e_tab x).mpr (hsat_eq.trans hs)))).symm,
    fun hns => hev_eq ▸ ((hEv 1 e_tab e x T).mp (h2 fun hs' => hns (hsat_eq.symm.trans ((hS e_tab x).mp hs')))).symm⟩

end PeanoStabilizationAndDefeat

/-! ## Section 5: Standalone All-Clock Consistency-Switched Oracle Corollary -/

section SwitchedOracleCorollary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.WordNormalization PNP.ArithmeticCircuitClosure
open PNP.WitnessBoundedTrigger PNP.WitnessBoundedSwitch PNP.OracleTrigger
open PNP.ExistentialClockErasure PNP.StandardRoot PNP.NegativeTranslation

/-- Consistency-switched oracle transitioning from `bstar` to `allClockFamily (r + 1)`
at the least witness-bounded contradiction hit stage `r`. -/
noncomputable def allClockSwitchedOracle : Word → Bool :=
  triggeredOracle List.length bstar (fun r => allClockFamily (r + 1)) hit

open Primrec in
private theorem firstTrigger_hit_primrec : Primrec (firstTrigger hit) := by
  let init : Unit → Option Nat := fun _ => if hit 0 then some 0 else none
  let step : Unit → Nat → Option Nat → Option Nat := fun _ n acc =>
    match acc with | some p => some p | none => if hit (n + 1) then some (n + 1) else none
  have hstep : Primrec (fun v : Unit × (Nat × Option Nat) => step v.1 v.2.1 v.2.2) :=
    (option_casesOn (snd.comp snd)
      (Primrec.ite (Primrec.eq.comp (hit_primrec.comp (succ.comp (fst.comp snd))) (const true))
        (option_some.comp (succ.comp (fst.comp snd))) (const none))
      (option_some.comp snd).to₂).of_eq fun ⟨_, _, acc⟩ => by cases acc <;> rfl
  exact ((OracleLimit.iterate_primrec init step (const _) hstep).comp (const ()) Primrec.id).of_eq fun b => by
    induction b with | zero => rfl | succ n ih => exact congrArg (step () n) ih

/-- Primitive-recursiveness of the consistency-switched oracle `allClockSwitchedOracle`. -/
theorem allClockSwitchedOracle_primrec : Primrec allClockSwitchedOracle :=
  (Primrec.option_casesOn (firstTrigger_hit_primrec.comp Primrec.list_length) bstar_primrec
    (allClockFamily_primrec.comp (Primrec.succ.comp Primrec.snd) Primrec.fst).to₂).of_eq fun q => by
    unfold allClockSwitchedOracle triggeredOracle
    cases firstTrigger hit q.length <;> rfl

/-- Assuming `Consistent Peano`, `allClockSwitchedOracle` equals baseline `bstar` everywhere on `Nat`. -/
theorem allClockSwitchedOracle_eq_bstar [Entailment.Consistent Peano] :
    allClockSwitchedOracle = bstar := by
  apply no_trigger_eq_baseline
  intro s
  cases hh : hit s
  · rfl
  · obtain ⟨p, hp, hprf⟩ := hit_implies_proof (V := Nat) s ((hit_iff s).mp hh)
    have hn : ∀ p : Nat, @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation p s →
        ¬Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : Nat) := by
      simpa [models_iff, PNP.FiniteObstruction.boundedProofLE_eval, numeral_eq_natCast] using
        Theory.Proof.sound (PNP.FiniteObstruction.bounded_inclusive_refutation s)
          (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)
    exact False.elim (hn p hp hprf)

/-- Parameterized arithmetic formula builder for the consistency-switched oracle. -/
noncomputable def allClockSwitchedOracleDefOf
    (AF : ArithmeticSemisentence 2) (B : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 1 :=
  “q. (∃ l, !WordNormalization.lengthDef.val l q ∧ ∃ r <⁺ l,
        !leastHitDef.val r ∧ !AF (r + 1) q) ∨
      (∀ l, !WordNormalization.lengthDef.val l q →
        (∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !B q)”

/-- Internal arithmetic representation of `allClockSwitchedOracle`. -/
noncomputable def allClockSwitchedOracleDef : ArithmeticSemisentence 1 :=
  allClockSwitchedOracleDefOf allClockFamilyDef bstarDef

/-- Semantic evaluation of `allClockSwitchedOracleDef` in any `𝗜𝚺₁` model `V`. -/
theorem allClockSwitchedOracleDef_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (q : V) :
    allClockSwitchedOracleDef.Evalb ![q] ↔
      (∃ r : V, r ≤ wlen q ∧
        leastHitDef.val.Evalb ![r] ∧ allClockFamilyVal (r + 1) q = 1) ∨
      ((∀ r : V, r ≤ wlen q → ¬leastHitDef.val.Evalb ![r]) ∧
        bstarVal1 q = 1) := by
  unfold allClockSwitchedOracleDef
  have hAF := @allClockFamilyDef_eval V _ _; have hB := @bstarDef_eval V _ _
  generalize allClockFamilyDef = AF at hAF ⊢; generalize bstarDef = B at hB ⊢
  unfold allClockSwitchedOracleDefOf; eval_sigma; so [hAF, hB, lt_succ_iff_le]
  exact or_congr ⟨by rintro ⟨_, rfl, r, hr, h⟩; exact ⟨r, hr, h⟩, by rintro ⟨r, hr, h⟩; exact ⟨_, rfl, r, hr, h⟩⟩
    ⟨fun h => h _ rfl, fun h _ hl => hl ▸ h⟩

/-- Exact standard-`Nat` correspondence between `allClockSwitchedOracleDef` and `allClockSwitchedOracle`. -/
theorem allClockSwitchedOracleDef_nat (q : Word) :
    allClockSwitchedOracleDef.Evalb (M := Nat) ![encodeWordNat q] ↔
      allClockSwitchedOracle q = true := by
  rw [allClockSwitchedOracleDef_eval]
  have hl : (WordNormalization.length (V := Nat) (encodeWordNat q) : Nat) = q.length := by
    simpa [encodeWordNat_eq] using length_encodeWord (V := Nat) q
  unfold allClockSwitchedOracle triggeredOracle
  cases hft : firstTrigger hit q.length with
  | none =>
      have hnone := (firstTrigger_none_iff hit q.length).mp hft
      have hno_lh : ∀ r : Nat, @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation
          r (WordNormalization.length (V := Nat) (encodeWordNat q)) →
          ¬leastHitDef.val.Evalb (M := Nat) ![r] := by
        intro r hr hlr
        have hr_nat : r ≤ q.length := by
          rw [hl] at hr
          rcases hr with rfl | hlt
          · exact Nat.le_refl _
          · exact Nat.le_of_lt hlt
        have hhit_r : hit r = true := (hit_iff r).mpr ((leastHitDef_eval r).mp hlr).1
        rw [hnone r hr_nat] at hhit_r; contradiction
      rw [bstarVal1_nat]
      exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => False.elim (hno_lh r hr.1 hr.2.1))
          (fun hx => by cases hbq : bstar q with | false => have h2 := hx.2; rw [hbq] at h2; exact False.elim (zero_ne_one h2) | true => rfl),
        fun hb => Or.inr ⟨hno_lh, by simp [hb]⟩⟩
  | some r₀ =>
      obtain ⟨hr₀_le, hr₀_hit, hr₀_min⟩ := firstTrigger_some_spec hit q.length r₀ hft
      have hr₀_lh : leastHitDef.val.Evalb (M := Nat) ![r₀] := by
        rw [leastHitDef_eval]
        refine ⟨(hit_iff r₀).mp hr₀_hit, fun r hr hhr => ?_⟩
        have htr : hit r = true := (hit_iff r).mpr hhr
        rw [hr₀_min r hr] at htr; contradiction
      have hr₀_le_f : @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation
          r₀ (WordNormalization.length (V := Nat) (encodeWordNat q)) := by
        rw [hl]; exact (Nat.le_iff_lt_or_eq.mp hr₀_le).elim Or.inr Or.inl
      refine ⟨fun h => h.elim (fun hx => hx.elim fun r hr => ?_) (fun hx => False.elim (hx.1 r₀ hr₀_le_f hr₀_lh)),
        fun hfam => Or.inl ⟨r₀, hr₀_le_f, hr₀_lh, by erw [allClockFamilyVal_nat (r₀ + 1) q]; simp [hfam]⟩⟩
      have hval := hr.2.2
      rw [leastHit_unique (V := Nat) hr.2.1 hr₀_lh] at hval
      erw [allClockFamilyVal_nat (r₀ + 1) q] at hval
      cases hfq : allClockFamily (r₀ + 1) q <;> simp [hfq] at hval ⊢

/-- In any `𝗜𝚺₁` model `V` with least contradiction-hit stage `r₀`, `allClockSwitchedOracleDef` agrees globally with `allClockFamilyVal (r₀ + 1)`. -/
theorem allClockSwitchedOracleDef_at_leastHit {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {r₀ : V} (hr₀ : leastHitDef.val.Evalb ![r₀]) (q : V) :
    allClockSwitchedOracleDef.Evalb ![q] ↔ allClockFamilyVal (r₀ + 1) q = 1 := by
  rw [allClockSwitchedOracleDef_eval]
  rcases le_or_gt r₀ (wlen q) with hle | hgt
  · exact ⟨fun h => h.elim (fun hx => hx.elim fun _ hr => leastHit_unique hr.2.1 hr₀ ▸ hr.2.2)
        (fun hx => False.elim (hx.1 r₀ hle hr₀)),
      fun hv => Or.inl ⟨r₀, hle, hr₀, hv⟩⟩
  · have hno : ∀ r : V, r ≤ wlen q → ¬leastHitDef.val.Evalb ![r] :=
      fun r hr hlr => not_lt_of_ge (leastHit_unique hlr hr₀ ▸ hr) hgt
    rw [allClockFamilyVal_prefix (le_of_lt (lt_trans hgt (lt_add_one r₀)))]
    exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => False.elim (hno r hr.1 hr.2.1)) And.right,
      fun hb => Or.inr ⟨hno, hb⟩⟩

/-- In any `𝗜𝚺₁` model `V` with no `Peano` contradiction proof, `allClockSwitchedOracleDef` agrees globally with `allClockFamilyVal 0` (`bstar`). -/
theorem allClockSwitchedOracleDef_without_hit {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (hno_prf : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (q : V) :
    allClockSwitchedOracleDef.Evalb ![q] ↔ allClockFamilyVal 0 q = 1 := by
  have hno_lh : ∀ r : V, ¬leastHitDef.val.Evalb ![r] := fun r hlr =>
    hno_prf ((exists_hit_iff_proof (V := V)).mp ⟨r, ((leastHitDef_eval r).mp hlr).1⟩)
  rw [allClockSwitchedOracleDef_eval, allClockFamilyVal_zero_param]
  exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => False.elim (hno_lh r hr.2.1)) And.right,
    fun hb => Or.inr ⟨fun r _ => hno_lh r, hb⟩⟩

/-- `Peano` unconditionally proves `∃¹ (oracleRawCert allClockSwitchedOracleDef)`. -/
theorem pa_allClockSwitched_solver_exists :
    Peano ⊢ ∃¹ (oracleRawCert allClockSwitchedOracleDef) := by
  have hs := pa_allClockFamily_solves_oracle allClockSwitchedOracleDef
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      (∀ p : M, (∀ q : M, Word q → (allClockSwitchedOracleDef.Evalb ![q] ↔ allClockFamilyDef.Evalb ![p, q])) →
        ∃ e : M, (oracleRawCert allClockSwitchedOracleDef).Evalb ![e]) →
      ∃ e : M, (oracleRawCert allClockSwitchedOracleDef).Evalb ![e] := fun {M} _ _ hm' => by
    by_cases hp : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
    · obtain ⟨r₀, hr₀⟩ := exists_leastHit hp
      exact hm' (r₀ + 1) fun q _ => (allClockSwitchedOracleDef_at_leastHit hr₀ q).trans (allClockFamilyDef_eval (r₀ + 1) q).symm
    · exact hm' 0 fun q _ => (allClockSwitchedOracleDef_without_hit hp q).trans (allClockFamilyDef_eval 0 q).symm
  generalize oracleRawCert allClockSwitchedOracleDef = RC at hs hm ⊢
  generalize allClockSwitchedOracleDef = O at hs hm; generalize allClockFamilyDef = AF at hs hm
  apply complete.{0} Peano _; intro M _ _
  have hm' := Theory.Proof.sound hs (pM M); eval_sigma at hm' ⊢; exact hm hm'

/-- `Peano` proves that certifying any concrete raw program `e` forces any contradiction proof to lie below `e`. -/
theorem pa_allClockSwitched_named_forces_cutoff (e : Nat) :
    Peano ⊢ (oracleRawCert allClockSwitchedOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)] 🡒
      (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE e) := by
  have hm : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      (oracleRawCert allClockSwitchedOracleDef).Evalb ![(ORingStructure.numeral e : M)] →
      ∀ p_prf : M, Proof Peano p_prf (⌜(⊥ : ArithmeticSentence)⌝ : M) →
        ∃ p₀ ≤ (ORingStructure.numeral e : M), Proof Peano p₀ (⌜(⊥ : ArithmeticSentence)⌝ : M) := fun {M} _ _ hcert p_prf hprf => by
    obtain ⟨r₀, hr₀⟩ := exists_leastHit ⟨p_prf, hprf⟩
    have hm' := pa_allClock_defeats_model allClockSwitchedOracleDef (oracleRawCert allClockSwitchedOracleDef)
      allClockFamilyDef (pa_allClockFamily_defeats_oracle allClockSwitchedOracleDef) (M := M)
    have hag : ∀ q : M, Word q → (allClockSwitchedOracleDef.Evalb ![q] ↔ allClockFamilyDef.Evalb ![r₀ + 1, q]) :=
      fun q _ => (allClockSwitchedOracleDef_at_leastHit hr₀ q).trans (allClockFamilyDef_eval (r₀ + 1) q).symm
    have hr₀_le : r₀ ≤ (ORingStructure.numeral e : M) :=
      le_trans (le_of_lt (lt_add_one r₀)) (not_lt.mp fun hlt => hm' (r₀ + 1) le_add_self hag _ hlt hcert)
    obtain ⟨p₀, hp₀_le, hp₀_prf⟩ := hit_implies_proof r₀ ((leastHitDef_eval r₀).mp hr₀).1
    exact ⟨p₀, le_trans hp₀_le hr₀_le, hp₀_prf⟩
  generalize oracleRawCert allClockSwitchedOracleDef = RC at hm ⊢
  apply complete.{0} Peano _; intro M _ _; eval_sigma
  so [Semiformula.eval_rew, Rew.q_subst, Function.comp_def, Matrix.empty_eq, PNP.FiniteObstruction.someProof_eval, PNP.FiniteObstruction.boundedProofLE_eval]
  exact fun hcert hp => hp.elim fun p_prf hprf => hm (by rwa [numeral_eq_natCast]) p_prf hprf

/-- Assuming `Consistent Peano`, no concrete raw program `e : Nat` is `Peano`-provably certified for `allClockSwitchedOracleDef`. -/
theorem pa_allClockSwitched_no_named_certificate [Entailment.Consistent Peano] (e : Nat) :
    Peano ⊬ (oracleRawCert allClockSwitchedOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ e
    (pa_allClockSwitched_named_forces_cutoff e)

/-- Combined `Peano` switch theorem: `Peano` proves a solver exists for `allClockSwitchedOracleDef`, yet certifies no concrete program `e`. -/
theorem pa_allClockSwitched_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ (oracleRawCert allClockSwitchedOracleDef)) ∧
      ∀ e : Nat, Peano ⊬ (oracleRawCert allClockSwitchedOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_allClockSwitched_solver_exists, pa_allClockSwitched_no_named_certificate⟩

/-- Negative `Heyting` consequences for `allClockSwitchedOracleDef` under `Consistent Peano`: `∼∼∃` is provable, while `∃` and stability fail. -/
theorem heyting_allClockSwitched_negative_consequences [Entailment.Consistent Peano] :
    let R := oracleRawCert allClockSwitchedOracleDef
    (Heyting ⊢ ∼∼(∃¹ Rᴺ)) ∧ (Heyting ⊬ ∃¹ Rᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ Rᴺ) 🡒 ∃¹ Rᴺ)) :=
  rawCert_negative_consequences (oracleCertMatrix allClockSwitchedOracleDef)
    pa_allClockSwitched_solver_exists pa_allClockSwitched_no_named_certificate

end SwitchedOracleCorollary

end PNP.OracleRawProgramLimit
