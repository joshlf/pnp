/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIS90DlogtimeUniformityCore
import PNP.BIS90FirstOrderBitLogicCore
import PNP.BIS90AC0FOBitEquivalenceTheorem
import PNP.UniformityWithinNC1BIS90Atlas
/-!
# Dynamic Descriptive Complexity: `DynProp`, `DynQF`, `DynFO`, and `DynFO = DynAC⁰`
1. Hierarchy inclusions `dynProp_subset_dynQF` and `dynQF_subset_dynFO` (`DynProp ⊆ DynQF ⊆ DynFO`);
2. Constructive equivalence `dynFO_iff_dynAC0` (`DynFO = DynAC⁰`) bridging `BIS90*` and `PARITY ∉ FO[BIT]`;
3. Forest reachability (`DynProp`), `Dyck₁` (`DynFO`), `decide` witnesses, and attribution to
   `https://github.com/PierreSenellart/descriptive-complexity` (static `FO`/`TC`/`LFP` only, `0` `DynFO`).
-/
namespace PNP.DynFOAndDynAC0Definability
open PNP.BIS90DlogtimeUniformityCore PNP.BIS90FirstOrderBitLogicCore
open PNP.BIS90AC0FOBitEquivalenceTheorem PNP.UniformityWithinNC1BIS90Atlas
private theorem z2 : 0 < 2 := by decide
private theorem o2 : 1 < 2 := by decide
private abbrev lg2 (n : Nat) := Nat.log2 (n - 1)
private theorem p2 {n} (hn : 2 ≤ n) : 0 < n := Nat.lt_of_lt_of_le z2 hn
private theorem foOi {k P Q} (h : FODef (k := k) P) (e : ∀ {N w env}, P N w env ↔ Q N w env) : FODef (k := k) Q :=
  h.ofIff fun _ _ _ => e
private theorem fin2_eq {α : Sort _} {f g : Fin 2 → α} (h0 : f ⟨0, z2⟩ = g ⟨0, z2⟩)
    (h1 : f ⟨1, o2⟩ = g ⟨1, o2⟩) : f = g := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private theorem snocEnv2_cast {n k} (env : Fin k → Fin n) (a b : Fin n) (i : Fin k) :
    snocEnv (snocEnv env a) b i.castSucc.castSucc = env i := by rw [snocEnv_castSucc, snocEnv_castSucc]
/-! ## Section 1: Finite Relational Schemas, Structures, Updates, and Dynamic Programs -/
/-- Finite relational signature specifying `numRels` relation symbols and their arities. -/
structure RelSchema where
  numRels : Nat
  arity : Fin numRels → Nat
/-- Empty relational signature with zero relation symbols. -/
abbrev zeroRelSchema : RelSchema where numRels := 0; arity := Fin.elim0
/-- Finite auxiliary function signature specifying `numFns` function symbols and their arities. -/
structure FnSchema where
  numFns : Nat
  arity : Fin numFns → Nat
/-- Empty function signature with zero function symbols (`DynProp` and `DynFO`). -/
abbrev zeroFnSchema : FnSchema where numFns := 0; arity := Fin.elim0
/-- Tuple of `k` domain elements over `Fin n`. -/
abbrev RelTuple (n k : Nat) := Fin k → Fin n
/-- Computable tuple equality predicate over `Fin n`. -/
def tupleEqBool {n k : Nat} (t₁ t₂ : RelTuple n k) : Bool := finAllBool fun i => decide (t₁ i = t₂ i)
/-- `tupleEqBool t₁ t₂ = true` holds if and only if `t₁ = t₂`. -/
theorem tupleEqBool_iff {n k : Nat} (t₁ t₂ : RelTuple n k) : tupleEqBool t₁ t₂ = true ↔ t₁ = t₂ := by
  unfold tupleEqBool; rw [finAllBool_iff]; exact ⟨fun h => funext fun i => of_decide_eq_true (h i),
    fun h i => by rw [h]; exact decide_eq_true rfl⟩
/-- Finite relational structure over schema `σ` on domain `Fin n`. -/
structure FinStruct (σ : RelSchema) (n : Nat) where
  rel : (r : Fin σ.numRels) → RelTuple n (σ.arity r) → Bool
/-- Extensionality for `FinStruct`. -/
@[ext] theorem FinStruct.ext {σ : RelSchema} {n : Nat} {S₁ S₂ : FinStruct σ n}
    (h : ∀ r t, S₁.rel r t = S₂.rel r t) : S₁ = S₂ := by cases S₁; cases S₂; congr 1; funext r t; exact h r t
/-- Empty relational structure where every tuple evaluates to `false`. -/
def emptyStruct (σ : RelSchema) (n : Nat) : FinStruct σ n where rel _ _ := false
/-- Single-tuple update operation: insertion or deletion. -/
inductive DynOp where | insert | delete deriving DecidableEq, Repr
/-- Single-tuple update on relation `relIdx` at tuple `args` in schema `σ` over `Fin n`. -/
structure DynUpdate (σ : RelSchema) (n : Nat) where
  op : DynOp
  relIdx : Fin σ.numRels
  args : RelTuple n (σ.arity relIdx)
/-- Apply a single-tuple update `u` to relational structure `S`. -/
def applyUpdate {σ : RelSchema} {n : Nat} (S : FinStruct σ n) (u : DynUpdate σ n) : FinStruct σ n where
  rel r t := if hr : r = u.relIdx then
      if tupleEqBool t (hr ▸ u.args) then match u.op with | .insert => true | .delete => false else S.rel r t
    else S.rel r t
/-- Apply a finite list of single-tuple updates sequentially from left to right. -/
def applyTrace {σ : RelSchema} {n : Nat} (S : FinStruct σ n) (tr : List (DynUpdate σ n)) : FinStruct σ n :=
  tr.foldl applyUpdate S
private theorem dL {α : Sort _} {c : Prop} [Decidable c] (hc : c) {t : c → α} {e : ¬ c → α} :
    dite c t e = t hc := dite_eq_left_of_eq_true (eq_true hc)
private theorem dR {α : Sort _} {c : Prop} [Decidable c] (hc : ¬ c) {t : c → α} {e : ¬ c → α} :
    dite c t e = e hc := dite_eq_right_of_eq_false (eq_false hc)
private abbrev fin0Fn {α : Sort _} : Fin 0 → α := Fin.elim0
private abbrev zFn {n} : (f : Fin zeroFnSchema.numFns) → RelTuple n (zeroFnSchema.arity f) → Fin n :=
  fun f => Fin.elim0 f
/-- Canonical value in `Fin n` (for `n > 0`) for schema constant index `i : Fin nConsts`. -/
def constVal (n : Nat) (hn : 0 < n) {nConsts : Nat} (i : Fin nConsts) : Fin n := ⟨i.val % n, Nat.mod_lt _ hn⟩
private theorem constVal0_eq (n) (hn : 0 < n) : constVal n hn (nConsts := 0) = fin0Fn := funext fun e => Fin.elim0 e
mutual
  /-- First-order / quantifier-free terms over variables `Fin k`, constants `Fin nConsts`, and `fnσ`. -/
  inductive DynTerm (fnσ : FnSchema) (nConsts : Nat) (k : Nat) : Type where
    | var (x : Fin k) : DynTerm fnσ nConsts k | constSym (c : Fin nConsts) : DynTerm fnσ nConsts k
    | fnApp (f : Fin fnσ.numFns) (args : DynTermVec fnσ nConsts k (fnσ.arity f)) : DynTerm fnσ nConsts k
  /-- Length-indexed vector of `DynTerm` arguments for structural recursion. -/
  inductive DynTermVec (fnσ : FnSchema) (nConsts k : Nat) : Nat → Type where
    | nil : DynTermVec fnσ nConsts k 0
    | cons {m : Nat} (hd : DynTerm fnσ nConsts k) (tl : DynTermVec fnσ nConsts k m) : DynTermVec fnσ nConsts k (m + 1)
end
/-- Build a `DynTermVec` from a function `Fin m → DynTerm`. -/
def DynTermVec.ofFn {fnσ : FnSchema} {nConsts k : Nat} :
    (m : Nat) → (Fin m → DynTerm fnσ nConsts k) → DynTermVec fnσ nConsts k m
  | 0, _ => .nil | m + 1, ts => .cons (ts 0) (DynTermVec.ofFn m (fun i => ts i.succ))
/-- Build `fnApp` directly from a function `Fin (fnσ.arity f) → DynTerm`. -/
def DynTerm.mkFn {fnσ : FnSchema} {nConsts k : Nat} (f : Fin fnσ.numFns)
    (args : Fin (fnσ.arity f) → DynTerm fnσ nConsts k) : DynTerm fnσ nConsts k := .fnApp f (DynTermVec.ofFn _ args)
/-- Dynamic auxiliary state combining auxiliary relations `τ` and auxiliary functions `fnσ`. -/
structure DynConfig (τ : RelSchema) (fnσ : FnSchema) (n : Nat) where
  rels : FinStruct τ n
  fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n
mutual
  /-- Evaluate a `DynTerm` on auxiliary functions `fns`, constants `consts`, and assignment `env`. -/
  def DynTerm.eval {fnσ : FnSchema} {nConsts n k : Nat} (hn : 0 < n)
      (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n)
      (consts : Fin nConsts → Fin n) (env : Fin k → Fin n) : DynTerm fnσ nConsts k → Fin n
    | .var x => env x | .constSym c => consts c | .fnApp f args => fns f (DynTermVec.eval hn fns consts env args)
  /-- Evaluate a `DynTermVec` to a tuple `RelTuple n m`. -/
  def DynTermVec.eval {fnσ : FnSchema} {nConsts n k : Nat} (hn : 0 < n)
      (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n)
      (consts : Fin nConsts → Fin n) (env : Fin k → Fin n) : {m : Nat} → DynTermVec fnσ nConsts k m → RelTuple n m
    | 0, .nil => Fin.elim0
    | _ + 1, .cons hd tl =>
        let headVal := hd.eval hn fns consts env; let tailVals := DynTermVec.eval hn fns consts env tl
        fun i => if hi : i.val = 0 then headVal else tailVals ⟨i.val - 1, by omega⟩
end
/-- Correctness of `DynTermVec.ofFn` evaluation: matches pointwise evaluation of `ts`. -/
theorem DynTermVec.eval_ofFn {fnσ : FnSchema} {nConsts n k : Nat} (hn : 0 < n)
    (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n) (cs : Fin nConsts → Fin n) (env : Fin k → Fin n) :
    ∀ (m : Nat) (ts : Fin m → DynTerm fnσ nConsts k), (DynTermVec.ofFn m ts).eval hn fns cs env = fun i =>
    (ts i).eval hn fns cs env
  | 0, _ => funext fun i => Fin.elim0 i
  | m + 1, ts => funext fun i => by
      simp only [DynTermVec.ofFn, DynTermVec.eval]; by_cases hi : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi; rfl
      · simp only [hi, ↓reduceDIte]; rw [DynTermVec.eval_ofFn hn fns cs env m (fun j => ts j.succ)]
        exact congrArg (fun x => (ts x).eval hn fns cs env) (Fin.ext (by dsimp [Fin.succ]; omega))
mutual
  /-- Reindex free variables of a `DynTerm` along `ρ : Fin k → Fin k'`. -/
  def DynTerm.rename {fnσ : FnSchema} {nConsts k k' : Nat} (ρ : Fin k → Fin k') :
      DynTerm fnσ nConsts k → DynTerm fnσ nConsts k'
    | .var x => .var (ρ x) | .constSym c => .constSym c | .fnApp f args => .fnApp f (DynTermVec.rename ρ args)
  /-- Reindex free variables across a `DynTermVec`. -/
  def DynTermVec.rename {fnσ : FnSchema} {nConsts k k' : Nat} (ρ : Fin k → Fin k') :
      {m : Nat} → DynTermVec fnσ nConsts k m → DynTermVec fnσ nConsts k' m
    | 0, .nil => .nil | _ + 1, .cons hd tl => .cons (hd.rename ρ) (DynTermVec.rename ρ tl)
end
mutual
  /-- Renaming commutes with `DynTerm.eval`. -/
  theorem DynTerm.eval_rename {fnσ : FnSchema} {nConsts n k k' : Nat} (hn : 0 < n)
      (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n) (consts : Fin nConsts → Fin n)
      (ρ : Fin k → Fin k') (env : Fin k' → Fin n) (t : DynTerm fnσ nConsts k) :
      (t.rename ρ).eval hn fns consts env = t.eval hn fns consts (fun i => env (ρ i)) := match t with
    | .var _ => rfl | .constSym _ => rfl
    | .fnApp _ args => by dsimp [DynTerm.rename, DynTerm.eval]; rw [DynTermVec.eval_rename hn fns consts ρ env args]
  /-- Renaming commutes with `DynTermVec.eval`. -/
  theorem DynTermVec.eval_rename {fnσ : FnSchema} {nConsts n k k' : Nat} (hn : 0 < n)
      (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n) (consts : Fin nConsts → Fin n)
      (ρ : Fin k → Fin k') (env : Fin k' → Fin n) :
      ∀ {m : Nat} (v : DynTermVec fnσ nConsts k m), (v.rename ρ).eval hn fns consts env = v.eval hn fns consts (fun i =>
      env (ρ i))
    | 0, .nil => rfl
    | _ + 1, .cons hd tl => funext fun i => by
        unfold DynTermVec.rename DynTermVec.eval; by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]; exact DynTerm.eval_rename hn fns consts ρ env hd
        · simp only [hi, ↓reduceDIte]; rw [DynTermVec.eval_rename hn fns consts ρ env tl]
end
/-- Dynamic update/query formulas parameterized by `arith` (`<`, `Bit`) and `allowQuant`. -/
inductive DynFormula (σ τ : RelSchema) (fnσ : FnSchema) (nC : Nat) (arith allowQ : Bool) : Nat → Type where
  | boolConst {k} (b : Bool) : DynFormula σ τ fnσ nC arith allowQ k
  | eq {k} (t₁ t₂ : DynTerm fnσ nC k) : DynFormula σ τ fnσ nC arith allowQ k
  | lt {k} (h : arith = true) (t₁ t₂ : DynTerm fnσ nC k) : DynFormula σ τ fnσ nC arith allowQ k
  | bit {k} (h : arith = true) (t₁ t₂ : DynTerm fnσ nC k) : DynFormula σ τ fnσ nC arith allowQ k
  | inRel {k} (r : Fin σ.numRels) (ts : Fin (σ.arity r) → DynTerm fnσ nC k) : DynFormula σ τ fnσ nC arith allowQ k
  | auxRel {k} (j : Fin τ.numRels) (ts : Fin (τ.arity j) → DynTerm fnσ nC k) : DynFormula σ τ fnσ nC arith allowQ k
  | not {k} (φ : DynFormula σ τ fnσ nC arith allowQ k) : DynFormula σ τ fnσ nC arith allowQ k
  | and {k} (φ ψ : DynFormula σ τ fnσ nC arith allowQ k) : DynFormula σ τ fnσ nC arith allowQ k
  | or {k} (φ ψ : DynFormula σ τ fnσ nC arith allowQ k) : DynFormula σ τ fnσ nC arith allowQ k
  | ex {k} (h : allowQ = true) (φ : DynFormula σ τ fnσ nC arith allowQ (k + 1)) : DynFormula σ τ fnσ nC arith allowQ k
  | all {k} (h : allowQ = true) (φ : DynFormula σ τ fnσ nC arith allowQ (k + 1)) : DynFormula σ τ fnσ nC arith allowQ k
/-- Evaluate a `DynFormula` on input `S`, auxiliary state `Aux`, constants `consts`, and assignment `env`. -/
def DynFormula.eval {σ τ : RelSchema} {fnσ : FnSchema} {nConsts : Nat} {arith allowQuant : Bool} {n : Nat} (hn : 0 < n)
    (S : FinStruct σ n) (Aux : DynConfig τ fnσ n) (consts : Fin nConsts → Fin n) :
    {k : Nat} → (Fin k → Fin n) → DynFormula σ τ fnσ nConsts arith allowQuant k → Bool
  | _, _, .boolConst b => b | _, env, .not φ => !(φ.eval hn S Aux consts env)
  | _, env, .eq t₁ t₂ => decide (t₁.eval hn Aux.fns consts env = t₂.eval hn Aux.fns consts env)
  | _, env, .lt _ t₁ t₂ => decide ((t₁.eval hn Aux.fns consts env).val < (t₂.eval hn Aux.fns consts env).val)
  | _, env, .bit _ t₁ t₂ => bitPred (t₁.eval hn Aux.fns consts env).val (t₂.eval hn Aux.fns consts env).val
  | _, env, .inRel r ts => S.rel r (fun i => (ts i).eval hn Aux.fns consts env)
  | _, env, .auxRel j ts => Aux.rels.rel j (fun i => (ts i).eval hn Aux.fns consts env)
  | _, env, .and φ ψ => φ.eval hn S Aux consts env && ψ.eval hn S Aux consts env
  | _, env, .or φ ψ => φ.eval hn S Aux consts env || ψ.eval hn S Aux consts env
  | _, env, .ex _ φ => finAnyBool fun v : Fin n => φ.eval hn S Aux consts (snocEnv env v)
  | _, env, .all _ φ => finAllBool fun v : Fin n => φ.eval hn S Aux consts (snocEnv env v)
/-- Conditional term for quantifier-free function updates (`DynQF`). -/
inductive DynCondTerm (σ τ : RelSchema) (fnσ : FnSchema) (nConsts : Nat)
    (arith allowQuant : Bool) : Nat → Type where
  | base {k : Nat} (t : DynTerm fnσ nConsts k) : DynCondTerm σ τ fnσ nConsts arith allowQuant k
  | ite {k : Nat} (cond : DynFormula σ τ fnσ nConsts arith allowQuant k)
      (tThen tElse : DynCondTerm σ τ fnσ nConsts arith allowQuant k) : DynCondTerm σ τ fnσ nConsts arith allowQuant k
/-- Evaluate a `DynCondTerm` to an element of `Fin n`. -/
def DynCondTerm.eval {σ τ : RelSchema} {fnσ : FnSchema} {nConsts : Nat} {arith allowQuant : Bool} {n : Nat} (hn : 0 < n)
    (S : FinStruct σ n) (Aux : DynConfig τ fnσ n) (consts : Fin nConsts → Fin n) :
    {k : Nat} → (Fin k → Fin n) → DynCondTerm σ τ fnσ nConsts arith allowQuant k → Fin n
  | _, env, .base t => t.eval hn Aux.fns consts env
  | _, env, .ite cond tThen tElse =>
      if cond.eval hn S Aux consts env then tThen.eval hn S Aux consts env else tElse.eval hn S Aux consts env
/-- Dynamic program maintaining auxiliary relations `τ` and functions `fnσ` over `σ`. -/
structure DynProgram (σ : RelSchema) (qArity : Nat) (arith allowQuant : Bool) where
  τ : RelSchema
  fnσ : FnSchema
  nConsts : Nat
  initRel : (j : Fin τ.numRels) → DynFormula σ zeroRelSchema zeroFnSchema nConsts arith allowQuant (τ.arity j)
  initFn : (f : Fin fnσ.numFns) → DynCondTerm σ zeroRelSchema zeroFnSchema nConsts arith allowQuant (fnσ.arity f)
  updRel : DynOp → (r : Fin σ.numRels) → (j : Fin τ.numRels) →
    DynFormula σ τ fnσ nConsts arith allowQuant (τ.arity j + σ.arity r)
  updFn : DynOp → (r : Fin σ.numRels) → (f : Fin fnσ.numFns) →
    DynCondTerm σ τ fnσ nConsts arith allowQuant (fnσ.arity f + σ.arity r)
  query : DynFormula σ τ fnσ nConsts arith allowQuant qArity
/-- Initial auxiliary configuration computed on `emptyStruct σ n` (`0 < n`). -/
def DynProgram.initConfig {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) {n : Nat} (hn : 0 < n) : DynConfig P.τ P.fnσ n :=
  let emptyCfg : DynConfig zeroRelSchema zeroFnSchema n := ⟨emptyStruct zeroRelSchema n, zFn⟩
  { rels := ⟨fun j x => (P.initRel j).eval hn (emptyStruct σ n) emptyCfg (constVal n hn) x⟩
    fns := fun f x => (P.initFn f).eval hn (emptyStruct σ n) emptyCfg (constVal n hn) x }
/-- Execute one parallel update step of `P` on `(S, Aux)` for update `u`. -/
def DynProgram.stepConfig {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) {n : Nat} (hn : 0 < n)
    (S : FinStruct σ n) (Aux : DynConfig P.τ P.fnσ n) (u : DynUpdate σ n) : DynConfig P.τ P.fnσ n :=
  { rels := ⟨fun j x => (P.updRel u.op u.relIdx j).eval hn S Aux (constVal n hn) (appendEnv x u.args)⟩
    fns := fun f x => (P.updFn u.op u.relIdx f).eval hn S Aux (constVal n hn) (appendEnv x u.args) }
/-- Run `P` sequentially over an update trace starting from `emptyStruct σ n` and `initConfig`. -/
def DynProgram.runTrace {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) {n : Nat} (hn : 0 < n) :
    List (DynUpdate σ n) → FinStruct σ n × DynConfig P.τ P.fnσ n
  | tr => tr.foldl (fun ⟨S, Aux⟩ u => (applyUpdate S u, P.stepConfig hn S Aux u)) (emptyStruct σ n, P.initConfig hn)
/-- Unfolding lemma for `runTrace` on `tr ++ [u]`. -/
theorem DynProgram.runTrace_snoc {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) {n : Nat} (hn : 0 < n)
    (tr : List (DynUpdate σ n)) (u : DynUpdate σ n) : P.runTrace hn (tr ++ [u]) =
      let ⟨S, Aux⟩ := P.runTrace hn tr;
          (applyUpdate S u, P.stepConfig hn S Aux u) := by simp [DynProgram.runTrace, List.foldl_append]
/-- `runTrace` first component always equals `applyTrace (emptyStruct σ n) tr`. -/
theorem DynProgram.runTrace_fst {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) {n : Nat} (hn : 0 < n) (tr : List (DynUpdate σ n)) :
    (P.runTrace hn tr).1 = applyTrace (emptyStruct σ n) tr := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr u ih =>
      rw [DynProgram.runTrace_snoc, applyTrace, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change applyUpdate (P.runTrace hn tr).1 u = applyUpdate (applyTrace (emptyStruct σ n) tr) u; rw [ih]
/-- Evaluate the output query of `P` on trace `tr` at query tuple `q`. -/
def DynProgram.evalAt {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) {n : Nat} (hn : 0 < n)
    (tr : List (DynUpdate σ n)) (q : RelTuple n qArity) : Bool :=
  let st := P.runTrace hn tr; P.query.eval hn st.1 st.2 (constVal n hn) q
/-- Dynamic problem over schema `σ` and query arity `qArity` with optional trace guard. -/
structure DynProblem (σ : RelSchema) (qArity : Nat) where
  validTrace : (n : Nat) → List (DynUpdate σ n) → Prop
  spec : (n : Nat) → FinStruct σ n → RelTuple n qArity → Bool
/-- Total dynamic problem constructor (`validTrace` always holds). -/
def totalDynProblem {σ : RelSchema} {qArity : Nat} (spec : (n : Nat) → FinStruct σ n → RelTuple n qArity → Bool) :
    DynProblem σ qArity := { validTrace := fun _ _ => True, spec := spec }
/-- Predicate asserting `P` maintains `prob` on all domains `n ≥ 2` and valid traces. -/
def DynProgram.Maintains {σ : RelSchema} {qArity : Nat} {arith allowQuant : Bool}
    (P : DynProgram σ qArity arith allowQuant) (prob : DynProblem σ qArity) : Prop :=
  ∀ (n : Nat) (_ : 2 ≤ n) (tr : List (DynUpdate σ n)), prob.validTrace n tr →
    ∀ q : RelTuple n qArity, P.evalAt (by omega) tr q = prob.spec n (applyTrace (emptyStruct σ n) tr) q
/-- **`DynProp`:** Quantifier-free, arithmetic-free dynamic programs (`fnσ = zeroFnSchema`). -/
def InDynProp {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) : Prop :=
  ∃ P : DynProgram σ qArity false false, P.fnσ = zeroFnSchema ∧ P.Maintains prob
/-- **`DynQF`:** Quantifier-free, arithmetic-free dynamic programs allowing auxiliary functions. -/
def InDynQF {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) : Prop :=
  ∃ P : DynProgram σ qArity false false, P.Maintains prob
/-- **`DynFO`:** Full first-order dynamic programs with `<`, `Bit`, quantifiers, and auxiliary relations. -/
def InDynFO {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) : Prop :=
  ∃ P : DynProgram σ qArity true true, P.fnσ = zeroFnSchema ∧ P.nConsts = 0 ∧ P.Maintains prob
/-- Every `DynProp` program is immediately a `DynQF` program (`InDynProp ⊆ InDynQF`). -/
theorem dynProp_subset_dynQF {σ : RelSchema} {qArity : Nat} {prob : DynProblem σ qArity}
    (h : InDynProp prob) : InDynQF prob := let ⟨P, _, hM⟩ := h; ⟨P, hM⟩
/-! ### Syntactic Compilation `DynQF → DynFO` (`dynQF_subset_dynFO`) -/
private def embFO {σ τ : RelSchema} : {k : Nat} → FOForm k → DynFormula σ τ zeroFnSchema 0 true true k
  | _, .input _ => .boolConst false | _, .eq x y => .eq (.var x) (.var y)
  | _, .lt x y => .lt rfl (.var x) (.var y) | _, .bit x y => .bit rfl (.var x) (.var y)
  | _, .const b => .boolConst b | _, .not φ => .not (embFO φ)
  | _, .and φ ψ => .and (embFO φ) (embFO ψ) | _, .or φ ψ => .or (embFO φ) (embFO ψ)
  | _, .ex φ => .ex rfl (embFO φ) | _, .all φ => .all rfl (embFO φ)
private theorem evEmbFO {σ τ} {n} (hn : 0 < n)
    (S : FinStruct σ n) (Aux : DynConfig τ zeroFnSchema n) (cs : Fin 0 → Fin n) :
    ∀ {k} (env : Fin k → Fin n) (φ : FOForm k),
    (embFO φ : DynFormula σ τ zeroFnSchema 0 true true k).eval hn S Aux cs env = evalFO (fun _ => false) env φ
  | _, _, .input _ => rfl | _, _, .eq _ _ => rfl | _, _, .lt _ _ => rfl | _, _, .bit _ _ => rfl | _, _, .const _ => rfl
  | _, env, .not φ => congrArg (!·) (evEmbFO hn S Aux cs env φ)
  | _, env, .and φ ψ => congr (congrArg (· && ·) (evEmbFO hn S Aux cs env φ)) (evEmbFO hn S Aux cs env ψ)
  | _, env, .or φ ψ => congr (congrArg (· || ·) (evEmbFO hn S Aux cs env φ)) (evEmbFO hn S Aux cs env ψ)
  | _, env, .ex φ | _, env, .all φ =>
      by dsimp [embFO, DynFormula.eval, evalFO]; congr 1; funext v; exact evEmbFO hn S Aux cs (snocEnv env v) φ
/-- Rename variables inside a `DynFormula` along `ρ : Fin k → Fin k'`. -/
def DynFormula.rename {σ τ : RelSchema} {fnσ : FnSchema} {nConsts : Nat} {arith allowQuant : Bool} :
    {k k' : Nat} → (Fin k → Fin k') →
    DynFormula σ τ fnσ nConsts arith allowQuant k → DynFormula σ τ fnσ nConsts arith allowQuant k'
  | _, _, ρ, .eq t₁ t₂ => .eq (t₁.rename ρ) (t₂.rename ρ)
  | _, _, _, .boolConst b => .boolConst b | _, _, ρ, .lt h t₁ t₂ => .lt h (t₁.rename ρ) (t₂.rename ρ)
  | _, _, ρ, .bit h t₁ t₂ => .bit h (t₁.rename ρ) (t₂.rename ρ) | _, _, ρ, .not φ => .not (φ.rename ρ)
  | _, _, ρ, .inRel r ts => .inRel r (fun i => (ts i).rename ρ)
  | _, _, ρ, .auxRel j ts => .auxRel j (fun i => (ts i).rename ρ)
  | _, _, ρ, .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ) | _, _, ρ, .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)
  | k, k', ρ, .ex h φ => .ex h (φ.rename fun i => if hi : i.val < k then (ρ ⟨i.val, hi⟩).castSucc else Fin.last k')
  | k, k', ρ, .all h φ => .all h (φ.rename fun i => if hi : i.val < k then (ρ ⟨i.val, hi⟩).castSucc else Fin.last k')
private theorem snocEnv_lift_cast {n k k'} (ρ : Fin k → Fin k') (env : Fin k' → Fin n) (v : Fin n) :
    (fun i : Fin (k + 1) => snocEnv env v (if hi : i.val < k then (ρ ⟨i.val, hi⟩).castSucc else Fin.last k')) =
    snocEnv (fun i => env (ρ i)) v := funext fun i => by
  by_cases hi : i.val < k
  · simp [hi, snocEnv]
  · obtain rfl : i = Fin.last k := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega); simp [Fin.last, snocEnv]
/-- `DynFormula.rename` commutes with `DynFormula.eval`. -/
theorem DynFormula.eval_rename {σ τ : RelSchema} {fnσ : FnSchema} {nConsts n : Nat}
    {arith allowQuant : Bool} (hn : 0 < n) (S : FinStruct σ n) (Aux : DynConfig τ fnσ n)
    (cs : Fin nConsts → Fin n) : ∀ {k k' : Nat} (ρ : Fin k → Fin k') (env : Fin k' → Fin n)
    (φ : DynFormula σ τ fnσ nConsts arith allowQuant k),
    (φ.rename ρ).eval hn S Aux cs env = φ.eval hn S Aux cs (fun i => env (ρ i))
  | _, _, _, _, .boolConst _ => rfl
  | _, _, ρ, env, .eq _ _ | _, _, ρ, env, .lt _ _ _ | _, _, ρ, env, .bit _ _ _ => by
      dsimp only [DynFormula.rename, DynFormula.eval]; rw [DynTerm.eval_rename, DynTerm.eval_rename]
  | _, _, ρ, env, .inRel _ ts | _, _, ρ, env, .auxRel _ ts => by
      dsimp only [DynFormula.rename, DynFormula.eval]
      congr 1; funext i; exact DynTerm.eval_rename hn Aux.fns cs ρ env (ts i)
  | _, _, ρ, env, .not φ => congrArg (!·) (DynFormula.eval_rename hn S Aux cs ρ env φ)
  | _, _, ρ, env, .and φ ψ => congr (congrArg (· && ·) (DynFormula.eval_rename hn S Aux cs ρ env φ))
      (DynFormula.eval_rename hn S Aux cs ρ env ψ)
  | _, _, ρ, env, .or φ ψ => congr (congrArg (· || ·) (DynFormula.eval_rename hn S Aux cs ρ env φ))
      (DynFormula.eval_rename hn S Aux cs ρ env ψ)
  | _, _, ρ, env, .ex _ φ | _, _, ρ, env, .all _ φ =>
      by dsimp only [DynFormula.rename, DynFormula.eval]; congr 1;
         funext v; rw [DynFormula.eval_rename, snocEnv_lift_cast]
private noncomputable def foModC (c : Nat) : {φ : FOForm 1 // ∀ (n : Nat) (_ : 0 < n) (w : BitWord n) (v : Fin n),
    evalFO w (fun _ => v) φ = true ↔ v.val = c % n} := by
  classical
  have hMod : FOArithDef (k := 1) (fun n env => (env 0).val = c % n) :=
    if hc : c = 0 then foOi (foZero_def 0) (by simp [hc]) else
      let hnm : ∀ m : Nat, FOArithDef (k := 0) (fun n _ => n = m + 1) := fun m =>
        ((foConst_def (k := 1) 0 m).and (foMax_def (k := 1) 0)).ex.ofIff fun n _ _ => by
          constructor
          · rintro ⟨v, h1, h2⟩; simp only [snocEnv] at h1 h2; have := v.isLt; omega
          · intro h; exact ⟨⟨m, h ▸ Nat.lt_succ_self m⟩, by simp [snocEnv, h]⟩
      let hAny := FODef.finAny (m := c) (fun i n _ env => n = i.val + 1 ∧ (env 0).val = c % (i.val + 1))
        fun i => ((hnm i.val).comp Fin.elim0).and (foOi (foConst_def (k := 1) 0 (c % (i.val + 1))) Iff.rfl)
      let hclt : FOArithDef (k := 0) (fun n _ => c < n) := (foConst_def (k := 1) 0 c).ex.ofIff fun _ _ _ =>
        ⟨fun ⟨v, hv⟩ => by simp only [snocEnv] at hv; exact hv ▸ v.isLt, fun hc' => ⟨⟨c, hc'⟩, by simp [snocEnv]⟩⟩
      (hAny.or ((hclt.comp Fin.elim0).and (foConst_def (k := 1) 0 c))).ofIff fun n _ env => by
        constructor
        · rintro (⟨_, rfl, h⟩ | ⟨hlt, h⟩); exact h; rwa [Nat.mod_eq_of_lt hlt]
        · intro hv; dsimp at hv ⊢; by_cases hlt : c < n
          · exact Or.inr ⟨hlt, by rwa [Nat.mod_eq_of_lt hlt] at hv⟩
          · have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (env ⟨0, by decide⟩).isLt
            have hnc : n - 1 < c := Nat.lt_of_lt_of_le (Nat.sub_lt hn0 Nat.one_pos) (Nat.le_of_not_lt hlt)
            exact Or.inl ⟨⟨n - 1, hnc⟩, (Nat.sub_add_cancel hn0).symm, by rwa [Nat.sub_add_cancel hn0]⟩
  exact ⟨Classical.choose hMod, fun n _ w v => Classical.choose_spec hMod n w (fun _ => v)⟩
/-- Enlarge `τ` with graph relations `G_f` of arity `fnσ.arity f + 1` for each function `f`. -/
def withFnGraphs (τ : RelSchema) (fnσ : FnSchema) : RelSchema :=
  { numRels := τ.numRels + fnσ.numFns, arity := fun j => if hj : j.val < τ.numRels then τ.arity ⟨j.val, hj⟩
      else fnσ.arity ⟨j.val - τ.numRels, by omega⟩ + 1 }
/-- Relation index inside `withFnGraphs τ fnσ` corresponding to `j : Fin τ.numRels`. -/
def castAuxIdx {τ : RelSchema} (fnσ : FnSchema) (j : Fin τ.numRels) : Fin (withFnGraphs τ fnσ).numRels :=
  ⟨j.val, by dsimp [withFnGraphs]; omega⟩
/-- Function-graph relation index inside `withFnGraphs τ fnσ` for `f : Fin fnσ.numFns`. -/
def fnGraphIdx (τ : RelSchema) {fnσ : FnSchema} (f : Fin fnσ.numFns) : Fin (withFnGraphs τ fnσ).numRels :=
  ⟨τ.numRels + f.val, by dsimp [withFnGraphs]; omega⟩
private theorem wfgL (τ) (fnσ) (j : Fin τ.numRels) :
    (withFnGraphs τ fnσ).arity (castAuxIdx fnσ j) = τ.arity j := by dsimp [withFnGraphs, castAuxIdx]; simp [j.isLt]
private theorem wfgLt {τ} {fnσ} (j : Fin (withFnGraphs τ fnσ).numRels) (hj : j.val < τ.numRels) :
    (withFnGraphs τ fnσ).arity j = τ.arity ⟨j.val, hj⟩ := by dsimp [withFnGraphs]; simp [hj]
private theorem wfgR (τ) (fnσ) (f : Fin fnσ.numFns) :
    (withFnGraphs τ fnσ).arity (fnGraphIdx τ f) = fnσ.arity f + 1 := by dsimp [withFnGraphs, fnGraphIdx]; simp
/-- Predicate asserting `AuxFO` is the relational graph encoding of `Aux`. -/
def ConfigEncoded {τ : RelSchema} {fnσ : FnSchema} {n : Nat}
    (Aux : DynConfig τ fnσ n) (AuxFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n) : Prop :=
  (∀ (j : Fin τ.numRels) (xs : RelTuple n (τ.arity j)),
    AuxFO.rels.rel (castAuxIdx fnσ j) (fun i => xs (Fin.cast (wfgL τ fnσ j) i)) = Aux.rels.rel j xs) ∧
  (∀ (f : Fin fnσ.numFns) (xs : RelTuple n (fnσ.arity f)) (y : Fin n), AuxFO.rels.rel (fnGraphIdx τ f) (fun i =>
      let i' := Fin.cast (wfgR τ fnσ f) i
      if hi : i'.val < fnσ.arity f then xs ⟨i'.val, hi⟩ else y) = decide (Aux.fns f xs = y))
private theorem finAny_eq_and {n} (a₀ : Fin n) (f g : Fin n → Bool)
    (hf : ∀ w, f w = decide (a₀ = w)) (hg : ∀ w, w = a₀ → g w = g a₀) : finAnyBool (fun w => f w && g w) = g a₀ := by
  cases hg0 : g a₀
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [finAnyBool_iff] at h; obtain ⟨w, hw⟩ := h; rw [Bool.and_eq_true, hf, decide_eq_true_eq] at hw
    rw [hg w hw.1.symm, hg0] at hw; exact Bool.false_ne_true hw.2
  · rw [finAnyBool_iff]; refine ⟨a₀, ?_⟩; rw [Bool.and_eq_true]; exact ⟨(hf a₀).trans (decide_eq_true rfl), hg0⟩
private def bindTup {σ τ : RelSchema} : {k : Nat} → (m : Nat) → (Fin m
    → DynFormula σ τ zeroFnSchema 0 true true (k + 1)) →
    DynFormula σ τ zeroFnSchema 0 true true (k + m) → DynFormula σ τ zeroFnSchema 0 true true k
  | _, 0, _, body => body
  | k, m + 1, fs, body => bindTup m (fun i => fs i.castSucc) (.ex rfl (.and ((fs (Fin.last m)).rename fun i =>
        if hi : i.val < k then ⟨i.val, by omega⟩ else Fin.last (k + m)) body))
private theorem snocEnv_lift_remap {n k m} (env : Fin k → Fin n) (vals : Fin m → Fin n) (w : Fin n) :
    (fun i : Fin (k + 1) => snocEnv (appendEnv env vals) w
    (if _ : i.val < k then ⟨i.val, by omega⟩ else Fin.last (k + m))) = snocEnv env w := by
  funext i; by_cases hi : i.val < k
  · simp [hi, show i.val < k + m by omega, snocEnv]
  · obtain rfl : i = Fin.last k := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega); simp [Fin.last, snocEnv]
private theorem ev_bindTup {σ τ} {n} (hn : 0 < n) (S : FinStruct σ n) (A : DynConfig τ zeroFnSchema n) :
    ∀ {k} m (fs : Fin m → DynFormula σ τ zeroFnSchema 0 true true (k + 1)) (vals : Fin m → Fin n)
    (body : DynFormula σ τ zeroFnSchema 0 true true (k + m)) (env : Fin k → Fin n),
    (∀ i v, (fs i).eval hn S A fin0Fn (snocEnv env v) = decide (vals i = v)) →
    (bindTup m fs body).eval hn S A fin0Fn env = body.eval hn S A fin0Fn (appendEnv env vals)
  | _, 0, _, _, body, env, _ => by dsimp [bindTup]; congr 1; funext i; simp [appendEnv, i.isLt]
  | k, m + 1, fs, vals, body, env, hfs => by
      dsimp [bindTup]; rw [ev_bindTup hn S A m (fun i => fs i.castSucc) (fun i => vals i.castSucc) _ env fun i =>
        hfs i.castSucc]
      dsimp [DynFormula.eval]; let pE := appendEnv env (fun i : Fin m => vals i.castSucc)
      let g : Fin n → Bool := fun w => body.eval hn S A fin0Fn (snocEnv pE w)
      have hBL : g (vals (Fin.last m)) = body.eval hn S A fin0Fn (appendEnv env vals) := by
        dsimp [g, pE]; congr 1; rw [snocEnv_appendEnv]; congr 1; funext i
        cases i using Fin.lastCases <;> simp [snocEnv]
      exact (finAny_eq_and (vals (Fin.last m)) _ g (fun v =>
          by rw [DynFormula.eval_rename, snocEnv_lift_remap]; exact hfs (Fin.last m) v) fun v hv => by
        dsimp [g]; congr 1; funext i; dsimp [snocEnv, pE, appendEnv]
        by_cases hi : i.val < k; · simp [hi, show i.val < k + m by omega]
        · by_cases him : i.val < k + m <;> simp [hi, him, hv]).trans hBL
private def cTVecPerm (k m : Nat) (i : Fin (k + 1 + (m + 1))) : Fin (k + 1 + m + 1) :=
  if hi : i.val ≤ k then ⟨i.val, by omega⟩
  else if hi1 : i.val = k + 1 then Fin.last (k + 1 + m) else ⟨i.val - 1, by omega⟩
mutual
  private noncomputable def cTEq {σ τ : RelSchema} {fnσ : FnSchema} {nConsts k : Nat} :
      DynTerm fnσ nConsts k → DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true (k + 1)
    | .var x => .eq (.var x.castSucc) (.var (Fin.last k))
    | .constSym c => (embFO (foModC c.val).1).rename (fun _ => Fin.last k)
    | .fnApp f args => cTVec (fnσ.arity f) args (.auxRel (fnGraphIdx τ f) fun i =>
        if hi : (Fin.cast (wfgR τ fnσ f) i).val < fnσ.arity f
        then .var ⟨k + 1 + (Fin.cast (wfgR τ fnσ f) i).val, by omega⟩
        else .var ⟨k, by omega⟩)
  private noncomputable def cTVec {σ τ : RelSchema} {fnσ : FnSchema} {nConsts k : Nat} :
      (m : Nat) → DynTermVec fnσ nConsts k m → DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true (k + 1 + m) →
      DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true (k + 1)
    | 0, .nil, body => body
    | m + 1, .cons hd tl, body =>
        let hdLifted := (cTEq hd).rename fun i => if hi : i.val < k then ⟨i.val, by omega⟩ else Fin.last (k + 1 + m)
        cTVec m tl (.ex rfl (.and hdLifted (body.rename (cTVecPerm k m))))
end
private theorem evCTVec_hd {σ τ fnσ nC n k m} (hn : 0 < n) (S : FinStruct σ n)
    (AFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n) (env : Fin k → Fin n) (v hdV : Fin n)
    (tlV : Fin m → Fin n) (hd : DynTerm fnσ nC k)
    (hHdEq : ∀ w, (cTEq (σ := σ) (τ := τ) hd).eval hn S AFO fin0Fn (snocEnv env w) = decide (hdV = w)) (w : Fin n) :
    ((cTEq (σ := σ) (τ := τ) hd).rename fun i => if _ : i.val < k then ⟨i.val, by omega⟩
      else Fin.last (k + 1 + m)).eval hn S AFO fin0Fn (snocEnv (appendEnv (snocEnv env v) tlV) w) =
    decide (hdV = w) := by
  rw [DynFormula.eval_rename, show (fun i : Fin (k + 1) => snocEnv (appendEnv (snocEnv env v) tlV) w
      (if _ : i.val < k then ⟨i.val, by omega⟩ else Fin.last (k + 1 + m))) = snocEnv env w from funext fun i => by
    by_cases hi : i.val < k
    · simp [hi, snocEnv, show i.val < k + 1 by omega, show i.val < k + 1 + m by omega]
    · obtain rfl : i = Fin.last k := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega); simp [Fin.last, snocEnv]]
  exact hHdEq w
private theorem evCTVec_body {σ τ fnσ nC n k m} (hn : 0 < n) (S : FinStruct σ n) (Aux : DynConfig τ fnσ n)
    (AFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n) (env : Fin k → Fin n) (v : Fin n)
    (hd : DynTerm fnσ nC k) (tl : DynTermVec fnσ nC k m)
    (body : DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true (k + 1 + (m + 1))) (w : Fin n)
    (hw : w = hd.eval hn Aux.fns (constVal n hn) env) : (body.rename (cTVecPerm k m)).eval hn S AFO fin0Fn
      (snocEnv (appendEnv (snocEnv env v) (tl.eval hn Aux.fns (constVal n hn) env)) w) =
    body.eval hn S AFO fin0Fn
      (appendEnv (snocEnv env v) (DynTermVec.eval hn Aux.fns (constVal n hn) env (.cons hd tl))) := by
  rw [DynFormula.eval_rename]; congr 1; funext i; unfold cTVecPerm; by_cases hik : i.val ≤ k
  · have hLt : i.val < k + 1 + m := Nat.lt_of_le_of_lt hik (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_add_right (k + 1) m))
    have hK1 : i.val < k + 1 := Nat.lt_of_le_of_lt hik (Nat.lt_succ_self k)
    simp only [hik, ↓reduceDIte, snocEnv, appendEnv, hLt, hK1]
  · by_cases hi1 : i.val = k + 1
    · simp [hi1, appendEnv, snocEnv_finLast, hw]; rfl
    · have hgt : k + 1 < i.val := Nat.lt_of_le_of_ne (Nat.lt_of_not_le hik) (Ne.symm hi1)
      have hM : i.val - 1 < k + 1 + m := Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_add_left 1 k)
        (Nat.le_of_lt hgt)) (by rw [Nat.add_comm 1 (k + 1 + m)]; exact i.isLt)
      have hnk1 : ¬ i.val - 1 < k + 1 := Nat.not_lt_of_ge (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hgt))
      simp only [hik, hi1, Nat.not_lt_of_gt hgt, hM, hnk1, ↓reduceDIte, snocEnv, appendEnv]
      rw [DynTermVec.eval]; dsimp; rw [dR (c := i.val - (k + 1) = 0) (Nat.sub_ne_zero_of_lt hgt)]
      exact congrArg (tl.eval hn Aux.fns (constVal n hn) env) (Fin.ext (Nat.sub_right_comm i.val 1 (k + 1)))
mutual
  private theorem evCTEq {σ τ : RelSchema} {fnσ : FnSchema} {nC n k : Nat} (hn : 0 < n) (S : FinStruct σ n)
      (Aux : DynConfig τ fnσ n) (AFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n) (hEnc : ConfigEncoded Aux AFO) :
      ∀ (t : DynTerm fnσ nC k) (env : Fin k → Fin n) (v : Fin n),
      (cTEq t).eval hn S AFO fin0Fn (snocEnv env v) = decide (t.eval hn Aux.fns (constVal n hn) env = v)
    | .var x, env, _ => by
        unfold cTEq DynFormula.eval DynTerm.eval; have hx : x.castSucc.val < k := x.isLt
        simp only [snocEnv, hx, show ¬ (Fin.last k).val < k by simp [Fin.last], ↓reduceDIte]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; rfl
    | .constSym c, env, v => by
        unfold cTEq; rw [DynFormula.eval_rename, evEmbFO, show (fun _ : Fin 1 => snocEnv env v (Fin.last k)) =
          fun _ => v from funext fun _ => by simp [snocEnv], Bool.eq_iff_iff, (foModC c.val).2 n hn _ v,
          decide_eq_true_eq, Fin.ext_iff]; dsimp [DynTerm.eval]; exact eq_comm
    | .fnApp f args, env, v => by
        let as := args.eval hn Aux.fns (constVal n hn) env
        unfold cTEq; rw [evCTVec hn S Aux AFO hEnc (fnσ.arity f) args _ env v]
        dsimp only [DynFormula.eval, DynTerm.eval]
        rw [show (fun i => DynTerm.eval hn AFO.fns fin0Fn (appendEnv (snocEnv env v) as)
            (let j := Fin.cast (wfgR τ fnσ f) i; if hi : j.val < fnσ.arity f then .var ⟨k + 1 + j.val, by omega⟩
              else .var ⟨k, by omega⟩)) = (fun i => let j := Fin.cast (wfgR τ fnσ f) i
            if hi : j.val < fnσ.arity f then as ⟨j.val, hi⟩ else v) from funext fun i => by
          dsimp only; by_cases hi : (Fin.cast (wfgR τ fnσ f) i).val < fnσ.arity f
          · simp only [hi, ↓reduceDIte, DynTerm.eval, appendEnv,
              show ¬ k + 1 + (Fin.cast (wfgR τ fnσ f) i).val < k + 1 by omega]
            exact congrArg as (Fin.ext (by dsimp; omega))
          · simp only [hi, ↓reduceDIte, DynTerm.eval, appendEnv, show k < k + 1 by omega, snocEnv,
              show ¬ k < k by omega]]
        exact hEnc.2 f as v
  private theorem evCTVec {σ τ : RelSchema} {fnσ : FnSchema} {nC n k : Nat} (hn : 0 < n) (S : FinStruct σ n)
      (Aux : DynConfig τ fnσ n) (AFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n) (hEnc : ConfigEncoded Aux AFO) :
      ∀ m (args : DynTermVec fnσ nC k m) (body : DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true (k + 1 + m))
      (env : Fin k → Fin n) (v : Fin n), (cTVec m args body).eval hn S AFO fin0Fn (snocEnv env v) =
      body.eval hn S AFO fin0Fn (appendEnv (snocEnv env v) (args.eval hn Aux.fns (constVal n hn) env))
    | 0, .nil, body, env, v => by unfold cTVec; congr 1; funext i; simp [appendEnv, show i.val < k + 1 from i.isLt]
    | m + 1, .cons hd tl, body, env, v => by
        simp only [cTVec]; rw [evCTVec hn S Aux AFO hEnc m tl _ env v]; dsimp only [DynFormula.eval]
        have hHd := evCTVec_hd hn S AFO env v (hd.eval hn Aux.fns (constVal n hn) env)
          (tl.eval hn Aux.fns (constVal n hn) env) hd (evCTEq hn S Aux AFO hEnc hd env)
        have hB := fun w hw => evCTVec_body hn S Aux AFO env v hd tl body w hw
        rw [finAny_eq_and (hd.eval hn Aux.fns (constVal n hn) env) _ _ hHd
          (fun w hw => (hB w hw).trans (hB _ rfl).symm), hB _ rfl]
end
private noncomputable def cQFF {σ τ : RelSchema} {fnσ : FnSchema} {nConsts : Nat} :
    {k : Nat} → DynFormula σ τ fnσ nConsts false false k → DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true k
  | _, .boolConst b => .boolConst b
  | k, .eq t₁ t₂ => bindTup 2 (fun i => if i.val = 0 then cTEq t₁ else cTEq t₂)
      (.eq (.var ⟨k, by omega⟩) (.var ⟨k + 1, by omega⟩))
  | k, .inRel r ts => bindTup (σ.arity r) (fun i => cTEq (ts i)) (.inRel r fun i => .var ⟨k + i.val, by omega⟩)
  | k, .auxRel j ts => bindTup (τ.arity j) (fun i => cTEq (ts i)) (.auxRel (castAuxIdx fnσ j) fun i =>
        .var ⟨k + (Fin.cast (wfgL τ fnσ j) i).val, by have := (Fin.cast (wfgL τ fnσ j) i).isLt; omega⟩)
  | _, .not φ => .not (cQFF φ) | _, .and φ ψ => .and (cQFF φ) (cQFF ψ) | _, .or φ ψ => .or (cQFF φ) (cQFF ψ)
private theorem evCQFF {σ τ} {fnσ} {nConsts n}
    (hn : 0 < n) (S : FinStruct σ n) (Aux : DynConfig τ fnσ n) (AuxFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n)
    (hEnc : ConfigEncoded Aux AuxFO) : ∀ {k} (φ : DynFormula σ τ fnσ nConsts false false k) (env : Fin k → Fin n),
    (cQFF φ).eval hn S AuxFO fin0Fn env = φ.eval hn S Aux (constVal n hn) env
  | _, .boolConst _, _ => rfl
  | k, .eq t₁ t₂, env => by
      dsimp [cQFF]; let vals : Fin 2 → Fin n := fun i =>
        if i.val = 0 then t₁.eval hn Aux.fns (constVal n hn) env else t₂.eval hn Aux.fns (constVal n hn) env
      rw [ev_bindTup hn S AuxFO 2 _ vals _ env fun i v => by
        rcases i with ⟨i, hi⟩; match i with
        | 0 => simpa [vals] using evCTEq hn S Aux AuxFO hEnc t₁ env v
        | 1 => simpa [vals] using evCTEq hn S Aux AuxFO hEnc t₂ env v]
      simp [DynFormula.eval, DynTerm.eval, appendEnv, vals]
  | k, .inRel r ts, env => by
      dsimp [cQFF]; let vals := fun i => (ts i).eval hn Aux.fns (constVal n hn) env
      rw [ev_bindTup hn S AuxFO (σ.arity r) _ vals _ env fun i v => evCTEq hn S Aux AuxFO hEnc (ts i) env v]
      dsimp [DynFormula.eval, DynTerm.eval]; congr 1; funext i; simp [appendEnv, vals]
  | k, .auxRel j ts, env => by
      dsimp [cQFF]; let vals := fun i => (ts i).eval hn Aux.fns (constVal n hn) env
      rw [ev_bindTup hn S AuxFO (τ.arity j) _ vals _ env fun i v => evCTEq hn S Aux AuxFO hEnc (ts i) env v]
      dsimp [DynFormula.eval, DynTerm.eval]
      rw [show (fun i : Fin ((withFnGraphs τ fnσ).arity (castAuxIdx fnσ j)) => appendEnv env vals
        ⟨k + i.val, Nat.add_lt_add_left (Fin.cast (wfgL τ fnσ j) i).isLt k⟩) =
        fun i => vals (Fin.cast (wfgL τ fnσ j) i) from funext fun i => by
          simp only [appendEnv, show ¬ k + i.val < k by omega, ↓reduceDIte]
          exact congrArg vals (Fin.ext (by dsimp; omega))]
      exact hEnc.1 j vals
  | _, .not φ, env => congrArg (!·) (evCQFF hn S Aux AuxFO hEnc φ env)
  | _, .and φ ψ, env => congr (congrArg (· && ·) (evCQFF hn S Aux AuxFO hEnc φ env)) (evCQFF hn S Aux AuxFO hEnc ψ env)
  | _, .or φ ψ, env => congr (congrArg (· || ·) (evCQFF hn S Aux AuxFO hEnc φ env)) (evCQFF hn S Aux AuxFO hEnc ψ env)
private noncomputable def cCondT {σ τ : RelSchema} {fnσ : FnSchema} {nConsts : Nat} : {k : Nat}
    → DynCondTerm σ τ fnσ nConsts false false k →
    DynFormula σ (withFnGraphs τ fnσ) zeroFnSchema 0 true true (k + 1)
  | _, .base t => cTEq t
  | k, .ite cond tThen tElse => let cLifted := (cQFF cond).rename (Fin.castSucc : Fin k → Fin (k + 1))
      .or (.and cLifted (cCondT tThen)) (.and (.not cLifted) (cCondT tElse))
private theorem evCCondT {σ τ} {fnσ} {nConsts n} (hn : 0 < n) (S : FinStruct σ n) (Aux : DynConfig τ fnσ n)
    (AuxFO : DynConfig (withFnGraphs τ fnσ) zeroFnSchema n) (hEnc : ConfigEncoded Aux AuxFO) :
    ∀ {k} (t : DynCondTerm σ τ fnσ nConsts false false k) (env : Fin k → Fin n) (v : Fin n),
    (cCondT t).eval hn S AuxFO (fun e => Fin.elim0 e) (snocEnv env v) =
    decide (DynCondTerm.eval hn S Aux (constVal n hn) env t = v)
  | _, .base t, env, v => by unfold cCondT DynCondTerm.eval; exact evCTEq hn S Aux AuxFO hEnc t env v
  | k, .ite cond tThen tElse, env, v => by
      unfold cCondT DynCondTerm.eval; simp only [DynFormula.eval]; rw [DynFormula.eval_rename]
      have hEnv : (fun i : Fin k => snocEnv env v i.castSucc) = env := funext fun i => by simp [snocEnv]
      rw [hEnv, evCQFF hn S Aux AuxFO hEnc cond env, evCCondT hn S Aux AuxFO hEnc tThen env v,
        evCCondT hn S Aux AuxFO hEnc tElse env v]
      cases cond.eval hn S Aux (constVal n hn) env <;> simp
private def elimEmptyAux {σ : RelSchema} {nConsts : Nat} :
    {k : Nat} → DynFormula σ (withFnGraphs zeroRelSchema zeroFnSchema) zeroFnSchema nConsts true true k →
    DynFormula σ zeroRelSchema zeroFnSchema nConsts true true k
  | _, .boolConst b => .boolConst b | _, .eq t₁ t₂ => .eq t₁ t₂
  | _, .lt h t₁ t₂ => .lt h t₁ t₂ | _, .bit h t₁ t₂ => .bit h t₁ t₂ | _, .inRel r ts => .inRel r ts
  | _, .auxRel j _ => Fin.elim0 ⟨j.val, j.isLt⟩
  | _, .not φ => .not (elimEmptyAux φ) | _, .and φ ψ => .and (elimEmptyAux φ) (elimEmptyAux ψ)
  | _, .or φ ψ => .or (elimEmptyAux φ) (elimEmptyAux ψ)
  | _, .ex h φ => .ex h (elimEmptyAux φ) | _, .all h φ => .all h (elimEmptyAux φ)
private theorem ev_elimAux {σ} {nConsts n} (hn : 0 < n) (S : FinStruct σ n)
    (Aux₀ : DynConfig zeroRelSchema zeroFnSchema n)
    (AuxFO : DynConfig (withFnGraphs zeroRelSchema zeroFnSchema) zeroFnSchema n) (cs : Fin nConsts → Fin n) :
    ∀ {k} (φ : DynFormula σ (withFnGraphs zeroRelSchema zeroFnSchema) zeroFnSchema nConsts true true k)
    (env : Fin k → Fin n), (elimEmptyAux φ).eval hn S Aux₀ cs env = φ.eval hn S AuxFO cs env
  | _, .boolConst _, _ => rfl
  | _, .eq _ _, _ | _, .lt _ _ _, _ | _, .bit _ _ _, _ | _, .inRel _ _, _ =>
      by dsimp [elimEmptyAux, DynFormula.eval]; rw [show Aux₀.fns = AuxFO.fns from funext fun f => Fin.elim0 f]
  | _, .auxRel j _, _ => Fin.elim0 ⟨j.val, j.isLt⟩
  | _, .not φ, env => congrArg (!·) (ev_elimAux hn S Aux₀ AuxFO cs φ env)
  | _, .and φ ψ, env =>
      congr (congrArg (· && ·) (ev_elimAux hn S Aux₀ AuxFO cs φ env)) (ev_elimAux hn S Aux₀ AuxFO cs ψ env)
  | _, .or φ ψ, env =>
      congr (congrArg (· || ·) (ev_elimAux hn S Aux₀ AuxFO cs φ env)) (ev_elimAux hn S Aux₀ AuxFO cs ψ env)
  | _, .ex _ φ, env | _, .all _ φ, env => by
      dsimp [elimEmptyAux, DynFormula.eval]; congr 1; funext v; exact ev_elimAux hn S Aux₀ AuxFO cs φ (snocEnv env v)
private def extFnIdx {τ : RelSchema} {fnσ : FnSchema} (j : Fin (withFnGraphs τ fnσ).numRels) (_hnot : ¬ j.val <
    τ.numRels) : Fin fnσ.numFns :=
  ⟨j.val - τ.numRels, by have hlt := j.isLt; dsimp [withFnGraphs] at hlt; omega⟩
private theorem wfgExt (τ) (fnσ) (j : Fin (withFnGraphs τ fnσ).numRels) (hnot : ¬ j.val < τ.numRels) :
    (withFnGraphs τ fnσ).arity j = fnσ.arity (extFnIdx j hnot) + 1 := by dsimp [withFnGraphs, extFnIdx]; simp [hnot]
private theorem qfdRelMap_ev {n a b c} (h : b = a) (xs : RelTuple n a) (us : RelTuple n c)
    (f : Fin (a + c) → Fin (b + c)) (hf : ∀ i, (f i).val = i.val) :
    (fun i : Fin (a + c) => appendEnv (fun i₀ => xs (Fin.cast h i₀)) us (f i)) = appendEnv xs us := funext fun i => by
    have hfi := hf i; unfold appendEnv; by_cases hi : i.val < a
    · have hfb : (f i).val < b := hfi ▸ h ▸ hi; simp only [hi, hfb, ↓reduceDIte]; congr 1; exact Fin.ext hfi
    · have hna : ¬ (f i).val < b := hfi ▸ h ▸ hi
      simp only [hi, hna, ↓reduceDIte]; exact congrArg us (Fin.ext (by dsimp; rw [hfi, h]))
private theorem qfdFnMap_ev {n a b c} (h : b = a + 1) (xs : RelTuple n a) (y : Fin n) (us : RelTuple n c)
    (f : Fin (a + c + 1) → Fin (b + c))
    (hf : ∀ i, (f i).val = if i.val < a then i.val else if i.val = a + c then a else b + (i.val - a)) :
    (fun i => appendEnv (fun i₀ : Fin b => let i' := Fin.cast h i₀; if hi : i'.val < a then xs ⟨i'.val, hi⟩ else y)
      us (f i)) = snocEnv (appendEnv xs us) y := funext fun i => by
  have hfi := hf i; unfold appendEnv snocEnv; by_cases hi : i.val < a
  · simp only [hi, ↓reduceIte] at hfi; have hi1 : (f i).val < b := hfi ▸ h ▸ Nat.lt_succ_of_lt hi
    simp only [hi1, Nat.lt_of_lt_of_le hi (Nat.le_add_right a c), hi, show (Fin.cast h ⟨(f i).val, hi1⟩).val < a from
      by dsimp; rw [hfi]; exact hi, ↓reduceDIte]
    exact congrArg xs (Fin.ext hfi)
  · by_cases hiL : i.val = a + c
    · simp only [hiL, Nat.not_lt_of_ge (Nat.le_add_right a c), ↓reduceIte] at hfi
      have hi1 : (f i).val < b := hfi ▸ h ▸ Nat.lt_succ_self a
      have hna : ¬ (Fin.cast h ⟨(f i).val, hi1⟩).val < a := by dsimp; rw [hfi]; exact Nat.lt_irrefl a
      simp only [hi1, hna, show ¬ i.val < a + c by rw [hiL]; exact Nat.lt_irrefl _, ↓reduceDIte]
    · simp only [hi, hiL, ↓reduceIte] at hfi
      have hLt : i.val < a + c := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hiL
      have hNA : ¬ (f i).val < b := hfi ▸ Nat.not_lt_of_ge (Nat.le_add_right b _)
      simp only [hi, hLt, hNA, ↓reduceDIte]; exact congrArg us (Fin.ext (by dsimp; rw [hfi, Nat.add_sub_cancel_left]))
/-- Translate any `DynQF` program `P` into an equivalent relational `DynFO` program `P.qfToDynFO`. -/
noncomputable def DynProgram.qfToDynFO {σ : RelSchema} {qArity : Nat}
    (P : DynProgram σ qArity false false) : DynProgram σ qArity true true :=
  { τ := withFnGraphs P.τ P.fnσ, fnσ := zeroFnSchema, nConsts := 0, initFn := fun f => Fin.elim0 f
    initRel := fun j => if hj : j.val < P.τ.numRels then
        (elimEmptyAux (cQFF (P.initRel ⟨j.val, hj⟩))).rename fun i => Fin.cast (by dsimp [withFnGraphs]; simp [hj]) i
      else (elimEmptyAux (cCondT (P.initFn (extFnIdx j hj)))).rename fun i => Fin.cast (wfgExt P.τ P.fnσ j hj).symm i
    updFn := fun _ _ f => Fin.elim0 f, query := cQFF P.query
    updRel := fun op r j => if hj : j.val < P.τ.numRels then
        (cQFF (P.updRel op r ⟨j.val, hj⟩)).rename fun i =>
          if hi : i.val < P.τ.arity ⟨j.val, hj⟩ then ⟨i.val, by rw [wfgLt j hj]; omega⟩
          else ⟨(withFnGraphs P.τ P.fnσ).arity j + (i.val - P.τ.arity ⟨j.val, hj⟩), by rw [wfgLt j hj]; omega⟩
      else
        let hAr := wfgExt P.τ P.fnσ j hj
        (cCondT (P.updFn op r (extFnIdx j hj))).rename fun i =>
          if hi : i.val < P.fnσ.arity (extFnIdx j hj) then ⟨i.val, by rw [hAr]; omega⟩
          else if _ : i.val = P.fnσ.arity (extFnIdx j hj) + σ.arity r then
            ⟨P.fnσ.arity (extFnIdx j hj), by rw [hAr]; omega⟩
          else ⟨(withFnGraphs P.τ P.fnσ).arity j + (i.val - P.fnσ.arity (extFnIdx j hj)), by rw [hAr]; omega⟩ }
private theorem qfToDynFO_initFn_eval {σ} {qArity n} (P : DynProgram σ qArity false false)
    (hn : 0 < n) (f : Fin P.fnσ.numFns) (xs : RelTuple n (P.fnσ.arity f)) (y : Fin n) :
    let eCfg : DynConfig zeroRelSchema zeroFnSchema n := ⟨emptyStruct zeroRelSchema n, zFn⟩
    (P.qfToDynFO.initRel (fnGraphIdx P.τ f)).eval hn (emptyStruct σ n) eCfg (constVal n hn)
      (fun i => let i' := Fin.cast (wfgR P.τ P.fnσ f) i; if hi : i'.val < P.fnσ.arity f then xs ⟨i'.val, hi⟩ else y) =
      decide ((P.initFn f).eval hn (emptyStruct σ n) eCfg (constVal n hn) xs = y) := by
  intro eCfg; let eFO : DynConfig (withFnGraphs zeroRelSchema zeroFnSchema) zeroFnSchema n :=
    ⟨emptyStruct (withFnGraphs zeroRelSchema zeroFnSchema) n, zFn⟩
  have hEnc0 : ConfigEncoded eCfg eFO := ⟨fun j => Fin.elim0 j, fun f₀ => Fin.elim0 f₀⟩
  have hnot : ¬ (fnGraphIdx P.τ f).val < P.τ.numRels := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  dsimp [DynProgram.qfToDynFO]; simp only [hnot, ↓reduceDIte]
  have hGen : ∀ (g : Fin P.fnσ.numFns) (_ : g = f)
      (hAr : (withFnGraphs P.τ P.fnσ).arity (fnGraphIdx P.τ f) = P.fnσ.arity g + 1),
      ((elimEmptyAux (cCondT (P.initFn g))).rename fun i => Fin.cast hAr.symm i).eval hn (emptyStruct σ n) eCfg
        (constVal n hn) (fun i => let j := Fin.cast (wfgR P.τ P.fnσ f) i; if hi : j.val < P.fnσ.arity f then
          xs ⟨j.val, hi⟩ else y) = decide ((P.initFn f).eval hn (emptyStruct σ n) eCfg (constVal n hn) xs = y) := by
    intro g hg hAr; subst hg; rw [DynFormula.eval_rename, constVal0_eq, ev_elimAux hn (emptyStruct σ n) eCfg eFO]
    rw [show (fun i : Fin (P.fnσ.arity g + 1) =>
        if hi : (Fin.cast (wfgR P.τ P.fnσ g) (Fin.cast hAr.symm i)).val < P.fnσ.arity g
        then xs ⟨(Fin.cast (wfgR P.τ P.fnσ g) (Fin.cast hAr.symm i)).val, hi⟩ else y) =
        snocEnv xs y from funext fun i => by
      by_cases hi : i.val < P.fnσ.arity g; · simp [hi, snocEnv]
      · obtain rfl : i = Fin.last (P.fnσ.arity g) := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
        simp [Fin.last, snocEnv]]
    exact evCCondT hn (emptyStruct σ n) eCfg eFO hEnc0 (P.initFn g) xs y
  exact hGen _ (Fin.ext (Nat.add_sub_cancel_left _ _)) (wfgExt P.τ P.fnσ _ hnot)
private theorem qfToDynFO_updRel_eval {σ} {qArity n} (P : DynProgram σ qArity false false)
    (hn : 0 < n) (S : FinStruct σ n) (Aux : DynConfig P.τ P.fnσ n)
    (AuxFO : DynConfig (withFnGraphs P.τ P.fnσ) zeroFnSchema n) (hEnc : ConfigEncoded Aux AuxFO)
    (u : DynUpdate σ n) (j : Fin P.τ.numRels) (xs : RelTuple n (P.τ.arity j)) :
    (P.qfToDynFO.updRel u.op u.relIdx (castAuxIdx P.fnσ j)).eval hn S AuxFO (constVal n hn)
    (appendEnv (fun i₀ => xs (Fin.cast (wfgL P.τ P.fnσ j) i₀)) u.args) =
    (P.updRel u.op u.relIdx j).eval hn S Aux (constVal n hn) (appendEnv xs u.args) := by
  have hjLt : (castAuxIdx P.fnσ j).val < P.τ.numRels := j.isLt; have hAr := wfgL P.τ P.fnσ j
  dsimp [DynProgram.qfToDynFO]; simp only [hjLt, ↓reduceDIte]
  have hGen : ∀ (j' : Fin P.τ.numRels) (_ : j' = j) f (hf : ∀ i, (f i).val = i.val),
      ((cQFF (P.updRel u.op u.relIdx j')).rename f).eval hn S AuxFO (constVal n hn)
        (appendEnv (fun i₀ => xs (Fin.cast hAr i₀)) u.args) =
      (P.updRel u.op u.relIdx j).eval hn S Aux (constVal n hn) (appendEnv xs u.args) := by
    intro j' hj' f hf; subst hj'; rw [constVal0_eq, DynFormula.eval_rename, qfdRelMap_ev hAr xs u.args f hf]
    exact evCQFF hn S Aux AuxFO hEnc (P.updRel u.op u.relIdx j') _
  exact hGen ⟨(castAuxIdx P.fnσ j).val, hjLt⟩ (Fin.ext rfl) _
    fun i => by split_ifs <;> simp [wfgLt (castAuxIdx P.fnσ j) hjLt]; omega
private theorem qfToDynFO_updFn_eval {σ} {qArity n} (P : DynProgram σ qArity false false)
    (hn : 0 < n) (S : FinStruct σ n) (Aux : DynConfig P.τ P.fnσ n)
    (AuxFO : DynConfig (withFnGraphs P.τ P.fnσ) zeroFnSchema n) (hEnc : ConfigEncoded Aux AuxFO)
    (u : DynUpdate σ n) (f : Fin P.fnσ.numFns) (xs : RelTuple n (P.fnσ.arity f)) (y : Fin n) :
    (P.qfToDynFO.updRel u.op u.relIdx (fnGraphIdx P.τ f)).eval hn S AuxFO (constVal n hn)
    (appendEnv (fun i₀ => let i' := Fin.cast (wfgR P.τ P.fnσ f) i₀
      if hi : i'.val < P.fnσ.arity f then xs ⟨i'.val, hi⟩ else y) u.args) =
    decide ((P.updFn u.op u.relIdx f).eval hn S Aux (constVal n hn) (appendEnv xs u.args) = y) := by
  have hnot : ¬ (fnGraphIdx P.τ f).val < P.τ.numRels := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  dsimp [DynProgram.qfToDynFO]; simp only [hnot, ↓reduceDIte]
  have hGen : ∀ (g : Fin P.fnσ.numFns) (_ : g = f) (mp : Fin (P.fnσ.arity g + σ.arity u.relIdx + 1) →
        Fin ((withFnGraphs P.τ P.fnσ).arity (fnGraphIdx P.τ f) + σ.arity u.relIdx)),
      (∀ i, (mp i).val = if i.val < P.fnσ.arity g then i.val
        else if i.val = P.fnσ.arity g + σ.arity u.relIdx then P.fnσ.arity g
        else (withFnGraphs P.τ P.fnσ).arity (fnGraphIdx P.τ f) + (i.val - P.fnσ.arity g)) →
      ((cCondT (P.updFn u.op u.relIdx g)).rename mp).eval hn S AuxFO (constVal n hn)
        (appendEnv (fun i₀ => let i' := Fin.cast (wfgR P.τ P.fnσ f) i₀
          if hi : i'.val < P.fnσ.arity f then xs ⟨i'.val, hi⟩ else y) u.args) =
      decide ((P.updFn u.op u.relIdx f).eval hn S Aux (constVal n hn) (appendEnv xs u.args) = y) := by
    intro g hg mp hmp; subst hg
    rw [constVal0_eq, DynFormula.eval_rename, qfdFnMap_ev (wfgR P.τ P.fnσ g) xs y u.args mp hmp]
    exact evCCondT hn S Aux AuxFO hEnc (P.updFn u.op u.relIdx g) (appendEnv xs u.args) y
  exact hGen _ (Fin.ext (Nat.add_sub_cancel_left _ _)) _ fun i => by split_ifs <;> rfl
/-- Trace invariant: `P.qfToDynFO.runTrace` maintains `ConfigEncoded` of `P.runTrace`. -/
theorem DynProgram.qfToDynFO_runTrace_encoded {σ : RelSchema} {qArity : Nat}
    (P : DynProgram σ qArity false false) {n : Nat} (hn : 0 < n) (tr : List (DynUpdate σ n)) :
    (P.qfToDynFO.runTrace hn tr).1 = (P.runTrace hn tr).1 ∧
    ConfigEncoded (P.runTrace hn tr).2 (P.qfToDynFO.runTrace hn tr).2 := by
  induction tr using List.reverseRecOn with
  | nil =>
      let eC : DynConfig zeroRelSchema zeroFnSchema n := ⟨emptyStruct zeroRelSchema n, zFn⟩
      let eF : DynConfig (withFnGraphs zeroRelSchema zeroFnSchema) zeroFnSchema n :=
        ⟨emptyStruct (withFnGraphs zeroRelSchema zeroFnSchema) n, zFn⟩
      refine ⟨rfl, fun j xs => ?_, fun f xs y => qfToDynFO_initFn_eval P hn f xs y⟩
      change (P.qfToDynFO.initRel (castAuxIdx P.fnσ j)).eval hn (emptyStruct σ n) eC (constVal n hn) _ = _
      dsimp only [DynProgram.qfToDynFO];
        simp only [show (castAuxIdx P.fnσ j).val < P.τ.numRels from j.isLt, ↓reduceDIte]
      rw [DynFormula.eval_rename, constVal0_eq, ev_elimAux hn (emptyStruct σ n) eC eF]
      exact evCQFF hn (emptyStruct σ n) eC eF ⟨fun j => Fin.elim0 j, fun f => Fin.elim0 f⟩ (P.initRel j) xs
  | append_singleton tr u ih =>
      obtain ⟨hS, hEnc⟩ := ih; rw [DynProgram.runTrace_snoc, DynProgram.runTrace_snoc]
      refine ⟨by dsimp only; rw [hS], fun j xs => ?_, fun f xs y => ?_⟩
      · change (P.qfToDynFO.updRel u.op u.relIdx (castAuxIdx P.fnσ j)).eval hn
          (P.qfToDynFO.runTrace hn tr).1 (P.qfToDynFO.runTrace hn tr).2 (constVal n hn) _ = _
        rw [hS]; exact qfToDynFO_updRel_eval P hn _ _ _ hEnc u j xs
      · change (P.qfToDynFO.updRel u.op u.relIdx (fnGraphIdx P.τ f)).eval hn
          (P.qfToDynFO.runTrace hn tr).1 (P.qfToDynFO.runTrace hn tr).2 (constVal n hn) _ = _
        rw [hS]; exact qfToDynFO_updFn_eval P hn _ _ _ hEnc u f xs y
/-- **`DynQF ⊆ DynFO` (`dynQF_subset_dynFO`):** Every quantifier-free dynamic program with auxiliary functions is
simulated by a relational `DynFO` program over `withFnGraphs P.τ P.fnσ`. -/
theorem dynQF_subset_dynFO {σ : RelSchema} {qArity : Nat} {prob : DynProblem σ qArity}
    (h : InDynQF prob) : InDynFO prob := by
  obtain ⟨P, hM⟩ := h; refine ⟨P.qfToDynFO, rfl, rfl, fun n hn tr htr q => ?_⟩
  have hRun := P.qfToDynFO_runTrace_encoded (by omega) tr; dsimp only [DynProgram.evalAt]
  change P.qfToDynFO.query.eval (by omega) _ _ (constVal n (by omega) (nConsts := 0)) q = _; rw [hRun.1, constVal0_eq]
  exact (evCQFF (by omega) _ _ _ hRun.2 P.query q).trans (hM n hn tr htr q)
/-! ## Section 2: `DynFO = DynAC⁰` via `BIS90` (`DLOGTIME-AC⁰ = FO[<, Bit]`) -/
/-! ### Step-Word Encoding & `DynAC0Program` -/
/-- Maximum relation arity occurring across relational schema `ρ`. -/
def maxRelArity (ρ : RelSchema) : Nat := (List.finRange ρ.numRels).foldl (fun m i => max m (ρ.arity i)) 0
/-- Helper: `maxRelArity ρ` dominates every `ρ.arity r`. -/
theorem arity_le_maxRelArity (ρ : RelSchema) (r : Fin ρ.numRels) : ρ.arity r ≤ maxRelArity ρ := by
  have hgen : ∀ (xs : List (Fin ρ.numRels)) (init : Nat), init ≤ xs.foldl (fun m i => max m (ρ.arity i)) init ∧
      ∀ x ∈ xs, ρ.arity x ≤ xs.foldl (fun m i => max m (ρ.arity i)) init := by
    intro xs; induction xs with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ hx => nomatch hx⟩
    | cons y ys ih =>
      intro init; obtain ⟨h1, h2⟩ := ih (max init (ρ.arity y))
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx =>
        (List.mem_cons.mp hx).elim (fun h => by subst h; exact Nat.le_trans (Nat.le_max_right _ _) h1) (h2 x)⟩
  exact (hgen (List.finRange ρ.numRels) 0).2 r (List.mem_finRange r)
/-- Canonical free-variable tuple budget covering `initRel`, `updRel`, and `query`. -/
def stepKMax (σ τ : RelSchema) (qArity : Nat) : Nat := max qArity (maxRelArity τ + maxRelArity σ)
private def sTS (σ τ : RelSchema) (kArgs : Nat) : Nat := 1 + σ.numRels + τ.numRels + kArgs
private def sA (σ τ : RelSchema) : Nat := max 2 (max (maxRelArity σ) (maxRelArity τ))
private def sSB (σ τ : RelSchema) (kArgs : Nat) : Nat := Nat.log2 (sTS σ τ kArgs) + 1
private def sK (σ τ : RelSchema) (kArgs : Nat) : Nat := sA σ τ + sSB σ τ kArgs
private def sW (n : Nat) : Nat := lg2 n + 1
/-- Exact binary word length `N = 2 ^ (K * W)` for encoding `(n, S, Aux, env)`. -/
def stepWordLen (σ τ : RelSchema) (kArgs n : Nat) : Nat := 2 ^ (sK σ τ kArgs * sW n)
private theorem sLay (σ τ) (kArgs) {n} (hn : 2 ≤ n) : let A := sA σ τ; let S := sSB σ τ kArgs; let K := sK σ τ kArgs
    let W := sW n; let P := 2 ^ W; let N := stepWordLen σ τ kArgs n
    2 ≤ A ∧ 1 ≤ S ∧ sTS σ τ kArgs < 2 ^ S ∧ 3 ≤ K ∧ maxRelArity σ ≤ A ∧ maxRelArity τ ≤ A ∧
    1 ≤ W ∧ n ≤ P ∧ 2 ^ lg2 n < n ∧ P < 2 ^ (A * W) ∧ 2 ^ (A * W) < N ∧ 8 ≤ N ∧ K * W < N := by
  intro A S K W P N; have hA2 : 2 ≤ A := Nat.le_max_left 2 _
  have hM : max (maxRelArity σ) (maxRelArity τ) ≤ A := by dsimp [A, sA]; exact Nat.le_max_right _ _
  have hS1 : 1 ≤ S := by dsimp [S, sSB]; exact Nat.le_add_left 1 _
  have hTS : sTS σ τ kArgs < 2 ^ S := by dsimp [S, sSB]; exact Nat.lt_log2_self
  have hK3 : 3 ≤ K := by dsimp [K, sK]; omega
  obtain ⟨h2l, hnle, _⟩ := log2_pred_bounds hn; have hW1 : 1 ≤ W := by dsimp [W, sW]; omega
  have hKW3 : 3 ≤ K * W := Nat.le_trans (by decide) (Nat.mul_le_mul hK3 hW1)
  have hWA : W < A * W := by simpa using Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le o2 hA2) hW1
  have hAK : A * W < K * W := Nat.mul_lt_mul_of_pos_right (by dsimp [K, sK]; omega) hW1
  exact ⟨hA2, hS1, hTS, hK3, le_trans (Nat.le_max_left _ _) hM, le_trans (Nat.le_max_right _ _) hM,
    hW1, hnle, h2l, Nat.pow_lt_pow_right o2 hWA, Nat.pow_lt_pow_right o2 hAK,
    Nat.le_trans (by decide) (Nat.pow_le_pow_right z2 hKW3), nat_lt_two_pow_self _⟩
private def wDig (W pos m : Nat) : Nat := (pos / 2 ^ (m * W)) % 2 ^ W
private theorem wDig_lt (W pos m) : wDig W pos m < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
private def sTV (W arMax ar n pos : Nat) : Bool := finAllBool (fun i : Fin ar => decide (wDig W pos i.val < n)) &&
  finAllBool (fun m : Fin arMax => if m.val < ar then true else decide (wDig W pos m.val = 0))
private def sSV (W arMax S_bits pos : Nat) : Bool :=
    finAllBool fun t : Fin S_bits => decide (wDig W pos (arMax + t.val) ≤ 1)
private def sSO (W arMax S_bits pos : Nat) : Nat := bitsVal (fun t => decide (wDig W pos (arMax + t) = 1)) S_bits
private def sTArgs {W A ar n posVal : Nat} (hVt : sTV W A ar n posVal = true) : Fin ar → Fin n := fun i =>
    ⟨wDig W posVal i.val,
      by unfold sTV at hVt; rw [Bool.and_eq_true, finAllBool_iff] at hVt; exact of_decide_eq_true (hVt.1 i)⟩
private def encSWB (σ τ : RelSchema) (kArgs n : Nat)
    (S : FinStruct σ n) (Aux : FinStruct τ n) (env : Fin kArgs → Fin n) (posVal : Nat) : Bool :=
  let A := sA σ τ; let S_bits := sSB σ τ kArgs; let W := sW n; if _h0 : posVal < 2 ^ (A * W) then decide (posVal < n)
  else if _hV : sSV W A S_bits posVal = false then false
  else let slot := sSO W A S_bits posVal; if hR : 1 ≤ slot ∧ slot < 1 + σ.numRels then
      let r : Fin σ.numRels := ⟨slot - 1, by omega⟩
      if hVal : sTV W A (σ.arity r) n posVal = true then S.rel r (sTArgs hVal) else false
    else if hJ : 1 + σ.numRels ≤ slot ∧ slot < 1 + σ.numRels + τ.numRels then
      let j : Fin τ.numRels := ⟨slot - (1 + σ.numRels), by omega⟩
      if hVal : sTV W A (τ.arity j) n posVal = true then Aux.rel j (sTArgs hVal) else false
    else if _hT : 1 + σ.numRels + τ.numRels ≤ slot ∧ slot < 1 + σ.numRels + τ.numRels + kArgs then
      let t : Fin kArgs := ⟨slot - (1 + σ.numRels + τ.numRels), by omega⟩
      if _hRest : sTV W A 1 n posVal = true then decide (wDig W posVal 0 = (env t).val) else false
    else false
/-- Uniform binary word encoding `(S, Aux, env)` on domain `Fin n` (`2 ≤ n`) into `BitWord N`. -/
def encodeStepWord (σ τ : RelSchema) (kArgs : Nat) {n : Nat} (_hn : 2 ≤ n)
    (S : FinStruct σ n) (Aux : FinStruct τ n) (env : Fin kArgs → Fin n) :
    BitWord (stepWordLen σ τ kArgs n) := fun pos => encSWB σ τ kArgs n S Aux env pos.val
/-- Pad a tuple `xs : RelTuple n k` with `⟨0, _⟩` up to length `kArgs`. -/
def padStepArgs (kArgs : Nat) {n k : Nat} (hn : 2 ≤ n) (xs : RelTuple n k) : Fin kArgs → Fin n :=
  fun t => if ht : t.val < k then xs ⟨t.val, ht⟩ else ⟨0, by omega⟩
private def sBS (W : Nat) : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0 | m + 1, a => sBS W (fun i => a i.castSucc) + a (Fin.last m) * 2 ^ (m * W)
private theorem sBS_lt (W) : ∀ {m} (a : Fin m → Nat), (∀ i, a i < 2 ^ W) → sBS W a < 2 ^ (m * W)
  | 0, _, _ => by simp [sBS]
  | m + 1, a, ha => by
      unfold sBS; have ih := sBS_lt W (fun i : Fin m => a i.castSucc) (fun i => ha i.castSucc)
      have hLast : a (Fin.last m) ≤ 2 ^ W - 1 := by have := ha (Fin.last m); omega
      have hMul := Nat.mul_le_mul_right (2 ^ (m * W)) hLast;
          have hPow : 2 ^ ((m + 1) * W) = 2 ^ W * 2 ^ (m * W) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm,
          Nat.pow_add]
      have hDist : (2 ^ W - 1) * 2 ^ (m * W) + 2 ^ (m * W) = 2 ^ W * 2 ^ (m * W) := by rw [Nat.sub_mul, Nat.one_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos W))]
      omega
private theorem wDig_sBS {W} : ∀ {m} (a : Fin m → Nat),
    (∀ i, a i < 2 ^ W) → ∀ j : Nat, wDig W (sBS W a) j = if hj : j < m then a ⟨j, hj⟩ else 0
  | 0, _, _, j => by simp [wDig, sBS, Nat.not_lt_zero j]
  | m + 1, a, ha, j => by
      by_cases hj : j < m
      · unfold sBS; simp only [show j < m + 1 by omega, ↓reduceDIte]
        have hdvd : 2 ^ W ∣ a (Fin.last m) * 2 ^ ((m - j) * W) := by
          have : W ≤ (m - j) * W := Nat.le_mul_of_pos_left W (by omega)
          rw [show (m - j) * W = ((m - j) * W - W) + W by omega, Nat.pow_add]
          exact Dvd.intro_left (a (Fin.last m) * 2 ^ ((m - j) * W - W))
            (by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ ((m - j) * W - W))])
        unfold wDig; rw [show m * W = (m - j) * W + j * W by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hj)],
          Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (j * W)),
          Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
        simpa [wDig, hj] using wDig_sBS (fun i : Fin m => a i.castSucc) (fun i => ha i.castSucc) j
      · by_cases heq : j = m
        · subst heq; unfold sBS wDig; simp [Nat.add_mul_div_right _ _ (Nat.two_pow_pos (j * W)),
            Nat.div_eq_of_lt (sBS_lt W _ (fun i => ha i.castSucc)), Nat.mod_eq_of_lt (ha (Fin.last j))]; rfl
        · simp only [show ¬ j < m + 1 by omega, ↓reduceDIte]; unfold wDig
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (sBS_lt W a ha)
            (Nat.pow_le_pow_right z2 (Nat.mul_le_mul_right W (by omega)))), Nat.zero_mod]
private def sSD (σ τ : RelSchema) (kArgs ar slot : Nat) (xs : Fin ar → Nat) : Fin (sK σ τ kArgs) → Nat := fun m =>
  let A := sA σ τ; if hm : m.val < ar then xs ⟨m.val, hm⟩ else if m.val < A then 0
  else if bitPred slot (m.val - A) then 1 else 0
private theorem sSD_lt {σ τ} {kArgs n ar slot} (hn : 2 ≤ n)
    (_har : ar ≤ sA σ τ) (xs : Fin ar → Fin n) (m : Fin (sK σ τ kArgs)) :
    sSD σ τ kArgs ar slot (fun i => (xs i).val) m < 2 ^ sW n := by
  have hB := sLay σ τ kArgs hn; have hW1 := hB.2.2.2.2.2.2.1; have hnP := hB.2.2.2.2.2.2.2.1
  unfold sSD; dsimp; by_cases h1 : m.val < ar
  · simp [h1]; exact Nat.lt_of_lt_of_le (xs _).isLt hnP
  · by_cases h2 : m.val < sA σ τ
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; by_cases h3 : bitPred slot (m.val - sA σ τ) = true
      · simp only [h3, ↓reduceIte]; exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right z2 hW1)
      · simp only [h3]; exact Nat.two_pow_pos _
private theorem bitsVal_congr {f g : Nat → Bool} : ∀ (k), (∀ i < k, f i = g i) → bitsVal f k = bitsVal g k
  | 0, _ => rfl
  | k + 1, h =>
      by unfold bitsVal; rw [bitsVal_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
private theorem sDig_props {σ τ} {kArgs n ar slot} (hn : 2 ≤ n)
    (har : ar ≤ sA σ τ) (hSlot : slot < 2 ^ sSB σ τ kArgs) (xs : Fin ar → Fin n) :
    let A := sA σ τ; let S_bits := sSB σ τ kArgs; let W := sW n
    let posVal := sBS W (sSD σ τ kArgs ar slot (fun i => (xs i).val))
    posVal < stepWordLen σ τ kArgs n ∧ (1 ≤ slot → ¬ posVal < 2 ^ (A * W)) ∧
    sSV W A S_bits posVal = true ∧ sSO W A S_bits posVal = slot ∧
    sTV W A ar n posVal = true ∧ (∀ i : Fin ar, wDig W posVal i.val = (xs i).val) := by
  intro A S_bits W posVal; have hAK : A ≤ sK σ τ kArgs := Nat.le_add_right _ _
  have hDig : ∀ m : Fin (sK σ τ kArgs), wDig W posVal m.val = sSD σ τ kArgs ar slot (fun i =>
    (xs i).val) m := fun m => by dsimp [posVal]; rw [wDig_sBS _ (sSD_lt hn har xs) m.val]; simp [m.isLt]
  have hHi : ∀ t < S_bits, wDig W posVal (A + t) = if bitPred slot t then 1 else 0 := fun t ht => by
    rw [hDig ⟨A + t, Nat.add_lt_add_left ht A⟩]; unfold sSD
    simp [A, Nat.not_lt_of_ge (Nat.le_trans har (Nat.le_add_right A t))]
  have hSEq : sSO W A S_bits posVal = slot := by
    unfold sSO; rw [bitsVal_congr (g := bitPred slot) S_bits fun t ht =>
      by rw [hHi t ht]; cases bitPred slot t <;> decide]
    exact bitsVal_bitPred_eq hSlot
  have hNL : 1 ≤ slot → ¬ posVal < 2 ^ (A * W) := fun h1 hlt => by
    have hZ : ∀ k, (∀ t < k, wDig W posVal (A + t) = 0) → bitsVal (fun t =>
      decide (wDig W posVal (A + t) = 1)) k = 0 := by
          intro k; induction k with
      | zero => exact fun _ => rfl
      | succ k ih => intro hz; unfold bitsVal; rw [ih (fun t ht => hz t (Nat.lt_succ_of_lt ht)),
          hz k (Nat.lt_succ_self k)]; simp [boolNat]
    have h0 : sSO W A S_bits posVal = 0 := hZ S_bits fun t _ =>
        by unfold wDig; rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right z2 (Nat.mul_le_mul_right W (Nat.le_add_right A t)))), Nat.zero_mod]
    omega
  have hAt : ∀ i : Fin ar, wDig W posVal i.val = (xs i).val := fun i => by
    rw [hDig ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans hAK)⟩]; unfold sSD; simp [i.isLt]
  refine ⟨sBS_lt W _ (sSD_lt hn har xs), hNL, (finAllBool_iff (p := _)).mpr fun t =>
      by rw [hHi t.val t.isLt]; split_ifs <;> decide, hSEq, ?_, hAt⟩
  unfold sTV; rw [Bool.and_eq_true, finAllBool_iff, finAllBool_iff]; refine ⟨fun i =>
    decide_eq_true (by rw [hAt i]; exact (xs i).isLt), fun m => by
      by_cases hm : m.val < ar; · simp [hm]
      · simp only [hm, ↓reduceIte, decide_eq_true_eq]; rw [hDig ⟨m.val, Nat.lt_of_lt_of_le m.isLt hAK⟩]
        unfold sSD; dsimp; simp [hm, show m.val < sA σ τ from m.isLt]⟩
private theorem relSlot_dite_congr {W A n posVal} {α : Type} {f : α → Nat}
    {R : (a : α) → RelTuple n (f a) → Bool} {a : α} (b : α) (h : a = b) :
    (if hVt : sTV W A (f a) n posVal = true then R a (sTArgs hVt) else false) =
    (if hVt : sTV W A (f b) n posVal = true then R b (sTArgs hVt) else false) := by subst h; rfl
private theorem encSWB_cases {σ τ kArgs n} {S : FinStruct σ n} {Aux : FinStruct τ n}
    {env : Fin kArgs → Fin n} {posVal} (hNL : ¬ posVal < 2 ^ (sA σ τ * sW n))
    (hSV : sSV (sW n) (sA σ τ) (sSB σ τ kArgs) posVal = true) :
    (∀ r : Fin σ.numRels, sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal = 1 + r.val → encSWB σ τ kArgs n S Aux env posVal =
        if hVal : sTV (sW n) (sA σ τ) (σ.arity r) n posVal = true then S.rel r (sTArgs hVal) else false) ∧
    (∀ j : Fin τ.numRels, sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal = 1 + σ.numRels + j.val →
      encSWB σ τ kArgs n S Aux env posVal =
        if hVal : sTV (sW n) (sA σ τ) (τ.arity j) n posVal = true then Aux.rel j (sTArgs hVal) else false) ∧
    (∀ t : Fin kArgs, sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal = 1 + σ.numRels + τ.numRels + t.val →
      encSWB σ τ kArgs n S Aux env posVal =
        if _ : sTV (sW n) (sA σ τ) 1 n posVal = true then decide (wDig (sW n) posVal 0 = (env t).val) else false) := by
  refine ⟨fun r hS => ?_, fun j hS => ?_, fun t hS => ?_⟩
  · have hR : 1 ≤ sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal ∧
        sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal < 1 + σ.numRels := by rw [hS]; have := r.isLt; omega
    unfold encSWB; rw [dR hNL, dR (by rw [hSV]; decide), dL hR]
    exact relSlot_dite_congr r (Fin.ext (by dsimp; rw [hS, Nat.add_sub_cancel_left]))
  · have hJ : 1 + σ.numRels ≤ sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal ∧
        sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal < 1 + σ.numRels + τ.numRels := by rw [hS]; have := j.isLt; omega
    unfold encSWB; rw [dR hNL, dR (by rw [hSV]; decide), dR (by rw [hS]; omega), dL hJ]
    exact relSlot_dite_congr j (Fin.ext (by dsimp; rw [hS, Nat.add_sub_cancel_left]))
  · have hT : 1 + σ.numRels + τ.numRels ≤ sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal ∧
        sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal < 1 + σ.numRels + τ.numRels + kArgs :=
            by rw [hS]; have := t.isLt; omega
    unfold encSWB; rw [dR hNL, dR (by rw [hSV]; decide), dR (by rw [hS]; omega), dR (by rw [hS]; omega), dL hT]
    rw [show (⟨sSO (sW n) (sA σ τ) (sSB σ τ kArgs) posVal - (1 + σ.numRels + τ.numRels), by omega⟩ : Fin kArgs) = t
      from Fin.ext (by dsimp; rw [hS, Nat.add_sub_cancel_left])]
private theorem encSW_in {σ τ} {kArgs n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n)
    (env : Fin kArgs → Fin n) (r : Fin σ.numRels) (xs : RelTuple n (σ.arity r)) :
    let W := sW n; let posVal := sBS W (sSD σ τ kArgs (σ.arity r) (1 + r.val) (fun i => (xs i).val))
    ∃ (hPos : posVal < stepWordLen σ τ kArgs n), encodeStepWord σ τ kArgs hn S Aux env ⟨posVal, hPos⟩ = S.rel r xs := by
  intro W posVal; have hB := sLay σ τ kArgs hn; have hAr := le_trans (arity_le_maxRelArity σ r) hB.2.2.2.2.1
  have hSlt : 1 + r.val < 2 ^ sSB σ τ kArgs := Nat.lt_trans (by dsimp [sTS]; omega) hB.2.2.1
  obtain ⟨hPosLt, hNL, hVB, hS, hV, hD⟩ := sDig_props hn hAr hSlt xs; refine ⟨hPosLt, ?_⟩
  change encSWB σ τ kArgs n S Aux env posVal = _; rw [(encSWB_cases (hNL (Nat.le_add_right 1 _)) hVB).1 r hS, dL hV]
  exact congrArg (S.rel r) (funext fun i => Fin.ext (hD i))
private theorem encSW_aux {σ τ} {kArgs n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n)
    (env : Fin kArgs → Fin n) (j : Fin τ.numRels) (xs : RelTuple n (τ.arity j)) :
    let W := sW n; let posVal := sBS W (sSD σ τ kArgs (τ.arity j) (1 + σ.numRels + j.val) (fun i => (xs i).val))
    ∃ (hPos : posVal < stepWordLen σ τ kArgs n),
      encodeStepWord σ τ kArgs hn S Aux env ⟨posVal, hPos⟩ = Aux.rel j xs := by
  intro W posVal; have hB := sLay σ τ kArgs hn; have hAr := le_trans (arity_le_maxRelArity τ j) hB.2.2.2.2.2.1
  have hSlt : 1 + σ.numRels + j.val < 2 ^ sSB σ τ kArgs := Nat.lt_trans (by dsimp [sTS]; omega) hB.2.2.1
  obtain ⟨hPosLt, hNL, hVB, hS, hV, hD⟩ := sDig_props hn hAr hSlt xs; refine ⟨hPosLt, ?_⟩
  change encSWB σ τ kArgs n S Aux env posVal = _; rw [(encSWB_cases (hNL (by omega)) hVB).2.1 j hS, dL hV]
  exact congrArg (Aux.rel j) (funext fun i => Fin.ext (hD i))
private theorem encSW_arg {σ τ} {kArgs n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n)
    (env : Fin kArgs → Fin n) (t : Fin kArgs) (v : Fin n) :
    let W := sW n; let posVal := sBS W (sSD σ τ kArgs 1 (1 + σ.numRels + τ.numRels + t.val) (fun _ => v.val))
    ∃ (hPos : posVal < stepWordLen σ τ kArgs n),
      encodeStepWord σ τ kArgs hn S Aux env ⟨posVal, hPos⟩ = decide (v = env t) := by
  intro W posVal; have hB := sLay σ τ kArgs hn
  have hSlt : 1 + σ.numRels + τ.numRels + t.val < 2 ^ sSB σ τ kArgs := Nat.lt_trans (by dsimp [sTS]; omega) hB.2.2.1
  obtain ⟨hPosLt, hNL, hVB, hS, hV, hD⟩ := sDig_props hn (Nat.le_trans (by decide) hB.1) hSlt (fun _ : Fin 1 => v)
  refine ⟨hPosLt, ?_⟩; change encSWB σ τ kArgs n S Aux env posVal = _
  rw [(encSWB_cases (hNL (by omega)) hVB).2.2 t hS, dL hV, hD ⟨0, Nat.zero_lt_one⟩,
    Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Fin.ext_iff]
private theorem encSW_0 {σ τ} {kArgs n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n) (env : Fin kArgs → Fin n)
    (x : Fin (stepWordLen σ τ kArgs n)) (hx : x.val < 2 ^ (sA σ τ * sW n)) :
    encodeStepWord σ τ kArgs hn S Aux env x = decide (x.val < n) := by unfold encodeStepWord encSWB; simp [hx]
/-- `DynAC⁰` program: auxiliary relations maintained by `DLOGTIME`-uniform `AC⁰` word languages. -/
structure DynAC0Program (σ : RelSchema) (qArity : Nat) where
  τ : RelSchema
  initRel : (j : Fin τ.numRels) → WordLang
  initRel_ac0 : ∀ j, InDlogtimeAC0 (initRel j)
  updRel : DynOp → (r : Fin σ.numRels) → (j : Fin τ.numRels) → WordLang
  updRel_ac0 : ∀ op r j, InDlogtimeAC0 (updRel op r j)
  query : WordLang
  query_ac0 : InDlogtimeAC0 query
/-- Initial auxiliary configuration computed by `P : DynAC0Program` on `emptyStruct σ n` (`2 ≤ n`). -/
def DynAC0Program.initConfig {σ : RelSchema} {qArity : Nat} (P : DynAC0Program σ qArity)
    {n : Nat} (hn : 2 ≤ n) : FinStruct P.τ n where
  rel j xs := let kArgs := stepKMax σ P.τ qArity
    P.initRel j (stepWordLen σ P.τ kArgs n)
      (encodeStepWord σ P.τ kArgs hn (emptyStruct σ n) (emptyStruct P.τ n) (padStepArgs kArgs hn xs))
/-- Single parallel transition step of `P : DynAC0Program` on `(S, Aux)` and update `u`. -/
def DynAC0Program.stepConfig {σ : RelSchema} {qArity : Nat} (P : DynAC0Program σ qArity)
    {n : Nat} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct P.τ n) (u : DynUpdate σ n) : FinStruct P.τ n where
  rel j xs := let kArgs := stepKMax σ P.τ qArity
    P.updRel u.op u.relIdx j (stepWordLen σ P.τ kArgs n)
      (encodeStepWord σ P.τ kArgs hn S Aux (padStepArgs kArgs hn (appendEnv xs u.args)))
/-- Sequential execution trace of a `DynAC0Program`. -/
def DynAC0Program.runTrace {σ : RelSchema} {qArity : Nat} (P : DynAC0Program σ qArity)
    {n : Nat} (hn : 2 ≤ n) (tr : List (DynUpdate σ n)) : FinStruct σ n × FinStruct P.τ n :=
  tr.foldl (fun ⟨S, Aux⟩ u => (applyUpdate S u, P.stepConfig hn S Aux u)) (emptyStruct σ n, P.initConfig hn)
/-- Output query evaluation of `P : DynAC0Program` at trace `tr` and query tuple `q`. -/
def DynAC0Program.evalAt {σ : RelSchema} {qArity : Nat} (P : DynAC0Program σ qArity)
    {n : Nat} (hn : 2 ≤ n) (tr : List (DynUpdate σ n)) (q : RelTuple n qArity) : Bool :=
  let st := P.runTrace hn tr; let kArgs := stepKMax σ P.τ qArity
  P.query (stepWordLen σ P.τ kArgs n) (encodeStepWord σ P.τ kArgs hn st.1 st.2 (padStepArgs kArgs hn q))
/-- Correctness of `DynAC0Program` `P` for dynamic problem `prob`. -/
def DynAC0Program.Maintains {σ : RelSchema} {qArity : Nat} (P : DynAC0Program σ qArity)
    (prob : DynProblem σ qArity) : Prop := ∀ (n : Nat) (hn : 2 ≤ n) (tr : List (DynUpdate σ n)), prob.validTrace n tr →
    ∀ q : RelTuple n qArity, P.evalAt hn tr q = prob.spec n (applyTrace (emptyStruct σ n) tr) q
/-- **`DynAC⁰`:** Dynamic problems maintained by a `DLOGTIME`-uniform `AC⁰` dynamic program. -/
def InDynAC0 {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) : Prop :=
  ∃ P : DynAC0Program σ qArity, P.Maintains prob
/-! ### Arithmetic Combinators for `DynFO` and `FO[<, Bit]` -/
private theorem foMulC : ∀ {k} (c) (x z : Fin k), FOArithDef (fun _ env => c * (env x).val = (env z).val)
  | _, 0, _, z => foOi (foZero_def z) (by simp [eq_comm])
  | k, c + 1, x, z => ((foMulC (k := k + 1) c x.castSucc (Fin.last k)).and
        (foPlus_def (Fin.last k) x.castSucc z.castSucc)).ex.ofIff fun _ _ env => ⟨fun ⟨w, hw1, hw2⟩ =>
                by simp only [snocEnv_castSucc, snocEnv_finLast] at hw1 hw2; rw [Nat.add_mul, Nat.one_mul, hw1, hw2],
         fun hmul => ⟨⟨c * (env x).val, Nat.lt_of_le_of_lt
           (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ c)) (Nat.le_of_eq hmul)) (env z).isLt⟩,
           by simp only [snocEnv_castSucc, snocEnv_finLast],
           by dsimp at hmul ⊢; simp only [snocEnv_castSucc, snocEnv_finLast]; rwa [Nat.add_mul, Nat.one_mul] at hmul⟩⟩
private theorem foAddT {k m K} (hK1 : m ≤ K - 1) (W acc : Fin k) (Sfn df : {N : Nat} → (Fin k → Fin N) → Nat)
    (hS : FOArithDef (k := k + 3) (fun N env => (K - 1) * (env W.castSucc.castSucc.castSucc).val < N ∧
    Sfn (fun i => env i.castSucc.castSucc.castSucc) = (env (Fin.last (k + 2))).val))
    (hTerm : FOArithDef (k := k + 3) (fun _ env =>
    df (fun i => env i.castSucc.castSucc.castSucc) * 2 ^ (env (Fin.last k).castSucc.castSucc).val =
    (env (Fin.last (k + 1)).castSucc).val)) :
    FOArithDef (k := k) (fun N env => (K - 1) * (env W).val < N ∧ Sfn env + df env * 2 ^ (m * (env W).val) =
    (env acc).val) :=
  let eW : Fin (k + 3) := (Fin.last k).castSucc.castSucc; let term : Fin (k + 3) := (Fin.last (k + 1)).castSucc
  let prev : Fin (k + 3) := Fin.last (k + 2); let W3 := W.castSucc.castSucc.castSucc
  ((hS.and ((foMulC m W3 eW).and (hTerm.and (foPlus_def prev term acc.castSucc.castSucc.castSucc)))).ex.ex.ex).ofIff
    fun _ _ env => by
      constructor
      · rintro ⟨_, _, _, ⟨hKW, hp⟩, he, hs, ha⟩
        simp only [eW, term, prev, W3, snocEnv_castSucc, snocEnv_finLast] at hKW he hs ha hp
        change Sfn env = _ at hp; change df env * _ = _ at hs; rw [← hp, ← hs, ← he] at ha; exact ⟨hKW, ha⟩
      · rintro ⟨hKW, hsum⟩; refine ⟨⟨m * (env W).val, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hK1) hKW⟩,
          ⟨df env * 2 ^ (m * (env W).val), Nat.lt_of_le_of_lt (hsum ▸ Nat.le_add_left _ _) (env acc).isLt⟩,
          ⟨Sfn env, Nat.lt_of_le_of_lt (hsum ▸ Nat.le_add_right _ _) (env acc).isLt⟩, ?_⟩
        simp only [eW, term, prev, W3, snocEnv_castSucc, snocEnv_finLast]
        exact ⟨⟨hKW, trivial⟩, trivial, trivial, hsum⟩
private theorem foSSSum (σ τ) (kArgs ar slot) {k} (W : Fin k) (args : Fin ar → Fin k) :
    ∀ (m) (hm : m ≤ sK σ τ kArgs) (acc : Fin k), FOArithDef (fun N env => (sK σ τ kArgs - 1) * (env W).val < N ∧
      sBS (env W).val (fun i : Fin m => sSD σ τ kArgs ar slot (fun j => (env (args j)).val)
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) = (env acc).val)
  | 0, _, acc => ((foMulC (sK σ τ kArgs - 1) W.castSucc (Fin.last k)).ex.and
      (foZero_def acc)).ofIff fun _ _ env => ⟨fun ⟨⟨eV, heV⟩, hz⟩ => by
          simp only [snocEnv_finLast, snocEnv_castSucc] at heV; exact ⟨heV ▸ eV.isLt, hz.symm⟩,
      fun ⟨hlt, hz⟩ => ⟨⟨⟨_, hlt⟩, by simp⟩, hz.symm⟩⟩
  | m + 1, hm, acc => by
      let A := sA σ τ; let K := sK σ τ kArgs; have hmK : m ≤ K := Nat.le_trans (Nat.le_succ m) hm
      have hK1 : m ≤ K - 1 := Nat.le_sub_of_add_le hm
      let prev : Fin (k + 3) := Fin.last (k + 2); let eW : Fin (k + 3) := (Fin.last k).castSucc.castSucc
      let term : Fin (k + 3) := (Fin.last (k + 1)).castSucc
      have hPrev : FOArithDef (k := k + 3) (fun N env => (K - 1) * (env W.castSucc.castSucc.castSucc).val < N ∧
          sBS (env W.castSucc.castSucc.castSucc).val (fun i : Fin m =>
            sSD σ τ kArgs ar slot (fun j => (env (args j).castSucc.castSucc.castSucc).val)
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmK⟩) = (env prev).val) :=
        foSSSum σ τ kArgs ar slot W.castSucc.castSucc.castSucc (fun j => (args j).castSucc.castSucc.castSucc) m hmK prev
      by_cases hmar : m < ar
      · exact (foAddT hK1 W acc (fun env => sBS (env W).val fun i : Fin m =>
          sSD σ τ kArgs ar slot (fun j => (env (args j)).val) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmK⟩)
          (fun env => (env (args ⟨m, hmar⟩)).val) hPrev (foOi (foShiftLeft_def (args ⟨m,
              hmar⟩).castSucc.castSucc.castSucc eW term) (by simp [eW, term, eq_comm]))).ofIff fun _ _ env => by
          have hd : sSD σ τ kArgs ar slot (fun j => (env (args j)).val) ⟨m, hm⟩ =
            (env (args ⟨m, hmar⟩)).val := by unfold sSD; simp [hmar]
          exact and_congr Iff.rfl ⟨fun h => by unfold sBS; simpa only [Fin.val_castSucc, Fin.val_last, hd]
                     using h,
            fun h => by unfold sBS at h; simpa only [Fin.val_castSucc, Fin.val_last, hd] using h⟩
      · by_cases hbit : ¬ m < A ∧ bitPred slot (m - A) = true
        · exact (foAddT hK1 W acc (fun env => sBS (env W).val fun i : Fin m =>
            sSD σ τ kArgs ar slot (fun j => (env (args j)).val) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmK⟩)
            (fun _ => 1) hPrev (foOi (foPow2_def eW term) (by simp [eW, term, eq_comm]))).ofIff
            fun _ _ env => by
            have hd : sSD σ τ kArgs ar slot (fun j => (env (args j)).val) ⟨m, hm⟩ = 1 :=
                    by dsimp [A] at hbit; unfold sSD; simp [hmar, hbit.1, hbit.2]
            exact and_congr Iff.rfl ⟨fun h => by unfold sBS; simpa only [Fin.val_castSucc, Fin.val_last, hd] using h,
              fun h => by unfold sBS at h; simpa only [Fin.val_castSucc, Fin.val_last, hd] using h⟩
        · exact (foSSSum σ τ kArgs ar slot W args m hmK acc).ofIff fun _ _ env => by
            have hd : sSD σ τ kArgs ar slot (fun j => (env (args j)).val) ⟨m, hm⟩ = 0 := by
              unfold sSD; dsimp; simp only [hmar, ↓reduceDIte]; by_cases hmA : m < sA σ τ; · simp [hmA]
              · have hbf : bitPred slot (m - sA σ τ) = false := Bool.eq_false_iff.mpr fun hc => hbit ⟨hmA, hc⟩
                simp [hmA, hbf]
            exact and_congr Iff.rfl ⟨fun h => by unfold sBS; simpa [hd] using h,
              fun h => by unfold sBS at h; simpa [hd] using h⟩
/-! ### Forward Compiler: `DynFO ⊆ DynAC⁰` (`dynFO_subset_dynAC0`) -/
private def VSCtx (σ τ : RelSchema) (kArgs N : Nat) (w : BitWord N) (W P PA nLast : Fin N) : Prop :=
  3 ≤ N ∧ 1 ≤ W.val ∧ sK σ τ kArgs * W.val < N ∧ sK σ τ kArgs * W.val = Nat.log2 (N - 1) + 1 ∧
  P.val = 2 ^ W.val ∧ PA.val = 2 ^ (sA σ τ * W.val) ∧ nLast.val < P.val ∧ nLast.val + 1 < PA.val ∧ w nLast = true ∧
  (∃ nNext : Fin N, nNext.val = nLast.val + 1 ∧ w nNext = false) ∧ (∀ x : Fin N, x.val ≤ nLast.val → w x = true) ∧
  (∀ x : Fin N, nLast.val < x.val → x.val < PA.val → w x = false)
private theorem vsLogEq (K W N) (hK3 : 3 ≤ K) (hW1 : 1 ≤ W) (hN : N = 2 ^ (K * W)) : Nat.log2 (N - 1) + 1 = K * W := by
  have hKW1 : 1 ≤ K * W := Nat.le_trans (by decide) (Nat.mul_le_mul hK3 hW1)
  have h2m : 2 ^ (K * W - 1) * 2 = 2 ^ (K * W) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hKW1]
  have hPos : 1 ≤ 2 ^ (K * W - 1) := Nat.two_pow_pos _; have hN1 : N = 2 ^ (K * W - 1) * 2 := hN.trans h2m.symm
  have hNge2 : 2 ≤ N := by rw [hN1]; exact Nat.le_mul_of_pos_left 2 hPos
  have hge : K * W - 1 ≤ Nat.log2 (N - 1) := (Nat.le_log2 (Nat.sub_ne_zero_of_lt hNge2)).mpr (by rw [hN1]; omega)
  have hlt : Nat.log2 (N - 1) < K * W := by
    by_contra hc; have hle := Nat.le_of_not_lt hc
    have := Nat.le_trans (Nat.pow_le_pow_right z2 hle) (Nat.log2_self_le (Nat.sub_ne_zero_of_lt hNge2))
    rw [hN1, ← h2m] at this; omega
  omega
private theorem vsCtx_FO (σ τ) (kArgs) :
    FODef (k := 4) (fun N w env => VSCtx σ τ kArgs N w (env 0) (env 1) (env 2) (env 3)) := by
  let W : Fin 4 := 0; let P : Fin 4 := 1; let PA : Fin 4 := 2; let nLast : Fin 4 := 3; let K := sK σ τ kArgs
  let A := sA σ τ
  have hKW : FODef (k := 4) (fun N _ env => K * (env W).val < N ∧ K * (env W).val = Nat.log2 (N - 1) + 1) :=
    (((foLog2Pred_def (Fin.last 4)).and ((foSucc_def (Fin.last 4).castSucc (Fin.last 5)).and
      (foMulC K W.castSucc.castSucc (Fin.last 5))).ex).ex).ofIff fun N _ env => ⟨by
      rintro ⟨_, hm, e, hs, hk⟩; simp only [W, snocEnv_finLast, snocEnv_castSucc] at hm hs hk
      exact ⟨hk ▸ e.isLt, by rw [hk, ← hs, hm]⟩, by
      rintro ⟨hlt, heq⟩
      have hmLt : Nat.log2 (N - 1) < N := by
        by_cases hN2 : 2 ≤ N
        · exact Nat.lt_trans (Nat.lt_succ_self _) (log2_pred_bounds hN2).2.2
        · have hN1 : N = 1 := Nat.le_antisymm (Nat.le_of_not_lt hN2) (Nat.lt_of_le_of_lt (Nat.zero_le _) (env W).isLt)
          rw [hN1]; decide
      refine ⟨⟨Nat.log2 (N - 1), hmLt⟩, by simp only [snocEnv_finLast], ⟨K * (env W).val, hlt⟩, ?_, ?_⟩ <;>
        simp only [W, snocEnv_finLast, snocEnv_castSucc, heq]⟩
  have hPA : FODef (k := 4) (fun _ _ env => (env PA).val = 2 ^ (A * (env W).val)) :=
    ((foMulC A W.castSucc (Fin.last 4)).and (foPow2_def (Fin.last 4) PA.castSucc)).ex.ofIff fun N _ env => ⟨by
      rintro ⟨_, he, hp⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at he hp; rw [hp, he], fun hp => by
      by_cases hW0 : (env W).val = 0
      · refine ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (env W).isLt⟩,
          by simp only [W, snocEnv_finLast, snocEnv_castSucc, hW0]; rfl,
          by simp only [PA, snocEnv_finLast, snocEnv_castSucc]; rw [hp, hW0]; simp⟩
      · refine ⟨⟨A * (env W).val, Nat.lt_trans (nat_lt_two_pow_self _) (hp ▸ (env PA).isLt)⟩,
          by simp only [W, snocEnv_finLast, snocEnv_castSucc],
          by simp only [PA, snocEnv_finLast, snocEnv_castSucc]; exact hp⟩⟩
  have hnPA : FODef (k := 4) (fun _ _ env => (env nLast).val + 1 < (env PA).val) :=
    ((foSucc_def nLast.castSucc (Fin.last 4)).and (FODef.lt (Fin.last 4) PA.castSucc)).ex.ofIff fun _ _ env => ⟨by
      rintro ⟨_, hm, hlt⟩; simp only [snocEnv_finLast, snocEnv_castSucc] at hm hlt; rw [← hm] at hlt; exact hlt,
      fun hlt => ⟨⟨(env nLast).val + 1, Nat.lt_trans hlt (env PA).isLt⟩,
        by simp only [nLast, snocEnv_finLast, snocEnv_castSucc],
        by simp only [PA, snocEnv_finLast, snocEnv_castSucc]; exact hlt⟩⟩
  have hwNext : FODef (k := 4) (fun N w env => ∃ nNext : Fin N, nNext.val = (env nLast).val + 1 ∧ w nNext = false) :=
    ((foSucc_def nLast.castSucc (Fin.last 4)).and (FODef.input (Fin.last 4)).not).ex.ofIff fun _ _ _ => by
      simp only [snocEnv_finLast, snocEnv_castSucc]; exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.1.symm, Bool.eq_false_iff.mpr hx.2⟩,
        fun ⟨x, hx⟩ => ⟨x, hx.1.symm, Bool.eq_false_iff.mp hx.2⟩⟩
  have hAllLow : FODef (k := 4) (fun N w env => ∀ x : Fin N, x.val ≤ (env nLast).val → w x = true) :=
    ((foLe_def (Fin.last 4) nLast.castSucc).imp (FODef.input (Fin.last 4))).all.ofIff
      fun _ _ _ => by simp only [snocEnv_finLast, snocEnv_castSucc]
  have hAllHigh : FODef (k := 4) (fun N w env => ∀ x : Fin N, (env nLast).val < x.val → x.val < (env PA).val →
      w x = false) := (((FODef.lt nLast.castSucc (Fin.last 4)).and (FODef.lt (Fin.last 4) PA.castSucc)).imp
      (FODef.input (Fin.last 4)).not).all.ofIff fun _ _ _ => by
      simp only [snocEnv_finLast, snocEnv_castSucc, Bool.eq_false_iff]; exact forall_congr' fun _ => and_imp
  exact foOi (foGe3_def.and ((foOi (foZero_def W).not Nat.pos_iff_ne_zero.symm).and
    (hKW.and ((foPow2_def W P).and (hPA.and ((FODef.lt nLast P).and (hnPA.and ((FODef.input nLast).and
    (hwNext.and (hAllLow.and hAllHigh)))))))))) ⟨fun ⟨a, b, ⟨c, d⟩, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ =>
        ⟨a, b, ⟨c, d⟩, e⟩⟩
private def vsCtxMk {N : Nat} (a b c d : Fin N) : Fin 4 → Fin N
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
private theorem vsCtx_enc (σ τ) (kArgs) {n} (hn : 2 ≤ n)
    (S : FinStruct σ n) (Aux : FinStruct τ n) (env : Fin kArgs → Fin n) :
    let A := sA σ τ; let W := sW n; let N := stepWordLen σ τ kArgs n; let w := encodeStepWord σ τ kArgs hn S Aux env
    (∃ ctx : Fin 4 → Fin N, VSCtx σ τ kArgs N w (ctx 0) (ctx 1) (ctx 2) (ctx 3)) ∧
    (∀ W' P' PA' nLast' : Fin N, VSCtx σ τ kArgs N w W' P' PA' nLast' →
      W'.val = W ∧ P'.val = 2 ^ W ∧ PA'.val = 2 ^ (A * W) ∧ nLast'.val + 1 = n) := by
  intro A W N w; let K := sK σ τ kArgs
  obtain ⟨_, _, _, hK3, _, _, hW1, hnP, _, hPPA, hPAN, h8N, hKWN⟩ := sLay σ τ kArgs hn
  have hW_lt : W < N := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left W (Nat.lt_of_lt_of_le (by decide) hK3)) hKWN
  have hP_lt : 2 ^ W < N := Nat.lt_trans hPPA hPAN
  have hn_lt : n < N := Nat.lt_trans (Nat.lt_of_le_of_lt hnP hPPA) hPAN; have hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have hNm1_lt : n - 1 < N := Nat.lt_trans (Nat.sub_lt (p2 hn) Nat.one_pos) hn_lt
  dsimp [W] at hnP hPPA hP_lt hPAN hn_lt hNm1_lt; have hLog : Nat.log2 (N - 1) + 1 = K * W := vsLogEq K W N hK3 hW1 rfl
  have hw_t : ∀ x : Fin N, x.val < n → w x = true := fun x hx =>
    (encSW_0 hn S Aux env x (Nat.lt_trans hx (Nat.lt_of_le_of_lt hnP hPPA))).trans (decide_eq_true hx)
  have hw_f : ∀ x : Fin N, n ≤ x.val → x.val < 2 ^ (A * W) → w x = false := fun x hx1 hx2 =>
    (encSW_0 hn S Aux env x hx2).trans (decide_eq_false (Nat.not_lt_of_ge hx1))
  let ctx := vsCtxMk ⟨W, hW_lt⟩ ⟨2 ^ W, hP_lt⟩ ⟨2 ^ (A * W), hPAN⟩ ⟨n - 1, hNm1_lt⟩
  have h3N : n - 1 < n := Nat.sub_lt hn1 Nat.one_pos; have h3P : n - 1 < 2 ^ W := Nat.lt_of_lt_of_le h3N hnP
  have h3PA : n - 1 + 1 < 2 ^ (A * W) := (Nat.sub_add_cancel hn1).symm ▸ Nat.lt_of_le_of_lt hnP hPPA; constructor
  · exact ⟨ctx, ⟨Nat.le_trans (by decide) h8N, hW1, hKWN, hLog.symm, rfl, rfl, h3P, h3PA,
      hw_t (ctx 3) h3N, ⟨⟨n, hn_lt⟩, (Nat.sub_add_cancel hn1).symm, hw_f ⟨n, hn_lt⟩ (Nat.le_refl n)
        (Nat.lt_of_le_of_lt hnP hPPA)⟩, fun x hx => hw_t x (Nat.lt_of_le_of_lt hx h3N),
      fun x hx1 hx2 => hw_f x (Nat.sub_add_cancel hn1 ▸ hx1) hx2⟩⟩
  · rintro W' P' PA' nLast' ⟨_, _, _, hKW', hP', hPA', _, hnPA', hwL, ⟨nNext, hnNext, hwN⟩, _, _⟩
    have hKpos : 0 < K := Nat.lt_of_lt_of_le (by decide) hK3
    have hWeq : W'.val = W := Nat.mul_left_cancel hKpos (hKW'.trans hLog)
    have hPAeq : PA'.val = 2 ^ (A * W) := hPA'.trans (by rw [hWeq])
    have hnL_lt : nLast'.val < 2 ^ (A * W) := hPAeq ▸ Nat.lt_trans (Nat.lt_succ_self _) hnPA'
    have hnN_lt : nNext.val < 2 ^ (A * W) := hPAeq ▸ hnNext ▸ hnPA'
    have h1 := encSW_0 hn S Aux env nLast' hnL_lt; have h2 := encSW_0 hn S Aux env nNext hnN_lt
    dsimp [w] at hwL hwN; rw [h1] at hwL; rw [h2] at hwN
    have hL := of_decide_eq_true hwL; have hN := of_decide_eq_false hwN; have hnEq : nLast'.val + 1 = n := by omega
    exact ⟨hWeq, by rw [hP', hWeq], hPAeq, hnEq⟩
private theorem foLk_FO (σ τ) (kArgs slot ar) {k} (W : Fin k) (args : Fin ar → Fin k) :
    FODef (k := k) (fun N w env => ∃ pos : Fin N, (sK σ τ kArgs - 1) * (env W).val < N ∧
    pos.val = sBS (env W).val (sSD σ τ kArgs ar slot (fun i => (env (args i)).val)) ∧ w pos = true) := by
  let pos : Fin (k + 1) := Fin.last k; refine ((foSSSum σ τ kArgs ar slot W.castSucc (fun i => (args i).castSucc)
    (sK σ τ kArgs) (Nat.le_refl _) pos).and (FODef.input pos)).ex.ofIff fun N w env => ?_
  constructor
  · rintro ⟨pVal, ⟨hKW, hp⟩, hw⟩; simp only [pos, snocEnv_finLast, snocEnv_castSucc] at hKW hp hw
    refine ⟨pVal, hKW, ?_, hw⟩; convert hp.symm using 2
  · rintro ⟨pVal, hKW, hp, hw⟩; refine ⟨pVal, ?_, by simp only [pos, snocEnv_finLast]; exact hw⟩
    simp only [pos, snocEnv_finLast, snocEnv_castSucc]; refine ⟨hKW, ?_⟩; convert hp.symm using 2
private def dtVar {m : Nat} : DynTerm zeroFnSchema 0 m → Fin m
  | .var x => x | .constSym c => Fin.elim0 c | .fnApp f _ => Fin.elim0 f
private theorem dtVar_ev {n m} (hn : 0 < n) (fns : (f : Fin 0) → RelTuple n (zeroFnSchema.arity f) → Fin n)
    (consts : Fin 0 → Fin n) (env : Fin m → Fin n) (t : DynTerm zeroFnSchema 0 m) :
    t.eval hn fns consts env = env (dtVar t) :=
  by cases t with | var _ => rfl | constSym c => exact Fin.elim0 c | fnApp f _ => exact Fin.elim0 f
private def dfStepP (σ τw : RelSchema) (kArgs : Nat) {τ₀ : RelSchema} (mapAux : Fin τ₀.numRels → Nat) :
    {m : Nat} → DynFormula σ τ₀ zeroFnSchema 0 true true m → (N : Nat) → BitWord N → (Fin (4 + m) → Fin N) → Prop
  | _, .boolConst b, _, _, _ => b = true | _, .eq t₁ t₂, _, _, env => env (finR 4 (dtVar t₁)) = env (finR 4 (dtVar t₂))
  | _, .lt _ t₁ t₂, _, _, env => (env (finR 4 (dtVar t₁))).val < (env (finR 4 (dtVar t₂))).val
  | _, .bit _ t₁ t₂, _, _, env => bitPred (env (finR 4 (dtVar t₁))).val (env (finR 4 (dtVar t₂))).val = true
  | _, .inRel r ts, N, w, env => ∃ pos : Fin N, (sK σ τw kArgs - 1) * (env (finL 0)).val < N ∧
      pos.val = sBS (env (finL 0)).val (sSD σ τw kArgs (σ.arity r) (1 + r.val)
        (fun i => (env (finR 4 (dtVar (ts i)))).val)) ∧ w pos = true
  | _, .auxRel j ts, N, w, env => ∃ pos : Fin N, (sK σ τw kArgs - 1) * (env (finL 0)).val < N ∧
      pos.val = sBS (env (finL 0)).val (sSD σ τw kArgs (τ₀.arity j)
        (1 + σ.numRels + mapAux j) (fun i => (env (finR 4 (dtVar (ts i)))).val)) ∧ w pos = true
  | _, .not φ, N, w, env => ¬ dfStepP σ τw kArgs mapAux φ N w env
  | _, .and φ ψ, N, w, env => dfStepP σ τw kArgs mapAux φ N w env ∧ dfStepP σ τw kArgs mapAux ψ N w env
  | _, .or φ ψ, N, w, env => dfStepP σ τw kArgs mapAux φ N w env ∨ dfStepP σ τw kArgs mapAux ψ N w env
  | _, .ex _ φ, N, w, env => ∃ v : Fin N, v.val ≤ (env (finL 3)).val ∧ dfStepP σ τw kArgs mapAux φ N w (snocEnv env v)
  | _, .all _ φ, N, w, env => ∀ v : Fin N, v.val ≤ (env (finL 3)).val → dfStepP σ τw kArgs mapAux φ N w (snocEnv env v)
private theorem sSD_cast {σ τ} (kArgs slot) {m n} (hm : m = n) (f : Fin m → Nat) :
    sSD σ τ kArgs n slot (fun i => f (Fin.cast hm.symm i)) = sSD σ τ kArgs m slot f := by subst hm; rfl
private theorem dfStepP_FO (σ τw) (kArgs) {τ₀} (mapAux : Fin τ₀.numRels → Nat) :
    ∀ {m} (φ : DynFormula σ τ₀ zeroFnSchema 0 true true m), FODef (k := 4 + m) (dfStepP σ τw kArgs mapAux φ)
  | _, .boolConst true => foOi FODef.true ⟨fun _ => rfl, fun _ => trivial⟩
  | _, .boolConst false => foOi FODef.false (by simp [dfStepP])
  | _, .eq t₁ t₂ => FODef.eq (finR 4 (dtVar t₁)) (finR 4 (dtVar t₂))
  | _, .lt _ t₁ t₂ => FODef.lt (finR 4 (dtVar t₁)) (finR 4 (dtVar t₂))
  | _, .bit _ t₁ t₂ => FODef.bit (finR 4 (dtVar t₁)) (finR 4 (dtVar t₂))
  | _, .inRel r ts => foLk_FO σ τw kArgs (1 + r.val) (σ.arity r) (finL 0) fun i => finR 4 (dtVar (ts i))
  | _, .auxRel j ts => foLk_FO σ τw kArgs (1 + σ.numRels + mapAux j) (τ₀.arity j)
      (finL 0) fun i => finR 4 (dtVar (ts i))
  | _, .not φ => (dfStepP_FO σ τw kArgs mapAux φ).not
  | _, .and φ ψ => (dfStepP_FO σ τw kArgs mapAux φ).and (dfStepP_FO σ τw kArgs mapAux ψ)
  | _, .or φ ψ => (dfStepP_FO σ τw kArgs mapAux φ).or (dfStepP_FO σ τw kArgs mapAux ψ)
  | m, .ex _ φ => ((foLe_def (Fin.last (4 + m)) (finL 3 : Fin (4 + m)).castSucc).and
      (dfStepP_FO σ τw kArgs mapAux φ)).ex.ofIff fun _ _ _ => by simp only [dfStepP, snocEnv_finLast, snocEnv_castSucc]
  | m, .all _ φ => ((foLe_def (Fin.last (4 + m)) (finL 3 : Fin (4 + m)).castSucc).imp
      (dfStepP_FO σ τw kArgs mapAux φ)).all.ofIff fun _ _ _ => by simp only [dfStepP, snocEnv_finLast, snocEnv_castSucc]
private theorem lkPos_iff {N posVal} {w : BitWord N} (B : Prop) (hB : B)
    (hPosLt : posVal < N) {res : Bool} (hEnc : w ⟨posVal, hPosLt⟩ = res) :
    (∃ pos : Fin N, B ∧ pos.val = posVal ∧ w pos = true) ↔ res = true :=
  ⟨fun ⟨pos, _, hpos, hw⟩ => by rwa [show pos = ⟨posVal, hPosLt⟩ from Fin.ext hpos, hEnc] at hw,
   fun hr => ⟨⟨posVal, hPosLt⟩, hB, rfl, hEnc.trans hr⟩⟩
private theorem dfsp_snoc {N n m} (hnN : n < N) (ctx : Fin 4 → Fin N) (env : Fin m → Fin n) (u : Fin n) :
    snocEnv (appendEnv ctx fun i => (⟨(env i).val, Nat.lt_trans (env i).isLt hnN⟩ : Fin N))
    ⟨u.val, Nat.lt_trans u.isLt hnN⟩ =
    appendEnv ctx (fun i => ⟨(snocEnv env u i).val, Nat.lt_trans (snocEnv env u i).isLt hnN⟩) :=
            by rw [snocEnv_appendEnv]; congr 1; funext i; unfold snocEnv; split <;> rfl
private theorem stepWordLen_gt_n {σ τ} {kArgs n} (hn : 2 ≤ n) : n < stepWordLen σ τ kArgs n :=
  have hB := sLay σ τ kArgs hn
  Nat.lt_trans (Nat.lt_of_le_of_lt hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1) hB.2.2.2.2.2.2.2.2.2.2.1
private theorem dfStepP_ev_q {n N m} (isAll : Bool) (hnN : n < N) (hnLast) (hnl : hnLast + 1 = n)
    (P : (Fin (4 + (m + 1)) → Fin N) → Prop) (Q : (Fin (m + 1) → Fin n) → Bool) (ctx : Fin 4 → Fin N)
    (hCtx3 : (ctx 3).val = hnLast) (hP : ∀ (u : Fin n) (env : Fin m → Fin n),
      P (appendEnv ctx (fun i => ⟨(snocEnv env u i).val, Nat.lt_trans (snocEnv env u i).isLt hnN⟩)) ↔
      Q (snocEnv env u) = true) (env : Fin m → Fin n) : (if isAll then (∀ v : Fin N, v.val ≤ (ctx 3).val →
        P (snocEnv (appendEnv ctx fun i => ⟨(env i).val, Nat.lt_trans (env i).isLt hnN⟩) v)) ↔
      finAllBool (fun u : Fin n => Q (snocEnv env u)) = true
    else (∃ v : Fin N, v.val ≤ (ctx 3).val ∧
        P (snocEnv (appendEnv ctx fun i => ⟨(env i).val, Nat.lt_trans (env i).isLt hnN⟩) v)) ↔
      finAnyBool (fun u : Fin n => Q (snocEnv env u)) = true) := by
  cases isAll
  · simp only [Bool.false_eq_true, ↓reduceIte, finAnyBool_iff]; constructor
    · rintro ⟨v, hv, hp⟩; have hvn : v.val < n := hnl ▸ Nat.lt_succ_of_le (hCtx3 ▸ hv)
      exact ⟨⟨v.val, hvn⟩, (hP ⟨v.val, hvn⟩ env).mp (by rwa [← dfsp_snoc hnN ctx env ⟨v.val, hvn⟩])⟩
    · intro ⟨u, hu⟩; exact ⟨⟨u.val, Nat.lt_trans u.isLt hnN⟩, hCtx3.symm ▸ Nat.le_of_lt_succ (hnl.symm ▸ u.isLt),
        by rw [dfsp_snoc hnN ctx env u]; exact (hP u env).mpr hu⟩
  · simp only [↓reduceIte, finAllBool_iff]; constructor
    · intro hall u; refine (hP u env).mp ?_
      rw [← dfsp_snoc hnN ctx env u]; exact hall ⟨u.val, Nat.lt_trans u.isLt hnN⟩
        (hCtx3.symm ▸ Nat.le_of_lt_succ (hnl.symm ▸ u.isLt))
    · intro hall v hv; have hvn : v.val < n := hnl ▸ Nat.lt_succ_of_le (hCtx3 ▸ hv)
      have h1 := (hP ⟨v.val, hvn⟩ env).mpr (hall ⟨v.val, hvn⟩); rwa [← dfsp_snoc hnN ctx env ⟨v.val, hvn⟩] at h1
private theorem dfStepP_ev {σ τ₀ τw} {kArgs n} (hn : 2 ≤ n)
    (mapAux : Fin τ₀.numRels → Fin τw.numRels) (hMapAr : ∀ j : Fin τ₀.numRels, τw.arity (mapAux j) = τ₀.arity j)
    (S : FinStruct σ n) (Aux₀ : FinStruct τ₀ n) (AuxW : FinStruct τw n)
    (hAuxEq : ∀ j xs, Aux₀.rel j xs = AuxW.rel (mapAux j) (fun t => xs (Fin.cast (hMapAr j) t)))
    (ew : Fin kArgs → Fin n) (ctx : Fin 4 → Fin (stepWordLen σ τw kArgs n))
    (hCtx : VSCtx σ τw kArgs (stepWordLen σ τw kArgs n)
    (encodeStepWord σ τw kArgs hn S AuxW ew) (ctx 0) (ctx 1) (ctx 2) (ctx 3)) :
    ∀ {m} (φ : DynFormula σ τ₀ zeroFnSchema 0 true true m) (env : Fin m → Fin n),
    dfStepP σ τw kArgs (fun j => (mapAux j).val) φ (stepWordLen σ τw kArgs n) (encodeStepWord σ τw kArgs hn S AuxW ew)
    (appendEnv ctx (fun i => ⟨(env i).val, Nat.lt_trans (env i).isLt (stepWordLen_gt_n hn)⟩)) ↔
    φ.eval (by omega) S ⟨Aux₀, zFn⟩ (constVal n (by omega)) env = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hKWN⟩ := sLay σ τw kArgs hn
  have hUniq := (vsCtx_enc σ τw kArgs hn S AuxW ew).2 (ctx 0) (ctx 1) (ctx 2) (ctx 3) hCtx
  have hW : (ctx 0).val = sW n := hUniq.1
  have hnLast := hUniq.2.2.2; have hn_lt_N : n < stepWordLen σ τw kArgs n := stepWordLen_gt_n hn
  have hKW1 : (sK σ τw kArgs - 1) * sW n < stepWordLen σ τw kArgs n :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)) hKWN
  intro m φ; induction φ with
  | boolConst b => intro _; cases b <;> simp [dfStepP, DynFormula.eval]
  | eq _ _ => intro _; simp [dfStepP, DynFormula.eval, dtVar_ev, Fin.ext_iff]
  | lt _ _ _ | bit _ _ _ => intro _; simp [dfStepP, DynFormula.eval, dtVar_ev]
  | inRel r ts =>
      intro env; unfold dfStepP DynFormula.eval; let xs : RelTuple n (σ.arity r) := fun i => env (dtVar (ts i))
      obtain ⟨hPos, hEnc⟩ := encSW_in hn S AuxW ew r xs
      rw [show (fun i => (ts i).eval (by omega) (fun f => Fin.elim0 f) (constVal n (by omega)) env) = xs from
      funext fun i => dtVar_ev _ _ _ env (ts i)]; simp only [appendEnv_finL, appendEnv_finR]; rw [hW]
      exact lkPos_iff _ hKW1 hPos hEnc
  | auxRel j ts =>
      intro env; unfold dfStepP DynFormula.eval; let xs : RelTuple n (τ₀.arity j) := fun i => env (dtVar (ts i))
      obtain ⟨hPos, hEnc⟩ := encSW_aux hn S AuxW ew (mapAux j) fun t => xs (Fin.cast (hMapAr j) t)
      have hEvalEq : ({ rels := Aux₀, fns := fun f => Fin.elim0 f } : DynConfig τ₀ zeroFnSchema n).rels.rel j
          (fun i => (ts i).eval (by omega) (fun f => Fin.elim0 f) (constVal n (by omega)) env) = Aux₀.rel j xs :=
              by dsimp; rw [show (fun i => (ts i).eval _ _ _ env) = xs from funext fun i => dtVar_ev _ _ _ env (ts i)]
      rw [hEvalEq, hAuxEq j xs]; simp only [appendEnv_finL, appendEnv_finR]; rw [hW]
      rw [← sSD_cast (σ := σ) (τ := τw) kArgs _ (hMapAr j).symm fun i => (xs i).val]; exact lkPos_iff _ hKW1 hPos hEnc
  | not _ ih => intro env; unfold dfStepP DynFormula.eval; rw [ih env, Bool.not_eq_true', Bool.eq_false_iff]
  | and _ _ ih₁ ih₂ => intro env; unfold dfStepP DynFormula.eval; rw [Bool.and_eq_true, ih₁ env, ih₂ env]
  | or _ _ ih₁ ih₂ => intro env; unfold dfStepP DynFormula.eval; rw [Bool.or_eq_true, ih₁ env, ih₂ env]
  | ex _ φ ih =>
      intro env; unfold dfStepP DynFormula.eval; simp only [appendEnv_finL]
      exact dfStepP_ev_q false hn_lt_N (ctx 3).val hnLast
        (dfStepP σ τw kArgs (fun j => (mapAux j).val) φ (stepWordLen σ τw kArgs n)
          (encodeStepWord σ τw kArgs hn S AuxW ew))
        (fun e' => φ.eval (p2 hn) S ⟨Aux₀, zFn⟩ (constVal n (p2 hn)) e') ctx rfl (fun u e => ih (snocEnv e u)) env
  | all _ φ ih =>
      intro env; unfold dfStepP DynFormula.eval; simp only [appendEnv_finL]
      exact dfStepP_ev_q true hn_lt_N (ctx 3).val hnLast
        (dfStepP σ τw kArgs (fun j => (mapAux j).val) φ (stepWordLen σ τw kArgs n)
          (encodeStepWord σ τw kArgs hn S AuxW ew))
        (fun e' => φ.eval (p2 hn) S ⟨Aux₀, zFn⟩ (constVal n (p2 hn)) e') ctx rfl (fun u e => ih (snocEnv e u)) env
private theorem dynF_ac0 {σ τ₀ τw} (kArgs) (mapAux : Fin τ₀.numRels → Fin τw.numRels)
    (hMapAr : ∀ j : Fin τ₀.numRels, τw.arity (mapAux j) = τ₀.arity j) {m} (hm : m ≤ kArgs)
    (φ : DynFormula σ τ₀ zeroFnSchema 0 true true m) :
    ∃ L : WordLang, InDlogtimeAC0 L ∧ ∀ {n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux₀ : FinStruct τ₀ n)
    (AuxW : FinStruct τw n)
    (_hAuxEq : ∀ j xs, Aux₀.rel j xs = AuxW.rel (mapAux j) (fun t => xs (Fin.cast (hMapAr j) t))) (xs : RelTuple n m),
    L (stepWordLen σ τw kArgs n) (encodeStepWord σ τw kArgs hn S AuxW (padStepArgs kArgs hn xs)) = φ.eval (by omega) S
    ⟨Aux₀, zFn⟩ (constVal n (by omega)) xs := by
  have hSent := (FODef.exTuple (k := 0) (m := 4) ((vsCtx_FO σ τw kArgs).and (FODef.exTuple (m := m)
    ((FODef.finAll (m := m) _ fun t => (foLe_def (k := 4 + m) (finR 4 t) (finL 3)).and
      (foLk_FO σ τw kArgs (1 + σ.numRels + τw.numRels + t.val) 1 (finL 0) fun _ => finR 4 t)).and
      (dfStepP_FO σ τw kArgs (fun j => (mapAux j).val) φ))))).ofIff fun _ _ e => by
          rw [show appendEnv e = fun x : Fin 4 → Fin _ => x from funext fun _ => funext fun _ => by simp [appendEnv]]
  rcases hSent with ⟨foSent, hFO⟩; let L : WordLang := fun N w => evalFO w (emptyEnv N) foSent
  refine ⟨L, (bis90_dlogtimeAC0_iff_foBit L).mpr ⟨foSent, fun _ _ _ => rfl⟩, fun {n} hn S Aux₀ AuxW hAuxEq xs => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hnP, _, hPPA, hPAN, _, hKWN⟩ := sLay σ τw kArgs hn
  have hUniq := vsCtx_enc σ τw kArgs hn S AuxW (padStepArgs kArgs hn xs)
  have hnN : n < stepWordLen σ τw kArgs n := Nat.lt_trans (Nat.lt_of_le_of_lt hnP hPPA) hPAN
  rw [Bool.eq_iff_iff]; change evalFO _ (emptyEnv _) foSent = true ↔ _; rw [hFO]; constructor
  · rintro ⟨ctx, hCtx, args, hArgs, hProp⟩; have hV := hUniq.2 (ctx 0) (ctx 1) (ctx 2) (ctx 3) hCtx
    rw [show args = fun t => ⟨(xs t).val, Nat.lt_trans (xs t).isLt hnN⟩ from funext fun t => by
      obtain ⟨hLe, pos, _, hPos, hw⟩ := hArgs t; obtain ⟨hPL, hEA⟩ := encSW_arg hn S AuxW (padStepArgs kArgs hn xs)
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩
        ⟨(args t).val,
            by simp only [appendEnv_finL, appendEnv_finR] at hLe; have : (ctx 3).val + 1 = n := hV.2.2.2; omega⟩
      simp only [appendEnv_finL, appendEnv_finR] at hPos; rw [show (ctx 0).val = sW n from hV.1] at hPos
      rw [show pos = ⟨_, hPL⟩ from Fin.ext hPos, hEA, decide_eq_true_eq] at hw
      exact Fin.ext (by simpa [padStepArgs, t.isLt] using congrArg Fin.val hw)] at hProp
    exact (dfStepP_ev hn mapAux hMapAr S Aux₀ AuxW hAuxEq _ ctx hCtx φ xs).mp hProp
  · intro hEv; obtain ⟨ctx, hCtx⟩ := hUniq.1; have hV := hUniq.2 (ctx 0) (ctx 1) (ctx 2) (ctx 3) hCtx
    refine ⟨ctx, hCtx, fun t => ⟨(xs t).val, Nat.lt_trans (xs t).isLt hnN⟩, fun t => ?_,
      (dfStepP_ev hn mapAux hMapAr S Aux₀ AuxW hAuxEq _ ctx hCtx φ xs).mpr hEv⟩
    obtain ⟨hPL, hEA⟩ := encSW_arg hn S AuxW (padStepArgs kArgs hn xs) ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩ (xs t)
    simp only [padStepArgs, t.isLt, ↓reduceDIte, decide_true] at hEA; simp only [appendEnv_finL, appendEnv_finR]
    have : (ctx 3).val + 1 = n := hV.2.2.2; have := (xs t).isLt; rw [show (ctx 0).val = sW n from hV.1]
    exact ⟨by omega, ⟨_, hPL⟩, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hKWN, rfl, hEA⟩
/-- **Forward Inclusion (`DynFO ⊆ DynAC⁰`):** Every `InDynFO` problem lies in `InDynAC0`. -/
theorem dynFO_subset_dynAC0 {σ : RelSchema} {qArity : Nat} {prob : DynProblem σ qArity}
    (h : InDynFO prob) : InDynAC0 prob := by
  classical
  rcases h with ⟨⟨τP, fnσP, nCP, initRelP, initFnP, updRelP, updFnP, queryP⟩, hfn0, hnc0, hM⟩
  dsimp only at hfn0 hnc0; subst hfn0 hnc0; let kMax := stepKMax σ τP qArity
  let initC j := dynF_ac0 (τ₀ := zeroRelSchema) (τw := τP) kMax Fin.elim0 (fun j => Fin.elim0 j)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.add_le_add_right (arity_le_maxRelArity τP j) _)
      (Nat.le_max_right _ _))) (initRelP j)
  let updC op r j := dynF_ac0 (τ₀ := τP) (τw := τP) kMax id (fun _ => rfl)
    (Nat.le_trans (Nat.add_le_add (arity_le_maxRelArity τP j) (arity_le_maxRelArity σ r)) (Nat.le_max_right _ _))
      (updRelP op r j)
  let queryC := dynF_ac0 (τ₀ := τP) (τw := τP) kMax id (fun _ => rfl) (Nat.le_max_left _ _) queryP
  let P_ac0 : DynAC0Program σ qArity := ⟨τP, fun j => (initC j).choose, fun j => (initC j).choose_spec.1,
    fun op r j => (updC op r j).choose, fun op r j => (updC op r j).choose_spec.1, queryC.choose, queryC.choose_spec.1⟩
  let P0 : DynProgram σ qArity true true := ⟨τP, zeroFnSchema, 0, initRelP, initFnP, updRelP, updFnP, queryP⟩
  refine ⟨P_ac0, fun n hn tr htr q => ?_⟩
  have hAuxMk : ∀ Aux : DynConfig τP zeroFnSchema n, Aux = ⟨Aux.rels, zFn⟩ := fun A => by
    cases A; congr; funext f; exact Fin.elim0 f
  have hInv : (P_ac0.runTrace hn tr).1 = (P0.runTrace (by omega) tr).1
    ∧ (P_ac0.runTrace hn tr).2 = (P0.runTrace (by omega) tr).2.rels := by
    clear htr; induction tr using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, ?_⟩; ext j xs; dsimp only [DynAC0Program.runTrace, List.foldl_nil, DynAC0Program.initConfig,
          DynProgram.runTrace, DynProgram.initConfig, P_ac0, P0]
        simpa [constVal0_eq] using (initC j).choose_spec.2 hn
          (emptyStruct σ n) (emptyStruct zeroRelSchema n) (emptyStruct τP n) (fun j => Fin.elim0 j) xs
    | append_singleton tr u ih =>
        obtain ⟨hS, hA⟩ := ih; let rt := P0.runTrace (p2 hn) tr
        rw [show P_ac0.runTrace hn (tr ++ [u]) = let st := P_ac0.runTrace hn tr; (applyUpdate st.1 u,
          P_ac0.stepConfig hn st.1 st.2 u)
            by simp [DynAC0Program.runTrace, List.foldl_append], DynProgram.runTrace_snoc]
        refine ⟨by dsimp; rw [hS], ?_⟩; ext j xs; change (P_ac0.stepConfig hn _ _ u).rel j xs =
          (P0.stepConfig (p2 hn) _ _ u).rels.rel j xs
        dsimp only [DynAC0Program.stepConfig, DynProgram.stepConfig]; rw [hS, hA]; dsimp only [P_ac0, P0]
        have hSp := (updC u.op u.relIdx j).choose_spec.2 hn rt.1 rt.2.rels rt.2.rels
          (fun _ _ => rfl) (appendEnv xs u.args)
        rw [hAuxMk rt.2] at *; simpa [constVal0_eq, P0, rt] using hSp
  dsimp only [DynAC0Program.evalAt, P_ac0]; rw [hInv.1, hInv.2]; let rt := P0.runTrace (p2 hn) tr
  have hQ := queryC.choose_spec.2 hn rt.1 rt.2.rels rt.2.rels (fun _ _ => rfl) q
  rw [← hAuxMk rt.2] at hQ; exact hQ.trans (hM n hn tr htr q)
/-! ### Reverse Compiler: `DynAC⁰ ⊆ DynFO` (`dynAC0_subset_dynFO`) & `DynFO = DynAC⁰` -/
/-- Predicate definable by a relational `DynFO` formula over `(S, Aux)`. -/
def DynFODef {σ τ : RelSchema} {k : Nat}
    (P : (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin k → Fin n) → Prop) : Prop :=
  ∃ φ : DynFormula σ τ zeroFnSchema 0 true true k,
    ∀ (n : Nat) (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : DynConfig τ zeroFnSchema n) (env : Fin k → Fin n),
      φ.eval (by omega) S Aux (constVal n (by omega)) env = true ↔ P n hn S Aux.rels env
namespace DynFODef
/-- Transport `DynFODef` across pointwise equivalence. -/
theorem ofIff {σ τ : RelSchema} {k : Nat} {P Q : _} (h : DynFODef (σ := σ) (τ := τ) (k := k) P)
    (hiff : ∀ n hn S Aux env, P n hn S Aux env ↔ Q n hn S Aux env) : DynFODef Q :=
  let ⟨φ, hφ⟩ := h; ⟨φ, fun n hn S Aux env => (hφ n hn S Aux env).trans (hiff n hn S Aux.rels env)⟩
private theorem oi {σ τ : RelSchema} {k : Nat} {P Q} (h : DynFODef (σ := σ) (τ := τ) (k := k) P)
    (e : ∀ {n hn S Aux env}, P n hn S Aux env ↔ Q n hn S Aux env) : DynFODef Q := h.ofIff fun _ _ _ _ _ => e
/-- Reindex free variables of a `DynFODef` predicate. -/
theorem comp {σ τ : RelSchema} {k k' : Nat} {P : _} (h : DynFODef (σ := σ) (τ := τ) (k := k) P) (ρ : Fin k → Fin k') :
    DynFODef (fun n hn S Aux env => P n hn S Aux (fun i => env (ρ i))) :=
  let ⟨φ, hφ⟩ := h; ⟨φ.rename ρ, fun n hn S Aux env => by rw [DynFormula.eval_rename]; exact hφ n hn S Aux _⟩
/-- Embed an `FOArithDef` predicate into `DynFODef`. -/
theorem ofFOArith {σ τ : RelSchema} {k : Nat} {P : (n : Nat) → (Fin k → Fin n) → Prop} (h : FOArithDef P) :
    DynFODef (σ := σ) (τ := τ) (fun n _ _ _ env => P n env) :=
  let ⟨φ, hφ⟩ := h; ⟨embFO φ, fun n _ S Aux env => by rw [evEmbFO]; exact hφ n (fun _ => false) env⟩
/-- Constant true predicate in `DynFODef`. -/
theorem true {σ τ : RelSchema} {k : Nat} : DynFODef (σ := σ) (τ := τ) (k := k) (fun _ _ _ _ _ => True) :=
  ⟨.boolConst Bool.true, fun _ _ _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩⟩
/-- Constant false predicate in `DynFODef`. -/
theorem false {σ τ : RelSchema} {k : Nat} : DynFODef (σ := σ) (τ := τ) (k := k) (fun _ _ _ _ _ => False) :=
  ⟨.boolConst Bool.false, fun _ _ _ _ _ => ⟨fun h => Bool.false_ne_true h, fun h => h.elim⟩⟩
/-- Equality atom in `DynFODef`. -/
theorem eq {σ τ : RelSchema} {k : Nat} (x y : Fin k) : DynFODef (σ := σ) (τ := τ) (fun _ _ _ _ env => env x = env y) :=
  ⟨.eq (.var x) (.var y), fun _ _ _ _ _ => Iff.of_eq decide_eq_true_eq⟩
/-- Strict order `<` atom in `DynFODef`. -/
theorem lt {σ τ : RelSchema} {k : Nat} (x y : Fin k) : DynFODef (σ := σ) (τ := τ)
    (fun _ _ _ _ env => (env x).val < (env y).val) :=
  ⟨.lt rfl (.var x) (.var y), fun _ _ _ _ _ => Iff.of_eq decide_eq_true_eq⟩
/-- Binary `bitPred` atom in `DynFODef`. -/
theorem bit {σ τ : RelSchema} {k : Nat} (x y : Fin k) : DynFODef (σ := σ) (τ := τ)
    (fun _ _ _ _ env => bitPred (env x).val (env y).val = Bool.true) :=
  ⟨.bit rfl (.var x) (.var y), fun _ _ _ _ _ => Iff.rfl⟩
/-- Input-structure relation atom in `DynFODef`. -/
theorem inRel {σ τ : RelSchema} {k : Nat} (r : Fin σ.numRels) (vs : Fin (σ.arity r) → Fin k) :
    DynFODef (σ := σ) (τ := τ) (fun _ _ S _ env => S.rel r (fun i => env (vs i)) = Bool.true) :=
  ⟨.inRel r (fun i => .var (vs i)), fun _ _ _ _ _ => Iff.rfl⟩
/-- Auxiliary-structure relation atom in `DynFODef`. -/
theorem auxRel {σ τ : RelSchema} {k : Nat} (j : Fin τ.numRels) (vs : Fin (τ.arity j) → Fin k) :
    DynFODef (σ := σ) (τ := τ) (fun _ _ _ Aux env => Aux.rel j (fun i => env (vs i)) = Bool.true) :=
  ⟨.auxRel j (fun i => .var (vs i)), fun _ _ _ _ _ => Iff.rfl⟩
/-- Negation closure of `DynFODef`. -/
theorem not {σ τ : RelSchema} {k : Nat} {P : _} (h : DynFODef (σ := σ) (τ := τ) (k := k) P) :
    DynFODef (fun n hn S Aux env => ¬ P n hn S Aux env) := let ⟨φ, hφ⟩ := h;
        ⟨.not φ, fun n hn S Aux env =>
            by simp only [DynFormula.eval, Bool.not_eq_true']; rw [← Bool.not_eq_true];
               exact not_congr (hφ n hn S Aux env)⟩
/-- Conjunction closure of `DynFODef`. -/
theorem and {σ τ : RelSchema} {k : Nat} {P Q : _} (h1 : DynFODef (σ := σ) (τ := τ) (k := k) P) (h2 : DynFODef Q) :
    DynFODef (fun n hn S Aux env => P n hn S Aux env ∧ Q n hn S Aux env) := let ⟨φ, hφ⟩ := h1; let ⟨ψ, hψ⟩ := h2
  ⟨.and φ ψ, fun n hn S Aux env => by simp [DynFormula.eval]; exact and_congr (hφ n hn S Aux env) (hψ n hn S Aux env)⟩
/-- Disjunction closure of `DynFODef`. -/
theorem or {σ τ : RelSchema} {k : Nat} {P Q : _} (h1 : DynFODef (σ := σ) (τ := τ) (k := k) P) (h2 : DynFODef Q) :
    DynFODef (fun n hn S Aux env => P n hn S Aux env ∨ Q n hn S Aux env) := let ⟨φ, hφ⟩ := h1; let ⟨ψ, hψ⟩ := h2
  ⟨.or φ ψ, fun n hn S Aux env => by simp [DynFormula.eval]; exact or_congr (hφ n hn S Aux env) (hψ n hn S Aux env)⟩
/-- Implication closure of `DynFODef`. -/
theorem imp {σ τ : RelSchema} {k : Nat} {P Q : _} (h1 : DynFODef (σ := σ) (τ := τ) (k := k) P) (h2 : DynFODef Q) :
    DynFODef (fun n hn S Aux env => P n hn S Aux env → Q n hn S Aux env) :=
  oi (h1.not.or h2) imp_iff_not_or.symm
/-- Equivalence closure of `DynFODef`. -/
theorem iff {σ τ : RelSchema} {k : Nat} {P Q : _} (h1 : DynFODef (σ := σ) (τ := τ) (k := k) P) (h2 : DynFODef Q) :
    DynFODef (fun n hn S Aux env => P n hn S Aux env ↔ Q n hn S Aux env) :=
  oi ((h1.imp h2).and (h2.imp h1)) iff_iff_implies_and_implies.symm
/-- Existential quantification closure of `DynFODef`. -/
theorem ex {σ τ : RelSchema} {k : Nat} {P : _} (h : DynFODef (σ := σ) (τ := τ) (k := k + 1) P) :
    DynFODef (fun n hn S Aux env => ∃ v : Fin n, P n hn S Aux (snocEnv env v)) := let ⟨φ, hφ⟩ := h
  ⟨.ex rfl φ, fun n hn S Aux env =>
      by simp [DynFormula.eval, finAnyBool_iff]; exact exists_congr fun v => hφ n hn S Aux _⟩
/-- Universal quantification closure of `DynFODef`. -/
theorem all {σ τ : RelSchema} {k : Nat} {P : _} (h : DynFODef (σ := σ) (τ := τ) (k := k + 1) P) :
    DynFODef (fun n hn S Aux env => ∀ v : Fin n, P n hn S Aux (snocEnv env v)) := let ⟨φ, hφ⟩ := h
  ⟨.all rfl φ, fun n hn S Aux env =>
      by simp [DynFormula.eval, finAllBool_iff]; exact forall_congr' fun v => hφ n hn S Aux _⟩
/-- Bounded universal conjunction over `i : Fin m` in `DynFODef`. -/
theorem finAll {σ τ : RelSchema} {k m : Nat}
    (Ps : Fin m → (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin k → Fin n) → Prop)
    (hs : ∀ i : Fin m, DynFODef (Ps i)) : DynFODef (fun n hn S Aux env => ∀ i : Fin m, Ps i n hn S Aux env) := by
  induction m with
  | zero => exact oi true ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩ | succ m ih =>
      refine ((ih (fun i => Ps i.castSucc) (fun i => hs i.castSucc)).and (hs (Fin.last m))).ofIff
        fun _ _ _ _ _ => ⟨fun ⟨h1,
            h2⟩ i => by cases i using Fin.lastCases with | last => exact h2 | cast j => exact h1 j,
          fun h => ⟨fun i => h i.castSucc, h (Fin.last m)⟩⟩
/-- Bounded existential disjunction over `i : Fin m` in `DynFODef`. -/
theorem finAny {σ τ : RelSchema} {k m : Nat}
    (Ps : Fin m → (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin k → Fin n) → Prop)
    (hs : ∀ i : Fin m, DynFODef (Ps i)) : DynFODef (fun n hn S Aux env => ∃ i : Fin m, Ps i n hn S Aux env) := by
  induction m with
  | zero => exact oi false ⟨False.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩ | succ m ih =>
      refine ((ih (fun i => Ps i.castSucc) (fun i => hs i.castSucc)).or (hs (Fin.last m))).ofIff
        fun _ _ _ _ _ => ⟨by rintro (⟨i, hi⟩ | hm); exact ⟨i.castSucc, hi⟩; exact ⟨Fin.last m, hm⟩,
          fun ⟨i, hi⟩ => by cases i using Fin.lastCases with | last => exact Or.inr hi | cast j => exact Or.inl ⟨j, hi⟩⟩
/-- Existential block quantifier over `Fin m → Fin n` tuples in `DynFODef`. -/
theorem exTuple {σ τ : RelSchema} {k : Nat} : ∀ {m : Nat}
    {P : (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin (k + m) → Fin n) → Prop},
    DynFODef P → DynFODef (fun n hn S Aux env => ∃ xs : Fin m → Fin n, P n hn S Aux (appendEnv env xs))
  | 0, _, h => h.ofIff fun _ _ _ _ env => by
      have hZ : appendEnv env Fin.elim0 = env := funext fun i => by simp [appendEnv]
      exact ⟨fun hp => ⟨Fin.elim0, by rwa [hZ]⟩, fun ⟨xs,
          hp⟩ => by rw [show xs = Fin.elim0 from funext fun i => Fin.elim0 i, hZ] at hp; exact hp⟩
  | m + 1, _, h => (exTuple (m := m) h.ex).ofIff fun _ _ _ _ env =>
      ⟨fun ⟨xs, v, hp⟩ => ⟨snocEnv xs v, by simpa [snocEnv_appendEnv] using hp⟩,
       fun ⟨xs, hp⟩ => ⟨fun i => xs i.castSucc, xs (Fin.last m), by rwa [show snocEnv (appendEnv env fun i =>
           xs i.castSucc) (xs (Fin.last m)) = appendEnv env xs
               by rw [snocEnv_appendEnv]; congr 1; funext i; cases i using Fin.lastCases <;> simp [snocEnv]]⟩⟩
/-- Universal block quantifier over `Fin m → Fin n` tuples in `DynFODef`. -/
theorem allTuple {σ τ : RelSchema} {k m : Nat}
    {P : (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin (k + m) → Fin n) → Prop} (h : DynFODef P) :
    DynFODef (fun n hn S Aux env => ∀ xs : Fin m → Fin n, P n hn S Aux (appendEnv env xs)) :=
  oi (exTuple h.not).not not_exists_not
end DynFODef
private theorem dfOi {σ τ : RelSchema} {k : Nat} {P Q} (h : DynFODef (σ := σ) (τ := τ) (k := k) P)
    (e : ∀ {n hn S Aux env}, P n hn S Aux env ↔ Q n hn S Aux env) : DynFODef Q := h.ofIff fun _ _ _ _ _ => e
private abbrev DF (σ τ : RelSchema) (k) := @DynFODef σ τ k
private def srLo {K : Nat} (m : Fin K) : Fin (2 * K) := ⟨2 * m.val, by omega⟩
private def srHi {K : Nat} (m : Fin K) : Fin (2 * K) := ⟨2 * m.val + 1, by omega⟩
private def srDV (K l : Nat) (rep : Fin (2 * K) → Nat) (m : Fin K) : Nat := rep (srLo m) + 2 ^ l * rep (srHi m)
private def srPos (K l : Nat) (rep : Fin (2 * K) → Nat) : Nat := sBS (l + 1) (srDV K l rep)
private def srVR (K n : Nat) (rep : Fin (2 * K) → Fin n) : Prop := let l := lg2 n
  ∀ m : Fin K, (rep (srLo m)).val < 2 ^ l ∧ (rep (srHi m)).val ≤ 1
private theorem srDV_lt {K n} (rep : Fin (2 * K) → Fin n) (hV : srVR K n rep) (m : Fin K) :
    srDV K (lg2 n) (fun i => (rep i).val) m < 2 ^ (lg2 n + 1) := by
  have ⟨hlo, hhi⟩ := hV m; unfold srDV; dsimp; rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlo _)
    (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (2 ^ lg2 n) hhi) _)
private theorem srPos_lt {K n} (rep : Fin (2 * K) → Fin n) (hV : srVR K n rep) :
    srPos K (lg2 n) (fun i => (rep i).val) < 2 ^ (K * (lg2 n + 1)) := sBS_lt _ _ (srDV_lt rep hV)
private def srOfP (K : Nat) {n : Nat} (hn : 2 ≤ n) (pos : Nat) : Fin (2 * K) → Fin n := let l := lg2 n; let W := l + 1
  fun idx => let d := wDig W pos (idx.val / 2)
    if idx.val % 2 = 0 then ⟨d % 2 ^ l, Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos l)) (log2_pred_bounds hn).1⟩
    else ⟨d / 2 ^ l, by
      have hlt : d < 2 ^ (l + 1) := wDig_lt W pos (idx.val / 2)
      rw [Nat.pow_succ] at hlt; have : d / 2 ^ l < 2 := Nat.div_lt_of_lt_mul hlt; omega⟩
private theorem srOfP_lo {K n} (hn : 2 ≤ n) (pos) (m : Fin K) : (srOfP K hn pos (srLo m)).val =
    wDig (lg2 n + 1) pos m.val % 2 ^ lg2 n := by
  have hMod : (srLo m).val % 2 = 0 := by dsimp [srLo]; omega
  unfold srOfP; simp only [hMod, ↓reduceIte]; rw [show (srLo m).val / 2 = m.val by dsimp [srLo]; omega]
private theorem srOfP_hi {K n} (hn : 2 ≤ n) (pos) (m : Fin K) :
    (srOfP K hn pos (srHi m)).val = wDig (lg2 n + 1) pos m.val / 2 ^ lg2 n := by
  have hNe : (srHi m).val % 2 ≠ 0 := by dsimp [srHi]; omega
  unfold srOfP; simp only [hNe, ↓reduceIte]; rw [show (srHi m).val / 2 = m.val by dsimp [srHi]; omega]
private theorem srOfPV (K) {n} (hn : 2 ≤ n) (pos) : srVR K n (srOfP K hn pos) := fun m => by
  rw [srOfP_lo, srOfP_hi]; have hlt := wDig_lt (lg2 n + 1) pos m.val
  rw [Nat.pow_succ] at hlt; have hd2 := Nat.div_lt_of_lt_mul hlt; exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by omega⟩
private theorem stepBaseSum_inj {W} : ∀ {m} {a b : Fin m → Nat},
    (∀ i, a i < 2 ^ W) → (∀ i, b i < 2 ^ W) → sBS W a = sBS W b → a = b
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | _ + 1, a, b, ha, hb, heq => funext fun i => by
      have hi : wDig W (sBS W a) i.val = wDig W (sBS W b) i.val := by rw [heq]
      rw [wDig_sBS a ha i.val, wDig_sBS b hb i.val] at hi; simpa [i.isLt] using hi
private theorem bitPred_wordDigit {W d m r} (hr : r < W) : bitPred d (m * W + r) = bitPred (wDig W d m) r := by
  unfold wDig; rw [bitPred_eq_div_mod, bitPred_eq_div_mod, Nat.pow_add,
    ← Nat.div_div_eq_div_mul d (2 ^ (m * W)) (2 ^ r)]
  have hst : ∀ a : Nat, a / 2 ^ r % 2 = (a % 2 ^ (r + 1)) / 2 ^ r := fun a => by rw [Nat.pow_succ,
      Nat.mod_mul_right_div_self]
  rw [hst, hst, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr)]
private theorem srDV_OfP (K) {n} (hn : 2 ≤ n) (pos) (m : Fin K) :
    srDV K (lg2 n) (fun i => (srOfP K hn pos i).val) m = wDig (lg2 n + 1) pos m.val :=
        by unfold srDV; dsimp; rw [srOfP_lo hn pos m, srOfP_hi hn pos m, Nat.add_comm]; exact Nat.div_add_mod _ _
private theorem srPos_OfP (K) {n} (hn : 2 ≤ n) {pos} (hpos : pos < 2 ^ (K * (lg2 n + 1))) :
    srPos K (lg2 n) (fun i => (srOfP K hn pos i).val) = pos := by
  let l := lg2 n
  have hd : srPos K l (fun i => (srOfP K hn pos i).val) = sBS (l + 1) (fun m : Fin K => wDig (l + 1) pos m.val) :=
      by unfold srPos; congr 1; funext m; exact srDV_OfP K hn pos m
  rw [hd]; refine nat_ext_bitPred (sBS_lt _ _ fun m => wDig_lt _ pos m.val) hpos fun b hb => ?_
  have hm : b / (l + 1) < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
  have hr := Nat.mod_lt b (Nat.succ_pos l)
  have hbEq : b / (l + 1) * (l + 1) + b % (l + 1) = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b _
  rw [← hbEq, bitPred_wordDigit hr, bitPred_wordDigit hr, wDig_sBS _ (fun m => wDig_lt _ pos m.val)]; simp [hm]
private theorem srDEq_iff {K n} {r₁ r₂ : Fin (2 * K) → Fin n} (h1 : srVR K n r₁) (h2 : srVR K n r₂) (m : Fin K) :
    ((r₁ (srLo m)).val = (r₂ (srLo m)).val ∧ (r₁ (srHi m)).val = (r₂ (srHi m)).val) ↔
    srDV K (lg2 n) (fun i => (r₁ i).val) m = srDV K (lg2 n) (fun i => (r₂ i).val) m := by
  let l := lg2 n; unfold srDV; dsimp; refine ⟨fun ⟨hlo, hhi⟩ => by rw [hlo, hhi], fun heq => ?_⟩
  have hlo1 := (h1 m).1; have hlo2 := (h2 m).1; have hM := congrArg (· % 2 ^ l) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo1, Nat.mod_eq_of_lt hlo2] at hM
  have hD := congrArg (· / 2 ^ l) heq
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos l), Nat.add_mul_div_left _ _ (Nat.two_pow_pos l),
    Nat.div_eq_of_lt hlo1, Nat.div_eq_of_lt hlo2, Nat.zero_add, Nat.zero_add] at hD
  exact ⟨hM, hD⟩
private theorem srPos_inj {K n} {r₁ r₂ : Fin (2 * K) → Fin n}
    (h1 : srVR K n r₁) (h2 : srVR K n r₂) (heq : srPos K (lg2 n) (fun i => (r₁ i).val) =
    srPos K (lg2 n) (fun i => (r₂ i).val)) : r₁ = r₂ := by
  have hd := stepBaseSum_inj (srDV_lt r₁ h1) (srDV_lt r₂ h2) heq; funext idx; let m : Fin K := ⟨idx.val / 2, by omega⟩
  have hEq := (srDEq_iff h1 h2 m).mpr (congrFun hd m); by_cases hmod : idx.val % 2 = 0
  · rw [show idx = srLo m from Fin.ext (by dsimp [srLo, m]; omega)]; exact Fin.ext hEq.1
  · rw [show idx = srHi m from Fin.ext (by dsimp [srHi, m]; omega)]; exact Fin.ext hEq.2
private theorem wLog2P2_DF {σ τ} {k}
    {P : (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin (k + 2) → Fin n) → Prop} (hP : DF σ τ (k + 2) P) :
    DF σ τ k (fun n hn S Aux env => P n hn S Aux (snocEnv (snocEnv env ⟨lg2 n,
    Nat.lt_trans (Nat.lt_succ_self _) (log2_pred_bounds hn).2.2⟩)
    ⟨2 ^ lg2 n, (log2_pred_bounds hn).1⟩)) := by
  let lV : Fin (k + 2) := (Fin.last k).castSucc; let pV : Fin (k + 2) := Fin.last (k + 1)
  refine ((DynFODef.ofFOArith (foLog2Pred_def lV)).and ((DynFODef.ofFOArith (foPow2_def lV pV)).and hP)).ex.ex.ofIff
    fun n hn _ _ env => ⟨fun ⟨lv, pv, hlv, hpv, hp⟩ => by
      simp only [lV, pV, snocEnv_finLast, snocEnv_castSucc] at hlv hpv
      have hl : lv = ⟨lg2 n, Nat.lt_trans (Nat.lt_succ_self _) (log2_pred_bounds hn).2.2⟩ := Fin.ext hlv
      have hpw : pv = ⟨2 ^ lg2 n, (log2_pred_bounds hn).1⟩ := Fin.ext (hpv.trans (by rw [hlv]))
      rwa [← hl, ← hpw], fun hp => ⟨_, _, by simp [lV], by simp [lV, pV], hp⟩⟩
private theorem srVal_DF {σ τ} (K) : DF σ τ (2 * K) (fun n _ _ _ rep => srVR K n rep) := by
  let stride := 2 * K; let pVar : Fin (stride + 2) := Fin.last (stride + 1)
  have hB : DF σ τ (stride + 2) (fun _ _ _ _ env => ∀ m : Fin K,
      (env (srLo m).castSucc.castSucc).val < (env pVar).val ∧ (env (srHi m).castSucc.castSucc).val ≤ 1) :=
    DynFODef.finAll _ fun m => (DynFODef.lt (srLo m).castSucc.castSucc pVar).and
        (let idx : Fin (stride + 2) := (srHi m).castSucc.castSucc
         dfOi ((DynFODef.ofFOArith (foZero_def idx)).or (DynFODef.ofFOArith (foConst_def idx 1)))
             Nat.le_one_iff_eq_zero_or_eq_one.symm)
  exact (wLog2P2_DF hB).ofIff fun _ _ _ _ rep => by simp only [pVar, snocEnv2_cast, snocEnv_finLast]; rfl
private def sbLex (a b : Nat → Nat) : Nat → Prop | 0 => False | k + 1 => a k < b k ∨ (a k = b k ∧ sbLex a b k)
private theorem sbLex_iff (W) {m} (a b : Fin m → Nat) (ha : ∀ i, a i < 2 ^ W) (hb : ∀ i, b i < 2 ^ W) :
    ∀ k (hk : k ≤ m), (sbLex (fun i => if h : i < m then a ⟨i, h⟩ else 0)
    (fun i => if h : i < m then b ⟨i, h⟩ else 0) k ↔ sBS W (fun i : Fin k => a ⟨i.val, by omega⟩) <
    sBS W (fun i : Fin k => b ⟨i.val, by omega⟩))
  | 0, _ => by simp [sbLex, sBS]
  | k + 1, hk => by
      have ih := sbLex_iff W a b ha hb k (by omega)
      have hSa := sBS_lt W (fun i : Fin k => a ⟨i.val, by omega⟩) (fun i => ha _)
      have hSb := sBS_lt W (fun i : Fin k => b ⟨i.val, by omega⟩) (fun i => hb _)
      unfold sbLex sBS; have hk' : k < m := by omega
      simp only [hk', ↓reduceDIte, Fin.val_castSucc, Fin.val_last]; by_cases hlt : a ⟨k, hk'⟩ < b ⟨k, hk'⟩
      · have h1 : sBS W (fun i : Fin k => a ⟨i.val, by omega⟩) + a ⟨k, hk'⟩ * 2 ^ (k * W) <
            (a ⟨k, hk'⟩ + 1) * 2 ^ (k * W) := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact ⟨fun _ => Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hlt) (Nat.le_add_left _ _)),
          fun _ => Or.inl hlt⟩
      · by_cases heq : a ⟨k, hk'⟩ = b ⟨k, hk'⟩
        · simp [heq, ih]
        · have h1 : sBS W (fun i : Fin k => b ⟨i.val, by omega⟩) + b ⟨k, hk'⟩ * 2 ^ (k * W) <
              (b ⟨k, hk'⟩ + 1) * 2 ^ (k * W) := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (b ⟨k, hk'⟩ + 1) * 2 ^ (k * W) ≤ a ⟨k, hk'⟩ * 2 ^ (k * W) := Nat.mul_le_mul_right _ (by omega)
          exact ⟨by rintro (h | ⟨h, _⟩) <;> omega, fun h => by omega⟩
private def srCoordLt (K : Nat) (r₁ r₂ : Fin (2 * K) → Nat) : Nat → Prop
  | 0 => False
  | k + 1 => if h : k < K then ((r₁ (srHi ⟨k, h⟩) < r₂ (srHi ⟨k, h⟩) ∨
        (r₁ (srHi ⟨k, h⟩) = r₂ (srHi ⟨k, h⟩) ∧ r₁ (srLo ⟨k, h⟩) < r₂ (srLo ⟨k, h⟩))) ∨
      ((r₁ (srLo ⟨k, h⟩) = r₂ (srLo ⟨k, h⟩) ∧ r₁ (srHi ⟨k, h⟩) = r₂ (srHi ⟨k, h⟩)) ∧ srCoordLt K r₁ r₂ k)) else False
private theorem srLt_DF {σ τ} (K) : ∀ kVal (_ : kVal ≤ K), DF σ τ (2 * K + 2 * K) (fun _ _ _ _ env =>
    srCoordLt K (fun i => (env (finL i)).val) (fun i => (env (finR (2 * K) i)).val) kVal)
  | 0, _ => dfOi DynFODef.false (by simp [srCoordLt])
  | k + 1, hk => by
      have hkK : k < K := hk; let hi1 := finL (b := 2 * K) (srHi ⟨k, hkK⟩)
      let hi2 := finR (2 * K) (srHi ⟨k, hkK⟩); let lo1 := finL (b := 2 * K) (srLo ⟨k, hkK⟩)
      let lo2 := finR (2 * K) (srLo ⟨k, hkK⟩)
      let eqF (a b : Fin (2 * K + 2 * K)) := dfOi (DynFODef.eq (σ := σ) (τ := τ) a b) Fin.ext_iff
      have hDLt := (DynFODef.lt (σ := σ) (τ := τ) hi1 hi2).or ((eqF hi1 hi2).and (DynFODef.lt lo1 lo2))
      exact (hDLt.or (((eqF lo1 lo2).and (eqF hi1 hi2)).and (srLt_DF K k (Nat.le_of_lt hkK)))).ofIff
        fun _ _ _ _ _ => by dsimp [srCoordLt, hi1, hi2, lo1, lo2]; simp only [hkK, ↓reduceDIte]
private theorem srLt_iff {K n} {r₁ r₂ : Fin (2 * K) → Fin n}
    (h1 : srVR K n r₁) (h2 : srVR K n r₂) : srCoordLt K (fun i => (r₁ i).val) (fun i => (r₂ i).val) K ↔
    srPos K (lg2 n) (fun i => (r₁ i).val) < srPos K (lg2 n) (fun i => (r₂ i).val) := by
  let l := lg2 n; have hBase : ∀ kVal, kVal ≤ K → (srCoordLt K (fun i => (r₁ i).val) (fun i => (r₂ i).val) kVal ↔
      sbLex (fun i => if h : i < K then srDV K l (fun t => (r₁ t).val) ⟨i, h⟩ else 0)
        (fun i => if h : i < K then srDV K l (fun t => (r₂ t).val) ⟨i, h⟩ else 0) kVal) := by
            intro kVal; induction kVal with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
        intro hk; have hkK : k < K := hk
        unfold srCoordLt sbLex; simp only [hkK, ↓reduceDIte]; have hlo1 := (h1 ⟨k, hkK⟩).1; have hlo2 := (h2 ⟨k, hkK⟩).1
        have hhi1 := (h1 ⟨k, hkK⟩).2; have hhi2 := (h2 ⟨k, hkK⟩).2
        have h01 : ∀ x, x ≤ 1 → x = 0 ∨ x = 1 := fun x hx => by omega
        have hDLt : ((r₁ (srHi ⟨k, hkK⟩)).val < (r₂ (srHi ⟨k, hkK⟩)).val ∨
            ((r₁ (srHi ⟨k, hkK⟩)).val = (r₂ (srHi ⟨k, hkK⟩)).val ∧
              (r₁ (srLo ⟨k, hkK⟩)).val < (r₂ (srLo ⟨k, hkK⟩)).val)) ↔ srDV K l (fun t => (r₁ t).val) ⟨k, hkK⟩ <
              srDV K l (fun t => (r₂ t).val) ⟨k, hkK⟩ := by
          unfold srDV; dsimp
          rcases h01 _ hhi1 with hA | hA <;> rcases h01 _ hhi2 with hB | hB <;> (dsimp [l]; simp [hA, hB] <;> try omega)
        rw [hDLt, srDEq_iff h1 h2 ⟨k, hkK⟩, ih (Nat.le_of_lt hkK)]
  exact (hBase K (Nat.le_refl _)).trans (sbLex_iff (l + 1) _ _ (srDV_lt r₁ h1) (srDV_lt r₂ h2) K (Nat.le_refl _))
private theorem srLgSq : ∀ l : Nat, 6 ≤ l → l * l < 2 ^ l
  | 6, _ => by decide
  | l + 1, hl => by
      by_cases h6 : l = 5
      · subst h6; decide
      · have ih := srLgSq l (by omega)
        have hsq : (l + 1) * (l + 1) = l * l + (2 * l + 1) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2l : 2 * l + 1 < l * l := Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right l (by omega : 6 ≤ l))
        rw [hsq, Nat.pow_succ, Nat.mul_two]; omega
private def srLgL (K : Nat) : Nat := 2 * K + 6
private theorem srLgPow {K l} (hl : srLgL K ≤ l) : K * (l + 1) < 2 ^ l := by
  unfold srLgL at hl; have h1 : K * (l + 1) ≤ K * (2 * l) := Nat.mul_le_mul_left K (by omega)
  have h2 : K * (2 * l) = (2 * K) * l := by rw [← Nat.mul_assoc, Nat.mul_comm K 2]
  have h3 : (2 * K) * l ≤ l * l := Nat.mul_le_mul_right l (by omega)
  exact Nat.lt_of_le_of_lt (h1.trans (h2 ▸ h3)) (srLgSq l (by omega))
private theorem bp_srPos {K n} (_hn : 2 ≤ n) (r₁ r₂ : Fin (2 * K) → Fin n) (h1 : srVR K n r₁) :
    bitPred (srPos K (lg2 n) (fun i => (r₁ i).val))
    (srPos K (lg2 n) (fun i => (r₂ i).val)) = true ↔ ∃ (m : Fin K) (r : Nat) (_ : r < lg2 n + 1),
    srPos K (lg2 n) (fun i => (r₂ i).val) = m.val * (lg2 n + 1) + r ∧
    (if r < lg2 n then bitPred (r₁ (srLo m)).val r = true else (r₁ (srHi m)).val = 1) := by
  let l := lg2 n; have hP1 := srPos_lt r₁ h1; set posX := srPos K l (fun i => (r₁ i).val)
  set posY := srPos K l (fun i => (r₂ i).val)
  have hbit : ∀ (m : Fin K) (r) (_ : r < l + 1), bitPred posX (m.val * (l + 1) + r) = true ↔
      if r < l then bitPred (r₁ (srLo m)).val r = true else (r₁ (srHi m)).val = 1 := fun m r hr => by
    have hDig : wDig (l + 1) posX m.val = srDV K l (fun i => (r₁ i).val) m := by
      dsimp [posX, srPos, l]; rw [wDig_sBS _ (srDV_lt r₁ h1) m.val]; simp only [m.isLt, ↓reduceDIte]
    rw [bitPred_wordDigit hr, hDig]; unfold srDV
    set lo := (r₁ (srLo m)).val; set hi := (r₁ (srHi m)).val; by_cases hrl : r < l
    · simp only [hrl, ↓reduceIte];
      have hm : (lo + 2 ^ l * hi) % 2 ^ (r + 1) = lo % 2 ^ (r + 1) := by rw [Nat.add_mod, Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hrl), Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      have hst : ∀ a, a / 2 ^ r % 2 = (a % 2 ^ (r + 1)) / 2 ^ r := fun a => by rw [Nat.pow_succ,
          Nat.mod_mul_right_div_self]
      rw [bitPred_eq_div_mod, bitPred_eq_div_mod, hst, hst, hm]
    · obtain rfl : r = l := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte]; rw [bitPred_eq_div_mod, Nat.mul_comm (2 ^ l) hi,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (h1 m).1, Nat.zero_add,
        Nat.mod_eq_of_lt (by have := (h1 m).2; omega), decide_eq_true_eq]
  constructor
  · intro hb; have hPY : posY < K * (l + 1) := by
      by_contra hge; rw [bitPred_eq_false_of_lt_pow hP1 (Nat.le_of_not_lt hge)] at hb; cases hb
    have hEq : posY = posY / (l + 1) * (l + 1) + posY % (l + 1) :=
        by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hPY)⟩, _, Nat.mod_lt posY (Nat.succ_pos l),
      hEq, (hbit _ _ (Nat.mod_lt posY (Nat.succ_pos l))).mp (hEq ▸ hb)⟩
  · rintro ⟨m, r, hr, hEq, hc⟩; rw [hEq]; exact (hbit m r hr).mpr hc
private theorem srLog_DF {σ τ} {k} (l₀) : DF σ τ (k) (fun n _ _ _ _ => Nat.log2 (n - 1) = l₀) :=
  ((DynFODef.ofFOArith (foLog2Pred_def (Fin.last k))).and (DynFODef.ofFOArith (foConst_def (Fin.last k) l₀))).ex.ofIff
    fun n hn _ _ _ => ⟨fun ⟨_, h1, h2⟩ => by simp only [snocEnv_finLast] at h1 h2; omega,
      fun h => ⟨⟨l₀, h ▸ Nat.lt_trans (Nat.lt_succ_self _) (log2_pred_bounds hn).2.2⟩, by simp [h], by simp⟩⟩
private theorem srDEqC_DF {σ τ} (K) (m : Fin K) (l₀ d) : DF σ τ (2 * K) (fun _ _ _ _ rep =>
    (rep (srLo m)).val = d % 2 ^ l₀ ∧ (rep (srHi m)).val = d / 2 ^ l₀) :=
  (DynFODef.ofFOArith (foConst_def (srLo m) (d % 2 ^ l₀))).and (DynFODef.ofFOArith (foConst_def (srHi m) (d / 2 ^ l₀)))
private theorem srEqC_DF {σ τ} (K) (l₀ c) : DF σ τ (2 * K) (fun n _ _ _ rep => lg2 n = l₀ ∧
    ∀ m : Fin K, (rep (srLo m)).val = wDig (l₀ + 1) c m.val % 2 ^ l₀ ∧
    (rep (srHi m)).val = wDig (l₀ + 1) c m.val / 2 ^ l₀) :=
  (srLog_DF l₀).and (DynFODef.finAll _ fun m => srDEqC_DF K m l₀ (wDig (l₀ + 1) c m.val))
private theorem srEqC_iff {K n} (hn : 2 ≤ n) (l₀) (hl : lg2 n = l₀) {c} {rep : Fin (2 * K) → Fin n} :
    (∀ m : Fin K, (rep (srLo m)).val = wDig (l₀ + 1) c m.val % 2 ^ l₀ ∧
    (rep (srHi m)).val = wDig (l₀ + 1) c m.val / 2 ^ l₀) ↔ rep = srOfP K hn c := by
  subst hl; constructor
  · intro hall; funext idx; let m : Fin K := ⟨idx.val / 2, by omega⟩; by_cases hmod : idx.val % 2 = 0
    · rw [show idx = srLo m from Fin.ext (by dsimp [srLo, m]; omega)]
      exact Fin.ext ((hall m).1.trans (srOfP_lo hn c m).symm)
    · rw [show idx = srHi m from Fin.ext (by dsimp [srHi, m]; omega)]
      exact Fin.ext ((hall m).2.trans (srOfP_hi hn c m).symm)
  · intro heq m; subst heq; exact ⟨srOfP_lo hn c m, srOfP_hi hn c m⟩
private theorem sr0_DF {σ τ} (K) (m : Fin K) : DF σ τ (2 * K) (fun _ _ _ _ rep =>
    (rep (srLo m)).val = 0 ∧ (rep (srHi m)).val = 0) :=
  (DynFODef.ofFOArith (foZero_def (srLo m))).and (DynFODef.ofFOArith (foZero_def (srHi m)))
private theorem sr0_iff {K n} {rep : Fin (2 * K) → Fin n} (m : Fin K) :
    ((rep (srLo m)).val = 0 ∧ (rep (srHi m)).val = 0) ↔ srDV K (lg2 n) (fun i => (rep i).val) m = 0 := by
  unfold srDV; dsimp; refine ⟨fun ⟨h1, h2⟩ => by rw [h1, h2, Nat.mul_zero, Nat.add_zero], fun h => ?_⟩
  have ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
  exact ⟨h1, (Nat.mul_eq_zero.mp h2).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))⟩
private def srEqB (K : Nat) (m : Fin K) (b : Bool) (n : Nat) (rep : Fin (2 * K) → Fin n) : Prop :=
  ((lg2 n = 0 ∧ (rep (srLo m)).val = 0 ∧ (rep (srHi m)).val = if b then 1 else 0) ∨
   (1 ≤ lg2 n ∧ (rep (srHi m)).val = 0 ∧ (rep (srLo m)).val = if b then 1 else 0))
private theorem srB_DF {σ τ} (K) (m : Fin K) (b : Bool) : DF σ τ (2 * K) (fun n _ _ _ rep => srEqB K m b n rep) :=
  dfOi (((srLog_DF 0).and ((DynFODef.ofFOArith (foZero_def (srLo m))).and
    (DynFODef.ofFOArith (foConst_def (srHi m) (if b then 1 else 0))))).or
   ((dfOi (srLog_DF 0).not Nat.pos_iff_ne_zero.symm).and
    ((DynFODef.ofFOArith (foZero_def (srHi m))).and
      (DynFODef.ofFOArith (foConst_def (srLo m) (if b then 1 else 0)))))) Iff.rfl
private theorem srB_iff {K n} (_hn : 2 ≤ n) (m : Fin K) (b : Bool) {rep : Fin (2 * K) → Fin n}
    (hV : srVR K n rep) : srEqB K m b n rep ↔
    srDV K (lg2 n) (fun i => (rep i).val) m = (if b then 1 else 0) := by
  unfold srEqB srDV; dsimp; have ⟨hlo, _⟩ := hV m; by_cases hl0 : lg2 n = 0
  · rw [hl0] at hlo; have hlo0 : (rep (srLo m)).val = 0 := by omega
    rw [hl0, hlo0]; simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact ⟨by rintro (⟨_, _, h⟩ | ⟨h1, _⟩); exact h; omega, fun h => Or.inl ⟨trivial, trivial, h⟩⟩
  · have h2l : 2 ≤ 2 ^ lg2 n := by simpa using Nat.pow_le_pow_right z2 (by omega : 1 ≤ lg2 n)
    simp only [hl0, show 1 ≤ lg2 n by omega, false_and, true_and, false_or]
    exact ⟨fun ⟨h1, h2⟩ => by
      simp [h1, h2], fun h => by
      have h0 : (rep (srHi m)).val = 0 := by
        by_contra hc; have : 2 ≤ 2 ^ lg2 n * (rep (srHi m)).val :=
          Nat.le_trans h2l (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)); cases b <;> simp at h <;> omega
      rw [h0, Nat.mul_zero, Nat.add_zero] at h; exact ⟨h0, h⟩⟩
private def srEqV (K : Nat) (m : Fin K) {n} (rep : Fin (2 * K) → Fin n) (v : Fin n) : Prop :=
  ((rep (srHi m)).val = 0 ∧ rep (srLo m) = v) ∨
  ((rep (srHi m)).val = 1 ∧ 2 ^ lg2 n + (rep (srLo m)).val = v.val)
private theorem srV_DF {σ τ} (K) (m : Fin K) : DF σ τ (2 * K + 1) (fun _ _ _ _ env =>
    srEqV K m (fun i => env i.castSucc) (env (Fin.last (2 * K)))) := by
  let stride := 2 * K; let hiIdx : Fin (stride + 3) := (srHi m).castSucc.castSucc.castSucc
  let loIdx : Fin (stride + 3) := (srLo m).castSucc.castSucc.castSucc
  let vIdx : Fin (stride + 3) := (Fin.last stride).castSucc.castSucc
  let pVar : Fin (stride + 3) := Fin.last (stride + 2); have hBr : DF σ τ (stride + 3) (fun _ _ _ _ e =>
      ((e hiIdx).val = 0 ∧ e loIdx = e vIdx) ∨ ((e hiIdx).val = 1 ∧ (e pVar).val + (e loIdx).val = (e vIdx).val)) :=
    ((DynFODef.ofFOArith (foZero_def hiIdx)).and (DynFODef.eq loIdx vIdx)).or
      ((DynFODef.ofFOArith (foConst_def hiIdx 1)).and (DynFODef.ofFOArith (foPlus_def pVar loIdx vIdx)))
  exact (wLog2P2_DF hBr).ofIff fun _ _ _ _ env => by
    simp only [hiIdx, loIdx, vIdx, pVar, snocEnv_finLast, snocEnv_castSucc]; rfl
private theorem srV_iff {K n} (hn : 2 ≤ n) (m : Fin K) {rep : Fin (2 * K) → Fin n} (hV : srVR K n rep) (v : Fin n) :
    srEqV K m rep v ↔ srDV K (lg2 n) (fun i => (rep i).val) m = v.val := by
  obtain ⟨_, hnle, _⟩ := log2_pred_bounds hn; obtain ⟨hlo, hhi⟩ := hV m; unfold srEqV srDV; dsimp
  rcases show (rep (srHi m)).val = 0 ∨ (rep (srHi m)).val = 1 by omega with h0 | h1
  · simp [h0, Fin.ext_iff]
  · simp [h1]; omega
private theorem sbs_d0 {W} : ∀ {K} (h0 : 0 < K) (d : Fin K → Nat),
    (∀ m : Fin K, 1 ≤ m.val → d m = 0) → sBS W d = d ⟨0, h0⟩
  | 0, h0, _, _ => absurd h0 (Nat.lt_irrefl 0) | 1, _, d, _ => by simp [sBS]
  | k + 2, _, d, hZ => by
      unfold sBS; rw [sbs_d0 (by omega) (fun i => d i.castSucc) (fun m hm => hZ m.castSucc hm),
        hZ (Fin.last (k + 1)) (by simp)]
      simp
private theorem srPos_lo0 {K n} (h0 : 0 < K) {rep : Fin (2 * K) → Fin n}
    (hHi0 : (rep (srHi ⟨0, h0⟩)).val = 0) (hRest : ∀ m : Fin K, m.val ≠ 0 →
    (rep (srLo m)).val = 0 ∧ (rep (srHi m)).val = 0) :
    srPos K (lg2 n) (fun i => (rep i).val) = (rep (srLo ⟨0, h0⟩)).val := by
  have hZ : ∀ m : Fin K, 1 ≤ m.val → srDV K (lg2 n) (fun i => (rep i).val) m = 0 :=
    fun m hm => (sr0_iff m).mp (hRest m (by omega))
  have hZ0 : srDV K (lg2 n) (fun i => (rep i).val) ⟨0, h0⟩ = (rep (srLo ⟨0, h0⟩)).val :=
      by unfold srDV; dsimp; simp [hHi0]
  exact (sbs_d0 h0 _ hZ).trans hZ0
private def srBitSm (K : Nat) {n : Nat} (hn : 2 ≤ n) (r₁ r₂ : Fin (2 * K) → Fin n) : Prop :=
  ∃ (l₀ : Fin (srLgL K)) (m : Fin K) (j : Fin (l₀.val + 1)), lg2 n = l₀.val ∧
    r₂ = srOfP K hn (m.val * (l₀.val + 1) + j.val) ∧
    if j.val < l₀.val then bitPred (r₁ (srLo m)).val j.val = true else (r₁ (srHi m)).val = 1
private def srBitLgM (K : Nat) (h0 : 0 < K) {n : Nat} (r₁ r₂ : Fin (2 * K) → Fin n) (m : Fin K) : Prop :=
  let l := lg2 n; (∃ r : Fin n, r.val < l ∧ (r₂ (srLo ⟨0, h0⟩)).val = m.val * (l + 1) + r.val ∧
    bitPred (r₁ (srLo m)).val r.val = true) ∨ ((r₂ (srLo ⟨0, h0⟩)).val = m.val * (l + 1) + l ∧ (r₁ (srHi m)).val = 1)
private def srBitCond (K : Nat) {n : Nat} (hn : 2 ≤ n) (r₁ r₂ : Fin (2 * K) → Fin n) : Prop := srBitSm K hn r₁ r₂ ∨
  (srLgL K ≤ lg2 n ∧ ∃ h0 : 0 < K, (r₂ (srHi ⟨0, h0⟩)).val = 0 ∧
    (∀ m : Fin K, m.val ≠ 0 → (r₂ (srLo m)).val = 0 ∧ (r₂ (srHi m)).val = 0) ∧ ∃ m : Fin K, srBitLgM K h0 r₁ r₂ m)
private theorem srBitSm_DF {σ τ} (K) :
    DF σ τ (2 * K + 2 * K) (fun _ hn _ _ env => srBitSm K hn (fun i => env (finL i)) (fun i => env (finR (2 * K) i))) :=
  let S := 2 * K; DynFODef.finAny _ fun l₀ => DynFODef.finAny _ fun m => DynFODef.finAny _ fun j =>
    let hChk : DF σ τ (S + S) (fun _ _ _ _ env =>
        if j.val < l₀.val then bitPred (env (finL (srLo m))).val j.val = true else (env (finL (srHi m))).val = 1) :=
      if hj : j.val < l₀.val then ((DynFODef.ofFOArith (foConst_def (Fin.last (S + S)) j.val)).and (DynFODef.bit
        (finL (srLo m)).castSucc (Fin.last (S + S)))).ex.ofIff fun n _ _ _ env => by
          simp only [hj, ↓reduceIte];
              exact ⟨fun ⟨_, h1, h2⟩ => by simp only [snocEnv_finLast, snocEnv_castSucc] at h1 h2; rwa [← h1],
          fun hB => if hjL : j.val < n then ⟨⟨j.val, hjL⟩, by simp, by simp [hB]⟩ else absurd (hB.symm.trans
            (bitPred_eq_false_of_lt_pow (Nat.lt_trans (env (finL (srLo m))).isLt (nat_lt_two_pow_self n))
              (Nat.le_of_not_lt hjL))) (by decide)⟩
      else dfOi (DynFODef.ofFOArith (foConst_def (finL (srHi m)) 1)) (by simp [hj])
    (((srEqC_DF (σ := σ) (τ := τ) K l₀.val (m.val * (l₀.val + 1) + j.val)).comp (finR S)).and hChk).ofIff
      fun _ hn _ _ _ => ⟨fun ⟨⟨hl, hH⟩, hc⟩ => ⟨hl, (srEqC_iff hn l₀.val hl).mp hH, hc⟩,
        fun ⟨hl, hr, hc⟩ => ⟨⟨hl, (srEqC_iff hn l₀.val hl).mpr hr⟩, hc⟩⟩
private theorem srLogGe_DF {σ τ} (K k) : DF σ τ k (fun n _ _ _ _ => srLgL K ≤ Nat.log2 (n - 1)) :=
  (DynFODef.finAny (fun _ : Fin (srLgL K) => _) fun l₀ => srLog_DF l₀.val).not.ofIff fun n _ _ _ _ =>
    ⟨fun h => by by_contra hlt; exact h ⟨⟨Nat.log2 (n - 1), by omega⟩, rfl⟩,
     fun h ⟨l₀, hl⟩ => absurd hl (by have := l₀.isLt; omega)⟩
private def srBitLgMk {n : Nat} (l mw : Nat) (hl : l < n) (h1 : 1 < n) (hW : l + 1 < n) (hM : mw < n)
    (lastV : Fin n) : Fin 5 → Fin n
  | ⟨0, _⟩ => ⟨l, hl⟩ | ⟨1, _⟩ => ⟨1, h1⟩ | ⟨2, _⟩ => ⟨l + 1, hW⟩ | ⟨3, _⟩ => ⟨mw, hM⟩ | ⟨4, _⟩ => lastV
private theorem srBitLg_DF {σ τ} (K) (h0K : 0 < K) :
    DF σ τ (2 * K + 2 * K) (fun n _ _ _ env => ∃ m : Fin K, srLgL K ≤ Nat.log2 (n - 1) →
      srBitLgM K h0K (fun i => env (finL i)) (fun i => env (finR (2 * K) i)) m) := let S := 2 * K; let B := S + S;
  DynFODef.finAny _ fun m => by
    let lV : Fin (B + 5) := finR B 0; let oneV : Fin (B + 5) := finR B 1
    let wV : Fin (B + 5) := finR B 2; let mwV : Fin (B + 5) := finR B 3
    let offV : Fin (B + 5) := finR B 4; let y0 : Fin (B + 5) := finL (finR S (srLo ⟨0, h0K⟩))
    let xLo : Fin (B + 5) := finL (finL (srLo m)); let xHi : Fin (B + 5) := finL (finL (srHi m))
    have hBr : DF σ τ (B + 5) (fun _ _ _ _ e => ((e offV).val < (e lV).val ∧ bitPred (e xLo).val (e offV).val = true) ∨
        ((e offV).val = (e lV).val ∧ (e xHi).val = 1)) :=
      dfOi (((DynFODef.lt offV lV).and (DynFODef.bit xLo offV)).or ((DynFODef.eq offV lV).and
        (DynFODef.ofFOArith (foConst_def xHi 1)))) (or_congr Iff.rfl (and_congr Fin.ext_iff Iff.rfl))
    refine ((srLogGe_DF K B).imp (DynFODef.exTuple ((DynFODef.ofFOArith (foLog2Pred_def lV)).and
      ((DynFODef.ofFOArith (foConst_def oneV 1)).and ((DynFODef.ofFOArith (foPlus_def lV oneV wV)).and
      ((DynFODef.ofFOArith (foMulC m.val wV mwV)).and ((DynFODef.ofFOArith (foPlus_def mwV offV y0)).and
      hBr))))))).ofIff fun n hn _ _ env => ⟨fun hI hGe => ?_, fun hall hGe => ?_⟩
    · let l := Nat.log2 (n - 1); obtain ⟨xs, hlv, honev, hwv, hmwv, hy0, hbr⟩ := hI hGe
      simp only [B, lV, oneV, wV, mwV, offV, y0, xLo, xHi, appendEnv_finL, appendEnv_finR] at hlv honev hwv hmwv hy0 hbr
      have hmw : m.val * (l + 1) = (xs 3).val := by rw [← hmwv, ← hwv, hlv, honev]
      have hy0' : (xs 3).val + (xs 4).val = (env (finR S (srLo ⟨0, h0K⟩))).val := by
        simpa [finR, srLo, Nat.add_zero] using hy0
      rcases hbr with ⟨hlt, hbit⟩ | ⟨heql, h1⟩
      · exact Or.inl ⟨xs 4, by dsimp [lg2]; exact hlv ▸ hlt, by rw [hmw, hy0'], hbit⟩
      · exact Or.inr ⟨by dsimp [lg2]; rw [hlv] at heql; rw [hmw, ← heql, hy0'], h1⟩
    · let l := Nat.log2 (n - 1); have hKP := srLgPow hGe; obtain ⟨h2l, _, _⟩ := log2_pred_bounds hn
      have hW_lt : l + 1 < n := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h0K) hKP) h2l
      have hL_lt : l < n := Nat.lt_trans (Nat.lt_succ_self _) hW_lt; have hM_lt : m.val * (l + 1) < n := Nat.lt_trans
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right m.isLt (Nat.succ_pos _)) hKP) h2l
      suffices hMk : ∀ v : Fin n, (env (finR S (srLo ⟨0, h0K⟩))).val = m.val * (l + 1) + v.val →
          ((v.val < l ∧ bitPred (env (finL (srLo m))).val v.val = true) ∨
            (v.val = l ∧ (env (finL (srHi m))).val = 1)) → _ by
        rcases hall hGe with ⟨r, hr, heq, hbit⟩ | ⟨heq, h1r⟩
        · exact hMk r heq (Or.inl ⟨hr, hbit⟩)
        · exact hMk ⟨l, hL_lt⟩ heq (Or.inr ⟨rfl, h1r⟩)
      exact fun v heq hC => ⟨srBitLgMk l _ hL_lt (by omega) hW_lt hM_lt v, by
        simp only [B, lV, oneV, wV, mwV, offV, y0, xLo, xHi, appendEnv_finL, appendEnv_finR, srBitLgMk]
        exact ⟨rfl, trivial, trivial, trivial, by simpa [finR, Nat.add_zero] using heq.symm, hC⟩⟩
private theorem srBit_DF {σ τ} (K) (hK3 : 3 ≤ K) : DF σ τ (2 * K + 2 * K) (fun _ hn _ _ env =>
    srBitCond K hn (fun i => env (finL i)) (fun i => env (finR (2 * K) i))) := by
  let S := 2 * K; have h0K : 0 < K := Nat.lt_of_lt_of_le (by decide) hK3
  have hRest0 : DF σ τ (S + S) (fun _ _ _ _ env => ∀ m : Fin K, m.val ≠ 0 →
      (env (finR S (srLo m))).val = 0 ∧ (env (finR S (srHi m))).val = 0) :=
    DynFODef.finAll _ fun m => if hm0 : m.val = 0 then dfOi DynFODef.true ⟨fun _ h => absurd hm0 h, fun _ => trivial⟩
      else dfOi ((sr0_DF K m).comp (finR S)) ⟨fun h _ => h, fun h => h hm0⟩
  exact (srBitSm_DF K).or (dfOi ((srLogGe_DF K (S + S)).and ((DynFODef.ofFOArith (foZero_def (finR S (srHi ⟨0,
      h0K⟩)))).and
    (hRest0.and (srBitLg_DF K h0K)))) ⟨fun ⟨h1, h2, h3, m, h4⟩ => ⟨h1, h0K, h2, h3, m, h4 h1⟩,
       fun ⟨h1, _, h2, h3, m, h4⟩ => ⟨h1, h2, h3, m, fun _ => h4⟩⟩)
private theorem srSmMul {K l m r} (_hK3 : 3 ≤ K) (hm : m < K) (hr : r < l + 1) :
    m * (l + 1) + r < 2 ^ (K * (l + 1)) := by
  have h1 : m * (l + 1) + (l + 1) ≤ K * (l + 1) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
  have h2 : 3 ≤ K * (l + 1) := Nat.le_trans _hK3 (Nat.le_mul_of_pos_right K (by omega))
  exact Nat.lt_trans (by omega) (nat_lt_two_pow_self _)
private theorem srBit_iff {K n} (hn : 2 ≤ n) (hK3 : 3 ≤ K)
    {r₁ r₂ : Fin (2 * K) → Fin n} (h1 : srVR K n r₁) (h2 : srVR K n r₂) : srBitCond K hn r₁ r₂ ↔
    bitPred (srPos K (lg2 n) (fun i => (r₁ i).val))
    (srPos K (lg2 n) (fun i => (r₂ i).val)) = true := by
  rw [bp_srPos hn r₁ r₂ h1]; constructor
  · rintro (⟨l₀, m, j, hl, hrep, hchk⟩ | ⟨_, h0, hHi0, hRest, m, hBr⟩)
    · have hj' : j.val < lg2 n + 1 := by have := j.isLt; omega
      have hltC : m.val * (l₀.val + 1) + j.val < 2 ^ (K * (lg2 n + 1)) := by rw [hl]; exact srSmMul hK3 m.isLt j.isLt
      exact ⟨m, j.val, hj', by rw [hrep]; exact (srPos_OfP K hn hltC).trans (by rw [hl]), by simpa [hl] using hchk⟩
    · have hP2 := srPos_lo0 h0 hHi0 hRest; rcases hBr with ⟨r, hr, heq, hbit⟩ | ⟨heq, h1r⟩
      · exact ⟨m, r.val, by omega, hP2.trans heq, by simp [hr, hbit]⟩
      · exact ⟨m, lg2 n, by omega, hP2.trans heq, by simp [h1r]⟩
  · rintro ⟨m, r, hr, hPosEq, hCond⟩; by_cases hl : lg2 n < srLgL K
    · exact Or.inl ⟨⟨lg2 n, hl⟩, m, ⟨r, hr⟩, rfl, srPos_inj h2 (srOfPV K hn _)
        (hPosEq.trans (srPos_OfP K hn (srSmMul hK3 m.isLt hr)).symm), hCond⟩
    · have hGe : srLgL K ≤ lg2 n := (by omega); have hKP := srLgPow hGe; have h0K : 0 < K := by omega
      have hmWr : m.val * (lg2 n + 1) + r < 2 ^ lg2 n := by
        have : m.val * (lg2 n + 1) + (lg2 n + 1) ≤ K * (lg2 n + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ m.isLt
        omega
      have hPosLtW : srPos K (lg2 n) (fun i => (r₂ i).val) < 2 ^ lg2 n := by rw [hPosEq]; exact hmWr
      have hSingle := srPos_inj h2 (srOfPV K hn (srPos K (lg2 n) (fun i => (r₂ i).val)))
        (srPos_OfP K hn (srPos_lt r₂ h2)).symm
      have hMod0 : ∀ t : Fin K, wDig (lg2 n + 1) (srPos K (lg2 n) (fun i => (r₂ i).val)) t.val =
          if t.val = 0 then srPos K (lg2 n) (fun i => (r₂ i).val) else 0 := fun t => by
        unfold wDig; by_cases ht0 : t.val = 0
        · rw [ht0, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt
          (Nat.lt_trans hPosLtW (Nat.pow_lt_pow_right o2 (by omega)))]; simp
        · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hPosLtW (Nat.pow_le_pow_right z2
          (Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))))), Nat.zero_mod]; simp [ht0]
      have hHi0 : (r₂ (srHi ⟨0, h0K⟩)).val = 0 := by
        have h1 := srOfP_hi (K := K) hn (srPos K (lg2 n) (fun i => (r₂ i).val)) ⟨0, h0K⟩
        rw [hMod0 ⟨0, h0K⟩] at h1; simp only [↓reduceIte] at h1; rw [Nat.div_eq_of_lt hPosLtW] at h1; rw [hSingle]
        exact h1
      have hRest : ∀ t : Fin K, t.val ≠ 0 → (r₂ (srLo t)).val = 0 ∧ (r₂ (srHi t)).val = 0 := fun t ht0 => by
        rw [hSingle, srOfP_lo hn _ t, srOfP_hi hn _ t, hMod0 t]; simp [ht0]
      have hLo0Eq : (r₂ (srLo ⟨0, h0K⟩)).val = m.val * (lg2 n + 1) + r := (srPos_lo0 h0K hHi0 hRest).symm.trans hPosEq
      refine Or.inr ⟨hGe, h0K, hHi0, hRest, m, ?_⟩; by_cases hrl : r < lg2 n
      · exact Or.inl ⟨⟨r, Nat.lt_trans hrl (Nat.lt_trans (Nat.lt_succ_self _) (log2_pred_bounds hn).2.2)⟩, hrl, hLo0Eq,
          by simp only [hrl, ↓reduceIte] at hCond; exact hCond⟩
      · obtain rfl : r = lg2 n := by omega
        exact Or.inr ⟨hLo0Eq, by simp only [Nat.lt_irrefl, ↓reduceIte] at hCond; exact hCond⟩
private def srAux {τ : RelSchema} : (auxEmpty : Bool) → {n : Nat}
    → FinStruct (if auxEmpty then zeroRelSchema else τ) n → FinStruct τ n
  | true, n, _ => emptyStruct τ n | false, _, Aux => Aux
private theorem srK0 {σ τ} {kArgs} : 0 < sK σ τ kArgs :=
  Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_max_left 2 _) (Nat.le_add_right _ _))
private def srSlotB (σ τ : RelSchema) (kArgs slot : Nat) {n : Nat} (rx : Fin (2 * sK σ τ kArgs) → Fin n) : Prop :=
  ∀ t : Fin (sSB σ τ kArgs), srEqB (sK σ τ kArgs) ⟨sA σ τ + t.val, by dsimp [sK]; exact Nat.add_lt_add_left t.isLt _⟩
    (bitPred slot t.val) n rx
private def srZRng (K lo hi : Nat) {n : Nat} (rx : Fin (2 * K) → Fin n) : Prop :=
  ∀ m : Fin K, lo ≤ m.val → m.val < hi → (rx (srLo m)).val = 0 ∧ (rx (srHi m)).val = 0
private def srInCond {σ τ : RelSchema} (auxEmpty : Bool) (kArgs mArgs : Nat)
    (hArS : maxRelArity σ ≤ sA σ τ) (hArT : maxRelArity τ ≤ sA σ τ) (_hA2 : 2 ≤ sA σ τ)
    {n} (S : FinStruct σ n) (Aux : FinStruct τ n) (env0 : Fin mArgs → Fin n)
    (rx : Fin (2 * sK σ τ kArgs) → Fin n) : Prop := let A := sA σ τ; let K := sK σ τ kArgs
  ∃ slot : Fin (sTS σ τ kArgs), srSlotB σ τ kArgs slot.val rx ∧ if h0 : slot.val = 0 then srZRng K 1 A rx ∧
      ∃ v : Fin n, srEqV K ⟨0, srK0⟩ rx v
    else if hR : slot.val < 1 + σ.numRels then
      let r : Fin σ.numRels := ⟨slot.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) hR⟩
      ∃ args : Fin (σ.arity r) → Fin n, (∀ i : Fin (σ.arity r), srEqV K ⟨i.val, Nat.lt_of_lt_of_le i.isLt
          ((arity_le_maxRelArity σ r).trans (hArS.trans (Nat.le_add_right _ _)))⟩ rx (args i)) ∧
        srZRng K (σ.arity r) A rx ∧ S.rel r args = true
    else if hJ : slot.val < 1 + σ.numRels + τ.numRels then if auxEmpty then False else
        let j : Fin τ.numRels := ⟨slot.val - (1 + σ.numRels), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hR) hJ⟩
        ∃ args : Fin (τ.arity j) → Fin n, (∀ i : Fin (τ.arity j), srEqV K ⟨i.val, Nat.lt_of_lt_of_le i.isLt
            ((arity_le_maxRelArity τ j).trans (hArT.trans (Nat.le_add_right _ _)))⟩ rx (args i)) ∧
          srZRng K (τ.arity j) A rx ∧ Aux.rel j args = true
    else let t : Fin kArgs := ⟨slot.val - (1 + σ.numRels + τ.numRels),
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hJ) slot.isLt⟩
      srZRng K 1 A rx ∧ if ht : t.val < mArgs then srEqV K ⟨0, srK0⟩ rx (env0 ⟨t.val, ht⟩)
        else (rx (srLo ⟨0, srK0⟩)).val = 0 ∧ (rx (srHi ⟨0, srK0⟩)).val = 0
private theorem srZR_DF {σ τ} (K k lo hi) (proj : Fin (2 * K) → Fin k) :
    DF σ τ (k) (fun _ _ _ _ env => srZRng K lo hi fun idx => env (proj idx)) :=
  DynFODef.finAll _ fun m : Fin K => if hm : lo ≤ m.val ∧ m.val < hi then
    dfOi ((sr0_DF K m).comp proj) ⟨fun h _ _ => h, fun h => h hm.1 hm.2⟩
  else dfOi DynFODef.true ⟨fun _ h1 h2 => absurd ⟨h1, h2⟩ hm, fun _ => trivial⟩
private theorem srRel_DF {σ τ} (K A mArgs ar) (har : ar ≤ A) (hAK : A ≤ K)
    {relP : (n : Nat) → 2 ≤ n → FinStruct σ n → FinStruct τ n → (Fin ar → Fin n) → Prop} (hRel : DF σ τ ar relP) :
    DF σ τ (mArgs + 2 * K) (fun n hn S Aux env => ∃ args : Fin ar → Fin n,
    (∀ i : Fin ar, srEqV K ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans hAK)⟩
      (fun idx => env (finR mArgs idx)) (args i)) ∧
    srZRng K ar A (fun idx => env (finR mArgs idx)) ∧ relP n hn S Aux args) := by
  let stride := 2 * K; have hEqs : DF σ τ ((mArgs + stride) + ar) (fun _ _ _ _ e =>
      ∀ i : Fin ar, srEqV K ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans hAK)⟩
        (fun idx => e (finL (finR mArgs idx))) (e (finR (mArgs + stride) i))) :=
    DynFODef.finAll _ fun i => ((srV_DF K ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans hAK)⟩).comp
      (fun t : Fin (stride + 1) =>
        if ht : t.val < stride then finL (finR mArgs ⟨t.val, ht⟩) else finR (mArgs + stride) i)).ofIff fun _ _ _ _ e =>
          by
        rw [show (fun j : Fin stride => e (if ht : j.castSucc.val < stride then finL (finR mArgs ⟨j.castSucc.val, ht⟩)
          else finR (mArgs + stride) i)) = fun idx => e (finL (finR mArgs idx)) from funext fun j =>
            by simp [j.isLt]]; dsimp only; simp [stride]
  exact dfOi (hEqs.and ((srZR_DF K (mArgs + stride + ar) ar A fun idx => finL (b := ar) (finR mArgs idx)).and
    (hRel.comp (fun i => finR (mArgs + stride) i)))).exTuple (exists_congr fun _ => by simp [appendEnv_finL,
        appendEnv_finR])
private theorem srD0_DF {σ τ} {K k} (h0K : 0 < K) (proj : Fin (2 * K) → Fin k) (vVar : Fin k) :
    DF σ τ k (fun _ _ _ _ env => srEqV K ⟨0, h0K⟩ (fun i => env (proj i)) (env vVar)) := by
  refine ((srV_DF K ⟨0, h0K⟩).comp fun idx : Fin (2 * K + 1) =>
    if h : idx.val < 2 * K then proj ⟨idx.val, h⟩ else vVar).ofIff fun _ _ _ _ env => ?_
  have hSub : (fun i : Fin (2 * K) => env (if h : i.castSucc.val < 2 * K then proj ⟨i.castSucc.val, h⟩ else vVar)) =
      fun i => env (proj i) := funext fun i => by simp [i.isLt]
  have hNot : ¬ (Fin.last (2 * K)).val < 2 * K := (by dsimp only [Fin.last]; omega); dsimp only; rw [hSub, dR hNot]
private theorem srIn_DF {σ τ} (auxEmpty : Bool) (kArgs mArgs)
    (hArS : maxRelArity σ ≤ sA σ τ) (hArT : maxRelArity τ ≤ sA σ τ) (hA2 : 2 ≤ sA σ τ) :
    DynFODef (σ := σ) (τ := if auxEmpty then zeroRelSchema else τ) (k := mArgs + 2 * sK σ τ kArgs)
    (fun _ _ S Aux' env => srInCond auxEmpty kArgs mArgs hArS hArT hA2 S (srAux auxEmpty Aux')
    (fun i => env (finL i)) (fun i => env (finR mArgs i))) := by
  let A := sA σ τ; let K := sK σ τ kArgs; let S_ := 2 * K; let τ' := if auxEmpty then zeroRelSchema else τ
  refine DynFODef.finAny (σ := σ) (τ := τ') _ fun slot => ?_
  have hSlot : DF σ τ' (mArgs + S_) (fun _ _ _ _ env => srSlotB σ τ kArgs slot.val (fun i => env (finR mArgs i))) :=
    DynFODef.finAll _ fun t => (srB_DF K ⟨A + t.val, Nat.add_lt_add_left t.isLt _⟩ (bitPred slot.val t.val)).comp
      (finR mArgs)
  have hZ1A := srZR_DF (σ := σ) (τ := τ') K (mArgs + S_) 1 A (finR mArgs)
  have h0K : 0 < K := srK0; by_cases h0 : slot.val = 0
  · have hV : DF σ τ' (mArgs + S_) (fun _ _ _ _ env => ∃ v, srEqV K ⟨0, h0K⟩ (fun i => env (finR mArgs i)) v) :=
      dfOi (srD0_DF (σ := σ) (τ := τ') h0K (fun i => (finR mArgs i).castSucc) (Fin.last (mArgs + S_))).ex
        (exists_congr fun _ => by simp only [S_, snocEnv_castSucc, snocEnv_finLast])
    exact (hSlot.and (hZ1A.and hV)).ofIff fun _ _ _ _ _ => by dsimp [K, A]; simp only [h0, ↓reduceDIte]
  · by_cases hR : slot.val < 1 + σ.numRels
    · let r : Fin σ.numRels := ⟨slot.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) hR⟩
      exact (hSlot.and (srRel_DF K A mArgs (σ.arity r) (Nat.le_trans (arity_le_maxRelArity σ r) hArS)
        (Nat.le_add_right _ _) (DynFODef.inRel (σ := σ) (τ := τ') r id))).ofIff
        fun _ _ _ _ _ => by dsimp [K, A, r]; simp only [h0, hR, ↓reduceDIte]
    · by_cases hJ : slot.val < 1 + σ.numRels + τ.numRels
      · have hB : DF σ τ' (mArgs + S_) (fun _ _ _ Aux' env => if auxEmpty then False else
            let j : Fin τ.numRels := ⟨slot.val - (1 + σ.numRels), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hR) hJ⟩
            ∃ args, (∀ i : Fin (τ.arity j), srEqV K ⟨i.val, Nat.lt_of_lt_of_le i.isLt
              ((arity_le_maxRelArity τ j).trans (hArT.trans (Nat.le_add_right _ _)))⟩
              (fun i => env (finR mArgs i)) (args i)) ∧ srZRng K (τ.arity j) A (fun i => env (finR mArgs i)) ∧
              (srAux auxEmpty Aux').rel j args = true) := by
                  cases auxEmpty with
          | true => exact dfOi (DynFODef.false (σ := σ) (τ := τ')) (by simp)
          | false =>
              let j : Fin τ.numRels := ⟨slot.val - (1 + σ.numRels), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hR) hJ⟩
              exact dfOi (srRel_DF K A mArgs (τ.arity j) (le_trans (arity_le_maxRelArity τ j) hArT)
                (Nat.le_add_right _ _) (DynFODef.auxRel (σ := σ) (τ := τ) j id)) Iff.rfl
        exact (hSlot.and hB).ofIff fun _ _ _ _ _ => by dsimp [K, A]; simp only [h0, hR, hJ, ↓reduceDIte]
      · let t : Fin kArgs := ⟨slot.val - (1 + σ.numRels + τ.numRels),
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hJ) slot.isLt⟩
        have hD0 : DF σ τ' (mArgs + S_) (fun _ _ _ _ env => if ht : t.val < mArgs then srEqV K ⟨0, srK0⟩
            (fun i => env (finR mArgs i)) (env (finL ⟨t.val, ht⟩)) else (env (finR mArgs (srLo ⟨0, srK0⟩))).val = 0 ∧
            (env (finR mArgs (srHi ⟨0, srK0⟩))).val = 0) :=
          if ht : t.val < mArgs then dfOi (srD0_DF h0K (finR mArgs) (finL ⟨t.val, ht⟩)) (by simp [ht])
          else dfOi ((sr0_DF K ⟨0, h0K⟩).comp (finR mArgs)) (by simp [ht])
        exact (hSlot.and (hZ1A.and hD0)).ofIff fun _ _ _ _ _ => by
          dsimp [K, A, t]; simp only [h0, hR, hJ, ↓reduceDIte]
private theorem srZR_wDig {K A ar n} (hAK : A ≤ K) (rx : Fin (2 * K) → Fin n)
    (hDig : ∀ m : Fin K, wDig (sW n) (srPos K (lg2 n) (fun i => (rx i).val)) m.val =
      srDV K (lg2 n) (fun i => (rx i).val) m) : srZRng K ar A rx ↔ ∀ m : Fin A, ar ≤ m.val →
      wDig (sW n) (srPos K (lg2 n) (fun i => (rx i).val)) m.val = 0 :=
  ⟨fun h m hm => (hDig ⟨m.val, Nat.lt_of_lt_of_le m.isLt hAK⟩).trans
    ((sr0_iff _).mp (h ⟨m.val, Nat.lt_of_lt_of_le m.isLt hAK⟩ hm m.isLt)),
   fun h m h1 h2 => (sr0_iff m).mpr ((hDig m).symm.trans (h ⟨m.val, h2⟩ h1))⟩
private theorem srDig_eq {σ τ} {kArgs n} (rx : Fin (2 * sK σ τ kArgs) → Fin n)
    (hV : srVR (sK σ τ kArgs) n rx) (m : Fin (sK σ τ kArgs)) :
    wDig (sW n) (srPos (sK σ τ kArgs) (lg2 n) fun i => (rx i).val) m.val =
    srDV (sK σ τ kArgs) (lg2 n) (fun i => (rx i).val) m :=
  by dsimp [srPos, sW]; rw [wDig_sBS _ (srDV_lt rx hV) m.val]; simp only [m.isLt, ↓reduceDIte]
private theorem srRel_iff {σ τ} {kArgs n ar} (hn : 2 ≤ n) (har : ar ≤ sA σ τ)
    (rx : Fin (2 * sK σ τ kArgs) → Fin n) (hV : srVR (sK σ τ kArgs) n rx) (R : RelTuple n ar → Bool) :
    let A := sA σ τ; let K := sK σ τ kArgs; let W := sW n; let pV := srPos K (lg2 n) (fun i => (rx i).val)
    (∃ args : Fin ar → Fin n,
      (∀ i : Fin ar, srEqV K ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans (Nat.le_add_right _ _))⟩ rx (args i)) ∧
      srZRng K ar A rx ∧ R args = true) ↔ (if hVt : sTV W A ar n pV = true then R (sTArgs hVt) else false) = true := by
  intro A K W pV; have hDig := srDig_eq rx hV
  have hZF := srZR_wDig (ar := ar) (Nat.le_add_right A (sSB σ τ kArgs)) rx hDig; constructor
  · rintro ⟨args, hA, hZ, hR⟩; have hDA : ∀ i : Fin ar, wDig W pV i.val = (args i).val := fun i =>
      (hDig ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans (Nat.le_add_right _ _))⟩).trans
        ((srV_iff hn _ hV (args i)).mp (hA i))
    have hV' : sTV W A ar n pV = true := by
      unfold sTV; rw [Bool.and_eq_true, finAllBool_iff, finAllBool_iff]
      exact ⟨fun i => decide_eq_true (by rw [hDA i]; exact (args i).isLt), fun m => by
        by_cases hm : m.val < ar <;> simp [hm]; exact hZF.mp hZ m (Nat.le_of_not_lt hm)⟩
    rw [dL hV']; rwa [show sTArgs hV' = args from funext fun i => Fin.ext (hDA i)]
  · intro hw'; by_cases hV' : sTV W A ar n pV = true
    · rw [dL hV'] at hw'; exact ⟨sTArgs hV', fun i => (srV_iff hn _ hV _).mpr
        (hDig ⟨i.val, Nat.lt_of_lt_of_le i.isLt (har.trans (Nat.le_add_right _ _))⟩).symm, hZF.mpr fun m hm => by
          have h2 := (finAllBool_iff (p := fun m : Fin A =>
            if m.val < ar then true else decide (wDig W pV m.val = 0))).mp ((Bool.and_eq_true _ _).mp hV').2 m
          simp [Nat.not_lt_of_ge hm] at h2; exact h2, hw'⟩
    · rw [dR hV'] at hw'; cases hw'
private theorem srPos_ltN {σ τ} {kArgs n} (rep : Fin (2 * sK σ τ kArgs) → Fin n) (hV : srVR (sK σ τ kArgs) n rep) :
    srPos (sK σ τ kArgs) (lg2 n) (fun i => (rep i).val) < stepWordLen σ τ kArgs n := srPos_lt rep hV
private theorem stepBaseSum_lt_of_hi_zero {W} : ∀ {m A} (d : Fin m → Nat),
    A ≤ m → (∀ i : Fin m, i.val < A → d i < 2 ^ W) → (∀ i : Fin m, A ≤ i.val → d i = 0) → sBS W d < 2 ^ (A * W)
  | 0, 0, _, _, _, _ => by simp [sBS]
  | 0, _ + 1, _, hA, _, _ => by omega
  | m + 1, A, d, hA, hlt, hz => by
      by_cases hEq : m + 1 = A
      · subst hEq; exact sBS_lt W d fun i => hlt i i.isLt
      · unfold sBS; rw [hz (Fin.last m) (by dsimp; omega), Nat.zero_mul, Nat.add_zero]
        exact stepBaseSum_lt_of_hi_zero (fun i => d i.castSucc) (by omega)
          (fun i hi => hlt i.castSucc hi) (fun i hi => hz i.castSucc hi)
private theorem srSlot_iff {σ τ} {kArgs n} (hn : 2 ≤ n)
    (rx : Fin (2 * sK σ τ kArgs) → Fin n) (hV : srVR (sK σ τ kArgs) n rx) (slot) (hSlt : slot < 2 ^ sSB σ τ kArgs) :
    let A := sA σ τ; let S_bits := sSB σ τ kArgs; let W := sW n
    let posVal := srPos (sK σ τ kArgs) (lg2 n) (fun i => (rx i).val)
    srSlotB σ τ kArgs slot rx ↔ (sSV W A S_bits posVal = true ∧ sSO W A S_bits posVal = slot) := by
  intro A S_bits W posVal; unfold srSlotB sSV sSO; have hD : ∀ t : Fin S_bits, wDig W posVal (A + t.val) =
      srDV (sK σ τ kArgs) (lg2 n) (fun i => (rx i).val) ⟨A + t.val, by dsimp [A, sK]; omega⟩ :=
    fun t => srDig_eq rx hV ⟨A + t.val, by dsimp [A, sK]; omega⟩
  constructor
  · intro hm; have hDigB : ∀ t : Fin S_bits, wDig W posVal (A + t.val) = if bitPred slot t.val then 1 else 0 :=
      fun t => (hD t).trans ((srB_iff hn _ (bitPred slot t.val) hV).mp (hm t))
    refine ⟨(finAllBool_iff (p := _)).mpr fun t => decide_eq_true (by rw [hDigB t]; split_ifs <;> decide), ?_⟩
    rw [bitsVal_congr (g := bitPred slot) S_bits fun t ht => by rw [hDigB ⟨t, ht⟩]; cases bitPred slot t <;> decide]
    exact bitsVal_bitPred_eq hSlt
  · rintro ⟨hValid, hEq⟩; intro i; rw [srB_iff hn _ _ hV, ← hD i]; rw [finAllBool_iff] at hValid
    have hDle : wDig W posVal (A + i.val) ≤ 1 := of_decide_eq_true (hValid i)
    have hb := congrArg (fun x => bitPred x i.val) hEq
    rw [bitPred_bitsVal i.isLt, ← bitPred_bitsVal i.isLt (f := bitPred slot) (b := S_bits),
      bitsVal_bitPred_eq hSlt] at hb
    cases hbit : bitPred slot i.val <;> simp [hbit] at hb ⊢ <;> omega
private theorem srS0_props {σ τ} {kArgs n} (hn : 2 ≤ n)
    (rx : Fin (2 * sK σ τ kArgs) → Fin n) (hV : srVR (sK σ τ kArgs) n rx) :
    let A := sA σ τ; let S_bits := sSB σ τ kArgs; let K := sK σ τ kArgs
    let W := sW n; let posVal := srPos K (lg2 n) (fun i => (rx i).val)
    (posVal < 2 ^ (A * W) → sSO W A S_bits posVal = 0 ∧ sSV W A S_bits posVal = true) ∧
    (sSV W A S_bits posVal = true → sSO W A S_bits posVal = 0 → posVal < 2 ^ (A * W)) ∧
    (srSlotB σ τ kArgs 0 rx → ((srZRng K 1 A rx ∧ ∃ v : Fin n, srEqV K ⟨0, srK0⟩ rx v) ↔ posVal < n)) := by
  intro A S_bits K W posVal; have hK0 : 0 < K := srK0; have hAK : A ≤ K := Nat.le_add_right _ _
  have hB := sLay σ τ kArgs hn; have hK3 := hB.2.2.2.1; have hnP := hB.2.2.2.2.2.2.2.1; have hDig := srDig_eq rx hV
  have hLow : posVal < 2 ^ (A * W) → sSO W A S_bits posVal = 0 ∧ sSV W A S_bits posVal = true := fun hlt => by
    have hZ : ∀ t < S_bits, wDig W posVal (A + t) = 0 := fun t _ =>
        by unfold wDig; rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right z2 (Nat.mul_le_mul_right W (Nat.le_add_right A t)))), Nat.zero_mod]
    have hBZ : bitsVal (fun _ => false) S_bits = 0 := by
      induction S_bits with | zero => rfl | succ k ih => unfold bitsVal; simp [ih, boolNat]
    exact ⟨(bitsVal_congr (g := fun _ => false) S_bits fun t ht => by simp [hZ t ht]).trans hBZ,
      (finAllBool_iff (p := _)).mpr fun t => decide_eq_true (by rw [hZ t.val t.isLt]; decide)⟩
  have hDZ : ∀ _ : srSlotB σ τ kArgs 0 rx, ∀ m : Fin K, A ≤ m.val →
      srDV K (lg2 n) (fun i => (rx i).val) m = 0 := fun hM0 m hm => by
    have hts : m.val - A < S_bits := Nat.sub_lt_left_of_lt_add hm m.isLt; let t : Fin S_bits := ⟨m.val - A, hts⟩
    have hbt := (srB_iff hn _ _ hV).mp (hM0 t); have hbp0 : bitPred 0 t.val = false := by simp [bitPred]
    have hAm : A + t.val = m.val := Nat.add_sub_of_le hm; have hAtK : A + t.val < K := hAm.symm ▸ m.isLt
    rw [show (⟨A + t.val, hAtK⟩ : Fin K) = m from Fin.ext hAm, hbp0] at hbt; exact hbt
  refine ⟨hLow, fun hVal hS0 => stepBaseSum_lt_of_hi_zero _ hAK
      (fun i _ => srDV_lt rx hV i) (hDZ ((srSlot_iff hn rx hV 0 (Nat.two_pow_pos S_bits)).mpr ⟨hVal, hS0⟩)),
    fun hM0 => ⟨fun ⟨hZR, v, hv⟩ => by
        have h0Eq := sbs_d0 (W := W) hK0 (srDV K (lg2 n) fun i => (rx i).val)
          fun m hm => if hmA : m.val < A then (sr0_iff m).mp (hZR m hm hmA) else hDZ hM0 m (Nat.le_of_not_lt hmA)
        rw [show posVal = _ from h0Eq, (srV_iff hn ⟨0, hK0⟩ hV v).mp hv]; exact v.isLt,
      fun hlt => ⟨fun m hm _ => (sr0_iff m).mpr (by
        have hdm := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hnP)
          (Nat.pow_le_pow_right z2 (Nat.le_mul_of_pos_left _ hm))
        rw [← hDig m]; unfold wDig; rw [Nat.div_eq_of_lt hdm, Nat.zero_mod]), ⟨⟨posVal, hlt⟩, by
          rw [srV_iff hn _ hV, ← hDig ⟨0, hK0⟩]; unfold wDig; dsimp
          rw [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hnP)]⟩⟩⟩⟩
private theorem srT_iff {σ τ} {kArgs mArgs n} (hn : 2 ≤ n) (env0 : Fin mArgs → Fin n)
    (rx : Fin (2 * sK σ τ kArgs) → Fin n) (hV : srVR (sK σ τ kArgs) n rx) (t : Fin kArgs) :
    let A := sA σ τ; let K := sK σ τ kArgs; let W := sW n; let pV := srPos K (lg2 n) (fun i => (rx i).val)
    (srZRng K 1 A rx ∧ if ht : t.val < mArgs then srEqV K ⟨0, srK0⟩ rx (env0 ⟨t.val, ht⟩)
      else (rx (srLo ⟨0, srK0⟩)).val = 0 ∧ (rx (srHi ⟨0, srK0⟩)).val = 0) ↔
    (if _ : sTV W A 1 n pV = true then decide (wDig W pV 0 = (padStepArgs kArgs hn env0 t).val) else false) = true := by
  intro A K W pV; have hA1 : 1 ≤ A := Nat.le_trans (by decide) (sLay σ τ kArgs hn).1; have hDig := srDig_eq rx hV
  have hZF := srZR_wDig (ar := 1) (Nat.le_add_right A (sSB σ τ kArgs)) rx hDig
  have hV0 : (if ht : t.val < mArgs then srEqV K ⟨0, srK0⟩ rx (env0 ⟨t.val, ht⟩)
      else (rx (srLo ⟨0, srK0⟩)).val = 0 ∧ (rx (srHi ⟨0, srK0⟩)).val = 0) ↔
      wDig W pV 0 = (padStepArgs kArgs hn env0 t).val := by
    unfold padStepArgs; rw [hDig ⟨0, srK0⟩]; by_cases ht : t.val < mArgs <;> simp only [ht, ↓reduceDIte]
    · exact srV_iff hn ⟨0, srK0⟩ hV _
    · exact sr0_iff (K := K) (rep := rx) ⟨0, srK0⟩
  constructor
  · rintro ⟨hZR, hv⟩; have hd0 := hV0.mp hv; have hV' : sTV W A 1 n pV = true := by
      unfold sTV; rw [Bool.and_eq_true, finAllBool_iff, finAllBool_iff]
      exact ⟨fun i => decide_eq_true (by
          rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt), hd0]; exact (padStepArgs kArgs hn env0 t).isLt),
        fun m => by split_ifs with hm <;> [rfl; exact decide_eq_true (hZF.mp hZR m (Nat.le_of_not_lt hm))]⟩
    rw [dL hV']; exact decide_eq_true hd0
  · intro hw; by_cases hV' : sTV W A 1 n pV = true
    · rw [dL hV', decide_eq_true_eq] at hw
      have h2 := (finAllBool_iff (p := fun m : Fin A => if m.val < 1 then true else decide (wDig W pV m.val = 0))).mp
        ((Bool.and_eq_true _ _).mp hV').2
      exact ⟨hZF.mpr fun m hm => by have := h2 m; simp [Nat.not_lt_of_ge hm] at this; exact this, hV0.mpr hw⟩
    · rw [dR hV'] at hw; cases hw
private theorem srIn_iff {σ τ} (auxEmpty : Bool) (kArgs mArgs)
    {n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n)
    (hAuxE : auxEmpty = true → Aux = emptyStruct τ n) (env0 : Fin mArgs → Fin n)
    (rx : Fin (2 * sK σ τ kArgs) → Fin n) (hV : srVR (sK σ τ kArgs) n rx) :
    let hB := sLay σ τ kArgs hn; let K := sK σ τ kArgs
    srInCond auxEmpty kArgs mArgs hB.2.2.2.2.1 hB.2.2.2.2.2.1 hB.1 S Aux env0 rx ↔
    encodeStepWord σ τ kArgs hn S Aux (padStepArgs kArgs hn env0)
      ⟨srPos K (lg2 n) (fun i => (rx i).val), srPos_ltN rx hV⟩ = true := by
  intro hB K; obtain ⟨_, _, hTS, _, hArS, hArT, _, _, _, _, _, _, _⟩ := hB
  let A := sA σ τ; let S_bits := sSB σ τ kArgs; let W := sW n
  let posVal := srPos K (lg2 n) (fun i => (rx i).val); obtain ⟨hLowS0, hS0Low, hS0Iff⟩ := srS0_props hn rx hV
  have hSltFn : ∀ slot : Fin (sTS σ τ kArgs), slot.val < 2 ^ S_bits := fun slot => Nat.lt_trans slot.isLt hTS
  change _ ↔ encSWB σ τ kArgs n S Aux (padStepArgs kArgs hn env0) posVal = true; constructor
  · rintro ⟨slot, hM, hBr⟩; obtain ⟨hVB, hSEq⟩ := (srSlot_iff hn rx hV slot.val (hSltFn slot)).mp hM
    by_cases h0 : slot.val = 0
    · unfold encSWB; rw [dL (hS0Low hVB (hSEq.trans h0)), decide_eq_true_eq]
      simp only [h0, ↓reduceDIte] at hBr; exact (hS0Iff (h0 ▸ hM)).mp hBr
    · have hNL : ¬ posVal < 2 ^ (A * W) := fun hlt => h0 (hSEq.symm.trans (hLowS0 hlt).1)
      by_cases hR : slot.val < 1 + σ.numRels
      · simp only [h0, hR, ↓reduceDIte] at hBr;
        let r : Fin σ.numRels := ⟨slot.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) hR⟩
        rw [(encSWB_cases hNL hVB).1 r (hSEq.trans (Nat.add_sub_cancel' (Nat.pos_of_ne_zero h0)).symm)]
        exact (srRel_iff hn (le_trans (arity_le_maxRelArity σ r) hArS) rx hV (S.rel r)).mp hBr
      · by_cases hJ : slot.val < 1 + σ.numRels + τ.numRels
        · simp only [h0, hR, hJ, ↓reduceDIte] at hBr;
          let j : Fin τ.numRels := ⟨slot.val - (1 + σ.numRels), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hR) hJ⟩
          rw [(encSWB_cases hNL hVB).2.1 j (hSEq.trans (Nat.add_sub_cancel' (Nat.le_of_not_lt hR)).symm)]
          cases auxEmpty with
          | true => cases hBr
          | false => exact (srRel_iff hn (le_trans (arity_le_maxRelArity τ j) hArT) rx hV (Aux.rel j)).mp hBr
        · simp only [h0, hR, hJ, ↓reduceDIte] at hBr; let t : Fin kArgs := ⟨slot.val - (1 + σ.numRels + τ.numRels),
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hJ) slot.isLt⟩
          rw [(encSWB_cases hNL hVB).2.2 t (hSEq.trans (Nat.add_sub_cancel' (Nat.le_of_not_lt hJ)).symm)]
          exact (srT_iff hn env0 rx hV t).mp hBr
  · intro hw; by_cases hLow : posVal < 2 ^ (A * W)
    · rw [show encSWB σ τ kArgs n S Aux (padStepArgs kArgs hn env0) posVal = decide (posVal < n) from
        by unfold encSWB; rw [dL hLow], decide_eq_true_eq] at hw
      have hM0 := (srSlot_iff hn rx hV 0 (Nat.two_pow_pos S_bits)).mpr (hLowS0 hLow).symm
      exact ⟨⟨0, Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _⟩, hM0,
        by simp only [↓reduceDIte]; exact (hS0Iff hM0).mpr hw⟩
    · unfold encSWB at hw; rw [dR hLow] at hw
      by_cases hNV : sSV W A S_bits posVal = false; · rw [dL hNV] at hw; cases hw
      · rw [dR hNV] at hw; have hVB : sSV W A S_bits posVal = true := Bool.eq_true_of_not_eq_false hNV
        set s := sSO W A S_bits posVal; have hs0 : s ≠ 0 := fun h => hLow (hS0Low hVB h)
        by_cases hR : 1 ≤ s ∧ s < 1 + σ.numRels
        · rw [dL hR] at hw; let r : Fin σ.numRels := ⟨s - 1, Nat.sub_lt_left_of_lt_add hR.1 hR.2⟩
          have hs : s < sTS σ τ kArgs :=
              Nat.lt_of_lt_of_le hR.2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          refine ⟨⟨s, hs⟩, (srSlot_iff hn rx hV s (hSltFn ⟨s, hs⟩)).mpr ⟨hVB, rfl⟩, ?_⟩
          simp only [hs0, hR.2, ↓reduceDIte]
          exact (srRel_iff hn (le_trans (arity_le_maxRelArity σ r) hArS) rx hV (S.rel r)).mpr
            (relSlot_dite_congr r (Fin.ext rfl) ▸ hw)
        · rw [dR hR] at hw; by_cases hJ : 1 + σ.numRels ≤ s ∧ s < 1 + σ.numRels + τ.numRels
          · rw [dL hJ] at hw; let j : Fin τ.numRels := ⟨s - (1 + σ.numRels), Nat.sub_lt_left_of_lt_add hJ.1 hJ.2⟩
            have hRel := (srRel_iff hn (le_trans (arity_le_maxRelArity τ j) hArT) rx hV (Aux.rel j)).mpr
              (relSlot_dite_congr j (Fin.ext rfl) ▸ hw)
            have hs : s < sTS σ τ kArgs := Nat.lt_of_lt_of_le hJ.2 (Nat.le_add_right _ _)
            refine ⟨⟨s, hs⟩, (srSlot_iff hn rx hV s (hSltFn ⟨s, hs⟩)).mpr ⟨hVB, rfl⟩, ?_⟩
            simp only [hs0, Nat.not_lt_of_ge hJ.1, hJ.2, ↓reduceDIte]; cases auxEmpty with
            | true => obtain ⟨_, _, _, hE⟩ := hRel; rw [hAuxE rfl] at hE; simp [emptyStruct] at hE
            | false => exact hRel
          · rw [dR hJ] at hw; by_cases hT : 1 + σ.numRels + τ.numRels ≤ s ∧ s < 1 + σ.numRels + τ.numRels + kArgs
            · rw [dL hT] at hw; refine ⟨⟨s, hT.2⟩, (srSlot_iff hn rx hV s (hSltFn ⟨s, hT.2⟩)).mpr ⟨hVB, rfl⟩, ?_⟩
              simp only [hs0, Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) hT.1),
                Nat.not_lt_of_ge hT.1, ↓reduceDIte]
              exact (srT_iff hn env0 rx hV ⟨s - (1 + σ.numRels + τ.numRels),
                Nat.sub_lt_left_of_lt_add hT.1 hT.2⟩).mpr hw
            · rw [dR hT] at hw; cases hw
private theorem mul_idx_lt {K m} (i : Fin m) {t} (ht : t < 2 * K) : i.val * (2 * K) + t < m * (2 * K) := by
  have := Nat.mul_le_mul_right (2 * K) (Nat.succ_le_of_lt i.isLt); rw [Nat.succ_mul] at this; omega
private def srSlice (K m : Nat) {n : Nat} (r : Fin (m * (2 * K)) → Fin n) (i : Fin m) : Fin (2 * K) → Fin n :=
  fun idx => r ⟨i.val * (2 * K) + idx.val, mul_idx_lt i idx.isLt⟩
private def srPush (K m : Nat) {n : Nat} (r : Fin (m * (2 * K)) → Fin n) (v : Fin (2 * K) → Fin n) :
    Fin ((m + 1) * (2 * K)) → Fin n := fun idx => if h : idx.val < m * (2 * K) then r ⟨idx.val, h⟩
  else v ⟨idx.val - m * (2 * K), by
    have hMul : (m + 1) * (2 * K) = m * (2 * K) + 2 * K := by rw [Nat.add_mul, Nat.one_mul]
    have hIdx := idx.isLt; omega⟩
private theorem srSlice_cS (K m) {n} (r : Fin (m * (2 * K)) → Fin n) (v : Fin (2 * K) → Fin n) (i : Fin m) :
    srSlice K (m + 1) (srPush K m r v) i.castSucc = srSlice K m r i :=
  funext fun idx => by unfold srSlice srPush; simp [mul_idx_lt i idx.isLt]
private theorem srSlice_last (K m) {n} (r : Fin (m * (2 * K)) → Fin n) (v : Fin (2 * K) → Fin n) :
    srSlice K (m + 1) (srPush K m r v) (Fin.last m) = v := funext fun _ => by unfold srSlice srPush; simp [Fin.last]
private theorem srVal_push (K m) {n} (r : Fin (m * (2 * K)) → Fin n) (v : Fin (2 * K) → Fin n)
    (hE : ∀ i : Fin m, srVR K n (srSlice K m r i)) (hv : srVR K n v) : ∀ i : Fin (m + 1),
    srVR K n (srSlice K (m + 1) (srPush K m r v) i) := fun i => by
  cases i using Fin.lastCases with
  | last => rw [srSlice_last]; exact hv | cast j => rw [srSlice_cS]; exact hE j
private theorem srFO_push {K m n} (_hn : 2 ≤ n) N (hLt : ∀ r, srVR K n r → srPos K (lg2 n) (fun i => (r i).val) < N)
    (r : Fin (m * (2 * K)) → Fin n) (v : Fin (2 * K) → Fin n) (hE : ∀ i, srVR K n (srSlice K m r i)) (hv : srVR K n v) :
    (fun i : Fin (m + 1) => (⟨srPos K (lg2 n) (fun t => (srSlice K (m + 1) (srPush K m r v) i t).val),
    hLt _ (srVal_push K m r v hE hv i)⟩ : Fin N)) = snocEnv (fun i => ⟨srPos K (lg2 n) (fun t =>
    (srSlice K m r i t).val), hLt _ (hE i)⟩) ⟨srPos K (lg2 n) (fun t => (v t).val), hLt _ hv⟩ :=
  funext fun i => by cases i using Fin.lastCases with | last => simp [srSlice_last] | cast j => simp [srSlice_cS]
private def srPairM (K mA m : Nat) (x y : Fin m) : Fin (2 * K + 2 * K) → Fin (mA + m * (2 * K)) := fun idx =>
  if h : idx.val < 2 * K then finR mA ⟨x.val * (2 * K) + idx.val, mul_idx_lt x h⟩
  else finR mA ⟨y.val * (2 * K) + (idx.val - 2 * K), mul_idx_lt y (by omega)⟩
private theorem srPair_eq {K mA m n} (e : Fin mA → Fin n) (r : Fin (m * (2 * K)) → Fin n) (x y : Fin m) :
    (fun i : Fin (2 * K) => appendEnv e r (srPairM K mA m x y (finL i))) = srSlice K m r x ∧
    (fun i : Fin (2 * K) => appendEnv e r (srPairM K mA m x y (finR (2 * K) i))) = srSlice K m r y :=
  ⟨funext fun i => by dsimp [srPairM]; rw [dL (c := (finL i).val < 2 * K) i.isLt, appendEnv_finR]; rfl,
  funext fun i => by
     dsimp [srPairM]; rw [dR (c := (finR (2 * K) i).val < 2 * K) (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
       appendEnv_finR]
     exact congrArg r (Fin.ext (by dsimp [finR]; omega))⟩
private def srPushM (K mA m' : Nat) : Fin (mA + (m' + 1) * (2 * K)) → Fin ((mA + m' * (2 * K)) + 2 * K) := fun idx =>
  if h : idx.val < mA then finL (finL ⟨idx.val, h⟩)
  else if h2 : idx.val - mA < m' * (2 * K) then finL (finR mA ⟨idx.val - mA, h2⟩)
  else finR (mA + m' * (2 * K)) ⟨idx.val - mA - m' * (2 * K), by
    have hMul : (m' + 1) * (2 * K) = m' * (2 * K) + 2 * K := by rw [Nat.add_mul, Nat.one_mul]
    have := idx.isLt; omega⟩
private theorem srPush_eq {K mA m' n} (e : Fin mA → Fin n) (r : Fin (m' * (2 * K)) → Fin n) (v : Fin (2 * K) → Fin n) :
    (fun idx => appendEnv (appendEnv e r) v (srPushM K mA m' idx)) = appendEnv e (srPush K m' r v) := funext fun idx =>
  by
  unfold srPushM; by_cases h : idx.val < mA
  · simp only [h, ↓reduceDIte, appendEnv_finL]; unfold appendEnv; simp [h]
  · by_cases h2 : idx.val - mA < m' * (2 * K)
    · simp only [h, h2, ↓reduceDIte, appendEnv_finL, appendEnv_finR]; unfold appendEnv srPush; simp [h, h2]
    · simp only [h, h2, ↓reduceDIte, appendEnv_finR]; unfold appendEnv srPush; simp [h, h2]
private def srVFin (K mA m : Nat) (x : Fin m) (t : Fin (2 * K)) : Fin (mA + m * (2 * K)) :=
  finR mA ⟨x.val * (2 * K) + t.val, mul_idx_lt x t.isLt⟩
private theorem dynConfig_zeroFn_eta {τ} {n} (A : DynConfig τ zeroFnSchema n) :
    (⟨A.rels, zFn⟩ : DynConfig τ zeroFnSchema n) = A := by cases A; congr; funext f; exact Fin.elim0 f
private theorem srQ_iff {σ τ} (kArgs n) (hn : 2 ≤ n)
    (P : (Fin (2 * sK σ τ kArgs) → Fin n) → Prop) (Q : Fin (stepWordLen σ τ kArgs n) → Prop)
    (hB : ∀ v (hv : srVR (sK σ τ kArgs) n v),
    P v ↔ Q ⟨srPos (sK σ τ kArgs) (lg2 n) (fun i => (v i).val), srPos_ltN v hv⟩) :
    ((∃ v, srVR (sK σ τ kArgs) n v ∧ P v) ↔ ∃ pos, Q pos) ∧ ((∀ v, srVR (sK σ τ kArgs) n v → P v) ↔ ∀ pos, Q pos) :=
  let K := sK σ τ kArgs
  let mk (pos : Fin (stepWordLen σ τ kArgs n)) : Σ' v, srVR K n v := ⟨srOfP K hn pos.val, srOfPV K hn pos.val⟩
  have hm : ∀ pos, (⟨srPos K (lg2 n) (fun i => ((mk pos).1 i).val),
    srPos_ltN _ (mk pos).2⟩ : Fin (stepWordLen σ τ kArgs n)) = pos := fun pos => Fin.ext (srPos_OfP K hn pos.isLt)
  ⟨⟨fun ⟨v, hv, hp⟩ => ⟨_, (hB v hv).mp hp⟩, fun ⟨pos, hq⟩ => ⟨(mk pos).1, (mk pos).2,
    (hB _ (mk pos).2).mpr ((hm pos).symm ▸ hq)⟩⟩,
   ⟨fun hall pos => hm pos ▸ (hB _ (mk pos).2).mp (hall _ (mk pos).2), fun hall v hv => (hB v hv).mpr (hall _)⟩⟩
private theorem fo2dyn_lift {σ τ} (K mArgs m')
    (dφ : DynFormula σ τ zeroFnSchema 0 true true (mArgs + (m' + 1) * (2 * K))) :
    DF σ τ ((mArgs + m' * (2 * K)) + 2 * K) (fun n hn S Aux' env => dφ.eval (p2 hn) S ⟨Aux', zFn⟩
        (constVal n (p2 hn)) (fun idx => env (srPushM K mArgs m' idx)) = true) :=
  ⟨dφ.rename (srPushM K mArgs m'), fun _ _ _ _ _ => by simp only [DynFormula.eval_rename, dynConfig_zeroFn_eta]⟩
private theorem fo2dyn_gen {σ τ} (auxEmpty : Bool) (kArgs mArgs)
    (hArS : maxRelArity σ ≤ sA σ τ) (hArT : maxRelArity τ ≤ sA σ τ) (hA2 : 2 ≤ sA σ τ) (hK3 : 3 ≤ sK σ τ kArgs) :
    ∀ {m} (φ : FOForm m), ∃ dynφ : DynFormula σ (if auxEmpty then zeroRelSchema else τ) zeroFnSchema 0 true true
      (mArgs + m * (2 * sK σ τ kArgs)), ∀ {n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n)
        (Aux' : FinStruct (if auxEmpty then zeroRelSchema else τ) n),
        srAux auxEmpty Aux' = Aux → (auxEmpty = true → Aux = emptyStruct τ n) →
        ∀ (env0 : Fin mArgs → Fin n) (repEnv : Fin (m * (2 * sK σ τ kArgs)) → Fin n) (hValid : ∀ i : Fin m,
          srVR (sK σ τ kArgs) n (srSlice (sK σ τ kArgs) m repEnv i)),
        let K := sK σ τ kArgs; let fEnv : Fin m → Fin (stepWordLen σ τ kArgs n) := fun i =>
          ⟨srPos K (lg2 n) (fun t => (srSlice K m repEnv i t).val), srPos_ltN _ (hValid i)⟩
        dynφ.eval (p2 hn) S ⟨Aux', zFn⟩ (constVal n (p2 hn)) (appendEnv env0 repEnv) = true
          ↔ evalFO (encodeStepWord σ τ kArgs hn S Aux (padStepArgs kArgs hn env0)) fEnv φ = true := by
              let K := sK σ τ kArgs; let τ' := if auxEmpty then zeroRelSchema else τ; intro m φ; induction φ with
  | @input m' x =>
      let idxM : Fin (mArgs + 2 * K) → Fin (mArgs + m' * (2 * K)) := fun i =>
        if h : i.val < mArgs then finL ⟨i.val, h⟩
        else srVFin K mArgs m' x ⟨i.val - mArgs, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
      obtain ⟨dφ, hD⟩ := (srIn_DF auxEmpty kArgs mArgs hArS hArT hA2).comp idxM
      refine ⟨dφ, fun hn S Aux Aux' hA' hAE e r hV => (hD _ hn S ⟨Aux', zFn⟩ (appendEnv e r)).trans ?_⟩
      have hL : (fun i : Fin mArgs => appendEnv e r (idxM (finL i))) = e := funext fun i =>
          by dsimp only [idxM, finL]; simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]; exact appendEnv_finL e r _
      have hR : (fun i : Fin (2 * K) => appendEnv e r (idxM (finR mArgs i))) = srSlice K m' r x := funext fun i => by
        simp only [idxM, finR, Fin.val_natAdd, show ¬ mArgs + i.val < mArgs by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]; exact appendEnv_finR e r _
      dsimp; rw [hL, hR, hA']; exact srIn_iff auxEmpty kArgs mArgs hn S Aux hAE e (srSlice K m' r x) (hV x)
  | @eq m' x y =>
      obtain ⟨dφ, hD⟩ := DynFODef.finAll (σ := σ) (τ := τ') _ fun t : Fin (2 * K) =>
        DynFODef.eq (srVFin K mArgs m' x t) (srVFin K mArgs m' y t)
      refine ⟨dφ, fun hn S _ _ _ _ e r hV => ?_⟩
      rw [hD _ hn S ⟨_, zFn⟩ (appendEnv e r)]; simp only [srVFin, appendEnv_finR]; unfold evalFO; rw [decide_eq_true_eq]
      exact ⟨fun h => Fin.ext (congrArg (fun q => srPos K (Nat.log2 (_ - 1)) fun t => (q t).val) (funext fun t => h t)),
        fun h t => congrFun (srPos_inj (hV x) (hV y) (congrArg Fin.val h)) t⟩
  | @lt m' x y =>
      obtain ⟨dφ, hD⟩ := (srLt_DF (σ := σ) (τ := τ') K K (Nat.le_refl K)).comp (srPairM K mArgs m' x y)
      exact ⟨dφ, fun hn S _ _ _ _ e r hV => by
        rw [hD _ hn S ⟨_, zFn⟩ (appendEnv e r)]; obtain ⟨hx, hy⟩ := srPair_eq (K := K) e r x y
        dsimp; rw [congrArg (fun f i => (f i).val) hx, congrArg (fun f i => (f i).val) hy]
        unfold evalFO; rw [decide_eq_true_eq]; exact srLt_iff (hV x) (hV y)⟩
  | @bit m' x y =>
      obtain ⟨dφ, hD⟩ := (srBit_DF K hK3).comp (srPairM K mArgs m' x y)
      exact ⟨dφ, fun hn S _ _ _ _ e r hV => by
        rw [hD _ hn S ⟨_, zFn⟩ (appendEnv e r)]; obtain ⟨hx, hy⟩ := srPair_eq (K := K) e r x y
        dsimp; rw [hx, hy]; exact srBit_iff hn hK3 (hV x) (hV y)⟩
  | const b => exact ⟨.boolConst b, fun _ _ _ _ _ _ _ _ => by simp [DynFormula.eval, evalFO]⟩
  | not _ ih => obtain ⟨d, h⟩ := ih; exact ⟨.not d, fun hn S A A' ha hb e r hv => by
      simp only [DynFormula.eval, evalFO, Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr (h hn S A A' ha hb e r hv)⟩
  | and _ _ i1 i2 => obtain ⟨d1, h1⟩ := i1; obtain ⟨d2, h2⟩ := i2; exact ⟨.and d1 d2, fun hn S A A' ha hb e r hv => by
      simp only [DynFormula.eval, evalFO, Bool.and_eq_true]
      exact and_congr (h1 hn S A A' ha hb e r hv) (h2 hn S A A' ha hb e r hv)⟩
  | or _ _ i1 i2 => obtain ⟨d1, h1⟩ := i1; obtain ⟨d2, h2⟩ := i2; exact ⟨.or d1 d2, fun hn S A A' ha hb e r hv => by
      simp only [DynFormula.eval, evalFO, Bool.or_eq_true]
      exact or_congr (h1 hn S A A' ha hb e r hv) (h2 hn S A A' ha hb e r hv)⟩
  | @ex m' _ ih =>
      obtain ⟨dφ, hφ⟩ := ih
      obtain ⟨dynEx, hEx⟩ := DynFODef.exTuple (((srVal_DF K).comp (finR _)).and (fo2dyn_lift K mArgs m' dφ))
      exact ⟨dynEx, fun hn S Aux Aux' hA' hAE e r hV => by
        rw [hEx _ hn S ⟨Aux', zFn⟩ (appendEnv e r)]; dsimp [evalFO]; rw [finAnyBool_iff]
        simp only [appendEnv_finR]; exact (srQ_iff kArgs _ hn _ _ fun v hv => by
          rw [srPush_eq, ← srFO_push (K := K) hn _ (fun _ hr => srPos_ltN _ hr) r v hV hv]
          exact hφ hn S Aux Aux' hA' hAE e _ (srVal_push K m' r v hV hv)).1⟩
  | @all m' _ ih =>
      obtain ⟨dφ, hφ⟩ := ih
      obtain ⟨dynAll, hAll⟩ := DynFODef.allTuple (((srVal_DF K).comp (finR _)).imp (fo2dyn_lift K mArgs m' dφ))
      exact ⟨dynAll, fun hn S Aux Aux' hA' hAE e r hV => by
        rw [hAll _ hn S ⟨Aux', zFn⟩ (appendEnv e r)]; dsimp [evalFO]; rw [finAllBool_iff]
        simp only [appendEnv_finR]; exact (srQ_iff kArgs _ hn _ _ fun v hv => by
          rw [srPush_eq, ← srFO_push (K := K) hn _ (fun _ hr => srPos_ltN _ hr) r v hV hv]
          exact hφ hn S Aux Aux' hA' hAE e _ (srVal_push K m' r v hV hv)).2⟩
private theorem fo2dyn_lang {σ τ} (auxEmpty : Bool) (kArgs mArgs) (L : WordLang) (hL : InDlogtimeAC0 L) :
    ∃ dynφ : DynFormula σ (if auxEmpty then zeroRelSchema else τ) zeroFnSchema 0 true true mArgs,
    ∀ {n} (hn : 2 ≤ n) (S : FinStruct σ n) (Aux : FinStruct τ n)
    (Aux' : FinStruct (if auxEmpty then zeroRelSchema else τ) n),
    srAux auxEmpty Aux' = Aux → (auxEmpty = true → Aux = emptyStruct τ n) → ∀ (env0 : Fin mArgs → Fin n),
    dynφ.eval (p2 hn) S ⟨Aux', zFn⟩ (constVal n (p2 hn)) env0 =
    L (stepWordLen σ τ kArgs n) (encodeStepWord σ τ kArgs hn S Aux (padStepArgs kArgs hn env0)) := by
  obtain ⟨foSent, hFO⟩ := (bis90_dlogtimeAC0_iff_foBit L).mp hL
  have hArS : maxRelArity σ ≤ sA σ τ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 2 _)
  have hArT : maxRelArity τ ≤ sA σ τ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 2 _)
  have hA2 : 2 ≤ sA σ τ := Nat.le_max_left 2 _; have hK3 : 3 ≤ sK σ τ kArgs :=
      by dsimp [sK, sSB, sA]; have := Nat.le_max_left 2 (max (maxRelArity σ) (maxRelArity τ)); omega
  obtain ⟨dφ, hdφ⟩ := fo2dyn_gen (σ := σ) (τ := τ) auxEmpty kArgs mArgs hArS hArT hA2 hK3 foSent
  refine ⟨dφ.rename fun i : Fin (mArgs + 0 * (2 * sK σ τ kArgs)) => ⟨i.val, by omega⟩,
    fun {n} hn S Aux Aux' hAux' hAuxE env0 => ?_⟩
  let nilRep : Fin (0 * (2 * sK σ τ kArgs)) → Fin n := fun i => Fin.elim0 ⟨i.val, by omega⟩
  rw [Bool.eq_iff_iff, DynFormula.eval_rename, show (fun i : Fin (mArgs + 0 * (2 * sK σ τ kArgs)) =>
      env0 ⟨i.val, by omega⟩) =
    appendEnv env0 nilRep from funext fun i => by simp [appendEnv, show i.val < mArgs by omega]]
  have hBase := hdφ hn S Aux Aux' hAux' hAuxE env0 nilRep (fun i => Fin.elim0 ⟨i.val, by omega⟩)
  dsimp at hBase; rw [show (fun i : Fin 0 => _) = emptyEnv _ from funext fun i => Fin.elim0 i,
    hFO _ (Nat.le_trans (by decide) (sLay σ τ kArgs hn).2.2.2.2.2.2.2.2.2.2.2.1)] at hBase
  exact hBase
/-- **Reverse Inclusion (`DynAC⁰ ⊆ DynFO`):** Every `DynAC0Program` is simulated by a relational `DynFO` program. -/
theorem dynAC0_subset_dynFO {σ : RelSchema} {qArity : Nat} {prob : DynProblem σ qArity}
    (h : InDynAC0 prob) : InDynFO prob := by
  classical
  obtain ⟨P, hM⟩ := h; let kMax := stepKMax σ P.τ qArity
  let iC j := fo2dyn_lang (σ := σ) (τ := P.τ) true kMax (P.τ.arity j) (P.initRel j) (P.initRel_ac0 j)
  let uC op r j := fo2dyn_lang (σ := σ) (τ := P.τ) false kMax (P.τ.arity j + σ.arity r)
    (P.updRel op r j) (P.updRel_ac0 op r j)
  let qC := fo2dyn_lang (σ := σ) (τ := P.τ) false kMax qArity P.query P.query_ac0
  let P_fo : DynProgram σ qArity true true := ⟨P.τ, zeroFnSchema, 0, fun j => (iC j).choose, fun f => Fin.elim0 f,
    fun op r j => (uC op r j).choose, fun _ _ f => Fin.elim0 f, qC.choose⟩
  refine ⟨P_fo, rfl, rfl, fun n hn tr htr q => ?_⟩
  have hAuxMk : ∀ Aux : DynConfig P.τ zeroFnSchema n, Aux = ⟨Aux.rels, zFn⟩ := fun A => by
    cases A; congr; funext f; exact Fin.elim0 f
  have hInv : (P_fo.runTrace (p2 hn) tr).1 = (P.runTrace hn tr).1
    ∧ (P_fo.runTrace (p2 hn) tr).2.rels = (P.runTrace hn tr).2 := by
        clear htr; induction tr using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, ?_⟩; ext j xs; dsimp only [DynProgram.runTrace, List.foldl_nil, DynProgram.initConfig,
          DynAC0Program.runTrace, DynAC0Program.initConfig, P_fo]
        simpa using (iC j).choose_spec hn (emptyStruct σ n) (emptyStruct P.τ n) (emptyStruct zeroRelSchema n) rfl
          (fun _ => rfl) xs
    | append_singleton tr u ih =>
        obtain ⟨hS, hA⟩ := ih; let rt := P_fo.runTrace (p2 hn) tr
        rw [DynProgram.runTrace_snoc, show P.runTrace hn (tr ++ [u]) = let st := P.runTrace hn tr
          (applyUpdate st.1 u, P.stepConfig hn st.1 st.2 u) by simp [DynAC0Program.runTrace, List.foldl_append]]
        refine ⟨ by dsimp; rw [hS], ?_⟩; ext j xs; dsimp only [DynProgram.stepConfig, DynAC0Program.stepConfig]
        rw [← hS, ← hA]; dsimp only [P_fo]; have hSp := (uC u.op u.relIdx j).choose_spec hn rt.1 rt.2.rels rt.2.rels rfl
          (fun hc => False.elim (Bool.false_ne_true hc)) (appendEnv xs u.args)
        rw [← hAuxMk rt.2] at hSp; exact hSp
  let rt := P_fo.runTrace (p2 hn) tr
  have hQ := qC.choose_spec hn rt.1 rt.2.rels rt.2.rels rfl (fun hc => False.elim (Bool.false_ne_true hc)) q
  rw [← hAuxMk rt.2] at hQ
  change P_fo.query.eval (by omega) (P_fo.runTrace (by omega) tr).1 (P_fo.runTrace (by omega) tr).2
    (constVal n (by omega)) q = _
  dsimp only [P_fo]; rw [hQ, hInv.1, hInv.2]; exact hM n hn tr htr q
/-- **`DynFO = DynAC⁰` (`dynFO_iff_dynAC0`):** Dynamic first-order programs coincide with dynamic `DLOGTIME`-AC⁰. -/
theorem dynFO_iff_dynAC0 {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity) :
    InDynFO prob ↔ InDynAC0 prob := ⟨dynFO_subset_dynAC0, dynAC0_subset_dynFO⟩
/-! ## Section 3: Dynamic vs. Static Separation (`PARITY ∈ DynProp ⊆ DynFO = DynAC⁰`) -/
/-- Unary-set schema for dynamic `PARITY`: one unary predicate `A(x)`. -/
abbrev paritySetSchema : RelSchema where numRels := 1; arity _ := 1
/-- Single `0`-ary Boolean auxiliary relation schema tracking total parity. -/
abbrev parityAuxSchema : RelSchema where numRels := 1; arity _ := 0
private abbrev parityIn0 : Fin paritySetSchema.numRels := ⟨0, Nat.zero_lt_one⟩
private abbrev parityOut0 : Fin parityAuxSchema.numRels := ⟨0, Nat.zero_lt_one⟩
/-- Exact parity fold of a Boolean predicate over `Fin n`. -/
def parityFinBool (n : Nat) (f : Fin n → Bool) : Bool := (List.finRange n).foldl (fun acc x => xor acc (f x)) false
/-- Exact dynamic `PARITY` specification on `FinStruct paritySetSchema n`. -/
def parityStructBool (n : Nat) (S : FinStruct paritySetSchema n) : Bool :=
  parityFinBool n fun x => S.rel parityIn0 fun _ => x
/-- Dynamic `PARITY` problem over `paritySetSchema`. -/
def dynParityProblem : DynProblem paritySetSchema 0 := totalDynProblem fun n S _ => parityStructBool n S
private theorem teq1 {n} (x : Fin n) (args : RelTuple n 1) :
    tupleEqBool (fun _ : Fin 1 => x) args = decide (x = args 0) := by
  rw [Bool.eq_iff_iff, tupleEqBool_iff, decide_eq_true_eq]
  exact ⟨fun h => congrFun h 0, fun hx => funext fun k =>
      by have hk : k = 0 := Fin.ext (by have := k.isLt; omega); rw [hk, hx]⟩
private theorem par_xor_init {α : Type} (xs : List α) (f : α → Bool) (b : Bool) :
    xs.foldl (fun acc x => xor acc (f x)) b = xor b (xs.foldl (fun acc x => xor acc (f x)) false) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]; rw [ih (xor b (f x)), ih (xor false (f x)), Bool.false_xor, Bool.xor_assoc]
private theorem par_xor_congr {α : Type} (f g : α → Bool) : ∀ (xs : List α) (init : Bool), (∀ y ∈ xs, g y = f y) →
    xs.foldl (fun acc x => xor acc (g x)) init = xs.foldl (fun acc x => xor acc (f x)) init
  | [], _, _ => rfl
  | x :: xs, _, h => by
      simp only [List.foldl_cons, h x List.mem_cons_self]
      exact par_xor_congr f g xs _ fun y hy => h y (List.mem_cons_of_mem x hy)
private theorem par_xor_tog {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (a : α), a ∈ xs → ∀ (f g : α → Bool), (∀ y, y ≠ a → g y = f y) →
    xs.foldl (fun acc x => xor acc (g x)) false = xor (xor (f a) (g a)) (xs.foldl (fun acc x => xor acc (f x)) false)
  | [], _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hnd, a, ha, f, g, hne => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd; simp only [List.foldl_cons, Bool.false_xor]
      rw [par_xor_init xs g, par_xor_init xs f]; by_cases hax : a = x
      · subst hax; rw [par_xor_congr f g xs false fun y hy => hne y fun hc => hx_nin (hc ▸ hy)]
        cases f a <;> cases g a <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> decide
      · have hax' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hax
        rw [hne x (fun hc => hax hc.symm), par_xor_tog xs hxs_nd a hax' f g hne]
        cases f x <;> cases f a <;> cases g a <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> decide
/-- Explicit `DynProp` program maintaining `PARITY` via a single `0`-ary Boolean auxiliary flag. -/
def dynParityProg : DynProgram paritySetSchema 0 false false :=
  { τ := parityAuxSchema, fnσ := zeroFnSchema, nConsts := 0, initRel := fun _ => .boolConst false
    initFn := fun f => Fin.elim0 f, updFn := fun _ _ f => Fin.elim0 f, query := .auxRel parityOut0 Fin.elim0
    updRel := fun op _ _ =>
      let par : DynFormula paritySetSchema parityAuxSchema zeroFnSchema 0 false false 1 := .auxRel parityOut0 Fin.elim0
      let mem : DynFormula paritySetSchema parityAuxSchema zeroFnSchema 0 false false 1 :=
        .inRel parityIn0 fun _ => .var ⟨0, Nat.zero_lt_one⟩
      match op with
      | .insert => .or (.and par mem) (.and (.not par) (.not mem))
      | .delete => .or (.and par (.not mem)) (.and (.not par) mem) }
private theorem updPar {n} (S : FinStruct paritySetSchema n)
    (u : DynUpdate paritySetSchema n) (x : Fin n) : (applyUpdate S u).rel parityIn0 (fun _ => x) =
    if x = u.args 0 then (u.op == .insert) else S.rel parityIn0 (fun _ => x) := by
  rcases u with ⟨op, ⟨ridx, hr0⟩, args⟩; have hrZ : ridx = 0 := (by change ridx < 1 at hr0; omega)
  subst hrZ; unfold applyUpdate; simp only [teq1]
  exact ite_congr decide_eq_true_eq (fun _ => by cases op <;> rfl) (fun _ => rfl)
private theorem par_step_val {n} (hn : 0 < n) (S : FinStruct paritySetSchema n)
    (Aux : DynConfig parityAuxSchema zeroFnSchema n) (u : DynUpdate paritySetSchema n) :
    (dynParityProg.stepConfig hn S Aux u).rels.rel parityOut0 Fin.elim0 =
      let p := Aux.rels.rel parityOut0 Fin.elim0; let m := S.rel parityIn0 (fun _ => u.args 0)
      match u.op with | .insert => (p && m) || (!p && !m) | .delete => (p && !m) || (!p && m) := by
  rcases u with ⟨op, ⟨ridx, hr0⟩, args⟩; have hrZ : ridx = 0 := by have : ridx < 1 := hr0; omega
  subst hrZ; dsimp only [DynProgram.stepConfig, dynParityProg]
  have hPar0 : (fun i : Fin 0 => DynTerm.eval hn Aux.fns (constVal (nConsts := 0) n hn)
      (appendEnv (Fin.elim0 : Fin 0 → Fin n) args) (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
  have hMem : (fun _ : Fin 1 => appendEnv Fin.elim0 args ⟨0, Nat.zero_lt_one⟩) = fun _ => args 0 := rfl
  cases op <;> simp only [DynFormula.eval, DynTerm.eval] <;> rw [hPar0, hMem]
private theorem par_run_inv {n} (hn : 0 < n) (tr : List (DynUpdate paritySetSchema n)) :
    (dynParityProg.runTrace hn tr).1 = applyTrace (emptyStruct paritySetSchema n) tr ∧
    (dynParityProg.runTrace hn tr).2.rels.rel parityOut0 Fin.elim0 = parityStructBool n
    (dynParityProg.runTrace hn tr).1 := by
  induction tr using List.reverseRecOn with
  | nil => refine ⟨rfl, (by
      have hf : ∀ (xs : List (Fin n)) (b : Bool), xs.foldl (fun acc _ => xor acc false) b = b := fun xs => by
        induction xs with | nil => intro _; rfl | cons _ _ ih => intro b; simp
      exact (hf (List.finRange n) false).symm)⟩
  | append_singleton tr u ih =>
      obtain ⟨hS, hP⟩ := ih; rw [DynProgram.runTrace_snoc, applyTrace, List.foldl_append, List.foldl_cons,
        List.foldl_nil]; dsimp
      let S := applyTrace (emptyStruct paritySetSchema n) tr; let Aux := (dynParityProg.runTrace hn tr).2
      let u0 := u.args 0
      have hP' : Aux.rels.rel parityOut0 Fin.elim0 = parityStructBool n S := by dsimp [Aux, S]; rwa [hS] at hP
      rw [show (dynParityProg.runTrace hn tr).1 = S from hS]; refine ⟨rfl, ?_⟩
      have hTog := par_xor_tog (List.finRange n) (List.nodup_finRange n) u0 (List.mem_finRange _)
        (fun x => S.rel parityIn0 fun _ => x) (fun x => (applyUpdate S u).rel parityIn0 fun _ => x)
        fun y hy => by rw [updPar]; dsimp; split_ifs with h <;> [exact absurd h hy; rfl]
      change (dynParityProg.stepConfig hn S Aux u).rels.rel parityOut0 Fin.elim0 = parityStructBool n (applyUpdate S u)
      rw [par_step_val hn S Aux u, hP']; unfold parityStructBool parityFinBool
      rw [hTog, show (applyUpdate S u).rel parityIn0 (fun _ => u0) = (u.op == .insert) by rw [updPar]; simp [u0]]
      cases u.op <;> cases (List.finRange n).foldl (fun acc x => xor acc (S.rel parityIn0 fun _ => x)) false <;>
        cases S.rel parityIn0 (fun _ => u0) <;> decide
private theorem dynParityProg_maintains : dynParityProg.Maintains dynParityProblem := fun n hn tr _ q => by
  have hn0 := p2 hn; have hInv := par_run_inv hn0 tr
  have hEval : dynParityProg.evalAt hn0 tr q = (dynParityProg.runTrace hn0 tr).2.rels.rel parityOut0 Fin.elim0 :=
      by unfold DynProgram.evalAt; dsimp [dynParityProg, DynFormula.eval]; congr 1; funext i; exact Fin.elim0 i
  rw [hEval, hInv.2, hInv.1]; rfl
/-- **`PARITY ∈ DynProp`:** Dynamic `PARITY` is maintained by quantifier-free, arithmetic-free `dynParityProg`. -/
theorem dynParity_in_dynProp : InDynProp dynParityProblem := ⟨dynParityProg, rfl, dynParityProg_maintains⟩
/-- **`PARITY ∈ DynFO`:** Dynamic `PARITY` belongs to `InDynFO`. -/
theorem dynParity_in_dynFO : InDynFO dynParityProblem := dynQF_subset_dynFO (dynProp_subset_dynQF dynParity_in_dynProp)
/-- **`PARITY ∈ DynAC⁰`:** Dynamic `PARITY` belongs to `InDynAC0`. -/
theorem dynParity_in_dynAC0 : InDynAC0 dynParityProblem := dynFO_subset_dynAC0 dynParity_in_dynFO
/-- **Dynamic vs. Static Separation (`dynFO_maintains_parity_beyond_static_foBit`):** `PARITY ∈ DynProp ⊆ DynFO`,
whereas statically `UniformityWithinNC1BIS90Atlas.parityWordLang ∉ FO[<, Bit] = DLOGTIME-AC⁰`. -/
theorem dynFO_maintains_parity_beyond_static_foBit :
    InDynProp dynParityProblem ∧ InDynFO dynParityProblem ∧ InDynAC0 dynParityProblem ∧
    ¬ InFOBit parityWordLang ∧ ¬ InDlogtimeAC0 parityWordLang :=
  ⟨dynParity_in_dynProp, dynParity_in_dynFO, dynParity_in_dynAC0,
   parityWordLang_not_in_foBit, parityWordLang_not_in_dlogtimeAC0⟩
/-- Concrete `decide` witness for `dynParityProg` over `Fin 4`: `{0, 1, 3}` has odd parity `true`. -/
theorem dynParity_witness_n4 :
    let tr : List (DynUpdate paritySetSchema 4) := [⟨.insert, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩⟩,
      ⟨.insert, ⟨0, by decide⟩, fun _ => ⟨2, by decide⟩⟩, ⟨.insert, ⟨0, by decide⟩, fun _ => ⟨3, by decide⟩⟩,
      ⟨.delete, ⟨0, by decide⟩, fun _ => ⟨2, by decide⟩⟩, ⟨.insert, ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩]
    dynParityProg.evalAt (by decide) tr Fin.elim0 = true ∧
    parityStructBool 4 (applyTrace (emptyStruct paritySetSchema 4) tr) = true :=
  ⟨(dynParityProg_maintains 4 (by decide) _ trivial Fin.elim0).trans (by decide), by decide⟩
/-! ## Section 4: Undirected Forest Reachability `∈ DynProp ⊆ DynFO = DynAC⁰` (Patnaik–Immerman '97) -/
/-- Directed binary graph signature `E(u, v)` interpreted symmetrically via `hasGraphEdge`. -/
abbrev graphSchema : RelSchema where numRels := 1; arity _ := 2
/-- Pair tuple helper `[u, v]` of type `RelTuple n 2`. -/
def edgePair {n : Nat} (u v : Fin n) : RelTuple n 2 := fun i => if i.val = 0 then u else v
@[simp] private theorem edgePair_zero {n : Nat} (u v : Fin n) : edgePair u v ⟨0, Nat.zero_lt_two⟩ = u := rfl
@[simp] private theorem edgePair_one {n : Nat} (u v : Fin n) : edgePair u v ⟨1, Nat.one_lt_two⟩ = v := rfl
private abbrev graphRel0 : Fin graphSchema.numRels := ⟨0, Nat.zero_lt_one⟩
/-- Symmetrized undirected edge predicate `E(u, v) ∨ E(v, u)`. -/
def hasGraphEdge {n : Nat} (S : FinStruct graphSchema n) (u v : Fin n) : Bool :=
  S.rel graphRel0 (edgePair u v) || S.rel graphRel0 (edgePair v u)
private theorem hasGraphEdge_symm {n} (S : FinStruct graphSchema n) (u v : Fin n) :
    hasGraphEdge S u v = hasGraphEdge S v u := Bool.or_comm _ _
/-- `k`-step bounded Boolean reachability in `S`. -/
def stepReach {n : Nat} (S : FinStruct graphSchema n) : Nat → Fin n → Fin n → Bool
  | 0, x, z => decide (x = z)
  | k + 1, x, z => stepReach S k x z || finAnyBool fun w => stepReach S k x w && hasGraphEdge S w z
/-- Exact Boolean `s-t` reachability predicate `stepReach S n x z`. -/
def graphReachBool {n : Nat} (S : FinStruct graphSchema n) (x z : Fin n) : Bool := stepReach S n x z
/-- Adjacent-edge chain predicate over `hasGraphEdge S` on a vertex list. -/
def AdjChain {n : Nat} (S : FinStruct graphSchema n) : List (Fin n) → Prop
  | [] | [_] => True | a :: b :: rest => hasGraphEdge S a b = true ∧ AdjChain S (b :: rest)
/-- Simple path predicate from `x` to `z` in `hasGraphEdge S`. -/
def IsSimplePath {n : Nat} (S : FinStruct graphSchema n) (x : Fin n) (p : List (Fin n)) (z : Fin n) : Prop :=
  p.Nodup ∧ p.head? = some x ∧ p.getLast? = some z ∧ AdjChain S p
/-- Acyclic forest predicate: irreflexive edges and at most one simple path between any `(x, z)`. -/
structure IsForestStruct {n : Nat} (S : FinStruct graphSchema n) : Prop where
  noLoop : ∀ u : Fin n, hasGraphEdge S u u = false
  uniquePath : ∀ x z p₁ p₂, IsSimplePath S x p₁ z → IsSimplePath S x p₂ z → p₁ = p₂
/-- Edge-uniqueness invariant ensuring at most one orientation `(u, v)` is set in `S.rel 0`. -/
def EdgeOrientUnique {n : Nat} (S : FinStruct graphSchema n) : Prop :=
  ∀ u v : Fin n, S.rel graphRel0 (edgePair u v) = true → S.rel graphRel0 (edgePair v u) = false
/-- Recursive forest-preserving trace guard (starting from `S`): insertions do not create cycles and deletions target an
existing stored edge `(a, b)`. -/
def IsValidForestTrace {n : Nat} : FinStruct graphSchema n → List (DynUpdate graphSchema n) → Prop
  | _, [] => True
  | S, u :: tr =>
      let a := u.args ⟨0, Nat.zero_lt_two⟩; let b := u.args ⟨1, Nat.one_lt_two⟩; match u.op with
      | .insert => a ≠ b ∧ graphReachBool S a b = false ∧ IsValidForestTrace (applyUpdate S u) tr
      | .delete => S.rel graphRel0 (edgePair a b) = true ∧ IsValidForestTrace (applyUpdate S u) tr
/-- Undirected forest reachability problem over `graphSchema` (`s-t` query, arity `2`). -/
def forestReachProblem : DynProblem graphSchema 2 :=
  { validTrace := fun n tr => IsValidForestTrace (emptyStruct graphSchema n) tr,
    spec := fun _ S q => graphReachBool S (q 0) (q 1) }
private theorem nd_len_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hin => by
      have hx := hin x List.mem_cons_self; have hnd' := List.nodup_cons.mp hnd
      have ih := nd_len_le xs (ys.erase x) hnd'.2 fun z hz =>
        (List.mem_erase_of_ne (fun h => hnd'.1 (by rw [h] at hz; exact hz))).mpr (hin z (List.mem_cons_of_mem _ hz))
      have hlen := List.length_erase_of_mem hx; have hpos : 0 < ys.length := List.length_pos_of_mem hx
      simp only [List.length_cons]; omega
private theorem edgePair_ext {n} {t : RelTuple n 2} : t = edgePair (t ⟨0, z2⟩) (t ⟨1, o2⟩) := fin2_eq rfl rfl
private theorem head?_mem {α : Type} {xs : List α} {x : α} (h : xs.head? = some x) : x ∈ xs := by
  cases xs with | nil => cases h | cons a _ => injection h with ha; rw [ha]; exact List.mem_cons_self
private theorem list_snoc {α : Type} (xs : List α) (h : xs ≠ []) : ∃ init last, xs = init ++ [last] := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨i, l, hEq⟩
  <;> [exact absurd rfl h; exact ⟨i, l, by rwa [List.concat_eq_append] at hEq⟩]
private theorem teqPair {n} (x y : Fin n) (args : RelTuple n 2) : tupleEqBool (edgePair x y) args =
    decide (x = args ⟨0, z2⟩ ∧ y = args ⟨1, o2⟩) := by
  rw [Bool.eq_iff_iff, tupleEqBool_iff, decide_eq_true_eq]
  exact ⟨fun h => ⟨congrFun h ⟨0, z2⟩, congrFun h ⟨1, o2⟩⟩, fun ⟨h0, h1⟩ => fin2_eq h0 h1⟩
private theorem updGraph {n} (S : FinStruct graphSchema n) (u : DynUpdate graphSchema n) (x y : Fin n) :
    (applyUpdate S u).rel graphRel0 (edgePair x y) =
    if x = u.args ⟨0, z2⟩ ∧ y = u.args ⟨1, o2⟩ then (u.op == .insert)
    else S.rel graphRel0 (edgePair x y) := by
  rcases u with ⟨op, ⟨ridx, hr0⟩, args⟩; have hrZ : ridx = 0 := (by change ridx < 1 at hr0; omega)
  subst hrZ; unfold applyUpdate; simp only [teqPair]
  exact ite_congr decide_eq_true_eq (fun _ => by cases op <;> rfl) (fun _ => rfl)
private theorem ac_mono {n} {S S' : FinStruct graphSchema n}
    (h : ∀ u v, hasGraphEdge S u v = true → hasGraphEdge S' u v = true) :
    ∀ {p : List (Fin n)}, AdjChain S p → AdjChain S' p
  | [], hp => hp | [_], hp => hp | a :: b :: _t, ⟨hab, hr⟩ => ⟨h a b hab, ac_mono h hr⟩
private theorem ac_app {n} {S : FinStruct graphSchema n} : ∀ (p q : List (Fin n)) (m : Fin n),
    AdjChain S (p ++ [m]) → AdjChain S (m :: q) → AdjChain S (p ++ m :: q)
  | [], _, _, _, hq => hq | [_], _, _, ⟨hxm, _⟩, hq => ⟨hxm, hq⟩
  | _ :: y :: t, q, m, ⟨hxy, hr⟩, hq => ⟨hxy, ac_app (y :: t) q m hr hq⟩
private theorem ac_snoc {n} {S : FinStruct graphSchema n} : ∀ (p : List (Fin n)) (a b : Fin n),
    AdjChain S (p ++ [a, b]) ↔ AdjChain S (p ++ [a]) ∧ hasGraphEdge S a b = true
  | [], _, _ => ⟨fun ⟨h, _⟩ => ⟨trivial, h⟩, fun ⟨_, h⟩ => ⟨h, trivial⟩⟩
  | [_], _, _ => by simp [AdjChain]
  | _ :: y :: t, a, b => by
      simp only [List.cons_append, AdjChain]; rw [← List.cons_append, ← List.cons_append, ac_snoc (y :: t) a b]
      exact ⟨fun ⟨h1, ⟨h2, h3⟩⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ⟨h2, h3⟩⟩⟩
private theorem ac_rev {n} {S : FinStruct graphSchema n} : ∀ {p : List (Fin n)}, AdjChain S p → AdjChain S p.reverse
  | [], hp => hp | [_], hp => hp
  | a :: b :: t, ⟨hab, hrest⟩ => by
      rw [List.reverse_cons]; have ih := ac_rev hrest
      have hTail : (b :: t).reverse = t.reverse ++ [b] := List.reverse_cons
      rw [hTail, List.append_assoc, List.singleton_append]
      exact (ac_snoc t.reverse b a).mpr ⟨hTail ▸ ih, hasGraphEdge_symm S a b ▸ hab⟩
private theorem sp_rev {n} {S : FinStruct graphSchema n}
    {x z : Fin n} {p : List (Fin n)} (hp : IsSimplePath S x p z) : IsSimplePath S z p.reverse x :=
  ⟨List.nodup_reverse.mpr hp.1, List.head?_reverse ▸ hp.2.2.1, List.getLast?_reverse ▸ hp.2.1, ac_rev hp.2.2.2⟩
private theorem adj_spL {n} {S : FinStruct graphSchema n} : ∀ (p q : List (Fin n)) (m : Fin n),
    AdjChain S (p ++ m :: q) → AdjChain S (p ++ [m])
  | [], _, _, _ => trivial | [_], _, _, ⟨h, _⟩ => ⟨h, trivial⟩
  | _ :: y :: t, q, m, ⟨hxy, hr⟩ => ⟨hxy, adj_spL (y :: t) q m hr⟩
private theorem adj_spR {n} {S : FinStruct graphSchema n} :
    ∀ (p q : List (Fin n)) (m : Fin n), AdjChain S (p ++ m :: q) → AdjChain S (m :: q)
  | [], _, _, h => h | [_], _, _, ⟨_, h⟩ => h | _ :: y :: t, q, m, ⟨_, hr⟩ => adj_spR (y :: t) q m hr
private theorem sp_split {n} {S : FinStruct graphSchema n} {x z y : Fin n}
    {p : List (Fin n)} (hp : IsSimplePath S x p z) (hy : y ∈ p) :
    ∃ p₁ p₂ : List (Fin n), p = p₁ ++ y :: p₂ ∧ IsSimplePath S x (p₁ ++ [y]) y ∧
    IsSimplePath S y (y :: p₂) z ∧ ∀ v, v ∈ p₁ ++ [y] → v ∈ p₂ → False := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hy; obtain ⟨hnd, hhd, hlt, hch⟩ := hp
  obtain ⟨hp1_nd, hyp2_nd, hdisj⟩ := List.nodup_append.mp hnd; obtain ⟨hy_nin, _⟩ := List.nodup_cons.mp hyp2_nd
  have hp1y_nd : (p₁ ++ [y]).Nodup := List.nodup_append.mpr ⟨hp1_nd, List.nodup_singleton y,
    fun a ha b hb heq => by rw [List.mem_singleton.mp hb] at heq; exact hdisj a ha y List.mem_cons_self heq⟩
  refine ⟨p₁, p₂, rfl, ⟨hp1y_nd, by cases p₁ <;> simpa using hhd, List.getLast?_concat, adj_spL p₁ p₂ y hch⟩,
    ⟨hyp2_nd, rfl, (by
      cases p₁ with
      | nil => exact hlt
      | cons a t =>
      have hgl := List.getLast?_append_of_ne_nil (a :: t) (List.cons_ne_nil y p₂)
      rw [List.cons_append] at hgl; rw [← hgl]; exact hlt), adj_spR p₁ p₂ y hch⟩, fun v hv1 hv2 => ?_⟩
  rcases List.mem_append.mp hv1 with hv1 | hvy
  · exact hdisj v hv1 v (List.mem_cons_of_mem y hv2) rfl
  · rw [List.mem_singleton.mp hvy] at hv2; exact hy_nin hv2
private theorem dupDecomp {α : Type} [DecidableEq α] : ∀ {w : List α}, ¬ w.Nodup → ∃ a pre mid suf,
    w = pre ++ a :: mid ++ a :: suf
  | [], h => absurd List.nodup_nil h
  | b :: bs, h => by
      rw [List.nodup_cons] at h; by_cases hm : b ∈ bs
      · obtain ⟨mid, suf, rfl⟩ := List.append_of_mem hm; exact ⟨b, [], mid, suf, rfl⟩
      · obtain ⟨a, pre, mid, suf, rfl⟩ := dupDecomp fun hn => h ⟨hm, hn⟩; exact ⟨a, b :: pre, mid, suf, by simp⟩
private theorem walk_to_sp {n} {S : FinStruct graphSchema n} :
    ∀ (k) (w : List (Fin n)) (x z : Fin n), w.length ≤ k → w.head? = some x → w.getLast? = some z → AdjChain S w →
    ∃ p : List (Fin n), IsSimplePath S x p z ∧ ∀ v, v ∈ p → v ∈ w
  | 0, [], _, _, _, hhd, _, _ => by cases hhd | 0, _ :: _, _, _, hle, _, _, _ => by simp at hle
  | k + 1, w, x, z, hle, hhd, hlt, hch => by
      by_cases hnd : w.Nodup
      · exact ⟨w, ⟨hnd, hhd, hlt, hch⟩, fun _ h => h⟩
      · obtain ⟨a, pre, mid, suf, rfl⟩ := dupDecomp hnd; let w' := pre ++ a :: suf
        have hlt' : w'.getLast? = some z := by
          cases suf with
          | nil =>
              have hgl : (pre ++ a :: mid ++ [a]).getLast? = some a := by
                simpa [List.append_assoc] using (List.getLast?_concat : ((pre ++ a :: mid) ++ [a]).getLast? = some a)
              rw [hgl] at hlt; injection hlt with haz; exact List.getLast?_concat.trans (congrArg some haz)
          | cons c cs =>
              have ha1 := List.getLast?_append_of_ne_nil (pre ++ a :: mid) (List.cons_ne_nil a (c :: cs))
              have ha2 := List.getLast?_append_of_ne_nil pre (List.cons_ne_nil a (c :: cs))
              simp only [List.append_assoc] at ha1 hlt; dsimp [w']; rw [ha2, ← ha1]; exact hlt
        have hLen : w'.length ≤ k := by simp only [w', List.length_append, List.length_cons] at hle ⊢; omega
        have hHd' : w'.head? = some x := by cases pre <;> simpa [w'] using hhd
        have hCh' := ac_app pre suf a (adj_spL _ _ _ (by simpa [List.append_assoc] using hch))
          (adj_spR (pre ++ a :: mid) suf a (by simpa [List.append_assoc] using hch))
        obtain ⟨p, hp, hsub⟩ := walk_to_sp k w' x z hLen hHd' hlt' hCh'
        exact ⟨p, hp, fun v hv => by have h := hsub v hv; simp only [w', List.mem_append, List.mem_cons] at h ⊢; tauto⟩
private theorem stepReach_mono {n} (S : FinStruct graphSchema n) :
    ∀ {k₁ k₂}, k₁ ≤ k₂ → ∀ x z, stepReach S k₁ x z = true → stepReach S k₂ x z = true
  | 0, 0, _, _, _, h => h | k₁ + 1, 0, hk, _, _, _ => absurd hk (Nat.not_succ_le_zero k₁)
  | k₁, k₂ + 1, hk, x, z, h => by
      by_cases hlt : k₁ ≤ k₂
      · unfold stepReach; rw [Bool.or_eq_true]; exact Or.inl (stepReach_mono S hlt x z h)
      · have hk1 : k₁ = k₂ + 1 := (by omega); exact hk1 ▸ h
private theorem sr_to_walk {n} (S : FinStruct graphSchema n) : ∀ (k) (x z : Fin n), stepReach S k x z = true →
    ∃ w : List (Fin n), w.head? = some x ∧ w.getLast? = some z ∧ AdjChain S w
  | 0, x, z, h => by simp only [stepReach, decide_eq_true_eq] at h; subst h; exact ⟨[x], rfl, rfl, trivial⟩
  | k + 1, x, z, h => by
      simp only [stepReach, Bool.or_eq_true, finAnyBool_iff, Bool.and_eq_true] at h; rcases h with h1 | ⟨w, hw, hwe⟩
      · exact sr_to_walk S k x z h1
      · obtain ⟨ws, hhd, hlt, hch⟩ := sr_to_walk S k x w hw
        obtain ⟨init, y, hy⟩ := list_snoc ws fun hn => by rw [hn] at hhd; cases hhd
        have hyEq : y = w := by rw [hy, List.getLast?_concat] at hlt; injection hlt
        subst hyEq; refine ⟨init ++ [y, z], by cases init <;> simpa [hy] using hhd,
          by rw [show init ++ [y, z] = (init ++ [y]) ++ [z] by simp]; exact List.getLast?_concat,
          (ac_snoc init y z).mpr ⟨hy ▸ hch, hwe⟩⟩
private theorem sp_to_sr {n} {S : FinStruct graphSchema n} : ∀ {k} {p : List (Fin n)} {x z : Fin n},
    p.length ≤ k → p.head? = some x → p.getLast? = some z → AdjChain S p → stepReach S k x z = true
  | 0, [], _, _, _, h, _, _ => by cases h | 0, _ :: _, _, _, h, _, _, _ => by simp at h
  | _, [a], x, z, _, h1, h2, _ =>
    by simp at h1 h2; subst h1 h2; exact stepReach_mono S (Nat.zero_le _) _ _ (by simp [stepReach])
  | k + 1, a :: b :: t, x, z, hle, hhd, hlt, hch => by
      obtain rfl : a = x := by simp at hhd; exact hhd
      obtain ⟨init, y, hy⟩ := list_snoc (a :: b :: t) (List.cons_ne_nil _ _)
      obtain rfl : y = z := by rw [hy, List.getLast?_concat] at hlt; injection hlt
      obtain ⟨init', w, hw⟩ := list_snoc init fun hn => by rw [hn, List.nil_append] at hy; cases hy
      have hfull : a :: b :: t = init' ++ [w, y] := by rw [hy, hw, List.append_assoc]; rfl
      rw [hfull] at hch hle; obtain ⟨hchw, hwe⟩ := (ac_snoc init' w y).mp hch; have hwLen : (init' ++
               [w]).length ≤ k := by simp only [List.length_append, List.length_cons, List.length_nil] at hle ⊢; omega
      unfold stepReach; rw [Bool.or_eq_true, finAnyBool_iff]; exact Or.inr ⟨w,
        by simp [sp_to_sr hwLen (by cases init' <;> simpa [hfull] using hhd) List.getLast?_concat hchw, hwe]⟩
private theorem reachBool_iff_sp {n} (S : FinStruct graphSchema n) (x z : Fin n) :
    graphReachBool S x z = true ↔ ∃ p : List (Fin n), IsSimplePath S x p z := by
  constructor
  · intro hr; obtain ⟨w, hhd, hlt, hch⟩ := sr_to_walk S n x z hr
    obtain ⟨p, hp, _⟩ := walk_to_sp w.length w x z (Nat.le_refl _) hhd hlt hch; exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩; exact sp_to_sr (by simpa using nd_len_le p (List.finRange n) hp.1 fun x _ => List.mem_finRange x)
      hp.2.1 hp.2.2.1 hp.2.2.2
/-- Ternary `Between(x, y, z)` auxiliary schema (`arity = 3`). -/
abbrev betweenAuxSchema : RelSchema where numRels := 1; arity _ := 3
private abbrev betweenRel0 : Fin betweenAuxSchema.numRels := ⟨0, Nat.zero_lt_one⟩
private def mkB {k : Nat} (t₁ t₂ t₃ : DynTerm zeroFnSchema 0 k) : DynFormula graphSchema betweenAuxSchema
    zeroFnSchema 0 false false k := .auxRel betweenRel0 fun i => if i.val = 0 then t₁ else if i.val = 1 then t₂ else t₃
/-- Explicit `DynProp` program maintaining undirected forest reachability via ternary `Between(x, y, z)`. -/
def forestReachProg : DynProgram graphSchema 2 false false :=
  { τ := betweenAuxSchema, fnσ := zeroFnSchema, nConsts := 0, initFn := fun f => Fin.elim0 f
    updFn := fun _ _ f => Fin.elim0 f, query := mkB (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
    initRel := fun _ => .and (.eq (.var ⟨0, by change 0 < 3; omega⟩) (.var ⟨1, by change 1 < 3; omega⟩))
      (.eq (.var ⟨1, by change 1 < 3; omega⟩) (.var ⟨2, by change 2 < 3; omega⟩))
    updRel := fun op _ _ =>
      let x : DynTerm zeroFnSchema 0 5 := .var ⟨0, by decide⟩; let y : DynTerm zeroFnSchema 0 5 := .var ⟨1, by decide⟩
      let z : DynTerm zeroFnSchema 0 5 := .var ⟨2, by decide⟩; let a : DynTerm zeroFnSchema 0 5 := .var ⟨3, by decide⟩
      let b : DynTerm zeroFnSchema 0 5 := .var ⟨4, by decide⟩
      match op with
      | .insert => let viaAB := .and (.and (mkB x x a) (mkB b b z)) (.or (mkB x y a) (mkB b y z))
          let viaBA := .and (.and (mkB x x b) (mkB a a z)) (.or (mkB x y b) (mkB a y z))
          .or (mkB x y z) (.or viaAB viaBA)
      | .delete => .and (mkB x y z) (.not (.and (mkB x a z) (mkB x b z))) }
private def BetweenSpec {n : Nat} (S : FinStruct graphSchema n) (x y z : Fin n) : Prop :=
  ∃ p : List (Fin n), IsSimplePath S x p z ∧ y ∈ p
private theorem upd_gPair {n} (S : FinStruct graphSchema n) (op : DynOp) (a b u v : Fin n) :
    (applyUpdate S ⟨op, graphRel0, edgePair a b⟩).rel graphRel0 (edgePair u v) =
    if u = a ∧ v = b then (op == .insert) else S.rel graphRel0 (edgePair u v) := updGraph S _ u v
private theorem ite_and_bool (p q : Prop) [Decidable p] [Decidable q] (ins : Bool) (x : Bool) : (if p
        ∧ q then ins else x) = if ins then x || (decide p && decide q) else x && !(decide p && decide q) :=
        by cases ins <;> by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
private theorem hasE_ins {n} (S : FinStruct graphSchema n) (a b u v : Fin n) :
    hasGraphEdge (applyUpdate S ⟨.insert, graphRel0, edgePair a b⟩) u v =
    (hasGraphEdge S u v || ((decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a)))) := by
  dsimp only [hasGraphEdge]; rw [upd_gPair, upd_gPair]; have hI : (DynOp.insert == DynOp.insert) = true := rfl
  rw [hI, ite_and_bool, ite_and_bool]; simp only [↓reduceIte, Bool.and_comm (decide (v = a)) (decide (u = b))]
  cases S.rel graphRel0 (edgePair u v) <;> cases S.rel graphRel0 (edgePair v u) <;>
    cases (decide (u = a) && decide (v = b)) <;> cases (decide (u = b) && decide (v = a)) <;> rfl
private theorem hasE_del {n} (S : FinStruct graphSchema n)
    (hU : EdgeOrientUnique S) {a b : Fin n} (hab : S.rel graphRel0 (edgePair a b) = true) (u v : Fin n) :
    hasGraphEdge (applyUpdate S ⟨.delete, graphRel0, edgePair a b⟩) u v =
    (hasGraphEdge S u v && !((decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a)))) := by
  have hba : S.rel graphRel0 (edgePair b a) = false := hU a b hab; dsimp only [hasGraphEdge]; rw [upd_gPair, upd_gPair]
  have hD : (DynOp.delete == DynOp.insert) = false := rfl; rw [hD, ite_and_bool, ite_and_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_comm (decide (v = a)) (decide (u = b))]
  set b1 := decide (u = a) && decide (v = b); set b2 := decide (u = b) && decide (v = a)
  have hp1 : S.rel graphRel0 (edgePair u v) = true → b2 = false := fun h1 => Bool.eq_false_iff.mpr fun hb2 => by
    obtain ⟨hub, hva⟩ : u = b ∧ v = a := by simpa [b2, Bool.and_eq_true] using hb2
    rw [hub, hva, hba] at h1; cases h1
  have hp2 : S.rel graphRel0 (edgePair v u) = true → b1 = false := fun h1 => Bool.eq_false_iff.mpr fun hb1 => by
    obtain ⟨hua, hvb⟩ : u = a ∧ v = b := by simpa [b1, Bool.and_eq_true] using hb1
    rw [hvb, hua, hba] at h1; cases h1
  cases hs1 : S.rel graphRel0 (edgePair u v) <;> cases hs2 : S.rel graphRel0 (edgePair v u)
  · cases b1 <;> cases b2 <;> rfl
  · rw [hp2 hs2]; cases b2 <;> rfl
  · rw [hp1 hs1]; cases b1 <;> rfl
  · rw [hp1 hs1, hp2 hs2]; rfl
private theorem nodup_bypass {α : Type} {p1 mid suf : List α} {b : α}
    (h : (p1 ++ b :: mid ++ suf).Nodup) : (p1 ++ b :: suf).Nodup := by
  rw [List.append_assoc] at h; obtain ⟨hp1, hbm, hdisj⟩ := List.nodup_append.mp h
  obtain ⟨hb_nin, hms⟩ := List.nodup_cons.mp hbm
  refine List.nodup_append.mpr ⟨hp1, List.nodup_cons.mpr ⟨fun hc => hb_nin (List.mem_append_right mid hc),
    (List.nodup_append.mp hms).2.1⟩, fun u hu v hv heq => hdisj u hu v ?_ heq⟩
  rcases List.mem_cons.mp hv with rfl | hvs
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem b (List.mem_append_right mid hvs)
private theorem append_singleton_eq_iff {α : Type} {xs ys : List α} {a b : α}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  have hl := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hl
  exact ⟨List.reverse_injective hl.2, hl.1⟩
private theorem fb_nil {n} {S : FinStruct graphSchema n} (hF : IsForestStruct S) {u v x z : Fin n}
    (huv : hasGraphEdge S u v = true) {pre mid suf : List (Fin n)}
    (hp : IsSimplePath S x (pre ++ u :: mid ++ v :: suf) z) : mid = [] := by
  have hUniq := hF.uniquePath x z _ _ (by simpa [List.append_assoc] using hp)
    ⟨nodup_bypass (p1 := pre) (mid := mid) (suf := v :: suf) (b := u) (by simpa [List.append_assoc] using hp.1),
      by have h1 := hp.2.1; rw [List.append_assoc] at h1; cases pre <;> simpa using h1,
      by have h1 := List.getLast?_append_of_ne_nil (pre ++ u :: mid) (List.cons_ne_nil v suf)
         have h2 := List.getLast?_append_of_ne_nil pre (List.cons_ne_nil u (v :: suf))
         simp only [List.append_assoc, List.cons_append] at h1 h2
         rw [h2, show (u :: v :: suf).getLast? = (v :: suf).getLast? from rfl, ← h1]
         simpa [List.append_assoc] using hp.2.2.1,
      ac_app pre (v :: suf) u (adj_spL _ _ _ (by simpa [List.append_assoc] using hp.2.2.2))
        ⟨huv, adj_spR (pre ++ u :: mid) suf v (by simpa [List.append_assoc] using hp.2.2.2)⟩⟩
  exact List.length_eq_zero_iff.mp
    (by have hl := congrArg List.length hUniq; simp only [List.length_append, List.length_cons] at hl; omega)
private theorem fb_adj {n} {S : FinStruct graphSchema n} (hF : IsForestStruct S) {a b x z : Fin n}
    (hab : hasGraphEdge S a b = true) {p : List (Fin n)} (hp : IsSimplePath S x p z) (ha : a ∈ p) (hb : b ∈ p) :
    (∃ pre suf, p = pre ++ a :: b :: suf) ∨ (∃ pre suf, p = pre ++ b :: a :: suf) := by
  obtain ⟨pre, suf, rfl, _, _, _⟩ := sp_split hp ha
  rcases (by simpa [List.mem_append, List.mem_cons] using hb : b ∈ pre ∨ b = a ∨ b ∈ suf) with hbP | rfl | hbS
  · obtain ⟨p1, _, rfl⟩ := List.append_of_mem hbP; exact Or.inr ⟨p1, suf,
      by simp [fb_nil hF (hasGraphEdge_symm S a b ▸ hab) (by simpa [List.append_assoc] using hp), List.append_assoc]⟩
  · rw [hF.noLoop b] at hab; cases hab
  · obtain ⟨_, s', rfl⟩ := List.append_of_mem hbS
    exact Or.inl ⟨pre, s', by simp [fb_nil hF hab (by simpa [List.append_assoc] using hp)]⟩
private theorem reachB_symm {n} {S : FinStruct graphSchema n} {x z : Fin n} (h : graphReachBool S x z = true) :
    graphReachBool S z x = true :=
  let ⟨p, hp⟩ := (reachBool_iff_sp S x z).mp h; (reachBool_iff_sp S z x).mpr ⟨p.reverse, sp_rev hp⟩
private theorem reachB_trans {n} {S : FinStruct graphSchema n} {x y z : Fin n}
    (h1 : graphReachBool S x y = true) (h2 : graphReachBool S y z = true) : graphReachBool S x z = true := by
  obtain ⟨p1, hp1⟩ := (reachBool_iff_sp S x y).mp h1; obtain ⟨p2, hp2⟩ := (reachBool_iff_sp S y z).mp h2
  obtain ⟨init1, l1, hl1⟩ := list_snoc p1 fun hn => by rw [hn] at hp1; cases hp1.2.1
  have hl1y : l1 = y := by have h := hp1.2.2.1; rw [hl1, List.getLast?_concat] at h; injection h
  subst l1; obtain ⟨h2hd, t2, ht2⟩ : ∃ hd tl, p2 = hd :: tl := by
    cases p2 with | nil => exact absurd hp2.2.1 (by simp) | cons h t => exact ⟨h, t, rfl⟩
  have hyhd : h2hd = y := by have h := hp2.2.1; rw [ht2] at h; injection h
  subst h2hd; let w := init1 ++ y :: t2; obtain ⟨p, hp, _⟩ := walk_to_sp w.length w x z (Nat.le_refl _)
    (by have h := hp1.2.1; rw [hl1] at h; cases init1 <;> simpa [w] using h)
    (by dsimp [w]; rw [List.getLast?_append_of_ne_nil init1 (List.cons_ne_nil y t2), ← ht2]; exact hp2.2.2.1)
    (ac_app init1 t2 y (hl1 ▸ hp1.2.2.2) (ht2 ▸ hp2.2.2.2)); exact (reachBool_iff_sp S x z).mpr ⟨p, hp⟩
private theorem ac_consL {n} {S : FinStruct graphSchema n} {u v a b : Fin n} {t p1 p2 : List (Fin n)}
    (huv : hasGraphEdge S u v = true) (hp : v :: t = p1 ++ a :: b :: p2) (hc : AdjChain S (p1 ++ [a])) :
    AdjChain S (u :: p1 ++ [a]) := by
  cases p1 with
  | nil => simp only [List.nil_append] at hp ⊢; rw [List.head_eq_of_cons_eq hp] at huv; exact ⟨huv, trivial⟩
  | cons _ _ => simp only [List.cons_append] at hp ⊢; rw [List.head_eq_of_cons_eq hp] at huv; exact ⟨huv, hc⟩
private theorem adj_ins_cases {n} {S S' : FinStruct graphSchema n} {a b : Fin n}
    (hEdge : ∀ u v, hasGraphEdge S' u v = true → hasGraphEdge S u v = true ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    ∀ {p : List (Fin n)}, p.Nodup → AdjChain S' p → AdjChain S p ∨ (∃ p1 p2, p = p1 ++ a :: b :: p2 ∧
    AdjChain S (p1 ++ [a]) ∧ AdjChain S (b :: p2)) ∨ (∃ p1 p2, p = p1 ++ b :: a :: p2 ∧ AdjChain S (p1 ++ [b])
    ∧ AdjChain S (a :: p2))
  | [], _, _ | [_], _, _ => Or.inl trivial
  | u :: v :: t, hnd, ⟨huv', hrest'⟩ => by
      obtain ⟨hu_nin, hvt_nd⟩ := List.nodup_cons.mp hnd; have ih := adj_ins_cases hEdge hvt_nd hrest'
      rcases hEdge u v huv' with huv | ⟨hua, hvb⟩ | ⟨hub, hva⟩
      · rcases ih with hS | ⟨p1, p2, hpE, c1, c2⟩ | ⟨p1, p2, hpE, c1, c2⟩
        · exact Or.inl ⟨huv, hS⟩
        · exact Or.inr (Or.inl ⟨u :: p1, p2, by simp [hpE], ac_consL huv hpE c1, c2⟩)
        · exact Or.inr (Or.inr ⟨u :: p1, p2, by simp [hpE], ac_consL huv hpE c1, c2⟩)
      · rw [hua, hvb] at hu_nin; rw [hvb] at ih; exact Or.inr (Or.inl ⟨[], t,
          by simp [hua, hvb], trivial, by rcases ih with hS | ⟨_, _, hpE, _, _⟩ | ⟨_, _, hpE, _, _⟩ <;>
          [exact hS; exfalso; exfalso] <;> (apply hu_nin; rw [hpE]; simp)⟩)
      · rw [hub, hva] at hu_nin; rw [hva] at ih; exact Or.inr (Or.inr ⟨[], t,
          by simp [hub, hva], trivial, by rcases ih with hS | ⟨_, _, hpE, _, _⟩ | ⟨_, _, hpE, _, _⟩ <;>
          [exact hS; exfalso; exfalso] <;> (apply hu_nin; rw [hpE]; simp)⟩)
private theorem sp_ins_comb {n} {S S' : FinStruct graphSchema n} {a b x z : Fin n}
    (hab' : hasGraphEdge S' a b = true) (hMono : ∀ u v, hasGraphEdge S u v = true → hasGraphEdge S' u v = true)
    (hNoR : graphReachBool S a b = false) {p1 p2 : List (Fin n)} (hp1 : IsSimplePath S x (p1 ++ [a]) a)
    (hp2 : IsSimplePath S b (b :: p2) z) : IsSimplePath S' x (p1 ++ a :: b :: p2) z := by
  have hDisj : ∀ w, w ∈ p1 ++ [a] → w ∈ b :: p2 → False := fun w hw1 hw2 => by
    obtain ⟨_, _, _, _, hc1r, _⟩ := sp_split hp1 hw1; obtain ⟨_, _, _, hc2l, _, _⟩ := sp_split hp2 hw2
    have hrab := reachB_trans (reachB_symm ((reachBool_iff_sp S w a).mpr ⟨_, hc1r⟩))
      (reachB_symm ((reachBool_iff_sp S b w).mpr ⟨_, hc2l⟩)); rw [hNoR] at hrab; cases hrab
  refine ⟨?_, by cases p1 <;> simpa using hp1.2.1, ?_, ac_app p1 (b :: p2) a (ac_mono hMono hp1.2.2.2)
    ⟨hab', ac_mono hMono hp2.2.2.2⟩⟩
  · rw [show p1 ++ a :: b :: p2 = (p1 ++ [a]) ++ (b :: p2) by simp]
    exact List.nodup_append.mpr ⟨hp1.1, hp2.1, fun u hu v hv heq => hDisj u hu (heq ▸ hv)⟩
  · rw [show p1 ++ a :: b :: p2 = (p1 ++ [a]) ++ b :: p2 by simp,
      List.getLast?_append_of_ne_nil (p1 ++ [a]) (List.cons_ne_nil b p2)]; exact hp2.2.2.1
private theorem adj_del_pres {n} {S S' : FinStruct graphSchema n} {a b : Fin n}
    (hKeep : ∀ u v, hasGraphEdge S u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → hasGraphEdge S' u v = true) :
    ∀ {p : List (Fin n)}, AdjChain S p → ¬ (a ∈ p ∧ b ∈ p) → AdjChain S' p
  | [], _, _ | [_], _, _ => trivial
  | w₁ :: w₂ :: _t, ⟨h12, hr⟩, hnb =>
      ⟨hKeep w₁ w₂ h12 (fun ⟨rfl, rfl⟩ => hnb ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩)
        (fun ⟨rfl, rfl⟩ => hnb ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩),
       adj_del_pres hKeep hr fun ⟨ha, hb⟩ => hnb ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩⟩
private theorem ins_br_iff {n} {S S' : FinStruct graphSchema n} (a b x y z : Fin n)
    (hF : IsForestStruct S) (hab' : hasGraphEdge S' a b = true)
    (hMono : ∀ u v, hasGraphEdge S u v = true → hasGraphEdge S' u v = true) (hNoReach : graphReachBool S a b = false) :
    (∃ p1 p2, IsSimplePath S x (p1 ++ [a]) a ∧ IsSimplePath S b (b :: p2) z ∧
    IsSimplePath S' x (p1 ++ a :: b :: p2) z ∧ y ∈ p1 ++ a :: b :: p2) ↔
    (BetweenSpec S x x a ∧ BetweenSpec S b b z ∧ (BetweenSpec S x y a ∨ BetweenSpec S b y z)) := by
  constructor
  · rintro ⟨l1, r1, hl1, hr1, _, hyp⟩
    refine ⟨⟨l1 ++ [a], hl1, head?_mem hl1.2.1⟩, ⟨b :: r1, hr1, List.mem_cons_self⟩, ?_⟩
    rcases (by simpa [List.mem_append, List.mem_cons, or_assoc] using hyp : y ∈ l1 ++ [a] ∨ y ∈ b :: r1) with h1 | h2
    · exact Or.inl ⟨l1 ++ [a], hl1, h1⟩
    · exact Or.inr ⟨b :: r1, hr1, h2⟩
  · rintro ⟨⟨px, hpx, _⟩, ⟨pz, hpz, _⟩, hy⟩
    obtain ⟨l1, l1end, hl1eq⟩ := list_snoc px fun hn => by rw [hn] at hpx; cases hpx.2.1
    have hl1a : l1end = a := by have hl := hpx.2.2.1; rw [hl1eq, List.getLast?_concat] at hl; injection hl
    rw [hl1a] at hl1eq; obtain ⟨r1hd, r1, hr1eq⟩ : ∃ hd tl, pz = hd :: tl := match pz with
      | [] => absurd hpz.2.1 (by simp) | hd :: tl => ⟨hd, tl, rfl⟩
    have hr1b : r1hd = b := by have hh := hpz.2.1; rw [hr1eq] at hh; injection hh
    rw [hr1b] at hr1eq; refine ⟨l1, r1, hl1eq ▸ hpx, hr1eq ▸ hpz,
      sp_ins_comb hab' hMono hNoReach (hl1eq ▸ hpx) (hr1eq ▸ hpz), ?_⟩
    rcases hy with ⟨py1, hpy1, hy1⟩ | ⟨py2, hpy2, hy2⟩
    · rw [hF.uniquePath x a _ _ hpy1 (hl1eq ▸ hpx)] at hy1
      simpa [List.mem_append, List.mem_cons, or_assoc] using Or.inl hy1
    · rw [hF.uniquePath b z _ _ hpy2 (hr1eq ▸ hpz)] at hy2; exact List.mem_append_right l1 (List.mem_cons_of_mem a hy2)
private theorem fInsConf {n} {S : FinStruct graphSchema n} {u v x : Fin n} (hNo : graphReachBool S u v = false) :
    (∀ {z p₁ q₁ q₂}, IsSimplePath S x p₁ z → IsSimplePath S x q₁ u → IsSimplePath S v q₂ z → False) ∧
    (∀ {p₁ p₂}, IsSimplePath S x p₁ u → IsSimplePath S x p₂ v → False) := ⟨fun {z _ _ _} hxz hxu hvz => by
      have hr := reachB_trans (reachB_symm ((reachBool_iff_sp S x u).mpr ⟨_, hxu⟩))
        (reachB_trans ((reachBool_iff_sp S x z).mpr ⟨_, hxz⟩) (reachB_symm ((reachBool_iff_sp S v z).mpr ⟨_, hvz⟩)))
      rw [hNo] at hr; exact absurd hr Bool.false_ne_true, fun {_ _} h1 h2 => by
      have hr := reachB_trans (reachB_symm ((reachBool_iff_sp S x u).mpr ⟨_, h1⟩)) ((reachBool_iff_sp S x v).mpr ⟨_,
        h2⟩)
      rw [hNo] at hr; exact absurd hr Bool.false_ne_true⟩
private theorem vfIns_sp_decomp {n} {S : FinStruct graphSchema n} {a b : Fin n}
    (hMono : ∀ w₁ w₂, hasGraphEdge (applyUpdate S ⟨.insert, graphRel0, edgePair a b⟩) w₁ w₂ = true →
      hasGraphEdge S w₁ w₂ = true ∨ (w₁ = a ∧ w₂ = b) ∨ (w₁ = b ∧ w₂ = a)) (x : Fin n) (p : List (Fin n)) (z : Fin n)
    (hp : IsSimplePath (applyUpdate S ⟨.insert, graphRel0, edgePair a b⟩) x p z) : IsSimplePath S x p z ∨
      (∃ p1 p2, p = p1 ++ a :: b :: p2 ∧ IsSimplePath S x (p1 ++ [a]) a ∧ IsSimplePath S b (b :: p2) z) ∨
      (∃ p1 p2, p = p1 ++ b :: a :: p2 ∧ IsSimplePath S x (p1 ++ [b]) b ∧ IsSimplePath S a (a :: p2) z) := by
  have mkS : ∀ {p1 p2 uu vv}, p = p1 ++ uu :: vv :: p2 → AdjChain S (p1 ++ [uu]) → AdjChain S (vv :: p2) →
      IsSimplePath S x (p1 ++ [uu]) uu ∧ IsSimplePath S vv (vv :: p2) z := fun {p1 p2 uu vv} hpE hc1 hc2 => by
    have hndA : (p1 ++ [uu] ++ vv :: p2).Nodup := by simpa [hpE, List.append_assoc] using hp.1
    have hhd := hp.2.1; have hlt := hp.2.2.1; rw [hpE] at hhd hlt
    exact ⟨⟨(List.nodup_append.mp hndA).1, by cases p1 <;> simpa using hhd, List.getLast?_concat, hc1⟩,
      ⟨(List.nodup_append.mp hndA).2.1, rfl, by rw [show p1 ++ uu :: vv :: p2 = (p1 ++ [uu]) ++ vv :: p2 by simp,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil vv p2)] at hlt; exact hlt, hc2⟩⟩
  rcases adj_ins_cases hMono hp.1 hp.2.2.2 with hS | ⟨p1, p2, rfl, hc1, hc2⟩ | ⟨p1, p2, rfl, hc1, hc2⟩
  · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, hS⟩
  · obtain ⟨h1, h2⟩ := mkS rfl hc1 hc2; exact Or.inr (Or.inl ⟨p1, p2, rfl, h1, h2⟩)
  · obtain ⟨h1, h2⟩ := mkS rfl hc1 hc2; exact Or.inr (Or.inr ⟨p1, p2, rfl, h1, h2⟩)
private theorem vfIns_step {n} (S : FinStruct graphSchema n) (hF : IsForestStruct S)
    (hU : EdgeOrientUnique S) (a b : Fin n) (hne : a ≠ b) (hNoR : graphReachBool S a b = false) :
    let S' := applyUpdate S ⟨.insert, graphRel0, edgePair a b⟩
    IsForestStruct S' ∧ EdgeOrientUnique S' ∧ ∀ (x y z : Fin n), BetweenSpec S' x y z ↔
      BetweenSpec S x y z ∨ (BetweenSpec S x x a ∧ BetweenSpec S b b z ∧ (BetweenSpec S x y a ∨ BetweenSpec S b y z)) ∨
      (BetweenSpec S x x b ∧ BetweenSpec S a a z ∧ (BetweenSpec S x y b ∨ BetweenSpec S a y z)) := by
  intro S'
  have hNoBA : graphReachBool S b a = false := Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (hNoR ▸ reachB_symm h)
  have habNo : hasGraphEdge S a b = false := Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (hNoR ▸ (reachBool_iff_sp S a b).mpr ⟨[a, b], ⟨by simp [hne], rfl, rfl, ⟨h, trivial⟩⟩⟩)
  have hab' : hasGraphEdge S' a b = true := by dsimp only [S']; rw [hasE_ins]; simp
  have hba' : hasGraphEdge S' b a = true := hasGraphEdge_symm _ a b ▸ hab'
  have hMono : ∀ w₁ w₂, hasGraphEdge S w₁ w₂ = true → hasGraphEdge S' w₁ w₂ = true :=
    fun w₁ w₂ hw => by dsimp only [S']; rw [hasE_ins, hw]; rfl
  have hEdgeRev : ∀ w₁ w₂, hasGraphEdge S' w₁ w₂ = true →
      hasGraphEdge S w₁ w₂ = true ∨ (w₁ = a ∧ w₂ = b) ∨ (w₁ = b ∧ w₂ = a) := fun w₁ w₂ hw => by
    dsimp only [S'] at hw; rw [hasE_ins] at hw; by_cases h1 : w₁ = a ∧ w₂ = b; · exact Or.inr (Or.inl h1)
    · by_cases h2 : w₁ = b ∧ w₂ = a; · exact Or.inr (Or.inr h2)
      · simp [h1, h2] at hw; exact Or.inl hw
  have hSD := fun x p z hp => vfIns_sp_decomp (a := a) (b := b) hEdgeRev x p z hp
  have hNE : ∀ {u v}, (u = a ∧ v = b ∨ u = b ∧ v = a) → S.rel graphRel0 (edgePair u v) = true → False := by
    intro u v huv hs; have hE : hasGraphEdge S a b = true := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hasGraphEdge, hs]; simp
      · rw [hasGraphEdge, hs, Bool.or_true]
    exact Bool.false_ne_true (habNo ▸ hE)
  have hU' : EdgeOrientUnique S' := fun w₁ w₂ hw => by
    dsimp only [S'] at hw ⊢; rw [upd_gPair] at hw ⊢; by_cases h1 : w₁ = a ∧ w₂ = b
    · simp only [show ¬ (w₂ = a ∧ w₁ = b) from fun h2 => hne (h1.1.symm.trans h2.2), ↓reduceIte, Bool.eq_false_iff]
      exact hNE (Or.inr ⟨h1.2, h1.1⟩)
    · simp only [h1, ↓reduceIte] at hw; by_cases h2 : w₂ = a ∧ w₁ = b
      · exact False.elim (hNE (Or.inr ⟨h2.2, h2.1⟩) hw)
      · simp only [h2, ↓reduceIte]; exact hU w₁ w₂ hw
  have hF' : IsForestStruct S' := ⟨fun w => by
      dsimp only [S']; rw [hasE_ins, hF.noLoop w]
      by_cases hwa : w = a <;> by_cases hwb : w = b <;> simp [hwa, hwb, hne, hne.symm], fun x z p₁ p₂ hp₁ hp₂ => by
      obtain ⟨hC1ab, hC2ab⟩ := fInsConf (x := x) hNoR; obtain ⟨hC1ba, _⟩ := fInsConf (x := x) hNoBA
      have hUn : ∀ {u₀ v₀ : Fin n} {l₁ r₁ l₂ r₂ : List (Fin n)}, IsSimplePath S x (l₁ ++ [u₀]) u₀ →
          IsSimplePath S v₀ (v₀ :: r₁) z → IsSimplePath S x (l₂ ++ [u₀]) u₀ → IsSimplePath S v₀ (v₀ :: r₂) z →
          l₁ ++ u₀ :: v₀ :: r₁ = l₂ ++ u₀ :: v₀ :: r₂ :=
              fun hl1 hr1 hl2 hr2 => by rw [(append_singleton_eq_iff (hF.uniquePath x _ _ _ hl1 hl2)).1,
          (List.cons.inj (hF.uniquePath _ z _ _ hr1 hr2)).2]
      rcases hSD x p₁ z hp₁ with h1 | ⟨l1, r1, rfl, hl1, hr1⟩ | ⟨l1, r1, rfl, hl1, hr1⟩ <;>
        rcases hSD x p₂ z hp₂ with h2 | ⟨l2, r2, rfl, hl2, hr2⟩ | ⟨l2, r2, rfl, hl2, hr2⟩ <;>
        first
          | exact hF.uniquePath x z _ _ h1 h2 | exact nomatch hC1ab h1 hl2 hr2 | exact nomatch hC1ba h1 hl2 hr2
          | exact nomatch hC1ab h2 hl1 hr1 | exact nomatch hC1ba h2 hl1 hr1 | exact nomatch hC2ab hl1 hl2
          | exact nomatch hC2ab hl2 hl1 | exact hUn hl1 hr1 hl2 hr2⟩
  refine ⟨hF', hU', fun x y z => ?_⟩; have hBrAB := ins_br_iff a b x y z hF hab' hMono hNoR
  have hBrBA := ins_br_iff b a x y z hF hba' hMono hNoBA; constructor
  · rintro ⟨p, hp, hyp⟩; rcases hSD x p z hp with hS | ⟨l1, r1, rfl, hl1, hr1⟩ | ⟨l1, r1, rfl, hl1, hr1⟩
    · exact Or.inl ⟨p, hS, hyp⟩
    · exact Or.inr (Or.inl (hBrAB.mp ⟨l1, r1, hl1, hr1, hp, hyp⟩))
    · exact Or.inr (Or.inr (hBrBA.mp ⟨l1, r1, hl1, hr1, hp, hyp⟩))
  · rintro (⟨p, hp, hyp⟩ | hAB | hBA)
    · exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, ac_mono hMono hp.2.2.2⟩, hyp⟩
    · obtain ⟨_, _, _, _, hc, hy⟩ := hBrAB.mpr hAB; exact ⟨_, hc, hy⟩
    · obtain ⟨_, _, _, _, hc, hy⟩ := hBrBA.mpr hBA; exact ⟨_, hc, hy⟩
private theorem vfDel_step {n} (S : FinStruct graphSchema n) (hF : IsForestStruct S)
    (hU : EdgeOrientUnique S) (a b : Fin n) (habS : S.rel graphRel0 (edgePair a b) = true) :
    let S' := applyUpdate S ⟨.delete, graphRel0, edgePair a b⟩
    IsForestStruct S' ∧ EdgeOrientUnique S' ∧ ∀ (x y z : Fin n), BetweenSpec S' x y z ↔
      BetweenSpec S x y z ∧ ¬ (BetweenSpec S x a z ∧ BetweenSpec S x b z) := by
  intro S'; have habEdge : hasGraphEdge S a b = true := by dsimp only [hasGraphEdge]; rw [habS]; rfl
  have hSub : ∀ w₁ w₂, hasGraphEdge S' w₁ w₂ = true → hasGraphEdge S w₁ w₂ = true :=
    fun w₁ w₂ hw => by dsimp only [S'] at hw; rw [hasE_del S hU habS, Bool.and_eq_true] at hw; exact hw.1
  have spS : ∀ {x z p}, IsSimplePath S' x p z → IsSimplePath S x p z := fun h =>
    ⟨h.1, h.2.1, h.2.2.1, ac_mono hSub h.2.2.2⟩
  have hF' : IsForestStruct S' := ⟨fun w => Bool.eq_false_iff.mpr fun hw =>
      Bool.false_ne_true ((hF.noLoop w).symm.trans (hSub w w hw)),
    fun x z p₁ p₂ hp₁ hp₂ => hF.uniquePath x z _ _ (spS hp₁) (spS hp₂)⟩
  have hU' : EdgeOrientUnique S' := fun w₁ w₂ hw => by
    dsimp only [S'] at hw ⊢; rw [upd_gPair] at hw ⊢; by_cases h1 : w₁ = a ∧ w₂ = b
    · simp [h1] at hw
    · simp only [h1, ↓reduceIte] at hw; by_cases h2 : w₂ = a ∧ w₁ = b <;> simp [h2]; exact hU w₁ w₂ hw
  refine ⟨hF', hU', fun x y z => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, hyp⟩; have hpS := spS hp; refine ⟨⟨p, hpS, hyp⟩, ?_⟩; rintro ⟨⟨_, hpa, ha⟩, ⟨_, hpb, hb⟩⟩
    rw [hF.uniquePath x z _ _ hpa hpS] at ha; rw [hF.uniquePath x z _ _ hpb hpS] at hb
    have hNoAB : hasGraphEdge S' a b = false := by dsimp only [S']; rw [hasE_del S hU habS]; simp
    rcases fb_adj hF habEdge hpS ha hb with ⟨pre, suf, rfl⟩ | ⟨pre, suf, rfl⟩
    · have hR := adj_spR pre (b :: suf) a hp.2.2.2; rw [AdjChain, hNoAB] at hR; cases hR.1
    · have hR := adj_spR pre (a :: suf) b hp.2.2.2; rw [AdjChain, hasGraphEdge_symm _ b a, hNoAB] at hR; cases hR.1
  · rintro ⟨⟨p, hp, hyp⟩, hNotBoth⟩;
    refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, adj_del_pres (fun w₁ w₂ hw h1 h2 => ?_) hp.2.2.2
      fun ⟨ha, hb⟩ => hNotBoth ⟨⟨p, hp, ha⟩, ⟨p, hp, hb⟩⟩⟩, hyp⟩
    dsimp only [S']; rw [hasE_del S hU habS, hw]
    simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨not_and_or.mp h1, not_and_or.mp h2⟩
private theorem vfStepInv {n} (S : FinStruct graphSchema n)
    (hF : IsForestStruct S) (hU : EdgeOrientUnique S) (u : DynUpdate graphSchema n) (hV : match u.op with
      | .insert => u.args ⟨0, z2⟩ ≠ u.args ⟨1, o2⟩ ∧ graphReachBool S (u.args ⟨0, z2⟩) (u.args ⟨1, o2⟩) = false
      | .delete => S.rel graphRel0 (edgePair (u.args ⟨0, z2⟩) (u.args ⟨1, o2⟩)) = true) :
    let S' := applyUpdate S u
    IsForestStruct S' ∧ EdgeOrientUnique S' ∧ ∀ (x y z : Fin n), BetweenSpec S' x y z ↔ match u.op with
      | .insert => let a := u.args ⟨0, z2⟩; let b := u.args ⟨1, o2⟩
          BetweenSpec S x y z ∨ (BetweenSpec S x x a ∧ BetweenSpec S b b z
            ∧ (BetweenSpec S x y a ∨ BetweenSpec S b y z)) ∨
          (BetweenSpec S x x b ∧ BetweenSpec S a a z ∧ (BetweenSpec S x y b ∨ BetweenSpec S a y z))
      | .delete => let a := u.args ⟨0, z2⟩; let b := u.args ⟨1, o2⟩
          BetweenSpec S x y z ∧ ¬ (BetweenSpec S x a z ∧ BetweenSpec S x b z) := by
  dsimp; rcases u with ⟨op, ⟨ridx, hr0⟩, args⟩; obtain rfl : ridx = 0 := by change ridx < 1 at hr0; omega
  let a := args ⟨0, z2⟩; let b := args ⟨1, o2⟩
  have huEq : applyUpdate S ⟨op, graphRel0, args⟩ = applyUpdate S ⟨op, graphRel0, edgePair a b⟩ :=
          by rw [edgePair_ext (t := args)]
  cases op with
  | insert => rw [huEq]; exact vfIns_step S hF hU a b hV.1 hV.2
  | delete => rw [huEq]; exact vfDel_step S hF hU a b hV
private def tripleTuple {n : Nat} (x y z : Fin n) : RelTuple n 3 :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z
private theorem eval_mkB {n k} (hn : 0 < n) (S : FinStruct graphSchema n)
    (Aux : DynConfig betweenAuxSchema zeroFnSchema n) (cs : Fin 0 → Fin n) (env : Fin k → Fin n)
    (t₁ t₂ t₃ : DynTerm zeroFnSchema 0 k) : (mkB t₁ t₂ t₃).eval hn S Aux cs env = Aux.rels.rel betweenRel0
    (tripleTuple (t₁.eval hn Aux.fns cs env) (t₂.eval hn Aux.fns cs env) (t₃.eval hn Aux.fns cs env)) := by
  unfold mkB DynFormula.eval; congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
private theorem fEmptyInv {n} (hn : 0 < n) :
    IsForestStruct (emptyStruct graphSchema n) ∧ EdgeOrientUnique (emptyStruct graphSchema n) ∧
    ∀ x y z : Fin n, (forestReachProg.initConfig hn).rels.rel betweenRel0 (tripleTuple x y z) = true ↔
    BetweenSpec (emptyStruct graphSchema n) x y z := by
  have hNil : ∀ {x z : Fin n} {p : List (Fin n)}, IsSimplePath (emptyStruct graphSchema n) x p z → p = [x] := by
    rintro x z p hp; cases p with
    | nil => cases hp.2.1
    | cons a t => cases t with | nil => injection hp.2.1 with ha; rw [ha] | cons b _ => exact absurd hp.2.2.2.1 (by
      simp [hasGraphEdge, emptyStruct])
  refine ⟨⟨fun _ => rfl, fun x z p₁ p₂ h1 h2 => (hNil h1).trans (hNil h2).symm⟩, fun _ _ h =>
    by simp [emptyStruct] at h, fun x y z => ?_⟩
  rw [show BetweenSpec (emptyStruct graphSchema n) x y z ↔ x = y ∧ y = z from ⟨fun ⟨p, hp, hyp⟩ => by
    have hpEq := hNil hp; have h2 := hp.2.2.1; rw [hpEq] at h2 hyp; injection h2 with hxz
    have hy := List.mem_singleton.mp hyp; exact ⟨hy.symm, hy.trans hxz⟩,
    fun ⟨rfl, rfl⟩ => ⟨[x], ⟨by simp, rfl, rfl, trivial⟩, List.mem_cons_self⟩⟩]
  simp [DynProgram.initConfig, forestReachProg, DynFormula.eval, DynTerm.eval, tripleTuple]
private theorem for_step_val {n} (hn : 0 < n) (S : FinStruct graphSchema n)
    (Aux : DynConfig betweenAuxSchema zeroFnSchema n) (u : DynUpdate graphSchema n) (x y z : Fin n) :
    ((forestReachProg.stepConfig hn S Aux u).rels.rel betweenRel0 (tripleTuple x y z) = true) ↔
      let B u1 u2 u3 := Aux.rels.rel betweenRel0 (tripleTuple u1 u2 u3) = true
      let a := u.args ⟨0, z2⟩; let b := u.args ⟨1, o2⟩; match u.op with
      | .insert => B x y z ∨ (B x x a ∧ B b b z ∧ (B x y a ∨ B b y z)) ∨ (B x x b ∧ B a a z ∧ (B x y b ∨ B a y z))
      | .delete => B x y z ∧ ¬ (B x a z ∧ B x b z) := by
  rcases u with ⟨op, ⟨ridx, hr0⟩, args⟩; obtain rfl : ridx = 0 := by change ridx < 1 at hr0; omega
  dsimp only [DynProgram.stepConfig, forestReachProg]
  have hx0 : appendEnv (tripleTuple x y z) args ⟨0, (by decide : 0 < 3 + 2)⟩ = x := rfl
  have hy1 : appendEnv (tripleTuple x y z) args ⟨1, (by decide : 1 < 3 + 2)⟩ = y := rfl
  have hz2 : appendEnv (tripleTuple x y z) args ⟨2, (by decide : 2 < 3 + 2)⟩ = z := rfl
  have ha3 : appendEnv (tripleTuple x y z) args ⟨3, (by decide : 3 < 3 + 2)⟩ = args ⟨0, z2⟩ := rfl
  have hb4 : appendEnv (tripleTuple x y z) args ⟨4, (by decide : 4 < 3 + 2)⟩ = args ⟨1, o2⟩ := rfl
  cases op <;> simp only [DynFormula.eval, eval_mkB, DynTerm.eval, hx0, hy1, hz2, ha3, hb4,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, and_assoc]
private theorem for_fold_inv {n} (hn : 0 < n) (tr : List (DynUpdate graphSchema n)) :
    ∀ (S : FinStruct graphSchema n) (Aux : DynConfig betweenAuxSchema zeroFnSchema n),
      IsForestStruct S → EdgeOrientUnique S →
      (∀ x y z, Aux.rels.rel betweenRel0 (tripleTuple x y z) = true ↔ BetweenSpec S x y z) → IsValidForestTrace S tr →
      let st := tr.foldl (fun ⟨S', Aux'⟩ u => (applyUpdate S' u, forestReachProg.stepConfig hn S' Aux' u)) (S, Aux)
      IsForestStruct st.1 ∧ EdgeOrientUnique st.1 ∧
      (∀ x y z, st.2.rels.rel betweenRel0 (tripleTuple x y z) = true ↔ BetweenSpec st.1 x y z) := by
          induction tr with
  | nil => intro S Aux hF hU hInv _; exact ⟨hF, hU, hInv⟩
  | cons u tr ih =>
      intro S Aux hF hU hInv hTrace; rcases u with ⟨op, ⟨ridx, hr0⟩, args⟩;
          obtain rfl : ridx = 0 := by change ridx < 1 at hr0; omega
      dsimp [IsValidForestTrace] at hTrace; let u' : DynUpdate graphSchema n := ⟨op, ⟨0, hr0⟩, args⟩
      let a := args ⟨0, z2⟩; let b := args ⟨1, o2⟩; have hValid : match u'.op with
          | .insert => a ≠ b ∧ graphReachBool S a b = false | .delete => S.rel graphRel0 (edgePair a b) = true :=
            by cases op <;> [exact ⟨hTrace.1, hTrace.2.1⟩; exact hTrace.1]
      obtain ⟨hF', hU', hBetween⟩ := vfStepInv S hF hU u' hValid
      exact ih (applyUpdate S u') (forestReachProg.stepConfig hn S Aux u') hF' hU'
        (fun x y z => by rw [for_step_val hn S Aux u' x y z, hBetween x y z]; cases op <;> simp only [hInv, u'])
        (by cases op <;> [exact hTrace.2.2; exact hTrace.2])
private theorem forestReachProg_maintains : forestReachProg.Maintains forestReachProblem := fun n hn tr hValid q => by
  have hnPos := p2 hn; obtain ⟨hF0, hU0, hInv0⟩ := fEmptyInv hnPos
  obtain ⟨_, _, hInvEnd⟩ := for_fold_inv hnPos tr (emptyStruct graphSchema n)
    (forestReachProg.initConfig hnPos) hF0 hU0 hInv0 hValid
  let rt := forestReachProg.runTrace hnPos tr
  have hEval : forestReachProg.evalAt hnPos tr q = rt.2.rels.rel betweenRel0 (tripleTuple (q 0) (q 0) (q 1)) := by
    unfold DynProgram.evalAt; change (mkB (.var ⟨0, z2⟩) (.var ⟨0, z2⟩) (.var ⟨1, o2⟩)).eval
      hnPos rt.1 rt.2 (constVal n hnPos) q = _
    dsimp [mkB, DynFormula.eval, DynTerm.eval]; congr 1; funext i
    match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hInvEnd' : rt.2.rels.rel betweenRel0 (tripleTuple (q 0) (q 0) (q 1)) = true ↔
      BetweenSpec rt.1 (q 0) (q 0) (q 1) := hInvEnd (q 0) (q 0) (q 1)
  dsimp [forestReachProblem]
  rw [Bool.eq_iff_iff, hEval, hInvEnd', forestReachProg.runTrace_fst hnPos tr, reachBool_iff_sp]
  exact ⟨fun ⟨p, hp, _⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, hp, head?_mem hp.2.1⟩⟩
/-- **`ForestReach ∈ DynProp`:** Undirected forest reachability belongs to `InDynProp`. -/
theorem forestReach_in_dynProp : InDynProp forestReachProblem := ⟨forestReachProg, rfl, forestReachProg_maintains⟩
/-- **`ForestReach ∈ DynFO`:** Undirected forest reachability belongs to `InDynFO`. -/
theorem forestReach_in_dynFO : InDynFO forestReachProblem :=
  dynQF_subset_dynFO (dynProp_subset_dynQF forestReach_in_dynProp)
/-- Concrete `decide` witness for `forestReachProg` on 4 vertices (`Reach 0 1 = true`, `Reach 0 3 = false`). -/
theorem forestReach_witness_n4 :
    let tr : List (DynUpdate graphSchema 4) := [⟨.insert, ⟨0, by decide⟩, edgePair ⟨0, by decide⟩ ⟨1, by decide⟩⟩,
      ⟨.insert, ⟨0, by decide⟩, edgePair ⟨1, by decide⟩ ⟨2, by decide⟩⟩,
      ⟨.insert, ⟨0, by decide⟩, edgePair ⟨2, by decide⟩ ⟨3, by decide⟩⟩,
      ⟨.delete, ⟨0, by decide⟩, edgePair ⟨1, by decide⟩ ⟨2, by decide⟩⟩]
    forestReachProg.evalAt (by decide) tr (edgePair ⟨0, by decide⟩ ⟨1, by decide⟩) = true ∧
    forestReachProg.evalAt (by decide) tr (edgePair ⟨0, by decide⟩ ⟨3, by decide⟩) = false := by
  intro tr; have hVal : IsValidForestTrace (emptyStruct graphSchema 4) tr :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  exact ⟨(forestReachProg_maintains 4 (by decide) tr hVal _).trans (by decide),
    (forestReachProg_maintains 4 (by decide) tr hVal _).trans (by decide)⟩
/-! ## Section 5: Context-Free `Dyck₁` in `DynFO = DynAC⁰` & Prior-Art Attribution -/
/-- Dyck₁ word schema: unary relations `Open(x)` (`0`) and `Close(x)` (`1`). -/
abbrev dyckSchema : RelSchema where numRels := 2; arity _ := 1
/-- `Dyck₁` schema: `EqZero(x)` (`1`), `PosBal(x, m)` (`2`), `NegBal(x, m)` (`2`) for prefix balance `[-n, +n]`. -/
abbrev dyckAuxSchema : RelSchema where numRels := 3; arity j := if j.val = 0 then 1 else 2
private abbrev dyckIn0 : Fin dyckSchema.numRels := ⟨0, Nat.zero_lt_two⟩
private abbrev dyckIn1 : Fin dyckSchema.numRels := ⟨1, Nat.one_lt_two⟩
private abbrev dyckAux0 : Fin dyckAuxSchema.numRels := ⟨0, Nat.zero_lt_succ 2⟩
private abbrev dyckAux1 : Fin dyckAuxSchema.numRels := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
private abbrev dyckAux2 : Fin dyckAuxSchema.numRels := ⟨2, Nat.lt_succ_self 2⟩
/-- Character weight in `ℤ` at position `i`: `+1` for `Open`, `-1` for `Close`, `0` if both/neither. -/
def dyckWeight {n : Nat} (S : FinStruct dyckSchema n) (i : Fin n) : Int :=
  (if S.rel dyckIn0 (fun _ => i) then (1 : Int) else 0) + (if S.rel dyckIn1 (fun _ => i) then (-1 : Int) else 0)
/-- Signed prefix balance `∑_{i ≤ x} weight(i)` in `[-n, +n]`. -/
def dyckPrefixBal {n : Nat} (S : FinStruct dyckSchema n) (x : Fin n) : Int :=
  ((List.finRange n).filter (fun i => decide (i.val ≤ x.val))).foldl (fun acc i => acc + dyckWeight S i) 0
/-- Exact `Dyck₁` well-balancedness check over `Fin n` (`n ≥ 1`): all prefixes `≥ 0` and total `0`. -/
def isDyck1Bool (n : Nat) (S : FinStruct dyckSchema n) : Bool := if hn : 0 < n then
    finAllBool (fun x : Fin n => decide (0 ≤ dyckPrefixBal S x)) &&
    decide (dyckPrefixBal S ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) else true
/-- Dynamic `Dyck₁` problem over `dyckSchema`. -/
def dyck1Problem : DynProblem dyckSchema 0 := totalDynProblem fun n S _ => isDyck1Bool n S
private def foSuccDyn {σ τ : RelSchema} {k : Nat} (x y : Fin k) : DynFormula σ τ zeroFnSchema 0 true true k :=
  .and (.lt rfl (.var x) (.var y)) (.all rfl (.not (.and (.lt rfl (.var x.castSucc) (.var (Fin.last k)))
      (.lt rfl (.var (Fin.last k)) (.var y.castSucc)))))
private def foMaxDyn {σ τ : RelSchema} {k : Nat} (x : Fin k) : DynFormula σ τ zeroFnSchema 0 true true k :=
  .all rfl (.not (.lt rfl (.var x.castSucc) (.var (Fin.last k))))
private def foZeroDyn {σ τ : RelSchema} {k : Nat} (x : Fin k) : DynFormula σ τ zeroFnSchema 0 true true k :=
  .all rfl (.not (.lt rfl (.var (Fin.last k)) (.var x.castSucc)))
private def dyckIsChanged {k : Nat} (op : DynOp) (r : Fin 2) (u : DynTerm zeroFnSchema 0 k) :
    DynFormula dyckSchema dyckAuxSchema zeroFnSchema 0 true true k :=
  match op with | .insert => .not (.inRel r fun _ => u) | .delete => .inRel r fun _ => u
private def dyckDeltaPos (op : DynOp) (r : Fin 2) : Bool :=
  (op == .insert && r.val == 0) || (op == .delete && r.val == 1)
private def dyckSignedUpd (op : DynOp) (r : Fin 2) (j : Fin dyckAuxSchema.numRels) (pos : Bool) :
    DynFormula dyckSchema dyckAuxSchema zeroFnSchema 0 true true 3 :=
  let x : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩; let m : Fin 3 := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
  let u : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩; let same := .auxRel j fun i => if i.val = 0 then .var x else .var m
  let eqZ0 := .and (foZeroDyn m) (.auxRel dyckAux0 fun _ => .var x)
  let pred := .ex rfl (.and (foSuccDyn (Fin.last 3) m.castSucc)
    (.auxRel j fun i => if i.val = 0 then .var x.castSucc else .var (Fin.last 3)))
  let succ := .ex rfl (.and (foSuccDyn m.castSucc (Fin.last 3))
    (.auxRel j fun i => if i.val = 0 then .var x.castSucc else .var (Fin.last 3)))
  let sameDir := cond pos (dyckDeltaPos op r) (!(dyckDeltaPos op r)); let shift := cond sameDir (.or eqZ0 pred) succ
  .or (.and (.lt rfl (.var x) (.var u)) same) (.and (.not (.lt rfl (.var x) (.var u)))
      (.or (.and (dyckIsChanged op r (.var u)) shift) (.and (.not (dyckIsChanged op r (.var u))) same)))
/-- Explicit computable `DynFO` program maintaining `Dyck₁` prefix balances `[-n, +n]`. -/
def dyck1Prog : DynProgram dyckSchema 0 true true :=
  { τ := dyckAuxSchema, fnσ := zeroFnSchema, nConsts := 0, initFn := fun f => Fin.elim0 f
    updFn := fun _ _ f => Fin.elim0 f
    initRel := fun j => match j with
      | ⟨0, _⟩ => .boolConst true | ⟨1, _⟩ => .boolConst false | ⟨2, _⟩ => .boolConst false
    updRel := fun op r j => match j with
      | ⟨0, _⟩ =>
          let x : Fin 2 := ⟨0, Nat.zero_lt_two⟩; let u : Fin 2 := ⟨1, Nat.one_lt_two⟩
          let eqZ := .auxRel dyckAux0 fun _ => .var x
          let sh (j' : Fin dyckAuxSchema.numRels) : DynFormula dyckSchema dyckAuxSchema zeroFnSchema 0 true true 2 :=
            .ex rfl (.and (foZeroDyn (Fin.last 2))
              (.auxRel j' fun i => if i.val = 0 then .var x.castSucc else .var (Fin.last 2)))
          .or (.and (.lt rfl (.var x) (.var u)) eqZ) (.and (.not (.lt rfl (.var x) (.var u)))
            (.or (.and (dyckIsChanged op r (.var u)) (cond (dyckDeltaPos op r) (sh dyckAux2) (sh dyckAux1)))
              (.and (.not (dyckIsChanged op r (.var u))) eqZ)))
      | ⟨1, _⟩ => dyckSignedUpd op r dyckAux1 true | ⟨2, _⟩ => dyckSignedUpd op r dyckAux2 false
    query := .and (.all rfl (.all rfl (.not (.auxRel dyckAux2 fun i =>
        if i.val = 0 then .var ⟨0, Nat.zero_lt_two⟩ else .var ⟨1, Nat.one_lt_two⟩))))
      (.ex rfl (.and (foMaxDyn ⟨0, Nat.zero_lt_one⟩) (.auxRel dyckAux0 fun _ => .var ⟨0, Nat.zero_lt_one⟩))) }
private def DyckAuxInv {n : Nat} (S : FinStruct dyckSchema n) (Aux : DynConfig dyckAuxSchema zeroFnSchema n) : Prop :=
  ∀ x : Fin n, (Aux.rels.rel dyckAux0 (fun _ => x) = true ↔ dyckPrefixBal S x = 0) ∧
    (∀ m : Fin n, Aux.rels.rel dyckAux1 (edgePair x m) = true ↔ dyckPrefixBal S x = (m.val : Int) + 1) ∧
    (∀ m : Fin n, Aux.rels.rel dyckAux2 (edgePair x m) = true ↔ dyckPrefixBal S x = -((m.val : Int) + 1))
private theorem snocEnv_castSucc {n k} (env : Fin k → Fin n) (v : Fin n) (i : Fin k) :
    snocEnv env v i.castSucc = env i := snocEnv_lt env v i.castSucc i.isLt
private theorem foZeroDyn_eval {σ τ} {n k} (hn : 0 < n) (S : FinStruct σ n)
    (Aux : DynConfig τ zeroFnSchema n) (cs : Fin 0 → Fin n) (env : Fin k → Fin n) (x : Fin k) :
    (foZeroDyn x).eval hn S Aux cs env = true ↔ (env x).val = 0 := by
  unfold foZeroDyn DynFormula.eval; rw [finAllBool_iff]; constructor
  · intro h; by_contra hne; have hq := h ⟨0, hn⟩
    simp only [DynFormula.eval, DynTerm.eval, snocEnv_finLast, snocEnv_castSucc, Bool.not_eq_true',
      decide_eq_false_iff_not] at hq; exact hq (Nat.pos_of_ne_zero hne)
  · intro hx q; simp only [DynFormula.eval, DynTerm.eval, snocEnv_finLast, snocEnv_castSucc, Bool.not_eq_true',
    decide_eq_false_iff_not]; omega
private theorem foMaxDyn_eval {σ τ} {n k} (hn : 0 < n) (S : FinStruct σ n)
    (Aux : DynConfig τ zeroFnSchema n) (cs : Fin 0 → Fin n) (env : Fin k → Fin n) (x : Fin k) :
    (foMaxDyn x).eval hn S Aux cs env = true ↔ (env x).val + 1 = n := by
  unfold foMaxDyn DynFormula.eval; rw [finAllBool_iff]; constructor
  · intro h; by_contra hne; have hq := h ⟨(env x).val + 1, by have := (env x).isLt; omega⟩
    simp only [DynFormula.eval, DynTerm.eval, snocEnv_finLast, snocEnv_castSucc, Bool.not_eq_true',
      decide_eq_false_iff_not] at hq; exact hq (Nat.lt_succ_self _)
  · intro _ q; simp only [DynFormula.eval, DynTerm.eval, snocEnv_finLast, snocEnv_castSucc, Bool.not_eq_true',
    decide_eq_false_iff_not]; have := q.isLt; omega
private theorem foSuccDyn_eval {σ τ} {n k} (hn : 0 < n) (S : FinStruct σ n)
    (Aux : DynConfig τ zeroFnSchema n) (cs : Fin 0 → Fin n) (env : Fin k → Fin n) (x y : Fin k) :
    (foSuccDyn x y).eval hn S Aux cs env = true ↔ (env x).val + 1 = (env y).val := by
  dsimp [foSuccDyn, DynFormula.eval]; rw [Bool.and_eq_true, finAllBool_iff]; dsimp [DynTerm.eval]; constructor
  · rintro ⟨hlt, hall⟩; have hlt' := of_decide_eq_true hlt; by_contra hne
    have hq := hall ⟨(env x).val + 1, by have := (env y).isLt; omega⟩
    simp only [snocEnv_finLast, snocEnv_castSucc, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hq; rcases hq with h1 | h2 <;> [exact h1 (Nat.lt_succ_self _); exact h2 (by
          omega)]
  · intro hEq; refine ⟨decide_eq_true (by omega), fun q => ?_⟩
    simp only [snocEnv_finLast, snocEnv_castSucc, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega
private theorem dyckBal_le {n} (S : FinStruct dyckSchema n) (x : Fin n) :
    -((x.val : Int) + 1) ≤ dyckPrefixBal S x ∧ dyckPrefixBal S x ≤ (x.val : Int) + 1 := by
  unfold dyckPrefixBal; set xs := (List.finRange n).filter (fun i => decide (i.val ≤ x.val))
  have hB : ∀ (ys : List (Fin n)) (init : Int), init - ys.length ≤ ys.foldl (fun a i => a + dyckWeight S i) init ∧
      ys.foldl (fun a i => a + dyckWeight S i) init ≤ init + ys.length := fun ys => by
          induction ys with
    | nil => intro _; simp
    | cons y _ ih =>
        intro init; simp only [List.foldl_cons, List.length_cons]
        have hw : -1 ≤ dyckWeight S y ∧ dyckWeight S y ≤ 1 :=
            by unfold dyckWeight; cases S.rel dyckIn0 (fun _ => y) <;> cases S.rel dyckIn1 (fun _ => y) <;> decide
        have := ih (init + dyckWeight S y); omega
  have hxsLen : xs.length ≤ x.val + 1 := by
    simpa [List.length_map, List.length_range] using nd_len_le (xs.map Fin.val) (List.range (x.val + 1))
      (((List.nodup_finRange n).filter _).map Fin.val_injective) fun v hv => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv; exact List.mem_range.mpr
          (Nat.lt_succ_of_le (of_decide_eq_true (List.mem_filter.mp hy).2))
  have hb0 := hB xs 0; omega
private theorem dyckBal_0 {n} (x : Fin n) : dyckPrefixBal (emptyStruct dyckSchema n) x = 0 := by
  unfold dyckPrefixBal; have hz : ∀ (ys : List (Fin n)) (acc : Int),
      (∀ i ∈ ys, dyckWeight (emptyStruct dyckSchema n) i = 0) →
      ys.foldl (fun a i => a + dyckWeight (emptyStruct dyckSchema n) i) acc = acc := by
          intro ys; induction ys with
    | nil => intro _ _; rfl
    | cons a t ih =>
        intro acc h; simp only [List.foldl_cons, h a List.mem_cons_self, Int.add_zero]
        exact ih _ fun b hb => h b (List.mem_cons_of_mem a hb)
  exact hz _ 0 fun _ _ => rfl
private theorem updDyck {n} (S : FinStruct dyckSchema n)
    (u : DynUpdate dyckSchema n) (r : Fin 2) (i : Fin n) : (applyUpdate S u).rel r (fun _ => i) =
    if r = u.relIdx ∧ i = u.args 0 then (u.op == .insert) else S.rel r (fun _ => i) := by
  rcases u with ⟨op, ridx, args⟩; unfold applyUpdate; by_cases hre : r = ridx
  · subst hre; simp only [teq1]
    exact ite_congr (decide_eq_true_eq.trans (true_and _).symm) (fun _ => by cases op <;> rfl) (fun _ => rfl)
  · exact (dite_eq_right_iff.mpr fun h => absurd h hre).trans (ite_eq_right_iff.mpr fun h => absurd h.1 hre).symm
private theorem flCongr {α : Type} (h₁ h₂ : α → Int) : ∀ (ys : List α) (z : Int), (∀ y ∈ ys, h₁ y = h₂ y) →
    ys.foldl (fun acc y => acc + h₁ y) z = ys.foldl (fun acc y => acc + h₂ y) z
  | [], _, _ => rfl
  | y :: ys, z, hz => by
      simp only [List.foldl_cons, hz y List.mem_cons_self]
      exact flCongr h₁ h₂ ys _ fun w hw => hz w (List.mem_cons_of_mem y hw)
private theorem flShift {α : Type} (h : α → Int) : ∀ (ys : List α) (z c : Int),
    ys.foldl (fun acc y => acc + h y) (z + c) = ys.foldl (fun acc y => acc + h y) z + c
  | [], _, _ => rfl
  | y :: ys, z, c => by simp only [List.foldl_cons]; rw [Int.add_right_comm z c (h y)]; exact flShift h ys (z + h y) c
private theorem flTog {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (a : α) (f g : α → Int), (∀ y, y ≠ a → g y = f y) → ∀ (init : Int),
    xs.foldl (fun acc x => acc + g x) init = xs.foldl (fun acc x => acc + f x) init + if a ∈ xs then g a - f a else 0
  | [], _, _, _, _, _, _ => by simp
  | x :: xs, hnd, a, f, g, hne, init => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd; simp only [List.foldl_cons]; by_cases hax : a = x
      · subst hax; rw [flCongr g f xs (init + g a) fun y hy => hne y fun hc => hx_nin (hc ▸ hy),
          show init + g a = (init + f a) + (g a - f a) by omega, flShift]; simp
      · rw [hne x fun hc => hax hc.symm, flTog xs hxs_nd a f g hne (init + f x)]; simp [List.mem_cons, hax]
private def dyckChanged {n : Nat} (S : FinStruct dyckSchema n) (u : DynUpdate dyckSchema n) : Bool :=
  let u0 := u.args 0; match u.op with | .insert => !(S.rel u.relIdx fun _ => u0) | .delete => S.rel u.relIdx fun _ => u0
private def dyckSgnInt (pos : Bool) : Int := cond pos 1 (-1)
private theorem dyckW_tog_aux (r0 : Bool) (op : DynOp) (b0 b1 : Bool) :
    ((if (if r0 then (op == .insert) else b0) = true then (1 : Int) else 0) +
      (if (if !r0 then (op == .insert) else b1) = true then (-1 : Int) else 0)) -
      ((if b0 = true then (1 : Int) else 0) + (if b1 = true then (-1 : Int) else 0)) =
    if (match op with | .insert => !(if r0 then b0 else b1) | .delete => (if r0 then b0 else b1)) = true
    then dyckSgnInt ((op == .insert && r0) || (op == .delete && !r0)) else 0 :=
        by cases r0 <;> cases op <;> cases b0 <;> cases b1 <;> rfl
private theorem dyckW_tog {n} (S : FinStruct dyckSchema n) (op : DynOp) (r : Fin 2) (args : RelTuple n 1) :
    let u0 := args 0; dyckWeight (applyUpdate S ⟨op, r, args⟩) u0 - dyckWeight S u0 =
      if dyckChanged S ⟨op, r, args⟩ = true then dyckSgnInt (dyckDeltaPos op r) else 0 := by
  intro u0; unfold dyckWeight dyckChanged dyckDeltaPos; have hSelf : (u0 = args 0) = True := eq_self _
  match r with
  | ⟨0, _⟩ =>
      simp only [updDyck, show dyckIn1 ≠ dyckIn0 by decide, ↓reduceIte, hSelf, and_true]
      exact dyckW_tog_aux true op _ _
  | ⟨1, _⟩ =>
      simp only [updDyck, show dyckIn0 ≠ dyckIn1 by decide, ↓reduceIte, hSelf, and_true]
      exact dyckW_tog_aux false op _ _
private theorem dyckBal_upd {n} (S : FinStruct dyckSchema n) (u : DynUpdate dyckSchema n) (x : Fin n) :
    dyckPrefixBal (applyUpdate S u) x = dyckPrefixBal S x +
    if (u.args 0).val ≤ x.val ∧ dyckChanged S u = true then dyckSgnInt
    (dyckDeltaPos u.op u.relIdx) else 0 := by
  rcases u with ⟨op, r, args⟩; let u0 := args 0; unfold dyckPrefixBal
  set xs := (List.finRange n).filter (fun i => decide (i.val ≤ x.val))
  have hNe : ∀ i : Fin n, i ≠ u0 → dyckWeight (applyUpdate S ⟨op, r, args⟩) i = dyckWeight S i := fun i hi => by
    unfold dyckWeight; rw [updDyck S _ dyckIn0 i, updDyck S _ dyckIn1 i]
    simp only [show ¬ (dyckIn0 = r ∧ i = args 0) from fun h => hi h.2,
      show ¬ (dyckIn1 = r ∧ i = args 0) from fun h => hi h.2, ↓reduceIte]
  rw [flTog xs ((List.nodup_finRange n).filter _) u0 (dyckWeight S) _ hNe 0]
  have hPoint := dyckW_tog S op r args; dsimp only at hPoint
  have hMem : u0 ∈ xs ↔ u0.val ≤ x.val := by simp [xs, List.mem_filter, List.mem_finRange]
  by_cases hle : u0.val ≤ x.val
  · simp only [hMem.mpr hle, ↓reduceIte]; rw [hPoint]
    exact congrArg (dyckPrefixBal S x + ·) (ite_congr (propext (and_iff_right hle).symm) (fun _ => rfl) (fun _ => rfl))
  · have hNot : u0 ∉ xs := fun hc => hle (hMem.mp hc)
    have hcond : ¬ ((args 0).val ≤ x.val ∧ dyckChanged S ⟨op, r, args⟩ = true) := fun h => hle h.1
    simp only [hNot, ↓reduceIte, hcond, Int.add_zero]
private theorem dyckChg_ev {n k} (hn : 0 < n) (S : FinStruct dyckSchema n)
    (Aux : DynConfig dyckAuxSchema zeroFnSchema n) (cs : Fin 0 → Fin n) (env : Fin k → Fin n)
    (u : DynUpdate dyckSchema n) (v : DynTerm zeroFnSchema 0 k) (hv : v.eval hn Aux.fns cs env = u.args 0) :
    (dyckIsChanged u.op u.relIdx v).eval hn S Aux cs env = dyckChanged S u := by
  dsimp only [dyckIsChanged, dyckChanged]; cases u.op <;> simp only [DynFormula.eval] <;>
    rw [show (fun _ : Fin 1 => v.eval hn Aux.fns cs env) = (fun _ => u.args 0) from funext fun _ => hv]
private theorem dyckGate_iff {Xlt Old Shf Tgt : Prop} (Chg : Bool) (hLt : Xlt → (Old ↔ Tgt))
    (hChg : ¬ Xlt → Chg = true → (Shf ↔ Tgt)) (hKeep : ¬ Xlt → Chg = false → (Old ↔ Tgt)) :
    ((Xlt ∧ Old) ∨ (¬ Xlt ∧ ((Chg = true ∧ Shf) ∨ (Chg = false
        ∧ Old)))) ↔ Tgt := by by_cases hX : Xlt <;> cases hC : Chg <;> simp [hX, hC, hLt, hChg, hKeep]
private theorem dyckAux_pair {τ} {n k} (hn : 0 < n)
    (Aux : DynConfig τ zeroFnSchema n) (cs : Fin 0 → Fin n) (env : Fin k → Fin n) (j : Fin τ.numRels) (a b : Fin k) :
    (Aux.rels.rel j fun i => DynTerm.eval hn Aux.fns cs env
    (if i.val = 0 then (.var a : DynTerm zeroFnSchema 0 k) else .var b)) =
    Aux.rels.rel j (fun i => if i.val = 0 then env a else env b) :=
        by congr 1; funext i; by_cases h0 : i.val = 0 <;> simp [h0, DynTerm.eval]
private theorem d1_step0_iff {n} (hn : 0 < n) (bal s : Int) (hs : s = 1 ∨ s = -1)
    {P : Fin n → Prop} (hP : ∀ q : Fin n, P q ↔ bal = s * ((q.val : Int) + 1)) :
    (∃ q : Fin n, q.val = 0 ∧ P q) ↔ bal + -s = 0 :=
  ⟨fun ⟨q, hq0, hqR⟩ => by have h := (hP q).mp hqR; rw [hq0] at h; rcases hs with rfl | rfl <;> omega,
   fun hb => ⟨⟨0, hn⟩, rfl, (hP ⟨0, hn⟩).mpr (by rcases hs with rfl | rfl <;> (dsimp; omega))⟩⟩
private theorem d1_stepS_same {n} (m : Fin n) (bal s : Int) (hs : s = 1 ∨ s = -1) :
    ((m.val = 0 ∧ bal = 0) ∨ ∃ p : Fin n, p.val + 1 = m.val ∧ bal = s * ((p.val : Int) + 1)) ↔
      bal + s = s * ((m.val : Int) + 1) := by rcases hs with rfl | rfl <;>
    (constructor
     · rintro (⟨h0, rfl⟩ | ⟨p, hp, rfl⟩); rw [h0]; rfl; rw [← hp]; push_cast; omega
     · intro hb; by_cases h0 : m.val = 0
       · exact Or.inl ⟨h0, by rw [h0] at hb; omega⟩
       · refine Or.inr ⟨⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩,
           Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ?_⟩
         dsimp; have hS : ((m.val - 1 : Nat) : Int) + 1 = m.val := by omega
         omega)
private theorem d1_stepS_opp {n} (m : Fin n) (bal s : Int) (hs : s = 1 ∨ s = -1)
    (hlo : -(n : Int) ≤ bal) (hhi : bal ≤ n) :
    (∃ q : Fin n, m.val + 1 = q.val ∧ bal = s * ((q.val : Int) + 1)) ↔ bal + -s = s * ((m.val : Int) + 1) := by
        rcases hs with rfl | rfl <;> exact ⟨by rintro ⟨q, hq, rfl⟩; rw [← hq]; push_cast; omega,
    fun hb => have hm1 : m.val + 1 < n := by omega
    ⟨⟨m.val + 1, hm1⟩, rfl, by dsimp; omega⟩⟩
private theorem dbz_lt {n} (S : FinStruct dyckSchema n) (u : DynUpdate dyckSchema n) {x : Fin n}
    (h : x.val < (u.args 0).val) : dyckPrefixBal (applyUpdate S u) x = dyckPrefixBal S x := by
        rw [dyckBal_upd, show (if (u.args 0).val ≤ x.val ∧ dyckChanged S u = true then
    dyckSgnInt (dyckDeltaPos u.op u.relIdx) else 0) = 0 by simp only [Nat.not_le_of_gt h, false_and, ↓reduceIte],
    Int.add_zero]
private theorem dbz_nc {n} (S : FinStruct dyckSchema n) (u : DynUpdate dyckSchema n) (x : Fin n)
    (h : dyckChanged S u = false) : dyckPrefixBal (applyUpdate S u) x = dyckPrefixBal S x := by
        rw [dyckBal_upd, show (if (u.args 0).val ≤ x.val ∧ dyckChanged S u = true then
    dyckSgnInt (dyckDeltaPos u.op u.relIdx) else 0) = 0 by simp [h], Int.add_zero]
private theorem d1_step0 {n} (hn : 0 < n) (S : FinStruct dyckSchema n)
    (Aux : DynConfig dyckAuxSchema zeroFnSchema n) (hInv : DyckAuxInv S Aux) (u : DynUpdate dyckSchema n) (x : Fin n) :
    (dyck1Prog.stepConfig hn S Aux u).rels.rel dyckAux0 (fun _ => x) = true ↔ dyckPrefixBal (applyUpdate S u) x = 0 :=
  by
  have hChg := dyckChg_ev hn S Aux (constVal (nConsts := 0) n hn)
    (appendEnv (fun _ : Fin 1 => x) u.args) u (.var ⟨1, o2⟩) rfl
  have hv0 : appendEnv (fun _ : Fin 1 => x) u.args ⟨0, z2⟩ = x := rfl
  have hv1 : appendEnv (fun _ : Fin 1 => x) u.args ⟨1, o2⟩ = u.args 0 := rfl
  dsimp only [DynProgram.stepConfig, dyck1Prog]
  change (DynFormula.eval hn S Aux (constVal (nConsts := 0) n hn) (appendEnv (fun _ : Fin 1 => x) u.args) _ = true) ↔ _
  have hBalUpd := dyckBal_upd S u x
  simp only [DynFormula.eval, DynTerm.eval, hChg, hv0, hv1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  refine dyckGate_iff (dyckChanged S u) (fun hlt => by rw [dbz_lt S u hlt]; exact (hInv x).1)
    (fun hge hch => by
      rw [hBalUpd]; simp only [Nat.not_lt.mp hge, hch, and_self, ↓reduceIte]
      cases hdp : dyckDeltaPos u.op u.relIdx <;> simp only [Bool.cond_false, Bool.cond_true, dyckSgnInt,
        DynFormula.eval, dyckAux_pair, finAnyBool_iff, Bool.and_eq_true, snocEnv_castSucc, snocEnv_finLast,
        hv0, foZeroDyn_eval]
      · exact d1_step0_iff hn _ 1 (Or.inl rfl) fun q => by rw [Int.one_mul]; exact (hInv x).2.1 q
      · exact d1_step0_iff hn _ (-1) (Or.inr rfl) fun q => by rw [Int.neg_one_mul]; exact (hInv x).2.2 q)
    (fun _ hnot => by rw [dbz_nc S u x hnot]; exact (hInv x).1)
private theorem d1_stepS {n} (hn : 0 < n) (S : FinStruct dyckSchema n)
    (Aux : DynConfig dyckAuxSchema zeroFnSchema n) (hInv : DyckAuxInv S Aux)
    (u : DynUpdate dyckSchema n) (x m : Fin n) (j : Fin dyckAuxSchema.numRels) (pos : Bool)
    (hJ : ∀ a b : Fin n, Aux.rels.rel j (fun i => if i.val = 0 then a else b) = true ↔
    dyckPrefixBal S a = dyckSgnInt pos * ((b.val : Int) + 1)) :
    (dyckSignedUpd u.op u.relIdx j pos).eval hn S Aux (constVal (nConsts := 0) n hn)
    (appendEnv (edgePair x m) u.args) = true ↔ dyckPrefixBal (applyUpdate S u) x = dyckSgnInt pos *
    ((m.val : Int) + 1) := by
  have hBx := dyckBal_le S x; have hxN := Int.ofNat_le.mpr x.isLt
  have hlo : -(n : Int) ≤ dyckPrefixBal S x := le_trans (Int.neg_le_neg hxN) hBx.1
  have hhi : dyckPrefixBal S x ≤ n := le_trans hBx.2 hxN
  have hChg := dyckChg_ev hn S Aux (constVal (nConsts := 0) n hn) (appendEnv (edgePair x m) u.args) u
    (.var ⟨2, Nat.lt_succ_self 2⟩) rfl; have hE0 : ∀ h, appendEnv (edgePair x m) u.args ⟨0, h⟩ = x := fun _ => rfl
  have hE1 : ∀ h, appendEnv (edgePair x m) u.args ⟨1, h⟩ = m := fun _ => rfl
  have hE2 : ∀ h, appendEnv (edgePair x m) u.args ⟨2, h⟩ = u.args 0 := fun _ => rfl; have hBalUpd := dyckBal_upd S u x
  dsimp only [dyckSignedUpd]; simp only [DynFormula.eval, dyckAux_pair, DynTerm.eval, hChg, hE0, hE1, hE2,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  refine dyckGate_iff (dyckChanged S u) (fun hlt => by rw [dbz_lt S u hlt]; exact hJ x m)
    (fun hge hch => ?_) (fun _ hnot => by rw [dbz_nc S u x hnot]; exact hJ x m)
  rw [hBalUpd]; simp only [Nat.not_lt.mp hge, hch, and_self, ↓reduceIte]
  cases hdp : dyckDeltaPos u.op u.relIdx <;> cases pos <;> simp only [Bool.cond_false, Bool.cond_true, Bool.not_false,
    Bool.not_true, DynFormula.eval, dyckAux_pair, DynTerm.eval, Bool.or_eq_true, Bool.and_eq_true, finAnyBool_iff,
    foZeroDyn_eval, foSuccDyn_eval, snocEnv_castSucc, snocEnv_finLast, hE0, hE1, hJ, (hInv x).1, dyckSgnInt]
  · exact d1_stepS_same m _ (-1) (Or.inr rfl)
  · exact d1_stepS_opp m _ 1 (Or.inl rfl) hlo hhi
  · exact d1_stepS_opp m _ (-1) (Or.inr rfl) hlo hhi
  · exact d1_stepS_same m _ 1 (Or.inl rfl)
private theorem d1_runInv {n} (hn : 0 < n) (tr : List (DynUpdate dyckSchema n)) :
    (dyck1Prog.runTrace hn tr).1 = applyTrace (emptyStruct dyckSchema n) tr ∧
    DyckAuxInv (dyck1Prog.runTrace hn tr).1 (dyck1Prog.runTrace hn tr).2 := by
  induction tr using List.reverseRecOn with
  | nil => refine ⟨rfl, fun x => ⟨?_, fun m => ?_, fun m => ?_⟩⟩ <;>
        (dsimp [DynProgram.runTrace, List.foldl_nil, DynProgram.initConfig, dyck1Prog, DynFormula.eval];
          rw [dyckBal_0]; try simp; try omega)
  | append_singleton tr u ih =>
      obtain ⟨hS, hInv⟩ := ih; rw [DynProgram.runTrace_snoc]; dsimp only
      let S := applyTrace (emptyStruct dyckSchema n) tr; let Aux := (dyck1Prog.runTrace hn tr).2
      have hInvS : DyckAuxInv S Aux := by dsimp [S, Aux]; rw [← hS]; exact hInv
      refine ⟨by rw [hS]; simp [applyTrace, List.foldl_append],
        fun x => ⟨hS ▸ d1_step0 hn S Aux hInvS u x, fun m => ?_, fun m => ?_⟩⟩
      · rw [hS]; have h1 := d1_stepS hn S Aux hInvS u x m dyckAux1 true fun a b =>
          by dsimp only [dyckSgnInt]; rw [Bool.cond_true, Int.one_mul]; exact (hInvS a).2.1 b
        dsimp only [dyckSgnInt] at h1; rw [Bool.cond_true, Int.one_mul] at h1; exact h1
      · rw [hS]; have h2 := d1_stepS hn S Aux hInvS u x m dyckAux2 false fun a b =>
          by dsimp only [dyckSgnInt]; rw [Bool.cond_false, Int.neg_one_mul]; exact (hInvS a).2.2 b
        dsimp only [dyckSgnInt] at h2; rw [Bool.cond_false, Int.neg_one_mul] at h2; exact h2
private theorem dyck1Prog_maintains : dyck1Prog.Maintains dyck1Problem := fun n hn tr _ q => by
  have hn0 := p2 hn; obtain ⟨hS, hInv⟩ := d1_runInv hn0 tr; rw [hS] at hInv
  dsimp [dyck1Problem, totalDynProblem, isDyck1Bool]; split_ifs
  have hQ : dyck1Prog.evalAt hn0 tr q = true ↔ (∀ x m : Fin n, (dyck1Prog.runTrace hn0 tr).2.rels.rel dyckAux2
      (edgePair x m) = false) ∧ (∃ xL : Fin n, xL.val + 1 = n ∧ (dyck1Prog.runTrace hn0 tr).2.rels.rel dyckAux0
        (fun _ => xL) = true) := by
    unfold DynProgram.evalAt; dsimp [dyck1Prog]
    simp only [DynFormula.eval, dyckAux_pair, DynTerm.eval, Bool.and_eq_true, finAllBool_iff, finAnyBool_iff,
      Bool.not_eq_true', foMaxDyn_eval]; rfl
  rw [Bool.eq_iff_iff, hQ]; simp only [Bool.and_eq_true, finAllBool_iff, decide_eq_true_eq]
  set S := applyTrace (emptyStruct dyckSchema n) tr; constructor
  · rintro ⟨hNN, ⟨xL, hxM, hxZ⟩⟩; constructor
    · intro x; by_contra hlt; have hB := dyckBal_le S x; have hxN : (x.val : Int) + 1 ≤ n := Int.ofNat_le.mpr x.isLt
      let m : Fin n := ⟨(-dyckPrefixBal S x - 1).toNat, by omega⟩
      have hR := (hInv x).2.2 m |>.mpr (by dsimp [m]; omega)
      rw [hNN x m] at hR; cases hR
    · exact (hInv ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩).1.mp ((Fin.ext (Nat.eq_sub_of_add_eq hxM) : xL = ⟨n - 1,
      Nat.sub_lt hn0 Nat.one_pos⟩) ▸ hxZ)
  · rintro ⟨hAll, hEnd⟩; refine ⟨fun x m => Bool.eq_false_iff.mpr fun hc => ?_,
      ⟨⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩, Nat.sub_add_cancel hn0, (hInv _).1.mpr hEnd⟩⟩
    have h1 := (hInv x).2.2 m |>.mp hc; have h2 := hAll x; omega
/-- **`Dyck₁ ∈ DynFO = DynAC⁰`:** Dynamic `Dyck₁` is maintained by constructive `DynFO` program `dyck1Prog`. -/
theorem dyck1_in_dynFO : InDynFO dyck1Problem := ⟨dyck1Prog, rfl, rfl, dyck1Prog_maintains⟩
/-- **`Dyck₁ ∈ DynAC⁰`:** Dynamic `Dyck₁` belongs to `InDynAC0`. -/
theorem dyck1_in_dynAC0 : InDynAC0 dyck1Problem := dynFO_subset_dynAC0 dyck1_in_dynFO
/-- Concrete `decide` witnesses for `dyck1Prog` on `Fin 4`: `"(())"` (`true`) vs `"())("` (`false`). -/
theorem dyck1_witness_n4 : let mkU r k : DynUpdate dyckSchema 4 := ⟨.insert, r, fun _ => k⟩
    let wValid := [mkU 0 0, mkU 0 1, mkU 1 2, mkU 1 3]; let wBad := [mkU 0 0, mkU 1 1, mkU 1 2, mkU 0 3]
    dyck1Prog.evalAt (by decide) wValid Fin.elim0 = true ∧
    isDyck1Bool 4 (applyTrace (emptyStruct dyckSchema 4) wValid) = true ∧
    dyck1Prog.evalAt (by decide) wBad Fin.elim0 = false ∧
    isDyck1Bool 4 (applyTrace (emptyStruct dyckSchema 4) wBad) = false :=
  ⟨(dyck1Prog_maintains 4 (by decide) _ trivial Fin.elim0).trans (by decide), by decide,
   (dyck1Prog_maintains 4 (by decide) _ trivial Fin.elim0).trans (by decide), by decide⟩
/-- Prior-art attribution: `https://github.com/PierreSenellart/descriptive-complexity` is static only (`0` `DynFO`). -/
theorem senellart_static_fo_tc_lfp_distinct_from_dynFO :
    (∀ {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity), InDynFO prob ↔ InDynAC0 prob) ∧
    (InDynProp dynParityProblem ∧ ¬ InFOBit parityWordLang) :=
  ⟨dynFO_iff_dynAC0, dynParity_in_dynProp, parityWordLang_not_in_foBit⟩
end PNP.DynFOAndDynAC0Definability
