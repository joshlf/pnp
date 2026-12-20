/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15PushdownEncodingsCore
import PNP.Krivine07MachineStateCore

/-!
# Krivine Machine with States Encoding into AOTPS (`Clemente et al. 2015`, Section 4.3 Core)

Self-contained pure Lean 4 formalization of the alternating simply-typed `lambda Y` Krivine
machine with tree-automaton states (`Section 4.3`), its bridge to `PNP.Krivine07MachineStateCore`,
and its compilation into a flat positive-order `AOTPS`:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Section 4.3.

## Contents

1. **Simple Types & Typed `lambda Y` Programs (`KTy`, `YTerm`, `KProg`):**
   - Simple types `KTy` with `KTy.level`, `KTy.arity`, `KTy.argTys`, order function
     `KTy.ord l ty := l - ty.level`, and equivalence with `STy`.
   - Indexed closed typed `lambda Y` programs `KProg Gamma` over ranked constants `Gamma`.
2. **Annotated Krivine Closures, Machine States, & `Krivine07` Bridge (`AnnotatedKAMState`, `KM`):**
   - Valid closures `KClosure`, environments `KEnvValid`, configurations `AnnotatedKAMState`,
     projection `AnnotatedKAMState.toKAMState : KAMState`, `WellScoped` / `initKAM` / `readbackState`
     preservation, and lockstep `ClosureBisim` simulation on the pure-`lambda` fragment.
   - Alternating transitions `KMStep` (`var`, `app`, `fix`, `lam`, `const`) and `KMPreStar`.
3. **Target Control States & Ordered Alphabet (`KCtrl`, `KSym`, `krivOrdSym`):**
   - Control states `KCtrl Q deltaLen maxRank` (main states, intermediate `const` wait states,
     and sink state `.acc` preserving `IsNonDet` singleton targets).
   - Ordered alphabet `KSym P` (`marked`, `unmarked`, `bot`) with positive bounded orders `1..l`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21
open PNP.Krivine07MachineStateCore (KTerm Closure Env Stack KAMState initKAM KAMStep KAMStepStar
  Closure.WellScoped EnvWellScoped KAMState.WellScoped KAMState.IsFinal initKAM_wellScoped
  readbackClosure readbackEnv readbackEnv_length readbackEnv_getElem? applyStack readbackState
  readbackClosure_closed readbackState_init substEnv substEnv_wellScoped)

/-! ## Section 1: Simple Types and Typed Lambda-Y Programs -/

/-- Simple types over a single base type `0`. -/
inductive KTy : Type where
  -- Base type `0`.
  | base : KTy
  -- Function arrow `a -> b`.
  | arr : KTy -> KTy -> KTy
  deriving DecidableEq, Repr

/-- Type level (`level 0 = 0`, `level (a -> b) = max (level a + 1) (level b)`). -/
def KTy.level : KTy -> Nat
  | .base => 0
  | .arr a b => Nat.max (a.level + 1) b.level

/-- Curried argument count of a simple type (`arity (a1 -> ... -> ak -> 0) = k`). -/
def KTy.arity : KTy -> Nat
  | .base => 0
  | .arr _ b => 1 + b.arity

/-- Curried argument type list of a simple type. -/
def KTy.argTys : KTy -> List KTy
  | .base => []
  | .arr a b => a :: b.argTys

/-- `KTy.argTys` has length `KTy.arity`. -/
theorem KTy.argTys_length : forall ty : KTy, ty.argTys.length = ty.arity
  | .base => rfl
  | .arr _ b => by
      dsimp only [KTy.argTys, KTy.arity]
      rw [List.length_cons, KTy.argTys_length b, Nat.add_comm]

/-- AOTPS order assigned to a simple type `ty` in a level-`l` Krivine program: `ord ty = l - level ty`. -/
def KTy.ord (l : Nat) (ty : KTy) : Nat := l - ty.level

/-- Base-type curried chain `0^k -> 0` for rank-`k` constants. -/
def KTy.baseChain : Nat -> KTy
  | 0 => .base
  | k + 1 => .arr .base (KTy.baseChain k)

/-- `KTy.baseChain k` has arity `k`. -/
theorem KTy.baseChain_arity : forall k : Nat, (KTy.baseChain k).arity = k
  | 0 => rfl
  | k + 1 => by
      dsimp only [KTy.baseChain, KTy.arity]
      rw [KTy.baseChain_arity k, Nat.add_comm]

/-- `KTy.baseChain k` has argument types `List.replicate k .base`. -/
theorem KTy.baseChain_argTys : forall k : Nat, (KTy.baseChain k).argTys = List.replicate k .base
  | 0 => rfl
  | k + 1 => by
      dsimp only [KTy.baseChain, KTy.argTys, List.replicate]
      rw [KTy.baseChain_argTys k]

/-- `KTy.baseChain k` has level at most `1`. -/
theorem KTy.baseChain_level_le_one : forall k : Nat, (KTy.baseChain k).level <= 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
      dsimp only [KTy.baseChain, KTy.level]
      exact Nat.max_le.mpr (And.intro (Nat.le_refl 1) (KTy.baseChain_level_le_one k))

/-- Every argument type in `ty.argTys` has level strictly below `ty.level`. -/
theorem KTy.arg_level_lt : forall {ty a : KTy}, Membership.mem ty.argTys a -> a.level < ty.level
  | .base, _, ha => False.elim (List.not_mem_nil ha)
  | .arr t1 t2, a, ha => by
      dsimp only [KTy.argTys] at ha
      cases List.mem_cons.mp ha with
      | inl heq =>
          subst heq; dsimp only [KTy.level]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      | inr htail =>
          exact Nat.lt_of_lt_of_le (KTy.arg_level_lt htail) (Nat.le_max_right _ _)

/-- Order strict-monotonicity: when `ty.level <= l`, every argument type `a` of `ty` satisfies
    `1 <= KTy.ord l a` and `KTy.ord l ty < KTy.ord l a`. -/
theorem KTy.ord_gt_of_mem_argTys {l : Nat} {ty a : KTy}
    (hle : ty.level <= l) (ha : Membership.mem ty.argTys a) :
    1 <= KTy.ord l a /\ KTy.ord l ty < KTy.ord l a := by
  have hlt := KTy.arg_level_lt ha
  have hal : a.level < l := Nat.lt_of_lt_of_le hlt hle
  have hpos : 1 <= l - a.level := Nat.sub_pos_of_lt hal
  have hltOrd : l - ty.level < l - a.level := by
    have h1 : (l - ty.level) + a.level < (l - ty.level) + ty.level := Nat.add_lt_add_left hlt _
    rw [Nat.sub_add_cancel hle] at h1
    exact Nat.lt_sub_of_add_lt h1
  exact And.intro hpos hltOrd

/-- Convert `KTy` to `STy` from `ClementePSW15AHORSCore`. -/
def KTy.toSTy : KTy -> STy
  | .base => .base
  | .arr a b => .arr a.toSTy b.toSTy

/-- Convert `STy` to `KTy`. -/
def STy.toKTy : STy -> KTy
  | .base => .base
  | .arr a b => .arr a.toKTy b.toKTy

/-- Left inverse `STy.toKTy (KTy.toSTy ty) = ty`. -/
theorem KTy.toSTy_toKTy : forall ty : KTy, ty.toSTy.toKTy = ty
  | .base => rfl
  | .arr a b => by dsimp only [KTy.toSTy, STy.toKTy]; rw [KTy.toSTy_toKTy a, KTy.toSTy_toKTy b]

/-- Right inverse `KTy.toSTy (STy.toKTy ty) = ty`. -/
theorem STy.toKTy_toSTy : forall ty : STy, ty.toKTy.toSTy = ty
  | .base => rfl
  | .arr a b => by dsimp only [STy.toKTy, KTy.toSTy]; rw [STy.toKTy_toSTy a, STy.toKTy_toSTy b]

/-- `KTy.toSTy` preserves type level. -/
theorem KTy.toSTy_level : forall ty : KTy, ty.toSTy.level = ty.level
  | .base => rfl
  | .arr a b => by dsimp only [KTy.toSTy, STy.level, KTy.level]; rw [KTy.toSTy_level a, KTy.toSTy_level b]

/-- Simply-typed `lambda Y` term syntax over ranked constant alphabet `Gamma`. -/
inductive YTerm (Gamma : Type) : Type where
  -- Ranked constant `a` of type `0^k -> 0`.
  | const (a : Gamma) : YTerm Gamma
  -- Variable `x_i` annotated with its simple type.
  | var (v : Nat) (ty : KTy) : YTerm Gamma
  -- Lambda abstraction `lam x_v^{argTy}. body`.
  | lam (v : Nat) (argTy : KTy) (body : YTerm Gamma) : YTerm Gamma
  -- Application `fn arg`.
  | app (fn arg : YTerm Gamma) : YTerm Gamma
  -- Fixpoint `Y body`.
  | fix (body : YTerm Gamma) : YTerm Gamma
  deriving DecidableEq

/-- AST node constructor payload for a subterm inside `KProg`. -/
inductive KNodeKind (Gamma : Type) (numVars numNodes : Nat) : Type where
  -- Ranked constant `a`.
  | const (a : Gamma) : KNodeKind Gamma numVars numNodes
  -- Variable occurrence `x_i`.
  | var (x : Fin numVars) : KNodeKind Gamma numVars numNodes
  -- Abstraction `lam x_i. body`.
  | lam (x : Fin numVars) (body : Fin numNodes) : KNodeKind Gamma numVars numNodes
  -- Application `fn arg`.
  | app (fn arg : Fin numNodes) : KNodeKind Gamma numVars numNodes
  -- Fixpoint `Y body`.
  | fix (body : Fin numNodes) : KNodeKind Gamma numVars numNodes
  deriving DecidableEq

/-- Metadata for one subterm node `v` in `Lambda(K^0)`. -/
structure KNode (Gamma : Type) (numVars numNodes : Nat) : Type where
  -- Syntactic constructor of this node.
  kind : KNodeKind Gamma numVars numNodes
  -- Simple type of this subterm.
  ty : KTy
  -- Free-variable characteristic mask over `{0, ..., numVars - 1}`.
  freeMask : Fin numVars -> Bool
  -- Enclosing binder stack (innermost first) for de Bruijn projection.
  binders : List (Fin numVars)

/-- A closed, simply-typed `lambda Y` program `K^0` of type `0` and level at most `levelBound`,
    represented by its finite subterm universe `nodes` (`Lambda(K^0)`) and variable signature
    `varTy` (`Section 4.3`). -/
structure KProg (Gamma : Type) : Type where
  -- Maximum subterm type level `l >= 1`.
  levelBound : Nat
  -- Positivity invariant `1 <= l`.
  level_pos : 1 <= levelBound
  -- Rank function for constants `a : Gamma` of type `0^{gammaRank a} -> 0`.
  gammaRank : Gamma -> Nat
  -- Number of typed variables `n` occurring in `K^0`.
  numVars : Nat
  -- Type assignment `beta_i` for each variable `x_i`.
  varTy : Fin numVars -> KTy
  -- Every variable has type level strictly below `l` (`ord(beta_i) >= 1`).
  var_level_lt : forall x : Fin numVars, (varTy x).level < levelBound
  -- Number of subterm nodes in `Lambda(K^0)`.
  numNodes : Nat
  -- Non-emptiness of `Lambda(K^0)`.
  numNodes_pos : 0 < numNodes
  -- Subterm table ordered bottom-up (`child < parent`).
  nodes : Fin numNodes -> KNode Gamma numVars numNodes
  -- Root node representing the closed program `K^0`.
  root : Fin numNodes
  -- Root term `K^0` has base type `0`.
  root_ty : (nodes root).ty = .base
  -- Root term `K^0` has no free variables.
  root_closed : forall x : Fin numVars, (nodes root).freeMask x = false
  -- Root term `K^0` sits under the empty binder stack.
  root_binders : (nodes root).binders = []
  -- Every subterm has level at most `l`.
  node_level_le : forall v : Fin numNodes, (nodes v).ty.level <= levelBound
  -- Every free variable of a subterm appears in its enclosing binder stack.
  free_in_binders : forall (v : Fin numNodes) (x : Fin numVars),
    (nodes v).freeMask x = true -> Membership.mem (nodes v).binders x
  -- Well-formedness of `.const` nodes.
  const_wf : forall (v : Fin numNodes) (a : Gamma),
    (nodes v).kind = .const a ->
    (nodes v).ty = KTy.baseChain (gammaRank a) /\
    (forall y : Fin numVars, (nodes v).freeMask y = false)
  -- Well-formedness of `.var` nodes.
  var_wf : forall (v : Fin numNodes) (x : Fin numVars),
    (nodes v).kind = .var x ->
    (nodes v).ty = varTy x /\
    (forall y : Fin numVars, (nodes v).freeMask y = (y == x))
  -- Well-formedness of `.lam` nodes.
  lam_wf : forall (v : Fin numNodes) (x : Fin numVars) (body : Fin numNodes),
    (nodes v).kind = .lam x body ->
    body.1 < v.1 /\ (nodes v).ty = .arr (varTy x) (nodes body).ty /\
    (nodes v).freeMask x = false /\
    (forall y : Fin numVars, y != x -> (nodes v).freeMask y = (nodes body).freeMask y) /\
    (nodes body).binders = x :: (nodes v).binders
  -- Well-formedness of `.app` nodes.
  app_wf : forall (v fn arg : Fin numNodes),
    (nodes v).kind = .app fn arg ->
    fn.1 < v.1 /\ arg.1 < v.1 /\
    (nodes fn).ty = .arr (nodes arg).ty (nodes v).ty /\
    (forall y : Fin numVars, (nodes v).freeMask y = ((nodes fn).freeMask y || (nodes arg).freeMask y)) /\
    (nodes fn).binders = (nodes v).binders /\ (nodes arg).binders = (nodes v).binders
  -- Well-formedness of `.fix` nodes.
  fix_wf : forall (v body : Fin numNodes),
    (nodes v).kind = .fix body ->
    body.1 < v.1 /\ (nodes body).ty = .arr (nodes v).ty (nodes v).ty /\
    (forall y : Fin numVars, (nodes v).freeMask y = (nodes body).freeMask y) /\
    (nodes body).binders = (nodes v).binders

/-- Whether every subterm in `P` uses only pure `lambda`-calculus constructors (`var`, `lam`, `app`). -/
def KProg.IsPureLam {Gamma : Type} (P : KProg Gamma) : Prop :=
  forall v : Fin P.numNodes, match (P.nodes v).kind with
    | .const _ => False
    | .fix _ => False
    | _ => True

/-- Sorted list of free variable indices of subterm `v`. -/
def freeVarsList {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) : List (Fin P.numVars) :=
  (finPosList P.numVars).filter (fun x => (P.nodes v).freeMask x)

/-- Membership in `freeVarsList P v` holds iff `(P.nodes v).freeMask x = true`. -/
theorem mem_freeVarsList_iff {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) (x : Fin P.numVars) :
    Membership.mem (freeVarsList P v) x <-> (P.nodes v).freeMask x = true := by
  dsimp only [freeVarsList]; rw [List.mem_filter]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (mem_finPosList x) h)

/-- `freeVarsList P v` is duplicate-free. -/
theorem nodup_freeVarsList {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) :
    (freeVarsList P v).Nodup :=
  nodup_filter_list (nodup_finPosList P.numVars)

/-- Root `freeVarsList` of a closed `KProg` is empty. -/
theorem freeVarsList_root {Gamma : Type} (P : KProg Gamma) : freeVarsList P P.root = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr (fun x hx => ?_)
  have h := (mem_freeVarsList_iff P P.root x).mp hx
  rw [P.root_closed x] at h; cases h

/-- Read-back of a node `v` as an explicit `YTerm Gamma`. -/
def nodeToYTermAux {Gamma : Type} (P : KProg Gamma) : (idx : Nat) -> idx < P.numNodes -> YTerm Gamma
  | idx, hlt =>
      let v : Fin P.numNodes := Fin.mk idx hlt
      match hkind : (P.nodes v).kind with
      | .const a => .const a
      | .var x => .var x.1 (P.varTy x)
      | .lam x body =>
          have _ : body.1 < idx := (P.lam_wf v x body hkind).1
          .lam x.1 (P.varTy x) (nodeToYTermAux P body.1 body.isLt)
      | .app fn arg =>
          have _ : fn.1 < idx := (P.app_wf v fn arg hkind).1
          have _ : arg.1 < idx := (P.app_wf v fn arg hkind).2.1
          .app (nodeToYTermAux P fn.1 fn.isLt) (nodeToYTermAux P arg.1 arg.isLt)
      | .fix body =>
          have _ : body.1 < idx := (P.fix_wf v body hkind).1
          .fix (nodeToYTermAux P body.1 body.isLt)
termination_by idx _ => idx

/-- Read-back of node `v` into `YTerm Gamma`. -/
def KProg.nodeToYTerm {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) : YTerm Gamma :=
  nodeToYTermAux P v.1 v.isLt

/-- Innermost de Bruijn index lookup of variable `x` inside binder stack `bs`. -/
def findBinderIdx {n : Nat} (x : Fin n) : List (Fin n) -> Nat
  | [] => 0
  | b :: bs => if b == x then 0 else 1 + findBinderIdx x bs

/-- `findBinderIdx x bs < bs.length` whenever `x in bs`. -/
theorem findBinderIdx_lt {n : Nat} (x : Fin n) :
    forall bs : List (Fin n), Membership.mem bs x -> findBinderIdx x bs < bs.length
  | [], h => False.elim (List.not_mem_nil h)
  | b :: bs, h => by
      dsimp only [findBinderIdx]
      cases hbx : (b == x) with
      | true => exact Nat.zero_lt_succ _
      | false =>
          cases List.mem_cons.mp h with
          | inl he => rw [he, beq_self_eq_true] at hbx; cases hbx
          | inr htail =>
              rw [Nat.add_comm 1]
              exact Nat.succ_lt_succ (findBinderIdx_lt x bs htail)

/-- `bs[findBinderIdx x bs]? = some x` whenever `x in bs`. -/
theorem findBinderIdx_getElem? {n : Nat} (x : Fin n) :
    forall bs : List (Fin n), Membership.mem bs x -> bs[findBinderIdx x bs]? = some x
  | [], h => False.elim (List.not_mem_nil h)
  | b :: bs, h => by
      dsimp only [findBinderIdx]
      cases hbx : (b == x) with
      | true => simp [beq_iff_eq.mp hbx]
      | false =>
          cases List.mem_cons.mp h with
          | inl he => rw [he, beq_self_eq_true] at hbx; cases hbx
          | inr htail =>
              rw [Nat.add_comm 1]; exact findBinderIdx_getElem? x bs htail

/-- Inert closed `KTerm` placeholder `lam^k (.var 0)` used when projecting rank-`k` constants
    into untyped `Krivine07.KTerm`. -/
def kConstTerm : Nat -> KTerm
  | 0 => .lam (.var 0)
  | k + 1 => .lam (kConstTerm k)

/-- `kConstTerm k` is always closed. -/
theorem kConstTerm_closed : forall k : Nat, (kConstTerm k).Closed := by
  have hgen : forall k d : Nat, (kConstTerm k).WellScoped d := by
    intro k; induction k with
    | zero => intro d; exact Nat.zero_lt_succ d
    | succ k ih => intro d; exact ih (d + 1)
  intro k; exact hgen k 0

/-- Curry's closed fixpoint combinator `lam f. (lam x. f (x x)) (lam x. f (x x))` in `KTerm`. -/
def kFixComb : KTerm :=
  .lam (.app (.lam (.app (.var 1) (.app (.var 0) (.var 0))))
    (.lam (.app (.var 1) (.app (.var 0) (.var 0)))))

/-- `kFixComb` is closed. -/
theorem kFixComb_closed : kFixComb.Closed := by decide

/-- De Bruijn translation of node `idx` in `P` to `PNP.Krivine07MachineStateCore.KTerm`. -/
def nodeToKTermAux {Gamma : Type} (P : KProg Gamma) : (idx : Nat) -> idx < P.numNodes -> KTerm
  | idx, hlt =>
      let v : Fin P.numNodes := Fin.mk idx hlt
      match hkind : (P.nodes v).kind with
      | .const a => kConstTerm (P.gammaRank a)
      | .var x => .var (findBinderIdx x (P.nodes v).binders)
      | .lam x body =>
          have _ : body.1 < idx := (P.lam_wf v x body hkind).1
          .lam (nodeToKTermAux P body.1 body.isLt)
      | .app fn arg =>
          have _ : fn.1 < idx := (P.app_wf v fn arg hkind).1
          have _ : arg.1 < idx := (P.app_wf v fn arg hkind).2.1
          .app (nodeToKTermAux P fn.1 fn.isLt) (nodeToKTermAux P arg.1 arg.isLt)
      | .fix body =>
          have _ : body.1 < idx := (P.fix_wf v body hkind).1
          .app kFixComb (nodeToKTermAux P body.1 body.isLt)
termination_by idx _ => idx

/-- De Bruijn `KTerm` corresponding to subterm `v`. -/
def KProg.nodeToKTerm {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) : KTerm :=
  nodeToKTermAux P v.1 v.isLt

/-- Root `KTerm` of `P`. -/
def KProg.rootKTerm {Gamma : Type} (P : KProg Gamma) : KTerm :=
  P.nodeToKTerm P.root

/-- Equation lemma for `KProg.nodeToKTerm` on `.const`. -/
theorem KProg.nodeToKTerm_const {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) (a : Gamma)
    (h : (P.nodes v).kind = .const a) : P.nodeToKTerm v = kConstTerm (P.gammaRank a) := by
  dsimp only [KProg.nodeToKTerm]; rw [nodeToKTermAux.eq_1]; split <;> try (next h1 => rw [h] at h1; cases h1)
  next a' h1 => rw [h] at h1; injection h1 with he; subst he; rfl

/-- Equation lemma for `KProg.nodeToKTerm` on `.var`. -/
theorem KProg.nodeToKTerm_var {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes) (x : Fin P.numVars)
    (h : (P.nodes v).kind = .var x) :
    P.nodeToKTerm v = .var (findBinderIdx x (P.nodes v).binders) := by
  dsimp only [KProg.nodeToKTerm]; rw [nodeToKTermAux.eq_1]; split <;> try (next h1 => rw [h] at h1; cases h1)
  next x' h1 => rw [h] at h1; injection h1 with he; subst he; rfl

/-- Equation lemma for `KProg.nodeToKTerm` on `.lam`. -/
theorem KProg.nodeToKTerm_lam {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes)
    (x : Fin P.numVars) (body : Fin P.numNodes) (h : (P.nodes v).kind = .lam x body) :
    P.nodeToKTerm v = .lam (P.nodeToKTerm body) := by
  dsimp only [KProg.nodeToKTerm]; rw [nodeToKTermAux.eq_1]; split <;> try (next h1 => rw [h] at h1; cases h1)
  next x' b' h1 => rw [h] at h1; injection h1 with _ h2; subst h2; rfl

/-- Equation lemma for `KProg.nodeToKTerm` on `.app`. -/
theorem KProg.nodeToKTerm_app {Gamma : Type} (P : KProg Gamma) (v fn arg : Fin P.numNodes)
    (h : (P.nodes v).kind = .app fn arg) :
    P.nodeToKTerm v = .app (P.nodeToKTerm fn) (P.nodeToKTerm arg) := by
  dsimp only [KProg.nodeToKTerm]; rw [nodeToKTermAux.eq_1]; split <;> try (next h1 => rw [h] at h1; cases h1)
  next f' a' h1 => rw [h] at h1; injection h1 with hf ha; subst hf; subst ha; rfl

/-- Equation lemma for `KProg.nodeToKTerm` on `.fix`. -/
theorem KProg.nodeToKTerm_fix {Gamma : Type} (P : KProg Gamma) (v body : Fin P.numNodes)
    (h : (P.nodes v).kind = .fix body) :
    P.nodeToKTerm v = .app kFixComb (P.nodeToKTerm body) := by
  dsimp only [KProg.nodeToKTerm]; rw [nodeToKTermAux.eq_1]; split <;> try (next h1 => rw [h] at h1; cases h1)
  next b' h1 => rw [h] at h1; injection h1 with hb; subst hb; rfl

/-- Every `P.nodeToKTerm v` is well-scoped in `(P.nodes v).binders.length`. -/
theorem KProg.nodeToKTerm_wellScoped {Gamma : Type} (P : KProg Gamma) :
    forall (idx : Nat) (hlt : idx < P.numNodes),
      (P.nodeToKTerm (Fin.mk idx hlt)).WellScoped (P.nodes (Fin.mk idx hlt)).binders.length
  | idx, hlt => by
      let v : Fin P.numNodes := Fin.mk idx hlt
      cases hkind : (P.nodes v).kind with
      | const a =>
          rw [P.nodeToKTerm_const v a hkind]
          exact (kConstTerm_closed (P.gammaRank a)).mono (Nat.zero_le _)
      | var x =>
          rw [P.nodeToKTerm_var v x hkind]
          have hfm : (P.nodes v).freeMask x = true := by
            rw [(P.var_wf v x hkind).2 x]; exact beq_self_eq_true x
          exact findBinderIdx_lt x _ (P.free_in_binders v x hfm)
      | lam x body =>
          have hwf := P.lam_wf v x body hkind
          have _ : body.1 < idx := hwf.1
          rw [P.nodeToKTerm_lam v x body hkind]
          dsimp only [KTerm.WellScoped]
          have ih := P.nodeToKTerm_wellScoped body.1 body.isLt
          rw [hwf.2.2.2.2] at ih; exact ih
      | app fn arg =>
          have hwf := P.app_wf v fn arg hkind
          have _ : fn.1 < idx := hwf.1
          have _ : arg.1 < idx := hwf.2.1
          rw [P.nodeToKTerm_app v fn arg hkind]
          dsimp only [KTerm.WellScoped]
          have ihf := P.nodeToKTerm_wellScoped fn.1 fn.isLt
          have iha := P.nodeToKTerm_wellScoped arg.1 arg.isLt
          rw [hwf.2.2.2.2.1] at ihf; rw [hwf.2.2.2.2.2] at iha
          exact And.intro ihf iha
      | fix body =>
          have hwf := P.fix_wf v body hkind
          have _ : body.1 < idx := hwf.1
          rw [P.nodeToKTerm_fix v body hkind]
          dsimp only [KTerm.WellScoped]
          have ih := P.nodeToKTerm_wellScoped body.1 body.isLt
          rw [hwf.2.2.2] at ih
          exact And.intro (kFixComb_closed.mono (Nat.zero_le _)) ih
termination_by idx _ => idx

/-- The root `KTerm` of `P` is closed. -/
theorem KProg.rootKTerm_closed {Gamma : Type} (P : KProg Gamma) : P.rootKTerm.Closed := by
  have h := P.nodeToKTerm_wellScoped P.root.1 P.root.isLt
  rw [P.root_binders] at h; exact h

/-! ## Section 2: Annotated Closures, Krivine Machine, and `Krivine07` Bridge -/

/-- A Krivine thunk closure `(M, rho)` over `KProg P`, storing subterm node `node` and the
    environment list matching `freeVarsList P node`. -/
inductive KClosure {Gamma : Type} (P : KProg Gamma) : Type where
  -- Closure `(node, env)` binding each free variable of `node`.
  | mk (node : Fin P.numNodes) (env : List (KClosure P)) : KClosure P

/- Mutually structural equality for `KClosure` and `List (KClosure)`. -/
mutual
  /-- Structural boolean equality on `KClosure P`. -/
  def kClosureBeq {Gamma : Type} {P : KProg Gamma} : KClosure P -> KClosure P -> Bool
    | .mk n1 e1, .mk n2 e2 => (n1 == n2) && kClosureListBeq e1 e2

  /-- Structural boolean equality on lists of `KClosure P`. -/
  def kClosureListBeq {Gamma : Type} {P : KProg Gamma} : List (KClosure P) -> List (KClosure P) -> Bool
    | [], [] => true
    | c1 :: cs1, c2 :: cs2 => kClosureBeq c1 c2 && kClosureListBeq cs1 cs2
    | _, _ => false
end

/- Soundness and completeness of `kClosureBeq` and `kClosureListBeq`. -/
mutual
  private theorem kClosureBeq_iff_eq {Gamma : Type} {P : KProg Gamma} :
      forall c1 c2 : KClosure P, kClosureBeq c1 c2 = true <-> c1 = c2
    | .mk n1 e1, .mk n2 e2 => by
        simp only [kClosureBeq, Bool.and_eq_true, beq_iff_eq, KClosure.mk.injEq]
        exact and_congr Iff.rfl (kClosureListBeq_iff_eq e1 e2)

  private theorem kClosureListBeq_iff_eq {Gamma : Type} {P : KProg Gamma} :
      forall l1 l2 : List (KClosure P), kClosureListBeq l1 l2 = true <-> l1 = l2
    | [], [] => by simp [kClosureListBeq]
    | [], _ :: _ => by simp [kClosureListBeq]
    | _ :: _, [] => by simp [kClosureListBeq]
    | c1 :: cs1, c2 :: cs2 => by
        simp only [kClosureListBeq, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (kClosureBeq_iff_eq c1 c2) (kClosureListBeq_iff_eq cs1 cs2)
end

/-- `DecidableEq` instance for `KClosure P`. -/
instance instDecidableEqKClosure {Gamma : Type} {P : KProg Gamma} : DecidableEq (KClosure P) :=
  fun c1 c2 =>
    if h : kClosureBeq c1 c2 = true then isTrue ((kClosureBeq_iff_eq c1 c2).mp h)
    else isFalse (fun heq => h ((kClosureBeq_iff_eq c1 c2).mpr heq))

/- Mutually recursive validity of `KClosure` and free-variable environments. -/
mutual
  /-- A closure `(.mk v env)` is valid at type `ty` when `v` has type `ty` and `env`
      matches `freeVarsList P v` pointwise with valid closures of matching variable types. -/
  def KClosure.Valid {Gamma : Type} (P : KProg Gamma) (ty : KTy) : KClosure P -> Prop
    | .mk v env => (P.nodes v).ty = ty /\ KEnvValid P (freeVarsList P v) env

  /-- An environment list `cs` is valid for variable list `xs` when each `c in cs` is valid
      at `P.varTy x` for the corresponding `x in xs`. -/
  def KEnvValid {Gamma : Type} (P : KProg Gamma) : List (Fin P.numVars) -> List (KClosure P) -> Prop
    | [], [] => True
    | x :: xs, c :: cs => KClosure.Valid P (P.varTy x) c /\ KEnvValid P xs cs
    | _, _ => False
end

/-- `KEnvValid P xs cs` implies `cs.length = xs.length`. -/
theorem KEnvValid.length_eq {Gamma : Type} {P : KProg Gamma} :
    forall {xs : List (Fin P.numVars)} {cs : List (KClosure P)},
      KEnvValid P xs cs -> cs.length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ (KEnvValid.length_eq h.2)

/-- Look up the closure assigned to variable `x` inside parallel lists `(xs, cs)`. -/
def lookupKEnv {n : Nat} {alpha : Type} : List (Fin n) -> List alpha -> Fin n -> Option alpha
  | [], _, _ => none
  | _, [], _ => none
  | y :: ys, c :: cs, x => if y == x then some c else lookupKEnv ys cs x

/-- Look up `x` in `freeVarsList P v` paired with `env`. -/
theorem lookupKEnv_some_of_mem {n : Nat} {alpha : Type} :
    forall {xs : List (Fin n)} {cs : List alpha} {x : Fin n},
      cs.length = xs.length -> Membership.mem xs x ->
      Exists (fun c : alpha => lookupKEnv xs cs x = some c)
  | [], _, _, _, hmem => False.elim (List.not_mem_nil hmem)
  | _ :: _, [], _, hlen, _ => by cases hlen
  | y :: ys, c :: cs, x, hlen, hmem => by
      dsimp only [lookupKEnv]
      cases hyx : (y == x) with
      | true => exact Exists.intro c rfl
      | false =>
          cases List.mem_cons.mp hmem with
          | inl he => rw [he, beq_self_eq_true] at hyx; cases hyx
          | inr htail => exact lookupKEnv_some_of_mem (Nat.succ.inj hlen) htail

/-- Looking up `x` outside `xs` returns `none`. -/
theorem lookupKEnv_none_of_not_mem {n : Nat} {alpha : Type} :
    forall {xs : List (Fin n)} {cs : List alpha} {x : Fin n},
      Not (Membership.mem xs x) -> lookupKEnv xs cs x = none
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ys, _ :: cs, x, hnot => by
      dsimp only [lookupKEnv]
      cases hyx : (y == x) with
      | true => exact absurd (by rw [beq_iff_eq.mp hyx]; exact List.mem_cons_self ..) hnot
      | false => exact lookupKEnv_none_of_not_mem (fun hmem => hnot (List.mem_cons_of_mem y hmem))

/-- Validity of any closure returned by `lookupKEnv`. -/
theorem KEnvValid.lookup_valid {Gamma : Type} {P : KProg Gamma} :
    forall {xs : List (Fin P.numVars)} {cs : List (KClosure P)} {x : Fin P.numVars} {c : KClosure P},
      KEnvValid P xs cs -> lookupKEnv xs cs x = some c -> KClosure.Valid P (P.varTy x) c
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | y :: ys, c0 :: cs, x, c, hv, hlook => by
      dsimp only [lookupKEnv] at hlook
      cases hyx : (y == x) with
      | true =>
          rw [hyx] at hlook; injection hlook with heq; subst heq
          rw [<- beq_iff_eq.mp hyx]; exact hv.1
      | false =>
          rw [hyx] at hlook
          exact KEnvValid.lookup_valid hv.2 hlook

/-- Two valid environments agreeing on all `lookupKEnv xs _ x` are equal when `xs.Nodup`. -/
theorem KEnvValid.eq_of_lookup_eq {Gamma : Type} {P : KProg Gamma} :
    forall {xs : List (Fin P.numVars)} {cs1 cs2 : List (KClosure P)},
      xs.Nodup -> KEnvValid P xs cs1 -> KEnvValid P xs cs2 ->
      (forall x : Fin P.numVars, Membership.mem xs x -> lookupKEnv xs cs1 x = lookupKEnv xs cs2 x) ->
      cs1 = cs2
  | [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h1, _, _ => by cases h1
  | [], _, _ :: _, _, _, h2, _ => by cases h2
  | _ :: _, [], _, _, h1, _, _ => by cases h1
  | _ :: _, _, [], _, _, h2, _ => by cases h2
  | y :: ys, c1 :: cs1, c2 :: cs2, hnd, hv1, hv2, hagree => by
      have hndC := List.nodup_cons.mp hnd
      have hy := hagree y (List.mem_cons_self ..)
      simp only [lookupKEnv, beq_self_eq_true, ite_true, Option.some.injEq] at hy
      have htl := KEnvValid.eq_of_lookup_eq hndC.2 hv1.2 hv2.2 (fun x hx => by
        have hne : (y == x) = false := beq_false_of_ne (fun he => hndC.1 (Eq.subst he.symm hx))
        have hx' := hagree x (List.mem_cons_of_mem y hx)
        simp only [lookupKEnv, hne, Bool.false_eq_true, ite_false] at hx'
        exact hx')
      rw [hy, htl]

/-- Restrict environment `(xsSup, cs)` to sub-list `xsSub`, using dummy closure `fallback` if absent. -/
def restrictKEnv {Gamma : Type} (P : KProg Gamma) (xsSub xsSup : List (Fin P.numVars))
    (cs : List (KClosure P)) : List (KClosure P) :=
  xsSub.map (fun x => match lookupKEnv xsSup cs x with
    | some c => c
    | none => .mk P.root [])

/-- `restrictKEnv` preserves `KEnvValid` whenever every `x in xsSub` lies in `xsSup`. -/
theorem KEnvValid.restrict {Gamma : Type} {P : KProg Gamma}
    {xsSub xsSup : List (Fin P.numVars)} {cs : List (KClosure P)}
    (hsub : forall x : Fin P.numVars, Membership.mem xsSub x -> Membership.mem xsSup x)
    (hval : KEnvValid P xsSup cs) :
    KEnvValid P xsSub (restrictKEnv P xsSub xsSup cs) := by
  induction xsSub with
  | nil => exact True.intro
  | cons x xs ih =>
      have hxSup := hsub x (List.mem_cons_self ..)
      match lookupKEnv_some_of_mem hval.length_eq hxSup with
      | Exists.intro c hc =>
          have hc' : lookupKEnv xsSup cs x = some c := hc
          dsimp only [restrictKEnv]; rw [List.map_cons]
          dsimp only [KEnvValid]; rw [hc']
          exact And.intro (hval.lookup_valid hc') (ih (fun y hy => hsub y (List.mem_cons_of_mem x hy)))

/-- `lookupKEnv` into `restrictKEnv` agrees with `lookupKEnv` on the superset whenever `x in xsSub`. -/
theorem lookupKEnv_restrict {Gamma : Type} (P : KProg Gamma)
    (xsSub xsSup : List (Fin P.numVars)) (cs : List (KClosure P))
    (hlen : cs.length = xsSup.length)
    (hsub : forall x : Fin P.numVars, Membership.mem xsSub x -> Membership.mem xsSup x)
    {x : Fin P.numVars} (hx : Membership.mem xsSub x) :
    lookupKEnv xsSub (restrictKEnv P xsSub xsSup cs) x = lookupKEnv xsSup cs x := by
  induction xsSub with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
      dsimp only [restrictKEnv]; rw [List.map_cons]; dsimp only [lookupKEnv]
      cases hyx : (y == x) with
      | true =>
          have hyeq : y = x := beq_iff_eq.mp hyx
          subst hyeq
          match lookupKEnv_some_of_mem hlen (hsub y (List.mem_cons_self ..)) with
          | Exists.intro c hc =>
              have hc' : lookupKEnv xsSup cs y = some c := hc
              rw [hc']; rfl
      | false =>
          cases List.mem_cons.mp hx with
          | inl he => rw [he, beq_self_eq_true] at hyx; cases hyx
          | inr htail =>
              exact ih (fun z hz => hsub z (List.mem_cons_of_mem y hz)) htail

/-- Dummy closed `Krivine07.Closure` (`lam. var 0`, `[]`). -/
def kDummyClosure : Closure :=
  .mk (.lam (.var 0)) []

/-- `kDummyClosure` is well-scoped in `Krivine07MachineStateCore`. -/
theorem kDummyClosure_wellScoped : kDummyClosure.WellScoped := by
  refine And.intro ?_ True.intro
  exact Nat.zero_lt_succ 0

/-- Node index of a `KClosure`. -/
def KClosure.node {Gamma : Type} {P : KProg Gamma} : KClosure P -> Fin P.numNodes
  | .mk v _ => v

/-- Helper mapping `lookupKEnv` across `List.map f`. -/
private theorem lookupKEnv_map {n : Nat} {alpha beta : Type} (f : alpha -> beta) :
    forall (xs : List (Fin n)) (cs : List alpha) (x : Fin n),
      lookupKEnv xs (cs.map f) x = (lookupKEnv xs cs x).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: ys, c :: cs, x => by
      rw [List.map_cons]
      dsimp only [lookupKEnv]
      cases (y == x) with
      | true => rfl
      | false => exact lookupKEnv_map f ys cs x

/-- Helper translating binder stack `bs` via `lookupKEnv` on pre-converted `Closure` lists. -/
def bindersToEnvAux {n : Nat} (fvs : List (Fin n)) (cs : Env) : List (Fin n) -> Env
  | [] => []
  | b :: bs =>
      let headC := match lookupKEnv fvs cs b with
        | some cl => cl
        | none => kDummyClosure
      headC :: bindersToEnvAux fvs cs bs

/-- `bindersToEnvAux` preserves list length. -/
theorem bindersToEnvAux_length {n : Nat} (fvs : List (Fin n)) (cs : Env) :
    forall bs : List (Fin n), (bindersToEnvAux fvs cs bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (bindersToEnvAux_length fvs cs bs)

/-- Indexing into `bindersToEnvAux` matches `bs[idx]?`. -/
theorem bindersToEnvAux_getElem? {n : Nat} (fvs : List (Fin n)) (cs : Env) :
    forall (bs : List (Fin n)) (idx : Nat),
      (bindersToEnvAux fvs cs bs)[idx]? =
        (bs[idx]?).map (fun b => match lookupKEnv fvs cs b with
          | some cl => cl
          | none => kDummyClosure)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, idx + 1 => bindersToEnvAux_getElem? fvs cs bs idx

/- Mutually recursive projection from `KClosure P` to `PNP.Krivine07MachineStateCore.Closure`. -/
mutual
  /-- Project an annotated closure `c : KClosure P` to a `Krivine07MachineStateCore.Closure`. -/
  def KClosure.toClosure {Gamma : Type} (P : KProg Gamma) : KClosure P -> Closure
    | .mk v env =>
        .mk (P.nodeToKTerm v)
          (bindersToEnvAux (freeVarsList P v) (kClosureListToClosure P env) (P.nodes v).binders)

  /-- Project an environment list structurally to `Krivine07.Env`. -/
  def kClosureListToClosure {Gamma : Type} (P : KProg Gamma) : List (KClosure P) -> Env
    | [] => []
    | c :: cs => c.toClosure P :: kClosureListToClosure P cs
end

/-- `kClosureListToClosure P env` equals `env.map (KClosure.toClosure P)`. -/
theorem kClosureListToClosure_eq_map {Gamma : Type} (P : KProg Gamma) :
    forall env : List (KClosure P), kClosureListToClosure P env = env.map (KClosure.toClosure P)
  | [] => rfl
  | _ :: env => congrArg (List.cons _) (kClosureListToClosure_eq_map P env)

/-- Build a de Bruijn `Krivine07.Env` matching `(P.nodes v).binders` from `freeVarsList P v`. -/
def bindersToEnv {Gamma : Type} (P : KProg Gamma) (v : Fin P.numNodes)
    (env : List (KClosure P)) : Env :=
  bindersToEnvAux (freeVarsList P v) (env.map (KClosure.toClosure P)) (P.nodes v).binders

/-- Unfolding `KClosure.toClosure` via `bindersToEnv`. -/
theorem KClosure.toClosure_mk {Gamma : Type} (P : KProg Gamma)
    (v : Fin P.numNodes) (env : List (KClosure P)) :
    (KClosure.mk v env).toClosure P = .mk (P.nodeToKTerm v) (bindersToEnv P v env) := by
  dsimp only [KClosure.toClosure, bindersToEnv]
  rw [kClosureListToClosure_eq_map P env]

/-- Indexing into `bindersToEnv P v env` matches `lookupKEnv` in `env`. -/
theorem bindersToEnv_getElem? {Gamma : Type} (P : KProg Gamma)
    (v : Fin P.numNodes) (env : List (KClosure P)) (idx : Nat) :
    (bindersToEnv P v env)[idx]? =
      ((P.nodes v).binders[idx]?).map (fun b => match lookupKEnv (freeVarsList P v) env b with
        | some cl => cl.toClosure P
        | none => kDummyClosure) := by
  dsimp only [bindersToEnv]
  rw [bindersToEnvAux_getElem?]
  cases (P.nodes v).binders[idx]? with
  | none => rfl
  | some b =>
      dsimp only [Option.map]
      rw [lookupKEnv_map (KClosure.toClosure P) (freeVarsList P v) env b]
      cases lookupKEnv (freeVarsList P v) env b <;> rfl

/- Mutual proof that every valid `KClosure` / `KEnvValid` yields `Closure.WellScoped`. -/
mutual
  /-- Every valid `KClosure` projects to a `Closure.WellScoped` in `Krivine07MachineStateCore`. -/
  theorem KClosure.toClosure_wellScoped {Gamma : Type} {P : KProg Gamma} :
      forall {ty : KTy} {c : KClosure P}, KClosure.Valid P ty c -> (c.toClosure P).WellScoped
    | ty, .mk v env, hval => by
        have henv : KEnvValid P (freeVarsList P v) env := hval.2
        rw [KClosure.toClosure_mk]
        dsimp only [Closure.WellScoped, bindersToEnv]
        refine And.intro ?_ ?_
        . rw [bindersToEnvAux_length]
          exact P.nodeToKTerm_wellScoped v.1 v.isLt
        . have hwsEnv : EnvWellScoped (env.map (KClosure.toClosure P)) :=
            kEnvValid_wellScoped henv
          have hlookWs : forall b : Fin P.numVars,
              match lookupKEnv (freeVarsList P v) (env.map (KClosure.toClosure P)) b with
              | some cl => cl.WellScoped
              | none => True := by
            intro b
            rw [lookupKEnv_map (KClosure.toClosure P) (freeVarsList P v) env b]
            cases hlk : lookupKEnv (freeVarsList P v) env b with
            | none => exact True.intro
            | some cl =>
                dsimp only [Option.map]
                have hmem : Membership.mem env cl := by
                  have hgen : forall {xs : List (Fin P.numVars)} {cs : List (KClosure P)},
                      lookupKEnv xs cs b = some cl -> Membership.mem cs cl := by
                    intro xs cs; induction xs generalizing cs with
                    | nil => intro h; cases h
                    | cons y ys ih =>
                        intro h; cases cs with
                        | nil => cases h
                        | cons c0 cs0 =>
                            dsimp only [lookupKEnv] at h
                            cases hy : (y == b) with
                            | true =>
                                rw [hy] at h; injection h with heq; rw [heq]; exact List.mem_cons_self ..
                            | false =>
                                rw [hy] at h; exact List.mem_cons_of_mem c0 (ih h)
                  exact hgen hlk
                have hgenMem : forall cs : Env, EnvWellScoped cs ->
                    forall cl : Closure, Membership.mem cs cl -> cl.WellScoped := by
                  intro cs hcs cl hmc; induction cs with
                  | nil => cases hmc
                  | cons c0 cs0 ih =>
                      cases List.mem_cons.mp hmc with
                      | inl he => rw [he]; exact hcs.1
                      | inr htl => exact ih hcs.2 htl
                exact hgenMem _ hwsEnv _ (List.mem_map.mpr (Exists.intro cl (And.intro hmem rfl)))
          have hgen : forall bs : List (Fin P.numVars),
              EnvWellScoped (bindersToEnvAux (freeVarsList P v) (env.map (KClosure.toClosure P)) bs) := by
            intro bs; induction bs with
            | nil => exact True.intro
            | cons b bs ih =>
                dsimp only [bindersToEnvAux, EnvWellScoped]
                refine And.intro ?_ ih
                have hlb := hlookWs b
                cases hlk : lookupKEnv (freeVarsList P v) (env.map (KClosure.toClosure P)) b with
                | none => exact kDummyClosure_wellScoped
                | some cl => rw [hlk] at hlb; exact hlb
          exact hgen (P.nodes v).binders

  private theorem kEnvValid_wellScoped {Gamma : Type} {P : KProg Gamma} :
      forall {xs : List (Fin P.numVars)} {cs : List (KClosure P)},
        KEnvValid P xs cs -> EnvWellScoped (cs.map (KClosure.toClosure P))
    | [], [], _ => True.intro
    | _ :: _, _ :: _, hv =>
        And.intro (KClosure.toClosure_wellScoped hv.1) (kEnvValid_wellScoped hv.2)
end

/-- Annotated configuration `(ctrl, head, args)` of an alternating Krivine machine with states. -/
structure AnnotatedKAMState {Gamma : Type} (P : KProg Gamma) (Q : Type) : Type where
  -- Control automaton location `p : Q`.
  ctrl : Q
  -- Head thunk closure `(N^alpha, rho)`.
  head : KClosure P
  -- Argument thunk closures `(C_1^{alpha_1}, ..., C_k^{alpha_k})`.
  args : List (KClosure P)
  deriving DecidableEq

/-- Well-formedness of an `AnnotatedKAMState`: `head` has some type `alpha`, and `args` matches
    `alpha.argTys` pointwise with valid closures. -/
def AnnotatedKAMState.WellFormed {Gamma : Type} {P : KProg Gamma} {Q : Type}
    (st : AnnotatedKAMState P Q) : Prop :=
  Exists (fun alpha : KTy =>
    KClosure.Valid P alpha st.head /\
    ListRel (fun ty c => KClosure.Valid P ty c) alpha.argTys st.args)

/-- Initial `AnnotatedKAMState` `(q0, (K^0, []), [])`. -/
def initAnnotatedKAM {Gamma : Type} (P : KProg Gamma) {Q : Type} (q0 : Q) : AnnotatedKAMState P Q where
  ctrl := q0
  head := .mk P.root []
  args := []

/-- `initAnnotatedKAM P q0` is always `WellFormed`. -/
theorem initAnnotatedKAM_wellFormed {Gamma : Type} (P : KProg Gamma) {Q : Type} (q0 : Q) :
    (initAnnotatedKAM P q0).WellFormed := by
  refine Exists.intro .base (And.intro ?_ ?_)
  . dsimp only [initAnnotatedKAM, KClosure.Valid]
    refine And.intro P.root_ty ?_
    rw [freeVarsList_root P]; exact True.intro
  . exact ListRel.nil

/-- Direct projection `AnnotatedKAMState -> PNP.Krivine07MachineStateCore.KAMState`. -/
def AnnotatedKAMState.toKAMState {Gamma : Type} {P : KProg Gamma} {Q : Type}
    (st : AnnotatedKAMState P Q) : KAMState :=
  match st.head.toClosure P with
  | .mk t env => { term := t, env := env, stack := st.args.map (KClosure.toClosure P) }

/-- `(initAnnotatedKAM P q0).toKAMState` equals `initKAM P.rootKTerm` identically. -/
theorem initAnnotatedKAM_toKAMState {Gamma : Type} (P : KProg Gamma) {Q : Type} (q0 : Q) :
    (initAnnotatedKAM P q0).toKAMState = initKAM P.rootKTerm := by
  dsimp only [AnnotatedKAMState.toKAMState, initAnnotatedKAM, KClosure.toClosure,
    kClosureListToClosure, bindersToEnvAux, initKAM, KProg.rootKTerm]
  rw [P.root_binders]
  rfl

/-- Every well-formed `AnnotatedKAMState` projects to a `KAMState.WellScoped`. -/
theorem AnnotatedKAMState.toKAMState_wellScoped {Gamma : Type} {P : KProg Gamma} {Q : Type}
    {st : AnnotatedKAMState P Q} (hwf : st.WellFormed) : st.toKAMState.WellScoped := by
  match hwf with
  | Exists.intro alpha (And.intro hhead hargs) =>
      have hhc := KClosure.toClosure_wellScoped hhead
      dsimp only [AnnotatedKAMState.toKAMState, KAMState.WellScoped]
      cases hcl : st.head.toClosure P with
      | mk t env =>
          rw [hcl] at hhc
          dsimp only [Closure.WellScoped] at hhc
          refine And.intro hhc.1 (And.intro hhc.2 ?_)
          have hgen : forall (ts : List KTy) (cs : List (KClosure P)),
              ListRel (fun ty c => KClosure.Valid P ty c) ts cs ->
              EnvWellScoped (cs.map (KClosure.toClosure P)) := by
            intro ts cs hrel; induction hrel with
            | nil => exact True.intro
            | cons hc _ ih => exact And.intro (KClosure.toClosure_wellScoped hc) ih
          exact hgen alpha.argTys st.args hargs

/-- Readback of any well-formed `AnnotatedKAMState`'s projection is closed. -/
theorem AnnotatedKAMState.readbackState_closed {Gamma : Type} {P : KProg Gamma} {Q : Type}
    {st : AnnotatedKAMState P Q} (hwf : st.WellFormed) :
    (readbackState st.toKAMState).Closed :=
  Krivine07MachineStateCore.readbackState_closed (st.toKAMState_wellScoped hwf)

/-- Finality check on `AnnotatedKAMState`: head is a `lam` node and argument stack is empty. -/
def AnnotatedKAMState.IsFinal {Gamma : Type} {P : KProg Gamma} {Q : Type}
    (st : AnnotatedKAMState P Q) : Prop :=
  Exists (fun x => Exists (fun body => (P.nodes st.head.node).kind = .lam x body)) /\
    st.args = []

/-- `AnnotatedKAMState.IsFinal` implies `KAMState.IsFinal st.toKAMState`. -/
theorem AnnotatedKAMState.toKAMState_isFinal {Gamma : Type} {P : KProg Gamma} {Q : Type}
    {st : AnnotatedKAMState P Q} (hf : st.IsFinal) : st.toKAMState.IsFinal := by
  match hf with
  | And.intro (Exists.intro x (Exists.intro body hk)) hargs =>
      dsimp only [KAMState.IsFinal, AnnotatedKAMState.toKAMState]
      cases hhd : st.head with
      | mk v env =>
          rw [hhd, KClosure.node] at hk
          rw [KClosure.toClosure_mk]
          refine And.intro (Exists.intro (P.nodeToKTerm body) (P.nodeToKTerm_lam v x body hk)) ?_
          rw [hargs]; rfl

/-- Free variable depth predicate on de Bruijn `KTerm`: de Bruijn index `idx` is free in `t`
    at binder depth `depth`. -/
def KTerm.FreeAt : Nat -> KTerm -> Nat -> Prop
  | depth, .var n, idx => n = depth + idx
  | depth, .lam b, idx => KTerm.FreeAt (depth + 1) b idx
  | depth, .app f a, idx => KTerm.FreeAt depth f idx \/ KTerm.FreeAt depth a idx

/-- Shifting depth in `KTerm.FreeAt`: `FreeAt (d + 1) t idx <-> FreeAt d t (idx + 1)`. -/
theorem kterm_freeAt_succ : forall (t : KTerm) (d idx : Nat),
    KTerm.FreeAt (d + 1) t idx <-> KTerm.FreeAt d t (idx + 1)
  | .var n, d, idx => by
      dsimp only [KTerm.FreeAt]
      rw [Nat.add_assoc, Nat.add_comm 1 idx]
  | .lam b, d, idx => kterm_freeAt_succ b (d + 1) idx
  | .app f a, d, idx =>
      or_congr (kterm_freeAt_succ f d idx) (kterm_freeAt_succ a d idx)

/-- Closed `KTerm`s have no `FreeAt` indices at any depth. -/
theorem kterm_not_freeAt_of_wellScoped {t : KTerm} {k d idx : Nat}
    (hws : t.WellScoped k) (hle : k <= d) : Not (KTerm.FreeAt d t idx) := by
  induction t generalizing k d with
  | var n =>
      dsimp only [KTerm.FreeAt, KTerm.WellScoped] at hws |-
      intro heq
      have hlt : n < d := Nat.lt_of_lt_of_le hws hle
      rw [heq] at hlt
      exact Nat.not_lt_of_ge (Nat.le_add_right d idx) hlt
  | lam b ih =>
      exact ih hws (Nat.succ_le_succ hle)
  | app f a ihf iha =>
      intro h; cases h with
      | inl hf => exact ihf hws.1 hle hf
      | inr ha => exact iha hws.2 hle ha

/-- Every free de Bruijn index of `P.nodeToKTerm u` maps to a free variable in `(P.nodes u).freeMask`
    at its exact `findBinderIdx` position. -/
theorem kterm_freeAt_nodeToKTerm {Gamma : Type} (P : KProg Gamma) :
    forall (idxNode : Nat) (hlt : idxNode < P.numNodes) (idx : Nat),
      KTerm.FreeAt 0 (P.nodeToKTerm (Fin.mk idxNode hlt)) idx ->
      Exists (fun x : Fin P.numVars =>
        (P.nodes (Fin.mk idxNode hlt)).binders[idx]? = some x /\
        (P.nodes (Fin.mk idxNode hlt)).freeMask x = true /\
        findBinderIdx x (P.nodes (Fin.mk idxNode hlt)).binders = idx)
  | idxNode, hlt, idx, hfree => by
      let u : Fin P.numNodes := Fin.mk idxNode hlt
      cases hkind : (P.nodes u).kind with
      | const a =>
          rw [P.nodeToKTerm_const u a hkind] at hfree
          exact False.elim (kterm_not_freeAt_of_wellScoped (kConstTerm_closed _) (Nat.zero_le 0) hfree)
      | var x =>
          rw [P.nodeToKTerm_var u x hkind] at hfree
          dsimp only [KTerm.FreeAt] at hfree; rw [Nat.zero_add] at hfree
          have hfm : (P.nodes u).freeMask x = true := by
            rw [(P.var_wf u x hkind).2 x]; exact beq_self_eq_true x
          have hget := findBinderIdx_getElem? x _ (P.free_in_binders u x hfm)
          rw [hfree] at hget
          exact Exists.intro x (And.intro hget (And.intro hfm hfree))
      | lam y body =>
          have hwf := P.lam_wf u y body hkind
          have _ : body.1 < idxNode := hwf.1
          rw [P.nodeToKTerm_lam u y body hkind] at hfree
          dsimp only [KTerm.FreeAt] at hfree
          rw [kterm_freeAt_succ] at hfree
          match kterm_freeAt_nodeToKTerm P body.1 body.isLt (idx + 1) hfree with
          | Exists.intro x (And.intro hget (And.intro hfm hfb)) =>
              rw [hwf.2.2.2.2] at hget hfb
              cases hyx : (y == x) with
              | true =>
                  dsimp only [findBinderIdx] at hfb; rw [hyx] at hfb; cases hfb
              | false =>
                  have hne : x != y := by
                    dsimp only [bne]
                    cases hxy : (x == y) with
                    | true => rw [beq_iff_eq.mp hxy, beq_self_eq_true] at hyx; cases hyx
                    | false => rfl
                  have hfb' : findBinderIdx x (P.nodes u).binders = idx := by
                    dsimp only [findBinderIdx] at hfb
                    rw [hyx] at hfb; exact Nat.succ.inj (by rw [Nat.add_comm 1] at hfb; exact hfb)
                  exact Exists.intro x (And.intro hget (And.intro (by rw [hwf.2.2.2.1 x hne]; exact hfm) hfb'))
      | app fn arg =>
          have hwf := P.app_wf u fn arg hkind
          have _ : fn.1 < idxNode := hwf.1
          have _ : arg.1 < idxNode := hwf.2.1
          rw [P.nodeToKTerm_app u fn arg hkind] at hfree
          cases hfree with
          | inl hf =>
              match kterm_freeAt_nodeToKTerm P fn.1 fn.isLt idx hf with
              | Exists.intro x (And.intro hget (And.intro hfm hfb)) =>
                  rw [hwf.2.2.2.2.1] at hget hfb
                  exact Exists.intro x (And.intro hget (And.intro (by rw [hwf.2.2.2.1 x, hfm]; rfl) hfb))
          | inr ha =>
              match kterm_freeAt_nodeToKTerm P arg.1 arg.isLt idx ha with
              | Exists.intro x (And.intro hget (And.intro hfm hfb)) =>
                  rw [hwf.2.2.2.2.2] at hget hfb
                  exact Exists.intro x (And.intro hget (And.intro (by rw [hwf.2.2.2.1 x, hfm, Bool.or_true]) hfb))
      | fix body =>
          have hwf := P.fix_wf u body hkind
          have _ : body.1 < idxNode := hwf.1
          rw [P.nodeToKTerm_fix u body hkind] at hfree
          cases hfree with
          | inl hk => exact False.elim (kterm_not_freeAt_of_wellScoped kFixComb_closed (Nat.zero_le 0) hk)
          | inr hb =>
              match kterm_freeAt_nodeToKTerm P body.1 body.isLt idx hb with
              | Exists.intro x (And.intro hget (And.intro hfm hfb)) =>
                  rw [hwf.2.2.2] at hget hfb
                  exact Exists.intro x (And.intro hget (And.intro (by rw [hwf.2.2.1 x]; exact hfm) hfb))
termination_by idxNode _ _ => idxNode

/- Structural bisimulation on `Krivine07` closures modulo unused environment slots. -/
mutual
  /-- Bisimulation `ClosureBisim` on `Krivine07.Closure` requiring identical terms, equal
      environment lengths, and bisimilar bindings on every `FreeAt 0` variable index. -/
  def ClosureBisim : Closure -> Closure -> Prop
    | .mk t1 e1, .mk t2 e2 => t1 = t2 /\ e1.length = e2.length /\ EnvBisimAt t1 0 e1 e2

  /-- Index-wise bisimulation along environment lists `e1, e2`. -/
  def EnvBisimAt (t : KTerm) : Nat -> List Closure -> List Closure -> Prop
    | _, [], [] => True
    | idx, a1 :: e1, a2 :: e2 =>
        (KTerm.FreeAt 0 t idx -> ClosureBisim a1 a2) /\ EnvBisimAt t (idx + 1) e1 e2
    | _, _, _ => False
end

/-- `EnvBisimAt` lookup inversion at index `n`. -/
theorem envBisimAt_getElem? :
    forall (t : KTerm) (base : Nat) (e1 e2 : List Closure) (off : Nat),
      EnvBisimAt t base e1 e2 ->
      KTerm.FreeAt 0 t (base + off) ->
      match e1[off]?, e2[off]? with
      | some a1, some a2 => ClosureBisim a1 a2
      | none, none => True
      | _, _ => False
  | _, _, [], [], _, _, _ => True.intro
  | _, _, [], _ :: _, _, h, _ => False.elim h
  | _, _, _ :: _, [], _, h, _ => False.elim h
  | t, base, a1 :: _, a2 :: _, 0, h, hf => by
      rw [Nat.add_zero] at hf; exact h.1 hf
  | t, base, _ :: e1, _ :: e2, off + 1, h, hf => by
      have h' : KTerm.FreeAt 0 t ((base + 1) + off) := by
        rw [Nat.add_assoc, Nat.add_comm 1 off, <- Nat.add_assoc]; exact hf
      exact envBisimAt_getElem? t (base + 1) e1 e2 off h.2 h'

/-- Construct `EnvBisimAt` from pointwise `FreeAt 0` agreement. -/
theorem envBisimAt_of_forall :
    forall (t : KTerm) (base : Nat) (e1 e2 : List Closure),
      e1.length = e2.length ->
      (forall off : Nat, KTerm.FreeAt 0 t (base + off) ->
        match e1[off]?, e2[off]? with
        | some a1, some a2 => ClosureBisim a1 a2
        | _, _ => True) ->
      EnvBisimAt t base e1 e2
  | _, _, [], [], _, _ => True.intro
  | _, _, [], _ :: _, hlen, _ => by cases hlen
  | _, _, _ :: _, [], hlen, _ => by cases hlen
  | t, base, a1 :: e1, a2 :: e2, hlen, hf => by
      refine And.intro ?_ (envBisimAt_of_forall t (base + 1) e1 e2 (Nat.succ.inj hlen) (fun off hoff => ?_))
      . intro h0; exact hf 0 (by rw [Nat.add_zero]; exact h0)
      . have hoff' : KTerm.FreeAt 0 t (base + (off + 1)) := by
          rw [Nat.add_assoc, Nat.add_comm 1 off] at hoff; exact hoff
        exact hf (off + 1) hoff'

/- Reflexivity and transitivity of `ClosureBisim`. -/
mutual
  /-- `ClosureBisim` is reflexive. -/
  theorem closureBisim_refl : forall c : Closure, ClosureBisim c c
    | .mk t e =>
        And.intro rfl (And.intro rfl (envBisimAt_refl t 0 e))

  private theorem envBisimAt_refl (t : KTerm) (base : Nat) :
      forall e : List Closure, EnvBisimAt t base e e
    | [] => True.intro
    | a :: e => And.intro (fun _ => closureBisim_refl a) (envBisimAt_refl t (base + 1) e)
end

/-- `ListRel ClosureBisim` on mapped closure lists is reflexive. -/
theorem listRel_closureBisim_refl {Gamma : Type} {P : KProg Gamma} :
    forall xs : List (KClosure P),
      ListRel ClosureBisim (xs.map (KClosure.toClosure P)) (xs.map (KClosure.toClosure P))
  | [] => ListRel.nil
  | _ :: xs => ListRel.cons (closureBisim_refl _) (listRel_closureBisim_refl xs)

mutual
  /-- `ClosureBisim` is transitive. -/
  theorem closureBisim_trans :
      forall {c1 c2 c3 : Closure}, ClosureBisim c1 c2 -> ClosureBisim c2 c3 -> ClosureBisim c1 c3
    | .mk t1 e1, .mk t2 e2, .mk t3 e3, h12, h23 => by
        cases h12 with
        | intro ht12 he12 =>
            cases h23 with
            | intro ht23 he23 =>
                subst ht12; subst ht23
                exact And.intro rfl (And.intro (he12.1.trans he23.1) (envBisimAt_trans t1 0 e1 e2 e3 he12.2 he23.2))

  private theorem envBisimAt_trans (t : KTerm) (base : Nat) :
      forall (e1 e2 e3 : List Closure),
        EnvBisimAt t base e1 e2 -> EnvBisimAt t base e2 e3 -> EnvBisimAt t base e1 e3
    | [], [], [], _, _ => True.intro
    | [], [], _ :: _, _, h23 => False.elim h23
    | [], _ :: _, _, h12, _ => False.elim h12
    | _ :: _, [], _, h12, _ => False.elim h12
    | _ :: _, _ :: _, [], _, h23 => False.elim h23
    | _ :: _, _ :: _, _ :: _, h12, h23 =>
        And.intro
          (fun hfree => closureBisim_trans (h12.1 hfree) (h23.1 hfree))
          (envBisimAt_trans t (base + 1) _ _ _ h12.2 h23.2)
end

/-- Transitivity of `ListRel ClosureBisim`. -/
theorem listRel_closureBisim_trans :
    forall {s1 s2 s3 : List Closure},
      ListRel ClosureBisim s1 s2 -> ListRel ClosureBisim s2 s3 -> ListRel ClosureBisim s1 s3
  | [], [], [], _, _ => ListRel.nil
  | _ :: _, _ :: _, _ :: _, .cons h12 t12, .cons h23 t23 =>
      ListRel.cons (closureBisim_trans h12 h23) (listRel_closureBisim_trans t12 t23)

/-- Helper: an element retrieved by `e[idx]? = some a` has strictly smaller `sizeOf` than `e`. -/
private theorem getElem?_env_sizeOf_lt :
    forall (e : Env) (idx : Nat) (a : Closure), e[idx]? = some a -> sizeOf a < sizeOf e
  | [], _, _, h => by cases h
  | a0 :: es, 0, a, h => by
      dsimp only [List.getElem?_cons_zero] at h
      injection h with heq; subst heq
      rw [List.cons.sizeOf_spec, Nat.add_comm 1 (sizeOf a0)]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  | a0 :: es, idx + 1, a, h => by
      dsimp only [List.getElem?_cons_succ] at h
      have ih := getElem?_env_sizeOf_lt es idx a h
      rw [List.cons.sizeOf_spec]
      exact Nat.lt_trans ih (Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.zero_lt_succ 0) _))

/-- Bisimilar closures have identical `readbackClosure`. -/
theorem closureBisim_readback :
    forall {c1 c2 : Closure}, ClosureBisim c1 c2 -> readbackClosure c1 = readbackClosure c2
  | .mk t1 e1, .mk t2 e2, And.intro ht (And.intro hlen he) => by
      subst ht; dsimp only [readbackClosure]
      have heq : forall (d : Nat) (u : KTerm),
          (forall idx : Nat, KTerm.FreeAt d u idx ->
            match e1[idx]?, e2[idx]? with
            | some a1, some a2 => readbackClosure a1 = readbackClosure a2
            | none, none => True
            | _, _ => False) ->
          substEnv d (readbackEnv e1) u = substEnv d (readbackEnv e2) u := by
        intro d u; induction u generalizing d with
        | var n =>
            intro hfree; dsimp only [substEnv]
            cases Nat.lt_or_ge n d with
            | inl hlt =>
                have hd : n < d := hlt
                simp [hd]
            | inr hge =>
                have hnot : Not (n < d) := Nat.not_lt_of_ge hge
                have hfr : KTerm.FreeAt d (.var n) (n - d) := by
                  dsimp only [KTerm.FreeAt]; exact (Nat.add_sub_cancel' hge).symm
                have hget := hfree (n - d) hfr
                rw [readbackEnv_getElem?, readbackEnv_getElem?]
                cases hg1 : e1[n - d]? with
                | none =>
                    cases hg2 : e2[n - d]? with
                    | none => simp [hnot, hlen, readbackEnv_length]
                    | some _ => rw [hg1, hg2] at hget; exact False.elim hget
                | some a1 =>
                    cases hg2 : e2[n - d]? with
                    | none => rw [hg1, hg2] at hget; exact False.elim hget
                    | some a2 =>
                        rw [hg1, hg2] at hget
                        simp [hnot, hget]
        | lam b ih =>
            intro hfree; dsimp only [substEnv]
            exact congrArg KTerm.lam (ih (d + 1) (fun idx hidx => hfree idx hidx))
        | app f a ihf iha =>
            intro hfree; dsimp only [substEnv]
            exact congr (congrArg KTerm.app
              (ihf d (fun idx hidx => hfree idx (Or.inl hidx))))
              (iha d (fun idx hidx => hfree idx (Or.inr hidx)))
      refine heq 0 t1 (fun idx hidx => ?_)
      have hidx0 : KTerm.FreeAt 0 t1 (0 + idx) := by rw [Nat.zero_add]; exact hidx
      have hg := envBisimAt_getElem? t1 0 e1 e2 idx he hidx0
      cases hg1 : e1[idx]? with
      | none =>
          cases hg2 : e2[idx]? with
          | none => exact True.intro
          | some _ => rw [hg1, hg2] at hg; exact False.elim hg
      | some a1 =>
          cases hg2 : e2[idx]? with
          | none => rw [hg1, hg2] at hg; exact False.elim hg
          | some a2 =>
              rw [hg1, hg2] at hg
              have _ : sizeOf a1 < 1 + sizeOf t1 + sizeOf e1 :=
                Nat.lt_trans (getElem?_env_sizeOf_lt e1 idx a1 hg1)
                  (Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.zero_lt_succ 0) _))
              exact closureBisim_readback hg
termination_by c1 _ _ => sizeOf c1

/-- `KAMStateBisim st1 st2` holds when head closures and stack lists are pairwise `ClosureBisim`. -/
def KAMStateBisim (st1 st2 : KAMState) : Prop :=
  ClosureBisim (.mk st1.term st1.env) (.mk st2.term st2.env) /\
    ListRel ClosureBisim st1.stack st2.stack

/-- Transitivity of `KAMStateBisim`. -/
theorem kamStateBisim_trans {st1 st2 st3 : KAMState}
    (h12 : KAMStateBisim st1 st2) (h23 : KAMStateBisim st2 st3) :
    KAMStateBisim st1 st3 :=
  And.intro (closureBisim_trans h12.1 h23.1) (listRel_closureBisim_trans h12.2 h23.2)

/-- `KAMStateBisim` preserves `readbackState` identically. -/
theorem kamStateBisim_readback {st1 st2 : KAMState} (h : KAMStateBisim st1 st2) :
    readbackState st1 = readbackState st2 := by
  dsimp only [readbackState]
  have hhd := closureBisim_readback h.1
  have hstk : forall {t1 t2 : KTerm} {s1 s2 : Stack},
      t1 = t2 -> ListRel ClosureBisim s1 s2 -> applyStack t1 s1 = applyStack t2 s2 := by
    intro t1 t2 s1 s2 ht hs; induction hs generalizing t1 t2 with
    | nil => exact ht
    | cons hc _ ih =>
        dsimp only [applyStack]
        exact ih (congr (congrArg KTerm.app ht) (closureBisim_readback hc))
  exact hstk hhd h.2

/-- Coerce strict two-sided `match e1[off]?, e2[off]?` into `envBisimAt_of_forall`'s goal. -/
private theorem envBisimAt_cast {e1 e2 : Env} {off : Nat}
    (hg : match e1[off]?, e2[off]? with
      | some a1, some a2 => ClosureBisim a1 a2
      | none, none => True
      | _, _ => False) :
    match e1[off]?, e2[off]? with
    | some a1, some a2 => ClosureBisim a1 a2
    | _, _ => True := by
  cases hg1 : e1[off]? with
  | none =>
      cases hg2 : e2[off]? with
      | none => exact True.intro
      | some _ => rw [hg1, hg2] at hg; exact False.elim hg
  | some _ =>
      cases hg2 : e2[off]? with
      | none => rw [hg1, hg2] at hg; exact False.elim hg
      | some _ => rw [hg1, hg2] at hg; exact hg

/-- Forward simulation of `KAMStep` across `KAMStateBisim`. -/
theorem kamStep_bisim {st1 st2 st1' : KAMState}
    (hb : KAMStateBisim st1 st2) (hstep : KAMStep st1 st1') :
    Exists (fun st2' : KAMState => KAMStep st2 st2' /\ KAMStateBisim st1' st2') := by
  cases st1 with
  | mk t1 e1 s1 =>
      cases st2 with
      | mk t2 e2 s2 =>
          have hhd := hb.1; dsimp only [ClosureBisim] at hhd
          cases hhd with
          | intro ht hehd =>
              cases hehd with
              | intro hlen he =>
                  subst ht
                  cases hstep with
                  | push f a _ _ =>
                      refine Exists.intro { term := f, env := e2, stack := .mk a e2 :: s2 }
                        (And.intro (.push f a e2 s2) ?_)
                      have hf : ClosureBisim (.mk f e1) (.mk f e2) := by
                        refine And.intro rfl (And.intro hlen (envBisimAt_of_forall f 0 e1 e2 hlen
                          (fun off hoff => ?_)))
                        rw [Nat.zero_add] at hoff
                        exact envBisimAt_cast (envBisimAt_getElem? (.app f a) 0 e1 e2 off he
                          (by rw [Nat.zero_add]; exact Or.inl hoff))
                      have ha : ClosureBisim (.mk a e1) (.mk a e2) := by
                        refine And.intro rfl (And.intro hlen (envBisimAt_of_forall a 0 e1 e2 hlen
                          (fun off hoff => ?_)))
                        rw [Nat.zero_add] at hoff
                        exact envBisimAt_cast (envBisimAt_getElem? (.app f a) 0 e1 e2 off he
                          (by rw [Nat.zero_add]; exact Or.inr hoff))
                      exact And.intro hf (ListRel.cons ha hb.2)
                  | grab b _ c1 s1' =>
                      cases hb.2 with
                      | cons hc hstk =>
                          rename_i c2 s2'
                          refine Exists.intro { term := b, env := c2 :: e2, stack := s2' }
                            (And.intro (.grab b e2 c2 s2') ?_)
                          have hb' : ClosureBisim (.mk b (c1 :: e1)) (.mk b (c2 :: e2)) := by
                            refine And.intro rfl (And.intro (congrArg Nat.succ hlen) ?_)
                            refine envBisimAt_of_forall b 0 (c1 :: e1) (c2 :: e2) (congrArg Nat.succ hlen)
                              (fun off hoff => ?_)
                            cases off with
                            | zero => exact hc
                            | succ idx =>
                                have hfr : KTerm.FreeAt 0 (.lam b) (0 + idx) := by
                                  dsimp only [KTerm.FreeAt]; rw [kterm_freeAt_succ, Nat.zero_add] at *; exact hoff
                                dsimp only [List.getElem?_cons_succ]
                                exact envBisimAt_cast (envBisimAt_getElem? (.lam b) 0 e1 e2 idx he hfr)
                          exact And.intro hb' hstk
                  | @access n _ t' e1' _ hget1 =>
                      have hfr : KTerm.FreeAt 0 (.var n) (0 + n) := by
                        dsimp only [KTerm.FreeAt]; rw [Nat.zero_add, Nat.zero_add]
                      have hg := envBisimAt_getElem? (.var n) 0 e1 e2 n he hfr
                      rw [hget1] at hg
                      cases hget2 : e2[n]? with
                      | none => rw [hget2] at hg; exact False.elim hg
                      | some c2 =>
                          rw [hget2] at hg
                          cases c2 with
                          | mk t2' e2' =>
                              exact Exists.intro { term := t2', env := e2', stack := s2 }
                                (And.intro (.access s2 hget2) (And.intro hg hb.2))

/-- Helper: environment restriction agrees with full environment on all free variables of `u`,
    inducing `ClosureBisim` on `KClosure.toClosure`. -/
theorem toClosure_restrict_bisim {Gamma : Type} (P : KProg Gamma)
    (u v : Fin P.numNodes) (env : List (KClosure P))
    (hbind : (P.nodes u).binders = (P.nodes v).binders)
    (hsub : forall x : Fin P.numVars, Membership.mem (freeVarsList P u) x -> Membership.mem (freeVarsList P v) x)
    (hlen : env.length = (freeVarsList P v).length) :
    ClosureBisim
      ((KClosure.mk u (restrictKEnv P (freeVarsList P u) (freeVarsList P v) env)).toClosure P)
      (.mk (P.nodeToKTerm u) (bindersToEnv P v env)) := by
  rw [KClosure.toClosure_mk]
  refine And.intro rfl (And.intro ?_ ?_)
  . dsimp only [bindersToEnv]; rw [bindersToEnvAux_length, bindersToEnvAux_length, hbind]
  . refine envBisimAt_of_forall (P.nodeToKTerm u) 0 _ _ (by
        dsimp only [bindersToEnv]; rw [bindersToEnvAux_length, bindersToEnvAux_length, hbind])
      (fun off hoff => ?_)
    rw [Nat.zero_add] at hoff
    match kterm_freeAt_nodeToKTerm P u.1 u.isLt off hoff with
    | Exists.intro x (And.intro hget (And.intro hfm _)) =>
        rw [bindersToEnv_getElem?, bindersToEnv_getElem?, hget, <- hbind, hget]
        dsimp only [Option.map]
        have hxU : Membership.mem (freeVarsList P u) x := (mem_freeVarsList_iff P u x).mpr hfm
        rw [lookupKEnv_restrict P (freeVarsList P u) (freeVarsList P v) env hlen hsub hxU]
        cases lookupKEnv (freeVarsList P v) env x with
        | none => exact closureBisim_refl kDummyClosure
        | some cl => exact closureBisim_refl (cl.toClosure P)

/-- Helper: `grab` closure bisimulation matching `(lam x body, env, c0 :: rest)` with
    `(body, restrict (c0 :: env))`. -/
theorem toClosure_grab_bisim {Gamma : Type} (P : KProg Gamma)
    (x : Fin P.numVars) (body : Fin P.numNodes) (hnode : Fin P.numNodes)
    (hlam : (P.nodes hnode).kind = .lam x body)
    (env : List (KClosure P)) (c0 : KClosure P)
    (hlen : env.length = (freeVarsList P hnode).length) :
    let envBody := restrictKEnv P (freeVarsList P body) (x :: freeVarsList P hnode) (c0 :: env)
    ClosureBisim
      ((KClosure.mk body envBody).toClosure P)
      (.mk (P.nodeToKTerm body) (c0.toClosure P :: bindersToEnv P hnode env)) := by
  intro envBody
  have hwf := P.lam_wf hnode x body hlam
  rw [KClosure.toClosure_mk]
  refine And.intro rfl (And.intro ?_ ?_)
  . dsimp only [bindersToEnv]
    rw [bindersToEnvAux_length, hwf.2.2.2.2, List.length_cons, List.length_cons, bindersToEnvAux_length]
  . refine envBisimAt_of_forall (P.nodeToKTerm body) 0 _ _ (by
        dsimp only [bindersToEnv]
        rw [bindersToEnvAux_length, hwf.2.2.2.2, List.length_cons, List.length_cons, bindersToEnvAux_length])
      (fun off hoff => ?_)
    rw [Nat.zero_add] at hoff
    match kterm_freeAt_nodeToKTerm P body.1 body.isLt off hoff with
    | Exists.intro y (And.intro hget (And.intro hfm _)) =>
        rw [bindersToEnv_getElem?, hget]
        dsimp only [Option.map]
        have hyBody : Membership.mem (freeVarsList P body) y := (mem_freeVarsList_iff P body y).mpr hfm
        have hsub : forall z : Fin P.numVars, Membership.mem (freeVarsList P body) z ->
            Membership.mem (x :: freeVarsList P hnode) z := by
          intro z hz
          have hzF := (mem_freeVarsList_iff P body z).mp hz
          cases hzx : (z == x) with
          | true => rw [beq_iff_eq.mp hzx]; exact List.mem_cons_self ..
          | false =>
              have hne : z != x := by dsimp only [bne]; rw [hzx]; rfl
              refine List.mem_cons_of_mem x ((mem_freeVarsList_iff P hnode z).mpr ?_)
              rw [hwf.2.2.2.1 z hne]; exact hzF
        have hlen' : (c0 :: env).length = (x :: freeVarsList P hnode).length :=
          congrArg Nat.succ hlen
        rw [lookupKEnv_restrict P (freeVarsList P body) (x :: freeVarsList P hnode) (c0 :: env)
          hlen' hsub hyBody]
        rw [hwf.2.2.2.2] at hget
        cases off with
        | zero =>
            dsimp only [List.getElem?_cons_zero] at hget
            injection hget with hxy; subst hxy
            simp only [lookupKEnv, beq_self_eq_true, ite_true]
            exact closureBisim_refl (c0.toClosure P)
        | succ idx =>
            dsimp only [List.getElem?_cons_succ] at hget
            dsimp only [List.getElem?_cons_succ]
            rw [bindersToEnv_getElem?, hget]
            dsimp only [Option.map, lookupKEnv]
            have hne : (x == y) = false := by
              cases hxy : (x == y) with
              | true =>
                  have hxeq := beq_iff_eq.mp hxy; subst hxeq
                  -- If `x == y` then `findBinderIdx` at `body` would be `0`, contradicting `off = idx + 1`.
                  exact False.elim (by
                    have h := (kterm_freeAt_nodeToKTerm P body.1 body.isLt (idx + 1) hoff)
                    match h with
                    | Exists.intro z (And.intro hz1 (And.intro _ hz3)) =>
                        rw [hwf.2.2.2.2] at hz1
                        have hzx : z = x := Option.some.inj (hz1.symm.trans hget)
                        subst hzx
                        rw [hwf.2.2.2.2] at hz3
                        dsimp only [findBinderIdx] at hz3
                        rw [beq_self_eq_true] at hz3
                        cases hz3)
              | false => rfl
            rw [hne]
            cases lookupKEnv (freeVarsList P hnode) env y with
            | none => exact closureBisim_refl kDummyClosure
            | some cl => exact closureBisim_refl (cl.toClosure P)

/-- Alternating Krivine machine with states `KM = (prog, ata)` (`Section 4.3`). -/
structure KM (Gamma Q : Type) : Type where
  -- Typed `lambda Y` program `K^0`.
  prog : KProg Gamma
  -- Flat ordered alphabet for `Gamma` (`ord = 1`) matching `prog.gammaRank`.
  gammaSym : OrdSym Gamma
  -- Rank consistency between `gammaSym` and `prog.gammaRank`.
  gammaRank_eq : forall a : Gamma, gammaSym.rank a = prog.gammaRank a
  -- Order consistency (`gammaSym.ord a = 1`).
  gammaOrd_eq : forall a : Gamma, gammaSym.ord a = 1
  -- Alternating tree automaton `(Gamma, Q, Delta)`.
  ata : AltTreeAutomaton gammaSym Q

/-- Maximum rank among constants in `Gamma`. -/
def kmMaxRank {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) : Nat :=
  listMax ((FinAlpha.univ : List Gamma).map M.prog.gammaRank)

/-- Every constant `a : Gamma` has `M.prog.gammaRank a <= kmMaxRank M`. -/
theorem kmMaxRank_le {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) (a : Gamma) :
    M.prog.gammaRank a <= kmMaxRank M :=
  mem_le_listMax (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl)))

/-- Non-determinism predicate for a Krivine machine `M` (`Section 4.3`):
    `M.ata` is non-deterministic (`IsNonDetAut`) and all letters in `Gamma` have rank `<= 1`. -/
def KM.IsNonDet {Gamma Q : Type} [FinAlpha Gamma] (M : KM Gamma Q) : Prop :=
  IsNonDetAut M.ata /\ (forall a : Gamma, M.prog.gammaRank a <= 1)

/-- One-step alternating transition relation `KMStep M c U` (`Section 4.3`):
    deterministic for `var`, `app`, `fix`, `lam`, and alternating for `const` transitions in `M.ata`. -/
def KMStep {Gamma Q : Type} (M : KM Gamma Q)
    (c : AnnotatedKAMState M.prog Q) (U : List (AnnotatedKAMState M.prog Q)) : Prop :=
  match c.head with
  | .mk v env =>
      match (M.prog.nodes v).kind with
      | .var x =>
          Exists (fun cl : KClosure M.prog =>
            lookupKEnv (freeVarsList M.prog v) env x = some cl /\
            U = [{ ctrl := c.ctrl, head := cl, args := c.args }])
      | .app fn arg =>
          let h1 := KClosure.mk fn (restrictKEnv M.prog (freeVarsList M.prog fn) (freeVarsList M.prog v) env)
          let a1 := KClosure.mk arg (restrictKEnv M.prog (freeVarsList M.prog arg) (freeVarsList M.prog v) env)
          U = [{ ctrl := c.ctrl, head := h1, args := a1 :: c.args }]
      | .fix body =>
          U = [{ ctrl := c.ctrl, head := .mk body env, args := c.head :: c.args }]
      | .lam x body =>
          match c.args with
          | [] => False
          | c0 :: rest =>
              let env' := restrictKEnv M.prog (freeVarsList M.prog body) (x :: freeVarsList M.prog v) (c0 :: env)
              U = [{ ctrl := c.ctrl, head := .mk body env', args := rest }]
      | .const a =>
          Exists (fun tr : ATATrans Gamma Q =>
            Membership.mem M.ata.trans tr /\ tr.state = c.ctrl /\ tr.sym = a /\
            U = (tr.children.zip c.args).flatMap (fun pr =>
              pr.1.map (fun q => { ctrl := q, head := pr.2, args := [] })))

/-- Backward reachability `KMPreStar M target c` anchored on `GenPreStar`. -/
def KMPreStar {Gamma Q : Type} (M : KM Gamma Q)
    (target : AnnotatedKAMState M.prog Q -> Prop) (c : AnnotatedKAMState M.prog Q) : Prop :=
  GenPreStar (KMStep M) target c

/-- `KMStep` preserves `AnnotatedKAMState.WellFormed`. -/
theorem kmStep_wellFormed {Gamma Q : Type} (M : KM Gamma Q)
    {c : AnnotatedKAMState M.prog Q} {U : List (AnnotatedKAMState M.prog Q)}
    (hc : c.WellFormed) (hst : KMStep M c U) :
    forall u : AnnotatedKAMState M.prog Q, Membership.mem U u -> u.WellFormed := by
  cases hc with
  | intro alpha hca =>
      have hhead := hca.1
      have hargs := hca.2
      cases hhd : c.head with
      | mk v env =>
  dsimp only [KMStep] at hst
  rw [hhd] at hhead hst
  dsimp only at hst
  cases hk : (M.prog.nodes v).kind with
  | var x =>
      rw [hk] at hst
      match hst with
      | Exists.intro cl (And.intro hlk hU) =>
          intro u hu; rw [hU, List.mem_singleton] at hu; subst hu
          have hwf := M.prog.var_wf v x hk
          have hcl := hhead.2.lookup_valid hlk
          have halpha : alpha = M.prog.varTy x := hhead.1.symm.trans hwf.1
          subst halpha
          exact Exists.intro (M.prog.varTy x) (And.intro hcl hargs)
  | app fn arg =>
      rw [hk] at hst; subst hst
      intro u hu; rw [List.mem_singleton] at hu; subst hu
      have hwf := M.prog.app_wf v fn arg hk
      have hsubF : forall y, Membership.mem (freeVarsList M.prog fn) y ->
          Membership.mem (freeVarsList M.prog v) y := fun y hy =>
        (mem_freeVarsList_iff M.prog v y).mpr (by
          rw [hwf.2.2.2.1 y, (mem_freeVarsList_iff M.prog fn y).mp hy]; rfl)
      have hsubA : forall y, Membership.mem (freeVarsList M.prog arg) y ->
          Membership.mem (freeVarsList M.prog v) y := fun y hy =>
        (mem_freeVarsList_iff M.prog v y).mpr (by
          rw [hwf.2.2.2.1 y, (mem_freeVarsList_iff M.prog arg y).mp hy, Bool.or_true])
      refine Exists.intro (M.prog.nodes fn).ty (And.intro
        (And.intro rfl (hhead.2.restrict hsubF)) ?_)
      rw [hwf.2.2.1, hhead.1]
      exact ListRel.cons (And.intro rfl (hhead.2.restrict hsubA)) hargs
  | fix body =>
      rw [hk] at hst; subst hst
      intro u hu; rw [List.mem_singleton] at hu; subst hu
      have hwf := M.prog.fix_wf v body hk
      have hfvEq : freeVarsList M.prog body = freeVarsList M.prog v := by
        dsimp only [freeVarsList]; refine List.filter_congr (fun y _ => (hwf.2.2.1 y).symm)
      refine Exists.intro (M.prog.nodes body).ty (And.intro
        (And.intro rfl (by rw [hfvEq]; exact hhead.2)) ?_)
      rw [hwf.2.1, hhead.1]; exact ListRel.cons hhead hargs
  | lam x body =>
      rw [hk] at hst
      cases harg : c.args with
      | nil => rw [harg] at hst; exact False.elim hst
      | cons c0 rest =>
          rw [harg] at hst hargs; subst hst
          intro u hu; rw [List.mem_singleton] at hu; subst hu
          have hwf := M.prog.lam_wf v x body hk
          have htyEq : alpha = .arr (M.prog.varTy x) (M.prog.nodes body).ty := hhead.1.symm.trans hwf.2.1
          subst htyEq
          cases hargs with
          | cons hc0 hrest =>
              have hsubB : forall y, Membership.mem (freeVarsList M.prog body) y ->
                  Membership.mem (x :: freeVarsList M.prog v) y := by
                intro y hy; cases hyx : (y == x) with
                | true => rw [beq_iff_eq.mp hyx]; exact List.mem_cons_self ..
                | false =>
                    refine List.mem_cons_of_mem x ((mem_freeVarsList_iff M.prog v y).mpr ?_)
                    rw [hwf.2.2.2.1 y (by dsimp only [bne]; rw [hyx]; rfl)]
                    exact (mem_freeVarsList_iff M.prog body y).mp hy
              exact Exists.intro (M.prog.nodes body).ty
                (And.intro (And.intro rfl (KEnvValid.restrict hsubB (And.intro hc0 hhead.2))) hrest)
  | const a =>
      rw [hk] at hst
      match hst with
      | Exists.intro tr (And.intro htr (And.intro _ (And.intro hsym hU))) =>
          intro u hu; rw [hU] at hu
          match List.mem_flatMap.mp hu with
          | Exists.intro pr (And.intro hpr hq) =>
              match List.mem_map.mp hq with
              | Exists.intro q (And.intro _ heq) =>
                  subst heq
                  have hwf := M.prog.const_wf v a hk
                  have hcArg : KClosure.Valid M.prog .base pr.2 := by
                    have hm := (List.of_mem_zip hpr).2
                    have hmemTy : ListRel (fun ty c => KClosure.Valid M.prog ty c)
                        (List.replicate (M.prog.gammaRank a) .base) c.args := by
                      have hargs' := hargs
                      rw [<- hhead.1, hwf.1, KTy.baseChain_argTys] at hargs'
                      exact hargs'
                    have hgen : forall {ts : List KTy} {cs : List (KClosure M.prog)},
                        (forall t, Membership.mem ts t -> t = .base) ->
                        ListRel (fun ty c => KClosure.Valid M.prog ty c) ts cs ->
                        forall d, Membership.mem cs d -> KClosure.Valid M.prog .base d := by
                      intro ts cs hts hrel; induction hrel with
                      | nil => intro _ hd; cases hd
                      | @cons t1 c1 _ _ hc1 _ ih =>
                          intro d hd; cases List.mem_cons.mp hd with
                          | inl he => subst he; rw [<- hts t1 (List.mem_cons_self ..)]; exact hc1
                          | inr htl => exact ih (fun t2 ht2 => hts t2 (List.mem_cons_of_mem t1 ht2)) d htl
                    exact hgen (fun t ht => (List.mem_replicate.mp ht).2) hmemTy pr.2 hm
                  exact Exists.intro .base (And.intro hcArg ListRel.nil)

/-- Pure-`lambda` one-step bridge: when `M.prog.IsPureLam`, every `KMStep M c [c']` corresponds
    to a `KAMStep` on `c.toKAMState` up to `KAMStateBisim`. -/
theorem kmStep_pure_to_kamStep {Gamma Q : Type} (M : KM Gamma Q) (hpure : M.prog.IsPureLam)
    {c c' : AnnotatedKAMState M.prog Q} (hc : c.WellFormed) (hst : KMStep M c [c']) :
    Exists (fun kam' : KAMState =>
      KAMStep c.toKAMState kam' /\ KAMStateBisim c'.toKAMState kam') := by
  cases hc with
  | intro alpha hca =>
      have hhead := hca.1
      cases hhd : c.head with
      | mk v env =>
          dsimp only [KMStep] at hst
          rw [hhd] at hhead hst
          dsimp only at hst
          have hto : c.toKAMState =
              { term := M.prog.nodeToKTerm v
                env := bindersToEnv M.prog v env
                stack := c.args.map (KClosure.toClosure M.prog) } := by
            dsimp only [AnnotatedKAMState.toKAMState]; rw [hhd, KClosure.toClosure_mk]
          have hpv := hpure v
          cases hk : (M.prog.nodes v).kind with
          | const a => rw [hk] at hpv; exact False.elim hpv
          | fix body => rw [hk] at hpv; exact False.elim hpv
          | var x =>
              rw [hk] at hst
              match hst with
              | Exists.intro cl (And.intro hlk hU) =>
                  injection hU with hce _; subst hce
                  have hwf := M.prog.var_wf v x hk
                  have hfm : (M.prog.nodes v).freeMask x = true := by
                    rw [hwf.2 x]; exact beq_self_eq_true x
                  have hgetB := findBinderIdx_getElem? x _ (M.prog.free_in_binders v x hfm)
                  have henv : (bindersToEnv M.prog v env)[findBinderIdx x (M.prog.nodes v).binders]? =
                      some (cl.toClosure M.prog) := by
                    rw [bindersToEnv_getElem?, hgetB]; dsimp only [Option.map]; rw [hlk]
                  cases hcl : cl.toClosure M.prog with
                  | mk t' e' =>
                      rw [hcl] at henv
                      have hstep : KAMStep c.toKAMState
                          { term := t', env := e', stack := c.args.map (KClosure.toClosure M.prog) } := by
                        rw [hto, M.prog.nodeToKTerm_var v x hk]
                        exact KAMStep.access _ henv
                      refine Exists.intro
                        { term := t', env := e', stack := c.args.map (KClosure.toClosure M.prog) }
                        (And.intro hstep ?_)
                      dsimp only [KAMStateBisim, AnnotatedKAMState.toKAMState]; rw [hcl]
                      exact And.intro (closureBisim_refl (.mk t' e')) (listRel_closureBisim_refl c.args)
          | app fn arg =>
              rw [hk] at hst; injection hst with hce _; subst hce
              have hwf := M.prog.app_wf v fn arg hk
              have hstep : KAMStep c.toKAMState
                  { term := M.prog.nodeToKTerm fn
                    env := bindersToEnv M.prog v env
                    stack := .mk (M.prog.nodeToKTerm arg) (bindersToEnv M.prog v env) ::
                      c.args.map (KClosure.toClosure M.prog) } := by
                rw [hto, M.prog.nodeToKTerm_app v fn arg hk]
                exact KAMStep.push _ _ _ _
              refine Exists.intro _ (And.intro hstep ?_)
              have hsubF : forall y, Membership.mem (freeVarsList M.prog fn) y ->
                  Membership.mem (freeVarsList M.prog v) y := fun y hy =>
                (mem_freeVarsList_iff M.prog v y).mpr (by
                  rw [hwf.2.2.2.1 y, (mem_freeVarsList_iff M.prog fn y).mp hy]; rfl)
              have hsubA : forall y, Membership.mem (freeVarsList M.prog arg) y ->
                  Membership.mem (freeVarsList M.prog v) y := fun y hy =>
                (mem_freeVarsList_iff M.prog v y).mpr (by
                  rw [hwf.2.2.2.1 y, (mem_freeVarsList_iff M.prog arg y).mp hy, Bool.or_true])
              have hb1 := toClosure_restrict_bisim M.prog fn v env hwf.2.2.2.2.1 hsubF hhead.2.length_eq
              have hb2 := toClosure_restrict_bisim M.prog arg v env hwf.2.2.2.2.2 hsubA hhead.2.length_eq
              dsimp only [KAMStateBisim, AnnotatedKAMState.toKAMState]
              rw [List.map_cons]
              exact And.intro hb1 (ListRel.cons hb2 (listRel_closureBisim_refl c.args))
          | lam x body =>
              rw [hk] at hst
              cases harg : c.args with
              | nil => rw [harg] at hst; cases hst
              | cons c0 rest =>
                  rw [harg] at hst; injection hst with hce _; subst hce
                  have hstep : KAMStep c.toKAMState
                      { term := M.prog.nodeToKTerm body
                        env := c0.toClosure M.prog :: bindersToEnv M.prog v env
                        stack := rest.map (KClosure.toClosure M.prog) } := by
                    rw [hto, M.prog.nodeToKTerm_lam v x body hk, harg, List.map_cons]
                    exact KAMStep.grab _ _ _ _
                  refine Exists.intro _ (And.intro hstep ?_)
                  have hb := toClosure_grab_bisim M.prog x body v hk env c0 hhead.2.length_eq
                  dsimp only [KAMStateBisim, AnnotatedKAMState.toKAMState]
                  exact And.intro hb (listRel_closureBisim_refl rest)

/-- Pure-`lambda` multi-step bridge: any `GenIndPreStar (KMStep M)` reachability along deterministic
    `IsPureLam` execution induces `KAMStepStar` in `PNP.Krivine07MachineStateCore` preserving
    `readbackState` identically. -/
theorem kmPreStar_pure_to_kamStepStar {Gamma Q : Type} (M : KM Gamma Q) (hpure : M.prog.IsPureLam)
    (target : AnnotatedKAMState M.prog Q -> Prop) :
    forall c : AnnotatedKAMState M.prog Q, c.WellFormed ->
      GenIndPreStar (KMStep M) target c ->
      Exists (fun d : AnnotatedKAMState M.prog Q =>
        target d /\ d.WellFormed /\
        Exists (fun kam' : KAMState =>
          KAMStepStar c.toKAMState kam' /\ KAMStateBisim d.toKAMState kam' /\
          readbackState d.toKAMState = readbackState kam')) := by
  intro c hc hgen; induction hgen with
  | @base c0 ht =>
      refine Exists.intro c0 (And.intro ht (And.intro hc
        (Exists.intro c0.toKAMState (And.intro (KAMStepStar.refl _) ?_))))
      dsimp only [KAMStateBisim, AnnotatedKAMState.toKAMState]
      cases c0.head.toClosure M.prog
      exact And.intro (And.intro (closureBisim_refl _) (listRel_closureBisim_refl c0.args)) rfl
  | @step c0 U hst _ ih =>
      have hU : Exists (fun c1 : AnnotatedKAMState M.prog Q => U = [c1]) := by
        cases hhd : c0.head with
        | mk v env =>
            dsimp only [KMStep] at hst; rw [hhd] at hst; dsimp only at hst
            have hpv := hpure v
            cases hk : (M.prog.nodes v).kind with
            | const _ => rw [hk] at hpv; exact False.elim hpv
            | fix _ => rw [hk] at hpv; exact False.elim hpv
            | var x =>
                rw [hk] at hst
                match hst with | Exists.intro cl (And.intro _ hEq) => exact Exists.intro _ hEq
            | app fn arg => rw [hk] at hst; exact Exists.intro _ hst
            | lam x body =>
                rw [hk] at hst; cases harg : c0.args with
                | nil => rw [harg] at hst; exact False.elim hst
                | cons _ _ => rw [harg] at hst; exact Exists.intro _ hst
      match hU with
      | Exists.intro c1 hU1 =>
          have hmem1 : Membership.mem U c1 := by rw [hU1]; exact List.mem_cons_self ..
          have hwf1 : c1.WellFormed := kmStep_wellFormed M hc hst c1 hmem1
          have hst1 : KMStep M c0 [c1] := by rw [<- hU1]; exact hst
          match kmStep_pure_to_kamStep M hpure hc hst1 with
          | Exists.intro kam1 (And.intro hkstep hbis1) =>
              match ih c1 hmem1 hwf1 with
              | Exists.intro d (And.intro htd (And.intro hwfd
                  (Exists.intro kamD (And.intro hkstar (And.intro hbisD _))))) =>
                  have hlift : forall {a1 a2 b1 : KAMState},
                      KAMStateBisim a1 a2 -> KAMStepStar a1 b1 ->
                      Exists (fun b2 : KAMState => KAMStepStar a2 b2 /\ KAMStateBisim b1 b2) := by
                    intro a1 a2 b1 ha hst'; induction hst' generalizing a2 with
                    | refl _ => exact Exists.intro a2 (And.intro (KAMStepStar.refl _) ha)
                    | head hs _ ihs =>
                        match kamStep_bisim ha hs with
                        | Exists.intro a2' (And.intro hs2 ha') =>
                            match ihs ha' with
                            | Exists.intro b2 (And.intro hst2 hb2) =>
                                exact Exists.intro b2 (And.intro (.head hs2 hst2) hb2)
                  match hlift hbis1 hkstar with
                  | Exists.intro kamD' (And.intro hkstar' hbisD') =>
                      have hbis' := kamStateBisim_trans hbisD hbisD'
                      exact Exists.intro d (And.intro htd (And.intro hwfd
                        (Exists.intro kamD' (And.intro (.head hkstep hkstar')
                          (And.intro hbis' (kamStateBisim_readback hbis'))))))

/-! ## Section 3: Target Control States and Ordered Alphabet (`KCtrl`, `KSym`) -/

/-- Target control locations `KCtrl Q deltaLen maxRank` for the AOTPS encoding of `KM`:
    `.ctrl p` mirrors `Q`, `.wait tIdx i` mediates the two-step alternating `const` rule
    for transition index `tIdx` and child `i`, and `.acc` serves as a sink location when
    a constant has rank `0` or an empty child state list so `dst.length = 1` always holds. -/
inductive KCtrl (Q : Type) (deltaLen maxRank : Nat) : Type where
  -- Mirror of Krivine machine control state `p : Q`.
  | ctrl (p : Q) : KCtrl Q deltaLen maxRank
  -- Intermediate state after branching in `const1`, waiting to dispatch child `i`.
  | wait (tIdx : Fin deltaLen) (i : Fin maxRank) : KCtrl Q deltaLen maxRank
  -- Immediate acceptance sink for zero-rank constants or empty child sets `P_i = []`.
  | acc : KCtrl Q deltaLen maxRank
  deriving DecidableEq

/-- Ordered alphabet `KSym P` for the Krivine AOTPS encoding (`Section 4.3`):
    marked root subterms `.marked v`, unmarked environment skeletons `.unmarked u`,
    and typed empty-slot leaves `.bot ord`. -/
inductive KSym {Gamma : Type} (P : KProg Gamma) : Type where
  -- Root marker for configuration head subterm `v`.
  | marked (v : Fin P.numNodes) : KSym P
  -- Unmarked skeleton node `u` occurring in environment/argument closures.
  | unmarked (u : Fin P.numNodes) : KSym P
  -- Dummy leaf of positive order `ord.1 + 1` in unused free-variable slots.
  | bot (ord : Fin P.levelBound) : KSym P
  deriving DecidableEq

/-- Ordered signature `krivOrdSym P` for `KSym P`:
    - `rank (marked v) = P.numVars + (P.nodes v).ty.arity`, `ord (marked v) = P.levelBound`;
    - `rank (unmarked u) = P.numVars`, `ord (unmarked u) = max 1 (KTy.ord P.levelBound (P.nodes u).ty)`;
    - `rank (bot ord) = 0`, `ord (bot ord) = ord.1 + 1`. -/
def krivOrdSym {Gamma : Type} (P : KProg Gamma) : OrdSym (KSym P) where
  rank := fun s => match s with
    | .marked v => P.numVars + (P.nodes v).ty.arity
    | .unmarked _ => P.numVars
    | .bot _ => 0
  ord := fun s => match s with
    | .marked _ => P.levelBound
    | .unmarked u => Nat.max 1 (KTy.ord P.levelBound (P.nodes u).ty)
    | .bot o => o.1 + 1

/-- Every symbol in `krivOrdSym P` has order at most `P.levelBound`. -/
theorem krivOrdSym_le {Gamma : Type} (P : KProg Gamma) (a : KSym P) :
    (krivOrdSym P).ord a <= P.levelBound := by
  cases a with
  | marked _ => exact Nat.le_refl P.levelBound
  | unmarked u => exact Nat.max_le.mpr (And.intro P.level_pos (Nat.sub_le _ _))
  | bot o => exact Nat.succ_le_of_lt o.isLt

/-- Every symbol in `krivOrdSym P` has positive order `>= 1`. -/
theorem krivOrdSym_pos {Gamma : Type} (P : KProg Gamma) (a : KSym P) :
    1 <= (krivOrdSym P).ord a := by
  cases a with
  | marked _ => exact P.level_pos
  | unmarked _ => exact Nat.le_max_left 1 _
  | bot _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- When `(P.nodes u).ty.level < P.levelBound`, `(krivOrdSym P).ord (.unmarked u)` equals
    `KTy.ord P.levelBound (P.nodes u).ty`. -/
theorem krivOrdSym_unmarked_of_lt {Gamma : Type} (P : KProg Gamma) (u : Fin P.numNodes)
    (hlt : (P.nodes u).ty.level < P.levelBound) :
    (krivOrdSym P).ord (.unmarked u) = KTy.ord P.levelBound (P.nodes u).ty :=
  Nat.max_eq_right (Nat.sub_pos_of_lt hlt)

end PNP.ClementePSW15
