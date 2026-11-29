/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithmeticCollapseCore
import PNP.RelativizedBoundedArithmeticSeparations

/-!
# Relativized `PLS^α` (`RelPV1PLSInstance`) & Constructive `T¹₂(α) → PLS^α` Witnessing

This module establishes the relativized Buss–Krajíček witnessing theorem for `T¹₂(α)` (`RelProof
.t12` over `Σ₁ᵇ(α)` sequents), bridging relativized Gentzen–Buss bounded arithmetic in
`PNP.RelativizedBoundedArithmeticCore` to relativized Polynomial Local Search (`PLS^α`):

1. **Section 1 — Relativized `PLS^α` (`RelPV1PLSInstance`), Totality, & Compositional Algebra:**
   - Defines `RelPV1PLSInstance k` over oracle Cobham `RelPV1Func` programs (`solBound`,
     `costBound`, `init`, `cost`, `next`, `proj`), feasibility-clamped evaluation under any oracle
     `α : Nat → Nat`, choice-free local-optimum totality `relPls_has_local_opt`, and uniform
     polynomial query bounds `relPlsQueryPoly`.
   - Develops modular `PLS^α` combinators: `relPlsOfFunc`, `relPlsMap`, `relPlsPrecomp`,
     `relPlsBranch`, lexicographic sequential composition `relPlsSeqCompose` (for `Σ₁ᵇ(α)` cuts and
     binary rules), and `T + 1`-stage descending induction composition `relPlsIndCompose` (for
     linear `Σ₁ᵇ(α)-IND` and sharp universal introduction `allSharpR`).
2. **Section 2 — Constructive 25-Rule `T¹₂(α)` Sequent Witnessing (`t12Alpha_sequent_witnessing_relPLS`):**
   - Extracts a single `RelPV1PLSInstance (ctx + 1)` from any `T12AlphaProof ctx Γ Δ` over
     `Σ₁ᵇ(α)` sequents (`AllRelSigma1b Γ`, `AllRelSigma1b Δ`), yielding
     `t12Alpha_sigma1b_witnessing_relPLS` and `t12Alpha_general_sigma1b_witnessing_relPLS` for all
     closed `Σ₁ᵇ(α)` consequences (including disjunctive search principles such as `CPLS(α)`).

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- S. R. Buss and J. Krajíček, *An application of Boolean complexity to separation problems in
  bounded arithmetic*, Proc. London Math. Soc. 69(1), 1–21 (1994).
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
-/

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedT12PLSWitnessing

open PNP.PV1BoundedArithmetic hiding consEnv_succ
open PNP.BussS12Witnessing hiding evalTermPure
open PNP.BoundedArithmeticCollapseCore hiding predFunc evalPV1Pure_predFunc
open PNP.RelativizedBoundedArithmetic hiding AllSat AnySat

/-! ## Section 1: Relativized `PLS^α` (`RelPV1PLSInstance`), Totality, & Compositional Algebra -/

/-- Pure-lifted `padAppendNat` combinator `relPadAppendFn wm hi lo` over `RelPV1Func k`. -/
def relPadAppendFn {k : Nat} (wm hi lo : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel padAppendPV1Func) (relVec3 wm hi lo)

/-- Evaluation of `relPadAppendFn`. -/
@[simp] theorem evalRelPV1_relPadAppendFn (α : Oracle) {k : Nat} (wm hi lo : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relPadAppendFn wm hi lo) xs =
      padAppendNat (evalRelPV1 α wm xs) (evalRelPV1 α hi xs) (evalRelPV1 α lo xs) := by
  rw [relPadAppendFn, evalRelPV1_comp]
  have harg : (fun j => evalRelPV1 α (relVec3 wm hi lo j) xs) =
      vec3 (evalRelPV1 α wm xs) (evalRelPV1 α hi xs) (evalRelPV1 α lo xs) := funext fun j => by
    dsimp only [relVec3, vec3]; split_ifs <;> rfl
  rw [harg, evalRelPV1_liftPure, evalPV1Pure_padAppendPV1Func]; rfl

/-- Pure-lifted addition `relAddFn a b` over `RelPV1Func k`. -/
def relAddFn {k : Nat} (a b : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel addFunc) (relVec2 a b)

/-- Evaluation of `relAddFn`. -/
@[simp] theorem evalRelPV1_relAddFn (α : Oracle) {k : Nat} (a b : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relAddFn a b) xs = evalRelPV1 α a xs + evalRelPV1 α b xs := by
  rw [relAddFn, evalRelPV1_comp]
  have harg : (fun j => evalRelPV1 α (relVec2 a b j) xs) =
      vec2 (evalRelPV1 α a xs) (evalRelPV1 α b xs) := funext fun j => by
    dsimp only [relVec2, vec2]; split_ifs <;> rfl
  rw [harg, evalRelPV1_liftPure, evalPV1Pure_addFunc]; rfl

/-- Pure-lifted successor `relSuccFn a` over `RelPV1Func k`. -/
def relSuccFn {k : Nat} (a : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel succFunc) (fun _ => a)

/-- Evaluation of `relSuccFn`. -/
@[simp] theorem evalRelPV1_relSuccFn (α : Oracle) {k : Nat} (a : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relSuccFn a) xs = evalRelPV1 α a xs + 1 := by
  rw [relSuccFn, evalRelPV1_comp, evalRelPV1_liftPure, evalPV1Pure_succFunc]

/-- Pure-lifted predecessor `relPredFn a` over `RelPV1Func k`. -/
def relPredFn {k : Nat} (a : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel predFunc) (fun _ => a)

/-- Evaluation of `relPredFn`. -/
@[simp] theorem evalRelPV1_relPredFn (α : Oracle) {k : Nat} (a : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relPredFn a) xs = evalRelPV1 α a xs - 1 := by
  rw [relPredFn, evalRelPV1_comp, evalRelPV1_liftPure, evalPV1Pure_predFunc]

/-- Boolean equality test `relEqBFn a b` (`1` if `a = b`, else `0`). -/
def relEqBFn {k : Nat} (a b : RelPV1Func k) : RelPV1Func k :=
  .comp .eqB (relVec2 a b)

/-- Evaluation of `relEqBFn`. -/
@[simp] theorem evalRelPV1_relEqBFn (α : Oracle) {k : Nat} (a b : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relEqBFn a b) xs =
      if evalRelPV1 α a xs = evalRelPV1 α b xs then 1 else 0 := by
  simp only [relEqBFn, evalRelPV1_comp, evalRelPV1_eqB, relVec2, vec2_zero, vec2_one]
  rfl

/-- Boolean `≤` test `relLeBFn a b` (`1` if `a ≤ b`, else `0`). -/
def relLeBFn {k : Nat} (a b : RelPV1Func k) : RelPV1Func k :=
  .comp .leB (relVec2 a b)

/-- Evaluation of `relLeBFn`. -/
@[simp] theorem evalRelPV1_relLeBFn (α : Oracle) {k : Nat} (a b : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relLeBFn a b) xs =
      if evalRelPV1 α a xs ≤ evalRelPV1 α b xs then 1 else 0 := by
  simp only [relLeBFn, evalRelPV1_comp, evalRelPV1_leB, relVec2, vec2_zero, vec2_one]
  rfl

/-- Boolean strict `<` test `relLtBFn a b` (`1` if `a < b`, else `0`). -/
def relLtBFn {k : Nat} (a b : RelPV1Func k) : RelPV1Func k :=
  relLeBFn (relSuccFn a) b

/-- Evaluation of `relLtBFn`. -/
@[simp] theorem evalRelPV1_relLtBFn (α : Oracle) {k : Nat} (a b : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relLtBFn a b) xs =
      if evalRelPV1 α a xs < evalRelPV1 α b xs then 1 else 0 := by
  simp only [relLtBFn, evalRelPV1_relLeBFn, evalRelPV1_relSuccFn]
  by_cases h : evalRelPV1 α a xs < evalRelPV1 α b xs
  · have hle : evalRelPV1 α a xs + 1 ≤ evalRelPV1 α b xs := h
    simp [h, hle]
  · have hnle : ¬ (evalRelPV1 α a xs + 1 ≤ evalRelPV1 α b xs) := h
    simp [h, hnle]

/-- Uniform relativized Polynomial Local Search (`PLS^α`) instance in `k` parameters over oracle
Cobham `RelPV1Func` programs (`min`-clamped to `solBound` and `costBound` so every state and cost
is automatically feasible). -/
structure RelPV1PLSInstance (k : Nat) where
  -- Upper bound on candidate states `s ≤ solBound(α, xs)`.
  solBound : RelPV1Func k
  -- Upper bound on state costs `c ≤ costBound(α, xs)`.
  costBound : RelPV1Func k
  -- Raw starting state `init(α, xs)` (clamped to `solBound`).
  init : RelPV1Func k
  -- Raw cost function `cost(α, s, xs)` (clamped to `costBound`).
  cost : RelPV1Func (k + 1)
  -- Raw neighbor transition `next(α, s, xs)` (clamped to `solBound`).
  next : RelPV1Func (k + 1)
  -- Output projection `proj(α, s, xs)` extracted from any local optimum `s`.
  proj : RelPV1Func (k + 1)

/-- Feasibility-clamped initial state `min(init(α, xs), solBound(α, xs))`. -/
def RelPV1PLSInstance.evalInit {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) : Nat :=
  min (evalRelPV1 α P.init xs) (evalRelPV1 α P.solBound xs)

/-- Feasibility-clamped cost `min(cost(α, s, xs), costBound(α, xs))`. -/
def RelPV1PLSInstance.evalCost {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) : Nat :=
  min (evalRelPV1 α P.cost (consEnv s xs)) (evalRelPV1 α P.costBound xs)

/-- Feasibility-clamped neighbor `min(next(α, s, xs), solBound(α, xs))`. -/
def RelPV1PLSInstance.evalNext {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) : Nat :=
  min (evalRelPV1 α P.next (consEnv s xs)) (evalRelPV1 α P.solBound xs)

/-- Projected output witness `proj(α, s, xs)`. -/
def RelPV1PLSInstance.evalProj {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) : Nat :=
  evalRelPV1 α P.proj (consEnv s xs)

/-- Local optimality predicate (`minimization`): `s ≤ solBound(α, xs)` and `evalNext` does not
strictly decrease `evalCost`. -/
def RelPV1PLSInstance.IsLocalOpt {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) : Prop :=
  s ≤ evalRelPV1 α P.solBound xs ∧
  P.evalCost α xs s ≤ P.evalCost α xs (P.evalNext α xs s)

/-- Clamped `RelPV1Func` wrapper computing `P.evalInit`. -/
def RelPV1PLSInstance.initFn {k : Nat} (P : RelPV1PLSInstance k) : RelPV1Func k :=
  relMinFn P.init P.solBound

/-- Clamped `RelPV1Func` wrapper computing `P.evalCost`. -/
def RelPV1PLSInstance.costFn {k : Nat} (P : RelPV1PLSInstance k) : RelPV1Func (k + 1) :=
  relMinFn P.cost (.comp P.costBound (fun i => .proj i.succ))

/-- Clamped `RelPV1Func` wrapper computing `P.evalNext`. -/
def RelPV1PLSInstance.nextFn {k : Nat} (P : RelPV1PLSInstance k) : RelPV1Func (k + 1) :=
  relMinFn P.next (.comp P.solBound (fun i => .proj i.succ))

/-- Evaluation of `P.initFn`. -/
@[simp] theorem RelPV1PLSInstance.eval_initFn {k : Nat} (P : RelPV1PLSInstance k)
    (α : Oracle) (xs : Fin k → Nat) :
    evalRelPV1 α P.initFn xs = P.evalInit α xs := by
  simp only [RelPV1PLSInstance.initFn, RelPV1PLSInstance.evalInit, evalRelPV1_relMinFn]

/-- Evaluation of `P.costFn`. -/
@[simp] theorem RelPV1PLSInstance.eval_costFn {k : Nat} (P : RelPV1PLSInstance k)
    (α : Oracle) (xs : Fin k → Nat) (s : Nat) :
    evalRelPV1 α P.costFn (consEnv s xs) = P.evalCost α xs s := by
  simp only [RelPV1PLSInstance.costFn, RelPV1PLSInstance.evalCost, evalRelPV1_relMinFn,
    evalRelPV1_comp]
  rfl

/-- Evaluation of `P.nextFn`. -/
@[simp] theorem RelPV1PLSInstance.eval_nextFn {k : Nat} (P : RelPV1PLSInstance k)
    (α : Oracle) (xs : Fin k → Nat) (s : Nat) :
    evalRelPV1 α P.nextFn (consEnv s xs) = P.evalNext α xs s := by
  simp only [RelPV1PLSInstance.nextFn, RelPV1PLSInstance.evalNext, evalRelPV1_relMinFn,
    evalRelPV1_comp]
  rfl

/-- **Choice-Free Totality of Relativized `PLS^α` (`relPls_has_local_opt`):**
Every `RelPV1PLSInstance` possesses a local optimum under every oracle `α` and input tuple `xs`
(`100%` choice-free `[propext, Quot.sound]` via well-founded descent on `evalCost`). -/
theorem relPls_has_local_opt {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) : ∃ s : Nat, P.IsLocalOpt α xs s := by
  suffices h : ∀ (c s : Nat), s ≤ evalRelPV1 α P.solBound xs → P.evalCost α xs s = c →
      ∃ s' : Nat, P.IsLocalOpt α xs s' from
    h (P.evalCost α xs (P.evalInit α xs)) (P.evalInit α xs) (Nat.min_le_right _ _) rfl
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      intro s hs hcost
      by_cases hopt : P.evalCost α xs s ≤ P.evalCost α xs (P.evalNext α xs s)
      · exact ⟨s, hs, hopt⟩
      · exact ih (P.evalCost α xs (P.evalNext α xs s)) (by omega)
          (P.evalNext α xs s) (Nat.min_le_right _ _) rfl

/-- Lift any `RelPV1Func k` directly to a 0-step `RelPV1PLSInstance k`. -/
def relPlsOfFunc {k : Nat} (f : RelPV1Func k) : RelPV1PLSInstance k where
  solBound := .zero k
  costBound := .zero k
  init := .zero k
  cost := .zero (k + 1)
  next := .zero (k + 1)
  proj := .comp f (fun i => .proj i.succ)

/-- Projection of `relPlsOfFunc f` ignores state `s` and returns `evalRelPV1 α f xs`. -/
@[simp] theorem eval_relPlsOfFunc_proj {k : Nat} (f : RelPV1Func k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) :
    (relPlsOfFunc f).evalProj α xs s = evalRelPV1 α f xs := by
  simp only [RelPV1PLSInstance.evalProj, relPlsOfFunc, evalRelPV1_comp]
  rfl

/-- Post-compose the output projection of `P : RelPV1PLSInstance k` with `g(y, xs)`. -/
def relPlsMap {k : Nat} (g : RelPV1Func (k + 1)) (P : RelPV1PLSInstance k) :
    RelPV1PLSInstance k where
  solBound := P.solBound
  costBound := P.costBound
  init := P.init
  cost := P.cost
  next := P.next
  proj := .comp g (Fin.cases P.proj (fun i => .proj i.succ))

/-- Specification of `relPlsMap g P`. -/
theorem relPlsMap_spec {k : Nat} (g : RelPV1Func (k + 1)) (P : RelPV1PLSInstance k)
    (α : Oracle) (xs : Fin k → Nat) (s : Nat) :
    ((relPlsMap g P).IsLocalOpt α xs s ↔ P.IsLocalOpt α xs s) ∧
    (relPlsMap g P).evalProj α xs s = evalRelPV1 α g (consEnv (P.evalProj α xs s) xs) := by
  refine ⟨Iff.rfl, ?_⟩
  simp only [RelPV1PLSInstance.evalProj, relPlsMap, evalRelPV1_comp_cons_succ]

/-- Pre-compose all components of `P : RelPV1PLSInstance m` with argument tuple `args`. -/
def relPlsPrecomp {k m : Nat} (args : Fin m → RelPV1Func k) (P : RelPV1PLSInstance m) :
    RelPV1PLSInstance k where
  solBound := .comp P.solBound args
  costBound := .comp P.costBound args
  init := .comp P.init args
  cost := .comp P.cost (Fin.cases (.proj 0) (fun j => .comp (args j) (fun i => .proj i.succ)))
  next := .comp P.next (Fin.cases (.proj 0) (fun j => .comp (args j) (fun i => .proj i.succ)))
  proj := .comp P.proj (Fin.cases (.proj 0) (fun j => .comp (args j) (fun i => .proj i.succ)))

/-- Specification of `relPlsPrecomp args P`. -/
theorem relPlsPrecomp_spec {k m : Nat} (args : Fin m → RelPV1Func k) (P : RelPV1PLSInstance m)
    (α : Oracle) (xs : Fin k → Nat) (s : Nat) :
    let ys := fun j => evalRelPV1 α (args j) xs
    ((relPlsPrecomp args P).IsLocalOpt α xs s ↔ P.IsLocalOpt α ys s) ∧
    (relPlsPrecomp args P).evalProj α xs s = P.evalProj α ys s := by
  intro ys
  have harg : ∀ t : Nat, (fun j => evalRelPV1 α
      (Fin.cases (.proj 0) (fun q => .comp (args q) (fun i => .proj i.succ)) j) (consEnv t xs)) =
      consEnv t ys := by
    intro t; funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => simp only [Fin.cases_succ, consEnv_succ, evalRelPV1_comp]; rfl
  have hc : ∀ t, (relPlsPrecomp args P).evalCost α xs t = P.evalCost α ys t := fun t => by
    simp only [RelPV1PLSInstance.evalCost, relPlsPrecomp, evalRelPV1_comp, harg t]; rfl
  have hn : (relPlsPrecomp args P).evalNext α xs s = P.evalNext α ys s := by
    simp only [RelPV1PLSInstance.evalNext, relPlsPrecomp, evalRelPV1_comp, harg s]; rfl
  refine ⟨?_, ?_⟩
  · dsimp only [RelPV1PLSInstance.IsLocalOpt]
    rw [hc, hc, hn, show evalRelPV1 α (relPlsPrecomp args P).solBound xs =
      evalRelPV1 α P.solBound ys from evalRelPV1_comp α P.solBound args xs]
  · simp only [RelPV1PLSInstance.evalProj, relPlsPrecomp, evalRelPV1_comp, harg s]

/-- Conditional branch between two `RelPV1PLSInstance k` problems on guard `cnd`. -/
def relPlsBranch {k : Nat} (cnd : RelPV1Func k) (P₁ P₂ : RelPV1PLSInstance k) :
    RelPV1PLSInstance k where
  solBound := relIteFn cnd P₁.solBound P₂.solBound
  costBound := relIteFn cnd P₁.costBound P₂.costBound
  init := relIteFn cnd P₁.init P₂.init
  cost := relIteFn (.comp cnd (fun i => .proj i.succ)) P₁.cost P₂.cost
  next := relIteFn (.comp cnd (fun i => .proj i.succ)) P₁.next P₂.next
  proj := relIteFn (.comp cnd (fun i => .proj i.succ)) P₁.proj P₂.proj

/-- Specification of `relPlsBranch cnd P₁ P₂` in both `cnd ≠ 0` and `cnd = 0` cases. -/
theorem relPlsBranch_spec {k : Nat} (cnd : RelPV1Func k) (P₁ P₂ : RelPV1PLSInstance k)
    (α : Oracle) (xs : Fin k → Nat) (s : Nat) :
    (evalRelPV1 α cnd xs ≠ 0 →
      ((relPlsBranch cnd P₁ P₂).IsLocalOpt α xs s ↔ P₁.IsLocalOpt α xs s) ∧
      (relPlsBranch cnd P₁ P₂).evalProj α xs s = P₁.evalProj α xs s) ∧
    (evalRelPV1 α cnd xs = 0 →
      ((relPlsBranch cnd P₁ P₂).IsLocalOpt α xs s ↔ P₂.IsLocalOpt α xs s) ∧
      (relPlsBranch cnd P₁ P₂).evalProj α xs s = P₂.evalProj α xs s) := by
  have hcs : ∀ t, evalRelPV1 α (.comp cnd (fun i => .proj i.succ)) (consEnv t xs) =
      evalRelPV1 α cnd xs := fun _ => by rw [evalRelPV1_comp]; rfl
  constructor
  · intro hne
    have hc : ∀ t, (relPlsBranch cnd P₁ P₂).evalCost α xs t = P₁.evalCost α xs t := fun t => by
      simp only [RelPV1PLSInstance.evalCost, relPlsBranch, evalRelPV1_relIteFn, hcs, hne, ite_false]
    have hn : (relPlsBranch cnd P₁ P₂).evalNext α xs s = P₁.evalNext α xs s := by
      simp only [RelPV1PLSInstance.evalNext, relPlsBranch, evalRelPV1_relIteFn, hcs, hne, ite_false]
    refine ⟨?_, ?_⟩
    · dsimp only [RelPV1PLSInstance.IsLocalOpt]
      rw [hc, hc, hn]
      simp only [relPlsBranch, evalRelPV1_relIteFn, hne, ite_false]
    · simp only [RelPV1PLSInstance.evalProj, relPlsBranch, evalRelPV1_relIteFn, hcs, hne, ite_false]
  · intro h0
    have hc : ∀ t, (relPlsBranch cnd P₁ P₂).evalCost α xs t = P₂.evalCost α xs t := fun t => by
      simp only [RelPV1PLSInstance.evalCost, relPlsBranch, evalRelPV1_relIteFn, hcs, h0, ite_true]
    have hn : (relPlsBranch cnd P₁ P₂).evalNext α xs s = P₂.evalNext α xs s := by
      simp only [RelPV1PLSInstance.evalNext, relPlsBranch, evalRelPV1_relIteFn, hcs, h0, ite_true]
    refine ⟨?_, ?_⟩
    · dsimp only [RelPV1PLSInstance.IsLocalOpt]
      rw [hc, hc, hn]
      simp only [relPlsBranch, evalRelPV1_relIteFn, h0, ite_true]
    · simp only [RelPV1PLSInstance.evalProj, relPlsBranch, evalRelPV1_relIteFn, hcs, h0, ite_true]

private theorem padAppendNat_lt_hi {wm a₁ b₁ a₂ b₂ : Nat}
    (ha : a₁ < a₂) (hb1 : bitLen b₁ ≤ bitLen wm) (hb2 : bitLen b₂ ≤ bitLen wm) :
    padAppendNat wm a₁ b₁ < padAppendNat wm a₂ b₂ := by
  unfold padAppendNat; dsimp only
  have h1 : b₁ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb1
  have h2 : b₂ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hmul : (a₁ + 1) * 2 ^ bitLen wm ≤ a₂ * 2 ^ bitLen wm := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private theorem padAppendNat_lt_lo {wm a b₁ b₂ : Nat}
    (hb : b₁ < b₂) (hb2 : bitLen b₂ ≤ bitLen wm) :
    padAppendNat wm a b₁ < padAppendNat wm a b₂ := by
  unfold padAppendNat; dsimp only
  have h1 : b₁ < 2 ^ bitLen wm := Nat.lt_trans hb (bitLen_le_iff_lt_two_pow.mp hb2)
  have h2 : b₂ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega

private theorem padAppendNat_le_mono {wm a₁ b₁ a₂ b₂ : Nat}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hb2 : bitLen b₂ ≤ bitLen wm) :
    padAppendNat wm a₁ b₁ ≤ padAppendNat wm a₂ b₂ := by
  unfold padAppendNat; dsimp only
  have h1 : b₁ < 2 ^ bitLen wm := Nat.lt_of_le_of_lt hb (bitLen_le_iff_lt_two_pow.mp hb2)
  have h2 : b₂ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hmul := Nat.mul_le_mul_right (2 ^ bitLen wm) ha; omega

private theorem relPV1_bitLen_cons_poly (α : Oracle) {k : Nat} (f : RelPV1Func (k + 1))
    (py : PolyBound) (y : Nat) (xs : Fin k → Nat) (hy : bitLen y ≤ py.eval (maxBitLen xs)) :
    bitLen (evalRelPV1 α f (consEnv y xs)) ≤
      ((relLenPoly f).comp (py.max PolyBound.id)).eval (maxBitLen xs) := by
  have hmb : maxBitLen (consEnv y xs) ≤ (py.max PolyBound.id).eval (maxBitLen xs) := by
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hy (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
        (PolyBound.le_eval_max_right _ _ _)⟩
  exact Nat.le_trans (relPV1_poly_bitLen α f (consEnv y xs))
    (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))

private theorem pairNat_bitLen_poly {a b : Nat} {pa pb : PolyBound} {m : Nat}
    (ha : bitLen a ≤ pa.eval m) (hb : bitLen b ≤ pb.eval m) :
    bitLen (pairNat a b) ≤ (((pa.max pb).add (pa.max pb)).add (PolyBound.const 1)).eval m := by
  rw [bitLen_pairNat_eq_max]
  have hm1 := PolyBound.le_eval_max_left pa pb m
  have hm2 := PolyBound.le_eval_max_right pa pb m
  have hmx : max (bitLen a) (bitLen b) ≤ (pa.max pb).eval m :=
    Nat.max_le.mpr ⟨Nat.le_trans ha hm1, Nat.le_trans hb hm2⟩
  have ha1 := PolyBound.le_eval_add (pa.max pb) (pa.max pb) m
  have ha2 := PolyBound.le_eval_add ((pa.max pb).add (pa.max pb)) (PolyBound.const 1) m
  simp only [PolyBound.eval_const] at ha2; omega

/-- Helper: unpack clamped `s₁ = min(fst(s), P₁.solBound(xs))` in `(s, xs)`. -/
private def seqS1Fn {k : Nat} (P₁ : RelPV1PLSInstance k) : RelPV1Func (k + 1) :=
  relMinFn (relFstFn (.proj 0)) (.comp P₁.solBound (fun i => .proj i.succ))

@[simp] private theorem eval_seqS1Fn {k : Nat} (P₁ : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) :
    evalRelPV1 α (seqS1Fn P₁) (consEnv s xs) = min (fstNat s) (evalRelPV1 α P₁.solBound xs) := by
  simp only [seqS1Fn, evalRelPV1_relMinFn, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero,
    evalRelPV1_comp]
  rfl

/-- Helper: evaluate `y₁ = P₁.proj(s₁, xs)` in `(s, xs)`. -/
private def seqY1Fn {k : Nat} (P₁ : RelPV1PLSInstance k) : RelPV1Func (k + 1) :=
  .comp P₁.proj (Fin.cases (seqS1Fn P₁) (fun i => .proj i.succ))

@[simp] private theorem eval_seqY1Fn {k : Nat} (P₁ : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) (s : Nat) :
    evalRelPV1 α (seqY1Fn P₁) (consEnv s xs) =
      P₁.evalProj α xs (min (fstNat s) (evalRelPV1 α P₁.solBound xs)) := by
  simp only [seqY1Fn, evalRelPV1_comp_cons_succ, eval_seqS1Fn, RelPV1PLSInstance.evalProj]

/-- Helper: unpack clamped `s₂ = min(snd(s), P₂.solBound(y₁, xs))` in `(s, xs)`. -/
private def seqS2Fn {k : Nat} (P₁ : RelPV1PLSInstance k) (P₂ : RelPV1PLSInstance (k + 1)) :
    RelPV1Func (k + 1) :=
  relMinFn (relSndFn (.proj 0))
    (.comp P₂.solBound (Fin.cases (seqY1Fn P₁) (fun i => .proj i.succ)))

@[simp] private theorem eval_seqS2Fn {k : Nat} (P₁ : RelPV1PLSInstance k)
    (P₂ : RelPV1PLSInstance (k + 1)) (α : Oracle) (xs : Fin k → Nat) (s : Nat) :
    evalRelPV1 α (seqS2Fn P₁ P₂) (consEnv s xs) =
      min (sndNat s)
        (evalRelPV1 α P₂.solBound
          (consEnv (P₁.evalProj α xs (min (fstNat s) (evalRelPV1 α P₁.solBound xs))) xs)) := by
  simp only [seqS2Fn, evalRelPV1_relMinFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
    evalRelPV1_comp_cons_succ, eval_seqY1Fn]

/-- Lexicographic sequential composition `relPlsSeqCompose P₁ P₂`: feeds `y = P₁.evalProj s₁` into
`P₂` so every local optimum yields simultaneous local optima `s₁` of `P₁` and `s₂` of `P₂` at `y`,
projecting to `pairNat y (P₂.evalProj (consEnv y xs) s₂)`. -/
def relPlsSeqCompose {k : Nat} (P₁ : RelPV1PLSInstance k) (P₂ : RelPV1PLSInstance (k + 1)) :
    RelPV1PLSInstance k :=
  let pS1 := relLenPoly P₁.solBound
  let pY := (relLenPoly P₁.proj).comp (pS1.max PolyBound.id)
  let pS2 := (relLenPoly P₂.solBound).comp (pY.max PolyBound.id)
  let pC2 := (relLenPoly P₂.costBound).comp (pY.max PolyBound.id)
  let pSol := ((pS1.max pS2).add (pS1.max pS2)).add (PolyBound.const 1)
  let c2Max := relPolyBoundFn k pC2
  let c2Max1 : RelPV1Func (k + 1) := .comp c2Max (fun i => .proj i.succ)
  let st1 := seqS1Fn P₁
  let y1 := seqY1Fn P₁
  let st2 := seqS2Fn P₁ P₂
  let c1 := .comp P₁.costFn (Fin.cases st1 (fun i => .proj i.succ))
  let c2 := .comp P₂.costFn (Fin.cases st2 (Fin.cases y1 (fun i => .proj i.succ)))
  let n1 := .comp P₁.nextFn (Fin.cases st1 (fun i => .proj i.succ))
  let cn1 := .comp P₁.costFn (Fin.cases n1 (fun i => .proj i.succ))
  let n2 := .comp P₂.nextFn (Fin.cases st2 (Fin.cases y1 (fun i => .proj i.succ)))
  let y1N := .comp P₁.proj (Fin.cases n1 (fun i => .proj i.succ))
  let init2N := .comp P₂.initFn (Fin.cases y1N (fun i => .proj i.succ))
  { solBound := relPolyBoundFn k pSol
    costBound := relPadAppendFn c2Max P₁.costBound c2Max
    init := .zero k
    cost := relPadAppendFn c2Max1 c1 c2
    next := relIteFn (relLtBFn cn1 c1) (relPairFn n1 init2N) (relPairFn st1 n2)
    proj := relPairFn y1 (.comp P₂.proj (Fin.cases st2 (Fin.cases y1 (fun i => .proj i.succ)))) }

/-- Exact specification of `relPlsSeqCompose P₁ P₂`. -/
theorem relPlsSeqCompose_spec {k : Nat} (P₁ : RelPV1PLSInstance k)
    (P₂ : RelPV1PLSInstance (k + 1)) (α : Oracle) (xs : Fin k → Nat) (s : Nat)
    (hopt : (relPlsSeqCompose P₁ P₂).IsLocalOpt α xs s) :
    ∃ s₁ s₂ : Nat,
      P₁.IsLocalOpt α xs s₁ ∧
      P₂.IsLocalOpt α (consEnv (P₁.evalProj α xs s₁) xs) s₂ ∧
      (relPlsSeqCompose P₁ P₂).evalProj α xs s =
        pairNat (P₁.evalProj α xs s₁) (P₂.evalProj α (consEnv (P₁.evalProj α xs s₁) xs) s₂) := by
  let pS1 := relLenPoly P₁.solBound
  let pY := (relLenPoly P₁.proj).comp (pS1.max PolyBound.id)
  let pS2 := (relLenPoly P₂.solBound).comp (pY.max PolyBound.id)
  let pC2 := (relLenPoly P₂.costBound).comp (pY.max PolyBound.id)
  let pSol := ((pS1.max pS2).add (pS1.max pS2)).add (PolyBound.const 1)
  let c2MaxV := evalRelPV1 α (relPolyBoundFn k pC2) xs
  have hfit_c2 : ∀ t₁ t₂ : Nat, t₁ ≤ evalRelPV1 α P₁.solBound xs →
      P₂.evalCost α (consEnv (P₁.evalProj α xs t₁) xs) t₂ ≤ c2MaxV ∧
      bitLen (P₂.evalCost α (consEnv (P₁.evalProj α xs t₁) xs) t₂) ≤ bitLen c2MaxV := by
    intro t₁ t₂ ht1
    have ht1_bl : bitLen t₁ ≤ pS1.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono ht1) (relPV1_poly_bitLen α P₁.solBound xs)
    have hy_bl : bitLen (P₁.evalProj α xs t₁) ≤ pY.eval (maxBitLen xs) :=
      relPV1_bitLen_cons_poly α P₁.proj pS1 t₁ xs ht1_bl
    have hcb_bl : bitLen (P₂.evalCost α (consEnv (P₁.evalProj α xs t₁) xs) t₂) ≤
        pC2.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
        (relPV1_bitLen_cons_poly α P₂.costBound pY _ xs hy_bl)
    have hle := le_evalRelPV1_polyBoundFn_of_bitLen α pC2 hcb_bl
    exact ⟨hle, bitLen_mono hle⟩
  have hfit_pair : ∀ t₁ t₂ : Nat, t₁ ≤ evalRelPV1 α P₁.solBound xs →
      t₂ ≤ evalRelPV1 α P₂.solBound (consEnv (P₁.evalProj α xs t₁) xs) →
      pairNat t₁ t₂ ≤ evalRelPV1 α (relPolyBoundFn k pSol) xs := by
    intro t₁ t₂ ht1 ht2
    have ht1_bl : bitLen t₁ ≤ pS1.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono ht1) (relPV1_poly_bitLen α P₁.solBound xs)
    have hy_bl : bitLen (P₁.evalProj α xs t₁) ≤ pY.eval (maxBitLen xs) :=
      relPV1_bitLen_cons_poly α P₁.proj pS1 t₁ xs ht1_bl
    have ht2_bl : bitLen t₂ ≤ pS2.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono ht2) (relPV1_bitLen_cons_poly α P₂.solBound pY _ xs hy_bl)
    exact le_evalRelPV1_polyBoundFn_of_bitLen α pSol (pairNat_bitLen_poly ht1_bl ht2_bl)
  have harg2 : ∀ (f : RelPV1Func (k + 2)) (g0 g1 : RelPV1Func (k + 1)) (u : Nat),
      evalRelPV1 α (.comp f (Fin.cases g0 (Fin.cases g1 (fun i => .proj i.succ)))) (consEnv u xs) =
        evalRelPV1 α f (consEnv (evalRelPV1 α g0 (consEnv u xs))
          (consEnv (evalRelPV1 α g1 (consEnv u xs)) xs)) := by
    intro f g0 g1 u; rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases <;> rfl
  have hcost_at : ∀ u : Nat,
      let u1 := min (fstNat u) (evalRelPV1 α P₁.solBound xs)
      let uy := P₁.evalProj α xs u1
      let u2 := min (sndNat u) (evalRelPV1 α P₂.solBound (consEnv uy xs))
      (relPlsSeqCompose P₁ P₂).evalCost α xs u =
        padAppendNat c2MaxV (P₁.evalCost α xs u1) (P₂.evalCost α (consEnv uy xs) u2) := by
    intro u
    set u1 := min (fstNat u) (evalRelPV1 α P₁.solBound xs)
    set uy := P₁.evalProj α xs u1
    set u2 := min (sndNat u) (evalRelPV1 α P₂.solBound (consEnv uy xs))
    have hc2_fit := hfit_c2 u1 u2 (Nat.min_le_right _ _)
    have hcb : padAppendNat c2MaxV (P₁.evalCost α xs u1) (P₂.evalCost α (consEnv uy xs) u2) ≤
        padAppendNat c2MaxV (evalRelPV1 α P₁.costBound xs) c2MaxV :=
      padAppendNat_le_mono (Nat.min_le_right _ _) hc2_fit.1 (Nat.le_refl _)
    simp only [RelPV1PLSInstance.evalCost, relPlsSeqCompose, evalRelPV1_relPadAppendFn,
      evalRelPV1_comp_cons_succ, harg2, eval_seqS1Fn, eval_seqY1Fn, eval_seqS2Fn,
      RelPV1PLSInstance.eval_costFn]
    have hc2m : evalRelPV1 α (.comp (relPolyBoundFn k pC2) (fun i => .proj i.succ))
        (consEnv u xs) = c2MaxV := by rw [evalRelPV1_comp]; rfl
    rw [hc2m]
    exact Nat.min_eq_left hcb
  set s₁ := min (fstNat s) (evalRelPV1 α P₁.solBound xs)
  set y := P₁.evalProj α xs s₁
  set s₂ := min (sndNat s) (evalRelPV1 α P₂.solBound (consEnv y xs))
  have hs1_le : s₁ ≤ evalRelPV1 α P₁.solBound xs := Nat.min_le_right _ _
  have hs2_le : s₂ ≤ evalRelPV1 α P₂.solBound (consEnv y xs) := Nat.min_le_right _ _
  have hnext_raw : evalRelPV1 α (relPlsSeqCompose P₁ P₂).next (consEnv s xs) =
      if P₁.evalCost α xs (P₁.evalNext α xs s₁) < P₁.evalCost α xs s₁ then
        let n1 := P₁.evalNext α xs s₁
        pairNat n1 (P₂.evalInit α (consEnv (P₁.evalProj α xs n1) xs))
      else pairNat s₁ (P₂.evalNext α (consEnv y xs) s₂) := by
    simp only [relPlsSeqCompose, evalRelPV1_relIteFn, evalRelPV1_relLtBFn, evalRelPV1_relPairFn,
      evalRelPV1_comp_cons_succ, harg2, eval_seqS1Fn, eval_seqY1Fn, eval_seqS2Fn,
      RelPV1PLSInstance.eval_costFn, RelPV1PLSInstance.eval_nextFn, RelPV1PLSInstance.eval_initFn,
      evalRelPV1_proj, consEnv_zero]
    dsimp only [s₁, y, s₂, RelPV1PLSInstance.evalProj]
    by_cases hlt : P₁.evalCost α xs (P₁.evalNext α xs (min (fstNat s) (evalRelPV1 α P₁.solBound xs))) <
        P₁.evalCost α xs (min (fstNat s) (evalRelPV1 α P₁.solBound xs)) <;>
      simp [hlt]
  have hopt1 : P₁.evalCost α xs s₁ ≤ P₁.evalCost α xs (P₁.evalNext α xs s₁) := by
    by_contra hlt
    have hlt' : P₁.evalCost α xs (P₁.evalNext α xs s₁) < P₁.evalCost α xs s₁ := by omega
    set n1 := P₁.evalNext α xs s₁
    set i2 := P₂.evalInit α (consEnv (P₁.evalProj α xs n1) xs)
    have hn_le : pairNat n1 i2 ≤ evalRelPV1 α (relPlsSeqCompose P₁ P₂).solBound xs :=
      hfit_pair n1 i2 (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hevalNext : (relPlsSeqCompose P₁ P₂).evalNext α xs s = pairNat n1 i2 := by
      dsimp only [RelPV1PLSInstance.evalNext]
      rw [hnext_raw]; simp only [hlt', ite_true]
      exact Nat.min_eq_left hn_le
    have hle_opt := hopt.2
    rw [hevalNext, hcost_at s, hcost_at (pairNat n1 i2)] at hle_opt
    have hm1 : min n1 (evalRelPV1 α P₁.solBound xs) = n1 := Nat.min_eq_left (Nat.min_le_right _ _)
    have hm2 : min i2 (evalRelPV1 α P₂.solBound (consEnv (P₁.evalProj α xs n1) xs)) = i2 :=
      Nat.min_eq_left (Nat.min_le_right _ _)
    have hs1_def : min (fstNat s) (evalRelPV1 α P₁.solBound xs) = s₁ := rfl
    have hs2_def : min (sndNat s) (evalRelPV1 α P₂.solBound (consEnv y xs)) = s₂ := rfl
    rw [fstNat_pairNat, sndNat_pairNat, hm1, hm2, hs1_def, hs2_def] at hle_opt
    exact Nat.not_lt.mpr hle_opt
      (padAppendNat_lt_hi hlt' (hfit_c2 n1 i2 (Nat.min_le_right _ _)).2 (hfit_c2 s₁ s₂ hs1_le).2)
  have hopt2 : P₂.evalCost α (consEnv y xs) s₂ ≤
      P₂.evalCost α (consEnv y xs) (P₂.evalNext α (consEnv y xs) s₂) := by
    by_contra hlt
    have hlt' : P₂.evalCost α (consEnv y xs) (P₂.evalNext α (consEnv y xs) s₂) <
        P₂.evalCost α (consEnv y xs) s₂ := by omega
    have hnot1 : ¬ (P₁.evalCost α xs (P₁.evalNext α xs s₁) < P₁.evalCost α xs s₁) := by omega
    set n2 := P₂.evalNext α (consEnv y xs) s₂
    have hn_le : pairNat s₁ n2 ≤ evalRelPV1 α (relPlsSeqCompose P₁ P₂).solBound xs :=
      hfit_pair s₁ n2 hs1_le (Nat.min_le_right _ _)
    have hevalNext : (relPlsSeqCompose P₁ P₂).evalNext α xs s = pairNat s₁ n2 := by
      dsimp only [RelPV1PLSInstance.evalNext]
      rw [hnext_raw]; simp only [hnot1, ite_false]
      exact Nat.min_eq_left hn_le
    have hle_opt := hopt.2
    rw [hevalNext, hcost_at s, hcost_at (pairNat s₁ n2)] at hle_opt
    have hm1 : min s₁ (evalRelPV1 α P₁.solBound xs) = s₁ := Nat.min_eq_left hs1_le
    have hm2 : min n2 (evalRelPV1 α P₂.solBound (consEnv y xs)) = n2 :=
      Nat.min_eq_left (Nat.min_le_right _ _)
    have hs1_def : min (fstNat s) (evalRelPV1 α P₁.solBound xs) = s₁ := rfl
    have hs2_def : min (sndNat s) (evalRelPV1 α P₂.solBound (consEnv y xs)) = s₂ := rfl
    rw [fstNat_pairNat, sndNat_pairNat, hm1, hm2, hs1_def, hs2_def] at hle_opt
    exact Nat.not_lt.mpr hle_opt
      (padAppendNat_lt_lo (a := P₁.evalCost α xs s₁) hlt' (hfit_c2 s₁ s₂ hs1_le).2)
  refine ⟨s₁, s₂, ⟨hs1_le, hopt1⟩, ⟨hs2_le, hopt2⟩, ?_⟩
  simp only [RelPV1PLSInstance.evalProj, relPlsSeqCompose, evalRelPV1_relPairFn, harg2,
    eval_seqY1Fn, eval_seqS2Fn, s₁, y, s₂]

/-! ### `T + 1`-Stage Linear `Σ₁ᵇ(α)-IND` Composition (`relPlsIndCompose`) -/

/-- Trim a paired `(φ(k), Δ)` witness tuple `(out, k, wΓ, ρ)` (`ctx + 3` vars). -/
private def indTrimPairFn {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) : RelPV1Func (ctx + 3) :=
  relPairFn
    (.comp (relTrimWitnessFn φ)
      (Fin.cases (relFstFn (.proj 0)) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))))
    (.comp (relTrimAnyFn Δ)
      (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ.succ.succ)))

private theorem eval_indTrimPairFn (α : Oracle) {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) (out k wΓ : Nat) (ρ : Fin ctx → Nat) :
    evalRelPV1 α (indTrimPairFn φ Δ) (consEnv out (consEnv k (consEnv wΓ ρ))) =
      pairNat (evalRelPV1 α (relTrimWitnessFn φ) (consEnv (fstNat out) (consEnv k ρ)))
        (evalRelPV1 α (relTrimAnyFn Δ) (consEnv (sndNat out) ρ)) := by
  simp only [indTrimPairFn, evalRelPV1_relPairFn, evalRelPV1_comp]
  congr 1
  · congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relFstFn, consEnv_zero]
    | succ q => cases q using Fin.cases <;> rfl
  · congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relSndFn, consEnv_zero]
    | succ q => rfl

/-- Done test in `(s, wΓ, ρ)` (`ctx + 2` vars) for `relPlsIndCompose`. -/
private def indDoneFn {ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) : RelPV1Func (ctx + 2) :=
  let kV : RelPV1Func (ctx + 2) := relFstFn (relFstFn (.proj 0))
  let remV : RelPV1Func (ctx + 2) := relSndFn (relFstFn (.proj 0))
  let wkV : RelPV1Func (ctx + 2) := relFstFn (relSndFn (.proj 0))
  let tFn2 : RelPV1Func (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let hasΔ := .comp (relCheckAnyFn Δ) (Fin.cases (relSndFn wkV) (fun i => .proj i.succ.succ))
  let hasΦ := .comp (relWitnessCheckFn φ)
    (Fin.cases (relFstFn wkV) (Fin.cases kV (fun i => .proj i.succ.succ)))
  let sumEqT := relEqBFn (relAddFn kV remV) tFn2
  let remZero := relEqBFn remV (.zero (ctx + 2))
  relOrBoolFn hasΔ (relAndBoolFn sumEqT (relAndBoolFn remZero hasΦ))

/-- Mid-stage test in `(s, wΓ, ρ)` (`ctx + 2` vars) for `relPlsIndCompose`. -/
private def indMidFn {ctx : Nat} (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (wkBd : RelPV1Func (ctx + 1)) : RelPV1Func (ctx + 2) :=
  let kV : RelPV1Func (ctx + 2) := relFstFn (relFstFn (.proj 0))
  let remV : RelPV1Func (ctx + 2) := relSndFn (relFstFn (.proj 0))
  let wkV : RelPV1Func (ctx + 2) := relFstFn (relSndFn (.proj 0))
  let tFn2 : RelPV1Func (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let wkBd1 : RelPV1Func (ctx + 2) := .comp wkBd (fun i => .proj i.succ)
  let hasΦ := .comp (relWitnessCheckFn φ)
    (Fin.cases (relFstFn wkV) (Fin.cases kV (fun i => .proj i.succ.succ)))
  let sumEqT := relEqBFn (relAddFn kV remV) tFn2
  let remZero := relEqBFn remV (.zero (ctx + 2))
  let wkOk := relLeBFn wkV wkBd1
  relAndBoolFn sumEqT (relAndBoolFn (relNotBoolFn remZero) (relAndBoolFn wkOk hasΦ))

private theorem eval_indDoneFn (α : Oracle) {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) (hφ : IsRelSigma1b φ = true)
    (hΔ : AllRelSigma1b Δ) (s wΓ : Nat) (ρ : Fin ctx → Nat) :
    let k := fstNat (fstNat s)
    let rem := sndNat (fstNat s)
    let wk := fstNat (sndNat s)
    (evalRelPV1 α (indDoneFn φ Δ t) (consEnv s (consEnv wΓ ρ)) ≠ 0) ↔
      (RelWitnessAny α ρ Δ (sndNat wk) ∨
        (k + rem = evalRelTerm α ρ t ∧ rem = 0 ∧ RelWitnessSat α (consEnv k ρ) φ (fstNat wk))) := by
  intro k rem wk
  have hΔc := evalRelPV1_relCheckAnyFn α ρ Δ (sndNat wk) hΔ
  have hΦc := evalRelPV1_relWitnessCheckFn α (consEnv k ρ) (fstNat wk) hφ
  have haΔ : evalRelPV1 α (.comp (relCheckAnyFn Δ)
      (Fin.cases (relSndFn (relFstFn (relSndFn (.proj 0)))) (fun i => .proj i.succ.succ)))
      (consEnv s (consEnv wΓ ρ)) = evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat wk) ρ) := by
    rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relSndFn, evalRelPV1_relFstFn, consEnv_zero, wk]
    | succ _ => rfl
  have haΦ : evalRelPV1 α (.comp (relWitnessCheckFn φ)
      (Fin.cases (relFstFn (relFstFn (relSndFn (.proj 0))))
        (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ))))
      (consEnv s (consEnv wΓ ρ)) =
      evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) := by
    rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relFstFn, evalRelPV1_relSndFn, consEnv_zero, wk]
    | succ q => cases q using Fin.cases with
      | zero =>
          dsimp only [Fin.cases_succ, Fin.cases_zero]
          rw [evalRelPV1_relFstFn, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
          rfl
      | succ _ => rfl
  have hat : evalRelPV1 α (.comp t.toFunc (fun i => .proj i.succ.succ))
      (consEnv s (consEnv wΓ ρ)) = evalRelTerm α ρ t := by
    rw [evalRelPV1_comp]; exact evalRelPV1_termToFunc α ρ t
  let bΔ : Bool := decide (evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat wk) ρ) = 1)
  let bΦ : Bool := decide (evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) = 1)
  have hbΔ : evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat wk) ρ) = if bΔ then 1 else 0 := by
    by_cases h1 : evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat wk) ρ) = 1
    · simp [bΔ, h1]
    · have h0 : evalRelPV1 α (relCheckAnyFn Δ) (consEnv (sndNat wk) ρ) = 0 := by
        have := hΔc.1; omega
      simp [bΔ, h1, h0]
  have hbΦ : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) =
      if bΦ then 1 else 0 := by
    by_cases h1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) = 1
    · simp [bΦ, h1]
    · have h0 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) = 0 := by
        have := hΦc.1; omega
      simp [bΦ, h1, h0]
  dsimp only [indDoneFn]
  have h1 := evalRelPV1_relAndBoolFn α
    (relEqBFn (relSndFn (relFstFn (.proj 0))) (.zero (ctx + 2)))
    (.comp (relWitnessCheckFn φ)
      (Fin.cases (relFstFn (relFstFn (relSndFn (.proj 0))))
        (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ))))
    (consEnv s (consEnv wΓ ρ))
    (decide (rem = 0)) bΦ
    (by simp [evalRelPV1_relSndFn, evalRelPV1_relFstFn, consEnv_zero, rem]) (by rw [haΦ, hbΦ])
  have h2 := evalRelPV1_relAndBoolFn α
    (relEqBFn (relAddFn (relFstFn (relFstFn (.proj 0))) (relSndFn (relFstFn (.proj 0))))
      (.comp t.toFunc (fun i => .proj i.succ.succ))) _
    (consEnv s (consEnv wΓ ρ))
    (decide (k + rem = evalRelTerm α ρ t))
    (decide (rem = 0) && bΦ)
    (by simp [hat, evalRelPV1_relFstFn, evalRelPV1_relSndFn, consEnv_zero, k, rem]) h1
  have h3 := evalRelPV1_relOrBoolFn α _ _ (consEnv s (consEnv wΓ ρ))
    bΔ (decide (k + rem = evalRelTerm α ρ t) && (decide (rem = 0) && bΦ))
    (by rw [haΔ, hbΔ]) h2
  rw [h3]
  by_cases hc : (bΔ || (decide (k + rem = evalRelTerm α ρ t) && (decide (rem = 0) && bΦ))) = true
  · simp only [hc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bΔ, bΦ] at hc
    exact hc.imp hΔc.2.mp (fun ⟨hsum, hr0, hp⟩ => ⟨hsum, hr0, hΦc.2.mp hp⟩)
  · simp only [hc, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, false_iff]
    intro hor; apply hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bΔ, bΦ]
    exact hor.imp hΔc.2.mpr (fun ⟨hsum, hr0, hp⟩ => ⟨hsum, hr0, hΦc.2.mpr hp⟩)

private theorem eval_indMidFn (α : Oracle) {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (t : RelPV1Term ctx) (wkBd : RelPV1Func (ctx + 1)) (hφ : IsRelSigma1b φ = true)
    (s wΓ : Nat) (ρ : Fin ctx → Nat) :
    let k := fstNat (fstNat s)
    let rem := sndNat (fstNat s)
    let wk := fstNat (sndNat s)
    (evalRelPV1 α (indMidFn φ t wkBd) (consEnv s (consEnv wΓ ρ)) ≠ 0) ↔
      (k + rem = evalRelTerm α ρ t ∧ rem ≠ 0 ∧ wk ≤ evalRelPV1 α wkBd (consEnv wΓ ρ) ∧
        RelWitnessSat α (consEnv k ρ) φ (fstNat wk)) := by
  intro k rem wk
  have hΦc := evalRelPV1_relWitnessCheckFn α (consEnv k ρ) (fstNat wk) hφ
  have haΦ : evalRelPV1 α (.comp (relWitnessCheckFn φ)
      (Fin.cases (relFstFn (relFstFn (relSndFn (.proj 0))))
        (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ))))
      (consEnv s (consEnv wΓ ρ)) =
      evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) := by
    rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relFstFn, evalRelPV1_relSndFn, consEnv_zero, wk]
    | succ q => cases q using Fin.cases with
      | zero =>
          dsimp only [Fin.cases_succ, Fin.cases_zero]
          rw [evalRelPV1_relFstFn, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
          rfl
      | succ _ => rfl
  have hat : evalRelPV1 α (.comp t.toFunc (fun i => .proj i.succ.succ))
      (consEnv s (consEnv wΓ ρ)) = evalRelTerm α ρ t := by
    rw [evalRelPV1_comp]; exact evalRelPV1_termToFunc α ρ t
  have haw : evalRelPV1 α (.comp wkBd (fun i => .proj i.succ)) (consEnv s (consEnv wΓ ρ)) =
      evalRelPV1 α wkBd (consEnv wΓ ρ) := by rw [evalRelPV1_comp]; rfl
  let bΦ : Bool := decide (evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) = 1)
  have hbΦ : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) =
      if bΦ then 1 else 0 := by
    by_cases h1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) = 1
    · simp [bΦ, h1]
    · have h0 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat wk) (consEnv k ρ)) = 0 := by
        have := hΦc.1; omega
      simp [bΦ, h1, h0]
  dsimp only [indMidFn]
  have hnot := evalRelPV1_relNotBoolFn α
    (relEqBFn (relSndFn (relFstFn (.proj 0))) (.zero (ctx + 2)))
    (consEnv s (consEnv wΓ ρ)) (decide (rem = 0))
    (by simp [evalRelPV1_relSndFn, evalRelPV1_relFstFn, consEnv_zero, rem])
  have h1 := evalRelPV1_relAndBoolFn α
    (relLeBFn (relFstFn (relSndFn (.proj 0))) (.comp wkBd (fun i => .proj i.succ))) _
    (consEnv s (consEnv wΓ ρ))
    (decide (wk ≤ evalRelPV1 α wkBd (consEnv wΓ ρ))) bΦ
    (by simp [haw, evalRelPV1_relFstFn, evalRelPV1_relSndFn, consEnv_zero, wk]) (by rw [haΦ, hbΦ])
  have h2 := evalRelPV1_relAndBoolFn α _ _ (consEnv s (consEnv wΓ ρ))
    (!decide (rem = 0))
    (decide (wk ≤ evalRelPV1 α wkBd (consEnv wΓ ρ)) && bΦ) hnot h1
  have h3 := evalRelPV1_relAndBoolFn α
    (relEqBFn (relAddFn (relFstFn (relFstFn (.proj 0))) (relSndFn (relFstFn (.proj 0))))
      (.comp t.toFunc (fun i => .proj i.succ.succ))) _ (consEnv s (consEnv wΓ ρ))
    (decide (k + rem = evalRelTerm α ρ t))
    ((!decide (rem = 0)) && (decide (wk ≤ evalRelPV1 α wkBd (consEnv wΓ ρ)) && bΦ))
    (by simp [hat, evalRelPV1_relFstFn, evalRelPV1_relSndFn, consEnv_zero, k, rem]) h2
  rw [h3]
  by_cases hc : (decide (k + rem = evalRelTerm α ρ t) &&
      ((!decide (rem = 0)) && (decide (wk ≤ evalRelPV1 α wkBd (consEnv wΓ ρ)) && bΦ))) = true
  · simp only [hc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      bΦ] at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hΦc.2.mp hc.2.2.2⟩
  · simp only [hc, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, false_iff]
    intro hand; apply hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      bΦ]
    exact ⟨hand.1, hand.2.1, hand.2.2.1, hΦc.2.mpr hand.2.2.2⟩

private def indPWT {ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) : PolyBound :=
  let pT := (relLenPoly t.toFunc).comp PolyBound.id
  let pW := ((relWitBoundPoly φ).max ((relAnyBoundPoly Δ).comp PolyBound.id)).comp
    (pT.max PolyBound.id)
  ((pW.max pW).add (pW.max pW)).add (PolyBound.const 1)

private def indPCMax {ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) (PBase : RelPV1PLSInstance (ctx + 1))
    (PStep : RelPV1PLSInstance (ctx + 2)) : PolyBound :=
  let pT := (relLenPoly t.toFunc).comp PolyBound.id
  let pWTCap := relLenPoly (relPolyBoundFn (ctx + 1) (indPWT φ Δ t))
  let pPairW := ((pWTCap.max PolyBound.id).add (pWTCap.max PolyBound.id)).add (PolyBound.const 1)
  let pStepArg := pPairW.max (pT.max PolyBound.id)
  ((relLenPoly PBase.costBound).max ((relLenPoly PStep.costBound).comp pStepArg)).add
    (PolyBound.const 1)

private def indPSol {ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) (PBase : RelPV1PLSInstance (ctx + 1))
    (PStep : RelPV1PLSInstance (ctx + 2)) : PolyBound :=
  let pT := (relLenPoly t.toFunc).comp PolyBound.id
  let pWTCap := relLenPoly (relPolyBoundFn (ctx + 1) (indPWT φ Δ t))
  let pPairW := ((pWTCap.max PolyBound.id).add (pWTCap.max PolyBound.id)).add (PolyBound.const 1)
  let pStepArg := pPairW.max (pT.max PolyBound.id)
  let pSIn := (relLenPoly PBase.solBound).max ((relLenPoly PStep.solBound).comp pStepArg)
  let pT1 := pT.add (PolyBound.const 1)
  let pKR := ((pT1.max pT1).add (pT1.max pT1)).add (PolyBound.const 1)
  let pWI := ((pWTCap.max pSIn).add (pWTCap.max pSIn)).add (PolyBound.const 1)
  ((pKR.max pWI).add (pKR.max pWI)).add (PolyBound.const 1)

/-- `T + 1`-stage linear `Σ₁ᵇ(α)-IND` `PLS^α` composition combinator `relPlsIndCompose`:
given `PBase` witnessing `φ(0) :: Δ` at `(wΓ, ρ)` and `PStep` witnessing `φ(k + 1) :: Δ` at
`(pairNat wH wΓ, k, ρ)`, constructs a single `RelPV1PLSInstance (ctx + 1)` witnessing
`φ(t) :: Δ` at `(wΓ, ρ)`. -/
def relPlsIndCompose {ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (t : RelPV1Term ctx) (PBase : RelPV1PLSInstance (ctx + 1))
    (PStep : RelPV1PLSInstance (ctx + 2)) : RelPV1PLSInstance (ctx + 1) :=
  let tFn : RelPV1Func (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
  let tFn2 : RelPV1Func (ctx + 2) := .comp tFn (fun i => .proj i.succ)
  let wkBd := relPolyBoundFn (ctx + 1) (indPWT φ Δ t)
  let wm := relPolyBoundFn (ctx + 1) (indPCMax φ Δ t PBase PStep)
  let wm1 : RelPV1Func (ctx + 2) := .comp wm (fun i => .proj i.succ)
  let kV : RelPV1Func (ctx + 2) := relFstFn (relFstFn (.proj 0))
  let remV : RelPV1Func (ctx + 2) := relSndFn (relFstFn (.proj 0))
  let wkV : RelPV1Func (ctx + 2) := relFstFn (relSndFn (.proj 0))
  let sInV : RelPV1Func (ctx + 2) := relSndFn (relSndFn (.proj 0))
  let sB := relMinFn sInV (.comp PBase.solBound (fun i => .proj i.succ))
  let cB := .comp PBase.costFn (Fin.cases sB (fun i => .proj i.succ))
  let nB := .comp PBase.nextFn (Fin.cases sB (fun i => .proj i.succ))
  let cnB := .comp PBase.costFn (Fin.cases nB (fun i => .proj i.succ))
  let projB := .comp PBase.proj (Fin.cases sB (fun i => .proj i.succ))
  let w0Trim := .comp (indTrimPairFn φ Δ)
    (Fin.cases projB (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ)))
  let stepEnv : Fin (ctx + 2) → RelPV1Func (ctx + 2) :=
    Fin.cases (relPairFn (relFstFn wkV) (.proj 1)) (Fin.cases kV (fun i => .proj i.succ.succ))
  let sS := relMinFn sInV (.comp PStep.solBound stepEnv)
  let cS := .comp PStep.costFn (Fin.cases sS stepEnv)
  let nS := .comp PStep.nextFn (Fin.cases sS stepEnv)
  let cnS := .comp PStep.costFn (Fin.cases nS stepEnv)
  let projS := .comp PStep.proj (Fin.cases sS stepEnv)
  let kNext := relSuccFn kV
  let remNext := relPredFn remV
  let wNextTrim := .comp (indTrimPairFn φ Δ) (Fin.cases projS (Fin.cases kNext (fun i => .proj i.succ)))
  let isDone := indDoneFn φ Δ t
  let isMid := indMidFn φ t wkBd
  let costMid := relPadAppendFn wm1 remV (relSuccFn cS)
  let costBad := relPadAppendFn wm1 (relSuccFn tFn2) (relSuccFn cB)
  let nextMid := relIteFn (relLtBFn cnS cS)
    (relPairFn (relPairFn kV remV) (relPairFn wkV nS))
    (relPairFn (relPairFn kNext remNext) (relPairFn wNextTrim (.zero (ctx + 2))))
  let nextBad := relIteFn (relLtBFn cnB cB)
    (relPairFn (relPairFn (relSuccFn tFn2) (.zero (ctx + 2))) (relPairFn (.zero (ctx + 2)) nB))
    (relPairFn (relPairFn (.zero (ctx + 2)) tFn2) (relPairFn w0Trim (.zero (ctx + 2))))
  { solBound := relPolyBoundFn (ctx + 1) (indPSol φ Δ t PBase PStep)
    costBound := relPadAppendFn wm (relSuccFn tFn) wm
    init := .zero (ctx + 1)
    cost := relIteFn isDone (.zero (ctx + 2)) (relIteFn isMid costMid costBad)
    next := relIteFn isDone (.proj 0) (relIteFn isMid nextMid nextBad)
    proj := wkV }

/-- Exact correctness of `relPlsIndCompose`: every local optimum projects to a valid
`RelWitnessAny` witness of `φ(t) :: Δ`. -/
theorem relPlsIndCompose_spec (α : Oracle) {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
    (hφ : IsRelSigma1b φ = true) (hΔ : AllRelSigma1b Δ)
    (PBase : RelPV1PLSInstance (ctx + 1)) (PStep : RelPV1PLSInstance (ctx + 2))
    (ρ : Fin ctx → Nat) (wΓ : Nat)
    (hB : ∀ s, PBase.IsLocalOpt α (consEnv wΓ ρ) s →
      RelWitnessAny α ρ (φ.subst (relSubstOne relZeroTerm) :: Δ)
        (PBase.evalProj α (consEnv wΓ ρ) s))
    (hS : ∀ k wH s : Nat,
      k + 1 ≤ evalRelTerm α ρ t →
      RelWitnessSat α (consEnv k ρ) φ wH →
      PStep.IsLocalOpt α (consEnv (pairNat wH wΓ) (consEnv k ρ)) s →
      RelWitnessAny α (consEnv k ρ)
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map weakenRelForm)
        (PStep.evalProj α (consEnv (pairNat wH wΓ) (consEnv k ρ)) s)) :
    ∀ s : Nat, (relPlsIndCompose φ Δ t PBase PStep).IsLocalOpt α (consEnv wΓ ρ) s →
      RelWitnessAny α ρ (φ.subst (relSubstOne t) :: Δ)
        ((relPlsIndCompose φ Δ t PBase PStep).evalProj α (consEnv wΓ ρ) s) := by
  let P := relPlsIndCompose φ Δ t PBase PStep
  let xs := consEnv wΓ ρ
  let T := evalRelTerm α ρ t
  let pT := (relLenPoly t.toFunc).comp PolyBound.id
  let pW := ((relWitBoundPoly φ).max ((relAnyBoundPoly Δ).comp PolyBound.id)).comp
    (pT.max PolyBound.id)
  let pWT := indPWT φ Δ t
  let wkBd := relPolyBoundFn (ctx + 1) (indPWT φ Δ t)
  let wkBdV := evalRelPV1 α wkBd xs
  let pWTCap := relLenPoly wkBd
  let pPairW := ((pWTCap.max PolyBound.id).add (pWTCap.max PolyBound.id)).add (PolyBound.const 1)
  let pStepArg := pPairW.max (pT.max PolyBound.id)
  let pSIn := (relLenPoly PBase.solBound).max ((relLenPoly PStep.solBound).comp pStepArg)
  let pCMax := indPCMax φ Δ t PBase PStep
  let pT1 := pT.add (PolyBound.const 1)
  let pKR := ((pT1.max pT1).add (pT1.max pT1)).add (PolyBound.const 1)
  let pWI := ((pWTCap.max pSIn).add (pWTCap.max pSIn)).add (PolyBound.const 1)
  let pSol := indPSol φ Δ t PBase PStep
  let solBdV := evalRelPV1 α (relPolyBoundFn (ctx + 1) (indPSol φ Δ t PBase PStep)) xs
  let wmV := evalRelPV1 α (relPolyBoundFn (ctx + 1) (indPCMax φ Δ t PBase PStep)) xs
  have hmb_rho : maxBitLen ρ ≤ maxBitLen xs := by
    rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
  have hT_bl : bitLen T ≤ pT.eval (maxBitLen xs) := by
    have h1 := relPV1_poly_bitLen α t.toFunc ρ
    rw [evalRelPV1_termToFunc] at h1
    have h2 : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen xs) := by
      rw [PolyBound.eval_id]; omega
    exact Nat.le_trans h1 (Nat.le_trans (PolyBound.eval_mono _ h2) (PolyBound.le_eval_comp _ _ _))
  have hwk_cap_bl : ∀ w : Nat, w ≤ wkBdV → bitLen w ≤ pWTCap.eval (maxBitLen xs) := fun w hw =>
    Nat.le_trans (bitLen_mono hw) (relPV1_poly_bitLen α wkBd xs)
  have hstep_mb : ∀ k wH : Nat, k ≤ T → bitLen wH ≤ pWTCap.eval (maxBitLen xs) →
      maxBitLen (consEnv (pairNat wH wΓ) (consEnv k ρ)) ≤ pStepArg.eval (maxBitLen xs) := by
    intro k wH hk hwH
    have hk_bl : bitLen k ≤ pT.eval (maxBitLen xs) := Nat.le_trans (bitLen_mono hk) hT_bl
    have hwΓ_bl : bitLen wΓ ≤ PolyBound.id.eval (maxBitLen xs) := by
      rw [maxBitLen_consEnv, PolyBound.eval_id]; exact Nat.le_succ_of_le (Nat.le_max_left _ _)
    have hp_bl : bitLen (pairNat wH wΓ) ≤ pPairW.eval (maxBitLen xs) :=
      pairNat_bitLen_poly hwH hwΓ_bl
    have hkr_mb : maxBitLen (consEnv k ρ) ≤ (pT.max PolyBound.id).eval (maxBitLen xs) := by
      rw [maxBitLen_consEnv]
      exact Nat.max_le.mpr ⟨Nat.le_trans hk_bl (PolyBound.le_eval_max_left _ _ _),
        Nat.le_trans (by rw [PolyBound.eval_id]; omega) (PolyBound.le_eval_max_right _ _ _)⟩
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hp_bl (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans hkr_mb (PolyBound.le_eval_max_right _ _ _)⟩
  have hbc_fit : ∀ u : Nat,
      PBase.evalCost α xs u + 1 ≤ wmV ∧ bitLen (PBase.evalCost α xs u + 1) ≤ bitLen wmV := by
    intro u
    have h1 : bitLen (PBase.evalCost α xs u) ≤
        ((relLenPoly PBase.costBound).max
          ((relLenPoly PStep.costBound).comp pStepArg)).eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
        (Nat.le_trans (relPV1_poly_bitLen α PBase.costBound xs)
          (PolyBound.le_eval_max_left _ _ _))
    have h2 : bitLen (PBase.evalCost α xs u + 1) ≤ pCMax.eval (maxBitLen xs) := by
      have hsucc : bitLen (PBase.evalCost α xs u + 1) ≤ bitLen (PBase.evalCost α xs u) + 1 := by
        rw [bitLen_pos (by omega)]
        exact Nat.succ_le_succ (bitLen_mono (by omega))
      have ha := PolyBound.le_eval_add
        ((relLenPoly PBase.costBound).max ((relLenPoly PStep.costBound).comp pStepArg))
        (PolyBound.const 1) (maxBitLen xs)
      dsimp only [pCMax, indPCMax, pStepArg, pPairW, pWTCap, wkBd, pT] at h1 ha ⊢
      simp only [PolyBound.eval_const] at ha; omega
    have hle := le_evalRelPV1_polyBoundFn_of_bitLen α pCMax h2
    exact ⟨hle, bitLen_mono hle⟩
  have hsc_fit : ∀ k wH u : Nat, k ≤ T → bitLen wH ≤ pWTCap.eval (maxBitLen xs) →
      let yS := consEnv (pairNat wH wΓ) (consEnv k ρ)
      PStep.evalCost α yS u + 1 ≤ wmV ∧ bitLen (PStep.evalCost α yS u + 1) ≤ bitLen wmV := by
    intro k wH u hk hwH yS
    have hm := hstep_mb k wH hk hwH
    have h1 : bitLen (PStep.evalCost α yS u) ≤
        ((relLenPoly PBase.costBound).max
          ((relLenPoly PStep.costBound).comp pStepArg)).eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
        (Nat.le_trans (relPV1_poly_bitLen α PStep.costBound yS)
          (Nat.le_trans (PolyBound.eval_mono _ hm)
            (Nat.le_trans (PolyBound.le_eval_comp _ _ _) (PolyBound.le_eval_max_right _ _ _))))
    have h2 : bitLen (PStep.evalCost α yS u + 1) ≤ pCMax.eval (maxBitLen xs) := by
      have hsucc : bitLen (PStep.evalCost α yS u + 1) ≤ bitLen (PStep.evalCost α yS u) + 1 := by
        rw [bitLen_pos (by omega)]
        exact Nat.succ_le_succ (bitLen_mono (by omega))
      have ha := PolyBound.le_eval_add
        ((relLenPoly PBase.costBound).max ((relLenPoly PStep.costBound).comp pStepArg))
        (PolyBound.const 1) (maxBitLen xs)
      dsimp only [pCMax, indPCMax, pStepArg, pPairW, pWTCap, wkBd, pT] at h1 ha ⊢
      simp only [PolyBound.eval_const] at ha; omega
    have hle := le_evalRelPV1_polyBoundFn_of_bitLen α pCMax h2
    exact ⟨hle, bitLen_mono hle⟩
  have htrim_fit : ∀ raw k : Nat, k ≤ T →
      let w1 := evalRelPV1 α (relTrimWitnessFn φ) (consEnv (fstNat raw) (consEnv k ρ))
      let w2 := evalRelPV1 α (relTrimAnyFn Δ) (consEnv (sndNat raw) ρ)
      pairNat w1 w2 ≤ wkBdV ∧
      (RelWitnessSat α (consEnv k ρ) φ (fstNat raw) → RelWitnessSat α (consEnv k ρ) φ w1) ∧
      (RelWitnessAny α ρ Δ (sndNat raw) → RelWitnessAny α ρ Δ w2) := by
    intro raw k hk w1 w2
    have htw := relTrimWitnessFn_spec α (consEnv k ρ) (fstNat raw) hφ
    have htd := relTrimAnyFn_spec α ρ Δ (sndNat raw) hΔ
    have hk_mb : maxBitLen (consEnv k ρ) ≤ (pT.max PolyBound.id).eval (maxBitLen xs) := by
      rw [maxBitLen_consEnv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hk) hT_bl)
        (PolyBound.le_eval_max_left _ _ _),
        Nat.le_trans (by rw [PolyBound.eval_id]; omega) (PolyBound.le_eval_max_right _ _ _)⟩
    have hw1_bl : bitLen w1 ≤ pW.eval (maxBitLen xs) := by
      have h1 : bitLen w1 ≤
          ((relWitBoundPoly φ).max ((relAnyBoundPoly Δ).comp PolyBound.id)).eval
            (maxBitLen (consEnv k ρ)) :=
        Nat.le_trans htw.1 (PolyBound.le_eval_max_left _ _ _)
      exact Nat.le_trans h1 (Nat.le_trans (PolyBound.eval_mono _ hk_mb)
        (PolyBound.le_eval_comp _ _ _))
    have hw2_bl : bitLen w2 ≤ pW.eval (maxBitLen xs) := by
      have h1 : bitLen w2 ≤ ((relAnyBoundPoly Δ).comp PolyBound.id).eval (maxBitLen (consEnv k ρ)) := by
        have hm0 : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen (consEnv k ρ)) := by
          rw [maxBitLen_consEnv, PolyBound.eval_id]; exact Nat.le_succ_of_le (Nat.le_max_right _ _)
        exact Nat.le_trans htd.1 (Nat.le_trans (PolyBound.eval_mono _ hm0)
          (PolyBound.le_eval_comp _ _ _))
      exact Nat.le_trans h1 (Nat.le_trans
        (PolyBound.le_eval_max_right (relWitBoundPoly φ) _ _)
        (Nat.le_trans (PolyBound.eval_mono _ hk_mb) (PolyBound.le_eval_comp _ _ _)))
    have hp_wt : bitLen (pairNat w1 w2) ≤ (indPWT φ Δ t).eval (maxBitLen xs) :=
      pairNat_bitLen_poly hw1_bl hw2_bl
    exact ⟨le_evalRelPV1_polyBoundFn_of_bitLen α (indPWT φ Δ t) hp_wt, htw.2, htd.2⟩
  have hstate_fit : ∀ k rem wk sIn : Nat, k ≤ T + 1 → rem ≤ T + 1 →
      wk ≤ wkBdV → bitLen sIn ≤ pSIn.eval (maxBitLen xs) →
      pairNat (pairNat k rem) (pairNat wk sIn) ≤ solBdV := by
    intro k rem wk sIn hk hrem hwk hsIn
    have ht1 : ∀ v : Nat, v ≤ T + 1 → bitLen v ≤ pT1.eval (maxBitLen xs) := by
      intro v hv
      have hsucc : bitLen (T + 1) ≤ bitLen T + 1 := by
        rw [bitLen_pos (by omega)]; exact Nat.succ_le_succ (bitLen_mono (by omega))
      have ha := PolyBound.le_eval_add pT (PolyBound.const 1) (maxBitLen xs)
      dsimp only [pT1]
      simp only [PolyBound.eval_const] at ha
      exact Nat.le_trans (bitLen_mono hv) (by omega)
    have hkr := pairNat_bitLen_poly (ht1 k hk) (ht1 rem hrem)
    have hwi := pairNat_bitLen_poly (hwk_cap_bl wk hwk) hsIn
    have hps : bitLen (pairNat (pairNat k rem) (pairNat wk sIn)) ≤
        (indPSol φ Δ t PBase PStep).eval (maxBitLen xs) :=
      pairNat_bitLen_poly hkr hwi
    exact le_evalRelPV1_polyBoundFn_of_bitLen α (indPSol φ Δ t PBase PStep) hps
  have hstepEnv_ev : ∀ u : Nat,
      (fun j => evalRelPV1 α
        (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
          (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)) j)
        (consEnv u xs)) =
      consEnv (pairNat (fstNat (fstNat (sndNat u))) wΓ) (consEnv (fstNat (fstNat u)) ρ) := by
    intro u; funext j; cases j using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, evalRelPV1_relPairFn, evalRelPV1_relFstFn,
          evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero, xs]
        rfl
    | succ q => cases q using Fin.cases with
      | zero =>
          dsimp only [Fin.cases_succ, Fin.cases_zero]
          rw [evalRelPV1_relFstFn, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
          rfl
      | succ _ => rfl
  have hcostBd_ev : evalRelPV1 α P.costBound xs = padAppendNat wmV (T + 1) wmV := by
    simp only [P, relPlsIndCompose, evalRelPV1_relPadAppendFn, evalRelPV1_relSuccFn,
      evalRelPV1_comp, evalRelPV1_termToFunc, xs, T, wmV]
    rfl
  have hcost_at : ∀ u : Nat,
      let k := fstNat (fstNat u)
      let rem := sndNat (fstNat u)
      let wk := fstNat (sndNat u)
      let sIn := sndNat (sndNat u)
      let sB := min sIn (evalRelPV1 α PBase.solBound xs)
      let yS := consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ)
      let sS := min sIn (evalRelPV1 α PStep.solBound yS)
      P.evalCost α xs u =
        if evalRelPV1 α (indDoneFn φ Δ t) (consEnv u xs) ≠ 0 then 0
        else if evalRelPV1 α (indMidFn φ t wkBd) (consEnv u xs) ≠ 0 then
          padAppendNat wmV rem (PStep.evalCost α yS sS + 1)
        else padAppendNat wmV (T + 1) (PBase.evalCost α xs sB + 1) := by
    intro u k rem wk sIn sB yS sS
    have hM := eval_indMidFn α φ t wkBd hφ u wΓ ρ
    dsimp only [RelPV1PLSInstance.evalCost]
    rw [hcostBd_ev]
    dsimp only [P, relPlsIndCompose]
    rw [evalRelPV1_relIteFn]
    by_cases hdone0 : evalRelPV1 α (indDoneFn φ Δ t) (consEnv u xs) = 0
    · simp only [hdone0, ne_eq, not_true_eq_false, ite_true, ite_false]
      rw [evalRelPV1_relIteFn]
      by_cases hmid0 : evalRelPV1 α (indMidFn φ t wkBd) (consEnv u xs) = 0
      · have hmid0' : evalRelPV1 α (indMidFn φ t (relPolyBoundFn (ctx + 1) (indPWT φ Δ t)))
            (consEnv u xs) = 0 := hmid0
        simp only [hmid0, hmid0', ne_eq, not_true_eq_false, ite_true, ite_false]
        have hsB_ev : evalRelPV1 α
            (relMinFn (relSndFn (relSndFn (.proj 0)))
              (.comp PBase.solBound (fun i => .proj i.succ))) (consEnv u xs) = sB := by
          simp only [evalRelPV1_relMinFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
            evalRelPV1_comp, sIn, sB]; rfl
        have hcB_ev : evalRelPV1 α (.comp PBase.costFn
            (Fin.cases (relMinFn (relSndFn (relSndFn (.proj 0)))
              (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (consEnv u xs) = PBase.evalCost α xs sB := by
          rw [evalRelPV1_comp_cons_succ, hsB_ev, RelPV1PLSInstance.eval_costFn]
        have hwm1_ev : evalRelPV1 α
            (.comp (relPolyBoundFn (ctx + 1) (indPCMax φ Δ t PBase PStep)) (fun i => .proj i.succ))
            (consEnv u xs) = wmV := by rw [evalRelPV1_comp]; rfl
        have ht2_ev : evalRelPV1 α (.comp (.comp t.toFunc (fun i => .proj i.succ))
            (fun i => .proj i.succ)) (consEnv u xs) = T := by
          rw [evalRelPV1_comp, evalRelPV1_comp]; exact evalRelPV1_termToFunc α ρ t
        simp only [evalRelPV1_relPadAppendFn, evalRelPV1_relSuccFn, hwm1_ev, ht2_ev, hcB_ev]
        exact Nat.min_eq_left (padAppendNat_le_mono (Nat.le_refl (T + 1)) (hbc_fit sB).1
          (Nat.le_refl _))
      · have hmid : evalRelPV1 α (indMidFn φ t (relPolyBoundFn (ctx + 1) (indPWT φ Δ t)))
            (consEnv u xs) ≠ 0 := hmid0
        have hmProp := hM.mp hmid0
        simp only [ne_eq, hmid0, hmid, not_false_eq_true, ite_true, ite_false]
        have hsS_ev : evalRelPV1 α
            (relMinFn (relSndFn (relSndFn (.proj 0)))
              (.comp PStep.solBound
                (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                  (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
            (consEnv u xs) = sS := by
          simp only [evalRelPV1_relMinFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
            evalRelPV1_comp, hstepEnv_ev, sIn, yS, sS, wk, k]
        have hcS_ev : evalRelPV1 α (.comp PStep.costFn
            (Fin.cases
              (relMinFn (relSndFn (relSndFn (.proj 0)))
                (.comp PStep.solBound
                  (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                    (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
              (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
            (consEnv u xs) = PStep.evalCost α yS sS := by
          rw [evalRelPV1_comp, ← RelPV1PLSInstance.eval_costFn]
          apply congrArg (evalRelPV1 α PStep.costFn)
          funext j; cases j using Fin.cases with
          | zero => exact hsS_ev
          | succ q => exact congrFun (hstepEnv_ev u) q
        have hwm1_ev : evalRelPV1 α
            (.comp (relPolyBoundFn (ctx + 1) (indPCMax φ Δ t PBase PStep)) (fun i => .proj i.succ))
            (consEnv u xs) = wmV := by rw [evalRelPV1_comp]; rfl
        simp only [evalRelPV1_relPadAppendFn, evalRelPV1_relSuccFn, evalRelPV1_relSndFn,
          evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero, hwm1_ev, hcS_ev]
        have hT_eq : evalRelTerm α ρ t = T := rfl
        have hrem_le : rem ≤ T + 1 := by omega
        have hfit := hsc_fit k (fstNat wk) sS (by omega)
          (Nat.le_trans (bitLen_mono (fstNat_le wk)) (hwk_cap_bl wk hmProp.2.2.1))
        exact Nat.min_eq_left (padAppendNat_le_mono hrem_le hfit.1 (Nat.le_refl _))
    · simp only [ne_eq, hdone0, not_false_eq_true, ite_true, ite_false, evalRelPV1_zero,
        Nat.zero_min]
  intro s hopt
  set k := fstNat (fstNat s); set rem := sndNat (fstNat s)
  set wk := fstNat (sndNat s); set sIn := sndNat (sndNat s)
  have hproj : P.evalProj α xs s = wk := by
    simp only [P, relPlsIndCompose, RelPV1PLSInstance.evalProj, evalRelPV1_relFstFn,
      evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero, wk]
  rw [hproj]
  by_cases hdone0 : evalRelPV1 α (indDoneFn φ Δ t) (consEnv s xs) = 0
  · exfalso
    have hle_opt : P.evalCost α xs (P.evalNext α xs s) ≥ P.evalCost α xs s := hopt.2
    by_cases hmid0 : evalRelPV1 α (indMidFn φ t wkBd) (consEnv s xs) = 0
    · have hmid0' : evalRelPV1 α (indMidFn φ t (relPolyBoundFn (ctx + 1) (indPWT φ Δ t)))
          (consEnv s xs) = 0 := hmid0
      set sB := min sIn (evalRelPV1 α PBase.solBound xs)
      have hfitB := hbc_fit sB
      have hcs_eq : P.evalCost α xs s = padAppendNat wmV (T + 1) (PBase.evalCost α xs sB + 1) := by
        rw [hcost_at s]
        simp only [hdone0, hmid0, ne_eq, not_true_eq_false, ite_false, sIn, sB]
      have hsB_ev : evalRelPV1 α
          (relMinFn (relSndFn (relSndFn (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (consEnv s xs) = sB := by
        simp only [evalRelPV1_relMinFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
          evalRelPV1_comp, sIn, sB]; rfl
      have hnB_ev : evalRelPV1 α (.comp PBase.nextFn
          (Fin.cases (relMinFn (relSndFn (relSndFn (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (consEnv s xs) = PBase.evalNext α xs sB := by
        rw [evalRelPV1_comp_cons_succ, hsB_ev, RelPV1PLSInstance.eval_nextFn]
      have ht2_ev : evalRelPV1 α (.comp (.comp t.toFunc (fun i => .proj i.succ))
          (fun i => .proj i.succ)) (consEnv s xs) = T := by
        rw [evalRelPV1_comp, evalRelPV1_comp]; exact evalRelPV1_termToFunc α ρ t
      by_cases hltB : PBase.evalCost α xs (PBase.evalNext α xs sB) < PBase.evalCost α xs sB
      · set nB := PBase.evalNext α xs sB
        have hnB_bl : bitLen nB ≤ pSIn.eval (maxBitLen xs) :=
          Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
            (Nat.le_trans (relPV1_poly_bitLen α PBase.solBound xs)
              (PolyBound.le_eval_max_left _ _ _))
        set uNext := pairNat (pairNat (T + 1) 0) (pairNat 0 nB)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit (T + 1) 0 0 nB (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) hnB_bl
        have hnext_eq : P.evalNext α xs s = uNext := by
          dsimp only [RelPV1PLSInstance.evalNext, P, relPlsIndCompose]
          simp only [evalRelPV1_relIteFn, hdone0, hmid0', ne_eq, not_true_eq_false, ite_true,
            ite_false, evalRelPV1_relLtBFn, evalRelPV1_comp_cons_succ, hsB_ev, hnB_ev,
            RelPV1PLSInstance.eval_costFn, hltB, Nat.one_ne_zero, not_false_eq_true,
            evalRelPV1_relPairFn, evalRelPV1_relSuccFn, ht2_ev, evalRelPV1_zero]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost α xs uNext <
            padAppendNat wmV (T + 1) (PBase.evalCost α xs sB + 1) := by
          rw [hcost_at uNext]
          split_ifs with hDN hMN
          · have h := padAppendNat_lt_hi (wm := wmV) (a₁ := 0) (b₁ := 0) (by omega : 0 < T + 1)
              (by simp [bitLen_zero]) hfitB.2
            have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
            rwa [hz] at h
          · exfalso
            have hmN := (eval_indMidFn α φ t wkBd hφ uNext wΓ ρ).mp hMN
            simp only [uNext, fstNat_pairNat, sndNat_pairNat] at hmN
            have hT : evalRelTerm α ρ t = T := rfl
            omega
          · simp only [uNext, fstNat_pairNat, sndNat_pairNat]
            have hnB_min : min nB (evalRelPV1 α PBase.solBound xs) = nB :=
              Nat.min_eq_left (Nat.min_le_right _ _)
            rw [hnB_min]
            exact padAppendNat_lt_lo (a := T + 1) (by omega) hfitB.2
        rw [hcs_eq, hnext_eq] at hle_opt; omega
      · have hoptB : PBase.IsLocalOpt α xs sB := ⟨Nat.min_le_right _ _, by omega⟩
        have houtB := hB sB hoptB
        set raw0 := PBase.evalProj α xs sB
        set w1 := evalRelPV1 α (relTrimWitnessFn φ) (consEnv (fstNat raw0) (consEnv 0 ρ))
        set w2 := evalRelPV1 α (relTrimAnyFn Δ) (consEnv (sndNat raw0) ρ)
        set w0 := pairNat w1 w2
        have htf := htrim_fit raw0 0 (Nat.zero_le T)
        have hok0 : RelWitnessSat α (consEnv 0 ρ) φ w1 ∨ RelWitnessAny α ρ Δ w2 := by
          rcases houtB with h1 | h2
          · rw [relWitnessSat_substOne] at h1
            exact Or.inl (htf.2.1 h1)
          · exact Or.inr (htf.2.2 h2)
        set uNext := pairNat (pairNat 0 T) (pairNat w0 0)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit 0 T w0 0 (Nat.zero_le _) (by omega) htf.1 (by simp [bitLen_zero])
        have hprojB_ev : evalRelPV1 α (.comp PBase.proj
            (Fin.cases (relMinFn (relSndFn (relSndFn (.proj 0)))
              (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (consEnv s xs) = raw0 := by
          rw [evalRelPV1_comp_cons_succ, hsB_ev]; rfl
        have htr_ev : evalRelPV1 α (.comp (indTrimPairFn φ Δ)
            (Fin.cases
              (.comp PBase.proj
                (Fin.cases (relMinFn (relSndFn (relSndFn (.proj 0)))
                  (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
              (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ))))
            (consEnv s xs) = w0 := by
          dsimp only [w0, w1, w2]
          rw [evalRelPV1_comp, ← eval_indTrimPairFn α φ Δ raw0 0 wΓ ρ]
          apply congrArg (evalRelPV1 α (indTrimPairFn φ Δ))
          funext j; cases j using Fin.cases with
          | zero => exact hprojB_ev
          | succ q => cases q using Fin.cases <;> rfl
        have hnext_eq : P.evalNext α xs s = uNext := by
          dsimp only [RelPV1PLSInstance.evalNext, P, relPlsIndCompose]
          simp only [evalRelPV1_relIteFn, hdone0, hmid0', ne_eq, not_true_eq_false, ite_true,
            ite_false, evalRelPV1_relLtBFn, evalRelPV1_comp_cons_succ, hsB_ev, hnB_ev,
            RelPV1PLSInstance.eval_costFn, hltB, evalRelPV1_relPairFn, ht2_ev, evalRelPV1_zero,
            htr_ev]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost α xs uNext <
            padAppendNat wmV (T + 1) (PBase.evalCost α xs sB + 1) := by
          rw [hcost_at uNext]
          split_ifs with hDN hMN
          · have h := padAppendNat_lt_hi (wm := wmV) (a₁ := 0) (b₁ := 0) (by omega : 0 < T + 1)
              (by simp [bitLen_zero]) hfitB.2
            have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
            rwa [hz] at h
          · simp only [uNext, fstNat_pairNat, sndNat_pairNat, w0]
            have h0_fit := hsc_fit 0 w1
              (min 0 (evalRelPV1 α PStep.solBound (consEnv (pairNat w1 wΓ) (consEnv 0 ρ))))
              (Nat.zero_le T)
              (Nat.le_trans (bitLen_mono (by simpa only [w0, fstNat_pairNat] using fstNat_le w0))
                (hwk_cap_bl w0 htf.1))
            exact padAppendNat_lt_hi (by omega : T < T + 1) h0_fit.2 hfitB.2
          · exfalso; apply hMN
            apply (eval_indMidFn α φ t wkBd hφ uNext wΓ ρ).mpr
            have hnotDN : ¬ (RelWitnessAny α ρ Δ w2 ∨
                (0 + T = evalRelTerm α ρ t ∧ T = 0 ∧ RelWitnessSat α (consEnv 0 ρ) φ w1)) := by
              intro hd
              apply hDN
              apply (eval_indDoneFn α φ Δ t hφ hΔ uNext wΓ ρ).mpr
              simpa only [uNext, w0, fstNat_pairNat, sndNat_pairNat] using hd
            simp only [uNext, w0, fstNat_pairNat, sndNat_pairNat]
            refine ⟨Nat.zero_add _, ?_, htf.1, ?_⟩
            · intro hT0; apply hnotDN
              exact hok0.elim (fun h1 => Or.inr ⟨Nat.zero_add _, hT0, h1⟩) Or.inl
            · exact hok0.elim id (fun h2 => False.elim (hnotDN (Or.inl h2)))
        rw [hcs_eq, hnext_eq] at hle_opt; omega
    · have hmid : evalRelPV1 α (indMidFn φ t (relPolyBoundFn (ctx + 1) (indPWT φ Δ t)))
          (consEnv s xs) ≠ 0 := hmid0
      have hmProp := (eval_indMidFn α φ t wkBd hφ s wΓ ρ).mp hmid0
      set yS := consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ)
      set sS := min sIn (evalRelPV1 α PStep.solBound yS)
      have hk_le : k ≤ T := by
        have hT : evalRelTerm α ρ t = T := rfl
        omega
      have hfst_bl : bitLen (fstNat wk) ≤ pWTCap.eval (maxBitLen xs) :=
        Nat.le_trans (bitLen_mono (fstNat_le wk)) (hwk_cap_bl wk hmProp.2.2.1)
      have hfitS := hsc_fit k (fstNat wk) sS hk_le hfst_bl
      have hcs_eq : P.evalCost α xs s = padAppendNat wmV rem (PStep.evalCost α yS sS + 1) := by
        rw [hcost_at s]
        simp only [hdone0, ne_eq, not_true_eq_false, ite_false, hmid0, not_false_eq_true,
          ite_true, k, rem, wk, sIn, yS, sS]
      have hsS_ev : evalRelPV1 α
          (relMinFn (relSndFn (relSndFn (.proj 0)))
            (.comp PStep.solBound
              (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
          (consEnv s xs) = sS := by
        simp only [evalRelPV1_relMinFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
          evalRelPV1_comp, hstepEnv_ev, sIn, yS, sS, wk, k]
      let stepCallArgs : Fin (ctx + 3) → RelPV1Func (ctx + 2) :=
        Fin.cases
          (relMinFn (relSndFn (relSndFn (.proj 0)))
            (.comp PStep.solBound
              (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
          (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
            (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))
      have hargS : (fun j => evalRelPV1 α (stepCallArgs j) (consEnv s xs)) = consEnv sS yS := by
        funext j; cases j using Fin.cases with
        | zero => exact hsS_ev
        | succ q => exact congrFun (hstepEnv_ev s) q
      have hnS_ev : evalRelPV1 α (.comp PStep.nextFn stepCallArgs) (consEnv s xs) =
          PStep.evalNext α yS sS := by
        rw [evalRelPV1_comp, hargS, RelPV1PLSInstance.eval_nextFn]
      have hargNS : (fun j => evalRelPV1 α
          (Fin.cases (.comp PStep.nextFn stepCallArgs)
            (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
              (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ))) j)
          (consEnv s xs)) = consEnv (PStep.evalNext α yS sS) yS := by
        funext j; cases j using Fin.cases with
        | zero => exact hnS_ev
        | succ q => exact congrFun (hstepEnv_ev s) q
      dsimp only [stepCallArgs] at hargS hargNS
      by_cases hltS : PStep.evalCost α yS (PStep.evalNext α yS sS) < PStep.evalCost α yS sS
      · set nS := PStep.evalNext α yS sS
        have hnS_bl : bitLen nS ≤ pSIn.eval (maxBitLen xs) :=
          Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
            (Nat.le_trans (relPV1_poly_bitLen α PStep.solBound yS)
              (Nat.le_trans (PolyBound.eval_mono _ (hstep_mb k (fstNat wk) hk_le hfst_bl))
                (Nat.le_trans (PolyBound.le_eval_comp _ _ _) (PolyBound.le_eval_max_right _ _ _))))
        set uNext := pairNat (pairNat k rem) (pairNat wk nS)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit k rem wk nS (by omega) (by have hT : evalRelTerm α ρ t = T := rfl; omega)
            hmProp.2.2.1 hnS_bl
        have hnext_eq : P.evalNext α xs s = uNext := by
          dsimp only [RelPV1PLSInstance.evalNext, P, relPlsIndCompose]
          simp only [evalRelPV1_relIteFn, hdone0, ne_eq, not_true_eq_false, hmid,
            not_false_eq_true, ite_true, ite_false, evalRelPV1_relLtBFn, evalRelPV1_comp, hargS,
            hargNS, RelPV1PLSInstance.eval_costFn, RelPV1PLSInstance.eval_nextFn, hltS,
            Nat.one_ne_zero, evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn,
            evalRelPV1_proj, consEnv_zero]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost α xs uNext < padAppendNat wmV rem (PStep.evalCost α yS sS + 1) := by
          rw [hcost_at uNext]
          split_ifs with hDN hMN
          · have hpos : 0 < padAppendNat wmV rem (PStep.evalCost α yS sS + 1) := by
              have h := padAppendNat_lt_hi (wm := wmV) (a₁ := 0) (b₁ := 0) (by omega : 0 < rem)
                (by simp [bitLen_zero]) hfitS.2
              have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
              rwa [hz] at h
            exact hpos
          · simp only [uNext, fstNat_pairNat, sndNat_pairNat]
            have hnS_min : min nS (evalRelPV1 α PStep.solBound yS) = nS :=
              Nat.min_eq_left (Nat.min_le_right _ _)
            dsimp only [yS] at hnS_min ⊢
            rw [hnS_min]
            exact padAppendNat_lt_lo (a := rem) (Nat.succ_lt_succ hltS) hfitS.2
          · exfalso; apply hMN
            apply (eval_indMidFn α φ t wkBd hφ uNext wΓ ρ).mpr
            simpa only [uNext, fstNat_pairNat, sndNat_pairNat] using hmProp
        rw [hcs_eq, hnext_eq] at hle_opt; omega
      · have hoptS : PStep.IsLocalOpt α yS sS := ⟨Nat.min_le_right _ _, by omega⟩
        have hT_eq : evalRelTerm α ρ t = T := rfl
        have houtS := hS k (fstNat wk) sS (by omega) hmProp.2.2.2 hoptS
        set rawS := PStep.evalProj α yS sS
        set w1 := evalRelPV1 α (relTrimWitnessFn φ) (consEnv (fstNat rawS) (consEnv (k + 1) ρ))
        set w2 := evalRelPV1 α (relTrimAnyFn Δ) (consEnv (sndNat rawS) ρ)
        set wN := pairNat w1 w2
        have htf := htrim_fit rawS (k + 1) (by omega)
        have hokN : RelWitnessSat α (consEnv (k + 1) ρ) φ w1 ∨ RelWitnessAny α ρ Δ w2 := by
          rcases houtS with h1 | h2
          · rw [relWitnessSat_substZeroInPlace] at h1
            have hsuc : evalRelTerm α (consEnv k ρ) (relSuccTerm (.var 0)) = k + 1 := by
              simp [relSuccTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_succFunc,
                consEnv_zero]
            rw [hsuc] at h1
            exact Or.inl (htf.2.1 h1)
          · exact Or.inr (htf.2.2 ((relWitnessAny_map_weaken α k ρ Δ _).mp h2))
        set uNext := pairNat (pairNat (k + 1) (rem - 1)) (pairNat wN 0)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit (k + 1) (rem - 1) wN 0 (by omega) (by omega) htf.1 (by simp [bitLen_zero])
        have hprojS_ev : evalRelPV1 α (.comp PStep.proj
            (Fin.cases
              (relMinFn (relSndFn (relSndFn (.proj 0)))
                (.comp PStep.solBound
                  (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                    (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
              (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
            (consEnv s xs) = rawS := by
          rw [evalRelPV1_comp, hargS]; rfl
        have htr_ev : evalRelPV1 α (.comp (indTrimPairFn φ Δ)
            (Fin.cases
              (.comp PStep.proj
                (Fin.cases
                  (relMinFn (relSndFn (relSndFn (.proj 0)))
                    (.comp PStep.solBound
                      (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                        (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
                  (Fin.cases (relPairFn (relFstFn (relFstFn (relSndFn (.proj 0)))) (.proj 1))
                    (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))))
              (Fin.cases (relSuccFn (relFstFn (relFstFn (.proj 0)))) (fun i => .proj i.succ))))
            (consEnv s xs) = wN := by
          dsimp only [wN, w1, w2]
          rw [evalRelPV1_comp, ← eval_indTrimPairFn α φ Δ rawS (k + 1) wΓ ρ]
          apply congrArg (evalRelPV1 α (indTrimPairFn φ Δ))
          funext j; cases j using Fin.cases with
          | zero => exact hprojS_ev
          | succ q => cases q using Fin.cases with
            | zero =>
                dsimp only [Fin.cases_succ, Fin.cases_zero]
                simp only [evalRelPV1_relSuccFn, evalRelPV1_relFstFn, evalRelPV1_proj,
                  consEnv_zero, k]
                rfl
            | succ _ => rfl
        have hnext_eq : P.evalNext α xs s = uNext := by
          dsimp only [RelPV1PLSInstance.evalNext, P, relPlsIndCompose]
          simp only [evalRelPV1_relIteFn, hdone0, ne_eq, not_true_eq_false, hmid,
            not_false_eq_true, ite_true, ite_false, evalRelPV1_relLtBFn, evalRelPV1_comp, hargS,
            hargNS, RelPV1PLSInstance.eval_costFn, hltS, evalRelPV1_relPairFn, evalRelPV1_relSuccFn,
            evalRelPV1_relPredFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj,
            evalRelPV1_zero, consEnv_zero, htr_ev]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost α xs uNext < padAppendNat wmV rem (PStep.evalCost α yS sS + 1) := by
          rw [hcost_at uNext]
          split_ifs with hDN hMN
          · have h := padAppendNat_lt_hi (wm := wmV) (a₁ := 0) (b₁ := 0) (by omega : 0 < rem)
              (by simp [bitLen_zero]) hfitS.2
            have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
            rwa [hz] at h
          · simp only [uNext, fstNat_pairNat, sndNat_pairNat, wN]
            have hn_fit := hsc_fit (k + 1) w1
              (min 0 (evalRelPV1 α PStep.solBound (consEnv (pairNat w1 wΓ) (consEnv (k + 1) ρ))))
              (by omega)
              (Nat.le_trans (bitLen_mono (by simpa only [wN, fstNat_pairNat] using fstNat_le wN))
                (hwk_cap_bl wN htf.1))
            exact padAppendNat_lt_hi (by omega : rem - 1 < rem) hn_fit.2 hfitS.2
          · exfalso; apply hMN
            apply (eval_indMidFn α φ t wkBd hφ uNext wΓ ρ).mpr
            have hnotDN : ¬ (RelWitnessAny α ρ Δ w2 ∨
                ((k + 1) + (rem - 1) = evalRelTerm α ρ t ∧ rem - 1 = 0 ∧
                  RelWitnessSat α (consEnv (k + 1) ρ) φ w1)) := by
              intro hd
              apply hDN
              apply (eval_indDoneFn α φ Δ t hφ hΔ uNext wΓ ρ).mpr
              simpa only [uNext, wN, fstNat_pairNat, sndNat_pairNat] using hd
            simp only [uNext, wN, fstNat_pairNat, sndNat_pairNat]
            refine ⟨by omega, ?_, htf.1, ?_⟩
            · intro hr0; apply hnotDN
              exact hokN.elim (fun h1 => Or.inr ⟨by omega, hr0, h1⟩) Or.inl
            · exact hokN.elim id (fun h2 => False.elim (hnotDN (Or.inl h2)))
        rw [hcs_eq, hnext_eq] at hle_opt; omega
  · rcases (eval_indDoneFn α φ Δ t hφ hΔ s wΓ ρ).mp hdone0 with hΔw | ⟨hsum, hrem0, hφk⟩
    · exact Or.inr hΔw
    · left
      rw [relWitnessSat_substOne]
      have hkT : fstNat (fstNat s) = evalRelTerm α ρ t := by omega
      simpa only [hkT, wk] using hφk

/-- Uniform polynomial upper bound `relPlsQueryPoly P` on the number of oracle queries issued by
each of `P.solBound`, `P.costBound`, `P.init`, and (at any feasible state `s ≤ P.solBound`) `P.cost`,
`P.next`, and `P.proj`. -/
def relPlsQueryPoly {k : Nat} (P : RelPV1PLSInstance k) : PolyBound :=
  let pSt := (relLenPoly P.solBound).max PolyBound.id
  let q0 := (relQueryPoly P.solBound).max ((relQueryPoly P.costBound).max (relQueryPoly P.init))
  let q1 := ((relQueryPoly P.cost).comp pSt).max
    (((relQueryPoly P.next).comp pSt).max ((relQueryPoly P.proj).comp pSt))
  q0.max q1

/-- Exact query-count bound for every component of `P : RelPV1PLSInstance k` on any feasible state
`s ≤ evalRelPV1 α P.solBound xs`. -/
theorem relPlsQueryPoly_spec {k : Nat} (P : RelPV1PLSInstance k) (α : Oracle)
    (xs : Fin k → Nat) :
    let M := maxBitLen xs
    let B := (relPlsQueryPoly P).eval M
    (evalRelPV1WithQueries P.solBound α xs).2.length ≤ B ∧
    (evalRelPV1WithQueries P.costBound α xs).2.length ≤ B ∧
    (evalRelPV1WithQueries P.init α xs).2.length ≤ B ∧
    (∀ s : Nat, s ≤ evalRelPV1 α P.solBound xs →
      (evalRelPV1WithQueries P.cost α (consEnv s xs)).2.length ≤ B ∧
      (evalRelPV1WithQueries P.next α (consEnv s xs)).2.length ≤ B ∧
      (evalRelPV1WithQueries P.proj α (consEnv s xs)).2.length ≤ B) := by
  intro M B
  let pSt := (relLenPoly P.solBound).max PolyBound.id
  let q0 := (relQueryPoly P.solBound).max ((relQueryPoly P.costBound).max (relQueryPoly P.init))
  let q1 := ((relQueryPoly P.cost).comp pSt).max
    (((relQueryPoly P.next).comp pSt).max ((relQueryPoly P.proj).comp pSt))
  have hq0 : q0.eval M ≤ B := PolyBound.le_eval_max_left q0 q1 M
  have hq1 : q1.eval M ≤ B := PolyBound.le_eval_max_right q0 q1 M
  have hsB : (evalRelPV1WithQueries P.solBound α xs).2.length ≤ B :=
    Nat.le_trans (relPV1_query_count_bound α P.solBound xs)
      (Nat.le_trans (PolyBound.le_eval_max_left _ _ M) hq0)
  have hcB : (evalRelPV1WithQueries P.costBound α xs).2.length ≤ B :=
    Nat.le_trans (relPV1_query_count_bound α P.costBound xs)
      (Nat.le_trans (PolyBound.le_eval_max_left _ _ M)
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hq0))
  have hiB : (evalRelPV1WithQueries P.init α xs).2.length ≤ B :=
    Nat.le_trans (relPV1_query_count_bound α P.init xs)
      (Nat.le_trans (PolyBound.le_eval_max_right _ _ M)
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hq0))
  refine ⟨hsB, hcB, hiB, fun s hs => ?_⟩
  have hmb : maxBitLen (consEnv s xs) ≤ pSt.eval M := by
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hs) (relPV1_poly_bitLen α P.solBound xs))
        (PolyBound.le_eval_max_left _ _ M),
       Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
        (PolyBound.le_eval_max_right _ _ M)⟩
  have hst : ∀ f : RelPV1Func (k + 1),
      (evalRelPV1WithQueries f α (consEnv s xs)).2.length ≤ ((relQueryPoly f).comp pSt).eval M :=
    fun f => Nat.le_trans (relPV1_query_count_bound α f (consEnv s xs))
      (Nat.le_trans ((relQueryPoly f).eval_mono hmb) (PolyBound.le_eval_comp _ _ M))
  exact ⟨Nat.le_trans (hst P.cost) (Nat.le_trans (PolyBound.le_eval_max_left _ _ M) hq1),
    Nat.le_trans (hst P.next)
      (Nat.le_trans (PolyBound.le_eval_max_left _ _ M)
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hq1)),
    Nat.le_trans (hst P.proj)
      (Nat.le_trans (PolyBound.le_eval_max_right _ _ M)
        (Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hq1))⟩

/-! ## Section 2: Constructive 25-Rule `T¹₂(α)` Sequent Witnessing (`t12AlphaPLSExtractor`) -/

private theorem relWitnessSat_neg_loc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} (w : Nat) (h : IsRelSigma0b φ = false) :
    RelWitnessSat α ρ φ w ↔ RelWitnessSatStrict α ρ φ w := by
  cases φ with
  | bot | top | eq _ _ | le _ _ => exact Bool.noConfusion h
  | neg ψ =>
      have h' : IsRelSigma0b ψ = false := h
      simp [RelWitnessSat, RelWitnessSatStrict, h']
  | conj _ _ | disj _ _ | impl _ _ | exSharp _ _ | allSharp _ _ =>
      simp [RelWitnessSat, RelWitnessSatStrict, h]
  | exB _ _ | allB _ _ => rfl

private theorem relWitnessSat_conj_loc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : RelBussForm ctx) (w : Nat) :
    RelWitnessSat α ρ (.conj φ ψ) w ↔
      RelWitnessSat α ρ φ (fstNat w) ∧ RelWitnessSat α ρ ψ (sndNat w) := by
  by_cases h0 : IsRelSigma0b (.conj φ ψ) = true
  · have hφ : IsRelSigma0b φ = true := (Bool.and_eq_true _ _ |>.mp h0).1
    have hψ : IsRelSigma0b ψ = true := (Bool.and_eq_true _ _ |>.mp h0).2
    rw [relWitnessSat_pos α ρ w h0, relWitnessSat_pos α ρ (fstNat w) hφ,
      relWitnessSat_pos α ρ (sndNat w) hψ]
    rfl
  · rw [relWitnessSat_neg_loc α ρ w (Bool.eq_false_iff.mpr h0)]; rfl

private theorem relWitnessSat_disj_loc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : RelBussForm ctx) (w : Nat) :
    RelWitnessSat α ρ (.disj φ ψ) w ↔
      RelWitnessSat α ρ φ (fstNat w) ∨ RelWitnessSat α ρ ψ (sndNat w) := by
  by_cases h0 : IsRelSigma0b (.disj φ ψ) = true
  · have hφ : IsRelSigma0b φ = true := (Bool.and_eq_true _ _ |>.mp h0).1
    have hψ : IsRelSigma0b ψ = true := (Bool.and_eq_true _ _ |>.mp h0).2
    rw [relWitnessSat_pos α ρ w h0, relWitnessSat_pos α ρ (fstNat w) hφ,
      relWitnessSat_pos α ρ (sndNat w) hψ]
    rfl
  · rw [relWitnessSat_neg_loc α ρ w (Bool.eq_false_iff.mpr h0)]; rfl

private theorem relWitnessSat_impl_loc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ ψ : RelBussForm ctx} (hφ : IsRelSigma0b φ = true) (w : Nat) :
    RelWitnessSat α ρ (.impl φ ψ) w ↔ (RelSat α ρ φ → RelWitnessSat α ρ ψ w) := by
  by_cases hψ : IsRelSigma0b ψ = true
  · have h0 : IsRelSigma0b (.impl φ ψ) = true := Bool.and_eq_true _ _ |>.mpr ⟨hφ, hψ⟩
    rw [relWitnessSat_pos α ρ w h0, relWitnessSat_pos α ρ w hψ]; rfl
  · have h0f : IsRelSigma0b (.impl φ ψ) = false := by
      simp [IsRelSigma0b, hφ, Bool.eq_false_iff.mpr hψ]
    rw [relWitnessSat_neg_loc α ρ w h0f]; rfl

private theorem relWitnessSat_allSharp_loc (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (u : RelPV1Term ctx) (χ : RelBussForm (ctx + 1)) (w : Nat) :
    RelWitnessSat α ρ (.allSharp u χ) w ↔
      ∀ y ≤ bitLen (evalRelTerm α ρ u), RelWitnessSat α (consEnv y ρ) χ (seqGetNat w y) := by
  by_cases h0 : IsRelSigma0b χ = true
  · have h0' : IsRelSigma0b (.allSharp u χ) = true := h0
    rw [relWitnessSat_pos α ρ w h0']
    simp only [RelSat]
    exact ⟨fun h y hy => (relWitnessSat_pos α (consEnv y ρ) _ h0).mpr (h y hy),
      fun h y hy => (relWitnessSat_pos α (consEnv y ρ) _ h0).mp (h y hy)⟩
  · have h0f : IsRelSigma0b (.allSharp u χ) = false := Bool.eq_false_iff.mpr h0
    rw [relWitnessSat_neg_loc α ρ w h0f]; rfl

private def plsLookupWitness {ctx : Nat} (φ : RelBussForm ctx) :
    List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | ψ :: Γ =>
      if φ = ψ then relFstFn (.proj 0)
      else .comp (plsLookupWitness φ Γ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))

private theorem plsLookupWitness_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) :
    ∀ (Γ : List (RelBussForm ctx)) (w : Nat),
      φ ∈ Γ → RelWitnessAll α ρ Γ w →
      RelWitnessSat α ρ φ (evalRelPV1 α (plsLookupWitness φ Γ) (consEnv w ρ))
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | ψ :: Γ, w, hmem, hw => by
      simp only [plsLookupWitness]
      by_cases heq : φ = ψ
      · subst heq
        simp only [↓reduceIte, evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
        exact hw.1
      · simp only [heq, ↓reduceIte, evalRelPV1_comp_cons_succ, evalRelPV1_relSndFn,
          evalRelPV1_proj, consEnv_zero]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (heq rfl)
        · exact plsLookupWitness_spec α ρ φ Γ (sndNat w) hmem' hw.2

private def plsInjectWitness {ctx : Nat} (φ : RelBussForm ctx) (vFn : RelPV1Func (ctx + 1)) :
    List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [] => .zero (ctx + 1)
  | ψ :: Δ =>
      if φ = ψ then relPairFn vFn (.zero (ctx + 1))
      else relPairFn (.zero (ctx + 1)) (plsInjectWitness φ vFn Δ)

private theorem plsInjectWitness_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : RelBussForm ctx) (vFn : RelPV1Func (ctx + 1)) :
    ∀ (Δ : List (RelBussForm ctx)) (w : Nat),
      φ ∈ Δ → RelWitnessSat α ρ φ (evalRelPV1 α vFn (consEnv w ρ)) →
      RelWitnessAny α ρ Δ (evalRelPV1 α (plsInjectWitness φ vFn Δ) (consEnv w ρ))
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | ψ :: Δ, w, hmem, hv => by
      simp only [plsInjectWitness]
      by_cases heq : φ = ψ
      · subst heq
        simp only [↓reduceIte, evalRelPV1_relPairFn, RelWitnessAny, fstNat_pairNat]
        exact Or.inl hv
      · simp only [heq, ↓reduceIte, evalRelPV1_relPairFn, RelWitnessAny, sndNat_pairNat]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (heq rfl)
        · exact Or.inr (plsInjectWitness_spec α ρ φ vFn Δ w hmem' hv)

private def plsPermAllFn {ctx : Nat} :
    List (RelBussForm ctx) → List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | [], _ => .zero (ctx + 1)
  | φ :: Γ₁, Γ₂ => relPairFn (plsLookupWitness φ Γ₂) (plsPermAllFn Γ₁ Γ₂)

private theorem plsPermAllFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Γ₁ Γ₂ : List (RelBussForm ctx)) (w : Nat),
      (∀ φ ∈ Γ₁, φ ∈ Γ₂) → RelWitnessAll α ρ Γ₂ w →
      RelWitnessAll α ρ Γ₁ (evalRelPV1 α (plsPermAllFn Γ₁ Γ₂) (consEnv w ρ))
  | [], _, _, _, _ => trivial
  | φ :: Γ₁, Γ₂, w, hsub, hw => by
      simp only [plsPermAllFn, evalRelPV1_relPairFn, RelWitnessAll, fstNat_pairNat, sndNat_pairNat]
      exact ⟨plsLookupWitness_spec α ρ φ Γ₂ w (hsub φ List.mem_cons_self) hw,
        plsPermAllFn_spec α ρ Γ₁ Γ₂ w (fun ψ hm => hsub ψ (.tail _ hm)) hw⟩

private def plsPermAnyFn {ctx : Nat} (Δ₁ Δ₂ : List (RelBussForm ctx)) : RelPV1Func (ctx + 1) :=
  match Δ₁ with
  | [] => .zero (ctx + 1)
  | φ :: Δ₁' =>
      relIteFn
        (.comp (relWitnessCheckFn φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (plsInjectWitness φ (relFstFn (.proj 0)) Δ₂)
        (.comp (plsPermAnyFn Δ₁' Δ₂) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))

private theorem plsPermAnyFn_spec (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ₁ Δ₂ : List (RelBussForm ctx)) (w : Nat),
      AllRelSigma1b Δ₁ → (∀ φ ∈ Δ₁, φ ∈ Δ₂) → RelWitnessAny α ρ Δ₁ w →
      RelWitnessAny α ρ Δ₂ (evalRelPV1 α (plsPermAnyFn Δ₁ Δ₂) (consEnv w ρ))
  | [], _, _, _, _, h => False.elim h
  | φ :: Δ₁, Δ₂, w, hΔ, hsub, hor => by
      have hφ : IsRelSigma1b φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllRelSigma1b Δ₁ := fun ψ hm => hΔ ψ (.tail _ hm)
      have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat w) hφ
      simp only [plsPermAnyFn, evalRelPV1_relIteFn, evalRelPV1_comp_cons_succ,
        evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
      by_cases hc : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat w) ρ) = 0
      · simp only [hc, ↓reduceIte]
        rcases hor with hw1 | hw2
        · have := hchk.2.mpr hw1; omega
        · exact plsPermAnyFn_spec α ρ Δ₁ Δ₂ (sndNat w) hΔ' (fun ψ hm => hsub ψ (.tail _ hm)) hw2
      · have hc1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat w) ρ) = 1 := by
          have := hchk.1; omega
        simp only [hc, ↓reduceIte]
        exact plsInjectWitness_spec α ρ φ (relFstFn (.proj 0)) Δ₂ w
          (hsub φ List.mem_cons_self) (by simpa using hchk.2.mp hc1)

private theorem allSigma1b_tail {ctx : Nat} {φ : RelBussForm ctx} {Γ : List (RelBussForm ctx)}
    (hΓ : AllRelSigma1b (φ :: Γ)) : AllRelSigma1b Γ :=
  fun ψ hm => hΓ ψ (.tail _ hm)

private theorem allSigma1b_perm {ctx : Nat} {Γ₁ Γ₂ : List (RelBussForm ctx)}
    (hp : List.Perm Γ₁ Γ₂) (hΓ₂ : AllRelSigma1b Γ₂) : AllRelSigma1b Γ₁ :=
  fun ψ hm => hΓ₂ ψ (hp.mem_iff.mp hm)

private theorem allSigma1b_cons {ctx : Nat} {φ : RelBussForm ctx} {Γ : List (RelBussForm ctx)}
    (hφ : IsRelSigma1b φ = true) (hΓ : AllRelSigma1b Γ) : AllRelSigma1b (φ :: Γ) := by
  intro χ hm
  rcases List.mem_cons.mp hm with rfl | hm'
  · exact hφ
  · exact hΓ χ hm'

private theorem allSigma1b_cons2 {ctx : Nat} {φ ψ : RelBussForm ctx}
    {Γ : List (RelBussForm ctx)} (hφ : IsRelSigma1b φ = true) (hψ : IsRelSigma1b ψ = true)
    (hΓ : AllRelSigma1b Γ) : AllRelSigma1b (φ :: ψ :: Γ) :=
  allSigma1b_cons hφ (allSigma1b_cons hψ hΓ)

private theorem allSigma1b_map_weaken {ctx : Nat} {Γ : List (RelBussForm ctx)}
    (hΓ : AllRelSigma1b Γ) : AllRelSigma1b (Γ.map weakenRelForm) := by
  intro χ hm
  rcases List.mem_map.mp hm with ⟨ψ, hψ, rfl⟩
  rw [weakenRelForm, isRelSigma1b_rename]
  exact hΓ ψ hψ

private theorem relProofDepth_pos_loc :
    ∀ {sys : RelProofSys} {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : RelProof sys ctx Γ Δ),
      1 ≤ relProofDepth π :=
  fun {sys} {ctx} {Γ} {Δ} π =>
    @RelProof.rec sys (fun _ _ _ π => 1 ≤ relProofDepth π)
      (fun _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      (fun _ _ _ _ _ _ _ => Nat.le_add_left 1 _)
      ctx Γ Δ π

/-- Uniform `PLS^α` sequent witnessing predicate: `P : RelPV1PLSInstance (ctx + 1)` witnesses
`Γ ⊢ Δ` when every local optimum of `P` on `(consEnv wΓ ρ)` projects to a `RelWitnessAny α ρ Δ`
witness whenever `wΓ` witnesses `Γ`. -/
def IsRelPLSSeqWitness {ctx : Nat} (Γ Δ : List (RelBussForm ctx))
    (P : RelPV1PLSInstance (ctx + 1)) : Prop :=
  ∀ (α : Oracle) (ρ : Fin ctx → Nat) (wΓ s : Nat),
    RelWitnessAll α ρ Γ wΓ →
    P.IsLocalOpt α (consEnv wΓ ρ) s →
    RelWitnessAny α ρ Δ (P.evalProj α (consEnv wΓ ρ) s)

private theorem mapOpt {k : Nat} {g : RelPV1Func (k + 1)} {P : RelPV1PLSInstance k}
    {α : Oracle} {xs : Fin k → Nat} {s : Nat}
    (hopt : (relPlsMap g P).IsLocalOpt α xs s) :
    P.IsLocalOpt α xs s ∧
    (relPlsMap g P).evalProj α xs s = evalRelPV1 α g (consEnv (P.evalProj α xs s) xs) :=
  ⟨(relPlsMap_spec g P α xs s).1.mp hopt, (relPlsMap_spec g P α xs s).2⟩

private theorem precompOpt {k m : Nat} {args : Fin m → RelPV1Func k} {P : RelPV1PLSInstance m}
    {α : Oracle} {xs : Fin k → Nat} {s : Nat}
    (hopt : (relPlsPrecomp args P).IsLocalOpt α xs s) :
    P.IsLocalOpt α (fun j => evalRelPV1 α (args j) xs) s ∧
    (relPlsPrecomp args P).evalProj α xs s = P.evalProj α (fun j => evalRelPV1 α (args j) xs) s :=
  ⟨(relPlsPrecomp_spec args P α xs s).1.mp hopt, (relPlsPrecomp_spec args P α xs s).2⟩

private theorem branchOptPos {k : Nat} {cnd : RelPV1Func k} {P₁ P₂ : RelPV1PLSInstance k}
    {α : Oracle} {xs : Fin k → Nat} {s : Nat} (hne : evalRelPV1 α cnd xs ≠ 0)
    (hopt : (relPlsBranch cnd P₁ P₂).IsLocalOpt α xs s) :
    P₁.IsLocalOpt α xs s ∧ (relPlsBranch cnd P₁ P₂).evalProj α xs s = P₁.evalProj α xs s :=
  ⟨((relPlsBranch_spec cnd P₁ P₂ α xs s).1 hne).1.mp hopt,
   ((relPlsBranch_spec cnd P₁ P₂ α xs s).1 hne).2⟩

private theorem branchOptZero {k : Nat} {cnd : RelPV1Func k} {P₁ P₂ : RelPV1PLSInstance k}
    {α : Oracle} {xs : Fin k → Nat} {s : Nat} (h0 : evalRelPV1 α cnd xs = 0)
    (hopt : (relPlsBranch cnd P₁ P₂).IsLocalOpt α xs s) :
    P₂.IsLocalOpt α xs s ∧ (relPlsBranch cnd P₁ P₂).evalProj α xs s = P₂.evalProj α xs s :=
  ⟨((relPlsBranch_spec cnd P₁ P₂ α xs s).2 h0).1.mp hopt,
   ((relPlsBranch_spec cnd P₁ P₂ α xs s).2 h0).2⟩

private theorem seqOpt {k : Nat} {P₁ : RelPV1PLSInstance k} {P₂ : RelPV1PLSInstance (k + 1)}
    {α : Oracle} {xs : Fin k → Nat} {s : Nat}
    (hopt : (relPlsSeqCompose P₁ P₂).IsLocalOpt α xs s) :
    ∃ s₁ s₂ : Nat,
      P₁.IsLocalOpt α xs s₁ ∧
      P₂.IsLocalOpt α (consEnv (P₁.evalProj α xs s₁) xs) s₂ ∧
      (relPlsSeqCompose P₁ P₂).evalProj α xs s =
        pairNat (P₁.evalProj α xs s₁) (P₂.evalProj α (consEnv (P₁.evalProj α xs s₁) xs) s₂) :=
  relPlsSeqCompose_spec P₁ P₂ α xs s hopt

private def plsConjR {ctx : Nat} (φ ψ : RelBussForm ctx)
    (P₁ P₂ : RelPV1PLSInstance (ctx + 1)) : RelPV1PLSInstance (ctx + 1) :=
  let y1 := relFstFn (.proj 0)
  let y2 := relSndFn (.proj 0)
  let c1 := .comp (relWitnessCheckFn φ) (Fin.cases (relFstFn y1) (fun i => .proj i.succ.succ))
  let c2 := .comp (relWitnessCheckFn ψ) (Fin.cases (relFstFn y2) (fun i => .proj i.succ.succ))
  let g : RelPV1Func (ctx + 2) :=
    relIteFn c1
      (relIteFn c2
        (relPairFn (relPairFn (relFstFn y1) (relFstFn y2)) (relSndFn y1))
        (relPairFn (.zero (ctx + 2)) (relSndFn y2)))
      (relPairFn (.zero (ctx + 2)) (relSndFn y1))
  relPlsMap g (relPlsSeqCompose P₁ (relPlsPrecomp (fun i => .proj i.succ) P₂))

private theorem plsConjR_spec {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {φ ψ : RelBussForm ctx} (hφ : IsRelSigma1b φ = true) (hψ : IsRelSigma1b ψ = true)
    {P₁ P₂ : RelPV1PLSInstance (ctx + 1)}
    (h1 : IsRelPLSSeqWitness Γ (φ :: Δ) P₁) (h2 : IsRelPLSSeqWitness Γ (ψ :: Δ) P₂) :
    IsRelPLSSeqWitness Γ (.conj φ ψ :: Δ) (plsConjR φ ψ P₁ P₂) := by
  intro α ρ wΓ s hwΓ hopt
  dsimp only [plsConjR] at hopt ⊢
  obtain ⟨ho_seq, hproj_m⟩ := mapOpt hopt
  obtain ⟨s₁, s₂, ho1, ho2, hproj_s⟩ := seqOpt ho_seq
  set v1 := P₁.evalProj α (consEnv wΓ ρ) s₁
  obtain ⟨ho2', hproj_p⟩ := precompOpt ho2
  have hxs2 : (fun j : Fin (ctx + 1) => evalRelPV1 α (.proj j.succ) (consEnv v1 (consEnv wΓ ρ))) =
      consEnv wΓ ρ := by funext j; rfl
  rw [hxs2] at ho2' hproj_p
  have hr1 := h1 α ρ wΓ s₁ hwΓ ho1
  have hr2 := h2 α ρ wΓ s₂ hwΓ ho2'
  rw [hproj_m, hproj_s, hproj_p]
  set v2 := P₂.evalProj α (consEnv wΓ ρ) s₂
  have hc1 := evalRelPV1_relWitnessCheckFn α ρ (fstNat v1) hφ
  have hc2 := evalRelPV1_relWitnessCheckFn α ρ (fstNat v2) hψ
  have ha1 : evalRelPV1 α (.comp (relWitnessCheckFn φ)
      (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))
      (consEnv (pairNat v1 v2) (consEnv wΓ ρ)) =
      evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat v1) ρ) := by
    rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relFstFn, consEnv_zero]
    | succ _ => rfl
  have ha2 : evalRelPV1 α (.comp (relWitnessCheckFn ψ)
      (Fin.cases (relFstFn (relSndFn (.proj 0))) (fun i => .proj i.succ.succ)))
      (consEnv (pairNat v1 v2) (consEnv wΓ ρ)) =
      evalRelPV1 α (relWitnessCheckFn ψ) (consEnv (fstNat v2) ρ) := by
    rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relFstFn, evalRelPV1_relSndFn, consEnv_zero]
    | succ _ => rfl
  simp only [evalRelPV1_relIteFn, ha1, ha2, evalRelPV1_relPairFn, evalRelPV1_relFstFn,
    evalRelPV1_relSndFn, evalRelPV1_proj, evalRelPV1_zero, consEnv_zero, fstNat_pairNat,
    sndNat_pairNat]
  by_cases h10 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat v1) ρ) = 0
  · simp only [h10, ↓reduceIte, RelWitnessAny, sndNat_pairNat]
    rcases hr1 with hw1 | hΔ1
    · have := hc1.2.mpr hw1; omega
    · exact Or.inr hΔ1
  · have h11 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat v1) ρ) = 1 := by
      have := hc1.1; omega
    simp only [h10, ↓reduceIte]
    by_cases h20 : evalRelPV1 α (relWitnessCheckFn ψ) (consEnv (fstNat v2) ρ) = 0
    · simp only [h20, ↓reduceIte, RelWitnessAny, sndNat_pairNat]
      rcases hr2 with hw2 | hΔ2
      · have := hc2.2.mpr hw2; omega
      · exact Or.inr hΔ2
    · have h21 : evalRelPV1 α (relWitnessCheckFn ψ) (consEnv (fstNat v2) ρ) = 1 := by
        have := hc2.1; omega
      simp only [h20, ↓reduceIte, RelWitnessAny, relWitnessSat_conj_loc, fstNat_pairNat,
        sndNat_pairNat]
      exact Or.inl ⟨hc1.2.mp h11, hc2.2.mp h21⟩

private def plsCut {ctx : Nat} (χ : RelBussForm ctx)
    (P₁ P₂ : RelPV1PLSInstance (ctx + 1)) : RelPV1PLSInstance (ctx + 1) :=
  let P₂' : RelPV1PLSInstance (ctx + 2) :=
    relPlsPrecomp (Fin.cases (relPairFn (relFstFn (.proj 0)) (.proj 1)) (fun i => .proj i.succ.succ)) P₂
  let y1 := relFstFn (.proj 0)
  let y2 := relSndFn (.proj 0)
  let c := .comp (relWitnessCheckFn χ) (Fin.cases (relFstFn y1) (fun i => .proj i.succ.succ))
  relPlsMap (relIteFn c y2 (relSndFn y1)) (relPlsSeqCompose P₁ P₂')

private theorem plsCut_spec {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {χ : RelBussForm ctx} (hχ : IsRelSigma1b χ = true)
    {P₁ P₂ : RelPV1PLSInstance (ctx + 1)}
    (h1 : IsRelPLSSeqWitness Γ (χ :: Δ) P₁) (h2 : IsRelPLSSeqWitness (χ :: Γ) Δ P₂) :
    IsRelPLSSeqWitness Γ Δ (plsCut χ P₁ P₂) := by
  intro α ρ wΓ s hwΓ hopt
  dsimp only [plsCut] at hopt ⊢
  obtain ⟨ho_seq, hproj_m⟩ := mapOpt hopt
  obtain ⟨s₁, s₂, ho1, ho2, hproj_s⟩ := seqOpt ho_seq
  set v1 := P₁.evalProj α (consEnv wΓ ρ) s₁
  obtain ⟨ho2', hproj_p⟩ := precompOpt ho2
  have harg2 : (fun j => evalRelPV1 α
      (Fin.cases (relPairFn (relFstFn (.proj 0)) (.proj 1)) (fun i => .proj i.succ.succ) j)
      (consEnv v1 (consEnv wΓ ρ))) = consEnv (pairNat (fstNat v1) wΓ) ρ := by
    funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relPairFn, evalRelPV1_relFstFn]; rfl
    | succ _ => rfl
  have hr1 := h1 α ρ wΓ s₁ hwΓ ho1
  have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat v1) hχ
  rw [hproj_m, hproj_s, hproj_p, harg2]
  have hac : evalRelPV1 α (.comp (relWitnessCheckFn χ)
      (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ.succ)))
      (consEnv (pairNat v1 (P₂.evalProj α (consEnv (pairNat (fstNat v1) wΓ) ρ) s₂))
        (consEnv wΓ ρ)) =
      evalRelPV1 α (relWitnessCheckFn χ) (consEnv (fstNat v1) ρ) := by
    rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
    | zero => simp [evalRelPV1_relFstFn, consEnv_zero]
    | succ _ => rfl
  simp only [evalRelPV1_relIteFn, hac, evalRelPV1_relSndFn, evalRelPV1_relFstFn, evalRelPV1_proj,
    consEnv_zero, fstNat_pairNat, sndNat_pairNat]
  by_cases hc : evalRelPV1 α (relWitnessCheckFn χ) (consEnv (fstNat v1) ρ) = 0
  · simp only [hc, ↓reduceIte]
    rcases hr1 with hcut | hΔ1
    · have := hchk.2.mpr hcut; omega
    · exact hΔ1
  · have hc1 : evalRelPV1 α (relWitnessCheckFn χ) (consEnv (fstNat v1) ρ) = 1 := by
      have := hchk.1; omega
    simp only [hc, ↓reduceIte]
    exact h2 α ρ (pairNat (fstNat v1) wΓ) s₂
      ⟨by rw [fstNat_pairNat]; exact hchk.2.mp hc1, by rw [sndNat_pairNat]; exact hwΓ⟩
      (by rwa [harg2] at ho2')

private def plsAllSharpR {ctx : Nat} (Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) (P : RelPV1PLSInstance (ctx + 2)) : RelPV1PLSInstance (ctx + 1) :=
  let shift1 : Fin (ctx + 1) → Fin (ctx + 2) := Fin.cases 0 (fun j => j.succ.succ)
  let ψ : RelBussForm (ctx + 1) := .allSharp (.var 0) (φ.rename shift1)
  let p0 := (relWitBoundPoly φ).comp ((PolyBound.const 0).max PolyBound.id)
  let wm0 : RelPV1Func (ctx + 2) := .comp (relPolyBoundFn ctx p0) (fun i => .proj i.succ.succ)
  let ent0 : RelPV1Func (ctx + 3) :=
    .comp (relTrimWitnessFn φ)
      (Fin.cases (relFstFn (.proj 1)) (Fin.cases (.zero (ctx + 3)) (fun i => .proj i.succ.succ.succ)))
  let PBase := relPlsMap (relPairFn (relBuildSeqFunc (.zero (ctx + 2)) wm0 ent0) (relSndFn (.proj 0)))
    (relPlsPrecomp (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
      (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ))) P)
  let yNext2 : RelPV1Func (ctx + 2) := relBitLenFn (relSuccFn (.proj 1))
  let kPlus1 : RelPV1Func (ctx + 3) := relSuccFn (.proj 2)
  let pS := (relWitBoundPoly φ).comp ((PolyBound.id.add (PolyBound.const 1)).max PolyBound.id)
  let wmS : RelPV1Func (ctx + 3) :=
    .comp (relPolyBoundFn (ctx + 1) pS) (Fin.cases kPlus1 (fun i => .proj i.succ.succ.succ))
  let isLast : RelPV1Func (ctx + 4) := relEqBFn (.proj 0) (relBitLenFn (relSuccFn (.proj 3)))
  let rawVal : RelPV1Func (ctx + 4) :=
    relIteFn isLast (relFstFn (.proj 1)) (relSeqGetFn (relFstFn (.proj 2)) (.proj 0))
  let entryS : RelPV1Func (ctx + 4) :=
    .comp (relTrimWitnessFn φ)
      (Fin.cases rawVal (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))
  let PStep := relPlsMap (relPairFn (relBuildSeqFunc kPlus1 wmS entryS) (relSndFn (.proj 0)))
    (relPlsPrecomp (Fin.cases (relPairFn (.zero (ctx + 2)) (relSndFn (.proj 0)))
      (Fin.cases yNext2 (fun i => .proj i.succ.succ))) P)
  relPlsIndCompose ψ Δ t PBase PStep

@[simp] private theorem consEnv_one {n : Nat} (a b : Nat) (xs : Fin n → Nat) :
    consEnv a (consEnv b xs) 1 = b := by
  have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := Fin.ext (by simp)
  rw [h1, consEnv_succ, consEnv_zero]

@[simp] private theorem consEnv_two {n : Nat} (a b c : Nat) (xs : Fin n → Nat) :
    consEnv a (consEnv b (consEnv c xs)) 2 = c := by
  have h2 : (2 : Fin (n + 3)) = (1 : Fin (n + 2)).succ :=
    Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < n + 3),
      Nat.mod_eq_of_lt (by omega : 1 < n + 2)])
  rw [h2, consEnv_succ, consEnv_one]

@[simp] private theorem consEnv_three {n : Nat} (a b c d : Nat) (xs : Fin n → Nat) :
    consEnv a (consEnv b (consEnv c (consEnv d xs))) 3 = d := by
  have h3 : (3 : Fin (n + 4)) = (2 : Fin (n + 3)).succ :=
    Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 3 < n + 4),
      Nat.mod_eq_of_lt (by omega : 2 < n + 3)])
  rw [h3, consEnv_succ, consEnv_two]

@[simp] private theorem finCases_one {n : Nat} {α : Sort _} (a : α) (b : Fin (n + 1) → α) :
    Fin.cases a b 1 = b 0 := by
  have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := Fin.ext (by simp)
  rw [h1, Fin.cases_succ]

private theorem plsAllSharpR_spec {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (hφ : IsRelSigma1b φ = true) (hΔ : AllRelSigma1b Δ)
    {P : RelPV1PLSInstance (ctx + 2)}
    (hP : IsRelPLSSeqWitness
      (.le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: Γ.map weakenRelForm)
      (φ :: Δ.map weakenRelForm) P) :
    IsRelPLSSeqWitness Γ (.allSharp t φ :: Δ) (plsAllSharpR Δ t φ P) := by
  intro α ρ wΓ s hwΓ hopt
  let shift1 : Fin (ctx + 1) → Fin (ctx + 2) := Fin.cases 0 (fun j => j.succ.succ)
  let ψ : RelBussForm (ctx + 1) := .allSharp (.var 0) (φ.rename shift1)
  have hψ_sig : IsRelSigma1b ψ = true := by
    change IsRelSigma1b (φ.rename shift1) = true
    rw [isRelSigma1b_rename]; exact hφ
  have hψ_wit : ∀ (k w : Nat),
      RelWitnessSat α (consEnv k ρ) ψ w ↔
      ∀ y ≤ bitLen k, RelWitnessSat α (consEnv y ρ) φ (seqGetNat w y) := by
    intro k w
    rw [relWitnessSat_allSharp_loc α (consEnv k ρ) (.var 0) (φ.rename shift1) w]
    have hv0 : evalRelTerm α (consEnv k ρ) (.var 0) = k := rfl
    rw [hv0]
    constructor
    · intro h y hy
      have h' := (relWitnessSat_rename α shift1 (consEnv y (consEnv k ρ)) φ (seqGetNat w y)).mp (h y hy)
      have hfn : (fun i => consEnv y (consEnv k ρ) (shift1 i)) = consEnv y ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hfn] at h'
    · intro h y hy
      apply (relWitnessSat_rename α shift1 (consEnv y (consEnv k ρ)) φ (seqGetNat w y)).mpr
      have hfn : (fun i => consEnv y (consEnv k ρ) (shift1 i)) = consEnv y ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hfn]; exact h y hy
  dsimp only [plsAllSharpR] at hopt ⊢
  have hfin := relPlsIndCompose_spec α ψ Δ t hψ_sig hΔ _ _ ρ wΓ
    (fun s0 ho0 => ?_) (fun k wH sk hkle hwH hos => ?_) s hopt
  · rcases hfin with hψt | hΔw
    · left
      rw [relWitnessSat_substOne, hψ_wit] at hψt
      exact (relWitnessSat_allSharp_loc α ρ t φ _).mpr hψt
    · exact Or.inr hΔw
  · -- Base (`k = 0`)
    obtain ⟨ho0_p, hproj_m⟩ := mapOpt ho0
    obtain ⟨ho0_P, hproj_p⟩ := precompOpt ho0_p
    have ha : (fun j => evalRelPV1 α
        (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
          (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)) j) (consEnv wΓ ρ)) =
        consEnv (pairNat 0 wΓ) (consEnv 0 ρ) := by
      funext j; cases j using Fin.cases with
      | zero => simp [evalRelPV1_relPairFn]
      | succ q => cases q using Fin.cases <;> rfl
    have hout := hP α (consEnv 0 ρ) (pairNat 0 wΓ) s0
      ⟨by rw [fstNat_pairNat]
          exact (relWitnessSat_pos α (consEnv 0 ρ) 0 rfl).mpr (Nat.zero_le _),
       by rw [sndNat_pairNat]; exact (relWitnessAll_map_weaken α 0 ρ Γ wΓ).mpr hwΓ⟩
      (by rwa [ha] at ho0_P)
    rw [hproj_m, hproj_p, ha]
    set y0 := P.evalProj α (consEnv (pairNat 0 wΓ) (consEnv 0 ρ)) s0
    simp only [evalRelPV1_relPairFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
      RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
    rcases hout with hφ0 | hΔ0
    · left
      rw [relWitnessSat_substOne, show evalRelTerm α ρ relZeroTerm = 0 from rfl, hψ_wit]
      intro y hy
      have hy0 : y = 0 := by simpa [bitLen_zero] using hy
      subst hy0
      let p0 := (relWitBoundPoly φ).comp ((PolyBound.const 0).max PolyBound.id)
      let wm0 : RelPV1Func (ctx + 2) := .comp (relPolyBoundFn ctx p0) (fun i => .proj i.succ.succ)
      let ent0 : RelPV1Func (ctx + 3) :=
        .comp (relTrimWitnessFn φ)
          (Fin.cases (relFstFn (.proj 1))
            (Fin.cases (.zero (ctx + 3)) (fun i => .proj i.succ.succ.succ)))
      have hent0 : evalRelPV1 α ent0 (consEnv 0 (consEnv y0 (consEnv wΓ ρ))) =
          evalRelPV1 α (relTrimWitnessFn φ) (consEnv (fstNat y0) (consEnv 0 ρ)) := by
        dsimp only [ent0]; rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
        | zero => simp [evalRelPV1_relFstFn]
        | succ q => cases q using Fin.cases <;> rfl
      have hwm0 : evalRelPV1 α wm0 (consEnv y0 (consEnv wΓ ρ)) =
          evalRelPV1 α (relPolyBoundFn ctx p0) ρ := by
        dsimp only [wm0]; rw [evalRelPV1_comp]; rfl
      have htr0 := relTrimWitnessFn_spec α (consEnv 0 ρ) (fstNat y0) hφ
      have hfit0 : bitLen (evalRelPV1 α ent0 (consEnv 0 (consEnv y0 (consEnv wΓ ρ)))) ≤
          bitLen (evalRelPV1 α wm0 (consEnv y0 (consEnv wΓ ρ))) := by
        rw [hent0, hwm0]
        apply bitLen_mono; apply le_evalRelPV1_polyBoundFn_of_bitLen α p0
        have hmb : maxBitLen (consEnv 0 ρ) ≤ ((PolyBound.const 0).max PolyBound.id).eval (maxBitLen ρ) := by
          rw [maxBitLen_consEnv, bitLen_zero]
          exact Nat.max_le.mpr ⟨Nat.zero_le _,
            Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
              (PolyBound.le_eval_max_right _ _ _)⟩
        exact Nat.le_trans htr0.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      rw [seqGetNat_relBuildSeqFunc α (.zero (ctx + 2)) wm0 ent0 (consEnv y0 (consEnv wΓ ρ)) 0
        (Nat.zero_le _) hfit0, hent0]
      exact htr0.2 hφ0
    · exact Or.inr ((relWitnessAny_map_weaken α 0 ρ Δ _).mp hΔ0)
  · -- Step (`k → k + 1`)
    let yNext2 : RelPV1Func (ctx + 2) := relBitLenFn (relSuccFn (.proj 1))
    obtain ⟨hos_p, hproj_m⟩ := mapOpt hos
    obtain ⟨hos_P, hproj_p⟩ := precompOpt hos_p
    have ha : (fun j => evalRelPV1 α
        (Fin.cases (relPairFn (.zero (ctx + 2)) (relSndFn (.proj 0)))
          (Fin.cases yNext2 (fun i => .proj i.succ.succ)) j)
        (consEnv (pairNat wH wΓ) (consEnv k ρ))) =
        consEnv (pairNat 0 wΓ) (consEnv (bitLen (k + 1)) ρ) := by
      funext j; cases j using Fin.cases with
      | zero => simp [evalRelPV1_relPairFn, evalRelPV1_relSndFn]
      | succ q => cases q using Fin.cases with
        | zero => simp [yNext2, evalRelPV1_relBitLenFn, evalRelPV1_relSuccFn]
        | succ _ => rfl
    have hout := hP α (consEnv (bitLen (k + 1)) ρ) (pairNat 0 wΓ) sk
      ⟨by rw [fstNat_pairNat]
          exact (relWitnessSat_pos α (consEnv (bitLen (k + 1)) ρ) 0 rfl).mpr
            (by simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
              evalPV1Pure_bitLenFunc, weakenRelTerm, evalRelTerm_weaken] using bitLen_mono hkle),
       by rw [sndNat_pairNat]; exact (relWitnessAll_map_weaken α (bitLen (k + 1)) ρ Γ wΓ).mpr hwΓ⟩
      (by rwa [ha] at hos_P)
    rw [hproj_m, hproj_p, ha]
    set yOut := P.evalProj α (consEnv (pairNat 0 wΓ) (consEnv (bitLen (k + 1)) ρ)) sk
    set envSt := consEnv yOut (consEnv (pairNat wH wΓ) (consEnv k ρ))
    simp only [evalRelPV1_relPairFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
      RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
    rcases hout with hφS | hΔS
    · left
      rw [relWitnessSat_substZeroInPlace]
      have hsuc : evalRelTerm α (consEnv k ρ) (relSuccTerm (.var 0)) = k + 1 := by
        simp [relSuccTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_succFunc, consEnv_zero]
      rw [hsuc, hψ_wit]
      have hwH' := (hψ_wit k wH).mp hwH
      let kPlus1 : RelPV1Func (ctx + 3) := relSuccFn (.proj 2)
      let pS := (relWitBoundPoly φ).comp ((PolyBound.id.add (PolyBound.const 1)).max PolyBound.id)
      let wmS : RelPV1Func (ctx + 3) :=
        .comp (relPolyBoundFn (ctx + 1) pS) (Fin.cases kPlus1 (fun i => .proj i.succ.succ.succ))
      let isLast : RelPV1Func (ctx + 4) := relEqBFn (.proj 0) (relBitLenFn (relSuccFn (.proj 3)))
      let rawVal : RelPV1Func (ctx + 4) :=
        relIteFn isLast (relFstFn (.proj 1)) (relSeqGetFn (relFstFn (.proj 2)) (.proj 0))
      let entryS : RelPV1Func (ctx + 4) :=
        .comp (relTrimWitnessFn φ)
          (Fin.cases rawVal (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))
      have hk1_ev : evalRelPV1 α kPlus1 envSt = k + 1 := by
        simp [kPlus1, envSt, evalRelPV1_relSuccFn]
      have hwmS_ev : evalRelPV1 α wmS envSt =
          evalRelPV1 α (relPolyBoundFn (ctx + 1) pS) (consEnv (k + 1) ρ) := by
        dsimp only [wmS]; rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
        | zero => exact hk1_ev
        | succ _ => rfl
      have hent_ev : ∀ y : Nat, evalRelPV1 α entryS (consEnv y envSt) =
          evalRelPV1 α (relTrimWitnessFn φ)
            (consEnv (if y = bitLen (k + 1) then fstNat yOut else seqGetNat wH y) (consEnv y ρ)) := by
        intro y
        dsimp only [entryS]; rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, rawVal, isLast, envSt, evalRelPV1_relIteFn,
              evalRelPV1_relEqBFn, evalRelPV1_relBitLenFn, evalRelPV1_relSuccFn,
              evalRelPV1_relFstFn, evalRelPV1_relSeqGetFn, evalRelPV1_proj, consEnv_zero,
              consEnv_one, consEnv_two, consEnv_three, consEnv_succ, fstNat_pairNat]
            by_cases hy : y = bitLen (k + 1) <;> simp [hy]
        | succ q => cases q using Fin.cases <;> rfl
      intro y hy
      have hfitS : bitLen (evalRelPV1 α entryS (consEnv y envSt)) ≤ bitLen (evalRelPV1 α wmS envSt) := by
        rw [hent_ev y, hwmS_ev]
        apply bitLen_mono; apply le_evalRelPV1_polyBoundFn_of_bitLen α pS
        have hmb : maxBitLen (consEnv y ρ) ≤
            ((PolyBound.id.add (PolyBound.const 1)).max PolyBound.id).eval
              (maxBitLen (consEnv (k + 1) ρ)) := by
          rw [maxBitLen_consEnv, maxBitLen_consEnv]
          have hyb : bitLen y ≤ (PolyBound.id.add (PolyBound.const 1)).eval
              (max (bitLen (k + 1)) (maxBitLen ρ)) := by
            have hadd := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1)
              (max (bitLen (k + 1)) (maxBitLen ρ))
            simp only [PolyBound.eval_id, PolyBound.eval_const] at hadd
            have hys := bitLen_le_self y; omega
          exact Nat.max_le.mpr ⟨Nat.le_trans hyb (PolyBound.le_eval_max_left _ _ _),
            Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
              (PolyBound.le_eval_max_right _ _ _)⟩
        exact Nat.le_trans (relTrimWitnessFn_spec α (consEnv y ρ) _ hφ).1
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hy' : y ≤ bitLen (evalRelPV1 α kPlus1 envSt) := by rw [hk1_ev]; exact hy
      rw [seqGetNat_relBuildSeqFunc α kPlus1 wmS entryS envSt y hy' hfitS, hent_ev y]
      by_cases hlast : y = bitLen (k + 1)
      · subst hlast; simp only [↓reduceIte]
        exact (relTrimWitnessFn_spec α (consEnv (bitLen (k + 1)) ρ) (fstNat yOut) hφ).2 hφS
      · simp only [hlast, ↓reduceIte]
        have hbk : bitLen (k + 1) ≤ bitLen k + 1 := by
          rw [bitLen_pos (by omega)]
          exact Nat.succ_le_succ (bitLen_mono (by omega))
        exact (relTrimWitnessFn_spec α (consEnv y ρ) (seqGetNat wH y) hφ).2 (hwH' y (by omega))
    · exact Or.inr ((relWitnessAny_map_weaken α k ρ Δ (sndNat yOut)).mpr
        ((relWitnessAny_map_weaken α (bitLen (k + 1)) ρ Δ _).mp hΔS))

/-- Fuel-indexed computable Buss–Krajíček `PLS^α` extractor on `T12AlphaProof ctx Γ Δ`. -/
private def t12AlphaPLSExtractorFuel :
    Nat → ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      T12AlphaProof ctx Γ Δ → AllRelSigma1b Γ → AllRelSigma1b Δ → RelPV1PLSInstance (ctx + 1)
  | 0, ctx, _, _, _ => fun _ _ => relPlsOfFunc (.zero (ctx + 1))
  | n + 1, ctx, _, _, π =>
      match π with
      | .ax Γ Δ φ _ _ _ _ => fun _ _ =>
          relPlsOfFunc (plsInjectWitness φ (plsLookupWitness φ Γ) Δ)
      | .botL _ _ _ => fun _ _ => relPlsOfFunc (.zero (ctx + 1))
      | .topR _ _ _ | .basicAx _ _ _ _ => fun _ _ =>
          relPlsOfFunc (relPairFn (.zero (ctx + 1)) (.zero (ctx + 1)))
      | .weakenL _ _ _ _ h => fun hΓ hΔ =>
          relPlsPrecomp (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))
            (t12AlphaPLSExtractorFuel n h (allSigma1b_tail hΓ) hΔ)
      | .weakenR _ _ _ _ h => fun hΓ hΔ =>
          relPlsMap (relPairFn (.zero (ctx + 2)) (.proj 0))
            (t12AlphaPLSExtractorFuel n h hΓ (allSigma1b_tail hΔ))
      | .exchangeL (Γ := Γ₁) (Γ' := Γ₂) _ hp h => fun hΓ hΔ =>
          relPlsPrecomp (Fin.cases (plsPermAllFn Γ₁ Γ₂) (fun i => .proj i.succ))
            (t12AlphaPLSExtractorFuel n h (allSigma1b_perm hp hΓ) hΔ)
      | .exchangeR (Δ := Δ₁) (Δ' := Δ₂) _ hp h => fun hΓ hΔ =>
          relPlsMap (.comp (plsPermAnyFn Δ₁ Δ₂) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
            (t12AlphaPLSExtractorFuel n h hΓ (allSigma1b_perm hp hΔ))
      | .contractL _ _ φ h => fun hΓ hΔ =>
          relPlsPrecomp (Fin.cases (relPairFn (relFstFn (.proj 0)) (.proj 0)) (fun i => .proj i.succ))
            (t12AlphaPLSExtractorFuel n h (allSigma1b_cons (hΓ _ List.mem_cons_self) hΓ) hΔ)
      | .contractR _ _ φ h => fun hΓ hΔ =>
          let P := t12AlphaPLSExtractorFuel n h hΓ
            (allSigma1b_cons (hΔ _ List.mem_cons_self) hΔ)
          let c := .comp (relWitnessCheckFn φ)
            (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ.succ))
          relPlsMap
            (relPairFn (relIteFn c (relFstFn (.proj 0)) (relFstFn (relSndFn (.proj 0))))
              (relSndFn (relSndFn (.proj 0)))) P
      | .negL _ _ φ hσ h => fun hΓ hΔ =>
          let P := t12AlphaPLSExtractorFuel n h (allSigma1b_tail hΓ)
            (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
          relPlsMap (relSndFn (.proj 0))
            (relPlsPrecomp (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)) P)
      | .negR _ _ φ hσ h => fun hΓ hΔ =>
          let P := t12AlphaPLSExtractorFuel n h
            (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ) (allSigma1b_tail hΔ)
          relPlsBranch (relLift0Fn (relSigma0bFunc φ))
            (relPlsMap (relPairFn (.zero (ctx + 2)) (.proj 0))
              (relPlsPrecomp (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
                (fun i => .proj i.succ)) P))
            (relPlsOfFunc (relPairFn (.zero (ctx + 1)) (.zero (ctx + 1))))
      | .conjL _ _ φ ψ h => fun hΓ hΔ =>
          let hcp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
          let w0 : RelPV1Func (ctx + 1) := relPairFn (relFstFn (relFstFn (.proj 0)))
            (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
          relPlsPrecomp (Fin.cases w0 (fun i => .proj i.succ))
            (t12AlphaPLSExtractorFuel n h (allSigma1b_cons2 hcp.1 hcp.2 (allSigma1b_tail hΓ)) hΔ)
      | .conjR _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ =>
          let hcp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
          let hΔt := allSigma1b_tail hΔ
          plsConjR φ ψ
            (t12AlphaPLSExtractorFuel n h₁ hΓ (allSigma1b_cons hcp.1 hΔt))
            (t12AlphaPLSExtractorFuel n h₂ hΓ (allSigma1b_cons hcp.2 hΔt))
      | .disjL _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ =>
          let hdp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
          let hΓt := allSigma1b_tail hΓ
          let c1 := .comp (relWitnessCheckFn φ)
            (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ))
          relPlsBranch c1
            (relPlsPrecomp (Fin.cases (relPairFn (relFstFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
              (fun i => .proj i.succ))
              (t12AlphaPLSExtractorFuel n h₁ (allSigma1b_cons hdp.1 hΓt) hΔ))
            (relPlsPrecomp (Fin.cases (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
              (fun i => .proj i.succ))
              (t12AlphaPLSExtractorFuel n h₂ (allSigma1b_cons hdp.2 hΓt) hΔ))
      | .disjR _ _ φ ψ _ h => fun hΓ hΔ =>
          let hdp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
          relPlsMap
            (relPairFn (relPairFn (relFstFn (.proj 0)) (relFstFn (relSndFn (.proj 0))))
              (relSndFn (relSndFn (.proj 0))))
            (t12AlphaPLSExtractorFuel n h hΓ (allSigma1b_cons2 hdp.1 hdp.2 (allSigma1b_tail hΔ)))
      | .implL _ _ φ ψ hσ h₁ h₂ => fun hΓ hΔ =>
          let hip := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
          let P₁ := t12AlphaPLSExtractorFuel n h₁ (allSigma1b_tail hΓ)
            (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
          let P₂ := t12AlphaPLSExtractorFuel n h₂ (allSigma1b_cons hip.2 (allSigma1b_tail hΓ)) hΔ
          relPlsBranch (relLift0Fn (relSigma0bFunc φ)) P₂
            (relPlsMap (relSndFn (.proj 0))
              (relPlsPrecomp (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)) P₁))
      | .implR _ _ φ ψ hσ h => fun hΓ hΔ =>
          let hip := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
          let P := t12AlphaPLSExtractorFuel n h
            (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ)
            (allSigma1b_cons hip.2 (allSigma1b_tail hΔ))
          relPlsBranch (relLift0Fn (relSigma0bFunc φ))
            (relPlsPrecomp (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0))
              (fun i => .proj i.succ)) P)
            (relPlsOfFunc (relPairFn (.zero (ctx + 1)) (.zero (ctx + 1))))
      | .eqSubst _ _ _ _ => fun _ _ =>
          relPlsOfFunc (relPairFn (relFstFn (relSndFn (.proj 0))) (.zero (ctx + 1)))
      | .cut _ _ χ hχ h₁ h₂ => fun hΓ hΔ =>
          plsCut χ
            (t12AlphaPLSExtractorFuel n h₁ hΓ (allSigma1b_cons hχ hΔ))
            (t12AlphaPLSExtractorFuel n h₂ (allSigma1b_cons hχ hΓ) hΔ)
      | .pind _ _ _ hok _ _ _ => fun _ _ => False.elim hok
      | .ind _ Δ φ hok t h₀ hs => fun hΓ hΔ =>
          let hΔbase := allSigma1b_tail hΔ
          let P₀ := t12AlphaPLSExtractorFuel n h₀ hΓ
            (allSigma1b_cons (by rw [isRelSigma1b_subst]; exact hok.2) hΔbase)
          let Ps := t12AlphaPLSExtractorFuel n hs
            (allSigma1b_cons hok.2 (allSigma1b_map_weaken hΓ))
            (allSigma1b_cons (by rw [isRelSigma1b_subst]; exact hok.2)
              (allSigma1b_map_weaken hΔbase))
          relPlsIndCompose φ Δ t P₀ Ps
      | .exBL _ _ t φ _ h => fun hΓ hΔ =>
          let w0 := relPairFn (.zero (ctx + 1))
            (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
          relPlsPrecomp (Fin.cases w0 (Fin.cases (relFstFn (relFstFn (.proj 0)))
            (fun i => .proj i.succ)))
            (t12AlphaPLSExtractorFuel n h
              (allSigma1b_cons2 rfl (hΓ _ List.mem_cons_self) (allSigma1b_map_weaken (allSigma1b_tail hΓ)))
              (allSigma1b_map_weaken hΔ))
      | .exBR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ =>
          let hex := hΔ _ List.mem_cons_self
          let hΔt := allSigma1b_tail hΔ
          let P₁ := t12AlphaPLSExtractorFuel n h₁ hΓ (allSigma1b_cons rfl hΔt)
          let P₂ := t12AlphaPLSExtractorFuel n h₂ hΓ
            (allSigma1b_cons (by rw [isRelSigma1b_subst]; exact hex) hΔt)
          relPlsBranch (relLift0Fn (relSigma0bFunc (.le u t)))
            (relPlsMap (relPairFn (relPairFn (relLift2Fn u.toFunc) (relFstFn (.proj 0)))
              (relSndFn (.proj 0))) P₂)
            (relPlsMap (relPairFn (.zero (ctx + 2)) (relSndFn (.proj 0))) P₁)
      | .allBR _ _ _ _ _ _ => fun _ hΔ =>
          False.elim (Bool.false_ne_true (hΔ _ List.mem_cons_self))
      | .exSharpL _ _ t φ _ h => fun hΓ hΔ =>
          let yChoice :=
            if IsRelSigma0b φ then relLift0Fn (relFindExSharpFn t.toFunc (relSigma0bFunc φ))
            else relFstFn (relFstFn (.proj 0))
          let vChoice :=
            if IsRelSigma0b φ then .zero (ctx + 1) else relSndFn (relFstFn (.proj 0))
          let w0 := relPairFn (.zero (ctx + 1)) (relPairFn vChoice (relSndFn (.proj 0)))
          relPlsPrecomp (Fin.cases w0 (Fin.cases yChoice (fun i => .proj i.succ)))
            (t12AlphaPLSExtractorFuel n h
              (allSigma1b_cons2 rfl (hΓ _ List.mem_cons_self) (allSigma1b_map_weaken (allSigma1b_tail hΓ)))
              (allSigma1b_map_weaken hΔ))
      | .exSharpR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ =>
          let hex := hΔ _ List.mem_cons_self
          let hΔt := allSigma1b_tail hΔ
          let P₁ := t12AlphaPLSExtractorFuel n h₁ hΓ (allSigma1b_cons rfl hΔt)
          let P₂ := t12AlphaPLSExtractorFuel n h₂ hΓ
            (allSigma1b_cons (by rw [isRelSigma1b_subst]; exact hex) hΔt)
          relPlsBranch (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
            (relPlsMap (relPairFn (relPairFn (relLift2Fn u.toFunc) (relFstFn (.proj 0)))
              (relSndFn (.proj 0))) P₂)
            (relPlsMap (relPairFn (.zero (ctx + 2)) (relSndFn (.proj 0))) P₁)
      | .allSharpL _ _ t u φ _ h₁ h₂ => fun hΓ hΔ =>
          let hall := hΓ _ List.mem_cons_self
          let hΓt := allSigma1b_tail hΓ
          let P₁ := t12AlphaPLSExtractorFuel n h₁ hΓt (allSigma1b_cons rfl hΔ)
          let P₂ := t12AlphaPLSExtractorFuel n h₂
            (allSigma1b_cons (by rw [isRelSigma1b_subst]; exact hall) hΓt) hΔ
          let vu :=
            if IsRelSigma0b φ then .zero (ctx + 1)
            else relSeqGetFn (relFstFn (.proj 0)) (relLift0Fn u.toFunc)
          relPlsBranch (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
            (relPlsPrecomp (Fin.cases (relPairFn vu (relSndFn (.proj 0))) (fun i => .proj i.succ)) P₂)
            (relPlsMap (relSndFn (.proj 0))
              (relPlsPrecomp (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)) P₁))
      | .allSharpR _ Δ t φ _ h => fun hΓ hΔ =>
          let hall := hΔ _ List.mem_cons_self
          let hΔbase := allSigma1b_tail hΔ
          plsAllSharpR Δ t φ
            (t12AlphaPLSExtractorFuel n h
              (allSigma1b_cons rfl (allSigma1b_map_weaken hΓ))
              (allSigma1b_cons hall (allSigma1b_map_weaken hΔbase)))

/-- Computable Buss–Krajíček `PLS^α` extractor on `T12AlphaProof ctx Γ Δ` over `Σ₁ᵇ(α)` sequents. -/
def t12AlphaPLSExtractor {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : T12AlphaProof ctx Γ Δ) (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ) :
    RelPV1PLSInstance (ctx + 1) :=
  t12AlphaPLSExtractorFuel (relProofDepth π) π hΓ hΔ

private theorem t12AlphaPLSExtractorFuel_sound :
    ∀ (n : Nat) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : T12AlphaProof ctx Γ Δ),
      relProofDepth π ≤ n →
      ∀ (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ),
        IsRelPLSSeqWitness Γ Δ (t12AlphaPLSExtractorFuel n π hΓ hΔ)
  | 0, _, _, _, π, hle => False.elim (by have := relProofDepth_pos_loc π; omega)
  | n + 1, ctx, _, _, π, hle =>
      match π with
      | .ax Γ Δ φ _ _ hΓmem hΔmem => fun _ _ α ρ wΓ s hwΓ _ => by
          dsimp only [t12AlphaPLSExtractorFuel]
          rw [eval_relPlsOfFunc_proj]
          exact plsInjectWitness_spec α ρ φ (plsLookupWitness φ Γ) Δ wΓ hΔmem
            (plsLookupWitness_spec α ρ φ Γ wΓ hΓmem hwΓ)
      | .botL _ _ _ => fun _ _ α ρ wΓ _ hwΓ _ =>
          False.elim ((relWitnessSat_pos α ρ (fstNat wΓ) rfl).mp hwΓ.1)
      | .topR _ _ _ => fun _ _ α ρ wΓ s _ _ => by
          dsimp only [t12AlphaPLSExtractorFuel]
          simp only [eval_relPlsOfFunc_proj, evalRelPV1_relPairFn, evalRelPV1_zero,
            RelWitnessAny, fstNat_pairNat]
          exact Or.inl ((relWitnessSat_pos α ρ 0 rfl).mpr trivial)
      | .basicAx _ _ hb _ => fun _ _ α ρ wΓ s _ _ => by
          dsimp only [t12AlphaPLSExtractorFuel]
          simp only [eval_relPlsOfFunc_proj, evalRelPV1_relPairFn, evalRelPV1_zero,
            RelWitnessAny, fstNat_pairNat]
          exact Or.inl ((relWitnessSat_pos α ρ 0 (relBasicAx_isRelSigma0b hb)).mpr
            ((relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b hb)).mp
              (relBasicAx_sound α ρ hb)))
      | .weakenL _ _ _ _ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          obtain ⟨ho, hproj⟩ := precompOpt hopt
          have ha : (fun j => evalRelPV1 α
              (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
              consEnv (sndNat wΓ) ρ := by
            funext j; cases j using Fin.cases <;> simp [evalRelPV1_relSndFn]
          rw [hproj, ha]
          exact t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            (allSigma1b_tail hΓ) hΔ α ρ (sndNat wΓ) s hwΓ.2 (by rwa [ha] at ho)
      | .weakenR _ _ _ _ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          obtain ⟨ho, hproj⟩ := mapOpt hopt
          rw [hproj]; simp only [evalRelPV1_relPairFn, evalRelPV1_zero, evalRelPV1_proj,
            consEnv_zero, RelWitnessAny, sndNat_pairNat]
          exact Or.inr (t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            hΓ (allSigma1b_tail hΔ) α ρ wΓ s hwΓ ho)
      | .exchangeL (Γ := Γ₁) (Γ' := Γ₂) _ hp h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          obtain ⟨ho, hproj⟩ := precompOpt hopt
          have ha : (fun j => evalRelPV1 α
              (Fin.cases (plsPermAllFn Γ₁ Γ₂) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
              consEnv (evalRelPV1 α (plsPermAllFn Γ₁ Γ₂) (consEnv wΓ ρ)) ρ := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hproj, ha]
          exact t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            (allSigma1b_perm hp hΓ) hΔ α ρ _ s
            (plsPermAllFn_spec α ρ Γ₁ Γ₂ wΓ (fun ψ hm => hp.mem_iff.mp hm) hwΓ)
            (by rwa [ha] at ho)
      | .exchangeR (Δ := Δ₁) (Δ' := Δ₂) _ hp h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          let hΔ1 := allSigma1b_perm hp hΔ
          obtain ⟨ho, hproj⟩ := mapOpt hopt
          rw [hproj]
          have ha : evalRelPV1 α
              (.comp (plsPermAnyFn Δ₁ Δ₂) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
              (consEnv ((t12AlphaPLSExtractorFuel n h hΓ hΔ1).evalProj α (consEnv wΓ ρ) s)
                (consEnv wΓ ρ)) =
              evalRelPV1 α (plsPermAnyFn Δ₁ Δ₂)
                (consEnv ((t12AlphaPLSExtractorFuel n h hΓ hΔ1).evalProj α (consEnv wΓ ρ) s) ρ) := by
            rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases <;> rfl
          rw [ha]
          exact plsPermAnyFn_spec α ρ Δ₁ Δ₂ _ hΔ1 (fun ψ hm' => hp.mem_iff.mp hm')
            (t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
              hΓ hΔ1 α ρ wΓ s hwΓ ho)
      | .contractL _ _ φ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          obtain ⟨ho, hproj⟩ := precompOpt hopt
          have ha : (fun j => evalRelPV1 α
              (Fin.cases (relPairFn (relFstFn (.proj 0)) (.proj 0)) (fun i => .proj i.succ) j)
              (consEnv wΓ ρ)) = consEnv (pairNat (fstNat wΓ) wΓ) ρ := by
            funext j; cases j using Fin.cases <;> simp [evalRelPV1_relPairFn, evalRelPV1_relFstFn]
          rw [hproj, ha]
          exact t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            (allSigma1b_cons (hΓ _ List.mem_cons_self) hΓ) hΔ α ρ (pairNat (fstNat wΓ) wΓ) s
            ⟨by rw [fstNat_pairNat]; exact hwΓ.1, by rw [sndNat_pairNat]; exact hwΓ⟩
            (by rwa [ha] at ho)
      | .contractR _ _ φ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hφ : IsRelSigma1b φ = true := hΔ _ List.mem_cons_self
          let hΔ' := allSigma1b_cons hφ hΔ
          obtain ⟨ho, hproj⟩ := mapOpt hopt
          have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            hΓ hΔ' α ρ wΓ s hwΓ ho
          set out := (t12AlphaPLSExtractorFuel n h hΓ hΔ').evalProj α (consEnv wΓ ρ) s
          have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat out) hφ
          have hac : evalRelPV1 α
              (.comp (relWitnessCheckFn φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ.succ)))
              (consEnv out (consEnv wΓ ρ)) =
              evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat out) ρ) := by
            rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases with
            | zero => simp [evalRelPV1_relFstFn]
            | succ _ => rfl
          rw [hproj]; simp only [evalRelPV1_relPairFn, evalRelPV1_relIteFn, hac,
            evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
            RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
          simp only [RelWitnessAny] at hres
          by_cases hc : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat out) ρ) = 0
          · simp only [hc, ↓reduceIte]
            rcases hres with h1 | h2 | h3
            · have := hchk.2.mpr h1; omega
            · exact Or.inl h2
            · exact Or.inr h3
          · have hc1 : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat out) ρ) = 1 := by
              have := hchk.1; omega
            simp only [hc, ↓reduceIte]; exact Or.inl (hchk.2.mp hc1)
      | .negL _ _ φ hσ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hneg : RelSat α ρ (.neg φ) :=
            (relWitnessSat_pos α ρ (φ := .neg φ) (fstNat wΓ) hσ).mp hwΓ.1
          obtain ⟨ho_p, hproj_m⟩ := mapOpt hopt
          obtain ⟨ho, hproj_p⟩ := precompOpt ho_p
          have ha : (fun j => evalRelPV1 α
              (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
              consEnv (sndNat wΓ) ρ := by
            funext j; cases j using Fin.cases <;> simp [evalRelPV1_relSndFn]
          have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            (allSigma1b_tail hΓ) (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
            α ρ (sndNat wΓ) s hwΓ.2 (by rwa [ha] at ho)
          rw [hproj_m, hproj_p, ha]; simp only [evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
          rcases hres with hφ | hΔres
          · rw [relWitnessSat_pos α ρ _ hσ] at hφ; exact False.elim (hneg hφ)
          · exact hΔres
      | .negR _ _ φ hσ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hev := evalRelPV1_relSigma0bFunc α ρ φ hσ
          by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
          · have hc' : evalRelPV1 α (relLift0Fn (relSigma0bFunc φ)) (consEnv wΓ ρ) = 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨_, hproj_b⟩ := branchOptZero hc' hopt
            rw [hproj_b, eval_relPlsOfFunc_proj]
            simp only [evalRelPV1_relPairFn, evalRelPV1_zero, RelWitnessAny, fstNat_pairNat]
            refine Or.inl ((relWitnessSat_pos α ρ (φ := .neg φ) 0 hσ).mpr ?_)
            intro hsat; have := hev.2.mpr hsat; omega
          · have hc1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := hev.1; omega
            have hne : evalRelPV1 α (relLift0Fn (relSigma0bFunc φ)) (consEnv wΓ ρ) ≠ 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            obtain ⟨ho_p, hproj_m⟩ := mapOpt ho_b
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_p
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0)) (fun i => .proj i.succ) j)
                (consEnv wΓ ρ)) = consEnv (pairNat 0 wΓ) ρ := by
              funext j; cases j using Fin.cases <;> simp [evalRelPV1_relPairFn]
            rw [hproj_b, hproj_m, hproj_p, ha]
            simp only [evalRelPV1_relPairFn, evalRelPV1_zero, evalRelPV1_proj, consEnv_zero,
              RelWitnessAny, sndNat_pairNat]
            exact Or.inr (t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
              (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ) (allSigma1b_tail hΔ)
              α ρ (pairNat 0 wΓ) s
              ⟨by rw [fstNat_pairNat]; exact (relWitnessSat_pos α ρ 0 hσ).mpr (hev.2.mp hc1),
               by rw [sndNat_pairNat]; exact hwΓ⟩
              (by rwa [ha] at ho))
      | .conjL _ _ φ ψ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hcp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
          have hhw := (relWitnessSat_conj_loc α ρ φ ψ (fstNat wΓ)).mp hwΓ.1
          let w0 : RelPV1Func (ctx + 1) := relPairFn (relFstFn (relFstFn (.proj 0)))
            (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
          obtain ⟨ho, hproj⟩ := precompOpt hopt
          have ha : (fun j => evalRelPV1 α (Fin.cases w0 (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
              consEnv (pairNat (fstNat (fstNat wΓ)) (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))) ρ := by
            funext j; cases j using Fin.cases <;>
              simp [w0, evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn]
          rw [hproj, ha]
          exact t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
            (allSigma1b_cons2 hcp.1 hcp.2 (allSigma1b_tail hΓ)) hΔ α ρ _ s
            ⟨by rw [fstNat_pairNat]; exact hhw.1,
             ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hhw.2,
              by rw [sndNat_pairNat, sndNat_pairNat]; exact hwΓ.2⟩⟩
            (by rwa [ha] at ho)
      | .conjR _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ => by
          have hcp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
          dsimp only [t12AlphaPLSExtractorFuel]
          exact plsConjR_spec hcp.1 hcp.2
            (t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ _)
            (t12AlphaPLSExtractorFuel_sound n h₂
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ _)
      | .disjL _ _ φ ψ _ h₁ h₂ => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hdp := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
          let hΓt := allSigma1b_tail hΓ
          have hhw := (relWitnessSat_disj_loc α ρ φ ψ (fstNat wΓ)).mp hwΓ.1
          have hchk := evalRelPV1_relWitnessCheckFn α ρ (fstNat (fstNat wΓ)) hdp.1
          let c1 : RelPV1Func (ctx + 1) :=
            .comp (relWitnessCheckFn φ)
              (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ))
          have hc1_ev : evalRelPV1 α c1 (consEnv wΓ ρ) =
              evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat (fstNat wΓ)) ρ) := by
            dsimp only [c1]; rw [evalRelPV1_comp]; congr 1; funext j; cases j using Fin.cases <;>
              simp [evalRelPV1_relFstFn]
          by_cases hc : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat (fstNat wΓ)) ρ) = 0
          · have hc' : evalRelPV1 α c1 (consEnv wΓ ρ) = 0 := by rw [hc1_ev, hc]
            obtain ⟨ho_b, hproj_b⟩ := branchOptZero hc' hopt
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_b
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
                  (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)) ρ := by
              funext j; cases j using Fin.cases <;>
                simp [evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn]
            rcases hhw with hφ | hψ
            · have := hchk.2.mpr hφ; omega
            · rw [hproj_b, hproj_p, ha]
              exact t12AlphaPLSExtractorFuel_sound n h₂
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle))
                (allSigma1b_cons hdp.2 hΓt) hΔ α ρ _ s
                ⟨by rw [fstNat_pairNat]; exact hψ, by rw [sndNat_pairNat]; exact hwΓ.2⟩
                (by rwa [ha] at ho)
          · have hc1' : evalRelPV1 α (relWitnessCheckFn φ) (consEnv (fstNat (fstNat wΓ)) ρ) = 1 := by
              have := hchk.1; omega
            have hne : evalRelPV1 α c1 (consEnv wΓ ρ) ≠ 0 := by rw [hc1_ev]; exact hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_b
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relPairFn (relFstFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
                  (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (pairNat (fstNat (fstNat wΓ)) (sndNat wΓ)) ρ := by
              funext j; cases j using Fin.cases <;>
                simp [evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn]
            rw [hproj_b, hproj_p, ha]
            exact t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle))
              (allSigma1b_cons hdp.1 hΓt) hΔ α ρ _ s
              ⟨by rw [fstNat_pairNat]; exact hchk.2.mp hc1', by rw [sndNat_pairNat]; exact hwΓ.2⟩
              (by rwa [ha] at ho)
      | .disjR _ _ φ ψ _ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hdp := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
          obtain ⟨ho, hproj⟩ := mapOpt hopt
          have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle) hΓ
            (allSigma1b_cons2 hdp.1 hdp.2 (allSigma1b_tail hΔ)) α ρ wΓ s hwΓ ho
          rw [hproj]; simp only [evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn,
            evalRelPV1_proj, consEnv_zero, RelWitnessAny, fstNat_pairNat, sndNat_pairNat,
            relWitnessSat_disj_loc]
          simp only [RelWitnessAny] at hres
          rcases hres with hφ | hψ | hΔres
          · exact Or.inl (Or.inl hφ)
          · exact Or.inl (Or.inr hψ)
          · exact Or.inr hΔres
      | .implL _ _ φ ψ hσ h₁ h₂ => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hip := Bool.and_eq_true _ _ |>.mp (hΓ _ List.mem_cons_self)
          have hev := evalRelPV1_relSigma0bFunc α ρ φ hσ
          have himp := (relWitnessSat_impl_loc α ρ hσ (fstNat wΓ)).mp hwΓ.1
          by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
          · have hc' : evalRelPV1 α (relLift0Fn (relSigma0bFunc φ)) (consEnv wΓ ρ) = 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptZero hc' hopt
            obtain ⟨ho_p, hproj_m⟩ := mapOpt ho_b
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_p
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (sndNat wΓ) ρ := by
              funext j; cases j using Fin.cases <;> simp [evalRelPV1_relSndFn]
            have hres := t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle))
              (allSigma1b_tail hΓ) (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΔ)
              α ρ (sndNat wΓ) s hwΓ.2 (by rwa [ha] at ho)
            rw [hproj_b, hproj_m, hproj_p, ha]
            simp only [evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
            rcases hres with hφ | hΔres
            · rw [relWitnessSat_pos α ρ _ hσ] at hφ; have := hev.2.mpr hφ; omega
            · exact hΔres
          · have hc1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := hev.1; omega
            have hne : evalRelPV1 α (relLift0Fn (relSigma0bFunc φ)) (consEnv wΓ ρ) ≠ 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            rw [hproj_b]
            exact t12AlphaPLSExtractorFuel_sound n h₂
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle))
              (allSigma1b_cons hip.2 (allSigma1b_tail hΓ)) hΔ α ρ wΓ s
              ⟨himp (hev.2.mp hc1), hwΓ.2⟩ ho_b
      | .implR _ _ φ ψ hσ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hip := Bool.and_eq_true _ _ |>.mp (hΔ _ List.mem_cons_self)
          have hev := evalRelPV1_relSigma0bFunc α ρ φ hσ
          by_cases hc : evalRelPV1 α (relSigma0bFunc φ) ρ = 0
          · have hc' : evalRelPV1 α (relLift0Fn (relSigma0bFunc φ)) (consEnv wΓ ρ) = 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨_, hproj_b⟩ := branchOptZero hc' hopt
            rw [hproj_b, eval_relPlsOfFunc_proj]
            simp only [evalRelPV1_relPairFn, evalRelPV1_zero, RelWitnessAny, fstNat_pairNat,
              relWitnessSat_impl_loc _ _ hσ]
            refine Or.inl fun hsat => ?_
            have := hev.2.mpr hsat; omega
          · have hc1 : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by have := hev.1; omega
            have hne : evalRelPV1 α (relLift0Fn (relSigma0bFunc φ)) (consEnv wΓ ρ) ≠ 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_b
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relPairFn (.zero (ctx + 1)) (.proj 0)) (fun i => .proj i.succ) j)
                (consEnv wΓ ρ)) = consEnv (pairNat 0 wΓ) ρ := by
              funext j; cases j using Fin.cases <;> simp [evalRelPV1_relPairFn]
            have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle)
              (allSigma1b_cons (isRelSigma1b_of_isRelSigma0b hσ) hΓ)
              (allSigma1b_cons hip.2 (allSigma1b_tail hΔ)) α ρ (pairNat 0 wΓ) s
              ⟨by rw [fstNat_pairNat]; exact (relWitnessSat_pos α ρ 0 hσ).mpr (hev.2.mp hc1),
               by rw [sndNat_pairNat]; exact hwΓ⟩
              (by rwa [ha] at ho)
            rw [hproj_b, hproj_p, ha]
            simp only [RelWitnessAny, relWitnessSat_impl_loc _ _ hσ]
            exact hres.imp (fun hψ _ => hψ) id
      | .eqSubst t₁ t₂ φ _ => fun _ _ α ρ wΓ s hwΓ _ => by
          dsimp only [t12AlphaPLSExtractorFuel]
          have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ :=
            (relWitnessSat_pos α ρ (fstNat wΓ) rfl).mp hwΓ.1
          have hφ : RelWitnessSat α ρ (φ.subst (relSubstOne t₁)) (fstNat (sndNat wΓ)) := hwΓ.2.1
          rw [relWitnessSat_substOne α ρ t₁ φ _, heq, ← relWitnessSat_substOne α ρ t₂ φ _] at hφ
          simp only [eval_relPlsOfFunc_proj, evalRelPV1_relPairFn, evalRelPV1_relFstFn,
            evalRelPV1_relSndFn, evalRelPV1_proj, evalRelPV1_zero, consEnv_zero, RelWitnessAny,
            fstNat_pairNat]
          exact Or.inl hφ
      | .cut _ _ χ hχ h₁ h₂ => fun hΓ hΔ => by
          dsimp only [t12AlphaPLSExtractorFuel]
          exact plsCut_spec hχ
            (t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ _)
            (t12AlphaPLSExtractorFuel_sound n h₂
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) _ hΔ)
      | .pind _ _ _ hok _ _ _ => fun _ _ => False.elim hok
      | .ind Γ Δ φ hok t h₀ hs => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          let hΔbase := allSigma1b_tail hΔ
          exact relPlsIndCompose_spec α φ Δ t hok.2 hΔbase _ _ ρ wΓ
            (fun s0 ho0 => t12AlphaPLSExtractorFuel_sound n h₀
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ _ α ρ wΓ s0 hwΓ ho0)
            (fun k wH sk _ hwH hos => t12AlphaPLSExtractorFuel_sound n hs
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) _ _ α (consEnv k ρ)
              (pairNat wH wΓ) sk
              ⟨by rw [fstNat_pairNat]; exact hwH,
               by rw [sndNat_pairNat]; exact (relWitnessAll_map_weaken α k ρ Γ wΓ).mpr hwΓ⟩ hos)
            s hopt
      | .exBL _ _ t φ _ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hhex := hwΓ.1
          rw [relWitnessSat_neg_loc α ρ _ rfl] at hhex
          simp only [RelWitnessSatStrict] at hhex
          let w0 := relPairFn (.zero (ctx + 1))
            (relPairFn (relSndFn (relFstFn (.proj 0))) (relSndFn (.proj 0)))
          obtain ⟨ho, hproj⟩ := precompOpt hopt
          have ha : (fun j => evalRelPV1 α
              (Fin.cases w0 (Fin.cases (relFstFn (relFstFn (.proj 0))) (fun i => .proj i.succ)) j)
              (consEnv wΓ ρ)) =
              consEnv (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
                (consEnv (fstNat (fstNat wΓ)) ρ) := by
            funext j; cases j using Fin.cases with
            | zero => simp [w0, evalRelPV1_relPairFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn]
            | succ q => cases q using Fin.cases with
              | zero => simp [evalRelPV1_relFstFn]
              | succ _ => rfl
          have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle) _ _
            α (consEnv (fstNat (fstNat wΓ)) ρ)
            (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))) s
            ⟨by rw [fstNat_pairNat]
                exact (relWitnessSat_pos α (consEnv (fstNat (fstNat wΓ)) ρ) 0 rfl).mpr
                  (by simpa [RelSat, weakenRelTerm, evalRelTerm, evalRelTerm_weaken] using hhex.1),
             ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hhex.2,
              by rw [sndNat_pairNat, sndNat_pairNat]
                 exact (relWitnessAll_map_weaken α (fstNat (fstNat wΓ)) ρ _ (sndNat wΓ)).mpr hwΓ.2⟩⟩
            (by rwa [ha] at ho)
          rw [hproj, ha]
          exact (relWitnessAny_map_weaken α (fstNat (fstNat wΓ)) ρ _ _).mp hres
      | .exBR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hev := evalRelPV1_relSigma0bFunc α ρ (.le u t) rfl
          by_cases hc : evalRelPV1 α (relSigma0bFunc (.le u t)) ρ = 0
          · have hc' : evalRelPV1 α (relLift0Fn (relSigma0bFunc (.le u t))) (consEnv wΓ ρ) = 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptZero hc' hopt
            obtain ⟨ho, hproj_m⟩ := mapOpt ho_b
            have hres := t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ _
              α ρ wΓ s hwΓ ho
            rw [hproj_b, hproj_m]
            simp only [evalRelPV1_relPairFn, evalRelPV1_zero, evalRelPV1_relSndFn, evalRelPV1_proj,
              consEnv_zero, RelWitnessAny, sndNat_pairNat]
            rcases hres with hle_u | hΔres
            · rw [relWitnessSat_pos α ρ _ rfl] at hle_u; have := hev.2.mpr hle_u; omega
            · exact Or.inr hΔres
          · have hc1 : evalRelPV1 α (relSigma0bFunc (.le u t)) ρ = 1 := by have := hev.1; omega
            have hne : evalRelPV1 α (relLift0Fn (relSigma0bFunc (.le u t))) (consEnv wΓ ρ) ≠ 0 := by
              simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            obtain ⟨ho, hproj_m⟩ := mapOpt ho_b
            have hres := t12AlphaPLSExtractorFuel_sound n h₂
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ _
              α ρ wΓ s hwΓ ho
            rw [hproj_b, hproj_m]
            simp only [evalRelPV1_relPairFn, evalRelPV1_relLift2Fn, evalRelPV1_termToFunc,
              evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
              RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
            rcases hres with hφu | hΔres
            · left
              rw [relWitnessSat_neg_loc α ρ _ rfl]
              simp only [RelWitnessSatStrict, fstNat_pairNat, sndNat_pairNat]
              rw [relWitnessSat_substOne α ρ u φ _] at hφu
              exact ⟨hev.2.mp hc1, hφu⟩
            · exact Or.inr hΔres
      | .allBR _ _ _ _ _ _ => fun _ hΔ =>
          False.elim (Bool.false_ne_true (hΔ _ List.mem_cons_self))
      | .exSharpL _ _ t φ _ h => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          let yChoice :=
            if IsRelSigma0b φ then relLift0Fn (relFindExSharpFn t.toFunc (relSigma0bFunc φ))
            else relFstFn (relFstFn (.proj 0))
          let vChoice :=
            if IsRelSigma0b φ then .zero (ctx + 1) else relSndFn (relFstFn (.proj 0))
          let w0 := relPairFn (.zero (ctx + 1)) (relPairFn vChoice (relSndFn (.proj 0)))
          obtain ⟨ho, hproj⟩ := precompOpt hopt
          by_cases h0 : IsRelSigma0b φ = true
          · have hsat : RelSat α ρ (.exSharp t φ) := (relWitnessSat_pos α ρ (fstNat wΓ) h0).mp hwΓ.1
            have hfind := evalRelPV1_relFindExSharpFn α t.toFunc (relSigma0bFunc φ) ρ
            set y := evalRelPV1 α (relFindExSharpFn t.toFunc (relSigma0bFunc φ)) ρ
            have hy_le : y ≤ bitLen (evalRelTerm α ρ t) := by
              simpa [y, evalRelPV1_termToFunc] using hfind.1
            have hy_ne : evalRelPV1 α (relSigma0bFunc φ) (consEnv y ρ) ≠ 0 := by
              apply hfind.2
              rcases hsat with ⟨y', hy', hsat'⟩
              have hy1 := (evalRelPV1_relSigma0bFunc α (consEnv y' ρ) φ h0).2.mpr hsat'
              exact ⟨y', by simpa [evalRelPV1_termToFunc] using hy', by omega⟩
            have hy1 : evalRelPV1 α (relSigma0bFunc φ) (consEnv y ρ) = 1 := by
              have := (evalRelPV1_relSigma0bFunc α (consEnv y ρ) φ h0).1; omega
            have hφy : RelWitnessSat α (consEnv y ρ) φ 0 :=
              (relWitnessSat_pos α (consEnv y ρ) 0 h0).mpr
                ((evalRelPV1_relSigma0bFunc α (consEnv y ρ) φ h0).2.mp hy1)
            have ha : (fun j => evalRelPV1 α
                (Fin.cases w0 (Fin.cases yChoice (fun i => .proj i.succ)) j) (consEnv wΓ ρ)) =
                consEnv (pairNat 0 (pairNat 0 (sndNat wΓ))) (consEnv y ρ) := by
              funext j; cases j using Fin.cases with
              | zero => simp [w0, vChoice, h0, evalRelPV1_relPairFn, evalRelPV1_relSndFn]
              | succ q => cases q using Fin.cases with
                | zero =>
                    simp only [Fin.cases_succ, Fin.cases_zero, finCases_one, consEnv_succ,
                      consEnv_zero, consEnv_one, yChoice, h0, ↓reduceIte, evalRelPV1_relLift0Fn]
                    rfl
                | succ _ => rfl
            have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle) _ _
              α (consEnv y ρ) (pairNat 0 (pairNat 0 (sndNat wΓ))) s
              ⟨by rw [fstNat_pairNat]
                  exact (relWitnessSat_pos α (consEnv y ρ) 0 rfl).mpr
                    (by simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                      evalPV1Pure_bitLenFunc, weakenRelTerm, evalRelTerm_weaken] using hy_le),
               ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hφy,
                by rw [sndNat_pairNat, sndNat_pairNat]
                   exact (relWitnessAll_map_weaken α y ρ _ (sndNat wΓ)).mpr hwΓ.2⟩⟩
              (by rwa [ha] at ho)
            rw [hproj, ha]
            exact (relWitnessAny_map_weaken α y ρ _ _).mp hres
          · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
            have hhex := hwΓ.1
            rw [relWitnessSat_neg_loc α ρ _ h0f] at hhex
            simp only [RelWitnessSatStrict] at hhex
            have ha : (fun j => evalRelPV1 α
                (Fin.cases w0 (Fin.cases yChoice (fun i => .proj i.succ)) j) (consEnv wΓ ρ)) =
                consEnv (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
                  (consEnv (fstNat (fstNat wΓ)) ρ) := by
              funext j; cases j using Fin.cases with
              | zero => simp [w0, vChoice, h0f, evalRelPV1_relPairFn, evalRelPV1_relFstFn,
                  evalRelPV1_relSndFn]
              | succ q => cases q using Fin.cases with
                | zero => simp [yChoice, h0f, evalRelPV1_relFstFn]
                | succ _ => rfl
            have hres := t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle) _ _
              α (consEnv (fstNat (fstNat wΓ)) ρ)
              (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))) s
              ⟨by rw [fstNat_pairNat]
                  exact (relWitnessSat_pos α (consEnv (fstNat (fstNat wΓ)) ρ) 0 rfl).mpr
                    (by simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                      evalPV1Pure_bitLenFunc, weakenRelTerm, evalRelTerm_weaken] using hhex.1),
               ⟨by rw [sndNat_pairNat, fstNat_pairNat]; exact hhex.2,
                by rw [sndNat_pairNat, sndNat_pairNat]
                   exact (relWitnessAll_map_weaken α (fstNat (fstNat wΓ)) ρ _ (sndNat wΓ)).mpr hwΓ.2⟩⟩
              (by rwa [ha] at ho)
            rw [hproj, ha]
            exact (relWitnessAny_map_weaken α (fstNat (fstNat wΓ)) ρ _ _).mp hres
      | .exSharpR _ _ t u φ _ h₁ h₂ => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hev := evalRelPV1_relSigma0bFunc α ρ (.le u (relBitLenTerm t)) rfl
          by_cases hc : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 0
          · have hc' : evalRelPV1 α (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
                (consEnv wΓ ρ) = 0 := by simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptZero hc' hopt
            obtain ⟨ho, hproj_m⟩ := mapOpt ho_b
            have hres := t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) hΓ _
              α ρ wΓ s hwΓ ho
            rw [hproj_b, hproj_m]
            simp only [evalRelPV1_relPairFn, evalRelPV1_zero, evalRelPV1_relSndFn, evalRelPV1_proj,
              consEnv_zero, RelWitnessAny, sndNat_pairNat]
            rcases hres with hle_u | hΔres
            · rw [relWitnessSat_pos α ρ _ rfl] at hle_u; have := hev.2.mpr hle_u; omega
            · exact Or.inr hΔres
          · have hc1 : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 1 := by
              have := hev.1; omega
            have hne : evalRelPV1 α (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
                (consEnv wΓ ρ) ≠ 0 := by simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            obtain ⟨ho, hproj_m⟩ := mapOpt ho_b
            have hres := t12AlphaPLSExtractorFuel_sound n h₂
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) hΓ _
              α ρ wΓ s hwΓ ho
            have hu_le : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
              simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                evalPV1Pure_bitLenFunc] using hev.2.mp hc1
            rw [hproj_b, hproj_m]
            simp only [evalRelPV1_relPairFn, evalRelPV1_relLift2Fn, evalRelPV1_termToFunc,
              evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero,
              RelWitnessAny, fstNat_pairNat, sndNat_pairNat]
            rcases hres with hφu | hΔres
            · left
              rw [relWitnessSat_substOne α ρ u φ _] at hφu
              by_cases h0 : IsRelSigma0b φ = true
              · exact (relWitnessSat_pos α ρ _ h0).mpr ⟨evalRelTerm α ρ u, hu_le,
                  (relWitnessSat_pos α _ _ h0).mp hφu⟩
              · rw [relWitnessSat_neg_loc α ρ _ (Bool.eq_false_iff.mpr h0)]
                simp only [RelWitnessSatStrict, fstNat_pairNat, sndNat_pairNat]
                exact ⟨hu_le, hφu⟩
            · exact Or.inr hΔres
      | .allSharpL _ _ t u φ _ h₁ h₂ => fun hΓ hΔ α ρ wΓ s hwΓ hopt => by
          dsimp only [t12AlphaPLSExtractorFuel] at hopt ⊢
          have hev := evalRelPV1_relSigma0bFunc α ρ (.le u (relBitLenTerm t)) rfl
          by_cases hc : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 0
          · have hc' : evalRelPV1 α (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
                (consEnv wΓ ρ) = 0 := by simpa [evalRelPV1_relLift0Fn] using hc
            obtain ⟨ho_b, hproj_b⟩ := branchOptZero hc' hopt
            obtain ⟨ho_p, hproj_m⟩ := mapOpt ho_b
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_p
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (sndNat wΓ) ρ := by
              funext j; cases j using Fin.cases <;> simp [evalRelPV1_relSndFn]
            have hres := t12AlphaPLSExtractorFuel_sound n h₁
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)) _ _
              α ρ (sndNat wΓ) s hwΓ.2 (by rwa [ha] at ho)
            rw [hproj_b, hproj_m, hproj_p, ha]
            simp only [evalRelPV1_relSndFn, evalRelPV1_proj, consEnv_zero]
            rcases hres with hle_u | hΔres
            · rw [relWitnessSat_pos α ρ _ rfl] at hle_u; have := hev.2.mpr hle_u; omega
            · exact hΔres
          · have hc1 : evalRelPV1 α (relSigma0bFunc (.le u (relBitLenTerm t))) ρ = 1 := by
              have := hev.1; omega
            have hne : evalRelPV1 α (relLift0Fn (relSigma0bFunc (.le u (relBitLenTerm t))))
                (consEnv wΓ ρ) ≠ 0 := by simpa [evalRelPV1_relLift0Fn] using hc
            have hu_le : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) := by
              simpa [RelSat, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure,
                evalPV1Pure_bitLenFunc] using hev.2.mp hc1
            let vu : RelPV1Func (ctx + 1) :=
              if IsRelSigma0b φ then .zero (ctx + 1)
              else relSeqGetFn (relFstFn (.proj 0)) (relLift0Fn u.toFunc)
            obtain ⟨ho_b, hproj_b⟩ := branchOptPos hne hopt
            obtain ⟨ho, hproj_p⟩ := precompOpt ho_b
            have ha : (fun j => evalRelPV1 α
                (Fin.cases (relPairFn vu (relSndFn (.proj 0))) (fun i => .proj i.succ) j)
                (consEnv wΓ ρ)) =
                consEnv (pairNat (evalRelPV1 α vu (consEnv wΓ ρ)) (sndNat wΓ)) ρ := by
              funext j; cases j using Fin.cases <;> simp [evalRelPV1_relPairFn, evalRelPV1_relSndFn]
            have hvu : RelWitnessSat α ρ (φ.subst (relSubstOne u))
                (evalRelPV1 α vu (consEnv wΓ ρ)) := by
              rw [relWitnessSat_substOne α ρ u φ _]
              have hhw := (relWitnessSat_allSharp_loc α ρ t φ (fstNat wΓ)).mp hwΓ.1
              by_cases h0 : IsRelSigma0b φ = true
              · exact (relWitnessSat_pos α _ _ h0).mpr
                  ((relWitnessSat_pos α _ _ h0).mp (hhw (evalRelTerm α ρ u) hu_le))
              · have h0f : IsRelSigma0b φ = false := Bool.eq_false_iff.mpr h0
                simp only [vu, h0f, Bool.false_eq_true, ↓reduceIte, evalRelPV1_relSeqGetFn,
                  evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero, evalRelPV1_relLift0Fn,
                  evalRelPV1_termToFunc]
                exact hhw (evalRelTerm α ρ u) hu_le
            rw [hproj_b, hproj_p, ha]
            exact t12AlphaPLSExtractorFuel_sound n h₂
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hle)) _ hΔ
              α ρ _ s ⟨by rw [fstNat_pairNat]; exact hvu, by rw [sndNat_pairNat]; exact hwΓ.2⟩
              (by rwa [ha] at ho)
      | .allSharpR _ Δ t φ _ h => fun hΓ hΔ => by
          dsimp only [t12AlphaPLSExtractorFuel]
          exact plsAllSharpR_spec (hΔ _ List.mem_cons_self) (allSigma1b_tail hΔ)
            (t12AlphaPLSExtractorFuel_sound n h (Nat.le_of_succ_le_succ hle) _ _)

/-- **Soundness of `t12AlphaPLSExtractor` (`100%` choice-free):**
Every `T12AlphaProof` of a `Σ₁ᵇ(α)` sequent `Γ ⊢ Δ` is constructively witnessed by the explicit
`RelPV1PLSInstance` `t12AlphaPLSExtractor π hΓ hΔ` uniformly across all oracles `α`. -/
theorem t12AlphaPLSExtractor_sound {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : T12AlphaProof ctx Γ Δ) (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ) :
    IsRelPLSSeqWitness Γ Δ (t12AlphaPLSExtractor π hΓ hΔ) :=
  t12AlphaPLSExtractorFuel_sound (relProofDepth π) π le_rfl hΓ hΔ

/-- **Relativized Buss–Krajíček Sequent Witnessing (`t12Alpha_sequent_witnessing_relPLS`):**
Every `T12AlphaProof` over `Σ₁ᵇ(α)` sequents yields a `RelPV1PLSInstance` witnessing `Γ ⊢ Δ`. -/
theorem t12Alpha_sequent_witnessing_relPLS {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ : AllRelSigma1b Γ) (hΔ : AllRelSigma1b Δ) (π : T12AlphaProof ctx Γ Δ) :
    ∃ P : RelPV1PLSInstance (ctx + 1), IsRelPLSSeqWitness Γ Δ P :=
  ⟨t12AlphaPLSExtractor π hΓ hΔ, t12AlphaPLSExtractor_sound π hΓ hΔ⟩

/-- **Constructive `PLS^α` Witnessing for General `Σ₁ᵇ(α)` Consequences of `T¹₂(α)`
(`t12Alpha_general_sigma1b_witnessing_relPLS`):**
For any `Σ₁ᵇ(α)` formula `ψ : RelBussForm ctx` (including disjunctive total search schemas such as
`CPLS(α)`) with a `T12AlphaProof ctx [] [ψ]`, constructs an explicit `P : RelPV1PLSInstance ctx`
whose every local optimum `s` under any oracle `α` and input `ρ` satisfies
`RelWitnessSat α ρ ψ (P.evalProj α ρ s)` (and hence `RelSat α ρ ψ`). -/
def t12Alpha_general_sigma1b_witnessing_relPLS {ctx : Nat} (ψ : RelBussForm ctx)
    (hψ : IsRelSigma1b ψ = true) (π : T12AlphaProof ctx [] [ψ]) :
    { P : RelPV1PLSInstance ctx //
      ∀ (α : Oracle) (ρ : Fin ctx → Nat) (s : Nat),
        P.IsLocalOpt α ρ s →
        RelWitnessSat α ρ ψ (P.evalProj α ρ s) ∧ RelSat α ρ ψ } := by
  have hΓ : AllRelSigma1b ([] : List (RelBussForm ctx)) :=
    fun _ hm => False.elim (List.not_mem_nil hm)
  have hΔ : AllRelSigma1b [ψ] := allSigma1b_cons hψ hΓ
  let P0 := t12AlphaPLSExtractor π hΓ hΔ
  let P : RelPV1PLSInstance ctx :=
    relPlsMap (relFstFn (.proj 0))
      (relPlsPrecomp (Fin.cases (.zero ctx) (fun i => .proj i)) P0)
  refine ⟨P, fun α ρ s hopt => ?_⟩
  dsimp only [P] at hopt ⊢
  obtain ⟨ho_p, hproj_m⟩ := mapOpt hopt
  obtain ⟨ho, hproj_p⟩ := precompOpt ho_p
  have ha : (fun j => evalRelPV1 α (Fin.cases (.zero ctx) (fun i => .proj i) j) ρ) =
      consEnv 0 ρ := by
    funext j; cases j using Fin.cases <;> rfl
  have hout := t12AlphaPLSExtractor_sound π hΓ hΔ α ρ 0 s trivial (by rwa [ha] at ho)
  rw [hproj_m, hproj_p, ha]
  simp only [evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
  rcases hout with hw | hf
  · exact ⟨hw, relWitnessSat_sound α ρ hψ hw⟩
  · exact False.elim hf

/-- **Relativized Buss–Krajíček `∀Σ₁ᵇ(α)` Witnessing (`t12Alpha_sigma1b_witnessing_relPLS`):**
Every `T12AlphaProof ctx [] [.exB t θ]` (`IsRelSigma1b θ = true`) constructively extracts an
explicit `P : RelPV1PLSInstance ctx` whose every local optimum `s` under any oracle `α` and input
`ρ` projects to `y = P.evalProj α ρ s ≤ evalRelTerm α ρ t` satisfying `RelSat α (consEnv y ρ) θ`. -/
def t12Alpha_sigma1b_witnessing_relPLS {ctx : Nat} (t : RelPV1Term ctx)
    (θ : RelBussForm (ctx + 1)) (hθ : IsRelSigma1b θ = true)
    (π : T12AlphaProof ctx [] [.exB t θ]) :
    { P : RelPV1PLSInstance ctx //
      ∀ (α : Oracle) (ρ : Fin ctx → Nat) (s : Nat),
        P.IsLocalOpt α ρ s →
        P.evalProj α ρ s ≤ evalRelTerm α ρ t ∧
        RelSat α (consEnv (P.evalProj α ρ s) ρ) θ } := by
  let ⟨P0, hP0⟩ := t12Alpha_general_sigma1b_witnessing_relPLS (.exB t θ) hθ π
  let P : RelPV1PLSInstance ctx := relPlsMap (relFstFn (.proj 0)) P0
  refine ⟨P, fun α ρ s hopt => ?_⟩
  dsimp only [P] at hopt ⊢
  obtain ⟨ho, hproj_m⟩ := mapOpt hopt
  have hw := (hP0 α ρ s ho).1
  rw [relWitnessSat_neg_loc α ρ _ rfl] at hw
  simp only [RelWitnessSatStrict] at hw
  rw [hproj_m]
  simp only [evalRelPV1_relFstFn, evalRelPV1_proj, consEnv_zero]
  exact ⟨hw.1, relWitnessSat_sound α _ hθ hw.2⟩

end PNP.RelativizedT12PLSWitnessing
