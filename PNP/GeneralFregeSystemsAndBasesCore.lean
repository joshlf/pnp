/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedAndSubstitutionFregeCore
import PNP.FregeTreeAndDepthCore

/-!
# Parameterized Propositional Frege Systems, Finite Boolean Bases, and Kalmár Completeness

This module formalizes parameterized propositional Frege proof systems `FregeSystem B R`
over arbitrary finite Boolean connective bases `B` (`ConnectiveSig`) and arbitrary finite
sets `R` of sound schematic inference rules (`FregeRule B`). It defines both line-based
DAG Frege derivations (`DAGFregeDeriv`, `DAGFregeProof`) and tree-like Frege derivations
(`TreeFregeDeriv`, `TreeFregeProof`), tracks proof-line counts, total symbol sizes,
formula depths, and derivation-tree depths, proves choice-free soundness, establishes
fixed-basis rule-set simulation (`O(L)` lines and `O(S)` tree-like / bounded-fanout
symbol size), and mechanizes generic Kalmár implicational completeness instantiated on
four canonical functionally complete bases:

1. `deMorganBasis` (`{¬, ∧, ∨}`),
2. `implicationNegBasis` (`{¬, →}`),
3. `nandBasis` (`{NAND}`),
4. `xorAndOneBasis` (`{⊕, ∧, ⊤}`).

## Main Components

- **Section 1 (`ConnectiveSig`, `BasisForm`):** finite connective signatures with arbitrary
  arities and truth tables, well-formed `BasisForm B` formulas, AST size/depth, Boolean
  semantics, simultaneous substitution, and `FormulaLang` bridge `basisLang`.
- **Section 2 (`FunctionallyComplete`, `extractBasisOps`):** semantic functional
  completeness, constructive choice-free extraction of canonical connective implementations
  `BasisOps B` via `Acc`-based `constructiveNatFind`, and sufficiency theorems from any
  universal basis (`{¬, →}`, `{NAND}`, `{¬, ∧, ∨}`, `{⊕, ∧, ⊤}`).
- **Section 3 (`DAGFregeDeriv`, `TreeFregeDeriv`, `FregeSystem`):** parameterized DAG and
  tree-like Frege derivations, choice-free soundness (`dagFrege_sound`, `treeFrege_sound`),
  and fixed-basis rule-set simulation (`translateTreeFrege`, `translateDAGFrege`).
- **Section 4 (`implicationallyComplete_of_kalmar` & Canonical Systems):** generic Kalmár
  implicational completeness theorem and verified `FregeSystem` instances for all four
  canonical Boolean bases.
-/

set_option autoImplicit false

namespace PNP.GeneralFregeRobustness

/-! ## Section 1: Finite Connective Signatures (`ConnectiveSig`) & `BasisForm` -/

/-- Finite Boolean connective signature specifying `numConns` connectives,
each connective's arity, and its Boolean truth-table semantics. -/
structure ConnectiveSig where
  numConns : Nat
  arity : Fin numConns → Nat
  sem : (c : Fin numConns) → (Fin (arity c) → Bool) → Bool

/-- Maximum arity among all connectives in `B` (`0` if `numConns = 0`). -/
def ConnectiveSig.maxArity (B : ConnectiveSig) : Nat :=
  (List.finRange B.numConns).foldl (fun m c => max m (B.arity c)) 0

private theorem foldl_max_ge_init (f : Nat → Nat) (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {a : α} (ha : a ∈ xs) :
    f a ≤ xs.foldl (fun m x => max m (f x)) init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | hrest
      · have hle : f a ≤ max init (f a) := Nat.le_max_right _ _
        have hmon : ∀ (zs : List α) (k : Nat), k ≤ zs.foldl (fun m y => max m (f y)) k := by
          intro zs k
          induction zs generalizing k with
          | nil => exact Nat.le_refl _
          | cons z zs ihz => exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
        exact Nat.le_trans hle (hmon xs _)
      · exact ih _ hrest

/-- Every connective's arity in `B` is bounded by `B.maxArity`. -/
theorem ConnectiveSig.arity_le_maxArity (B : ConnectiveSig) (c : Fin B.numConns) :
    B.arity c ≤ B.maxArity :=
  foldl_max_mem B.arity (List.finRange B.numConns) 0 (List.mem_finRange c)

/-- Raw propositional formula AST over connective signature `B`. -/
inductive RawBasisForm (B : ConnectiveSig) : Type where
  | var (v : Nat) : RawBasisForm B
  | app (c : Fin B.numConns) (args : List (RawBasisForm B)) : RawBasisForm B
  deriving Repr

private def rawBasisFormBEq {B : ConnectiveSig} : RawBasisForm B → RawBasisForm B → Bool
  | .var a, .var b => decide (a = b)
  | .app c₁ a₁, .app c₂ a₂ => decide (c₁ = c₂) && rawBasisFormListBEq a₁ a₂
  | _, _ => false
where
  rawBasisFormListBEq : List (RawBasisForm B) → List (RawBasisForm B) → Bool
    | [], [] => true
    | x :: xs, y :: ys => rawBasisFormBEq x y && rawBasisFormListBEq xs ys
    | _, _ => false

mutual
  private theorem rawBasisFormBEq_eq_true_iff {B : ConnectiveSig}
      (x y : RawBasisForm B) : rawBasisFormBEq x y = true ↔ x = y :=
    match x, y with
    | .var a, .var b => by simp [rawBasisFormBEq]
    | .app c₁ a₁, .app c₂ a₂ => by
        simp only [rawBasisFormBEq, Bool.and_eq_true, decide_eq_true_eq, RawBasisForm.app.injEq]
        rw [rawBasisFormListBEq_eq_true_iff a₁ a₂]
    | .var _, .app _ _ => by simp [rawBasisFormBEq]
    | .app _ _, .var _ => by simp [rawBasisFormBEq]
  termination_by sizeOf x

  private theorem rawBasisFormListBEq_eq_true_iff {B : ConnectiveSig}
      (xs ys : List (RawBasisForm B)) :
      rawBasisFormBEq.rawBasisFormListBEq xs ys = true ↔ xs = ys :=
    match xs, ys with
    | [], [] => by simp [rawBasisFormBEq.rawBasisFormListBEq]
    | x :: xs, y :: ys => by
        simp only [rawBasisFormBEq.rawBasisFormListBEq, Bool.and_eq_true, List.cons.injEq]
        rw [rawBasisFormBEq_eq_true_iff x y, rawBasisFormListBEq_eq_true_iff xs ys]
    | [], _ :: _ => by simp [rawBasisFormBEq.rawBasisFormListBEq]
    | _ :: _, [] => by simp [rawBasisFormBEq.rawBasisFormListBEq]
  termination_by sizeOf xs
end

instance (B : ConnectiveSig) : DecidableEq (RawBasisForm B) := fun x y =>
  if h : rawBasisFormBEq x y = true then isTrue ((rawBasisFormBEq_eq_true_iff x y).mp h)
  else isFalse (fun heq => h ((rawBasisFormBEq_eq_true_iff x y).mpr heq))

mutual
  /-- Decidable well-formedness check ensuring every connective application has exact arity. -/
  def RawBasisForm.wf {B : ConnectiveSig} : RawBasisForm B → Bool
    | .var _ => true
    | .app c args => decide (args.length = B.arity c) && RawBasisForm.wfList args

  /-- Helper well-formedness check across an argument list. -/
  def RawBasisForm.wfList {B : ConnectiveSig} : List (RawBasisForm B) → Bool
    | [] => true
    | x :: xs => x.wf && RawBasisForm.wfList xs
end

private theorem RawBasisForm.wfList_eq_all {B : ConnectiveSig} :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.wfList xs = true ↔ ∀ x ∈ xs, x.wf = true
  | [] => by simp [RawBasisForm.wfList]
  | x :: xs => by
      simp only [RawBasisForm.wfList, Bool.and_eq_true, List.mem_cons]
      rw [RawBasisForm.wfList_eq_all xs]
      exact ⟨fun h y hy => by rcases hy with rfl | hr; exact h.1; exact h.2 y hr,
             fun h => ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩⟩

mutual
  /-- Exact AST node count of a `RawBasisForm B` (`≥ 1`). -/
  def RawBasisForm.formSize {B : ConnectiveSig} : RawBasisForm B → Nat
    | .var _ => 1
    | .app _ args => 1 + RawBasisForm.formSizeList args

  /-- Sum of `formSize` across an argument list. -/
  def RawBasisForm.formSizeList {B : ConnectiveSig} : List (RawBasisForm B) → Nat
    | [] => 0
    | x :: xs => x.formSize + RawBasisForm.formSizeList xs
end

private theorem RawBasisForm.formSizeList_eq_sum {B : ConnectiveSig} :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.formSizeList xs = (xs.map RawBasisForm.formSize).sum
  | [] => rfl
  | x :: xs => by
      simp only [RawBasisForm.formSizeList, List.map_cons, List.sum_cons,
        RawBasisForm.formSizeList_eq_sum xs]

/-- Every `RawBasisForm B` has positive AST size (`≥ 1`). -/
theorem RawBasisForm.formSize_pos {B : ConnectiveSig} (φ : RawBasisForm B) :
    1 ≤ φ.formSize := by
  cases φ <;> simp only [RawBasisForm.formSize] <;> omega

mutual
  /-- Connective nesting depth of a `RawBasisForm B` (`0` on variables and nullary constants). -/
  def RawBasisForm.formDepth {B : ConnectiveSig} : RawBasisForm B → Nat
    | .var _ => 0
    | .app _ [] => 0
    | .app _ (x :: xs) => 1 + RawBasisForm.formDepthList (x :: xs)

  /-- Maximum `formDepth` across an argument list. -/
  def RawBasisForm.formDepthList {B : ConnectiveSig} : List (RawBasisForm B) → Nat
    | [] => 0
    | x :: xs => max x.formDepth (RawBasisForm.formDepthList xs)
end

mutual
  private theorem RawBasisForm.formDepth_lt_formSize_rec {B : ConnectiveSig}
      (φ : RawBasisForm B) : φ.formDepth < φ.formSize :=
    match φ with
    | .var _ => by simp [RawBasisForm.formDepth, RawBasisForm.formSize]
    | .app _ [] => by simp [RawBasisForm.formDepth, RawBasisForm.formSize]
    | .app c (x :: xs) => by
        have h1 := RawBasisForm.formDepth_lt_formSize_rec x
        have h2 := RawBasisForm.formDepthList_le_formSizeList_rec xs
        simp only [RawBasisForm.formDepth, RawBasisForm.formDepthList,
          RawBasisForm.formSize, RawBasisForm.formSizeList]
        omega
  termination_by sizeOf φ

  private theorem RawBasisForm.formDepthList_le_formSizeList_rec {B : ConnectiveSig}
      (xs : List (RawBasisForm B)) :
      RawBasisForm.formDepthList xs ≤ RawBasisForm.formSizeList xs :=
    match xs with
    | [] => by simp [RawBasisForm.formDepthList, RawBasisForm.formSizeList]
    | y :: ys => by
        have h1 := RawBasisForm.formDepth_lt_formSize_rec y
        have h2 := RawBasisForm.formDepthList_le_formSizeList_rec ys
        simp only [RawBasisForm.formDepthList, RawBasisForm.formSizeList]
        omega
  termination_by sizeOf xs
end

/-- Connective nesting depth of any `RawBasisForm B` is strictly less than its AST size. -/
theorem RawBasisForm.formDepth_lt_formSize {B : ConnectiveSig} (φ : RawBasisForm B) :
    φ.formDepth < φ.formSize :=
  RawBasisForm.formDepth_lt_formSize_rec φ

mutual
  /-- Boolean truth evaluation of a `RawBasisForm B` under assignment `ρ : Nat → Bool`. -/
  def RawBasisForm.eval {B : ConnectiveSig} (ρ : Nat → Bool) : RawBasisForm B → Bool
    | .var v => ρ v
    | .app c args =>
        let vals := RawBasisForm.evalList ρ args
        B.sem c (fun i => vals[i.val]?.getD false)

  /-- Helper evaluating a list of raw formulas under `ρ`. -/
  def RawBasisForm.evalList {B : ConnectiveSig} (ρ : Nat → Bool) :
      List (RawBasisForm B) → List Bool
    | [] => []
    | x :: xs => x.eval ρ :: RawBasisForm.evalList ρ xs
end

private theorem RawBasisForm.evalList_eq_map {B : ConnectiveSig} (ρ : Nat → Bool) :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.evalList ρ xs = xs.map (RawBasisForm.eval ρ)
  | [] => rfl
  | x :: xs => by simp only [RawBasisForm.evalList, List.map_cons, RawBasisForm.evalList_eq_map ρ xs]

mutual
  /-- Simultaneous variable substitution on `RawBasisForm B`. -/
  def RawBasisForm.subst {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
      RawBasisForm B → RawBasisForm B
    | .var v => σ v
    | .app c args => .app c (RawBasisForm.substList σ args)

  /-- Helper substituting across an argument list. -/
  def RawBasisForm.substList {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
      List (RawBasisForm B) → List (RawBasisForm B)
    | [] => []
    | x :: xs => x.subst σ :: RawBasisForm.substList σ xs
end

private theorem RawBasisForm.substList_eq_map {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.substList σ xs = xs.map (RawBasisForm.subst σ)
  | [] => rfl
  | x :: xs => by
      simp only [RawBasisForm.substList, List.map_cons, RawBasisForm.substList_eq_map σ xs]

/-- Well-formedness is preserved under simultaneous substitution. -/
theorem RawBasisForm.wf_subst {B : ConnectiveSig} (σ : Nat → RawBasisForm B)
    (hσ : ∀ v, (σ v).wf = true) :
    ∀ φ : RawBasisForm B, φ.wf = true → (φ.subst σ).wf = true
  | .var v, _ => hσ v
  | .app c args, hφ => by
      simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq] at hφ
      simp only [RawBasisForm.subst, RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq,
        RawBasisForm.substList_eq_map, List.length_map]
      refine ⟨hφ.1, ?_⟩
      rw [← RawBasisForm.substList_eq_map, RawBasisForm.wfList_eq_all]
      intro y hy
      rw [RawBasisForm.substList_eq_map] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hxwf := (RawBasisForm.wfList_eq_all args).mp hφ.2 x hx
      exact RawBasisForm.wf_subst σ hσ x hxwf
termination_by φ => sizeOf φ

/-- Semantic substitution lemma for `RawBasisForm B`. -/
theorem RawBasisForm.eval_subst {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ (φ : RawBasisForm B) (ρ : Nat → Bool),
      (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ)
  | .var _, _ => rfl
  | .app c args, ρ => by
      simp only [RawBasisForm.subst, RawBasisForm.eval, RawBasisForm.evalList_eq_map,
        RawBasisForm.substList_eq_map, List.map_map, Function.comp_def]
      have hmap : args.map (fun x => (x.subst σ).eval ρ) =
          args.map (fun x => x.eval (fun v => (σ v).eval ρ)) := by
        apply List.map_congr_left
        intro x _
        exact RawBasisForm.eval_subst σ x ρ
      rw [hmap]
termination_by φ => sizeOf φ

/-- Composition of simultaneous substitutions on `RawBasisForm B`. -/
theorem RawBasisForm.subst_comp {B : ConnectiveSig} (σ τ : Nat → RawBasisForm B) :
    ∀ φ : RawBasisForm B, (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ)
  | .var _ => rfl
  | .app c args => by
      simp only [RawBasisForm.subst, RawBasisForm.substList_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      exact RawBasisForm.subst_comp σ τ x
termination_by φ => sizeOf φ

/-- Identity substitution leaves every `RawBasisForm B` unchanged. -/
@[simp] theorem RawBasisForm.subst_var {B : ConnectiveSig} :
    ∀ φ : RawBasisForm B, φ.subst RawBasisForm.var = φ
  | .var _ => rfl
  | .app c args => by
      simp only [RawBasisForm.subst, RawBasisForm.substList_eq_map]
      congr 1
      conv => rhs; rw [← List.map_id args]
      apply List.map_congr_left
      intro x _
      exact RawBasisForm.subst_var x
termination_by φ => sizeOf φ

mutual
  /-- Decidable check for whether variable `v` occurs in `RawBasisForm B`. -/
  def RawBasisForm.occursIn {B : ConnectiveSig} (v : Nat) : RawBasisForm B → Bool
    | .var w => decide (v = w)
    | .app _ args => RawBasisForm.occursInList v args

  /-- Variable occurrence check across an argument list. -/
  def RawBasisForm.occursInList {B : ConnectiveSig} (v : Nat) : List (RawBasisForm B) → Bool
    | [] => false
    | x :: xs => x.occursIn v || RawBasisForm.occursInList v xs
end

private theorem RawBasisForm.occursInList_eq_any {B : ConnectiveSig} (v : Nat) :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.occursInList v xs = xs.any (fun x => x.occursIn v)
  | [] => rfl
  | x :: xs => by
      simp only [RawBasisForm.occursInList, List.any_cons, RawBasisForm.occursInList_eq_any v xs]

/-- Substitutions agreeing on all occurring variables produce identical results. -/
theorem RawBasisForm.subst_congr_occurs {B : ConnectiveSig} {σ₁ σ₂ : Nat → RawBasisForm B} :
    ∀ φ : RawBasisForm B, (∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) →
      φ.subst σ₁ = φ.subst σ₂
  | .var w, h => h w (decide_eq_true rfl)
  | .app c args, h => by
      simp only [RawBasisForm.subst, RawBasisForm.substList_eq_map]
      congr 1
      apply List.map_congr_left
      intro x hx
      refine RawBasisForm.subst_congr_occurs x (fun v hv => h v ?_)
      simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true]
      exact ⟨x, hx, hv⟩
termination_by φ => sizeOf φ

/-- Evaluations agreeing on all occurring variables give equal Boolean truth values. -/
theorem RawBasisForm.eval_congr_occurs {B : ConnectiveSig} {ρ₁ ρ₂ : Nat → Bool} :
    ∀ φ : RawBasisForm B, (∀ v, φ.occursIn v = true → ρ₁ v = ρ₂ v) →
      φ.eval ρ₁ = φ.eval ρ₂
  | .var w, h => h w (decide_eq_true rfl)
  | .app c args, h => by
      simp only [RawBasisForm.eval, RawBasisForm.evalList_eq_map]
      have hmap : args.map (RawBasisForm.eval ρ₁) = args.map (RawBasisForm.eval ρ₂) := by
        apply List.map_congr_left
        intro x hx
        refine RawBasisForm.eval_congr_occurs x (fun v hv => h v ?_)
        simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true]
        exact ⟨x, hx, hv⟩
      rw [hmap]
termination_by φ => sizeOf φ

private theorem sum_map_le_mul_sum {α : Type} (f g : α → Nat) (M : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x * M) →
      (xs.map f).sum ≤ (xs.map g).sum * M
  | [], _ => by simp
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_mul_sum f g M xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      omega

/-- Upper bound on `(φ.subst σ).formSize` in terms of `φ.formSize` and max substituted size. -/
theorem RawBasisForm.formSize_subst_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ (φ : RawBasisForm B) (M : Nat), 1 ≤ M →
      (∀ v, φ.occursIn v = true → (σ v).formSize ≤ M) →
      (φ.subst σ).formSize ≤ φ.formSize * M
  | .var w, M, _, hbound => by
      simpa [RawBasisForm.subst, RawBasisForm.formSize] using hbound w (decide_eq_true rfl)
  | .app c args, M, hM, hbound => by
      simp only [RawBasisForm.subst, RawBasisForm.formSize, RawBasisForm.formSizeList_eq_sum,
        RawBasisForm.substList_eq_map, List.map_map, Function.comp_def, Nat.add_mul, Nat.one_mul]
      have hsum := sum_map_le_mul_sum (fun x => (x.subst σ).formSize) RawBasisForm.formSize M args
        (fun x hx => by
          refine RawBasisForm.formSize_subst_le σ x M hM (fun v hv => hbound v ?_)
          simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true]
          exact ⟨x, hx, hv⟩)
      omega
termination_by φ => sizeOf φ

/-- Any occurring variable's substituted size is bounded by `(φ.subst σ).formSize`. -/
theorem RawBasisForm.formSize_occurs_var_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ (φ : RawBasisForm B) (v : Nat), φ.occursIn v = true →
      (σ v).formSize ≤ (φ.subst σ).formSize
  | .var w, v, hv => by
      have heq : v = w := of_decide_eq_true hv
      subst heq; exact Nat.le_refl _
  | .app c args, v, hv => by
      simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true] at hv
      obtain ⟨x, hx, hxv⟩ := hv
      have ih := RawBasisForm.formSize_occurs_var_le σ x v hxv
      have hmem : (x.subst σ).formSize ∈ ((args.map (RawBasisForm.subst σ)).map RawBasisForm.formSize) :=
        List.mem_map.mpr ⟨x.subst σ, List.mem_map_of_mem hx, rfl⟩
      have hsum := FregeTreeAndDepth.nat_le_sum_of_mem hmem
      simp only [RawBasisForm.subst, RawBasisForm.formSize, RawBasisForm.formSizeList_eq_sum,
        RawBasisForm.substList_eq_map]
      omega
termination_by φ => sizeOf φ

mutual
  /-- Strict upper bound `v + 1` above all variables occurring in `RawBasisForm B`. -/
  def RawBasisForm.maxVarSucc {B : ConnectiveSig} : RawBasisForm B → Nat
    | .var v => v + 1
    | .app _ args => RawBasisForm.maxVarSuccList args

  /-- Maximum `maxVarSucc` across an argument list. -/
  def RawBasisForm.maxVarSuccList {B : ConnectiveSig} : List (RawBasisForm B) → Nat
    | [] => 0
    | x :: xs => max x.maxVarSucc (RawBasisForm.maxVarSuccList xs)
end

private theorem RawBasisForm.maxVarSuccList_eq_foldl {B : ConnectiveSig} :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.maxVarSuccList xs = xs.foldl (fun m x => max m x.maxVarSucc) 0
  | [] => rfl
  | x :: xs => by
      -- verify directly via foldl properties
      have hmono : ∀ (ys : List (RawBasisForm B)) (a b : Nat),
          max a (ys.foldl (fun m y => max m y.maxVarSucc) b) =
            ys.foldl (fun m y => max m y.maxVarSucc) (max a b) := by
        intro ys
        induction ys with
        | nil => intro a b; rfl
        | cons y ys ihy =>
            intro a b
            simp only [List.foldl_cons, Nat.max_assoc]
            exact ihy a (max b y.maxVarSucc)
      simp only [RawBasisForm.maxVarSuccList, List.foldl_cons, Nat.zero_max,
        RawBasisForm.maxVarSuccList_eq_foldl xs, hmono]
      congr 1
      exact Nat.max_comm _ _

/-- If `v` occurs in `φ`, then `v < φ.maxVarSucc`. -/
theorem RawBasisForm.lt_maxVarSucc_of_occursIn {B : ConnectiveSig} :
    ∀ {φ : RawBasisForm B} {v : Nat}, φ.occursIn v = true → v < φ.maxVarSucc
  | .var w, v, hv => by
      have heq : v = w := of_decide_eq_true hv
      subst heq; exact Nat.lt_succ_self v
  | .app c args, v, hv => by
      simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true] at hv
      obtain ⟨x, hx, hxv⟩ := hv
      have ih := RawBasisForm.lt_maxVarSucc_of_occursIn hxv
      have hle := foldl_max_mem RawBasisForm.maxVarSucc args 0 hx
      simp only [RawBasisForm.maxVarSucc, RawBasisForm.maxVarSuccList_eq_foldl]
      omega
termination_by φ => sizeOf φ

/-- If every variable in `φ` is strictly below `k`, then `φ.maxVarSucc ≤ k`. -/
theorem RawBasisForm.maxVarSucc_le_of_all_lt {B : ConnectiveSig} :
    ∀ {φ : RawBasisForm B} {k : Nat},
      (∀ v, φ.occursIn v = true → v < k) → φ.maxVarSucc ≤ k
  | .var w, k, h => h w (decide_eq_true rfl)
  | .app c args, k, h => by
      have hfold : ∀ (xs : List (RawBasisForm B)) (init : Nat),
          init ≤ k → (∀ x ∈ xs, x.maxVarSucc ≤ k) →
          xs.foldl (fun m x => max m x.maxVarSucc) init ≤ k := by
        intro xs
        induction xs with
        | nil => intro init hi _; exact hi
        | cons x xs ih =>
            intro init hi hxs
            exact ih (max init x.maxVarSucc)
              (Nat.max_le.mpr ⟨hi, hxs x List.mem_cons_self⟩)
              (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      simp only [RawBasisForm.maxVarSucc, RawBasisForm.maxVarSuccList_eq_foldl]
      refine hfold args 0 (Nat.zero_le k) fun x hx => ?_
      refine RawBasisForm.maxVarSucc_le_of_all_lt (fun v hv => h v ?_)
      simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true]
      exact ⟨x, hx, hv⟩
termination_by φ => sizeOf φ

/-- Well-formed propositional formula over connective basis `B`. -/
def BasisForm (B : ConnectiveSig) : Type :=
  { raw : RawBasisForm B // raw.wf = true }

instance (B : ConnectiveSig) : DecidableEq (BasisForm B) :=
  inferInstanceAs (DecidableEq { raw : RawBasisForm B // raw.wf = true })

instance (B : ConnectiveSig) : Inhabited (BasisForm B) :=
  ⟨⟨.var 0, rfl⟩⟩

namespace BasisForm

/-- Variable formula `var v` in `BasisForm B`. -/
def var {B : ConnectiveSig} (v : Nat) : BasisForm B :=
  ⟨.var v, rfl⟩

/-- Construct a well-formed connective application from a `Fin (B.arity c)` vector of children. -/
def app {B : ConnectiveSig} (c : Fin B.numConns) (args : Fin (B.arity c) → BasisForm B) :
    BasisForm B :=
  ⟨.app c (List.ofFn (fun i => (args i).val)), by
    simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn,
      RawBasisForm.wfList_eq_all, true_and]
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (args i).property⟩

/-- Construct a well-formed connective application from a list of exact length `B.arity c`. -/
def appList {B : ConnectiveSig} (c : Fin B.numConns) (args : List (BasisForm B))
    (hlen : args.length = B.arity c) : BasisForm B :=
  ⟨.app c (args.map (fun x => x.val)), by
    simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
    refine ⟨hlen, ?_⟩
    rw [RawBasisForm.wfList_eq_all]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property⟩

/-- Exact AST size of a `BasisForm B` (`≥ 1`). -/
def formSize {B : ConnectiveSig} (φ : BasisForm B) : Nat :=
  φ.val.formSize

/-- Connective nesting depth of a `BasisForm B`. -/
def formDepth {B : ConnectiveSig} (φ : BasisForm B) : Nat :=
  φ.val.formDepth

/-- Boolean truth evaluation of a `BasisForm B`. -/
def eval {B : ConnectiveSig} (ρ : Nat → Bool) (φ : BasisForm B) : Bool :=
  φ.val.eval ρ

/-- Simultaneous substitution on `BasisForm B`. -/
def subst {B : ConnectiveSig} (σ : Nat → BasisForm B) (φ : BasisForm B) : BasisForm B :=
  ⟨φ.val.subst (fun v => (σ v).val),
    RawBasisForm.wf_subst (fun v => (σ v).val) (fun v => (σ v).property) φ.val φ.property⟩

/-- Variable occurrence predicate on `BasisForm B`. -/
def occursIn {B : ConnectiveSig} (v : Nat) (φ : BasisForm B) : Bool :=
  φ.val.occursIn v

/-- Strict upper bound on variable indices occurring in `BasisForm B`. -/
def maxVarSucc {B : ConnectiveSig} (φ : BasisForm B) : Nat :=
  φ.val.maxVarSucc

/-- Extensional equality on `BasisForm B` from underlying `RawBasisForm B` equality. -/
theorem ext {B : ConnectiveSig} {φ ψ : BasisForm B} (h : φ.val = ψ.val) : φ = ψ :=
  Subtype.ext h

/-- Positive size bound (`1 ≤ φ.formSize`). -/
theorem formSize_pos {B : ConnectiveSig} (φ : BasisForm B) : 1 ≤ φ.formSize :=
  φ.val.formSize_pos

/-- Depth is strictly below AST size (`φ.formDepth < φ.formSize`). -/
theorem formDepth_lt_formSize {B : ConnectiveSig} (φ : BasisForm B) :
    φ.formDepth < φ.formSize :=
  φ.val.formDepth_lt_formSize

/-- Variable occurrence on `.var u`. -/
@[simp] theorem occursIn_var {B : ConnectiveSig} (u v : Nat) :
    (BasisForm.var u : BasisForm B).occursIn v = decide (v = u) := rfl

/-- Evaluation of `.var v`. -/
@[simp] theorem eval_var {B : ConnectiveSig} (ρ : Nat → Bool) (v : Nat) :
    (BasisForm.var v : BasisForm B).eval ρ = ρ v := rfl

/-- Evaluation of `.app c args`. -/
@[simp] theorem eval_app {B : ConnectiveSig} (ρ : Nat → Bool) (c : Fin B.numConns)
    (args : Fin (B.arity c) → BasisForm B) :
    (BasisForm.app c args).eval ρ = B.sem c (fun i => (args i).eval ρ) := by
  dsimp only [BasisForm.eval, BasisForm.app, RawBasisForm.eval]
  rw [RawBasisForm.evalList_eq_map, List.map_ofFn]
  congr 1
  funext i
  simp [i.isLt]

/-- Substitution on `.var v`. -/
@[simp] theorem subst_var_at {B : ConnectiveSig} (σ : Nat → BasisForm B) (v : Nat) :
    (BasisForm.var v : BasisForm B).subst σ = σ v :=
  Subtype.ext rfl

/-- Substitution distributes over `.app c args`. -/
@[simp] theorem subst_app {B : ConnectiveSig} (σ : Nat → BasisForm B) (c : Fin B.numConns)
    (args : Fin (B.arity c) → BasisForm B) :
    (BasisForm.app c args).subst σ = BasisForm.app c (fun i => (args i).subst σ) := by
  apply Subtype.ext
  dsimp only [BasisForm.subst, BasisForm.app, RawBasisForm.subst]
  rw [RawBasisForm.substList_eq_map, List.map_ofFn]
  rfl

/-- Semantic substitution lemma for `BasisForm B`. -/
theorem eval_subst {B : ConnectiveSig} (σ : Nat → BasisForm B) (φ : BasisForm B)
    (ρ : Nat → Bool) :
    (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ) :=
  RawBasisForm.eval_subst (fun v => (σ v).val) φ.val ρ

/-- Composition of substitutions on `BasisForm B`. -/
theorem subst_comp {B : ConnectiveSig} (σ τ : Nat → BasisForm B) (φ : BasisForm B) :
    (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ) :=
  Subtype.ext (RawBasisForm.subst_comp (fun v => (σ v).val) (fun v => (τ v).val) φ.val)

/-- Identity substitution fixes every `BasisForm B`. -/
@[simp] theorem subst_id {B : ConnectiveSig} (φ : BasisForm B) :
    φ.subst BasisForm.var = φ :=
  Subtype.ext (RawBasisForm.subst_var φ.val)

/-- Substitutions agreeing on occurring variables yield equal `BasisForm B` formulas. -/
theorem subst_congr_occurs {B : ConnectiveSig} {σ₁ σ₂ : Nat → BasisForm B}
    (φ : BasisForm B) (h : ∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) :
    φ.subst σ₁ = φ.subst σ₂ :=
  Subtype.ext (RawBasisForm.subst_congr_occurs φ.val (fun v hv => congrArg Subtype.val (h v hv)))

/-- Evaluations agreeing on occurring variables give equal Boolean truth values. -/
theorem eval_congr_occurs {B : ConnectiveSig} {ρ₁ ρ₂ : Nat → Bool}
    (φ : BasisForm B) (h : ∀ v, φ.occursIn v = true → ρ₁ v = ρ₂ v) :
    φ.eval ρ₁ = φ.eval ρ₂ :=
  RawBasisForm.eval_congr_occurs φ.val h

/-- Size bound under simultaneous substitution for `BasisForm B`. -/
theorem formSize_subst_le {B : ConnectiveSig} (σ : Nat → BasisForm B) (φ : BasisForm B)
    (M : Nat) (hM : 1 ≤ M) (hbound : ∀ v, φ.occursIn v = true → (σ v).formSize ≤ M) :
    (φ.subst σ).formSize ≤ φ.formSize * M :=
  RawBasisForm.formSize_subst_le (fun v => (σ v).val) φ.val M hM hbound

/-- Any occurring variable's substituted size is bounded by `(φ.subst σ).formSize`. -/
theorem formSize_occurs_var_le {B : ConnectiveSig} (σ : Nat → BasisForm B)
    (φ : BasisForm B) (v : Nat) (hv : φ.occursIn v = true) :
    (σ v).formSize ≤ (φ.subst σ).formSize :=
  RawBasisForm.formSize_occurs_var_le (fun v => (σ v).val) φ.val v hv

/-- Size of `BasisForm.var v` is `1`. -/
@[simp] theorem formSize_var {B : ConnectiveSig} (v : Nat) :
    (BasisForm.var v : BasisForm B).formSize = 1 := rfl

/-- Size of `BasisForm.app c args` is `1` plus sum of child sizes. -/
theorem formSize_app {B : ConnectiveSig} (c : Fin B.numConns)
    (args : Fin (B.arity c) → BasisForm B) :
    (BasisForm.app c args).formSize =
      1 + ((List.finRange (B.arity c)).map (fun i => (args i).formSize)).sum := by
  dsimp only [BasisForm.formSize, BasisForm.app, RawBasisForm.formSize]
  rw [RawBasisForm.formSizeList_eq_sum]
  congr 1
  simp [List.ofFn_eq_map, List.map_map]
  rfl

/-- Depth of `BasisForm.var v` is `0`. -/
@[simp] theorem formDepth_var {B : ConnectiveSig} (v : Nat) :
    (BasisForm.var v : BasisForm B).formDepth = 0 := rfl

private theorem formDepthList_le_iff {B : ConnectiveSig} (D : Nat) :
    ∀ xs : List (RawBasisForm B),
      RawBasisForm.formDepthList xs ≤ D ↔ ∀ x ∈ xs, x.formDepth ≤ D
  | [] => by simp [RawBasisForm.formDepthList]
  | x :: xs => by
      simp only [RawBasisForm.formDepthList, Nat.max_le, List.mem_cons]
      rw [formDepthList_le_iff D xs]
      exact ⟨fun h y hy => by rcases hy with rfl | hr; exact h.1; exact h.2 y hr,
             fun h => ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩⟩

/-- Upper bound on `formDepth` of `app c args` given child depth bound `D`. -/
theorem formDepth_app_le {B : ConnectiveSig} (c : Fin B.numConns)
    (args : Fin (B.arity c) → BasisForm B) (D : Nat)
    (hD : ∀ i : Fin (B.arity c), (args i).formDepth ≤ D) :
    (BasisForm.app c args).formDepth ≤ D + 1 := by
  dsimp only [BasisForm.formDepth, BasisForm.app]
  cases hlist : List.ofFn (fun i => (args i).val) with
  | nil => simp [RawBasisForm.formDepth]
  | cons y ys =>
      have hmem : ∀ x ∈ y :: ys, x.formDepth ≤ D := by
        intro x hx
        rw [← hlist] at hx
        obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx
        exact hD i
      have hdl := (formDepthList_le_iff D (y :: ys)).mpr hmem
      simp only [RawBasisForm.formDepth]
      omega

/-- Connective depth under substitution satisfies `(φ.subst σ).formDepth ≤ φ.formDepth + D`. -/
theorem RawBasisForm.formDepth_subst_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ (φ : RawBasisForm B) (D : Nat),
      (∀ v, φ.occursIn v = true → (σ v).formDepth ≤ D) →
      (φ.subst σ).formDepth ≤ φ.formDepth + D
  | .var v, D, h => by
      have h1 := h v (decide_eq_true rfl)
      simp only [RawBasisForm.subst, RawBasisForm.formDepth]
      omega
  | .app c [], D, _ => by
      simp [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth]
  | .app c (x :: xs), D, h => by
      have hmem : ∀ y ∈ x :: xs,
          (y.subst σ).formDepth ≤ RawBasisForm.formDepthList (x :: xs) + D := by
        intro y hy
        have ih := RawBasisForm.formDepth_subst_le σ y D (fun v hv => by
          apply h v
          simp only [RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any, List.any_eq_true]
          exact ⟨y, hy, hv⟩)
        have hdl : y.formDepth ≤ RawBasisForm.formDepthList (x :: xs) := by
          rcases List.mem_cons.mp hy with rfl | hrest
          · simp [RawBasisForm.formDepthList]
          · have h2 := (formDepthList_le_iff (RawBasisForm.formDepthList xs) xs).mp (Nat.le_refl _) y hrest
            simp only [RawBasisForm.formDepthList]
            omega
        omega
      have hsub : RawBasisForm.substList σ (x :: xs) =
          (x.subst σ) :: RawBasisForm.substList σ xs := rfl
      simp only [RawBasisForm.subst, hsub, RawBasisForm.formDepth]
      have hlist := (formDepthList_le_iff (RawBasisForm.formDepthList (x :: xs) + D)
        ((x.subst σ) :: RawBasisForm.substList σ xs)).mpr (fun z hz => by
          rw [← hsub, RawBasisForm.substList_eq_map] at hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact hmem y hy)
      omega
termination_by φ => sizeOf φ

/-- Connective nesting depth bound under simultaneous substitution. -/
theorem formDepth_subst_le {B : ConnectiveSig} (σ : Nat → BasisForm B) (φ : BasisForm B)
    (D : Nat) (hD : ∀ v, φ.occursIn v = true → (σ v).formDepth ≤ D) :
    (φ.subst σ).formDepth ≤ φ.formDepth + D :=
  RawBasisForm.formDepth_subst_le (fun v => (σ v).val) φ.val D hD

/-- If `v` occurs in `φ`, then `v < φ.maxVarSucc`. -/
theorem lt_maxVarSucc_of_occursIn {B : ConnectiveSig} {φ : BasisForm B} {v : Nat}
    (hv : φ.occursIn v = true) : v < φ.maxVarSucc :=
  RawBasisForm.lt_maxVarSucc_of_occursIn hv

/-- If all occurring variables in `φ` are `< k`, then `φ.maxVarSucc ≤ k`. -/
theorem maxVarSucc_le_of_all_lt {B : ConnectiveSig} {φ : BasisForm B} {k : Nat}
    (h : ∀ v, φ.occursIn v = true → v < k) : φ.maxVarSucc ≤ k :=
  RawBasisForm.maxVarSucc_le_of_all_lt h

end BasisForm

/-- Canonical `ExtendedAndSubstitutionFrege.FormulaLang` adapter for `BasisForm B`
given any closed falsity witness `bot : BasisForm B`. -/
def basisLang (B : ConnectiveSig) (bot : BasisForm B) :
    ExtendedAndSubstitutionFrege.FormulaLang where
  Form := BasisForm B
  decEq := inferInstance
  inhab := inferInstance
  formSize := BasisForm.formSize
  formSize_pos := BasisForm.formSize_pos
  eval := BasisForm.eval
  subst := BasisForm.subst
  varForm := BasisForm.var
  botForm := bot
  occursIn := BasisForm.occursIn
  eval_subst := BasisForm.eval_subst
  subst_comp := BasisForm.subst_comp
  subst_varForm := BasisForm.subst_id
  subst_congr_occurs := fun _ _ φ h => BasisForm.subst_congr_occurs φ h
  formSize_subst_le := fun σ φ M hM hb => BasisForm.formSize_subst_le σ φ M hM hb
  formSize_occurs_var_le := BasisForm.formSize_occurs_var_le

/-! ## Section 2: Functional Completeness & Choice-Free Connective Extraction -/

/-- A `BasisForm B` computes a `k`-ary Boolean function `f` iff all its variables are `< k`
and its evaluation matches `f` under every valuation. -/
def BasisForm.Computes {B : ConnectiveSig} (φ : BasisForm B) (k : Nat)
    (f : (Fin k → Bool) → Bool) : Prop :=
  (∀ v, φ.occursIn v = true → v < k) ∧
  (∀ ρ : Nat → Bool, φ.eval ρ = f (fun i => ρ i.val))

/-- Semantic functional completeness of a Boolean basis `B`: every positive-arity
Boolean truth function (`k ≥ 1`) is computed by some `BasisForm B`. (Constant `0`-ary truth
functions are equivalently computed modulo dummy variable `0`, see `BasisForm.Computes 1`.) -/
def FunctionallyComplete (B : ConnectiveSig) : Prop :=
  ∀ (k : Nat), 1 ≤ k → ∀ (f : (Fin k → Bool) → Bool), ∃ φ : BasisForm B, φ.Computes k f

/-- Constructive bundle of derived Boolean connective templates over basis `B`. Constants `botF`
and `topF` use at most dummy variable `0` (`Computes 1`), accommodating variable-preserving bases
such as `{¬, →}` and `{NAND}` alongside zero-ary-constant bases. -/
structure BasisOps (B : ConnectiveSig) where
  botF : BasisForm B
  bot_spec : botF.Computes 1 (fun _ => false)
  topF : BasisForm B
  top_spec : topF.Computes 1 (fun _ => true)
  negF : BasisForm B
  neg_spec : negF.Computes 1 (fun a => !(a 0))
  andF : BasisForm B
  and_spec : andF.Computes 2 (fun a => a 0 && a 1)
  orF : BasisForm B
  or_spec : orF.Computes 2 (fun a => a 0 || a 1)
  impF : BasisForm B
  imp_spec : impF.Computes 2 (fun a => !(a 0) || a 1)
  iffF : BasisForm B
  iff_spec : iffF.Computes 2 (fun a => a 0 == a 1)
  iteF : BasisForm B
  ite_spec : iteF.Computes 3 (fun a => if a 0 then a 1 else a 2)

namespace BasisOps

/-- Derived negation `¬φ` using `ops.negF`. -/
def neg {B : ConnectiveSig} (ops : BasisOps B) (φ : BasisForm B) : BasisForm B :=
  ops.negF.subst (fun _ => φ)

/-- Derived conjunction `φ ∧ ψ` using `ops.andF`. -/
def and {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) : BasisForm B :=
  ops.andF.subst (fun v => if v = 0 then φ else ψ)

/-- Derived disjunction `φ ∨ ψ` using `ops.orF`. -/
def or {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) : BasisForm B :=
  ops.orF.subst (fun v => if v = 0 then φ else ψ)

/-- Derived implication `φ → ψ` using `ops.impF`. -/
def imp {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) : BasisForm B :=
  ops.impF.subst (fun v => if v = 0 then φ else ψ)

/-- Derived biconditional `φ ↔ ψ` using `ops.iffF`. -/
def iff {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) : BasisForm B :=
  ops.iffF.subst (fun v => if v = 0 then φ else ψ)

/-- Derived conditional `ite c t f` using `ops.iteF`. -/
def ite {B : ConnectiveSig} (ops : BasisOps B) (c t f : BasisForm B) : BasisForm B :=
  ops.iteF.subst (fun v => if v = 0 then c else if v = 1 then t else f)

/-- Maximum template size across all 8 operators in `ops`. -/
def maxOpSize {B : ConnectiveSig} (ops : BasisOps B) : Nat :=
  max (max (max ops.botF.formSize ops.topF.formSize) (max ops.negF.formSize ops.andF.formSize))
      (max (max ops.orF.formSize ops.impF.formSize) (max ops.iffF.formSize ops.iteF.formSize))

/-- Maximum template depth across all 8 operators in `ops`. -/
def maxOpDepth {B : ConnectiveSig} (ops : BasisOps B) : Nat :=
  max (max (max ops.botF.formDepth ops.topF.formDepth) (max ops.negF.formDepth ops.andF.formDepth))
      (max (max ops.orF.formDepth ops.impF.formDepth) (max ops.iffF.formDepth ops.iteF.formDepth))

/-- Semantic evaluation of `ops.botF`. -/
@[simp] theorem eval_bot {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool) :
    ops.botF.eval ρ = false :=
  ops.bot_spec.2 ρ

/-- Semantic evaluation of `ops.topF`. -/
@[simp] theorem eval_top {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool) :
    ops.topF.eval ρ = true :=
  ops.top_spec.2 ρ

/-- Semantic evaluation of `ops.neg φ`. -/
@[simp] theorem eval_neg {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool)
    (φ : BasisForm B) : (ops.neg φ).eval ρ = !(φ.eval ρ) := by
  dsimp only [BasisOps.neg]
  rw [BasisForm.eval_subst]
  exact ops.neg_spec.2 _

/-- Semantic evaluation of `ops.and φ ψ`. -/
@[simp] theorem eval_and {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool)
    (φ ψ : BasisForm B) : (ops.and φ ψ).eval ρ = (φ.eval ρ && ψ.eval ρ) := by
  dsimp only [BasisOps.and]
  rw [BasisForm.eval_subst]
  exact ops.and_spec.2 _

/-- Semantic evaluation of `ops.or φ ψ`. -/
@[simp] theorem eval_or {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool)
    (φ ψ : BasisForm B) : (ops.or φ ψ).eval ρ = (φ.eval ρ || ψ.eval ρ) := by
  dsimp only [BasisOps.or]
  rw [BasisForm.eval_subst]
  exact ops.or_spec.2 _

/-- Semantic evaluation of `ops.imp φ ψ`. -/
@[simp] theorem eval_imp {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool)
    (φ ψ : BasisForm B) : (ops.imp φ ψ).eval ρ = (!(φ.eval ρ) || ψ.eval ρ) := by
  dsimp only [BasisOps.imp]
  rw [BasisForm.eval_subst]
  exact ops.imp_spec.2 _

/-- Semantic evaluation of `ops.iff φ ψ`. -/
@[simp] theorem eval_iff {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool)
    (φ ψ : BasisForm B) : (ops.iff φ ψ).eval ρ = (φ.eval ρ == ψ.eval ρ) := by
  dsimp only [BasisOps.iff]
  rw [BasisForm.eval_subst]
  exact ops.iff_spec.2 _

/-- Semantic evaluation of `ops.ite c t f`. -/
@[simp] theorem eval_ite {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool)
    (c t f : BasisForm B) :
    (ops.ite c t f).eval ρ = if c.eval ρ then t.eval ρ else f.eval ρ := by
  dsimp only [BasisOps.ite]
  rw [BasisForm.eval_subst]
  exact ops.ite_spec.2 _

/-- Substitution fixing `var 0` leaves `ops.botF` unchanged. -/
theorem subst_bot {B : ConnectiveSig} (ops : BasisOps B) {σ : Nat → BasisForm B}
    (h0 : σ 0 = BasisForm.var 0) :
    ops.botF.subst σ = ops.botF := by
  calc ops.botF.subst σ
      = ops.botF.subst BasisForm.var := BasisForm.subst_congr_occurs _ (fun v hv => by
          have := ops.bot_spec.1 v hv
          have hv0 : v = 0 := by omega
          subst hv0; exact h0)
    _ = ops.botF := BasisForm.subst_id _

/-- Substitution fixing `var 0` leaves `ops.topF` unchanged. -/
theorem subst_top {B : ConnectiveSig} (ops : BasisOps B) {σ : Nat → BasisForm B}
    (h0 : σ 0 = BasisForm.var 0) :
    ops.topF.subst σ = ops.topF := by
  calc ops.topF.subst σ
      = ops.topF.subst BasisForm.var := BasisForm.subst_congr_occurs _ (fun v hv => by
          have := ops.top_spec.1 v hv
          have hv0 : v = 0 := by omega
          subst hv0; exact h0)
    _ = ops.topF := BasisForm.subst_id _

/-- Substitution distributes over `ops.neg`. -/
@[simp] theorem subst_neg {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B)
    (φ : BasisForm B) : (ops.neg φ).subst σ = ops.neg (φ.subst σ) := by
  dsimp only [BasisOps.neg]
  rw [BasisForm.subst_comp]

/-- Substitution distributes over `ops.and`. -/
@[simp] theorem subst_and {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B)
    (φ ψ : BasisForm B) : (ops.and φ ψ).subst σ = ops.and (φ.subst σ) (ψ.subst σ) := by
  dsimp only [BasisOps.and]
  rw [BasisForm.subst_comp]
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hlt := ops.and_spec.1 v hv
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl <;> simp

/-- Substitution distributes over `ops.or`. -/
@[simp] theorem subst_or {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B)
    (φ ψ : BasisForm B) : (ops.or φ ψ).subst σ = ops.or (φ.subst σ) (ψ.subst σ) := by
  dsimp only [BasisOps.or]
  rw [BasisForm.subst_comp]
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hlt := ops.or_spec.1 v hv
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl <;> simp

/-- Substitution distributes over `ops.imp`. -/
@[simp] theorem subst_imp {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B)
    (φ ψ : BasisForm B) : (ops.imp φ ψ).subst σ = ops.imp (φ.subst σ) (ψ.subst σ) := by
  dsimp only [BasisOps.imp]
  rw [BasisForm.subst_comp]
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hlt := ops.imp_spec.1 v hv
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl <;> simp

/-- Substitution distributes over `ops.iff`. -/
@[simp] theorem subst_iff {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B)
    (φ ψ : BasisForm B) : (ops.iff φ ψ).subst σ = ops.iff (φ.subst σ) (ψ.subst σ) := by
  dsimp only [BasisOps.iff]
  rw [BasisForm.subst_comp]
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hlt := ops.iff_spec.1 v hv
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl <;> simp

/-- Substitution distributes over `ops.ite`. -/
@[simp] theorem subst_ite {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B)
    (c t f : BasisForm B) :
    (ops.ite c t f).subst σ = ops.ite (c.subst σ) (t.subst σ) (f.subst σ) := by
  dsimp only [BasisOps.ite]
  rw [BasisForm.subst_comp]
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hlt := ops.ite_spec.1 v hv
  have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv012 with rfl | rfl | rfl <;> simp

/-- Size bound for `ops.neg φ`. -/
theorem formSize_neg_le {B : ConnectiveSig} (ops : BasisOps B) (φ : BasisForm B) :
    (ops.neg φ).formSize ≤ ops.maxOpSize * φ.formSize := by
  have hle : ops.negF.formSize ≤ ops.maxOpSize := by
    dsimp only [maxOpSize]; omega
  have h := BasisForm.formSize_subst_le (fun _ => φ) ops.negF φ.formSize φ.formSize_pos
    (fun _ _ => Nat.le_refl _)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hle)

/-- Size bound for binary `ops.and`, `ops.or`, `ops.imp`, `ops.iff`. -/
theorem formSize_bin_le {B : ConnectiveSig} (ops : BasisOps B)
    {tmpl : BasisForm B} (ht : tmpl.formSize ≤ ops.maxOpSize) (φ ψ : BasisForm B) :
    (tmpl.subst (fun v => if v = 0 then φ else ψ)).formSize ≤
      ops.maxOpSize * (φ.formSize + ψ.formSize) := by
  have hM : 1 ≤ φ.formSize + ψ.formSize := Nat.le_trans φ.formSize_pos (Nat.le_add_right _ _)
  have h := BasisForm.formSize_subst_le (fun v => if v = 0 then φ else ψ) tmpl
    (φ.formSize + ψ.formSize) hM (fun v _ => by split_ifs <;> omega)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ ht)

/-- Depth bound for `ops.neg φ`. -/
theorem formDepth_neg_le {B : ConnectiveSig} (ops : BasisOps B) (φ : BasisForm B) :
    (ops.neg φ).formDepth ≤ φ.formDepth + ops.maxOpDepth := by
  have hle : ops.negF.formDepth ≤ ops.maxOpDepth := by
    dsimp only [maxOpDepth]; omega
  have h := BasisForm.formDepth_subst_le (fun _ => φ) ops.negF φ.formDepth
    (fun _ _ => Nat.le_refl _)
  dsimp only [BasisOps.neg]
  omega

/-- Depth bound for binary derived connectives. -/
theorem formDepth_bin_le {B : ConnectiveSig} (ops : BasisOps B)
    {tmpl : BasisForm B} (ht : tmpl.formDepth ≤ ops.maxOpDepth) (φ ψ : BasisForm B) :
    (tmpl.subst (fun v => if v = 0 then φ else ψ)).formDepth ≤
      max φ.formDepth ψ.formDepth + ops.maxOpDepth := by
  have h := BasisForm.formDepth_subst_le (fun v => if v = 0 then φ else ψ) tmpl
    (max φ.formDepth ψ.formDepth) (fun v _ => by split_ifs <;> simp)
  omega

end BasisOps

/-! ### Choice-Free Extraction of `BasisOps B` from `FunctionallyComplete B` -/

private def allBoolTuples : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
      (allBoolTuples k).flatMap fun a =>
        [Fin.cons false a, Fin.cons true a]

private theorem mem_allBoolTuples : ∀ (k : Nat) (a : Fin k → Bool), a ∈ allBoolTuples k
  | 0, a => by
      have heq : a = Fin.elim0 := by funext i; exact Fin.elim0 i
      rw [heq]; exact List.mem_cons_self
  | k + 1, a => by
      let tail : Fin k → Bool := fun i => a i.succ
      have ht := mem_allBoolTuples k tail
      dsimp only [allBoolTuples]
      rw [List.mem_flatMap]
      refine ⟨tail, ht, ?_⟩
      have hcons : a = Fin.cons (a 0) tail := by
        funext i
        refine Fin.cases rfl (fun j => rfl) i
      rw [hcons]
      cases a 0 <;> simp

/-- Decidable Boolean check verifying `φ.Computes k f` across all `2 ^ k` assignments. -/
def BasisForm.computesBool {B : ConnectiveSig} (φ : BasisForm B) (k : Nat)
    (f : (Fin k → Bool) → Bool) : Bool :=
  decide (φ.maxVarSucc ≤ k) &&
  (allBoolTuples k).all fun a =>
    decide (φ.eval (fun v => if h : v < k then a ⟨v, h⟩ else false) = f a)

/-- Soundness and completeness of `computesBool` relative to `BasisForm.Computes`. -/
theorem BasisForm.computesBool_eq_true_iff {B : ConnectiveSig} (φ : BasisForm B) (k : Nat)
    (f : (Fin k → Bool) → Bool) :
    φ.computesBool k f = true ↔ φ.Computes k f := by
  dsimp only [BasisForm.computesBool, BasisForm.Computes]
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hmax, hall⟩
    have hvars : ∀ v, φ.occursIn v = true → v < k := fun v hv =>
      Nat.lt_of_lt_of_le (BasisForm.lt_maxVarSucc_of_occursIn hv) hmax
    refine ⟨hvars, fun ρ => ?_⟩
    let a : Fin k → Bool := fun i => ρ i.val
    have ha := of_decide_eq_true (hall a (mem_allBoolTuples k a))
    rw [← ha]
    apply BasisForm.eval_congr_occurs
    intro v hv
    have hvlt := hvars v hv
    simp [hvlt, a]
  · rintro ⟨hvars, heval⟩
    refine ⟨BasisForm.maxVarSucc_le_of_all_lt hvars, fun a _ => ?_⟩
    rw [decide_eq_true_eq, heval]
    congr 1
    funext i
    simp [i.isLt]

private def constructiveNatFindAux (P : Nat → Bool) :
    (k : Nat) → Acc (fun y x => y = x + 1 ∧ P x = false) k → { n : Nat // P n = true } :=
  @Acc.rec Nat (fun y x => y = x + 1 ∧ P x = false)
    (fun _ _ => { n : Nat // P n = true })
    (fun k _ ih =>
      match h : P k with
      | true => ⟨k, h⟩
      | false => ih (k + 1) ⟨rfl, h⟩)

private theorem acc_natFind_step (P : Nat → Bool) :
    ∀ (d k : Nat), P (k + d) = true →
      Acc (fun y x => y = x + 1 ∧ P x = false) k
  | 0, k, hp =>
      Acc.intro k (fun _ hy => by
        rw [Nat.add_zero] at hp
        rw [hp] at hy
        cases hy.2)
  | d + 1, k, hp =>
      Acc.intro k fun y hy => by
        rcases hy with ⟨rfl, _⟩
        have hp' : P (k + 1 + d) = true := by
          rw [Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
          exact hp
        exact acc_natFind_step P d (k + 1) hp'

/-- Choice-free `Acc`-based bounded witness search over `Nat` for any `Decidable`/Boolean
predicate `P : Nat → Bool` satisfying `∃ n, P n = true`. -/
def constructiveNatFind (P : Nat → Bool) (h : ∃ n : Nat, P n = true) :
    { n : Nat // P n = true } :=
  have hacc : Acc (fun y x => y = x + 1 ∧ P x = false) 0 := by
    obtain ⟨m, hm⟩ := h
    exact acc_natFind_step P m 0 (by simpa using hm)
  constructiveNatFindAux P 0 hacc

/-! ### Computable Pairing & Surjective Enumeration of `BasisForm B` -/

private def natPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private theorem natPair_add_ge_left (a b : Nat) : a ≤ natPair a b := by
  dsimp only [natPair]
  have h1 : 2 * a ≤ (a + b) * (a + b + 1) := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · have : a = 0 := by omega
      subst this; omega
    · have hle : 2 ≤ a + b + 1 := by omega
      have hmul := Nat.mul_le_mul_left (a + b) hle
      omega
  omega

private theorem natPair_gt_left (a b : Nat) : a < natPair a b + 1 :=
  Nat.lt_succ_of_le (natPair_add_ge_left a b)

private theorem natPair_gt_right (a b : Nat) : b < natPair a b + 1 := by
  dsimp only [natPair]; omega

private def natUnpairLoop : Nat → Nat → Nat → Nat × Nat
  | 0, k, rem => (k - rem, rem)
  | fuel + 1, k, rem =>
      if rem ≤ k then (k - rem, rem)
      else natUnpairLoop fuel (k + 1) (rem - (k + 1))

private def natUnpair (n : Nat) : Nat × Nat :=
  natUnpairLoop n 0 n

private theorem tri_mul_div (k : Nat) : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    rw [Nat.mul_comm (k + 1) (k + 2), Nat.add_mul k 2 (k + 1)]
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

private theorem natUnpairLoop_spec (a b : Nat) :
    ∀ (k fuel : Nat),
      k ≤ a + b →
      (a + b) * (a + b + 1) / 2 + b - k * (k + 1) / 2 ≤ fuel →
      natUnpairLoop fuel k ((a + b) * (a + b + 1) / 2 + b - k * (k + 1) / 2) = (a, b) := by
  intro k fuel hle hfuel
  induction fuel generalizing k with
  | zero =>
      have hrem : (a + b) * (a + b + 1) / 2 + b - k * (k + 1) / 2 = 0 := by omega
      have htri : k * (k + 1) / 2 ≤ (a + b) * (a + b + 1) / 2 := by
        have hm := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
        exact Nat.div_le_div_right hm
      have hb0 : b = 0 := by omega
      have hkeq : k = a + b := by
        by_contra hne
        have hlt : k + 1 ≤ a + b := by omega
        have hm := Nat.mul_le_mul hlt (Nat.add_le_add_right hlt 1)
        have hstep : k * (k + 1) / 2 + (k + 1) ≤ (a + b) * (a + b + 1) / 2 := by
          rw [tri_mul_div]; exact Nat.div_le_div_right hm
        omega
      subst hkeq; subst hb0
      dsimp only [natUnpairLoop]
      simp
  | succ fuel ih =>
      dsimp only [natUnpairLoop]
      by_cases hcond : (a + b) * (a + b + 1) / 2 + b - k * (k + 1) / 2 ≤ k
      · simp only [hcond, ↓reduceIte]
        have hkeq : k = a + b := by
          by_contra hne
          have hlt : k + 1 ≤ a + b := by omega
          have hm := Nat.mul_le_mul hlt (Nat.add_le_add_right hlt 1)
          have hstep : k * (k + 1) / 2 + (k + 1) ≤ (a + b) * (a + b + 1) / 2 := by
            rw [tri_mul_div]; exact Nat.div_le_div_right hm
          omega
        subst hkeq
        have hsub : (a + b) * (a + b + 1) / 2 + b - (a + b) * (a + b + 1) / 2 = b := by omega
        rw [hsub]
        ext <;> omega
      · simp only [hcond, ↓reduceIte]
        have hne : k ≠ a + b := by
          intro heq; subst heq
          have : (a + b) * (a + b + 1) / 2 + b - (a + b) * (a + b + 1) / 2 = b := by omega
          omega
        have hlt : k + 1 ≤ a + b := by omega
        have htri : k * (k + 1) / 2 ≤ (a + b) * (a + b + 1) / 2 := by
          have hm := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
          exact Nat.div_le_div_right hm
        have hsubeq : (a + b) * (a + b + 1) / 2 + b - k * (k + 1) / 2 - (k + 1) =
            (a + b) * (a + b + 1) / 2 + b - (k + 1) * (k + 2) / 2 := by
          rw [← tri_mul_div]; omega
        have hfuel' : (a + b) * (a + b + 1) / 2 + b - (k + 1) * (k + 2) / 2 ≤ fuel := by
          rw [← hsubeq]; omega
        rw [hsubeq]
        exact ih (k + 1) hlt hfuel'

private theorem natUnpair_natPair (a b : Nat) : natUnpair (natPair a b) = (a, b) := by
  dsimp only [natUnpair, natPair]
  have h := natUnpairLoop_spec a b 0 ((a + b) * (a + b + 1) / 2 + b) (Nat.zero_le _) (by simp)
  simpa using h

private theorem natUnpairLoop_snd_le : ∀ (fuel k rem : Nat),
    (natUnpairLoop fuel k rem).2 ≤ rem
  | 0, _, rem => by dsimp only [natUnpairLoop]; exact Nat.le_refl _
  | fuel + 1, k, rem => by
      dsimp only [natUnpairLoop]
      by_cases hc : rem ≤ k
      · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hc, ↓reduceIte]
        have ih := natUnpairLoop_snd_le fuel (k + 1) (rem - (k + 1))
        omega

private theorem natUnpair_snd_lt {n : Nat} (hn : 0 < n) : (natUnpair n).2 < n := by
  dsimp only [natUnpair]
  cases n with
  | zero => cases hn
  | succ m =>
      have hm : ¬(m + 1 ≤ 0) := by omega
      dsimp only [natUnpairLoop]
      simp only [hm, ↓reduceIte]
      have hle := natUnpairLoop_snd_le m (0 + 1) (m + 1 - (0 + 1))
      omega

private def encodeNatList : List Nat → Nat
  | [] => 0
  | x :: xs => natPair x (encodeNatList xs) + 1

private def decodeNatList : Nat → List Nat
  | 0 => []
  | n + 1 =>
      let p := natUnpair n
      p.1 :: decodeNatList p.2
termination_by n => n
decreasing_by
  by_cases hn : n = 0
  · subst hn; simp [natUnpair, natUnpairLoop]
  · have hlt := natUnpair_snd_lt (Nat.pos_of_ne_zero hn)
    omega

private theorem decodeNatList_encodeNatList : ∀ xs : List Nat, decodeNatList (encodeNatList xs) = xs
  | [] => by simp [encodeNatList, decodeNatList]
  | x :: xs => by
      dsimp only [encodeNatList]
      rw [decodeNatList.eq_def]
      simp only [natUnpair_natPair, decodeNatList_encodeNatList xs]

private def encodeRawForm {B : ConnectiveSig} : RawBasisForm B → Nat
  | .var v => 2 * v
  | .app c args =>
      let codeArgs := encodeNatList (args.map encodeRawForm)
      2 * natPair c.val codeArgs + 1

private def decodeRawForm (B : ConnectiveSig) : Nat → RawBasisForm B
  | n =>
      if h0 : n % 2 = 0 then
        .var (n / 2)
      else if hconns : 0 < B.numConns then
        let m := n / 2
        let p := natUnpair m
        let c : Fin B.numConns := ⟨p.1 % B.numConns, Nat.mod_lt _ hconns⟩
        let argCodes := decodeNatList p.2
        .app c (argCodes.map (fun a =>
          if _ha : a < n then decodeRawForm B a else .var 0))
      else .var 0
termination_by n => n

private theorem encodeRawForm_pos_of_app {B : ConnectiveSig} (c : Fin B.numConns)
    (args : List (RawBasisForm B)) :
    (encodeRawForm (.app c args)) % 2 = 1 := by
  simp only [encodeRawForm]; omega

private theorem list_lt_encodeNatList : ∀ (xs : List Nat) (y : Nat), y ∈ xs → y < encodeNatList xs
  | [], _, hy => by cases hy
  | z :: zs, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hzs
      · simp only [encodeNatList]
        have := natPair_gt_left y (encodeNatList zs)
        omega
      · simp only [encodeNatList]
        have := list_lt_encodeNatList zs y hzs
        have := natPair_gt_right z (encodeNatList zs)
        omega

private theorem decodeRawForm_encodeRawForm {B : ConnectiveSig} :
    ∀ φ : RawBasisForm B, decodeRawForm B (encodeRawForm φ) = φ
  | .var v => by
      rw [decodeRawForm.eq_def]
      simp [encodeRawForm]
  | .app c args => by
      have hconns : 0 < B.numConns := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have hnMod : encodeRawForm (.app c args) % 2 = 1 := encodeRawForm_pos_of_app c args
      have hnDiv : encodeRawForm (.app c args) / 2 =
          natPair c.val (encodeNatList (args.map encodeRawForm)) := by
        simp only [encodeRawForm]; omega
      rw [decodeRawForm.eq_def]
      simp only [show ¬(encodeRawForm (.app c args) % 2 = 0) by omega, ↓reduceDIte, hconns, hnDiv,
        natUnpair_natPair, Nat.mod_eq_of_lt c.isLt, decodeNatList_encodeNatList]
      congr 1
      rw [List.map_map]
      have hlt : ∀ x ∈ args, encodeRawForm x < encodeRawForm (.app c args) := by
        intro x hx
        have hlt1 := list_lt_encodeNatList (args.map encodeRawForm) (encodeRawForm x)
          (List.mem_map_of_mem hx)
        have hpair := natPair_gt_right c.val (encodeNatList (args.map encodeRawForm))
        simp only [encodeRawForm]
        omega
      conv => rhs; rw [← List.map_id args]
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp_apply, hlt x hx, ↓reduceDIte, id_eq]
      exact decodeRawForm_encodeRawForm x
termination_by φ => sizeOf φ

private def enumBasisForm (B : ConnectiveSig) (n : Nat) : BasisForm B :=
  let r := decodeRawForm B n
  if h : r.wf = true then ⟨r, h⟩ else ⟨.var 0, rfl⟩

private theorem enumBasisForm_surjective {B : ConnectiveSig} (φ : BasisForm B) :
    ∃ n : Nat, enumBasisForm B n = φ := by
  refine ⟨encodeRawForm φ.val, ?_⟩
  dsimp only [enumBasisForm]
  rw [decodeRawForm_encodeRawForm φ.val]
  simp only [φ.property, ↓reduceDIte]
  rfl

/-- Choice-free witness extraction for any positive-arity `k`-ary (`1 ≤ k`) Boolean truth function
from `FunctionallyComplete B`, using `constructiveNatFind` over `enumBasisForm`. -/
def extractBasisForm {B : ConnectiveSig} (hB : FunctionallyComplete B) (k : Nat) (hk : 1 ≤ k)
    (f : (Fin k → Bool) → Bool) :
    { φ : BasisForm B // φ.Computes k f } :=
  let P : Nat → Bool := fun n => (enumBasisForm B n).computesBool k f
  have hex : ∃ n : Nat, P n = true := by
    obtain ⟨φ, hφ⟩ := hB k hk f
    obtain ⟨n, hn⟩ := enumBasisForm_surjective φ
    refine ⟨n, ?_⟩
    dsimp only [P]
    rw [hn, BasisForm.computesBool_eq_true_iff]
    exact hφ
  let res := constructiveNatFind P hex
  ⟨enumBasisForm B res.val, (BasisForm.computesBool_eq_true_iff _ k f).mp res.property⟩

/-- Choice-free extraction of a full `BasisOps B` bundle from `FunctionallyComplete B`. -/
def extractBasisOps {B : ConnectiveSig} (hB : FunctionallyComplete B) : BasisOps B :=
  let bot := extractBasisForm hB 1 (by omega) (fun _ => false)
  let top := extractBasisForm hB 1 (by omega) (fun _ => true)
  let neg := extractBasisForm hB 1 (by omega) (fun a => !(a 0))
  let and := extractBasisForm hB 2 (by omega) (fun a => a 0 && a 1)
  let or := extractBasisForm hB 2 (by omega) (fun a => a 0 || a 1)
  let imp := extractBasisForm hB 2 (by omega) (fun a => !(a 0) || a 1)
  let iff := extractBasisForm hB 2 (by omega) (fun a => a 0 == a 1)
  let ite := extractBasisForm hB 3 (by omega) (fun a => if a 0 then a 1 else a 2)
  { botF := bot.val, bot_spec := bot.property
    topF := top.val, top_spec := top.property
    negF := neg.val, neg_spec := neg.property
    andF := and.val, and_spec := and.property
    orF := or.val, or_spec := or.property
    impF := imp.val, imp_spec := imp.property
    iffF := iff.val, iff_spec := iff.property
    iteF := ite.val, ite_spec := ite.property }

/-! ### Shannon Decision-Tree Sufficiency for `FunctionallyComplete B` -/

/-- Build a `BasisForm B` computing an arbitrary `k`-ary Boolean function `f` using `ops.ite`,
`ops.botF`, and `ops.topF`. When `k = 0`, returns constant `ops.topF`/`ops.botF`. -/
def shannonBasisForm {B : ConnectiveSig} (ops : BasisOps B) :
    (k : Nat) → ((Fin k → Bool) → Bool) → BasisForm B
  | 0, f => if f Fin.elim0 then ops.topF else ops.botF
  | 1, f =>
      let tBranch := if f (fun _ => true) then ops.topF else ops.botF
      let fBranch := if f (fun _ => false) then ops.topF else ops.botF
      ops.ite (.var 0) tBranch fBranch
  | k + 2, f =>
      let tBranch := shannonBasisForm ops (k + 1) (fun a => f (Fin.cons true a))
      let fBranch := shannonBasisForm ops (k + 1) (fun a => f (Fin.cons false a))
      let shift : Nat → BasisForm B := fun v => BasisForm.var (v + 1)
      ops.ite (.var 0) (tBranch.subst shift) (fBranch.subst shift)

private theorem rawOccursIn_subst_iff {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ (r : RawBasisForm B) (w : Nat),
      (r.subst σ).occursIn w = true ↔
        ∃ v, r.occursIn v = true ∧ (σ v).occursIn w = true
  | .var v, w => by
      simp [RawBasisForm.subst, RawBasisForm.occursIn]
  | .app c args, w => by
      simp only [RawBasisForm.subst, RawBasisForm.occursIn, RawBasisForm.occursInList_eq_any,
        RawBasisForm.substList_eq_map, List.any_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxw⟩
        obtain ⟨v, hxv, hvw⟩ := (rawOccursIn_subst_iff σ x w).mp hxw
        exact ⟨v, ⟨x, hx, hxv⟩, hvw⟩
      · rintro ⟨v, ⟨x, hx, hxv⟩, hvw⟩
        exact ⟨x.subst σ, ⟨x, hx, rfl⟩, (rawOccursIn_subst_iff σ x w).mpr ⟨v, hxv, hvw⟩⟩
termination_by r => sizeOf r

private theorem occursIn_subst_lt {B : ConnectiveSig} {k m : Nat} (σ : Nat → BasisForm B)
    (φ : BasisForm B) (hφ : ∀ v, φ.occursIn v = true → v < k)
    (hσ : ∀ v, v < k → ∀ w, (σ v).occursIn w = true → w < m) :
    ∀ w, (φ.subst σ).occursIn w = true → w < m := by
  intro w hw
  obtain ⟨v, hv, hvw⟩ := (rawOccursIn_subst_iff (fun u => (σ u).val) φ.val w).mp hw
  exact hσ v (hφ v hv) w hvw

private theorem occursIn_ite_lt {B : ConnectiveSig} (ops : BasisOps B) {m : Nat}
    {c t f : BasisForm B}
    (hc : ∀ v, c.occursIn v = true → v < m)
    (ht : ∀ v, t.occursIn v = true → v < m)
    (hf : ∀ v, f.occursIn v = true → v < m) :
    ∀ w, (ops.ite c t f).occursIn w = true → w < m := by
  refine occursIn_subst_lt (k := 3) (m := m) _ ops.iteF ops.ite_spec.1 ?_
  intro v hv w hw
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv3 with rfl | rfl | rfl
  · exact hc w (by simpa using hw)
  · exact ht w (by simpa using hw)
  · exact hf w (by simpa using hw)

/-- `shannonBasisForm` computes every positive-arity (`1 ≤ k`) Boolean truth table. -/
theorem shannonBasisForm_computes {B : ConnectiveSig} (ops : BasisOps B) :
    ∀ (k : Nat), 1 ≤ k → ∀ (f : (Fin k → Bool) → Bool), (shannonBasisForm ops k f).Computes k f
  | 0, hk, _ => by omega
  | 1, _, f => by
      dsimp only [shannonBasisForm]
      constructor
      · refine occursIn_ite_lt ops
          (fun v hv => by simp at hv; omega)
          (fun v hv => by
            split_ifs at hv
            · exact ops.top_spec.1 v hv
            · exact ops.bot_spec.1 v hv)
          (fun v hv => by
            split_ifs at hv
            · exact ops.top_spec.1 v hv
            · exact ops.bot_spec.1 v hv)
      · intro ρ
        rw [BasisOps.eval_ite, BasisForm.eval_var]
        have htrue : (fun _ : Fin 1 => true) = (fun i : Fin 1 => ρ i.val) →
            (if f (fun _ => true) then ops.topF else ops.botF).eval ρ =
              f (fun i => ρ i.val) := by
          intro hfn; rw [← hfn]
          cases f (fun _ => true) <;> simp [BasisOps.eval_top, BasisOps.eval_bot]
        cases h0 : ρ 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfn : (fun i : Fin 1 => ρ i.val) = (fun _ => false) := by
            funext i; fin_cases i; exact h0
          rw [hfn]
          cases f (fun _ => false) <;> simp [BasisOps.eval_top, BasisOps.eval_bot]
        · simp only [↓reduceIte]
          apply htrue
          funext i; fin_cases i; exact h0.symm
  | k + 2, _, f => by
      dsimp only [shannonBasisForm]
      have iht := shannonBasisForm_computes ops (k + 1) (by omega) (fun a => f (Fin.cons true a))
      have ihf := shannonBasisForm_computes ops (k + 1) (by omega) (fun a => f (Fin.cons false a))
      constructor
      · refine occursIn_ite_lt ops
          (fun v hv => by simp at hv; omega)
          (occursIn_subst_lt (fun v => BasisForm.var (v + 1)) _ iht.1 (fun v hv w hw => by
            simp at hw; omega))
          (occursIn_subst_lt (fun v => BasisForm.var (v + 1)) _ ihf.1 (fun v hv w hw => by
            simp at hw; omega))
      · intro ρ
        rw [BasisOps.eval_ite, BasisForm.eval_var, BasisForm.eval_subst, BasisForm.eval_subst]
        have hshift : ∀ (v : Nat), (BasisForm.var (v + 1) : BasisForm B).eval ρ = ρ (v + 1) :=
          fun _ => rfl
        have hsplit : (fun i : Fin (k + 2) => ρ i.val) =
            Fin.cons (ρ 0) (fun i : Fin (k + 1) => ρ (i.val + 1)) := by
          funext i
          refine Fin.cases rfl (fun j => rfl) i
        cases h0 : ρ 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ihf.2]
          simp only [hshift, hsplit, h0]
        · simp only [↓reduceIte]
          rw [iht.2]
          simp only [hshift, hsplit, h0]

/-- Any constructive `BasisOps B` bundle certifies `FunctionallyComplete B`. -/
theorem functionallyComplete_of_basisOps {B : ConnectiveSig} (ops : BasisOps B) :
    FunctionallyComplete B :=
  fun k hk f => ⟨shannonBasisForm ops k f, shannonBasisForm_computes ops k hk f⟩

/-- `B` is functionally complete iff there exists a `BasisOps B` bundle. -/
theorem functionallyComplete_iff_nonempty_basisOps (B : ConnectiveSig) :
    FunctionallyComplete B ↔ Nonempty (BasisOps B) :=
  ⟨fun hB => ⟨extractBasisOps hB⟩, fun ⟨ops⟩ => functionallyComplete_of_basisOps ops⟩

private theorem eval_subst_unary {B : ConnectiveSig} (f : BasisForm B) (op : Bool → Bool)
    (hf : f.Computes 1 (fun a => op (a 0))) (x : BasisForm B) (ρ : Nat → Bool) :
    (f.subst (fun _ => x)).eval ρ = op (x.eval ρ) := by
  rw [BasisForm.eval_subst, hf.2]

private theorem eval_subst_bin {B : ConnectiveSig} (f : BasisForm B) (op : Bool → Bool → Bool)
    (hf : f.Computes 2 (fun a => op (a 0) (a 1))) (x y : BasisForm B) (ρ : Nat → Bool) :
    (f.subst (fun v => if v = 0 then x else y)).eval ρ = op (x.eval ρ) (y.eval ρ) := by
  rw [BasisForm.eval_subst, hf.2]
  rfl

private theorem fin_val_0 {n : Nat} : ((0 : Fin (n + 1)) : Nat) = 0 := rfl
private theorem fin_val_1 {n : Nat} : ((1 : Fin (n + 2)) : Nat) = 1 := rfl
private theorem fin_val_2 {n : Nat} : ((2 : Fin (n + 3)) : Nat) = 2 := rfl

/-- Derive a full `BasisOps B` constructively from any binary implication template `impF`
and unary negation template `negF`. -/
def basisOpsOfImpNeg {B : ConnectiveSig} (impF negF : BasisForm B)
    (himp : impF.Computes 2 (fun a => !(a 0) || a 1))
    (hneg : negF.Computes 1 (fun a => !(a 0))) : BasisOps B :=
  let neg : BasisForm B → BasisForm B := fun x => negF.subst (fun _ => x)
  let imp : BasisForm B → BasisForm B → BasisForm B := fun x y =>
    impF.subst (fun v => if v = 0 then x else y)
  let topF : BasisForm B := imp (.var 0) (.var 0)
  let botF : BasisForm B := neg topF
  let and : BasisForm B → BasisForm B → BasisForm B := fun x y => neg (imp x (neg y))
  let or : BasisForm B → BasisForm B → BasisForm B := fun x y => imp (neg x) y
  let andF := and (.var 0) (.var 1)
  let orF := or (.var 0) (.var 1)
  let iffF := and (imp (.var 0) (.var 1)) (imp (.var 1) (.var 0))
  let iteF := or (and (.var 0) (.var 1)) (and (neg (.var 0)) (.var 2))
  have hneg_occ : ∀ x k, (∀ v, x.occursIn v = true → v < k) →
      ∀ w, (neg x).occursIn w = true → w < k := fun x k hx =>
    occursIn_subst_lt (fun _ => x) negF hneg.1 (fun _ _ => hx)
  have himp_occ : ∀ x y k, (∀ v, x.occursIn v = true → v < k) →
      (∀ v, y.occursIn v = true → v < k) →
      ∀ w, (imp x y).occursIn w = true → w < k := fun x y k hx hy =>
    occursIn_subst_lt (fun v => if v = 0 then x else y) impF himp.1 (fun v hv w hw => by
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> simp at hw
      · exact hx w hw
      · exact hy w hw)
  have hneg_eval : ∀ ρ x, (neg x).eval ρ = !(x.eval ρ) := fun ρ x =>
    eval_subst_unary negF (fun a => !a) hneg x ρ
  have himp_eval : ∀ ρ x y, (imp x y).eval ρ = (!(x.eval ρ) || y.eval ρ) := fun ρ x y =>
    eval_subst_bin impF (fun a b => !a || b) himp x y ρ
  have hv0 : ∀ v, (BasisForm.var 0 : BasisForm B).occursIn v = true → v < 1 := by
    intro v hv; simp at hv; omega
  have hv_le : ∀ {k u} (_ : u < k), ∀ v, (BasisForm.var u : BasisForm B).occursIn v = true →
      v < k := fun hu v hv => by simp at hv; omega
  { botF := botF
    bot_spec := ⟨hneg_occ _ 1 (himp_occ _ _ 1 hv0 hv0), fun ρ => by
      simp only [botF, topF, hneg_eval, himp_eval, BasisForm.eval_var]
      cases ρ 0 <;> rfl⟩
    topF := topF
    top_spec := ⟨himp_occ _ _ 1 hv0 hv0, fun ρ => by
      simp only [topF, himp_eval, BasisForm.eval_var]
      cases ρ 0 <;> rfl⟩
    negF := negF
    neg_spec := hneg
    andF := andF
    and_spec := ⟨hneg_occ _ 2 (himp_occ _ _ 2 (hv_le (by omega))
        (hneg_occ _ 2 (hv_le (by omega)))), fun ρ => by
      simp only [andF, and, hneg_eval, himp_eval, BasisForm.eval_var, fin_val_0, fin_val_1]
      cases ρ 0 <;> cases ρ 1 <;> rfl⟩
    orF := orF
    or_spec := ⟨himp_occ _ _ 2 (hneg_occ _ 2 (hv_le (by omega))) (hv_le (by omega)), fun ρ => by
      simp only [orF, or, himp_eval, hneg_eval, BasisForm.eval_var, fin_val_0, fin_val_1]
      cases ρ 0 <;> cases ρ 1 <;> rfl⟩
    impF := impF
    imp_spec := himp
    iffF := iffF
    iff_spec := ⟨hneg_occ _ 2 (himp_occ _ _ 2
        (himp_occ _ _ 2 (hv_le (by omega)) (hv_le (by omega)))
        (hneg_occ _ 2 (himp_occ _ _ 2 (hv_le (by omega)) (hv_le (by omega))))), fun ρ => by
      simp only [iffF, and, hneg_eval, himp_eval, BasisForm.eval_var, fin_val_0, fin_val_1]
      cases ρ 0 <;> cases ρ 1 <;> rfl⟩
    iteF := iteF
    ite_spec := ⟨himp_occ _ _ 3
        (hneg_occ _ 3 (hneg_occ _ 3 (himp_occ _ _ 3 (hv_le (by omega))
          (hneg_occ _ 3 (hv_le (by omega))))))
        (hneg_occ _ 3 (himp_occ _ _ 3 (hneg_occ _ 3 (hv_le (by omega)))
          (hneg_occ _ 3 (hv_le (by omega))))), fun ρ => by
      simp only [iteF, or, and, hneg_eval, himp_eval, BasisForm.eval_var,
        fin_val_0, fin_val_1, fin_val_2]
      cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl⟩ }

/-- `{¬, →}` sufficiency: any basis implementing `¬` and `→` is functionally complete. -/
theorem functionallyComplete_of_imp_neg {B : ConnectiveSig} (impF negF : BasisForm B)
    (himp : impF.Computes 2 (fun a => !(a 0) || a 1))
    (hneg : negF.Computes 1 (fun a => !(a 0))) :
    FunctionallyComplete B :=
  functionallyComplete_of_basisOps (basisOpsOfImpNeg impF negF himp hneg)

/-- `{NAND}` sufficiency: any basis implementing binary `NAND` is functionally complete. -/
def basisOpsOfNand {B : ConnectiveSig} (nandF : BasisForm B)
    (hnand : nandF.Computes 2 (fun a => !(a 0 && a 1))) : BasisOps B :=
  let negF := nandF.subst (fun _ => .var 0)
  let impF := nandF.subst (fun v => if v = 0 then .var 0 else negF.subst (fun _ => .var 1))
  have hneg : negF.Computes 1 (fun a => !(a 0)) := by
    refine ⟨occursIn_subst_lt (fun _ => .var 0) nandF hnand.1 (fun _ _ w hw => by
      simp at hw; omega), fun ρ => ?_⟩
    dsimp only [negF]; rw [BasisForm.eval_subst, hnand.2]
    simp only [BasisForm.eval_var, fin_val_0]
    cases ρ 0 <;> rfl
  have himp : impF.Computes 2 (fun a => !(a 0) || a 1) := by
    refine ⟨occursIn_subst_lt _ nandF hnand.1 (fun v hv w hw => by
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · simp at hw; omega
      · simp only [Nat.one_ne_zero, ↓reduceIte] at hw
        exact occursIn_subst_lt (fun _ => .var 1) negF hneg.1 (fun _ _ u hu => by
          simp at hu; omega) w hw), fun ρ => ?_⟩
    dsimp only [impF]
    rw [eval_subst_bin nandF (fun a b => !(a && b)) hnand,
      eval_subst_unary negF (fun a => !a) hneg]
    simp only [BasisForm.eval_var, fin_val_0, fin_val_1]
    cases ρ 0 <;> cases ρ 1 <;> rfl
  basisOpsOfImpNeg impF negF himp hneg

/-- `{NAND}` sufficiency theorem for `FunctionallyComplete B`. -/
theorem functionallyComplete_of_nand {B : ConnectiveSig} (nandF : BasisForm B)
    (hnand : nandF.Computes 2 (fun a => !(a 0 && a 1))) : FunctionallyComplete B :=
  functionallyComplete_of_basisOps (basisOpsOfNand nandF hnand)

/-- `{¬, ∧}` sufficiency: constructive `BasisOps B` from `¬` and `∧`. -/
def basisOpsOfNegAnd {B : ConnectiveSig} (negF andF : BasisForm B)
    (hneg : negF.Computes 1 (fun a => !(a 0)))
    (hand : andF.Computes 2 (fun a => a 0 && a 1)) : BasisOps B :=
  let impF := negF.subst (fun _ => andF.subst (fun v =>
    if v = 0 then .var 0 else negF.subst (fun _ => .var 1)))
  have himp : impF.Computes 2 (fun a => !(a 0) || a 1) := by
    refine ⟨occursIn_subst_lt _ negF hneg.1 (fun _ _ =>
      occursIn_subst_lt _ andF hand.1 (fun v hv w hw => by
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · simp at hw; omega
        · simp only [Nat.one_ne_zero, ↓reduceIte] at hw
          exact occursIn_subst_lt _ negF hneg.1 (fun _ _ u hu => by
            simp at hu; omega) w hw)), fun ρ => ?_⟩
    dsimp only [impF]
    rw [eval_subst_unary negF (fun a => !a) hneg,
      eval_subst_bin andF (fun a b => a && b) hand,
      eval_subst_unary negF (fun a => !a) hneg]
    simp only [BasisForm.eval_var, fin_val_0, fin_val_1]
    cases ρ 0 <;> cases ρ 1 <;> rfl
  basisOpsOfImpNeg impF negF himp hneg

/-- `{¬, ∧, ∨}` / De Morgan sufficiency theorem for `FunctionallyComplete B`. -/
theorem functionallyComplete_of_deMorgan {B : ConnectiveSig} (negF andF : BasisForm B)
    (hneg : negF.Computes 1 (fun a => !(a 0)))
    (hand : andF.Computes 2 (fun a => a 0 && a 1)) : FunctionallyComplete B :=
  functionallyComplete_of_basisOps (basisOpsOfNegAnd negF andF hneg hand)

/-- `{⊕, ∧, ⊤}` sufficiency: constructive `BasisOps B` from `⊕`, `∧`, and `⊤`. -/
def basisOpsOfXorAndOne {B : ConnectiveSig} (xorF andF topF : BasisForm B)
    (hxor : xorF.Computes 2 (fun a => xor (a 0) (a 1)))
    (hand : andF.Computes 2 (fun a => a 0 && a 1))
    (htop : topF.Computes 1 (fun _ => true)) : BasisOps B :=
  let negF := xorF.subst (fun v => if v = 0 then .var 0 else topF)
  have hneg : negF.Computes 1 (fun a => !(a 0)) := by
    refine ⟨occursIn_subst_lt _ xorF hxor.1 (fun v hv w hw => by
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · simp at hw; omega
      · exact htop.1 w hw), fun ρ => ?_⟩
    dsimp only [negF]; rw [eval_subst_bin xorF xor hxor]
    simp only [BasisForm.eval_var, htop.2, fin_val_0]
    cases ρ 0 <;> rfl
  basisOpsOfNegAnd negF andF hneg hand

/-- `{⊕, ∧, ⊤}` algebraic basis sufficiency theorem for `FunctionallyComplete B`. -/
theorem functionallyComplete_of_xor_and_one {B : ConnectiveSig} (xorF andF topF : BasisForm B)
    (hxor : xorF.Computes 2 (fun a => xor (a 0) (a 1)))
    (hand : andF.Computes 2 (fun a => a 0 && a 1))
    (htop : topF.Computes 1 (fun _ => true)) : FunctionallyComplete B :=
  functionallyComplete_of_basisOps (basisOpsOfXorAndOne xorF andF topF hxor hand htop)

/-! ## Section 3: Parameterized `FregeRule`, `DAGFregeDeriv`, `TreeFregeDeriv`, & `FregeSystem` -/

/-- Schematic propositional inference rule `prems ⊢ concl` over connective basis `B`. -/
structure FregeRule (B : ConnectiveSig) where
  prems : List (BasisForm B)
  concl : BasisForm B
  deriving DecidableEq

namespace FregeRule

/-- AST size of a schematic rule (`concl` plus all `prems`). -/
def size {B : ConnectiveSig} (r : FregeRule B) : Nat :=
  r.concl.formSize + (r.prems.map BasisForm.formSize).sum

/-- Positive size bound (`1 ≤ r.size`). -/
theorem size_pos {B : ConnectiveSig} (r : FregeRule B) : 1 ≤ r.size :=
  Nat.le_trans r.concl.formSize_pos (Nat.le_add_right _ _)

/-- Boolean variable occurrence predicate across a rule's premises and conclusion. -/
def occursIn {B : ConnectiveSig} (v : Nat) (r : FregeRule B) : Bool :=
  r.concl.occursIn v || r.prems.any (fun p => p.occursIn v)

/-- Semantic validity of a schematic rule under every truth assignment. -/
def Valid {B : ConnectiveSig} (r : FregeRule B) : Prop :=
  ∀ ρ : Nat → Bool, (∀ p ∈ r.prems, p.eval ρ = true) → r.concl.eval ρ = true

/-- Substitutions preserve semantic validity of a `FregeRule B`. -/
theorem valid_subst {B : ConnectiveSig} {r : FregeRule B} (hr : r.Valid)
    (σ : Nat → BasisForm B) (ρ : Nat → Bool)
    (hprems : ∀ p ∈ r.prems, (p.subst σ).eval ρ = true) :
    (r.concl.subst σ).eval ρ = true := by
  rw [BasisForm.eval_subst]
  apply hr
  intro p hp
  rw [← BasisForm.eval_subst]
  exact hprems p hp

end FregeRule

/-- Semantic entailment `Γ ⊨ φ` over `BasisForm B`. -/
def Entails {B : ConnectiveSig} (Γ : List (BasisForm B)) (φ : BasisForm B) : Prop :=
  ∀ ρ : Nat → Bool, (∀ ψ ∈ Γ, ψ.eval ρ = true) → φ.eval ρ = true

/-- Propositional tautology predicate `⊨ φ` over `BasisForm B`. -/
def Tautology {B : ConnectiveSig} (φ : BasisForm B) : Prop :=
  ∀ ρ : Nat → Bool, φ.eval ρ = true

/-- Soundness predicate requiring every rule in `R` to be semantically valid. -/
def ruleSetSound {B : ConnectiveSig} (R : List (FregeRule B)) : Prop :=
  ∀ r ∈ R, r.Valid

/-- Finite indexed sum helper over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

/-- Finite indexed maximum helper over `Fin n`. -/
def finMax : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (f 0) (finMax n (fun i => f i.succ))

/-- Each term `f i` is bounded above by `finSum n f`. -/
theorem le_finSum : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ≤ finSum n f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSum]
      · have ih := le_finSum n (fun k => f k.succ) j
        simp only [finSum]
        omega

/-- Monotonicity of `finSum`. -/
theorem finSum_le_finSum : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
      simp only [finSum]
      exact Nat.add_le_add (h 0) (finSum_le_finSum n _ _ (fun j => h j.succ))

/-- Pointwise congruence for `finSum`. -/
theorem finSum_congr : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum, h 0, finSum_congr n _ _ (fun j => h j.succ)]

/-- Uniform upper bound on `finSum n f`. -/
theorem finSum_le_mul : ∀ (n : Nat) (f : Fin n → Nat) (M : Nat),
    (∀ i, f i ≤ M) → finSum n f ≤ n * M
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, f, M, h => by
      have h0 := h 0
      have ih := finSum_le_mul n (fun j => f j.succ) M (fun j => h j.succ)
      simp only [finSum, Nat.add_mul, Nat.one_mul]
      omega

/-- Each term `f i` is bounded above by `finMax n f`. -/
theorem le_finMax : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ≤ finMax n f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finMax]
      · have ih := le_finMax n (fun k => f k.succ) j
        simp only [finMax]
        omega

/-- Pointwise congruence for `finMax`. -/
theorem finMax_congr : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i = g i) → finMax n f = finMax n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finMax, h 0, finMax_congr n _ _ (fun j => h j.succ)]

/-- Uniform upper bound on `finMax n f`. -/
theorem finMax_le_iff : ∀ (n : Nat) (f : Fin n → Nat) (M : Nat),
    finMax n f ≤ M ↔ ∀ i, f i ≤ M
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => Nat.zero_le _⟩
  | n + 1, f, M => by
      simp only [finMax, Nat.max_le, finMax_le_iff n (fun j => f j.succ) M]
      constructor
      · intro ⟨h0, hrest⟩ i
        exact Fin.cases h0 hrest i
      · intro h
        exact ⟨h 0, fun j => h j.succ⟩

/-- Tree-like Frege derivation `Γ ⊢_R φ` over arbitrary basis `B` and rule list `R`. -/
inductive TreeFregeDeriv (B : ConnectiveSig) (R : List (FregeRule B))
    (Γ : List (BasisForm B)) : BasisForm B → Type where
  | hyp {φ : BasisForm B} (hmem : φ ∈ Γ) : TreeFregeDeriv B R Γ φ
  | rule {r : FregeRule B} (hr : r ∈ R) (σ : Nat → BasisForm B)
      (children : (i : Fin r.prems.length) → TreeFregeDeriv B R Γ ((r.prems[i]).subst σ)) :
      TreeFregeDeriv B R Γ (r.concl.subst σ)

/-- Tree-like Frege proof from empty assumptions (`[] ⊢_R φ`). -/
abbrev TreeFregeProof (B : ConnectiveSig) (R : List (FregeRule B)) (φ : BasisForm B) :=
  TreeFregeDeriv B R [] φ

namespace TreeFregeDeriv

/-- Transport a `TreeFregeDeriv` conclusion across propositional equality. -/
def castConcl {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ ψ : BasisForm B} (h : φ = ψ) (d : TreeFregeDeriv B R Γ φ) :
    TreeFregeDeriv B R Γ ψ :=
  h ▸ d

/-- Rule application constructor accepting a membership-indexed child builder. -/
def ofRule {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {r : FregeRule B} (hr : r ∈ R) (σ : Nat → BasisForm B)
    (children : ∀ p ∈ r.prems, TreeFregeDeriv B R Γ (p.subst σ)) :
    TreeFregeDeriv B R Γ (r.concl.subst σ) :=
  .rule hr σ (fun i => children r.prems[i] (List.getElem_mem i.isLt))

/-- Total proof-line count (number of tree nodes, `≥ 1`) of a `TreeFregeDeriv`. -/
def treeLines {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)} :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ φ → Nat
  | _, .hyp _ => 1
  | _, .rule _ _ children =>
      1 + finSum _ (fun i => treeLines (children i))

/-- Total symbol size (sum of formula AST sizes across all tree nodes) of a `TreeFregeDeriv`. -/
def treeSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)} :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ φ → Nat
  | φ, .hyp _ => φ.formSize
  | _, @TreeFregeDeriv.rule _ _ _ r _ σ children =>
      (r.concl.subst σ).formSize + finSum _ (fun i => treeSymbolSize (children i))

/-- Derivation-tree height (`0` at leaves, `1 + max` at rule applications). -/
def treeProofDepth {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)} :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ φ → Nat
  | _, .hyp _ => 0
  | _, .rule _ _ children =>
      1 + finMax _ (fun i => treeProofDepth (children i))

/-- Maximum formula nesting depth appearing anywhere inside a `TreeFregeDeriv`. -/
def treeMaxFormulaDepth {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)} :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ φ → Nat
  | φ, .hyp _ => φ.formDepth
  | _, @TreeFregeDeriv.rule _ _ _ r _ σ children =>
      max (r.concl.subst σ).formDepth (finMax _ (fun i => treeMaxFormulaDepth (children i)))

/-- Line count is preserved under `castConcl`. -/
@[simp] theorem treeLines_castConcl {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ ψ : BasisForm B} (h : φ = ψ) (d : TreeFregeDeriv B R Γ φ) :
    (castConcl h d).treeLines = d.treeLines := by
  subst h; rfl

/-- Symbol size is preserved under `castConcl`. -/
@[simp] theorem treeSymbolSize_castConcl {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ ψ : BasisForm B} (h : φ = ψ) (d : TreeFregeDeriv B R Γ φ) :
    (castConcl h d).treeSymbolSize = d.treeSymbolSize := by
  subst h; rfl

/-- Proof depth is preserved under `castConcl`. -/
@[simp] theorem treeProofDepth_castConcl {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ ψ : BasisForm B} (h : φ = ψ) (d : TreeFregeDeriv B R Γ φ) :
    (castConcl h d).treeProofDepth = d.treeProofDepth := by
  subst h; rfl

/-- Maximum formula depth is preserved under `castConcl`. -/
@[simp] theorem treeMaxFormulaDepth_castConcl {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ ψ : BasisForm B} (h : φ = ψ) (d : TreeFregeDeriv B R Γ φ) :
    (castConcl h d).treeMaxFormulaDepth = d.treeMaxFormulaDepth := by
  subst h; rfl

/-- Positive line count (`1 ≤ d.treeLines`). -/
theorem treeLines_pos {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)} :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ), 1 ≤ d.treeLines
  | _, .hyp _ => by simp [treeLines]
  | _, .rule _ _ _ => by simp [treeLines]

/-- Tree lines never exceed total tree symbol size (`d.treeLines ≤ d.treeSymbolSize`). -/
theorem treeLines_le_treeSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ), d.treeLines ≤ d.treeSymbolSize
  | φ, .hyp _ => by simpa [treeLines, treeSymbolSize] using φ.formSize_pos
  | _, @TreeFregeDeriv.rule _ _ _ r _ σ children => by
      have hpos : 1 ≤ (r.concl.subst σ).formSize := BasisForm.formSize_pos _
      have hsum : finSum _ (fun i => (children i).treeLines) ≤
          finSum _ (fun i => (children i).treeSymbolSize) :=
        finSum_le_finSum _ _ _ (fun i => treeLines_le_treeSymbolSize (children i))
      simp only [treeLines, treeSymbolSize]
      omega

/-- Every formula AST size is bounded by the conclusion AST size or total tree symbol size;
in particular `φ.formSize ≤ d.treeSymbolSize`. -/
theorem concl_formSize_le_treeSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ), φ.formSize ≤ d.treeSymbolSize
  | _, .hyp _ => Nat.le_refl _
  | _, .rule _ _ _ => by simp [treeSymbolSize]

/-- Choice-free soundness of `TreeFregeDeriv`: every derivable formula is semantically entailed
by its context. -/
theorem treeFrege_sound {B : ConnectiveSig} {R : List (FregeRule B)}
    (hsound : ruleSetSound R) {Γ : List (BasisForm B)} :
    ∀ {φ : BasisForm B}, TreeFregeDeriv B R Γ φ → Entails Γ φ
  | _, .hyp hmem, ρ, hΓ => hΓ _ hmem
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children, ρ, hΓ => by
      apply FregeRule.valid_subst (hsound r hr) σ ρ
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact treeFrege_sound hsound (children ⟨i, hi⟩) ρ hΓ

/-- Hypothesis weakening on `TreeFregeDeriv`, preserving every size and depth measure identically. -/
def weaken {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ' : List (BasisForm B)}
    (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ φ → TreeFregeDeriv B R Γ' φ
  | _, .hyp hmem => .hyp (hsub _ hmem)
  | _, .rule hr σ children => .rule hr σ (fun i => weaken hsub (children i))

/-- Line count is invariant under `TreeFregeDeriv.weaken`. -/
@[simp] theorem treeLines_weaken {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ), (d.weaken hsub).treeLines = d.treeLines
  | _, .hyp _ => rfl
  | _, .rule _ _ children => by
      simp only [weaken, treeLines, finSum_congr _ _ _ (fun i => treeLines_weaken hsub (children i))]

/-- Symbol size is invariant under `TreeFregeDeriv.weaken`. -/
@[simp] theorem treeSymbolSize_weaken {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ),
      (d.weaken hsub).treeSymbolSize = d.treeSymbolSize
  | _, .hyp _ => rfl
  | _, .rule _ _ children => by
      simp only [weaken, treeSymbolSize,
        finSum_congr _ _ _ (fun i => treeSymbolSize_weaken hsub (children i))]

/-- Proof depth is invariant under `TreeFregeDeriv.weaken`. -/
@[simp] theorem treeProofDepth_weaken {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ),
      (d.weaken hsub).treeProofDepth = d.treeProofDepth
  | _, .hyp _ => rfl
  | _, .rule _ _ children => by
      simp only [weaken, treeProofDepth,
        finMax_congr _ _ _ (fun i => treeProofDepth_weaken hsub (children i))]

/-- Simultaneous substitution closure of `TreeFregeDeriv`. -/
def subst {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    (τ : Nat → BasisForm B) :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ φ →
      TreeFregeDeriv B R (Γ.map (BasisForm.subst τ)) (φ.subst τ)
  | _, .hyp hmem => .hyp (List.mem_map_of_mem hmem)
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children =>
      castConcl (BasisForm.subst_comp σ τ r.concl).symm
        (.rule hr (fun v => (σ v).subst τ) fun i =>
          castConcl (BasisForm.subst_comp σ τ r.prems[i])
            (subst τ (children i)))

/-- `TreeFregeDeriv.subst` preserves line count identically (`=`). -/
@[simp] theorem treeLines_subst {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (τ : Nat → BasisForm B) :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ), (d.subst τ).treeLines = d.treeLines
  | _, .hyp _ => rfl
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children => by
      simp only [subst, treeLines_castConcl, treeLines]
      congr 1
      apply finSum_congr
      intro i
      exact treeLines_subst τ (children i)

/-- `TreeFregeDeriv.subst` preserves proof tree depth identically (`=`). -/
@[simp] theorem treeProofDepth_subst {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (τ : Nat → BasisForm B) :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ),
      (d.subst τ).treeProofDepth = d.treeProofDepth
  | _, .hyp _ => rfl
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children => by
      simp only [subst, treeProofDepth_castConcl, treeProofDepth]
      congr 1
      apply finMax_congr
      intro i
      exact treeProofDepth_subst τ (children i)

/-- Symbol size bound for `TreeFregeDeriv.subst` when every substituted term has size `≤ M`. -/
theorem treeSymbolSize_subst_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (τ : Nat → BasisForm B) (M : Nat) (hM : 1 ≤ M)
    (hτ : ∀ v, (τ v).formSize ≤ M) :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ),
      (d.subst τ).treeSymbolSize ≤ d.treeSymbolSize * M
  | φ, .hyp _ => by
      simpa [subst, treeSymbolSize] using BasisForm.formSize_subst_le τ φ M hM (fun v _ => hτ v)
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children => by
      simp only [subst, treeSymbolSize_castConcl, treeSymbolSize]
      have hhead : (r.concl.subst fun v => (σ v).subst τ).formSize ≤
          (r.concl.subst σ).formSize * M := by
        rw [← BasisForm.subst_comp]
        exact BasisForm.formSize_subst_le τ (r.concl.subst σ) M hM (fun v _ => hτ v)
      have hsum : finSum r.prems.length (fun i => (subst τ (children i)).treeSymbolSize) ≤
          finSum r.prems.length (fun i => (children i).treeSymbolSize * M) :=
        finSum_le_finSum _ _ _ (fun i => treeSymbolSize_subst_le τ M hM hτ (children i))
      have hmul : ∀ n (f : Fin n → Nat),
          finSum n (fun i => f i * M) = finSum n f * M := by
        intro n f
        induction n with
        | zero => simp [finSum]
        | succ n ih =>
            simp only [finSum, ih (fun j => f j.succ), Nat.add_mul]
      rw [hmul] at hsum
      rw [Nat.add_mul]
      exact Nat.add_le_add hhead hsum

/-- Grafting a proof tree `d` from context `Γ'` onto resolved proofs of every `ψ ∈ Γ'`
over the base context `Γ`. -/
def graft {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ' : List (BasisForm B)}
    (resolve : ∀ ψ ∈ Γ', TreeFregeDeriv B R Γ ψ) :
    {φ : BasisForm B} → TreeFregeDeriv B R Γ' φ → TreeFregeDeriv B R Γ φ
  | _, .hyp hmem => resolve _ hmem
  | _, .rule hr σ children => .rule hr σ (fun i => graft resolve (children i))

/-- Line count under `graft` when every leaf proof has line count `≤ L₀`. -/
theorem treeLines_graft_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (resolve : ∀ ψ ∈ Γ', TreeFregeDeriv B R Γ ψ)
    (L₀ : Nat) (hL₀ : 1 ≤ L₀) (hbound : ∀ ψ (hψ : ψ ∈ Γ'), (resolve ψ hψ).treeLines ≤ L₀) :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ' φ),
      (d.graft resolve).treeLines ≤ d.treeLines * L₀
  | _, .hyp hmem => by
      simpa [graft, treeLines] using hbound _ hmem
  | _, @TreeFregeDeriv.rule _ _ _ r _ _ children => by
      simp only [graft, treeLines]
      have hsum : finSum r.prems.length (fun i => (graft resolve (children i)).treeLines) ≤
          finSum r.prems.length (fun i => (children i).treeLines * L₀) :=
        finSum_le_finSum _ _ _ (fun i => treeLines_graft_le resolve L₀ hL₀ hbound (children i))
      have hmul : ∀ n (f : Fin n → Nat), finSum n (fun i => f i * L₀) = finSum n f * L₀ := by
        intro n f
        induction n with
        | zero => simp [finSum]
        | succ n ih => simp only [finSum, ih (fun j => f j.succ), Nat.add_mul]
      rw [hmul] at hsum
      rw [Nat.add_mul, Nat.one_mul]
      omega

end TreeFregeDeriv

/-- Justification for a single step in a DAG Frege derivation. -/
inductive DAGJust (B : ConnectiveSig) : Type where
  | hyp (hypIdx : Nat) : DAGJust B
  | rule (ruleIdx : Nat) (σ : Nat → BasisForm B) (premLines : List Nat) : DAGJust B

/-- Single line of a DAG Frege derivation over basis `B`. -/
structure DAGFregeLine (B : ConnectiveSig) where
  formula : BasisForm B
  just : DAGJust B

namespace DAGFregeLine

/-- Computable Boolean check that line `idx` in `lines` is validly justified from context `Γ`
and rule list `R`. -/
def validAt {B : ConnectiveSig} (R : List (FregeRule B)) (Γ : List (BasisForm B))
    (lines : List (DAGFregeLine B)) (idx : Nat) : Bool :=
  match lines[idx]? with
  | none => false
  | some line =>
      match line.just with
      | .hyp j =>
          match Γ[j]? with
          | some g => decide (line.formula = g)
          | none => false
      | .rule rIdx σ premLines =>
          match R[rIdx]? with
          | none => false
          | some r =>
              decide (line.formula = r.concl.subst σ) &&
              decide (premLines.length = r.prems.length) &&
              premLines.all (fun p => decide (p < idx)) &&
              (List.zip premLines r.prems).all fun (p, prem) =>
                match lines[p]? with
                | some pf => decide (pf.formula = prem.subst σ)
                | none => false

/-- Shift line references in a justification using index map `f : Nat → Nat`. -/
def mapRefs {B : ConnectiveSig} (f : Nat → Nat) : DAGJust B → DAGJust B
  | .hyp j => .hyp j
  | .rule rIdx σ ps => .rule rIdx σ (ps.map f)

/-- Apply simultaneous substitution `τ` across a `DAGFregeLine B`. -/
def subst {B : ConnectiveSig} (τ : Nat → BasisForm B) (l : DAGFregeLine B) : DAGFregeLine B :=
  { formula := l.formula.subst τ
    just := match l.just with
      | .hyp j => .hyp j
      | .rule rIdx σ ps => .rule rIdx (fun v => (σ v).subst τ) ps }

end DAGFregeLine

/-- Parameterized DAG Frege derivation `Γ ⊢_R φ` over arbitrary basis `B` and rules `R`.
Every line is either a context assumption (`.hyp j`) or an instance of a rule in `R` referencing
strictly earlier line indices. -/
structure DAGFregeDeriv (B : ConnectiveSig) (R : List (FregeRule B))
    (Γ : List (BasisForm B)) (φ : BasisForm B) where
  lines : List (DAGFregeLine B)
  outIdx : Nat
  out_lt : outIdx < lines.length
  valid : ∀ i : Nat, i < lines.length → DAGFregeLine.validAt R Γ lines i = true
  out_eq : (lines[outIdx]'out_lt).formula = φ

/-- DAG Frege proof from empty assumptions (`[] ⊢_R φ`). -/
abbrev DAGFregeProof (B : ConnectiveSig) (R : List (FregeRule B)) (φ : BasisForm B) :=
  DAGFregeDeriv B R [] φ

namespace DAGFregeDeriv

/-- Proof-line count (`≥ 1`) of a `DAGFregeDeriv`. -/
def dagLines {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) : Nat :=
  d.lines.length

/-- Total symbol size (sum of formula AST sizes across all DAG lines). -/
def dagSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) : Nat :=
  (d.lines.map (fun l => l.formula.formSize)).sum

/-- Maximum formula nesting depth appearing in a `DAGFregeDeriv`. -/
def dagMaxDepth {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) : Nat :=
  (d.lines.map (fun l => l.formula.formDepth)).foldl max 0

/-- Every `DAGFregeDeriv` has at least `1` line. -/
theorem dagLines_pos {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) : 1 ≤ d.dagLines :=
  d.out_lt.trans_le (Nat.le_refl _) |> fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) d.out_lt

/-- Line count never exceeds total symbol size (`d.dagLines ≤ d.dagSymbolSize`). -/
theorem dagLines_le_dagSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    d.dagLines ≤ d.dagSymbolSize := by
  dsimp only [dagLines, dagSymbolSize]
  have go : ∀ ls : List (DAGFregeLine B), ls.length ≤ (ls.map fun l => l.formula.formSize).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons x xs ih =>
        have hx := x.formula.formSize_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  exact go d.lines

/-- Transport the conclusion of a `DAGFregeDeriv` across propositional equality. -/
def castConcl {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ ψ : BasisForm B} (h : φ = ψ) (d : DAGFregeDeriv B R Γ φ) :
    DAGFregeDeriv B R Γ ψ :=
  { d with out_eq := d.out_eq.trans h }

/-- Single-line derivation from a membership proof `φ ∈ Γ`. -/
def ofHypIdx {B : ConnectiveSig} (R : List (FregeRule B)) (Γ : List (BasisForm B))
    (j : Nat) (hj : j < Γ.length) : DAGFregeDeriv B R Γ Γ[j] :=
  { lines := [{ formula := Γ[j], just := .hyp j }]
    outIdx := 0
    out_lt := by simp
    valid := fun i hi => by
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0
      simp [DAGFregeLine.validAt, List.getElem?_eq_getElem hj]
    out_eq := rfl }

/-- Choice-free soundness of `DAGFregeDeriv` by strong induction on line index. -/
theorem dagFrege_sound {B : ConnectiveSig} {R : List (FregeRule B)} (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    Entails Γ φ := by
  intro ρ hΓ
  have hlines : ∀ (n : Nat) (hn : n < d.lines.length),
      (d.lines[n]'hn).formula.eval ρ = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | h idx ih =>
        intro hidx
        have hv := d.valid idx hidx
        dsimp only [DAGFregeLine.validAt] at hv
        rw [List.getElem?_eq_getElem hidx] at hv
        dsimp only at hv
        cases hjust : (d.lines[idx]'hidx).just with
        | hyp j =>
            rw [hjust] at hv
            dsimp only at hv
            cases hgj : Γ[j]? with
            | none => rw [hgj] at hv; simp at hv
            | some g =>
                rw [hgj] at hv
                have heq : (d.lines[idx]'hidx).formula = g := of_decide_eq_true hv
                rw [heq]
                exact hΓ g (List.mem_of_getElem? hgj)
        | rule rIdx σ premLines =>
            rw [hjust] at hv
            dsimp only at hv
            cases hr : R[rIdx]? with
            | none => rw [hr] at hv; simp at hv
            | some r =>
                rw [hr] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
                rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
                rw [heq]
                apply FregeRule.valid_subst (hsound r (List.mem_of_getElem? hr)) σ ρ
                intro p hp
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
                have hk' : k < (List.zip premLines r.prems).length := by
                  simp [List.length_zip, hlen, hk]
                have hzipMem : (premLines[k]'(by omega), r.prems[k]) ∈ List.zip premLines r.prems := by
                  have := List.getElem_mem hk'
                  rwa [List.getElem_zip] at this
                have hpk : (premLines[k]'(by omega)) < idx :=
                  hlt (premLines[k]'(by omega)) (List.getElem_mem (by omega))
                have hpcheck := hprems _ hzipMem
                dsimp only at hpcheck
                have hplines : (premLines[k]'(by omega)) < d.lines.length := Nat.lt_trans hpk hidx
                rw [List.getElem?_eq_getElem hplines] at hpcheck
                dsimp only at hpcheck
                have hfeq : (d.lines[premLines[k]'(by omega)]'hplines).formula =
                    r.prems[k].subst σ := of_decide_eq_true hpcheck
                rw [← hfeq]
                exact ih (premLines[k]'(by omega)) hpk hplines
  rw [← d.out_eq]
  exact hlines d.outIdx d.out_lt

/-- Simultaneous substitution closure across a `DAGFregeDeriv`, preserving line count identically. -/
def subst {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    (τ : Nat → BasisForm B) {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    DAGFregeDeriv B R (Γ.map (BasisForm.subst τ)) (φ.subst τ) where
  lines := d.lines.map (DAGFregeLine.subst τ)
  outIdx := d.outIdx
  out_lt := by simpa using d.out_lt
  out_eq := by simp [DAGFregeLine.subst, d.out_eq]
  valid := fun idx hidx => by
    have hidx' : idx < d.lines.length := by simpa using hidx
    have hv := d.valid idx hidx'
    dsimp only [DAGFregeLine.validAt] at hv ⊢
    rw [List.getElem?_eq_getElem hidx'] at hv
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx']
    dsimp only [Option.map_some, DAGFregeLine.subst]
    dsimp only at hv
    cases hjust : (d.lines[idx]'hidx').just with
    | hyp j =>
        rw [hjust] at hv
        dsimp only at hv ⊢
        cases hgj : Γ[j]? with
        | none => rw [hgj] at hv; simp at hv
        | some g =>
            rw [hgj] at hv
            rw [List.getElem?_map, hgj]
            have heq : (d.lines[idx]'hidx').formula = g := of_decide_eq_true hv
            simp [heq]
    | rule rIdx σ premLines =>
        rw [hjust] at hv
        dsimp only at hv ⊢
        cases hr : R[rIdx]? with
        | none => rw [hr] at hv; simp at hv
        | some r =>
            rw [hr] at hv
            dsimp only at hv ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
            rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
            refine ⟨⟨⟨?_, hlen⟩, hlt⟩, ?_⟩
            · rw [heq, BasisForm.subst_comp]
            · intro ⟨p, prem⟩ hzip
              have hcheck := hprems (p, prem) hzip
              dsimp only at hcheck ⊢
              have hp_lt : p < d.lines.length :=
                Nat.lt_trans (hlt p (List.of_mem_zip hzip).1) hidx'
              rw [List.getElem?_eq_getElem hp_lt] at hcheck
              rw [List.getElem?_map, List.getElem?_eq_getElem hp_lt]
              dsimp only [Option.map_some, DAGFregeLine.subst]
              dsimp only at hcheck
              have hpeq : (d.lines[p]'hp_lt).formula = prem.subst σ := of_decide_eq_true hcheck
              simp [hpeq, BasisForm.subst_comp]

/-- Exact line-count invariance of `DAGFregeDeriv.subst`. -/
@[simp] theorem dagLines_subst {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (τ : Nat → BasisForm B) {φ : BasisForm B}
    (d : DAGFregeDeriv B R Γ φ) : (d.subst τ).dagLines = d.dagLines := by
  simp [dagLines, subst]

/-- Symbol-size bound for `DAGFregeDeriv.subst` when every substituted variable maps to size `≤ M`. -/
theorem dagSymbolSize_subst_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (τ : Nat → BasisForm B) (M : Nat) (hM : 1 ≤ M)
    (hτ : ∀ v, (τ v).formSize ≤ M) {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    (d.subst τ).dagSymbolSize ≤ d.dagSymbolSize * M := by
  dsimp only [dagSymbolSize, subst]
  rw [List.map_map]
  exact sum_map_le_mul_sum (fun l => (l.formula.subst τ).formSize) (fun l => l.formula.formSize)
    M d.lines (fun l _ => BasisForm.formSize_subst_le τ l.formula M hM (fun v _ => hτ v))

/-- Choice-free index lookup for an element known to belong to a list. -/
def findIndexMem {α : Type*} [DecidableEq α] (x : α) :
    (xs : List α) → x ∈ xs → { i : Nat // xs[i]? = some x }
  | [], hx => False.elim (List.not_mem_nil hx)
  | y :: ys, hx =>
      if h : y = x then ⟨0, by simp [h]⟩
      else
        have hy : x ∈ ys := by
          rcases List.mem_cons.mp hx with rfl | hys
          · exact False.elim (h rfl)
          · exact hys
        let r := findIndexMem x ys hy
        ⟨r.val + 1, by simp [r.property]⟩

/-- Total symbol size of a raw list of `DAGFregeLine B`. -/
def linesSymbolSize {B : ConnectiveSig} (ls : List (DAGFregeLine B)) : Nat :=
  (ls.map fun l => l.formula.formSize).sum

/-- Hypothesis weakening on `DAGFregeDeriv`, preserving line count and symbol size identically. -/
def weaken {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ' : List (BasisForm B)}
    (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    DAGFregeDeriv B R Γ' φ :=
  let remap : DAGFregeLine B → DAGFregeLine B := fun l =>
    { formula := l.formula
      just := match l.just with
        | .hyp j =>
            if hj : j < Γ.length then
              .hyp (findIndexMem Γ[j] Γ' (hsub _ (List.getElem_mem hj))).val
            else .hyp 0
        | .rule rIdx σ ps => .rule rIdx σ ps }
  { lines := d.lines.map remap
    outIdx := d.outIdx
    out_lt := by simpa using d.out_lt
    out_eq := by simp [remap, d.out_eq]
    valid := fun idx hidx => by
      have hidx' : idx < d.lines.length := by simpa using hidx
      have hv := d.valid idx hidx'
      dsimp only [DAGFregeLine.validAt] at hv ⊢
      rw [List.getElem?_eq_getElem hidx'] at hv
      rw [List.getElem?_map, List.getElem?_eq_getElem hidx']
      dsimp only [Option.map_some, remap]
      dsimp only at hv
      cases hjust : (d.lines[idx]'hidx').just with
      | hyp j =>
          rw [hjust] at hv
          dsimp only at hv
          cases hgj : Γ[j]? with
          | none => rw [hgj] at hv; simp at hv
          | some g =>
              have hj : j < Γ.length := by
                by_contra hge
                rw [List.getElem?_eq_none (by omega)] at hgj
                cases hgj
              rw [hgj] at hv
              have heq : (d.lines[idx]'hidx').formula = g := of_decide_eq_true hv
              have hgj' : Γ[j] = g := by
                rw [List.getElem?_eq_getElem hj] at hgj
                exact Option.some.inj hgj
              simp only [hj, ↓reduceDIte]
              have hfind := (findIndexMem Γ[j] Γ' (hsub _ (List.getElem_mem hj))).property
              rw [hfind, heq, hgj']
              simp
      | rule rIdx σ premLines =>
          rw [hjust] at hv
          dsimp only at hv ⊢
          cases hr : R[rIdx]? with
          | none => rw [hr] at hv; simp at hv
          | some r =>
              rw [hr] at hv
              dsimp only at hv ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
              rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
              refine ⟨⟨⟨heq, hlen⟩, hlt⟩, ?_⟩
              intro ⟨p, prem⟩ hzip
              have hcheck := hprems (p, prem) hzip
              dsimp only at hcheck ⊢
              have hp_lt : p < d.lines.length :=
                Nat.lt_trans (hlt p (List.of_mem_zip hzip).1) hidx'
              rw [List.getElem?_eq_getElem hp_lt] at hcheck
              rw [List.getElem?_map, List.getElem?_eq_getElem hp_lt]
              dsimp only [Option.map_some, remap]
              exact hcheck }

/-- Line count is invariant under `DAGFregeDeriv.weaken`. -/
@[simp] theorem dagLines_weaken {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') {φ : BasisForm B}
    (d : DAGFregeDeriv B R Γ φ) : (d.weaken hsub).dagLines = d.dagLines := by
  simp [dagLines, weaken]

/-- Symbol size is invariant under `DAGFregeDeriv.weaken`. -/
@[simp] theorem dagSymbolSize_weaken {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') {φ : BasisForm B}
    (d : DAGFregeDeriv B R Γ φ) : (d.weaken hsub).dagSymbolSize = d.dagSymbolSize := by
  simp [dagSymbolSize, weaken, List.map_map, Function.comp_def]

/-- Append-only valid prefix of DAG Frege lines over `(B, R, Γ)`. -/
structure DAGState (B : ConnectiveSig) (R : List (FregeRule B)) (Γ : List (BasisForm B)) where
  lines : List (DAGFregeLine B)
  valid : ∀ i : Nat, i < lines.length → DAGFregeLine.validAt R Γ lines i = true

/-- Empty initial `DAGState`. -/
def DAGState.empty (B : ConnectiveSig) (R : List (FregeRule B)) (Γ : List (BasisForm B)) :
    DAGState B R Γ where
  lines := []
  valid := fun _ hi => by simp at hi

/-- Append a single already-validated line to a `DAGState B R Γ`. -/
def DAGState.pushLine {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    (st : DAGState B R Γ) (line : DAGFregeLine B)
    (hnew : DAGFregeLine.validAt R Γ (st.lines ++ [line]) st.lines.length = true) :
    DAGState B R Γ where
  lines := st.lines ++ [line]
  valid := fun idx hidx => by
    by_cases hlt : idx < st.lines.length
    · have hv := st.valid idx hlt
      dsimp only [DAGFregeLine.validAt] at hv ⊢
      rw [List.getElem?_append_left hlt]
      cases hget : st.lines[idx]? with
      | none => rw [hget] at hv; simp at hv
      | some ln =>
          rw [hget] at hv
          dsimp only at hv ⊢
          cases hjust : ln.just with
          | hyp j => rw [hjust] at hv; dsimp only at hv ⊢; exact hv
          | rule rIdx σ premLines =>
              rw [hjust] at hv
              dsimp only at hv ⊢
              cases hr : R[rIdx]? with
              | none => rw [hr] at hv; simp at hv
              | some r =>
                  rw [hr] at hv
                  dsimp only at hv ⊢
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
                  rcases hv with ⟨⟨⟨heq, hlen⟩, hp⟩, hprems⟩
                  refine ⟨⟨⟨heq, hlen⟩, hp⟩, ?_⟩
                  intro ⟨p, prem⟩ hzip
                  have hp_lt : p < st.lines.length := Nat.lt_trans (hp p (List.of_mem_zip hzip).1) hlt
                  rw [List.getElem?_append_left hp_lt]
                  exact hprems (p, prem) hzip
    · have hlen : st.lines.length = idx := by simp at hidx; omega
      subst hlen; exact hnew

/-- Appending a single line adds its AST size to `linesSymbolSize`. -/
theorem linesSymbolSize_append_singleton {B : ConnectiveSig}
    (ls : List (DAGFregeLine B)) (l : DAGFregeLine B) :
    linesSymbolSize (ls ++ [l]) = linesSymbolSize ls + l.formula.formSize := by
  simp [linesSymbolSize]

/-- Result of appending a sub-derivation of `φ` onto an existing valid prefix `init : DAGState B R Γ`. -/
structure TreeToDAGRes {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (init : DAGState B R Γ) (φ : BasisForm B) where
  state : DAGState B R Γ
  outIdx : Nat
  out_lt : outIdx < state.lines.length
  out_eq : (state.lines[outIdx]?).map (fun l => l.formula) = some φ
  len_ge : init.lines.length ≤ state.lines.length
  sym_ge : linesSymbolSize init.lines ≤ linesSymbolSize state.lines
  ext : ∀ i < init.lines.length, state.lines[i]? = init.lines[i]?
  addedLines : Nat
  addedSym : Nat
  len_eq : state.lines.length = init.lines.length + addedLines
  sym_eq : linesSymbolSize state.lines = linesSymbolSize init.lines + addedSym

/-- Result of chaining sub-derivations for a list of target formulas onto `init : DAGState B R Γ`. -/
structure TreeToDAGListRes {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (init : DAGState B R Γ) (targets : List (BasisForm B)) where
  state : DAGState B R Γ
  outIdxs : List Nat
  rel : List.Forall₂ (fun p ψ =>
    p < state.lines.length ∧ (state.lines[p]?).map (fun l => l.formula) = some ψ) outIdxs targets
  len_ge : init.lines.length ≤ state.lines.length
  sym_ge : linesSymbolSize init.lines ≤ linesSymbolSize state.lines
  ext : ∀ i < init.lines.length, state.lines[i]? = init.lines[i]?
  addedLines : Nat
  addedSym : Nat
  len_eq : state.lines.length = init.lines.length + addedLines
  sym_eq : linesSymbolSize state.lines = linesSymbolSize init.lines + addedSym

/-- Convert a `List.Forall₂` premise witness relation into the Boolean zip check used by `validAt`. -/
theorem forall₂_rel_imp_zip_all {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {st : DAGState B R Γ} (σ : Nat → BasisForm B) :
    ∀ {ps : List Nat} {prems : List (BasisForm B)},
      List.Forall₂ (fun p ψ =>
        p < st.lines.length ∧ (st.lines[p]?).map (fun l => l.formula) = some (ψ.subst σ))
        ps prems →
      ps.length = prems.length ∧
      (∀ p ∈ ps, p < st.lines.length) ∧
      ((List.zip ps prems).all fun (p, prem) =>
        match st.lines[p]? with
        | some pf => decide (pf.formula = prem.subst σ)
        | none => false) = true
  | [], [], .nil => by simp
  | p :: ps, prem :: prems, .cons ⟨hp_lt, hp_eq⟩ hrest => by
      have ih := forall₂_rel_imp_zip_all σ hrest
      refine ⟨by simp [ih.1], fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hp_lt
        · exact ih.2.1 q hmem, ?_⟩
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih.2.2, and_true]
      cases hget : st.lines[p]? with
      | none => rw [hget] at hp_eq; simp at hp_eq
      | some ln =>
          rw [hget] at hp_eq
          simp only [Option.map_some, Option.some.injEq] at hp_eq
          simp [hp_eq]

/-- Thread `step` sequentially over `n` target formulas `φs : Fin n → BasisForm B`. -/
def chainDAGChildren {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    (n : Nat) → (φs : Fin n → BasisForm B) →
    (step : (i : Fin n) → (s : DAGState B R Γ) → TreeToDAGRes s (φs i)) →
    (init : DAGState B R Γ) → TreeToDAGListRes init (List.ofFn φs)
  | 0, _, _, init =>
      { state := init
        outIdxs := []
        rel := .nil
        len_ge := Nat.le_refl _
        sym_ge := Nat.le_refl _
        ext := fun _ _ => rfl
        addedLines := 0
        addedSym := 0
        len_eq := rfl
        sym_eq := rfl }
  | n + 1, φs, step, init =>
      let r0 := step 0 init
      let rest := chainDAGChildren n (fun j => φs j.succ) (fun j s => step j.succ s) r0.state
      have hr0_rel : r0.outIdx < rest.state.lines.length ∧
          (rest.state.lines[r0.outIdx]?).map (fun l => l.formula) = some (φs 0) :=
        ⟨Nat.lt_of_lt_of_le r0.out_lt rest.len_ge, by rw [rest.ext _ r0.out_lt]; exact r0.out_eq⟩
      { state := rest.state
        outIdxs := r0.outIdx :: rest.outIdxs
        rel := by rw [List.ofFn_succ]; exact .cons hr0_rel rest.rel
        len_ge := Nat.le_trans r0.len_ge rest.len_ge
        sym_ge := Nat.le_trans r0.sym_ge rest.sym_ge
        ext := fun i hi => by
          rw [rest.ext i (Nat.lt_of_lt_of_le hi r0.len_ge)]
          exact r0.ext i hi
        addedLines := r0.addedLines + rest.addedLines
        addedSym := r0.addedSym + rest.addedSym
        len_eq := by rw [rest.len_eq, r0.len_eq, Nat.add_assoc]
        sym_eq := by rw [rest.sym_eq, r0.sym_eq, Nat.add_assoc] }

/-- Exact line-count and symbol-size summation across `chainDAGChildren`. -/
theorem chainDAGChildren_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    ∀ (n : Nat) (φs : Fin n → BasisForm B) (ls ss : Fin n → Nat)
      (step : (i : Fin n) → (s : DAGState B R Γ) → TreeToDAGRes s (φs i)),
      (∀ i s, (step i s).addedLines = ls i ∧ (step i s).addedSym = ss i) →
      ∀ (init : DAGState B R Γ),
      (chainDAGChildren n φs step init).addedLines = finSum n ls ∧
      (chainDAGChildren n φs step init).addedSym = finSum n ss
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, φs, ls, ss, step, hspec, init => by
      have ih := chainDAGChildren_bounds n (fun j => φs j.succ) (fun j => ls j.succ)
        (fun j => ss j.succ) (fun j s => step j.succ s) (fun j s => hspec j.succ s)
        (step 0 init).state
      simp only [chainDAGChildren, finSum, (hspec 0 init).1, (hspec 0 init).2, ih.1, ih.2,
        and_self]

/-- Helper transferring `List.Forall₂` across a mapped right list. -/
theorem forall₂_map_right {α β γ : Type*} (P : α → γ → Prop) (f : β → γ) :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs (ys.map f) → List.Forall₂ (fun x y => P x (f y)) xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall₂_map_right P f hs)

/-- Recursive `TreeFregeDeriv → DAGState` compiler preserving exact line count and symbol size. -/
def treeToDAGAux {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    {φ : BasisForm B} → (d : TreeFregeDeriv B R Γ φ) → (init : DAGState B R Γ) →
      TreeToDAGRes init φ
  | φ, .hyp hmem, init =>
      let j := findIndexMem φ Γ hmem
      let line : DAGFregeLine B := { formula := φ, just := .hyp j.val }
      have hnew : DAGFregeLine.validAt R Γ (init.lines ++ [line]) init.lines.length = true := by
        simp [DAGFregeLine.validAt, j.property, line]
      let st' := init.pushLine line hnew
      { state := st'
        outIdx := init.lines.length
        out_lt := by simp [st', DAGState.pushLine]
        out_eq := by simp [st', DAGState.pushLine, line]
        len_ge := by simp [st', DAGState.pushLine]
        sym_ge := by simp [st', DAGState.pushLine, linesSymbolSize_append_singleton]
        ext := fun i hi => by simp [st', DAGState.pushLine, List.getElem?_append_left hi]
        addedLines := 1
        addedSym := φ.formSize
        len_eq := by simp [st', DAGState.pushLine]
        sym_eq := by simp [st', DAGState.pushLine, linesSymbolSize_append_singleton, line] }
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children, init =>
      let rIdx := findIndexMem r R hr
      let chRes := chainDAGChildren r.prems.length (fun i => r.prems[i].subst σ)
        (fun i s => treeToDAGAux (children i) s) init
      have hofFn : List.ofFn (fun i : Fin r.prems.length => r.prems[i].subst σ) =
          r.prems.map (BasisForm.subst σ) := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2; simp
      have hrel : List.Forall₂ (fun p ψ =>
          p < chRes.state.lines.length ∧
          (chRes.state.lines[p]?).map (fun l => l.formula) = some (ψ.subst σ))
          chRes.outIdxs r.prems := by
        have h1 : List.Forall₂ (fun p ψ =>
            p < chRes.state.lines.length ∧
            (chRes.state.lines[p]?).map (fun l => l.formula) = some ψ)
            chRes.outIdxs (r.prems.map (BasisForm.subst σ)) := by
          simpa only [hofFn] using chRes.rel
        exact forall₂_map_right
          (fun p ψ => p < chRes.state.lines.length ∧
            (chRes.state.lines[p]?).map (fun l => l.formula) = some ψ)
          (BasisForm.subst σ) h1
      have hchecks := forall₂_rel_imp_zip_all σ hrel
      let line : DAGFregeLine B :=
        { formula := r.concl.subst σ
          just := .rule rIdx.val σ chRes.outIdxs }
      have hnew : DAGFregeLine.validAt R Γ (chRes.state.lines ++ [line])
          chRes.state.lines.length = true := by
        dsimp only [DAGFregeLine.validAt]
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, rIdx.property,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, line, hchecks.1, true_and]
        refine ⟨fun p hp => hchecks.2.1 p hp, ?_⟩
        intro ⟨p, prem⟩ hzip
        have hpk : p < chRes.state.lines.length := hchecks.2.1 p (List.of_mem_zip hzip).1
        rw [List.getElem?_append_left hpk]
        exact (by
          have := hchecks.2.2
          rw [List.all_eq_true] at this
          exact this (p, prem) hzip)
      let st' := chRes.state.pushLine line hnew
      { state := st'
        outIdx := chRes.state.lines.length
        out_lt := by simp [st', DAGState.pushLine]
        out_eq := by simp [st', DAGState.pushLine, line]
        len_ge := Nat.le_trans chRes.len_ge (by simp [st', DAGState.pushLine])
        sym_ge := Nat.le_trans chRes.sym_ge
          (by simp [st', DAGState.pushLine, linesSymbolSize_append_singleton])
        ext := fun i hi => by
          simp only [st', DAGState.pushLine]
          rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi chRes.len_ge)]
          exact chRes.ext i hi
        addedLines := chRes.addedLines + 1
        addedSym := chRes.addedSym + (r.concl.subst σ).formSize
        len_eq := by simp [st', DAGState.pushLine, chRes.len_eq, Nat.add_assoc]
        sym_eq := by
          simp [st', DAGState.pushLine, linesSymbolSize_append_singleton, line,
            chRes.sym_eq, Nat.add_assoc] }

/-- Exact line-count and symbol-size preservation of `treeToDAGAux`. -/
theorem treeToDAGAux_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} :
    ∀ {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ) (init : DAGState B R Γ),
      (treeToDAGAux d init).addedLines = d.treeLines ∧
      (treeToDAGAux d init).addedSym = d.treeSymbolSize
  | _, .hyp _ , _ => ⟨rfl, rfl⟩
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children, init => by
      have ih := chainDAGChildren_bounds r.prems.length
        (fun i => r.prems[i].subst σ)
        (fun i => (children i).treeLines)
        (fun i => (children i).treeSymbolSize)
        (fun i s => treeToDAGAux (children i) s)
        (fun i s => treeToDAGAux_bounds (children i) s)
        init
      simp only [treeToDAGAux, TreeFregeDeriv.treeLines, TreeFregeDeriv.treeSymbolSize,
        ih.1, ih.2]
      constructor <;> omega

/-- Compile a `TreeFregeDeriv` into a `DAGFregeDeriv` with identical line count and symbol size. -/
def treeToDAG {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ) : DAGFregeDeriv B R Γ φ :=
  let res := treeToDAGAux d (DAGState.empty B R Γ)
  { lines := res.state.lines
    outIdx := res.outIdx
    out_lt := res.out_lt
    valid := res.state.valid
    out_eq := by
      have h := res.out_eq
      rw [List.getElem?_eq_getElem res.out_lt] at h
      simpa using h }

/-- Exact line-count preservation for `treeToDAG`. -/
@[simp] theorem treeToDAG_dagLines {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ) :
    (treeToDAG d).dagLines = d.treeLines := by
  have hb := treeToDAGAux_bounds d (DAGState.empty B R Γ)
  have hlen := (treeToDAGAux d (DAGState.empty B R Γ)).len_eq
  rw [hb.1] at hlen
  simpa [treeToDAG, dagLines, DAGState.empty] using hlen

/-- Exact symbol-size preservation for `treeToDAG`. -/
@[simp] theorem treeToDAG_dagSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : TreeFregeDeriv B R Γ φ) :
    (treeToDAG d).dagSymbolSize = d.treeSymbolSize := by
  have hb := treeToDAGAux_bounds d (DAGState.empty B R Γ)
  have hsym := (treeToDAGAux d (DAGState.empty B R Γ)).sym_eq
  rw [hb.2] at hsym
  simpa [treeToDAG, dagSymbolSize, linesSymbolSize, DAGState.empty] using hsym


end DAGFregeDeriv

/-- Implicational completeness predicate for rule set `R` over basis `B`: every semantic
entailment `Γ ⊨ φ` has a tree-like derivation `TreeFregeDeriv B R Γ φ`. -/
def ImplicationallyComplete (B : ConnectiveSig) (R : List (FregeRule B)) : Prop :=
  ∀ (Γ : List (BasisForm B)) (φ : BasisForm B),
    Entails Γ φ → Nonempty (TreeFregeDeriv B R Γ φ)

/-- Complete propositional Frege system `(B, R)` parameterized by arbitrary finite Boolean basis
`B` and finite sound implicationally complete schematic rule set `R`. -/
structure FregeSystem (B : ConnectiveSig) (R : List (FregeRule B)) : Prop where
  funcComplete : FunctionallyComplete B
  sound : ruleSetSound R
  complete : ImplicationallyComplete B R

/-- Choice-free soundness theorem for any `FregeSystem B R`: both DAG and tree-like proofs
of `φ` from `Γ` guarantee `Entails Γ φ` (and empty-context proofs guarantee `Tautology φ`). -/
theorem fregeSystem_sound {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) :
    (∀ {Γ φ}, DAGFregeDeriv B R Γ φ → Entails Γ φ) ∧
    (∀ {Γ φ}, TreeFregeDeriv B R Γ φ → Entails Γ φ) :=
  ⟨fun d => DAGFregeDeriv.dagFrege_sound sys.sound d,
   fun d => TreeFregeDeriv.treeFrege_sound sys.sound d⟩

/-! ## Section 4: Generic Kalmár Completeness & Four Canonical Propositional Frege Systems -/

namespace BasisOps

/-- Right-nested implication chain `φ₀ → φ₁ → ⋯ → φ_{k-1} → ψ` built using `ops.imp`. -/
def impChain {B : ConnectiveSig} (ops : BasisOps B) :
    List (BasisForm B) → BasisForm B → BasisForm B
  | [], ψ => ψ
  | φ :: rest, ψ => ops.imp φ (impChain ops rest ψ)

/-- Simultaneous substitution distributes over `ops.impChain`. -/
@[simp] theorem subst_impChain {B : ConnectiveSig} (ops : BasisOps B) (σ : Nat → BasisForm B) :
    ∀ (xs : List (BasisForm B)) (ψ : BasisForm B),
      (ops.impChain xs ψ).subst σ = ops.impChain (xs.map (BasisForm.subst σ)) (ψ.subst σ)
  | [], _ => rfl
  | φ :: rest, ψ => by
      simp only [impChain, BasisOps.subst_imp, List.map_cons, subst_impChain ops σ rest ψ]

/-- Boolean evaluation characterization of `ops.impChain`. -/
theorem eval_impChain_eq_true_iff {B : ConnectiveSig} (ops : BasisOps B) (ρ : Nat → Bool) :
    ∀ (xs : List (BasisForm B)) (ψ : BasisForm B),
      (ops.impChain xs ψ).eval ρ = true ↔ ((∀ φ ∈ xs, φ.eval ρ = true) → ψ.eval ρ = true)
  | [], ψ => by simp [impChain]
  | φ :: rest, ψ => by
      simp only [impChain, BasisOps.eval_imp, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons,
        eval_impChain_eq_true_iff ops ρ rest ψ]
      constructor
      · intro h hmem
        rcases h with hφ | hrest
        · exact False.elim (by have := hmem φ (Or.inl rfl); simp_all)
        · exact hrest (fun x hx => hmem x (Or.inr hx))
      · intro h
        by_cases hφ : φ.eval ρ = true
        · exact Or.inr (fun hrest => h (fun x hx => by rcases hx with rfl | h' <;> [exact hφ; exact hrest x h']))
        · exact Or.inl (Bool.eq_false_iff.mpr hφ)

end BasisOps

/-- Minimal `{¬, →}` Hilbert core (`MP`, `K`, `S`, `Contra`) inside `(B, R)` relative to
extracted operators `ops`. -/
structure PureHilbertKernel (B : ConnectiveSig) (R : List (FregeRule B)) (ops : BasisOps B) where
  mp : TreeFregeDeriv B R [.var 0, ops.imp (.var 0) (.var 1)] (.var 1)
  kAxiom : TreeFregeProof B R (ops.imp (.var 0) (ops.imp (.var 1) (.var 0)))
  sAxiom : TreeFregeProof B R
    (ops.imp (ops.imp (.var 0) (ops.imp (.var 1) (.var 2)))
      (ops.imp (ops.imp (.var 0) (.var 1)) (ops.imp (.var 0) (.var 2))))
  contraAxiom : TreeFregeProof B R
    (ops.imp (ops.imp (ops.neg (.var 0)) (ops.neg (.var 1))) (ops.imp (.var 1) (.var 0)))

/-- Full Kalmár completeness kernel over `(B, R)`: extends `PureHilbertKernel` with the finite
set of truth-table evaluation axioms for every primitive connective `c : Fin B.numConns` and
Boolean input vector `b : Fin (B.arity c) → Bool`. -/
structure KalmarKernel (B : ConnectiveSig) (R : List (FregeRule B)) (ops : BasisOps B)
    extends PureHilbertKernel B R ops where
  connAx : (c : Fin B.numConns) → (b : Fin (B.arity c) → Bool) →
    TreeFregeProof B R
      (ops.impChain
        (List.ofFn fun i : Fin (B.arity c) => if b i then .var i.val else ops.neg (.var i.val))
        (if B.sem c b then BasisForm.app c (fun i => .var i.val)
         else ops.neg (BasisForm.app c (fun i => .var i.val))))

private inductive HDeriv (B : ConnectiveSig) (ops : BasisOps B) (Extra : Type)
    (Γ : List (BasisForm B)) : BasisForm B → Type where
  | hyp {φ : BasisForm B} (h : φ ∈ Γ) : HDeriv B ops Extra Γ φ
  | kAx (A C : BasisForm B) : HDeriv B ops Extra Γ (ops.imp A (ops.imp C A))
  | sAx (A C D : BasisForm B) :
      HDeriv B ops Extra Γ
        (ops.imp (ops.imp A (ops.imp C D)) (ops.imp (ops.imp A C) (ops.imp A D)))
  | contraAx (A C : BasisForm B) :
      HDeriv B ops Extra Γ (ops.imp (ops.imp (ops.neg A) (ops.neg C)) (ops.imp C A))
  | connAx (extra : Extra) (c : Fin B.numConns) (b : Fin (B.arity c) → Bool)
      (args : Fin (B.arity c) → BasisForm B) :
      HDeriv B ops Extra Γ
        (ops.impChain
          (List.ofFn fun i : Fin (B.arity c) => if b i then args i else ops.neg (args i))
          (if B.sem c b then BasisForm.app c args else ops.neg (BasisForm.app c args)))
  | mp {A C : BasisForm B} :
      HDeriv B ops Extra Γ (ops.imp A C) → HDeriv B ops Extra Γ A → HDeriv B ops Extra Γ C

private def HDeriv.weaken {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ x ∈ Γ, x ∈ Γ') :
    {φ : BasisForm B} → HDeriv B ops Extra Γ φ → HDeriv B ops Extra Γ' φ
  | _, .hyp h => .hyp (hsub _ h)
  | _, .kAx A C => .kAx A C
  | _, .sAx A C D => .sAx A C D
  | _, .contraAx A C => .contraAx A C
  | _, .connAx ex c b args => .connAx ex c b args
  | _, .mp dImp dA => .mp (weaken hsub dImp) (weaken hsub dA)

private def HDeriv.impRefl {B : ConnectiveSig} (ops : BasisOps B) (Extra : Type)
    (Γ : List (BasisForm B)) (A : BasisForm B) : HDeriv B ops Extra Γ (ops.imp A A) :=
  .mp (.mp (.sAx A (ops.imp A A) A) (.kAx A (ops.imp A A))) (.kAx A A)

private def HDeriv.deduct {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} {φ : BasisForm B} :
    {ψ : BasisForm B} → HDeriv B ops Extra (φ :: Γ) ψ → HDeriv B ops Extra Γ (ops.imp φ ψ)
  | ψ, .hyp h =>
      if heq : ψ = φ then by
        subst heq; exact HDeriv.impRefl ops Extra Γ _
      else
        have hΓ : ψ ∈ Γ := by
          rcases List.mem_cons.mp h with rfl | hmem
          · exact False.elim (heq rfl)
          · exact hmem
        .mp (.kAx _ φ) (.hyp hΓ)
  | _, .kAx A C => .mp (.kAx _ φ) (.kAx A C)
  | _, .sAx A C D => .mp (.kAx _ φ) (.sAx A C D)
  | _, .contraAx A C => .mp (.kAx _ φ) (.contraAx A C)
  | _, .connAx ex c b args => .mp (.kAx _ φ) (.connAx ex c b args)
  | _, .mp dImp dA => .mp (.mp (.sAx φ _ _) (deduct dImp)) (deduct dA)

private def HDeriv.exFalso {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} (A C : BasisForm B) (hA : HDeriv B ops Extra Γ A)
    (hNA : HDeriv B ops Extra Γ (ops.neg A)) : HDeriv B ops Extra Γ C :=
  .mp (.mp (.contraAx C A) (.mp (.kAx (ops.neg A) (ops.neg C)) hNA)) hA

private def HDeriv.dne {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} (A : BasisForm B)
    (hNNA : HDeriv B ops Extra Γ (ops.neg (ops.neg A))) : HDeriv B ops Extra Γ A :=
  let T := ops.imp A A
  have h1 : HDeriv B ops Extra (ops.neg A :: Γ) (ops.neg T) :=
    HDeriv.exFalso (ops.neg A) (ops.neg T) (.hyp List.mem_cons_self)
      (hNNA.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
  .mp (.mp (.contraAx A T) (HDeriv.deduct h1)) (HDeriv.impRefl ops Extra Γ A)

private def HDeriv.dni {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} (A : BasisForm B) (hA : HDeriv B ops Extra Γ A) :
    HDeriv B ops Extra Γ (ops.neg (ops.neg A)) :=
  have hdneNeg : HDeriv B ops Extra [ops.neg (ops.neg (ops.neg A))] (ops.neg A) :=
    HDeriv.dne (ops.neg A) (.hyp List.mem_cons_self)
  have hImp : HDeriv B ops Extra [] (ops.imp (ops.neg (ops.neg (ops.neg A))) (ops.neg A)) :=
    HDeriv.deduct hdneNeg
  .mp (.mp (.contraAx (ops.neg (ops.neg A)) A) (hImp.weaken (fun _ hx => by cases hx))) hA

private def HDeriv.contraPos {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} {A C : BasisForm B} (hImp : HDeriv B ops Extra Γ (ops.imp A C))
    (hNC : HDeriv B ops Extra Γ (ops.neg C)) : HDeriv B ops Extra Γ (ops.neg A) :=
  let T := ops.imp A A
  have hsub : ∀ x ∈ Γ, x ∈ ops.neg (ops.neg A) :: Γ := fun _ hx => List.mem_cons_of_mem _ hx
  have hA : HDeriv B ops Extra (ops.neg (ops.neg A) :: Γ) A :=
    HDeriv.dne A (.hyp List.mem_cons_self)
  have hC : HDeriv B ops Extra (ops.neg (ops.neg A) :: Γ) C := .mp (hImp.weaken hsub) hA
  have hNT : HDeriv B ops Extra (ops.neg (ops.neg A) :: Γ) (ops.neg T) :=
    HDeriv.exFalso C (ops.neg T) hC (hNC.weaken hsub)
  .mp (.mp (.contraAx (ops.neg A) T) (HDeriv.deduct hNT)) (HDeriv.impRefl ops Extra Γ A)

private def HDeriv.contraElim {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} {A C : BasisForm B} (hT : HDeriv B ops Extra Γ (ops.imp A C))
    (hF : HDeriv B ops Extra Γ (ops.imp (ops.neg A) C)) : HDeriv B ops Extra Γ C :=
  let T := ops.imp A A
  have hsub : ∀ x ∈ Γ, x ∈ ops.neg C :: Γ := fun _ hx => List.mem_cons_of_mem _ hx
  have hNC : HDeriv B ops Extra (ops.neg C :: Γ) (ops.neg C) := .hyp List.mem_cons_self
  have hNA := HDeriv.contraPos (hT.weaken hsub) hNC
  have hNNA := HDeriv.contraPos (hF.weaken hsub) hNC
  have hNT := HDeriv.exFalso (ops.neg A) (ops.neg T) hNA hNNA
  .mp (.mp (.contraAx C T) (HDeriv.deduct hNT)) (HDeriv.impRefl ops Extra Γ A)

private def HDeriv.ofImpChain {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} :
    (xs : List (BasisForm B)) → {ψ : BasisForm B} →
    HDeriv B ops Extra Γ (ops.impChain xs ψ) →
    (∀ x ∈ xs, HDeriv B ops Extra Γ x) → HDeriv B ops Extra Γ ψ
  | [], _, hd, _ => hd
  | x :: rest, _, hd, hxs =>
      HDeriv.ofImpChain rest (.mp hd (hxs x List.mem_cons_self))
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private def HDeriv.ofImpChainOfFn {B : ConnectiveSig} {ops : BasisOps B} {Extra : Type}
    {Γ : List (BasisForm B)} :
    (n : Nat) → (f : Fin n → BasisForm B) → {ψ : BasisForm B} →
    HDeriv B ops Extra Γ (ops.impChain (List.ofFn f) ψ) →
    (∀ i, HDeriv B ops Extra Γ (f i)) → HDeriv B ops Extra Γ ψ
  | 0, _, _, hd, _ => by simpa [BasisOps.impChain] using hd
  | n + 1, f, _, hd, hf =>
      have hstep := HDeriv.mp (by rw [List.ofFn_succ, BasisOps.impChain] at hd; exact hd) (hf 0)
      HDeriv.ofImpChainOfFn n (fun j => f j.succ) hstep (fun j => hf j.succ)

private def TreeFregeDeriv.graft2 {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {A C D : BasisForm B} (d : TreeFregeDeriv B R [A, C] D)
    (dA : TreeFregeDeriv B R Γ A) (dC : TreeFregeDeriv B R Γ C) :
    TreeFregeDeriv B R Γ D :=
  d.graft fun ψ hψ =>
    if hA : ψ = A then hA ▸ dA
    else if hC : ψ = C then hC ▸ dC
    else False.elim (by simp [hA, hC] at hψ)

private def HDeriv.toTreeGeneric {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Extra : Type} (pk : PureHilbertKernel B R ops)
    (onConn : Extra → (c : Fin B.numConns) → (b : Fin (B.arity c) → Bool) →
      TreeFregeProof B R
        (ops.impChain
          (List.ofFn fun i : Fin (B.arity c) => if b i then .var i.val else ops.neg (.var i.val))
          (if B.sem c b then BasisForm.app c (fun i => .var i.val)
           else ops.neg (BasisForm.app c (fun i => .var i.val)))))
    {Γ : List (BasisForm B)} :
    {φ : BasisForm B} → HDeriv B ops Extra Γ φ → TreeFregeDeriv B R Γ φ
  | _, .hyp h => .hyp h
  | _, .kAx A C =>
      let σ : Nat → BasisForm B := fun v => if v = 0 then A else C
      TreeFregeDeriv.castConcl (by simp [σ, BasisOps.subst_imp])
        ((pk.kAxiom.subst σ).weaken (fun _ h => by cases h))
  | _, .sAx A C D =>
      let σ : Nat → BasisForm B := fun v => if v = 0 then A else if v = 1 then C else D
      TreeFregeDeriv.castConcl (by simp [σ, BasisOps.subst_imp])
        ((pk.sAxiom.subst σ).weaken (fun _ h => by cases h))
  | _, .contraAx A C =>
      let σ : Nat → BasisForm B := fun v => if v = 0 then A else C
      TreeFregeDeriv.castConcl (by simp [σ, BasisOps.subst_imp, BasisOps.subst_neg])
        ((pk.contraAxiom.subst σ).weaken (fun _ h => by cases h))
  | _, .connAx ex c b args =>
      let σ : Nat → BasisForm B := fun v => if h : v < B.arity c then args ⟨v, h⟩ else .var 0
      have harg : (fun i : Fin (B.arity c) => σ i.val) = args := by
        funext i; simp [σ, i.isLt]
      have hlist : (List.ofFn fun i : Fin (B.arity c) =>
            if b i then .var i.val else ops.neg (.var i.val)).map (BasisForm.subst σ) =
          List.ofFn fun i : Fin (B.arity c) => if b i then args i else ops.neg (args i) := by
        rw [List.map_ofFn]; congr 1; funext i
        by_cases hbi : b i = true
        · simp [hbi, σ, i.isLt]
        · simp [hbi, σ, i.isLt, BasisOps.subst_neg]
      have hres : (if B.sem c b then BasisForm.app c (fun i => .var i.val)
            else ops.neg (BasisForm.app c (fun i => .var i.val))).subst σ =
          (if B.sem c b then BasisForm.app c args else ops.neg (BasisForm.app c args)) := by
        by_cases hsem : B.sem c b = true
        · simp [hsem, BasisForm.subst_app, harg]
        · simp [hsem, BasisForm.subst_app, BasisOps.subst_neg, harg]
      TreeFregeDeriv.castConcl (by simp [BasisOps.subst_impChain, hlist, hres])
        (((onConn ex c b).subst σ).weaken (fun _ h => by cases h))
  | _, .mp (A := A) (C := C) dImp dA =>
      let σ : Nat → BasisForm B := fun v => if v = 0 then A else C
      have hsub : TreeFregeDeriv B R [A, ops.imp A C] C :=
        TreeFregeDeriv.castConcl (by simp [σ])
          (TreeFregeDeriv.weaken (Γ' := [A, ops.imp A C]) (fun ψ hψ => by
            simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hψ
            rcases hψ with ⟨x, rfl | rfl, rfl⟩
            · exact List.mem_cons_self
            · simp [σ, BasisOps.subst_imp]) (pk.mp.subst σ))
      TreeFregeDeriv.graft2 hsub (dA.toTreeGeneric pk onConn) (dImp.toTreeGeneric pk onConn)

private def litCtx {B : ConnectiveSig} (ops : BasisOps B) (α : Nat → Bool) :
    Nat → List (BasisForm B)
  | 0 => []
  | k + 1 => (if α k then .var k else ops.neg (.var k)) :: litCtx ops α k

private theorem mem_litCtx {B : ConnectiveSig} (ops : BasisOps B) (α : Nat → Bool) :
    ∀ {k v : Nat}, v < k → (if α v then .var v else ops.neg (.var v)) ∈ litCtx ops α k
  | 0, _, hv => by cases hv
  | k + 1, v, hv => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | rfl
      · exact List.mem_cons_of_mem _ (mem_litCtx ops α hlt)
      · exact List.mem_cons_self

private theorem litCtx_congr {B : ConnectiveSig} (ops : BasisOps B) {α β : Nat → Bool} :
    ∀ (k : Nat), (∀ v < k, α v = β v) → litCtx ops α k = litCtx ops β k
  | 0, _ => rfl
  | k + 1, h => by
      dsimp only [litCtx]
      rw [h k (Nat.lt_succ_self k),
        litCtx_congr ops k (fun v hv => h v (Nat.lt_trans hv (Nat.lt_succ_self k)))]

private theorem raw_maxVarSucc_mem_le {B : ConnectiveSig} (c : Fin B.numConns)
    (args : List (RawBasisForm B)) :
    ∀ x ∈ args, x.maxVarSucc ≤ (RawBasisForm.app c args).maxVarSucc := by
  intro x hx
  simp only [RawBasisForm.maxVarSucc, RawBasisForm.maxVarSuccList_eq_foldl]
  exact foldl_max_mem RawBasisForm.maxVarSucc args 0 hx

private def kalmarEvalAux {B : ConnectiveSig} (ops : BasisOps B) (k : Nat) (α : Nat → Bool) :
    ∀ (r : RawBasisForm B) (hwf : r.wf = true), r.maxVarSucc ≤ k →
      HDeriv B ops Unit (litCtx ops α k)
        (if r.eval α then ⟨r, hwf⟩ else ops.neg ⟨r, hwf⟩)
  | .var v, hwf, hvar => by
      have hv : v < k := by simp only [RawBasisForm.maxVarSucc] at hvar; omega
      have hm := mem_litCtx ops α hv
      have hsub : (⟨RawBasisForm.var v, hwf⟩ : BasisForm B) = BasisForm.var v := rfl
      have hev : (RawBasisForm.var v : RawBasisForm B).eval α = α v := rfl
      rw [hsub, hev]
      cases hα : α v
      · simp only [hα, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact .hyp hm
      · simp only [hα, ↓reduceIte] at hm ⊢; exact .hyp hm
  | .app c args, hwf, hvar => by
      have hwf' : args.length = B.arity c ∧ ∀ x ∈ args, x.wf = true := by
        have := hwf
        simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq,
          RawBasisForm.wfList_eq_all] at this
        exact this
      let argF : Fin (B.arity c) → BasisForm B := fun i =>
        ⟨args[i.val]'(hwf'.1.symm ▸ i.isLt), hwf'.2 _ (List.getElem_mem _)⟩
      let b : Fin (B.arity c) → Bool := fun i => (argF i).eval α
      have happ : BasisForm.app c argF = ⟨.app c args, hwf⟩ := by
        apply Subtype.ext
        simp only [BasisForm.app]
        congr 1
        apply List.ext_getElem (by simp [hwf'.1])
        intro m hm1 hm2
        simp [argF]
      have hev : (RawBasisForm.app c args).eval α = B.sem c b := by
        change BasisForm.eval α ⟨RawBasisForm.app c args, hwf⟩ = B.sem c b
        rw [← happ, BasisForm.eval_app]
      have hch : ∀ i : Fin (B.arity c),
          HDeriv B ops Unit (litCtx ops α k) (if b i then argF i else ops.neg (argF i)) := fun i => by
        have hmv : (args[i.val]'(hwf'.1.symm ▸ i.isLt)).maxVarSucc ≤ k :=
          Nat.le_trans (raw_maxVarSucc_mem_le c args _ (List.getElem_mem _)) hvar
        exact kalmarEvalAux ops k α (args[i.val]'(hwf'.1.symm ▸ i.isLt))
          (hwf'.2 _ (List.getElem_mem _)) hmv
      have hres := HDeriv.ofImpChainOfFn (B.arity c)
        (fun i => if b i then argF i else ops.neg (argF i))
        (.connAx () c b argF) hch
      rw [happ] at hres
      simpa only [hev] using hres
termination_by r => sizeOf r
decreasing_by
  have hmem := List.sizeOf_lt_of_mem
    (List.getElem_mem (l := args) (n := i.val) (hwf'.1.symm ▸ i.isLt))
  simp only [RawBasisForm.app.sizeOf_spec]
  omega

private def varElim {B : ConnectiveSig} (ops : BasisOps B) (φ : BasisForm B) :
    (m : Nat) →
    (∀ α : Fin m → Bool,
      HDeriv B ops Unit (litCtx ops (fun v => if h : v < m then α ⟨v, h⟩ else false) m) φ) →
    HDeriv B ops Unit [] φ
  | 0, h => h Fin.elim0
  | m + 1, h =>
      varElim ops φ m fun α =>
        let αT : Fin (m + 1) → Bool := fun i => if hi : i.val < m then α ⟨i.val, hi⟩ else true
        let αF : Fin (m + 1) → Bool := fun i => if hi : i.val < m then α ⟨i.val, hi⟩ else false
        let β : Nat → Bool := fun v => if hv : v < m then α ⟨v, hv⟩ else false
        let ctx := litCtx ops β m
        have hT0 : litCtx ops (fun v => if h : v < m + 1 then αT ⟨v, h⟩ else false) (m + 1) =
            .var m :: ctx := by
          have hhead : (if (if h : m < m + 1 then αT ⟨m, h⟩ else false) then
              (.var m : BasisForm B) else ops.neg (.var m)) = .var m := by simp [αT]
          have htail : litCtx ops (fun v => if h : v < m + 1 then αT ⟨v, h⟩ else false) m = ctx :=
            litCtx_congr ops m (fun v hv => by simp [β, αT, hv, Nat.lt_succ_of_lt hv])
          dsimp only [litCtx]; rw [hhead, htail]
        have hF0 : litCtx ops (fun v => if h : v < m + 1 then αF ⟨v, h⟩ else false) (m + 1) =
            ops.neg (.var m) :: ctx := by
          have hhead : (if (if h : m < m + 1 then αF ⟨m, h⟩ else false) then
              (.var m : BasisForm B) else ops.neg (.var m)) = ops.neg (.var m) := by simp [αF]
          have htail : litCtx ops (fun v => if h : v < m + 1 then αF ⟨v, h⟩ else false) m = ctx :=
            litCtx_congr ops m (fun v hv => by simp [β, αF, hv, Nat.lt_succ_of_lt hv])
          dsimp only [litCtx]; rw [hhead, htail]
        have hdT : HDeriv B ops Unit ctx (ops.imp (.var m) φ) := HDeriv.deduct (hT0 ▸ h αT)
        have hdF : HDeriv B ops Unit ctx (ops.imp (ops.neg (.var m)) φ) :=
          HDeriv.deduct (hF0 ▸ h αF)
        HDeriv.contraElim hdT hdF

/-- Constructive, choice-free Kalmár Implicational Completeness Theorem:
any basis `B` and rule set `R` equipped with a `KalmarKernel B R ops` is implicationally
complete (producing explicit `TreeFregeDeriv` witnesses). -/
def treeDerivOfEntails {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (Γ : List (BasisForm B)) (φ : BasisForm B)
    (hent : Entails Γ φ) : TreeFregeDeriv B R Γ φ :=
  let ψ := ops.impChain Γ φ
  have htaut : ∀ ρ : Nat → Bool, ψ.eval ρ = true := fun ρ =>
    (BasisOps.eval_impChain_eq_true_iff ops ρ Γ φ).mpr (hent ρ)
  let hdEmpty : HDeriv B ops Unit [] ψ := varElim ops ψ ψ.maxVarSucc fun α =>
    let ρ : Nat → Bool := fun v => if h : v < ψ.maxVarSucc then α ⟨v, h⟩ else false
    have hev : ψ.val.eval ρ = true := htaut ρ
    have hk := kalmarEvalAux ops ψ.maxVarSucc ρ ψ.val ψ.property (Nat.le_refl _)
    by dsimp only [ρ] at hk; rw [hev] at hk; exact hk
  let hdCtx : HDeriv B ops Unit Γ φ :=
    HDeriv.ofImpChain Γ (hdEmpty.weaken (fun _ hx => by cases hx)) (fun x hx => .hyp hx)
  hdCtx.toTreeGeneric kk.toPureHilbertKernel (fun _ => kk.connAx)

/-- Implicational completeness from any `KalmarKernel B R ops`. -/
theorem implicationallyComplete_of_kalmar {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} (kk : KalmarKernel B R ops) :
    ImplicationallyComplete B R :=
  fun Γ φ hent => ⟨treeDerivOfEntails kk Γ φ hent⟩

private theorem finNonemptyPi : ∀ (n : Nat) (P : Fin n → Sort*),
    (∀ i, Nonempty (P i)) → Nonempty (∀ i, P i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i⟩
  | n + 1, P, h =>
      let ⟨x0⟩ := h 0
      let ⟨rest⟩ := finNonemptyPi n (fun j => P j.succ) (fun j => h j.succ)
      ⟨Fin.cases x0 rest⟩

private theorem boolFunNonemptyPi : ∀ (n : Nat) (Q : (Fin n → Bool) → Sort*),
    (∀ f, Nonempty (Q f)) → Nonempty (∀ f, Q f)
  | 0, _, hQ =>
      let ⟨q0⟩ := hQ Fin.elim0
      ⟨fun f => (funext fun i => Fin.elim0 i : f = Fin.elim0) ▸ q0⟩
  | n + 1, Q, hQ =>
      let ⟨qT⟩ := boolFunNonemptyPi n (fun g => Q (Fin.cons true g)) (fun _ => hQ _)
      let ⟨qF⟩ := boolFunNonemptyPi n (fun g => Q (Fin.cons false g)) (fun _ => hQ _)
      ⟨fun f =>
        let tail : Fin n → Bool := fun i => f i.succ
        let step : (b : Bool) → Q (Fin.cons b tail) := fun b => match b with
          | true => qT tail | false => qF tail
        (funext (Fin.cases rfl (fun _ => rfl)) : Fin.cons (f 0) tail = f) ▸ step (f 0)⟩

private theorem connAx_taut {B : ConnectiveSig} (ops : BasisOps B) (c : Fin B.numConns)
    (b : Fin (B.arity c) → Bool) :
    Tautology (ops.impChain
      (List.ofFn fun i : Fin (B.arity c) => if b i then .var i.val else ops.neg (.var i.val))
      (if B.sem c b then BasisForm.app c (fun i => .var i.val)
       else ops.neg (BasisForm.app c (fun i => .var i.val)))) := by
  intro ρ
  rw [BasisOps.eval_impChain_eq_true_iff]
  intro hprems
  have hbi : (fun i : Fin (B.arity c) => ρ i.val) = b := by
    funext i
    have hi := hprems _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    cases hbi0 : b i
    · simp only [hbi0, Bool.false_eq_true, ↓reduceIte, BasisOps.eval_neg,
        BasisForm.eval_var] at hi ⊢
      cases hrv : ρ i.val <;> simp_all
    · simp only [hbi0, ↓reduceIte, BasisForm.eval_var] at hi ⊢; exact hi
  cases hsem : B.sem c b <;> simp [hsem, BasisOps.eval_neg, BasisForm.eval_app, hbi]

/-- Converse extraction: every complete `FregeSystem B R` yields `Nonempty (KalmarKernel B R ops)`
for any `BasisOps B` (without `Classical.choice`). -/
theorem kalmarKernel_of_fregeSystem {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    Nonempty (KalmarKernel B R ops) := by
  have ⟨hmp⟩ := sys.complete [.var 0, ops.imp (.var 0) (.var 1)] (.var 1) (fun ρ h => by
    have h0 := h (.var 0) List.mem_cons_self
    have h1 := h (ops.imp (.var 0) (.var 1)) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [BasisForm.eval_var, BasisOps.eval_imp] at h0 h1
    cases h0v : ρ 0 <;> simp_all)
  have ⟨hk⟩ := sys.complete [] (ops.imp (.var 0) (ops.imp (.var 1) (.var 0))) (fun ρ _ => by
    simp only [BasisOps.eval_imp, BasisForm.eval_var]; cases ρ 0 <;> cases ρ 1 <;> rfl)
  have ⟨hs⟩ := sys.complete []
    (ops.imp (ops.imp (.var 0) (ops.imp (.var 1) (.var 2)))
      (ops.imp (ops.imp (.var 0) (.var 1)) (ops.imp (.var 0) (.var 2))))
    (fun ρ _ => by
      simp only [BasisOps.eval_imp, BasisForm.eval_var]
      cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl)
  have ⟨hc⟩ := sys.complete []
    (ops.imp (ops.imp (ops.neg (.var 0)) (ops.neg (.var 1))) (ops.imp (.var 1) (.var 0)))
    (fun ρ _ => by
      simp only [BasisOps.eval_imp, BasisOps.eval_neg, BasisForm.eval_var]
      cases ρ 0 <;> cases ρ 1 <;> rfl)
  let ConnProof := fun (c : Fin B.numConns) (b : Fin (B.arity c) → Bool) => TreeFregeProof B R
    (ops.impChain
      (List.ofFn fun i : Fin (B.arity c) => if b i then .var i.val else ops.neg (.var i.val))
      (if B.sem c b then BasisForm.app c (fun i => .var i.val)
       else ops.neg (BasisForm.app c (fun i => .var i.val))))
  have hconn1 : ∀ c b, Nonempty (ConnProof c b) :=
    fun c b => sys.complete [] _ (fun ρ _ => connAx_taut ops c b ρ)
  have ⟨hconn2⟩ := finNonemptyPi B.numConns (fun c => ∀ b, ConnProof c b)
    (fun c => boolFunNonemptyPi (B.arity c) (ConnProof c) (hconn1 c))
  exact ⟨{ mp := hmp, kAxiom := hk, sAxiom := hs, contraAxiom := hc, connAx := hconn2 }⟩

/-! ### Shared Canonical Rule Sets & Concrete Systems for Four Universal Bases -/

/-- Standard rule schema list for any basis `B` with constructive `ops : BasisOps B`:
Modus Ponens, Łukasiewicz `{K, S, Contra}` schemas, plus finite truth-table axioms. -/
def canonicalRulesOfOps (B : ConnectiveSig) (ops : BasisOps B) : List (FregeRule B) :=
  let mpRule : FregeRule B := ⟨[.var 0, ops.imp (.var 0) (.var 1)], .var 1⟩
  let kRule : FregeRule B := ⟨[], ops.imp (.var 0) (ops.imp (.var 1) (.var 0))⟩
  let sRule : FregeRule B :=
    ⟨[], ops.imp (ops.imp (.var 0) (ops.imp (.var 1) (.var 2)))
      (ops.imp (ops.imp (.var 0) (.var 1)) (ops.imp (.var 0) (.var 2)))⟩
  let contraRule : FregeRule B :=
    ⟨[], ops.imp (ops.imp (ops.neg (.var 0)) (ops.neg (.var 1))) (ops.imp (.var 1) (.var 0))⟩
  let connRules : List (FregeRule B) :=
    (List.finRange B.numConns).flatMap fun c =>
      (allBoolTuples (B.arity c)).map fun b =>
        ⟨[], ops.impChain
          (List.ofFn fun i : Fin (B.arity c) => if b i then .var i.val else ops.neg (.var i.val))
          (if B.sem c b then BasisForm.app c (fun i => .var i.val)
           else ops.neg (BasisForm.app c (fun i => .var i.val)))⟩
  [mpRule, kRule, sRule, contraRule] ++ connRules

/-- Choice-free soundness of `canonicalRulesOfOps B ops`. -/
theorem canonicalRulesOfOps_sound (B : ConnectiveSig) (ops : BasisOps B) :
    ruleSetSound (canonicalRulesOfOps B ops) := by
  intro r hr
  simp only [canonicalRulesOfOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | ⟨c, b, _, rfl⟩
  · intro ρ h; have h0 := h (.var 0) List.mem_cons_self
    have h1 := h (ops.imp (.var 0) (.var 1)) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [BasisForm.eval_var, BasisOps.eval_imp] at h0 h1
    cases h0v : ρ 0 <;> simp_all
  · intro ρ _; simp only [BasisOps.eval_imp, BasisForm.eval_var]; cases ρ 0 <;> cases ρ 1 <;> rfl
  · intro ρ _; simp only [BasisOps.eval_imp, BasisForm.eval_var]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl
  · intro ρ _; simp only [BasisOps.eval_imp, BasisOps.eval_neg, BasisForm.eval_var]
    cases ρ 0 <;> cases ρ 1 <;> rfl
  · intro ρ _; exact connAx_taut ops c b ρ

/-- Constructive `KalmarKernel` witness for `canonicalRulesOfOps B ops`. -/
def canonicalRulesOfOps_kalmarKernel (B : ConnectiveSig) (ops : BasisOps B) :
    KalmarKernel B (canonicalRulesOfOps B ops) ops where
  mp := TreeFregeDeriv.ofRule (r := ⟨[.var 0, ops.imp (.var 0) (.var 1)], .var 1⟩)
    (by simp [canonicalRulesOfOps]) BasisForm.var (fun p hp => by
      have : p.subst BasisForm.var = p := BasisForm.subst_id p
      rw [this]; exact .hyp hp)
  kAxiom := TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], ops.imp (.var 0) (ops.imp (.var 1) (.var 0))⟩)
      (by simp [canonicalRulesOfOps]) BasisForm.var (fun _ h => False.elim (List.not_mem_nil h)))
  sAxiom := TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], ops.imp (ops.imp (.var 0) (ops.imp (.var 1) (.var 2)))
        (ops.imp (ops.imp (.var 0) (.var 1)) (ops.imp (.var 0) (.var 2)))⟩)
      (by simp [canonicalRulesOfOps]) BasisForm.var (fun _ h => False.elim (List.not_mem_nil h)))
  contraAxiom := TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], ops.imp (ops.imp (ops.neg (.var 0)) (ops.neg (.var 1)))
        (ops.imp (.var 1) (.var 0))⟩)
      (by simp [canonicalRulesOfOps]) BasisForm.var (fun _ h => False.elim (List.not_mem_nil h)))
  connAx := fun c b => TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], ops.impChain
        (List.ofFn fun i : Fin (B.arity c) => if b i then .var i.val else ops.neg (.var i.val))
        (if B.sem c b then BasisForm.app c (fun i => .var i.val)
         else ops.neg (BasisForm.app c (fun i => .var i.val)))⟩)
      (by
        simp only [canonicalRulesOfOps, List.mem_append, List.mem_flatMap, List.mem_finRange,
          List.mem_map, true_and]
        exact Or.inr ⟨c, b, mem_allBoolTuples _ b, rfl⟩)
      BasisForm.var (fun _ h => False.elim (List.not_mem_nil h)))

private theorem occursIn_app0 {B : ConnectiveSig} (c : Fin B.numConns) (hc : B.arity c = 0)
    (args : Fin (B.arity c) → BasisForm B) :
    ∀ v, (BasisForm.app c args).occursIn v = true → v < 1 := by
  intro v hv
  simp only [BasisForm.occursIn, BasisForm.app, RawBasisForm.occursIn,
    RawBasisForm.occursInList_eq_any, List.any_eq_true, List.mem_ofFn] at hv
  rcases hv with ⟨_, ⟨i, rfl⟩, _⟩; exact Fin.elim0 (hc ▸ i)

private theorem occursIn_app1 {B : ConnectiveSig} (c : Fin B.numConns) (_hc : B.arity c = 1) :
    ∀ v, (BasisForm.app c (fun _ => .var 0)).occursIn v = true → v < 1 := by
  intro v hv
  simp only [BasisForm.occursIn, BasisForm.app, RawBasisForm.occursIn,
    RawBasisForm.occursInList_eq_any, List.any_eq_true, List.mem_ofFn] at hv
  rcases hv with ⟨_, ⟨_, rfl⟩, h⟩
  simp only [BasisForm.var, RawBasisForm.occursIn, decide_eq_true_eq] at h; omega

private theorem occursIn_app2 {B : ConnectiveSig} (c : Fin B.numConns) (_hc : B.arity c = 2) :
    ∀ v, (BasisForm.app c (fun i => if i.val = 0 then .var 0 else .var 1)).occursIn v = true → v < 2 := by
  intro v hv
  simp only [BasisForm.occursIn, BasisForm.app, RawBasisForm.occursIn,
    RawBasisForm.occursInList_eq_any, List.any_eq_true, List.mem_ofFn] at hv
  rcases hv with ⟨_, ⟨i, rfl⟩, h⟩
  by_cases hi : i.val = 0 <;>
    simp only [hi, ↓reduceIte, BasisForm.var, RawBasisForm.occursIn, decide_eq_true_eq] at h <;>
    omega

private abbrev argAt {n : Nat} (args : Fin n → Bool) (k : Nat) : Bool :=
  if h : k < n then args ⟨k, h⟩ else false

/-- Canonical Basis 1 (`{¬, ∧, ∨}` — De Morgan Boolean basis). -/
def deMorganBasis : ConnectiveSig where
  numConns := 3
  arity := fun i => match i.val with | 0 => 1 | _ => 2
  sem := fun c args => match c.val with
    | 0 => !(argAt args 0)
    | 1 => argAt args 0 && argAt args 1
    | _ => argAt args 0 || argAt args 1

/-- Constructive `BasisOps deMorganBasis` extracted from primitive `{¬, ∧}`. -/
def deMorganOps : BasisOps deMorganBasis :=
  let negF : BasisForm deMorganBasis := .app ⟨0, by decide⟩ (fun _ => .var 0)
  let andF : BasisForm deMorganBasis :=
    .app ⟨1, by decide⟩ (fun i => if i.val = 0 then .var 0 else .var 1)
  basisOpsOfNegAnd negF andF
    ⟨occursIn_app1 ⟨0, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩
    ⟨occursIn_app2 ⟨1, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩

/-- Finite sound complete rule set for `deMorganBasis`. -/
def deMorganRules : List (FregeRule deMorganBasis) := canonicalRulesOfOps deMorganBasis deMorganOps

/-- Verified `FregeSystem` instance for the De Morgan basis `{¬, ∧, ∨}`. -/
theorem deMorganFregeSystem : FregeSystem deMorganBasis deMorganRules :=
  ⟨functionallyComplete_of_basisOps deMorganOps,
   canonicalRulesOfOps_sound deMorganBasis deMorganOps,
   implicationallyComplete_of_kalmar (canonicalRulesOfOps_kalmarKernel deMorganBasis deMorganOps)⟩

/-- Canonical Basis 2 (`{¬, →}` — Łukasiewicz implication-negation basis). -/
def implicationNegBasis : ConnectiveSig where
  numConns := 2
  arity := fun i => match i.val with | 0 => 1 | _ => 2
  sem := fun c args => match c.val with
    | 0 => !(argAt args 0)
    | _ => !(argAt args 0) || argAt args 1

/-- Constructive `BasisOps implicationNegBasis` extracted from primitive `{¬, →}`. -/
def implicationNegOps : BasisOps implicationNegBasis :=
  let negF : BasisForm implicationNegBasis := .app ⟨0, by decide⟩ (fun _ => .var 0)
  let impF : BasisForm implicationNegBasis :=
    .app ⟨1, by decide⟩ (fun i => if i.val = 0 then .var 0 else .var 1)
  basisOpsOfImpNeg impF negF
    ⟨occursIn_app2 ⟨1, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩
    ⟨occursIn_app1 ⟨0, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩

/-- Minimal 4-rule Łukasiewicz rule set `{MP, K, S, Contra}` for `implicationNegBasis`. -/
def implicationNegRules : List (FregeRule implicationNegBasis) :=
  let neg : BasisForm implicationNegBasis → BasisForm implicationNegBasis := fun x =>
    .app ⟨0, by decide⟩ (fun _ => x)
  let imp : BasisForm implicationNegBasis → BasisForm implicationNegBasis →
      BasisForm implicationNegBasis := fun x y =>
    .app ⟨1, by decide⟩ (fun i => if i.val = 0 then x else y)
  [ ⟨[.var 0, imp (.var 0) (.var 1)], .var 1⟩,
    ⟨[], imp (.var 0) (imp (.var 1) (.var 0))⟩,
    ⟨[], imp (imp (.var 0) (imp (.var 1) (.var 2)))
      (imp (imp (.var 0) (.var 1)) (imp (.var 0) (.var 2)))⟩,
    ⟨[], imp (imp (neg (.var 0)) (neg (.var 1))) (imp (.var 1) (.var 0))⟩ ]

private theorem impNeg_neg_eq (x : BasisForm implicationNegBasis) :
    implicationNegOps.neg x = BasisForm.app ⟨0, by decide⟩ (fun _ => x) := by
  simp [implicationNegOps, basisOpsOfImpNeg, BasisOps.neg, BasisForm.subst_app]

private theorem impNeg_imp_eq (x y : BasisForm implicationNegBasis) :
    implicationNegOps.imp x y = BasisForm.app ⟨1, by decide⟩ (fun i => if i.val = 0 then x else y) := by
  dsimp only [implicationNegOps, basisOpsOfImpNeg, BasisOps.imp]
  rw [BasisForm.subst_app]; congr 1; funext i
  rcases i with ⟨_ | _ | _, hi⟩
  · rfl
  · rfl
  · exact absurd (show _ + 2 < 2 from hi) (by omega)

private def impNegPureKernel :
    PureHilbertKernel implicationNegBasis implicationNegRules implicationNegOps where
  mp := TreeFregeDeriv.ofRule (r := ⟨[.var 0, implicationNegOps.imp (.var 0) (.var 1)], .var 1⟩)
    (by simp [implicationNegRules, impNeg_imp_eq]) BasisForm.var
    (fun p hp => by rw [BasisForm.subst_id]; exact .hyp hp)
  kAxiom := TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], implicationNegOps.imp (.var 0) (implicationNegOps.imp (.var 1) (.var 0))⟩)
      (by simp [implicationNegRules, impNeg_imp_eq]) BasisForm.var (fun _ h => False.elim (List.not_mem_nil h)))
  sAxiom := TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], implicationNegOps.imp
      (implicationNegOps.imp (.var 0) (implicationNegOps.imp (.var 1) (.var 2)))
      (implicationNegOps.imp (implicationNegOps.imp (.var 0) (.var 1)) (implicationNegOps.imp (.var 0) (.var 2)))⟩)
      (by simp [implicationNegRules, impNeg_imp_eq]) BasisForm.var (fun _ h => False.elim (List.not_mem_nil h)))
  contraAxiom := TreeFregeDeriv.castConcl (BasisForm.subst_id _)
    (.ofRule (r := ⟨[], implicationNegOps.imp
      (implicationNegOps.imp (implicationNegOps.neg (.var 0)) (implicationNegOps.neg (.var 1)))
      (implicationNegOps.imp (.var 1) (.var 0))⟩)
      (by simp [implicationNegRules, impNeg_imp_eq, impNeg_neg_eq]) BasisForm.var
      (fun _ h => False.elim (List.not_mem_nil h)))

private theorem impNeg_sem0 (b : Fin (implicationNegBasis.arity ⟨0, by decide⟩) → Bool) :
    implicationNegBasis.sem ⟨0, by decide⟩ b = !(b ⟨0, by decide⟩) := rfl

private theorem impNeg_sem1 (b : Fin (implicationNegBasis.arity ⟨1, by decide⟩) → Bool) :
    implicationNegBasis.sem ⟨1, by decide⟩ b = (!(b ⟨0, by decide⟩) || b ⟨1, by decide⟩) := rfl

private def impNegConn0 (b : Fin (implicationNegBasis.arity ⟨0, by decide⟩) → Bool) :
    TreeFregeProof implicationNegBasis implicationNegRules
      (implicationNegOps.impChain
        (List.ofFn fun i : Fin (implicationNegBasis.arity ⟨0, by decide⟩) =>
          if b i then .var i.val else implicationNegOps.neg (.var i.val))
        (if implicationNegBasis.sem ⟨0, by decide⟩ b then BasisForm.app ⟨0, by decide⟩ (fun i => .var i.val)
         else implicationNegOps.neg (BasisForm.app ⟨0, by decide⟩ (fun i => .var i.val)))) := by
  have hlist : (List.ofFn fun i : Fin (implicationNegBasis.arity ⟨0, by decide⟩) =>
        if b i then BasisForm.var i.val else implicationNegOps.neg (.var i.val)) =
      [if b ⟨0, by decide⟩ then .var 0 else implicationNegOps.neg (.var 0)] := rfl
  have happ0 : BasisForm.app ⟨0, by decide⟩ (fun i => (.var i.val : BasisForm implicationNegBasis)) =
      implicationNegOps.neg (.var 0) := by rw [impNeg_neg_eq]; rfl
  refine HDeriv.toTreeGeneric impNegPureKernel Empty.elim (hlist ▸ ?_)
  rw [impNeg_sem0]; cases b ⟨0, by decide⟩ <;> simp [BasisOps.impChain] <;> rw [happ0]
  · exact HDeriv.deduct (.hyp List.mem_cons_self)
  · exact HDeriv.deduct (HDeriv.dni (.var 0) (.hyp List.mem_cons_self))

private def impNegConn1 (b : Fin (implicationNegBasis.arity ⟨1, by decide⟩) → Bool) :
    TreeFregeProof implicationNegBasis implicationNegRules
      (implicationNegOps.impChain
        (List.ofFn fun i : Fin (implicationNegBasis.arity ⟨1, by decide⟩) =>
          if b i then .var i.val else implicationNegOps.neg (.var i.val))
        (if implicationNegBasis.sem ⟨1, by decide⟩ b then BasisForm.app ⟨1, by decide⟩ (fun i => .var i.val)
         else implicationNegOps.neg (BasisForm.app ⟨1, by decide⟩ (fun i => .var i.val)))) := by
  have hlist : (List.ofFn fun i : Fin (implicationNegBasis.arity ⟨1, by decide⟩) =>
        if b i then BasisForm.var i.val else implicationNegOps.neg (.var i.val)) =
      [if b ⟨0, by decide⟩ then .var 0 else implicationNegOps.neg (.var 0),
       if b ⟨1, by decide⟩ then .var 1 else implicationNegOps.neg (.var 1)] := rfl
  have happ1 : BasisForm.app ⟨1, by decide⟩ (fun i => (.var i.val : BasisForm implicationNegBasis)) =
      implicationNegOps.imp (.var 0) (.var 1) := by
    rw [impNeg_imp_eq]; congr 1; funext i
    rcases i with ⟨_ | _ | _, hi⟩
    · rfl
    · rfl
    · exact absurd (show _ + 2 < 2 from hi) (by omega)
  refine HDeriv.toTreeGeneric impNegPureKernel Empty.elim (hlist ▸ ?_)
  rw [impNeg_sem1]
  cases b ⟨0, by decide⟩ <;> cases b ⟨1, by decide⟩ <;> simp [BasisOps.impChain] <;> rw [happ1]
  · exact HDeriv.deduct (HDeriv.deduct (HDeriv.deduct (HDeriv.exFalso (.var 0) (.var 1)
      (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · exact HDeriv.deduct (HDeriv.deduct (HDeriv.deduct (HDeriv.exFalso (.var 0) (.var 1)
      (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · have hbase : HDeriv implicationNegBasis implicationNegOps Empty [implicationNegOps.neg (.var 1), .var 0]
        (implicationNegOps.imp (implicationNegOps.imp (.var 0) (.var 1)) (.var 1)) :=
      HDeriv.deduct (.mp (.hyp List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact HDeriv.deduct (HDeriv.deduct (HDeriv.contraPos hbase (.hyp List.mem_cons_self)))
  · exact HDeriv.deduct (HDeriv.deduct (HDeriv.deduct (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Verified `FregeSystem` instance for the minimal 4-rule `{¬, →}` Łukasiewicz system. -/
theorem implicationNegFregeSystem : FregeSystem implicationNegBasis implicationNegRules := by
  have hsound : ruleSetSound implicationNegRules := by
    intro r hr
    simp only [implicationNegRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · intro ρ h; have h0 := h (.var 0) List.mem_cons_self
      have h1 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [BasisForm.eval_var, BasisForm.eval_app, implicationNegBasis, argAt] at h0 h1
      cases h0v : ρ 0 <;> simp_all
    · intro ρ _; simp [implicationNegBasis, argAt, BasisForm.eval_app]; cases ρ 0 <;> cases ρ 1 <;> simp
    · intro ρ _; simp [implicationNegBasis, argAt, BasisForm.eval_app]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> simp
    · intro ρ _; simp [implicationNegBasis, argAt, BasisForm.eval_app]; cases ρ 0 <;> cases ρ 1 <;> simp
  let impNegKalmar : KalmarKernel implicationNegBasis implicationNegRules implicationNegOps :=
    { toPureHilbertKernel := impNegPureKernel
      connAx := fun ⟨c, hc⟩ => match c, hc with
        | 0, _ => impNegConn0
        | 1, _ => impNegConn1
        | _ + 2, hc => False.elim (by exact absurd (show _ + 2 < 2 from hc) (by omega)) }
  exact ⟨functionallyComplete_of_basisOps implicationNegOps, hsound,
    implicationallyComplete_of_kalmar impNegKalmar⟩

/-- Canonical Basis 3 (`{NAND}` — single Sheffer-stroke connective basis). -/
def nandBasis : ConnectiveSig where
  numConns := 1
  arity := fun _ => 2
  sem := fun _ args => !(args 0 && args 1)

/-- Constructive `BasisOps nandBasis` built from primitive `{NAND}`. -/
def nandOps : BasisOps nandBasis :=
  let nandF : BasisForm nandBasis :=
    .app ⟨0, by decide⟩ (fun i => if i.val = 0 then .var 0 else .var 1)
  basisOpsOfNand nandF
    ⟨occursIn_app2 ⟨0, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩

/-- Finite sound complete rule set for `nandBasis`. -/
def nandRules : List (FregeRule nandBasis) := canonicalRulesOfOps nandBasis nandOps

/-- Verified `FregeSystem` instance for the single-connective `{NAND}` basis. -/
theorem nandFregeSystem : FregeSystem nandBasis nandRules :=
  ⟨functionallyComplete_of_basisOps nandOps,
   canonicalRulesOfOps_sound nandBasis nandOps,
   implicationallyComplete_of_kalmar (canonicalRulesOfOps_kalmarKernel nandBasis nandOps)⟩

private def xorAndOneArity : Fin 3 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

private def xorAndOneSem : (c : Fin 3) → (Fin (xorAndOneArity c) → Bool) → Bool
  | ⟨0, _⟩ => fun a => xor (argAt a 0) (argAt a 1)
  | ⟨1, _⟩ => fun a => argAt a 0 && argAt a 1
  | ⟨2, _⟩ => fun _ => true

/-- Canonical Basis 4 (`{⊕, ∧, ⊤}` — algebraic ANF / Zhegalkin basis). -/
def xorAndOneBasis : ConnectiveSig where
  numConns := 3
  arity := xorAndOneArity
  sem := xorAndOneSem

/-- Constructive `BasisOps xorAndOneBasis` built from primitive `{⊕, ∧, ⊤}`. -/
def xorAndOneOps : BasisOps xorAndOneBasis :=
  let xorF : BasisForm xorAndOneBasis :=
    .app ⟨0, by decide⟩ (fun i => if i.val = 0 then .var 0 else .var 1)
  let andF : BasisForm xorAndOneBasis :=
    .app ⟨1, by decide⟩ (fun i => if i.val = 0 then .var 0 else .var 1)
  let topF : BasisForm xorAndOneBasis := .app ⟨2, by decide⟩ Fin.elim0
  basisOpsOfXorAndOne xorF andF topF
    ⟨occursIn_app2 ⟨0, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩
    ⟨occursIn_app2 ⟨1, by decide⟩ rfl, fun ρ => by rw [BasisForm.eval_app]; rfl⟩
    ⟨occursIn_app0 ⟨2, by decide⟩ rfl Fin.elim0, fun _ => rfl⟩

/-- Finite sound complete rule set for `xorAndOneBasis`. -/
def xorAndOneRules : List (FregeRule xorAndOneBasis) := canonicalRulesOfOps xorAndOneBasis xorAndOneOps

/-- Verified `FregeSystem` instance for the algebraic `{⊕, ∧, ⊤}` basis. -/
theorem xorAndOneFregeSystem : FregeSystem xorAndOneBasis xorAndOneRules :=
  ⟨functionallyComplete_of_basisOps xorAndOneOps,
   canonicalRulesOfOps_sound xorAndOneBasis xorAndOneOps,
   implicationallyComplete_of_kalmar (canonicalRulesOfOps_kalmarKernel xorAndOneBasis xorAndOneOps)⟩
