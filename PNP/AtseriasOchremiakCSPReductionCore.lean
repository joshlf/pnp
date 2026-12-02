/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GalesiThapenPebbleGameCore
import PNP.SheraliAdamsCore
import PNP.MaltsevLinearCSPLowerBounds

/-!
# Atserias–Ochremiak CSP Reduction Core: Structures, Encodings, `pp`-Interpretations, & Reductions

This module establishes the universal-algebraic and proof-complexity reduction foundations of
Albert Atserias and Joanna Ochremiak (*ACM Trans. Comput. Logic* **20**(1), Article 1, pp. 1–46,
2019, `doi:10.1145/3265985`; preliminary version *LICS 2017*):

1. **Finite Relational Structures, Homomorphisms, Cores, & Constant Expansion (`Section 1`):**
   - Defines finite relational signatures (`RelSig`), finite relational structures (`RelStruct σ`),
     homomorphisms (`Hom A B`), homomorphic equivalence (`HomEquiv B B'`), CSP satisfiability
     (`CSPSat A B`), cores and core retractions (`IsCore`, `CoreRetract`), and constant expansion
     (`addConstants B`).
2. **Canonical Propositional (`cspCNF`) & Algebraic (`cspPolySys`) CSP Encodings (`Section 2`):**
   - Encodes `Hom(A, B)` over domain indicator variables `x_{v,a}` (`cspVar A B v a`) both as a
     propositional CNF (`cspCNF A B`) and as a polynomial system (`cspPolySys R A B`: totality
     `∑_a x_{v,a} - 1`, exclusivity `x_{v,a₁} · x_{v,a₂}`, and relation-forbidding monomials
     `∏_i x_{t_i, b_i}`).
   - Proves exact faithfulness (`cspCNF_sat_iff_hom`, `cspPolySys_bool_zero_iff_hom`), clause width
     and polynomial degree bounds, and constant-degree mutual `NS`/`PC` derivability between
     `cspPolySys R A B` and `(cspCNF A B).map (clausePoly R)`.
3. **Primitive-Positive Definitions, Interpretations, Powers, & Polymorphism Invariance (`Section 3`):**
   - Formalizes primitive-positive formulas (`PPFormula σ k`) with equality and relation atoms,
     pp-definability (`PPDefWitness`, `HasPPDef`), finite direct powers (`finitePower B m`),
     pp-interpretability (`PPInterpWitness`, `HasPPInterp`), and pp-constructibility
     (`HasPPConstruct`).
   - Proves reflexivity and transitivity of `HasPPInterp` (`ppInterp_refl`, `ppInterp_trans`),
     embeddings of `HasPPDef` and `finitePower` into `HasPPInterp`, and universal-algebraic
     polymorphism invariance (`polymorphism_preserves_ppFormula`, `polymorphism_preserves_ppDef`).
4. **Bounded-Degree / Bounded-Width Reductions & `NS`/`PC` Substitution Engine (`Section 4`):**
   - Formalizes degree-bounded Nullstellensatz derivability (`NSDerivesAtDeg`) and proves the
     general `NS` substitution theorem (`ns_subst_deg_le`) alongside `PCDerivesAtDeg` /
     `pc_subst_deg_le` and `pcDerives_of_nsDerives`.
   - Packages reflexive, transitive bounded-degree/width proof-complexity reductions (`PolyRed`,
     `CNFWidthRed`, `SARankRed`) and their soundness for refutation degree/width/rank transfer.
5. **Sherali–Adams Algebraic Derivation Core (`Section 5`):**
   - Proves Boolean-evaluation extensionality (`mlPoly_equiv_of_eval_eq`) and conical/two-sided
     Sherali–Adams derivation closure (`SADerivesAtDeg`, `SAZeroDerives`, `saZero_mul_left`).

## References

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans.
  Comput. Logic 20(1), Article 1, pp. 1–46, `doi:10.1145/3265985` (*LICS 2017*).
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
- Libor Barto, Andrei Krokhin, and Ross Willard (2017), *Polymorphisms, and how to use them*,
  Dagstuhl Follow-Ups 7, 1–44.
- Libor Barto, Jakub Opršal, and Michael Pinsker (2018), *The wonderland of reflections*,
  Israel J. Math. 223(1), 363–398.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasOchremiakCSPReductionCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_append intSum_map intSum_congr
   intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_comm)
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.GalesiThapenPebbleGameCore
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.AlgebraicProofCore
  (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le polyDeg_bind₁_le
   litPoly clausePoly boolAssign eval_litPoly eval_clausePoly polyDeg_litPoly_le
   polyDeg_clausePoly_le eval_boolAxiom AlgNSRefutation PCStep pcEvalStep pcLinesAux
   pcLines PCProof PCRProof)
open PNP.MaltsevLinearCSPLowerBounds
  (PCDerivesAtDeg pcDerives_of_eval_bool_zero pc_subst_deg_le)
open PNP.CSPProofComplexityCore (finTupleCons allFinTuples mem_allFinTuples)

/-! ## Section 1: Finite Relational Structures, Homomorphisms, Cores, & Constant Expansion -/

/-- A finite relational signature `σ` specifying `numRel` relation symbols and their arities. -/
structure RelSig where
  -- Number of relation symbols in the signature.
  numRel : Nat
  -- Arity of each relation symbol.
  arity : Fin numRel → Nat

/-- Maximum arity among all relation symbols in `σ` (`0` for the empty signature). -/
def RelSig.maxArity (σ : RelSig) : Nat :=
  (List.finRange σ.numRel).foldl (fun acc r => max acc (σ.arity r)) 0

private theorem foldl_max_spec {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons a rest ih =>
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 x hmem

/-- Every relation symbol `r` in `σ` has arity at most `σ.maxArity`. -/
theorem RelSig.arity_le_maxArity (σ : RelSig) (r : Fin σ.numRel) :
    σ.arity r ≤ σ.maxArity :=
  (foldl_max_spec (List.finRange σ.numRel) σ.arity 0).2 r (List.mem_finRange r)

/-- A finite relational structure over signature `σ` with nonempty domain `Fin dom`. -/
structure RelStruct (σ : RelSig) where
  -- Cardinality of the finite universe `Fin dom`.
  dom : Nat
  -- Witness that the universe is nonempty.
  dom_pos : 0 < dom
  -- Computable Boolean interpretation of each relation symbol `r`.
  rel : (r : Fin σ.numRel) → (Fin (σ.arity r) → Fin dom) → Bool

/-- Predicate that a function `h : Fin A.dom → Fin B.dom` is a homomorphism from `A` to `B`. -/
def IsHom {σ : RelSig} (A B : RelStruct σ) (h : Fin A.dom → Fin B.dom) : Prop :=
  ∀ (r : Fin σ.numRel) (t : Fin (σ.arity r) → Fin A.dom),
    A.rel r t = true → B.rel r (fun i => h (t i)) = true

/-- A homomorphism `h : Hom A B` between finite `σ`-structures `A` and `B`. -/
structure Hom {σ : RelSig} (A B : RelStruct σ) where
  -- Underlying map between finite domains.
  toFun : Fin A.dom → Fin B.dom
  -- Preservation of every relation in `σ`.
  map_rel : IsHom A B toFun

/-- Identity homomorphism on any finite `σ`-structure. -/
def Hom.id {σ : RelSig} (A : RelStruct σ) : Hom A A where
  toFun := fun x => x
  map_rel := fun _ _ ht => ht

/-- Composition `g.comp f` of homomorphisms `f : Hom A B` and `g : Hom B C`. -/
def Hom.comp {σ : RelSig} {A B C : RelStruct σ} (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_rel := fun r t ht => g.map_rel r (fun i => f.toFun (t i)) (f.map_rel r t ht)

/-- Two `σ`-structures `B` and `B'` are homomorphically equivalent when homomorphisms exist in
both directions. -/
def HomEquiv {σ : RelSig} (B B' : RelStruct σ) : Prop :=
  Nonempty (Hom B B') ∧ Nonempty (Hom B' B)

/-- Reflexivity of `HomEquiv`. -/
theorem homEquiv_refl {σ : RelSig} (B : RelStruct σ) : HomEquiv B B :=
  ⟨⟨Hom.id B⟩, ⟨Hom.id B⟩⟩

/-- Symmetry of `HomEquiv`. -/
theorem homEquiv_symm {σ : RelSig} {B B' : RelStruct σ} (h : HomEquiv B B') :
    HomEquiv B' B :=
  ⟨h.2, h.1⟩

/-- Transitivity of `HomEquiv`. -/
theorem homEquiv_trans {σ : RelSig} {B₁ B₂ B₃ : RelStruct σ}
    (h₁₂ : HomEquiv B₁ B₂) (h₂₃ : HomEquiv B₂ B₃) : HomEquiv B₁ B₃ :=
  ⟨let ⟨f⟩ := h₁₂.1; let ⟨g⟩ := h₂₃.1; ⟨g.comp f⟩,
   let ⟨f⟩ := h₂₃.2; let ⟨g⟩ := h₁₂.2; ⟨g.comp f⟩⟩

/-- Constraint satisfaction `CSPSat A B`: existence of a homomorphism `A → B`. -/
def CSPSat {σ : RelSig} (A B : RelStruct σ) : Prop :=
  Nonempty (Hom A B)

/-- Constraint unsatisfiability `CSPUnsat A B`: absence of any homomorphism `A → B`. -/
def CSPUnsat {σ : RelSig} (A B : RelStruct σ) : Prop :=
  ¬ CSPSat A B

/-- Homomorphically equivalent templates accept the exact same CSP instances. -/
theorem homEquiv_cspSat_iff {σ : RelSig} {B B' : RelStruct σ}
    (heq : HomEquiv B B') (A : RelStruct σ) : CSPSat A B ↔ CSPSat A B' := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := heq
  exact ⟨fun ⟨h⟩ => ⟨f.comp h⟩, fun ⟨h⟩ => ⟨g.comp h⟩⟩

/-- A structure `B` is a **core** when every endomorphism `B → B` is bijective. -/
def IsCore {σ : RelSig} (B : RelStruct σ) : Prop :=
  ∀ e : Hom B B, Function.Bijective e.toFun

/-- A retraction of `B` onto `C`: homomorphisms `retract : B → C` and `incl : C → B` with
`retract ∘ incl = id`. -/
structure CoreRetract {σ : RelSig} (B C : RelStruct σ) where
  -- Retraction homomorphism `B → C`.
  retract : Hom B C
  -- Inclusion homomorphism `C → B`.
  incl : Hom C B
  -- Retraction section law `retract (incl c) = c`.
  retract_incl : ∀ c : Fin C.dom, retract.toFun (incl.toFun c) = c

/-- Every core retraction induces a homomorphic equivalence. -/
theorem coreRetract_homEquiv {σ : RelSig} {B C : RelStruct σ} (R : CoreRetract B C) :
    HomEquiv B C :=
  ⟨⟨R.retract⟩, ⟨R.incl⟩⟩

/-- Signature obtained by adjoining `d` unary singleton-constant relation symbols to `σ`. -/
def addConstantsSig (σ : RelSig) (d : Nat) : RelSig where
  numRel := σ.numRel + d
  arity := fun r => if h : r.val < σ.numRel then σ.arity ⟨r.val, h⟩ else 1

/-- Constant expansion `addConstants B`: adjoins the unary singleton relation `{a}` for every
domain element `a : Fin B.dom`. -/
def addConstants {σ : RelSig} (B : RelStruct σ) : RelStruct (addConstantsSig σ B.dom) where
  dom := B.dom
  dom_pos := B.dom_pos
  rel := fun r t =>
    if h : r.val < σ.numRel then
      B.rel ⟨r.val, h⟩ (fun i => t (Fin.cast (by simp [addConstantsSig, h]) i))
    else
      decide (t (Fin.cast (by simp [addConstantsSig, h]) ⟨0, Nat.zero_lt_one⟩) =
        ⟨r.val - σ.numRel, by have hr := r.isLt; dsimp only [addConstantsSig] at hr; omega⟩)

/-! ## Section 2: Canonical Propositional (`cspCNF`) & Algebraic (`cspPolySys`) CSP Encodings -/

/-- Indicator variable index `x_{v, a}` in `Fin (A.dom * B.dom)` representing `h(v) = a`. -/
def cspVar {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom) (a : Fin B.dom) :
    Fin (A.dom * B.dom) :=
  ⟨v.val * B.dom + a.val, by
    have h1 : (v.val + 1) * B.dom ≤ A.dom * B.dom := Nat.mul_le_mul_right B.dom v.isLt
    have h2 : v.val * B.dom + a.val < (v.val + 1) * B.dom := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left a.isLt _
    exact Nat.lt_of_lt_of_le h2 h1⟩

/-- Recover the source vertex `v : Fin A.dom` from an indicator variable `u : Fin (A.dom * B.dom)`. -/
def cspVarVert {σ : RelSig} (A B : RelStruct σ) (u : Fin (A.dom * B.dom)) : Fin A.dom :=
  ⟨u.val / B.dom, Nat.div_lt_of_lt_mul (Nat.mul_comm A.dom B.dom ▸ u.isLt)⟩

/-- Recover the target value `a : Fin B.dom` from an indicator variable `u : Fin (A.dom * B.dom)`. -/
def cspVarVal {σ : RelSig} (A B : RelStruct σ) (u : Fin (A.dom * B.dom)) : Fin B.dom :=
  ⟨u.val % B.dom, Nat.mod_lt u.val B.dom_pos⟩

/-- Left inverse `cspVarVert (cspVar v a) = v`. -/
@[simp] theorem cspVarVert_cspVar {σ : RelSig} (A B : RelStruct σ)
    (v : Fin A.dom) (a : Fin B.dom) :
    cspVarVert A B (cspVar A B v a) = v := by
  apply Fin.ext
  dsimp only [cspVarVert, cspVar]
  rw [Nat.mul_comm, Nat.mul_add_div B.dom_pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]

/-- Left inverse `cspVarVal (cspVar v a) = a`. -/
@[simp] theorem cspVarVal_cspVar {σ : RelSig} (A B : RelStruct σ)
    (v : Fin A.dom) (a : Fin B.dom) :
    cspVarVal A B (cspVar A B v a) = a := by
  apply Fin.ext
  dsimp only [cspVarVal, cspVar]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]

/-- Right inverse `cspVar (cspVarVert u) (cspVarVal u) = u`. -/
@[simp] theorem cspVar_vert_val {σ : RelSig} (A B : RelStruct σ)
    (u : Fin (A.dom * B.dom)) :
    cspVar A B (cspVarVert A B u) (cspVarVal A B u) = u := by
  apply Fin.ext
  dsimp only [cspVar, cspVarVert, cspVarVal]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod u.val B.dom

/-- Injectivity of `cspVar A B`. -/
theorem cspVar_inj {σ : RelSig} {A B : RelStruct σ}
    {v₁ v₂ : Fin A.dom} {a₁ a₂ : Fin B.dom}
    (h : cspVar A B v₁ a₁ = cspVar A B v₂ a₂) : v₁ = v₂ ∧ a₁ = a₂ :=
  ⟨by simpa using congrArg (cspVarVert A B) h,
   by simpa using congrArg (cspVarVal A B) h⟩

/-- Domain totality clause `⋁_{a ∈ B} x_{v, a}` for vertex `v : Fin A.dom`. -/
def domainClause {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom) :
    Clause (A.dom * B.dom) :=
  (List.finRange B.dom).map fun a => ⟨cspVar A B v a, true⟩

/-- Domain uniqueness (at-most-one) clause `¬x_{v, a₁} ∨ ¬x_{v, a₂}`. -/
def uniqClause {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom) (a₁ a₂ : Fin B.dom) :
    Clause (A.dom * B.dom) :=
  [⟨cspVar A B v a₁, false⟩, ⟨cspVar A B v a₂, false⟩]

/-- Relation-forbidding clause `⋁_i ¬x_{t_i, b_i}` ruling out tuple `b ∉ R^B` on `t ∈ R^A`. -/
def relForbidClause {σ : RelSig} (A B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin (σ.arity r) → Fin A.dom) (b : Fin (σ.arity r) → Fin B.dom) :
    Clause (A.dom * B.dom) :=
  (List.finRange (σ.arity r)).map fun i => ⟨cspVar A B (t i) (b i), false⟩

/-- All domain uniqueness clauses for vertex `v` over pairs `a₁ < a₂`. -/
def vertexUniqClauses {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom) :
    CNF (A.dom * B.dom) :=
  (List.finRange B.dom).flatMap fun a₁ =>
    (List.finRange B.dom).filterMap fun a₂ =>
      if a₁.val < a₂.val then some (uniqClause A B v a₁ a₂) else none

/-- All relation-forbidding clauses for symbol `r : Fin σ.numRel`. -/
def relForbidClauses {σ : RelSig} (A B : RelStruct σ) (r : Fin σ.numRel) :
    CNF (A.dom * B.dom) :=
  ((allFinTuples (σ.arity r) A.dom).filter fun t => A.rel r t).flatMap fun t =>
    ((allFinTuples (σ.arity r) B.dom).filter fun b => !(B.rel r b)).map fun b =>
      relForbidClause A B r t b

/-- Canonical CNF encoding `cspCNF A B` of `Hom(A, B)`: domain totality, domain uniqueness,
and relation-forbidding clauses. -/
def cspCNF {σ : RelSig} (A B : RelStruct σ) : CNF (A.dom * B.dom) :=
  ((List.finRange A.dom).map (domainClause A B)) ++
  ((List.finRange A.dom).flatMap (vertexUniqClauses A B)) ++
  ((List.finRange σ.numRel).flatMap (relForbidClauses A B))

/-- Membership of `domainClause A B v` in `cspCNF A B`. -/
theorem domainClause_mem_cspCNF {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom) :
    domainClause A B v ∈ cspCNF A B :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Membership of `uniqClause A B v a₁ a₂` in `cspCNF A B` for `a₁ < a₂`. -/
theorem uniqClause_mem_cspCNF {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom)
    {a₁ a₂ : Fin B.dom} (hlt : a₁.val < a₂.val) :
    uniqClause A B v a₁ a₂ ∈ cspCNF A B := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
  refine List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁, ?_⟩
  exact List.mem_filterMap.mpr ⟨a₂, List.mem_finRange a₂, by simp [hlt]⟩

/-- Membership of `relForbidClause A B r t b` in `cspCNF A B` when `A.rel r t = true` and
`B.rel r b = false`. -/
theorem relForbidClause_mem_cspCNF {σ : RelSig} (A B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin (σ.arity r) → Fin A.dom) (b : Fin (σ.arity r) → Fin B.dom)
    (hA : A.rel r t = true) (hB : B.rel r b = false) :
    relForbidClause A B r t b ∈ cspCNF A B := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩)
  refine List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨mem_allFinTuples t, hA⟩, ?_⟩
  exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_allFinTuples b, by simp [hB]⟩, rfl⟩

/-- Boolean indicator assignment induced by a function `h : Fin A.dom → Fin B.dom`. -/
def homToAssign {σ : RelSig} (A B : RelStruct σ) (h : Fin A.dom → Fin B.dom) :
    Assignment (A.dom * B.dom) :=
  fun u => decide (h (cspVarVert A B u) = cspVarVal A B u)

/-- Exact evaluation characterization of `cspCNF A B`: an assignment `α` satisfies `cspCNF A B`
iff `α` is the indicator vector of a homomorphism `h : Hom A B`. -/
theorem cspCNF_eval_iff_hom {σ : RelSig} (A B : RelStruct σ) (α : Assignment (A.dom * B.dom)) :
    (cspCNF A B).eval α = true ↔ ∃ h : Hom A B, α = homToAssign A B h.toFun := by
  constructor
  · intro hev
    have hall : ∀ c ∈ cspCNF A B, c.eval α = true := (CNF.eval_eq_true_iff _ _).mp hev
    have htot : ∀ v : Fin A.dom, ∃ a : Fin B.dom, α (cspVar A B v a) = true := by
      intro v
      have hc := hall _ (domainClause_mem_cspCNF A B v)
      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp hc
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨a, by simpa [Lit.eval] using hlev⟩
    have huniq : ∀ v a₁ a₂, α (cspVar A B v a₁) = true → α (cspVar A B v a₂) = true → a₁ = a₂ := by
      intro v a₁ a₂ h1 h2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
      · have hc := hall _ (uniqClause_mem_cspCNF A B v hlt)
        simp [uniqClause, Clause.eval, Lit.eval, h1, h2] at hc
      · have hc := hall _ (uniqClause_mem_cspCNF A B v hgt)
        simp [uniqClause, Clause.eval, Lit.eval, h1, h2] at hc
    choose f hf using htot
    have hmap : IsHom A B f := by
      intro r t hAt
      cases hBt : B.rel r (fun i => f (t i)) with
      | true => rfl
      | false =>
          exfalso
          have hc := hall _ (relForbidClause_mem_cspCNF A B r t (fun i => f (t i)) hAt hBt)
          obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp hc
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
          have hfi := hf (t i)
          simp [Lit.eval, hfi] at hlev
    refine ⟨⟨f, hmap⟩, ?_⟩
    funext u
    dsimp only [homToAssign]
    have hu : cspVar A B (cspVarVert A B u) (cspVarVal A B u) = u := cspVar_vert_val A B u
    cases hα : α u with
    | true =>
        rw [← hu] at hα
        have heq := huniq (cspVarVert A B u) (f (cspVarVert A B u)) (cspVarVal A B u)
          (hf _) hα
        simp [heq]
    | false =>
        by_cases heq : f (cspVarVert A B u) = cspVarVal A B u
        · have htrue := hf (cspVarVert A B u)
          rw [heq, hu, hα] at htrue
          cases htrue
        · simp [heq]
  · rintro ⟨h, rfl⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    dsimp only [cspCNF] at hc
    rcases List.mem_append.mp hc with h12 | hrel
    · rcases List.mem_append.mp h12 with hdom | huniq
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
        rw [Clause.eval_eq_true_iff]
        exact ⟨⟨cspVar A B v (h.toFun v), true⟩,
          List.mem_map.mpr ⟨h.toFun v, List.mem_finRange _, rfl⟩,
          by simp [Lit.eval, homToAssign]⟩
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq
        obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
        obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
        split_ifs at ha₂ with hlt
        injection ha₂ with hceq; subst hceq
        rw [Clause.eval_eq_true_iff]
        by_cases heq : h.toFun v = a₁
        · refine ⟨⟨cspVar A B v a₂, false⟩, by simp [uniqClause], ?_⟩
          have hne : h.toFun v ≠ a₂ :=
            fun h2 => Nat.ne_of_lt hlt (congrArg Fin.val (heq.symm.trans h2))
          simp [Lit.eval, homToAssign, hne]
        · refine ⟨⟨cspVar A B v a₁, false⟩, by simp [uniqClause], ?_⟩
          simp [Lit.eval, homToAssign, heq]
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
      obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbt
      have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
      have hBb : B.rel r b = false := by
        have h1 := (List.mem_filter.mp hb).2
        cases h2 : B.rel r b <;> simp [h2] at h1 ⊢
      have hBt : B.rel r (fun i => h.toFun (t i)) = true := h.map_rel r t hAt
      have hne_fun : (fun i => h.toFun (t i)) ≠ b := fun heq => by rw [heq, hBb] at hBt; cases hBt
      have hex : ∃ i : Fin (σ.arity r), h.toFun (t i) ≠ b i := by
        by_contra hall; push Not at hall; exact hne_fun (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Clause.eval_eq_true_iff]
      exact ⟨⟨cspVar A B (t i) (b i), false⟩,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        by simp [Lit.eval, homToAssign, hi]⟩

/-- Exact satisfiability faithfulness of `cspCNF A B`. -/
theorem cspCNF_sat_iff_hom {σ : RelSig} (A B : RelStruct σ) :
    (∃ α : Assignment (A.dom * B.dom), (cspCNF A B).eval α = true) ↔ CSPSat A B := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨h, _⟩ := (cspCNF_eval_iff_hom A B α).mp hα
    exact ⟨h⟩
  · rintro ⟨h⟩
    exact ⟨homToAssign A B h.toFun, (cspCNF_eval_iff_hom A B _).mpr ⟨h, rfl⟩⟩

/-- Exact unsatisfiability faithfulness of `cspCNF A B`. -/
theorem cspCNF_unsat_iff_not_hom {σ : RelSig} (A B : RelStruct σ) :
    (cspCNF A B).Unsatisfiable ↔ CSPUnsat A B := by
  constructor
  · rintro hunsat ⟨h⟩
    have hsat := (cspCNF_eval_iff_hom A B (homToAssign A B h.toFun)).mpr ⟨h, rfl⟩
    rw [hunsat _] at hsat; cases hsat
  · intro hnot α
    cases h : (cspCNF A B).eval α with
    | false => rfl
    | true =>
        obtain ⟨hmap, _⟩ := (cspCNF_eval_iff_hom A B α).mp h
        exact False.elim (hnot ⟨hmap⟩)

/-- Every clause of `cspCNF A B` has length at most `max (max B.dom 2) σ.maxArity`. -/
theorem cspCNF_clause_length_le {σ : RelSig} (A B : RelStruct σ) :
    ∀ c ∈ cspCNF A B, c.length ≤ max (max B.dom 2) σ.maxArity := by
  intro c hc
  dsimp only [cspCNF] at hc
  rcases List.mem_append.mp hc with h12 | hrel
  · rcases List.mem_append.mp h12 with hdom | huniq
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
      dsimp only [domainClause]; rw [List.length_map, List.length_finRange]; omega
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq
      obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
      obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
      split_ifs at ha₂ with hlt
      injection ha₂ with hceq; subst hceq; dsimp only [uniqClause]; simp
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
    obtain ⟨t, _, hbt⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbt
    dsimp only [relForbidClause]
    rw [List.length_map, List.length_finRange]
    exact Nat.le_trans (σ.arity_le_maxArity r) (Nat.le_max_right _ _)

/-- Uniform clause-width upper bound for `cspCNF A B`. -/
theorem cspCNF_width_le {σ : RelSig} (A B : RelStruct σ) :
    cnfWidth (cspCNF A B) ≤ max (max B.dom 2) σ.maxArity :=
  cnfWidth_le_of_all fun c hc =>
    Nat.le_trans (length_dedupLits_le c) (cspCNF_clause_length_le A B c hc)

/-- Domain totality polynomial `(∑_{a ∈ B} X_{v, a}) - 1` of degree `≤ 1`. -/
noncomputable def domainPoly (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) : MvPolynomial (Fin (A.dom * B.dom)) R :=
  (∑ a : Fin B.dom, MvPolynomial.X (cspVar A B v a)) - 1

/-- Domain exclusivity polynomial `X_{v, a₁} * X_{v, a₂}` of degree `≤ 2`. -/
noncomputable def exclPoly (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) (a₁ a₂ : Fin B.dom) :
    MvPolynomial (Fin (A.dom * B.dom)) R :=
  MvPolynomial.X (cspVar A B v a₁) * MvPolynomial.X (cspVar A B v a₂)

/-- Relation-forbidding monomial `∏_{i} X_{t_i, b_i}` of degree `≤ σ.arity r`. -/
noncomputable def relForbidPoly (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin (σ.arity r) → Fin A.dom) (b : Fin (σ.arity r) → Fin B.dom) :
    MvPolynomial (Fin (A.dom * B.dom)) R :=
  ∏ i : Fin (σ.arity r), MvPolynomial.X (cspVar A B (t i) (b i))

/-- All domain exclusivity polynomials for vertex `v` over distinct pairs `a₁ ≠ a₂`. -/
noncomputable def vertexExclPolys (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) : List (MvPolynomial (Fin (A.dom * B.dom)) R) :=
  (List.finRange B.dom).flatMap fun a₁ =>
    (List.finRange B.dom).filterMap fun a₂ =>
      if a₁ ≠ a₂ then some (exclPoly R A B v a₁ a₂) else none

/-- All relation-forbidding monomials for symbol `r`. -/
noncomputable def relForbidPolys (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (r : Fin σ.numRel) : List (MvPolynomial (Fin (A.dom * B.dom)) R) :=
  ((allFinTuples (σ.arity r) A.dom).filter fun t => A.rel r t).flatMap fun t =>
    ((allFinTuples (σ.arity r) B.dom).filter fun b => !(B.rel r b)).map fun b =>
      relForbidPoly R A B r t b

/-- Canonical polynomial-system encoding `cspPolySys R A B` of `Hom(A, B)` over `R`. -/
noncomputable def cspPolySys (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) : List (MvPolynomial (Fin (A.dom * B.dom)) R) :=
  ((List.finRange A.dom).map (domainPoly R A B)) ++
  ((List.finRange A.dom).flatMap (vertexExclPolys R A B)) ++
  ((List.finRange σ.numRel).flatMap (relForbidPolys R A B))

/-- Membership of `domainPoly R A B v` in `cspPolySys R A B`. -/
theorem domainPoly_mem_cspPolySys (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) :
    domainPoly R A B v ∈ cspPolySys R A B :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Membership of `exclPoly R A B v a₁ a₂` in `cspPolySys R A B` for `a₁ ≠ a₂`. -/
theorem exclPoly_mem_cspPolySys (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) {a₁ a₂ : Fin B.dom} (hne : a₁ ≠ a₂) :
    exclPoly R A B v a₁ a₂ ∈ cspPolySys R A B := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
  refine List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁, ?_⟩
  exact List.mem_filterMap.mpr ⟨a₂, List.mem_finRange a₂, by simp [hne]⟩

/-- Membership of `relForbidPoly R A B r t b` in `cspPolySys R A B`. -/
theorem relForbidPoly_mem_cspPolySys (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin (σ.arity r) → Fin A.dom) (b : Fin (σ.arity r) → Fin B.dom)
    (hA : A.rel r t = true) (hB : B.rel r b = false) :
    relForbidPoly R A B r t b ∈ cspPolySys R A B := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩)
  refine List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨mem_allFinTuples t, hA⟩, ?_⟩
  exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_allFinTuples b, by simp [hB]⟩, rfl⟩

/-- Degree bound for `domainPoly R A B v`. -/
theorem polyDeg_domainPoly_le (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) :
    polyDeg (domainPoly R A B v) ≤ 1 := by
  dsimp only [domainPoly, polyDeg]
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (polyDeg_sum_le Finset.univ _) ?_
    exact Finset.sup_le fun a _ => polyDeg_X_le (R := R) _
  · change polyDeg (-1 : MvPolynomial (Fin (A.dom * B.dom)) R) ≤ 1
    rw [polyDeg_neg]; simp [polyDeg]

/-- Degree bound for `exclPoly R A B v a₁ a₂`. -/
theorem polyDeg_exclPoly_le (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (v : Fin A.dom) (a₁ a₂ : Fin B.dom) :
    polyDeg (exclPoly R A B v a₁ a₂) ≤ 2 := by
  dsimp only [exclPoly, polyDeg]
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.X (cspVar A B v a₁) : MvPolynomial _ R)
    (MvPolynomial.X (cspVar A B v a₂))
  have h2 := polyDeg_X_le (R := R) (cspVar A B v a₁)
  have h3 := polyDeg_X_le (R := R) (cspVar A B v a₂)
  dsimp only [polyDeg] at h2 h3; omega

/-- Degree bound for a finite product of polynomials. -/
theorem polyDeg_prod_le {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polyDeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, polyDeg (f i) := by
  induction s using Finset.induction with
  | empty => simp [polyDeg]
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hmul := MvPolynomial.totalDegree_mul (f a) (∏ i ∈ t, f i)
      dsimp only [polyDeg] at ih ⊢; omega

/-- Degree bound for `relForbidPoly R A B r t b`. -/
theorem polyDeg_relForbidPoly_le (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin (σ.arity r) → Fin A.dom) (b : Fin (σ.arity r) → Fin B.dom) :
    polyDeg (relForbidPoly R A B r t b) ≤ σ.arity r := by
  dsimp only [relForbidPoly]
  calc polyDeg (∏ i : Fin (σ.arity r), MvPolynomial.X (cspVar A B (t i) (b i)))
      ≤ ∑ i : Fin (σ.arity r),
          polyDeg (MvPolynomial.X (cspVar A B (t i) (b i)) : MvPolynomial _ R) :=
        polyDeg_prod_le Finset.univ _
    _ ≤ ∑ _i : Fin (σ.arity r), 1 := Finset.sum_le_sum fun i _ => polyDeg_X_le (R := R) _
    _ = σ.arity r := by simp

/-- Every polynomial in `cspPolySys R A B` has degree at most `max 2 σ.maxArity`. -/
theorem cspPolySys_deg_le (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) :
    ∀ f ∈ cspPolySys R A B, polyDeg f ≤ max 2 σ.maxArity := by
  intro f hf
  dsimp only [cspPolySys] at hf
  rcases List.mem_append.mp hf with h12 | hrel
  · rcases List.mem_append.mp h12 with hdom | hexcl
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
      exact Nat.le_trans (polyDeg_domainPoly_le R A B v) (by omega)
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hexcl
      obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
      obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
      split_ifs at ha₂ with hne
      injection ha₂ with hfeq; subst hfeq
      exact Nat.le_trans (polyDeg_exclPoly_le R A B v a₁ a₂) (Nat.le_max_left _ _)
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
    obtain ⟨t, _, hbt⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbt
    exact Nat.le_trans (polyDeg_relForbidPoly_le R A B r t b)
      (Nat.le_trans (σ.arity_le_maxArity r) (Nat.le_max_right _ _))

/-- Over any nontrivial commutative ring `R`, a Boolean vector `boolAssign R α` vanishes on
`cspPolySys R A B` iff `α` is the indicator vector of some homomorphism `h : Hom A B`. -/
theorem cspPolySys_bool_zero_iff_hom (R : Type) [CommRing R] [Nontrivial R] {σ : RelSig}
    (A B : RelStruct σ) (α : Assignment (A.dom * B.dom)) :
    (∀ f ∈ cspPolySys R A B, MvPolynomial.eval (boolAssign R α) f = 0) ↔
      ∃ h : Hom A B, α = homToAssign A B h.toFun := by
  constructor
  · intro hzero
    rw [← cspCNF_eval_iff_hom]
    rw [CNF.eval_eq_true_iff]
    intro c hc
    dsimp only [cspCNF] at hc
    rcases List.mem_append.mp hc with h12 | hrel
    · rcases List.mem_append.mp h12 with hdom | huniq
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
        have hsum := hzero _ (domainPoly_mem_cspPolySys R A B v)
        dsimp only [domainPoly] at hsum
        rw [map_sub, map_sum, map_one] at hsum
        by_contra hfalse
        have hall0 : ∀ a : Fin B.dom, α (cspVar A B v a) = false := by
          intro a
          cases hα : α (cspVar A B v a) with
          | false => rfl
          | true =>
              exfalso; apply hfalse
              rw [Clause.eval_eq_true_iff]
              exact ⟨⟨cspVar A B v a, true⟩, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩,
                by simp [Lit.eval, hα]⟩
        have hzero_sum : (∑ a : Fin B.dom, MvPolynomial.eval (boolAssign R α)
            (MvPolynomial.X (cspVar A B v a))) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [boolAssign, hall0 a]
        rw [hzero_sum, zero_sub, neg_eq_zero] at hsum
        exact one_ne_zero hsum
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq
        obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
        obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
        split_ifs at ha₂ with hlt
        injection ha₂ with hceq; subst hceq
        have hne : a₁ ≠ a₂ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
        have hex := hzero _ (exclPoly_mem_cspPolySys R A B v hne)
        dsimp only [exclPoly] at hex
        rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X] at hex
        cases h1 : α (cspVar A B v a₁) <;> cases h2 : α (cspVar A B v a₂)
        · simp [uniqClause, Clause.eval, Lit.eval, h1]
        · simp [uniqClause, Clause.eval, Lit.eval, h1]
        · simp [uniqClause, Clause.eval, Lit.eval, h2]
        · simp [boolAssign, h1, h2] at hex
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
      obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbt
      have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
      have hBb : B.rel r b = false := by
        have h1 := (List.mem_filter.mp hb).2
        cases h2 : B.rel r b <;> simp [h2] at h1 ⊢
      have hfp := hzero _ (relForbidPoly_mem_cspPolySys R A B r t b hAt hBb)
      dsimp only [relForbidPoly] at hfp
      rw [map_prod] at hfp
      by_contra hfalse
      have hall1 : ∀ i : Fin (σ.arity r), α (cspVar A B (t i) (b i)) = true := by
        intro i
        cases hα : α (cspVar A B (t i) (b i)) with
        | true => rfl
        | false =>
            exfalso; apply hfalse
            rw [Clause.eval_eq_true_iff]
            exact ⟨⟨cspVar A B (t i) (b i), false⟩,
              List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
              by simp [Lit.eval, hα]⟩
      have hprod1 : (∏ i : Fin (σ.arity r),
          MvPolynomial.eval (boolAssign R α) (MvPolynomial.X (cspVar A B (t i) (b i)))) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [boolAssign, hall1 i]
      rw [hprod1] at hfp
      exact one_ne_zero hfp
  · rintro ⟨h, rfl⟩ f hf
    dsimp only [cspPolySys] at hf
    rcases List.mem_append.mp hf with h12 | hrel
    · rcases List.mem_append.mp h12 with hdom | hexcl
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
        dsimp only [domainPoly]
        rw [map_sub, map_sum, map_one, Finset.sum_eq_single (h.toFun v)]
        · simp [boolAssign, homToAssign]
        · intro a _ hne
          simp [boolAssign, homToAssign, Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hexcl
        obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
        obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
        split_ifs at ha₂ with hne
        injection ha₂ with hfeq; subst hfeq
        dsimp only [exclPoly]
        rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
        by_cases h1 : h.toFun v = a₁
        · have h2 : h.toFun v ≠ a₂ := fun heq => hne (h1.symm.trans heq)
          simp [boolAssign, homToAssign, h2]
        · simp [boolAssign, homToAssign, h1]
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
      obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbt
      have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
      have hBb : B.rel r b = false := by
        have h1 := (List.mem_filter.mp hb).2
        cases h2 : B.rel r b <;> simp [h2] at h1 ⊢
      have hBt : B.rel r (fun i => h.toFun (t i)) = true := h.map_rel r t hAt
      have hex : ∃ i : Fin (σ.arity r), h.toFun (t i) ≠ b i := by
        by_contra hall; push Not at hall
        have heq : (fun i => h.toFun (t i)) = b := funext hall
        rw [heq, hBb] at hBt; cases hBt
      obtain ⟨i, hi⟩ := hex
      dsimp only [relForbidPoly]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [boolAssign, homToAssign, hi])

/-- Exact algebraic unsatisfiability faithfulness of `cspPolySys R A B` over Boolean points. -/
theorem cspPolySys_unsat_iff_not_hom (R : Type) [CommRing R] [Nontrivial R] {σ : RelSig}
    (A B : RelStruct σ) :
    (∀ α : Assignment (A.dom * B.dom),
      ¬ ∀ f ∈ cspPolySys R A B, MvPolynomial.eval (boolAssign R α) f = 0) ↔ CSPUnsat A B := by
  constructor
  · rintro hno ⟨h⟩
    exact hno (homToAssign A B h.toFun)
      ((cspPolySys_bool_zero_iff_hom R A B _).mpr ⟨h, rfl⟩)
  · intro hnot α hall
    obtain ⟨h, _⟩ := (cspPolySys_bool_zero_iff_hom R A B α).mp hall
    exact hnot ⟨h⟩

/-! ## Section 3: Universal-Algebraic Reductions (`PPFormula`, `PPDef`, `PPInterp`) & Polymorphisms -/

/-- An atomic conjunct inside a primitive-positive formula with `k` free and `e` existential
variables over signature `σ`. -/
inductive PPAtom (σ : RelSig) (k e : Nat) where
  -- Equality atom `u = v`.
  | eq (u v : Fin (k + e))
  -- Relational atom `R_r(args_0, ..., args_{arity r - 1})`.
  | rel (r : Fin σ.numRel) (args : Fin (σ.arity r) → Fin (k + e))

/-- A primitive-positive formula `∃ y_0 ... y_{numExist - 1}, ⋀ atoms` with `k` free variables
over relational signature `σ`. -/
structure PPFormula (σ : RelSig) (k : Nat) where
  -- Number of existentially quantified variables.
  numExist : Nat
  -- List of atomic conjuncts (equalities and relation applications).
  atoms : List (PPAtom σ k numExist)

/-- Concatenate a free-variable valuation `x : Fin k → α` and an existential valuation
`y : Fin e → α` into a combined valuation `Fin (k + e) → α`. -/
def ppJoin {k e : Nat} {α : Type} (x : Fin k → α) (y : Fin e → α) : Fin (k + e) → α :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else y ⟨i.val - k, by omega⟩

/-- Left evaluation of `ppJoin`. -/
@[simp] theorem ppJoin_left {k e : Nat} {α : Type} (x : Fin k → α) (y : Fin e → α)
    (i : Fin k) : ppJoin x y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k e)⟩ = x i := by
  dsimp only [ppJoin]
  simp [i.isLt]

/-- Right evaluation of `ppJoin`. -/
@[simp] theorem ppJoin_right {k e : Nat} {α : Type} (x : Fin k → α) (y : Fin e → α)
    (j : Fin e) : ppJoin x y ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = y j := by
  dsimp only [ppJoin]
  have hnot : ¬ (k + j.val < k) := by omega
  simp [hnot]

/-- Boolean evaluation of a single `PPAtom` in `B` under valuation `v : Fin (k + e) → Fin B.dom`. -/
def PPAtom.eval {σ : RelSig} {k e : Nat} (B : RelStruct σ)
    (v : Fin (k + e) → Fin B.dom) : PPAtom σ k e → Bool
  | .eq u w => decide (v u = v w)
  | .rel r args => B.rel r (fun i => v (args i))

/-- Semantics of a primitive-positive formula `φ : PPFormula σ k` over structure `B`. -/
def PPFormula.eval {σ : RelSig} {k : Nat} (B : RelStruct σ) (φ : PPFormula σ k)
    (x : Fin k → Fin B.dom) : Prop :=
  ∃ y : Fin φ.numExist → Fin B.dom, ∀ a ∈ φ.atoms, a.eval B (ppJoin x y) = true

/-- Computable decision procedure for `PPFormula.eval B φ x` over finite `B`. -/
def PPFormula.evalBool {σ : RelSig} {k : Nat} (B : RelStruct σ) (φ : PPFormula σ k)
    (x : Fin k → Fin B.dom) : Bool :=
  (allFinTuples φ.numExist B.dom).any fun y => φ.atoms.all fun a => a.eval B (ppJoin x y)

/-- Exact correctness of `PPFormula.evalBool`. -/
theorem PPFormula.evalBool_eq_true_iff {σ : RelSig} {k : Nat} (B : RelStruct σ)
    (φ : PPFormula σ k) (x : Fin k → Fin B.dom) :
    φ.evalBool B x = true ↔ φ.eval B x := by
  dsimp only [PPFormula.evalBool, PPFormula.eval]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, _, hy⟩
    exact ⟨y, List.all_eq_true.mp hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, mem_allFinTuples y, List.all_eq_true.mpr hy⟩

/-- Explicit witness that `B'` is **primitive-positive definable** (`pp`-definable) in `B`
over the same domain (`B'.dom = B.dom`). -/
structure PPDefWitness {σ σ' : RelSig} (B : RelStruct σ) (B' : RelStruct σ') where
  -- Shared domain cardinality.
  domEq : B'.dom = B.dom
  -- Defining `PPFormula` over `B` for each relation symbol `r'` of `B'`.
  defs : (r' : Fin σ'.numRel) → PPFormula σ (σ'.arity r')
  -- Semantic equivalence between each relation of `B'` and its `PPFormula` over `B`.
  spec : ∀ (r' : Fin σ'.numRel) (x : Fin (σ'.arity r') → Fin B'.dom),
    B'.rel r' x = true ↔ (defs r').eval B (fun i => Fin.cast domEq (x i))

/-- Proposition `HasPPDef B B'` stating that `B'` is pp-definable in `B`. -/
def HasPPDef {σ σ' : RelSig} (B : RelStruct σ) (B' : RelStruct σ') : Prop :=
  Nonempty (PPDefWitness B B')

/-- Encode an `m`-tuple `t : Fin m → Fin d` in base `d` into `Fin (d ^ m)`. -/
def encodeTuple {d : Nat} (hd : 0 < d) : {m : Nat} → (Fin m → Fin d) → Fin (d ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, t =>
      let head := t ⟨0, Nat.zero_lt_succ m⟩
      let tail := encodeTuple hd (fun j : Fin m => t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      ⟨head.val * d ^ m + tail.val, by
        rw [Nat.pow_succ']
        have h1 : (head.val + 1) * d ^ m ≤ d * d ^ m := Nat.mul_le_mul_right _ head.isLt
        have h2 : head.val * d ^ m + tail.val < (head.val + 1) * d ^ m := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left tail.isLt _
        exact Nat.lt_of_lt_of_le h2 h1⟩

/-- Decode an index `u : Fin (d ^ m)` back into its base-`d` tuple `Fin m → Fin d`. -/
def decodeTuple {d : Nat} (hd : 0 < d) : {m : Nat} → Fin (d ^ m) → (Fin m → Fin d)
  | 0, _ => Fin.elim0
  | m + 1, u =>
      have hpow : 0 < d ^ m := Nat.pow_pos hd
      let head : Fin d := ⟨u.val / d ^ m,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ']; exact u.isLt)⟩
      let tail : Fin (d ^ m) := ⟨u.val % d ^ m, Nat.mod_lt u.val hpow⟩
      finTupleCons head (decodeTuple hd tail)

/-- Left inverse `decodeTuple (encodeTuple t) = t`. -/
theorem decodeTuple_encodeTuple {d : Nat} (hd : 0 < d) :
    ∀ {m : Nat} (t : Fin m → Fin d), decodeTuple hd (encodeTuple hd t) = t
  | 0, t => funext fun i => Fin.elim0 i
  | m + 1, t => by
      funext i
      dsimp only [decodeTuple, encodeTuple, finTupleCons]
      have hpow : 0 < d ^ m := Nat.pow_pos hd
      split_ifs with hi
      · apply Fin.ext
        have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
        subst hi0
        simp only [Nat.mul_comm _ (d ^ m), Nat.mul_add_div hpow,
          Nat.div_eq_of_lt (encodeTuple hd _).isLt, Nat.add_zero]
      · have hmod :
            (⟨((t ⟨0, Nat.zero_lt_succ m⟩).val * d ^ m +
                (encodeTuple hd fun j : Fin m => t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val) %
              d ^ m, Nat.mod_lt _ hpow⟩ : Fin (d ^ m)) =
            encodeTuple hd (fun j : Fin m => t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
          apply Fin.ext
          dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (encodeTuple hd _).isLt]
        rw [hmod, decodeTuple_encodeTuple hd]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Right inverse `encodeTuple (decodeTuple u) = u`. -/
theorem encodeTuple_decodeTuple {d : Nat} (hd : 0 < d) :
    ∀ {m : Nat} (u : Fin (d ^ m)), encodeTuple hd (decodeTuple hd u) = u
  | 0, u => by
      apply Fin.ext; dsimp only [encodeTuple]
      have hu := u.isLt; simp only [Nat.pow_zero] at hu; omega
  | m + 1, u => by
      apply Fin.ext
      dsimp only [encodeTuple, decodeTuple, finTupleCons]
      simp only [↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [encodeTuple_decodeTuple hd]
      dsimp only
      rw [Nat.mul_comm]
      exact Nat.div_add_mod u.val (d ^ m)

/-- The `m`-th finite direct power `finitePower B m` of `B` on universe `Fin (B.dom ^ m)`,
interpreting each relation `r` coordinatewise across all `m` coordinates. -/
def finitePower {σ : RelSig} (B : RelStruct σ) (m : Nat) : RelStruct σ where
  dom := B.dom ^ m
  dom_pos := Nat.pow_pos B.dom_pos
  rel := fun r t =>
    (List.finRange m).all fun j => B.rel r (fun i => decodeTuple B.dom_pos (t i) j)

/-- Flatten a matrix of tuples `t : Fin k → Fin m → α` into a single tuple `Fin (k * m) → α`. -/
def flattenBlock {k m : Nat} {α : Type} (t : Fin k → Fin m → α) : Fin (k * m) → α :=
  fun u =>
    if hm : 0 < m then
      t ⟨u.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm k m ▸ u.isLt)⟩
        ⟨u.val % m, Nat.mod_lt u.val hm⟩
    else
      False.elim (by
        have hm0 : m = 0 := by omega
        have hu : u.val < k * 0 := Nat.lt_of_lt_of_eq u.isLt (by rw [hm0])
        simp at hu)

/-- Evaluation of `flattenBlock` at block index `i` and coordinate `j`. -/
theorem flattenBlock_at {k m : Nat} {α : Type} (hm : 0 < m)
    (t : Fin k → Fin m → α) (i : Fin k) (j : Fin m) :
    flattenBlock t ⟨i.val * m + j.val, by
      have h1 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.isLt
      have h2 : i.val * m + j.val < (i.val + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      exact Nat.lt_of_lt_of_le h2 h1⟩ = t i j := by
  dsimp only [flattenBlock]
  simp only [hm, ↓reduceDIte]
  congr 1
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext; dsimp only
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- Explicit witness that `B'` is **primitive-positive interpretable** (`pp`-interpretable) in `B`
of dimension `dim ≥ 1` (Atserias–Ochremiak 2019, Section 2): a pp-definable subset `D ⊆ B^dim`,
a surjective coordinate map `proj : D → B'` with explicit right inverse `sec : B' → D`, and
pp-definitions of equality and every pulled-back relation of `B'`. -/
structure PPInterpWitness {σ σ' : RelSig} (B : RelStruct σ) (B' : RelStruct σ') where
  -- Interpretation dimension `m ≥ 1`.
  dim : Nat
  -- Positivity of the interpretation dimension.
  dim_pos : 0 < dim
  -- Partial coordinate surjection from `B^dim` onto `B'`.
  proj : (Fin dim → Fin B.dom) → Option (Fin B'.dom)
  -- Explicit right inverse (section) choosing a representative tuple in `D` for each `b' ∈ B'`.
  sec : Fin B'.dom → (Fin dim → Fin B.dom)
  -- Section property `proj (sec b') = some b'`.
  proj_sec : ∀ b' : Fin B'.dom, proj (sec b') = some b'
  -- `PPFormula` defining the domain `D = {t | proj t ≠ none} ⊆ B^dim`.
  domFormula : PPFormula σ dim
  -- Exact correctness of `domFormula`.
  dom_spec : ∀ t : Fin dim → Fin B.dom, domFormula.eval B t ↔ (proj t).isSome = true
  -- `PPFormula` defining the kernel equivalence `proj t₁ = proj t₂` on `D × D`.
  eqFormula : PPFormula σ (2 * dim)
  -- Exact correctness of `eqFormula`.
  eq_spec : ∀ t : Fin 2 → Fin dim → Fin B.dom,
    eqFormula.eval B (flattenBlock t) ↔
      ∃ b' : Fin B'.dom, proj (t ⟨0, by decide⟩) = some b' ∧ proj (t ⟨1, by decide⟩) = some b'
  -- `PPFormula` defining the preimage of each relation `r'` of `B'` inside `D^{arity r'}`.
  relFormula : (r' : Fin σ'.numRel) → PPFormula σ (σ'.arity r' * dim)
  -- Exact correctness of `relFormula`.
  rel_spec : ∀ (r' : Fin σ'.numRel) (t : Fin (σ'.arity r') → Fin dim → Fin B.dom),
    (relFormula r').eval B (flattenBlock t) ↔
      ∃ b' : Fin (σ'.arity r') → Fin B'.dom,
        (∀ i, proj (t i) = some (b' i)) ∧ B'.rel r' b' = true

/-- Proposition `HasPPInterp B B'` stating that `B'` is pp-interpretable in `B`. -/
def HasPPInterp {σ σ' : RelSig} (B : RelStruct σ) (B' : RelStruct σ') : Prop :=
  Nonempty (PPInterpWitness B B')

/-- Primitive-positive constructibility `HasPPConstruct B B'`: `B'` is homomorphically equivalent
to a structure `C` that is pp-interpretable in `B` (Atserias–Ochremiak 2019; Barto–Opršal–Pinsker
2018). -/
def HasPPConstruct {σ σ' : RelSig} (B : RelStruct σ) (B' : RelStruct σ') : Prop :=
  ∃ C : RelStruct σ', HasPPInterp B C ∧ HomEquiv C B'

/-- Re-index the variables of a `PPAtom` along a free-variable map `f : Fin k₁ → Fin k₂` while
preserving existential variables. -/
def PPAtom.reindex {σ : RelSig} {k₁ k₂ e : Nat} (f : Fin k₁ → Fin k₂) :
    PPAtom σ k₁ e → PPAtom σ k₂ e
  | .eq u v => .eq (mapIdx u) (mapIdx v)
  | .rel r args => .rel r (fun i => mapIdx (args i))
where
  mapIdx (i : Fin (k₁ + e)) : Fin (k₂ + e) :=
    if h : i.val < k₁ then
      ⟨(f ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (f ⟨i.val, h⟩).isLt (Nat.le_add_right k₂ e)⟩
    else
      ⟨k₂ + (i.val - k₁), by omega⟩

private theorem ppAtom_reindex_eval {σ : RelSig} {k₁ k₂ e : Nat}
    (B : RelStruct σ) (f : Fin k₁ → Fin k₂) (x : Fin k₂ → Fin B.dom) (y : Fin e → Fin B.dom)
    (a : PPAtom σ k₁ e) :
    (a.reindex f).eval B (ppJoin x y) = a.eval B (ppJoin (fun i => x (f i)) y) := by
  have hmap : ∀ i : Fin (k₁ + e),
      ppJoin x y (PPAtom.reindex.mapIdx f i) = ppJoin (fun j => x (f j)) y i := by
    intro i
    dsimp only [PPAtom.reindex.mapIdx, ppJoin]
    by_cases h1 : i.val < k₁
    · simp only [h1, ↓reduceDIte, (f ⟨i.val, h1⟩).isLt]
    · have h2 : ¬ (k₂ + (i.val - k₁) < k₂) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
  cases a with
  | eq u v => simp [PPAtom.reindex, PPAtom.eval, hmap]
  | rel r args => simp [PPAtom.reindex, PPAtom.eval, hmap]

/-- Re-index free variables of a `PPFormula` along `f : Fin k₁ → Fin k₂`. -/
def PPFormula.reindex {σ : RelSig} {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂)
    (φ : PPFormula σ k₁) : PPFormula σ k₂ where
  numExist := φ.numExist
  atoms := φ.atoms.map (PPAtom.reindex f)

/-- Semantic evaluation of `PPFormula.reindex`. -/
theorem PPFormula.eval_reindex {σ : RelSig} {k₁ k₂ : Nat} (B : RelStruct σ)
    (f : Fin k₁ → Fin k₂) (φ : PPFormula σ k₁) (x : Fin k₂ → Fin B.dom) :
    (φ.reindex f).eval B x ↔ φ.eval B (fun i => x (f i)) := by
  dsimp only [PPFormula.eval, PPFormula.reindex]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, fun a ha => ?_⟩
    rw [← ppAtom_reindex_eval B f x y a]
    exact hy _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · rintro ⟨y, hy⟩
    refine ⟨y, fun a ha => ?_⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    rw [ppAtom_reindex_eval]
    exact hy a₀ ha₀

/-- Embed a `PPAtom σ k e₁` into `PPAtom σ k e₂` by shifting existential variables by `off`. -/
def PPAtom.shiftExist {σ : RelSig} {k e₁ e₂ : Nat} (off : Nat) (h : off + e₁ ≤ e₂) :
    PPAtom σ k e₁ → PPAtom σ k e₂
  | .eq u v => .eq (mapIdx u) (mapIdx v)
  | .rel r args => .rel r (fun i => mapIdx (args i))
where
  mapIdx (i : Fin (k + e₁)) : Fin (k + e₂) :=
    if hi : i.val < k then ⟨i.val, by omega⟩ else ⟨k + off + (i.val - k), by omega⟩

private theorem ppAtom_shiftExist_eval {σ : RelSig} {k e₁ e₂ : Nat}
    (B : RelStruct σ) (off : Nat) (h : off + e₁ ≤ e₂)
    (x : Fin k → Fin B.dom) (y : Fin e₂ → Fin B.dom) (a : PPAtom σ k e₁) :
    (a.shiftExist off h).eval B (ppJoin x y) =
      a.eval B (ppJoin x (fun j : Fin e₁ => y ⟨off + j.val, by omega⟩)) := by
  have hmap : ∀ i : Fin (k + e₁),
      ppJoin x y (PPAtom.shiftExist.mapIdx off h i) =
        ppJoin x (fun j : Fin e₁ => y ⟨off + j.val, by omega⟩) i := by
    intro i
    dsimp only [PPAtom.shiftExist.mapIdx, ppJoin]
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
    · have h2 : ¬ (k + off + (i.val - k) < k) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  cases a with
  | eq u v => simp [PPAtom.shiftExist, PPAtom.eval, hmap]
  | rel r args => simp [PPAtom.shiftExist, PPAtom.eval, hmap]

/-- Conjunction `PPFormula.conj φ₁ φ₂` of two `k`-ary primitive-positive formulas, keeping their
existential variables disjoint. -/
def PPFormula.conj {σ : RelSig} {k : Nat} (φ₁ φ₂ : PPFormula σ k) : PPFormula σ k where
  numExist := φ₁.numExist + φ₂.numExist
  atoms :=
    (φ₁.atoms.map (PPAtom.shiftExist 0 (by omega))) ++
    (φ₂.atoms.map (PPAtom.shiftExist φ₁.numExist (by omega)))

/-- Semantic evaluation of `PPFormula.conj`. -/
theorem PPFormula.eval_conj {σ : RelSig} {k : Nat} (B : RelStruct σ)
    (φ₁ φ₂ : PPFormula σ k) (x : Fin k → Fin B.dom) :
    (φ₁.conj φ₂).eval B x ↔ φ₁.eval B x ∧ φ₂.eval B x := by
  dsimp only [PPFormula.eval, PPFormula.conj]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨⟨fun j => y ⟨j.val, by omega⟩, fun a ha => ?_⟩,
            ⟨fun j => y ⟨φ₁.numExist + j.val, by omega⟩, fun a ha => ?_⟩⟩
    · have h1 := hy _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      rw [ppAtom_shiftExist_eval] at h1
      simpa using h1
    · have h2 := hy _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      rw [ppAtom_shiftExist_eval] at h2
      exact h2
  · rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    refine ⟨ppJoin y₁ y₂, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp h1
      rw [ppAtom_shiftExist_eval]
      have hsub : (fun j : Fin φ₁.numExist => ppJoin y₁ y₂ ⟨0 + j.val, by omega⟩) = y₁ := by
        funext j; simp [ppJoin_left]
      rw [hsub]; exact hy₁ a₀ ha₀
    · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp h2
      rw [ppAtom_shiftExist_eval]
      have hsub : (fun j : Fin φ₂.numExist => ppJoin y₁ y₂ ⟨φ₁.numExist + j.val, by omega⟩) = y₂ := by
        funext j; exact ppJoin_right y₁ y₂ j
      rw [hsub]; exact hy₂ a₀ ha₀

/-- Existentially quantify the last `e` free variables of a `(k + e)`-ary `PPFormula`. -/
def PPFormula.existsLast {σ : RelSig} {k e : Nat} (φ : PPFormula σ (k + e)) : PPFormula σ k where
  numExist := e + φ.numExist
  atoms := φ.atoms.map (castAtom)
where
  castIdx (i : Fin ((k + e) + φ.numExist)) : Fin (k + (e + φ.numExist)) :=
    Fin.cast (Nat.add_assoc k e φ.numExist) i
  castAtom : PPAtom σ (k + e) φ.numExist → PPAtom σ k (e + φ.numExist)
    | .eq u v => .eq (castIdx u) (castIdx v)
    | .rel r args => .rel r (fun i => castIdx (args i))

/-- Semantic evaluation of `PPFormula.existsLast`. -/
theorem PPFormula.eval_existsLast {σ : RelSig} {k e : Nat} (B : RelStruct σ)
    (φ : PPFormula σ (k + e)) (x : Fin k → Fin B.dom) :
    φ.existsLast.eval B x ↔ ∃ z : Fin e → Fin B.dom, φ.eval B (ppJoin x z) := by
  have hcast : ∀ (z : Fin e → Fin B.dom) (y : Fin φ.numExist → Fin B.dom)
      (i : Fin ((k + e) + φ.numExist)),
      ppJoin x (ppJoin z y) (PPFormula.existsLast.castIdx φ i) = ppJoin (ppJoin x z) y i := by
    intro z y i
    dsimp only [PPFormula.existsLast.castIdx, ppJoin]
    by_cases h1 : i.val < k
    · have h2 : i.val < k + e := by omega
      simp only [Fin.val_cast, h1, h2, ↓reduceDIte]
    · by_cases h2 : i.val < k + e
      · have h3 : i.val - k < e := by omega
        simp only [Fin.val_cast, h1, h2, h3, ↓reduceDIte]
      · have h3 : ¬ (i.val - k < e) := by omega
        simp only [Fin.val_cast, h1, h2, h3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  have hcast_atom : ∀ (z : Fin e → Fin B.dom) (y : Fin φ.numExist → Fin B.dom)
      (a : PPAtom σ (k + e) φ.numExist),
      (PPFormula.existsLast.castAtom φ a).eval B (ppJoin x (ppJoin z y)) =
        a.eval B (ppJoin (ppJoin x z) y) := by
    intro z y a
    cases a with
    | eq u v => simp [PPFormula.existsLast.castAtom, PPAtom.eval, hcast]
    | rel r args => simp [PPFormula.existsLast.castAtom, PPAtom.eval, hcast]
  dsimp only [PPFormula.eval, PPFormula.existsLast]
  constructor
  · rintro ⟨w, hw⟩
    let z : Fin e → Fin B.dom := fun j => w ⟨j.val, by omega⟩
    let y : Fin φ.numExist → Fin B.dom := fun j => w ⟨e + j.val, by omega⟩
    have hw_eq : w = ppJoin z y := by
      funext i; dsimp only [ppJoin, z, y]
      by_cases hi : i.val < e
      · simp only [hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
    refine ⟨z, y, fun a ha => ?_⟩
    rw [← hcast_atom z y a, ← hw_eq]
    exact hw _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · rintro ⟨z, y, hy⟩
    refine ⟨ppJoin z y, fun a ha => ?_⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    rw [hcast_atom z y a₀]
    exact hy a₀ ha₀

/-- Finite conjunction of a list of `k`-ary `PPFormula`s. -/
def PPFormula.conjList {σ : RelSig} {k : Nat} : List (PPFormula σ k) → PPFormula σ k
  | [] => ⟨0, []⟩
  | φ :: rest => φ.conj (PPFormula.conjList rest)

/-- Semantic evaluation of `PPFormula.conjList`. -/
theorem PPFormula.eval_conjList {σ : RelSig} {k : Nat} (B : RelStruct σ) :
    ∀ (φs : List (PPFormula σ k)) (x : Fin k → Fin B.dom),
      (PPFormula.conjList φs).eval B x ↔ ∀ φ ∈ φs, φ.eval B x
  | [], x => by
      constructor
      · intro _ _ h; exact nomatch h
      · intro _; exact ⟨Fin.elim0, fun _ h => nomatch h⟩
  | φ :: rest, x => by
      dsimp only [PPFormula.conjList]
      rw [PPFormula.eval_conj, PPFormula.eval_conjList]
      constructor
      · rintro ⟨h1, h2⟩ ψ hψ
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact h1
        · exact h2 ψ hmem
      · intro hall
        exact ⟨hall φ List.mem_cons_self, fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ)⟩

/-- Every `PPDefWitness B B'` canonically lifts to a dimension-`1` `PPInterpWitness B B'`. -/
def ppDef_to_ppInterp {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') : PPInterpWitness B B' where
  dim := 1
  dim_pos := Nat.zero_lt_one
  proj := fun t => some (Fin.cast D.domEq.symm (t ⟨0, Nat.zero_lt_one⟩))
  sec := fun b' _ => Fin.cast D.domEq b'
  proj_sec := fun b' => by simp
  domFormula := ⟨0, []⟩
  dom_spec := fun _ => ⟨fun _ => rfl, fun _ => ⟨Fin.elim0, fun _ h => nomatch h⟩⟩
  eqFormula := ⟨0, [.eq ⟨0, by decide⟩ ⟨1, by decide⟩]⟩
  eq_spec := fun t => by
    have hf0 : flattenBlock t ⟨0, by decide⟩ = t ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := by
      simpa using flattenBlock_at Nat.zero_lt_one t ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    have hf1 : flattenBlock t ⟨1, by decide⟩ = t ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := by
      simpa using flattenBlock_at Nat.zero_lt_one t ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩
    constructor
    · rintro ⟨y, hy⟩
      have h0 := hy _ List.mem_cons_self
      dsimp only [PPAtom.eval, ppJoin] at h0
      simp only [show (0 : Nat) < 2 * 1 by decide, show (1 : Nat) < 2 * 1 by decide, ↓reduceDIte,
        decide_eq_true_eq] at h0
      rw [hf0, hf1] at h0
      refine ⟨Fin.cast D.domEq.symm (t ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩), rfl, ?_⟩
      congr 1; apply Fin.ext; simpa using congrArg Fin.val h0.symm
    · rintro ⟨b', h0, h1⟩
      refine ⟨Fin.elim0, fun a ha => ?_⟩
      obtain rfl := List.mem_singleton.mp ha
      injection h0 with h0'
      injection h1 with h1'
      have heq : t ⟨0, by decide⟩ ⟨0, Nat.zero_lt_one⟩ = t ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have e0 := congrArg Fin.val h0'
        have e1 := congrArg Fin.val h1'
        simpa using e0.trans e1.symm
      dsimp only [PPAtom.eval, ppJoin]
      simp only [show (0 : Nat) < 2 * 1 by decide, show (1 : Nat) < 2 * 1 by decide, ↓reduceDIte,
        decide_eq_true_eq]
      rw [hf0, hf1, heq]
  relFormula := fun r' =>
    (D.defs r').reindex (fun i => ⟨i.val, by simp [Nat.mul_one]⟩)
  rel_spec := fun r' t => by
    rw [PPFormula.eval_reindex]
    have hflat : (fun i : Fin (σ'.arity r') =>
        flattenBlock t ⟨i.val, by simp [Nat.mul_one]⟩) =
        fun i => Fin.cast D.domEq (Fin.cast D.domEq.symm (t i ⟨0, Nat.zero_lt_one⟩)) := by
      funext i
      have h1 := flattenBlock_at (Nat.zero_lt_one) t i ⟨0, Nat.zero_lt_one⟩
      simpa using h1
    rw [hflat, ← D.spec r']
    constructor
    · intro hrel
      exact ⟨fun i => Fin.cast D.domEq.symm (t i ⟨0, Nat.zero_lt_one⟩), fun _ => rfl, hrel⟩
    · rintro ⟨b', hb', hrel⟩
      have hbeq : b' = fun i => Fin.cast D.domEq.symm (t i ⟨0, Nat.zero_lt_one⟩) := by
        funext i; have hi := hb' i; injection hi with h'; exact h'.symm
      rwa [← hbeq]

/-- Reflexivity of `PPInterpWitness`: every `σ`-structure pp-interprets itself in dimension `1`. -/
def ppInterp_refl {σ : RelSig} (B : RelStruct σ) : PPInterpWitness B B :=
  ppDef_to_ppInterp
    { domEq := rfl
      defs := fun r => ⟨0, [.rel r (fun i => ⟨i.val, by omega⟩)]⟩
      spec := fun r x => by
        constructor
        · intro hx
          refine ⟨Fin.elim0, fun a ha => ?_⟩
          obtain rfl := List.mem_singleton.mp ha
          simpa [PPAtom.eval, ppJoin] using hx
        · rintro ⟨y, hy⟩
          have h0 := hy _ List.mem_cons_self
          simpa [PPAtom.eval, ppJoin] using h0 }

/-- Every finite direct power `finitePower B m` (`0 < m`) is pp-interpretable in `B` of
dimension `m`. -/
def finitePower_ppInterp {σ : RelSig} (B : RelStruct σ) (m : Nat) (hm : 0 < m) :
    PPInterpWitness B (finitePower B m) where
  dim := m
  dim_pos := hm
  proj := fun t => some (encodeTuple B.dom_pos t)
  sec := fun u => decodeTuple B.dom_pos u
  proj_sec := fun u => by congr 1; exact encodeTuple_decodeTuple B.dom_pos u
  domFormula := ⟨0, []⟩
  dom_spec := fun _ => ⟨fun _ => rfl, fun _ => ⟨Fin.elim0, fun _ h => nomatch h⟩⟩
  eqFormula := ⟨0, (List.finRange m).map fun j =>
    .eq ⟨0 * m + j.val, by omega⟩ ⟨1 * m + j.val, by omega⟩⟩
  eq_spec := fun t => by
    constructor
    · rintro ⟨y, hy⟩
      have heq : t ⟨0, by decide⟩ = t ⟨1, by decide⟩ := by
        funext j
        have hj := hy _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        dsimp only [PPAtom.eval, ppJoin] at hj
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul,
          show j.val < 2 * m by omega, show m + j.val < 2 * m by omega, ↓reduceDIte,
          decide_eq_true_eq] at hj
        have h0 := flattenBlock_at hm t ⟨0, by decide⟩ j
        have h1 := flattenBlock_at hm t ⟨1, by decide⟩ j
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
        rw [h0, h1] at hj
        exact hj
      exact ⟨encodeTuple B.dom_pos (t ⟨0, by decide⟩), rfl, by rw [heq]⟩
    · rintro ⟨b', h0, h1⟩
      injection h0 with h0'; injection h1 with h1'
      have heq : t ⟨0, by decide⟩ = t ⟨1, by decide⟩ := by
        have h := h0'.trans h1'.symm
        simpa [decodeTuple_encodeTuple] using congrArg (decodeTuple B.dom_pos) h
      refine ⟨Fin.elim0, fun a ha => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      dsimp only [PPAtom.eval, ppJoin]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul,
        show j.val < 2 * m by omega, show m + j.val < 2 * m by omega, ↓reduceDIte,
        decide_eq_true_eq]
      have ha0 := flattenBlock_at hm t ⟨0, by decide⟩ j
      have ha1 := flattenBlock_at hm t ⟨1, by decide⟩ j
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at ha0 ha1
      rw [ha0, ha1, heq]
  relFormula := fun r =>
    ⟨0, (List.finRange m).map fun j =>
      .rel r (fun i => ⟨i.val * m + j.val, by
        have h1 : (i.val + 1) * m ≤ σ.arity r * m := Nat.mul_le_mul_right m i.isLt
        have h2 : i.val * m + j.val < (i.val + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        omega⟩)⟩
  rel_spec := fun r t => by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun i => encodeTuple B.dom_pos (t i), fun _ => rfl, ?_⟩
      dsimp only [finitePower]
      rw [List.all_eq_true]
      intro j _
      have hj := hy _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      dsimp only [PPAtom.eval] at hj
      have harg : (fun i : Fin (σ.arity r) =>
          decodeTuple B.dom_pos (encodeTuple B.dom_pos (t i)) j) =
          (fun i => ppJoin (flattenBlock t) y ⟨i.val * m + j.val, by
            have h1 : (i.val + 1) * m ≤ σ.arity r * m := Nat.mul_le_mul_right m i.isLt
            have h2 : i.val * m + j.val < (i.val + 1) * m := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            omega⟩) := by
        funext i
        rw [decodeTuple_encodeTuple]
        have hlt : i.val * m + j.val < σ.arity r * m := by
          have h1 : (i.val + 1) * m ≤ σ.arity r * m := Nat.mul_le_mul_right m i.isLt
          have h2 : i.val * m + j.val < (i.val + 1) * m := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          exact Nat.lt_of_lt_of_le h2 h1
        have hjp := ppJoin_left (flattenBlock t) y ⟨i.val * m + j.val, hlt⟩
        rw [flattenBlock_at hm t i j] at hjp
        exact hjp.symm
      rw [harg]; exact hj
    · rintro ⟨b', hb', hrel⟩
      have hbeq : ∀ i, b' i = encodeTuple B.dom_pos (t i) := fun i => by
        have hi := hb' i; injection hi with h'; exact h'.symm
      dsimp only [finitePower] at hrel
      rw [List.all_eq_true] at hrel
      refine ⟨Fin.elim0, fun a ha => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      dsimp only [PPAtom.eval]
      have hj := hrel j (List.mem_finRange j)
      have harg : (fun i : Fin (σ.arity r) =>
          ppJoin (flattenBlock t) (Fin.elim0 : Fin 0 → Fin B.dom) ⟨i.val * m + j.val, by
            have h1 : (i.val + 1) * m ≤ σ.arity r * m := Nat.mul_le_mul_right m i.isLt
            have h2 : i.val * m + j.val < (i.val + 1) * m := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            omega⟩) =
          fun i => decodeTuple B.dom_pos (b' i) j := by
        funext i
        have hlt : i.val * m + j.val < σ.arity r * m := by
          have h1 : (i.val + 1) * m ≤ σ.arity r * m := Nat.mul_le_mul_right m i.isLt
          have h2 : i.val * m + j.val < (i.val + 1) * m := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          exact Nat.lt_of_lt_of_le h2 h1
        have hjp := ppJoin_left (flattenBlock t) (Fin.elim0 : Fin 0 → Fin B.dom)
          ⟨i.val * m + j.val, hlt⟩
        rw [flattenBlock_at hm t i j] at hjp
        rw [hjp, hbeq i, decodeTuple_encodeTuple]
      rw [harg]; exact hj

/-- Pull back a `PPFormula σ₂ k` along an interpretation `I₁ : PPInterpWitness B₁ B₂` into a
`PPFormula σ₁ (k * I₁.dim)` over `B₁` representing `{t ∈ D^k | φ(proj ∘ t)}`. -/
def pullBackPPFormula {σ₁ σ₂ : RelSig} {B₁ : RelStruct σ₁} {B₂ : RelStruct σ₂}
    (I₁ : PPInterpWitness B₁ B₂) {k : Nat} (φ : PPFormula σ₂ k) :
    PPFormula σ₁ (k * I₁.dim) :=
  let totalV := k + φ.numExist
  let domClauses : List (PPFormula σ₁ (totalV * I₁.dim)) :=
    (List.finRange totalV).map fun u =>
      I₁.domFormula.reindex fun j => ⟨u.val * I₁.dim + j.val, by
        have h1 : (u.val + 1) * I₁.dim ≤ totalV * I₁.dim := Nat.mul_le_mul_right _ u.isLt
        have h2 : u.val * I₁.dim + j.val < (u.val + 1) * I₁.dim := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        exact Nat.lt_of_lt_of_le h2 h1⟩
  let atomClauses : List (PPFormula σ₁ (totalV * I₁.dim)) :=
    φ.atoms.map fun a =>
      match a with
      | .eq u v =>
          I₁.eqFormula.reindex fun idx =>
            let blk : Fin 2 := ⟨idx.val / I₁.dim,
              Nat.div_lt_of_lt_mul (Nat.mul_comm 2 I₁.dim ▸ idx.isLt)⟩
            let j : Fin I₁.dim := ⟨idx.val % I₁.dim, Nat.mod_lt idx.val I₁.dim_pos⟩
            let target : Fin totalV := if blk.val = 0 then u else v
            ⟨target.val * I₁.dim + j.val, by
              have h1 : (target.val + 1) * I₁.dim ≤ totalV * I₁.dim :=
                Nat.mul_le_mul_right _ target.isLt
              have h2 : target.val * I₁.dim + j.val < (target.val + 1) * I₁.dim := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
              exact Nat.lt_of_lt_of_le h2 h1⟩
      | .rel r args =>
          (I₁.relFormula r).reindex fun idx =>
            let i : Fin (σ₂.arity r) := ⟨idx.val / I₁.dim,
              Nat.div_lt_of_lt_mul (Nat.mul_comm (σ₂.arity r) I₁.dim ▸ idx.isLt)⟩
            let j : Fin I₁.dim := ⟨idx.val % I₁.dim, Nat.mod_lt idx.val I₁.dim_pos⟩
            let target : Fin totalV := args i
            ⟨target.val * I₁.dim + j.val, by
              have h1 : (target.val + 1) * I₁.dim ≤ totalV * I₁.dim :=
                Nat.mul_le_mul_right _ target.isLt
              have h2 : target.val * I₁.dim + j.val < (target.val + 1) * I₁.dim := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
              exact Nat.lt_of_lt_of_le h2 h1⟩
  let body : PPFormula σ₁ (k * I₁.dim + φ.numExist * I₁.dim) :=
    (PPFormula.conjList (domClauses ++ atomClauses)).reindex
      (fun idx => Fin.cast (Nat.add_mul k φ.numExist I₁.dim) idx)
  body.existsLast

/-- Exact semantics of `pullBackPPFormula`: `t : Fin k → Fin I₁.dim → Fin B₁.dom` satisfies
`pullBackPPFormula I₁ φ` in `B₁` iff every `t i` lies in `D = dom(I₁.proj)` and the projected
tuple `b₂` satisfies `φ` in `B₂`. -/
theorem pullBackPPFormula_eval {σ₁ σ₂ : RelSig} {B₁ : RelStruct σ₁} {B₂ : RelStruct σ₂}
    (I₁ : PPInterpWitness B₁ B₂) {k : Nat} (φ : PPFormula σ₂ k)
    (t : Fin k → Fin I₁.dim → Fin B₁.dom) :
    (pullBackPPFormula I₁ φ).eval B₁ (flattenBlock t) ↔
      ∃ b₂ : Fin k → Fin B₂.dom, (∀ i, I₁.proj (t i) = some (b₂ i)) ∧ φ.eval B₂ b₂ := by
  dsimp only [pullBackPPFormula]
  rw [PPFormula.eval_existsLast]
  constructor
  · rintro ⟨z, hz⟩
    rw [PPFormula.eval_reindex, PPFormula.eval_conjList] at hz
    let blockAll : Fin (k + φ.numExist) → Fin I₁.dim → Fin B₁.dom :=
      fun u j => ppJoin (flattenBlock t) z
        ⟨u.val * I₁.dim + j.val, by
          have h1 : (u.val + 1) * I₁.dim ≤ (k + φ.numExist) * I₁.dim :=
            Nat.mul_le_mul_right _ u.isLt
          have h2 : u.val * I₁.dim + j.val < (u.val + 1) * I₁.dim := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          have h3 := Nat.lt_of_lt_of_le h2 h1
          rw [Nat.add_mul] at h3; exact h3⟩
    have hdom_all : ∀ u : Fin (k + φ.numExist), (I₁.proj (blockAll u)).isSome = true := by
      intro u
      have hu := hz _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))
      rw [PPFormula.eval_reindex] at hu
      exact (I₁.dom_spec (blockAll u)).mp hu
    have hproj_ex : ∀ u : Fin (k + φ.numExist), ∃ val : Fin B₂.dom, I₁.proj (blockAll u) = some val := by
      intro u
      cases hp : I₁.proj (blockAll u) with
      | none => have h := hdom_all u; rw [hp] at h; cases h
      | some val => exact ⟨val, rfl⟩
    choose val hval using hproj_ex
    have hleft : ∀ (i : Fin k), blockAll ⟨i.val, by omega⟩ = t i := by
      intro i; funext j
      dsimp only [blockAll]
      have hlt : i.val * I₁.dim + j.val < k * I₁.dim := by
        have h1 : (i.val + 1) * I₁.dim ≤ k * I₁.dim := Nat.mul_le_mul_right _ i.isLt
        have h2 : i.val * I₁.dim + j.val < (i.val + 1) * I₁.dim := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        exact Nat.lt_of_lt_of_le h2 h1
      have hjoin := ppJoin_left (flattenBlock t) z ⟨i.val * I₁.dim + j.val, hlt⟩
      simpa [flattenBlock_at I₁.dim_pos t i j] using hjoin
    refine ⟨fun i => val ⟨i.val, by omega⟩, fun i => by rw [← hleft i]; exact hval _,
      ⟨fun j => val ⟨k + j.val, by omega⟩, fun a ha => ?_⟩⟩
    have hatom := hz _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    have hval_join : ∀ u : Fin (k + φ.numExist),
        ppJoin (fun i : Fin k => val ⟨i.val, by omega⟩)
               (fun j : Fin φ.numExist => val ⟨k + j.val, by omega⟩) u = val u := by
      intro u; dsimp only [ppJoin]
      split_ifs with hu
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    cases a with
    | eq u v =>
        dsimp only at hatom
        rw [PPFormula.eval_reindex] at hatom
        let pairBlk : Fin 2 → Fin I₁.dim → Fin B₁.dom :=
          fun idx => if idx.val = 0 then blockAll u else blockAll v
        have hflat_eq : I₁.eqFormula.eval B₁ (flattenBlock pairBlk) := by
          convert hatom using 1
          funext idx
          dsimp only [flattenBlock, pairBlk, blockAll]
          simp only [I₁.dim_pos, ↓reduceDIte]
          split_ifs <;> rfl
        rw [I₁.eq_spec] at hflat_eq
        obtain ⟨b', hb0, hb1⟩ := hflat_eq
        have heq0 : val u = b' := by
          have h0 : I₁.proj (blockAll u) = some b' := by simpa [pairBlk] using hb0
          have h1 := (hval u).symm.trans h0; injection h1
        have heq1 : val v = b' := by
          have h0 : I₁.proj (blockAll v) = some b' := by simpa [pairBlk] using hb1
          have h1 := (hval v).symm.trans h0; injection h1
        simp [PPAtom.eval, hval_join, heq0, heq1]
    | rel r args =>
        dsimp only at hatom
        rw [PPFormula.eval_reindex] at hatom
        let relBlk : Fin (σ₂.arity r) → Fin I₁.dim → Fin B₁.dom :=
          fun i => blockAll (args i)
        have hflat_rel : (I₁.relFormula r).eval B₁ (flattenBlock relBlk) := by
          convert hatom using 1
          funext idx
          dsimp only [flattenBlock, relBlk, blockAll]
          simp only [I₁.dim_pos, ↓reduceDIte]
          rfl
        rw [I₁.rel_spec] at hflat_rel
        obtain ⟨b', hb', hrel⟩ := hflat_rel
        have hbeq : ∀ i, b' i = val (args i) := fun i => by
          have h1 := (hb' i).symm.trans (hval (args i)); injection h1
        simp only [PPAtom.eval, hval_join]
        have hfun : (fun i => val (args i)) = b' := funext fun i => (hbeq i).symm
        rw [hfun]; exact hrel
  · rintro ⟨b₂, hb₂, ⟨y₂, hy₂⟩⟩
    let zBlk : Fin φ.numExist → Fin I₁.dim → Fin B₁.dom := fun j => I₁.sec (y₂ j)
    refine ⟨flattenBlock zBlk, ?_⟩
    rw [PPFormula.eval_reindex, PPFormula.eval_conjList]
    let blockAll : Fin (k + φ.numExist) → Fin I₁.dim → Fin B₁.dom :=
      ppJoin t zBlk
    have hjoin_eq : ∀ (u : Fin (k + φ.numExist)) (j : Fin I₁.dim),
        ppJoin (flattenBlock t) (flattenBlock zBlk)
          ⟨u.val * I₁.dim + j.val, by
            have h1 : (u.val + 1) * I₁.dim ≤ (k + φ.numExist) * I₁.dim :=
              Nat.mul_le_mul_right _ u.isLt
            have h2 : u.val * I₁.dim + j.val < (u.val + 1) * I₁.dim := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            have h3 := Nat.lt_of_lt_of_le h2 h1
            rw [Nat.add_mul] at h3; exact h3⟩ = blockAll u j := by
      intro u j
      dsimp only [blockAll, ppJoin]
      by_cases h1 : u.val * I₁.dim + j.val < k * I₁.dim
      · by_cases h2 : u.val < k
        · simp only [h1, h2, ↓reduceDIte]
          have hfl := flattenBlock_at I₁.dim_pos t ⟨u.val, h2⟩ j
          simpa using hfl
        · exfalso
          have hge : k * I₁.dim ≤ u.val * I₁.dim := Nat.mul_le_mul_right _ (Nat.le_of_not_lt h2)
          omega
      · by_cases h2 : u.val < k
        · exfalso
          have h1' : (u.val + 1) * I₁.dim ≤ k * I₁.dim := Nat.mul_le_mul_right _ h2
          have h2' : u.val * I₁.dim + j.val < (u.val + 1) * I₁.dim := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          omega
        · simp only [h1, h2, ↓reduceDIte]
          have hsub : u.val * I₁.dim + j.val - k * I₁.dim = (u.val - k) * I₁.dim + j.val := by
            rw [Nat.sub_mul]
            have hge : k * I₁.dim ≤ u.val * I₁.dim := Nat.mul_le_mul_right _ (Nat.le_of_not_lt h2)
            omega
          have hfl := flattenBlock_at I₁.dim_pos zBlk ⟨u.val - k, by omega⟩ j
          simpa [hsub] using hfl
    have hproj_all : ∀ u : Fin (k + φ.numExist),
        I₁.proj (blockAll u) = some (ppJoin b₂ y₂ u) := by
      intro u; dsimp only [blockAll, ppJoin]
      split_ifs with hu
      · exact hb₂ ⟨u.val, hu⟩
      · exact I₁.proj_sec (y₂ ⟨u.val - k, by omega⟩)
    intro ψ hψ
    rcases List.mem_append.mp hψ with hdom | hatom
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hdom
      rw [PPFormula.eval_reindex]
      have harg : (fun j : Fin I₁.dim =>
          ppJoin (flattenBlock t) (flattenBlock zBlk)
            (Fin.cast (Nat.add_mul k φ.numExist I₁.dim)
              ⟨u.val * I₁.dim + j.val, by
                have h1 : (u.val + 1) * I₁.dim ≤ (k + φ.numExist) * I₁.dim :=
                  Nat.mul_le_mul_right _ u.isLt
                have h2 : u.val * I₁.dim + j.val < (u.val + 1) * I₁.dim := by
                  rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
                exact Nat.lt_of_lt_of_le h2 h1⟩)) =
          blockAll u := funext fun j => hjoin_eq u j
      rw [harg, I₁.dom_spec, hproj_all u]; rfl
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hatom
      have hsat := hy₂ a ha
      cases a with
      | eq u v =>
          dsimp only
          rw [PPFormula.eval_reindex]
          dsimp only [PPAtom.eval] at hsat
          have heq : ppJoin b₂ y₂ u = ppJoin b₂ y₂ v := of_decide_eq_true hsat
          let pairBlk : Fin 2 → Fin I₁.dim → Fin B₁.dom :=
            fun idx => if idx.val = 0 then blockAll u else blockAll v
          have hpair : I₁.eqFormula.eval B₁ (flattenBlock pairBlk) := by
            rw [I₁.eq_spec]
            refine ⟨ppJoin b₂ y₂ u, ?_, ?_⟩
            · simpa [pairBlk] using hproj_all u
            · simpa [pairBlk, heq] using hproj_all v
          convert hpair using 1
          funext idx
          dsimp only [flattenBlock, pairBlk]
          simp only [I₁.dim_pos, ↓reduceDIte]
          split_ifs with h0
          · exact hjoin_eq u ⟨idx.val % I₁.dim, Nat.mod_lt idx.val I₁.dim_pos⟩
          · exact hjoin_eq v ⟨idx.val % I₁.dim, Nat.mod_lt idx.val I₁.dim_pos⟩
      | rel r args =>
          dsimp only
          rw [PPFormula.eval_reindex]
          dsimp only [PPAtom.eval] at hsat
          let relBlk : Fin (σ₂.arity r) → Fin I₁.dim → Fin B₁.dom :=
            fun i => blockAll (args i)
          have hrel_ok : (I₁.relFormula r).eval B₁ (flattenBlock relBlk) := by
            rw [I₁.rel_spec]
            exact ⟨fun i => ppJoin b₂ y₂ (args i), fun i => hproj_all (args i), hsat⟩
          convert hrel_ok using 1
          funext idx
          dsimp only [flattenBlock, relBlk]
          simp only [I₁.dim_pos, ↓reduceDIte]
          exact hjoin_eq (args _) ⟨idx.val % I₁.dim, Nat.mod_lt idx.val I₁.dim_pos⟩

/-- Unflatten a tuple `Fin (k * m) → α` back into a matrix `Fin k → Fin m → α`. -/
def unflattenBlock {k m : Nat} {α : Type} (_hm : 0 < m) (u : Fin (k * m) → α) :
    Fin k → Fin m → α :=
  fun i j => u ⟨i.val * m + j.val, by
    have h1 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.isLt
    have h2 : i.val * m + j.val < (i.val + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le h2 h1⟩

/-- `flattenBlock (unflattenBlock hm u) = u`. -/
theorem flattenBlock_unflattenBlock {k m : Nat} {α : Type} (hm : 0 < m)
    (u : Fin (k * m) → α) : flattenBlock (unflattenBlock hm u) = u := by
  funext idx
  dsimp only [flattenBlock, unflattenBlock]
  simp only [hm, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val m

/-- `unflattenBlock hm (flattenBlock t) = t`. -/
theorem unflattenBlock_flattenBlock {k m : Nat} {α : Type} (hm : 0 < m)
    (t : Fin k → Fin m → α) : unflattenBlock hm (flattenBlock t) = t := by
  funext i j
  exact flattenBlock_at hm t i j

/-- **Transitivity of `PPInterpWitness` (`ppInterp_trans`):** composing `I₁ : PPInterpWitness B₁ B₂`
(dimension `m₁`) and `I₂ : PPInterpWitness B₂ B₃` (dimension `m₂`) yields a
`PPInterpWitness B₁ B₃` of dimension `m₂ * m₁`. -/
def ppInterp_trans {σ₁ σ₂ σ₃ : RelSig}
    {B₁ : RelStruct σ₁} {B₂ : RelStruct σ₂} {B₃ : RelStruct σ₃}
    (I₁ : PPInterpWitness B₁ B₂) (I₂ : PPInterpWitness B₂ B₃) :
    PPInterpWitness B₁ B₃ where
  dim := I₂.dim * I₁.dim
  dim_pos := Nat.mul_pos I₂.dim_pos I₁.dim_pos
  proj := fun t =>
    let mat := unflattenBlock I₁.dim_pos t
    if h : ∀ i : Fin I₂.dim, (I₁.proj (mat i)).isSome = true then
      I₂.proj fun i => (I₁.proj (mat i)).get (h i)
    else
      none
  sec := fun b₃ => flattenBlock (fun i => I₁.sec (I₂.sec b₃ i))
  proj_sec := fun b₃ => by
    dsimp only
    rw [unflattenBlock_flattenBlock]
    have hall : ∀ i : Fin I₂.dim, (I₁.proj (I₁.sec (I₂.sec b₃ i))).isSome = true := fun i => by
      rw [I₁.proj_sec]; rfl
    simp only [hall, implies_true, ↓reduceDIte]
    have heq : (fun i : Fin I₂.dim => (I₁.proj (I₁.sec (I₂.sec b₃ i))).get (hall i)) =
        I₂.sec b₃ := by
      funext i
      have hget := (Option.some_get (hall i)).trans (I₁.proj_sec (I₂.sec b₃ i))
      injection hget
    rw [heq, I₂.proj_sec]
  domFormula := pullBackPPFormula I₁ I₂.domFormula
  dom_spec := fun t => by
    have hfl : t = flattenBlock (unflattenBlock I₁.dim_pos t) :=
      (flattenBlock_unflattenBlock I₁.dim_pos t).symm
    conv_lhs => rw [hfl]
    rw [pullBackPPFormula_eval]
    dsimp only
    constructor
    · rintro ⟨b₂, hb₂, hdom⟩
      have hall : ∀ i : Fin I₂.dim, (I₁.proj (unflattenBlock I₁.dim_pos t i)).isSome = true :=
        fun i => by rw [hb₂ i]; rfl
      simp only [hall, implies_true, ↓reduceDIte]
      have hget : (fun i => (I₁.proj (unflattenBlock I₁.dim_pos t i)).get (hall i)) = b₂ := by
        funext i
        have hg := (Option.some_get (hall i)).trans (hb₂ i)
        injection hg
      rw [hget]
      exact (I₂.dom_spec b₂).mp hdom
    · intro his
      split_ifs at his with hall
      · refine ⟨fun i => (I₁.proj (unflattenBlock I₁.dim_pos t i)).get (hall i), fun i => ?_,
          (I₂.dom_spec _).mpr his⟩
        exact (Option.some_get (hall i)).symm
      · cases his
  eqFormula :=
    (pullBackPPFormula I₁ I₂.eqFormula).reindex
      (fun idx => Fin.cast (Nat.mul_assoc 2 I₂.dim I₁.dim) idx)
  eq_spec := fun t => by
    rw [PPFormula.eval_reindex]
    let t' : Fin (2 * I₂.dim) → Fin I₁.dim → Fin B₁.dom :=
      fun ij => unflattenBlock I₁.dim_pos (t ⟨ij.val / I₂.dim,
        Nat.div_lt_of_lt_mul (Nat.mul_comm 2 I₂.dim ▸ ij.isLt)⟩)
        ⟨ij.val % I₂.dim, Nat.mod_lt ij.val I₂.dim_pos⟩
    have hfl : (fun idx : Fin (2 * I₂.dim * I₁.dim) =>
        flattenBlock t (Fin.cast (Nat.mul_assoc 2 I₂.dim I₁.dim) idx)) = flattenBlock t' := by
      funext idx
      dsimp only [flattenBlock, t', unflattenBlock]
      simp only [Nat.mul_pos I₂.dim_pos I₁.dim_pos, I₁.dim_pos, ↓reduceDIte]
      congr 1
      · apply Fin.ext; dsimp only
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm I₁.dim I₂.dim]; simp only [Fin.val_cast]
      · apply Fin.ext; dsimp only
        have hmod : idx.val % (I₂.dim * I₁.dim) =
            (idx.val / I₁.dim % I₂.dim) * I₁.dim + idx.val % I₁.dim := by
          have h1 := Nat.div_add_mod idx.val I₁.dim
          have h2 := Nat.div_add_mod (idx.val / I₁.dim) I₂.dim
          have h3 : idx.val = (I₂.dim * I₁.dim) * ((idx.val / I₁.dim) / I₂.dim) +
              ((idx.val / I₁.dim) % I₂.dim * I₁.dim + idx.val % I₁.dim) := by
            calc idx.val = I₁.dim * (idx.val / I₁.dim) + idx.val % I₁.dim := h1.symm
              _ = (idx.val / I₁.dim) * I₁.dim + idx.val % I₁.dim := by rw [Nat.mul_comm]
              _ = (I₂.dim * ((idx.val / I₁.dim) / I₂.dim) + (idx.val / I₁.dim) % I₂.dim) * I₁.dim +
                  idx.val % I₁.dim := by rw [h2]
              _ = (I₂.dim * I₁.dim) * ((idx.val / I₁.dim) / I₂.dim) +
                  ((idx.val / I₁.dim) % I₂.dim * I₁.dim + idx.val % I₁.dim) := by ring
          have hlt : (idx.val / I₁.dim) % I₂.dim * I₁.dim + idx.val % I₁.dim < I₂.dim * I₁.dim := by
            have ha := Nat.mod_lt (idx.val / I₁.dim) I₂.dim_pos
            have hb := Nat.mod_lt idx.val I₁.dim_pos
            have h1' : ((idx.val / I₁.dim) % I₂.dim + 1) * I₁.dim ≤ I₂.dim * I₁.dim :=
              Nat.mul_le_mul_right _ ha
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        exact hmod
    rw [hfl, pullBackPPFormula_eval]
    constructor
    · rintro ⟨b₂, hb₂, heq2⟩
      have hb2_fl : b₂ = flattenBlock (unflattenBlock I₂.dim_pos b₂) :=
        (flattenBlock_unflattenBlock I₂.dim_pos b₂).symm
      rw [hb2_fl, I₂.eq_spec] at heq2
      obtain ⟨b₃, hb₃0, hb₃1⟩ := heq2
      refine ⟨b₃, ?_, ?_⟩
      · have hall0 : ∀ i : Fin I₂.dim,
            (I₁.proj (unflattenBlock I₁.dim_pos (t ⟨0, by decide⟩) i)).isSome = true := by
          intro i
          have h := hb₂ ⟨0 * I₂.dim + i.val, by omega⟩
          have ht0 : t' ⟨0 * I₂.dim + i.val, by omega⟩ =
              unflattenBlock I₁.dim_pos (t ⟨0, by decide⟩) i := by
            dsimp only [t']
            simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt i.isLt,
              Nat.mod_eq_of_lt i.isLt]
          rw [ht0] at h; rw [h]; rfl
        dsimp only
        simp only [hall0, implies_true, ↓reduceDIte]
        have hget0 : (fun i : Fin I₂.dim =>
            (I₁.proj (unflattenBlock I₁.dim_pos (t ⟨0, by decide⟩) i)).get (hall0 i)) =
            unflattenBlock I₂.dim_pos b₂ ⟨0, by decide⟩ := by
          funext i
          have h := hb₂ ⟨0 * I₂.dim + i.val, by omega⟩
          have ht0 : t' ⟨0 * I₂.dim + i.val, by omega⟩ =
              unflattenBlock I₁.dim_pos (t ⟨0, by decide⟩) i := by
            dsimp only [t']
            simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt i.isLt,
              Nat.mod_eq_of_lt i.isLt]
          rw [ht0] at h
          have hget := Option.some_get (hall0 i)
          have hinj := hget.trans h; injection hinj
        rw [hget0]; exact hb₃0
      · have hall1 : ∀ i : Fin I₂.dim,
            (I₁.proj (unflattenBlock I₁.dim_pos (t ⟨1, by decide⟩) i)).isSome = true := by
          intro i
          have h := hb₂ ⟨1 * I₂.dim + i.val, by omega⟩
          have ht1 : t' ⟨1 * I₂.dim + i.val, by omega⟩ =
              unflattenBlock I₁.dim_pos (t ⟨1, by decide⟩) i := by
            dsimp only [t']
            have hd : (1 * I₂.dim + i.val) / I₂.dim = 1 := by
              rw [Nat.one_mul, Nat.add_div_left _ I₂.dim_pos, Nat.div_eq_of_lt i.isLt]
            have hm : (1 * I₂.dim + i.val) % I₂.dim = i.val := by
              rw [Nat.one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
            simp only [hd, hm]
          rw [ht1] at h; rw [h]; rfl
        dsimp only
        simp only [hall1, implies_true, ↓reduceDIte]
        have hget1 : (fun i : Fin I₂.dim =>
            (I₁.proj (unflattenBlock I₁.dim_pos (t ⟨1, by decide⟩) i)).get (hall1 i)) =
            unflattenBlock I₂.dim_pos b₂ ⟨1, by decide⟩ := by
          funext i
          have h := hb₂ ⟨1 * I₂.dim + i.val, by omega⟩
          have ht1 : t' ⟨1 * I₂.dim + i.val, by omega⟩ =
              unflattenBlock I₁.dim_pos (t ⟨1, by decide⟩) i := by
            dsimp only [t']
            have hd : (1 * I₂.dim + i.val) / I₂.dim = 1 := by
              rw [Nat.one_mul, Nat.add_div_left _ I₂.dim_pos, Nat.div_eq_of_lt i.isLt]
            have hm : (1 * I₂.dim + i.val) % I₂.dim = i.val := by
              rw [Nat.one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
            simp only [hd, hm]
          rw [ht1] at h
          have hget := Option.some_get (hall1 i)
          have hinj := hget.trans h; injection hinj
        rw [hget1]; exact hb₃1
    · rintro ⟨b₃, hb₃0, hb₃1⟩
      dsimp only at hb₃0 hb₃1
      split_ifs at hb₃0 with hall0
      split_ifs at hb₃1 with hall1
      let mat2 : Fin 2 → Fin I₂.dim → Fin B₂.dom := fun idx i =>
        if idx.val = 0 then
          (I₁.proj (unflattenBlock I₁.dim_pos (t ⟨0, by decide⟩) i)).get (hall0 i)
        else
          (I₁.proj (unflattenBlock I₁.dim_pos (t ⟨1, by decide⟩) i)).get (hall1 i)
      refine ⟨flattenBlock mat2, fun ij => ?_, (I₂.eq_spec mat2).mpr ⟨b₃, ?_, ?_⟩⟩
      · dsimp only [flattenBlock, t', mat2]
        simp only [I₂.dim_pos, ↓reduceDIte]
        have hq : ij.val / I₂.dim < 2 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm 2 I₂.dim ▸ ij.isLt)
        by_cases h0 : ij.val / I₂.dim = 0
        · simp only [h0, ↓reduceIte]
          exact (Option.some_get (hall0 _)).symm
        · have h1 : ij.val / I₂.dim = 1 :=
            Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero h0) hq
          simp only [h1, Nat.one_ne_zero, ↓reduceIte]
          exact (Option.some_get (hall1 _)).symm
      · simpa [mat2] using hb₃0
      · simpa [mat2] using hb₃1
  relFormula := fun r' =>
    (pullBackPPFormula I₁ (I₂.relFormula r')).reindex
      (fun idx => Fin.cast (Nat.mul_assoc (σ₃.arity r') I₂.dim I₁.dim) idx)
  rel_spec := fun r' t => by
    rw [PPFormula.eval_reindex]
    let t' : Fin (σ₃.arity r' * I₂.dim) → Fin I₁.dim → Fin B₁.dom :=
      fun ij => unflattenBlock I₁.dim_pos (t ⟨ij.val / I₂.dim,
        Nat.div_lt_of_lt_mul (Nat.mul_comm (σ₃.arity r') I₂.dim ▸ ij.isLt)⟩)
        ⟨ij.val % I₂.dim, Nat.mod_lt ij.val I₂.dim_pos⟩
    have hfl : (fun idx : Fin (σ₃.arity r' * I₂.dim * I₁.dim) =>
        flattenBlock t (Fin.cast (Nat.mul_assoc (σ₃.arity r') I₂.dim I₁.dim) idx)) =
        flattenBlock t' := by
      funext idx
      dsimp only [flattenBlock, t', unflattenBlock]
      simp only [Nat.mul_pos I₂.dim_pos I₁.dim_pos, I₁.dim_pos, ↓reduceDIte]
      congr 1
      · apply Fin.ext; dsimp only
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm I₁.dim I₂.dim]; simp only [Fin.val_cast]
      · apply Fin.ext; dsimp only
        have hmod : idx.val % (I₂.dim * I₁.dim) =
            (idx.val / I₁.dim % I₂.dim) * I₁.dim + idx.val % I₁.dim := by
          have h1 := Nat.div_add_mod idx.val I₁.dim
          have h2 := Nat.div_add_mod (idx.val / I₁.dim) I₂.dim
          have h3 : idx.val = (I₂.dim * I₁.dim) * ((idx.val / I₁.dim) / I₂.dim) +
              ((idx.val / I₁.dim) % I₂.dim * I₁.dim + idx.val % I₁.dim) := by
            calc idx.val = I₁.dim * (idx.val / I₁.dim) + idx.val % I₁.dim := h1.symm
              _ = (idx.val / I₁.dim) * I₁.dim + idx.val % I₁.dim := by rw [Nat.mul_comm]
              _ = (I₂.dim * ((idx.val / I₁.dim) / I₂.dim) + (idx.val / I₁.dim) % I₂.dim) * I₁.dim +
                  idx.val % I₁.dim := by rw [h2]
              _ = (I₂.dim * I₁.dim) * ((idx.val / I₁.dim) / I₂.dim) +
                  ((idx.val / I₁.dim) % I₂.dim * I₁.dim + idx.val % I₁.dim) := by ring
          have hlt : (idx.val / I₁.dim) % I₂.dim * I₁.dim + idx.val % I₁.dim < I₂.dim * I₁.dim := by
            have ha := Nat.mod_lt (idx.val / I₁.dim) I₂.dim_pos
            have hb := Nat.mod_lt idx.val I₁.dim_pos
            have h1' : ((idx.val / I₁.dim) % I₂.dim + 1) * I₁.dim ≤ I₂.dim * I₁.dim :=
              Nat.mul_le_mul_right _ ha
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        exact hmod
    rw [hfl, pullBackPPFormula_eval]
    constructor
    · rintro ⟨b₂, hb₂, hrel2⟩
      have hb2_fl : b₂ = flattenBlock (unflattenBlock I₂.dim_pos b₂) :=
        (flattenBlock_unflattenBlock I₂.dim_pos b₂).symm
      rw [hb2_fl, I₂.rel_spec] at hrel2
      obtain ⟨b₃, hb₃, hrel3⟩ := hrel2
      refine ⟨b₃, fun k => ?_, hrel3⟩
      have hallk : ∀ i : Fin I₂.dim,
          (I₁.proj (unflattenBlock I₁.dim_pos (t k) i)).isSome = true := by
        intro i
        have hlt : k.val * I₂.dim + i.val < σ₃.arity r' * I₂.dim := by
          have h1 : (k.val + 1) * I₂.dim ≤ σ₃.arity r' * I₂.dim := Nat.mul_le_mul_right _ k.isLt
          have h2 : k.val * I₂.dim + i.val < (k.val + 1) * I₂.dim := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
          exact Nat.lt_of_lt_of_le h2 h1
        have h := hb₂ ⟨k.val * I₂.dim + i.val, hlt⟩
        have htk : t' ⟨k.val * I₂.dim + i.val, hlt⟩ = unflattenBlock I₁.dim_pos (t k) i := by
          dsimp only [t']
          have hd : (k.val * I₂.dim + i.val) / I₂.dim = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div I₂.dim_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
          have hm : (k.val * I₂.dim + i.val) % I₂.dim = i.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
          congr 1
          · congr 1; exact Fin.ext hd
          · exact Fin.ext hm
        rw [htk] at h; rw [h]; rfl
      dsimp only
      simp only [hallk, implies_true, ↓reduceDIte]
      have hgetk : (fun i : Fin I₂.dim =>
          (I₁.proj (unflattenBlock I₁.dim_pos (t k) i)).get (hallk i)) =
          unflattenBlock I₂.dim_pos b₂ k := by
        funext i
        have hlt : k.val * I₂.dim + i.val < σ₃.arity r' * I₂.dim := by
          have h1 : (k.val + 1) * I₂.dim ≤ σ₃.arity r' * I₂.dim := Nat.mul_le_mul_right _ k.isLt
          have h2 : k.val * I₂.dim + i.val < (k.val + 1) * I₂.dim := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
          exact Nat.lt_of_lt_of_le h2 h1
        have h := hb₂ ⟨k.val * I₂.dim + i.val, hlt⟩
        have htk : t' ⟨k.val * I₂.dim + i.val, hlt⟩ = unflattenBlock I₁.dim_pos (t k) i := by
          dsimp only [t']
          have hd : (k.val * I₂.dim + i.val) / I₂.dim = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div I₂.dim_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
          have hm : (k.val * I₂.dim + i.val) % I₂.dim = i.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
          congr 1
          · congr 1; exact Fin.ext hd
          · exact Fin.ext hm
        rw [htk] at h
        have hget := Option.some_get (hallk i)
        have hinj := hget.trans h; injection hinj
      rw [hgetk]; exact hb₃ k
    · rintro ⟨b₃, hb₃, hrel3⟩
      have hallk : ∀ k : Fin (σ₃.arity r'), ∀ i : Fin I₂.dim,
          (I₁.proj (unflattenBlock I₁.dim_pos (t k) i)).isSome = true := by
        intro k
        have hk := hb₃ k
        dsimp only at hk
        split_ifs at hk with h
        exact h
      let mat2 : Fin (σ₃.arity r') → Fin I₂.dim → Fin B₂.dom :=
        fun k i => (I₁.proj (unflattenBlock I₁.dim_pos (t k) i)).get (hallk k i)
      refine ⟨flattenBlock mat2, fun ij => ?_, (I₂.rel_spec r' mat2).mpr ⟨b₃, fun k => ?_, hrel3⟩⟩
      · dsimp only [flattenBlock, t', mat2]
        simp only [I₂.dim_pos, ↓reduceDIte]
        exact (Option.some_get (hallk _ _)).symm
      · have hk := hb₃ k
        dsimp only at hk
        simp only [hallk k, implies_true, ↓reduceDIte] at hk
        exact hk

/-- A `k`-ary operation `f : (Fin k → Fin B.dom) → Fin B.dom` is a **polymorphism** of `B`
when it preserves every relation symbol `r` of `B` coordinatewise. -/
def IsPolymorphism {σ : RelSig} (B : RelStruct σ) (k : Nat)
    (f : (Fin k → Fin B.dom) → Fin B.dom) : Prop :=
  ∀ (r : Fin σ.numRel) (ts : Fin k → Fin (σ.arity r) → Fin B.dom),
    (∀ j : Fin k, B.rel r (ts j) = true) →
    B.rel r (fun i => f (fun j => ts j i)) = true

/-- Majority polymorphism on `B`: a ternary polymorphism satisfying `m(x, x, y) = m(x, y, x) =
m(y, x, x) = x`. -/
def HasMajorityPoly {σ : RelSig} (B : RelStruct σ) : Prop :=
  ∃ f : (Fin 3 → Fin B.dom) → Fin B.dom,
    IsPolymorphism B 3 f ∧
    ∀ x y : Fin B.dom,
      f (fun i => if i.val = 2 then y else x) = x ∧
      f (fun i => if i.val = 1 then y else x) = x ∧
      f (fun i => if i.val = 0 then y else x) = x

/-- Semilattice polymorphism on `B`: an associative, commutative, idempotent binary polymorphism. -/
def HasSemilatticePoly {σ : RelSig} (B : RelStruct σ) : Prop :=
  ∃ op : Fin B.dom → Fin B.dom → Fin B.dom,
    IsPolymorphism B 2 (fun t => op (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)) ∧
    (∀ x, op x x = x) ∧
    (∀ x y, op x y = op y x) ∧
    (∀ x y z, op (op x y) z = op x (op y z))

/-- Maltsev polymorphism on `B`: a ternary polymorphism satisfying `m(x, y, y) = x` and
`m(x, x, y) = y`. -/
def HasMaltsevPoly {σ : RelSig} (B : RelStruct σ) : Prop :=
  ∃ f : (Fin 3 → Fin B.dom) → Fin B.dom,
    IsPolymorphism B 3 f ∧
    ∀ x y : Fin B.dom,
      f (fun i => if i.val = 0 then x else y) = x ∧
      f (fun i => if i.val = 2 then y else x) = y

/-- **Polymorphism Preservation of Primitive-Positive Formulas (`polymorphism_preserves_ppFormula`):**
every `k`-ary polymorphism `f` of `B` preserves the relation defined by any `PPFormula σ a` over `B`. -/
theorem polymorphism_preserves_ppFormula {σ : RelSig} {B : RelStruct σ} {k a : Nat}
    {f : (Fin k → Fin B.dom) → Fin B.dom} (hf : IsPolymorphism B k f)
    (φ : PPFormula σ a) (xs : Fin k → Fin a → Fin B.dom)
    (hxs : ∀ j : Fin k, φ.eval B (xs j)) :
    φ.eval B (fun i => f (fun j => xs j i)) := by
  choose ys hys using hxs
  refine ⟨fun l => f (fun j => ys j l), fun atom hatom => ?_⟩
  have hjoin : ∀ u : Fin (a + φ.numExist),
      ppJoin (fun i => f (fun j => xs j i)) (fun l => f (fun j => ys j l)) u =
      f (fun j => ppJoin (xs j) (ys j) u) := by
    intro u; dsimp only [ppJoin]; split_ifs <;> rfl
  cases atom with
  | eq u v =>
      dsimp only [PPAtom.eval]
      rw [hjoin u, hjoin v, decide_eq_true_eq]
      congr 1; funext j
      have hj := hys j (.eq u v) hatom
      dsimp only [PPAtom.eval] at hj
      exact of_decide_eq_true hj
  | rel r args =>
      dsimp only [PPAtom.eval]
      simp_rw [hjoin]
      exact hf r (fun j i => ppJoin (xs j) (ys j) (args i)) (fun j => hys j (.rel r args) hatom)

/-- **Polymorphism Invariance under `pp`-Definitions (`polymorphism_preserves_ppDef`):**
whenever `B'` is pp-definable in `B` (`D : PPDefWitness B B'`), every polymorphism of `B`
induces a polymorphism of `B'`. -/
theorem polymorphism_preserves_ppDef {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') {k : Nat} {f : (Fin k → Fin B.dom) → Fin B.dom}
    (hf : IsPolymorphism B k f) :
    IsPolymorphism B' k (fun t => Fin.cast D.domEq.symm (f (fun j => Fin.cast D.domEq (t j)))) := by
  intro r' ts hts
  rw [D.spec r']
  have hcast : (fun i => Fin.cast D.domEq
      (Fin.cast D.domEq.symm (f (fun j => Fin.cast D.domEq (ts j i))))) =
      fun i => f (fun j => Fin.cast D.domEq (ts j i)) := by
    funext i; simp
  rw [hcast]
  exact polymorphism_preserves_ppFormula hf (D.defs r')
    (fun j i => Fin.cast D.domEq (ts j i)) (fun j => (D.spec r' (ts j)).mp (hts j))

/-! ## Section 4: Bounded-Degree / Bounded-Width Reductions & `NS`/`PC`/`SA` Substitution Engines -/

/-- Degree-`≤ d` Nullstellensatz (`NS`) derivability `NSDerivesAtDeg R axioms d q`: polynomial `q`
lies in the degree-`d` truncated ideal generated by `axioms` and `{X_i² - X_i}`. -/
def NSDerivesAtDeg (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) (q : MvPolynomial (Fin n) R) : Prop :=
  ∃ (axPolys : List (MvPolynomial (Fin n) R)) (hlen : axPolys.length = axioms.length)
    (boolPolys : Fin n → MvPolynomial (Fin n) R),
    ((∑ j : Fin axioms.length,
        (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) * axioms[j.val]) +
      (∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = q) ∧
    (∀ j : Fin axioms.length,
      let p := axPolys[j.val]'(by rw [hlen]; exact j.isLt)
      p = 0 ∨ axioms[j.val] = 0 ∨ polyDeg p + polyDeg axioms[j.val] ≤ d) ∧
    (∀ i : Fin n, boolPolys i = 0 ∨ polyDeg (boolPolys i) + 2 ≤ d)

/-- An `AlgNSRefutation` of degree `≤ d` is equivalent to `NSDerivesAtDeg R axioms d 1`. -/
theorem algNSRefutation_iff_nsDerives_one {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} :
    (∃ π : AlgNSRefutation R axioms, π.deg ≤ d) ↔ NSDerivesAtDeg R axioms d 1 := by
  constructor
  · rintro ⟨π, hdeg⟩
    refine ⟨π.axPolys, π.axLen, π.boolPolys, π.sum_eq_one, fun j => ?_, fun i => ?_⟩
    · by_cases hz : (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
      · rcases hz with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · right; right
        have hle := le_trans (Finset.le_sup (f := fun j' : Fin axioms.length =>
          let p := π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)
          if p = 0 ∨ axioms[j'.val] = 0 then 0 else polyDeg p + polyDeg axioms[j'.val])
          (Finset.mem_univ j)) (le_trans (le_max_left _ _) hdeg)
        simpa [hz] using hle
    · by_cases hz : π.boolPolys i = 0
      · exact Or.inl hz
      · right
        have hle := le_trans (Finset.le_sup (f := fun i' : Fin n =>
          if π.boolPolys i' = 0 then 0 else polyDeg (π.boolPolys i') + 2)
          (Finset.mem_univ i)) (le_trans (le_max_right _ _) hdeg)
        simpa [hz] using hle
  · rintro ⟨axPolys, hlen, boolPolys, hsum, haxd, hboold⟩
    refine ⟨⟨axPolys, hlen, boolPolys, hsum⟩, ?_⟩
    dsimp only [AlgNSRefutation.deg]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
    · split_ifs with hz
      · exact Nat.zero_le d
      · push Not at hz
        rcases haxd j with h1 | h2 | h3
        · exact absurd h1 hz.1
        · exact absurd h2 hz.2
        · exact h3
    · split_ifs with hz
      · exact Nat.zero_le d
      · rcases hboold i with h1 | h2
        · exact absurd h1 hz
        · exact h2

/-- Monotonicity of `NSDerivesAtDeg` in the degree bound. -/
theorem nsDerives_mono {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d₁ d₂ : Nat} {q : MvPolynomial (Fin n) R}
    (hle : d₁ ≤ d₂) (h : NSDerivesAtDeg R axioms d₁ q) : NSDerivesAtDeg R axioms d₂ q := by
  obtain ⟨axP, hl, bP, hsum, hax, hb⟩ := h
  refine ⟨axP, hl, bP, hsum, fun j => ?_, fun i => ?_⟩
  · rcases hax j with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Nat.le_trans h3 hle))
  · rcases hb i with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Nat.le_trans h2 hle)

/-- `0` is `NS`-derivable at any degree `d`. -/
theorem nsDerives_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) :
    NSDerivesAtDeg R axioms d 0 :=
  ⟨List.replicate axioms.length 0, List.length_replicate, fun _ => 0,
    by simp, fun j => Or.inl (by simp), fun _ => Or.inl rfl⟩

/-- Any axiom `f ∈ axioms` with `polyDeg f ≤ d` is `NS`-derivable at degree `d`. -/
theorem nsDerives_axiom_mem {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ axioms) {d : Nat} (hd : polyDeg f ≤ d) :
    NSDerivesAtDeg R axioms d f := by
  obtain ⟨j₀, hj₀, rfl⟩ := List.getElem_of_mem hf
  let axP : List (MvPolynomial (Fin n) R) :=
    (List.finRange axioms.length).map fun j => if j.val = j₀ then 1 else 0
  have hlen : axP.length = axioms.length := by simp [axP]
  refine ⟨axP, hlen, fun _ => 0, ?_, fun j => ?_, fun _ => Or.inl rfl⟩
  · simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
    · simp [axP]
    · intro j _ hne
      have hnv : j.val ≠ j₀ := fun h => hne (Fin.ext h)
      simp [axP, hnv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hje : j.val = j₀
    · right; right
      have hp : (axP[j.val]'(by rw [hlen]; exact j.isLt)) = 1 := by simp [axP, hje]
      have h1 : polyDeg (1 : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]
      rw [hp, h1, Nat.zero_add]; subst hje; exact hd
    · left; simp [axP, hje]

/-- Every Boolean axiom `X i ^ 2 - X i` is `NS`-derivable at degree `≥ 2`. -/
theorem nsDerives_bool {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (i : Fin n) {d : Nat} (hd : 2 ≤ d) :
    NSDerivesAtDeg R axioms d (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  refine ⟨List.replicate axioms.length 0, List.length_replicate,
    fun k => if k = i then 1 else 0, ?_, fun j => Or.inl (by simp), fun k => ?_⟩
  · simp only [List.getElem_replicate, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hk : k = i
    · right; simp [hk, polyDeg]; exact hd
    · left; simp [hk]

/-- `NSDerivesAtDeg` is closed under addition. -/
theorem nsDerives_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : NSDerivesAtDeg R axioms d p) (hq : NSDerivesAtDeg R axioms d q) :
    NSDerivesAtDeg R axioms d (p + q) := by
  obtain ⟨ax1, hl1, b1, hsum1, hax1, hb1⟩ := hp
  obtain ⟨ax2, hl2, b2, hsum2, hax2, hb2⟩ := hq
  let axP := List.zipWith (· + ·) ax1 ax2
  have hlen : axP.length = axioms.length := by simp [axP, hl1, hl2]
  refine ⟨axP, hlen, fun i => b1 i + b2 i, ?_, fun j => ?_, fun i => ?_⟩
  · have hget : ∀ j : Fin axioms.length,
        axP[j.val]'(by rw [hlen]; exact j.isLt) =
        (ax1[j.val]'(by rw [hl1]; exact j.isLt)) + (ax2[j.val]'(by rw [hl2]; exact j.isLt)) :=
      fun j => List.getElem_zipWith
    simp_rw [hget, add_mul, Finset.sum_add_distrib]
    rw [← hsum1, ← hsum2]; ring
  · have hget : axP[j.val]'(by rw [hlen]; exact j.isLt) =
        (ax1[j.val]'(by rw [hl1]; exact j.isLt)) + (ax2[j.val]'(by rw [hl2]; exact j.isLt)) :=
      List.getElem_zipWith
    rw [hget]
    rcases hax1 j with h1z | hf0 | hd1
    · rcases hax2 j with h2z | hf0' | hd2
      · left; rw [h1z, h2z, add_zero]
      · exact Or.inr (Or.inl hf0')
      · right; right; rw [h1z, zero_add]; exact hd2
    · exact Or.inr (Or.inl hf0)
    · rcases hax2 j with h2z | hf0' | hd2
      · right; right; rw [h2z, add_zero]; exact hd1
      · exact Or.inr (Or.inl hf0')
      · right; right
        have hadd := MvPolynomial.totalDegree_add
          (ax1[j.val]'(by rw [hl1]; exact j.isLt)) (ax2[j.val]'(by rw [hl2]; exact j.isLt))
        dsimp only [polyDeg] at hd1 hd2 ⊢; omega
  · rcases hb1 i with h1z | hd1
    · rcases hb2 i with h2z | hd2
      · left; dsimp only; rw [h1z, h2z, add_zero]
      · right; dsimp only; rw [h1z, zero_add]; exact hd2
    · rcases hb2 i with h2z | hd2
      · right; dsimp only; rw [h2z, add_zero]; exact hd1
      · right
        have hadd := MvPolynomial.totalDegree_add (b1 i) (b2 i)
        dsimp only [polyDeg] at hd1 hd2 ⊢; omega

/-- `NSDerivesAtDeg` is closed under multiplication by any polynomial `r`, adding `polyDeg r` to
the degree budget. -/
theorem nsDerives_mul_poly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {q : MvPolynomial (Fin n) R}
    (r : MvPolynomial (Fin n) R) (hq : NSDerivesAtDeg R axioms d q) :
    NSDerivesAtDeg R axioms (polyDeg r + d) (r * q) := by
  obtain ⟨axP, hl, bP, hsum, hax, hb⟩ := hq
  refine ⟨axP.map (r * ·), by simp [hl], fun i => r * bP i, ?_, fun j => ?_, fun i => ?_⟩
  · rw [← hsum, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
  · simp only [List.getElem_map]
    rcases hax j with hp0 | hf0 | hd
    · left; rw [hp0, mul_zero]
    · exact Or.inr (Or.inl hf0)
    · right; right
      have hmul := MvPolynomial.totalDegree_mul r (axP[j.val]'(by rw [hl]; exact j.isLt))
      dsimp only [polyDeg] at hd ⊢; omega
  · rcases hb i with hb0 | hd
    · left; dsimp only; rw [hb0, mul_zero]
    · right
      have hmul := MvPolynomial.totalDegree_mul r (bP i)
      dsimp only [polyDeg] at hd ⊢; omega

/-- `NSDerivesAtDeg` is closed under negation. -/
theorem nsDerives_neg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {q : MvPolynomial (Fin n) R}
    (hq : NSDerivesAtDeg R axioms d q) : NSDerivesAtDeg R axioms d (-q) := by
  have h := nsDerives_mul_poly (-1 : MvPolynomial (Fin n) R) hq
  have hd : polyDeg (-1 : MvPolynomial (Fin n) R) = 0 := by
    rw [polyDeg_neg]; simp [polyDeg]
  simpa [hd] using h

/-- `NSDerivesAtDeg` is closed under subtraction. -/
theorem nsDerives_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : NSDerivesAtDeg R axioms d p) (hq : NSDerivesAtDeg R axioms d q) :
    NSDerivesAtDeg R axioms d (p - q) := by
  rw [sub_eq_add_neg]; exact nsDerives_add hp (nsDerives_neg hq)

/-- `NSDerivesAtDeg` is closed under finite sums. -/
theorem nsDerives_sum {R ι : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (hf : ∀ i ∈ s, NSDerivesAtDeg R axioms d (f i)) :
    NSDerivesAtDeg R axioms d (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using nsDerives_zero axioms d
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact nsDerives_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Boolean Vanishing Ideal Lemma for `NS` (`nsDerives_of_eval_bool_zero`):**
any polynomial `q` vanishing on all `{0, 1}^n` points lies in the degree-`≤ max (polyDeg q) 2`
Nullstellensatz ideal of `{X_i² - X_i}` alone. -/
theorem nsDerives_of_eval_bool_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (q : MvPolynomial (Fin n) R)
    (hzero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) q = 0) :
    NSDerivesAtDeg R axioms (max (polyDeg q) 2) q := by
  let excess (μ : Fin n →₀ Nat) : Nat := μ.sum fun _ e => e - 1
  have hclamp_mono : ∀ (μ : Fin n →₀ Nat) (c : R),
      ∃ μ_ml : Fin n →₀ Nat,
        (∀ v, μ_ml v ≤ 1) ∧
        (∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ c) =
          MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ_ml c)) ∧
        NSDerivesAtDeg R axioms (max (μ.sum fun _ e => e) 2)
          (MvPolynomial.monomial μ c - MvPolynomial.monomial μ_ml c) := by
    intro μ c
    induction he : excess μ generalizing μ with
    | zero =>
        refine ⟨μ, fun v => ?_, fun _ => rfl, by rw [sub_self]; exact nsDerives_zero axioms _⟩
        by_contra hgt
        have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun u => μ u - 1) (fun _ _ => Nat.zero_le _) hmem
        change μ v - 1 ≤ excess μ at hle; omega
    | succ k ih =>
        have hex : ∃ v : Fin n, 2 ≤ μ v := by
          by_contra hall; push Not at hall
          have h0 : excess μ = 0 := by
            dsimp only [excess]; rw [Finsupp.sum]
            exact Finset.sum_eq_zero fun v _ => by have := hall v; omega
          omega
        obtain ⟨v, hv⟩ := hex
        let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
        let μ₂ : Fin n →₀ Nat := μ - Finsupp.single v 2
        have hsub : μ'.support = μ.support := by
          ext u; simp only [Finsupp.mem_support_iff, μ', Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases huv : v = u
          · subst huv; simp; omega
          · simp [huv]
        have he' : excess μ' = k := by
          dsimp only [excess] at he ⊢
          change (∑ u ∈ μ.support, (μ u - 1)) = k + 1 at he
          change (∑ u ∈ μ'.support, (μ' u - 1)) = k
          rw [hsub]
          have hv_mem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
          have h1 := Finset.add_sum_erase μ.support (fun u => μ u - 1) hv_mem
          have h2 := Finset.add_sum_erase μ.support (fun u => μ' u - 1) hv_mem
          have hrest : (∑ u ∈ μ.support.erase v, (μ' u - 1)) =
              ∑ u ∈ μ.support.erase v, (μ u - 1) :=
            Finset.sum_congr rfl fun u hu => by
              have hne : v ≠ u := (Finset.mem_erase.mp hu).1.symm
              simp [μ', Finsupp.tsub_apply, Finsupp.single_apply, hne]
          have hv_eq : μ' v = μ v - 1 := by simp [μ']
          omega
        have hsum_le : μ'.sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
          rw [Finsupp.sum, Finsupp.sum, hsub]
          exact Finset.sum_le_sum fun u _ => by
            dsimp only [μ']; simp only [Finsupp.tsub_apply]; omega
        obtain ⟨μ_ml, hml, hev_ml, hder_ml⟩ := ih μ' he'
        have hstep_eq : MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c =
            MvPolynomial.monomial μ₂ c * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
          have hm2 : μ = μ₂ + Finsupp.single v 2 := by
            ext u; dsimp only [μ₂]; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_apply]
            by_cases huv : v = u
            · subst huv; simp; omega
            · simp [huv]
          have hm1 : μ' = μ₂ + Finsupp.single v 1 := by
            ext u; dsimp only [μ', μ₂]; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_apply]
            by_cases huv : v = u
            · subst huv; simp; omega
            · simp [huv]
          have hsmul : (2 : Nat) • Finsupp.single v 1 = Finsupp.single v 2 := by
            ext u; simp [Finsupp.single_apply]
          rw [mul_sub, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, hsmul,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial,
            mul_one, ← hm2, ← hm1]
        have hdeg2 : polyDeg (MvPolynomial.monomial μ₂ c) + 2 ≤ max (μ.sum fun _ e => e) 2 := by
          have hd : polyDeg (MvPolynomial.monomial μ₂ c) ≤ μ₂.sum (fun _ e => e) := by
            dsimp only [polyDeg, MvPolynomial.totalDegree]
            refine Finset.sup_le fun ν hν => ?_
            have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)
            subst heq; exact le_rfl
          have hm2_sum : μ₂.sum (fun _ e => e) + 2 = μ.sum (fun _ e => e) := by
            have hm2 : μ = μ₂ + Finsupp.single v 2 := by
              ext u; dsimp only [μ₂]; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                Finsupp.single_apply]
              by_cases huv : v = u
              · subst huv; simp; omega
              · simp [huv]
            have hadd := Finsupp.sum_add_index' (f := μ₂) (g := Finsupp.single v 2)
              (h := fun (_ : Fin n) (e : Nat) => e) (fun _ => rfl) (fun _ _ _ => rfl)
            rw [← hm2, Finsupp.sum_single_index rfl] at hadd; exact hadd.symm
          omega
        have hstep_der : NSDerivesAtDeg R axioms (max (μ.sum fun _ e => e) 2)
            (MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c) := by
          rw [hstep_eq]
          exact nsDerives_mono hdeg2
            (nsDerives_mul_poly (MvPolynomial.monomial μ₂ c) (nsDerives_bool axioms v (le_refl 2)))
        refine ⟨μ_ml, hml, fun α => ?_, ?_⟩
        · rw [← hev_ml α]
          have hsub0 := congrArg (MvPolynomial.eval (boolAssign R α)) hstep_eq
          rw [map_sub, map_mul, eval_boolAxiom α v, mul_zero] at hsub0
          exact sub_eq_zero.mp hsub0
        · have htel : MvPolynomial.monomial μ c - MvPolynomial.monomial μ_ml c =
              (MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c) +
              (MvPolynomial.monomial μ' c - MvPolynomial.monomial μ_ml c) := by ring
          rw [htel]
          exact nsDerives_add hstep_der
            (nsDerives_mono (max_le_max_right 2 hsum_le) hder_ml)
  have hsum_ml : ∀ s : Finset (Fin n →₀ Nat),
      (∀ μ ∈ s, (μ.sum fun _ e => e) ≤ polyDeg q) →
      ∃ r : MvPolynomial (Fin n) R,
        (∀ μ ∈ r.support, ∀ v, μ v ≤ 1) ∧
        (∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) r =
          MvPolynomial.eval (boolAssign R α) (∑ μ ∈ s, MvPolynomial.monomial μ (q.coeff μ))) ∧
        NSDerivesAtDeg R axioms (max (polyDeg q) 2)
          ((∑ μ ∈ s, MvPolynomial.monomial μ (q.coeff μ)) - r) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
        exact ⟨0, fun _ h => by simp at h, fun _ => by simp, by simpa using nsDerives_zero axioms _⟩
    | @insert μ t hμ ih =>
        obtain ⟨r_t, hml_t, hev_t, hder_t⟩ := ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν)
        obtain ⟨μ_ml, hml_μ, hev_μ, hder_μ⟩ := hclamp_mono μ (q.coeff μ)
        refine ⟨MvPolynomial.monomial μ_ml (q.coeff μ) + r_t, ?_, ?_, ?_⟩
        · intro ν hν v
          rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
          · have heq : ν = μ_ml := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
            subst heq; exact hml_μ v
          · exact hml_t ν h2 v
        · intro α; rw [Finset.sum_insert hμ, map_add, map_add, hev_μ α, hev_t α]
        · rw [Finset.sum_insert hμ]
          have htel : MvPolynomial.monomial μ (q.coeff μ) +
              (∑ x ∈ t, MvPolynomial.monomial x (q.coeff x)) -
              (MvPolynomial.monomial μ_ml (q.coeff μ) + r_t) =
              (MvPolynomial.monomial μ (q.coeff μ) - MvPolynomial.monomial μ_ml (q.coeff μ)) +
              ((∑ x ∈ t, MvPolynomial.monomial x (q.coeff x)) - r_t) := by ring
          rw [htel]
          exact nsDerives_add
            (nsDerives_mono (max_le_max_right 2 (hs μ (Finset.mem_insert_self μ t))) hder_μ) hder_t
  obtain ⟨r, hml, hev_r, hder_r⟩ := hsum_ml q.support fun μ hμ =>
    Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  rw [← MvPolynomial.as_sum q] at hev_r hder_r
  have hr0 : r = 0 := by
    by_contra hne
    have hne_supp : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨μ₀, hμ₀_in, hμ₀_min⟩ :=
      Finset.exists_min_image r.support (fun μ => μ.support.card) hne_supp
    let α : Fin n → Bool := fun v => decide (μ₀ v = 1)
    have hev0 : MvPolynomial.eval (boolAssign R α) r = 0 := by rw [hev_r α, hzero α]
    have hcoeff_eq : MvPolynomial.eval (boolAssign R α) r = r.coeff μ₀ := by
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single μ₀]
      · have hprod1 : (∏ v : Fin n, boolAssign R α v ^ μ₀ v) = 1 :=
          Finset.prod_eq_one fun v _ => by
            by_cases hv : v ∈ μ₀.support
            · have hv1 : μ₀ v = 1 := by
                have hle := hml μ₀ hμ₀_in v
                have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
                omega
              simp [boolAssign, α, hv1]
            · simp [Finsupp.notMem_support_iff.mp hv]
        rw [hprod1, mul_one]
      · intro ν hν hne_ν
        have hnot_sub : ¬ (ν.support ⊆ μ₀.support) := by
          intro hsub
          have hmin := hμ₀_min ν hν
          have hsupp_eq : ν.support = μ₀.support :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          apply hne_ν; ext v
          by_cases hv : v ∈ μ₀.support
          · have hv_ν : v ∈ ν.support := hsupp_eq ▸ hv
            have h1 := hml μ₀ hμ₀_in v; have h2 := hml ν hν v
            have hp1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hp2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_ν)
            omega
          · have hv_ν : v ∉ ν.support := hsupp_eq ▸ hv
            rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hv_ν]
        obtain ⟨v, hv_ν, hv_nμ⟩ := Finset.not_subset.mp hnot_sub
        have hv0 : μ₀ v = 0 := Finsupp.notMem_support_iff.mp hv_nμ
        have hv1 : ν v = 1 := by
          have hle := hml ν hν v
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_ν)
          omega
        have hprod0 : (∏ u : Fin n, boolAssign R α u ^ ν u) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by simp [boolAssign, α, hv0, hv1])
        rw [hprod0, mul_zero]
      · intro h; exact absurd hμ₀_in h
    rw [hcoeff_eq] at hev0
    exact MvPolynomial.mem_support_iff.mp hμ₀_in hev0
  rw [hr0, sub_zero] at hder_r
  exact hder_r

/-- **Degree-Bounded `NS` Polynomial Substitution Theorem (`ns_subst_deg_le`):**
given `P : Fin N_big → MvPolynomial (Fin N_0) R` with `∀ u, polyDeg (P u) ≤ B`, if every axiom
`f ∈ axioms_big` maps under `MvPolynomial.bind₁ P` to an `NS`-derivable polynomial from `axioms_0`
at degree `≤ D_ax` and every `P u ^ 2 - P u` is `NS`-derivable at degree `≤ D_bool`, then every
`π : AlgNSRefutation R axioms_big` translates into `π' : AlgNSRefutation R axioms_0` of degree
`≤ B * π.deg + max D_ax D_bool`. -/
theorem ns_subst_deg_le {R : Type} [CommRing R] {N_big N_0 B D_ax D_bool : Nat}
    {axioms_big : List (MvPolynomial (Fin N_big) R)}
    {axioms_0 : List (MvPolynomial (Fin N_0) R)}
    (P : Fin N_big → MvPolynomial (Fin N_0) R)
    (hB : ∀ u, polyDeg (P u) ≤ B)
    (hax : ∀ f ∈ axioms_big, NSDerivesAtDeg R axioms_0 D_ax (MvPolynomial.bind₁ P f))
    (hbool : ∀ u : Fin N_big, NSDerivesAtDeg R axioms_0 D_bool (P u ^ 2 - P u))
    (π : AlgNSRefutation R axioms_big) :
    ∃ π' : AlgNSRefutation R axioms_0,
      π'.deg ≤ B * π.deg + max D_ax D_bool := by
  rw [algNSRefutation_iff_nsDerives_one]
  have h1 := congrArg (MvPolynomial.bind₁ P) π.sum_eq_one
  rw [map_add, map_sum, map_sum, map_one] at h1
  rw [← h1]
  have hBsup : (Finset.univ.sup fun u : Fin N_big => polyDeg (P u)) ≤ B :=
    Finset.sup_le fun u _ => hB u
  refine nsDerives_add (nsDerives_sum Finset.univ _ fun j _ => ?_)
    (nsDerives_sum Finset.univ _ fun i _ => ?_)
  · rw [map_mul]
    let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases hz : p = 0 ∨ axioms_big[j.val] = 0
    · rcases hz with hp0 | hf0
      · change NSDerivesAtDeg R axioms_0 _ (MvPolynomial.bind₁ P p * _)
        rw [hp0, map_zero, zero_mul]; exact nsDerives_zero axioms_0 _
      · rw [hf0, map_zero, mul_zero]; exact nsDerives_zero axioms_0 _
    · have hle_pi : polyDeg p + polyDeg axioms_big[j.val] ≤ π.deg := by
        let g : Fin axioms_big.length → Nat := fun j' =>
          let q := π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)
          if q = 0 ∨ axioms_big[j'.val] = 0 then 0 else polyDeg q + polyDeg axioms_big[j'.val]
        have h1 : g j ≤ Finset.univ.sup g := Finset.le_sup (f := g) (Finset.mem_univ j)
        have h2 : g j ≤ π.deg := Nat.le_trans h1 (Nat.le_max_left _ _)
        simpa [g, p, hz] using h2
      have hbp : polyDeg (MvPolynomial.bind₁ P p) ≤ B * π.deg := by
        have hbind := polyDeg_bind₁_le P p
        calc polyDeg (MvPolynomial.bind₁ P p)
            ≤ polyDeg p * Finset.univ.sup (fun u => polyDeg (P u)) := hbind
          _ ≤ π.deg * B := Nat.mul_le_mul (by omega) hBsup
          _ = B * π.deg := Nat.mul_comm _ _
      exact nsDerives_mono (by omega)
        (nsDerives_mul_poly (MvPolynomial.bind₁ P p) (hax _ (List.getElem_mem j.isLt)))
  · rw [map_mul, map_sub, map_pow, MvPolynomial.bind₁_X_right]
    by_cases hz : π.boolPolys i = 0
    · rw [hz, map_zero, zero_mul]; exact nsDerives_zero axioms_0 _
    · have hle_pi : polyDeg (π.boolPolys i) + 2 ≤ π.deg := by
        let g : Fin N_big → Nat := fun i' =>
          if π.boolPolys i' = 0 then 0 else polyDeg (π.boolPolys i') + 2
        have h1 : g i ≤ Finset.univ.sup g := Finset.le_sup (f := g) (Finset.mem_univ i)
        have h2 : g i ≤ π.deg := Nat.le_trans h1 (Nat.le_max_right _ _)
        simpa [g, hz] using h2
      have hbp : polyDeg (MvPolynomial.bind₁ P (π.boolPolys i)) ≤ B * π.deg := by
        have hbind := polyDeg_bind₁_le P (π.boolPolys i)
        calc polyDeg (MvPolynomial.bind₁ P (π.boolPolys i))
            ≤ polyDeg (π.boolPolys i) * Finset.univ.sup (fun u => polyDeg (P u)) := hbind
          _ ≤ π.deg * B := Nat.mul_le_mul (by omega) hBsup
          _ = B * π.deg := Nat.mul_comm _ _
      exact nsDerives_mono (by omega)
        (nsDerives_mul_poly (MvPolynomial.bind₁ P (π.boolPolys i)) (hbool i))

/-- Every `NSDerivesAtDeg R axioms d q` automatically yields `PCDerivesAtDeg R axioms d q`. -/
theorem pcDerives_of_nsDerives {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {q : MvPolynomial (Fin n) R}
    (h : NSDerivesAtDeg R axioms d q) : PCDerivesAtDeg R axioms d q := by
  obtain ⟨axP, hl, bP, hsum, hax, hb⟩ := h
  have hpc_zero : PCDerivesAtDeg R axioms d 0 := by
    refine ⟨[.lincomb 0 0 0 0], by simp [pcLines, pcLinesAux, pcEvalStep], fun p hp => ?_⟩
    simp only [pcLines, pcLinesAux, pcEvalStep, zero_smul, add_zero, List.nil_append,
      List.mem_singleton] at hp
    subst hp; simp [polyDeg]
  have hpc_add : ∀ {p₁ p₂ : MvPolynomial (Fin n) R},
      PCDerivesAtDeg R axioms d p₁ → PCDerivesAtDeg R axioms d p₂ →
      PCDerivesAtDeg R axioms d (p₁ + p₂) := by
    intro p₁ p₂ ⟨s₁, hl₁, hd₁⟩ ⟨s₂, hl₂, hd₂⟩
    let shift : Nat → PCStep R n → PCStep R n := fun off s =>
      match s with
      | .axiomStep j => .axiomStep j
      | .boolStep i => .boolStep i
      | .lincomb a i₁ b i₂ => .lincomb a (i₁ + off) b (i₂ + off)
      | .mulVar i v => .mulVar (i + off) v
    have hpc_app : ∀ acc (a b : List (PCStep R n)),
        pcLinesAux axioms acc (a ++ b) = pcLinesAux axioms (pcLinesAux axioms acc a) b := by
      intro acc a b; induction a generalizing acc with
      | nil => rfl
      | cons s ss ih => exact ih _
    have hpc_shift : ∀ pref (ss : List (PCStep R n)) acc,
        pcLinesAux axioms (pref ++ acc) (ss.map (shift pref.length)) =
          pref ++ pcLinesAux axioms acc ss := by
      intro pref ss; induction ss with
      | nil => intro acc; rfl
      | cons s rest ih =>
          intro acc
          rw [List.map_cons, pcLinesAux, pcLinesAux]
          have hst : pcEvalStep axioms (pref ++ acc) (shift pref.length s) =
              pcEvalStep axioms acc s := by
            cases s with
            | axiomStep _ => rfl
            | boolStep _ => rfl
            | lincomb a i₁ b i₂ =>
                dsimp only [shift, pcEvalStep]
                have hg : ∀ k, (pref ++ acc).getD (k + pref.length) 0 = acc.getD k 0 := fun k => by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
                rw [hg i₁, hg i₂]
            | mulVar i v =>
                dsimp only [shift, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
          rw [hst, List.append_assoc]; exact ih _
    let L₁ := pcLines axioms s₁
    let L₂ := pcLines axioms s₂
    have hget : ∀ {l : List (MvPolynomial (Fin n) R)} {x : MvPolynomial (Fin n) R},
        l.getLast? = some x → 0 < l.length ∧ l.getD (l.length - 1) 0 = x := by
      intro l x hgl
      cases l with
      | nil => simp at hgl
      | cons a rest =>
          refine ⟨Nat.succ_pos _, ?_⟩
          have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
          rw [List.getLast?_eq_some_getLast hne] at hgl
          injection hgl with hlast
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            ← List.getLast_eq_getElem hne]
          exact hlast
    obtain ⟨hL1_pos, hL1_last⟩ := hget hl₁
    obtain ⟨_, hL2_last⟩ := hget hl₂
    let comb := s₁ ++ s₂.map (shift L₁.length) ++
      [.lincomb 1 (L₁.length - 1) 1 (L₁.length + (L₂.length - 1))]
    have hpre : pcLines axioms (s₁ ++ s₂.map (shift L₁.length)) = L₁ ++ L₂ := by
      dsimp only [pcLines, L₁, L₂]
      rw [hpc_app]
      have h := hpc_shift (pcLinesAux axioms [] s₁) s₂ []
      rw [List.append_nil] at h; exact h
    have hg1 : (L₁ ++ L₂).getD (L₁.length - 1) 0 = p₁ := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (Nat.sub_lt hL1_pos Nat.zero_lt_one),
        ← List.getD_eq_getElem?_getD]; exact hL1_last
    have hg2 : (L₁ ++ L₂).getD (L₁.length + (L₂.length - 1)) 0 = p₂ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]; exact hL2_last
    have hlines : pcLines axioms comb = (L₁ ++ L₂) ++ [p₁ + p₂] := by
      dsimp only [pcLines, comb]
      rw [hpc_app]
      change pcLinesAux axioms (pcLines axioms (s₁ ++ s₂.map (shift L₁.length))) _ = _
      rw [hpre]; simp only [pcLinesAux, pcEvalStep, hg1, hg2, one_smul]
    refine ⟨comb, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
    rw [hlines] at hr
    rcases List.mem_append.mp hr with h12 | hlast
    · rcases List.mem_append.mp h12 with hL1 | hL2
      · exact hd₁ r hL1
      · exact hd₂ r hL2
    · obtain rfl := List.mem_singleton.mp hlast
      have hd1 := hd₁ p₁ (List.mem_of_getLast? hl₁)
      have hd2 := hd₂ p₂ (List.mem_of_getLast? hl₂)
      have ha := MvPolynomial.totalDegree_add p₁ p₂
      dsimp only [polyDeg] at hd1 hd2 ⊢; omega
  have hpc_smul : ∀ (c : R) {p : MvPolynomial (Fin n) R},
      PCDerivesAtDeg R axioms d p → PCDerivesAtDeg R axioms d (c • p) := by
    intro c p ⟨s, hl, hd⟩
    have hpc_app : ∀ acc (a b : List (PCStep R n)),
        pcLinesAux axioms acc (a ++ b) = pcLinesAux axioms (pcLinesAux axioms acc a) b := by
      intro acc a b; induction a generalizing acc with
      | nil => rfl
      | cons st ss ih => exact ih _
    let L := pcLines axioms s
    have hL_last : L.getD (L.length - 1) 0 = p := by
      have hl' : L.getLast? = some p := hl
      cases hL : L with
      | nil => rw [hL] at hl'; simp at hl'
      | cons a rest =>
          have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
          rw [hL, List.getLast?_eq_some_getLast hne] at hl'
          injection hl' with hlast
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            ← List.getLast_eq_getElem hne]
          exact hlast
    let steps := s ++ [.lincomb c (L.length - 1) 0 0]
    have hlines : pcLines axioms steps = L ++ [c • p] := by
      dsimp only [pcLines, steps]; rw [hpc_app]
      change pcLinesAux axioms L _ = _
      simp only [pcLinesAux, pcEvalStep, hL_last, zero_smul, add_zero]
    refine ⟨steps, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
    rw [hlines] at hr
    rcases List.mem_append.mp hr with hL' | hlast
    · exact hd r hL'
    · obtain rfl := List.mem_singleton.mp hlast
      have hdp := hd p (List.mem_of_getLast? hl)
      have hs := MvPolynomial.totalDegree_smul_le c p
      dsimp only [polyDeg] at hdp ⊢; omega
  have hpc_mulX : ∀ (v : Fin n) {p : MvPolynomial (Fin n) R},
      polyDeg (MvPolynomial.X v * p) ≤ d →
      PCDerivesAtDeg R axioms d p → PCDerivesAtDeg R axioms d (MvPolynomial.X v * p) := by
    intro v p hdeg ⟨s, hl, hd⟩
    have hpc_app : ∀ acc (a b : List (PCStep R n)),
        pcLinesAux axioms acc (a ++ b) = pcLinesAux axioms (pcLinesAux axioms acc a) b := by
      intro acc a b; induction a generalizing acc with
      | nil => rfl
      | cons st ss ih => exact ih _
    let L := pcLines axioms s
    have hL_last : L.getD (L.length - 1) 0 = p := by
      have hl' : L.getLast? = some p := hl
      cases hL : L with
      | nil => rw [hL] at hl'; simp at hl'
      | cons a rest =>
          have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
          rw [hL, List.getLast?_eq_some_getLast hne] at hl'
          injection hl' with hlast
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            ← List.getLast_eq_getElem hne]
          exact hlast
    let steps := s ++ [.mulVar (L.length - 1) v]
    have hlines : pcLines axioms steps = L ++ [MvPolynomial.X v * p] := by
      dsimp only [pcLines, steps]; rw [hpc_app]
      change pcLinesAux axioms L _ = _
      simp only [pcLinesAux, pcEvalStep, hL_last]
    refine ⟨steps, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
    rw [hlines] at hr
    rcases List.mem_append.mp hr with hL' | hlast
    · exact hd r hL'
    · obtain rfl := List.mem_singleton.mp hlast; exact hdeg
  have hpc_mul_mono : ∀ (μ : Fin n →₀ Nat) (c : R) {p : MvPolynomial (Fin n) R},
      (μ.sum fun _ e => e) + polyDeg p ≤ d →
      PCDerivesAtDeg R axioms d p →
      PCDerivesAtDeg R axioms d (MvPolynomial.monomial μ c * p) := by
    intro μ c p hdeg hp
    induction hk : μ.sum (fun _ e => e) generalizing μ p with
    | zero =>
        have hμ0 : μ = 0 := by
          ext v; by_contra hne
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
          have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr hne
          have hle := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hmem
          change μ v ≤ μ.sum (fun _ e => e) at hle; omega
        subst hμ0
        have hm : MvPolynomial.monomial (0 : Fin n →₀ Nat) c * p = c • p := by
          have h0 : MvPolynomial.monomial (0 : Fin n →₀ Nat) c = MvPolynomial.C c := by
            ext ν; simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, eq_comm]
          rw [h0, MvPolynomial.C_mul']
        rw [hm]; exact hpc_smul c hp
    | succ k ih =>
        have hex : ∃ v : Fin n, 0 < μ v := by
          by_contra hall; push Not at hall
          have hμ0 : μ = 0 := by ext v; exact Nat.eq_zero_of_le_zero (hall v)
          rw [hμ0] at hk; simp at hk
        obtain ⟨v, hv⟩ := hex
        let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
        have hμ_eq : μ = Finsupp.single v 1 + μ' := by
          ext u; dsimp only [μ']; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply]
          by_cases huv : v = u
          · subst huv; simp; omega
          · simp [huv]
        have hsum' : μ'.sum (fun _ e => e) = k := by
          have hadd := Finsupp.sum_add_index' (f := Finsupp.single v 1) (g := μ')
            (h := fun (_ : Fin n) (e : Nat) => e) (fun _ => rfl) (fun _ _ _ => rfl)
          rw [← hμ_eq, hk, Finsupp.sum_single_index rfl] at hadd; omega
        have hXdeg : polyDeg (MvPolynomial.X v * p) ≤ polyDeg p + 1 := by
          have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) p
          have h2 := polyDeg_X_le (R := R) v; dsimp only [polyDeg] at h2 ⊢; omega
        have hXp := hpc_mulX v (by omega) hp
        have hrec := ih μ' (by omega) hXp hsum'
        have hmeq : MvPolynomial.monomial μ c * p =
            MvPolynomial.monomial μ' c * (MvPolynomial.X v * p) := by
          have hm1 : MvPolynomial.monomial μ c = MvPolynomial.monomial μ' c * MvPolynomial.X v := by
            rw [hμ_eq, add_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hm1, mul_assoc]
        rw [hmeq]; exact hrec
  have hpc_mul_poly : ∀ (r : MvPolynomial (Fin n) R) {p : MvPolynomial (Fin n) R},
      polyDeg r + polyDeg p ≤ d → PCDerivesAtDeg R axioms d p →
      PCDerivesAtDeg R axioms d (r * p) := by
    intro r p hdeg hp
    rw [MvPolynomial.as_sum r, Finset.sum_mul]
    suffices hfin : ∀ s : Finset (Fin n →₀ Nat),
        (∀ μ ∈ s, (μ.sum fun _ e => e) ≤ polyDeg r) →
        PCDerivesAtDeg R axioms d (∑ μ ∈ s, MvPolynomial.monomial μ (r.coeff μ) * p) from
      hfin r.support fun μ hμ =>
        Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
    intro s hs
    induction s using Finset.induction with
    | empty => simpa using hpc_zero
    | @insert μ t hμ ih =>
        rw [Finset.sum_insert hμ]
        exact hpc_add (hpc_mul_mono μ (r.coeff μ) (by have := hs μ (Finset.mem_insert_self _ _); omega) hp)
          (ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν))
  have hpc_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R),
      (∀ i ∈ s, PCDerivesAtDeg R axioms d (f i)) →
      PCDerivesAtDeg R axioms d (∑ i ∈ s, f i) := by
    intro ι s f hf
    induction s using Finset.induction with
    | empty => simpa using hpc_zero
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact hpc_add (hf a (Finset.mem_insert_self _ _))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  rw [← hsum]
  refine hpc_add (hpc_sum Finset.univ _ fun j _ => ?_) (hpc_sum Finset.univ _ fun i _ => ?_)
  · rcases hax j with hp0 | hf0 | hdeg
    · rw [hp0, zero_mul]; exact hpc_zero
    · rw [hf0, mul_zero]; exact hpc_zero
    · refine hpc_mul_poly _ hdeg ⟨[.axiomStep j.val], ?_, fun p hp => ?_⟩
      · simp [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem j.isLt]
      · simp only [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem j.isLt, Option.getD_some, List.nil_append,
          List.mem_singleton] at hp
        subst hp; omega
  · rcases hb i with hb0 | hdeg
    · rw [hb0, zero_mul]; exact hpc_zero
    · have hbd : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
        dsimp only [polyDeg]; rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · have h1 := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
          have h2 := polyDeg_X_le (R := R) i; dsimp only [polyDeg] at h2; omega
        · have h2 := polyDeg_X_le (R := R) i
          rw [← polyDeg_neg] at h2; dsimp only [polyDeg] at h2; omega
      refine hpc_mul_poly _ (by omega) ⟨[.boolStep i], by simp [pcLines, pcLinesAux, pcEvalStep],
        fun p hp => ?_⟩
      simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.mem_singleton] at hp
      subst hp; omega

/-- Helper: product of `(1 - X_{f a})` over a nodup list equals `1 - ∑ X_{f a}` modulo
pairwise products `X_{f a} * X_{f b}` in Nullstellensatz degree `≤ max 2 as.length`. -/
private theorem prod_one_sub_add_sum_sub_one_ns {R α : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (f : α → Fin n)
    (hexcl : ∀ i j, i ≠ j →
      NSDerivesAtDeg R axioms 2 (MvPolynomial.X (f i) * MvPolynomial.X (f j))) :
    ∀ (as : List α), as.Nodup →
      NSDerivesAtDeg R axioms (max 2 as.length)
        ((as.map fun a => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X (f a)).prod -
          (1 - (as.map fun a => (MvPolynomial.X (f a) : MvPolynomial (Fin n) R)).sum))
  | [], _ => by
      simp only [List.map_nil, List.prod_nil, List.sum_nil, sub_zero, sub_self]
      exact nsDerives_zero _ _
  | [a], _ => by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, sub_self]
      exact nsDerives_zero _ _
  | [a, b], hnd => by
      have hab : a ≠ b := by
        obtain ⟨ha_nin, _⟩ := List.nodup_cons.mp hnd
        intro heq; subst heq; exact ha_nin List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero]
      have hid : ((1 : MvPolynomial (Fin n) R) - MvPolynomial.X (f a)) *
          (1 - MvPolynomial.X (f b)) - (1 - (MvPolynomial.X (f a) + MvPolynomial.X (f b))) =
          MvPolynomial.X (f a) * MvPolynomial.X (f b) := by ring
      rw [hid]; exact hexcl a b hab
  | a :: b :: c :: rest, hnd => by
      obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have ih := prod_one_sub_add_sum_sub_one_ns (R := R) axioms f hexcl (b :: c :: rest) hrest_nd
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      let P := ((b :: c :: rest).map fun u =>
        (1 : MvPolynomial (Fin n) R) - MvPolynomial.X (f u)).prod
      let S := ((b :: c :: rest).map fun u => (MvPolynomial.X (f u) : MvPolynomial (Fin n) R)).sum
      let Xa : MvPolynomial (Fin n) R := MvPolynomial.X (f a)
      have hid : (1 - Xa) * P - (1 - (Xa + S)) = (1 - Xa) * (P - (1 - S)) + Xa * S := by ring
      change NSDerivesAtDeg R axioms _ ((1 - Xa) * P - (1 - (Xa + S)))
      rw [hid]
      have hdeg1 : polyDeg (1 - Xa) ≤ 1 := by
        dsimp only [polyDeg, Xa]; rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        have h := polyDeg_X_le (R := R) (f a)
        rw [← polyDeg_neg] at h; exact h
      have hlen : polyDeg (1 - Xa) + max 2 (b :: c :: rest).length ≤
          max 2 (a :: b :: c :: rest).length := by
        simp only [List.length_cons]; omega
      have hterm1 : NSDerivesAtDeg R axioms (max 2 (a :: b :: c :: rest).length)
          ((1 - Xa) * (P - (1 - S))) :=
        nsDerives_mono hlen (nsDerives_mul_poly (1 - Xa) ih)
      have hterm2 : NSDerivesAtDeg R axioms (max 2 (a :: b :: c :: rest).length) (Xa * S) := by
        have hgo : ∀ (bs : List α), (∀ u ∈ bs, a ≠ u) →
            NSDerivesAtDeg R axioms 2
              (Xa * (bs.map fun u => (MvPolynomial.X (f u) : MvPolynomial (Fin n) R)).sum) := by
          intro bs hbs
          induction bs with
          | nil => simp only [List.map_nil, List.sum_nil, mul_zero]; exact nsDerives_zero _ _
          | cons u bs' ihb =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              exact nsDerives_add (hexcl a u (hbs u List.mem_cons_self))
                (ihb fun w hw => hbs w (List.mem_cons_of_mem _ hw))
        exact nsDerives_mono (le_max_left _ _)
          (hgo (b :: c :: rest) fun u hu heq => ha_nin (heq ▸ hu))
      exact nsDerives_add hterm1 hterm2

/-- **Constant-Degree `NS`/`PC` Equivalence between `cspPolySys R A B` and `cspCNF A B`
(`cspPolySys_iff_cspCNF_ns_pc`):**
1. Every `clausePoly R c` (`c ∈ cspCNF A B`) is `NS`- and `PC`-derivable from `cspPolySys R A B`
   at degree `≤ max (max B.dom 2) σ.maxArity`.
2. Every `f ∈ cspPolySys R A B` is `NS`- and `PC`-derivable from
   `(cspCNF A B).map (clausePoly R)` at degree `≤ max (max B.dom 2) σ.maxArity`. -/
theorem cspPolySys_iff_cspCNF_ns_pc (R : Type) [CommRing R] {σ : RelSig}
    (A B : RelStruct σ) :
    let D := max (max B.dom 2) σ.maxArity
    (∀ c ∈ cspCNF A B,
      NSDerivesAtDeg R (cspPolySys R A B) D (clausePoly R c) ∧
      PCDerivesAtDeg R (cspPolySys R A B) D (clausePoly R c)) ∧
    (∀ f ∈ cspPolySys R A B,
      NSDerivesAtDeg R ((cspCNF A B).map (clausePoly R)) D f ∧
      PCDerivesAtDeg R ((cspCNF A B).map (clausePoly R)) D f) := by
  intro D
  have h1 : ∀ c ∈ cspCNF A B, NSDerivesAtDeg R (cspPolySys R A B) D (clausePoly R c) := by
    intro c hc
    dsimp only [cspCNF] at hc
    rcases List.mem_append.mp hc with h12 | hrel
    · rcases List.mem_append.mp h12 with hdom | huniq
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
        have hcp : clausePoly R (domainClause A B v) =
            ((List.finRange B.dom).map fun a =>
              (1 : MvPolynomial (Fin (A.dom * B.dom)) R) - MvPolynomial.X (cspVar A B v a)).prod := by
          dsimp only [clausePoly, domainClause]
          rw [List.map_map]; congr 1
        rw [hcp]
        have hstep := prod_one_sub_add_sum_sub_one_ns (R := R) (cspPolySys R A B)
          (cspVar A B v)
          (fun a₁ a₂ hne => nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B v hne)
            (polyDeg_exclPoly_le R A B v a₁ a₂))
          (List.finRange B.dom) (List.nodup_finRange B.dom)
        rw [List.length_finRange] at hstep
        have hsum_eq : ((List.finRange B.dom).map fun a =>
            (MvPolynomial.X (cspVar A B v a) : MvPolynomial _ R)).sum =
            ∑ a : Fin B.dom, MvPolynomial.X (cspVar A B v a) :=
          (Fin.sum_univ_def _).symm
        have hdom_neg : NSDerivesAtDeg R (cspPolySys R A B) D
            (1 - ((List.finRange B.dom).map fun a =>
              (MvPolynomial.X (cspVar A B v a) : MvPolynomial _ R)).sum) := by
          rw [hsum_eq]
          have heq : (1 : MvPolynomial _ R) - ∑ a : Fin B.dom, MvPolynomial.X (cspVar A B v a) =
              -(domainPoly R A B v) := by dsimp only [domainPoly]; ring
          rw [heq]
          exact nsDerives_neg (nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A B v)
            (le_trans (polyDeg_domainPoly_le R A B v) (by omega)))
        have hadd := nsDerives_add (nsDerives_mono (by omega) hstep) hdom_neg
        simpa using hadd
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq
        obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
        obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
        split_ifs at ha₂ with hlt
        injection ha₂ with hceq; subst hceq
        have hne : a₁ ≠ a₂ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
        have hcp : clausePoly R (uniqClause A B v a₁ a₂) = exclPoly R A B v a₁ a₂ := by
          simp [clausePoly, uniqClause, litPoly, exclPoly]
        rw [hcp]
        exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B v hne)
          (le_trans (polyDeg_exclPoly_le R A B v a₁ a₂) (by omega))
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
      obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbt
      have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
      have hBb : B.rel r b = false := by
        have h0 := (List.mem_filter.mp hb).2
        cases h2 : B.rel r b <;> simp [h2] at h0 ⊢
      have hcp : clausePoly R (relForbidClause A B r t b) = relForbidPoly R A B r t b := by
        dsimp only [clausePoly, relForbidClause, relForbidPoly]
        rw [List.map_map]; exact (Fin.prod_univ_def _).symm
      rw [hcp]
      exact nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B r t b hAt hBb)
        (le_trans (polyDeg_relForbidPoly_le R A B r t b)
          (le_trans (σ.arity_le_maxArity r) (le_max_right _ _)))
  have h2 : ∀ f ∈ cspPolySys R A B,
      NSDerivesAtDeg R ((cspCNF A B).map (clausePoly R)) D f := by
    intro f hf
    have hexcl_der : ∀ (v : Fin A.dom) (a₁ a₂ : Fin B.dom), a₁ ≠ a₂ →
        NSDerivesAtDeg R ((cspCNF A B).map (clausePoly R)) 2 (exclPoly R A B v a₁ a₂) := by
      intro v a₁ a₂ hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hcp : clausePoly R (uniqClause A B v a₁ a₂) = exclPoly R A B v a₁ a₂ := by
          simp [clausePoly, uniqClause, litPoly, exclPoly]
        rw [← hcp]
        exact nsDerives_axiom_mem (List.mem_map.mpr ⟨_, uniqClause_mem_cspCNF A B v hlt, rfl⟩)
          (by rw [hcp]; exact polyDeg_exclPoly_le R A B v a₁ a₂)
      · have hcp : clausePoly R (uniqClause A B v a₂ a₁) = exclPoly R A B v a₁ a₂ := by
          simp [clausePoly, uniqClause, litPoly, exclPoly, mul_comm]
        rw [← hcp]
        exact nsDerives_axiom_mem (List.mem_map.mpr ⟨_, uniqClause_mem_cspCNF A B v hgt, rfl⟩)
          (by rw [hcp]; exact polyDeg_exclPoly_le R A B v a₁ a₂)
    dsimp only [cspPolySys] at hf
    rcases List.mem_append.mp hf with h12 | hrel
    · rcases List.mem_append.mp h12 with hdom | hexcl
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
        have hstep := prod_one_sub_add_sum_sub_one_ns (R := R)
          ((cspCNF A B).map (clausePoly R)) (cspVar A B v)
          (fun a₁ a₂ hne => hexcl_der v a₁ a₂ hne)
          (List.finRange B.dom) (List.nodup_finRange B.dom)
        rw [List.length_finRange] at hstep
        have hdom_ax : NSDerivesAtDeg R ((cspCNF A B).map (clausePoly R)) D
            (clausePoly R (domainClause A B v)) :=
          nsDerives_axiom_mem (List.mem_map.mpr ⟨_, domainClause_mem_cspCNF A B v, rfl⟩)
            (le_trans (polyDeg_clausePoly_le R _) (by
              dsimp only [domainClause]; rw [List.length_map, List.length_finRange]; omega))
        have hcp : clausePoly R (domainClause A B v) =
            ((List.finRange B.dom).map fun a =>
              (1 : MvPolynomial (Fin (A.dom * B.dom)) R) - MvPolynomial.X (cspVar A B v a)).prod := by
          dsimp only [clausePoly, domainClause]; rw [List.map_map]; congr 1
        have hsum_eq : ((List.finRange B.dom).map fun a =>
            (MvPolynomial.X (cspVar A B v a) : MvPolynomial _ R)).sum =
            ∑ a : Fin B.dom, MvPolynomial.X (cspVar A B v a) :=
          (Fin.sum_univ_def _).symm
        have hsub := nsDerives_sub (nsDerives_mono (by omega) hstep) (hcp ▸ hdom_ax)
        have heq : ((List.finRange B.dom).map fun a =>
              (1 : MvPolynomial (Fin (A.dom * B.dom)) R) - MvPolynomial.X (cspVar A B v a)).prod -
            (1 - ((List.finRange B.dom).map fun a =>
              (MvPolynomial.X (cspVar A B v a) : MvPolynomial _ R)).sum) -
            ((List.finRange B.dom).map fun a =>
              (1 : MvPolynomial (Fin (A.dom * B.dom)) R) - MvPolynomial.X (cspVar A B v a)).prod =
            domainPoly R A B v := by
          rw [hsum_eq]; dsimp only [domainPoly]; ring
        rwa [heq] at hsub
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hexcl
        obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
        obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
        split_ifs at ha₂ with hne
        injection ha₂ with hfeq; subst hfeq
        exact nsDerives_mono (by omega) (hexcl_der v a₁ a₂ hne)
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
      obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbt
      have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
      have hBb : B.rel r b = false := by
        have h0 := (List.mem_filter.mp hb).2
        cases h2 : B.rel r b <;> simp [h2] at h0 ⊢
      have hcp : clausePoly R (relForbidClause A B r t b) = relForbidPoly R A B r t b := by
        dsimp only [clausePoly, relForbidClause, relForbidPoly]
        rw [List.map_map]; exact (Fin.prod_univ_def _).symm
      rw [← hcp]
      exact nsDerives_axiom_mem
        (List.mem_map.mpr ⟨_, relForbidClause_mem_cspCNF A B r t b hAt hBb, rfl⟩)
        (by
          rw [hcp]
          exact le_trans (polyDeg_relForbidPoly_le R A B r t b)
            (le_trans (σ.arity_le_maxArity r) (le_max_right _ _)))
  exact ⟨fun c hc => ⟨h1 c hc, pcDerives_of_nsDerives (h1 c hc)⟩,
         fun f hf => ⟨h2 f hf, pcDerives_of_nsDerives (h2 f hf)⟩⟩

/-! ### Bounded-Degree & Bounded-Width Proof-Complexity Reductions (`PolyRed`, `CNFWidthRed`, `SARankRed`) -/

/-- A **degree-bounded polynomial reduction** `PolyRed R m c axioms₁ axioms₂` (Atserias–Ochremiak
2019, Section 3) witnesses that every degree-`d` `NS_R` refutation of `axioms₁` lifts to a
degree-`(m * d + c)` `NS_R` refutation of `axioms₂`, and likewise for `PC_R`. -/
structure PolyRed (R : Type) [CommRing R] (m c : Nat) {n₁ n₂ : Nat}
    (axioms₁ : List (MvPolynomial (Fin n₁) R)) (axioms₂ : List (MvPolynomial (Fin n₂) R)) : Prop where
  -- Nullstellensatz degree lift: `NS` degree `d` on `axioms₁` implies `NS` degree `m * d + c` on `axioms₂`.
  liftNS : ∀ {d : Nat}, (∃ π : AlgNSRefutation R axioms₁, π.deg ≤ d) →
    ∃ π' : AlgNSRefutation R axioms₂, π'.deg ≤ m * d + c
  -- Polynomial Calculus degree lift: `PC` degree `d` on `axioms₁` implies `PC` degree `m * d + c` on `axioms₂`.
  liftPC : ∀ {d : Nat}, (∃ π : PCProof R axioms₁, π.deg ≤ d) →
    ∃ π' : PCProof R axioms₂, π'.deg ≤ m * d + c

/-- Construct a `PolyRed` directly from a degree-`B` polynomial substitution satisfying the
hypotheses of `ns_subst_deg_le` and `pc_subst_deg_le`. -/
theorem polyRed_of_subst (R : Type) [CommRing R] {N_big N_0 B D_ax D_bool : Nat}
    {axioms_big : List (MvPolynomial (Fin N_big) R)}
    {axioms_0 : List (MvPolynomial (Fin N_0) R)}
    (θ : Fin N_big → MvPolynomial (Fin N_0) R)
    (hB : ∀ u, polyDeg (θ u) ≤ B)
    (hax : ∀ p ∈ axioms_big, NSDerivesAtDeg R axioms_0 D_ax (MvPolynomial.bind₁ θ p))
    (hbool : ∀ u, NSDerivesAtDeg R axioms_0 D_bool (θ u ^ 2 - θ u)) :
    PolyRed R B (max D_ax D_bool + B) axioms_big axioms_0 := by
  refine ⟨?_, ?_⟩
  · rintro d ⟨p1, hp1⟩
    obtain ⟨p2, hp2⟩ := ns_subst_deg_le θ hB hax hbool p1
    refine ⟨p2, le_trans hp2 ?_⟩
    have hmul : B * p1.deg ≤ B * d := Nat.mul_le_mul_left B hp1
    omega
  · rintro d ⟨p1, hp1⟩
    have hax_pc : ∀ p ∈ axioms_big, PCDerivesAtDeg R axioms_0 D_ax (MvPolynomial.bind₁ θ p) :=
      fun p hp => pcDerives_of_nsDerives (hax p hp)
    have hbool_pc : ∀ u, PCDerivesAtDeg R axioms_0 D_bool (θ u ^ 2 - θ u) :=
      fun u => pcDerives_of_nsDerives (hbool u)
    obtain ⟨p2, hp2⟩ := pc_subst_deg_le θ hB hax_pc hbool_pc p1
    refine ⟨p2, le_trans hp2 ?_⟩
    have hmul : B * p1.deg ≤ B * d := Nat.mul_le_mul_left B hp1
    omega

/-- Reflexivity of `PolyRed`: every polynomial system reduces to itself with `(m, c) = (1, 0)`. -/
theorem polyRed_refl (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : PolyRed R 1 0 axioms axioms :=
  ⟨fun ⟨p, hp⟩ => ⟨p, by omega⟩, fun ⟨p, hp⟩ => ⟨p, by omega⟩⟩

/-- Transitivity of `PolyRed`: composing `(m₁, c₁)` and `(m₂, c₂)` yields `(m₂ * m₁, m₂ * c₁ + c₂)`. -/
theorem polyRed_trans (R : Type) [CommRing R] {m₁ c₁ m₂ c₂ n₁ n₂ n₃ : Nat}
    {ax₁ : List (MvPolynomial (Fin n₁) R)}
    {ax₂ : List (MvPolynomial (Fin n₂) R)}
    {ax₃ : List (MvPolynomial (Fin n₃) R)}
    (r₁ : PolyRed R m₁ c₁ ax₁ ax₂) (r₂ : PolyRed R m₂ c₂ ax₂ ax₃) :
    PolyRed R (m₂ * m₁) (m₂ * c₁ + c₂) ax₁ ax₃ := by
  refine ⟨?_, ?_⟩
  · intro d h₁
    obtain ⟨p2, hp2⟩ := r₁.liftNS h₁
    obtain ⟨p3, hp3⟩ := r₂.liftNS ⟨p2, hp2⟩
    refine ⟨p3, le_trans hp3 ?_⟩
    have heq : m₂ * (m₁ * d + c₁) + c₂ = m₂ * m₁ * d + (m₂ * c₁ + c₂) := by ring
    omega
  · intro d h₁
    obtain ⟨p2, hp2⟩ := r₁.liftPC h₁
    obtain ⟨p3, hp3⟩ := r₂.liftPC ⟨p2, hp2⟩
    refine ⟨p3, le_trans hp3 ?_⟩
    have heq : m₂ * (m₁ * d + c₁) + c₂ = m₂ * m₁ * d + (m₂ * c₁ + c₂) := by ring
    omega

/-- A **width-bounded Resolution reduction** `CNFWidthRed m c cnf₁ cnf₂`: every `k`-wide narrow
Resolution refutation of `cnf₁` yields an `(m * k + c)`-wide narrow Resolution refutation of
`cnf₂`. -/
structure CNFWidthRed (m c : Nat) {n₁ n₂ : Nat} (cnf₁ : CNF n₁) (cnf₂ : CNF n₂) : Prop where
  -- Resolution width lift via `HasNarrowRes`.
  liftRes : ∀ {k : Nat}, HasNarrowRes cnf₁ k → HasNarrowRes cnf₂ (m * k + c)

/-- Reflexivity of `CNFWidthRed` with `(m, c) = (1, 0)`. -/
theorem cnfWidthRed_refl {n : Nat} (cnf : CNF n) : CNFWidthRed 1 0 cnf cnf :=
  ⟨fun h => by simpa using h⟩

/-- Transitivity of `CNFWidthRed`. -/
theorem cnfWidthRed_trans {m₁ c₁ m₂ c₂ n₁ n₂ n₃ : Nat}
    {cnf₁ : CNF n₁} {cnf₂ : CNF n₂} {cnf₃ : CNF n₃}
    (r₁ : CNFWidthRed m₁ c₁ cnf₁ cnf₂) (r₂ : CNFWidthRed m₂ c₂ cnf₂ cnf₃) :
    CNFWidthRed (m₂ * m₁) (m₂ * c₁ + c₂) cnf₁ cnf₃ :=
  ⟨fun {k} h => by
    have h2 := r₂.liftRes (r₁.liftRes h)
    have heq : m₂ * (m₁ * k + c₁) + c₂ = m₂ * m₁ * k + (m₂ * c₁ + c₂) := by ring
    rwa [heq] at h2⟩

/-- A **rank-bounded Sherali–Adams reduction** `SARankRed m c cnf₁ cnf₂`: every degree-`d`
`SAProof` refutation of `cnf₁` lifts to a degree-`(m * d + c)` `SAProof` refutation of `cnf₂`. -/
structure SARankRed (m c : Nat) {n₁ n₂ : Nat} (cnf₁ : CNF n₁) (cnf₂ : CNF n₂) : Prop where
  -- Sherali–Adams rank lift.
  liftSA : ∀ {d : Nat}, (∃ π : SAProof cnf₁, π.degree ≤ d) →
    ∃ π' : SAProof cnf₂, π'.degree ≤ m * d + c

/-- Reflexivity of `SARankRed` with `(m, c) = (1, 0)`. -/
theorem saRankRed_refl {n : Nat} (cnf : CNF n) : SARankRed 1 0 cnf cnf :=
  ⟨fun ⟨p, hp⟩ => ⟨p, by omega⟩⟩

/-- Transitivity of `SARankRed`. -/
theorem saRankRed_trans {m₁ c₁ m₂ c₂ n₁ n₂ n₃ : Nat}
    {cnf₁ : CNF n₁} {cnf₂ : CNF n₂} {cnf₃ : CNF n₃}
    (r₁ : SARankRed m₁ c₁ cnf₁ cnf₂) (r₂ : SARankRed m₂ c₂ cnf₂ cnf₃) :
    SARankRed (m₂ * m₁) (m₂ * c₁ + c₂) cnf₁ cnf₃ :=
  ⟨fun {d} h => by
    obtain ⟨p2, hp2⟩ := r₁.liftSA h
    obtain ⟨p3, hp3⟩ := r₂.liftSA ⟨p2, hp2⟩
    refine ⟨p3, le_trans hp3 ?_⟩
    have heq : m₂ * (m₁ * d + c₁) + c₂ = m₂ * m₁ * d + (m₂ * c₁ + c₂) := by ring
    omega⟩

/-- Alias for Sherali–Adams linear literal polynomial `x_v` or `1 - x_v`. -/
abbrev saLitPoly {n : Nat} (l : Lit n) : MLPoly n := PNP.SheraliAdamsCore.litPoly l

/-- Alias for Sherali–Adams linear clause polynomial `(∑_{l ∈ c} saLitPoly l) - 1`. -/
abbrev saClausePoly {n : Nat} (c : Clause n) : MLPoly n := PNP.SheraliAdamsCore.clausePoly c

/-! ## Section 5: Sherali–Adams Algebraic Derivation Core (`SADerivesAtDeg`, `SAZeroDerives`) -/

/-- Evaluation of `MLPoly.neg`. -/
theorem mlPoly_eval_neg {n : Nat} (p : MLPoly n) (a : Assignment n) :
    p.neg.eval a = -(p.eval a) := by
  dsimp only [MLPoly.neg]; rw [MLPoly.eval_scale]; ring

/-- Evaluation of `MLPoly.sub`. -/
theorem mlPoly_eval_sub {n : Nat} (p q : MLPoly n) (a : Assignment n) :
    (p.sub q).eval a = p.eval a - q.eval a := by
  dsimp only [MLPoly.sub]; rw [MLPoly.eval_add, mlPoly_eval_neg]; ring

/-- Evaluation of `MLPoly.var`. -/
theorem mlPoly_eval_var {n : Nat} (v : Fin n) (a : Assignment n) :
    (MLPoly.var v).eval a = if a v then 1 else 0 := by
  dsimp only [MLPoly.var, MLPoly.eval]
  rw [intSum_cons, intSum_nil, Int.add_zero]
  simp only [Monomial.eval, Monomial.var, List.all_cons, List.all_nil, Bool.and_true]

/-- Evaluation of `MLPoly.ofMono`. -/
theorem mlPoly_eval_ofMono {n : Nat} (m : Monomial n) (c : Int) (a : Assignment n) :
    (MLPoly.ofMono m c).eval a = if m.eval a then c else 0 := by
  dsimp only [MLPoly.ofMono, MLPoly.eval]
  by_cases hc : c = 0
  · subst hc; simp [intSum_nil]
  · simp [hc, intSum_cons, intSum_nil]

/-- Evaluation characterization of `Monomial.eval`. -/
theorem monomial_eval_eq_true_iff {n : Nat} (m : Monomial n) (a : Assignment n) :
    m.eval a = true ↔ ∀ v ∈ m.vars, a v = true := by
  dsimp only [Monomial.eval]; exact List.all_eq_true

/-- Evaluation characterization of `JuntaTerm.evalBool`. -/
theorem junta_evalBool_eq_true_iff {n : Nat} (J : JuntaTerm n) (a : Assignment n) :
    J.evalBool a = true ↔ ∀ l ∈ J.lits, l.eval a = true := by
  dsimp only [JuntaTerm.evalBool]; exact List.all_eq_true

private theorem intSum_eq_single_of_nodup {α : Type} {x : α} {f : α → Int} :
    ∀ {ls : List α}, ls.Nodup → x ∈ ls → (∀ y ∈ ls, y ≠ x → f y = 0) →
      intSum ls f = f x
  | [], _, h, _ => nomatch h
  | y :: ys, hnd, hmem, hall => by
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      rw [intSum_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have h0 : intSum ys f = 0 := by
          have hall_ys : ∀ z ∈ ys, f z = 0 := fun z hz =>
            hall z (List.mem_cons_of_mem _ hz) (fun h => hy_nin (h ▸ hz))
          clear hnd hys_nd hmem hall hy_nin
          induction ys with
          | nil => exact intSum_nil f
          | cons z zs ih =>
              rw [intSum_cons, hall_ys z List.mem_cons_self,
                ih (fun w hw => hall_ys w (List.mem_cons_of_mem _ hw))]
              rfl
        omega
      · have hy0 := hall y List.mem_cons_self (fun heq => hy_nin (heq ▸ hrest))
        have hih := intSum_eq_single_of_nodup hys_nd hrest
          (fun w hw => hall w (List.mem_cons_of_mem _ hw))
        omega

private theorem mlPoly_eval_eq_intSum_support {n : Nat} (r : MLPoly n) (a : Assignment n) :
    r.eval a = intSum (dedupLits (r.terms.map Prod.fst))
      (fun m => r.coeff m * (if m.eval a then 1 else 0)) := by
  let S := dedupLits (r.terms.map Prod.fst)
  have hnd : S.Nodup := nodup_dedupLits _
  have hrS : ∀ mc ∈ r.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, hm, rfl⟩)
  rw [← MLPoly.intSum_terms_eq_on_support r S hnd hrS (fun m => if m.eval a then 1 else 0)]
  dsimp only [MLPoly.eval]
  exact intSum_congr fun mc _ => by cases mc.1.eval a <;> simp

/-- **Boolean-Evaluation Extensionality for `MLPoly` (`mlPoly_equiv_of_eval_eq`):**
two multilinear polynomials over `Fin n` that agree on every Boolean assignment `a : Assignment n`
are coefficientwise equivalent (`p.Equiv q`). -/
theorem mlPoly_equiv_of_eval_eq {n : Nat} {p q : MLPoly n}
    (h : ∀ a : Assignment n, p.eval a = q.eval a) : p.Equiv q := by
  have hzero : ∀ r : MLPoly n, (∀ a : Assignment n, r.eval a = 0) →
      ∀ m : Monomial n, r.coeff m = 0 := by
    intro r hr
    let S := dedupLits (r.terms.map Prod.fst)
    have hnd : S.Nodup := nodup_dedupLits _
    have hnotin : ∀ m : Monomial n, m ∉ S → r.coeff m = 0 := by
      intro m hm
      dsimp only [MLPoly.coeff]
      have h0 : intSum r.terms (fun mc => if mc.1 = m then mc.2 else 0) = intSum r.terms (fun _ => 0) :=
        intSum_congr fun mc hmc => by
          have hne : mc.1 ≠ m := fun heq => hm (mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, hmc, heq⟩))
          simp [hne]
      rw [h0]
      induction r.terms with
      | nil => exact intSum_nil _
      | cons _ _ ih => rw [intSum_cons, ih]; rfl
    have hby : ∀ k : Nat, ∀ m : Monomial n, m.vars.length = k → r.coeff m = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro m hlen
          by_cases hmS : m ∈ S
          · let a : Assignment n := fun v => decide (v ∈ m.vars)
            have hev := hr a
            rw [mlPoly_eval_eq_intSum_support r a] at hev
            have hsub : ∀ m' ∈ S, m' ≠ m → r.coeff m' * (if m'.eval a then 1 else 0) = 0 := by
              intro m' _ hne
              cases hmev : m'.eval a with
              | false => simp
              | true =>
                  have hvars_sub : ∀ v ∈ m'.vars, v ∈ m.vars := fun v hv =>
                    of_decide_eq_true ((monomial_eval_eq_true_iff m' a).mp hmev v hv)
                  have hm'nd : m'.vars.Nodup := nodup_of_isMonoSorted m'.sorted
                  have hlt : m'.vars.length < m.vars.length := by
                    have hle := nodup_length_le_of_subset m'.vars m.vars hm'nd hvars_sub
                    by_contra hnotlt
                    have heq_len : m'.vars.length = m.vars.length := by omega
                    have hrev : ∀ v ∈ m.vars, v ∈ m'.vars := by
                      intro v hv; by_contra hnin
                      have hsub2 : ∀ w ∈ m'.vars, w ∈ m.vars.erase v := fun w hw =>
                        (List.mem_erase_of_ne (fun (heq : w = v) => hnin (heq ▸ hw))).mpr (hvars_sub w hw)
                      have hle2 := nodup_length_le_of_subset m'.vars (m.vars.erase v)
                        hm'nd hsub2
                      have hrem := List.length_erase_of_mem hv
                      have hpos := List.length_pos_of_mem hv
                      omega
                    exact hne (Monomial.ext_mem fun v => ⟨hvars_sub v, hrev v⟩)
                  simp [ih m'.vars.length (by omega) m' rfl]
            have hsing := intSum_eq_single_of_nodup hnd hmS hsub
            have hmev : m.eval a = true :=
              (monomial_eval_eq_true_iff m a).mpr fun v hv => decide_eq_true hv
            rw [hsing, hmev] at hev
            simpa using hev
          · exact hnotin m hmS
    intro m; exact hby m.vars.length m rfl
  intro m
  have hsub0 : ∀ a : Assignment n, (p.sub q).eval a = 0 := fun a => by
    rw [mlPoly_eval_sub, h a, sub_self]
  have hc0 := hzero (p.sub q) hsub0 m
  have hcoeff_sub : (p.sub q).coeff m = p.coeff m - q.coeff m := by
    dsimp only [MLPoly.sub, MLPoly.neg, MLPoly.add, MLPoly.coeff]
    rw [intSum_append]; dsimp only [MLPoly.scale]
    simp only [Int.reduceNeg, show (-1 : Int) ≠ 0 by decide, ↓reduceIte]
    rw [intSum_map]
    have hsc : intSum q.terms (fun mc => if mc.1 = m then -1 * mc.2 else 0) =
        -(intSum q.terms (fun mc => if mc.1 = m then mc.2 else 0)) := by
      rw [← intSum_neg]; exact intSum_congr fun mc _ => by split_ifs <;> ring
    rw [hsc]; ring
  rw [hcoeff_sub] at hc0; omega

/-- Conical Sherali–Adams derivability `SADerivesAtDeg cnf d p`: `p` is equivalent to a degree-`≤ d`
nonnegative integer combination of axiom-clause products `J * saClausePoly c` (`c ∈ cnf`) and
raw juntas `H`. -/
def SADerivesAtDeg {n : Nat} (cnf : CNF n) (d : Nat) (p : MLPoly n) : Prop :=
  ∃ (axT : List (SAAxiomTerm n)) (juT : List (SAJuntaTerm n)),
    (∀ t ∈ axT, t.clause ∈ cnf) ∧ saCombDegree axT juT ≤ d ∧
    (saCombPoly axT juT).Equiv p

/-- Two-sided Sherali–Adams zero derivability `SAZeroDerives cnf d p`: both `p` and `p.neg` are
`SADerivesAtDeg cnf d`. -/
def SAZeroDerives {n : Nat} (cnf : CNF n) (d : Nat) (p : MLPoly n) : Prop :=
  SADerivesAtDeg cnf d p ∧ SADerivesAtDeg cnf d p.neg

/-- `SADerivesAtDeg` is monotone in the degree budget `d`. -/
theorem saDerives_mono {n d₁ d₂ : Nat} {cnf : CNF n} {p : MLPoly n}
    (h : d₁ ≤ d₂) (hp : SADerivesAtDeg cnf d₁ p) : SADerivesAtDeg cnf d₂ p := by
  obtain ⟨axT, juT, hcl, hdeg, heq⟩ := hp
  exact ⟨axT, juT, hcl, Nat.le_trans hdeg h, heq⟩

/-- `SADerivesAtDeg` respects `MLPoly.Equiv`. -/
theorem saDerives_of_equiv {n d : Nat} {cnf : CNF n} {p q : MLPoly n}
    (heq : p.Equiv q) (hp : SADerivesAtDeg cnf d p) : SADerivesAtDeg cnf d q := by
  obtain ⟨axT, juT, hcl, hdeg, hcomb⟩ := hp
  exact ⟨axT, juT, hcl, hdeg, hcomb.trans heq⟩

/-- `MLPoly.zero n` is `SADerivesAtDeg` at any degree `d`. -/
theorem saDerives_zero {n : Nat} (cnf : CNF n) (d : Nat) :
    SADerivesAtDeg cnf d (MLPoly.zero n) := by
  refine ⟨[], [], (fun _ h => by cases h), ?_, ?_⟩
  · rw [saCombDegree_le_iff]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · apply mlPoly_equiv_of_eval_eq; intro a
    simp [saCombPoly, MLPoly.eval_add, MLPoly.eval_zero]

/-- Every raw junta `J` of degree `≤ d` is `SADerivesAtDeg cnf d J.toMLPoly`. -/
theorem saDerives_junta {n d : Nat} (cnf : CNF n) (J : JuntaTerm n) (hd : J.deg ≤ d) :
    SADerivesAtDeg cnf d J.toMLPoly := by
  refine ⟨[], [⟨1, J⟩], (fun _ h => by cases h), ?_, ?_⟩
  · rw [saCombDegree_le_iff]
    exact ⟨(fun _ h => by cases h), fun h hm => by obtain rfl := List.mem_singleton.mp hm; exact hd⟩
  · apply mlPoly_equiv_of_eval_eq; intro a
    simp [saCombPoly, MLPoly.eval_add, MLPoly.eval_zero, MLPoly.eval_scale]

/-- Every axiom clause `c ∈ cnf` is `SADerivesAtDeg cnf d (saClausePoly c)` for `clauseAxDeg c ≤ d`. -/
theorem saDerives_clause {n d : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf)
    (hd : clauseAxDeg c ≤ d) : SADerivesAtDeg cnf d (saClausePoly c) := by
  refine ⟨[⟨1, JuntaTerm.one n, c⟩], [], fun t ht => by
      obtain rfl := List.mem_singleton.mp ht; exact hc, ?_, ?_⟩
  · rw [saCombDegree_le_iff]
    refine ⟨fun t ht => ?_, fun _ h => nomatch h⟩
    obtain rfl := List.mem_singleton.mp ht
    simpa [JuntaTerm.deg_one] using hd
  · apply mlPoly_equiv_of_eval_eq; intro a
    simp [saCombPoly, MLPoly.eval_add, MLPoly.eval_zero, MLPoly.eval_scale, MLPoly.eval_mul,
      JuntaTerm.toMLPoly_eval, JuntaTerm.evalBool, JuntaTerm.one]

/-- `SADerivesAtDeg` is closed under addition. -/
theorem saDerives_add {n d : Nat} {cnf : CNF n} {p q : MLPoly n}
    (hp : SADerivesAtDeg cnf d p) (hq : SADerivesAtDeg cnf d q) :
    SADerivesAtDeg cnf d (p.add q) := by
  obtain ⟨ax1, ju1, hcl1, hd1, heq1⟩ := hp
  obtain ⟨ax2, ju2, hcl2, hd2, heq2⟩ := hq
  rw [saCombDegree_le_iff] at hd1 hd2
  refine ⟨ax1 ++ ax2, ju1 ++ ju2, fun t ht => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp ht with h1 | h2
    · exact hcl1 t h1
    · exact hcl2 t h2
  · rw [saCombDegree_le_iff]
    exact ⟨fun t ht => by rcases List.mem_append.mp ht with h | h <;> [exact hd1.1 t h; exact hd2.1 t h],
           fun h hm => by rcases List.mem_append.mp hm with h' | h' <;> [exact hd1.2 h h'; exact hd2.2 h h']⟩
  · have hfold_app : ∀ {α : Type} (f : α → MLPoly n) (l₁ l₂ : List α) (a : Assignment n),
        ((l₁ ++ l₂).foldr (fun x acc => (f x).add acc) (MLPoly.zero n)).eval a =
        (l₁.foldr (fun x acc => (f x).add acc) (MLPoly.zero n)).eval a +
        (l₂.foldr (fun x acc => (f x).add acc) (MLPoly.zero n)).eval a := by
      intro α f l₁ l₂ a; induction l₁ with
      | nil => simp [MLPoly.eval_zero]
      | cons x xs ih => simp only [List.cons_append, List.foldr_cons, MLPoly.eval_add, ih]; ring
    apply mlPoly_equiv_of_eval_eq; intro a
    dsimp only [saCombPoly]
    rw [MLPoly.eval_add, hfold_app, hfold_app, MLPoly.eval_add]
    have e1 := MLPoly.eval_eq_of_equiv heq1 a
    have e2 := MLPoly.eval_eq_of_equiv heq2 a
    dsimp only [saCombPoly] at e1 e2; rw [MLPoly.eval_add] at e1 e2; omega

/-- `SADerivesAtDeg` is closed under scaling by any nonnegative integer `(k : Nat)`. -/
theorem saDerives_scale_nat {n d : Nat} {cnf : CNF n} (k : Nat) {p : MLPoly n}
    (hp : SADerivesAtDeg cnf d p) : SADerivesAtDeg cnf d (MLPoly.scale (k : Int) p) := by
  obtain ⟨axT, juT, hcl, hd, heq⟩ := hp
  rw [saCombDegree_le_iff] at hd
  let axT' := axT.map fun t => { t with coeff := k * t.coeff }
  let juT' := juT.map fun h => { h with coeff := k * h.coeff }
  refine ⟨axT', juT', fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht; exact hcl t₀ ht₀
  · rw [saCombDegree_le_iff]
    exact ⟨fun t ht => by obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht; exact hd.1 t₀ ht₀,
           fun h hm => by obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hm; exact hd.2 h₀ hh₀⟩
  · have hfold_sc : ∀ {α : Type} (c : α → Nat) (f : α → MLPoly n) (ls : List α) (a : Assignment n),
        (ls.foldr (fun x acc => (MLPoly.scale ((k * c x : Nat) : Int) (f x)).add acc)
          (MLPoly.zero n)).eval a =
        (k : Int) * (ls.foldr (fun x acc => (MLPoly.scale (c x : Int) (f x)).add acc)
          (MLPoly.zero n)).eval a := by
      intro α c f ls a; induction ls with
      | nil => simp [MLPoly.eval_zero]
      | cons x xs ih =>
          simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, ih]
          rw [Nat.cast_mul]; ring
    apply mlPoly_equiv_of_eval_eq; intro a
    rw [MLPoly.eval_scale, ← MLPoly.eval_eq_of_equiv heq a]
    dsimp only [saCombPoly, axT', juT']
    rw [MLPoly.eval_add, MLPoly.eval_add, List.foldr_map, List.foldr_map]
    have h1 := hfold_sc (fun t : SAAxiomTerm n => t.coeff)
      (fun t => t.junta.toMLPoly.mul (saClausePoly t.clause)) axT a
    have h2 := hfold_sc (fun h : SAJuntaTerm n => h.coeff) (fun h => h.junta.toMLPoly) juT a
    dsimp only at h1 h2 ⊢; rw [h1, h2]; ring

/-- `SADerivesAtDeg` is closed under multiplication by any junta `J`, adding `J.deg` to the budget. -/
theorem saDerives_mul_junta {n d : Nat} {cnf : CNF n} (J : JuntaTerm n) {p : MLPoly n}
    (hp : SADerivesAtDeg cnf d p) : SADerivesAtDeg cnf (J.deg + d) (J.toMLPoly.mul p) := by
  obtain ⟨axT, juT, hcl, hd, heq⟩ := hp
  rw [saCombDegree_le_iff] at hd
  let axT' := axT.map fun t => { t with junta := J.mul t.junta }
  let juT' := juT.map fun h => { h with junta := J.mul h.junta }
  refine ⟨axT', juT', fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht; exact hcl t₀ ht₀
  · rw [saCombDegree_le_iff]
    constructor
    · intro t ht; obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      have := JuntaTerm.deg_mul_le J t₀.junta; have := hd.1 t₀ ht₀; dsimp only; omega
    · intro h hm; obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hm
      have := JuntaTerm.deg_mul_le J h₀.junta; have := hd.2 h₀ hh₀; dsimp only; omega
  · apply mlPoly_equiv_of_eval_eq; intro a
    rw [MLPoly.eval_mul, ← MLPoly.eval_eq_of_equiv heq a]
    dsimp only [saCombPoly, axT', juT']
    rw [MLPoly.eval_add, MLPoly.eval_add, List.foldr_map, List.foldr_map]
    have hfold_ax : ∀ (ls : List (SAAxiomTerm n)),
        (ls.foldr (fun t acc =>
            (MLPoly.scale (t.coeff : Int) ((J.mul t.junta).toMLPoly.mul (saClausePoly t.clause))).add acc)
          (MLPoly.zero n)).eval a =
        J.toMLPoly.eval a *
        (ls.foldr (fun t acc =>
            (MLPoly.scale (t.coeff : Int) (t.junta.toMLPoly.mul (saClausePoly t.clause))).add acc)
          (MLPoly.zero n)).eval a := by
      intro ls; induction ls with
      | nil => simp [MLPoly.eval_zero]
      | cons t ts ih =>
          simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul, ih]
          rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv J t.junta) a, MLPoly.eval_mul]
          ring
    have hfold_ju : ∀ (ls : List (SAJuntaTerm n)),
        (ls.foldr (fun h acc => (MLPoly.scale (h.coeff : Int) (J.mul h.junta).toMLPoly).add acc)
          (MLPoly.zero n)).eval a =
        J.toMLPoly.eval a *
        (ls.foldr (fun h acc => (MLPoly.scale (h.coeff : Int) h.junta.toMLPoly).add acc)
          (MLPoly.zero n)).eval a := by
      intro ls; induction ls with
      | nil => simp [MLPoly.eval_zero]
      | cons h hs ih =>
          simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, ih]
          rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv J h.junta) a, MLPoly.eval_mul]
          ring
    dsimp only at hfold_ax hfold_ju ⊢; rw [hfold_ax, hfold_ju]; ring

/-- Convert a `Monomial n` into a positive `JuntaTerm n` of degree `≤ m.vars.length`. -/
def monomialToJunta {n : Nat} (m : Monomial n) : JuntaTerm n :=
  ⟨m.vars.map fun v => ⟨v, true⟩⟩

/-- Degree bound for `monomialToJunta m`. -/
theorem monomialToJunta_deg_le {n : Nat} (m : Monomial n) :
    (monomialToJunta m).deg ≤ m.vars.length := by
  dsimp only [monomialToJunta, JuntaTerm.deg]
  exact Nat.le_trans (length_dedupLits_le _) (by simp)

/-- Evaluation equality for `monomialToJunta m`. -/
theorem monomialToJunta_eval {n : Nat} (m : Monomial n) (a : Assignment n) :
    (monomialToJunta m).toMLPoly.eval a = if m.eval a then 1 else 0 := by
  rw [JuntaTerm.toMLPoly_eval]
  have hiff : (monomialToJunta m).evalBool a = m.eval a := by
    rw [Bool.eq_iff_iff, junta_evalBool_eq_true_iff, monomial_eval_eq_true_iff]
    constructor
    · intro h v hv
      simpa [Lit.eval] using h ⟨v, true⟩ (List.mem_map.mpr ⟨v, hv, rfl⟩)
    · intro h l hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      simpa [Lit.eval] using h v hv
  rw [hiff]

/-- `SAZeroDerives` respects `MLPoly.Equiv`. -/
theorem saZero_of_equiv {n d : Nat} {cnf : CNF n} {p q : MLPoly n}
    (heq : p.Equiv q) (hp : SAZeroDerives cnf d p) : SAZeroDerives cnf d q :=
  ⟨saDerives_of_equiv heq hp.1, saDerives_of_equiv (MLPoly.equiv_scale (-1) heq) hp.2⟩

/-- `SAZeroDerives` is monotone in `d`. -/
theorem saZero_mono {n d₁ d₂ : Nat} {cnf : CNF n} {p : MLPoly n}
    (h : d₁ ≤ d₂) (hp : SAZeroDerives cnf d₁ p) : SAZeroDerives cnf d₂ p :=
  ⟨saDerives_mono h hp.1, saDerives_mono h hp.2⟩

/-- `MLPoly.zero n` is `SAZeroDerives` at any degree `d`. -/
theorem saZero_zero {n : Nat} (cnf : CNF n) (d : Nat) : SAZeroDerives cnf d (MLPoly.zero n) :=
  ⟨saDerives_zero cnf d,
   saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
     rw [MLPoly.eval_zero, mlPoly_eval_neg, MLPoly.eval_zero]; rfl) (saDerives_zero cnf d)⟩

/-- `SAZeroDerives` is closed under negation. -/
theorem saZero_neg {n d : Nat} {cnf : CNF n} {p : MLPoly n}
    (hp : SAZeroDerives cnf d p) : SAZeroDerives cnf d p.neg :=
  ⟨hp.2, saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
    rw [mlPoly_eval_neg, mlPoly_eval_neg]; ring) hp.1⟩

/-- `SAZeroDerives` is closed under addition. -/
theorem saZero_add {n d : Nat} {cnf : CNF n} {p q : MLPoly n}
    (hp : SAZeroDerives cnf d p) (hq : SAZeroDerives cnf d q) :
    SAZeroDerives cnf d (p.add q) :=
  ⟨saDerives_add hp.1 hq.1,
   saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
     rw [MLPoly.eval_add, mlPoly_eval_neg, mlPoly_eval_neg, mlPoly_eval_neg, MLPoly.eval_add]
     ring) (saDerives_add hp.2 hq.2)⟩

/-- `SAZeroDerives` is closed under subtraction. -/
theorem saZero_sub {n d : Nat} {cnf : CNF n} {p q : MLPoly n}
    (hp : SAZeroDerives cnf d p) (hq : SAZeroDerives cnf d q) :
    SAZeroDerives cnf d (p.sub q) :=
  saZero_add hp (saZero_neg hq)

/-- `SAZeroDerives` is closed under scaling by any integer `c : Int`. -/
theorem saZero_scale {n d : Nat} {cnf : CNF n} (c : Int) {p : MLPoly n}
    (hp : SAZeroDerives cnf d p) : SAZeroDerives cnf d (MLPoly.scale c p) := by
  by_cases hc : 0 ≤ c
  · have hpos : c = (c.toNat : Int) := (Int.toNat_of_nonneg hc).symm
    refine ⟨by rw [hpos]; exact saDerives_scale_nat c.toNat hp.1,
      saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [MLPoly.eval_scale, mlPoly_eval_neg, mlPoly_eval_neg, MLPoly.eval_scale, ← hpos]; ring)
        (saDerives_scale_nat c.toNat hp.2)⟩
  · have hneg : -c = ((-c).toNat : Int) := (Int.toNat_of_nonneg (by omega)).symm
    refine ⟨saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [MLPoly.eval_scale, mlPoly_eval_neg, MLPoly.eval_scale, ← hneg]; ring)
        (saDerives_scale_nat (-c).toNat hp.2),
      saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [MLPoly.eval_scale, mlPoly_eval_neg, MLPoly.eval_scale, ← hneg]; ring)
        (saDerives_scale_nat (-c).toNat hp.1)⟩

/-- `SAZeroDerives` is closed under finite list sums. -/
theorem saZero_sum {n d : Nat} {α : Type} {cnf : CNF n} (ls : List α) (f : α → MLPoly n)
    (hf : ∀ x ∈ ls, SAZeroDerives cnf d (f x)) :
    SAZeroDerives cnf d (ls.foldr (fun x acc => (f x).add acc) (MLPoly.zero n)) := by
  induction ls with
  | nil => exact saZero_zero cnf d
  | cons x xs ih =>
      exact saZero_add (hf x List.mem_cons_self)
        (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- **Two-Sided Ideal Closure of `SAZeroDerives` (`saZero_mul_left`):**
if `E` is `SAZeroDerives cnf d`, then for any multilinear polynomial `R`, `R.mul E` is
`SAZeroDerives cnf (R.maxDeg + d)`. -/
theorem saZero_mul_left {n d : Nat} {cnf : CNF n} (R : MLPoly n) {E : MLPoly n}
    (hE : SAZeroDerives cnf d E) : SAZeroDerives cnf (R.maxDeg + d) (R.mul E) := by
  have hterm : ∀ (mc : Monomial n × Int), mc.2 ≠ 0 → mc.1.vars.length ≤ R.maxDeg →
      SAZeroDerives cnf (R.maxDeg + d) ((MLPoly.ofMono mc.1 mc.2).mul E) := by
    intro mc _ hlen
    let J := monomialToJunta mc.1
    have hJdeg : J.deg + d ≤ R.maxDeg + d :=
      Nat.add_le_add_right (Nat.le_trans (monomialToJunta_deg_le mc.1) hlen) d
    have hJE : SAZeroDerives cnf (R.maxDeg + d) (J.toMLPoly.mul E) :=
      ⟨saDerives_mono hJdeg (saDerives_mul_junta J hE.1),
       saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
         rw [MLPoly.eval_mul, mlPoly_eval_neg, mlPoly_eval_neg, MLPoly.eval_mul]; ring)
         (saDerives_mono hJdeg (saDerives_mul_junta J hE.2))⟩
    refine saZero_of_equiv ?_ (saZero_scale mc.2 hJE)
    apply mlPoly_equiv_of_eval_eq; intro a
    rw [MLPoly.eval_scale, MLPoly.eval_mul, MLPoly.eval_mul, mlPoly_eval_ofMono,
      monomialToJunta_eval]
    cases mc.1.eval a <;> simp
  have hlist : ∀ ts : List (Monomial n × Int),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.vars.length ≤ R.maxDeg) →
      SAZeroDerives cnf (R.maxDeg + d) ((MLPoly.mk ts).mul E) := by
    intro ts hts; induction ts with
    | nil =>
        refine saZero_of_equiv ?_ (saZero_zero cnf (R.maxDeg + d))
        apply mlPoly_equiv_of_eval_eq; intro a
        rw [MLPoly.eval_zero, MLPoly.eval_mul]; change 0 = (MLPoly.zero n).eval a * E.eval a
        simp [MLPoly.eval_zero]
    | cons mc rest ih =>
        have hrest := ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
        have hhead : SAZeroDerives cnf (R.maxDeg + d) ((MLPoly.ofMono mc.1 mc.2).mul E) := by
          by_cases hc : mc.2 = 0
          · refine saZero_of_equiv ?_ (saZero_zero cnf (R.maxDeg + d))
            apply mlPoly_equiv_of_eval_eq; intro a
            rw [MLPoly.eval_zero, MLPoly.eval_mul, mlPoly_eval_ofMono, hc]
            cases mc.1.eval a <;> simp
          · exact hterm mc hc (hts mc List.mem_cons_self hc)
        refine saZero_of_equiv ?_ (saZero_add hhead hrest)
        apply mlPoly_equiv_of_eval_eq; intro a
        rw [MLPoly.eval_add, MLPoly.eval_mul, MLPoly.eval_mul, MLPoly.eval_mul, mlPoly_eval_ofMono]
        have hcons : (MLPoly.mk (mc :: rest)).eval a =
            (if mc.1.eval a then mc.2 else 0) + (MLPoly.mk rest).eval a :=
          intSum_cons mc rest _
        rw [hcons]; ring
  exact hlist R.terms fun mc hmc hne => MLPoly.deg_le_maxDeg_of_mem hmc hne

