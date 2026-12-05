/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.FixedPoints

/-!
# Van Emden–Kowalski (1976): Herbrand Models & Immediate Consequence Operator `T_P`

This module formalizes the syntactic, model-theoretic, and order-theoretic foundations of
M. H. Van Emden and R. A. Kowalski, *"The Semantics of Predicate Logic as a Programming
Language"*, *Journal of the ACM* **23**(4):733–742 (October 1976),
`doi:10.1145/321978.321991`.

## Contents

1. **First-Order Syntax (`Signature`, `FOLTerm`, `GroundTerm`, `Atom`, `DefiniteClause`,
   `LogicProgram`):**
   - Well-typed arity-indexed terms `FOLTerm σ V`, ground terms `GroundTerm σ`, atoms `Atom σ V`,
     ground atoms `GroundAtom σ`, definite Horn clauses `head ← body₁, ..., body_k`, and finite
     logic programs `LogicProgram σ V := List (DefiniteClause σ V)`.
   - Ground substitution (`FOLTerm.subst`, `Atom.subst`, `DefiniteClause.subst`) and the set of
     all ground instances `groundInstances P`.
2. **Herbrand Universe, Herbrand Base & Model Intersection (`HU`, `HB`, `IsHerbrandModel`):**
   - Inductive stratification `herbrandUniverseStage` exhausting the Herbrand universe `HU σ`
     (`iUnion_herbrandUniverseStage`), Herbrand base `HB σ`, and Herbrand interpretations
     `HerbrandInterp σ := Set (GroundAtom σ)`.
   - General first-order structures (`FOLStructure σ`) and the **Herbrand Model Adequacy**
     reduction (`herbrandEntails_iff_folEntails` when `GroundTerm σ` is inhabited or via
     universal satisfaction over Herbrand structures).
   - **Model Intersection Property (`vek76_herbrand_model_intersection`):** arbitrary
     intersections of Herbrand models of a definite Horn program are Herbrand models, yielding
     the unique **Least Herbrand Model** `leastHerbrandModel P = ⋂₀ { I | IsHerbrandModel P I }`,
     whose membership coincides with Herbrand logical consequence (`mem_leastHerbrandModel_iff`).
   - **Definite-Horn Satisfiability (`definite_program_satisfiable`):** the full Herbrand base
     `Set.univ` is always a model of every definite Horn program.
3. **Immediate Consequence Operator `T_P` (`immediateConsequence`, `immediateConsequenceHom`):**
   - Monotonicity (`immediateConsequence_mono`), exact prefixpoint characterization
     (`isHerbrandModel_iff_prefixpoint`: `IsHerbrandModel P I ↔ T_P I ⊆ I`), finite-support
     compactness (`mem_immediateConsequence_iff_finset`), Scott directed continuity
     (`immediateConsequence_directed_iUnion`), and **`ω`-continuity**
     (`immediateConsequence_omega_continuous`: `T_P (⋃ n, I n) = ⋃ n, T_P (I n)` for every
     ascending chain `I : ℕ → HerbrandInterp σ`).
   - Kleene iterates `tpIter P n := (T_P)^[n] ∅` and their union `tpOmega P := ⋃ n, tpIter P n`,
     proved to be a fixed point of `T_P` (`immediateConsequence_tpOmega`).
-/

set_option autoImplicit false

namespace PNP.VEK76HerbrandAndImmediateCore

/-! ## Section 1: First-Order Signatures, Terms, Atoms, and Definite Horn Programs -/

/-- A first-order signature specifying function symbols with arities and predicate symbols
with arities. -/
structure Signature where
  -- Function symbols (constants have arity `0`).
  Func : Type
  -- Arity of each function symbol.
  funcArity : Func → ℕ
  -- Predicate symbols (propositional atoms have arity `0`).
  Pred : Type
  -- Arity of each predicate symbol.
  predArity : Pred → ℕ

/-- First-order terms over signature `σ` with variables drawn from `V`. -/
inductive FOLTerm (σ : Signature) (V : Type) : Type
  -- A logical variable.
  | var (v : V) : FOLTerm σ V
  -- Application of an `n`-ary function symbol to `n` subterms.
  | app (f : σ.Func) (args : Fin (σ.funcArity f) → FOLTerm σ V) : FOLTerm σ V

/-- Variable-free (ground) first-order terms forming the Herbrand universe of `σ`. -/
inductive GroundTerm (σ : Signature) : Type
  -- Application of an `n`-ary function symbol to `n` ground subterms.
  | app (f : σ.Func) (args : Fin (σ.funcArity f) → GroundTerm σ) : GroundTerm σ

/-- Embeds a ground term into `FOLTerm σ V` for any variable type `V`. -/
def GroundTerm.toFOLTerm {σ : Signature} {V : Type} : GroundTerm σ → FOLTerm σ V
  | .app f args => .app f (fun i => (args i).toFOLTerm)

/-- Applies a ground substitution `θ : V → GroundTerm σ` to a first-order term. -/
def FOLTerm.subst {σ : Signature} {V : Type} (θ : V → GroundTerm σ) :
    FOLTerm σ V → GroundTerm σ
  | .var v => θ v
  | .app f args => .app f (fun i => (args i).subst θ)

/-- Substituting into an embedded ground term returns the original ground term unchanged. -/
@[simp] theorem FOLTerm.subst_toFOLTerm {σ : Signature} {V : Type}
    (θ : V → GroundTerm σ) (t : GroundTerm σ) :
    (t.toFOLTerm : FOLTerm σ V).subst θ = t := by
  induction t with
  | app f args ih =>
    simp only [GroundTerm.toFOLTerm, FOLTerm.subst]
    congr 1
    funext i
    exact ih i

/-- Term depth of a ground term (`0` for constants, `1 + max` of argument depths otherwise). -/
def GroundTerm.depth {σ : Signature} : GroundTerm σ → ℕ
  | .app f args =>
    (Finset.univ.sup fun i : Fin (σ.funcArity f) => (args i).depth + 1)

/-- An atomic formula `p(t₁, ..., t_n)` over signature `σ` with variables in `V`. -/
structure Atom (σ : Signature) (V : Type) where
  -- Predicate symbol.
  pred : σ.Pred
  -- Argument tuple matching the predicate's arity.
  args : Fin (σ.predArity pred) → FOLTerm σ V

/-- A ground atomic formula `p(g₁, ..., g_n)` in the Herbrand base of `σ`. -/
structure GroundAtom (σ : Signature) where
  -- Predicate symbol.
  pred : σ.Pred
  -- Ground argument tuple matching the predicate's arity.
  args : Fin (σ.predArity pred) → GroundTerm σ

/-- Embeds a ground atom as an `Atom σ V` with no variables. -/
def GroundAtom.toAtom {σ : Signature} {V : Type} (A : GroundAtom σ) : Atom σ V :=
  ⟨A.pred, fun i => (A.args i).toFOLTerm⟩

/-- Applies a ground substitution `θ : V → GroundTerm σ` to an atomic formula. -/
def Atom.subst {σ : Signature} {V : Type} (θ : V → GroundTerm σ) (A : Atom σ V) :
    GroundAtom σ :=
  ⟨A.pred, fun i => (A.args i).subst θ⟩

/-- Applying any substitution to an embedded ground atom leaves it unchanged. -/
@[simp] theorem Atom.subst_toAtom {σ : Signature} {V : Type}
    (θ : V → GroundTerm σ) (A : GroundAtom σ) :
    (A.toAtom : Atom σ V).subst θ = A := by
  cases A with
  | mk p args =>
    simp only [GroundAtom.toAtom, Atom.subst]
    congr 1
    funext i
    exact FOLTerm.subst_toFOLTerm θ (args i)

/-- A definite Horn clause `head ← body₁, ..., body_k` (exactly one positive literal `head`,
and finitely many negative body atoms `body`). -/
structure DefiniteClause (σ : Signature) (V : Type) where
  -- Positive conclusion atom.
  head : Atom σ V
  -- Finite conjunction of premise atoms (`[]` denotes an unconditional unit fact).
  body : List (Atom σ V)

/-- A ground definite Horn clause `head ← body₁, ..., body_k`. -/
structure GroundClause (σ : Signature) where
  -- Ground conclusion atom.
  head : GroundAtom σ
  -- Finite list of ground premise atoms.
  body : List (GroundAtom σ)

/-- Embeds a ground clause as a variable-free definite clause. -/
def GroundClause.toDefiniteClause {σ : Signature} {V : Type} (gc : GroundClause σ) :
    DefiniteClause σ V :=
  ⟨gc.head.toAtom, gc.body.map GroundAtom.toAtom⟩

/-- Applies a ground substitution `θ : V → GroundTerm σ` to a definite Horn clause. -/
def DefiniteClause.subst {σ : Signature} {V : Type} (θ : V → GroundTerm σ)
    (c : DefiniteClause σ V) : GroundClause σ :=
  ⟨c.head.subst θ, c.body.map (Atom.subst θ)⟩

/-- Substituting into an embedded ground clause returns the original ground clause. -/
@[simp] theorem DefiniteClause.subst_toDefiniteClause {σ : Signature} {V : Type}
    (θ : V → GroundTerm σ) (gc : GroundClause σ) :
    (gc.toDefiniteClause : DefiniteClause σ V).subst θ = gc := by
  cases gc with
  | mk h b =>
    simp only [GroundClause.toDefiniteClause, DefiniteClause.subst, Atom.subst_toAtom,
      List.map_map]
    congr 1
    have hcomp : Atom.subst θ ∘ GroundAtom.toAtom = id := by
      funext a
      exact Atom.subst_toAtom θ a
    simp [hcomp]

/-- A definite Horn logic program is a finite list of definite Horn clauses. -/
abbrev LogicProgram (σ : Signature) (V : Type) := List (DefiniteClause σ V)

/-- The set of all ground instances of clauses in `P` obtained via ground substitutions
`θ : V → GroundTerm σ`. -/
def groundInstances {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    Set (GroundClause σ) :=
  { gc | ∃ c ∈ P, ∃ θ : V → GroundTerm σ, gc = c.subst θ }

/-- Membership characterization for `groundInstances P`. -/
theorem mem_groundInstances_iff {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {gc : GroundClause σ} :
    gc ∈ groundInstances P ↔ ∃ c ∈ P, ∃ θ : V → GroundTerm σ, gc = c.subst θ :=
  Iff.rfl

/-- Ground instances are monotone in the program under subset inclusion. -/
theorem groundInstances_mono {σ : Signature} {V : Type} {P Q : LogicProgram σ V}
    (h : ∀ c ∈ P, c ∈ Q) :
    groundInstances P ⊆ groundInstances Q := by
  rintro gc ⟨c, hc, θ, rfl⟩
  exact ⟨c, h c hc, θ, rfl⟩

/-! ## Section 2: Herbrand Universe, Herbrand Base, and First-Order Structures -/

/-- The Herbrand universe `HU σ` is the set of all ground terms built from the function
symbols of `σ`. -/
def HU (σ : Signature) : Set (GroundTerm σ) := Set.univ

/-- Inductive level-`n` Herbrand universe stage consisting of ground terms of depth `≤ n`
(Van Emden & Kowalski 1976, §4). -/
def herbrandUniverseStage (σ : Signature) : ℕ → Set (GroundTerm σ)
  | 0 => { t | ∃ (f : σ.Func) (args : Fin (σ.funcArity f) → GroundTerm σ),
      σ.funcArity f = 0 ∧ t = .app f args }
  | n + 1 => herbrandUniverseStage σ n ∪
      { t | ∃ (f : σ.Func) (args : Fin (σ.funcArity f) → GroundTerm σ),
          (∀ i, args i ∈ herbrandUniverseStage σ n) ∧ t = .app f args }

/-- Every stage of the Herbrand universe is contained in the next stage. -/
theorem herbrandUniverseStage_mono (σ : Signature) :
    Monotone (herbrandUniverseStage σ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact Set.subset_union_left

/-- Every ground term of depth `≤ n` lies in `herbrandUniverseStage σ n`. -/
theorem mem_herbrandUniverseStage_of_depth_le {σ : Signature} :
    ∀ (t : GroundTerm σ) (n : ℕ), t.depth ≤ n → t ∈ herbrandUniverseStage σ n
  | .app f args, n, hdepth => by
    cases n with
    | zero =>
      have harity : σ.funcArity f = 0 := by
        by_contra hne
        have hpos : 0 < σ.funcArity f := Nat.pos_of_ne_zero hne
        let i0 : Fin (σ.funcArity f) := ⟨0, hpos⟩
        have hle : (args i0).depth + 1 ≤ (GroundTerm.app f args).depth :=
          Finset.le_sup (f := fun i : Fin (σ.funcArity f) => (args i).depth + 1)
            (Finset.mem_univ i0)
        omega
      exact ⟨f, args, harity, rfl⟩
    | succ m =>
      right
      refine ⟨f, args, fun i => ?_, rfl⟩
      have hi : (args i).depth + 1 ≤ (GroundTerm.app f args).depth :=
        Finset.le_sup (f := fun j : Fin (σ.funcArity f) => (args j).depth + 1)
          (Finset.mem_univ i)
      exact mem_herbrandUniverseStage_of_depth_le (args i) m (by omega)

/-- The countable union of inductive Herbrand stages exhausts the Herbrand universe `HU σ`. -/
theorem iUnion_herbrandUniverseStage (σ : Signature) :
    (⋃ n : ℕ, herbrandUniverseStage σ n) = HU σ := by
  ext t
  simp only [HU, Set.mem_univ, Set.mem_iUnion, iff_true]
  exact ⟨t.depth, mem_herbrandUniverseStage_of_depth_le t t.depth le_rfl⟩

/-- Any constant symbol (`funcArity c = 0`) witnesses nonemptiness of `GroundTerm σ`. -/
def GroundTerm.const {σ : Signature} (c : σ.Func) (hc : σ.funcArity c = 0) :
    GroundTerm σ :=
  .app c (fun i => (Nat.not_lt_zero i.1 (hc ▸ i.2)).elim)

/-- The Herbrand base `HB σ` is the set of all ground atomic formulas over `σ`. -/
def HB (σ : Signature) : Set (GroundAtom σ) := Set.univ

/-- A Herbrand interpretation is a subset `I ⊆ HB σ` identifying the ground atoms deemed true. -/
abbrev HerbrandInterp (σ : Signature) := Set (GroundAtom σ)

/-- A general first-order structure for signature `σ` over a domain `Domain`. -/
structure FOLStructure (σ : Signature) where
  -- Underlying domain of discourse.
  Domain : Type
  -- Function symbol interpretations.
  interpFunc : (f : σ.Func) → (Fin (σ.funcArity f) → Domain) → Domain
  -- Predicate symbol interpretations.
  interpPred : (p : σ.Pred) → (Fin (σ.predArity p) → Domain) → Prop

/-- Evaluates a first-order term in structure `ℳ` under variable assignment `ρ`. -/
def FOLTerm.eval {σ : Signature} {V : Type} (ℳ : FOLStructure σ) (ρ : V → ℳ.Domain) :
    FOLTerm σ V → ℳ.Domain
  | .var v => ρ v
  | .app f args => ℳ.interpFunc f (fun i => (args i).eval ℳ ρ)

/-- Evaluates a ground term in structure `ℳ` (independent of variable assignments). -/
def GroundTerm.eval {σ : Signature} (ℳ : FOLStructure σ) : GroundTerm σ → ℳ.Domain
  | .app f args => ℳ.interpFunc f (fun i => (args i).eval ℳ)

/-- Substitution lemma for first-order term evaluation: evaluating `t.subst θ` in `ℳ` equals
evaluating `t` under the composed assignment `GroundTerm.eval ℳ ∘ θ`. -/
theorem FOLTerm.eval_subst {σ : Signature} {V : Type} (ℳ : FOLStructure σ)
    (θ : V → GroundTerm σ) (t : FOLTerm σ V) :
    (t.subst θ).eval ℳ = t.eval ℳ (fun v => (θ v).eval ℳ) := by
  induction t with
  | var v => rfl
  | app f args ih =>
    simp only [FOLTerm.subst, GroundTerm.eval, FOLTerm.eval]
    congr 1
    funext i
    exact ih i

/-- Satisfaction of an atomic formula in structure `ℳ` under variable assignment `ρ`. -/
def Atom.eval {σ : Signature} {V : Type} (ℳ : FOLStructure σ) (ρ : V → ℳ.Domain)
    (A : Atom σ V) : Prop :=
  ℳ.interpPred A.pred (fun i => (A.args i).eval ℳ ρ)

/-- Satisfaction of a ground atom in structure `ℳ`. -/
def GroundAtom.eval {σ : Signature} (ℳ : FOLStructure σ) (A : GroundAtom σ) : Prop :=
  ℳ.interpPred A.pred (fun i => (A.args i).eval ℳ)

/-- Substitution lemma for atomic formulas in a general first-order structure. -/
theorem Atom.eval_subst {σ : Signature} {V : Type} (ℳ : FOLStructure σ)
    (θ : V → GroundTerm σ) (A : Atom σ V) :
    (A.subst θ).eval ℳ ↔ A.eval ℳ (fun v => (θ v).eval ℳ) := by
  simp only [Atom.subst, GroundAtom.eval, Atom.eval]
  have hfun : (fun i => ((A.args i).subst θ).eval ℳ) =
      (fun i => (A.args i).eval ℳ (fun v => (θ v).eval ℳ)) := by
    funext i
    exact FOLTerm.eval_subst ℳ θ (A.args i)
  rw [hfun]

/-- A general first-order structure `ℳ` satisfies a universally closed definite clause `c`
if every assignment making all body atoms true also makes the head atom true. -/
def FOLSatisfiesClause {σ : Signature} {V : Type} (ℳ : FOLStructure σ)
    (c : DefiniteClause σ V) : Prop :=
  ∀ ρ : V → ℳ.Domain, (∀ b ∈ c.body, b.eval ℳ ρ) → c.head.eval ℳ ρ

/-- A general first-order structure `ℳ` is a model of `P` when it satisfies every clause of `P`. -/
def IsFOLModel {σ : Signature} {V : Type} (P : LogicProgram σ V) (ℳ : FOLStructure σ) : Prop :=
  ∀ c ∈ P, FOLSatisfiesClause ℳ c

/-- The Herbrand interpretation induced by any first-order structure `ℳ`: the set of ground
atoms true in `ℳ`. -/
def inducedHerbrandInterp {σ : Signature} (ℳ : FOLStructure σ) : HerbrandInterp σ :=
  { A | A.eval ℳ }

/-- The canonical Herbrand structure associated with a Herbrand interpretation `I` has domain
`GroundTerm σ`, syntactic term constructors as functions, and membership in `I` as predicates. -/
def herbrandStructure {σ : Signature} (I : HerbrandInterp σ) : FOLStructure σ where
  Domain := GroundTerm σ
  interpFunc f args := .app f args
  interpPred p args := ⟨p, args⟩ ∈ I

/-- In `herbrandStructure I`, every ground term evaluates to itself. -/
@[simp] theorem GroundTerm.eval_herbrandStructure {σ : Signature} (I : HerbrandInterp σ)
    (t : GroundTerm σ) :
    t.eval (herbrandStructure I) = t := by
  induction t with
  | app f args ih =>
    simp only [GroundTerm.eval, herbrandStructure]
    congr 1
    funext i
    exact ih i

/-- In `herbrandStructure I`, evaluating a term under `θ` is identical to substitution `t.subst θ`. -/
@[simp] theorem FOLTerm.eval_herbrandStructure {σ : Signature} {V : Type}
    (I : HerbrandInterp σ) (θ : V → GroundTerm σ) (t : FOLTerm σ V) :
    t.eval (herbrandStructure I) θ = t.subst θ := by
  induction t with
  | var v => rfl
  | app f args ih =>
    simp only [FOLTerm.eval, FOLTerm.subst, herbrandStructure]
    congr 1
    funext i
    exact ih i

/-- In `herbrandStructure I`, a ground atom holds iff it belongs to `I`. -/
@[simp] theorem GroundAtom.eval_herbrandStructure {σ : Signature} (I : HerbrandInterp σ)
    (A : GroundAtom σ) :
    A.eval (herbrandStructure I) ↔ A ∈ I := by
  cases A with
  | mk p args =>
    change ({ pred := p, args := fun i => (args i).eval (herbrandStructure I) } : GroundAtom σ) ∈ I ↔
      ({ pred := p, args := args } : GroundAtom σ) ∈ I
    have hfun : (fun i => (args i).eval (herbrandStructure I)) = args := by
      funext i
      exact GroundTerm.eval_herbrandStructure I (args i)
    rw [hfun]

/-- In `herbrandStructure I`, an atom holds under `θ` iff `A.subst θ ∈ I`. -/
@[simp] theorem Atom.eval_herbrandStructure {σ : Signature} {V : Type}
    (I : HerbrandInterp σ) (θ : V → GroundTerm σ) (A : Atom σ V) :
    A.eval (herbrandStructure I) θ ↔ A.subst θ ∈ I := by
  change ({ pred := A.pred, args := fun i => (A.args i).eval (herbrandStructure I) θ } :
      GroundAtom σ) ∈ I ↔ A.subst θ ∈ I
  have hfun : (fun i => (A.args i).eval (herbrandStructure I) θ) =
      (fun i => (A.args i).subst θ) := by
    funext i
    exact FOLTerm.eval_herbrandStructure I θ (A.args i)
  rw [hfun]
  rfl

/-! ## Section 3: Herbrand Models & the Model Intersection Property -/

/-- A Herbrand interpretation `I` satisfies a ground definite clause `gc` when all body atoms
being in `I` implies the head atom is in `I`. -/
def SatisfiesGroundClause {σ : Signature} (I : HerbrandInterp σ) (gc : GroundClause σ) : Prop :=
  (∀ b ∈ gc.body, b ∈ I) → gc.head ∈ I

/-- A Herbrand interpretation `I` satisfies a definite clause `c` when it satisfies every ground
instance `c.subst θ` of `c`. -/
def SatisfiesClause {σ : Signature} {V : Type} (I : HerbrandInterp σ)
    (c : DefiniteClause σ V) : Prop :=
  ∀ θ : V → GroundTerm σ, SatisfiesGroundClause I (c.subst θ)

/-- A Herbrand interpretation `I` is a Herbrand model of `P` if it satisfies every clause of `P`. -/
def IsHerbrandModel {σ : Signature} {V : Type} (P : LogicProgram σ V)
    (I : HerbrandInterp σ) : Prop :=
  ∀ c ∈ P, SatisfiesClause I c

/-- Herbrand modelhood is equivalent to satisfying every ground instance in `groundInstances P`. -/
theorem isHerbrandModel_iff_groundInstances {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (I : HerbrandInterp σ) :
    IsHerbrandModel P I ↔ ∀ gc ∈ groundInstances P, SatisfiesGroundClause I gc := by
  constructor
  · rintro hM gc ⟨c, hc, θ, rfl⟩
    exact hM c hc θ
  · intro hG c hc θ
    exact hG (c.subst θ) ⟨c, hc, θ, rfl⟩

/-- A Herbrand interpretation `I` is a Herbrand model of `P` iff `herbrandStructure I` is a
general first-order model of `P`. -/
theorem isHerbrandModel_iff_isFOLModel_herbrandStructure {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (I : HerbrandInterp σ) :
    IsHerbrandModel P I ↔ IsFOLModel P (herbrandStructure I) := by
  constructor
  · intro hM c hc θ hbody
    let θ' : V → GroundTerm σ := θ
    change c.head.eval (herbrandStructure I) θ'
    rw [Atom.eval_herbrandStructure I θ' c.head]
    apply hM c hc θ'
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact (Atom.eval_herbrandStructure I θ' a).mp (hbody a ha)
  · intro hM c hc θ hbody
    have hev := hM c hc θ (fun a ha =>
      (Atom.eval_herbrandStructure I θ a).mpr (hbody (a.subst θ) (List.mem_map_of_mem ha)))
    exact (Atom.eval_herbrandStructure I θ c.head).mp hev

/-- Every general first-order model `ℳ` of `P` induces a Herbrand model
`inducedHerbrandInterp ℳ` of `P` (Van Emden & Kowalski 1976, §4). -/
theorem isHerbrandModel_inducedHerbrandInterp {σ : Signature} {V : Type}
    {P : LogicProgram σ V} {ℳ : FOLStructure σ} (hM : IsFOLModel P ℳ) :
    IsHerbrandModel P (inducedHerbrandInterp ℳ) := by
  intro c hc θ hbody
  change (c.head.subst θ).eval ℳ
  rw [Atom.eval_subst]
  apply hM c hc (fun v => (θ v).eval ℳ)
  intro a ha
  exact (Atom.eval_subst ℳ θ a).mp (hbody (a.subst θ) (List.mem_map_of_mem ha))

/-- **Definite-Horn Satisfiability:** the full Herbrand base `Set.univ` is always a Herbrand
model of every definite Horn program `P`. -/
theorem isHerbrandModel_univ {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    IsHerbrandModel P Set.univ :=
  fun _ _ _ _ => Set.mem_univ _

/-- Every definite Horn logic program has at least one Herbrand model. -/
theorem definite_program_satisfiable {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    ∃ I : HerbrandInterp σ, IsHerbrandModel P I :=
  ⟨Set.univ, isHerbrandModel_univ P⟩

/-- **Model Intersection Property (Van Emden & Kowalski 1976, §5):**
The intersection `⋂₀ ℱ` of any family `ℱ` of Herbrand models of a definite Horn program `P`
is again a Herbrand model of `P`. -/
theorem vek76_herbrand_model_intersection {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (ℱ : Set (HerbrandInterp σ))
    (hℱ : ∀ I ∈ ℱ, IsHerbrandModel P I) :
    IsHerbrandModel P (⋂₀ ℱ) := by
  intro c hc θ hbody
  rw [Set.mem_sInter]
  intro I hI
  exact hℱ I hI c hc θ fun b hb => Set.mem_sInter.mp (hbody b hb) I hI

/-- Indexed form of the Model Intersection Property for any family `I : ι → HerbrandInterp σ`. -/
theorem vek76_herbrand_model_iInter {σ : Signature} {V : Type} {ι : Sort*}
    (P : LogicProgram σ V) (I : ι → HerbrandInterp σ)
    (hI : ∀ i, IsHerbrandModel P (I i)) :
    IsHerbrandModel P (⋂ i, I i) := by
  intro c hc θ hbody
  rw [Set.mem_iInter]
  intro i
  exact hI i c hc θ fun b hb => Set.mem_iInter.mp (hbody b hb) i

/-- Binary intersection of two Herbrand models of a definite Horn program is a Herbrand model. -/
theorem isHerbrandModel_inter {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I J : HerbrandInterp σ} (hI : IsHerbrandModel P I) (hJ : IsHerbrandModel P J) :
    IsHerbrandModel P (I ∩ J) := by
  intro c hc θ hbody
  exact ⟨hI c hc θ fun b hb => (hbody b hb).1, hJ c hc θ fun b hb => (hbody b hb).2⟩

/-- The **Least Herbrand Model** `M_P = ⋂ { I | IsHerbrandModel P I }` of a definite Horn
logic program `P`. -/
def leastHerbrandModel {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    HerbrandInterp σ :=
  ⋂₀ { I : HerbrandInterp σ | IsHerbrandModel P I }

/-- `leastHerbrandModel P` is itself a Herbrand model of `P`. -/
theorem isHerbrandModel_leastHerbrandModel {σ : Signature} {V : Type}
    (P : LogicProgram σ V) :
    IsHerbrandModel P (leastHerbrandModel P) :=
  vek76_herbrand_model_intersection P { I | IsHerbrandModel P I } (fun _ h => h)

/-- `leastHerbrandModel P` is contained in every Herbrand model of `P`. -/
theorem leastHerbrandModel_subset {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I : HerbrandInterp σ} (hI : IsHerbrandModel P I) :
    leastHerbrandModel P ⊆ I :=
  Set.sInter_subset_of_mem hI

/-- Uniqueness of the least Herbrand model. -/
theorem leastHerbrandModel_unique {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {M : HerbrandInterp σ} (hM : IsHerbrandModel P M)
    (hmin : ∀ I, IsHerbrandModel P I → M ⊆ I) :
    M = leastHerbrandModel P :=
  Set.Subset.antisymm
    (hmin (leastHerbrandModel P) (isHerbrandModel_leastHerbrandModel P))
    (leastHerbrandModel_subset hM)

/-- Herbrand logical consequence: `P ⊨_H A` iff every Herbrand model of `P` contains `A`. -/
def HerbrandEntails {σ : Signature} {V : Type} (P : LogicProgram σ V) (A : GroundAtom σ) :
    Prop :=
  ∀ I : HerbrandInterp σ, IsHerbrandModel P I → A ∈ I

/-- General first-order logical consequence: `P ⊨_FOL A` iff every first-order model of `P`
satisfies the ground atom `A`. -/
def FOLEntails {σ : Signature} {V : Type} (P : LogicProgram σ V) (A : GroundAtom σ) :
    Prop :=
  ∀ ℳ : FOLStructure σ, IsFOLModel P ℳ → A.eval ℳ

/-- Membership in `leastHerbrandModel P` is identical to Herbrand logical consequence. -/
theorem mem_leastHerbrandModel_iff_herbrandEntails {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    A ∈ leastHerbrandModel P ↔ HerbrandEntails P A :=
  Set.mem_sInter

/-- **Herbrand Model Adequacy (Van Emden & Kowalski 1976, §4–5):**
A ground atom `A` is a logical consequence of `P` across all first-order structures iff it
holds in all Herbrand models of `P`. -/
theorem herbrandEntails_iff_folEntails {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    HerbrandEntails P A ↔ FOLEntails P A := by
  constructor
  · intro hH ℳ hM
    exact hH (inducedHerbrandInterp ℳ) (isHerbrandModel_inducedHerbrandInterp hM)
  · intro hF I hI
    have hFM : IsFOLModel P (herbrandStructure I) :=
      (isHerbrandModel_iff_isFOLModel_herbrandStructure P I).mp hI
    exact (GroundAtom.eval_herbrandStructure I A).mp (hF (herbrandStructure I) hFM)

/-- Membership in `leastHerbrandModel P` coincides with general first-order entailment
`FOLEntails P A`. -/
theorem mem_leastHerbrandModel_iff_folEntails {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (A : GroundAtom σ) :
    A ∈ leastHerbrandModel P ↔ FOLEntails P A :=
  (mem_leastHerbrandModel_iff_herbrandEntails P A).trans
    (herbrandEntails_iff_folEntails P A)

/-- Least Herbrand models are monotone in the program under clause inclusion. -/
theorem leastHerbrandModel_mono {σ : Signature} {V : Type} {P Q : LogicProgram σ V}
    (h : ∀ c ∈ P, c ∈ Q) :
    leastHerbrandModel P ⊆ leastHerbrandModel Q := by
  apply leastHerbrandModel_subset
  intro c hc
  exact isHerbrandModel_leastHerbrandModel Q c (h c hc)

/-! ## Section 4: Immediate Consequence Operator `T_P`, Monotonicity, and `ω`-Continuity -/

/-- The **Immediate Consequence Operator** `T_P : HerbrandInterp σ → HerbrandInterp σ`
(Van Emden & Kowalski 1976, §6): `A ∈ T_P I` iff `P` has a ground instance `A ← body` whose
body atoms all lie in `I`. -/
def immediateConsequence {σ : Signature} {V : Type} (P : LogicProgram σ V)
    (I : HerbrandInterp σ) : HerbrandInterp σ :=
  { A | ∃ gc ∈ groundInstances P, gc.head = A ∧ ∀ b ∈ gc.body, b ∈ I }

/-- Membership characterization for `immediateConsequence P I`. -/
theorem mem_immediateConsequence_iff {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I : HerbrandInterp σ} {A : GroundAtom σ} :
    A ∈ immediateConsequence P I ↔
      ∃ gc ∈ groundInstances P, gc.head = A ∧ ∀ b ∈ gc.body, b ∈ I :=
  Iff.rfl

/-- `immediateConsequence P` is monotone with respect to subset inclusion. -/
theorem immediateConsequence_mono {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    Monotone (immediateConsequence P) := by
  intro I J hIJ A ⟨gc, hgc, hhead, hbody⟩
  exact ⟨gc, hgc, hhead, fun b hb => hIJ (hbody b hb)⟩

/-- `immediateConsequence P` packaged as a Mathlib order homomorphism (`OrderHom`) on the
complete lattice `HerbrandInterp σ = Set (GroundAtom σ)`. -/
def immediateConsequenceHom {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    HerbrandInterp σ →o HerbrandInterp σ :=
  ⟨immediateConsequence P, immediateConsequence_mono P⟩

/-- Evaluation lemma for `immediateConsequenceHom`. -/
@[simp] theorem immediateConsequenceHom_apply {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (I : HerbrandInterp σ) :
    immediateConsequenceHom P I = immediateConsequence P I :=
  rfl

/-- **Prefixpoint Characterization of Herbrand Models (Van Emden & Kowalski 1976, §6):**
A Herbrand interpretation `I` is a model of `P` if and only if `I` is a prefixpoint of `T_P`
(`T_P I ⊆ I`). -/
theorem isHerbrandModel_iff_prefixpoint {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (I : HerbrandInterp σ) :
    IsHerbrandModel P I ↔ immediateConsequence P I ⊆ I := by
  rw [isHerbrandModel_iff_groundInstances]
  constructor
  · rintro hM A ⟨gc, hgc, rfl, hbody⟩
    exact hM gc hgc hbody
  · intro hpre gc hgc hbody
    exact hpre ⟨gc, hgc, rfl, hbody⟩

/-- **Finite-Support Compactness of `T_P`:** `A ∈ T_P I` iff `A ∈ T_P F` for some finite
subset `F ⊆ I` (witnessed by the finite clause body). -/
theorem mem_immediateConsequence_iff_finset {σ : Signature} {V : Type}
    (P : LogicProgram σ V) (I : HerbrandInterp σ) (A : GroundAtom σ)
    [DecidableEq (GroundAtom σ)] :
    A ∈ immediateConsequence P I ↔
      ∃ F : Finset (GroundAtom σ), (F : Set (GroundAtom σ)) ⊆ I ∧
        A ∈ immediateConsequence P (F : Set (GroundAtom σ)) := by
  constructor
  · rintro ⟨gc, hgc, hhead, hbody⟩
    refine ⟨gc.body.toFinset, ?_, gc, hgc, hhead, ?_⟩
    · intro b hb
      exact hbody b (List.mem_toFinset.mp hb)
    · intro b hb
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hb)
  · rintro ⟨F, hFI, hA⟩
    exact immediateConsequence_mono P hFI hA

/-- Helper: in any directed family of sets, every finite list of elements contained in the
union is contained in a single member of the family. -/
theorem exists_mem_of_list_subset_directed_iUnion {α : Type*} {ι : Type*} [Nonempty ι]
    {F : ι → Set α} (hdir : Directed (· ⊆ ·) F) :
    ∀ (L : List α), (∀ x ∈ L, x ∈ ⋃ i, F i) → ∃ i, ∀ x ∈ L, x ∈ F i
  | [], _ =>
    let ⟨i0⟩ := ‹Nonempty ι›
    ⟨i0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: as, h => by
    have ha : a ∈ ⋃ i, F i := h a List.mem_cons_self
    rcases Set.mem_iUnion.mp ha with ⟨i1, hi1⟩
    have has : ∃ i2, ∀ x ∈ as, x ∈ F i2 :=
      exists_mem_of_list_subset_directed_iUnion hdir as
        (fun x hx => h x (List.mem_cons_of_mem a hx))
    rcases has with ⟨i2, hi2⟩
    rcases hdir i1 i2 with ⟨k, hk1, hk2⟩
    refine ⟨k, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hk1 hi1
    · exact hk2 (hi2 x hmem)

/-- **Scott Directed Continuity of `T_P`:** For every nonempty directed family of Herbrand
interpretations `F : ι → HerbrandInterp σ`, `T_P (⋃ i, F i) = ⋃ i, T_P (F i)`. -/
theorem immediateConsequence_directed_iUnion {σ : Signature} {V : Type} {ι : Type*}
    [Nonempty ι] (P : LogicProgram σ V) {F : ι → HerbrandInterp σ}
    (hdir : Directed (· ⊆ ·) F) :
    immediateConsequence P (⋃ i, F i) = ⋃ i, immediateConsequence P (F i) := by
  apply Set.Subset.antisymm
  · rintro A ⟨gc, hgc, hhead, hbody⟩
    rcases exists_mem_of_list_subset_directed_iUnion hdir gc.body hbody with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, gc, hgc, hhead, hi⟩
  · refine Set.iUnion_subset fun i => ?_
    exact immediateConsequence_mono P (Set.subset_iUnion F i)

/-- **Theorem (`ω`-Continuity of `T_P`, Van Emden & Kowalski 1976, §6):**
For every ascending `ω`-chain `I : ℕ → HerbrandInterp σ` (`Monotone I`),
`T_P (⋃ n, I n) = ⋃ n, T_P (I n)`. -/
theorem immediateConsequence_omega_continuous {σ : Signature} {V : Type}
    (P : LogicProgram σ V) {I : ℕ → HerbrandInterp σ} (hI : Monotone I) :
    immediateConsequence P (⋃ n : ℕ, I n) = ⋃ n : ℕ, immediateConsequence P (I n) :=
  immediateConsequence_directed_iUnion P hI.directed_le

/-- Kleene `n`-th bottom-up iterate `T_P^[n](∅)` starting from the empty Herbrand
interpretation. -/
def tpIter {σ : Signature} {V : Type} (P : LogicProgram σ V) (n : ℕ) : HerbrandInterp σ :=
  (immediateConsequence P)^[n] ∅

/-- Zero-th Kleene iterate is the empty Herbrand interpretation. -/
@[simp] theorem tpIter_zero {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    tpIter P 0 = ∅ :=
  rfl

/-- Successor Kleene iterate applies `T_P` once more: `T_P^[n+1](∅) = T_P (T_P^[n](∅))`. -/
@[simp] theorem tpIter_succ {σ : Signature} {V : Type} (P : LogicProgram σ V) (n : ℕ) :
    tpIter P (n + 1) = immediateConsequence P (tpIter P n) :=
  Function.iterate_succ_apply' (immediateConsequence P) n ∅

/-- The Kleene iterates `T_P^[n](∅)` form an ascending chain. -/
theorem tpIter_mono {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    Monotone (tpIter P) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    simp only [tpIter_zero, Set.empty_subset]
  | succ k ih =>
    rw [tpIter_succ, tpIter_succ]
    exact immediateConsequence_mono P ih

/-- Every Kleene iterate `T_P^[n](∅)` is contained in every prefixpoint `I` of `T_P`. -/
theorem tpIter_subset_of_prefixpoint {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I : HerbrandInterp σ} (hI : immediateConsequence P I ⊆ I) :
    ∀ n : ℕ, tpIter P n ⊆ I
  | 0 => Set.empty_subset I
  | n + 1 => by
    rw [tpIter_succ]
    exact (immediateConsequence_mono P (tpIter_subset_of_prefixpoint hI n)).trans hI

/-- Every Kleene iterate `T_P^[n](∅)` is contained in every Herbrand model of `P`. -/
theorem tpIter_subset_of_model {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I : HerbrandInterp σ} (hI : IsHerbrandModel P I) (n : ℕ) :
    tpIter P n ⊆ I :=
  tpIter_subset_of_prefixpoint ((isHerbrandModel_iff_prefixpoint P I).mp hI) n

/-- Kleene iterates are monotone in the logic program under clause inclusion. -/
theorem tpIter_program_mono {σ : Signature} {V : Type} {P Q : LogicProgram σ V}
    (h : ∀ c ∈ P, c ∈ Q) :
    ∀ n : ℕ, tpIter P n ⊆ tpIter Q n
  | 0 => Set.Subset.rfl
  | n + 1 => by
    rw [tpIter_succ, tpIter_succ]
    intro A ⟨gc, hgc, hhead, hbody⟩
    exact ⟨gc, groundInstances_mono h hgc, hhead, fun b hb => tpIter_program_mono h n (hbody b hb)⟩

/-- The Kleene `ω`-closure `T_P ↑ ω := ⋃ n : ℕ, T_P^[n](∅)`. -/
def tpOmega {σ : Signature} {V : Type} (P : LogicProgram σ V) : HerbrandInterp σ :=
  ⋃ n : ℕ, tpIter P n

/-- Every Kleene iterate is contained in `tpOmega P`. -/
theorem tpIter_subset_tpOmega {σ : Signature} {V : Type} (P : LogicProgram σ V) (n : ℕ) :
    tpIter P n ⊆ tpOmega P :=
  Set.subset_iUnion (tpIter P) n

/-- `tpOmega P` is contained in every prefixpoint of `T_P`. -/
theorem tpOmega_subset_of_prefixpoint {σ : Signature} {V : Type} {P : LogicProgram σ V}
    {I : HerbrandInterp σ} (hI : immediateConsequence P I ⊆ I) :
    tpOmega P ⊆ I :=
  Set.iUnion_subset (tpIter_subset_of_prefixpoint hI)

/-- By `ω`-continuity, `tpOmega P` is an exact fixed point of `T_P`:
`T_P (⋃ n, T_P^[n](∅)) = ⋃ n, T_P^[n](∅)`. -/
theorem immediateConsequence_tpOmega {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    immediateConsequence P (tpOmega P) = tpOmega P := by
  rw [tpOmega, immediateConsequence_omega_continuous P (tpIter_mono P)]
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n => ?_
    rw [← tpIter_succ]
    exact Set.subset_iUnion (tpIter P) (n + 1)
  · refine Set.iUnion_subset fun n => ?_
    cases n with
    | zero =>
      simp only [tpIter_zero, Set.empty_subset]
    | succ k =>
      rw [tpIter_succ]
      exact Set.subset_iUnion (fun m => immediateConsequence P (tpIter P m)) k

/-- `tpOmega P` is a Herbrand model of `P`. -/
theorem isHerbrandModel_tpOmega {σ : Signature} {V : Type} (P : LogicProgram σ V) :
    IsHerbrandModel P (tpOmega P) :=
  (isHerbrandModel_iff_prefixpoint P (tpOmega P)).mpr
    (le_of_eq (immediateConsequence_tpOmega P))

end PNP.VEK76HerbrandAndImmediateCore
