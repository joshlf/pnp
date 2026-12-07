/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore

/-!
# Syntactic Multilinear Formulas, Circuits, and Raz's Log-Product Decomposition

This module builds the syntactic multilinear formula and circuit foundations for Ran Raz's
(*STOC 2004* / *J. ACM* 56(2), 2009) unconditional `n^{Ω(log n)}` lower bounds on syntactic
multilinear formulas computing the Permanent and Determinant over any field, as well as Raz's
(*FOCS 2004* / *Theory of Computing* 2006) separation of syntactic multilinear formulas from
syntactic multilinear circuits and general `VP`.

Prior work in `cslib-frontier` (`SetMultilinearLowerBound.lean`, Limaye–Srinivasan–Tavenas 2021;
`Permanent/Formula.lean`, Valiant projection) mechanizes constant-depth set-multilinear lower bounds
for iterated matrix multiplication and Valiant's projection framework. By contrast, this chain
formalizes **unbounded-depth** syntactic multilinear formula lower bounds (`n^{Ω(log n)}` for
`Perm` and `Det` over arbitrary fields) and the strict separation
`MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`.

## Contents

1. **Variable-Support Discipline (`DependsOnlyOn`):**
   - Formal predicate asserting that every monomial in the support of `P : MvPolynomial (Fin n) R`
     uses only variables in `V : Finset (Fin n)`, closed under `0`, constants, variables, sums,
     products, scalar multiplication, and coefficient-ring homomorphisms `MvPolynomial.map`.
2. **Syntactic Multilinear Arithmetic Formulas (`RawMLFormula`, `MultilinearFormula`):**
   - Binary `{const, var, smul, add, mul}` arithmetic formulas with syntactic variable sets `vars`,
     size `size`, disjoint-variable multiplication invariant `IsSyntacticMultilinear`, formal
     polynomial semantics `toMvPoly`, compilation to `ArithCirc`, and the variable-projection
     combinator `project` lifting a formula over `F` on `n` variables into a formula over
     `MvPolynomial (Fin n) F` on a `k`-variable subset while preserving exact tree structure.
3. **Syntactic Multilinear Arithmetic Circuits (`MultilinearCirc`):**
   - Extends `PNP.AlgebraicNaturalProofsCore.ArithDAG` with per-wire syntactic variable sets
     `varsWires`, proves `degree ≤ vars.card ≤ n` for every syntactic multilinear DAG, and
     compiles every `MultilinearFormula` into a `MultilinearCirc` of linear size.
4. **One-Hole Contexts & Raz's Log-Product Decomposition (`raz_log_product_decomposition`):**
   - Formalizes one-hole formula contexts `FormulaCtx` with exact linearity
     `E.plug u = E.plug 0 + E.sideProd * u` and balanced `(1/3)`–`(2/3)` heavy-path splitting.
   - Proves over every commutative semiring `R` that any `MultilinearFormula R n` of size `s`
     decomposes into at most `s` disjoint-block products `BlockProd R n`, each either missing
     at least `Δ` variables (`covered.card + Δ ≤ n`) or containing at least `logSteps n Δ`
     pairwise disjoint variable blocks of cardinality at least `Δ`.
5. **Canonical Permanent and Determinant Polynomials (`permPoly`, `detPoly`):**
   - Defines `permPoly` and `detPoly` over `MvPolynomial (Fin (n * n)) F` and connects `detPoly`
     directly to `birdDetDAG_toMvPoly`.
-/

namespace PNP.MultilinearFormulaAndLogProdCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Variable Support (`DependsOnlyOn`) for `MvPolynomial` -/

/-- A multivariate polynomial `P : MvPolynomial (Fin n) R` depends only on variables in
`V : Finset (Fin n)` if every monomial in its support has exponent `0` outside `V`. -/
def DependsOnlyOn {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (V : Finset (Fin n)) : Prop :=
  ∀ m ∈ P.support, ∀ i : Fin n, m i ≠ 0 → i ∈ V

/-- Monotonicity of `DependsOnlyOn` under enlargement of the variable set. -/
theorem dependsOnlyOn_mono {R : Type} [CommSemiring R] {n : Nat}
    {P : MvPolynomial (Fin n) R} {V W : Finset (Fin n)}
    (hVW : V ⊆ W) (hP : DependsOnlyOn P V) : DependsOnlyOn P W :=
  fun m hm i hi => hVW (hP m hm i hi)

/-- Any variable outside `V` forces the coefficient of a monomial using it to vanish. -/
theorem coeff_eq_zero_of_dependsOnlyOn {R : Type} [CommSemiring R] {n : Nat}
    {P : MvPolynomial (Fin n) R} {V : Finset (Fin n)} (hP : DependsOnlyOn P V)
    {m : Fin n →₀ Nat} {i : Fin n} (hmi : m i ≠ 0) (hiV : i ∉ V) :
    P.coeff m = 0 := by
  by_contra hne
  have hm : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  exact hiV (hP m hm i hmi)

/-- The zero polynomial depends on the empty variable set. -/
theorem dependsOnlyOn_zero {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) : DependsOnlyOn (0 : MvPolynomial (Fin n) R) V := by
  intro m hm
  simp at hm

/-- Every constant polynomial `MvPolynomial.C c` depends on any variable set `V`. -/
theorem dependsOnlyOn_C {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (V : Finset (Fin n)) : DependsOnlyOn (MvPolynomial.C c : MvPolynomial (Fin n) R) V := by
  intro m hm i hmi
  have h0 : m = 0 := by
    have hcoeff : (MvPolynomial.C c : MvPolynomial (Fin n) R).coeff m ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_C] at hcoeff
    by_contra hne
    exact hcoeff (by simp [Ne.symm hne])
  subst h0
  simp at hmi

/-- Variable `MvPolynomial.X i` depends only on `V` whenever `i ∈ V`. -/
theorem dependsOnlyOn_X {R : Type} [CommSemiring R] {n : Nat}
    {i : Fin n} {V : Finset (Fin n)} (hi : i ∈ V) :
    DependsOnlyOn (MvPolynomial.X i : MvPolynomial (Fin n) R) V := by
  intro m hm j hmj
  have hcoeff : (MvPolynomial.X i : MvPolynomial (Fin n) R).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hcoeff
  have hms : Finsupp.single i 1 = m := by
    by_contra hne
    exact hcoeff (by simp [hne])
  subst hms
  by_cases hji : j = i
  · subst hji; exact hi
  · exfalso; exact hmj (Finsupp.single_eq_of_ne hji)

/-- `DependsOnlyOn` is closed under polynomial addition. -/
theorem dependsOnlyOn_add {R : Type} [CommSemiring R] {n : Nat}
    {P Q : MvPolynomial (Fin n) R} {V : Finset (Fin n)}
    (hP : DependsOnlyOn P V) (hQ : DependsOnlyOn Q V) :
    DependsOnlyOn (P + Q) V := by
  classical
  intro m hm i hmi
  have hmem := MvPolynomial.support_add hm
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact hP m h1 i hmi
  · exact hQ m h2 i hmi

/-- `DependsOnlyOn` is closed under scalar multiplication. -/
theorem dependsOnlyOn_smul {R : Type} [CommSemiring R] {n : Nat}
    {P : MvPolynomial (Fin n) R} {V : Finset (Fin n)} (c : R)
    (hP : DependsOnlyOn P V) : DependsOnlyOn (c • P) V := by
  intro m hm i hmi
  have hcoeff : (c • P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  have hp : P.coeff m ≠ 0 := fun h0 => hcoeff (by simp [h0])
  exact hP m (MvPolynomial.mem_support_iff.mpr hp) i hmi

/-- `DependsOnlyOn` is closed under multiplication on the union of supports. -/
theorem dependsOnlyOn_mul {R : Type} [CommSemiring R] {n : Nat}
    {P Q : MvPolynomial (Fin n) R} {V W : Finset (Fin n)}
    (hP : DependsOnlyOn P V) (hQ : DependsOnlyOn Q W) :
    DependsOnlyOn (P * Q) (V ∪ W) := by
  classical
  intro m hm i hmi
  have hcoeff : (P * Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_mul] at hcoeff
  obtain ⟨⟨a, b⟩, hab, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have ha : P.coeff a ≠ 0 := fun h0 => hprod (by simp [h0])
  have hb : Q.coeff b ≠ 0 := fun h0 => hprod (by simp [h0])
  have hsum : a + b = m := Finset.mem_antidiagonal.mp hab
  have hai_or : a i ≠ 0 ∨ b i ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hmi
    rw [← hsum, Finsupp.add_apply, hboth.1, hboth.2]
  rcases hai_or with hai | hbi
  · exact Finset.mem_union_left W (hP a (MvPolynomial.mem_support_iff.mpr ha) i hai)
  · exact Finset.mem_union_right V (hQ b (MvPolynomial.mem_support_iff.mpr hb) i hbi)

/-- Coefficient ring homomorphisms `MvPolynomial.map ψ` preserve `DependsOnlyOn`. -/
theorem dependsOnlyOn_map {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) {P : MvPolynomial (Fin n) R} {V : Finset (Fin n)}
    (hP : DependsOnlyOn P V) : DependsOnlyOn (MvPolynomial.map ψ P) V := by
  intro m hm i hmi
  have hcoeff : (MvPolynomial.map ψ P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_map] at hcoeff
  have hp : P.coeff m ≠ 0 := fun h0 => hcoeff (by simp [h0])
  exact hP m (MvPolynomial.mem_support_iff.mpr hp) i hmi

/-! ## Section 2: Syntactic Multilinear Formulas (`RawMLFormula`, `MultilinearFormula`) -/

/-- Raw tree-structured arithmetic formula over coefficient type `F` in `n` variables,
supporting constants, variables, scalar multiplication, addition, and multiplication. -/
inductive RawMLFormula (F : Type) (n : Nat) where
  | const : F → RawMLFormula F n
  | var : Fin n → RawMLFormula F n
  | smul : F → RawMLFormula F n → RawMLFormula F n
  | add : RawMLFormula F n → RawMLFormula F n → RawMLFormula F n
  | mul : RawMLFormula F n → RawMLFormula F n → RawMLFormula F n
  deriving DecidableEq

namespace RawMLFormula

/-- Syntactic node count (`size`) of a `RawMLFormula F n`. -/
def size {F : Type} {n : Nat} : RawMLFormula F n → Nat
  | .const _ => 1
  | .var _ => 1
  | .smul _ a => 1 + a.size
  | .add a b => 1 + a.size + b.size
  | .mul a b => 1 + a.size + b.size

/-- Every `RawMLFormula` has strictly positive `size`. -/
theorem size_pos {F : Type} {n : Nat} : ∀ Φ : RawMLFormula F n, 0 < Φ.size
  | .const _ | .var _ => Nat.one_pos
  | .smul _ _ | .add _ _ | .mul _ _ => by simp [size]

/-- Syntactic set of variables appearing in a `RawMLFormula F n`. -/
def vars {F : Type} {n : Nat} : RawMLFormula F n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .smul _ a => a.vars
  | .add a b => a.vars ∪ b.vars
  | .mul a b => a.vars ∪ b.vars

/-- Syntactic multilinearity invariant: every multiplication gate multiplies two subformulas
whose syntactic variable sets are disjoint. -/
def IsSyntacticMultilinear {F : Type} {n : Nat} : RawMLFormula F n → Prop
  | .const _ => True
  | .var _ => True
  | .smul _ a => a.IsSyntacticMultilinear
  | .add a b => a.IsSyntacticMultilinear ∧ b.IsSyntacticMultilinear
  | .mul a b => a.IsSyntacticMultilinear ∧ b.IsSyntacticMultilinear ∧ Disjoint a.vars b.vars

/-- Evaluate a `RawMLFormula F n` in any commutative semiring `R` via `φ : F →+* R`. -/
def evalRing {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) : RawMLFormula F n → R
  | .const c => φ c
  | .var i => x i
  | .smul c a => φ c * a.evalRing φ x
  | .add a b => a.evalRing φ x + b.evalRing φ x
  | .mul a b => a.evalRing φ x * b.evalRing φ x

/-- Pointwise evaluation of `Φ : RawMLFormula F n` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat} (Φ : RawMLFormula F n) (x : Fin n → F) : F :=
  Φ.evalRing (RingHom.id F) x

/-- Formal multivariate polynomial in `MvPolynomial (Fin n) F` computed by `Φ`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (Φ : RawMLFormula F n) : MvPolynomial (Fin n) F :=
  Φ.evalRing MvPolynomial.C MvPolynomial.X

/-- Simp lemma for `(const c).toMvPoly`. -/
@[simp] theorem toMvPoly_const {F : Type} [CommSemiring F] {n : Nat} (c : F) :
    (RawMLFormula.const c : RawMLFormula F n).toMvPoly = MvPolynomial.C c := rfl

/-- Simp lemma for `(var i).toMvPoly`. -/
@[simp] theorem toMvPoly_var {F : Type} [CommSemiring F] {n : Nat} (i : Fin n) :
    (RawMLFormula.var i : RawMLFormula F n).toMvPoly = MvPolynomial.X i := rfl

/-- Simp lemma for `(smul c a).toMvPoly`. -/
@[simp] theorem toMvPoly_smul {F : Type} [CommSemiring F] {n : Nat}
    (c : F) (a : RawMLFormula F n) :
    (RawMLFormula.smul c a).toMvPoly = MvPolynomial.C c * a.toMvPoly := rfl

/-- Simp lemma for `(add a b).toMvPoly`. -/
@[simp] theorem toMvPoly_add {F : Type} [CommSemiring F] {n : Nat}
    (a b : RawMLFormula F n) :
    (RawMLFormula.add a b).toMvPoly = a.toMvPoly + b.toMvPoly := rfl

/-- Simp lemma for `(mul a b).toMvPoly`. -/
@[simp] theorem toMvPoly_mul {F : Type} [CommSemiring F] {n : Nat}
    (a b : RawMLFormula F n) :
    (RawMLFormula.mul a b).toMvPoly = a.toMvPoly * b.toMvPoly := rfl

/-- `Φ.toMvPoly` depends only on the syntactic variables `Φ.vars`. -/
theorem toMvPoly_dependsOnlyOn {F : Type} [CommSemiring F] {n : Nat} :
    ∀ Φ : RawMLFormula F n, DependsOnlyOn Φ.toMvPoly Φ.vars
  | .const c => dependsOnlyOn_C c ∅
  | .var i => dependsOnlyOn_X (Finset.mem_singleton_self i)
  | .smul c a => by
      rw [toMvPoly_smul, ← MvPolynomial.smul_eq_C_mul]
      exact dependsOnlyOn_smul c (toMvPoly_dependsOnlyOn a)
  | .add a b =>
      dependsOnlyOn_add
        (dependsOnlyOn_mono Finset.subset_union_left (toMvPoly_dependsOnlyOn a))
        (dependsOnlyOn_mono Finset.subset_union_right (toMvPoly_dependsOnlyOn b))
  | .mul a b =>
      dependsOnlyOn_mul (toMvPoly_dependsOnlyOn a) (toMvPoly_dependsOnlyOn b)

/-- Compile a `RawMLFormula F n` into an `ArithCirc F n` from `AlgebraicNaturalProofsCore`. -/
def toArithCirc {F : Type} {n : Nat} : RawMLFormula F n → ArithCirc F n
  | .const c => .const c
  | .var i => .var i
  | .smul c a => .mul (.const c) a.toArithCirc
  | .add a b => .add a.toArithCirc b.toArithCirc
  | .mul a b => .mul a.toArithCirc b.toArithCirc

/-- `toArithCirc` preserves formal polynomials identically. -/
theorem toArithCirc_toMvPoly {F : Type} [CommSemiring F] {n : Nat} :
    ∀ Φ : RawMLFormula F n, Φ.toArithCirc.toMvPoly = Φ.toMvPoly
  | .const _ => rfl
  | .var _ => rfl
  | .smul c a => by
      simp [toArithCirc, ArithCirc.toMvPoly, ArithCirc.evalRing, toMvPoly_smul,
        ← toArithCirc_toMvPoly a]
  | .add a b => by
      simp [toArithCirc, ArithCirc.toMvPoly, ArithCirc.evalRing, toMvPoly_add,
        ← toArithCirc_toMvPoly a, ← toArithCirc_toMvPoly b]
  | .mul a b => by
      simp [toArithCirc, ArithCirc.toMvPoly, ArithCirc.evalRing, toMvPoly_mul,
        ← toArithCirc_toMvPoly a, ← toArithCirc_toMvPoly b]

/-- Compiling `RawMLFormula` to `ArithCirc` at most doubles the gate count. -/
theorem toArithCirc_size_le {F : Type} {n : Nat} :
    ∀ Φ : RawMLFormula F n, Φ.toArithCirc.size ≤ 2 * Φ.size
  | .const _ | .var _ => by simp [toArithCirc, ArithCirc.size, size]
  | .smul _ a => by
      have ih := toArithCirc_size_le a
      simp only [toArithCirc, ArithCirc.size, size]
      omega
  | .add a b | .mul a b => by
      have iha := toArithCirc_size_le a
      have ihb := toArithCirc_size_le b
      simp only [toArithCirc, ArithCirc.size, size]
      omega

/-- Lift a formula over `F` on `n` variables into a formula over `MvPolynomial (Fin n) F`
on `k` selected variables given a partial inverse `inv : Fin n → Option (Fin k)`: variables
mapped to `some j` remain active variables `var j`, while variables mapped to `none` become
symbolic coefficients `const (MvPolynomial.X v)`. -/
noncomputable def project {F : Type} [CommSemiring F] {n k : Nat}
    (inv : Fin n → Option (Fin k)) :
    RawMLFormula F n → RawMLFormula (MvPolynomial (Fin n) F) k
  | .const c => .const (MvPolynomial.C c)
  | .var v =>
      match inv v with
      | some j => .var j
      | none => .const (MvPolynomial.X v)
  | .smul c a => .smul (MvPolynomial.C c) (a.project inv)
  | .add a b => .add (a.project inv) (b.project inv)
  | .mul a b => .mul (a.project inv) (b.project inv)

/-- `project` preserves syntactic formula size identically. -/
theorem project_size {F : Type} [CommSemiring F] {n k : Nat}
    (inv : Fin n → Option (Fin k)) :
    ∀ Φ : RawMLFormula F n, (Φ.project inv).size = Φ.size
  | .const _ => rfl
  | .var v => by unfold project; cases inv v <;> rfl
  | .smul _ a => by simp [project, size, project_size inv a]
  | .add a b => by simp [project, size, project_size inv a, project_size inv b]
  | .mul a b => by simp [project, size, project_size inv a, project_size inv b]

/-- Variable membership characterization for `project` when `inv` is a partial inverse to `emb`. -/
theorem mem_vars_project_iff {F : Type} [CommSemiring F] {n k : Nat}
    (emb : Fin k → Fin n) (inv : Fin n → Option (Fin k))
    (hleft : ∀ j : Fin k, inv (emb j) = some j)
    (hright : ∀ (v : Fin n) (j : Fin k), inv v = some j → emb j = v) :
    ∀ (Φ : RawMLFormula F n) (j : Fin k), j ∈ (Φ.project inv).vars ↔ emb j ∈ Φ.vars
  | .const _, _ => by simp [project, vars]
  | .var v, j => by
      simp only [project, vars, Finset.mem_singleton]
      cases h : inv v with
      | none =>
          simp only [vars, Finset.notMem_empty, false_iff]
          intro heq
          subst heq
          rw [hleft j] at h
          cases h
      | some j' =>
          simp only [vars, Finset.mem_singleton]
          constructor
          · intro hj; subst hj; exact hright v j h
          · intro heq; subst heq; rw [hleft j] at h; exact Option.some.inj h
  | .smul _ a, j => mem_vars_project_iff emb inv hleft hright a j
  | .add a b, j => by
      simp [project, vars, mem_vars_project_iff emb inv hleft hright a j,
        mem_vars_project_iff emb inv hleft hright b j]
  | .mul a b, j => by
      simp [project, vars, mem_vars_project_iff emb inv hleft hright a j,
        mem_vars_project_iff emb inv hleft hright b j]

/-- `project` preserves syntactic multilinearity whenever `inv` is a partial inverse to `emb`. -/
theorem project_isSyntacticMultilinear {F : Type} [CommSemiring F] {n k : Nat}
    (emb : Fin k → Fin n) (inv : Fin n → Option (Fin k))
    (hleft : ∀ j : Fin k, inv (emb j) = some j)
    (hright : ∀ (v : Fin n) (j : Fin k), inv v = some j → emb j = v)
    {Φ : RawMLFormula F n} (hml : Φ.IsSyntacticMultilinear) :
    (Φ.project inv).IsSyntacticMultilinear := by
  induction Φ with
  | const _ => trivial
  | var v => unfold project; cases inv v <;> trivial
  | smul _ a iha => exact iha hml
  | add a b iha ihb => exact ⟨iha hml.1, ihb hml.2⟩
  | mul a b iha ihb =>
      refine ⟨iha hml.1, ihb hml.2.1, ?_⟩
      rw [Finset.disjoint_left]
      intro j hja hjb
      have ha' : emb j ∈ a.vars := (mem_vars_project_iff emb inv hleft hright a j).mp hja
      have hb' : emb j ∈ b.vars := (mem_vars_project_iff emb inv hleft hright b j).mp hjb
      exact Finset.disjoint_left.mp hml.2.2 ha' hb'

/-- Evaluating the symbolic coefficients of `(Φ.project inv).toMvPoly` at any assignment `σ`
recovers the exact partial substitution of `Φ.toMvPoly` keeping `inv v = some j` as `X j`
and substituting `σ v` for every `inv v = none`. -/
theorem map_eval_project_toMvPoly {F : Type} [CommSemiring F] {n k : Nat}
    (inv : Fin n → Option (Fin k)) (σ : Fin n → F) :
    ∀ Φ : RawMLFormula F n,
      MvPolynomial.map (MvPolynomial.eval σ) (Φ.project inv).toMvPoly =
        MvPolynomial.eval₂ MvPolynomial.C
          (fun v => match inv v with | some j => MvPolynomial.X j | none => MvPolynomial.C (σ v))
          Φ.toMvPoly
  | .const c => by simp [project]
  | .var v => by
      dsimp only [project, toMvPoly_var]
      rw [MvPolynomial.eval₂_X]
      cases inv v with
      | none => simp
      | some j => simp
  | .smul c a => by
      simp [project, map_mul, MvPolynomial.eval₂_mul, map_eval_project_toMvPoly inv σ a]
  | .add a b => by
      simp [project, map_add, MvPolynomial.eval₂_add,
        map_eval_project_toMvPoly inv σ a, map_eval_project_toMvPoly inv σ b]
  | .mul a b => by
      simp [project, map_mul, MvPolynomial.eval₂_mul,
        map_eval_project_toMvPoly inv σ a, map_eval_project_toMvPoly inv σ b]

end RawMLFormula

/-- Bundled **Syntactic Multilinear Arithmetic Formula** (`MultilinearFormula F n`) over
coefficient type `F` in `n` variables. -/
structure MultilinearFormula (F : Type) (n : Nat) where
  -- Underlying raw arithmetic formula tree.
  raw : RawMLFormula F n
  -- Proof that every multiplication gate multiplies subformulas on disjoint variable sets.
  multilinear : raw.IsSyntacticMultilinear

namespace MultilinearFormula

/-- Syntactic gate count (`size`) of a `MultilinearFormula F n`. -/
def size {F : Type} {n : Nat} (Φ : MultilinearFormula F n) : Nat :=
  Φ.raw.size

/-- Syntactic variable set (`vars`) of a `MultilinearFormula F n`. -/
def vars {F : Type} {n : Nat} (Φ : MultilinearFormula F n) : Finset (Fin n) :=
  Φ.raw.vars

/-- Formal polynomial in `MvPolynomial (Fin n) F` computed by `Φ`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (Φ : MultilinearFormula F n) : MvPolynomial (Fin n) F :=
  Φ.raw.toMvPoly

/-- Every `MultilinearFormula` has strictly positive `size`. -/
theorem size_pos {F : Type} {n : Nat} (Φ : MultilinearFormula F n) : 0 < Φ.size :=
  Φ.raw.size_pos

/-- Project a `MultilinearFormula F n` onto a `k`-variable subset with symbolic coefficients. -/
noncomputable def project {F : Type} [CommSemiring F] {n k : Nat}
    (emb : Fin k → Fin n) (inv : Fin n → Option (Fin k))
    (hleft : ∀ j : Fin k, inv (emb j) = some j)
    (hright : ∀ (v : Fin n) (j : Fin k), inv v = some j → emb j = v)
    (Φ : MultilinearFormula F n) : MultilinearFormula (MvPolynomial (Fin n) F) k where
  raw := Φ.raw.project inv
  multilinear := Φ.raw.project_isSyntacticMultilinear emb inv hleft hright Φ.multilinear

/-- `MultilinearFormula.project` preserves syntactic formula size identically. -/
@[simp] theorem project_size {F : Type} [CommSemiring F] {n k : Nat}
    (emb : Fin k → Fin n) (inv : Fin n → Option (Fin k))
    (hleft : ∀ j : Fin k, inv (emb j) = some j)
    (hright : ∀ (v : Fin n) (j : Fin k), inv v = some j → emb j = v)
    (Φ : MultilinearFormula F n) :
    (Φ.project emb inv hleft hright).size = Φ.size :=
  Φ.raw.project_size inv

end MultilinearFormula

/-! ## Section 3: Syntactic Multilinear Circuits (`MultilinearCirc`) -/

/-- Compute the syntactic variable set of one `ArithGate F n` from prior wire variable sets. -/
def arithGateVarsStep {F : Type} {n : Nat}
    (vs : List (Finset (Fin n))) : ArithGate F n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .add u v => vs.getD u ∅ ∪ vs.getD v ∅
  | .mul u v => vs.getD u ∅ ∪ vs.getD v ∅

/-- Sequentially compute the syntactic variable sets of all wires in a gate list. -/
def arithDAGVarsWires {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) : List (Finset (Fin n)) :=
  gs.foldl (fun vs g => vs ++ [arithGateVarsStep vs g]) []

/-- Output syntactic variable set of an `ArithDAG F n`. -/
def arithDAGVars {F : Type} {n : Nat} (C : ArithDAG F n) : Finset (Fin n) :=
  (arithDAGVarsWires C.gates).getD C.output ∅

/-- Syntactic multilinearity predicate for a directed acyclic arithmetic circuit `ArithDAG F n`:
the circuit is well-formed and every multiplication gate multiplies two wires with disjoint
syntactic variable sets. -/
def ArithDAGIsSyntacticMultilinear {F : Type} {n : Nat} (C : ArithDAG F n) : Prop :=
  C.WellFormed ∧
  ∀ idx : Nat, (h : idx < C.gates.length) →
    match C.gates[idx] with
    | .mul u v =>
        Disjoint ((arithDAGVarsWires C.gates).getD u ∅) ((arithDAGVarsWires C.gates).getD v ∅)
    | _ => True

private theorem foldl_snoc_len {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_len step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldl_snoc_getD_prefix {α β : Type} (step : List β → α → β) (d : β) :
    ∀ (gs : List α) (acc : List β) (i : Nat), i < acc.length →
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).getD i d = acc.getD i d
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      rw [List.foldl_cons, foldl_snoc_getD_prefix step d gs (acc ++ [step acc g]) i
        (by rw [List.length_append]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem foldl_snoc_getD_at {α β : Type} (step : List β → α → β) (d : β) :
    ∀ (gs : List α) (acc : List β) (idx : Nat) (hidx : idx < gs.length),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).getD (acc.length + idx) d =
        step ((gs.take idx).foldl (fun vs g => vs ++ [step vs g]) acc) gs[idx]
  | [], _, _, hidx => nomatch hidx
  | g :: gs, acc, 0, _ => by
      simp only [Nat.add_zero, List.foldl_cons, List.take_zero, List.foldl_nil,
        List.getElem_cons_zero]
      rw [foldl_snoc_getD_prefix step d gs (acc ++ [step acc g]) acc.length (by simp)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  | g :: gs, acc, idx + 1, hidx => by
      have hidx' : idx < gs.length := Nat.lt_of_succ_lt_succ hidx
      have h1 := foldl_snoc_getD_at step d gs (acc ++ [step acc g]) idx hidx'
      have hlen : (acc ++ [step acc g]).length + idx = acc.length + (idx + 1) := by
        simp; omega
      rw [hlen] at h1
      simpa only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ] using h1

private theorem gatesValidFrom_getElem {F : Type} {n : Nat} :
    ∀ (base : Nat) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom base gs = true →
      ∀ (idx : Nat) (hidx : idx < gs.length), gs[idx].valid (base + idx) = true
  | _, [], _, _, hidx => nomatch hidx
  | base, g :: gs, hval, 0, _ => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      simpa using hval.1
  | base, g :: gs, hval, idx + 1, hidx => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      have h := gatesValidFrom_getElem (base + 1) gs hval.2 idx (Nat.lt_of_succ_lt_succ hidx)
      have heq : base + 1 + idx = base + (idx + 1) := by omega
      rw [heq] at h
      simpa using h

/-- Length of `arithDAGVarsWires gs` equals `gs.length`. -/
theorem arithDAGVarsWires_length {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    (arithDAGVarsWires gs).length = gs.length := by
  simpa [arithDAGVarsWires] using foldl_snoc_len (arithGateVarsStep (F := F) (n := n)) gs []

/-- Every wire of a syntactic multilinear `ArithDAG` has formal syntactic degree bounded by the
cardinality of its syntactic variable set. -/
theorem arithDAG_degWires_le_varsWires_card {F : Type} {n : Nat}
    (C : ArithDAG F n) (hml : ArithDAGIsSyntacticMultilinear C) :
    ∀ idx < C.gates.length,
      (ArithDAG.degWires C.gates).getD idx 0 ≤ ((arithDAGVarsWires C.gates).getD idx ∅).card := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
      intro hidx
      have hdeg_at : (ArithDAG.degWires C.gates).getD idx 0 =
          C.gates[idx].degStep (ArithDAG.degWires (C.gates.take idx)) := by
        simpa [ArithDAG.degWires] using
          foldl_snoc_getD_at (fun ds g => ArithGate.degStep ds g) 0 C.gates [] idx hidx
      have hvar_at : (arithDAGVarsWires C.gates).getD idx ∅ =
          arithGateVarsStep (arithDAGVarsWires (C.gates.take idx)) C.gates[idx] := by
        simpa [arithDAGVarsWires] using
          foldl_snoc_getD_at (arithGateVarsStep (F := F) (n := n)) ∅ C.gates [] idx hidx
      have hdeg_pre : ∀ u < idx,
          (ArithDAG.degWires (C.gates.take idx)).getD u 0 =
            (ArithDAG.degWires C.gates).getD u 0 := by
        intro u hu
        have hlen : (ArithDAG.degWires (C.gates.take idx)).length = idx := by
          simpa [ArithDAG.degWires, List.length_take_of_le (Nat.le_of_lt hidx)] using
            foldl_snoc_len (fun ds g => ArithGate.degStep ds g) (C.gates.take idx) []
        have hsplit : C.gates = C.gates.take idx ++ C.gates.drop idx :=
          (List.take_append_drop idx C.gates).symm
        conv_rhs => rw [hsplit]
        unfold ArithDAG.degWires at hlen ⊢
        rw [List.foldl_append]
        exact (foldl_snoc_getD_prefix (fun ds g => ArithGate.degStep ds g) 0
          (C.gates.drop idx) _ u (by omega)).symm
      have hvar_pre : ∀ u < idx,
          (arithDAGVarsWires (C.gates.take idx)).getD u ∅ =
            (arithDAGVarsWires C.gates).getD u ∅ := by
        intro u hu
        have hlen : (arithDAGVarsWires (C.gates.take idx)).length = idx := by
          rw [arithDAGVarsWires_length, List.length_take_of_le (Nat.le_of_lt hidx)]
        have hsplit : C.gates = C.gates.take idx ++ C.gates.drop idx :=
          (List.take_append_drop idx C.gates).symm
        conv_rhs => rw [hsplit]
        unfold arithDAGVarsWires at hlen ⊢
        rw [List.foldl_append]
        exact (foldl_snoc_getD_prefix (arithGateVarsStep (F := F) (n := n)) ∅
          (C.gates.drop idx) _ u (by omega)).symm
      have hval : C.gates[idx].valid idx = true := by
        simpa using gatesValidFrom_getElem 0 C.gates hml.1.1 idx hidx
      have hdisj := hml.2 idx hidx
      rw [hdeg_at, hvar_at]
      cases hg : C.gates[idx] with
      | const c => simp [ArithGate.degStep, arithGateVarsStep]
      | var i => simp [ArithGate.degStep, arithGateVarsStep]
      | add u v =>
          rw [hg] at hval
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          simp only [ArithGate.degStep, arithGateVarsStep, hdeg_pre u hval.1, hdeg_pre v hval.2,
            hvar_pre u hval.1, hvar_pre v hval.2]
          have ihu := ih u hval.1 (Nat.lt_trans hval.1 hidx)
          have ihv := ih v hval.2 (Nat.lt_trans hval.2 hidx)
          have h1 : ((arithDAGVarsWires C.gates).getD u ∅).card ≤
              ((arithDAGVarsWires C.gates).getD u ∅ ∪ (arithDAGVarsWires C.gates).getD v ∅).card :=
            Finset.card_le_card Finset.subset_union_left
          have h2 : ((arithDAGVarsWires C.gates).getD v ∅).card ≤
              ((arithDAGVarsWires C.gates).getD u ∅ ∪ (arithDAGVarsWires C.gates).getD v ∅).card :=
            Finset.card_le_card Finset.subset_union_right
          omega
      | mul u v =>
          rw [hg] at hval hdisj
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          simp only [ArithGate.degStep, arithGateVarsStep, hdeg_pre u hval.1, hdeg_pre v hval.2,
            hvar_pre u hval.1, hvar_pre v hval.2]
          have ihu := ih u hval.1 (Nat.lt_trans hval.1 hidx)
          have ihv := ih v hval.2 (Nat.lt_trans hval.2 hidx)
          rw [Finset.card_union_of_disjoint hdisj]
          omega

/-- Bundled **Syntactic Multilinear Arithmetic Circuit** (`MultilinearCirc F n`): a well-formed
`ArithDAG F n` satisfying `ArithDAGIsSyntacticMultilinear`. -/
structure MultilinearCirc (F : Type) (n : Nat) where
  -- Underlying directed acyclic arithmetic circuit.
  dag : ArithDAG F n
  -- Proof of well-formedness and disjoint-variable multiplication at every product gate.
  multilinear : ArithDAGIsSyntacticMultilinear dag

namespace MultilinearCirc

/-- Gate count (`size`) of a `MultilinearCirc F n`. -/
def size {F : Type} {n : Nat} (C : MultilinearCirc F n) : Nat :=
  C.dag.size

/-- Formal syntactic degree of a `MultilinearCirc F n`. -/
def degree {F : Type} {n : Nat} (C : MultilinearCirc F n) : Nat :=
  C.dag.degree

/-- Output syntactic variable set of a `MultilinearCirc F n`. -/
def vars {F : Type} {n : Nat} (C : MultilinearCirc F n) : Finset (Fin n) :=
  arithDAGVars C.dag

/-- Formal polynomial in `MvPolynomial (Fin n) F` computed by `C : MultilinearCirc F n`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : MultilinearCirc F n) : MvPolynomial (Fin n) F :=
  C.dag.toMvPoly

/-- Every `MultilinearCirc F n` has syntactic degree bounded by `C.vars.card ≤ n`. -/
theorem degree_le_vars_card {F : Type} {n : Nat} (C : MultilinearCirc F n) :
    C.degree ≤ C.vars.card :=
  arithDAG_degWires_le_varsWires_card C.dag C.multilinear C.dag.output C.multilinear.1.2

/-- Every `MultilinearCirc F n` has syntactic degree at most the number of variables `n`. -/
theorem degree_le_numVars {F : Type} {n : Nat} (C : MultilinearCirc F n) :
    C.degree ≤ n :=
  C.degree_le_vars_card.trans ((Finset.card_le_univ _).trans (by simp))

end MultilinearCirc

private def compileRawML {F : Type} {n : Nat} :
    List (ArithGate F n) → RawMLFormula F n → List (ArithGate F n) × Nat
  | gs, .const c => (gs ++ [.const c], gs.length)
  | gs, .var i => (gs ++ [.var i], gs.length)
  | gs, .smul c a =>
      let (gs1, w1) := compileRawML gs a
      let wC := gs1.length
      let gs2 := gs1 ++ [.const c]
      (gs2 ++ [.mul wC w1], gs2.length)
  | gs, .add a b =>
      let (gs1, w1) := compileRawML gs a
      let (gs2, w2) := compileRawML gs1 b
      (gs2 ++ [.add w1 w2], gs2.length)
  | gs, .mul a b =>
      let (gs1, w1) := compileRawML gs a
      let (gs2, w2) := compileRawML gs1 b
      (gs2 ++ [.mul w1 w2], gs2.length)

private theorem gatesValidFrom_append {F : Type} {n : Nat} :
    ∀ (base : Nat) (gs₁ gs₂ : List (ArithGate F n)),
      ArithDAG.gatesValidFrom base (gs₁ ++ gs₂) =
        (ArithDAG.gatesValidFrom base gs₁ &&
          ArithDAG.gatesValidFrom (base + gs₁.length) gs₂)
  | base, [], gs₂ => by simp [ArithDAG.gatesValidFrom]
  | base, g :: gs₁, gs₂ => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom, List.length_cons]
      rw [gatesValidFrom_append (base + 1) gs₁ gs₂, Bool.and_assoc]
      have heq : base + 1 + gs₁.length = base + (gs₁.length + 1) := by omega
      rw [heq]

private theorem arithDAGVarsWires_prefix_getD {F : Type} {n : Nat}
    (gs ext : List (ArithGate F n)) (i : Nat) (hi : i < gs.length) :
    (arithDAGVarsWires (gs ++ ext)).getD i ∅ = (arithDAGVarsWires gs).getD i ∅ := by
  unfold arithDAGVarsWires
  rw [List.foldl_append]
  have hlen : (gs.foldl (fun vs g => vs ++ [arithGateVarsStep vs g]) []).length = gs.length := by
    simpa [arithDAGVarsWires] using arithDAGVarsWires_length gs
  exact foldl_snoc_getD_prefix (arithGateVarsStep (F := F) (n := n)) ∅ ext _ i (by omega)

private theorem arithDAGVarsWires_snoc_last {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (arithDAGVarsWires (gs ++ [g])).getD gs.length ∅ =
      arithGateVarsStep (arithDAGVarsWires gs) g := by
  unfold arithDAGVarsWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vs g => vs ++ [arithGateVarsStep vs g]) []).length = gs.length := by
    simpa [arithDAGVarsWires] using arithDAGVarsWires_length gs
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem evalWires_prefix_getD {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs ext : List (ArithGate F n)) (i : Nat) (hi : i < gs.length) :
    (ArithDAG.evalWires φ x (gs ++ ext)).getD i 0 =
      (ArithDAG.evalWires φ x gs).getD i 0 := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append]
  have hlen : (gs.foldl (fun vs g => vs ++ [g.evalStep φ x vs]) []).length = gs.length := by
    simpa using foldl_snoc_len (fun vs g => ArithGate.evalStep φ x vs g) gs []
  exact foldl_snoc_getD_prefix (fun vs g => ArithGate.evalStep φ x vs g) 0 ext _ i (by omega)

private theorem evalWires_snoc_last {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (ArithDAG.evalWires φ x (gs ++ [g])).getD gs.length 0 =
      g.evalStep φ x (ArithDAG.evalWires φ x gs) := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vs g => vs ++ [g.evalStep φ x vs]) []).length = gs.length := by
    simpa using foldl_snoc_len (fun vs g => ArithGate.evalStep φ x vs g) gs []
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem disjoint_prefix_of_append {F : Type} {n : Nat}
    (gs ext : List (ArithGate F n))
    (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hdisj : ∀ idx (h : idx < gs.length), match gs[idx] with
      | .mul u v => Disjoint ((arithDAGVarsWires gs).getD u ∅) ((arithDAGVarsWires gs).getD v ∅)
      | _ => True)
    (idx : Nat) (hlt : idx < gs.length) :
    match (gs ++ ext)[idx]'(by rw [List.length_append]; omega) with
    | .mul u v =>
        Disjoint ((arithDAGVarsWires (gs ++ ext)).getD u ∅)
          ((arithDAGVarsWires (gs ++ ext)).getD v ∅)
    | _ => True := by
  rw [List.getElem_append_left hlt]
  have hd := hdisj idx hlt
  cases hgi : gs[idx] with
  | mul u v =>
      rw [hgi] at hd
      dsimp only
      have hv : (ArithGate.mul u v : ArithGate F n).valid idx = true := by
        have := gatesValidFrom_getElem 0 gs hval idx hlt
        simpa [hgi] using this
      simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [arithDAGVarsWires_prefix_getD gs ext u (Nat.lt_trans hv.1 hlt),
        arithDAGVarsWires_prefix_getD gs ext v (Nat.lt_trans hv.2 hlt)]
      exact hd
  | const _ | var _ | add _ _ => trivial

private theorem compileRawML_spec {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (Φ : RawMLFormula F n) (_hml : Φ.IsSyntacticMultilinear) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ idx (h : idx < gs.length), match gs[idx] with
        | .mul u v => Disjoint ((arithDAGVarsWires gs).getD u ∅) ((arithDAGVarsWires gs).getD v ∅)
        | _ => True) →
      let res := compileRawML gs Φ
      ∃ ext : List (ArithGate F n),
        res.1 = gs ++ ext ∧
        ext.length ≤ 2 * Φ.size ∧
        res.2 < res.1.length ∧
        ArithDAG.gatesValidFrom 0 res.1 = true ∧
        (∀ idx (h : idx < res.1.length), match res.1[idx] with
          | .mul u v =>
              Disjoint ((arithDAGVarsWires res.1).getD u ∅) ((arithDAGVarsWires res.1).getD v ∅)
          | _ => True) ∧
        (arithDAGVarsWires res.1).getD res.2 ∅ = Φ.vars ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x res.1).getD res.2 0 = Φ.evalRing φ x := by
  intro Φ
  induction Φ with
  | const c =>
      intro _ gs hval hdisj
      dsimp only [compileRawML]
      refine ⟨[.const c], rfl, by simp [RawMLFormula.size], by simp, ?_, ?_, ?_, ?_⟩
      · rw [gatesValidFrom_append, hval]
        simp [ArithDAG.gatesValidFrom, ArithGate.valid]
      · intro idx hidx
        by_cases hlt : idx < gs.length
        · exact disjoint_prefix_of_append gs [.const c] hval hdisj idx hlt
        · have heq : idx = gs.length := by simp at hidx; omega
          subst heq; simp
      · simpa [arithGateVarsStep, RawMLFormula.vars] using
          arithDAGVarsWires_snoc_last gs (.const c)
      · intro R _ φ x
        simpa [ArithGate.evalStep, RawMLFormula.evalRing] using
          evalWires_snoc_last φ x gs (.const c)
  | var i =>
      intro _ gs hval hdisj
      dsimp only [compileRawML]
      refine ⟨[.var i], rfl, by simp [RawMLFormula.size], by simp, ?_, ?_, ?_, ?_⟩
      · rw [gatesValidFrom_append, hval]
        simp [ArithDAG.gatesValidFrom, ArithGate.valid]
      · intro idx hidx
        by_cases hlt : idx < gs.length
        · exact disjoint_prefix_of_append gs [.var i] hval hdisj idx hlt
        · have heq : idx = gs.length := by simp at hidx; omega
          subst heq; simp
      · simpa [arithGateVarsStep, RawMLFormula.vars] using
          arithDAGVarsWires_snoc_last gs (.var i)
      · intro R _ φ x
        simpa [ArithGate.evalStep, RawMLFormula.evalRing] using
          evalWires_snoc_last φ x gs (.var i)
  | smul c a iha =>
      intro hml gs hval hdisj
      obtain ⟨ext1, heq1, hlen1, hw1, hval1, hdisj1, hvars1, heval1⟩ := iha hml gs hval hdisj
      dsimp only [compileRawML]
      set gs1 := (compileRawML gs a).1
      set w1 := (compileRawML gs a).2
      set wC := gs1.length
      set gs2 := gs1 ++ [.const c]
      set gs3 := gs2 ++ [.mul wC w1]
      change ∃ ext, gs3 = gs ++ ext ∧ ext.length ≤ 2 * (RawMLFormula.smul c a).size ∧
        gs2.length < gs3.length ∧ ArithDAG.gatesValidFrom 0 gs3 = true ∧
        (∀ idx (h : idx < gs3.length), match gs3[idx] with
          | .mul u v =>
              Disjoint ((arithDAGVarsWires gs3).getD u ∅) ((arithDAGVarsWires gs3).getD v ∅)
          | _ => True) ∧
        (arithDAGVarsWires gs3).getD gs2.length ∅ = (RawMLFormula.smul c a).vars ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x gs3).getD gs2.length 0 = (RawMLFormula.smul c a).evalRing φ x
      have hval2 : ArithDAG.gatesValidFrom 0 gs2 = true := by
        rw [gatesValidFrom_append, hval1]
        simp [ArithDAG.gatesValidFrom, ArithGate.valid]
      have hlen2 : gs2.length = gs1.length + 1 := by simp [gs2]
      have hwC2 : wC < gs2.length := by dsimp only [wC]; omega
      have hw12 : w1 < gs2.length := by omega
      have hval3 : ArithDAG.gatesValidFrom 0 gs3 = true := by
        rw [gatesValidFrom_append, hval2]
        simp only [ArithDAG.gatesValidFrom, ArithGate.valid, Nat.zero_add, Bool.and_true,
          Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hwC2, hw12⟩
      have hvar_wC : (arithDAGVarsWires gs2).getD wC ∅ = ∅ := by
        simpa [gs2, wC, arithGateVarsStep] using arithDAGVarsWires_snoc_last gs1 (.const c)
      have hvar_w1 : (arithDAGVarsWires gs2).getD w1 ∅ = a.vars := by
        rw [arithDAGVarsWires_prefix_getD gs1 [.const c] w1 hw1, hvars1]
      have hgs3_eq : gs3 = gs1 ++ [.const c, .mul wC w1] := by simp [gs3, gs2]
      refine ⟨ext1 ++ [.const c, .mul wC w1], ?_, ?_, ?_, hval3, ?_, ?_, ?_⟩
      · simp [gs3, gs2, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil, RawMLFormula.size]
        omega
      · simp [gs3]
      · intro idx hidx
        by_cases hlt1 : idx < gs1.length
        · simpa only [hgs3_eq] using
            disjoint_prefix_of_append gs1 [.const c, .mul wC w1] hval1 hdisj1 idx hlt1
        · by_cases heqC : idx = gs1.length
          · subst heqC
            have hge : gs3[gs1.length] = .const c := by simp [hgs3_eq]
            rw [hge]; trivial
          · have heqM : idx = gs2.length := by simp [gs3, gs2] at hidx ⊢; omega
            subst heqM
            have hge : gs3[gs2.length] = .mul wC w1 := by simp [gs3]
            rw [hge]; dsimp only
            rw [arithDAGVarsWires_prefix_getD gs2 [.mul wC w1] wC hwC2,
              arithDAGVarsWires_prefix_getD gs2 [.mul wC w1] w1 hw12, hvar_wC]
            exact Finset.disjoint_empty_left _
      · change (arithDAGVarsWires gs3).getD gs2.length ∅ = a.vars
        rw [arithDAGVarsWires_snoc_last gs2 (.mul wC w1)]
        simp only [arithGateVarsStep, hvar_wC, hvar_w1, Finset.empty_union]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x gs3).getD gs2.length 0 = φ c * a.evalRing φ x
        rw [evalWires_snoc_last φ x gs2 (.mul wC w1)]
        simp only [ArithGate.evalStep]
        have heC : (ArithDAG.evalWires φ x gs2).getD wC 0 = φ c := by
          simpa [gs2, wC, ArithGate.evalStep] using evalWires_snoc_last φ x gs1 (.const c)
        have he1 : (ArithDAG.evalWires φ x gs2).getD w1 0 = a.evalRing φ x := by
          rw [evalWires_prefix_getD φ x gs1 [.const c] w1 hw1, heval1 φ x]
        rw [heC, he1]
  | add a b iha ihb =>
      intro ⟨hmla, hmlb⟩ gs hval hdisj
      obtain ⟨ext1, heq1, hlen1, hw1, hval1, hdisj1, hvars1, heval1⟩ := iha hmla gs hval hdisj
      set gs1 := (compileRawML gs a).1
      set w1 := (compileRawML gs a).2
      obtain ⟨ext2, heq2, hlen2, hw2, hval2, hdisj2, hvars2, heval2⟩ := ihb hmlb gs1 hval1 hdisj1
      set gs2 := (compileRawML gs1 b).1
      set w2 := (compileRawML gs1 b).2
      set gs3 := gs2 ++ [.add w1 w2]
      change ∃ ext, gs3 = gs ++ ext ∧ ext.length ≤ 2 * (RawMLFormula.add a b).size ∧
        gs2.length < gs3.length ∧ ArithDAG.gatesValidFrom 0 gs3 = true ∧
        (∀ idx (h : idx < gs3.length), match gs3[idx] with
          | .mul u v =>
              Disjoint ((arithDAGVarsWires gs3).getD u ∅) ((arithDAGVarsWires gs3).getD v ∅)
          | _ => True) ∧
        (arithDAGVarsWires gs3).getD gs2.length ∅ = (RawMLFormula.add a b).vars ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x gs3).getD gs2.length 0 = (RawMLFormula.add a b).evalRing φ x
      have hw12 : w1 < gs2.length := by rw [heq2, List.length_append]; omega
      have hval3 : ArithDAG.gatesValidFrom 0 gs3 = true := by
        rw [gatesValidFrom_append, hval2]
        simp only [ArithDAG.gatesValidFrom, ArithGate.valid, Nat.zero_add, Bool.and_true,
          Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw12, hw2⟩
      refine ⟨ext1 ++ ext2 ++ [.add w1 w2], ?_, ?_, ?_, hval3, ?_, ?_, ?_⟩
      · simp [gs3, heq2, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil, RawMLFormula.size]
        omega
      · simp [gs3]
      · intro idx hidx
        by_cases hlt : idx < gs2.length
        · exact disjoint_prefix_of_append gs2 [.add w1 w2] hval2 hdisj2 idx hlt
        · have heq : idx = gs2.length := by simp [gs3] at hidx; omega
          subst heq; simp [gs3]
      · change (arithDAGVarsWires gs3).getD gs2.length ∅ = a.vars ∪ b.vars
        rw [arithDAGVarsWires_snoc_last gs2 (.add w1 w2)]
        simp only [arithGateVarsStep]
        have h1 : (arithDAGVarsWires gs2).getD w1 ∅ = a.vars := by
          rw [heq2, arithDAGVarsWires_prefix_getD gs1 ext2 w1 hw1, hvars1]
        rw [h1, hvars2]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x gs3).getD gs2.length 0 = a.evalRing φ x + b.evalRing φ x
        rw [evalWires_snoc_last φ x gs2 (.add w1 w2)]
        simp only [ArithGate.evalStep]
        have h1 : (ArithDAG.evalWires φ x gs2).getD w1 0 = a.evalRing φ x := by
          rw [heq2, evalWires_prefix_getD φ x gs1 ext2 w1 hw1, heval1 φ x]
        rw [h1, heval2 φ x]
  | mul a b iha ihb =>
      intro ⟨hmla, hmlb, hdisj_ab⟩ gs hval hdisj
      obtain ⟨ext1, heq1, hlen1, hw1, hval1, hdisj1, hvars1, heval1⟩ := iha hmla gs hval hdisj
      set gs1 := (compileRawML gs a).1
      set w1 := (compileRawML gs a).2
      obtain ⟨ext2, heq2, hlen2, hw2, hval2, hdisj2, hvars2, heval2⟩ := ihb hmlb gs1 hval1 hdisj1
      set gs2 := (compileRawML gs1 b).1
      set w2 := (compileRawML gs1 b).2
      set gs3 := gs2 ++ [.mul w1 w2]
      change ∃ ext, gs3 = gs ++ ext ∧ ext.length ≤ 2 * (RawMLFormula.mul a b).size ∧
        gs2.length < gs3.length ∧ ArithDAG.gatesValidFrom 0 gs3 = true ∧
        (∀ idx (h : idx < gs3.length), match gs3[idx] with
          | .mul u v =>
              Disjoint ((arithDAGVarsWires gs3).getD u ∅) ((arithDAGVarsWires gs3).getD v ∅)
          | _ => True) ∧
        (arithDAGVarsWires gs3).getD gs2.length ∅ = (RawMLFormula.mul a b).vars ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
          (ArithDAG.evalWires φ x gs3).getD gs2.length 0 = (RawMLFormula.mul a b).evalRing φ x
      have hw12 : w1 < gs2.length := by rw [heq2, List.length_append]; omega
      have hval3 : ArithDAG.gatesValidFrom 0 gs3 = true := by
        rw [gatesValidFrom_append, hval2]
        simp only [ArithDAG.gatesValidFrom, ArithGate.valid, Nat.zero_add, Bool.and_true,
          Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw12, hw2⟩
      have hv1_2 : (arithDAGVarsWires gs2).getD w1 ∅ = a.vars := by
        rw [heq2, arithDAGVarsWires_prefix_getD gs1 ext2 w1 hw1, hvars1]
      refine ⟨ext1 ++ ext2 ++ [.mul w1 w2], ?_, ?_, ?_, hval3, ?_, ?_, ?_⟩
      · simp [gs3, heq2, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil, RawMLFormula.size]
        omega
      · simp [gs3]
      · intro idx hidx
        by_cases hlt : idx < gs2.length
        · exact disjoint_prefix_of_append gs2 [.mul w1 w2] hval2 hdisj2 idx hlt
        · have heq : idx = gs2.length := by simp [gs3] at hidx; omega
          subst heq
          have hge : gs3[gs2.length] = .mul w1 w2 := by simp [gs3]
          rw [hge]; dsimp only
          rw [arithDAGVarsWires_prefix_getD gs2 [.mul w1 w2] w1 hw12,
            arithDAGVarsWires_prefix_getD gs2 [.mul w1 w2] w2 hw2, hv1_2, hvars2]
          exact hdisj_ab
      · change (arithDAGVarsWires gs3).getD gs2.length ∅ = a.vars ∪ b.vars
        rw [arithDAGVarsWires_snoc_last gs2 (.mul w1 w2)]
        simp only [arithGateVarsStep, hv1_2, hvars2]
      · intro R _ φ x
        change (ArithDAG.evalWires φ x gs3).getD gs2.length 0 = a.evalRing φ x * b.evalRing φ x
        rw [evalWires_snoc_last φ x gs2 (.mul w1 w2)]
        simp only [ArithGate.evalStep]
        have h1 : (ArithDAG.evalWires φ x gs2).getD w1 0 = a.evalRing φ x := by
          rw [heq2, evalWires_prefix_getD φ x gs1 ext2 w1 hw1, heval1 φ x]
        rw [h1, heval2 φ x]

/-- Compile any `MultilinearFormula F n` into a `MultilinearCirc F n` of size at most `2 * Φ.size`
computing the exact same formal polynomial. -/
def MultilinearFormula.toMultilinearCirc {F : Type} [CommSemiring F] {n : Nat}
    (Φ : MultilinearFormula F n) : MultilinearCirc F n :=
  let res := compileRawML [] Φ.raw
  have hspec := compileRawML_spec Φ.raw Φ.multilinear [] rfl (fun _ h => nomatch h)
  { dag := ⟨res.1, res.2⟩
    multilinear := by
      rcases hspec with ⟨_, _, _, hout, hval, hdisj, _, _⟩
      exact ⟨⟨hval, hout⟩, hdisj⟩ }

/-- Specification of `MultilinearFormula.toMultilinearCirc`: size `≤ 2 * Φ.size`, identical
formal polynomial, and identical syntactic variable set. -/
theorem MultilinearFormula.toMultilinearCirc_spec {F : Type} [CommSemiring F] {n : Nat}
    (Φ : MultilinearFormula F n) :
    Φ.toMultilinearCirc.size ≤ 2 * Φ.size ∧
    Φ.toMultilinearCirc.toMvPoly = Φ.toMvPoly ∧
    Φ.toMultilinearCirc.vars = Φ.vars := by
  have hspec := compileRawML_spec Φ.raw Φ.multilinear [] rfl (fun _ h => nomatch h)
  rcases hspec with ⟨ext, heq, hlen, _, _, _, hvars, heval⟩
  refine ⟨?_, ?_, ?_⟩
  · change (compileRawML [] Φ.raw).1.length ≤ 2 * Φ.raw.size
    rw [heq]; simpa using hlen
  · exact heval MvPolynomial.C MvPolynomial.X
  · exact hvars

/-! ## Section 4: One-Hole Contexts & Raz's Log-Product Decomposition -/

/-- One-hole context inside a `RawMLFormula R n`, tracking the path from the root to a
designated subformula. -/
inductive FormulaCtx (R : Type) (n : Nat) where
  | hole : FormulaCtx R n
  | smul : R → FormulaCtx R n → FormulaCtx R n
  | addL : FormulaCtx R n → RawMLFormula R n → FormulaCtx R n
  | addR : RawMLFormula R n → FormulaCtx R n → FormulaCtx R n
  | mulL : FormulaCtx R n → RawMLFormula R n → FormulaCtx R n
  | mulR : RawMLFormula R n → FormulaCtx R n → FormulaCtx R n

namespace FormulaCtx

/-- Substitute subformula `u` into the hole of context `E`. -/
def plug {R : Type} {n : Nat} : FormulaCtx R n → RawMLFormula R n → RawMLFormula R n
  | .hole, u => u
  | .smul c E, u => .smul c (E.plug u)
  | .addL E r, u => .add (E.plug u) r
  | .addR l E, u => .add l (E.plug u)
  | .mulL E r, u => .mul (E.plug u) r
  | .mulR l E, u => .mul l (E.plug u)

/-- Product of all multiplicative sibling subformulas (and scalar factors) along context `E`. -/
def sideProd {R : Type} [One R] {n : Nat} : FormulaCtx R n → RawMLFormula R n
  | .hole => .const 1
  | .smul c E => .smul c E.sideProd
  | .addL E _ => E.sideProd
  | .addR _ E => E.sideProd
  | .mulL E r => .mul E.sideProd r
  | .mulR l E => .mul l E.sideProd

/-- Exact linearity of a formula context: `E.plug u = E.plug 0 + E.sideProd * u`. -/
theorem plug_toMvPoly_eq {R : Type} [CommSemiring R] {n : Nat} :
    ∀ (E : FormulaCtx R n) (u : RawMLFormula R n),
      (E.plug u).toMvPoly = (E.plug (.const 0)).toMvPoly + E.sideProd.toMvPoly * u.toMvPoly
  | .hole, u => by simp [plug, sideProd]
  | .smul c E, u => by
      simp only [plug, sideProd, RawMLFormula.toMvPoly_smul, plug_toMvPoly_eq E u]
      ring
  | .addL E r, u => by
      simp only [plug, sideProd, RawMLFormula.toMvPoly_add, plug_toMvPoly_eq E u]
      ring
  | .addR l E, u => by
      simp only [plug, sideProd, RawMLFormula.toMvPoly_add, plug_toMvPoly_eq E u]
      ring
  | .mulL E r, u => by
      simp only [plug, sideProd, RawMLFormula.toMvPoly_mul, plug_toMvPoly_eq E u]
      ring
  | .mulR l E, u => by
      simp only [plug, sideProd, RawMLFormula.toMvPoly_mul, plug_toMvPoly_eq E u]
      ring

/-- Exact size accounting when replacing `u` by `const 0` inside context `E`. -/
theorem plug_size_eq {R : Type} [Zero R] {n : Nat} :
    ∀ (E : FormulaCtx R n) (u : RawMLFormula R n),
      (E.plug u).size + 1 = (E.plug (.const 0)).size + u.size
  | .hole, u => by simp [plug, RawMLFormula.size]; omega
  | .smul _ E, u => by
      have ih := plug_size_eq E u
      simp only [plug, RawMLFormula.size]; omega
  | .addL E r, u => by
      have ih := plug_size_eq E u
      simp only [plug, RawMLFormula.size]; omega
  | .addR l E, u => by
      have ih := plug_size_eq E u
      simp only [plug, RawMLFormula.size]; omega
  | .mulL E r, u => by
      have ih := plug_size_eq E u
      simp only [plug, RawMLFormula.size]; omega
  | .mulR l E, u => by
      have ih := plug_size_eq E u
      simp only [plug, RawMLFormula.size]; omega

/-- Replacing `u` by `const 0` can only shrink syntactic variable sets. -/
theorem plug_zero_vars_subset {R : Type} [Zero R] {n : Nat} :
    ∀ (E : FormulaCtx R n) (u : RawMLFormula R n),
      (E.plug (.const 0)).vars ⊆ (E.plug u).vars
  | .hole, _ => Finset.empty_subset _
  | .smul _ E, u => plug_zero_vars_subset E u
  | .addL E _, u => Finset.union_subset_union_left (plug_zero_vars_subset E u)
  | .addR _ E, u => Finset.union_subset_union_right (plug_zero_vars_subset E u)
  | .mulL E _, u => Finset.union_subset_union_left (plug_zero_vars_subset E u)
  | .mulR _ E, u => Finset.union_subset_union_right (plug_zero_vars_subset E u)

/-- Both `E.sideProd.vars` and `u.vars` lie inside `(E.plug u).vars`. -/
theorem sideProd_union_vars_subset {R : Type} [One R] {n : Nat} :
    ∀ (E : FormulaCtx R n) (u : RawMLFormula R n),
      E.sideProd.vars ∪ u.vars ⊆ (E.plug u).vars
  | .hole, _ => by simp [plug, sideProd, RawMLFormula.vars]
  | .smul _ E, u => sideProd_union_vars_subset E u
  | .addL E r, u =>
      (sideProd_union_vars_subset E u).trans Finset.subset_union_left
  | .addR l E, u =>
      (sideProd_union_vars_subset E u).trans Finset.subset_union_right
  | .mulL E r, u => by
      simp only [plug, sideProd, RawMLFormula.vars]
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | hu
      · rcases Finset.mem_union.mp h1 with hs | hr
        · exact Finset.mem_union_left _
            (sideProd_union_vars_subset E u (Finset.mem_union_left _ hs))
        · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _
          (sideProd_union_vars_subset E u (Finset.mem_union_right _ hu))
  | .mulR l E, u => by
      simp only [plug, sideProd, RawMLFormula.vars]
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | hu
      · rcases Finset.mem_union.mp h1 with hl | hs
        · exact Finset.mem_union_left _ hl
        · exact Finset.mem_union_right _
            (sideProd_union_vars_subset E u (Finset.mem_union_left _ hs))
      · exact Finset.mem_union_right _
          (sideProd_union_vars_subset E u (Finset.mem_union_right _ hu))

/-- Structural invariants extracted from `(E.plug u).IsSyntacticMultilinear`:
`E.plug 0`, `E.sideProd`, and `u` are all syntactically multilinear, and `E.sideProd.vars`
is disjoint from `u.vars`. -/
theorem multilinear_invariants {R : Type} [Zero R] [One R] {n : Nat} :
    ∀ (E : FormulaCtx R n) (u : RawMLFormula R n),
      (E.plug u).IsSyntacticMultilinear →
      (E.plug (.const 0)).IsSyntacticMultilinear ∧
      E.sideProd.IsSyntacticMultilinear ∧
      u.IsSyntacticMultilinear ∧
      Disjoint E.sideProd.vars u.vars
  | .hole, u, hml =>
      ⟨trivial, trivial, hml, Finset.disjoint_empty_left _⟩
  | .smul _ E, u, hml => multilinear_invariants E u hml
  | .addL E r, u, ⟨hE, hr⟩ =>
      let ⟨h0, hs, hu, hdisj⟩ := multilinear_invariants E u hE
      ⟨⟨h0, hr⟩, hs, hu, hdisj⟩
  | .addR l E, u, ⟨hl, hE⟩ =>
      let ⟨h0, hs, hu, hdisj⟩ := multilinear_invariants E u hE
      ⟨⟨hl, h0⟩, hs, hu, hdisj⟩
  | .mulL E r, u, ⟨hE, hr, hdisjEr⟩ => by
      obtain ⟨h0, hs, hu, hdisjSu⟩ := multilinear_invariants E u hE
      have hsub := sideProd_union_vars_subset E u
      have hdisjSr : Disjoint E.sideProd.vars r.vars :=
        hdisjEr.mono_left (Finset.subset_union_left.trans hsub)
      have hdisjUr : Disjoint u.vars r.vars :=
        hdisjEr.mono_left (Finset.subset_union_right.trans hsub)
      refine ⟨⟨h0, hr, hdisjEr.mono_left (plug_zero_vars_subset E u)⟩,
        ⟨hs, hr, hdisjSr⟩, hu, ?_⟩
      simp only [sideProd, RawMLFormula.vars]
      exact Finset.disjoint_union_left.mpr ⟨hdisjSu, hdisjUr.symm⟩
  | .mulR l E, u, ⟨hl, hE, hdisjlE⟩ => by
      obtain ⟨h0, hs, hu, hdisjSu⟩ := multilinear_invariants E u hE
      have hsub := sideProd_union_vars_subset E u
      have hdisjlS : Disjoint l.vars E.sideProd.vars :=
        hdisjlE.mono_right (Finset.subset_union_left.trans hsub)
      have hdisjlU : Disjoint l.vars u.vars :=
        hdisjlE.mono_right (Finset.subset_union_right.trans hsub)
      refine ⟨⟨hl, h0, hdisjlE.mono_right (plug_zero_vars_subset E u)⟩,
        ⟨hl, hs, hdisjlS⟩, hu, ?_⟩
      simp only [sideProd, RawMLFormula.vars]
      exact Finset.disjoint_union_left.mpr ⟨hdisjlU, hdisjSu⟩

end FormulaCtx

/-- Balanced heavy-path stopping node: given a formula `Φ` with `3 * |vars(Φ)| > 2 * M`
(`M ≥ 6`), walk down the heavy path until finding a context `E` and binary node `u` (`add` or
`mul`) with `3 * |vars(u)| > 2 * M` whose two children both satisfy `3 * |vars| ≤ 2 * M`. -/
theorem exists_balanced_heavy_split {R : Type} {n : Nat} (M : Nat) (hM : 6 ≤ M) :
    ∀ (Φ : RawMLFormula R n), 2 * M < 3 * Φ.vars.card →
      ∃ (E : FormulaCtx R n) (a b : RawMLFormula R n),
        ((E.plug (.add a b) = Φ ∧ 2 * M < 3 * (RawMLFormula.add a b).vars.card) ∨
         (E.plug (.mul a b) = Φ ∧ 2 * M < 3 * (RawMLFormula.mul a b).vars.card)) ∧
        3 * a.vars.card ≤ 2 * M ∧
        3 * b.vars.card ≤ 2 * M := by
  intro Φ
  induction Φ with
  | const _ =>
      intro h
      simp [RawMLFormula.vars] at h
  | var _ =>
      intro h
      simp [RawMLFormula.vars] at h
      omega
  | smul c a iha =>
      intro h
      obtain ⟨E, x, y, hcase, hx, hy⟩ := iha h
      refine ⟨.smul c E, x, y, ?_, hx, hy⟩
      rcases hcase with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
      · exact Or.inl ⟨rfl, hu⟩
      · exact Or.inr ⟨rfl, hu⟩
  | add a b iha ihb =>
      intro h
      by_cases ha : 2 * M < 3 * a.vars.card
      · obtain ⟨E, x, y, hcase, hx, hy⟩ := iha ha
        refine ⟨.addL E b, x, y, ?_, hx, hy⟩
        rcases hcase with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
        · exact Or.inl ⟨rfl, hu⟩
        · exact Or.inr ⟨rfl, hu⟩
      · by_cases hb : 2 * M < 3 * b.vars.card
        · obtain ⟨E, x, y, hcase, hx, hy⟩ := ihb hb
          refine ⟨.addR a E, x, y, ?_, hx, hy⟩
          rcases hcase with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
          · exact Or.inl ⟨rfl, hu⟩
          · exact Or.inr ⟨rfl, hu⟩
        · exact ⟨.hole, a, b, Or.inl ⟨rfl, h⟩, Nat.le_of_not_lt ha, Nat.le_of_not_lt hb⟩
  | mul a b iha ihb =>
      intro h
      by_cases ha : 2 * M < 3 * a.vars.card
      · obtain ⟨E, x, y, hcase, hx, hy⟩ := iha ha
        refine ⟨.mulL E b, x, y, ?_, hx, hy⟩
        rcases hcase with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
        · exact Or.inl ⟨rfl, hu⟩
        · exact Or.inr ⟨rfl, hu⟩
      · by_cases hb : 2 * M < 3 * b.vars.card
        · obtain ⟨E, x, y, hcase, hx, hy⟩ := ihb hb
          refine ⟨.mulR a E, x, y, ?_, hx, hy⟩
          rcases hcase with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
          · exact Or.inl ⟨rfl, hu⟩
          · exact Or.inr ⟨rfl, hu⟩
        · exact ⟨.hole, a, b, Or.inr ⟨rfl, h⟩, Nat.le_of_not_lt ha, Nat.le_of_not_lt hb⟩

/-- A **disjoint-block product polynomial** (`BlockProd R n`): a list of `(block, factor)` pairs
whose variable blocks are pairwise disjoint and each factor depends only on its assigned block. -/
structure BlockProd (R : Type) [CommSemiring R] (n : Nat) where
  -- Sequence of `(variable block, polynomial factor)` pairs.
  blocks : List (Finset (Fin n) × MvPolynomial (Fin n) R)
  -- Pairwise disjointness of the variable blocks.
  pairwiseDisjoint : blocks.Pairwise fun p q => Disjoint p.1 q.1
  -- Support discipline: each factor polynomial depends only on its own block.
  supported : ∀ p ∈ blocks, DependsOnlyOn p.2 p.1

namespace BlockProd

/-- Product polynomial `∏ (V, g) ∈ P.blocks, g` computed by `P : BlockProd R n`. -/
noncomputable def eval {R : Type} [CommSemiring R] {n : Nat}
    (P : BlockProd R n) : MvPolynomial (Fin n) R :=
  (P.blocks.map Prod.snd).prod

/-- Union of all variable blocks appearing in `P : BlockProd R n`. -/
def covered {R : Type} [CommSemiring R] {n : Nat} (P : BlockProd R n) : Finset (Fin n) :=
  P.blocks.foldr (fun p acc => p.1 ∪ acc) ∅

/-- Number of variable blocks in `P` of cardinality at least `Δ`. -/
def largeBlockCount {R : Type} [CommSemiring R] {n : Nat}
    (P : BlockProd R n) (Δ : Nat) : Nat :=
  (P.blocks.filter fun p => decide (Δ ≤ p.1.card)).length

/-- Single-factor `BlockProd R n` wrapping `(V, g)` when `DependsOnlyOn g V`. -/
def single {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R)
    (h : DependsOnlyOn g V) : BlockProd R n where
  blocks := [(V, g)]
  pairwiseDisjoint := List.pairwise_singleton _ _
  supported := fun p hp => by
    simp only [List.mem_singleton] at hp
    subst hp; exact h

/-- `eval` of a singleton `BlockProd`. -/
@[simp] theorem eval_single {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R) (h : DependsOnlyOn g V) :
    (single V g h).eval = g := by
  simp [single, eval]

/-- `covered` of a singleton `BlockProd`. -/
@[simp] theorem covered_single {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R) (h : DependsOnlyOn g V) :
    (single V g h).covered = V := by
  simp [single, covered]

/-- Membership in `P.covered` iff membership in some block of `P`. -/
theorem mem_covered_iff {R : Type} [CommSemiring R] {n : Nat}
    (P : BlockProd R n) (i : Fin n) :
    i ∈ P.covered ↔ ∃ p ∈ P.blocks, i ∈ p.1 := by
  rcases P with ⟨bs, h1, h2⟩
  dsimp only [covered]
  clear h1 h2
  induction bs with
  | nil => simp
  | cons p tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, hi⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, hi⟩
      · rintro ⟨q, rfl | hq, hi⟩
        · exact Or.inl hi
        · exact Or.inr ⟨q, hq, hi⟩

/-- Prepend a new factor `(V, g)` whose block `V` is disjoint from `P.covered`. -/
def consFactor {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R)
    (hg : DependsOnlyOn g V) (P : BlockProd R n)
    (hdisj : Disjoint V P.covered) : BlockProd R n where
  blocks := (V, g) :: P.blocks
  pairwiseDisjoint := by
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, P.pairwiseDisjoint⟩
    rw [Finset.disjoint_left]
    intro i hiV hiq
    exact Finset.disjoint_left.mp hdisj hiV ((P.mem_covered_iff i).mpr ⟨q, hq, hiq⟩)
  supported := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hg
    · exact P.supported p htl

/-- `eval` of `consFactor` multiplies `g` by `P.eval`. -/
@[simp] theorem eval_consFactor {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R)
    (hg : DependsOnlyOn g V) (P : BlockProd R n) (hdisj : Disjoint V P.covered) :
    (P.consFactor V g hg hdisj).eval = g * P.eval := by
  simp [consFactor, eval]

/-- `covered` of `consFactor` is `V ∪ P.covered`. -/
@[simp] theorem covered_consFactor {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R)
    (hg : DependsOnlyOn g V) (P : BlockProd R n) (hdisj : Disjoint V P.covered) :
    (P.consFactor V g hg hdisj).covered = V ∪ P.covered := rfl

/-- `largeBlockCount` increases by `1` when prepending a block of size `≥ Δ`. -/
theorem largeBlockCount_consFactor_of_ge {R : Type} [CommSemiring R] {n : Nat}
    (V : Finset (Fin n)) (g : MvPolynomial (Fin n) R)
    (hg : DependsOnlyOn g V) (P : BlockProd R n) (hdisj : Disjoint V P.covered)
    {Δ : Nat} (hV : Δ ≤ V.card) :
    (P.consFactor V g hg hdisj).largeBlockCount Δ = P.largeBlockCount Δ + 1 := by
  simp [consFactor, largeBlockCount, hV]

/-- Apply a coefficient ring homomorphism `ψ : R →+* S` to every factor of a `BlockProd R n`,
leaving all variable blocks untouched. -/
noncomputable def mapCoeffs {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (P : BlockProd R n) : BlockProd S n where
  blocks := P.blocks.map fun p => (p.1, MvPolynomial.map ψ p.2)
  pairwiseDisjoint := List.pairwise_map.mpr (P.pairwiseDisjoint.imp fun h => h)
  supported := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact dependsOnlyOn_map ψ (P.supported p hp)

/-- `mapCoeffs` commutes with `BlockProd.eval`. -/
theorem eval_mapCoeffs {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (P : BlockProd R n) :
    (P.mapCoeffs ψ).eval = MvPolynomial.map ψ P.eval := by
  rcases P with ⟨bs, h1, h2⟩
  dsimp only [mapCoeffs, eval]
  clear h1 h2
  induction bs with
  | nil => simp
  | cons p tl ih => simp only [List.map_cons, List.prod_cons, map_mul, ih]

/-- `mapCoeffs` preserves `covered` identically. -/
theorem covered_mapCoeffs {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (P : BlockProd R n) :
    (P.mapCoeffs ψ).covered = P.covered := by
  rcases P with ⟨bs, h1, h2⟩
  dsimp only [mapCoeffs, covered]
  clear h1 h2
  induction bs with
  | nil => rfl
  | cons p tl ih => simp [ih]

/-- `mapCoeffs` preserves `largeBlockCount` identically. -/
theorem largeBlockCount_mapCoeffs {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (P : BlockProd R n) (Δ : Nat) :
    (P.mapCoeffs ψ).largeBlockCount Δ = P.largeBlockCount Δ := by
  rcases P with ⟨bs, h1, h2⟩
  dsimp only [mapCoeffs, largeBlockCount]
  clear h1 h2
  induction bs with
  | nil => rfl
  | cons p tl ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : Δ ≤ p.1.card <;> simp [h, ih]

/-- `mapCoeffs` preserves the list of variable blocks `blocks.map Prod.fst` identically. -/
theorem blockSets_mapCoeffs {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) (P : BlockProd R n) :
    (P.mapCoeffs ψ).blocks.map Prod.fst = P.blocks.map Prod.fst := by
  simp [mapCoeffs, List.map_map, Function.comp_def]

end BlockProd

/-- Logarithmic step count `logSteps M Δ`: the number of factor-of-`3` reductions from `M`
before falling below `6 * Δ` (returns `0` when `Δ = 0` or `M < 6 * Δ`). -/
def logSteps (M Δ : Nat) : Nat :=
  if h : 1 ≤ Δ ∧ 6 * Δ ≤ M then
    1 + logSteps (M / 3) Δ
  else
    0
termination_by M
decreasing_by
  omega

/-- `logSteps M Δ` is monotone in `M`. -/
theorem logSteps_mono_left {M₁ M₂ Δ : Nat} (h : M₁ ≤ M₂) :
    logSteps M₁ Δ ≤ logSteps M₂ Δ := by
  induction M₁ using Nat.strongRecOn generalizing M₂ with
  | ind M₁ ih =>
      unfold logSteps
      split_ifs with h1 h2 h2
      · have hdiv : M₁ / 3 ≤ M₂ / 3 := Nat.div_le_div_right h
        have hlt : M₁ / 3 < M₁ := by omega
        have := ih (M₁ / 3) hlt hdiv
        omega
      · exfalso; exact h2 ⟨h1.1, Nat.le_trans h1.2 h⟩
      · exact Nat.zero_le _
      · exact Nat.le_refl 0

/-- Lower-bound relation for `logSteps`: whenever `1 ≤ Δ`, `M < 6 * Δ * 3 ^ logSteps M Δ`. -/
theorem lt_six_mul_three_pow_logSteps (M Δ : Nat) (hΔ : 1 ≤ Δ) :
    M < 6 * Δ * 3 ^ logSteps M Δ := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
      unfold logSteps
      split_ifs with h
      · have hlt : M / 3 < M := by omega
        have hrec := ih (M / 3) hlt
        rw [Nat.add_comm 1, Nat.pow_succ]
        have h3 : M < 3 * (M / 3 + 1) := by omega
        have hle : M / 3 + 1 ≤ 6 * Δ * 3 ^ logSteps (M / 3) Δ := hrec
        calc M < 3 * (M / 3 + 1) := h3
          _ ≤ 3 * (6 * Δ * 3 ^ logSteps (M / 3) Δ) := Nat.mul_le_mul_left 3 hle
          _ = 6 * Δ * (3 ^ logSteps (M / 3) Δ * 3) := by ring
      · simp only [Nat.pow_zero, Nat.mul_one]
        by_contra hge
        exact h ⟨hΔ, Nat.le_of_not_lt hge⟩

/-- Upper-bound relation for `logSteps`: whenever `1 ≤ Δ` and `1 ≤ logSteps M Δ`,
`6 * Δ * 3 ^ (logSteps M Δ - 1) ≤ M`. -/
theorem six_mul_three_pow_pred_logSteps_le (M Δ : Nat) (hΔ : 1 ≤ Δ)
    (hpos : 1 ≤ logSteps M Δ) :
    6 * Δ * 3 ^ (logSteps M Δ - 1) ≤ M := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
      unfold logSteps at hpos ⊢
      split_ifs at hpos ⊢ with h
      · simp only [Nat.add_sub_cancel_left]
        cases hk : logSteps (M / 3) Δ with
        | zero =>
            simp only [Nat.pow_zero, Nat.mul_one]
            exact h.2
        | succ k =>
            have hlt : M / 3 < M := by omega
            have hrec := ih (M / 3) hlt (by omega)
            rw [hk] at hrec
            simp only [Nat.add_sub_cancel] at hrec
            calc 6 * Δ * 3 ^ (k + 1)
                = 3 * (6 * Δ * 3 ^ k) := by rw [Nat.pow_succ]; ring
              _ ≤ 3 * (M / 3) := Nat.mul_le_mul_left 3 hrec
              _ ≤ M := Nat.mul_div_le M 3
      · omega

/-- A `BlockProd R n` term `P` is `(X, Δ, U_rem)`-good if all its blocks lie in `X` and EITHER
it misses at least `U_rem` variables of `X` (`P.covered.card + U_rem ≤ X.card`) OR it contains
at least `logSteps X.card Δ` pairwise disjoint blocks of size `≥ Δ`. -/
def GoodBlockProd {R : Type} [CommSemiring R] {n : Nat}
    (X : Finset (Fin n)) (Δ U_rem : Nat) (P : BlockProd R n) : Prop :=
  P.covered ⊆ X ∧
  (P.covered.card + U_rem ≤ X.card ∨ logSteps X.card Δ ≤ P.largeBlockCount Δ)

private theorem list_sum_mul_left {R : Type} [CommSemiring R] {α : Type}
    (c : R) (xs : List α) (f : α → R) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [mul_add, ih]

private theorem attach_factor_step {R : Type} [CommSemiring R] {n : Nat}
    {X : Finset (Fin n)} {Δ U_rem : Nat}
    (hΔ : 1 ≤ Δ) (hU : U_rem ≤ Δ) (hM : 6 * Δ ≤ X.card)
    (F Ψ : RawMLFormula R n)
    (hFsub : F.vars ⊆ X) (hΨsub : Ψ.vars ⊆ X) (hdisj : Disjoint F.vars Ψ.vars)
    (_hFhi : 3 * F.vars.card ≤ 2 * X.card) (hΨhi : 3 * Ψ.vars.card ≤ 2 * X.card)
    (hΨlo : X.card / 3 ≤ Ψ.vars.card)
    (ihΨ : ∀ (U' : Nat), U' ≤ Δ →
      ∃ terms : List (BlockProd R n),
        terms.length ≤ Ψ.size ∧
        (∀ P ∈ terms, GoodBlockProd Ψ.vars Δ U' P) ∧
        Ψ.toMvPoly = (terms.map BlockProd.eval).sum) :
    ∃ terms : List (BlockProd R n),
      terms.length ≤ Ψ.size ∧
      (∀ P ∈ terms, GoodBlockProd X Δ U_rem P) ∧
      F.toMvPoly * Ψ.toMvPoly = (terms.map BlockProd.eval).sum := by
  have hunion_sub : F.vars ∪ Ψ.vars ⊆ X := Finset.union_subset hFsub hΨsub
  have hunion_card : (F.vars ∪ Ψ.vars).card = F.vars.card + Ψ.vars.card :=
    Finset.card_union_of_disjoint hdisj
  have hleX : F.vars.card + Ψ.vars.card ≤ X.card := by
    rw [← hunion_card]; exact Finset.card_le_card hunion_sub
  let u_lost := X.card - (F.vars.card + Ψ.vars.card)
  by_cases hdef : U_rem ≤ u_lost
  · let P0 : BlockProd R n :=
      BlockProd.single (F.vars ∪ Ψ.vars) (F.toMvPoly * Ψ.toMvPoly)
        (dependsOnlyOn_mul F.toMvPoly_dependsOnlyOn Ψ.toMvPoly_dependsOnlyOn)
    refine ⟨[P0], by have := Ψ.size_pos; simp; omega, ?_, by simp [P0]⟩
    intro P hP
    simp only [List.mem_singleton] at hP
    subst hP
    refine ⟨by simpa [P0] using hunion_sub, Or.inl ?_⟩
    simp only [P0, BlockProd.covered_single, hunion_card]
    omega
  · have hu_lt : u_lost < U_rem := Nat.lt_of_not_ge hdef
    have hF_ge_Δ : Δ ≤ F.vars.card := by omega
    let U' := U_rem - u_lost
    have hU' : U' ≤ Δ := by omega
    obtain ⟨terms, hlen, hgood, hsum⟩ := ihΨ U' hU'
    let attach : ∀ P : BlockProd R n, P.covered ⊆ Ψ.vars → BlockProd R n := fun P hPsub =>
      P.consFactor F.vars F.toMvPoly F.toMvPoly_dependsOnlyOn
        (hdisj.mono_right hPsub)
    let lifted : List (BlockProd R n) :=
      terms.pmap (fun P hP => attach P (hgood P hP).1) (fun _ h => h)
    refine ⟨lifted, ?_, ?_, ?_⟩
    · simp only [lifted, List.length_pmap]
      exact hlen
    · intro Q hQ
      obtain ⟨P, hP, rfl⟩ := List.mem_pmap.mp hQ
      obtain ⟨hPsub, hPbranch⟩ := hgood P hP
      have hdisjP : Disjoint F.vars P.covered := hdisj.mono_right hPsub
      have hcov : (attach P hPsub).covered = F.vars ∪ P.covered := rfl
      refine ⟨by rw [hcov]; exact Finset.union_subset hFsub (hPsub.trans hΨsub), ?_⟩
      rcases hPbranch with hPdef | hPlog
      · refine Or.inl ?_
        rw [hcov, Finset.card_union_of_disjoint hdisjP]
        omega
      · refine Or.inr ?_
        have hcnt : (attach P hPsub).largeBlockCount Δ = P.largeBlockCount Δ + 1 :=
          BlockProd.largeBlockCount_consFactor_of_ge _ _ _ _ _ hF_ge_Δ
        have hlogX : logSteps X.card Δ = 1 + logSteps (X.card / 3) Δ := by
          conv_lhs => unfold logSteps
          simp [hΔ, hM]
        have hmono : logSteps (X.card / 3) Δ ≤ logSteps Ψ.vars.card Δ :=
          logSteps_mono_left hΨlo
        omega
    · rw [hsum, list_sum_mul_left]
      congr 1
      symm
      dsimp only [lifted]
      rw [List.map_pmap]
      simp [attach, BlockProd.eval_consFactor]

/-- **Auxiliary Raz Log-Product Decomposition (`raz_log_product_decomposition_aux`):**
Over any commutative semiring `R`, for any syntactic multilinear formula `Φ` with `Φ.vars ⊆ X`,
block threshold `Δ ≥ 1`, and missing-variable budget `U_rem ≤ Δ`, `Φ.toMvPoly` is a sum of at
most `Φ.size` disjoint-block products satisfying `GoodBlockProd X Δ U_rem`. -/
theorem raz_log_product_decomposition_aux {R : Type} [CommSemiring R] {n : Nat}
    (Δ : Nat) (hΔ : 1 ≤ Δ) :
    ∀ (s : Nat) (Φ : RawMLFormula R n), Φ.size ≤ s →
      Φ.IsSyntacticMultilinear →
      ∀ (X : Finset (Fin n)) (_hsub : Φ.vars ⊆ X) (U_rem : Nat) (_hU : U_rem ≤ Δ),
        ∃ terms : List (BlockProd R n),
          terms.length ≤ Φ.size ∧
          (∀ P ∈ terms, GoodBlockProd X Δ U_rem P) ∧
          Φ.toMvPoly = (terms.map BlockProd.eval).sum := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro Φ hsz hml X hsub U_rem hU
      by_cases hsmallM : X.card < 6 * Δ
      · let P0 := BlockProd.single Φ.vars Φ.toMvPoly Φ.toMvPoly_dependsOnlyOn
        refine ⟨[P0], by have := Φ.size_pos; simp; omega, ?_, by simp [P0]⟩
        intro P hP
        simp only [List.mem_singleton] at hP; subst hP
        refine ⟨by simpa [P0] using hsub, Or.inr ?_⟩
        have h0 : logSteps X.card Δ = 0 := by unfold logSteps; simp [Nat.not_le.mpr hsmallM]
        rw [h0]; exact Nat.zero_le _
      · have hM6 : 6 * Δ ≤ X.card := Nat.le_of_not_lt hsmallM
        by_cases hlight : 3 * Φ.vars.card ≤ 2 * X.card
        · let P0 := BlockProd.single Φ.vars Φ.toMvPoly Φ.toMvPoly_dependsOnlyOn
          refine ⟨[P0], by have := Φ.size_pos; simp; omega, ?_, by simp [P0]⟩
          intro P hP
          simp only [List.mem_singleton] at hP; subst hP
          refine ⟨by simpa [P0] using hsub, Or.inl ?_⟩
          simp only [P0, BlockProd.covered_single]
          omega
        · have hheavy : 2 * X.card < 3 * Φ.vars.card := Nat.lt_of_not_ge hlight
          obtain ⟨E, a, b, hcase, ha_hi, hb_hi⟩ :=
            exists_balanced_heavy_split X.card (by omega) Φ hheavy
          rcases hcase with ⟨hplug, hu_heavy⟩ | ⟨hplug, hu_heavy⟩
          · -- Subcase A: stopping node `u = add a b`
            subst hplug
            obtain ⟨h0_ml, hS_ml, ⟨ha_ml, hb_ml⟩, hdisjSu⟩ :=
              E.multilinear_invariants (.add a b) hml
            have h0_sub : (E.plug (.const 0)).vars ⊆ X :=
              (E.plug_zero_vars_subset (.add a b)).trans hsub
            have hSu_sub : E.sideProd.vars ∪ (RawMLFormula.add a b).vars ⊆ X :=
              (E.sideProd_union_vars_subset (.add a b)).trans hsub
            have hS_sub : E.sideProd.vars ⊆ X := Finset.subset_union_left.trans hSu_sub
            have ha_sub : a.vars ⊆ X :=
              (Finset.subset_union_left.trans Finset.subset_union_right).trans hSu_sub
            have hb_sub : b.vars ⊆ X :=
              (Finset.subset_union_right.trans Finset.subset_union_right).trans hSu_sub
            have hdisjSa : Disjoint E.sideProd.vars a.vars :=
              hdisjSu.mono_right Finset.subset_union_left
            have hdisjSb : Disjoint E.sideProd.vars b.vars :=
              hdisjSu.mono_right Finset.subset_union_right
            have hS_lt : 3 * E.sideProd.vars.card < X.card := by
              have hcard_u : (E.sideProd.vars ∪ (RawMLFormula.add a b).vars).card =
                  E.sideProd.vars.card + (RawMLFormula.add a b).vars.card :=
                Finset.card_union_of_disjoint hdisjSu
              have hle : E.sideProd.vars.card + (RawMLFormula.add a b).vars.card ≤ X.card := by
                rw [← hcard_u]; exact Finset.card_le_card hSu_sub
              omega
            have hsz_plug := E.plug_size_eq (.add a b)
            have ha_pos := a.size_pos
            have hb_pos := b.size_pos
            have hsz_sum : (E.plug (.const 0)).size + a.size + b.size =
                (E.plug (.add a b)).size := by
              simp only [RawMLFormula.size] at hsz_plug; omega
            have h0_lt : (E.plug (.const 0)).size < s := by omega
            have ha_lt : a.size < s := by omega
            have hb_lt : b.size < s := by omega
            obtain ⟨t0, hlen0, hgood0, hsum0⟩ :=
              ih (E.plug (.const 0)).size h0_lt (E.plug (.const 0)) (Nat.le_refl _) h0_ml
                X h0_sub U_rem hU
            -- For branch `a`, either `a` is small (so `E.sideProd * a` is deficient) or `|a.vars| ≥ M/3`
            have hbranch : ∀ (c : RawMLFormula R n),
                c.size < s → c.IsSyntacticMultilinear → c.vars ⊆ X →
                Disjoint E.sideProd.vars c.vars → 3 * c.vars.card ≤ 2 * X.card →
                ∃ tc : List (BlockProd R n),
                  tc.length ≤ c.size ∧
                  (∀ P ∈ tc, GoodBlockProd X Δ U_rem P) ∧
                  E.sideProd.toMvPoly * c.toMvPoly = (tc.map BlockProd.eval).sum := by
              intro c hc_lt hc_ml hc_sub hdisjSc hc_hi
              by_cases hc_lo : X.card / 3 ≤ c.vars.card
              · exact attach_factor_step hΔ hU hM6 E.sideProd c hS_sub hc_sub hdisjSc
                  (by omega) hc_hi hc_lo (fun U' hU' =>
                    ih c.size hc_lt c (Nat.le_refl _) hc_ml c.vars (Finset.Subset.refl _) U' hU')
              · -- `|c.vars| < X.card / 3` and `|E.sideProd.vars| < X.card / 3`, so `|S ∪ c| + U_rem ≤ |X|`
                let P0 := BlockProd.single (E.sideProd.vars ∪ c.vars)
                  (E.sideProd.toMvPoly * c.toMvPoly)
                  (dependsOnlyOn_mul E.sideProd.toMvPoly_dependsOnlyOn c.toMvPoly_dependsOnlyOn)
                refine ⟨[P0], by have := c.size_pos; simp; omega, ?_, by simp [P0]⟩
                intro P hP
                simp only [List.mem_singleton] at hP; subst hP
                refine ⟨by simpa [P0] using Finset.union_subset hS_sub hc_sub, Or.inl ?_⟩
                simp only [P0, BlockProd.covered_single, Finset.card_union_of_disjoint hdisjSc]
                omega
            obtain ⟨ta, hlena, hgooda, hsuma⟩ := hbranch a ha_lt ha_ml ha_sub hdisjSa ha_hi
            obtain ⟨tb, hlenb, hgoodb, hsumb⟩ := hbranch b hb_lt hb_ml hb_sub hdisjSb hb_hi
            refine ⟨t0 ++ ta ++ tb, ?_, ?_, ?_⟩
            · simp only [List.length_append]; omega
            · intro P hP
              simp only [List.mem_append] at hP
              rcases hP with (h | h) | h
              · exact hgood0 P h
              · exact hgooda P h
              · exact hgoodb P h
            · rw [E.plug_toMvPoly_eq (.add a b), RawMLFormula.toMvPoly_add, mul_add,
                hsum0, hsuma, hsumb]
              simp [List.map_append, List.sum_append]
          · -- Subcase B: stopping node `u = mul a b`
            subst hplug
            obtain ⟨h0_ml, hS_ml, ⟨ha_ml, hb_ml, hdisj_ab⟩, hdisjSu⟩ :=
              E.multilinear_invariants (.mul a b) hml
            have h0_sub : (E.plug (.const 0)).vars ⊆ X :=
              (E.plug_zero_vars_subset (.mul a b)).trans hsub
            have hSu_sub : E.sideProd.vars ∪ (RawMLFormula.mul a b).vars ⊆ X :=
              (E.sideProd_union_vars_subset (.mul a b)).trans hsub
            have hS_sub : E.sideProd.vars ⊆ X := Finset.subset_union_left.trans hSu_sub
            have ha_sub : a.vars ⊆ X :=
              (Finset.subset_union_left.trans Finset.subset_union_right).trans hSu_sub
            have hb_sub : b.vars ⊆ X :=
              (Finset.subset_union_right.trans Finset.subset_union_right).trans hSu_sub
            have hdisjSa : Disjoint E.sideProd.vars a.vars :=
              hdisjSu.mono_right Finset.subset_union_left
            have hdisjSb : Disjoint E.sideProd.vars b.vars :=
              hdisjSu.mono_right Finset.subset_union_right
            have hsz_plug := E.plug_size_eq (.mul a b)
            have ha_pos := a.size_pos
            have hb_pos := b.size_pos
            have hsz_sum : (E.plug (.const 0)).size + a.size + b.size =
                (E.plug (.mul a b)).size := by
              simp only [RawMLFormula.size] at hsz_plug; omega
            have h0_lt : (E.plug (.const 0)).size < s := by omega
            have ha_lt : a.size < s := by omega
            have hb_lt : b.size < s := by omega
            obtain ⟨t0, hlen0, hgood0, hsum0⟩ :=
              ih (E.plug (.const 0)).size h0_lt (E.plug (.const 0)) (Nat.le_refl _) h0_ml
                X h0_sub U_rem hU
            have hu_card : (RawMLFormula.mul a b).vars.card = a.vars.card + b.vars.card :=
              Finset.card_union_of_disjoint hdisj_ab
            -- Helper pairing the smaller child with `E.sideProd` and recursing on the larger child
            have hmul_branch : ∀ (small big : RawMLFormula R n),
                big.size < s → big.size ≤ a.size + b.size →
                big.IsSyntacticMultilinear →
                small.vars ⊆ X → big.vars ⊆ X →
                Disjoint E.sideProd.vars small.vars →
                Disjoint E.sideProd.vars big.vars →
                Disjoint small.vars big.vars →
                3 * big.vars.card ≤ 2 * X.card →
                X.card < 3 * big.vars.card →
                E.sideProd.toMvPoly * (a.toMvPoly * b.toMvPoly) =
                  (RawMLFormula.mul E.sideProd small).toMvPoly * big.toMvPoly →
                ∃ terms : List (BlockProd R n),
                  terms.length ≤ (E.plug (.mul a b)).size ∧
                  (∀ P ∈ terms, GoodBlockProd X Δ U_rem P) ∧
                  (E.plug (.mul a b)).toMvPoly = (terms.map BlockProd.eval).sum := by
              intro small big hbig_lt hbig_sz hbig_ml hsm_sub hbig_sub hSsm hSbig hsmbig
                hbig_hi hbig_lo hprod_eq
              let F := RawMLFormula.mul E.sideProd small
              have hF_sub : F.vars ⊆ X := Finset.union_subset hS_sub hsm_sub
              have hF_disj : Disjoint F.vars big.vars :=
                Finset.disjoint_union_left.mpr ⟨hSbig, hsmbig⟩
              have hF_hi : 3 * F.vars.card ≤ 2 * X.card := by
                have hle : F.vars.card + big.vars.card ≤ X.card := by
                  rw [← Finset.card_union_of_disjoint hF_disj]
                  exact Finset.card_le_card (Finset.union_subset hF_sub hbig_sub)
                omega
              obtain ⟨tb, hlenb, hgoodb, hsumb⟩ :=
                attach_factor_step hΔ hU hM6 F big hF_sub hbig_sub hF_disj hF_hi hbig_hi
                  (by omega) (fun U' hU' =>
                    ih big.size hbig_lt big (Nat.le_refl _) hbig_ml big.vars
                      (Finset.Subset.refl _) U' hU')
              refine ⟨t0 ++ tb, ?_, ?_, ?_⟩
              · simp only [List.length_append]; omega
              · intro P hP
                rcases List.mem_append.mp hP with h | h
                · exact hgood0 P h
                · exact hgoodb P h
              · rw [E.plug_toMvPoly_eq (.mul a b), RawMLFormula.toMvPoly_mul, hprod_eq,
                  hsum0, hsumb]
                simp [List.map_append, List.sum_append]
            by_cases hcmp : a.vars.card ≤ b.vars.card
            · exact hmul_branch a b hb_lt (by omega) hb_ml ha_sub hb_sub hdisjSa hdisjSb
                hdisj_ab hb_hi (by omega) (by simp [mul_assoc])
            · exact hmul_branch b a ha_lt (by omega) ha_ml hb_sub ha_sub hdisjSb hdisjSa
                hdisj_ab.symm ha_hi (by omega) (by simp [mul_assoc, mul_comm])

/-- **Raz's Log-Product Decomposition Theorem (`raz_log_product_decomposition`, Raz 2009 Prop. 2.1):**
Over any commutative semiring `R`, every syntactic multilinear formula `Φ : MultilinearFormula R n`
and block-size threshold `Δ ≥ 1` decomposes into a list of at most `Φ.size` disjoint-block product
polynomials `terms : List (BlockProd R n)` summing to `Φ.toMvPoly`, where every term `P ∈ terms`
EITHER misses at least `Δ` variables (`P.covered.card + Δ ≤ n`) OR contains at least `logSteps n Δ`
pairwise disjoint variable blocks of cardinality at least `Δ`. -/
theorem raz_log_product_decomposition {R : Type} [CommSemiring R] {n : Nat}
    (Φ : MultilinearFormula R n) (Δ : Nat) (hΔ : 1 ≤ Δ) :
    ∃ terms : List (BlockProd R n),
      terms.length ≤ Φ.size ∧
      (∀ P ∈ terms, P.covered.card + Δ ≤ n ∨ logSteps n Δ ≤ P.largeBlockCount Δ) ∧
      Φ.toMvPoly = (terms.map BlockProd.eval).sum := by
  obtain ⟨terms, hlen, hgood, hsum⟩ :=
    raz_log_product_decomposition_aux Δ hΔ Φ.size Φ.raw (Nat.le_refl _) Φ.multilinear
      Finset.univ (Finset.subset_univ _) Δ (Nat.le_refl _)
  refine ⟨terms, hlen, ?_, hsum⟩
  intro P hP
  have h := (hgood P hP).2
  simpa using h

/-! ## Section 5: Canonical Permanent and Determinant Polynomials (`permPoly`, `detPoly`) -/

/-- The `n × n` formal **Permanent polynomial** `permPoly F n = ∑_{σ ∈ S_n} ∏_i X_{i, σ(i)}`
over any commutative semiring `F` in `n * n` matrix variables indexed by `flatMatIdx`. -/
noncomputable def permPoly (F : Type) [CommSemiring F] (n : Nat) :
    MvPolynomial (Fin (n * n)) F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (σ i))

/-- The `n × n` formal **Determinant polynomial** `detPoly F n = det(X_{i, j})` over any
commutative ring `F` in `n * n` matrix variables indexed by `flatMatIdx`. -/
noncomputable def detPoly (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin (n * n)) F :=
  (Matrix.of fun i j : Fin n => (MvPolynomial.X (flatMatIdx i j) : MvPolynomial (Fin (n * n)) F)).det

/-- `birdDetDAG F n` from `AlgebraicNaturalProofsCore` computes `detPoly F n` exactly. -/
theorem birdDetDAG_computes_detPoly (F : Type) [CommRing F] (n : Nat) :
    (birdDetDAG F n).toMvPoly = detPoly F n :=
  birdDetDAG_toMvPoly F n

/-- Explicit Leibniz expansion of `detPoly F n` over `Equiv.Perm (Fin n)`. -/
theorem detPoly_eq_sum_perm (F : Type) [CommRing F] (n : Nat) :
    detPoly F n =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : Int) •
          ∏ i : Fin n, (MvPolynomial.X (flatMatIdx i (σ i)) : MvPolynomial (Fin (n * n)) F) := by
  unfold detPoly
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def]

end PNP.MultilinearFormulaAndLogProdCore
