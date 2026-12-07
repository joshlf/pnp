/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultilinearFormulaAndLogProdCore
import PNP.AlgebraicProofSimulations
import PNP.PolynomialCalculusPHPCore

/-!
# Syntactic Multilinear Calculus (`fMC_F` / `MultilinearPCProof`) Core, Soundness, and Simulations

This module develops the foundational syntax, equational algebra, choice-free soundness, and
polynomial-size simulations for the **Syntactic Multilinear Calculus (`fMC_F`)** introduced by
Ran Raz and Iddo Tzameret (*Propositional proof complexity and syntactic multilinear arithmetic
circuits*, STOC 2006; *Syntactic multilinear arithmetic circuits*, SIAM J. Comput. 37(6):1897–1949,
2008; *The strength of multilinear proofs*, Ann. Pure Appl. Logic 155(3):194–224, 2008).

## Overview

1. **Syntactic Multilinear Polynomial Formulas (`SynMultilinearForm F n`):**
   - Bridges directly to `PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F n`, equipping
     syntactic multilinear formulas with computable ring evaluation (`evalRing`, `eval`), constant
     variable substitution (`substConst`), coefficient-ring homomorphisms (`mapRing`), and choice-free
     multilinear Shannon splitting (`evalRing_shannon_split`) and Boolean variable-product
     multilinearization (`eval_mulVarML_of_bool`).
2. **Syntactic Multilinear Ring Equivalence (`SynMLEqProof F a b`):**
   - Explicit finite derivation trees witnessing commutative-ring identities between syntactic
     multilinear formulas while preserving variable-disjoint multiplication at every step, with
     computable proof size (`size`), constant-substitution functoriality (`substConst`), ring-map
     functoriality (`mapRing`), and constructive `O(|a|)` multilinear Shannon expansion
     (`shannonSplitProof`).
3. **Syntactic Multilinear Calculus (`fMCStep`, `fMCProof` / `MultilinearPCProof`, `fmcCNFSystem`):**
   - Formalizes refutations deriving `1 = 0` from syntactic multilinear axioms via zero introduction,
     axiom introduction, linear combination, variable-disjoint formula multiplication, Boolean
     multilinearized variable multiplication `(x_v^2 ↦ x_v)` (`mulVarML v f := X_v · f|_{X_v = 1}`),
     and syntactic multilinear ring rewriting.
   - Proves **100% choice-free soundness** (`fMCProof_sound`, `fmc_cnf_sound`) over every
     nontrivial commutative ring `[CommRing F] [Nontrivial F]` via concrete formula evaluation.
4. **Polynomial-Size Simulations (`dagRes_to_fMC_poly`, `ns_multilinear_to_fMC`, `fmc_p_simulates_pc`):**
   - Constructs polynomial-size `fMC_F` simulations of general DAG Resolution (`dagResSystem`),
     Nullstellensatz (`algNSCNFSystem F`), and Polynomial Calculus (`AlgebraicProofCore.pcCNFSystem F`
     and `PolynomialCalculusPHP.pcCNFSystem F`) over every nontrivial commutative ring `F`.
-/

namespace PNP.MultilinearFormulaAndLogProdCore.RawMLFormula

/-- Replace every occurrence of `.var i` in a `RawMLFormula F n` with `.const c`. -/
def substConst {F : Type} {n : Nat} (i : Fin n) (c : F) : RawMLFormula F n → RawMLFormula F n
  | .const d => .const d
  | .var j => if j = i then .const c else .var j
  | .smul d a => .smul d (a.substConst i c)
  | .add a b => .add (a.substConst i c) (b.substConst i c)
  | .mul a b => .mul (a.substConst i c) (b.substConst i c)

/-- `substConst` preserves exact syntactic formula size. -/
@[simp] theorem substConst_size {F : Type} {n : Nat} (i : Fin n) (c : F) :
    ∀ a : RawMLFormula F n, (a.substConst i c).size = a.size
  | .const _ => rfl
  | .var j => by dsimp only [substConst]; split_ifs <;> rfl
  | .smul _ a => by simp [substConst, size, substConst_size i c a]
  | .add a b => by simp [substConst, size, substConst_size i c a, substConst_size i c b]
  | .mul a b => by simp [substConst, size, substConst_size i c a, substConst_size i c b]

/-- Every syntactic variable of `a.substConst i c` belongs to `a.vars.erase i`. -/
theorem substConst_vars_subset {F : Type} {n : Nat} (i : Fin n) (c : F) :
    ∀ a : RawMLFormula F n, (a.substConst i c).vars ⊆ a.vars.erase i
  | .const _ => by simp [substConst, vars]
  | .var j => by
      dsimp only [substConst]
      split_ifs with hji
      · simp [vars]
      · intro u hu
        rw [vars, Finset.mem_singleton] at hu
        rw [hu]
        exact Finset.mem_erase.mpr ⟨hji, Finset.mem_singleton_self j⟩
  | .smul _ a => substConst_vars_subset i c a
  | .add a b | .mul a b => by
      intro u hu
      dsimp only [substConst, vars] at hu ⊢
      rcases Finset.mem_union.mp hu with ha | hb
      · have ha' := substConst_vars_subset i c a ha
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha').1,
          Finset.mem_union_left _ (Finset.mem_erase.mp ha').2⟩
      · have hb' := substConst_vars_subset i c b hb
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb').1,
          Finset.mem_union_right _ (Finset.mem_erase.mp hb').2⟩

/-- Variable `i` never appears in `(a.substConst i c).vars`. -/
theorem notMem_vars_substConst {F : Type} {n : Nat} (i : Fin n) (c : F) (a : RawMLFormula F n) :
    i ∉ (a.substConst i c).vars := fun h =>
  (Finset.mem_erase.mp (substConst_vars_subset i c a h)).1 rfl

/-- If `i ∉ a.vars`, `a.substConst i c` equals `a` identically. -/
theorem substConst_eq_self_of_notMem {F : Type} {n : Nat} {i : Fin n} (c : F)
    {a : RawMLFormula F n} (h : i ∉ a.vars) : a.substConst i c = a := by
  induction a with
  | const _ => rfl
  | var j =>
      have hji : j ≠ i := fun heq => h (by simp [vars, heq])
      simp [substConst, hji]
  | smul d a ih => exact congrArg (RawMLFormula.smul d) (ih h)
  | add a b iha ihb =>
      have ha : i ∉ a.vars := fun hi => h (Finset.mem_union_left _ hi)
      have hb : i ∉ b.vars := fun hi => h (Finset.mem_union_right _ hi)
      simp [substConst, iha ha, ihb hb]
  | mul a b iha ihb =>
      have ha : i ∉ a.vars := fun hi => h (Finset.mem_union_left _ hi)
      have hb : i ∉ b.vars := fun hi => h (Finset.mem_union_right _ hi)
      simp [substConst, iha ha, ihb hb]

/-- `substConst` preserves `IsSyntacticMultilinear`. -/
theorem substConst_isSyntacticMultilinear {F : Type} {n : Nat} (i : Fin n) (c : F)
    {a : RawMLFormula F n} (h : a.IsSyntacticMultilinear) :
    (a.substConst i c).IsSyntacticMultilinear := by
  induction a with
  | const _ => trivial
  | var j => dsimp only [substConst]; split_ifs <;> trivial
  | smul _ _ ih => exact ih h
  | add _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
      exact ⟨iha h.1, ihb h.2.1,
        h.2.2.mono (le_trans (substConst_vars_subset i c a) (Finset.erase_subset i a.vars))
          (le_trans (substConst_vars_subset i c b) (Finset.erase_subset i b.vars))⟩

/-- Evaluating `a.substConst i c` at `x` equals evaluating `a` after updating coordinate `i` to `φ c`. -/
theorem evalRing_substConst {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (i : Fin n) (c : F) :
    ∀ a : RawMLFormula F n,
      (a.substConst i c).evalRing φ x = a.evalRing φ (Function.update x i (φ c))
  | .const _ => rfl
  | .var j => by
      dsimp only [substConst, evalRing]
      by_cases hji : j = i
      · subst hji; simp [Function.update, evalRing]
      · simp [hji, Function.update, evalRing]
  | .smul d a => by simp [substConst, evalRing, evalRing_substConst φ x i c a]
  | .add a b => by
      simp [substConst, evalRing, evalRing_substConst φ x i c a, evalRing_substConst φ x i c b]
  | .mul a b => by
      simp [substConst, evalRing, evalRing_substConst φ x i c a, evalRing_substConst φ x i c b]

/-- Evaluation of `a : RawMLFormula F n` depends only on coordinates in `a.vars`. -/
theorem evalRing_congr_vars {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) {x y : Fin n → R} :
    ∀ (a : RawMLFormula F n), (∀ v ∈ a.vars, x v = y v) → a.evalRing φ x = a.evalRing φ y
  | .const _, _ => rfl
  | .var v, h => h v (Finset.mem_singleton_self v)
  | .smul _ a, h => congrArg (_ * ·) (evalRing_congr_vars φ a h)
  | .add a b, h =>
      congrArg₂ (· + ·)
        (evalRing_congr_vars φ a fun v hv => h v (Finset.mem_union_left _ hv))
        (evalRing_congr_vars φ b fun v hv => h v (Finset.mem_union_right _ hv))
  | .mul a b, h =>
      congrArg₂ (· * ·)
        (evalRing_congr_vars φ a fun v hv => h v (Finset.mem_union_left _ hv))
        (evalRing_congr_vars φ b fun v hv => h v (Finset.mem_union_right _ hv))

/-- Map coefficients of a `RawMLFormula` along a function `ψ : F → S`. -/
def mapCoeffs {F S : Type} {n : Nat} (ψ : F → S) : RawMLFormula F n → RawMLFormula S n
  | .const c => .const (ψ c)
  | .var i => .var i
  | .smul c a => .smul (ψ c) (a.mapCoeffs ψ)
  | .add a b => .add (a.mapCoeffs ψ) (b.mapCoeffs ψ)
  | .mul a b => .mul (a.mapCoeffs ψ) (b.mapCoeffs ψ)

/-- `mapCoeffs` preserves `size` identically. -/
@[simp] theorem mapCoeffs_size {F S : Type} {n : Nat} (ψ : F → S) :
    ∀ a : RawMLFormula F n, (a.mapCoeffs ψ).size = a.size
  | .const _ | .var _ => rfl
  | .smul _ a => by simp [mapCoeffs, size, mapCoeffs_size ψ a]
  | .add a b | .mul a b => by simp [mapCoeffs, size, mapCoeffs_size ψ a, mapCoeffs_size ψ b]

/-- `mapCoeffs` preserves `vars` identically. -/
@[simp] theorem mapCoeffs_vars {F S : Type} {n : Nat} (ψ : F → S) :
    ∀ a : RawMLFormula F n, (a.mapCoeffs ψ).vars = a.vars
  | .const _ | .var _ => rfl
  | .smul _ a => mapCoeffs_vars ψ a
  | .add a b | .mul a b => by simp [mapCoeffs, vars, mapCoeffs_vars ψ a, mapCoeffs_vars ψ b]

/-- `mapCoeffs` preserves `IsSyntacticMultilinear`. -/
theorem mapCoeffs_isSyntacticMultilinear {F S : Type} {n : Nat} (ψ : F → S)
    {a : RawMLFormula F n} (h : a.IsSyntacticMultilinear) :
    (a.mapCoeffs ψ).IsSyntacticMultilinear := by
  induction a with
  | const _ | var _ => trivial
  | smul _ _ ih => exact ih h
  | add _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
      refine ⟨iha h.1, ihb h.2.1, ?_⟩
      simpa [mapCoeffs_vars] using h.2.2

/-- Ring evaluation commutes with `mapCoeffs` along a ring homomorphism `ψ : F →+* S`. -/
theorem evalRing_mapCoeffs {F S R : Type} [CommSemiring F] [CommSemiring S] [CommSemiring R]
    {n : Nat} (ψ : F →+* S) (φ : S →+* R) (x : Fin n → R) :
    ∀ a : RawMLFormula F n, (a.mapCoeffs ψ).evalRing φ x = a.evalRing (φ.comp ψ) x
  | .const _ | .var _ => rfl
  | .smul _ a => by simp [mapCoeffs, evalRing, evalRing_mapCoeffs ψ φ x a]
  | .add a b => by simp [mapCoeffs, evalRing, evalRing_mapCoeffs ψ φ x a, evalRing_mapCoeffs ψ φ x b]
  | .mul a b => by simp [mapCoeffs, evalRing, evalRing_mapCoeffs ψ φ x a, evalRing_mapCoeffs ψ φ x b]

/-- Choice-free multilinear Shannon decomposition for `RawMLFormula.evalRing`: over every
commutative ring `R`, any syntactically multilinear formula `a` satisfies
`a(x) = (1 - x_i) · a|_{x_i = 0}(x) + x_i · a|_{x_i = 1}(x)`. -/
theorem evalRing_shannon_split {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (i : Fin n)
    {a : RawMLFormula F n} (h : a.IsSyntacticMultilinear) :
    a.evalRing φ x =
      (1 - x i) * (a.substConst i 0).evalRing φ x + x i * (a.substConst i 1).evalRing φ x := by
  induction a with
  | const c => dsimp only [substConst, evalRing]; ring
  | var j =>
      dsimp only [substConst, evalRing]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, evalRing, map_zero, map_one]; ring
      · simp only [hji, ↓reduceIte, evalRing]; ring
  | smul c a ih =>
      have ih' := ih h
      dsimp only [substConst, evalRing]
      rw [ih']; ring
  | add a b iha ihb =>
      have iha' := iha h.1
      have ihb' := ihb h.2
      dsimp only [substConst, evalRing]
      rw [iha', ihb']; ring
  | mul a b iha ihb =>
      rcases h with ⟨ha, hb, hdisj⟩
      dsimp only [substConst, evalRing]
      by_cases hia : i ∈ a.vars
      · have hib : i ∉ b.vars := Finset.disjoint_left.mp hdisj hia
        rw [substConst_eq_self_of_notMem 0 hib, substConst_eq_self_of_notMem 1 hib, iha ha]
        ring
      · rw [substConst_eq_self_of_notMem 0 hia, substConst_eq_self_of_notMem 1 hia, ihb hb]
        ring

end PNP.MultilinearFormulaAndLogProdCore.RawMLFormula

namespace PNP.SyntacticMultilinearCalculusCore

open scoped BigOperators
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (PSimulates cnfSize length_lt_cnfSize)
open PNP.IdealProofSystem (AlgCircuit SparsePoly cnfToPolySystem
  clauseToCircuit boolAssignToRing)
open PNP.PolynomialCalculusPHP (sparsePolyToMvPoly)
open PNP.AlgebraicProofCore (polySize clausePoly litPoly AlgNSRefutation algNSCNFSystem
  clampMono mlPoly mlPoly_zero mlPoly_one mlPoly_add mlPoly_neg mlPoly_sub mlPoly_sum
  mlPoly_monomial mlPoly_mul_left mlPoly_mul_boolAx polySize_mlPoly_le pc_p_simulates_algNS
  PCStep pcEvalStep pcLinesAux pcLines pcLinesAux_append pcLinesAux_length_eq)

/-! ## Section 1: Syntactic Multilinear Formulas (`SynMultilinearForm`) & Combinators -/

/-- A **Syntactic Multilinear Polynomial Formula** over `F` in `n` variables (`SynMultilinearForm F n`),
where every multiplication gate multiplies subformulas on disjoint syntactic variable sets,
wrapping `PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F n`. -/
structure SynMultilinearForm (F : Type) (n : Nat) where
  -- Underlying `MultilinearFormula F n` tree with verified disjoint-variable products.
  form : MultilinearFormula F n
namespace SynMultilinearForm

/-- Syntactic node count (`size`) of `a : SynMultilinearForm F n`. -/
def size {F : Type} {n : Nat} (a : SynMultilinearForm F n) : Nat :=
  a.form.size

/-- Every `SynMultilinearForm` has strictly positive `size`. -/
theorem size_pos {F : Type} {n : Nat} (a : SynMultilinearForm F n) : 0 < a.size :=
  a.form.size_pos

/-- Syntactic variable set (`vars`) of `a : SynMultilinearForm F n`. -/
def vars {F : Type} {n : Nat} (a : SynMultilinearForm F n) : Finset (Fin n) :=
  a.form.vars

/-- Formal multivariate polynomial in `MvPolynomial (Fin n) F` computed by `a`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (a : SynMultilinearForm F n) : MvPolynomial (Fin n) F :=
  a.form.toMvPoly

/-- Constant syntactic multilinear formula `c`. -/
def const {F : Type} {n : Nat} (c : F) : SynMultilinearForm F n :=
  ⟨⟨.const c, trivial⟩⟩

/-- Zero syntactic multilinear formula `0`. -/
def zero {F : Type} [Zero F] {n : Nat} : SynMultilinearForm F n :=
  const 0

/-- Unit syntactic multilinear formula `1`. -/
def one {F : Type} [One F] {n : Nat} : SynMultilinearForm F n :=
  const 1

/-- Variable syntactic multilinear formula `X_i`. -/
def var {F : Type} {n : Nat} (i : Fin n) : SynMultilinearForm F n :=
  ⟨⟨.var i, trivial⟩⟩

/-- Scalar multiple `c • a` of a syntactic multilinear formula. -/
def smul {F : Type} {n : Nat} (c : F) (a : SynMultilinearForm F n) : SynMultilinearForm F n :=
  ⟨⟨.smul c a.form.raw, a.form.multilinear⟩⟩

/-- Negation `(-1) • a` of a syntactic multilinear formula. -/
def neg {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) : SynMultilinearForm F n :=
  smul (-1) a

/-- Sum `a + b` of two syntactic multilinear formulas. -/
def add {F : Type} {n : Nat} (a b : SynMultilinearForm F n) : SynMultilinearForm F n :=
  ⟨⟨.add a.form.raw b.form.raw, ⟨a.form.multilinear, b.form.multilinear⟩⟩⟩

/-- Difference `a + (-1) • b` of two syntactic multilinear formulas. -/
def sub {F : Type} [CommRing F] {n : Nat} (a b : SynMultilinearForm F n) : SynMultilinearForm F n :=
  add a (neg b)

/-- Variable-disjoint product `a * b` of two syntactic multilinear formulas. -/
def disjMul {F : Type} {n : Nat} (a b : SynMultilinearForm F n)
    (hdisj : Disjoint a.vars b.vars) : SynMultilinearForm F n :=
  ⟨⟨.mul a.form.raw b.form.raw, ⟨a.form.multilinear, b.form.multilinear, hdisj⟩⟩⟩

/-- Substitute constant `c` for variable `i` in `a : SynMultilinearForm F n`. -/
def substConst {F : Type} {n : Nat} (i : Fin n) (c : F)
    (a : SynMultilinearForm F n) : SynMultilinearForm F n :=
  ⟨⟨a.form.raw.substConst i c, a.form.raw.substConst_isSyntacticMultilinear i c a.form.multilinear⟩⟩

/-- Multilinearized variable multiplication `X_v · (a|_{X_v = 1})`. -/
def mulVarML {F : Type} [One F] {n : Nat} (v : Fin n)
    (a : SynMultilinearForm F n) : SynMultilinearForm F n :=
  disjMul (var v) (a.substConst v 1) (by
    change Disjoint ({v} : Finset (Fin n)) (a.form.raw.substConst v 1).vars
    exact Finset.disjoint_singleton_left.mpr (a.form.raw.notMem_vars_substConst v 1))

/-- Map coefficients of `a` along a ring homomorphism `ψ : F →+* S`. -/
def mapRing {F S : Type} [CommSemiring F] [CommSemiring S] {n : Nat} (ψ : F →+* S)
    (a : SynMultilinearForm F n) : SynMultilinearForm S n :=
  ⟨⟨a.form.raw.mapCoeffs ψ, a.form.raw.mapCoeffs_isSyntacticMultilinear ψ a.form.multilinear⟩⟩

/-- Computable `R`-algebra evaluation of `a : SynMultilinearForm F n`. -/
def evalRing {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (a : SynMultilinearForm F n) : R :=
  a.form.raw.evalRing φ x

/-- Computable pointwise evaluation of `a : SynMultilinearForm F n` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat} (a : SynMultilinearForm F n) (x : Fin n → F) : F :=
  a.form.raw.eval x

/-- Size of `const c` is `1`. -/
@[simp] theorem size_const {F : Type} {n : Nat} (c : F) : (const c : SynMultilinearForm F n).size = 1 := rfl

/-- Size of `zero` is `1`. -/
@[simp] theorem size_zero {F : Type} [Zero F] {n : Nat} : (zero : SynMultilinearForm F n).size = 1 := rfl

/-- Size of `one` is `1`. -/
@[simp] theorem size_one {F : Type} [One F] {n : Nat} : (one : SynMultilinearForm F n).size = 1 := rfl

/-- Size of `var i` is `1`. -/
@[simp] theorem size_var {F : Type} {n : Nat} (i : Fin n) : (var i : SynMultilinearForm F n).size = 1 := rfl

/-- Size of `smul c a` is `1 + a.size`. -/
@[simp] theorem size_smul {F : Type} {n : Nat} (c : F) (a : SynMultilinearForm F n) :
    (smul c a).size = 1 + a.size := rfl

/-- Size of `neg a` is `1 + a.size`. -/
@[simp] theorem size_neg {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    (neg a).size = 1 + a.size := rfl

/-- Size of `add a b` is `1 + a.size + b.size`. -/
@[simp] theorem size_add {F : Type} {n : Nat} (a b : SynMultilinearForm F n) :
    (add a b).size = 1 + a.size + b.size := rfl

/-- Size of `sub a b` is `2 + a.size + b.size`. -/
@[simp] theorem size_sub {F : Type} [CommRing F] {n : Nat} (a b : SynMultilinearForm F n) :
    (sub a b).size = 1 + a.size + (1 + b.size) := rfl

/-- Size of `disjMul a b h` is `1 + a.size + b.size`. -/
@[simp] theorem size_disjMul {F : Type} {n : Nat} (a b : SynMultilinearForm F n)
    (h : Disjoint a.vars b.vars) : (disjMul a b h).size = 1 + a.size + b.size := rfl

/-- Size of `substConst i c a` equals `a.size`. -/
@[simp] theorem size_substConst {F : Type} {n : Nat} (i : Fin n) (c : F)
    (a : SynMultilinearForm F n) : (a.substConst i c).size = a.size := a.form.raw.substConst_size i c

/-- Size of `mulVarML v a` is `2 + a.size`. -/
@[simp] theorem size_mulVarML {F : Type} [One F] {n : Nat} (v : Fin n)
    (a : SynMultilinearForm F n) : (mulVarML v a).size = 2 + a.size := by simp [mulVarML]

/-- Size of `mapRing ψ a` equals `a.size`. -/
@[simp] theorem size_mapRing {F S : Type} [CommSemiring F] [CommSemiring S] {n : Nat}
    (ψ : F →+* S) (a : SynMultilinearForm F n) : (a.mapRing ψ).size = a.size := a.form.raw.mapCoeffs_size ψ

/-- Syntactic variable set of `const c` is `∅`. -/
@[simp] theorem vars_const {F : Type} {n : Nat} (c : F) : (const c : SynMultilinearForm F n).vars = ∅ := rfl

/-- Syntactic variable set of `zero` is `∅`. -/
@[simp] theorem vars_zero {F : Type} [Zero F] {n : Nat} : (zero : SynMultilinearForm F n).vars = ∅ := rfl

/-- Syntactic variable set of `one` is `∅`. -/
@[simp] theorem vars_one {F : Type} [One F] {n : Nat} : (one : SynMultilinearForm F n).vars = ∅ := rfl

/-- Syntactic variable set of `var i` is `{i}`. -/
@[simp] theorem vars_var {F : Type} {n : Nat} (i : Fin n) : (var i : SynMultilinearForm F n).vars = {i} := rfl

/-- Syntactic variable set of `smul c a` is `a.vars`. -/
@[simp] theorem vars_smul {F : Type} {n : Nat} (c : F) (a : SynMultilinearForm F n) :
    (smul c a).vars = a.vars := rfl

/-- Syntactic variable set of `neg a` is `a.vars`. -/
@[simp] theorem vars_neg {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    (neg a).vars = a.vars := rfl

/-- Syntactic variable set of `add a b` is `a.vars ∪ b.vars`. -/
@[simp] theorem vars_add {F : Type} {n : Nat} (a b : SynMultilinearForm F n) :
    (add a b).vars = a.vars ∪ b.vars := rfl

/-- Syntactic variable set of `sub a b` is `a.vars ∪ b.vars`. -/
@[simp] theorem vars_sub {F : Type} [CommRing F] {n : Nat} (a b : SynMultilinearForm F n) :
    (sub a b).vars = a.vars ∪ b.vars := rfl

/-- Syntactic variable set of `disjMul a b h` is `a.vars ∪ b.vars`. -/
@[simp] theorem vars_disjMul {F : Type} {n : Nat} (a b : SynMultilinearForm F n)
    (h : Disjoint a.vars b.vars) : (disjMul a b h).vars = a.vars ∪ b.vars := rfl

/-- Syntactic variable set of `mapRing ψ a` equals `a.vars`. -/
@[simp] theorem vars_mapRing {F S : Type} [CommSemiring F] [CommSemiring S] {n : Nat}
    (ψ : F →+* S) (a : SynMultilinearForm F n) : (a.mapRing ψ).vars = a.vars :=
  a.form.raw.mapCoeffs_vars ψ

/-- Every variable in `(a.substConst i c).vars` belongs to `a.vars.erase i`. -/
theorem vars_substConst_subset {F : Type} {n : Nat} (i : Fin n) (c : F)
    (a : SynMultilinearForm F n) : (a.substConst i c).vars ⊆ a.vars.erase i :=
  a.form.raw.substConst_vars_subset i c

/-- Variable `i` is absent from `(a.substConst i c).vars`. -/
theorem notMem_vars_substConst {F : Type} {n : Nat} (i : Fin n) (c : F)
    (a : SynMultilinearForm F n) : i ∉ (a.substConst i c).vars :=
  a.form.raw.notMem_vars_substConst i c

/-- If `i ∉ a.vars`, then `a.substConst i c = a`. -/
theorem substConst_eq_self_of_notMem {F : Type} {n : Nat} {i : Fin n} (c : F)
    {a : SynMultilinearForm F n} (h : i ∉ a.vars) : a.substConst i c = a := by
  rcases a with ⟨⟨raw, hml⟩⟩
  dsimp only [substConst]
  congr 2
  exact RawMLFormula.substConst_eq_self_of_notMem c h

/-- Simp lemma for `evalRing` on `const c`. -/
@[simp] theorem evalRing_const {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (c : F) :
    (const c : SynMultilinearForm F n).evalRing φ x = φ c := rfl

/-- Simp lemma for `evalRing` on `zero`. -/
@[simp] theorem evalRing_zero {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) :
    (zero : SynMultilinearForm F n).evalRing φ x = 0 := map_zero φ

/-- Simp lemma for `evalRing` on `one`. -/
@[simp] theorem evalRing_one {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) :
    (one : SynMultilinearForm F n).evalRing φ x = 1 := map_one φ

/-- Simp lemma for `evalRing` on `var i`. -/
@[simp] theorem evalRing_var {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (i : Fin n) :
    (var i : SynMultilinearForm F n).evalRing φ x = x i := rfl

/-- Simp lemma for `evalRing` on `smul c a`. -/
@[simp] theorem evalRing_smul {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (c : F) (a : SynMultilinearForm F n) :
    (smul c a).evalRing φ x = φ c * a.evalRing φ x := rfl

/-- Simp lemma for `evalRing` on `neg a`. -/
@[simp] theorem evalRing_neg {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (a : SynMultilinearForm F n) :
    (neg a).evalRing φ x = -(a.evalRing φ x) := by
  change φ (-1) * a.evalRing φ x = -(a.evalRing φ x)
  rw [map_neg, map_one, neg_one_mul]

/-- Simp lemma for `evalRing` on `add a b`. -/
@[simp] theorem evalRing_add {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (a b : SynMultilinearForm F n) :
    (add a b).evalRing φ x = a.evalRing φ x + b.evalRing φ x := rfl

/-- Simp lemma for `evalRing` on `sub a b`. -/
@[simp] theorem evalRing_sub {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (a b : SynMultilinearForm F n) :
    (sub a b).evalRing φ x = a.evalRing φ x - b.evalRing φ x := by
  simp [sub, sub_eq_add_neg]

/-- Simp lemma for `evalRing` on `disjMul a b h`. -/
@[simp] theorem evalRing_disjMul {F R : Type} [CommSemiring F] [CommSemiring R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (a b : SynMultilinearForm F n) (h : Disjoint a.vars b.vars) :
    (disjMul a b h).evalRing φ x = a.evalRing φ x * b.evalRing φ x := rfl

/-- `eval` equals `evalRing (RingHom.id F)`. -/
theorem eval_eq_evalRing {F : Type} [CommSemiring F] {n : Nat}
    (a : SynMultilinearForm F n) (x : Fin n → F) :
    a.eval x = a.evalRing (RingHom.id F) x := rfl

/-- `toMvPoly` equals `evalRing MvPolynomial.C MvPolynomial.X`. -/
theorem toMvPoly_eq_evalRing {F : Type} [CommSemiring F] {n : Nat}
    (a : SynMultilinearForm F n) :
    a.toMvPoly = a.evalRing MvPolynomial.C MvPolynomial.X := rfl

/-- Agreement between computable `a.eval x` and `MvPolynomial.eval x a.toMvPoly`. -/
theorem eval_eq_mvPoly_eval {F : Type} [CommSemiring F] {n : Nat}
    (a : SynMultilinearForm F n) (x : Fin n → F) :
    a.eval x = MvPolynomial.eval x a.toMvPoly := by
  rcases a with ⟨⟨raw, hml⟩⟩
  dsimp only [eval, RawMLFormula.eval, toMvPoly, MultilinearFormula.toMvPoly, RawMLFormula.toMvPoly]
  clear hml
  induction raw with
  | const c => simp [RawMLFormula.evalRing]
  | var i => simp [RawMLFormula.evalRing]
  | smul c u ih => simp [RawMLFormula.evalRing, map_mul, ih]
  | add u v ihu ihv => simp [RawMLFormula.evalRing, map_add, ihu, ihv]
  | mul u v ihu ihv => simp [RawMLFormula.evalRing, map_mul, ihu, ihv]

/-- Choice-free multilinear Shannon expansion of `a.evalRing φ x` along variable `i`. -/
theorem evalRing_shannon_split {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (i : Fin n) (a : SynMultilinearForm F n) :
    a.evalRing φ x =
      (1 - x i) * (a.substConst i 0).evalRing φ x + x i * (a.substConst i 1).evalRing φ x :=
  a.form.raw.evalRing_shannon_split φ x i a.form.multilinear

/-- **Choice-Free Boolean Multilinearized Product Soundness (`eval_mulVarML_of_bool`):**
Over any commutative ring `F`, whenever `x v ^ 2 - x v = 0`, `(mulVarML v a).eval x = x v * a.eval x`. -/
theorem eval_mulVarML_of_bool {F : Type} [CommRing F] {n : Nat}
    (v : Fin n) (a : SynMultilinearForm F n) (x : Fin n → F) (hbool : x v ^ 2 - x v = 0) :
    (mulVarML v a).eval x = x v * a.eval x := by
  rw [eval_eq_evalRing, eval_eq_evalRing, evalRing_shannon_split (RingHom.id F) x v a]
  change x v * (a.substConst v 1).evalRing (RingHom.id F) x = _
  have hsq : x v * x v = x v := by
    calc x v * x v = (x v ^ 2 - x v) + x v := by ring
      _ = 0 + x v := by rw [hbool]
      _ = x v := zero_add _
  calc x v * (a.substConst v 1).evalRing (RingHom.id F) x
      = (x v - x v * x v) * (a.substConst v 0).evalRing (RingHom.id F) x +
          (x v * x v) * (a.substConst v 1).evalRing (RingHom.id F) x := by
            rw [hsq, sub_self, zero_mul, zero_add]
    _ = x v * ((1 - x v) * (a.substConst v 0).evalRing (RingHom.id F) x +
          x v * (a.substConst v 1).evalRing (RingHom.id F) x) := by ring

end SynMultilinearForm

/-! ## Section 2: Syntactic Multilinear Ring Equivalence (`SynMLEqProof`) -/

/-- Explicit syntactic derivation witnessing commutative-ring equivalence between two syntactic
multilinear formulas `a, b : SynMultilinearForm F n` while maintaining variable disjointness at
every multiplication node. -/
inductive SynMLEqProof (F : Type) [CommRing F] {n : Nat} :
    SynMultilinearForm F n → SynMultilinearForm F n → Type where
  | refl (a : SynMultilinearForm F n) : SynMLEqProof F a a
  | symm {a b : SynMultilinearForm F n} : SynMLEqProof F a b → SynMLEqProof F b a
  | trans {a b c : SynMultilinearForm F n} :
      SynMLEqProof F a b → SynMLEqProof F b c → SynMLEqProof F a c
  | congrSmul (c : F) {a a' : SynMultilinearForm F n} :
      SynMLEqProof F a a' → SynMLEqProof F (.smul c a) (.smul c a')
  | congrAdd {a a' b b' : SynMultilinearForm F n} :
      SynMLEqProof F a a' → SynMLEqProof F b b' → SynMLEqProof F (.add a b) (.add a' b')
  | congrDisjMul {a a' b b' : SynMultilinearForm F n}
      (hab : Disjoint a.vars b.vars) (hab' : Disjoint a'.vars b'.vars) :
      SynMLEqProof F a a' → SynMLEqProof F b b' →
      SynMLEqProof F (.disjMul a b hab) (.disjMul a' b' hab')
  | addComm (a b : SynMultilinearForm F n) :
      SynMLEqProof F (.add a b) (.add b a)
  | addAssoc (a b c : SynMultilinearForm F n) :
      SynMLEqProof F (.add (.add a b) c) (.add a (.add b c))
  | zeroAdd (a : SynMultilinearForm F n) :
      SynMLEqProof F (.add .zero a) a
  | addNeg (a : SynMultilinearForm F n) :
      SynMLEqProof F (.add a (.smul (-1) a)) .zero
  | constAdd (c₁ c₂ : F) :
      SynMLEqProof F (.add (.const c₁) (.const c₂)) (.const (c₁ + c₂))
  | constSmul (c₁ c₂ : F) :
      SynMLEqProof F (.smul c₁ (.const c₂)) (.const (c₁ * c₂))
  | smulSmul (c₁ c₂ : F) (a : SynMultilinearForm F n) :
      SynMLEqProof F (.smul c₁ (.smul c₂ a)) (.smul (c₁ * c₂) a)
  | oneSmul (a : SynMultilinearForm F n) :
      SynMLEqProof F (.smul 1 a) a
  | zeroSmul (a : SynMultilinearForm F n) :
      SynMLEqProof F (.smul 0 a) .zero
  | addSmul (c₁ c₂ : F) (a : SynMultilinearForm F n) :
      SynMLEqProof F (.smul (c₁ + c₂) a) (.add (.smul c₁ a) (.smul c₂ a))
  | smulAdd (c : F) (a b : SynMultilinearForm F n) :
      SynMLEqProof F (.smul c (.add a b)) (.add (.smul c a) (.smul c b))
  | constMulEqSmul (c : F) (a : SynMultilinearForm F n) :
      SynMLEqProof F (.disjMul (.const c) a (by simp)) (.smul c a)
  | mulComm (a b : SynMultilinearForm F n) (h : Disjoint a.vars b.vars) :
      SynMLEqProof F (.disjMul a b h) (.disjMul b a h.symm)
  | mulAssoc (a b c : SynMultilinearForm F n)
      (hab : Disjoint a.vars b.vars)
      (hab_c : Disjoint (SynMultilinearForm.disjMul a b hab).vars c.vars)
      (hbc : Disjoint b.vars c.vars)
      (ha_bc : Disjoint a.vars (SynMultilinearForm.disjMul b c hbc).vars) :
      SynMLEqProof F (.disjMul (.disjMul a b hab) c hab_c) (.disjMul a (.disjMul b c hbc) ha_bc)
  | smulMulLeft (c : F) (a b : SynMultilinearForm F n) (h : Disjoint a.vars b.vars) :
      SynMLEqProof F (.disjMul (.smul c a) b (by simpa using h)) (.smul c (.disjMul a b h))
  | leftDistrib (a b c : SynMultilinearForm F n)
      (hab : Disjoint a.vars b.vars) (hac : Disjoint a.vars c.vars)
      (habc : Disjoint a.vars (SynMultilinearForm.add b c).vars) :
      SynMLEqProof F (.disjMul a (.add b c) habc) (.add (.disjMul a b hab) (.disjMul a c hac))

namespace SynMLEqProof

/-- Syntactic step count (`size`) of an equational derivation `SynMLEqProof`. -/
def size {F : Type} [CommRing F] {n : Nat} :
    {a b : SynMultilinearForm F n} → SynMLEqProof F a b → Nat
  | _, _, .refl _ => 1
  | _, _, .symm p => 1 + p.size
  | _, _, .trans p q => 1 + p.size + q.size
  | _, _, .congrSmul _ p => 1 + p.size
  | _, _, .congrAdd p q => 1 + p.size + q.size
  | _, _, .congrDisjMul _ _ p q => 1 + p.size + q.size
  | _, _, .addComm _ _ | _, _, .addAssoc _ _ _ | _, _, .zeroAdd _ | _, _, .addNeg _
  | _, _, .constAdd _ _ | _, _, .constSmul _ _ | _, _, .smulSmul _ _ _ | _, _, .oneSmul _
  | _, _, .zeroSmul _ | _, _, .addSmul _ _ _ | _, _, .smulAdd _ _ _ | _, _, .constMulEqSmul _ _
  | _, _, .mulComm _ _ _ | _, _, .mulAssoc _ _ _ _ _ _ _ | _, _, .smulMulLeft _ _ _ _
  | _, _, .leftDistrib _ _ _ _ _ _ => 1

/-- Every `SynMLEqProof` has strictly positive `size`. -/
theorem size_pos {F : Type} [CommRing F] {n : Nat} {a b : SynMultilinearForm F n} :
    ∀ p : SynMLEqProof F a b, 0 < p.size
  | .refl _ | .addComm _ _ | .addAssoc _ _ _ | .zeroAdd _ | .addNeg _ | .constAdd _ _
  | .constSmul _ _ | .smulSmul _ _ _ | .oneSmul _ | .zeroSmul _ | .addSmul _ _ _ | .smulAdd _ _ _
  | .constMulEqSmul _ _ | .mulComm _ _ _ | .mulAssoc _ _ _ _ _ _ _ | .smulMulLeft _ _ _ _
  | .leftDistrib _ _ _ _ _ _ => Nat.one_pos
  | .symm _ | .trans _ _ | .congrSmul _ _ | .congrAdd _ _ | .congrDisjMul _ _ _ _ => by simp [size]

/-- **Choice-Free Universal Soundness of `SynMLEqProof` (`evalRing_eq`):**
Every equational proof `SynMLEqProof F a b` preserves `evalRing φ x` across every commutative
ring `R`, homomorphism `φ : F →+* R`, and assignment `x : Fin n → R`. -/
theorem evalRing_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) {a b : SynMultilinearForm F n} :
    SynMLEqProof F a b → a.evalRing φ x = b.evalRing φ x
  | .refl _ => rfl
  | .symm p => (p.evalRing_eq φ x).symm
  | .trans p q => (p.evalRing_eq φ x).trans (q.evalRing_eq φ x)
  | .congrSmul c p => by simp [p.evalRing_eq φ x]
  | .congrAdd p q => by simp [p.evalRing_eq φ x, q.evalRing_eq φ x]
  | .congrDisjMul _ _ p q => by simp [p.evalRing_eq φ x, q.evalRing_eq φ x]
  | .addComm _ _ => by simp [add_comm]
  | .addAssoc _ _ _ => by simp [add_assoc]
  | .zeroAdd _ => by simp
  | .addNeg _ => by simp
  | .constAdd _ _ => by simp
  | .constSmul _ _ => by simp
  | .smulSmul _ _ _ => by simp [mul_assoc]
  | .oneSmul _ => by simp
  | .zeroSmul _ => by simp
  | .addSmul _ _ _ => by simp [add_mul]
  | .smulAdd _ _ _ => by simp [mul_add]
  | .constMulEqSmul _ _ => rfl
  | .mulComm a b h => by
      rw [SynMultilinearForm.evalRing_disjMul, SynMultilinearForm.evalRing_disjMul, mul_comm]
  | .mulAssoc a b c hab hab_c hbc ha_bc => by
      simp [SynMultilinearForm.evalRing_disjMul, mul_assoc]
  | .smulMulLeft c a b h => by
      simp [SynMultilinearForm.evalRing_disjMul, mul_assoc]
  | .leftDistrib a b c hab hac habc => by
      simp [SynMultilinearForm.evalRing_disjMul, mul_add]

/-- Every `SynMLEqProof F a b` preserves pointwise evaluation `eval x`. -/
theorem eval_eq {F : Type} [CommRing F] {n : Nat} {a b : SynMultilinearForm F n}
    (p : SynMLEqProof F a b) (x : Fin n → F) : a.eval x = b.eval x :=
  p.evalRing_eq (RingHom.id F) x

/-- Every `SynMLEqProof F a b` preserves formal multivariate polynomials `toMvPoly`. -/
theorem toMvPoly_eq {F : Type} [CommRing F] {n : Nat} {a b : SynMultilinearForm F n}
    (p : SynMLEqProof F a b) : a.toMvPoly = b.toMvPoly :=
  p.evalRing_eq MvPolynomial.C MvPolynomial.X

/-- Transport a `SynMLEqProof` across definitionally/propositionally equal endpoints. -/
def castEq {F : Type} [CommRing F] {n : Nat}
    {a a' b b' : SynMultilinearForm F n} (p : SynMLEqProof F a b)
    (ha : a = a') (hb : b = b') : SynMLEqProof F a' b' :=
  ha ▸ hb ▸ p

/-- `castEq` preserves `size` identically. -/
@[simp] theorem size_castEq {F : Type} [CommRing F] {n : Nat}
    {a a' b b' : SynMultilinearForm F n} (p : SynMLEqProof F a b)
    (ha : a = a') (hb : b = b') : (p.castEq ha hb).size = p.size := by
  subst ha; subst hb; rfl

private theorem substConst_disjoint {F : Type} {n : Nat} (i : Fin n) (c : F)
    {a b : SynMultilinearForm F n} (h : Disjoint a.vars b.vars) :
    Disjoint (a.substConst i c).vars (b.substConst i c).vars :=
  h.mono (le_trans (a.vars_substConst_subset i c) (Finset.erase_subset i _))
    (le_trans (b.vars_substConst_subset i c) (Finset.erase_subset i _))

/-- Substitute constant `c` for variable `i` throughout an equational proof `SynMLEqProof`,
preserving exact proof `size`. -/
def substConst {F : Type} [CommRing F] {n : Nat} (i : Fin n) (c : F) :
    {a b : SynMultilinearForm F n} → SynMLEqProof F a b →
    SynMLEqProof F (a.substConst i c) (b.substConst i c)
  | _, _, .refl a => .refl (a.substConst i c)
  | _, _, .symm p => .symm (p.substConst i c)
  | _, _, .trans p q => .trans (p.substConst i c) (q.substConst i c)
  | _, _, .congrSmul d p => .congrSmul d (p.substConst i c)
  | _, _, .congrAdd p q => .congrAdd (p.substConst i c) (q.substConst i c)
  | _, _, .congrDisjMul hab hab' p q =>
      .congrDisjMul (substConst_disjoint i c hab) (substConst_disjoint i c hab')
        (p.substConst i c) (q.substConst i c)
  | _, _, .addComm a b => .addComm (a.substConst i c) (b.substConst i c)
  | _, _, .addAssoc a b d => .addAssoc (a.substConst i c) (b.substConst i c) (d.substConst i c)
  | _, _, .zeroAdd a => .zeroAdd (a.substConst i c)
  | _, _, .addNeg a => .addNeg (a.substConst i c)
  | _, _, .constAdd c₁ c₂ => .constAdd c₁ c₂
  | _, _, .constSmul c₁ c₂ => .constSmul c₁ c₂
  | _, _, .smulSmul c₁ c₂ a => .smulSmul c₁ c₂ (a.substConst i c)
  | _, _, .oneSmul a => .oneSmul (a.substConst i c)
  | _, _, .zeroSmul a => .zeroSmul (a.substConst i c)
  | _, _, .addSmul c₁ c₂ a => .addSmul c₁ c₂ (a.substConst i c)
  | _, _, .smulAdd d a b => .smulAdd d (a.substConst i c) (b.substConst i c)
  | _, _, .constMulEqSmul d a => .constMulEqSmul d (a.substConst i c)
  | _, _, .mulComm a b h => .mulComm (a.substConst i c) (b.substConst i c) (substConst_disjoint i c h)
  | _, _, .mulAssoc a b d hab hab_d hbd ha_bd =>
      .mulAssoc (a.substConst i c) (b.substConst i c) (d.substConst i c)
        (substConst_disjoint i c hab) (substConst_disjoint i c hab_d)
        (substConst_disjoint i c hbd) (substConst_disjoint i c ha_bd)
  | _, _, .smulMulLeft d a b h =>
      .smulMulLeft d (a.substConst i c) (b.substConst i c) (substConst_disjoint i c h)
  | _, _, .leftDistrib a b d hab had habd =>
      .leftDistrib (a.substConst i c) (b.substConst i c) (d.substConst i c)
        (substConst_disjoint i c hab) (substConst_disjoint i c had) (substConst_disjoint i c habd)

/-- `substConst` on `SynMLEqProof` preserves `size` identically. -/
@[simp] theorem size_substConst {F : Type} [CommRing F] {n : Nat} (i : Fin n) (c : F)
    {a b : SynMultilinearForm F n} :
    ∀ p : SynMLEqProof F a b, (p.substConst i c).size = p.size
  | .refl _ | .addComm _ _ | .addAssoc _ _ _ | .zeroAdd _ | .addNeg _ | .constAdd _ _
  | .constSmul _ _ | .smulSmul _ _ _ | .oneSmul _ | .zeroSmul _ | .addSmul _ _ _ | .smulAdd _ _ _
  | .constMulEqSmul _ _ | .mulComm _ _ _ | .mulAssoc _ _ _ _ _ _ _ | .smulMulLeft _ _ _ _
  | .leftDistrib _ _ _ _ _ _ => rfl
  | .symm p | .congrSmul _ p => by simp [substConst, size, size_substConst i c p]
  | .trans p q | .congrAdd p q | .congrDisjMul _ _ p q => by
      simp [substConst, size, size_substConst i c p, size_substConst i c q]

/-- Map coefficients of an equational derivation `SynMLEqProof` along `ψ : F →+* S`, preserving
exact proof `size`. -/
def mapRing {F S : Type} [CommRing F] [CommRing S] {n : Nat} (ψ : F →+* S) :
    {a b : SynMultilinearForm F n} → SynMLEqProof F a b →
    SynMLEqProof S (a.mapRing ψ) (b.mapRing ψ)
  | _, _, .refl a => .refl (a.mapRing ψ)
  | _, _, .symm p => .symm (p.mapRing ψ)
  | _, _, .trans p q => .trans (p.mapRing ψ) (q.mapRing ψ)
  | _, _, .congrSmul c p => .congrSmul (ψ c) (p.mapRing ψ)
  | _, _, .congrAdd p q => .congrAdd (p.mapRing ψ) (q.mapRing ψ)
  | _, _, .congrDisjMul hab hab' p q =>
      .congrDisjMul (by simpa using hab) (by simpa using hab') (p.mapRing ψ) (q.mapRing ψ)
  | _, _, .addComm a b => .addComm (a.mapRing ψ) (b.mapRing ψ)
  | _, _, .addAssoc a b c => .addAssoc (a.mapRing ψ) (b.mapRing ψ) (c.mapRing ψ)
  | _, _, .zeroAdd a => (SynMLEqProof.zeroAdd (a.mapRing ψ)).castEq
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs,
        SynMultilinearForm.zero, SynMultilinearForm.const, SynMultilinearForm.add]) rfl
  | _, _, .addNeg a => (SynMLEqProof.addNeg (a.mapRing ψ)).castEq
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.smul,
        SynMultilinearForm.add])
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.zero,
        SynMultilinearForm.const])
  | _, _, .constAdd c₁ c₂ => (SynMLEqProof.constAdd (ψ c₁) (ψ c₂)).castEq rfl
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.const, map_add])
  | _, _, .constSmul c₁ c₂ => (SynMLEqProof.constSmul (ψ c₁) (ψ c₂)).castEq rfl
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.const, map_mul])
  | _, _, .smulSmul c₁ c₂ a => (SynMLEqProof.smulSmul (ψ c₁) (ψ c₂) (a.mapRing ψ)).castEq rfl
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.smul, map_mul])
  | _, _, .oneSmul a => (SynMLEqProof.oneSmul (a.mapRing ψ)).castEq
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.smul]) rfl
  | _, _, .zeroSmul a => (SynMLEqProof.zeroSmul (a.mapRing ψ)).castEq
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.smul])
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.zero,
        SynMultilinearForm.const])
  | _, _, .addSmul c₁ c₂ a => (SynMLEqProof.addSmul (ψ c₁) (ψ c₂) (a.mapRing ψ)).castEq
      (by simp [SynMultilinearForm.mapRing, RawMLFormula.mapCoeffs, SynMultilinearForm.smul, map_add]) rfl
  | _, _, .smulAdd c a b => .smulAdd (ψ c) (a.mapRing ψ) (b.mapRing ψ)
  | _, _, .constMulEqSmul c a => .constMulEqSmul (ψ c) (a.mapRing ψ)
  | _, _, .mulComm a b h => .mulComm (a.mapRing ψ) (b.mapRing ψ) (by simpa using h)
  | _, _, .mulAssoc a b c hab hab_c hbc ha_bc =>
      .mulAssoc (a.mapRing ψ) (b.mapRing ψ) (c.mapRing ψ)
        (by simpa using hab) (by simpa using hab_c) (by simpa using hbc) (by simpa using ha_bc)
  | _, _, .smulMulLeft c a b h => .smulMulLeft (ψ c) (a.mapRing ψ) (b.mapRing ψ) (by simpa using h)
  | _, _, .leftDistrib a b c hab hac habc =>
      .leftDistrib (a.mapRing ψ) (b.mapRing ψ) (c.mapRing ψ)
        (by simpa using hab) (by simpa using hac) (by simpa using habc)

/-- `mapRing` on `SynMLEqProof` preserves `size` identically. -/
@[simp] theorem size_mapRing {F S : Type} [CommRing F] [CommRing S] {n : Nat} (ψ : F →+* S)
    {a b : SynMultilinearForm F n} :
    ∀ p : SynMLEqProof F a b, (p.mapRing ψ).size = p.size
  | .refl _ | .addComm _ _ | .addAssoc _ _ _ | .smulAdd _ _ _
  | .constMulEqSmul _ _ | .mulComm _ _ _ | .mulAssoc _ _ _ _ _ _ _ | .smulMulLeft _ _ _ _
  | .leftDistrib _ _ _ _ _ _ => rfl
  | .zeroAdd _ | .addNeg _ | .constAdd _ _ | .constSmul _ _ | .smulSmul _ _ _
  | .oneSmul _ | .zeroSmul _ | .addSmul _ _ _ => by
      dsimp only [mapRing]; erw [size_castEq]; rfl
  | .symm p | .congrSmul _ p => by simp [mapRing, size, size_mapRing ψ p]
  | .trans p q | .congrAdd p q | .congrDisjMul _ _ p q => by
      simp [mapRing, size, size_mapRing ψ p, size_mapRing ψ q]

/-- Right additive identity `a + 0 ≡ a` in `2` steps (`size = 3`). -/
def addZero {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    SynMLEqProof F (.add a .zero) a :=
  .trans (.addComm a .zero) (.zeroAdd a)

/-- Left multiplicative identity `1 * a ≡ a` (`size = 3`). -/
def oneMul {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    SynMLEqProof F (.disjMul .one a (by simp)) a :=
  .trans (.constMulEqSmul 1 a) (.oneSmul a)

/-- Right multiplicative identity `a * 1 ≡ a` (`size = 5`). -/
def mulOne {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    SynMLEqProof F (.disjMul a .one (by simp)) a :=
  .trans (.mulComm a .one (by simp)) (oneMul a)

/-- Left multiplicative annihilation `0 * a ≡ 0` (`size = 3`). -/
def zeroMul {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    SynMLEqProof F (.disjMul .zero a (by simp)) .zero :=
  .trans (.constMulEqSmul 0 a) (.zeroSmul a)

/-- Right multiplicative annihilation `a * 0 ≡ 0` (`size = 5`). -/
def mulZero {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    SynMLEqProof F (.disjMul a .zero (by simp)) .zero :=
  .trans (.mulComm a .zero (by simp)) (zeroMul a)

/-- Pull scalar multiplication out of the right factor `a * (c • b) ≡ c • (a * b)`. -/
def smulMulRight {F : Type} [CommRing F] {n : Nat} (c : F) (a b : SynMultilinearForm F n)
    (h : Disjoint a.vars b.vars) :
    SynMLEqProof F (.disjMul a (.smul c b) (by simpa using h)) (.smul c (.disjMul a b h)) :=
  .trans (.mulComm a (.smul c b) (by simpa using h))
    (.trans (.smulMulLeft c b a h.symm) (.congrSmul c (.mulComm b a h.symm)))

/-- Right distributivity `(a + b) * c ≡ a * c + b * c`. -/
def rightDistrib {F : Type} [CommRing F] {n : Nat} (a b c : SynMultilinearForm F n)
    (hac : Disjoint a.vars c.vars) (hbc : Disjoint b.vars c.vars)
    (habc : Disjoint (SynMultilinearForm.add a b).vars c.vars) :
    SynMLEqProof F (.disjMul (.add a b) c habc) (.add (.disjMul a c hac) (.disjMul b c hbc)) :=
  .trans (.mulComm (.add a b) c habc)
    (.trans (.leftDistrib c a b hac.symm hbc.symm habc.symm)
      (.congrAdd (.mulComm c a hac.symm) (.mulComm c b hbc.symm)))

/-- Complementary literal sum `(1 - X_v) + X_v ≡ 1`. -/
def complementLitSum {F : Type} [CommRing F] {n : Nat} (v : Fin n) :
    SynMLEqProof F (.add (.sub .one (.var v)) (.var v)) .one :=
  .trans (.addAssoc .one (.neg (.var v)) (.var v))
    (.trans (.congrAdd (.refl .one)
      (.trans (.addComm (.neg (.var v)) (.var v)) (.addNeg (.var v))))
      (addZero .one))

/-- Factor and cancel complementary literals `(1 - X_v) * D + X_v * D ≡ D` for `v ∉ D.vars`. -/
def factorComplementLit {F : Type} [CommRing F] {n : Nat} (v : Fin n)
    (D : SynMultilinearForm F n) (hv : v ∉ D.vars) :
    have hd1 : Disjoint (SynMultilinearForm.sub (.one : SynMultilinearForm F n) (.var v)).vars D.vars := by
      simp [Finset.disjoint_singleton_left, hv]
    have hd2 : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars D.vars := by
      simp [Finset.disjoint_singleton_left, hv]
    SynMLEqProof F (.add (.disjMul (.sub .one (.var v)) D hd1) (.disjMul (.var v) D hd2)) D := by
  intro hd1 hd2
  let L0 : SynMultilinearForm F n := .sub .one (.var v)
  let L1 : SynMultilinearForm F n := .var v
  have hsum_d : Disjoint (SynMultilinearForm.add L0 L1).vars D.vars := by
    simp [L0, L1, Finset.disjoint_singleton_left, hv]
  exact .trans (.symm (rightDistrib L0 L1 D hd1 hd2 hsum_d))
    (.trans (.congrDisjMul hsum_d (by simp) (complementLitSum v) (.refl D)) (oneMul D))

/-- Four-term middle swap `(a + b) + (c + d) ≡ (a + c) + (b + d)`. -/
def addFourSwap {F : Type} [CommRing F] {n : Nat}
    (a b c d : SynMultilinearForm F n) :
    SynMLEqProof F (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :=
  .trans (.addAssoc a b (.add c d))
    (.trans (.congrAdd (.refl a)
      (.trans (.symm (.addAssoc b c d))
        (.trans (.congrAdd (.addComm b c) (.refl d)) (.addAssoc c b d))))
      (.symm (.addAssoc a c (.add b d))))

/-- Target formula `(1 - X_i) * a|_{X_i = 0} + X_i * a|_{X_i = 1}` of multilinear Shannon expansion. -/
def shannonSplitTarget {F : Type} [CommRing F] {n : Nat} (i : Fin n)
    (a : SynMultilinearForm F n) : SynMultilinearForm F n :=
  .add (.disjMul (.sub .one (.var i)) (a.substConst i 0)
        (by simp [Finset.disjoint_singleton_left, a.notMem_vars_substConst i 0]))
       (.disjMul (.var i) (a.substConst i 1)
        (by simp [Finset.disjoint_singleton_left, a.notMem_vars_substConst i 1]))

private def shannonSplitProofAux {F : Type} [CommRing F] {n : Nat} (i : Fin n) :
    (raw : RawMLFormula F n) → (hml : raw.IsSyntacticMultilinear) →
    SynMLEqProof F ⟨⟨raw, hml⟩⟩ (shannonSplitTarget i ⟨⟨raw, hml⟩⟩)
  | .const c, _ =>
      .symm (factorComplementLit i (.const c) (by simp))
  | .var j, _ =>
      if hji : j = i then by
        subst hji
        have heq0 : (SynMultilinearForm.var j : SynMultilinearForm F n).substConst j 0 = .zero := by
          simp [SynMultilinearForm.substConst, SynMultilinearForm.var, RawMLFormula.substConst,
            SynMultilinearForm.zero, SynMultilinearForm.const]
        have heq1 : (SynMultilinearForm.var j : SynMultilinearForm F n).substConst j 1 = .one := by
          simp [SynMultilinearForm.substConst, SynMultilinearForm.var, RawMLFormula.substConst,
            SynMultilinearForm.one, SynMultilinearForm.const]
        exact .symm (.trans
          (.congrAdd
            (.trans (.congrDisjMul _ (by simp) (.refl _) ((SynMLEqProof.refl _).castEq rfl heq0))
              (mulZero (.sub .one (.var j))))
            (.trans (.congrDisjMul _ (by simp) (.refl _) ((SynMLEqProof.refl _).castEq rfl heq1))
              (mulOne (.var j))))
          (.zeroAdd (.var j)))
      else by
        have heq0 : (SynMultilinearForm.var j : SynMultilinearForm F n).substConst i 0 = .var j := by
          simp [SynMultilinearForm.substConst, SynMultilinearForm.var, RawMLFormula.substConst, hji]
        have heq1 : (SynMultilinearForm.var j : SynMultilinearForm F n).substConst i 1 = .var j := by
          simp [SynMultilinearForm.substConst, SynMultilinearForm.var, RawMLFormula.substConst, hji]
        have hvj : i ∉ (SynMultilinearForm.var j : SynMultilinearForm F n).vars := by
          simp [Ne.symm hji]
        exact .symm (.trans
          (.congrAdd
            (.congrDisjMul _ (by simp [Finset.disjoint_singleton_left, Ne.symm hji])
              (.refl _) ((SynMLEqProof.refl _).castEq rfl heq0))
            (.congrDisjMul _ (by simp [Finset.disjoint_singleton_left, Ne.symm hji])
              (.refl _) ((SynMLEqProof.refl _).castEq rfl heq1)))
          (factorComplementLit i (.var j) hvj))
  | .smul c u, hml =>
      let U : SynMultilinearForm F n := ⟨⟨u, hml⟩⟩
      let L0 : SynMultilinearForm F n := .sub .one (.var i); let L1 : SynMultilinearForm F n := .var i
      have hu0 : Disjoint L0.vars (U.substConst i 0).vars := by
        simp [L0, Finset.disjoint_singleton_left, U.notMem_vars_substConst i 0]
      have hu1 : Disjoint L1.vars (U.substConst i 1).vars := by
        simp [L1, Finset.disjoint_singleton_left, U.notMem_vars_substConst i 1]
      .trans (.congrSmul c (shannonSplitProofAux i u hml))
        (.trans (.smulAdd c (.disjMul L0 (U.substConst i 0) hu0) (.disjMul L1 (U.substConst i 1) hu1))
          (.congrAdd (.symm (smulMulRight c L0 (U.substConst i 0) hu0))
            (.symm (smulMulRight c L1 (U.substConst i 1) hu1))))
  | .add u v, hml =>
      let U : SynMultilinearForm F n := ⟨⟨u, hml.1⟩⟩; let V : SynMultilinearForm F n := ⟨⟨v, hml.2⟩⟩
      let L0 : SynMultilinearForm F n := .sub .one (.var i); let L1 : SynMultilinearForm F n := .var i
      have hu0 : Disjoint L0.vars (U.substConst i 0).vars := by
        simp [L0, Finset.disjoint_singleton_left, U.notMem_vars_substConst i 0]
      have hu1 : Disjoint L1.vars (U.substConst i 1).vars := by
        simp [L1, Finset.disjoint_singleton_left, U.notMem_vars_substConst i 1]
      have hv0 : Disjoint L0.vars (V.substConst i 0).vars := by
        simp [L0, Finset.disjoint_singleton_left, V.notMem_vars_substConst i 0]
      have hv1 : Disjoint L1.vars (V.substConst i 1).vars := by
        simp [L1, Finset.disjoint_singleton_left, V.notMem_vars_substConst i 1]
      .trans (.congrAdd (shannonSplitProofAux i u hml.1) (shannonSplitProofAux i v hml.2))
        (.trans (addFourSwap
            (.disjMul L0 (U.substConst i 0) hu0) (.disjMul L1 (U.substConst i 1) hu1)
            (.disjMul L0 (V.substConst i 0) hv0) (.disjMul L1 (V.substConst i 1) hv1))
          (.congrAdd (.symm (.leftDistrib L0 (U.substConst i 0) (V.substConst i 0) hu0 hv0 _))
            (.symm (.leftDistrib L1 (U.substConst i 1) (V.substConst i 1) hu1 hv1 _))))
  | .mul u v, hml =>
      let hu := hml.1; let hv := hml.2.1; let hdisj := hml.2.2
      let U : SynMultilinearForm F n := ⟨⟨u, hu⟩⟩; let V : SynMultilinearForm F n := ⟨⟨v, hv⟩⟩
      let L0 : SynMultilinearForm F n := .sub .one (.var i); let L1 : SynMultilinearForm F n := .var i
      if hiu : i ∈ u.vars then by
        have hiv : i ∉ v.vars := Finset.disjoint_left.mp hdisj hiu
        have hv_eq0 : V.substConst i 0 = V := V.substConst_eq_self_of_notMem 0 hiv
        have hv_eq1 : V.substConst i 1 = V := V.substConst_eq_self_of_notMem 1 hiv
        have hu0 : Disjoint L0.vars (U.substConst i 0).vars := by
          simp [L0, Finset.disjoint_singleton_left, U.notMem_vars_substConst i 0]
        have hu1 : Disjoint L1.vars (U.substConst i 1).vars := by
          simp [L1, Finset.disjoint_singleton_left, U.notMem_vars_substConst i 1]
        have hV_vars : V.vars = v.vars := rfl
        have hL0_V : Disjoint L0.vars V.vars := by simp [L0, hV_vars, Finset.disjoint_singleton_left, hiv]
        have hL1_V : Disjoint L1.vars V.vars := by simp [L1, hV_vars, Finset.disjoint_singleton_left, hiv]
        have hU0_V : Disjoint (U.substConst i 0).vars V.vars :=
          hdisj.mono (le_trans (U.vars_substConst_subset i 0) (Finset.erase_subset i _)) le_rfl
        have hU1_V : Disjoint (U.substConst i 1).vars V.vars :=
          hdisj.mono (le_trans (U.vars_substConst_subset i 1) (Finset.erase_subset i _)) le_rfl
        have hd_lhs0 : Disjoint (SynMultilinearForm.disjMul L0 (U.substConst i 0) hu0).vars V.vars :=
          Finset.disjoint_union_left.mpr ⟨hL0_V, hU0_V⟩
        have hd_lhs1 : Disjoint (SynMultilinearForm.disjMul L1 (U.substConst i 1) hu1).vars V.vars :=
          Finset.disjoint_union_left.mpr ⟨hL1_V, hU1_V⟩
        have hd_sum : Disjoint (SynMultilinearForm.add (.disjMul L0 (U.substConst i 0) hu0)
            (.disjMul L1 (U.substConst i 1) hu1)).vars V.vars :=
          Finset.disjoint_union_left.mpr ⟨hd_lhs0, hd_lhs1⟩
        have hd_rhs0 : Disjoint L0.vars (SynMultilinearForm.disjMul (U.substConst i 0) V hU0_V).vars :=
          Finset.disjoint_union_right.mpr ⟨hu0, hL0_V⟩
        have hd_rhs1 : Disjoint L1.vars (SynMultilinearForm.disjMul (U.substConst i 1) V hU1_V).vars :=
          Finset.disjoint_union_right.mpr ⟨hu1, hL1_V⟩
        exact .trans (.congrDisjMul (a := U) (b := V) hdisj hd_sum (shannonSplitProofAux i u hu) (.refl V))
          (.trans (rightDistrib _ _ V hd_lhs0 hd_lhs1 hd_sum) (.congrAdd
            (.trans (.mulAssoc L0 (U.substConst i 0) V hu0 hd_lhs0 hU0_V hd_rhs0)
              (.congrDisjMul hd_rhs0 _ (.refl L0) (.congrDisjMul hU0_V (by simpa [hv_eq0] using hU0_V)
                (.refl _) ((SynMLEqProof.refl V).castEq rfl hv_eq0.symm))))
            (.trans (.mulAssoc L1 (U.substConst i 1) V hu1 hd_lhs1 hU1_V hd_rhs1)
              (.congrDisjMul hd_rhs1 _ (.refl L1) (.congrDisjMul hU1_V (by simpa [hv_eq1] using hU1_V)
                (.refl _) ((SynMLEqProof.refl V).castEq rfl hv_eq1.symm))))))
      else by
        have hu_eq0 : U.substConst i 0 = U := U.substConst_eq_self_of_notMem 0 hiu
        have hu_eq1 : U.substConst i 1 = U := U.substConst_eq_self_of_notMem 1 hiu
        have hv0 : Disjoint L0.vars (V.substConst i 0).vars := by
          simp [L0, Finset.disjoint_singleton_left, V.notMem_vars_substConst i 0]
        have hv1 : Disjoint L1.vars (V.substConst i 1).vars := by
          simp [L1, Finset.disjoint_singleton_left, V.notMem_vars_substConst i 1]
        have hU_vars : U.vars = u.vars := rfl
        have hU_L0 : Disjoint U.vars L0.vars := by simp [L0, hU_vars, Finset.disjoint_singleton_right, hiu]
        have hU_L1 : Disjoint U.vars L1.vars := by simp [L1, hU_vars, Finset.disjoint_singleton_right, hiu]
        have hU_V0 : Disjoint U.vars (V.substConst i 0).vars :=
          hdisj.mono le_rfl (le_trans (V.vars_substConst_subset i 0) (Finset.erase_subset i _))
        have hU_V1 : Disjoint U.vars (V.substConst i 1).vars :=
          hdisj.mono le_rfl (le_trans (V.vars_substConst_subset i 1) (Finset.erase_subset i _))
        have hd_rhs0 : Disjoint U.vars (SynMultilinearForm.disjMul L0 (V.substConst i 0) hv0).vars :=
          Finset.disjoint_union_right.mpr ⟨hU_L0, hU_V0⟩
        have hd_rhs1 : Disjoint U.vars (SynMultilinearForm.disjMul L1 (V.substConst i 1) hv1).vars :=
          Finset.disjoint_union_right.mpr ⟨hU_L1, hU_V1⟩
        have hd_sum : Disjoint U.vars (SynMultilinearForm.add (.disjMul L0 (V.substConst i 0) hv0)
            (.disjMul L1 (V.substConst i 1) hv1)).vars :=
          Finset.disjoint_union_right.mpr ⟨hd_rhs0, hd_rhs1⟩
        have hm0 : SynMLEqProof F (.disjMul U (.disjMul L0 (V.substConst i 0) hv0) hd_rhs0)
            (.disjMul L0 (.disjMul U (V.substConst i 0) hU_V0)
              (Finset.disjoint_union_right.mpr ⟨hU_L0.symm, hv0⟩)) :=
          .trans (.symm (.mulAssoc U L0 (V.substConst i 0) hU_L0
              (Finset.disjoint_union_left.mpr ⟨hU_V0, hv0⟩) hv0 hd_rhs0))
            (.trans (.congrDisjMul (Finset.disjoint_union_left.mpr ⟨hU_V0, hv0⟩)
                (Finset.disjoint_union_left.mpr ⟨hv0, hU_V0⟩) (.mulComm U L0 hU_L0) (.refl _))
              (.mulAssoc L0 U (V.substConst i 0) hU_L0.symm
                (Finset.disjoint_union_left.mpr ⟨hv0, hU_V0⟩) hU_V0
                (Finset.disjoint_union_right.mpr ⟨hU_L0.symm, hv0⟩)))
        have hm1 : SynMLEqProof F (.disjMul U (.disjMul L1 (V.substConst i 1) hv1) hd_rhs1)
            (.disjMul L1 (.disjMul U (V.substConst i 1) hU_V1)
              (Finset.disjoint_union_right.mpr ⟨hU_L1.symm, hv1⟩)) :=
          .trans (.symm (.mulAssoc U L1 (V.substConst i 1) hU_L1
              (Finset.disjoint_union_left.mpr ⟨hU_V1, hv1⟩) hv1 hd_rhs1))
            (.trans (.congrDisjMul (Finset.disjoint_union_left.mpr ⟨hU_V1, hv1⟩)
                (Finset.disjoint_union_left.mpr ⟨hv1, hU_V1⟩) (.mulComm U L1 hU_L1) (.refl _))
              (.mulAssoc L1 U (V.substConst i 1) hU_L1.symm
                (Finset.disjoint_union_left.mpr ⟨hv1, hU_V1⟩) hU_V1
                (Finset.disjoint_union_right.mpr ⟨hU_L1.symm, hv1⟩)))
        exact .trans (.congrDisjMul (a := U) (b := V) hdisj hd_sum (.refl U) (shannonSplitProofAux i v hv))
          (.trans (.leftDistrib U _ _ hd_rhs0 hd_rhs1 hd_sum) (.congrAdd
            (.trans hm0 (.congrDisjMul _ _ (.refl L0) (.congrDisjMul hU_V0 (by simpa [hu_eq0] using hU_V0)
              ((SynMLEqProof.refl U).castEq rfl hu_eq0.symm) (.refl _))))
            (.trans hm1 (.congrDisjMul _ _ (.refl L1) (.congrDisjMul hU_V1 (by simpa [hu_eq1] using hU_V1)
              ((SynMLEqProof.refl U).castEq rfl hu_eq1.symm) (.refl _))))))

/-- Constructive `O(|a|)` equational proof of the multilinear Shannon decomposition
`a ≡ (1 - X_i) * (a.substConst i 0) + X_i * (a.substConst i 1)`. -/
def shannonSplitProof {F : Type} [CommRing F] {n : Nat} (i : Fin n) (a : SynMultilinearForm F n) :
    SynMLEqProof F a (shannonSplitTarget i a) :=
  shannonSplitProofAux i a.form.raw a.form.multilinear

/-- Linear size bound `(shannonSplitProof i a).size ≤ 48 * a.size` on constructive Shannon splitting. -/
theorem shannonSplitProof_size_le {F : Type} [CommRing F] {n : Nat}
    (i : Fin n) (a : SynMultilinearForm F n) : (shannonSplitProof i a).size ≤ 48 * a.size := by
  rcases a with ⟨⟨raw, hml⟩⟩; dsimp only [shannonSplitProof]
  induction raw with
  | const c =>
      dsimp only [shannonSplitProofAux, factorComplementLit, rightDistrib, complementLitSum,
        addZero, oneMul, size, SynMultilinearForm.size, MultilinearFormula.size, RawMLFormula.size]
      omega
  | var j =>
      dsimp only [shannonSplitProofAux]; split_ifs with hji
      · subst hji
        simp only [mulZero, zeroMul, mulOne, oneMul, size, SynMultilinearForm.size,
          MultilinearFormula.size, RawMLFormula.size]
        repeat erw [size_castEq]
        dsimp only [size]; omega
      · simp only [factorComplementLit, rightDistrib, complementLitSum, addZero, oneMul,
          size, SynMultilinearForm.size, MultilinearFormula.size, RawMLFormula.size]
        repeat erw [size_castEq]
        dsimp only [size]; omega
  | smul c u ih =>
      have ih' := ih hml
      have heq : ∀ p : u.IsSyntacticMultilinear,
          (shannonSplitProofAux i u p).size = (shannonSplitProofAux i u hml).size := fun _ => rfl
      dsimp only [shannonSplitProofAux]
      simp only [smulMulRight, size, heq, SynMultilinearForm.size,
        MultilinearFormula.size, RawMLFormula.size] at ih' ⊢
      omega
  | add u v ihu ihv =>
      have ihu' := ihu hml.1; have ihv' := ihv hml.2
      have hequ : ∀ p : u.IsSyntacticMultilinear,
          (shannonSplitProofAux i u p).size = (shannonSplitProofAux i u hml.1).size := fun _ => rfl
      have heqv : ∀ p : v.IsSyntacticMultilinear,
          (shannonSplitProofAux i v p).size = (shannonSplitProofAux i v hml.2).size := fun _ => rfl
      dsimp only [shannonSplitProofAux]
      simp only [addFourSwap, size, hequ, heqv, SynMultilinearForm.size,
        MultilinearFormula.size, RawMLFormula.size] at ihu' ihv' ⊢
      omega
  | mul u v ihu ihv =>
      have hequ : ∀ p : u.IsSyntacticMultilinear,
          (shannonSplitProofAux i u p).size = (shannonSplitProofAux i u hml.1).size := fun _ => rfl
      have heqv : ∀ p : v.IsSyntacticMultilinear,
          (shannonSplitProofAux i v p).size = (shannonSplitProofAux i v hml.2.1).size := fun _ => rfl
      dsimp only [shannonSplitProofAux]; split_ifs with hiu
      · have ihu' := ihu hml.1
        simp only [rightDistrib, size, size_castEq, SynMultilinearForm.size,
          MultilinearFormula.size, RawMLFormula.size] at ihu' ⊢
        erw [hequ]; have hv_pos := v.size_pos; omega
      · have ihv' := ihv hml.2.1
        simp only [size, size_castEq, SynMultilinearForm.size,
          MultilinearFormula.size, RawMLFormula.size] at ihv' ⊢
        erw [heqv]; have hu_pos := u.size_pos; omega

end SynMLEqProof

/-! ## Section 3: Syntactic Multilinear Calculus (`fMCStep`, `fMCProof`, Soundness, & `fmcCNFSystem`) -/

/-- A single inference step in the Syntactic Multilinear Calculus (`fMC_F`), parameterized by the
list `prev` of previously derived syntactic multilinear formula lines. -/
inductive fMCStep (F : Type) [CommRing F] {n : Nat}
    (axioms : List (SynMultilinearForm F n)) (prev : List (SynMultilinearForm F n)) : Type where
  | zeroLine : fMCStep F axioms prev
  | axiomLine (j : Fin axioms.length) : fMCStep F axioms prev
  | linComb (a : F) (i : Fin prev.length) (b : F) (j : Fin prev.length) : fMCStep F axioms prev
  | disjMulLine (i : Fin prev.length) (g : SynMultilinearForm F n)
      (hdisj : Disjoint (prev[i.val]'i.isLt).vars g.vars) : fMCStep F axioms prev
  | mulVarMLLine (v : Fin n) (i : Fin prev.length) : fMCStep F axioms prev
  | eqRewrite (i : Fin prev.length) (target : SynMultilinearForm F n)
      (eqv : SynMLEqProof F (prev[i.val]'i.isLt) target) : fMCStep F axioms prev

namespace fMCStep

/-- Formula derived on the new line produced by `s : fMCStep F axioms prev`. -/
def formula {F : Type} [CommRing F] {n : Nat}
    {axioms prev : List (SynMultilinearForm F n)} : fMCStep F axioms prev → SynMultilinearForm F n
  | .zeroLine => .zero
  | .axiomLine j => axioms[j.val]'j.isLt
  | .linComb a i b j => .add (.smul a (prev[i.val]'i.isLt)) (.smul b (prev[j.val]'j.isLt))
  | .disjMulLine i g hdisj => .disjMul (prev[i.val]'i.isLt) g hdisj
  | .mulVarMLLine v i => .mulVarML v (prev[i.val]'i.isLt)
  | .eqRewrite _ target _ => target

/-- Syntactic size cost of a single `fMCStep`: counts the derived formula's syntactic size plus any
equational rewrite certificate size. -/
def stepSize {F : Type} [CommRing F] {n : Nat}
    {axioms prev : List (SynMultilinearForm F n)} (s : fMCStep F axioms prev) : Nat :=
  match s with
  | .eqRewrite _ target eqv => target.size + eqv.size
  | other => other.formula.size + 1

/-- Choice-free single-step soundness: if `x` is Boolean (`x v ^ 2 - x v = 0`) and annihilates all
`axioms` and `prev` lines, then `s.formula.eval x = 0`. -/
theorem step_sound {F : Type} [CommRing F] {n : Nat}
    {axioms prev : List (SynMultilinearForm F n)} (s : fMCStep F axioms prev)
    (x : Fin n → F) (hbool : ∀ v : Fin n, x v ^ 2 - x v = 0)
    (hax : ∀ f ∈ axioms, f.eval x = 0)
    (hprev : ∀ f ∈ prev, f.eval x = 0) :
    s.formula.eval x = 0 := by
  cases s with
  | zeroLine => exact map_zero (RingHom.id F)
  | axiomLine j => exact hax _ (List.getElem_mem j.isLt)
  | linComb a i b j =>
      rw [SynMultilinearForm.eval_eq_evalRing]
      dsimp only [formula, SynMultilinearForm.evalRing_add, SynMultilinearForm.evalRing_smul,
        RingHom.id_apply]
      rw [← SynMultilinearForm.eval_eq_evalRing, ← SynMultilinearForm.eval_eq_evalRing,
        hprev _ (List.getElem_mem i.isLt), hprev _ (List.getElem_mem j.isLt)]
      ring
  | disjMulLine i g hdisj =>
      rw [SynMultilinearForm.eval_eq_evalRing]
      dsimp only [formula, SynMultilinearForm.evalRing_disjMul]
      rw [← SynMultilinearForm.eval_eq_evalRing, hprev _ (List.getElem_mem i.isLt), zero_mul]
  | mulVarMLLine v i =>
      dsimp only [formula]
      rw [SynMultilinearForm.eval_mulVarML_of_bool v _ x (hbool v),
        hprev _ (List.getElem_mem i.isLt), mul_zero]
  | eqRewrite i target eqv =>
      dsimp only [formula]
      rw [← eqv.eval_eq x]
      exact hprev _ (List.getElem_mem i.isLt)

end fMCStep

/-- Dependent derivation trace of `fMCStep`s starting from an initial line context `prev`. -/
inductive fMCDerivation (F : Type) [CommRing F] {n : Nat}
    (axioms : List (SynMultilinearForm F n)) :
    List (SynMultilinearForm F n) → List (SynMultilinearForm F n) → Type where
  | nil (prev : List (SynMultilinearForm F n)) : fMCDerivation F axioms prev prev
  | snoc {init mid : List (SynMultilinearForm F n)}
      (d : fMCDerivation F axioms init mid)
      (step : fMCStep F axioms mid) :
      fMCDerivation F axioms init (mid ++ [step.formula])

namespace fMCDerivation

/-- Total syntactic size of an `fMCDerivation` trace. -/
def traceSize {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)} :
    {init out : List (SynMultilinearForm F n)} → fMCDerivation F axioms init out → Nat
  | _, _, .nil _ => 0
  | _, _, .snoc d s => d.traceSize + s.stepSize

/-- Concatenation of two sequential `fMCDerivation` traces. -/
def append {F : Type} [CommRing F] {n : Nat} {axioms a b c : List (SynMultilinearForm F n)}
    (d₁ : fMCDerivation F axioms a b) : fMCDerivation F axioms b c → fMCDerivation F axioms a c
  | .nil _ => d₁
  | .snoc d₂ s => .snoc (d₁.append d₂) s

/-- `traceSize` is additive under `append`. -/
@[simp] theorem traceSize_append {F : Type} [CommRing F] {n : Nat}
    {axioms a b c : List (SynMultilinearForm F n)} (d₁ : fMCDerivation F axioms a b) :
    ∀ d₂ : fMCDerivation F axioms b c, (d₁.append d₂).traceSize = d₁.traceSize + d₂.traceSize
  | .nil _ => by simp [append, traceSize]
  | .snoc d₂ s => by simp [append, traceSize, traceSize_append d₁ d₂, Nat.add_assoc]

/-- Choice-free soundness of an `fMCDerivation` trace: every formula in `out` evaluates to `0`. -/
theorem sound {F : Type} [CommRing F] {n : Nat} {axioms init out : List (SynMultilinearForm F n)}
    (d : fMCDerivation F axioms init out) (x : Fin n → F) (hbool : ∀ v : Fin n, x v ^ 2 - x v = 0)
    (hax : ∀ f ∈ axioms, f.eval x = 0) (hinit : ∀ f ∈ init, f.eval x = 0) : ∀ f ∈ out, f.eval x = 0 := by
  induction d with
  | nil => exact hinit
  | snoc d step ih =>
      intro f hf; rcases List.mem_append.mp hf with hmid | hlast
      · exact ih f hmid
      · rw [List.mem_singleton] at hlast; subst hlast; exact step.step_sound x hbool hax ih

end fMCDerivation

/-- **Syntactic Multilinear Calculus Refutation (`fMCProof F axioms`):**
An extension-free derivation starting from `[]` and ending with `SynMultilinearForm.one` (`1 = 0`). -/
structure fMCProof (F : Type) [CommRing F] {n : Nat} (axioms : List (SynMultilinearForm F n)) where
  -- Accumulated list of derived syntactic multilinear formulas prior to the final `1` line.
  prefixLines : List (SynMultilinearForm F n)
  -- Valid `fMC_F` derivation trace producing `prefixLines ++ [SynMultilinearForm.one]`.
  derivation : fMCDerivation F axioms [] (prefixLines ++ [SynMultilinearForm.one])

/-- Alias `MultilinearPCProof` for `fMCProof` matching the multilinear Polynomial Calculus literature. -/
abbrev MultilinearPCProof (F : Type) [CommRing F] {n : Nat}
    (axioms : List (SynMultilinearForm F n)) : Type := fMCProof F axioms

/-- Total syntactic size of an `fMCProof`: `derivation.traceSize + 1`. -/
def fMCProof.size {F : Type} [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F n)} (π : fMCProof F axioms) : Nat := π.derivation.traceSize + 1

/-- Every `fMCProof` has strictly positive `size`. -/
theorem fMCProof.one_le_size {F : Type} [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F n)} (π : fMCProof F axioms) : 1 ≤ π.size :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- **Choice-Free Soundness of the Syntactic Multilinear Calculus (`fMCProof_sound`):**
Over every nontrivial commutative ring `F`, no Boolean point `x : Fin n → F` (`∀ v, x v ^ 2 - x v = 0`)
can simultaneously annihilate all input `axioms` when an `fMCProof F axioms` exists. -/
theorem fMCProof_sound {F : Type} [CommRing F] [Nontrivial F] {n : Nat}
    {axioms : List (SynMultilinearForm F n)} (π : fMCProof F axioms) (x : Fin n → F)
    (hbool : ∀ v : Fin n, x v ^ 2 - x v = 0) (hax : ∀ f ∈ axioms, f.eval x = 0) : False := by
  have hall := π.derivation.sound x hbool hax (fun _ h => nomatch h)
  have h1 := hall SynMultilinearForm.one (List.mem_append_right _ (List.mem_singleton_self _))
  have hone : (SynMultilinearForm.one : SynMultilinearForm F n).eval x = 1 := rfl
  rw [hone] at h1; exact one_ne_zero h1

/-! ### Part 3A: CNF Arithmetization into `SynMultilinearForm` and `fmcCNFSystem` -/

/-- Syntactic multilinear formula encoding the falsity indicator of literal `l : Lit n`:
`1 - X_v` for positive `⟨v, true⟩`, and `X_v` for negative `⟨v, false⟩`. -/
def litMLForm (F : Type) [CommRing F] {n : Nat} (l : Lit n) : SynMultilinearForm F n :=
  if l.sign then .sub .one (.var l.var) else .var l.var

/-- `litMLForm` has syntactic variable set `{l.var}` and size `≤ 4`. -/
theorem litMLForm_vars_and_size (F : Type) [CommRing F] {n : Nat} (l : Lit n) :
    (litMLForm F l).vars ⊆ {l.var} ∧ (litMLForm F l).size ≤ 4 := by
  dsimp only [litMLForm]; split_ifs
  · refine ⟨fun u hu => by simp at hu; exact Finset.mem_singleton.mpr hu, by simp⟩
  · exact ⟨Finset.Subset.refl _, by simp⟩

/-- Evaluating `litMLForm F l` on `boolAssignToRing F a` yields `0` iff `l.eval a = true`, else `1`. -/
theorem litMLForm_eval_bool (F : Type) [CommRing F] {n : Nat} (l : Lit n) (a : Fin n → Bool) :
    (litMLForm F l).eval (boolAssignToRing F a) = if l.eval a then 0 else 1 := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases ha : a v <;>
    simp [litMLForm, Lit.eval, boolAssignToRing, SynMultilinearForm.eval_eq_evalRing, ha]

/-- Formal `MvPolynomial` of `litMLForm F l` agrees identically with `AlgebraicProofCore.litPoly F l`. -/
theorem litMLForm_toMvPoly (F : Type) [CommRing F] {n : Nat} (l : Lit n) :
    (litMLForm F l).toMvPoly = litPoly F l := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litMLForm, litPoly, SynMultilinearForm.toMvPoly_eq_evalRing, sub_eq_add_neg]

/-- Deduplicate a clause by keeping the first literal occurrence of each variable `l.var`. -/
def dedupClauseVars {n : Nat} : Clause n → Clause n
  | [] => []
  | l :: ls => l :: (dedupClauseVars ls).filter (fun x => decide (x.var ≠ l.var))

/-- Check whether clause `c` contains complementary literals `⟨v, true⟩` and `⟨v, false⟩`. -/
def isTautClause {n : Nat} (c : Clause n) : Bool :=
  c.any fun l => c.any fun l' => decide (l.var = l'.var ∧ l.sign ≠ l'.sign)

/-- Every literal in `dedupClauseVars c` belongs to `c`. -/
theorem mem_of_mem_dedupClauseVars {n : Nat} : ∀ {c : Clause n} {l : Lit n}, l ∈ dedupClauseVars c → l ∈ c
  | [], _, h => nomatch h
  | x :: xs, l, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_of_mem_dedupClauseVars (List.mem_of_mem_filter htl))

/-- Variables in `dedupClauseVars c` are pairwise distinct (`Nodup`). -/
theorem nodup_vars_dedupClauseVars {n : Nat} : ∀ c : Clause n, ((dedupClauseVars c).map Lit.var).Nodup
  | [] => List.nodup_nil
  | l :: ls => by
      dsimp only [dedupClauseVars, List.map_cons]; refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hmem; obtain ⟨x, hx, hvar⟩ := List.mem_map.mp hmem
        exact (of_decide_eq_true (List.mem_filter.mp hx).2) hvar
      · change List.Nodup
          (List.map Lit.var (List.filter ((fun v => decide (v ≠ l.var)) ∘ Lit.var) (dedupClauseVars ls)))
        rw [← List.filter_map]; exact (nodup_vars_dedupClauseVars ls).filter _

/-- Length of `dedupClauseVars c` is at most `c.length`. -/
theorem length_dedupClauseVars_le {n : Nat} : ∀ c : Clause n, (dedupClauseVars c).length ≤ c.length
  | [] => le_rfl
  | l :: ls => by
      dsimp only [dedupClauseVars, List.length_cons]
      exact Nat.succ_le_succ (le_trans (List.length_filter_le _ _) (length_dedupClauseVars_le ls))

/-- When `c` has pairwise distinct literal variables, `dedupClauseVars c = c`. -/
theorem dedupClauseVars_eq_self_of_nodup {n : Nat} : ∀ {c : Clause n}, (c.map Lit.var).Nodup → dedupClauseVars c = c
  | [], _ => rfl
  | l :: ls, hnd => by
      obtain ⟨hnin, hls⟩ := List.nodup_cons.mp hnd; dsimp only [dedupClauseVars]
      rw [dedupClauseVars_eq_self_of_nodup hls, List.filter_eq_self.mpr]
      exact fun x hx => decide_eq_true fun heq => hnin (heq ▸ List.mem_map_of_mem hx)

private def prodLitMLFormsAux (F : Type) [CommRing F] {n : Nat} :
    (ls : List (Lit n)) → ((ls.map Lit.var).Nodup) →
      { f : SynMultilinearForm F n // f.vars ⊆ (ls.map Lit.var).toFinset ∧ f.size ≤ 5 * ls.length + 1 }
  | [], _ => ⟨.one, by simp⟩
  | l :: ls, hnd =>
      let recRes := prodLitMLFormsAux F ls (List.nodup_cons.mp hnd).2
      have hnin : l.var ∉ ls.map Lit.var := (List.nodup_cons.mp hnd).1
      have hdisj : Disjoint (litMLForm F l).vars recRes.1.vars := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have hu_eq := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 hu1); subst hu_eq
        exact hnin (List.mem_toFinset.mp (recRes.2.1 hu2))
      ⟨.disjMul (litMLForm F l) recRes.1 hdisj, by
        refine ⟨fun u hu => ?_, ?_⟩
        · rw [SynMultilinearForm.vars_disjMul] at hu; rcases Finset.mem_union.mp hu with h1 | h2
          · have hu_eq := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 h1); subst hu_eq; simp
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (recRes.2.1 h2)))
        · rw [SynMultilinearForm.size_disjMul, List.length_cons]
          have hl_sz := (litMLForm_vars_and_size F l).2; have hr_sz := recRes.2.2; omega⟩

/-- Product of `litMLForm F l` over a literal list `ls` with pairwise distinct variables. -/
def prodLitMLForms (F : Type) [CommRing F] {n : Nat}
    (ls : List (Lit n)) (hnd : (ls.map Lit.var).Nodup) : SynMultilinearForm F n :=
  (prodLitMLFormsAux F ls hnd).1

/-- Variable support and linear size bound for `prodLitMLForms`. -/
theorem prodLitMLForms_vars_and_size (F : Type) [CommRing F] {n : Nat}
    (ls : List (Lit n)) (hnd : (ls.map Lit.var).Nodup) :
    (prodLitMLForms F ls hnd).vars ⊆ (ls.map Lit.var).toFinset ∧
    (prodLitMLForms F ls hnd).size ≤ 5 * ls.length + 1 :=
  (prodLitMLFormsAux F ls hnd).2

/-- Syntactic multilinear formula encoding any clause `c : Clause n`: `0` if `c` is tautological,
and `prodLitMLForms` over `dedupClauseVars c` otherwise. -/
def clauseMLForm (F : Type) [CommRing F] {n : Nat} (c : Clause n) : SynMultilinearForm F n :=
  if isTautClause c then .zero
  else prodLitMLForms F (dedupClauseVars c) (nodup_vars_dedupClauseVars c)

/-- Size of `clauseMLForm F c` is at most `5 * c.length + 1`. -/
theorem clauseMLForm_size_le (F : Type) [CommRing F] {n : Nat} (c : Clause n) :
    (clauseMLForm F c).size ≤ 5 * c.length + 1 := by
  dsimp only [clauseMLForm]
  split_ifs
  · simp
  · have h := (prodLitMLForms_vars_and_size F (dedupClauseVars c) (nodup_vars_dedupClauseVars c)).2
    have hlen := length_dedupClauseVars_le c
    omega

/-- When `c` has pairwise distinct literal variables, `isTautClause c = false` and
`(clauseMLForm F c).toMvPoly = clausePoly F c`. -/
theorem clauseMLForm_toMvPoly_of_nodup (F : Type) [CommRing F] {n : Nat} {c : Clause n}
    (hnd : (c.map Lit.var).Nodup) :
    isTautClause c = false ∧ (clauseMLForm F c).toMvPoly = clausePoly F c := by
  have hnt : isTautClause c = false := by
    cases ht : isTautClause c with
    | false => rfl
    | true =>
        exfalso
        dsimp only [isTautClause] at ht
        obtain ⟨l, hl, ht'⟩ := List.any_eq_true.mp ht
        obtain ⟨l', hl', hpair⟩ := List.any_eq_true.mp ht'
        obtain ⟨hvar, hsign⟩ := of_decide_eq_true hpair
        have hinj : ∀ {x y : Lit n}, x ∈ c → y ∈ c → x.var = y.var → x = y := by
          clear * - hnd
          induction c with
          | nil => intro _ _ h; nomatch h
          | cons a as ih =>
              obtain ⟨hnin, has⟩ := List.nodup_cons.mp hnd
              intro x y hx hy hv
              rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
              · rfl
              · exact False.elim (hnin (hv ▸ List.mem_map_of_mem hy'))
              · exact False.elim (hnin (hv.symm ▸ List.mem_map_of_mem hx'))
              · exact ih has hx' hy' hv
        have heq := hinj hl hl' hvar
        subst heq
        exact hsign rfl
  refine ⟨hnt, ?_⟩
  have hprod : ∀ (ls : List (Lit n)) (hls : (ls.map Lit.var).Nodup),
      (prodLitMLForms F ls hls).toMvPoly = clausePoly F ls := by
    intro ls
    induction ls with
    | nil =>
        intro _
        dsimp only [prodLitMLForms, prodLitMLFormsAux]
        simp [clausePoly, SynMultilinearForm.toMvPoly_eq_evalRing]
    | cons x xs ih =>
        intro hxs
        dsimp only [prodLitMLForms, prodLitMLFormsAux, clausePoly, List.map_cons, List.prod_cons]
        rw [SynMultilinearForm.toMvPoly_eq_evalRing, SynMultilinearForm.evalRing_disjMul,
          ← SynMultilinearForm.toMvPoly_eq_evalRing, ← SynMultilinearForm.toMvPoly_eq_evalRing,
          litMLForm_toMvPoly, ← prodLitMLForms, ih (List.nodup_cons.mp hxs).2]
        rfl
  dsimp only [clauseMLForm]
  rw [hnt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hprod (dedupClauseVars c) (nodup_vars_dedupClauseVars c),
    dedupClauseVars_eq_self_of_nodup hnd]

private theorem mem_dedupClauseVars_of_not_taut {n : Nat} {c : Clause n}
    (hnt : isTautClause c = false) {l : Lit n} (hl : l ∈ c) : l ∈ dedupClauseVars c := by
  have hcov : ∀ {xs : Clause n} {x : Lit n}, x ∈ xs → ∃ y ∈ dedupClauseVars xs, y.var = x.var := by
    intro xs; induction xs with
    | nil => intro _ hx; nomatch hx
    | cons z zs ih =>
        intro x hx; rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hy, hyv⟩ := ih htl
          by_cases hzv : y.var = z.var
          · exact ⟨z, List.mem_cons_self, hzv.symm.trans hyv⟩
          · exact ⟨y, List.mem_cons_of_mem z (List.mem_filter.mpr ⟨hy, decide_eq_true hzv⟩), hyv⟩
  obtain ⟨y, hy, hyv⟩ := hcov hl
  have hsign_eq : y.sign = l.sign := by
    by_contra hne
    have hhit : isTautClause c = true := List.any_eq_true.mpr
      ⟨y, mem_of_mem_dedupClauseVars hy, List.any_eq_true.mpr ⟨l, hl, decide_eq_true ⟨hyv, hne⟩⟩⟩
    rw [hnt] at hhit; cases hhit
  have hyl : y = l := by cases y; cases l; dsimp at hyv hsign_eq; subst hyv hsign_eq; rfl
  exact hyl ▸ hy

/-- Boolean truth-value agreement: `(clauseMLForm F c).eval (boolAssignToRing F a) =
if c.eval a then 0 else 1`. -/
theorem clauseMLForm_eval_bool (F : Type) [CommRing F] {n : Nat} (c : Clause n) (a : Fin n → Bool) :
    (clauseMLForm F c).eval (boolAssignToRing F a) = if c.eval a then 0 else 1 := by
  dsimp only [clauseMLForm]; cases ht : isTautClause c with
  | true =>
    simp only [↓reduceIte]; dsimp only [isTautClause] at ht
    obtain ⟨⟨v, s⟩, hl, ht'⟩ := List.any_eq_true.mp ht
    obtain ⟨⟨v', s'⟩, hl', hpair⟩ := List.any_eq_true.mp ht'
    obtain ⟨hvar, hsign⟩ := of_decide_eq_true hpair
    dsimp only at hvar hsign; subst hvar
    have htrue : c.eval a = true := by
      rw [Clause.eval, List.any_eq_true]
      cases hs : a v <;> cases s <;> cases s'
      · exact False.elim (hsign rfl)
      · exact ⟨⟨v, false⟩, hl, by simp [Lit.eval, hs]⟩
      · exact ⟨⟨v, false⟩, hl', by simp [Lit.eval, hs]⟩
      · exact False.elim (hsign rfl)
      · exact False.elim (hsign rfl)
      · exact ⟨⟨v, true⟩, hl', by simp [Lit.eval, hs]⟩
      · exact ⟨⟨v, true⟩, hl, by simp [Lit.eval, hs]⟩
      · exact False.elim (hsign rfl)
    rw [htrue]; simp [SynMultilinearForm.eval_eq_evalRing]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hev_eq : (dedupClauseVars c).eval a = c.eval a := by
      cases hc : c.eval a with
      | true =>
          obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hc
          exact List.any_eq_true.mpr ⟨l, mem_dedupClauseVars_of_not_taut ht hl, hlev⟩
      | false =>
          refine Bool.eq_false_iff.mpr fun hd => ?_
          obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp hd
          have hc' : c.eval a = true := List.any_eq_true.mpr ⟨l, mem_of_mem_dedupClauseVars hl, hlev⟩
          rw [hc] at hc'; cases hc'
    rw [← hev_eq]
    have hprod_ev : ∀ (ls : Clause n) (hnd : (ls.map Lit.var).Nodup),
        (prodLitMLForms F ls hnd).eval (boolAssignToRing F a) = if ls.eval a then 0 else 1 := by
      intro ls; induction ls with
      | nil =>
          intro _; dsimp only [prodLitMLForms, prodLitMLFormsAux]
          simp [Clause.eval, SynMultilinearForm.eval_eq_evalRing]
      | cons l rest ih =>
          intro hnd; dsimp only [prodLitMLForms, prodLitMLFormsAux]
          rw [SynMultilinearForm.eval_eq_evalRing, SynMultilinearForm.evalRing_disjMul,
            ← SynMultilinearForm.eval_eq_evalRing, ← SynMultilinearForm.eval_eq_evalRing,
            litMLForm_eval_bool, ← prodLitMLForms, ih (List.nodup_cons.mp hnd).2]
          have hcons : Clause.eval (l :: rest) a = (l.eval a || Clause.eval rest a) := rfl
          rw [hcons]; cases l.eval a <;> cases Clause.eval rest a <;> simp
    exact hprod_ev (dedupClauseVars c) (nodup_vars_dedupClauseVars c)

/-- Translate a CNF `cnf : CNF n` into its list of syntactic multilinear clause formulas. -/
def cnfToMLForms (F : Type) [CommRing F] {n : Nat} (cnf : CNF n) :
    List (SynMultilinearForm F n) :=
  cnf.map (clauseMLForm F)

/-- **Choice-Free CNF Soundness of `fMC_F` (`fmc_cnf_sound`):**
Over every nontrivial commutative ring `F`, any `fMCProof F (cnfToMLForms F cnf)` certifies
`cnf.Unsatisfiable`. -/
theorem fmc_cnf_sound {F : Type} [CommRing F] [Nontrivial F] {n : Nat} {cnf : CNF n}
    (π : fMCProof F (cnfToMLForms F cnf)) : cnf.Unsatisfiable := by
  intro a
  cases hev : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      refine fMCProof_sound π (boolAssignToRing F a)
        (fun v => by dsimp only [boolAssignToRing]; cases a v <;> simp) ?_
      intro f hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      have hce : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp hev c hc
      rw [clauseMLForm_eval_bool, hce]
      rfl

/-- **Syntactic Multilinear Calculus (`fMC_F`) as a Cook–Reckhow `CNFProofSystem` (`fmcCNFSystem`).** -/
def fmcCNFSystem (F : Type) [CommRing F] [Nontrivial F] : CNFProofSystem where
  Proof cnf := fMCProof F (cnfToMLForms F cnf)
  size π := π.size
  sound π := fmc_cnf_sound π

/-! ## Section 4: Proof Builder State (`fMCState`) and Polynomial Simulations (`DAGRes`, `NS`, `PC`) -/

/-- Monotone accumulator state for building `fMCDerivation` traces without dependent list casts. -/
structure fMCState (F : Type) [CommRing F] {n : Nat}
    (axioms : List (SynMultilinearForm F n)) where
  -- Accumulated list of derived syntactic multilinear formula lines.
  lines : List (SynMultilinearForm F n)
  -- Verified `fMCDerivation` trace deriving `lines` from `[]`.
  deriv : fMCDerivation F axioms [] lines

namespace fMCState

/-- Empty initial `fMCState` with zero derived lines and `traceSize = 0`. -/
def empty {F : Type} [CommRing F] {n : Nat}
    (axioms : List (SynMultilinearForm F n)) : fMCState F axioms :=
  ⟨[], .nil []⟩

/-- Append one inference step `s` to `st : fMCState F axioms`. -/
def snoc {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (s : fMCStep F axioms st.lines) : fMCState F axioms :=
  ⟨st.lines ++ [s.formula], .snoc st.deriv s⟩

/-- Line index pointing to the newly appended formula in `st.snoc s`. -/
def lastIdx {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (s : fMCStep F axioms st.lines) : Fin (st.snoc s).lines.length :=
  ⟨st.lines.length, by simp [snoc]⟩

/-- Looking up `lastIdx` in `st.snoc s` returns `s.formula`. -/
@[simp] theorem get_lastIdx {F : Type} [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (s : fMCStep F axioms st.lines) :
    (st.snoc s).lines[(st.lastIdx s).val]'(st.lastIdx s).isLt = s.formula := by
  simp [snoc, lastIdx]

/-- `traceSize` after `snoc` adds `s.stepSize`. -/
@[simp] theorem traceSize_snoc {F : Type} [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (s : fMCStep F axioms st.lines) :
    (st.snoc s).deriv.traceSize = st.deriv.traceSize + s.stepSize := by
  simp only [snoc, fMCDerivation.traceSize]

/-- Prefix-extension relation `st₁.lines <+: st₂.lines` between builder states. -/
def Extends {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st₁ st₂ : fMCState F axioms) : Prop := st₁.lines <+: st₂.lines

/-- Reflexivity of `Extends`. -/
theorem Extends.refl {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) : st.Extends st := List.prefix_refl _

/-- Transitivity of `Extends`. -/
theorem Extends.trans {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    {st₁ st₂ st₃ : fMCState F axioms} (h₁₂ : st₁.Extends st₂) (h₂₃ : st₂.Extends st₃) :
    st₁.Extends st₃ := List.IsPrefix.trans h₁₂ h₂₃

/-- Single-step extension `st.Extends (st.snoc s)`. -/
theorem Extends.snoc {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (s : fMCStep F axioms st.lines) : st.Extends (st.snoc s) := ⟨[s.formula], rfl⟩

/-- Length monotonicity under `Extends`. -/
theorem Extends.length_le {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    {st₁ st₂ : fMCState F axioms} (h : st₁.Extends st₂) : st₁.lines.length ≤ st₂.lines.length :=
  List.IsPrefix.length_le h

/-- Transport a line index across an `Extends` relation. -/
def castIdx {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    {st₁ st₂ : fMCState F axioms} (h : st₁.Extends st₂) (i : Fin st₁.lines.length) :
    Fin st₂.lines.length := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h.length_le⟩

/-- Transporting a line index across `Extends` preserves the stored formula identically. -/
@[simp] theorem get_castIdx {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    {st₁ st₂ : fMCState F axioms} (h : st₁.Extends st₂) (i : Fin st₁.lines.length) :
    st₂.lines[(castIdx h i).val]'(castIdx h i).isLt = st₁.lines[i.val]'i.isLt := by
  rcases h with ⟨tl, htl⟩; dsimp only [castIdx]; simp only [← htl, List.getElem_append_left i.isLt]

/-- Close an `fMCState` into a complete `fMCProof` given a line `idx` equivalent to `.one`. -/
def toProof {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (idx : Fin st.lines.length)
    (eqv : SynMLEqProof F (st.lines[idx.val]'idx.isLt) .one) : fMCProof F axioms :=
  ⟨st.lines, .snoc st.deriv (.eqRewrite idx .one eqv)⟩

/-- Exact size of `st.toProof idx eqv`. -/
theorem size_toProof {F : Type} [CommRing F] {n : Nat} {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (idx : Fin st.lines.length)
    (eqv : SynMLEqProof F (st.lines[idx.val]'idx.isLt) .one) :
    (st.toProof idx eqv).size = st.deriv.traceSize + eqv.size + 2 := by
  change (st.snoc (.eqRewrite idx .one eqv)).deriv.traceSize + 1 = _
  rw [traceSize_snoc]; dsimp only [fMCStep.stepSize, SynMultilinearForm.size_one]; omega

end fMCState

/-- General transitivity of Cook–Reckhow `PSimulates`. -/
theorem psimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c1, k1, h1⟩ := hST
  obtain ⟨c2, k2, h2⟩ := hTU
  let k2' := max k2 1
  refine ⟨c1 * (c2 + 1) ^ k1, k1 * k2', fun {n cnf} π => ?_⟩
  obtain ⟨πT, hπT⟩ := h2 π
  obtain ⟨πS, hπS⟩ := h1 πT
  refine ⟨πS, le_trans hπS ?_⟩
  let Z := U.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZk : Z ^ k2 ≤ Z ^ k2' := Nat.pow_le_pow_right hZ1 (le_max_left _ _)
  have hZ1' : Z ≤ Z ^ k2' := Nat.le_self_pow (by dsimp only [k2']; omega) Z
  have hsum : T.size πT + cnfSize cnf + n + 2 ≤ (c2 + 1) * Z ^ k2' := by
    have hcn : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have hTle : T.size πT ≤ c2 * Z ^ k2' := le_trans hπT (Nat.mul_le_mul_left c2 hZk)
    calc T.size πT + cnfSize cnf + n + 2
        ≤ c2 * Z ^ k2' + Z := by omega
      _ ≤ c2 * Z ^ k2' + Z ^ k2' := Nat.add_le_add_left hZ1' _
      _ = (c2 + 1) * Z ^ k2' := by ring
  calc c1 * (T.size πT + cnfSize cnf + n + 2) ^ k1
      ≤ c1 * ((c2 + 1) * Z ^ k2') ^ k1 := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left hsum k1)
    _ = c1 * (c2 + 1) ^ k1 * Z ^ (k1 * k2') := by rw [mul_pow, ← pow_mul]; ring

/-! ### Part 4A: Constructive Polynomial Simulation of General `DAGRes` (`dagRes_to_fMC_poly`) -/

private theorem nodup_lit_vars_inj {n : Nat} {ls : List (Lit n)}
    (hnd : (ls.map Lit.var).Nodup) {x y : Lit n}
    (hx : x ∈ ls) (hy : y ∈ ls) (hv : x.var = y.var) : x = y := by
  induction ls with
  | nil => nomatch hx
  | cons a as ih =>
      obtain ⟨hnin, has⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact False.elim (hnin (hv ▸ List.mem_map_of_mem hy'))
      · exact False.elim (hnin (hv.symm ▸ List.mem_map_of_mem hx'))
      · exact ih has hx' hy'

private theorem nodup_lit_vars_length_le {n : Nat} {ls : List (Lit n)}
    (hnd : (ls.map Lit.var).Nodup) : ls.length ≤ n := by
  have hcard : (ls.map Lit.var).toFinset.card = (ls.map Lit.var).length :=
    List.toFinset_card_of_nodup hnd
  have hle : (ls.map Lit.var).toFinset.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_univ _
  simp only [List.length_map, Finset.card_univ, Fintype.card_fin] at hcard hle
  omega

private theorem nodup_map_var_filter {n : Nat} (p : Lit n → Bool) :
    ∀ {xs : List (Lit n)}, (xs.map Lit.var).Nodup → ((xs.filter p).map Lit.var).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, hnd => by
      obtain ⟨hnin, hys⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      split_ifs
      · refine List.nodup_cons.mpr ⟨fun hm => hnin ?_, nodup_map_var_filter p hys⟩
        obtain ⟨z, hz, hv⟩ := List.mem_map.mp hm
        exact hv ▸ List.mem_map_of_mem (List.mem_of_mem_filter hz)
      · exact nodup_map_var_filter p hys

private theorem prodLitMLForms_congr (F : Type) [CommRing F] {n : Nat}
    {ls₁ ls₂ : List (Lit n)} (h : ls₁ = ls₂)
    (h₁ : (ls₁.map Lit.var).Nodup) (h₂ : (ls₂.map Lit.var).Nodup) :
    prodLitMLForms F ls₁ h₁ = prodLitMLForms F ls₂ h₂ := by
  subst h; rfl

private theorem nodup_cons_extract {n : Nat} (l : Lit n) {xs : List (Lit n)}
    (hnd : (xs.map Lit.var).Nodup) (hl : l ∈ xs) :
    ((l :: xs.filter (fun x => decide (x ≠ l))).map Lit.var).Nodup := by
  rw [List.map_cons]
  refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_var_filter _ hnd⟩
  obtain ⟨z, hz, hv⟩ := List.mem_map.mp hm
  have hzf := List.mem_filter.mp hz
  exact (of_decide_eq_true hzf.2) (nodup_lit_vars_inj hnd hzf.1 hl hv)

private def prodLitMLFormsExtract (F : Type) [CommRing F] {n : Nat} (l : Lit n) :
    (xs : List (Lit n)) → (hnd : (xs.map Lit.var).Nodup) → (hl : l ∈ xs) →
    SynMLEqProof F (prodLitMLForms F xs hnd)
      (prodLitMLForms F (l :: xs.filter (fun x => decide (x ≠ l))) (nodup_cons_extract l hnd hl))
  | [], _, hl => nomatch hl
  | y :: ys, hnd, hl =>
      if hyl : y = l then by
        subst hyl
        have hfilt : (y :: ys).filter (fun x => decide (x ≠ y)) = ys := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact List.filter_eq_self.mpr fun x hx => decide_eq_true fun hxy =>
            (List.nodup_cons.mp hnd).1 (hxy ▸ List.mem_map_of_mem hx)
        exact (SynMLEqProof.refl _).castEq rfl (prodLitMLForms_congr F (congrArg (y :: ·) hfilt.symm) _ _)
      else by
        have hl_ys : l ∈ ys := (List.mem_cons.mp hl).resolve_left (Ne.symm hyl)
        have hys : (ys.map Lit.var).Nodup := (List.nodup_cons.mp hnd).2
        let rem := ys.filter (fun x => decide (x ≠ l))
        have hrem_nd : (rem.map Lit.var).Nodup := nodup_map_var_filter _ hys
        let Y := litMLForm F y; let L := litMLForm F l; let R := prodLitMLForms F rem hrem_nd
        have hy_l : Disjoint Y.vars L.vars := Finset.disjoint_left.mpr fun u huY huL => by
          have huy := Finset.mem_singleton.mp ((litMLForm_vars_and_size F y).1 huY)
          have hul := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 huL)
          exact (List.nodup_cons.mp hnd).1 ((huy.symm.trans hul) ▸ List.mem_map_of_mem hl_ys)
        have hy_R : Disjoint Y.vars R.vars := Finset.disjoint_left.mpr fun u huY huR => by
          have huy := Finset.mem_singleton.mp ((litMLForm_vars_and_size F y).1 huY); subst huy
          obtain ⟨z, hz, hv⟩ :=
            List.mem_map.mp (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F rem hrem_nd).1 huR))
          exact (List.nodup_cons.mp hnd).1 (hv ▸ List.mem_map_of_mem (List.mem_of_mem_filter hz))
        have hl_R : Disjoint L.vars R.vars := Finset.disjoint_left.mpr fun u huL huR => by
          have hul := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 huL); subst hul
          obtain ⟨z, hz, hv⟩ :=
            List.mem_map.mp (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F rem hrem_nd).1 huR))
          have hzf := List.mem_filter.mp hz
          exact (of_decide_eq_true hzf.2) (nodup_lit_vars_inj hys hzf.1 hl_ys hv)
        have hd_Y_LR : Disjoint Y.vars (SynMultilinearForm.disjMul L R hl_R).vars :=
          Finset.disjoint_union_right.mpr ⟨hy_l, hy_R⟩
        have hd_YL_R : Disjoint (SynMultilinearForm.disjMul Y L hy_l).vars R.vars :=
          Finset.disjoint_union_left.mpr ⟨hy_R, hl_R⟩
        have hd_LY_R : Disjoint (SynMultilinearForm.disjMul L Y hy_l.symm).vars R.vars :=
          Finset.disjoint_union_left.mpr ⟨hl_R, hy_R⟩
        have hd_L_YR : Disjoint L.vars (SynMultilinearForm.disjMul Y R hy_R).vars :=
          Finset.disjoint_union_right.mpr ⟨hy_l.symm, hl_R⟩
        have hmid : prodLitMLForms F (l :: rem) (nodup_cons_extract l hys hl_ys) =
            SynMultilinearForm.disjMul L R hl_R := rfl
        have hfilt_cons : (y :: ys).filter (fun x => decide (x ≠ l)) = y :: rem := by simp [rem, hyl]
        have hrhs : SynMultilinearForm.disjMul L (.disjMul Y R hy_R) hd_L_YR =
            prodLitMLForms F (l :: (y :: ys).filter (fun x => decide (x ≠ l))) (nodup_cons_extract l hnd hl) := by
          have h1 : prodLitMLForms F (l :: y :: rem) (hfilt_cons ▸ nodup_cons_extract l hnd hl) =
              SynMultilinearForm.disjMul L (.disjMul Y R hy_R) hd_L_YR := rfl
          rw [← h1]; exact prodLitMLForms_congr F (congrArg (l :: ·) hfilt_cons.symm) _ _
        have hy_ys : Disjoint Y.vars (prodLitMLForms F ys hys).vars := Finset.disjoint_left.mpr fun u huY huYs => by
          have huy := Finset.mem_singleton.mp ((litMLForm_vars_and_size F y).1 huY); subst huy
          exact (List.nodup_cons.mp hnd).1 (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F ys hys).1 huYs))
        exact (SynMLEqProof.trans (.congrDisjMul hy_ys hd_Y_LR (.refl Y)
            ((prodLitMLFormsExtract F l ys hys hl_ys).castEq rfl hmid))
          (.trans (.symm (.mulAssoc Y L R hy_l hd_YL_R hl_R hd_Y_LR))
            (.trans (.congrDisjMul hd_YL_R hd_LY_R (.mulComm Y L hy_l) (.refl R))
              (.mulAssoc L Y R hy_l.symm hd_LY_R hy_R hd_L_YR)))).castEq rfl hrhs

private theorem prodLitMLFormsExtract_size_le (F : Type) [CommRing F] {n : Nat} (l : Lit n) :
    ∀ (xs : List (Lit n)) (hnd : (xs.map Lit.var).Nodup) (hl : l ∈ xs),
      (prodLitMLFormsExtract F l xs hnd hl).size ≤ 12 * xs.length + 2
  | [], _, hl => nomatch hl
  | y :: ys, hnd, hl => by
      dsimp only [prodLitMLFormsExtract]; split_ifs with hyl
      · subst hyl; erw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega
      · have hl_ys : l ∈ ys := (List.mem_cons.mp hl).resolve_left (Ne.symm hyl)
        have hih := prodLitMLFormsExtract_size_le F l ys (List.nodup_cons.mp hnd).2 hl_ys
        erw [SynMLEqProof.size_castEq]
        change 1 + (1 + 1 + ((prodLitMLFormsExtract F l ys (List.nodup_cons.mp hnd).2 hl_ys).castEq
            _ _).size) + (1 + (1 + 1) + (1 + (1 + 1 + 1) + 1)) ≤ 12 * (y :: ys).length + 2
        erw [SynMLEqProof.size_castEq]; dsimp only [List.length_cons]; omega

private theorem disjoint_prodLitMLForms_subset_rem (F : Type) [CommRing F] {n : Nat}
    (as bs : List (Lit n)) (ha : (as.map Lit.var).Nodup) (hb : (bs.map Lit.var).Nodup)
    (hsub : ∀ x ∈ as, x ∈ bs) : Disjoint (prodLitMLForms F as ha).vars
      (prodLitMLForms F (bs.filter (fun x => decide (x ∉ as))) (nodup_map_var_filter _ hb)).vars := by
  refine Finset.disjoint_left.mpr fun v hvA hvR => ?_
  obtain ⟨x, hx, hvx⟩ := List.mem_map.mp (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F as ha).1 hvA))
  obtain ⟨y, hy, hvy⟩ := List.mem_map.mp (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F _ _).1 hvR))
  have hyf := List.mem_filter.mp hy
  exact (of_decide_eq_true hyf.2) ((nodup_lit_vars_inj hb (hsub x hx) hyf.1 (hvx.trans hvy.symm)) ▸ hx)

private def prodLitMLFormsWeakenProof (F : Type) [CommRing F] {n : Nat} :
    (as bs : List (Lit n)) → (ha : (as.map Lit.var).Nodup) → (hb : (bs.map Lit.var).Nodup) →
    (hsub : ∀ x ∈ as, x ∈ bs) →
    SynMLEqProof F (.disjMul (prodLitMLForms F as ha)
        (prodLitMLForms F (bs.filter (fun x => decide (x ∉ as))) (nodup_map_var_filter _ hb))
        (disjoint_prodLitMLForms_subset_rem F as bs ha hb hsub)) (prodLitMLForms F bs hb)
  | [], bs, ha, hb, hsub => by
      have hfilt : bs.filter (fun x => decide (x ∉ ([] : List (Lit n)))) = bs := List.filter_eq_self.mpr fun _ _ => rfl
      have hrhs : prodLitMLForms F (bs.filter (fun x => decide (x ∉ ([] : List (Lit n)))))
          (nodup_map_var_filter _ hb) = prodLitMLForms F bs hb := prodLitMLForms_congr F hfilt _ _
      have hlhs : SynMultilinearForm.disjMul (prodLitMLForms F [] ha)
          (prodLitMLForms F (bs.filter (fun x => decide (x ∉ ([] : List (Lit n))))) (nodup_map_var_filter _ hb))
          (disjoint_prodLitMLForms_subset_rem F [] bs ha hb hsub) =
          SynMultilinearForm.disjMul .one (prodLitMLForms F bs hb) (by simp) := by
        change SynMultilinearForm.disjMul .one _ _ = _; congr 1
      exact (SynMLEqProof.oneMul (prodLitMLForms F bs hb)).castEq hlhs.symm rfl
  | l :: as', bs, ha, hb, hsub => by
      have hl_bs : l ∈ bs := hsub l List.mem_cons_self
      have ha' : (as'.map Lit.var).Nodup := (List.nodup_cons.mp ha).2
      let bs₁ := bs.filter (fun x => decide (x ≠ l))
      have hb₁ : (bs₁.map Lit.var).Nodup := nodup_map_var_filter _ hb
      have hsub₁ : ∀ x ∈ as', x ∈ bs₁ := fun x hx => List.mem_filter.mpr
        ⟨hsub x (List.mem_cons_of_mem l hx),
         decide_eq_true fun hxl => (List.nodup_cons.mp ha).1 (hxl ▸ List.mem_map_of_mem hx)⟩
      let ih := prodLitMLFormsWeakenProof F as' bs₁ ha' hb₁ hsub₁
      let extProof := prodLitMLFormsExtract F l bs hb hl_bs
      have hrem_eq : bs₁.filter (fun x => decide (x ∉ as')) = bs.filter (fun x => decide (x ∉ l :: as')) := by
        dsimp only [bs₁]; rw [List.filter_filter]
        exact List.filter_congr fun x _ => by by_cases hxl : x = l <;> by_cases hxa : x ∈ as' <;> simp [hxl, hxa]
      let L := litMLForm F l; let A' := prodLitMLForms F as' ha'
      let R := prodLitMLForms F (bs.filter (fun x => decide (x ∉ l :: as'))) (nodup_map_var_filter _ hb)
      let R₁ := prodLitMLForms F (bs₁.filter (fun x => decide (x ∉ as'))) (nodup_map_var_filter _ hb₁)
      have hR_eq : R₁ = R := prodLitMLForms_congr F hrem_eq _ _
      have hd_LA : Disjoint L.vars A'.vars := Finset.disjoint_left.mpr fun u huL huA => by
        have hul := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 huL); subst hul
        exact (List.nodup_cons.mp ha).1 (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F as' ha').1 huA))
      have hd_LA_R : Disjoint (SynMultilinearForm.disjMul L A' hd_LA).vars R.vars :=
        disjoint_prodLitMLForms_subset_rem F (l :: as') bs ha hb hsub
      have hd_LR : Disjoint L.vars R.vars := (Finset.disjoint_union_left.mp hd_LA_R).1
      have hd_AR : Disjoint A'.vars R.vars := (Finset.disjoint_union_left.mp hd_LA_R).2
      have hd_L_AR : Disjoint L.vars (SynMultilinearForm.disjMul A' R hd_AR).vars :=
        Finset.disjoint_union_right.mpr ⟨hd_LA, hd_LR⟩
      have hd_L_B1 : Disjoint L.vars (prodLitMLForms F bs₁ hb₁).vars := Finset.disjoint_left.mpr fun u huL huB1 => by
        have hul := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 huL); subst hul
        exact (List.nodup_cons.mp (nodup_cons_extract l hb hl_bs)).1
          (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F bs₁ hb₁).1 huB1))
      have hih_lhs : SynMultilinearForm.disjMul A' R₁
          (disjoint_prodLitMLForms_subset_rem F as' bs₁ ha' hb₁ hsub₁) =
          SynMultilinearForm.disjMul A' R hd_AR := by congr 1
      exact .trans (.mulAssoc L A' R hd_LA hd_LA_R hd_AR hd_L_AR)
        (.trans (.congrDisjMul hd_L_AR hd_L_B1 (.refl L) (ih.castEq hih_lhs rfl)) (.symm extProof))

private theorem prodLitMLFormsWeakenProof_size_le (F : Type) [CommRing F] {n : Nat} :
    ∀ (as bs : List (Lit n)) (ha : (as.map Lit.var).Nodup) (hb : (bs.map Lit.var).Nodup)
      (hsub : ∀ x ∈ as, x ∈ bs),
      (prodLitMLFormsWeakenProof F as bs ha hb hsub).size ≤ (12 * bs.length + 12) * as.length + 4
  | [], bs, ha, hb, hsub => by
      dsimp only [prodLitMLFormsWeakenProof]; erw [SynMLEqProof.size_castEq]
      dsimp only [SynMLEqProof.oneMul, SynMLEqProof.size, List.length_nil]; omega
  | l :: as', bs, ha, hb, hsub => by
      have hl_bs : l ∈ bs := hsub l List.mem_cons_self
      have ha' : (as'.map Lit.var).Nodup := (List.nodup_cons.mp ha).2
      let bs₁ := bs.filter (fun x => decide (x ≠ l)); have hb₁ : (bs₁.map Lit.var).Nodup := nodup_map_var_filter _ hb
      have hsub₁ : ∀ x ∈ as', x ∈ bs₁ := fun x hx => List.mem_filter.mpr
        ⟨hsub x (List.mem_cons_of_mem l hx),
         decide_eq_true fun hxl => (List.nodup_cons.mp ha).1 (hxl ▸ List.mem_map_of_mem hx)⟩
      have hih := prodLitMLFormsWeakenProof_size_le F as' bs₁ ha' hb₁ hsub₁
      have hext := prodLitMLFormsExtract_size_le F l bs hb hl_bs
      have hbs1_len : bs₁.length ≤ bs.length := List.length_filter_le _ _
      have hmul_le : (12 * bs₁.length + 12) * as'.length ≤ (12 * bs.length + 12) * as'.length :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [prodLitMLFormsWeakenProof]
      change 1 + 1 + (1 + (1 + 1 + ((prodLitMLFormsWeakenProof F as' bs₁ ha' hb₁ hsub₁).castEq _ _).size) +
          (1 + (prodLitMLFormsExtract F l bs hb hl_bs).size)) ≤ (12 * bs.length + 12) * (l :: as').length + 4
      erw [SynMLEqProof.size_castEq]; dsimp only [List.length_cons]; rw [Nat.mul_succ]; omega

private theorem isTautClause_false_of_subset_nodup {n : Nat} {c : Clause n} {bs : List (Lit n)}
    (hb : (bs.map Lit.var).Nodup) (hsub : ∀ l ∈ c, l ∈ bs) : isTautClause c = false := by
  cases ht : isTautClause c with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨l, hl, ht'⟩ := List.any_eq_true.mp ht
      obtain ⟨l', hl', hpair⟩ := List.any_eq_true.mp ht'
      obtain ⟨hvar, hsign⟩ := of_decide_eq_true hpair
      have heq := nodup_lit_vars_inj hb (hsub l hl) (hsub l' hl') hvar
      subst heq
      exact hsign rfl

private def emitSubsetProd {F : Type} [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F n)}
    (st : fMCState F axioms) (idx : Fin st.lines.length)
    (as bs : List (Lit n)) (ha : (as.map Lit.var).Nodup) (hb : (bs.map Lit.var).Nodup)
    (hline : st.lines[idx.val]'idx.isLt = prodLitMLForms F as ha)
    (hsub : ∀ x ∈ as, x ∈ bs) :
    { res : (st' : fMCState F axioms) × Fin st'.lines.length //
      st.Extends res.1 ∧
      res.1.lines[res.2.val]'res.2.isLt = prodLitMLForms F bs hb ∧
      res.1.deriv.traceSize ≤ st.deriv.traceSize + 18 * (n + 2) ^ 2 } := by
  let rem := bs.filter (fun x => decide (x ∉ as))
  let hrem := nodup_map_var_filter (fun x => decide (x ∉ as)) hb
  let R := prodLitMLForms F rem hrem
  have hdisj : Disjoint (st.lines[idx.val]'idx.isLt).vars R.vars := by
    rw [hline]
    exact disjoint_prodLitMLForms_subset_rem F as bs ha hb hsub
  let step1 : fMCStep F axioms st.lines := .disjMulLine idx R hdisj
  let st1 := st.snoc step1
  let idx1 := st.lastIdx step1
  have h1_eq : st1.lines[idx1.val]'idx1.isLt =
      SynMultilinearForm.disjMul (prodLitMLForms F as ha) R
        (disjoint_prodLitMLForms_subset_rem F as bs ha hb hsub) := by
    rw [fMCState.get_lastIdx]
    dsimp only [step1, fMCStep.formula]
    congr 1
  let wk := prodLitMLFormsWeakenProof F as bs ha hb hsub
  let step2 : fMCStep F axioms st1.lines :=
    .eqRewrite idx1 (prodLitMLForms F bs hb) (wk.castEq h1_eq.symm rfl)
  let st2 := st1.snoc step2
  let idx2 := st1.lastIdx step2
  refine ⟨⟨st2, idx2⟩, (fMCState.Extends.snoc st step1).trans (fMCState.Extends.snoc st1 step2),
    by simp [st2, idx2, step2, fMCStep.formula], ?_⟩
  have has_len : as.length ≤ n := nodup_lit_vars_length_le ha
  have hbs_len : bs.length ≤ n := nodup_lit_vars_length_le hb
  have hrem_len : rem.length ≤ n := nodup_lit_vars_length_le hrem
  have hA_sz := (prodLitMLForms_vars_and_size F as ha).2
  have hR_sz := (prodLitMLForms_vars_and_size F rem hrem).2
  have hB_sz := (prodLitMLForms_vars_and_size F bs hb).2
  have hwk_sz := prodLitMLFormsWeakenProof_size_le F as bs ha hb hsub
  dsimp only [st2, st1]
  rw [fMCState.traceSize_snoc, fMCState.traceSize_snoc]
  dsimp only [step1, step2, fMCStep.stepSize, fMCStep.formula]
  have hget_sz : (st.lines[idx.val]'idx.isLt).size = (prodLitMLForms F as ha).size :=
    congrArg SynMultilinearForm.size hline
  rw [SynMultilinearForm.size_disjMul, hget_sz]
  erw [SynMLEqProof.size_castEq]
  have hmul_le : (12 * bs.length + 12) * as.length ≤ 12 * (n + 1) * n :=
    Nat.mul_le_mul (by omega) has_len
  nlinarith

private def compileDAGResSteps (F : Type) [CommRing F] {n : Nat} (cnf : CNF n) :
    (prev : List (Clause n)) → (steps : List (DAGResStep n)) →
    (hval : dagStepsValid cnf prev steps = true) →
    (st : fMCState F (cnfToMLForms F cnf)) →
    (idxOf : ∀ i : Fin prev.length,
      { k : Fin st.lines.length //
        st.lines[k.val]'k.isLt = clauseMLForm F (GetElem.getElem prev i.val i.isLt) }) →
    { res : (st' : fMCState F (cnfToMLForms F cnf)) ×
        (∀ i : Fin (prev ++ steps.map DAGResStep.clause).length,
          { k : Fin st'.lines.length //
            st'.lines[k.val]'k.isLt =
              clauseMLForm F
                (GetElem.getElem (prev ++ steps.map DAGResStep.clause) i.val i.isLt) }) //
      st.Extends res.1 ∧
      res.1.deriv.traceSize ≤
        st.deriv.traceSize + steps.length * (40 * (n + 2) ^ 2 + 5 * cnfSize cnf + 60) }
  | prev, [], _, st, idxOf =>
      ⟨⟨st, fun i => by
        have hi : i.val < prev.length := by simpa using i.isLt
        obtain ⟨k, hk⟩ := idxOf ⟨i.val, hi⟩
        exact ⟨k, by simpa using hk⟩⟩, .refl st, by simp⟩
  | prev, s :: ss, hval, st, idxOf => by
      obtain ⟨hsv, hss⟩ := Bool.and_eq_true_iff.mp hval
      let stepRes :
          { pair : (st' : fMCState F (cnfToMLForms F cnf)) × Fin st'.lines.length //
            st.Extends pair.1 ∧
            pair.1.lines[pair.2.val]'pair.2.isLt = clauseMLForm F s.clause ∧
            pair.1.deriv.traceSize ≤
              st.deriv.traceSize + (40 * (n + 2) ^ 2 + 5 * cnfSize cnf + 60) } := by
        let retZeroClause (c : Clause n) (ht : isTautClause c = true) :
            { pair : (st' : fMCState F (cnfToMLForms F cnf)) × Fin st'.lines.length //
              st.Extends pair.1 ∧ pair.1.lines[pair.2.val]'pair.2.isLt = clauseMLForm F c ∧
              pair.1.deriv.traceSize ≤ st.deriv.traceSize + (40 * (n + 2) ^ 2 + 5 * cnfSize cnf + 60) } := by
          let stepZ : fMCStep F (cnfToMLForms F cnf) st.lines := .zeroLine
          refine ⟨⟨st.snoc stepZ, st.lastIdx stepZ⟩, fMCState.Extends.snoc st stepZ,
            by simp [stepZ, fMCStep.formula, clauseMLForm, ht], ?_⟩
          rw [fMCState.traceSize_snoc]
          dsimp only [stepZ, fMCStep.stepSize, fMCStep.formula, SynMultilinearForm.size_zero]; omega
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hsv
            let jVal := cnf.idxOf c; have hj_lt : jVal < cnf.length := List.idxOf_lt_length_of_mem hc
            have hj_eq : cnf[jVal]'hj_lt = c := List.getElem_idxOf hj_lt
            let stepAx : fMCStep F (cnfToMLForms F cnf) st.lines := .axiomLine ⟨jVal, by simp [cnfToMLForms, hj_lt]⟩
            refine ⟨⟨st.snoc stepAx, st.lastIdx stepAx⟩, fMCState.Extends.snoc st stepAx, ?_, ?_⟩
            · rw [fMCState.get_lastIdx]; simp [DAGResStep.clause, stepAx, fMCStep.formula, cnfToMLForms, hj_eq]
            · have hcsz := clauseMLForm_size_le F c; have hclen := length_lt_cnfSize hc
              rw [fMCState.traceSize_snoc]; dsimp only [stepAx, fMCStep.stepSize, fMCStep.formula, cnfToMLForms]
              simp only [List.getElem_map, hj_eq]; omega
        | weaken idx c =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hsv ⊢
            cases hget : prev[idx]? with
            | none => rw [hget] at hsv; cases hsv
            | some c₀ =>
                rw [hget] at hsv
                have hidx_lt : idx < prev.length := (List.getElem?_eq_some_iff.mp hget).1
                have hc0_eq : GetElem.getElem prev idx hidx_lt = c₀ := (List.getElem?_eq_some_iff.mp hget).2
                have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt => of_decide_eq_true (List.all_eq_true.mp hsv lt hlt)
                cases ht : isTautClause c with
                | true => exact retZeroClause c ht
                | false =>
                    let ds := dedupClauseVars c; have hds_nd := nodup_vars_dedupClauseVars c
                    have hsub_ds : ∀ lt ∈ c₀, lt ∈ ds := fun lt hlt => mem_dedupClauseVars_of_not_taut ht (hsub lt hlt)
                    have ht0 := isTautClause_false_of_subset_nodup hds_nd hsub_ds
                    obtain ⟨k₀, hk₀⟩ := idxOf ⟨idx, hidx_lt⟩
                    have hk₀' : st.lines[k₀.val]'k₀.isLt =
                        prodLitMLForms F (dedupClauseVars c₀) (nodup_vars_dedupClauseVars c₀) := by
                      rw [hk₀, hc0_eq]; simp [clauseMLForm, ht0]
                    let wk := emitSubsetProd st k₀ (dedupClauseVars c₀) ds (nodup_vars_dedupClauseVars c₀)
                      hds_nd hk₀' (fun x hx => hsub_ds x (mem_of_mem_dedupClauseVars hx))
                    obtain ⟨hext', hform', hsz'⟩ := wk.2
                    exact ⟨wk.1, hext', by rw [hform']; simp [clauseMLForm, ht, ds], by omega⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid, DAGResStep.clause] at hsv ⊢
            cases hL : prev[iL]? with
            | none => rw [hL] at hsv; cases hsv
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hsv; cases hsv
                | some cR =>
                    rw [hL, hR] at hsv
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hsv
                    obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hsv
                    have hiL_lt : iL < prev.length := (List.getElem?_eq_some_iff.mp hL).1
                    have hcL_eq : GetElem.getElem prev iL hiL_lt = cL := (List.getElem?_eq_some_iff.mp hL).2
                    have hiR_lt : iR < prev.length := (List.getElem?_eq_some_iff.mp hR).1
                    have hcR_eq : GetElem.getElem prev iR hiR_lt = cR := (List.getElem?_eq_some_iff.mp hR).2
                    cases ht : isTautClause c with
                    | true => exact retZeroClause c ht
                    | false =>
                        let ds := dedupClauseVars c; have hds_nd := nodup_vars_dedupClauseVars c
                        let emitOne : ∀ (idx0 : Fin prev.length), (∀ lt ∈ prev[idx0.val]'idx0.isLt, lt ∈ ds) →
                            { pair : (st' : fMCState F (cnfToMLForms F cnf)) × Fin st'.lines.length //
                              st.Extends pair.1 ∧ pair.1.lines[pair.2.val]'pair.2.isLt = clauseMLForm F c ∧
                              pair.1.deriv.traceSize ≤ st.deriv.traceSize +
                                (40 * (n + 2) ^ 2 + 5 * cnfSize cnf + 60) } := fun idx0 hsub => by
                          have ht0 := isTautClause_false_of_subset_nodup hds_nd hsub
                          obtain ⟨k0, hk0⟩ := idxOf idx0
                          have hk0' : st.lines[k0.val]'k0.isLt = prodLitMLForms F
                              (dedupClauseVars (prev[idx0.val]'idx0.isLt)) (nodup_vars_dedupClauseVars _) := by
                            rw [hk0]; simp [clauseMLForm, ht0]
                          let wk := emitSubsetProd st k0 (dedupClauseVars _) ds (nodup_vars_dedupClauseVars _)
                            hds_nd hk0' (fun x hx => hsub x (mem_of_mem_dedupClauseVars hx))
                          exact ⟨wk.1, wk.2.1, by rw [wk.2.2.1]; simp [clauseMLForm, ht, ds], by omega⟩
                        if hvp : (⟨v, true⟩ : Lit n) ∈ c then
                          exact emitOne ⟨iL, hiL_lt⟩ fun lt hlt => by
                            rw [hcL_eq] at hlt; rcases hsubL lt hlt with rfl | hinc <;>
                              exact mem_dedupClauseVars_of_not_taut ht (by assumption)
                        else if hvn : (⟨v, false⟩ : Lit n) ∈ c then
                          exact emitOne ⟨iR, hiR_lt⟩ fun lt hlt => by
                            rw [hcR_eq] at hlt; rcases hsubR lt hlt with rfl | hinc <;>
                              exact mem_dedupClauseVars_of_not_taut ht (by assumption)
                        else
                          have hv_nin_ds : v ∉ ds.map Lit.var := fun hmem => by
                            obtain ⟨x, hx, hvx⟩ := List.mem_map.mp hmem
                            have hxc := mem_of_mem_dedupClauseVars hx
                            rcases x with ⟨vx, (_ | _)⟩ <;>
                              [exact hvn (by dsimp at hvx; subst hvx; exact hxc);
                               exact hvp (by dsimp at hvx; subst hvx; exact hxc)]
                          let bsL : List (Lit n) := ⟨v, true⟩ :: ds; let bsR : List (Lit n) := ⟨v, false⟩ :: ds
                          have hbsL_nd : (bsL.map Lit.var).Nodup := List.nodup_cons.mpr ⟨hv_nin_ds, hds_nd⟩
                          have hbsR_nd : (bsR.map Lit.var).Nodup := List.nodup_cons.mpr ⟨hv_nin_ds, hds_nd⟩
                          have hsub_bsL : ∀ lt ∈ cL, lt ∈ bsL := fun lt hlt =>
                            (hsubL lt hlt).elim (· ▸ List.mem_cons_self)
                              (fun h => List.mem_cons_of_mem _ (mem_dedupClauseVars_of_not_taut ht h))
                          have hsub_bsR : ∀ lt ∈ cR, lt ∈ bsR := fun lt hlt =>
                            (hsubR lt hlt).elim (· ▸ List.mem_cons_self)
                              (fun h => List.mem_cons_of_mem _ (mem_dedupClauseVars_of_not_taut ht h))
                          have htL := isTautClause_false_of_subset_nodup hbsL_nd hsub_bsL
                          have htR := isTautClause_false_of_subset_nodup hbsR_nd hsub_bsR
                          obtain ⟨kL, hkL⟩ := idxOf ⟨iL, hiL_lt⟩; obtain ⟨kR, hkR⟩ := idxOf ⟨iR, hiR_lt⟩
                          let wkL := emitSubsetProd st kL (dedupClauseVars cL) bsL (nodup_vars_dedupClauseVars cL)
                            hbsL_nd (by rw [hkL, hcL_eq]; simp [clauseMLForm, htL])
                            (fun x hx => hsub_bsL x (mem_of_mem_dedupClauseVars hx))
                          obtain ⟨hextL, hformL, hszL⟩ := wkL.2
                          let st1 := wkL.1.1; let kR1 := fMCState.castIdx hextL kR
                          let wkR := emitSubsetProd st1 kR1 (dedupClauseVars cR) bsR (nodup_vars_dedupClauseVars cR)
                            hbsR_nd (by rw [fMCState.get_castIdx, hkR, hcR_eq]; simp [clauseMLForm, htR])
                            (fun x hx => hsub_bsR x (mem_of_mem_dedupClauseVars hx))
                          obtain ⟨hextR, hformR, hszR⟩ := wkR.2
                          let st2 := wkR.1.1; let idxL2 := fMCState.castIdx hextR wkL.1.2
                          let idxR2 : Fin st2.lines.length := wkR.1.2; let D := prodLitMLForms F ds hds_nd
                          have hv_nin_D : v ∉ D.vars := fun hvD =>
                            hv_nin_ds (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F ds hds_nd).1 hvD))
                          let stepLC : fMCStep F (cnfToMLForms F cnf) st2.lines := .linComb 1 idxL2 1 idxR2
                          let st3 := st2.snoc stepLC; let idx3 := st2.lastIdx stepLC
                          have hd1 : Disjoint (SynMultilinearForm.sub (.one : SynMultilinearForm F n)
                              (.var v)).vars D.vars := by simp [Finset.disjoint_singleton_left, hv_nin_D]
                          have hd2 : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars
                              D.vars := by simp [Finset.disjoint_singleton_left, hv_nin_D]
                          have hL2_eq : st2.lines[idxL2.val]'idxL2.isLt = .disjMul (.sub .one (.var v)) D hd1 := by
                            rw [fMCState.get_castIdx, hformL]; rfl
                          have hR2_eq : st2.lines[idxR2.val]'idxR2.isLt = .disjMul (.var v) D hd2 := by
                            dsimp only [idxR2]; rw [hformR]; rfl
                          have h3_eq : st3.lines[idx3.val]'idx3.isLt =
                              .add (.smul 1 (.disjMul (.sub .one (.var v)) D hd1))
                                (.smul 1 (.disjMul (.var v) D hd2)) := by
                            rw [fMCState.get_lastIdx]; dsimp only [stepLC, fMCStep.formula]; rw [hL2_eq, hR2_eq]
                          let eqCancel : SynMLEqProof F (st3.lines[idx3.val]'idx3.isLt) D :=
                            (SynMLEqProof.trans (.congrAdd (.oneSmul (.disjMul (.sub .one (.var v)) D hd1))
                              (.oneSmul (.disjMul (.var v) D hd2)))
                              (SynMLEqProof.factorComplementLit v D hv_nin_D)).castEq h3_eq.symm rfl
                          let stepEq : fMCStep F (cnfToMLForms F cnf) st3.lines := .eqRewrite idx3 D eqCancel
                          refine ⟨⟨st3.snoc stepEq, st3.lastIdx stepEq⟩, hextL.trans (hextR.trans
                            ((fMCState.Extends.snoc st2 stepLC).trans (fMCState.Extends.snoc st3 stepEq))), ?_, ?_⟩
                          · rw [fMCState.get_lastIdx]; dsimp only [stepEq, fMCStep.formula, D]
                            simp [clauseMLForm, ht, ds]
                          · have hds_len : ds.length ≤ n := nodup_lit_vars_length_le hds_nd
                            have hD_sz := (prodLitMLForms_vars_and_size F ds hds_nd).2
                            dsimp only [st3]; rw [fMCState.traceSize_snoc, fMCState.traceSize_snoc]
                            dsimp only [stepLC, stepEq, fMCStep.stepSize, fMCStep.formula]
                            have hL2_sz := congrArg SynMultilinearForm.size hL2_eq
                            have hR2_sz := congrArg SynMultilinearForm.size hR2_eq
                            simp only [SynMultilinearForm.size_add, SynMultilinearForm.size_smul,
                              hL2_sz, hR2_sz, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_sub,
                              SynMultilinearForm.size_one, SynMultilinearForm.size_var]
                            dsimp only [eqCancel]; erw [SynMLEqProof.size_castEq]
                            dsimp only [SynMLEqProof.factorComplementLit, SynMLEqProof.rightDistrib,
                              SynMLEqProof.complementLitSum, SynMLEqProof.addZero, SynMLEqProof.oneMul,
                              SynMLEqProof.size]
                            nlinarith
      obtain ⟨hext1, hform1, hsz1⟩ := stepRes.2; let stMid := stepRes.1.1
      let idxOfMid : ∀ i : Fin (prev ++ [s.clause]).length, { k : Fin stMid.lines.length //
          stMid.lines[k.val]'k.isLt = clauseMLForm F (GetElem.getElem (prev ++ [s.clause]) i.val i.isLt) } := fun i =>
        if hi : i.val < prev.length then
          let ⟨k, hk⟩ := idxOf ⟨i.val, hi⟩
          ⟨fMCState.castIdx hext1 k, by rw [fMCState.get_castIdx, hk, List.getElem_append_left hi]⟩
        else ⟨stepRes.1.2, by
          have hieq : i.val = prev.length := by
            have : (prev ++ [s.clause]).length = prev.length + 1 := by simp
            omega
          rw [hform1]; simp [hieq]⟩
      let tailRes := compileDAGResSteps F cnf (prev ++ [s.clause]) ss hss stMid idxOfMid
      obtain ⟨hext2, hsz2⟩ := tailRes.2
      refine ⟨⟨tailRes.1.1, fun i => ?_⟩, hext1.trans hext2, ?_⟩
      · have hassoc : prev ++ (s :: ss).map DAGResStep.clause =
            (prev ++ [s.clause]) ++ ss.map DAGResStep.clause := by simp
        obtain ⟨k, hk⟩ := tailRes.1.2 ⟨i.val, hassoc ▸ i.isLt⟩
        exact ⟨k, by rw [hk]; congr 1; simp⟩
      · dsimp only [List.length_cons]; nlinarith

/-- **Constructive Polynomial-Size Simulation of General `DAGRes` by `fMC_F` (`dagRes_to_fMC_poly`):**
Every general DAG Resolution refutation `π : DAGResProof cnf` compiles (`100%` choice-free) into an
extension-free syntactic multilinear calculus refutation `fMCProof F (cnfToMLForms F cnf)`. -/
def dagRes_to_fMC_poly (F : Type) [CommRing F] {n : Nat} {cnf : CNF n}
    (π : DAGResProof cnf) : fMCProof F (cnfToMLForms F cnf) :=
  let comp := compileDAGResSteps F cnf [] π.steps π.valid (fMCState.empty (cnfToMLForms F cnf)) (fun i => nomatch i)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let lastFin : Fin ([] ++ π.steps.map DAGResStep.clause).length :=
    ⟨π.steps.length - 1, by simp only [List.nil_append, List.length_map]; omega⟩
  let ⟨kLast, hkLast⟩ := comp.1.2 lastFin
  comp.1.1.toProof kLast (by
    have hcl : GetElem.getElem ([] ++ π.steps.map DAGResStep.clause) lastFin.val lastFin.isLt = [] := by
      simp only [List.nil_append, List.getElem_map, lastFin]
      rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
    exact (SynMLEqProof.refl .one).castEq (by rw [hkLast, hcl]; rfl) rfl)

/-- Explicit polynomial size bound on `dagRes_to_fMC_poly`:
`(dagRes_to_fMC_poly F π).size ≤ 60 * π.size * (cnfSize cnf + n + 2) ^ 2 + 4`. -/
theorem dagRes_to_fMC_poly_size_le (F : Type) [CommRing F] {n : Nat} {cnf : CNF n}
    (π : DAGResProof cnf) : (dagRes_to_fMC_poly F π).size ≤ 60 * π.size * (cnfSize cnf + n + 2) ^ 2 + 4 := by
  dsimp only [dagRes_to_fMC_poly]; rw [fMCState.size_toProof]; erw [SynMLEqProof.size_castEq]
  dsimp only [SynMLEqProof.size]
  let comp := compileDAGResSteps F cnf [] π.steps π.valid (fMCState.empty (cnfToMLForms F cnf)) (fun i => nomatch i)
  have hsz' : comp.1.1.deriv.traceSize ≤ π.size * (40 * (n + 2) ^ 2 + 5 * cnfSize cnf + 60) := by
    dsimp only [DAGResProof.size]
    have h0 : (fMCState.empty (cnfToMLForms F cnf)).deriv.traceSize = 0 := by
      simp [fMCState.empty, fMCDerivation.traceSize]
    have h1 := comp.2.2; omega
  let Z := cnfSize cnf + n + 2
  have hstep : 40 * (n + 2) ^ 2 + 5 * cnfSize cnf + 60 ≤ 60 * Z ^ 2 := by
    dsimp only [Z]
    have hsq : Z ^ 2 = cnfSize cnf ^ 2 + 2 * cnfSize cnf * (n + 2) + (n + 2) ^ 2 := by ring
    have hn2 : 4 ≤ (n + 2) ^ 2 := by nlinarith
    nlinarith
  have hmul := Nat.mul_le_mul_left π.size hstep
  calc comp.1.1.deriv.traceSize + 1 + 2 ≤ π.size * (60 * Z ^ 2) + 3 := by omega
    _ ≤ 60 * π.size * Z ^ 2 + 4 := by ring_nf; omega

/-- **`fMC_F` `p`-simulates General DAG Resolution (`fmc_p_simulates_dagRes`):**
Over every nontrivial commutative ring `F`, `PSimulates (fmcCNFSystem F) dagResSystem`. -/
theorem fmc_p_simulates_dagRes (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) dagResSystem := by
  refine ⟨64, 3, fun {n cnf} π => ⟨dagRes_to_fMC_poly F π, ?_⟩⟩
  change (dagRes_to_fMC_poly F π).size ≤ 64 * (π.size + cnfSize cnf + n + 2) ^ 3
  have hle := dagRes_to_fMC_poly_size_le F π
  let Z := π.size + cnfSize cnf + n + 2
  have hp : π.size ≤ Z := by dsimp only [Z]; omega
  have hc : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
  calc (dagRes_to_fMC_poly F π).size
      ≤ 60 * π.size * (cnfSize cnf + n + 2) ^ 2 + 4 := hle
    _ ≤ 60 * Z * Z ^ 2 + 4 * Z ^ 3 := by nlinarith [Nat.pow_le_pow_left hc 2]
    _ = 64 * Z ^ 3 := by ring

/-! ### Part 4B: Multilinear Monomial Normal Form and Polynomial Simulations of `PC` and `NS` -/

/-- Existence of a syntactic multilinear ring equivalence `SynMLEqProof F a b` of size `≤ B`. -/
def HasBoundedMLEq (F : Type) [CommRing F] {n : Nat} (B : Nat)
    (a b : SynMultilinearForm F n) : Prop :=
  ∃ p : SynMLEqProof F a b, p.size ≤ B

namespace HasBoundedMLEq

/-- Monotonicity of `HasBoundedMLEq` in the size bound `B`. -/
theorem of_le {F : Type} [CommRing F] {n B₁ B₂ : Nat} {a b : SynMultilinearForm F n}
    (h : HasBoundedMLEq F B₁ a b) (hle : B₁ ≤ B₂) : HasBoundedMLEq F B₂ a b :=
  let ⟨p, hp⟩ := h; ⟨p, le_trans hp hle⟩

/-- Package an explicit `SynMLEqProof` into `HasBoundedMLEq`. -/
theorem ofProof {F : Type} [CommRing F] {n : Nat} {a b : SynMultilinearForm F n}
    (p : SynMLEqProof F a b) : HasBoundedMLEq F p.size a b :=
  ⟨p, le_rfl⟩

/-- Reflexivity in size `1`. -/
theorem refl {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    HasBoundedMLEq F 1 a a :=
  ⟨.refl a, le_rfl⟩

/-- Symmetry with `+ 1` size overhead. -/
theorem symm {F : Type} [CommRing F] {n B : Nat} {a b : SynMultilinearForm F n}
    (h : HasBoundedMLEq F B a b) : HasBoundedMLEq F (B + 1) b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.symm p, by dsimp only [SynMLEqProof.size]; omega⟩

/-- Transitivity with `B₁ + B₂ + 1` size bound. -/
theorem trans {F : Type} [CommRing F] {n B₁ B₂ : Nat} {a b c : SynMultilinearForm F n}
    (h₁ : HasBoundedMLEq F B₁ a b) (h₂ : HasBoundedMLEq F B₂ b c) :
    HasBoundedMLEq F (B₁ + B₂ + 1) a c := by
  obtain ⟨p, hp⟩ := h₁; obtain ⟨q, hq⟩ := h₂
  exact ⟨.trans p q, by dsimp only [SynMLEqProof.size]; omega⟩

/-- Scalar-multiplication congruence with `+ 1` size overhead. -/
theorem congrSmul {F : Type} [CommRing F] {n B : Nat} (c : F) {a b : SynMultilinearForm F n}
    (h : HasBoundedMLEq F B a b) : HasBoundedMLEq F (B + 1) (.smul c a) (.smul c b) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.congrSmul c p, by dsimp only [SynMLEqProof.size]; omega⟩

/-- Addition congruence with `B₁ + B₂ + 1` size bound. -/
theorem congrAdd {F : Type} [CommRing F] {n B₁ B₂ : Nat}
    {a₁ b₁ a₂ b₂ : SynMultilinearForm F n}
    (h₁ : HasBoundedMLEq F B₁ a₁ b₁) (h₂ : HasBoundedMLEq F B₂ a₂ b₂) :
    HasBoundedMLEq F (B₁ + B₂ + 1) (.add a₁ a₂) (.add b₁ b₂) := by
  obtain ⟨p, hp⟩ := h₁; obtain ⟨q, hq⟩ := h₂
  exact ⟨.congrAdd p q, by dsimp only [SynMLEqProof.size]; omega⟩

/-- Disjoint-product congruence with `B₁ + B₂ + 1` size bound. -/
theorem congrDisjMul {F : Type} [CommRing F] {n B₁ B₂ : Nat}
    {a₁ a₂ b₁ b₂ : SynMultilinearForm F n}
    (hab : Disjoint a₁.vars b₁.vars) (hab' : Disjoint a₂.vars b₂.vars)
    (h₁ : HasBoundedMLEq F B₁ a₁ a₂) (h₂ : HasBoundedMLEq F B₂ b₁ b₂) :
    HasBoundedMLEq F (B₁ + B₂ + 1) (.disjMul a₁ b₁ hab) (.disjMul a₂ b₂ hab') := by
  obtain ⟨p, hp⟩ := h₁; obtain ⟨q, hq⟩ := h₂
  exact ⟨.congrDisjMul hab hab' p q, by dsimp only [SynMLEqProof.size]; omega⟩

/-- Every `HasBoundedMLEq` implies equality of formal `MvPolynomial`s. -/
theorem toMvPoly_eq {F : Type} [CommRing F] {n B : Nat} {a b : SynMultilinearForm F n}
    (h : HasBoundedMLEq F B a b) : a.toMvPoly = b.toMvPoly :=
  let ⟨p, _⟩ := h; p.toMvPoly_eq

end HasBoundedMLEq

private def prodVarsListAux (F : Type) [CommRing F] {n : Nat} :
    (vs : List (Fin n)) → vs.Nodup →
    { f : SynMultilinearForm F n // f.vars = vs.toFinset ∧ f.size = 2 * vs.length + 1 }
  | [], _ => ⟨.one, by simp⟩
  | v :: rest, hnd =>
      let r := prodVarsListAux F rest (List.nodup_cons.mp hnd).2
      have hnin : v ∉ rest := (List.nodup_cons.mp hnd).1
      have hdisj : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars r.1.vars := by
        simp [r.2.1, hnin]
      ⟨.disjMul (.var v) r.1 hdisj, by
        refine ⟨?_, ?_⟩
        · simp [r.2.1]
        · simp only [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var, r.2.2,
            List.length_cons]
          omega⟩

private def prodVarsList (F : Type) [CommRing F] {n : Nat}
    (vs : List (Fin n)) (hnd : vs.Nodup) : SynMultilinearForm F n :=
  (prodVarsListAux F vs hnd).1

private theorem prodVarsList_vars (F : Type) [CommRing F] {n : Nat}
    (vs : List (Fin n)) (hnd : vs.Nodup) :
    (prodVarsList F vs hnd).vars = vs.toFinset :=
  (prodVarsListAux F vs hnd).2.1

private theorem prodVarsList_size (F : Type) [CommRing F] {n : Nat}
    (vs : List (Fin n)) (hnd : vs.Nodup) :
    (prodVarsList F vs hnd).size = 2 * vs.length + 1 :=
  (prodVarsListAux F vs hnd).2.2

private theorem prodVarsList_congr (F : Type) [CommRing F] {n : Nat}
    {vs₁ vs₂ : List (Fin n)} (h : vs₁ = vs₂) (h₁ : vs₁.Nodup) (h₂ : vs₂.Nodup) :
    prodVarsList F vs₁ h₁ = prodVarsList F vs₂ h₂ := by
  subst h; rfl

private theorem prodVarsList_cons (F : Type) [CommRing F] {n : Nat}
    (v : Fin n) (rest : List (Fin n)) (hnd : (v :: rest).Nodup) :
    prodVarsList F (v :: rest) hnd =
      .disjMul (.var v) (prodVarsList F rest (List.nodup_cons.mp hnd).2)
        (by rw [prodVarsList_vars]; simp [(List.nodup_cons.mp hnd).1]) := rfl

/-- Canonical ordered variable list for a squarefree monomial `S : Finset (Fin n)`. -/
def monoVarsOf {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ S))

private theorem monoVarsOf_nodup {n : Nat} (S : Finset (Fin n)) : (monoVarsOf S).Nodup :=
  (List.nodup_finRange n).filter _

/-- Syntactic multilinear formula computing the squarefree monomial `∏_{i ∈ S} X_i`. -/
def monoMLForm (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    SynMultilinearForm F n :=
  prodVarsList F (monoVarsOf S) (monoVarsOf_nodup S)

/-- `monoMLForm F S` has syntactic variable set `S` and size `≤ 2 * n + 1`. -/
theorem monoMLForm_vars_and_size (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    (monoMLForm F S).vars = S ∧ (monoMLForm F S).size ≤ 2 * n + 1 := by
  refine ⟨?_, ?_⟩
  · rw [monoMLForm, prodVarsList_vars]
    ext i
    simp [monoVarsOf]
  · rw [monoMLForm, prodVarsList_size]
    have hlen : (monoVarsOf S).length ≤ n := by
      dsimp only [monoVarsOf]
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega

/-- Monomial exponent vector `Fin n →₀ Nat` taking value `1` on `S` and `0` elsewhere. -/
noncomputable def finsetToMono {n : Nat} (S : Finset (Fin n)) : Fin n →₀ Nat :=
  Finsupp.onFinset S (fun i => if i ∈ S then 1 else 0) (fun i hi => by
    split_ifs at hi with h
    · exact h
    · exact absurd rfl hi)

@[simp] private theorem finsetToMono_apply {n : Nat} (S : Finset (Fin n)) (i : Fin n) :
    finsetToMono S i = if i ∈ S then 1 else 0 := rfl

private theorem finsetToMono_injective {n : Nat} : Function.Injective (finsetToMono (n := n)) := by
  intro S₁ S₂ h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [finsetToMono_apply] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

@[simp] private theorem finsetToMono_empty {n : Nat} :
    finsetToMono (∅ : Finset (Fin n)) = 0 := by
  ext i; simp

private theorem finsetToMono_insert_of_notMem {n : Nat} {v : Fin n} {S : Finset (Fin n)}
    (hv : v ∉ S) :
    finsetToMono (insert v S) = Finsupp.single v 1 + finsetToMono S := by
  ext i
  simp only [finsetToMono_apply, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hiv : i = v
  · subst hiv; simp [hv]
  · have hvi : v ≠ i := Ne.symm hiv
    simp [hiv, hvi]

private theorem clampMono_add_finsetToMono {n : Nat} (v : Fin n) (S : Finset (Fin n)) :
    clampMono (Finsupp.single v 1 + finsetToMono S) = finsetToMono (insert v S) := by
  ext i
  simp only [clampMono, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply,
    finsetToMono_apply, Finset.mem_insert]
  by_cases hiv : i = v
  · subst hiv; by_cases hS : i ∈ S <;> simp [hS]
  · have hvi : v ≠ i := Ne.symm hiv
    by_cases hS : i ∈ S <;> simp [hiv, hvi, hS]

private theorem prodVarsList_toMvPoly (F : Type) [CommRing F] {n : Nat} :
    ∀ (vs : List (Fin n)) (hnd : vs.Nodup),
      (prodVarsList F vs hnd).toMvPoly = MvPolynomial.monomial (finsetToMono vs.toFinset) 1
  | [], _ => by
      dsimp only [prodVarsList, prodVarsListAux]
      simp [SynMultilinearForm.toMvPoly_eq_evalRing, MvPolynomial.monomial_zero']
  | v :: rest, hnd => by
      have hnin : v ∉ rest := (List.nodup_cons.mp hnd).1
      have hnin_fs : v ∉ rest.toFinset := by simpa using hnin
      rw [prodVarsList_cons, SynMultilinearForm.toMvPoly_eq_evalRing,
        SynMultilinearForm.evalRing_disjMul, SynMultilinearForm.evalRing_var,
        ← SynMultilinearForm.toMvPoly_eq_evalRing,
        prodVarsList_toMvPoly F rest (List.nodup_cons.mp hnd).2, List.toFinset_cons,
        finsetToMono_insert_of_notMem hnin_fs, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]

/-- Formal `MvPolynomial` of `monoMLForm F S` equals `MvPolynomial.monomial (finsetToMono S) 1`. -/
theorem monoMLForm_toMvPoly (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    (monoMLForm F S).toMvPoly = MvPolynomial.monomial (finsetToMono S) 1 := by
  rw [monoMLForm, prodVarsList_toMvPoly]
  have hfs : (monoVarsOf S).toFinset = S := by ext i; simp [monoVarsOf]
  rw [hfs]

/-- Two `SynMultilinearForm`s are equal whenever their underlying `RawMLFormula` trees are equal. -/
theorem SynMultilinearForm.ext_raw {F : Type} {n : Nat} {a b : SynMultilinearForm F n}
    (h : a.form.raw = b.form.raw) : a = b := by
  rcases a with ⟨⟨ra, ha⟩⟩
  rcases b with ⟨⟨rb, hb⟩⟩
  dsimp only at h
  subst h
  rfl

private theorem swap_var_mul_left {F : Type} [CommRing F] {n : Nat}
    (v u : Fin n) (A : SynMultilinearForm F n) (hvu : v ≠ u) (hvA : v ∉ A.vars) (huA : u ∉ A.vars) :
    have hd_uA : Disjoint (SynMultilinearForm.var u : SynMultilinearForm F n).vars A.vars := by simp [huA]
    have hd_v_uA : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars
        (SynMultilinearForm.disjMul (.var u) A hd_uA).vars := by simp [Finset.disjoint_singleton_left, hvu, hvA]
    have hd_vA : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars A.vars := by simp [hvA]
    have hd_u_vA : Disjoint (SynMultilinearForm.var u : SynMultilinearForm F n).vars
        (SynMultilinearForm.disjMul (.var v) A hd_vA).vars := by
      simp [Finset.disjoint_singleton_left, Ne.symm hvu, huA]
    HasBoundedMLEq F 9 (.disjMul (.var v) (.disjMul (.var u) A hd_uA) hd_v_uA)
      (.disjMul (.var u) (.disjMul (.var v) A hd_vA) hd_u_vA) := by
  intro hd_uA hd_v_uA hd_vA hd_u_vA
  have hd_vu : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars
      (SynMultilinearForm.var u : SynMultilinearForm F n).vars := by simp [hvu]
  have hd_vu_A : Disjoint (SynMultilinearForm.disjMul (.var v) (.var u) hd_vu).vars A.vars :=
    Finset.disjoint_union_left.mpr ⟨hd_vA, hd_uA⟩
  have hd_uv_A : Disjoint (SynMultilinearForm.disjMul (.var u) (.var v) hd_vu.symm).vars A.vars :=
    Finset.disjoint_union_left.mpr ⟨hd_uA, hd_vA⟩
  refine ⟨.trans (.symm (.mulAssoc (.var v) (.var u) A hd_vu hd_vu_A hd_uA hd_v_uA))
    (.trans (.congrDisjMul hd_vu_A hd_uv_A (.mulComm (.var v) (.var u) hd_vu) (.refl A))
      (.mulAssoc (.var u) (.var v) A hd_vu.symm hd_uv_A hd_vA hd_u_vA)), ?_⟩
  dsimp only [SynMLEqProof.size]; omega

private theorem mulVarFilterList_bounded (F : Type) [CommRing F] {n : Nat}
    (v : Fin n) (S : Finset (Fin n)) :
    ∀ (l : List (Fin n)) (hl : l.Nodup), v ∈ l → HasBoundedMLEq F (14 * l.length + 6)
      (.mulVarML v (prodVarsList F (l.filter (fun i => decide (i ∈ S))) (hl.filter _)))
      (prodVarsList F (l.filter (fun i => decide (i ∈ insert v S))) (hl.filter _))
  | [], _, hv => nomatch hv
  | u :: us, hl, hv => by
      obtain ⟨hu_nin, hus⟩ := List.nodup_cons.mp hl
      let R := prodVarsList F (us.filter (fun i => decide (i ∈ S))) (hus.filter _)
      have hu_nin_R : u ∉ R.vars := fun h => by
        rw [prodVarsList_vars] at h; simp only [List.mem_toFinset, List.mem_filter] at h; exact hu_nin h.1
      have hR_sub : ∀ (w : Fin n), w ∉ R.vars → R.substConst w 1 = R := fun _ hw => R.substConst_eq_self_of_notMem 1 hw
      have hcons_filt : ∀ (T : Finset (Fin n)) (_ : u ∈ T),
          prodVarsList F ((u :: us).filter (fun i => decide (i ∈ T))) (hl.filter _) =
            SynMultilinearForm.disjMul (.var u)
              (prodVarsList F (us.filter (fun i => decide (i ∈ T))) (hus.filter _))
              (by rw [SynMultilinearForm.vars_var, Finset.disjoint_singleton_left, prodVarsList_vars]
                  simp only [List.mem_toFinset, List.mem_filter]; exact fun h => hu_nin h.1) := fun T huT => by
        have hcons : (u :: us).filter (fun i => decide (i ∈ T)) = u :: us.filter (fun i => decide (i ∈ T)) := by
          simp only [List.filter_cons, decide_eq_true huT, ↓reduceIte]
        rw [prodVarsList_congr F hcons _
            (List.nodup_cons.mpr ⟨fun h => hu_nin (List.mem_of_mem_filter h), hus.filter _⟩),
          prodVarsList_cons]
      have hcons_nfilt : ∀ (T : Finset (Fin n)) (_ : u ∉ T),
          prodVarsList F ((u :: us).filter (fun i => decide (i ∈ T))) (hl.filter _) =
            prodVarsList F (us.filter (fun i => decide (i ∈ T))) (hus.filter _) := fun T huT => by
        have hcons : (u :: us).filter (fun i => decide (i ∈ T)) = us.filter (fun i => decide (i ∈ T)) := by
          simp only [List.filter_cons, decide_eq_false huT, Bool.false_eq_true, ↓reduceIte]
        exact prodVarsList_congr F hcons _ _
      if huv : u = v then
        subst huv
        have hfilt_eq : us.filter (fun i => decide (i ∈ insert u S)) = us.filter (fun i => decide (i ∈ S)) :=
          List.filter_congr fun x hx => by have hxu : x ≠ u := fun h => hu_nin (h ▸ hx); simp [hxu]
        have hrhs : prodVarsList F ((u :: us).filter (fun i => decide (i ∈ insert u S))) (hl.filter _) =
            SynMultilinearForm.disjMul (.var u) R (by simp [hu_nin_R]) := by
          rw [hcons_filt (insert u S) (Finset.mem_insert_self u S)]
          exact SynMultilinearForm.ext_raw (congrArg (RawMLFormula.mul (.var u))
            (congrArg (fun x => x.form.raw) (prodVarsList_congr F hfilt_eq _ _)))
        rw [hrhs]; by_cases huS : u ∈ S
        · rw [hcons_filt S huS]
          have hd1 : Disjoint (SynMultilinearForm.one : SynMultilinearForm F n).vars R.vars := by simp
          have hd2 : Disjoint (SynMultilinearForm.var u : SynMultilinearForm F n).vars
              (SynMultilinearForm.disjMul .one R hd1).vars := by simpa using hu_nin_R
          have hmul_eq : SynMultilinearForm.mulVarML u (.disjMul (.var u) R (by simp [hu_nin_R])) =
              SynMultilinearForm.disjMul (.var u) (.disjMul .one R hd1) hd2 := SynMultilinearForm.ext_raw (by
            have hRr : R.form.raw.substConst u 1 = R.form.raw := congrArg (fun x => x.form.raw) (hR_sub u hu_nin_R)
            simp [SynMultilinearForm.mulVarML, SynMultilinearForm.disjMul, SynMultilinearForm.substConst,
              SynMultilinearForm.var, SynMultilinearForm.one, SynMultilinearForm.const, RawMLFormula.substConst, hRr])
          rw [hmul_eq]
          exact (HasBoundedMLEq.congrDisjMul _ _ (.refl (.var u))
            (HasBoundedMLEq.ofProof (SynMLEqProof.oneMul R))).of_le
            (by simp only [SynMLEqProof.oneMul, SynMLEqProof.size, List.length_cons]; omega)
        · rw [hcons_nfilt S huS]
          have hmul_eq : SynMultilinearForm.mulVarML u R = SynMultilinearForm.disjMul (.var u) R (by simp [hu_nin_R]) :=
            SynMultilinearForm.ext_raw (by
              have hRr : R.form.raw.substConst u 1 = R.form.raw := congrArg (fun x => x.form.raw) (hR_sub u hu_nin_R)
              simp [SynMultilinearForm.mulVarML, SynMultilinearForm.disjMul, SynMultilinearForm.substConst, hRr])
          rw [hmul_eq]; exact (HasBoundedMLEq.refl _).of_le (by simp)
      else
        have hv_us : v ∈ us := (List.mem_cons.mp hv).resolve_left (Ne.symm huv)
        have hih := mulVarFilterList_bounded F v S us hus hv_us
        let R_ins := prodVarsList F (us.filter (fun i => decide (i ∈ insert v S))) (hus.filter _)
        by_cases huS : u ∈ S
        · rw [hcons_filt S huS, hcons_filt (insert v S) (Finset.mem_insert_of_mem huS)]
          have hu_sub : u ∉ (R.substConst v 1).vars := fun hm =>
            hu_nin_R (Finset.erase_subset v R.vars (R.vars_substConst_subset v 1 hm))
          have hv_sub : v ∉ (R.substConst v 1).vars := R.notMem_vars_substConst v 1
          have hd_u_sub : Disjoint (SynMultilinearForm.var u : SynMultilinearForm F n).vars
              (R.substConst v 1).vars := by simp [hu_sub]
          have hd_v_u : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars
              (SynMultilinearForm.disjMul (.var u) (R.substConst v 1) hd_u_sub).vars := by
            rw [SynMultilinearForm.vars_var, SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_var,
              Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
            rintro (rfl | hm) <;> [exact huv rfl; exact hv_sub hm]
          have hmul_eq : SynMultilinearForm.mulVarML v (.disjMul (.var u) R (by simp [hu_nin_R])) =
              SynMultilinearForm.disjMul (.var v) (.disjMul (.var u) (R.substConst v 1) hd_u_sub) hd_v_u :=
            SynMultilinearForm.ext_raw (by
              simp [SynMultilinearForm.mulVarML, SynMultilinearForm.disjMul, SynMultilinearForm.substConst,
                SynMultilinearForm.var, RawMLFormula.substConst, huv])
          rw [hmul_eq]
          have hswap := swap_var_mul_left v u (R.substConst v 1) (Ne.symm huv) hv_sub hu_sub
          have hd_u_mv : Disjoint (SynMultilinearForm.var u : SynMultilinearForm F n).vars
              (SynMultilinearForm.mulVarML v R).vars := by
            rw [SynMultilinearForm.mulVarML, SynMultilinearForm.vars_var, SynMultilinearForm.vars_disjMul,
              SynMultilinearForm.vars_var, Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
            rintro (rfl | hm) <;> [exact huv rfl; exact hu_sub hm]
          have hd_u_Rins : Disjoint (SynMultilinearForm.var u : SynMultilinearForm F n).vars R_ins.vars := by
            rw [SynMultilinearForm.vars_var, Finset.disjoint_singleton_left, prodVarsList_vars]
            simp only [List.mem_toFinset, List.mem_filter]; exact fun h => hu_nin h.1
          exact (hswap.trans (HasBoundedMLEq.congrDisjMul hd_u_mv hd_u_Rins (.refl (.var u)) hih)).of_le
            (by dsimp only [List.length_cons]; omega)
        · rw [hcons_nfilt S huS, hcons_nfilt (insert v S) (by simp [huv, huS])]
          exact hih.of_le (by dsimp only [List.length_cons]; omega)

/-- Bounded-size rewrite `mulVarML v (monoMLForm F S) ≡ monoMLForm F (insert v S)` in `≤ 14*n + 6` steps. -/
theorem mulVarML_monoMLForm_bounded (F : Type) [CommRing F] {n : Nat}
    (v : Fin n) (S : Finset (Fin n)) :
    HasBoundedMLEq F (14 * n + 6) (.mulVarML v (monoMLForm F S)) (monoMLForm F (insert v S)) := by
  have h := mulVarFilterList_bounded F v S (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange v)
  simpa only [List.length_finRange, monoMLForm, monoVarsOf, monoVarsOf_nodup] using h

/-- Right-associated syntactic multilinear sum of `(monomialSet, coeff)` terms. -/
def sumTermsML (F : Type) [CommRing F] {n : Nat} : List (Finset (Fin n) × F) → SynMultilinearForm F n
  | [] => .zero
  | (S, c) :: rest => .add (.smul c (monoMLForm F S)) (sumTermsML F rest)

/-- Syntactic formula size bound for `sumTermsML F ts`. -/
theorem sumTermsML_size_le (F : Type) [CommRing F] {n : Nat} :
    ∀ ts : List (Finset (Fin n) × F), (sumTermsML F ts).size ≤ (2 * n + 3) * ts.length + 1
  | [] => by simp [sumTermsML]
  | (S, c) :: rest => by
      have ih := sumTermsML_size_le F rest; have hS := (monoMLForm_vars_and_size F S).2
      dsimp only [sumTermsML, List.length_cons]
      rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul, Nat.mul_succ]; omega

/-- Syntactic variable set of `sumTermsML F ts` is contained in the union of its monomial sets. -/
theorem sumTermsML_vars_subset (F : Type) [CommRing F] {n : Nat} :
    ∀ {ts : List (Finset (Fin n) × F)} {U : Finset (Fin n)}, (∀ p ∈ ts, p.1 ⊆ U) → (sumTermsML F ts).vars ⊆ U
  | [], _, _ => by simp [sumTermsML]
  | (S, c) :: rest, U, hU => by
      dsimp only [sumTermsML]
      rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul, (monoMLForm_vars_and_size F S).1]
      exact Finset.union_subset (hU (S, c) List.mem_cons_self)
        (sumTermsML_vars_subset F fun p hp => hU p (List.mem_cons_of_mem _ hp))

private def coeffSum {F : Type} [CommRing F] {n : Nat}
    (ts : List (Finset (Fin n) × F)) (S : Finset (Fin n)) : F :=
  ((ts.filter fun p => decide (p.1 = S)).map Prod.snd).sum

private theorem sumTermsML_toMvPoly_coeff (F : Type) [CommRing F] {n : Nat} :
    ∀ (ts : List (Finset (Fin n) × F)) (S : Finset (Fin n)),
      (sumTermsML F ts).toMvPoly.coeff (finsetToMono S) = coeffSum ts S
  | [], S => by dsimp only [sumTermsML, coeffSum]; simp [SynMultilinearForm.toMvPoly_eq_evalRing]
  | (T, c) :: rest, S => by
      dsimp only [sumTermsML, coeffSum]
      rw [SynMultilinearForm.toMvPoly_eq_evalRing, SynMultilinearForm.evalRing_add,
        SynMultilinearForm.evalRing_smul, ← SynMultilinearForm.toMvPoly_eq_evalRing,
        ← SynMultilinearForm.toMvPoly_eq_evalRing, monoMLForm_toMvPoly,
        MvPolynomial.C_mul_monomial, mul_one]
      have hadd : (MvPolynomial.monomial (finsetToMono T) c + (sumTermsML F rest).toMvPoly).coeff
          (finsetToMono S) =
          (MvPolynomial.monomial (finsetToMono T) c).coeff (finsetToMono S) +
            (sumTermsML F rest).toMvPoly.coeff (finsetToMono S) :=
        DFunLike.congr_fun
          (AddMonoidAlgebra.coeff_add (MvPolynomial.monomial (finsetToMono T) c) (sumTermsML F rest).toMvPoly)
          (finsetToMono S)
      rw [hadd, MvPolynomial.coeff_monomial, sumTermsML_toMvPoly_coeff F rest S, List.filter_cons]
      by_cases hTS : T = S
      · subst hTS; simp [coeffSum]
      · have hne : finsetToMono T ≠ finsetToMono S := fun h => hTS (finsetToMono_injective h)
        simp [hTS, hne, coeffSum]

private theorem extractTerm_bounded (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    ∀ ts : List (Finset (Fin n) × F), HasBoundedMLEq F (14 * ts.length + 6)
      (sumTermsML F ts) (.add (.smul (coeffSum ts S) (monoMLForm F S))
        (sumTermsML F (ts.filter fun p => decide (p.1 ≠ S))))
  | [] => ⟨.symm (.trans (.congrAdd (.zeroSmul (monoMLForm F S)) (.refl .zero)) (.zeroAdd .zero)),
      by simp [SynMLEqProof.size]⟩
  | (T, c) :: rest => by
      have ih := extractTerm_bounded F S rest
      let rem := sumTermsML F (rest.filter fun p => decide (p.1 ≠ S)); let cRest := coeffSum rest S
      if hTS : T = S then
        subst hTS
        have hstep2 : HasBoundedMLEq F 7 (.add (.smul c (monoMLForm F T)) (.add (.smul cRest (monoMLForm F T)) rem))
            (.add (.smul (c + cRest) (monoMLForm F T)) rem) :=
          ⟨.trans (.symm (.addAssoc _ _ _)) (.congrAdd (.symm (.addSmul c cRest (monoMLForm F T))) (.refl rem)),
            by simp [SynMLEqProof.size]⟩
        rw [show coeffSum ((T, c) :: rest) T = c + cRest by simp [coeffSum, cRest],
          show (((T, c) :: rest).filter fun p => decide (p.1 ≠ T)) = (rest.filter fun p => decide (p.1 ≠ T)) by simp]
        exact ((HasBoundedMLEq.congrAdd (.refl _) ih).trans hstep2).of_le (by dsimp only [List.length_cons]; omega)
      else
        have hstep2 : HasBoundedMLEq F 8 (.add (.smul c (monoMLForm F T)) (.add (.smul cRest (monoMLForm F S)) rem))
            (.add (.smul cRest (monoMLForm F S)) (.add (.smul c (monoMLForm F T)) rem)) :=
          ⟨.trans (.symm (.addAssoc _ _ _)) (.trans (.congrAdd (.addComm _ _) (.refl rem)) (.addAssoc _ _ _)),
            by simp [SynMLEqProof.size]⟩
        rw [show coeffSum ((T, c) :: rest) S = cRest by simp [coeffSum, cRest, hTS],
          show (((T, c) :: rest).filter fun p => decide (p.1 ≠ S)) =
            (T, c) :: (rest.filter fun p => decide (p.1 ≠ S)) by simp [hTS]]
        exact ((HasBoundedMLEq.congrAdd (.refl _) ih).trans hstep2).of_le (by dsimp only [List.length_cons]; omega)

private theorem sumTermsML_equiv_on_keys (F : Type) [CommRing F] {n : Nat} :
    ∀ (ks : List (Finset (Fin n))) (ts₁ ts₂ : List (Finset (Fin n) × F)),
      (∀ p ∈ ts₁, p.1 ∈ ks) → (∀ p ∈ ts₂, p.1 ∈ ks) → (∀ S : Finset (Fin n), coeffSum ts₁ S = coeffSum ts₂ S) →
      HasBoundedMLEq F ((ks.length + 1) * (28 * (ts₁.length + ts₂.length) + 20)) (sumTermsML F ts₁) (sumTermsML F ts₂)
  | [], ts₁, ts₂, h1, h2, _ => by
      have ht1 : ts₁ = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => nomatch h1 p hp
      have ht2 : ts₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => nomatch h2 p hp
      subst ht1; subst ht2; exact (HasBoundedMLEq.refl _).of_le (by simp)
  | S :: ks, ts₁, ts₂, h1, h2, hcoeff => by
      let ts₁' := ts₁.filter fun p => decide (p.1 ≠ S); let ts₂' := ts₂.filter fun p => decide (p.1 ≠ S)
      have hsub : ∀ {ts : List (Finset (Fin n) × F)}, (∀ p ∈ ts, p.1 ∈ S :: ks) →
          ∀ p ∈ ts.filter fun p => decide (p.1 ≠ S), p.1 ∈ ks := fun h p hp => by
        obtain ⟨hm, hne⟩ := List.mem_filter.mp hp
        exact (List.mem_cons.mp (h p hm)).resolve_left (of_decide_eq_true hne)
      have hcoeff' : ∀ T : Finset (Fin n), coeffSum ts₁' T = coeffSum ts₂' T := fun T => by
        dsimp only [coeffSum, ts₁', ts₂']; rw [List.filter_filter, List.filter_filter]
        by_cases hTS : T = S
        · subst hTS; rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp, List.filter_eq_nil_iff.mpr fun _ _ => by simp]
        · have heq : (fun x : Finset (Fin n) × F => decide (x.1 = T) && decide (x.1 ≠ S)) =
              (fun x => decide (x.1 = T)) := funext fun x => by by_cases hx : x.1 = T <;> simp [hx, hTS]
          rw [heq]; exact hcoeff T
      have hex1 := extractTerm_bounded F S ts₁; rw [hcoeff S] at hex1
      have hcomb := (hex1.trans (HasBoundedMLEq.congrAdd (.refl _)
        (sumTermsML_equiv_on_keys F ks ts₁' ts₂' (hsub h1) (hsub h2) hcoeff'))).trans
        (extractTerm_bounded F S ts₂).symm
      refine hcomb.of_le ?_
      have hl1 : ts₁'.length ≤ ts₁.length := List.length_filter_le _ _
      have hl2 : ts₂'.length ≤ ts₂.length := List.length_filter_le _ _
      have hih := Nat.mul_le_mul_left (ks.length + 1) (show 28 * (ts₁'.length + ts₂'.length) + 20 ≤
        28 * (ts₁.length + ts₂.length) + 20 by omega)
      dsimp only [List.length_cons]; nlinarith

/-- **Completeness of `SynMLEqProof` on Squarefree Monomial Sums (`sumTermsML_equiv_of_toMvPoly_eq`):**
Whenever `(sumTermsML F ts₁).toMvPoly = (sumTermsML F ts₂).toMvPoly`, there exists a syntactic
multilinear ring equivalence between `sumTermsML F ts₁` and `sumTermsML F ts₂` of size
at most `32 * (ts₁.length + ts₂.length + 1) ^ 2`. -/
theorem sumTermsML_equiv_of_toMvPoly_eq (F : Type) [CommRing F] {n : Nat} (ts₁ ts₂ : List (Finset (Fin n) × F))
    (heq : (sumTermsML F ts₁).toMvPoly = (sumTermsML F ts₂).toMvPoly) :
    HasBoundedMLEq F (32 * (ts₁.length + ts₂.length + 1) ^ 2) (sumTermsML F ts₁) (sumTermsML F ts₂) := by
  let ks := ts₁.map Prod.fst ++ ts₂.map Prod.fst
  have h1 : ∀ p ∈ ts₁, p.1 ∈ ks := fun p hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  have h2 : ∀ p ∈ ts₂, p.1 ∈ ks := fun p hp => List.mem_append_right _ (List.mem_map_of_mem hp)
  have hcoeff : ∀ S : Finset (Fin n), coeffSum ts₁ S = coeffSum ts₂ S := fun S => by
    rw [← sumTermsML_toMvPoly_coeff F ts₁ S, ← sumTermsML_toMvPoly_coeff F ts₂ S, heq]
  refine (sumTermsML_equiv_on_keys F ks ts₁ ts₂ h1 h2 hcoeff).of_le ?_
  have hkl : ks.length = ts₁.length + ts₂.length := by simp [ks]
  rw [hkl]; nlinarith

/-! ### Part 4B.2: Polynomial Simulations of `PC_F` and `NS_F` -/

private theorem hasBoundedMLEq_castEq {F : Type} [CommRing F] {n B : Nat} {a a' b b' : SynMultilinearForm F n}
    (ha : a = a') (hb : b = b') (h : HasBoundedMLEq F B a b) : HasBoundedMLEq F B a' b' :=
  let ⟨p, hp⟩ := h; ⟨p.castEq ha hb, by rw [SynMLEqProof.size_castEq]; exact hp⟩

/-- Extract `(μ.support, p.coeff μ)` across `p.support.toList`. -/
noncomputable def mvPolyToTerms {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    List (Finset (Fin n) × F) :=
  p.support.toList.map fun μ => (μ.support, p.coeff μ)

private theorem mvPolyToTerms_length {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    (mvPolyToTerms p).length = polySize p := by dsimp only [mvPolyToTerms, polySize]; simp

@[simp] private theorem mvPolyToTerms_zero {F : Type} [CommRing F] {n : Nat} :
    mvPolyToTerms (0 : MvPolynomial (Fin n) F) = [] := by simp [mvPolyToTerms]

private theorem sumTermsML_toMvPoly_eq_sum (F : Type) [CommRing F] {n : Nat} :
    ∀ ts : List (Finset (Fin n) × F),
      (sumTermsML F ts).toMvPoly = (ts.map fun p => MvPolynomial.monomial (finsetToMono p.1) p.2).sum
  | [] => by simp [sumTermsML, SynMultilinearForm.toMvPoly_eq_evalRing]
  | (S, c) :: rest => by
      have hsub : (sumTermsML F ((S, c) :: rest)).toMvPoly =
          MvPolynomial.monomial (finsetToMono S) c + (sumTermsML F rest).toMvPoly := by
        dsimp only [sumTermsML]
        rw [SynMultilinearForm.toMvPoly_eq_evalRing, SynMultilinearForm.evalRing_add,
          SynMultilinearForm.evalRing_smul, ← SynMultilinearForm.toMvPoly_eq_evalRing,
          ← SynMultilinearForm.toMvPoly_eq_evalRing, monoMLForm_toMvPoly, MvPolynomial.C_mul_monomial, mul_one]
      rw [hsub, sumTermsML_toMvPoly_eq_sum F rest, List.map_cons, List.sum_cons]

private theorem finsetToMono_support_of_le_one {n : Nat} {μ : Fin n →₀ Nat} (h : ∀ i, μ i ≤ 1) :
    finsetToMono μ.support = μ := by
  ext i; have hi := h i
  by_cases h0 : μ i = 0
  · simp [finsetToMono_apply, h0]
  · have h1 : μ i = 1 := by omega
    simp [finsetToMono_apply, h1]

private theorem mlPoly_supp_le_one {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F)
    {τ : Fin n →₀ Nat} (hτ : τ ∈ (mlPoly p).support) : ∀ i, τ i ≤ 1 := by
  rw [AlgebraicProofCore.mlPoly_eq_sum] at hτ
  rcases Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ) with ⟨μ, _, hτ'⟩
  have hτ_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
  subst hτ_eq; exact AlgebraicProofCore.clampMono_le_one μ

private theorem finset_toList_sum_eq {α M : Type} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  dsimp only [Finset.toList]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl

private theorem sumTermsML_mvPolyToTerms_mlPoly (F : Type) [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    (sumTermsML F (mvPolyToTerms (mlPoly p))).toMvPoly = mlPoly p := by
  rw [sumTermsML_toMvPoly_eq_sum, mvPolyToTerms, List.map_map, finset_toList_sum_eq]
  conv_rhs => rw [MvPolynomial.as_sum (mlPoly p)]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  dsimp only [Function.comp_def]; rw [finsetToMono_support_of_le_one (mlPoly_supp_le_one p hτ)]

private theorem mlPoly_sumTermsML (F : Type) [CommRing F] {n : Nat} (ts : List (Finset (Fin n) × F)) :
    mlPoly (sumTermsML F ts).toMvPoly = (sumTermsML F ts).toMvPoly := by
  rw [sumTermsML_toMvPoly_eq_sum]; induction ts with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨S, c⟩; rw [List.map_cons, List.sum_cons, mlPoly_add, mlPoly_monomial, ih]
      have hclamp : clampMono (finsetToMono S) = finsetToMono S := by
        ext i; by_cases hi : i ∈ S <;> simp [AlgebraicProofCore.clampMono_apply, finsetToMono_apply, hi]
      rw [hclamp]

private theorem smulSumTerms_bounded (F : Type) [CommRing F] {n : Nat} (a : F) :
    ∀ ts : List (Finset (Fin n) × F), HasBoundedMLEq F (12 * ts.length + 5)
      (.smul a (sumTermsML F ts)) (sumTermsML F (ts.map fun p => (p.1, a * p.2)))
  | [] => by
      refine (hasBoundedMLEq_castEq rfl (by change SynMultilinearForm.const (a * 0) = .zero; rw [mul_zero]; rfl)
        (HasBoundedMLEq.ofProof (SynMLEqProof.constSmul a (0 : F)))).of_le ?_
      dsimp [SynMLEqProof.size]; omega
  | (S, c) :: rest => by
      have h1 := HasBoundedMLEq.ofProof (SynMLEqProof.smulAdd a (.smul c (monoMLForm F S)) (sumTermsML F rest))
      have h2 := HasBoundedMLEq.ofProof (SynMLEqProof.smulSmul a c (monoMLForm F S))
      refine (h1.trans (h2.congrAdd (smulSumTerms_bounded F a rest))).of_le ?_
      dsimp only [SynMLEqProof.size, List.length_cons]; omega

private theorem appendSumTerms_bounded (F : Type) [CommRing F] {n : Nat} :
    ∀ ts₁ ts₂ : List (Finset (Fin n) × F), HasBoundedMLEq F (8 * ts₁.length + 5)
      (.add (sumTermsML F ts₁) (sumTermsML F ts₂)) (sumTermsML F (ts₁ ++ ts₂))
  | [], ts₂ => (HasBoundedMLEq.ofProof (.zeroAdd (sumTermsML F ts₂))).of_le (by dsimp [SynMLEqProof.size]; omega)
  | (S, c) :: rest, ts₂ => by
      have h1 := HasBoundedMLEq.ofProof
        (SynMLEqProof.addAssoc (.smul c (monoMLForm F S)) (sumTermsML F rest) (sumTermsML F ts₂))
      refine (h1.trans ((HasBoundedMLEq.refl _).congrAdd (appendSumTerms_bounded F rest ts₂))).of_le ?_
      dsimp only [SynMLEqProof.size, List.length_cons]; omega

private theorem mulVarML_sumTermsML_bounded (F : Type) [CommRing F] {n : Nat} (v : Fin n) :
    ∀ ts : List (Finset (Fin n) × F), HasBoundedMLEq F ((14 * n + 35) * (ts.length + 1))
      (SynMultilinearForm.mulVarML v (sumTermsML F ts)) (sumTermsML F (ts.map fun p => (insert v p.1, p.2)))
  | [] => by
      have hm : SynMultilinearForm.mulVarML v (sumTermsML F []) =
          SynMultilinearForm.disjMul (.var v) (.zero : SynMultilinearForm F n) (by simp) :=
        SynMultilinearForm.ext_raw rfl
      refine (hasBoundedMLEq_castEq hm.symm rfl (HasBoundedMLEq.ofProof (SynMLEqProof.mulZero (.var v)))).of_le ?_
      dsimp [SynMLEqProof.mulZero, SynMLEqProof.zeroMul, SynMLEqProof.size]; omega
  | (S, c) :: rest => by
      let a : SynMultilinearForm F n := .smul c (monoMLForm F S); let b : SynMultilinearForm F n := sumTermsML F rest
      have hva : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars (a.substConst v 1).vars :=
        Finset.disjoint_singleton_left.mpr (a.form.raw.notMem_vars_substConst v 1)
      have hvb : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars (b.substConst v 1).vars :=
        Finset.disjoint_singleton_left.mpr (b.form.raw.notMem_vars_substConst v 1)
      have hvab : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars
          ((a.substConst v 1).add (b.substConst v 1)).vars := Finset.disjoint_union_right.mpr ⟨hva, hvb⟩
      have hm_eq : SynMultilinearForm.mulVarML v (sumTermsML F ((S, c) :: rest)) =
          .disjMul (.var v) (.add (a.substConst v 1) (b.substConst v 1)) hvab := SynMultilinearForm.ext_raw rfl
      have hdist := hasBoundedMLEq_castEq hm_eq.symm rfl (HasBoundedMLEq.ofProof
        (SynMLEqProof.leftDistrib (.var v) (a.substConst v 1) (b.substConst v 1) hva hvb hvab))
      have hvm : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F n).vars
          ((monoMLForm F S).substConst v 1).vars :=
        Finset.disjoint_singleton_left.mpr ((monoMLForm F S).form.raw.notMem_vars_substConst v 1)
      have ha_eq : SynMultilinearForm.disjMul (.var v) (a.substConst v 1) hva =
          .disjMul (.var v) (.smul c ((monoMLForm F S).substConst v 1)) (by simpa using hvm) :=
        SynMultilinearForm.ext_raw rfl
      have hmul_eq : SynMultilinearForm.mulVarML v (monoMLForm F S) =
          .disjMul (.var v) ((monoMLForm F S).substConst v 1) hvm := SynMultilinearForm.ext_raw rfl
      have hsm := hasBoundedMLEq_castEq ha_eq.symm (congrArg (.smul c) hmul_eq.symm)
        (HasBoundedMLEq.ofProof (SynMLEqProof.smulMulRight c (.var v) ((monoMLForm F S).substConst v 1) hvm))
      have hleft := hsm.trans (HasBoundedMLEq.congrSmul c (mulVarML_monoMLForm_bounded F v S))
      have hrb_eq : SynMultilinearForm.disjMul (.var v) (b.substConst v 1) hvb = SynMultilinearForm.mulVarML v b :=
        SynMultilinearForm.ext_raw rfl
      have hright := hasBoundedMLEq_castEq hrb_eq.symm rfl (mulVarML_sumTermsML_bounded F v rest)
      refine (hdist.trans (hleft.congrAdd hright)).of_le ?_
      dsimp only [SynMLEqProof.smulMulRight, SynMLEqProof.smulMulLeft, SynMLEqProof.size, List.length_cons]; nlinarith

private def expandClauseTerms {F : Type} [CommRing F] {n : Nat} :
    List (Lit n) → List (Finset (Fin n) × F)
  | [] => [(∅, 1)]
  | l :: ls =>
      let rest := expandClauseTerms ls
      if l.sign then rest ++ rest.map (fun p => (insert l.var p.1, -p.2))
      else rest.map (fun p => (insert l.var p.1, p.2))

private theorem expandClauseTerms_props {F : Type} [CommRing F] {n : Nat} :
    ∀ (ls : List (Lit n)), (ls.map Lit.var).Nodup →
      ((expandClauseTerms (F := F) ls).map Prod.fst).Nodup ∧
      (∀ p ∈ expandClauseTerms (F := F) ls, p.1 ⊆ (ls.map Lit.var).toFinset ∧ (p.2 = 1 ∨ p.2 = -1))
  | [], _ => ⟨List.nodup_singleton _, fun p hp => by
      rcases List.mem_singleton.mp hp with rfl; exact ⟨Finset.empty_subset _, Or.inl rfl⟩⟩
  | l :: ls, hnd => by
      obtain ⟨hnin, hls⟩ := List.nodup_cons.mp hnd
      obtain ⟨hnd_rest, hsub_rest⟩ := expandClauseTerms_props (F := F) ls hls
      have hnm : ∀ p ∈ expandClauseTerms (F := F) ls, l.var ∉ p.1 := fun p hp hv =>
        hnin (List.mem_toFinset.mp ((hsub_rest p hp).1 hv))
      have hinj : ∀ {p q : Finset (Fin n) × F}, p ∈ expandClauseTerms (F := F) ls →
          q ∈ expandClauseTerms (F := F) ls → insert l.var p.1 = insert l.var q.1 → p.1 = q.1 := by
        intro p q hp hq heq; ext u
        by_cases huv : u = l.var
        · subst huv; simp [hnm p hp, hnm q hq]
        · simpa [Finset.mem_insert, huv] using congrArg (fun S => u ∈ S) heq
      have hmap_nd : ∀ {g : Finset (Fin n) × F → Finset (Fin n) × F},
          (∀ p ∈ expandClauseTerms (F := F) ls, (g p).1 = insert l.var p.1) →
          (((expandClauseTerms (F := F) ls).map g).map Prod.fst).Nodup := fun {g} hg => by
        have heq_map : ((expandClauseTerms (F := F) ls).map g).map Prod.fst =
            ((expandClauseTerms (F := F) ls).map Prod.fst).map (insert l.var) := by
          rw [List.map_map, List.map_map]; exact List.map_congr_left fun p hp => hg p hp
        rw [heq_map, List.nodup_map_iff_inj_on hnd_rest]
        intro S₁ hS₁ S₂ hS₂ heq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS₁; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hS₂
        exact hinj hp hq heq
      dsimp only [expandClauseTerms]; by_cases hs : l.sign = true
      · simp only [hs, ↓reduceIte]
        have hmap_nd' := hmap_nd (g := fun p => (insert l.var p.1, -p.2)) (fun _ _ => rfl)
        refine ⟨?_, fun p hp => ?_⟩
        · rw [List.map_append]; refine List.nodup_append.mpr ⟨hnd_rest, hmap_nd', ?_⟩
          intro S₁ hS₁ S₂ hS₂ hne; subst hne
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hS₁; obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hS₂
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb; exact hnm a ha (hbeq ▸ Finset.mem_insert_self l.var q.1)
        · rcases List.mem_append.mp hp with hp1 | hp2
          · exact ⟨Finset.Subset.trans (hsub_rest p hp1).1 (fun u hu => by simp [hu]), (hsub_rest p hp1).2⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
            refine ⟨Finset.insert_subset_iff.mpr ⟨by simp, Finset.Subset.trans (hsub_rest q hq).1
              (fun u hu => by simp [hu])⟩, ?_⟩
            rcases (hsub_rest q hq).2 with h1 | h1 <;> simp [h1]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hmap_nd (fun _ _ => rfl), fun p hp => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ⟨Finset.insert_subset_iff.mpr ⟨by simp, Finset.Subset.trans (hsub_rest q hq).1
          (fun u hu => by simp [hu])⟩, (hsub_rest q hq).2⟩

private theorem coeffSum_eq_of_nodup {F : Type} [CommRing F] {n : Nat} :
    ∀ {ts : List (Finset (Fin n) × F)}, (ts.map Prod.fst).Nodup → ∀ p ∈ ts, coeffSum ts p.1 = p.2
  | [], _, _, hp => nomatch hp
  | a :: as, hnd, p, hp => by
      obtain ⟨hanin, has⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hp with hpe | hp'
      · subst hpe
        have hflt : as.filter (fun q => decide (q.1 = p.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun q hq heq => by
            rw [← of_decide_eq_true heq] at hanin; exact hanin (List.mem_map_of_mem (f := Prod.fst) hq)
        simp [coeffSum, hflt]
      · have hne : a.1 ≠ p.1 := fun heq => hanin (heq.symm ▸ List.mem_map_of_mem hp')
        simpa [coeffSum, List.filter_cons, hne] using coeffSum_eq_of_nodup has p hp'

private theorem expandClauseTerms_length_le_polySize (F : Type) [CommRing F] [Nontrivial F]
    {n : Nat} (ls : List (Lit n)) (hnd : (ls.map Lit.var).Nodup) :
    (expandClauseTerms (F := F) ls).length ≤ polySize (sumTermsML F (expandClauseTerms (F := F) ls)).toMvPoly := by
  obtain ⟨hkeys_nd, hprops⟩ := expandClauseTerms_props (F := F) ls hnd
  let ts := expandClauseTerms (F := F) ls; let monos := ts.map (fun p => finsetToMono p.1)
  have hmonos_nd : monos.Nodup := by
    change (List.map (finsetToMono ∘ Prod.fst) ts).Nodup; rw [← List.map_map]; exact hkeys_nd.map finsetToMono_injective
  have hsub : monos.toFinset ⊆ (sumTermsML F ts).toMvPoly.support := by
    intro μ hμ; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hμ)
    rw [MvPolynomial.mem_support_iff, sumTermsML_toMvPoly_coeff, coeffSum_eq_of_nodup hkeys_nd p hp]
    rcases (hprops p hp).2 with h1 | h1 <;> [exact h1 ▸ one_ne_zero; exact h1 ▸ neg_ne_zero.mpr one_ne_zero]
  calc ts.length = monos.length := by simp [monos]
    _ = monos.toFinset.card := (List.toFinset_card_of_nodup hmonos_nd).symm
    _ ≤ (sumTermsML F ts).toMvPoly.support.card := Finset.card_le_card hsub

private theorem prodLitMLForms_equiv_expandClauseTerms (F : Type) [CommRing F] {n : Nat} :
    ∀ (ls : List (Lit n)) (hnd : (ls.map Lit.var).Nodup),
      HasBoundedMLEq F ((ls.length + 1) * (14 * n + 90) * ((expandClauseTerms (F := F) ls).length + 1))
        (prodLitMLForms F ls hnd) (sumTermsML F (expandClauseTerms (F := F) ls))
  | [], hnd => by
      have hp0 : prodLitMLForms F [] hnd = .one := rfl
      have h1 : SynMultilinearForm.add (.smul (1 : F) .one) (.zero : SynMultilinearForm F n) =
          sumTermsML F [(∅, 1)] := by
        apply SynMultilinearForm.ext_raw; dsimp only [sumTermsML, monoMLForm, prodVarsList]
        have hm0 : monoVarsOf (∅ : Finset (Fin n)) = [] := by simp [monoVarsOf]
        generalize monoVarsOf_nodup (∅ : Finset (Fin n)) = hnd_v
        generalize hvs : monoVarsOf (∅ : Finset (Fin n)) = vs at hnd_v ⊢; rw [hm0] at hvs; subst hvs; rfl
      refine (hasBoundedMLEq_castEq hp0.symm h1 (HasBoundedMLEq.ofProof
        ((SynMLEqProof.oneSmul (.one : SynMultilinearForm F n)).symm.trans
          (SynMLEqProof.addZero (.smul (1 : F) .one)).symm))).of_le
        (by dsimp [SynMLEqProof.addZero, SynMLEqProof.size, expandClauseTerms]; omega)
  | l :: ls, hnd => by
      obtain ⟨hnin, hls⟩ := List.nodup_cons.mp hnd; let rest := expandClauseTerms (F := F) ls
      have hrest_nv : l.var ∉ (sumTermsML F rest).vars := fun hv => hnin (List.mem_toFinset.mp
        (sumTermsML_vars_subset F (fun p hp => ((expandClauseTerms_props (F := F) ls hls).2 p hp).1) hv))
      have hdp : Disjoint (litMLForm F l).vars (prodLitMLForms F ls hls).vars :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 hu1); subst this
          exact hnin (List.mem_toFinset.mp ((prodLitMLForms_vars_and_size F ls hls).1 hu2))
      have hds : Disjoint (litMLForm F l).vars (sumTermsML F rest).vars := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        have := Finset.mem_singleton.mp ((litMLForm_vars_and_size F l).1 hu1); subst this; exact hrest_nv hu2
      have hlift := hasBoundedMLEq_castEq (SynMultilinearForm.ext_raw rfl :
        .disjMul (litMLForm F l) (prodLitMLForms F ls hls) hdp = prodLitMLForms F (l :: ls) hnd) rfl
        (HasBoundedMLEq.congrDisjMul hdp hds (HasBoundedMLEq.refl _) (prodLitMLForms_equiv_expandClauseTerms F ls hls))
      have hdnv : Disjoint (.var l.var : SynMultilinearForm F n).vars (sumTermsML F rest).vars :=
        Finset.disjoint_singleton_left.mpr hrest_nv
      have hmv := hasBoundedMLEq_castEq (SynMultilinearForm.ext_raw (by
        change RawMLFormula.mul (.var l.var) (sumTermsML F rest).form.raw =
          RawMLFormula.mul (.var l.var) ((sumTermsML F rest).form.raw.substConst l.var 1)
        rw [RawMLFormula.substConst_eq_self_of_notMem 1 hrest_nv]) :
        SynMultilinearForm.disjMul (.var l.var) (sumTermsML F rest) hdnv =
          SynMultilinearForm.mulVarML l.var (sumTermsML F rest)).symm rfl (mulVarML_sumTermsML_bounded F l.var rest)
      by_cases hs : l.sign = true
      · have hl_eq : litMLForm F l = .add .one (.smul (-1 : F) (.var l.var)) := by dsimp only [litMLForm]; rw [hs]; rfl
        have hd1 : Disjoint (.one : SynMultilinearForm F n).vars (sumTermsML F rest).vars := by simp
        have hd2 : Disjoint (SynMultilinearForm.smul (-1 : F) (.var l.var) : SynMultilinearForm F n).vars
            (sumTermsML F rest).vars := by simpa using hdnv
        have hrdist := hasBoundedMLEq_castEq (SynMultilinearForm.ext_raw (by
          change RawMLFormula.mul _ _ = RawMLFormula.mul (litMLForm F l).form.raw _; rw [hl_eq]) :
          .disjMul (.add .one (.smul (-1 : F) (.var l.var))) (sumTermsML F rest) (by simpa [hl_eq] using hds) =
          SynMultilinearForm.disjMul (litMLForm F l) (sumTermsML F rest) hds) rfl
          (HasBoundedMLEq.ofProof (SynMLEqProof.rightDistrib _ _ (sumTermsML F rest)
            hd1 hd2 (by simpa [hl_eq] using hds)))
        have hneg_map : (rest.map fun p => (insert l.var p.1, -p.2)) =
            ((rest.map fun p => (insert l.var p.1, p.2)).map fun p => (p.1, -1 * p.2)) := by simp [List.map_map]
        have hright := (HasBoundedMLEq.ofProof
            (SynMLEqProof.smulMulLeft (-1 : F) (.var l.var) (sumTermsML F rest) hdnv)).trans
          (hasBoundedMLEq_castEq rfl (congrArg (sumTermsML F) hneg_map.symm)
            ((HasBoundedMLEq.congrSmul (-1 : F) hmv).trans
              (smulSumTerms_bounded F (-1 : F) (rest.map fun p => (insert l.var p.1, p.2)))))
        have hexp_eq : expandClauseTerms (F := F) (l :: ls) = rest ++ rest.map (fun p => (insert l.var p.1, -p.2)) := by
          change (let r := expandClauseTerms ls; if l.sign then r ++ r.map _ else _) = _; rw [hs]; rfl
        have hlen_le : rest.length ≤ (expandClauseTerms (F := F) (l :: ls)).length := by
          rw [hexp_eq, List.length_append]; omega
        refine ((hlift.trans (hrdist.trans
            ((HasBoundedMLEq.ofProof (SynMLEqProof.oneMul (sumTermsML F rest))).congrAdd hright))).trans
          (hasBoundedMLEq_castEq rfl (congrArg (sumTermsML F) hexp_eq.symm)
            (appendSumTerms_bounded F rest (rest.map fun p => (insert l.var p.1, -p.2))))).of_le ?_
        dsimp [SynMLEqProof.rightDistrib, SynMLEqProof.oneMul, SynMLEqProof.size]; simp only [List.length_map]
        have hm1 := Nat.mul_le_mul_left ((ls.length + 1) * (14 * n + 90)) (Nat.succ_le_succ hlen_le)
        have hm2 := Nat.mul_le_mul_left (14 * n + 90) (Nat.succ_le_succ hlen_le); nlinarith
      · have hl_eq : litMLForm F l = .var l.var := by dsimp only [litMLForm]; simp [hs]
        have hexp_eq : expandClauseTerms (F := F) (l :: ls) = rest.map (fun p => (insert l.var p.1, p.2)) := by
          change (let r := expandClauseTerms ls; if l.sign then r ++ r.map _ else _) = _
          simp only [hs, Bool.false_eq_true, ↓reduceIte]; rfl
        refine (hasBoundedMLEq_castEq rfl (congrArg (sumTermsML F) hexp_eq.symm) (hlift.trans
          (hasBoundedMLEq_castEq (SynMultilinearForm.ext_raw (by
            change RawMLFormula.mul _ _ = RawMLFormula.mul (litMLForm F l).form.raw _; rw [hl_eq]) :
            SynMultilinearForm.disjMul (.var l.var) (sumTermsML F rest) hdnv =
              SynMultilinearForm.disjMul (litMLForm F l) (sumTermsML F rest) hds) rfl hmv))).of_le ?_
        rw [hexp_eq, List.length_map]; dsimp only [List.length_cons]; nlinarith

private theorem rawMLFormula_toMvPoly_supp_le_one {F : Type} [CommRing F] {n : Nat} :
    ∀ Φ : RawMLFormula F n, Φ.IsSyntacticMultilinear → ∀ μ ∈ Φ.toMvPoly.support, ∀ i : Fin n, μ i ≤ 1
  | .const _, _, μ, hμ, _ => by
      rw [RawMLFormula.toMvPoly_const, MvPolynomial.C_apply, MvPolynomial.mem_support_iff,
        MvPolynomial.coeff_monomial] at hμ
      split_ifs at hμ with h
      · subst h; simp
      · exact absurd rfl hμ
  | .var v, _, μ, hμ, i => by
      rw [RawMLFormula.toMvPoly_var, MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
      split_ifs at hμ with h
      · subst h; by_cases hiv : i = v <;> simp [hiv]
      · exact absurd rfl hμ
  | .smul _ a, ha, μ, hμ, i => by
      have hm : μ ∈ a.toMvPoly.support := by
        rw [RawMLFormula.toMvPoly_smul, MvPolynomial.mem_support_iff,
          ← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul, smul_eq_mul] at hμ
        exact MvPolynomial.mem_support_iff.mpr fun h0 => hμ (by simp [h0])
      exact rawMLFormula_toMvPoly_supp_le_one a ha μ hm i
  | .add a b, hab, μ, hμ, i => by
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with ha | hb
      · exact rawMLFormula_toMvPoly_supp_le_one a hab.1 μ ha i
      · exact rawMLFormula_toMvPoly_supp_le_one b hab.2 μ hb i
  | .mul a b, ⟨ha, hb, hdisj⟩, μ, hμ, i => by
      rw [RawMLFormula.toMvPoly_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hμ
      obtain ⟨⟨α, β⟩, hab, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
      have hα : α ∈ a.toMvPoly.support := MvPolynomial.mem_support_iff.mpr fun h0 => hp (by simp [h0])
      have hβ : β ∈ b.toMvPoly.support := MvPolynomial.mem_support_iff.mpr fun h0 => hp (by simp [h0])
      have hsum : α + β = μ := Finset.mem_antidiagonal.mp hab
      rw [← hsum, Finsupp.add_apply]
      have hα1 := rawMLFormula_toMvPoly_supp_le_one a ha α hα i
      have hβ1 := rawMLFormula_toMvPoly_supp_le_one b hb β hβ i
      by_cases hia : i ∈ a.vars
      · have hβ0 : β i = 0 := by
          by_contra hnz; exact Finset.disjoint_left.mp hdisj hia (RawMLFormula.toMvPoly_dependsOnlyOn b β hβ i hnz)
        omega
      · have hα0 : α i = 0 := by
          by_contra hnz; exact hia (RawMLFormula.toMvPoly_dependsOnlyOn a α hα i hnz)
        omega

private theorem eval_mlPoly_boolAssign {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (a : Fin n → Bool) :
    MvPolynomial.eval (AlgebraicProofCore.boolAssign F a) (mlPoly p) =
      MvPolynomial.eval (AlgebraicProofCore.boolAssign F a) p := by
  rw [AlgebraicProofCore.mlPoly_eq_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]; congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AlgebraicProofCore.clampMono_apply, AlgebraicProofCore.boolAssign]
  by_cases ha : a i = true <;> by_cases hμ : μ i = 0 <;> simp [ha, hμ]

/-- Formal `MvPolynomial` of `clauseMLForm F c` equals `mlPoly (clausePoly F c)`. -/
theorem clauseMLForm_toMvPoly_eq_mlPoly (F : Type) [CommRing F] [Nontrivial F] {n : Nat}
    (c : Clause n) : (clauseMLForm F c).toMvPoly = mlPoly (clausePoly F c) := by
  refine AlgebraicProofSimulations.mlPoly_eq_of_eval_bool _ _
    (rawMLFormula_toMvPoly_supp_le_one _ (clauseMLForm F c).form.multilinear)
    (fun _ hμ => mlPoly_supp_le_one (clausePoly F c) hμ) fun α => ?_
  have hba : boolAssignToRing F α = AlgebraicProofCore.boolAssign F α := rfl
  rw [← hba, ← SynMultilinearForm.eval_eq_mvPoly_eval, clauseMLForm_eval_bool, hba,
    eval_mlPoly_boolAssign, AlgebraicProofCore.eval_clausePoly]

/-- Every clause `clauseMLForm F c` rewrites syntactically to `sumTermsML F (mvPolyToTerms (mlPoly (clausePoly F c)))`
in size polynomial in `(c.length + 1) * (n + 2) * (polySize (clausePoly F c) + 1)^2`. -/
theorem clauseMLForm_equiv_sumTermsML (F : Type) [CommRing F] [Nontrivial F] {n : Nat} (c : Clause n) :
    HasBoundedMLEq F (200 * (c.length + 1) * (n + 2) * (polySize (clausePoly F c) + 1) ^ 2)
      (clauseMLForm F c) (sumTermsML F (mvPolyToTerms (mlPoly (clausePoly F c)))) := by
  let p := mlPoly (clausePoly F c); cases ht : isTautClause c with
  | true =>
      have hcl : clauseMLForm F c = .zero := by simp [clauseMLForm, ht]
      have hp0 : p = 0 := by
        dsimp only [p]; rw [← clauseMLForm_toMvPoly_eq_mlPoly, hcl]; simp [SynMultilinearForm.toMvPoly_eq_evalRing]
      have hsum0 : sumTermsML F (mvPolyToTerms p) = .zero := by simp [hp0, sumTermsML]
      refine (hasBoundedMLEq_castEq hcl.symm hsum0.symm (HasBoundedMLEq.refl .zero)).of_le ?_
      have h12 : 1 ≤ 200 * (c.length + 1) := by omega
      exact Nat.mul_pos (Nat.mul_pos h12 (by omega)) (Nat.one_le_pow _ _ (by omega))
  | false =>
      let d := dedupClauseVars c
      have hcl : clauseMLForm F c = prodLitMLForms F d (nodup_vars_dedupClauseVars c) := by simp [clauseMLForm, ht, d]
      have hp1 := prodLitMLForms_equiv_expandClauseTerms F d (nodup_vars_dedupClauseVars c)
      have heqv_poly : (sumTermsML F (expandClauseTerms d)).toMvPoly = (sumTermsML F (mvPolyToTerms p)).toMvPoly := by
        rw [← hp1.toMvPoly_eq, ← hcl, clauseMLForm_toMvPoly_eq_mlPoly, sumTermsML_mvPolyToTerms_mlPoly]
      have hp2 := sumTermsML_equiv_of_toMvPoly_eq F (expandClauseTerms d) (mvPolyToTerms p) heqv_poly
      have hcomb := hasBoundedMLEq_castEq hcl.symm rfl (hp1.trans hp2); let S := polySize (clausePoly F c)
      have hexp_le : (expandClauseTerms (F := F) d).length ≤ S := by
        have h := expandClauseTerms_length_le_polySize F d (nodup_vars_dedupClauseVars c)
        rw [← hp1.toMvPoly_eq, ← hcl, clauseMLForm_toMvPoly_eq_mlPoly] at h; exact le_trans h (polySize_mlPoly_le _)
      have hmvt_le : (mvPolyToTerms p).length ≤ S := by rw [mvPolyToTerms_length]; exact polySize_mlPoly_le _
      have hd_le : d.length ≤ c.length := length_dedupClauseVars_le c
      refine hcomb.of_le ?_
      have hs1 : (d.length + 1) * (14 * n + 90) * ((expandClauseTerms (F := F) d).length + 1) ≤
          45 * (c.length + 1) * (n + 2) * (S + 1) := by
        calc (d.length + 1) * (14 * n + 90) * ((expandClauseTerms (F := F) d).length + 1)
            ≤ (c.length + 1) * (45 * (n + 2)) * (S + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
          _ = 45 * (c.length + 1) * (n + 2) * (S + 1) := by ring
      have hs2 : 32 * ((expandClauseTerms (F := F) d).length + (mvPolyToTerms p).length + 1) ^ 2 ≤
          128 * (S + 1) ^ 2 := by
        have hadd : (expandClauseTerms (F := F) d).length + (mvPolyToTerms p).length + 1 ≤ 2 * (S + 1) := by omega
        calc 32 * ((expandClauseTerms (F := F) d).length + (mvPolyToTerms p).length + 1) ^ 2
            ≤ 32 * (2 * (S + 1)) ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hadd 2)
          _ = 128 * (S + 1) ^ 2 := by ring
      have hsq : S + 1 ≤ (S + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self (S + 1)
      have hc1 := le_trans hs1 (Nat.mul_le_mul_left (45 * (c.length + 1) * (n + 2)) hsq)
      have hcn : 1 ≤ (c.length + 1) * (n + 2) := Nat.mul_pos (by omega) (by omega)
      have hS1 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hc2 : 128 * (S + 1) ^ 2 + 1 ≤ 155 * (c.length + 1) * (n + 2) * (S + 1) ^ 2 :=
        calc 128 * (S + 1) ^ 2 + 1 ≤ 129 * (S + 1) ^ 2 := by omega
          _ ≤ 129 * ((c.length + 1) * (n + 2) * (S + 1) ^ 2) := Nat.mul_le_mul_left 129 (Nat.le_mul_of_pos_left _ hcn)
          _ = 129 * (c.length + 1) * (n + 2) * (S + 1) ^ 2 := by ring
          _ ≤ 155 * (c.length + 1) * (n + 2) * (S + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      calc (d.length + 1) * (14 * n + 90) * ((expandClauseTerms (F := F) d).length + 1) +
            32 * ((expandClauseTerms (F := F) d).length + (mvPolyToTerms p).length + 1) ^ 2 + 1
          ≤ 45 * (c.length + 1) * (n + 2) * (S + 1) ^ 2 + 155 * (c.length + 1) * (n + 2) * (S + 1) ^ 2 := by omega
        _ = 200 * (c.length + 1) * (n + 2) * (S + 1) ^ 2 := by ring

private theorem mlPoly_smul {F : Type} [CommRing F] {n : Nat} (a : F) (p : MvPolynomial (Fin n) F) :
    mlPoly (a • p) = a • mlPoly p := by
  have h1 : mlPoly (a • p) = ∑ μ ∈ p.support, MvPolynomial.monomial (clampMono μ) ((a • p).coeff μ) := by
    dsimp only [mlPoly]
    refine Finset.sum_subset (fun μ hμ => by
      rw [MvPolynomial.mem_support_iff] at hμ ⊢; intro h0; apply hμ; rw [MvPolynomial.coeff_smul, h0, smul_zero]) ?_
    intro μ _ hnot; rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
  rw [h1, AlgebraicProofCore.mlPoly_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, ← MvPolynomial.C_mul_monomial, MvPolynomial.smul_eq_C_mul]

private theorem sumTermsML_map_insert_toMvPoly (F : Type) [CommRing F] {n : Nat} (v : Fin n) :
    ∀ ts : List (Finset (Fin n) × F),
      (sumTermsML F (ts.map fun p => (insert v p.1, p.2))).toMvPoly =
        mlPoly (MvPolynomial.X v * (sumTermsML F ts).toMvPoly)
  | [] => by simp [sumTermsML, SynMultilinearForm.toMvPoly_eq_evalRing]
  | (S, c) :: rest => by
      have ih := sumTermsML_map_insert_toMvPoly F v rest
      rw [List.map_cons, sumTermsML_toMvPoly_eq_sum, List.map_cons, List.sum_cons, ← sumTermsML_toMvPoly_eq_sum, ih]
      conv_rhs => rw [sumTermsML_toMvPoly_eq_sum, List.map_cons, List.sum_cons,
        ← sumTermsML_toMvPoly_eq_sum, mul_add, mlPoly_add]
      dsimp only; congr 1
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mlPoly_monomial, clampMono_add_finsetToMono]

private theorem pcLinesAux_mem {F : Type} [CommRing F] {n : Nat} (axioms : List (MvPolynomial (Fin n) F)) :
    ∀ (steps : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)) {q : MvPolynomial (Fin n) F},
      q ∈ acc → q ∈ pcLinesAux axioms acc steps
  | [], _, _, h => h
  | _ :: ss, _, _, h => pcLinesAux_mem axioms ss _ (List.mem_append_left _ h)

private theorem polySize_le_sum_of_mem {F : Type} [CommRing F] {n : Nat} :
    ∀ {xs : List (MvPolynomial (Fin n) F)} {q : MvPolynomial (Fin n) F}, q ∈ xs → polySize q ≤ (xs.map polySize).sum
  | [], _, h => nomatch h
  | x :: xs, q, h => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · omega
      · have ih := polySize_le_sum_of_mem htl; omega

private theorem sum_map_polySize_pcLinesAux_ge {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) :
    ∀ (steps : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (acc.map polySize).sum ≤ ((pcLinesAux axioms acc steps).map polySize).sum
  | [], _ => le_rfl
  | s :: ss, acc => by
      have ih := sum_map_polySize_pcLinesAux_ge axioms ss (acc ++ [pcEvalStep axioms acc s])
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at ih
      dsimp only [pcLinesAux]; omega

private theorem pcStep_bound_arith (n cnfSz M qSz stepSz eqvSz : Nat)
    (hq : 1 ≤ qSz) (hcnf : stepSz ≤ 20 * (cnfSz + n + 2) * (M + 2))
    (heqv : eqvSz ≤ 350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2) :
    stepSz + eqvSz ≤ qSz * (400 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2) := by
  let C := cnfSz + n + 2; let K := M + 2
  have hCK : C * K ≤ C ^ 2 * K ^ 2 := by
    calc C * K ≤ C * C * (K * K) :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      _ = C ^ 2 * K ^ 2 := by ring
  have h20 : stepSz ≤ 50 * C ^ 2 * K ^ 2 := by
    have hs' : stepSz ≤ 20 * (C * K) := by dsimp only [C, K] at hcnf ⊢; linarith
    calc stepSz ≤ 20 * (C * K) := hs'
      _ ≤ 20 * (C ^ 2 * K ^ 2) := Nat.mul_le_mul_left 20 hCK
      _ = 20 * C ^ 2 * K ^ 2 := by ring
      _ ≤ 50 * C ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have htot : stepSz + eqvSz ≤ 400 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 :=
    calc stepSz + eqvSz ≤ 50 * C ^ 2 * K ^ 2 + 350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := Nat.add_le_add h20 heqv
      _ = 400 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by dsimp only [C, K]; ring
  exact le_trans htot (Nat.le_mul_of_pos_left _ hq)

private theorem pcLine_step_sz_le (n cnfSz M : Nat) :
    3 * ((2 * n + 3) * M + 1) + 4 + (5 * cnfSz + 2) ≤ 20 * (cnfSz + n + 2) * (M + 2) := by
  let C := cnfSz + n + 2
  have h2 : 3 * ((2 * n + 3) * M) ≤ 6 * C * M :=
    calc 3 * ((2 * n + 3) * M) = (3 * (2 * n + 3)) * M := by ring
      _ ≤ (6 * C) * M := Nat.mul_le_mul_right M (by dsimp only [C]; omega)
  have h5 : 5 * cnfSz + 9 ≤ 10 * C := by dsimp only [C]; omega
  have h10 : 10 * C = 5 * C * 2 := by ring
  have h11 : 6 * C * M + 5 * C * 2 + 5 * C * M = 11 * C * M + 10 * C := by ring
  have h20 : 20 * C * (M + 2) = 20 * C * M + 40 * C := by ring
  have hcm : 11 * C * M ≤ 20 * C * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_right C (by omega))
  calc 3 * ((2 * n + 3) * M + 1) + 4 + (5 * cnfSz + 2) = 3 * ((2 * n + 3) * M) + (5 * cnfSz + 9) := by ring
    _ ≤ 6 * C * M + 5 * C * 2 := by omega
    _ ≤ 6 * C * M + 5 * C * 2 + 5 * C * M := Nat.le_add_right _ _
    _ = 11 * C * M + 10 * C := h11
    _ ≤ 20 * C * M + 40 * C := by omega
    _ = 20 * (cnfSz + n + 2) * (M + 2) := by dsimp only [C]; rw [← h20]

private noncomputable abbrev PCLineMap (F : Type) [CommRing F] {n : Nat} (cnf : CNF n)
    (st : fMCState F (cnfToMLForms F cnf)) (ls : List (MvPolynomial (Fin n) F)) : Type :=
  ∀ i : Fin ls.length, { k : Fin st.lines.length //
    st.lines[k.val]'k.isLt = sumTermsML F (mvPolyToTerms (mlPoly (ls[i.val]'i.isLt))) }

private theorem pcLincomb_eqv_bound (cnfSz n M l1 l2 l3 : Nat) (h1 : l1 ≤ M) (h2 : l2 ≤ M) (h3 : l3 ≤ M) :
    12 * l1 + 5 + (12 * l2 + 5) + 1 + (8 * l1 + 5) + 1 + 32 * (l1 + l2 + l3 + 1) ^ 2 + 1 ≤
      350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by
  have hsl : l1 + l2 + l3 + 1 ≤ 3 * (M + 1) := by omega
  have hsq : 32 * (l1 + l2 + l3 + 1) ^ 2 ≤ 288 * (M + 1) ^ 2 :=
    calc 32 * (l1 + l2 + l3 + 1) ^ 2 ≤ 32 * (3 * (M + 1)) ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hsl 2)
      _ = 288 * (M + 1) ^ 2 := by ring
  have hm1 : M + 1 ≤ (M + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self (M + 1)
  have h1p : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h32m : 32 * M + 18 ≤ 50 * (M + 1) ^ 2 := by
    have := Nat.mul_le_mul_left 32 (le_trans (Nat.le_succ M) hm1); have := Nat.mul_le_mul_left 18 h1p; omega
  have hpre : 12 * l1 + 5 + (12 * l2 + 5) + 1 + (8 * l1 + 5) + 1 + 32 * (l1 + l2 + l3 + 1) ^ 2 + 1 ≤
      350 * (M + 1) ^ 2 := by omega
  have h350 : 350 * (M + 1) ^ 2 ≤ 350 * (M + 2) ^ 2 := Nat.mul_le_mul_left 350 (Nat.pow_le_pow_left (by omega) 2)
  have hC : 350 * (M + 2) ^ 2 ≤ 350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 :=
    calc 350 * (M + 2) ^ 2 ≤ 350 * ((cnfSz + n + 2) ^ 2 * (M + 2) ^ 2) :=
          Nat.mul_le_mul_left 350 (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 (cnfSz + n + 2) (by omega)))
      _ = 350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by ring
  exact le_trans hpre (le_trans h350 hC)

private theorem pcMulVar_eqv_bound (cnfSz n M l1 l3 : Nat) (h1 : l1 ≤ M) (h3 : l3 ≤ M) :
    (14 * n + 35) * (l1 + 1) + 32 * (l1 + l3 + 1) ^ 2 + 1 ≤ 350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by
  have ht1 : (14 * n + 35) * (l1 + 1) ≤ 18 * ((cnfSz + n + 2) * (M + 2)) :=
    calc (14 * n + 35) * (l1 + 1) ≤ (18 * (cnfSz + n + 2)) * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = 18 * ((cnfSz + n + 2) * (M + 2)) := by ring
  have ht2 : 32 * (l1 + l3 + 1) ^ 2 ≤ 128 * (M + 2) ^ 2 :=
    calc 32 * (l1 + l3 + 1) ^ 2 ≤ 32 * (2 * (M + 2)) ^ 2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)
      _ = 128 * (M + 2) ^ 2 := by ring
  have hCK : (cnfSz + n + 2) * (M + 2) ≤ (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 :=
    calc (cnfSz + n + 2) * (M + 2) ≤ (cnfSz + n + 2) * (cnfSz + n + 2) * ((M + 2) * (M + 2)) :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
      _ = (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by ring
  have hK2 : (M + 2) ^ 2 ≤ (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 (cnfSz + n + 2) (by omega))
  have hm18 := Nat.mul_le_mul_left 18 hCK
  have hk128 := Nat.mul_le_mul_left 128 hK2
  have hp1 : 1 ≤ (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 :=
    Nat.mul_pos (Nat.one_le_pow 2 (cnfSz + n + 2) (by omega)) (Nat.one_le_pow 2 (M + 2) (by omega))
  calc (14 * n + 35) * (l1 + 1) + 32 * (l1 + l3 + 1) ^ 2 + 1
      ≤ 18 * ((cnfSz + n + 2) ^ 2 * (M + 2) ^ 2) + 128 * ((cnfSz + n + 2) ^ 2 * (M + 2) ^ 2) +
        (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by omega
    _ = 147 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := by ring
    _ ≤ 350 * (cnfSz + n + 2) ^ 2 * (M + 2) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private noncomputable def pcEmitEqRewrite (F : Type) [CommRing F] [Nontrivial F] {n : Nat}
    (cnf : CNF n) (st : fMCState F (cnfToMLForms F cnf)) (acc : List (MvPolynomial (Fin n) F))
    (idxOf : PCLineMap F cnf st acc) (M : Nat) (qTarget : MvPolynomial (Fin n) F)
    (hq_pos : 1 ≤ polySize qTarget) (hnewM : polySize qTarget ≤ M)
    (sFirst : fMCStep F (cnfToMLForms F cnf) st.lines)
    (hfirst_sz : sFirst.stepSize ≤ 2 * ((2 * n + 3) * M + 1) + 5 * cnfSize cnf + 4)
    (eqH : HasBoundedMLEq F (350 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2)
      sFirst.formula (sumTermsML F (mvPolyToTerms (mlPoly qTarget)))) :
    { pair : (st' : fMCState F (cnfToMLForms F cnf)) × PCLineMap F cnf st' (acc ++ [qTarget]) //
      st.Extends pair.1 ∧ pair.1.deriv.traceSize ≤ st.deriv.traceSize +
        polySize qTarget * (400 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2) } := by
  let tsNew := mvPolyToTerms (mlPoly qTarget); let st1 := st.snoc sFirst; let k1 := st.lastIdx sFirst
  have hk1 : sFirst.formula = st1.lines[k1.val]'k1.isLt := (fMCState.get_lastIdx st sFirst).symm
  let eqv' := (Classical.choose eqH).castEq hk1 rfl
  let sEq : fMCStep F (cnfToMLForms F cnf) st1.lines := .eqRewrite k1 (sumTermsML F tsNew) eqv'
  let st2 := st1.snoc sEq; let ext := (fMCState.Extends.snoc st sFirst).trans (fMCState.Extends.snoc st1 sEq)
  let idxNew : PCLineMap F cnf st2 (acc ++ [qTarget]) := fun i =>
    if hi : i.val < acc.length then
      let ⟨k, hk⟩ := idxOf ⟨i.val, hi⟩
      ⟨fMCState.castIdx ext k, by rw [fMCState.get_castIdx, hk, List.getElem_append_left hi]⟩
    else ⟨st1.lastIdx sEq, by
      have hlen : (acc ++ [qTarget]).length = acc.length + 1 := by simp
      have hieq : i.val = acc.length := by have := i.isLt; omega
      rw [fMCState.get_lastIdx]; simp [sEq, fMCStep.formula, hieq, tsNew]⟩
  refine ⟨⟨st2, idxNew⟩, ext, ?_⟩
  dsimp only [st2, st1]; rw [fMCState.traceSize_snoc, fMCState.traceSize_snoc]
  have hsEq : sEq.stepSize = (sumTermsML F tsNew).size + eqv'.size := rfl; rw [hsEq]
  have hts_len : tsNew.length ≤ M := by
    dsimp only [tsNew]; rw [mvPolyToTerms_length]; exact le_trans (polySize_mlPoly_le qTarget) hnewM
  have hts_sz : (sumTermsML F tsNew).size ≤ (2 * n + 3) * M + 1 :=
    le_trans (sumTermsML_size_le F tsNew) (Nat.succ_le_succ (Nat.mul_le_mul_left _ hts_len))
  have hstep_sz : sFirst.stepSize + (sumTermsML F tsNew).size ≤ 20 * (cnfSize cnf + n + 2) * (M + 2) :=
    calc sFirst.stepSize + (sumTermsML F tsNew).size ≤ 3 * ((2 * n + 3) * M + 1) + 4 + (5 * cnfSize cnf + 2) := by omega
      _ ≤ 20 * (cnfSize cnf + n + 2) * (M + 2) := pcLine_step_sz_le n (cnfSize cnf) M
  have heqv_sz : eqv'.size ≤ 350 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2 := by
    dsimp only [eqv']; rw [SynMLEqProof.size_castEq]; exact Classical.choose_spec eqH
  have hbnd := pcStep_bound_arith n (cnfSize cnf) M (polySize qTarget)
    (sFirst.stepSize + (sumTermsML F tsNew).size) eqv'.size hq_pos hstep_sz heqv_sz; omega

private noncomputable def pcCompileStep (F : Type) [CommRing F] [Nontrivial F] {n : Nat} (cnf : CNF n)
    (st : fMCState F (cnfToMLForms F cnf)) (zeroIdx : Fin st.lines.length)
    (hzero : st.lines[zeroIdx.val]'zeroIdx.isLt = .zero) (acc : List (MvPolynomial (Fin n) F))
    (idxOf : PCLineMap F cnf st acc) (s : PCStep F n) (M : Nat) (haccM : ∀ q ∈ acc, polySize q ≤ M)
    (hnewM : polySize (pcEvalStep (cnf.map (clausePoly F)) acc s) ≤ M) :
    { pair : (st' : fMCState F (cnfToMLForms F cnf)) ×
        PCLineMap F cnf st' (acc ++ [pcEvalStep (cnf.map (clausePoly F)) acc s]) //
      st.Extends pair.1 ∧ pair.1.deriv.traceSize ≤ st.deriv.traceSize +
        polySize (pcEvalStep (cnf.map (clausePoly F)) acc s) * (400 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2) } := by
  let mlAx := cnfToMLForms F cnf
  let retZero (qTarget : MvPolynomial (Fin n) F) (h0 : mlPoly qTarget = 0) :
      { pair : (st' : fMCState F mlAx) × PCLineMap F cnf st' (acc ++ [qTarget]) //
        st.Extends pair.1 ∧ pair.1.deriv.traceSize ≤ st.deriv.traceSize +
          polySize qTarget * (400 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2) } :=
    ⟨⟨st, fun i => if hi : i.val < acc.length then
        let ⟨k, hk⟩ := idxOf ⟨i.val, hi⟩; ⟨k, by rw [hk, List.getElem_append_left hi]⟩
      else ⟨zeroIdx, by
        have hlen : (acc ++ [qTarget]).length = acc.length + 1 := by simp
        have hieq : i.val = acc.length := by have := i.isLt; omega
        rw [hzero]; simp [hieq, h0, sumTermsML]⟩⟩, fMCState.Extends.refl st, Nat.le_add_right _ _⟩
  let emitGet : ∀ idx : Nat, { k : Fin st.lines.length //
      st.lines[k.val]'k.isLt = sumTermsML F (mvPolyToTerms (mlPoly (acc.getD idx 0))) } := fun idx =>
    if hi : idx < acc.length then
      let ⟨k, hk⟩ := idxOf ⟨idx, hi⟩
      ⟨k, by rw [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩
    else ⟨zeroIdx, by
      rw [hzero, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
        Option.getD_none, mlPoly_zero, mvPolyToTerms_zero]; rfl⟩
  have hget_le : ∀ idx : Nat, (mvPolyToTerms (mlPoly (acc.getD idx 0))).length ≤ M := fun idx => by
    rw [mvPolyToTerms_length]; refine le_trans (polySize_mlPoly_le _) ?_
    by_cases hi : idx < acc.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact haccM _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]; simp [polySize]
  cases s with
  | boolStep i =>
      exact retZero (MvPolynomial.X i ^ 2 - MvPolynomial.X i)
        (by rw [← one_mul (MvPolynomial.X i ^ 2 - MvPolynomial.X i)]; exact mlPoly_mul_boolAx 1 i)
  | axiomStep j =>
      if hj : j < cnf.length then
        let qTarget := clausePoly F cnf[j]
        have hq_eq : pcEvalStep (cnf.map (clausePoly F)) acc (.axiomStep j) = qTarget := by
          have hjm : j < (cnf.map (clausePoly F)).length := by simp [hj]
          dsimp only [pcEvalStep, qTarget]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some, List.getElem_map]
        rw [hq_eq] at hnewM ⊢
        if hml0 : mlPoly qTarget = 0 then exact retZero qTarget hml0
        else
          have hq_pos : 1 ≤ polySize qTarget := (MvPolynomial.support_nonempty.mpr fun h => hml0 (by simp [h])).card_pos
          let sAx : fMCStep F mlAx st.lines := .axiomLine ⟨j, by simp [mlAx, cnfToMLForms, hj]⟩
          have hcl_len := Nat.le_of_lt (length_lt_cnfSize (List.getElem_mem hj))
          have hax_sz : sAx.stepSize ≤ 2 * ((2 * n + 3) * M + 1) + 5 * cnfSize cnf + 4 := by
            dsimp only [sAx, fMCStep.stepSize, fMCStep.formula, mlAx, cnfToMLForms]; rw [List.getElem_map]
            have := clauseMLForm_size_le F cnf[j]; omega
          have heq_for : sAx.formula = clauseMLForm F cnf[j] := by
            dsimp only [sAx, fMCStep.formula, mlAx, cnfToMLForms]; simp
          have eqH : HasBoundedMLEq F (350 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2)
              sAx.formula (sumTermsML F (mvPolyToTerms (mlPoly qTarget))) := by
            rw [heq_for]; refine (clauseMLForm_equiv_sumTermsML F cnf[j]).of_le ?_
            calc 200 * (cnf[j].length + 1) * (n + 2) * (polySize qTarget + 1) ^ 2
                ≤ 200 * (cnfSize cnf + n + 2) * (cnfSize cnf + n + 2) * (M + 2) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 200 (by omega)) (by omega))
                    (Nat.pow_le_pow_left (by omega) 2)
              _ = 200 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2 := by ring
              _ ≤ 350 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          exact pcEmitEqRewrite F cnf st acc idxOf M qTarget hq_pos hnewM sAx hax_sz eqH
      else
        have hq0 : pcEvalStep (cnf.map (clausePoly F)) acc (.axiomStep j) = 0 := by
          dsimp only [pcEvalStep]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        rw [hq0] at *; exact retZero 0 mlPoly_zero
  | lincomb a idx₁ b idx₂ =>
      let qTarget := a • acc.getD idx₁ 0 + b • acc.getD idx₂ 0
      change { pair : (st' : fMCState F mlAx) × PCLineMap F cnf st' (acc ++ [qTarget]) // _ }
      if hml0 : mlPoly qTarget = 0 then exact retZero qTarget hml0
      else
        have hq_pos : 1 ≤ polySize qTarget := (MvPolynomial.support_nonempty.mpr fun h => hml0 (by simp [h])).card_pos
        let p₁ := acc.getD idx₁ 0; let p₂ := acc.getD idx₂ 0
        let ts₁ := mvPolyToTerms (mlPoly p₁); let ts₂ := mvPolyToTerms (mlPoly p₂)
        let tsNew := mvPolyToTerms (mlPoly qTarget)
        have hl1 : ts₁.length ≤ M := hget_le idx₁; have hl2 : ts₂.length ≤ M := hget_le idx₂
        have hl3 : tsNew.length ≤ M := by
          dsimp only [tsNew]; rw [mvPolyToTerms_length]; exact le_trans (polySize_mlPoly_le qTarget) hnewM
        obtain ⟨k1, hk1⟩ := emitGet idx₁; obtain ⟨k2, hk2⟩ := emitGet idx₂
        let sLC : fMCStep F mlAx st.lines := .linComb a k1 b k2
        let eq1 := smulSumTerms_bounded F a ts₁; let eq2 := smulSumTerms_bounded F b ts₂
        let eqA := appendSumTerms_bounded F (ts₁.map fun p => (p.1, a * p.2)) (ts₂.map fun p => (p.1, b * p.2))
        have heq_mv : (sumTermsML F ((ts₁.map fun p => (p.1, a * p.2)) ++ (ts₂.map fun p => (p.1, b * p.2)))).toMvPoly =
            (sumTermsML F tsNew).toMvPoly := by
          rw [← eqA.toMvPoly_eq]; simp only [SynMultilinearForm.toMvPoly_eq_evalRing, SynMultilinearForm.evalRing_add]
          rw [← SynMultilinearForm.toMvPoly_eq_evalRing, ← SynMultilinearForm.toMvPoly_eq_evalRing,
            ← eq1.toMvPoly_eq, ← eq2.toMvPoly_eq]
          simp only [SynMultilinearForm.toMvPoly_eq_evalRing, SynMultilinearForm.evalRing_smul]
          simp only [← SynMultilinearForm.toMvPoly_eq_evalRing]
          rw [sumTermsML_mvPolyToTerms_mlPoly, sumTermsML_mvPolyToTerms_mlPoly, ← MvPolynomial.smul_eq_C_mul,
            ← MvPolynomial.smul_eq_C_mul, ← mlPoly_smul, ← mlPoly_smul, ← mlPoly_add, sumTermsML_mvPolyToTerms_mlPoly]
        have hs1 := le_trans (sumTermsML_size_le F ts₁) (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl1))
        have hs2 := le_trans (sumTermsML_size_le F ts₂) (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl2))
        have hlc_sz : sLC.stepSize ≤ 2 * ((2 * n + 3) * M + 1) + 5 * cnfSize cnf + 4 := by
          dsimp only [sLC, fMCStep.stepSize, fMCStep.formula]
          rw [hk1, hk2, SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul]
          dsimp only [ts₁, ts₂, p₁, p₂] at hs1 hs2; omega
        have heq_for : sLC.formula = .add (.smul a (sumTermsML F ts₁)) (.smul b (sumTermsML F ts₂)) := by
          dsimp only [sLC, fMCStep.formula]; rw [hk1, hk2]
        have eqH : HasBoundedMLEq F (350 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2)
            sLC.formula (sumTermsML F tsNew) := by
          rw [heq_for]
          refine (((eq1.congrAdd eq2).trans eqA).trans
            (sumTermsML_equiv_of_toMvPoly_eq F _ tsNew heq_mv)).of_le ?_
          simp only [List.length_append, List.length_map]
          exact pcLincomb_eqv_bound (cnfSize cnf) n M ts₁.length ts₂.length tsNew.length hl1 hl2 hl3
        exact pcEmitEqRewrite F cnf st acc idxOf M qTarget hq_pos hnewM sLC hlc_sz eqH
  | mulVar idx v =>
      let qTarget := MvPolynomial.X v * acc.getD idx 0
      change { pair : (st' : fMCState F mlAx) × PCLineMap F cnf st' (acc ++ [qTarget]) // _ }
      if hml0 : mlPoly qTarget = 0 then exact retZero qTarget hml0
      else
        have hq_pos : 1 ≤ polySize qTarget := (MvPolynomial.support_nonempty.mpr fun h => hml0 (by simp [h])).card_pos
        let p₁ := acc.getD idx 0; let ts₁ := mvPolyToTerms (mlPoly p₁)
        let tsNew := mvPolyToTerms (mlPoly qTarget)
        have hl1 : ts₁.length ≤ M := hget_le idx
        have hl3 : tsNew.length ≤ M := by
          dsimp only [tsNew]; rw [mvPolyToTerms_length]; exact le_trans (polySize_mlPoly_le qTarget) hnewM
        obtain ⟨k1, hk1⟩ := emitGet idx; let sMV : fMCStep F mlAx st.lines := .mulVarMLLine v k1
        have heq_mv : (sumTermsML F (ts₁.map fun p => (insert v p.1, p.2))).toMvPoly =
            (sumTermsML F tsNew).toMvPoly := by
          rw [sumTermsML_map_insert_toMvPoly, sumTermsML_mvPolyToTerms_mlPoly, sumTermsML_mvPolyToTerms_mlPoly,
            mul_comm (MvPolynomial.X v), ← AlgebraicProofCore.mlPoly_mul_left p₁ (MvPolynomial.X v), mul_comm p₁]
        have hmv_sz : sMV.stepSize ≤ 2 * ((2 * n + 3) * M + 1) + 5 * cnfSize cnf + 4 := by
          have hs1 := le_trans (sumTermsML_size_le F ts₁) (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl1))
          dsimp only [sMV, fMCStep.stepSize, fMCStep.formula]; rw [hk1]
          change 1 + (SynMultilinearForm.var v : SynMultilinearForm F n).size +
            ((sumTermsML F ts₁).substConst v 1).size + 1 ≤ _
          rw [SynMultilinearForm.size_var, SynMultilinearForm.size_substConst]; omega
        have heq_for : sMV.formula = .mulVarML v (sumTermsML F ts₁) := by dsimp only [sMV, fMCStep.formula]; rw [hk1]
        have eqH : HasBoundedMLEq F (350 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2)
            sMV.formula (sumTermsML F tsNew) := by
          rw [heq_for]
          refine ((mulVarML_sumTermsML_bounded F v ts₁).trans
            (sumTermsML_equiv_of_toMvPoly_eq F _ tsNew heq_mv)).of_le ?_
          rw [List.length_map]; exact pcMulVar_eqv_bound (cnfSize cnf) n M ts₁.length tsNew.length hl1 hl3
        exact pcEmitEqRewrite F cnf st acc idxOf M qTarget hq_pos hnewM sMV hmv_sz eqH

private noncomputable def pcCompileSteps (F : Type) [CommRing F] [Nontrivial F] {n : Nat} (cnf : CNF n) (M : Nat) :
    ∀ (steps : List (PCStep F n)) (st : fMCState F (cnfToMLForms F cnf)) (zeroIdx : Fin st.lines.length),
      st.lines[zeroIdx.val]'zeroIdx.isLt = .zero → ∀ (acc : List (MvPolynomial (Fin n) F)), PCLineMap F cnf st acc →
      (∀ q ∈ pcLinesAux (cnf.map (clausePoly F)) acc steps, polySize q ≤ M) →
      { pair : (st' : fMCState F (cnfToMLForms F cnf)) ×
          PCLineMap F cnf st' (pcLinesAux (cnf.map (clausePoly F)) acc steps) //
        pair.1.deriv.traceSize + (acc.map polySize).sum * (400 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2) ≤
        st.deriv.traceSize + ((pcLinesAux (cnf.map (clausePoly F)) acc steps).map polySize).sum *
          (400 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2) }
  | [], st, _, _, _, idxOf, _ => ⟨⟨st, idxOf⟩, le_rfl⟩
  | s :: ss, st, zeroIdx, hzero, acc, idxOf, hM =>
      let qNew := pcEvalStep (cnf.map (clausePoly F)) acc s
      have haccM : ∀ q ∈ acc, polySize q ≤ M := fun q hq => hM q (pcLinesAux_mem _ ss _ (List.mem_append_left _ hq))
      have hnewM : polySize qNew ≤ M :=
        hM qNew (pcLinesAux_mem _ ss _ (List.mem_append_right _ (List.mem_singleton_self _)))
      let step := pcCompileStep F cnf st zeroIdx hzero acc idxOf s M haccM hnewM
      let zeroMid := fMCState.castIdx step.2.1 zeroIdx
      have hzeroMid : step.1.1.lines[zeroMid.val]'zeroMid.isLt = .zero := by rw [fMCState.get_castIdx, hzero]
      let tail := pcCompileSteps F cnf M ss step.1.1 zeroMid hzeroMid (acc ++ [qNew]) step.1.2 hM
      ⟨tail.1, by
        let stepK := 400 * (cnfSize cnf + n + 2) ^ 2 * (M + 2) ^ 2
        have hstep : step.1.1.deriv.traceSize ≤ st.deriv.traceSize + polySize qNew * stepK := step.2.2
        have htail : tail.1.1.deriv.traceSize + ((acc ++ [qNew]).map polySize).sum * stepK ≤
            step.1.1.deriv.traceSize +
              ((pcLinesAux (cnf.map (clausePoly F)) (acc ++ [qNew]) ss).map polySize).sum * stepK :=
          tail.2
        have hmul : ((acc ++ [qNew]).map polySize).sum * stepK =
            (acc.map polySize).sum * stepK + polySize qNew * stepK := by
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_mul]
        change tail.1.1.deriv.traceSize + (acc.map polySize).sum * stepK ≤
          st.deriv.traceSize + ((pcLinesAux (cnf.map (clausePoly F)) (acc ++ [qNew]) ss).map polySize).sum * stepK
        omega⟩

private theorem pcCloseOneEq (F : Type) [CommRing F] [Nontrivial F] (n : Nat) :
    HasBoundedMLEq F 350 (sumTermsML F (mvPolyToTerms (mlPoly (1 : MvPolynomial (Fin n) F)))) .one := by
  have hm1_eq : (sumTermsML F (mvPolyToTerms (mlPoly (1 : MvPolynomial (Fin n) F)))).toMvPoly =
      (sumTermsML F [(∅, (1 : F))]).toMvPoly := by
    rw [sumTermsML_mvPolyToTerms_mlPoly, mlPoly_one, sumTermsML_toMvPoly_eq_sum]; simp
  have eqA := sumTermsML_equiv_of_toMvPoly_eq F _ [(∅, (1 : F))] hm1_eq
  have hterm1 : SynMultilinearForm.add (.smul (1 : F) .one) (.zero : SynMultilinearForm F n) =
      sumTermsML F [(∅, (1 : F))] := by
    apply SynMultilinearForm.ext_raw; dsimp only [sumTermsML, monoMLForm, prodVarsList]
    have hm0 : monoVarsOf (∅ : Finset (Fin n)) = [] := by simp [monoVarsOf]
    generalize monoVarsOf_nodup (∅ : Finset (Fin n)) = hnd
    generalize hvs : monoVarsOf (∅ : Finset (Fin n)) = vs at hnd ⊢; rw [hm0] at hvs; subst hvs; rfl
  have eqB : HasBoundedMLEq F 6 (sumTermsML F [(∅, (1 : F))]) (.one : SynMultilinearForm F n) :=
    (hasBoundedMLEq_castEq hterm1 rfl (HasBoundedMLEq.ofProof
      ((SynMLEqProof.addZero (.smul (1 : F) .one)).trans (SynMLEqProof.oneSmul .one)))).of_le
      (by dsimp [SynMLEqProof.addZero, SynMLEqProof.size]; omega)
  have hlen : (mvPolyToTerms (mlPoly (1 : MvPolynomial (Fin n) F))).length ≤ 1 := by
    rw [mvPolyToTerms_length, mlPoly_one]
    have hsub : (1 : MvPolynomial (Fin n) F).support ⊆ ({0} : Finset (Fin n →₀ Nat)) := fun μ hμ => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hμ
      split_ifs at hμ with h <;> [exact Finset.mem_singleton.mpr h.symm; exact absurd rfl hμ]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  refine (eqA.trans eqB).of_le ?_
  have h1 : (mvPolyToTerms (mlPoly (1 : MvPolynomial (Fin n) F))).length +
      [((∅ : Finset (Fin n)), (1 : F))].length + 1 ≤ 3 := by
    dsimp only [List.length_cons, List.length_nil]; omega
  calc 32 * ((mvPolyToTerms (mlPoly (1 : MvPolynomial (Fin n) F))).length +
         [((∅ : Finset (Fin n)), (1 : F))].length + 1) ^ 2 + 6 + 1
      ≤ 32 * 3 ^ 2 + 7 := Nat.add_le_add_right (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h1 2)) 7
    _ ≤ 350 := by decide

private noncomputable def pc_to_fMC_poly_aux (F : Type) [CommRing F] [Nontrivial F] {n : Nat} {cnf : CNF n}
    (π : AlgebraicProofCore.PCProof F (cnf.map (clausePoly F))) :
    { π' : fMCProof F (cnfToMLForms F cnf) // π'.size ≤ 700 * (π.size + cnfSize cnf + n + 2) ^ 5 } := by
  let st0 := (fMCState.empty (cnfToMLForms F cnf)).snoc .zeroLine
  let zeroIdx := (fMCState.empty (cnfToMLForms F cnf)).lastIdx .zeroLine
  have hzero : st0.lines[zeroIdx.val]'zeroIdx.isLt = .zero := fMCState.get_lastIdx _ _
  let lines := pcLinesAux (cnf.map (clausePoly F)) [] π.steps
  have hM : ∀ q ∈ lines, polySize q ≤ π.size := fun q hq => by
    dsimp only [AlgebraicProofCore.PCProof.size]; exact le_trans (polySize_le_sum_of_mem hq) (Nat.le_succ _)
  let comp := pcCompileSteps F cnf π.size π.steps st0 zeroIdx hzero [] (fun i => nomatch i) hM
  have hex1 := List.mem_iff_getElem.mp (List.mem_of_getLast? π.last_one : (1 : MvPolynomial (Fin n) F) ∈ lines)
  let idx1 := Classical.choose hex1; have hidx1 := Classical.choose_spec hex1
  let kPair := comp.1.2 ⟨idx1, hidx1.1⟩; let pOne := Classical.choose (pcCloseOneEq F n)
  have hpOne := Classical.choose_spec (pcCloseOneEq F n)
  have hk_eq : sumTermsML F (mvPolyToTerms (mlPoly (1 : MvPolynomial (Fin n) F))) =
      comp.1.1.lines[kPair.1.val]'kPair.1.isLt := by rw [kPair.2, hidx1.2]
  let eqEnd := pOne.castEq hk_eq rfl; refine ⟨comp.1.1.toProof kPair.1 eqEnd, ?_⟩; rw [fMCState.size_toProof]
  have heq_sz : eqEnd.size ≤ 350 := by dsimp only [eqEnd]; rw [SynMLEqProof.size_castEq]; exact hpOne
  have hcomp := comp.2; simp only [List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero] at hcomp
  have hst0 : st0.deriv.traceSize = 2 := by
    simp [st0, fMCState.empty, fMCDerivation.traceSize, fMCStep.stepSize, fMCStep.formula]
  have hlines_sum : (lines.map polySize).sum ≤ π.size := by
    dsimp only [lines, AlgebraicProofCore.PCProof.size, pcLines]; omega
  let stepK := 400 * (cnfSize cnf + n + 2) ^ 2 * (π.size + 2) ^ 2
  have hc_step : comp.1.1.deriv.traceSize ≤ 2 + π.size * stepK := by
    have hmul := Nat.mul_le_mul_right stepK hlines_sum
    have hcomp' : comp.1.1.deriv.traceSize ≤ st0.deriv.traceSize + (lines.map polySize).sum * stepK := hcomp
    omega
  let Z := π.size + cnfSize cnf + n + 2
  have hmain : π.size * stepK ≤ 400 * (π.size + cnfSize cnf + n + 2) ^ 5 :=
    calc π.size * (400 * (cnfSize cnf + n + 2) ^ 2 * (π.size + 2) ^ 2)
        ≤ Z * (400 * Z ^ 2 * Z ^ 2) := Nat.mul_le_mul (by dsimp only [Z]; omega)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (by dsimp only [Z]; omega) 2))
            (Nat.pow_le_pow_left (by dsimp only [Z]; omega) 2))
      _ = 400 * (π.size + cnfSize cnf + n + 2) ^ 5 := by dsimp only [Z]; ring
  have hpow32 : 32 ≤ (π.size + cnfSize cnf + n + 2) ^ 5 :=
    le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega) 5)
  omega

/-- **Constructive Polynomial-Size Simulation of `PC_F` by `fMC_F` (`pc_to_fMC_poly`):**
Every Polynomial Calculus refutation `π : AlgebraicProofCore.PCProof F (cnf.map (clausePoly F))`
compiles into an extension-free syntactic multilinear formula refutation `fMCProof F (cnfToMLForms F cnf)`. -/
noncomputable def pc_to_fMC_poly (F : Type) [CommRing F] [Nontrivial F] {n : Nat} {cnf : CNF n}
    (π : AlgebraicProofCore.PCProof F (cnf.map (clausePoly F))) :
    fMCProof F (cnfToMLForms F cnf) :=
  (pc_to_fMC_poly_aux F π).1

/-- Explicit polynomial upper bound on `pc_to_fMC_poly`:
`(pc_to_fMC_poly F π).size ≤ 700 * (π.size + cnfSize cnf + n + 2) ^ 5`. -/
theorem pc_to_fMC_poly_size_le (F : Type) [CommRing F] [Nontrivial F] {n : Nat} {cnf : CNF n}
    (π : AlgebraicProofCore.PCProof F (cnf.map (clausePoly F))) :
    (pc_to_fMC_poly F π).size ≤ 700 * (π.size + cnfSize cnf + n + 2) ^ 5 :=
  (pc_to_fMC_poly_aux F π).2

/-- **`fMC_F` `p`-simulates Polynomial Calculus (`fmc_p_simulates_pc`):**
Over every nontrivial commutative ring `F`, `PSimulates (fmcCNFSystem F) (AlgebraicProofCore.pcCNFSystem F)`. -/
theorem fmc_p_simulates_pc (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) (AlgebraicProofCore.pcCNFSystem F) :=
  ⟨700, 5, fun π => ⟨pc_to_fMC_poly F π, pc_to_fMC_poly_size_le F π⟩⟩

/-- **`fMC_F` `p`-simulates Algebraic Nullstellensatz (`fmc_p_simulates_algNS`):**
Over every nontrivial commutative ring `F`, `PSimulates (fmcCNFSystem F) (algNSCNFSystem F)`. -/
theorem fmc_p_simulates_algNS (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) (algNSCNFSystem F) :=
  psimulates_trans (fmc_p_simulates_pc F) (pc_p_simulates_algNS F)

/-- Constructive polynomial-size simulation of Algebraic Nullstellensatz by `fMC_F`
(`ns_multilinear_to_fMC`). -/
theorem ns_multilinear_to_fMC (F : Type) [CommRing F] [Nontrivial F] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation F (cnf.map (clausePoly F))) :
    ∃ π' : fMCProof F (cnfToMLForms F cnf),
      ∃ c k : Nat, π'.size ≤ c * (π.size + cnfSize cnf + n + 2) ^ k := by
  obtain ⟨c, k, hsim⟩ := fmc_p_simulates_algNS F
  obtain ⟨π', hπ'⟩ := hsim π
  exact ⟨π', c, k, hπ'⟩

end PNP.SyntacticMultilinearCalculusCore

