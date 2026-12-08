/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `{+, *}` Arithmetic Formula Centroid Balancing Over Arbitrary Commutative Semirings

This module develops self-contained logarithmic-depth centroid balancing for general `{+, *}`
arithmetic formulas `ArithFormula R n` over any commutative semiring `R`, following Ran Raz
(*STOC* 2010, `doi:10.1145/1806689.1806780`; *J. ACM* **60**(6), Art. 40, 2013,
`doi:10.1145/2535928`, Lemma 2.1; cf. Spira 1971 / Brent 1974).

## Main Definitions & Theorems

1. **General Arithmetic Formulas (`ArithFormula`):**
   - Formal binary trees over `{const, var, add, mul}` with leaf count `leafSize`, total node
     count `nodeSize`, circuit depth `depth`, multiplicative product depth `prodDepth`, syntactic
     degree `degree`, variable support `vars`, ring evaluation `evalRing`, and formal multivariate
     polynomial semantics `toMvPoly`.
2. **One-Hole Formula Contexts (`ArithFormulaCtx`):**
   - Exact additive-multiplicative context decomposition over any `[CommSemiring R]` (without
     requiring subtraction): `(E.plug u).toMvPoly = (E.plug (.const 0)).toMvPoly +
     E.sideProd.toMvPoly * u.toMvPoly`, together with `leafSize`, `sideProd`, `vars`, and `degree`
     invariants (`leafSize_plug`, `sideProd_leafSize_le`, `plug_vars_subset`, `plug_degree_le`).
3. **Centroid Splitting & Logarithmic-Depth Balancing (`findCentroid`, `balanceFormula`):**
   - Every formula `F` with `2 ≤ F.leafSize` splits as `E.plug u` at a binary node `u = op a b`
     satisfying `F.leafSize / 2 < u.leafSize` and `a.leafSize, b.leafSize ≤ F.leafSize / 2`
     (`exists_centroid_split`).
   - Compiling recursively via `E.plug 0 + E.sideProd * (op a b)` produces `balanceFormula F`
     computing the exact same formal polynomial and evaluation over every `[CommSemiring R]`
     (`balanceFormula_toMvPoly`, `balanceFormula_evalRing`) with:
     - `leafSize`: `(balanceFormula F).leafSize ≤ 2 * F.leafSize ^ 2`,
     - `nodeSize`: `(balanceFormula F).nodeSize ≤ 2 * F.nodeSize ^ 2`,
     - `depth`: `(balanceFormula F).depth ≤ 3 * ceilLog2 F.leafSize`,
     - `prodDepth`: `(balanceFormula F).prodDepth ≤ 2 * ceilLog2 F.leafSize`,
     - `vars` and `degree` monotonicity (`balanceFormula_vars_subset`, `balanceFormula_degree_le`).
-/

namespace PNP.ArithmeticFormulaCentroidBalancingCore

open scoped BigOperators

/-! ## Section 1: Ceiling Binary Logarithm Utilities -/

/-- Ceiling binary logarithm `⌈log₂ n⌉`: returns `0` for `n ≤ 1` and the least `k` with
`n ≤ 2 ^ k` for `n ≥ 1`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

/-- `ceilLog2 0 = 0`. -/
@[simp] theorem ceilLog2_zero : ceilLog2 0 = 0 := by simp [ceilLog2]

/-- `ceilLog2 1 = 0`. -/
@[simp] theorem ceilLog2_one : ceilLog2 1 = 0 := by simp [ceilLog2]

/-- Every natural number satisfies `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split_ifs with h
  · simpa using h
  · have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n - 1)
    omega

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split_ifs with ha hb hb
  · exact Nat.le_refl 0
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right (Nat.sub_le_sub_right h 1))

/-- Characterization: if `n ≤ 2 ^ k`, then `ceilLog2 n ≤ k`. -/
theorem ceilLog2_le_of_le_pow {n k : Nat} (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2
  split_ifs with hn
  · exact Nat.zero_le _
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h; omega
      · exact hk
    have hlt : n - 1 < 2 ^ k := by omega
    have hlog : Nat.log 2 (n - 1) < k := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- Halving lemma for balanced splits: if `2 ≤ m`, then `ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m`. -/
theorem ceilLog2_half_add_one_le {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m := by
  have h1 : 1 ≤ ceilLog2 m := by
    have hlt : 1 < 2 ^ ceilLog2 m := lt_of_lt_of_le (by omega) (le_pow_ceilLog2 m)
    by_contra hc
    have h0 : ceilLog2 m = 0 := by omega
    rw [h0] at hlt
    omega
  have hpow := le_pow_ceilLog2 m
  have hpow2 : 2 ^ ceilLog2 m = 2 * 2 ^ (ceilLog2 m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have hhalf : (m + 1) / 2 ≤ 2 ^ (ceilLog2 m - 1) := by omega
  have hc := ceilLog2_le_of_le_pow hhalf
  omega

/-- Exact halving lemma: if `2 ≤ m`, then `ceilLog2 (m / 2) + 1 ≤ ceilLog2 m`. -/
theorem ceilLog2_div_two_add_one_le {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 (m / 2) + 1 ≤ ceilLog2 m :=
  (Nat.add_le_add_right (ceilLog2_mono (by omega)) 1).trans (ceilLog2_half_add_one_le hm)

/-- Subadditivity under multiplication: `ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b`. -/
theorem ceilLog2_mul_le (a b : Nat) : ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b := by
  refine ceilLog2_le_of_le_pow ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (le_pow_ceilLog2 a) (le_pow_ceilLog2 b)

/-- Power bound for `ceilLog2`: `ceilLog2 (n ^ c) ≤ c * ceilLog2 n`. -/
theorem ceilLog2_pow_le (n c : Nat) : ceilLog2 (n ^ c) ≤ c * ceilLog2 n := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Nat.pow_succ, Nat.succ_mul]
      exact (ceilLog2_mul_le (n ^ c) n).trans (Nat.add_le_add_right ih _)

/-! ## Section 2: General `{+, *}` Arithmetic Formulas -/

/-- General binary `{+, *}` arithmetic formula over coefficient type `R` in `n` variables. -/
inductive ArithFormula (R : Type*) (n : Nat) where
  -- Constant leaf `c : R`.
  | const : R → ArithFormula R n
  -- Input variable leaf `X_i` for `i : Fin n`.
  | var : Fin n → ArithFormula R n
  -- Binary addition gate `a + b`.
  | add : ArithFormula R n → ArithFormula R n → ArithFormula R n
  -- Binary multiplication gate `a * b`.
  | mul : ArithFormula R n → ArithFormula R n → ArithFormula R n
  deriving DecidableEq

namespace ArithFormula

/-- Leaf count (`leafSize`) of an `ArithFormula R n`. -/
def leafSize {R : Type*} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 1
  | .var _ => 1
  | .add a b => a.leafSize + b.leafSize
  | .mul a b => a.leafSize + b.leafSize

/-- Total gate-and-leaf count (`nodeSize`) of an `ArithFormula R n`. -/
def nodeSize {R : Type*} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 1
  | .var _ => 1
  | .add a b => 1 + a.nodeSize + b.nodeSize
  | .mul a b => 1 + a.nodeSize + b.nodeSize

/-- Every `ArithFormula` has strictly positive `leafSize`. -/
theorem leafSize_pos {R : Type*} {n : Nat} : ∀ F : ArithFormula R n, 0 < F.leafSize
  | .const _ | .var _ => Nat.one_pos
  | .add a _ | .mul a _ => Nat.add_pos_left (leafSize_pos a) _

/-- Exact relation between `nodeSize` and `leafSize`: `nodeSize F + 1 = 2 * leafSize F`. -/
theorem nodeSize_add_one_eq_two_leafSize {R : Type*} {n : Nat} :
    ∀ F : ArithFormula R n, F.nodeSize + 1 = 2 * F.leafSize
  | .const _ | .var _ => rfl
  | .add a b | .mul a b => by
      have ha := nodeSize_add_one_eq_two_leafSize a
      have hb := nodeSize_add_one_eq_two_leafSize b
      simp only [nodeSize, leafSize]
      omega

/-- Every `ArithFormula` satisfies `leafSize F ≤ nodeSize F`. -/
theorem leafSize_le_nodeSize {R : Type*} {n : Nat} (F : ArithFormula R n) :
    F.leafSize ≤ F.nodeSize := by
  have h := F.nodeSize_add_one_eq_two_leafSize
  have hp := F.leafSize_pos
  omega

/-- Every `ArithFormula` satisfies `nodeSize F ≤ 2 * leafSize F`. -/
theorem nodeSize_le_two_leafSize {R : Type*} {n : Nat} (F : ArithFormula R n) :
    F.nodeSize ≤ 2 * F.leafSize := by
  have h := F.nodeSize_add_one_eq_two_leafSize
  omega

/-- Binary tree depth (`depth`) of an `ArithFormula R n` (`0` at leaves). -/
def depth {R : Type*} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .add a b => 1 + max a.depth b.depth
  | .mul a b => 1 + max a.depth b.depth

/-- Multiplicative product depth (`prodDepth`) of an `ArithFormula R n`: counts `mul` gates along
root-to-leaf paths without charging `add` gates. -/
def prodDepth {R : Type*} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .add a b => max a.prodDepth b.prodDepth
  | .mul a b => 1 + max a.prodDepth b.prodDepth

/-- Every `ArithFormula` has `prodDepth F ≤ depth F`. -/
theorem prodDepth_le_depth {R : Type*} {n : Nat} :
    ∀ F : ArithFormula R n, F.prodDepth ≤ F.depth
  | .const _ | .var _ => Nat.le_refl 0
  | .add a b =>
      (max_le_max (prodDepth_le_depth a) (prodDepth_le_depth b)).trans (Nat.le_add_left _ 1)
  | .mul a b => Nat.add_le_add_left (max_le_max (prodDepth_le_depth a) (prodDepth_le_depth b)) 1

/-- Formal syntactic degree of an `ArithFormula R n` (`0` on constants, `1` on variables). -/
def degree {R : Type*} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 0
  | .var _ => 1
  | .add a b => max a.degree b.degree
  | .mul a b => a.degree + b.degree

/-- Syntactic variable support `vars` appearing in an `ArithFormula R n`. -/
def vars {R : Type*} {n : Nat} : ArithFormula R n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .add a b => a.vars ∪ b.vars
  | .mul a b => a.vars ∪ b.vars

/-- Evaluate an `ArithFormula R n` in any commutative semiring `S` via `φ : R →+* S`. -/
def evalRing {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) : ArithFormula R n → S
  | .const c => φ c
  | .var i => x i
  | .add a b => a.evalRing φ x + b.evalRing φ x
  | .mul a b => a.evalRing φ x * b.evalRing φ x

/-- Pointwise evaluation of `F : ArithFormula R n` at `x : Fin n → R`. -/
def eval {R : Type*} [CommSemiring R] {n : Nat} (F : ArithFormula R n) (x : Fin n → R) : R :=
  F.evalRing (RingHom.id R) x

/-- Formal multivariate polynomial in `MvPolynomial (Fin n) R` computed by `F : ArithFormula R n`. -/
noncomputable def toMvPoly {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : MvPolynomial (Fin n) R :=
  F.evalRing MvPolynomial.C MvPolynomial.X

/-- Simp equation for `(const c).toMvPoly`. -/
@[simp] theorem toMvPoly_const {R : Type*} [CommSemiring R] {n : Nat} (c : R) :
    (ArithFormula.const c : ArithFormula R n).toMvPoly = MvPolynomial.C c := rfl

/-- Simp equation for `(var i).toMvPoly`. -/
@[simp] theorem toMvPoly_var {R : Type*} [CommSemiring R] {n : Nat} (i : Fin n) :
    (ArithFormula.var i : ArithFormula R n).toMvPoly = MvPolynomial.X i := rfl

/-- Simp equation for `(add a b).toMvPoly`. -/
@[simp] theorem toMvPoly_add {R : Type*} [CommSemiring R] {n : Nat}
    (a b : ArithFormula R n) :
    (ArithFormula.add a b).toMvPoly = a.toMvPoly + b.toMvPoly := rfl

/-- Simp equation for `(mul a b).toMvPoly`. -/
@[simp] theorem toMvPoly_mul {R : Type*} [CommSemiring R] {n : Nat}
    (a b : ArithFormula R n) :
    (ArithFormula.mul a b).toMvPoly = a.toMvPoly * b.toMvPoly := rfl

/-- Evaluating `F.toMvPoly` at `x : Fin n → R` equals `F.eval x`. -/
@[simp] theorem eval_toMvPoly {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) (x : Fin n → R) :
    MvPolynomial.eval x F.toMvPoly = F.eval x := by
  induction F with
  | const c => simp [toMvPoly, eval, evalRing]
  | var i => simp [toMvPoly, eval, evalRing]
  | add a b iha ihb =>
      simp only [toMvPoly, eval, evalRing, MvPolynomial.eval_add] at iha ihb ⊢
      rw [iha, ihb]
  | mul a b iha ihb =>
      simp only [toMvPoly, eval, evalRing, MvPolynomial.eval_mul] at iha ihb ⊢
      rw [iha, ihb]

/-- Any ring homomorphism evaluation `F.evalRing φ x` equals `MvPolynomial.eval₂ φ x F.toMvPoly`. -/
theorem evalRing_eq_eval₂_toMvPoly {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) :
    ∀ F : ArithFormula R n, F.evalRing φ x = MvPolynomial.eval₂ φ x F.toMvPoly
  | .const c => by simp [evalRing]
  | .var i => by simp [evalRing]
  | .add a b => by
      simp only [evalRing, toMvPoly_add, MvPolynomial.eval₂_add]
      rw [evalRing_eq_eval₂_toMvPoly φ x a, evalRing_eq_eval₂_toMvPoly φ x b]
  | .mul a b => by
      simp only [evalRing, toMvPoly_mul, MvPolynomial.eval₂_mul]
      rw [evalRing_eq_eval₂_toMvPoly φ x a, evalRing_eq_eval₂_toMvPoly φ x b]

/-- Total degree of `F.toMvPoly` is bounded above by the formal syntactic degree `F.degree`. -/
theorem totalDegree_toMvPoly_le {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ F : ArithFormula R n, F.toMvPoly.totalDegree ≤ F.degree
  | .const c => by simp [degree]
  | .var i => by
      simpa [degree, MvPolynomial.X] using
        MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)
  | .add a b =>
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le_max (totalDegree_toMvPoly_le a) (totalDegree_toMvPoly_le b))
  | .mul a b =>
      (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_toMvPoly_le a) (totalDegree_toMvPoly_le b))

end ArithFormula

/-! ## Section 3: One-Hole Contexts Over Commutative Semirings -/

/-- One-hole context inside an `ArithFormula R n`, tracking the path from the root to a
designated subformula. -/
inductive ArithFormulaCtx (R : Type*) (n : Nat) where
  -- Empty context (hole at the root).
  | hole : ArithFormulaCtx R n
  -- Hole inside the left summand of `+`.
  | addL : ArithFormulaCtx R n → ArithFormula R n → ArithFormulaCtx R n
  -- Hole inside the right summand of `+`.
  | addR : ArithFormula R n → ArithFormulaCtx R n → ArithFormulaCtx R n
  -- Hole inside the left factor of `*`.
  | mulL : ArithFormulaCtx R n → ArithFormula R n → ArithFormulaCtx R n
  -- Hole inside the right factor of `*`.
  | mulR : ArithFormula R n → ArithFormulaCtx R n → ArithFormulaCtx R n
  deriving DecidableEq

namespace ArithFormulaCtx

/-- Plug subformula `u` into the single hole of context `E`. -/
def plug {R : Type*} {n : Nat} : ArithFormulaCtx R n → ArithFormula R n → ArithFormula R n
  | .hole, u => u
  | .addL E r, u => .add (E.plug u) r
  | .addR l E, u => .add l (E.plug u)
  | .mulL E r, u => .mul (E.plug u) r
  | .mulR l E, u => .mul l (E.plug u)

/-- Compose two one-hole contexts: `(E.comp E').plug u = E.plug (E'.plug u)`. -/
def comp {R : Type*} {n : Nat} : ArithFormulaCtx R n → ArithFormulaCtx R n → ArithFormulaCtx R n
  | .hole, E' => E'
  | .addL E r, E' => .addL (E.comp E') r
  | .addR l E, E' => .addR l (E.comp E')
  | .mulL E r, E' => .mulL (E.comp E') r
  | .mulR l E, E' => .mulR l (E.comp E')

/-- Composition law for `ArithFormulaCtx.plug`. -/
theorem plug_comp {R : Type*} {n : Nat} :
    ∀ (E E' : ArithFormulaCtx R n) (u : ArithFormula R n),
      (E.comp E').plug u = E.plug (E'.plug u)
  | .hole, _, _ => rfl
  | .addL E r, E', u => congrArg (fun x => ArithFormula.add x r) (E.plug_comp E' u)
  | .addR l E, E', u => congrArg (ArithFormula.add l) (E.plug_comp E' u)
  | .mulL E r, E', u => congrArg (fun x => ArithFormula.mul x r) (E.plug_comp E' u)
  | .mulR l E, E', u => congrArg (ArithFormula.mul l) (E.plug_comp E' u)

/-- Product of all multiplicative sibling subformulas along the path of `E`. -/
def sideProd {R : Type*} [One R] {n : Nat} : ArithFormulaCtx R n → ArithFormula R n
  | .hole => .const 1
  | .addL E _ => E.sideProd
  | .addR _ E => E.sideProd
  | .mulL E r => .mul E.sideProd r
  | .mulR l E => .mul l E.sideProd

/-- Number of original leaves outside the hole in context `E` (`0` iff `E = .hole`). -/
def weight {R : Type*} {n : Nat} : ArithFormulaCtx R n → Nat
  | .hole => 0
  | .addL E r => E.weight + r.leafSize
  | .addR l E => l.leafSize + E.weight
  | .mulL E r => E.weight + r.leafSize
  | .mulR l E => l.leafSize + E.weight

/-- Exact leaf-size accounting: `(E.plug u).leafSize = E.weight + u.leafSize`. -/
theorem leafSize_plug {R : Type*} {n : Nat} :
    ∀ (E : ArithFormulaCtx R n) (u : ArithFormula R n),
      (E.plug u).leafSize = E.weight + u.leafSize
  | .hole, _ => (Nat.zero_add _).symm
  | .addL E r, u => by
      simp only [plug, weight, ArithFormula.leafSize, leafSize_plug E u]; omega
  | .addR l E, u => by
      simp only [plug, weight, ArithFormula.leafSize, leafSize_plug E u]; omega
  | .mulL E r, u => by
      simp only [plug, weight, ArithFormula.leafSize, leafSize_plug E u]; omega
  | .mulR l E, u => by
      simp only [plug, weight, ArithFormula.leafSize, leafSize_plug E u]; omega

/-- `E.sideProd.leafSize` never exceeds `E.weight + 1`. -/
theorem sideProd_leafSize_le {R : Type*} [One R] {n : Nat} :
    ∀ E : ArithFormulaCtx R n, E.sideProd.leafSize ≤ E.weight + 1
  | .hole => Nat.le_refl 1
  | .addL E r => (sideProd_leafSize_le E).trans (by simp [weight])
  | .addR l E => (sideProd_leafSize_le E).trans (by simp [weight])
  | .mulL E r => by
      have ih := sideProd_leafSize_le E
      simp only [sideProd, weight, ArithFormula.leafSize]
      omega
  | .mulR l E => by
      have ih := sideProd_leafSize_le E
      simp only [sideProd, weight, ArithFormula.leafSize]
      omega

/-- Exact linearity of one-hole context substitution over every commutative semiring `R`:
`(E.plug u).toMvPoly = (E.plug (.const 0)).toMvPoly + E.sideProd.toMvPoly * u.toMvPoly`. -/
theorem plug_toMvPoly_eq {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ (E : ArithFormulaCtx R n) (u : ArithFormula R n),
      (E.plug u).toMvPoly = (E.plug (.const 0)).toMvPoly + E.sideProd.toMvPoly * u.toMvPoly
  | .hole, u => by simp [plug, sideProd]
  | .addL E r, u => by
      simp only [plug, sideProd, ArithFormula.toMvPoly_add, plug_toMvPoly_eq E u]
      ring
  | .addR l E, u => by
      simp only [plug, sideProd, ArithFormula.toMvPoly_add, plug_toMvPoly_eq E u]
      ring
  | .mulL E r, u => by
      simp only [plug, sideProd, ArithFormula.toMvPoly_mul, plug_toMvPoly_eq E u]
      ring
  | .mulR l E, u => by
      simp only [plug, sideProd, ArithFormula.toMvPoly_mul, plug_toMvPoly_eq E u]
      ring

/-- Replacing `u` by `.const 0` in `E` preserves inclusion in `(E.plug u).vars`. -/
theorem plug_zero_vars_subset {R : Type*} [Zero R] {n : Nat} :
    ∀ (E : ArithFormulaCtx R n) (u : ArithFormula R n),
      (E.plug (.const 0)).vars ⊆ (E.plug u).vars
  | .hole, _ => Finset.empty_subset _
  | .addL E _, u => Finset.union_subset_union_left (plug_zero_vars_subset E u)
  | .addR _ E, u => Finset.union_subset_union_right (plug_zero_vars_subset E u)
  | .mulL E _, u => Finset.union_subset_union_left (plug_zero_vars_subset E u)
  | .mulR _ E, u => Finset.union_subset_union_right (plug_zero_vars_subset E u)

/-- Every variable in `E.sideProd` or `u` also belongs to `(E.plug u).vars`. -/
theorem sideProd_union_vars_subset {R : Type*} [One R] {n : Nat} :
    ∀ (E : ArithFormulaCtx R n) (u : ArithFormula R n),
      E.sideProd.vars ∪ u.vars ⊆ (E.plug u).vars
  | .hole, _ => by simp [plug, sideProd, ArithFormula.vars]
  | .addL E _, u => (sideProd_union_vars_subset E u).trans Finset.subset_union_left
  | .addR _ E, u => (sideProd_union_vars_subset E u).trans Finset.subset_union_right
  | .mulL E r, u => by
      simp only [plug, sideProd, ArithFormula.vars]
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | hu
      · rcases Finset.mem_union.mp h1 with hs | hr
        · exact Finset.mem_union_left _
            (sideProd_union_vars_subset E u (Finset.mem_union_left _ hs))
        · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _
          (sideProd_union_vars_subset E u (Finset.mem_union_right _ hu))
  | .mulR l E, u => by
      simp only [plug, sideProd, ArithFormula.vars]
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | hu
      · rcases Finset.mem_union.mp h1 with hl | hs
        · exact Finset.mem_union_left _ hl
        · exact Finset.mem_union_right _
            (sideProd_union_vars_subset E u (Finset.mem_union_left _ hs))
      · exact Finset.mem_union_right _
          (sideProd_union_vars_subset E u (Finset.mem_union_right _ hu))

/-- Formal syntactic degree never increases when replacing `u` by `.const 0` or extracting
`E.sideProd * u`. -/
theorem plug_degree_invariants {R : Type*} [Zero R] [One R] {n : Nat} :
    ∀ (E : ArithFormulaCtx R n) (u : ArithFormula R n),
      (E.plug (.const 0)).degree ≤ (E.plug u).degree ∧
      E.sideProd.degree + u.degree ≤ (E.plug u).degree
  | .hole, u => by simp [plug, sideProd, ArithFormula.degree]
  | .addL E r, u => by
      obtain ⟨h0, hs⟩ := plug_degree_invariants E u
      simp only [plug, sideProd, ArithFormula.degree]
      exact ⟨max_le_max_right _ h0, hs.trans (le_max_left _ _)⟩
  | .addR l E, u => by
      obtain ⟨h0, hs⟩ := plug_degree_invariants E u
      simp only [plug, sideProd, ArithFormula.degree]
      exact ⟨max_le_max_left _ h0, hs.trans (le_max_right _ _)⟩
  | .mulL E r, u => by
      obtain ⟨h0, hs⟩ := plug_degree_invariants E u
      simp only [plug, sideProd, ArithFormula.degree]
      exact ⟨Nat.add_le_add_right h0 _, by omega⟩
  | .mulR l E, u => by
      obtain ⟨h0, hs⟩ := plug_degree_invariants E u
      simp only [plug, sideProd, ArithFormula.degree]
      exact ⟨Nat.add_le_add_left h0 _, by omega⟩

end ArithFormulaCtx

/-! ## Section 4: Centroid Decomposition & Logarithmic-Depth Formula Balancing -/

/-- Result of centroid search inside `F`: one-hole context `E`, binary operator tag `isMul`,
and left/right subformulas `left`, `right`. -/
structure CentroidSplit (R : Type*) (n : Nat) where
  -- Surrounding one-hole context from the root to the centroid node.
  ctx : ArithFormulaCtx R n
  -- `true` if the centroid gate is `.mul`, `false` if `.add`.
  isMul : Bool
  -- Left child of the centroid gate.
  left : ArithFormula R n
  -- Right child of the centroid gate.
  right : ArithFormula R n

namespace CentroidSplit

/-- Binary node at the centroid hole (`mul` when `isMul = true`, `add` when `isMul = false`). -/
def node {R : Type*} {n : Nat} (s : CentroidSplit R n) : ArithFormula R n :=
  if s.isMul then .mul s.left s.right else .add s.left s.right

end CentroidSplit

-- Walk down the heavier child in `leafSize` while child size exceeds `thresh`.
private def walkCentroid {R : Type*} {n : Nat} (thresh : Nat)
    (E : ArithFormulaCtx R n) : ArithFormula R n → CentroidSplit R n
  | .const c => ⟨E, false, .const c, .const c⟩
  | .var i => ⟨E, false, .var i, .var i⟩
  | .add a b =>
      if thresh < a.leafSize then
        walkCentroid thresh (E.comp (.addL .hole b)) a
      else if thresh < b.leafSize then
        walkCentroid thresh (E.comp (.addR a .hole)) b
      else
        ⟨E, false, a, b⟩
  | .mul a b =>
      if thresh < a.leafSize then
        walkCentroid thresh (E.comp (.mulL .hole b)) a
      else if thresh < b.leafSize then
        walkCentroid thresh (E.comp (.mulR a .hole)) b
      else
        ⟨E, true, a, b⟩

private theorem walkCentroid_spec {R : Type*} {n : Nat} (thresh : Nat)
    (_ht : 1 ≤ thresh) (E : ArithFormulaCtx R n) (u : ArithFormula R n)
    (hu : thresh < u.leafSize) :
    let sp := walkCentroid thresh E u
    sp.ctx.plug sp.node = E.plug u ∧
    thresh < sp.node.leafSize ∧
    sp.left.leafSize ≤ thresh ∧
    sp.right.leafSize ≤ thresh := by
  induction u generalizing E with
  | const _ =>
      simp only [ArithFormula.leafSize] at hu
      omega
  | var _ =>
      simp only [ArithFormula.leafSize] at hu
      omega
  | add a b iha ihb =>
      by_cases ha : thresh < a.leafSize
      · have ih := iha (E.comp (.addL .hole b)) ha
        simpa only [walkCentroid, ha, ↓reduceIte, ArithFormulaCtx.plug_comp,
          ArithFormulaCtx.plug] using ih
      · by_cases hb : thresh < b.leafSize
        · have ih := ihb (E.comp (.addR a .hole)) hb
          simpa only [walkCentroid, ha, hb, ↓reduceIte, ArithFormulaCtx.plug_comp,
            ArithFormulaCtx.plug] using ih
        · dsimp only
          unfold walkCentroid
          simp only [ha, hb, ↓reduceIte, CentroidSplit.node, Bool.false_eq_true]
          exact ⟨trivial, hu, Nat.le_of_not_lt ha, Nat.le_of_not_lt hb⟩
  | mul a b iha ihb =>
      by_cases ha : thresh < a.leafSize
      · have ih := iha (E.comp (.mulL .hole b)) ha
        simpa only [walkCentroid, ha, ↓reduceIte, ArithFormulaCtx.plug_comp,
          ArithFormulaCtx.plug] using ih
      · by_cases hb : thresh < b.leafSize
        · have ih := ihb (E.comp (.mulR a .hole)) hb
          simpa only [walkCentroid, ha, hb, ↓reduceIte, ArithFormulaCtx.plug_comp,
            ArithFormulaCtx.plug] using ih
        · dsimp only
          unfold walkCentroid
          simp only [ha, hb, ↓reduceIte, CentroidSplit.node]
          exact ⟨trivial, hu, Nat.le_of_not_lt ha, Nat.le_of_not_lt hb⟩

/-- **Centroid Splitting Theorem (`exists_centroid_split`):**
For every `F : ArithFormula R n` with `2 ≤ F.leafSize`, `walkCentroid (F.leafSize / 2) .hole F`
locates a one-hole context `E` and binary subformula `node = left op right` such that
`E.plug node = F`, `F.leafSize / 2 < node.leafSize`, and both `left.leafSize, right.leafSize ≤
F.leafSize / 2`. -/
theorem exists_centroid_split {R : Type*} {n : Nat} (F : ArithFormula R n)
    (hF : 2 ≤ F.leafSize) :
    let sp := walkCentroid (F.leafSize / 2) .hole F
    sp.ctx.plug sp.node = F ∧
    F.leafSize / 2 < sp.node.leafSize ∧
    sp.left.leafSize ≤ F.leafSize / 2 ∧
    sp.right.leafSize ≤ F.leafSize / 2 :=
  walkCentroid_spec (F.leafSize / 2) (by omega) .hole F (by omega)

-- Quadratic size inequality used in centroid balancing: for `s ≥ 4`, `1 ≤ w ≤ (s-1)/2`,
-- `a + b = s - w`, `a ≤ s/2`, `b ≤ s/2`, we have `2*(w+1)^2 + a^2 + b^2 ≤ s^2`.
private theorem centroid_quadratic_bound {s w a b : Nat} (hs : 4 ≤ s) (hw1 : 1 ≤ w)
    (hw2 : w ≤ (s - 1) / 2) (hab : a + b = s - w) (ha : a ≤ s / 2) (hb : b ≤ s / 2) :
    2 * (w + 1) ^ 2 + a ^ 2 + b ^ 2 ≤ s ^ 2 := by
  have hmax : a ^ 2 + b ^ 2 ≤ (s / 2) ^ 2 + (s - w - s / 2) ^ 2 := by
    have hlow : s - w - s / 2 ≤ a := by omega
    have hle_sum : s / 2 ≤ s - w := by omega
    have ha_le : a ≤ s - w := by omega
    have hge1 : (0 : Int) ≤ (s / 2 : Nat) - (a : Int) := by omega
    have hge2 : (0 : Int) ≤ (a : Int) - ((s - w - s / 2 : Nat) : Int) := by omega
    have hprod : ((s / 2 : Nat) - (a : Int)) * ((a : Int) - ((s - w - s / 2 : Nat) : Int)) ≥ 0 :=
      mul_nonneg hge1 hge2
    zify [hle_sum, ha_le] at hprod ⊢
    nlinarith
  have hsplit : 2 * (w + 1) ^ 2 + (s / 2) ^ 2 + (s - w - s / 2) ^ 2 ≤ s ^ 2 := by
    rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 2 ≤ m := by omega
      have hhalf : (m + m) / 2 = m := by omega
      rw [hhalf] at hmax ⊢
      have hwm : w ≤ m - 1 := by omega
      have hsub : m + m - w - m = m - w := by omega
      rw [hsub]
      have hconv : ((w : Int) - 1) * ((m : Int) - 1 - (w : Int)) ≥ 0 :=
        mul_nonneg (by omega) (by omega)
      have hwm' : w ≤ m := by omega
      zify [hwm'] at hconv ⊢
      nlinarith
    · have hm : 2 ≤ m := by omega
      have hhalf : (2 * m + 1) / 2 = m := by omega
      rw [hhalf] at hmax ⊢
      have hwm : w ≤ m := by omega
      have hsub : 2 * m + 1 - w - m = m + 1 - w := by omega
      rw [hsub]
      have hconv : ((w : Int) - 1) * ((m : Int) - (w : Int)) ≥ 0 :=
        mul_nonneg (by omega) (by omega)
      have hwm1 : w ≤ m + 1 := by omega
      zify [hwm1] at hconv ⊢
      nlinarith
  omega

private theorem centroid_left_lt {R : Type*} {n : Nat} (F : ArithFormula R n)
    (hF : 3 ≤ F.leafSize) :
    (walkCentroid (F.leafSize / 2) .hole F).left.leafSize < F.leafSize := by
  have hsp := exists_centroid_split F (by omega)
  dsimp only at hsp
  have hla := hsp.2.2.1
  omega

private theorem centroid_right_lt {R : Type*} {n : Nat} (F : ArithFormula R n)
    (hF : 3 ≤ F.leafSize) :
    (walkCentroid (F.leafSize / 2) .hole F).right.leafSize < F.leafSize := by
  have hsp := exists_centroid_split F (by omega)
  dsimp only at hsp
  have hrb := hsp.2.2.2
  omega

private theorem centroid_ctx_zero_lt {R : Type*} [Zero R] {n : Nat} (F : ArithFormula R n)
    (hF : 3 ≤ F.leafSize) :
    ((walkCentroid (F.leafSize / 2) .hole F).ctx.plug (.const 0)).leafSize < F.leafSize := by
  have hsp := exists_centroid_split F (by omega)
  dsimp only at hsp
  have hplug := (walkCentroid (F.leafSize / 2) .hole F).ctx.leafSize_plug
    (walkCentroid (F.leafSize / 2) .hole F).node
  rw [hsp.1] at hplug
  have h0 := (walkCentroid (F.leafSize / 2) .hole F).ctx.leafSize_plug (.const (0 : R))
  have h0c : (ArithFormula.const (0 : R) : ArithFormula R n).leafSize = 1 := rfl
  rw [h0c] at h0
  have hgt := hsp.2.1
  omega

private theorem centroid_sideProd_lt {R : Type*} [One R] {n : Nat} (F : ArithFormula R n)
    (hF : 3 ≤ F.leafSize) :
    (walkCentroid (F.leafSize / 2) .hole F).ctx.sideProd.leafSize < F.leafSize := by
  have hsp := exists_centroid_split F (by omega)
  dsimp only at hsp
  have hplug := (walkCentroid (F.leafSize / 2) .hole F).ctx.leafSize_plug
    (walkCentroid (F.leafSize / 2) .hole F).node
  rw [hsp.1] at hplug
  have hs := (walkCentroid (F.leafSize / 2) .hole F).ctx.sideProd_leafSize_le
  have hgt := hsp.2.1
  omega

/-- **Raz Lemma 2.1 Centroid Formula Balancing (`balanceFormula`):**
Given any general `{+, *}` arithmetic formula `F : ArithFormula R n` over a commutative semiring
`R`, recursively balances `F` into an equivalent formula of size `≤ 2 * F.leafSize ^ 2`,
depth `≤ 3 * ceilLog2 F.leafSize`, and product-depth `≤ 2 * ceilLog2 F.leafSize`. -/
def balanceFormula {R : Type*} [Zero R] [One R] {n : Nat} (F : ArithFormula R n) :
    ArithFormula R n :=
  if hF : F.leafSize ≤ 2 then
    F
  else
    let sp := walkCentroid (F.leafSize / 2) .hole F
    let op := fun x y => if sp.isMul then ArithFormula.mul x y else ArithFormula.add x y
    if sp.ctx.weight = 0 then
      op (balanceFormula sp.left) (balanceFormula sp.right)
    else
      .add (balanceFormula (sp.ctx.plug (.const 0)))
        (.mul (balanceFormula sp.ctx.sideProd)
          (op (balanceFormula sp.left) (balanceFormula sp.right)))
termination_by F.leafSize
decreasing_by
  · exact centroid_left_lt F (by omega)
  · exact centroid_right_lt F (by omega)
  · exact centroid_ctx_zero_lt F (by omega)
  · exact centroid_sideProd_lt F (by omega)
  · exact centroid_left_lt F (by omega)
  · exact centroid_right_lt F (by omega)

private theorem nat_add_sq_bound (a b L R s : Nat) (hab : a + b = s)
    (hL : L ≤ 2 * a ^ 2) (hR : R ≤ 2 * b ^ 2) : L + R ≤ 2 * s ^ 2 := by
  have h1 : a ^ 2 + b ^ 2 ≤ s ^ 2 := by
    have : (a + b) ^ 2 = s ^ 2 := by rw [hab]
    nlinarith
  omega

private theorem nodeSize_sq_bound (G_ls G_ns F_ls F_ns : Nat)
    (hG : G_ns + 1 = 2 * G_ls) (hF : F_ns + 1 = 2 * F_ls)
    (hle : G_ls ≤ 2 * F_ls ^ 2) (hpos : 2 ≤ F_ls) :
    G_ns ≤ 2 * F_ns ^ 2 := by
  have hFns : 3 ≤ F_ns := by omega
  have hsq : 4 * F_ls ^ 2 = (F_ns + 1) ^ 2 := by rw [hF]; ring
  nlinarith

private theorem balanceFormula_of_le {R : Type*} [Zero R] [One R] {n : Nat}
    (F : ArithFormula R n) (hF : F.leafSize ≤ 2) :
    balanceFormula F = F := by
  conv_lhs => rw [balanceFormula]
  simp [hF]

private theorem balanceFormula_of_hole {R : Type*} [Zero R] [One R] {n : Nat}
    (F : ArithFormula R n) (hF : ¬ F.leafSize ≤ 2)
    (hw : (walkCentroid (F.leafSize / 2) .hole F).ctx.weight = 0) :
    balanceFormula F =
      let sp := walkCentroid (F.leafSize / 2) .hole F
      if sp.isMul then ArithFormula.mul (balanceFormula sp.left) (balanceFormula sp.right)
      else ArithFormula.add (balanceFormula sp.left) (balanceFormula sp.right) := by
  conv_lhs => rw [balanceFormula]
  simp [hF, hw]

private theorem balanceFormula_of_ctx {R : Type*} [Zero R] [One R] {n : Nat}
    (F : ArithFormula R n) (hF : ¬ F.leafSize ≤ 2)
    (hw : (walkCentroid (F.leafSize / 2) .hole F).ctx.weight ≠ 0) :
    balanceFormula F =
      let sp := walkCentroid (F.leafSize / 2) .hole F
      .add (balanceFormula (sp.ctx.plug (.const 0)))
        (.mul (balanceFormula sp.ctx.sideProd)
          (if sp.isMul then ArithFormula.mul (balanceFormula sp.left) (balanceFormula sp.right)
           else ArithFormula.add (balanceFormula sp.left) (balanceFormula sp.right))) := by
  conv_lhs => rw [balanceFormula]
  simp [hF, hw]

/-- **Complete Specification of `balanceFormula` (`balanceFormula_spec`):**
Over every commutative semiring `R`:
1. Exact polynomial preservation: `(balanceFormula F).toMvPoly = F.toMvPoly`.
2. Quadratic leaf-size & node-size bounds: `leafSize ≤ 2 * F.leafSize ^ 2` and
   `nodeSize ≤ 2 * F.nodeSize ^ 2`.
3. Logarithmic depth & product-depth bounds: `depth ≤ 3 * ceilLog2 F.leafSize` and
   `prodDepth ≤ 2 * ceilLog2 F.leafSize`.
4. Support & syntactic degree preservation: `vars ⊆ F.vars` and `degree ≤ F.degree`. -/
theorem balanceFormula_spec {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ F : ArithFormula R n,
      (balanceFormula F).toMvPoly = F.toMvPoly ∧
      (balanceFormula F).leafSize ≤ 2 * F.leafSize ^ 2 ∧
      (balanceFormula F).nodeSize ≤ 2 * F.nodeSize ^ 2 ∧
      (balanceFormula F).depth ≤ 3 * ceilLog2 F.leafSize ∧
      (balanceFormula F).prodDepth ≤ 2 * ceilLog2 F.leafSize ∧
      (balanceFormula F).vars ⊆ F.vars ∧
      (balanceFormula F).degree ≤ F.degree := by
  intro F
  induction hsz : F.leafSize using Nat.strongRecOn generalizing F with
  | ind m ih =>
      subst hsz
      by_cases hF : F.leafSize ≤ 2
      · rw [balanceFormula_of_le F hF]
        have hnode_sq : F.nodeSize ≤ 2 * F.nodeSize ^ 2 := by
          have hp := F.leafSize_pos
          have hn := F.nodeSize_add_one_eq_two_leafSize
          nlinarith
        have hdepth : F.depth ≤ 3 * ceilLog2 F.leafSize := by
          rcases F with _ | _ | ⟨a, b⟩ | ⟨a, b⟩
          · simp [ArithFormula.depth]
          · simp [ArithFormula.depth]
          · simp only [ArithFormula.leafSize] at hF
            have ha := a.leafSize_pos; have hb := b.leafSize_pos
            have ha1 : a.leafSize = 1 := by omega
            have hb1 : b.leafSize = 1 := by omega
            have da0 : a.depth = 0 := by
              cases a with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at ha1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have db0 : b.depth = 0 := by
              cases b with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at hb1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have hc2 : ceilLog2 2 = 1 := by decide
            simp [ArithFormula.depth, ArithFormula.leafSize, da0, db0, ha1, hb1, hc2]
          · simp only [ArithFormula.leafSize] at hF
            have ha := a.leafSize_pos; have hb := b.leafSize_pos
            have ha1 : a.leafSize = 1 := by omega
            have hb1 : b.leafSize = 1 := by omega
            have da0 : a.depth = 0 := by
              cases a with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at ha1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have db0 : b.depth = 0 := by
              cases b with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at hb1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have hc2 : ceilLog2 2 = 1 := by decide
            simp [ArithFormula.depth, ArithFormula.leafSize, da0, db0, ha1, hb1, hc2]
        have hpdepth : F.prodDepth ≤ 2 * ceilLog2 F.leafSize := by
          rcases F with _ | _ | ⟨a, b⟩ | ⟨a, b⟩
          · simp [ArithFormula.prodDepth]
          · simp [ArithFormula.prodDepth]
          · simp only [ArithFormula.leafSize] at hF
            have ha := a.leafSize_pos; have hb := b.leafSize_pos
            have ha1 : a.leafSize = 1 := by omega
            have hb1 : b.leafSize = 1 := by omega
            have da0 : a.prodDepth = 0 := by
              cases a with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at ha1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have db0 : b.prodDepth = 0 := by
              cases b with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at hb1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            simp [ArithFormula.prodDepth, da0, db0]
          · simp only [ArithFormula.leafSize] at hF
            have ha := a.leafSize_pos; have hb := b.leafSize_pos
            have ha1 : a.leafSize = 1 := by omega
            have hb1 : b.leafSize = 1 := by omega
            have da0 : a.prodDepth = 0 := by
              cases a with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at ha1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have db0 : b.prodDepth = 0 := by
              cases b with | const _ | var _ => rfl | add x y | mul x y =>
                simp [ArithFormula.leafSize] at hb1
                have := x.leafSize_pos; have := y.leafSize_pos; omega
            have hc2 : ceilLog2 2 = 1 := by decide
            simp [ArithFormula.prodDepth, ArithFormula.leafSize, da0, db0, ha1, hb1, hc2]
        exact ⟨rfl, by nlinarith [F.leafSize_pos], hnode_sq, hdepth, hpdepth,
          Finset.Subset.refl _, Nat.le_refl _⟩
      · have hF3 : 3 ≤ F.leafSize := by omega
        have hsp := exists_centroid_split F (by omega)
        set sp := walkCentroid (F.leafSize / 2) .hole F
        dsimp only at hsp
        have hplug_ls := sp.ctx.leafSize_plug sp.node
        rw [hsp.1] at hplug_ls
        have hlt_l : sp.left.leafSize < F.leafSize := by omega
        have hlt_r : sp.right.leafSize < F.leafSize := by omega
        obtain ⟨hl_pol, hl_ls, _, hl_dep, hl_pdep, hl_vars, hl_deg⟩ :=
          ih sp.left.leafSize hlt_l sp.left rfl
        obtain ⟨hr_pol, hr_ls, _, hr_dep, hr_pdep, hr_vars, hr_deg⟩ :=
          ih sp.right.leafSize hlt_r sp.right rfl
        have hclog_l : ceilLog2 sp.left.leafSize + 1 ≤ ceilLog2 F.leafSize :=
          (Nat.add_le_add_right (ceilLog2_mono hsp.2.2.1) 1).trans
            (ceilLog2_div_two_add_one_le (by omega))
        have hclog_r : ceilLog2 sp.right.leafSize + 1 ≤ ceilLog2 F.leafSize :=
          (Nat.add_le_add_right (ceilLog2_mono hsp.2.2.2) 1).trans
            (ceilLog2_div_two_add_one_le (by omega))
        have hvars_node : sp.node.vars ⊆ F.vars := by
          rw [← hsp.1]
          exact Finset.subset_union_right.trans (sp.ctx.sideProd_union_vars_subset sp.node)
        have hdeg_node : sp.node.degree ≤ F.degree := by
          rw [← hsp.1]
          exact Nat.le_trans (Nat.le_add_left _ _) (sp.ctx.plug_degree_invariants sp.node).2
        set L := balanceFormula sp.left
        set R_b := balanceFormula sp.right
        set G : ArithFormula R n := if sp.isMul then .mul L R_b else .add L R_b
        have hop_pol : G.toMvPoly = sp.node.toMvPoly := by
          dsimp only [G, CentroidSplit.node]
          cases sp.isMul <;> simp [L, R_b, hl_pol, hr_pol]
        have hop_ls : G.leafSize = L.leafSize + R_b.leafSize := by
          dsimp only [G]; cases sp.isMul <;> rfl
        have hsp_node_ls : sp.node.leafSize = sp.left.leafSize + sp.right.leafSize := by
          dsimp only [CentroidSplit.node]; cases sp.isMul <;> rfl
        have hop_dep : G.depth + 2 ≤ 3 * ceilLog2 F.leafSize := by
          have hmax : max L.depth R_b.depth + 3 ≤ 3 * ceilLog2 F.leafSize := by omega
          dsimp only [G]
          cases sp.isMul
          · simp only [Bool.false_eq_true, ↓reduceIte, ArithFormula.depth]; omega
          · simp only [↓reduceIte, ArithFormula.depth]; omega
        have hop_pdep : G.prodDepth + 1 ≤ 2 * ceilLog2 F.leafSize := by
          have hmax : max L.prodDepth R_b.prodDepth + 2 ≤ 2 * ceilLog2 F.leafSize := by omega
          dsimp only [G]
          cases sp.isMul
          · simp only [Bool.false_eq_true, ↓reduceIte, ArithFormula.prodDepth]; omega
          · simp only [↓reduceIte, ArithFormula.prodDepth]; omega
        have hop_vars : G.vars ⊆ sp.node.vars := by
          dsimp only [G, CentroidSplit.node]
          cases sp.isMul <;> simpa [ArithFormula.vars] using
            Finset.union_subset_union hl_vars hr_vars
        have hop_deg : G.degree ≤ sp.node.degree := by
          dsimp only [G, CentroidSplit.node]
          cases sp.isMul
          · simp only [Bool.false_eq_true, ↓reduceIte, ArithFormula.degree]
            exact max_le_max hl_deg hr_deg
          · simp only [↓reduceIte, ArithFormula.degree]
            exact Nat.add_le_add hl_deg hr_deg
        by_cases hw : sp.ctx.weight = 0
        · rw [balanceFormula_of_hole F hF hw]
          change G.toMvPoly = F.toMvPoly ∧ G.leafSize ≤ 2 * F.leafSize ^ 2 ∧
            G.nodeSize ≤ 2 * F.nodeSize ^ 2 ∧ G.depth ≤ 3 * ceilLog2 F.leafSize ∧
            G.prodDepth ≤ 2 * ceilLog2 F.leafSize ∧ G.vars ⊆ F.vars ∧ G.degree ≤ F.degree
          have hnl : sp.left.leafSize + sp.right.leafSize = F.leafSize := by omega
          have hls_sq : G.leafSize ≤ 2 * F.leafSize ^ 2 := by
            rw [hop_ls]
            exact nat_add_sq_bound sp.left.leafSize sp.right.leafSize L.leafSize R_b.leafSize
              F.leafSize hnl hl_ls hr_ls
          have hnode_eq_two : G.nodeSize ≤ 2 * F.nodeSize ^ 2 :=
            nodeSize_sq_bound G.leafSize G.nodeSize F.leafSize F.nodeSize
              G.nodeSize_add_one_eq_two_leafSize F.nodeSize_add_one_eq_two_leafSize hls_sq
              (by omega)
          have hctx_hole : sp.ctx = .hole := by
            cases hc : sp.ctx with
            | hole => rfl
            | addL E r =>
                rw [hc] at hw; simp only [ArithFormulaCtx.weight] at hw
                have := r.leafSize_pos; omega
            | addR l E =>
                rw [hc] at hw; simp only [ArithFormulaCtx.weight] at hw
                have := l.leafSize_pos; omega
            | mulL E r =>
                rw [hc] at hw; simp only [ArithFormulaCtx.weight] at hw
                have := r.leafSize_pos; omega
            | mulR l E =>
                rw [hc] at hw; simp only [ArithFormulaCtx.weight] at hw
                have := l.leafSize_pos; omega
          have hpol_eq : sp.node.toMvPoly = F.toMvPoly := by
            rw [← hsp.1, hctx_hole, ArithFormulaCtx.plug]
          exact ⟨hop_pol.trans hpol_eq, hls_sq, hnode_eq_two, by omega, by omega,
            hop_vars.trans hvars_node, hop_deg.trans hdeg_node⟩
        · have hw1 : 1 ≤ sp.ctx.weight := Nat.pos_of_ne_zero hw
          have hA_ls := sp.ctx.leafSize_plug (.const 0)
          simp only [ArithFormula.leafSize] at hA_ls
          have hB_ls := sp.ctx.sideProd_leafSize_le
          have hw2 : sp.ctx.weight ≤ (F.leafSize - 1) / 2 := by omega
          have hA_lt : (sp.ctx.plug (.const 0)).leafSize < F.leafSize := by omega
          have hB_lt : sp.ctx.sideProd.leafSize < F.leafSize := by omega
          obtain ⟨hA_pol, hA_sz, _, hA_dep, hA_pdep, hA_vars, hA_deg⟩ :=
            ih _ hA_lt (sp.ctx.plug (.const 0)) rfl
          obtain ⟨hB_pol, hB_sz, _, hB_dep, hB_pdep, hB_vars, hB_deg⟩ :=
            ih _ hB_lt sp.ctx.sideProd rfl
          set A := balanceFormula (sp.ctx.plug (.const 0))
          set B := balanceFormula sp.ctx.sideProd
          let Out : ArithFormula R n := .add A (.mul B G)
          have hA_half : (sp.ctx.plug (.const 0)).leafSize ≤ (F.leafSize + 1) / 2 := by omega
          have hB_half : sp.ctx.sideProd.leafSize ≤ (F.leafSize + 1) / 2 := by omega
          have hclog_A : ceilLog2 (sp.ctx.plug (.const 0)).leafSize + 1 ≤ ceilLog2 F.leafSize :=
            (Nat.add_le_add_right (ceilLog2_mono hA_half) 1).trans
              (ceilLog2_half_add_one_le (by omega))
          have hclog_B : ceilLog2 sp.ctx.sideProd.leafSize + 1 ≤ ceilLog2 F.leafSize :=
            (Nat.add_le_add_right (ceilLog2_mono hB_half) 1).trans
              (ceilLog2_half_add_one_le (by omega))
          have hpol : Out.toMvPoly = F.toMvPoly := by
            dsimp only [Out]
            simp only [ArithFormula.toMvPoly_add, ArithFormula.toMvPoly_mul]
            rw [hA_pol, hB_pol, hop_pol, ← sp.ctx.plug_toMvPoly_eq sp.node, hsp.1]
          have hls_total : Out.leafSize ≤ 2 * F.leafSize ^ 2 := by
            have hOut_ls : Out.leafSize = A.leafSize + (B.leafSize + (L.leafSize + R_b.leafSize)) := by
              dsimp only [Out, ArithFormula.leafSize]; rw [hop_ls]
            have hnd : sp.left.leafSize + sp.right.leafSize = F.leafSize - sp.ctx.weight := by omega
            by_cases hs4 : 4 ≤ F.leafSize
            · have hq := centroid_quadratic_bound hs4 hw1 hw2 hnd hsp.2.2.1 hsp.2.2.2
              have hB_sq : sp.ctx.sideProd.leafSize ^ 2 ≤ (sp.ctx.weight + 1) ^ 2 :=
                Nat.pow_le_pow_left hB_ls 2
              have hA_bound : A.leafSize ≤ 2 * (sp.ctx.weight + 1) ^ 2 := by
                rw [← hA_ls]; exact hA_sz
              have hB_bound : B.leafSize ≤ 2 * (sp.ctx.weight + 1) ^ 2 :=
                hB_sz.trans (Nat.mul_le_mul_left 2 hB_sq)
              rw [hOut_ls]
              omega
            · have hs3 : F.leafSize = 3 := by omega
              rw [hs3] at hsp hw2 hnd ⊢
              have hw_eq : sp.ctx.weight = 1 := by omega
              have hl_eq : sp.left.leafSize = 1 := by have := sp.left.leafSize_pos; omega
              have hr_eq : sp.right.leafSize = 1 := by have := sp.right.leafSize_pos; omega
              have hA_eq : (sp.ctx.plug (.const 0)).leafSize = 2 := by omega
              have hB_le : sp.ctx.sideProd.leafSize ≤ 2 := by omega
              have hA_bal : A.leafSize = 2 := by
                dsimp only [A]; rw [balanceFormula_of_le _ (by omega), hA_eq]
              have hB_bal : B.leafSize ≤ 2 := by
                dsimp only [B]; rw [balanceFormula_of_le _ (by omega)]; exact hB_le
              have hl_bal : L.leafSize = 1 := by
                dsimp only [L]; rw [balanceFormula_of_le _ (by omega), hl_eq]
              have hr_bal : R_b.leafSize = 1 := by
                dsimp only [R_b]; rw [balanceFormula_of_le _ (by omega), hr_eq]
              rw [hOut_ls]
              omega
          have hnode_total : Out.nodeSize ≤ 2 * F.nodeSize ^ 2 :=
            nodeSize_sq_bound Out.leafSize Out.nodeSize F.leafSize F.nodeSize
              Out.nodeSize_add_one_eq_two_leafSize F.nodeSize_add_one_eq_two_leafSize hls_total
              (by omega)
          have hdep_total : Out.depth ≤ 3 * ceilLog2 F.leafSize := by
            dsimp only [Out, ArithFormula.depth]
            omega
          have hpdep_total : Out.prodDepth ≤ 2 * ceilLog2 F.leafSize := by
            dsimp only [Out, ArithFormula.prodDepth]
            omega
          have hvars_total : Out.vars ⊆ F.vars := by
            dsimp only [Out, ArithFormula.vars]
            have hA_sub : (sp.ctx.plug (.const 0)).vars ⊆ F.vars := by
              rw [← hsp.1]; exact sp.ctx.plug_zero_vars_subset sp.node
            have hB_sub : sp.ctx.sideProd.vars ⊆ F.vars := by
              rw [← hsp.1]
              exact Finset.subset_union_left.trans (sp.ctx.sideProd_union_vars_subset sp.node)
            exact Finset.union_subset (hA_vars.trans hA_sub)
              (Finset.union_subset (hB_vars.trans hB_sub) (hop_vars.trans hvars_node))
          have hdeg_total : Out.degree ≤ F.degree := by
            dsimp only [Out, ArithFormula.degree]
            have hinv := sp.ctx.plug_degree_invariants sp.node
            rw [hsp.1] at hinv
            exact max_le (hA_deg.trans hinv.1) (by omega)
          rw [balanceFormula_of_ctx F hF hw]
          exact ⟨hpol, hls_total, hnode_total, hdep_total, hpdep_total, hvars_total, hdeg_total⟩

/-- Exact formal polynomial preservation of `balanceFormula`. -/
theorem balanceFormula_toMvPoly {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : (balanceFormula F).toMvPoly = F.toMvPoly :=
  (balanceFormula_spec F).1

/-- Quadratic leaf-size bound `(balanceFormula F).leafSize ≤ 2 * F.leafSize ^ 2`. -/
theorem balanceFormula_leafSize_le {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : (balanceFormula F).leafSize ≤ 2 * F.leafSize ^ 2 :=
  (balanceFormula_spec F).2.1

/-- Logarithmic depth bound `(balanceFormula F).depth ≤ 3 * ceilLog2 F.leafSize`. -/
theorem balanceFormula_depth_le {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : (balanceFormula F).depth ≤ 3 * ceilLog2 F.leafSize :=
  (balanceFormula_spec F).2.2.2.1

/-- Logarithmic product-depth bound `(balanceFormula F).prodDepth ≤ 2 * ceilLog2 F.leafSize`. -/
theorem balanceFormula_prodDepth_le {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : (balanceFormula F).prodDepth ≤ 2 * ceilLog2 F.leafSize :=
  (balanceFormula_spec F).2.2.2.2.1

/-- Variable support monotonicity `(balanceFormula F).vars ⊆ F.vars`. -/
theorem balanceFormula_vars_subset {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : (balanceFormula F).vars ⊆ F.vars :=
  (balanceFormula_spec F).2.2.2.2.2.1

/-- Syntactic degree monotonicity `(balanceFormula F).degree ≤ F.degree`. -/
theorem balanceFormula_degree_le {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) : (balanceFormula F).degree ≤ F.degree :=
  (balanceFormula_spec F).2.2.2.2.2.2

/-- Exact ring-homomorphism evaluation preservation of `balanceFormula`. -/
theorem balanceFormula_evalRing {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (F : ArithFormula R n) :
    (balanceFormula F).evalRing φ x = F.evalRing φ x := by
  rw [ArithFormula.evalRing_eq_eval₂_toMvPoly, ArithFormula.evalRing_eq_eval₂_toMvPoly,
    balanceFormula_toMvPoly F]

/-- Depth and product-depth bounds of `balanceFormula` stated in terms of `nodeSize`. -/
theorem balanceFormula_nodeSize_bounds {R : Type*} [CommSemiring R] {n : Nat}
    (F : ArithFormula R n) :
    (balanceFormula F).nodeSize ≤ 2 * F.nodeSize ^ 2 ∧
    (balanceFormula F).depth ≤ 3 * ceilLog2 F.nodeSize ∧
    (balanceFormula F).prodDepth ≤ 2 * ceilLog2 F.nodeSize := by
  have h := balanceFormula_spec F
  have hcl := ceilLog2_mono F.leafSize_le_nodeSize
  exact ⟨h.2.2.1, h.2.2.2.1.trans (by omega), h.2.2.2.2.1.trans (by omega)⟩

end PNP.ArithmeticFormulaCentroidBalancingCore
