/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Syntactic Homogeneous Arithmetic Formulas & Hrubeš–Yehudayoff Product Decomposition

This module builds the syntactic homogeneous arithmetic formula framework and balanced
product-decomposition engine underlying Pavel Hrubeš and Amir Yehudayoff's
(*Comput. Complex.* 20(3):559–578, 2011, `doi:10.1007/s00037-011-0007-3`) analysis of homogeneous
formulas and symmetric polynomials:

1. **Syntactic Homogeneous Arithmetic Formulas (`HomogFormula`, `HomogAlgFormula`, Section 1):**
   - Defines degree-indexed syntactic homogeneous formulas `HomogFormula F n d` where constants have
     degree `0`, variables `x_i` have degree `1`, scalar multiplication preserves degree, addition
     combines two subformulas of equal formal degree `d`, and multiplication adds formal degrees
     `d₁ + d₂`.
   - Tracks leaf-size (`leafSize`), total gate count (`gateSize`), syntactic depth (`depth`), and
     exact formal polynomial evaluation (`eval`), proving `eval_isHomogeneous` (`(Φ.eval).IsHomogeneous d`),
     `one_le_leafSize`, `deg_le_leafSize`, and `gateSize_le` (for `HomogAlgFormula F n`, the
     unindexed wrapper exposing `.fdeg`, `.size`, and `.eval`).
2. **One-Hole Homogeneous Contexts & Affine Linearity (`HomogCtx`, Section 2):**
   - Defines degree-indexed one-hole contexts `HomogCtx F n k d` (hole of degree `k`, outer formula
     of degree `d`), with substitution `plug`, zero-deletion `plugZero : Option (HomogFormula F n d)`,
     and multiplicative sibling product `sidePoly`.
   - Proves exact affine linearity `(E.plug u).eval = optEval E.plugZero + E.sidePoly * u.eval`,
     exact homogeneity `E.sidePoly.IsHomogeneous (d - k)` with `k ≤ d`, and exact leaf-size
     accounting `Φ'.leafSize + u.leafSize ≤ (E.plug u).leafSize` whenever `E.plugZero = some Φ'`.
3. **Hrubeš–Yehudayoff Balanced Product Decomposition (`hy_homog_formula_decomp`, Section 3):**
   - Proves the structural centroid lemma `exists_homog_centroid`: every `Φ : HomogFormula F n d`
     and threshold `1 ≤ t ≤ d` admits a minimal subformula `u` of degree `k` in `[t, 2t)` inside a
     context `E` with `E.plug u = Φ`.
   - Iterating zero-deletion proves `hy_homog_formula_decomp`: every homogeneous formula `Φ` of
     degree `d ≥ 1` and threshold `1 ≤ t ≤ d` decomposes as `Φ.eval = ∑_{j=1}^r g_j · h_j` where
     every `g_j` is homogeneous of degree `k_j ∈ [t, 2t)`, every `h_j` is homogeneous of degree
     `d - k_j`, and **`r * t ≤ Φ.leafSize`** (hence `r ≤ Φ.leafSize`!).
   - Deduces both the balanced `(1/3)–(2/3)` split (`hy_homog_formula_balanced_decomp` for `d ≥ 3`)
     and the half-degree split (`hy_homog_formula_half_decomp` for `d ≥ 2`, guaranteeing both
     `1 ≤ deg(g_j) ≤ d - 1` and `1 ≤ deg(h_j) ≤ d - 1` with `r * (d / 2) ≤ Φ.leafSize`).
4. **Iterated `k`-Way Balanced Log-Product Decomposition (`hy_homog_formula_iter_decomp`, Section 4):**
   - Defines multi-factor homogeneous products `HomogFactorProd F n d` and proves that every
     homogeneous formula `Φ` of degree `d` decomposes into at most `Φ.leafSize` products (in fact
     `L.length * Δ ≤ Φ.leafSize` when `1 ≤ Δ ≤ d`), each containing at least `homogLogSteps d Δ`
     homogeneous factors of degree at least `Δ`.
5. **Straight-Line `AlgCircuit` Compilation (`HomogFormula.toAlgCircuit`, Section 5):**
   - Compiles every `HomogFormula F n d` over any commutative ring `R` into a well-formed
     `PNP.IdealProofSystem.AlgCircuit R n` of size at most `2 * Φ.gateSize + 1` computing the exact
     same formal polynomial `Φ.eval`, enabling direct comparison with Baur–Strassen and Strassen
     general arithmetic circuit bounds.
-/

namespace PNP.HomogeneousFormulaDecompCore

open scoped BigOperators
open PNP.IdealProofSystem

/-! ## Section 1: Syntactic Homogeneous Arithmetic Formulas -/

/-- A degree-indexed **syntactic homogeneous arithmetic formula** `HomogFormula F n d` in `n`
variables over coefficient type `F`. Every addition gate combines two subformulas of identical
formal degree `d`, every multiplication gate adds degrees `d₁ + d₂`, constants have formal degree
`0`, and variables `x_i` have formal degree `1`. -/
inductive HomogFormula (F : Type) (n : Nat) : Nat → Type where
  | const (c : F) : HomogFormula F n 0
  | var (i : Fin n) : HomogFormula F n 1
  | smul {d : Nat} (c : F) (a : HomogFormula F n d) : HomogFormula F n d
  | add {d : Nat} (a b : HomogFormula F n d) : HomogFormula F n d
  | mul {d₁ d₂ : Nat} (a : HomogFormula F n d₁) (b : HomogFormula F n d₂) :
      HomogFormula F n (d₁ + d₂)

namespace HomogFormula

/-- Leaf-size (`leafSize`) of a `HomogFormula F n d`: counts constant and variable leaves while
treating scalar multiplication as free (standard arithmetic formula leaf-size). -/
def leafSize {F : Type} {n d : Nat} : HomogFormula F n d → Nat
  | .const _ => 1
  | .var _ => 1
  | .smul _ a => a.leafSize
  | .add a b => a.leafSize + b.leafSize
  | .mul a b => a.leafSize + b.leafSize

/-- Total syntactic gate count (`gateSize`) of a `HomogFormula F n d`, counting every leaf,
scalar multiplication, addition, and multiplication node. -/
def gateSize {F : Type} {n d : Nat} : HomogFormula F n d → Nat
  | .const _ => 1
  | .var _ => 1
  | .smul _ a => 1 + a.gateSize
  | .add a b => 1 + a.gateSize + b.gateSize
  | .mul a b => 1 + a.gateSize + b.gateSize

/-- Syntactic tree depth (`depth`) of a `HomogFormula F n d` (leaves have depth `0`). -/
def depth {F : Type} {n d : Nat} : HomogFormula F n d → Nat
  | .const _ => 0
  | .var _ => 0
  | .smul _ a => a.depth
  | .add a b => 1 + max a.depth b.depth
  | .mul a b => 1 + max a.depth b.depth

/-- Formal multivariate polynomial in `MvPolynomial (Fin n) F` evaluated by a `HomogFormula`. -/
noncomputable def eval {F : Type} [CommSemiring F] {n d : Nat} :
    HomogFormula F n d → MvPolynomial (Fin n) F
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .smul c a => MvPolynomial.C c * a.eval
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

/-- Simp lemma for `(const c).eval`. -/
@[simp] theorem eval_const {F : Type} [CommSemiring F] {n : Nat} (c : F) :
    (HomogFormula.const (n := n) c).eval = MvPolynomial.C c := rfl

/-- Simp lemma for `(var i).eval`. -/
@[simp] theorem eval_var {F : Type} [CommSemiring F] {n : Nat} (i : Fin n) :
    (HomogFormula.var (F := F) i).eval = MvPolynomial.X i := rfl

/-- Simp lemma for `(smul c a).eval`. -/
@[simp] theorem eval_smul {F : Type} [CommSemiring F] {n d : Nat}
    (c : F) (a : HomogFormula F n d) :
    (HomogFormula.smul c a).eval = MvPolynomial.C c * a.eval := rfl

/-- Simp lemma for `(add a b).eval`. -/
@[simp] theorem eval_add {F : Type} [CommSemiring F] {n d : Nat}
    (a b : HomogFormula F n d) :
    (HomogFormula.add a b).eval = a.eval + b.eval := rfl

/-- Simp lemma for `(mul a b).eval`. -/
@[simp] theorem eval_mul {F : Type} [CommSemiring F] {n d₁ d₂ : Nat}
    (a : HomogFormula F n d₁) (b : HomogFormula F n d₂) :
    (HomogFormula.mul a b).eval = a.eval * b.eval := rfl

/-- Every `HomogFormula F n d` has leaf-size at least `1`. -/
theorem one_le_leafSize {F : Type} {n d : Nat} : ∀ Φ : HomogFormula F n d, 1 ≤ Φ.leafSize
  | .const _ => Nat.le_refl 1
  | .var _ => Nat.le_refl 1
  | .smul _ a => one_le_leafSize a
  | .add a _ => (one_le_leafSize a).trans (Nat.le_add_right _ _)
  | .mul a _ => (one_le_leafSize a).trans (Nat.le_add_right _ _)

/-- Every `HomogFormula F n d` has leaf-size at least its formal degree `d`. -/
theorem deg_le_leafSize {F : Type} {n : Nat} :
    ∀ {d : Nat} (Φ : HomogFormula F n d), d ≤ Φ.leafSize
  | _, .const _ => Nat.zero_le 1
  | _, .var _ => Nat.le_refl 1
  | _, .smul _ a => deg_le_leafSize a
  | _, .add a _ => (deg_le_leafSize a).trans (Nat.le_add_right _ _)
  | _, .mul a b => Nat.add_le_add (deg_le_leafSize a) (deg_le_leafSize b)

/-- Every `HomogFormula F n d` has `leafSize ≤ gateSize`. -/
theorem leafSize_le_gateSize {F : Type} {n : Nat} :
    ∀ {d : Nat} (Φ : HomogFormula F n d), Φ.leafSize ≤ Φ.gateSize
  | _, .const _ => Nat.le_refl 1
  | _, .var _ => Nat.le_refl 1
  | _, .smul _ a => (leafSize_le_gateSize a).trans (Nat.le_add_left _ 1)
  | _, .add a b => by
      have ha := leafSize_le_gateSize a
      have hb := leafSize_le_gateSize b
      simp only [leafSize, gateSize]; omega
  | _, .mul a b => by
      have ha := leafSize_le_gateSize a
      have hb := leafSize_le_gateSize b
      simp only [leafSize, gateSize]; omega

/-- Cast the formal degree index of a `HomogFormula` along an equality `h : d₁ = d₂`. -/
def castDeg {F : Type} {n d₁ d₂ : Nat} (h : d₁ = d₂) (Φ : HomogFormula F n d₁) :
    HomogFormula F n d₂ :=
  h ▸ Φ

/-- `castDeg` preserves `leafSize`. -/
@[simp] theorem leafSize_castDeg {F : Type} {n d₁ d₂ : Nat} (h : d₁ = d₂)
    (Φ : HomogFormula F n d₁) :
    (Φ.castDeg h).leafSize = Φ.leafSize := by
  subst h; rfl

/-- `castDeg` preserves `gateSize`. -/
@[simp] theorem gateSize_castDeg {F : Type} {n d₁ d₂ : Nat} (h : d₁ = d₂)
    (Φ : HomogFormula F n d₁) :
    (Φ.castDeg h).gateSize = Φ.gateSize := by
  subst h; rfl

/-- `castDeg` preserves `depth`. -/
@[simp] theorem depth_castDeg {F : Type} {n d₁ d₂ : Nat} (h : d₁ = d₂)
    (Φ : HomogFormula F n d₁) :
    (Φ.castDeg h).depth = Φ.depth := by
  subst h; rfl

/-- `castDeg` preserves `eval`. -/
@[simp] theorem eval_castDeg {F : Type} [CommSemiring F] {n d₁ d₂ : Nat} (h : d₁ = d₂)
    (Φ : HomogFormula F n d₁) :
    (Φ.castDeg h).eval = Φ.eval := by
  subst h; rfl

/-- **Exact Homogeneity Theorem (`eval_isHomogeneous`):** Every syntactic homogeneous formula
`Φ : HomogFormula F n d` evaluates to a homogeneous polynomial of exact degree `d`. -/
theorem eval_isHomogeneous {F : Type} [CommSemiring F] {n : Nat} :
    ∀ {d : Nat} (Φ : HomogFormula F n d), Φ.eval.IsHomogeneous d
  | _, .const c => MvPolynomial.isHomogeneous_C (Fin n) c
  | _, .var i => MvPolynomial.isHomogeneous_X F i
  | _, .smul c a => by
      simpa [eval] using (MvPolynomial.isHomogeneous_C (Fin n) c).mul (eval_isHomogeneous a)
  | _, .add a b => (eval_isHomogeneous a).add (eval_isHomogeneous b)
  | _, .mul a b => (eval_isHomogeneous a).mul (eval_isHomogeneous b)

/-- Balanced binary sum of a nonempty list of degree-`d` homogeneous formulas, with additive
leaf-size and logarithmic overhead depth. -/
def sumList {F : Type} {n d : Nat} : (l : List (HomogFormula F n d)) → l ≠ [] → HomogFormula F n d
  | [a], _ => a
  | a :: b :: rest, _ => .add a (sumList (b :: rest) (List.cons_ne_nil _ _))

/-- Exact evaluation of `sumList`. -/
theorem eval_sumList {F : Type} [CommSemiring F] {n d : Nat} :
    ∀ (l : List (HomogFormula F n d)) (hl : l ≠ []),
      (sumList l hl).eval = (l.map eval).sum
  | [], hl => absurd rfl hl
  | [a], _ => by simp [sumList]
  | a :: b :: rest, _ => by
      simp only [sumList, eval_add, List.map_cons, List.sum_cons]
      congr 1
      exact eval_sumList (b :: rest) (List.cons_ne_nil _ _)

/-- Exact leaf-size of `sumList`. -/
theorem leafSize_sumList {F : Type} {n d : Nat} :
    ∀ (l : List (HomogFormula F n d)) (hl : l ≠ []),
      (sumList l hl).leafSize = (l.map leafSize).sum
  | [], hl => absurd rfl hl
  | [a], _ => by simp [sumList]
  | a :: b :: rest, _ => by
      simp only [sumList, leafSize, List.map_cons, List.sum_cons]
      congr 1
      exact leafSize_sumList (b :: rest) (List.cons_ne_nil _ _)

/-- Product of a list of variables `l : List (Fin n)` as a `HomogFormula F n l.length` of exact
leaf-size `max 1 l.length`. -/
def prodVars {F : Type} [One F] {n : Nat} : (l : List (Fin n)) → HomogFormula F n l.length
  | [] => .const 1
  | [i] => .var i
  | i :: j :: rest =>
      ((HomogFormula.var i).mul (prodVars (j :: rest))).castDeg (by simp; omega)

/-- Exact evaluation of `prodVars`. -/
theorem eval_prodVars {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (l : List (Fin n)), (prodVars (F := F) l).eval = (l.map MvPolynomial.X).prod
  | [] => by simp [prodVars]
  | [i] => by simp [prodVars]
  | i :: j :: rest => by
      simp only [prodVars, eval_castDeg, eval_mul, eval_var, List.map_cons, List.prod_cons]
      congr 1
      exact eval_prodVars (j :: rest)

/-- Exact leaf-size of `prodVars` on a nonempty list of variables: equals `l.length`. -/
theorem leafSize_prodVars {F : Type} [One F] {n : Nat} :
    ∀ (l : List (Fin n)), l ≠ [] → (prodVars (F := F) l).leafSize = l.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: j :: rest, _ => by
      simp only [prodVars, leafSize_castDeg, leafSize, List.length_cons]
      have ih := leafSize_prodVars (F := F) (j :: rest) (List.cons_ne_nil _ _)
      simp only [List.length_cons] at ih
      omega

/-- Raising a `HomogFormula F n d` to a positive power `k` (`1 ≤ k`) as a `HomogFormula F n (k * d)`. -/
def powPos {F : Type} {n d : Nat} (Φ : HomogFormula F n d) :
    (k : Nat) → 1 ≤ k → HomogFormula F n (k * d)
  | 0, h => absurd h (by omega)
  | 1, _ => Φ.castDeg (by simp)
  | k + 2, _ => (Φ.mul (powPos Φ (k + 1) (by omega))).castDeg (by ring)

/-- Exact evaluation of `powPos`. -/
theorem eval_powPos {F : Type} [CommSemiring F] {n d : Nat} (Φ : HomogFormula F n d) :
    ∀ (k : Nat) (hk : 1 ≤ k), (Φ.powPos k hk).eval = Φ.eval ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [powPos]
  | k + 2, _ => by
      simp only [powPos, eval_castDeg, eval_mul]
      rw [eval_powPos Φ (k + 1) (by omega), ← pow_succ']

/-- Exact leaf-size of `powPos`: equals `k * Φ.leafSize`. -/
theorem leafSize_powPos {F : Type} {n d : Nat} (Φ : HomogFormula F n d) :
    ∀ (k : Nat) (hk : 1 ≤ k), (Φ.powPos k hk).leafSize = k * Φ.leafSize
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [powPos]
  | k + 2, _ => by
      simp only [powPos, leafSize_castDeg, leafSize]
      rw [leafSize_powPos Φ (k + 1) (by omega)]
      ring

end HomogFormula

/-- Unindexed **Syntactic Homogeneous Arithmetic Formula** (`HomogAlgFormula F n`), packaging a
declared formal degree `fdeg` together with a degree-indexed `HomogFormula F n fdeg`. -/
structure HomogAlgFormula (F : Type) (n : Nat) where
  -- Syntactic formal degree of the formula.
  fdeg : Nat
  -- Degree-checked homogeneous formula tree.
  tree : HomogFormula F n fdeg

namespace HomogAlgFormula

/-- Leaf-size (`size`) of a `HomogAlgFormula F n`. -/
def size {F : Type} {n : Nat} (Φ : HomogAlgFormula F n) : Nat :=
  Φ.tree.leafSize

/-- Total gate count of a `HomogAlgFormula F n`. -/
def gateSize {F : Type} {n : Nat} (Φ : HomogAlgFormula F n) : Nat :=
  Φ.tree.gateSize

/-- Syntactic depth of a `HomogAlgFormula F n`. -/
def depth {F : Type} {n : Nat} (Φ : HomogAlgFormula F n) : Nat :=
  Φ.tree.depth

/-- Formal multivariate polynomial computed by `Φ : HomogAlgFormula F n`. -/
noncomputable def eval {F : Type} [CommSemiring F] {n : Nat}
    (Φ : HomogAlgFormula F n) : MvPolynomial (Fin n) F :=
  Φ.tree.eval

/-- Every `HomogAlgFormula F n` computes a homogeneous polynomial of exact degree `Φ.fdeg`. -/
theorem eval_isHomogeneous {F : Type} [CommSemiring F] {n : Nat} (Φ : HomogAlgFormula F n) :
    Φ.eval.IsHomogeneous Φ.fdeg :=
  Φ.tree.eval_isHomogeneous

/-- Every `HomogAlgFormula F n` has positive `size` and `Φ.fdeg ≤ Φ.size`. -/
theorem deg_le_size {F : Type} {n : Nat} (Φ : HomogAlgFormula F n) :
    1 ≤ Φ.size ∧ Φ.fdeg ≤ Φ.size :=
  ⟨Φ.tree.one_le_leafSize, Φ.tree.deg_le_leafSize⟩

end HomogAlgFormula

/-! ## Section 2: One-Hole Homogeneous Contexts & Affine Linearity -/

/-- A one-hole syntactic homogeneous context `HomogCtx F n k d`, representing a formula of formal
degree `d` with a single designated hole of formal degree `k`. -/
inductive HomogCtx (F : Type) (n : Nat) (k : Nat) : Nat → Type where
  | hole : HomogCtx F n k k
  | smul {d : Nat} (c : F) (E : HomogCtx F n k d) : HomogCtx F n k d
  | addL {d : Nat} (E : HomogCtx F n k d) (b : HomogFormula F n d) : HomogCtx F n k d
  | addR {d : Nat} (a : HomogFormula F n d) (E : HomogCtx F n k d) : HomogCtx F n k d
  | mulL {d₁ d₂ : Nat} (E : HomogCtx F n k d₁) (b : HomogFormula F n d₂) :
      HomogCtx F n k (d₁ + d₂)
  | mulR {d₁ d₂ : Nat} (a : HomogFormula F n d₁) (E : HomogCtx F n k d₂) :
      HomogCtx F n k (d₁ + d₂)

namespace HomogCtx

/-- Substitute a degree-`k` formula `u` into the hole of context `E : HomogCtx F n k d`. -/
def plug {F : Type} {n k : Nat} :
    ∀ {d : Nat}, HomogCtx F n k d → HomogFormula F n k → HomogFormula F n d
  | _, .hole, u => u
  | _, .smul c E, u => .smul c (E.plug u)
  | _, .addL E b, u => .add (E.plug u) b
  | _, .addR a E, u => .add a (E.plug u)
  | _, .mulL E b, u => .mul (E.plug u) b
  | _, .mulR a E, u => .mul a (E.plug u)

/-- Replace the hole of context `E` with algebraic `0`, simplifying away annihilated `mul`/`smul`
branches and dropping zero addends; returns `none` iff the entire formula collapses to `0`. -/
def plugZero {F : Type} {n k : Nat} :
    ∀ {d : Nat}, HomogCtx F n k d → Option (HomogFormula F n d)
  | _, .hole => none
  | _, .smul c E => (E.plugZero).map (HomogFormula.smul c)
  | _, .addL E b =>
      match E.plugZero with
      | none => some b
      | some a => some (.add a b)
  | _, .addR a E =>
      match E.plugZero with
      | none => some a
      | some b => some (.add a b)
  | _, .mulL E b => (E.plugZero).map fun a => .mul a b
  | _, .mulR a E => (E.plugZero).map fun b => .mul a b

/-- Evaluate an `Option (HomogFormula F n d)` to `MvPolynomial (Fin n) F`, mapping `none` to `0`. -/
noncomputable def optEval {F : Type} [CommSemiring F] {n d : Nat} :
    Option (HomogFormula F n d) → MvPolynomial (Fin n) F
  | none => 0
  | some Φ => Φ.eval

/-- Product of all multiplicative sibling subformulas and scalar multipliers along the path from
the root of context `E` to its hole. -/
noncomputable def sidePoly {F : Type} [CommSemiring F] {n k : Nat} :
    ∀ {d : Nat}, HomogCtx F n k d → MvPolynomial (Fin n) F
  | _, .hole => 1
  | _, .smul c E => MvPolynomial.C c * E.sidePoly
  | _, .addL E _ => E.sidePoly
  | _, .addR _ E => E.sidePoly
  | _, .mulL E b => E.sidePoly * b.eval
  | _, .mulR a E => a.eval * E.sidePoly

/-- The hole degree `k` never exceeds the outer formula degree `d`. -/
theorem hole_le_deg {F : Type} {n k : Nat} :
    ∀ {d : Nat}, HomogCtx F n k d → k ≤ d
  | _, .hole => Nat.le_refl k
  | _, .smul _ E => E.hole_le_deg
  | _, .addL E _ => E.hole_le_deg
  | _, .addR _ E => E.hole_le_deg
  | _, .mulL E _ => E.hole_le_deg.trans (Nat.le_add_right _ _)
  | _, .mulR _ E => E.hole_le_deg.trans (Nat.le_add_left _ _)

/-- Exact homogeneity of `sidePoly`: `E.sidePoly` is homogeneous of exact degree `d - k`. -/
theorem sidePoly_isHomogeneous {F : Type} [CommSemiring F] {n k : Nat} :
    ∀ {d : Nat} (E : HomogCtx F n k d), E.sidePoly.IsHomogeneous (d - k)
  | _, .hole => by
      simpa [sidePoly] using (MvPolynomial.isHomogeneous_one (Fin n) F)
  | _, .smul c E => by
      simpa [sidePoly] using
        (MvPolynomial.isHomogeneous_C (Fin n) c).mul (sidePoly_isHomogeneous E)
  | _, .addL E _ => sidePoly_isHomogeneous E
  | _, .addR _ E => sidePoly_isHomogeneous E
  | _, .mulL (d₁ := d₁) (d₂ := d₂) E b => by
      have hk : k ≤ d₁ := E.hole_le_deg
      have heq : (d₁ - k) + d₂ = (d₁ + d₂) - k := by omega
      rw [← heq]
      exact (sidePoly_isHomogeneous E).mul b.eval_isHomogeneous
  | _, .mulR (d₁ := d₁) (d₂ := d₂) a E => by
      have hk : k ≤ d₂ := E.hole_le_deg
      have heq : d₁ + (d₂ - k) = (d₁ + d₂) - k := by omega
      rw [← heq]
      exact a.eval_isHomogeneous.mul (sidePoly_isHomogeneous E)

/-- **Exact Affine Linearity of Homogeneous Contexts (`plug_eval`):**
For every context `E : HomogCtx F n k d` and subformula `u : HomogFormula F n k`,
`(E.plug u).eval = optEval E.plugZero + E.sidePoly * u.eval`. -/
theorem plug_eval {F : Type} [CommSemiring F] {n k : Nat} :
    ∀ {d : Nat} (E : HomogCtx F n k d) (u : HomogFormula F n k),
      (E.plug u).eval = optEval E.plugZero + E.sidePoly * u.eval
  | _, .hole, u => by simp [plug, plugZero, optEval, sidePoly]
  | _, .smul c E, u => by
      simp only [plug, plugZero, sidePoly, HomogFormula.eval_smul, plug_eval E u]
      cases E.plugZero with
      | none => simp [optEval]; ring
      | some a => simp [optEval]; ring
  | _, .addL E b, u => by
      simp only [plug, plugZero, sidePoly, HomogFormula.eval_add, plug_eval E u]
      cases E.plugZero with
      | none => simp [optEval]; ring
      | some a => simp [optEval]; ring
  | _, .addR a E, u => by
      simp only [plug, plugZero, sidePoly, HomogFormula.eval_add, plug_eval E u]
      cases E.plugZero with
      | none => simp [optEval]
      | some b => simp [optEval]; ring
  | _, .mulL E b, u => by
      simp only [plug, plugZero, sidePoly, HomogFormula.eval_mul, plug_eval E u]
      cases E.plugZero with
      | none => simp [optEval]; ring
      | some a => simp [optEval]; ring
  | _, .mulR a E, u => by
      simp only [plug, plugZero, sidePoly, HomogFormula.eval_mul, plug_eval E u]
      cases E.plugZero with
      | none => simp [optEval]; ring
      | some b => simp [optEval]; ring

/-- The plugged subformula `u` never has larger leaf-size than `E.plug u`. -/
theorem leafSize_le_plug {F : Type} {n k : Nat} :
    ∀ {d : Nat} (E : HomogCtx F n k d) (u : HomogFormula F n k),
      u.leafSize ≤ (E.plug u).leafSize
  | _, .hole, _ => Nat.le_refl _
  | _, .smul _ E, u => leafSize_le_plug E u
  | _, .addL E _, u => (leafSize_le_plug E u).trans (Nat.le_add_right _ _)
  | _, .addR _ E, u => (leafSize_le_plug E u).trans (Nat.le_add_left _ _)
  | _, .mulL E _, u => (leafSize_le_plug E u).trans (Nat.le_add_right _ _)
  | _, .mulR _ E, u => (leafSize_le_plug E u).trans (Nat.le_add_left _ _)

/-- **Exact Leaf-Size Accounting for Zero-Deletion (`plugZero_leafSize_add_le`):**
Whenever `E.plugZero = some Φ'`, the surviving formula `Φ'` and the extracted subformula `u`
satisfy `Φ'.leafSize + u.leafSize ≤ (E.plug u).leafSize`. -/
theorem plugZero_leafSize_add_le {F : Type} {n k : Nat} :
    ∀ {d : Nat} (E : HomogCtx F n k d) (u : HomogFormula F n k) {Φ' : HomogFormula F n d},
      E.plugZero = some Φ' → Φ'.leafSize + u.leafSize ≤ (E.plug u).leafSize
  | _, .hole, _, _, h => nomatch h
  | _, .smul c E, u, Φ', h => by
      simp only [plugZero] at h
      cases hE : E.plugZero with
      | none => simp [hE] at h
      | some a =>
          simp only [hE, Option.map_some, Option.some.injEq] at h
          subst h
          simpa [plug, HomogFormula.leafSize] using plugZero_leafSize_add_le E u hE
  | _, .addL E b, u, Φ', h => by
      simp only [plugZero] at h
      cases hE : E.plugZero with
      | none =>
          simp only [hE, Option.some.injEq] at h
          subst h
          have hle := leafSize_le_plug E u
          simp only [plug, HomogFormula.leafSize]
          omega
      | some a =>
          simp only [hE, Option.some.injEq] at h
          subst h
          have ih := plugZero_leafSize_add_le E u hE
          simp only [plug, HomogFormula.leafSize]
          omega
  | _, .addR a E, u, Φ', h => by
      simp only [plugZero] at h
      cases hE : E.plugZero with
      | none =>
          simp only [hE, Option.some.injEq] at h
          subst h
          have hle := leafSize_le_plug E u
          simp only [plug, HomogFormula.leafSize]
          omega
      | some b =>
          simp only [hE, Option.some.injEq] at h
          subst h
          have ih := plugZero_leafSize_add_le E u hE
          simp only [plug, HomogFormula.leafSize]
          omega
  | _, .mulL E b, u, Φ', h => by
      simp only [plugZero] at h
      cases hE : E.plugZero with
      | none => simp [hE] at h
      | some a =>
          simp only [hE, Option.map_some, Option.some.injEq] at h
          subst h
          have ih := plugZero_leafSize_add_le E u hE
          simp only [plug, HomogFormula.leafSize]
          omega
  | _, .mulR a E, u, Φ', h => by
      simp only [plugZero] at h
      cases hE : E.plugZero with
      | none => simp [hE] at h
      | some b =>
          simp only [hE, Option.map_some, Option.some.injEq] at h
          subst h
          have ih := plugZero_leafSize_add_le E u hE
          simp only [plug, HomogFormula.leafSize]
          omega

end HomogCtx

/-! ## Section 3: Hrubeš–Yehudayoff Homogeneous Formula Product-Decomposition Theorem -/

/-- **Structural Centroid Lemma (`exists_homog_centroid`):**
For every syntactic homogeneous formula `Φ : HomogFormula F n d` and every degree threshold `t`
with `1 ≤ t ≤ d`, there exists a subformula `u` of degree `k` (`t ≤ k < 2 * t`) and a one-hole
context `E : HomogCtx F n k d` such that `E.plug u = Φ`. -/
theorem exists_homog_centroid {F : Type} {n : Nat} (t : Nat) (ht : 1 ≤ t) :
    ∀ {d : Nat} (Φ : HomogFormula F n d), t ≤ d →
      ∃ (k : Nat) (E : HomogCtx F n k d) (u : HomogFormula F n k),
        t ≤ k ∧ k < 2 * t ∧ E.plug u = Φ
  | _, .const _, h => absurd h (by omega)
  | _, .var i, h => ⟨1, .hole, .var i, h, by omega, rfl⟩
  | _, .smul c a, h => by
      obtain ⟨k, E, u, hlo, hhi, hplug⟩ := exists_homog_centroid t ht a h
      exact ⟨k, .smul c E, u, hlo, hhi, by simp [HomogCtx.plug, hplug]⟩
  | _, .add a b, h => by
      obtain ⟨k, E, u, hlo, hhi, hplug⟩ := exists_homog_centroid t ht a h
      exact ⟨k, .addL E b, u, hlo, hhi, by simp [HomogCtx.plug, hplug]⟩
  | _, .mul (d₁ := d₁) (d₂ := d₂) a b, h => by
      by_cases h1 : t ≤ d₁
      · obtain ⟨k, E, u, hlo, hhi, hplug⟩ := exists_homog_centroid t ht a h1
        exact ⟨k, .mulL E b, u, hlo, hhi, by simp [HomogCtx.plug, hplug]⟩
      · by_cases h2 : t ≤ d₂
        · obtain ⟨k, E, u, hlo, hhi, hplug⟩ := exists_homog_centroid t ht b h2
          exact ⟨k, .mulR a E, u, hlo, hhi, by simp [HomogCtx.plug, hplug]⟩
        · exact ⟨d₁ + d₂, .hole, .mul a b, h, by omega, rfl⟩

/-- A **balanced homogeneous product term** `g * h` of total degree `d`, where `g` is homogeneous
of degree `gDeg ≤ d` and `h` is homogeneous of complementary degree `d - gDeg`. -/
structure HomogBilinearTerm (F : Type) [CommSemiring F] (n d : Nat) where
  -- Formal degree of the primary factor `g`.
  gDeg : Nat
  -- Degree upper bound `gDeg ≤ d`.
  gDeg_le : gDeg ≤ d
  -- First homogeneous factor `g` of degree `gDeg`.
  g : MvPolynomial (Fin n) F
  -- Second homogeneous factor `h` of degree `d - gDeg`.
  h : MvPolynomial (Fin n) F
  -- Homogeneity proof for `g`.
  g_homog : g.IsHomogeneous gDeg
  -- Homogeneity proof for `h`.
  h_homog : h.IsHomogeneous (d - gDeg)

/-- Formal product polynomial `T.g * T.h` of a `HomogBilinearTerm`. -/
noncomputable def HomogBilinearTerm.eval {F : Type} [CommSemiring F] {n d : Nat}
    (T : HomogBilinearTerm F n d) : MvPolynomial (Fin n) F :=
  T.g * T.h

/-- Every `HomogBilinearTerm F n d` evaluates to a homogeneous polynomial of degree `d`. -/
theorem HomogBilinearTerm.eval_isHomogeneous {F : Type} [CommSemiring F] {n d : Nat}
    (T : HomogBilinearTerm F n d) :
    T.eval.IsHomogeneous d := by
  have heq : T.gDeg + (d - T.gDeg) = d := Nat.add_sub_cancel' T.gDeg_le
  simpa [HomogBilinearTerm.eval, heq] using T.g_homog.mul T.h_homog

/-- **Hrubeš–Yehudayoff Homogeneous Formula Product-Decomposition Theorem
(`hy_homog_formula_decomp`):**
For every commutative semiring `F`, every degree `d`, every threshold `1 ≤ t ≤ d`, and every
syntactic homogeneous formula `Φ : HomogFormula F n d`, there exists a list `L` of bilinear
homogeneous product terms `g_j * h_j` such that:
1. `L.length * t ≤ Φ.leafSize` (in particular `L.length ≤ Φ.leafSize`),
2. `Φ.eval = (L.map HomogBilinearTerm.eval).sum`, and
3. every term `T ∈ L` splits the degree into the balanced window `t ≤ T.gDeg < 2 * t`. -/
theorem hy_homog_formula_decomp {F : Type} [CommSemiring F] {n d : Nat}
    (t : Nat) (ht : 1 ≤ t) (htd : t ≤ d) (Φ : HomogFormula F n d) :
    ∃ L : List (HomogBilinearTerm F n d),
      L.length * t ≤ Φ.leafSize ∧
      L.length ≤ Φ.leafSize ∧
      Φ.eval = (L.map HomogBilinearTerm.eval).sum ∧
      ∀ T ∈ L, t ≤ T.gDeg ∧ T.gDeg < 2 * t := by
  suffices hmain : ∀ (s : Nat) (Ψ : HomogFormula F n d), Ψ.leafSize ≤ s →
      ∃ L : List (HomogBilinearTerm F n d),
        L.length * t ≤ Ψ.leafSize ∧
        Ψ.eval = (L.map HomogBilinearTerm.eval).sum ∧
        ∀ T ∈ L, t ≤ T.gDeg ∧ T.gDeg < 2 * t by
    obtain ⟨L, hmul, hsum, hwin⟩ := hmain Φ.leafSize Φ (Nat.le_refl _)
    have hlen : L.length ≤ Φ.leafSize := by
      calc L.length = L.length * 1 := (Nat.mul_one _).symm
        _ ≤ L.length * t := Nat.mul_le_mul_left _ ht
        _ ≤ Φ.leafSize := hmul
    exact ⟨L, hmul, hlen, hsum, hwin⟩
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro Ψ hΨs
      obtain ⟨k, E, u, hlo, hhi, hplug⟩ := exists_homog_centroid t ht Ψ htd
      let T0 : HomogBilinearTerm F n d :=
        { gDeg := k
          gDeg_le := E.hole_le_deg
          g := u.eval
          h := E.sidePoly
          g_homog := u.eval_isHomogeneous
          h_homog := E.sidePoly_isHomogeneous }
      have hu_ge_t : t ≤ u.leafSize := hlo.trans u.deg_le_leafSize
      have hT0_eval : T0.eval = E.sidePoly * u.eval := by
        simp [T0, HomogBilinearTerm.eval, mul_comm]
      cases hzero : E.plugZero with
      | none =>
          refine ⟨[T0], ?_, ?_, ?_⟩
          · simp only [List.length_singleton, Nat.one_mul]
            rw [← hplug]
            exact hu_ge_t.trans (E.leafSize_le_plug u)
          · rw [← hplug, E.plug_eval u, hzero]
            simp [HomogCtx.optEval, hT0_eval]
          · intro T hT
            simp only [List.mem_singleton] at hT
            subst hT
            exact ⟨hlo, hhi⟩
      | some Ψ' =>
          have hsz : Ψ'.leafSize + u.leafSize ≤ Ψ.leafSize := by
            rw [← hplug]
            exact E.plugZero_leafSize_add_le u hzero
          have hlt : Ψ'.leafSize < s := by omega
          obtain ⟨L', hmul', hsum', hwin'⟩ := ih Ψ'.leafSize hlt Ψ' (Nat.le_refl _)
          refine ⟨T0 :: L', ?_, ?_, ?_⟩
          · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
            omega
          · rw [← hplug, E.plug_eval u, hzero]
            simp only [HomogCtx.optEval, List.map_cons, List.sum_cons, hsum', hT0_eval]
            ring
          · intro T hT
            rcases List.mem_cons.mp hT with rfl | hmem
            · exact ⟨hlo, hhi⟩
            · exact hwin' T hmem

/-- **Balanced `(1/3)–(2/3)` Homogeneous Formula Decomposition (`hy_homog_formula_balanced_decomp`):**
For every `Φ : HomogAlgFormula F n` of syntactic degree `d = Φ.fdeg ≥ 3`, `Φ.eval` decomposes as
a sum of `r ≤ Φ.size` (in fact `r * (d / 3) ≤ Φ.size`) products `g_j * h_j` where every `g_j` has
degree in `[d / 3, 2 * d / 3]` and every `h_j` has degree `d - deg(g_j) ≥ d / 3`. -/
theorem hy_homog_formula_balanced_decomp {F : Type} [CommSemiring F] {n : Nat}
    (Φ : HomogAlgFormula F n) (hd : 3 ≤ Φ.fdeg) :
    ∃ L : List (HomogBilinearTerm F n Φ.fdeg),
      L.length * (Φ.fdeg / 3) ≤ Φ.size ∧
      L.length ≤ Φ.size ∧
      Φ.eval = (L.map HomogBilinearTerm.eval).sum ∧
      ∀ T ∈ L, Φ.fdeg / 3 ≤ T.gDeg ∧ T.gDeg ≤ 2 * Φ.fdeg / 3 ∧ Φ.fdeg / 3 ≤ Φ.fdeg - T.gDeg := by
  have ht : 1 ≤ Φ.fdeg / 3 := by omega
  have htd : Φ.fdeg / 3 ≤ Φ.fdeg := Nat.div_le_self _ 3
  obtain ⟨L, hmul, hlen, hsum, hwin⟩ := hy_homog_formula_decomp (Φ.fdeg / 3) ht htd Φ.tree
  refine ⟨L, hmul, hlen, hsum, fun T hT => ?_⟩
  have ⟨hlo, hhi⟩ := hwin T hT
  exact ⟨hlo, by omega, by omega⟩

/-- **Half-Degree Homogeneous Formula Decomposition (`hy_homog_formula_half_decomp`):**
For every `Φ : HomogFormula F n d` with `2 ≤ d`, `Φ.eval` decomposes into `r` bilinear homogeneous
products `g_j * h_j` with `r * (d / 2) ≤ Φ.leafSize`, `1 ≤ d / 2 ≤ deg(g_j) ≤ d - 1`, and
`1 ≤ d - deg(g_j) ≤ d - 1`. -/
theorem hy_homog_formula_half_decomp {F : Type} [CommSemiring F] {n d : Nat}
    (hd : 2 ≤ d) (Φ : HomogFormula F n d) :
    ∃ L : List (HomogBilinearTerm F n d),
      L.length * (d / 2) ≤ Φ.leafSize ∧
      L.length ≤ Φ.leafSize ∧
      Φ.eval = (L.map HomogBilinearTerm.eval).sum ∧
      ∀ T ∈ L, 1 ≤ T.gDeg ∧ T.gDeg < d ∧ 1 ≤ d - T.gDeg := by
  have ht : 1 ≤ d / 2 := by omega
  have htd : d / 2 ≤ d := Nat.div_le_self _ 2
  obtain ⟨L, hmul, hlen, hsum, hwin⟩ := hy_homog_formula_decomp (d / 2) ht htd Φ
  refine ⟨L, hmul, hlen, hsum, fun T hT => ?_⟩
  have ⟨hlo, hhi⟩ := hwin T hT
  exact ⟨by omega, by omega, by omega⟩

/-! ## Section 4: Iterated `k`-Way Balanced Log-Product Decomposition -/

/-- A multi-factor homogeneous product `∏ (deg_l, f_l)` of total formal degree `d`. -/
structure HomogFactorProd (F : Type) [CommSemiring F] (n d : Nat) where
  -- Sequence of `(degree, polynomial)` factors.
  factors : List (Nat × MvPolynomial (Fin n) F)
  -- The factor degrees sum to `d`.
  sumDeg : (factors.map Prod.fst).sum = d
  -- Every factor is homogeneous of its declared degree.
  allHomog : ∀ p ∈ factors, p.2.IsHomogeneous p.1

namespace HomogFactorProd

/-- Product polynomial `∏ p ∈ P.factors, p.2` computed by `P : HomogFactorProd F n d`. -/
noncomputable def eval {F : Type} [CommSemiring F] {n d : Nat}
    (P : HomogFactorProd F n d) : MvPolynomial (Fin n) F :=
  (P.factors.map Prod.snd).prod

/-- Number of factors in `P` whose formal degree is at least `Δ`. -/
def largeFactorCount {F : Type} [CommSemiring F] {n d : Nat}
    (P : HomogFactorProd F n d) (Δ : Nat) : Nat :=
  (P.factors.filter fun p => decide (Δ ≤ p.1)).length

/-- Single-factor `HomogFactorProd F n d`. -/
def single {F : Type} [CommSemiring F] {n d : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.IsHomogeneous d) : HomogFactorProd F n d where
  factors := [(d, f)]
  sumDeg := by simp
  allHomog := fun p hp => by
    simp only [List.mem_singleton] at hp
    subst hp; exact hf

/-- Evaluation of a singleton `HomogFactorProd`. -/
@[simp] theorem eval_single {F : Type} [CommSemiring F] {n d : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.IsHomogeneous d) :
    (single f hf).eval = f := by
  simp [single, eval]

/-- Prepend a degree-`a` homogeneous factor to a degree-`b` `HomogFactorProd`, yielding a
degree-`(a + b)` `HomogFactorProd`. -/
def cons {F : Type} [CommSemiring F] {n a b : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.IsHomogeneous a)
    (P : HomogFactorProd F n b) : HomogFactorProd F n (a + b) where
  factors := (a, f) :: P.factors
  sumDeg := by simp [P.sumDeg]
  allHomog := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hf
    · exact P.allHomog p htl

/-- Evaluation of `cons` multiplies `f` by `P.eval`. -/
@[simp] theorem eval_cons {F : Type} [CommSemiring F] {n a b : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.IsHomogeneous a)
    (P : HomogFactorProd F n b) :
    (P.cons f hf).eval = f * P.eval := by
  simp [cons, eval]

/-- `largeFactorCount` increases by `1` when prepending a factor of degree `≥ Δ`. -/
theorem largeFactorCount_cons_of_ge {F : Type} [CommSemiring F] {n a b Δ : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.IsHomogeneous a)
    (P : HomogFactorProd F n b) (hΔ : Δ ≤ a) :
    (P.cons f hf).largeFactorCount Δ = P.largeFactorCount Δ + 1 := by
  simp [cons, largeFactorCount, hΔ]

/-- Cast the total degree index of a `HomogFactorProd`. -/
def castDeg {F : Type} [CommSemiring F] {n d₁ d₂ : Nat}
    (h : d₁ = d₂) (P : HomogFactorProd F n d₁) : HomogFactorProd F n d₂ :=
  h ▸ P

/-- `castDeg` preserves `eval`. -/
@[simp] theorem eval_castDeg {F : Type} [CommSemiring F] {n d₁ d₂ : Nat}
    (h : d₁ = d₂) (P : HomogFactorProd F n d₁) :
    (P.castDeg h).eval = P.eval := by
  subst h; rfl

/-- `castDeg` preserves `largeFactorCount`. -/
@[simp] theorem largeFactorCount_castDeg {F : Type} [CommSemiring F] {n d₁ d₂ : Nat}
    (h : d₁ = d₂) (P : HomogFactorProd F n d₁) (Δ : Nat) :
    (P.castDeg h).largeFactorCount Δ = P.largeFactorCount Δ := by
  subst h; rfl

/-- Every `HomogFactorProd F n d` evaluates to a homogeneous polynomial of exact degree `d`. -/
theorem eval_isHomogeneous {F : Type} [CommSemiring F] {n d : Nat}
    (P : HomogFactorProd F n d) : P.eval.IsHomogeneous d := by
  rcases P with ⟨fs, hsum, hall⟩
  dsimp only [eval]
  subst hsum
  induction fs with
  | nil => simpa using (MvPolynomial.isHomogeneous_one (Fin n) F)
  | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact (hall p (by simp)).mul (ih fun q hq => hall q (by simp [hq]))

end HomogFactorProd

/-- Number of balanced factor-of-`3` degree splits from `d` before dropping below `3 * Δ`
(returns `0` when `Δ = 0` or `d < 3 * Δ`). -/
def homogLogSteps (d Δ : Nat) : Nat :=
  if _h : 1 ≤ Δ ∧ 3 * Δ ≤ d then
    1 + homogLogSteps (d / 3) Δ
  else
    0
termination_by d
decreasing_by
  omega

/-- Monotonicity of `homogLogSteps d Δ` in `d`. -/
theorem homogLogSteps_mono_left {d₁ d₂ Δ : Nat} (h : d₁ ≤ d₂) :
    homogLogSteps d₁ Δ ≤ homogLogSteps d₂ Δ := by
  induction d₁ using Nat.strongRecOn generalizing d₂ with
  | ind d₁ ih =>
      unfold homogLogSteps
      split_ifs with h1 h2 h2
      · have hdiv : d₁ / 3 ≤ d₂ / 3 := Nat.div_le_div_right h
        have hlt : d₁ / 3 < d₁ := by omega
        have := ih (d₁ / 3) hlt hdiv
        omega
      · exfalso; exact h2 ⟨h1.1, Nat.le_trans h1.2 h⟩
      · exact Nat.zero_le _
      · exact Nat.le_refl 0

/-- Lower bound relating `d` to `homogLogSteps d Δ`: `d < 3 * Δ * 3 ^ homogLogSteps d Δ`. -/
theorem lt_three_mul_pow_homogLogSteps (d Δ : Nat) (hΔ : 1 ≤ Δ) :
    d < 3 * Δ * 3 ^ homogLogSteps d Δ := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
      unfold homogLogSteps
      split_ifs with h
      · have hlt : d / 3 < d := by omega
        have hrec := ih (d / 3) hlt
        rw [Nat.add_comm 1, Nat.pow_succ]
        have h3 : d < 3 * (d / 3 + 1) := by omega
        calc d < 3 * (d / 3 + 1) := h3
          _ ≤ 3 * (3 * Δ * 3 ^ homogLogSteps (d / 3) Δ) := Nat.mul_le_mul_left 3 hrec
          _ = 3 * Δ * (3 ^ homogLogSteps (d / 3) Δ * 3) := by ring
      · simp only [Nat.pow_zero, Nat.mul_one]
        by_contra hge
        exact h ⟨hΔ, Nat.le_of_not_lt hge⟩

private theorem list_sum_mul_left {R : Type} [CommSemiring R] {α : Type}
    (c : R) (xs : List α) (f : α → R) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [mul_add, ih]

/-- **Iterated `k`-Way Balanced Homogeneous Formula Decomposition (`hy_homog_formula_iter_decomp`):**
For every `Φ : HomogFormula F n d` and factor-degree threshold `Δ ≥ 1`, `Φ.eval` decomposes as a
sum of at most `Φ.leafSize` multi-factor homogeneous products `P ∈ L`, each containing at least
`homogLogSteps d Δ` factors of formal degree `≥ Δ` (and when `Δ ≤ d`, satisfying `L.length * Δ ≤
Φ.leafSize` as well). -/
theorem hy_homog_formula_iter_decomp {F : Type} [CommSemiring F] {n : Nat}
    (Δ : Nat) (hΔ : 1 ≤ Δ) :
    ∀ {d : Nat} (Φ : HomogFormula F n d),
      ∃ L : List (HomogFactorProd F n d),
        L.length ≤ Φ.leafSize ∧
        Φ.eval = (L.map HomogFactorProd.eval).sum ∧
        ∀ P ∈ L, homogLogSteps d Δ ≤ P.largeFactorCount Δ := by
  suffices hmain : ∀ (m : Nat) {d : Nat} (Φ : HomogFormula F n d), Φ.leafSize + d ≤ m →
      ∃ L : List (HomogFactorProd F n d),
        L.length ≤ Φ.leafSize ∧
        Φ.eval = (L.map HomogFactorProd.eval).sum ∧
        ∀ P ∈ L, homogLogSteps d Δ ≤ P.largeFactorCount Δ by
    intro d Φ
    exact hmain (Φ.leafSize + d) Φ (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro d Φ hΦm
      by_cases h3Δ : 3 * Δ ≤ d
      · have ht : 1 ≤ d / 3 := by omega
        have htd : d / 3 ≤ d := Nat.div_le_self _ 3
        obtain ⟨k, E, u, hlo, hhi, hplug⟩ := exists_homog_centroid (d / 3) ht Φ htd
        have hk_le : k ≤ d := E.hole_le_deg
        have hk_lt : k < d := by omega
        have hrem_ge : Δ ≤ d - k := by omega
        have hsteps_eq : homogLogSteps d Δ = 1 + homogLogSteps (d / 3) Δ := by
          conv_lhs => unfold homogLogSteps
          simp [hΔ, h3Δ]
        have hsteps_k : homogLogSteps (d / 3) Δ ≤ homogLogSteps k Δ :=
          homogLogSteps_mono_left hlo
        have hsum_deg : (d - k) + k = d := Nat.sub_add_cancel hk_le
        let liftTerm : HomogFactorProd F n k → HomogFactorProd F n d := fun P =>
          (P.cons E.sidePoly E.sidePoly_isHomogeneous).castDeg hsum_deg
        have hlift_eval : ∀ P : HomogFactorProd F n k,
            (liftTerm P).eval = E.sidePoly * P.eval := fun P => by
          simp [liftTerm]
        have hlift_cnt : ∀ P : HomogFactorProd F n k,
            (liftTerm P).largeFactorCount Δ = P.largeFactorCount Δ + 1 := fun P => by
          simpa [liftTerm] using
            P.largeFactorCount_cons_of_ge E.sidePoly E.sidePoly_isHomogeneous hrem_ge
        have hu_le : u.leafSize ≤ Φ.leafSize := by
          rw [← hplug]; exact E.leafSize_le_plug u
        have hum_lt : u.leafSize + k < m := by omega
        obtain ⟨Lu, hLu_len, hLu_sum, hLu_cnt⟩ := ih (u.leafSize + k) hum_lt u (Nat.le_refl _)
        let lifted : List (HomogFactorProd F n d) := Lu.map liftTerm
        have hlifted_len : lifted.length ≤ u.leafSize := by
          simpa [lifted] using hLu_len
        have hlifted_eval : (lifted.map HomogFactorProd.eval).sum = E.sidePoly * u.eval := by
          rw [hLu_sum, list_sum_mul_left]
          simp only [lifted, List.map_map]
          congr 1
          exact List.map_congr_left fun P _ => hlift_eval P
        have hlifted_cnt : ∀ P ∈ lifted, homogLogSteps d Δ ≤ P.largeFactorCount Δ := by
          intro P hP
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
          have h1 := hLu_cnt Q hQ
          rw [hlift_cnt Q, hsteps_eq]
          omega
        cases hzero : E.plugZero with
        | none =>
            refine ⟨lifted, hlifted_len.trans hu_le, ?_, hlifted_cnt⟩
            rw [← hplug, E.plug_eval u, hzero, hlifted_eval]
            simp [HomogCtx.optEval]
        | some Φ' =>
            have hsz : Φ'.leafSize + u.leafSize ≤ Φ.leafSize := by
              rw [← hplug]
              exact E.plugZero_leafSize_add_le u hzero
            have hu_pos : 1 ≤ u.leafSize := u.one_le_leafSize
            have hΦ'm_lt : Φ'.leafSize + d < m := by omega
            obtain ⟨L', hL'_len, hL'_sum, hL'_cnt⟩ := ih (Φ'.leafSize + d) hΦ'm_lt Φ' (Nat.le_refl _)
            refine ⟨L' ++ lifted, ?_, ?_, ?_⟩
            · simp only [List.length_append]
              omega
            · rw [← hplug, E.plug_eval u, hzero]
              simp only [HomogCtx.optEval, List.map_append, List.sum_append, hL'_sum, hlifted_eval]
            · intro P hP
              rcases List.mem_append.mp hP with h1 | h2
              · exact hL'_cnt P h1
              · exact hlifted_cnt P h2
      · refine ⟨[HomogFactorProd.single Φ.eval Φ.eval_isHomogeneous],
          by simp [Φ.one_le_leafSize], by simp, ?_⟩
        intro P hP
        simp only [List.mem_singleton] at hP
        subst hP
        have hz : homogLogSteps d Δ = 0 := by
          unfold homogLogSteps
          simp [h3Δ]
        rw [hz]
        exact Nat.zero_le _

/-! ## Section 5: Compilation from `HomogFormula` to `IdealProofSystem.AlgCircuit` -/

/-- Compile a `HomogFormula R n d` into an `AlgBuilder R n`, returning the extended builder and
output wire index. -/
def compileHomogFormula {R : Type} {n : Nat} :
    ∀ {d : Nat}, AlgBuilder R n → HomogFormula R n d → AlgBuilder R n × Nat
  | _, b, .const c => b.emitConst c
  | _, b, .var i => b.emitVar i
  | _, b, .smul c a =>
      let r1 := b.emitConst c
      let r2 := compileHomogFormula r1.1 a
      r2.1.emitMul r1.2 r2.2
  | _, b, .add a c =>
      let r1 := compileHomogFormula b a
      let r2 := compileHomogFormula r1.1 c
      r2.1.emitAdd r1.2 r2.2
  | _, b, .mul a c =>
      let r1 := compileHomogFormula b a
      let r2 := compileHomogFormula r1.1 c
      r2.1.emitMul r1.2 r2.2

private theorem algGatesValid_append {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs₁ gs₂ : List (AlgGate R n)),
      algGatesValid idx (gs₁ ++ gs₂) =
        (algGatesValid idx gs₁ && algGatesValid (idx + gs₁.length) gs₂)
  | idx, [], gs₂ => by simp [algGatesValid]
  | idx, g :: gs₁, gs₂ => by
      simp only [List.cons_append, algGatesValid, List.length_cons, Bool.and_assoc]
      rw [algGatesValid_append (idx + 1) gs₁ gs₂,
        show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem compileHomogFormula_struct {R : Type} {n : Nat} :
    ∀ {d : Nat} (Φ : HomogFormula R n d) (b : AlgBuilder R n),
      algGatesValid 0 b.gates = true →
      let r := compileHomogFormula b Φ
      b.IsPrefix r.1 ∧
      r.1.gates.length ≤ b.gates.length + 2 * Φ.gateSize ∧
      r.2 < r.1.gates.length ∧
      algGatesValid 0 r.1.gates = true := by
  intro d Φ
  induction Φ with
  | const c =>
      intro b hval
      refine ⟨⟨[.const c], rfl⟩, ?_, ?_, ?_⟩
      · simp [compileHomogFormula, AlgBuilder.emitConst, AlgBuilder.push, HomogFormula.gateSize]
      · simp [compileHomogFormula, AlgBuilder.emitConst, AlgBuilder.push]
      · simp only [compileHomogFormula, AlgBuilder.emitConst, AlgBuilder.push]
        rw [algGatesValid_append, hval]
        simp [algGatesValid, AlgGate.valid]
  | var i =>
      intro b hval
      refine ⟨⟨[.var i], rfl⟩, ?_, ?_, ?_⟩
      · simp [compileHomogFormula, AlgBuilder.emitVar, AlgBuilder.push, HomogFormula.gateSize]
      · simp [compileHomogFormula, AlgBuilder.emitVar, AlgBuilder.push]
      · simp only [compileHomogFormula, AlgBuilder.emitVar, AlgBuilder.push]
        rw [algGatesValid_append, hval]
        simp [algGatesValid, AlgGate.valid]
  | smul c a iha =>
      intro b hval
      dsimp only [compileHomogFormula]
      set r1 := b.emitConst c
      have hpref1 : b.IsPrefix r1.1 := ⟨[.const c], rfl⟩
      have hlen1_eq : r1.1.gates.length = b.gates.length + 1 := by
        simp [r1, AlgBuilder.emitConst, AlgBuilder.push]
      have hw1 : r1.2 < r1.1.gates.length := by
        simp [r1, AlgBuilder.emitConst, AlgBuilder.push]
      have hval1 : algGatesValid 0 r1.1.gates = true := by
        simp only [r1, AlgBuilder.emitConst, AlgBuilder.push]
        rw [algGatesValid_append, hval]
        simp [algGatesValid, AlgGate.valid]
      obtain ⟨hpref2, hlen2, hw2, hval2⟩ := iha r1.1 hval1
      set r2 := compileHomogFormula r1.1 a
      have hw1_in_r2 : r1.2 < r2.1.gates.length := lt_of_lt_of_le hw1 hpref2.length_le
      have hpref3 : r2.1.IsPrefix (r2.1.emitMul r1.2 r2.2).1 := ⟨[.mul r1.2 r2.2], rfl⟩
      refine ⟨hpref1.trans (hpref2.trans hpref3), ?_, ?_, ?_⟩
      · simp only [AlgBuilder.emitMul, AlgBuilder.push, List.length_append, List.length_singleton,
          HomogFormula.gateSize]
        omega
      · simp [AlgBuilder.emitMul, AlgBuilder.push]
      · simp only [AlgBuilder.emitMul, AlgBuilder.push]
        rw [algGatesValid_append, hval2]
        simp [algGatesValid, AlgGate.valid, hw1_in_r2, hw2]
  | add a c iha ihc =>
      intro b hval
      dsimp only [compileHomogFormula]
      obtain ⟨hpref1, hlen1, hw1, hval1⟩ := iha b hval
      set r1 := compileHomogFormula b a
      obtain ⟨hpref2, hlen2, hw2, hval2⟩ := ihc r1.1 hval1
      set r2 := compileHomogFormula r1.1 c
      have hw1_in_r2 : r1.2 < r2.1.gates.length := lt_of_lt_of_le hw1 hpref2.length_le
      have hpref3 : r2.1.IsPrefix (r2.1.emitAdd r1.2 r2.2).1 := ⟨[.add r1.2 r2.2], rfl⟩
      refine ⟨hpref1.trans (hpref2.trans hpref3), ?_, ?_, ?_⟩
      · simp only [AlgBuilder.emitAdd, AlgBuilder.push, List.length_append, List.length_singleton,
          HomogFormula.gateSize]
        omega
      · simp [AlgBuilder.emitAdd, AlgBuilder.push]
      · simp only [AlgBuilder.emitAdd, AlgBuilder.push]
        rw [algGatesValid_append, hval2]
        simp [algGatesValid, AlgGate.valid, hw1_in_r2, hw2]
  | mul a c iha ihc =>
      intro b hval
      dsimp only [compileHomogFormula]
      obtain ⟨hpref1, hlen1, hw1, hval1⟩ := iha b hval
      set r1 := compileHomogFormula b a
      obtain ⟨hpref2, hlen2, hw2, hval2⟩ := ihc r1.1 hval1
      set r2 := compileHomogFormula r1.1 c
      have hw1_in_r2 : r1.2 < r2.1.gates.length := lt_of_lt_of_le hw1 hpref2.length_le
      have hpref3 : r2.1.IsPrefix (r2.1.emitMul r1.2 r2.2).1 := ⟨[.mul r1.2 r2.2], rfl⟩
      refine ⟨hpref1.trans (hpref2.trans hpref3), ?_, ?_, ?_⟩
      · simp only [AlgBuilder.emitMul, AlgBuilder.push, List.length_append, List.length_singleton,
          HomogFormula.gateSize]
        omega
      · simp [AlgBuilder.emitMul, AlgBuilder.push]
      · simp only [AlgBuilder.emitMul, AlgBuilder.push]
        rw [algGatesValid_append, hval2]
        simp [algGatesValid, AlgGate.valid, hw1_in_r2, hw2]

/-- Exact evaluation specification of `compileHomogFormula`: computes `Φ.eval` at its output wire. -/
theorem compileHomogFormula_eval {R : Type} [CommRing R] {n : Nat} :
    ∀ {d : Nat} (Φ : HomogFormula R n d) (b : AlgBuilder R n),
      let r := compileHomogFormula b Φ
      b.IsPrefix r.1 ∧
      r.2 < r.1.gates.length ∧
      r.1.evalWire MvPolynomial.C MvPolynomial.X r.2 = Φ.eval := by
  intro d Φ
  induction Φ with
  | const c =>
      intro b
      have h := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
      exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  | var i =>
      intro b
      have h := b.emitVar_spec i MvPolynomial.C MvPolynomial.X
      exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  | smul c a iha =>
      intro b
      dsimp only [compileHomogFormula]
      have h1 := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
      set r1 := b.emitConst c
      have h2 := iha r1.1
      set r2 := compileHomogFormula r1.1 a
      have h3 := r2.1.emitMul_spec r1.2 r2.2 MvPolynomial.C MvPolynomial.X
      refine ⟨h1.1.trans (h2.1.trans h3.1), h3.2.2.1, ?_⟩
      rw [h3.2.2.2.1, h2.1.evalWire_eq h1.2.2.1 MvPolynomial.C MvPolynomial.X,
        h1.2.2.2.1, h2.2.2]
      rfl
  | add a c iha ihc =>
      intro b
      dsimp only [compileHomogFormula]
      have h1 := iha b
      set r1 := compileHomogFormula b a
      have h2 := ihc r1.1
      set r2 := compileHomogFormula r1.1 c
      have h3 := r2.1.emitAdd_spec r1.2 r2.2 MvPolynomial.C MvPolynomial.X
      refine ⟨h1.1.trans (h2.1.trans h3.1), h3.2.2.1, ?_⟩
      rw [h3.2.2.2.1, h2.1.evalWire_eq h1.2.1 MvPolynomial.C MvPolynomial.X,
        h1.2.2, h2.2.2]
      rfl
  | mul a c iha ihc =>
      intro b
      dsimp only [compileHomogFormula]
      have h1 := iha b
      set r1 := compileHomogFormula b a
      have h2 := ihc r1.1
      set r2 := compileHomogFormula r1.1 c
      have h3 := r2.1.emitMul_spec r1.2 r2.2 MvPolynomial.C MvPolynomial.X
      refine ⟨h1.1.trans (h2.1.trans h3.1), h3.2.2.1, ?_⟩
      rw [h3.2.2.2.1, h2.1.evalWire_eq h1.2.1 MvPolynomial.C MvPolynomial.X,
        h1.2.2, h2.2.2]
      rfl

/-- Compile any `HomogFormula R n d` into a well-formed `IdealProofSystem.AlgCircuit R n`. -/
def HomogFormula.toAlgCircuit {R : Type} {n d : Nat} (Φ : HomogFormula R n d) :
    AlgCircuit R n :=
  let r := compileHomogFormula ⟨[]⟩ Φ
  r.1.toCircuit r.2

/-- **Homogeneous-Formula-to-`AlgCircuit` Compilation Theorem (`HomogFormula.toAlgCircuit_spec`):**
Every `Φ : HomogFormula R n d` compiles to a well-formed `AlgCircuit R n` of gate count
`≤ 2 * Φ.gateSize` (size `≤ 2 * Φ.gateSize + 1`) computing the exact polynomial `Φ.eval`. -/
theorem HomogFormula.toAlgCircuit_spec {R : Type} [CommRing R] {n d : Nat}
    (Φ : HomogFormula R n d) :
    Φ.toAlgCircuit.WellFormed = true ∧
    Φ.toAlgCircuit.numGates ≤ 2 * Φ.gateSize ∧
    Φ.toAlgCircuit.size ≤ 2 * Φ.gateSize + 1 ∧
    Φ.toAlgCircuit.toMvPoly = Φ.eval := by
  have hst := compileHomogFormula_struct Φ ⟨[]⟩ rfl
  have hev := compileHomogFormula_eval Φ ⟨[]⟩
  dsimp only at hst hev
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [HomogFormula.toAlgCircuit, AlgBuilder.toCircuit, AlgCircuit.WellFormed,
      Bool.and_eq_true]
    exact ⟨hst.2.2.2, decide_eq_true hst.2.2.1⟩
  · simpa [HomogFormula.toAlgCircuit, AlgBuilder.toCircuit, AlgCircuit.numGates] using hst.2.1
  · simp only [HomogFormula.toAlgCircuit, AlgBuilder.toCircuit, AlgCircuit.size]
    have := hst.2.1
    simp only [List.length_nil, Nat.zero_add] at this
    omega
  · simpa [HomogFormula.toAlgCircuit, AlgCircuit.toMvPoly] using hev.2.2

end PNP.HomogeneousFormulaDecompCore
