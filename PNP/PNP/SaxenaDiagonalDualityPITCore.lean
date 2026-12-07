/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKSFischerDepth3Chasm
import PNP.SV15ReadOncePITTheorem
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic

/-!
# Saxena Diagonal Duality, Bounded-Fanin White-Box `PIT`, & Read-Once Structural Separations

This module formalizes **Nitin Saxena's diagonal circuit duality and polynomial-time white-box
`PIT`** (*Diagonal Circuit Identity Testing and Lower Bounds*, *ICALP* 2008,
`doi:10.1007/978-3-540-70575-8_6`) together with structural **multilinear depth-4 / read-once
and non-commutative `PIT` separations** bridging **Saraf–Volkovich** (*STOC* 2011,
`doi:10.1145/1993636.1993693`; *Combinatorica* 2017, `doi:10.1007/s00493-016-3460-4`) and
`PNP.SV15ReadOncePITTheorem`:

1. **Diagonal Circuit Models (`ΣΠ^eΣ` and `Σ∧Σ`, `Section 1`):**
   - Defines `DiagPowerFactor`, `DiagPowerTerm`, `DiagCircuit` (`ΣΠ^eΣ`), and pure diagonal
     power-sum circuits `PureDiagCircuit` (`Σ∧Σ`), with formal `MvPolynomial` semantics, syntactic
     `wireSize`, `maxExp`, variable read counts `readCount` / `IsReadBounded`, and exact
     embeddings to and from `Depth3SPS`.
2. **Saxena Duality Composition (`Section 2`):**
   - Imports `PNP.GKKSFischerDepth3Chasm` and directly composes
     `GKKSFischerDepth3Chasm.saxena_power_sum_duality` (`saxenaNodes`, `saxenaWeights`,
     `expFactorPoly`) to rewrite any `PureDiagCircuit ℚ n` of `k` gates and max exponent `d` into
     a sum of at most `k * ((n + 1) * d + 1)` separable univariate product gates
     (`SumOfUnivProds`), plus tensor-product expansion for general `DiagCircuit` (`ΣΠ^eΣ`).
3. **Computable White-Box Basis-Folding `PIT` (`Section 3`):**
   - Implements a completely computable pivot-basis reduction algorithm (`foldTensorBasis`,
     `whiteBoxTensorPIT`) over any `[Field F] [DecidableEq F]`, maintaining at most `T` pivot
     vectors in `F^T` across `n` coordinates (`O(n * d * T^3)` field operations), and proves
     exact soundness and completeness (`whiteBoxTensorPIT_iff`) as well as the composed
     polynomial-time white-box `PIT` theorem for diagonal circuits (`saxena_pureDiag_whitebox_pit`).
4. **Multilinear Depth-4, Bounded-Read, and Non-Commutative Separations (`Section 4`):**
   - Formalizes `Depth4MultilinearCircuit` (`Σ^{[k]}ΠΣΠ` with disjoint variable supports per product
     gate), proves `IsMultilinear` preservation, bridges `PNP.SV15ReadOncePITTheorem` (`ROF`
     sums and `svHittingSet`), separates diagonal power sums from read-once formulas
     (`diag_separates_from_readOnce`), separates commutative algebraic circuits from
     non-commutative `FreeAlgebra` via `[X₀, X₁] ≠ 0` (`nc_commutator_separates_from_commutative`),
     and provides choice-free `decide` sharpness witnesses.

## Related Mechanizations & Prior-Art Boundaries

Constructively credits and maintains zero overlap with:
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/*` and `PurePower/Jacobian.lean`),
- `https://github.com/wangqy031216-cloud/turing-agent-formalizations` (`OAI/Algebra/FormulaHitting/*`),
- existing repository modules (`PNP.GKKSFischerDepth3Chasm`, `PNP.SV15ReadOncePITTheorem`,
  `PNP.QuadraticSGDepth4PITAtlas`).
-/

set_option autoImplicit false

namespace PNP.SaxenaDiagonalDualityPITCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.AgrawalVinayDepth4Chasm
open PNP.GKKSFischerDepth3Chasm
open PNP.SV15ReadOnceFormulaCore
open PNP.SV15GeneratorAndJustificationCore
open PNP.SV15ReadOncePITTheorem

/-! ## Section 1: Diagonal Depth-3 / Depth-4 Circuit Models (`ΣΠ^eΣ` and `Σ∧Σ`) -/

/-- A powered linear-form factor `L^exp` inside a `ΣΠ^eΣ` diagonal circuit gate. -/
structure DiagPowerFactor (F : Type) (n : Nat) where
  -- Underlying affine linear form `L(X) = c + ∑ i, a_i X_i`.
  form : LinearForm F n
  -- Exponent `exp` applied to the linear form.
  powExp : Nat

namespace DiagPowerFactor

/-- Formal polynomial `L.toMvPoly ^ exp` denoted by a `DiagPowerFactor`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (pf : DiagPowerFactor F n) : MvPolynomial (Fin n) F :=
  pf.form.toMvPoly ^ pf.powExp

/-- Direct evaluation of a `DiagPowerFactor` at an assignment `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat}
    (pf : DiagPowerFactor F n) (x : Fin n → F) : F :=
  (pf.form.const + ∑ i : Fin n, pf.form.coeffs i * x i) ^ pf.powExp

/-- Evaluation agrees with `MvPolynomial.eval` of `toMvPoly`. -/
theorem eval_eq_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (pf : DiagPowerFactor F n) (x : Fin n → F) :
    pf.eval x = MvPolynomial.eval x pf.toMvPoly := by
  simp [eval, toMvPoly, LinearForm.toMvPoly, map_pow, map_add, map_sum, map_mul]

/-- Total degree of `pf.toMvPoly` is bounded by `pf.powExp`. -/
theorem totalDegree_le {F : Type} [CommSemiring F] {n : Nat}
    (pf : DiagPowerFactor F n) : pf.toMvPoly.totalDegree ≤ pf.powExp := by
  have hlin : pf.form.toMvPoly.totalDegree ≤ 1 := by
    unfold LinearForm.toMvPoly
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_C]
    · refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun i _ => ?_)
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact hX)
  calc pf.toMvPoly.totalDegree
      = (pf.form.toMvPoly ^ pf.powExp).totalDegree := rfl
    _ ≤ pf.powExp * pf.form.toMvPoly.totalDegree := MvPolynomial.totalDegree_pow _ _
    _ ≤ pf.powExp * 1 := Nat.mul_le_mul_left pf.powExp hlin
    _ = pf.powExp := Nat.mul_one pf.powExp

/-- Whether variable `v` occurs with nonzero coefficient in `pf.form`. -/
def usesVar {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (pf : DiagPowerFactor F n) (v : Fin n) : Bool :=
  decide (pf.form.coeffs v ≠ 0)

end DiagPowerFactor

/-- A single `Π^eΣ` product term `coeff * ∏ (L_j ^ e_j)` inside a `DiagCircuit`. -/
structure DiagPowerTerm (F : Type) (n : Nat) where
  -- Scalar multiplier on the product gate.
  coeff : F
  -- Factors `(L_j, e_j)` multiplied at this gate.
  factors : List (DiagPowerFactor F n)

namespace DiagPowerTerm

/-- Formal polynomial `C coeff * ∏ pf ∈ factors, pf.toMvPoly` of a `DiagPowerTerm`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (T : DiagPowerTerm F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C T.coeff * (T.factors.map DiagPowerFactor.toMvPoly).prod

/-- Direct evaluation of a `DiagPowerTerm` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat}
    (T : DiagPowerTerm F n) (x : Fin n → F) : F :=
  T.coeff * (T.factors.map fun pf => pf.eval x).prod

/-- Evaluation agrees with `MvPolynomial.eval` of `toMvPoly`. -/
theorem eval_eq_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (T : DiagPowerTerm F n) (x : Fin n → F) :
    T.eval x = MvPolynomial.eval x T.toMvPoly := by
  unfold eval toMvPoly
  rw [map_mul, MvPolynomial.eval_C, map_list_prod]
  congr 1
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun pf _ => pf.eval_eq_toMvPoly x

/-- Sum of exponents in a `DiagPowerTerm` (its formal degree). -/
def formalDeg {F : Type} {n : Nat} (T : DiagPowerTerm F n) : Nat :=
  (T.factors.map DiagPowerFactor.powExp).sum

/-- Maximum single-factor exponent in a `DiagPowerTerm`. -/
def maxExp {F : Type} {n : Nat} (T : DiagPowerTerm F n) : Nat :=
  (T.factors.map DiagPowerFactor.powExp).foldr max 0

/-- Total degree of `T.toMvPoly` is bounded by `T.formalDeg`. -/
theorem totalDegree_le {F : Type} [CommSemiring F] {n : Nat}
    (T : DiagPowerTerm F n) : T.toMvPoly.totalDegree ≤ T.formalDeg := by
  unfold toMvPoly formalDeg
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  induction T.factors with
  | nil => simp
  | cons pf fs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add pf.totalDegree_le ih)

/-- Number of factors inside `T` referencing variable `v`. -/
def readCount {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (T : DiagPowerTerm F n) (v : Fin n) : Nat :=
  T.factors.countP fun pf => pf.usesVar v

/-- Expand a `DiagPowerTerm` into a `Depth3ProdGate` by repeating each linear form `pf.powExp` times. -/
def toDepth3ProdGate {F : Type} {n : Nat} (T : DiagPowerTerm F n) : Depth3ProdGate F n where
  coeff := T.coeff
  factors := T.factors.flatMap fun pf => List.replicate pf.powExp pf.form

/-- Expanding a `DiagPowerTerm` into `Depth3ProdGate` preserves `toMvPoly`. -/
theorem toDepth3ProdGate_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (T : DiagPowerTerm F n) : T.toDepth3ProdGate.toMvPoly = T.toMvPoly := by
  unfold toDepth3ProdGate Depth3ProdGate.toMvPoly toMvPoly
  congr 1
  induction T.factors with
  | nil => simp
  | cons pf fs ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, List.map_replicate, List.prod_replicate, DiagPowerFactor.toMvPoly]
      rw [ih]

end DiagPowerTerm

/-- Diagonal depth-4 circuit (`ΣΠ^eΣ`): sum of powered linear-form product gates. -/
structure DiagCircuit (F : Type) (n : Nat) where
  -- Top sum of `DiagPowerTerm` product gates.
  gates : List (DiagPowerTerm F n)

namespace DiagCircuit

/-- Formal polynomial computed by a `DiagCircuit`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : DiagCircuit F n) : MvPolynomial (Fin n) F :=
  (C.gates.map DiagPowerTerm.toMvPoly).sum

/-- Direct evaluation of a `DiagCircuit` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat}
    (C : DiagCircuit F n) (x : Fin n → F) : F :=
  (C.gates.map fun T => T.eval x).sum

/-- Evaluation agrees with `MvPolynomial.eval` of `toMvPoly`. -/
theorem eval_eq_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : DiagCircuit F n) (x : Fin n → F) :
    C.eval x = MvPolynomial.eval x C.toMvPoly := by
  unfold eval toMvPoly
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun T _ => T.eval_eq_toMvPoly x

/-- Top sum fan-in of a `DiagCircuit`. -/
def topFanin {F : Type} {n : Nat} (C : DiagCircuit F n) : Nat :=
  C.gates.length

/-- Maximum formal degree across all gates in a `DiagCircuit`. -/
def formalDeg {F : Type} {n : Nat} (C : DiagCircuit F n) : Nat :=
  (C.gates.map DiagPowerTerm.formalDeg).foldr max 0

/-- Maximum single-factor exponent across all gates in a `DiagCircuit`. -/
def maxExp {F : Type} {n : Nat} (C : DiagCircuit F n) : Nat :=
  (C.gates.map DiagPowerTerm.maxExp).foldr max 0

/-- Maximum product fan-in across all gates in a `DiagCircuit`. -/
def maxProdFanin {F : Type} {n : Nat} (C : DiagCircuit F n) : Nat :=
  (C.gates.map fun T => T.factors.length).foldr max 0

/-- Syntactic wire size counting linear-form inputs and exponents across the circuit. -/
def wireSize {F : Type} {n : Nat} (C : DiagCircuit F n) : Nat :=
  1 + (C.gates.map fun T => 1 + T.factors.length * (n + 2)).sum

/-- Total number of linear-form occurrences of variable `v` in `C`. -/
def readCount {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (C : DiagCircuit F n) (v : Fin n) : Nat :=
  (C.gates.map fun T => T.readCount v).sum

/-- Predicate asserting every variable occurs at most `k` times across linear forms in `C`. -/
def IsReadBounded {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (C : DiagCircuit F n) (k : Nat) : Prop :=
  ∀ v : Fin n, C.readCount v ≤ k

/-- Convert a `DiagCircuit` into an equivalent `Depth3SPS` circuit by unrolling exponents. -/
def toDepth3SPS {F : Type} {n : Nat} (C : DiagCircuit F n) : Depth3SPS F n where
  gates := C.gates.map DiagPowerTerm.toDepth3ProdGate

/-- `toDepth3SPS` preserves polynomial semantics identically. -/
theorem toDepth3SPS_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : DiagCircuit F n) : C.toDepth3SPS.toMvPoly = C.toMvPoly := by
  unfold toDepth3SPS Depth3SPS.toMvPoly toMvPoly
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun T _ => T.toDepth3ProdGate_toMvPoly

/-- Embed any `Depth3SPS F n` into `DiagCircuit F n` with unit exponents `e = 1`. -/
def ofDepth3SPS {F : Type} {n : Nat} (C : Depth3SPS F n) : DiagCircuit F n where
  gates := C.gates.map fun G =>
    ⟨G.coeff, G.factors.map fun L => ⟨L, 1⟩⟩

/-- Embedding `Depth3SPS` into `DiagCircuit` preserves `toMvPoly`. -/
theorem ofDepth3SPS_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : Depth3SPS F n) : (ofDepth3SPS C).toMvPoly = C.toMvPoly := by
  unfold ofDepth3SPS toMvPoly Depth3SPS.toMvPoly
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  simp only [Function.comp_apply, DiagPowerTerm.toMvPoly, Depth3ProdGate.toMvPoly,
    List.map_map]
  congr 2
  refine List.map_congr_left fun L _ => ?_
  simp [DiagPowerFactor.toMvPoly]

end DiagCircuit

/-- Pure diagonal power-sum circuit (`Σ∧Σ`): `∑ r, coeff_r * (form_r)^exp_r`. -/
structure PureDiagTerm (F : Type) (n : Nat) where
  -- Scalar coefficient.
  coeff : F
  -- Linear form base.
  form : LinearForm F n
  -- Power exponent.
  powExp : Nat

namespace PureDiagTerm

/-- Formal polynomial `C coeff * form.toMvPoly ^ exp`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (T : PureDiagTerm F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C T.coeff * T.form.toMvPoly ^ T.powExp

/-- Direct evaluation of a `PureDiagTerm` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat}
    (T : PureDiagTerm F n) (x : Fin n → F) : F :=
  T.coeff * (T.form.const + ∑ i : Fin n, T.form.coeffs i * x i) ^ T.powExp

/-- Evaluation agrees with `MvPolynomial.eval` of `toMvPoly`. -/
theorem eval_eq_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (T : PureDiagTerm F n) (x : Fin n → F) :
    T.eval x = MvPolynomial.eval x T.toMvPoly := by
  simp [eval, toMvPoly, LinearForm.toMvPoly, map_mul, map_pow, map_add, map_sum]

end PureDiagTerm

/-- Pure diagonal circuit (`Σ∧Σ`): sum of powered linear forms. -/
structure PureDiagCircuit (F : Type) (n : Nat) where
  -- List of `coeff * L^exp` summands.
  terms : List (PureDiagTerm F n)

namespace PureDiagCircuit

/-- Formal polynomial computed by a `PureDiagCircuit`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : PureDiagCircuit F n) : MvPolynomial (Fin n) F :=
  (C.terms.map PureDiagTerm.toMvPoly).sum

/-- Direct evaluation of a `PureDiagCircuit` at `x : Fin n → F`. -/
def eval {F : Type} [CommSemiring F] {n : Nat}
    (C : PureDiagCircuit F n) (x : Fin n → F) : F :=
  (C.terms.map fun T => T.eval x).sum

/-- Evaluation agrees with `MvPolynomial.eval` of `toMvPoly`. -/
theorem eval_eq_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : PureDiagCircuit F n) (x : Fin n → F) :
    C.eval x = MvPolynomial.eval x C.toMvPoly := by
  unfold eval toMvPoly
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun T _ => T.eval_eq_toMvPoly x

/-- Maximum exponent occurring in a `PureDiagCircuit`. -/
def maxExp {F : Type} {n : Nat} (C : PureDiagCircuit F n) : Nat :=
  (C.terms.map PureDiagTerm.powExp).foldr max 0

/-- Every term exponent in `C` is at most `C.maxExp`. -/
theorem exp_le_maxExp {F : Type} {n : Nat} (C : PureDiagCircuit F n)
    {T : PureDiagTerm F n} (hT : T ∈ C.terms) : T.powExp ≤ C.maxExp := by
  rcases C with ⟨ts⟩
  dsimp only [maxExp]
  induction ts with
  | nil => simp at hT
  | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hT with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

/-- Embed a `PureDiagCircuit` into `DiagCircuit` with product fan-in `≤ 1`. -/
def toDiagCircuit {F : Type} {n : Nat} (C : PureDiagCircuit F n) : DiagCircuit F n where
  gates := C.terms.map fun T => ⟨T.coeff, [⟨T.form, T.powExp⟩]⟩

/-- Embedding `PureDiagCircuit` into `DiagCircuit` preserves `toMvPoly`. -/
theorem toDiagCircuit_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : PureDiagCircuit F n) : C.toDiagCircuit.toMvPoly = C.toMvPoly := by
  unfold toDiagCircuit DiagCircuit.toMvPoly toMvPoly
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun T _ => ?_
  simp [DiagPowerTerm.toMvPoly, DiagPowerFactor.toMvPoly, PureDiagTerm.toMvPoly]

end PureDiagCircuit

/-! ## Section 2: Saxena Duality Composition (`saxena_power_sum_duality`) -/

/-- A separable univariate product gate `coeff * ∏_{j=0}^{n-1} f_j(X_j)` of degree `≤ d`. -/
structure UnivProdGate (F : Type) [Semiring F] (n : Nat) where
  -- Scalar weight of this product term.
  coeff : F
  -- Univariate factor `f_j` evaluated at variable `X_j`.
  factors : Fin n → Polynomial F

namespace UnivProdGate

/-- Formal polynomial `C coeff * ∏ j, aeval (X j) (factors j)` in `MvPolynomial (Fin n) F`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (G : UnivProdGate F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C G.coeff * ∏ j : Fin n, Polynomial.aeval (MvPolynomial.X j) (G.factors j)

/-- Exact coefficient of monomial `μ : Fin n →₀ Nat` inside a univariate polynomial `aeval`. -/
private theorem coeff_aeval_X_eq {F : Type} [CommSemiring F] {n : Nat}
    (p : Polynomial F) (j : Fin n) (μ : Fin n →₀ Nat) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F) p).coeff μ =
      if μ = Finsupp.single j (μ j) then p.coeff (μ j) else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Polynomial.coeff_add]
      change (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F) p).coeff μ +
          (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F) q).coeff μ = _
      rw [hp, hq]
      split_ifs <;> simp
  | monomial k a =>
      simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      by_cases hμ : μ = Finsupp.single j (μ j)
      · by_cases hk : k = μ j
        · have hs : Finsupp.single j k = μ := by rw [hk, ← hμ]
          have hL : (if Finsupp.single j k = μ then a else 0) = a :=
            by simp only [eq_true hs, ↓reduceIte]
          have hR : (if μ = Finsupp.single j (μ j) then (if k = μ j then a else 0) else 0) =
              a :=
            by simp only [eq_true hμ, eq_true hk, ↓reduceIte]
          rw [hL, hR]
        · have hs : Finsupp.single j k ≠ μ := fun h => hk (by
            have := congrArg (fun f : Fin n →₀ Nat => f j) h
            simpa using this)
          have hL : (if Finsupp.single j k = μ then a else 0) = 0 :=
            by simp only [eq_false hs, ↓reduceIte]
          have hR : (if μ = Finsupp.single j (μ j) then (if k = μ j then a else 0) else 0) =
              0 :=
            by simp only [eq_true hμ, eq_false hk, ↓reduceIte]
          rw [hL, hR]
      · have hs : Finsupp.single j k ≠ μ := fun h => hμ (by
          rw [← h]
          ext i
          by_cases hij : i = j <;> simp [hij])
        have hL : (if Finsupp.single j k = μ then a else 0) = 0 :=
          by simp only [eq_false hs, ↓reduceIte]
        have hR : (if μ = Finsupp.single j (μ j) then (if k = μ j then a else 0) else 0) =
            0 :=
          by simp only [eq_false hμ, ↓reduceIte]
        rw [hL, hR]

/-- Exact coefficient of monomial `μ` inside a `UnivProdGate`: product of per-coordinate
coefficients `G.coeff * ∏ j, (G.factors j).coeff (μ j)`. -/
theorem coeff_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (G : UnivProdGate F n) (μ : Fin n →₀ Nat) :
    G.toMvPoly.coeff μ = G.coeff * ∏ j : Fin n, (G.factors j).coeff (μ j) := by
  classical
  unfold toMvPoly
  rw [MvPolynomial.coeff_C_mul]
  congr 1
  have hprod : ∀ (s : Finset (Fin n)) (ν : Fin n →₀ Nat),
      (∀ i, i ∉ s → ν i = 0) →
      (∏ j ∈ s, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F)
        (G.factors j)).coeff ν =
        ∏ j ∈ s, (G.factors j).coeff (ν j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro ν hν
        have hν0 : ν = 0 := Finsupp.ext fun i => hν i (Finset.notMem_empty i)
        subst hν0
        simp
    | insert a s ha ih =>
        intro ν hν
        rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPolynomial.coeff_mul]
        let ν₁ : Fin n →₀ Nat := Finsupp.single a (ν a)
        let ν₂ : Fin n →₀ Nat := ν - ν₁
        have hsum_ν : ν₁ + ν₂ = ν := by
          ext i
          by_cases hi : i = a
          · subst hi; simp [ν₁, ν₂]
          · simp [ν₁, ν₂]
        have hν2_out : ∀ i, i ∉ s → ν₂ i = 0 := by
          intro i his
          by_cases hia : i = a
          · subst hia; simp [ν₁, ν₂]
          · have hi_out : i ∉ insert a s := fun h => by
              rcases Finset.mem_insert.mp h with rfl | hs
              · exact hia rfl
              · exact his hs
            simp [ν₁, ν₂, hia, hν i hi_out]
        have hmem_pair : (ν₁, ν₂) ∈ Finset.antidiagonal ν :=
          Finset.mem_antidiagonal.mpr hsum_ν
        rw [Finset.sum_eq_single (ν₁, ν₂)]
        · have hc1 := coeff_aeval_X_eq (G.factors a) a ν₁
          have hν1_single : ν₁ = Finsupp.single a (ν₁ a) := by simp [ν₁]
          have hc1' : (Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin n) F)
              (G.factors a)).coeff ν₁ = (G.factors a).coeff (ν₁ a) := by
            rw [hc1]
            simp only [eq_true hν1_single, ↓reduceIte]
          have hν1a : ν₁ a = ν a := by simp [ν₁]
          have hν2_eq : ∀ j ∈ s, ν₂ j = ν j := fun j hj => by
            have hja : j ≠ a := fun h => ha (h ▸ hj)
            simp [ν₁, ν₂, hja]
          rw [hc1', hν1a, ih ν₂ hν2_out]
          congr 1
          exact Finset.prod_congr rfl fun j hj => by rw [hν2_eq j hj]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have hc1 := coeff_aeval_X_eq (G.factors a) a x.1
          by_cases hx1 : x.1 = Finsupp.single a (x.1 a)
          · have hsupp2 : ∃ i, i ∉ s ∧ x.2 i ≠ 0 := by
              by_contra hno
              push Not at hno
              have hxa : x.1 a = ν a := by
                have hpt := congrArg (fun f : Fin n →₀ Nat => f a) hx
                simpa [hno a ha] using hpt
              have hx1eq : x.1 = ν₁ := by rw [hx1, hxa]
              have hx2eq : x.2 = ν₂ := by
                ext i
                have hpt := congrArg (fun f : Fin n →₀ Nat => f i) hx
                have hpt' := congrArg (fun f : Fin n →₀ Nat => f i) hsum_ν
                rw [hx1eq] at hpt
                simp only [Finsupp.coe_add, Pi.add_apply] at hpt hpt'
                omega
              exact hne (Prod.ext hx1eq hx2eq)
            obtain ⟨i, his, hxi⟩ := hsupp2
            have hmem0 : (∏ j ∈ s, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F)
                (G.factors j)).coeff x.2 = 0 := by
              by_contra hnz
              have hsub : (∏ j ∈ s, Polynomial.aeval
                  (MvPolynomial.X j : MvPolynomial (Fin n) F) (G.factors j)).vars ⊆ s := by
                refine (MvPolynomial.vars_prod _).trans ?_
                rw [Finset.biUnion_subset]
                intro j hj u hu
                have hsub_j : (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F)
                    (G.factors j)).vars ⊆ {j} := by
                  have hpk : ∀ q : Polynomial F, (Polynomial.aeval
                      (MvPolynomial.X j : MvPolynomial (Fin n) F) q).vars ⊆ {j} := by
                    intro q
                    induction q using Polynomial.induction_on' with
                    | add a b ha' hb' =>
                        rw [map_add]
                        exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ha' hb')
                    | monomial k c =>
                        simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
                        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
                        by_cases hc : c = 0
                        · simp [hc]
                        · intro v hv
                          have hvm := (MvPolynomial.vars_monomial hc).subset hv
                          have := Finsupp.support_single_subset hvm
                          simpa using this
                  exact hpk (G.factors j)
                have := hsub_j hu
                simp only [Finset.mem_singleton] at this
                rwa [this]
              have hivar : i ∈ (∏ j ∈ s, Polynomial.aeval
                  (MvPolynomial.X j : MvPolynomial (Fin n) F) (G.factors j)).vars :=
                (MvPolynomial.mem_vars_iff_mem_support i).mpr
                  ⟨x.2, MvPolynomial.mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr hxi⟩
              exact his (hsub hivar)
            rw [hmem0, mul_zero]
          · simp only [hx1, ↓reduceIte] at hc1
            rw [hc1, zero_mul]
        · intro hnot; exact absurd hmem_pair hnot
  exact hprod Finset.univ μ (fun i hi => absurd (Finset.mem_univ i) hi)

end UnivProdGate

/-- Sum of separable univariate product gates `∑ g, g.coeff * ∏ j, g.factors j (X_j)`. -/
structure SumOfUnivProds (F : Type) [Semiring F] (n : Nat) where
  -- List of univariate product terms.
  gates : List (UnivProdGate F n)

namespace SumOfUnivProds

/-- Formal polynomial computed by a `SumOfUnivProds` expression. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (S : SumOfUnivProds F n) : MvPolynomial (Fin n) F :=
  (S.gates.map UnivProdGate.toMvPoly).sum

private theorem mvPoly_coeff_list_sum {F : Type} [CommSemiring F] {n : Nat}
    (l : List (MvPolynomial (Fin n) F)) (μ : Fin n →₀ Nat) :
    l.sum.coeff μ = (l.map fun p => p.coeff μ).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
      simp only [List.sum_cons, List.map_cons, AddMonoidAlgebra.coeff_add]
      change p.coeff μ + ps.sum.coeff μ = _
      rw [ih]

/-- Exact monomial coefficient extraction for `SumOfUnivProds`. -/
theorem coeff_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (S : SumOfUnivProds F n) (μ : Fin n →₀ Nat) :
    S.toMvPoly.coeff μ = (S.gates.map fun G =>
      G.coeff * ∏ j : Fin n, (G.factors j).coeff (μ j)).sum := by
  unfold toMvPoly
  rw [mvPoly_coeff_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun G _ => G.coeff_toMvPoly μ

/-- Tensor product of two `SumOfUnivProds` expressions (`S₁ * S₂`). -/
noncomputable def mul {F : Type} [CommSemiring F] {n : Nat}
    (S₁ S₂ : SumOfUnivProds F n) : SumOfUnivProds F n where
  gates := S₁.gates.flatMap fun g₁ => S₂.gates.map fun g₂ =>
    ⟨g₁.coeff * g₂.coeff, fun j => g₁.factors j * g₂.factors j⟩

/-- `SumOfUnivProds.mul` preserves polynomial multiplication exactly. -/
theorem mul_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (S₁ S₂ : SumOfUnivProds F n) : (S₁.mul S₂).toMvPoly = S₁.toMvPoly * S₂.toMvPoly := by
  unfold mul toMvPoly
  rcases S₁ with ⟨gs₁⟩
  rcases S₂ with ⟨gs₂⟩
  induction gs₁ with
  | nil => simp
  | cons g₁ tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul]
      rw [ih]
      congr 1
      clear ih
      induction gs₂ with
      | nil => simp
      | cons g₂ tl₂ ih₂ =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          rw [ih₂]
          congr 1
          unfold UnivProdGate.toMvPoly
          simp only [map_mul, Finset.prod_mul_distrib]
          ring

/-- Identity `SumOfUnivProds` representing the constant polynomial `1`. -/
noncomputable def one (F : Type) [CommSemiring F] (n : Nat) : SumOfUnivProds F n where
  gates := [⟨1, fun _ => 1⟩]

/-- `SumOfUnivProds.one` evaluates to `1`. -/
@[simp] theorem one_toMvPoly (F : Type) [CommSemiring F] (n : Nat) :
    (one F n).toMvPoly = 1 := by
  simp [one, toMvPoly, UnivProdGate.toMvPoly]

/-- Scale every gate in a `SumOfUnivProds` by `c : F`. -/
def scale {F : Type} [Semiring F] {n : Nat} (c : F) (S : SumOfUnivProds F n) :
    SumOfUnivProds F n where
  gates := S.gates.map fun g => ⟨c * g.coeff, g.factors⟩

/-- `SumOfUnivProds.scale` scales `toMvPoly` by `MvPolynomial.C c`. -/
theorem scale_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (c : F) (S : SumOfUnivProds F n) : (S.scale c).toMvPoly = MvPolynomial.C c * S.toMvPoly := by
  unfold scale toMvPoly
  rcases S with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih]
      congr 1
      unfold UnivProdGate.toMvPoly
      rw [map_mul, mul_assoc]

end SumOfUnivProds

/-- Univariate factor `E_a(α * coeff * T)` appearing after Saxena's duality transform. -/
noncomputable def saxenaUnivFactor (a : Nat) (coeff α : ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (a + 1),
    Polynomial.C ((r.factorial : ℚ)⁻¹ * coeff ^ r * α ^ r) * Polynomial.X ^ r

/-- `saxenaUnivFactor a coeff α` has degree at most `a`. -/
theorem saxenaUnivFactor_natDegree_le (a : Nat) (coeff α : ℚ) :
    (saxenaUnivFactor a coeff α).natDegree ≤ a := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  unfold saxenaUnivFactor
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hne : m ≠ r := by omega
  rw [Polynomial.coeff_C_mul_X_pow]
  simp [hne]

/-- Evaluating `saxenaUnivFactor a coeff α` at `X j` matches
`(expFactorPoly a (C coeff * X j)).eval (C α)`. -/
theorem saxenaUnivFactor_aeval_eq {n : Nat} (a : Nat) (coeff α : ℚ) (j : Fin n) :
    Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) (saxenaUnivFactor a coeff α) =
      (expFactorPoly a (MvPolynomial.C coeff * MvPolynomial.X j)).eval (MvPolynomial.C α) := by
  unfold saxenaUnivFactor expFactorPoly
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

/-- Scalar factor `(expFactorPoly a c).eval α` contributed by the constant term `c`. -/
noncomputable def saxenaConstEval (a : Nat) (c α : ℚ) : ℚ :=
  (expFactorPoly a c).eval α

/-- Lifting `expFactorPoly a (MvPolynomial.C c)` evaluated at `MvPolynomial.C α` equals
`MvPolynomial.C ((expFactorPoly a c).eval α)`. -/
private theorem expFactorPoly_C_eval_C {n : Nat} (a : Nat) (c α : ℚ) :
    (expFactorPoly a (MvPolynomial.C c : MvPolynomial (Fin n) ℚ)).eval (MvPolynomial.C α) =
      MvPolynomial.C ((expFactorPoly a c).eval α) := by
  unfold expFactorPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Convert a single rational diagonal power term `c * L(X)^a` into `(n + 1) * a + 1`
separable univariate product gates via `GKKSFischerDepth3Chasm.saxena_power_sum_duality`. -/
noncomputable def pureDiagTermToUnivProds {n : Nat} (T : PureDiagTerm ℚ n) : SumOfUnivProds ℚ n where
  gates := (List.finRange ((n + 1) * T.powExp + 1)).map fun i =>
    let α := saxenaNodes ((n + 1) * T.powExp + 1) 1 i
    let w := T.coeff * saxenaWeights (n + 1) T.powExp 1 i *
      ((expFactorPoly T.powExp T.form.const).eval α)
    ⟨w, fun j => saxenaUnivFactor T.powExp (T.form.coeffs j) α⟩

/-- **Saxena Linear-Power Duality (`saxena_linear_power_duality`):**
For any `T : PureDiagTerm ℚ n` computing `c * L(X)^a`, `pureDiagTermToUnivProds T` has exactly
`(n + 1) * a + 1` separable univariate product gates of degree `≤ a` and computes the exact
same polynomial `T.toMvPoly`, derived directly by composing
`GKKSFischerDepth3Chasm.saxena_power_sum_duality`. -/
theorem saxena_linear_power_duality {n : Nat} (T : PureDiagTerm ℚ n) :
    (pureDiagTermToUnivProds T).gates.length = (n + 1) * T.powExp + 1 ∧
    (∀ g ∈ (pureDiagTermToUnivProds T).gates, ∀ j : Fin n, (g.factors j).natDegree ≤ T.powExp) ∧
    (pureDiagTermToUnivProds T).toMvPoly = T.toMvPoly := by
  refine ⟨by simp [pureDiagTermToUnivProds], ?_, ?_⟩
  · intro g hg j
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact saxenaUnivFactor_natDegree_le T.powExp (T.form.coeffs j) _
  · let u : Fin (n + 1) → MvPolynomial (Fin n) ℚ := Fin.cases
      (MvPolynomial.C T.form.const)
      (fun j => MvPolynomial.C (T.form.coeffs j) * MvPolynomial.X j)
    have hsum_u : ∑ v : Fin (n + 1), u v = T.form.toMvPoly := by
      rw [Fin.sum_univ_succ]
      simp [u, LinearForm.toMvPoly]
    have hduality := GKKSFischerDepth3Chasm.saxena_power_sum_duality
      (M := n + 1) (a := T.powExp) (b := 1) (le_refl 1) u
    rw [hsum_u] at hduality
    have hpoly : T.toMvPoly = MvPolynomial.C T.coeff * (∑ i : Fin ((n + 1) * T.powExp + 1),
        (saxenaWeights (n + 1) T.powExp 1 i) •
          ∏ v : Fin (n + 1), (expFactorPoly T.powExp (u v)).eval
            (algebraMap ℚ (MvPolynomial (Fin n) ℚ)
              (saxenaNodes ((n + 1) * T.powExp + 1) 1 i))) := by
      rw [PureDiagTerm.toMvPoly, hduality]
    unfold pureDiagTermToUnivProds SumOfUnivProds.toMvPoly
    rw [List.map_map, ← Fin.sum_univ_def, hpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, UnivProdGate.toMvPoly]
    rw [Fin.prod_univ_succ]
    simp only [u, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq]
    rw [expFactorPoly_C_eval_C]
    have hprod_eq :
        (∏ j : Fin n, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) ℚ)
          (saxenaUnivFactor T.powExp (T.form.coeffs j) (saxenaNodes ((n + 1) * T.powExp + 1) 1 i))) =
        ∏ j : Fin n, (expFactorPoly T.powExp (MvPolynomial.C (T.form.coeffs j) * MvPolynomial.X j)).eval
          (MvPolynomial.C (saxenaNodes ((n + 1) * T.powExp + 1) 1 i)) :=
      Finset.prod_congr rfl fun j _ => saxenaUnivFactor_aeval_eq T.powExp _ _ j
    rw [hprod_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul,
      MvPolynomial.C_mul]
    ring

/-- Compile an entire `PureDiagCircuit ℚ n` (`Σ∧Σ`) into a `SumOfUnivProds ℚ n`. -/
noncomputable def PureDiagCircuit.toSumOfUnivProds {n : Nat}
    (C : PureDiagCircuit ℚ n) : SumOfUnivProds ℚ n where
  gates := C.terms.flatMap fun T => (pureDiagTermToUnivProds T).gates

/-- **Saxena Pure-Diagonal Circuit Duality (`saxena_pureDiag_duality`):**
Every `PureDiagCircuit ℚ n` of `k = C.terms.length` terms and max exponent `d = C.maxExp` compiles
via `saxena_power_sum_duality` into a `SumOfUnivProds ℚ n` of at most `k * ((n + 1) * d + 1)`
separable univariate product gates of degree `≤ d`, preserving `toMvPoly` identically. -/
theorem saxena_pureDiag_duality {n : Nat} (C : PureDiagCircuit ℚ n) :
    C.toSumOfUnivProds.gates.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
    (∀ g ∈ C.toSumOfUnivProds.gates, ∀ j : Fin n, (g.factors j).natDegree ≤ C.maxExp) ∧
    C.toSumOfUnivProds.toMvPoly = C.toMvPoly := by
  refine ⟨?_, ?_, ?_⟩
  · have hlen : C.toSumOfUnivProds.gates.length =
        (C.terms.map fun T => (pureDiagTermToUnivProds T).gates.length).sum := by
      unfold PureDiagCircuit.toSumOfUnivProds
      rw [List.length_flatMap]
    rw [hlen]
    have hbound : ∀ T ∈ C.terms, (pureDiagTermToUnivProds T).gates.length ≤
        (n + 1) * C.maxExp + 1 := by
      intro T hT
      rw [(saxena_linear_power_duality T).1]
      exact Nat.succ_le_succ (Nat.mul_le_mul_left (n + 1) (C.exp_le_maxExp hT))
    have hsum_le : ∀ ts : List (PureDiagTerm ℚ n),
        (∀ T ∈ ts, (pureDiagTermToUnivProds T).gates.length ≤ (n + 1) * C.maxExp + 1) →
        (ts.map fun T => (pureDiagTermToUnivProds T).gates.length).sum ≤
          ts.length * ((n + 1) * C.maxExp + 1) := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hts t List.mem_cons_self
          have h2 := ih fun x hx => hts x (List.mem_cons_of_mem t hx)
          calc (pureDiagTermToUnivProds t).gates.length +
                (ts.map fun T => (pureDiagTermToUnivProds T).gates.length).sum
              ≤ ((n + 1) * C.maxExp + 1) + ts.length * ((n + 1) * C.maxExp + 1) :=
                Nat.add_le_add h1 h2
            _ = (ts.length + 1) * ((n + 1) * C.maxExp + 1) := by ring
    exact hsum_le C.terms hbound
  · intro g hg j
    unfold PureDiagCircuit.toSumOfUnivProds at hg
    rcases List.mem_flatMap.mp hg with ⟨T, hT, hgT⟩
    exact ((saxena_linear_power_duality T).2.1 g hgT j).trans (C.exp_le_maxExp hT)
  · unfold PureDiagCircuit.toSumOfUnivProds SumOfUnivProds.toMvPoly PureDiagCircuit.toMvPoly
    rcases C with ⟨ts⟩
    induction ts with
    | nil => simp
    | cons t ts ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        rw [ih]
        congr 1
        exact (saxena_linear_power_duality t).2.2

/-- Convert a general `DiagPowerTerm ℚ n` (`Π^eΣ`) into `SumOfUnivProds ℚ n` via tensor products
of `saxena_linear_power_duality`. -/
noncomputable def DiagPowerTerm.toSumOfUnivProds {n : Nat}
    (T : DiagPowerTerm ℚ n) : SumOfUnivProds ℚ n :=
  (T.factors.foldr (fun pf acc =>
    (pureDiagTermToUnivProds ⟨1, pf.form, pf.powExp⟩).mul acc)
    (SumOfUnivProds.one ℚ n)).scale T.coeff

/-- `DiagPowerTerm.toSumOfUnivProds` preserves `toMvPoly` identically. -/
theorem DiagPowerTerm.toSumOfUnivProds_toMvPoly {n : Nat}
    (T : DiagPowerTerm ℚ n) : T.toSumOfUnivProds.toMvPoly = T.toMvPoly := by
  unfold toSumOfUnivProds toMvPoly
  rw [SumOfUnivProds.scale_toMvPoly]
  congr 1
  induction T.factors with
  | nil => simp
  | cons pf fs ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [SumOfUnivProds.mul_toMvPoly, ih, (saxena_linear_power_duality _).2.2]
      simp [PureDiagTerm.toMvPoly, DiagPowerFactor.toMvPoly]

/-- Convert an arbitrary `DiagCircuit ℚ n` (`ΣΠ^eΣ`) into `SumOfUnivProds ℚ n`. -/
noncomputable def DiagCircuit.toSumOfUnivProds {n : Nat}
    (C : DiagCircuit ℚ n) : SumOfUnivProds ℚ n where
  gates := C.gates.flatMap fun T => T.toSumOfUnivProds.gates

/-- `DiagCircuit.toSumOfUnivProds` preserves `toMvPoly` identically. -/
theorem DiagCircuit.toSumOfUnivProds_toMvPoly {n : Nat}
    (C : DiagCircuit ℚ n) : C.toSumOfUnivProds.toMvPoly = C.toMvPoly := by
  unfold toSumOfUnivProds SumOfUnivProds.toMvPoly toMvPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      rw [ih]
      congr 1
      exact g.toSumOfUnivProds_toMvPoly

/-! ## Section 3: Computable White-Box Basis-Folding `PIT` (`O(n · d · T³)`) -/

/-- Explicit finite-degree separable univariate tensor gate `(coeff, factors)` over `F`. -/
structure UnivTensorGate (F : Type) (n d : Nat) where
  -- Scalar weight of this tensor term.
  coeff : F
  -- Coefficient arrays `factors j e` for `e ≤ d`.
  factors : Fin n → Fin (d + 1) → F

/-- Convert a `UnivProdGate F n` of degree `≤ d` into a `UnivTensorGate F n d`. -/
noncomputable def UnivProdGate.toTensorGate {F : Type} [Semiring F] (n d : Nat)
    (G : UnivProdGate F n) : UnivTensorGate F n d where
  coeff := G.coeff
  factors := fun j e => (G.factors j).coeff e.val

/-- Convert a `UnivTensorGate F n d` back to a `UnivProdGate F n`. -/
noncomputable def UnivTensorGate.toUnivProdGate {F : Type} [CommSemiring F] {n d : Nat}
    (G : UnivTensorGate F n d) : UnivProdGate F n where
  coeff := G.coeff
  factors := fun j => ∑ e : Fin (d + 1), Polynomial.C (G.factors j e) * Polynomial.X ^ e.val

/-- Formal polynomial computed by a list of `UnivTensorGate F n d`. -/
noncomputable def univTensorListToMvPoly {F : Type} [CommSemiring F] {n d : Nat}
    (gs : List (UnivTensorGate F n d)) : MvPolynomial (Fin n) F :=
  (gs.map fun g => g.toUnivProdGate.toMvPoly).sum

/-- Exact monomial-coefficient preservation when converting degree-`≤ d` `SumOfUnivProds` to
`UnivTensorGate`. -/
theorem sumOfUnivProds_toTensorList_eq {F : Type} [CommSemiring F] {n d : Nat}
    (S : SumOfUnivProds F n) (hdeg : ∀ g ∈ S.gates, ∀ j : Fin n, (g.factors j).natDegree ≤ d) :
    univTensorListToMvPoly (S.gates.map (UnivProdGate.toTensorGate n d)) = S.toMvPoly := by
  unfold univTensorListToMvPoly SumOfUnivProds.toMvPoly
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  unfold UnivTensorGate.toUnivProdGate UnivProdGate.toTensorGate UnivProdGate.toMvPoly
  refine congrArg (MvPolynomial.C g.coeff * ·) (Finset.prod_congr rfl fun j _ => ?_)
  refine congrArg (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) F)) ?_
  ext k
  rw [Polynomial.finsetSum_coeff]
  have hsum : (∑ e : Fin (d + 1), (Polynomial.C ((g.factors j).coeff e.val) *
      Polynomial.X ^ e.val).coeff k) =
      if k < d + 1 then (g.factors j).coeff k else 0 := by
    have hterm : ∀ e : Fin (d + 1), (Polynomial.C ((g.factors j).coeff e.val) *
        Polynomial.X ^ e.val).coeff k =
        if k = e.val then (g.factors j).coeff k else 0 := fun e => by
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl fun e _ => hterm e]
    by_cases hk : k < d + 1
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro e _ hne
        have hkneq : k ≠ e.val := fun heq => hne (Fin.ext heq.symm)
        simp [hkneq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hkneq : k ≠ e.val := by omega
      simp [hkneq]
  rw [hsum]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt (hdeg g hg j)
      (by omega))).symm

/-- Entry `(col, vec)` in a reduced row-echelon basis of vectors in `Fin T → F`. -/
abbrev BasisEntry (T : Nat) (F : Type) := Fin T × (Fin T → F)

/-- Pivot-echelon invariant: every `(col, v)` has `v col ≠ 0`, and every later vector vanishes at
all earlier pivot columns. -/
def BasisInvariant {T : Nat} {F : Type} [Zero F] : List (BasisEntry T F) → Prop
  | [] => True
  | (c, v) :: rest =>
      v c ≠ 0 ∧ (∀ e ∈ rest, e.2 c = 0) ∧ BasisInvariant rest

private theorem basisInvariant_mem_ne_zero {T : Nat} {F : Type} [Zero F] :
    ∀ (B : List (BasisEntry T F)), BasisInvariant B → ∀ e ∈ B, e.2 e.1 ≠ 0
  | [], _, _, he => by simp at he
  | _ :: rest, hB, e, he => by
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hB.1
      · exact basisInvariant_mem_ne_zero rest hB.2.2 e hrest

/-- Distinct pivot columns force a `BasisInvariant` list to have length at most `T`. -/
theorem basisInvariant_length_le {T : Nat} {F : Type} [Zero F] :
    ∀ B : List (BasisEntry T F), BasisInvariant B → B.length ≤ T := by
  intro B hB
  have hnodup : (B.map Prod.fst).Nodup := by
    induction B with
    | nil => simp
    | cons e rest ih =>
        rcases e with ⟨c, v⟩
        rcases hB with ⟨hvc, hzero, hrest⟩
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hrest⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e', he', hc⟩
        have h0 := hzero e' he'
        have he'0 := basisInvariant_mem_ne_zero rest hrest e' he'
        rw [← hc] at h0
        exact he'0 h0
  calc B.length = (B.map Prod.fst).length := (List.length_map _).symm
    _ ≤ Fintype.card (Fin T) := List.Nodup.length_le_card hnodup
    _ = T := Fintype.card_fin T

/-- Fraction-free pivot reduction of `v : Fin T → F` modulo an existing pivot basis `B`.
Each step clears coordinate `p.1` via cross-multiplication `p.2 p.1 • acc - acc p.1 • p.2`,
avoiding field divisions completely for fast decidable evaluation. -/
def reduceBasisVec {T : Nat} {F : Type} [Ring F]
    (B : List (BasisEntry T F)) (v : Fin T → F) : Fin T → F :=
  B.foldl (fun acc p => fun s => p.2 p.1 * acc s - acc p.1 * p.2 s) v

/-- Helper step invariance for fraction-free `reduceBasisVec`: there exists a nonzero scalar
`α : F` such that `α • v - reduceBasisVec B v ∈ Submodule.span F B` and `reduceBasisVec B v`
vanishes at all pivot columns in `B`. -/
private theorem reduceBasisVec_spec {T : Nat} {F : Type} [Field F] :
    ∀ (B : List (BasisEntry T F)), BasisInvariant B → ∀ (v : Fin T → F),
      (∃ α : F, α ≠ 0 ∧
        α • v - reduceBasisVec B v ∈ Submodule.span F {w | ∃ e ∈ B, e.2 = w}) ∧
      (∀ e ∈ B, reduceBasisVec B v e.1 = 0) := by
  intro B
  induction B with
  | nil =>
      intro _ v
      refine ⟨⟨1, one_ne_zero, ?_⟩, fun _ h => by simp at h⟩
      simp [reduceBasisVec]
  | cons p rest ih =>
      intro hB v
      rcases p with ⟨c, u⟩
      rcases hB with ⟨huc, hzero, hrest⟩
      let v' : Fin T → F := fun s => u c * v s - v c * u s
      have hv'c : v' c = 0 := by
        dsimp only [v']
        ring
      have hsub_u : (u c) • v - v' = (v c) • u := by
        ext s; simp [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨⟨β, hβ0, hβspan⟩, hrest_zero⟩ := ih hrest v'
      have hfold : reduceBasisVec ((c, u) :: rest) v = reduceBasisVec rest v' := rfl
      rw [hfold]
      refine ⟨⟨β * u c, mul_ne_zero hβ0 huc, ?_⟩, ?_⟩
      · have hspan1 : (β * u c) • v - β • v' ∈
            Submodule.span F {w | ∃ e ∈ (c, u) :: rest, e.2 = w} := by
          have heq : (β * u c) • v - β • v' = (β * v c) • u := by
            ext s
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have hpt := congrArg (fun f : Fin T → F => f s) hsub_u
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt
            calc β * u c * v s - β * v' s
                = β * (u c * v s - v' s) := by ring
              _ = β * (v c * u s) := by rw [hpt]
              _ = β * v c * u s := by ring
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, u), List.mem_cons_self, rfl⟩)
        have hspan2 : β • v' - reduceBasisVec rest v' ∈
            Submodule.span F {w | ∃ e ∈ (c, u) :: rest, e.2 = w} := by
          refine Submodule.span_mono ?_ hβspan
          rintro w ⟨e, he, rfl⟩
          exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
        have hdiff : (β * u c) • v - reduceBasisVec rest v' =
            ((β * u c) • v - β • v') + (β • v' - reduceBasisVec rest v') := by
          ext s; simp
        rw [hdiff]
        exact Submodule.add_mem _ hspan1 hspan2
      · intro e he
        rcases List.mem_cons.mp he with rfl | herest
        · have hdiff_c : (β • v' - reduceBasisVec rest v') c = 0 := by
            have hzero_c : ∀ x ∈ Submodule.span F {w | ∃ e ∈ rest, e.2 = w}, x c = 0 := by
              intro x hx
              refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
                (fun r _ _ ha => by simp [ha]) hx
              rintro w ⟨e, he_rest, rfl⟩
              exact hzero e he_rest
            exact hzero_c _ hβspan
          have hβv' : (β • v') c = 0 := by simp [hv'c]
          have hsub_c : (β • v') c - (reduceBasisVec rest v') c = 0 := hdiff_c
          rw [hβv', zero_sub, neg_eq_zero] at hsub_c
          exact hsub_c
        · exact hrest_zero e herest

/-- Pick the first index `c : Fin T` where `w c ≠ 0`, if any exists. -/
def firstNonzeroFin {T : Nat} {F : Type} [Zero F] [DecidableEq F]
    (w : Fin T → F) : Option (Fin T) :=
  (List.finRange T).find? fun i => decide (w i ≠ 0)

/-- `firstNonzeroFin w = none` implies `w = 0`, and `some c` implies `w c ≠ 0`. -/
theorem firstNonzeroFin_spec {T : Nat} {F : Type} [Zero F] [DecidableEq F] (w : Fin T → F) :
    (firstNonzeroFin w = none → w = 0) ∧
    (∀ c : Fin T, firstNonzeroFin w = some c → w c ≠ 0) := by
  constructor
  · intro hnone
    ext i
    have hfalse := List.find?_eq_none.mp hnone i (List.mem_finRange i)
    simp only [decide_eq_true_eq] at hfalse
    exact not_not.mp hfalse
  · intro c hsome
    have hpred := List.find?_some hsome
    simpa [decide_eq_true_eq] using hpred

/-- Insert a vector `v` into a pivot basis `B`, preserving `BasisInvariant` and exact span. -/
def insertBasisVec {T : Nat} {F : Type} [Ring F] [DecidableEq F]
    (B : List (BasisEntry T F)) (v : Fin T → F) : List (BasisEntry T F) :=
  let r := reduceBasisVec B v
  match firstNonzeroFin r with
  | none => B
  | some c => B ++ [(c, r)]

/-- Helper: appending `(c, r)` at the end of a `BasisInvariant` list preserves `BasisInvariant`
whenever `r c ≠ 0` and `∀ e ∈ B, r e.1 = 0`. -/
private theorem basisInvariant_append {T : Nat} {F : Type} [Zero F] :
    ∀ (B : List (BasisEntry T F)), BasisInvariant B → ∀ (c : Fin T) (r : Fin T → F),
      r c ≠ 0 → (∀ e ∈ B, r e.1 = 0) → BasisInvariant (B ++ [(c, r)]) := by
  intro B
  induction B with
  | nil =>
      intro _ c r hrc _
      exact ⟨hrc, fun _ h => by simp at h, trivial⟩
  | cons p rest ih =>
      intro hB c r hrc hzero
      rcases p with ⟨c₀, v₀⟩
      rcases hB with ⟨hv₀, hz₀, hrest⟩
      refine ⟨hv₀, ?_, ih hrest c r hrc fun e he => hzero e (List.mem_cons_of_mem _ he)⟩
      intro e he
      rcases List.mem_append.mp he with he_rest | he_last
      · exact hz₀ e he_rest
      · simp only [List.mem_singleton] at he_last
        subst he_last
        exact hzero (c₀, v₀) List.mem_cons_self

/-- `insertBasisVec` preserves `BasisInvariant` and maintains the exact linear span. -/
theorem insertBasisVec_spec {T : Nat} {F : Type} [Field F] [DecidableEq F]
    (B : List (BasisEntry T F)) (hB : BasisInvariant B) (v : Fin T → F) :
    BasisInvariant (insertBasisVec B v) ∧
    Submodule.span F {w | ∃ e ∈ insertBasisVec B v, e.2 = w} =
      Submodule.span F (insert v {w | ∃ e ∈ B, e.2 = w}) := by
  unfold insertBasisVec
  dsimp only
  obtain ⟨⟨α, hα0, hdiff_span⟩, hzero⟩ := reduceBasisVec_spec B hB v
  obtain ⟨hnone, hsome⟩ := firstNonzeroFin_spec (reduceBasisVec B v)
  cases hfind : firstNonzeroFin (reduceBasisVec B v) with
  | none =>
      have hr0 : reduceBasisVec B v = 0 := hnone hfind
      rw [hr0, sub_zero] at hdiff_span
      have hv_span : v ∈ Submodule.span F {w | ∃ e ∈ B, e.2 = w} := by
        have hsm := Submodule.smul_mem _ α⁻¹ hdiff_span
        rwa [smul_smul, inv_mul_cancel₀ hα0, one_smul] at hsm
      refine ⟨hB, le_antisymm (Submodule.span_mono fun w hw => Set.mem_insert_of_mem v hw) ?_⟩
      rw [Submodule.span_le]
      rintro w (rfl | hw)
      · exact hv_span
      · exact Submodule.subset_span hw
  | some c =>
      have hrc : reduceBasisVec B v c ≠ 0 := hsome c hfind
      refine ⟨basisInvariant_append B hB c (reduceBasisVec B v) hrc hzero, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro w ⟨e, he, rfl⟩
        rcases List.mem_append.mp he with heB | heLast
        · exact Submodule.subset_span (Set.mem_insert_of_mem v ⟨e, heB, rfl⟩)
        · simp only [List.mem_singleton] at heLast
          subst heLast
          have hv_mem : α • v ∈ Submodule.span F (insert v {w | ∃ e ∈ B, e.2 = w}) :=
            Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_insert v _))
          have hdiff_mem : α • v - reduceBasisVec B v ∈
              Submodule.span F (insert v {w | ∃ e ∈ B, e.2 = w}) :=
            Submodule.span_mono (fun _ => Set.mem_insert_of_mem v) hdiff_span
          have hr_eq : reduceBasisVec B v = α • v - (α • v - reduceBasisVec B v) := by
            ext s; simp
          rw [hr_eq]
          exact Submodule.sub_mem _ hv_mem hdiff_mem
      · rw [Submodule.span_le]
        rintro w (rfl | ⟨e, heB, rfl⟩)
        · have hdiff_mem : α • w - reduceBasisVec B w ∈
              Submodule.span F {u | ∃ e ∈ B ++ [(c, reduceBasisVec B w)], e.2 = u} :=
            Submodule.span_mono (fun _ hu => by
              rcases hu with ⟨e, heB, rfl⟩
              exact ⟨e, List.mem_append_left _ heB, rfl⟩) hdiff_span
          have hr_mem : reduceBasisVec B w ∈
              Submodule.span F {u | ∃ e ∈ B ++ [(c, reduceBasisVec B w)], e.2 = u} :=
            Submodule.subset_span ⟨(c, reduceBasisVec B w),
              List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
          have hw_eq : w = α⁻¹ • ((α • w - reduceBasisVec B w) + reduceBasisVec B w) := by
            ext s
            simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
            rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
          have hsm := Submodule.smul_mem _ α⁻¹ (Submodule.add_mem _ hdiff_mem hr_mem)
          rw [← hw_eq] at hsm
          exact hsm
        · exact Submodule.subset_span ⟨e, List.mem_append_left _ heB, rfl⟩

/-- Insert a whole list of vectors into a pivot basis `B`. -/
def insertBasisList {T : Nat} {F : Type} [Ring F] [DecidableEq F]
    (B : List (BasisEntry T F)) (vs : List (Fin T → F)) : List (BasisEntry T F) :=
  vs.foldl insertBasisVec B

/-- `insertBasisList` preserves `BasisInvariant` and yields the exact span of `B ∪ vs`. -/
theorem insertBasisList_spec {T : Nat} {F : Type} [Field F] [DecidableEq F] :
    ∀ (vs : List (Fin T → F)) (B : List (BasisEntry T F)), BasisInvariant B →
      BasisInvariant (insertBasisList B vs) ∧
      Submodule.span F {w | ∃ e ∈ insertBasisList B vs, e.2 = w} =
        Submodule.span F ({w | w ∈ vs} ∪ {w | ∃ e ∈ B, e.2 = w}) := by
  intro vs
  induction vs with
  | nil =>
      intro B hB
      simp [insertBasisList, hB]
  | cons v vs ih =>
      intro B hB
      obtain ⟨hB1, hsp1⟩ := insertBasisVec_spec B hB v
      obtain ⟨hB2, hsp2⟩ := ih (insertBasisVec B v) hB1
      refine ⟨hB2, ?_⟩
      change Submodule.span F {w | ∃ e ∈ insertBasisList (insertBasisVec B v) vs, e.2 = w} = _
      rw [hsp2]
      have hjoin : Submodule.span F ({w | w ∈ vs} ∪
            {w | ∃ e ∈ insertBasisVec B v, e.2 = w}) =
          Submodule.span F ({w | w ∈ vs} ∪
            insert v {w | ∃ e ∈ B, e.2 = w}) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro w (hw | hw)
          · exact Submodule.subset_span (Or.inl hw)
          · have hmem : w ∈ Submodule.span F (insert v {w | ∃ e ∈ B, e.2 = w}) :=
              hsp1 ▸ Submodule.subset_span hw
            exact Submodule.span_mono (fun _ => Or.inr) hmem
        · rw [Submodule.span_le]
          rintro w (hw | hw)
          · exact Submodule.subset_span (Or.inl hw)
          · have hmem : w ∈ Submodule.span F {w | ∃ e ∈ insertBasisVec B v, e.2 = w} :=
              hsp1.symm ▸ Submodule.subset_span hw
            exact Submodule.span_mono (fun _ => Or.inr) hmem
      rw [hjoin]
      congr 1
      ext w
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]
      tauto

/-- Single coordinate step of prefix basis folding across exponents `e : Fin (d + 1)`. -/
def stepTensorBasis {F : Type} [Ring F] [DecidableEq F] {n d T : Nat}
    (gs : Fin T → UnivTensorGate F n d) (j : Fin n)
    (B : List (BasisEntry T F)) : List (BasisEntry T F) :=
  let candidates : List (Fin T → F) :=
    (List.finRange (d + 1)).flatMap fun e =>
      B.map fun p => fun s => (gs s).factors j e * p.2 s
  insertBasisList [] candidates

/-- Prefix basis folder over coordinates `0, ..., m - 1` (`m ≤ n`). -/
def foldTensorBasisPrefix {F : Type} [Ring F] [DecidableEq F] {n d T : Nat}
    (gs : Fin T → UnivTensorGate F n d) :
    (m : Nat) → m ≤ n → List (BasisEntry T F)
  | 0, _ => insertBasisVec [] (fun s => (gs s).coeff)
  | m + 1, hm =>
      let prev := foldTensorBasisPrefix gs m (Nat.le_of_succ_le hm)
      stepTensorBasis gs ⟨m, hm⟩ prev

/-- White-box polynomial-time decider for `List (UnivTensorGate F n d)`: folds a pivot basis
across the `n` coordinates (`O(n * d * T^3)` ring ops) and checks whether every final basis
vector has coordinate sum `∑ s, b s = 0` (computed via `List.foldl` for decidability). -/
def whiteBoxTensorPIT {F : Type} [Ring F] [DecidableEq F] {n d : Nat}
    (gs : List (UnivTensorGate F n d)) : Bool :=
  let B := foldTensorBasisPrefix (fun s : Fin gs.length => gs.get s) n (le_refl n)
  B.all fun p => decide ((List.finRange gs.length).foldl (fun acc s => acc + p.2 s) 0 = 0)

/-- Prefix vector `prefixVec gs m e s = coeff_s * ∏_{j < m} factors_{s, j}(e j)`. -/
private def prefixTensorVec {F : Type} [CommSemiring F] {n d T : Nat}
    (gs : Fin T → UnivTensorGate F n d) (m : Nat) (hm : m ≤ n)
    (e : Fin m → Fin (d + 1)) (s : Fin T) : F :=
  (gs s).coeff * ∏ j : Fin m, (gs s).factors ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ (e j)

/-- `foldTensorBasisPrefix` maintains `BasisInvariant`, length `≤ T`, and spans the exact set of
all prefix evaluation vectors `prefixTensorVec gs m hm e`. -/
private theorem foldTensorBasisPrefix_spec {F : Type} [Field F] [DecidableEq F] {n d T : Nat}
    (gs : Fin T → UnivTensorGate F n d) :
    ∀ (m : Nat) (hm : m ≤ n),
      let B := foldTensorBasisPrefix gs m hm
      BasisInvariant B ∧ B.length ≤ T ∧
      Submodule.span F {w | ∃ p ∈ B, p.2 = w} =
        Submodule.span F {w | ∃ e : Fin m → Fin (d + 1), prefixTensorVec gs m hm e = w} := by
  intro m
  induction m with
  | zero =>
      intro hm
      obtain ⟨hinv, hsp⟩ := insertBasisVec_spec ([] : List (BasisEntry T F)) trivial
        (fun s => (gs s).coeff)
      refine ⟨hinv, basisInvariant_length_le _ hinv, ?_⟩
      change Submodule.span F {w | ∃ e ∈ insertBasisVec [] (fun s => (gs s).coeff), e.2 = w} = _
      rw [hsp]
      congr 1
      ext w
      constructor
      · rintro (rfl | ⟨e, he, _⟩)
        · refine ⟨Fin.elim0, ?_⟩
          ext s
          simp [prefixTensorVec]
        · simp at he
      · rintro ⟨e, rfl⟩
        left
        ext s
        simp [prefixTensorVec]
  | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      obtain ⟨hinv_prev, _, hsp_prev⟩ := ih hm'
      let prev := foldTensorBasisPrefix gs m hm'
      let cand : List (Fin T → F) := (List.finRange (d + 1)).flatMap fun a =>
        prev.map fun p => fun s => (gs s).factors ⟨m, hm⟩ a * p.2 s
      obtain ⟨hinv_cur, hsp_cur⟩ := insertBasisList_spec cand ([] : List (BasisEntry T F)) trivial
      refine ⟨hinv_cur, basisInvariant_length_le _ hinv_cur, ?_⟩
      change Submodule.span F {w | ∃ p ∈ insertBasisList [] cand, p.2 = w} = _
      rw [hsp_cur]
      have hnil : {w : Fin T → F | ∃ e ∈ ([] : List (BasisEntry T F)), e.2 = w} = ∅ := by
        ext w; simp
      rw [hnil, Set.union_empty]
      apply le_antisymm
      · rw [Submodule.span_le]
        intro w hw
        rcases List.mem_flatMap.mp hw with ⟨a, _, hw2⟩
        rcases List.mem_map.mp hw2 with ⟨p, hp, rfl⟩
        let mulA : (Fin T → F) →ₗ[F] (Fin T → F) :=
          { toFun := fun v s => (gs s).factors ⟨m, hm⟩ a * v s
            map_add' := fun x y => by ext s; simp [mul_add]
            map_smul' := fun r x => by ext s; simp; ring }
        have hp_mem : p.2 ∈ Submodule.span F
            {u | ∃ e : Fin m → Fin (d + 1), prefixTensorVec gs m hm' e = u} :=
          hsp_prev ▸ Submodule.subset_span ⟨p, hp, rfl⟩
        have himg : mulA p.2 ∈ Submodule.map mulA (Submodule.span F
            {u | ∃ e : Fin m → Fin (d + 1), prefixTensorVec gs m hm' e = u}) :=
          Submodule.mem_map_of_mem hp_mem
        rw [Submodule.map_span] at himg
        refine Submodule.span_mono ?_ himg
        rintro u ⟨v, ⟨e, rfl⟩, rfl⟩
        refine ⟨Fin.snoc e a, ?_⟩
        ext s
        simp only [mulA, LinearMap.coe_mk, AddHom.coe_mk, prefixTensorVec, Fin.prod_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        ring
      · rw [Submodule.span_le]
        rintro w ⟨e, rfl⟩
        let e' : Fin m → Fin (d + 1) := fun j => e j.castSucc
        let a : Fin (d + 1) := e ⟨m, Nat.lt_succ_self m⟩
        let mulA : (Fin T → F) →ₗ[F] (Fin T → F) :=
          { toFun := fun v s => (gs s).factors ⟨m, hm⟩ a * v s
            map_add' := fun x y => by ext s; simp [mul_add]
            map_smul' := fun r x => by ext s; simp; ring }
        have hv_mem : prefixTensorVec gs m hm' e' ∈ Submodule.span F
            {w | ∃ p ∈ prev, p.2 = w} :=
          hsp_prev.symm ▸ Submodule.subset_span ⟨e', rfl⟩
        have himg : mulA (prefixTensorVec gs m hm' e') ∈ Submodule.map mulA
            (Submodule.span F {w | ∃ p ∈ prev, p.2 = w}) :=
          Submodule.mem_map_of_mem hv_mem
        rw [Submodule.map_span] at himg
        have hsub : mulA '' {w | ∃ p ∈ prev, p.2 = w} ⊆ {w | w ∈ cand} := by
          rintro u ⟨v, ⟨p, hp, rfl⟩, rfl⟩
          exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
            List.mem_map.mpr ⟨p, hp, rfl⟩⟩
        have hfinal : mulA (prefixTensorVec gs m hm' e') ∈ Submodule.span F {w | w ∈ cand} :=
          Submodule.span_mono hsub himg
        have heq : mulA (prefixTensorVec gs m hm' e') = prefixTensorVec gs (m + 1) hm e := by
          ext s
          simp only [mulA, LinearMap.coe_mk, AddHom.coe_mk, prefixTensorVec, Fin.prod_univ_castSucc]
          change (gs s).factors ⟨m, hm⟩ (e ⟨m, Nat.lt_succ_self m⟩) * ((gs s).coeff *
              ∏ x : Fin m, (gs s).factors ⟨x.val, Nat.lt_of_lt_of_le x.isLt hm'⟩ (e x.castSucc)) =
            (gs s).coeff * ((∏ x : Fin m,
              (gs s).factors ⟨x.val, Nat.lt_of_lt_of_le x.castSucc.isLt hm⟩ (e x.castSucc)) *
              (gs s).factors ⟨m, hm⟩ (e ⟨m, Nat.lt_succ_self m⟩))
          ring
        rwa [← heq]

/-- **White-Box Tensor-PIT Soundness & Completeness (`whiteBoxTensorPIT_iff`):**
For any field `F` with decidable equality and any `gs : List (UnivTensorGate F n d)`,
`whiteBoxTensorPIT gs = true` if and only if `univTensorListToMvPoly gs = 0`. -/
theorem whiteBoxTensorPIT_iff {F : Type} [Field F] [DecidableEq F] {n d : Nat}
    (gs : List (UnivTensorGate F n d)) :
    whiteBoxTensorPIT gs = true ↔ univTensorListToMvPoly gs = 0 := by
  let gfn : Fin gs.length → UnivTensorGate F n d := fun s => gs.get s
  let B := foldTensorBasisPrefix gfn n (le_refl n)
  obtain ⟨_, _, hsp⟩ := foldTensorBasisPrefix_spec gfn n (le_refl n)
  let sumLin : (Fin gs.length → F) →ₗ[F] F :=
    { toFun := fun v => ∑ s : Fin gs.length, v s
      map_add' := fun x y => Finset.sum_add_distrib
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  have hker_iff : (∀ p ∈ B, sumLin p.2 = 0) ↔
      (∀ e : Fin n → Fin (d + 1), sumLin (prefixTensorVec gfn n (le_refl n) e) = 0) := by
    have h1 : (∀ p ∈ B, sumLin p.2 = 0) ↔
        (∀ w ∈ Submodule.span F {w | ∃ p ∈ B, p.2 = w}, sumLin w = 0) := by
      constructor
      · intro hp w hw
        refine Submodule.span_induction ?_ (map_zero sumLin)
          (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hw
        rintro w ⟨p, hpB, rfl⟩
        exact hp p hpB
      · intro hspan p hpB
        exact hspan p.2 (Submodule.subset_span ⟨p, hpB, rfl⟩)
    have h2 : (∀ e : Fin n → Fin (d + 1), sumLin (prefixTensorVec gfn n (le_refl n) e) = 0) ↔
        (∀ w ∈ Submodule.span F
          {w | ∃ e : Fin n → Fin (d + 1), prefixTensorVec gfn n (le_refl n) e = w},
          sumLin w = 0) := by
      constructor
      · intro he w hw
        refine Submodule.span_induction ?_ (map_zero sumLin)
          (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hw
        rintro w ⟨e, rfl⟩
        exact he e
      · intro hspan e
        exact hspan _ (Submodule.subset_span ⟨e, rfl⟩)
    rw [h1, h2, hsp]
  have hcoeff_all : (univTensorListToMvPoly gs = 0) ↔
      (∀ e : Fin n → Fin (d + 1), sumLin (prefixTensorVec gfn n (le_refl n) e) = 0) := by
    have hprod_coeff : ∀ (μ : Fin n →₀ Nat),
        (univTensorListToMvPoly gs).coeff μ =
          ∑ s : Fin gs.length, (gfn s).coeff *
            ∏ j : Fin n, (if h : μ j < d + 1 then (gfn s).factors j ⟨μ j, h⟩ else 0) := by
      intro μ
      unfold univTensorListToMvPoly
      rw [SumOfUnivProds.mvPoly_coeff_list_sum, List.map_map]
      have hlist : (List.map ((fun p : MvPolynomial (Fin n) F => p.coeff μ) ∘
          fun g : UnivTensorGate F n d => g.toUnivProdGate.toMvPoly) gs) =
          List.ofFn (fun s : Fin gs.length => (gfn s).coeff *
            ∏ j : Fin n, (if h : μ j < d + 1 then (gfn s).factors j ⟨μ j, h⟩ else 0)) := by
        refine List.ext_getElem ?_ ?_
        · simp
        · intro i hi1 hi2
          have hi : i < gs.length := by simpa using hi1
          simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, gfn,
            List.get_eq_getElem]
          rw [(gs[i]'hi).toUnivProdGate.coeff_toMvPoly μ]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [UnivTensorGate.toUnivProdGate]
          rw [Polynomial.finsetSum_coeff]
          by_cases hlt : μ j < d + 1
          · rw [dite_eq_left hlt, Finset.sum_eq_single ⟨μ j, hlt⟩]
            · simp
            · intro e _ hne
              have hneq : μ j ≠ e.val := fun heq => hne (Fin.ext heq.symm)
              rw [Polynomial.coeff_C_mul_X_pow]
              simp [hneq]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [dite_eq_right hlt]
            refine Finset.sum_eq_zero fun e _ => ?_
            have hneq : μ j ≠ e.val := by omega
            rw [Polynomial.coeff_C_mul_X_pow]
            simp [hneq]
      rw [hlist, List.sum_ofFn]
    constructor
    · intro h0 e
      let μ : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm fun j => (e j).val
      have hc := hprod_coeff μ
      rw [h0] at hc
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      have hμ_lt : ∀ j : Fin n, μ j < d + 1 := fun j => by
        simp [μ, (e j).isLt]
      have hsum_eq : sumLin (prefixTensorVec gfn n (le_refl n) e) =
          ∑ s : Fin gs.length, (gfn s).coeff *
            ∏ j : Fin n, (if h : μ j < d + 1 then (gfn s).factors j ⟨μ j, h⟩ else 0) := by
        dsimp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, prefixTensorVec]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [dite_eq_left (hμ_lt j)]
        exact congrArg ((gfn s).factors j) (Fin.ext (by simp [μ]))
      rw [hsum_eq, ← hc]
    · intro hall
      ext μ
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [hprod_coeff μ]
      by_cases hlt : ∀ j : Fin n, μ j < d + 1
      · let e : Fin n → Fin (d + 1) := fun j => ⟨μ j, hlt j⟩
        have he := hall e
        have hsum_eq : sumLin (prefixTensorVec gfn n (le_refl n) e) =
            ∑ s : Fin gs.length, (gfn s).coeff *
              ∏ j : Fin n, (if h : μ j < d + 1 then (gfn s).factors j ⟨μ j, h⟩ else 0) := by
          dsimp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, prefixTensorVec]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [dite_eq_left (hlt j)]
        rwa [← hsum_eq]
      · push Not at hlt
        obtain ⟨j₀, hj₀⟩ := hlt
        refine Finset.sum_eq_zero fun s _ => ?_
        have hnot : ¬ (μ j₀ < d + 1) := by omega
        have hzero_prod : (∏ j : Fin n,
            (if h : μ j < d + 1 then (gfn s).factors j ⟨μ j, h⟩ else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hnot])
        rw [hzero_prod, mul_zero]
  have hfold_sum : ∀ (v : Fin gs.length → F),
      (List.finRange gs.length).foldl (fun acc s => acc + v s) 0 = sumLin v := by
    intro v
    have hgen : ∀ (l : List (Fin gs.length)) (init : F),
        l.foldl (fun acc s => acc + v s) init = init + (l.map v).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a as ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hgen, zero_add, Fin.sum_univ_def]
  unfold whiteBoxTensorPIT
  simp_rw [hfold_sum]
  change B.all (fun p => decide (sumLin p.2 = 0)) = true ↔ _
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]
  exact hker_iff.trans hcoeff_all.symm

/-- **Saxena Diagonal Circuit Polynomial-Time White-Box `PIT` (`saxena_pureDiag_whitebox_pit`):**
Composes `saxena_pureDiag_duality` with `whiteBoxTensorPIT` to obtain a deterministic
`O(n * d * T^3)` (`T ≤ k * ((n + 1) * d + 1)`) white-box identity test for every `PureDiagCircuit ℚ n`
of `k` terms and max exponent `d`, returning `true` iff `C.toMvPoly = 0`. -/
theorem saxena_pureDiag_whitebox_pit {n : Nat} (C : PureDiagCircuit ℚ n) :
    let S := C.toSumOfUnivProds
    let gs := S.gates.map (UnivProdGate.toTensorGate n C.maxExp)
    gs.length ≤ C.terms.length * ((n + 1) * C.maxExp + 1) ∧
    (whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0) := by
  intro S gs
  obtain ⟨hlen, hdeg, heq⟩ := saxena_pureDiag_duality C
  refine ⟨by simpa [gs] using hlen, ?_⟩
  rw [whiteBoxTensorPIT_iff gs, sumOfUnivProds_toTensorList_eq S hdeg, heq]

/-- **Polynomial-Time White-Box `PIT` for Bounded-Product-Fanin `DiagCircuit` (`ΣΠ^eΣ`):**
Any `DiagCircuit ℚ n` whose `SumOfUnivProds` expansion has univariate factor degree `≤ D`
is decided in `O(n * D * |gs|^3)` field operations by `whiteBoxTensorPIT`. -/
theorem saxena_diagCircuit_whitebox_pit {n D : Nat} (C : DiagCircuit ℚ n)
    (hdeg : ∀ g ∈ C.toSumOfUnivProds.gates, ∀ j : Fin n, (g.factors j).natDegree ≤ D) :
    let gs := C.toSumOfUnivProds.gates.map (UnivProdGate.toTensorGate n D)
    whiteBoxTensorPIT gs = true ↔ C.toMvPoly = 0 := by
  intro gs
  rw [whiteBoxTensorPIT_iff gs, sumOfUnivProds_toTensorList_eq C.toSumOfUnivProds hdeg,
    C.toSumOfUnivProds_toMvPoly]

/-! ## Section 4: Multilinear Depth-4 (`SV '11/'17`), Read-Once, & Non-Commutative Separations -/

/-- A multilinear depth-4 product gate `coeff * ∏_{B ∈ factors} B` where distinct bottom sums
operate on pairwise disjoint variable supports. -/
structure Depth4MultilinearGate (F : Type) [CommRing F] (n : Nat) where
  -- Scalar coefficient.
  coeff : F
  -- List of bottom `ΣΠ` subformulas.
  factors : List (Depth4BotSum F n)
  -- Each bottom subformula computes a multilinear polynomial.
  factors_multilinear : ∀ B ∈ factors, IsMultilinear B.toMvPoly
  -- Distinct factors in the product are syntactically variable-disjoint.
  pairwise_disjoint : factors.Pairwise fun A B => Disjoint A.toMvPoly.vars B.toMvPoly.vars

namespace Depth4MultilinearGate

/-- Formal polynomial computed by a `Depth4MultilinearGate`. -/
noncomputable def toMvPoly {F : Type} [CommRing F] {n : Nat}
    (G : Depth4MultilinearGate F n) : MvPolynomial (Fin n) F :=
  MvPolynomial.C G.coeff * (G.factors.map Depth4BotSum.toMvPoly).prod

private theorem disjoint_foldr_union {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ ls : List (Finset α), (∀ X ∈ ls, Disjoint S X) →
      Disjoint S (ls.foldr (· ∪ ·) ∅) := by
  intro ls
  induction ls with
  | nil => intro _; simp
  | cons x xs ih =>
      intro hls
      simp only [List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨hls x List.mem_cons_self, ih fun y hy => hls y (List.mem_cons_of_mem _ hy)⟩

/-- Helper: product of variable-disjoint multilinear polynomials is multilinear and its `vars`
subset is contained in the union of the factor `vars`. -/
private theorem prod_disjoint_isMultilinear {F : Type} [CommRing F] {n : Nat} :
    ∀ fs : List (Depth4BotSum F n),
      (∀ B ∈ fs, IsMultilinear B.toMvPoly) →
      (fs.Pairwise fun A B => Disjoint A.toMvPoly.vars B.toMvPoly.vars) →
      IsMultilinear (fs.map Depth4BotSum.toMvPoly).prod ∧
      (fs.map Depth4BotSum.toMvPoly).prod.vars ⊆
        (fs.map fun B => B.toMvPoly.vars).foldr (· ∪ ·) ∅ := by
  intro fs
  induction fs with
  | nil =>
      intro _ _
      simp only [List.map_nil, List.prod_nil, MvPolynomial.vars_one, Finset.empty_subset,
        and_true]
      simpa using isMultilinear_C (F := F) (α := Fin n) 1
  | cons B bs ih =>
      intro hml hpw
      rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw_bs⟩
      obtain ⟨hml_bs, hvars_bs⟩ := ih (fun x hx => hml x (List.mem_cons_of_mem _ hx)) hpw_bs
      have hdisj_all : Disjoint B.toMvPoly.vars (bs.map Depth4BotSum.toMvPoly).prod.vars := by
        refine Disjoint.mono_right hvars_bs ?_
        apply disjoint_foldr_union
        intro X hX
        rcases List.mem_map.mp hX with ⟨x, hx, rfl⟩
        exact hdisj x hx
      refine ⟨isMultilinear_mul_disjoint (hml B List.mem_cons_self) hml_bs hdisj_all, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.foldr_cons]
      exact (MvPolynomial.vars_mul _ _).trans
        (Finset.union_subset_union Finset.Subset.rfl hvars_bs)

/-- Every `Depth4MultilinearGate` computes an `IsMultilinear` polynomial. -/
theorem isMultilinear {F : Type} [CommRing F] {n : Nat}
    (G : Depth4MultilinearGate F n) : IsMultilinear G.toMvPoly := by
  unfold toMvPoly
  obtain ⟨hml, _⟩ := prod_disjoint_isMultilinear G.factors G.factors_multilinear G.pairwise_disjoint
  exact isMultilinear_mul_disjoint (isMultilinear_C G.coeff) hml (by simp)

end Depth4MultilinearGate

/-- Depth-4 multilinear circuit `Σ^{[k]}ΠΣΠ` (`SV '11/'17`): sum of `Depth4MultilinearGate`s. -/
structure Depth4MultilinearCircuit (F : Type) [CommRing F] (n : Nat) where
  -- Top-level sum of multilinear product gates.
  gates : List (Depth4MultilinearGate F n)

namespace Depth4MultilinearCircuit

/-- Formal polynomial computed by a `Depth4MultilinearCircuit`. -/
noncomputable def toMvPoly {F : Type} [CommRing F] {n : Nat}
    (C : Depth4MultilinearCircuit F n) : MvPolynomial (Fin n) F :=
  (C.gates.map Depth4MultilinearGate.toMvPoly).sum

/-- Every `Depth4MultilinearCircuit` computes a multilinear polynomial. -/
theorem isMultilinear {F : Type} [CommRing F] {n : Nat}
    (C : Depth4MultilinearCircuit F n) : IsMultilinear C.toMvPoly := by
  unfold toMvPoly
  rcases C with ⟨gs⟩
  induction gs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      simpa using isMultilinear_C (F := F) (α := Fin n) 0
  | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact isMultilinear_add g.isMultilinear ih

end Depth4MultilinearCircuit

/-- **SV '11/'17 Product-Gate Factor Dichotomy & `SV15` Bridge (`sv11_multilinear_gate_pit_and_rof_bridge`):**
1. Over any field `F`, a single `Depth4MultilinearGate` vanishes identically iff its scalar
   coefficient vanishes or one of its variable-disjoint `ΣΠ` factors vanishes identically.
2. For any `k ≥ 1` read-once formulas `Φ : Fin k → ROF F (Fin n)` with `n^2 < |S|`,
   `SV15ReadOncePITTheorem.sv15_sum_of_k_rofs_blackbox_pit` provides a deterministic black-box
   hitting set of cardinality `≤ |S|^(2 * (3 * k - 2))`. -/
theorem sv11_multilinear_gate_pit_and_rof_bridge {F : Type} [Field F] [DecidableEq F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (∀ G : Depth4MultilinearGate F n,
      G.toMvPoly = 0 ↔ G.coeff = 0 ∨ ∃ B ∈ G.factors, B.toMvPoly = 0) ∧
    ((svHittingSet (3 * k - 2) α S).card ≤ S.card ^ (2 * (3 * k - 2)) ∧
      ∀ Φ : Fin k → ROF F (Fin n),
        (∑ m : Fin k, (Φ m).toMvPoly) = 0 ↔
          ∀ x ∈ svHittingSet (3 * k - 2) α S, (∑ m : Fin k, (Φ m).eval x) = 0) := by
  refine ⟨fun G => ?_, sv15_sum_of_k_rofs_blackbox_pit hk α S hS⟩
  unfold Depth4MultilinearGate.toMvPoly
  rw [mul_eq_zero, MvPolynomial.C_eq_zero, List.prod_eq_zero_iff]
  simp only [List.mem_map]

/-- **Diagonal vs. Read-Once Structural Separation (`diag_separates_from_readOnce`):**
Over any field `F` with `(2 : F) ≠ 0`, the single-gate diagonal circuit `(X 0 + X 1)^2` has
`PureDiagCircuit` top fan-in `1` and max exponent `2`, yet is NOT multilinear and therefore
cannot be computed by ANY read-once arithmetic formula `Φ : ROF F (Fin 2)`. -/
theorem diag_separates_from_readOnce (F : Type) [Field F] (hchar2 : (2 : F) ≠ 0) :
    let C : PureDiagCircuit F 2 := ⟨[⟨1, ⟨0, ![1, 1]⟩, 2⟩]⟩
    C.terms.length = 1 ∧
    C.maxExp = 2 ∧
    C.toMvPoly = (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ 2 ∧
    ¬ IsMultilinear C.toMvPoly ∧
    ∀ Φ : ROF F (Fin 2), Φ.toMvPoly ≠ C.toMvPoly := by
  intro C
  have hpoly : C.toMvPoly = (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ 2 := by
    simp [C, PureDiagCircuit.toMvPoly, PureDiagTerm.toMvPoly, LinearForm.toMvPoly,
      Fin.sum_univ_two]
  have hnot_ml : ¬ IsMultilinear C.toMvPoly := by
    intro hml
    let μ : Fin 2 →₀ Nat := Finsupp.single 0 2
    have hcoeff : C.toMvPoly.coeff μ = 1 := by
      rw [hpoly, sq, add_mul, mul_add, mul_add, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply, Pi.add_apply]
      have hc00 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0 : MvPolynomial (Fin 2) F).coeff
          μ = 1 := by
        have hsq : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 0 =
            MvPolynomial.monomial μ (1 : F) := by
          rw [← sq, MvPolynomial.X_pow_eq_monomial]
        rw [hsq, MvPolynomial.coeff_monomial]
        simp
      have hc01 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) F).coeff
          μ = 0 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ μ := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
          simp [μ] at this
        simp only [hne, ↓reduceIte]
      have hc10 : (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X 0 : MvPolynomial (Fin 2) F).coeff
          μ = 0 := by
        rw [mul_comm]; exact hc01
      have hc11 : (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) F).coeff
          μ = 0 := by
        rw [← sq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) 2 ≠ μ := by
          intro h
          have := congrArg (fun f : Fin 2 →₀ Nat => f 1) h
          simp [μ] at this
        simp only [hne, ↓reduceIte]
      rw [hc00, hc01, hc10, hc11, add_zero, add_zero, add_zero]
    have hmem : μ ∈ C.toMvPoly.support := MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := hml μ hmem 0
    simp [μ] at hle
  have _ := hchar2
  refine ⟨rfl, ?_, hpoly, hnot_ml, fun Φ hEq => hnot_ml (hEq ▸ isMultilinear_evalROF Φ)⟩
  · simp [C, PureDiagCircuit.maxExp]

/-- Canonical commutative abelianization homomorphism `FreeAlgebra F (Fin n) →ₐ[F] MvPolynomial (Fin n) F`. -/
noncomputable def ncToMvPoly (F : Type) [CommRing F] (n : Nat) :
    FreeAlgebra F (Fin n) →ₐ[F] MvPolynomial (Fin n) F :=
  FreeAlgebra.lift F MvPolynomial.X

/-- Non-commutative commutator element `X₀ * X₁ - X₁ * X₀` in `FreeAlgebra F (Fin 2)`. -/
noncomputable def ncCommutator (F : Type) [CommRing F] : FreeAlgebra F (Fin 2) :=
  FreeAlgebra.ι F (0 : Fin 2) * FreeAlgebra.ι F (1 : Fin 2) -
    FreeAlgebra.ι F (1 : Fin 2) * FreeAlgebra.ι F (0 : Fin 2)

/-- **Non-Commutative vs. Commutative `PIT` Structural Separation
(`nc_commutator_separates_from_commutative`):**
Over ANY nontrivial commutative ring `F`, `ncCommutator F` vanishes identically under
commutative projection `ncToMvPoly F 2` (so every commutative polynomial identity tester accepts
it as zero), YET `ncCommutator F ≠ 0` in `FreeAlgebra F (Fin 2)` as witnessed by evaluating on
`2 × 2` elementary matrices `E₀₁, E₁₀`. -/
theorem nc_commutator_separates_from_commutative (F : Type) [CommRing F] [Nontrivial F] :
    ncToMvPoly F 2 (ncCommutator F) = 0 ∧
    ncCommutator F ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp [ncToMvPoly, ncCommutator, mul_comm]
  · intro h0
    let e01 : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
    let e10 : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 0]
    let evalMat : FreeAlgebra F (Fin 2) →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
      FreeAlgebra.lift F (fun i => if i = 0 then e01 else e10)
    have hev := congrArg (fun x => (evalMat x) 0 0) h0
    simp only [evalMat, ncCommutator, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
      map_zero, Matrix.sub_apply, Matrix.zero_apply] at hev
    have hmul1 : (e01 * e10) 0 0 = (1 : F) := by
      simp [e01, e10, Matrix.mul_apply, Fin.sum_univ_two]
    have hmul2 : (e10 * e01) 0 0 = (0 : F) := by
      simp [e01, e10, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hev
    rw [hmul1, hmul2, sub_zero] at hev
    exact one_ne_zero hev

/-! ## Section 5: Computable Choice-Free `decide` Sharpness Witnesses -/

/-- Explicit integer-scaled Saxena nodes `α_i = i + 1` for `(M = 2, a = 2, N = 5)`. -/
def saxenaWitnessNodesInt : Fin 5 → ℤ := fun i => (i.val + 1 : ℤ)

/-- Explicit `12 * β_i` integer Saxena weights at nodes `[1, 2, 3, 4, 5]`. -/
def saxenaWitnessWeights12 : Fin 5 → ℤ := ![71, -236, 294, -164, 35]

/-- Explicit integer-scaled truncated exponential factor `2 * E_2(α u) = 2 + 2 α u + α^2 u^2`. -/
def saxenaWitnessTwoExp2 (u α : ℤ) : ℤ :=
  2 + 2 * α * u + α ^ 2 * u ^ 2

/-- **Choice-Free `decide` Witness 1 (`saxena_duality_m2_a2_witness_decide`):**
Directly verifies Saxena's `(M = 2, a = 2)` power-sum duality formula (denominator-cleared by `48`,
since `12 * 2 * 2 = 48`) across a finite integer test grid via `decide` (`[propext, Quot.sound]`,
zero `Classical.choice`). -/
theorem saxena_duality_m2_a2_witness_decide :
    (∀ u ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ v ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      48 * (u + v) ^ 2 =
        (List.finRange 5).foldl (fun acc i =>
          acc + saxenaWitnessWeights12 i *
            (saxenaWitnessTwoExp2 u (saxenaWitnessNodesInt i) *
              saxenaWitnessTwoExp2 v (saxenaWitnessNodesInt i))) 0) ∧
    ((List.finRange 5).foldl (fun acc i => acc + saxenaWitnessWeights12 i) 0 = 0) := by
  decide

/-- **Choice-Free `decide` Witness 2 (`whiteBoxTensorPIT_m2_witness_decide`):**
Executes our computable `whiteBoxTensorPIT` algorithm over `ZMod 7` on both a nonzero separable
tensor sum `(1 + X_0) * (1 + X_1)` and an identically vanishing cancellation
`(X_0 + 1) * X_1 - X_0 * X_1 - X_1` (`decide`, zero `Classical.choice`). -/
theorem whiteBoxTensorPIT_m2_witness_decide :
    let zeroGates : List (UnivTensorGate (ZMod 7) 2 1) :=
      [ ⟨1, ![ ![1, 1], ![0, 1] ]⟩,
        ⟨-1, ![ ![0, 1], ![0, 1] ]⟩,
        ⟨-1, ![ ![1, 0], ![0, 1] ]⟩ ]
    let nzGates : List (UnivTensorGate (ZMod 7) 2 1) :=
      [ ⟨1, ![ ![1, 1], ![1, 1] ]⟩ ]
    whiteBoxTensorPIT zeroGates = true ∧
    whiteBoxTensorPIT nzGates = false := by
  decide

/-- Computable `2 × 2` integer matrix multiplication entry `(A * B)_{i, j}`. -/
def mat2MulInt (A B : Fin 2 → Fin 2 → ℤ) (i j : Fin 2) : ℤ :=
  A i 0 * B 0 j + A i 1 * B 1 j

/-- **Choice-Free `decide` Witness 3 (`nc_commutator_matrix_witness_decide`):**
Directly verifies over `ℤ` that `[E₀₁, E₁₀]` has diagonal entries `(1, -1)` (so `[E₀₁, E₁₀] ≠ 0`)
while commutative evaluation `x * y - y * x = 0` vanishes across `[-2, ..., 2]^2` (`decide`, zero
`Classical.choice`). -/
theorem nc_commutator_matrix_witness_decide :
    let e01 : Fin 2 → Fin 2 → ℤ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    let e10 : Fin 2 → Fin 2 → ℤ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
    (mat2MulInt e01 e10 0 0 - mat2MulInt e10 e01 0 0 = 1 ∧
     mat2MulInt e01 e10 1 1 - mat2MulInt e10 e01 1 1 = -1) ∧
    (∀ x y : Fin 5, ((x.val : ℤ) - 2) * ((y.val : ℤ) - 2) -
      ((y.val : ℤ) - 2) * ((x.val : ℤ) - 2) = 0) := by
  decide

end PNP.SaxenaDiagonalDualityPITCore
