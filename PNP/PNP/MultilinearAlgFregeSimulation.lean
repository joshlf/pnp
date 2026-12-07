/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SyntacticMultilinearCalculusCore
import PNP.AlgebraicEquationalFregeCore

/-!
# Polynomial Simulation of the Syntactic Multilinear Calculus inside Algebraic Equational Frege

This module compiles syntactic multilinear calculus (`fMC_F`) refutations into algebraic
equational Frege (`AlgFrege_F`) refutations, locating `fMC_F` inside the algebraic proof hierarchy
`fMC_F ≤_p AlgFrege_F ≤_p IPS_F`.

1. **Formula Translation (`Section 1`):** `rawToAlg` / `toAlg` translate syntactic multilinear
   formulas into `AlgFormula`s, writing each scalar multiple `c • a` as `const c * a`, with at most a
   factor-`2` size blow-up.
2. **Honest Equational Certificates (`Section 2`):** `eqHonest` charges every node of a
   `SynMLEqProof` for both endpoint formulas, and `eqToAF` compiles every `SynMLEqProof F a b` into an
   `AlgFrege_F` derivation of `toAlg a = toAlg b` of size `O(eqHonest)`.
3. **Multilinearized Variable Products (`Section 3`):** `mulVarAF` derives
   `X_v * toAlg (a|_{X_v = 1}) = X_v * toAlg a` from the Boolean axiom `X_v * X_v = X_v` in quadratic
   size.
4. **Clause Axioms (`Section 4`):** `clauseAxAF` derives `toAlg (clauseMLForm F c) = 0` from the
   falsity-encoded `AlgFrege_F` clause axiom in cubic size, merging duplicated literals through the
   Boolean idempotence `ℓ * ℓ = ℓ`.
5. **Simulation (`Section 5`):** `fmcHonestCNFSystem` measures `fMC_F` refutations with honest
   equational certificates, and `algFrege_p_simulates_fmcHonest` shows
   `fMC_F ≤_p AlgFrege_F` for this measure; combined with the `AlgFrege_F ≤_p IPS_F` simulation this
   yields `fMC_F ≤_p AlgFrege_F ≤_p IPS_F`.

The default `fmcCNFSystem` size counts `SynMLEqProof` nodes without charging for the formulas they
mention, so every honest refutation is also an ordinary refutation of no larger size
(`fmc_p_simulates_fmcHonest`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MultilinearAlgFregeSimulation

open PNP.MultilinearFormulaAndLogProdCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize length_lt_cnfSize)
open PNP.SyntacticMultilinearCalculusCore
open PNP.AlgebraicEquationalFrege

/-! ## Section 1: Formula Translation (`rawToAlg`, `toAlg`) -/

/-- Translation of a raw multilinear formula into an `AlgFormula`, writing `c • a` as `const c * a`. -/
def rawToAlg {F : Type} {n : Nat} : RawMLFormula F n → AlgFormula F n
  | .const c => .const c
  | .var i => .var i
  | .smul c a => .mul (.const c) (rawToAlg a)
  | .add a b => .add (rawToAlg a) (rawToAlg b)
  | .mul a b => .mul (rawToAlg a) (rawToAlg b)

/-- `rawToAlg` at most doubles the syntactic size. -/
theorem rawToAlg_size_le {F : Type} {n : Nat} :
    ∀ a : RawMLFormula F n, (rawToAlg a).size ≤ 2 * a.size
  | .const _ => by simp [rawToAlg, AlgFormula.size, RawMLFormula.size]
  | .var _ => by simp [rawToAlg, AlgFormula.size, RawMLFormula.size]
  | .smul _ a => by
      have h := rawToAlg_size_le a
      simp only [rawToAlg, AlgFormula.size, RawMLFormula.size]; omega
  | .add a b => by
      have ha := rawToAlg_size_le a
      have hb := rawToAlg_size_le b
      simp only [rawToAlg, AlgFormula.size, RawMLFormula.size]; omega
  | .mul a b => by
      have ha := rawToAlg_size_le a
      have hb := rawToAlg_size_le b
      simp only [rawToAlg, AlgFormula.size, RawMLFormula.size]; omega

/-- Substituting a constant for a variable preserves the size of the `rawToAlg` translation. -/
theorem rawToAlg_substConst_size {F : Type} {n : Nat} (v : Fin n) (c : F) :
    ∀ a : RawMLFormula F n, (rawToAlg (a.substConst v c)).size = (rawToAlg a).size
  | .const _ => rfl
  | .var j => by
      by_cases h : j = v <;> simp [RawMLFormula.substConst, h, rawToAlg, AlgFormula.size]
  | .smul _ a => by
      simp only [RawMLFormula.substConst, rawToAlg, AlgFormula.size, rawToAlg_substConst_size v c a]
  | .add a b => by
      simp only [RawMLFormula.substConst, rawToAlg, AlgFormula.size, rawToAlg_substConst_size v c a,
        rawToAlg_substConst_size v c b]
  | .mul a b => by
      simp only [RawMLFormula.substConst, rawToAlg, AlgFormula.size, rawToAlg_substConst_size v c a,
        rawToAlg_substConst_size v c b]

/-- Translation of a syntactic multilinear formula into an `AlgFormula`. -/
def toAlg {F : Type} {n : Nat} (f : SynMultilinearForm F n) : AlgFormula F n :=
  rawToAlg f.form.raw

/-- `toAlg` at most doubles the syntactic size. -/
theorem toAlg_size_le {F : Type} {n : Nat} (f : SynMultilinearForm F n) :
    (toAlg f).size ≤ 2 * f.size :=
  rawToAlg_size_le f.form.raw

/-- `toAlg` of a constant. -/
@[simp] theorem toAlg_const {F : Type} {n : Nat} (c : F) :
    toAlg (SynMultilinearForm.const c : SynMultilinearForm F n) = .const c := rfl

/-- `toAlg` of `zero`. -/
@[simp] theorem toAlg_zero {F : Type} [Zero F] {n : Nat} :
    toAlg (SynMultilinearForm.zero : SynMultilinearForm F n) = .const 0 := rfl

/-- `toAlg` of `one`. -/
@[simp] theorem toAlg_one {F : Type} [One F] {n : Nat} :
    toAlg (SynMultilinearForm.one : SynMultilinearForm F n) = .const 1 := rfl

/-- `toAlg` of a variable. -/
@[simp] theorem toAlg_var {F : Type} {n : Nat} (i : Fin n) :
    toAlg (SynMultilinearForm.var i : SynMultilinearForm F n) = .var i := rfl

/-- `toAlg` of a scalar multiple. -/
@[simp] theorem toAlg_smul {F : Type} {n : Nat} (c : F) (a : SynMultilinearForm F n) :
    toAlg (SynMultilinearForm.smul c a) = (AlgFormula.const c).mul (toAlg a) := rfl

/-- `toAlg` of a sum. -/
@[simp] theorem toAlg_add {F : Type} {n : Nat} (a b : SynMultilinearForm F n) :
    toAlg (SynMultilinearForm.add a b) = (toAlg a).add (toAlg b) := rfl

/-- `toAlg` of a variable-disjoint product. -/
@[simp] theorem toAlg_disjMul {F : Type} {n : Nat} (a b : SynMultilinearForm F n)
    (h : Disjoint a.vars b.vars) :
    toAlg (SynMultilinearForm.disjMul a b h) = (toAlg a).mul (toAlg b) := rfl

/-! ## Section 2: Honest Equational Certificates (`eqHonest`, `eqToAF`) -/

/-- Endpoint charge `a.size + b.size + 1` of a `SynMLEqProof F a b` node. -/
def eqEnds {F : Type} [CommRing F] {n : Nat} {a b : SynMultilinearForm F n}
    (_ : SynMLEqProof F a b) : Nat :=
  a.size + b.size + 1

/-- Honest size of a `SynMLEqProof`: every node pays for both endpoint formulas. -/
def eqHonest {F : Type} [CommRing F] {n : Nat} :
    {a b : SynMultilinearForm F n} → SynMLEqProof F a b → Nat
  | _, _, p@(.symm q) => eqEnds p + eqHonest q
  | _, _, p@(.trans q r) => eqEnds p + eqHonest q + eqHonest r
  | _, _, p@(.congrSmul _ q) => eqEnds p + eqHonest q
  | _, _, p@(.congrAdd q r) => eqEnds p + eqHonest q + eqHonest r
  | _, _, p@(.congrDisjMul _ _ q r) => eqEnds p + eqHonest q + eqHonest r
  | _, _, p@(.refl _) => eqEnds p
  | _, _, p@(.addComm _ _) => eqEnds p
  | _, _, p@(.addAssoc _ _ _) => eqEnds p
  | _, _, p@(.zeroAdd _) => eqEnds p
  | _, _, p@(.addNeg _) => eqEnds p
  | _, _, p@(.constAdd _ _) => eqEnds p
  | _, _, p@(.constSmul _ _) => eqEnds p
  | _, _, p@(.smulSmul _ _ _) => eqEnds p
  | _, _, p@(.oneSmul _) => eqEnds p
  | _, _, p@(.zeroSmul _) => eqEnds p
  | _, _, p@(.addSmul _ _ _) => eqEnds p
  | _, _, p@(.smulAdd _ _ _) => eqEnds p
  | _, _, p@(.constMulEqSmul _ _) => eqEnds p
  | _, _, p@(.mulComm _ _ _) => eqEnds p
  | _, _, p@(.mulAssoc _ _ _ _ _ _ _) => eqEnds p
  | _, _, p@(.smulMulLeft _ _ _ _) => eqEnds p
  | _, _, p@(.leftDistrib _ _ _ _ _ _) => eqEnds p

/-- The honest size dominates the endpoint charge. -/
theorem eqEnds_le_eqHonest {F : Type} [CommRing F] {n : Nat} :
    ∀ {a b : SynMultilinearForm F n} (p : SynMLEqProof F a b), eqEnds p ≤ eqHonest p
  | _, _, .refl _ => le_refl _
  | _, _, .symm _ => Nat.le_add_right _ _
  | _, _, .trans _ _ => by simp only [eqHonest]; omega
  | _, _, .congrSmul _ _ => Nat.le_add_right _ _
  | _, _, .congrAdd _ _ => by simp only [eqHonest]; omega
  | _, _, .congrDisjMul _ _ _ _ => by simp only [eqHonest]; omega
  | _, _, .addComm _ _ => le_refl _
  | _, _, .addAssoc _ _ _ => le_refl _
  | _, _, .zeroAdd _ => le_refl _
  | _, _, .addNeg _ => le_refl _
  | _, _, .constAdd _ _ => le_refl _
  | _, _, .constSmul _ _ => le_refl _
  | _, _, .smulSmul _ _ _ => le_refl _
  | _, _, .oneSmul _ => le_refl _
  | _, _, .zeroSmul _ => le_refl _
  | _, _, .addSmul _ _ _ => le_refl _
  | _, _, .smulAdd _ _ _ => le_refl _
  | _, _, .constMulEqSmul _ _ => le_refl _
  | _, _, .mulComm _ _ _ => le_refl _
  | _, _, .mulAssoc _ _ _ _ _ _ _ => le_refl _
  | _, _, .smulMulLeft _ _ _ _ => le_refl _
  | _, _, .leftDistrib _ _ _ _ _ _ => le_refl _

/-- Every node of a `SynMLEqProof` is charged at least once by `eqHonest`. -/
theorem size_le_eqHonest {F : Type} [CommRing F] {n : Nat} :
    ∀ {a b : SynMultilinearForm F n} (p : SynMLEqProof F a b), p.size ≤ eqHonest p
  | _, _, .refl _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .symm q => by
      have h := size_le_eqHonest q
      simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .trans q r => by
      have h1 := size_le_eqHonest q
      have h2 := size_le_eqHonest r
      simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .congrSmul _ q => by
      have h := size_le_eqHonest q
      simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .congrAdd q r => by
      have h1 := size_le_eqHonest q
      have h2 := size_le_eqHonest r
      simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .congrDisjMul _ _ q r => by
      have h1 := size_le_eqHonest q
      have h2 := size_le_eqHonest r
      simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .addComm _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .addAssoc _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .zeroAdd _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .addNeg _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .constAdd _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .constSmul _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .smulSmul _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .oneSmul _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .zeroSmul _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .addSmul _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .smulAdd _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .constMulEqSmul _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .mulComm _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .mulAssoc _ _ _ _ _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .smulMulLeft _ _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega
  | _, _, .leftDistrib _ _ _ _ _ _ => by simp only [SynMLEqProof.size, eqHonest, eqEnds]; omega

/-- Derive `const (-1) * f = -f` in linear size. -/
def afNegOneMul {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)}
    (B : AlgFregeBuilder F axs) (f : AlgFormula F n) :
    AFRes B ((AlgFormula.const (-1 : F)).mul f) f.neg (2000 * f.size + 6000) :=
  ((afCongrMulP (afSymmM (afConstNeg B (1 : F))) (fun B1 _ => afRefl B1 f)).thenTransP
    (fun B2 _ => (afNegMulLeft B2 (.const 1) f).thenTransP
      (fun B3 _ => afCongrNegM (afOneMul B3 f)))).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Compile a `SynMLEqProof F a b` into an `AlgFrege_F` derivation of `toAlg a = toAlg b`. -/
def eqToAF {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)} :
    {a b : SynMultilinearForm F n} → (p : SynMLEqProof F a b) → (B : AlgFregeBuilder F axs) →
      AFRes B (toAlg a) (toAlg b) (10000 * eqHonest p)
  | _, _, .refl x, B =>
      (afRefl B (toAlg x)).weaken (by
        have h := toAlg_size_le x
        simp only [eqHonest, eqEnds]; omega)
  | _, _, @SynMLEqProof.symm _ _ _ a c q, B =>
      (afSymmM (eqToAF q B)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        simp only [eqHonest, eqEnds]; omega)
  | _, _, @SynMLEqProof.trans _ _ _ a _ c q r, B =>
      ((eqToAF q B).thenTransP (fun B' _ => eqToAF r B')).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        simp only [eqHonest, eqEnds]; omega)
  | _, _, @SynMLEqProof.congrSmul _ _ _ c a a' q, B =>
      (afCongrMulP (afRefl B (.const c)) (fun B' _ => eqToAF q B')).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le a'
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul, AlgFormula.size]; omega)
  | _, _, @SynMLEqProof.congrAdd _ _ _ a a' c c' q r, B =>
      (afCongrAddP (eqToAF q B) (fun B' _ => eqToAF r B')).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le a'
        have h3 := toAlg_size_le c
        have h4 := toAlg_size_le c'
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_add]; omega)
  | _, _, @SynMLEqProof.congrDisjMul _ _ _ a a' c c' _ _ q r, B =>
      (afCongrMulP (eqToAF q B) (fun B' _ => eqToAF r B')).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le a'
        have h3 := toAlg_size_le c
        have h4 := toAlg_size_le c'
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_disjMul]; omega)
  | _, _, .addComm a c, B =>
      (afAddComm B (toAlg a) (toAlg c)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_add]; omega)
  | _, _, .addAssoc a c d, B =>
      (afAddAssoc B (toAlg a) (toAlg c) (toAlg d)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        have h3 := toAlg_size_le d
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_add]; omega)
  | _, _, .zeroAdd a, B =>
      (afZeroAdd B (toAlg a)).weaken (by
        have h1 := toAlg_size_le a
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_add]; omega)
  | _, _, .addNeg a, B =>
      ((afCongrAddP (afRefl B (toAlg a)) (fun B' _ => afNegOneMul B' (toAlg a))).thenTransP
        (fun B'' _ => afAddNeg B'' (toAlg a))).weaken (by
        have h1 := toAlg_size_le a
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_add, SynMultilinearForm.size_smul,
          SynMultilinearForm.size_zero, AlgFormula.size]
        omega)
  | _, _, .constAdd c1 c2, B =>
      (afConstAdd B c1 c2).weaken (by simp only [eqHonest, eqEnds]; omega)
  | _, _, .constSmul c1 c2, B =>
      (afConstMul B c1 c2).weaken (by simp only [eqHonest, eqEnds]; omega)
  | _, _, .smulSmul c1 c2 a, B =>
      ((afSymmM (afMulAssoc B (.const c1) (.const c2) (toAlg a))).thenTransP
        (fun B' _ => afCongrMulP (afConstMul B' c1 c2) (fun B'' _ => afRefl B'' (toAlg a)))).weaken (by
        have h1 := toAlg_size_le a
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul, AlgFormula.size]; omega)
  | _, _, .oneSmul a, B =>
      (afOneMul B (toAlg a)).weaken (by
        have h1 := toAlg_size_le a
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul]; omega)
  | _, _, .zeroSmul a, B =>
      (afZeroMul B (toAlg a)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := a.size_pos
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul]; omega)
  | _, _, .addSmul c1 c2 a, B =>
      ((afCongrMulP (afSymmM (afConstAdd B c1 c2)) (fun B' _ => afRefl B' (toAlg a))).thenTransP
        (fun B'' _ => afRightDistrib B'' (.const c1) (.const c2) (toAlg a))).weaken (by
        have h1 := toAlg_size_le a
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul, SynMultilinearForm.size_add,
          AlgFormula.size]
        omega)
  | _, _, .smulAdd c a d, B =>
      (afLeftDistrib B (.const c) (toAlg a) (toAlg d)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le d
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul, SynMultilinearForm.size_add,
          AlgFormula.size]
        omega)
  | _, _, .constMulEqSmul c a, B =>
      (afRefl B ((AlgFormula.const c).mul (toAlg a))).weaken (by
        have h1 := toAlg_size_le a
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_smul, AlgFormula.size]; omega)
  | _, _, .mulComm a c _, B =>
      (afMulComm B (toAlg a) (toAlg c)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_disjMul]; omega)
  | _, _, .mulAssoc a c d _ _ _ _, B =>
      (afMulAssoc B (toAlg a) (toAlg c) (toAlg d)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        have h3 := toAlg_size_le d
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_disjMul]; omega)
  | _, _, .smulMulLeft c a d _, B =>
      (afMulAssoc B (.const c) (toAlg a) (toAlg d)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le d
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_smul,
          AlgFormula.size]
        omega)
  | _, _, .leftDistrib a c d _ _ _, B =>
      (afLeftDistrib B (toAlg a) (toAlg c) (toAlg d)).weaken (by
        have h1 := toAlg_size_le a
        have h2 := toAlg_size_le c
        have h3 := toAlg_size_le d
        simp only [eqHonest, eqEnds, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_add]
        omega)

/-! ## Section 3: Multilinearized Variable Products (`mulVarAF`) -/

/-- Retarget the right-hand side of an `AFRes` along a syntactic equality. -/
def afCastR {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)}
    {B : AlgFregeBuilder F axs} {f g g' : AlgFormula F n} {k : Nat}
    (r : AFRes B f g k) (h : g = g') : AFRes B f g' k :=
  ⟨r.b, r.idx, r.pref, r.size_le, h ▸ r.hasEq⟩

/-- Retarget the left-hand side of an `AFRes` along a syntactic equality. -/
def afCastL {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)}
    {B : AlgFregeBuilder F axs} {f f' g : AlgFormula F n} {k : Nat}
    (r : AFRes B f g k) (h : f = f') : AFRes B f' g k :=
  ⟨r.b, r.idx, r.pref, r.size_le, h ▸ r.hasEq⟩

/-- Derive `x * (c * y) = c * (x * y)` in linear size. -/
def afMulSwapLeft {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)}
    (B : AlgFregeBuilder F axs) (x c y : AlgFormula F n) :
    AFRes B (x.mul (c.mul y)) (c.mul (x.mul y)) (40 * (x.size + c.size + y.size) + 100) :=
  ((afSymmM (afMulAssoc B x c y)).thenTransP (fun B1 _ =>
    (afCongrMulP (afMulComm B1 x c) (fun B2 _ => afRefl B2 y)).thenTransP (fun B3 _ =>
      afMulAssoc B3 c x y))).weaken (by simp only [AlgFormula.size]; omega)

/-- Size of the `rawToAlg` translation is positive. -/
theorem rawToAlg_size_pos {F : Type} {n : Nat} (a : RawMLFormula F n) : 1 ≤ (rawToAlg a).size :=
  AlgFormula.one_le_size _

/-- **Multilinearized Variable Product (`mulVarAF`):**
derive `X_v * toAlg (t|_{X_v = 1}) = X_v * toAlg t` using only the Boolean axiom `X_v * X_v = X_v`,
in size `O(t.size * S)` for any `S ≥ t.size`. -/
def mulVarAF {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)} (v : Fin n) (S : Nat) :
    ∀ (t : RawMLFormula F n), t.size ≤ S → ∀ (B : AlgFregeBuilder F axs),
      AFRes B ((AlgFormula.var v).mul (rawToAlg (t.substConst v 1)))
        ((AlgFormula.var v).mul (rawToAlg t)) (1000 * (t.size * (S + 1)))
  | .const c, _, B =>
      (afRefl B ((AlgFormula.var v).mul (.const c))).weaken (by
        simp only [AlgFormula.size, RawMLFormula.size]
        have h : 1 * (S + 1) ≥ 1 := by omega
        omega)
  | .var j, _, B => by
      by_cases h : j = v
      · have e : RawMLFormula.substConst v (1 : F) (.var j) = .const 1 := by
          simp [RawMLFormula.substConst, h]
        rw [e, h]
        exact ((afMulOne B (.var v)).thenTransP (fun B1 _ => afSymmM (afBool B1 v))).weaken (by
          simp only [AlgFormula.size, rawToAlg, RawMLFormula.size]
          have h1 : 1 * (S + 1) ≥ 1 := by omega
          omega)
      · have e : RawMLFormula.substConst v (1 : F) (.var j) = .var j := by
          simp [RawMLFormula.substConst, h]
        rw [e]
        exact (afRefl B ((AlgFormula.var v).mul (.var j))).weaken (by
          simp only [AlgFormula.size, rawToAlg, RawMLFormula.size]
          have h1 : 1 * (S + 1) ≥ 1 := by omega
          omega)
  | .smul c a, hS, B =>
      have hS' : a.size ≤ S := by simp only [RawMLFormula.size] at hS; omega
      ((afMulSwapLeft B (.var v) (.const c) (rawToAlg (a.substConst v 1))).thenTransP (fun B1 _ =>
        (afCongrMulP (afRefl B1 (.const c)) (fun B2 _ => mulVarAF v S a hS' B2)).thenTransP
          (fun B3 _ => afSymmM (afMulSwapLeft B3 (.var v) (.const c) (rawToAlg a))))).weaken (by
        have h1 := rawToAlg_size_le a
        have h2 := rawToAlg_substConst_size v (1 : F) a
        simp only [AlgFormula.size, RawMLFormula.size] at hS ⊢
        have hmul : (1 + a.size) * (S + 1) = (S + 1) + a.size * (S + 1) := by ring
        rw [hmul]
        omega)
  | .add a d, hS, B =>
      have hSa : a.size ≤ S := by simp only [RawMLFormula.size] at hS; omega
      have hSd : d.size ≤ S := by simp only [RawMLFormula.size] at hS; omega
      ((afLeftDistrib B (.var v) (rawToAlg (a.substConst v 1)) (rawToAlg (d.substConst v 1))).thenTransP
        (fun B1 _ => (afCongrAddP (mulVarAF v S a hSa B1) (fun B2 _ => mulVarAF v S d hSd B2)).thenTransP
          (fun B3 _ => afSymmM (afLeftDistrib B3 (.var v) (rawToAlg a) (rawToAlg d))))).weaken (by
        have h1 := rawToAlg_size_le a
        have h2 := rawToAlg_substConst_size v (1 : F) a
        have h3 := rawToAlg_size_le d
        have h4 := rawToAlg_substConst_size v (1 : F) d
        simp only [AlgFormula.size, RawMLFormula.size] at hS ⊢
        have hmul : (1 + a.size + d.size) * (S + 1) = (S + 1) + a.size * (S + 1) + d.size * (S + 1) := by
          ring
        rw [hmul]
        omega)
  | .mul a d, hS, B =>
      have hSa : a.size ≤ S := by simp only [RawMLFormula.size] at hS; omega
      have hSd : d.size ≤ S := by simp only [RawMLFormula.size] at hS; omega
      ((afSymmM (afMulAssoc B (.var v) (rawToAlg (a.substConst v 1)) (rawToAlg (d.substConst v 1)))).thenTransP
        (fun B1 _ => (afCongrMulP (mulVarAF v S a hSa B1)
          (fun B2 _ => afRefl B2 (rawToAlg (d.substConst v 1)))).thenTransP
          (fun B3 _ => (afMulAssoc B3 (.var v) (rawToAlg a) (rawToAlg (d.substConst v 1))).thenTransP
            (fun B4 _ => (afMulSwapLeft B4 (.var v) (rawToAlg a) (rawToAlg (d.substConst v 1))).thenTransP
              (fun B5 _ => (afCongrMulP (afRefl B5 (rawToAlg a)) (fun B6 _ => mulVarAF v S d hSd B6)).thenTransP
                (fun B7 _ => afSymmM (afMulSwapLeft B7 (.var v) (rawToAlg a) (rawToAlg d)))))))).weaken (by
        have h1 := rawToAlg_size_le a
        have h2 := rawToAlg_substConst_size v (1 : F) a
        have h3 := rawToAlg_size_le d
        have h4 := rawToAlg_substConst_size v (1 : F) d
        simp only [AlgFormula.size, RawMLFormula.size] at hS ⊢
        have hmul : (1 + a.size + d.size) * (S + 1) = (S + 1) + a.size * (S + 1) + d.size * (S + 1) := by
          ring
        rw [hmul]
        omega)

/-! ## Section 4: Clause Axioms (`clauseAxAF`) -/

/-- Derive `litToAlgFormula F l = toAlg (litMLForm F l)` in constant size. -/
def litEqAF {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)}
    (B : AlgFregeBuilder F axs) : ∀ l : Lit n,
      AFRes B (litToAlgFormula F l) (toAlg (litMLForm F l)) 9000
  | ⟨v, true⟩ =>
      (afCongrAddP (afRefl B (.const 1)) (fun B1 _ => afSymmM (afNegOneMul B1 (.var v)))).weaken (by
        simp only [AlgFormula.size]; omega)
  | ⟨v, false⟩ => (afRefl B (.var v)).weaken (by simp only [AlgFormula.size]; omega)

/-- Size of the `toAlg` translation of a literal formula is at most `5`. -/
theorem toAlg_litMLForm_size {F : Type} [CommRing F] {n : Nat} (l : Lit n) :
    (toAlg (litMLForm F l)).size ≤ 5 := by
  rcases l with ⟨v, s⟩
  cases s <;> simp [litMLForm, toAlg, rawToAlg, AlgFormula.size, SynMultilinearForm.sub,
    SynMultilinearForm.add, SynMultilinearForm.neg, SynMultilinearForm.smul, SynMultilinearForm.one,
    SynMultilinearForm.const, SynMultilinearForm.var]

/-- Size of a product of translated literal formulas. -/
theorem prodList_toAlgLit_size {F : Type} [CommRing F] {n : Nat} :
    ∀ ls : List (Lit n),
      (AlgFormula.prodList F (ls.map fun l => toAlg (litMLForm F l))).size ≤ 6 * ls.length + 1
  | [] => by simp [AlgFormula.prodList, AlgFormula.size]
  | l :: ls => by
      have h1 := toAlg_litMLForm_size (F := F) l
      have h2 := prodList_toAlgLit_size (F := F) ls
      simp only [List.map_cons, AlgFormula.prodList, AlgFormula.size, List.length_cons] at h2 ⊢
      omega

/-- Size of a product of falsity-encoded literal formulas. -/
theorem prodList_litAlg_size {F : Type} [CommRing F] {n : Nat} (ls : List (Lit n)) :
    (AlgFormula.prodList F (ls.map (litToAlgFormula F))).size ≤ 5 * ls.length + 1 :=
  clauseToAlgFormula_size_le F ls

/-- Derive `∏ litToAlgFormula = ∏ toAlg ∘ litMLForm` literal by literal. -/
def litsEqAF {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)} (M : Nat) :
    ∀ (ls : List (Lit n)), ls.length ≤ M → ∀ (B : AlgFregeBuilder F axs),
      AFRes B (AlgFormula.prodList F (ls.map (litToAlgFormula F)))
        (AlgFormula.prodList F (ls.map fun l => toAlg (litMLForm F l))) (10000 * (ls.length * (M + 1)) + 10)
  | [], _, B => (afRefl B (.const 1)).weaken (by simp only [AlgFormula.size]; omega)
  | l :: ls, hM, B =>
      have hM' : ls.length ≤ M := by simp only [List.length_cons] at hM; omega
      (afCongrMulP (litEqAF B l) (fun B1 _ => litsEqAF M ls hM' B1)).weaken (by
        have h1 := litToAlgFormula_size_le F l
        have h2 := toAlg_litMLForm_size (F := F) l
        have h3 := prodList_litAlg_size (F := F) ls
        have h4 := prodList_toAlgLit_size (F := F) ls
        simp only [List.length_cons] at hM ⊢
        have hmul : (ls.length + 1) * (M + 1) = ls.length * (M + 1) + (M + 1) := by ring
        rw [hmul]
        omega)

/-- `toAlg` of a product of literal formulas is the product of the translated literals. -/
theorem toAlg_prodLitMLForms {F : Type} [CommRing F] {n : Nat} :
    ∀ (ls : List (Lit n)) (h : (ls.map Lit.var).Nodup),
      toAlg (prodLitMLForms F ls h) = AlgFormula.prodList F (ls.map fun l => toAlg (litMLForm F l))
  | [], _ => rfl
  | l :: ls, h => by
      have ih := toAlg_prodLitMLForms (F := F) ls (List.nodup_cons.mp h).2
      show (toAlg (litMLForm F l)).mul (toAlg (prodLitMLForms F ls (List.nodup_cons.mp h).2)) = _
      rw [ih]; rfl

/-- `eraseIdx` commutes with `map`. -/
theorem eraseIdx_map' {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat), (xs.map f).eraseIdx k = (xs.eraseIdx k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, k + 1 => by
      simp only [List.map_cons, List.eraseIdx_cons_succ, eraseIdx_map' f xs k]

/-- Filtering out the unique literal on variable `w` equals erasing its index. -/
theorem filter_var_eq_eraseIdx {n : Nat} :
    ∀ (d : List (Lit n)), (d.map Lit.var).Nodup → ∀ (k : Nat) (hk : k < d.length),
      (d[k]'hk).var = (d[k]'hk).var →
      d.filter (fun x => decide (x.var ≠ (d[k]'hk).var)) = d.eraseIdx k
  | [], _, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | x :: xs, hnd, 0, _, _ => by
      have hnd' : x.var ∉ xs.map Lit.var ∧ (xs.map Lit.var).Nodup := List.nodup_cons.mp hnd
      have hfil : xs.filter (fun y => decide (y.var ≠ x.var)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        have hne : y.var ≠ x.var := fun heq => hnd'.1 (by rw [← heq]; exact List.mem_map_of_mem hy)
        simpa using hne
      simp only [List.getElem_cons_zero, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false, List.eraseIdx_cons_zero]
      exact hfil
  | x :: xs, hnd, k + 1, hk, _ => by
      have hnd' : x.var ∉ xs.map Lit.var ∧ (xs.map Lit.var).Nodup := List.nodup_cons.mp hnd
      have hk' : k < xs.length := by simpa using hk
      have hne : x.var ≠ (xs[k]'hk').var := fun heq =>
        hnd'.1 (by rw [heq]; exact List.mem_map_of_mem (List.getElem_mem hk'))
      have ih := filter_var_eq_eraseIdx xs hnd'.2 k hk' rfl
      simp only [List.getElem_cons_succ, List.filter_cons, List.eraseIdx_cons_succ]
      simp only [ne_eq, hne, not_false_eq_true, decide_true, ite_true, List.cons.injEq, true_and]
      exact ih

/-- Boolean idempotence of a falsity-encoded literal: `ℓ * ℓ = ℓ`. -/
def litIdemAF {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)}
    (B : AlgFregeBuilder F axs) : ∀ l : Lit n,
      AFRes B ((litToAlgFormula F l).mul (litToAlgFormula F l)) (litToAlgFormula F l) 13000
  | ⟨v, true⟩ =>
      ((afBool B v).chain (fun B1 _ _ h1 => afIdemOneSub B1 h1)).weaken (by
        simp only [AlgFormula.size]; omega)
  | ⟨v, false⟩ => (afBool B v).weaken (show 5 ≤ 13000 by omega)

/-- Pairwise sign agreement on shared variables (the non-tautological clause condition). -/
def SignAgree {n : Nat} (c : Clause n) : Prop :=
  ∀ x ∈ c, ∀ y ∈ c, x.var = y.var → x.sign = y.sign

/-- A non-tautological clause has pairwise sign agreement on shared variables. -/
theorem signAgree_of_not_taut {n : Nat} {c : Clause n} (h : isTautClause c = false) : SignAgree c := by
  intro x hx y hy hxy
  by_contra hne
  have : isTautClause c = true := by
    simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
    exact ⟨x, hx, y, hy, hxy, hne⟩
  rw [h] at this; exact absurd this (by decide)

/-- Sign agreement restricts to tails. -/
theorem SignAgree.tail {n : Nat} {l : Lit n} {ls : Clause n} (h : SignAgree (l :: ls)) : SignAgree ls :=
  fun x hx y hy hxy => h x (List.mem_cons_of_mem l hx) y (List.mem_cons_of_mem l hy) hxy

/-- **Literal Deduplication (`dedupAF`):** under sign agreement, derive
`∏_{ℓ ∈ c} ℓ = ∏_{ℓ ∈ dedupClauseVars c} ℓ` via Boolean idempotence. -/
def dedupAF {F : Type} [CommRing F] {n : Nat} {axs : List (AlgFormula F n)} (M Q : Nat)
    (hQ : (M + 2) * (M + 2) = Q) :
    ∀ (c : Clause n), c.length ≤ M → SignAgree c → ∀ (B : AlgFregeBuilder F axs),
      AFRes B (AlgFormula.prodList F (c.map (litToAlgFormula F)))
        (AlgFormula.prodList F ((dedupClauseVars c).map (litToAlgFormula F))) (40000 * (c.length * Q) + 10)
  | [], _, _, B => (afRefl B (.const 1)).weaken (by simp only [AlgFormula.size]; omega)
  | l :: ls, hM, hsa, B => by
      have hM' : ls.length ≤ M := by simp only [List.length_cons] at hM; omega
      let d := dedupClauseVars ls
      have hdnd : (d.map Lit.var).Nodup := nodup_vars_dedupClauseVars ls
      have hdlen : d.length ≤ M := le_trans (length_dedupClauseVars_le ls) hM'
      have hlsz := prodList_litAlg_size (F := F) ls
      have hdsz := prodList_litAlg_size (F := F) d
      have hdsz' : (AlgFormula.prodList F ((dedupClauseVars ls).map (litToAlgFormula F))).size ≤
          5 * d.length + 1 := hdsz
      have hlitsz := litToAlgFormula_size_le F l
      have hQ1 : M + 2 ≤ Q := by rw [← hQ]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hmulQ : (ls.length + 1) * Q = ls.length * Q + Q := by ring
      let r1 := afCongrMulP (afRefl B (litToAlgFormula F l)) (fun B1 _ => dedupAF M Q hQ ls hM' hsa.tail B1)
      by_cases hk : l.var ∈ d.map Lit.var
      · have hex : ∃ x ∈ d, (fun y => decide (y.var = l.var)) x = true := by
          obtain ⟨y, hy, hyv⟩ := List.mem_map.mp hk
          exact ⟨y, hy, by simpa using hyv⟩
        let k := d.findIdx (fun y => decide (y.var = l.var))
        have hkl : k < d.length := List.findIdx_lt_length_of_exists hex
        have hkv : (d[k]'hkl).var = l.var := by
          have h := List.findIdx_getElem (w := hkl)
          simpa using h
        have hyl : d[k]'hkl = l := by
          have hs := hsa (d[k]'hkl) (List.mem_cons_of_mem l (mem_of_mem_dedupClauseVars (List.getElem_mem hkl))) l
            List.mem_cons_self hkv
          revert hkv hs
          generalize d[k]'hkl = y
          rcases y with ⟨yv, ys⟩; rcases l with ⟨lv, ls'⟩
          intro hkv hs
          simp only at hkv hs; rw [hkv, hs]
        have hdk : d[k]'hkl = l := hyl
        have hfilt : d.filter (fun x => decide (x.var ≠ l.var)) = d.eraseIdx k := by
          have h := filter_var_eq_eraseIdx d hdnd k hkl rfl
          rw [hdk] at h; exact h
        have hkm : k < (d.map (litToAlgFormula F)).length := by simpa using hkl
        have hget : getElem (d.map (litToAlgFormula F)) k hkm = litToAlgFormula F l := by
          simp only [List.getElem_map, hdk]
        have hers : (d.map (litToAlgFormula F)).eraseIdx k =
            (d.filter (fun x => decide (x.var ≠ l.var))).map (litToAlgFormula F) := by
          rw [eraseIdx_map', hfilt]
        let E := (d.filter (fun x => decide (x.var ≠ l.var))).map (litToAlgFormula F)
        have hEsz : (AlgFormula.prodList F E).size ≤ 5 * M + 1 := by
          have h : (AlgFormula.prodList F E).size ≤
              5 * (d.filter (fun x => decide (x.var ≠ l.var))).length + 1 :=
            prodList_litAlg_size (F := F) (d.filter (fun x => decide (x.var ≠ l.var)))
          have hl := List.length_filter_le (fun x => decide (x.var ≠ l.var)) d
          omega
        have hext_le : 40 * (((d.map (litToAlgFormula F)).map AlgFormula.size).sum +
            (d.map (litToAlgFormula F)).length + 2) * ((d.map (litToAlgFormula F)).length + 2) + 10 ≤
            200 * Q + 10 := by
          have hps := AlgFormula.size_prodList (d.map (litToAlgFormula F))
          have hlm : (d.map (litToAlgFormula F)).length = d.length := List.length_map _
          have h1 : ((d.map (litToAlgFormula F)).map AlgFormula.size).sum +
              (d.map (litToAlgFormula F)).length + 2 ≤ 5 * (M + 2) := by omega
          have h2 : (d.map (litToAlgFormula F)).length + 2 ≤ M + 2 := by omega
          have h3 := Nat.mul_le_mul h1 h2
          rw [← hQ]
          have h4 : 5 * (M + 2) * (M + 2) = 5 * ((M + 2) * (M + 2)) := Nat.mul_assoc _ _ _
          have h5 : 40 * (((d.map (litToAlgFormula F)).map AlgFormula.size).sum +
              (d.map (litToAlgFormula F)).length + 2) * ((d.map (litToAlgFormula F)).length + 2) =
              40 * ((((d.map (litToAlgFormula F)).map AlgFormula.size).sum +
              (d.map (litToAlgFormula F)).length + 2) * ((d.map (litToAlgFormula F)).length + 2)) :=
            Nat.mul_assoc _ _ _
          omega
        let r2 := r1.thenTransP (fun B2 _ =>
          (afCastR (afCongrMulP (afRefl B2 (litToAlgFormula F l))
            (fun B3 _ => afProdListExtract B3 (d.map (litToAlgFormula F)) k hkm))
            (by rw [hget, hers])).thenTransP (fun B4 _ =>
              (afSymmM (afMulAssoc B4 (litToAlgFormula F l) (litToAlgFormula F l) (AlgFormula.prodList F E))).thenTransP
                (fun B5 _ => afCongrMulP (litIdemAF B5 l) (fun B6 _ => afRefl B6 (AlgFormula.prodList F E)))))
        have ht : (getElem (d.map (litToAlgFormula F)) k hkm).size ≤ 4 := by rw [hget]; exact hlitsz
        have hu : (AlgFormula.prodList F ((d.map (litToAlgFormula F)).eraseIdx k)).size =
            (AlgFormula.prodList F E).size := by rw [hers]
        exact r2.weaken (by
          simp only [AlgFormula.size, List.length_cons] at hM ⊢
          rw [hmulQ]
          omega)
      · have hfilt : d.filter (fun x => decide (x.var ≠ l.var)) = d := by
          apply List.filter_eq_self.mpr
          intro y hy
          have hne : y.var ≠ l.var := fun heq => hk (heq ▸ List.mem_map_of_mem hy)
          simpa using hne
        exact (afCastR r1 (by
          show _ = AlgFormula.prodList F ((l :: d.filter (fun x => decide (x.var ≠ l.var))).map _)
          rw [hfilt]; rfl)).weaken (by
          simp only [AlgFormula.size, List.length_cons] at hM ⊢
          rw [hmulQ]
          omega)

/-- **Clause Axiom Compilation (`clauseAxAF`):** derive `toAlg (clauseMLForm F c) = 0` for the
`j`-th clause `c` of `cnf` from the falsity-encoded `AlgFrege_F` clause axiom. -/
def clauseAxAF {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) (M Q : Nat) (hQ : (M + 2) * (M + 2) = Q)
    (j : Nat) (hj : j < cnf.length) (hM : (cnf[j]'hj).length ≤ M)
    (B : AlgFregeBuilder F (cnfToAlgAxioms F cnf)) :
    AFRes B (toAlg (clauseMLForm F (cnf[j]'hj))) (.const 0) (60000 * (M * Q) + 100000 * Q) := by
  have hQ1 : M + 2 ≤ Q := by rw [← hQ]; exact Nat.le_mul_of_pos_left _ (by omega)
  cases ht : isTautClause (cnf[j]'hj) with
  | true =>
      have hz : clauseMLForm F (cnf[j]'hj) = .zero := by simp [clauseMLForm, ht]
      exact (afCastL (afRefl B (.const 0)) (by rw [hz]; rfl)).weaken (by
        simp only [AlgFormula.size]; omega)
  | false =>
      let c := cnf[j]'hj
      have hsa : SignAgree c := signAgree_of_not_taut ht
      have hcl : clauseMLForm F c = prodLitMLForms F (dedupClauseVars c) (nodup_vars_dedupClauseVars c) := by
        simp [clauseMLForm, ht, c]
      have hdlen : (dedupClauseVars c).length ≤ M := le_trans (length_dedupClauseVars_le c) hM
      have hjax : j < (cnfToAlgAxioms F cnf).length := by simpa [cnfToAlgAxioms] using hj
      have hax : getElem (cnfToAlgAxioms F cnf) j hjax = AlgFormula.prodList F (c.map (litToAlgFormula F)) := by
        simp [cnfToAlgAxioms, clauseToAlgFormula, c]
      have hcsz := prodList_litAlg_size (F := F) c
      have htsz := toAlg_size_le (clauseMLForm F c)
      have hcmsz := clauseMLForm_size_le F c
      let E := (dedupAF M Q hQ c hM hsa B).thenTransP (fun B1 _ =>
        (afCastR (litsEqAF M (dedupClauseVars c) hdlen B1)
          (by rw [hcl, toAlg_prodLitMLForms] :
            AlgFormula.prodList F ((dedupClauseVars c).map fun l => toAlg (litMLForm F l)) =
              toAlg (clauseMLForm F c))))
      exact ((afSymmM E).thenTransP (fun B2 _ => afCastL (afAxiom B2 j hjax) hax)).weaken (by
        have hmulQ : M * Q + Q ≥ (dedupClauseVars c).length * (M + 1) := by
          have h1 : (dedupClauseVars c).length * (M + 1) ≤ M * (M + 2) :=
            Nat.mul_le_mul hdlen (by omega)
          have h2 : M * (M + 2) ≤ M * Q := Nat.mul_le_mul_left _ hQ1
          omega
        have hmulQ2 : c.length * Q ≤ M * Q := Nat.mul_le_mul_right _ hM
        have hcM : c.length ≤ M := hM
        have hr : (getElem (cnfToAlgAxioms F cnf) j hjax).size ≤ 5 * c.length + 1 := by
          rw [hax]; exact hcsz
        simp only [AlgFormula.size]
        omega)

/-! ## Section 5: Honest `fMC_F` Size and the Polynomial Simulation -/

/-- Honest size of a single `fMCStep`: equational rewrites pay `eqHonest` instead of node counts. -/
def honestStepSize {F : Type} [CommRing F] {n : Nat} {axs prev : List (SynMultilinearForm F n)}
    (s : fMCStep F axs prev) : Nat :=
  match s with
  | .eqRewrite _ target eqv => target.size + eqHonest eqv
  | _ => s.formula.size + 1

/-- The ordinary step size is bounded by the honest step size. -/
theorem stepSize_le_honestStepSize {F : Type} [CommRing F] {n : Nat}
    {axs prev : List (SynMultilinearForm F n)} (s : fMCStep F axs prev) :
    s.stepSize ≤ honestStepSize s := by
  cases s with
  | eqRewrite i target eqv =>
      have h := size_le_eqHonest eqv
      simp only [fMCStep.stepSize, honestStepSize]; omega
  | zeroLine => exact le_refl _
  | axiomLine _ => exact le_refl _
  | linComb _ _ _ _ => exact le_refl _
  | disjMulLine _ _ _ => exact le_refl _
  | mulVarMLLine _ _ => exact le_refl _

/-- Every honest step size is positive. -/
theorem honestStepSize_pos {F : Type} [CommRing F] {n : Nat}
    {axs prev : List (SynMultilinearForm F n)} (s : fMCStep F axs prev) : 1 ≤ honestStepSize s := by
  cases s with
  | eqRewrite i target eqv =>
      have h := target.size_pos
      simp only [honestStepSize]; omega
  | zeroLine => simp only [honestStepSize]; omega
  | axiomLine _ => simp only [honestStepSize]; omega
  | linComb _ _ _ _ => simp only [honestStepSize]; omega
  | disjMulLine _ _ _ => simp only [honestStepSize]; omega
  | mulVarMLLine _ _ => simp only [honestStepSize]; omega

/-- Honest size of an `fMCDerivation` trace. -/
def traceHonest {F : Type} [CommRing F] {n : Nat} {axs : List (SynMultilinearForm F n)} :
    {init out : List (SynMultilinearForm F n)} → fMCDerivation F axs init out → Nat
  | _, _, .nil _ => 0
  | _, _, .snoc d s => traceHonest d + honestStepSize s

/-- The ordinary trace size is bounded by the honest trace size. -/
theorem traceSize_le_traceHonest {F : Type} [CommRing F] {n : Nat} {axs : List (SynMultilinearForm F n)} :
    ∀ {init out : List (SynMultilinearForm F n)} (d : fMCDerivation F axs init out),
      d.traceSize ≤ traceHonest d
  | _, _, .nil _ => by simp [fMCDerivation.traceSize, traceHonest]
  | _, _, .snoc d s => by
      have h1 := traceSize_le_traceHonest d
      have h2 := stepSize_le_honestStepSize s
      simp only [fMCDerivation.traceSize, traceHonest]; omega

/-- Honest size of an `fMCProof`: honest trace size plus one. -/
def fmcHonestSize {F : Type} [CommRing F] {n : Nat} {axs : List (SynMultilinearForm F n)}
    (π : fMCProof F axs) : Nat :=
  traceHonest π.derivation + 1

/-- **Honest Syntactic Multilinear Calculus (`fmcHonestCNFSystem`):** `fMC_F` refutations measured
with honest equational certificates that pay for every formula they mention. -/
def fmcHonestCNFSystem (F : Type) [CommRing F] [Nontrivial F] : CNFProofSystem where
  Proof cnf := fMCProof F (cnfToMLForms F cnf)
  size π := fmcHonestSize π
  sound π := fmc_cnf_sound π

/-- Every honest `fMC_F` refutation is an ordinary `fMC_F` refutation of no larger size. -/
theorem fmc_p_simulates_fmcHonest (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) (fmcHonestCNFSystem F) :=
  ⟨1, 1, fun {n cnf} π => ⟨π, by
    have h := traceSize_le_traceHonest π.derivation
    show π.derivation.traceSize + 1 ≤ 1 * (traceHonest π.derivation + 1 + cnfSize cnf + n + 2) ^ 1
    rw [pow_one, one_mul]; omega⟩⟩

/-- Simulation state: an `AlgFrege_F` builder deriving `toAlg ℓ = 0` for every `fMC_F` line `ℓ`. -/
structure SimSt {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) (lines : List (SynMultilinearForm F n)) where
  -- Underlying `AlgFrege_F` builder over the falsity-encoded clause axioms of `cnf`.
  b : AlgFregeBuilder F (cnfToAlgAxioms F cnf)
  -- Builder line index certifying each `fMC_F` line.
  idx : Nat → Nat
  -- Every `fMC_F` line `ℓ` is certified as `toAlg ℓ = 0`.
  has : ∀ (i : Nat) (hi : i < lines.length), b.HasEq (idx i) (toAlg (lines[i]'hi)) (.const 0)

/-- Per-step cubic `AlgFrege_F` budget in terms of the honest step size `h` and clause bound `M`. -/
def stepCost (M h : Nat) : Nat :=
  200000 * ((h + M + 2) * ((h + M + 2) * (h + M + 2)))

/-- Compile a single `fMCStep` into an `AlgFrege_F` derivation of `toAlg s.formula = 0`. -/
def stepAF {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) (M : Nat) (hM : cnfSize cnf ≤ M)
    {mid : List (SynMultilinearForm F n)} (st : SimSt cnf mid) :
    (s : fMCStep F (cnfToMLForms F cnf) mid) →
      AFRes st.b (toAlg s.formula) (.const 0) (stepCost M (honestStepSize s))
  | .zeroLine =>
      (afRefl st.b (.const 0)).weaken (by
        simp only [stepCost, AlgFormula.size]
        have h : 1 ≤ (honestStepSize (fMCStep.zeroLine (axioms := cnfToMLForms F cnf) (prev := mid)) + M + 2) *
            (honestStepSize (fMCStep.zeroLine (axioms := cnfToMLForms F cnf) (prev := mid)) + M + 2) :=
          Nat.mul_pos (by omega) (by omega)
        have h2 := Nat.mul_le_mul (le_refl (honestStepSize
          (fMCStep.zeroLine (axioms := cnfToMLForms F cnf) (prev := mid)) + M + 2)) h
        omega)
  | .axiomLine j => by
      have hj : j.val < cnf.length := by simpa [cnfToMLForms] using j.isLt
      have hform : getElem (cnfToMLForms F cnf) j.val j.isLt = clauseMLForm F (cnf[j.val]'hj) := by
        simp [cnfToMLForms]
      have hlen : (cnf[j.val]'hj).length ≤ M := by
        have h := length_lt_cnfSize (List.getElem_mem hj)
        omega
      refine (afCastL (clauseAxAF cnf M ((M + 2) * (M + 2)) rfl j.val hj hlen st.b)
        (by show _ = toAlg (getElem (cnfToMLForms F cnf) j.val j.isLt); rw [hform])).weaken ?_
      generalize honestStepSize (fMCStep.axiomLine (axioms := cnfToMLForms F cnf) (prev := mid) j) = h
      simp only [stepCost]
      have h1 : M + 2 ≤ h + M + 2 := by omega
      have h2 : (M + 2) * (M + 2) ≤ (h + M + 2) * (h + M + 2) := Nat.mul_le_mul h1 h1
      have h3 : M * ((M + 2) * (M + 2)) ≤ (h + M + 2) * ((h + M + 2) * (h + M + 2)) :=
        Nat.mul_le_mul (by omega) h2
      have h4 : (M + 2) * (M + 2) ≤ (h + M + 2) * ((h + M + 2) * (h + M + 2)) :=
        le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
      omega
  | .linComb a i c j =>
      ((afIdealMul st.b (.const a) (st.has i.val i.isLt)).chain (fun B1 hp1 _ h1 =>
        (afIdealMul B1 (.const c) ((st.has j.val j.isLt).mono hp1)).chain (fun B2 hp2 _ h2 =>
          afIdealAdd B2 (h1.mono hp2) h2))).weaken (by
        have hi := toAlg_size_le (mid[i.val]'i.isLt)
        have hj := toAlg_size_le (mid[j.val]'j.isLt)
        simp only [stepCost, honestStepSize, fMCStep.formula, SynMultilinearForm.size_add,
          SynMultilinearForm.size_smul, AlgFormula.size]
        generalize (mid[i.val]'i.isLt).size = si at hi ⊢
        generalize (mid[j.val]'j.isLt).size = sj at hj ⊢
        have h1 : 1 ≤ (1 + (1 + si) + (1 + sj) + 1 + M + 2) := by omega
        have h2 := Nat.le_mul_of_pos_right (1 + (1 + si) + (1 + sj) + 1 + M + 2) (Nat.mul_pos h1 h1)
        omega)
  | .disjMulLine i g hg =>
      (afIdealMulRight st.b (st.has i.val i.isLt) (toAlg g)).weaken (by
        have hi := toAlg_size_le (mid[i.val]'i.isLt)
        have hgs := toAlg_size_le g
        simp only [stepCost, honestStepSize, fMCStep.formula, SynMultilinearForm.size_disjMul]
        generalize (mid[i.val]'i.isLt).size = si at hi ⊢
        generalize g.size = sg at hgs ⊢
        have h1 : 1 ≤ (1 + si + sg + 1 + M + 2) := by omega
        have h2 := Nat.le_mul_of_pos_right (1 + si + sg + 1 + M + 2) (Nat.mul_pos h1 h1)
        omega)
  | .mulVarMLLine v i =>
      ((mulVarAF v (mid[i.val]'i.isLt).size (mid[i.val]'i.isLt).form.raw le_rfl st.b).chain
        (fun B1 hp1 _ h1 => (afIdealMul B1 (.var v) ((st.has i.val i.isLt).mono hp1)).chain
          (fun B2 hp2 _ h2 => afTrans B2 (h1.mono hp2) h2))).weaken (by
        have hi := toAlg_size_le (mid[i.val]'i.isLt)
        have hsub := rawToAlg_substConst_size v (1 : F) (mid[i.val]'i.isLt).form.raw
        have hraw : (rawToAlg (mid[i.val]'i.isLt).form.raw).size ≤ 2 * (mid[i.val]'i.isLt).size := hi
        have hrs : (mid[i.val]'i.isLt).form.raw.size = (mid[i.val]'i.isLt).size := rfl
        simp only [stepCost, honestStepSize, fMCStep.formula, SynMultilinearForm.size_mulVarML,
          AlgFormula.size]
        rw [hrs]
        have hc : (toAlg (mid[i.val]'i.isLt)).size = (rawToAlg (mid[i.val]'i.isLt).form.raw).size := rfl
        generalize (rawToAlg ((mid[i.val]'i.isLt).form.raw.substConst v 1)).size = sa at hsub ⊢
        generalize (rawToAlg (mid[i.val]'i.isLt).form.raw).size = sb at hsub hraw hc ⊢
        generalize (mid[i.val]'i.isLt).size = si at hraw hi hrs ⊢
        have h1 : si + 1 ≤ 2 + si + 1 + M + 2 := by omega
        have h2 : si * (si + 1) ≤ (2 + si + 1 + M + 2) * (2 + si + 1 + M + 2) := Nat.mul_le_mul (by omega) h1
        have h3 : (2 + si + 1 + M + 2) * (2 + si + 1 + M + 2) ≤
            (2 + si + 1 + M + 2) * ((2 + si + 1 + M + 2) * (2 + si + 1 + M + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h4 : 2 + si + 1 + M + 2 ≤ (2 + si + 1 + M + 2) * ((2 + si + 1 + M + 2) * (2 + si + 1 + M + 2)) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
        omega)
  | .eqRewrite i target eqv =>
      ((eqToAF eqv st.b).chain (fun B1 hp1 _ h1 => (afSymm B1 h1).chain (fun B2 hp2 _ h2 =>
        afTrans B2 h2 ((st.has i.val i.isLt).mono (hp1.trans hp2))))).weaken (by
        have hi := toAlg_size_le (mid[i.val]'i.isLt)
        have ht := toAlg_size_le target
        have he := eqEnds_le_eqHonest eqv
        simp only [eqEnds] at he
        simp only [stepCost, honestStepSize, fMCStep.formula, AlgFormula.size]
        generalize eqHonest eqv = eh at he ⊢
        generalize (mid[i.val]'i.isLt).size = si at hi he ⊢
        generalize target.size = st' at ht he ⊢
        have h1 : 1 ≤ (st' + eh + M + 2) := by omega
        have h2 := Nat.le_mul_of_pos_right (st' + eh + M + 2) (Nat.mul_pos h1 h1)
        omega)

/-- Advance a `SimSt` across one `fMCStep`. -/
def simStep {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) (M : Nat) (hM : cnfSize cnf ≤ M)
    {mid : List (SynMultilinearForm F n)} (st : SimSt cnf mid) (s : fMCStep F (cnfToMLForms F cnf) mid) :
    { st' : SimSt cnf (mid ++ [s.formula]) //
      st.b.IsPrefix st'.b ∧ st'.b.size ≤ st.b.size + stepCost M (honestStepSize s) } :=
  let r := stepAF cnf M hM st s
  ⟨{ b := r.b
     idx := fun i => if i < mid.length then st.idx i else r.idx
     has := fun i hi => by
       by_cases h : i < mid.length
       · simp only [h, ite_true]
         have e : getElem (mid ++ [s.formula]) i hi = mid[i]'h := List.getElem_append_left h
         rw [e]; exact (st.has i h).mono r.pref
       · simp only [h, ite_false]
         have hi' : i = mid.length := by simp only [List.length_append, List.length_singleton] at hi; omega
         have e : getElem (mid ++ [s.formula]) i hi = s.formula := by
           simp only [hi', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
         rw [e]; exact r.hasEq },
    r.pref, r.size_le⟩

/-- Total `AlgFrege_F` budget for an `fMCDerivation` trace. -/
def traceCost {F : Type} [CommRing F] {n : Nat} {axs : List (SynMultilinearForm F n)} (M : Nat) :
    {init out : List (SynMultilinearForm F n)} → fMCDerivation F axs init out → Nat
  | _, _, .nil _ => 0
  | _, _, .snoc d s => traceCost M d + stepCost M (honestStepSize s)

/-- Advance a `SimSt` across an entire `fMCDerivation` trace. -/
def simDeriv {F : Type} [CommRing F] {n : Nat} (cnf : CNF n) (M : Nat) (hM : cnfSize cnf ≤ M) :
    {init out : List (SynMultilinearForm F n)} → (d : fMCDerivation F (cnfToMLForms F cnf) init out) →
      (st : SimSt cnf init) →
      { st' : SimSt cnf out // st.b.IsPrefix st'.b ∧ st'.b.size ≤ st.b.size + traceCost M d }
  | _, _, .nil _, st => ⟨st, AlgFregeBuilder.IsPrefix.refl _, by simp only [traceCost]; omega⟩
  | _, _, .snoc d s, st =>
      match simDeriv cnf M hM d st with
      | ⟨st1, hp1, hs1⟩ =>
          match simStep cnf M hM st1 s with
          | ⟨st2, hp2, hs2⟩ => ⟨st2, hp1.trans hp2, by simp only [traceCost]; omega⟩

/-- Cubic-per-step budget accumulates to a quartic bound in the honest trace size. -/
theorem traceCost_le {F : Type} [CommRing F] {n : Nat} {axs : List (SynMultilinearForm F n)} (M : Nat) :
    ∀ {init out : List (SynMultilinearForm F n)} (d : fMCDerivation F axs init out),
      traceCost M d ≤ 200000 * (traceHonest d *
        ((traceHonest d + M + 2) * ((traceHonest d + M + 2) * (traceHonest d + M + 2))))
  | _, _, .nil _ => by simp only [traceCost, traceHonest]; omega
  | _, _, .snoc d s => by
      have ih := traceCost_le M d
      have hpos := honestStepSize_pos s
      simp only [traceCost, traceHonest, stepCost]
      generalize traceCost M d = cd at ih ⊢
      generalize traceHonest d = H at ih ⊢
      generalize honestStepSize s = h at hpos ⊢
      have hT0 : H + M + 2 ≤ H + h + M + 2 := by omega
      have hT1 : h + M + 2 ≤ H + h + M + 2 := by omega
      have e0 : (H + M + 2) * ((H + M + 2) * (H + M + 2)) ≤
          (H + h + M + 2) * ((H + h + M + 2) * (H + h + M + 2)) :=
        Nat.mul_le_mul hT0 (Nat.mul_le_mul hT0 hT0)
      have e1 : (h + M + 2) * ((h + M + 2) * (h + M + 2)) ≤
          (H + h + M + 2) * ((H + h + M + 2) * (H + h + M + 2)) :=
        Nat.mul_le_mul hT1 (Nat.mul_le_mul hT1 hT1)
      generalize (H + h + M + 2) * ((H + h + M + 2) * (H + h + M + 2)) = C at e0 e1 ⊢
      have e2 : H * ((H + M + 2) * ((H + M + 2) * (H + M + 2))) ≤ H * C := Nat.mul_le_mul_left _ e0
      have e3 : (H + h) * C = H * C + h * C := Nat.add_mul _ _ _
      have e4 : C ≤ h * C := Nat.le_mul_of_pos_left _ hpos
      rw [e3]
      omega

/-- **Polynomial Simulation `fMC_F ≤_p AlgFrege_F` (`algFrege_p_simulates_fmcHonest`):**
over every nontrivial commutative ring `F`, algebraic equational Frege polynomially simulates the
syntactic multilinear calculus measured with honest equational certificates. -/
theorem algFrege_p_simulates_fmcHonest (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (algFregeCNFSystem F) (fmcHonestCNFSystem F) := by
  refine ⟨400000, 4, fun {n cnf} π => ?_⟩
  let st0 : SimSt cnf ([] : List (SynMultilinearForm F n)) :=
    ⟨AlgFregeBuilder.empty F _, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨st, _, hsz⟩ := simDeriv cnf (cnfSize cnf) le_rfl π.derivation st0
  have hlen : π.prefixLines.length < (π.prefixLines ++ [SynMultilinearForm.one]).length := by simp
  have hlast := st.has π.prefixLines.length hlen
  have e : getElem (π.prefixLines ++ [SynMultilinearForm.one]) π.prefixLines.length hlen =
      (SynMultilinearForm.one : SynMultilinearForm F n) := by simp
  rw [e, toAlg_one] at hlast
  let r0 := afRefl st.b (AlgFormula.const (0 : F))
  let r1 := afTrans r0.b (hlast.mono r0.pref) r0.hasEq
  have hidx : r1.idx = r1.b.lines.length - 1 := by
    simp [r1, afTrans, afPushLine]
  refine ⟨r1.toProof hidx, ?_⟩
  have h0 := r0.size_le
  have h1 := r1.size_le
  have hc := traceCost_le (cnfSize cnf) π.derivation
  have hst0 : st0.b.size = 0 := rfl
  show r1.b.size + 1 ≤ 400000 * (traceHonest π.derivation + 1 + cnfSize cnf + n + 2) ^ 4
  simp only [AlgFormula.size] at h0 h1
  generalize traceCost (cnfSize cnf) π.derivation = tc at hsz hc
  generalize traceHonest π.derivation = H at hc ⊢
  have hY : H + cnfSize cnf + 2 ≤ H + 1 + cnfSize cnf + n + 2 := by omega
  have hY4 : (H + 1 + cnfSize cnf + n + 2) ^ 4 = (H + 1 + cnfSize cnf + n + 2) *
      ((H + 1 + cnfSize cnf + n + 2) * ((H + 1 + cnfSize cnf + n + 2) * (H + 1 + cnfSize cnf + n + 2))) := by
    ring
  rw [hY4]
  have e0 : (H + cnfSize cnf + 2) * ((H + cnfSize cnf + 2) * (H + cnfSize cnf + 2)) ≤
      (H + 1 + cnfSize cnf + n + 2) * ((H + 1 + cnfSize cnf + n + 2) * (H + 1 + cnfSize cnf + n + 2)) :=
    Nat.mul_le_mul hY (Nat.mul_le_mul hY hY)
  generalize (H + 1 + cnfSize cnf + n + 2) * ((H + 1 + cnfSize cnf + n + 2) *
    (H + 1 + cnfSize cnf + n + 2)) = C at e0 ⊢
  have e1 : H * ((H + cnfSize cnf + 2) * ((H + cnfSize cnf + 2) * (H + cnfSize cnf + 2))) ≤ H * C :=
    Nat.mul_le_mul_left _ e0
  have e2 : 1 ≤ C := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) e0
  have e3 : (H + 1 + cnfSize cnf + n + 2) * C = H * C + (1 + cnfSize cnf + n + 2) * C := by ring
  have e4 : C ≤ (1 + cnfSize cnf + n + 2) * C := Nat.le_mul_of_pos_left _ (by omega)
  rw [e3]
  omega

/-- **Algebraic Hierarchy Position (`fmc_algFrege_ips_chain`):** honest `fMC_F` refutations are
ordinary `fMC_F` refutations, `AlgFrege_F` polynomially simulates honest `fMC_F`, and `IPS_F` /
`LinearIPS_F` polynomially simulate `AlgFrege_F`. -/
theorem fmc_algFrege_ips_chain (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) (fmcHonestCNFSystem F) ∧
    PSimulates (algFregeCNFSystem F) (fmcHonestCNFSystem F) ∧
    PSimulates (PNP.IdealProofSystem.ipsCNFSystem F) (algFregeCNFSystem F) ∧
    PSimulates (PNP.IdealProofSystem.linearIPSCNFSystem F) (algFregeCNFSystem F) :=
  ⟨fmc_p_simulates_fmcHonest F, algFrege_p_simulates_fmcHonest F,
    (algFrege_p_simulates_in_ips F).1, (algFrege_p_simulates_in_ips F).2⟩

end PNP.MultilinearAlgFregeSimulation
