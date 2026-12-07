/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExpanderCosetROperatorCore
import PNP.DAGResolutionWidthSize
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

/-!
# Tseitin Polynomial Systems in the `{±1}` Basis and Grigoriev's Cut-Space Coset Operator

This module sets up the algebra behind Grigoriev's linear degree lower bounds for Tseitin
tautologies over every field of characteristic different from `2`.

1. **Polynomial systems.** For a finite multigraph `G` (`TseitinGraph`) and a charge
   `χ : V(G) → Bool`, `tseitinFourierSys F G χ` consists of the edge equations `y_e² - 1` and the
   vertex equations `∏_{e ∋ v} y_e - (-1)^{χ(v)}`; `tseitinPolySys F G χ` is the `{0,1}` version
   `∏_{e ∋ v} (1 - 2 x_e) - (-1)^{χ(v)}`. The substitutions `y ↦ 1 - 2x` and `x ↦ (1 - y) / 2`
   are mutually inverse, degree-preserving algebra maps that exchange the two systems
   (`tseitin_bool_equiv_fourier`), and both systems have no solutions when the total charge is
   odd (`tseitinFourierSys_unsat`, `tseitinPolySys_no_boolean_zero`).
2. **Cut space over `𝔽₂`.** `cutVec G U` is the indicator of the edge boundary `∂U` and
   `chargePar G χ U` is the parity of the charge inside `U`. Both are additive under symmetric
   difference, and on a connected graph `∂U = 0` forces `U = ∅` or `U = V`.
3. **Coset relation.** Two edge vectors `u, w` are related with sign `a` (`CosetRel`) when
   `u + w = ∂U` for a vertex set with `|U| ≤ |V| / 3` and charge parity `a`. When every vertex set
   of size strictly between `|V| / 3` and `2|V| / 3` has boundary at least `E` and `2d < E`
   (`GrigorievHyp`), this relation is transitive and has a unique sign on vectors of weight at
   most `d`. That is the well-definedness of Grigoriev's functional
   (`grigorievFunctional_well_defined`).
4. **Coset operator.** Inside the group algebra `F[𝔽₂^E]` (where `y_e² = 1` holds
   automatically) the operator `grigorievR` sends the character `Z^u` of weight at most `d` to
   `(-1)^{σ(u)} Z^{ρ(u)}`, where `ρ(u)` is a minimum-weight vector of the coset of `u` and `σ(u)`
   the sign of the relation. It fixes `1`, commutes with multiplication by `Z^{e}` below degree
   `d` (`grigorievR_mul_unit_eq`), and absorbs every vertex character (`grigorievR_vertex_shift`).
   Consequently it annihilates the images of the Fourier and Boolean vertex equations and of
   every clause of the Tseitin CNF (`grigorievR_boolEval_clausePoly`).

The functional `grigorievFunctional = (grigorievR ·).coeff 0` evaluates `Z^{∂U}` to
`(-1)^{χ(U)}` for small `U` and kills all other low-weight characters.

## References

- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  FOCS 1998, 648–652.
- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2), 613–622.
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps between
  degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci. 62(2),
  267–289.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GrigorievTseitinFourierCosetCore

open PNP.PigeonholeTreeResolution (Lit Clause CNF Clause.eval CNF.eval)
open PNP.FiniteSearch (Assignment)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge tseitinCNF IsConnected Walk
  parityAt xorList parityClausesAux tseitinCNF_unsat tseitinCNF_eval_iff)
open PNP.ExpanderCosetROperatorCore (ZModGroupAlg zmodWt zmodUnitVec zmodWt_add_le
  zmodWt_unitVec_le zmodWt_eq_zero_iff)
open PNP.ExpanderCosetROperatorCore.ZModGroupAlg (basis ofScalar algSupportWtLe coeff_basis
  basis_mul_basis as_sum_basis coeff_sum coeff_smul coeff_add coeff_mul smul_mul_assoc_alg
  mul_smul_comm_alg ofScalar_mul_eq_smul)
open PNP.AlgebraicProofCore (polyDeg boolAssign clausePoly litPoly)

/-! ## Section 1: Signs and Parities -/

section Signs

variable (F : Type) [Field F]

/-- The `±1` sign `(-1)^b` of a Boolean charge `b` inside a field `F`. -/
def chargeSign (b : Bool) : F := if b then -1 else 1

/-- The `±1` character `(-1)^a` of a parity bit `a : ZMod 2` inside a field `F`. -/
def parSign (a : ZMod 2) : F := if a = 0 then 1 else -1

/-- The parity bit `[b] ∈ 𝔽₂` of a Boolean value. -/
def boolPar (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `1 + 1 = 0` in `ZMod 2`. -/
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- `a + a = 0` in `ZMod 2`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl
  · rfl
  · exact zmod2_one_add_one

/-- `(-1)^{a + b} = (-1)^a (-1)^b`. -/
theorem parSign_add (a b : ZMod 2) : parSign F (a + b) = parSign F a * parSign F b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [parSign]
  · simp [parSign]
  · simp [parSign]
  · rw [zmod2_one_add_one]; simp [parSign]

/-- `(-1)^a · (-1)^a = 1`. -/
theorem parSign_mul_self (a : ZMod 2) : parSign F a * parSign F a = 1 := by
  rw [← parSign_add, zmod2_add_self]; simp [parSign]

/-- `(-1)^0 = 1`. -/
@[simp] theorem parSign_zero : parSign F 0 = 1 := by simp [parSign]

/-- `(-1)^1 = -1`. -/
@[simp] theorem parSign_one : parSign F 1 = -1 := by simp [parSign]

/-- The sign `(-1)^a` is never zero. -/
theorem parSign_ne_zero (a : ZMod 2) : parSign F a ≠ 0 := by
  intro h
  have h1 := parSign_mul_self F a
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- `chargeSign` is `parSign` of the parity bit. -/
theorem chargeSign_eq_parSign (b : Bool) : chargeSign F b = parSign F (boolPar b) := by
  cases b <;> simp [chargeSign, parSign, boolPar]

/-- `(-1)^{b ⊕ c} = (-1)^b (-1)^c`. -/
theorem chargeSign_xor (b c : Bool) :
    chargeSign F (xor b c) = chargeSign F b * chargeSign F c := by
  cases b <;> cases c <;> simp [chargeSign]

/-- `((-1)^b)² = 1`. -/
theorem chargeSign_sq (b : Bool) : chargeSign F b ^ 2 = 1 := by
  cases b <;> simp [chargeSign]

/-- When `2 ≠ 0`, the two signs `1` and `-1` differ. -/
theorem neg_one_ne_one_of_two_ne_zero (h2 : (2 : F) ≠ 0) : (-1 : F) ≠ 1 := by
  intro h
  apply h2
  have : (2 : F) = 1 - (-1) := by ring
  rw [this, h, sub_self]

/-- When `2 ≠ 0`, `(-1)^b = (-1)^c` iff `b = c`. -/
theorem chargeSign_inj (h2 : (2 : F) ≠ 0) {b c : Bool} :
    chargeSign F b = chargeSign F c ↔ b = c := by
  have hne := neg_one_ne_one_of_two_ne_zero F h2
  constructor
  · intro h
    cases b <;> cases c <;> simp [chargeSign] at h ⊢
    · exact hne h.symm
    · exact hne h
  · rintro rfl; rfl

/-- Product of the signs along a list is the sign of the XOR along the list. -/
theorem list_prod_chargeSign {α : Type} (a : α → Bool) (L : List α) :
    (L.map fun e => chargeSign F (a e)).prod = chargeSign F (xorList a L) := by
  induction L with
  | nil => simp [xorList, chargeSign]
  | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      change _ = chargeSign F (xor (a x) (xorList a xs))
      rw [chargeSign_xor]

end Signs

/-! ## Section 2: The Fourier and Boolean Tseitin Polynomial Systems -/

section Systems

variable (F : Type) [Field F]

/-- The Fourier vertex equation `∏_{e ∋ v} y_e - (-1)^{χ(v)}`. -/
noncomputable def fourierVertexPoly (G : TseitinGraph) (χ : Fin G.numV → Bool) (v : Fin G.numV) :
    MvPolynomial (Fin G.numE) F :=
  ((incEdges G v).map MvPolynomial.X).prod - MvPolynomial.C (chargeSign F (χ v))

/-- The Fourier edge equation `y_e² - 1`. -/
noncomputable def fourierEdgePoly (G : TseitinGraph) (e : Fin G.numE) :
    MvPolynomial (Fin G.numE) F :=
  MvPolynomial.X e ^ 2 - 1

/-- The Tseitin system in the multiplicative `{±1}` basis: all edge equations followed by all
vertex equations. -/
noncomputable def tseitinFourierSys (G : TseitinGraph) (χ : Fin G.numV → Bool) :
    List (MvPolynomial (Fin G.numE) F) :=
  (List.finRange G.numE).map (fourierEdgePoly F G) ++
    (List.finRange G.numV).map (fourierVertexPoly F G χ)

/-- The Boolean vertex equation `∏_{e ∋ v} (1 - 2 x_e) - (-1)^{χ(v)}`. -/
noncomputable def boolVertexPoly (G : TseitinGraph) (χ : Fin G.numV → Bool) (v : Fin G.numV) :
    MvPolynomial (Fin G.numE) F :=
  ((incEdges G v).map fun e => 1 - 2 * MvPolynomial.X e).prod -
    MvPolynomial.C (chargeSign F (χ v))

/-- The Tseitin system in the `{0,1}` basis (the Boolean axioms `x_e² - x_e` are supplied by
the proof systems themselves). -/
noncomputable def tseitinPolySys (G : TseitinGraph) (χ : Fin G.numV → Bool) :
    List (MvPolynomial (Fin G.numE) F) :=
  (List.finRange G.numV).map (boolVertexPoly F G χ)

/-- The substitution `y_e ↦ 1 - 2 x_e` from the Fourier basis to the Boolean basis. -/
noncomputable def toBoolHom (m : Nat) : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun e => 1 - 2 * MvPolynomial.X e

/-- The substitution `x_e ↦ (1 - y_e) / 2` from the Boolean basis to the Fourier basis. -/
noncomputable def toFourierHom (m : Nat) : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun e => MvPolynomial.C (2 : F)⁻¹ * (1 - MvPolynomial.X e)

/-- The `±1` point attached to a Boolean assignment: `y_e = (-1)^{a_e}`. -/
def signAssign {m : Nat} (a : Assignment m) : Fin m → F := fun e => chargeSign F (a e)

variable {F}

-- Helper: `(2 : F[x]) * C 2⁻¹ = 1` when `2 ≠ 0`.
private theorem two_mul_C_inv_two {m : Nat} (h2 : (2 : F) ≠ 0) :
    (2 : MvPolynomial (Fin m) F) * MvPolynomial.C (2 : F)⁻¹ = 1 := by
  rw [show (2 : MvPolynomial (Fin m) F) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
    ← MvPolynomial.C_mul, mul_inv_cancel₀ h2, MvPolynomial.C_1]

/-- `toBoolHom` sends each Fourier vertex equation to the Boolean vertex equation. -/
theorem toBoolHom_fourierVertexPoly (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (v : Fin G.numV) :
    toBoolHom F G.numE (fourierVertexPoly F G χ v) = boolVertexPoly F G χ v := by
  simp only [fourierVertexPoly, boolVertexPoly, toBoolHom, map_sub, map_list_prod,
    List.map_map, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  congr 2
  apply List.map_congr_left
  intro e _
  simp [MvPolynomial.aeval_X]

/-- `toBoolHom` sends the Fourier edge equation `y² - 1` to `4 (x² - x)`. -/
theorem toBoolHom_fourierEdgePoly (G : TseitinGraph) (e : Fin G.numE) :
    toBoolHom F G.numE (fourierEdgePoly F G e) =
      4 * (MvPolynomial.X e ^ 2 - MvPolynomial.X e) := by
  simp only [fourierEdgePoly, toBoolHom, map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  ring

/-- `toFourierHom` sends each Boolean vertex equation to the Fourier vertex equation. -/
theorem toFourierHom_boolVertexPoly (h2 : (2 : F) ≠ 0) (G : TseitinGraph)
    (χ : Fin G.numV → Bool) (v : Fin G.numV) :
    toFourierHom F G.numE (boolVertexPoly F G χ v) = fourierVertexPoly F G χ v := by
  simp only [fourierVertexPoly, boolVertexPoly, toFourierHom, map_sub, map_list_prod,
    List.map_map, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  congr 2
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, map_sub, map_one, map_mul, MvPolynomial.aeval_X, map_ofNat]
  have h := two_mul_C_inv_two (m := G.numE) h2
  linear_combination (MvPolynomial.X e - 1) * h

/-- `toFourierHom` sends the Boolean axiom `x² - x` to `(y² - 1) / 4`. -/
theorem toFourierHom_boolAxiom (h2 : (2 : F) ≠ 0) {m : Nat} (e : Fin m) :
    toFourierHom F m (MvPolynomial.X e ^ 2 - MvPolynomial.X e) =
      MvPolynomial.C ((2 : F)⁻¹ * (2 : F)⁻¹) * (MvPolynomial.X e ^ 2 - 1) := by
  simp only [toFourierHom, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.C_mul]
  have h := two_mul_C_inv_two (m := m) h2
  linear_combination (MvPolynomial.C (2 : F)⁻¹ * (1 - MvPolynomial.X e)) * h

/-- `toFourierHom ∘ toBoolHom = id` when `2 ≠ 0`. -/
theorem toFourierHom_comp_toBoolHom (h2 : (2 : F) ≠ 0) (m : Nat) :
    (toFourierHom F m).comp (toBoolHom F m) = AlgHom.id F (MvPolynomial (Fin m) F) := by
  apply MvPolynomial.algHom_ext
  intro e
  simp only [AlgHom.comp_apply, toBoolHom, toFourierHom, MvPolynomial.aeval_X, map_sub, map_one,
    map_mul, AlgHom.id_apply, map_ofNat, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have h := two_mul_C_inv_two (m := m) h2
  linear_combination (MvPolynomial.X e - 1) * h

/-- `toBoolHom ∘ toFourierHom = id` when `2 ≠ 0`. -/
theorem toBoolHom_comp_toFourierHom (h2 : (2 : F) ≠ 0) (m : Nat) :
    (toBoolHom F m).comp (toFourierHom F m) = AlgHom.id F (MvPolynomial (Fin m) F) := by
  apply MvPolynomial.algHom_ext
  intro e
  simp only [AlgHom.comp_apply, toBoolHom, toFourierHom, MvPolynomial.aeval_X, map_sub, map_one,
    map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply, map_ofNat]
  have h := two_mul_C_inv_two (m := m) h2
  linear_combination (MvPolynomial.X e) * h

/-- An algebra substitution by polynomials of degree at most `1` does not raise total degree. -/
theorem totalDegree_aeval_le_of_deg_le_one {m k : Nat}
    (f : Fin m → MvPolynomial (Fin k) F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin m) F) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun μ hμ => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hμ_le : (∑ i ∈ μ.support, μ i) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ e => e) hμ
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hμ_le
  refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
  calc μ i * (f i).totalDegree ≤ μ i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = μ i := Nat.mul_one _

-- Helper: `deg (1 - 2 x) ≤ 1`.
private theorem totalDegree_one_sub_two_X_le {m : Nat} (e : Fin m) :
    (1 - 2 * MvPolynomial.X e : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · simp
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [show (2 : MvPolynomial (Fin m) F) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
      MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X _).le

-- Helper: `deg (C c * (1 - x)) ≤ 1`.
private theorem totalDegree_C_mul_one_sub_X_le {m : Nat} (c : F) (e : Fin m) :
    (MvPolynomial.C c * (1 - MvPolynomial.X e) : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · simp
  · exact (MvPolynomial.totalDegree_X _).le

/-- `toBoolHom` does not raise total degree. -/
theorem totalDegree_toBoolHom_le {m : Nat} (p : MvPolynomial (Fin m) F) :
    (toBoolHom F m p).totalDegree ≤ p.totalDegree :=
  totalDegree_aeval_le_of_deg_le_one _ (fun e => totalDegree_one_sub_two_X_le e) p

/-- `toFourierHom` does not raise total degree. -/
theorem totalDegree_toFourierHom_le {m : Nat} (p : MvPolynomial (Fin m) F) :
    (toFourierHom F m p).totalDegree ≤ p.totalDegree :=
  totalDegree_aeval_le_of_deg_le_one _ (fun e => totalDegree_C_mul_one_sub_X_le _ e) p

/-- When `2 ≠ 0`, `toBoolHom` preserves total degree exactly. -/
theorem totalDegree_toBoolHom (h2 : (2 : F) ≠ 0) {m : Nat} (p : MvPolynomial (Fin m) F) :
    (toBoolHom F m p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_toBoolHom_le p) ?_
  have h := totalDegree_toFourierHom_le (toBoolHom F m p)
  have hid : toFourierHom F m (toBoolHom F m p) = p := by
    rw [← AlgHom.comp_apply, toFourierHom_comp_toBoolHom h2, AlgHom.id_apply]
  rwa [hid] at h

/-- When `2 ≠ 0`, `toFourierHom` preserves total degree exactly. -/
theorem totalDegree_toFourierHom (h2 : (2 : F) ≠ 0) {m : Nat} (p : MvPolynomial (Fin m) F) :
    (toFourierHom F m p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_toFourierHom_le p) ?_
  have h := totalDegree_toBoolHom_le (toFourierHom F m p)
  have hid : toBoolHom F m (toFourierHom F m p) = p := by
    rw [← AlgHom.comp_apply, toBoolHom_comp_toFourierHom h2, AlgHom.id_apply]
  rwa [hid] at h

/-- Evaluating `1 - 2 x_e` at a Boolean point gives the sign `(-1)^{a_e}`. -/
theorem eval_one_sub_two_X {m : Nat} (a : Assignment m) (e : Fin m) :
    MvPolynomial.eval (boolAssign F a) (1 - 2 * MvPolynomial.X e) = chargeSign F (a e) := by
  by_cases h : a e
  · norm_num [boolAssign, chargeSign, h]
  · norm_num [boolAssign, chargeSign, h]

/-- The Boolean vertex equation evaluates to `(-1)^{parity} - (-1)^{χ(v)}`. -/
theorem eval_boolVertexPoly (G : TseitinGraph) (χ : Fin G.numV → Bool) (v : Fin G.numV)
    (a : Assignment G.numE) :
    MvPolynomial.eval (boolAssign F a) (boolVertexPoly F G χ v) =
      chargeSign F (parityAt G v a) - chargeSign F (χ v) := by
  simp only [boolVertexPoly, map_sub, map_list_prod, List.map_map, MvPolynomial.eval_C]
  congr 1
  rw [show parityAt G v a = xorList a (incEdges G v) from rfl,
    ← list_prod_chargeSign F a (incEdges G v)]
  congr 1
  apply List.map_congr_left
  intro e _
  exact eval_one_sub_two_X a e

/-- The Fourier vertex equation evaluates at `(-1)^a` to `(-1)^{parity} - (-1)^{χ(v)}`. -/
theorem eval_fourierVertexPoly (G : TseitinGraph) (χ : Fin G.numV → Bool) (v : Fin G.numV)
    (a : Assignment G.numE) :
    MvPolynomial.eval (signAssign F a) (fourierVertexPoly F G χ v) =
      chargeSign F (parityAt G v a) - chargeSign F (χ v) := by
  simp only [fourierVertexPoly, map_sub, map_list_prod, List.map_map, MvPolynomial.eval_C]
  congr 1
  rw [show parityAt G v a = xorList a (incEdges G v) from rfl,
    ← list_prod_chargeSign F a (incEdges G v)]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [signAssign]

/-- A Boolean assignment zeroes the Boolean Tseitin system iff it satisfies the Tseitin CNF. -/
theorem tseitinPolySys_zero_iff (h2 : (2 : F) ≠ 0) (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (a : Assignment G.numE) :
    (∀ f ∈ tseitinPolySys F G χ, MvPolynomial.eval (boolAssign F a) f = 0) ↔
      (tseitinCNF G χ).eval a = true := by
  rw [tseitinCNF_eval_iff]
  constructor
  · intro h v
    have hv := h _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    rw [eval_boolVertexPoly, sub_eq_zero] at hv
    exact (chargeSign_inj F h2).mp hv
  · intro h f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    rw [eval_boolVertexPoly, h v, sub_self]

/-- A `±1` point `(-1)^a` zeroes the Fourier Tseitin system iff `a` satisfies the Tseitin CNF. -/
theorem tseitinFourierSys_signAssign_zero_iff (h2 : (2 : F) ≠ 0) (G : TseitinGraph)
    (χ : Fin G.numV → Bool) (a : Assignment G.numE) :
    (∀ f ∈ tseitinFourierSys F G χ, MvPolynomial.eval (signAssign F a) f = 0) ↔
      (tseitinCNF G χ).eval a = true := by
  rw [tseitinCNF_eval_iff]
  constructor
  · intro h v
    have hv := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
    rw [eval_fourierVertexPoly, sub_eq_zero] at hv
    exact (chargeSign_inj F h2).mp hv
  · intro h f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
      simp only [fourierEdgePoly, map_sub, map_pow, MvPolynomial.eval_X, map_one, signAssign,
        chargeSign_sq, sub_self]
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      rw [eval_fourierVertexPoly, h v, sub_self]

open Classical in
/-- Every zero of the edge equations is a `±1` point `(-1)^a`. -/
theorem eq_signAssign_of_sq_eq_one (h2 : (2 : F) ≠ 0) {m : Nat} (y : Fin m → F)
    (hy : ∀ e, y e ^ 2 - 1 = 0) :
    y = signAssign F (fun e => decide (y e = -1)) := by
  funext e
  have hfac : (y e - 1) * (y e + 1) = 0 := by rw [← hy e]; ring
  rcases mul_eq_zero.mp hfac with h | h
  · have h1 : y e = 1 := sub_eq_zero.mp h
    have hne : y e ≠ -1 := by rw [h1]; exact (neg_one_ne_one_of_two_ne_zero F h2).symm
    simp [signAssign, chargeSign, hne, h1]
  · have h1 : y e = -1 := eq_neg_of_add_eq_zero_left h
    simp [signAssign, chargeSign, h1]

open Classical in
/-- A point zeroes the Fourier Tseitin system iff it is `(-1)^a` for a satisfying `a`. -/
theorem tseitinFourierSys_zero_iff (h2 : (2 : F) ≠ 0) (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (y : Fin G.numE → F) :
    (∀ f ∈ tseitinFourierSys F G χ, MvPolynomial.eval y f = 0) ↔
      ∃ a : Assignment G.numE, y = signAssign F a ∧ (tseitinCNF G χ).eval a = true := by
  constructor
  · intro h
    have hedge : ∀ e, y e ^ 2 - 1 = 0 := by
      intro e
      have he := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩))
      simpa [fourierEdgePoly] using he
    have hy := eq_signAssign_of_sq_eq_one h2 y hedge
    refine ⟨_, hy, (tseitinFourierSys_signAssign_zero_iff h2 G χ _).mp ?_⟩
    rw [← hy]; exact h
  · rintro ⟨a, rfl, ha⟩
    exact (tseitinFourierSys_signAssign_zero_iff h2 G χ a).mpr ha

/-- **Unsatisfiability of the Fourier Tseitin system** for odd total charge over every field
with `2 ≠ 0`. -/
theorem tseitinFourierSys_unsat (h2 : (2 : F) ≠ 0) (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hodd : totalCharge G χ = true) (y : Fin G.numE → F) :
    ¬ ∀ f ∈ tseitinFourierSys F G χ, MvPolynomial.eval y f = 0 := by
  intro h
  obtain ⟨a, _, ha⟩ := (tseitinFourierSys_zero_iff h2 G χ y).mp h
  have hu := tseitinCNF_unsat G χ hodd a
  rw [ha] at hu
  exact Bool.noConfusion hu

open Classical in
/-- **Unsatisfiability of the Boolean Tseitin system:** for odd total charge, no point satisfying
the Boolean axioms `x_e² = x_e` zeroes `tseitinPolySys F G χ`. -/
theorem tseitinPolySys_no_boolean_zero (h2 : (2 : F) ≠ 0) (G : TseitinGraph)
    (χ : Fin G.numV → Bool) (hodd : totalCharge G χ = true) (x : Fin G.numE → F)
    (hbool : ∀ e, x e ^ 2 - x e = 0) :
    ¬ ∀ f ∈ tseitinPolySys F G χ, MvPolynomial.eval x f = 0 := by
  intro h
  let a : Assignment G.numE := fun e => decide (x e = 1)
  have hx : x = boolAssign F a := by
    funext e
    have hfac : x e * (x e - 1) = 0 := by rw [← hbool e]; ring
    rcases mul_eq_zero.mp hfac with h0 | h1
    · have hne : x e ≠ 1 := by rw [h0]; exact zero_ne_one
      simp [a, boolAssign, hne, h0]
    · have h1' : x e = 1 := sub_eq_zero.mp h1
      simp [a, boolAssign, h1']
  rw [hx] at h
  have ha := (tseitinPolySys_zero_iff h2 G χ a).mp h
  have hu := tseitinCNF_unsat G χ hodd a
  rw [ha] at hu
  exact Bool.noConfusion hu

/-- **Exact Boolean/Fourier equivalence (`tseitin_bool_equiv_fourier`).** Over every field with
`2 ≠ 0`, the substitutions `y ↦ 1 - 2x` and `x ↦ (1 - y) / 2` are mutually inverse algebra
automorphisms that preserve total degree, exchange the Fourier and Boolean vertex equations, map
`y² - 1` to `4 (x² - x)`, and identify the zero sets: `a` satisfies the Tseitin CNF iff its
Boolean point zeroes `tseitinPolySys` iff its `±1` point zeroes `tseitinFourierSys`. -/
theorem tseitin_bool_equiv_fourier (h2 : (2 : F) ≠ 0) (G : TseitinGraph)
    (χ : Fin G.numV → Bool) :
    (toFourierHom F G.numE).comp (toBoolHom F G.numE) = AlgHom.id F _ ∧
    (toBoolHom F G.numE).comp (toFourierHom F G.numE) = AlgHom.id F _ ∧
    (∀ p : MvPolynomial (Fin G.numE) F, (toBoolHom F G.numE p).totalDegree = p.totalDegree) ∧
    (∀ p : MvPolynomial (Fin G.numE) F,
      (toFourierHom F G.numE p).totalDegree = p.totalDegree) ∧
    (tseitinFourierSys F G χ).map (toBoolHom F G.numE) =
      (List.finRange G.numE).map (fun e => 4 * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)) ++
        tseitinPolySys F G χ ∧
    (tseitinPolySys F G χ).map (toFourierHom F G.numE) =
      (List.finRange G.numV).map (fourierVertexPoly F G χ) ∧
    (∀ a : Assignment G.numE,
      ((∀ f ∈ tseitinPolySys F G χ, MvPolynomial.eval (boolAssign F a) f = 0) ↔
        (tseitinCNF G χ).eval a = true) ∧
      ((∀ f ∈ tseitinFourierSys F G χ, MvPolynomial.eval (signAssign F a) f = 0) ↔
        (tseitinCNF G χ).eval a = true)) := by
  refine ⟨toFourierHom_comp_toBoolHom h2 _, toBoolHom_comp_toFourierHom h2 _,
    totalDegree_toBoolHom h2, totalDegree_toFourierHom h2, ?_, ?_,
    fun a => ⟨tseitinPolySys_zero_iff h2 G χ a, tseitinFourierSys_signAssign_zero_iff h2 G χ a⟩⟩
  · simp only [tseitinFourierSys, tseitinPolySys, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro e _
      exact toBoolHom_fourierEdgePoly G e
    · apply List.map_congr_left
      intro v _
      exact toBoolHom_fourierVertexPoly G χ v
  · simp only [tseitinPolySys, List.map_map]
    apply List.map_congr_left
    intro v _
    exact toFourierHom_boolVertexPoly h2 G χ v

end Systems

/-! ## Section 3: The Cut Space over `𝔽₂` -/

section CutSpace

variable (G : TseitinGraph)

/-- Edge vectors over `𝔽₂`. -/
abbrev EVec := Fin G.numE → ZMod 2

/-- Indicator `[x ∈ U] ∈ 𝔽₂`. -/
def ind {α : Type} [DecidableEq α] (U : Finset α) (x : α) : ZMod 2 := if x ∈ U then 1 else 0

/-- The boundary vector `∂U`: edge `e` has coordinate `[e.1 ∈ U] + [e.2 ∈ U]`. -/
def cutVec (U : Finset (Fin G.numV)) : EVec G :=
  fun e => ind U (G.endpoints e).1 + ind U (G.endpoints e).2

/-- The charge parity `∑_{v ∈ U} χ(v) ∈ 𝔽₂`. -/
def chargePar (χ : Fin G.numV → Bool) (U : Finset (Fin G.numV)) : ZMod 2 :=
  ∑ v, ind U v * boolPar (χ v)

variable {G}

/-- Indicators are additive under symmetric difference. -/
theorem ind_symmDiff {α : Type} [DecidableEq α] (U W : Finset α) (x : α) :
    ind (symmDiff U W) x = ind U x + ind W x := by
  unfold ind
  by_cases hU : x ∈ U <;> by_cases hW : x ∈ W <;>
    simp [Finset.mem_symmDiff, hU, hW, zmod2_one_add_one]

/-- Indicator of the complement is `1 + ind`. -/
theorem ind_compl {α : Type} [DecidableEq α] [Fintype α] (U : Finset α) (x : α) :
    ind Uᶜ x = 1 + ind U x := by
  unfold ind
  by_cases hU : x ∈ U <;> simp [hU, zmod2_one_add_one]

/-- `∂(U △ W) = ∂U + ∂W`. -/
theorem cutVec_symmDiff (U W : Finset (Fin G.numV)) :
    cutVec G (symmDiff U W) = cutVec G U + cutVec G W := by
  funext e
  simp only [cutVec, ind_symmDiff, Pi.add_apply]
  ring

/-- `χ(U △ W) = χ(U) + χ(W)`. -/
theorem chargePar_symmDiff (χ : Fin G.numV → Bool) (U W : Finset (Fin G.numV)) :
    chargePar G χ (symmDiff U W) = chargePar G χ U + chargePar G χ W := by
  simp only [chargePar, ind_symmDiff, add_mul, Finset.sum_add_distrib]

/-- `∂∅ = 0`. -/
@[simp] theorem cutVec_empty : cutVec G ∅ = 0 := by
  funext e; simp [cutVec, ind]

/-- `χ(∅) = 0`. -/
@[simp] theorem chargePar_empty (χ : Fin G.numV → Bool) : chargePar G χ ∅ = 0 := by
  simp [chargePar, ind]

/-- `∂(Uᶜ) = ∂U`. -/
theorem cutVec_compl (U : Finset (Fin G.numV)) : cutVec G Uᶜ = cutVec G U := by
  funext e
  simp only [cutVec, ind_compl]
  have h := zmod2_one_add_one
  linear_combination h

/-- `χ(Uᶜ) = χ(U) + χ(V)`. -/
theorem chargePar_compl (χ : Fin G.numV → Bool) (U : Finset (Fin G.numV)) :
    chargePar G χ Uᶜ = chargePar G χ U + chargePar G χ Finset.univ := by
  simp only [chargePar, ind_compl, add_mul, one_mul, Finset.sum_add_distrib]
  have : ∀ v, ind (Finset.univ : Finset (Fin G.numV)) v = 1 := fun v => by simp [ind]
  simp only [this, one_mul]
  ring

/-- `χ(V)` is the total charge of `G`. -/
theorem chargePar_univ (χ : Fin G.numV → Bool) :
    chargePar G χ Finset.univ = boolPar (totalCharge G χ) := by
  have hgen : ∀ L : List (Fin G.numV), L.Nodup →
      (∑ v ∈ L.toFinset, boolPar (χ v)) = boolPar (xorList χ L) := by
    intro L hL
    induction L with
    | nil => simp [xorList, boolPar]
    | cons x xs ih =>
        have hx : x ∉ xs := (List.nodup_cons.mp hL).1
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx),
          ih (List.nodup_cons.mp hL).2]
        change _ = boolPar (xor (χ x) (xorList χ xs))
        cases χ x <;> cases xorList χ xs <;> simp [boolPar, zmod2_one_add_one]
  have h := hgen (List.finRange G.numV) (List.nodup_finRange _)
  rw [List.toFinset_finRange] at h
  simp only [chargePar, totalCharge, ind, Finset.mem_univ, ↓reduceIte, one_mul]
  exact h

/-- Membership in `incEdges`. -/
theorem mem_incEdges_iff (v : Fin G.numV) (e : Fin G.numE) :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp [incEdges]

/-- The boundary of a single vertex is the indicator of its incident edges. -/
theorem cutVec_singleton (v : Fin G.numV) (e : Fin G.numE) :
    cutVec G {v} e = if e ∈ incEdges G v then 1 else 0 := by
  have hne := G.no_self_loop e
  simp only [cutVec, ind, Finset.mem_singleton, mem_incEdges_iff]
  by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- The charge parity of a single vertex is its charge. -/
theorem chargePar_singleton (χ : Fin G.numV → Bool) (v : Fin G.numV) :
    chargePar G χ {v} = boolPar (χ v) := by
  simp only [chargePar, ind, Finset.mem_singleton]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- The weight of `∂{v}` is at most the degree of `v`. -/
theorem zmodWt_cutVec_singleton_le (v : Fin G.numV) :
    zmodWt (cutVec G {v}) ≤ (incEdges G v).length := by
  unfold zmodWt
  have hsub : (Finset.univ.filter fun e => cutVec G {v} e ≠ 0) ⊆ (incEdges G v).toFinset := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rw [cutVec_singleton] at h
    by_cases hm : e ∈ incEdges G v
    · exact List.mem_toFinset.mpr hm
    · simp [hm] at h
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)

/-- **Connectivity and empty boundary:** on a connected graph, `∂U = 0` forces `U = ∅` or
`U = V`. -/
theorem eq_empty_or_univ_of_cutVec_eq_zero (hconn : IsConnected G) (U : Finset (Fin G.numV))
    (hU : cutVec G U = 0) : U = ∅ ∨ U = Finset.univ := by
  by_cases hne : U = ∅
  · exact Or.inl hne
  · right
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hstep : ∀ e : Fin G.numE, ((G.endpoints e).1 ∈ U ↔ (G.endpoints e).2 ∈ U) := by
      intro e
      have he := congrFun hU e
      simp only [cutVec, ind, Pi.zero_apply] at he
      by_cases h1 : (G.endpoints e).1 ∈ U <;> by_cases h2 : (G.endpoints e).2 ∈ U <;>
        simp [h1, h2] at he ⊢
    have hwalk : ∀ a b : Fin G.numV, Walk G a b → a ∈ U → b ∈ U := by
      intro a b hw
      induction hw with
      | nil _ => exact id
      | @step x mid y e he _ ih =>
          intro hx
          apply ih
          rcases he with he | he
          · have := (hstep e).mp; rw [he] at this; exact this hx
          · have := (hstep e).mpr; rw [he] at this; exact this hx
    ext w
    simp only [Finset.mem_univ, iff_true]
    exact hwalk u w (hconn u w) hu

end CutSpace

/-! ## Section 4: The Small-Set Coset Relation and Canonical Representatives -/

section Coset

variable {G : TseitinGraph} {χ : Fin G.numV → Bool}

variable (χ) in
/-- `CosetRel χ u w a`: the edge vectors `u` and `w` differ by the boundary `∂U` of a vertex set
`U` with `|U| ≤ |V| / 3` whose charge parity is `a`. Modulo the vertex equations this says
`Z^u = (-1)^a Z^w`. -/
def CosetRel (u w : EVec G) (a : ZMod 2) : Prop :=
  ∃ U : Finset (Fin G.numV), U.card ≤ G.numV / 3 ∧ cutVec G U = u + w ∧ chargePar G χ U = a

/-- Hypotheses of Grigoriev's argument at degree `d`: `G` is connected with at least `3`
vertices, every vertex set of size strictly between `|V| / 3` and `2|V| / 3` has edge boundary
at least `E`, and `2d < E`. -/
structure GrigorievHyp (G : TseitinGraph) (E d : Nat) : Prop where
  conn : IsConnected G
  three_le : 3 ≤ G.numV
  expansion : ∀ U : Finset (Fin G.numV), G.numV / 3 < U.card → U.card ≤ 2 * G.numV / 3 →
    E ≤ zmodWt (cutVec G U)
  two_d_lt : 2 * d < E

/-- **Edge expanders satisfy `GrigorievHyp`.** If `G` is connected with `|V| ≥ 3` and every
vertex set `U` with `|U| ≤ |V| / 2` has `c · |U| ≤ |∂U|` (a `c`-edge expander), then
`GrigorievHyp G (c · (|V| / 3)) d` holds whenever `2d < c · (|V| / 3)`: a middle-sized set or its
complement has at most `|V| / 2` and at least `|V| / 3` vertices, and both have the same
boundary. -/
theorem grigorievHyp_of_edgeExpander (hconn : IsConnected G) (h3 : 3 ≤ G.numV) (c : Nat)
    (hexp : ∀ U : Finset (Fin G.numV), U.card ≤ G.numV / 2 → c * U.card ≤ zmodWt (cutVec G U))
    (d : Nat) (hd : 2 * d < c * (G.numV / 3)) : GrigorievHyp G (c * (G.numV / 3)) d where
  conn := hconn
  three_le := h3
  expansion U hlo hhi := by
    by_cases hhalf : U.card ≤ G.numV / 2
    · exact le_trans (Nat.mul_le_mul_left c (by omega)) (hexp U hhalf)
    · have hc : Uᶜ.card = G.numV - U.card := by rw [Finset.card_compl, Fintype.card_fin]
      have h := hexp Uᶜ (by omega)
      rw [cutVec_compl] at h
      exact le_trans (Nat.mul_le_mul_left c (by omega)) h
  two_d_lt := hd

/-- `u + u = 0` for edge vectors. -/
theorem evec_add_self (u : EVec G) : u + u = 0 := by
  funext e; exact zmod2_add_self (u e)

/-- `|U △ W| ≤ |U| + |W|`. -/
theorem card_symmDiff_le_add {α : Type} [DecidableEq α] (U W : Finset α) :
    (symmDiff U W).card ≤ U.card + W.card := by
  refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le U W)
  rcases Finset.mem_symmDiff.mp hx with h | h
  · exact Finset.mem_union_left _ h.1
  · exact Finset.mem_union_right _ h.1

/-- Reflexivity of `CosetRel` with sign `0`. -/
theorem cosetRel_refl (u : EVec G) : CosetRel χ u u 0 :=
  ⟨∅, Nat.zero_le _, by rw [cutVec_empty, evec_add_self], chargePar_empty χ⟩

/-- Symmetry of `CosetRel`. -/
theorem cosetRel_symm {u w : EVec G} {a : ZMod 2} (h : CosetRel χ u w a) : CosetRel χ w u a := by
  obtain ⟨U, h1, h2, h3⟩ := h
  exact ⟨U, h1, by rw [h2, add_comm], h3⟩

/-- `CosetRel` is invariant under a common translation `x`. -/
theorem cosetRel_shift {u w : EVec G} {a : ZMod 2} (x : EVec G) (h : CosetRel χ u w a) :
    CosetRel χ (x + u) (x + w) a := by
  obtain ⟨U, h1, h2, h3⟩ := h
  refine ⟨U, h1, ?_, h3⟩
  rw [h2]
  funext e
  simp only [Pi.add_apply]
  linear_combination -(zmod2_add_self (x e))

/-- **Transitivity on low-weight vectors.** Under `GrigorievHyp`, if `u ~ w` with sign `a` and
`w ~ z` with sign `b`, and `u` and `z` have weight at most `d`, then `u ~ z` with sign `a + b`:
the set `U △ W` has boundary `u + z` of weight `≤ 2d < E`, so it cannot be of middle size and is
therefore small. -/
theorem cosetRel_trans {E d : Nat} (hyp : GrigorievHyp G E d) {u w z : EVec G} {a b : ZMod 2}
    (huw : CosetRel χ u w a) (hwz : CosetRel χ w z b) (hu : zmodWt u ≤ d) (hz : zmodWt z ≤ d) :
    CosetRel χ u z (a + b) := by
  obtain ⟨U, hU, hcU, hpU⟩ := huw
  obtain ⟨W, hW, hcW, hpW⟩ := hwz
  have hcut : cutVec G (symmDiff U W) = u + z := by
    rw [cutVec_symmDiff, hcU, hcW]
    funext e
    simp only [Pi.add_apply]
    linear_combination zmod2_add_self (w e)
  refine ⟨symmDiff U W, ?_, hcut, by rw [chargePar_symmDiff, hpU, hpW]⟩
  have hcard := card_symmDiff_le_add U W
  by_contra hgt
  have hgt' : G.numV / 3 < (symmDiff U W).card := Nat.lt_of_not_le hgt
  have hle : (symmDiff U W).card ≤ 2 * G.numV / 3 := by omega
  have hexp := hyp.expansion _ hgt' hle
  rw [hcut] at hexp
  have hadd := zmodWt_add_le u z
  have hd := hyp.two_d_lt
  omega

/-- **Uniqueness of signs.** Under `GrigorievHyp`, if `u ~ w` with signs `a` and `b`, then
`a = b`: the two small witnesses have equal boundaries, so by connectivity they coincide. -/
theorem cosetRel_unique {E d : Nat} (hyp : GrigorievHyp G E d) {u w : EVec G} {a b : ZMod 2}
    (h1 : CosetRel χ u w a) (h2 : CosetRel χ u w b) : a = b := by
  obtain ⟨U, hU, hcU, rfl⟩ := h1
  obtain ⟨W, hW, hcW, rfl⟩ := h2
  have hzero : cutVec G (symmDiff U W) = 0 := by
    rw [cutVec_symmDiff, hcU, hcW, evec_add_self]
  rcases eq_empty_or_univ_of_cutVec_eq_zero hyp.conn _ hzero with h | h
  · have hUW : U = W := symmDiff_eq_bot.mp (h.trans Finset.bot_eq_empty.symm)
    rw [hUW]
  · exfalso
    have hcard := card_symmDiff_le_add U W
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    have h3 := hyp.three_le
    omega

/-- Every vertex boundary relates `u` to `∂{v} + u` with sign `χ(v)`. -/
theorem cosetRel_vertex {E d : Nat} (hyp : GrigorievHyp G E d) (u : EVec G) (v : Fin G.numV) :
    CosetRel χ u (cutVec G {v} + u) (boolPar (χ v)) := by
  refine ⟨{v}, ?_, ?_, chargePar_singleton χ v⟩
  · rw [Finset.card_singleton]; have h3 := hyp.three_le; omega
  · funext e
    simp only [Pi.add_apply]
    linear_combination -(zmod2_add_self (u e))

variable (χ) in
/-- `InCls χ d u w`: `w` has weight at most `d` and lies in the coset of `u`. -/
def InCls (d : Nat) (u w : EVec G) : Prop := zmodWt w ≤ d ∧ ∃ a, CosetRel χ u w a

variable (χ) in
/-- A minimum-weight representative `ρ(u)` of the low-weight coset of `u`. -/
noncomputable def cosetRep (d : Nat) (u : EVec G) : EVec G :=
  Classical.epsilon fun w => InCls χ d u w ∧ ∀ w', InCls χ d u w' → zmodWt w ≤ zmodWt w'

variable (χ) in
/-- The sign `σ(u)` relating `u` to its representative `ρ(u)`. -/
noncomputable def cosetSign (d : Nat) (u : EVec G) : ZMod 2 :=
  Classical.epsilon fun a => CosetRel χ u (cosetRep χ d u) a

/-- A minimum-weight member of the coset exists whenever `u` itself has weight at most `d`. -/
theorem exists_min_inCls {d : Nat} {u : EVec G} (hu : zmodWt u ≤ d) :
    ∃ w, InCls χ d u w ∧ ∀ w', InCls χ d u w' → zmodWt w ≤ zmodWt w' := by
  classical
  have hex : ∃ k, ∃ w, InCls χ d u w ∧ zmodWt w = k := ⟨_, u, ⟨hu, 0, cosetRel_refl u⟩, rfl⟩
  obtain ⟨w, hw, hwk⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hwk]
  exact Nat.find_min' hex ⟨w', hw', rfl⟩

/-- Specification of `cosetRep`. -/
theorem cosetRep_spec {d : Nat} {u : EVec G} (hu : zmodWt u ≤ d) :
    InCls χ d u (cosetRep χ d u) ∧ ∀ w', InCls χ d u w' → zmodWt (cosetRep χ d u) ≤ zmodWt w' :=
  Classical.epsilon_spec (exists_min_inCls hu)

/-- The representative is no heavier than `u`. -/
theorem cosetRep_wt_le {d : Nat} {u : EVec G} (hu : zmodWt u ≤ d) :
    zmodWt (cosetRep χ d u) ≤ zmodWt u :=
  (cosetRep_spec hu).2 u ⟨hu, 0, cosetRel_refl u⟩

/-- Specification of `cosetSign`: `u ~ ρ(u)` with sign `σ(u)`. -/
theorem cosetSign_spec {d : Nat} {u : EVec G} (hu : zmodWt u ≤ d) :
    CosetRel χ u (cosetRep χ d u) (cosetSign χ d u) :=
  Classical.epsilon_spec (cosetRep_spec hu).1.2

/-- Related low-weight vectors have the same low-weight coset. -/
theorem inCls_iff_of_rel {E d : Nat} (hyp : GrigorievHyp G E d) {u u' : EVec G} {a : ZMod 2}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRel χ u u' a) (w : EVec G) :
    InCls χ d u w ↔ InCls χ d u' w :=
  ⟨fun ⟨hw, b, hb⟩ => ⟨hw, a + b, cosetRel_trans hyp (cosetRel_symm h) hb hu' hw⟩,
    fun ⟨hw, b, hb⟩ => ⟨hw, a + b, cosetRel_trans hyp h hb hu hw⟩⟩

/-- Related low-weight vectors have the same representative. -/
theorem cosetRep_eq_of_rel {E d : Nat} (hyp : GrigorievHyp G E d) {u u' : EVec G} {a : ZMod 2}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRel χ u u' a) :
    cosetRep χ d u = cosetRep χ d u' := by
  have hP : (fun w => InCls χ d u w ∧ ∀ w', InCls χ d u w' → zmodWt w ≤ zmodWt w') =
      (fun w => InCls χ d u' w ∧ ∀ w', InCls χ d u' w' → zmodWt w ≤ zmodWt w') := by
    funext w
    simp only [inCls_iff_of_rel hyp hu hu' h]
  unfold cosetRep
  rw [hP]

/-- Signs compose along the relation: `u ~ u'` with sign `a` gives `σ(u') = a + σ(u)`. -/
theorem cosetSign_of_rel {E d : Nat} (hyp : GrigorievHyp G E d) {u u' : EVec G} {a : ZMod 2}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRel χ u u' a) :
    cosetSign χ d u' = a + cosetSign χ d u := by
  have hrep := cosetRep_eq_of_rel hyp hu hu' h
  have h1 : CosetRel χ u' (cosetRep χ d u) (a + cosetSign χ d u) :=
    cosetRel_trans hyp (cosetRel_symm h) (cosetSign_spec hu) hu'
      (le_trans (cosetRep_wt_le hu) hu)
  have h2 := cosetSign_spec (χ := χ) hu'
  rw [← hrep] at h2
  exact cosetRel_unique hyp h2 h1

/-- The representative of `0` is `0`. -/
theorem cosetRep_zero (d : Nat) : cosetRep χ d (0 : EVec G) = 0 := by
  have h := cosetRep_wt_le (χ := χ) (d := d) (u := (0 : EVec G)) (by simp)
  simp only [PNP.ExpanderCosetROperatorCore.zmodWt_zero, Nat.le_zero] at h
  exact zmodWt_eq_zero_iff.mp h

/-- The sign of `0` is `0`. -/
theorem cosetSign_zero {E d : Nat} (hyp : GrigorievHyp G E d) :
    cosetSign χ d (0 : EVec G) = 0 := by
  have h := cosetSign_spec (χ := χ) (d := d) (u := (0 : EVec G)) (by simp)
  rw [cosetRep_zero] at h
  exact cosetRel_unique hyp h (cosetRel_refl 0)

/-- A low-weight vector is related to `0` iff its representative is `0`. -/
theorem cosetRep_eq_zero_iff {E d : Nat} (hyp : GrigorievHyp G E d) {u : EVec G}
    (hu : zmodWt u ≤ d) : cosetRep χ d u = 0 ↔ ∃ a, CosetRel χ u 0 a := by
  constructor
  · intro h
    exact ⟨cosetSign χ d u, h ▸ cosetSign_spec hu⟩
  · rintro ⟨a, ha⟩
    rw [cosetRep_eq_of_rel hyp hu (by simp) ha, cosetRep_zero]

end Coset

/-! ## Section 5: Grigoriev's Coset Operator on the Group Algebra `F[𝔽₂^E]` -/

section Operator

variable (F : Type) [Field F] {G : TseitinGraph} (χ : Fin G.numV → Bool) (d : Nat)

/-- Image of the character `Z^u` under Grigoriev's operator: `(-1)^{σ(u)} Z^{ρ(u)}` when `u` has
weight at most `d`, and `0` otherwise. -/
noncomputable def cosetImage (u : EVec G) : ZModGroupAlg F 2 G.numE :=
  if zmodWt u ≤ d then parSign F (cosetSign χ d u) • basis (cosetRep χ d u) else 0

variable (G) in
/-- **Grigoriev's coset operator** `R : F[𝔽₂^E] → F[𝔽₂^E]`, the linear extension of
`cosetImage`. -/
noncomputable def grigorievR : ZModGroupAlg F 2 G.numE →ₗ[F] ZModGroupAlg F 2 G.numE where
  toFun g := ∑ u, g.coeff u • cosetImage F χ d u
  map_add' g h := by simp only [coeff_add, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp only [coeff_smul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Left multiplication by a character, as an `F`-linear map. -/
noncomputable def mulBasis (x : EVec G) : ZModGroupAlg F 2 G.numE →ₗ[F] ZModGroupAlg F 2 G.numE where
  toFun g := basis x * g
  map_add' g h := mul_add (basis x) g h
  map_smul' c g := mul_smul_comm_alg c (basis x) g

variable {F χ d}

/-- `R(Z^u) = cosetImage u`. -/
theorem grigorievR_basis (u : EVec G) :
    grigorievR F G χ d (basis u) = cosetImage F χ d u := by
  change (∑ w, (basis u : ZModGroupAlg F 2 G.numE).coeff w • cosetImage F χ d w) = _
  simp only [coeff_basis, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Character expansion of a product: `Z^x * g = ∑_u g_u Z^{x + u}`. -/
theorem basis_mul_eq_sum (x : EVec G) (g : ZModGroupAlg F 2 G.numE) :
    basis x * g = ∑ u, g.coeff u • (basis (x + u) : ZModGroupAlg F 2 G.numE) := by
  conv_lhs => rw [as_sum_basis g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_smul_comm_alg, basis_mul_basis]

/-- `R(Z^x * g) = ∑_u g_u cosetImage(x + u)`. -/
theorem grigorievR_basis_mul (x : EVec G) (g : ZModGroupAlg F 2 G.numE) :
    grigorievR F G χ d (basis x * g) = ∑ u, g.coeff u • cosetImage F χ d (x + u) := by
  rw [basis_mul_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, grigorievR_basis]

/-- `R(c • 1 * g) = c • R(g)`. -/
theorem grigorievR_ofScalar_mul (c : F) (g : ZModGroupAlg F 2 G.numE) :
    grigorievR F G χ d (ofScalar F 2 G.numE c * g) = c • grigorievR F G χ d g := by
  rw [ofScalar_mul_eq_smul, map_smul]

/-- **Coset law for `cosetImage`.** Related low-weight vectors have proportional images:
`u ~ u'` with sign `a` gives `cosetImage u' = (-1)^a cosetImage u`. -/
theorem cosetImage_of_rel {E : Nat} (hyp : GrigorievHyp G E d) {u u' : EVec G} {a : ZMod 2}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRel χ u u' a) :
    cosetImage F χ d u' = parSign F a • cosetImage F χ d u := by
  unfold cosetImage
  simp only [hu, hu', ↓reduceIte]
  rw [cosetRep_eq_of_rel hyp hu hu' h, cosetSign_of_rel hyp hu hu' h,
    parSign_add, smul_smul]

/-- `cosetImage u = (-1)^{σ(u)} Z^{ρ(u)}` for low-weight `u`. -/
theorem cosetImage_of_le {u : EVec G} (hu : zmodWt u ≤ d) :
    cosetImage F χ d u = parSign F (cosetSign χ d u) • basis (cosetRep χ d u) := by
  unfold cosetImage; simp only [hu, ↓reduceIte]

/-- **`R` fixes `1`.** -/
theorem grigorievR_one {E : Nat} (hyp : GrigorievHyp G E d) :
    grigorievR F G χ d (1 : ZModGroupAlg F 2 G.numE) = 1 := by
  rw [← PNP.ExpanderCosetROperatorCore.ZModGroupAlg.basis_zero, grigorievR_basis,
    cosetImage_of_le (by simp), cosetRep_zero, cosetSign_zero hyp, parSign_zero, one_smul]

/-- **Commutation with characters of weight one.** For `g` supported in weight `≤ D` with
`D + 1 ≤ d`, `R(Z^{e_i} g) = R(Z^{e_i} R(g))`. -/
theorem grigorievR_mul_unit_eq {E : Nat} (hyp : GrigorievHyp G E d) (i : Fin G.numE) {D : Nat}
    (hD : D + 1 ≤ d) (g : ZModGroupAlg F 2 G.numE) (hg : algSupportWtLe D g) :
    grigorievR F G χ d (basis (zmodUnitVec i 1) * g) =
      grigorievR F G χ d (basis (zmodUnitVec i 1) * grigorievR F G χ d g) := by
  set x : EVec G := zmodUnitVec i 1
  have hx : zmodWt x ≤ 1 := zmodWt_unitVec_le i 1
  rw [grigorievR_basis_mul]
  change _ = grigorievR F G χ d (mulBasis F x (∑ u, g.coeff u • cosetImage F χ d u))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul]
  by_cases hgu : g.coeff u = 0
  · rw [hgu, zero_smul, zero_smul]
  · congr 1
    have hu : zmodWt u ≤ D := hg u hgu
    have hud : zmodWt u ≤ d := by omega
    have hr := cosetRep_wt_le (χ := χ) hud
    change _ = grigorievR F G χ d (basis x * cosetImage F χ d u)
    rw [cosetImage_of_le hud, mul_smul_comm_alg, map_smul, basis_mul_basis, grigorievR_basis]
    have hrel : CosetRel χ (x + cosetRep χ d u) (x + u) (cosetSign χ d u) :=
      cosetRel_shift x (cosetRel_symm (cosetSign_spec hud))
    have h1 := zmodWt_add_le x (cosetRep χ d u)
    have h2 := zmodWt_add_le x u
    exact cosetImage_of_rel hyp (by omega) (by omega) hrel

/-- **Degree step of the `R`-operator method.** If `R(g) = 0` and `g` has weight `≤ D` with
`D + 1 ≤ d`, then `R(Z^{e_i} g) = 0`. -/
theorem grigorievR_mul_unit_of_zero {E : Nat} (hyp : GrigorievHyp G E d) (i : Fin G.numE)
    {D : Nat} (hD : D + 1 ≤ d) (g : ZModGroupAlg F 2 G.numE) (hg : algSupportWtLe D g)
    (hR : grigorievR F G χ d g = 0) :
    grigorievR F G χ d (basis (zmodUnitVec i 1) * g) = 0 := by
  rw [grigorievR_mul_unit_eq hyp i hD g hg, hR, mul_zero, map_zero]

/-- **Vertex absorption law.** If every character `Z^w` in the support of `g` satisfies
`wt(w) ≤ d` and `wt(∂{v} + w) ≤ d`, then `R(Z^{∂{v}} g) = (-1)^{χ(v)} R(g)`. -/
theorem grigorievR_vertex_shift {E : Nat} (hyp : GrigorievHyp G E d) (v : Fin G.numV)
    (g : ZModGroupAlg F 2 G.numE)
    (hg : ∀ w, g.coeff w ≠ 0 → zmodWt w ≤ d ∧ zmodWt (cutVec G {v} + w) ≤ d) :
    grigorievR F G χ d (basis (cutVec G {v}) * g) =
      parSign F (boolPar (χ v)) • grigorievR F G χ d g := by
  rw [grigorievR_basis_mul]
  change _ = parSign F (boolPar (χ v)) • ∑ u, g.coeff u • cosetImage F χ d u
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hgu : g.coeff u = 0
  · rw [hgu, zero_smul, zero_smul, smul_zero]
  · obtain ⟨h1, h2⟩ := hg u hgu
    rw [cosetImage_of_rel hyp h1 h2 (cosetRel_vertex hyp u v), smul_comm]

end Operator

/-! ## Section 6: Fourier and Boolean Evaluation into `F[𝔽₂^E]` -/

section Evaluation

variable (F : Type) [Field F]

/-- The weight-one character `Z^{e}` attached to the variable `y_e`. -/
noncomputable def unitZ (m : Nat) (e : Fin m) : ZModGroupAlg F 2 m := basis (zmodUnitVec e 1)

/-- The idempotent `(1 - Z^{e}) / 2` attached to the Boolean variable `x_e`. -/
noncomputable def boolGen (m : Nat) (e : Fin m) : ZModGroupAlg F 2 m :=
  ofScalar F 2 m (2 : F)⁻¹ * (1 - unitZ F m e)

/-- Fourier evaluation `y_e ↦ Z^{e}`; it kills every `y_e² - 1`. -/
noncomputable def fourierEval (m : Nat) : MvPolynomial (Fin m) F →+* ZModGroupAlg F 2 m :=
  MvPolynomial.eval₂Hom (ofScalar F 2 m) (unitZ F m)

/-- Boolean evaluation `x_e ↦ (1 - Z^{e}) / 2`; it kills every `x_e² - x_e` when `2 ≠ 0`. -/
noncomputable def boolEval (m : Nat) : MvPolynomial (Fin m) F →+* ZModGroupAlg F 2 m :=
  MvPolynomial.eval₂Hom (ofScalar F 2 m) (boolGen F m)

variable {F}

/-- `Z^{e} Z^{e} = 1`. -/
theorem unitZ_mul_self {m : Nat} (e : Fin m) : unitZ F m e * unitZ F m e = 1 := by
  unfold unitZ
  rw [basis_mul_basis]
  have h0 : zmodUnitVec e (1 : ZMod 2) + zmodUnitVec e 1 = 0 := by
    funext j; exact zmod2_add_self _
  rw [h0, PNP.ExpanderCosetROperatorCore.ZModGroupAlg.basis_zero]

/-- `2 · (1/2) = 1` inside the group algebra. -/
theorem two_mul_ofScalar_inv_two {m : Nat} (h2 : (2 : F) ≠ 0) :
    (2 : ZModGroupAlg F 2 m) * ofScalar F 2 m (2 : F)⁻¹ = 1 := by
  rw [show (2 : ZModGroupAlg F 2 m) = ofScalar F 2 m 2 from (map_ofNat _ 2).symm, ← map_mul,
    mul_inv_cancel₀ h2, map_one]

/-- The weight-one character has support weight `≤ 1`. -/
theorem algSupportWtLe_unitZ {m : Nat} (e : Fin m) : algSupportWtLe 1 (unitZ F m e) :=
  PNP.ExpanderCosetROperatorCore.ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le e 1)

/-- The Boolean generator has support weight `≤ 1`. -/
theorem algSupportWtLe_boolGen {m : Nat} (e : Fin m) : algSupportWtLe 1 (boolGen F m e) := by
  unfold boolGen
  have h := PNP.ExpanderCosetROperatorCore.ZModGroupAlg.algSupportWtLe_mul
    (PNP.ExpanderCosetROperatorCore.ZModGroupAlg.algSupportWtLe_ofScalar 0 (2 : F)⁻¹)
    (PNP.ExpanderCosetROperatorCore.ZModGroupAlg.algSupportWtLe_sub
      (PNP.ExpanderCosetROperatorCore.ZModGroupAlg.algSupportWtLe_one 1) (algSupportWtLe_unitZ e))
  simpa using h

/-- Fourier evaluation kills the edge equation `y_e² - 1`. -/
theorem fourierEval_edge {m : Nat} (e : Fin m) :
    fourierEval F m (MvPolynomial.X e ^ 2 - 1) = 0 := by
  rw [map_sub, map_pow, map_one]
  simp only [fourierEval, MvPolynomial.eval₂Hom_X']
  rw [pow_two, unitZ_mul_self, sub_self]

/-- Boolean evaluation kills the Boolean axiom `x_e² - x_e` when `2 ≠ 0`. -/
theorem boolEval_boolAxiom (h2 : (2 : F) ≠ 0) {m : Nat} (e : Fin m) :
    boolEval F m (MvPolynomial.X e ^ 2 - MvPolynomial.X e) = 0 := by
  simp only [boolEval, map_sub, map_pow, MvPolynomial.eval₂Hom_X', boolGen]
  have hZ := unitZ_mul_self (F := F) e
  have hh := two_mul_ofScalar_inv_two (F := F) (m := m) h2
  linear_combination (ofScalar F 2 m (2 : F)⁻¹) ^ 2 * hZ +
    (1 - unitZ F m e) * ofScalar F 2 m (2 : F)⁻¹ * hh

/-- Boolean evaluation sends `1 - 2 x_e` to the character `Z^{e}`. -/
theorem boolEval_one_sub_two_X (h2 : (2 : F) ≠ 0) {m : Nat} (e : Fin m) :
    boolEval F m (1 - 2 * MvPolynomial.X e) = unitZ F m e := by
  simp only [boolEval, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.eval₂Hom_X', boolGen]
  have hh := two_mul_ofScalar_inv_two (F := F) (m := m) h2
  linear_combination (unitZ F m e - 1) * hh

/-- `boolEval ∘ toBoolHom = fourierEval` when `2 ≠ 0`. -/
theorem boolEval_toBoolHom (h2 : (2 : F) ≠ 0) {m : Nat} (p : MvPolynomial (Fin m) F) :
    boolEval F m (toBoolHom F m p) = fourierEval F m p := by
  have hext : (boolEval F m).comp (toBoolHom F m).toRingHom = fourierEval F m := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [boolEval, fourierEval, toBoolHom]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toBoolHom,
        MvPolynomial.aeval_X, fourierEval, MvPolynomial.eval₂Hom_X']
      exact boolEval_one_sub_two_X h2 i
  exact congrArg (fun f => f p) hext

/-- A product of characters is the character of the sum. -/
theorem list_prod_basis {m : Nat} {α : Type} (f : α → (Fin m → ZMod 2)) (L : List α) :
    (L.map fun e => (basis (f e) : ZModGroupAlg F 2 m)).prod = basis (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.prod_cons, ih, basis_mul_basis, List.map_cons,
      List.sum_cons]

/-- A sum of distinct unit vectors evaluates to the indicator of the list. -/
theorem list_sum_unitVec_apply {m : Nat} (L : List (Fin m)) (hL : L.Nodup) (j : Fin m) :
    (L.map fun e => (zmodUnitVec e (1 : ZMod 2))).sum j = if j ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hL).1
      rw [List.map_cons, List.sum_cons, Pi.add_apply, ih (List.nodup_cons.mp hL).2]
      by_cases hj : j = x
      · subst hj; simp [zmodUnitVec, hx]
      · simp [zmodUnitVec, hj]

/-- `incEdges G v` has no duplicates. -/
theorem incEdges_nodup' (G : TseitinGraph) (v : Fin G.numV) : (incEdges G v).Nodup :=
  (List.nodup_finRange _).filter _

/-- The sum of the unit vectors of the incident edges is `∂{v}`. -/
theorem incEdges_sum_unitVec (G : TseitinGraph) (v : Fin G.numV) :
    ((incEdges G v).map fun e => (zmodUnitVec e (1 : ZMod 2))).sum = cutVec G {v} := by
  funext j
  rw [list_sum_unitVec_apply _ (incEdges_nodup' G v), cutVec_singleton]

/-- Fourier evaluation of the vertex equation: `Z^{∂{v}} - (-1)^{χ(v)}`. -/
theorem fourierEval_fourierVertexPoly (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (v : Fin G.numV) :
    fourierEval F G.numE (fourierVertexPoly F G χ v) =
      basis (cutVec G {v}) - ofScalar F 2 G.numE (chargeSign F (χ v)) := by
  simp only [fourierVertexPoly, fourierEval, map_sub, map_list_prod, List.map_map,
    MvPolynomial.eval₂Hom_C]
  congr 1
  rw [← incEdges_sum_unitVec, ← list_prod_basis]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [unitZ]

/-- Boolean evaluation of the Boolean vertex equation equals Fourier evaluation of the Fourier
vertex equation. -/
theorem boolEval_boolVertexPoly (h2 : (2 : F) ≠ 0) (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (v : Fin G.numV) :
    boolEval F G.numE (boolVertexPoly F G χ v) = fourierEval F G.numE (fourierVertexPoly F G χ v) := by
  rw [← toBoolHom_fourierVertexPoly, boolEval_toBoolHom h2]

end Evaluation

/-! ## Section 7: Annihilation of Vertex Equations and Tseitin Clauses -/

section Annihilation

variable {F : Type} [Field F]

/-- `SuppIn S g`: every character in the support of `g` vanishes outside the edge set `S`. -/
def SuppIn {m : Nat} (S : Finset (Fin m)) (g : ZModGroupAlg F 2 m) : Prop :=
  ∀ w, g.coeff w ≠ 0 → ∀ e ∉ S, w e = 0

/-- A vector vanishing outside `S` has weight at most `|S|`. -/
theorem zmodWt_le_card_of_supp {m : Nat} {S : Finset (Fin m)} {w : Fin m → ZMod 2}
    (hw : ∀ e ∉ S, w e = 0) : zmodWt w ≤ S.card := by
  unfold zmodWt
  refine Finset.card_le_card fun e he => ?_
  by_contra hS
  exact (Finset.mem_filter.mp he).2 (hw e hS)

/-- `SuppIn` is monotone in the edge set. -/
theorem SuppIn.mono {m : Nat} {S T : Finset (Fin m)} (hST : S ⊆ T) {g : ZModGroupAlg F 2 m}
    (hg : SuppIn S g) : SuppIn T g :=
  fun w hw e he => hg w hw e (fun h => he (hST h))

/-- Scalars are supported anywhere. -/
theorem suppIn_ofScalar {m : Nat} (S : Finset (Fin m)) (c : F) :
    SuppIn S (ofScalar F 2 m c) := by
  intro w hw e _
  change (c • (1 : ZModGroupAlg F 2 m)).coeff w ≠ 0 at hw
  rw [coeff_smul, PNP.ExpanderCosetROperatorCore.ZModGroupAlg.coeff_one] at hw
  by_cases h0 : w = 0
  · rw [h0]; rfl
  · simp [h0] at hw

/-- `1` is supported anywhere. -/
theorem suppIn_one {m : Nat} (S : Finset (Fin m)) : SuppIn S (1 : ZModGroupAlg F 2 m) := by
  have h := suppIn_ofScalar (F := F) S 1
  rwa [map_one] at h

/-- `Z^{e}` is supported in any set containing `e`. -/
theorem suppIn_unitZ {m : Nat} {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    SuppIn S (unitZ F m e) := by
  intro w hw j hj
  unfold unitZ at hw
  rw [coeff_basis] at hw
  by_cases hwe : w = zmodUnitVec e 1
  · rw [hwe]
    have hje : j ≠ e := fun h => hj (h ▸ he)
    simp [zmodUnitVec, hje]
  · simp [hwe] at hw

/-- `SuppIn` is closed under subtraction. -/
theorem SuppIn.sub {m : Nat} {S : Finset (Fin m)} {a b : ZModGroupAlg F 2 m} (ha : SuppIn S a)
    (hb : SuppIn S b) : SuppIn S (a - b) := by
  intro w hw e he
  rw [PNP.ExpanderCosetROperatorCore.ZModGroupAlg.coeff_sub] at hw
  by_cases ha0 : a.coeff w = 0
  · rw [ha0, zero_sub, neg_ne_zero] at hw; exact hb w hw e he
  · exact ha w ha0 e he

/-- `SuppIn` is closed under convolution. -/
theorem SuppIn.mul {m : Nat} {S : Finset (Fin m)} {a b : ZModGroupAlg F 2 m} (ha : SuppIn S a)
    (hb : SuppIn S b) : SuppIn S (a * b) := by
  intro w hw e he
  rw [coeff_mul] at hw
  obtain ⟨u, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hu := ha u (left_ne_zero_of_mul hnz) e he
  have hv := hb (w - u) (right_ne_zero_of_mul hnz) e he
  have hwe : w e = u e + (w - u) e := by simp
  rw [hwe, hu, hv, add_zero]

/-- The Boolean generator `(1 - Z^{e}) / 2` is supported in any set containing `e`. -/
theorem suppIn_boolGen {m : Nat} {S : Finset (Fin m)} {e : Fin m} (he : e ∈ S) :
    SuppIn S (boolGen F m e) :=
  (suppIn_ofScalar S _).mul ((suppIn_one S).sub (suppIn_unitZ he))

/-- `Z^{e} (1 - Z^{e}) / 2 = -(1 - Z^{e}) / 2`. -/
theorem unitZ_mul_boolGen {m : Nat} (e : Fin m) :
    unitZ F m e * boolGen F m e = -boolGen F m e := by
  unfold boolGen
  have hZ := unitZ_mul_self (F := F) e
  linear_combination (-(ofScalar F 2 m (2 : F)⁻¹)) * hZ

/-- `Z^{e} (1 - (1 - Z^{e}) / 2) = 1 - (1 - Z^{e}) / 2` when `2 ≠ 0`. -/
theorem unitZ_mul_one_sub_boolGen (h2 : (2 : F) ≠ 0) {m : Nat} (e : Fin m) :
    unitZ F m e * (1 - boolGen F m e) = 1 - boolGen F m e := by
  unfold boolGen
  have hZ := unitZ_mul_self (F := F) e
  have hh := two_mul_ofScalar_inv_two (F := F) (m := m) h2
  linear_combination (ofScalar F 2 m (2 : F)⁻¹) * hZ + (1 - unitZ F m e) * hh

/-- Boolean evaluation of literal polynomials. -/
theorem boolEval_litPoly {m : Nat} (l : Lit m) :
    boolEval F m (litPoly F l) = if l.sign then 1 - boolGen F m l.var else boolGen F m l.var := by
  unfold litPoly
  split_ifs <;> simp [boolEval]

/-- **Parity antisymmetry of Tseitin clause polynomials.** For every clause `c` of the CNF
encoding of `⊕_{e ∈ vs} x_e = t`, the Boolean evaluation `P` of `clausePoly c` is supported on
`vs` and satisfies `Z^{∑_{e ∈ vs} e} P = -(-1)^t P`: `P` is the indicator of an assignment of the
wrong parity, on which the character `∏_{e ∈ vs} y_e` takes the value `-(-1)^t`. -/
theorem boolEval_clausePoly_antisymm (h2 : (2 : F) ≠ 0) {m : Nat} (vs : List (Fin m)) :
    ∀ (t : Bool) (c : Clause m), c ∈ parityClausesAux vs t →
      basis ((vs.map fun e => zmodUnitVec e (1 : ZMod 2)).sum) * boolEval F m (clausePoly F c) =
        -ofScalar F 2 m (chargeSign F t) * boolEval F m (clausePoly F c) ∧
      SuppIn vs.toFinset (boolEval F m (clausePoly F c)) := by
  induction vs with
  | nil =>
      intro t c hc
      cases t with
      | false => simp [parityClausesAux] at hc
      | true =>
          simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hc
          subst hc
          refine ⟨?_, ?_⟩
          · simp [clausePoly, chargeSign]
          · simpa [clausePoly] using suppIn_one (F := F) (∅ : Finset (Fin m))
  | cons v vs ih =>
      intro t c hc
      have hsum : ((v :: vs).map fun e => zmodUnitVec e (1 : ZMod 2)).sum =
          zmodUnitVec v 1 + (vs.map fun e => zmodUnitVec e (1 : ZMod 2)).sum := by
        rw [List.map_cons, List.sum_cons]
      have hsub : vs.toFinset ⊆ (v :: vs).toFinset := by
        intro x hx; rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem hx
      have hv : v ∈ (v :: vs).toFinset := by rw [List.toFinset_cons]; exact Finset.mem_insert_self _ _
      have hZ : (basis (zmodUnitVec v (1 : ZMod 2)) : ZModGroupAlg F 2 m) = unitZ F m v := rfl
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · obtain ⟨hanti, hsupp⟩ := ih (!t) c' hc'
        have hP : boolEval F m (clausePoly F (⟨v, false⟩ :: c')) =
            boolGen F m v * boolEval F m (clausePoly F c') := by
          simp only [clausePoly, List.map_cons, List.prod_cons, map_mul]
          rw [boolEval_litPoly]; rfl
        rw [hP, hsum, ← basis_mul_basis, hZ]
        have hneg : ofScalar F 2 m (chargeSign F (!t)) = -ofScalar F 2 m (chargeSign F t) := by
          cases t <;> simp [chargeSign]
        rw [hneg, neg_neg] at hanti
        refine ⟨?_, (suppIn_boolGen hv).mul (hsupp.mono hsub)⟩
        have hUB := unitZ_mul_boolGen (F := F) v
        linear_combination (unitZ F m v * boolGen F m v) * hanti +
          (ofScalar F 2 m (chargeSign F t) * boolEval F m (clausePoly F c')) * hUB
      · obtain ⟨hanti, hsupp⟩ := ih t c' hc'
        have hP : boolEval F m (clausePoly F (⟨v, true⟩ :: c')) =
            (1 - boolGen F m v) * boolEval F m (clausePoly F c') := by
          simp only [clausePoly, List.map_cons, List.prod_cons, map_mul]
          rw [boolEval_litPoly]; rfl
        rw [hP, hsum, ← basis_mul_basis, hZ]
        refine ⟨?_, ((suppIn_one _).sub (suppIn_boolGen hv)).mul (hsupp.mono hsub)⟩
        have hUB := unitZ_mul_one_sub_boolGen h2 (F := F) v
        linear_combination (unitZ F m v * (1 - boolGen F m v)) * hanti -
          (ofScalar F 2 m (chargeSign F t) * boolEval F m (clausePoly F c')) * hUB

variable {G : TseitinGraph} {χ : Fin G.numV → Bool} {d E : Nat}

-- Helper: `(2 * s) • x = 0` with `s ≠ 0` and `2 ≠ 0` forces `x = 0`.
private theorem eq_zero_of_two_smul {M : Type} [AddCommGroup M] [Module F M] (h2 : (2 : F) ≠ 0)
    {s : F} (hs : s ≠ 0) {x : M} (hx : s • x = -(s • x)) : x = 0 := by
  have h : (2 * s) • x = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [hx]
    exact neg_add_cancel _
  have hne : 2 * s ≠ 0 := mul_ne_zero h2 hs
  calc x = (2 * s)⁻¹ • (2 * s) • x := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = 0 := by rw [h, smul_zero]

/-- **`R` annihilates every Fourier vertex equation of degree `≤ d`.** -/
theorem grigorievR_fourierVertex (hyp : GrigorievHyp G E d) (v : Fin G.numV)
    (hv : (incEdges G v).length ≤ d) :
    grigorievR F G χ d (fourierEval F G.numE (fourierVertexPoly F G χ v)) = 0 := by
  rw [fourierEval_fourierVertexPoly, map_sub, ← mul_one (basis (cutVec G {v})),
    ← mul_one (ofScalar F 2 G.numE _), grigorievR_ofScalar_mul,
    grigorievR_vertex_shift hyp v 1 ?_, chargeSign_eq_parSign, sub_self]
  intro w hw
  rw [PNP.ExpanderCosetROperatorCore.ZModGroupAlg.coeff_one] at hw
  have hw0 : w = 0 := by by_contra h; simp [h] at hw
  subst hw0
  refine ⟨by simp, ?_⟩
  rw [add_zero]
  exact le_trans (zmodWt_cutVec_singleton_le v) hv

/-- **`R` annihilates every Boolean vertex equation of degree `≤ d`.** -/
theorem grigorievR_boolVertex (h2 : (2 : F) ≠ 0) (hyp : GrigorievHyp G E d) (v : Fin G.numV)
    (hv : (incEdges G v).length ≤ d) :
    grigorievR F G χ d (boolEval F G.numE (boolVertexPoly F G χ v)) = 0 := by
  rw [boolEval_boolVertexPoly h2]
  exact grigorievR_fourierVertex hyp v hv

/-- **`R` annihilates every clause of the Tseitin CNF at a vertex of degree `≤ d`.** -/
theorem grigorievR_boolEval_clausePoly (h2 : (2 : F) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) {c : Clause G.numE} (hc : c ∈ tseitinCNF G χ) :
    grigorievR F G χ d (boolEval F G.numE (clausePoly F c)) = 0 := by
  rw [tseitinCNF, List.mem_flatMap] at hc
  obtain ⟨v, _, hcv⟩ := hc
  obtain ⟨hanti, hsupp⟩ := boolEval_clausePoly_antisymm (F := F) h2 (incEdges G v) (χ v) c hcv
  rw [incEdges_sum_unitVec] at hanti
  set P := boolEval F G.numE (clausePoly F c)
  have hcard : (incEdges G v).toFinset.card ≤ d :=
    le_trans (List.toFinset_card_le _) (hΔ v)
  have hδ : ∀ e ∉ (incEdges G v).toFinset, cutVec G {v} e = 0 := by
    intro e he
    have hn : e ∉ incEdges G v := fun h => he (List.mem_toFinset.mpr h)
    simp [cutVec_singleton, hn]
  have hshift := grigorievR_vertex_shift (F := F) (χ := χ) hyp v P (fun w hw => by
    have hws := hsupp w hw
    refine ⟨le_trans (zmodWt_le_card_of_supp hws) hcard,
      le_trans (zmodWt_le_card_of_supp fun e he => ?_) hcard⟩
    rw [Pi.add_apply, hδ e he, hws e he, add_zero])
  rw [hanti, neg_mul, map_neg, grigorievR_ofScalar_mul, chargeSign_eq_parSign] at hshift
  exact eq_zero_of_two_smul h2 (parSign_ne_zero F _) hshift.symm

end Annihilation

/-! ## Section 8: Grigoriev's Functional and Its Well-Definedness -/

section Functional

variable (F : Type) [Field F] {G : TseitinGraph} (χ : Fin G.numV → Bool) (d : Nat)

variable (G) in
/-- **Grigoriev's functional** `L(g) = [Z^0] R(g)`: on characters of weight `≤ d` it returns
`(-1)^{χ(U)}` on `Z^{∂U}` for small `U` and `0` on all other characters. -/
noncomputable def grigorievFunctional (g : ZModGroupAlg F 2 G.numE) : F :=
  (grigorievR F G χ d g).coeff 0

variable {F χ d}

/-- `L(Z^{∂U}) = (-1)^{χ(U)}` for every small vertex set `U` with `wt(∂U) ≤ d`. -/
theorem grigorievFunctional_cut {E : Nat} (hyp : GrigorievHyp G E d) (U : Finset (Fin G.numV))
    (hU : U.card ≤ G.numV / 3) (hwt : zmodWt (cutVec G U) ≤ d) :
    grigorievFunctional F G χ d (basis (cutVec G U)) = parSign F (chargePar G χ U) := by
  have hrel : CosetRel χ 0 (cutVec G U) (chargePar G χ U) := ⟨U, hU, by rw [zero_add], rfl⟩
  unfold grigorievFunctional
  rw [grigorievR_basis, cosetImage_of_rel hyp (by simp) hwt hrel, cosetImage_of_le (by simp),
    cosetRep_zero, cosetSign_zero hyp, parSign_zero, one_smul, coeff_smul, coeff_basis]
  simp

/-- `L(Z^u) = 0` for every character of weight `≤ d` outside the small-cut coset of `0`. -/
theorem grigorievFunctional_of_not_cut {E : Nat} (hyp : GrigorievHyp G E d) (u : EVec G)
    (hu : zmodWt u ≤ d) (hnot : ¬ ∃ a, CosetRel χ u 0 a) :
    grigorievFunctional F G χ d (basis u) = 0 := by
  unfold grigorievFunctional
  rw [grigorievR_basis, cosetImage_of_le hu, coeff_smul, coeff_basis]
  have hne : (0 : EVec G) ≠ cosetRep χ d u := fun h =>
    hnot ((cosetRep_eq_zero_iff hyp hu).mp h.symm)
  simp [hne]

/-- `L(1) = 1`. -/
theorem grigorievFunctional_one {E : Nat} (hyp : GrigorievHyp G E d) :
    grigorievFunctional F G χ d 1 = 1 := by
  unfold grigorievFunctional
  rw [grigorievR_one hyp]
  simp

/-- **Well-definedness of Grigoriev's functional (`grigorievFunctional_well_defined`).** Under
`GrigorievHyp G E d`:
1. a vertex set whose boundary has weight `< E` is either small (`≤ |V| / 3`) or large
   (`> 2|V| / 3`), so every low-weight cut has a canonical small side;
2. two small vertex sets with the same boundary coincide (in particular, their charge parities
   agree);
3. the large side `Uᶜ` carries the opposite parity `χ(U) + χ(V)`, which differs from `χ(U)`
   exactly when the total charge is odd. -/
theorem grigorievFunctional_well_defined {E : Nat} (hyp : GrigorievHyp G E d) :
    (∀ U : Finset (Fin G.numV), zmodWt (cutVec G U) < E →
      U.card ≤ G.numV / 3 ∨ 2 * G.numV / 3 < U.card) ∧
    (∀ U W : Finset (Fin G.numV), U.card ≤ G.numV / 3 → W.card ≤ G.numV / 3 →
      cutVec G U = cutVec G W → U = W ∧ chargePar G χ U = chargePar G χ W) ∧
    (∀ U : Finset (Fin G.numV), cutVec G Uᶜ = cutVec G U ∧
      chargePar G χ Uᶜ = chargePar G χ U + boolPar (totalCharge G χ)) := by
  refine ⟨fun U hU => ?_, fun U W hU hW hUW => ?_, fun U => ⟨cutVec_compl U, ?_⟩⟩
  · by_contra h
    rw [not_or] at h
    have := hyp.expansion U (by omega) (by omega)
    omega
  · have hzero : cutVec G (symmDiff U W) = 0 := by rw [cutVec_symmDiff, hUW, evec_add_self]
    rcases eq_empty_or_univ_of_cutVec_eq_zero hyp.conn _ hzero with h | h
    · have hUW' : U = W := symmDiff_eq_bot.mp (h.trans Finset.bot_eq_empty.symm)
      exact ⟨hUW', by rw [hUW']⟩
    · exfalso
      have hcard := card_symmDiff_le_add U W
      rw [h, Finset.card_univ, Fintype.card_fin] at hcard
      have h3 := hyp.three_le
      omega
  · rw [chargePar_compl, chargePar_univ]

end Functional

end PNP.GrigorievTseitinFourierCosetCore
