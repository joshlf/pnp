/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphKColoringCNFCore
import PNP.AlgebraicProofCore

/-!
# Algebraic Encodings of Graph `k`-Colorability: Boolean-Indicator & Bayer–De Loera Roots of Unity

Formalizes the two canonical algebraic polynomial encodings of graph `k`-colorability over an
arbitrary field `[Field F]`, proves their exact semantic completeness and constant-degree mutual
`PC_F` / `NS_F` equivalence, and establishes the sharp `k = 2` constant-degree collapse:

1. **Pure Algebraic Proof Systems & Polynomial Substitution Engine (`Section 1`):**
   - Defines pure (non-Boolean) Polynomial Calculus (`PurePCProof`) and pure Nullstellensatz
     (`PureNSRefutation`) over `MvPolynomial (Fin n) R`, which do not hardwire `x_i^2 - x_i = 0`
     and therefore apply faithfully to non-Boolean polynomial encodings such as `y_v^k - 1 = 0`.
   - Proves exact bidirectional bridges with `AlgebraicProofCore`'s `PCProof` and `AlgNSRefutation`
     whenever Boolean axioms are included explicitly, plus general degree-bounded substitution
     theorems (`purePC_subst_deg`, `pureNS_subst_deg`) and `PureNS`-to-`PurePC` simulation.

2. **Boolean-Indicator Encoding (`Section 2`):**
   - `kColorBoolPoly F G k` encodes proper `k`-colorability of `G : SimpleGraphSpec n` over
     `n * k` variables `x_{v, c}` via Boolean axioms `x_{v, c}^2 - x_{v, c}`, vertex-existence
     axioms `(∑_c x_{v, c}) - 1`, vertex-uniqueness axioms `x_{v, c₁} * x_{v, c₂}` (`c₁ < c₂`),
     and edge-conflict axioms `x_{u, c} * x_{v, c}` for `{u, v} ∈ E(G)`.
   - Proves exact semantic completeness (`kColorBoolPoly_sat_iff_kColorable`,
     `kColorBoolPoly_unsat_iff_not_kColorable`) and degree-`O(k)` mutual equivalence with the
     CNF translation `(kColorFuncCNF G k).map (clausePoly F)`.

3. **Roots-of-Unity / Bayer–De Loera Encoding & Mutual Translation (`Section 3`):**
   - `kColorRootPoly F G k ω` (for a primitive `k`-th root of unity `ω ∈ F` with `(k : F) ≠ 0`)
     encodes `k`-colorability over `n` variables `y_v` via vertex axioms `y_v^k - 1` and edge
     axioms `∑_{j=0}^{k-1} y_u^j y_v^{k-1-j}`.
   - Proves exact semantic completeness (`kColorRootPoly_sat_iff_kColorable`,
     `kColorRootPoly_unsat_iff_not_kColorable`) and constructive mutual `PC_F` / `NS_F`
     translation (`kColorBool_pc_equiv_kColorRoot`) via Lagrange interpolation
     `x_{v, c} = k⁻¹ ∑_j ω^{-c j} y_v^j` and `y_v = ∑_c ω^c x_{v, c}`.

4. **Sharp `k = 2` Constant-Degree Collapse (`Section 4`):**
   - `twoColor_pc_const_degree_ub`: over EVERY field `[Field F]` (including characteristic `2`),
     every non-`2`-colorable graph on `n` vertices admits a degree-`≤ 2`, `O(n)`-size
     `PCProof F (kColorBoolPoly F G 2)` and a degree-`≤ 3` `AlgNSRefutation F (kColorBoolPoly F G 2)`
     derived directly from an odd closed walk.

## References

- Jesús A. De Loera, Jon Lee, Peter N. Malkin, and Susan Margulies (2011),
  *Hilbert's Nullstellensatz and an Algorithm for Proving Combinatorial Infeasibility*,
  *J. Symbolic Comput.* 46(4):424–440 (`doi:10.1016/j.jsc.2010.10.014`).
- Massimo Lauria and Jakob Nordström (2017), *Graph Colouring Is Hard for Algorithms Based on
  Hilbert's Nullstellensatz and Gröbner Bases*, *CCC 2017*, LIPIcs 79:2:1–2:20
  (`doi:10.4230/LIPIcs.CCC.2017.2`).
- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005),
  *The Resolution Complexity of Random Graph `k`-Colorability*, *Discrete Appl. Math.*
  153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlgebraicGraphColoringEncodingCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.AlgebraicProofCore
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset

/-! ## Section 1: Pure Algebraic `PC` / `NS` Systems & Polynomial Substitution Engine -/

section PureAlgebraicSystems

-- Compact degree & size arithmetic helpers shared across all four sections.
private theorem polyDeg_zero_eq {R : Type} [CommRing R] {n : Nat} :
    polyDeg (0 : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]

private theorem polyDeg_C_eq {R : Type} [CommRing R] {n : Nat} (c : R) :
    polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]

private theorem polyDeg_one_eq {R : Type} [CommRing R] {n : Nat} :
    polyDeg (1 : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_sub_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  have h := MvPolynomial.totalDegree_add p (-q)
  have hn : (-q).totalDegree = polyDeg q := polyDeg_neg q
  dsimp only [polyDeg] at hn ⊢; omega

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_pow_le' {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (m : Nat) : polyDeg (p ^ m) ≤ m * polyDeg p :=
  MvPolynomial.totalDegree_pow p m

private theorem polyDeg_X_pow_le' {R : Type} [CommRing R] {n : Nat} (v : Fin n) (m : Nat) :
    polyDeg ((MvPolynomial.X v : MvPolynomial (Fin n) R) ^ m) ≤ m :=
  le_trans (polyDeg_pow_le' _ m) (by have := polyDeg_X_le (R := R) v; nlinarith)

private theorem polyDeg_smul_le' {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) : polyDeg (a • p) ≤ polyDeg p := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact le_trans (polyDeg_mul_le' _ _) (by rw [polyDeg_C_eq]; omega)

private theorem polyDeg_boolAx_le' {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 :=
  le_trans (polyDeg_sub_le' _ _) (max_le (polyDeg_X_pow_le' v 2) (le_trans (polyDeg_X_le v) (by omega)))

private theorem polyDeg_X_mul_X_le' {R : Type} [CommRing R] {n : Nat} (u v : Fin n) :
    polyDeg ((MvPolynomial.X u : MvPolynomial (Fin n) R) * MvPolynomial.X v) ≤ 2 :=
  le_trans (polyDeg_mul_le' _ _) (Nat.add_le_add (polyDeg_X_le u) (polyDeg_X_le v))

private theorem polyDeg_C_mul_le' {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) : polyDeg (MvPolynomial.C a * p) ≤ polyDeg p := by
  rw [← MvPolynomial.smul_eq_C_mul]; exact polyDeg_smul_le' a p

private theorem polyDeg_sum_X_sub_one_le' {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → Fin n) :
    polyDeg ((∑ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin n) R)) - 1) ≤ 1 := by
  refine le_trans (polyDeg_sub_le' _ _) (max_le ?_ (by rw [polyDeg_one_eq]; omega))
  exact le_trans (polyDeg_sum_le s _) (Finset.sup_le fun i _ => polyDeg_X_le (f i))

private theorem polySize_one_le' {R : Type} [CommRing R] {n : Nat} :
    polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
  simpa using polySize_C_le (R := R) (n := n) 1

private theorem polySize_sub_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polySize (p - q) ≤ polySize p + polySize q := by
  rw [sub_eq_add_neg]; simpa [polySize_neg] using polySize_add_le p (-q)

/-- Step in a pure algebraic Polynomial Calculus derivation (no built-in Boolean axiom step). -/
inductive PurePCStep (R : Type) (n : Nat) where
  -- Introduce an axiom polynomial at index `j` from the axiom list (or `0` if out of bounds).
  | axiomStep (j : Nat)
  -- Form the linear combination `a • p_{idx₁} + b • p_{idx₂}` of earlier lines.
  | lincomb (a : R) (idx₁ : Nat) (b : R) (idx₂ : Nat)
  -- Multiply an earlier line by variable `X v`.
  | mulVar (idx : Nat) (v : Fin n)

/-- Evaluate one `PurePCStep` given `axioms` and the prefix `prev` of previously derived lines. -/
noncomputable def purePcEvalStep {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (prev : List (MvPolynomial (Fin n) R)) :
    PurePCStep R n → MvPolynomial (Fin n) R
  | .axiomStep j => axioms.getD j 0
  | .lincomb a idx₁ b idx₂ => a • prev.getD idx₁ 0 + b • prev.getD idx₂ 0
  | .mulVar idx v => MvPolynomial.X v * prev.getD idx 0

/-- Accumulate the list of derived polynomials for a sequence of `PurePCStep`s. -/
noncomputable def purePcLinesAux {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R)) :
    List (PurePCStep R n) → List (MvPolynomial (Fin n) R)
  | [] => acc
  | s :: ss => purePcLinesAux axioms (acc ++ [purePcEvalStep axioms acc s]) ss

/-- The list of polynomials derived at each step of a pure `PC` derivation from `axioms`. -/
noncomputable def purePcLines {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n)) :
    List (MvPolynomial (Fin n) R) :=
  purePcLinesAux axioms [] steps

/-- A pure algebraic Polynomial Calculus refutation of `axioms` over `R` (without built-in
Boolean axioms `x_i^2 - x_i`). -/
structure PurePCProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  steps : List (PurePCStep R n)
  last_one : (purePcLines axioms steps).getLast? = some 1

/-- Monomial size of a `PurePCProof`: sum of `polySize` across all lines, plus `1`. -/
noncomputable def PurePCProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PurePCProof R axioms) : Nat :=
  ((purePcLines axioms π.steps).map polySize).sum + 1

/-- Degree of a `PurePCProof`: maximum `polyDeg` across all derived lines. -/
noncomputable def PurePCProof.deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PurePCProof R axioms) : Nat :=
  ((purePcLines axioms π.steps).map polyDeg).foldl max 0

/-- Pure algebraic Nullstellensatz refutation of `axioms` over `R` (without built-in Boolean
axioms `x_i^2 - x_i`). -/
structure PureNSRefutation (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  axPolys : List (MvPolynomial (Fin n) R)
  axLen : axPolys.length = axioms.length
  sum_eq_one :
    (∑ j : Fin axioms.length,
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)) * axioms[j.val]) = 1

/-- Monomial size of a `PureNSRefutation`. -/
noncomputable def PureNSRefutation.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) : Nat :=
  (∑ j : Fin axioms.length,
    polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val]) + 1

/-- Degree of a `PureNSRefutation`, ignoring identically zero terms. -/
noncomputable def PureNSRefutation.deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) : Nat :=
  (Finset.univ : Finset (Fin axioms.length)).sup fun j =>
    let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val]

/-- Concatenation law for `purePcLinesAux`. -/
theorem purePcLinesAux_append {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (s₁ s₂ : List (PurePCStep R n)) :
    purePcLinesAux axioms acc (s₁ ++ s₂) =
      purePcLinesAux axioms (purePcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Exact length identity for `purePcLinesAux`. -/
theorem purePcLinesAux_length {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n)) :
    (purePcLinesAux axioms acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [purePcLinesAux]
  | cons s ss ih =>
      simp only [purePcLinesAux, List.length_cons]
      rw [ih, List.length_append, List.length_singleton]; omega

/-- Appending steps preserves all earlier entries of `acc`. -/
theorem purePcLinesAux_getD_lt {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n))
    (j : Nat) (hj : j < acc.length) :
    (purePcLinesAux axioms acc steps).getD j 0 = acc.getD j 0 := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [purePcLinesAux]
      have hj' : j < (acc ++ [purePcEvalStep axioms acc s]).length := by simp; omega
      rw [ih _ hj', List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
        ← List.getD_eq_getElem?_getD]

/-- Every polynomial in `acc` remains in `purePcLinesAux axioms acc steps`. -/
theorem purePcLinesAux_prefix_mem {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (steps : List (PurePCStep R n)) :
    ∀ q ∈ acc, q ∈ purePcLinesAux axioms acc steps := by
  induction steps generalizing acc with
  | nil => intro q hq; exact hq
  | cons s ss ih => intro q hq; exact ih _ q (List.mem_append_left _ hq)

/-- Soundness invariant for `purePcLinesAux`. -/
theorem purePcLinesAux_sound {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (x : Fin n → R)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0) :
    ∀ (steps : List (PurePCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      (∀ p ∈ acc, MvPolynomial.eval x p = 0) →
      ∀ p ∈ purePcLinesAux axioms acc steps, MvPolynomial.eval x p = 0 := by
  intro steps
  induction steps with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons s ss ih =>
      intro acc hacc p hp
      apply ih (acc ++ [purePcEvalStep axioms acc s]) _ p hp
      intro q hq
      rcases List.mem_append.mp hq with hqa | hqs
      · exact hacc q hqa
      · rw [List.mem_singleton.mp hqs]
        have hev_acc : ∀ i : Nat, MvPolynomial.eval x (acc.getD i 0) = 0 := fun i => by
          by_cases hi : i < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hacc _ (List.getElem_mem hi)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none, map_zero]
        cases s with
        | axiomStep j =>
            dsimp only [purePcEvalStep]
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact hax _ (List.getElem_mem hj)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero]
        | lincomb a i₁ b i₂ =>
            dsimp only [purePcEvalStep]
            rw [map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
              map_mul, map_mul, hev_acc i₁, hev_acc i₂]
            simp
        | mulVar i v =>
            dsimp only [purePcEvalStep]
            rw [map_mul, hev_acc i, mul_zero]

/-- Unconditional soundness of `PurePCProof`: no common zero of `axioms` can exist. -/
theorem purePC_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PurePCProof R axioms)
    (x : Fin n → R) (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0) : False := by
  have hmem : (1 : MvPolynomial (Fin n) R) ∈ purePcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have h0 : MvPolynomial.eval x (1 : MvPolynomial (Fin n) R) = 0 :=
    purePcLinesAux_sound axioms x hax π.steps [] (fun _ h => False.elim (List.not_mem_nil h)) 1 hmem
  rw [map_one] at h0; exact one_ne_zero h0

/-- Unconditional soundness of `PureNSRefutation`: no common zero of `axioms` can exist. -/
theorem pureNS_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms)
    (x : Fin n → R) (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0) : False := by
  have h := congrArg (MvPolynomial.eval x) π.sum_eq_one
  simp only [map_sum, map_mul, map_one] at h
  have h0 : (∑ j : Fin axioms.length,
      MvPolynomial.eval x (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        MvPolynomial.eval x axioms[j.val]) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hax _ (List.getElem_mem j.isLt), mul_zero]
  rw [h0] at h; exact zero_ne_one h

private theorem foldl_max_le_iff_enc (l : List Nat) (d M : Nat) :
    l.foldl max d ≤ M ↔ d ≤ M ∧ ∀ x ∈ l, x ≤ M := by
  induction l generalizing d with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]; tauto

/-- Characterization of `PurePCProof.deg ≤ d`: every derived line has `polyDeg ≤ d`. -/
theorem purePCProof_deg_le_iff {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PurePCProof R axioms) (d : Nat) :
    π.deg ≤ d ↔ ∀ p ∈ purePcLines axioms π.steps, polyDeg p ≤ d := by
  dsimp only [PurePCProof.deg]; rw [foldl_max_le_iff_enc]
  simp only [Nat.zero_le, true_and, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Characterization of `PCProof.deg ≤ d`: every derived line has `polyDeg ≤ d`. -/
theorem pcProof_deg_le_iff {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) (d : Nat) :
    π.deg ≤ d ↔ ∀ p ∈ pcLines axioms π.steps, polyDeg p ≤ d := by
  dsimp only [PCProof.deg]; rw [foldl_max_le_iff_enc]
  simp only [Nat.zero_le, true_and, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Every `PurePCProof R axioms` embeds into `PCProof R axioms` with identical degree and size. -/
def purePC_to_pc {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PurePCProof R axioms) :
    { π' : PCProof R axioms // π'.deg = π.deg ∧ π'.size = π.size } := by
  let conv : PurePCStep R n → PCStep R n
    | .axiomStep j => .axiomStep j
    | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
    | .mulVar i v => .mulVar i v
  have hlines : ∀ (steps : List (PurePCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms acc (steps.map conv) = purePcLinesAux axioms acc steps := by
    intro steps
    induction steps with
    | nil => intro acc; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, pcLinesAux, purePcLinesAux]
        have hev : pcEvalStep axioms acc (conv s) = purePcEvalStep axioms acc s := by
          cases s <;> rfl
        rw [hev]; exact ih _
  refine ⟨⟨π.steps.map conv, ?_⟩, ?_, ?_⟩
  · dsimp only [pcLines]; rw [hlines]; exact π.last_one
  · dsimp only [PCProof.deg, PurePCProof.deg, pcLines, purePcLines]; rw [hlines]
  · dsimp only [PCProof.size, PurePCProof.size, pcLines, purePcLines]; rw [hlines]

/-- If `axioms` explicitly contains every Boolean axiom `X i ^ 2 - X i`, then any
`PCProof R axioms` compiles into a `PurePCProof R axioms` with exact same lines, degree, and size. -/
noncomputable def pc_to_purePC_of_bool_mem {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (hbool : ∀ i : Fin n, ∃ j : Fin axioms.length,
      axioms[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i)
    (π : PCProof R axioms) :
    { π' : PurePCProof R axioms // π'.deg = π.deg ∧ π'.size = π.size } := by
  let conv : PCStep R n → PurePCStep R n
    | .axiomStep j => .axiomStep j
    | .boolStep i => .axiomStep (Classical.choose (hbool i)).val
    | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
    | .mulVar i v => .mulVar i v
  have hlines : ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      purePcLinesAux axioms acc (steps.map conv) = pcLinesAux axioms acc steps := by
    intro steps
    induction steps with
    | nil => intro acc; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, purePcLinesAux, pcLinesAux]
        have hev : purePcEvalStep axioms acc (conv s) = pcEvalStep axioms acc s := by
          cases s with
          | axiomStep j => rfl
          | boolStep i =>
              dsimp only [conv, purePcEvalStep, pcEvalStep]
              let j := Classical.choose (hbool i)
              have hj := Classical.choose_spec (hbool i)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
              exact hj
          | lincomb a i₁ b i₂ => rfl
          | mulVar i v => rfl
        rw [hev]; exact ih _
  refine ⟨⟨π.steps.map conv, ?_⟩, ?_, ?_⟩
  · dsimp only [purePcLines]; rw [hlines]; exact π.last_one
  · dsimp only [PurePCProof.deg, PCProof.deg, purePcLines, pcLines]; rw [hlines]
  · dsimp only [PurePCProof.size, PCProof.size, purePcLines, pcLines]; rw [hlines]

/-- Every `PureNSRefutation R axioms` embeds into `AlgNSRefutation R axioms` with identical degree. -/
noncomputable def pureNS_to_algNS {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) :
    { π' : AlgNSRefutation R axioms // π'.deg = π.deg ∧ π'.size = π.size } :=
  ⟨⟨π.axPolys, π.axLen, fun _ => 0, by simp [π.sum_eq_one]⟩,
   by simp [AlgNSRefutation.deg, PureNSRefutation.deg],
   by simp [AlgNSRefutation.size, PureNSRefutation.size, polySize]⟩

/-- Degree-`≤ d` pure `PC` derivability of a single target polynomial `p` from `axioms`. -/
def PurePCDerivesAtDeg (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) (p : MvPolynomial (Fin n) R) : Prop :=
  ∃ steps : List (PurePCStep R n),
    (∀ q ∈ purePcLines axioms steps, polyDeg q ≤ d) ∧
    (purePcLines axioms steps).getLast? = some p

/-- Degree-`≤ d` pure `NS` representability of a polynomial `p` from `axioms`. -/
def PureNSDerivesAtDeg (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) (p : MvPolynomial (Fin n) R) : Prop :=
  ∃ c : Fin axioms.length → MvPolynomial (Fin n) R,
    (∑ j : Fin axioms.length, c j * axioms[j.val]) = p ∧
    ∀ j : Fin axioms.length, c j ≠ 0 → axioms[j.val] ≠ 0 →
      polyDeg (c j) + polyDeg axioms[j.val] ≤ d

private def shiftPurePCStep {R : Type} {n : Nat} (off : Nat) : PurePCStep R n → PurePCStep R n
  | .axiomStep j => .axiomStep j
  | .lincomb a i₁ b i₂ => .lincomb a (i₁ + off) b (i₂ + off)
  | .mulVar i v => .mulVar (i + off) v

private theorem purePcLinesAux_shift {R : Type} [CommRing R] {n : Nat}
    (axioms pref : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PurePCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      purePcLinesAux axioms (pref ++ acc) (steps.map (shiftPurePCStep pref.length)) =
        pref ++ purePcLinesAux axioms acc steps := by
  intro steps
  induction steps with
  | nil => intro acc; rfl
  | cons s ss ih =>
      intro acc
      simp only [List.map_cons, purePcLinesAux]
      have hg : ∀ i, (pref ++ acc).getD (i + pref.length) 0 = acc.getD i 0 := fun i => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_left _ _)]
        simp [Nat.add_sub_cancel]
      have hev : purePcEvalStep axioms (pref ++ acc) (shiftPurePCStep pref.length s) =
          purePcEvalStep axioms acc s := by
        cases s with
        | axiomStep j => rfl
        | lincomb a i₁ b i₂ => simp only [shiftPurePCStep, purePcEvalStep, hg]
        | mulVar i v => simp only [shiftPurePCStep, purePcEvalStep, hg]
      rw [hev, List.append_assoc]; exact ih _

private theorem getLast?_append_of_some {α : Type} (l₁ l₂ : List α) {x : α}
    (h : l₂.getLast? = some x) : (l₁ ++ l₂).getLast? = some x := by
  have hne : l₂ ≠ [] := fun hnil => by rw [hnil] at h; cases h
  rw [List.getLast?_append_of_ne_nil _ hne]; exact h

private theorem getD_last_of_getLast?_some {α : Type} (l : List α) (d x : α)
    (h : l.getLast? = some x) : l.getD (l.length - 1) d = x := by
  have hne : l ≠ [] := fun hnil => by rw [hnil] at h; cases h
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hlt : l.length - 1 < l.length := by omega
  rw [List.getLast?_eq_some_getLast hne] at h
  injection h with hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    ← List.getLast_eq_getElem hne, hx]

/-- Monotonicity of `PurePCDerivesAtDeg` in the degree bound. -/
theorem purePCDerives_mono {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d₁ d₂ : Nat} {p : MvPolynomial (Fin n) R}
    (hle : d₁ ≤ d₂) (h : PurePCDerivesAtDeg R axioms d₁ p) :
    PurePCDerivesAtDeg R axioms d₂ p := by
  rcases h with ⟨steps, hdeg, hlast⟩
  exact ⟨steps, fun q hq => le_trans (hdeg q hq) hle, hlast⟩

/-- Zero is derivable in `PurePCDerivesAtDeg` at every degree. -/
theorem purePCDerives_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) :
    PurePCDerivesAtDeg R axioms d 0 := by
  refine ⟨[.lincomb 0 0 0 0], ?_, ?_⟩
  · intro q hq
    simp only [purePcLines, purePcLinesAux, purePcEvalStep, List.nil_append,
      List.mem_singleton] at hq
    subst hq; simp [polyDeg]
  · simp [purePcLines, purePcLinesAux, purePcEvalStep]

/-- Any axiom in `axioms` is derivable in `PurePCDerivesAtDeg` at degree `≥ polyDeg f`. -/
theorem purePCDerives_axiom {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ axioms) (hdeg : polyDeg f ≤ d) :
    PurePCDerivesAtDeg R axioms d f := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨[.axiomStep j], ?_, ?_⟩
  · intro q hq
    simp only [purePcLines, purePcLinesAux, purePcEvalStep, List.nil_append,
      List.mem_singleton] at hq
    subst hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; exact hdeg
  · simp only [purePcLines, purePcLinesAux, purePcEvalStep, List.nil_append,
      List.getLast?_singleton]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- Linear combinations preserve `PurePCDerivesAtDeg`. -/
theorem purePCDerives_lincomb {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (a b : R) (hp : PurePCDerivesAtDeg R axioms d p) (hq : PurePCDerivesAtDeg R axioms d q) :
    PurePCDerivesAtDeg R axioms d (a • p + b • q) := by
  rcases hp with ⟨s₁, hd₁, hl₁⟩
  rcases hq with ⟨s₂, hd₂, hl₂⟩
  let l₁ := purePcLines axioms s₁
  let l₂ := purePcLines axioms s₂
  let s₂' := s₂.map (shiftPurePCStep l₁.length)
  have h12 : purePcLines axioms (s₁ ++ s₂') = l₁ ++ l₂ := by
    dsimp only [purePcLines, l₁, l₂, s₂']
    rw [purePcLinesAux_append]
    simpa only [List.append_nil] using
      purePcLinesAux_shift axioms (purePcLinesAux axioms [] s₁) s₂ []
  have hne₁ : l₁ ≠ [] := fun h => by dsimp only [l₁] at h; rw [h] at hl₁; cases hl₁
  have hne₂ : l₂ ≠ [] := fun h => by dsimp only [l₂] at h; rw [h] at hl₂; cases hl₂
  have hlen₁ : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
  have hlen₂ : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
  let idx₁ := l₁.length - 1
  let idx₂ := l₁.length + (l₂.length - 1)
  have hget₁ : (l₁ ++ l₂).getD idx₁ 0 = p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    exact getD_last_of_getLast?_some l₁ 0 p hl₁
  have hget₂ : (l₁ ++ l₂).getD idx₂ 0 = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact getD_last_of_getLast?_some l₂ 0 q hl₂
  have hcomb_deg : polyDeg (a • p + b • q) ≤ d :=
    le_trans (polyDeg_add_le' _ _)
      (max_le (le_trans (polyDeg_smul_le' a p) (hd₁ p (List.mem_of_getLast? hl₁)))
        (le_trans (polyDeg_smul_le' b q) (hd₂ q (List.mem_of_getLast? hl₂))))
  refine ⟨(s₁ ++ s₂') ++ [.lincomb a idx₁ b idx₂], ?_, ?_⟩
  · intro r hr
    dsimp only [purePcLines] at hr
    rw [purePcLinesAux_append, show purePcLinesAux axioms [] (s₁ ++ s₂') = l₁ ++ l₂ from h12] at hr
    dsimp only [purePcLinesAux, purePcEvalStep] at hr
    rw [hget₁, hget₂] at hr
    rcases List.mem_append.mp hr with hr12 | hrl
    · rcases List.mem_append.mp hr12 with hr1 | hr2
      · exact hd₁ r hr1
      · exact hd₂ r hr2
    · rw [List.mem_singleton.mp hrl]; exact hcomb_deg
  · dsimp only [purePcLines]
    rw [purePcLinesAux_append, show purePcLinesAux axioms [] (s₁ ++ s₂') = l₁ ++ l₂ from h12]
    dsimp only [purePcLinesAux, purePcEvalStep]; rw [hget₁, hget₂]
    exact getLast?_append_of_some _ _ (by simp)

/-- Addition preserves `PurePCDerivesAtDeg`. -/
theorem purePCDerives_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PurePCDerivesAtDeg R axioms d p) (hq : PurePCDerivesAtDeg R axioms d q) :
    PurePCDerivesAtDeg R axioms d (p + q) := by
  simpa using purePCDerives_lincomb (1 : R) (1 : R) hp hq

/-- Subtraction preserves `PurePCDerivesAtDeg`. -/
theorem purePCDerives_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PurePCDerivesAtDeg R axioms d p) (hq : PurePCDerivesAtDeg R axioms d q) :
    PurePCDerivesAtDeg R axioms d (p - q) := by
  simpa [sub_eq_add_neg] using purePCDerives_lincomb (1 : R) (-1 : R) hp hq

/-- Scalar multiplication preserves `PurePCDerivesAtDeg`. -/
theorem purePCDerives_smul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} (a : R) {p : MvPolynomial (Fin n) R}
    (hp : PurePCDerivesAtDeg R axioms d p) :
    PurePCDerivesAtDeg R axioms d (a • p) := by
  simpa using purePCDerives_lincomb a (0 : R) hp (purePCDerives_zero axioms d)

/-- Finite sums preserve `PurePCDerivesAtDeg`. -/
theorem purePCDerives_sum {R ι : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, PurePCDerivesAtDeg R axioms d (f i)) :
    PurePCDerivesAtDeg R axioms d (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using purePCDerives_zero axioms d
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact purePCDerives_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Multiplying a derived line by a variable `X v` preserves `PurePCDerivesAtDeg` when
`polyDeg (X v * p) ≤ d`. -/
theorem purePCDerives_mulVar {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p : MvPolynomial (Fin n) R}
    (v : Fin n) (hp : PurePCDerivesAtDeg R axioms d p) (hdeg : polyDeg (MvPolynomial.X v * p) ≤ d) :
    PurePCDerivesAtDeg R axioms d (MvPolynomial.X v * p) := by
  rcases hp with ⟨s, hd, hl⟩
  let l := purePcLines axioms s
  have hget : l.getD (l.length - 1) 0 = p := getD_last_of_getLast?_some l 0 p hl
  refine ⟨s ++ [.mulVar (l.length - 1) v], ?_, ?_⟩
  · intro r hr
    dsimp only [purePcLines] at hr
    rw [purePcLinesAux_append] at hr
    dsimp only [purePcLinesAux, purePcEvalStep] at hr
    change r ∈ l ++ [MvPolynomial.X v * l.getD (l.length - 1) 0] at hr
    rw [hget] at hr
    rcases List.mem_append.mp hr with hrl | hrs
    · exact hd r hrl
    · rw [List.mem_singleton.mp hrs]; exact hdeg
  · dsimp only [purePcLines]
    rw [purePcLinesAux_append]
    dsimp only [purePcLinesAux, purePcEvalStep]
    change (l ++ [MvPolynomial.X v * l.getD (l.length - 1) 0]).getLast? = _
    rw [hget]; exact getLast?_append_of_some _ _ (by simp)

/-- Multiplying a derived polynomial `p` by an arbitrary polynomial `q` preserves
`PurePCDerivesAtDeg` at degree `≥ polyDeg q + polyDeg p`. -/
theorem purePCDerives_mul_poly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat}
    (q : MvPolynomial (Fin n) R) {p : MvPolynomial (Fin n) R}
    (hp : PurePCDerivesAtDeg R axioms d p) (hbd : polyDeg q + polyDeg p ≤ d) :
    PurePCDerivesAtDeg R axioms d (q * p) := by
  have hmono_X : ∀ (v : Fin n) (e : Nat) (f : Fin n →₀ Nat) (c : R),
      MvPolynomial.monomial (Finsupp.single v e + f) c =
        MvPolynomial.X v ^ e * MvPolynomial.monomial f c := by
    intro v e f c
    induction e with
    | zero => simp
    | succ e ih =>
        have hadd : Finsupp.single v (e + 1) + f = Finsupp.single v 1 + (Finsupp.single v e + f) := by
          ext u; simp [Finsupp.single_apply]; split_ifs <;> omega
        rw [hadd, pow_succ', mul_assoc, ← ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hmono : ∀ (μ : Fin n →₀ Nat) (c : R),
      μ.sum (fun _ e => e) + polyDeg p ≤ d →
      PurePCDerivesAtDeg R axioms d (MvPolynomial.monomial μ c * p) := by
    intro μ c
    induction μ using Finsupp.induction with
    | zero =>
        intro _
        rw [MvPolynomial.monomial_zero', ← MvPolynomial.smul_eq_C_mul]
        exact purePCDerives_smul c hp
    | single_add v e f hv he ih =>
        intro hsum
        have hsum_eq : (Finsupp.single v e + f).sum (fun _ k => k) =
            e + f.sum (fun _ k => k) := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        have hbase : PurePCDerivesAtDeg R axioms d (MvPolynomial.monomial f c * p) :=
          ih (by omega)
        have hstep : ∀ k : Nat, k ≤ e →
            PurePCDerivesAtDeg R axioms d (MvPolynomial.X v ^ k * (MvPolynomial.monomial f c * p)) := by
          intro k hk
          induction k with
          | zero => simpa using hbase
          | succ k ihk =>
              have hprev := ihk (by omega)
              rw [pow_succ', mul_assoc]
              refine purePCDerives_mulVar v hprev ?_
              have h1 := polyDeg_mul_le' (MvPolynomial.X v : MvPolynomial (Fin n) R)
                (MvPolynomial.X v ^ k * (MvPolynomial.monomial f c * p))
              have h2 := polyDeg_mul_le' (MvPolynomial.X v ^ k : MvPolynomial (Fin n) R)
                (MvPolynomial.monomial f c * p)
              have h3 := polyDeg_mul_le' (MvPolynomial.monomial f c) p
              have hx := polyDeg_X_le (R := R) v
              have hpk := polyDeg_X_pow_le' (R := R) v k
              have hmf : polyDeg (MvPolynomial.monomial f c) ≤ f.sum (fun _ m => m) :=
                MvPolynomial.totalDegree_monomial_le f c
              omega
        rw [hmono_X v e f c, mul_assoc]
        exact hstep e (le_refl e)
  have hq_sum : q * p = ∑ μ ∈ q.support, MvPolynomial.monomial μ (q.coeff μ) * p := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
  rw [hq_sum]
  refine purePCDerives_sum q.support _ fun μ hμ => hmono μ (q.coeff μ) ?_
  have hμ_le : μ.sum (fun _ e => e) ≤ polyDeg q :=
    Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  omega

/-- Pure `NS` refutation of degree `d` compiles constructively into a pure `PC` refutation of
degree `≤ d`. -/
theorem pureNS_to_purePC_deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PureNSRefutation R axioms) :
    ∃ π' : PurePCProof R axioms, π'.deg ≤ π.deg := by
  have hder : PurePCDerivesAtDeg R axioms π.deg 1 := by
    rw [← π.sum_eq_one]
    refine purePCDerives_sum Finset.univ _ fun j _ => ?_
    let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases hp0 : p = 0
    · change PurePCDerivesAtDeg R axioms π.deg (p * axioms[j.val])
      rw [hp0, zero_mul]; exact purePCDerives_zero axioms π.deg
    · by_cases ha0 : axioms[j.val] = 0
      · rw [ha0, mul_zero]; exact purePCDerives_zero axioms π.deg
      · have hle : polyDeg p + polyDeg axioms[j.val] ≤ π.deg := by
          have hsup := Finset.le_sup (f := fun k : Fin axioms.length =>
            let pk := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
            if pk = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg pk + polyDeg axioms[k.val])
            (Finset.mem_univ j)
          have hcond : ¬ (p = 0 ∨ axioms[j.val] = 0) := by tauto
          change (if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val]) ≤ π.deg at hsup
          simpa only [hcond, ↓reduceIte] using hsup
        exact purePCDerives_mul_poly p
          (purePCDerives_axiom (List.getElem_mem j.isLt) (by omega)) hle
  rcases hder with ⟨steps, hdeg, hlast⟩
  exact ⟨⟨steps, hlast⟩, (purePCProof_deg_le_iff ⟨steps, hlast⟩ π.deg).mpr hdeg⟩

/-- Boolean `NS` refutation of degree `d` compiles constructively into a Boolean `PC` refutation
of degree `≤ d`. -/
theorem algNS_to_pc_deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    ∃ π' : PCProof R axioms, π'.deg ≤ π.deg := by
  let boolAxs : List (MvPolynomial (Fin n) R) :=
    (List.finRange n).map fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i
  let augAxs := axioms ++ boolAxs
  let augPolys := π.axPolys ++ (List.finRange n).map π.boolPolys
  have hlen : augPolys.length = augAxs.length := by simp [augPolys, augAxs, boolAxs, π.axLen]
  have hsplit : augAxs.length = axioms.length + n := by simp [augAxs, boolAxs]
  have hsum : (∑ j : Fin augAxs.length,
      (augPolys[j.val]'(by rw [hlen]; exact j.isLt)) * augAxs[j.val]) = 1 := by
    rw [← π.sum_eq_one]
    have hcast : (∑ j : Fin augAxs.length,
        (augPolys[j.val]'(by rw [hlen]; exact j.isLt)) * augAxs[j.val]) =
        ∑ j : Fin (axioms.length + n),
          (augPolys[j.val]'(by rw [hlen, hsplit]; exact j.isLt)) *
            (augAxs[j.val]'(by rw [hsplit]; exact j.isLt)) :=
      Finset.sum_equiv (finCongr hsplit) (fun _ => by simp) (fun _ _ => rfl)
    rw [hcast, Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      simp [augPolys, augAxs, List.getElem_append_left, π.axLen]
    · apply Finset.sum_congr rfl; intro i _
      simp [augPolys, augAxs, boolAxs, List.getElem_append_right, π.axLen]
  let π_pure : PureNSRefutation R augAxs := ⟨augPolys, hlen, hsum⟩
  have hdeg_le : π_pure.deg ≤ π.deg := by
    dsimp only [PureNSRefutation.deg, AlgNSRefutation.deg, π_pure]
    apply Finset.sup_le; intro j _
    by_cases hj : j.val < axioms.length
    · have h1 : augPolys[j.val]'(by rw [hlen]; exact j.isLt) =
          π.axPolys[j.val]'(by rw [π.axLen]; exact hj) := by
        simp [augPolys, List.getElem_append_left, π.axLen, hj]
      have h2 : augAxs[j.val] = axioms[j.val]'hj := by
        simp [augAxs, List.getElem_append_left, hj]
      rw [h1, h2]
      exact le_trans (Finset.le_sup (f := fun k : Fin axioms.length =>
        let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
        if p = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg p + polyDeg axioms[k.val])
        (Finset.mem_univ (⟨j.val, hj⟩ : Fin axioms.length))) (le_max_left _ _)
    · have hge : axioms.length ≤ j.val := Nat.le_of_not_lt hj
      have hi_lt : j.val - axioms.length < n := by
        have := j.isLt; simp [augAxs, boolAxs] at this; omega
      let i : Fin n := ⟨j.val - axioms.length, hi_lt⟩
      have h1 : augPolys[j.val]'(by rw [hlen]; exact j.isLt) = π.boolPolys i := by
        simp [augPolys, List.getElem_append_right, π.axLen, hge, i]
      have h2 : augAxs[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i := by
        simp [augAxs, boolAxs, List.getElem_append_right, hge, i]
      rw [h1, h2]
      split_ifs with hcond
      · exact Nat.zero_le _
      · push Not at hcond
        have hsup := Finset.le_sup (f := fun k : Fin n =>
          if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ i)
        simp only [hcond.1, ↓reduceIte] at hsup
        exact le_trans (Nat.add_le_add_left (polyDeg_boolAx_le' i) _) (le_trans hsup (le_max_right _ _))
  obtain ⟨π_pc, hpc_deg⟩ := pureNS_to_purePC_deg π_pure
  let conv : PurePCStep R n → PCStep R n
    | .axiomStep j =>
        if hj : j < axioms.length then .axiomStep j
        else if hi : j - axioms.length < n then .boolStep ⟨j - axioms.length, hi⟩
        else .axiomStep j
    | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
    | .mulVar i v => .mulVar i v
  have hlines : ∀ (steps : List (PurePCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms acc (steps.map conv) = purePcLinesAux augAxs acc steps := by
    intro steps
    induction steps with
    | nil => intro acc; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, pcLinesAux, purePcLinesAux]
        have hev : pcEvalStep axioms acc (conv s) = purePcEvalStep augAxs acc s := by
          cases s with
          | axiomStep j =>
              dsimp only [conv]
              by_cases hj : j < axioms.length
              · simp only [hj, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hj]
              · simp only [hj, ↓reduceDIte]
                have hge : axioms.length ≤ j := Nat.le_of_not_lt hj
                by_cases hi : j - axioms.length < n
                · simp only [hi, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
                    List.getElem?_eq_getElem (by simp [boolAxs, hi]), Option.getD_some]
                  simp [boolAxs]
                · simp only [hi, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none hge,
                    List.getElem?_eq_none (by simp [augAxs, boolAxs]; omega)]
          | lincomb a i₁ b i₂ => rfl
          | mulVar i v => rfl
        rw [hev]; exact ih _
  refine ⟨⟨π_pc.steps.map conv, by dsimp only [pcLines]; rw [hlines]; exact π_pc.last_one⟩, ?_⟩
  have hdeq : (⟨π_pc.steps.map conv, by dsimp only [pcLines]; rw [hlines]; exact π_pc.last_one⟩ :
      PCProof R axioms).deg = π_pc.deg := by
    dsimp only [PCProof.deg, PurePCProof.deg, pcLines, purePcLines]; rw [hlines]
  rw [hdeq]; exact le_trans hpc_deg hdeg_le

/-- **General Degree-Bounded Substitution for `PurePCProof` (`purePC_subst_deg`):**
Substituting `sub : Fin n → MvPolynomial (Fin m) R` (with `∀ v, polyDeg (sub v) ≤ D`) maps any
`π : PurePCProof R axioms₁` into a `PurePCProof R axioms₂` of degree
`≤ max D_ax (D * π.deg + D)` whenever every substituted axiom `bind₁ sub g` (`g ∈ axioms₁`) is
purely `PC`-derivable from `axioms₂` at degree `≤ D_ax`. -/
theorem purePC_subst_deg {R : Type} [CommRing R] {n m D D_ax : Nat}
    {axioms₁ : List (MvPolynomial (Fin n) R)} {axioms₂ : List (MvPolynomial (Fin m) R)}
    (sub : Fin n → MvPolynomial (Fin m) R)
    (hD : ∀ v : Fin n, polyDeg (sub v) ≤ D)
    (hax : ∀ g ∈ axioms₁, PurePCDerivesAtDeg R axioms₂ D_ax (MvPolynomial.bind₁ sub g))
    (π : PurePCProof R axioms₁) :
    ∃ π' : PurePCProof R axioms₂, π'.deg ≤ max D_ax (D * π.deg + D) := by
  let B := max D_ax (D * π.deg + D)
  have hsupD : (Finset.univ.sup fun v : Fin n => polyDeg (sub v)) ≤ D :=
    Finset.sup_le fun v _ => hD v
  have hbind_deg : ∀ p : MvPolynomial (Fin n) R,
      polyDeg p ≤ π.deg → polyDeg (MvPolynomial.bind₁ sub p) ≤ D * π.deg := fun p hp =>
    le_trans (polyDeg_bind₁_le sub p)
      (le_trans (Nat.mul_le_mul_left _ hsupD) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left D hp))
  have hlines_der : ∀ (steps : List (PurePCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      (∀ p ∈ acc, polyDeg p ≤ π.deg ∧ PurePCDerivesAtDeg R axioms₂ B (MvPolynomial.bind₁ sub p)) →
      (∀ p ∈ purePcLinesAux axioms₁ acc steps, polyDeg p ≤ π.deg) →
      ∀ p ∈ purePcLinesAux axioms₁ acc steps,
        PurePCDerivesAtDeg R axioms₂ B (MvPolynomial.bind₁ sub p) := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact (hacc p hp).2
    | cons s ss ih =>
        intro acc hacc hall p hp
        let nextP := purePcEvalStep axioms₁ acc s
        have hnext_mem : nextP ∈ purePcLinesAux axioms₁ acc (s :: ss) :=
          purePcLinesAux_prefix_mem axioms₁ (acc ++ [nextP]) ss nextP (by simp)
        have hnext_deg : polyDeg nextP ≤ π.deg := hall nextP hnext_mem
        have hnext_der : PurePCDerivesAtDeg R axioms₂ B (MvPolynomial.bind₁ sub nextP) := by
          have hacc_der : ∀ i : Nat,
              PurePCDerivesAtDeg R axioms₂ B (MvPolynomial.bind₁ sub (acc.getD i 0)) := fun i => by
            by_cases hi : i < acc.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact (hacc _ (List.getElem_mem hi)).2
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                Option.getD_none, map_zero]
              exact purePCDerives_zero axioms₂ B
          cases s with
          | axiomStep j =>
              dsimp only [nextP, purePcEvalStep]
              by_cases hj : j < axioms₁.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact purePCDerives_mono (le_max_left _ _) (hax _ (List.getElem_mem hj))
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero]
                exact purePCDerives_zero axioms₂ B
          | lincomb a i₁ b i₂ =>
              dsimp only [nextP, purePcEvalStep]
              rw [map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
                map_mul, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_C_right,
                ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
              exact purePCDerives_lincomb a b (hacc_der i₁) (hacc_der i₂)
          | mulVar i v =>
              dsimp only [nextP, purePcEvalStep]
              rw [map_mul, MvPolynomial.bind₁_X_right]
              by_cases hi : i < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                have hacc_i := hacc _ (List.getElem_mem hi)
                refine purePCDerives_mul_poly (sub v) hacc_i.2 ?_
                have hdv := hD v; have hdp := hbind_deg _ hacc_i.1; dsimp only [B]; omega
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, map_zero, mul_zero]
                exact purePCDerives_zero axioms₂ B
        apply ih (acc ++ [nextP]) _ hall p hp
        intro q hq
        rcases List.mem_append.mp hq with hqa | hqs
        · exact hacc q hqa
        · rw [List.mem_singleton.mp hqs]; exact ⟨hnext_deg, hnext_der⟩
  have hall_deg : ∀ p ∈ purePcLines axioms₁ π.steps, polyDeg p ≤ π.deg :=
    (purePCProof_deg_le_iff π π.deg).mp (le_refl _)
  have h1_der := hlines_der π.steps [] (fun _ h => False.elim (List.not_mem_nil h)) hall_deg 1
    (List.mem_of_getLast? π.last_one)
  rw [map_one] at h1_der
  rcases h1_der with ⟨steps', hdeg', hlast'⟩
  exact ⟨⟨steps', hlast'⟩, (purePCProof_deg_le_iff ⟨steps', hlast'⟩ B).mpr hdeg'⟩

/-- **General Degree-Bounded Substitution for `PureNSRefutation` (`pureNS_subst_deg`):**
Substituting `sub : Fin n → MvPolynomial (Fin m) R` (with `∀ v, polyDeg (sub v) ≤ D`) maps any
`π : PureNSRefutation R axioms₁` into a `PureNSRefutation R axioms₂` of degree
`≤ D * π.deg + D_ax` whenever every substituted axiom `bind₁ sub g` (`g ∈ axioms₁`) has a
degree-`≤ D_ax` pure `NS` representation from `axioms₂`. -/
theorem pureNS_subst_deg {R : Type} [CommRing R] {n m D D_ax : Nat}
    {axioms₁ : List (MvPolynomial (Fin n) R)} {axioms₂ : List (MvPolynomial (Fin m) R)}
    (sub : Fin n → MvPolynomial (Fin m) R)
    (hD : ∀ v : Fin n, polyDeg (sub v) ≤ D)
    (hax : ∀ g ∈ axioms₁, PureNSDerivesAtDeg R axioms₂ D_ax (MvPolynomial.bind₁ sub g))
    (π : PureNSRefutation R axioms₁) :
    ∃ π' : PureNSRefutation R axioms₂, π'.deg ≤ D * π.deg + D_ax := by
  let coeffOf : (j : Fin axioms₁.length) → Fin axioms₂.length → MvPolynomial (Fin m) R :=
    fun j => Classical.choose (hax axioms₁[j.val] (List.getElem_mem j.isLt))
  have hcoeff_spec : ∀ j : Fin axioms₁.length,
      (∑ r : Fin axioms₂.length, coeffOf j r * axioms₂[r.val]) =
        MvPolynomial.bind₁ sub axioms₁[j.val] ∧
      ∀ r : Fin axioms₂.length, coeffOf j r ≠ 0 → axioms₂[r.val] ≠ 0 →
        polyDeg (coeffOf j r) + polyDeg axioms₂[r.val] ≤ D_ax :=
    fun j => Classical.choose_spec (hax axioms₁[j.val] (List.getElem_mem j.isLt))
  let mult : Fin axioms₂.length → MvPolynomial (Fin m) R := fun r =>
    ∑ j : Fin axioms₁.length,
      if axioms₁[j.val] = 0 then 0
      else MvPolynomial.bind₁ sub (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * coeffOf j r
  let newPolys : List (MvPolynomial (Fin m) R) := (List.finRange axioms₂.length).map mult
  have hlen : newPolys.length = axioms₂.length := by simp [newPolys]
  have hsum : (∑ r : Fin axioms₂.length,
      (newPolys[r.val]'(by rw [hlen]; exact r.isLt)) * axioms₂[r.val]) = 1 := by
    have hget : ∀ r : Fin axioms₂.length,
        newPolys[r.val]'(by rw [hlen]; exact r.isLt) = mult r := fun r => by simp [newPolys]
    simp_rw [hget, mult, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin axioms₁.length,
        (∑ r : Fin axioms₂.length,
          (if axioms₁[j.val] = 0 then 0
           else MvPolynomial.bind₁ sub (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
             coeffOf j r) * axioms₂[r.val]) =
        MvPolynomial.bind₁ sub
          ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms₁[j.val]) := fun j => by
      by_cases ha0 : axioms₁[j.val] = 0
      · simp [ha0]
      · simp only [ha0, ↓reduceIte, mul_assoc]
        rw [← Finset.mul_sum, (hcoeff_spec j).1, map_mul]
    simp_rw [hinner, ← map_sum, π.sum_eq_one, map_one]
  refine ⟨⟨newPolys, hlen, hsum⟩, ?_⟩
  dsimp only [PureNSRefutation.deg]
  apply Finset.sup_le; intro r _
  have hget : newPolys[r.val]'(by rw [hlen]; exact r.isLt) = mult r := by simp [newPolys]
  rw [hget]
  split_ifs with hcond
  · exact Nat.zero_le _
  · push Not at hcond
    have hsupD : (Finset.univ.sup fun v : Fin n => polyDeg (sub v)) ≤ D :=
      Finset.sup_le fun v _ => hD v
    have hex_nz : ∃ j₀ : Fin axioms₁.length,
        axioms₁[j₀.val] ≠ 0 ∧
        π.axPolys[j₀.val]'(by rw [π.axLen]; exact j₀.isLt) ≠ 0 ∧
        coeffOf j₀ r ≠ 0 := by
      by_contra hall; push Not at hall; apply hcond.1
      dsimp only [mult]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases ha0 : axioms₁[j.val] = 0
      · simp [ha0]
      · simp only [ha0, ↓reduceIte]
        by_cases hp0 : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0
        · simp [hp0]
        · simp [hall j ha0 hp0]
    obtain ⟨j₀, _, _, hcj0⟩ := hex_nz
    have hax2_le : polyDeg axioms₂[r.val] ≤ D_ax := by
      have h := (hcoeff_spec j₀).2 r hcj0 hcond.2; omega
    have hmult_le : polyDeg (mult r) ≤ D * π.deg + (D_ax - polyDeg axioms₂[r.val]) := by
      dsimp only [mult]
      refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun j _ => ?_)
      by_cases ha0 : axioms₁[j.val] = 0
      · simp [ha0, polyDeg]
      · simp only [ha0, ↓reduceIte]
        let pj := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
        by_cases hp0 : pj = 0
        · change polyDeg (MvPolynomial.bind₁ sub pj * coeffOf j r) ≤ _
          simp [hp0, polyDeg]
        · by_cases hc0 : coeffOf j r = 0
          · simp [hc0, polyDeg]
          · have hp_deg : polyDeg pj ≤ π.deg := by
              have hsup := Finset.le_sup (f := fun k : Fin axioms₁.length =>
                let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
                if p = 0 ∨ axioms₁[k.val] = 0 then 0 else polyDeg p + polyDeg axioms₁[k.val])
                (Finset.mem_univ j)
              have hcondj : ¬ (pj = 0 ∨ axioms₁[j.val] = 0) := by tauto
              change (if pj = 0 ∨ axioms₁[j.val] = 0 then 0 else polyDeg pj + polyDeg axioms₁[j.val]) ≤ π.deg at hsup
              simp only [hcondj, ↓reduceIte] at hsup
              exact le_trans (Nat.le_add_right _ _) hsup
            have hbp_deg : polyDeg (MvPolynomial.bind₁ sub pj) ≤ D * π.deg :=
              le_trans (polyDeg_bind₁_le sub pj)
                (le_trans (Nat.mul_le_mul_left _ hsupD)
                  (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left D hp_deg))
            have hcj_deg : polyDeg (coeffOf j r) + polyDeg axioms₂[r.val] ≤ D_ax :=
              (hcoeff_spec j).2 r hc0 hcond.2
            have hm := polyDeg_mul_le' (MvPolynomial.bind₁ sub pj) (coeffOf j r)
            change polyDeg (MvPolynomial.bind₁ sub pj * coeffOf j r) ≤ _
            omega
    change polyDeg (mult r) + polyDeg axioms₂[r.val] ≤ D * π.deg + D_ax
    omega

/-- Monotonicity of `PureNSDerivesAtDeg` in the degree bound. -/
theorem pureNSDerives_mono {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d₁ d₂ : Nat} {p : MvPolynomial (Fin n) R}
    (hle : d₁ ≤ d₂) (h : PureNSDerivesAtDeg R axioms d₁ p) :
    PureNSDerivesAtDeg R axioms d₂ p := by
  rcases h with ⟨c, hsum, hdeg⟩
  exact ⟨c, hsum, fun j hcj haj => le_trans (hdeg j hcj haj) hle⟩

/-- Zero is representable in `PureNSDerivesAtDeg` at every degree. -/
theorem pureNSDerives_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) :
    PureNSDerivesAtDeg R axioms d 0 :=
  ⟨fun _ => 0, by simp, fun _ h => absurd rfl h⟩

/-- Every axiom `f ∈ axioms` is representable in `PureNSDerivesAtDeg` at degree `≥ polyDeg f`. -/
theorem pureNSDerives_axiom {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ axioms) (hdeg : polyDeg f ≤ d) :
    PureNSDerivesAtDeg R axioms d f := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  let jFin : Fin axioms.length := ⟨j, hj⟩
  refine ⟨fun k => if k = jFin then 1 else 0, by simp [jFin], ?_⟩
  intro k hck _
  by_cases hk : k = jFin
  · subst hk; simp only [↓reduceIte, polyDeg_one_eq, zero_add]; exact hdeg
  · simp only [hk, ↓reduceIte] at hck; exact absurd rfl hck

/-- Addition preserves `PureNSDerivesAtDeg`. -/
theorem pureNSDerives_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PureNSDerivesAtDeg R axioms d p) (hq : PureNSDerivesAtDeg R axioms d q) :
    PureNSDerivesAtDeg R axioms d (p + q) := by
  rcases hp with ⟨c₁, hs₁, hd₁⟩
  rcases hq with ⟨c₂, hs₂, hd₂⟩
  refine ⟨fun j => c₁ j + c₂ j, by simp_rw [add_mul, Finset.sum_add_distrib, hs₁, hs₂], ?_⟩
  intro j hnz haj
  dsimp only at hnz ⊢
  by_cases h1 : c₁ j = 0
  · rw [h1, zero_add] at hnz ⊢; exact hd₂ j hnz haj
  · by_cases h2 : c₂ j = 0
    · rw [h2, add_zero] at hnz ⊢; exact hd₁ j hnz haj
    · have h1d := hd₁ j h1 haj; have h2d := hd₂ j h2 haj
      have ha := polyDeg_add_le' (c₁ j) (c₂ j); omega

/-- Negation preserves `PureNSDerivesAtDeg`. -/
theorem pureNSDerives_neg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p : MvPolynomial (Fin n) R}
    (hp : PureNSDerivesAtDeg R axioms d p) :
    PureNSDerivesAtDeg R axioms d (-p) := by
  rcases hp with ⟨c, hs, hd⟩
  refine ⟨fun j => -c j, by simp_rw [neg_mul, Finset.sum_neg_distrib, hs], ?_⟩
  intro j hnz haj
  dsimp only at hnz ⊢
  have hcj : c j ≠ 0 := fun h => hnz (by simp [h])
  rw [polyDeg_neg]; exact hd j hcj haj

/-- Subtraction preserves `PureNSDerivesAtDeg`. -/
theorem pureNSDerives_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PureNSDerivesAtDeg R axioms d p) (hq : PureNSDerivesAtDeg R axioms d q) :
    PureNSDerivesAtDeg R axioms d (p - q) := by
  rw [sub_eq_add_neg]; exact pureNSDerives_add hp (pureNSDerives_neg hq)

/-- Scalar multiplication preserves `PureNSDerivesAtDeg`. -/
theorem pureNSDerives_smul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} (a : R) {p : MvPolynomial (Fin n) R}
    (hp : PureNSDerivesAtDeg R axioms d p) :
    PureNSDerivesAtDeg R axioms d (a • p) := by
  rcases hp with ⟨c, hs, hd⟩
  refine ⟨fun j => a • c j, by simp_rw [smul_mul_assoc, ← Finset.smul_sum, hs], ?_⟩
  intro j hnz haj
  dsimp only at hnz ⊢
  have hcj : c j ≠ 0 := fun h => hnz (by simp [h])
  exact le_trans (Nat.add_le_add_right (polyDeg_smul_le' a (c j)) _) (hd j hcj haj)

/-- Finite sums preserve `PureNSDerivesAtDeg`. -/
theorem pureNSDerives_sum {R ι : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, PureNSDerivesAtDeg R axioms d (f i)) :
    PureNSDerivesAtDeg R axioms d (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using pureNSDerives_zero axioms d
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact pureNSDerives_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Multiplying a `PureNSDerivesAtDeg` witness by `q` raises degree by at most `polyDeg q`. -/
theorem pureNSDerives_mul_poly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat}
    (q : MvPolynomial (Fin n) R) {p : MvPolynomial (Fin n) R}
    (hp : PureNSDerivesAtDeg R axioms d p) :
    PureNSDerivesAtDeg R axioms (d + polyDeg q) (q * p) := by
  rcases hp with ⟨c, hs, hd⟩
  refine ⟨fun j => q * c j, by simp_rw [mul_assoc, ← Finset.mul_sum, hs], ?_⟩
  intro j hnz haj
  dsimp only at hnz ⊢
  have hcj : c j ≠ 0 := fun h => hnz (by simp [h])
  have hle := hd j hcj haj; have hm := polyDeg_mul_le' q (c j); omega

/-- Every `PureNSDerivesAtDeg R axioms d p` implies `PurePCDerivesAtDeg R axioms d p`. -/
theorem pureNSDerives_to_purePC {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p : MvPolynomial (Fin n) R}
    (h : PureNSDerivesAtDeg R axioms d p) :
    PurePCDerivesAtDeg R axioms d p := by
  rcases h with ⟨c, hsum, hdeg⟩
  rw [← hsum]
  refine purePCDerives_sum Finset.univ _ fun j _ => ?_
  by_cases hcj : c j = 0
  · rw [hcj, zero_mul]; exact purePCDerives_zero axioms d
  · by_cases haj : axioms[j.val] = 0
    · rw [haj, mul_zero]; exact purePCDerives_zero axioms d
    · have hle := hdeg j hcj haj
      exact purePCDerives_mul_poly (c j)
        (purePCDerives_axiom (List.getElem_mem j.isLt) (by omega)) hle

/-- If `axioms` explicitly contains every Boolean axiom `X i ^ 2 - X i`, then any
`AlgNSRefutation R axioms` compiles into a `PureNSRefutation R axioms` of degree `≤ π.deg`. -/
theorem algNS_to_pureNS_of_bool_mem {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (hbool : ∀ i : Fin n, ∃ j : Fin axioms.length,
      axioms[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i)
    (π : AlgNSRefutation R axioms) :
    ∃ π' : PureNSRefutation R axioms, π'.deg ≤ π.deg := by
  have hder : PureNSDerivesAtDeg R axioms π.deg 1 := by
    rw [← π.sum_eq_one]
    refine pureNSDerives_add ?_ ?_
    · refine pureNSDerives_sum Finset.univ _ fun j _ => ?_
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      by_cases hp0 : p = 0
      · change PureNSDerivesAtDeg R axioms π.deg (p * axioms[j.val])
        rw [hp0, zero_mul]; exact pureNSDerives_zero axioms π.deg
      · by_cases ha0 : axioms[j.val] = 0
        · rw [ha0, mul_zero]; exact pureNSDerives_zero axioms π.deg
        · have hsup := Finset.le_sup (f := fun k : Fin axioms.length =>
            let pk := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
            if pk = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg pk + polyDeg axioms[k.val])
            (Finset.mem_univ j)
          have hcond : ¬ (p = 0 ∨ axioms[j.val] = 0) := by tauto
          change (if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val]) ≤ _ at hsup
          simp only [hcond, ↓reduceIte] at hsup
          have hle : polyDeg p + polyDeg axioms[j.val] ≤ π.deg := le_trans hsup (le_max_left _ _)
          have hax := pureNSDerives_axiom (axioms := axioms) (d := polyDeg axioms[j.val])
            (List.getElem_mem j.isLt) (le_refl _)
          exact pureNSDerives_mono (by omega) (pureNSDerives_mul_poly p hax)
    · refine pureNSDerives_sum Finset.univ _ fun i _ => ?_
      by_cases hb0 : π.boolPolys i = 0
      · rw [hb0, zero_mul]; exact pureNSDerives_zero axioms π.deg
      · obtain ⟨j, hj⟩ := hbool i
        have hsup := Finset.le_sup (f := fun k : Fin n =>
          if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ i)
        simp only [hb0, ↓reduceIte] at hsup
        have hle : polyDeg (π.boolPolys i) + 2 ≤ π.deg := le_trans hsup (le_max_right _ _)
        have hax : PureNSDerivesAtDeg R axioms 2 (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
          rw [← hj]; exact pureNSDerives_axiom (List.getElem_mem j.isLt)
            (by rw [hj]; exact polyDeg_boolAx_le' i)
        exact pureNSDerives_mono (by omega) (pureNSDerives_mul_poly (π.boolPolys i) hax)
  rcases hder with ⟨c, hsum, hdeg⟩
  let newPolys := (List.finRange axioms.length).map c
  have hlen : newPolys.length = axioms.length := by simp [newPolys]
  have hget : ∀ j : Fin axioms.length, newPolys[j.val]'(by rw [hlen]; exact j.isLt) = c j :=
    fun j => by simp [newPolys]
  refine ⟨⟨newPolys, hlen, by simp_rw [hget]; exact hsum⟩, ?_⟩
  dsimp only [PureNSRefutation.deg]
  apply Finset.sup_le; intro j _
  rw [hget]; split_ifs with hcond
  · exact Nat.zero_le _
  · push Not at hcond; exact hdeg j hcond.1 hcond.2

end PureAlgebraicSystems

/-! ## Section 2: Boolean-Indicator Algebraic Encoding (`kColorBoolPoly`) -/

section BooleanIndicatorEncoding

/-- Explicit Boolean axioms `x_{v, c}^2 - x_{v, c}` for all `n * k` color indicator variables. -/
noncomputable def kColorBoolAxioms (F : Type) [CommRing F] (n k : Nat) :
    List (MvPolynomial (Fin (n * k)) F) :=
  (List.finRange (n * k)).map fun idx => MvPolynomial.X idx ^ 2 - MvPolynomial.X idx

/-- Vertex-existence (totality) linear polynomials `(∑_{c : Fin k} x_{v, c}) - 1`. -/
noncomputable def kColorTotalityPolys (F : Type) [CommRing F] (n k : Nat) :
    List (MvPolynomial (Fin (n * k)) F) :=
  (List.finRange n).map fun v =>
    (∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) - 1

/-- Vertex-uniqueness (at-most-one) quadratic polynomials `x_{v, c₁} * x_{v, c₂}` for `c₁ < c₂`. -/
noncomputable def kColorUniquePolys (F : Type) [CommRing F] (n k : Nat) :
    List (MvPolynomial (Fin (n * k)) F) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange k).flatMap fun c₁ =>
      ((List.finRange k).filter fun c₂ => decide (c₁.val < c₂.val)).map fun c₂ =>
        (MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
          MvPolynomial.X (colorVar k v c₂)

/-- Edge-conflict quadratic polynomials `x_{u, c} * x_{v, c}` for `{u, v} ∈ E(G)` and `c : Fin k`. -/
noncomputable def kColorEdgePolys (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) : List (MvPolynomial (Fin (n * k)) F) :=
  (orderedEdges G).flatMap fun e =>
    (List.finRange k).map fun c =>
      (MvPolynomial.X (colorVar k e.1 c) : MvPolynomial (Fin (n * k)) F) *
        MvPolynomial.X (colorVar k e.2 c)

/-- **Boolean-Indicator Polynomial Encoding of Graph `k`-Colorability (`kColorBoolPoly F G k`):**
Concatenation of Boolean axioms `x_{v, c}^2 - x_{v, c}`, vertex-existence axioms
`(∑_c x_{v, c}) - 1`, vertex-uniqueness axioms `x_{v, c₁} x_{v, c₂}` (`c₁ < c₂`), and
edge-conflict axioms `x_{u, c} x_{v, c}`. -/
noncomputable def kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) : List (MvPolynomial (Fin (n * k)) F) :=
  kColorBoolAxioms F n k ++ kColorTotalityPolys F n k ++
    kColorUniquePolys F n k ++ kColorEdgePolys F G k

/-- Every Boolean axiom `X i ^ 2 - X i` occurs explicitly in `kColorBoolPoly F G k`. -/
theorem kColorBoolPoly_has_bool_axioms (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) :
    ∀ i : Fin (n * k), ∃ j : Fin (kColorBoolPoly F G k).length,
      (kColorBoolPoly F G k).get j = MvPolynomial.X i ^ 2 - MvPolynomial.X i := by
  intro i
  have hmem : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (n * k)) F) ∈
      kColorBoolPoly F G k := by
    dsimp only [kColorBoolPoly, kColorBoolAxioms]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨j, hj⟩, heq⟩

/-- Every vertex-existence axiom `(∑_c x_{v, c}) - 1` belongs to `kColorBoolPoly F G k`. -/
theorem totalityPoly_mem_kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (v : Fin n) :
    ((∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) - 1) ∈
      kColorBoolPoly F G k := by
  dsimp only [kColorBoolPoly, kColorTotalityPolys]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)))

/-- Every vertex-uniqueness axiom `x_{v, c₁} * x_{v, c₂}` (`c₁ < c₂`) belongs to
`kColorBoolPoly F G k`. -/
theorem uniquePoly_mem_kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (v : Fin n) {c₁ c₂ : Fin k} (hlt : c₁.val < c₂.val) :
    ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
      MvPolynomial.X (colorVar k v c₂)) ∈ kColorBoolPoly F G k := by
  dsimp only [kColorBoolPoly, kColorUniquePolys]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
  refine List.mem_flatMap.mpr ⟨c₁, List.mem_finRange c₁, ?_⟩
  exact List.mem_map.mpr ⟨c₂, List.mem_filter.mpr ⟨List.mem_finRange c₂, decide_eq_true hlt⟩, rfl⟩

/-- Every edge-conflict axiom `x_{u, c} * x_{v, c}` for `u.val < v.val` and `G.adj u v = true`
belongs to `kColorBoolPoly F G k`. -/
theorem edgePoly_mem_kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) {u v : Fin n} (hlt : u.val < v.val)
    (hadj : G.adj u v = true) (c : Fin k) :
    ((MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) *
      MvPolynomial.X (colorVar k v c)) ∈ kColorBoolPoly F G k := by
  dsimp only [kColorBoolPoly, kColorEdgePolys]
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨(u, v), (mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩, ?_⟩
  exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩

/-- Every pair `x_{v, c₁} * x_{v, c₂}` (`c₁ ≠ c₂`) belongs to `kColorBoolPoly F G k`. -/
theorem uniquePoly_ne_mem_kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (v : Fin n) {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂) :
    ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
      MvPolynomial.X (colorVar k v c₂)) ∈ kColorBoolPoly F G k := by
  have hne' : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
  · exact uniquePoly_mem_kColorBoolPoly F G k v hlt
  · have h := uniquePoly_mem_kColorBoolPoly F G k v hgt
    have hc : (MvPolynomial.X (colorVar k v c₂) : MvPolynomial (Fin (n * k)) F) *
        MvPolynomial.X (colorVar k v c₁) =
        MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂) := mul_comm _ _
    rwa [hc] at h

/-- Every edge conflict `x_{u, c} * x_{v, c}` for `G.adj u v = true` belongs to
`kColorBoolPoly F G k` (in either endpoint order). -/
theorem edgePoly_adj_mem_kColorBoolPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) {u v : Fin n} (hadj : G.adj u v = true) (c : Fin k) :
    ((MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) *
      MvPolynomial.X (colorVar k v c)) ∈ kColorBoolPoly F G k := by
  have hne : u ≠ v := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact edgePoly_mem_kColorBoolPoly F G k hlt hadj c
  · have h := edgePoly_mem_kColorBoolPoly F G k hgt (by rw [G.symm]; exact hadj) c
    have hc : (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F) *
        MvPolynomial.X (colorVar k u c) =
        MvPolynomial.X (colorVar k u c) * MvPolynomial.X (colorVar k v c) := mul_comm _ _
    rwa [hc] at h

/-- **Exact Semantic Equivalence of `kColorBoolPoly` (`kColorBoolPoly_sat_iff_kColorable`):**
over any field `[Field F]`, the system `kColorBoolPoly F G k` has a common zero in `F^{n k}` if
and only if `G` is properly `k`-colorable. -/
theorem kColorBoolPoly_sat_iff_kColorable (F : Type) [Field F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) :
    (∃ x : Fin (n * k) → F, ∀ f ∈ kColorBoolPoly F G k, MvPolynomial.eval x f = 0) ↔
      IsKColorable G k := by
  constructor
  · rintro ⟨x, hx⟩
    have hbool : ∀ idx : Fin (n * k), x idx = 0 ∨ x idx = 1 := fun idx => by
      have h0 := hx (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) (by
        obtain ⟨j, hj⟩ := kColorBoolPoly_has_bool_axioms F G k idx
        rw [← hj]; exact List.get_mem _ j)
      simp only [map_sub, map_pow, MvPolynomial.eval_X] at h0
      have hfac : x idx * (x idx - 1) = 0 := by rw [mul_sub, mul_one, ← sq]; exact h0
      rcases mul_eq_zero.mp hfac with hz | ho
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp ho)
    have hex : ∀ v : Fin n, ∃ c : Fin k, x (colorVar k v c) = 1 := fun v => by
      have hsum := hx _ (totalityPoly_mem_kColorBoolPoly F G k v)
      simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one] at hsum
      by_contra hall; push Not at hall
      have h0 : (∑ c : Fin k, x (colorVar k v c)) = 0 :=
        Finset.sum_eq_zero fun c _ => (hbool (colorVar k v c)).resolve_right (hall c)
      rw [h0, zero_sub, neg_eq_zero] at hsum; exact one_ne_zero hsum
    refine ⟨fun v => Classical.choose (hex v), fun u v hadj heq => ?_⟩
    let c := Classical.choose (hex u)
    have hu1 : x (colorVar k u c) = 1 := Classical.choose_spec (hex u)
    have hv1 : x (colorVar k v c) = 1 := by
      have hv_spec := Classical.choose_spec (hex v)
      change Classical.choose (hex u) = Classical.choose (hex v) at heq
      rwa [← heq] at hv_spec
    have he := hx _ (edgePoly_adj_mem_kColorBoolPoly F G k hadj c)
    simp only [map_mul, MvPolynomial.eval_X, hu1, hv1, mul_one] at he
    exact one_ne_zero he
  · rintro ⟨χ, hχ⟩
    let x : Fin (n * k) → F := fun idx =>
      if χ (decodeColorVar idx).1 = (decodeColorVar idx).2 then 1 else 0
    have hx_cv : ∀ v c, x (colorVar k v c) = if χ v = c then 1 else 0 := fun v c => by
      simp [x, decodeColorVar_colorVar]
    refine ⟨x, fun f hf => ?_⟩
    dsimp only [kColorBoolPoly] at hf
    rcases List.mem_append.mp hf with h123 | hedge
    · rcases List.mem_append.mp h123 with h12 | huniq
      · rcases List.mem_append.mp h12 with hbool | htot
        · rcases List.mem_map.mp hbool with ⟨idx, _, rfl⟩
          simp only [map_sub, map_pow, MvPolynomial.eval_X, x]; split_ifs <;> simp
        · rcases List.mem_map.mp htot with ⟨v, _, rfl⟩
          simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, hx_cv]; simp
      · rcases List.mem_flatMap.mp huniq with ⟨v, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨c₂, hc₂, rfl⟩
        have hlt : c₁.val < c₂.val := of_decide_eq_true (List.mem_filter.mp hc₂).2
        have hne : c₁ ≠ c₂ := fun h => by subst h; omega
        simp only [map_mul, MvPolynomial.eval_X, hx_cv]
        by_cases h1 : χ v = c₁
        · have h2 : χ v ≠ c₂ := by rw [h1]; exact hne
          simp only [h1, hne, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
    · rcases List.mem_flatMap.mp hedge with ⟨e, he, h1⟩
      rcases List.mem_map.mp h1 with ⟨c, _, rfl⟩
      have hadj : G.adj e.1 e.2 = true := ((mem_orderedEdges_iff G e.1 e.2).mp he).2
      have hne : χ e.1 ≠ χ e.2 := hχ e.1 e.2 hadj
      simp only [map_mul, MvPolynomial.eval_X, hx_cv]
      by_cases h1 : χ e.1 = c
      · have h2 : χ e.2 ≠ c := fun h => hne (by rw [h1, h])
        simp [h1, h2]
      · simp [h1]

/-- **Exact Unsatisfiability Characterization (`kColorBoolPoly_unsat_iff_not_kColorable`):**
`kColorBoolPoly F G k` has no common zero over `F` iff `G` is not `k`-colorable. -/
theorem kColorBoolPoly_unsat_iff_not_kColorable (F : Type) [Field F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) :
    (¬ ∃ x : Fin (n * k) → F, ∀ f ∈ kColorBoolPoly F G k, MvPolynomial.eval x f = 0) ↔
      ¬ IsKColorable G k :=
  not_congr (kColorBoolPoly_sat_iff_kColorable F G k)

private theorem prod_one_sub_diff_one_ns {R : Type} [CommRing R] {m : Nat}
    (vars : List (Fin m)) :
    ∃ (c : Fin vars.length → MvPolynomial (Fin m) R),
      ((vars.map fun v => (1 : MvPolynomial (Fin m) R) - MvPolynomial.X v).prod - 1) =
        ∑ i : Fin vars.length, c i * MvPolynomial.X (vars.get i) ∧
      ∀ i : Fin vars.length, polyDeg (c i) + 1 ≤ vars.length := by
  induction vars with
  | nil => exact ⟨fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i⟩
  | cons v vs ih =>
      rcases ih with ⟨c, hsum, hdeg⟩
      let P : MvPolynomial (Fin m) R :=
        (vs.map fun u => (1 : MvPolynomial (Fin m) R) - MvPolynomial.X u).prod
      have hP_deg : polyDeg P ≤ vs.length := by
        clear hsum hdeg c; dsimp only [P]
        induction vs with
        | nil => simp [polyDeg]
        | cons u us ihu =>
            simp only [List.map_cons, List.prod_cons, List.length_cons]
            have h1u : polyDeg ((1 : MvPolynomial (Fin m) R) - MvPolynomial.X u) ≤ 1 :=
              le_trans (polyDeg_sub_le' _ _) (max_le (by rw [polyDeg_one_eq]; omega) (polyDeg_X_le u))
            have hm := polyDeg_mul_le' ((1 : MvPolynomial (Fin m) R) - MvPolynomial.X u)
              (us.map fun w => (1 : MvPolynomial (Fin m) R) - MvPolynomial.X w).prod
            omega
      refine ⟨fun i => Fin.cases (-P) (fun j => c j) i, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        change (1 - MvPolynomial.X v) * P - 1 =
          ∑ i : Fin (vs.length + 1), Fin.cases (-P) (fun j => c j) i * MvPolynomial.X ((v :: vs).get i)
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        have h0 : (v :: vs).get (0 : Fin (vs.length + 1)) = v := rfl
        have hs : ∀ j : Fin vs.length, (v :: vs).get j.succ = vs.get j := fun _ => rfl
        simp_rw [h0, hs]
        rw [← hsum]; ring
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cases_zero, polyDeg_neg, List.length_cons]; omega
        · intro j; simp only [Fin.cases_succ, List.length_cons]; have := hdeg j; omega

private theorem prod_one_sub_plus_sum_ns {R : Type} [CommRing R] {n k : Nat}
    {axioms : List (MvPolynomial (Fin (n * k)) R)} (v : Fin n)
    (huniq : ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
      ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) R) *
        MvPolynomial.X (colorVar k v c₂)) ∈ axioms) :
    ∀ (s : List (Fin k)), s.Nodup →
      PureNSDerivesAtDeg R axioms s.length
        ((s.map fun c => (1 : MvPolynomial (Fin (n * k)) R) - MvPolynomial.X (colorVar k v c)).prod +
          (s.map fun c => (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) R)).sum - 1) := by
  intro s
  induction s with
  | nil => intro _; simpa using pureNSDerives_zero axioms 0
  | cons c cs ih =>
      intro hnd
      have hc_not : c ∉ cs := (List.nodup_cons.mp hnd).1
      have hih := pureNSDerives_mono (Nat.le_succ cs.length) (ih (List.nodup_cons.mp hnd).2)
      let mapped := cs.map (colorVar k v)
      obtain ⟨q, hq_sum, hq_deg⟩ := prod_one_sub_diff_one_ns (R := R) mapped
      let P : MvPolynomial (Fin (n * k)) R :=
        (cs.map fun c' => (1 : MvPolynomial (Fin (n * k)) R) - MvPolynomial.X (colorVar k v c')).prod
      let S : MvPolynomial (Fin (n * k)) R :=
        (cs.map fun c' => (MvPolynomial.X (colorVar k v c') : MvPolynomial (Fin (n * k)) R)).sum
      have hid : ((1 - MvPolynomial.X (colorVar k v c)) * P + (MvPolynomial.X (colorVar k v c) + S) - 1) =
          (P + S - 1) - MvPolynomial.X (colorVar k v c) * (P - 1) := by ring
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      change PureNSDerivesAtDeg R axioms (cs.length + 1)
        ((1 - MvPolynomial.X (colorVar k v c)) * P + (MvPolynomial.X (colorVar k v c) + S) - 1)
      rw [hid]
      refine pureNSDerives_sub hih ?_
      have hP1 : P - 1 = ∑ i : Fin mapped.length, q i * MvPolynomial.X (mapped.get i) := by
        simpa [P, mapped, List.map_map, Function.comp_def] using hq_sum
      rw [hP1, Finset.mul_sum]
      refine pureNSDerives_sum Finset.univ _ fun i _ => ?_
      have hi_lt : i.val < cs.length := by simpa [mapped] using i.isLt
      let c' : Fin k := cs[i.val]'hi_lt
      have hne : c ≠ c' := fun h => hc_not (h ▸ List.getElem_mem hi_lt)
      have hget : mapped.get i = colorVar k v c' := by simp [mapped, c']
      rw [hget, show MvPolynomial.X (colorVar k v c) * (q i * MvPolynomial.X (colorVar k v c')) =
        q i * (MvPolynomial.X (colorVar k v c) * MvPolynomial.X (colorVar k v c')) by ring]
      have hax := pureNSDerives_axiom (huniq c c' hne) (polyDeg_X_mul_X_le' _ _)
      have hq_d := hq_deg i
      simp only [mapped, List.length_map] at hq_d
      exact pureNSDerives_mono (by omega) (pureNSDerives_mul_poly (q i) hax)

/-- **Mutual `PC_F` and `AlgNS_F` Equivalence Between `kColorBoolPoly` and `kColorFuncCNF`
(`kColorBoolPoly_pc_equiv_kColorFuncCNF`):**
Over every `[Field F]`, `kColorBoolPoly F G k` and `(kColorFuncCNF G k).map (clausePoly F)`
mutually simulate each other in `PC_F` (degree `≤ max (max 2 k) (d + 1)`) and in `AlgNS_F`
(degree `≤ d + max 2 k`). -/
theorem kColorBoolPoly_pc_equiv_kColorFuncCNF (F : Type) [Field F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) :
    (∀ π : PCProof F ((kColorFuncCNF G k).map (clausePoly F)),
      ∃ π' : PCProof F (kColorBoolPoly F G k), π'.deg ≤ max (max 2 k) (π.deg + 1)) ∧
    (∀ π : PCProof F (kColorBoolPoly F G k),
      ∃ π' : PCProof F ((kColorFuncCNF G k).map (clausePoly F)),
        π'.deg ≤ max (max 2 k) (π.deg + 1)) ∧
    (∀ π : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
      ∃ π' : AlgNSRefutation F (kColorBoolPoly F G k), π'.deg ≤ π.deg + max 2 k) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G k),
      ∃ π' : AlgNSRefutation F ((kColorFuncCNF G k).map (clausePoly F)),
        π'.deg ≤ π.deg + max 2 k) := by
  let axiomsB := kColorBoolPoly F G k
  let axiomsF := (kColorFuncCNF G k).map (clausePoly F)
  let augF := axiomsF ++ kColorBoolAxioms F n k
  have hmem_F_uniq_lt : ∀ (v : Fin n) {c₁ c₂ : Fin k}, c₁.val < c₂.val →
      ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
        MvPolynomial.X (colorVar k v c₂)) ∈ axiomsF := fun v {c₁ c₂} hlt => by
    refine List.mem_map.mpr ⟨atMostOneClause k v c₁ c₂, ?_, by simp [atMostOneClause, clausePoly, litPoly]⟩
    dsimp only [kColorFuncCNF, kColorAtMostOneClauses]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
    refine List.mem_flatMap.mpr ⟨c₁, List.mem_finRange c₁, ?_⟩
    exact List.mem_map.mpr ⟨c₂, List.mem_filter.mpr ⟨List.mem_finRange c₂, decide_eq_true hlt⟩, rfl⟩
  have hmem_F_uniq : ∀ (v : Fin n) (c₁ c₂ : Fin k), c₁ ≠ c₂ →
      ((MvPolynomial.X (colorVar k v c₁) : MvPolynomial (Fin (n * k)) F) *
        MvPolynomial.X (colorVar k v c₂)) ∈ axiomsF := fun v c₁ c₂ hne => by
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hmem_F_uniq_lt v hlt
    · have h := hmem_F_uniq_lt v hgt
      have hc : (MvPolynomial.X (colorVar k v c₂) : MvPolynomial (Fin (n * k)) F) *
          MvPolynomial.X (colorVar k v c₁) =
          MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂) := mul_comm _ _
      rwa [hc] at h
  have hmem_F_edge : ∀ {u v : Fin n}, u.val < v.val → G.adj u v = true → ∀ c : Fin k,
      ((MvPolynomial.X (colorVar k u c) : MvPolynomial (Fin (n * k)) F) *
        MvPolynomial.X (colorVar k v c)) ∈ axiomsF := fun {u v} hlt hadj c =>
    List.mem_map.mpr ⟨edgeConflictClause k u v c,
      List.mem_append_left _ (edgeConflictClause_mem_kColorCNF G k hlt hadj c),
      by simp [edgeConflictClause, clausePoly, litPoly]⟩
  have hmem_F_tot : ∀ v : Fin n,
      ((List.finRange k).map fun c =>
        (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod ∈ axiomsF := fun v => by
    refine List.mem_map.mpr ⟨colorTotalityClause k v,
      List.mem_append_left _ (colorTotalityClause_mem_kColorCNF G k v), ?_⟩
    simp [colorTotalityClause, clausePoly, litPoly, List.map_map]; rfl
  have hsum_finRange : ∀ v : Fin n,
      ((List.finRange k).map fun c =>
        (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)).sum =
      ∑ c : Fin k, MvPolynomial.X (colorVar k v c) := fun v => by
    rw [Fin.sum_univ_def]
  have hF_to_B : ∀ f ∈ augF, PureNSDerivesAtDeg F axiomsB (max 2 k) f := by
    intro f hf
    rcases List.mem_append.mp hf with hfF | hfBool
    · rcases List.mem_map.mp hfF with ⟨cl, hcl, rfl⟩
      dsimp only [kColorFuncCNF, kColorCNF] at hcl
      rcases List.mem_append.mp hcl with hce | hamo
      · rcases List.mem_append.mp hce with htot | hedge
        · rcases List.mem_map.mp htot with ⟨v, _, rfl⟩
          have hcl_eq : clausePoly F (colorTotalityClause k v) =
              ((List.finRange k).map fun c =>
                (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod := by
            simp [colorTotalityClause, clausePoly, litPoly, List.map_map]; rfl
          rw [hcl_eq]
          have hdiff := prod_one_sub_plus_sum_ns (axioms := axiomsB) v
            (fun c₁ c₂ hne => uniquePoly_ne_mem_kColorBoolPoly F G k v hne)
            (List.finRange k) (List.nodup_finRange k)
          rw [List.length_finRange, hsum_finRange] at hdiff
          have htot_ax := pureNSDerives_axiom (d := max 2 k) (totalityPoly_mem_kColorBoolPoly F G k v)
            (le_trans (polyDeg_sum_X_sub_one_le' Finset.univ (colorVar k v)) (by omega))
          have hid : ((List.finRange k).map fun c =>
              (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod =
              (((List.finRange k).map fun c =>
                (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod +
                (∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1) -
              ((∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1) := by ring
          rw [hid]
          exact pureNSDerives_sub (pureNSDerives_mono (le_max_right _ _) hdiff) htot_ax
        · rcases List.mem_flatMap.mp hedge with ⟨e, he, h1⟩
          rcases List.mem_map.mp h1 with ⟨c, _, rfl⟩
          have hcl_eq : clausePoly F (edgeConflictClause k e.1 e.2 c) =
              MvPolynomial.X (colorVar k e.1 c) * MvPolynomial.X (colorVar k e.2 c) := by
            simp [edgeConflictClause, clausePoly, litPoly]
          rw [hcl_eq]
          have he' := (mem_orderedEdges_iff G e.1 e.2).mp he
          exact pureNSDerives_axiom (edgePoly_mem_kColorBoolPoly F G k he'.1 he'.2 c)
            (le_trans (polyDeg_X_mul_X_le' _ _) (le_max_left _ _))
      · rcases List.mem_flatMap.mp hamo with ⟨v, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨c₂, hc₂, rfl⟩
        have hlt : c₁.val < c₂.val := of_decide_eq_true (List.mem_filter.mp hc₂).2
        have hcl_eq : clausePoly F (atMostOneClause k v c₁ c₂) =
            MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂) := by
          simp [atMostOneClause, clausePoly, litPoly]
        rw [hcl_eq]
        exact pureNSDerives_axiom (uniquePoly_mem_kColorBoolPoly F G k v hlt)
          (le_trans (polyDeg_X_mul_X_le' _ _) (le_max_left _ _))
    · rcases List.mem_map.mp hfBool with ⟨idx, _, rfl⟩
      obtain ⟨j, hj⟩ := kColorBoolPoly_has_bool_axioms F G k idx
      exact pureNSDerives_axiom (hj ▸ List.get_mem _ j)
        (le_trans (polyDeg_boolAx_le' idx) (le_max_left _ _))
  have hB_to_augF : ∀ f ∈ axiomsB, PureNSDerivesAtDeg F augF (max 2 k) f := by
    intro f hf
    dsimp only [axiomsB, kColorBoolPoly] at hf
    rcases List.mem_append.mp hf with h123 | hedge
    · rcases List.mem_append.mp h123 with h12 | huniq
      · rcases List.mem_append.mp h12 with hbool | htot
        · rcases List.mem_map.mp hbool with ⟨idx, _, rfl⟩
          exact pureNSDerives_axiom (List.mem_append_right _
            (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩))
            (le_trans (polyDeg_boolAx_le' idx) (le_max_left _ _))
        · rcases List.mem_map.mp htot with ⟨v, _, rfl⟩
          have hdiff := prod_one_sub_plus_sum_ns (axioms := augF) v
            (fun c₁ c₂ hne => List.mem_append_left _ (hmem_F_uniq v c₁ c₂ hne))
            (List.finRange k) (List.nodup_finRange k)
          rw [List.length_finRange, hsum_finRange] at hdiff
          have hpl : ∀ l : List (Fin k), polyDeg ((l.map fun c =>
              (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod) ≤ l.length := by
            intro l
            induction l with
            | nil => simp [polyDeg]
            | cons c cs ihc =>
                simp only [List.map_cons, List.prod_cons, List.length_cons]
                have h1c : polyDeg ((1 : MvPolynomial (Fin (n * k)) F) -
                    MvPolynomial.X (colorVar k v c)) ≤ 1 :=
                  le_trans (polyDeg_sub_le' _ _) (max_le (by rw [polyDeg_one_eq]; omega) (polyDeg_X_le _))
                have hm := polyDeg_mul_le' ((1 : MvPolynomial (Fin (n * k)) F) -
                  MvPolynomial.X (colorVar k v c))
                  (cs.map fun c' => (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c')).prod
                omega
          have hprod_deg := hpl (List.finRange k)
          rw [List.length_finRange] at hprod_deg
          have hprod_ax := pureNSDerives_axiom (axioms := augF) (d := max 2 k)
            (List.mem_append_left (kColorBoolAxioms F n k) (hmem_F_tot v))
            (le_trans hprod_deg (le_max_right 2 k))
          have hid : ((∑ c : Fin k, (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) - 1) =
              (((List.finRange k).map fun c =>
                (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod +
                (∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1) -
              ((List.finRange k).map fun c =>
                (1 : MvPolynomial (Fin (n * k)) F) - MvPolynomial.X (colorVar k v c)).prod := by ring
          rw [hid]
          exact pureNSDerives_sub (pureNSDerives_mono (le_max_right _ _) hdiff) hprod_ax
      · rcases List.mem_flatMap.mp huniq with ⟨v, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨c₂, hc₂, rfl⟩
        have hne : c₁ ≠ c₂ := fun h => by
          have := of_decide_eq_true (List.mem_filter.mp hc₂).2; subst h; omega
        exact pureNSDerives_axiom (List.mem_append_left _ (hmem_F_uniq v c₁ c₂ hne))
          (le_trans (polyDeg_X_mul_X_le' _ _) (le_max_left _ _))
    · rcases List.mem_flatMap.mp hedge with ⟨e, he, h1⟩
      rcases List.mem_map.mp h1 with ⟨c, _, rfl⟩
      have he' := (mem_orderedEdges_iff G e.1 e.2).mp he
      exact pureNSDerives_axiom (List.mem_append_left _ (hmem_F_edge he'.1 he'.2 c))
        (le_trans (polyDeg_X_mul_X_le' _ _) (le_max_left _ _))
  have haugF_has_bool : ∀ i : Fin (n * k), ∃ j : Fin augF.length,
      augF[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i := fun i => by
    have hm : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (n * k)) F) ∈ augF :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hj⟩, heq⟩
  have hpcF_to_pureAugF : ∀ π : PCProof F axiomsF,
      ∃ π' : PurePCProof F augF, π'.deg = π.deg := fun π => by
    let conv : PCStep F (n * k) → PurePCStep F (n * k)
      | .axiomStep j => if j < axiomsF.length then .axiomStep j else .axiomStep augF.length
      | .boolStep i => .axiomStep (Classical.choose (haugF_has_bool i)).val
      | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
      | .mulVar i v => .mulVar i v
    have hlines : ∀ (steps : List (PCStep F (n * k))) (acc : List (MvPolynomial (Fin (n * k)) F)),
        purePcLinesAux augF acc (steps.map conv) = pcLinesAux axiomsF acc steps := by
      intro steps
      induction steps with
      | nil => intro acc; rfl
      | cons s ss ih =>
          intro acc
          simp only [List.map_cons, purePcLinesAux, pcLinesAux]
          have hev : purePcEvalStep augF acc (conv s) = pcEvalStep axiomsF acc s := by
            cases s with
            | axiomStep j =>
                dsimp only [conv]
                by_cases hj : j < axiomsF.length
                · simp only [hj, ↓reduceIte, purePcEvalStep, pcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hj]
                · simp only [hj, ↓reduceIte, purePcEvalStep, pcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (le_refl _), List.getElem?_eq_none (Nat.le_of_not_lt hj)]
            | boolStep i =>
                dsimp only [conv, purePcEvalStep, pcEvalStep]
                let j := Classical.choose (haugF_has_bool i)
                have hj := Classical.choose_spec (haugF_has_bool i)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
                exact hj
            | lincomb a i₁ b i₂ => rfl
            | mulVar i v => rfl
          rw [hev]; exact ih _
    refine ⟨⟨π.steps.map conv, by dsimp only [purePcLines]; rw [hlines]; exact π.last_one⟩, ?_⟩
    dsimp only [PurePCProof.deg, PCProof.deg, purePcLines, pcLines]; rw [hlines]
  have hpureAugF_to_pcF : ∀ π : PurePCProof F augF,
      ∃ π' : PCProof F axiomsF, π'.deg = π.deg := fun π => by
    let conv : PurePCStep F (n * k) → PCStep F (n * k)
      | .axiomStep j =>
          if hj : j < axiomsF.length then .axiomStep j
          else if hi : j - axiomsF.length < n * k then .boolStep ⟨j - axiomsF.length, hi⟩
          else .axiomStep j
      | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
      | .mulVar i v => .mulVar i v
    have hlines : ∀ (steps : List (PurePCStep F (n * k))) (acc : List (MvPolynomial (Fin (n * k)) F)),
        pcLinesAux axiomsF acc (steps.map conv) = purePcLinesAux augF acc steps := by
      intro steps
      induction steps with
      | nil => intro acc; rfl
      | cons s ss ih =>
          intro acc
          simp only [List.map_cons, pcLinesAux, purePcLinesAux]
          have hev : pcEvalStep axiomsF acc (conv s) = purePcEvalStep augF acc s := by
            cases s with
            | axiomStep j =>
                dsimp only [conv]
                by_cases hj : j < axiomsF.length
                · simp only [hj, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hj]
                · simp only [hj, ↓reduceDIte]
                  have hge : axiomsF.length ≤ j := Nat.le_of_not_lt hj
                  by_cases hi : j - axiomsF.length < n * k
                  · simp only [hi, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
                      List.getElem?_eq_getElem (by simp [kColorBoolAxioms, hi]), Option.getD_some]
                    simp [kColorBoolAxioms]
                  · simp only [hi, ↓reduceDIte, pcEvalStep, purePcEvalStep]
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_none hge,
                      List.getElem?_eq_none (by simp [augF, kColorBoolAxioms]; omega)]
            | lincomb a i₁ b i₂ => rfl
            | mulVar i v => rfl
          rw [hev]; exact ih _
    refine ⟨⟨π.steps.map conv, by dsimp only [pcLines]; rw [hlines]; exact π.last_one⟩, ?_⟩
    dsimp only [PCProof.deg, PurePCProof.deg, pcLines, purePcLines]; rw [hlines]
  have hid_bind : ∀ p : MvPolynomial (Fin (n * k)) F,
      MvPolynomial.bind₁ (MvPolynomial.X : Fin (n * k) → MvPolynomial (Fin (n * k)) F) p = p :=
    fun p => by rw [MvPolynomial.bind₁_X_left]; rfl
  have hB_bool : ∀ i : Fin (n * k), ∃ j : Fin axiomsB.length,
      axiomsB[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i :=
    fun i => kColorBoolPoly_has_bool_axioms F G k i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π
    rcases hpcF_to_pureAugF π with ⟨pi1, h1⟩
    rcases purePC_subst_deg (D := 1) (D_ax := max 2 k)
      (MvPolynomial.X : Fin (n * k) → MvPolynomial (Fin (n * k)) F)
      (fun v => polyDeg_X_le v)
      (fun f hf => by rw [hid_bind]; exact pureNSDerives_to_purePC (hF_to_B f hf)) pi1 with ⟨pi2, h2⟩
    let res := purePC_to_pc pi2
    exact ⟨res.1, by rw [res.2.1]; omega⟩
  · intro π
    let res1 := pc_to_purePC_of_bool_mem hB_bool π
    rcases purePC_subst_deg (D := 1) (D_ax := max 2 k)
      (MvPolynomial.X : Fin (n * k) → MvPolynomial (Fin (n * k)) F)
      (fun v => polyDeg_X_le v)
      (fun f hf => by rw [hid_bind]; exact pureNSDerives_to_purePC (hB_to_augF f hf)) res1.1 with ⟨pi2, h2⟩
    rcases hpureAugF_to_pcF pi2 with ⟨pi3, h3⟩
    exact ⟨pi3, by have h1 := res1.2.1; omega⟩
  · intro π
    have hsp : augF.length = axiomsF.length + n * k := by
      dsimp only [augF]; rw [List.length_append]; simp only [kColorBoolAxioms, List.length_map, List.length_finRange]
    have haxL : π.axPolys.length = axiomsF.length := π.axLen
    let augPolys := π.axPolys ++ (List.finRange (n * k)).map π.boolPolys
    have hlen : augPolys.length = augF.length := by
      dsimp only [augPolys]
      rw [List.length_append, List.length_map, List.length_finRange, haxL, hsp]
    have hgetP_l : ∀ (idx : Nat) (h1 : idx < augPolys.length) (h2 : idx < axiomsF.length),
        augPolys[idx]'h1 = π.axPolys[idx]'(by omega) := fun idx h1 h2 => by
      dsimp only [augPolys]; exact List.getElem_append_left (by omega)
    have hgetP_r : ∀ (idx : Nat) (h1 : idx < augPolys.length) (h2 : axiomsF.length ≤ idx)
        (h3 : idx - axiomsF.length < n * k),
        augPolys[idx]'h1 = π.boolPolys ⟨idx - axiomsF.length, h3⟩ := fun idx h1 h2 h3 => by
      dsimp only [augPolys]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_mk, haxL]
    have hgetA_l : ∀ (idx : Nat) (h1 : idx < augF.length) (h2 : idx < axiomsF.length),
        augF[idx]'h1 = axiomsF[idx]'h2 := fun idx h1 h2 => by
      dsimp only [augF]; exact List.getElem_append_left h2
    have hgetA_r : ∀ (idx : Nat) (h1 : idx < augF.length) (h2 : axiomsF.length ≤ idx)
        (h3 : idx - axiomsF.length < n * k),
        augF[idx]'h1 = MvPolynomial.X (⟨idx - axiomsF.length, h3⟩ : Fin (n * k)) ^ 2 -
          MvPolynomial.X ⟨idx - axiomsF.length, h3⟩ := fun idx h1 h2 h3 => by
      have h_app : augF[idx]'h1 =
          (List.map (fun i : Fin (n * k) =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (n * k)) F))
            (List.finRange (n * k))).get ⟨idx - axiomsF.length, by
              simp only [List.length_map, List.length_finRange]; exact h3⟩ := by
        rw [List.get_eq_getElem]
        dsimp only [augF, kColorBoolAxioms]; exact List.getElem_append_right h2
      rw [h_app, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]; rfl
    have hsum : (∑ j : Fin augF.length,
        (augPolys[j.val]'(by rw [hlen]; exact j.isLt)) * augF[j.val]) = 1 := by
      have hcast : (∑ j : Fin augF.length,
          (augPolys[j.val]'(by rw [hlen]; exact j.isLt)) * augF[j.val]) =
          ∑ j : Fin (axiomsF.length + n * k),
            (augPolys[j.val]'(by rw [hlen, hsp]; exact j.isLt)) *
              (augF[j.val]'(by rw [hsp]; exact j.isLt)) :=
        Finset.sum_equiv (finCongr hsp) (fun _ => by simp) (fun _ _ => rfl)
      rw [hcast, Fin.sum_univ_add]
      have hL : (∑ j : Fin axiomsF.length,
          (augPolys[(Fin.castAdd (n * k) j).val]'(by rw [hlen, hsp]; exact (Fin.castAdd (n * k) j).isLt)) *
            (augF[(Fin.castAdd (n * k) j).val]'(by rw [hsp]; exact (Fin.castAdd (n * k) j).isLt))) =
          ∑ j : Fin axiomsF.length,
            (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axiomsF[j.val] :=
        Finset.sum_congr rfl fun j _ => by
          change augPolys[j.val]'(by rw [hlen, hsp]; exact (Fin.castAdd (n * k) j).isLt) *
              augF[j.val]'(by rw [hsp]; exact (Fin.castAdd (n * k) j).isLt) = _
          rw [hgetP_l j.val _ j.isLt, hgetA_l j.val _ j.isLt]
      have hR : (∑ i : Fin (n * k),
          (augPolys[(Fin.natAdd axiomsF.length i).val]'(by rw [hlen, hsp]; exact (Fin.natAdd axiomsF.length i).isLt)) *
            (augF[(Fin.natAdd axiomsF.length i).val]'(by rw [hsp]; exact (Fin.natAdd axiomsF.length i).isLt))) =
          ∑ i : Fin (n * k), π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) :=
        Finset.sum_congr rfl fun i _ => by
          have hsub : axiomsF.length + i.val - axiomsF.length = i.val := Nat.add_sub_cancel_left _ _
          change augPolys[axiomsF.length + i.val]'_ * augF[axiomsF.length + i.val]'_ = _
          rw [hgetP_r (axiomsF.length + i.val) _ (Nat.le_add_right _ _) (by omega),
            hgetA_r (axiomsF.length + i.val) _ (Nat.le_add_right _ _) (by omega)]
          have hi_eq : (⟨axiomsF.length + i.val - axiomsF.length, by omega⟩ : Fin (n * k)) = i :=
            Fin.ext hsub
          rw [hi_eq]
      rw [hL, hR]; exact π.sum_eq_one
    let pi1 : PureNSRefutation F augF := ⟨augPolys, hlen, hsum⟩
    have hdeg1 : pi1.deg ≤ π.deg := by
      dsimp only [PureNSRefutation.deg, AlgNSRefutation.deg, pi1]
      apply Finset.sup_le; intro j _
      by_cases hj : j.val < axiomsF.length
      · rw [hgetP_l j.val _ hj, hgetA_l j.val _ hj]
        exact le_trans (Finset.le_sup (f := fun m : Fin axiomsF.length =>
          let p := π.axPolys[m.val]'(by rw [π.axLen]; exact m.isLt)
          if p = 0 ∨ axiomsF[m.val] = 0 then 0 else polyDeg p + polyDeg axiomsF[m.val])
          (Finset.mem_univ (⟨j.val, hj⟩ : Fin axiomsF.length))) (le_max_left _ _)
      · have hge : axiomsF.length ≤ j.val := Nat.le_of_not_lt hj
        have hi_lt : j.val - axiomsF.length < n * k := by have := j.isLt; omega
        let i : Fin (n * k) := ⟨j.val - axiomsF.length, hi_lt⟩
        rw [hgetP_r j.val _ hge hi_lt, hgetA_r j.val _ hge hi_lt]
        change (if π.boolPolys i = 0 ∨ MvPolynomial.X i ^ 2 - MvPolynomial.X i = 0 then 0
          else polyDeg (π.boolPolys i) + polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) ≤ _
        split_ifs with hc
        · exact Nat.zero_le _
        · push Not at hc
          have hsup := Finset.le_sup (f := fun m : Fin (n * k) =>
            if π.boolPolys m = 0 then 0 else polyDeg (π.boolPolys m) + 2) (Finset.mem_univ i)
          simp only [hc.1, ↓reduceIte] at hsup
          exact le_trans (Nat.add_le_add_left (polyDeg_boolAx_le' i) _) (le_trans hsup (le_max_right _ _))
    rcases pureNS_subst_deg (D := 1) (D_ax := max 2 k)
      (MvPolynomial.X : Fin (n * k) → MvPolynomial (Fin (n * k)) F)
      (fun v => polyDeg_X_le v) (fun f hf => by rw [hid_bind]; exact hF_to_B f hf) pi1 with ⟨pi2, h2⟩
    let res := pureNS_to_algNS pi2
    exact ⟨res.1, by rw [res.2.1]; omega⟩
  · intro π
    rcases algNS_to_pureNS_of_bool_mem hB_bool π with ⟨pi1, h1⟩
    rcases pureNS_subst_deg (D := 1) (D_ax := max 2 k)
      (MvPolynomial.X : Fin (n * k) → MvPolynomial (Fin (n * k)) F)
      (fun v => polyDeg_X_le v) (fun f hf => by rw [hid_bind]; exact hB_to_augF f hf) pi1 with ⟨pi2, h2⟩
    have hsp : augF.length = axiomsF.length + n * k := by
      dsimp only [augF]; rw [List.length_append]; simp only [kColorBoolAxioms, List.length_map, List.length_finRange]
    let axP : List (MvPolynomial (Fin (n * k)) F) :=
      (List.finRange axiomsF.length).map fun j =>
        pi2.axPolys[j.val]'(by rw [pi2.axLen, hsp]; omega)
    let bP : Fin (n * k) → MvPolynomial (Fin (n * k)) F := fun i =>
      pi2.axPolys[axiomsF.length + i.val]'(by rw [pi2.axLen, hsp]; omega)
    have hax_len : axP.length = axiomsF.length := by
      dsimp only [axP]; rw [List.length_map, List.length_finRange]
    have hgetA_l : ∀ (idx : Nat) (h1 : idx < augF.length) (h2 : idx < axiomsF.length),
        augF[idx]'h1 = axiomsF[idx]'h2 := fun idx h1 h2 => by
      dsimp only [augF]; exact List.getElem_append_left h2
    have hgetA_r : ∀ (idx : Nat) (h1 : idx < augF.length) (h2 : axiomsF.length ≤ idx)
        (h3 : idx - axiomsF.length < n * k),
        augF[idx]'h1 = MvPolynomial.X (⟨idx - axiomsF.length, h3⟩ : Fin (n * k)) ^ 2 -
          MvPolynomial.X ⟨idx - axiomsF.length, h3⟩ := fun idx h1 h2 h3 => by
      have h_app : augF[idx]'h1 =
          (List.map (fun i : Fin (n * k) =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (n * k)) F))
            (List.finRange (n * k))).get ⟨idx - axiomsF.length, by
              simp only [List.length_map, List.length_finRange]; exact h3⟩ := by
        rw [List.get_eq_getElem]
        dsimp only [augF, kColorBoolAxioms]; exact List.getElem_append_right h2
      rw [h_app, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]; rfl
    have hsum' : (∑ j : Fin axiomsF.length,
        (axP[j.val]'(by rw [hax_len]; exact j.isLt)) * axiomsF[j.val]) +
        (∑ i : Fin (n * k), bP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
      have hcast : (∑ j : Fin augF.length,
          (pi2.axPolys[j.val]'(by rw [pi2.axLen]; exact j.isLt)) * augF[j.val]) =
          ∑ j : Fin (axiomsF.length + n * k),
            (pi2.axPolys[j.val]'(by rw [pi2.axLen, hsp]; exact j.isLt)) *
              (augF[j.val]'(by rw [hsp]; exact j.isLt)) :=
        Finset.sum_equiv (finCongr hsp) (fun _ => by simp) (fun _ _ => rfl)
      have hadd := pi2.sum_eq_one
      rw [hcast, Fin.sum_univ_add] at hadd
      have hL : (∑ j : Fin axiomsF.length,
          (pi2.axPolys[(Fin.castAdd (n * k) j).val]'(by rw [pi2.axLen, hsp]; exact (Fin.castAdd (n * k) j).isLt)) *
            (augF[(Fin.castAdd (n * k) j).val]'(by rw [hsp]; exact (Fin.castAdd (n * k) j).isLt))) =
          ∑ j : Fin axiomsF.length,
            (axP[j.val]'(by rw [hax_len]; exact j.isLt)) * axiomsF[j.val] :=
        Finset.sum_congr rfl fun j _ => by
          change pi2.axPolys[j.val]'_ * augF[j.val]'_ = _
          rw [hgetA_l j.val _ j.isLt]
          have hax_eq : axP[j.val]'(by rw [hax_len]; exact j.isLt) =
              pi2.axPolys[j.val]'(by rw [pi2.axLen, hsp]; omega) := by
            dsimp only [axP]; rw [List.getElem_map, List.getElem_finRange]; rfl
          rw [hax_eq]
      have hR : (∑ i : Fin (n * k),
          (pi2.axPolys[(Fin.natAdd axiomsF.length i).val]'(by
            rw [pi2.axLen, hsp]; exact (Fin.natAdd axiomsF.length i).isLt)) *
            (augF[(Fin.natAdd axiomsF.length i).val]'(by
              rw [hsp]; exact (Fin.natAdd axiomsF.length i).isLt))) =
          ∑ i : Fin (n * k), bP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) :=
        Finset.sum_congr rfl fun i _ => by
          have hsub : axiomsF.length + i.val - axiomsF.length = i.val := Nat.add_sub_cancel_left _ _
          change pi2.axPolys[axiomsF.length + i.val]'_ * augF[axiomsF.length + i.val]'_ = _
          rw [hgetA_r (axiomsF.length + i.val) _ (Nat.le_add_right _ _) (by omega)]
          have hi_eq : (⟨axiomsF.length + i.val - axiomsF.length, by omega⟩ : Fin (n * k)) = i :=
            Fin.ext hsub
          rw [hi_eq]
      rw [← hL, ← hR]; exact hadd
    refine ⟨⟨axP, hax_len, bP, hsum'⟩, ?_⟩
    have hdeg_proj : (⟨axP, hax_len, bP, hsum'⟩ : AlgNSRefutation F axiomsF).deg ≤ pi2.deg := by
      dsimp only [AlgNSRefutation.deg, PureNSRefutation.deg]
      refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
      · let jA : Fin augF.length := ⟨j.val, by rw [hsp]; omega⟩
        have h1' : axP[j.val]'(by rw [hax_len]; exact j.isLt) =
            pi2.axPolys[jA.val]'(by rw [pi2.axLen]; exact jA.isLt) := by simp [axP, jA]
        have h2' : axiomsF[j.val] = augF[jA.val] := by
          simp [augF, jA, List.getElem_append_left]
        rw [h1', h2']
        exact Finset.le_sup (f := fun m : Fin augF.length =>
          let p := pi2.axPolys[m.val]'(by rw [pi2.axLen]; exact m.isLt)
          if p = 0 ∨ augF[m.val] = 0 then 0 else polyDeg p + polyDeg augF[m.val])
          (Finset.mem_univ jA)
      · split_ifs with hb0
        · exact Nat.zero_le _
        · let jB : Fin augF.length := ⟨axiomsF.length + i.val, by rw [hsp]; omega⟩
          have h1' : bP i = pi2.axPolys[jB.val]'(by rw [pi2.axLen]; exact jB.isLt) := rfl
          have h2' : augF[jB.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i := by
            simp [augF, kColorBoolAxioms, jB, List.getElem_append_right]
          have h1c : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin (n * k)) F).coeff
              (Finsupp.single i 2) = 1 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
          have h2c : (MvPolynomial.X i : MvPolynomial (Fin (n * k)) F).coeff
              (Finsupp.single i 2) = 0 := by
            rw [MvPolynomial.coeff_X]
            have hne_s : Finsupp.single i 1 ≠ Finsupp.single i 2 := fun h => by
              have := congrArg (fun f : Fin (n * k) →₀ Nat => f i) h; simp at this
            simp only [hne_s, ↓reduceIte]
          have hcoeff_b : (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (n * k)) F).coeff
              (Finsupp.single i 2) = 1 := by
            simp [h1c, h2c]
          have hnz_b : (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin (n * k)) F) ≠ 0 := fun hz => by
            rw [hz] at hcoeff_b; simp at hcoeff_b
          have hdeg_b : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin (n * k)) F) = 2 := by
            apply le_antisymm (polyDeg_boolAx_le' i)
            have hmem : Finsupp.single i 2 ∈
                (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin (n * k)) F).support := by
              rw [MvPolynomial.mem_support_iff, hcoeff_b]; exact one_ne_zero
            simpa [polyDeg, MvPolynomial.totalDegree] using
              Finset.le_sup (f := fun ν : Fin (n * k) →₀ Nat => ν.sum fun _ e => e) hmem
          have hsup := Finset.le_sup (f := fun m : Fin augF.length =>
            let p := pi2.axPolys[m.val]'(by rw [pi2.axLen]; exact m.isLt)
            if p = 0 ∨ augF[m.val] = 0 then 0 else polyDeg p + polyDeg augF[m.val])
            (Finset.mem_univ jB)
          rw [← h1', h2'] at hsup
          simp only [hb0, hnz_b, or_self, ↓reduceIte, hdeg_b] at hsup
          exact hsup
    omega

/-- Any `PCProof F` of `kColorCNF G k` lifts with identical degree and size to
`kColorFuncCNF G k`. -/
noncomputable def kColorCNF_pc_to_kColorFuncCNF (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat)
    (π : PCProof F ((kColorCNF G k).map (clausePoly F))) :
    { π' : PCProof F ((kColorFuncCNF G k).map (clausePoly F)) //
      π'.deg = π.deg ∧ π'.size = π.size } := by
  let ax₁ := (kColorCNF G k).map (clausePoly F)
  let ax₂ := (kColorFuncCNF G k).map (clausePoly F)
  have hpref : ax₂ = ax₁ ++ (kColorAtMostOneClauses n k).map (clausePoly F) := by
    simp [ax₁, ax₂, kColorFuncCNF]
  let conv : PCStep F (n * k) → PCStep F (n * k)
    | .axiomStep j => if j < ax₁.length then .axiomStep j else .axiomStep ax₂.length
    | .boolStep i => .boolStep i
    | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
    | .mulVar i v => .mulVar i v
  have hlines : ∀ (steps : List (PCStep F (n * k))) (acc : List (MvPolynomial (Fin (n * k)) F)),
      pcLinesAux ax₂ acc (steps.map conv) = pcLinesAux ax₁ acc steps := by
    intro steps
    induction steps with
    | nil => intro acc; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, pcLinesAux]
        have hev : pcEvalStep ax₂ acc (conv s) = pcEvalStep ax₁ acc s := by
          cases s with
          | axiomStep j =>
              dsimp only [conv]
              by_cases hj : j < ax₁.length
              · simp only [hj, ↓reduceIte, pcEvalStep]
                rw [hpref, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hj]
              · simp only [hj, ↓reduceIte, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (le_refl _), List.getElem?_eq_none (Nat.le_of_not_lt hj)]
          | boolStep i => rfl
          | lincomb a i₁ b i₂ => rfl
          | mulVar i v => rfl
        rw [hev]; exact ih _
  refine ⟨⟨π.steps.map conv, by dsimp only [pcLines]; rw [hlines]; exact π.last_one⟩, ?_, ?_⟩
  · dsimp only [PCProof.deg, pcLines]; rw [hlines]
  · dsimp only [PCProof.size, pcLines]; rw [hlines]

end BooleanIndicatorEncoding

/-! ## Section 3: Bayer–De Loera Roots-of-Unity Encoding & Mutual Translation -/

section RootsOfUnityEncoding

/-- A field element `ω : F` is a primitive `k`-th root of unity (`char F ∤ k`) when `1 ≤ k`,
`ω ^ k = 1`, `ω ^ j ≠ 1` for all `0 < j < k`, and `(k : F) ≠ 0`. -/
structure IsPrimKthRoot {F : Type} [Field F] (ω : F) (k : Nat) : Prop where
  pos : 1 ≤ k
  pow_eq_one : ω ^ k = 1
  ne_one_of_lt : ∀ j : Nat, 0 < j → j < k → ω ^ j ≠ 1
  k_ne_zero : (k : F) ≠ 0

/-- A primitive `k`-th root of unity is nonzero. -/
theorem IsPrimKthRoot.ne_zero {F : Type} [Field F] {ω : F} {k : Nat}
    (hω : IsPrimKthRoot ω k) : ω ≠ 0 := by
  intro h0
  have hne : k ≠ 0 := Nat.ne_of_gt hω.pos
  have h1 : ω ^ k = 0 := by rw [h0, zero_pow hne]
  rw [hω.pow_eq_one] at h1; exact one_ne_zero h1

/-- Distinct exponents `c₁ ≠ c₂ : Fin k` produce distinct powers `ω ^ c₁.val ≠ ω ^ c₂.val`. -/
theorem IsPrimKthRoot.pow_inj {F : Type} [Field F] {ω : F} {k : Nat}
    (hω : IsPrimKthRoot ω k) {c₁ c₂ : Fin k} (h : ω ^ c₁.val = ω ^ c₂.val) : c₁ = c₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
  · have hmul : ω ^ c₁.val * ω ^ (c₂.val - c₁.val) = ω ^ c₁.val * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt), mul_one, h]
    exact hω.ne_one_of_lt (c₂.val - c₁.val) (by omega) (by omega)
      (mul_left_cancel₀ (pow_ne_zero c₁.val hω.ne_zero) hmul)
  · have hmul : ω ^ c₂.val * ω ^ (c₁.val - c₂.val) = ω ^ c₂.val * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt), mul_one, h]
    exact hω.ne_one_of_lt (c₁.val - c₂.val) (by omega) (by omega)
      (mul_left_cancel₀ (pow_ne_zero c₂.val hω.ne_zero) hmul)

/-- Geometric-sum factorization `(a - b) * ∑_{j < k} a^j b^{k-1-j} = a^k - b^k` in any
commutative ring. -/
theorem sub_mul_geom_sum {R : Type} [CommRing R] (a b : R) (k : Nat) :
    (a - b) * (∑ j : Fin k, a ^ j.val * b ^ (k - 1 - j.val)) = a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
      have hshift : (∑ x : Fin k, a ^ (x.val + 1) * b ^ (k - (x.val + 1))) =
          a * (∑ x : Fin k, a ^ x.val * b ^ (k - 1 - x.val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        have hsub : k - (x.val + 1) = k - 1 - x.val := by omega
        rw [hsub, pow_succ']; ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm (a - b) a, mul_assoc, ih, pow_succ', pow_succ']
      ring

/-- For any `r ∈ F` with `r ^ k = 1` and `r ≠ 1`, the geometric sum `∑_{j : Fin k} r ^ j = 0`. -/
theorem geom_sum_eq_zero_of_pow_eq_one {F : Type} [Field F] {r : F} {k : Nat}
    (hr : r ^ k = 1) (hne : r ≠ 1) : (∑ j : Fin k, r ^ j.val) = 0 := by
  have h := sub_mul_geom_sum r 1 k
  simp only [one_pow, mul_one, hr, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- Vertex domain polynomials `y_v^k - 1` for the Bayer–De Loera roots-of-unity encoding. -/
noncomputable def kColorRootVertexPolys (F : Type) [CommRing F] (n k : Nat) :
    List (MvPolynomial (Fin n) F) :=
  (List.finRange n).map fun v => (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ k - 1

/-- Edge polynomials `∑_{j=0}^{k-1} y_u^j y_v^{k-1-j}` for the Bayer–De Loera encoding. -/
noncomputable def kColorRootEdgePoly (F : Type) [CommRing F] {n : Nat}
    (k : Nat) (u v : Fin n) : MvPolynomial (Fin n) F :=
  ∑ j : Fin k, (MvPolynomial.X u : MvPolynomial (Fin n) F) ^ j.val *
    (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ (k - 1 - j.val)

/-- All edge polynomials of the Bayer–De Loera roots-of-unity encoding. -/
noncomputable def kColorRootEdgePolys (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) : List (MvPolynomial (Fin n) F) :=
  (orderedEdges G).map fun e => kColorRootEdgePoly F k e.1 e.2

/-- **Bayer–De Loera Roots-of-Unity Encoding of Graph `k`-Colorability (`kColorRootPoly F G k ω`):**
Single variable `y_v` per vertex `v : Fin n` with vertex axioms `y_v^k - 1 = 0` and edge axioms
`∑_{j=0}^{k-1} y_u^j y_v^{k-1-j} = 0` for `{u, v} ∈ E(G)` (parameterized by primitive root `ω`). -/
noncomputable def kColorRootPoly (F : Type) [CommRing F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (_ω : F) : List (MvPolynomial (Fin n) F) :=
  kColorRootVertexPolys F n k ++ kColorRootEdgePolys F G k

/-- Lagrange color-indicator polynomial `L_c(y_v) = k⁻¹ ∑_{j=0}^{k-1} ω^{-c j} y_v^j`. -/
noncomputable def lagrangeRootPoly (F : Type) [Field F] {n : Nat}
    (ω : F) (k : Nat) (v : Fin n) (c : Fin k) : MvPolynomial (Fin n) F :=
  ((k : F)⁻¹) • ∑ j : Fin k,
    MvPolynomial.C ((ω⁻¹) ^ (c.val * j.val)) * (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ j.val

/-- Degree bound for `lagrangeRootPoly`: total degree is at most `k - 1`. -/
theorem polyDeg_lagrangeRootPoly_le (F : Type) [Field F] {n : Nat}
    (ω : F) (k : Nat) (v : Fin n) (c : Fin k) :
    polyDeg (lagrangeRootPoly F ω k v c) ≤ k - 1 := by
  dsimp only [lagrangeRootPoly]
  refine le_trans (polyDeg_smul_le' _ _) (le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun j _ => ?_))
  have h1 := polyDeg_C_mul_le' ((ω⁻¹) ^ (c.val * j.val))
    ((MvPolynomial.X v : MvPolynomial (Fin n) F) ^ j.val)
  have h2 := polyDeg_X_pow_le' (R := F) v j.val
  have hj := j.isLt; omega

/-- Exact telescoping identity `(y_v - ω^c) * L_c(y_v) = k⁻¹ ω^c * (y_v^k - 1)`. -/
theorem mul_sub_root_lagrangeRootPoly {F : Type} [Field F] {n : Nat}
    {ω : F} {k : Nat} (hω : IsPrimKthRoot ω k) (v : Fin n) (c : Fin k) :
    (MvPolynomial.X v - MvPolynomial.C (ω ^ c.val)) * lagrangeRootPoly F ω k v c =
      MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) * (MvPolynomial.X v ^ k - 1) := by
  have hω_nz : ω ≠ 0 := hω.ne_zero
  have hωk : (ω⁻¹) ^ k = 1 := by rw [inv_pow, hω.pow_eq_one, inv_one]
  dsimp only [lagrangeRootPoly]
  rw [mul_smul_comm, MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc]
  congr 1
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have hshift : ∀ f : Nat → MvPolynomial (Fin n) F,
      (∑ j : Fin k, f (j.val + 1)) - (∑ j : Fin k, f j.val) = f k - f 0 := fun f => by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) k, Fin.sum_univ_eq_sum_range f k,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub f k
  have hterm1 : ∀ j : Fin k,
      MvPolynomial.X v * (MvPolynomial.C ((ω⁻¹) ^ (c.val * j.val)) * MvPolynomial.X v ^ j.val) =
      MvPolynomial.C (ω ^ c.val * (ω⁻¹) ^ (c.val * (j.val + 1))) * MvPolynomial.X v ^ (j.val + 1) := by
    intro j
    have hcoeff : ω ^ c.val * (ω⁻¹) ^ (c.val * (j.val + 1)) = (ω⁻¹) ^ (c.val * j.val) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, ← mul_assoc, mul_comm (ω ^ c.val), mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hω_nz, one_pow, mul_one]
    rw [hcoeff, pow_succ']; ring
  have hterm2 : ∀ j : Fin k,
      MvPolynomial.C (ω ^ c.val) *
        (MvPolynomial.C ((ω⁻¹) ^ (c.val * j.val)) * MvPolynomial.X v ^ j.val) =
      MvPolynomial.C (ω ^ c.val * (ω⁻¹) ^ (c.val * j.val)) * MvPolynomial.X v ^ j.val :=
    fun j => by rw [← mul_assoc, ← map_mul]
  simp_rw [hterm1, hterm2]
  rw [hshift (fun m => MvPolynomial.C (ω ^ c.val * (ω⁻¹) ^ (c.val * m)) * MvPolynomial.X v ^ m)]
  have hfk : ω ^ c.val * (ω⁻¹) ^ (c.val * k) = ω ^ c.val := by
    rw [Nat.mul_comm, pow_mul, hωk, one_pow, mul_one]
  have hf0 : ω ^ c.val * (ω⁻¹) ^ (c.val * 0) = ω ^ c.val := by simp
  rw [hfk, hf0, pow_zero, mul_one, mul_sub, mul_one]

/-- Iterated reduction `y_v^j * L_c(y_v) - ω^{c j} * L_c(y_v) = Q_j * (y_v^k - 1)` with
`polyDeg Q_j ≤ j - 1`. -/
theorem pow_mul_lagrangeRootPoly_sub {F : Type} [Field F] {n : Nat}
    {ω : F} {k : Nat} (hω : IsPrimKthRoot ω k) (v : Fin n) (c : Fin k) :
    ∀ j : Nat, ∃ Q : MvPolynomial (Fin n) F,
      polyDeg Q ≤ j - 1 ∧
      MvPolynomial.X v ^ j * lagrangeRootPoly F ω k v c -
        MvPolynomial.C ((ω ^ c.val) ^ j) * lagrangeRootPoly F ω k v c =
      Q * (MvPolynomial.X v ^ k - 1) := by
  intro j
  induction j with
  | zero => exact ⟨0, by simp [polyDeg], by simp⟩
  | succ j ih =>
      cases j with
      | zero =>
          refine ⟨MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val), by rw [polyDeg_C_eq], ?_⟩
          have hstep := mul_sub_root_lagrangeRootPoly hω v c
          simpa [pow_one, sub_mul] using hstep
      | succ j' =>
          rcases ih with ⟨Q, hQdeg, hQeq⟩
          refine ⟨MvPolynomial.X v * Q +
              MvPolynomial.C ((ω ^ c.val) ^ (j' + 1) * ((k : F)⁻¹ * ω ^ c.val)), ?_, ?_⟩
          · refine le_trans (polyDeg_add_le' _ _) (max_le ?_ (by rw [polyDeg_C_eq]; omega))
            have hm := polyDeg_mul_le' (MvPolynomial.X v : MvPolynomial (Fin n) F) Q
            have hx := polyDeg_X_le (R := F) v
            omega
          · have hstep := mul_sub_root_lagrangeRootPoly hω v c
            have hpc : (MvPolynomial.C ((ω ^ c.val) ^ (j' + 2)) : MvPolynomial (Fin n) F) =
                MvPolynomial.C ((ω ^ c.val) ^ (j' + 1)) * MvPolynomial.C (ω ^ c.val) := by
              rw [← map_mul, pow_succ]
            have hpx : (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ (j' + 2) =
                MvPolynomial.X v * MvPolynomial.X v ^ (j' + 1) := pow_succ' _ _
            have hid : MvPolynomial.X v ^ (j' + 2) * lagrangeRootPoly F ω k v c -
                MvPolynomial.C ((ω ^ c.val) ^ (j' + 2)) * lagrangeRootPoly F ω k v c =
                MvPolynomial.X v * (MvPolynomial.X v ^ (j' + 1) * lagrangeRootPoly F ω k v c -
                  MvPolynomial.C ((ω ^ c.val) ^ (j' + 1)) * lagrangeRootPoly F ω k v c) +
                MvPolynomial.C ((ω ^ c.val) ^ (j' + 1)) *
                  ((MvPolynomial.X v - MvPolynomial.C (ω ^ c.val)) *
                    lagrangeRootPoly F ω k v c) := by
              rw [hpx, hpc]; ring
            have hmc : (MvPolynomial.C ((ω ^ c.val) ^ (j' + 1) * ((k : F)⁻¹ * ω ^ c.val)) :
                  MvPolynomial (Fin n) F) =
                MvPolynomial.C ((ω ^ c.val) ^ (j' + 1)) * MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) :=
              map_mul _ _ _
            rw [hid, hQeq, hstep, hmc]; ring

/-- Partition of unity: `∑_{c : Fin k} L_c(y_v) = 1` identically in `MvPolynomial (Fin n) F`. -/
theorem sum_lagrangeRootPoly_eq_one {F : Type} [Field F] {n : Nat}
    {ω : F} {k : Nat} (hω : IsPrimKthRoot ω k) (v : Fin n) :
    (∑ c : Fin k, lagrangeRootPoly F ω k v c) = 1 := by
  dsimp only [lagrangeRootPoly]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ j : Fin k,
      (∑ c : Fin k, MvPolynomial.C ((ω⁻¹) ^ (c.val * j.val)) *
        (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ j.val) =
      if j.val = 0 then MvPolynomial.C (k : F) else 0 := fun j => by
    rw [← Finset.sum_mul, ← map_sum]
    by_cases hj0 : j.val = 0
    · simp only [hj0, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ↓reduceIte]
    · simp only [hj0, ↓reduceIte]
      have hpow : ((ω⁻¹) ^ j.val) ^ k = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
      have hne : (ω⁻¹) ^ j.val ≠ 1 := fun heq =>
        hω.ne_one_of_lt j.val (Nat.pos_of_ne_zero hj0) j.isLt
          (by have := congrArg (·⁻¹) heq; simpa [inv_pow] using this)
      have hsum0 : (∑ c : Fin k, (ω⁻¹) ^ (c.val * j.val)) = 0 := by
        have hrew : (∑ c : Fin k, (ω⁻¹) ^ (c.val * j.val)) =
            ∑ c : Fin k, ((ω⁻¹) ^ j.val) ^ c.val :=
          Finset.sum_congr rfl fun c _ => by rw [Nat.mul_comm, pow_mul]
        rw [hrew]; exact geom_sum_eq_zero_of_pow_eq_one hpow hne
      rw [hsum0, map_zero, zero_mul]
  simp_rw [hinner]
  have hsum_ite : (∑ j : Fin k, if j.val = 0 then MvPolynomial.C (k : F) else
      (0 : MvPolynomial (Fin n) F)) = MvPolynomial.C (k : F) := by
    rw [Finset.sum_eq_single (⟨0, hω.pos⟩ : Fin k)]
    · simp
    · intro b _ hne
      have : b.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_ite, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hω.k_ne_zero, map_one]

/-- Every root of `a ^ k = 1` in `F` is a power `ω ^ c` (`c : Fin k`) of the primitive root `ω`. -/
theorem pow_eq_one_iff_exists_root {F : Type} [Field F] {ω : F} {k : Nat}
    (hω : IsPrimKthRoot ω k) (a : F) :
    a ^ k = 1 ↔ ∃ c : Fin k, a = ω ^ c.val := by
  constructor
  · intro hak
    let x : Fin 1 → F := fun _ => a
    have hsum1 := congrArg (MvPolynomial.eval x) (sum_lagrangeRootPoly_eq_one hω (0 : Fin 1))
    simp only [map_sum, map_one] at hsum1
    have hex : ∃ c : Fin k, MvPolynomial.eval x (lagrangeRootPoly F ω k (0 : Fin 1) c) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ c : Fin k, MvPolynomial.eval x (lagrangeRootPoly F ω k (0 : Fin 1) c)) = 0 :=
        Finset.sum_eq_zero fun c _ => hall c
      rw [h0] at hsum1; exact zero_ne_one hsum1
    obtain ⟨c, hc⟩ := hex
    have htel := congrArg (MvPolynomial.eval x) (mul_sub_root_lagrangeRootPoly hω (0 : Fin 1) c)
    simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, map_one, x,
      hak, sub_self, mul_zero] at htel
    exact ⟨c, sub_eq_zero.mp ((mul_eq_zero.mp htel).resolve_right hc)⟩
  · rintro ⟨c, rfl⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]

/-- **Exact Semantic Equivalence of Bayer–De Loera `kColorRootPoly`
(`kColorRootPoly_sat_iff_kColorable`):**
For any field `F` with a primitive `k`-th root of unity `ω` (`char F ∤ k`), `kColorRootPoly F G k ω`
has a common zero in `F^n` iff `G` is properly `k`-colorable. -/
theorem kColorRootPoly_sat_iff_kColorable {F : Type} [Field F] {n : Nat}
    (G : SimpleGraphSpec n) {k : Nat} {ω : F} (hω : IsPrimKthRoot ω k) :
    (∃ y : Fin n → F, ∀ f ∈ kColorRootPoly F G k ω, MvPolynomial.eval y f = 0) ↔
      IsKColorable G k := by
  constructor
  · rintro ⟨y, hy⟩
    have hroot : ∀ v : Fin n, ∃ c : Fin k, y v = ω ^ c.val := fun v => by
      have hv := hy (MvPolynomial.X v ^ k - 1) (List.mem_append_left _
        (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
      simp only [map_sub, map_pow, MvPolynomial.eval_X, map_one] at hv
      exact (pow_eq_one_iff_exists_root hω (y v)).mp (sub_eq_zero.mp hv)
    refine ⟨fun v => Classical.choose (hroot v), fun u v hadj heq => ?_⟩
    dsimp only at heq
    have hne_uv : u ≠ v := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
    have hyu : y u = ω ^ (Classical.choose (hroot u)).val := Classical.choose_spec (hroot u)
    have hyv : y v = ω ^ (Classical.choose (hroot v)).val := Classical.choose_spec (hroot v)
    have hy_eq : y u = y v := by rw [hyu, hyv, heq]
    have hedge_ev : MvPolynomial.eval y (kColorRootEdgePoly F k u v) = 0 := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne_uv (Fin.ext h)) with hlt | hgt
      · exact hy _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨(u, v), (mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩, rfl⟩))
      · have hsym := hy _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨(v, u), (mem_orderedEdges_iff G v u).mpr ⟨hgt, by rw [G.symm]; exact hadj⟩, rfl⟩))
        have hcomm : MvPolynomial.eval y (kColorRootEdgePoly F k u v) =
            MvPolynomial.eval y (kColorRootEdgePoly F k v u) := by
          simp only [kColorRootEdgePoly, map_sum, map_mul, map_pow, MvPolynomial.eval_X, hy_eq]
        rw [hcomm]; exact hsym
    simp only [kColorRootEdgePoly, map_sum, map_mul, map_pow, MvPolynomial.eval_X, ← hy_eq] at hedge_ev
    have hsum_eq : (∑ j : Fin k, y u ^ j.val * y u ^ (k - 1 - j.val)) =
        (k : F) * y u ^ (k - 1) := by
      have hterm : ∀ j : Fin k, y u ^ j.val * y u ^ (k - 1 - j.val) = y u ^ (k - 1) := fun j => by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt j.isLt)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hedge_ev
    have hyu_nz : y u ≠ 0 := by rw [hyu]; exact pow_ne_zero _ hω.ne_zero
    exact absurd hedge_ev (mul_ne_zero hω.k_ne_zero (pow_ne_zero _ hyu_nz))
  · rintro ⟨χ, hχ⟩
    let y : Fin n → F := fun v => ω ^ (χ v).val
    refine ⟨y, fun f hf => ?_⟩
    rcases List.mem_append.mp hf with hv | he
    · rcases List.mem_map.mp hv with ⟨v, _, rfl⟩
      simp only [map_sub, map_pow, MvPolynomial.eval_X, map_one, y]
      rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    · rcases List.mem_map.mp he with ⟨e, he_mem, rfl⟩
      have hadj : G.adj e.1 e.2 = true := ((mem_orderedEdges_iff G e.1 e.2).mp he_mem).2
      have hne_y : y e.1 ≠ y e.2 := fun h => hχ e.1 e.2 hadj (hω.pow_inj h)
      have hfac := sub_mul_geom_sum (y e.1) (y e.2) k
      have hk1 : y e.1 ^ k = 1 := by
        dsimp only [y]; rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      have hk2 : y e.2 ^ k = 1 := by
        dsimp only [y]; rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [hk1, hk2, sub_self] at hfac
      simpa [kColorRootEdgePoly] using (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne_y)

/-- **Exact Unsatisfiability Characterization of `kColorRootPoly`
(`kColorRootPoly_unsat_iff_not_kColorable`):**
`kColorRootPoly F G k ω` is unsatisfiable over `F` iff `G` is not `k`-colorable. -/
theorem kColorRootPoly_unsat_iff_not_kColorable {F : Type} [Field F] {n : Nat}
    (G : SimpleGraphSpec n) {k : Nat} {ω : F} (hω : IsPrimKthRoot ω k) :
    (¬ ∃ y : Fin n → F, ∀ f ∈ kColorRootPoly F G k ω, MvPolynomial.eval y f = 0) ↔
      ¬ IsKColorable G k :=
  not_congr (kColorRootPoly_sat_iff_kColorable G hω)

private theorem rootSub_pow_equiv_lin {F : Type} [Field F] {n : Nat}
    (G : SimpleGraphSpec n) (k : Nat) (ω : F) (v : Fin n) :
    ∀ m : Nat, 1 ≤ m →
      PureNSDerivesAtDeg F (kColorBoolPoly F G k) m
        (((∑ c : Fin k, MvPolynomial.C (ω ^ c.val) *
            (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) ^ m) -
          ∑ c : Fin k, MvPolynomial.C ((ω ^ c.val) ^ m) *
            (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) := by
  intro m hm
  let y : MvPolynomial (Fin (n * k)) F :=
    ∑ c : Fin k, MvPolynomial.C (ω ^ c.val) * MvPolynomial.X (colorVar k v c)
  have hy_deg : polyDeg y ≤ 1 :=
    le_trans (polyDeg_sum_le Finset.univ _)
      (Finset.sup_le fun c _ => le_trans (polyDeg_C_mul_le' _ _) (polyDeg_X_le _))
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simpa using pureNSDerives_zero (kColorBoolPoly F G k) 1
      | succ m' =>
          have hih := ih (by omega)
          let L : MvPolynomial (Fin (n * k)) F :=
            ∑ c : Fin k, MvPolynomial.C ((ω ^ c.val) ^ (m' + 1)) * MvPolynomial.X (colorVar k v c)
          let L' : MvPolynomial (Fin (n * k)) F :=
            ∑ c : Fin k, MvPolynomial.C ((ω ^ c.val) ^ (m' + 2)) * MvPolynomial.X (colorVar k v c)
          have hstep1 : PureNSDerivesAtDeg F (kColorBoolPoly F G k) (m' + 2)
              (y * (y ^ (m' + 1) - L)) :=
            pureNSDerives_mono (show (m' + 1) + polyDeg y ≤ m' + 2 by omega)
              (pureNSDerives_mul_poly y hih)
          have hstep2 : PureNSDerivesAtDeg F (kColorBoolPoly F G k) (m' + 2) (y * L - L') := by
            have hexp : y * L - L' =
                ∑ c₁ : Fin k, ∑ c₂ : Fin k,
                  if c₁ = c₂ then
                    MvPolynomial.C ((ω ^ c₁.val) ^ (m' + 2)) *
                      (MvPolynomial.X (colorVar k v c₁) ^ 2 - MvPolynomial.X (colorVar k v c₁))
                  else
                    MvPolynomial.C (ω ^ c₁.val * (ω ^ c₂.val) ^ (m' + 1)) *
                      (MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂)) := by
              dsimp only [y, L, L']
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro c₁ _
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
              simp only [↓reduceIte]
              have hdiag : MvPolynomial.C (ω ^ c₁.val) * MvPolynomial.X (colorVar k v c₁) *
                  (MvPolynomial.C ((ω ^ c₁.val) ^ (m' + 1)) * MvPolynomial.X (colorVar k v c₁)) -
                  MvPolynomial.C ((ω ^ c₁.val) ^ (m' + 2)) * MvPolynomial.X (colorVar k v c₁) =
                  MvPolynomial.C ((ω ^ c₁.val) ^ (m' + 2)) *
                    (MvPolynomial.X (colorVar k v c₁) ^ 2 - MvPolynomial.X (colorVar k v c₁)) := by
                have hp : ω ^ c₁.val * (ω ^ c₁.val) ^ (m' + 1) = (ω ^ c₁.val) ^ (m' + 2) :=
                  (pow_succ' (ω ^ c₁.val) (m' + 1)).symm
                rw [← hp, map_mul]; ring
              have hoff : (∑ c₂ ∈ Finset.univ.erase c₁,
                  MvPolynomial.C (ω ^ c₁.val) * MvPolynomial.X (colorVar k v c₁) *
                    (MvPolynomial.C ((ω ^ c₂.val) ^ (m' + 1)) * MvPolynomial.X (colorVar k v c₂))) =
                  ∑ c₂ ∈ Finset.univ.erase c₁,
                    if c₁ = c₂ then
                      MvPolynomial.C ((ω ^ c₁.val) ^ (m' + 2)) *
                        (MvPolynomial.X (colorVar k v c₁) ^ 2 - MvPolynomial.X (colorVar k v c₁))
                    else
                      MvPolynomial.C (ω ^ c₁.val * (ω ^ c₂.val) ^ (m' + 1)) *
                        (MvPolynomial.X (colorVar k v c₁) * MvPolynomial.X (colorVar k v c₂)) := by
                apply Finset.sum_congr rfl; intro c₂ hc₂
                have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
                simp only [hne, ↓reduceIte, map_mul]; ring
              rw [add_sub_right_comm, hdiag, hoff]
            rw [hexp]
            refine pureNSDerives_sum Finset.univ _ fun c₁ _ =>
              pureNSDerives_sum Finset.univ _ fun c₂ _ => ?_
            by_cases h12 : c₁ = c₂
            · subst h12; simp only [↓reduceIte]
              obtain ⟨j, hj⟩ := kColorBoolPoly_has_bool_axioms F G k (colorVar k v c₁)
              rw [← MvPolynomial.smul_eq_C_mul]
              exact pureNSDerives_mono (by omega) (pureNSDerives_smul _
                (pureNSDerives_axiom (hj ▸ List.get_mem _ j) (polyDeg_boolAx_le' _)))
            · simp only [h12, ↓reduceIte]; rw [← MvPolynomial.smul_eq_C_mul]
              exact pureNSDerives_mono (by omega) (pureNSDerives_smul _
                (pureNSDerives_axiom (uniquePoly_ne_mem_kColorBoolPoly F G k v h12)
                  (polyDeg_X_mul_X_le' _ _)))
          have hid : y ^ (m' + 2) - L' = y * (y ^ (m' + 1) - L) + (y * L - L') := by
            rw [pow_succ']; ring
          change PureNSDerivesAtDeg F (kColorBoolPoly F G k) (m' + 2) (y ^ (m' + 2) - L')
          rw [hid]; exact pureNSDerives_add hstep1 hstep2

/-- **Constant-Degree Mutual `PC_F` / `NS_F` Translation Between Boolean-Indicator and
Bayer–De Loera Roots-of-Unity Encodings (`kColorBool_pc_equiv_kColorRoot`):**
For any field `F` containing a primitive `k`-th root of unity `ω` (`char F ∤ k`):
1. **Root → Bool (`y_v ↦ ∑_c ω^c x_{v, c}`):**
   - Any `PurePCProof F (kColorRootPoly F G k ω)` of degree `d` compiles constructively into a
     `PCProof F (kColorBoolPoly F G k)` of degree `≤ max (max 2 k) (d + 1)`.
   - Any `PureNSRefutation F (kColorRootPoly F G k ω)` of degree `d` compiles constructively into
     an `AlgNSRefutation F (kColorBoolPoly F G k)` of degree `≤ d + max 2 k`.
2. **Bool → Root (Lagrange `x_{v, c} ↦ k⁻¹ ∑_j ω^{-c j} y_v^j`):**
   - Any `PCProof F (kColorBoolPoly F G k)` of degree `d` compiles constructively into a
     `PurePCProof F (kColorRootPoly F G k ω)` of degree `≤ max (2 * k) ((k - 1) * d + (k - 1))`.
   - Any `AlgNSRefutation F (kColorBoolPoly F G k)` of degree `d` compiles constructively into a
     `PureNSRefutation F (kColorRootPoly F G k ω)` of degree `≤ (k - 1) * d + 2 * k`. -/
theorem kColorBool_pc_equiv_kColorRoot {F : Type} [Field F] {n k : Nat}
    (G : SimpleGraphSpec n) {ω : F} (hω : IsPrimKthRoot ω k) :
    (∀ π : PurePCProof F (kColorRootPoly F G k ω),
      ∃ π' : PCProof F (kColorBoolPoly F G k), π'.deg ≤ max (max 2 k) (π.deg + 1)) ∧
    (∀ π : PureNSRefutation F (kColorRootPoly F G k ω),
      ∃ π' : AlgNSRefutation F (kColorBoolPoly F G k), π'.deg ≤ π.deg + max 2 k) ∧
    (∀ π : PCProof F (kColorBoolPoly F G k),
      ∃ π' : PurePCProof F (kColorRootPoly F G k ω),
        π'.deg ≤ max (2 * k) ((k - 1) * π.deg + (k - 1))) ∧
    (∀ π : AlgNSRefutation F (kColorBoolPoly F G k),
      ∃ π' : PureNSRefutation F (kColorRootPoly F G k ω),
        π'.deg ≤ (k - 1) * π.deg + 2 * k) := by
  let axiomsB := kColorBoolPoly F G k
  let axiomsR := kColorRootPoly F G k ω
  let subR2B : Fin n → MvPolynomial (Fin (n * k)) F := fun v =>
    ∑ c : Fin k, MvPolynomial.C (ω ^ c.val) * MvPolynomial.X (colorVar k v c)
  have hsubR2B_deg : ∀ v : Fin n, polyDeg (subR2B v) ≤ 1 := fun v =>
    le_trans (polyDeg_sum_le Finset.univ _)
      (Finset.sup_le fun c _ => le_trans (polyDeg_C_mul_le' _ _) (polyDeg_X_le _))
  have hR2B_ax : ∀ f ∈ axiomsR, PureNSDerivesAtDeg F axiomsB (max 2 k) (MvPolynomial.bind₁ subR2B f) := by
    intro f hf
    rcases List.mem_append.mp hf with hv | he
    · rcases List.mem_map.mp hv with ⟨v, _, rfl⟩
      rw [map_sub, map_pow, MvPolynomial.bind₁_X_right, map_one]
      have hpow := pureNSDerives_mono (le_max_right 2 k) (rootSub_pow_equiv_lin G k ω v k hω.pos)
      have hpow_simp : (∑ c : Fin k, MvPolynomial.C ((ω ^ c.val) ^ k) *
          (MvPolynomial.X (colorVar k v c) : MvPolynomial (Fin (n * k)) F)) =
          ∑ c : Fin k, MvPolynomial.X (colorVar k v c) :=
        Finset.sum_congr rfl fun c _ => by
          have h1 : (ω ^ c.val) ^ k = 1 := by
            rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
          rw [h1, map_one, one_mul]
      rw [hpow_simp] at hpow
      have htot := pureNSDerives_axiom (d := max 2 k) (totalityPoly_mem_kColorBoolPoly F G k v)
        (le_trans (polyDeg_sum_X_sub_one_le' Finset.univ (colorVar k v)) (by omega))
      have hid : subR2B v ^ k - 1 =
          (subR2B v ^ k - ∑ c : Fin k, MvPolynomial.X (colorVar k v c)) +
          ((∑ c : Fin k, MvPolynomial.X (colorVar k v c)) - 1) := by ring
      rw [hid]; exact pureNSDerives_add hpow htot
    · rcases List.mem_map.mp he with ⟨e, he_mem, rfl⟩
      have he' := (mem_orderedEdges_iff G e.1 e.2).mp he_mem
      dsimp only [kColorRootEdgePoly]
      rw [map_sum]; simp_rw [map_mul, map_pow, MvPolynomial.bind₁_X_right]
      let L : Fin n → Nat → MvPolynomial (Fin (n * k)) F := fun v m =>
        ∑ c : Fin k, MvPolynomial.C ((ω ^ c.val) ^ m) * MvPolynomial.X (colorVar k v c)
      have hL_deg : ∀ v m, polyDeg (L v m) ≤ 1 := fun v m =>
        le_trans (polyDeg_sum_le Finset.univ _)
          (Finset.sup_le fun c _ => le_trans (polyDeg_C_mul_le' _ _) (polyDeg_X_le _))
      have hneg_tot : ∀ v : Fin n,
          PureNSDerivesAtDeg F axiomsB 1 (1 - ∑ c : Fin k, MvPolynomial.X (colorVar k v c)) := fun v => by
        have h := pureNSDerives_neg (pureNSDerives_axiom
          (totalityPoly_mem_kColorBoolPoly F G k v)
          (polyDeg_sum_X_sub_one_le' Finset.univ (colorVar k v)))
        simpa [neg_sub] using h
      have hdiff_sum : PureNSDerivesAtDeg F axiomsB (max 2 k)
          ((∑ j : Fin k, subR2B e.1 ^ j.val * subR2B e.2 ^ (k - 1 - j.val)) -
            ∑ j : Fin k, L e.1 j.val * L e.2 (k - 1 - j.val)) := by
        rw [← Finset.sum_sub_distrib]
        refine pureNSDerives_sum Finset.univ _ fun j _ => ?_
        have hsplit : subR2B e.1 ^ j.val * subR2B e.2 ^ (k - 1 - j.val) -
            L e.1 j.val * L e.2 (k - 1 - j.val) =
            subR2B e.2 ^ (k - 1 - j.val) * (subR2B e.1 ^ j.val - L e.1 j.val) +
            L e.1 j.val * (subR2B e.2 ^ (k - 1 - j.val) - L e.2 (k - 1 - j.val)) := by ring
        rw [hsplit]
        have hdeg_s2 : ∀ m : Nat, polyDeg (subR2B e.2 ^ m) ≤ m := fun m =>
          le_trans (polyDeg_pow_le' _ m) (by have := hsubR2B_deg e.2; nlinarith)
        have h1 : PureNSDerivesAtDeg F axiomsB (max 2 k)
            (subR2B e.2 ^ (k - 1 - j.val) * (subR2B e.1 ^ j.val - L e.1 j.val)) := by
          by_cases hj0 : j.val = 0
          · have hL0 : L e.1 0 = ∑ c : Fin k, MvPolynomial.X (colorVar k e.1 c) := by simp [L]
            rw [hj0, pow_zero, hL0]
            have hd := hdeg_s2 (k - 1 - 0)
            exact pureNSDerives_mono (by omega)
              (pureNSDerives_mul_poly (subR2B e.2 ^ (k - 1 - 0)) (hneg_tot e.1))
          · by_cases hj1 : j.val = 1
            · have hzero : subR2B e.1 ^ 1 - L e.1 1 = 0 := by simp [subR2B, L]
              rw [hj1, hzero, mul_zero]; exact pureNSDerives_zero axiomsB (max 2 k)
            · have hj_lt := j.isLt
              have hd := hdeg_s2 (k - 1 - j.val)
              exact pureNSDerives_mono (by omega)
                (pureNSDerives_mul_poly (subR2B e.2 ^ (k - 1 - j.val))
                  (rootSub_pow_equiv_lin G k ω e.1 j.val (by omega)))
        have h2 : PureNSDerivesAtDeg F axiomsB (max 2 k)
            (L e.1 j.val * (subR2B e.2 ^ (k - 1 - j.val) - L e.2 (k - 1 - j.val))) := by
          have hL1 := hL_deg e.1 j.val
          by_cases hk0 : k - 1 - j.val = 0
          · have hL0 : L e.2 0 = ∑ c : Fin k, MvPolynomial.X (colorVar k e.2 c) := by simp [L]
            rw [hk0, pow_zero, hL0]
            exact pureNSDerives_mono (by omega) (pureNSDerives_mul_poly (L e.1 j.val) (hneg_tot e.2))
          · by_cases hk1 : k - 1 - j.val = 1
            · have hzero : subR2B e.2 ^ 1 - L e.2 1 = 0 := by simp [subR2B, L]
              rw [hk1, hzero, mul_zero]; exact pureNSDerives_zero axiomsB (max 2 k)
            · have hk_lt : k - 1 - j.val < k := by have := hω.pos; omega
              exact pureNSDerives_mono (by omega)
                (pureNSDerives_mul_poly (L e.1 j.val)
                  (rootSub_pow_equiv_lin G k ω e.2 (k - 1 - j.val) (by omega)))
        exact pureNSDerives_add h1 h2
      have hL_sum : (∑ j : Fin k, L e.1 j.val * L e.2 (k - 1 - j.val)) =
          ∑ c : Fin k, MvPolynomial.C ((k : F) * (ω ^ c.val) ^ (k - 1)) *
            (MvPolynomial.X (colorVar k e.1 c) * MvPolynomial.X (colorVar k e.2 c)) := by
        dsimp only [L]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c₁ _
        rw [Finset.sum_comm, Finset.sum_eq_single c₁]
        · have hterm : ∀ j : Fin k,
              MvPolynomial.C ((ω ^ c₁.val) ^ j.val) * MvPolynomial.X (colorVar k e.1 c₁) *
                (MvPolynomial.C ((ω ^ c₁.val) ^ (k - 1 - j.val)) *
                  MvPolynomial.X (colorVar k e.2 c₁)) =
              MvPolynomial.C ((ω ^ c₁.val) ^ (k - 1)) *
                (MvPolynomial.X (colorVar k e.1 c₁) * MvPolynomial.X (colorVar k e.2 c₁)) := fun j => by
            have hp : (ω ^ c₁.val) ^ j.val * (ω ^ c₁.val) ^ (k - 1 - j.val) =
                (ω ^ c₁.val) ^ (k - 1) := by
              rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt j.isLt)]
            rw [← hp, map_mul]; ring
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [map_mul, map_natCast]; ring
        · intro c₂ _ hne
          have hfact : (∑ j : Fin k,
              MvPolynomial.C ((ω ^ c₁.val) ^ j.val) * MvPolynomial.X (colorVar k e.1 c₁) *
                (MvPolynomial.C ((ω ^ c₂.val) ^ (k - 1 - j.val)) *
                  MvPolynomial.X (colorVar k e.2 c₂))) =
              MvPolynomial.C (∑ j : Fin k, (ω ^ c₁.val) ^ j.val *
                (ω ^ c₂.val) ^ (k - 1 - j.val)) *
                (MvPolynomial.X (colorVar k e.1 c₁) * MvPolynomial.X (colorVar k e.2 c₂)) := by
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _; rw [map_mul]; ring
          rw [hfact]
          have hgs := sub_mul_geom_sum (ω ^ c₁.val) (ω ^ c₂.val) k
          have hk1 : (ω ^ c₁.val) ^ k = 1 := by
            rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
          have hk2 : (ω ^ c₂.val) ^ k = 1 := by
            rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
          rw [hk1, hk2, sub_self] at hgs
          have hne_w : ω ^ c₁.val ≠ ω ^ c₂.val := fun h => hne (hω.pow_inj h).symm
          rw [(mul_eq_zero.mp hgs).resolve_left (sub_ne_zero.mpr hne_w), map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      have hL_der : PureNSDerivesAtDeg F axiomsB (max 2 k)
          (∑ j : Fin k, L e.1 j.val * L e.2 (k - 1 - j.val)) := by
        rw [hL_sum]
        refine pureNSDerives_sum Finset.univ _ fun c _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact pureNSDerives_smul _ (pureNSDerives_axiom
          (edgePoly_mem_kColorBoolPoly F G k he'.1 he'.2 c)
          (le_trans (polyDeg_X_mul_X_le' _ _) (le_max_left _ _)))
      have hid : (∑ j : Fin k, subR2B e.1 ^ j.val * subR2B e.2 ^ (k - 1 - j.val)) =
          ((∑ j : Fin k, subR2B e.1 ^ j.val * subR2B e.2 ^ (k - 1 - j.val)) -
            ∑ j : Fin k, L e.1 j.val * L e.2 (k - 1 - j.val)) +
          ∑ j : Fin k, L e.1 j.val * L e.2 (k - 1 - j.val) := by ring
      rw [hid]; exact pureNSDerives_add hdiff_sum hL_der
  -- Backward substitution (Lagrange): `x_{v, c} ↦ L_c(y_v)`.
  let subB2R : Fin (n * k) → MvPolynomial (Fin n) F := fun idx =>
    lagrangeRootPoly F ω k (decodeColorVar idx).1 (decodeColorVar idx).2
  have hsubB2R_deg : ∀ idx : Fin (n * k), polyDeg (subB2R idx) ≤ k - 1 := fun idx =>
    polyDeg_lagrangeRootPoly_le F ω k _ _
  have hsubB2R_cv : ∀ v c, subB2R (colorVar k v c) = lagrangeRootPoly F ω k v c := fun v c => by
    simp [subB2R, decodeColorVar_colorVar]
  have hvert_ax : ∀ v : Fin n,
      PureNSDerivesAtDeg F axiomsR k ((MvPolynomial.X v : MvPolynomial (Fin n) F) ^ k - 1) := fun v =>
    pureNSDerives_axiom (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
      (le_trans (polyDeg_sub_le' _ _) (max_le (polyDeg_X_pow_le' v k) (by rw [polyDeg_one_eq]; omega)))
  have hlag_prod : ∀ (v : Fin n) (c₁ c₂ : Fin k),
      PureNSDerivesAtDeg F axiomsR (2 * k)
        (lagrangeRootPoly F ω k v c₁ * lagrangeRootPoly F ω k v c₂ -
          if c₁ = c₂ then lagrangeRootPoly F ω k v c₂ else 0) := by
    intro v c₁ c₂
    have hcoeff_sum : (k : F)⁻¹ * (∑ j : Fin k, (ω⁻¹) ^ (c₁.val * j.val) * (ω ^ c₂.val) ^ j.val) =
        if c₁ = c₂ then 1 else 0 := by
      have hterm : ∀ j : Fin k, (ω⁻¹) ^ (c₁.val * j.val) * (ω ^ c₂.val) ^ j.val =
          ((ω⁻¹) ^ c₁.val * ω ^ c₂.val) ^ j.val := fun j => by rw [pow_mul, mul_pow]
      simp_rw [hterm]
      by_cases h12 : c₁ = c₂
      · subst h12; simp only [↓reduceIte]
        have h1 : (ω⁻¹) ^ c₁.val * ω ^ c₁.val = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hω.ne_zero, one_pow]
        simp_rw [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hω.k_ne_zero
      · simp only [h12, ↓reduceIte]
        have hpk : ((ω⁻¹) ^ c₁.val * ω ^ c₂.val) ^ k = 1 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm c₁.val, Nat.mul_comm c₂.val,
            pow_mul, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
        have hne1 : (ω⁻¹) ^ c₁.val * ω ^ c₂.val ≠ 1 := fun heq => by
          have hmul : ω ^ c₁.val * ((ω⁻¹) ^ c₁.val * ω ^ c₂.val) = ω ^ c₁.val * 1 :=
            congrArg (fun z => ω ^ c₁.val * z) heq
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω.ne_zero, one_pow, one_mul, mul_one] at hmul
          exact h12 (hω.pow_inj hmul.symm)
        rw [geom_sum_eq_zero_of_pow_eq_one hpk hne1, mul_zero]
    have hrew : lagrangeRootPoly F ω k v c₁ * lagrangeRootPoly F ω k v c₂ -
        (if c₁ = c₂ then lagrangeRootPoly F ω k v c₂ else 0) =
        (k : F)⁻¹ • ∑ j : Fin k, MvPolynomial.C ((ω⁻¹) ^ (c₁.val * j.val)) *
          (MvPolynomial.X v ^ j.val * lagrangeRootPoly F ω k v c₂ -
            MvPolynomial.C ((ω ^ c₂.val) ^ j.val) * lagrangeRootPoly F ω k v c₂) := by
      conv_lhs =>
        rw [show lagrangeRootPoly F ω k v c₁ = ((k : F)⁻¹) • ∑ j : Fin k,
          MvPolynomial.C ((ω⁻¹) ^ (c₁.val * j.val)) * MvPolynomial.X v ^ j.val from rfl]
      rw [smul_mul_assoc, Finset.sum_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, smul_sub, mul_assoc]
      congr 1
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, hcoeff_sum]
      split_ifs <;> simp
    rw [hrew]
    refine pureNSDerives_smul _ (pureNSDerives_sum Finset.univ _ fun j _ => ?_)
    obtain ⟨Q, hQdeg, hQeq⟩ := pow_mul_lagrangeRootPoly_sub hω v c₂ j.val
    rw [hQeq, ← MvPolynomial.smul_eq_C_mul]
    have hj := j.isLt
    exact pureNSDerives_smul _ (pureNSDerives_mono (by omega) (pureNSDerives_mul_poly Q (hvert_ax v)))
  have hB2R_ax : ∀ f ∈ axiomsB, PureNSDerivesAtDeg F axiomsR (2 * k) (MvPolynomial.bind₁ subB2R f) := by
    intro f hf
    dsimp only [axiomsB, kColorBoolPoly] at hf
    rcases List.mem_append.mp hf with h123 | hedge
    · rcases List.mem_append.mp h123 with h12 | huniq
      · rcases List.mem_append.mp h12 with hbool | htot
        · rcases List.mem_map.mp hbool with ⟨idx, _, rfl⟩
          rw [map_sub, map_pow, MvPolynomial.bind₁_X_right, sq]
          simpa [subB2R] using hlag_prod (decodeColorVar idx).1 (decodeColorVar idx).2 (decodeColorVar idx).2
        · rcases List.mem_map.mp htot with ⟨v, _, rfl⟩
          rw [map_sub, map_sum, map_one]
          simp_rw [MvPolynomial.bind₁_X_right, hsubB2R_cv]
          rw [sum_lagrangeRootPoly_eq_one hω v, sub_self]
          exact pureNSDerives_zero axiomsR (2 * k)
      · rcases List.mem_flatMap.mp huniq with ⟨v, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨c₂, hc₂, rfl⟩
        have hne : c₁ ≠ c₂ := fun h => by
          have := of_decide_eq_true (List.mem_filter.mp hc₂).2; subst h; omega
        rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hsubB2R_cv, hsubB2R_cv]
        simpa [hne] using hlag_prod v c₁ c₂
    · rcases List.mem_flatMap.mp hedge with ⟨e, he_mem, h1⟩
      rcases List.mem_map.mp h1 with ⟨c, _, rfl⟩
      rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, hsubB2R_cv, hsubB2R_cv]
      have hEdge_deg : polyDeg (kColorRootEdgePoly F k e.1 e.2) ≤ k - 1 := by
        dsimp only [kColorRootEdgePoly]
        refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun j _ => ?_)
        have hm := polyDeg_mul_le' ((MvPolynomial.X e.1 : MvPolynomial (Fin n) F) ^ j.val)
          ((MvPolynomial.X e.2 : MvPolynomial (Fin n) F) ^ (k - 1 - j.val))
        have h1 := polyDeg_X_pow_le' (R := F) e.1 j.val
        have h2 := polyDeg_X_pow_le' (R := F) e.2 (k - 1 - j.val)
        have hj := j.isLt; omega
      have hEdge_ax : PureNSDerivesAtDeg F axiomsR (k - 1) (kColorRootEdgePoly F k e.1 e.2) :=
        pureNSDerives_axiom (List.mem_append_right _ (List.mem_map.mpr ⟨e, he_mem, rfl⟩)) hEdge_deg
      have hmulE : PureNSDerivesAtDeg F axiomsR (2 * k)
          (MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
            (lagrangeRootPoly F ω k e.1 c * kColorRootEdgePoly F k e.1 e.2)) := by
        rw [← MvPolynomial.smul_eq_C_mul]
        have hd := polyDeg_lagrangeRootPoly_le F ω k e.1 c
        exact pureNSDerives_smul _ (pureNSDerives_mono (by omega)
          (pureNSDerives_mul_poly (lagrangeRootPoly F ω k e.1 c) hEdge_ax))
      have hdiff_E : PureNSDerivesAtDeg F axiomsR (2 * k)
          (MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
            (lagrangeRootPoly F ω k e.1 c * kColorRootEdgePoly F k e.1 e.2) -
            lagrangeRootPoly F ω k e.1 c * lagrangeRootPoly F ω k e.2 c) := by
        let revFin : Fin k → Fin k := fun j => ⟨k - 1 - j.val, by omega⟩
        have hrev_bij : Function.Bijective revFin := by
          refine ⟨fun a b h => Fin.ext ?_, fun b => ⟨revFin b, Fin.ext ?_⟩⟩
          · have hv := congrArg Fin.val h; dsimp only [revFin] at hv; omega
          · dsimp only [revFin]; omega
        have hL2_rew : lagrangeRootPoly F ω k e.2 c =
            MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
              ∑ j : Fin k, MvPolynomial.C ((ω ^ c.val) ^ j.val) *
                (MvPolynomial.X e.2 : MvPolynomial (Fin n) F) ^ (k - 1 - j.val) := by
          dsimp only [lagrangeRootPoly]
          rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_equiv (Equiv.ofBijective revFin hrev_bij) (fun _ => by simp) (fun j _ => ?_)
          change MvPolynomial.C (k : F)⁻¹ *
              (MvPolynomial.C ((ω⁻¹) ^ (c.val * j.val)) * MvPolynomial.X e.2 ^ j.val) =
            MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
              (MvPolynomial.C ((ω ^ c.val) ^ (k - 1 - j.val)) * MvPolynomial.X e.2 ^ (k - 1 - (k - 1 - j.val)))
          have hsub : k - 1 - (k - 1 - j.val) = j.val := by have := j.isLt; omega
          rw [hsub, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
          congr 2
          have hpow : (ω⁻¹) ^ (c.val * j.val) = ω ^ c.val * (ω ^ c.val) ^ (k - 1 - j.val) := by
            have hinv : (ω⁻¹) ^ (c.val * j.val) * (ω ^ c.val * (ω ^ c.val) ^ (k - 1 - j.val))⁻¹ = 1 := by
              rw [← pow_succ', ← pow_mul, ← inv_pow, ← pow_add,
                show c.val * j.val + c.val * (k - 1 - j.val + 1) = k * c.val by
                  have hj : j.val + (k - 1 - j.val + 1) = k := by have := j.isLt; omega
                  rw [← Nat.mul_add, hj, Nat.mul_comm],
                pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
            exact eq_of_mul_inv_eq_one hinv
          rw [hpow]; ring
        have hfact : MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
            (lagrangeRootPoly F ω k e.1 c * kColorRootEdgePoly F k e.1 e.2) -
            lagrangeRootPoly F ω k e.1 c * lagrangeRootPoly F ω k e.2 c =
            MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
              ∑ j : Fin k, MvPolynomial.X e.2 ^ (k - 1 - j.val) *
                (MvPolynomial.X e.1 ^ j.val * lagrangeRootPoly F ω k e.1 c -
                  MvPolynomial.C ((ω ^ c.val) ^ j.val) * lagrangeRootPoly F ω k e.1 c) := by
          conv_lhs => rhs; rw [hL2_rew]
          dsimp only [kColorRootEdgePoly]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hfact, ← MvPolynomial.smul_eq_C_mul]
        refine pureNSDerives_smul _ (pureNSDerives_sum Finset.univ _ fun j _ => ?_)
        obtain ⟨Q, hQdeg, hQeq⟩ := pow_mul_lagrangeRootPoly_sub hω e.1 c j.val
        rw [hQeq, ← mul_assoc]
        have hm := polyDeg_mul_le' ((MvPolynomial.X e.2 : MvPolynomial (Fin n) F) ^ (k - 1 - j.val)) Q
        have hp := polyDeg_X_pow_le' (R := F) e.2 (k - 1 - j.val)
        have hj := j.isLt
        exact pureNSDerives_mono (by omega)
          (pureNSDerives_mul_poly ((MvPolynomial.X e.2 : MvPolynomial (Fin n) F) ^ (k - 1 - j.val) * Q)
            (hvert_ax e.1))
      have hid : lagrangeRootPoly F ω k e.1 c * lagrangeRootPoly F ω k e.2 c =
          MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
            (lagrangeRootPoly F ω k e.1 c * kColorRootEdgePoly F k e.1 e.2) -
          (MvPolynomial.C ((k : F)⁻¹ * ω ^ c.val) *
            (lagrangeRootPoly F ω k e.1 c * kColorRootEdgePoly F k e.1 e.2) -
            lagrangeRootPoly F ω k e.1 c * lagrangeRootPoly F ω k e.2 c) := by ring
      rw [hid]; exact pureNSDerives_sub hmulE hdiff_E
  have hB_bool : ∀ i : Fin (n * k), ∃ j : Fin axiomsB.length,
      axiomsB[j.val] = MvPolynomial.X i ^ 2 - MvPolynomial.X i :=
    fun i => kColorBoolPoly_has_bool_axioms F G k i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π
    rcases purePC_subst_deg (D := 1) (D_ax := max 2 k) subR2B hsubR2B_deg
      (fun f hf => pureNSDerives_to_purePC (hR2B_ax f hf)) π with ⟨pi1, h1⟩
    let res := purePC_to_pc pi1
    exact ⟨res.1, by rw [res.2.1]; omega⟩
  · intro π
    rcases pureNS_subst_deg (D := 1) (D_ax := max 2 k) subR2B hsubR2B_deg hR2B_ax π with ⟨pi1, h1⟩
    let res := pureNS_to_algNS pi1
    exact ⟨res.1, by rw [res.2.1]; omega⟩
  · intro π
    let res1 := pc_to_purePC_of_bool_mem hB_bool π
    rcases purePC_subst_deg (D := k - 1) (D_ax := 2 * k) subB2R hsubB2R_deg
      (fun f hf => pureNSDerives_to_purePC (hB2R_ax f hf)) res1.1 with ⟨pi2, h2⟩
    exact ⟨pi2, by rw [res1.2.1] at h2; omega⟩
  · intro π
    rcases algNS_to_pureNS_of_bool_mem hB_bool π with ⟨pi1, h1⟩
    rcases pureNS_subst_deg (D := k - 1) (D_ax := 2 * k) subB2R hsubB2R_deg hB2R_ax pi1 with ⟨pi2, h2⟩
    exact ⟨pi2, le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_left (k - 1) h1) (2 * k))⟩

end RootsOfUnityEncoding

/-! ## Section 4: Sharp `k = 2` Constant-Degree Collapse Over Every Field -/

section TwoColorConstantDegreeCollapse

private theorem twoColor_edge_lin_ns {F : Type} [Field F] {n : Nat}
    (G : SimpleGraphSpec n) {u v : Fin n} (_hadj : G.adj u v = true) :
    let xu : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 u 0)
    let zu : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 u 1)
    let xv : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 v 0)
    let zv : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 v 1)
    (1 - xv) * (xu + zu - 1) + zu * (xv + zv - 1) + 1 * (xu * xv) + (-1) * (zu * zv) =
      xu + xv - 1 := by
  dsimp only; ring

private theorem twoColor_edge_pc_step {F : Type} [Field F] {n : Nat}
    (G : SimpleGraphSpec n) {u v : Fin n} (hadj : G.adj u v = true) :
    ∃ steps : List (PCStep F (n * 2)),
      steps.length ≤ 12 ∧
      (∀ p ∈ pcLines (kColorBoolPoly F G 2) steps, polyDeg p ≤ 2 ∧ polySize p ≤ 6) ∧
      (pcLines (kColorBoolPoly F G 2) steps).getLast? =
        some (MvPolynomial.X (colorVar 2 u 0) + MvPolynomial.X (colorVar 2 v 0) - 1) := by
  let axioms := kColorBoolPoly F G 2
  have htot_eq : ∀ w : Fin n,
      ((∑ c : Fin 2, (MvPolynomial.X (colorVar 2 w c) : MvPolynomial (Fin (n * 2)) F)) - 1) =
      MvPolynomial.X (colorVar 2 w 0) + MvPolynomial.X (colorVar 2 w 1) - 1 := fun w => by
    rw [Fin.sum_univ_two]
  obtain ⟨ju, hju_lt, hju⟩ := List.mem_iff_getElem.mp
    (htot_eq u ▸ totalityPoly_mem_kColorBoolPoly F G 2 u)
  obtain ⟨jv, hjv_lt, hjv⟩ := List.mem_iff_getElem.mp
    (htot_eq v ▸ totalityPoly_mem_kColorBoolPoly F G 2 v)
  obtain ⟨je0, hje0_lt, hje0⟩ := List.mem_iff_getElem.mp (edgePoly_adj_mem_kColorBoolPoly F G 2 hadj 0)
  obtain ⟨je1, hje1_lt, hje1⟩ := List.mem_iff_getElem.mp (edgePoly_adj_mem_kColorBoolPoly F G 2 hadj 1)
  let xu : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 u 0)
  let zu : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 u 1)
  let xv : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 v 0)
  let zv : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 v 1)
  let steps : List (PCStep F (n * 2)) :=
    [ .axiomStep ju, .mulVar 0 (colorVar 2 v 0), .lincomb 1 0 (-1) 1,
      .axiomStep jv, .mulVar 3 (colorVar 2 u 1), .lincomb 1 2 1 4,
      .axiomStep je0, .axiomStep je1, .lincomb 1 6 (-1) 7, .lincomb 1 5 1 8 ]
  have hg_ju : axioms.getD ju 0 = xu + zu - 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hju_lt, Option.getD_some]; exact hju
  have hg_jv : axioms.getD jv 0 = xv + zv - 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjv_lt, Option.getD_some]; exact hjv
  have hg_je0 : axioms.getD je0 0 = xu * xv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hje0_lt, Option.getD_some]; exact hje0
  have hg_je1 : axioms.getD je1 0 = zu * zv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hje1_lt, Option.getD_some]; exact hje1
  have hlines : pcLines axioms steps =
      [ xu + zu - 1, xv * (xu + zu - 1), (xu + zu - 1) - xv * (xu + zu - 1),
        xv + zv - 1, zu * (xv + zv - 1), ((xu + zu - 1) - xv * (xu + zu - 1)) + zu * (xv + zv - 1),
        xu * xv, zu * zv, xu * xv - zu * zv, xu + xv - 1 ] := by
    simp only [pcLines, pcLinesAux, pcEvalStep, steps, hg_ju, hg_jv, hg_je0, hg_je1,
      List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
      one_smul, neg_smul, ← sub_eq_add_neg]
    simp only [List.cons.injEq, true_and, and_true]
    repeat (first | constructor | (dsimp only [xu, zu, xv, zv]; ring))
  have hdeg_lin : ∀ a b : Fin (n * 2),
      polyDeg (MvPolynomial.X a + MvPolynomial.X b - 1 : MvPolynomial (Fin (n * 2)) F) ≤ 1 := fun a b =>
    le_trans (polyDeg_sub_le' _ _)
      (max_le (le_trans (polyDeg_add_le' _ _) (max_le (polyDeg_X_le a) (polyDeg_X_le b)))
        (by rw [polyDeg_one_eq]; omega))
  have hsz_lin : ∀ a b : Fin (n * 2),
      polySize (MvPolynomial.X a + MvPolynomial.X b - 1 : MvPolynomial (Fin (n * 2)) F) ≤ 3 := fun a b => by
    have h1 := polySize_sub_le' (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial (Fin (n * 2)) F) 1
    have h2 := polySize_add_le (MvPolynomial.X a : MvPolynomial (Fin (n * 2)) F) (MvPolynomial.X b)
    have h3 := polySize_X_le (R := F) a; have h4 := polySize_X_le (R := F) b
    have h5 := polySize_one_le' (R := F) (n := n * 2); omega
  have hdeg_mulX : ∀ (a : Fin (n * 2)) (p : MvPolynomial (Fin (n * 2)) F),
      polyDeg p ≤ 1 → polyDeg (MvPolynomial.X a * p) ≤ 2 := fun a p hp => by
    have h1 := polyDeg_mul_le' (MvPolynomial.X a : MvPolynomial (Fin (n * 2)) F) p
    have h2 := polyDeg_X_le (R := F) a; omega
  have hsz_mulX : ∀ (a : Fin (n * 2)) (p : MvPolynomial (Fin (n * 2)) F),
      polySize p ≤ 3 → polySize (MvPolynomial.X a * p) ≤ 3 := fun a p hp => by
    have h1 := polySize_mul_le (MvPolynomial.X a : MvPolynomial (Fin (n * 2)) F) p
    have h2 := polySize_X_le (R := F) a; nlinarith
  have hsz_xx : ∀ a b : Fin (n * 2),
      polySize (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin (n * 2)) F) ≤ 1 := fun a b => by
    have h1 := polySize_mul_le (MvPolynomial.X a : MvPolynomial (Fin (n * 2)) F) (MvPolynomial.X b)
    have h2 := polySize_X_le (R := F) a; have h3 := polySize_X_le (R := F) b; nlinarith
  refine ⟨steps, by simp [steps], ?_, ?_⟩
  · rw [hlines]; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_trans (hdeg_lin _ _) (by omega), le_trans (hsz_lin _ _) (by omega)⟩
    · exact ⟨hdeg_mulX _ _ (hdeg_lin _ _), le_trans (hsz_mulX _ _ (hsz_lin _ _)) (by omega)⟩
    · refine ⟨le_trans (polyDeg_sub_le' _ _)
        (max_le (le_trans (hdeg_lin _ _) (by omega)) (hdeg_mulX _ _ (hdeg_lin _ _))), ?_⟩
      have hs := polySize_sub_le' (xu + zu - 1) (xv * (xu + zu - 1))
      have h1 : polySize (xu + zu - 1) ≤ 3 := hsz_lin _ _
      have h2 : polySize (xv * (xu + zu - 1)) ≤ 3 := hsz_mulX _ _ h1
      omega
    · exact ⟨le_trans (hdeg_lin _ _) (by omega), le_trans (hsz_lin _ _) (by omega)⟩
    · exact ⟨hdeg_mulX _ _ (hdeg_lin _ _), le_trans (hsz_mulX _ _ (hsz_lin _ _)) (by omega)⟩
    · have hsimpl : ((xu + zu - 1) - xv * (xu + zu - 1)) + zu * (xv + zv - 1) =
          xu + xv - 1 - xu * xv + zu * zv := by ring
      rw [hsimpl]
      refine ⟨le_trans (polyDeg_add_le' _ _) (max_le (le_trans (polyDeg_sub_le' _ _)
        (max_le (le_trans (hdeg_lin _ _) (by omega)) (polyDeg_X_mul_X_le' _ _)))
        (polyDeg_X_mul_X_le' _ _)), ?_⟩
      have ha := polySize_add_le (xu + xv - 1 - xu * xv) (zu * zv)
      have hs := polySize_sub_le' (xu + xv - 1) (xu * xv)
      have h1 : polySize (xu + xv - 1) ≤ 3 := hsz_lin _ _
      have h2 : polySize (xu * xv) ≤ 1 := hsz_xx _ _
      have h3 : polySize (zu * zv) ≤ 1 := hsz_xx _ _
      omega
    · exact ⟨polyDeg_X_mul_X_le' _ _, le_trans (hsz_xx _ _) (by omega)⟩
    · exact ⟨polyDeg_X_mul_X_le' _ _, le_trans (hsz_xx _ _) (by omega)⟩
    · refine ⟨le_trans (polyDeg_sub_le' _ _) (max_le (polyDeg_X_mul_X_le' _ _) (polyDeg_X_mul_X_le' _ _)), ?_⟩
      have hs := polySize_sub_le' (xu * xv) (zu * zv)
      have h1 : polySize (xu * xv) ≤ 1 := hsz_xx _ _
      have h2 : polySize (zu * zv) ≤ 1 := hsz_xx _ _
      omega
    · exact ⟨le_trans (hdeg_lin _ _) (by omega), le_trans (hsz_lin _ _) (by omega)⟩
  · rw [hlines]; simp [xu, xv]

private def shiftPCStep {R : Type} {n : Nat} (off : Nat) : PCStep R n → PCStep R n
  | .axiomStep j => .axiomStep j
  | .boolStep i => .boolStep i
  | .lincomb a i₁ b i₂ => .lincomb a (i₁ + off) b (i₂ + off)
  | .mulVar i v => .mulVar (i + off) v

private theorem pcLinesAux_shift {R : Type} [CommRing R] {n : Nat}
    (axioms pref : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms (pref ++ acc) (steps.map (shiftPCStep pref.length)) =
        pref ++ pcLinesAux axioms acc steps := by
  intro steps
  induction steps with
  | nil => intro acc; rfl
  | cons s ss ih =>
      intro acc
      simp only [List.map_cons, pcLinesAux]
      have hg : ∀ i, (pref ++ acc).getD (i + pref.length) 0 = acc.getD i 0 := fun i => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_left _ _)]
        simp [Nat.add_sub_cancel]
      have hev : pcEvalStep axioms (pref ++ acc) (shiftPCStep pref.length s) =
          pcEvalStep axioms acc s := by
        cases s with
        | axiomStep j => rfl
        | boolStep i => rfl
        | lincomb a i₁ b i₂ => simp only [shiftPCStep, pcEvalStep, hg]
        | mulVar i v => simp only [shiftPCStep, pcEvalStep, hg]
      rw [hev, List.append_assoc]; exact ih _

private theorem twoColor_walk_pc {F : Type} [Field F] {n : Nat}
    (G : SimpleGraphSpec n) :
    ∀ (w : List (Fin n)) (s t : Fin n) (hne : w ≠ []),
      IsWalk G w → 2 ≤ w.length → w.head hne = s → w.getLast hne = t →
      ∃ steps : List (PCStep F (n * 2)),
        steps.length ≤ 13 * (w.length - 1) ∧
        (∀ p ∈ pcLines (kColorBoolPoly F G 2) steps, polyDeg p ≤ 2 ∧ polySize p ≤ 6) ∧
        (pcLines (kColorBoolPoly F G 2) steps).getLast? =
          some (if (w.length - 1) % 2 = 1 then
                  MvPolynomial.X (colorVar 2 s 0) + MvPolynomial.X (colorVar 2 t 0) - 1
                else
                  MvPolynomial.X (colorVar 2 s 0) - MvPolynomial.X (colorVar 2 t 0)) := by
  intro w
  induction w with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons u rest ih =>
      intro s t hne hwalk hlen hhead hlast
      simp only [List.head_cons] at hhead; subst hhead
      cases rest with
      | nil => simp at hlen
      | cons v tail =>
          have hadj : G.adj u v = true := hwalk.1
          cases tail with
          | nil =>
              simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
              obtain ⟨st, hslen, hbd, hst_last⟩ := twoColor_edge_pc_step (F := F) G hadj
              exact ⟨st, by simp; omega, hbd, by simpa using hst_last⟩
          | cons w₀ ws =>
              have hne_vt : (v :: w₀ :: ws) ≠ [] := List.cons_ne_nil _ _
              have hlast_vt : (v :: w₀ :: ws).getLast hne_vt = t := by
                simpa [List.getLast_cons hne_vt] using hlast
              obtain ⟨st₁, hlen₁, hbd₁, hlast₁⟩ := twoColor_edge_pc_step (F := F) G hadj
              obtain ⟨st₂, hlen₂, hbd₂, hlast₂⟩ :=
                ih v t hne_vt hwalk.2 (by simp) rfl hlast_vt
              let axioms := kColorBoolPoly F G 2
              let l₁ := pcLines axioms st₁
              let l₂ := pcLines axioms st₂
              let st₂' := st₂.map (shiftPCStep l₁.length)
              have h12 : pcLines axioms (st₁ ++ st₂') = l₁ ++ l₂ := by
                dsimp only [pcLines, l₁, l₂, st₂']
                rw [pcLinesAux_append]
                simpa only [List.append_nil] using
                  pcLinesAux_shift axioms (pcLinesAux axioms [] st₁) st₂ []
              have hne₁ : l₁ ≠ [] := fun h => by dsimp only [l₁] at h; rw [h] at hlast₁; cases hlast₁
              have hne₂ : l₂ ≠ [] := fun h => by dsimp only [l₂] at h; rw [h] at hlast₂; cases hlast₂
              have hpos₁ : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
              have hpos₂ : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
              let idx₁ := l₁.length - 1
              let idx₂ := l₁.length + (l₂.length - 1)
              have hget₁ : (l₁ ++ l₂).getD idx₁ 0 =
                  MvPolynomial.X (colorVar 2 u 0) + MvPolynomial.X (colorVar 2 v 0) - 1 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                  ← List.getD_eq_getElem?_getD]
                exact getD_last_of_getLast?_some l₁ 0 _ hlast₁
              have hget₂ : (l₁ ++ l₂).getD idx₂ 0 =
                  if ((v :: w₀ :: ws).length - 1) % 2 = 1 then
                    MvPolynomial.X (colorVar 2 v 0) + MvPolynomial.X (colorVar 2 t 0) - 1
                  else
                    MvPolynomial.X (colorVar 2 v 0) - MvPolynomial.X (colorVar 2 t 0) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
                exact getD_last_of_getLast?_some l₂ 0 _ hlast₂
              let finalStep : PCStep F (n * 2) := .lincomb 1 idx₁ (-1) idx₂
              have hcomb_eq : (1 : F) • (l₁ ++ l₂).getD idx₁ 0 + (-1 : F) • (l₁ ++ l₂).getD idx₂ 0 =
                  if ((u :: v :: w₀ :: ws).length - 1) % 2 = 1 then
                    MvPolynomial.X (colorVar 2 u 0) + MvPolynomial.X (colorVar 2 t 0) - 1
                  else
                    MvPolynomial.X (colorVar 2 u 0) - MvPolynomial.X (colorVar 2 t 0) := by
                rw [hget₁, hget₂, one_smul, neg_smul, one_smul]
                have hpar : (((u :: v :: w₀ :: ws).length - 1) % 2 = 1) ↔
                    ¬ (((v :: w₀ :: ws).length - 1) % 2 = 1) := by simp; omega
                by_cases hp : ((v :: w₀ :: ws).length - 1) % 2 = 1
                · have hp' : ¬ (((u :: v :: w₀ :: ws).length - 1) % 2 = 1) := by tauto
                  simp only [hp, hp', ↓reduceIte]; ring
                · have hp' : ((u :: v :: w₀ :: ws).length - 1) % 2 = 1 := by tauto
                  simp only [hp, hp', ↓reduceIte]; ring
              refine ⟨(st₁ ++ st₂') ++ [finalStep], ?_, ?_, ?_⟩
              · simp only [List.length_append, List.length_singleton, st₂', List.length_map,
                  List.length_cons, List.length_nil] at hlen₂ ⊢
                omega
              · intro p hp
                dsimp only [pcLines] at hp
                rw [pcLinesAux_append, show pcLinesAux axioms [] (st₁ ++ st₂') = l₁ ++ l₂ from h12] at hp
                dsimp only [pcLinesAux, pcEvalStep, finalStep] at hp
                rw [hcomb_eq] at hp
                rcases List.mem_append.mp hp with hp12 | hpl
                · rcases List.mem_append.mp hp12 with hp1 | hp2
                  · exact hbd₁ p hp1
                  · exact hbd₂ p hp2
                · rw [List.mem_singleton.mp hpl]
                  split_ifs
                  · refine ⟨le_trans (polyDeg_sub_le' _ _)
                      (max_le (le_trans (polyDeg_add_le' _ _)
                        (max_le (le_trans (polyDeg_X_le _) (by omega)) (le_trans (polyDeg_X_le _) (by omega))))
                        (by rw [polyDeg_one_eq]; omega)), ?_⟩
                    have h1 := polySize_sub_le'
                      (MvPolynomial.X (colorVar 2 u 0) + MvPolynomial.X (colorVar 2 t 0) :
                        MvPolynomial (Fin (n * 2)) F) 1
                    have h2 := polySize_add_le (MvPolynomial.X (colorVar 2 u 0) :
                      MvPolynomial (Fin (n * 2)) F) (MvPolynomial.X (colorVar 2 t 0))
                    have h3 := polySize_X_le (R := F) (colorVar 2 u 0)
                    have h4 := polySize_X_le (R := F) (colorVar 2 t 0)
                    have h5 := polySize_one_le' (R := F) (n := n * 2); omega
                  · refine ⟨le_trans (polyDeg_sub_le' _ _)
                      (max_le (le_trans (polyDeg_X_le _) (by omega))
                        (le_trans (polyDeg_X_le _) (by omega))), ?_⟩
                    have h1 := polySize_sub_le' (MvPolynomial.X (colorVar 2 u 0) :
                      MvPolynomial (Fin (n * 2)) F) (MvPolynomial.X (colorVar 2 t 0))
                    have h2 := polySize_X_le (R := F) (colorVar 2 u 0)
                    have h3 := polySize_X_le (R := F) (colorVar 2 t 0); omega
              · dsimp only [pcLines]
                rw [pcLinesAux_append, show pcLinesAux axioms [] (st₁ ++ st₂') = l₁ ++ l₂ from h12]
                dsimp only [pcLinesAux, pcEvalStep, finalStep]; rw [hcomb_eq]
                exact getLast?_append_of_some _ _ (by simp)

/-- **Sharp `k = 2` Constant-Degree Algebraic Collapse (`twoColor_pc_const_degree_ub`):**
Over **EVERY field `[Field F]`** (including characteristic `2`), every non-`2`-colorable graph `G`
on `n` vertices admits:
1. a degree-`≤ 2`, linear-size (`≤ 156 * n + 20`) `PCProof F (kColorBoolPoly F G 2)`, and
2. a degree-`≤ 3` `AlgNSRefutation F (kColorBoolPoly F G 2)`. -/
theorem twoColor_pc_const_degree_ub (F : Type) [Field F] {n : Nat}
    {G : SimpleGraphSpec n} (hnot : ¬ IsKColorable G 2) :
    (∃ π : PCProof F (kColorBoolPoly F G 2), π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20) ∧
    (∃ π_ns : AlgNSRefutation F (kColorBoolPoly F G 2), π_ns.deg ≤ 3) := by
  obtain ⟨v₀, r, w, hr1, h2r_lt, hwalk, hwlen, hne, hhead, hlast⟩ :=
    exists_oddClosedWalk_of_not_twoColorable hnot
  let axioms := kColorBoolPoly F G 2
  let x0 : MvPolynomial (Fin (n * 2)) F := MvPolynomial.X (colorVar 2 v₀ 0)
  have h2C : (MvPolynomial.C (2 : F) : MvPolynomial (Fin (n * 2)) F) = 2 := by
    rw [show (2 : F) = (2 : Nat) by norm_num, map_natCast]; norm_num
  have h4C : (MvPolynomial.C (4 : F) : MvPolynomial (Fin (n * 2)) F) = 4 := by
    rw [show (4 : F) = (4 : Nat) by norm_num, map_natCast]; norm_num
  have hn4C : (MvPolynomial.C (-4 : F) : MvPolynomial (Fin (n * 2)) F) = -4 := by
    rw [map_neg, h4C]
  have hpc : ∃ π : PCProof F axioms, π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20 := by
    obtain ⟨stW, hlenW, hbdW, hlastW⟩ := twoColor_walk_pc (F := F) G w v₀ v₀ hne hwalk (by omega) hhead hlast
    have hodd : (w.length - 1) % 2 = 1 := by omega
    simp only [hodd, ↓reduceIte] at hlastW
    let lW := pcLines axioms stW
    have hneW : lW ≠ [] := fun h => by dsimp only [lW] at h; rw [h] at hlastW; cases hlastW
    have hposW : 0 < lW.length := List.length_pos_of_ne_nil hneW
    let idxW := lW.length - 1
    have hgetW : lW.getD idxW 0 = x0 + x0 - 1 := getD_last_of_getLast?_some lW 0 _ hlastW
    let tailSteps : List (PCStep F (n * 2)) :=
      [ .mulVar idxW (colorVar 2 v₀ 0),
        .lincomb (2 : F) lW.length (-1 : F) idxW,
        .boolStep (colorVar 2 v₀ 0),
        .lincomb (1 : F) (lW.length + 1) (-4 : F) (lW.length + 2) ]
    have hfull : pcLines axioms (stW ++ tailSteps) =
        lW ++ [ x0 * (x0 + x0 - 1),
                (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1),
                x0 ^ 2 - x0, 1 ] := by
      dsimp only [pcLines]; rw [pcLinesAux_append]
      change pcLinesAux axioms lW tailSteps = _
      have hg_idxW : ∀ pref : List (MvPolynomial (Fin (n * 2)) F),
          (lW ++ pref).getD idxW 0 = x0 + x0 - 1 := fun pref => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]; exact hgetW
      have hg0 : ∀ a, (lW ++ [a]).getD lW.length 0 = a := fun a => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]; simp
      have hg1 : ∀ a b c, (lW ++ [a, b, c]).getD (lW.length + 1) 0 = b := fun a b c => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp
      have hg2 : ∀ a b c, (lW ++ [a, b, c]).getD (lW.length + 2) 0 = c := fun a b c => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp
      dsimp only [tailSteps, pcLinesAux, pcEvalStep]
      rw [hgetW, hg0, hg_idxW]
      have heq_b : (2 : F) • (x0 * (x0 + x0 - 1)) + (-1 : F) • (x0 + x0 - 1) =
          (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1) := by
        rw [neg_smul, one_smul, ← sub_eq_add_neg]
      rw [heq_b]
      simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
      change lW ++ [x0 * (x0 + x0 - 1), (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1),
          x0 ^ 2 - x0,
          (1 : F) • (lW ++ [x0 * (x0 + x0 - 1), (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1),
              x0 ^ 2 - x0]).getD (lW.length + 1) 0 +
            (-4 : F) • (lW ++ [x0 * (x0 + x0 - 1), (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1),
              x0 ^ 2 - x0]).getD (lW.length + 2) 0] = _
      rw [hg1, hg2]
      have hfinal : (1 : F) • ((2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1)) +
          (-4 : F) • (x0 ^ 2 - x0) = 1 := by
        rw [one_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, h2C, hn4C]; ring
      rw [hfinal]
    have hlast1 : (pcLines axioms (stW ++ tailSteps)).getLast? = some 1 := by
      rw [hfull]; exact getLast?_append_of_some _ _ (by simp)
    let π : PCProof F axioms := ⟨stW ++ tailSteps, hlast1⟩
    have hdeg_x0 : polyDeg x0 ≤ 1 := polyDeg_X_le _
    have hdeg_x02 : polyDeg (x0 ^ 2) ≤ 2 := polyDeg_X_pow_le' _ 2
    have hsz_x0 : polySize x0 ≤ 1 := polySize_X_le _
    have hsz_x02 : polySize (x0 ^ 2) ≤ 1 := by
      rw [sq]; exact le_trans (polySize_mul_le x0 x0) (by nlinarith)
    have hsz_1 : polySize (1 : MvPolynomial (Fin (n * 2)) F) ≤ 1 := polySize_one_le'
    have hbd_tail : ∀ p ∈ ([x0 * (x0 + x0 - 1), (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1),
        x0 ^ 2 - x0, (1 : MvPolynomial (Fin (n * 2)) F)]), polyDeg p ≤ 2 ∧ polySize p ≤ 3 := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · have heq : x0 * (x0 + x0 - 1) = (2 : F) • (x0 ^ 2) + (-1 : F) • x0 := by
          rw [MvPolynomial.smul_eq_C_mul, neg_smul, one_smul, h2C]; ring
        rw [heq]
        exact ⟨le_trans (polyDeg_add_le' _ _) (max_le (le_trans (polyDeg_smul_le' _ _) hdeg_x02)
            (le_trans (polyDeg_smul_le' _ _) (by omega))),
          le_trans (polySize_add_le _ _) (Nat.add_le_add
            (le_trans (polySize_smul_le _ _) hsz_x02) (le_trans (polySize_smul_le _ _) hsz_x0)) |>.trans (by omega)⟩
      · have heq : (2 : F) • (x0 * (x0 + x0 - 1)) - (x0 + x0 - 1) =
            ((4 : F) • (x0 ^ 2) + (-4 : F) • x0) + 1 := by
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
            h2C, h4C, hn4C]; ring
        rw [heq]
        refine ⟨le_trans (polyDeg_add_le' _ _) (max_le
          (le_trans (polyDeg_add_le' _ _) (max_le (le_trans (polyDeg_smul_le' _ _) hdeg_x02)
            (le_trans (polyDeg_smul_le' _ _) (by omega))))
          (by rw [polyDeg_one_eq]; omega)), ?_⟩
        have h1 := polySize_add_le ((4 : F) • (x0 ^ 2) + (-4 : F) • x0) 1
        have h2 := polySize_add_le ((4 : F) • (x0 ^ 2)) ((-4 : F) • x0)
        have h3 := polySize_smul_le (4 : F) (x0 ^ 2)
        have h4 := polySize_smul_le (-4 : F) x0; omega
      · refine ⟨polyDeg_boolAx_le' (colorVar 2 v₀ 0), ?_⟩
        have h1 := polySize_sub_le' (x0 ^ 2) x0; omega
      · exact ⟨by rw [polyDeg_one_eq]; omega, by omega⟩
    refine ⟨π, ?_, ?_⟩
    · rw [pcProof_deg_le_iff]; intro p hp; dsimp only [π] at hp; rw [hfull] at hp
      rcases List.mem_append.mp hp with hpW | hpT
      · exact (hbdW p hpW).1
      · exact (hbd_tail p hpT).1
    · dsimp only [PCProof.size, π]; rw [hfull, List.map_append, List.sum_append]
      have hsum_le : ∀ (l : List (MvPolynomial (Fin (n * 2)) F)) (M : Nat),
          (∀ p ∈ l, polySize p ≤ M) → (l.map polySize).sum ≤ l.length * M := by
        intro l M hM
        induction l with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have ha := hM a List.mem_cons_self
            have has := ih fun p hp => hM p (List.mem_cons_of_mem _ hp)
            rw [Nat.succ_mul]; omega
      have h1 := hsum_le lW 6 (fun p hp => (hbdW p hp).2)
      have h2 := hsum_le _ 3 (fun p hp => (hbd_tail p hp).2)
      have hlW_len : lW.length = stW.length := by
        dsimp only [lW, pcLines]; rw [pcLinesAux_length_eq]; simp
      simp only [List.length_cons, List.length_nil] at h2; omega
  have hns : ∃ π_ns : AlgNSRefutation F axioms, π_ns.deg ≤ 3 := by
    have hwalk_ns : ∀ (wl : List (Fin n)) (s t : Fin n) (hne' : wl ≠ []),
        IsWalk G wl → 2 ≤ wl.length → wl.head hne' = s → wl.getLast hne' = t →
        PureNSDerivesAtDeg F axioms 2
          (if (wl.length - 1) % 2 = 1 then
            MvPolynomial.X (colorVar 2 s 0) + MvPolynomial.X (colorVar 2 t 0) - 1
          else
            MvPolynomial.X (colorVar 2 s 0) - MvPolynomial.X (colorVar 2 t 0)) := by
      intro wl
      induction wl with
      | nil => intro _ _ hne'; exact absurd rfl hne'
      | cons u rest ih =>
          intro s t hne' hw hl hh hlt
          simp only [List.head_cons] at hh; subst hh
          cases rest with
          | nil => simp at hl
          | cons v tail =>
              have hadj : G.adj u v = true := hw.1
              have hedge_ns : PureNSDerivesAtDeg F axioms 2
                  (MvPolynomial.X (colorVar 2 u 0) + MvPolynomial.X (colorVar 2 v 0) - 1) := by
                have hid := twoColor_edge_lin_ns (F := F) G hadj
                dsimp only at hid; rw [← hid]
                have htot_eq : ∀ z : Fin n,
                    ((∑ c : Fin 2, (MvPolynomial.X (colorVar 2 z c) : MvPolynomial (Fin (n * 2)) F)) - 1) =
                    MvPolynomial.X (colorVar 2 z 0) + MvPolynomial.X (colorVar 2 z 1) - 1 := fun z => by
                  rw [Fin.sum_univ_two]
                have hdt : ∀ z : Fin n,
                    polyDeg (MvPolynomial.X (colorVar 2 z 0) + MvPolynomial.X (colorVar 2 z 1) - 1 :
                      MvPolynomial (Fin (n * 2)) F) ≤ 1 := fun z => by
                  rw [← htot_eq z]; exact polyDeg_sum_X_sub_one_le' Finset.univ (colorVar 2 z)
                have ha_u : PureNSDerivesAtDeg F axioms 1
                    (MvPolynomial.X (colorVar 2 u 0) + MvPolynomial.X (colorVar 2 u 1) - 1) :=
                  pureNSDerives_axiom (htot_eq u ▸ totalityPoly_mem_kColorBoolPoly F G 2 u) (hdt u)
                have ha_v : PureNSDerivesAtDeg F axioms 1
                    (MvPolynomial.X (colorVar 2 v 0) + MvPolynomial.X (colorVar 2 v 1) - 1) :=
                  pureNSDerives_axiom (htot_eq v ▸ totalityPoly_mem_kColorBoolPoly F G 2 v) (hdt v)
                have ha_e0 : PureNSDerivesAtDeg F axioms 2
                    (MvPolynomial.X (colorVar 2 u 0) * MvPolynomial.X (colorVar 2 v 0)) :=
                  pureNSDerives_axiom (edgePoly_adj_mem_kColorBoolPoly F G 2 hadj 0) (polyDeg_X_mul_X_le' _ _)
                have ha_e1 : PureNSDerivesAtDeg F axioms 2
                    (MvPolynomial.X (colorVar 2 u 1) * MvPolynomial.X (colorVar 2 v 1)) :=
                  pureNSDerives_axiom (edgePoly_adj_mem_kColorBoolPoly F G 2 hadj 1) (polyDeg_X_mul_X_le' _ _)
                have h1xv : polyDeg ((1 : MvPolynomial (Fin (n * 2)) F) - MvPolynomial.X (colorVar 2 v 0)) ≤ 1 :=
                  le_trans (polyDeg_sub_le' _ _) (max_le (by rw [polyDeg_one_eq]; omega) (polyDeg_X_le _))
                have hzu : polyDeg (MvPolynomial.X (colorVar 2 u 1) : MvPolynomial (Fin (n * 2)) F) ≤ 1 :=
                  polyDeg_X_le _
                have h1p : polyDeg (1 : MvPolynomial (Fin (n * 2)) F) ≤ 0 := by rw [polyDeg_one_eq]
                have hn1p : polyDeg (-1 : MvPolynomial (Fin (n * 2)) F) ≤ 0 := by
                  rw [polyDeg_neg, polyDeg_one_eq]
                exact pureNSDerives_add
                  (pureNSDerives_add
                    (pureNSDerives_add
                      (pureNSDerives_mono (by omega) (pureNSDerives_mul_poly _ ha_u))
                      (pureNSDerives_mono (by omega) (pureNSDerives_mul_poly _ ha_v)))
                    (pureNSDerives_mono (by omega) (pureNSDerives_mul_poly 1 ha_e0)))
                  (pureNSDerives_mono (by omega) (pureNSDerives_mul_poly (-1) ha_e1))
              cases tail with
              | nil =>
                  simp only [List.getLast_cons_cons, List.getLast_singleton] at hlt; subst hlt
                  simpa using hedge_ns
              | cons w₀ ws =>
                  have hne_vt : (v :: w₀ :: ws) ≠ [] := List.cons_ne_nil _ _
                  have hlt_vt : (v :: w₀ :: ws).getLast hne_vt = t := by
                    simpa [List.getLast_cons hne_vt] using hlt
                  have hih := ih v t hne_vt hw.2 (by simp) rfl hlt_vt
                  have hsub := pureNSDerives_sub hedge_ns hih
                  have hpar : (((u :: v :: w₀ :: ws).length - 1) % 2 = 1) ↔
                      ¬ (((v :: w₀ :: ws).length - 1) % 2 = 1) := by simp; omega
                  by_cases hp : ((v :: w₀ :: ws).length - 1) % 2 = 1
                  · have hp' : ¬ (((u :: v :: w₀ :: ws).length - 1) % 2 = 1) := by tauto
                    simp only [hp, hp', ↓reduceIte] at hsub ⊢
                    convert hsub using 1; ring
                  · have hp' : ((u :: v :: w₀ :: ws).length - 1) % 2 = 1 := by tauto
                    simp only [hp, hp', ↓reduceIte] at hsub ⊢
                    convert hsub using 1; ring
    have h2x := hwalk_ns w v₀ v₀ hne hwalk (by omega) hhead hlast
    have hodd : (w.length - 1) % 2 = 1 := by omega
    simp only [hodd, ↓reduceIte] at h2x
    have hdeg_mul : polyDeg (2 * x0 - 1) ≤ 1 := by
      refine le_trans (polyDeg_sub_le' _ _) (max_le ?_ (by rw [polyDeg_one_eq]; omega))
      rw [← h2C]; exact le_trans (polyDeg_C_mul_le' _ _) (polyDeg_X_le _)
    have h1 : PureNSDerivesAtDeg F axioms 3 ((2 * x0 - 1) * (x0 + x0 - 1)) :=
      pureNSDerives_mono (by omega) (pureNSDerives_mul_poly (2 * x0 - 1) h2x)
    obtain ⟨jb, hjb⟩ := kColorBoolPoly_has_bool_axioms F G 2 (colorVar 2 v₀ 0)
    have h2 : PureNSDerivesAtDeg F axioms 3 ((4 : F) • (x0 ^ 2 - x0)) :=
      pureNSDerives_smul (4 : F) (pureNSDerives_axiom (hjb ▸ List.get_mem _ jb)
        (le_trans (polyDeg_boolAx_le' _) (by omega)))
    have h1_der : PureNSDerivesAtDeg F axioms 3 1 := by
      have hid : (1 : MvPolynomial (Fin (n * 2)) F) =
          (2 * x0 - 1) * (x0 + x0 - 1) - (4 : F) • (x0 ^ 2 - x0) := by
        rw [MvPolynomial.smul_eq_C_mul, h4C]; ring
      rw [hid]; exact pureNSDerives_sub h1 h2
    rcases h1_der with ⟨c, hsum, hdeg⟩
    let pL := (List.finRange axioms.length).map c
    have hlen : pL.length = axioms.length := by simp [pL]
    have hg : ∀ j : Fin axioms.length, pL[j.val]'(by rw [hlen]; exact j.isLt) = c j :=
      fun j => by simp [pL]
    let π_pure : PureNSRefutation F axioms := ⟨pL, hlen, by simp_rw [hg]; exact hsum⟩
    have hdeg_p : π_pure.deg ≤ 3 := by
      dsimp only [PureNSRefutation.deg, π_pure]
      apply Finset.sup_le; intro j _
      rw [hg]; split_ifs with hc
      · exact Nat.zero_le _
      · push Not at hc; exact hdeg j hc.1 hc.2
    let res := pureNS_to_algNS π_pure
    exact ⟨res.1, by rw [res.2.1]; exact hdeg_p⟩
  exact ⟨hpc, hns⟩

end TwoColorConstantDegreeCollapse

end PNP.AlgebraicGraphColoringEncodingCore
