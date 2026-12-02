/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShiftedPartialDerivativesCore

/-!
# Regular Arithmetic Formulas (Kayal–Saha–Saptharishi)

This module sets up the formula model of Neeraj Kayal, Chandan Saha and Ramprasad Saptharishi,
*A super-polynomial lower bound for regular arithmetic formulas* (*STOC 2014*, pp. 146–153,
`doi:10.1145/2591796.2591847`), over an arbitrary commutative semiring `F` and polynomials in
`N` variables `Fin N`.

1. **Arithmetic formulas (Section 1).** `AFormula F N` is a tree whose leaves are variables `x_i`
   or constants `c ∈ F`, whose sum gates have an arbitrary fan-in `k` and carry a scalar on every
   incoming edge (so a sum gate computes an arbitrary `F`-linear combination of its children), and
   whose product gates have an arbitrary fan-in `k`. The semantics `AFormula.eval` is an
   `MvPolynomial`; the size measures are the number of leaves `leafCount` and the number of gates
   `gateCount`; the formal (syntactic) degree is `formalDeg`, and
   `totalDegree_eval_le_formalDeg` proves that it bounds the degree of the computed polynomial.
2. **Layer profiles (Section 2).** A `RegProfile` lists, for blocks `j = 0, 1, …, depth - 1`, a
   sum fan-in `sumFan j` and a product fan-in `prodFan j`, followed by a final sum fan-in
   `bottomFan` over the leaves. `Conforms P j Φ` says that `Φ` consists of alternating layers of
   sum and product gates in which every gate of a layer has the fan-in prescribed by `P`, starting
   at block `j`. These are KSS's alternating formulas with uniform fan-in per layer.
   `profDeg P j = ∏_{j ≤ i < depth} prodFan i` is the formal degree of such a formula
   (`totalDegree_eval_le_profDeg`, `formalDeg_le_profDeg`), and its number of leaves is exactly
   `profLeaves P j = (∏_{j ≤ i < depth} sumFan i · prodFan i) · bottomFan` (`leafCount_eq`).
3. **Regular formulas (Section 3).** Following KSS, `IsRegular P Φ` asks that `Φ` conform to `P`
   from the root and that its formal degree be at most twice the degree of its output:
   `profDeg P 0 ≤ 2 · deg(eval Φ)`. Degenerate fan-ins force the zero polynomial
   (`eval_eq_zero_of_bottomFan_eq_zero`, `profDeg_eq_zero_of_prodFan_eq_zero`), and every fan-in of
   a formula computing a nonzero polynomial of positive degree is positive
   (`bottomFan_pos_of_eval_ne_zero`, `prodFan_pos_of_totalDegree_pos`); in that case the product
   of the sum fan-ins is at most the size (`prod_sumFan_le_leafCount`).
4. **Restrictions (Section 4).** `substLeaves ρ Φ` replaces every variable `x_i` by a leaf
   `ρ i` (a variable or a constant). It preserves the layer profile and the size, and evaluates to
   the corresponding algebra substitution of `eval Φ` (`eval_substLeaves`). Zeroing restrictions
   and variable renamings are special cases (`zeroLeaves`, `renameLeaves`).
5. **Depth-3 and depth-4 shapes (Section 5).** A profile of depth `1` is exactly a `ΣΠΣ` formula,
   and `toSigmaPiSigmaPi` reads a depth-`1` conforming formula as a `ΣΠΣΠ` circuit of
   `PNP.ShiftedPartialDerivativesCore` with the same polynomial, top fan-in `sumFan 0`, product
   fan-in `prodFan 0` and bottom degree `1` (`toSigmaPiSigmaPi_eval`,
   `toSigmaPiSigmaPi_hasBounds`). The general cut into depth four is the subject of the next
   module in this chain.
-/

namespace PNP.KSSRegularArithmeticFormulaCore

open scoped BigOperators
open PNP.ShiftedPartialDerivativesCore

/-! ## Section 1: Arithmetic formulas, semantics, size, and formal degree -/

/-- An **arithmetic formula** over `F` in the variables `Fin N`: leaves are variables and
constants; a sum gate of fan-in `k` carries a scalar on each incoming edge; a product gate of
fan-in `k` multiplies its children. -/
inductive AFormula (F : Type) (N : Nat) : Type where
  -- The variable leaf `x_i`.
  | var : Fin N → AFormula F N
  -- The constant leaf `c`.
  | const : F → AFormula F N
  -- The sum gate `∑_{i < k} c_i · Φ_i`.
  | sum : (k : Nat) → (Fin k → F) → (Fin k → AFormula F N) → AFormula F N
  -- The product gate `∏_{i < k} Φ_i`.
  | prod : (k : Nat) → (Fin k → AFormula F N) → AFormula F N

namespace AFormula

variable {F : Type} {N : Nat}

/-- The polynomial computed by a formula. -/
noncomputable def eval [CommSemiring F] : AFormula F N → MvPolynomial (Fin N) F
  | var i => MvPolynomial.X i
  | const c => MvPolynomial.C c
  | sum _ c g => ∑ i, MvPolynomial.C (c i) * eval (g i)
  | prod _ g => ∏ i, eval (g i)

/-- The number of leaves of a formula (the KSS size measure). -/
def leafCount : AFormula F N → Nat
  | var _ => 1
  | const _ => 1
  | sum _ _ g => ∑ i, leafCount (g i)
  | prod _ g => ∑ i, leafCount (g i)

/-- The number of sum and product gates of a formula. -/
def gateCount : AFormula F N → Nat
  | var _ => 0
  | const _ => 0
  | sum _ _ g => 1 + ∑ i, gateCount (g i)
  | prod _ g => 1 + ∑ i, gateCount (g i)

/-- The formal (syntactic) degree: `1` at variables, `0` at constants, the maximum over the
children of a sum gate, and the sum over the children of a product gate. -/
def formalDeg : AFormula F N → Nat
  | var _ => 1
  | const _ => 0
  | sum _ _ g => Finset.univ.sup fun i => formalDeg (g i)
  | prod _ g => ∑ i, formalDeg (g i)

/-- A formula is a leaf if it is a variable or a constant. -/
def IsLeaf : AFormula F N → Prop
  | var _ => True
  | const _ => True
  | sum _ _ _ => False
  | prod _ _ => False

/-- Evaluation of a sum gate. -/
@[simp] theorem eval_sum [CommSemiring F] (k : Nat) (c : Fin k → F) (g : Fin k → AFormula F N) :
    (sum k c g).eval = ∑ i, MvPolynomial.C (c i) * (g i).eval := rfl

/-- Evaluation of a product gate. -/
@[simp] theorem eval_prod [CommSemiring F] (k : Nat) (g : Fin k → AFormula F N) :
    (prod k g).eval = ∏ i, (g i).eval := rfl

/-- Evaluation of a variable leaf. -/
@[simp] theorem eval_var [CommSemiring F] (i : Fin N) :
    (var i : AFormula F N).eval = MvPolynomial.X i := rfl

/-- Evaluation of a constant leaf. -/
@[simp] theorem eval_const [CommSemiring F] (c : F) :
    (const c : AFormula F N).eval = MvPolynomial.C c := rfl

/-- A variable has total degree at most `1` (over every semiring, including the zero ring). -/
theorem totalDegree_X_le_one [CommSemiring F] (i : Fin N) :
    (MvPolynomial.X i : MvPolynomial (Fin N) F).totalDegree ≤ 1 := by
  show (MvPolynomial.monomial (Finsupp.single i 1) (1 : F)).totalDegree ≤ 1
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- A leaf computes a polynomial of total degree at most `1`. -/
theorem totalDegree_eval_le_one_of_isLeaf [CommSemiring F] {Φ : AFormula F N} (h : Φ.IsLeaf) :
    Φ.eval.totalDegree ≤ 1 := by
  cases Φ with
  | var i => exact (totalDegree_X_le_one i)
  | const c => simp
  | sum k c g => exact h.elim
  | prod k g => exact h.elim

/-- A leaf has exactly one leaf. -/
theorem leafCount_of_isLeaf {Φ : AFormula F N} (h : Φ.IsLeaf) : Φ.leafCount = 1 := by
  cases Φ with
  | var i => rfl
  | const c => rfl
  | sum k c g => exact h.elim
  | prod k g => exact h.elim

/-- The total degree of a weighted finite sum is at most the maximum of the total degrees of
the summands. -/
theorem totalDegree_weighted_sum_le [CommSemiring F] {k : Nat} (c : Fin k → F)
    (q : Fin k → MvPolynomial (Fin N) F) (B : Nat) (h : ∀ i, (q i).totalDegree ≤ B) :
    (∑ i, MvPolynomial.C (c i) * q i).totalDegree ≤ B := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa using h i

/-- The total degree of a finite product is at most the sum of the total degrees of the
factors. -/
theorem totalDegree_fin_prod_le [CommSemiring F] {k : Nat}
    (q : Fin k → MvPolynomial (Fin N) F) :
    (∏ i, q i).totalDegree ≤ ∑ i, (q i).totalDegree :=
  MvPolynomial.totalDegree_finsetProd _ _

/-- **Formal degree bounds degree:** `deg (eval Φ) ≤ formalDeg Φ`. -/
theorem totalDegree_eval_le_formalDeg [CommSemiring F] :
    ∀ Φ : AFormula F N, Φ.eval.totalDegree ≤ Φ.formalDeg
  | var i => totalDegree_X_le_one i
  | const c => by simp [formalDeg]
  | sum k c g => by
      refine totalDegree_weighted_sum_le c _ _ fun i => ?_
      exact (totalDegree_eval_le_formalDeg (g i)).trans
        (Finset.le_sup (f := fun i => (g i).formalDeg) (Finset.mem_univ i))
  | prod k g => by
      refine (totalDegree_fin_prod_le _).trans ?_
      exact Finset.sum_le_sum fun i _ => totalDegree_eval_le_formalDeg (g i)

end AFormula

/-! ## Section 2: Layer profiles and conforming formulas -/

/-- A **layer profile** for alternating formulas: blocks `j < depth` consist of a sum layer of
fan-in `sumFan j` above a product layer of fan-in `prodFan j`; below the last block sits a sum
layer of fan-in `bottomFan` whose children are leaves. -/
structure RegProfile where
  -- Number of (sum, product) blocks.
  depth : Nat
  -- Fan-in of the sum gates in block `j`.
  sumFan : Nat → Nat
  -- Fan-in of the product gates in block `j`.
  prodFan : Nat → Nat
  -- Fan-in of the bottom sum gates, whose children are leaves.
  bottomFan : Nat

namespace RegProfile

/-- The formal degree of a formula conforming to `P` from block `j`:
`∏_{j ≤ i < depth} prodFan i`. -/
def profDeg (P : RegProfile) (j : Nat) : Nat :=
  ∏ i ∈ Finset.Ico j P.depth, P.prodFan i

/-- The number of leaves of a formula conforming to `P` from block `j`:
`(∏_{j ≤ i < depth} sumFan i · prodFan i) · bottomFan`. -/
def profLeaves (P : RegProfile) (j : Nat) : Nat :=
  (∏ i ∈ Finset.Ico j P.depth, (P.sumFan i * P.prodFan i)) * P.bottomFan

/-- At the bottom block the formal degree is `1`. -/
theorem profDeg_depth (P : RegProfile) : P.profDeg P.depth = 1 := by
  simp [profDeg]

/-- Peeling off block `j < depth`: `profDeg P j = prodFan j · profDeg P (j + 1)`. -/
theorem profDeg_succ (P : RegProfile) {j : Nat} (hj : j < P.depth) :
    P.profDeg j = P.prodFan j * P.profDeg (j + 1) := by
  unfold profDeg
  rw [Finset.prod_eq_prod_Ico_succ_bot hj]

/-- At the bottom block the number of leaves is `bottomFan`. -/
theorem profLeaves_depth (P : RegProfile) : P.profLeaves P.depth = P.bottomFan := by
  simp [profLeaves]

/-- Peeling off block `j < depth` in the leaf count. -/
theorem profLeaves_succ (P : RegProfile) {j : Nat} (hj : j < P.depth) :
    P.profLeaves j = P.sumFan j * P.prodFan j * P.profLeaves (j + 1) := by
  unfold profLeaves
  rw [Finset.prod_eq_prod_Ico_succ_bot hj]
  ring

end RegProfile

open AFormula

/-- `Conforms P j Φ`: the formula `Φ` has the alternating layered shape prescribed by `P`
starting at block `j`. Every sum gate of block `i` has fan-in `sumFan i`, every product gate of
block `i` has fan-in `prodFan i`, and the bottom sum gates have fan-in `bottomFan` over
leaves. -/
inductive Conforms {F : Type} {N : Nat} (P : RegProfile) : Nat → AFormula F N → Prop where
  -- The bottom layer: a sum gate of fan-in `bottomFan` over leaves.
  | bottom (c : Fin P.bottomFan → F) (g : Fin P.bottomFan → AFormula F N)
      (hg : ∀ i, (g i).IsLeaf) : Conforms P P.depth (.sum P.bottomFan c g)
  -- Block `j < depth`: a sum gate of fan-in `sumFan j` over product gates of fan-in
  -- `prodFan j` over formulas conforming from block `j + 1`.
  | block (j : Nat) (hj : j < P.depth) (c : Fin (P.sumFan j) → F)
      (g : Fin (P.sumFan j) → Fin (P.prodFan j) → AFormula F N)
      (hg : ∀ i r, Conforms P (j + 1) (g i r)) :
      Conforms P j (.sum (P.sumFan j) c fun i => .prod (P.prodFan j) (g i))

namespace Conforms

variable {F : Type} {N : Nat} {P : RegProfile}

/-- A conforming formula starts at a block `j ≤ depth`. -/
theorem le_depth {j : Nat} {Φ : AFormula F N} (h : Conforms P j Φ) : j ≤ P.depth := by
  cases h with
  | bottom c g hg => exact le_rfl
  | block j hj c g hg => exact hj.le

/-- **Exact size:** a formula conforming to `P` from block `j` has exactly `profLeaves P j`
leaves. -/
theorem leafCount_eq {j : Nat} {Φ : AFormula F N} (h : Conforms P j Φ) :
    Φ.leafCount = P.profLeaves j := by
  induction h with
  | bottom c g hg =>
      rw [P.profLeaves_depth]
      simp [leafCount, leafCount_of_isLeaf (hg _)]
  | block j hj c g hg ih =>
      rw [P.profLeaves_succ hj]
      simp only [leafCount, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring

/-- **Formal degree:** a formula conforming to `P` from block `j` has formal degree at most
`profDeg P j` (with equality when the bottom layer contains a variable). -/
theorem formalDeg_le_profDeg {j : Nat} {Φ : AFormula F N} (h : Conforms P j Φ) :
    Φ.formalDeg ≤ P.profDeg j := by
  induction h with
  | bottom c g hg =>
      rw [P.profDeg_depth]
      refine Finset.sup_le fun i _ => ?_
      have := hg i
      generalize g i = Φ at this
      cases Φ with
      | var v => exact le_rfl
      | const c => exact Nat.zero_le _
      | sum k c g => exact this.elim
      | prod k g => exact this.elim
  | block j hj c g hg ih =>
      rw [P.profDeg_succ hj]
      refine Finset.sup_le fun i _ => ?_
      simp only [formalDeg]
      calc ∑ r, (g i r).formalDeg ≤ ∑ _r : Fin (P.prodFan j), P.profDeg (j + 1) :=
            Finset.sum_le_sum fun r _ => ih i r
        _ = P.prodFan j * P.profDeg (j + 1) := by simp

/-- **Degree bound:** a formula conforming to `P` from block `j` computes a polynomial of total
degree at most `profDeg P j`. -/
theorem totalDegree_eval_le_profDeg [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) : Φ.eval.totalDegree ≤ P.profDeg j :=
  (totalDegree_eval_le_formalDeg Φ).trans h.formalDeg_le_profDeg

/-- If the bottom fan-in is `0`, a conforming formula computes `0` (when `j < depth` this needs
every product fan-in to be positive; for the bottom layer itself it is immediate). -/
theorem eval_eq_zero_of_bottomFan_eq_zero [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) (hb : P.bottomFan = 0)
    (hp : ∀ i, j ≤ i → i < P.depth → 0 < P.prodFan i) : Φ.eval = 0 := by
  induction h with
  | bottom c g hg =>
      simp only [eval_sum]
      have : IsEmpty (Fin P.bottomFan) := by rw [hb]; exact Fin.isEmpty'
      exact Finset.sum_of_isEmpty _
  | block j hj c g hg ih =>
      simp only [eval_sum, eval_prod]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hpos := hp j le_rfl hj
      have h0 : (g i ⟨0, hpos⟩).eval = 0 :=
        ih i ⟨0, hpos⟩ fun i' hi' hi'' => hp i' (by omega) hi''
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩) h0, mul_zero]

/-- If some product fan-in at a block `i ≥ j` is `0`, the profile degree from block `j` is `0`
(so a conforming formula computes a constant). -/
theorem profDeg_eq_zero_of_prodFan_eq_zero {j : Nat} {Φ : AFormula F N} (_h : Conforms P j Φ)
    {i : Nat} (hji : j ≤ i) (hi : i < P.depth) (hp : P.prodFan i = 0) : P.profDeg j = 0 := by
  unfold RegProfile.profDeg
  exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hji, hi⟩) hp

/-- A conforming formula computing a polynomial of positive total degree has all product
fan-ins positive. -/
theorem prodFan_pos_of_totalDegree_pos [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) (hdeg : 0 < Φ.eval.totalDegree) :
    ∀ i, j ≤ i → i < P.depth → 0 < P.prodFan i := by
  intro i hji hi
  by_contra hcon
  have hp : P.prodFan i = 0 := by omega
  have h0 := h.profDeg_eq_zero_of_prodFan_eq_zero hji hi hp
  have := h.totalDegree_eval_le_profDeg
  omega

/-- If the sum fan-in of some block `i` with `j ≤ i < depth` is `0`, a conforming formula
computes `0`, provided the product fan-ins of the blocks between `j` and `i` are positive. -/
theorem eval_eq_zero_of_sumFan_eq_zero [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) {i : Nat} (hji : j ≤ i) (hi : i < P.depth) (hs : P.sumFan i = 0)
    (hp : ∀ k, j ≤ k → k < i → 0 < P.prodFan k) : Φ.eval = 0 := by
  induction h with
  | bottom c g hg => omega
  | block j hj c g hg ih =>
      rcases Nat.eq_or_lt_of_le hji with hji' | hji'
      · subst hji'
        simp only [eval_sum]
        have : IsEmpty (Fin (P.sumFan j)) := by rw [hs]; exact Fin.isEmpty'
        exact Finset.sum_of_isEmpty _
      · simp only [eval_sum, eval_prod]
        refine Finset.sum_eq_zero fun i' _ => ?_
        have hpos := hp j le_rfl hji'
        have h0 : (g i' ⟨0, hpos⟩).eval = 0 :=
          ih i' ⟨0, hpos⟩ (by omega) fun k hk hk' => hp k (by omega) hk'
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩) h0, mul_zero]

/-- A conforming formula computing a polynomial of positive total degree has all sum fan-ins
positive. -/
theorem sumFan_pos_of_totalDegree_pos [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) (hdeg : 0 < Φ.eval.totalDegree) :
    ∀ i, j ≤ i → i < P.depth → 0 < P.sumFan i := by
  intro i hji hi
  by_contra hcon
  have h0 := h.eval_eq_zero_of_sumFan_eq_zero hji hi (by omega)
    fun k hk hk' => h.prodFan_pos_of_totalDegree_pos hdeg k hk (by omega)
  rw [h0] at hdeg
  simp at hdeg

/-- A conforming formula computing a polynomial of positive total degree has positive bottom
fan-in. -/
theorem bottomFan_pos_of_eval_ne_zero [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) (hdeg : 0 < Φ.eval.totalDegree) : 0 < P.bottomFan := by
  by_contra hcon
  have hb : P.bottomFan = 0 := by omega
  have h0 := h.eval_eq_zero_of_bottomFan_eq_zero hb (h.prodFan_pos_of_totalDegree_pos hdeg)
  rw [h0] at hdeg
  simp at hdeg

/-- If every product fan-in and the bottom fan-in are positive, the product of the sum fan-ins
from block `j` is at most the number of leaves. -/
theorem prod_sumFan_le_profLeaves (P : RegProfile) (j : Nat)
    (hp : ∀ i, j ≤ i → i < P.depth → 0 < P.prodFan i) (hb : 0 < P.bottomFan) :
    ∏ i ∈ Finset.Ico j P.depth, P.sumFan i ≤ P.profLeaves j := by
  unfold RegProfile.profLeaves
  calc ∏ i ∈ Finset.Ico j P.depth, P.sumFan i
      ≤ ∏ i ∈ Finset.Ico j P.depth, (P.sumFan i * P.prodFan i) := by
        refine Finset.prod_le_prod fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact Nat.le_mul_of_pos_right _ (hp i hi.1 hi.2)
    _ ≤ _ := Nat.le_mul_of_pos_right _ hb

/-- **Sum fan-ins versus size:** for a conforming formula computing a polynomial of positive
degree, `∏_{j ≤ i < depth} sumFan i ≤ leafCount Φ`. -/
theorem prod_sumFan_le_leafCount [CommSemiring F] {j : Nat} {Φ : AFormula F N}
    (h : Conforms P j Φ) (hdeg : 0 < Φ.eval.totalDegree) :
    ∏ i ∈ Finset.Ico j P.depth, P.sumFan i ≤ Φ.leafCount := by
  rw [h.leafCount_eq]
  exact prod_sumFan_le_profLeaves P j (h.prodFan_pos_of_totalDegree_pos hdeg)
    (h.bottomFan_pos_of_eval_ne_zero hdeg)

end Conforms

/-! ## Section 3: Regular formulas -/

/-- **KSS regular formula:** `Φ` conforms to the layer profile `P` from the root, and its formal
degree `profDeg P 0` is at most twice the degree of the polynomial it computes. -/
def IsRegular {F : Type} [CommSemiring F] {N : Nat} (P : RegProfile) (Φ : AFormula F N) : Prop :=
  Conforms P 0 Φ ∧ P.profDeg 0 ≤ 2 * Φ.eval.totalDegree

/-- A regular formula computing a polynomial of degree `d` has formal degree in `[d, 2d]`. -/
theorem IsRegular.profDeg_mem {F : Type} [CommSemiring F] {N : Nat} {P : RegProfile}
    {Φ : AFormula F N} (h : IsRegular P Φ) :
    Φ.eval.totalDegree ≤ P.profDeg 0 ∧ P.profDeg 0 ≤ 2 * Φ.eval.totalDegree :=
  ⟨h.1.totalDegree_eval_le_profDeg, h.2⟩

/-! ## Section 4: Leaf substitutions and restrictions -/

namespace AFormula

variable {F : Type} {N M : Nat}

/-- Replace every variable leaf `x_i` by the formula `ρ i`, keeping constants and gates. -/
def substLeaves (ρ : Fin N → AFormula F M) : AFormula F N → AFormula F M
  | var i => ρ i
  | const c => const c
  | sum k c g => sum k c fun i => substLeaves ρ (g i)
  | prod k g => prod k fun i => substLeaves ρ (g i)

/-- **Semantics of leaf substitution:** `eval (substLeaves ρ Φ)` is the algebra substitution
`x_i ↦ eval (ρ i)` applied to `eval Φ`. -/
theorem eval_substLeaves [CommSemiring F] (ρ : Fin N → AFormula F M) :
    ∀ Φ : AFormula F N,
      (substLeaves ρ Φ).eval = MvPolynomial.aeval (fun i => (ρ i).eval) Φ.eval
  | var i => by simp [substLeaves]
  | const c => by simp [substLeaves]
  | sum k c g => by
      simp only [substLeaves, eval_sum, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [eval_substLeaves ρ (g i)]
  | prod k g => by
      simp only [substLeaves, eval_prod, map_prod]
      exact Finset.prod_congr rfl fun i _ => eval_substLeaves ρ (g i)

/-- Substituting leaves for leaves keeps leaves. -/
theorem isLeaf_substLeaves (ρ : Fin N → AFormula F M) (hρ : ∀ i, (ρ i).IsLeaf)
    {Φ : AFormula F N} (h : Φ.IsLeaf) : (substLeaves ρ Φ).IsLeaf := by
  cases Φ with
  | var i => exact hρ i
  | const c => trivial
  | sum k c g => exact h.elim
  | prod k g => exact h.elim

/-- The zeroing restriction: keep the variables satisfying `keep` and set the others to `0`. -/
def zeroLeaves [Zero F] (keep : Fin N → Prop) [DecidablePred keep] : Fin N → AFormula F N :=
  fun i => if keep i then var i else const 0

/-- Zeroing restrictions send variables to leaves. -/
theorem zeroLeaves_isLeaf [Zero F] (keep : Fin N → Prop) [DecidablePred keep] (i : Fin N) :
    (zeroLeaves (F := F) keep i).IsLeaf := by
  unfold zeroLeaves
  split_ifs <;> trivial

/-- The renaming restriction `x_i ↦ x_{σ i}`. -/
def renameLeaves (σ : Fin N → Fin M) : Fin N → AFormula F M := fun i => var (σ i)

/-- Renamings send variables to leaves. -/
theorem renameLeaves_isLeaf (σ : Fin N → Fin M) (i : Fin N) :
    (renameLeaves (F := F) σ i).IsLeaf := trivial

/-- Renaming the leaves of a formula renames the variables of its polynomial. -/
theorem eval_substLeaves_rename [CommSemiring F] (σ : Fin N → Fin M) (Φ : AFormula F N) :
    (substLeaves (renameLeaves σ) Φ).eval = MvPolynomial.rename σ Φ.eval := by
  rw [eval_substLeaves]
  simp only [renameLeaves, eval_var]
  rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename σ Φ.eval),
    MvPolynomial.aeval_rename]
  rfl

/-- Leaf substitution preserves the number of leaves when every `ρ i` is a leaf. -/
theorem leafCount_substLeaves (ρ : Fin N → AFormula F M) (hρ : ∀ i, (ρ i).IsLeaf) :
    ∀ Φ : AFormula F N, (substLeaves ρ Φ).leafCount = Φ.leafCount
  | var i => leafCount_of_isLeaf (hρ i)
  | const c => rfl
  | sum k c g => by
      simp only [substLeaves, leafCount]
      exact Finset.sum_congr rfl fun i _ => leafCount_substLeaves ρ hρ (g i)
  | prod k g => by
      simp only [substLeaves, leafCount]
      exact Finset.sum_congr rfl fun i _ => leafCount_substLeaves ρ hρ (g i)

end AFormula

/-- **Closure under restrictions:** substituting leaves for variables preserves conformance to
a layer profile. -/
theorem Conforms.substLeaves {F : Type} {N M : Nat} {P : RegProfile} (ρ : Fin N → AFormula F M)
    (hρ : ∀ i, (ρ i).IsLeaf) {j : Nat} {Φ : AFormula F N} (h : Conforms P j Φ) :
    Conforms P j (Φ.substLeaves ρ) := by
  induction h with
  | bottom c g hg =>
      exact Conforms.bottom c _ fun i => AFormula.isLeaf_substLeaves ρ hρ (hg i)
  | block j hj c g hg ih =>
      exact Conforms.block j hj c (fun i r => (g i r).substLeaves ρ) ih

/-! ## Section 5: Depth-3 formulas as depth-4 circuits -/

/-- Read a formula as a single product gate of a depth-4 circuit. -/
noncomputable def singleGateCircuit {F : Type} [CommSemiring F] {N : Nat} (Φ : AFormula F N) :
    SigmaPiSigmaPi F N :=
  ⟨[⟨1, [Φ.eval]⟩]⟩

/-- The single-gate circuit computes `eval Φ`. -/
theorem singleGateCircuit_eval {F : Type} [CommSemiring F] {N : Nat} (Φ : AFormula F N) :
    (singleGateCircuit Φ).eval = Φ.eval := by
  simp [singleGateCircuit, SigmaPiSigmaPi.eval, SPSPGate.eval]

/-- Read a depth-`1` conforming formula `∑_i c_i ∏_r L_{i,r}` (with linear forms `L_{i,r}`) as a
`ΣΠΣΠ` circuit whose factors are the linear forms. -/
noncomputable def toSigmaPiSigmaPi {F : Type} [CommSemiring F] {N : Nat} (s p : Nat)
    (c : Fin s → F) (g : Fin s → Fin p → AFormula F N) : SigmaPiSigmaPi F N :=
  ⟨List.ofFn fun i => ⟨c i, List.ofFn fun r => (g i r).eval⟩⟩

/-- The `ΣΠΣΠ` reading of a depth-`1` formula computes the same polynomial. -/
theorem toSigmaPiSigmaPi_eval {F : Type} [CommSemiring F] {N : Nat} (s p : Nat)
    (c : Fin s → F) (g : Fin s → Fin p → AFormula F N) :
    (toSigmaPiSigmaPi s p c g).eval = (AFormula.sum s c fun i => .prod p (g i)).eval := by
  simp only [toSigmaPiSigmaPi, SigmaPiSigmaPi.eval, SPSPGate.eval, List.map_ofFn, List.sum_ofFn,
    List.prod_ofFn, AFormula.eval_sum, AFormula.eval_prod, Function.comp_def]

/-- The `ΣΠΣΠ` reading of a depth-`1` conforming formula has top fan-in `sumFan 0`, product
fan-in `prodFan 0`, and bottom degree `1`. -/
theorem toSigmaPiSigmaPi_hasBounds {F : Type} [CommSemiring F] {N : Nat} {P : RegProfile}
    (hP : P.depth = 1) (c : Fin (P.sumFan 0) → F)
    (g : Fin (P.sumFan 0) → Fin (P.prodFan 0) → AFormula F N)
    (hg : ∀ i r, Conforms P 1 (g i r)) :
    (toSigmaPiSigmaPi _ _ c g).size = P.sumFan 0 ∧
      (toSigmaPiSigmaPi _ _ c g).HasBounds (P.prodFan 0) 1 := by
  refine ⟨by simp [toSigmaPiSigmaPi, SigmaPiSigmaPi.size], ?_⟩
  intro G hG
  simp only [toSigmaPiSigmaPi, List.mem_ofFn] at hG
  obtain ⟨i, rfl⟩ := hG
  refine ⟨by simp, fun Q hQ => ?_⟩
  simp only [List.mem_ofFn] at hQ
  obtain ⟨r, rfl⟩ := hQ
  have h := (hg i r).totalDegree_eval_le_profDeg
  rwa [← hP, P.profDeg_depth] at h

end PNP.KSSRegularArithmeticFormulaCore
