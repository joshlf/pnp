/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ROABPAndEvalDimensionCore
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.KS01IsolatingWeightCore

/-!
# Read-`k` Oblivious Algebraic Branching Programs, `k`-Gap Collapse, & `P_n` (`AFSSV '16` §2–§3)

This module develops the core model, gap-collapse compilation, evaluation-dimension lower-bound
lemma, and explicit 2-pass varying-order construction of Matthew Anderson, Michael A. Forbes,
Ramprasad Saptharishi, Amir Shpilka, and Ben Lee Volk, *"Identity Testing and Lower Bounds for
Read-`k` Oblivious Algebraic Branching Programs"*, *31st Conference on Computational Complexity
(CCC 2016)*, LIPIcs Vol. 50, pp. 30:1–30:25, `doi:10.4230/LIPIcs.CCC.2016.30` (full report
`ECCC TR15-184`; journal version *ACM Trans. Comput. Theory* 10(1), 2018,
`doi:10.1145/3170709`).

Specifically, we establish:

1. **Read-`k` Oblivious Algebraic Branching Programs (`Section 1`):**
   - Defines `ReadKOABP R n L w` with arbitrary read sequence `readSeq : Fin L → Fin n`,
     matrix-polynomial layers `layers : Fin L → MatPoly R w`, universal evaluation `evalHom`,
     canonical `MvPolynomial` interpretation `toMvPoly`, base-ring functoriality `mapCoeff`,
     constant partial evaluation `partialEvalOABP`, and inactive-layer folding `foldInactive`.
   - Defines `IsReadK`, `IsExactReadK`, `IsKPass`, `IsKPassVarying`, proves `roabpToReadKOABP`,
     Remark 1.3 padding `padToExactReadK`, and individual-degree tracking
     `ReadKOABP.isIndivDegLe_toMvPoly` (`≤ k * d` when each layer has degree `≤ d`).

2. **`k`-Gap Bilinear Expansion, Coefficient-Space Nisan Compilation, & Lemmas 2.6 / 2.10
   (`Section 2`):**
   - Defines `blockCount` and `gapCount S readSeq` (counting maximal contiguous `S`-runs) and
     proves the bilinear matrix-unit decomposition `readKOABP_gap_bilinear_decomp` into at most
     `w ^ (2 * t)` products `P_α(x_S) * Q_α(x_{Sᶜ})`.
   - Derives `evalDim_le_of_gapCount` (bridging directly to `KNS16ExpanderEvalDimROABPCore.evalDim`),
     `evalMatrix_rank_le_of_gapCount` (bridging to `ROABPAndEvalDimensionCore.evalMatrix`), and
     characteristic-free coefficient-space dimension `coeffDim F S f ≤ w ^ (2 * k)` valid over
     every `[Field F]` (including small fields such as `𝔽_2` at arbitrary degree).
   - Proves Nisan's coefficient-space ROABP compilation (`afssv16_theorem_2_4_coeff_compile`)
     preserving exact individual degree `≤ D`, yielding **Lemma 2.10** (`afssv16_lemma_2_10`) and
     **Lemma 2.6** (`afssv16_lemma_2_6`) with compiled ROABP width `w ^ (2 * k)` and layer length
     `≤ k * d + 1`.

3. **Evaluation-Dimension Lower Bound for Linear-Form Products (`Section 3`, Lemma 2.5):**
   - Proves over every `[Field F]` (including `𝔽_2`) both the direct variable-sum form
     `evalDim_prod_add_vars_mul` (with explicit `{0, 1}` partial evaluations) and the general
     linearly independent form `afssv16_lemma_2_5`, plus the disjoint-support specialization
     `afssv16_lemma_2_5_disjoint_forms` used in Lemma 3.6 and Lemma 4.2.

4. **Width-2, 2-Pass Varying-Order OABP for `P_n` (`Section 4`, Eq. (3.1)):**
   - Defines the `n^2`-variate grid polynomial `polyPn F n = (∏_i rowSum_i) * (∏_j colSum_j)`,
     proves `polyPn_ne_zero` over every field, and constructs `polyPnTwoPassOABP F n` of width `2`,
     layer degree `≤ 1`, and 2-pass varying order (row-major then column-major) computing `polyPn`.
-/

set_option autoImplicit false

namespace PNP.AFSSV16ReadKOABPCore

open scoped BigOperators
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.KS01IsolatingWeightCore
open PNP.AlgebraicNaturalProofsCore

/-! ## Shared Polynomial Support & Variable Helpers -/

private theorem vars_smul_subset_aux {R : Type} [CommSemiring R] {n : Nat}
    (c : R) (p : MvPolynomial (Fin n) R) : (c • p).vars ⊆ p.vars := by
  intro v hv
  obtain ⟨d, hd, hdv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
  exact (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.support_smul hd, hdv⟩

private theorem vars_partialEval_subset_aux {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (α : Fin n → F) (p : MvPolynomial (Fin n) F) :
    (partialEval S α p).vars ⊆ p.vars \ S := by
  intro v hv
  rw [p.as_sum, map_sum] at hv
  obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
  rw [partialEval_monomial] at hvd
  have hvd' := vars_smul_subset_aux _ _ hvd
  obtain ⟨e, he, hev⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hvd'
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
  have hed : e = restrictOutside S d := by by_contra hne; simp [Ne.symm hne] at he
  subst hed
  have hne : restrictOutside S d v ≠ 0 := Finsupp.mem_support_iff.mp hev
  have hnotS : v ∉ S := by
    intro hS
    apply hne
    change (if v ∈ S then 0 else d v) = 0
    simp [hS]
  have hdv : d v ≠ 0 := by
    change (if v ∈ S then 0 else d v) ≠ 0 at hne
    simpa [hnotS] using hne
  exact Finset.mem_sdiff.mpr
    ⟨(MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdv⟩, hnotS⟩

private theorem eval_eq_of_eq_on_vars {R : Type} [CommSemiring R] {n : Nat}
    {p : MvPolynomial (Fin n) R} {a b : Fin n → R} (h : ∀ v ∈ p.vars, a v = b v) :
    MvPolynomial.eval a p = MvPolynomial.eval b p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hdv : d v = 0
  · simp [hdv]
  · rw [h v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdv⟩)]

private theorem finRange_drop_cons {L k : Nat} (hk : k < L) :
    (List.finRange L).drop k = ⟨k, hk⟩ :: (List.finRange L).drop (k + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    cases i with
    | zero => simp
    | succ i' =>
        simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ]
        exact Fin.ext (by dsimp; omega)

/-! ## Section 1: `ReadKOABP` Model, Predicates, Folding, Padding, & Degree Bounds -/

section ReadKOABPModel

/-- **Read-`k` Oblivious Algebraic Branching Program (`ReadKOABP R n L w`):**
A layered oblivious ABP of width `w` and length `L` over commutative ring `R` and `n` variables,
where layer `ℓ : Fin L` reads variable `readSeq ℓ : Fin n` via univariate matrix polynomial
`layers ℓ : MatPoly R w`. -/
structure ReadKOABP (R : Type) (n L w : Nat) where
  readSeq : Fin L → Fin n
  init : Fin w → R
  layers : Fin L → MatPoly R w
  final : Fin w → R

/-- Width `w` of a `ReadKOABP R n L w`. -/
def ReadKOABP.width {R : Type} {n L w : Nat} (_ : ReadKOABP R n L w) : Nat := w

/-- Length `L` (number of layers) of a `ReadKOABP R n L w`. -/
def ReadKOABP.length {R : Type} {n L w : Nat} (_ : ReadKOABP R n L w) : Nat := L

/-- Maximum coefficient-list length across all `L` layers of a `ReadKOABP`. -/
def ReadKOABP.maxLayerLen {R : Type} {n L w : Nat} (B : ReadKOABP R n L w) : Nat :=
  ((List.finRange L).map fun ℓ => (B.layers ℓ).length).foldr max 0

private theorem mem_le_foldr_max {a : Nat} : ∀ {xs : List Nat}, a ∈ xs → a ≤ xs.foldr max 0
  | [], h => nomatch h
  | x :: xs, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (mem_le_foldr_max htl) (le_max_right _ _)

/-- Every layer `ℓ` of `B` has coefficient list length at most `B.maxLayerLen`. -/
theorem ReadKOABP.layerLen_le_maxLayerLen {R : Type} {n L w : Nat} (B : ReadKOABP R n L w)
    (ℓ : Fin L) : (B.layers ℓ).length ≤ B.maxLayerLen := by
  unfold ReadKOABP.maxLayerLen
  exact mem_le_foldr_max (List.mem_map.mpr ⟨ℓ, List.mem_finRange ℓ, rfl⟩)

/-- Evaluate a list of layer indices `ks : List (Fin L)` of `B` into a single `w × w` matrix. -/
def ReadKOABP.evalLayerList {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (x : Fin n → S) (ks : List (Fin L)) :
    Matrix (Fin w) (Fin w) S :=
  prodMatList (ks.map fun ℓ => evalMatPoly ι (x (B.readSeq ℓ)) (B.layers ℓ))

/-- Universal `R`-algebra evaluation of a `ReadKOABP R n L w` at `x : Fin n → S`. -/
def ReadKOABP.evalHom {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (x : Fin n → S) : S :=
  (vecMul (fun i => ι (B.init i)) (B.evalLayerList ι x (List.finRange L))) ⬝ᵥ
    (fun j => ι (B.final j))

/-- Pointwise evaluation of a `ReadKOABP R n L w` over `R`. -/
def ReadKOABP.eval {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) (x : Fin n → R) : R :=
  B.evalHom (RingHom.id R) x

/-- Canonical `MvPolynomial (Fin n) R` computed by `B : ReadKOABP R n L w`. -/
noncomputable def ReadKOABP.toMvPoly {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) : MvPolynomial (Fin n) R :=
  B.evalHom MvPolynomial.C MvPolynomial.X

/-- `evalLayerList` distributes over list append. -/
theorem ReadKOABP.evalLayerList_append {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (x : Fin n → S) (ks₁ ks₂ : List (Fin L)) :
    B.evalLayerList ι x (ks₁ ++ ks₂) =
      B.evalLayerList ι x ks₁ * B.evalLayerList ι x ks₂ := by
  simp [ReadKOABP.evalLayerList, List.map_append, prodMatList_append]

/-- Ring homomorphisms commute with `ReadKOABP.evalHom`. -/
theorem ReadKOABP.map_evalHom {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {n L w : Nat}
    (ι : R →+* S) (φ : S →+* T) (B : ReadKOABP R n L w) (x : Fin n → S) :
    φ (B.evalHom ι x) = B.evalHom (φ.comp ι) (fun v => φ (x v)) := by
  unfold ReadKOABP.evalHom ReadKOABP.evalLayerList
  have hmat : (prodMatList ((List.finRange L).map fun ℓ =>
      evalMatPoly ι (x (B.readSeq ℓ)) (B.layers ℓ))).map φ =
      prodMatList ((List.finRange L).map fun ℓ =>
        evalMatPoly (φ.comp ι) (φ (x (B.readSeq ℓ))) (B.layers ℓ)) := by
    rw [map_prodMatList φ, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ℓ _
    exact map_evalMatPoly ι φ (x (B.readSeq ℓ)) (B.layers ℓ)
  have hij : ∀ i j : Fin w,
      φ (prodMatList ((List.finRange L).map fun ℓ =>
        evalMatPoly ι (x (B.readSeq ℓ)) (B.layers ℓ)) i j) =
      prodMatList ((List.finRange L).map fun ℓ =>
        evalMatPoly (φ.comp ι) (φ (x (B.readSeq ℓ))) (B.layers ℓ)) i j := fun i j => by
    simpa only [Matrix.map_apply] using congrArg (fun M => M i j) hmat
  simp only [dotProduct, Matrix.vecMul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hij i j]
  rfl

/-- `MvPolynomial.eval₂Hom ι x` applied to `B.toMvPoly` recovers `B.evalHom ι x`. -/
theorem ReadKOABP.eval₂Hom_toMvPoly {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (x : Fin n → S) :
    MvPolynomial.eval₂Hom ι x B.toMvPoly = B.evalHom ι x := by
  unfold ReadKOABP.toMvPoly
  rw [B.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) MvPolynomial.X]
  have hcomp : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by ext r; simp
  have hx : (fun v => MvPolynomial.eval₂Hom ι x (MvPolynomial.X v)) = x := by
    funext v; exact MvPolynomial.eval₂Hom_X' ι x v
  rw [hcomp, hx]

/-- Pointwise evaluation of `B.toMvPoly` equals `B.eval`. -/
theorem ReadKOABP.eval_toMvPoly {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) (x : Fin n → R) :
    MvPolynomial.eval x B.toMvPoly = B.eval x :=
  B.eval₂Hom_toMvPoly (RingHom.id R) x

/-- Map the scalar coefficients of a `ReadKOABP` along a ring homomorphism `φ : R →+* S`. -/
def ReadKOABP.mapCoeff {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (φ : R →+* S) (B : ReadKOABP R n L w) : ReadKOABP S n L w where
  readSeq := B.readSeq
  init := fun i => φ (B.init i)
  layers := fun ℓ => (B.layers ℓ).map (fun M => M.map φ)
  final := fun j => φ (B.final j)

private theorem evalMatPoly_mapCoeff {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {w : Nat} (φ : R →+* S) (ι : S →+* T) (s : T) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s (mp.map fun M => M.map φ) = evalMatPoly (ι.comp φ) s mp
  | [] => by simp [evalMatPoly]
  | A :: As => by
      simp only [List.map_cons, evalMatPoly, evalMatPoly_mapCoeff φ ι s As]
      ext i j
      simp

/-- Evaluation of `B.mapCoeff φ` composes the ring homomorphism. -/
theorem ReadKOABP.evalHom_mapCoeff {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {n L w : Nat} (φ : R →+* S) (B : ReadKOABP R n L w) (ι : S →+* T) (x : Fin n → T) :
    (B.mapCoeff φ).evalHom ι x = B.evalHom (ι.comp φ) x := by
  unfold ReadKOABP.evalHom ReadKOABP.evalLayerList ReadKOABP.mapCoeff
  dsimp only
  congr 1; congr 1; congr 1
  apply List.map_congr_left
  intro ℓ _
  exact evalMatPoly_mapCoeff φ ι (x (B.readSeq ℓ)) (B.layers ℓ)

/-- `toMvPoly` of `B.mapCoeff φ` equals `MvPolynomial.map φ B.toMvPoly`. -/
theorem ReadKOABP.toMvPoly_mapCoeff {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (φ : R →+* S) (B : ReadKOABP R n L w) :
    (B.mapCoeff φ).toMvPoly = MvPolynomial.map φ B.toMvPoly := by
  unfold ReadKOABP.toMvPoly
  rw [B.evalHom_mapCoeff φ,
    B.map_evalHom MvPolynomial.C (MvPolynomial.map (σ := Fin n) φ) MvPolynomial.X]
  have hcomp : (MvPolynomial.map (σ := Fin n) φ).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin n) S).comp φ := by
    ext r; simp
  have hx : (fun v : Fin n => MvPolynomial.map φ (MvPolynomial.X v)) = MvPolynomial.X := by
    funext v; simp
  rw [hcomp, hx]

/-- Every layer length is preserved by `ReadKOABP.mapCoeff`. -/
theorem ReadKOABP.layerLen_mapCoeff {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (φ : R →+* S) (B : ReadKOABP R n L w) (ℓ : Fin L) :
    ((B.mapCoeff φ).layers ℓ).length = (B.layers ℓ).length := by
  simp [ReadKOABP.mapCoeff]

/-- Embed an `ROABP R n w` directly as a `ReadKOABP R n n w` reading `B.order.posToVar`. -/
def roabpToReadKOABP {R : Type} {n w : Nat} (B : ROABP R n w) : ReadKOABP R n n w where
  readSeq := B.order.posToVar
  init := B.init
  layers := B.layers
  final := B.final

/-- Semantic equivalence of `roabpToReadKOABP`. -/
theorem roabpToReadKOABP_evalHom {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    (B : ROABP R n w) (ι : R →+* S) (x : Fin n → S) :
    (roabpToReadKOABP B).evalHom ι x = B.evalHom ι x := rfl

/-- `toMvPoly` equivalence of `roabpToReadKOABP`. -/
theorem roabpToReadKOABP_toMvPoly {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) :
    (roabpToReadKOABP B).toMvPoly = B.toMvPoly := rfl

/-- Syntactic read-`k` predicate: every variable `v : Fin n` occurs in at most `k` layers. -/
def IsReadK {n L : Nat} (readSeq : Fin L → Fin n) (k : Nat) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).card ≤ k

/-- Exact read-`k` predicate: every variable `v : Fin n` occurs in exactly `k` layers. -/
def IsExactReadK {n L : Nat} (readSeq : Fin L → Fin n) (k : Nat) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).card = k

/-- Every exact read-`k` sequence is read-`k`. -/
theorem IsExactReadK.isReadK {n L k : Nat} {readSeq : Fin L → Fin n}
    (h : IsExactReadK readSeq k) : IsReadK readSeq k :=
  fun v => le_of_eq (h v)

/-- Length bound for read-`k` sequences: `L ≤ k * n`. -/
theorem length_le_of_isReadK {n L k : Nat} {readSeq : Fin L → Fin n}
    (h : IsReadK readSeq k) : L ≤ k * n := by
  have hpart : L = ∑ v : Fin n, (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin n)))
      (f := readSeq) (fun _ _ => Finset.mem_univ _)
    simpa using hcard
  calc L = ∑ v : Fin n, (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).card := hpart
    _ ≤ ∑ _v : Fin n, k := Finset.sum_le_sum fun v _ => h v
    _ = n * k := by simp
    _ = k * n := Nat.mul_comm n k

/-- Exact length formula for exact read-`k` sequences: `L = k * n`. -/
theorem length_eq_of_isExactReadK {n L k : Nat} {readSeq : Fin L → Fin n}
    (h : IsExactReadK readSeq k) : L = k * n := by
  have hpart : L = ∑ v : Fin n, (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin n)))
      (f := readSeq) (fun _ _ => Finset.mem_univ _)
    simpa using hcard
  calc L = ∑ v : Fin n, (Finset.univ.filter fun ℓ : Fin L => readSeq ℓ = v).card := hpart
    _ = ∑ _v : Fin n, k := Finset.sum_congr rfl fun v _ => h v
    _ = n * k := by simp
    _ = k * n := Nat.mul_comm n k

/-- **`k`-Pass Oblivious Predicate (AFSSV Definition 1.4):**
`L = k * n` and layer `ℓ` reads variable `σ.posToVar (ℓ % n)` in the same fixed order `σ`. -/
def IsKPass {n L : Nat} (readSeq : Fin L → Fin n) (k : Nat) (σ : VarOrder n) : Prop :=
  ∃ _hL : L = k * n, ∀ (ℓ : Fin L) (hn : 0 < n),
    readSeq ℓ = σ.posToVar ⟨ℓ.val % n, Nat.mod_lt ℓ.val hn⟩

/-- **`k`-Pass Varying-Order Predicate (AFSSV Definition 1.4):**
`L = k * n` and pass `p = ℓ / n` reads variables in order `σs p`. -/
def IsKPassVarying {n L : Nat} (readSeq : Fin L → Fin n) (k : Nat)
    (σs : Fin k → VarOrder n) : Prop :=
  ∃ hL : L = k * n, ∀ (ℓ : Fin L) (hn : 0 < n),
    readSeq ℓ = (σs ⟨ℓ.val / n, by
      have hlt : ℓ.val < k * n := hL ▸ ℓ.isLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ hlt)⟩).posToVar
      ⟨ℓ.val % n, Nat.mod_lt ℓ.val hn⟩

/-- Every `k`-pass varying-order sequence (and hence every `k`-pass sequence) is exact read-`k`. -/
theorem isExactReadK_of_isKPassVarying {n L k : Nat} {readSeq : Fin L → Fin n}
    {σs : Fin k → VarOrder n} (h : IsKPassVarying readSeq k σs) :
    IsExactReadK readSeq k := by
  rcases h with ⟨hL, hseq⟩
  intro v
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 v
  trans (Finset.univ : Finset (Fin k)).card
  · refine Finset.card_bij
      (fun ℓ _ => ⟨ℓ.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ (hL ▸ ℓ.isLt))⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      have hdiv : a.val / n = b.val / n := congrArg Fin.val hab
      have ha' : readSeq a = v := (Finset.mem_filter.mp ha).2
      have hb' : readSeq b = v := (Finset.mem_filter.mp hb).2
      have hpa := hseq a hn; rw [ha'] at hpa
      have hpb := hseq b hn; rw [hb'] at hpb
      let p : Fin k := ⟨a.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ (hL ▸ a.isLt))⟩
      have hp_eq : (⟨b.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ (hL ▸ b.isLt))⟩ : Fin k) =
          p := Fin.ext hdiv.symm
      have hpb' : v = (σs p).posToVar ⟨b.val % n, Nat.mod_lt b.val hn⟩ := by
        simpa only [hp_eq] using hpb
      have hmod_eq : (⟨a.val % n, Nat.mod_lt a.val hn⟩ : Fin n) =
          ⟨b.val % n, Nat.mod_lt b.val hn⟩ :=
        (σs p).posToVar_injective (hpa.symm.trans hpb')
      have hmod : a.val % n = b.val % n := congrArg Fin.val hmod_eq
      apply Fin.ext
      have h1 := Nat.div_add_mod a.val n
      have h2 := Nat.div_add_mod b.val n
      rw [hdiv, hmod] at h1
      omega
    · intro p _
      have hidx_lt : p.val * n + ((σs p).varToPos v).val < L := by
        rw [hL]
        calc p.val * n + ((σs p).varToPos v).val
            < p.val * n + n := Nat.add_lt_add_left ((σs p).varToPos v).isLt _
          _ = (p.val + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n p.isLt
      have hdiv : (p.val * n + ((σs p).varToPos v).val) / n = p.val := by
        rw [Nat.mul_comm p.val n, Nat.mul_add_div hn,
          Nat.div_eq_of_lt ((σs p).varToPos v).isLt, Nat.add_zero]
      have hmod : (p.val * n + ((σs p).varToPos v).val) % n = ((σs p).varToPos v).val := by
        rw [Nat.mul_comm p.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt ((σs p).varToPos v).isLt]
      refine ⟨⟨p.val * n + ((σs p).varToPos v).val, hidx_lt⟩, ?_, Fin.ext hdiv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hseq _ hn]
      have hp : (⟨(p.val * n + ((σs p).varToPos v).val) / n,
          Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ (hL ▸ hidx_lt))⟩ : Fin k) = p := Fin.ext hdiv
      rw [hp]
      have hpos : (⟨(p.val * n + ((σs p).varToPos v).val) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          (σs p).varToPos v := Fin.ext hmod
      rw [hpos, (σs p).right_inv]
  · simp

/-- Every `k`-pass sequence is `k`-pass varying-order and exact read-`k`. -/
theorem isExactReadK_of_isKPass {n L k : Nat} {readSeq : Fin L → Fin n} {σ : VarOrder n}
    (h : IsKPass readSeq k σ) : IsExactReadK readSeq k :=
  isExactReadK_of_isKPassVarying (σs := fun _ => σ) h

private theorem count_eq_card_fin_filter {α : Type} [DecidableEq α] (xs : List α) (v : α) :
    xs.count v = (Finset.univ.filter fun j : Fin xs.length => xs[j.val] = v).card := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.count_cons, ih]
      let ys : List α := a :: xs
      let S := Finset.univ.filter fun j : Fin (xs.length + 1) => ys[j.val] = v
      have hbij : (S.filter fun j => j ≠ 0).card =
          (Finset.univ.filter fun j : Fin xs.length => xs[j.val] = v).card := by
        refine Finset.card_bij
          (fun j hj => ⟨j.val - 1, by
            have h0 : j.val ≠ 0 := fun h => (Finset.mem_filter.mp hj).2 (Fin.ext h)
            omega⟩) ?_ ?_ ?_
        · intro j hj
          have hmem := Finset.mem_filter.mp hj
          have h0 : j.val ≠ 0 := fun h => hmem.2 (Fin.ext h)
          have heq : ys[j.val] = v := (Finset.mem_filter.mp hmem.1).2
          have hidx : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
          rcases hidx with ⟨k, hk⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [ys, hk] using heq
        · intro x hx y hy hxy
          have hx0 : x.val ≠ 0 := fun h => (Finset.mem_filter.mp hx).2 (Fin.ext h)
          have hy0 : y.val ≠ 0 := fun h => (Finset.mem_filter.mp hy).2 (Fin.ext h)
          have hv : x.val - 1 = y.val - 1 := congrArg Fin.val hxy
          exact Fin.ext (by omega)
        · intro k hk
          have heq : xs[k.val] = v := (Finset.mem_filter.mp hk).2
          refine ⟨k.succ, ?_, Fin.ext (by simp)⟩
          simp [S, ys, heq]
      change _ = S.card
      by_cases hav : a = v
      · have h0 : (0 : Fin (xs.length + 1)) ∈ S := by simp [S, ys, hav]
        have hins : insert (0 : Fin (xs.length + 1)) (S.filter fun j => j ≠ 0) = S := by
          ext j; simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨h, _⟩); exact h0; exact h
          · intro h; by_cases hj : j = 0; exact Or.inl hj; exact Or.inr ⟨h, hj⟩
        have hnot : (0 : Fin (xs.length + 1)) ∉ S.filter fun j => j ≠ 0 := by simp
        rw [← hins, Finset.card_insert_of_notMem hnot, hbij, hav, beq_self_eq_true]
        simp [Nat.add_comm]
      · have h0 : (0 : Fin (xs.length + 1)) ∉ S := by simp [S, ys, hav]
        have heqS : S.filter (fun j => j ≠ 0) = S := by
          ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hj h0'; exact h0 (h0' ▸ hj)
        rw [← heqS, hbij]
        have hb : (a == v) = false := beq_false_of_ne hav
        simp [hb]

/-- **Remark 1.3 Padding (`ReadKOABP.padToExactReadK`):**
Given any `ReadKOABP R n L w` with `IsReadK B.readSeq k`, appends identity layers `[1]` so that
every variable occurs in exactly `k` layers while preserving width `w`, `toMvPoly`, and layer
degree `≤ max B.maxLayerLen 1`. -/
def ReadKOABP.padToExactReadK {R : Type} [CommRing R] {n L w k : Nat}
    (B : ReadKOABP R n L w) (hread : IsReadK B.readSeq k) :
    Σ L', { B' : ReadKOABP R n L' w //
      IsExactReadK B'.readSeq k ∧
      B'.toMvPoly = B.toMvPoly ∧
      (∀ ℓ : Fin L', (B'.layers ℓ).length ≤ max B.maxLayerLen 1) } := by
  let extraList : List (Fin n) :=
    (List.finRange n).flatMap fun v =>
      List.replicate (k - (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card) v
  let L' := L + extraList.length
  let readSeq' : Fin L' → Fin n := fun ℓ =>
    if h : ℓ.val < L then B.readSeq ⟨ℓ.val, h⟩
    else extraList[ℓ.val - L]'(by omega)
  let layers' : Fin L' → MatPoly R w := fun ℓ =>
    if h : ℓ.val < L then B.layers ⟨ℓ.val, h⟩ else [1]
  let B' : ReadKOABP R n L' w :=
    { readSeq := readSeq', init := B.init, layers := layers', final := B.final }
  refine ⟨L', ⟨B', ?_, ?_, ?_⟩⟩
  · intro v
    have hsplit : (Finset.univ.filter fun ℓ : Fin L' => readSeq' ℓ = v).card =
        (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card + extraList.count v := by
      let S₁ : Finset (Fin L') := (Finset.univ.filter fun ℓ : Fin L' => readSeq' ℓ = v).filter
        fun ℓ => ℓ.val < L
      let S₂ : Finset (Fin L') := (Finset.univ.filter fun ℓ : Fin L' => readSeq' ℓ = v).filter
        fun ℓ => ¬ (ℓ.val < L)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S₁ ∪ S₂ = Finset.univ.filter fun ℓ : Fin L' => readSeq' ℓ = v := by
        ext ℓ; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj, count_eq_card_fin_filter]
      congr 1
      · refine Finset.card_bij (fun ℓ hℓ => ⟨ℓ.val, (Finset.mem_filter.mp hℓ).2⟩) ?_ ?_ ?_
        · intro ℓ hℓ
          have hmem := Finset.mem_filter.mp hℓ
          have hr := (Finset.mem_filter.mp hmem.1).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [readSeq', hmem.2] using hr
        · intro a _ b _ hab
          exact Fin.ext (congrArg (Fin.val : Fin L → Nat) hab)
        · intro ℓ hℓ
          have hr := (Finset.mem_filter.mp hℓ).2
          refine ⟨⟨ℓ.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp [S₁, readSeq', ℓ.isLt, hr]
      · refine Finset.card_bij (fun ℓ hℓ => ⟨ℓ.val - L, by
          have := (Finset.mem_filter.mp hℓ).2; omega⟩) ?_ ?_ ?_
        · intro ℓ hℓ
          have hmem := Finset.mem_filter.mp hℓ
          have hr := (Finset.mem_filter.mp hmem.1).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [readSeq', hmem.2] using hr
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval : a.val - L = b.val - L := congrArg (Fin.val : Fin extraList.length → Nat) hab
          exact Fin.ext (by omega)
        · intro j hj
          have hr := (Finset.mem_filter.mp hj).2
          have hnot : ¬ (L + j.val < L) := by omega
          refine ⟨⟨L + j.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, hnot]
          simpa [readSeq', hnot] using hr
    have hextra : extraList.count v =
        k - (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card := by
      dsimp only [extraList]
      rw [List.count_flatMap]
      simp only [Function.comp_def]
      have hsum : ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
          (xs.map fun u =>
            (List.replicate (k - (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = u).card) u).count
              v).sum = k - (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card := by
        intro xs hnd hv
        induction xs with
        | nil => nomatch hv
        | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons]
            by_cases hxv : x = v
            · subst hxv
              have h0 : (xs.map fun u =>
                  (List.replicate (k - (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = u).card)
                    u).count x).sum = 0 := by
                apply List.sum_eq_zero
                intro y hy
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
                have hne : u ≠ x := fun h => hnd.1 (h ▸ hu)
                simp [List.count_replicate, hne]
              simp [h0]
            · have hc0 : (List.replicate
                  (k - (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = x).card) x).count v = 0 := by
                simp [List.count_replicate, hxv]
              rw [hc0, zero_add]
              exact ih hnd.2 ((List.mem_cons.mp hv).resolve_left (Ne.symm hxv))
      exact hsum (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
    rw [hsplit, hextra]
    have hle := hread v
    omega
  · unfold ReadKOABP.toMvPoly ReadKOABP.evalHom
    dsimp only [B']
    have hsplit : List.finRange L' =
        (List.finRange L).map (fun ℓ => ⟨ℓ.val, by omega⟩) ++
        (List.finRange extraList.length).map (fun j => ⟨L + j.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [L']
      · intro i hi₁ hi₂
        by_cases hi : i < L
        · rw [List.getElem_finRange, List.getElem_append_left (by simp [hi])]
          simp
        · rw [List.getElem_finRange, List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          exact Fin.ext (by dsimp; omega)
    rw [hsplit, ReadKOABP.evalLayerList_append]
    have hpref : B'.evalLayerList MvPolynomial.C MvPolynomial.X
        ((List.finRange L).map fun ℓ => ⟨ℓ.val, by omega⟩) =
        B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange L) := by
      unfold ReadKOABP.evalLayerList
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro ℓ _
      dsimp only [Function.comp_def, B', readSeq', layers']
      simp [ℓ.isLt]
    have hsuff : B'.evalLayerList MvPolynomial.C MvPolynomial.X
        ((List.finRange extraList.length).map fun j => ⟨L + j.val, by omega⟩) = 1 := by
      have hgen : ∀ ks : List (Fin L'), (∀ ℓ ∈ ks, ¬ (ℓ.val < L)) →
          B'.evalLayerList MvPolynomial.C MvPolynomial.X ks = 1 := by
        intro ks hks
        induction ks with
        | nil => simp [ReadKOABP.evalLayerList, prodMatList]
        | cons ℓ ks ih =>
            simp only [ReadKOABP.evalLayerList, List.map_cons, prodMatList] at ih ⊢
            rw [ih fun u hu => hks u (List.mem_cons_of_mem ℓ hu)]
            have hnot := hks ℓ List.mem_cons_self
            dsimp only [B', layers']
            simp only [hnot, ↓reduceDIte, evalMatPoly_singleton, Matrix.mul_one]
            ext i j
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      exact hgen _ fun ℓ hℓ => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hℓ
        dsimp; omega
    rw [hpref, hsuff, Matrix.mul_one]
  · intro ℓ
    dsimp only [B', layers']
    split_ifs with h
    · exact le_trans (B.layerLen_le_maxLayerLen ⟨ℓ.val, h⟩) (le_max_left _ _)
    · simp

/-- Constant partial evaluation of `B : ReadKOABP R n L w` fixing `S` via `α`, preserving exact
width `w`, length `L`, and read sequence `B.readSeq`. -/
def ReadKOABP.partialEvalOABP {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) (S : Finset (Fin n)) (α : Fin n → R) : ReadKOABP R n L w where
  readSeq := B.readSeq
  init := B.init
  layers := fun ℓ =>
    if B.readSeq ℓ ∈ S then [evalMatPoly (RingHom.id R) (α (B.readSeq ℓ)) (B.layers ℓ)]
    else B.layers ℓ
  final := B.final

/-- Semantic correctness of `ReadKOABP.partialEvalOABP`. -/
theorem ReadKOABP.toMvPoly_partialEvalOABP {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) (S : Finset (Fin n)) (α : Fin n → R) :
    (B.partialEvalOABP S α).toMvPoly = partialEval S α B.toMvPoly := by
  change (B.partialEvalOABP S α).toMvPoly = (partialEval S α).toRingHom B.toMvPoly
  unfold ReadKOABP.toMvPoly
  rw [B.map_evalHom MvPolynomial.C (partialEval S α).toRingHom MvPolynomial.X]
  unfold ReadKOABP.evalHom ReadKOABP.evalLayerList ReadKOABP.partialEvalOABP
  dsimp only
  have hcomp : (partialEval S α).toRingHom.comp MvPolynomial.C = MvPolynomial.C := by
    ext r; simp [partialEval]
  rw [hcomp]
  congr 1; congr 1; congr 1
  apply List.map_congr_left
  intro ℓ _
  by_cases hmem : B.readSeq ℓ ∈ S
  · simp only [hmem, ↓reduceIte, evalMatPoly_singleton]
    have hmap := map_evalMatPoly (RingHom.id R) (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      (α (B.readSeq ℓ)) (B.layers ℓ)
    have hid : (MvPolynomial.C : R →+* MvPolynomial (Fin n) R).comp (RingHom.id R) =
        MvPolynomial.C := by ext r; rfl
    rw [hmap, hid]
    simp [partialEval, hmem]
  · simp [hmem, partialEval]

private def foldRangeMat {R S : Type} [CommRing R] [CommRing S] {n L w : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (valOff : Fin n → S) (lo hi : Nat) :
    Matrix (Fin w) (Fin w) S :=
  B.evalLayerList ι valOff (((List.finRange L).drop lo).take (hi - lo))

private theorem foldRangeMat_eq_evalLayer {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {n L w : Nat} (B : ReadKOABP R n L w) (ι : R →+* S) (valOff : Fin n → S)
    (ψ : S →+* T) (x : Fin n → T) {lo hi : Nat}
    (hx : ∀ ℓ : Fin L, lo ≤ ℓ.val → ℓ.val < hi → x (B.readSeq ℓ) = ψ (valOff (B.readSeq ℓ))) :
    (foldRangeMat B ι valOff lo hi).map ψ =
      B.evalLayerList (ψ.comp ι) x (((List.finRange L).drop lo).take (hi - lo)) := by
  unfold foldRangeMat ReadKOABP.evalLayerList
  rw [map_prodMatList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ℓ hℓ
  have hmem_drop := List.mem_of_mem_take hℓ
  have hlo : lo ≤ ℓ.val := by
    obtain ⟨i, _, hi_eq⟩ := List.mem_iff_getElem.mp hmem_drop
    simp only [List.getElem_drop, List.getElem_finRange] at hi_eq
    have := congrArg Fin.val hi_eq; dsimp at this; omega
  have hlt : ℓ.val < hi := by
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hℓ
    have hi_sub : i < hi - lo := by simp at hi_len; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hi_eq
    have := congrArg Fin.val hi_eq; dsimp at this; omega
  dsimp only [Function.comp_def]
  rw [map_evalMatPoly, hx ℓ hlo hlt]

/-- **Inactive-Layer Folding (`ReadKOABP.foldInactive`):**
Given `B : ReadKOABP R n L w`, a strictly increasing list of active layer indices
`pos : Fin L' → Fin L` reading variables via `actVar : Fin L' → Fin m`, and a base-ring extension
`ι : R →+* S` assigning inactive layers via `valOff : Fin n → S`, folds every contiguous segment
of inactive layers into a constant matrix over `S`, yielding a `ReadKOABP S m L' w` of the same
width `w` and exact layer lengths `(B.layers (pos k)).length`. -/
def ReadKOABP.foldInactive {R S : Type} [CommRing R] [CommRing S] {n L w m L' : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (valOff : Fin n → S)
    (pos : Fin L' → Fin L) (actVar : Fin L' → Fin m) : ReadKOABP S m L' w where
  readSeq := actVar
  init :=
    match L' with
    | 0 => vecMul (fun i => ι (B.init i)) (foldRangeMat B ι valOff 0 L)
    | _ + 1 => vecMul (fun i => ι (B.init i)) (foldRangeMat B ι valOff 0 (pos 0).val)
  layers := fun k =>
    let p := (pos k).val
    let hi := if hk : k.val + 1 < L' then (pos ⟨k.val + 1, hk⟩).val else L
    matPolyMulRight ((B.layers (pos k)).map fun M => M.map ι)
      (foldRangeMat B ι valOff (p + 1) hi)
  final := fun j => ι (B.final j)

/-- Layer length preservation under `ReadKOABP.foldInactive`. -/
theorem ReadKOABP.layerLen_foldInactive {R S : Type} [CommRing R] [CommRing S] {n L w m L' : Nat}
    (B : ReadKOABP R n L w) (ι : R →+* S) (valOff : Fin n → S)
    (pos : Fin L' → Fin L) (actVar : Fin L' → Fin m) (k : Fin L') :
    ((B.foldInactive ι valOff pos actVar).layers k).length = (B.layers (pos k)).length := by
  simp [ReadKOABP.foldInactive, matPolyMulRight]

/-- Semantic correctness of `ReadKOABP.foldInactive` along any homomorphism `ψ : S →+* T`. -/
theorem ReadKOABP.evalHom_foldInactive {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {n L w m L' : Nat} (B : ReadKOABP R n L w) (ι : R →+* S) (valOff : Fin n → S)
    (pos : Fin L' → Fin L) (actVar : Fin L' → Fin m)
    (hmono : ∀ j₁ j₂ : Fin L', j₁.val < j₂.val → (pos j₁).val < (pos j₂).val)
    (ψ : S →+* T) (y : Fin m → T) (x : Fin n → T)
    (hactive : ∀ k : Fin L', x (B.readSeq (pos k)) = y (actVar k))
    (hinactive : ∀ ℓ : Fin L, (∀ k : Fin L', pos k ≠ ℓ) →
      x (B.readSeq ℓ) = ψ (valOff (B.readSeq ℓ))) :
    (B.foldInactive ι valOff pos actVar).evalHom ψ y = B.evalHom (ψ.comp ι) x := by
  cases L' with
  | zero =>
      unfold ReadKOABP.evalHom ReadKOABP.foldInactive
      dsimp only
      have hdrop0 : ((List.finRange L).drop 0).take (L - 0) = List.finRange L := by
        simp [List.take_of_length_le]
      have hnone : ∀ ℓ : Fin L, 0 ≤ ℓ.val → ℓ.val < L →
          x (B.readSeq ℓ) = ψ (valOff (B.readSeq ℓ)) := fun ℓ _ _ =>
        hinactive ℓ fun k => Fin.elim0 k
      have hmat := foldRangeMat_eq_evalLayer B ι valOff ψ x hnone (lo := 0) (hi := L)
      rw [hdrop0] at hmat
      have hvec : (fun i => ψ (vecMul (fun a => ι (B.init a)) (foldRangeMat B ι valOff 0 L) i)) =
          vecMul (fun a => (ψ.comp ι) (B.init a)) ((foldRangeMat B ι valOff 0 L).map ψ) := by
        ext j; simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
      rw [hvec, hmat]
      have hnil : List.finRange 0 = [] := rfl
      simp [ReadKOABP.evalLayerList, hnil, prodMatList]
  | succ L'' =>
      let hiAt (k : Fin (L'' + 1)) : Nat :=
        if hk : k.val + 1 < L'' + 1 then (pos ⟨k.val + 1, hk⟩).val else L
      have hhi_le : ∀ k : Fin (L'' + 1), hiAt k ≤ L := fun k => by
        dsimp only [hiAt]; split_ifs with hk
        · exact Nat.le_of_lt (pos ⟨k.val + 1, hk⟩).isLt
        · exact le_refl L
      have hp_lt_hi : ∀ k : Fin (L'' + 1), (pos k).val < hiAt k := fun k => by
        dsimp only [hiAt]; split_ifs with hk
        · exact hmono k ⟨k.val + 1, hk⟩ (Nat.lt_succ_self _)
        · exact (pos k).isLt
      have hgap_inact : ∀ (ℓ : Fin L) (k : Fin (L'' + 1)),
          (pos k).val + 1 ≤ ℓ.val → ℓ.val < hiAt k → ∀ r : Fin (L'' + 1), pos r ≠ ℓ := by
        intro ℓ k hlo hhi r hr
        subst hr
        by_cases hlt : r.val ≤ k.val
        · rcases Nat.eq_or_lt_of_le hlt with heq | hlt'
          · have : r = k := Fin.ext heq; subst this; omega
          · have := hmono r k hlt'; omega
        · have hge : k.val + 1 ≤ r.val := by omega
          have hklt : k.val + 1 < L'' + 1 := Nat.lt_of_le_of_lt hge r.isLt
          have hhi_eq : hiAt k = (pos ⟨k.val + 1, hklt⟩).val := by
            dsimp only [hiAt]; simp only [hklt, ↓reduceDIte]
          rw [hhi_eq] at hhi
          rcases Nat.eq_or_lt_of_le hge with heq | hgt
          · have : r = ⟨k.val + 1, hklt⟩ := Fin.ext heq.symm; subst this; omega
          · have := hmono ⟨k.val + 1, hklt⟩ r hgt; omega
      have hstep : ∀ k : Fin (L'' + 1),
          evalMatPoly ψ (y (actVar k)) ((B.foldInactive ι valOff pos actVar).layers k) =
            B.evalLayerList (ψ.comp ι) x
              (((List.finRange L).drop (pos k).val).take (hiAt k - (pos k).val)) := by
        intro k
        dsimp only [ReadKOABP.foldInactive]
        rw [evalMatPoly_matPolyMulRight, evalMatPoly_mapCoeff, ← hactive k]
        have hgap := foldRangeMat_eq_evalLayer B ι valOff ψ x
          (lo := (pos k).val + 1) (hi := hiAt k)
          (fun ℓ hlo hhi => hinactive ℓ (hgap_inact ℓ k hlo hhi))
        change evalMatPoly (ψ.comp ι) (x (B.readSeq (pos k))) (B.layers (pos k)) *
            (foldRangeMat B ι valOff ((pos k).val + 1) (hiAt k)).map ψ = _
        rw [hgap]
        have hcons : ((List.finRange L).drop (pos k).val).take (hiAt k - (pos k).val) =
            pos k :: ((List.finRange L).drop ((pos k).val + 1)).take (hiAt k - ((pos k).val + 1)) := by
          have hp_lt := hp_lt_hi k
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_finRange, List.length_cons]
            have hle := hhi_le k; have hpl := (pos k).isLt; omega
          · intro idx hi₁ hi₂
            cases idx with
            | zero =>
                simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange,
                  List.getElem_cons_zero]
                exact Fin.ext (Nat.add_zero _)
            | succ idx' =>
                simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange,
                  List.getElem_cons_succ]
                exact Fin.ext (by dsimp; omega)
        rw [hcons]
        rfl
      have hprod_tail : ∀ d r : Nat, L'' + 1 - r = d → ∀ hr : r < L'' + 1,
          (B.foldInactive ι valOff pos actVar).evalLayerList ψ y
            ((List.finRange (L'' + 1)).drop r) =
          B.evalLayerList (ψ.comp ι) x ((List.finRange L).drop (pos ⟨r, hr⟩).val) := by
        intro d
        induction d with
        | zero => intro r hd hr; omega
        | succ d ih =>
            intro r hd hr
            rw [finRange_drop_cons hr]
            change evalMatPoly ψ (y (actVar ⟨r, hr⟩))
                ((B.foldInactive ι valOff pos actVar).layers ⟨r, hr⟩) *
              (B.foldInactive ι valOff pos actVar).evalLayerList ψ y
                ((List.finRange (L'' + 1)).drop (r + 1)) = _
            rw [hstep ⟨r, hr⟩]
            by_cases hr1 : r + 1 < L'' + 1
            · rw [ih (r + 1) (by omega) hr1, ← ReadKOABP.evalLayerList_append]
              congr 1
              have hhi_eq : hiAt ⟨r, hr⟩ = (pos ⟨r + 1, hr1⟩).val := by
                dsimp only [hiAt]; simp only [hr1, ↓reduceDIte]
              rw [hhi_eq]
              have hle_pos : (pos ⟨r, hr⟩).val ≤ (pos ⟨r + 1, hr1⟩).val :=
                Nat.le_of_lt (hmono ⟨r, hr⟩ ⟨r + 1, hr1⟩ (Nat.lt_succ_self r))
              have h1 := List.take_append_drop
                ((pos ⟨r + 1, hr1⟩).val - (pos ⟨r, hr⟩).val)
                ((List.finRange L).drop (pos ⟨r, hr⟩).val)
              rw [List.drop_drop, show (pos ⟨r, hr⟩).val +
                ((pos ⟨r + 1, hr1⟩).val - (pos ⟨r, hr⟩).val) = (pos ⟨r + 1, hr1⟩).val by omega]
                at h1
              exact h1
            · have hnil : (List.finRange (L'' + 1)).drop (r + 1) = [] := by
                rw [List.drop_eq_nil_iff]; simp; omega
              have hhi_eq : hiAt ⟨r, hr⟩ = L := by
                dsimp only [hiAt]; simp only [hr1, ↓reduceDIte]
              rw [hnil, hhi_eq]
              simp only [ReadKOABP.evalLayerList, List.map_nil, prodMatList, Matrix.mul_one]
              congr 1
              rw [List.take_of_length_le]; simp
      have hinit_inact : ∀ ℓ : Fin L, 0 ≤ ℓ.val → ℓ.val < (pos 0).val →
          x (B.readSeq ℓ) = ψ (valOff (B.readSeq ℓ)) := by
        intro ℓ _ hlt
        refine hinactive ℓ fun r hr => ?_
        subst hr
        rcases Nat.eq_or_lt_of_le (Nat.zero_le r.val) with h0 | hpos
        · have : r = 0 := Fin.ext h0.symm; subst this; omega
        · have := hmono 0 r hpos; omega
      have hinit_mat := foldRangeMat_eq_evalLayer B ι valOff ψ x hinit_inact
        (lo := 0) (hi := (pos 0).val)
      have hinit_vec : (fun i => ψ ((B.foldInactive ι valOff pos actVar).init i)) =
          vecMul (fun a => (ψ.comp ι) (B.init a))
            (B.evalLayerList (ψ.comp ι) x ((List.finRange L).take (pos 0).val)) := by
        dsimp only [ReadKOABP.foldInactive]
        have hvec : (fun i => ψ (vecMul (fun a => ι (B.init a))
            (foldRangeMat B ι valOff 0 (pos 0).val) i)) =
            vecMul (fun a => (ψ.comp ι) (B.init a))
              ((foldRangeMat B ι valOff 0 (pos 0).val).map ψ) := by
          ext j; simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
        rw [hvec, hinit_mat]; simp
      have htail0 := hprod_tail (L'' + 1) 0 (by omega) (Nat.zero_lt_succ L'')
      simp only [List.drop_zero] at htail0
      unfold ReadKOABP.evalHom
      rw [hinit_vec, htail0]
      change (vecMul (vecMul (fun a => (ψ.comp ι) (B.init a))
          (B.evalLayerList (ψ.comp ι) x ((List.finRange L).take (pos 0).val)))
        (B.evalLayerList (ψ.comp ι) x ((List.finRange L).drop (pos 0).val))) ⬝ᵥ
        (fun j => (ψ.comp ι) (B.final j)) = _
      rw [Matrix.vecMul_vecMul, ← ReadKOABP.evalLayerList_append, List.take_append_drop]

private theorem isIndivDegLe_evalMatPoly {R : Type} [CommRing R] {n w : Nat}
    (v : Fin n) (mp : MatPoly R w) (i j : Fin w) (m : Fin n →₀ ℕ)
    (hm : m ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp i j).support) (u : Fin n) :
    m u ≤ if u = v then mp.length - 1 else 0 := by
  induction mp generalizing m with
  | nil => simp [evalMatPoly] at hm
  | cons A As ih =>
      simp only [evalMatPoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, List.length_cons] at hm ⊢
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hA | hAs
      · have hm0 : m = 0 := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hA
          by_contra hne; exact hA (by simp [Ne.symm hne])
        rw [hm0]; simp
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hAs) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm₁_eq : m₁ = Finsupp.single v 1 := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial] at hm₁
          by_contra hne; exact hm₁ (by simp [Ne.symm hne])
        subst hm₁_eq
        have hih := ih m₂ hm₂
        have hpos : 0 < As.length := by
          cases As with
          | nil => simp [evalMatPoly] at hm₂
          | cons _ _ => simp
        by_cases huv : u = v
        · subst huv
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ↓reduceIte] at hih ⊢
          omega
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne huv,
            huv, ↓reduceIte, zero_add] at hih ⊢
          exact hih

private theorem evalLayerList_deg_bound {R : Type} [CommRing R] {n L w d : Nat}
    (B : ReadKOABP R n L w) (hdeg : ∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1)
    (ks : List (Fin L)) (i j : Fin w) (m : Fin n →₀ ℕ)
    (hm : m ∈ (B.evalLayerList MvPolynomial.C MvPolynomial.X ks i j).support) (u : Fin n) :
    m u ≤ (ks.filter fun ℓ => decide (B.readSeq ℓ = u)).length * d := by
  induction ks generalizing i j m with
  | nil =>
      simp only [ReadKOABP.evalLayerList, List.map_nil, prodMatList, Matrix.one_apply] at hm
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
        have hm0 : m = 0 := by by_contra hne; exact hm (by simp [Ne.symm hne])
        rw [hm0]; simp
      · simp [hij] at hm
  | cons ℓ ks ih =>
      change m ∈ ((evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ) *
        B.evalLayerList MvPolynomial.C MvPolynomial.X ks) i j).support at hm
      rw [Matrix.mul_apply] at hm
      obtain ⟨r, _, hmr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmr) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have h1 := isIndivDegLe_evalMatPoly (B.readSeq ℓ) (B.layers ℓ) i r m₁ hm₁ u
      have h2 := ih r j m₂ hm₂
      have hlen := hdeg ℓ
      simp only [Finsupp.coe_add, Pi.add_apply, List.filter_cons]
      by_cases hu : B.readSeq ℓ = u
      · rw [hu] at h1
        simp only [hu, decide_true, List.length_cons, ↓reduceIte] at h1 ⊢
        calc m₁ u + m₂ u ≤ ((B.layers ℓ).length - 1) +
              (ks.filter fun x => decide (B.readSeq x = u)).length * d := Nat.add_le_add h1 h2
          _ ≤ d + (ks.filter fun x => decide (B.readSeq x = u)).length * d := by omega
          _ = ((ks.filter fun x => decide (B.readSeq x = u)).length + 1) * d := by ring
      · have hu' : u ≠ B.readSeq ℓ := Ne.symm hu
        simp only [hu, hu', decide_false, ↓reduceIte] at h1 ⊢
        have hm10 : m₁ u = 0 := Nat.eq_zero_of_le_zero h1
        rw [hm10, zero_add]
        exact h2

/-- **Individual-Degree Tracking for Read-`k` OABPs:**
If `B : ReadKOABP R n L w` is read-`k` (`IsReadK B.readSeq k`) and every layer has coefficient-list
length at most `d + 1` (univariate degree `≤ d`), then `B.toMvPoly` has individual degree at most
`k * d` in every variable (`IsIndivDegLe B.toMvPoly (k * d)`). -/
theorem ReadKOABP.isIndivDegLe_toMvPoly {R : Type} [CommRing R] {n L w k d : Nat}
    (B : ReadKOABP R n L w) (hread : IsReadK B.readSeq k)
    (hdeg : ∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) :
    IsIndivDegLe B.toMvPoly (k * d) := by
  intro m hm u
  unfold ReadKOABP.toMvPoly ReadKOABP.evalHom at hm
  simp only [dotProduct, Matrix.vecMul] at hm
  obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmj) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have hm₂_0 : m₂ = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm₂
    by_contra hne; exact hm₂ (by simp [Ne.symm hne])
  subst hm₂_0
  obtain ⟨i, _, hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm₁)
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmi) with ⟨m₃, hm₃, m₄, hm₄, rfl⟩
  have hm₃_0 : m₃ = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm₃
    by_contra hne; exact hm₃ (by simp [Ne.symm hne])
  subst hm₃_0
  have hbd := evalLayerList_deg_bound B hdeg (List.finRange L) i j m₄ hm₄ u
  have hcnt : ((List.finRange L).filter fun ℓ => decide (B.readSeq ℓ = u)).length =
      (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = u).card := by
    have heq : (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = u) =
        ((List.finRange L).filter fun ℓ => decide (B.readSeq ℓ = u)).toFinset := by
      ext ℓ; simp
    rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange L).filter _)]
  rw [hcnt] at hbd
  simp only [zero_add, add_zero]
  exact le_trans hbd (Nat.mul_le_mul_right d (hread u))

end ReadKOABPModel

/-! ## Section 2: `k`-Gap Bilinear Expansion, Coefficient-Space Nisan Compilation, & Lemmas 2.6 / 2.10 -/

section GapCollapseAndCompilation

/-- Boolean indicator that index `ℓ : Fin L` starts a maximal contiguous `true`-run of `P`. -/
def isRunStart {L : Nat} (P : Fin L → Bool) (ℓ : Fin L) : Bool :=
  P ℓ && if h : 0 < ℓ.val then !(P ⟨ℓ.val - 1, by omega⟩) else true

/-- Count maximal contiguous `true`-runs of a Boolean predicate on `Fin L`. -/
def blockCount {L : Nat} (P : Fin L → Bool) : Nat :=
  (Finset.univ.filter fun ℓ : Fin L => isRunStart P ℓ = true).card

/-- **AFSSV Gap Count (`gapCount S readSeq`):**
Number of maximal contiguous runs of layers in `readSeq` reading variables from `S`. -/
def gapCount {n L : Nat} (S : Finset (Fin n)) (readSeq : Fin L → Fin n) : Nat :=
  blockCount (fun ℓ => decide (readSeq ℓ ∈ S))

private def listRunsFrom (prev : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => (if b && !prev then 1 else 0) + listRunsFrom b bs

/-- `blockCount P` agrees with `listRunsFrom false ((List.finRange L).map P)`. -/
theorem blockCount_eq_listRunsFrom {L : Nat} (P : Fin L → Bool) :
    blockCount P = listRunsFrom false ((List.finRange L).map P) := by
  have hdesc : ∀ (d k : Nat), L - k = d → ∀ (hk : k ≤ L) (prev : Bool),
      (∀ h0 : 0 < k, prev = P ⟨k - 1, by omega⟩) → (k = 0 → prev = false) →
      (Finset.univ.filter fun ℓ : Fin L => k ≤ ℓ.val ∧ isRunStart P ℓ = true).card =
        listRunsFrom prev (((List.finRange L).drop k).map P) := by
    intro d
    induction d with
    | zero =>
        intro k hd hk prev _ _
        have hkL : k = L := by omega
        rw [hkL]
        have hnil : (List.finRange L).drop L = [] := by rw [List.drop_eq_nil_iff]; simp
        rw [hnil, List.map_nil, listRunsFrom, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℓ _ h; exact absurd ℓ.isLt (Nat.not_lt.mpr h.1)
    | succ d ih =>
        intro k hd hk prev hprev h0
        have hklt : k < L := by omega
        rw [finRange_drop_cons hklt, List.map_cons, listRunsFrom]
        rw [← ih (k + 1) (by omega) (by omega) (P ⟨k, hklt⟩) (fun _ => rfl) (by omega)]
        have hcond : (P ⟨k, hklt⟩ && !prev) = isRunStart P ⟨k, hklt⟩ := by
          unfold isRunStart
          by_cases hk0 : 0 < k
          · simp [hk0, hprev hk0]
          · have hkeq : k = 0 := by omega
            simp [hk0, h0 hkeq]
        rw [hcond]
        let S_all := Finset.univ.filter fun ℓ : Fin L => k ≤ ℓ.val ∧ isRunStart P ℓ = true
        let S_tail := Finset.univ.filter fun ℓ : Fin L => k + 1 ≤ ℓ.val ∧ isRunStart P ℓ = true
        change S_all.card = (if isRunStart P ⟨k, hklt⟩ = true then 1 else 0) + S_tail.card
        by_cases hstart : isRunStart P ⟨k, hklt⟩ = true
        · have hnot : (⟨k, hklt⟩ : Fin L) ∉ S_tail := by simp [S_tail]
          have hins : insert (⟨k, hklt⟩ : Fin L) S_tail = S_all := by
            ext ℓ
            simp only [Finset.mem_insert, S_tail, S_all, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (rfl | ⟨hge, hp⟩)
              · exact ⟨le_refl k, hstart⟩
              · exact ⟨by omega, hp⟩
            · rintro ⟨hge, hp⟩
              by_cases heq : ℓ.val = k
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr ⟨by omega, hp⟩
          rw [← hins, Finset.card_insert_of_notMem hnot, hstart]
          simp [Nat.add_comm]
        · have heqS : S_all = S_tail := by
            ext ℓ
            simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hge, hp⟩
              refine ⟨?_, hp⟩
              by_contra hlt
              have heq : ℓ = ⟨k, hklt⟩ := Fin.ext (show ℓ.val = k by omega)
              exact hstart (heq ▸ hp)
            · rintro ⟨hge, hp⟩; exact ⟨by omega, hp⟩
          rw [heqS]
          simp [hstart]
  have h0 := hdesc L 0 (by omega) (Nat.zero_le L) false
    (fun h => absurd h (Nat.not_lt_zero 0)) (fun _ => rfl)
  simpa [blockCount] using h0

/-- A `k`-pass sequence has `gapCount ≤ k` on every prefix `roabpPrefixSet σ i`. -/
theorem gapCount_kPass_prefix_le {n L k : Nat} {readSeq : Fin L → Fin n} {σ : VarOrder n}
    (hkpass : IsKPass readSeq k σ) (i : Nat) :
    gapCount (roabpPrefixSet σ i) readSeq ≤ k := by
  rcases hkpass with ⟨hL, hseq⟩
  by_cases hn : n = 0
  · subst hn
    have hL0 : L = 0 := by omega
    subst hL0
    simp [gapCount, blockCount]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    unfold gapCount blockCount
    have hsub : (Finset.univ.filter fun ℓ : Fin L =>
        isRunStart (fun j => decide (readSeq j ∈ roabpPrefixSet σ i)) ℓ = true) ⊆
        Finset.univ.filter fun ℓ : Fin L => ℓ.val % n = 0 := by
      intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRunStart, Bool.and_eq_true] at hℓ ⊢
      by_contra hmod
      have hpos : 0 < ℓ.val := by
        by_contra h0
        have hℓ0 : ℓ.val = 0 := by omega
        exact hmod (by simp [hℓ0])
      have hprev := hℓ.2
      simp only [hpos, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not] at hprev
      have hcur : readSeq ℓ ∈ roabpPrefixSet σ i := of_decide_eq_true hℓ.1
      rw [hseq ℓ hn_pos] at hcur
      rw [hseq ⟨ℓ.val - 1, by omega⟩ hn_pos] at hprev
      simp only [roabpPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, σ.left_inv] at hcur hprev
      have hmod_prev : (ℓ.val - 1) % n = ℓ.val % n - 1 := by
        have hlt : 0 < ℓ.val % n := Nat.pos_of_ne_zero hmod
        have hdiv := Nat.div_add_mod ℓ.val n
        have h1 : ℓ.val - 1 = n * (ℓ.val / n) + (ℓ.val % n - 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt ℓ.val hn_pos; omega)]
      omega
    calc (Finset.univ.filter _).card
        ≤ (Finset.univ.filter fun ℓ : Fin L => ℓ.val % n = 0).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_injOn (fun ℓ => ⟨ℓ.val / n,
            Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ (hL ▸ ℓ.isLt))⟩)
            (fun _ _ => Finset.mem_univ _) ?_
          intro a ha b hb hab
          have ha0 : a.val % n = 0 := (Finset.mem_filter.mp ha).2
          have hb0 : b.val % n = 0 := (Finset.mem_filter.mp hb).2
          have hdiv : a.val / n = b.val / n := congrArg Fin.val hab
          apply Fin.ext
          have h1 := Nat.div_add_mod a.val n
          have h2 := Nat.div_add_mod b.val n
          rw [ha0, hdiv] at h1
          rw [hb0] at h2
          omega
      _ = k := by simp

private def groupTagged {A : Type} [CommRing A] {w : Nat} :
    List (Bool × Matrix (Fin w) (Fin w) A) →
      Bool × Matrix (Fin w) (Fin w) A × List (Matrix (Fin w) (Fin w) A × Matrix (Fin w) (Fin w) A)
  | [] => (false, 1, [])
  | (false, M) :: xs =>
      let (_, M₀, pairs) := groupTagged xs
      (false, M * M₀, pairs)
  | (true, N) :: xs =>
      match groupTagged xs with
      | (true, _, (Nhead, Mhead) :: rest) => (true, 1, (N * Nhead, Mhead) :: rest)
      | (_, M₀, pairs) => (true, 1, (N, M₀) :: pairs)

private def evalGrouped {A : Type} [CommRing A] {w : Nat}
    (M₀ : Matrix (Fin w) (Fin w) A) :
    List (Matrix (Fin w) (Fin w) A × Matrix (Fin w) (Fin w) A) → Matrix (Fin w) (Fin w) A
  | [] => M₀
  | (N, M) :: rest => M₀ * N * evalGrouped M rest

private theorem groupTagged_spec {R : Type} [CommRing R] {n w : Nat}
    (S : Finset (Fin n)) :
    ∀ xs : List (Bool × Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)),
      (∀ p ∈ xs, p.1 = true → ∀ i j, ∀ v ∈ (p.2 i j).vars, v ∈ S) →
      (∀ p ∈ xs, p.1 = false → ∀ i j, ∀ v ∈ (p.2 i j).vars, v ∉ S) →
      let g := groupTagged xs
      evalGrouped g.2.1 g.2.2 = prodMatList (xs.map Prod.snd) ∧
      g.2.2.length = listRunsFrom false (xs.map Prod.fst) ∧
      (∀ i j, ∀ v ∈ (g.2.1 i j).vars, v ∉ S) ∧
      (∀ nm ∈ g.2.2, (∀ i j, ∀ v ∈ (nm.1 i j).vars, v ∈ S) ∧
        (∀ i j, ∀ v ∈ (nm.2 i j).vars, v ∉ S)) ∧
      (g.1 = match xs with | [] => false | p :: _ => p.1) ∧
      (g.1 = true → g.2.1 = 1 ∧ g.2.2 ≠ []) := by
  have hmul_in : ∀ (A B : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)),
      (∀ i j v, v ∈ (A i j).vars → v ∈ S) →
      (∀ i j v, v ∈ (B i j).vars → v ∈ S) →
      ∀ i j v, v ∈ ((A * B) i j).vars → v ∈ S := fun A B hA hB i j v hv => by
    rw [Matrix.mul_apply] at hv
    obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvr) with h1 | h2
    · exact hA i r v h1
    · exact hB r j v h2
  have hmul_out : ∀ (A B : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)),
      (∀ i j v, v ∈ (A i j).vars → v ∉ S) →
      (∀ i j v, v ∈ (B i j).vars → v ∉ S) →
      ∀ i j v, v ∈ ((A * B) i j).vars → v ∉ S := fun A B hA hB i j v hv => by
    rw [Matrix.mul_apply] at hv
    obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvr) with h1 | h2
    · exact hA i r v h1
    · exact hB r j v h2
  have hone_vars : ∀ (i j : Fin w) (v : Fin n),
      v ∈ ((1 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)) i j).vars → False := by
    intro i j v hv
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij] at hv
  intro xs
  induction xs with
  | nil =>
      intro _ _
      refine ⟨rfl, rfl, fun i j v hv => False.elim (hone_vars i j v hv),
        fun _ h => absurd h (List.not_mem_nil), rfl, fun h => Bool.false_ne_true h |>.elim⟩
  | cons p xs ih =>
      rcases p with ⟨b, M⟩
      intro hT hF
      have hih := ih (fun q hq => hT q (List.mem_cons_of_mem _ hq))
        (fun q hq => hF q (List.mem_cons_of_mem _ hq))
      rcases hg : groupTagged xs with ⟨tag, M₀, pairs⟩
      rw [hg] at hih
      rcases hih with ⟨heval, hlen, hM₀, hpairs, htag, htrue⟩
      cases b with
      | false =>
          have hM := hF (false, M) List.mem_cons_self rfl
          dsimp only [groupTagged]
          rw [hg]
          refine ⟨?_, ?_, hmul_out M M₀ hM hM₀, hpairs, rfl,
            fun h => Bool.false_ne_true h |>.elim⟩
          · cases pairs with
            | nil =>
                simp only [evalGrouped, List.map_cons, prodMatList] at heval ⊢
                rw [heval]
            | cons nm rest =>
                simp only [evalGrouped, List.map_cons, prodMatList] at heval ⊢
                rw [← heval]
                simp only [Matrix.mul_assoc]
          · simpa [listRunsFrom] using hlen
      | true =>
          have hM := hT (true, M) List.mem_cons_self rfl
          dsimp only [groupTagged]
          rw [hg]
          cases tag with
          | false =>
              have hrun : listRunsFrom true (xs.map Prod.fst) =
                  listRunsFrom false (xs.map Prod.fst) := by
                cases xs with
                | nil => rfl
                | cons q xs' =>
                    have hq : q.1 = false := htag.symm
                    simp [listRunsFrom, hq]
              refine ⟨?_, ?_, fun i j v hv => False.elim (hone_vars i j v hv), ?_, rfl,
                fun _ => ⟨rfl, List.cons_ne_nil _ _⟩⟩
              · simp only [evalGrouped, Matrix.one_mul, List.map_cons, prodMatList, heval]
              · simp only [List.length_cons, List.map_cons, listRunsFrom, Bool.not_false,
                  Bool.and_self, ↓reduceIte, hrun, hlen, Nat.add_comm]
              · intro nm hnm
                rcases List.mem_cons.mp hnm with rfl | hrest
                · exact ⟨hM, hM₀⟩
                · exact hpairs nm hrest
          | true =>
              obtain ⟨hM₀_one, hne⟩ := htrue rfl
              cases pairs with
              | nil => exact absurd rfl hne
              | cons nm rest =>
                  rcases nm with ⟨Nhead, Mhead⟩
                  have hrun : listRunsFrom true (xs.map Prod.fst) + 1 =
                      listRunsFrom false (xs.map Prod.fst) := by
                    cases xs with
                    | nil => cases htag
                    | cons q xs' =>
                        have hq : q.1 = true := htag.symm
                        simp [listRunsFrom, hq, Nat.add_comm]
                  have hhead := hpairs (Nhead, Mhead) List.mem_cons_self
                  refine ⟨?_, ?_, fun i j v hv => False.elim (hone_vars i j v hv), ?_, rfl,
                    fun _ => ⟨rfl, List.cons_ne_nil _ _⟩⟩
                  · subst hM₀_one
                    simp only [evalGrouped, Matrix.one_mul, List.map_cons, prodMatList] at heval ⊢
                    rw [← heval, Matrix.mul_assoc]
                  · simp only [List.length_cons, List.map_cons, listRunsFrom, Bool.not_false,
                      Bool.and_self, ↓reduceIte] at hlen ⊢
                    omega
                  · intro nm' hnm'
                    rcases List.mem_cons.mp hnm' with rfl | hrest
                    · exact ⟨hmul_in M Nhead hM hhead.1, hhead.2⟩
                    · exact hpairs nm' (List.mem_cons_of_mem _ hrest)

private theorem vecMul_mul_three_dot {A : Type} [CommRing A] {w : Nat}
    (u v : Fin w → A) (M₀ N R : Matrix (Fin w) (Fin w) A) :
    (vecMul u (M₀ * N * R)) ⬝ᵥ v =
      ∑ p : Fin w, ∑ q : Fin w,
        (vecMul u M₀ p * N p q) * ((vecMul (fun r => if r = q then 1 else 0) R) ⬝ᵥ v) := by
  have hbasis : ∀ q : Fin w, (vecMul (fun r => if r = q then (1 : A) else 0) R) ⬝ᵥ v =
      (R *ᵥ v) q := fun q => by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct]
  simp_rw [hbasis]
  rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ p : Fin w, vecMul u M₀ p * ∑ q : Fin w, N p q * (R *ᵥ v) q
      = ∑ p : Fin w, ∑ q : Fin w, vecMul u M₀ p * (N p q * (R *ᵥ v) q) := by
        refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    _ = ∑ p : Fin w, ∑ q : Fin w, (vecMul u M₀ p * N p q) * (R *ᵥ v) q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private theorem evalGrouped_bilinear {R : Type} [CommRing R] {n w : Nat} (S : Finset (Fin n)) :
    ∀ (pairs : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R) ×
        Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)))
      (M₀ : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R))
      (u v : Fin w → MvPolynomial (Fin n) R),
      (∀ i, ∀ x ∈ (u i).vars, x ∉ S) →
      (∀ j, ∀ x ∈ (v j).vars, x ∉ S) →
      (∀ i j, ∀ x ∈ (M₀ i j).vars, x ∉ S) →
      (∀ nm ∈ pairs, (∀ i j, ∀ x ∈ (nm.1 i j).vars, x ∈ S) ∧
        (∀ i j, ∀ x ∈ (nm.2 i j).vars, x ∉ S)) →
      ∃ (P Q : (Fin pairs.length → Fin w × Fin w) → MvPolynomial (Fin n) R),
        (∀ α, ∀ x ∈ (P α).vars, x ∈ S) ∧
        (∀ α, ∀ x ∈ (Q α).vars, x ∉ S) ∧
        (vecMul u (evalGrouped M₀ pairs)) ⬝ᵥ v = ∑ α, P α * Q α := by
  intro pairs
  induction pairs with
  | nil =>
      intro M₀ u v hu hv hM₀ _
      refine ⟨fun _ => 1, fun _ => (vecMul u M₀) ⬝ᵥ v, fun _ x hx => by simp at hx, ?_, by simp [evalGrouped]⟩
      intro _ x hx
      simp only [dotProduct, Matrix.vecMul] at hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxj) with h1 | h2
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ h1)
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxi) with hu' | hM'
        · exact hu i x hu'
        · exact hM₀ i j x hM'
      · exact hv j x h2
  | cons nm rest ih =>
      rcases nm with ⟨N, M⟩
      intro M₀ u v hu hv hM₀ hpairs
      have hNM := hpairs (N, M) List.mem_cons_self
      have hrest := fun p hp => hpairs p (List.mem_cons_of_mem _ hp)
      have hbasis_vars : ∀ q i : Fin w,
          ∀ x ∈ ((fun r : Fin w => if r = q then (1 : MvPolynomial (Fin n) R) else 0) i).vars,
            x ∉ S := fun q i x hx => by by_cases hiq : i = q <;> simp [hiq] at hx
      have hstep : ∀ q : Fin w, ∃ (Pq Qq : (Fin rest.length → Fin w × Fin w) → MvPolynomial (Fin n) R),
          (∀ α, ∀ x ∈ (Pq α).vars, x ∈ S) ∧
          (∀ α, ∀ x ∈ (Qq α).vars, x ∉ S) ∧
          (vecMul (fun r => if r = q then 1 else 0) (evalGrouped M rest)) ⬝ᵥ v =
            ∑ α, Pq α * Qq α :=
        fun q => ih M (fun r => if r = q then 1 else 0) v (hbasis_vars q) hv hNM.2 hrest
      choose Pq Qq hPq hQq heq_q using hstep
      let P : (Fin (rest.length + 1) → Fin w × Fin w) → MvPolynomial (Fin n) R := fun α =>
        N (α 0).1 (α 0).2 * Pq (α 0).2 (fun j => α j.succ)
      let Q : (Fin (rest.length + 1) → Fin w × Fin w) → MvPolynomial (Fin n) R := fun α =>
        (vecMul u M₀ (α 0).1) * Qq (α 0).2 (fun j => α j.succ)
      refine ⟨P, Q, ?_, ?_, ?_⟩
      · intro α x hx
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
        · exact hNM.1 (α 0).1 (α 0).2 x h1
        · exact hPq (α 0).2 _ x h2
      · intro α x hx
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
        · simp only [Matrix.vecMul, dotProduct] at h1
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ h1)
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxi) with hu' | hM'
          · exact hu i x hu'
          · exact hM₀ i (α 0).1 x hM'
        · exact hQq (α 0).2 _ x h2
      · rw [evalGrouped, vecMul_mul_three_dot]
        let e : (Fin w × Fin w) × (Fin rest.length → Fin w × Fin w) ≃
            (Fin (rest.length + 1) → Fin w × Fin w) :=
          Fin.consEquiv (fun _ => Fin w × Fin w)
        symm
        change ∑ α : Fin (rest.length + 1) → Fin w × Fin w, P α * Q α = _
        rw [← Equiv.sum_comp e (fun α => P α * Q α), Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [heq_q q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [P, Q, e]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        ring

/-- **Generalized `blockCount` Bilinear Matrix-Unit Decomposition (`readKOABP_blockCount_bilinear_decomp`):**
Given `B : ReadKOABP R n L w`, variable set `S`, and any layer predicate `P : Fin L → Bool` such
that `P ℓ = true` layers only use variables in `S` and `P ℓ = false` layers avoid `S`, `B.toMvPoly`
decomposes into `w ^ (2 * blockCount P)` bilinear products `P_α(x_S) * Q_α(x_{Sᶜ})`. -/
theorem readKOABP_blockCount_bilinear_decomp {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) (S : Finset (Fin n)) (P : Fin L → Bool)
    (hT : ∀ ℓ : Fin L, P ℓ = true →
      ∀ i j, ∀ v ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ) i j).vars,
        v ∈ S)
    (hF : ∀ ℓ : Fin L, P ℓ = false →
      ∀ i j, ∀ v ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ) i j).vars,
        v ∉ S) :
    ∃ (pref suff : (Fin (blockCount P) → Fin w × Fin w) → MvPolynomial (Fin n) R),
      (∀ α, ∀ v ∈ (pref α).vars, v ∈ S) ∧
      (∀ α, ∀ v ∈ (suff α).vars, v ∉ S) ∧
      B.toMvPoly = ∑ α, pref α * suff α := by
  let xs : List (Bool × Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)) :=
    (List.finRange L).map fun ℓ =>
      (P ℓ, evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ))
  have hxsT : ∀ p ∈ xs, p.1 = true → ∀ i j, ∀ v ∈ (p.2 i j).vars, v ∈ S := by
    intro p hp hp1; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hp; exact hT ℓ hp1
  have hxsF : ∀ p ∈ xs, p.1 = false → ∀ i j, ∀ v ∈ (p.2 i j).vars, v ∉ S := by
    intro p hp hp0; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hp; exact hF ℓ hp0
  obtain ⟨heval, hlen, hM₀, hpairs, _, _⟩ := groupTagged_spec S xs hxsT hxsF
  have hlen_eq : (groupTagged xs).2.2.length = blockCount P := by
    rw [hlen, blockCount_eq_listRunsFrom]; congr 1; simp [xs]
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hsum⟩ := evalGrouped_bilinear S (groupTagged xs).2.2 (groupTagged xs).2.1
    (fun i => MvPolynomial.C (B.init i)) (fun j => MvPolynomial.C (B.final j))
    (fun _ _ hv => by simp at hv) (fun _ _ hv => by simp at hv) hM₀ hpairs
  let e : (Fin (blockCount P) → Fin w × Fin w) ≃
      (Fin (groupTagged xs).2.2.length → Fin w × Fin w) :=
    Equiv.arrowCongr (finCongr hlen_eq.symm) (Equiv.refl _)
  refine ⟨fun α => P₀ (e α), fun α => Q₀ (e α), fun α => hP₀ (e α), fun α => hQ₀ (e α), ?_⟩
  rw [Equiv.sum_comp e (fun β => P₀ β * Q₀ β), ← hsum, heval]
  unfold ReadKOABP.toMvPoly ReadKOABP.evalHom ReadKOABP.evalLayerList
  have hmap : xs.map Prod.snd =
      (List.finRange L).map fun ℓ =>
        evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ) := by
    simp [xs]
  rw [hmap]

private theorem evalMatPoly_vars_subset {R : Type} [CommRing R] {n w : Nat}
    (v : Fin n) (mp : MatPoly R w) (i j : Fin w) (u : Fin n)
    (hu : u ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp i j).vars) : u = v := by
  induction mp with
  | nil => simp [evalMatPoly] at hu
  | cons A As ih =>
      simp only [evalMatPoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul] at hu
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with hA | hAs
      · simp at hA
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hAs) with hX | hrec
        · exact Finset.mem_singleton.mp (vars_X_subset v hX)
        · exact ih hrec

/-- **Bilinear Matrix-Unit Decomposition for `gapCount` (`readKOABP_gap_bilinear_decomp`):**
Every `B : ReadKOABP R n L w` decomposes over any variable set `S` into `w ^ (2 * gapCount S B.readSeq)`
bilinear products `pref α * suff α` where `pref α` uses only `S` and `suff α` avoids `S`. -/
theorem readKOABP_gap_bilinear_decomp {R : Type} [CommRing R] {n L w : Nat}
    (B : ReadKOABP R n L w) (S : Finset (Fin n)) :
    ∃ (pref suff : (Fin (gapCount S B.readSeq) → Fin w × Fin w) → MvPolynomial (Fin n) R),
      (∀ α, ∀ v ∈ (pref α).vars, v ∈ S) ∧
      (∀ α, ∀ v ∈ (suff α).vars, v ∉ S) ∧
      B.toMvPoly = ∑ α, pref α * suff α :=
  readKOABP_blockCount_bilinear_decomp B S (fun ℓ => decide (B.readSeq ℓ ∈ S))
    (fun _ hℓ i j v hv => (evalMatPoly_vars_subset _ _ i j v hv) ▸ of_decide_eq_true hℓ)
    (fun _ hℓ i j v hv => (evalMatPoly_vars_subset _ _ i j v hv) ▸ of_decide_eq_false hℓ)

private theorem card_fin_arrow_prod (t w : Nat) :
    Fintype.card (Fin t → Fin w × Fin w) = w ^ (2 * t) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [← pow_two, ← pow_mul, Nat.mul_comm 2 t]

private theorem finrank_span_range_le_card {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype ι] (f : ι → V) :
    Module.finrank F (Submodule.span F (Set.range f)) ≤ Fintype.card ι := by
  classical
  have hcard := finrank_span_le_card (R := F) (Set.range f)
  have hle : (Set.range f).toFinset.card ≤ Fintype.card ι := by
    have h1 : (Set.range f).toFinset = Finset.univ.image f := by ext x; simp
    rw [h1]
    exact Finset.card_image_le.trans (by simp)
  exact le_trans hcard hle

/-- **Evaluation-Dimension Upper Bound from Bilinear Decomposition:**
If `f = ∑ α : ι, pref α * suff α` where each `pref α` uses only `S` and each `suff α` avoids `S`,
then `evalDim F S f ≤ Fintype.card ι`. -/
theorem evalDim_le_of_bilinear_decomp {F : Type} [Field F] {n : Nat} {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F)
    (pref suff : ι → MvPolynomial (Fin n) F)
    (hpref : ∀ α, ∀ v ∈ (pref α).vars, v ∈ S)
    (hsuff : ∀ α, ∀ v ∈ (suff α).vars, v ∉ S)
    (hf : f = ∑ α, pref α * suff α) :
    evalDim F S f ≤ Fintype.card ι := by
  have hsub : evalSubspace F S f ≤ Submodule.span F (Set.range suff) := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [hf, map_sum]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [map_mul, partialEval_eq_self_of_disjoint a (hsuff α)]
    have hconst : partialEval S a (pref α) = MvPolynomial.C (MvPolynomial.eval a (pref α)) := by
      let evC : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
        MvPolynomial.aeval (fun v => (MvPolynomial.C (a v) : MvPolynomial (Fin n) F))
      have h1 : partialEval S a (pref α) = evC (pref α) := by
        rw [(pref α).as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hmon : MvPolynomial.monomial d ((pref α).coeff d) =
            MvPolynomial.C ((pref α).coeff d) *
              ∏ v : Fin n, (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ d v := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]; intro _; simp
        rw [hmon, map_mul, map_mul, partialEval_C, map_prod, map_prod]
        simp only [evC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        congr 1
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases hdv : d v = 0
        · simp [hdv]
        · have hv : v ∈ (pref α).vars := (MvPolynomial.mem_vars_iff_mem_support v).mpr
            ⟨d, hd, Finsupp.mem_support_iff.mpr hdv⟩
          simp [hpref α v hv]
      rw [h1]
      have hcomp : evC.toRingHom =
          (MvPolynomial.C : F →+* MvPolynomial (Fin n) F).comp (MvPolynomial.eval a) := by
        apply MvPolynomial.ringHom_ext <;> simp [evC]
      exact congrArg (fun h => h (pref α)) hcomp
    rw [hconst, MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have _ : Module.Finite F (Submodule.span F (Set.range suff)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range suff)
  exact le_trans (Submodule.finrank_mono hsub) (finrank_span_range_le_card suff)

/-- **`evalDim` Upper Bound via `gapCount` (`evalDim_le_of_gapCount`):**
For any `B : ReadKOABP F n L w` and `S : Finset (Fin n)` with `gapCount S B.readSeq ≤ k`,
`evalDim F S B.toMvPoly ≤ w ^ (2 * k)`. -/
theorem evalDim_le_of_gapCount {F : Type} [Field F] {n L w k : Nat}
    (B : ReadKOABP F n L w) (S : Finset (Fin n)) (hgap : gapCount S B.readSeq ≤ k) :
    evalDim F S B.toMvPoly ≤ w ^ (2 * k) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : B.toMvPoly = 0 := by simp [ReadKOABP.toMvPoly, ReadKOABP.evalHom, dotProduct]
    have he0 : evalDim F S (0 : MvPolynomial (Fin n) F) = 0 := by
      unfold evalDim evalSubspace
      have : (Set.range fun α : Fin n → F => partialEval S α (0 : MvPolynomial (Fin n) F)) = {0} := by
        ext x; simp
      rw [this, Submodule.span_zero_singleton]
      exact finrank_bot F _
    rw [h0, he0]; exact Nat.zero_le _
  · obtain ⟨pref, suff, hpref, hsuff, hsum⟩ := readKOABP_gap_bilinear_decomp B S
    have hle := evalDim_le_of_bilinear_decomp S B.toMvPoly pref suff hpref hsuff hsum
    rw [card_fin_arrow_prod] at hle
    exact le_trans hle (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hw) (by omega))

/-- **Boolean `evalMatrix` Rank Bound via `gapCount` (`evalMatrix_rank_le_of_gapCount`):**
Over every `[Field F]` (including `𝔽_2`), if `gapCount (roabpPrefixSet σ i) B.readSeq ≤ k`, then
`(evalMatrix σ (t := i) B.toMvPoly).rank ≤ w ^ (2 * k)`. -/
theorem evalMatrix_rank_le_of_gapCount {F : Type} [Field F] {n L w k : Nat}
    (B : ReadKOABP F n L w) (σ : VarOrder n) (i : Nat)
    (hgap : gapCount (roabpPrefixSet σ i) B.readSeq ≤ k) :
    (evalMatrix σ (t := i) B.toMvPoly).rank ≤ w ^ (2 * k) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : B.toMvPoly = 0 := by simp [ReadKOABP.toMvPoly, ReadKOABP.evalHom, dotProduct]
    have hm0 : evalMatrix σ (t := i) (0 : MvPolynomial (Fin n) F) = 0 := by
      ext u v; simp [evalMatrix]
    rw [h0, hm0, Matrix.rank_zero]
    exact Nat.zero_le _
  · obtain ⟨pref, suff, hpref, hsuff, hsum⟩ :=
      readKOABP_gap_bilinear_decomp B (roabpPrefixSet σ i)
    let t := gapCount (roabpPrefixSet σ i) B.readSeq
    let prefAssign (u : Fin (2 ^ i)) : Fin n → F := fun v =>
      if (σ.varToPos v).val < i then
        if (u.val / 2 ^ (σ.varToPos v).val) % 2 = 1 then 1 else 0
      else 0
    let suffAssign (v : Fin (2 ^ (n - i))) : Fin n → F := fun var =>
      if i ≤ (σ.varToPos var).val then
        if (v.val / 2 ^ ((σ.varToPos var).val - i)) % 2 = 1 then 1 else 0
      else 0
    let e : (Fin t → Fin w × Fin w) ≃ Fin (w ^ (2 * t)) :=
      Fintype.equivFinOfCardEq (card_fin_arrow_prod t w)
    let uVec (q : Fin (w ^ (2 * t))) (u : Fin (2 ^ i)) : F :=
      MvPolynomial.eval (prefAssign u) (pref (e.symm q))
    let vVec (q : Fin (w ^ (2 * t))) (v : Fin (2 ^ (n - i))) : F :=
      MvPolynomial.eval (suffAssign v) (suff (e.symm q))
    have hfr : HasFactorRank (evalMatrix σ (t := i) B.toMvPoly) (w ^ (2 * t)) := by
      refine ⟨uVec, vVec, ?_⟩
      ext u v
      simp only [evalMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, uVec, vVec]
      rw [hsum, map_sum, Equiv.sum_comp e.symm (fun α =>
        MvPolynomial.eval (prefAssign u) (pref α) * MvPolynomial.eval (suffAssign v) (suff α))]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul]
      have hP : MvPolynomial.eval (combineSplitAssign (F := F) σ u v) (pref α) =
          MvPolynomial.eval (prefAssign u) (pref α) := eval_eq_of_eq_on_vars fun var hvar => by
        have hlt : (σ.varToPos var).val < i := (Finset.mem_filter.mp (hpref α var hvar)).2
        simp [combineSplitAssign, prefAssign, hlt]
      have hQ : MvPolynomial.eval (combineSplitAssign (F := F) σ u v) (suff α) =
          MvPolynomial.eval (suffAssign v) (suff α) := eval_eq_of_eq_on_vars fun var hvar => by
        have hnot : ¬ (σ.varToPos var).val < i := fun hlt =>
          hsuff α var hvar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hge : i ≤ (σ.varToPos var).val := by omega
        simp [combineSplitAssign, suffAssign, hnot, hge]
      rw [hP, hQ]
    exact le_trans (Matrix.rank_le_of_hasFactorRank hfr)
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hw) (by omega))

/-- Restrict an exponent vector `d : Fin n →₀ Nat` to coordinates inside `S`. -/
noncomputable def restrictInside {n : Nat} (S : Finset (Fin n)) (d : Fin n →₀ Nat) :
    Fin n →₀ Nat := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun v => if v ∈ S then d v else 0

private theorem restrictInside_apply {n : Nat} (S : Finset (Fin n)) (d : Fin n →₀ Nat) (v : Fin n) :
    restrictInside S d v = if v ∈ S then d v else 0 := rfl

private theorem restrictOutside_apply {n : Nat} (S : Finset (Fin n)) (d : Fin n →₀ Nat) (v : Fin n) :
    restrictOutside S d v = if v ∈ S then 0 else d v := rfl

private theorem restrictInside_add_restrictOutside {n : Nat} (S : Finset (Fin n))
    (d : Fin n →₀ Nat) : restrictInside S d + restrictOutside S d = d := by
  ext v
  simp only [Finsupp.coe_add, Pi.add_apply, restrictInside_apply, restrictOutside_apply]
  split_ifs <;> omega

private theorem restrictInside_add {n : Nat} (S : Finset (Fin n)) (a b : Fin n →₀ Nat) :
    restrictInside S (a + b) = restrictInside S a + restrictInside S b := by
  ext v
  simp only [restrictInside_apply, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> rfl

private theorem restrictOutside_add {n : Nat} (S : Finset (Fin n)) (a b : Fin n →₀ Nat) :
    restrictOutside S (a + b) = restrictOutside S a + restrictOutside S b := by
  ext v
  simp only [restrictOutside_apply, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> rfl

/-- Extract the `F[Sᶜ]` coefficient polynomial of `S`-monomial `m` in `f : MvPolynomial (Fin n) F`. -/
noncomputable def extractCoeffOn {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F := by
  classical
  exact ∑ d ∈ f.support.filter (fun d => restrictInside S d = m),
    MvPolynomial.monomial (restrictOutside S d) (f.coeff d)

/-- Coefficient formula for `extractCoeffOn S m f`: if `m` is supported inside `S` and `d'` avoids
`S`, the `d'`-coefficient equals `f.coeff (m + d')`, and `0` otherwise. -/
theorem coeff_extractCoeffOn {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) (d' : Fin n →₀ Nat) :
    (extractCoeffOn S m f).coeff d' =
      if restrictInside S m = m ∧ restrictOutside S d' = d' then f.coeff (m + d') else 0 := by
  classical
  unfold extractCoeffOn
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hcond
  · rcases hcond with ⟨hm, hd'⟩
    have hm_out : restrictOutside S m = 0 := by
      ext v
      have hmv := congrArg (fun x : Fin n →₀ Nat => x v) hm
      simp only [restrictInside_apply, restrictOutside_apply, Finsupp.coe_zero, Pi.zero_apply] at hmv ⊢
      by_cases hv : v ∈ S <;> simp [hv] at hmv ⊢; exact hmv.symm
    have hd_in : restrictInside S d' = 0 := by
      ext v
      have hdv := congrArg (fun x : Fin n →₀ Nat => x v) hd'
      simp only [restrictInside_apply, restrictOutside_apply, Finsupp.coe_zero, Pi.zero_apply] at hdv ⊢
      by_cases hv : v ∈ S <;> simp [hv] at hdv ⊢; exact hdv.symm
    have hin : restrictInside S (m + d') = m := by rw [restrictInside_add, hm, hd_in, add_zero]
    have hout : restrictOutside S (m + d') = d' := by rw [restrictOutside_add, hm_out, hd', zero_add]
    by_cases hmem : m + d' ∈ f.support
    · rw [Finset.sum_eq_single (m + d')]
      · simp [hout]
      · intro d hd hne
        have hd_in' : restrictInside S d = m := (Finset.mem_filter.mp hd).2
        have hne_out : restrictOutside S d ≠ d' := fun h =>
          hne (by rw [← restrictInside_add_restrictOutside S d, hd_in', h])
        simp [hne_out]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hin⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      split_ifs with hEq
      · exfalso
        have : d = m + d' := by rw [← restrictInside_add_restrictOutside S d, hd_mem.2, hEq]
        exact hmem (this ▸ hd_mem.1)
      · rfl
  · apply Finset.sum_eq_zero
    intro d hd
    have hd_in : restrictInside S d = m := (Finset.mem_filter.mp hd).2
    split_ifs with hEq
    · exfalso
      apply hcond
      refine ⟨?_, ?_⟩
      · ext v; rw [← hd_in]; simp only [restrictInside_apply]; by_cases hv : v ∈ S <;> simp [hv]
      · ext v; rw [← hEq]; simp only [restrictOutside_apply]; by_cases hv : v ∈ S <;> simp [hv]
    · rfl

/-- `extractCoeffOn S m f` never involves variables in `S`. -/
theorem extractCoeffOn_vars_disjoint {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) (f : MvPolynomial (Fin n) F) :
    ∀ v ∈ (extractCoeffOn S m f).vars, v ∉ S := by
  intro v hv hvS
  obtain ⟨d', hd', hdv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
  rw [MvPolynomial.mem_support_iff, coeff_extractCoeffOn] at hd'
  split_ifs at hd' with hcond
  · have hdv0 : restrictOutside S d' v = 0 := by simp [restrictOutside_apply, hvS]
    rw [hcond.2] at hdv0
    exact (Finsupp.mem_support_iff.mp hdv) hdv0
  · exact hd' rfl

/-- `extractCoeffOn S m` preserves individual degree bounds. -/
theorem isIndivDegLe_extractCoeffOn {F : Type} [CommSemiring F] {n D : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) {f : MvPolynomial (Fin n) F}
    (hdeg : IsIndivDegLe f D) : IsIndivDegLe (extractCoeffOn S m f) D := by
  intro d' hd' v
  rw [MvPolynomial.mem_support_iff, coeff_extractCoeffOn] at hd'
  split_ifs at hd' with hcond
  · have hmem : m + d' ∈ f.support := MvPolynomial.mem_support_iff.mpr hd'
    have hle := hdeg (m + d') hmem v
    simp only [Finsupp.coe_add, Pi.add_apply] at hle
    omega
  · exact absurd rfl hd'

/-- `extractCoeffOn S m` is `F`-linear in `f`. -/
theorem extractCoeffOn_add {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) (f g : MvPolynomial (Fin n) F) :
    extractCoeffOn S m (f + g) = extractCoeffOn S m f + extractCoeffOn S m g := by
  ext d'
  change (MvPolynomial.lcoeff F d') (extractCoeffOn S m (f + g)) =
    (MvPolynomial.lcoeff F d') (extractCoeffOn S m f + extractCoeffOn S m g)
  rw [map_add]
  simp only [MvPolynomial.lcoeff_apply, coeff_extractCoeffOn]
  split_ifs
  · exact map_add (MvPolynomial.lcoeff F (m + d')) f g
  · simp

/-- `extractCoeffOn S m` commutes with scalar multiplication. -/
theorem extractCoeffOn_smul {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) (c : F) (f : MvPolynomial (Fin n) F) :
    extractCoeffOn S m (c • f) = c • extractCoeffOn S m f := by
  ext d'; simp only [MvPolynomial.coeff_smul, smul_eq_mul, coeff_extractCoeffOn]; split_ifs <;> simp

/-- `extractCoeffOn S m` on a separated product `p(x_S) * q(x_{Sᶜ})` equals `p.coeff m • q`. -/
theorem extractCoeffOn_mul_separated {F : Type} [CommSemiring F] {n : Nat}
    (S : Finset (Fin n)) (m : Fin n →₀ Nat) {p q : MvPolynomial (Fin n) F}
    (hp : ∀ v ∈ p.vars, v ∈ S) (hq : ∀ v ∈ q.vars, v ∉ S) :
    extractCoeffOn S m (p * q) = p.coeff m • q := by
  classical
  have hp_supp : ∀ a ∈ p.support, restrictInside S a = a ∧ restrictOutside S a = 0 := by
    intro a ha
    constructor <;> ext v <;> simp only [restrictInside_apply, restrictOutside_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    · by_cases hv : v ∈ S
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        by_contra h0
        exact hv (hp v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨a, ha, Finsupp.mem_support_iff.mpr (Ne.symm h0)⟩))
    · by_cases hv : v ∈ S
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        by_contra h0
        exact hv (hp v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨a, ha, Finsupp.mem_support_iff.mpr h0⟩))
  have hq_supp : ∀ b ∈ q.support, restrictOutside S b = b ∧ restrictInside S b = 0 := by
    intro b hb
    constructor <;> ext v <;> simp only [restrictInside_apply, restrictOutside_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    · by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        by_contra h0
        exact hq v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨b, hb, Finsupp.mem_support_iff.mpr (Ne.symm h0)⟩) hv
      · simp [hv]
    · by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        by_contra h0
        exact hq v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨b, hb, Finsupp.mem_support_iff.mpr h0⟩) hv
      · simp [hv]
  ext d'
  rw [coeff_extractCoeffOn, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs with hcond
  · rcases hcond with ⟨hm, hd'⟩
    have hd_in : restrictInside S d' = 0 := by
      ext v
      have hdv := congrArg (fun x : Fin n →₀ Nat => x v) hd'
      simp only [restrictInside_apply, restrictOutside_apply, Finsupp.coe_zero, Pi.zero_apply] at hdv ⊢
      by_cases hv : v ∈ S <;> simp [hv] at hdv ⊢; exact hdv.symm
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m, d')]
    · intro ab hab hne
      rcases ab with ⟨a, b⟩
      have hab_eq : a + b = m + d' := Finset.mem_antidiagonal.mp hab
      by_cases ha : a ∈ p.support
      · by_cases hb : b ∈ q.support
        · exfalso
          have ham : a = m := by
            have h1 := congrArg (restrictInside S) hab_eq
            rw [restrictInside_add, restrictInside_add, (hp_supp a ha).1, (hq_supp b hb).2,
              hm, hd_in, add_zero, add_zero] at h1
            exact h1
          have hbd' : b = d' := add_left_cancel (ham ▸ hab_eq)
          exact hne (Prod.ext ham hbd')
        · simp [MvPolynomial.notMem_support_iff.mp hb]
      · simp [MvPolynomial.notMem_support_iff.mp ha]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr (Eq.refl (m + d')))
  · by_cases hm : m ∈ p.support
    · by_cases hd' : d' ∈ q.support
      · exact absurd ⟨(hp_supp m hm).1, (hq_supp d' hd').1⟩ hcond
      · simp [MvPolynomial.notMem_support_iff.mp hd']
    · simp [MvPolynomial.notMem_support_iff.mp hm]

/-- **Coefficient Subspace (`coeffSubspace F S f`):**
The `F`-linear span of `{ extractCoeffOn S m f : m : Fin n →₀ Nat }` inside `F[x]`. Works
over every field `[Field F]` (including `𝔽_2`) without any field-size restriction. -/
noncomputable def coeffSubspace (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) :
    Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range fun m : Fin n →₀ Nat => extractCoeffOn S m f)

/-- Every `coeffSubspace F S f` is finite-dimensional over `F`. -/
instance coeffSubspace_finite (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) :
    Module.Finite F (coeffSubspace F S f) := by
  classical
  have hsub : coeffSubspace F S f ≤
      Submodule.span F (Set.image (fun m => extractCoeffOn S m f)
        ((f.support.image (restrictInside S) : Finset (Fin n →₀ Nat)) : Set (Fin n →₀ Nat))) := by
    rw [coeffSubspace, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hmem : m ∈ f.support.image (restrictInside S)
    · exact Submodule.subset_span (Set.mem_image_of_mem _ hmem)
    · have h0 : extractCoeffOn S m f = 0 := by
        unfold extractCoeffOn
        apply Finset.sum_eq_zero
        intro d hd
        exact absurd (Finset.mem_image.mpr ⟨d, (Finset.mem_filter.mp hd).1,
          (Finset.mem_filter.mp hd).2⟩) hmem
      rw [h0]; exact Submodule.zero_mem _
  have _ : Module.Finite F (Submodule.span F (Set.image (fun m => extractCoeffOn S m f)
      ((f.support.image (restrictInside S) : Finset (Fin n →₀ Nat)) : Set (Fin n →₀ Nat)))) :=
    FiniteDimensional.span_of_finite F ((Finset.finite_toSet _).image _)
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective _)

/-- **Coefficient-Matrix Dimension (`coeffDim F S f`):**
Exact `F`-dimension of `coeffSubspace F S f` (rank of the partial-derivative / coefficient matrix
for partition `(S, Sᶜ)` over every `[Field F]`). -/
noncomputable def coeffDim (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) : Nat :=
  Module.finrank F (coeffSubspace F S f)

/-- `evalDim F S f ≤ coeffDim F S f` over every field `F`. -/
theorem evalDim_le_coeffDim (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) :
    evalDim F S f ≤ coeffDim F S f := by
  classical
  have hsub : evalSubspace F S f ≤ coeffSubspace F S f := by
    rw [evalSubspace, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    have hdecomp : f = ∑ m ∈ f.support.image (restrictInside S),
        MvPolynomial.monomial m (1 : F) * extractCoeffOn S m f := by
      ext d
      rw [MvPolynomial.coeff_sum]
      by_cases hd : d ∈ f.support
      · rw [Finset.sum_eq_single (restrictInside S d)]
        · rw [MvPolynomial.coeff_monomial_mul']
          have hle : restrictInside S d ≤ d := fun v => by
            simp only [restrictInside_apply]; split_ifs <;> omega
          simp only [hle, ↓reduceIte, one_mul, coeff_extractCoeffOn]
          have hsub_eq : d - restrictInside S d = restrictOutside S d := by
            ext v
            simp only [Finsupp.tsub_apply, restrictInside_apply, restrictOutside_apply]
            split_ifs <;> omega
          rw [hsub_eq]
          have h1 : restrictInside S (restrictInside S d) = restrictInside S d := by
            ext v; simp only [restrictInside_apply]; split_ifs <;> simp
          have h2 : restrictOutside S (restrictOutside S d) = restrictOutside S d := by
            ext v; simp only [restrictOutside_apply]; split_ifs <;> simp
          simp only [h1, h2, and_self, ↓reduceIte, restrictInside_add_restrictOutside]
        · intro m _ hne
          rw [MvPolynomial.coeff_monomial_mul']
          split_ifs with hle
          · rw [one_mul, coeff_extractCoeffOn]
            split_ifs with hcond
            · exfalso
              have hd_in : restrictInside S (d - m) = 0 := by
                ext v
                have hdv := congrArg (fun x : Fin n →₀ Nat => x v) hcond.2
                simp only [restrictInside_apply, restrictOutside_apply, Finsupp.coe_zero,
                  Pi.zero_apply] at hdv ⊢
                by_cases hvS : v ∈ S <;> simp [hvS] at hdv ⊢; exact hdv.symm
              have hadd : m + (d - m) = d := add_tsub_cancel_of_le hle
              have hin := congrArg (restrictInside S) hadd
              rw [restrictInside_add, hcond.1, hd_in, add_zero] at hin
              exact hne hin
            · rfl
          · rfl
        · intro hnot; exact absurd (Finset.mem_image_of_mem (restrictInside S) hd) hnot
      · rw [MvPolynomial.notMem_support_iff.mp hd]
        symm
        apply Finset.sum_eq_zero
        intro m _
        rw [MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul, coeff_extractCoeffOn]
          split_ifs with hcond
          · rw [add_tsub_cancel_of_le hle]; exact MvPolynomial.notMem_support_iff.mp hd
          · rfl
        · rfl
    have hpe : partialEval S α f = ∑ m ∈ f.support.image (restrictInside S),
        partialEval S α (MvPolynomial.monomial m (1 : F) * extractCoeffOn S m f) := by
      rw [← map_sum, ← hdecomp]
    rw [hpe]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [map_mul, partialEval_eq_self_of_disjoint α (extractCoeffOn_vars_disjoint S m f)]
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm
    rw [partialEval_monomial]
    have hro : restrictOutside S (restrictInside S d) = 0 := by
      ext v; simp only [restrictOutside_apply, restrictInside_apply, Finsupp.coe_zero,
        Pi.zero_apply]; split_ifs <;> rfl
    rw [hro, MvPolynomial.monomial_zero', map_one, smul_mul_assoc,
      one_mul (extractCoeffOn S (restrictInside S d) f)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨restrictInside S d, rfl⟩))
  exact Submodule.finrank_mono hsub

/-- **`coeffDim` Upper Bound via `gapCount` (`coeffDim_le_of_gapCount`):**
Over every `[Field F]` (including `𝔽_2`), if `gapCount S B.readSeq ≤ k`, then
`coeffDim F S B.toMvPoly ≤ w ^ (2 * k)`. -/
theorem coeffDim_le_of_gapCount {F : Type} [Field F] {n L w k : Nat}
    (B : ReadKOABP F n L w) (S : Finset (Fin n)) (hgap : gapCount S B.readSeq ≤ k) :
    coeffDim F S B.toMvPoly ≤ w ^ (2 * k) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : B.toMvPoly = 0 := by simp [ReadKOABP.toMvPoly, ReadKOABP.evalHom, dotProduct]
    have hc0 : coeffDim F S (0 : MvPolynomial (Fin n) F) = 0 := by
      unfold coeffDim coeffSubspace
      have : (Set.range fun m : Fin n →₀ Nat => extractCoeffOn S m (0 : MvPolynomial (Fin n) F)) =
          {0} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨m, rfl⟩; ext d'; simp [coeff_extractCoeffOn]
        · rintro rfl; exact ⟨0, by ext d'; simp [coeff_extractCoeffOn]⟩
      rw [this, Submodule.span_zero_singleton]
      exact finrank_bot F _
    rw [h0, hc0]; exact Nat.zero_le _
  · obtain ⟨pref, suff, hpref, hsuff, hsum⟩ := readKOABP_gap_bilinear_decomp B S
    have hsub : coeffSubspace F S B.toMvPoly ≤ Submodule.span F (Set.range suff) := by
      rw [coeffSubspace, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [hsum]
      have hlin : ∀ (s : Finset (Fin (gapCount S B.readSeq) → Fin w × Fin w)),
          extractCoeffOn S m (∑ α ∈ s, pref α * suff α) =
            ∑ α ∈ s, (pref α).coeff m • suff α := by
        intro s
        induction s using Finset.induction_on with
        | empty => ext d'; simp [coeff_extractCoeffOn]
        | @insert a t ha ih =>
            rw [Finset.sum_insert ha, extractCoeffOn_add, ih, Finset.sum_insert ha,
              extractCoeffOn_mul_separated S m (hpref a) (hsuff a)]
      rw [hlin]
      exact Submodule.sum_mem _ fun α _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    have _ : Module.Finite F (Submodule.span F (Set.range suff)) :=
      FiniteDimensional.span_of_finite F (Set.finite_range suff)
    have hle := le_trans (Submodule.finrank_mono hsub) (finrank_span_range_le_card suff)
    rw [card_fin_arrow_prod] at hle
    exact le_trans hle (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hw) (by omega))

private theorem coeffSubspace_step {F : Type} [Field F] {n : Nat}
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) (f : MvPolynomial (Fin n) F)
    (g : MvPolynomial (Fin n) F) (hg : g ∈ coeffSubspace F S f) (e : Nat) :
    extractCoeffOn {v} (Finsupp.single v e) g ∈ coeffSubspace F (insert v S) f := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : restrictInside S m = m
    · have heq : extractCoeffOn {v} (Finsupp.single v e) (extractCoeffOn S m f) =
          extractCoeffOn (insert v S) (m + Finsupp.single v e) f := by
        ext d'
        rw [coeff_extractCoeffOn, coeff_extractCoeffOn]
        have hsing : restrictInside ({v} : Finset (Fin n)) (Finsupp.single v e) =
            Finsupp.single v e := by
          ext u; simp only [restrictInside_apply, Finset.mem_singleton, Finsupp.single_apply]
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, Ne.symm huv]
        have hmv0 : m v = 0 := by
          have := congrArg (fun x : Fin n →₀ Nat => x v) hm
          simpa [restrictInside_apply, hv] using this.symm
        have hmin : restrictInside (insert v S) (m + Finsupp.single v e) =
            m + Finsupp.single v e := by
          ext u
          have hmu := congrArg (fun x : Fin n →₀ Nat => x u) hm
          simp only [restrictInside_apply, Finset.mem_insert, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_apply] at hmu ⊢
          by_cases huv : u = v
          · subst huv; simp [hmv0]
          · by_cases huS : u ∈ S
            · simp [huv, huS, Ne.symm huv]
            · simp [huv, huS, Ne.symm huv] at hmu ⊢; omega
        by_cases hd'v : restrictOutside ({v} : Finset (Fin n)) d' = d'
        · simp only [hsing, hd'v, and_self, ↓reduceIte, coeff_extractCoeffOn, hmin, true_and]
          have hdv0 : d' v = 0 := by
            have := congrArg (fun x : Fin n →₀ Nat => x v) hd'v
            simpa [restrictOutside_apply] using this.symm
          have hout_iff : restrictOutside S (Finsupp.single v e + d') = Finsupp.single v e + d' ↔
              restrictOutside (insert v S) d' = d' := by
            constructor <;> intro h <;> ext u <;>
              have hu := congrArg (fun x : Fin n →₀ Nat => x u) h <;>
              simp only [restrictOutside_apply, Finset.mem_insert, Finsupp.coe_add, Pi.add_apply,
                Finsupp.single_apply] at hu ⊢
            · by_cases huv : u = v
              · subst huv; simp [hdv0]
              · by_cases huS : u ∈ S
                · simp [huv, huS, Ne.symm huv] at hu ⊢; omega
                · simp [huv, huS]
            · by_cases huv : u = v
              · subst huv; simp [hv]
              · by_cases huS : u ∈ S
                · simp [huv, huS, Ne.symm huv] at hu ⊢; omega
                · simp [huS, Ne.symm huv]
          by_cases hout : restrictOutside (insert v S) d' = d'
          · simp only [hm, hout_iff.mpr hout, hout, and_self, ↓reduceIte, add_assoc]
          · simp only [hm, hout_iff.not.mpr hout, hout, and_false, ↓reduceIte]
        · simp only [hsing, hd'v, and_false, ↓reduceIte, coeff_extractCoeffOn, hmin, true_and]
          have hnot_ins : restrictOutside (insert v S) d' ≠ d' := fun h => by
            apply hd'v; ext u
            have hu := congrArg (fun x : Fin n →₀ Nat => x u) h
            simp only [restrictOutside_apply, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            by_cases huv : u = v
            · subst huv; simp only [true_or, ↓reduceIte] at hu ⊢; exact hu
            · simp [huv]
          simp only [hnot_ins, ↓reduceIte]
      rw [heq]
      exact Submodule.subset_span ⟨m + Finsupp.single v e, rfl⟩
    · have h0 : extractCoeffOn S m f = 0 := by ext d'; simp [coeff_extractCoeffOn, hm]
      rw [h0]
      have h0' : extractCoeffOn {v} (Finsupp.single v e) (0 : MvPolynomial (Fin n) F) = 0 := by
        ext d'; simp [coeff_extractCoeffOn]
      rw [h0']; exact Submodule.zero_mem _
  · have h0 : extractCoeffOn {v} (Finsupp.single v e) (0 : MvPolynomial (Fin n) F) = 0 := by
      ext d'; simp [coeff_extractCoeffOn]
    rw [h0]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [extractCoeffOn_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [extractCoeffOn_smul]; exact Submodule.smul_mem _ c hx

private theorem expand_single_var {F : Type} [CommSemiring F] {n D : Nat}
    (v : Fin n) {g : MvPolynomial (Fin n) F} (hdeg : IsIndivDegLe g D) :
    g = ∑ e ∈ Finset.range (D + 1),
      (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ e * extractCoeffOn {v} (Finsupp.single v e) g := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ e : Nat,
      ((MvPolynomial.X v : MvPolynomial (Fin n) F) ^ e *
        extractCoeffOn {v} (Finsupp.single v e) g).coeff d =
      if e = d v then g.coeff d else 0 := by
    intro e
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    by_cases hle : Finsupp.single v e ≤ d
    · simp only [hle, ↓reduceIte, one_mul, coeff_extractCoeffOn]
      have h1 : restrictInside ({v} : Finset (Fin n)) (Finsupp.single v e) = Finsupp.single v e := by
        ext u; simp only [restrictInside_apply, Finset.mem_singleton, Finsupp.single_apply]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Ne.symm huv]
      by_cases he : e = d v
      · subst he
        have h2 : restrictOutside ({v} : Finset (Fin n)) (d - Finsupp.single v (d v)) =
            d - Finsupp.single v (d v) := by
          ext u; simp only [restrictOutside_apply, Finset.mem_singleton, Finsupp.tsub_apply,
            Finsupp.single_apply]
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv]
        simp only [h1, h2, and_self, ↓reduceIte, add_tsub_cancel_of_le hle]
      · have hnot2 : restrictOutside ({v} : Finset (Fin n)) (d - Finsupp.single v e) ≠
            d - Finsupp.single v e := fun h => by
          have hdv := congrArg (fun x : Fin n →₀ Nat => x v) h
          simp only [restrictOutside_apply, Finset.mem_singleton, ↓reduceIte, Finsupp.tsub_apply,
            Finsupp.single_eq_same] at hdv
          have hle_v : e ≤ d v := by simpa using hle v
          omega
        simp [h1, hnot2, he]
    · simp only [hle, ↓reduceIte]
      have hne : e ≠ d v := fun he => by
        apply hle; intro u
        by_cases huv : u = v
        · subst huv; simp [he]
        · rw [Finsupp.single_eq_of_ne huv]; exact Nat.zero_le _
      simp [hne]
  simp_rw [hterm]
  by_cases hd : d ∈ g.support
  · have hdv : d v ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg d hd v))
    rw [Finset.sum_eq_single (d v)]
    · simp
    · intro e _ hne; simp [hne]
    · intro hnot; exact absurd hdv hnot
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    symm
    apply Finset.sum_eq_zero
    intro e _
    split_ifs <;> rfl

private theorem exists_fin_spanning_of_finrank_le {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (U : Submodule F V) [Module.Finite F U] {W : Nat} (hW : Module.finrank F U ≤ W) :
    ∃ b : Fin W → V, (∀ r, b r ∈ U) ∧ ∀ u ∈ U, ∃ c : Fin W → F, u = ∑ r, c r • b r := by
  classical
  let bas := Module.finBasis F U
  let d := Module.finrank F U
  let b : Fin W → V := fun r => if hr : r.val < d then (bas ⟨r.val, hr⟩).val else 0
  refine ⟨b, fun r => ?_, ?_⟩
  · dsimp only [b]; split_ifs with hr
    · exact (bas ⟨r.val, hr⟩).property
    · exact Submodule.zero_mem U
  intro u hu
  let c : Fin W → F := fun r => if hr : r.val < d then bas.repr ⟨u, hu⟩ ⟨r.val, hr⟩ else 0
  refine ⟨c, ?_⟩
  have hval := congrArg Subtype.val (bas.sum_repr ⟨u, hu⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
  rw [← hval]
  symm
  have hsplit : (∑ r : Fin W, c r • b r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin W => r.val < d), c r • b r := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin W => r.val < d) Finset.univ)]
    intro r _ hnot
    have hge : ¬ (r.val < d) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [c, b, hge]
  rw [hsplit]
  refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b' _ hab; exact Fin.ext (congrArg (Fin.val : Fin d → Nat) hab)
  · intro j _
    exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hW⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
  · intro r hr
    have hlt : r.val < d := (Finset.mem_filter.mp hr).2
    simp [c, b, hlt]

private theorem evalMatPoly_ofFn {R S : Type} [CommRing R] [CommRing S] {w D : Nat}
    (ι : R →+* S) (s : S) (A : Fin (D + 1) → Matrix (Fin w) (Fin w) R) :
    evalMatPoly ι s (List.ofFn A) = ∑ e : Fin (D + 1), s ^ e.val • (A e).map ι := by
  induction D with
  | zero =>
      simp
  | succ D ih =>
      rw [List.ofFn_succ, evalMatPoly, ih (fun e => A e.succ)]
      rw [Fin.sum_univ_succ (f := fun e : Fin (D + 2) => s ^ e.val • (A e).map ι)]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [smul_smul, pow_succ']

/-- **Nisan's Coefficient-Space ROABP Compilation (`afssv16_theorem_2_4_coeff_compile`):**
Over every `[Field F]` (including `𝔽_2` and rational-function fields `FractionRing`), if
`f : MvPolynomial (Fin n) F` has individual degree `≤ D` and `coeffDim F (roabpPrefixSet σ i) f ≤ W`
for all `0 ≤ i ≤ n`, then there exists an `ROABP F n W` with variable order `σ`, computing `f`,
and having layer length `≤ D + 1` (individual layer degree `≤ D`). -/
theorem afssv16_theorem_2_4_coeff_compile {F : Type} [Field F] {n D W : Nat}
    (σ : VarOrder n) (f : MvPolynomial (Fin n) F)
    (hdeg : IsIndivDegLe f D)
    (hdim : ∀ i : Nat, i ≤ n → coeffDim F (roabpPrefixSet σ i) f ≤ W) :
    ∃ B : ROABP F n W, B.order = σ ∧ B.toMvPoly = f ∧ B.maxLayerLen ≤ D + 1 := by
  classical
  have hspan_i : ∀ i : Fin (n + 1),
      ∃ b : Fin W → MvPolynomial (Fin n) F,
        (∀ r, b r ∈ coeffSubspace F (roabpPrefixSet σ i.val) f) ∧
        (∀ u ∈ coeffSubspace F (roabpPrefixSet σ i.val) f,
          ∃ c : Fin W → F, u = ∑ r, c r • b r) := fun i =>
    exists_fin_spanning_of_finrank_le (coeffSubspace F (roabpPrefixSet σ i.val) f)
      (hdim i.val (Nat.le_of_lt_succ i.isLt))
  choose b hb_mem hb_span using hspan_i
  have hsub_deg : ∀ (S : Finset (Fin n)) (g : MvPolynomial (Fin n) F),
      g ∈ coeffSubspace F S f → IsIndivDegLe g D := by
    intro S g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩; exact isIndivDegLe_extractCoeffOn S m hdeg
    · intro m hm; simp at hm
    · intro x y _ _ hx hy m hm v
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact hx m h1 v
      · exact hy m h2 v
    · intro c x _ hx m hm v
      exact hx m (MvPolynomial.support_smul hm) v
  have hstep_exist : ∀ (k : Fin n) (e : Fin (D + 1)) (r : Fin W),
      ∃ c : Fin W → F,
        extractCoeffOn {σ.posToVar k} (Finsupp.single (σ.posToVar k) e.val) (b ⟨k.val, by omega⟩ r) =
          ∑ s : Fin W, c s • b ⟨k.val + 1, by omega⟩ s := by
    intro k e r
    have hnot : σ.posToVar k ∉ roabpPrefixSet σ k.val := by simp [roabpPrefixSet, σ.left_inv]
    have hins : insert (σ.posToVar k) (roabpPrefixSet σ k.val) = roabpPrefixSet σ (k.val + 1) := by
      ext u
      simp only [Finset.mem_insert, roabpPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hlt); simp [σ.left_inv]; omega
      · intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
        · exact Or.inr h1
        · left; have : σ.varToPos u = k := Fin.ext h2; rw [← this, σ.right_inv]
    have hmem' := coeffSubspace_step (roabpPrefixSet σ k.val) (σ.posToVar k) hnot f
      (b ⟨k.val, by omega⟩ r) (hb_mem ⟨k.val, by omega⟩ r) e.val
    rw [hins] at hmem'
    exact hb_span ⟨k.val + 1, by omega⟩ _ hmem'
  choose A hA using hstep_exist
  have hf0 : f ∈ coeffSubspace F (roabpPrefixSet σ 0) f := by
    have hempty : roabpPrefixSet σ 0 = ∅ := by ext v; simp [roabpPrefixSet]
    have heq : extractCoeffOn (roabpPrefixSet σ 0) 0 f = f := by
      ext d; rw [coeff_extractCoeffOn]
      have h1 : restrictInside (roabpPrefixSet σ 0) 0 = 0 := by ext v; simp [restrictInside_apply]
      have h2 : restrictOutside (roabpPrefixSet σ 0) d = d := by
        ext v; simp [restrictOutside_apply, hempty]
      simp [h1, h2]
    exact Submodule.subset_span (Set.mem_range.mpr ⟨(0 : Fin n →₀ Nat), heq⟩)
  obtain ⟨init, hinit⟩ := hb_span ⟨0, Nat.zero_lt_succ n⟩ f hf0
  have hbn_const : ∀ s : Fin W, b ⟨n, Nat.lt_succ_self n⟩ s =
      MvPolynomial.C ((b ⟨n, Nat.lt_succ_self n⟩ s).coeff 0) := by
    intro s
    have hvars : ∀ v ∈ (b ⟨n, Nat.lt_succ_self n⟩ s).vars, v ∉ roabpPrefixSet σ n := by
      have hsub_disj : ∀ g ∈ coeffSubspace F (roabpPrefixSet σ n) f,
          ∀ v ∈ g.vars, v ∉ roabpPrefixSet σ n := by
        intro g hg
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨m, rfl⟩; exact extractCoeffOn_vars_disjoint _ m f
        · intro v hv; simp at hv
        · intro x y _ _ hx hy v hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset x y hv) with h1 | h2
          · exact hx v h1
          · exact hy v h2
        · intro c x _ hx v hv; exact hx v (vars_smul_subset_aux c x hv)
      exact hsub_disj _ (hb_mem ⟨n, Nat.lt_succ_self n⟩ s)
    ext d
    rw [MvPolynomial.coeff_C]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · simp only [Ne.symm hd0, ↓reduceIte]
      by_contra hnz
      have hex : ∃ v : Fin n, d v ≠ 0 := by
        by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
      obtain ⟨v, hv⟩ := hex
      have hv_var : v ∈ (b ⟨n, Nat.lt_succ_self n⟩ s).vars :=
        (MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨d, MvPolynomial.mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr hv⟩
      exact hvars v hv_var (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (σ.varToPos v).isLt⟩)
  let layers : Fin n → MatPoly F W := fun k =>
    List.ofFn fun e : Fin (D + 1) => Matrix.of fun r s => A k e r s
  let final : Fin W → F := fun s => (b ⟨n, Nat.lt_succ_self n⟩ s).coeff 0
  let B : ROABP F n W := { order := σ, init := init, layers := layers, final := final }
  have hback : ∀ (d k : Nat), n - k = d → ∀ (hk : k ≤ n),
      (B.evalLayerList MvPolynomial.C MvPolynomial.X ((List.finRange n).drop k)) *ᵥ
        (fun s => MvPolynomial.C (final s)) = b ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro d
    induction d with
    | zero =>
        intro k hd hk
        have hkn : k = n := by omega
        have hfin : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
        rw [hfin, hkn]
        have hnil : (List.finRange n).drop n = [] := by rw [List.drop_eq_nil_iff]; simp
        rw [hnil]
        simp only [ROABP.evalLayerList, List.map_nil, prodMatList, Matrix.one_mulVec]
        funext s; exact (hbn_const s).symm
    | succ d ih =>
        intro k hd hk
        have hklt : k < n := by omega
        rw [finRange_drop_cons hklt]
        change (evalMatPoly MvPolynomial.C (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩))
            (layers ⟨k, hklt⟩) *
          B.evalLayerList MvPolynomial.C MvPolynomial.X ((List.finRange n).drop (k + 1))) *ᵥ
            (fun s => MvPolynomial.C (final s)) = _
        rw [← Matrix.mulVec_mulVec, ih (k + 1) (by omega) (by omega)]
        funext r
        dsimp only [layers]
        rw [evalMatPoly_ofFn]
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
        calc ∑ s : Fin W, (∑ e : Fin (D + 1),
              (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩) : MvPolynomial (Fin n) F) ^ e.val *
                MvPolynomial.C (A ⟨k, hklt⟩ e r s)) * b ⟨k + 1, by omega⟩ s
            = ∑ e : Fin (D + 1), (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩)) ^ e.val *
                (∑ s : Fin W, A ⟨k, hklt⟩ e r s • b ⟨k + 1, by omega⟩ s) := by
              have h1 : ∀ s : Fin W,
                  (∑ e : Fin (D + 1),
                    (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩) : MvPolynomial (Fin n) F) ^ e.val *
                      MvPolynomial.C (A ⟨k, hklt⟩ e r s)) * b ⟨k + 1, by omega⟩ s =
                  ∑ e : Fin (D + 1),
                    (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩) : MvPolynomial (Fin n) F) ^ e.val *
                      (A ⟨k, hklt⟩ e r s • b ⟨k + 1, by omega⟩ s) := fun s => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [mul_assoc, MvPolynomial.C_mul']
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
          _ = ∑ e : Fin (D + 1), (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩)) ^ e.val *
                extractCoeffOn {σ.posToVar ⟨k, hklt⟩}
                  (Finsupp.single (σ.posToVar ⟨k, hklt⟩) e.val) (b ⟨k, by omega⟩ r) := by
              refine Finset.sum_congr rfl fun e _ => by rw [← hA ⟨k, hklt⟩ e r]
          _ = ∑ e ∈ Finset.range (D + 1), (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩)) ^ e *
                extractCoeffOn {σ.posToVar ⟨k, hklt⟩}
                  (Finsupp.single (σ.posToVar ⟨k, hklt⟩) e) (b ⟨k, by omega⟩ r) := by
              exact Fin.sum_univ_eq_sum_range (fun e => (MvPolynomial.X (σ.posToVar ⟨k, hklt⟩)) ^ e *
                extractCoeffOn {σ.posToVar ⟨k, hklt⟩}
                  (Finsupp.single (σ.posToVar ⟨k, hklt⟩) e) (b ⟨k, by omega⟩ r)) (D + 1)
          _ = b ⟨k, by omega⟩ r :=
              (expand_single_var (σ.posToVar ⟨k, hklt⟩)
                (hsub_deg _ _ (hb_mem ⟨k, by omega⟩ r))).symm
  refine ⟨B, rfl, ?_, ?_⟩
  · unfold ROABP.toMvPoly ROABP.evalHom
    have h0 := hback n 0 (by omega) (Nat.zero_le n)
    simp only [List.drop_zero] at h0
    change vecMul (fun i => MvPolynomial.C (init i))
        (B.evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange n)) ⬝ᵥ
          (fun j => MvPolynomial.C (final j)) = f
    rw [← Matrix.dotProduct_mulVec, h0]
    simp only [dotProduct, MvPolynomial.C_mul']
    exact hinit.symm
  · unfold ROABP.maxLayerLen
    have hfold : ∀ (ks : List (Fin n)) (g : Fin n → Nat) (M : Nat),
        (∀ k ∈ ks, g k ≤ M) → (ks.map g).foldr max 0 ≤ M := by
      intro ks g M hM
      induction ks with
      | nil => simp
      | cons k ks ih =>
          simp only [List.map_cons, List.foldr_cons]
          exact max_le (hM k List.mem_cons_self) (ih fun u hu => hM u (List.mem_cons_of_mem k hu))
    exact hfold (List.finRange n) _ _ fun k _ => by simp [B, layers]

/-- **AFSSV '16 Lemma 2.10 (`afssv16_lemma_2_10`):**
Over every `[Field F]` (including `𝔽_2` and `FractionRing`), if `B : ReadKOABP F n L w` has
`gapCount (roabpPrefixSet σ i) B.readSeq ≤ k` for every `i ≤ n` and individual degree `≤ D`, then
`B.toMvPoly` is computed by an explicit `ROABP F n (w ^ (2 * k))` in variable order `σ` with
layer length `≤ D + 1`. -/
theorem afssv16_lemma_2_10 {F : Type} [Field F] {n L w k D : Nat}
    (B : ReadKOABP F n L w) (σ : VarOrder n)
    (hgap : ∀ i : Nat, i ≤ n → gapCount (roabpPrefixSet σ i) B.readSeq ≤ k)
    (hdeg : IsIndivDegLe B.toMvPoly D) :
    ∃ B' : ROABP F n (w ^ (2 * k)), B'.order = σ ∧ B'.toMvPoly = B.toMvPoly ∧
      B'.maxLayerLen ≤ D + 1 :=
  afssv16_theorem_2_4_coeff_compile σ B.toMvPoly hdeg
    (fun i hi => coeffDim_le_of_gapCount B (roabpPrefixSet σ i) (hgap i hi))

/-- **AFSSV '16 Lemma 2.6 (`afssv16_lemma_2_6`):**
Over every `[Field F]` (including `𝔽_2`), every width-`w` `k`-pass oblivious ABP in order `σ` with
layer lengths `≤ d + 1` satisfies `evalDim ≤ w ^ (2 * k)`, `(evalMatrix σ (t := i)).rank ≤ w ^ (2 * k)`,
and compiles to an explicit `ROABP F n (w ^ (2 * k))` in order `σ` with layer length `≤ k * d + 1`. -/
theorem afssv16_lemma_2_6 {F : Type} [Field F] {n L w k d : Nat}
    (B : ReadKOABP F n L w) (σ : VarOrder n)
    (hkpass : IsKPass B.readSeq k σ)
    (hdeg : ∀ ℓ : Fin L, (B.layers ℓ).length ≤ d + 1) :
    (∀ i : Nat, i ≤ n → evalDim F (roabpPrefixSet σ i) B.toMvPoly ≤ w ^ (2 * k)) ∧
    (∀ i : Nat, i ≤ n → (evalMatrix σ (t := i) B.toMvPoly).rank ≤ w ^ (2 * k)) ∧
    ∃ B' : ROABP F n (w ^ (2 * k)), B'.order = σ ∧ B'.toMvPoly = B.toMvPoly ∧
      B'.maxLayerLen ≤ k * d + 1 := by
  have hread : IsReadK B.readSeq k := (isExactReadK_of_isKPass hkpass).isReadK
  have hgap : ∀ i : Nat, i ≤ n → gapCount (roabpPrefixSet σ i) B.readSeq ≤ k :=
    fun i _ => gapCount_kPass_prefix_le hkpass i
  refine ⟨fun i hi => evalDim_le_of_gapCount B (roabpPrefixSet σ i) (hgap i hi),
    fun i hi => evalMatrix_rank_le_of_gapCount B σ i (hgap i hi),
    afssv16_lemma_2_10 B σ hgap (B.isIndivDegLe_toMvPoly hread hdeg)⟩

end GapCollapseAndCompilation

/-! ## Section 3: Evaluation-Dimension Lower Bound for Linear-Form Products (Lemma 2.5) -/

section Lemma25

private def boolWeight {t : Nat} (b : Fin t → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin t => b i = true).card

private theorem linearIndependent_prod_X_add_bool_mul {F : Type} [Field F] {n t : Nat}
    (v : Fin t → Fin n) (hv_inj : Function.Injective v)
    (g : (Fin t → Bool) → MvPolynomial (Fin n) F)
    (hg_avoid : ∀ b, ∀ w ∈ (g b).vars, w ∉ Finset.univ.image v)
    (hg_ne : ∀ b, g b ≠ 0) :
    LinearIndependent F (fun b : Fin t → Bool =>
      (∏ i : Fin t, (MvPolynomial.X (v i) + if b i then (1 : MvPolynomial (Fin n) F) else 0)) *
        g b) := by
  classical
  let Vset : Finset (Fin n) := Finset.univ.image v
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hne_all
  push Not at hne_all
  let s_nz := s.filter fun b => c b ≠ 0
  have hsnz_ne : s_nz.Nonempty := by
    obtain ⟨b, hb, hcb⟩ := hne_all; exact ⟨b, Finset.mem_filter.mpr ⟨hb, hcb⟩⟩
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := Finset.exists_max_image s_nz boolWeight hsnz_ne
  have hb₀_s : b₀ ∈ s := (Finset.mem_filter.mp hb₀_mem).1
  have hcb₀ : c b₀ ≠ 0 := (Finset.mem_filter.mp hb₀_mem).2
  let m₀ : Fin n →₀ Nat :=
    Finsupp.equivFunOnFinite.symm fun w =>
      if h : ∃ i : Fin t, v i = w then if b₀ (Classical.choose h) = false then 1 else 0 else 0
  have hm₀_v : ∀ i : Fin t, m₀ (v i) = if b₀ i = false then 1 else 0 := fun i => by
    change (if h : ∃ j : Fin t, v j = v i then
      if b₀ (Classical.choose h) = false then 1 else 0 else 0) = _
    have hex : ∃ j : Fin t, v j = v i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hv_inj (Classical.choose_spec hex)]
  have hprod_vars : ∀ b : Fin t → Bool,
      ∀ w ∈ (∏ i : Fin t, (MvPolynomial.X (v i) +
        if b i then (1 : MvPolynomial (Fin n) F) else 0)).vars, w ∈ Vset := by
    intro b w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion _ _ hw)
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hwi) with h1 | h2
    · rw [Finset.mem_singleton.mp (vars_X_subset (v i) h1)]
      exact Finset.mem_image_of_mem v (Finset.mem_univ i)
    · split_ifs at h2 <;> simp at h2
  have hprod_coeff : ∀ b : Fin t → Bool,
      (∏ i : Fin t, (MvPolynomial.X (v i) +
        if b i then (1 : MvPolynomial (Fin n) F) else 0)).coeff m₀ =
      if ∀ i : Fin t, b₀ i = true → b i = true then 1 else 0 := by
    intro b
    have hexp : (∏ i : Fin t, (MvPolynomial.X (v i) +
        if b i then (1 : MvPolynomial (Fin n) F) else 0)) =
        ∑ T ∈ (Finset.univ : Finset (Fin t)).powerset,
          (∏ i ∈ T, (if b i then (1 : MvPolynomial (Fin n) F) else 0)) *
            (∏ i ∈ Finset.univ \ T, MvPolynomial.X (v i)) := by
      simpa [add_comm] using Finset.prod_add
        (fun i : Fin t => (if b i then (1 : MvPolynomial (Fin n) F) else 0))
        (fun i : Fin t => (MvPolynomial.X (v i) : MvPolynomial (Fin n) F)) Finset.univ
    rw [hexp, MvPolynomial.coeff_sum]
    let T₀ : Finset (Fin t) := Finset.univ.filter fun i : Fin t => b₀ i = true
    have hmon_eq : ∀ T : Finset (Fin t),
        (∏ i ∈ Finset.univ \ T, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F)) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun w =>
            if h : ∃ i : Fin t, v i = w then
              if Classical.choose h ∈ Finset.univ \ T then 1 else 0
            else 0) (1 : F) := by
      intro T
      let dT : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm fun w =>
        if h : ∃ i : Fin t, v i = w then if Classical.choose h ∈ Finset.univ \ T then 1 else 0 else 0
      have hprod_img : (∏ i ∈ Finset.univ \ T, (MvPolynomial.X (v i) : MvPolynomial (Fin n) F)) =
          ∏ w ∈ (Finset.univ \ T).image v, MvPolynomial.X w :=
        (Finset.prod_image fun a _ b _ hab => hv_inj hab).symm
      rw [hprod_img, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => by simp),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun w : Fin n => w ∈ (Finset.univ \ T).image v)]
      have hf1 : Finset.univ.filter (fun w : Fin n => w ∈ (Finset.univ \ T).image v) =
          (Finset.univ \ T).image v := by ext w; simp
      rw [hf1]
      have hA : (∏ w ∈ (Finset.univ \ T).image v, (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ dT w) =
          ∏ w ∈ (Finset.univ \ T).image v, MvPolynomial.X w := by
        refine Finset.prod_congr rfl fun w hw => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        have hd : dT (v i) = 1 := by
          change (if h : ∃ j : Fin t, v j = v i then
            if Classical.choose h ∈ Finset.univ \ T then 1 else 0 else 0) = 1
          have hex : ∃ j : Fin t, v j = v i := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [hv_inj (Classical.choose_spec hex)]; simp [hi]
        rw [hd, pow_one]
      have hB : (∏ w ∈ Finset.univ.filter (fun w : Fin n => w ∉ (Finset.univ \ T).image v),
          (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ dT w) = 1 := by
        refine Finset.prod_eq_one fun w hw => ?_
        have hnot := (Finset.mem_filter.mp hw).2
        have hd : dT w = 0 := by
          change (if h : ∃ j : Fin t, v j = w then
            if Classical.choose h ∈ Finset.univ \ T then 1 else 0 else 0) = 0
          by_cases hex : ∃ j : Fin t, v j = w
          · simp only [hex, ↓reduceDIte]
            by_cases hmem : Classical.choose hex ∈ Finset.univ \ T
            · exact absurd (Finset.mem_image.mpr ⟨Classical.choose hex, hmem, Classical.choose_spec hex⟩)
                hnot
            · simp [hmem]
          · simp [hex]
        rw [hd, pow_zero]
      rw [hA, hB, mul_one]
    have hT₀_mem : T₀ ∈ (Finset.univ : Finset (Fin t)).powerset :=
      Finset.mem_powerset.mpr (Finset.subset_univ _)
    rw [Finset.sum_eq_single T₀]
    · have hd_eq : (Finsupp.equivFunOnFinite.symm fun w =>
          if h : ∃ i : Fin t, v i = w then
            if Classical.choose h ∈ Finset.univ \ T₀ then 1 else 0
          else 0) = m₀ := by
        ext w
        change (if h : ∃ i : Fin t, v i = w then
            if Classical.choose h ∈ Finset.univ \ T₀ then 1 else 0 else 0) =
          (if h : ∃ i : Fin t, v i = w then
            if b₀ (Classical.choose h) = false then 1 else 0 else 0)
        by_cases hex : ∃ i : Fin t, v i = w
        · simp only [hex, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ, true_and, T₀,
            Finset.mem_filter, Bool.not_eq_true]
        · simp [hex]
      rw [hmon_eq T₀, hd_eq]
      by_cases hdom : ∀ i : Fin t, b₀ i = true → b i = true
      · have h1 : (∏ i ∈ T₀, (if b i then (1 : MvPolynomial (Fin n) F) else 0)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hbi : b i = true := hdom i (Finset.mem_filter.mp hi).2
            simp [hbi]
        rw [h1, one_mul, MvPolynomial.coeff_monomial]
        simp
        exact hdom
      · push Not at hdom
        obtain ⟨i, hi1, hi2⟩ := hdom
        have hi0 : b i = false := Bool.eq_false_iff.mpr hi2
        have h0 : (∏ j ∈ T₀, (if b j then (1 : MvPolynomial (Fin n) F) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩) (by simp [hi0])
        rw [h0, zero_mul, AddMonoidAlgebra.coeff_zero]
        have hndom : ¬ (∀ j : Fin t, b₀ j = true → b j = true) := fun h => hi2 (h i hi1)
        simp [hndom]
    · intro T _ hne
      rw [hmon_eq T]
      by_cases hprod1 : ∀ i ∈ T, b i = true
      · have h1 : (∏ i ∈ T, (if b i then (1 : MvPolynomial (Fin n) F) else 0)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hbi : b i = true := hprod1 i hi
            simp [hbi]
        rw [h1, one_mul, MvPolynomial.coeff_monomial]
        have hd_ne : (Finsupp.equivFunOnFinite.symm fun w =>
            if h : ∃ i : Fin t, v i = w then
              if Classical.choose h ∈ Finset.univ \ T then 1 else 0
            else 0) ≠ m₀ := by
          intro heq
          apply hne
          ext i
          have hi := congrArg (fun d : Fin n →₀ Nat => d (v i)) heq
          rw [hm₀_v i] at hi
          change (if h : ∃ j : Fin t, v j = v i then
            if Classical.choose h ∈ Finset.univ \ T then 1 else 0 else 0) = _ at hi
          have hex : ∃ j : Fin t, v j = v i := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte] at hi
          rw [hv_inj (Classical.choose_spec hex)] at hi
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, T₀, Finset.mem_filter] at hi ⊢
          cases hbi : b₀ i <;> by_cases hiT : i ∈ T <;> simp [hbi, hiT] at hi ⊢
        simp only [hd_ne, ↓reduceIte]
      · push Not at hprod1
        obtain ⟨i, hiT, hbi⟩ := hprod1
        have hb0' : b i = false := Bool.eq_false_iff.mpr hbi
        have h0 : (∏ j ∈ T, (if b j then (1 : MvPolynomial (Fin n) F) else 0)) = 0 :=
          Finset.prod_eq_zero hiT (by simp [hb0'])
        simp [h0]
    · intro hnot; exact absurd hT₀_mem hnot
  have hextract := congrArg (extractCoeffOn Vset m₀) hsum
  have hzero : extractCoeffOn Vset m₀ (0 : MvPolynomial (Fin n) F) = 0 := by
    ext d'; simp [coeff_extractCoeffOn]
  rw [hzero] at hextract
  have hlin : ∀ (tset : Finset (Fin t → Bool)),
      extractCoeffOn Vset m₀ (∑ b ∈ tset, c b •
        ((∏ i : Fin t, (MvPolynomial.X (v i) +
          if b i then (1 : MvPolynomial (Fin n) F) else 0)) * g b)) =
      ∑ b ∈ tset, (c b * (∏ i : Fin t, (MvPolynomial.X (v i) +
          if b i then (1 : MvPolynomial (Fin n) F) else 0)).coeff m₀) • g b := by
    intro tset
    induction tset using Finset.induction_on with
    | empty => ext d'; simp [coeff_extractCoeffOn]
    | @insert a t' ha ih =>
        rw [Finset.sum_insert ha, extractCoeffOn_add, ih, Finset.sum_insert ha,
          extractCoeffOn_smul, extractCoeffOn_mul_separated Vset m₀ (hprod_vars a) (hg_avoid a),
          smul_smul]
  rw [hlin] at hextract
  rw [Finset.sum_eq_single b₀] at hextract
  · rw [hprod_coeff b₀] at hextract
    simp only [imp_self, implies_true, ↓reduceIte, mul_one] at hextract
    rcases smul_eq_zero.mp hextract with hc0 | hg0
    · exact hcb₀ hc0
    · exact hg_ne b₀ hg0
  · intro b hbs hne
    by_cases hcb : c b = 0
    · simp [hcb]
    · rw [hprod_coeff b]
      have hnot_dom : ¬ (∀ i : Fin t, b₀ i = true → b i = true) := by
        intro hdom
        have hsub : (Finset.univ.filter fun i : Fin t => b₀ i = true) ⊆
            Finset.univ.filter fun i : Fin t => b i = true := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom i (Finset.mem_filter.mp hi).2⟩
        have heq_f : (Finset.univ.filter fun i : Fin t => b₀ i = true) =
            Finset.univ.filter fun i : Fin t => b i = true :=
          Finset.eq_of_subset_of_card_le hsub (hb₀_max b (Finset.mem_filter.mpr ⟨hbs, hcb⟩))
        apply hne
        funext i
        have hi : b₀ i = true ↔ b i = true := by simpa using Finset.ext_iff.mp heq_f i
        cases h1 : b₀ i <;> cases h2 : b i <;> simp_all
      simp [hnot_dom]
  · intro hnot; exact absurd hb₀_s hnot

private theorem evalDim_ge_two_pow_of_indep {F : Type} [Field F] {n t : Nat}
    (U : Finset (Fin n)) (P : MvPolynomial (Fin n) F)
    (a : (Fin t → Bool) → (Fin n → F))
    (hindep : LinearIndependent F fun b : Fin t → Bool => partialEval U (a b) P) :
    2 ^ t ≤ evalDim F U P := by
  have hsub : Submodule.span F (Set.range fun b : Fin t → Bool => partialEval U (a b) P) ≤
      evalSubspace F U P := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨a b, rfl⟩
  have hcard : Module.finrank F
      (Submodule.span F (Set.range fun b : Fin t → Bool => partialEval U (a b) P)) = 2 ^ t := by
    rw [finrank_span_eq_card hindep]; simp
  calc 2 ^ t = Module.finrank F _ := hcard.symm
    _ ≤ evalDim F U P := Submodule.finrank_mono hsub

/-- **Direct Variable-Sum Evaluation-Dimension Lower Bound (`evalDim_prod_add_vars_mul`):**
Over every `[Field F]` (including `𝔽_2`), if `u, v : Fin t → Fin n` are injective with `range u ⊆ U`
and `U` disjoint from `range v`, and `g` avoids `range v` with `∀ α, partialEval U α g ≠ 0`, then
there exist `2 ^ t` explicit `{0, 1}` partial evaluations on `U` yielding linearly independent
polynomials, hence `2 ^ t ≤ evalDim F U ((∏ i, (X (v i) + X (u i))) * g)`. -/
theorem evalDim_prod_add_vars_mul {F : Type} [Field F] {n t : Nat}
    (U : Finset (Fin n)) (u v : Fin t → Fin n)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hu_mem : ∀ i, u i ∈ U) (hv_notU : ∀ i, v i ∉ U)
    (g : MvPolynomial (Fin n) F)
    (hg_avoid : ∀ w ∈ g.vars, w ∉ Finset.univ.image v)
    (hg_ne : ∀ α : Fin n → F, partialEval U α g ≠ 0) :
    (∃ a : (Fin t → Bool) → (Fin n → F),
      (∀ b w, a b w = 0 ∨ a b w = 1) ∧
      LinearIndependent F (fun b : Fin t → Bool =>
        partialEval U (a b) ((∏ i : Fin t, (MvPolynomial.X (v i) + MvPolynomial.X (u i))) * g))) ∧
    2 ^ t ≤ evalDim F U ((∏ i : Fin t, (MvPolynomial.X (v i) + MvPolynomial.X (u i))) * g) := by
  classical
  let a : (Fin t → Bool) → (Fin n → F) := fun b w =>
    if h : ∃ i : Fin t, u i = w then if b (Classical.choose h) then 1 else 0 else 0
  have ha_u : ∀ b (i : Fin t), a b (u i) = if b i then 1 else 0 := fun b i => by
    dsimp only [a]
    have hex : ∃ j : Fin t, u j = u i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hu_inj (Classical.choose_spec hex)]
  have heval_eq : ∀ b : Fin t → Bool,
      partialEval U (a b) ((∏ i : Fin t, (MvPolynomial.X (v i) + MvPolynomial.X (u i))) * g) =
      (∏ i : Fin t, (MvPolynomial.X (v i) + if b i then (1 : MvPolynomial (Fin n) F) else 0)) *
        partialEval U (a b) g := fun b => by
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, partialEval_X, partialEval_X, ha_u b i]
    simp only [hv_notU i, hu_mem i, ↓reduceIte]
    split_ifs <;> simp
  have hindep : LinearIndependent F (fun b : Fin t → Bool =>
      partialEval U (a b) ((∏ i : Fin t, (MvPolynomial.X (v i) + MvPolynomial.X (u i))) * g)) := by
    simp_rw [heval_eq]
    exact linearIndependent_prod_X_add_bool_mul v hv_inj (fun b => partialEval U (a b) g)
      (fun b w hw => hg_avoid w (Finset.mem_sdiff.mp (vars_partialEval_subset_aux U (a b) g hw)).1)
      (fun b => hg_ne (a b))
  exact ⟨⟨a, fun b w => by dsimp only [a]; split_ifs <;> simp, hindep⟩,
    evalDim_ge_two_pow_of_indep U _ a hindep⟩

/-- **Disjoint-Support Sum Specialization of AFSSV Lemma 2.5 (`afssv16_lemma_2_5_disjoint_forms`):**
If `U` and `V` are disjoint, `Us i ⊆ U` are nonempty pairwise-disjoint variable blocks,
`Vs i ⊆ V` are nonempty pairwise-disjoint variable blocks, and `g` avoids `V` with
`∀ α, partialEval U α g ≠ 0`, then there exist `2 ^ t` explicit `{0, 1}` partial evaluations on `U`
making `partialEval U (a b) ((∏ i, (∑ x ∈ Vs i, X x + ∑ x ∈ Us i, X x)) * g)` linearly independent,
and `2 ^ t ≤ evalDim F U (...)`. -/
theorem afssv16_lemma_2_5_disjoint_forms {F : Type} [Field F] {n t : Nat}
    (U V : Finset (Fin n)) (hUV : Disjoint U V)
    (Us Vs : Fin t → Finset (Fin n))
    (hUs_sub : ∀ i, Us i ⊆ U) (hVs_sub : ∀ i, Vs i ⊆ V)
    (hUs_ne : ∀ i, (Us i).Nonempty) (hVs_ne : ∀ i, (Vs i).Nonempty)
    (hUs_disj : ∀ i j, i ≠ j → Disjoint (Us i) (Us j))
    (hVs_disj : ∀ i j, i ≠ j → Disjoint (Vs i) (Vs j))
    (g : MvPolynomial (Fin n) F)
    (hg_avoid : ∀ w ∈ g.vars, w ∉ V)
    (hg_ne : ∀ α : Fin n → F, partialEval U α g ≠ 0) :
    (∃ a : (Fin t → Bool) → (Fin n → F),
      (∀ b w, a b w = 0 ∨ a b w = 1) ∧
      LinearIndependent F (fun b : Fin t → Bool =>
        partialEval U (a b)
          ((∏ i : Fin t, ((∑ x ∈ Vs i, MvPolynomial.X x) + ∑ x ∈ Us i, MvPolynomial.X x)) * g))) ∧
    2 ^ t ≤ evalDim F U
      ((∏ i : Fin t, ((∑ x ∈ Vs i, MvPolynomial.X x) + ∑ x ∈ Us i, MvPolynomial.X x)) * g) := by
  classical
  let u : Fin t → Fin n := fun i => (hUs_ne i).choose
  let v : Fin t → Fin n := fun i => (hVs_ne i).choose
  have hu_mem_i : ∀ i, u i ∈ Us i := fun i => (hUs_ne i).choose_spec
  have hv_mem_i : ∀ i, v i ∈ Vs i := fun i => (hVs_ne i).choose_spec
  have hu_inj : Function.Injective u := fun i j hij => by
    by_contra hne
    exact Finset.disjoint_left.mp (hUs_disj i j hne) (hu_mem_i i) (hij ▸ hu_mem_i j)
  have hv_inj : Function.Injective v := fun i j hij => by
    by_contra hne
    exact Finset.disjoint_left.mp (hVs_disj i j hne) (hv_mem_i i) (hij ▸ hv_mem_i j)
  have hu_U : ∀ i, u i ∈ U := fun i => hUs_sub i (hu_mem_i i)
  have hv_V : ∀ i, v i ∈ V := fun i => hVs_sub i (hv_mem_i i)
  have hv_notU : ∀ i, v i ∉ U := fun i h => Finset.disjoint_left.mp hUV h (hv_V i)
  let Vrep : Finset (Fin n) := Finset.univ.image v
  let ψ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval fun w => if w ∈ V ∧ w ∉ Vrep then 0 else MvPolynomial.X w
  have hψ_fixU : ∀ w ∈ U, ψ (MvPolynomial.X w) = MvPolynomial.X w := fun w hw => by
    simp [ψ, Finset.disjoint_left.mp hUV hw]
  have hψ_comm : ∀ α : Fin n → F, ∀ p, ψ (partialEval U α p) = partialEval U α (ψ p) := by
    intro α p
    have hcomp : ψ.comp (partialEval U α) = (partialEval U α).comp ψ := by
      apply MvPolynomial.algHom_ext; intro w
      by_cases hwU : w ∈ U
      · simp [ψ, partialEval, hwU, Finset.disjoint_left.mp hUV hwU]
      · by_cases hwV : w ∈ V ∧ w ∉ Vrep <;> simp [ψ, partialEval, hwU, hwV]
    exact congrArg (fun h => h p) hcomp
  have hψ_g : ψ g = g := by
    rw [g.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hmon : MvPolynomial.monomial d (g.coeff d) =
        MvPolynomial.C (g.coeff d) *
          ∏ w : Fin n, (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ d w := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]; intro _; simp
    rw [hmon, map_mul, map_prod, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hdw : d w = 0
    · simp [hdw]
    · have hw : w ∈ g.vars := (MvPolynomial.mem_vars_iff_mem_support w).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr hdw⟩
      simp [ψ, hg_avoid w hw]
  let a : (Fin t → Bool) → (Fin n → F) := fun b w =>
    if h : ∃ i : Fin t, u i = w then if b (Classical.choose h) then 1 else 0 else 0
  have hψ_eval : ∀ b : Fin t → Bool,
      ψ (partialEval U (a b)
        ((∏ i : Fin t, ((∑ x ∈ Vs i, MvPolynomial.X x) + ∑ x ∈ Us i, MvPolynomial.X x)) * g)) =
      (∏ i : Fin t, (MvPolynomial.X (v i) + if b i then (1 : MvPolynomial (Fin n) F) else 0)) *
        partialEval U (a b) g := fun b => by
    rw [hψ_comm, map_mul, hψ_g, map_mul, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    have hVsum : (∑ x ∈ Vs i, partialEval U (a b) (ψ (MvPolynomial.X x))) = MvPolynomial.X (v i) := by
      rw [Finset.sum_eq_single (v i)]
      · have hmem : v i ∈ Vrep := Finset.mem_image_of_mem v (Finset.mem_univ i)
        simp [ψ, hmem, hv_notU i]
      · intro x hx hne
        have hxNotRep : x ∉ Vrep := fun hrep => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hrep
          exact Finset.disjoint_left.mp (hVs_disj j i fun h => hne (h ▸ rfl)) (hv_mem_i j) hx
        simp [ψ, hVs_sub i hx, hxNotRep]
      · intro hnot; exact absurd (hv_mem_i i) hnot
    have hUsum : (∑ x ∈ Us i, partialEval U (a b) (ψ (MvPolynomial.X x))) =
        if b i then (1 : MvPolynomial (Fin n) F) else 0 := by
      rw [Finset.sum_eq_single (u i)]
      · rw [hψ_fixU (u i) (hu_U i), partialEval_X]
        simp only [hu_U i, ↓reduceIte]
        have hex : ∃ j : Fin t, u j = u i := ⟨i, rfl⟩
        dsimp only [a]; simp only [hex, ↓reduceDIte]
        rw [hu_inj (Classical.choose_spec hex)]; split_ifs <;> simp
      · intro x hx hne
        rw [hψ_fixU x (hUs_sub i hx), partialEval_X]
        simp only [hUs_sub i hx, ↓reduceIte]
        have hnot : ¬ ∃ j : Fin t, u j = x := by
          rintro ⟨j, rfl⟩
          exact Finset.disjoint_left.mp (hUs_disj j i fun h => hne (h ▸ rfl)) (hu_mem_i j) hx
        simp [a, hnot]
      · intro hnot; exact absurd (hu_mem_i i) hnot
    rw [hVsum, hUsum]
  have hindep_img : LinearIndependent F (fun b : Fin t → Bool =>
      ψ (partialEval U (a b)
        ((∏ i : Fin t, ((∑ x ∈ Vs i, MvPolynomial.X x) + ∑ x ∈ Us i, MvPolynomial.X x)) * g))) := by
    simp_rw [hψ_eval]
    exact linearIndependent_prod_X_add_bool_mul v hv_inj (fun b => partialEval U (a b) g)
      (fun b w hw hwv => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwv
        exact hg_avoid (v i) (Finset.mem_sdiff.mp (vars_partialEval_subset_aux U (a b) g hw)).1
          (hv_V i))
      (fun b => hg_ne (a b))
  have hindep := LinearIndependent.of_comp ψ.toLinearMap hindep_img
  exact ⟨⟨a, fun b w => by dsimp only [a]; split_ifs <;> simp, hindep⟩,
    evalDim_ge_two_pow_of_indep U _ a hindep⟩

private theorem mulVec_surjective_of_rows_linearIndependent {F : Type} [Field F] {t n : Nat}
    (M : Matrix (Fin t) (Fin n) F) (hrows : LinearIndependent F M) :
    Function.Surjective M.mulVecLin := by
  have hrankT : Mᵀ.rank = t := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcol : Mᵀ.col = M := rfl
    rw [hcol, finrank_span_eq_card hrows]
    simp
  have hrank : Module.finrank F (LinearMap.range M.mulVecLin) =
      Module.finrank F (Fin t → F) := by
    rw [← Matrix.rank, ← Matrix.rank_transpose, hrankT]
    simp [Module.finrank_fintype_fun_eq_card]
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  intro y
  exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)

/-- **General AFSSV '16 Lemma 2.5 (`afssv16_lemma_2_5`):**
Over every `[Field F]`, if `U` and `V` are disjoint, `ℓ_i = ∑_{w ∈ V} c_i w * X w` are linearly
independent linear forms on `V`, `ℓ'_i = ∑_{w ∈ U} c'_i w * X w` are linearly independent linear
forms on `U`, and `g` avoids `V` with `∀ α, partialEval U α g ≠ 0`, then
`2 ^ t ≤ evalDim F U ((∏ i : Fin t, (ℓ_i + ℓ'_i)) * g)`. -/
theorem afssv16_lemma_2_5 {F : Type} [Field F] {n t : Nat}
    (U V : Finset (Fin n)) (hUV : Disjoint U V)
    (cV : Fin t → (Fin n → F)) (cU : Fin t → (Fin n → F))
    (hcV_supp : ∀ i w, cV i w ≠ 0 → w ∈ V)
    (hcU_supp : ∀ i w, cU i w ≠ 0 → w ∈ U)
    (hcV_indep : LinearIndependent F cV)
    (hcU_indep : LinearIndependent F cU)
    (g : MvPolynomial (Fin n) F)
    (hg_avoid : ∀ w ∈ g.vars, w ∉ V)
    (hg_ne : ∀ α : Fin n → F, partialEval U α g ≠ 0) :
    2 ^ t ≤ evalDim F U
      ((∏ i : Fin t,
        ((∑ w ∈ V, MvPolynomial.C (cV i w) * MvPolynomial.X w) +
         (∑ w ∈ U, MvPolynomial.C (cU i w) * MvPolynomial.X w))) * g) := by
  classical
  have hU_surj := mulVec_surjective_of_rows_linearIndependent (Matrix.of cU) hcU_indep
  have hV_surj := mulVec_surjective_of_rows_linearIndependent (Matrix.of cV) hcV_indep
  have hchoose_a : ∀ b : Fin t → Bool, ∃ α : Fin n → F,
      ∀ i : Fin t, ∑ w ∈ U, cU i w * α w = if b i then 1 else 0 := fun b => by
    obtain ⟨α, hα⟩ := hU_surj (fun i => if b i then 1 else 0)
    refine ⟨α, fun i => ?_⟩
    have hi := congrFun hα i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
    rw [← hi]
    refine Finset.sum_subset (Finset.subset_univ U) fun w _ hwU => ?_
    have h0 : cU i w = 0 := by by_contra hnz; exact hwU (hcU_supp i w hnz)
    simp [h0]
  choose a ha using hchoose_a
  have hchoose_eV : ∀ j : Fin t, ∃ β : Fin n → F,
      ∀ i : Fin t, ∑ w ∈ V, cV i w * β w = if i = j then 1 else 0 := fun j => by
    obtain ⟨β, hβ⟩ := hV_surj (fun i => if i = j then 1 else 0)
    refine ⟨β, fun i => ?_⟩
    have hi := congrFun hβ i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
    rw [← hi]
    refine Finset.sum_subset (Finset.subset_univ V) fun w _ hwV => ?_
    have h0 : cV i w = 0 := by by_contra hnz; exact hwV (hcV_supp i w hnz)
    simp [h0]
  choose eV heV using hchoose_eV
  have ht_le_V : t ≤ V.card := by
    let restrictV : (Fin n → F) →ₗ[F] (V → F) :=
      { toFun := fun f x => f x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hindepV : LinearIndependent F (fun i : Fin t => restrictV (cV i)) := by
      rw [linearIndependent_iff'] at hcV_indep ⊢
      intro s d hsum i hi
      refine hcV_indep s d ?_ i hi
      funext w
      by_cases hwV : w ∈ V
      · simpa [restrictV] using congrFun hsum ⟨w, hwV⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        apply Finset.sum_eq_zero; intro j _
        have h0 : cV j w = 0 := by by_contra hnz; exact hwV (hcV_supp j w hnz)
        simp [h0]
    simpa [Module.finrank_fintype_fun_eq_card] using hindepV.fintype_card_le_finrank
  let embV : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let v : Fin t → Fin n := fun i => (embV ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le_V⟩).val
  have hv_inj : Function.Injective v := fun i j hij =>
    Fin.ext (congrArg (Fin.val : Fin V.card → Nat) (embV.injective (Subtype.ext hij)))
  have hv_memV : ∀ i, v i ∈ V := fun i => (embV ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht_le_V⟩).property
  let Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval fun w =>
      if w ∈ V then ∑ j : Fin t, MvPolynomial.C (eV j w) * MvPolynomial.X (v j)
      else MvPolynomial.X w
  have hΦ_fix : ∀ p : MvPolynomial (Fin n) F, (∀ w ∈ p.vars, w ∉ V) → Φ p = p := by
    intro p hp
    rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.C (p.coeff d) *
          ∏ w : Fin n, (MvPolynomial.X w : MvPolynomial (Fin n) F) ^ d w := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]; intro _; simp
    rw [hmon, map_mul, map_prod, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hdw : d w = 0
    · simp [hdw]
    · have hw : w ∈ p.vars := (MvPolynomial.mem_vars_iff_mem_support w).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr hdw⟩
      rw [map_pow, MvPolynomial.aeval_X]
      simp [hp w hw]
  have hΦ_eval : ∀ b : Fin t → Bool,
      Φ (partialEval U (a b)
        ((∏ i : Fin t,
          ((∑ w ∈ V, MvPolynomial.C (cV i w) * MvPolynomial.X w) +
           (∑ w ∈ U, MvPolynomial.C (cU i w) * MvPolynomial.X w))) * g)) =
      (∏ i : Fin t, (MvPolynomial.X (v i) + if b i then (1 : MvPolynomial (Fin n) F) else 0)) *
        partialEval U (a b) g := fun b => by
    have hpg_avoid : ∀ w ∈ (partialEval U (a b) g).vars, w ∉ V := fun w hw =>
      hg_avoid w (Finset.mem_sdiff.mp (vars_partialEval_subset_aux U (a b) g hw)).1
    rw [map_mul, map_mul, hΦ_fix _ hpg_avoid, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    have hVpart : (∑ w ∈ V, Φ (partialEval U (a b) (MvPolynomial.C (cV i w) * MvPolynomial.X w))) =
        MvPolynomial.X (v i) := by
      have h1 : ∀ w ∈ V, Φ (partialEval U (a b) (MvPolynomial.C (cV i w) * MvPolynomial.X w)) =
          ∑ j : Fin t, MvPolynomial.C (cV i w * eV j w) * MvPolynomial.X (v j) := fun w hw => by
        have hwNotU : w ∉ U := fun h => Finset.disjoint_left.mp hUV h hw
        rw [map_mul, partialEval_C, partialEval_X]
        simp only [Φ, hwNotU, ↓reduceIte, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.aeval_X, hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_eq_single i]
      · rw [← Finset.sum_mul, ← map_sum, heV i i]; simp
      · intro j _ hji; rw [← Finset.sum_mul, ← map_sum, heV j i]; simp [Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hUpart : (∑ w ∈ U, Φ (partialEval U (a b) (MvPolynomial.C (cU i w) * MvPolynomial.X w))) =
        if b i then (1 : MvPolynomial (Fin n) F) else 0 := by
      have h1 : ∀ w ∈ U, Φ (partialEval U (a b) (MvPolynomial.C (cU i w) * MvPolynomial.X w)) =
          MvPolynomial.C (cU i w * a b w) := fun w hw => by
        rw [map_mul, partialEval_C, partialEval_X]
        simp only [Φ, hw, ↓reduceIte, ← map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [Finset.sum_congr rfl h1, ← map_sum, ha b i]; split_ifs <;> simp
    rw [hVpart, hUpart]
  have hindep_img : LinearIndependent F (fun b : Fin t → Bool =>
      Φ (partialEval U (a b)
        ((∏ i : Fin t,
          ((∑ w ∈ V, MvPolynomial.C (cV i w) * MvPolynomial.X w) +
           (∑ w ∈ U, MvPolynomial.C (cU i w) * MvPolynomial.X w))) * g))) := by
    simp_rw [hΦ_eval]
    exact linearIndependent_prod_X_add_bool_mul v hv_inj (fun b => partialEval U (a b) g)
      (fun b w hw hwv => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwv
        exact hg_avoid (v i) (Finset.mem_sdiff.mp (vars_partialEval_subset_aux U (a b) g hw)).1
          (hv_memV i))
      (fun b => hg_ne (a b))
  exact evalDim_ge_two_pow_of_indep U _ a (LinearIndependent.of_comp Φ.toLinearMap hindep_img)

end Lemma25

/-! ## Section 4: Width-2, 2-Pass Varying-Order OABP for `P_n` (`AFSSV '16` Eq. (3.1)) -/

section GridPolynomialPn

/-- Flatten grid coordinates `(i, j) : Fin n × Fin n` into a variable index in `Fin (n * n)`. -/
def gridVar (n : Nat) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt⟩

/-- Row index of a grid variable `v : Fin (n * n)`. -/
def gridRow {n : Nat} (v : Fin (n * n)) : Fin n :=
  ⟨v.val / n, Nat.div_lt_of_lt_mul v.isLt⟩

/-- Column index of a grid variable `v : Fin (n * n)`. -/
def gridCol {n : Nat} (v : Fin (n * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    subst h; exact Nat.not_lt_zero _ v.isLt)⟩

/-- `gridRow (gridVar n i j) = i`. -/
@[simp] theorem gridRow_gridVar {n : Nat} (i j : Fin n) : gridRow (gridVar n i j) = i := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
  apply Fin.ext; dsimp only [gridRow, gridVar]
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `gridCol (gridVar n i j) = j`. -/
@[simp] theorem gridCol_gridVar {n : Nat} (i j : Fin n) : gridCol (gridVar n i j) = j := by
  apply Fin.ext; dsimp only [gridCol, gridVar]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- `gridVar n (gridRow v) (gridCol v) = v`. -/
@[simp] theorem gridVar_gridRow_gridCol {n : Nat} (v : Fin (n * n)) :
    gridVar n (gridRow v) (gridCol v) = v := by
  apply Fin.ext; dsimp only [gridVar, gridRow, gridCol]
  rw [Nat.mul_comm (v.val / n) n, Nat.div_add_mod]

/-- Injectivity of `gridVar n`. -/
theorem gridVar_injective {n : Nat} {i₁ j₁ i₂ j₂ : Fin n}
    (h : gridVar n i₁ j₁ = gridVar n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨by simpa using congrArg gridRow h, by simpa using congrArg gridCol h⟩

/-- Row-major variable ordering on `Fin (n * n)`. -/
def rowMajorOrder (n : Nat) : VarOrder (n * n) := VarOrder.id (n * n)

/-- Column-major variable ordering on `Fin (n * n)`: position `j * n + i` reads `x_{i, j}`. -/
def colMajorOrder (n : Nat) : VarOrder (n * n) where
  posToVar := fun k => gridVar n (gridCol k) (gridRow k)
  varToPos := fun v => gridVar n (gridCol v) (gridRow v)
  left_inv := fun k => by simp
  right_inv := fun v => by simp

/-- Row sum `rowSum F n i = ∑_{j < n} x_{i, j}` (AFSSV §3). -/
noncomputable def rowSum (F : Type) [CommSemiring F] (n : Nat) (i : Fin n) :
    MvPolynomial (Fin (n * n)) F :=
  ∑ j : Fin n, MvPolynomial.X (gridVar n i j)

/-- Column sum `colSum F n j = ∑_{i < n} x_{i, j}` (AFSSV §3). -/
noncomputable def colSum (F : Type) [CommSemiring F] (n : Nat) (j : Fin n) :
    MvPolynomial (Fin (n * n)) F :=
  ∑ i : Fin n, MvPolynomial.X (gridVar n i j)

/-- **AFSSV '16 Eq. (3.1) Grid Polynomial (`polyPn F n`):**
`P_n(X) = (∏_{i < n} rowSum_i) * (∏_{j < n} colSum_j)`. -/
noncomputable def polyPn (F : Type) [CommSemiring F] (n : Nat) :
    MvPolynomial (Fin (n * n)) F :=
  (∏ i : Fin n, rowSum F n i) * (∏ j : Fin n, colSum F n j)

/-- `polyPn F n` is nonzero over every `[Field F]` (evaluated at the `n × n` identity matrix,
every row sum and column sum equals `1`). -/
theorem polyPn_ne_zero (F : Type) [Field F] (n : Nat) : polyPn F n ≠ 0 := by
  intro h0
  let idAssign : Fin (n * n) → F := fun v => if gridRow v = gridCol v then 1 else 0
  have hev := congrArg (MvPolynomial.eval idAssign) h0
  simp only [polyPn, map_mul, map_prod, map_zero] at hev
  have hrow : ∀ i : Fin n, MvPolynomial.eval idAssign (rowSum F n i) = 1 := fun i => by
    simp only [rowSum, map_sum, MvPolynomial.eval_X, idAssign, gridRow_gridVar, gridCol_gridVar]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hcol : ∀ j : Fin n, MvPolynomial.eval idAssign (colSum F n j) = 1 := fun j => by
    simp only [colSum, map_sum, MvPolynomial.eval_X, idAssign, gridRow_gridVar, gridCol_gridVar]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have h1 : (∏ i : Fin n, MvPolynomial.eval idAssign (rowSum F n i)) *
      (∏ j : Fin n, MvPolynomial.eval idAssign (colSum F n j)) = 1 := by
    rw [Finset.prod_eq_one (fun i _ => hrow i), Finset.prod_eq_one (fun j _ => hcol j), one_mul]
  rw [h1] at hev
  exact one_ne_zero hev

private def sumStepMatPoly (R : Type) [CommRing R] : MatPoly R 2 :=
  [Matrix.of ![![(1 : R), 0], ![0, 1]], Matrix.of ![![(0 : R), 1], ![0, 0]]]

private def sumCloseMatPoly (R : Type) [CommRing R] : MatPoly R 2 :=
  [Matrix.of ![![(0 : R), 0], ![1, 0]], Matrix.of ![![(1 : R), 0], ![0, 0]]]

private theorem vecMul_sumStepMatPoly {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (s P acc : S) :
    vecMul ![P, acc] (evalMatPoly ι s (sumStepMatPoly R)) = ![P, acc + P * s] := by
  ext j
  fin_cases j <;> simp [sumStepMatPoly, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem vecMul_sumCloseMatPoly {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (s P acc : S) :
    vecMul ![P, acc] (evalMatPoly ι s (sumCloseMatPoly R)) = ![acc + P * s, 0] := by
  ext j
  fin_cases j <;> simp [sumCloseMatPoly, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- **Explicit Width-2, 2-Pass Varying-Order OABP for `P_n` (`polyPnTwoPassOABP`):**
Pass 1 scans the `n × n` grid in row-major order computing `∏_i rowSum_i`; Pass 2 scans in
column-major order multiplying by `∏_j colSum_j`. Total length `2 * (n * n)`, width `2`,
layer length `2` (degree `1`). -/
def polyPnTwoPassOABP (R : Type) [CommRing R] (n : Nat) :
    ReadKOABP R (n * n) (2 * (n * n)) 2 where
  readSeq := fun ℓ =>
    if h : ℓ.val < n * n then
      (rowMajorOrder n).posToVar ⟨ℓ.val, h⟩
    else
      (colMajorOrder n).posToVar ⟨ℓ.val - n * n, by omega⟩
  init := ![1, 0]
  layers := fun ℓ =>
    if ℓ.val % n + 1 = n then sumCloseMatPoly R else sumStepMatPoly R
  final := ![1, 0]

/-- `polyPnTwoPassOABP` is a 2-pass varying-order OABP with orders `![rowMajorOrder n, colMajorOrder n]`. -/
theorem polyPnTwoPassOABP_isKPassVarying (R : Type) [CommRing R] (n : Nat) :
    IsKPassVarying (polyPnTwoPassOABP R n).readSeq 2 ![rowMajorOrder n, colMajorOrder n] := by
  refine ⟨rfl, fun ℓ hn => ?_⟩
  dsimp only [polyPnTwoPassOABP]
  split_ifs with hlt
  · have hdiv : ℓ.val / (n * n) = 0 := Nat.div_eq_of_lt hlt
    have hmod : ℓ.val % (n * n) = ℓ.val := Nat.mod_eq_of_lt hlt
    have hp : (⟨ℓ.val / (n * n),
        Nat.div_lt_of_lt_mul (Nat.mul_comm 2 (n * n) ▸ ℓ.isLt)⟩ : Fin 2) = 0 := Fin.ext hdiv
    rw [hp]; simp [hmod]
  · have hsub : ℓ.val = (n * n) * 1 + (ℓ.val - n * n) := by omega
    have hdiv : ℓ.val / (n * n) = 1 := by
      conv_lhs => rw [hsub]
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : ℓ.val - n * n < n * n)]
    have hmod : ℓ.val % (n * n) = ℓ.val - n * n := by
      conv_lhs => rw [hsub]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : ℓ.val - n * n < n * n)]
    have hp : (⟨ℓ.val / (n * n),
        Nat.div_lt_of_lt_mul (Nat.mul_comm 2 (n * n) ▸ ℓ.isLt)⟩ : Fin 2) = 1 := Fin.ext hdiv
    rw [hp]
    dsimp only [Matrix.cons_val_one]
    congr 1
    exact Fin.ext hmod.symm

/-- Every layer of `polyPnTwoPassOABP` has coefficient-list length `2` (degree `1`). -/
theorem polyPnTwoPassOABP_layerLen (R : Type) [CommRing R] (n : Nat) (ℓ : Fin (2 * (n * n))) :
    ((polyPnTwoPassOABP R n).layers ℓ).length = 2 := by
  dsimp only [polyPnTwoPassOABP]; split_ifs <;> rfl

private theorem vecMul_block_sum {R S : Type} [CommRing R] [CommRing S] {n : Nat} (hn : 0 < n)
    (ι : R →+* S) (vars : Fin n → S) (P : S) :
    vecMul ![P, 0]
      (prodMatList ((List.finRange n).map fun j =>
        evalMatPoly ι (vars j) (if j.val + 1 = n then sumCloseMatPoly R else sumStepMatPoly R))) =
    ![P * (∑ j : Fin n, vars j), 0] := by
  have hpref : ∀ (m : Nat) (hm : m < n),
      vecMul ![P, 0]
        (prodMatList (((List.finRange n).take m).map fun j =>
          evalMatPoly ι (vars j) (if j.val + 1 = n then sumCloseMatPoly R else sumStepMatPoly R))) =
      ![P, P * (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), vars j)] := by
    intro m
    induction m with
    | zero => intro _; simp [prodMatList]
    | succ m ih =>
        intro hm
        have hmlt : m < n := Nat.lt_of_succ_lt hm
        have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hmlt⟩] := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi₁ hi₂
            by_cases him : i < m
            · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
            · have heq : i = m := by simp at hi₁; omega
              subst heq
              rw [List.getElem_take, List.getElem_append_right (by simp)]
              simp
        rw [htake, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul, ih hmlt]
        have hne : m + 1 ≠ n := by omega
        simp only [List.map_cons, List.map_nil, prodMatList, Matrix.mul_one, hne, ↓reduceIte]
        rw [vecMul_sumStepMatPoly]
        have hins : (Finset.univ.filter fun j : Fin n => j.val < m + 1) =
            insert ⟨m, hmlt⟩ (Finset.univ.filter fun j : Fin n => j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨m, hmlt⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n => j.val < m := by simp
        rw [hins, Finset.sum_insert hnot, mul_add, add_comm]
  have hsplit : List.finRange n = (List.finRange n).take (n - 1) ++ [⟨n - 1, by omega⟩] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi₁ hi₂
      by_cases hil : i < n - 1
      · rw [List.getElem_finRange, List.getElem_append_left (by simp; omega), List.getElem_take,
          List.getElem_finRange]
      · have heq : i = n - 1 := by simp at hi₁; omega
        subst heq
        rw [List.getElem_finRange, List.getElem_append_right (by simp)]
        simp
  rw [hsplit, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul,
    hpref (n - 1) (by omega)]
  have hlast : n - 1 + 1 = n := by omega
  simp only [List.map_cons, List.map_nil, prodMatList, Matrix.mul_one, hlast, ↓reduceIte]
  rw [vecMul_sumCloseMatPoly]
  have huniv : insert (⟨n - 1, by omega⟩ : Fin n)
      (Finset.univ.filter fun j : Fin n => j.val < n - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.ext_iff]; omega
  have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n => j.val < n - 1 := by
    simp
  conv_rhs => rw [← huniv]
  rw [Finset.sum_insert hnot, mul_add, add_comm]

/-- **Correctness of `polyPnTwoPassOABP`:**
Over every commutative ring `R` and `n : Nat`, `(polyPnTwoPassOABP R n).toMvPoly = polyPn R n`. -/
theorem polyPnTwoPassOABP_toMvPoly (R : Type) [CommRing R] (n : Nat) :
    (polyPnTwoPassOABP R n).toMvPoly = polyPn R n := by
  cases n with
  | zero =>
      unfold ReadKOABP.toMvPoly ReadKOABP.evalHom ReadKOABP.evalLayerList polyPnTwoPassOABP polyPn
      simp [prodMatList, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  | succ n' =>
      let n := n' + 1
      have hn : 0 < n := Nat.succ_pos n'
      have hpass : ∀ (vars : Fin n → Fin n → MvPolynomial (Fin (n * n)) R)
          (P : MvPolynomial (Fin (n * n)) R),
          vecMul ![P, 0]
            (prodMatList ((List.finRange (n * n)).map fun k =>
              evalMatPoly MvPolynomial.C (vars (gridRow k) (gridCol k))
                (if k.val % n + 1 = n then sumCloseMatPoly R else sumStepMatPoly R))) =
          ![P * (∏ i : Fin n, ∑ j : Fin n, vars i j), 0] := by
        intro vars P
        have hrows : ∀ (m : Nat) (hm : m ≤ n),
            vecMul ![P, 0]
              (prodMatList (((List.finRange (n * n)).take (m * n)).map fun k =>
                evalMatPoly MvPolynomial.C (vars (gridRow k) (gridCol k))
                  (if k.val % n + 1 = n then sumCloseMatPoly R else sumStepMatPoly R))) =
            ![P * (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), ∑ j : Fin n, vars i j), 0] := by
          intro m
          induction m with
          | zero => intro _; simp [prodMatList]
          | succ m ih =>
              intro hm
              have hmlt : m < n := Nat.lt_of_succ_le hm
              have htake : (List.finRange (n * n)).take ((m + 1) * n) =
                  (List.finRange (n * n)).take (m * n) ++
                    (List.finRange n).map fun j => gridVar n ⟨m, hmlt⟩ j := by
                apply List.ext_getElem
                · simp only [List.length_take, List.length_finRange, List.length_append,
                    List.length_map]
                  have h1 : m * n ≤ n * n := Nat.mul_le_mul_right n (Nat.le_of_lt hmlt)
                  have h2 : (m + 1) * n ≤ n * n := Nat.mul_le_mul_right n hm
                  rw [Nat.min_eq_left h1, Nat.min_eq_left h2]; ring
                · intro idx hi₁ hi₂
                  have h1 : m * n ≤ n * n := Nat.mul_le_mul_right n (Nat.le_of_lt hmlt)
                  by_cases hidx : idx < m * n
                  · rw [List.getElem_take, List.getElem_append_left (by simp [h1, hidx]),
                      List.getElem_take]
                  · rw [List.getElem_take, List.getElem_finRange,
                      List.getElem_append_right (by simp [h1]; omega)]
                    simp only [List.length_take, List.length_finRange, Nat.min_eq_left h1,
                      List.getElem_map, List.getElem_finRange, gridVar]
                    exact Fin.ext (by dsimp; omega)
              rw [htake, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul,
                ih (Nat.le_of_lt hmlt), List.map_map]
              have hcongr : ((List.finRange n).map
                  ((fun k : Fin (n * n) =>
                    evalMatPoly MvPolynomial.C (vars (gridRow k) (gridCol k))
                      (if k.val % n + 1 = n then sumCloseMatPoly R else sumStepMatPoly R)) ∘
                    fun j : Fin n => gridVar n ⟨m, hmlt⟩ j)) =
                  (List.finRange n).map fun j =>
                    evalMatPoly MvPolynomial.C (vars ⟨m, hmlt⟩ j)
                      (if j.val + 1 = n then sumCloseMatPoly R else sumStepMatPoly R) := by
                apply List.map_congr_left
                intro j _
                dsimp only [Function.comp_def]
                rw [gridRow_gridVar, gridCol_gridVar]
                have hmod : (gridVar n ⟨m, hmlt⟩ j).val % n = j.val := by
                  dsimp only [gridVar]
                  rw [Nat.mul_comm m n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                rw [hmod]
              rw [hcongr, vecMul_block_sum hn]
              have hins : (Finset.univ.filter fun i : Fin n => i.val < m + 1) =
                  insert ⟨m, hmlt⟩ (Finset.univ.filter fun i : Fin n => i.val < m) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              have hnot : (⟨m, hmlt⟩ : Fin n) ∉ Finset.univ.filter fun i : Fin n => i.val < m := by
                simp
              rw [hins, Finset.prod_insert hnot]
              ext r; fin_cases r <;> simp [mul_left_comm, mul_comm]
        have hfull := hrows n (le_refl n)
        have htake_all : (List.finRange (n * n)).take (n * n) = List.finRange (n * n) := by simp
        have huniv : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by ext i; simp
        rw [htake_all, huniv] at hfull
        exact hfull
      unfold ReadKOABP.toMvPoly ReadKOABP.evalHom
      have hsplit : List.finRange (2 * (n * n)) =
          (List.finRange (n * n)).map (fun k => ⟨k.val, by omega⟩) ++
          (List.finRange (n * n)).map (fun k => ⟨n * n + k.val, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx hi₁ hi₂
          by_cases hidx : idx < n * n
          · rw [List.getElem_finRange, List.getElem_append_left (by simp [hidx])]; simp
          · rw [List.getElem_finRange, List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            exact Fin.ext (by dsimp; omega)
      rw [hsplit, ReadKOABP.evalLayerList_append, ← Matrix.vecMul_vecMul]
      have hinit_eq : (fun i => (MvPolynomial.C : R →+* MvPolynomial (Fin (n * n)) R)
          ((polyPnTwoPassOABP R n).init i)) = ![(1 : MvPolynomial (Fin (n * n)) R), 0] := by
        ext i; fin_cases i <;> simp [polyPnTwoPassOABP]
      have hfin_eq : (fun j => (MvPolynomial.C : R →+* MvPolynomial (Fin (n * n)) R)
          ((polyPnTwoPassOABP R n).final j)) = ![(1 : MvPolynomial (Fin (n * n)) R), 0] := by
        ext j; fin_cases j <;> simp [polyPnTwoPassOABP]
      rw [hinit_eq, hfin_eq]
      have hp1 : (polyPnTwoPassOABP R n).evalLayerList MvPolynomial.C MvPolynomial.X
          ((List.finRange (n * n)).map fun k => ⟨k.val, by omega⟩) =
          prodMatList ((List.finRange (n * n)).map fun k =>
            evalMatPoly MvPolynomial.C (MvPolynomial.X (gridVar n (gridRow k) (gridCol k)))
              (if k.val % n + 1 = n then sumCloseMatPoly R else sumStepMatPoly R)) := by
        unfold ReadKOABP.evalLayerList
        rw [List.map_map]; congr 1
        apply List.map_congr_left; intro k _
        dsimp only [Function.comp_def, polyPnTwoPassOABP]
        simp [k.isLt, rowMajorOrder, VarOrder.id]
      have hp2 : (polyPnTwoPassOABP R n).evalLayerList MvPolynomial.C MvPolynomial.X
          ((List.finRange (n * n)).map fun k => ⟨n * n + k.val, by omega⟩) =
          prodMatList ((List.finRange (n * n)).map fun k =>
            evalMatPoly MvPolynomial.C (MvPolynomial.X (gridVar n (gridCol k) (gridRow k)))
              (if k.val % n + 1 = n then sumCloseMatPoly R else sumStepMatPoly R)) := by
        unfold ReadKOABP.evalLayerList
        rw [List.map_map]; congr 1
        apply List.map_congr_left; intro k _
        dsimp only [Function.comp_def, polyPnTwoPassOABP]
        have hnot : ¬ (n * n + k.val < n * n) := by omega
        have hmod : (n * n + k.val) % n = k.val % n := by rw [Nat.mul_add_mod]
        simp [hnot, colMajorOrder, hmod]
      rw [hp1, hp2, hpass (fun i j => MvPolynomial.X (gridVar n i j)) 1,
        hpass (fun j i => MvPolynomial.X (gridVar n i j)) _]
      simp only [polyPn, rowSum, colSum, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, mul_one, mul_zero, add_zero]
      rfl

end GridPolynomialPn

end PNP.AFSSV16ReadKOABPCore
