/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import PNP.DOS14TaylorShiftKernelCore
import PNP.DOS14ShiftEquivReductionCore
import PNP.ROABPAndEvalDimensionCore
import PNP.AFSSV16ReadKOABPCore
import PNP.AFSSV16InterleavingAndReadKPIT

/-!
# Shift-Equivalence Testing for `ROABP`s (`DOS14` §4.1 `Cor 1.8` & Distinct-Order `AFSSV16` Lift)

This module develops `ROABP`-internal shift, dual-number directional derivative, and homogeneous
component compilation, proving `DOS14` Corollary `1.8` for same-order `ROABP`s (`[DOS14-SAME-ORDER]`),
an exponential distinct-order separation (`pairEqPoly`), and a constructive `2`-pass distinct-order
extension via `AFSSV16` Theorem `5.15`:

1. **Order- and Length-Preserving `ROABP` Operators (`Section 1`):**
   - Total-degree bound `roabp_totalDegree_toMvPoly_le`: `B.maxLayerLen ≤ d + 1 → totalDegree ≤ n * d`.
   - `roabpCastOrder`, `roabpCastWidth`, `roabpPadWidth`, and `roabpShift` (`width w`, preserving
     `order` and `maxLayerLen ≤ B.maxLayerLen`, computing `shiftHom a B.toMvPoly`).
   - Dual-number block matrix `dualBlockMat` and `roabpDirDeriv` (`width 2 * w`, preserving `order`
     and `maxLayerLen ≤ B.maxLayerLen`, computing `dirDeriv a 1 B.toMvPoly`).
   - State-graded homogeneous extractor `roabpHomogComp` (`width w * (D + 1)`, preserving `order`
     and `maxLayerLen ≤ D + 1`, computing `MvPolynomial.homogeneousComponent k B.toMvPoly` over any
     commutative ring `R`).

2. **Same-Order `ROABP` Shift Equivalence (`Section 2`, `Cor 1.8`, `[DOS14-SAME-ORDER]`):**
   - `dos14_roabp_same_order_set`: under `B_f.order = B_g.order`, `CharZero F ∨ D < ringChar F`,
     and `gg20_roabp_hitting_set_spec`, `dos14BlackBoxSET` with `ggRoabpHittingSet` decides
     `shiftCoset B_f.toMvPoly B_g.toMvPoly`.

3. **Distinct-Order Separation & `2`-Pass `AFSSV16` Extension (`Section 3`):**
   - `pairEqInterleavedROABP`: width-`2` `ROABP` computing `pairEqPoly m F` under interleaved
     ordering `pairOrder m`, paired with `roabp_exp_width_lower_bound` (`≥ 2 ^ m` under `VarOrder.id`).
   - `twoPassLinearROABP` and `dos14_roabp_distinct_order_set`: concatenating distinct-order
     `ROABP`s into a `2`-pass varying-order `ReadKOABP` (`IsExactReadK _ 2`) extends deterministic
     black-box shift-equivalence testing via `afssv16_theorem_5_15`.
-/

set_option autoImplicit false

namespace PNP.DOS14ROABPShiftEquivTheorem

open scoped BigOperators
open Matrix
open PNP.AlgebraicNisanWigdersonHSG
open PNP.DOS14TaylorShiftKernelCore
open PNP.DOS14ShiftEquivReductionCore
open PNP.ROABPAndEvalDimension
open PNP.AFSSV16ReadKOABPCore
open PNP.AFSSV16InterleavingAndReadKPIT

section
open Classical

/-! ## Section 1: `ROABP` Degree Bounds & Order-Preserving Algebraic Operators -/

private theorem totalDegree_finset_sum_le {R : Type} [CommSemiring R] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) (d : Nat)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem homogComp_eq_zero_of_ne_loc {R : Type} [CommSemiring R] {n : Nat}
    {p : MvPolynomial (Fin n) R} {d k : Nat} (hp : p.IsHomogeneous d) (hne : d ≠ k) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  ext m; simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hdeg
  · by_contra hnz
    have hd := hp hnz
    have hsum : (Finsupp.weight (1 : Fin n → Nat) m) = m.degree := by
      rw [Finsupp.weight_apply, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ fun _ => by simp]
      exact Finset.sum_congr rfl fun j _ => by simp
    omega
  · rfl

private theorem prodMatList_cons_loc {S : Type} [CommRing S] {w : Nat}
    (M : Matrix (Fin w) (Fin w) S) (Ms : List (Matrix (Fin w) (Fin w) S)) :
    prodMatList (M :: Ms) = M * prodMatList Ms := rfl

private theorem prodMatList_nil_loc {S : Type} [CommRing S] {w : Nat} :
    prodMatList ([] : List (Matrix (Fin w) (Fin w) S)) = 1 := rfl

private theorem matrix_map_one_loc {R S : Type} [CommRing R] [CommRing S] {w : Nat} (ι : R →+* S) :
    (1 : Matrix (Fin w) (Fin w) R).map ι = 1 := by
  apply Matrix.ext; intro i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, hij]

private theorem maxLayerLen_le_of_forall {R : Type} {n w M : Nat} (B : ROABP R n w)
    (hM : ∀ k : Fin n, (B.layers k).length ≤ M) : B.maxLayerLen ≤ M := by
  unfold ROABP.maxLayerLen
  have hfold : ∀ (ks : List (Fin n)) (f : Fin n → Nat),
      (∀ k ∈ ks, f k ≤ M) → (ks.map f).foldr max 0 ≤ M := fun ks f hk => by
    induction ks with
    | nil => simp
    | cons k ks ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hk k List.mem_cons_self) (ih fun u hu => hk u (List.mem_cons_of_mem k hu))
  exact hfold (List.finRange n) (fun k => (B.layers k).length) fun k _ => hM k

private theorem totalDegree_evalMatPoly_le {R : Type} [CommRing R] {n w : Nat} (v : Fin n) :
    ∀ mp : MatPoly R w, ∀ i j : Fin w,
      ((evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp) i j).totalDegree ≤ mp.length - 1
  | [], i, j => by simp [evalMatPoly]
  | A :: As, i, j => by
      have ih := totalDegree_evalMatPoly_le v As
      simp only [evalMatPoly, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, List.length_cons,
        Nat.add_sub_cancel]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [Matrix.map_apply, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
      · cases hAs : As with
        | nil =>
            simp only [evalMatPoly, Matrix.zero_apply, mul_zero, MvPolynomial.totalDegree_zero,
              List.length_nil]
            exact Nat.zero_le _
        | cons B Bs =>
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hx : (MvPolynomial.X (R := R) v).totalDegree ≤ 1 := by
              rcases subsingleton_or_nontrivial R with hsub | hnt
              · have : MvPolynomial.X (R := R) v = 0 := Subsingleton.elim _ _; simp [this]
              · rw [MvPolynomial.totalDegree_X]
            have hih := ih i j
            rw [hAs, List.length_cons, Nat.add_sub_cancel] at hih
            exact (Nat.add_le_add hx hih).trans (by simp [List.length_cons]; omega)

private theorem totalDegree_matrix_mul_le {R : Type} [CommRing R] {n w : Nat} (d₁ d₂ : Nat)
    (M₁ M₂ : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R))
    (h₁ : ∀ i j, (M₁ i j).totalDegree ≤ d₁) (h₂ : ∀ i j, (M₂ i j).totalDegree ≤ d₂) :
    ∀ i j, ((M₁ * M₂) i j).totalDegree ≤ d₁ + d₂ := fun i j => by
  rw [Matrix.mul_apply]
  exact totalDegree_finset_sum_le Finset.univ _ (d₁ + d₂) fun k _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (h₁ i k) (h₂ k j))

private theorem totalDegree_prodMatList_le {R : Type} [CommRing R] {n w d : Nat} :
    ∀ (Ms : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R))),
      (∀ M ∈ Ms, ∀ i j, (M i j).totalDegree ≤ d) →
      ∀ i j, (prodMatList Ms i j).totalDegree ≤ Ms.length * d
  | [], _ => fun i j => by
      simp only [prodMatList_nil_loc, List.length_nil, Nat.zero_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
  | M :: Ms, hM => fun i j => by
      have ih := totalDegree_prodMatList_le Ms fun M' hM' => hM M' (List.mem_cons_of_mem M hM')
      rw [prodMatList_cons_loc]
      have hmul := totalDegree_matrix_mul_le d (Ms.length * d) M (prodMatList Ms)
        (hM M List.mem_cons_self) ih i j
      exact hmul.trans_eq (by simp [List.length_cons]; ring)

/-- Total-degree bound for an `ROABP R n w`: if every layer polynomial has length `≤ d + 1`,
then `B.toMvPoly.totalDegree ≤ n * d`. -/
theorem roabp_totalDegree_toMvPoly_le {R : Type} [CommRing R] {n w d : Nat} (B : ROABP R n w)
    (hlen : B.maxLayerLen ≤ d + 1) : B.toMvPoly.totalDegree ≤ n * d := by
  unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList
  dsimp only [dotProduct]
  refine totalDegree_finset_sum_le Finset.univ _ (n * d) fun i _ => ?_
  have hprod : ∀ i j, ((prodMatList ((List.finRange n).map fun k =>
      evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) (B.layers k))) i j).totalDegree ≤
      n * d := by
    have hM := totalDegree_prodMatList_le (n := n) (w := w) (d := d)
      ((List.finRange n).map fun k =>
        evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) (B.layers k))
      (fun M hM => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hM
        have hk := (B.layerLen_le_maxLayerLen k).trans hlen
        intro a b; exact (totalDegree_evalMatPoly_le (B.order.posToVar k) (B.layers k) a b).trans (by omega))
    simpa [List.length_map, List.length_finRange] using hM
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.add_zero]
  dsimp only [Matrix.vecMul, dotProduct]
  refine totalDegree_finset_sum_le Finset.univ _ (n * d) fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.zero_add]
  exact hprod j i

/-- Replace `B.order` by an equal variable order `hord : B.order = σ` without changing width,
layer lengths, or polynomial semantics. -/
def roabpCastOrder {R : Type} {n w : Nat} {σ : VarOrder n} (B : ROABP R n w)
    (_hord : B.order = σ) : ROABP R n w where
  order := σ
  init := B.init
  layers := B.layers
  final := B.final

/-- `roabpCastOrder` preserves `order`, `toMvPoly`, and `maxLayerLen`. -/
theorem roabpCastOrder_spec {R : Type} [CommRing R] {n w : Nat} {σ : VarOrder n}
    (B : ROABP R n w) (hord : B.order = σ) :
    (roabpCastOrder B hord).order = σ ∧ (roabpCastOrder B hord).toMvPoly = B.toMvPoly ∧
    (roabpCastOrder B hord).maxLayerLen = B.maxLayerLen := by
  cases B with
  | mk ord init layers final =>
      dsimp at hord; subst hord; exact ⟨rfl, rfl, rfl⟩

/-- Reindex an `ROABP R n w₁` across a provably equal width `hw : w₁ = w₂`. -/
def roabpCastWidth {R : Type} {n w₁ w₂ : Nat} (B : ROABP R n w₁) (hw : w₁ = w₂) : ROABP R n w₂ :=
  hw ▸ B

/-- `roabpCastWidth` preserves `order`, `toMvPoly`, and `maxLayerLen`. -/
theorem roabpCastWidth_spec {R : Type} [CommRing R] {n w₁ w₂ : Nat} (B : ROABP R n w₁) (hw : w₁ = w₂) :
    (roabpCastWidth B hw).order = B.order ∧ (roabpCastWidth B hw).toMvPoly = B.toMvPoly ∧
    (roabpCastWidth B hw).maxLayerLen = B.maxLayerLen := by
  subst hw; exact ⟨rfl, rfl, rfl⟩

private def padVec {S : Type} [Zero S] {w w' : Nat} (_hw : w ≤ w') (v : Fin w → S) : Fin w' → S :=
  fun j => if hj : j.val < w then v ⟨j.val, hj⟩ else 0

private def padMat {R : Type} [Zero R] {w w' : Nat} (_hw : w ≤ w') (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin w') (Fin w') R :=
  Matrix.of fun i j => if hi : i.val < w then if hj : j.val < w then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- Zero-pad an `ROABP R n w` to larger width `w' ≥ w`, preserving `order`, `toMvPoly`, and
`maxLayerLen`. -/
def roabpPadWidth {R : Type} [Zero R] {n w w' : Nat} (B : ROABP R n w) (hw : w ≤ w') : ROABP R n w' where
  order := B.order
  init := padVec hw B.init
  layers := fun k => (B.layers k).map (padMat hw)
  final := padVec hw B.final

private theorem sum_padVec {S : Type} [AddCommMonoid S] {w w' : Nat} (hw : w ≤ w')
    (f : Fin w' → S) (hf0 : ∀ k : Fin w', ¬ k.val < w → f k = 0) :
    (∑ k : Fin w', f k) = ∑ k : Fin w, f ⟨k.val, lt_of_lt_of_le k.isLt hw⟩ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin w')))
    (p := fun k => k.val < w) f
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin w' => ¬ k.val < w), f k = 0 :=
    Finset.sum_eq_zero fun k hk => hf0 k (Finset.mem_filter.mp hk).2
  rw [hzero, add_zero] at hsplit; rw [← hsplit]
  symm
  exact Finset.sum_bij (fun k _ => ⟨k.val, lt_of_lt_of_le k.isLt hw⟩)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private theorem padVec_map {R S : Type} [CommRing R] [CommRing S] {w w' : Nat} (hw : w ≤ w')
    (ι : R →+* S) (v : Fin w → R) :
    (fun j => ι (padVec hw v j)) = padVec hw (fun j => ι (v j)) := by
  funext j; by_cases hj : j.val < w <;> simp [padVec, hj]

private theorem evalMatPoly_padMat {R S : Type} [CommRing R] [CommRing S] {w w' : Nat} (hw : w ≤ w')
    (ι : R →+* S) (s : S) :
    ∀ mp : MatPoly R w, evalMatPoly ι s (mp.map (padMat hw)) = padMat hw (evalMatPoly ι s mp)
  | [] => by
      apply Matrix.ext; intro i j
      simp [evalMatPoly, padMat]
  | A :: As => by
      have ih := evalMatPoly_padMat hw ι s As
      simp only [List.map_cons, evalMatPoly, ih]
      apply Matrix.ext; intro i j
      by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [padMat, Matrix.map_apply, hi, hj]

private theorem vecMul_mul_loc {S : Type} [CommRing S] {w : Nat}
    (v : Fin w → S) (M₁ M₂ : Matrix (Fin w) (Fin w) S) :
    v ᵥ* (M₁ * M₂) = (v ᵥ* M₁) ᵥ* M₂ := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem padVec_vecMul_padMat {S : Type} [CommRing S] {w w' : Nat} (hw : w ≤ w')
    (v : Fin w → S) (M : Matrix (Fin w) (Fin w) S) :
    padVec hw v ᵥ* padMat hw M = padVec hw (v ᵥ* M) := by
  ext j
  by_cases hj : j.val < w
  · simp only [Matrix.vecMul, dotProduct, padVec, hj, ↓reduceDIte]
    rw [sum_padVec hw _ (fun k hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k _ => by simp [padMat, k.isLt, hj]
  · simp only [Matrix.vecMul, dotProduct, padVec, hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hk : k.val < w <;> simp [padMat, hk, hj]

private theorem padVec_vecMul_prodMatList {S : Type} [CommRing S] {w w' : Nat} (hw : w ≤ w') :
    ∀ (v : Fin w → S) (Ms : List (Matrix (Fin w) (Fin w) S)),
      padVec hw v ᵥ* prodMatList (Ms.map (padMat hw)) = padVec hw (v ᵥ* prodMatList Ms)
  | v, [] => by simp [prodMatList_nil_loc]
  | v, M :: Ms => by
      rw [List.map_cons, prodMatList_cons_loc, prodMatList_cons_loc, vecMul_mul_loc, vecMul_mul_loc,
        padVec_vecMul_padMat, padVec_vecMul_prodMatList hw (v ᵥ* M) Ms]

/-- `roabpPadWidth` preserves `order`, `toMvPoly`, and `maxLayerLen`. -/
theorem roabpPadWidth_spec {R : Type} [CommRing R] {n w w' : Nat} (B : ROABP R n w) (hw : w ≤ w') :
    (roabpPadWidth B hw).order = B.order ∧ (roabpPadWidth B hw).toMvPoly = B.toMvPoly ∧
    (roabpPadWidth B hw).maxLayerLen = B.maxLayerLen := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList roabpPadWidth
    dsimp only [dotProduct]
    have hlayer : (List.finRange n).map (fun k =>
        evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) ((B.layers k).map (padMat hw))) =
        ((List.finRange n).map (fun k =>
          evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) (B.layers k))).map (padMat hw) := by
      rw [List.map_map]; apply List.map_congr_left; intro k _
      exact evalMatPoly_padMat hw _ _ (B.layers k)
    have hinit : (fun j => MvPolynomial.C (σ := Fin n) (padVec hw B.init j)) =
        padVec hw (fun j => MvPolynomial.C (B.init j)) := padVec_map hw _ _
    have hfin : (fun j => MvPolynomial.C (σ := Fin n) (padVec hw B.final j)) =
        padVec hw (fun j => MvPolynomial.C (B.final j)) := padVec_map hw _ _
    change (fun j => MvPolynomial.C (padVec hw B.init j)) ᵥ*
        prodMatList ((List.finRange n).map fun k => evalMatPoly MvPolynomial.C
          (MvPolynomial.X (B.order.posToVar k)) ((B.layers k).map (padMat hw))) ⬝ᵥ
        (fun j => MvPolynomial.C (padVec hw B.final j)) = _
    rw [hlayer, hinit, hfin, padVec_vecMul_prodMatList]
    dsimp only [dotProduct]
    rw [sum_padVec hw _ (fun k hk => by simp only [padVec, hk, ↓reduceDIte, mul_zero])]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [padVec, k.isLt, ↓reduceDIte]
  · unfold ROABP.maxLayerLen roabpPadWidth; dsimp only
    congr 1; apply List.map_congr_left; intro k _; simp [List.length_map]

private def matPolyMulX {R : Type} [CommRing R] {w : Nat} : MatPoly R w → MatPoly R w
  | [] => []
  | A :: As => 0 :: A :: As

private theorem matPolyMulX_length_le {R : Type} [CommRing R] {w : Nat} :
    ∀ mp : MatPoly R w, (matPolyMulX mp).length ≤ mp.length + 1
  | [] => by simp [matPolyMulX]
  | _ :: _ => by simp [matPolyMulX]

private theorem evalMatPoly_matPolyMulX {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) : ∀ mp : MatPoly R w, evalMatPoly ι s (matPolyMulX mp) = s • evalMatPoly ι s mp
  | [] => by simp [matPolyMulX, evalMatPoly]
  | A :: As => by simp [matPolyMulX, evalMatPoly]

private def matPolyXAddShift {R : Type} [CommRing R] {w : Nat} (c : R) (qs : MatPoly R w) : MatPoly R w :=
  match qs with
  | [] => []
  | _ => matPolyAdd (matPolySmul c qs) (0 :: qs)

private theorem matPolyXAddShift_length_le {R : Type} [CommRing R] {w : Nat} (c : R) :
    ∀ qs : MatPoly R w, (matPolyXAddShift c qs).length ≤ qs.length + 1
  | [] => by simp [matPolyXAddShift]
  | q :: qs => by
      dsimp only [matPolyXAddShift]
      refine (matPolyAdd_length_le (matPolySmul c (q :: qs)) (0 :: q :: qs)).trans (max_le ?_ ?_)
      · simp only [matPolySmul, List.length_map, List.length_cons]; omega
      · simp only [List.length_cons]; omega

private theorem evalMatPoly_matPolyXAddShift {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (c : R) :
    ∀ qs : MatPoly R w, evalMatPoly ι s (matPolyXAddShift c qs) = (s + ι c) • evalMatPoly ι s qs
  | [] => by simp [matPolyXAddShift, evalMatPoly]
  | q :: qs => by
      simp only [matPolyXAddShift, evalMatPoly_matPolyAdd, evalMatPoly_matPolySmul]
      have h0 : evalMatPoly ι s ((0 : Matrix (Fin w) (Fin w) R) :: q :: qs) =
          s • evalMatPoly ι s (q :: qs) := by simp [evalMatPoly]
      rw [h0, add_smul, add_comm]

/-- Shift every univariate layer polynomial `M_k(X)` to `M_k(X + c)` (`c : R`). -/
def shiftMatPoly {R : Type} [CommRing R] {w : Nat} (c : R) : MatPoly R w → MatPoly R w
  | [] => []
  | A :: As => matPolyAdd [A] (matPolyXAddShift c (shiftMatPoly c As))

private theorem shiftMatPoly_length_le {R : Type} [CommRing R] {w : Nat} (c : R) :
    ∀ mp : MatPoly R w, (shiftMatPoly c mp).length ≤ mp.length
  | [] => by simp [shiftMatPoly]
  | A :: As => by
      have ih := shiftMatPoly_length_le c As
      dsimp only [shiftMatPoly]
      refine (matPolyAdd_length_le [A] (matPolyXAddShift c (shiftMatPoly c As))).trans (max_le ?_ ?_)
      · simp
      · exact (matPolyXAddShift_length_le c (shiftMatPoly c As)).trans (Nat.add_le_add_right ih 1)

private theorem evalMatPoly_shiftMatPoly {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) (c : R) :
    ∀ mp : MatPoly R w, evalMatPoly ι s (shiftMatPoly c mp) = evalMatPoly ι (s + ι c) mp
  | [] => by simp [shiftMatPoly, evalMatPoly]
  | A :: As => by
      have ih := evalMatPoly_shiftMatPoly ι s c As
      simp only [shiftMatPoly, evalMatPoly_matPolyAdd, evalMatPoly_matPolyXAddShift, ih]
      have hs : evalMatPoly ι s [A] = A.map ι := by simp [evalMatPoly]
      rw [hs]; rfl

/-- Exact coordinate shift of an `ROABP R n w` along `a : Fin n → R`, preserving `order`, width
`w`, and `maxLayerLen ≤ B.maxLayerLen`. -/
def roabpShift {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) (a : Fin n → R) : ROABP R n w where
  order := B.order
  init := B.init
  layers := fun k => shiftMatPoly (a (B.order.posToVar k)) (B.layers k)
  final := B.final

/-- Exact soundness, order preservation, and `maxLayerLen` preservation for `roabpShift`. -/
theorem roabpShift_spec {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) (a : Fin n → R) :
    (roabpShift B a).order = B.order ∧
    (roabpShift B a).toMvPoly = shiftHom a B.toMvPoly ∧
    (roabpShift B a).maxLayerLen ≤ B.maxLayerLen := by
  refine ⟨rfl, ?_, maxLayerLen_le_of_forall _ fun k =>
    (shiftMatPoly_length_le _ _).trans (B.layerLen_le_maxLayerLen k)⟩
  have hsh : shiftHom a B.toMvPoly =
      B.evalHom MvPolynomial.C (fun v => MvPolynomial.X v + MvPolynomial.C (a v)) := by
    unfold shiftHom; exact B.eval₂Hom_toMvPoly MvPolynomial.C _
  rw [hsh]; unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList roabpShift
  dsimp only; congr 2; congr 1; apply List.map_congr_left; intro k _
  exact evalMatPoly_shiftMatPoly MvPolynomial.C _ _ (B.layers k)

private noncomputable def dirDeriv1Mat {R : Type} [CommRing R] {n w : Nat} (a : Fin n → R)
    (M : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j => dirDeriv1 a (M i j)

private theorem dirDeriv1Mat_one {R : Type} [CommRing R] {n w : Nat} (a : Fin n → R) :
    dirDeriv1Mat a (1 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)) = 0 := by
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij
    simp only [dirDeriv1Mat, Matrix.of_apply, Matrix.one_apply_eq, Matrix.zero_apply]
    rw [← MvPolynomial.C_1, dirDeriv1_C]
  · simp only [dirDeriv1Mat, Matrix.of_apply, Matrix.one_apply_ne hij, Matrix.zero_apply]
    exact dirDeriv1_zero_poly a

private theorem dirDeriv1Mat_mul {R : Type} [CommRing R] {n w : Nat} (a : Fin n → R)
    (M₁ M₂ : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)) :
    dirDeriv1Mat a (M₁ * M₂) = dirDeriv1Mat a M₁ * M₂ + M₁ * dirDeriv1Mat a M₂ := by
  apply Matrix.ext; intro i j
  simp only [dirDeriv1Mat, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  have hsum : dirDeriv1 a (∑ k : Fin w, M₁ i k * M₂ k j) =
      ∑ k : Fin w, dirDeriv1 a (M₁ i k * M₂ k j) := by
    unfold dirDeriv1; simp_rw [map_sum, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [dirDeriv1_mul]

/-- Formal univariate derivative of a `MatPoly R w` (`d/dX`). -/
def derivMatPoly {R : Type} [CommRing R] {w : Nat} : MatPoly R w → MatPoly R w
  | [] => []
  | _ :: As => matPolyAdd As (matPolyMulX (derivMatPoly As))

private theorem derivMatPoly_length_le {R : Type} [CommRing R] {w : Nat} :
    ∀ mp : MatPoly R w, (derivMatPoly mp).length ≤ mp.length - 1
  | [] => by simp [derivMatPoly]
  | _ :: As => by
      cases As with
      | nil => simp [derivMatPoly, matPolyMulX, matPolyAdd]
      | cons B Bs =>
          have ih := derivMatPoly_length_le (B :: Bs)
          have hadd := matPolyAdd_length_le (B :: Bs) (matPolyMulX (derivMatPoly (B :: Bs)))
          have hmx := matPolyMulX_length_le (derivMatPoly (B :: Bs))
          simp only [derivMatPoly, List.length_cons, Nat.add_sub_cancel] at ih hadd hmx ⊢; omega

private theorem dirDeriv1Mat_evalMatPoly {R : Type} [CommRing R] {n w : Nat}
    (a : Fin n → R) (v : Fin n) :
    ∀ mp : MatPoly R w,
      dirDeriv1Mat a (evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp) =
        (MvPolynomial.C (a v) : MvPolynomial (Fin n) R) •
          evalMatPoly MvPolynomial.C (MvPolynomial.X v) (derivMatPoly mp)
  | [] => by
      apply Matrix.ext; intro i j
      simp [evalMatPoly, dirDeriv1Mat, dirDeriv1_zero_poly, derivMatPoly]
  | A :: As => by
      have ih := dirDeriv1Mat_evalMatPoly a v As
      simp only [evalMatPoly, derivMatPoly, evalMatPoly_matPolyAdd, evalMatPoly_matPolyMulX, smul_add]
      apply Matrix.ext; intro i j
      simp only [dirDeriv1Mat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply]
      rw [dirDeriv1_add, dirDeriv1_C, zero_add, dirDeriv1_mul, dirDeriv1_X]
      have hih := congrArg (fun M : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R) => M i j) ih
      simp only [dirDeriv1Mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hih
      rw [hih]; ring

private def splitVec {S : Type} {w₁ w₂ : Nat} (u : Fin w₁ → S) (v : Fin w₂ → S) : Fin (w₁ + w₂) → S :=
  fun i => if hi : i.val < w₁ then u ⟨i.val, hi⟩ else v ⟨i.val - w₁, by omega⟩

private theorem sum_split_fin_add {S : Type} [AddCommMonoid S] {w₁ w₂ : Nat} (f : Fin (w₁ + w₂) → S) :
    (∑ k : Fin (w₁ + w₂), f k) =
      (∑ k : Fin w₁, f ⟨k.val, by omega⟩) + ∑ k : Fin w₂, f ⟨w₁ + k.val, by omega⟩ := by
  rw [Fin.sum_univ_add]; rfl

private theorem splitVec_map {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat}
    (ι : R →+* S) (u : Fin w₁ → R) (v : Fin w₂ → R) :
    (fun j => ι (splitVec u v j)) = splitVec (fun i => ι (u i)) (fun i => ι (v i)) := by
  funext j; by_cases hj : j.val < w₁ <;> simp [splitVec, hj]

/-- Upper-triangular `2 × 2` dual-number block matrix `[[M, D], [0, M]]`. -/
def dualBlockMat {S : Type} [Zero S] {w : Nat} (M D : Matrix (Fin w) (Fin w) S) :
    Matrix (Fin (w + w)) (Fin (w + w)) S :=
  Matrix.of fun i j =>
    if hi : i.val < w then
      if hj : j.val < w then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else D ⟨i.val, hi⟩ ⟨j.val - w, by omega⟩
    else
      if _ : j.val < w then 0 else M ⟨i.val - w, by omega⟩ ⟨j.val - w, by omega⟩

private theorem dualBlockMat_one {S : Type} [CommRing S] {w : Nat} :
    dualBlockMat (1 : Matrix (Fin w) (Fin w) S) 0 = 1 := by
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < w <;> simp [dualBlockMat, hi]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hlti := i.isLt; have hltj := j.isLt
    by_cases hi : i.val < w <;> by_cases hj : j.val < w
    · have hneq : (⟨i.val, hi⟩ : Fin w) ≠ ⟨j.val, hj⟩ :=
        fun h : (⟨i.val, hi⟩ : Fin w) = ⟨j.val, hj⟩ => hval (congrArg (@Fin.val w) h)
      simp [dualBlockMat, hi, hj, hij, Matrix.one_apply_ne hneq]
    · simp [dualBlockMat, hi, hj, hij]
    · simp [dualBlockMat, hi, hj, hij]
    · have hneq : (⟨i.val - w, by omega⟩ : Fin w) ≠ ⟨j.val - w, by omega⟩ :=
        fun h => hval (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [dualBlockMat, hi, hj, hij, Matrix.one_apply_ne hneq]

private theorem dualBlockMat_mul {S : Type} [CommRing S] {w : Nat}
    (M₁ D₁ M₂ D₂ : Matrix (Fin w) (Fin w) S) :
    dualBlockMat M₁ D₁ * dualBlockMat M₂ D₂ = dualBlockMat (M₁ * M₂) (M₁ * D₂ + D₁ * M₂) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, sum_split_fin_add]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w
  · simp only [dualBlockMat, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
    have h1 : (∑ k : Fin w,
        (if hk : k.val < w then M₁ ⟨i.val, hi⟩ ⟨k.val, hk⟩ else D₁ ⟨i.val, hi⟩ ⟨k.val - w, by omega⟩) *
        (if hk : k.val < w then M₂ ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0)) =
        ∑ k : Fin w, M₁ ⟨i.val, hi⟩ k * M₂ k ⟨j.val, hj⟩ :=
      Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w,
        (if hk : w + k.val < w then M₁ ⟨i.val, hi⟩ ⟨w + k.val, hk⟩
          else D₁ ⟨i.val, hi⟩ ⟨w + k.val - w, by omega⟩) *
        (if hk : w + k.val < w then M₂ ⟨w + k.val, hk⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [show ¬ w + k.val < w by omega]
    rw [h1, h2, add_zero]
  · simp only [dualBlockMat, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    have h1 : (∑ k : Fin w,
        (if hk : k.val < w then M₁ ⟨i.val, hi⟩ ⟨k.val, hk⟩ else D₁ ⟨i.val, hi⟩ ⟨k.val - w, by omega⟩) *
        (if hk : k.val < w then D₂ ⟨k.val, hk⟩ ⟨j.val - w, by omega⟩
          else M₂ ⟨k.val - w, by omega⟩ ⟨j.val - w, by omega⟩)) =
        ∑ k : Fin w, M₁ ⟨i.val, hi⟩ k * D₂ k ⟨j.val - w, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w,
        (if hk : w + k.val < w then M₁ ⟨i.val, hi⟩ ⟨w + k.val, hk⟩
          else D₁ ⟨i.val, hi⟩ ⟨w + k.val - w, by omega⟩) *
        (if hk : w + k.val < w then D₂ ⟨w + k.val, hk⟩ ⟨j.val - w, by omega⟩
          else M₂ ⟨w + k.val - w, by omega⟩ ⟨j.val - w, by omega⟩)) =
        ∑ k : Fin w, D₁ ⟨i.val, hi⟩ k * M₂ k ⟨j.val - w, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        simp [show ¬ w + k.val < w by omega, show w + k.val - w = k.val by omega]
    rw [h1, h2]
  · simp only [dualBlockMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
    have h1 : (∑ k : Fin w,
        (if hk : k.val < w then 0 else M₁ ⟨i.val - w, by omega⟩ ⟨k.val - w, by omega⟩) *
        (if hk : k.val < w then M₂ ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w,
        (if hk : w + k.val < w then 0 else M₁ ⟨i.val - w, by omega⟩ ⟨w + k.val - w, by omega⟩) *
        (if hk : w + k.val < w then M₂ ⟨w + k.val, hk⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [show ¬ w + k.val < w by omega]
    rw [h1, h2, add_zero]
  · simp only [dualBlockMat, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
    have h1 : (∑ k : Fin w,
        (if hk : k.val < w then 0 else M₁ ⟨i.val - w, by omega⟩ ⟨k.val - w, by omega⟩) *
        (if hk : k.val < w then D₂ ⟨k.val, hk⟩ ⟨j.val - w, by omega⟩
          else M₂ ⟨k.val - w, by omega⟩ ⟨j.val - w, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w,
        (if hk : w + k.val < w then 0 else M₁ ⟨i.val - w, by omega⟩ ⟨w + k.val - w, by omega⟩) *
        (if hk : w + k.val < w then D₂ ⟨w + k.val, hk⟩ ⟨j.val - w, by omega⟩
          else M₂ ⟨w + k.val - w, by omega⟩ ⟨j.val - w, by omega⟩)) =
        ∑ k : Fin w, M₁ ⟨i.val - w, by omega⟩ k * M₂ k ⟨j.val - w, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        simp [show ¬ w + k.val < w by omega, show w + k.val - w = k.val by omega]
    rw [h1, h2, zero_add]

private def matPolyDualBlock {R : Type} [CommRing R] {w : Nat} :
    MatPoly R w → MatPoly R w → MatPoly R (w + w)
  | [], [] => []
  | [], D :: Ds => dualBlockMat 0 D :: matPolyDualBlock [] Ds
  | M :: Ms, [] => dualBlockMat M 0 :: matPolyDualBlock Ms []
  | M :: Ms, D :: Ds => dualBlockMat M D :: matPolyDualBlock Ms Ds

private theorem matPolyDualBlock_length_le {R : Type} [CommRing R] {w : Nat} :
    ∀ Ms Ds : MatPoly R w, (matPolyDualBlock Ms Ds).length ≤ max Ms.length Ds.length
  | [], [] => by simp [matPolyDualBlock]
  | [], _ :: Ds => by have := matPolyDualBlock_length_le [] Ds; simp [matPolyDualBlock] at this ⊢; omega
  | _ :: Ms, [] => by have := matPolyDualBlock_length_le Ms []; simp [matPolyDualBlock] at this ⊢; omega
  | _ :: Ms, _ :: Ds => by
      have := matPolyDualBlock_length_le Ms Ds; simp only [matPolyDualBlock, List.length_cons] at this ⊢; omega

private theorem dualBlockMat_add {S : Type} [AddCommMonoid S] {w : Nat}
    (M₁ D₁ M₂ D₂ : Matrix (Fin w) (Fin w) S) :
    dualBlockMat M₁ D₁ + dualBlockMat M₂ D₂ = dualBlockMat (M₁ + M₂) (D₁ + D₂) := by
  apply Matrix.ext; intro i j
  by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [dualBlockMat, hi, hj]

private theorem dualBlockMat_smul {S : Type} [CommRing S] {w : Nat} (s : S)
    (M D : Matrix (Fin w) (Fin w) S) :
    s • dualBlockMat M D = dualBlockMat (s • M) (s • D) := by
  apply Matrix.ext; intro i j
  by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [dualBlockMat, hi, hj]

private theorem dualBlockMat_map {R S : Type} [CommRing R] [CommRing S] {w : Nat} (ι : R →+* S)
    (M D : Matrix (Fin w) (Fin w) R) :
    (dualBlockMat M D).map ι = dualBlockMat (M.map ι) (D.map ι) := by
  apply Matrix.ext; intro i j
  by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [dualBlockMat, hi, hj]

private theorem evalMatPoly_matPolyDualBlock {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) :
    ∀ Ms Ds : MatPoly R w,
      evalMatPoly ι s (matPolyDualBlock Ms Ds) =
        dualBlockMat (evalMatPoly ι s Ms) (evalMatPoly ι s Ds)
  | [], [] => by
      apply Matrix.ext; intro i j
      simp [matPolyDualBlock, evalMatPoly, dualBlockMat]
  | [], D :: Ds => by
      have ih := evalMatPoly_matPolyDualBlock ι s [] Ds
      simp only [matPolyDualBlock, evalMatPoly, ih, dualBlockMat_map, dualBlockMat_smul, dualBlockMat_add,
        map_zero, Matrix.map_zero, zero_add, smul_zero]
  | M :: Ms, [] => by
      have ih := evalMatPoly_matPolyDualBlock ι s Ms []
      simp only [matPolyDualBlock, evalMatPoly, ih, dualBlockMat_map, dualBlockMat_smul, dualBlockMat_add,
        map_zero, Matrix.map_zero, zero_add, smul_zero]
  | M :: Ms, D :: Ds => by
      have ih := evalMatPoly_matPolyDualBlock ι s Ms Ds
      simp only [matPolyDualBlock, evalMatPoly, ih, dualBlockMat_map, dualBlockMat_smul, dualBlockMat_add]

private theorem prodMatList_dualBlock {R : Type} [CommRing R] {n w : Nat} (a : Fin n → R) :
    ∀ Ms : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)),
      prodMatList (Ms.map fun M => dualBlockMat M (dirDeriv1Mat a M)) =
        dualBlockMat (prodMatList Ms) (dirDeriv1Mat a (prodMatList Ms))
  | [] => by
      simp only [List.map_nil, prodMatList_nil_loc, dirDeriv1Mat_one, dualBlockMat_one]
  | M :: Ms => by
      have ih := prodMatList_dualBlock a Ms
      rw [List.map_cons, prodMatList_cons_loc, prodMatList_cons_loc, ih, dualBlockMat_mul,
        dirDeriv1Mat_mul, add_comm (M * dirDeriv1Mat a (prodMatList Ms))]

/-- First directional derivative `dirDeriv a 1 B.toMvPoly` compiled directly into an `ROABP` of
width `2 * w` (`Fin (w + w)`), preserving `order` and `maxLayerLen ≤ B.maxLayerLen`. -/
def roabpDirDeriv {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) (a : Fin n → R) :
    ROABP R n (w + w) where
  order := B.order
  init := splitVec B.init 0
  layers := fun k => matPolyDualBlock (B.layers k) (matPolySmul (a (B.order.posToVar k)) (derivMatPoly (B.layers k)))
  final := splitVec 0 B.final

/-- Exact soundness, order preservation, and `maxLayerLen` bound for `roabpDirDeriv`. -/
theorem roabpDirDeriv_spec {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) (a : Fin n → R) :
    (roabpDirDeriv B a).order = B.order ∧
    (roabpDirDeriv B a).toMvPoly = dirDeriv a 1 B.toMvPoly ∧
    (roabpDirDeriv B a).maxLayerLen ≤ B.maxLayerLen := by
  refine ⟨rfl, ?_, maxLayerLen_le_of_forall _ fun k => by
    have h1 := matPolyDualBlock_length_le (B.layers k)
      (matPolySmul (a (B.order.posToVar k)) (derivMatPoly (B.layers k)))
    have h2 : (matPolySmul (a (B.order.posToVar k)) (derivMatPoly (B.layers k))).length ≤ (B.layers k).length := by
      simp only [matPolySmul, List.length_map]
      exact (derivMatPoly_length_le (B.layers k)).trans (Nat.sub_le _ 1)
    exact h1.trans (max_le (B.layerLen_le_maxLayerLen k) (h2.trans (B.layerLen_le_maxLayerLen k)))⟩
  rw [dirDeriv_one]
  unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList roabpDirDeriv
  dsimp only
  let Ms := (List.finRange n).map fun k =>
    evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k)) (B.layers k)
  have hlayer : (List.finRange n).map (fun k =>
      evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar k))
        (matPolyDualBlock (B.layers k) (matPolySmul (a (B.order.posToVar k)) (derivMatPoly (B.layers k))))) =
      Ms.map (fun M => dualBlockMat M (dirDeriv1Mat a M)) := by
    rw [List.map_map]; apply List.map_congr_left; intro k _
    dsimp only [Function.comp_def]
    rw [evalMatPoly_matPolyDualBlock, evalMatPoly_matPolySmul, dirDeriv1Mat_evalMatPoly]
  rw [hlayer, prodMatList_dualBlock a Ms]
  have hinit : (fun j => MvPolynomial.C (σ := Fin n) (splitVec B.init (0 : Fin w → R) j)) =
      splitVec (fun i => MvPolynomial.C (B.init i)) (0 : Fin w → MvPolynomial (Fin n) R) := by
    funext j; by_cases hj : j.val < w <;> simp [splitVec, hj]
  have hfin : (fun j => MvPolynomial.C (σ := Fin n) (splitVec (0 : Fin w → R) B.final j)) =
      splitVec (0 : Fin w → MvPolynomial (Fin n) R) (fun j => MvPolynomial.C (B.final j)) := by
    funext j; by_cases hj : j.val < w <;> simp [splitVec, hj]
  rw [hinit, hfin]
  have hdot : (splitVec (fun i => MvPolynomial.C (σ := Fin n) (B.init i)) 0 ᵥ*
      dualBlockMat (prodMatList Ms) (dirDeriv1Mat a (prodMatList Ms))) ⬝ᵥ
      splitVec 0 (fun j => MvPolynomial.C (B.final j)) =
      ((fun i => MvPolynomial.C (B.init i)) ᵥ* dirDeriv1Mat a (prodMatList Ms)) ⬝ᵥ
        (fun j => MvPolynomial.C (B.final j)) := by
    simp only [dotProduct, Matrix.vecMul]
    rw [sum_split_fin_add]
    rw [Finset.sum_eq_zero (fun j _ => by simp [splitVec, j.isLt]), zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ¬ (⟨w + j.val, by omega⟩ : Fin (w + w)).val < w := by dsimp; omega
    have hsplit_j : splitVec (0 : Fin w → MvPolynomial (Fin n) R)
        (fun j => MvPolynomial.C (B.final j)) ⟨w + j.val, by omega⟩ =
        MvPolynomial.C (B.final j) := by
      simp [splitVec, hj, show w + j.val - w = j.val by omega]
    rw [hsplit_j]
    congr 1
    rw [sum_split_fin_add]
    refine (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => by
        simp [dualBlockMat, splitVec, i.isLt, hj, show w + j.val - w = j.val by omega])
      (Finset.sum_eq_zero fun i _ => by
        have hi : ¬ (⟨w + i.val, by omega⟩ : Fin (w + w)).val < w := by dsimp; omega
        simp [splitVec, hi])).trans (add_zero _)
  rw [hdot]
  change (∑ j : Fin w, (∑ i : Fin w, MvPolynomial.C (B.init i) *
      dirDeriv1 a ((prodMatList Ms) i j)) * MvPolynomial.C (B.final j)) =
    dirDeriv1 a (∑ j : Fin w, (∑ i : Fin w, MvPolynomial.C (B.init i) *
      (prodMatList Ms) i j) * MvPolynomial.C (B.final j))
  symm
  have hdir_sum : ∀ (ι' : Fin w → MvPolynomial (Fin n) R),
      dirDeriv1 a (∑ k : Fin w, ι' k) = ∑ k : Fin w, dirDeriv1 a (ι' k) := fun ι' => by
    unfold dirDeriv1; simp_rw [map_sum, Finset.mul_sum]; exact Finset.sum_comm
  rw [hdir_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dirDeriv1_mul, dirDeriv1_C, mul_zero, add_zero, hdir_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by rw [dirDeriv1_mul, dirDeriv1_C, zero_mul, zero_add]

private def gradedBlockMat {S : Type} {w D : Nat}
    (G : Fin (D + 1) → Fin (D + 1) → Matrix (Fin w) (Fin w) S) :
    Matrix (Fin (w * (D + 1))) (Fin (w * (D + 1))) S :=
  Matrix.of fun r c =>
    let p := finProdFinEquiv.symm r; let q := finProdFinEquiv.symm c
    G p.2 q.2 p.1 q.1

private theorem gradedBlockMat_one {S : Type} [CommRing S] {w D : Nat} :
    gradedBlockMat (fun d₁ d₂ : Fin (D + 1) =>
      if d₁ = d₂ then (1 : Matrix (Fin w) (Fin w) S) else 0) = 1 := by
  apply Matrix.ext; intro r c
  dsimp only [gradedBlockMat, Matrix.of_apply]
  rw [Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp only [hrc, ↓reduceIte]
    have hneq : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm c :=
      fun h => hrc (finProdFinEquiv.symm.injective h)
    by_cases hd : (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm c).2
    · simp only [hd, ↓reduceIte]
      have hi : (finProdFinEquiv.symm r).1 ≠ (finProdFinEquiv.symm c).1 :=
        fun h1 => hneq (Prod.ext h1 hd)
      exact Matrix.one_apply_ne hi
    · simp only [hd, ↓reduceIte]; rfl

private theorem gradedBlockMat_mul {S : Type} [CommRing S] {w D : Nat}
    (G₁ G₂ : Fin (D + 1) → Fin (D + 1) → Matrix (Fin w) (Fin w) S) :
    gradedBlockMat G₁ * gradedBlockMat G₂ =
      gradedBlockMat (fun d₁ d₂ => ∑ d' : Fin (D + 1), G₁ d₁ d' * G₂ d' d₂) := by
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply]
  dsimp only [gradedBlockMat, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply, Matrix.mul_apply]

private def gradedStepMat {R : Type} [Zero R] {w D : Nat} (t : Nat) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin (w * (D + 1))) (Fin (w * (D + 1))) R :=
  gradedBlockMat fun d₁ d₂ => if d₁.val + t = d₂.val then A else 0

private theorem evalMatPoly_eq_sum_getD {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) :
    ∀ mp : MatPoly R w,
      evalMatPoly ι s mp = ∑ t ∈ Finset.range mp.length, (s ^ t) • (mp.getD t 0).map ι
  | [] => by simp [evalMatPoly]
  | A :: As => by
      have ih := evalMatPoly_eq_sum_getD ι s As
      simp only [evalMatPoly, List.length_cons, Finset.sum_range_succ', pow_zero, one_smul,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ]
      rw [ih, add_comm, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun t _ => by
        simp only [List.getD_eq_getElem?_getD, pow_succ', smul_smul]

private theorem homogComp_X_pow_mul_C {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (t k : Nat) (c : R) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.X v ^ t * MvPolynomial.C c) =
      if t = k then MvPolynomial.X v ^ t * MvPolynomial.C c else 0 := by
  have hhom : (MvPolynomial.X v ^ t * MvPolynomial.C c : MvPolynomial (Fin n) R).IsHomogeneous t := by
    rw [mul_comm]; exact MvPolynomial.isHomogeneous_C_mul_X_pow c v t
  by_cases htk : t = k
  · subst htk; simp only [↓reduceIte]; exact MvPolynomial.homogeneousComponent_eq_self hhom
  · simp only [htk, ↓reduceIte]; exact homogComp_eq_zero_of_ne_loc hhom htk

/-- Graded matrix polynomial for an `ROABP R n w` tracking total degree up to `D` inside width
`w * (D + 1)` with layer length `≤ D + 1`. -/
def gradedMatPoly {R : Type} [Zero R] {w : Nat} (D : Nat) (mp : MatPoly R w) :
    MatPoly R (w * (D + 1)) :=
  (List.range (min mp.length (D + 1))).map fun t => gradedStepMat t (mp.getD t 0)

private theorem gradedMatPoly_length {R : Type} [Zero R] {w : Nat} (D : Nat) (mp : MatPoly R w) :
    (gradedMatPoly D mp).length = min mp.length (D + 1) := by
  simp [gradedMatPoly]

private theorem evalMatPoly_gradedMatPoly {R : Type} [CommRing R] {n w : Nat}
    (D : Nat) (v : Fin n) (mp : MatPoly R w) :
    evalMatPoly MvPolynomial.C (MvPolynomial.X v) (gradedMatPoly D mp) =
      gradedBlockMat fun d₁ d₂ : Fin (D + 1) =>
        if d₁.val ≤ d₂.val then
          Matrix.of fun i j =>
            MvPolynomial.homogeneousComponent (d₂.val - d₁.val)
              ((evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp) i j)
        else 0 := by
  rw [evalMatPoly_eq_sum_getD]
  apply Matrix.ext; intro r c
  dsimp only [gradedBlockMat, Matrix.of_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hterm : ∀ t ∈ Finset.range (gradedMatPoly D mp).length,
      MvPolynomial.X v ^ t * MvPolynomial.C (((gradedMatPoly D mp).getD t 0) r c) =
      if (finProdFinEquiv.symm r).2.val + t = (finProdFinEquiv.symm c).2.val then
        MvPolynomial.X v ^ t *
          MvPolynomial.C (mp.getD t 0 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1)
      else 0 := fun t ht => by
    have hlt : t < min mp.length (D + 1) := by
      simpa only [gradedMatPoly_length] using Finset.mem_range.mp ht
    dsimp only [gradedMatPoly]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
    dsimp only [gradedStepMat, gradedBlockMat, Matrix.of_apply]
    split_ifs <;> simp [Matrix.zero_apply]
  rw [Finset.sum_congr rfl hterm, gradedMatPoly_length, evalMatPoly_eq_sum_getD]
  have hcomp_term : ∀ t ∈ Finset.range mp.length, ∀ i j : Fin w,
      MvPolynomial.homogeneousComponent ((finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val)
        (MvPolynomial.X v ^ t * MvPolynomial.C (mp.getD t 0 i j)) =
      if t = (finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val then
        MvPolynomial.X v ^ t * MvPolynomial.C (mp.getD t 0 i j)
      else 0 := fun t _ i j => homogComp_X_pow_mul_C v t _ _
  by_cases hle : (finProdFinEquiv.symm r).2.val ≤ (finProdFinEquiv.symm c).2.val
  · simp only [hle, ↓reduceIte, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, map_sum]
    rw [Finset.sum_congr rfl fun t ht => hcomp_term t ht _ _]
    by_cases ht_lt : (finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val <
        min mp.length (D + 1)
    · have hsub_lt : (finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val < mp.length :=
        lt_of_lt_of_le ht_lt (min_le_left _ _)
      have hsub_eq : (finProdFinEquiv.symm r).2.val +
          ((finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val) =
          (finProdFinEquiv.symm c).2.val := by omega
      rw [Finset.sum_eq_single ((finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val),
        Finset.sum_eq_single ((finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val)]
      · simp only [hsub_eq, ↓reduceIte]
      · intro t _ hne; simp only [hne, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr hsub_lt) hnot
      · intro t _ hne
        have hne2 : (finProdFinEquiv.symm r).2.val + t ≠ (finProdFinEquiv.symm c).2.val := by omega
        simp only [hne2, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr ht_lt) hnot
    · have hc_lt := (finProdFinEquiv.symm c).2.isLt
      have hlen_le : mp.length ≤ (finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val := by
        omega
      have h1 : ∀ t ∈ Finset.range (min mp.length (D + 1)),
          (if (finProdFinEquiv.symm r).2.val + t = (finProdFinEquiv.symm c).2.val then
            MvPolynomial.X v ^ t *
              MvPolynomial.C (mp.getD t 0 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1)
           else 0) = 0 := fun t ht => by
        have ht' := Finset.mem_range.mp ht
        have hne : (finProdFinEquiv.symm r).2.val + t ≠ (finProdFinEquiv.symm c).2.val := by omega
        simp only [hne, ↓reduceIte]
      have h2 : ∀ t ∈ Finset.range mp.length,
          (if t = (finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val then
            MvPolynomial.X v ^ t *
              MvPolynomial.C (mp.getD t 0 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1)
           else 0) = 0 := fun t ht => by
        have ht' := Finset.mem_range.mp ht
        have hne : t ≠ (finProdFinEquiv.symm c).2.val - (finProdFinEquiv.symm r).2.val := by omega
        simp only [hne, ↓reduceIte]
      rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2]
  · simp only [hle, ↓reduceIte, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun t _ => by
      have hne : (finProdFinEquiv.symm r).2.val + t ≠ (finProdFinEquiv.symm c).2.val := by omega
      simp only [hne, ↓reduceIte]

private theorem homogComp_mul_eq_range {R : Type} [CommRing R] {n : Nat}
    (d : Nat) (p q : MvPolynomial (Fin n) R) :
    MvPolynomial.homogeneousComponent d (p * q) =
      ∑ a ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent (d - a) q := by
  let N := max (p.totalDegree + 1) (max (q.totalDegree + 1) (d + 1))
  have hpN : p = ∑ a ∈ Finset.range N, MvPolynomial.homogeneousComponent a p := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun a _ hnot => ?_
    exact MvPolynomial.homogeneousComponent_eq_zero a p (by simp [Finset.mem_range] at hnot; omega)
  have hqN : q = ∑ b ∈ Finset.range N, MvPolynomial.homogeneousComponent b q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    refine Finset.sum_subset (Finset.range_mono (le_trans (le_max_left _ _) (le_max_right _ _)))
      fun b _ hnot => ?_
    exact MvPolynomial.homogeneousComponent_eq_zero b q (by simp [Finset.mem_range] at hnot; omega)
  conv_lhs => rw [hpN, hqN]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  have hterm : ∀ a ∈ Finset.range N,
      (∑ b ∈ Finset.range N,
        MvPolynomial.homogeneousComponent d
          (MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q)) =
      if a ≤ d then
        MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent (d - a) q
      else 0 := fun a _ => by
    have hsingle : ∀ b ∈ Finset.range N,
        MvPolynomial.homogeneousComponent d
          (MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q) =
        if b + a = d then
          MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q
        else 0 := fun b _ => by
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous a p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous b q)
      by_cases hba : b + a = d
      · simp only [hba, ↓reduceIte]
        exact MvPolynomial.homogeneousComponent_eq_self (by
          rw [show d = a + b by omega]; exact hhom)
      · simp only [hba, ↓reduceIte]; exact homogComp_eq_zero_of_ne_loc hhom (by omega)
    rw [Finset.sum_congr rfl hsingle]
    by_cases had : a ≤ d
    · simp only [had, ↓reduceIte]
      have hmem : d - a ∈ Finset.range N := Finset.mem_range.mpr (by
        have : d + 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
        omega)
      rw [Finset.sum_eq_single (d - a)]
      · simp only [show d - a + a = d by omega, ↓reduceIte]
      · intro b _ hne
        have hne2 : b + a ≠ d := by omega
        simp only [hne2, ↓reduceIte]
      · intro hnot; exact absurd hmem hnot
    · simp only [had, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ => by
        have hne2 : b + a ≠ d := by omega
        simp only [hne2, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.range (d + 1) = (Finset.range N).filter (fun a => a ≤ d) := by
    ext a; simp only [Finset.mem_range, Finset.mem_filter]
    have hdn : d + 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hsub]

private theorem prodMatList_gradedBlock {R : Type} [CommRing R] {n w D : Nat} :
    ∀ Ms : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R)),
      prodMatList (Ms.map fun M => gradedBlockMat fun d₁ d₂ : Fin (D + 1) =>
        if d₁.val ≤ d₂.val then
          Matrix.of fun i j => MvPolynomial.homogeneousComponent (d₂.val - d₁.val) (M i j)
        else 0) =
      gradedBlockMat fun d₁ d₂ : Fin (D + 1) =>
        if d₁.val ≤ d₂.val then
          Matrix.of fun i j =>
            MvPolynomial.homogeneousComponent (d₂.val - d₁.val) ((prodMatList Ms) i j)
        else 0
  | [] => by
      simp only [List.map_nil, prodMatList_nil_loc, ← gradedBlockMat_one]
      congr 1; funext d₁ d₂
      by_cases hle : d₁.val ≤ d₂.val
      · simp only [hle, ↓reduceIte]
        by_cases hd : d₁ = d₂
        · subst hd; simp only [↓reduceIte, Nat.sub_self]
          apply Matrix.ext; intro i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.of_apply, Matrix.one_apply_eq, ← MvPolynomial.C_1]
            exact (MvPolynomial.homogeneousComponent_eq_self
              (MvPolynomial.isHomogeneous_C (σ := Fin n) (1 : R))).symm
          · simp [Matrix.one_apply_ne hij]
        · have hne : d₂.val - d₁.val ≠ 0 := by intro h; exact hd (Fin.ext (by omega))
          simp only [hd, ↓reduceIte]
          apply Matrix.ext; intro i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.of_apply, Matrix.one_apply_eq, Matrix.zero_apply, ← MvPolynomial.C_1]
            exact (homogComp_eq_zero_of_ne_loc
              (MvPolynomial.isHomogeneous_C (σ := Fin n) (1 : R)) hne.symm).symm
          · simp [Matrix.one_apply_ne hij]
      · simp only [hle, ↓reduceIte, show d₁ ≠ d₂ from fun hd => hle (by subst hd; exact le_refl _)]
  | M :: Ms => by
      have ih := prodMatList_gradedBlock (D := D) Ms
      rw [List.map_cons, prodMatList_cons_loc, prodMatList_cons_loc, ih, gradedBlockMat_mul]
      congr 1; funext d₁ d₂
      by_cases hle : d₁.val ≤ d₂.val
      · simp only [hle, ↓reduceIte]; apply Matrix.ext; intro i j
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
        have hsum_d' : ∀ d' : Fin (D + 1),
            (∑ m : Fin w,
              (if d₁.val ≤ d'.val then
                Matrix.of (fun i' j' => MvPolynomial.homogeneousComponent (d'.val - d₁.val) (M i' j'))
                else 0) i m *
              (if d'.val ≤ d₂.val then
                Matrix.of (fun i' j' =>
                  MvPolynomial.homogeneousComponent (d₂.val - d'.val) ((prodMatList Ms) i' j'))
                else 0) m j) =
            if d₁.val ≤ d'.val ∧ d'.val ≤ d₂.val then
              ∑ m : Fin w, MvPolynomial.homogeneousComponent (d'.val - d₁.val) (M i m) *
                MvPolynomial.homogeneousComponent (d₂.val - d'.val) ((prodMatList Ms) m j)
            else 0 := fun d' => by
          by_cases h1 : d₁.val ≤ d'.val <;> by_cases h2 : d'.val ≤ d₂.val <;> simp [h1, h2]
        simp_rw [hsum_d']
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, map_sum]
        have hmul_c : ∀ m : Fin w,
            MvPolynomial.homogeneousComponent (d₂.val - d₁.val) (M i m * (prodMatList Ms) m j) =
            ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D + 1) => d₁.val ≤ d'.val ∧ d'.val ≤ d₂.val),
              MvPolynomial.homogeneousComponent (d'.val - d₁.val) (M i m) *
                MvPolynomial.homogeneousComponent (d₂.val - d'.val) ((prodMatList Ms) m j) := fun m => by
          rw [homogComp_mul_eq_range]
          refine Finset.sum_bij (fun a ha =>
            ⟨d₁.val + a, by have ha' := Finset.mem_range.mp ha; have := d₂.isLt; omega⟩)
            (fun a ha => by have ha' := Finset.mem_range.mp ha; simp only [Finset.mem_filter,
              Finset.mem_univ, true_and]; omega)
            (fun a₁ _ a₂ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun d' hd' => by
              have hmem := (Finset.mem_filter.mp hd').2
              exact ⟨d'.val - d₁.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
            (fun a ha => by
              have ha' := Finset.mem_range.mp ha; dsimp only
              rw [show d₁.val + a - d₁.val = a by omega,
                show d₂.val - (d₁.val + a) = d₂.val - d₁.val - a by omega])
        simp_rw [hmul_c]
        exact Finset.sum_comm
      · simp only [hle, ↓reduceIte]; apply Matrix.ext; intro i j
        simp only [Matrix.sum_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun d' _ => by
          by_cases h1 : d₁.val ≤ d'.val
          · have h2 : ¬ d'.val ≤ d₂.val := by omega
            simp [h1, h2]
          · simp [h1]

/-- Compile the homogeneous component `MvPolynomial.homogeneousComponent k B.toMvPoly` directly into
an `ROABP R n (w * (D + 1))` preserving `B.order` and `maxLayerLen ≤ D + 1`. -/
def roabpHomogComp {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) (D k : Nat) :
    ROABP R n (w * (D + 1)) where
  order := B.order
  init := fun r =>
    let p := finProdFinEquiv.symm r
    if p.2.val = 0 then B.init p.1 else 0
  layers := fun ℓ => gradedMatPoly D (B.layers ℓ)
  final := fun c =>
    let q := finProdFinEquiv.symm c
    if q.2.val = k then B.final q.1 else 0

/-- Exact soundness (`k ≤ D`), order preservation, and `maxLayerLen ≤ min B.maxLayerLen (D + 1)`
for `roabpHomogComp`. -/
theorem roabpHomogComp_spec {R : Type} [CommRing R] {n w : Nat} (B : ROABP R n w) {D k : Nat}
    (hk : k ≤ D) :
    (roabpHomogComp B D k).order = B.order ∧
    (roabpHomogComp B D k).toMvPoly = MvPolynomial.homogeneousComponent k B.toMvPoly ∧
    (roabpHomogComp B D k).maxLayerLen ≤ min B.maxLayerLen (D + 1) := by
  refine ⟨rfl, ?_, maxLayerLen_le_of_forall _ fun ℓ => by
    simp only [roabpHomogComp, gradedMatPoly_length]
    exact min_le_min (B.layerLen_le_maxLayerLen ℓ) (le_refl _)⟩
  unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList roabpHomogComp
  dsimp only [dotProduct]
  let Ms := (List.finRange n).map fun ℓ =>
    evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar ℓ)) (B.layers ℓ)
  have hlayer : (List.finRange n).map (fun ℓ =>
      evalMatPoly MvPolynomial.C (MvPolynomial.X (B.order.posToVar ℓ)) (gradedMatPoly D (B.layers ℓ))) =
      Ms.map (fun M => gradedBlockMat fun d₁ d₂ : Fin (D + 1) =>
        if d₁.val ≤ d₂.val then
          Matrix.of fun i j => MvPolynomial.homogeneousComponent (d₂.val - d₁.val) (M i j)
        else 0) := by
    rw [List.map_map]; apply List.map_congr_left; intro ℓ _
    exact evalMatPoly_gradedMatPoly D (B.order.posToVar ℓ) (B.layers ℓ)
  rw [hlayer, prodMatList_gradedBlock Ms]
  generalize prodMatList Ms = Mprod
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  have houter : ∀ d₂ : Fin (D + 1),
      (∑ j : Fin w,
        ((fun r => MvPolynomial.C (σ := Fin n) (if (finProdFinEquiv.symm r).2.val = 0 then
            B.init (finProdFinEquiv.symm r).1 else 0)) ᵥ*
          gradedBlockMat (fun a b : Fin (D + 1) =>
            if a.val ≤ b.val then Matrix.of fun x y =>
              MvPolynomial.homogeneousComponent (b.val - a.val) (Mprod x y) else 0))
          (finProdFinEquiv (j, d₂)) *
        MvPolynomial.C (if (finProdFinEquiv.symm (finProdFinEquiv (j, d₂))).2.val = k then
          B.final (finProdFinEquiv.symm (finProdFinEquiv (j, d₂))).1 else 0)) =
      if d₂.val = k then
        ∑ j : Fin w, (∑ i : Fin w, MvPolynomial.C (B.init i) *
          MvPolynomial.homogeneousComponent k (Mprod i j)) *
            MvPolynomial.C (B.final j)
      else 0 := fun d₂ => by
    simp only [Equiv.symm_apply_apply]
    by_cases hdk : d₂.val = k
    · simp only [hdk, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => congrArg (· * MvPolynomial.C (B.final j)) ?_
      dsimp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ d₁ : Fin (D + 1),
          (∑ i : Fin w,
            MvPolynomial.C (if (finProdFinEquiv.symm (finProdFinEquiv (i, d₁))).2.val = 0 then
              B.init (finProdFinEquiv.symm (finProdFinEquiv (i, d₁))).1 else 0) *
            gradedBlockMat (fun a b : Fin (D + 1) =>
              if a.val ≤ b.val then Matrix.of fun x y =>
                MvPolynomial.homogeneousComponent (b.val - a.val) (Mprod x y) else 0)
              (finProdFinEquiv (i, d₁)) (finProdFinEquiv (j, d₂))) =
          if d₁.val = 0 then
            ∑ i : Fin w, MvPolynomial.C (B.init i) *
              MvPolynomial.homogeneousComponent k (Mprod i j)
          else 0 := fun d₁ => by
        simp only [Equiv.symm_apply_apply, gradedBlockMat, Matrix.of_apply]
        by_cases hd0 : d₁.val = 0
        · simp only [hd0, hdk, Nat.zero_le, ↓reduceIte, Matrix.of_apply, Nat.sub_zero]
        · simp only [hd0, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
      simp_rw [hinner]
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ D⟩]
      · simp
      · intro d₁ _ hne; have hval : d₁.val ≠ 0 := fun h => hne (Fin.ext h); simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hdk, ↓reduceIte, map_zero, mul_zero, Finset.sum_const_zero]
  simp_rw [houter]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · simp only [↓reduceIte, Matrix.vecMul, dotProduct]
    have hsmul : ∀ (c : R) (p : MvPolynomial (Fin n) R), MvPolynomial.C c * p = c • p :=
      fun c p => (MvPolynomial.smul_eq_C_mul p c).symm
    have hcomm : ∀ j : Fin w,
        (∑ i : Fin w, MvPolynomial.C (B.init i) *
          MvPolynomial.homogeneousComponent k (Mprod i j)) * MvPolynomial.C (B.final j) =
        MvPolynomial.C (B.final j) *
          ∑ i : Fin w, MvPolynomial.C (B.init i) *
            MvPolynomial.homogeneousComponent k (Mprod i j) := fun j => mul_comm _ _
    simp_rw [hcomm, hsmul]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm _ (MvPolynomial.C (B.final j)), hsmul, map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hsmul]
  · intro d₂ _ hne; have hval : d₂.val ≠ k := fun h => hne (Fin.ext h); simp [hval]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-! ## Section 2: Same-Order `ROABP` Shift Equivalence (`DOS14` §4.1 `Cor 1.8`) -/

private theorem dirDerivHomog_eq_sum_single_loc {R : Type} [CommRing R] {n : Nat}
    (u : Fin n → R) (m : Nat) (f : MvPolynomial (Fin n) R) :
    dirDerivHomog u 1 m f =
      ∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => R) t 1) 1 m f := by
  unfold dirDerivHomog
  simp only [dirDeriv_one, dirDeriv1, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, MvPolynomial.C_1, one_mul]
  · intro s _ hne; rw [Pi.single_eq_of_ne hne, map_zero, zero_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ t) hnot

private theorem homogComp_zero_eq_C_loc {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.homogeneousComponent 0 p = MvPolynomial.C (p.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_nz : m.degree ≠ 0 := by
      intro hdeg
      apply hm; ext x
      have hx_le : m x ≤ m.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      rw [hdeg] at hx_le
      simpa using hx_le
    simp [Ne.symm hm, hm_nz]

private theorem dirDerivHomog_eq_homog_dirDeriv1 {R : Type} [CommRing R] {n : Nat}
    (u : Fin n → R) (i : Nat) (p : MvPolynomial (Fin n) R) :
    dirDerivHomog u 1 (i + 1) p = MvPolynomial.homogeneousComponent i (dirDeriv u 1 p) := by
  unfold dirDerivHomog; rw [dirDeriv_one, dirDeriv_one]
  have hp : p = ∑ j ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent j p :=
    (MvPolynomial.sum_homogeneousComponent p).symm
  have hrhs : dirDeriv1 u p = ∑ j ∈ Finset.range (p.totalDegree + 1),
      dirDeriv1 u (MvPolynomial.homogeneousComponent j p) := by
    conv_lhs => rw [hp]
    unfold dirDeriv1; simp_rw [map_sum, Finset.mul_sum]; exact Finset.sum_comm
  rw [hrhs, map_sum]
  have hterm : ∀ j ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent i (dirDeriv1 u (MvPolynomial.homogeneousComponent j p)) =
        if j = i + 1 then dirDeriv1 u (MvPolynomial.homogeneousComponent (i + 1) p) else 0 := fun j _ => by
    have hj := (dirDeriv_isHomogeneous u 1 j (MvPolynomial.homogeneousComponent_isHomogeneous j p)).1
    rw [dirDeriv_one] at hj
    by_cases hjeq : j = i + 1
    · subst hjeq; simp only [↓reduceIte, Nat.add_sub_cancel] at hj ⊢
      exact MvPolynomial.homogeneousComponent_eq_self hj
    · simp only [hjeq, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0; rw [homogComp_zero_eq_C_loc p, dirDeriv1_C, map_zero]
      · exact homogComp_eq_zero_of_ne_loc hj (by omega)
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : i + 1 ≤ p.totalDegree
  · rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hlt : p.totalDegree < i + 1 := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero (i + 1) p hlt, dirDeriv1_zero_poly]
    symm
    exact Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj; simp [show j ≠ i + 1 by omega]

private theorem roabp_scale_order {R : Type} [CommRing R] {n w : Nat} (c : R) (B : ROABP R n w) :
    (B.scale c).order = B.order := rfl

private theorem roabp_add_order {R : Type} [CommRing R] {n w₁ w₂ : Nat}
    (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) (hord : B₁.order = B₂.order) :
    (B₁.add B₂ hord).order = B₁.order := rfl

private theorem roabp_scale_maxLayerLen {R : Type} [CommRing R] {n w : Nat} (c : R) (B : ROABP R n w) :
    (B.scale c).maxLayerLen = B.maxLayerLen := by
  unfold ROABP.maxLayerLen ROABP.scale; simp

/-- **`Corollary 1.8` (`DOS14` §4.1, `[DOS14-SAME-ORDER]`):**
When `B_f, B_g : ROABP F n w` share the exact same variable ordering `B_f.order = B_g.order`,
`CharZero F ∨ D < ringChar F`, and `EvalPts.card > ggMaxDeg n (4 * w * (D + 1)) D`, running
`dos14BlackBoxSET` with `ggRoabpHittingSet` deterministically decides `shiftCoset B_f.toMvPoly
B_g.toMvPoly` in quasi-polynomial time. -/
theorem dos14_roabp_same_order_set {F : Type} [Field F] [DecidableEq F] {n w D : Nat}
    (B_f B_g : ROABP F n w) (hord : B_f.order = B_g.order)
    (hchar : CharZero F ∨ D < ringChar F)
    (hf_deg : B_f.toMvPoly.totalDegree ≤ D) (hg_deg : B_g.toMvPoly.totalDegree ≤ D)
    (EvalPts : Finset F) (hEval : ggMaxDeg n (4 * w * (D + 1)) D < EvalPts.card) :
    let nodes := natCastNodes F D
    let H := (ggRoabpHittingSet n (4 * w * (D + 1)) D EvalPts).toList
    (∀ a, dos14BlackBoxSET B_f.eval B_g.eval D nodes H = some a →
      a ∈ shiftCoset B_f.toMvPoly B_g.toMvPoly) ∧
    (dos14BlackBoxSET B_f.eval B_g.eval D nodes H = none →
      shiftCoset B_f.toMvPoly B_g.toMvPoly = ∅) := by
  intro nodes H
  have hinj := natCastNodes_inj_of_charGuard (F := F) hchar
  have hev_f : ∀ y, B_f.eval y = MvPolynomial.eval y B_f.toMvPoly := fun y =>
    (ROABP.eval₂Hom_toMvPoly (RingHom.id F) B_f y).symm
  have hev_g : ∀ y, B_g.eval y = MvPolynomial.eval y B_g.toMvPoly := fun y =>
    (ROABP.eval₂Hom_toMvPoly (RingHom.id F) B_g y).symm
  have hcast : ∀ R : ROABP F n (4 * w * (D + 1)), R.maxLayerLen ≤ D + 1 →
      (∀ x ∈ H, MvPolynomial.eval x R.toMvPoly = 0) → R.toMvPoly = 0 := by
    intro R hlen hx
    by_contra hnz
    obtain ⟨a, ha_mem, ha_nz⟩ := gg20_roabp_hitting_set_spec EvalPts hEval R hlen hnz
    exact ha_nz (hx a (Finset.mem_toList.mpr ha_mem))
  have hle_w : w * (D + 1) + w * (D + 1) ≤ 4 * w * (D + 1) := by
    have h4 : 4 * w * (D + 1) = (w * (D + 1) + w * (D + 1)) + (w * (D + 1) + w * (D + 1)) := by ring
    omega
  refine dos14_blackbox_set_iff hchar hev_f hev_g hinj hf_deg hg_deg ?_ ?_
  · intro hx
    let Cf := roabpHomogComp B_f D D
    let Cg0 := roabpCastOrder (roabpHomogComp B_g D D) hord.symm
    let Cg := Cg0.scale (-1)
    have hCf := roabpHomogComp_spec B_f (D := D) (le_refl D)
    have hCg_h := roabpHomogComp_spec B_g (D := D) (le_refl D)
    have hCg_cast := roabpCastOrder_spec (roabpHomogComp B_g D D) hord.symm
    have hord_fg : Cf.order = Cg.order := by
      rw [hCf.1, roabp_scale_order, hCg_cast.1]
    let Cdiff := Cf.add Cg hord_fg
    let R := roabpPadWidth Cdiff hle_w
    have hR_pad := roabpPadWidth_spec Cdiff hle_w
    have hR_mv : R.toMvPoly =
        MvPolynomial.homogeneousComponent D B_f.toMvPoly -
          MvPolynomial.homogeneousComponent D B_g.toMvPoly := by
      rw [hR_pad.2.1]; unfold Cdiff ROABP.toMvPoly
      rw [ROABP.evalHom_add, ROABP.evalHom_scale]
      change Cf.toMvPoly + MvPolynomial.C (-1 : F) * Cg0.toMvPoly = _
      rw [hCf.2.1, hCg_cast.2.1, hCg_h.2.1, ← MvPolynomial.smul_eq_C_mul]
      simp only [neg_one_smul]; abel
    have hR_len : R.maxLayerLen ≤ D + 1 := by
      rw [hR_pad.2.2]
      refine (ROABP.maxLayerLen_add_le Cf Cg hord_fg).trans (max_le ?_ ?_)
      · exact hCf.2.2.trans (min_le_right _ _)
      · rw [roabp_scale_maxLayerLen, hCg_cast.2.2]
        exact hCg_h.2.2.trans (min_le_right _ _)
    rw [← hR_mv] at hx ⊢
    exact hcast R hR_len hx
  · intro k hk1 hkD a _hm i _hi1 hiD u hx
    let Fsh := roabpShift B_f a
    let Fd := roabpDirDeriv Fsh u
    let B₁ := roabpHomogComp Fd D i
    let B₂ := roabpHomogComp Fsh D i
    let B₃0 := roabpCastOrder (roabpHomogComp B_g D i) hord.symm
    let B₃ := B₃0.scale (-1)
    have hFsh := roabpShift_spec B_f a
    have hFd := roabpDirDeriv_spec Fsh u
    have hB₁ := roabpHomogComp_spec Fd (D := D) (le_of_lt hiD)
    have hB₂ := roabpHomogComp_spec Fsh (D := D) (le_of_lt hiD)
    have hB₃_h := roabpHomogComp_spec B_g (D := D) (le_of_lt hiD)
    have hB₃_cast := roabpCastOrder_spec (roabpHomogComp B_g D i) hord.symm
    have hord₂₃ : B₂.order = B₃.order := by
      rw [hB₂.1, hFsh.1, roabp_scale_order, hB₃_cast.1]
    let B₂₃ := B₂.add B₃ hord₂₃
    have hord₁₂₃ : B₁.order = B₂₃.order := by
      rw [hB₁.1, hFd.1, hFsh.1, roabp_add_order, hB₂.1, hFsh.1]
    let Csum := B₁.add B₂₃ hord₁₂₃
    have hw_eq : (w + w) * (D + 1) + (w * (D + 1) + w * (D + 1)) = 4 * w * (D + 1) := by ring
    let R := roabpCastWidth Csum hw_eq
    have hR_w := roabpCastWidth_spec Csum hw_eq
    have hR_mv : R.toMvPoly =
        (∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
          1 (i + 1) (shiftHom a B_f.toMvPoly)) -
        (MvPolynomial.homogeneousComponent i B_g.toMvPoly -
          MvPolynomial.homogeneousComponent i (shiftHom a B_f.toMvPoly)) := by
      rw [hR_w.2.1]; conv_lhs => unfold Csum B₂₃ ROABP.toMvPoly
      rw [ROABP.evalHom_add, ROABP.evalHom_add, ROABP.evalHom_scale]
      change B₁.toMvPoly + (B₂.toMvPoly + MvPolynomial.C (-1 : F) * B₃0.toMvPoly) = _
      rw [hB₁.2.1, hFd.2.1, hFsh.2.1, hB₂.2.1, hFsh.2.1, hB₃_cast.2.1, hB₃_h.2.1,
        ← MvPolynomial.smul_eq_C_mul]
      rw [← dirDerivHomog_eq_homog_dirDeriv1,
        dirDerivHomog_eq_sum_single_loc u (i + 1) (shiftHom a B_f.toMvPoly)]
      simp only [neg_one_smul]; abel
    have hR_len : R.maxLayerLen ≤ D + 1 := by
      rw [hR_w.2.2]
      refine (ROABP.maxLayerLen_add_le B₁ B₂₃ hord₁₂₃).trans
        (max_le (hB₁.2.2.trans (min_le_right _ _)) ?_)
      refine (ROABP.maxLayerLen_add_le B₂ B₃ hord₂₃).trans
        (max_le (hB₂.2.2.trans (min_le_right _ _)) ?_)
      rw [roabp_scale_maxLayerLen, hB₃_cast.2.2]; exact hB₃_h.2.2.trans (min_le_right _ _)
    rw [← hR_mv] at hx ⊢
    exact hcast R hR_len hx

/-- Quasi-polynomial cardinality bound on the `GG20` hitting set used in `dos14_roabp_same_order_set`. -/
theorem dos14_roabp_same_order_hsg_card_le {F : Type} [Field F] [DecidableEq F]
    (n w D : Nat) (EvalPts : Finset F) :
    (ggRoabpHittingSet n (4 * w * (D + 1)) D EvalPts).card ≤
      (ggPrimeBound n (4 * w * (D + 1)) D).primesLE.card ^ ggDepth n * EvalPts.card :=
  card_ggRoabpHittingSet_le n (4 * w * (D + 1)) D EvalPts

/-! ## Section 3: Distinct-Order Separation (`pairEqPoly`) & `2`-Pass `AFSSV16` Lift -/

/-- Interleaved variable ordering for `pairEqPoly m`: places `x_i` (`i`) and `y_i` (`m + i`) at
adjacent layers `2 * i` and `2 * i + 1`. -/
def pairOrder (m : Nat) : VarOrder (2 * m) where
  posToVar := fun k =>
    if hk : k.val % 2 = 0 then ⟨k.val / 2, by have := k.isLt; omega⟩
    else ⟨m + k.val / 2, by have := k.isLt; omega⟩
  varToPos := fun v =>
    if hv : v.val < m then ⟨2 * v.val, by have := v.isLt; omega⟩
    else ⟨2 * (v.val - m) + 1, by have := v.isLt; omega⟩
  left_inv := fun k => by
    have hklt := k.isLt
    by_cases hk : k.val % 2 = 0
    · have hlt : k.val / 2 < m := by omega
      simp only [hk, hlt, ↓reduceDIte]
      ext; simp only; omega
    · have hge : ¬ m + k.val / 2 < m := by omega
      simp only [hk, hge, ↓reduceDIte]
      ext; simp only; omega
  right_inv := fun v => by
    have hvlt := v.isLt
    by_cases hv : v.val < m
    · have hmod : (2 * v.val) % 2 = 0 := by omega
      simp only [hv, hmod, ↓reduceDIte]
      ext; simp only; omega
    · have hmod : ¬ (2 * (v.val - m) + 1) % 2 = 0 := by omega
      simp only [hv, hmod, ↓reduceDIte]
      ext; simp only; omega

/-- Explicit width-`2` `ROABP` under `pairOrder m` computing `pairEqPoly m R` with `maxLayerLen ≤ 2`. -/
def pairEqInterleavedROABP (m : Nat) (R : Type) [CommRing R] : ROABP R (2 * m) 2 where
  order := pairOrder m
  init := ![1, 0]
  layers := fun k =>
    if k.val % 2 = 0 then [!![1, 0; 0, 0], !![0, 1; 0, 0]]
    else [!![1, 0; 0, 0], !![0, 0; 1, 0]]
  final := ![1, 0]

private theorem finRange_two_mul_take {m k : Nat} (hk : k + 1 ≤ m) :
    (List.finRange (2 * m)).take (2 * (k + 1)) =
      (List.finRange (2 * m)).take (2 * k) ++
        [⟨2 * k, by omega⟩, ⟨2 * k + 1, by omega⟩] := by
  have hl : ((List.finRange (2 * m)).take (2 * k)).length = 2 * k := by
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (by omega)]
  apply List.ext_getElem
  · simp [List.length_take, List.length_finRange, Nat.min_eq_left (by omega : 2 * (k + 1) ≤ 2 * m),
      Nat.min_eq_left (by omega : 2 * k ≤ 2 * m)]; omega
  · intro i hi1 hi2
    by_cases hlt : i < 2 * k
    · have hlt' : i < ((List.finRange (2 * m)).take (2 * k)).length := by rw [hl]; exact hlt
      rw [List.getElem_append_left hlt']
      apply Fin.ext
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    · rw [List.getElem_append_right (by omega)]
      have hi_le : i < 2 * (k + 1) := by
        simp only [List.length_take, List.length_finRange, Nat.min_eq_left (by omega : 2 * (k + 1) ≤ 2 * m)] at hi1
        exact hi1
      apply Fin.ext
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast, hl]
      rcases (show i = 2 * k ∨ i = 2 * k + 1 by omega) with rfl | rfl <;> simp

/-- `pairEqInterleavedROABP m R` has `maxLayerLen ≤ 2` and computes `pairEqPoly m R`. -/
theorem pairEqInterleavedROABP_spec (m : Nat) (R : Type) [CommRing R] :
    (pairEqInterleavedROABP m R).order = pairOrder m ∧
    (pairEqInterleavedROABP m R).toMvPoly = pairEqPoly m R ∧
    (pairEqInterleavedROABP m R).maxLayerLen ≤ 2 := by
  refine ⟨rfl, ?_, maxLayerLen_le_of_forall _ fun k => by
    dsimp [pairEqInterleavedROABP]; split_ifs <;> simp⟩
  have hprefix : ∀ k ≤ m,
      let M := prodMatList (((List.finRange (2 * m)).take (2 * k)).map fun pos =>
        evalMatPoly MvPolynomial.C (MvPolynomial.X ((pairOrder m).posToVar pos))
          ((pairEqInterleavedROABP m R).layers pos))
      M 0 0 = ∏ j ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
          (1 + MvPolynomial.X ⟨j.val, by omega⟩ * MvPolynomial.X ⟨m + j.val, by omega⟩) ∧
      M 0 1 = 0 := by
    intro k; induction k with
    | zero =>
        intro _; simp only [Nat.mul_zero, List.take_zero, List.map_nil, prodMatList_nil_loc]
        have heq : Finset.univ.filter (fun i : Fin m => i.val < 0) = ∅ := by ext; simp
        rw [heq, Finset.prod_empty]; simp
    | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        dsimp only
        rw [finRange_two_mul_take hk, List.map_append, prodMatList_append]
        simp only [List.map_cons, List.map_nil, prodMatList_cons_loc, prodMatList_nil_loc, mul_one]
        let E : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (2 * m)) R) :=
          !![1, MvPolynomial.X ⟨k, by omega⟩; 0, 0]
        let O : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (2 * m)) R) :=
          !![1, 0; MvPolynomial.X ⟨m + k, by omega⟩, 0]
        have heven : evalMatPoly MvPolynomial.C (MvPolynomial.X ((pairOrder m).posToVar ⟨2 * k, by omega⟩))
            ((pairEqInterleavedROABP m R).layers ⟨2 * k, by omega⟩) = E := by
          simp [pairEqInterleavedROABP, pairOrder, show 2 * k % 2 = 0 by omega,
            show (2 * k) / 2 = k by omega, E]
          apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> simp
        have hodd : evalMatPoly MvPolynomial.C (MvPolynomial.X ((pairOrder m).posToVar ⟨2 * k + 1, by omega⟩))
            ((pairEqInterleavedROABP m R).layers ⟨2 * k + 1, by omega⟩) = O := by
          simp [pairEqInterleavedROABP, pairOrder, show (2 * k + 1) % 2 = 1 by omega,
            show (2 * k + 1) / 2 = k by omega, O]
          apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> simp
        rw [heven, hodd]
        have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin m => i.val < k) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.prod_insert (by simp)]
        let Mprev := prodMatList (((List.finRange (2 * m)).take (2 * k)).map fun pos =>
          evalMatPoly MvPolynomial.C (MvPolynomial.X ((pairOrder m).posToVar pos))
            ((pairEqInterleavedROABP m R).layers pos))
        have h00 : (Mprev * (E * O)) 0 0 =
            Mprev 0 0 * (1 + MvPolynomial.X ⟨k, by omega⟩ * MvPolynomial.X ⟨m + k, by omega⟩) +
            Mprev 0 1 * 0 := by
          dsimp only [E, O]
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_add]
        have h01 : (Mprev * (E * O)) 0 1 = 0 := by
          dsimp only [E, O]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have ih1 : Mprev 0 0 = ∏ j ∈ Finset.univ.filter (fun i : Fin m => i.val < k),
            (1 + MvPolynomial.X ⟨j.val, by omega⟩ * MvPolynomial.X ⟨m + j.val, by omega⟩) := ihk.1
        change (Mprev * (E * O)) 0 0 = _ ∧ (Mprev * (E * O)) 0 1 = 0
        rw [h00, h01, mul_zero, add_zero, ih1]
        exact ⟨mul_comm _ _, rfl⟩
  have hfull := hprefix m (le_refl m)
  rw [show (List.finRange (2 * m)).take (2 * m) = List.finRange (2 * m) from
    List.take_of_length_le (by simp [List.length_finRange])] at hfull
  have hall_filt : (Finset.univ.filter fun i : Fin m => i.val < m) = Finset.univ := by
    ext i; simp
  rw [hall_filt] at hfull
  unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList
  change ((fun j => MvPolynomial.C ((pairEqInterleavedROABP m R).init j)) ᵥ*
      prodMatList ((List.finRange (2 * m)).map fun pos =>
        evalMatPoly MvPolynomial.C (MvPolynomial.X ((pairOrder m).posToVar pos))
          ((pairEqInterleavedROABP m R).layers pos))) ⬝ᵥ
      (fun j => MvPolynomial.C ((pairEqInterleavedROABP m R).final j)) = pairEqPoly m R
  simp only [pairEqInterleavedROABP, dotProduct, Matrix.vecMul, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, one_mul, zero_mul, mul_one,
    mul_zero, add_zero]
  exact hfull.1

/-- **Distinct-Order Exponential Width Separation (`[DOS14-SAME-ORDER]` Necessity):**
`pairEqPoly m F` is computed in width `2` and layer length `≤ 2` under `pairOrder m`, whereas any
`VarOrder.id (2 * m)` `ROABP` agreeing with `pairEqPoly m F` on `{0, 1}^(2m)` has width and size
`≥ 2 ^ m`. -/
theorem pairEq_distinct_order_separation {F : Type} [Field F] (m : Nat) :
    ((pairEqInterleavedROABP m F).order = pairOrder m ∧
     (pairEqInterleavedROABP m F).toMvPoly = pairEqPoly m F ∧
     (pairEqInterleavedROABP m F).maxLayerLen ≤ 2) ∧
    (∀ (w : Nat) (B : ROABP F (2 * m) w),
      B.order = VarOrder.id (2 * m) →
      (∀ a : Fin (2 * m) → Bool,
        MvPolynomial.eval (boolVec a) (pairEqPoly m F) = MvPolynomial.eval (boolVec a) B.toMvPoly) →
      2 ^ m ≤ w ∧ 2 ^ m ≤ B.size) :=
  ⟨pairEqInterleavedROABP_spec m F, fun _w B hord hagree =>
    roabp_exp_width_lower_bound B hord hagree⟩

private def blockDiagMat {S : Type} [Zero S] {w₁ w₂ : Nat}
    (M₁ : Matrix (Fin w₁) (Fin w₁) S) (M₂ : Matrix (Fin w₂) (Fin w₂) S) :
    Matrix (Fin (w₁ + w₂)) (Fin (w₁ + w₂)) S :=
  Matrix.of fun i j =>
    if hi : i.val < w₁ then
      if hj : j.val < w₁ then M₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if _ : j.val < w₁ then 0 else M₂ ⟨i.val - w₁, by omega⟩ ⟨j.val - w₁, by omega⟩

private theorem blockDiagMat_one {S : Type} [CommRing S] {w₁ w₂ : Nat} :
    blockDiagMat (1 : Matrix (Fin w₁) (Fin w₁) S) (1 : Matrix (Fin w₂) (Fin w₂) S) = 1 := by
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i.val < w₁ <;> simp [blockDiagMat, hi]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hlti := i.isLt; have hltj := j.isLt
    by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁
    · have hneq : (⟨i.val, hi⟩ : Fin w₁) ≠ ⟨j.val, hj⟩ :=
        fun h : (⟨i.val, hi⟩ : Fin w₁) = ⟨j.val, hj⟩ => hval (congrArg (@Fin.val w₁) h)
      simp [blockDiagMat, hi, hj, hij, Matrix.one_apply_ne hneq]
    · simp [blockDiagMat, hi, hj, hij]
    · simp [blockDiagMat, hi, hj, hij]
    · have hneq : (⟨i.val - w₁, by omega⟩ : Fin w₂) ≠ ⟨j.val - w₁, by omega⟩ :=
        fun h => hval (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [blockDiagMat, hi, hj, hij, Matrix.one_apply_ne hneq]

private theorem blockDiagMat_mul {S : Type} [CommRing S] {w₁ w₂ : Nat}
    (A₁ B₁ : Matrix (Fin w₁) (Fin w₁) S) (A₂ B₂ : Matrix (Fin w₂) (Fin w₂) S) :
    blockDiagMat A₁ A₂ * blockDiagMat B₁ B₂ = blockDiagMat (A₁ * B₁) (A₂ * B₂) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, sum_split_fin_add]
  by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁
  · simp only [blockDiagMat, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
    have h1 : (∑ k : Fin w₁,
        (if hk : k.val < w₁ then A₁ ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < w₁ then B₁ ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0)) =
        ∑ k : Fin w₁, A₁ ⟨i.val, hi⟩ k * B₁ k ⟨j.val, hj⟩ :=
      Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w₂,
        (if hk : w₁ + k.val < w₁ then A₁ ⟨i.val, hi⟩ ⟨w₁ + k.val, hk⟩ else 0) *
        (if hk : w₁ + k.val < w₁ then B₁ ⟨w₁ + k.val, hk⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [show ¬ w₁ + k.val < w₁ by omega]
    rw [h1, h2, add_zero]
  · simp only [blockDiagMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
    have h1 : (∑ k : Fin w₁,
        (if hk : k.val < w₁ then A₁ ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < w₁ then 0 else B₂ ⟨k.val - w₁, by omega⟩ ⟨j.val - w₁, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w₂,
        (if hk : w₁ + k.val < w₁ then A₁ ⟨i.val, hi⟩ ⟨w₁ + k.val, hk⟩ else 0) *
        (if hk : w₁ + k.val < w₁ then 0 else B₂ ⟨w₁ + k.val - w₁, by omega⟩ ⟨j.val - w₁, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [show ¬ w₁ + k.val < w₁ by omega]
    rw [h1, h2, add_zero]
  · simp only [blockDiagMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
    have h1 : (∑ k : Fin w₁,
        (if hk : k.val < w₁ then 0 else A₂ ⟨i.val - w₁, by omega⟩ ⟨k.val - w₁, by omega⟩) *
        (if hk : k.val < w₁ then B₁ ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w₂,
        (if hk : w₁ + k.val < w₁ then 0 else A₂ ⟨i.val - w₁, by omega⟩ ⟨w₁ + k.val - w₁, by omega⟩) *
        (if hk : w₁ + k.val < w₁ then B₁ ⟨w₁ + k.val, hk⟩ ⟨j.val, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [show ¬ w₁ + k.val < w₁ by omega]
    rw [h1, h2, add_zero]
  · simp only [blockDiagMat, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
    have h1 : (∑ k : Fin w₁,
        (if hk : k.val < w₁ then 0 else A₂ ⟨i.val - w₁, by omega⟩ ⟨k.val - w₁, by omega⟩) *
        (if hk : k.val < w₁ then 0 else B₂ ⟨k.val - w₁, by omega⟩ ⟨j.val - w₁, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [k.isLt]
    have h2 : (∑ k : Fin w₂,
        (if hk : w₁ + k.val < w₁ then 0 else A₂ ⟨i.val - w₁, by omega⟩ ⟨w₁ + k.val - w₁, by omega⟩) *
        (if hk : w₁ + k.val < w₁ then 0 else B₂ ⟨w₁ + k.val - w₁, by omega⟩ ⟨j.val - w₁, by omega⟩)) =
        ∑ k : Fin w₂, A₂ ⟨i.val - w₁, by omega⟩ k * B₂ k ⟨j.val - w₁, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        simp [show ¬ w₁ + k.val < w₁ by omega, show w₁ + k.val - w₁ = k.val by omega]
    rw [h1, h2, zero_add]

private theorem blockDiagMat_add {S : Type} [AddCommMonoid S] {w₁ w₂ : Nat}
    (A₁ B₁ : Matrix (Fin w₁) (Fin w₁) S) (A₂ B₂ : Matrix (Fin w₂) (Fin w₂) S) :
    blockDiagMat A₁ A₂ + blockDiagMat B₁ B₂ = blockDiagMat (A₁ + B₁) (A₂ + B₂) := by
  apply Matrix.ext; intro i j
  by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁ <;> simp [blockDiagMat, hi, hj]

private theorem blockDiagMat_smul {S : Type} [CommRing S] {w₁ w₂ : Nat} (s : S)
    (A₁ : Matrix (Fin w₁) (Fin w₁) S) (A₂ : Matrix (Fin w₂) (Fin w₂) S) :
    s • blockDiagMat A₁ A₂ = blockDiagMat (s • A₁) (s • A₂) := by
  apply Matrix.ext; intro i j
  by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁ <;> simp [blockDiagMat, hi, hj]

private theorem blockDiagMat_map {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat} (ι : R →+* S)
    (A₁ : Matrix (Fin w₁) (Fin w₁) R) (A₂ : Matrix (Fin w₂) (Fin w₂) R) :
    (blockDiagMat A₁ A₂).map ι = blockDiagMat (A₁.map ι) (A₂.map ι) := by
  apply Matrix.ext; intro i j
  by_cases hi : i.val < w₁ <;> by_cases hj : j.val < w₁ <;> simp [blockDiagMat, hi, hj]

private def matPolyBlockDiagLeft {R : Type} [CommRing R] (w₁ w₂ : Nat) :
    MatPoly R w₁ → MatPoly R (w₁ + w₂)
  | [] => [blockDiagMat 0 (1 : Matrix (Fin w₂) (Fin w₂) R)]
  | A :: As => blockDiagMat A (1 : Matrix (Fin w₂) (Fin w₂) R) ::
      As.map (fun B => blockDiagMat B 0)

private def matPolyBlockDiagRight {R : Type} [CommRing R] (w₁ w₂ : Nat) :
    MatPoly R w₂ → MatPoly R (w₁ + w₂)
  | [] => [blockDiagMat (1 : Matrix (Fin w₁) (Fin w₁) R) 0]
  | A :: As => blockDiagMat (1 : Matrix (Fin w₁) (Fin w₁) R) A ::
      As.map (fun B => blockDiagMat 0 B)

private theorem matPolyBlockDiagLeft_length {R : Type} [CommRing R] (w₁ w₂ : Nat) :
    ∀ mp : MatPoly R w₁, (matPolyBlockDiagLeft w₁ w₂ mp).length = max mp.length 1
  | [] => by simp [matPolyBlockDiagLeft]
  | _ :: _ => by simp [matPolyBlockDiagLeft]

private theorem matPolyBlockDiagRight_length {R : Type} [CommRing R] (w₁ w₂ : Nat) :
    ∀ mp : MatPoly R w₂, (matPolyBlockDiagRight w₁ w₂ mp).length = max mp.length 1
  | [] => by simp [matPolyBlockDiagRight]
  | _ :: _ => by simp [matPolyBlockDiagRight]

private theorem matrix_map_zero_loc {R S : Type} [CommRing R] [CommRing S] {w₁ w₂ : Nat} (ι : R →+* S) :
    (0 : Matrix (Fin w₁) (Fin w₂) R).map ι = 0 := by
  apply Matrix.ext; intro i j; simp

private theorem evalMatPoly_blockDiagTailLeft {R S : Type} [CommRing R] [CommRing S] (w₁ w₂ : Nat)
    (ι : R →+* S) (s : S) :
    ∀ As : MatPoly R w₁,
      evalMatPoly ι s (As.map fun B => blockDiagMat B (0 : Matrix (Fin w₂) (Fin w₂) R)) =
        blockDiagMat (evalMatPoly ι s As) 0
  | [] => by
      apply Matrix.ext; intro i j
      simp [evalMatPoly, blockDiagMat]
  | B :: Bs => by
      have ih := evalMatPoly_blockDiagTailLeft w₁ w₂ ι s Bs
      simp only [List.map_cons, evalMatPoly, ih, blockDiagMat_map, blockDiagMat_smul, blockDiagMat_add,
        matrix_map_zero_loc, smul_zero, add_zero]

private theorem evalMatPoly_blockDiagTailRight {R S : Type} [CommRing R] [CommRing S] (w₁ w₂ : Nat)
    (ι : R →+* S) (s : S) :
    ∀ As : MatPoly R w₂,
      evalMatPoly ι s (As.map fun B => blockDiagMat (0 : Matrix (Fin w₁) (Fin w₁) R) B) =
        blockDiagMat 0 (evalMatPoly ι s As)
  | [] => by
      apply Matrix.ext; intro i j
      simp [evalMatPoly, blockDiagMat]
  | B :: Bs => by
      have ih := evalMatPoly_blockDiagTailRight w₁ w₂ ι s Bs
      simp only [List.map_cons, evalMatPoly, ih, blockDiagMat_map, blockDiagMat_smul, blockDiagMat_add,
        matrix_map_zero_loc, smul_zero, add_zero]

private theorem evalMatPoly_matPolyBlockDiagLeft {R S : Type} [CommRing R] [CommRing S] (w₁ w₂ : Nat)
    (ι : R →+* S) (s : S) :
    ∀ mp : MatPoly R w₁,
      evalMatPoly ι s (matPolyBlockDiagLeft w₁ w₂ mp) = blockDiagMat (evalMatPoly ι s mp) 1
  | [] => by
      simp only [matPolyBlockDiagLeft, evalMatPoly, smul_zero, add_zero, blockDiagMat_map,
        matrix_map_zero_loc, matrix_map_one_loc]
  | A :: As => by
      simp only [matPolyBlockDiagLeft, evalMatPoly, evalMatPoly_blockDiagTailLeft, blockDiagMat_map,
        blockDiagMat_smul, blockDiagMat_add, matrix_map_one_loc, smul_zero, add_zero]

private theorem evalMatPoly_matPolyBlockDiagRight {R S : Type} [CommRing R] [CommRing S] (w₁ w₂ : Nat)
    (ι : R →+* S) (s : S) :
    ∀ mp : MatPoly R w₂,
      evalMatPoly ι s (matPolyBlockDiagRight w₁ w₂ mp) = blockDiagMat 1 (evalMatPoly ι s mp)
  | [] => by
      simp only [matPolyBlockDiagRight, evalMatPoly, smul_zero, add_zero, blockDiagMat_map,
        matrix_map_zero_loc, matrix_map_one_loc]
  | A :: As => by
      simp only [matPolyBlockDiagRight, evalMatPoly, evalMatPoly_blockDiagTailRight, blockDiagMat_map,
        blockDiagMat_smul, blockDiagMat_add, matrix_map_one_loc, smul_zero, add_zero]

/-- Two-pass varying-order `ReadKOABP` (`IsExactReadK _ 2`) computing `c₁ • B₁.toMvPoly +
c₂ • B₂.toMvPoly` in width `w₁ + w₂` without requiring `B₁.order = B₂.order`. -/
def twoPassLinearROABP {R : Type} [CommRing R] {n w₁ w₂ : Nat}
    (c₁ c₂ : R) (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂) :
    ReadKOABP R n (2 * n) (w₁ + w₂) where
  readSeq := fun ℓ =>
    if h : ℓ.val < n then B₁.order.posToVar ⟨ℓ.val, h⟩
    else B₂.order.posToVar ⟨ℓ.val - n, by omega⟩
  init := splitVec (c₁ • B₁.init) (c₂ • B₂.init)
  layers := fun ℓ =>
    if h : ℓ.val < n then matPolyBlockDiagLeft w₁ w₂ (B₁.layers ⟨ℓ.val, h⟩)
    else matPolyBlockDiagRight w₁ w₂ (B₂.layers ⟨ℓ.val - n, by omega⟩)
  final := splitVec B₁.final B₂.final

/-- Exact `ReadKOABP` semantics, `IsKPassVarying`/`IsExactReadK _ 2` property, and layer-length
bound for `twoPassLinearROABP`. -/
theorem twoPassLinearROABP_spec {R : Type} [CommRing R] {n w₁ w₂ d : Nat}
    (c₁ c₂ : R) (B₁ : ROABP R n w₁) (B₂ : ROABP R n w₂)
    (hl₁ : B₁.maxLayerLen ≤ d + 1) (hl₂ : B₂.maxLayerLen ≤ d + 1) :
    IsKPassVarying (twoPassLinearROABP c₁ c₂ B₁ B₂).readSeq 2
      (fun p => if p.val = 0 then B₁.order else B₂.order) ∧
    IsExactReadK (twoPassLinearROABP c₁ c₂ B₁ B₂).readSeq 2 ∧
    (twoPassLinearROABP c₁ c₂ B₁ B₂).toMvPoly = c₁ • B₁.toMvPoly + c₂ • B₂.toMvPoly ∧
    (∀ ℓ : Fin (2 * n), ((twoPassLinearROABP c₁ c₂ B₁ B₂).layers ℓ).length ≤ d + 1) := by
  have hkpass : IsKPassVarying (twoPassLinearROABP c₁ c₂ B₁ B₂).readSeq 2
      (fun p => if p.val = 0 then B₁.order else B₂.order) := by
    refine ⟨rfl, fun ℓ hn => ?_⟩
    unfold twoPassLinearROABP; dsimp only
    by_cases hlt : ℓ.val < n
    · have hdiv : ℓ.val / n = 0 := Nat.div_eq_of_lt hlt
      have hmod : ℓ.val % n = ℓ.val := Nat.mod_eq_of_lt hlt
      simp [hlt, hdiv, hmod]
    · have hge : n ≤ ℓ.val := by omega
      have hdiv : ℓ.val / n = 1 := by
        have hlt2 : ℓ.val < 2 * n := ℓ.isLt
        exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr (by omega)))
          (Nat.div_pos hge hn)
      have hmod : ℓ.val % n = ℓ.val - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      simp [hlt, hdiv, hmod]
  refine ⟨hkpass, isExactReadK_of_isKPassVarying hkpass, ?_, fun ℓ => ?_⟩
  · unfold ReadKOABP.toMvPoly ReadKOABP.evalHom ReadKOABP.evalLayerList
    have hsplit : List.finRange (2 * n) =
        (List.finRange n).map (fun k => ⟨k.val, by omega⟩) ++
        (List.finRange n).map (fun k => ⟨n + k.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [List.length_finRange]; omega
      · intro i hi1 hi2
        by_cases hlt : i < n
        · rw [List.getElem_append_left (by simp [hlt])]; simp [List.getElem_finRange]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          ext; simp; omega
    let B := twoPassLinearROABP c₁ c₂ B₁ B₂
    have hleft : ((List.finRange n).map (fun k : Fin n => (⟨k.val, by omega⟩ : Fin (2 * n)))).map
        (fun ℓ => evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ)) =
        ((List.finRange n).map fun k =>
          evalMatPoly MvPolynomial.C (MvPolynomial.X (B₁.order.posToVar k)) (B₁.layers k)).map
            (fun M => blockDiagMat M (1 : Matrix (Fin w₂) (Fin w₂) (MvPolynomial (Fin n) R))) := by
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro k _
      dsimp only [Function.comp_def, B, twoPassLinearROABP]
      simp only [k.isLt, ↓reduceDIte]
      exact evalMatPoly_matPolyBlockDiagLeft w₁ w₂ _ _ (B₁.layers k)
    have hright : ((List.finRange n).map (fun k : Fin n => (⟨n + k.val, by omega⟩ : Fin (2 * n)))).map
        (fun ℓ => evalMatPoly MvPolynomial.C (MvPolynomial.X (B.readSeq ℓ)) (B.layers ℓ)) =
        ((List.finRange n).map fun k =>
          evalMatPoly MvPolynomial.C (MvPolynomial.X (B₂.order.posToVar k)) (B₂.layers k)).map
            (fun M => blockDiagMat (1 : Matrix (Fin w₁) (Fin w₁) (MvPolynomial (Fin n) R)) M) := by
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro k _
      dsimp only [Function.comp_def, B, twoPassLinearROABP]
      have hnot : ¬ n + k.val < n := by omega
      simp only [hnot, ↓reduceDIte]
      have hk_eq : (⟨n + k.val - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      exact evalMatPoly_matPolyBlockDiagRight w₁ w₂ _ _ (B₂.layers k)
    have hprod_left : ∀ Ms : List (Matrix (Fin w₁) (Fin w₁) (MvPolynomial (Fin n) R)),
        prodMatList (Ms.map fun M => blockDiagMat M (1 : Matrix (Fin w₂) (Fin w₂) _)) =
          blockDiagMat (prodMatList Ms) 1 := by
      intro Ms; induction Ms with
      | nil => rw [List.map_nil, prodMatList_nil_loc, prodMatList_nil_loc, blockDiagMat_one]
      | cons M Ms ih =>
          rw [List.map_cons, prodMatList_cons_loc, prodMatList_cons_loc, ih, blockDiagMat_mul, mul_one]
    have hprod_right : ∀ Ms : List (Matrix (Fin w₂) (Fin w₂) (MvPolynomial (Fin n) R)),
        prodMatList (Ms.map fun M => blockDiagMat (1 : Matrix (Fin w₁) (Fin w₁) _) M) =
          blockDiagMat 1 (prodMatList Ms) := by
      intro Ms; induction Ms with
      | nil => rw [List.map_nil, prodMatList_nil_loc, prodMatList_nil_loc, blockDiagMat_one]
      | cons M Ms ih =>
          rw [List.map_cons, prodMatList_cons_loc, prodMatList_cons_loc, ih, blockDiagMat_mul, one_mul]
    rw [hsplit, List.map_append, prodMatList_append, hleft, hright, hprod_left, hprod_right,
      blockDiagMat_mul, mul_one, one_mul]
    have hinit : (fun j => MvPolynomial.C (σ := Fin n) (B.init j)) =
        splitVec (fun i => MvPolynomial.C (c₁ * B₁.init i)) (fun i => MvPolynomial.C (c₂ * B₂.init i)) := by
      dsimp only [B, twoPassLinearROABP]; rw [splitVec_map]; rfl
    have hfin : (fun j => MvPolynomial.C (σ := Fin n) (B.final j)) =
        splitVec (fun j => MvPolynomial.C (B₁.final j)) (fun j => MvPolynomial.C (B₂.final j)) := by
      dsimp only [B, twoPassLinearROABP]; rw [splitVec_map]
    rw [hinit, hfin]
    dsimp only [dotProduct, Matrix.vecMul]
    unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList
    dsimp only [dotProduct, Matrix.vecMul]
    generalize prodMatList ((List.finRange n).map fun k =>
      evalMatPoly MvPolynomial.C (MvPolynomial.X (B₁.order.posToVar k)) (B₁.layers k)) = M₁
    generalize prodMatList ((List.finRange n).map fun k =>
      evalMatPoly MvPolynomial.C (MvPolynomial.X (B₂.order.posToVar k)) (B₂.layers k)) = M₂
    rw [sum_split_fin_add]
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [splitVec, j.isLt, ↓reduceDIte]
      rw [← mul_assoc (MvPolynomial.C c₁)]
      congr 1
      rw [sum_split_fin_add]
      refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun i _ => by
        have hi : ¬ w₁ + i.val < w₁ := by omega
        simp [blockDiagMat, hi, j.isLt])).trans (add_zero _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [blockDiagMat, Matrix.of_apply, i.isLt, j.isLt, ↓reduceDIte, map_mul]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ¬ (⟨w₁ + j.val, by omega⟩ : Fin (w₁ + w₂)).val < w₁ := by dsimp; omega
      simp only [splitVec, hj, ↓reduceDIte, show w₁ + j.val - w₁ = j.val by omega]
      rw [← mul_assoc (MvPolynomial.C c₂)]
      congr 1
      rw [sum_split_fin_add]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => by
        simp [blockDiagMat, i.isLt, hj]) ?_).trans (zero_add _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ¬ (⟨w₁ + i.val, by omega⟩ : Fin (w₁ + w₂)).val < w₁ := by dsimp; omega
      simp only [blockDiagMat, Matrix.of_apply, hi, hj, ↓reduceDIte, map_mul,
        show w₁ + i.val - w₁ = i.val by omega, show w₁ + j.val - w₁ = j.val by omega]
      ring
  · unfold twoPassLinearROABP; dsimp only
    by_cases hlt : ℓ.val < n
    · simp only [hlt, ↓reduceDIte, matPolyBlockDiagLeft_length]
      exact max_le ((B₁.layerLen_le_maxLayerLen _).trans hl₁) (by omega)
    · simp only [hlt, ↓reduceDIte, matPolyBlockDiagRight_length]
      exact max_le ((B₂.layerLen_le_maxLayerLen _).trans hl₂) (by omega)

/-- **`2`-Pass Distinct-Order `ROABP` Shift Equivalence (`AFSSV16` Theorem `5.15` Lift):**
Even when `B_f.order ≠ B_g.order` (`1 ≤ n`), concatenating `B_f`-ordered and `B_g`-ordered
residuals into a `2`-pass varying-order `ReadKOABP` (`IsExactReadK _ 2`, width `6 * w * (D + 1)`)
and hitting via `afssv16_theorem_5_15` yields an explicit finite hitting set `H` such that
`dos14BlackBoxSET` decides `shiftCoset B_f.toMvPoly B_g.toMvPoly`. -/
theorem dos14_roabp_distinct_order_set {F : Type} [Field F] [DecidableEq F] {n w D : Nat}
    (B_f B_g : ROABP F n w)
    (hchar : CharZero F ∨ D < ringChar F)
    (hf_deg : B_f.toMvPoly.totalDegree ≤ D) (hg_deg : B_g.toMvPoly.totalDegree ≤ D)
    (EvalPts : Finset F)
    (hEval : ggMaxDeg n ((6 * w * (D + 1)) ^ 4) (2 * D) < EvalPts.card) :
    ∃ H : Finset (Fin n → F),
      (∀ a, dos14BlackBoxSET B_f.eval B_g.eval D (natCastNodes F D) H.toList = some a →
        a ∈ shiftCoset B_f.toMvPoly B_g.toMvPoly) ∧
      (dos14BlackBoxSET B_f.eval B_g.eval D (natCastNodes F D) H.toList = none →
        shiftCoset B_f.toMvPoly B_g.toMvPoly = ∅) := by
  let w₃ := 3 * w * (D + 1)
  let readSeq : Fin (2 * n) → Fin n := fun ℓ =>
    if h : ℓ.val < n then B_f.order.posToVar ⟨ℓ.val, h⟩
    else B_g.order.posToVar ⟨ℓ.val - n, by omega⟩
  have hle3 : w * (D + 1) ≤ w₃ := by
    have h3 : w₃ = w * (D + 1) + 2 * (w * (D + 1)) := by dsimp [w₃]; ring
    omega
  have hExact : IsExactReadK readSeq 2 := by
    let d₁ : ROABP F n w₃ := roabpPadWidth (roabpHomogComp B_f D 0) hle3
    let d₂ : ROABP F n w₃ := roabpPadWidth (roabpHomogComp B_g D 0) hle3
    exact (twoPassLinearROABP_spec (R := F) (d := D) 1 (-1) d₁ d₂
      (by simp [d₁, (roabpPadWidth_spec _ hle3).2.2,
        (roabpHomogComp_spec B_f (Nat.zero_le D)).2.2.trans (min_le_right _ _)])
      (by simp [d₂, (roabpPadWidth_spec _ hle3).2.2,
        (roabpHomogComp_spec B_g (Nat.zero_le D)).2.2.trans (min_le_right _ _)])).2.1
  have hEval' : ggMaxDeg n ((w₃ + w₃) ^ (2 * 2)) (2 * D) < EvalPts.card := by
    have heq : (w₃ + w₃) ^ (2 * 2) = (6 * w * (D + 1)) ^ 4 := by dsimp [w₃]; ring
    rwa [heq]
  obtain ⟨H, _t, _hcard, hhit⟩ := afssv16_theorem_5_15 (F := F) (n := n) (L := 2 * n)
    (w := w₃ + w₃) (k := 2) (d := D) (by decide) readSeq hExact EvalPts hEval'
  refine ⟨H, ?_⟩
  have hinj := natCastNodes_inj_of_charGuard (F := F) hchar
  have hev_f : ∀ y, B_f.eval y = MvPolynomial.eval y B_f.toMvPoly := fun y =>
    (ROABP.eval₂Hom_toMvPoly (RingHom.id F) B_f y).symm
  have hev_g : ∀ y, B_g.eval y = MvPolynomial.eval y B_g.toMvPoly := fun y =>
    (ROABP.eval₂Hom_toMvPoly (RingHom.id F) B_g y).symm
  have hcast : ∀ (P₁ P₂ : ROABP F n w₃),
      P₁.order = B_f.order → P₂.order = B_g.order →
      P₁.maxLayerLen ≤ D + 1 → P₂.maxLayerLen ≤ D + 1 →
      (∀ x ∈ H.toList, MvPolynomial.eval x (P₁.toMvPoly - P₂.toMvPoly) = 0) →
      P₁.toMvPoly - P₂.toMvPoly = 0 := by
    intro P₁ P₂ hO₁ hO₂ hL₁ hL₂ hx
    by_contra hnz
    let P₁' := roabpCastOrder P₁ hO₁
    let P₂' := roabpCastOrder P₂ hO₂
    have hp₁ := roabpCastOrder_spec P₁ hO₁
    have hp₂ := roabpCastOrder_spec P₂ hO₂
    let K := twoPassLinearROABP (1 : F) (-1 : F) P₁' P₂'
    have hK := twoPassLinearROABP_spec (1 : F) (-1 : F) P₁' P₂'
      (by rw [hp₁.2.2]; exact hL₁) (by rw [hp₂.2.2]; exact hL₂)
    have hK_nz : K.toMvPoly ≠ 0 := by
      rw [hK.2.2.1, hp₁.2.1, hp₂.2.1]; simpa [sub_eq_add_neg] using hnz
    obtain ⟨a, ha_mem, ha_nz⟩ := hhit.2 K rfl hK.2.2.2 hK_nz
    apply ha_nz
    rw [hK.2.2.1, hp₁.2.1, hp₂.2.1]; simpa [sub_eq_add_neg] using hx a (Finset.mem_toList.mpr ha_mem)
  refine dos14_blackbox_set_iff hchar hev_f hev_g hinj hf_deg hg_deg ?_ ?_
  · intro hx
    let P₁ := roabpPadWidth (roabpHomogComp B_f D D) hle3
    let P₂ := roabpPadWidth (roabpHomogComp B_g D D) hle3
    have h₁ := roabpHomogComp_spec B_f (D := D) (le_refl D)
    have h₂ := roabpHomogComp_spec B_g (D := D) (le_refl D)
    have hp₁ := roabpPadWidth_spec (roabpHomogComp B_f D D) hle3
    have hp₂ := roabpPadWidth_spec (roabpHomogComp B_g D D) hle3
    rw [← h₁.2.1, ← hp₁.2.1, ← h₂.2.1, ← hp₂.2.1] at hx ⊢
    exact hcast P₁ P₂ hp₁.1 hp₂.1 (by rw [hp₁.2.2]; exact h₁.2.2.trans (min_le_right _ _))
      (by rw [hp₂.2.2]; exact h₂.2.2.trans (min_le_right _ _)) hx
  · intro k hk1 hkD a _hm i _hi1 hiD u hx
    let Fsh := roabpShift B_f a
    let Fd := roabpDirDeriv Fsh u
    let B₁ := roabpHomogComp Fd D i
    let B₂ := roabpHomogComp Fsh D i
    have hFsh := roabpShift_spec B_f a
    have hFd := roabpDirDeriv_spec Fsh u
    have hB₁ := roabpHomogComp_spec Fd (D := D) (le_of_lt hiD)
    have hB₂ := roabpHomogComp_spec Fsh (D := D) (le_of_lt hiD)
    have hord₁₂ : B₁.order = B₂.order := by rw [hB₁.1, hFd.1, hFsh.1, hB₂.1, hFsh.1]
    let B₁₂ := B₁.add B₂ hord₁₂
    have hw₃ : (w + w) * (D + 1) + w * (D + 1) = w₃ := by dsimp [w₃]; ring
    let P₁ := roabpCastWidth B₁₂ hw₃
    let P₂ := roabpPadWidth (roabpHomogComp B_g D i) hle3
    have hp₁ := roabpCastWidth_spec B₁₂ hw₃
    have hB_g := roabpHomogComp_spec B_g (D := D) (le_of_lt hiD)
    have hp₂ := roabpPadWidth_spec (roabpHomogComp B_g D i) hle3
    have heq : P₁.toMvPoly - P₂.toMvPoly =
        (∑ t : Fin n, u t • dirDerivHomog (Pi.single (M := fun _ => F) t 1)
          1 (i + 1) (shiftHom a B_f.toMvPoly)) -
        (MvPolynomial.homogeneousComponent i B_g.toMvPoly -
          MvPolynomial.homogeneousComponent i (shiftHom a B_f.toMvPoly)) := by
      rw [hp₁.2.1, hp₂.2.1, hB_g.2.1]
      conv_lhs => unfold B₁₂ ROABP.toMvPoly
      rw [ROABP.evalHom_add]
      change B₁.toMvPoly + B₂.toMvPoly - MvPolynomial.homogeneousComponent i B_g.toMvPoly = _
      rw [hB₁.2.1, hFd.2.1, hFsh.2.1, hB₂.2.1, hFsh.2.1,
        ← dirDerivHomog_eq_homog_dirDeriv1,
        dirDerivHomog_eq_sum_single_loc u (i + 1) (shiftHom a B_f.toMvPoly)]
      abel
    rw [← heq] at hx ⊢
    exact hcast P₁ P₂ (by rw [hp₁.1, roabp_add_order, hB₁.1, hFd.1, hFsh.1]) hp₂.1
      (by rw [hp₁.2.2]
          exact (ROABP.maxLayerLen_add_le B₁ B₂ hord₁₂).trans
            (max_le (hB₁.2.2.trans (min_le_right _ _)) (hB₂.2.2.trans (min_le_right _ _))))
      (by rw [hp₂.2.2]; exact hB_g.2.2.trans (min_le_right _ _)) hx

end

end PNP.DOS14ROABPShiftEquivTheorem
