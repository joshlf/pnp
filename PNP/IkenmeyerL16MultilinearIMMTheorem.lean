/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.IkenmeyerL16DetComplexityCore

/-!
# Repaired Remark 4.5 and Column-Wise Multilinear IMM Complexity (Theorems 2.4 & 2.6)

This module formalizes Remark 4.5 (homogeneous matrix powering comparisons) and Sections 2 and 5
(Theorems 2.4 and 2.6 on column-wise multilinear homogeneous iterated matrix multiplication and
local submatrix evaluation-dimension lower bounds) from Christian Ikenmeyer and J. M. Landsberg,
*"On the complexity of the permanent in various computational models"* (*J. Pure Appl. Algebra*
221(12):2911-2927, 2017; `arXiv:1610.00159v1`), anchored on `PNP.IkenmeyerL16DetComplexityCore`.

## Main Results

1. **Repaired Remark 4.5 (Section 1, Homogeneous Matrix Powering Comparisons):**
   - Proves `traceHimmc R d P <= d * hmpc R d P` (`remark45_traceHimmc_le_mul_hmpc`) and
     `himmc R d P <= 1 + (d - 1) * (hmpc R d P)^2` (`remark45_himmc_le_one_add_mul_sq_hmpc`).
   - Proves the cyclic-trace multiplicity identity `trace(C^d) = C(d) * M.eval`
     (`homogIMM_trace_toCyclicMat_pow`) and `hmpc F d P <= himmc F d P` whenever `(d : F) != 0`
     (`remark45_hmpc_le_himmc`).
   - Provides explicit sharpness witnesses refuting `HomogMatPow` universality in characteristic `2`
     (`remark45_char2_obstruction_witness`) and refuting `himmc <= d * hmpc` for `n_0 = 1`
     (`remark45_n0_one_himmc_gt_two_hmpc_witness`).
2. **Column-Wise Multilinear IMMs and Local Submatrix Rank Bounds (Section 2, Thms. 2.4 & 2.6):**
   - Constructs Grenet's size-`(2^m - 1)` column-wise multilinear `HomogIMM` presentations for
     `permPoly R m` (`grenetPermIMM`) and `detPoly R m` (`grenetDetIMM`) over every commutative
     ring `R`, together with matching size-`2^m` degree-layered ABPs and size-`(2^m - 1)` regular
     determinantal representations.
   - Proves **Theorem 2.6** in both row-by-column (`L x R`) and transposed (`R x L`) orientations:
     any `HomogIMM` for `permPoly F m` or `detPoly F m` over any field `F` whose variables in an
     `L x R` (or `R x L`) submatrix appear only in the first `L` layers has width at layer `L`
     (and total size) at least `R.choose L`.
   - Proves **Theorem 2.4**: every column-wise multilinear `HomogIMM` computing `permPoly F m` or
     `detPoly F m` over any field `F` has layer-`s` width at least `m.choose s`, yielding exact
     equalities `colMultilinearHimmc F m (permPoly F m) = 2^m - 1`,
     `colMultilinearHimmc F m (detPoly F m) = 2^m - 1`,
     `colMultilinearDlabpc F m (permPoly F m) = 2^m`, and
     `colMultilinearDlabpc F m (detPoly F m) = 2^m`.
-/

set_option autoImplicit false

namespace PNP.IkenmeyerL16MultilinearIMMTheorem

open PNP.CaiChenLiCharNe2HessianCore
open PNP.IkenmeyerL16DetComplexityCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_eq_left {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem dite_eq_right {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : Not P) :
    (if hp : P then a hp else b hp) = b h := by simp [h]

private theorem field_mul_inv_cancel {F : Type*} [Field F] {c : F} (hc : Ne c 0) :
    c * Inv.inv c = 1 := by
  simpa using Units.mul_inv (Units.mk0 c hc)

/-! ## Section 1: Repaired Remark 4.5 (Homogeneous Matrix Powering Comparisons) -/

section Remark45

/-- Convert a size-`n` degree-`d` `HomogMatPow` into a `TraceHomogIMM` of size `d * n`
by repeating the same `n x n` linear factor matrix `d` times. -/
def homogMatPowToTraceHomogIMM {R : Type*} {sigma : Type*} {d n : Nat}
    (M : HomogMatPow R sigma d n) : TraceHomogIMM R sigma d where
  deg_ge_one := M.deg_ge_one
  width := fun _ => n
  width_eq := rfl
  factors := fun _ => M.mat

/-- The size of `homogMatPowToTraceHomogIMM M` is `d * n`. -/
theorem homogMatPowToTraceHomogIMM_size {R : Type*} {sigma : Type*} {d n : Nat}
    (M : HomogMatPow R sigma d n) :
    (homogMatPowToTraceHomogIMM M).size = d * n := by
  simp [TraceHomogIMM.size, homogMatPowToTraceHomogIMM]

/-- `homogMatPowToTraceHomogIMM M` computes the exact same polynomial as `M`. -/
theorem homogMatPowToTraceHomogIMM_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d n : Nat} (M : HomogMatPow R sigma d n) :
    (homogMatPowToTraceHomogIMM M).eval = M.eval := by
  let A : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
    Matrix.of fun i j => linToPoly (M.mat i j)
  have hpref : forall (k : Nat) (hk : k <= d) (i j : Fin n),
      (homogMatPowToTraceHomogIMM M).evalPrefix k hk i j = (A ^ k) i j := by
    intro k
    induction k with
    | zero => intro _ i j; rfl
    | succ k ih =>
      intro hk i j
      change Finset.sum Finset.univ (fun r : Fin n =>
        (homogMatPowToTraceHomogIMM M).evalPrefix k (by omega) i r * A r j) =
        (A ^ (k + 1)) i j
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ih (by omega) i r]
  unfold TraceHomogIMM.eval HomogMatPow.eval Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => hpref d (le_refl d) i i

/-- Unconditional Remark 4.5 upper bound for trace-form homogeneous IMMs:
`traceHimmc R d P <= d * hmpc R d P` whenever `P` admits a `HomogMatPow`. -/
theorem remark45_traceHimmc_le_mul_hmpc {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} {P : MvPolynomial sigma R}
    (h : Exists fun n => HasHomogMatPow R d P n) :
    traceHimmc R d P <= d * hmpc R d P := by
  cases Nat.sInf_mem h with
  | intro M hM =>
    exact Nat.sInf_le (Exists.intro (homogMatPowToTraceHomogIMM M)
      (And.intro (homogMatPowToTraceHomogIMM_size M)
        (by rw [homogMatPowToTraceHomogIMM_eval M, hM])))

/-- Convert a degree-`1` `HomogMatPow` of size `n` into a size-`1` `HomogIMM`. -/
def homogMatPowToHomogIMMDegOne {R : Type*} [CommRing R] {sigma : Type*} {n : Nat}
    (M : HomogMatPow R sigma 1 n) : HomogIMM R sigma 1 where
  deg_ge_one := le_refl 1
  width := fun _ => 1
  width_zero := rfl
  width_last := rfl
  factors := fun _ => Matrix.of fun _ _ s => Finset.sum Finset.univ (fun r : Fin n => M.mat r r s)

/-- Convert a degree-`d` (`2 <= d`) `HomogMatPow` of size `n` into a `HomogIMM` of size
`1 + (d - 1) * n^2` by tracking `(start_row, current_col)` pairs across intermediate layers. -/
def homogMatPowToHomogIMMDegGeTwo {R : Type*} [CommRing R] {sigma : Type*} {d n : Nat}
    (hd : 2 <= d) (M : HomogMatPow R sigma d n) : HomogIMM R sigma d :=
  let w : Fin (d + 1) -> Nat := fun k =>
    if k.val = 0 then 1 else if k.val = d then 1 else n * n
  have hw_mid : forall (t : Fin (d + 1)), Ne t.val 0 -> Ne t.val d -> w t = n * n := by
    intro t h0 hd'
    dsimp only [w]
    rw [ite_eq_right h0, ite_eq_right hd']
  { deg_ge_one := by omega
    width := w
    width_zero := by simp [w]
    width_last := by
      have h0 : Ne d 0 := by omega
      simp [w, h0]
    factors := fun k => Matrix.of fun i j =>
      if hk0 : k.val = 0 then
        have hne : Ne (k.val + 1) d := by omega
        have hwj : w k.succ = n * n := hw_mid k.succ (by dsimp; omega) hne
        let rv := finProdFinEquiv.symm (Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt hwj))
        M.mat rv.1 rv.2
      else if hkd : k.val + 1 = d then
        have hwi : w k.castSucc = n * n := hw_mid k.castSucc hk0 (by dsimp; omega)
        let ru := finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwi))
        M.mat ru.2 ru.1
      else
        have hwi : w k.castSucc = n * n := hw_mid k.castSucc hk0 (by dsimp; omega)
        have hwj : w k.succ = n * n := hw_mid k.succ (by dsimp; omega) hkd
        let ru := finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwi))
        let rv := finProdFinEquiv.symm (Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt hwj))
        if ru.1 = rv.1 then M.mat ru.2 rv.2 else fun _ => 0 }

/-- Convert any `HomogMatPow R sigma d n` into a `HomogIMM R sigma d` of size
`1 + (d - 1) * n^2`. -/
def homogMatPowToHomogIMM {R : Type*} [CommRing R] {sigma : Type*} {d n : Nat}
    (M : HomogMatPow R sigma d n) : HomogIMM R sigma d :=
  if hd1 : d = 1 then
    Eq.rec (motive := fun k _ => HomogIMM R sigma k)
      (homogMatPowToHomogIMMDegOne (Eq.rec (motive := fun k _ => HomogMatPow R sigma k n) M hd1))
      hd1.symm
  else
    have hd2 : 2 <= d := by have := M.deg_ge_one; omega
    homogMatPowToHomogIMMDegGeTwo hd2 M

/-- The size of `homogMatPowToHomogIMM M` is `1 + (d - 1) * (n * n)`. -/
theorem homogMatPowToHomogIMM_size {R : Type*} [CommRing R] {sigma : Type*} {d n : Nat}
    (M : HomogMatPow R sigma d n) :
    (homogMatPowToHomogIMM M).size = 1 + (d - 1) * (n * n) := by
  by_cases hd1 : d = 1
  . subst hd1
    simp [homogMatPowToHomogIMM, homogMatPowToHomogIMMDegOne, HomogIMM.size]
  . have hd2 : 2 <= d := by have := M.deg_ge_one; omega
    unfold homogMatPowToHomogIMM
    rw [dite_eq_right hd1]
    unfold HomogIMM.size homogMatPowToHomogIMMDegGeTwo
    dsimp only
    let k0 : Fin d := Fin.mk 0 M.deg_ge_one
    rw [<- Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    have h0 : (if k0.castSucc.val = 0 then 1
        else if k0.castSucc.val = d then 1 else n * n) = 1 := by
      simp [k0]
    rw [h0]
    have hrest : Finset.sum (Finset.univ.erase k0)
        (fun k : Fin d => if k.castSucc.val = 0 then 1
          else if k.castSucc.val = d then 1 else n * n) =
        Finset.sum (Finset.univ.erase k0) (fun _ : Fin d => n * n) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne0 : Ne k.castSucc.val 0 := by
        intro hz
        exact (Finset.mem_erase.mp hk).1 (Fin.ext hz)
      have hned : Ne k.castSucc.val d := by
        have := k.isLt; dsimp; omega
      rw [ite_eq_right hne0, ite_eq_right hned]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `homogMatPowToHomogIMM M` evaluates to `M.eval = trace(A ^ d)`. -/
theorem homogMatPowToHomogIMM_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d n : Nat} (M : HomogMatPow R sigma d n) :
    (homogMatPowToHomogIMM M).eval = M.eval := by
  let A : Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
    Matrix.of fun i j => linToPoly (M.mat i j)
  by_cases hd1 : d = 1
  . subst hd1
    unfold homogMatPowToHomogIMM
    rw [dite_eq_left rfl]
    simp only [HomogIMM.eval, RectIMM.eval, HomogIMM.toRectIMM, RectIMM.evalPrefix,
      homogMatPowToHomogIMMDegOne, HomogMatPow.eval, Matrix.trace, Matrix.diag, pow_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      Matrix.of_apply, AffineForm.toPoly_linear, linToPoly_sum]
  . have hd2 : 2 <= d := by have := M.deg_ge_one; omega
    unfold homogMatPowToHomogIMM
    rw [dite_eq_right hd1]
    let H := homogMatPowToHomogIMMDegGeTwo hd2 M
    have hw_mid : forall (k : Nat) (hk1 : 1 <= k) (hkd : k < d),
        H.width (Fin.mk k (by omega)) = n * n := by
      intro k hk1 hkd
      have h0 : Ne k 0 := by omega
      have hne : Ne k d := by omega
      simp [H, homogMatPowToHomogIMMDegGeTwo, h0, hne]
    have hpref : forall (k : Nat) (hk1 : 1 <= k) (hkd : k < d)
        (j : Fin (H.width (Fin.mk k (by omega)))),
        H.evalPrefix k (Nat.le_of_lt hkd) j =
          (A ^ k) (finProdFinEquiv.symm (Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt (hw_mid k hk1 hkd)))).1
                  (finProdFinEquiv.symm (Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt (hw_mid k hk1 hkd)))).2 := by
      intro k
      induction k with
      | zero => intro hk1; omega
      | succ k ih =>
        intro _ hkd j
        let rv := finProdFinEquiv.symm (Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt (hw_mid (k + 1) (by omega) hkd)))
        rw [H.evalPrefix_succ k (by omega) j]
        by_cases hk0 : k = 0
        . subst hk0
          have hw0 : H.width (Fin.mk 0 (Nat.zero_lt_succ d)) = 1 := H.width_zero
          rw [Finset.sum_eq_single (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one))]
          . have h01 : H.evalPrefix 0 (Nat.zero_le d)
                (Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one)) = 1 := rfl
            rw [h01, one_mul, pow_one]
            rfl
          . intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
          . intro h; exact False.elim (h (Finset.mem_univ _))
        . have hk1 : 1 <= k := by omega
          have hwk' := hw_mid k hk1 (by omega)
          let e : Equiv (Fin (H.width (Fin.mk k (by omega)))) (Prod (Fin n) (Fin n)) :=
            (finCongr hwk').trans finProdFinEquiv.symm
          rw [pow_succ, Matrix.mul_apply]
          rw [<- Fintype.sum_equiv e.symm
            (fun ru : Prod (Fin n) (Fin n) =>
              H.evalPrefix k (by omega) (e.symm ru) *
                linToPoly (H.factors (Fin.mk k (by omega)) (e.symm ru) j))
            (fun i => H.evalPrefix k (by omega) i *
              linToPoly (H.factors (Fin.mk k (by omega)) i j))
            (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single rv.1]
          . refine Finset.sum_congr rfl fun u _ => ?_
            let i := e.symm (rv.1, u)
            have hi_eq : finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk')) =
                (rv.1, u) := by
              have : finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk')) = e i :=
                rfl
              rw [this, e.apply_symm_apply]
            have ih_i := ih hk1 (by omega) i
            rw [hi_eq] at ih_i
            rw [ih_i]
            have hneD : Ne (k + 1) d := by omega
            have hfac : H.factors (Fin.mk k (by omega)) i j = M.mat u rv.2 := by
              change (if hk0' : k = 0 then _
                else if hkd' : k + 1 = d then _
                else if (finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk'))).1 =
                    rv.1 then M.mat (finProdFinEquiv.symm
                      (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk'))).2 rv.2
                else fun _ => 0) = M.mat u rv.2
              rw [dite_eq_right hk0, dite_eq_right hneD, hi_eq, ite_eq_left rfl]
            rw [hfac]
            rfl
          . intro r _ hne
            apply Finset.sum_eq_zero
            intro u _
            let i := e.symm (r, u)
            have hi_eq : finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk')) =
                (r, u) := by
              have : finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk')) = e i :=
                rfl
              rw [this, e.apply_symm_apply]
            have hneD : Ne (k + 1) d := by omega
            have hfac : H.factors (Fin.mk k (by omega)) i j = fun _ => 0 := by
              change (if hk0' : k = 0 then _
                else if hkd' : k + 1 = d then _
                else if (finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwk'))).1 =
                    rv.1 then _ else fun _ => 0) = fun _ => 0
              rw [dite_eq_right hk0, dite_eq_right hneD, hi_eq, ite_eq_right hne]
            rw [hfac, linToPoly_zero, mul_zero]
          . intro h; exact False.elim (h (Finset.mem_univ _))
    have hdm : Exists fun p : Nat => d = p + 1 := Exists.intro (d - 1) (by omega)
    cases hdm with
    | intro p hp =>
      subst hp
      have hp1 : 1 <= p := by omega
      have hp0 : Ne p 0 := by omega
      have hwp := hw_mid p hp1 (Nat.lt_succ_self p)
      let j0 : Fin (H.width (Fin.mk (p + 1) (Nat.lt_succ_self (p + 1)))) :=
        Fin.mk 0 (by rw [H.width_last]; exact Nat.zero_lt_one)
      change H.evalPrefix (p + 1) (le_refl (p + 1)) j0 = M.eval
      rw [H.evalPrefix_succ p (le_refl (p + 1)) j0]
      let e : Equiv (Fin (H.width (Fin.mk p (by omega)))) (Prod (Fin n) (Fin n)) :=
        (finCongr hwp).trans finProdFinEquiv.symm
      rw [<- Fintype.sum_equiv e.symm
        (fun ru : Prod (Fin n) (Fin n) =>
          H.evalPrefix p (Nat.le_succ p) (e.symm ru) *
            linToPoly (H.factors (Fin.mk p (Nat.lt_succ_self p)) (e.symm ru) j0))
        (fun i => H.evalPrefix p (Nat.le_succ p) i *
          linToPoly (H.factors (Fin.mk p (Nat.lt_succ_self p)) i j0))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      unfold HomogMatPow.eval Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      let i := e.symm (r, u)
      have hi_eq : finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwp)) = (r, u) := by
        have : finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwp)) = e i := rfl
        rw [this, e.apply_symm_apply]
      have ih_i := hpref p hp1 (Nat.lt_succ_self p) i
      rw [hi_eq] at ih_i
      rw [ih_i]
      have hfac : H.factors (Fin.mk p (Nat.lt_succ_self p)) i j0 = M.mat u r := by
        change (if hk0' : p = 0 then _
          else if hkd' : p + 1 = p + 1 then
            M.mat (finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwp))).2
              (finProdFinEquiv.symm (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hwp))).1
          else _) = M.mat u r
        rw [dite_eq_right hp0, dite_eq_left rfl, hi_eq]
      rw [hfac]
      rfl

/-- Unconditional Remark 4.5 upper bound for standard (`n_0 = 1`) homogeneous IMMs:
`himmc R d P <= 1 + (d - 1) * (hmpc R d P)^2`. -/
theorem remark45_himmc_le_one_add_mul_sq_hmpc {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d : Nat} {P : MvPolynomial sigma R}
    (h : Exists fun n => HasHomogMatPow R d P n) :
    himmc R d P <= 1 + (d - 1) * (hmpc R d P * hmpc R d P) := by
  cases Nat.sInf_mem h with
  | intro M hM =>
    exact Nat.sInf_le (Exists.intro (homogMatPowToHomogIMM M)
      (And.intro (homogMatPowToHomogIMM_size M)
        (by rw [homogMatPowToHomogIMM_eval M, hM])))

/-- Layer-width match under modular successor: `width ((k + 1) mod d) = width (k + 1)`
because `width 0 = 1 = width d`. -/
theorem homogIMM_width_mod_succ {R : Type*} {sigma : Type*} {d : Nat}
    (M : HomogIMM R sigma d) (k : Fin d) :
    M.width (Fin.mk ((k.val + 1) % d) (Nat.mod_lt _ M.deg_ge_one)).castSucc =
      M.width k.succ := by
  by_cases hlt : k.val + 1 < d
  . have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hlt
    congr 1
    apply Fin.ext
    dsimp [Fin.castSucc, Fin.succ]
    exact hmod
  . have heq : k.val + 1 = d := by have := k.isLt; omega
    have hmod : (k.val + 1) % d = 0 := by rw [heq, Nat.mod_self]
    have h0 : (Fin.mk ((k.val + 1) % d) (Nat.mod_lt _ M.deg_ge_one)).castSucc =
        Fin.mk 0 (Nat.zero_lt_succ d) := Fin.ext hmod
    have hd : k.succ = Fin.mk d (Nat.lt_succ_self d) := Fin.ext heq
    rw [h0, hd, M.width_zero, M.width_last]

/-- Block-cyclic adjacency entries on `Sigma k : Fin d, Fin (M.width k.castSucc)` closing a
`HomogIMM` into a `d`-partite directed cycle. -/
def homogIMMCyclicEntry {R : Type*} [Zero R] {sigma : Type*} {d : Nat}
    (M : HomogIMM R sigma d)
    (p q : Sigma fun k : Fin d => Fin (M.width k.castSucc)) : sigma -> R :=
  if hq : q.1.val = (p.1.val + 1) % d then
    have hw : M.width q.1.castSucc = M.width p.1.succ := by
      have hqeq : q.1 = Fin.mk ((p.1.val + 1) % d) (Nat.mod_lt _ M.deg_ge_one) := Fin.ext hq
      rw [hqeq]
      exact homogIMM_width_mod_succ M p.1
    M.factors p.1 p.2 (Fin.mk q.2.val (Nat.lt_of_lt_of_eq q.2.isLt hw))
  else fun _ => 0

/-- The `M.size x M.size` block-cyclic linear matrix associated to a `HomogIMM`. -/
noncomputable def homogIMMToCyclicMat {R : Type*} [Zero R] {sigma : Type*} {d : Nat}
    (M : HomogIMM R sigma d) : Matrix (Fin M.size) (Fin M.size) (sigma -> R) :=
  let e := layerEquiv (fun k : Fin d => M.width k.castSucc)
  Matrix.of fun a b => homogIMMCyclicEntry M (e.symm a) (e.symm b)

/-- Repaired Remark 4.5 cyclic-trace identity: closing a degree-`d` `HomogIMM` into its
`M.size x M.size` block-cyclic matrix `C` yields `trace(C ^ d) = C(d) * M.eval`
(with multiplicity `d`, not `1`, because closed walks start at every layer). -/
theorem homogIMM_trace_toCyclicMat_pow {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) :
    Matrix.trace ((Matrix.of fun a b => linToPoly (homogIMMToCyclicMat M a b)) ^ d) =
      MvPolynomial.C (d : R) * M.eval := by
  let w : Fin d -> Nat := fun k => M.width k.castSucc
  let e : Equiv (Sigma fun k : Fin d => Fin (w k)) (Fin M.size) := layerEquiv w
  let B : Matrix (Sigma fun k : Fin d => Fin (w k))
      (Sigma fun k : Fin d => Fin (w k)) (MvPolynomial sigma R) :=
    Matrix.of fun p q => linToPoly (homogIMMCyclicEntry M p q)
  have hreindex : (Matrix.of fun a b => linToPoly (homogIMMToCyclicMat M a b)) = B.reindex e e := by
    apply Matrix.ext; intro a b
    rfl
  have hpow_reindex : forall t : Nat, (B.reindex e e) ^ t = (B ^ t).reindex e e := by
    intro t
    induction t with
    | zero =>
      apply Matrix.ext; intro a b
      simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hab : a = b
      . subst hab; simp
      . have hne : Ne (e.symm a) (e.symm b) := fun h => hab (e.symm.injective h)
        simp [hab, hne]
    | succ t ih =>
      rw [pow_succ, ih, pow_succ]
      apply Matrix.ext; intro a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl)
  rw [hreindex, hpow_reindex d]
  have htr_reindex : Matrix.trace ((B ^ d).reindex e e) = Matrix.trace (B ^ d) := by
    unfold Matrix.trace Matrix.diag
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  rw [htr_reindex]
  -- Support lemma: `(B ^ t) (k, i) (k', j) = 0` whenever `k' != (k + t) mod d`.
  have hsupp : forall (t : Nat) (p q : Sigma fun k : Fin d => Fin (w k)),
      Ne q.1.val ((p.1.val + t) % d) -> (B ^ t) p q = 0 := by
    intro t
    induction t with
    | zero =>
      intro p q hne
      rw [pow_zero, Matrix.one_apply]
      have hnp : Ne p q := by
        intro h; subst h
        apply hne
        rw [add_zero, Nat.mod_eq_of_lt p.1.isLt]
      rw [ite_eq_right hnp]
    | succ t ih =>
      intro p q hne
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_sigma]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro r _
      by_cases hk : k.val = (p.1.val + t) % d
      . have hmod : (k.val + 1) % d = (p.1.val + (t + 1)) % d := by
          rw [hk, Nat.add_mod, Nat.mod_mod, <- Nat.add_mod, add_assoc]
        have hqne : Ne q.1.val ((k.val + 1) % d) := fun h => hne (by rw [h, hmod])
        have hB0 : B (Sigma.mk k r) q = 0 := by
          simp only [B, Matrix.of_apply, homogIMMCyclicEntry]
          rw [dite_eq_right hqne, linToPoly_zero]
        rw [hB0, mul_zero]
      . rw [ih p (Sigma.mk k r) hk, zero_mul]
  -- Extract `(k, k')` block of `B ^ t`.
  let blockPow : Nat -> (k k' : Fin d) -> Matrix (Fin (w k)) (Fin (w k')) (MvPolynomial sigma R) :=
    fun t k k' => Matrix.of fun i j => (B ^ t) (Sigma.mk k i) (Sigma.mk k' j)
  have hblock_mul : forall (a b : Nat) (k k' k'' : Fin d),
      k'.val = (k.val + a) % d ->
      blockPow (a + b) k k'' = blockPow a k k' * blockPow b k' k'' := by
    intro a b k k' k'' hk'
    apply Matrix.ext; intro i j
    simp only [blockPow, Matrix.of_apply, Matrix.mul_apply]
    rw [pow_add, Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single k']
    . intro r _ hr
      apply Finset.sum_eq_zero; intro u _
      have hne : Ne r.val ((k.val + a) % d) := fun hv => hr (Fin.ext (by omega))
      rw [hsupp a (Sigma.mk k i) (Sigma.mk r u) hne, zero_mul]
    . intro h; exact False.elim (h (Finset.mem_univ k'))
  -- From layer `0`, `blockPow t k0` matches `M.evalPrefix t` for `t < d` and `M.eval` at `t = d`.
  let k0 : Fin d := Fin.mk 0 M.deg_ge_one
  have hw0 : w k0 = 1 := M.width_zero
  let z0 : Fin (w k0) := Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one)
  have hpref : forall (t : Nat) (ht : t < d) (j : Fin (w (Fin.mk t ht))),
      (B ^ t) (Sigma.mk k0 z0) (Sigma.mk (Fin.mk t ht) j) = M.evalPrefix t (Nat.le_of_lt ht) j := by
    intro t
    induction t with
    | zero =>
      intro ht j
      have hj0 : j = z0 := Fin.ext (by
        have h : w (Fin.mk 0 ht) = 1 := M.width_zero
        have := j.isLt; omega)
      subst hj0
      rw [pow_zero, Matrix.one_apply_eq]
      rfl
    | succ t ih =>
      intro ht j
      have htd : t < d := by omega
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (Fin.mk t htd)]
      . rw [M.evalPrefix_succ t (Nat.le_of_lt ht) j]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ih htd r]
        congr 1
        simp only [B, Matrix.of_apply, homogIMMCyclicEntry]
        have hmod : t + 1 = (t + 1) % d := (Nat.mod_eq_of_lt ht).symm
        rw [dite_eq_left hmod]
        rfl
      . intro k _ hk
        apply Finset.sum_eq_zero; intro r _
        have hne : Ne k.val ((0 + t) % d) := by
          rw [zero_add, Nat.mod_eq_of_lt htd]
          exact fun hv => hk (Fin.ext hv)
        rw [hsupp t (Sigma.mk k0 z0) (Sigma.mk k r) hne, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
  have hfull0 : (B ^ d) (Sigma.mk k0 z0) (Sigma.mk k0 z0) = M.eval := by
    have hdm : Exists fun p : Nat => d = p + 1 := Exists.intro (d - 1) (by have := M.deg_ge_one; omega)
    cases hdm with
    | intro p hp =>
      have hpd : p < d := by omega
      have hBdp : B ^ d = B ^ p * B := by
        rw [congrArg (fun t => B ^ t) hp, pow_succ]
      rw [hBdp, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (Fin.mk p hpd)]
      . have hmod : 0 = (p + 1) % d := by rw [<- hp, Nat.mod_self]
        have htr : Finset.sum Finset.univ (fun r : Fin (w (Fin.mk p hpd)) =>
              (B ^ p) (Sigma.mk k0 z0) (Sigma.mk (Fin.mk p hpd) r) *
                B (Sigma.mk (Fin.mk p hpd) r) (Sigma.mk k0 z0)) =
            Finset.sum Finset.univ (fun r : Fin (M.width (Fin.mk p (by omega))) =>
              M.evalPrefix p (Nat.le_of_lt hpd) r *
                linToPoly (M.factors (Fin.mk p hpd) r
                  (Fin.mk 0 (by
                    have hsucc : (Fin.mk p hpd).succ = Fin.mk d (Nat.lt_succ_self d) := Fin.ext hp.symm
                    rw [hsucc, M.width_last]; exact Nat.zero_lt_one)))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hpref p hpd r]
          congr 1
          simp only [B, Matrix.of_apply, homogIMMCyclicEntry]
          rw [dite_eq_left hmod]
        rw [htr]
        let j0 : Fin (M.width (Fin.mk (p + 1) (by omega))) :=
          Fin.mk 0 (by
            have hEq : Fin.mk (p + 1) (by omega) = Fin.mk d (Nat.lt_succ_self d) := Fin.ext hp.symm
            rw [hEq, M.width_last]; exact Nat.zero_lt_one)
        have hstep := M.evalPrefix_succ p (by omega) j0
        have heq : M.eval = M.evalPrefix (p + 1) (by omega) j0 := by
          unfold HomogIMM.eval RectIMM.eval HomogIMM.evalPrefix
          have hd_eq : M.toRectIMM.len = p + 1 := hp
          cases hd_eq
          rfl
        rw [heq, hstep]
      . intro k _ hk
        apply Finset.sum_eq_zero; intro r _
        have hne : Ne k.val ((0 + p) % d) := by
          rw [zero_add, Nat.mod_eq_of_lt hpd]
          exact fun hv => hk (Fin.ext hv)
        rw [hsupp p (Sigma.mk k0 z0) (Sigma.mk k r) hne, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
  -- Trace layer by layer via `Matrix.trace_mul_comm`.
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_sigma]
  have hlayer : forall k : Fin d,
      Finset.sum Finset.univ (fun i : Fin (w k) => (B ^ d) (Sigma.mk k i) (Sigma.mk k i)) =
        M.eval := by
    intro k
    have hda : d = (d - k.val) + k.val := by have := k.isLt; omega
    have hda' : d = k.val + (d - k.val) := by have := k.isLt; omega
    have hmod1 : k0.val = (k.val + (d - k.val)) % d := by
      dsimp only [k0]
      rw [show k.val + (d - k.val) = d by have := k.isLt; omega, Nat.mod_self]
    have hmod2 : k.val = (k0.val + k.val) % d := by
      dsimp only [k0]
      rw [zero_add, Nat.mod_eq_of_lt k.isLt]
    have htr1 : Finset.sum Finset.univ
        (fun i : Fin (w k) => (B ^ d) (Sigma.mk k i) (Sigma.mk k i)) =
        Matrix.trace (blockPow d k k) := rfl
    rw [htr1]
    have hfac1 : blockPow d k k = blockPow (d - k.val) k k0 * blockPow k.val k0 k := by
      conv_lhs => rw [hda]
      exact hblock_mul (d - k.val) k.val k k0 k hmod1
    have hfac2 : blockPow d k0 k0 = blockPow k.val k0 k * blockPow (d - k.val) k k0 := by
      conv_lhs => rw [hda']
      exact hblock_mul k.val (d - k.val) k0 k k0 hmod2
    rw [hfac1, Matrix.trace_mul_comm, <- hfac2]
    unfold Matrix.trace Matrix.diag
    rw [Finset.sum_eq_single z0]
    . exact hfull0
    . intro r _ hr
      exfalso
      have hlt : r.val < 1 := by rw [<- hw0]; exact r.isLt
      exact hr (Fin.ext (by dsimp [z0]; omega))
    . intro h; exact False.elim (h (Finset.mem_univ z0))
  have hsum : Finset.sum Finset.univ
      (fun k : Fin d => Finset.sum Finset.univ
        (fun i : Fin (w k) => (B ^ d) (Sigma.mk k i) (Sigma.mk k i))) =
      Finset.sum Finset.univ (fun _ : Fin d => M.eval) :=
    Finset.sum_congr rfl fun k _ => hlayer k
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    <- map_natCast MvPolynomial.C d]

/-- Scaling the closing layer `d - 1` of a `HomogIMM` by `c` scales its output by `c`. -/
def homogIMMScaleLastLayer {R : Type*} [CommRing R] {sigma : Type*} {d : Nat}
    (M : HomogIMM R sigma d) (c : R) : HomogIMM R sigma d where
  deg_ge_one := M.deg_ge_one
  width := M.width
  width_zero := M.width_zero
  width_last := M.width_last
  factors := fun k =>
    if k.val + 1 = d then
      Matrix.of fun i j s => c * M.factors k i j s
    else M.factors k

/-- `homogIMMScaleLastLayer M c` preserves `size`. -/
theorem homogIMMScaleLastLayer_size {R : Type*} [CommRing R] {sigma : Type*} {d : Nat}
    (M : HomogIMM R sigma d) (c : R) :
    (homogIMMScaleLastLayer M c).size = M.size := rfl

/-- `homogIMMScaleLastLayer M c` scales `M.eval` by `MvPolynomial.C c`. -/
theorem homogIMMScaleLastLayer_eval {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) (c : R) :
    (homogIMMScaleLastLayer M c).eval = MvPolynomial.C c * M.eval := by
  have hpref : forall (k : Nat) (hk : k < d)
      (j : Fin (M.width (Fin.mk k (by omega)))),
      (homogIMMScaleLastLayer M c).evalPrefix k (Nat.le_of_lt hk) j =
        M.evalPrefix k (Nat.le_of_lt hk) j := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk j
      rw [(homogIMMScaleLastLayer M c).evalPrefix_succ k (by omega) j, M.evalPrefix_succ k (by omega) j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (by omega) i]
      have hne : Ne (k + 1) d := by omega
      simp [homogIMMScaleLastLayer, hne]
  have hdm : Exists fun p : Nat => d = p + 1 :=
    Exists.intro (d - 1) (by have := M.deg_ge_one; omega)
  cases hdm with
  | intro p hp =>
    subst hp
    let j0 : Fin (M.width (Fin.mk (p + 1) (Nat.lt_succ_self (p + 1)))) :=
      Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one)
    change (homogIMMScaleLastLayer M c).evalPrefix (p + 1) (le_refl (p + 1)) j0 =
      MvPolynomial.C c * M.evalPrefix (p + 1) (le_refl (p + 1)) j0
    rw [(homogIMMScaleLastLayer M c).evalPrefix_succ p (le_refl (p + 1)) j0,
      M.evalPrefix_succ p (le_refl (p + 1)) j0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpref p (Nat.lt_succ_self p) i]
    have hfac : (homogIMMScaleLastLayer M c).factors (Fin.mk p (Nat.lt_succ_self p)) i j0 =
        fun s => c * M.factors (Fin.mk p (Nat.lt_succ_self p)) i j0 s := by
      simp only [homogIMMScaleLastLayer, ite_true]
      rfl
    rw [hfac, linToPoly_smul]
    ring

/-- Over any field `F` with `(d : F) != 0`, convert a degree-`d` `HomogIMM` into a `HomogMatPow`
of the exact same size `M.size`. -/
noncomputable def homogIMMToHomogMatPow {F : Type*} [Field F] {sigma : Type*} {d : Nat}
    (M : HomogIMM F sigma d) : HomogMatPow F sigma d M.size where
  deg_ge_one := M.deg_ge_one
  size_ge_one := M.size_ge_one
  mat := homogIMMToCyclicMat (homogIMMScaleLastLayer M (Inv.inv (d : F)))

/-- `homogIMMToHomogMatPow M` computes `M.eval` whenever `(d : F) != 0`. -/
theorem homogIMMToHomogMatPow_eval {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM F sigma d) (hd : Ne (d : F) 0) :
    (homogIMMToHomogMatPow M).eval = M.eval := by
  change Matrix.trace
    ((Matrix.of fun a b =>
      linToPoly (homogIMMToCyclicMat (homogIMMScaleLastLayer M (Inv.inv (d : F))) a b)) ^ d) = M.eval
  rw [homogIMM_trace_toCyclicMat_pow (homogIMMScaleLastLayer M (Inv.inv (d : F))),
    homogIMMScaleLastLayer_eval M, <- mul_assoc, <- map_mul, field_mul_inv_cancel hd,
    map_one, one_mul]

/-- Universality of `HomogMatPow` over fields where `(d : F) != 0`. -/
theorem exists_hasHomogMatPow {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {d : Nat} (hd1 : 1 <= d) (hdF : Ne (d : F) 0)
    {P : MvPolynomial sigma F} (hP : P.IsHomogeneous d) :
    Exists fun n : Nat => HasHomogMatPow F d P n := by
  cases exists_hasHomogIMM hd1 hP with
  | intro n h =>
    cases h with
    | intro M hM =>
      refine Exists.intro M.size (Exists.intro (homogIMMToHomogMatPow M) ?_)
      rw [homogIMMToHomogMatPow_eval M hdF, hM.2]

/-- Repaired Remark 4.5 upper bound: over any field `F` with `(d : F) != 0`,
`hmpc F d P <= himmc F d P` for every degree-`d` homogeneous polynomial `P` (`1 <= d`). -/
theorem remark45_hmpc_le_himmc {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {d : Nat} (hd1 : 1 <= d) (hdF : Ne (d : F) 0)
    {P : MvPolynomial sigma F} (hP : P.IsHomogeneous d) :
    hmpc F d P <= himmc F d P := by
  cases Nat.sInf_mem (exists_hasHomogIMM hd1 hP) with
  | intro M hM =>
    have hpow : HasHomogMatPow F d P M.size :=
      Exists.intro (homogIMMToHomogMatPow M) (by rw [homogIMMToHomogMatPow_eval M hdF, hM.2])
    have hsize : M.size = himmc F d P := hM.1
    rw [<- hsize]
    exact Nat.sInf_le hpow

/-- Sharpness witness for Remark 4.5 characteristic obstruction: over `ZMod 2`, `X 0 * X 1`
admits no degree-`2` `HomogMatPow` representation of any size `n`, because the `X 0 * X 1`
coefficient of `trace(A ^ 2)` vanishes identically in characteristic `2`. -/
theorem remark45_char2_obstruction_witness (n : Nat) :
    Not (HasHomogMatPow (ZMod 2) 2
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) *
        MvPolynomial.X (1 : Fin 2)) n) := by
  intro h
  cases h with
  | intro M hM =>
    let mon : Finsupp (Fin 2) Nat := Finsupp.single 0 1 + Finsupp.single 1 1
    have hcoeff_rhs :
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) *
          MvPolynomial.X (1 : Fin 2)).coeff mon = 1 := by
      have h1 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) *
          MvPolynomial.X (1 : Fin 2) = MvPolynomial.monomial mon (1 : ZMod 2) := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [h1, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    have hlin_mul : forall (a b : Fin 2 -> ZMod 2),
        (linToPoly a * linToPoly b).coeff mon = a 0 * b 1 + a 1 * b 0 := by
      intro a b
      let x0 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
      let x1 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
      have hlin : forall (c : Fin 2 -> ZMod 2),
          linToPoly c = MvPolynomial.C (c 0) * x0 + MvPolynomial.C (c 1) * x1 := by
        intro c
        simp [linToPoly, Fin.sum_univ_two, x0, x1]
      rw [hlin a, hlin b]
      have hexp : (MvPolynomial.C (a 0) * x0 + MvPolynomial.C (a 1) * x1) *
          (MvPolynomial.C (b 0) * x0 + MvPolynomial.C (b 1) * x1) =
          MvPolynomial.monomial (Finsupp.single 0 2) (a 0 * b 0) +
          MvPolynomial.monomial mon (a 0 * b 1) +
          MvPolynomial.monomial mon (a 1 * b 0) +
          MvPolynomial.monomial (Finsupp.single 1 2) (a 1 * b 1) := by
        have h00 : x0 * x0 = MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
          dsimp only [x0]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, <- Finsupp.single_add]
        have h11 : x1 * x1 = MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
          dsimp only [x1]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, <- Finsupp.single_add]
        have h01 : x0 * x1 = MvPolynomial.monomial mon 1 := by
          dsimp only [x0, x1]
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [add_mul, mul_add, mul_add]
        have t1 : MvPolynomial.C (a 0) * x0 * (MvPolynomial.C (b 0) * x0) =
            MvPolynomial.monomial (Finsupp.single 0 2) (a 0 * b 0) := by
          calc _ = MvPolynomial.C (a 0 * b 0) * (x0 * x0) := by rw [map_mul]; ring
            _ = MvPolynomial.C (a 0 * b 0) * MvPolynomial.monomial (Finsupp.single 0 2) 1 := by rw [h00]
            _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
        have t2 : MvPolynomial.C (a 0) * x0 * (MvPolynomial.C (b 1) * x1) =
            MvPolynomial.monomial mon (a 0 * b 1) := by
          calc _ = MvPolynomial.C (a 0 * b 1) * (x0 * x1) := by rw [map_mul]; ring
            _ = MvPolynomial.C (a 0 * b 1) * MvPolynomial.monomial mon 1 := by rw [h01]
            _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
        have t3 : MvPolynomial.C (a 1) * x1 * (MvPolynomial.C (b 0) * x0) =
            MvPolynomial.monomial mon (a 1 * b 0) := by
          calc _ = MvPolynomial.C (a 1 * b 0) * (x0 * x1) := by rw [map_mul]; ring
            _ = MvPolynomial.C (a 1 * b 0) * MvPolynomial.monomial mon 1 := by rw [h01]
            _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
        have t4 : MvPolynomial.C (a 1) * x1 * (MvPolynomial.C (b 1) * x1) =
            MvPolynomial.monomial (Finsupp.single 1 2) (a 1 * b 1) := by
          calc _ = MvPolynomial.C (a 1 * b 1) * (x1 * x1) := by rw [map_mul]; ring
            _ = MvPolynomial.C (a 1 * b 1) * MvPolynomial.monomial (Finsupp.single 1 2) 1 := by rw [h11]
            _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [t1, t2, t3, t4]
        ring
      have hne0 : Ne (Finsupp.single (0 : Fin 2) 2) mon := by
        intro heq
        have := congrArg (fun f : Finsupp (Fin 2) Nat => f 0) heq
        simp [mon] at this
      have hne1 : Ne (Finsupp.single (1 : Fin 2) 2) mon := by
        intro heq
        have := congrArg (fun f : Finsupp (Fin 2) Nat => f 1) heq
        simp [mon] at this
      rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
      change (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (a 0 * b 0)).coeff mon +
        (MvPolynomial.monomial mon (a 0 * b 1)).coeff mon +
        (MvPolynomial.monomial mon (a 1 * b 0)).coeff mon +
        (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (a 1 * b 1)).coeff mon = _
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right hne0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne1, zero_add, add_zero]
    have hcoeff_lhs : M.eval.coeff mon = 0 := by
      unfold HomogMatPow.eval Matrix.trace Matrix.diag
      rw [pow_two]
      simp only [Matrix.mul_apply, Matrix.of_apply, MvPolynomial.coeff_sum]
      have h1 : Finset.sum Finset.univ (fun i : Fin n => Finset.sum Finset.univ (fun j : Fin n =>
            (linToPoly (M.mat i j) * linToPoly (M.mat j i)).coeff mon)) =
          Finset.sum Finset.univ (fun i : Fin n => Finset.sum Finset.univ (fun j : Fin n =>
            M.mat i j 0 * M.mat j i 1 + M.mat i j 1 * M.mat j i 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hlin_mul _ _
      rw [h1]
      simp_rw [Finset.sum_add_distrib]
      let S : ZMod 2 := Finset.sum Finset.univ (fun i : Fin n => Finset.sum Finset.univ
        (fun j : Fin n => M.mat i j 0 * M.mat j i 1))
      have hswap : Finset.sum Finset.univ (fun i : Fin n => Finset.sum Finset.univ (fun j : Fin n =>
            M.mat i j 1 * M.mat j i 0)) = S := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hswap]
      change S + S = 0
      have h2 : S + S = (2 : ZMod 2) * S := by ring
      rw [h2]
      have hz2 : (2 : ZMod 2) = 0 := by decide
      rw [hz2, zero_mul]
    have hcon := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) => p.coeff mon) hM
    rw [hcoeff_lhs, hcoeff_rhs] at hcon
    exact zero_ne_one hcon

/-- Formal partial derivative of a homogeneous linear form `linToPoly a` with respect to `u`
is the constant `C (a u)`. -/
private theorem pderiv_linToPoly {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] (u : sigma) (a : sigma -> R) :
    MvPolynomial.pderiv u (linToPoly a) = MvPolynomial.C (a u) := by
  unfold linToPoly
  rw [map_sum]
  rw [Finset.sum_eq_single u]
  . rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, MvPolynomial.pderiv_X_self,
      smul_eq_mul, mul_one]
  . intro s _ hsu
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      MvPolynomial.pderiv_X, Pi.single_eq_of_ne hsu, smul_zero]
  . intro h; exact False.elim (h (Finset.mem_univ u))

/-- Hessian entry of a product of two linear forms `linToPoly a * linToPoly b` at `0` is
`a u * b v + b u * a v`. -/
private theorem formalHessian_linToPoly_mul {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] (a b : sigma -> R) (u v : sigma) :
    formalHessian (linToPoly a * linToPoly b) (fun _ => (0 : R)) u v =
      a u * b v + b u * a v := by
  unfold formalHessian
  simp only [Matrix.of_apply]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_linToPoly, pderiv_linToPoly]
  rw [map_add, Derivation.leibniz, Derivation.leibniz,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, smul_zero, smul_zero, zero_add, zero_add,
    smul_eq_mul, smul_eq_mul, pderiv_linToPoly, pderiv_linToPoly]
  simp only [map_add, map_mul, MvPolynomial.eval_C]
  ring

/-- Sharpness witness refuting `himmc <= d * hmpc` for `n_0 = 1` `HomogIMM`: at `d = 2, n = 5`
over any field `F` with `(2 : F) != 0`, `P = trace(genericMatrix^2)` has `hmpc F 2 P <= 5`
while `14 <= himmc F 2 P` (so `2 * hmpc F 2 P < himmc F 2 P`). -/
theorem remark45_n0_one_himmc_gt_two_hmpc_witness {F : Type*} [Field F] (h2 : Ne (2 : F) 0) :
    let P : MvPolynomial (Prod (Fin 5) (Fin 5)) F := Matrix.trace ((genericMatrix F 5) ^ 2)
    hmpc F 2 P <= 5 /\ 14 <= himmc F 2 P /\ 2 * hmpc F 2 P < himmc F 2 P := by
  intro P
  let M0 : HomogMatPow F (Prod (Fin 5) (Fin 5)) 2 5 :=
    { deg_ge_one := by decide
      size_ge_one := by decide
      mat := fun i j s => if s = (i, j) then 1 else 0 }
  have hM0_eval : M0.eval = P := by
    unfold HomogMatPow.eval P
    congr 2
    apply Matrix.ext; intro i j
    simp only [M0, genericMatrix, Matrix.of_apply, linToPoly]
    rw [Finset.sum_eq_single (i, j)]
    . simp
    . intro s _ hs; simp [hs]
    . intro h; exact False.elim (h (Finset.mem_univ _))
  have hhmpc : hmpc F 2 P <= 5 := Nat.sInf_le (Exists.intro M0 hM0_eval)
  have hP_sum : P = Finset.sum Finset.univ (fun i : Fin 5 => Finset.sum Finset.univ (fun j : Fin 5 =>
      (MvPolynomial.X (i, j) : MvPolynomial (Prod (Fin 5) (Fin 5)) F) * MvPolynomial.X (j, i))) := by
    unfold P Matrix.trace Matrix.diag
    rw [pow_two]
    simp [genericMatrix, Matrix.mul_apply]
  have hHessP : forall (u v : Prod (Fin 5) (Fin 5)),
      formalHessian P (fun _ => (0 : F)) u v = if v = (u.2, u.1) then (2 : F) else 0 := by
    intro u v
    have hX : forall p : Prod (Fin 5) (Fin 5),
        (MvPolynomial.X p : MvPolynomial (Prod (Fin 5) (Fin 5)) F) =
          linToPoly (fun s => if s = p then (1 : F) else 0) := by
      intro p
      unfold linToPoly
      rw [Finset.sum_eq_single p]
      . simp
      . intro s _ hs; simp [hs]
      . intro h; exact False.elim (h (Finset.mem_univ p))
    unfold formalHessian
    simp only [Matrix.of_apply, hP_sum, map_sum]
    have hterm : forall i j : Fin 5,
        MvPolynomial.eval (fun _ => (0 : F))
          (MvPolynomial.pderiv v (MvPolynomial.pderiv u
            ((MvPolynomial.X (i, j) : MvPolynomial (Prod (Fin 5) (Fin 5)) F) *
              MvPolynomial.X (j, i)))) =
        (if u = (i, j) then (1 : F) else 0) * (if v = (j, i) then 1 else 0) +
        (if u = (j, i) then (1 : F) else 0) * (if v = (i, j) then 1 else 0) := by
      intro i j
      rw [hX (i, j), hX (j, i)]
      exact formalHessian_linToPoly_mul _ _ u v
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : Finset.sum Finset.univ (fun i : Fin 5 => Finset.sum Finset.univ (fun j : Fin 5 =>
          (if u = (i, j) then (1 : F) else 0) * (if v = (j, i) then 1 else 0))) =
        if v = (u.2, u.1) then 1 else 0 := by
      rw [Finset.sum_eq_single u.1]
      . rw [Finset.sum_eq_single u.2]
        . simp
        . intro j _ hj; have : Ne u (u.1, j) := fun h => hj (congrArg Prod.snd h).symm
          simp [this]
        . intro h; exact False.elim (h (Finset.mem_univ _))
      . intro i _ hi
        apply Finset.sum_eq_zero; intro j _
        have : Ne u (i, j) := fun h => hi (congrArg Prod.fst h).symm
        simp [this]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    have hs2 : Finset.sum Finset.univ (fun i : Fin 5 => Finset.sum Finset.univ (fun j : Fin 5 =>
          (if u = (j, i) then (1 : F) else 0) * (if v = (i, j) then 1 else 0))) =
        if v = (u.2, u.1) then 1 else 0 := by
      rw [Finset.sum_comm]
      exact hs1
    rw [hs1, hs2]
    by_cases hv : v = (u.2, u.1)
    . rw [ite_eq_left hv, ite_eq_left hv]; ring
    . rw [ite_eq_right hv, ite_eq_right hv, add_zero]
  have hrankP : (formalHessian P (fun _ => (0 : F))).rank = 25 := by
    let H := formalHessian P (fun _ => (0 : F))
    let Hinv : Matrix (Prod (Fin 5) (Fin 5)) (Prod (Fin 5) (Fin 5)) F :=
      Matrix.of fun u v => if v = (u.2, u.1) then Inv.inv (2 : F) else 0
    have hmul : H * Hinv = 1 := by
      apply Matrix.ext; intro u v
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (u.2, u.1)]
      . simp only [H, Hinv, hHessP, Matrix.of_apply, ite_true]
        by_cases huv : u = v
        . subst huv
          rw [ite_eq_left rfl, ite_eq_left rfl, field_mul_inv_cancel h2]
        . have hvne : Ne v (u.1, u.2) := fun h => huv h.symm
          rw [ite_eq_right hvne, ite_eq_right huv, mul_zero]
      . intro w _ hw
        simp only [H, hHessP, ite_eq_right hw, zero_mul]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    have hle1 : (1 : Matrix (Prod (Fin 5) (Fin 5)) (Prod (Fin 5) (Fin 5)) F).rank <= H.rank := by
      rw [<- hmul]; exact Matrix.rank_mul_le_left H Hinv
    have h1 : (1 : Matrix (Prod (Fin 5) (Fin 5)) (Prod (Fin 5) (Fin 5)) F).rank = 25 := by
      rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin]
    have hle2 : H.rank <= 25 := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Matrix.rank_le_card_height H
    change H.rank = 25
    omega
  have hlb : forall n : Nat, HasHomogIMM F 2 P n -> 14 <= n := by
    intro n hn
    cases hn with
    | intro M hM =>
      let k := M.width (Fin.mk 1 (by decide))
      have hw0 : M.width (Fin.mk 0 (by decide)).castSucc = 1 := M.width_zero
      have hw2 : M.width (Fin.mk 1 (by decide)).succ = 1 := M.width_last
      have hsize : M.size = 1 + k := by
        unfold HomogIMM.size
        rw [Fin.sum_univ_two]
        have h0' : M.width (Fin.castSucc (0 : Fin 2)) = 1 := M.width_zero
        rw [h0']
        rfl
      let i0 : Fin (M.width (Fin.mk 0 (by decide)).castSucc) :=
        Fin.mk 0 (by rw [hw0]; exact Nat.zero_lt_one)
      let j0 : Fin (M.width (Fin.mk 1 (by decide)).succ) :=
        Fin.mk 0 (by rw [hw2]; exact Nat.zero_lt_one)
      let L : Fin k -> Prod (Fin 5) (Fin 5) -> F :=
        fun t => M.factors (Fin.mk 0 (by decide)) i0 t
      let R' : Fin k -> Prod (Fin 5) (Fin 5) -> F :=
        fun t => M.factors (Fin.mk 1 (by decide)) t j0
      have hMeval : M.eval = Finset.sum Finset.univ (fun t : Fin k =>
          linToPoly (L t) * linToPoly (R' t)) := by
        unfold HomogIMM.eval RectIMM.eval HomogIMM.toRectIMM
        simp only [RectIMM.evalPrefix, Matrix.of_apply, AffineForm.toPoly_linear, one_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        rw [Finset.sum_eq_single (Fin.mk 0 (by rw [M.width_zero]; exact Nat.zero_lt_one))]
        . intro i _ hi
          exfalso
          have hlt : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt M.width_zero
          exact hi (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)))
        . intro h; exact False.elim (h (Finset.mem_univ _))
      let U : Matrix (Prod (Fin 5) (Fin 5)) (Sum (Fin k) (Fin k)) F :=
        Matrix.of fun u idx => match idx with | Sum.inl t => L t u | Sum.inr t => R' t u
      let V : Matrix (Sum (Fin k) (Fin k)) (Prod (Fin 5) (Fin 5)) F :=
        Matrix.of fun idx v => match idx with | Sum.inl t => R' t v | Sum.inr t => L t v
      have hfac : formalHessian P (fun _ => (0 : F)) = U * V := by
        apply Matrix.ext; intro u v
        rw [<- hM.2, hMeval]
        unfold formalHessian
        simp only [Matrix.of_apply, map_sum, Matrix.mul_apply, U, V, Fintype.sum_sum_type]
        rw [<- Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        exact formalHessian_linToPoly_mul (L t) (R' t) u v
      have hrk : (formalHessian P (fun _ => (0 : F))).rank <= 2 * k := by
        rw [hfac]
        calc (U * V).rank <= U.rank := Matrix.rank_mul_le_left U V
          _ <= Fintype.card (Sum (Fin k) (Fin k)) := Matrix.rank_le_card_width U
          _ = 2 * k := by rw [Fintype.card_sum, Fintype.card_fin]; omega
      omega
  have hP_hom : P.IsHomogeneous 2 := by
    rw [hP_sum]
    apply MvPolynomial.IsHomogeneous.sum; intro i _
    apply MvPolynomial.IsHomogeneous.sum; intro j _
    exact (MvPolynomial.isHomogeneous_X F (i, j)).mul (MvPolynomial.isHomogeneous_X F (j, i))
  have hhimmc : 14 <= himmc F 2 P := hlb _ (Nat.sInf_mem (exists_hasHomogIMM (by decide) hP_hom))
  exact And.intro hhmpc (And.intro hhimmc (by omega))

end Remark45


/-! ## Section 2: Column-Wise Multilinear IMMs & Local Submatrix Bounds (Theorems 2.4 & 2.6) -/

section MultilinearIMM

/-- A degree-`m` homogeneous IMM over `m x m` matrix variables is column-wise multilinear if
every factor matrix `M.factors k` uses variables from at most one column `col k`. -/
def IsColMultilinearIMM {R : Type*} [Zero R] {m : Nat}
    (M : HomogIMM R (Prod (Fin m) (Fin m)) m) : Prop :=
  Exists fun col : Fin m -> Fin m =>
    forall (k : Fin m) i j (r c : Fin m), Ne (M.factors k i j (r, c)) 0 -> c = col k

/-- Existence of a size-`n` column-wise multilinear `HomogIMM` computing `P`. -/
def HasColMultilinearIMM (R : Type*) [CommRing R] (m : Nat)
    (P : MvPolynomial (Prod (Fin m) (Fin m)) R) (n : Nat) : Prop :=
  Exists fun M : HomogIMM R (Prod (Fin m) (Fin m)) m =>
    IsColMultilinearIMM M /\ M.size = n /\ M.eval = P

/-- Minimum size of a column-wise multilinear homogeneous IMM computing `P`. -/
noncomputable def colMultilinearHimmc (R : Type*) [CommRing R] (m : Nat)
    (P : MvPolynomial (Prod (Fin m) (Fin m)) R) : Nat :=
  sInf { n : Nat | HasColMultilinearIMM R m P n }

/-- A degree-layered ABP of degree `m` over `m x m` matrix variables is column-wise multilinear
if every edge leaving layer `k` uses variables from at most one column `col k`. -/
def IsColMultilinearDegLayeredABP {R : Type*} [Zero R] {m n : Nat}
    (G : DegLayeredABP R (Prod (Fin m) (Fin m)) m n) : Prop :=
  Exists fun col : Fin m -> Fin m =>
    forall (u v : Fin n) (k : Fin m) (r c : Fin m),
      (G.toLayeredABP.layer u).val = k.val ->
      Ne ((G.toLayeredABP.edgeWeight u v).linCoeff (r, c)) 0 -> c = col k

/-- Existence of a size-`n` column-wise multilinear `DegLayeredABP` computing `P`. -/
def HasColMultilinearDegLayeredABP (R : Type*) [CommRing R] (m : Nat)
    (P : MvPolynomial (Prod (Fin m) (Fin m)) R) (n : Nat) : Prop :=
  Exists fun G : DegLayeredABP R (Prod (Fin m) (Fin m)) m n =>
    IsColMultilinearDegLayeredABP G /\ G.toLayeredABP.toABP.eval = P

/-- Minimum size of a column-wise multilinear degree-layered ABP computing `P`. -/
noncomputable def colMultilinearDlabpc (R : Type*) [CommRing R] (m : Nat)
    (P : MvPolynomial (Prod (Fin m) (Fin m)) R) : Nat :=
  sInf { n : Nat | HasColMultilinearDegLayeredABP R m P n }

/-- Exact size equivalence between column-wise multilinear `DegLayeredABP` and `HomogIMM`:
`HasColMultilinearDegLayeredABP R m P (n + 1) <-> HasColMultilinearIMM R m P n`. -/
theorem hasColMultilinearDegLayeredABP_succ_iff_hasColMultilinearIMM
    {R : Type*} [CommRing R] {m : Nat} {P : MvPolynomial (Prod (Fin m) (Fin m)) R} {n : Nat} :
    HasColMultilinearDegLayeredABP R m P (n + 1) <-> HasColMultilinearIMM R m P n := by
  constructor
  . intro h
    cases h with
    | intro G hG =>
      cases hG with
      | intro hcm hev =>
        cases hcm with
        | intro col hcol =>
          refine Exists.intro G.toHomogIMM (And.intro (Exists.intro col ?_) (And.intro ?_ ?_))
          . intro k i j r c hne
            let u := (G.toLayeredABP.equivLayer
              (Fin.mk k.val (by have := G.numLayers_eq; omega)) i)
            let v := (G.toLayeredABP.equivLayer
              (Fin.mk (k.val + 1) (by have := G.numLayers_eq; omega)) j)
            have hlu : (G.toLayeredABP.layer u.val).val = k.val := by
              have hmem := u.property
              simp only [LayeredABP.layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact congrArg Fin.val hmem
            exact hcol u.val v.val k r c hlu hne
          . rw [G.toHomogIMM_size]; omega
          . rw [G.toHomogIMM_eval, hev]
  . intro h
    cases h with
    | intro M hM =>
      cases hM with
      | intro hcm hrest =>
        cases hrest with
        | intro hsz hev =>
          subst hsz
          cases hcm with
          | intro col hcol =>
            refine Exists.intro M.toDegLayeredABP (And.intro (Exists.intro col ?_) ?_)
            . intro u v k r c hlu hne
              dsimp only [HomogIMM.toDegLayeredABP, RectIMM.toLayeredABP] at hlu hne
              by_cases hstep :
                  (M.toRectIMM.vertexEquiv.symm v).1.val = (M.toRectIMM.vertexEquiv.symm u).1.val + 1
              . rw [dite_eq_left hstep] at hne
                have hk_eq : Fin.mk (M.toRectIMM.vertexEquiv.symm u).1.val (by omega) = k :=
                  Fin.ext hlu
                have hgen : forall (k' : Fin m) (_ : k' = k)
                    (iu : Fin (M.width k'.castSucc)) (iv : Fin (M.width k'.succ)),
                    Ne (M.factors k' iu iv (r, c)) 0 -> c = col k := by
                  intro k' hk' iu iv h
                  subst hk'
                  exact hcol k' iu iv r c h
                exact hgen _ hk_eq _ _ hne
              . rw [dite_eq_right hstep] at hne
                exact False.elim (hne rfl)
            . rw [M.toDegLayeredABP_eval, hev]

/-! ### Grenet Column-Wise Multilinear IMM Upper Bound (`2^m - 1`) -/

-- Inversion count of a partial function `f : Fin k -> Fin m`.
private def partialInvCount {m k : Nat} (f : Fin k -> Fin m) : Nat :=
  (Finset.univ.filter (fun p : Prod (Fin k) (Fin k) => p.1 < p.2 /\ f p.2 < f p.1)).card

-- Sign of a permutation equals `(-1)^(inversion count)` in any commutative ring.
private theorem perm_sign_eq_neg_one_pow_invCount {R : Type*} [CommRing R] {m : Nat}
    (sigma : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign sigma : Int) : R) = (-1 : R) ^ partialInvCount (fun i => sigma i) := by
  have hparity : forall (tau : Equiv.Perm (Fin m)) (a b : Fin m), a < b ->
      (-1 : R) ^ partialInvCount (fun i => (tau * Equiv.swap a b) i) =
        -((-1 : R) ^ partialInvCount (fun i => tau i)) := by
    intro tau a b hab
    let invOf : (Fin m -> Fin m) -> Finset (Prod (Fin m) (Fin m)) := fun f =>
      Finset.univ.filter (fun p : Prod (Fin m) (Fin m) => p.1 < p.2 /\ f p.2 < f p.1)
    let f : Fin m -> Fin m := fun i => tau i
    let g : Fin m -> Fin m := fun i => (tau * Equiv.swap a b) i
    let sym : Prod (Fin m) (Fin m) -> Prod (Fin m) (Fin m) := fun p =>
      if p.1 = a /\ p.2 = b then p
      else if p.1 = a /\ a < p.2 /\ p.2 < b then (p.2, b)
      else if p.2 = b /\ a < p.1 /\ p.1 < b then (a, p.1)
      else (Equiv.swap a b p.1, Equiv.swap a b p.2)
    have hsw_a : Equiv.swap a b a = b := Equiv.swap_apply_left a b
    have hsw_b : Equiv.swap a b b = a := Equiv.swap_apply_right a b
    have hg_apply : forall i : Fin m, g i = f (Equiv.swap a b i) := fun _ => rfl
    -- Partition `Fin m x Fin m` into `(a, b)`, middle pairs `(a, k) / (k, b)`, and outer pairs.
    let mid : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => a < k /\ k < b)
    let isMidPair : Prod (Fin m) (Fin m) -> Prop := fun p =>
      (p.1 = a /\ a < p.2 /\ p.2 < b) \/ (p.2 = b /\ a < p.1 /\ p.1 < b)
    let isOuter : Prod (Fin m) (Fin m) -> Prop := fun p =>
      p.1 < p.2 /\ Ne p (a, b) /\ Not (isMidPair p)
    have hcard_split : forall h : Fin m -> Fin m,
        (invOf h).card =
          (if h b < h a then 1 else 0) +
          (Finset.sum mid (fun k => (if h k < h a then 1 else 0) + (if h b < h k then 1 else 0))) +
          (Finset.univ.filter (fun p : Prod (Fin m) (Fin m) => isOuter p /\ h p.2 < h p.1)).card := by
      intro h
      let S1 : Finset (Prod (Fin m) (Fin m)) :=
        Finset.univ.filter (fun p => p = (a, b) /\ h p.2 < h p.1)
      let S2 : Finset (Prod (Fin m) (Fin m)) :=
        Finset.univ.filter (fun p => isMidPair p /\ h p.2 < h p.1)
      let S3 : Finset (Prod (Fin m) (Fin m)) :=
        Finset.univ.filter (fun p => isOuter p /\ h p.2 < h p.1)
      have hunion : invOf h = Union.union S1 (Union.union S2 S3) := by
        ext p
        simp only [invOf, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, isOuter, isMidPair]
        constructor
        . intro hp
          by_cases h1 : p = (a, b)
          . exact Or.inl (And.intro h1 hp.2)
          . by_cases h2 : (p.1 = a /\ a < p.2 /\ p.2 < b) \/ (p.2 = b /\ a < p.1 /\ p.1 < b)
            . exact Or.inr (Or.inl (And.intro h2 hp.2))
            . exact Or.inr (Or.inr (And.intro (And.intro hp.1 (And.intro h1 h2)) hp.2))
        . intro hp
          cases hp with
          | inl h1 =>
            have h2 := h1.2
            rw [h1.1] at h2
            rw [h1.1]
            exact And.intro hab h2
          | inr h23 =>
            cases h23 with
            | inl h2 =>
              cases h2.1 with
              | inl hl => exact And.intro (by rw [hl.1]; exact hl.2.1) h2.2
              | inr hr => exact And.intro (by rw [hr.1]; exact hr.2.2) h2.2
            | inr h3 => exact And.intro h3.1.1 h3.2
      have hd23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]
        intro p hp2 hp3
        simp only [S2, S3, Finset.mem_filter, Finset.mem_univ, true_and, isOuter] at hp2 hp3
        exact hp3.1.2.2 hp2.1
      have hd123 : Disjoint S1 (Union.union S2 S3) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp23
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          isOuter, isMidPair] at hp1 hp23
        cases hp23 with
        | inl hp2 =>
          rw [hp1.1] at hp2
          cases hp2.1 with
          | inl hl => exact lt_irrefl b hl.2.2
          | inr hr => exact lt_irrefl a hr.2.1
        | inr hp3 => exact hp3.1.2.1 hp1.1
      rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd23, add_assoc]
      have hS1 : S1.card = if h b < h a then 1 else 0 := by
        by_cases hba : h b < h a
        . rw [ite_eq_left hba]
          have hse : S1 = {(a, b)} := by
            ext p
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact Iff.intro (fun hp => hp.1) (fun hp => by subst hp; exact And.intro rfl hba)
          rw [hse, Finset.card_singleton]
        . rw [ite_eq_right hba, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hp
          have h2 := hp.2
          rw [hp.1] at h2
          exact hba h2
      have hS2 : S2.card =
          Finset.sum mid (fun k => (if h k < h a then 1 else 0) + (if h b < h k then 1 else 0)) := by
        let S2L : Finset (Prod (Fin m) (Fin m)) :=
          Finset.univ.filter (fun p => (p.1 = a /\ a < p.2 /\ p.2 < b) /\ h p.2 < h p.1)
        let S2R : Finset (Prod (Fin m) (Fin m)) :=
          Finset.univ.filter (fun p => (p.2 = b /\ a < p.1 /\ p.1 < b) /\ h p.2 < h p.1)
        have hS2u : S2 = Union.union S2L S2R := by
          ext p
          simp only [S2, S2L, S2R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            isMidPair]
          tauto
        have hS2d : Disjoint S2L S2R := by
          rw [Finset.disjoint_left]
          intro p hpL hpR
          simp only [S2L, S2R, Finset.mem_filter, Finset.mem_univ, true_and] at hpL hpR
          rw [hpL.1.1] at hpR
          exact lt_irrefl a hpR.1.2.1
        rw [hS2u, Finset.card_union_of_disjoint hS2d, Finset.sum_add_distrib]
        have hL : S2L.card = Finset.sum mid (fun k => if h k < h a then 1 else 0) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have heq : S2L = (mid.filter (fun k => h k < h a)).image (fun k => (a, k)) := by
            ext p
            simp only [S2L, mid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            . intro hp
              refine Exists.intro p.2 (And.intro (And.intro hp.1.2 (by rw [<- hp.1.1]; exact hp.2))
                (Prod.ext hp.1.1.symm rfl))
            . intro hp
              cases hp with
              | intro k hk =>
                rw [<- hk.2]
                exact And.intro (And.intro rfl hk.1.1) hk.1.2
          rw [heq, Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]
        have hR : S2R.card = Finset.sum mid (fun k => if h b < h k then 1 else 0) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have heq : S2R = (mid.filter (fun k => h b < h k)).image (fun k => (k, b)) := by
            ext p
            simp only [S2R, mid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            . intro hp
              refine Exists.intro p.1 (And.intro (And.intro hp.1.2 (by rw [<- hp.1.1]; exact hp.2))
                (Prod.ext rfl hp.1.1.symm))
            . intro hp
              cases hp with
              | intro k hk =>
                rw [<- hk.2]
                exact And.intro (And.intro rfl hk.1.1) hk.1.2
          rw [heq, Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
        rw [hL, hR]
      rw [hS1, hS2]
    -- Outer pairs biject under `(u, v) |-> (swap a b u, swap a b v)`.
    have houter :
        (Finset.univ.filter (fun p : Prod (Fin m) (Fin m) => isOuter p /\ g p.2 < g p.1)).card =
        (Finset.univ.filter (fun p : Prod (Fin m) (Fin m) => isOuter p /\ f p.2 < f p.1)).card := by
      let sw : Prod (Fin m) (Fin m) -> Prod (Fin m) (Fin m) :=
        fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2)
      have hsw_invol : forall p, sw (sw p) = p := fun p =>
        Prod.ext (Equiv.swap_apply_self a b p.1) (Equiv.swap_apply_self a b p.2)
      have hsw_outer : forall p, isOuter p -> isOuter (sw p) := by
        intro p hp
        have hlt : p.1 < p.2 := hp.1
        have hne_ab : Ne p (a, b) := hp.2.1
        have hnm : Not (isMidPair p) := hp.2.2
        have hne_p1_b_if : p.1 = a -> b < p.2 := by
          intro h1
          have h2ne : Ne p.2 b := fun h2 => hne_ab (Prod.ext h1 h2)
          have hlt2 : a < p.2 := by rw [<- h1]; exact hlt
          by_contra hle
          have hltb : p.2 < b := lt_of_le_of_ne (not_lt.mp hle) h2ne
          exact hnm (Or.inl (And.intro h1 (And.intro hlt2 hltb)))
        have hne_p2_a_if : p.2 = b -> p.1 < a := by
          intro h2
          have h1ne : Ne p.1 a := fun h1 => hne_ab (Prod.ext h1 h2)
          have hlt1 : p.1 < b := by rw [<- h2]; exact hlt
          by_contra hle
          have hlta : a < p.1 := lt_of_le_of_ne (not_lt.mp hle) h1ne.symm
          exact hnm (Or.inr (And.intro h2 (And.intro hlta hlt1)))
        have hlt_sw : (sw p).1 < (sw p).2 := by
          dsimp only [sw]
          by_cases h1a : p.1 = a
          . have hb2 := hne_p1_b_if h1a
            have h2a : Ne p.2 a := ne_of_gt (lt_trans hab hb2)
            have h2b : Ne p.2 b := ne_of_gt hb2
            rw [h1a, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2a h2b]
            exact hb2
          . by_cases h1b : p.1 = b
            . have hbp2 : b < p.2 := by rw [<- h1b]; exact hlt
              have h2a : Ne p.2 a := ne_of_gt (lt_trans hab hbp2)
              have h2b : Ne p.2 b := ne_of_gt hbp2
              rw [h1b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2a h2b]
              exact lt_trans hab hbp2
            . rw [Equiv.swap_apply_of_ne_of_ne h1a h1b]
              by_cases h2a : p.2 = a
              . have hp1a : p.1 < a := by rw [<- h2a]; exact hlt
                rw [h2a, Equiv.swap_apply_left]
                exact lt_trans hp1a hab
              . by_cases h2b : p.2 = b
                . rw [h2b, Equiv.swap_apply_right]
                  exact hne_p2_a_if h2b
                . rw [Equiv.swap_apply_of_ne_of_ne h2a h2b]
                  exact hlt
        refine And.intro hlt_sw (And.intro ?_ ?_)
        . intro heq
          have hp1 : p.1 = b := by
            have h1 : Equiv.swap a b p.1 = a := congrArg Prod.fst heq
            have h2 := congrArg (Equiv.swap a b) h1
            simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using h2
          have hp2 : p.2 = a := by
            have h1 : Equiv.swap a b p.2 = b := congrArg Prod.snd heq
            have h2 := congrArg (Equiv.swap a b) h1
            simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using h2
          rw [hp1, hp2] at hlt
          exact lt_asymm hab hlt
        . intro hmid
          cases hmid with
          | inl hl =>
            have hp1 : p.1 = b := by
              have h1 : Equiv.swap a b p.1 = a := hl.1
              have h2 := congrArg (Equiv.swap a b) h1
              simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using h2
            have hbp2 : b < p.2 := by rw [<- hp1]; exact hlt
            have h2a : Ne p.2 a := ne_of_gt (lt_trans hab hbp2)
            have h2b : Ne p.2 b := ne_of_gt hbp2
            have hsw2 : (sw p).2 = p.2 := Equiv.swap_apply_of_ne_of_ne h2a h2b
            rw [hsw2] at hl
            exact lt_asymm hbp2 hl.2.2
          | inr hr =>
            have hp2 : p.2 = a := by
              have h1 : Equiv.swap a b p.2 = b := hr.1
              have h2 := congrArg (Equiv.swap a b) h1
              simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using h2
            have hp1a : p.1 < a := by rw [<- hp2]; exact hlt
            have h1a : Ne p.1 a := ne_of_lt hp1a
            have h1b : Ne p.1 b := ne_of_lt (lt_trans hp1a hab)
            have hsw1 : (sw p).1 = p.1 := Equiv.swap_apply_of_ne_of_ne h1a h1b
            rw [hsw1] at hr
            exact lt_asymm hp1a hr.2.1
      refine Finset.card_bij (fun p _ => sw p) ?_ ?_ ?_
      . intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact And.intro (hsw_outer p hp.1) hp.2
      . intro p1 _ p2 _ heq
        have := congrArg sw heq
        rw [hsw_invol, hsw_invol] at this
        exact this
      . intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Exists.intro (sw q) (Exists.intro ?_ (hsw_invol q))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine And.intro (hsw_outer q hq.1) ?_
        have hg1 : g (sw q).2 = f q.2 := by
          simp only [g, sw, hg_apply, Equiv.swap_apply_self]
        have hg2 : g (sw q).1 = f q.1 := by
          simp only [g, sw, hg_apply, Equiv.swap_apply_self]
        rw [hg1, hg2]
        exact hq.2
    -- Combine `(a, b)` flip and middle-pair parity invariance.
    have hflip_ab : (if g b < g a then 1 else 0) + (if f b < f a then 1 else 0) = 1 := by
      have hga : g a = f b := by simp [g, f, hsw_a]
      have hgb : g b = f a := by simp [g, f, hsw_b]
      have hne : Ne (f a) (f b) := fun h => ne_of_lt hab (tau.injective h)
      rw [hga, hgb]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . rw [ite_eq_left hlt, ite_eq_right (lt_asymm hlt)]
      . rw [ite_eq_right (lt_asymm hgt), ite_eq_left hgt]
    have hmid_even : forall k : Fin m, Membership.mem mid k ->
        ((if g k < g a then 1 else 0) + (if g b < g k then 1 else 0)) +
        ((if f k < f a then 1 else 0) + (if f b < f k then 1 else 0)) = 2 := by
      intro k hk
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hka : Ne k a := ne_of_gt hk.1
      have hkb : Ne k b := ne_of_lt hk.2
      have hgk : g k = f k := by simp [g, f, Equiv.swap_apply_of_ne_of_ne hka hkb]
      have hga : g a = f b := by simp [g, f, hsw_a]
      have hgb : g b = f a := by simp [g, f, hsw_b]
      rw [hgk, hga, hgb]
      have hne1 : Ne (f k) (f b) := fun h => hkb (tau.injective h)
      have hne2 : Ne (f a) (f k) := fun h => hka (tau.injective h).symm
      have hp1 : (if f k < f b then 1 else 0) + (if f b < f k then 1 else 0) = 1 := by
        rcases lt_or_gt_of_ne hne1 with h1 | h2
        . rw [ite_eq_left h1, ite_eq_right (lt_asymm h1)]
        . rw [ite_eq_right (lt_asymm h2), ite_eq_left h2]
      have hp2 : (if f a < f k then 1 else 0) + (if f k < f a then 1 else 0) = 1 := by
        rcases lt_or_gt_of_ne hne2 with h1 | h2
        . rw [ite_eq_left h1, ite_eq_right (lt_asymm h1)]
        . rw [ite_eq_right (lt_asymm h2), ite_eq_left h2]
      omega
    have hsum_odd :
        partialInvCount g + partialInvCount f =
          1 + 2 * (mid.card + (Finset.univ.filter (fun p => isOuter p /\ f p.2 < f p.1)).card) := by
      change (invOf g).card + (invOf f).card = _
      rw [hcard_split g, hcard_split f, houter]
      have hmidsum :
          Finset.sum mid (fun k => (if g k < g a then 1 else 0) + (if g b < g k then 1 else 0)) +
          Finset.sum mid (fun k => (if f k < f a then 1 else 0) + (if f b < f k then 1 else 0)) =
          2 * mid.card := by
        rw [<- Finset.sum_add_distrib]
        have hcon : Finset.sum mid (fun k =>
            ((if g k < g a then 1 else 0) + (if g b < g k then 1 else 0)) +
            ((if f k < f a then 1 else 0) + (if f b < f k then 1 else 0))) =
            Finset.sum mid (fun _ => 2) := Finset.sum_congr rfl hmid_even
        rw [hcon, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hpow_mul : (-1 : R) ^ (partialInvCount g + partialInvCount f) = -1 := by
      rw [hsum_odd, pow_add, pow_one, pow_mul]
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      rw [hsq, one_pow, mul_one]
    have hsq_f : (-1 : R) ^ partialInvCount f * (-1 : R) ^ partialInvCount f = 1 := by
      rw [<- pow_add, <- two_mul, pow_mul]
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      rw [hsq, one_pow]
    calc (-1 : R) ^ partialInvCount g
        = (-1 : R) ^ partialInvCount g *
            ((-1 : R) ^ partialInvCount f * (-1 : R) ^ partialInvCount f) := by
          rw [hsq_f, mul_one]
      _ = ((-1 : R) ^ (partialInvCount g + partialInvCount f)) * (-1 : R) ^ partialInvCount f := by
          rw [pow_add]; ring
      _ = -((-1 : R) ^ partialInvCount f) := by rw [hpow_mul]; ring
  induction sigma using Equiv.Perm.swap_induction_on' with
  | one =>
    have hzero : partialInvCount (fun i : Fin m => (1 : Equiv.Perm (Fin m)) i) = 0 := by
      unfold partialInvCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      exact lt_asymm hp.1 hp.2
    rw [hzero, pow_zero, map_one, Units.val_one, Int.cast_one]
  | mul_swap tau a b hne ih =>
    rw [map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul, ih]
    rcases lt_or_gt_of_ne hne with hab | hba
    . rw [hparity tau a b hab]
      simp
    . rw [Equiv.swap_comm, hparity tau b a hba]
      simp

-- `k`-element subsets of `Fin m` forming layer `k` of Grenet's IMM.
private def grenetLayerSubsets (m k : Nat) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard k

-- Canonical indexing `Fin (m.choose k) <-> { S // S in powersetCard k univ }`.
private noncomputable def grenetLayerEquiv (m k : Nat) :
    Equiv (Fin (m.choose k)) { S : Finset (Fin m) // Membership.mem (grenetLayerSubsets m k) S } :=
  (Fintype.equivFinOfCardEq (by simp [grenetLayerSubsets])).symm

-- Unified Grenet column-wise multilinear `HomogIMM` (`signed = false` for perm, `true` for det).
private noncomputable def grenetIMM (signed : Bool) (R : Type*) [CommRing R]
    (m : Nat) (hm : 1 <= m) : HomogIMM R (Prod (Fin m) (Fin m)) m where
  deg_ge_one := hm
  width := fun k => m.choose k.val
  width_zero := Nat.choose_zero_right m
  width_last := Nat.choose_self m
  factors := fun k => Matrix.of fun i j p =>
    let S := (grenetLayerEquiv m k.val i).val
    let T := (grenetLayerEquiv m (k.val + 1) j).val
    if p.2 = k /\ Not (Membership.mem S p.1) /\ insert p.1 S = T then
      if signed then (-1 : R) ^ (S.filter (fun x : Fin m => p.1 < x)).card else 1
    else 0

-- Size of `grenetIMM` is `2^m - 1`.
private theorem grenetIMM_size (signed : Bool) (R : Type*) [CommRing R]
    (m : Nat) (hm : 1 <= m) :
    (grenetIMM signed R m hm).size = 2 ^ m - 1 := by
  unfold HomogIMM.size grenetIMM
  dsimp only
  have hfull : Finset.sum Finset.univ (fun k : Fin (m + 1) => m.choose k.val) = 2 ^ m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => m.choose k) (m + 1), Nat.sum_range_choose m]
  rw [Fin.sum_univ_castSucc] at hfull
  simp only [Fin.val_castSucc, Fin.val_last, Nat.choose_self] at hfull
  have hpow : 1 <= 2 ^ m := Nat.one_le_two_pow
  change Finset.sum Finset.univ (fun k : Fin m => m.choose k.val) = 2 ^ m - 1
  omega

-- `grenetIMM` is column-wise multilinear with `col k = k`.
private theorem grenetIMM_isColMultilinear (signed : Bool) (R : Type*) [CommRing R]
    (m : Nat) (hm : 1 <= m) :
    IsColMultilinearIMM (grenetIMM signed R m hm) := by
  refine Exists.intro id ?_
  intro k i j r c hne
  by_cases hc : c = k
  . exact hc
  . exfalso
    apply hne
    dsimp only [grenetIMM, Matrix.of_apply]
    exact ite_eq_right (fun h => hc h.1)

-- Partial injections `f : Fin k -> Fin m` with exact image `S`.
private def partialPerms (m k : Nat) (S : Finset (Fin m)) : Finset (Fin k -> Fin m) :=
  Finset.univ.filter (fun f : Fin k -> Fin m => Finset.image f Finset.univ = S)

-- Any `f in partialPerms m k S` with `S.card = k` is injective.
private theorem partialPerms_injective {m k : Nat} {S : Finset (Fin m)}
    (hS : S.card = k) {f : Fin k -> Fin m} (hf : Membership.mem (partialPerms m k S) f) :
    Function.Injective f := by
  simp only [partialPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  have hcard : (Finset.image f Finset.univ).card = (Finset.univ : Finset (Fin k)).card := by
    rw [hf, hS, Finset.card_univ, Fintype.card_fin]
  have hinj := Finset.injOn_of_card_image_eq hcard
  intro a b hab
  exact hinj (Finset.mem_univ a) (Finset.mem_univ b) hab

-- Monomial (with optional sign) attached to a partial column assignment `f : Fin k -> Fin m`.
private noncomputable def partialTerm (signed : Bool) (R : Type*) [CommRing R]
    {m k : Nat} (hk : k <= m) (f : Fin k -> Fin m) :
    MvPolynomial (Prod (Fin m) (Fin m)) R :=
  (if signed then MvPolynomial.C ((-1 : R) ^ partialInvCount f) else 1) *
    Finset.prod Finset.univ
      (fun t : Fin k => MvPolynomial.X (f t, Fin.mk t.val (Nat.lt_of_lt_of_le t.isLt hk)))

-- Exact prefix evaluation of `grenetIMM`: layer `k` vertex `S` computes `sum_{f in partialPerms} term(f)`.
private theorem grenetIMM_evalPrefix (signed : Bool) (R : Type*) [CommRing R]
    (m : Nat) (hm : 1 <= m) :
    forall (k : Nat) (hk : k <= m) (j : Fin (m.choose k)),
      (grenetIMM signed R m hm).evalPrefix k hk j =
        Finset.sum (partialPerms m k (grenetLayerEquiv m k j).val)
          (fun f => partialTerm signed R hk f) := by
  intro k
  induction k with
  | zero =>
    intro hk j
    have hS0 : (grenetLayerEquiv m 0 j).val = Finset.empty := by
      have hmem := (grenetLayerEquiv m 0 j).property
      simp only [grenetLayerSubsets, Finset.mem_powersetCard] at hmem
      exact Finset.card_eq_zero.mp hmem.2
    have hpp : partialPerms m 0 (grenetLayerEquiv m 0 j).val = Finset.univ := by
      ext f
      simp only [partialPerms, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hS0]
      change Finset.image f Finset.univ = EmptyCollection.emptyCollection
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      cases Finset.mem_image.mp hx with
      | intro a _ => exact Fin.elim0 a
    rw [hpp, Finset.univ_unique]
    have hinv0 : partialInvCount (default : Fin 0 -> Fin m) = 0 := by
      unfold partialInvCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p; exact Fin.elim0 p.1
    change (1 : MvPolynomial (Prod (Fin m) (Fin m)) R) = _
    rw [Finset.sum_singleton]
    unfold partialTerm
    rw [hinv0, pow_zero, map_one, Finset.prod_eq_one (fun t _ => Fin.elim0 t)]
    by_cases hs : signed = true
    . simp [hs]
    . simp [hs]
  | succ k ih =>
    intro hk j
    let T := (grenetLayerEquiv m (k + 1) j).val
    have hTcard : T.card = k + 1 := by
      have hmem := (grenetLayerEquiv m (k + 1) j).property
      simp only [grenetLayerSubsets, Finset.mem_powersetCard] at hmem
      exact hmem.2
    rw [(grenetIMM signed R m hm).evalPrefix_succ k hk j]
    -- Collapse each factor `linToPoly` to either `0` or the unique inserted row `r in T`.
    let idxOf : { r : Fin m // Membership.mem T r } -> Fin (m.choose k) := fun r =>
      (grenetLayerEquiv m k).symm (Subtype.mk (T.erase r.val) (by
        simp only [grenetLayerSubsets, Finset.mem_powersetCard]
        exact And.intro (Finset.subset_univ _) (by rw [Finset.card_erase_of_mem r.property, hTcard]; omega)))
    have hidx_val : forall r : { r : Fin m // Membership.mem T r },
        (grenetLayerEquiv m k (idxOf r)).val = T.erase r.val := by
      intro r
      simp only [idxOf, Equiv.apply_symm_apply]
    have hlin_eq : forall i : Fin (m.choose k),
        linToPoly ((grenetIMM signed R m hm).factors (Fin.mk k hk) i j) =
          Finset.sum T.attach (fun r =>
            if i = idxOf r then
              (if signed then
                  MvPolynomial.C ((-1 : R) ^ ((T.erase r.val).filter (fun x => r.val < x)).card)
                else 1) *
                MvPolynomial.X (r.val, Fin.mk k hk)
            else 0) := by
      intro i
      let S := (grenetLayerEquiv m k i).val
      have hScard : S.card = k := by
        have hmem := (grenetLayerEquiv m k i).property
        simp only [grenetLayerSubsets, Finset.mem_powersetCard] at hmem
        exact hmem.2
      by_cases hsub : S <= T
      . have hdiff : (T \ S).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hTcard, hScard]; omega
        cases Finset.card_eq_one.mp hdiff with
        | intro r0 hr0 =>
          have hr0_mem : Membership.mem (T \ S) r0 := by rw [hr0]; exact Finset.mem_singleton_self r0
          have hr0T : Membership.mem T r0 := (Finset.mem_sdiff.mp hr0_mem).1
          have hr0S : Not (Membership.mem S r0) := (Finset.mem_sdiff.mp hr0_mem).2
          have hins : insert r0 S = T := by
            ext x
            by_cases hx : x = r0
            . subst hx; simp [hr0T]
            . simp only [Finset.mem_insert, hx, false_or]
              constructor
              . exact fun h => hsub h
              . intro hxT
                by_contra hxS
                have hxm : Membership.mem (T \ S) x := Finset.mem_sdiff.mpr (And.intro hxT hxS)
                rw [hr0, Finset.mem_singleton] at hxm
                exact hx hxm
          have hS_er : (grenetLayerEquiv m k i).val = T.erase r0 := by
            change S = T.erase r0
            rw [<- hins, Finset.erase_insert hr0S]
          have hi_eq : i = idxOf (Subtype.mk r0 hr0T) := by
            apply (grenetLayerEquiv m k).injective
            apply Subtype.ext
            rw [hidx_val]
            exact hS_er
          rw [Finset.sum_eq_single (Subtype.mk r0 hr0T)]
          . rw [ite_eq_left hi_eq]
            unfold linToPoly
            rw [Finset.sum_eq_single (r0, Fin.mk k hk)]
            . dsimp only [grenetIMM, Matrix.of_apply]
              have hcond : (Fin.mk k hk) = (Fin.mk k hk) /\
                  Not (Membership.mem (grenetLayerEquiv m k i).val r0) /\
                  insert r0 (grenetLayerEquiv m k i).val = (grenetLayerEquiv m (k + 1) j).val :=
                And.intro rfl (And.intro hr0S hins)
              rw [ite_eq_left hcond, hS_er]
              by_cases hs : signed = true
              . simp [hs]
              . simp [hs]
            . intro p _ hp
              dsimp only [grenetIMM, Matrix.of_apply]
              have hnot : Not (p.2 = Fin.mk k hk /\
                  Not (Membership.mem (grenetLayerEquiv m k i).val p.1) /\
                  insert p.1 (grenetLayerEquiv m k i).val = (grenetLayerEquiv m (k + 1) j).val) := by
                intro h
                have hp1 : p.1 = r0 := by
                  have hmem1 : Membership.mem (T \ S) p.1 := by
                    have hT' : insert p.1 S = T := h.2.2
                    rw [<- hT']
                    exact Finset.mem_sdiff.mpr (And.intro (Finset.mem_insert_self _ _) h.2.1)
                  rw [hr0, Finset.mem_singleton] at hmem1
                  exact hmem1
                exact hp (Prod.ext hp1 h.1)
              rw [ite_eq_right hnot, map_zero, zero_mul]
            . intro h; exact False.elim (h (Finset.mem_univ _))
          . intro r _ hr
            have hne : Ne i (idxOf r) := by
              intro heq
              have hv := congrArg (fun x => (grenetLayerEquiv m k x).val) heq
              rw [hidx_val, hS_er] at hv
              have hr_eq : r0 = r.val := by
                by_contra hnr
                have hmem : Membership.mem (T.erase r.val) r0 := Finset.mem_erase.mpr (And.intro hnr hr0T)
                rw [<- hv] at hmem
                exact (Finset.mem_erase.mp hmem).1 rfl
              exact hr (Subtype.ext hr_eq.symm)
            rw [ite_eq_right hne]
          . intro h; exact False.elim (h (Finset.mem_attach _ _))
      . have hsum0 : Finset.sum T.attach (fun r =>
            if i = idxOf r then
              (if signed then
                  MvPolynomial.C ((-1 : R) ^ ((T.erase r.val).filter (fun x => r.val < x)).card)
                else 1) *
                MvPolynomial.X (r.val, Fin.mk k hk)
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          have hne : Ne i (idxOf r) := by
            intro heq
            have hv := congrArg (fun x => (grenetLayerEquiv m k x).val) heq
            rw [hidx_val] at hv
            have hsub' : (grenetLayerEquiv m k i).val <= T := by
              rw [hv]; exact Finset.erase_subset r.val T
            exact hsub hsub'
          rw [ite_eq_right hne]
        rw [hsum0]
        unfold linToPoly
        apply Finset.sum_eq_zero; intro p _
        dsimp only [grenetIMM, Matrix.of_apply]
        have hnot : Not (p.2 = Fin.mk k hk /\
            Not (Membership.mem (grenetLayerEquiv m k i).val p.1) /\
            insert p.1 (grenetLayerEquiv m k i).val = (grenetLayerEquiv m (k + 1) j).val) := by
          intro h
          have hsub' : (grenetLayerEquiv m k i).val <= T := by
            have hT' : insert p.1 (grenetLayerEquiv m k i).val = T := h.2.2
            rw [<- hT']; exact Finset.subset_insert p.1 _
          exact hsub hsub'
        rw [ite_eq_right hnot, map_zero, zero_mul]
    have hlin_rew :
        Finset.sum Finset.univ (fun i : Fin (m.choose k) =>
          (grenetIMM signed R m hm).evalPrefix k (Nat.le_of_lt hk) i *
            linToPoly ((grenetIMM signed R m hm).factors (Fin.mk k hk) i j)) =
        Finset.sum Finset.univ (fun i : Fin (m.choose k) =>
          Finset.sum T.attach (fun r =>
            (grenetIMM signed R m hm).evalPrefix k (Nat.le_of_lt hk) i *
              if i = idxOf r then
                (if signed then
                    MvPolynomial.C ((-1 : R) ^ ((T.erase r.val).filter (fun x => r.val < x)).card)
                  else 1) *
                  MvPolynomial.X (r.val, Fin.mk k hk)
              else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlin_eq i, Finset.mul_sum]
    refine Eq.trans hlin_rew ?_
    rw [Finset.sum_comm]
    have hcollapse :
        Finset.sum T.attach (fun r =>
          Finset.sum Finset.univ (fun i : Fin (m.choose k) =>
            (grenetIMM signed R m hm).evalPrefix k (Nat.le_of_lt hk) i *
              if i = idxOf r then
                (if signed then
                    MvPolynomial.C ((-1 : R) ^ ((T.erase r.val).filter (fun x => r.val < x)).card)
                  else 1) *
                  MvPolynomial.X (r.val, Fin.mk k hk)
              else 0)) =
        Finset.sum T.attach (fun r =>
          Finset.sum (partialPerms m k (T.erase r.val)) (fun g =>
            partialTerm signed R hk (Fin.snoc g r.val))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (idxOf r)]
      . rw [ite_eq_left rfl, ih (Nat.le_of_lt hk) (idxOf r), hidx_val r, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hScard : (T.erase r.val).card = k := by
          rw [Finset.card_erase_of_mem r.property, hTcard]; omega
        have hginj : Function.Injective g := partialPerms_injective hScard hg
        have hgimg : Finset.image g Finset.univ = T.erase r.val := by
          simp only [partialPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact hg
        -- Inversion count of `Fin.snoc g r.val`.
        let snocg : Fin (k + 1) -> Fin m := Fin.snoc g r.val
        have hsnoc_cs : forall t : Fin k, snocg t.castSucc = g t := fun t => by
          simp [snocg]
        have hsnoc_last : snocg (Fin.last k) = r.val := by
          simp [snocg]
        have hinv_snoc : partialInvCount snocg =
            partialInvCount g + ((T.erase r.val).filter (fun x => r.val < x)).card := by
          unfold partialInvCount
          let P1 : Finset (Prod (Fin (k + 1)) (Fin (k + 1))) :=
            Finset.univ.filter (fun p => p.1 < p.2 /\ p.2 < Fin.last k /\
              snocg p.2 < snocg p.1)
          let P2 : Finset (Prod (Fin (k + 1)) (Fin (k + 1))) :=
            Finset.univ.filter (fun p => p.1 < p.2 /\ p.2 = Fin.last k /\
              snocg p.2 < snocg p.1)
          have hsplit :
              Finset.univ.filter (fun p : Prod (Fin (k + 1)) (Fin (k + 1)) =>
                p.1 < p.2 /\ snocg p.2 < snocg p.1) = Union.union P1 P2 := by
            ext p
            simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            . intro hp
              rcases lt_or_eq_of_le (Fin.le_last p.2) with hlt | heq
              . exact Or.inl (And.intro hp.1 (And.intro hlt hp.2))
              . exact Or.inr (And.intro hp.1 (And.intro heq hp.2))
            . intro hp
              cases hp with
              | inl h1 => exact And.intro h1.1 h1.2.2
              | inr h2 => exact And.intro h2.1 h2.2.2
          have hdisj : Disjoint P1 P2 := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [h2.2.1] at h1
            exact lt_irrefl _ h1.2.1
          rw [hsplit, Finset.card_union_of_disjoint hdisj]
          have hP1 : P1.card =
              (Finset.univ.filter (fun p : Prod (Fin k) (Fin k) => p.1 < p.2 /\ g p.2 < g p.1)).card := by
            refine Finset.card_bij
              (fun p hp =>
                (Fin.mk p.1.val (by
                  simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  have h1 : p.1.val < p.2.val := hp.1
                  have h2 : p.2.val < k := hp.2.1
                  omega),
                 Fin.mk p.2.val (by
                  simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  exact hp.2.1)))
              ?_ ?_ ?_
            . intro p hp
              simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hlt1 : p.1.val < k := lt_trans hp.1 hp.2.1
              have hlt2 : p.2.val < k := hp.2.1
              have hs1 : snocg p.1 = g (Fin.mk p.1.val hlt1) := by
                have heq : p.1 = (Fin.mk p.1.val hlt1).castSucc := Fin.ext rfl
                exact (congrArg snocg heq).trans (hsnoc_cs _)
              have hs2 : snocg p.2 = g (Fin.mk p.2.val hlt2) := by
                have heq : p.2 = (Fin.mk p.2.val hlt2).castSucc := Fin.ext rfl
                exact (congrArg snocg heq).trans (hsnoc_cs _)
              rw [hs1, hs2] at hp
              exact And.intro hp.1 hp.2.2
            . intro p1 hp1 p2 hp2 heq
              have h1 := congrArg (fun x => x.1.val) heq
              have h2 := congrArg (fun x => x.2.val) heq
              exact Prod.ext (Fin.ext h1) (Fin.ext h2)
            . intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              refine Exists.intro (q.1.castSucc, q.2.castSucc) (Exists.intro ?_ (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
              simp only [P1, snocg, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc]
              exact And.intro hq.1 (And.intro q.2.isLt hq.2)
          have hP2 : P2.card = ((T.erase r.val).filter (fun x => r.val < x)).card := by
            have hstep1 : P2.card = (Finset.univ.filter (fun t : Fin k => r.val < g t)).card := by
              refine Finset.card_bij
                (fun p hp => Fin.mk p.1.val (by
                  simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  have h1 : p.1.val < p.2.val := hp.1
                  rw [hp.2.1] at h1
                  exact h1))
                ?_ ?_ ?_
              . intro p hp
                simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hlt1 : p.1.val < k := by
                  have h1 : p.1.val < p.2.val := hp.1; rw [hp.2.1] at h1; exact h1
                have hs1 : snocg p.1 = g (Fin.mk p.1.val hlt1) := by
                  have heq : p.1 = (Fin.mk p.1.val hlt1).castSucc := Fin.ext rfl
                  exact (congrArg snocg heq).trans (hsnoc_cs _)
                have hs2 : snocg p.2 = r.val :=
                  (congrArg snocg hp.2.1).trans hsnoc_last
                rw [hs1, hs2] at hp
                exact hp.2.2
              . intro p1 hp1 p2 hp2 heq
                simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
                have h1 : p1.1.val = p2.1.val := congrArg (fun x : Fin k => x.val) heq
                exact Prod.ext (Fin.ext h1) (by rw [hp1.2.1, hp2.2.1])
              . intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                refine Exists.intro (t.castSucc, Fin.last k) (Exists.intro ?_ (Fin.ext rfl))
                simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and]
                exact And.intro t.isLt (by rw [hsnoc_last, hsnoc_cs]; exact ht)
            rw [hstep1]
            have himg : (Finset.univ.filter (fun t : Fin k => r.val < g t)).image g =
                (T.erase r.val).filter (fun x => r.val < x) := by
              rw [<- hgimg]
              ext x
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              . intro hx
                cases hx with
                | intro t ht =>
                  exact And.intro (Exists.intro t ht.2) (by rw [<- ht.2]; exact ht.1)
              . intro hx
                cases hx.1 with
                | intro t ht =>
                  exact Exists.intro t (And.intro (by rw [ht]; exact hx.2) ht)
            rw [<- himg, Finset.card_image_of_injective _ hginj]
          rw [hP1, hP2]
        unfold partialTerm
        have hprod :
            Finset.prod Finset.univ
              (fun t : Fin (k + 1) =>
                (MvPolynomial.X (snocg t, Fin.mk t.val (Nat.lt_of_lt_of_le t.isLt hk)) :
                  MvPolynomial (Prod (Fin m) (Fin m)) R)) =
            Finset.prod Finset.univ
              (fun t : Fin k =>
                (MvPolynomial.X (g t, Fin.mk t.val (Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hk))) :
                  MvPolynomial (Prod (Fin m) (Fin m)) R)) *
            MvPolynomial.X (r.val, Fin.mk k hk) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          . refine Finset.prod_congr rfl fun t _ => ?_
            simp [snocg, Fin.snoc_castSucc]
          . simp [snocg, Fin.snoc_last]
        change _ = (if signed then MvPolynomial.C ((-1 : R) ^ partialInvCount snocg) else 1) *
            Finset.prod Finset.univ
              (fun t : Fin (k + 1) =>
                (MvPolynomial.X (snocg t, Fin.mk t.val (Nat.lt_of_lt_of_le t.isLt hk)) :
                  MvPolynomial (Prod (Fin m) (Fin m)) R))
        rw [hprod, hinv_snoc]
        by_cases hs : signed = true
        . simp only [hs, ite_true, pow_add, map_mul]
          ring
        . simp only [hs, Bool.false_eq_true, ite_false]
          ring
      . intro i _ hi
        rw [ite_eq_right hi, mul_zero]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hcollapse]
    have hsig :
        Finset.sum T.attach (fun r =>
          Finset.sum (partialPerms m k (T.erase r.val)) (fun g =>
            partialTerm signed R hk (Fin.snoc g r.val))) =
        Finset.sum (T.attach.sigma (fun r => partialPerms m k (T.erase r.val)))
          (fun p => partialTerm signed R hk (Fin.snoc p.2 p.1.val)) :=
      (Finset.sum_sigma T.attach (fun r => partialPerms m k (T.erase r.val))
        (fun p => partialTerm signed R hk (Fin.snoc p.2 p.1.val))).symm
    rw [hsig]
    refine Finset.sum_bij
      (fun p _ => Fin.snoc p.2 p.1.val)
      ?_ ?_ ?_ ?_
    . intro p hp
      simp only [Finset.mem_sigma, Finset.mem_attach, true_and, partialPerms, Finset.mem_filter,
        Finset.mem_univ] at hp
      simp only [partialPerms, Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      . intro hx
        cases hx with
        | intro t ht =>
          rw [<- ht]
          let snocp : Fin (k + 1) -> Fin m := Fin.snoc p.2 p.1.val
          change Membership.mem T (snocp t)
          rcases Fin.lastCases (motive := fun t => Membership.mem T (snocp t))
              (by
                have hl : snocp (Fin.last k) = p.1.val := by simp [snocp]
                rw [hl]; exact p.1.property)
              (fun t' => by
                have hc : snocp t'.castSucc = p.2 t' := by simp [snocp]
                rw [hc]
                have hmem : Membership.mem (T.erase p.1.val) (p.2 t') := by
                  rw [<- hp]; exact Finset.mem_image_of_mem p.2 (Finset.mem_univ t')
                exact Finset.mem_of_mem_erase hmem) t with hmem
          exact hmem
      . intro hx
        by_cases hxr : x = p.1.val
        . exact Exists.intro (Fin.last k) (by rw [Fin.snoc_last, hxr])
        . have hmem : Membership.mem (Finset.image p.2 Finset.univ) x := by
            rw [hp]; exact Finset.mem_erase.mpr (And.intro hxr hx)
          cases Finset.mem_image.mp hmem with
          | intro t' ht' =>
            exact Exists.intro t'.castSucc (by rw [Fin.snoc_castSucc]; exact ht'.2)
    . intro p1 _ p2 _ heq
      have hr : p1.1 = p2.1 := Subtype.ext (by
        have := congrFun heq (Fin.last k)
        simpa [Fin.snoc_last] using this)
      cases p1 with
      | mk r1 g1 =>
        cases p2 with
        | mk r2 g2 =>
          dsimp at hr
          subst hr
          congr 1
          funext t
          have := congrFun heq t.castSucc
          simpa [Fin.snoc_castSucc] using this
    . intro f hf
      have hfinj : Function.Injective f := partialPerms_injective hTcard hf
      have hfimg : Finset.image f Finset.univ = T := by
        simp only [partialPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact hf
      let r : { r : Fin m // Membership.mem T r } := Subtype.mk (f (Fin.last k)) (by
        rw [<- hfimg]; exact Finset.mem_image_of_mem f (Finset.mem_univ (Fin.last k)))
      let g : Fin k -> Fin m := fun t => f t.castSucc
      refine Exists.intro (Sigma.mk r g) (Exists.intro ?_ ?_)
      . simp only [Finset.mem_sigma, Finset.mem_attach, true_and, partialPerms, Finset.mem_filter,
          Finset.mem_univ]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        . intro hx
          cases hx with
          | intro t ht =>
            refine And.intro ?_ ?_
            . intro hxr
              have hlast : t.castSucc = Fin.last k := hfinj (by
                have ht' : f t.castSucc = x := ht
                rw [ht', hxr])
              have hval := congrArg Fin.val hlast
              dsimp at hval
              have := t.isLt
              omega
            . rw [<- hfimg, <- ht]
              exact Finset.mem_image_of_mem f (Finset.mem_univ t.castSucc)
        . intro hx
          have hximg : Membership.mem (Finset.image f Finset.univ) x := by rw [hfimg]; exact hx.2
          cases Finset.mem_image.mp hximg with
          | intro t ht =>
            have hne_last : Ne t (Fin.last k) := fun hl => hx.1 (by rw [<- ht.2, hl])
            have hlt : t.val < k := by
              have h1 := t.isLt
              have h2 : Ne t.val k := fun hv => hne_last (Fin.ext hv)
              omega
            refine Exists.intro (Fin.mk t.val hlt) ?_
            have hcs : (Fin.mk t.val hlt).castSucc = t := Fin.ext rfl
            dsimp only [g]
            rw [hcs, ht.2]
      . funext t
        refine Fin.lastCases ?_ ?_ t
        . simp [Fin.snoc_last, r]
        . intro t'; simp [Fin.snoc_castSucc, g]
    . intro _ _; rfl

-- `grenetIMM false` computes `permPoly R m` and `grenetIMM true` computes `detPoly R m`.
private theorem grenetIMM_eval (signed : Bool) (R : Type*) [CommRing R]
    (m : Nat) (hm : 1 <= m) :
    (grenetIMM signed R m hm).eval = if signed then detPoly R m else permPoly R m := by
  let j0 : Fin (m.choose m) := Fin.mk 0 (by rw [Nat.choose_self]; exact Nat.zero_lt_one)
  have hSfull : (grenetLayerEquiv m m j0).val = Finset.univ := by
    have hmem := (grenetLayerEquiv m m j0).property
    simp only [grenetLayerSubsets, Finset.mem_powersetCard] at hmem
    exact Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hmem.2)
  change (grenetIMM signed R m hm).evalPrefix m (le_refl m) j0 = _
  rw [grenetIMM_evalPrefix signed R m hm m (le_refl m) j0, hSfull]
  have hbij :
      Finset.sum (partialPerms m m Finset.univ) (fun f => partialTerm signed R (le_refl m) f) =
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin m))) (fun sigma =>
        (if signed then MvPolynomial.C ((Equiv.Perm.sign sigma : Int) : R) else 1) *
          Finset.prod Finset.univ (fun t : Fin m => MvPolynomial.X (sigma t, t))) := by
    symm
    refine Finset.sum_bij (fun sigma _ => (fun i => sigma i)) ?_ ?_ ?_ ?_
    . intro sigma _
      simp only [partialPerms, Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact Exists.intro (sigma.symm x) (sigma.apply_symm_apply x)
    . intro s1 _ s2 _ heq
      exact Equiv.ext (congrFun heq)
    . intro f hf
      have hfinj : Function.Injective f := partialPerms_injective (by simp) hf
      let sigma : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      exact Exists.intro sigma (Exists.intro (Finset.mem_univ sigma) rfl)
    . intro sigma _
      unfold partialTerm
      congr 1
      by_cases hs : signed = true
      . simp only [hs, ite_true]
        rw [perm_sign_eq_neg_one_pow_invCount sigma]
      . simp [hs]
  rw [hbij]
  by_cases hs : signed = true
  . simp only [hs, ite_true, detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul, map_intCast]
  . simp only [hs, Bool.false_eq_true, ite_false, one_mul, permPoly, Matrix.permanent,
      genericMatrix, Matrix.of_apply]

/-- Grenet's size-`(2^m - 1)` column-wise multilinear `HomogIMM` computing `permPoly R m` over
every commutative ring `R` (`1 <= m`). -/
noncomputable def grenetPermIMM (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    HomogIMM R (Prod (Fin m) (Fin m)) m :=
  grenetIMM false R m hm

/-- The size of `grenetPermIMM R m hm` is `2^m - 1`. -/
theorem grenetPermIMM_size (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    (grenetPermIMM R m hm).size = 2 ^ m - 1 :=
  grenetIMM_size false R m hm

/-- `grenetPermIMM R m hm` is column-wise multilinear. -/
theorem grenetPermIMM_isColMultilinear (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    IsColMultilinearIMM (grenetPermIMM R m hm) :=
  grenetIMM_isColMultilinear false R m hm

/-- `grenetPermIMM R m hm` computes `permPoly R m` over every commutative ring `R`. -/
theorem grenetPermIMM_eval (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    (grenetPermIMM R m hm).eval = permPoly R m := by
  simpa [grenetPermIMM] using grenetIMM_eval false R m hm

/-- Grenet's signed size-`(2^m - 1)` column-wise multilinear `HomogIMM` computing `detPoly R m`
over every commutative ring `R` (`1 <= m`). -/
noncomputable def grenetDetIMM (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    HomogIMM R (Prod (Fin m) (Fin m)) m :=
  grenetIMM true R m hm

/-- The size of `grenetDetIMM R m hm` is `2^m - 1`. -/
theorem grenetDetIMM_size (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    (grenetDetIMM R m hm).size = 2 ^ m - 1 :=
  grenetIMM_size true R m hm

/-- `grenetDetIMM R m hm` is column-wise multilinear. -/
theorem grenetDetIMM_isColMultilinear (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    IsColMultilinearIMM (grenetDetIMM R m hm) :=
  grenetIMM_isColMultilinear true R m hm

/-- `grenetDetIMM R m hm` computes `detPoly R m` over every commutative ring `R`. -/
theorem grenetDetIMM_eval (R : Type*) [CommRing R] (m : Nat) (hm : 1 <= m) :
    (grenetDetIMM R m hm).eval = detPoly R m := by
  simpa [grenetDetIMM] using grenetIMM_eval true R m hm

/-- Grenet upper bound for regular determinantal complexity of `permPoly`:
`rdc F (permPoly F m) <= 2^m - 1` over every field `F` (`1 <= m`). -/
theorem grenetPerm_rdc_le (F : Type*) [Field F] (m : Nat) (hm : 1 <= m) :
    rdc F (permPoly F m) <= 2 ^ m - 1 := by
  have hlabp : HasLayeredABP F (permPoly F m) (2 ^ m) := by
    have hpow : 1 <= 2 ^ m := Nat.one_le_two_pow
    have hsucc : 2 ^ m - 1 + 1 = 2 ^ m := by omega
    rw [<- hsucc]
    refine hasLayeredABP_succ_iff_hasRectIMM.mpr ?_
    refine Exists.intro (grenetPermIMM F m hm).toRectIMM (And.intro ?_ ?_)
    . exact grenetPermIMM_size F m hm
    . exact grenetPermIMM_eval F m hm
  have hzero : MvPolynomial.eval (fun _ : Prod (Fin m) (Fin m) => (0 : F)) (permPoly F m) = 0 := by
    have h0 : (fun _ : Prod (Fin m) (Fin m) => (0 : F)) = Function.uncurry (0 : Matrix (Fin m) (Fin m) F) :=
      rfl
    rw [h0, eval_permPoly, Matrix.permanent]
    apply Finset.sum_eq_zero; intro sigma _
    exact Finset.prod_eq_zero (Finset.mem_univ (Fin.mk 0 hm)) rfl
  have hreg := prop31_hasRegularDetRep_of_hasLayeredABP hlabp hzero
  exact Nat.sInf_le hreg

/-! ### Theorem 2.6: Local `L x R` Submatrix Rank Lower Bound & Theorem 2.4 -/

/-- A degree-`m` homogeneous IMM has the `I x J` submatrix of variables appearing only in its first
`L` factors `A_0, ..., A_{L-1}` if every later factor `A_k` (`L <= k`) has zero coefficient on
every `(i, j)` with `i in I` and `j in J`. -/
def HasSubmatrixOnlyInPrefix {R : Type*} [Zero R] {m : Nat}
    (M : HomogIMM R (Prod (Fin m) (Fin m)) m)
    (I J : Finset (Fin m)) (L : Nat) : Prop :=
  forall (k : Fin m) a b (i j : Fin m),
    L <= k.val -> Membership.mem I i -> Membership.mem J j -> M.factors k a b (i, j) = 0

-- Reverse-indexed suffix column vector `A_{d-r} * ... * A_{d-1}` of a `HomogIMM`.
private noncomputable def evalSuffixRev {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) :
    (r : Nat) -> (hr : r <= d) ->
      (Fin (M.width (Fin.mk (d - r) (by omega))) -> MvPolynomial sigma R)
  | 0, _ => fun _ => 1
  | r + 1, hr => fun i =>
      Finset.sum Finset.univ (fun j : Fin (M.width (Fin.mk (d - r) (by omega))) =>
        linToPoly (M.factors (Fin.mk (d - (r + 1)) (by omega)) i
          (Fin.mk j.val (by
            have h1 : (Fin.mk (d - (r + 1)) (by omega) : Fin d).succ =
                Fin.mk (d - r) (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
            rw [h1]; exact j.isLt))) *
          evalSuffixRev M r (Nat.le_of_lt hr) j)

-- Prefix-suffix factorization: `sum_i evalPrefix (d - r) i * evalSuffixRev r i = M.eval`.
private theorem evalPrefix_mul_evalSuffixRev {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {d : Nat} (M : HomogIMM R sigma d) :
    forall (r : Nat) (hr : r <= d),
      Finset.sum Finset.univ (fun i : Fin (M.width (Fin.mk (d - r) (by omega))) =>
        M.evalPrefix (d - r) (Nat.sub_le d r) i * evalSuffixRev M r hr i) = M.eval := by
  intro r
  induction r with
  | zero =>
    intro _
    have hwd : M.width (Fin.mk (d - 0) (by omega)) = 1 := M.width_last
    let j0 : Fin (M.width (Fin.mk (d - 0) (by omega))) := Fin.mk 0 (by rw [hwd]; exact Nat.zero_lt_one)
    rw [Finset.sum_eq_single j0]
    . simp only [evalSuffixRev, mul_one]; rfl
    . intro i _ hi
      exfalso
      have hlt : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt hwd
      exact hi (Fin.ext (by dsimp [j0]; omega))
    . intro h; exact False.elim (h (Finset.mem_univ j0))
  | succ r ih =>
    intro hr
    rw [<- ih (Nat.le_of_lt hr)]
    have hstep_gen : forall (k : Nat) (hk : k + 1 <= d) (t : Nat) (ht : t = k + 1)
        (j : Fin (M.width (Fin.mk t (by omega)))),
        M.evalPrefix t (by omega) j =
          Finset.sum Finset.univ (fun i : Fin (M.width (Fin.mk k (by omega))) =>
            M.evalPrefix k (by omega) i *
              linToPoly (M.factors (Fin.mk k (by omega)) i
                (Fin.mk j.val (by
                  have h1 : (Fin.mk k (by omega) : Fin d).succ =
                      Fin.mk t (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
                  rw [h1]; exact j.isLt)))) := by
      intro k hk t ht j
      subst ht
      exact M.evalPrefix_succ k hk j
    have hstep : forall j : Fin (M.width (Fin.mk (d - r) (by omega))),
        M.evalPrefix (d - r) (Nat.sub_le d r) j =
          Finset.sum Finset.univ (fun i : Fin (M.width (Fin.mk (d - (r + 1)) (by omega))) =>
            M.evalPrefix (d - (r + 1)) (Nat.sub_le d (r + 1)) i *
              linToPoly (M.factors (Fin.mk (d - (r + 1)) (by omega)) i
                (Fin.mk j.val (by
                  have h1 : (Fin.mk (d - (r + 1)) (by omega) : Fin d).succ =
                      Fin.mk (d - r) (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
                  rw [h1]; exact j.isLt)))) :=
      fun j => hstep_gen (d - (r + 1)) (by omega) (d - r) (by omega) j
    simp_rw [hstep, Finset.sum_mul, evalSuffixRev, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

-- Every entry of `M.evalPrefix k` is homogeneous of degree `k`.
private theorem homogIMM_evalPrefix_isHomogeneous {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] {d : Nat} (M : HomogIMM R sigma d) :
    forall (k : Nat) (hk : k <= d) (j : Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk)))),
      (M.evalPrefix k hk j).IsHomogeneous k := by
  intro k
  induction k with
  | zero =>
    intro _ _
    exact MvPolynomial.isHomogeneous_one sigma R
  | succ k ih =>
    intro hk j
    rw [M.evalPrefix_succ k hk j]
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact (ih (Nat.le_of_lt hk) i).mul (linToPoly_isHomogeneous _)

-- Restricting to variables satisfying `Q` via `aeval`.
private noncomputable def restrictVars {F : Type*} [Field F] {sigma : Type*}
    (Q : sigma -> Prop) [DecidablePred Q] :
    AlgHom F (MvPolynomial sigma F) (MvPolynomial sigma F) :=
  MvPolynomial.aeval (fun s => if Q s then MvPolynomial.X s else 0)

-- Degree-`L` component after specializing non-`Q` variables to constants equals `restrictVars Q`.
private theorem homogeneousComponent_aeval_const_outside {F : Type*} [Field F] {sigma : Type*}
    [DecidableEq sigma] (Q : sigma -> Prop) [DecidablePred Q]
    (phi : sigma -> MvPolynomial sigma F)
    (hQ : forall s, Q s -> phi s = MvPolynomial.X s)
    (hc : forall s, Not (Q s) -> Exists fun c : F => phi s = MvPolynomial.C c)
    {L : Nat} {f : MvPolynomial sigma F} (hf : f.IsHomogeneous L) :
    MvPolynomial.homogeneousComponent L (MvPolynomial.aeval phi f) = restrictVars Q f := by
  rw [f.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_w : Finsupp.degree d = L := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hd)
  have hd_deg : d.sum (fun _ k => k) = L := hd_w
  by_cases hall : forall s : sigma, Membership.mem d.support s -> Q s
  . have h1 : MvPolynomial.aeval phi (MvPolynomial.monomial d (f.coeff d)) =
        MvPolynomial.monomial d (f.coeff d) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [hQ s (hall s hs)]
    have h2 : restrictVars Q (MvPolynomial.monomial d (f.coeff d)) =
        MvPolynomial.monomial d (f.coeff d) := by
      unfold restrictVars
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [ite_eq_left (hall s hs)]
    rw [h1, h2]
    exact MvPolynomial.homogeneousComponent_eq_self
      (MvPolynomial.isHomogeneous_monomial (f.coeff d) hd_w)
  . have hex : Exists fun s0 : sigma => Membership.mem d.support s0 /\ Not (Q s0) := by
      by_contra hnone
      apply hall; intro s hs
      by_contra hns
      exact hnone (Exists.intro s (And.intro hs hns))
    cases hex with
    | intro s0 hs0 =>
      have hrhs : restrictVars Q (MvPolynomial.monomial d (f.coeff d)) = 0 := by
        unfold restrictVars
        rw [MvPolynomial.aeval_monomial, Finsupp.prod]
        have hzero : (if Q s0 then (MvPolynomial.X s0 : MvPolynomial sigma F) else 0) ^ d s0 = 0 := by
          rw [ite_eq_right hs0.2, zero_pow (Finsupp.mem_support_iff.mp hs0.1)]
        rw [Finset.prod_eq_zero hs0.1 hzero, mul_zero]
      rw [hrhs]
      -- Split `d.support` into `Q`-variables and non-`Q` variables; degree drops strictly below `L`.
      let dIn : Finsupp sigma Nat := d.filter Q
      have hdeg_lt : dIn.sum (fun _ k => k) < L := by
        rw [<- hd_deg]
        unfold Finsupp.sum
        have hsub : dIn.support <= d.support := by
          rw [Finsupp.support_filter]; exact Finset.filter_subset Q d.support
        have hnot : Not (Membership.mem dIn.support s0) := by
          simp [dIn, hs0.2]
        have hsub' : dIn.support <= d.support.erase s0 :=
          Finset.subset_erase.mpr (And.intro hsub hnot)
        have hle : Finset.sum dIn.support (fun s => dIn s) <=
            Finset.sum (d.support.erase s0) (fun s => d s) := by
          have h1 : Finset.sum dIn.support (fun s => dIn s) = Finset.sum dIn.support (fun s => d s) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hqs : Q s := (Finsupp.mem_support_iff.mp hs) |> fun hne => by
              by_contra hnq; exact hne (by simp [dIn, hnq])
            simp [dIn, hqs]
          rw [h1]
          exact Finset.sum_le_sum_of_subset hsub'
        have hpos : 0 < d s0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs0.1)
        have hsplit := Finset.add_sum_erase d.support (fun s => d s) hs0.1
        change Finset.sum dIn.support (fun s => dIn s) < Finset.sum d.support (fun s => d s)
        linarith
      have hlhs_td : (MvPolynomial.aeval phi (MvPolynomial.monomial d (f.coeff d))).totalDegree < L := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        rw [<- Finset.prod_filter_mul_prod_filter_not d.support Q]
        have hout_const : Exists fun c0 : F =>
            Finset.prod (d.support.filter (fun s => Not (Q s))) (fun s => (phi s) ^ d s) =
              MvPolynomial.C c0 := by
          have hstep : forall T : Finset sigma, (forall s, Membership.mem T s -> Not (Q s)) ->
              Exists fun c0 : F => Finset.prod T (fun s => (phi s) ^ d s) = MvPolynomial.C c0 := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro _; exact Exists.intro 1 (by simp)
            | insert a T ha ihT =>
              intro hT
              cases hc a (hT a (Finset.mem_insert_self a T)) with
              | intro ca hca =>
                cases ihT (fun s hs => hT s (Finset.mem_insert_of_mem hs)) with
                | intro cT hcT =>
                  refine Exists.intro (ca ^ d a * cT) ?_
                  rw [Finset.prod_insert ha, hca, hcT, map_mul, map_pow]
          exact hstep _ (fun s hs => (Finset.mem_filter.mp hs).2)
        cases hout_const with
        | intro c0 hc0 =>
          rw [hc0]
          have hin_mon : Finset.prod (d.support.filter Q) (fun s => (phi s) ^ d s) =
              MvPolynomial.monomial dIn (1 : F) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            have hsupp : dIn.support = d.support.filter Q := by
              ext s
              simp only [dIn, Finsupp.mem_support_iff, Finset.mem_filter, Finsupp.filter_apply]
              by_cases hq : Q s
              . simp [hq]
              . simp [hq]
            rw [hsupp]
            refine Finset.prod_congr rfl fun s hs => ?_
            have hq : Q s := (Finset.mem_filter.mp hs).2
            rw [hQ s hq]
            simp [dIn, hq]
          rw [hin_mon]
          have hmerge : MvPolynomial.C (f.coeff d) * (MvPolynomial.monomial dIn 1 * MvPolynomial.C c0) =
              MvPolynomial.monomial dIn (f.coeff d * c0) := by
            rw [mul_comm (MvPolynomial.monomial dIn 1), <- mul_assoc, <- map_mul,
              MvPolynomial.C_mul_monomial, mul_one]
          rw [hmerge]
          exact lt_of_le_of_lt (MvPolynomial.totalDegree_monomial_le dIn (f.coeff d * c0)) hdeg_lt
      exact MvPolynomial.homogeneousComponent_eq_zero L _ hlhs_td

-- Specialization of `evalSuffixRev` to constants whenever `HasSubmatrixOnlyInPrefix` holds.
private theorem evalSuffixRev_aeval_const {F : Type*} [Field F] {m L : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m)
    {I J : Finset (Fin m)} (hsub : HasSubmatrixOnlyInPrefix M I J L)
    (phi : Prod (Fin m) (Fin m) -> MvPolynomial (Prod (Fin m) (Fin m)) F)
    (hconst : forall p : Prod (Fin m) (Fin m),
      Not (Membership.mem I p.1 /\ Membership.mem J p.2) -> Exists fun c : F => phi p = MvPolynomial.C c) :
    forall (r : Nat) (hr : r <= m), L <= m - r ->
      forall (u : Fin (M.width (Fin.mk (m - r) (by omega)))),
        Exists fun c : F => MvPolynomial.aeval phi (evalSuffixRev M r hr u) = MvPolynomial.C c := by
  intro r
  induction r with
  | zero =>
    intro _ _ _
    exact Exists.intro 1 (by simp [evalSuffixRev])
  | succ r ih =>
    intro hr hL u
    simp only [evalSuffixRev, map_sum, map_mul]
    have hterm : forall j : Fin (M.width (Fin.mk (m - r) (by omega))),
        Exists fun c : F =>
          MvPolynomial.aeval phi (linToPoly (M.factors (Fin.mk (m - (r + 1)) (by omega)) u
            (Fin.mk j.val (by
              have h1 : (Fin.mk (m - (r + 1)) (by omega) : Fin m).succ =
                  Fin.mk (m - r) (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
              rw [h1]; exact j.isLt)))) *
            MvPolynomial.aeval phi (evalSuffixRev M r (Nat.le_of_lt hr) j) = MvPolynomial.C c := by
      intro j
      cases ih (Nat.le_of_lt hr) (by omega) j with
      | intro cj hcj =>
        have hlin_const : Exists fun cl : F =>
            MvPolynomial.aeval phi (linToPoly (M.factors (Fin.mk (m - (r + 1)) (by omega)) u
              (Fin.mk j.val (by
                have h1 : (Fin.mk (m - (r + 1)) (by omega) : Fin m).succ =
                    Fin.mk (m - r) (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
                rw [h1]; exact j.isLt)))) = MvPolynomial.C cl := by
          unfold linToPoly
          rw [map_sum]
          have hfin : forall T : Finset (Prod (Fin m) (Fin m)),
              Exists fun c : F => Finset.sum T (fun p =>
                MvPolynomial.aeval phi (MvPolynomial.C
                  (M.factors (Fin.mk (m - (r + 1)) (by omega)) u
                    (Fin.mk j.val (by
                      have h1 : (Fin.mk (m - (r + 1)) (by omega) : Fin m).succ =
                          Fin.mk (m - r) (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
                      rw [h1]; exact j.isLt)) p) * MvPolynomial.X p)) = MvPolynomial.C c := by
            intro T
            induction T using Finset.induction_on with
            | empty => exact Exists.intro 0 (by simp)
            | insert p T hp ihT =>
              cases ihT with
              | intro cT hcT =>
                rw [Finset.sum_insert hp, hcT, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
                  MvPolynomial.algebraMap_eq]
                by_cases hin : Membership.mem I p.1 /\ Membership.mem J p.2
                . let j' : Fin (M.width (Fin.mk (m - (r + 1)) (by omega) : Fin m).succ) :=
                    Fin.mk j.val (by
                      have h1 : (Fin.mk (m - (r + 1)) (by omega) : Fin m).succ =
                          Fin.mk (m - r) (by omega) := Fin.ext (by dsimp [Fin.succ]; omega)
                      rw [h1]; exact j.isLt)
                  have hz := hsub (Fin.mk (m - (r + 1)) (by omega)) u j' p.1 p.2 hL hin.1 hin.2
                  rw [hz, map_zero, zero_mul, zero_add]
                  exact Exists.intro cT rfl
                . cases hconst p hin with
                  | intro cp hcp =>
                    rw [hcp, <- map_mul, <- map_add]
                    exact Exists.intro _ rfl
          exact hfin Finset.univ
        cases hlin_const with
        | intro cl hcl =>
          rw [hcl, hcj, <- map_mul]
          exact Exists.intro (cl * cj) rfl
    choose c hc using hterm
    refine Exists.intro (Finset.sum Finset.univ c) ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hc j

-- Core Theorem 2.6 rank lower bound unified for `permPoly` (`signed = false`) and `detPoly` (`true`).
private theorem thm26_core_width_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (signed : Bool) (M : HomogIMM F (Prod (Fin m) (Fin m)) m)
    (heval : M.eval = if signed then detPoly F m else permPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = L) (hJ : J.card = R)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
      (by have h := Finset.card_le_univ I; rw [Fintype.card_fin] at h; omega))) := by
  have hLm : L <= m := by
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  let Q : Prod (Fin m) (Fin m) -> Prop := fun p => Membership.mem I p.1 /\ Membership.mem J p.2
  let Idx := { T : Finset (Fin m) // Membership.mem (J.powersetCard L) T }
  have hcard_idx : Fintype.card Idx = R.choose L := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hJ]
  -- For each `T in powersetCard L J`, pick bijections `piT : I <-> T` and `betaT : I^c <-> T^c`.
  let piT : (T : Idx) -> Equiv { i : Fin m // Membership.mem I i } { j : Fin m // Membership.mem T.val j } :=
    fun T => Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hI, (Finset.mem_powersetCard.mp T.property).2])
  let betaT : (T : Idx) ->
      Equiv { i : Fin m // Not (Membership.mem I i) } { j : Fin m // Not (Membership.mem T.val j) } :=
    fun T => Fintype.equivOfCardEq (by
      have h1 : Fintype.card { i : Fin m // Not (Membership.mem I i) } = (Finset.univ \ I).card := by
        rw [<- Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      have h2 : Fintype.card { j : Fin m // Not (Membership.mem T.val j) } = (Finset.univ \ T.val).card := by
        rw [<- Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp)
      rw [h1, h2, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
        hI, (Finset.mem_powersetCard.mp T.property).2])
  -- Construct `sigmaT : Equiv.Perm (Fin m)` with `sigmaT (piT i) = i` and `sigmaT (betaT i) = i`.
  let fwdT : (T : Idx) -> Fin m -> Fin m := fun T i =>
    if hi : Membership.mem I i then (piT T (Subtype.mk i hi)).val
    else (betaT T (Subtype.mk i hi)).val
  have hfwd_inj : forall T : Idx, Function.Injective (fwdT T) := by
    intro T i1 i2 heq
    dsimp only [fwdT] at heq
    by_cases h1 : Membership.mem I i1
    . by_cases h2 : Membership.mem I i2
      . rw [dite_eq_left h1, dite_eq_left h2] at heq
        have hsubeq := (piT T).injective (Subtype.ext heq)
        exact congrArg Subtype.val hsubeq
      . rw [dite_eq_left h1, dite_eq_right h2] at heq
        exact False.elim ((betaT T (Subtype.mk i2 h2)).property
          (by rw [<- heq]; exact (piT T (Subtype.mk i1 h1)).property))
    . by_cases h2 : Membership.mem I i2
      . rw [dite_eq_right h1, dite_eq_left h2] at heq
        exact False.elim ((betaT T (Subtype.mk i1 h1)).property
          (by rw [heq]; exact (piT T (Subtype.mk i2 h2)).property))
      . rw [dite_eq_right h1, dite_eq_right h2] at heq
        have hsubeq := (betaT T).injective (Subtype.ext heq)
        exact congrArg Subtype.val hsubeq
  let permT : Idx -> Equiv.Perm (Fin m) := fun T =>
    (Equiv.ofBijective (fwdT T) (Finite.injective_iff_bijective.mp (hfwd_inj T))).symm
  let phiT : Idx -> Prod (Fin m) (Fin m) -> MvPolynomial (Prod (Fin m) (Fin m)) F := fun T p =>
    if Membership.mem I p.1 /\ Membership.mem J p.2 then MvPolynomial.X p
    else if hi : Not (Membership.mem I p.1) then
      if p.2 = (betaT T (Subtype.mk p.1 hi)).val then 1 else 0
    else 0
  let monT : Idx -> Finsupp (Prod (Fin m) (Fin m)) Nat := fun T =>
    Finset.sum I.attach (fun i => Finsupp.single (i.val, (piT T i).val) 1)
  have hmonT_apply : forall (T : Idx) (p : Prod (Fin m) (Fin m)),
      monT T p = if hi : Membership.mem I p.1 then if p.2 = (piT T (Subtype.mk p.1 hi)).val then 1 else 0 else 0 := by
    intro T p
    unfold monT
    rw [Finsupp.finsetSum_apply]
    by_cases hi : Membership.mem I p.1
    . rw [dite_eq_left hi, Finset.sum_eq_single (Subtype.mk p.1 hi)]
      . by_cases hj : p.2 = (piT T (Subtype.mk p.1 hi)).val
        . have hpeq : ((Subtype.mk p.1 hi).val, (piT T (Subtype.mk p.1 hi)).val) = p :=
            Prod.ext rfl hj.symm
          rw [ite_eq_left hj, Finsupp.single_apply, ite_eq_left hpeq]
        . rw [ite_eq_right hj, Finsupp.single_apply,
            ite_eq_right (fun h => hj (congrArg Prod.snd h).symm)]
      . intro a _ ha
        rw [Finsupp.single_apply, ite_eq_right (fun h => ha (Subtype.ext (congrArg Prod.fst h)))]
      . intro h; exact False.elim (h (Finset.mem_attach _ _))
    . rw [dite_eq_right hi]
      apply Finset.sum_eq_zero; intro a _
      rw [Finsupp.single_apply, ite_eq_right (fun h => hi (by rw [<- congrArg Prod.fst h]; exact a.property))]
  -- Compute `aeval (phiT T) P` term-by-term over `Equiv.Perm (Fin m)`.
  let sgnOf : Equiv.Perm (Fin m) -> F := fun sigma =>
    if signed then ((Equiv.Perm.sign sigma : Int) : F) else 1
  have hP_expand : (if signed then detPoly F m else permPoly F m) =
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin m))) (fun sigma =>
        MvPolynomial.C (sgnOf sigma) *
          Finset.prod Finset.univ (fun i : Fin m => MvPolynomial.X (i, sigma.symm i))) := by
    have hprod_reindex : forall sigma : Equiv.Perm (Fin m),
        Finset.prod Finset.univ (fun j : Fin m =>
          (MvPolynomial.X (sigma j, j) : MvPolynomial (Prod (Fin m) (Fin m)) F)) =
        Finset.prod Finset.univ (fun i : Fin m => MvPolynomial.X (i, sigma.symm i)) := by
      intro sigma
      refine Fintype.prod_equiv sigma _ _ fun j => ?_
      simp
    by_cases hs : signed = true
    . simp only [hs, ite_true, detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply, sgnOf,
        Units.smul_def, zsmul_eq_mul, map_intCast]
      refine Finset.sum_congr rfl fun sigma _ => by rw [hprod_reindex sigma]
    . simp only [hs, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent, genericMatrix,
        Matrix.of_apply, sgnOf, map_one, one_mul]
      refine Finset.sum_congr rfl fun sigma _ => hprod_reindex sigma
  have haeval_term : forall (T : Idx) (sigma : Equiv.Perm (Fin m)),
      MvPolynomial.aeval (phiT T)
        (Finset.prod Finset.univ (fun i : Fin m =>
          (MvPolynomial.X (i, sigma.symm i) : MvPolynomial (Prod (Fin m) (Fin m)) F))) =
      if (forall (i : Fin m) (hi : Not (Membership.mem I i)),
            sigma.symm i = (betaT T (Subtype.mk i hi)).val) then
        MvPolynomial.monomial
          (Finset.sum I (fun i => Finsupp.single (i, sigma.symm i) 1)) (1 : F)
      else 0 := by
    intro T sigma
    rw [map_prod]
    simp only [MvPolynomial.aeval_X]
    by_cases hgood : forall (i : Fin m) (hi : Not (Membership.mem I i)),
        sigma.symm i = (betaT T (Subtype.mk i hi)).val
    . rw [ite_eq_left hgood]
      have hmemT : forall i : Fin m, Membership.mem I i -> Membership.mem T.val (sigma.symm i) := by
        intro i hi
        by_contra hnt
        let i0 := (betaT T).symm (Subtype.mk (sigma.symm i) hnt)
        have heq := hgood i0.val i0.property
        rw [(betaT T).apply_symm_apply] at heq
        have hi_eq : i0.val = i := sigma.symm.injective heq
        exact i0.property (by rw [hi_eq]; exact hi)
      have hsplit : Finset.prod (Finset.univ : Finset (Fin m)) (fun i => phiT T (i, sigma.symm i)) =
          Finset.prod I (fun i => phiT T (i, sigma.symm i)) *
          Finset.prod (Finset.univ \ I) (fun i => phiT T (i, sigma.symm i)) := by
        rw [<- Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      rw [hsplit]
      have hprod_out : Finset.prod (Finset.univ \ I) (fun i => phiT T (i, sigma.symm i)) = 1 := by
        apply Finset.prod_eq_one; intro i hi
        have hni : Not (Membership.mem I i) := (Finset.mem_sdiff.mp hi).2
        dsimp only [phiT]
        rw [ite_eq_right (fun h => hni h.1), dite_eq_left hni, ite_eq_left (hgood i hni)]
      have hprod_in : Finset.prod I (fun i => phiT T (i, sigma.symm i)) =
          MvPolynomial.monomial (Finset.sum I (fun i => Finsupp.single (i, sigma.symm i) 1)) (1 : F) := by
        have h1 : Finset.prod I (fun i => phiT T (i, sigma.symm i)) =
            Finset.prod I (fun i => MvPolynomial.monomial (Finsupp.single (i, sigma.symm i) 1) (1 : F)) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hj : Membership.mem J (sigma.symm i) :=
            (Finset.mem_powersetCard.mp T.property).1 (hmemT i hi)
          dsimp only [phiT]
          rw [ite_eq_left (And.intro hi hj)]
          rfl
        rw [h1]
        have hmon_prod : forall S : Finset (Fin m),
            Finset.prod S (fun i => MvPolynomial.monomial (Finsupp.single (i, sigma.symm i) 1) (1 : F)) =
              MvPolynomial.monomial (Finset.sum S (fun i => Finsupp.single (i, sigma.symm i) 1)) (1 : F) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ihS, MvPolynomial.monomial_mul_monomial, one_mul]
        exact hmon_prod I
      rw [hprod_out, mul_one, hprod_in]
    . rw [ite_eq_right hgood]
      have hex : Exists fun i : Fin m => Exists fun hi : Not (Membership.mem I i) =>
          Ne (sigma.symm i) (betaT T (Subtype.mk i hi)).val := by
        by_contra hnone
        apply hgood; intro i hi
        by_contra hne
        exact hnone (Exists.intro i (Exists.intro hi hne))
      cases hex with
      | intro i hi_rest =>
        cases hi_rest with
        | intro hi hne =>
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [phiT]
          rw [ite_eq_right (fun h => hi h.1), dite_eq_left hi, ite_eq_right hne]
  -- `aeval (phiT T) P` is homogeneous of degree `L`.
  have haeval_hom : forall T : Idx, (MvPolynomial.aeval (phiT T) M.eval).IsHomogeneous L := by
    intro T
    rw [heval, hP_expand, map_sum]
    apply MvPolynomial.IsHomogeneous.sum; intro sigma _
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, haeval_term T sigma]
    by_cases hgood : forall (i : Fin m) (hi : Not (Membership.mem I i)),
        sigma.symm i = (betaT T (Subtype.mk i hi)).val
    . rw [ite_eq_left hgood, MvPolynomial.C_mul_monomial, mul_one]
      apply MvPolynomial.isHomogeneous_monomial
      rw [map_sum]
      have h1 : Finset.sum I (fun i => Finsupp.degree (Finsupp.single (i, sigma.symm i) 1)) =
          Finset.sum I (fun _ => 1) :=
        Finset.sum_congr rfl fun i _ => Finsupp.degree_single _ _
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one, hI]
    . rw [ite_eq_right hgood, mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  -- Compute diagonal matrix `A_{T, T'} := (aeval (phiT T) M.eval).coeff (monT T')`.
  have hdiag : forall T T' : Idx,
      (MvPolynomial.aeval (phiT T) M.eval).coeff (monT T') =
        if T = T' then sgnOf (permT T) else 0 := by
    intro T T'
    rw [heval, hP_expand, map_sum (MvPolynomial.aeval (phiT T)), MvPolynomial.coeff_sum]
    have hterm_coeff : forall sigma : Equiv.Perm (Fin m),
        (MvPolynomial.aeval (phiT T) (MvPolynomial.C (sgnOf sigma) *
          Finset.prod Finset.univ (fun i : Fin m => MvPolynomial.X (i, sigma.symm i)))).coeff (monT T') =
        if T = T' /\ sigma = permT T then sgnOf sigma else 0 := by
      intro sigma
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, haeval_term T sigma]
      by_cases hgood : forall (i : Fin m) (hi : Not (Membership.mem I i)),
          sigma.symm i = (betaT T (Subtype.mk i hi)).val
      . rw [ite_eq_left hgood, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        have hmon_eq : Finset.sum I (fun i => Finsupp.single (i, sigma.symm i) 1) = monT T' <->
            T = T' /\ sigma = permT T := by
          constructor
          . intro hmeq
            have hsig_in : forall (i : Fin m) (hi : Membership.mem I i),
                sigma.symm i = (piT T' (Subtype.mk i hi)).val := by
              intro i hi
              have hv := congrArg (fun d => d (i, sigma.symm i)) hmeq
              rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i] at hv
              . rw [Finsupp.single_eq_same, hmonT_apply T', dite_eq_left hi] at hv
                by_contra hne
                rw [ite_eq_right hne] at hv
                exact one_ne_zero hv
              . intro a _ ha
                rw [Finsupp.single_apply, ite_eq_right (fun h => ha (congrArg Prod.fst h))]
              . intro h; exact False.elim (h hi)
            have hTT' : T = T' := by
              apply Subtype.ext
              ext j
              constructor
              . intro hjT
                let i := (piT T).symm (Subtype.mk j hjT)
                -- Since `sigma.symm` sends `I^c` onto `T^c`, `sigma j` must lie in `I`.
                have hsigj_I : Membership.mem I (sigma j) := by
                  by_contra hni
                  have heq := hgood (sigma j) hni
                  rw [Equiv.symm_apply_apply] at heq
                  exact (betaT T (Subtype.mk (sigma j) hni)).property (by rw [<- heq]; exact hjT)
                have h2 := hsig_in (sigma j) hsigj_I
                rw [Equiv.symm_apply_apply] at h2
                rw [h2]
                exact (piT T' (Subtype.mk (sigma j) hsigj_I)).property
              . intro hjT'
                let i := (piT T').symm (Subtype.mk j hjT')
                have h2 := hsig_in i.val i.property
                rw [(piT T').apply_symm_apply] at h2
                by_contra hnt
                let i0 := (betaT T).symm (Subtype.mk j hnt)
                have heq := hgood i0.val i0.property
                rw [(betaT T).apply_symm_apply] at heq
                have hi_eq : i0.val = i.val := sigma.symm.injective (heq.trans h2.symm)
                exact i0.property (by rw [hi_eq]; exact i.property)
            subst hTT'
            refine And.intro rfl ?_
            apply Equiv.symm_bijective.injective
            apply Equiv.ext; intro i
            change sigma.symm i = fwdT T i
            dsimp only [fwdT]
            by_cases hi : Membership.mem I i
            . rw [dite_eq_left hi]; exact hsig_in i hi
            . rw [dite_eq_right hi]; exact hgood i hi
          . intro hpair
            cases hpair with
            | intro hTT' hsig =>
              subst hTT'; subst hsig
              ext p
              rw [Finsupp.finsetSum_apply, hmonT_apply T]
              by_cases hi : Membership.mem I p.1
              . rw [dite_eq_left hi, Finset.sum_eq_single p.1]
                . have hps : (permT T).symm p.1 = (piT T (Subtype.mk p.1 hi)).val := by
                    change fwdT T p.1 = _
                    simp [fwdT, hi]
                  rw [hps]
                  by_cases hj : p.2 = (piT T (Subtype.mk p.1 hi)).val
                  . have hpeq : (p.1, (piT T (Subtype.mk p.1 hi)).val) = p := Prod.ext rfl hj.symm
                    rw [ite_eq_left hj, Finsupp.single_apply, ite_eq_left hpeq]
                  . rw [ite_eq_right hj, Finsupp.single_apply,
                      ite_eq_right (fun h => hj (congrArg Prod.snd h).symm)]
                . intro a _ ha
                  rw [Finsupp.single_apply, ite_eq_right (fun h => ha (congrArg Prod.fst h))]
                . intro h; exact False.elim (h hi)
              . rw [dite_eq_right hi]
                apply Finset.sum_eq_zero; intro a ha
                rw [Finsupp.single_apply, ite_eq_right (fun h => hi (by rw [<- congrArg Prod.fst h]; exact ha))]
        by_cases hc : T = T' /\ sigma = permT T
        . rw [ite_eq_left (hmon_eq.mpr hc), ite_eq_left hc]
        . rw [ite_eq_right (fun h => hc (hmon_eq.mp h)), ite_eq_right hc]
      . rw [ite_eq_right hgood, mul_zero]
        have hz : (0 : MvPolynomial (Prod (Fin m) (Fin m)) F).coeff (monT T') = 0 := by simp
        rw [hz]
        have hnot : Not (T = T' /\ sigma = permT T) := by
          intro hpair
          apply hgood; intro i hi
          rw [hpair.2]
          change fwdT T i = _
          simp [fwdT, hi]
        rw [ite_eq_right hnot]
    simp_rw [hterm_coeff]
    by_cases hTT' : T = T'
    . rw [ite_eq_left hTT', Finset.sum_eq_single (permT T)]
      . simp [hTT']
      . intro sigma _ hs
        rw [ite_eq_right (fun h => hs h.2)]
      . intro h; exact False.elim (h (Finset.mem_univ _))
    . rw [ite_eq_right hTT']
      apply Finset.sum_eq_zero; intro sigma _
      rw [ite_eq_right (fun h => hTT' h.1)]
  -- Factor `A = Cmat * Bmat` through layer `L` of `M`.
  have hconst_phi : forall (T : Idx) (p : Prod (Fin m) (Fin m)),
      Not (Q p) -> Exists fun c : F => phiT T p = MvPolynomial.C c := by
    intro T p hnq
    dsimp only [phiT]
    rw [ite_eq_right hnq]
    by_cases hi : Not (Membership.mem I p.1)
    . rw [dite_eq_left hi]
      by_cases hj : p.2 = (betaT T (Subtype.mk p.1 hi)).val
      . rw [ite_eq_left hj]; exact Exists.intro 1 (map_one MvPolynomial.C).symm
      . rw [ite_eq_right hj]; exact Exists.intro 0 (map_zero MvPolynomial.C).symm
    . rw [dite_eq_right hi]; exact Exists.intro 0 (map_zero MvPolynomial.C).symm
  have hsuff : forall (T : Idx) (u : Fin (M.width (Fin.mk (m - (m - L)) (by omega)))),
      Exists fun c : F => MvPolynomial.aeval (phiT T) (evalSuffixRev M (m - L) (Nat.sub_le m L) u) =
        MvPolynomial.C c := by
    intro T u
    exact evalSuffixRev_aeval_const M hsub (phiT T) (hconst_phi T) (m - L) (Nat.sub_le m L) (by omega) u
  choose cMat hcMat using hsuff
  let wL : Nat := M.width (Fin.mk (m - (m - L)) (by omega))
  have hwL_eq : wL = M.width (Fin.mk L (Nat.lt_succ_of_le hLm)) := by
    dsimp only [wL]
    congr 1; exact Fin.ext (by dsimp; omega)
  let Amat : Matrix Idx Idx F := Matrix.of fun T T' =>
    (MvPolynomial.aeval (phiT T) M.eval).coeff (monT T')
  let Cmat : Matrix Idx (Fin wL) F := Matrix.of fun T u => cMat T u
  let Bmat : Matrix (Fin wL) Idx F := Matrix.of fun u T' =>
    (restrictVars Q (M.evalPrefix (m - (m - L)) (Nat.sub_le m (m - L)) u)).coeff (monT T')
  have hA_fac : Amat = Cmat * Bmat := by
    apply Matrix.ext; intro T T'
    simp only [Amat, Cmat, Bmat, Matrix.of_apply, Matrix.mul_apply]
    have hcomp : MvPolynomial.aeval (phiT T) M.eval =
        MvPolynomial.homogeneousComponent L (MvPolynomial.aeval (phiT T) M.eval) :=
      (MvPolynomial.homogeneousComponent_eq_self (haeval_hom T)).symm
    rw [hcomp]
    rw [<- evalPrefix_mul_evalSuffixRev M (m - L) (Nat.sub_le m L)]
    rw [map_sum (MvPolynomial.aeval (phiT T)), map_sum (MvPolynomial.homogeneousComponent L),
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, hcMat T u]
    have hsmul : MvPolynomial.aeval (phiT T) (M.evalPrefix (m - (m - L)) (Nat.sub_le m (m - L)) u) *
        MvPolynomial.C (cMat T u) =
        HSMul.hSMul (cMat T u)
          (MvPolynomial.aeval (phiT T) (M.evalPrefix (m - (m - L)) (Nat.sub_le m (m - L)) u)) := by
      rw [mul_comm, MvPolynomial.smul_eq_C_mul]
    rw [hsmul, LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
    congr 1
    have hhom_u : (M.evalPrefix (m - (m - L)) (Nat.sub_le m (m - L)) u).IsHomogeneous L := by
      have h1 := homogIMM_evalPrefix_isHomogeneous M (m - (m - L)) (Nat.sub_le m (m - L)) u
      have hEq : m - (m - L) = L := by omega
      exact Eq.mp (congrArg (MvPolynomial.IsHomogeneous _) hEq) h1
    rw [homogeneousComponent_aeval_const_outside Q (phiT T)
      (fun p hp => by dsimp only [phiT]; exact ite_eq_left hp) (hconst_phi T) hhom_u]
  have hA_sq : Amat * Amat = 1 := by
    apply Matrix.ext; intro T T'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Amat, Matrix.of_apply, hdiag]
    rw [Finset.sum_eq_single T]
    . rw [ite_eq_left rfl]
      by_cases hTT' : T = T'
      . subst hTT'
        rw [ite_eq_left rfl, ite_eq_left rfl]
        dsimp only [sgnOf]
        by_cases hs : signed = true
        . simp only [hs, ite_true]
          rw [<- Int.cast_mul]
          have hsq : ((Equiv.Perm.sign (permT T) : Int) * (Equiv.Perm.sign (permT T) : Int)) = 1 := by
            have := Units.val_mul (Equiv.Perm.sign (permT T)) (Equiv.Perm.sign (permT T))
            rw [<- this, Int.units_mul_self, Units.val_one]
          rw [hsq, Int.cast_one]
        . simp [hs]
      . rw [ite_eq_right hTT', ite_eq_right hTT', mul_zero]
    . intro U _ hU
      rw [ite_eq_right (Ne.symm hU), zero_mul]
    . intro h; exact False.elim (h (Finset.mem_univ T))
  have hrank_one : (1 : Matrix Idx Idx F).rank = R.choose L := by
    rw [Matrix.rank_one, hcard_idx]
  have hle : R.choose L <= wL := by
    calc R.choose L
        = (1 : Matrix Idx Idx F).rank := hrank_one.symm
      _ = (Amat * Amat).rank := congrArg Matrix.rank hA_sq.symm
      _ <= Amat.rank := Matrix.rank_mul_le_left Amat Amat
      _ = (Cmat * Bmat).rank := congrArg Matrix.rank hA_fac
      _ <= Cmat.rank := Matrix.rank_mul_le_left Cmat Bmat
      _ <= Fintype.card (Fin wL) := Matrix.rank_le_card_width Cmat
      _ = wL := Fintype.card_fin wL
  rw [<- hwL_eq]
  exact hle

-- Transpose of a `HomogIMM` over `Fin m x Fin m` swapping row and column variable indices.
private def transposeHomogIMM {R : Type*} {m : Nat}
    (M : HomogIMM R (Prod (Fin m) (Fin m)) m) : HomogIMM R (Prod (Fin m) (Fin m)) m where
  deg_ge_one := M.deg_ge_one
  width := M.width
  width_zero := M.width_zero
  width_last := M.width_last
  factors := fun k => Matrix.of fun i j p => M.factors k i j (p.2, p.1)

-- Evaluating `transposeHomogIMM M` applies `MvPolynomial.rename Prod.swap` to `M.eval`.
private theorem transposeHomogIMM_eval {R : Type*} [CommRing R] {m : Nat}
    (M : HomogIMM R (Prod (Fin m) (Fin m)) m) :
    (transposeHomogIMM M).eval = MvPolynomial.rename Prod.swap M.eval := by
  have hpref : forall (k : Nat) (hk : k <= m)
      (j : Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk)))),
      (transposeHomogIMM M).evalPrefix k hk j = MvPolynomial.rename Prod.swap (M.evalPrefix k hk j) := by
    intro k
    induction k with
    | zero => intro _ _; simp [HomogIMM.evalPrefix, RectIMM.evalPrefix]
    | succ k ih =>
      intro hk j
      rw [(transposeHomogIMM M).evalPrefix_succ k hk j, M.evalPrefix_succ k hk j, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ih (Nat.le_of_lt hk) i]
      congr 1
      unfold linToPoly
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.prodComm (Fin m) (Fin m)) _ _ fun p => ?_
      cases p with
      | mk a b =>
        simp only [transposeHomogIMM, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.prodComm_apply, Prod.swap_prod_mk]
        rfl
  exact hpref m (le_refl m) _

-- `permPoly` is invariant under variable transposition `Prod.swap`.
private theorem rename_swap_permPoly {R : Type*} [CommRing R] (m : Nat) :
    MvPolynomial.rename Prod.swap (permPoly R m) = permPoly R m := by
  unfold permPoly Matrix.permanent genericMatrix
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun sigma => ?_
  rw [map_prod]
  refine Fintype.prod_equiv sigma _ _ fun i => ?_
  simp

-- `detPoly` is invariant under variable transposition `Prod.swap`.
private theorem rename_swap_detPoly {R : Type*} [CommRing R] (m : Nat) :
    MvPolynomial.rename Prod.swap (detPoly R m) = detPoly R m := by
  unfold detPoly genericMatrix
  rw [Matrix.det_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun sigma => ?_
  simp only [Units.smul_def, map_zsmul, map_prod, Matrix.of_apply, MvPolynomial.rename_X,
    Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  refine Fintype.prod_equiv sigma _ _ fun i => ?_
  simp

/-- **Theorem 2.6 (`permPoly`, `L x R` submatrix, layer-width form):** If an `L x R` submatrix
`I x J` of variables appears only in the first `L` factors of a `HomogIMM` computing `permPoly F m`
over any field `F`, then layer `L` has width at least `R.choose L`. -/
theorem thm26_perm_width_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m) (heval : M.eval = permPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = L) (hJ : J.card = R)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
      (by have h := Finset.card_le_univ I; rw [Fintype.card_fin] at h; omega))) :=
  thm26_core_width_ge_choose false M (by simpa using heval) hI hJ hsub

/-- **Theorem 2.6 (`detPoly`, `L x R` submatrix, layer-width form):** If an `L x R` submatrix
`I x J` of variables appears only in the first `L` factors of a `HomogIMM` computing `detPoly F m`
over any field `F`, then layer `L` has width at least `R.choose L`. -/
theorem thm26_det_width_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m) (heval : M.eval = detPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = L) (hJ : J.card = R)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
      (by have h := Finset.card_le_univ I; rw [Fintype.card_fin] at h; omega))) :=
  thm26_core_width_ge_choose true M (by simpa using heval) hI hJ hsub

/-- **Theorem 2.6 (`permPoly`, `L x R` submatrix, total-size form):** Under the same hypotheses,
`R.choose L <= M.size`. -/
theorem thm26_perm_size_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m) (heval : M.eval = permPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = L) (hJ : J.card = R)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.size := by
  have hLm : L <= m := by
    have := Finset.card_le_univ I; rw [Fintype.card_fin] at this; omega
  have hRm : R <= m := by
    have := Finset.card_le_univ J; rw [Fintype.card_fin] at this; omega
  by_cases hlt : L < m
  . have h1 := thm26_perm_width_ge_choose M heval hI hJ hsub
    have h2 : M.width (Fin.mk L hlt).castSucc <= M.size :=
      Finset.single_le_sum (f := fun k : Fin m => M.width k.castSucc)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.mk L hlt))
    exact le_trans h1 h2
  . have hEq : L = m := by omega
    rw [hEq]
    by_cases hRL : R = m
    . rw [hRL, Nat.choose_self]; exact M.size_ge_one
    . have hltR : R < m := by omega
      rw [Nat.choose_eq_zero_of_lt hltR]; exact Nat.zero_le _

/-- **Theorem 2.6 (`detPoly`, `L x R` submatrix, total-size form):** Under the same hypotheses,
`R.choose L <= M.size`. -/
theorem thm26_det_size_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m) (heval : M.eval = detPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = L) (hJ : J.card = R)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.size := by
  have hLm : L <= m := by
    have := Finset.card_le_univ I; rw [Fintype.card_fin] at this; omega
  have hRm : R <= m := by
    have := Finset.card_le_univ J; rw [Fintype.card_fin] at this; omega
  by_cases hlt : L < m
  . have h1 := thm26_det_width_ge_choose M heval hI hJ hsub
    have h2 : M.width (Fin.mk L hlt).castSucc <= M.size :=
      Finset.single_le_sum (f := fun k : Fin m => M.width k.castSucc)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.mk L hlt))
    exact le_trans h1 h2
  . have hEq : L = m := by omega
    rw [hEq]
    by_cases hRL : R = m
    . rw [hRL, Nat.choose_self]; exact M.size_ge_one
    . have hltR : R < m := by omega
      rw [Nat.choose_eq_zero_of_lt hltR]; exact Nat.zero_le _

/-- **Theorem 2.6 (transposed `R x L` orientation, `permPoly`):** If an `R x L` submatrix `I x J`
appears only in the first `L` factors, layer `L` has width at least `R.choose L`. -/
theorem thm26_perm_transpose_width_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m) (heval : M.eval = permPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = R) (hJ : J.card = L)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
      (by have h := Finset.card_le_univ J; rw [Fintype.card_fin] at h; omega))) := by
  have hMT_eval : (transposeHomogIMM M).eval = permPoly F m := by
    rw [transposeHomogIMM_eval, heval, rename_swap_permPoly]
  have hMT_sub : HasSubmatrixOnlyInPrefix (transposeHomogIMM M) J I L := by
    intro k a b j i hk hj hi
    exact hsub k a b i j hk hi hj
  exact thm26_perm_width_ge_choose (transposeHomogIMM M) hMT_eval hJ hI hMT_sub

/-- **Theorem 2.6 (transposed `R x L` orientation, `detPoly`):** If an `R x L` submatrix `I x J`
appears only in the first `L` factors, layer `L` has width at least `R.choose L`. -/
theorem thm26_det_transpose_width_ge_choose {F : Type*} [Field F] {m L R : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m) (heval : M.eval = detPoly F m)
    {I J : Finset (Fin m)} (hI : I.card = R) (hJ : J.card = L)
    (hsub : HasSubmatrixOnlyInPrefix M I J L) :
    R.choose L <= M.width (Fin.mk L (Nat.lt_succ_of_le
      (by have h := Finset.card_le_univ J; rw [Fintype.card_fin] at h; omega))) := by
  have hMT_eval : (transposeHomogIMM M).eval = detPoly F m := by
    rw [transposeHomogIMM_eval, heval, rename_swap_detPoly]
  have hMT_sub : HasSubmatrixOnlyInPrefix (transposeHomogIMM M) J I L := by
    intro k a b j i hk hj hi
    exact hsub k a b i j hk hi hj
  exact thm26_det_width_ge_choose (transposeHomogIMM M) hMT_eval hJ hI hMT_sub

-- Any column assignment `col` of a column-wise multilinear IMM for `permPoly`/`detPoly` is bijective.
private theorem colMultilinear_col_bijective {F : Type*} [Field F] {m : Nat}
    (signed : Bool) (M : HomogIMM F (Prod (Fin m) (Fin m)) m)
    (heval : M.eval = if signed then detPoly F m else permPoly F m)
    {col : Fin m -> Fin m}
    (hcol : forall (k : Fin m) i j (r c : Fin m), Ne (M.factors k i j (r, c)) 0 -> c = col k) :
    Function.Bijective col := by
  refine Finite.surjective_iff_bijective.mp ?_
  intro c0
  by_contra hmiss
  -- Evaluate at identity matrix `I_m` vs `I_m` with column `c0` zeroed.
  let Imat : Matrix (Fin m) (Fin m) F := 1
  let Zmat : Matrix (Fin m) (Fin m) F := Matrix.of fun r c => if c = c0 then 0 else Imat r c
  have hagree : forall (k : Nat) (hk : k <= m) (u : Fin (M.width (Fin.mk k (Nat.lt_succ_of_le hk)))),
      MvPolynomial.eval (Function.uncurry Imat) (M.evalPrefix k hk u) =
      MvPolynomial.eval (Function.uncurry Zmat) (M.evalPrefix k hk u) := by
    intro k
    induction k with
    | zero => intro _ _; simp [HomogIMM.evalPrefix, RectIMM.evalPrefix]
    | succ k ih =>
      intro hk u
      rw [M.evalPrefix_succ k hk u, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ih (Nat.le_of_lt hk) i]
      congr 1
      unfold linToPoly
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_X,
        MvPolynomial.eval_X]
      by_cases hpc : p.2 = c0
      . have hz : M.factors (Fin.mk k hk) i u p = 0 := by
          by_contra hne
          exact hmiss (Exists.intro (Fin.mk k hk) ((hcol (Fin.mk k hk) i u p.1 p.2 hne).symm.trans hpc))
        rw [hz, zero_mul, zero_mul]
      . change M.factors (Fin.mk k hk) i u p * Imat p.1 p.2 =
          M.factors (Fin.mk k hk) i u p * Zmat p.1 p.2
        simp [Zmat, hpc]
  have heq := hagree m (le_refl m) (Fin.mk 0 (by rw [M.width_last]; exact Nat.zero_lt_one))
  change MvPolynomial.eval (Function.uncurry Imat) M.eval =
    MvPolynomial.eval (Function.uncurry Zmat) M.eval at heq
  rw [heval] at heq
  have hZ0 : forall sigma : Equiv.Perm (Fin m), Finset.prod Finset.univ (fun c : Fin m => Zmat (sigma c) c) = 0 := by
    intro sigma
    exact Finset.prod_eq_zero (Finset.mem_univ c0) (by simp [Zmat])
  by_cases hs : signed = true
  . simp only [hs, ite_true, eval_detPoly] at heq
    have h1 : Matrix.det Imat = 1 := Matrix.det_one
    have h2 : Matrix.det Zmat = 0 := by
      rw [Matrix.det_apply]
      apply Finset.sum_eq_zero; intro sigma _
      rw [hZ0 sigma, smul_zero]
    rw [h1, h2] at heq
    exact one_ne_zero heq
  . simp only [hs, Bool.false_eq_true, ite_false, eval_permPoly] at heq
    have h1 : Matrix.permanent Imat = 1 := by
      unfold Matrix.permanent
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
      . apply Finset.prod_eq_one; intro c _; simp [Imat]
      . intro sigma _ hne
        have hex : Exists fun c : Fin m => Ne (sigma c) c := by
          by_contra hall
          apply hne; apply Equiv.ext; intro c; by_contra hnc; exact hall (Exists.intro c hnc)
        cases hex with
        | intro c hc =>
          exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [Imat, hc])
      . intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : Matrix.permanent Zmat = 0 := by
      unfold Matrix.permanent
      apply Finset.sum_eq_zero; intro sigma _
      exact hZ0 sigma
    rw [h1, h2] at heq
    exact one_ne_zero heq

/-- **Theorem 2.4 (layerwise lower bound, `permPoly`):** Every column-wise multilinear `HomogIMM`
computing `permPoly F m` over any field `F` has width at least `m.choose s` in every layer `s`,
and total size at least `2^m - 1`. -/
theorem thm24_perm_colMultilinear_width_ge_choose {F : Type*} [Field F] {m : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m)
    (hcm : IsColMultilinearIMM M) (heval : M.eval = permPoly F m) :
    (forall s : Fin (m + 1), m.choose s.val <= M.width s) /\ 2 ^ m - 1 <= M.size := by
  cases hcm with
  | intro col hcol =>
    have hbij : Function.Bijective col :=
      colMultilinear_col_bijective false M (by simpa using heval) hcol
    have hw : forall s : Fin (m + 1), m.choose s.val <= M.width s := by
      intro s
      let Ks : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.val < s.val)
      let Js : Finset (Fin m) := Ks.image col
      have hKs_card : Ks.card = s.val := by
        have hsle : s.val <= m := Nat.le_of_lt_succ s.isLt
        have heq : Ks = (Finset.range s.val).attach.image
            (fun x => Fin.mk x.val (lt_of_lt_of_le (Finset.mem_range.mp x.property) hsle)) := by
          ext k
          simp only [Ks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          . intro hk; exact Exists.intro k.val (Exists.intro hk (Fin.ext rfl))
          . intro hx; cases hx with | intro c hc => cases hc with | intro hcs hk => rw [<- hk]; exact hcs
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hJs_card : Js.card = s.val := by
        rw [Finset.card_image_of_injective _ hbij.1, hKs_card]
      have hsub : HasSubmatrixOnlyInPrefix M Finset.univ Js s.val := by
        intro k a b i j hk _ hj
        by_contra hne
        have hjk : j = col k := hcol k a b i j hne
        cases Finset.mem_image.mp hj with
        | intro k' hk' =>
          have hk'lt : k'.val < s.val := (Finset.mem_filter.mp hk'.1).2
          have hkeq : k' = k := hbij.1 (hk'.2.trans hjk)
          subst hkeq
          omega
      have hIcard : (Finset.univ : Finset (Fin m)).card = m := by simp
      have hbound := thm26_perm_transpose_width_ge_choose M heval hIcard hJs_card hsub
      exact hbound
    refine And.intro hw ?_
    have hsum : Finset.sum Finset.univ (fun k : Fin m => m.choose k.val) <= M.size :=
      Finset.sum_le_sum fun k _ => hw k.castSucc
    have hpow : Finset.sum Finset.univ (fun k : Fin m => m.choose k.val) = 2 ^ m - 1 :=
      grenetIMM_size false F m M.deg_ge_one
    rw [hpow] at hsum
    exact hsum

/-- **Theorem 2.4 (layerwise lower bound, `detPoly`):** Every column-wise multilinear `HomogIMM`
computing `detPoly F m` over any field `F` has width at least `m.choose s` in every layer `s`,
and total size at least `2^m - 1`. -/
theorem thm24_det_colMultilinear_width_ge_choose {F : Type*} [Field F] {m : Nat}
    (M : HomogIMM F (Prod (Fin m) (Fin m)) m)
    (hcm : IsColMultilinearIMM M) (heval : M.eval = detPoly F m) :
    (forall s : Fin (m + 1), m.choose s.val <= M.width s) /\ 2 ^ m - 1 <= M.size := by
  cases hcm with
  | intro col hcol =>
    have hbij : Function.Bijective col :=
      colMultilinear_col_bijective true M (by simpa using heval) hcol
    have hw : forall s : Fin (m + 1), m.choose s.val <= M.width s := by
      intro s
      let Ks : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.val < s.val)
      let Js : Finset (Fin m) := Ks.image col
      have hKs_card : Ks.card = s.val := by
        have hsle : s.val <= m := Nat.le_of_lt_succ s.isLt
        have heq : Ks = (Finset.range s.val).attach.image
            (fun x => Fin.mk x.val (lt_of_lt_of_le (Finset.mem_range.mp x.property) hsle)) := by
          ext k
          simp only [Ks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          . intro hk; exact Exists.intro k.val (Exists.intro hk (Fin.ext rfl))
          . intro hx; cases hx with | intro c hc => cases hc with | intro hcs hk => rw [<- hk]; exact hcs
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hJs_card : Js.card = s.val := by
        rw [Finset.card_image_of_injective _ hbij.1, hKs_card]
      have hsub : HasSubmatrixOnlyInPrefix M Finset.univ Js s.val := by
        intro k a b i j hk _ hj
        by_contra hne
        have hjk : j = col k := hcol k a b i j hne
        cases Finset.mem_image.mp hj with
        | intro k' hk' =>
          have hk'lt : k'.val < s.val := (Finset.mem_filter.mp hk'.1).2
          have hkeq : k' = k := hbij.1 (hk'.2.trans hjk)
          subst hkeq
          omega
      have hIcard : (Finset.univ : Finset (Fin m)).card = m := by simp
      exact thm26_det_transpose_width_ge_choose M heval hIcard hJs_card hsub
    refine And.intro hw ?_
    have hsum : Finset.sum Finset.univ (fun k : Fin m => m.choose k.val) <= M.size :=
      Finset.sum_le_sum fun k _ => hw k.castSucc
    have hpow : Finset.sum Finset.univ (fun k : Fin m => m.choose k.val) = 2 ^ m - 1 :=
      grenetIMM_size true F m M.deg_ge_one
    rw [hpow] at hsum
    exact hsum

/-- **Theorem 2.4 (`permPoly`, IMM form):** Over every field `F` and `1 <= m`, the exact minimum
size of a column-wise multilinear homogeneous IMM computing `permPoly F m` is `2^m - 1`. -/
theorem thm24_colMultilinearHimmc_permPoly (F : Type*) [Field F] (m : Nat) (hm : 1 <= m) :
    colMultilinearHimmc F m (permPoly F m) = 2 ^ m - 1 := by
  have hex : HasColMultilinearIMM F m (permPoly F m) (2 ^ m - 1) :=
    Exists.intro (grenetPermIMM F m hm)
      (And.intro (grenetPermIMM_isColMultilinear F m hm)
        (And.intro (grenetPermIMM_size F m hm) (grenetPermIMM_eval F m hm)))
  apply le_antisymm
  . exact Nat.sInf_le hex
  . have hne : Set.Nonempty { n : Nat | HasColMultilinearIMM F m (permPoly F m) n } :=
      Exists.intro (2 ^ m - 1) hex
    have hmem : HasColMultilinearIMM F m (permPoly F m) (colMultilinearHimmc F m (permPoly F m)) :=
      Nat.sInf_mem hne
    cases hmem with
    | intro M hM =>
      rw [<- hM.2.1]
      exact (thm24_perm_colMultilinear_width_ge_choose M hM.1 hM.2.2).2

/-- **Theorem 2.4 (`detPoly`, IMM form):** Over every field `F` and `1 <= m`, the exact minimum
size of a column-wise multilinear homogeneous IMM computing `detPoly F m` is `2^m - 1`. -/
theorem thm24_colMultilinearHimmc_detPoly (F : Type*) [Field F] (m : Nat) (hm : 1 <= m) :
    colMultilinearHimmc F m (detPoly F m) = 2 ^ m - 1 := by
  have hex : HasColMultilinearIMM F m (detPoly F m) (2 ^ m - 1) :=
    Exists.intro (grenetDetIMM F m hm)
      (And.intro (grenetDetIMM_isColMultilinear F m hm)
        (And.intro (grenetDetIMM_size F m hm) (grenetDetIMM_eval F m hm)))
  apply le_antisymm
  . exact Nat.sInf_le hex
  . have hne : Set.Nonempty { n : Nat | HasColMultilinearIMM F m (detPoly F m) n } :=
      Exists.intro (2 ^ m - 1) hex
    have hmem : HasColMultilinearIMM F m (detPoly F m) (colMultilinearHimmc F m (detPoly F m)) :=
      Nat.sInf_mem hne
    cases hmem with
    | intro M hM =>
      rw [<- hM.2.1]
      exact (thm24_det_colMultilinear_width_ge_choose M hM.1 hM.2.2).2

/-- **Theorem 2.4 (`permPoly`, degree-layered ABP form):** Over every field `F` and `1 <= m`, the
exact minimum size of a column-wise multilinear degree-layered ABP computing `permPoly F m` is
`2^m`. -/
theorem thm24_colMultilinearDlabpc_permPoly (F : Type*) [Field F] (m : Nat) (hm : 1 <= m) :
    colMultilinearDlabpc F m (permPoly F m) = 2 ^ m := by
  have hpow : 1 <= 2 ^ m := Nat.one_le_two_pow
  have hsucc : 2 ^ m - 1 + 1 = 2 ^ m := by omega
  have hex : HasColMultilinearDegLayeredABP F m (permPoly F m) (2 ^ m) := by
    rw [<- hsucc]
    refine hasColMultilinearDegLayeredABP_succ_iff_hasColMultilinearIMM.mpr ?_
    exact Exists.intro (grenetPermIMM F m hm)
      (And.intro (grenetPermIMM_isColMultilinear F m hm)
        (And.intro (grenetPermIMM_size F m hm) (grenetPermIMM_eval F m hm)))
  apply le_antisymm
  . exact Nat.sInf_le hex
  . have hne : Set.Nonempty { n : Nat | HasColMultilinearDegLayeredABP F m (permPoly F m) n } :=
      Exists.intro (2 ^ m) hex
    have hmem : HasColMultilinearDegLayeredABP F m (permPoly F m)
        (colMultilinearDlabpc F m (permPoly F m)) :=
      Nat.sInf_mem hne
    cases hmem with
    | intro G hG =>
      have hge2 : 2 <= colMultilinearDlabpc F m (permPoly F m) := G.toLayeredABP.toABP.size_ge_two
      have himm : HasColMultilinearIMM F m (permPoly F m)
          (colMultilinearDlabpc F m (permPoly F m) - 1) := by
        apply hasColMultilinearDegLayeredABP_succ_iff_hasColMultilinearIMM.mp
        have heq : colMultilinearDlabpc F m (permPoly F m) - 1 + 1 =
            colMultilinearDlabpc F m (permPoly F m) := by omega
        rw [heq]
        exact Exists.intro G hG
      have hlb : 2 ^ m - 1 <= colMultilinearDlabpc F m (permPoly F m) - 1 := by
        rw [<- thm24_colMultilinearHimmc_permPoly F m hm]
        exact Nat.sInf_le himm
      omega

/-- **Theorem 2.4 (`detPoly`, degree-layered ABP form):** Over every field `F` and `1 <= m`, the
exact minimum size of a column-wise multilinear degree-layered ABP computing `detPoly F m` is
`2^m`. -/
theorem thm24_colMultilinearDlabpc_detPoly (F : Type*) [Field F] (m : Nat) (hm : 1 <= m) :
    colMultilinearDlabpc F m (detPoly F m) = 2 ^ m := by
  have hpow : 1 <= 2 ^ m := Nat.one_le_two_pow
  have hsucc : 2 ^ m - 1 + 1 = 2 ^ m := by omega
  have hex : HasColMultilinearDegLayeredABP F m (detPoly F m) (2 ^ m) := by
    rw [<- hsucc]
    refine hasColMultilinearDegLayeredABP_succ_iff_hasColMultilinearIMM.mpr ?_
    exact Exists.intro (grenetDetIMM F m hm)
      (And.intro (grenetDetIMM_isColMultilinear F m hm)
        (And.intro (grenetDetIMM_size F m hm) (grenetDetIMM_eval F m hm)))
  apply le_antisymm
  . exact Nat.sInf_le hex
  . have hne : Set.Nonempty { n : Nat | HasColMultilinearDegLayeredABP F m (detPoly F m) n } :=
      Exists.intro (2 ^ m) hex
    have hmem : HasColMultilinearDegLayeredABP F m (detPoly F m)
        (colMultilinearDlabpc F m (detPoly F m)) :=
      Nat.sInf_mem hne
    cases hmem with
    | intro G hG =>
      have hge2 : 2 <= colMultilinearDlabpc F m (detPoly F m) := G.toLayeredABP.toABP.size_ge_two
      have himm : HasColMultilinearIMM F m (detPoly F m)
          (colMultilinearDlabpc F m (detPoly F m) - 1) := by
        apply hasColMultilinearDegLayeredABP_succ_iff_hasColMultilinearIMM.mp
        have heq : colMultilinearDlabpc F m (detPoly F m) - 1 + 1 =
            colMultilinearDlabpc F m (detPoly F m) := by omega
        rw [heq]
        exact Exists.intro G hG
      have hlb : 2 ^ m - 1 <= colMultilinearDlabpc F m (detPoly F m) - 1 := by
        rw [<- thm24_colMultilinearHimmc_detPoly F m hm]
        exact Nat.sInf_le himm
      omega

end MultilinearIMM

end PNP.IkenmeyerL16MultilinearIMMTheorem
