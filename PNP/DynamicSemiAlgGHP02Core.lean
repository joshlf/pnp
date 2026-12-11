/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DynamicSemiAlgProofCore
import PNP.LSPlusSemidefiniteCore

/-!
# Dynamic `LS₂ = LS`, Inlined DAG `GHP02 Lemma 5.1` (`LS₃`), & `Atserias15 Lemma 2`

Companion module to `PNP.DynamicSemiAlgProofCore` establishing the three main structural bridges
for dynamic Lovász–Schrijver semi-algebraic proof systems `LS_d`:

1. **`LS = LS₂` Correspondence (`GHP02 Remark 2.3`, `Section 1`):**
   - Translates exact rational linear inequalities `QLineq n` to `MvPolynomial (Fin n) ℚ`
     (`qLineqToMvPoly`), identifying `QLineq.ofClause c` syntactically with
     `clauseToSemiAlgPoly c`.
   - Proves `deg2_vanishing_decomp`: every degree-`≤ 2` polynomial vanishing on `{0, 1}^N` is an
     explicit `N`-term linear combination of Boolean axioms `x_v² - x_v`.
   - Compiles every linear `LSPlusDAGProof` (`steps.all isLinearLS = true`) into a
     `DynamicSemiAlgCNFProof 2 cnf` of size `O((n + 1)^3 * π.wireSize + 1)`, yielding
     `PSimulates (dynamicSemiAlgSystem 2) lsDAGWireSystem`,
     `PSimulates (dynamicSemiAlgSystem 2) pureLS0DAGSystem`, and
     `PSimulates (dynamicSemiAlgSystem 2) dagResSystem`.
2. **Inlined DAG `GHP02 Lemma 5.1` (`LS₃`, `Section 2`):**
   - Simultaneously derives `D_c(∑ ts) := (∑ ts - c)(∑ ts - (c + 1)) ≥ 0` for every integer
     `c ∈ [lo, lo + len)` in a single shared DAG (`ghp02IntervalDeriv`) using
     `≤ (4 * T + 2) * (len + T + 1)` steps (`T = ts.length`), degree `≤ if ts.isEmpty then 0 else 3`,
     and `N`-independent polynomial size, avoiding exponential tree-unrolling blowup.
3. **General Equality Substitution (`Atserias15 Lemma 2`, `Section 3`):**
   - Derives `R(x, P) - R(x, Q) = 0` from `P - Q = 0` (`atserias15_lemma_2`) at degree
     `≤ deg R + d_y * max (deg P) (deg Q)` and step/size bounds polynomial of degree `d_y`
     (in `maxYDeg R`) in the sizes of `P`, `Q`, and `R`.
-/

namespace PNP.DynamicSemiAlgGHP02Core

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem clauseToCPLineq)
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.SheraliAdamsCore (litPoly_eval)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.SumOfSquaresCoreAndDuality (QMLPoly)
open PNP.LSAndLSPlusDAGProofCore (QLineq qSum LS0SplitDAGStep PureLS0DAGProof
  pureLS0DAGSystem ls0SplitRun ls0SplitStepsValid ls0SplitRun_length dagRes_embeds_in_pureLS0DAG)
open PNP.LSPlusSemidefiniteCore (LSPlusDAGLine LSPlusDAGStep LSPlusDAGProof LSDAGProof
  lsDAGProof_sound lsPlusDAGRun lsPlusDAGStepsValid lsPlusDAGRun_length
  linTermsPoly liftTermsPoly sqTermsPoly linTermsPoly_evalQ liftTermsPoly_evalQ)
open PNP.AlgebraicProofCore (polySize polyDeg boolAssign polyDeg_X_le polyDeg_neg)
open PNP.DynamicSemiAlgProofCore

/-! ## Section 1: `LS = LS₂` Correspondence (`GHP02 Remark 2.3`) -/

private theorem qSum_eq_list_sum {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [qSum, List.foldr_cons, List.map_cons, List.sum_cons]; exact congrArg _ ih

private theorem intSum_eq_list_sum {α : Type} (xs : List α) (f : α → Int) :
    intSum xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [intSum_cons, List.map_cons, List.sum_cons, ih]

/-- Canonical polynomial representation of an exact rational linear inequality `l : QLineq n`
over `MvPolynomial (Fin n) ℚ`: `∑ v, l.coeffs v • X v - C l.rhs`. -/
noncomputable def qLineqToMvPoly {n : Nat} (l : QLineq n) : MvPolynomial (Fin n) ℚ :=
  ((List.finRange n).map fun v => l.coeffs v • MvPolynomial.X v).sum - MvPolynomial.C l.rhs

/-- Every `qLineqToMvPoly l` has total degree at most `1`. -/
theorem qLineqToMvPoly_deg_le {n : Nat} (l : QLineq n) : polyDeg (qLineqToMvPoly l) ≤ 1 := by
  dsimp only [qLineqToMvPoly]
  refine le_trans (polyDeg_sub_le _ _) (max_le ?_ (by simp))
  refine polyDeg_list_sum_le _ 1 fun p hp => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
  exact le_trans (polyDeg_smul_le _ _) (polyDeg_X_le v)

/-- Evaluating `qLineqToMvPoly l` on `boolAssign ℚ a` matches `l.toQMLPoly.evalQ a`. -/
theorem qLineqToMvPoly_evalBool {n : Nat} (l : QLineq n) (a : Assignment n) :
    MvPolynomial.eval (boolAssign ℚ a) (qLineqToMvPoly l) = l.toQMLPoly.evalQ a := by
  rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool, qSum_eq_list_sum]
  dsimp only [qLineqToMvPoly]
  rw [map_sub, MvPolynomial.eval_C]
  congr 1
  induction (List.finRange n) with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
      congr 1
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      dsimp only [boolAssign]
      cases a v <;> simp

private theorem list_sum_nodup_ite {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (xs : List α) (hnd : xs.Nodup) (u : α) (f : α → R) :
    (xs.map fun v => if u == v then f v else 0).sum = if u ∈ xs then f u else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons, ih hys]
      by_cases huy : u = y
      · subst huy; simp [hyn]
      · have hbeq : (u == y) = false := beq_false_of_ne huy
        simp [hbeq, huy]

private theorem list_finRange_intSum_swap {n : Nat} (c : List (Lit n))
    (g : Lit n → Fin n → Int) :
    ((List.finRange n).map fun v => ((intSum c fun l => g l v : Int) : ℚ) •
        (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum =
      (c.map fun l => ((List.finRange n).map fun v =>
        (g l v : ℚ) • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum).sum := by
  induction c with
  | nil =>
      simp only [intSum_nil, Int.cast_zero, zero_smul, List.map_nil, List.sum_nil]
      exact List.sum_eq_zero fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
  | cons l ls ih =>
      simp only [intSum_cons, Int.cast_add, List.map_cons, List.sum_cons, ← ih]
      clear ih
      induction (List.finRange n) with
      | nil => simp
      | cons v vs ihv =>
          simp only [List.map_cons, List.sum_cons, add_smul] at ihv ⊢
          rw [ihv]
          ring

/-- Syntactic identity `qLineqToMvPoly (QLineq.ofClause c) = clauseToSemiAlgPoly c`. -/
theorem qLineqToMvPoly_ofClause {n : Nat} (c : Clause n) :
    qLineqToMvPoly (QLineq.ofClause c) = clauseToSemiAlgPoly c := by
  dsimp only [qLineqToMvPoly, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, clauseToSemiAlgPoly]
  have h1 := list_finRange_intSum_swap c (fun l v => if l.var == v then (if l.sign then 1 else -1) else 0)
  have hlin : (c.map fun l => ((List.finRange n).map fun v =>
      ((if l.var == v then (if l.sign then (1 : Int) else -1) else 0 : Int) : ℚ) •
        (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum).sum =
      (c.map fun l => if l.sign then (MvPolynomial.X l.var : MvPolynomial (Fin n) ℚ)
        else -MvPolynomial.X l.var).sum := by
    congr 1
    refine List.map_congr_left fun l _ => ?_
    have hcong : ((List.finRange n).map fun v =>
        ((if l.var == v then (if l.sign then (1 : Int) else -1) else 0 : Int) : ℚ) •
          (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)) =
        ((List.finRange n).map fun v =>
          if l.var == v then
            (if l.sign then (MvPolynomial.X v : MvPolynomial (Fin n) ℚ) else -MvPolynomial.X v)
          else (0 : MvPolynomial (Fin n) ℚ)) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases hv : (l.var == v) = true
      · simp only [hv, ↓reduceIte]; cases l.sign <;> simp
      · have hbf : (l.var == v) = false := Bool.eq_false_iff.mpr hv
        simp [hbf]
    rw [hcong, list_sum_nodup_ite (List.finRange n) (List.nodup_finRange n) l.var _]
    simp only [List.mem_finRange, ↓reduceIte]
  rw [h1, hlin]
  have hrhs : MvPolynomial.C ((1 - intSum c (fun l => if l.sign then (0 : Int) else 1) : Int) : ℚ) =
      (1 : MvPolynomial (Fin n) ℚ) -
        (c.map fun l => if l.sign then (0 : MvPolynomial (Fin n) ℚ) else 1).sum := by
    rw [intSum_eq_list_sum]
    push_cast
    rw [map_sub, map_one]
    congr 1
    clear h1 hlin
    induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        simp only [map_add, ← ih]
        congr 1
        cases l.sign <;> simp
  rw [hrhs]
  have hcomb : (c.map fun l => if l.sign then (MvPolynomial.X l.var : MvPolynomial (Fin n) ℚ)
        else -MvPolynomial.X l.var).sum +
      (c.map fun l => if l.sign then (0 : MvPolynomial (Fin n) ℚ) else 1).sum =
      (c.map fun l => if l.sign then (MvPolynomial.X l.var : MvPolynomial (Fin n) ℚ)
        else 1 - MvPolynomial.X l.var).sum := by
    clear h1 hlin hrhs
    induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ih]
        cases l.sign <;> simp <;> ring
  rw [← hcomb]
  ring

/-- `qLineqToMvPoly (QLineq.varNonneg v) = MvPolynomial.X v`. -/
theorem qLineqToMvPoly_varNonneg {n : Nat} (v : Fin n) :
    qLineqToMvPoly (QLineq.varNonneg v) = MvPolynomial.X v := by
  dsimp only [qLineqToMvPoly, QLineq.varNonneg]
  have hcong : ((List.finRange n).map fun w =>
      (if w = v then (1 : ℚ) else 0) • (MvPolynomial.X w : MvPolynomial (Fin n) ℚ)) =
      ((List.finRange n).map fun w => if v == w then MvPolynomial.X w else 0) := by
    refine List.map_congr_left fun w _ => ?_
    by_cases hw : w = v
    · subst hw; simp
    · have hne : (v == w) = false := beq_false_of_ne (Ne.symm hw)
      simp [hw, hne]
  rw [hcong, list_sum_nodup_ite (List.finRange n) (List.nodup_finRange n) v _]
  simp

/-- `qLineqToMvPoly (QLineq.varUpper v) = 1 - MvPolynomial.X v`. -/
theorem qLineqToMvPoly_varUpper {n : Nat} (v : Fin n) :
    qLineqToMvPoly (QLineq.varUpper v) = 1 - MvPolynomial.X v := by
  dsimp only [qLineqToMvPoly, QLineq.varUpper]
  have hcong : ((List.finRange n).map fun w =>
      (if w = v then (-1 : ℚ) else 0) • (MvPolynomial.X w : MvPolynomial (Fin n) ℚ)) =
      ((List.finRange n).map fun w => if v == w then -MvPolynomial.X w else 0) := by
    refine List.map_congr_left fun w _ => ?_
    by_cases hw : w = v
    · subst hw; simp
    · have hne : (v == w) = false := beq_false_of_ne (Ne.symm hw)
      simp [hw, hne]
  rw [hcong, list_sum_nodup_ite (List.finRange n) (List.nodup_finRange n) v _]
  simp [sub_eq_add_neg, add_comm]

/-- `qLineqToMvPoly (QLineq.one n) = 1`. -/
theorem qLineqToMvPoly_one (n : Nat) :
    qLineqToMvPoly (QLineq.one n) = 1 := by
  dsimp only [qLineqToMvPoly, QLineq.one]
  have hz : ((List.finRange n).map fun v =>
      (0 : ℚ) • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum = 0 :=
    List.sum_eq_zero fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
  rw [hz, zero_sub, map_neg, map_one, neg_neg]

/-- `qLineqToMvPoly (QLineq.zero n) = 0`. -/
theorem qLineqToMvPoly_zero (n : Nat) :
    qLineqToMvPoly (QLineq.zero n) = 0 := by
  dsimp only [qLineqToMvPoly, QLineq.zero]
  have hz : ((List.finRange n).map fun v =>
      (0 : ℚ) • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum = 0 :=
    List.sum_eq_zero fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
  rw [hz, zero_sub, map_zero, neg_zero]

/-- Any contradiction `QLineq` translates to `-MvPolynomial.C l.rhs` with `0 < l.rhs`. -/
theorem qLineqToMvPoly_of_isContradiction {n : Nat} {l : QLineq n}
    (hc : l.isContradiction = true) :
    0 < l.rhs ∧ qLineqToMvPoly l = MvPolynomial.C (-l.rhs) := by
  dsimp only [QLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hc
  refine ⟨hc.2, ?_⟩
  dsimp only [qLineqToMvPoly]
  have hz : ((List.finRange n).map fun v =>
      l.coeffs v • (MvPolynomial.X v : MvPolynomial (Fin n) ℚ)).sum = 0 := by
    exact List.sum_eq_zero fun p hp => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      rw [hc.1 v, zero_smul]
  rw [hz, zero_sub, map_neg]

private theorem multilinear_eq_zero_of_eval_bool {R : Type} [CommRing R] {n : Nat}
    (r : MvPolynomial (Fin n) R) (hml : ∀ μ ∈ r.support, ∀ v, μ v ≤ 1)
    (hzero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) r = 0) : r = 0 := by
  by_contra hne
  have hne_supp : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨μ₀, hμ₀_in, hμ₀_min⟩ := Finset.exists_min_image r.support (fun μ => μ.support.card) hne_supp
  let α : Fin n → Bool := fun v => decide (μ₀ v = 1)
  have hml_eq_1 : ∀ {μ : Fin n →₀ Nat}, (∀ v, μ v ≤ 1) → ∀ (v : Fin n), v ∈ μ.support → μ v = 1 :=
    fun hm _ hv => Nat.le_antisymm (hm _) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
  have hcoeff_eq : MvPolynomial.eval (boolAssign R α) r = r.coeff μ₀ := by
    rw [MvPolynomial.eval_eq', Finset.sum_eq_single μ₀]
    · have hprod1 : (∏ v : Fin n, boolAssign R α v ^ μ₀ v) = 1 :=
        Finset.prod_eq_one fun v _ => by
          by_cases hv : v ∈ μ₀.support
          · simp [boolAssign, α, hml_eq_1 (hml μ₀ hμ₀_in) v hv]
          · simp [Finsupp.notMem_support_iff.mp hv]
      rw [hprod1, mul_one]
    · intro ν hν hne_ν
      have hnot_sub : ¬ (ν.support ⊆ μ₀.support) := by
        intro hsub
        have hsupp_eq : ν.support = μ₀.support :=
          Finset.eq_of_subset_of_card_le hsub (hμ₀_min ν hν)
        apply hne_ν; ext v
        by_cases hv : v ∈ μ₀.support
        · rw [hml_eq_1 (hml μ₀ hμ₀_in) v hv, hml_eq_1 (hml ν hν) v (hsupp_eq ▸ hv)]
        · rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp (hsupp_eq ▸ hv)]
      obtain ⟨v, hv_ν, hv_nμ⟩ := Finset.not_subset.mp hnot_sub
      have hv0 : μ₀ v = 0 := Finsupp.notMem_support_iff.mp hv_nμ
      have hv1 : ν v = 1 := hml_eq_1 (hml ν hν) v hv_ν
      have hprod0 : (∏ u : Fin n, boolAssign R α u ^ ν u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [boolAssign, α, hv0, hv1])
      rw [hprod0, mul_zero]
    · intro h; exact absurd hμ₀_in h
  have hev0 := hzero α
  rw [hcoeff_eq] at hev0
  exact MvPolynomial.mem_support_iff.mp hμ₀_in hev0

private theorem coeff_list_sum_mv {N : Nat} (ps : List (MvPolynomial (Fin N) ℚ)) (μ : Fin N →₀ Nat) :
    ps.sum.coeff μ = (ps.map fun p => p.coeff μ).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

private theorem deg2_vanishing_decomp {N : Nat} (D : MvPolynomial (Fin N) ℚ)
    (hdeg : polyDeg D ≤ 2)
    (hzero : ∀ α : Fin N → Bool, MvPolynomial.eval (boolAssign ℚ α) D = 0) :
    D = ((List.finRange N).map fun v =>
      D.coeff (Finsupp.single v 2) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v)).sum := by
  let Qsum : MvPolynomial (Fin N) ℚ :=
    ((List.finRange N).map fun v =>
      D.coeff (Finsupp.single v 2) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v)).sum
  let R : MvPolynomial (Fin N) ℚ := D - Qsum
  have hQ_deg : polyDeg Qsum ≤ 2 := by
    refine polyDeg_list_sum_le _ 2 fun p hp => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact le_trans (polyDeg_smul_le _ _) (polyDeg_varSqSub_le v)
  have hR_deg : polyDeg R ≤ 2 := le_trans (polyDeg_sub_le _ _) (max_le hdeg hQ_deg)
  have hR_zero : ∀ α : Fin N → Bool, MvPolynomial.eval (boolAssign ℚ α) R = 0 := by
    intro α
    dsimp only [R]
    rw [map_sub, hzero α, zero_sub, neg_eq_zero]
    dsimp only [Qsum]
    clear hQ_deg hR_deg hdeg hzero
    induction (List.finRange N) with
    | nil => simp
    | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, map_add, ih, add_zero]
        rw [MvPolynomial.smul_eq_C_mul, map_mul, map_sub, map_pow, MvPolynomial.eval_X]
        have hsq : boolAssign ℚ α v ^ 2 - boolAssign ℚ α v = 0 := by
          dsimp only [boolAssign]; cases α v <;> norm_num
        rw [hsq, mul_zero]
  have hxv_sq : ∀ v : Fin N, (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ^ 2 =
      MvPolynomial.monomial (Finsupp.single v 2) 1 := by
    intro v
    rw [sq]
    have hx : (MvPolynomial.X v : MvPolynomial (Fin N) ℚ) =
        MvPolynomial.monomial (Finsupp.single v 1) 1 := rfl
    rw [hx, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  have hQ_coeff : ∀ w : Fin N, Qsum.coeff (Finsupp.single w 2) = D.coeff (Finsupp.single w 2) := by
    intro w
    dsimp only [Qsum]
    rw [coeff_list_sum_mv, List.map_map]
    have hcong : ((List.finRange N).map
        ((fun p : MvPolynomial (Fin N) ℚ => p.coeff (Finsupp.single w 2)) ∘
        fun v => D.coeff (Finsupp.single v 2) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v))) =
        ((List.finRange N).map fun v => if w == v then D.coeff (Finsupp.single v 2) else 0) := by
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_apply, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_sub, hxv_sq v, MvPolynomial.coeff_monomial]
      have hx1 : (MvPolynomial.X v : MvPolynomial (Fin N) ℚ).coeff (Finsupp.single w 2) = 0 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single v 1 ≠ Finsupp.single w 2 := by
          intro h
          have hv := congrArg (fun f : Fin N →₀ Nat => f v) h
          by_cases hvw : w = v
          · subst hvw; simp at hv
          · simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hvw)] at hv
        simp [hne]
      rw [hx1, sub_zero]
      by_cases hwv : w = v
      · subst hwv; simp
      · have hne_m : Finsupp.single v 2 ≠ Finsupp.single w 2 := by
          intro h
          have hv := congrArg (fun f : Fin N →₀ Nat => f v) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hwv)] at hv
        have hbf : (w == v) = false := beq_false_of_ne hwv
        simp [hne_m, hbf]
    rw [hcong, list_sum_nodup_ite (List.finRange N) (List.nodup_finRange N) w _]
    simp only [List.mem_finRange, ↓reduceIte]
  have hml : ∀ μ ∈ R.support, ∀ v : Fin N, μ v ≤ 1 := by
    intro μ hμ v
    by_contra hgt
    have hge2 : 2 ≤ μ v := by omega
    have hm_deg : monoDeg μ ≤ 2 := le_trans (monoDeg_le_polyDeg hμ) hR_deg
    have hv_le_sum : μ v ≤ monoDeg μ := by
      dsimp only [monoDeg, Finsupp.sum]
      by_cases hvs : v ∈ μ.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvs
      · rw [Finsupp.notMem_support_iff.mp hvs]; exact Nat.zero_le _
    have hμv_eq : μ v = 2 := by omega
    have hsum_single : ∑ u ∈ μ.support, μ u = 2 := by
      have hv_mem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
      have hge := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hv_mem
      have hle : ∑ u ∈ μ.support, μ u ≤ 2 := by simpa [monoDeg, Finsupp.sum] using hm_deg
      omega
    have hother : ∀ u : Fin N, u ≠ v → μ u = 0 := by
      intro u huv
      by_cases hu : u ∈ μ.support
      · have hv_mem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
        have hge : μ u + μ v ≤ ∑ w ∈ μ.support, μ w := by
          have hs := Finset.add_sum_erase μ.support (fun w => μ w) hv_mem
          have hu_er : u ∈ μ.support.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
          have hs2 := Finset.single_le_sum (f := fun w => μ w) (fun _ _ => Nat.zero_le _) hu_er
          omega
        omega
      · exact Finsupp.notMem_support_iff.mp hu
    have hμ_single : μ = Finsupp.single v 2 := by
      ext u
      by_cases huv : u = v
      · subst huv; simp [hμv_eq]
      · rw [hother u huv, Finsupp.single_eq_of_ne huv]
    have hR0 : R.coeff μ = 0 := by
      rw [hμ_single]
      dsimp only [R]
      rw [MvPolynomial.coeff_sub, hQ_coeff v, sub_self]
    exact MvPolynomial.mem_support_iff.mp hμ hR0
  have hR0 : R = 0 := multilinear_eq_zero_of_eval_bool R hml hR_zero
  exact sub_eq_zero.mp hR0

/-- Direct polynomial lifting of a linear `LSPlusDAGStep.combine` step over `MvPolynomial`. -/
noncomputable def combineMvPoly {n : Nat} (prev : List (QLineq n)) (lin : List (ℚ × Nat))
    (lp ln : List (ℚ × Fin n × Nat)) : MvPolynomial (Fin n) ℚ :=
  (lin.map fun t => t.1 • qLineqToMvPoly (prev.getD t.2 (.zero n))).sum +
  (lp.map fun t => t.1 • (qLineqToMvPoly (prev.getD t.2.2 (.zero n)) * MvPolynomial.X t.2.1)).sum +
  (ln.map fun t => t.1 • (qLineqToMvPoly (prev.getD t.2.2 (.zero n)) * (1 - MvPolynomial.X t.2.1))).sum

/-- Degree of `combineMvPoly` is at most `2`. -/
theorem combineMvPoly_deg_le {n : Nat} (prev : List (QLineq n)) (lin : List (ℚ × Nat))
    (lp ln : List (ℚ × Fin n × Nat)) :
    polyDeg (combineMvPoly prev lin lp ln) ≤ 2 := by
  dsimp only [combineMvPoly]
  refine le_trans (polyDeg_add_le _ _) (max_le (le_trans (polyDeg_add_le _ _) (max_le ?_ ?_)) ?_)
  · refine polyDeg_list_sum_le _ 2 fun p hp => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact le_trans (polyDeg_smul_le _ _) (le_trans (qLineqToMvPoly_deg_le _) (by omega))
  · refine polyDeg_list_sum_le _ 2 fun p hp => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    refine le_trans (polyDeg_smul_le _ _) (le_trans (polyDeg_mul_le _ _) ?_)
    have h1 := qLineqToMvPoly_deg_le (prev.getD t.2.2 (.zero n))
    have h2 : polyDeg (MvPolynomial.X t.2.1 : MvPolynomial (Fin n) ℚ) ≤ 1 := polyDeg_X_le t.2.1
    omega
  · refine polyDeg_list_sum_le _ 2 fun p hp => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    refine le_trans (polyDeg_smul_le _ _) (le_trans (polyDeg_mul_le _ _) ?_)
    have h1 := qLineqToMvPoly_deg_le (prev.getD t.2.2 (.zero n))
    have h2 := polyDeg_one_sub_X_le t.2.1
    omega

/-- Evaluating `combineMvPoly` at Boolean assignment `a` agrees with `LSPlusDAGStep.combinePoly`. -/
theorem combineMvPoly_evalBool {n : Nat} (prev : List (QLineq n)) (lin : List (ℚ × Nat))
    (lp ln : List (ℚ × Fin n × Nat)) (a : Assignment n) :
    MvPolynomial.eval (boolAssign ℚ a) (combineMvPoly prev lin lp ln) =
      (LSPlusDAGStep.combinePoly prev lin lp ln []).evalQ a := by
  dsimp only [combineMvPoly, LSPlusDAGStep.combinePoly]
  rw [map_add, map_add, PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_add,
    PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_add,
    PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_add,
    linTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ]
  have hsq0 : (sqTermsPoly (n := n) []).evalQ a = 0 := by
    simp [sqTermsPoly, PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_zero]
  rw [hsq0, add_zero]
  congr 1
  · congr 1
    · rw [qSum_eq_list_sum]
      clear lp ln
      induction lin with
      | nil => simp
      | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons, map_add, ih]
          congr 1
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, qLineqToMvPoly_evalBool]
    · rw [qSum_eq_list_sum]
      clear lin ln
      induction lp with
      | nil => simp
      | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons, map_add, ih]
          congr 1
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X,
            qLineqToMvPoly_evalBool, PNP.SumOfSquaresCoreAndDuality.QMLPoly.ofLit,
            PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_ofMLPoly, litPoly_eval]
          push_cast
          have hx : boolAssign ℚ a t.2.1 =
              if (⟨t.2.1, true⟩ : Lit n).eval a = true then (1 : ℚ) else 0 := by
            dsimp only [boolAssign, Lit.eval]
            rcases Bool.dichotomy (a t.2.1) with h | h <;> simp [h]
          rw [hx]; ring
  · rw [qSum_eq_list_sum]
    clear lin lp
    induction ln with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add, ih]
        congr 1
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_mul, map_sub, map_one,
          MvPolynomial.eval_X, qLineqToMvPoly_evalBool,
          PNP.SumOfSquaresCoreAndDuality.QMLPoly.ofLit,
          PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        push_cast
        have hx : 1 - boolAssign ℚ a t.2.1 =
            if (⟨t.2.1, false⟩ : Lit n).eval a = true then (1 : ℚ) else 0 := by
          dsimp only [boolAssign, Lit.eval]
          rcases Bool.dichotomy (a t.2.1) with h | h <;> simp [h]
        rw [hx]; ring

private structure SemiAlgStepExt {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (P : MvPolynomial (Fin N) ℚ) (maxSteps : Nat) where
  state : SemiAlgState axioms d
  idx : Nat
  idx_lt : idx < state.steps.length
  line_eq : state.line idx = P
  len_le : S.steps.length ≤ state.steps.length
  steps_le : state.steps.length ≤ S.steps.length + maxSteps
  preserves : ∀ i < S.steps.length, state.line i = S.line i

private noncomputable def buildScaleSteps {n : Nat} {axioms : List (MvPolynomial (Fin n) ℚ)}
    (S : SemiAlgState axioms 2) (idxMap : List Nat) (terms : List (ℚ × Nat))
    (hvalid : ∀ t ∈ terms, 0 ≤ t.1 ∧ idxMap.getD t.2 0 < S.steps.length) :
    { out : SemiAlgState axioms 2 × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + terms.length ∧
      out.2.length = terms.length ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line =
        terms.map fun t => t.1 • S.line (idxMap.getD t.2 0)) } := by
  induction terms generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, rfl, fun _ _ => rfl, ?_, rfl⟩
      intro _ h; nomatch h
  | cons t rest ih =>
      have ht := hvalid t List.mem_cons_self
      let e1 := S.extScale t.1 ht.1 ht.2
      have hrest : ∀ u ∈ rest, 0 ≤ u.1 ∧ idxMap.getD u.2 0 < e1.state.steps.length :=
        fun u hu => ⟨(hvalid u (List.mem_cons_of_mem _ hu)).1,
          lt_of_lt_of_le (hvalid u (List.mem_cons_of_mem _ hu)).2 e1.len_le⟩
      let r2 := ih e1.state hrest
      obtain ⟨hle2, hst2, hlen_eq, hpres2, hid_lt, hmap2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idx :: r2.1.2), le_trans e1.len_le hle2, ?_, ?_, ?_, ?_, ?_⟩
      · have := e1.steps_le; simp only [List.length_cons]; omega
      · simp [hlen_eq]
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le e1.idx_lt hle2
        · exact hid_lt idx hm
      · simp only [List.map_cons, hpres2 e1.idx e1.idx_lt, e1.line_eq]
        congr 1
        rw [hmap2]
        refine List.map_congr_left fun u hu => ?_
        rw [e1.preserves (idxMap.getD u.2 0) (hvalid u (List.mem_cons_of_mem _ hu)).2]

private noncomputable def buildLiftSteps {n : Nat} {axioms : List (MvPolynomial (Fin n) ℚ)}
    (sign : Bool) (S : SemiAlgState axioms 2) (idxMap : List Nat)
    (terms : List (ℚ × Fin n × Nat))
    (hvalid : ∀ t ∈ terms, 0 ≤ t.1 ∧ idxMap.getD t.2.2 0 < S.steps.length ∧
      polyDeg (S.line (idxMap.getD t.2.2 0)) ≤ 1) :
    { out : SemiAlgState axioms 2 × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + 2 * terms.length ∧
      out.2.length = terms.length ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line =
        terms.map fun t => t.1 • (S.line (idxMap.getD t.2.2 0) *
          if sign then MvPolynomial.X t.2.1 else 1 - MvPolynomial.X t.2.1)) } := by
  induction terms generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, rfl, fun _ _ => rfl, ?_, rfl⟩
      intro _ h; nomatch h
  | cons t rest ih =>
      have ht := hvalid t List.mem_cons_self
      let eMul : SemiAlgStepExt S
          (S.line (idxMap.getD t.2.2 0) *
            if sign then MvPolynomial.X t.2.1 else 1 - MvPolynomial.X t.2.1) 1 :=
        if hs : sign = true then
          let e := S.extMulVar ht.2.1 t.2.1 (by have := ht.2.2; omega)
          { state := e.state, idx := e.idx, idx_lt := e.idx_lt,
            line_eq := by simp [hs, e.line_eq],
            len_le := e.len_le, steps_le := e.steps_le, preserves := e.preserves }
        else
          let e := S.extMulOneSub ht.2.1 t.2.1 (by have := ht.2.2; omega)
          { state := e.state, idx := e.idx, idx_lt := e.idx_lt,
            line_eq := by simp [hs, e.line_eq],
            len_le := e.len_le, steps_le := e.steps_le, preserves := e.preserves }
      let eSc := eMul.state.extScale t.1 ht.1 eMul.idx_lt
      have hrest : ∀ u ∈ rest, 0 ≤ u.1 ∧ idxMap.getD u.2.2 0 < eSc.state.steps.length ∧
          polyDeg (eSc.state.line (idxMap.getD u.2.2 0)) ≤ 1 := fun u hu => by
        have hu0 := hvalid u (List.mem_cons_of_mem _ hu)
        refine ⟨hu0.1, lt_of_lt_of_le (lt_of_lt_of_le hu0.2.1 eMul.len_le) eSc.len_le, ?_⟩
        rw [eSc.preserves _ (lt_of_lt_of_le hu0.2.1 eMul.len_le), eMul.preserves _ hu0.2.1]
        exact hu0.2.2
      let r2 := ih eSc.state hrest
      obtain ⟨hle2, hst2, hlen_eq, hpres2, hid_lt, hmap2⟩ := r2.property
      refine ⟨(r2.1.1, eSc.idx :: r2.1.2), le_trans (le_trans eMul.len_le eSc.len_le) hle2,
        ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := eMul.steps_le; have h2 := eSc.steps_le; simp only [List.length_cons]; omega
      · simp [hlen_eq]
      · intro i hi
        exact (hpres2 i (lt_of_lt_of_le (lt_of_lt_of_le hi eMul.len_le) eSc.len_le)).trans
          ((eSc.preserves i (lt_of_lt_of_le hi eMul.len_le)).trans (eMul.preserves i hi))
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le eSc.idx_lt hle2
        · exact hid_lt idx hm
      · simp only [List.map_cons, hpres2 eSc.idx eSc.idx_lt, eSc.line_eq, eMul.line_eq]
        congr 1
        rw [hmap2]
        refine List.map_congr_left fun u hu => ?_
        have hu0 := hvalid u (List.mem_cons_of_mem _ hu)
        rw [eSc.preserves _ (lt_of_lt_of_le hu0.2.1 eMul.len_le), eMul.preserves _ hu0.2.1]

private noncomputable def buildBoolQuadSteps {n : Nat} {axioms : List (MvPolynomial (Fin n) ℚ)}
    (S : SemiAlgState axioms 2) (D : MvPolynomial (Fin n) ℚ) (vs : List (Fin n)) :
    { out : SemiAlgState axioms 2 × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + 2 * vs.length ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      (∀ idx ∈ out.2, idx < out.1.steps.length) ∧
      (out.2.map out.1.line =
        vs.map fun v =>
          D.coeff (Finsupp.single v 2) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) } := by
  induction vs generalizing S with
  | nil =>
      refine ⟨(S, []), le_refl _, by simp, fun _ _ => rfl, ?_, rfl⟩
      intro _ h; nomatch h
  | cons v rest ih =>
      let c := D.coeff (Finsupp.single v 2)
      let eOne : SemiAlgStepExt S
          (D.coeff (Finsupp.single v 2) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) 2 :=
        if hc : 0 ≤ c then
          let eSq := S.extPush (.varSqSub v) rfl (polyDeg_varSqSub_le v)
          let eSc := eSq.state.extScale c hc eSq.idx_lt
          { state := eSc.state
            idx := eSc.idx
            idx_lt := eSc.idx_lt
            line_eq := by
              rw [eSc.line_eq, eSq.line_eq]
              change c • (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = _
              rfl
            len_le := le_trans eSq.len_le eSc.len_le
            steps_le := by have := eSq.steps_le; have := eSc.steps_le; omega
            preserves := fun i hi =>
              (eSc.preserves i (lt_of_lt_of_le hi eSq.len_le)).trans (eSq.preserves i hi) }
        else
          have hnc : 0 ≤ -c := by linarith
          let eSq := S.extPush (.varSubSq v) rfl (polyDeg_varSubSq_le v)
          let eSc := eSq.state.extScale (-c) hnc eSq.idx_lt
          { state := eSc.state
            idx := eSc.idx
            idx_lt := eSc.idx_lt
            line_eq := by
              rw [eSc.line_eq, eSq.line_eq]
              change (-c) • (MvPolynomial.X v - MvPolynomial.X v ^ 2) =
                c • (MvPolynomial.X v ^ 2 - MvPolynomial.X v)
              rw [neg_smul, ← smul_neg, neg_sub]
            len_le := le_trans eSq.len_le eSc.len_le
            steps_le := by have := eSq.steps_le; have := eSc.steps_le; omega
            preserves := fun i hi =>
              (eSc.preserves i (lt_of_lt_of_le hi eSq.len_le)).trans (eSq.preserves i hi) }
      let r2 := ih eOne.state
      obtain ⟨hle2, hst2, hpres2, hid_lt, hmap2⟩ := r2.property
      refine ⟨(r2.1.1, eOne.idx :: r2.1.2), le_trans eOne.len_le hle2, ?_, ?_, ?_, ?_⟩
      · have := eOne.steps_le; simp only [List.length_cons]; omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi eOne.len_le)).trans (eOne.preserves i hi)
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hm
        · exact lt_of_lt_of_le eOne.idx_lt hle2
        · exact hid_lt idx hm
      · simp only [List.map_cons, hpres2 eOne.idx eOne.idx_lt, eOne.line_eq, hmap2]

private noncomputable def buildExtAddChain {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (idxs : List Nat) (hidxs : ∀ i ∈ idxs, i < S.steps.length) :
    SemiAlgStepExt S (idxs.map S.line).sum (idxs.length + 2) := by
  let B : Nat := (d + 1) * (N + 1) ^ d
  have hB : ∀ i ∈ idxs, polyTermSize (S.line i) ≤ B := fun i hi =>
    polyTermSize_le_of_polyDeg_le (S.line i) (S.line_deg_le (hidxs i hi))
  let e := S.extAddList idxs hidxs B hB
  exact
    { state := e.state
      idx := e.idx
      idx_lt := e.idx_lt
      line_eq := e.line_eq
      len_le := e.len_le
      steps_le := e.steps_le
      preserves := e.preserves }

private def findClauseIdx {n : Nat} : CNF n → Clause n → Nat
  | [], _ => 0
  | c :: cs, target => if c = target then 0 else findClauseIdx cs target + 1

private theorem findClauseIdx_spec {n : Nat} (cnf : CNF n) (target : Clause n)
    (hc : target ∈ cnf) :
    findClauseIdx cnf target < cnf.length ∧
    cnf.getD (findClauseIdx cnf target) [] = target := by
  induction cnf with
  | nil => cases hc
  | cons c cs ih =>
      dsimp only [findClauseIdx]
      by_cases heq : c = target
      · simp only [heq, ↓reduceIte]
        exact ⟨Nat.succ_pos _, rfl⟩
      · simp only [heq, ↓reduceIte]
        have hcs : target ∈ cs := (List.mem_cons.mp hc).resolve_left (Ne.symm heq)
        obtain ⟨hlt, hget⟩ := ih hcs
        refine ⟨Nat.succ_lt_succ hlt, ?_⟩
        simpa [List.getD_eq_getElem?_getD] using hget

private noncomputable def compileLSPlusLinearStep {n : Nat} {cnf : CNF n}
    (S : SemiAlgState (cnfToSemiAlgAxioms cnf) 2)
    (prevLS : List (LSPlusDAGLine n)) (idxMap : List Nat)
    (s : LSPlusDAGStep n) (hlin : s.isLinearLS = true) (hvalid : s.isValid cnf prevLS = true)
    (hinv : ∀ i < prevLS.length, idxMap.getD i 0 < S.steps.length ∧
      S.line (idxMap.getD i 0) = qLineqToMvPoly (prevLS.getD i (.zero n)).ineq) :
    SemiAlgStepExt S (qLineqToMvPoly (s.evalLine prevLS).ineq) (3 * s.wireCost + 3 * n + 8) := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hvalid
      let axIdx := findClauseIdx cnf c
      have hax := findClauseIdx_spec cnf c hc
      have hax_lt : axIdx < cnf.length := hax.1
      have hax_eq : cnf.getD axIdx [] = c := hax.2
      have hlt_ax : axIdx < (cnfToSemiAlgAxioms cnf).length := by
        dsimp only [cnfToSemiAlgAxioms]; rwa [List.length_map]
      have hdeg_ax : polyDeg (SemiAlgStep.eval (cnfToSemiAlgAxioms cnf)
          (semiAlgLines (cnfToSemiAlgAxioms cnf) S.steps) (.ax axIdx)) ≤ 2 := by
        dsimp only [SemiAlgStep.eval, cnfToSemiAlgAxioms]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hax_lt,
          Option.map_some, Option.getD_some]
        have heq_c : cnf[axIdx] = c := by
          simpa [List.getD_eq_getElem?_getD, hax_lt] using hax_eq
        rw [heq_c]
        exact le_trans (clauseToSemiAlgPoly_deg_le c) (by decide)
      let e := S.extPush (.ax axIdx) (by simp [SemiAlgStep.isWellFormed, hlt_ax]) hdeg_ax
      have hline_eq : SemiAlgStep.eval (cnfToSemiAlgAxioms cnf)
          (semiAlgLines (cnfToSemiAlgAxioms cnf) S.steps) (.ax axIdx) =
          qLineqToMvPoly (LSPlusDAGStep.evalLine prevLS (.axiomClause c)).ineq := by
        dsimp only [SemiAlgStep.eval, cnfToSemiAlgAxioms, LSPlusDAGStep.evalLine]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hax_lt,
          Option.map_some, Option.getD_some]
        have heq_c : cnf[axIdx] = c := by
          simpa [List.getD_eq_getElem?_getD, hax_lt] using hax_eq
        rw [heq_c, qLineqToMvPoly_ofClause]
      exact
        { state := e.state
          idx := e.idx
          idx_lt := e.idx_lt
          line_eq := e.line_eq.trans hline_eq
          len_le := e.len_le
          steps_le := by have := e.steps_le; dsimp only [LSPlusDAGStep.wireCost]; omega
          preserves := e.preserves }
  | axiomNonneg v =>
      let e := S.extPush (.varNonneg v) rfl (le_trans (polyDeg_X_le v) (by decide))
      exact
        { state := e.state
          idx := e.idx
          idx_lt := e.idx_lt
          line_eq := e.line_eq.trans (qLineqToMvPoly_varNonneg v).symm
          len_le := e.len_le
          steps_le := by have := e.steps_le; dsimp only [LSPlusDAGStep.wireCost]; omega
          preserves := e.preserves }
  | axiomUpper v =>
      let e := S.extPush (.varOneSub v) rfl (le_trans (polyDeg_one_sub_X_le v) (by decide))
      exact
        { state := e.state
          idx := e.idx
          idx_lt := e.idx_lt
          line_eq := e.line_eq.trans (qLineqToMvPoly_varUpper v).symm
          len_le := e.len_le
          steps_le := by have := e.steps_le; dsimp only [LSPlusDAGStep.wireCost]; omega
          preserves := e.preserves }
  | axiomOne =>
      let e := S.extPush .axiomOne rfl (by change polyDeg (1 : MvPolynomial (Fin n) ℚ) ≤ 2; simp)
      exact
        { state := e.state
          idx := e.idx
          idx_lt := e.idx_lt
          line_eq := e.line_eq.trans (qLineqToMvPoly_one n).symm
          len_le := e.len_le
          steps_le := by have := e.steps_le; dsimp only [LSPlusDAGStep.wireCost]; omega
          preserves := e.preserves }
  | combine lin lp ln sq target =>
      have hsq : sq = [] := by
        dsimp only [LSPlusDAGStep.isLinearLS] at hlin
        exact List.isEmpty_iff.mp hlin
      subst hsq
      simp only [LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.equivBool_eq_true_iff] at hvalid
      obtain ⟨⟨⟨⟨hlin_ok, hlp_ok⟩, hln_ok⟩, _⟩, heqv⟩ := hvalid
      let prevQ := prevLS.map LSPlusDAGLine.ineq
      have hprevQ_get : ∀ i < prevLS.length,
          prevQ.getD i (.zero n) = (prevLS.getD i (.zero n)).ineq := by
        intro i hi
        dsimp only [prevQ]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      have hlin_v : ∀ t ∈ lin, 0 ≤ t.1 ∧ idxMap.getD t.2 0 < S.steps.length :=
        fun t ht => ⟨(hlin_ok t ht).1, (hinv t.2 (hlin_ok t ht).2).1⟩
      let r1 := buildScaleSteps S idxMap lin hlin_v
      obtain ⟨hlen1, hst1, hlen1_eq, hpres1, hid1_lt, hmap1⟩ := r1.property
      let S1 := r1.1.1
      let idxs1 := r1.1.2
      have hlp_v : ∀ t ∈ lp, 0 ≤ t.1 ∧ idxMap.getD t.2.2 0 < S1.steps.length ∧
          polyDeg (S1.line (idxMap.getD t.2.2 0)) ≤ 1 := fun t ht => by
        have ht0 := hlp_ok t ht
        have hi := hinv t.2.2 ht0.2
        refine ⟨ht0.1, lt_of_lt_of_le hi.1 hlen1, ?_⟩
        rw [hpres1 _ hi.1, hi.2]
        exact qLineqToMvPoly_deg_le _
      let r2 := buildLiftSteps true S1 idxMap lp hlp_v
      obtain ⟨hlen2, hst2, hlen2_eq, hpres2, hid2_lt, hmap2⟩ := r2.property
      let S2 := r2.1.1
      let idxs2 := r2.1.2
      have hln_v : ∀ t ∈ ln, 0 ≤ t.1 ∧ idxMap.getD t.2.2 0 < S2.steps.length ∧
          polyDeg (S2.line (idxMap.getD t.2.2 0)) ≤ 1 := fun t ht => by
        have ht0 := hln_ok t ht
        have hi := hinv t.2.2 ht0.2
        refine ⟨ht0.1, lt_of_lt_of_le (lt_of_lt_of_le hi.1 hlen1) hlen2, ?_⟩
        rw [hpres2 _ (lt_of_lt_of_le hi.1 hlen1), hpres1 _ hi.1, hi.2]
        exact qLineqToMvPoly_deg_le _
      let r3 := buildLiftSteps false S2 idxMap ln hln_v
      obtain ⟨hlen3, hst3, hlen3_eq, hpres3, hid3_lt, hmap3⟩ := r3.property
      let S3 := r3.1.1
      let idxs3 := r3.1.2
      let allIdxs := idxs1 ++ idxs2 ++ idxs3
      have hall_lt : ∀ idx ∈ allIdxs, idx < S3.steps.length := by
        intro idx hidx
        dsimp only [allIdxs] at hidx
        rcases List.mem_append.mp hidx with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact lt_of_lt_of_le (lt_of_lt_of_le (hid1_lt idx h1) hlen2) hlen3
          · exact lt_of_lt_of_le (hid2_lt idx h2) hlen3
        · exact hid3_lt idx h3
      let eComb := buildExtAddChain S3 allIdxs hall_lt
      have heComb_eq : (allIdxs.map S3.line).sum = combineMvPoly prevQ lin lp ln := by
        dsimp only [allIdxs, combineMvPoly]
        rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
        have hm1 : (idxs1.map S3.line).sum =
            (lin.map fun t => t.1 • qLineqToMvPoly (prevQ.getD t.2 (.zero n))).sum := by
          have h1 : idxs1.map S3.line = idxs1.map S1.line :=
            List.map_congr_left fun i hi =>
              (hpres3 i (lt_of_lt_of_le (hid1_lt i hi) hlen2)).trans (hpres2 i (hid1_lt i hi))
          rw [h1, hmap1]
          congr 1
          refine List.map_congr_left fun t ht => ?_
          have hlt := (hlin_ok t ht).2
          rw [(hinv t.2 hlt).2, hprevQ_get t.2 hlt]
        have hm2 : (idxs2.map S3.line).sum =
            (lp.map fun t =>
              t.1 • (qLineqToMvPoly (prevQ.getD t.2.2 (.zero n)) * MvPolynomial.X t.2.1)).sum := by
          have h2 : idxs2.map S3.line = idxs2.map S2.line :=
            List.map_congr_left fun i hi => hpres3 i (hid2_lt i hi)
          rw [h2, hmap2]
          congr 1
          refine List.map_congr_left fun t ht => ?_
          have hlt := (hlp_ok t ht).2
          rw [hpres1 _ (hinv t.2.2 hlt).1, (hinv t.2.2 hlt).2, hprevQ_get t.2.2 hlt]
          simp
        have hm3 : (idxs3.map S3.line).sum =
            (ln.map fun t =>
              t.1 • (qLineqToMvPoly (prevQ.getD t.2.2 (.zero n)) *
                (1 - MvPolynomial.X t.2.1))).sum := by
          rw [hmap3]
          congr 1
          refine List.map_congr_left fun t ht => ?_
          have hlt := (hln_ok t ht).2
          rw [hpres2 _ (lt_of_lt_of_le (hinv t.2.2 hlt).1 hlen1), hpres1 _ (hinv t.2.2 hlt).1,
            (hinv t.2.2 hlt).2, hprevQ_get t.2.2 hlt]
          simp
        rw [hm1, hm2, hm3]
      let D : MvPolynomial (Fin n) ℚ := qLineqToMvPoly target - combineMvPoly prevQ lin lp ln
      have hD_deg : polyDeg D ≤ 2 :=
        le_trans (polyDeg_sub_le _ _) (max_le (le_trans (qLineqToMvPoly_deg_le target) (by decide))
          (combineMvPoly_deg_le prevQ lin lp ln))
      have hD_zero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign ℚ α) D = 0 := by
        intro α
        dsimp only [D]
        rw [map_sub, qLineqToMvPoly_evalBool, combineMvPoly_evalBool,
          PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_eq_of_equiv heqv, sub_self]
      have hD_decomp := deg2_vanishing_decomp D hD_deg hD_zero
      let r4 := buildBoolQuadSteps eComb.state D (List.finRange n)
      obtain ⟨hlen4, hst4, hpres4, hid4_lt, hmap4⟩ := r4.property
      let S4 := r4.1.1
      let idxsQ := r4.1.2
      let eQuad := buildExtAddChain S4 idxsQ hid4_lt
      have heQuad_eq : (idxsQ.map S4.line).sum = D := by
        rw [hmap4, ← hD_decomp]
      let eFin := eQuad.state.extAdd
        (lt_of_lt_of_le (lt_of_lt_of_le eComb.idx_lt hlen4) eQuad.len_le)
        eQuad.idx_lt
      have hpres_comb : eQuad.state.line eComb.idx = combineMvPoly prevQ lin lp ln := by
        rw [eQuad.preserves eComb.idx (lt_of_lt_of_le eComb.idx_lt hlen4),
          hpres4 eComb.idx eComb.idx_lt, eComb.line_eq, heComb_eq]
      have hfin_eq : eFin.state.line eFin.idx =
          qLineqToMvPoly (LSPlusDAGStep.evalLine prevLS (.combine lin lp ln [] target)).ineq := by
        rw [eFin.line_eq]
        change eQuad.state.line eComb.idx + eQuad.state.line eQuad.idx = qLineqToMvPoly target
        rw [hpres_comb, eQuad.line_eq, heQuad_eq]
        dsimp only [D]
        ring
      have hall_len : allIdxs.length = lin.length + lp.length + ln.length := by
        dsimp only [allIdxs]
        rw [List.length_append, List.length_append, hlen1_eq, hlen2_eq, hlen3_eq]
      refine
        { state := eFin.state
          idx := eFin.idx
          idx_lt := eFin.idx_lt
          line_eq := hfin_eq
          len_le := le_trans hlen1 (le_trans hlen2 (le_trans hlen3
            (le_trans eComb.len_le (le_trans hlen4 (le_trans eQuad.len_le eFin.len_le)))))
          steps_le := ?_
          preserves := fun i hi => by
            have ha := hpres1 i hi
            have hb := hpres2 i (lt_of_lt_of_le hi hlen1)
            have hc := hpres3 i (lt_of_lt_of_le hi (le_trans hlen1 hlen2))
            have hd := eComb.preserves i (lt_of_lt_of_le hi (le_trans hlen1 (le_trans hlen2 hlen3)))
            have he := hpres4 i (lt_of_lt_of_le hi (le_trans hlen1 (le_trans hlen2
              (le_trans hlen3 eComb.len_le))))
            have hf := eQuad.preserves i (lt_of_lt_of_le hi (le_trans hlen1 (le_trans hlen2
              (le_trans hlen3 (le_trans eComb.len_le hlen4)))))
            have hg := eFin.preserves i (lt_of_lt_of_le hi (le_trans hlen1 (le_trans hlen2
              (le_trans hlen3 (le_trans eComb.len_le (le_trans hlen4 eQuad.len_le))))))
            exact hg.trans (hf.trans (he.trans (hd.trans (hc.trans (hb.trans ha))))) }
      have hs4 : eComb.state.steps.length ≤ S3.steps.length + (lin.length + lp.length + ln.length + 2) := by
        simpa only [hall_len] using eComb.steps_le
      have hs5 : eQuad.state.steps.length ≤ S4.steps.length + (n + 2) := by
        have hlenq : idxsQ.length = n := by
          have := congrArg List.length hmap4
          simp only [List.length_map, List.length_finRange] at this
          exact this
        simpa only [hlenq] using eQuad.steps_le
      have hs6 := eFin.steps_le
      have hwc : (LSPlusDAGStep.combine lin lp ln ([] : List (ℚ × _)) target).wireCost =
          1 + lin.length + lp.length + ln.length := rfl
      have hfl : (List.finRange n).length = n := List.length_finRange
      have hst4' : S4.steps.length ≤ eComb.state.steps.length + 2 * n := by
        simpa only [hfl] using hst4
      dsimp only [S1, S2, S3, S4] at *
      omega

private noncomputable def compileLSPlusLinearSteps {n : Nat} {cnf : CNF n}
    (ss : List (LSPlusDAGStep n)) :
    ∀ (prevLS : List (LSPlusDAGLine n)) (S : SemiAlgState (cnfToSemiAlgAxioms cnf) 2)
      (idxMap : List Nat),
      ss.all LSPlusDAGStep.isLinearLS = true →
      lsPlusDAGStepsValid cnf prevLS ss = true →
      idxMap.length = prevLS.length →
      (∀ i < prevLS.length, idxMap.getD i 0 < S.steps.length ∧
        S.line (idxMap.getD i 0) = qLineqToMvPoly (prevLS.getD i (.zero n)).ineq) →
      { out : SemiAlgState (cnfToSemiAlgAxioms cnf) 2 × List Nat //
        S.steps.length ≤ out.1.steps.length ∧
        out.1.steps.length ≤ S.steps.length + (3 * n + 11) * (ss.map LSPlusDAGStep.wireCost).sum ∧
        out.2.length = prevLS.length + ss.length ∧
        (∀ i < S.steps.length, out.1.line i = S.line i) ∧
        (∀ i < prevLS.length + ss.length, out.2.getD i 0 < out.1.steps.length ∧
          out.1.line (out.2.getD i 0) =
            qLineqToMvPoly ((lsPlusDAGRun prevLS ss).getD i (.zero n)).ineq) } := by
  induction ss with
  | nil =>
      intro prevLS S idxMap _ _ hlen hinv
      exact ⟨(S, idxMap), le_refl _, by simp, by simpa using hlen, fun _ _ => rfl,
        fun i hi => by simpa [lsPlusDAGRun] using hinv i hi⟩
  | cons s rest ih =>
      intro prevLS S idxMap hlin hv hlen hinv
      simp only [List.all_cons, Bool.and_eq_true] at hlin
      simp only [lsPlusDAGStepsValid, Bool.and_eq_true] at hv
      have e1 := compileLSPlusLinearStep S prevLS idxMap s hlin.1 hv.1 hinv
      let prevLS1 := prevLS ++ [s.evalLine prevLS]
      let idxMap1 := idxMap ++ [e1.idx]
      have hinv1 : ∀ i < prevLS1.length, idxMap1.getD i 0 < e1.state.steps.length ∧
          e1.state.line (idxMap1.getD i 0) = qLineqToMvPoly (prevLS1.getD i (.zero n)).ineq := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevLS.length
        · have him : idxMap1.getD i 0 = idxMap.getD i 0 := by
            dsimp only [idxMap1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          have hpm : prevLS1.getD i (.zero n) = prevLS.getD i (.zero n) := by
            dsimp only [prevLS1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              ← List.getD_eq_getElem?_getD]
          rw [him, hpm]
          have h0 := hinv i hlt
          exact ⟨lt_of_lt_of_le h0.1 e1.len_le, (e1.preserves _ h0.1).trans h0.2⟩
        · have heq : i = prevLS.length := by omega
          subst heq
          have him : idxMap1.getD prevLS.length 0 = e1.idx := by
            dsimp only [idxMap1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show prevLS.length - idxMap.length = 0 by omega,
              List.getElem?_cons_zero, Option.getD_some]
          have hpm : prevLS1.getD prevLS.length (.zero n) = s.evalLine prevLS := by
            dsimp only [prevLS1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [him, hpm]
          exact ⟨e1.idx_lt, e1.line_eq⟩
      let r2 := ih prevLS1 e1.state idxMap1 hlin.2 hv.2 (by simp [prevLS1, idxMap1, hlen]) hinv1
      obtain ⟨hlen2, hst2, hlen2_eq, hpres2, hinv2⟩ := r2.property
      refine ⟨r2.1, le_trans e1.len_le hlen2, ?_, ?_, ?_, ?_⟩
      · have hs1 := e1.steps_le
        have hwc : 1 ≤ s.wireCost := by
          cases s <;> simp [LSPlusDAGStep.wireCost]; omega
        have hmul : 3 * s.wireCost + 3 * n + 8 ≤ (3 * n + 11) * s.wireCost := by
          have h1 : 3 * n + 8 ≤ (3 * n + 8) * s.wireCost := Nat.le_mul_of_pos_right _ hwc
          have hdist : (3 * n + 11) * s.wireCost = 3 * s.wireCost + (3 * n + 8) * s.wireCost := by
            ring
          omega
        rw [List.map_cons, List.sum_cons, Nat.mul_add]
        have h12 : e1.state.steps.length ≤ S.steps.length + (3 * n + 11) * s.wireCost := by omega
        omega
      · simp only [prevLS1, List.length_append, List.length_singleton] at hlen2_eq
        simp only [List.length_cons]
        omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · intro i hi
        simp only [List.length_cons] at hi
        exact hinv2 i (by simp only [prevLS1, List.length_append, List.length_singleton]; omega)

/-- Compile any linear `LSPlusDAGProof` (`steps.all isLinearLS = true`) into a
`DynamicSemiAlgCNFProof 2 cnf` of size at most `50 * (π.wireSize + n + 2) ^ 4`. -/
noncomputable def lsPlusLinear_to_dynamicSemiAlg {n : Nat} {cnf : CNF n}
    (π : LSPlusDAGProof cnf) (hlin : π.steps.all LSPlusDAGStep.isLinearLS = true) :
    DynamicSemiAlgCNFProof 2 cnf :=
  let init : SemiAlgState (cnfToSemiAlgAxioms cnf) 2 := SemiAlgState.empty _ 2
  let comp := compileLSPlusLinearSteps π.steps [] init [] hlin π.valid rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  let S1 := comp.1.1
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := comp.2.2.2.2.2 (π.steps.length - 1) (by omega)
  let lastLine := (lsPlusDAGRun [] π.steps).getD (π.steps.length - 1) (.zero n)
  have hc : lastLine.ineq.isContradiction = true := π.last_contra
  have hcon := qLineqToMvPoly_of_isContradiction hc
  let c : ℚ := 1 / lastLine.ineq.rhs
  have hc_pos : 0 ≤ c := div_nonneg zero_le_one (le_of_lt hcon.1)
  let eFin := S1.extScale c hc_pos hlast.1
  have hneg1 : eFin.state.line eFin.idx = -1 := by
    rw [eFin.line_eq, hlast.2, hcon.2, MvPolynomial.smul_eq_C_mul, ← map_mul]
    have hr_ne : lastLine.ineq.rhs ≠ 0 := ne_of_gt hcon.1
    have hmul : c * (-lastLine.ineq.rhs) = -1 := by
      dsimp only [c]; field_simp [hr_ne]
    rw [hmul, map_neg, map_one]
  eFin.state.toProof eFin.idx_lt (by
    have h1 := eFin.steps_le
    have h2 : eFin.idx = S1.steps.length := rfl
    have h3 : eFin.idx < eFin.state.steps.length := eFin.idx_lt
    omega) hneg1

/-- Step-count and polynomial size bound of `lsPlusLinear_to_dynamicSemiAlg`. -/
theorem lsPlusLinear_to_dynamicSemiAlg_size_le {n : Nat} {cnf : CNF n}
    (π : LSPlusDAGProof cnf) (hlin : π.steps.all LSPlusDAGStep.isLinearLS = true) :
    (lsPlusLinear_to_dynamicSemiAlg π hlin).length ≤ (3 * n + 11) * π.wireSize + 1 ∧
    (lsPlusLinear_to_dynamicSemiAlg π hlin).size ≤ 50 * (π.wireSize + n + 2) ^ 4 := by
  dsimp only [lsPlusLinear_to_dynamicSemiAlg, DynamicSemiAlgProof.length,
    DynamicSemiAlgProof.size, SemiAlgState.toProof]
  set init : SemiAlgState (cnfToSemiAlgAxioms cnf) 2 := SemiAlgState.empty _ 2
  set comp := compileLSPlusLinearSteps π.steps [] init [] hlin π.valid rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  set S1 := comp.1.1
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := comp.2.2.2.2.2 (π.steps.length - 1) (by omega)
  let lastLine := (lsPlusDAGRun [] π.steps).getD (π.steps.length - 1) (.zero n)
  let c : ℚ := 1 / lastLine.ineq.rhs
  have hcon := qLineqToMvPoly_of_isContradiction π.last_contra
  have hc_pos : 0 ≤ c := div_nonneg zero_le_one (le_of_lt hcon.1)
  set eFin := S1.extScale c hc_pos hlast.1
  have hlen1 : S1.steps.length ≤ (3 * n + 11) * π.wireSize := by
    simpa only [S1, init, SemiAlgState.empty, List.length_nil, Nat.zero_add,
      LSPlusDAGProof.wireSize] using comp.2.2.1
  have hsteps : eFin.state.steps.length ≤ (3 * n + 11) * π.wireSize + 1 := by
    have := eFin.steps_le; omega
  refine ⟨hsteps, ?_⟩
  have htot := eFin.state.totalSize_le_of_steps_le
  change eFin.state.totalSize ≤ 50 * (π.wireSize + n + 2) ^ 4
  have h1 : eFin.state.steps.length ≤ 11 * (n + 2) * (π.wireSize + 1) := by
    have hmul : (3 * n + 11) * π.wireSize + 1 ≤ 11 * (n + 2) * (π.wireSize + 1) := by nlinarith
    exact le_trans hsteps hmul
  have h2 : (2 + 1) * (n + 1) ^ 2 + 1 ≤ 4 * (n + 2) ^ 2 := by nlinarith
  have h3 := le_trans htot (Nat.mul_le_mul h1 h2)
  have h4 : 11 * (n + 2) * (π.wireSize + 1) * (4 * (n + 2) ^ 2) ≤ 50 * (π.wireSize + n + 2) ^ 4 := by
    have ha : n + 2 ≤ π.wireSize + n + 2 := by omega
    have hb : π.wireSize + 1 ≤ π.wireSize + n + 2 := by omega
    have ha2 : (n + 2) ^ 2 ≤ (π.wireSize + n + 2) ^ 2 := Nat.pow_le_pow_left ha 2
    nlinarith
  exact le_trans h3 h4

/-- Linear `LS` DAG proof system measured by term-wire size (`π.wireSize`). -/
def lsDAGWireSystem : CNFProofSystem where
  Proof := fun cnf => LSDAGProof cnf
  size := fun π => π.wireSize
  sound := fun π => lsDAGProof_sound π

/-- **`LS ≤_p LS₂` (`ls2_p_simulates_lsDAGWire`):**
Dynamic `LS₂` polynomially simulates linear `LS` DAG proofs (`lsDAGWireSystem`). -/
theorem ls2_p_simulates_lsDAGWire : PSimulates (dynamicSemiAlgSystem 2) lsDAGWireSystem :=
  ⟨50, 4, fun {n cnf} π =>
    ⟨lsPlusLinear_to_dynamicSemiAlg π.toLSPlusDAGProof π.linear_only, by
      have h := (lsPlusLinear_to_dynamicSemiAlg_size_le π.toLSPlusDAGProof π.linear_only).2
      change (lsPlusLinear_to_dynamicSemiAlg π.toLSPlusDAGProof π.linear_only).size ≤
        50 * (π.wireSize + cnfSize cnf + n + 2) ^ 4
      have hm : π.wireSize + n + 2 ≤ π.wireSize + cnfSize cnf + n + 2 := by omega
      exact le_trans h (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left hm 4))⟩⟩

private def pureStepToLSWire {n : Nat} (prev : List (QLineq n)) : LS0SplitDAGStep n → LSPlusDAGStep n
  | .axiomClause c => .axiomClause c
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomOne => .axiomOne
  | .add i j => .combine [(1, i), (1, j)] [] [] [] ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale c i => .combine [(c, i)] [] [] [] ((prev.getD i (.zero n)).scale c)
  | .cgDiv _ _ => .axiomOne
  | .branchVar v i₀ i₁ _ _ target => .combine [] [(1, v, i₁)] [(1, v, i₀)] [] target
  | .splitCut _ _ _ _ _ _ _ => .axiomOne

private def pureStepsToLSWire {n : Nat} :
    List (QLineq n) → List (LS0SplitDAGStep n) → List (LSPlusDAGStep n)
  | _prev, [] => []
  | prev, s :: ss => pureStepToLSWire prev s :: pureStepsToLSWire (prev ++ [s.ineq prev]) ss

private theorem pureStepToLSWire_ineq {n : Nat} {cnf : CNF n} {prev : List (QLineq n)}
    {prevLS : List (LSPlusDAGLine n)} {s : LS0SplitDAGStep n}
    (hpure : s.isPureLS0 = true) (hval : s.isValid cnf prev = true)
    (heq : prevLS.map LSPlusDAGLine.ineq = prev) :
    (pureStepToLSWire prev s).isLinearLS = true ∧
    (pureStepToLSWire prev s).isValid cnf prevLS = true ∧
    ((pureStepToLSWire prev s).evalLine prevLS).ineq = s.ineq prev ∧
    (pureStepToLSWire prev s).wireCost ≤ 3 := by
  have hlen : prevLS.length = prev.length := by rw [← heq, List.length_map]
  cases s with
  | axiomClause c => exact ⟨rfl, hval, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
  | axiomNonneg _ => exact ⟨rfl, rfl, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
  | axiomUpper _ => exact ⟨rfl, rfl, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
  | axiomOne => exact ⟨rfl, rfl, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
  | add i j =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      refine ⟨rfl, ?_, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
      simp only [pureStepToLSWire, LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.equivBool_eq_true_iff]
      refine ⟨⟨⟨⟨?_, fun _ h => by cases h⟩, fun _ h => by cases h⟩, fun _ h => by cases h⟩, ?_⟩
      · rintro t (rfl | rfl)
        · exact ⟨zero_le_one, by rw [hlen]; exact hval.1⟩
        · exact ⟨zero_le_one, by rw [hlen]; exact hval.2⟩
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        dsimp only [LSPlusDAGStep.combinePoly, linTermsPoly, liftTermsPoly, sqTermsPoly]
        simp only [List.foldr_cons, List.foldr_nil,
          PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_add,
          PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_scale,
          PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_zero, add_zero, one_mul, heq]
        rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.add_evalBool]
        dsimp only [QLineq.add]; ring
  | scale c i =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      refine ⟨rfl, ?_, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
      simp only [pureStepToLSWire, LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true,
        List.mem_singleton, decide_eq_true_eq,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.equivBool_eq_true_iff]
      refine ⟨⟨⟨⟨fun _ ht => ht ▸ ⟨hval.2, by rw [hlen]; exact hval.1⟩,
        fun _ h => by cases h⟩, fun _ h => by cases h⟩, fun _ h => by cases h⟩, ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [LSPlusDAGStep.combinePoly, linTermsPoly, liftTermsPoly, sqTermsPoly]
      simp only [List.foldr_cons, List.foldr_nil,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_add,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_scale,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_zero, add_zero, heq]
      rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.scale_evalBool]
      dsimp only [QLineq.scale]; ring
  | cgDiv _ _ => simp [LS0SplitDAGStep.isPureLS0] at hpure
  | branchVar v i₀ i₁ α β target =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hval
      obtain ⟨⟨⟨⟨⟨hi0, hi1⟩, _⟩, _⟩, h0⟩, h1⟩ := hval
      refine ⟨rfl, ?_, rfl, by simp [pureStepToLSWire, LSPlusDAGStep.wireCost]⟩
      simp only [pureStepToLSWire, LSPlusDAGStep.isValid, List.all_nil, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, List.all_cons, decide_eq_true_eq,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.equivBool_eq_true_iff]
      refine ⟨⟨⟨zero_le_one, by rw [hlen]; exact hi1⟩, ⟨zero_le_one, by rw [hlen]; exact hi0⟩⟩, ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [LSPlusDAGStep.combinePoly, linTermsPoly, liftTermsPoly, sqTermsPoly]
      simp only [List.foldr_cons, List.foldr_nil,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_add,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_scale,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_mul,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_zero, add_zero, zero_add, one_mul, heq, h0, h1]
      rw [PNP.SumOfSquaresCoreAndDuality.QMLPoly.ofLit,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.ofLit,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_ofMLPoly,
        PNP.SumOfSquaresCoreAndDuality.QMLPoly.evalQ_ofMLPoly,
        litPoly_eval, litPoly_eval,
        QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ,
        QLineq.toQMLPoly_evalQ, QLineq.addVarTerm_evalBool, QLineq.addVarTerm_evalBool]
      dsimp only [QLineq.addVarTerm]
      cases h : a v <;> simp [Lit.eval, h]
  | splitCut _ _ _ _ _ _ _ => simp [LS0SplitDAGStep.isPureLS0] at hpure

private theorem pureStepsToLSWire_inv {n : Nat} (cnf : CNF n) (ss : List (LS0SplitDAGStep n)) :
    ∀ (prev : List (QLineq n)) (prevLS : List (LSPlusDAGLine n)),
      prevLS.map LSPlusDAGLine.ineq = prev →
      ss.all LS0SplitDAGStep.isPureLS0 = true →
      ls0SplitStepsValid cnf prev ss = true →
      (pureStepsToLSWire prev ss).all LSPlusDAGStep.isLinearLS = true ∧
      lsPlusDAGStepsValid cnf prevLS (pureStepsToLSWire prev ss) = true ∧
      (pureStepsToLSWire prev ss).length = ss.length ∧
      ((pureStepsToLSWire prev ss).map LSPlusDAGStep.wireCost).sum ≤ 3 * ss.length ∧
      (lsPlusDAGRun prevLS (pureStepsToLSWire prev ss)).map LSPlusDAGLine.ineq =
        ls0SplitRun prev ss := by
  induction ss with
  | nil =>
      intro prev prevLS heq _ _
      exact ⟨rfl, rfl, rfl, Nat.zero_le _, heq⟩
  | cons s rest ih =>
      intro prev prevLS heq hp hv
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [ls0SplitStepsValid, Bool.and_eq_true] at hv
      have hs := pureStepToLSWire_ineq hp.1 hv.1 heq
      have heq' : (prevLS ++ [(pureStepToLSWire prev s).evalLine prevLS]).map LSPlusDAGLine.ineq =
          prev ++ [s.ineq prev] := by
        rw [List.map_append, List.map_singleton, heq, hs.2.2.1]
      have hrest := ih (prev ++ [s.ineq prev]) (prevLS ++ [(pureStepToLSWire prev s).evalLine prevLS])
        heq' hp.2 hv.2
      dsimp only [pureStepsToLSWire]
      refine ⟨?_, ?_, ?_, ?_, hrest.2.2.2.2⟩
      · rw [List.all_cons, hs.1, hrest.1]; rfl
      · rw [lsPlusDAGStepsValid, hs.2.1, hrest.2.1]; rfl
      · rw [List.length_cons, List.length_cons, hrest.2.2.1]
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hs.2.2.2; have := hrest.2.2.2.1; omega

/-- Compile any `PureLS0DAGProof` into an `LSDAGProof` with linear wire size `≤ 3 * π.size`. -/
def pureLS0_to_lsDAGWire {n : Nat} {cnf : CNF n} (π : PureLS0DAGProof cnf) : LSDAGProof cnf :=
  let hspec := pureStepsToLSWire_inv cnf π.steps [] [] rfl π.pure_ls0 π.valid
  { steps := pureStepsToLSWire [] π.steps
    valid := hspec.2.1
    nonempty := fun e => π.nonempty (by
      have hl : (pureStepsToLSWire [] π.steps).length = π.steps.length := hspec.2.2.1
      rw [e] at hl; cases hl_eq : π.steps with
      | nil => rfl
      | cons _ _ => rw [hl_eq] at hl; cases hl)
    last_contra := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlen : (pureStepsToLSWire [] π.steps).length = π.steps.length := hspec.2.2.1
      have hlt : π.steps.length - 1 < (lsPlusDAGRun [] (pureStepsToLSWire [] π.steps)).length := by
        rw [lsPlusDAGRun_length, List.length_nil, Nat.zero_add, hlen]; omega
      have hineq : ((lsPlusDAGRun [] (pureStepsToLSWire [] π.steps)).getD
          ((pureStepsToLSWire [] π.steps).length - 1) (.zero n)).ineq =
          (ls0SplitRun [] π.steps).getD (π.steps.length - 1) (.zero n) := by
        rw [hlen]
        have hm := congrArg (fun xs => xs.getD (π.steps.length - 1) (.zero n)) hspec.2.2.2.2
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] using hm
      rw [hineq]; exact π.last_contra
    linear_only := hspec.1 }

/-- **`Pure-LS₀ ≤_p LS₂` (`ls2_p_simulates_pureLS0DAG`):** -/
theorem ls2_p_simulates_pureLS0DAG : PSimulates (dynamicSemiAlgSystem 2) pureLS0DAGSystem :=
  ⟨50 * 3 ^ 4, 4, fun {n cnf} π => by
    let πls := pureLS0_to_lsDAGWire π
    have hw : πls.wireSize ≤ 3 * π.size :=
      (pureStepsToLSWire_inv cnf π.steps [] [] rfl π.pure_ls0 π.valid).2.2.2.1
    refine ⟨lsPlusLinear_to_dynamicSemiAlg πls.toLSPlusDAGProof πls.linear_only, ?_⟩
    have hs := (lsPlusLinear_to_dynamicSemiAlg_size_le πls.toLSPlusDAGProof πls.linear_only).2
    change (lsPlusLinear_to_dynamicSemiAlg πls.toLSPlusDAGProof πls.linear_only).size ≤
      50 * 3 ^ 4 * (π.size + cnfSize cnf + n + 2) ^ 4
    have hm : πls.wireSize + n + 2 ≤ 3 * (π.size + cnfSize cnf + n + 2) := by
      dsimp only [PNP.LSAndLSPlusDAGProofCore.LS0SplitDAGProof.size] at hw ⊢
      omega
    have hm4 : (πls.wireSize + n + 2) ^ 4 ≤ 3 ^ 4 * (π.size + cnfSize cnf + n + 2) ^ 4 := by
      have := Nat.pow_le_pow_left hm 4
      rwa [Nat.mul_pow] at this
    exact le_trans hs (by nlinarith)⟩

/-- **`DAGRes ≤_p LS₂` (`ls2_p_simulates_dagRes`):**
Dynamic `LS₂` polynomially simulates general DAG Resolution. -/
theorem ls2_p_simulates_dagRes : PSimulates (dynamicSemiAlgSystem 2) dagResSystem := by
  obtain ⟨C1, k1, h1⟩ := ls2_p_simulates_pureLS0DAG
  obtain ⟨C2, k2, h2⟩ := dagRes_embeds_in_pureLS0DAG
  refine ⟨C1 * (C2 + 1) ^ k1, (k2 + 1) * k1, fun {n cnf} π => ?_⟩
  obtain ⟨π0, hπ0⟩ := h2 π
  obtain ⟨π2, hπ2⟩ := h1 π0
  refine ⟨π2, ?_⟩
  let M : Nat := dagResSystem.size π + cnfSize cnf + n + 2
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  have hm0 : pureLS0DAGSystem.size π0 ≤ C2 * M ^ k2 := hπ0
  have hM_le : cnfSize cnf + n + 2 ≤ M ^ (k2 + 1) := by
    have h1_le : 1 ≤ M ^ k2 := Nat.one_le_pow k2 M hM_pos
    calc
      cnfSize cnf + n + 2 ≤ M := by dsimp only [M]; omega
      _ = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * M ^ k2 := Nat.mul_le_mul_left M h1_le
      _ = M ^ (k2 + 1) := (pow_succ' M k2).symm
  have hpow : M ^ k2 ≤ M ^ (k2 + 1) := Nat.pow_le_pow_right hM_pos (by omega)
  have hm1 : pureLS0DAGSystem.size π0 + cnfSize cnf + n + 2 ≤ (C2 + 1) * M ^ (k2 + 1) := by
    nlinarith
  have hm_k1 : (pureLS0DAGSystem.size π0 + cnfSize cnf + n + 2) ^ k1 ≤
      (C2 + 1) ^ k1 * M ^ ((k2 + 1) * k1) := by
    have := Nat.pow_le_pow_left hm1 k1
    rwa [Nat.mul_pow, ← Nat.pow_mul] at this
  have hres := le_trans hπ2 (Nat.mul_le_mul_left C1 hm_k1)
  rwa [← Nat.mul_assoc] at hres

/-! ## Section 2: Inlined DAG `GHP02 Lemma 5.1` (`LS₃`) -/

/-- Sum of signed unary variables `(v, sign) ↦ (+x_v or -x_v)`. -/
noncomputable def ghpLin {N : Nat} (ts : List (Fin N × Bool)) : MvPolynomial (Fin N) ℚ :=
  (ts.map fun t => if t.2 then MvPolynomial.X t.1 else -MvPolynomial.X t.1).sum

/-- Quadratic interval polynomial `D_c(L) := (L - c)(L - (c + 1))`, nonnegative when `L ∉ (c, c + 1)`. -/
noncomputable def ghpQuad {N : Nat} (L : MvPolynomial (Fin N) ℚ) (c : Int) :
    MvPolynomial (Fin N) ℚ :=
  (L - MvPolynomial.C (c : ℚ)) * (L - MvPolynomial.C ((c : ℚ) + 1))

/-- Degree of `ghpLin ts` is at most `1`. -/
theorem ghpLin_deg_le {N : Nat} (ts : List (Fin N × Bool)) : polyDeg (ghpLin ts) ≤ 1 := by
  dsimp only [ghpLin]
  refine polyDeg_list_sum_le _ 1 fun p hp => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
  by_cases hb : t.2 = true
  · simp [hb, polyDeg_X_le]
  · simp [hb, polyDeg_neg, polyDeg_X_le]

/-- `polyTermSize (ghpLin ts) ≤ 2 * ts.length`. -/
theorem ghpLin_termSize_le {N : Nat} (ts : List (Fin N × Bool)) :
    polyTermSize (ghpLin ts) ≤ 2 * ts.length := by
  dsimp only [ghpLin]
  refine le_trans (polyTermSize_list_sum_le _) ?_
  induction ts with
  | nil => simp
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : polyTermSize (if t.2 = true then (MvPolynomial.X t.1 : MvPolynomial (Fin N) ℚ)
          else -MvPolynomial.X t.1) ≤ 2 := by
        cases t.2 <;> simp [polyTermSize_X_le]
      omega

/-- `polyDeg (ghpQuad (ghpLin ts) c) ≤ 2`. -/
theorem ghpQuad_deg_le {N : Nat} (ts : List (Fin N × Bool)) (c : Int) :
    polyDeg (ghpQuad (ghpLin ts) c) ≤ 2 := by
  dsimp only [ghpQuad]
  refine le_trans (polyDeg_mul_le _ _) ?_
  have h1 : polyDeg (ghpLin ts - MvPolynomial.C (c : ℚ)) ≤ 1 :=
    le_trans (polyDeg_sub_le _ _) (max_le (ghpLin_deg_le ts) (by rw [polyDeg_C]; exact Nat.zero_le 1))
  have h2 : polyDeg (ghpLin ts - MvPolynomial.C ((c : ℚ) + 1)) ≤ 1 :=
    le_trans (polyDeg_sub_le _ _) (max_le (ghpLin_deg_le ts) (by rw [polyDeg_C]; exact Nat.zero_le 1))
  omega

/-- `polyTermSize (ghpQuad (ghpLin ts) c) ≤ (2 * ts.length + 1) ^ 2`. -/
theorem ghpQuad_termSize_le {N : Nat} (ts : List (Fin N × Bool)) (c : Int) :
    polyTermSize (ghpQuad (ghpLin ts) c) ≤ (2 * ts.length + 1) ^ 2 := by
  dsimp only [ghpQuad]
  have h1 : polyTermSize (ghpLin ts - MvPolynomial.C (c : ℚ)) ≤ 2 * ts.length + 1 :=
    le_trans (polyTermSize_sub_le _ _) (Nat.add_le_add (ghpLin_termSize_le ts) (polyTermSize_C_le _))
  have h2 : polyTermSize (ghpLin ts - MvPolynomial.C ((c : ℚ) + 1)) ≤ 2 * ts.length + 1 :=
    le_trans (polyTermSize_sub_le _ _) (Nat.add_le_add (ghpLin_termSize_le ts) (polyTermSize_C_le _))
  rw [sq]
  exact le_trans (polyTermSize_mul_le _ _) (Nat.mul_le_mul h1 h2)

private theorem ghpQuad_empty {N : Nat} (c : Int) :
    ghpQuad (ghpLin ([] : List (Fin N × Bool))) c = MvPolynomial.C ((c : ℚ) * ((c : ℚ) + 1)) := by
  dsimp only [ghpQuad, ghpLin]
  simp only [List.map_nil, List.sum_nil, zero_sub]
  rw [neg_mul_neg, ← map_mul]

private theorem int_mul_add_one_nonneg (c : Int) : 0 ≤ (c : ℚ) * ((c : ℚ) + 1) := by
  by_cases hc : (0 : Int) ≤ c
  · have hq : (0 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    exact mul_nonneg hq (by linarith)
  · have hle : c ≤ -1 := by omega
    have hq : ((c : Int) : ℚ) ≤ -1 := by exact_mod_cast hle
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private theorem ghpQuad_step_pos {N : Nat} (L' : MvPolynomial (Fin N) ℚ) (v : Fin N) (c : Int) :
    ghpQuad (L' + MvPolynomial.X v) c =
      ghpQuad L' c * (1 - MvPolynomial.X v) + ghpQuad L' (c - 1) * MvPolynomial.X v +
        (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
  dsimp only [ghpQuad]
  push_cast
  simp only [map_sub, map_add, map_one]
  ring

private theorem ghpQuad_step_neg {N : Nat} (L' : MvPolynomial (Fin N) ℚ) (v : Fin N) (c : Int) :
    ghpQuad (L' - MvPolynomial.X v) c =
      ghpQuad L' c * (1 - MvPolynomial.X v) + ghpQuad L' (c + 1) * MvPolynomial.X v +
        (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
  dsimp only [ghpQuad]
  push_cast
  simp only [map_add, map_one]
  ring

private noncomputable def ghp02BaseBuild {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (lo : Int) (len : Nat) :
    { out : SemiAlgState axioms d × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + 2 * len ∧
      out.1.totalSize ≤ S.totalSize + 4 * len ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = len ∧
      (∀ k < len, out.2.getD k 0 < out.1.steps.length ∧
        out.1.line (out.2.getD k 0) = ghpQuad (ghpLin ([] : List (Fin N × Bool))) (lo + (k : Int))) } := by
  induction len generalizing S lo with
  | zero =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, ?_⟩
      intro _ hk; omega
  | succ m ih =>
      let e1 := S.extConst ((lo : ℚ) * ((lo : ℚ) + 1)) (int_mul_add_one_nonneg lo)
      let r2 := ih e1.state (lo + 1)
      obtain ⟨hle2, hst2, hsz2, hpres2, hlen_eq, hget2⟩ := r2.property
      refine ⟨(r2.1.1, e1.idx :: r2.1.2), le_trans e1.len_le hle2, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; have := e1.steps_le; omega
      · dsimp only; have := e1.size_le; omega
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi e1.len_le)).trans (e1.preserves i hi)
      · simp [hlen_eq]
      · intro k hk
        cases k with
        | zero =>
            refine ⟨lt_of_lt_of_le e1.idx_lt hle2, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              Nat.cast_zero, add_zero]
            rw [hpres2 e1.idx e1.idx_lt, e1.line_eq, ghpQuad_empty]
        | succ j =>
            have hj : j < m := by omega
            have h2 := hget2 j hj
            refine ⟨h2.1, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h2 ⊢
            rw [h2.2]
            congr 1
            push_cast
            ring

private theorem ghp02_layer_step_size (T S0 S1 S2 S3 S4 p1 p2 p3 p4 : Nat)
    (hs1 : S1 ≤ S0 + (p1 + 1)) (hs2 : S2 ≤ S1 + (p2 + 1))
    (hs3 : S3 ≤ S2 + (p3 + 1)) (hs4 : S4 ≤ S3 + (p4 + 1))
    (hp1 : p1 ≤ 3 * (2 * T + 2) ^ 2) (hp2 : p2 ≤ 2 * (2 * T + 2) ^ 2)
    (hp3 : p3 ≤ 5 * (2 * T + 2) ^ 2) (hp4 : p4 ≤ 12 * (2 * T + 2) ^ 2) :
    S4 ≤ S0 + 4 * (12 * (2 * T + 2) ^ 2 + 1) := by
  let Q := (2 * T + 2) ^ 2
  change p1 ≤ 3 * Q at hp1
  change p2 ≤ 2 * Q at hp2
  change p3 ≤ 5 * Q at hp3
  change p4 ≤ 12 * Q at hp4
  change S4 ≤ S0 + 4 * (12 * Q + 1)
  omega

private noncomputable def ghp02LayerBuild {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (hd : 3 ≤ d) (v : Fin N) (sign : Bool)
    (rest : List (Fin N × Bool)) (sqIdx : Nat) (hsq_lt : sqIdx < S.steps.length)
    (hsq_eq : S.line sqIdx = MvPolynomial.X v ^ 2 - MvPolynomial.X v)
    (idxs1 : List Nat) (lo : Int) (off len : Nat)
    (hidxs : ∀ j < off + len + 1, idxs1.getD j 0 < S.steps.length ∧
      S.line (idxs1.getD j 0) =
        ghpQuad (ghpLin rest) ((if sign then lo - 1 else lo) + (j : Int))) :
    { out : SemiAlgState axioms d × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + 4 * len ∧
      out.1.totalSize ≤ S.totalSize + 4 * len * (12 * (2 * (rest.length + 1) + 2) ^ 2 + 1) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = len ∧
      (∀ k < len, out.2.getD k 0 < out.1.steps.length ∧
        out.1.line (out.2.getD k 0) =
          ghpQuad (ghpLin ((v, sign) :: rest)) (lo + ((off + k : Nat) : Int))) } := by
  induction len generalizing S off with
  | zero =>
      refine ⟨(S, []), le_refl _, by simp, by simp, fun _ _ => rfl, rfl, ?_⟩
      intro _ hk; omega
  | succ m ih =>
      let idxA := idxs1.getD off 0
      let idxB := idxs1.getD (off + 1) 0
      have hA := hidxs off (by omega)
      have hB := hidxs (off + 1) (by omega)
      let c : Int := lo + (off : Int)
      let idx_c : Nat := if sign then idxB else idxA
      let idx_s : Nat := if sign then idxA else idxB
      have hic_lt : idx_c < S.steps.length := by
        dsimp only [idx_c, idxA, idxB]
        by_cases hsg : sign = true
        · simp only [hsg, ↓reduceIte]; exact hB.1
        · simp only [hsg, Bool.false_eq_true, ↓reduceIte]; exact hA.1
      have his_lt : idx_s < S.steps.length := by
        dsimp only [idx_s, idxA, idxB]
        by_cases hsg : sign = true
        · simp only [hsg, ↓reduceIte]; exact hA.1
        · simp only [hsg, Bool.false_eq_true, ↓reduceIte]; exact hB.1
      have hic_eq : S.line idx_c = ghpQuad (ghpLin rest) c := by
        by_cases hsg : sign = true
        · simp only [idx_c, hsg, ↓reduceIte]
          rw [hB.2]
          simp only [hsg, ↓reduceIte, c]
          congr 1; push_cast; ring
        · simp only [idx_c, hsg, Bool.false_eq_true, ↓reduceIte]
          rw [hA.2]
          simp only [hsg, Bool.false_eq_true, ↓reduceIte, c]
      have his_eq : S.line idx_s = ghpQuad (ghpLin rest) (if sign then c - 1 else c + 1) := by
        by_cases hsg : sign = true
        · simp only [idx_s, hsg, ↓reduceIte]
          rw [hA.2]
          simp only [hsg, ↓reduceIte, c]
          congr 1; ring
        · simp only [idx_s, hsg, Bool.false_eq_true, ↓reduceIte]
          rw [hB.2]
          simp only [hsg, Bool.false_eq_true, ↓reduceIte, c]
          congr 1; push_cast; ring
      have hdeg_c : polyDeg (S.line idx_c) + 1 ≤ d := by
        rw [hic_eq]; have := ghpQuad_deg_le rest c; omega
      have hdeg_s : polyDeg (S.line idx_s) + 1 ≤ d := by
        rw [his_eq]; have := ghpQuad_deg_le rest (if sign then c - 1 else c + 1); omega
      let e1 := S.extMulOneSub hic_lt v hdeg_c
      let e2 := e1.state.extMulVar (lt_of_lt_of_le his_lt e1.len_le) v (by
        rw [e1.preserves idx_s his_lt]; exact hdeg_s)
      let e3 := e2.state.extAdd (lt_of_lt_of_le e1.idx_lt e2.len_le) e2.idx_lt
      let e4 := e3.state.extAdd e3.idx_lt
        (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hsq_lt e1.len_le) e2.len_le) e3.len_le)
      have he4_eq : e4.state.line e4.idx = ghpQuad (ghpLin ((v, sign) :: rest)) c := by
        rw [e4.line_eq, e3.preserves sqIdx (lt_of_lt_of_le (lt_of_lt_of_le hsq_lt e1.len_le) e2.len_le),
          e2.preserves sqIdx (lt_of_lt_of_le hsq_lt e1.len_le), e1.preserves sqIdx hsq_lt, hsq_eq,
          e3.line_eq, e2.preserves e1.idx e1.idx_lt, e1.line_eq, e2.line_eq,
          e1.preserves idx_s his_lt, hic_eq, his_eq]
        dsimp only [ghpLin]
        rw [List.map_cons, List.sum_cons]
        by_cases hsg : sign = true
        · simp only [hsg, ↓reduceIte]
          rw [add_comm (MvPolynomial.X v) _]
          exact (ghpQuad_step_pos (ghpLin rest) v c).symm
        · simp only [hsg, Bool.false_eq_true, ↓reduceIte]
          have hsub : -(MvPolynomial.X v : MvPolynomial (Fin N) ℚ) +
              (List.map (fun t => if t.2 = true then (MvPolynomial.X t.1 : MvPolynomial (Fin N) ℚ)
                else -MvPolynomial.X t.1) rest).sum =
              (List.map (fun t => if t.2 = true then (MvPolynomial.X t.1 : MvPolynomial (Fin N) ℚ)
                else -MvPolynomial.X t.1) rest).sum - MvPolynomial.X v := by ring
          rw [hsub]
          exact (ghpQuad_step_neg (ghpLin rest) v c).symm
      have he4_sz : e4.state.totalSize ≤ S.totalSize + 4 * (12 * (2 * (rest.length + 1) + 2) ^ 2 + 1) := by
        let T := rest.length + 1
        have hQc : polyTermSize (ghpQuad (ghpLin rest) c) ≤ (2 * T + 2) ^ 2 := by
          have := ghpQuad_termSize_le rest c
          have hm : 2 * rest.length + 1 ≤ 2 * T + 2 := by dsimp only [T]; omega
          exact le_trans this (Nat.pow_le_pow_left hm 2)
        have hQs : polyTermSize (ghpQuad (ghpLin rest) (if sign then c - 1 else c + 1)) ≤
            (2 * T + 2) ^ 2 := by
          have := ghpQuad_termSize_le rest (if sign then c - 1 else c + 1)
          have hm : 2 * rest.length + 1 ≤ 2 * T + 2 := by dsimp only [T]; omega
          exact le_trans this (Nat.pow_le_pow_left hm 2)
        have h1_sz : polyTermSize (S.line idx_c * (1 - MvPolynomial.X v)) ≤ 3 * (2 * T + 2) ^ 2 := by
          rw [hic_eq]
          have hm1 := polyTermSize_mul_le (ghpQuad (ghpLin rest) c) (1 - MvPolynomial.X v)
          have hm2 : polyTermSize (1 - MvPolynomial.X v : MvPolynomial (Fin N) ℚ) ≤ 3 := by
            have := polyTermSize_sub_le (1 : MvPolynomial (Fin N) ℚ) (MvPolynomial.X v)
            have := polyTermSize_X_le v; rw [polyTermSize_one] at *; omega
          nlinarith
        have h2_sz : polyTermSize (e1.state.line idx_s * MvPolynomial.X v) ≤ 2 * (2 * T + 2) ^ 2 := by
          rw [e1.preserves idx_s his_lt, his_eq]
          have hm1 := polyTermSize_mul_le (ghpQuad (ghpLin rest) (if sign then c - 1 else c + 1))
            (MvPolynomial.X v)
          have hm2 := polyTermSize_X_le v
          nlinarith
        have h3_sz : polyTermSize (e2.state.line e1.idx + e2.state.line e2.idx) ≤
            5 * (2 * T + 2) ^ 2 := by
          rw [e2.preserves e1.idx e1.idx_lt, e1.line_eq, e2.line_eq]
          have := polyTermSize_add_le (S.line idx_c * (1 - MvPolynomial.X v))
            (e1.state.line idx_s * MvPolynomial.X v)
          omega
        have h4_sz : polyTermSize (e3.state.line e3.idx + e3.state.line sqIdx) ≤
            12 * (2 * T + 2) ^ 2 := by
          have hgoal_eq : e3.state.line e3.idx + e3.state.line sqIdx =
              ghpQuad (ghpLin ((v, sign) :: rest)) c := by
            simpa only [e4.line_eq] using he4_eq
          rw [hgoal_eq]
          have := ghpQuad_termSize_le ((v, sign) :: rest) c
          have hm : (2 * ((v, sign) :: rest).length + 1) ^ 2 ≤ (2 * T + 2) ^ 2 :=
            Nat.pow_le_pow_left (by simp [T]) 2
          nlinarith
        have hs1 : e1.state.totalSize ≤ S.totalSize +
            (polyTermSize (S.line idx_c * (1 - MvPolynomial.X v)) + 1) := e1.size_le
        have hs2 : e2.state.totalSize ≤ e1.state.totalSize +
            (polyTermSize (e1.state.line idx_s * MvPolynomial.X v) + 1) := e2.size_le
        have hs3 : e3.state.totalSize ≤ e2.state.totalSize +
            (polyTermSize (e2.state.line e1.idx + e2.state.line e2.idx) + 1) := e3.size_le
        have hs4 : e4.state.totalSize ≤ e3.state.totalSize +
            (polyTermSize (e3.state.line e3.idx + e3.state.line sqIdx) + 1) := e4.size_le
        exact ghp02_layer_step_size T S.totalSize e1.state.totalSize e2.state.totalSize
          e3.state.totalSize e4.state.totalSize _ _ _ _ hs1 hs2 hs3 hs4 h1_sz h2_sz h3_sz h4_sz
      have hlen4_ge : S.steps.length ≤ e4.state.steps.length :=
        le_trans e1.len_le (le_trans e2.len_le (le_trans e3.len_le e4.len_le))
      have hpres4 : ∀ i < S.steps.length, e4.state.line i = S.line i := fun i hi => by
        have a := e1.preserves i hi
        have b := e2.preserves i (lt_of_lt_of_le hi e1.len_le)
        have cc := e3.preserves i (lt_of_lt_of_le hi (le_trans e1.len_le e2.len_le))
        have dd := e4.preserves i (lt_of_lt_of_le hi (le_trans e1.len_le (le_trans e2.len_le e3.len_le)))
        exact dd.trans (cc.trans (b.trans a))
      have hsq_lt4 : sqIdx < e4.state.steps.length := lt_of_lt_of_le hsq_lt hlen4_ge
      have hsq_eq4 : e4.state.line sqIdx = MvPolynomial.X v ^ 2 - MvPolynomial.X v :=
        (hpres4 sqIdx hsq_lt).trans hsq_eq
      have hidxs4 : ∀ j < (off + 1) + m + 1, idxs1.getD j 0 < e4.state.steps.length ∧
          e4.state.line (idxs1.getD j 0) =
            ghpQuad (ghpLin rest) ((if sign then lo - 1 else lo) + (j : Int)) := fun j hj => by
        have h0 := hidxs j (by omega)
        exact ⟨lt_of_lt_of_le h0.1 hlen4_ge, (hpres4 _ h0.1).trans h0.2⟩
      let r5 := ih e4.state hsq_lt4 hsq_eq4 (off + 1) hidxs4
      obtain ⟨hle5, hst5, hsz5, hpres5, hlen5_eq, hget5⟩ := r5.property
      refine ⟨(r5.1.1, e4.idx :: r5.1.2), le_trans hlen4_ge hle5, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have a1 := e1.steps_le; have a2 := e2.steps_le; have a3 := e3.steps_le; have a4 := e4.steps_le
        omega
      · dsimp only
        have hm : 4 * (m + 1) * (12 * (2 * (rest.length + 1) + 2) ^ 2 + 1) =
            4 * (12 * (2 * (rest.length + 1) + 2) ^ 2 + 1) +
            4 * m * (12 * (2 * (rest.length + 1) + 2) ^ 2 + 1) := by ring
        omega
      · intro i hi; exact (hpres5 i (lt_of_lt_of_le hi hlen4_ge)).trans (hpres4 i hi)
      · simp [hlen5_eq]
      · intro k hk
        cases k with
        | zero =>
            refine ⟨lt_of_lt_of_le e4.idx_lt hle5, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              Nat.add_zero]
            exact (hpres5 e4.idx e4.idx_lt).trans he4_eq
        | succ j =>
            have hj : j < m := by omega
            have h2 := hget5 j hj
            refine ⟨h2.1, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h2 ⊢
            rw [h2.2]
            congr 1
            push_cast
            ring

private theorem ghp02_steps_arith (r len : Nat) :
    (4 * r + 2) * (len + 1 + r + 1) + 1 + 4 * len ≤
      (4 * (r + 1) + 2) * (len + (r + 1) + 1) := by
  have h1 : 1 + 4 * len ≤ 4 * (len + (r + 1) + 1) := by omega
  have h2 : (4 * r + 2) * (len + 1 + r + 1) = (4 * r + 2) * (len + (r + 1) + 1) := by ring
  have h3 : (4 * r + 2) * (len + (r + 1) + 1) + 4 * (len + (r + 1) + 1) =
      (4 * (r + 1) + 2) * (len + (r + 1) + 1) := by ring
  omega

private theorem ghp02_size_arith (r len S0 S1 S1' S2 : Nat)
    (h1 : S1 ≤ S0 + (4 * r + 2) * (len + 1 + r + 1) * (12 * (2 * r + 2) ^ 2 + 1))
    (h2 : S1' ≤ S1 + (12 * (2 * (r + 1) + 2) ^ 2 + 1))
    (h3 : S2 ≤ S1' + 4 * len * (12 * (2 * (r + 1) + 2) ^ 2 + 1)) :
    S2 ≤ S0 + (4 * (r + 1) + 2) * (len + (r + 1) + 1) *
      (12 * (2 * (r + 1) + 2) ^ 2 + 1) := by
  let B := 12 * (2 * (r + 1) + 2) ^ 2 + 1
  have hB1 : 12 * (2 * r + 2) ^ 2 + 1 ≤ B := by
    dsimp only [B]
    have h2r : 2 * r + 2 ≤ 2 * (r + 1) + 2 := by omega
    have hsq := Nat.pow_le_pow_left h2r 2
    omega
  have h1' : S1 ≤ S0 + (4 * r + 2) * (len + (r + 1) + 1) * B := by
    have : len + 1 + r + 1 = len + (r + 1) + 1 := by omega
    rw [this] at h1
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB1) _)
  have h3' : S2 ≤ S1 + (4 * len + 1) * B := by
    change S1' ≤ S1 + B at h2
    change S2 ≤ S1' + 4 * len * B at h3
    have hd : B + 4 * len * B = (4 * len + 1) * B := by ring
    omega
  have hstep : (4 * len + 1) * B ≤ 4 * (len + (r + 1) + 1) * B :=
    Nat.mul_le_mul_right B (by omega)
  have hcomb : (4 * r + 2) * (len + (r + 1) + 1) * B + 4 * (len + (r + 1) + 1) * B =
      (4 * (r + 1) + 2) * (len + (r + 1) + 1) * B := by ring
  change S2 ≤ S0 + (4 * (r + 1) + 2) * (len + (r + 1) + 1) * B
  omega

/-- **Inlined DAG `GHP02 Lemma 5.1` (`LS₃`):**
Simultaneously derives `D_c(∑ ts) ≥ 0` for every integer `c ∈ [lo, lo + len)` in a single shared DAG
using `≤ (4 * T + 2) * (len + T + 1)` steps (`T = ts.length`), degree `≤ if ts.isEmpty then 0 else 3`,
and polynomial size independent of ambient variable count `N`. -/
noncomputable def ghp02IntervalDeriv {N d : Nat}
    {axioms : List (MvPolynomial (Fin N) ℚ)} (S : SemiAlgState axioms d)
    (ts : List (Fin N × Bool)) (hdeg : (if ts.isEmpty then 0 else 3) ≤ d)
    (lo : Int) (len : Nat) :
    { out : SemiAlgState axioms d × List Nat //
      S.steps.length ≤ out.1.steps.length ∧
      out.1.steps.length ≤ S.steps.length + (4 * ts.length + 2) * (len + ts.length + 1) ∧
      out.1.totalSize ≤ S.totalSize +
        (4 * ts.length + 2) * (len + ts.length + 1) * (12 * (2 * ts.length + 2) ^ 2 + 1) ∧
      (∀ i < S.steps.length, out.1.line i = S.line i) ∧
      out.2.length = len ∧
      (∀ k < len, out.2.getD k 0 < out.1.steps.length ∧
        out.1.line (out.2.getD k 0) = ghpQuad (ghpLin ts) (lo + (k : Int))) } := by
  induction ts generalizing S lo len with
  | nil =>
      let r1 := ghp02BaseBuild S lo len
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := r1.property
      refine ⟨r1.1, h1, ?_, ?_, h4, h5, h6⟩
      · simp only [List.length_nil]
        have hm : 2 * len ≤ (4 * 0 + 2) * (len + 0 + 1) := by omega
        exact le_trans h2 (Nat.add_le_add_left hm _)
      · simp only [List.length_nil]
        have hm : 4 * len ≤ (4 * 0 + 2) * (len + 0 + 1) * (12 * (2 * 0 + 2) ^ 2 + 1) := by nlinarith
        exact le_trans h3 (Nat.add_le_add_left hm _)
  | cons p rest ih =>
      have hd3 : 3 ≤ d := by simpa using hdeg
      have hd_rest : (if rest.isEmpty then 0 else 3) ≤ d := by
        cases rest <;> simp [hd3]
      let lo' : Int := if p.2 then lo - 1 else lo
      let r1 := ih S hd_rest lo' (len + 1)
      obtain ⟨hlen1, hst1, hsz1, hpres1, hlen1_eq, hget1⟩ := r1.property
      let S1 := r1.1.1
      let idxs1 := r1.1.2
      let eSq := S1.extPush (.varSqSub p.1) rfl
        (le_trans (polyDeg_varSqSub_le p.1) (by omega))
      have hidxs1 : ∀ j < 0 + len + 1, idxs1.getD j 0 < eSq.state.steps.length ∧
          eSq.state.line (idxs1.getD j 0) =
            ghpQuad (ghpLin rest) ((if p.2 then lo - 1 else lo) + (j : Int)) := fun j hj => by
        have h0 := hget1 j (by omega)
        exact ⟨lt_of_lt_of_le h0.1 eSq.len_le, (eSq.preserves _ h0.1).trans h0.2⟩
      let r2 := ghp02LayerBuild eSq.state hd3 p.1 p.2 rest eSq.idx eSq.idx_lt
        eSq.line_eq idxs1 lo 0 len hidxs1
      obtain ⟨hlen2, hst2, hsz2, hpres2, hlen2_eq, hget2⟩ := r2.property
      refine ⟨r2.1, le_trans (le_trans hlen1 eSq.len_le) hlen2, ?_, ?_, ?_, hlen2_eq, ?_⟩
      · have hst1' : S1.steps.length ≤
            S.steps.length + (4 * rest.length + 2) * (len + 1 + rest.length + 1) := hst1
        have hs_sq := eSq.steps_le
        have hst2' : r2.1.1.steps.length ≤ eSq.state.steps.length + 4 * len := by
          simpa only [hlen2_eq] using hst2
        rw [List.length_cons]
        have ha := ghp02_steps_arith rest.length len
        omega
      · have h5 : polyTermSize (eSq.state.line eSq.idx) ≤ 6 := by
          rw [eSq.line_eq]
          dsimp only [SemiAlgStep.eval]
          have hsub := polyTermSize_sub_le (MvPolynomial.X p.1 ^ 2 : MvPolynomial (Fin N) ℚ)
            (MvPolynomial.X p.1)
          have hsq : polyTermSize (MvPolynomial.X p.1 ^ 2 : MvPolynomial (Fin N) ℚ) ≤ 4 := by
            rw [sq]
            have hm := polyTermSize_mul_le (MvPolynomial.X p.1 : MvPolynomial (Fin N) ℚ)
              (MvPolynomial.X p.1)
            have hx := polyTermSize_X_le p.1
            nlinarith
          have hx := polyTermSize_X_le p.1
          omega
        have hsq_pos : 1 ≤ (2 * (rest.length + 1) + 2) ^ 2 :=
          Nat.pow_pos (by omega : 0 < 2 * (rest.length + 1) + 2)
        have hs_sq : eSq.state.totalSize ≤
            S1.totalSize + (12 * (2 * (rest.length + 1) + 2) ^ 2 + 1) := by
          have hs := eSq.size_le
          have h5' : polyTermSize (SemiAlgStep.eval axioms (semiAlgLines axioms S1.steps)
              (.varSqSub p.1)) ≤ 6 := by
            simpa only [eSq.line_eq] using h5
          have h5_le : polyTermSize (SemiAlgStep.eval axioms (semiAlgLines axioms S1.steps)
              (.varSqSub p.1)) + 1 ≤ 12 * (2 * (rest.length + 1) + 2) ^ 2 + 1 := by omega
          exact le_trans hs (Nat.add_le_add_left h5_le _)
        rw [List.length_cons]
        exact ghp02_size_arith rest.length len S.totalSize S1.totalSize eSq.state.totalSize
          r2.1.1.totalSize hsz1 hs_sq hsz2
      · intro i hi; exact (hpres2 i (lt_of_lt_of_le hi (le_trans hlen1 eSq.len_le))).trans
          ((eSq.preserves i (lt_of_lt_of_le hi hlen1)).trans (hpres1 i hi))
      · intro k hk
        simpa only [Nat.zero_add] using hget2 k hk

/-- Expand an integer linear form `terms : List (Fin N × Int)` into unary signed variable occurrences. -/
def unaryTermsOfIntVec {N : Nat} (terms : List (Fin N × Int)) : List (Fin N × Bool) :=
  terms.flatMap fun t =>
    if 0 ≤ t.2 then List.replicate t.2.natAbs (t.1, true)
    else List.replicate t.2.natAbs (t.1, false)

/-- Length of `unaryTermsOfIntVec terms` is the ℓ₁ norm `∑ |t.2|`. -/
theorem unaryTermsOfIntVec_length {N : Nat} (terms : List (Fin N × Int)) :
    (unaryTermsOfIntVec terms).length = (terms.map fun t => t.2.natAbs).sum := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
      dsimp only [unaryTermsOfIntVec] at ih ⊢
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      split_ifs <;> simp

/-- Polynomial equality `ghpLin (unaryTermsOfIntVec terms) = ∑ (v, a) ∈ terms, a • X v`. -/
theorem ghpLin_unaryTermsOfIntVec {N : Nat} (terms : List (Fin N × Int)) :
    ghpLin (unaryTermsOfIntVec terms) =
      (terms.map fun t => (t.2 : ℚ) • MvPolynomial.X t.1).sum := by
  induction terms with
  | nil => simp [ghpLin, unaryTermsOfIntVec]
  | cons t rest ih =>
      dsimp only [ghpLin, unaryTermsOfIntVec] at ih ⊢
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      congr 1
      have hrep : ∀ (k : Nat) (b : Bool),
          ((List.replicate k (t.1, b)).map fun u =>
            if u.2 then (MvPolynomial.X u.1 : MvPolynomial (Fin N) ℚ) else -MvPolynomial.X u.1).sum =
            (if b then (k : ℚ) else -(k : ℚ)) • MvPolynomial.X t.1 := by
        intro k b
        induction k with
        | zero => cases b <;> simp
        | succ m ihm =>
            rw [List.replicate_succ, List.map_cons, List.sum_cons, ihm]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              push_cast
              have hneg : -(MvPolynomial.X t.1 : MvPolynomial (Fin N) ℚ) = (-1 : ℚ) • MvPolynomial.X t.1 := by
                simp
              rw [hneg, neg_smul, ← neg_smul, ← add_smul]
              congr 1
              ring
            · simp only [↓reduceIte]
              push_cast
              conv_lhs => lhs; rw [← one_smul ℚ (MvPolynomial.X t.1 : MvPolynomial (Fin N) ℚ)]
              rw [← add_smul]
              congr 1
              ring
      split_ifs with ht
      · rw [hrep t.2.natAbs true]
        simp only [↓reduceIte]
        have heq : ((t.2.natAbs : Int) : ℚ) = (t.2 : ℚ) := by
          congr 1; exact Int.natAbs_of_nonneg ht
        exact congrArg (· • MvPolynomial.X t.1) heq
      · rw [hrep t.2.natAbs false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : -((t.2.natAbs : Int) : ℚ) = (t.2 : ℚ) := by
          have := Int.ofNat_natAbs_of_nonpos (by omega : t.2 ≤ 0)
          exact_mod_cast (by omega : -((t.2.natAbs : Int)) = t.2)
        exact congrArg (· • MvPolynomial.X t.1) heq

/-! ## Section 3: Equality Substitution (`Atserias15 Lemma 2`) -/

/-- Substitute `Y` for variable `0` in `R : MvPolynomial (Fin (N + 1)) ℚ`, leaving variables `i.succ ↦ X i`. -/
noncomputable def substY {N : Nat} (R : MvPolynomial (Fin (N + 1)) ℚ)
    (Y : MvPolynomial (Fin N) ℚ) : MvPolynomial (Fin N) ℚ :=
  MvPolynomial.bind₁ (Fin.cases Y MvPolynomial.X) R

/-- Maximum degree of variable `0` (`y`) in `R : MvPolynomial (Fin (N + 1)) ℚ`. -/
noncomputable def maxYDeg {N : Nat} (R : MvPolynomial (Fin (N + 1)) ℚ) : Nat :=
  R.support.sup fun μ => μ 0

private noncomputable def xPartOfMono {N : Nat} (μ : Fin (N + 1) →₀ Nat) :
    MvPolynomial (Fin N) ℚ :=
  ∏ i : Fin N, MvPolynomial.X i ^ μ i.succ

private noncomputable def telescopicQuot {N : Nat} (P Q : MvPolynomial (Fin N) ℚ) (k : Nat) :
    MvPolynomial (Fin N) ℚ :=
  ((List.range k).map fun j => P ^ j * Q ^ (k - 1 - j)).sum

private theorem telescopicQuot_spec {N : Nat} (P Q : MvPolynomial (Fin N) ℚ) (k : Nat) :
    P ^ k - Q ^ k = telescopicQuot P Q k * (P - Q) := by
  induction k with
  | zero => simp [telescopicQuot]
  | succ m ih =>
      have h1 : P ^ (m + 1) - Q ^ (m + 1) = P ^ m * (P - Q) + Q * (P ^ m - Q ^ m) := by ring
      rw [h1, ih]
      dsimp only [telescopicQuot]
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hcong : ((List.range m).map fun j => P ^ j * Q ^ (m + 1 - 1 - j)).sum =
          Q * ((List.range m).map fun j => P ^ j * Q ^ (m - 1 - j)).sum := by
        have hmap : ((List.range m).map fun j => P ^ j * Q ^ (m + 1 - 1 - j)) =
            ((List.range m).map fun j => Q * (P ^ j * Q ^ (m - 1 - j))) := by
          refine List.map_congr_left fun j hj => ?_
          have hjm : j < m := List.mem_range.mp hj
          have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hmap]
        clear hmap h1 ih
        induction (List.range m) with
        | nil => simp
        | cons u us ihu => simp [List.map_cons, List.sum_cons, ihu, mul_add]
      have hz : m + 1 - 1 - m = 0 := by omega
      rw [hcong, hz, pow_zero, mul_one]
      ring

private theorem xPartOfMono_deg_and_size {N : Nat} (μ : Fin (N + 1) →₀ Nat) :
    polyDeg (xPartOfMono μ) ≤ monoDeg μ - μ 0 ∧
    polyTermSize (xPartOfMono μ) ≤ monoDeg μ + 1 := by
  dsimp only [xPartOfMono]
  have hmono : (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ μ i.succ) =
      MvPolynomial.monomial (∑ i : Fin N, Finsupp.single i (μ i.succ)) 1 := by
    have hprod : ∀ s : Finset (Fin N),
        (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ μ i.succ) =
          MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (μ i.succ)) 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
    exact hprod Finset.univ
  have hsum_deg : monoDeg (∑ i : Fin N, Finsupp.single i (μ i.succ)) = ∑ i : Fin N, μ i.succ := by
    have hgen : ∀ s : Finset (Fin N),
        monoDeg (∑ i ∈ s, Finsupp.single i (μ i.succ)) = ∑ i ∈ s, μ i.succ := by
      intro s
      induction s using Finset.induction with
      | empty => simp [monoDeg]
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, monoDeg_add, ih]
          congr 1
          dsimp only [monoDeg]
          rw [Finsupp.sum_single_index (by rfl)]
    exact hgen Finset.univ
  have htot_deg : μ 0 + ∑ i : Fin N, μ i.succ = monoDeg μ := by
    dsimp only [monoDeg, Finsupp.sum]
    have heq : (∑ v ∈ μ.support, μ v) = ∑ v : Fin (N + 1), μ v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hvn =>
        Finsupp.notMem_support_iff.mp hvn
    rw [heq, Fin.sum_univ_succ]
  rw [hmono]
  constructor
  · rw [← one_smul ℚ (MvPolynomial.monomial _ 1)]
    have hd : polyDeg ((1 : ℚ) • MvPolynomial.monomial (∑ i : Fin N, Finsupp.single i (μ i.succ)) (1 : ℚ)) ≤
        monoDeg (∑ i : Fin N, Finsupp.single i (μ i.succ)) := by
      refine le_trans (polyDeg_smul_le _ _) ?_
      dsimp only [polyDeg, MvPolynomial.totalDegree]
      exact Finset.sup_le fun _ hm => by
        obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
        exact le_refl _
    omega
  · rw [← one_smul ℚ (MvPolynomial.monomial _ 1)]
    exact le_trans (polyTermSize_smul_monomial_le 1 _) (by omega)

private noncomputable def substYDiffQuot {N : Nat} (R : MvPolynomial (Fin (N + 1)) ℚ)
    (P Q : MvPolynomial (Fin N) ℚ) : MvPolynomial (Fin N) ℚ :=
  ∑ μ ∈ R.support, MvPolynomial.C (R.coeff μ) * xPartOfMono μ * telescopicQuot P Q (μ 0)

private theorem substY_sub_eq {N : Nat} (R : MvPolynomial (Fin (N + 1)) ℚ)
    (P Q : MvPolynomial (Fin N) ℚ) :
    substY R P - substY R Q = substYDiffQuot R P Q * (P - Q) := by
  have hsubst : ∀ (Y : MvPolynomial (Fin N) ℚ),
      substY R Y = ∑ μ ∈ R.support, MvPolynomial.C (R.coeff μ) * xPartOfMono μ * Y ^ μ 0 := by
    intro Y
    dsimp only [substY]
    conv_lhs => rw [MvPolynomial.as_sum (p := R)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.bind₁_monomial]
    have hprod : (∏ i ∈ μ.support, (Fin.cases Y MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ μ i) =
        ∏ i : Fin (N + 1), Fin.cases Y MvPolynomial.X i ^ μ i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hprod, Fin.prod_univ_succ, Fin.cases_zero]
    simp only [Fin.cases_succ, xPartOfMono]
    ring
  rw [hsubst P, hsubst Q, ← Finset.sum_sub_distrib, substYDiffQuot, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  calc
    MvPolynomial.C (R.coeff μ) * xPartOfMono μ * P ^ μ 0 -
        MvPolynomial.C (R.coeff μ) * xPartOfMono μ * Q ^ μ 0
        = MvPolynomial.C (R.coeff μ) * xPartOfMono μ * (P ^ μ 0 - Q ^ μ 0) := by ring
    _ = MvPolynomial.C (R.coeff μ) * xPartOfMono μ * (telescopicQuot P Q (μ 0) * (P - Q)) := by
        rw [telescopicQuot_spec]
    _ = MvPolynomial.C (R.coeff μ) * xPartOfMono μ * telescopicQuot P Q (μ 0) * (P - Q) := by ring

private theorem polyDeg_pow_le {N : Nat} (P : MvPolynomial (Fin N) ℚ) (k : Nat) :
    polyDeg (P ^ k) ≤ k * polyDeg P := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.succ_mul]
      exact le_trans (polyDeg_mul_le _ _) (by omega)

private theorem polyTermSize_pow_le {N : Nat} (P : MvPolynomial (Fin N) ℚ) (k : Nat) :
    polyTermSize (P ^ k) ≤ (polyTermSize P + 1) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (polyTermSize_mul_le _ _) (Nat.mul_le_mul ih (by omega))

private theorem polyDeg_finset_sum_le {ι : Type} {N : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℚ) (D : Nat) (h : ∀ i ∈ s, polyDeg (f i) ≤ D) :
    polyDeg (∑ i ∈ s, f i) ≤ D := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (polyDeg_add_le _ _)
        (max_le (h a (Finset.mem_insert_self a t))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem substYDiffQuot_zero_of_maxYDeg_zero {N : Nat}
    (R : MvPolynomial (Fin (N + 1)) ℚ) (P Q : MvPolynomial (Fin N) ℚ)
    (hdy : maxYDeg R = 0) : substYDiffQuot R P Q = 0 := by
  dsimp only [substYDiffQuot]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμ0 : μ 0 = 0 := by
    have := Finset.le_sup (f := fun ν : Fin (N + 1) →₀ Nat => ν 0) hμ
    change μ 0 ≤ maxYDeg R at this
    omega
  simp [hμ0, telescopicQuot]

private theorem substYDiffQuot_deg_le_of_pos {N : Nat} (R : MvPolynomial (Fin (N + 1)) ℚ)
    (P Q : MvPolynomial (Fin N) ℚ) (hpos : 1 ≤ maxYDeg R) :
    polyDeg (P - Q) + polyDeg (substYDiffQuot R P Q) ≤
      polyDeg R + maxYDeg R * max (polyDeg P) (polyDeg Q) := by
  have hPQ : polyDeg (P - Q) ≤ max (polyDeg P) (polyDeg Q) := polyDeg_sub_le P Q
  have hq : polyDeg (substYDiffQuot R P Q) ≤
      polyDeg R + (maxYDeg R - 1) * max (polyDeg P) (polyDeg Q) := by
    dsimp only [substYDiffQuot]
    refine polyDeg_finset_sum_le _ _ _ fun μ hμ => ?_
    have hμ_dy : μ 0 ≤ maxYDeg R := Finset.le_sup (f := fun ν : Fin (N + 1) →₀ Nat => ν 0) hμ
    have hμ_R : monoDeg μ ≤ polyDeg R := monoDeg_le_polyDeg hμ
    have hx := (xPartOfMono_deg_and_size μ).1
    have htel : polyDeg (telescopicQuot P Q (μ 0)) ≤
        (maxYDeg R - 1) * max (polyDeg P) (polyDeg Q) := by
      dsimp only [telescopicQuot]
      refine polyDeg_list_sum_le _ _ fun q hq_mem => ?_
      obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hq_mem
      have hj : j < μ 0 := List.mem_range.mp hj_mem
      refine le_trans (polyDeg_mul_le _ _) ?_
      have hp1 := polyDeg_pow_le P j
      have hp2 := polyDeg_pow_le Q (μ 0 - 1 - j)
      have hM1 : j * polyDeg P ≤ j * max (polyDeg P) (polyDeg Q) :=
        Nat.mul_le_mul_left j (le_max_left _ _)
      have hM2 : (μ 0 - 1 - j) * polyDeg Q ≤ (μ 0 - 1 - j) * max (polyDeg P) (polyDeg Q) :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      have hsum : j + (μ 0 - 1 - j) ≤ maxYDeg R - 1 := by omega
      calc
        polyDeg (P ^ j) + polyDeg (Q ^ (μ 0 - 1 - j))
            ≤ j * max (polyDeg P) (polyDeg Q) + (μ 0 - 1 - j) * max (polyDeg P) (polyDeg Q) := by omega
        _ = (j + (μ 0 - 1 - j)) * max (polyDeg P) (polyDeg Q) := by ring
        _ ≤ (maxYDeg R - 1) * max (polyDeg P) (polyDeg Q) := Nat.mul_le_mul_right _ hsum
    have h1 := polyDeg_mul_le (MvPolynomial.C (R.coeff μ) * xPartOfMono μ) (telescopicQuot P Q (μ 0))
    have h2 := polyDeg_mul_le (MvPolynomial.C (R.coeff μ)) (xPartOfMono μ)
    rw [polyDeg_C, zero_add] at h2
    omega
  have hmul : (maxYDeg R - 1) * max (polyDeg P) (polyDeg Q) + max (polyDeg P) (polyDeg Q) =
      maxYDeg R * max (polyDeg P) (polyDeg Q) := by
    have h1 : maxYDeg R - 1 + 1 = maxYDeg R := Nat.sub_add_cancel hpos
    calc
      (maxYDeg R - 1) * max (polyDeg P) (polyDeg Q) + max (polyDeg P) (polyDeg Q)
          = (maxYDeg R - 1 + 1) * max (polyDeg P) (polyDeg Q) := by ring
      _ = maxYDeg R * max (polyDeg P) (polyDeg Q) := by rw [h1]
  omega

private theorem substYDiffQuot_termSize_le {N : Nat} (R : MvPolynomial (Fin (N + 1)) ℚ)
    (P Q : MvPolynomial (Fin N) ℚ) :
    polyTermSize (substYDiffQuot R P Q) ≤
      polyTermSize R * maxYDeg R * (polyTermSize P + polyTermSize Q + 2) ^ maxYDeg R := by
  dsimp only [substYDiffQuot]
  let d_y := maxYDeg R
  let Base := polyTermSize P + polyTermSize Q + 2
  have hBase_pos : 1 ≤ Base := by dsimp only [Base]; omega
  refine le_trans (polyTermSize_sum_le _ _) ?_
  have hterm : ∀ μ ∈ R.support,
      polyTermSize (MvPolynomial.C (R.coeff μ) * xPartOfMono μ * telescopicQuot P Q (μ 0)) ≤
        (monoDeg μ + 1) * (d_y * Base ^ d_y) := by
    intro μ hμ
    have hμ_dy : μ 0 ≤ d_y := Finset.le_sup (f := fun ν : Fin (N + 1) →₀ Nat => ν 0) hμ
    have hx := (xPartOfMono_deg_and_size μ).2
    have htel : polyTermSize (telescopicQuot P Q (μ 0)) ≤ d_y * Base ^ d_y := by
      dsimp only [telescopicQuot]
      refine le_trans (polyTermSize_list_sum_le _) ?_
      have hlist : ∀ q ∈ (List.range (μ 0)).map (fun j => P ^ j * Q ^ (μ 0 - 1 - j)),
          polyTermSize q ≤ Base ^ d_y := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
        have hj_lt : j < μ 0 := List.mem_range.mp hj
        have hP := polyTermSize_pow_le P j
        have hQ := polyTermSize_pow_le Q (μ 0 - 1 - j)
        have hpB : polyTermSize P + 1 ≤ Base := by dsimp only [Base]; omega
        have hqB : polyTermSize Q + 1 ≤ Base := by dsimp only [Base]; omega
        have hpow1 := Nat.pow_le_pow_left hpB j
        have hpow2 := Nat.pow_le_pow_left hqB (μ 0 - 1 - j)
        have hmul := le_trans (polyTermSize_mul_le _ _)
          (Nat.mul_le_mul (le_trans hP hpow1) (le_trans hQ hpow2))
        rw [← pow_add] at hmul
        exact le_trans hmul (Nat.pow_le_pow_right hBase_pos (by omega : j + (μ 0 - 1 - j) ≤ d_y))
      have hlen_le : ∀ (ls : List (MvPolynomial (Fin N) ℚ)),
          (∀ q ∈ ls, polyTermSize q ≤ Base ^ d_y) →
          (ls.map polyTermSize).sum ≤ ls.length * Base ^ d_y := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons u us ihu =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hls u List.mem_cons_self
            have := ihu fun w hw => hls w (List.mem_cons_of_mem _ hw)
            omega
      have h1 := hlen_le _ hlist
      rw [List.length_map, List.length_range] at h1
      exact le_trans h1 (Nat.mul_le_mul_right _ hμ_dy)
    have hm1 := le_trans (polyTermSize_mul_le (MvPolynomial.C (R.coeff μ)) (xPartOfMono μ))
      (Nat.mul_le_mul (polyTermSize_C_le _) hx)
    have hm2 := le_trans (polyTermSize_mul_le _ (telescopicQuot P Q (μ 0)))
      (Nat.mul_le_mul (by omega : polyTermSize (MvPolynomial.C (R.coeff μ) * xPartOfMono μ) ≤ monoDeg μ + 1) htel)
    exact hm2
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  rfl

/-- **Equality Substitution (`Atserias15 Lemma 2`):**
From `P - Q = 0` (`idxPos` for `P - Q ≥ 0`, `idxNeg` for `-(P - Q) ≥ 0`), derives
`substY R P - substY R Q = 0` at degree `≤ polyDeg R + maxYDeg R * max (polyDeg P) (polyDeg Q)`
and step/size complexity polynomial of degree `maxYDeg R` in the sizes of `P, Q, R`. -/
noncomputable def atserias15_lemma_2 {N d : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)}
    (S : SemiAlgState axioms d) (P Q : MvPolynomial (Fin N) ℚ)
    (R : MvPolynomial (Fin (N + 1)) ℚ) {idxPos idxNeg : Nat}
    (hPos : idxPos < S.steps.length) (hNeg : idxNeg < S.steps.length)
    (hP : S.line idxPos = P - Q) (hN : S.line idxNeg = -(P - Q))
    (hdeg : polyDeg R + maxYDeg R * max (polyDeg P) (polyDeg Q) ≤ d) :
    let d_y := maxYDeg R
    let Mbound := polyTermSize R * d_y * (polyTermSize P + polyTermSize Q + 2) ^ d_y
    SemiAlgEqExt S (substY R P - substY R Q)
      (4 * Mbound + 2)
      ((4 * Mbound + 2) * (2 * Mbound * (polyTermSize P + polyTermSize Q) + 2)) := by
  intro d_y Mbound
  by_cases hdy : maxYDeg R = 0
  · have hzero : substY R P - substY R Q = 0 := by
      rw [substY_sub_eq, substYDiffQuot_zero_of_maxYDeg_zero R P Q hdy, zero_mul]
    have ez := S.extZero
    exact
      { state := ez.state
        idxPos := ez.idx
        idxNeg := ez.idx
        pos_lt := ez.idx_lt
        neg_lt := ez.idx_lt
        pos_eq := by rw [ez.line_eq, hzero]
        neg_eq := by rw [ez.line_eq, hzero, neg_zero]
        len_le := ez.len_le
        steps_le := by have := ez.steps_le; omega
        size_le := by
          have hm : 4 ≤ (4 * Mbound + 2) * (2 * Mbound * (polyTermSize P + polyTermSize Q) + 2) :=
            show 2 * 2 ≤ (4 * Mbound + 2) * (2 * Mbound * (polyTermSize P + polyTermSize Q) + 2) from
              Nat.mul_le_mul (by omega) (by omega)
          exact le_trans ez.size_le (Nat.add_le_add_left (le_trans (by decide : 3 ≤ 4) hm) _)
        preserves := ez.preserves }
  · have hpos : 1 ≤ maxYDeg R := Nat.pos_of_ne_zero hdy
    have hdeg_mul : polyDeg (P - Q) + polyDeg (substYDiffQuot R P Q) ≤ d :=
      le_trans (substYDiffQuot_deg_le_of_pos R P Q hpos) hdeg
    let e := S.extMulEqByPoly hPos hNeg hP hN (substYDiffQuot R P Q) hdeg_mul
    have hM : polyTermSize (substYDiffQuot R P Q) ≤ Mbound := substYDiffQuot_termSize_le R P Q
    have hPQ : polyTermSize (P - Q) ≤ polyTermSize P + polyTermSize Q := polyTermSize_sub_le P Q
    have hsz : (4 * polyTermSize (substYDiffQuot R P Q) + 2) *
          (2 * polyTermSize (substYDiffQuot R P Q) * polyTermSize (P - Q) + 2) ≤
        (4 * Mbound + 2) * (2 * Mbound * (polyTermSize P + polyTermSize Q) + 2) := by
      refine Nat.mul_le_mul (by omega) ?_
      have h1 : 2 * polyTermSize (substYDiffQuot R P Q) ≤ 2 * Mbound := by omega
      have := Nat.mul_le_mul h1 hPQ
      omega
    exact e.cast (substY_sub_eq R P Q).symm (by omega) hsz

end PNP.DynamicSemiAlgGHP02Core
