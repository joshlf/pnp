/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.MoserSW08MatrixAndTMICore
import PNP.MoserSW08ContextDependentEquiv

/-!
# Moser-Schnabl-Waldmann (FSTTCS 2008) Unified Matrix and CDA Atlas

This module integrates `PNP.MoserSW08MatrixAndTMICore` and `PNP.MoserSW08ContextDependentEquiv`
into a single pure Lean 4 Core atlas covering Sections 2, 3, 4, and 6 of Georg Moser, Andreas
Schnabl, and Johannes Waldmann, *"Complexity Analysis of Term Rewriting Based on Matrix and
Context Dependent Interpretations"*, FSTTCS 2008, LIPIcs Vol. 2, pp. 304-315
(`doi:10.4230/LIPIcs.FSTTCS.2008.1762`), with zero external library dependencies.

## Contents

1. **Conclusion Diagram Class Inclusions and Equivalences (Section 6, p. 314):**
   - Formalizes the full inclusion and orientability-equivalence hierarchy linking
     `Delta`-restricted interpretations, guarded `Delta^2`-interpretations, 2D triangular matrix
     interpretations, general `d`-dimensional TMIs, 2D matrix interpretations, and general matrix
     interpretations together with their induced quadratic, polynomial, and exponential
     derivational complexity bounds.
2. **Master Atlas Witness (`MoserSW08Atlas`, `moserSW08Atlas`):**
   - Packages every primary theorem (Lemmas 2, 5, 10, 14, 21; Theorems 6, 16, 22; Corollary 17
     with quadratic and exponential tightness), every concrete verified certificate (Examples 4,
     7, 8, 11/12/15, 18, 20), and every formal boundary/necessity negative control into one
     type-checked witness structure.
3. **Decidable `rfl` Sanity Checks:**
   - Pure-core kernel-reduced `rfl` checks over concrete matrix entries, products, factorial
     bounds, Example 18 fraction comparison (`10/3 < 7/2`), and tightness term-size witnesses.
-/

namespace PNP.MoserSW08MatrixCDAAtlas

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.MoserSW08MatrixAndTMICore
open PNP.MoserSW08ContextDependentEquiv

/-! ## Section 1: Conclusion Diagram Class Inclusions and Orientability Equivalences -/

/-- Class inclusion: every `Delta`-restricted interpretation is `Delta`-linear and satisfies
the monotonicity guard `d_{(f,i)} >= 1`. -/
theorem class_deltaRestricted_subset_delta2 {F : Type} {ar : F -> Nat}
    {D : Delta2Interp F ar} (hres : D.IsDeltaRestricted) :
    D.IsDeltaLinear /\ D.HasMonoGuard /\ D.toCDA.IsDeltaMonotone :=
  And.intro hres.1 (And.intro hres.hasMonoGuard (lemma10_delta2_monotone D hres.hasMonoGuard))

/-- Class inclusion (Section 6 diagram): every bounded 2D TMI induces quadratic derivational
complexity `O(n^2)` and in particular polynomial derivational complexity. -/
theorem class_tmi2_induces_quadratic {F V : Type} {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (htmi : A.IsTMI)
    (B : BoundedMatrixInterp A) {R : TRS F V} (hcomp : MatrixCompat A R) :
    TerminatingWF ar R /\ exists C : Nat, DerivCompLe ar R (fun n => C * n ^ 2) :=
  theorem6_tmi_poly_derivational_complexity A htmi B hcomp

/-- Class inclusion (Section 6 diagram): every bounded `d`-dimensional TMI (`d >= 1`) induces
polynomial derivational complexity `O(n^d)` and is also bounded exponentially by `2^(K * n)`. -/
theorem class_tmi_induces_poly_and_exp {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (htmi : A.IsTMI)
    (B : BoundedMatrixInterp A) {R : TRS F V} (hcomp : MatrixCompat A R) :
    TerminatingWF ar R /\
    (exists C : Nat, DerivCompLe ar R (fun n => C * n ^ d)) /\
    (exists K : Nat, DerivCompLe ar R (fun n => 2 ^ (K * n))) :=
  And.intro hcomp.terminatingWF
    (And.intro (theorem6_tmi_poly_derivational_complexity A htmi B hcomp).2
      (general_matrix_exp_derivational_complexity A B hcomp).2)

/-- Top-row equivalence of the Section 6 Conclusion diagram (Theorems 16 and 22):
guarded `Delta^2`-interpretations and no-zero-column 2D monotone matrix interpretations are
in exact bijection, preserve orientability on linear `Delta`-assignments, and induce at most
exponential derivational complexity. -/
theorem conclusion_diagram_top_row {F V : Type} [DecidableEq V] {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A)
    (B : BoundedMatrixInterp A) (R : TRS F V) :
    let D := matrixInterp2_toDelta2 A hnz
    let hmono := matrixInterp2_toDelta2_hasMonoGuard A hnz
    D.toMatrixInterp hmono = A /\
    D.toCDA.IsDeltaMonotone /\
    (MatrixCompat A R <-> D.toCDA.LinearCompatible R) /\
    (D.toCDA.Compatible R -> MatrixCompat A R) /\
    (MatrixCompat A R ->
      TerminatingWF ar R /\ exists K : Nat, DerivCompLe ar R (fun n => 2 ^ (K * n))) := by
  let D := matrixInterp2_toDelta2 A hnz
  let hmono := matrixInterp2_toDelta2_hasMonoGuard A hnz
  have hrt : D.toMatrixInterp hmono = A := toMatrixInterp_matrixInterp2_toDelta2 A hnz
  have hiff : MatrixCompat A R <-> D.toCDA.LinearCompatible R :=
    theorem22_matrix2_iff_delta2_linear_compat A hnz R
  refine And.intro hrt (And.intro (lemma10_delta2_monotone D hmono) (And.intro hiff (And.intro ?_ ?_)))
  . intro hcomp; exact hiff.mpr hcomp.toLinear
  . intro hmat; exact general_matrix_exp_derivational_complexity A B hmat

/-- Bottom-row equivalence of the Section 6 Conclusion diagram (Theorems 16 and 22):
`Delta`-restricted interpretations and no-zero-column 2D TMIs are in exact bijection, preserve
orientability on linear `Delta`-assignments, and induce quadratic `O(n^2)` derivational
complexity. -/
theorem conclusion_diagram_bottom_row {F V : Type} [DecidableEq V] {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) (htmi : A.IsTMI)
    (B : BoundedMatrixInterp A) (R : TRS F V) :
    let D := matrixInterp2_toDelta2 A hnz
    let hmono := matrixInterp2_toDelta2_hasMonoGuard A hnz
    D.IsDeltaRestricted /\
    D.toMatrixInterp hmono = A /\
    (MatrixCompat A R <-> D.toCDA.LinearCompatible R) /\
    (D.toCDA.Compatible R -> MatrixCompat A R) /\
    (MatrixCompat A R ->
      TerminatingWF ar R /\ exists C : Nat, DerivCompLe ar R (fun n => C * n ^ 2)) := by
  let D := matrixInterp2_toDelta2 A hnz
  let hmono := matrixInterp2_toDelta2_hasMonoGuard A hnz
  have hpair := theorem22_tmi2_iff_deltaRestricted_linear_compat A hnz htmi R
  have hrt : D.toMatrixInterp hmono = A := toMatrixInterp_matrixInterp2_toDelta2 A hnz
  refine And.intro hpair.1 (And.intro hrt (And.intro hpair.2 (And.intro ?_ ?_)))
  . intro hcomp; exact hpair.2.mpr hcomp.toLinear
  . intro hmat; exact theorem6_tmi_poly_derivational_complexity A htmi B hmat

/-! ## Section 2: Master Atlas Bundle (`MoserSW08Atlas`) -/

/-- Unified machine-checked atlas of Moser, Schnabl, and Waldmann (FSTTCS 2008), bundling
Sections 2-4 theorems, verified Examples 4, 7, 8, 11/12/15, 18, and 20, quadratic and
exponential tightness witnesses, and formal boundary negative controls. -/
structure MoserSW08Atlas : Prop where
  -- Well-foundedness of the strict vector order on `Nat^d` for all `d >= 1`.
  matOrder_wf : forall (d : Nat) (hd : 0 < d), (matOrderPair hd).WellFounded
  -- Lemma 2 compatibility characterization on `Nat^d` (`0 in Nat^d`).
  lemma2_compat : forall {F V : Type} [DecidableEq V] {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd) (l r : Term F V),
    algGt A.toOrderedAlgebra l r <->
      (vecGt hd (linConst A l) (linConst A r) /\ forall x : V, matGe (linMat A l x) (linMat A r x))
  -- Negative control: excluding `0` from the carrier breaks Lemma 2.
  lemma2_pos_carrier_gap : (forall x : Nat, 1 <= x -> 1 * x + 0 < 2 * x + 0) /\ Not (0 < 0)
  -- Lemma 5 upper-triangular matrix power entry bound.
  lemma5_pow : forall {d : Nat} (M : Mat d) (a : Nat),
    IsUpperTriangular M -> (forall r c : Fin d, M r c <= a) -> forall n : Nat,
    (forall i j : Fin d, j.val < i.val -> matPow M n i j = 0) /\
    (forall i j : Fin d, i.val <= j.val ->
      matPow M n i j <= natFact (j.val - i.val) * (a * n) ^ (j.val - i.val))
  -- Theorem 6 polynomial derivational complexity `O(n^d)` for bounded `d`-dim TMIs.
  theorem6_tmi_poly : forall {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd), A.IsTMI -> BoundedMatrixInterp A ->
    forall {R : TRS F V}, MatrixCompat A R ->
      TerminatingWF ar R /\ exists C : Nat, DerivCompLe ar R (fun n => C * n ^ d)
  -- Self-contained exponential derivational complexity bound `2^(K * n)` for general matrices.
  general_matrix_exp : forall {F V : Type} {ar : F -> Nat} {d : Nat} {hd : 0 < d}
    (A : MatrixInterp F ar d hd), BoundedMatrixInterp A ->
    forall {R : TRS F V}, MatrixCompat A R ->
      TerminatingWF ar R /\ exists K : Nat, DerivCompLe ar R (fun n => 2 ^ (K * n))
  -- Example 4: associativity dim-2 TMI and quadratic derivational complexity.
  ex4_quad : ex4TMI.IsTMI /\ MatrixCompat ex4TMI ex4TRS /\
    TerminatingWF ex4Ar ex4TRS /\ exists C : Nat, DerivCompLe ex4Ar ex4TRS (fun n => C * n ^ 2)
  -- Example 7: 3-rule unary dim-3 TMI and cubic derivational complexity.
  ex7_cubic : ex7TMI.IsTMI /\ MatrixCompat ex7TMI ex7TRS /\
    TerminatingWF ex7Ar ex7TRS /\ exists C : Nat, DerivCompLe ex7Ar ex7TRS (fun n => C * n ^ 3)
  -- Example 8: 6-rule Steinbach-Kuehler dim-4 TMI and quartic derivational complexity.
  ex8_quartic : ex8TMI.IsTMI /\ MatrixCompat ex8TMI ex8TRS /\
    TerminatingWF ex8Ar ex8TRS /\ exists C : Nat, DerivCompLe ex8Ar ex8TRS (fun n => C * n ^ 4)
  -- Lemma 10: monotonicity guard `d_{(f,i)} >= 1` implies `Delta`-monotonicity.
  lemma10_mono : forall {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar),
    D.HasMonoGuard -> D.toCDA.IsDeltaMonotone
  -- Definition 9 negative control: omitting numerator positivity yields `0` parameter value.
  def9_num_pos_gap : (0 < 1 \/ 0 < 0) /\
    forall Delta : QPos, Not (QNN.pos (QNN.div (qLin 0 0 Delta) (qLin 1 0 Delta)))
  -- Lemma 10 negative control: omitting `d >= 1` breaks `Delta`-monotonicity.
  lemma10_d_ge_one_gap : Not lem10BadDelta2.toCDA.IsDeltaMonotone
  -- Theorem 16 negative control: omitting `d >= 1` breaks induced 2D matrix monotonicity.
  theorem16_d_ge_one_gap : thm16BadDelta2.toCDA.Compatible thm16BadTRS /\
    Not (1 <= mat2 0 0 1 1 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) /\
    Not (vecGt (by omega)
      (vecAdd (matVec (mat2 0 0 1 1) (vec2 1 0)) (vec2 2 0))
      (vecAdd (matVec (mat2 0 0 1 1) (vec2 0 0)) (vec2 2 0)))
  -- Lemma 14 biconditional evaluation correspondence for guarded `Delta^2`-interpretations.
  lemma14_eval : forall {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard)
    {alpha : DeltaAssign V} {alpha' : V -> Vec 2},
    CorrespondsAssign alpha alpha' -> forall (t : Term F V) (s1 s2 : Nat),
      (forall Delta : QPos, evalCDA D.toCDA alpha t Delta = qLin s1 s2 Delta) <->
        eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' t = vec2 s2 s1
  -- Example 15: `ex11Delta2` is `Delta`-restricted and corresponds literally to `ex4TMI`.
  ex15_assoc : ex11Delta2.IsDeltaRestricted /\
    ex11Delta2.toMatrixInterp ex11Delta2_isDeltaRestricted.hasMonoGuard = ex4TMI
  -- Repaired Theorem 16: guarded `Delta^2` compatibility implies 2D matrix compatibility.
  theorem16_compat : forall {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) {R : TRS F V},
    D.toCDA.Compatible R -> MatrixCompat (D.toMatrixInterp hmono) R
  -- Corollary 17 upper bounds: exponential for `Delta`-linear, quadratic for `Delta`-restricted.
  corollary17_bounds :
    (forall {F V : Type} {ar : F -> Nat} (D : Delta2Interp F ar) (hlin : D.IsDeltaLinear),
      BoundedMatrixInterp (D.toMatrixInterp hlin.hasMonoGuard) ->
      forall {R : TRS F V}, D.toCDA.Compatible R ->
        TerminatingWF ar R /\ exists K : Nat, DerivCompLe ar R (fun n => 2 ^ (K * n))) /\
    (forall {F V : Type} {ar : F -> Nat} (D : Delta2Interp F ar) (hres : D.IsDeltaRestricted),
      BoundedMatrixInterp (D.toMatrixInterp hres.hasMonoGuard) ->
      forall {R : TRS F V}, D.toCDA.Compatible R ->
        TerminatingWF ar R /\ exists C : Nat, DerivCompLe ar R (fun n => C * n ^ 2))
  -- Corollary 17 quadratic tightness witness (`{ a(b(x)) -> b(a(x)) }`, `Theta(n^2)`).
  corollary17_quad_tightness :
    quadDelta2.IsDeltaRestricted /\ quadDelta2.toCDA.Compatible quadTRS /\
    (exists C : Nat, DerivCompLe quadAr quadTRS (fun n => C * n ^ 2)) /\
    DerivCompLower quadAr quadTRS 3 (fun n => ((n - 1) / 2) ^ 2)
  -- Corollary 17 exponential tightness witness (`{ d(s(x)) -> s(s(d(x))) }`, `Theta(2^n)`).
  corollary17_exp_tightness :
    expDelta2.IsDeltaLinear /\ expDelta2.toCDA.Compatible expTRS /\
    (exists K : Nat, DerivCompLe expAr expTRS (fun n => 2 ^ (K * n))) /\
    DerivCompLower expAr expTRS 2 (fun n => 2 ^ (n - 2) - 1)
  -- Example 18: `alpha(Delta, x) = Delta^2` at `Delta = 1` yields `10/3` vs `5/2` (`5/6 < 1`).
  ex18_counterexample :
    let d1 : QPos := Subtype.mk (QNN.ofNat 1) ((QNN.ofNat_pos_iff 1).mpr Nat.zero_lt_one)
    evalCDA ex11Delta2.toCDA ex18Assign ex4Rule.lhs d1 = QNN.mk 10 3 (by omega) /\
    evalCDA ex11Delta2.toCDA ex18Assign ex4Rule.rhs d1 = QNN.mk 5 2 (by omega) /\
    Not (ex11Delta2.toCDA.Compatible ex4TRS)
  -- Definition 19 quantifier-scope counterexample: global `(a, b)` fails per-variable soundness.
  def19_scope_gap :
    let hmono : def19Delta2.HasMonoGuard := fun _ _ => Nat.le_refl 1
    (forall (a b : Nat) (Delta : QPos),
      let alpha : DeltaAssign Nat := fun D _ => qLin a b D
      deltaGt Delta (evalCDA def19Delta2.toCDA alpha def19Rule.lhs Delta)
        (evalCDA def19Delta2.toCDA alpha def19Rule.rhs Delta)) /\
    Not (def19Delta2.toCDA.LinearCompatible def19TRS) /\
    Not (MatrixCompat (def19Delta2.toMatrixInterp hmono) def19TRS)
  -- Example 20: `ex11Delta2` is linearly compatible with `ex4TRS`.
  ex20_assoc_linear : ex11Delta2.toCDA.LinearCompatible ex4TRS
  -- Lemma 21: every ground substitution induces a linear `Delta`-assignment.
  lemma21_ground : forall {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (sigma : Subst F V),
    (forall x : V, (sigma x).Ground) ->
    exists alpha : DeltaAssign V, IsLinearDeltaAssign alpha /\
      forall (alpha_any : DeltaAssign V) (t : Term F V) (Delta : QPos),
        evalCDA D.toCDA alpha_any (t.subst sigma) Delta = evalCDA D.toCDA alpha t Delta
  -- Theorem 22: bidirectional orientability equivalence for no-zero-column 2D matrices.
  theorem22_equiv : forall {F V : Type} [DecidableEq V] {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) (R : TRS F V),
    MatrixCompat A R <-> (matrixInterp2_toDelta2 A hnz).toCDA.LinearCompatible R
  -- Theorem 22 TMI specialization: no-zero-column 2D TMI <-> `Delta`-restricted.
  theorem22_tmi2 : forall {F V : Type} [DecidableEq V] {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A), A.IsTMI -> forall R : TRS F V,
    (matrixInterp2_toDelta2 A hnz).IsDeltaRestricted /\
    (MatrixCompat A R <-> (matrixInterp2_toDelta2 A hnz).toCDA.LinearCompatible R)
  -- Zero-column guard necessity witness for Theorem 22.
  theorem22_zero_col_gap :
    zeroColMatrix.IsTMI /\ MatrixCompat zeroColMatrix zeroColTRS /\
    Not (NoZeroColumn zeroColMatrix) /\
    Not (exists (D : Delta2Interp ZeroColSym zeroColAr) (hmono : D.HasMonoGuard),
      D.toMatrixInterp hmono = zeroColMatrix)
  -- Conclusion clarification: guarded `Delta^2` maps to general 2D matrices, not solely 2D TMIs.
  general_delta2_not_tmi :
    let D : Delta2Interp Lem10Sym lem10Ar :=
      { a := fun _ _ => 1, b := fun _ _ => 0, c := fun _ _ => 1, d := fun _ _ => 1,
        g := fun _ => 0, h := fun _ => 0,
        den_pos := fun _ _ => Or.inl Nat.zero_lt_one,
        num_pos := fun _ _ => Or.inr Nat.zero_lt_one }
    let hmono : D.HasMonoGuard := fun _ _ => Nat.le_refl 1
    Not (D.toMatrixInterp hmono).IsTMI

/-- Complete proof witnessing `MoserSW08Atlas`. -/
theorem moserSW08Atlas : MoserSW08Atlas where
  matOrder_wf := fun _ hd => matOrderPair_wellFounded hd
  lemma2_compat := lemma2_compat_iff
  lemma2_pos_carrier_gap := lemma2_pos_carrier_failure
  lemma5_pow := lemma5_pow_entry_bound
  theorem6_tmi_poly := fun A htmi B _ hcomp =>
    theorem6_tmi_poly_derivational_complexity A htmi B hcomp
  general_matrix_exp := fun A B _ hcomp =>
    general_matrix_exp_derivational_complexity A B hcomp
  ex4_quad := And.intro ex4TMI_isTMI (And.intro ex4_tmi_compat ex4_dc_quadratic)
  ex7_cubic := And.intro ex7TMI_isTMI (And.intro ex7_tmi_compat ex7_dc_cubic)
  ex8_quartic := And.intro ex8TMI_isTMI (And.intro ex8_tmi_compat ex8_dc_quartic)
  lemma10_mono := lemma10_delta2_monotone
  def9_num_pos_gap := def9_missing_num_pos_counterexample
  lemma10_d_ge_one_gap := lemma10_requires_d_ge_one_counterexample
  theorem16_d_ge_one_gap := theorem16_unguarded_counterexample
  lemma14_eval := fun D hmono _ _ hcorr t s1 s2 => lemma14_iff D hmono hcorr t s1 s2
  ex15_assoc := And.intro ex11Delta2_isDeltaRestricted ex15_corresponds
  theorem16_compat := fun D hmono _ hcomp =>
    theorem16_delta2_implies_matrix2_compat D hmono hcomp
  corollary17_bounds := And.intro
    (fun D hlin B _ hcomp => corollary17_deltaLinear_exp D hlin B hcomp)
    (fun D hres B _ hcomp => corollary17_deltaRestricted_quad D hres B hcomp)
  corollary17_quad_tightness := corollary17_quad_tight
  corollary17_exp_tightness := corollary17_exp_tight
  ex18_counterexample := ex18_nonlinear_counterexample
  def19_scope_gap := def19_global_quantifier_counterexample
  ex20_assoc_linear := ex20_linear_compat
  lemma21_ground := lemma21_ground_subst_linear
  theorem22_equiv := theorem22_matrix2_iff_delta2_linear_compat
  theorem22_tmi2 := theorem22_tmi2_iff_deltaRestricted_linear_compat
  theorem22_zero_col_gap := theorem22_zero_col_necessity
  general_delta2_not_tmi := delta2_general_not_tmi_witness

/-! ## Section 3: Decidable `rfl` Sanity Checks -/

/-- Decidable check: 4th power of the Example 4 shear matrix `[[1, 1], [0, 1]]` has top-right
entry `4`, matching the Lemma 5 bound `1! * (1 * 4)^1 = 4`. -/
theorem sanity_ex4_matPow4_topRight :
    matPow (mat2 1 1 0 1) 4 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) = 4 /\
    natFact 1 * (1 * 4) ^ 1 = 4 := And.intro rfl rfl

/-- Decidable check: 3rd power of the Example 7 `a`-matrix `[[1, 0, 1], [0, 1, 1], [0, 0, 1]]`
matches exact matrix multiplication on the top-right entry. -/
theorem sanity_ex7_a_matPow3 :
    matPow (mat3 1 0 1 0 1 1 0 0 1) 3 (Fin.mk 0 (by decide)) (Fin.mk 2 (by decide)) = 3 /\
    matPow (mat3 1 0 1 0 1 1 0 0 1) 3 (Fin.mk 2 (by decide)) (Fin.mk 0 (by decide)) = 0 :=
  And.intro rfl rfl

/-- Decidable check: product of Example 8 matrices `F * Op_0` preserves zeros below the diagonal. -/
theorem sanity_ex8_prod_lower_zero :
    let F := mat4 1 0 1 0 0 0 0 1 0 0 1 0 0 0 0 1
    let O0 := mat4 1 0 0 0 0 1 0 0 0 0 0 1 0 0 0 1
    matMul F O0 (Fin.mk 3 (by decide)) (Fin.mk 0 (by decide)) = 0 /\
    matMul F O0 (Fin.mk 0 (by decide)) (Fin.mk 3 (by decide)) = 1 := And.intro rfl rfl

/-- Decidable check: exact Example 18 cross-multiplication witness `10/3 < 5/2 + 1 = 7/2`
(`10 * 2 = 20 < 21 = 7 * 3`). -/
theorem sanity_ex18_fraction_gap : Nat.blt (10 * 2) (7 * 3) = true := rfl

/-- Decidable check: exact sizes of the Corollary 17 tightness starting terms
`a^3(b^3(c))` (size `7`, `3^2 = 9` steps) and `d^4(s(c))` (size `6`, `2^4 - 1 = 15` steps). -/
theorem sanity_cor17_tightness_sizes :
    (iterUnary (V := Nat) QuadSym.a 3 (iterUnary QuadSym.b 3 (.app QuadSym.c []))).size = 7 /\
    (iterUnary (V := Nat) ExpSym.d 4 (iterUnary ExpSym.s 1 (.app ExpSym.c []))).size = 6 /\
    (2 ^ (6 - 2) - 1 = 15) :=
  And.intro (by simp [iterUnary_size, Term.size])
    (And.intro (by simp [iterUnary_size, Term.size]) rfl)

/-- Decidable check: unguarded Theorem 16 induced matrix `[[0, 0], [1, 1]]` maps `[1, 0]^T`
and `[0, 0]^T` plus `[2, 0]^T` to identical top coordinate `2`. -/
theorem sanity_thm16_unguarded_top_tie :
    vecAdd (matVec (mat2 0 0 1 1) (vec2 1 0)) (vec2 2 0) (Fin.mk 0 (by decide)) = 2 /\
    vecAdd (matVec (mat2 0 0 1 1) (vec2 0 0)) (vec2 2 0) (Fin.mk 0 (by decide)) = 2 :=
  And.intro rfl rfl

end PNP.MoserSW08MatrixCDAAtlas
