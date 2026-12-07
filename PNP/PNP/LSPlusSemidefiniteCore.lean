/-
Copyright (c) 2026 Josh Liebow-Feeser.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LSAndLSPlusDAGProofCore
import PNP.LovaszSchrijverPSDCore
import PNP.LSPlusProtectionAndPHPLowerBound
import PNP.CliqueCardinalityLSPlusSeparation
import PNP.SoSAndSheraliAdamsAtlas

/-!
# Lovász–Schrijver (`LS` / `LS₊`) Semidefinite DAG Proofs & `O(n³)` PHP Refutation

Companion core to `PNP.LSAndLSPlusDAGProofCore` establishing the full semidefinite
Lovász–Schrijver DAG hierarchy (`Pure-LS₀ ≤_p LS ≤_p LS₊`), explicit `L D Lᵀ` matrix PSD
cut injection (`LSPlusDAGStep.ofMatrixCut`), linear `O(wireSize)` round-preserving
compilation `lsPlusDAG_to_lsPlusCNF` into `LovaszSchrijverPSDCore.LSPlusCNFProof`, and an
explicit `1`-round `O(n³)` `LS₊` DAG refutation of `phpCNF n` (`php_lsPlusDAG_poly_size`).

## Verified Bibliography

* Pavel Pudlák (1999), "On the complexity of the propositional calculus", *Sets and Proofs*
  (LMS Lecture Note Series 258, Cambridge Univ. Press, 1999), pp. 197–218.
* Sanjeeb Dash (2002 / 2005), "An exponential lower bound on the length of some classes of
  branch-and-cut proofs", *IPCO 2002* / *Math. Oper. Res.* 30(3):678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
* Sanjeeb Dash (2010), "On the matrix cuts of Lovász and Schrijver and their use in integer
  programming", *Oper. Res. Lett.* 38(2):109–114, 2010.
-/

namespace PNP.LSPlusSemidefiniteCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval qmlBool)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ
  assignToRat cpHoldsQ_assignToRat_iff cnfToPolySystem cnfToPolySystem_intSol_iff
  cnf_unsat_iff_no_intSol)
open PNP.ChvatalGomoryRankBounds (cliquePolytope)
open PNP.SheraliAdamsPHPLowerBound (TreeSAProof)
open PNP.LovaszSchrijverPSDCore
open PNP.LSPlusProtectionAndPHPLowerBound (IsRatSOSPSD LDLTFactorization ldlt_quadForm_eq
  bilinForm quadForm)
open PNP.CliqueCardinalityLSPlusSeparation (listOrderedPairs mem_listOrderedPairs_of_pairwise
  listOrderedPairs_length_le pairwise_lt_finRange php_lsPlus_round1_poly_refutation
  ls_vs_lsPlus_clique_and_php_separation treeSA_strictly_p_dominated_by_lsPlus
  cliqueIneqQ HasLSPSRoundDeriv)
open PNP.PudlakRealMonotoneCore (canonClauseIneq cp_p_simulates_dagRes clauseIsTaut
  clauseHasPos clauseHasNeg)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.LSAndLSPlusDAGProofCore

private theorem qSum_nil {α : Type} (f : α → ℚ) : qSum [] f = 0 := rfl

private theorem qSum_cons {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl

private theorem qSum_eq_ratSum {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f = ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [qSum_cons, ratSum_cons, ih]

private theorem qSum_congr {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [qSum_cons, qSum_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem qSum_add {α : Type} (xs : List α) (f g : α → ℚ) :
    qSum xs (fun x => f x + g x) = qSum xs f + qSum xs g := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons x rest ih => rw [qSum_cons, qSum_cons, qSum_cons, ih]; ring

private theorem qSum_zero_of_all {α : Type} {xs : List α} {f : α → ℚ}
    (hf : ∀ x ∈ xs, f x = 0) : qSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [qSum_cons, hf x List.mem_cons_self, zero_add]
      exact ih fun y hy => hf y (List.mem_cons_of_mem _ hy)

private theorem qSum_ite_eq_of_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) {a : α} (ha : a ∈ xs) (f : α → ℚ) :
    qSum xs (fun x => if x = a then f x else 0) = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      rw [qSum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [qSum_zero_of_all fun y hy => by
          split_ifs with h
          · exact False.elim (hnd.1 (h ▸ hy))
          · rfl, add_zero]; simp
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem)
        simp [hne, ih hnd.2 hmem]

/-! ## Section 4: Full Lovász–Schrijver `LS` & Semidefinite `LS₊` DAG Proofs (`LSDAGProof`, `LSPlusDAGProof`) -/

/-- Multilinear polynomial sum of scaled prior linear inequalities `∑ (c, i) ∈ ts, c * prev[i]`. -/
def linTermsPoly {n : Nat} (prev : List (QLineq n)) (ts : List (ℚ × Nat)) : QMLPoly n :=
  ts.foldr (fun t acc => ((prev.getD t.2 (.zero n)).toQMLPoly.scale t.1).add acc) (QMLPoly.zero n)

/-- Multilinear polynomial sum of scaled literal lifts `∑ (c, v, i) ∈ ts, c * ℓ(v, sign) * prev[i]`. -/
def liftTermsPoly {n : Nat} (prev : List (QLineq n)) (sign : Bool)
    (ts : List (ℚ × Fin n × Nat)) : QMLPoly n :=
  ts.foldr
    (fun t acc =>
      (((QMLPoly.ofLit ⟨t.2.1, sign⟩).mul (prev.getD t.2.2 (.zero n)).toQMLPoly).scale t.1).add acc)
    (QMLPoly.zero n)

/-- Multilinear polynomial sum of rational square cuts `∑ (c, f) ∈ ts, c * f² mod (x² = x)`. -/
def sqTermsPoly {n : Nat} (ts : List (ℚ × AffineForm n)) : QMLPoly n :=
  ts.foldr (fun t acc => ((sqCutMod01 t.2).scale t.1).add acc) (QMLPoly.zero n)

/-- Rational Boolean evaluation of `linTermsPoly prev ts`. -/
theorem linTermsPoly_evalQ {n : Nat} (prev : List (QLineq n)) (ts : List (ℚ × Nat))
    (a : Assignment n) :
    (linTermsPoly prev ts).evalQ a =
      qSum ts (fun t => t.1 * (prev.getD t.2 (.zero n)).toQMLPoly.evalQ a) := by
  induction ts with
  | nil => simp [linTermsPoly, QMLPoly.evalQ_zero, qSum_nil]
  | cons t rest ih =>
      simp only [linTermsPoly, List.foldr_cons] at ih ⊢
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, qSum_cons, ih]

/-- Rational Boolean evaluation of `liftTermsPoly prev sign ts`. -/
theorem liftTermsPoly_evalQ {n : Nat} (prev : List (QLineq n)) (sign : Bool)
    (ts : List (ℚ × Fin n × Nat)) (a : Assignment n) :
    (liftTermsPoly prev sign ts).evalQ a =
      qSum ts (fun t =>
        t.1 * ((QMLPoly.ofLit ⟨t.2.1, sign⟩).evalQ a *
          (prev.getD t.2.2 (.zero n)).toQMLPoly.evalQ a)) := by
  induction ts with
  | nil => simp [liftTermsPoly, QMLPoly.evalQ_zero, qSum_nil]
  | cons t rest ih =>
      simp only [liftTermsPoly, List.foldr_cons] at ih ⊢
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, qSum_cons, ih]

/-- Rational Boolean evaluation of `sqTermsPoly ts`. -/
theorem sqTermsPoly_evalQ {n : Nat} (ts : List (ℚ × AffineForm n)) (a : Assignment n) :
    (sqTermsPoly ts).evalQ a =
      qSum ts (fun t => t.1 * (t.2.evalQ a * t.2.evalQ a)) := by
  induction ts with
  | nil => simp [sqTermsPoly, QMLPoly.evalQ_zero, qSum_nil]
  | cons t rest ih =>
      simp only [sqTermsPoly, List.foldr_cons] at ih ⊢
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, eval_sqCutMod01, qSum_cons, ih]

private theorem qSum_nonneg_of_all {α : Type} {xs : List α} {f : α → ℚ}
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ qSum xs f := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons x rest ih =>
      rw [qSum_cons]
      exact add_nonneg (hf x List.mem_cons_self) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- Affine form `(Lᵀ forms)_k` corresponding to column `k` of unit lower-triangular `L`. -/
def ldltAffineForm {n m : Nat} {M : Fin m → Fin m → ℚ} (F : LDLTFactorization M)
    (forms : Fin m → AffineForm n) (k : Fin m) : AffineForm n where
  const := qSum (List.finRange m) fun i => F.L i k * (forms i).const
  coeff := fun v => qSum (List.finRange m) fun i => F.L i k * (forms i).coeff v

/-- Compile an explicit `L D Lᵀ` rational PSD factorization `F` of symmetric matrix `M` applied to
affine forms `forms` into an explicit nonnegative list of rational square terms `∑ k, D_k · (Lᵀ f)_k²`. -/
def ldltSqTerms {n m : Nat} {M : Fin m → Fin m → ℚ} (F : LDLTFactorization M)
    (forms : Fin m → AffineForm n) : List (ℚ × AffineForm n) :=
  (List.finRange m).map fun k => (F.D k, ldltAffineForm F forms k)

private theorem ldltAffineForm_evalQ {n m : Nat} {M : Fin m → Fin m → ℚ}
    (F : LDLTFactorization M) (forms : Fin m → AffineForm n) (k : Fin m) (a : Assignment n) :
    (ldltAffineForm F forms k).evalQ a =
      ratSum (List.finRange m) fun i => F.L i k * (forms i).evalQ a := by
  dsimp only [ldltAffineForm, AffineForm.evalQ]
  have hswap : ∀ (xs : List (Fin n)) (ys : List (Fin m)) (g : Fin n → Fin m → ℚ),
      ratSum xs (fun v => qSum ys (fun i => g v i)) =
        qSum ys (fun i => ratSum xs (fun v => g v i)) := by
    intro xs ys g
    induction xs with
    | nil => rw [ratSum_nil]; exact (qSum_zero_of_all fun _ _ => ratSum_nil _).symm
    | cons x rest ih =>
        rw [ratSum_cons, ih, ← qSum_add]
        exact qSum_congr fun i _ => (ratSum_cons x rest (fun v => g v i)).symm
  have hs : ratSum (List.finRange n)
      (fun v => if a v then qSum (List.finRange m) (fun i => F.L i k * (forms i).coeff v) else 0) =
      qSum (List.finRange m) fun i =>
        F.L i k * ratSum (List.finRange n) (fun v => if a v then (forms i).coeff v else 0) := by
    calc ratSum (List.finRange n)
          (fun v => if a v then qSum (List.finRange m) (fun i => F.L i k * (forms i).coeff v) else 0)
        = ratSum (List.finRange n) (fun v => qSum (List.finRange m)
            (fun i => if a v then F.L i k * (forms i).coeff v else 0)) := by
          refine ratSum_congr fun v _ => ?_; cases a v <;> simp [qSum_zero_of_all]
      _ = qSum (List.finRange m) (fun i => ratSum (List.finRange n)
            (fun v => if a v then F.L i k * (forms i).coeff v else 0)) := hswap _ _ _
      _ = _ := qSum_congr fun i _ => by
          have hc : ratSum (List.finRange n)
              (fun v => if a v then F.L i k * (forms i).coeff v else 0) =
              ratSum (List.finRange n) (fun v => F.L i k * (if a v then (forms i).coeff v else 0)) :=
            ratSum_congr fun v _ => by cases a v <;> simp
          rw [hc, ← ratSum_mul_left]
  rw [hs, ← qSum_add, qSum_eq_ratSum]
  exact ratSum_congr fun i _ => by ring

/-- Evaluating `sqTermsPoly (ldltSqTerms F forms)` on any `{0, 1}^n` point agrees identically with the
quadratic form `quadForm M (fun i => (forms i).evalQ a)` by `L D Lᵀ` factorization. -/
theorem sqTermsPoly_ldltSqTerms_evalQ {n m : Nat} {M : Fin m → Fin m → ℚ} (F : LDLTFactorization M)
    (forms : Fin m → AffineForm n) (a : Assignment n) :
    (sqTermsPoly (ldltSqTerms F forms)).evalQ a =
      quadForm M (fun i => (forms i).evalQ a) := by
  rw [sqTermsPoly_evalQ, ldltSqTerms]
  have hcon : ∀ k, (ldltAffineForm F forms k).evalQ a =
      ratSum (List.finRange m) fun i => F.L i k * (forms i).evalQ a := fun k =>
    ldltAffineForm_evalQ F forms k a
  have hmap : ∀ (ks : List (Fin m)),
      qSum (ks.map fun k => (F.D k, ldltAffineForm F forms k))
        (fun t => t.1 * (t.2.evalQ a * t.2.evalQ a)) =
        qSum ks fun k =>
          F.D k * (ratSum (List.finRange m) (fun i => F.L i k * (forms i).evalQ a) *
            ratSum (List.finRange m) (fun j => F.L j k * (forms j).evalQ a)) := by
    intro ks
    induction ks with
    | nil => simp [qSum_nil]
    | cons k rest ih => rw [List.map_cons, qSum_cons, qSum_cons, ih, hcon k]
  rw [hmap (List.finRange m), ldlt_quadForm_eq F (fun i => (forms i).evalQ a)]
  exact qSum_eq_ratSum _ _

/-- A derived linear line in an `LS` or `LS₊` DAG proof together with its lift-and-project round. -/
structure LSPlusDAGLine (n : Nat) where
  -- Linear inequality derived on this line.
  ineq : QLineq n
  -- Lift-and-project round index of this line.
  round : Nat

/-- Default zero line `(0ᵀ x ≥ 0, round 0)`. -/
def LSPlusDAGLine.zero (n : Nat) : LSPlusDAGLine n := ⟨.zero n, 0⟩

/-- A single step in a Lovász–Schrijver `LS` / semidefinite `LS₊` DAG refutation. -/
inductive LSPlusDAGStep (n : Nat) where
  -- Introduce CNF clause axiom `c ∈ cnf`.
  | axiomClause (c : Clause n)
  -- Introduce variable lower bound `x_v ≥ 0`.
  | axiomNonneg (v : Fin n)
  -- Introduce variable upper bound `1 - x_v ≥ 0`.
  | axiomUpper (v : Fin n)
  -- Introduce tautology `1 ≥ 0`.
  | axiomOne
  -- Nonnegative degree-≤2 combination projecting modulo `x_i² = x_i` to linear inequality `target`.
  | combine (linTerms : List (ℚ × Nat)) (liftPosTerms liftNegTerms : List (ℚ × Fin n × Nat))
      (sqTerms : List (ℚ × AffineForm n)) (target : QLineq n)

/-- Construct an `LSPlusDAGStep` injecting a rational matrix PSD cut `vᵀ M v ≥ 0` via its
explicit `LDLTFactorization M`. -/
def LSPlusDAGStep.ofMatrixCut {n m : Nat} {M : Fin m → Fin m → ℚ} (F : LDLTFactorization M)
    (forms : Fin m → AffineForm n) (linTerms : List (ℚ × Nat))
    (liftPosTerms liftNegTerms : List (ℚ × Fin n × Nat)) (target : QLineq n) :
    LSPlusDAGStep n :=
  .combine linTerms liftPosTerms liftNegTerms (ldltSqTerms F forms) target

/-- Flag identifying linear `LS` steps (no PSD square cuts). -/
def LSPlusDAGStep.isLinearLS {n : Nat} : LSPlusDAGStep n → Bool
  | .combine _ _ _ sq _ => sq.isEmpty
  | _ => true

/-- Structural term-wire cost of an `LSPlusDAGStep`. -/
def LSPlusDAGStep.wireCost {n : Nat} : LSPlusDAGStep n → Nat
  | .combine lin lp ln sq _ => 1 + lin.length + lp.length + ln.length + sq.length
  | _ => 1

/-- Combined multilinear polynomial for a `combine` step over prior linear inequalities `prev`. -/
def LSPlusDAGStep.combinePoly {n : Nat} (prev : List (QLineq n)) (lin : List (ℚ × Nat))
    (lp ln : List (ℚ × Fin n × Nat)) (sq : List (ℚ × AffineForm n)) : QMLPoly n :=
  ((linTermsPoly prev lin).add (liftTermsPoly prev true lp)).add
    ((liftTermsPoly prev false ln).add (sqTermsPoly sq))

/-- Maximum round index over a list of term indices (with offset `off` when non-empty). -/
def maxTermRound {α : Type} (getIdx : α → Nat) (off : Nat) {n : Nat}
    (prev : List (LSPlusDAGLine n)) : List α → Nat
  | [] => 0
  | t :: ts => max ((prev.getD (getIdx t) (.zero n)).round + off) (maxTermRound getIdx off prev ts)

/-- Compute the derived `(QLineq n, round)` line for an `LSPlusDAGStep`. -/
def LSPlusDAGStep.evalLine {n : Nat} (prev : List (LSPlusDAGLine n)) :
    LSPlusDAGStep n → LSPlusDAGLine n
  | .axiomClause c => ⟨QLineq.ofClause c, 0⟩
  | .axiomNonneg v => ⟨QLineq.varNonneg v, 0⟩
  | .axiomUpper v => ⟨QLineq.varUpper v, 0⟩
  | .axiomOne => ⟨QLineq.one n, 0⟩
  | .combine lin lp ln sq target =>
      let rLin := maxTermRound Prod.snd 0 prev lin
      let rLp := maxTermRound (fun t => t.2.2) 1 prev lp
      let rLn := maxTermRound (fun t => t.2.2) 1 prev ln
      let rSq := if sq.isEmpty then 0 else 1
      ⟨target, max (max rLin rLp) (max rLn rSq)⟩

/-- Computable validity check for an `LSPlusDAGStep`. -/
def LSPlusDAGStep.isValid {n : Nat} (cnf : CNF n) (prev : List (LSPlusDAGLine n)) :
    LSPlusDAGStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomOne => true
  | .combine lin lp ln sq target =>
      lin.all (fun t => decide (0 ≤ t.1) && decide (t.2 < prev.length)) &&
      lp.all (fun t => decide (0 ≤ t.1) && decide (t.2.2 < prev.length)) &&
      ln.all (fun t => decide (0 ≤ t.1) && decide (t.2.2 < prev.length)) &&
      sq.all (fun t => decide (0 ≤ t.1)) &&
      (LSPlusDAGStep.combinePoly (prev.map LSPlusDAGLine.ineq) lin lp ln sq).equivBool
        target.toQMLPoly

/-- Execute a list of `LSPlusDAGStep`s sequentially, accumulating `LSPlusDAGLine`s. -/
def lsPlusDAGRun {n : Nat} (prev : List (LSPlusDAGLine n)) :
    List (LSPlusDAGStep n) → List (LSPlusDAGLine n)
  | [] => prev
  | s :: ss => lsPlusDAGRun (prev ++ [s.evalLine prev]) ss

/-- Sequential validity predicate for `LSPlusDAGStep` lists. -/
def lsPlusDAGStepsValid {n : Nat} (cnf : CNF n) (prev : List (LSPlusDAGLine n)) :
    List (LSPlusDAGStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && lsPlusDAGStepsValid cnf (prev ++ [s.evalLine prev]) ss

/-- Length of `lsPlusDAGRun prev ss` equals `prev.length + ss.length`. -/
theorem lsPlusDAGRun_length {n : Nat} (prev : List (LSPlusDAGLine n))
    (ss : List (LSPlusDAGStep n)) :
    (lsPlusDAGRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [lsPlusDAGRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Concatenation compatibility of `lsPlusDAGRun`. -/
theorem lsPlusDAGRun_append {n : Nat} (prev : List (LSPlusDAGLine n))
    (s₁ s₂ : List (LSPlusDAGStep n)) :
    lsPlusDAGRun prev (s₁ ++ s₂) = lsPlusDAGRun (lsPlusDAGRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, lsPlusDAGRun, ih]

/-- Concatenation compatibility of `lsPlusDAGStepsValid`. -/
theorem lsPlusDAGStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (LSPlusDAGLine n))
    (s₁ s₂ : List (LSPlusDAGStep n)) :
    lsPlusDAGStepsValid cnf prev (s₁ ++ s₂) =
      (lsPlusDAGStepsValid cnf prev s₁ && lsPlusDAGStepsValid cnf (lsPlusDAGRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [lsPlusDAGStepsValid, lsPlusDAGRun]
  | cons s ss ih =>
      simp only [List.cons_append, lsPlusDAGStepsValid, lsPlusDAGRun, ih, Bool.and_assoc]

/-- Prefix preservation of `lsPlusDAGRun` under `getD`. -/
theorem lsPlusDAGRun_prefix_getD {n : Nat} (prev : List (LSPlusDAGLine n))
    (ss : List (LSPlusDAGStep n)) {i : Nat} (hi : i < prev.length) :
    (lsPlusDAGRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.evalLine prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [lsPlusDAGRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Final entry of appending `[s]` to `lsPlusDAGRun prev ss`. -/
theorem lsPlusDAGRun_append_singleton_getD {n : Nat} (prev : List (LSPlusDAGLine n))
    (ss : List (LSPlusDAGStep n)) (s : LSPlusDAGStep n) :
    (lsPlusDAGRun prev (ss ++ [s])).getD (prev.length + ss.length) (.zero n) =
      s.evalLine (lsPlusDAGRun prev ss) := by
  rw [lsPlusDAGRun_append, lsPlusDAGRun, lsPlusDAGRun, ← lsPlusDAGRun_length prev ss]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Semidefinite Lovász–Schrijver (`LS₊`) DAG refutation (`LSPlusDAGProof`). -/
structure LSPlusDAGProof {n : Nat} (cnf : CNF n) where
  -- Sequence of derivation steps.
  steps : List (LSPlusDAGStep n)
  -- Validity check for `steps`.
  valid : lsPlusDAGStepsValid cnf [] steps = true
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- Final derived inequality is a syntactic contradiction `0ᵀ x ≥ d` (`d > 0`).
  last_contra : ((lsPlusDAGRun [] steps).getD (steps.length - 1) (.zero n)).ineq.isContradiction = true

/-- Step count (DAG size) of an `LSPlusDAGProof`. -/
def LSPlusDAGProof.size {n : Nat} {cnf : CNF n} (π : LSPlusDAGProof cnf) : Nat :=
  π.steps.length

/-- Term-wire size (total step arity) of an `LSPlusDAGProof`. -/
def LSPlusDAGProof.wireSize {n : Nat} {cnf : CNF n} (π : LSPlusDAGProof cnf) : Nat :=
  (π.steps.map LSPlusDAGStep.wireCost).sum

/-- Lift-and-project round count of an `LSPlusDAGProof`. -/
def LSPlusDAGProof.rounds {n : Nat} {cnf : CNF n} (π : LSPlusDAGProof cnf) : Nat :=
  ((lsPlusDAGRun [] π.steps).getD (π.steps.length - 1) (.zero n)).round

/-- Linear Lovász–Schrijver (`LS`, i.e., `N`) DAG refutation: `LSPlusDAGProof` with zero PSD
square cuts (`sqTerms = []` at every step). -/
structure LSDAGProof {n : Nat} (cnf : CNF n) extends LSPlusDAGProof cnf where
  -- Every step uses only linear `LS` combinations (`sqTerms = []`).
  linear_only : steps.all LSPlusDAGStep.isLinearLS = true

private theorem qmlLit_evalQ_nonneg {n : Nat} (l : Lit n) (a : Assignment n) :
    0 ≤ (QMLPoly.ofLit l).evalQ a := by
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  cases l.eval a <;> simp

private theorem varNonneg_evalQ_eq_ofLit {n : Nat} (v : Fin n) (a : Assignment n) :
    (QLineq.varNonneg v).toQMLPoly.evalQ a = (QMLPoly.ofLit ⟨v, true⟩).evalQ a := by
  rw [QLineq.toQMLPoly_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  dsimp only [QLineq.evalBool, QLineq.varNonneg]
  have hc : qSum (List.finRange n) (fun w => if a w = true then if w = v then (1 : ℚ) else 0 else 0) =
      qSum (List.finRange n) (fun w => if w = v then (if a w = true then (1 : ℚ) else 0) else 0) :=
    qSum_congr fun w _ => by cases a w <;> simp
  rw [hc, qSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)]
  cases h : a v <;> simp [Lit.eval, h]

private theorem varUpper_evalQ_eq_ofLit {n : Nat} (v : Fin n) (a : Assignment n) :
    (QLineq.varUpper v).toQMLPoly.evalQ a = (QMLPoly.ofLit ⟨v, false⟩).evalQ a := by
  rw [QLineq.toQMLPoly_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  dsimp only [QLineq.evalBool, QLineq.varUpper]
  have hc : qSum (List.finRange n) (fun w => if a w = true then if w = v then (-1 : ℚ) else 0 else 0) =
      qSum (List.finRange n) (fun w => if w = v then (if a w = true then (-1 : ℚ) else 0) else 0) :=
    qSum_congr fun w _ => by cases a w <;> simp
  rw [hc, qSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)]
  cases h : a v <;> simp [Lit.eval, h]

private theorem lsPlusDAGStep_sound {n : Nat} {cnf : CNF n} {prev : List (LSPlusDAGLine n)}
    {s : LSPlusDAGStep n} (hs : s.isValid cnf prev = true) {a : Assignment n}
    (ha : cnf.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).ineq.HoldsBool a) :
    (s.evalLine prev).ineq.HoldsBool a := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      exact QLineq.ofClause_holdsBool c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
  | axiomNonneg v =>
      rw [LSPlusDAGStep.evalLine, QLineq.holdsBool_iff_evalQ, varNonneg_evalQ_eq_ofLit]
      exact qmlLit_evalQ_nonneg ⟨v, true⟩ a
  | axiomUpper v =>
      rw [LSPlusDAGStep.evalLine, QLineq.holdsBool_iff_evalQ, varUpper_evalQ_eq_ofLit]
      exact qmlLit_evalQ_nonneg ⟨v, false⟩ a
  | axiomOne =>
      rw [LSPlusDAGStep.evalLine, QLineq.holdsBool_iff_evalQ, QLineq.toQMLPoly_evalQ]
      simp [QLineq.evalBool, QLineq.one, qSum_zero_of_all]
  | combine lin lp ln sq target =>
      simp only [LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        QMLPoly.equivBool_eq_true_iff] at hs
      obtain ⟨⟨⟨⟨hlin, hlp⟩, hln⟩, hsq⟩, heqv⟩ := hs
      have hmap_get : ∀ i < prev.length,
          ((prev.map LSPlusDAGLine.ineq).getD i (.zero n)) = (prev.getD i (.zero n)).ineq := by
        intro i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some,
          Option.getD_some, List.getElem?_eq_getElem (by simpa using hi)]
      have h0_lin : 0 ≤ (linTermsPoly (prev.map LSPlusDAGLine.ineq) lin).evalQ a := by
        rw [linTermsPoly_evalQ]
        refine qSum_nonneg_of_all fun t ht => ?_
        obtain ⟨hc, hi⟩ := hlin t ht
        have hq := (QLineq.holdsBool_iff_evalQ _ a).mp (hprev t.2 hi)
        rw [hmap_get t.2 hi]; exact mul_nonneg hc hq
      have h0_lp : 0 ≤ (liftTermsPoly (prev.map LSPlusDAGLine.ineq) true lp).evalQ a := by
        rw [liftTermsPoly_evalQ]
        refine qSum_nonneg_of_all fun t ht => ?_
        obtain ⟨hc, hi⟩ := hlp t ht
        have hq := (QLineq.holdsBool_iff_evalQ _ a).mp (hprev t.2.2 hi)
        rw [hmap_get t.2.2 hi]
        exact mul_nonneg hc (mul_nonneg (qmlLit_evalQ_nonneg _ a) hq)
      have h0_ln : 0 ≤ (liftTermsPoly (prev.map LSPlusDAGLine.ineq) false ln).evalQ a := by
        rw [liftTermsPoly_evalQ]
        refine qSum_nonneg_of_all fun t ht => ?_
        obtain ⟨hc, hi⟩ := hln t ht
        have hq := (QLineq.holdsBool_iff_evalQ _ a).mp (hprev t.2.2 hi)
        rw [hmap_get t.2.2 hi]
        exact mul_nonneg hc (mul_nonneg (qmlLit_evalQ_nonneg _ a) hq)
      have h0_sq : 0 ≤ (sqTermsPoly sq).evalQ a := by
        rw [sqTermsPoly_evalQ]
        exact qSum_nonneg_of_all fun t ht => mul_nonneg (hsq t ht) (mul_self_nonneg _)
      have hcomb_eval : 0 ≤ (LSPlusDAGStep.combinePoly (prev.map LSPlusDAGLine.ineq) lin lp ln sq).evalQ a := by
        dsimp only [LSPlusDAGStep.combinePoly]
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add]
        exact add_nonneg (add_nonneg h0_lin h0_lp) (add_nonneg h0_ln h0_sq)
      rw [LSPlusDAGStep.evalLine, QLineq.holdsBool_iff_evalQ, ← QMLPoly.evalQ_eq_of_equiv heqv]
      exact hcomb_eval

private theorem lsPlusDAGSteps_sound_inv {n : Nat} (cnf : CNF n) (steps : List (LSPlusDAGStep n)) :
    ∀ (prev : List (LSPlusDAGLine n)) (a : Assignment n),
      cnf.eval a = true →
      lsPlusDAGStepsValid cnf prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).ineq.HoldsBool a) →
      ∀ i < (lsPlusDAGRun prev steps).length,
        ((lsPlusDAGRun prev steps).getD i (.zero n)).ineq.HoldsBool a := by
  induction steps with
  | nil => intro prev _ _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hv hprev i hi
      simp only [lsPlusDAGStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) a ha hv.2 (fun k hk => ?_) i hi
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact lsPlusDAGStep_sound hv.1 ha hprev

/-- **Unconditional Soundness of `LSPlusDAGProof` (and hence `LSDAGProof`):**
Every CNF admitting an `LSPlusDAGProof` or `LSDAGProof` is unsatisfiable. -/
theorem lsPlusDAGProof_sound {n : Nat} {cnf : CNF n} (π : LSPlusDAGProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hinv := lsPlusDAGSteps_sound_inv cnf π.steps [] a ha π.valid
        (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (lsPlusDAGRun [] π.steps).length := by
        rw [lsPlusDAGRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hholds := hinv (π.steps.length - 1) hlt
      have hcon := π.last_contra
      dsimp only [QLineq.isContradiction] at hcon
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcon
      have heval0 : ((lsPlusDAGRun [] π.steps).getD (π.steps.length - 1) (.zero n)).ineq.evalBool a = 0 := by
        dsimp only [QLineq.evalBool]
        refine qSum_zero_of_all fun v _ => ?_
        rw [of_decide_eq_true (hcon.1 v (List.mem_finRange v))]
        cases a v <;> rfl
      dsimp only [QLineq.HoldsBool] at hholds
      rw [heval0] at hholds
      linarith [hcon.2]

/-- Soundness of linear `LS` DAG proofs. -/
theorem lsDAGProof_sound {n : Nat} {cnf : CNF n} (π : LSDAGProof cnf) :
    cnf.Unsatisfiable :=
  lsPlusDAGProof_sound π.toLSPlusDAGProof

/-- Linear `LS` DAG proof system (`size = π.steps.length`). -/
def lsDAGSystem : CNFProofSystem where
  Proof := fun cnf => LSDAGProof cnf
  size := fun π => π.size
  sound := fun π => lsDAGProof_sound π

/-- Semidefinite `LS₊` DAG proof system (`size = π.steps.length`). -/
def lsPlusDAGSystem : CNFProofSystem where
  Proof := fun cnf => LSPlusDAGProof cnf
  size := fun π => π.size
  sound := fun π => lsPlusDAGProof_sound π

/-- Semidefinite `LS₊` DAG proof system measured by term-wire size (`π.wireSize`). -/
def lsPlusDAGWireSystem : CNFProofSystem where
  Proof := fun cnf => LSPlusDAGProof cnf
  size := fun π => π.wireSize
  sound := fun π => lsPlusDAGProof_sound π

private def pureStepToLS {n : Nat} (prev : List (QLineq n)) : LS0SplitDAGStep n → LSPlusDAGStep n
  | .axiomClause c => .axiomClause c
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomOne => .axiomOne
  | .add i j => .combine [(1, i), (1, j)] [] [] [] ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale c i => .combine [(c, i)] [] [] [] ((prev.getD i (.zero n)).scale c)
  | .cgDiv _ _ => .axiomOne
  | .branchVar v i₀ i₁ _ _ target => .combine [] [(1, v, i₁)] [(1, v, i₀)] [] target
  | .splitCut _ _ _ _ _ _ _ => .axiomOne

private def pureStepsToLS {n : Nat} :
    List (QLineq n) → List (LS0SplitDAGStep n) → List (LSPlusDAGStep n)
  | _prev, [] => []
  | prev, s :: ss => pureStepToLS prev s :: pureStepsToLS (prev ++ [s.ineq prev]) ss

private theorem qlineq_add_toQMLPoly_evalQ {n : Nat} (l₁ l₂ : QLineq n) (a : Assignment n) :
    (l₁.add l₂).toQMLPoly.evalQ a = l₁.toQMLPoly.evalQ a + l₂.toQMLPoly.evalQ a := by
  rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.add_evalBool]
  dsimp only [QLineq.add]; ring

private theorem qlineq_scale_toQMLPoly_evalQ {n : Nat} (c : ℚ) (l : QLineq n) (a : Assignment n) :
    (l.scale c).toQMLPoly.evalQ a = c * l.toQMLPoly.evalQ a := by
  rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.scale_evalBool]
  dsimp only [QLineq.scale]; ring

private theorem pureStepToLS_ineq {n : Nat} {cnf : CNF n} {prev : List (QLineq n)}
    {prevLS : List (LSPlusDAGLine n)} {s : LS0SplitDAGStep n}
    (hpure : s.isPureLS0 = true) (hval : s.isValid cnf prev = true)
    (heq : prevLS.map LSPlusDAGLine.ineq = prev) :
    (pureStepToLS prev s).isLinearLS = true ∧
    (pureStepToLS prev s).isValid cnf prevLS = true ∧
    ((pureStepToLS prev s).evalLine prevLS).ineq = s.ineq prev := by
  have hlen : prevLS.length = prev.length := by rw [← heq, List.length_map]
  cases s with
  | axiomClause c => exact ⟨rfl, hval, rfl⟩
  | axiomNonneg _ => exact ⟨rfl, rfl, rfl⟩
  | axiomUpper _ => exact ⟨rfl, rfl, rfl⟩
  | axiomOne => exact ⟨rfl, rfl, rfl⟩
  | add i j =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      refine ⟨rfl, ?_, rfl⟩
      simp only [pureStepToLS, LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, QMLPoly.equivBool_eq_true_iff]
      refine ⟨⟨⟨⟨?_, fun _ h => by cases h⟩, fun _ h => by cases h⟩, fun _ h => by cases h⟩, ?_⟩
      · rintro t (rfl | rfl)
        · exact ⟨zero_le_one, by rw [hlen]; exact hval.1⟩
        · exact ⟨zero_le_one, by rw [hlen]; exact hval.2⟩
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        dsimp only [LSPlusDAGStep.combinePoly, linTermsPoly, liftTermsPoly, sqTermsPoly]
        simp only [List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_zero, add_zero, one_mul, heq]
        exact (qlineq_add_toQMLPoly_evalQ _ _ a).symm
  | scale c i =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      refine ⟨rfl, ?_, rfl⟩
      simp only [pureStepToLS, LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true,
        List.mem_singleton, decide_eq_true_eq, QMLPoly.equivBool_eq_true_iff]
      refine ⟨⟨⟨⟨fun _ ht => ht ▸ ⟨hval.2, by rw [hlen]; exact hval.1⟩,
        fun _ h => by cases h⟩, fun _ h => by cases h⟩, fun _ h => by cases h⟩, ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [LSPlusDAGStep.combinePoly, linTermsPoly, liftTermsPoly, sqTermsPoly]
      simp only [List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
        QMLPoly.evalQ_zero, add_zero, heq]
      exact (qlineq_scale_toQMLPoly_evalQ _ _ a).symm
  | cgDiv _ _ => simp [LS0SplitDAGStep.isPureLS0] at hpure
  | branchVar v i₀ i₁ α β target =>
      simp only [LS0SplitDAGStep.isValid, Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hval
      obtain ⟨⟨⟨⟨⟨hi0, hi1⟩, _⟩, _⟩, h0⟩, h1⟩ := hval
      refine ⟨rfl, ?_, rfl⟩
      simp only [pureStepToLS, LSPlusDAGStep.isValid, List.all_nil, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, List.all_cons, decide_eq_true_eq, QMLPoly.equivBool_eq_true_iff]
      refine ⟨⟨⟨zero_le_one, by rw [hlen]; exact hi1⟩, ⟨zero_le_one, by rw [hlen]; exact hi0⟩⟩, ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [LSPlusDAGStep.combinePoly, linTermsPoly, liftTermsPoly, sqTermsPoly]
      simp only [List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
        QMLPoly.evalQ_mul, QMLPoly.evalQ_zero, add_zero, zero_add, one_mul, heq, h0, h1]
      rw [QMLPoly.ofLit, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly,
        litPoly_eval, litPoly_eval, QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ,
        QLineq.toQMLPoly_evalQ, QLineq.addVarTerm_evalBool, QLineq.addVarTerm_evalBool]
      dsimp only [QLineq.addVarTerm]
      cases h : a v <;> simp [Lit.eval, h]
  | splitCut _ _ _ _ _ _ _ => simp [LS0SplitDAGStep.isPureLS0] at hpure

private theorem pureStepsToLS_inv {n : Nat} (cnf : CNF n) (ss : List (LS0SplitDAGStep n)) :
    ∀ (prev : List (QLineq n)) (prevLS : List (LSPlusDAGLine n)),
      prevLS.map LSPlusDAGLine.ineq = prev →
      ss.all LS0SplitDAGStep.isPureLS0 = true →
      ls0SplitStepsValid cnf prev ss = true →
      (pureStepsToLS prev ss).all LSPlusDAGStep.isLinearLS = true ∧
      lsPlusDAGStepsValid cnf prevLS (pureStepsToLS prev ss) = true ∧
      (pureStepsToLS prev ss).length = ss.length ∧
      (lsPlusDAGRun prevLS (pureStepsToLS prev ss)).map LSPlusDAGLine.ineq = ls0SplitRun prev ss := by
  induction ss with
  | nil =>
      intro prev prevLS heq _ _
      exact ⟨rfl, rfl, rfl, heq⟩
  | cons s rest ih =>
      intro prev prevLS heq hp hv
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [ls0SplitStepsValid, Bool.and_eq_true] at hv
      have hs := pureStepToLS_ineq hp.1 hv.1 heq
      have heq' : (prevLS ++ [(pureStepToLS prev s).evalLine prevLS]).map LSPlusDAGLine.ineq =
          prev ++ [s.ineq prev] := by
        rw [List.map_append, List.map_singleton, heq, hs.2.2]
      have hrest := ih (prev ++ [s.ineq prev]) (prevLS ++ [(pureStepToLS prev s).evalLine prevLS])
        heq' hp.2 hv.2
      dsimp only [pureStepsToLS]
      refine ⟨?_, ?_, ?_, hrest.2.2.2⟩
      · rw [List.all_cons, hs.1, hrest.1]; rfl
      · rw [lsPlusDAGStepsValid, hs.2.1, hrest.2.1]; rfl
      · rw [List.length_cons, List.length_cons, hrest.2.2.1]

/-- **Polynomial Embedding `Pure-LS₀ ≤_p LS`:**
Every pure Lovász–Schrijver `N₀` DAG refutation compiles step-for-step (`1`-for-`1`) into
a linear Lovász–Schrijver `N` (`LSDAGProof`) refutation of equal step length. -/
def pureLS0_to_lsDAG {n : Nat} {cnf : CNF n} (π : PureLS0DAGProof cnf) : LSDAGProof cnf :=
  let hspec := pureStepsToLS_inv cnf π.steps [] [] rfl π.pure_ls0 π.valid
  { steps := pureStepsToLS [] π.steps
    valid := hspec.2.1
    nonempty := fun e => π.nonempty (by
      have hl : (pureStepsToLS [] π.steps).length = π.steps.length := hspec.2.2.1
      rw [e] at hl; cases hl_eq : π.steps with
      | nil => rfl
      | cons _ _ => rw [hl_eq] at hl; cases hl)
    last_contra := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlen : (pureStepsToLS [] π.steps).length = π.steps.length := hspec.2.2.1
      have hlt : π.steps.length - 1 < (lsPlusDAGRun [] (pureStepsToLS [] π.steps)).length := by
        rw [lsPlusDAGRun_length, List.length_nil, Nat.zero_add, hlen]; omega
      have hlt0 : π.steps.length - 1 < (ls0SplitRun [] π.steps).length := by
        rw [ls0SplitRun_length, List.length_nil, Nat.zero_add]; omega
      have hineq : ((lsPlusDAGRun [] (pureStepsToLS [] π.steps)).getD
          ((pureStepsToLS [] π.steps).length - 1) (.zero n)).ineq =
          (ls0SplitRun [] π.steps).getD (π.steps.length - 1) (.zero n) := by
        rw [hlen]
        have hm := congrArg (fun xs => xs.getD (π.steps.length - 1) (.zero n)) hspec.2.2.2
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] using hm
      rw [hineq]; exact π.last_contra
    linear_only := hspec.1 }

/-- **`Pure-LS₀ ≤_p LS` (`pureLS0DAG_embeds_in_lsDAG`):** -/
theorem pureLS0DAG_embeds_in_lsDAG : PSimulates lsDAGSystem pureLS0DAGSystem :=
  ⟨1, 1, fun {n cnf} π => ⟨pureLS0_to_lsDAG π, by
    change (pureStepsToLS [] π.steps).length ≤ 1 * (π.steps.length + cnfSize cnf + n + 2) ^ 1
    rw [(pureStepsToLS_inv cnf π.steps [] [] rfl π.pure_ls0 π.valid).2.2.1, pow_one, one_mul]
    omega⟩⟩

/-- **`LS ≤_p LS₊` (`lsDAG_embeds_in_lsPlusDAG`):** -/
theorem lsDAG_embeds_in_lsPlusDAG : PSimulates lsPlusDAGSystem lsDAGSystem :=
  ⟨1, 1, fun {n cnf} π => ⟨π.toLSPlusDAGProof, by
    change π.steps.length ≤ 1 * (π.steps.length + cnfSize cnf + n + 2) ^ 1
    rw [pow_one, one_mul]; omega⟩⟩

private theorem lsPlusStepsValid_append_snoc {n : Nat} (axioms : List (QMLPoly n))
    (prev : List (LSPlusLine n)) (ss : List (LSPlusStep n)) (s : LSPlusStep n) :
    lsPlusStepsValid axioms prev (ss ++ [s]) =
      (lsPlusStepsValid axioms prev ss && s.isValid axioms (lsPlusRun prev ss)) := by
  rw [lsPlusStepsValid_append]; simp [lsPlusStepsValid]

private theorem lsPlusRun_append_snoc_getD {n : Nat} (prev : List (LSPlusLine n))
    (ss : List (LSPlusStep n)) (s : LSPlusStep n) :
    (lsPlusRun prev (ss ++ [s])).getD (prev.length + ss.length) (.zero n) =
      s.evalLine (lsPlusRun prev ss) := by
  rw [lsPlusRun_append, lsPlusRun, lsPlusRun, ← lsPlusRun_length prev ss]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def lsPlusAddChain {α : Type} {n : Nat} (compileOne : Nat → α → List (LSPlusStep n)) :
    List α → Nat → Nat → List (LSPlusStep n) × Nat
  | [], _baseIdx, zeroIdx => ([], zeroIdx)
  | x :: xs, baseIdx, zeroIdx =>
      let rTail := lsPlusAddChain compileOne xs baseIdx zeroIdx
      let curBase := baseIdx + rTail.1.length
      let s1 := compileOne curBase x
      let tIdx := curBase + s1.length - 1
      (rTail.1 ++ s1 ++ [.add tIdx rTail.2], curBase + s1.length)

private theorem lsPlusAddChain_spec {α : Type} {n : Nat} (axioms : List (QMLPoly n))
    (compileOne : Nat → α → List (LSPlusStep n)) (onePoly : α → QMLPoly n)
    (oneLen maxR : Nat) (xs : List α) (prev : List (LSPlusLine n)) (zeroIdx : Nat)
    (hz : zeroIdx < prev.length)
    (hzp : (prev.getD zeroIdx (.zero n)).poly.Equiv (QMLPoly.zero n))
    (hzd : (prev.getD zeroIdx (.zero n)).degBound ≤ 2)
    (hzr : (prev.getD zeroIdx (.zero n)).round ≤ maxR)
    (hOne : ∀ x ∈ xs, ∀ (p : List (LSPlusLine n)),
      prev.length ≤ p.length →
      (∀ i < prev.length, p.getD i (.zero n) = prev.getD i (.zero n)) →
      let s1 := compileOne p.length x
      lsPlusStepsValid axioms p s1 = true ∧ s1 ≠ [] ∧ s1.length ≤ oneLen ∧
        ((lsPlusRun p s1).getD (p.length + s1.length - 1) (.zero n)).poly.Equiv (onePoly x) ∧
        ((lsPlusRun p s1).getD (p.length + s1.length - 1) (.zero n)).degBound ≤ 2 ∧
        ((lsPlusRun p s1).getD (p.length + s1.length - 1) (.zero n)).round ≤ maxR) :
    let res := lsPlusAddChain compileOne xs prev.length zeroIdx
    lsPlusStepsValid axioms prev res.1 = true ∧
    res.1.length ≤ (oneLen + 1) * xs.length ∧
    res.2 < prev.length + res.1.length ∧
    ((lsPlusRun prev res.1).getD res.2 (.zero n)).poly.Equiv
      (xs.foldr (fun x acc => (onePoly x).add acc) (QMLPoly.zero n)) ∧
    ((lsPlusRun prev res.1).getD res.2 (.zero n)).degBound ≤ 2 ∧
    ((lsPlusRun prev res.1).getD res.2 (.zero n)).round ≤ maxR := by
  induction xs with
  | nil => exact ⟨rfl, Nat.zero_le _, hz, hzp, hzd, hzr⟩
  | cons x rest ih =>
      have htail := ih fun y hy => hOne y (List.mem_cons_of_mem _ hy)
      dsimp only [lsPlusAddChain]
      let rTail := lsPlusAddChain compileOne rest prev.length zeroIdx
      let prev1 := lsPlusRun prev rTail.1
      have hp1len : prev1.length = prev.length + rTail.1.length := lsPlusRun_length prev rTail.1
      have hpre1 : prev.length ≤ prev1.length := by rw [hp1len]; exact Nat.le_add_right _ _
      have hagr1 : ∀ i < prev.length, prev1.getD i (.zero n) = prev.getD i (.zero n) :=
        fun i hi => lsPlusRun_prefix_getD prev rTail.1 hi
      have ho := hOne x List.mem_cons_self prev1 hpre1 hagr1
      let s1 := compileOne prev1.length x
      let prev2 := lsPlusRun prev1 s1
      have hp2len : prev2.length = prev1.length + s1.length := lsPlusRun_length prev1 s1
      have hs1pos : 0 < s1.length := List.length_pos_of_ne_nil ho.2.1
      let tIdx := prev1.length + s1.length - 1
      have ht_lt : tIdx < prev2.length := by rw [hp2len]; omega
      have htail_lt2 : rTail.2 < prev2.length := by
        rw [hp2len, hp1len]; exact Nat.lt_of_lt_of_le htail.2.2.1 (Nat.le_add_right _ _)
      have haddv : (LSPlusStep.add (n := n) tIdx rTail.2).isValid axioms prev2 = true := by
        simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ht_lt, htail_lt2⟩
      have htail_get : prev2.getD rTail.2 (.zero n) = prev1.getD rTail.2 (.zero n) :=
        lsPlusRun_prefix_getD prev1 s1 (by rw [hp1len]; exact htail.2.2.1)
      have hsnoc' : prev.length + (lsPlusAddChain compileOne rest prev.length zeroIdx).1.length +
            (compileOne (prev.length + (lsPlusAddChain compileOne rest prev.length zeroIdx).1.length) x).length =
            prev.length + ((lsPlusAddChain compileOne rest prev.length zeroIdx).1 ++
              compileOne (prev.length + (lsPlusAddChain compileOne rest prev.length zeroIdx).1.length) x).length := by
          rw [List.length_append, Nat.add_assoc]
      have hidx_fin : prev.length + ((lsPlusAddChain compileOne rest prev.length zeroIdx).1 ++
            compileOne (prev.length + (lsPlusAddChain compileOne rest prev.length zeroIdx).1.length) x).length - 1 =
            prev1.length + s1.length - 1 := by
        rw [List.length_append, ← Nat.add_assoc,
          show (lsPlusAddChain compileOne rest prev.length zeroIdx).1 = rTail.1 from rfl,
          show prev.length + rTail.1.length = prev1.length from hp1len.symm]
      have hrun_eq : lsPlusRun prev ((lsPlusAddChain compileOne rest prev.length zeroIdx).1 ++
            compileOne (prev.length + (lsPlusAddChain compileOne rest prev.length zeroIdx).1.length) x) = prev2 := by
        rw [lsPlusRun_append, show (lsPlusAddChain compileOne rest prev.length zeroIdx).1 = rTail.1 from rfl,
          show prev.length + rTail.1.length = prev1.length from hp1len.symm]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lsPlusStepsValid_append_snoc, lsPlusStepsValid_append, htail.1, Bool.true_and,
          ← hp1len, ho.1, Bool.true_and, lsPlusRun_append]
        exact haddv
      · rw [List.length_append, List.length_append, List.length_singleton, List.length_cons,
          Nat.mul_succ]
        have h1 := htail.2.1; have h2 := ho.2.2.1
        rw [hp1len] at h2; dsimp only [rTail] at h1 h2; omega
      · rw [List.length_append, List.length_append, List.length_singleton]; omega
      · rw [List.foldr_cons, hsnoc', lsPlusRun_append_snoc_getD, hrun_eq]
        dsimp only [LSPlusStep.evalLine]; rw [hidx_fin, htail_get]
        exact (QMLPoly.compress_equiv _).trans (QMLPoly.equiv_add ho.2.2.2.1 htail.2.2.2.1)
      · rw [hsnoc', lsPlusRun_append_snoc_getD, hrun_eq]
        dsimp only [LSPlusStep.evalLine]; rw [hidx_fin, htail_get]
        exact max_le ho.2.2.2.2.1 htail.2.2.2.2.1
      · rw [hsnoc', lsPlusRun_append_snoc_getD, hrun_eq]
        dsimp only [LSPlusStep.evalLine]; rw [hidx_fin, htail_get]
        exact max_le ho.2.2.2.2.2 htail.2.2.2.2.2

private inductive LSPlusAtom (n : Nat) where
  | scale (c : ℚ) (idx : Nat)
  | lift (sign : Bool) (c : ℚ) (v : Fin n) (idx : Nat)
  | sq (c : ℚ) (f : AffineForm n)

private def LSPlusAtom.poly {n : Nat} (prev : List (QLineq n)) : LSPlusAtom n → QMLPoly n
  | .scale c i => (prev.getD i (.zero n)).toQMLPoly.scale c
  | .lift s c v i => ((QMLPoly.ofLit ⟨v, s⟩).mul (prev.getD i (.zero n)).toQMLPoly).scale c
  | .sq c f => (sqCutMod01 f).scale c

private def LSPlusAtom.compile {n : Nat} (idxMap : List Nat) (base : Nat) :
    LSPlusAtom n → List (LSPlusStep n)
  | .scale c i => [.scale c (idxMap.getD i 0)]
  | .lift s c v i => [.liftLit ⟨v, s⟩ (idxMap.getD i 0), .scale c base]
  | .sq c f => [.sqCut c f.toQMLPoly]

private def combineToAtoms {n : Nat} (lin : List (ℚ × Nat)) (lp ln : List (ℚ × Fin n × Nat))
    (sq : List (ℚ × AffineForm n)) : List (LSPlusAtom n) :=
  lin.map (fun t => .scale t.1 t.2) ++
  lp.map (fun t => .lift true t.1 t.2.1 t.2.2) ++
  ln.map (fun t => .lift false t.1 t.2.1 t.2.2) ++
  sq.map (fun t => .sq t.1 t.2)

private theorem qSum_append {α : Type} (xs ys : List α) (f : α → ℚ) :
    qSum (xs ++ ys) f = qSum xs f + qSum ys f := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons x rest ih => rw [List.cons_append, qSum_cons, qSum_cons, ih]; ring

private theorem atomsFoldPoly_equiv_combinePoly {n : Nat} (prev : List (QLineq n))
    (lin : List (ℚ × Nat)) (lp ln : List (ℚ × Fin n × Nat)) (sq : List (ℚ × AffineForm n)) :
    ((combineToAtoms lin lp ln sq).foldr (fun t acc => (t.poly prev).add acc)
      (QMLPoly.zero n)).Equiv (LSPlusDAGStep.combinePoly prev lin lp ln sq) := by
  have hfold : ∀ (atoms : List (LSPlusAtom n)) (a : Assignment n),
      (atoms.foldr (fun t acc => (t.poly prev).add acc) (QMLPoly.zero n)).evalQ a =
        qSum atoms (fun t => (t.poly prev).evalQ a) := by
    intro atoms a
    induction atoms with
    | nil => simp [QMLPoly.evalQ_zero, qSum_nil]
    | cons t rest ih => rw [List.foldr_cons, QMLPoly.evalQ_add, ih, qSum_cons]
  have hm1 : ∀ (a : Assignment n), qSum (lin.map fun t => LSPlusAtom.scale t.1 t.2)
      (fun t => (t.poly prev).evalQ a) = (linTermsPoly prev lin).evalQ a := by
    intro a; rw [linTermsPoly_evalQ]
    induction lin with
    | nil => simp [qSum_nil]
    | cons t rest ih =>
        rw [List.map_cons, qSum_cons, qSum_cons, ih]; simp [LSPlusAtom.poly, QMLPoly.evalQ_scale]
  have hm2 : ∀ (sign : Bool) (ts : List (ℚ × Fin n × Nat)) (a : Assignment n),
      qSum (ts.map fun t => LSPlusAtom.lift sign t.1 t.2.1 t.2.2)
        (fun t => (t.poly prev).evalQ a) = (liftTermsPoly prev sign ts).evalQ a := by
    intro sign ts a; rw [liftTermsPoly_evalQ]
    induction ts with
    | nil => simp [qSum_nil]
    | cons t rest ih =>
        rw [List.map_cons, qSum_cons, qSum_cons, ih]
        simp [LSPlusAtom.poly, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
  have hm3 : ∀ (a : Assignment n), qSum (sq.map fun t => LSPlusAtom.sq t.1 t.2)
      (fun t => (t.poly prev).evalQ a) = (sqTermsPoly sq).evalQ a := by
    intro a; rw [sqTermsPoly_evalQ]
    induction sq with
    | nil => simp [qSum_nil]
    | cons t rest ih =>
        rw [List.map_cons, qSum_cons, qSum_cons, ih]
        simp [LSPlusAtom.poly, QMLPoly.evalQ_scale, eval_sqCutMod01]
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [hfold]
  dsimp only [combineToAtoms, LSPlusDAGStep.combinePoly]
  rw [qSum_append, qSum_append, qSum_append, hm1, hm2, hm2, hm3,
    QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add]
  ring

private def compileLSDAGStep {n : Nat} (idxMap : List Nat) (baseIdx zeroIdx : Nat) :
    LSPlusDAGStep n → List (LSPlusStep n) × Nat
  | .axiomClause c => ([.axiomPoly (QMLPoly.ofClause c)], baseIdx)
  | .axiomNonneg v => ([.axiomLit ⟨v, true⟩], baseIdx)
  | .axiomUpper v => ([.axiomLit ⟨v, false⟩], baseIdx)
  | .axiomOne => ([.axiomOne], baseIdx)
  | .combine lin lp ln sq _ =>
      let r := lsPlusAddChain (LSPlusAtom.compile idxMap) (combineToAtoms lin lp ln sq) baseIdx zeroIdx
      (r.1 ++ [.projectLinear r.2], baseIdx + r.1.length)

private theorem qmlSemDeg_le_one_of_equiv_qlineq {n : Nat} {p : QMLPoly n} (t : QLineq n)
    (h : p.Equiv t.toQMLPoly) : qmlSemDeg p ≤ 1 := by
  rw [qmlSemDeg_eq_of_equiv h]
  exact le_trans (qmlSemDeg_le_maxDeg _) (QLineq.toQMLPoly_maxDeg_le t)

private theorem maxTermRound_le {α : Type} (getIdx : α → Nat) (off : Nat) {n : Nat}
    (prev : List (LSPlusDAGLine n)) : ∀ (xs : List α) {x : α}, x ∈ xs →
      (prev.getD (getIdx x) (.zero n)).round + off ≤ maxTermRound getIdx off prev xs
  | [], _, hx => by cases hx
  | _ :: ys, x, hx => by
      dsimp only [maxTermRound]
      rcases List.mem_cons.mp hx with rfl | hy
      · exact le_max_left _ _
      · exact le_trans (maxTermRound_le getIdx off prev ys hy) (le_max_right _ _)

private theorem getD_append_one {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_append_two {α : Type} (xs : List α) (a b d : α) :
    ((xs ++ [a]) ++ [b]).getD (xs.length + 1) d = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    show xs.length + 1 - (xs ++ [a]).length = 0 by simp,
    List.getElem?_cons_zero, Option.getD_some]

private theorem compileLSDAGStep_spec {n : Nat} (cnf : CNF n) (prevLS : List (LSPlusDAGLine n))
    (idxMap : List Nat) (prev : List (LSPlusLine n)) (zeroIdx : Nat) (s : LSPlusDAGStep n)
    (hs : s.isValid cnf prevLS = true) (hz : zeroIdx < prev.length)
    (hzp : (prev.getD zeroIdx (.zero n)).poly.Equiv (QMLPoly.zero n))
    (hzd : (prev.getD zeroIdx (.zero n)).degBound ≤ 1)
    (hzr : (prev.getD zeroIdx (.zero n)).round = 0)
    (hinv : ∀ i < prevLS.length, idxMap.getD i 0 < prev.length ∧
      ((prev.getD (idxMap.getD i 0) (.zero n)).poly.Equiv (prevLS.getD i (.zero n)).ineq.toQMLPoly) ∧
      (prev.getD (idxMap.getD i 0) (.zero n)).degBound ≤ 1 ∧
      (prev.getD (idxMap.getD i 0) (.zero n)).round ≤ (prevLS.getD i (.zero n)).round) :
    let res := compileLSDAGStep idxMap prev.length zeroIdx s
    lsPlusStepsValid (cnfToQMLAxioms cnf) prev res.1 = true ∧
    res.1.length ≤ 4 * s.wireCost ∧
    res.2 < prev.length + res.1.length ∧
    ((lsPlusRun prev res.1).getD res.2 (.zero n)).poly.Equiv (s.evalLine prevLS).ineq.toQMLPoly ∧
    ((lsPlusRun prev res.1).getD res.2 (.zero n)).degBound ≤ 1 ∧
    ((lsPlusRun prev res.1).getD res.2 (.zero n)).round ≤ (s.evalLine prevLS).round := by
  cases s with
  | axiomClause c =>
      have hc : QMLPoly.ofClause c ∈ cnfToQMLAxioms cnf :=
        List.mem_map.mpr ⟨c, of_decide_eq_true hs, rfl⟩
      have hdeg : (QMLPoly.ofClause c).maxDeg ≤ 1 :=
        le_trans (QMLPoly.maxDeg_ofClause_le c) (by dsimp only [clauseAxDeg]; split_ifs <;> omega)
      refine ⟨by simp [compileLSDAGStep, lsPlusStepsValid, LSPlusStep.isValid, hc, hdeg],
        by simp [compileLSDAGStep, LSPlusDAGStep.wireCost], by simp [compileLSDAGStep], ?_,
        by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine],
        by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine]⟩
      rw [compileLSDAGStep, lsPlusRun, lsPlusRun]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, LSPlusStep.evalLine,
        LSPlusDAGStep.evalLine]
      exact (QLineq.ofClause_toQMLPoly_equiv c).symm
  | axiomNonneg v =>
      refine ⟨rfl, by simp [compileLSDAGStep, LSPlusDAGStep.wireCost], by simp [compileLSDAGStep],
        ?_, by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine],
        by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine]⟩
      rw [compileLSDAGStep, lsPlusRun, lsPlusRun]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, LSPlusStep.evalLine,
        LSPlusDAGStep.evalLine]
      exact qmlPoly_equiv_of_forall_eval fun a => (varNonneg_evalQ_eq_ofLit v a).symm
  | axiomUpper v =>
      refine ⟨rfl, by simp [compileLSDAGStep, LSPlusDAGStep.wireCost], by simp [compileLSDAGStep],
        ?_, by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine],
        by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine]⟩
      rw [compileLSDAGStep, lsPlusRun, lsPlusRun]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, LSPlusStep.evalLine,
        LSPlusDAGStep.evalLine]
      exact qmlPoly_equiv_of_forall_eval fun a => (varUpper_evalQ_eq_ofLit v a).symm
  | axiomOne =>
      refine ⟨rfl, by simp [compileLSDAGStep, LSPlusDAGStep.wireCost], by simp [compileLSDAGStep],
        ?_, by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine],
        by simp [compileLSDAGStep, lsPlusRun, LSPlusStep.evalLine]⟩
      rw [compileLSDAGStep, lsPlusRun, lsPlusRun]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, LSPlusStep.evalLine,
        LSPlusDAGStep.evalLine]
      exact qmlPoly_equiv_of_forall_eval fun a => by
        rw [QMLPoly.evalQ_one, QLineq.toQMLPoly_evalQ]
        simp [QLineq.evalBool, QLineq.one, qSum_zero_of_all]
  | combine lin lp ln sq target =>
      simp only [LSPlusDAGStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        QMLPoly.equivBool_eq_true_iff] at hs
      obtain ⟨⟨⟨⟨hlin, hlp⟩, hln⟩, hsq⟩, heqv⟩ := hs
      let maxR := ((LSPlusDAGStep.combine lin lp ln sq target).evalLine prevLS).round
      have hmap_get : ∀ i < prevLS.length,
          (prevLS.map LSPlusDAGLine.ineq).getD i (.zero n) = (prevLS.getD i (.zero n)).ineq := by
        intro i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some,
          Option.getD_some, List.getElem?_eq_getElem (by simpa using hi)]
      let atoms := combineToAtoms lin lp ln sq
      have hchain := lsPlusAddChain_spec (cnfToQMLAxioms cnf) (LSPlusAtom.compile idxMap)
        (LSPlusAtom.poly (prevLS.map LSPlusDAGLine.ineq)) 2 maxR atoms prev zeroIdx hz hzp
        (by omega) (by omega) fun at_ hat p hp_len hp_agr => by
        dsimp only [atoms, combineToAtoms] at hat
        simp only [List.mem_append, List.mem_map] at hat
        have hlift : ∀ (sign : Bool) (t : ℚ × Fin n × Nat),
            0 ≤ t.1 → t.2.2 < prevLS.length →
            (prevLS.getD t.2.2 (.zero n)).round + 1 ≤ maxR →
            let s1 := LSPlusAtom.compile idxMap p.length (.lift sign t.1 t.2.1 t.2.2)
            lsPlusStepsValid (cnfToQMLAxioms cnf) p s1 = true ∧ s1 ≠ [] ∧ s1.length ≤ 2 ∧
              ((lsPlusRun p s1).getD (p.length + s1.length - 1) (.zero n)).poly.Equiv
                ((LSPlusAtom.lift sign t.1 t.2.1 t.2.2).poly (prevLS.map LSPlusDAGLine.ineq)) ∧
              ((lsPlusRun p s1).getD (p.length + s1.length - 1) (.zero n)).degBound ≤ 2 ∧
              ((lsPlusRun p s1).getD (p.length + s1.length - 1) (.zero n)).round ≤ maxR := by
          intro sign t ht0 hti hr1
          have hpv := hinv t.2.2 hti
          have hpg : p.getD (idxMap.getD t.2.2 0) (.zero n) = prev.getD (idxMap.getD t.2.2 0) (.zero n) :=
            hp_agr _ hpv.1
          have hlen1 : (p ++ [(LSPlusStep.liftLit ⟨t.2.1, sign⟩ (idxMap.getD t.2.2 0)).evalLine p]).length =
              p.length + 1 := by simp
          have hidx_s1 : p.length + (LSPlusAtom.compile idxMap p.length (.lift sign t.1 t.2.1 t.2.2)).length - 1 =
              p.length + 1 := by simp [LSPlusAtom.compile]
          have hget2 : (lsPlusRun p (LSPlusAtom.compile idxMap p.length (.lift sign t.1 t.2.1 t.2.2))).getD
              (p.length + 1) (.zero n) =
              (LSPlusStep.scale t.1 p.length).evalLine
                (p ++ [(LSPlusStep.liftLit ⟨t.2.1, sign⟩ (idxMap.getD t.2.2 0)).evalLine p]) := by
            dsimp only [LSPlusAtom.compile, lsPlusRun]; exact getD_append_two p _ _ _
          have hv1 : lsPlusStepsValid (cnfToQMLAxioms cnf) p
              (LSPlusAtom.compile idxMap p.length (.lift sign t.1 t.2.1 t.2.2)) = true := by
            simp only [LSPlusAtom.compile, lsPlusStepsValid, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq, Bool.and_true]
            refine ⟨⟨by omega, by rw [hpg]; exact hpv.2.2.1⟩, ⟨by rw [hlen1]; omega, ht0⟩⟩
          refine ⟨hv1, List.cons_ne_nil _ _, by simp [LSPlusAtom.compile], ?_, ?_, ?_⟩
          · rw [hidx_s1, hget2]; dsimp only [LSPlusStep.evalLine]
            rw [getD_append_one p _ _, hpg, LSPlusAtom.poly, hmap_get t.2.2 hti]
            exact (QMLPoly.compress_equiv _).trans (QMLPoly.equiv_scale t.1
              ((QMLPoly.compress_equiv _).trans (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hpv.2.1)))
          · rw [hidx_s1, hget2]; simp [LSPlusStep.evalLine]
          · rw [hidx_s1, hget2]; dsimp only [LSPlusStep.evalLine]
            rw [getD_append_one p _ _, hpg]
            change (prev.getD (idxMap.getD t.2.2 0) (.zero n)).round + 1 ≤ maxR
            have := hpv.2.2.2; omega
        rcases hat with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · obtain ⟨ht0, hti⟩ := hlin t ht
          have hpv := hinv t.2 hti
          have hr1 : (prevLS.getD t.2 (.zero n)).round ≤ maxR :=
            le_trans (maxTermRound_le Prod.snd 0 prevLS lin ht) (le_trans (le_max_left _ _) (le_max_left _ _))
          have hpg : p.getD (idxMap.getD t.2 0) (.zero n) = prev.getD (idxMap.getD t.2 0) (.zero n) :=
            hp_agr _ hpv.1
          have hget1 : (lsPlusRun p (LSPlusAtom.compile idxMap p.length (.scale (n := n) t.1 t.2))).getD
              (p.length + (LSPlusAtom.compile (n := n) idxMap p.length (.scale t.1 t.2)).length - 1) (.zero n) =
              (LSPlusStep.scale t.1 (idxMap.getD t.2 0)).evalLine p := by
            simp only [LSPlusAtom.compile, List.length_singleton, Nat.add_sub_cancel, lsPlusRun]
            exact getD_append_one p _ _
          have hv1 : lsPlusStepsValid (cnfToQMLAxioms cnf) p
              (LSPlusAtom.compile (n := n) idxMap p.length (.scale t.1 t.2)) = true := by
            simp only [LSPlusAtom.compile, lsPlusStepsValid, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq, Bool.and_true]
            exact ⟨by omega, ht0⟩
          refine ⟨hv1, List.cons_ne_nil _ _, by simp [LSPlusAtom.compile], ?_, ?_, ?_⟩
          · rw [hget1]; dsimp only [LSPlusStep.evalLine]
            rw [hpg, LSPlusAtom.poly, hmap_get t.2 hti]
            exact (QMLPoly.compress_equiv _).trans (QMLPoly.equiv_scale t.1 hpv.2.1)
          · rw [hget1]; dsimp only [LSPlusStep.evalLine]; rw [hpg]; exact le_trans hpv.2.2.1 (by omega)
          · rw [hget1]; dsimp only [LSPlusStep.evalLine]; rw [hpg]; exact le_trans hpv.2.2.2 hr1
        · obtain ⟨ht0, hti⟩ := hlp t ht
          exact hlift true t ht0 hti (le_trans (maxTermRound_le (fun x => x.2.2) 1 prevLS lp ht)
            (le_trans (le_max_right _ _) (le_max_left _ _)))
        · obtain ⟨ht0, hti⟩ := hln t ht
          exact hlift false t ht0 hti (le_trans (maxTermRound_le (fun x => x.2.2) 1 prevLS ln ht)
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        · have hsqne : sq.isEmpty = false := by cases sq with | nil => cases ht | cons _ _ => rfl
          have h1R : 1 ≤ maxR := by
            dsimp only [maxR, LSPlusDAGStep.evalLine]; rw [hsqne]
            exact le_trans (by simp) (le_trans (le_max_right _ _) (le_max_right _ _))
          refine ⟨by simp [LSPlusAtom.compile, lsPlusStepsValid, LSPlusStep.isValid, hsq t ht,
            AffineForm.toQMLPoly_maxDeg_le], List.cons_ne_nil _ _, by simp [LSPlusAtom.compile], ?_, ?_, ?_⟩
          · simp only [LSPlusAtom.compile, List.length_singleton, Nat.add_sub_cancel, lsPlusRun,
              LSPlusStep.evalLine, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, LSPlusAtom.poly]
            exact (QMLPoly.compress_equiv _).trans (QMLPoly.equiv_scale t.1 (sqCutMod01_equiv t.2).symm)
          · simp [LSPlusAtom.compile, lsPlusRun, LSPlusStep.evalLine, List.getD_eq_getElem?_getD]
          · simp [LSPlusAtom.compile, lsPlusRun, LSPlusStep.evalLine, List.getD_eq_getElem?_getD, h1R]
      dsimp only [compileLSDAGStep]
      let r := lsPlusAddChain (LSPlusAtom.compile idxMap) atoms prev.length zeroIdx
      have hproj_eq : ((lsPlusRun prev r.1).getD r.2 (.zero n)).poly.Equiv target.toQMLPoly :=
        hchain.2.2.2.1.trans ((atomsFoldPoly_equiv_combinePoly _ _ _ _ _).trans heqv)
      have hprojv : (LSPlusStep.projectLinear (n := n) r.2).isValid (cnfToQMLAxioms cnf)
          (lsPlusRun prev r.1) = true := by
        simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [lsPlusRun_length]; exact hchain.2.2.1, qmlSemDeg_le_one_of_equiv_qlineq target hproj_eq⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lsPlusStepsValid_append_snoc, hchain.1, Bool.true_and]; exact hprojv
      · rw [List.length_append, List.length_singleton]
        have hl := hchain.2.1
        have hlen_at : atoms.length = lin.length + lp.length + ln.length + sq.length := by
          simp [atoms, combineToAtoms, List.length_append, List.length_map, Nat.add_assoc]
        dsimp only [LSPlusDAGStep.wireCost, r, atoms] at hl ⊢; rw [hlen_at] at hl; omega
      · rw [List.length_append, List.length_singleton]; omega
      · rw [lsPlusRun_append_snoc_getD]
        dsimp only [LSPlusStep.evalLine, LSPlusDAGStep.evalLine]
        exact (QMLPoly.compress_equiv _).trans hproj_eq
      · rw [lsPlusRun_append_snoc_getD]; simp [LSPlusStep.evalLine]
      · rw [lsPlusRun_append_snoc_getD]; dsimp only [LSPlusStep.evalLine]; exact hchain.2.2.2.2.2

private def compileLSDAGSteps {n : Nat} :
    List (LSPlusDAGLine n) → List Nat → Nat → Nat → List (LSPlusDAGStep n) →
    List (LSPlusStep n) × List Nat
  | _prevLS, idxMap, _baseIdx, _zeroIdx, [] => ([], idxMap)
  | prevLS, idxMap, baseIdx, zeroIdx, s :: ss =>
      let r1 := compileLSDAGStep idxMap baseIdx zeroIdx s
      let r2 := compileLSDAGSteps (prevLS ++ [s.evalLine prevLS]) (idxMap ++ [r1.2])
        (baseIdx + r1.1.length) zeroIdx ss
      (r1.1 ++ r2.1, r2.2)

private theorem compileLSDAGSteps_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (LSPlusDAGStep n)) (prevLS : List (LSPlusDAGLine n))
      (idxMap : List Nat) (prev : List (LSPlusLine n)) (zeroIdx : Nat),
      lsPlusDAGStepsValid cnf prevLS ss = true →
      idxMap.length = prevLS.length →
      zeroIdx < prev.length →
      (prev.getD zeroIdx (.zero n)).poly.Equiv (QMLPoly.zero n) →
      (prev.getD zeroIdx (.zero n)).degBound ≤ 1 →
      (prev.getD zeroIdx (.zero n)).round = 0 →
      (∀ i < prevLS.length, idxMap.getD i 0 < prev.length ∧
        ((prev.getD (idxMap.getD i 0) (.zero n)).poly.Equiv
          (prevLS.getD i (.zero n)).ineq.toQMLPoly) ∧
        (prev.getD (idxMap.getD i 0) (.zero n)).degBound ≤ 1 ∧
        (prev.getD (idxMap.getD i 0) (.zero n)).round ≤ (prevLS.getD i (.zero n)).round) →
      let res := compileLSDAGSteps prevLS idxMap prev.length zeroIdx ss
      lsPlusStepsValid (cnfToQMLAxioms cnf) prev res.1 = true ∧
      res.1.length ≤ 4 * (ss.map LSPlusDAGStep.wireCost).sum ∧
      res.2.length = prevLS.length + ss.length ∧
      (∀ i < prevLS.length + ss.length, res.2.getD i 0 < prev.length + res.1.length ∧
        ((lsPlusRun prev res.1).getD (res.2.getD i 0) (.zero n)).poly.Equiv
          ((lsPlusDAGRun prevLS ss).getD i (.zero n)).ineq.toQMLPoly ∧
        ((lsPlusRun prev res.1).getD (res.2.getD i 0) (.zero n)).degBound ≤ 1 ∧
        ((lsPlusRun prev res.1).getD (res.2.getD i 0) (.zero n)).round ≤
          ((lsPlusDAGRun prevLS ss).getD i (.zero n)).round) := by
  intro ss
  induction ss with
  | nil =>
      intro prevLS idxMap prev zeroIdx _ hlen _ _ _ _ hinv
      refine ⟨rfl, Nat.zero_le _, by simp [compileLSDAGSteps, hlen], fun i hi => ?_⟩
      rw [List.length_nil, Nat.add_zero] at hi; exact hinv i hi
  | cons s rest ih =>
      intro prevLS idxMap prev zeroIdx hv hlen hz hzp hzd hzr hinv
      simp only [lsPlusDAGStepsValid, Bool.and_eq_true] at hv
      have h1 := compileLSDAGStep_spec cnf prevLS idxMap prev zeroIdx s hv.1 hz hzp hzd hzr hinv
      let r1 := compileLSDAGStep idxMap prev.length zeroIdx s
      let prev1 := lsPlusRun prev r1.1
      let prevLS1 := prevLS ++ [s.evalLine prevLS]
      have hp1len : prev1.length = prev.length + r1.1.length := lsPlusRun_length prev r1.1
      have hinv1 : ∀ i < prevLS1.length, (idxMap ++ [r1.2]).getD i 0 < prev1.length ∧
          ((prev1.getD ((idxMap ++ [r1.2]).getD i 0) (.zero n)).poly.Equiv
            (prevLS1.getD i (.zero n)).ineq.toQMLPoly) ∧
          (prev1.getD ((idxMap ++ [r1.2]).getD i 0) (.zero n)).degBound ≤ 1 ∧
          (prev1.getD ((idxMap ++ [r1.2]).getD i 0) (.zero n)).round ≤
            (prevLS1.getD i (.zero n)).round := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevLS.length
        · have hp1_i : (prevLS ++ [s.evalLine prevLS]).getD i (.zero n) = prevLS.getD i (.zero n) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          have him_i : (idxMap ++ [r1.2]).getD i 0 = idxMap.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          dsimp only [prevLS1]
          rw [him_i, hp1_i]
          obtain ⟨hltp, hp, hd, hr⟩ := hinv i hlt
          refine ⟨by rw [hp1len]; omega, ?_⟩
          have hp_get : prev1.getD (idxMap.getD i 0) (.zero n) = prev.getD (idxMap.getD i 0) (.zero n) :=
            lsPlusRun_prefix_getD prev r1.1 hltp
          rw [hp_get]; exact ⟨hp, hd, hr⟩
        · have heq : i = prevLS.length := by omega
          subst heq
          have hm1 : (idxMap ++ [r1.2]).getD prevLS.length 0 = r1.2 := by
            simp [List.getD_eq_getElem?_getD, hlen]
          have hm2 : prevLS1.getD prevLS.length (.zero n) = s.evalLine prevLS := by
            simp [prevLS1, List.getD_eq_getElem?_getD]
          rw [hm1, hm2]
          exact ⟨by rw [hp1len]; exact h1.2.2.1, h1.2.2.2⟩
      have hz1 : (prev1.getD zeroIdx (.zero n)) = prev.getD zeroIdx (.zero n) :=
        lsPlusRun_prefix_getD prev r1.1 hz
      have hih := ih (prevLS ++ [s.evalLine prevLS]) (idxMap ++ [r1.2]) prev1 zeroIdx hv.2
        (by simp [hlen]) (by rw [hp1len]; omega) (by rw [hz1]; exact hzp)
        (by rw [hz1]; exact hzd) (by rw [hz1]; exact hzr) hinv1
      rw [hp1len] at hih
      dsimp only [compileLSDAGSteps]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [lsPlusStepsValid_append, h1.1, hih.1]; rfl
      · simp only [List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
        have h1w := h1.2.1; have hihw := hih.2.1; dsimp only [r1] at h1w hihw; omega
      · rw [hih.2.2.1, List.length_append, List.length_singleton, List.length_cons]; omega
      · intro i hi
        rw [List.length_cons] at hi
        have hi' : i < (prevLS ++ [s.evalLine prevLS]).length + rest.length := by simp; omega
        obtain ⟨hli, hpe, hde, hre⟩ := hih.2.2.2 i hi'
        rw [lsPlusRun_append, List.length_append]
        exact ⟨by dsimp only [r1] at hli ⊢; omega, hpe, hde, hre⟩

private theorem lsPlusDAGInit_spec {n : Nat} (cnf : CNF n) :
    let init : List (LSPlusStep n) := [.axiomOne, .scale 0 0]
    let p0 := lsPlusRun [] init
    p0.length = 2 ∧ lsPlusStepsValid (cnfToQMLAxioms cnf) [] init = true ∧
      1 < p0.length ∧ (p0.getD 1 (.zero n)).poly.Equiv (QMLPoly.zero n) ∧
      (p0.getD 1 (.zero n)).degBound ≤ 1 ∧ (p0.getD 1 (.zero n)).round = 0 := by
  refine ⟨by simp [lsPlusRun], by simp [lsPlusStepsValid, LSPlusStep.isValid],
    by simp [lsPlusRun], ?_, by simp [lsPlusRun, LSPlusStep.evalLine],
    by simp [lsPlusRun, LSPlusStep.evalLine]⟩
  dsimp only [lsPlusRun, LSPlusStep.evalLine]
  simp only [List.nil_append, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  exact (QMLPoly.compress_equiv _).trans (qmlPoly_equiv_of_forall_eval fun a => by
    simp [QMLPoly.evalQ_scale, QMLPoly.evalQ_zero])

/-- **Linear Compilation `LSPlusDAGProof → LSPlusCNFProof`:**
Every semidefinite `LS₊` DAG refutation compiles into a dynamic `LSPlusCNFProof` in linear size
`≤ 4 * π.wireSize + 3` while preserving round complexity (`rounds ≤ π.rounds`). -/
def lsPlusDAG_to_lsPlusCNF {n : Nat} {cnf : CNF n} (π : LSPlusDAGProof cnf) :
    LSPlusCNFProof cnf :=
  let init : List (LSPlusStep n) := [.axiomOne, .scale 0 0]
  let p0 := lsPlusRun [] init
  have hi := lsPlusDAGInit_spec cnf
  let compiled := compileLSDAGSteps [] [] 2 1 π.steps
  have hsp : lsPlusStepsValid (cnfToQMLAxioms cnf) p0 compiled.1 = true ∧
      compiled.1.length ≤ 4 * (π.steps.map LSPlusDAGStep.wireCost).sum ∧
      compiled.2.length = ([] : List (LSPlusDAGLine n)).length + π.steps.length ∧
      (∀ i < ([] : List (LSPlusDAGLine n)).length + π.steps.length,
        compiled.2.getD i 0 < 2 + compiled.1.length ∧
        ((lsPlusRun p0 compiled.1).getD (compiled.2.getD i 0) (.zero n)).poly.Equiv
          ((lsPlusDAGRun [] π.steps).getD i (.zero n)).ineq.toQMLPoly ∧
        ((lsPlusRun p0 compiled.1).getD (compiled.2.getD i 0) (.zero n)).degBound ≤ 1 ∧
        ((lsPlusRun p0 compiled.1).getD (compiled.2.getD i 0) (.zero n)).round ≤
          ((lsPlusDAGRun [] π.steps).getD i (.zero n)).round) := by
    have h0 := compileLSDAGSteps_spec cnf π.steps [] [] p0 1 π.valid rfl hi.2.2.1 hi.2.2.2.1
      hi.2.2.2.2.1 hi.2.2.2.2.2 (fun _ h => False.elim (Nat.not_lt_zero _ h))
    rw [hi.1] at h0; exact h0
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := hsp.2.2.2 (π.steps.length - 1) (by omega)
  let lastLine := (lsPlusDAGRun [] π.steps).getD (π.steps.length - 1) (.zero n)
  have hcon := π.last_contra
  have hd_pos : 0 < lastLine.ineq.rhs := by
    simp only [QLineq.isContradiction, Bool.and_eq_true, decide_eq_true_eq] at hcon
    exact hcon.2
  have hcon_eq : lastLine.ineq.toQMLPoly.Equiv (QMLPoly.const n (-lastLine.ineq.rhs)) := by
    have hcon' := π.last_contra
    simp only [QLineq.isContradiction, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hcon'
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QLineq.toQMLPoly_evalQ, QMLPoly.evalQ_const]
    dsimp only [lastLine, QLineq.evalBool]
    rw [qSum_zero_of_all fun v _ => by
      have hv := hcon'.1 v (List.mem_finRange v)
      simp only [List.getD_eq_getElem?_getD] at hv
      cases a v <;> simp [hv], zero_sub]
  let finIdx := compiled.2.getD (π.steps.length - 1) 0
  let stepsAll := init ++ compiled.1 ++ [.scale 1 finIdx]
  have hfin_lt : finIdx < (lsPlusRun [] (init ++ compiled.1)).length := by
    rw [lsPlusRun_append, lsPlusRun_length, show (lsPlusRun [] init).length = 2 from hi.1]
    exact hlast.1
  have hs_last : (lsPlusRun [] (init ++ compiled.1)).getD finIdx (.zero n) =
      (lsPlusRun p0 compiled.1).getD finIdx (.zero n) := by rw [lsPlusRun_append]
  { denom := lastLine.ineq.rhs
    denom_pos := hd_pos
    steps := stepsAll
    valid := by
      dsimp only [stepsAll]
      rw [lsPlusStepsValid_append_snoc, lsPlusStepsValid_append, hi.2.1, Bool.true_and]
      have hc : lsPlusStepsValid (cnfToQMLAxioms cnf) (lsPlusRun [] init) compiled.1 = true := hsp.1
      rw [hc, Bool.true_and]
      simp [LSPlusStep.isValid, hfin_lt]
    nonempty := by simp [stepsAll]
    last_refutes := by
      rw [QMLPoly.equivBool_eq_true_iff]
      dsimp only [stepsAll]
      have hlen : (init ++ compiled.1 ++ [LSPlusStep.scale 1 finIdx]).length - 1 =
          ([] : List (LSPlusLine n)).length + (init ++ compiled.1).length := by simp
      rw [hlen, lsPlusRun_append_snoc_getD]
      dsimp only [LSPlusStep.evalLine]
      rw [hs_last]
      refine (QMLPoly.compress_equiv _).trans ?_
      refine (QMLPoly.equiv_scale 1 (hlast.2.1.trans hcon_eq)).trans ?_
      exact qmlPoly_equiv_of_forall_eval fun a => by simp [QMLPoly.evalQ_scale] }

/-- Size and round bounds of `lsPlusDAG_to_lsPlusCNF`. -/
theorem lsPlusDAG_to_lsPlusCNF_bounds {n : Nat} {cnf : CNF n} (π : LSPlusDAGProof cnf) :
    (lsPlusDAG_to_lsPlusCNF π).size ≤ 4 * π.wireSize + 3 ∧
    (lsPlusDAG_to_lsPlusCNF π).rounds ≤ π.rounds := by
  dsimp only [lsPlusDAG_to_lsPlusCNF, LSPlusProof.size, LSPlusProof.rounds, LSPlusDAGProof.wireSize]
  have hi := lsPlusDAGInit_spec cnf
  have hsp := compileLSDAGSteps_spec cnf π.steps [] [] (lsPlusRun [] [.axiomOne, .scale 0 0]) 1
    π.valid rfl hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  rw [hi.1] at hsp
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := hsp.2.2.2 (π.steps.length - 1) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have := hsp.2.1; omega
  · have hlen : ([LSPlusStep.axiomOne, LSPlusStep.scale 0 0] ++
        (compileLSDAGSteps [] [] 2 1 π.steps).1 ++
        [LSPlusStep.scale 1 ((compileLSDAGSteps [] [] 2 1 π.steps).2.getD (π.steps.length - 1) 0)]).length - 1 =
        ([] : List (LSPlusLine n)).length + ([LSPlusStep.axiomOne, LSPlusStep.scale 0 0] ++
          (compileLSDAGSteps [] [] 2 1 π.steps).1).length := by simp
    rw [hlen, lsPlusRun_append_snoc_getD]
    dsimp only [LSPlusStep.evalLine]
    rw [lsPlusRun_append]
    exact hlast.2.2.2

/-! ## Section 5: Explicit `1`-Round `O(n³)` `LS₊` DAG PHP Refutation & Hierarchy Synthesis -/

private theorem lsPlusDAGStepsValid_append_singleton {n : Nat} (cnf : CNF n)
    (prev : List (LSPlusDAGLine n)) (ss : List (LSPlusDAGStep n)) (s : LSPlusDAGStep n) :
    lsPlusDAGStepsValid cnf prev (ss ++ [s]) =
      (lsPlusDAGStepsValid cnf prev ss && s.isValid cnf (lsPlusDAGRun prev ss)) := by
  rw [lsPlusDAGStepsValid_append]; simp [lsPlusDAGStepsValid]

private theorem qSum_comm_list {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    qSum xs (fun x => qSum ys (fun y => f x y)) = qSum ys (fun y => qSum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [qSum_zero_of_all]
  | cons x rest ih =>
      rw [qSum_cons, ih, ← qSum_add]
      exact qSum_congr fun y _ => (qSum_cons x rest (fun z => f z y)).symm

private theorem qSum_const_len {α : Type} (xs : List α) (c : ℚ) :
    qSum xs (fun _ => c) = (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons _ rest ih => rw [qSum_cons, List.length_cons, ih]; push_cast; ring

private theorem decodePhpVar_phpVar {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have heq := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j))
  exact Prod.ext heq.1 heq.2

private theorem qSum_phpHole_eq {n : Nat} (j : Fin n) (f : Fin ((n + 1) * n) → ℚ) :
    qSum (List.finRange ((n + 1) * n)) (fun a => if (decodePhpVar n a).2 = j then f a else 0) =
      qSum (List.finRange (n + 1)) (fun i => f (phpVar n i j)) := by
  have hsplit : ∀ a : Fin ((n + 1) * n),
      (if (decodePhpVar n a).2 = j then f a else 0) =
        qSum (List.finRange (n + 1)) (fun i => if i = (decodePhpVar n a).1 ∧
          (decodePhpVar n a).2 = j then f a else 0) := by
    intro a
    by_cases hj : (decodePhpVar n a).2 = j
    · simp only [hj, ↓reduceIte, and_true]
      exact (qSum_ite_eq_of_nodup (List.nodup_finRange (n + 1))
        (List.mem_finRange (decodePhpVar n a).1) (fun _ => f a)).symm
    · simp only [hj, ↓reduceIte, and_false]
      exact (qSum_zero_of_all fun _ _ => rfl).symm
  rw [qSum_congr fun a _ => hsplit a, qSum_comm_list]
  refine qSum_congr fun i _ => ?_
  have hiff : ∀ a : Fin ((n + 1) * n),
      (i = (decodePhpVar n a).1 ∧ (decodePhpVar n a).2 = j) ↔ a = phpVar n i j := by
    intro a; constructor
    · rintro ⟨hi, hj⟩; rw [← phpVar_decodePhpVar n a, ← hi, hj]
    · intro ha; subst ha; simp [decodePhpVar_phpVar i j]
  rw [qSum_congr fun a _ => if_congr (hiff a) rfl rfl]
  exact qSum_ite_eq_of_nodup (List.nodup_finRange ((n + 1) * n)) (List.mem_finRange (phpVar n i j)) _

private theorem qSum_sq_eq_pairs {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f * qSum xs f =
      qSum xs (fun x => f x * f x) + 2 * qSum (listOrderedPairs xs) (fun p => f p.1 * f p.2) := by
  have hmap : ∀ (x : α) (ys : List α),
      qSum (ys.map fun y => (x, y)) (fun p => f p.1 * f p.2) = f x * qSum ys f := by
    intro x ys; induction ys with
    | nil => simp [qSum_nil]
    | cons y rest ih => rw [List.map_cons, qSum_cons, qSum_cons, ih]; ring
  induction xs with
  | nil => simp [listOrderedPairs, qSum_nil]
  | cons x rest ih =>
      calc qSum (x :: rest) f * qSum (x :: rest) f
          = f x * f x + 2 * (f x * qSum rest f) + qSum rest f * qSum rest f := by rw [qSum_cons]; ring
        _ = _ := by rw [ih, listOrderedPairs, qSum_cons, qSum_append, hmap]; ring

private def phpHoleTarget (n : Nat) (j : Fin n) : QLineq ((n + 1) * n) where
  coeffs := fun v => if (decodePhpVar n v).2 = j then -1 else 0
  rhs := -1

private def phpHoleDiffForm (n : Nat) (j : Fin n) : AffineForm ((n + 1) * n) where
  const := -1
  coeff := fun v => if (decodePhpVar n v).2 = j then 1 else 0

private theorem phpHoleTarget_evalQ {n : Nat} (j : Fin n) (a : Assignment ((n + 1) * n)) :
    (phpHoleTarget n j).toQMLPoly.evalQ a =
      1 - qSum (List.finRange (n + 1)) fun i => if a (phpVar n i j) then 1 else 0 := by
  rw [QLineq.toQMLPoly_evalQ]
  dsimp only [QLineq.evalBool, phpHoleTarget]
  have hc : qSum (List.finRange ((n + 1) * n))
      (fun v => if a v = true then if (decodePhpVar n v).2 = j then (-1 : ℚ) else 0 else 0) =
      qSum (List.finRange ((n + 1) * n))
        (fun v => if (decodePhpVar n v).2 = j then (if a v = true then (-1 : ℚ) else 0) else 0) :=
    qSum_congr fun v _ => by cases a v <;> simp
  rw [hc, qSum_phpHole_eq]
  have hneg : qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) = true then (-1 : ℚ) else 0) =
      -(qSum (List.finRange (n + 1)) fun i => if a (phpVar n i j) then 1 else 0) := by
    induction (List.finRange (n + 1)) with
    | nil => simp [qSum_nil]
    | cons i rest ih =>
        rw [qSum_cons, qSum_cons, ih]
        cases a (phpVar n i j) with
        | false => simp
        | true => simp; ring
  rw [hneg]; ring

private theorem phpHoleDiffForm_evalQ {n : Nat} (j : Fin n) (a : Assignment ((n + 1) * n)) :
    (phpHoleDiffForm n j).evalQ a =
      qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) - 1 := by
  dsimp only [phpHoleDiffForm, AffineForm.evalQ]
  rw [← qSum_eq_ratSum, qSum_congr (xs := List.finRange ((n + 1) * n))
    (g := fun v => if (decodePhpVar n v).2 = j then (if a v then (1 : ℚ) else 0) else 0)
    fun v _ => by cases a v <;> simp, qSum_phpHole_eq]
  ring

private theorem phpInjClause_evalQ {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (a : Assignment ((n + 1) * n)) :
    (QLineq.ofClause (phpInjectivityClause n i₁ i₂ j)).toQMLPoly.evalQ a =
      1 - (if a (phpVar n i₁ j) then 1 else 0) - (if a (phpVar n i₂ j) then 1 else 0) := by
  rw [QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv _), QMLPoly.ofClause,
    QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  dsimp only [phpInjectivityClause]
  rw [intSum_cons, intSum_cons, intSum_nil]
  cases h1 : a (phpVar n i₁ j) <;> cases h2 : a (phpVar n i₂ j) <;> simp [Lit.eval, h1, h2]

private theorem phpTotClause_evalQ {n : Nat} (i : Fin (n + 1)) (a : Assignment ((n + 1) * n)) :
    (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a =
      qSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0) - 1 := by
  rw [QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv _), QMLPoly.ofClause,
    QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  dsimp only [phpTotalityClause]
  have hint : ∀ xs : List (Fin n),
      ((intSum (xs.map fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)))
          (fun l => if l.eval a then 1 else 0) : Int) : ℚ) =
        qSum xs fun j => if a (phpVar n i j) then 1 else 0 := by
    intro xs; induction xs with
    | nil => simp [intSum_nil, qSum_nil]
    | cons j rest ih =>
        rw [List.map_cons, intSum_cons, Int.cast_add, ih, qSum_cons]
        cases h : a (phpVar n i j) <;> simp [Lit.eval, h]
  rw [Int.cast_sub, hint]; norm_num

private def phpHoleAxiomSteps (n : Nat) (j : Fin n)
    (ps : List (Fin (n + 1) × Fin (n + 1))) : List (LSPlusDAGStep ((n + 1) * n)) :=
  ps.map fun p => .axiomClause (phpInjectivityClause n p.1 p.2 j)

private def phpHolePairLiftTerms (n : Nat) (j : Fin n) :
    Nat → List (Fin (n + 1) × Fin (n + 1)) → List (ℚ × Fin ((n + 1) * n) × Nat)
  | _, [] => []
  | idx, p :: ps => (2, phpVar n p.1 j, idx) :: phpHolePairLiftTerms n j (idx + 1) ps

private theorem map_getD_eq_of_lt {α β : Type} (f : α → β) (xs : List α) (d : β) (d0 : α)
    {i : Nat} (hi : i < xs.length) :
    (xs.map f).getD i d = f (xs.getD i d0) := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem phpHoleAxiomSteps_spec (n : Nat) (j : Fin n) :
    ∀ (ps : List (Fin (n + 1) × Fin (n + 1))),
      (∀ p ∈ ps, p.1.val < p.2.val) →
      ∀ (prev : List (LSPlusDAGLine ((n + 1) * n))),
        lsPlusDAGStepsValid (phpCNF n) prev (phpHoleAxiomSteps n j ps) = true ∧
        (∀ t ∈ phpHolePairLiftTerms n j prev.length ps,
          0 ≤ t.1 ∧ t.2.2 < prev.length + ps.length ∧
          ((lsPlusDAGRun prev (phpHoleAxiomSteps n j ps)).getD t.2.2 (.zero _)).round = 0) ∧
        (∀ a : Assignment ((n + 1) * n),
          (liftTermsPoly ((lsPlusDAGRun prev (phpHoleAxiomSteps n j ps)).map LSPlusDAGLine.ineq)
            true (phpHolePairLiftTerms n j prev.length ps)).evalQ a =
            -2 * qSum ps fun p =>
              (if a (phpVar n p.1 j) then 1 else 0) * (if a (phpVar n p.2 j) then 1 else 0)) := by
  intro ps hps
  induction ps with
  | nil =>
      intro prev
      refine ⟨rfl, (fun _ h => by cases h), fun a => ?_⟩
      simp [phpHolePairLiftTerms, liftTermsPoly, QMLPoly.evalQ_zero, qSum_nil]
  | cons p rest ih =>
      intro prev
      have hp_lt : p.1.val < p.2.val := hps p List.mem_cons_self
      let step0 : LSPlusDAGStep ((n + 1) * n) := .axiomClause (phpInjectivityClause n p.1 p.2 j)
      let prev1 := prev ++ [step0.evalLine prev]
      have hmem0 : phpInjectivityClause n p.1 p.2 j ∈ phpCNF n :=
        phpInjectivityClause_mem_phpCNF hp_lt j
      have hv0 : step0.isValid (phpCNF n) prev = true := decide_eq_true hmem0
      have hih := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) prev1
      have hp1len : prev1.length = prev.length + 1 := by
        simp only [prev1, List.length_append, List.length_singleton]
      have hget0 : (lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).getD prev.length (.zero _) =
          step0.evalLine prev := by
        rw [lsPlusDAGRun_prefix_getD prev1 _ (by rw [hp1len]; omega)]
        exact getD_append_one prev (step0.evalLine prev) (.zero _)
      have hev : ∀ a : Assignment ((n + 1) * n),
          (QMLPoly.ofLit ⟨phpVar n p.1 j, true⟩).evalQ a *
            (((lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).map LSPlusDAGLine.ineq).getD
              prev.length (QLineq.zero _)).toQMLPoly.evalQ a * 2 =
            -2 * ((if a (phpVar n p.1 j) then (1 : ℚ) else 0) *
              (if a (phpVar n p.2 j) then 1 else 0)) := by
        intro a
        have hlt1 : prev.length < (lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).length := by
          rw [lsPlusDAGRun_length, hp1len]; omega
        rw [map_getD_eq_of_lt _ _ (QLineq.zero _) (LSPlusDAGLine.zero _) hlt1, hget0]
        dsimp only [step0, LSPlusDAGStep.evalLine]
        rw [phpInjClause_evalQ, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        cases h1 : a (phpVar n p.1 j) with
        | false => simp [Lit.eval, h1]
        | true => cases a (phpVar n p.2 j) <;> simp [Lit.eval, h1]
      refine ⟨?_, ?_, ?_⟩
      · rw [phpHoleAxiomSteps, List.map_cons, lsPlusDAGStepsValid]
        have hv0' : LSPlusDAGStep.isValid (phpCNF n) prev
            (.axiomClause (phpInjectivityClause n p.1 p.2 j)) = true := hv0
        rw [hv0', Bool.true_and]
        exact hih.1
      · intro t ht
        dsimp only [phpHolePairLiftTerms] at ht
        rcases List.mem_cons.mp ht with rfl | ht_rest
        · refine ⟨by norm_num, by dsimp only; rw [List.length_cons]; omega, ?_⟩
          change ((lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).getD prev.length (.zero _)).round = 0
          rw [hget0]; rfl
        · rw [hp1len] at hih
          obtain ⟨ht1, ht2, ht3⟩ := hih.2.1 t ht_rest
          refine ⟨ht1, by rw [List.length_cons]; omega, ?_⟩
          change ((lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).getD t.2.2 (.zero _)).round = 0
          exact ht3
      · intro a
        dsimp only [phpHolePairLiftTerms, liftTermsPoly, List.foldr_cons]
        have htail := hih.2.2 a; rw [hp1len] at htail
        change ((QMLPoly.ofLit ⟨phpVar n p.1 j, true⟩).mul
            (((lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).map LSPlusDAGLine.ineq).getD
              prev.length (QLineq.zero _)).toQMLPoly |>.scale 2 |>.add
            (liftTermsPoly ((lsPlusDAGRun prev1 (phpHoleAxiomSteps n j rest)).map LSPlusDAGLine.ineq)
              true (phpHolePairLiftTerms n j (prev.length + 1) rest))).evalQ a = _
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, mul_comm (2 : ℚ),
          hev a, htail, qSum_cons]
        ring

private def phpHoleLSPlusSteps (n : Nat) (j : Fin n) (baseIdx : Nat) :
    List (LSPlusDAGStep ((n + 1) * n)) × Nat :=
  let pairs := listOrderedPairs (List.finRange (n + 1))
  let axioms := phpHoleAxiomSteps n j pairs
  let lp := phpHolePairLiftTerms n j baseIdx pairs
  let comb := LSPlusDAGStep.combine [] lp [] [(1, phpHoleDiffForm n j)] (phpHoleTarget n j)
  (axioms ++ [comb], baseIdx + pairs.length)

private theorem phpHoleLSPlusSteps_spec (n : Nat) (j : Fin n)
    (prev : List (LSPlusDAGLine ((n + 1) * n))) :
    let r := phpHoleLSPlusSteps n j prev.length
    lsPlusDAGStepsValid (phpCNF n) prev r.1 = true ∧
    r.1.length ≤ (n + 1) ^ 2 + 1 ∧
    (r.1.map LSPlusDAGStep.wireCost).sum ≤ 2 * (n + 1) ^ 2 + 2 ∧
    r.2 < prev.length + r.1.length ∧
    ((lsPlusDAGRun prev r.1).getD r.2 (.zero _)).ineq = phpHoleTarget n j ∧
    ((lsPlusDAGRun prev r.1).getD r.2 (.zero _)).round ≤ 1 := by
  let pairs := listOrderedPairs (List.finRange (n + 1))
  have hpairs : ∀ p ∈ pairs, p.1.val < p.2.val :=
    fun p hp => mem_listOrderedPairs_of_pairwise (pairwise_lt_finRange (n + 1)) hp
  have hplen : pairs.length ≤ (n + 1) ^ 2 := by
    have h := listOrderedPairs_length_le (List.finRange (n + 1))
    rw [List.length_finRange] at h; simpa [sq] using h
  have hax := phpHoleAxiomSteps_spec n j pairs hpairs prev
  let axSteps := phpHoleAxiomSteps n j pairs
  let lp := phpHolePairLiftTerms n j prev.length pairs
  let comb : LSPlusDAGStep ((n + 1) * n) := .combine [] lp [] [(1, phpHoleDiffForm n j)] (phpHoleTarget n j)
  let prev1 := lsPlusDAGRun prev axSteps
  have hp1len : prev1.length = prev.length + pairs.length := by
    simp [prev1, axSteps, phpHoleAxiomSteps, lsPlusDAGRun_length]
  have hcombv : comb.isValid (phpCNF n) prev1 = true := by
    simp only [comb, LSPlusDAGStep.isValid, List.all_nil, Bool.true_and, List.all_cons,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      QMLPoly.equivBool_eq_true_iff]
    refine ⟨⟨fun t ht => by
      obtain ⟨h0, hlt, _⟩ := hax.2.1 t ht
      exact ⟨h0, by rw [hp1len]; exact hlt⟩, zero_le_one⟩, ?_⟩
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    dsimp only [LSPlusDAGStep.combinePoly, sqTermsPoly, List.foldr_cons, List.foldr_nil]
    have hlin0 : (linTermsPoly (prev1.map LSPlusDAGLine.ineq) []).evalQ a = 0 := by
      simp [linTermsPoly, QMLPoly.evalQ_zero]
    have hln0 : (liftTermsPoly (prev1.map LSPlusDAGLine.ineq) false []).evalQ a = 0 := by
      simp [liftTermsPoly, QMLPoly.evalQ_zero]
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
      QMLPoly.evalQ_zero, hlin0, hln0, zero_add, zero_add, add_zero, hax.2.2 a,
      QMLPoly.evalQ_scale, one_mul, eval_sqCutMod01, phpHoleDiffForm_evalQ, phpHoleTarget_evalQ]
    have hsq01 : qSum (List.finRange (n + 1))
        (fun i => (if a (phpVar n i j) then (1 : ℚ) else 0) *
          (if a (phpVar n i j) then 1 else 0)) =
        qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) :=
      qSum_congr fun i _ => by cases a (phpVar n i j) <;> simp
    rw [show (qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then (1 : ℚ) else 0) - 1) *
        (qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) - 1) =
        qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) *
        qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) -
        2 * qSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0) + 1 by ring,
      qSum_sq_eq_pairs, hsq01]
    ring
  have hax_wire : (axSteps.map LSPlusDAGStep.wireCost).sum = pairs.length := by
    have hgen : ∀ ps : List (Fin (n + 1) × Fin (n + 1)),
        ((phpHoleAxiomSteps n j ps).map LSPlusDAGStep.wireCost).sum = ps.length := by
      intro ps; induction ps with
      | nil => rfl
      | cons _ _ ih =>
          dsimp only [phpHoleAxiomSteps]
          rw [List.map_cons, List.map_cons, List.sum_cons]
          dsimp only [LSPlusDAGStep.wireCost]
          rw [show (List.map LSPlusDAGStep.wireCost (List.map _ _)).sum = _ from ih, List.length_cons]
          omega
    exact hgen pairs
  have hlp_len : lp.length = pairs.length := by
    have hgen : ∀ (off : Nat) (ps : List (Fin (n + 1) × Fin (n + 1))),
        (phpHolePairLiftTerms n j off ps).length = ps.length := by
      intro off ps; induction ps generalizing off with
      | nil => rfl
      | cons _ _ ih => simp [phpHolePairLiftTerms, ih]
    exact hgen prev.length pairs
  have hmax_lp : maxTermRound (fun t => t.2.2) 1 prev1 lp ≤ 1 := by
    have hgen : ∀ ts : List (ℚ × Fin ((n + 1) * n) × Nat),
        (∀ t ∈ ts, t.2.2 < prev1.length ∧ (prev1.getD t.2.2 (.zero _)).round = 0) →
        maxTermRound (fun t => t.2.2) 1 prev1 ts ≤ 1 := by
      intro ts hts; induction ts with
      | nil => simp [maxTermRound]
      | cons t rest ih =>
          rw [maxTermRound, (hts t List.mem_cons_self).2]
          exact max_le (by omega) (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
    refine hgen lp fun t ht => ?_
    obtain ⟨_, hlt, hr0⟩ := hax.2.1 t ht
    exact ⟨by rw [hp1len]; exact hlt, hr0⟩
  have hcomb_get : ((lsPlusDAGRun prev (axSteps ++ [comb])).getD (prev.length + pairs.length) (.zero _)) =
      comb.evalLine prev1 := by
    have hlen_ax : axSteps.length = pairs.length := by simp [axSteps, phpHoleAxiomSteps]
    rw [← hlen_ax]
    exact lsPlusDAGRun_append_singleton_getD prev axSteps comb
  dsimp only [phpHoleLSPlusSteps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lsPlusDAGStepsValid_append_singleton, hax.1, Bool.true_and]; exact hcombv
  · simp [phpHoleAxiomSteps]; have := hplen; omega
  · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hax_wire]
    dsimp only [comb, LSPlusDAGStep.wireCost]; rw [hlp_len]
    simp only [List.length_nil, List.length_singleton]; have := hplen; omega
  · simp [phpHoleAxiomSteps]
  · rw [hcomb_get]; rfl
  · rw [hcomb_get]; dsimp only [comb, LSPlusDAGStep.evalLine]
    simp [maxTermRound]; omega

private def phpHolesBuilder (n : Nat) : List (Fin n) → Nat → List (LSPlusDAGStep ((n + 1) * n)) × List Nat
  | [], _ => ([], [])
  | j :: js, baseIdx =>
      let r1 := phpHoleLSPlusSteps n j baseIdx
      let r2 := phpHolesBuilder n js (baseIdx + r1.1.length)
      (r1.1 ++ r2.1, r1.2 :: r2.2)

private theorem linTermsPoly_append {n : Nat} (prev : List (QLineq n))
    (ts₁ ts₂ : List (ℚ × Nat)) (a : Assignment n) :
    (linTermsPoly prev (ts₁ ++ ts₂)).evalQ a =
      (linTermsPoly prev ts₁).evalQ a + (linTermsPoly prev ts₂).evalQ a := by
  rw [linTermsPoly_evalQ, linTermsPoly_evalQ, linTermsPoly_evalQ]
  induction ts₁ with
  | nil => simp [qSum_nil]
  | cons t rest ih => rw [List.cons_append, qSum_cons, qSum_cons, ih]; ring

private theorem linTermsPoly_congr_run {n : Nat} (prev₁ prev₂ : List (LSPlusDAGLine n))
    (ts : List (ℚ × Nat)) (hlen : prev₁.length ≤ prev₂.length)
    (hagr : ∀ t ∈ ts, t.2 < prev₁.length ∧ prev₂.getD t.2 (.zero n) = prev₁.getD t.2 (.zero n)) :
    ∀ a, (linTermsPoly (prev₂.map LSPlusDAGLine.ineq) ts).evalQ a =
      (linTermsPoly (prev₁.map LSPlusDAGLine.ineq) ts).evalQ a := by
  intro a
  rw [linTermsPoly_evalQ, linTermsPoly_evalQ]
  refine qSum_congr fun t ht => ?_
  obtain ⟨hlt1, heq⟩ := hagr t ht
  have hlt2 : t.2 < prev₂.length := Nat.lt_of_lt_of_le hlt1 hlen
  have hg1 : (prev₁.map LSPlusDAGLine.ineq).getD t.2 (.zero n) = (prev₁.getD t.2 (.zero n)).ineq :=
    map_getD_eq_of_lt LSPlusDAGLine.ineq prev₁ (.zero n) (.zero n) hlt1
  have hg2 : (prev₂.map LSPlusDAGLine.ineq).getD t.2 (.zero n) = (prev₂.getD t.2 (.zero n)).ineq :=
    map_getD_eq_of_lt LSPlusDAGLine.ineq prev₂ (.zero n) (.zero n) hlt2
  rw [hg1, hg2, heq]

private theorem phpHolesBuilder_spec (n : Nat) :
    ∀ (js : List (Fin n)) (prev : List (LSPlusDAGLine ((n + 1) * n))),
      let res := phpHolesBuilder n js prev.length
      lsPlusDAGStepsValid (phpCNF n) prev res.1 = true ∧
      res.1.length ≤ js.length * ((n + 1) ^ 2 + 1) ∧
      (res.1.map LSPlusDAGStep.wireCost).sum ≤ js.length * (2 * (n + 1) ^ 2 + 2) ∧
      res.2.length = js.length ∧
      (∀ idx ∈ res.2, idx < prev.length + res.1.length ∧
        ((lsPlusDAGRun prev res.1).getD idx (.zero _)).round ≤ 1) ∧
      (∀ a : Assignment ((n + 1) * n),
        (linTermsPoly ((lsPlusDAGRun prev res.1).map LSPlusDAGLine.ineq)
          (res.2.map fun idx => (1, idx))).evalQ a =
          qSum js fun j => (phpHoleTarget n j).toQMLPoly.evalQ a) := by
  intro js
  induction js with
  | nil =>
      intro prev
      refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, (fun _ h => by cases h), fun _ => ?_⟩
      simp [phpHolesBuilder, linTermsPoly, QMLPoly.evalQ_zero, qSum_nil]
  | cons j rest ih =>
      intro prev
      dsimp only [phpHolesBuilder]
      let r1 := phpHoleLSPlusSteps n j prev.length
      have h1 := phpHoleLSPlusSteps_spec n j prev
      let prev1 := lsPlusDAGRun prev r1.1
      have hp1len : prev1.length = prev.length + r1.1.length := lsPlusDAGRun_length prev r1.1
      have h2 := ih prev1
      have hstep : phpHolesBuilder n rest (prev.length + r1.1.length) =
          phpHolesBuilder n rest prev1.length := congrArg (phpHolesBuilder n rest) hp1len.symm
      rw [hstep]
      let r2 := phpHolesBuilder n rest prev1.length
      have hrun_eq : lsPlusDAGRun prev (r1.1 ++ r2.1) = lsPlusDAGRun prev1 r2.1 := lsPlusDAGRun_append prev r1.1 r2.1
      have hget_r1 : (lsPlusDAGRun prev (r1.1 ++ r2.1)).getD r1.2 (.zero _) = prev1.getD r1.2 (.zero _) := by
        rw [hrun_eq]; exact lsPlusDAGRun_prefix_getD prev1 r2.1 (by rw [hp1len]; exact h1.2.2.2.1)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lsPlusDAGStepsValid_append, h1.1, Bool.true_and]; exact h2.1
      · rw [List.length_append, List.length_cons]
        have := h1.2.1; have := h2.2.1; nlinarith
      · rw [List.map_append, List.sum_append, List.length_cons]
        have := h1.2.2.1; have := h2.2.2.1; nlinarith
      · simp [h2.2.2.2.1]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hmem
        · refine ⟨by rw [List.length_append]; have := h1.2.2.2.1; omega, ?_⟩
          rw [hget_r1]; exact h1.2.2.2.2.2
        · obtain ⟨hlt, hr⟩ := h2.2.2.2.2.1 idx hmem
          refine ⟨by rw [List.length_append, ← Nat.add_assoc, ← hp1len]; exact hlt, ?_⟩
          rw [hrun_eq]; exact hr
      · intro a
        rw [List.map_cons, linTermsPoly_evalQ, qSum_cons]
        have hhead : ((lsPlusDAGRun prev (r1.1 ++ r2.1)).map LSPlusDAGLine.ineq).getD r1.2 (QLineq.zero _) =
            phpHoleTarget n j := by
          have hlt : r1.2 < (lsPlusDAGRun prev (r1.1 ++ r2.1)).length := by
            rw [lsPlusDAGRun_length, List.length_append]; dsimp only [r1]; have := h1.2.2.2.1; omega
          rw [map_getD_eq_of_lt _ _ (QLineq.zero _) (LSPlusDAGLine.zero _) hlt, hget_r1]; exact h1.2.2.2.2.1
        have htail_eq : qSum (r2.2.map fun idx => (1, idx)) (fun t => t.1 *
            (((lsPlusDAGRun prev (r1.1 ++ r2.1)).map LSPlusDAGLine.ineq).getD t.2 (QLineq.zero _)).toQMLPoly.evalQ a) =
            qSum rest fun k => (phpHoleTarget n k).toQMLPoly.evalQ a := by
          rw [← linTermsPoly_evalQ, hrun_eq]; exact h2.2.2.2.2.2 a
        rw [qSum_cons, hhead, one_mul, htail_eq]

private def phpPigeonsBuilder (n : Nat) :
    List (Fin (n + 1)) → Nat → List (LSPlusDAGStep ((n + 1) * n)) × List Nat
  | [], _ => ([], [])
  | i :: is, baseIdx =>
      let r := phpPigeonsBuilder n is (baseIdx + 1)
      (.axiomClause (phpTotalityClause n i) :: r.1, baseIdx :: r.2)

private theorem phpPigeonsBuilder_spec (n : Nat) :
    ∀ (is : List (Fin (n + 1))) (prev : List (LSPlusDAGLine ((n + 1) * n))),
      let res := phpPigeonsBuilder n is prev.length
      lsPlusDAGStepsValid (phpCNF n) prev res.1 = true ∧
      res.1.length = is.length ∧
      (res.1.map LSPlusDAGStep.wireCost).sum = is.length ∧
      res.2.length = is.length ∧
      (∀ idx ∈ res.2, idx < prev.length + res.1.length ∧
        ((lsPlusDAGRun prev res.1).getD idx (.zero _)).round = 0) ∧
      (∀ a : Assignment ((n + 1) * n),
        (linTermsPoly ((lsPlusDAGRun prev res.1).map LSPlusDAGLine.ineq)
          (res.2.map fun idx => (1, idx))).evalQ a =
          qSum is fun i => (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a) := by
  intro is
  induction is with
  | nil =>
      intro prev
      refine ⟨rfl, rfl, rfl, rfl, (fun _ h => by cases h), fun _ => ?_⟩
      simp [phpPigeonsBuilder, linTermsPoly, QMLPoly.evalQ_zero, qSum_nil]
  | cons i rest ih =>
      intro prev
      dsimp only [phpPigeonsBuilder]
      let step0 : LSPlusDAGStep ((n + 1) * n) := .axiomClause (phpTotalityClause n i)
      let prev1 := prev ++ [step0.evalLine prev]
      have hv0 : step0.isValid (phpCNF n) prev = true :=
        decide_eq_true (phpTotalityClause_mem_phpCNF n i)
      have hp1len : prev1.length = prev.length + 1 := by
        simp only [prev1, List.length_append, List.length_singleton]
      have hih := ih prev1
      rw [hp1len] at hih
      have hget0 : (lsPlusDAGRun prev1 (phpPigeonsBuilder n rest (prev.length + 1)).1).getD prev.length (.zero _) =
          step0.evalLine prev := by
        rw [lsPlusDAGRun_prefix_getD prev1 _ (by rw [hp1len]; omega)]
        exact getD_append_one prev (step0.evalLine prev) (.zero _)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lsPlusDAGStepsValid, hv0, Bool.true_and]; exact hih.1
      · simp [hih.2.1]
      · simp [LSPlusDAGStep.wireCost, hih.2.2.1]; omega
      · simp [hih.2.2.2.1]
      · intro idx hidx
        rcases List.mem_cons.mp hidx with rfl | hmem
        · refine ⟨by simp, ?_⟩
          dsimp only [lsPlusDAGRun]; rw [hget0]; rfl
        · obtain ⟨hlt, hr⟩ := hih.2.2.2.2.1 idx hmem
          refine ⟨by rw [List.length_cons]; omega, ?_⟩
          dsimp only [lsPlusDAGRun]; exact hr
      · intro a
        rw [List.map_cons, linTermsPoly_evalQ, qSum_cons]
        dsimp only [lsPlusDAGRun]
        have hlt : prev.length < (lsPlusDAGRun prev1 (phpPigeonsBuilder n rest (prev.length + 1)).1).length := by
          rw [lsPlusDAGRun_length, hp1len]; omega
        have hhead : ((lsPlusDAGRun prev1 (phpPigeonsBuilder n rest (prev.length + 1)).1).map
            LSPlusDAGLine.ineq).getD prev.length (QLineq.zero _) = QLineq.ofClause (phpTotalityClause n i) := by
          rw [map_getD_eq_of_lt _ _ (QLineq.zero _) (LSPlusDAGLine.zero _) hlt, hget0]; rfl
        rw [qSum_cons, hhead, one_mul, ← linTermsPoly_evalQ, hih.2.2.2.2.2 a]

private theorem maxTermRound_le_of_all {α : Type} {n bound : Nat}
    (getIdx : α → Nat) (off : Nat) (prev : List (LSPlusDAGLine n)) :
    ∀ xs : List α, (∀ x ∈ xs, (prev.getD (getIdx x) (.zero n)).round + off ≤ bound) →
      maxTermRound getIdx off prev xs ≤ bound
  | [], _ => Nat.zero_le _
  | x :: xs, hx =>
      max_le (hx x List.mem_cons_self)
        (maxTermRound_le_of_all getIdx off prev xs fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- **Explicit `1`-Round `O(n³)` Semidefinite `LS₊` DAG Refutation of `PHP_n`:**
Using one `(S_j - 1)² ≥ 0` rank-1 matrix cut per hole `j ∈ Fin n` together with `(n + 1)`
pigeon totality axioms, `LS₊` DAG proofs refute `phpCNF n` in `≤ 1` round,
`≤ 4 * (n + 1)^3 + 10` lines, and `≤ 6 * (n + 1)^3 + 20` wires for every `n : Nat`. -/
theorem php_lsPlusDAG_poly_size (n : Nat) :
    ∃ π : LSPlusDAGProof (phpCNF n),
      π.rounds ≤ 1 ∧ π.size ≤ 4 * (n + 1) ^ 3 + 10 ∧ π.wireSize ≤ 6 * (n + 1) ^ 3 + 20 := by
  let holes := phpHolesBuilder n (List.finRange n) 0
  have hh := phpHolesBuilder_spec n (List.finRange n) []
  simp only [List.length_nil, Nat.zero_add, List.length_finRange] at hh
  let prev1 := lsPlusDAGRun [] holes.1
  have hp1len : prev1.length = holes.1.length := by simp [prev1, lsPlusDAGRun_length]
  let pigs := phpPigeonsBuilder n (List.finRange (n + 1)) holes.1.length
  have hp := phpPigeonsBuilder_spec n (List.finRange (n + 1)) prev1
  rw [hp1len] at hp
  simp only [List.length_finRange] at hp
  let prev2 := lsPlusDAGRun prev1 pigs.1
  have hp2len : prev2.length = holes.1.length + (n + 1) := by
    rw [lsPlusDAGRun_length, hp1len, hp.2.1]
  let holeTerms := holes.2.map fun idx => ((1 : ℚ), idx)
  let pigTerms := pigs.2.map fun idx => ((1 : ℚ), idx)
  let contraTarget : QLineq ((n + 1) * n) := ⟨fun _ => 0, 1⟩
  let finalStep : LSPlusDAGStep ((n + 1) * n) :=
    .combine (holeTerms ++ pigTerms) [] [] [] contraTarget
  let stepsAll := holes.1 ++ pigs.1 ++ [finalStep]
  have hrun_eq : lsPlusDAGRun [] (holes.1 ++ pigs.1) = prev2 := lsPlusDAGRun_append [] holes.1 pigs.1
  have hh_agr : ∀ t ∈ holeTerms, t.2 < prev1.length ∧ prev2.getD t.2 (.zero _) = prev1.getD t.2 (.zero _) := by
    intro t ht; rcases List.mem_map.mp ht with ⟨idx, hidx, rfl⟩
    have hlt := (hh.2.2.2.2.1 idx hidx).1
    refine ⟨by rw [hp1len]; exact hlt, lsPlusDAGRun_prefix_getD prev1 pigs.1 (by rw [hp1len]; exact hlt)⟩
  have hfinal_v : finalStep.isValid (phpCNF n) prev2 = true := by
    simp only [finalStep, LSPlusDAGStep.isValid, List.all_nil, Bool.and_true,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, QMLPoly.equivBool_eq_true_iff]
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_append.mp ht with hht | hpt
      · rcases List.mem_map.mp hht with ⟨idx, hidx, rfl⟩
        have hlt := (hh.2.2.2.2.1 idx hidx).1
        exact ⟨zero_le_one, by dsimp only; rw [hp2len]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩
      · rcases List.mem_map.mp hpt with ⟨idx, hidx, rfl⟩
        have hlt := (hp.2.2.2.2.1 idx hidx).1
        rw [hp.2.1] at hlt
        exact ⟨zero_le_one, by dsimp only; rw [hp2len]; exact hlt⟩
    · refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [LSPlusDAGStep.combinePoly, liftTermsPoly, sqTermsPoly, List.foldr_nil]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_zero]
      simp only [add_zero]
      rw [linTermsPoly_append, linTermsPoly_congr_run prev1 prev2 holeTerms
          (by rw [hp2len, hp1len]; omega) hh_agr a]
      rw [hh.2.2.2.2.2 a, hp.2.2.2.2.2 a, QLineq.toQMLPoly_evalQ]
      have hc0 : contraTarget.evalBool a - contraTarget.rhs = -1 := by
        dsimp only [contraTarget, QLineq.evalBool]
        rw [qSum_zero_of_all fun v _ => by cases a v <;> simp]; norm_num
      have hholes_ev : qSum (List.finRange n) (fun j => (phpHoleTarget n j).toQMLPoly.evalQ a) =
          (n : ℚ) - qSum (List.finRange n) fun j =>
            qSum (List.finRange (n + 1)) fun i => if a (phpVar n i j) then 1 else 0 := by
        have hc : qSum (List.finRange n) (fun j => (phpHoleTarget n j).toQMLPoly.evalQ a) =
            qSum (List.finRange n) (fun j =>
              (1 : ℚ) + -(qSum (List.finRange (n + 1)) fun i => if a (phpVar n i j) then 1 else 0)) :=
          qSum_congr fun j _ => by rw [phpHoleTarget_evalQ]; ring
        rw [hc, qSum_add, qSum_const_len, List.length_finRange, mul_one]
        have hneg : qSum (List.finRange n) (fun j =>
            -(qSum (List.finRange (n + 1)) fun i => if a (phpVar n i j) then 1 else 0)) =
            -(qSum (List.finRange n) fun j =>
              qSum (List.finRange (n + 1)) fun i => if a (phpVar n i j) then 1 else 0) := by
          induction (List.finRange n) with
          | nil => simp [qSum_nil]
          | cons j rest ihr => rw [qSum_cons, qSum_cons, ihr]; ring
        rw [hneg]; ring
      have hpigs_ev : qSum (List.finRange (n + 1))
          (fun i => (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a) =
          qSum (List.finRange (n + 1)) (fun i =>
            qSum (List.finRange n) fun j => if a (phpVar n i j) then 1 else 0) - ((n + 1 : Nat) : ℚ) := by
        have hc : qSum (List.finRange (n + 1))
            (fun i => (QLineq.ofClause (phpTotalityClause n i)).toQMLPoly.evalQ a) =
            qSum (List.finRange (n + 1)) (fun i =>
              (qSum (List.finRange n) fun j => if a (phpVar n i j) then 1 else 0) + (-1 : ℚ)) :=
          qSum_congr fun i _ => by rw [phpTotClause_evalQ]; ring
        rw [hc, qSum_add, qSum_const_len, List.length_finRange]; ring
      rw [hc0, hholes_ev, hpigs_ev, qSum_comm_list]; push_cast; ring
  let π : LSPlusDAGProof (phpCNF n) :=
    { steps := stepsAll
      valid := by
        dsimp only [stepsAll]
        rw [lsPlusDAGStepsValid_append_singleton, lsPlusDAGStepsValid_append, hh.1, Bool.true_and,
          hp.1, Bool.true_and, hrun_eq]
        exact hfinal_v
      nonempty := by simp [stepsAll]
      last_contra := by
        dsimp only [stepsAll]
        have hlen : (holes.1 ++ pigs.1 ++ [finalStep]).length - 1 =
            ([] : List (LSPlusDAGLine ((n + 1) * n))).length + (holes.1 ++ pigs.1).length := by simp
        rw [hlen, lsPlusDAGRun_append_singleton_getD, hrun_eq]
        dsimp only [LSPlusDAGStep.evalLine, contraTarget]
        simp only [QLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun _ _ => rfl, zero_lt_one⟩ }
  refine ⟨π, ?_, ?_, ?_⟩
  · dsimp only [π, LSPlusDAGProof.rounds, stepsAll]
    have hlen : (holes.1 ++ pigs.1 ++ [finalStep]).length - 1 =
        ([] : List (LSPlusDAGLine ((n + 1) * n))).length + (holes.1 ++ pigs.1).length := by simp
    rw [hlen, lsPlusDAGRun_append_singleton_getD, hrun_eq]
    dsimp only [finalStep, LSPlusDAGStep.evalLine]
    simp only [maxTermRound, List.isEmpty_nil, ite_true]
    refine max_le (max_le ?_ (Nat.zero_le _)) (max_le (Nat.zero_le _) (Nat.zero_le _))
    refine maxTermRound_le_of_all Prod.snd 0 prev2 (holeTerms ++ pigTerms) fun t ht => ?_
    rcases List.mem_append.mp ht with hht | hpt
    · rcases List.mem_map.mp hht with ⟨idx, hidx, rfl⟩
      dsimp only; rw [(hh_agr (1, idx) hht).2, Nat.add_zero]
      exact (hh.2.2.2.2.1 idx hidx).2
    · rcases List.mem_map.mp hpt with ⟨idx, hidx, rfl⟩
      rw [(hp.2.2.2.2.1 idx hidx).2]; omega
  · dsimp only [π, LSPlusDAGProof.size, stepsAll]
    rw [List.length_append, List.length_append, List.length_singleton, hp.2.1]
    have := hh.2.1; nlinarith
  · dsimp only [π, LSPlusDAGProof.wireSize, stepsAll]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hp.2.2.1]
    have hfw : finalStep.wireCost = 1 + n + (n + 1) := by
      dsimp only [finalStep, LSPlusDAGStep.wireCost, holeTerms, pigTerms]
      rw [List.length_append, List.length_map, List.length_map, hh.2.2.2.1, hp.2.2.2.1]
      simp; omega
    have := hh.2.2.1; rw [hfw]; nlinarith

/-- **Full Lovász–Schrijver (`LS₀` / `LS` / `LS₊`) DAG Hierarchy Synthesis (`ls_dag_hierarchy_synthesis`):**
Combines all structural embeddings (`CP ≤_p LS₀ + Split`, `DAGRes ≤_p Pure-LS₀ ≤_p LS ≤_p LS₊`),
linear `O(wireSize)` round-preserving compilation `LSPlusDAGProof → LSPlusCNFProof`, polynomial
`O(n³)` `Pure-LS₀` and `1`-round `LS₊` PHP refutations, and exponential/linear-round separations
between `TreeSA`, `LS`, and `1`-round `LS₊`. -/
theorem ls_dag_hierarchy_synthesis (n : Nat) :
    PSimulates ls0SplitDAGSystem cuttingPlanesSystem ∧
    PSimulates pureLS0DAGSystem dagResSystem ∧
    PSimulates lsDAGSystem pureLS0DAGSystem ∧
    PSimulates lsPlusDAGSystem lsDAGSystem ∧
    (∀ {m : Nat} {cnf : CNF m} (π : LSPlusDAGProof cnf),
      (lsPlusDAG_to_lsPlusCNF π).size ≤ 4 * π.wireSize + 3 ∧
      (lsPlusDAG_to_lsPlusCNF π).rounds ≤ π.rounds) ∧
    (∃ π0 : PureLS0DAGProof (phpCNF n), π0.size ≤ 4 * (n + 1) ^ 3 + 10) ∧
    (∃ πp : LSPlusDAGProof (phpCNF n),
      πp.rounds ≤ 1 ∧ πp.size ≤ 4 * (n + 1) ^ 3 + 10 ∧ πp.wireSize ≤ 6 * (n + 1) ^ 3 + 20) ∧
    (((∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n))) ∧
     ((∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds))) ∧
    ((∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
     (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20)) :=
  ⟨cp_embeds_in_ls0SplitDAG, dagRes_embeds_in_pureLS0DAG, pureLS0DAG_embeds_in_lsDAG,
    lsDAG_embeds_in_lsPlusDAG, fun π => lsPlusDAG_to_lsPlusCNF_bounds π,
    php_pureLS0DAG_poly_size n, php_lsPlusDAG_poly_size n,
    ls_vs_lsPlus_clique_and_php_separation n, (treeSA_strictly_p_dominated_by_lsPlus n).2⟩

end PNP.LSPlusSemidefiniteCore


